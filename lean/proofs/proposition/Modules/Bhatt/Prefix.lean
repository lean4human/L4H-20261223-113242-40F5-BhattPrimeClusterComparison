import Target
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Nth
import Mathlib.Data.List.Sort

def fastPrime (n : ℕ) : Bool :=
  decide (2 ≤ n) && (n.minFac == n)

@[simp] theorem fastPrime_iff (n : ℕ) : fastPrime n = true ↔ Nat.Prime n := by
  simp [fastPrime, Nat.prime_def_minFac]

def primesBelow (bound : ℕ) : List ℕ :=
  (List.range bound).filter fastPrime

theorem primesBelow_sorted (bound : ℕ) : (primesBelow bound).SortedLT :=
  List.pairwise_lt_range.filter _ |>.sortedLT

theorem primesBelow_length (bound : ℕ) :
    (primesBelow bound).length = Nat.count Nat.Prime bound := by
  have heq : fastPrime = fun p => decide (Nat.Prime p) := by
    funext p
    by_cases hp : Nat.Prime p
    · exact ((fastPrime_iff p).mpr hp).trans (decide_eq_true hp).symm
    · have hf : fastPrime p = false := Bool.eq_false_iff.mpr fun ht => hp ((fastPrime_iff p).mp ht)
      exact hf.trans (decide_eq_false hp).symm
  simp [primesBelow, heq, Nat.count, List.countP_eq_length_filter]

theorem primesBelow_nth (bound i : ℕ) (hi : i < (primesBelow bound).length) :
    (primesBelow bound)[i] = Nat.nth Nat.Prime i := by
  let l := primesBelow bound
  let compared := List.ofFn (fun j : Fin l.length => Nat.nth Nat.Prime j.val)
  have hinf := Nat.infinite_setOfPred_prime
  have hsorted : compared.SortedLT :=
    List.sortedLT_ofFn_iff.mpr (fun _ _ h => Nat.nth_lt_nth hinf |>.mpr h)
  have hmem (p : ℕ) : p ∈ l ↔ p ∈ compared := by
    change p ∈ primesBelow bound ↔ p ∈ List.ofFn _
    simp only [primesBelow, List.mem_filter, List.mem_range, fastPrime_iff, List.mem_ofFn]
    constructor
    · rintro ⟨hlt, hp⟩
      refine ⟨⟨Nat.count Nat.Prime p, ?_⟩, Nat.nth_count hp⟩
      rw [show l.length = Nat.count Nat.Prime bound from primesBelow_length bound]
      exact Nat.count_strict_mono hp hlt
    · rintro ⟨j, rfl⟩
      have hj : j.val < Nat.count Nat.Prime bound := by
        rw [← primesBelow_length bound]
        exact j.isLt
      exact ⟨Nat.nth_lt_of_lt_count hj, Nat.nth_mem_of_infinite hinf j⟩
  have hlist : l = compared :=
    List.SortedLT.eq_of_mem_iff (primesBelow_sorted bound) hsorted hmem
  have hget := congrArg (fun l : List ℕ => l[i]?) hlist
  simpa [l, compared, List.getElem?_eq_getElem, hi] using hget

def clusterRead (primes : Array ℕ) (i : ℕ) : ℕ :=
  (primes[i]?).getD 0

theorem clusterRead_eq (bound i : ℕ) (hi : i < (primesBelow bound).length) :
    clusterRead (primesBelow bound).toArray i = bhattPrime i := by
  simpa [clusterRead, List.getElem?_eq_getElem, hi, bhattPrime] using primesBelow_nth bound i hi

def clusterCheck (primes : Array ℕ) (d i n : ℕ) : Bool :=
  decide (0 < n) &&
  decide (i + n < primes.size) &&
  (decide (i = 0) || decide (clusterRead primes (i - 1) + d < clusterRead primes i)) &&
  ((List.range (n - 1)).all fun j =>
    decide (clusterRead primes (i + j + 1) ≤ clusterRead primes (i + j) + d)) &&
  decide (clusterRead primes (i + n - 1) + d < clusterRead primes (i + n))

theorem clusterCheck_sound {bound d i n : ℕ}
    (h : clusterCheck (primesBelow bound).toArray d i n = true) :
    bhattCluster d i n := by
  simp only [clusterCheck, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, List.size_toArray] at h
  obtain ⟨⟨⟨⟨hn, hb⟩, hstart⟩, hinside⟩, hlast⟩ := h
  have hprime (j : ℕ) (hj : j < (primesBelow bound).length) :=
    clusterRead_eq bound j hj
  refine ⟨hn, ?_, ?_, ?_⟩
  · exact hstart.imp_right fun hr => by
      rwa [hprime _ (by omega), hprime _ (by omega)] at hr
  · intro j hj
    have hr := hinside j (by omega)
    rwa [hprime _ (by omega), hprime _ (by omega)] at hr
  · rwa [hprime _ (by omega), hprime _ hb] at hlast

theorem first_clusters : bhattCluster 2 0 4 ∧ bhattCluster 4 0 9 ∧
    bhattCluster 6 0 24 ∧ bhattCluster 12 0 30 ∧ bhattCluster 12 30 32 := by
  have audit :
      clusterCheck (primesBelow 308).toArray 2 0 4 = true ∧
      clusterCheck (primesBelow 308).toArray 4 0 9 = true ∧
      clusterCheck (primesBelow 308).toArray 6 0 24 = true ∧
      clusterCheck (primesBelow 308).toArray 12 0 30 = true ∧
      clusterCheck (primesBelow 308).toArray 12 30 32 = true := by
    decide +kernel
  obtain ⟨h2, h4, h6, h12, hsecond⟩ := audit
  exact ⟨clusterCheck_sound h2, clusterCheck_sound h4, clusterCheck_sound h6,
    clusterCheck_sound h12, clusterCheck_sound hsecond⟩

theorem prime_cutoffs :
    bhattPrime 4 = 11 ∧ bhattPrime 9 = 29 ∧ bhattPrime 24 = 97 ∧
    bhattPrime 30 = 127 ∧ bhattPrime 61 = 293 := by
  have readings :
      clusterRead (primesBelow 308).toArray 4 = 11 ∧
      clusterRead (primesBelow 308).toArray 9 = 29 ∧
      clusterRead (primesBelow 308).toArray 24 = 97 ∧
      clusterRead (primesBelow 308).toArray 30 = 127 ∧
      clusterRead (primesBelow 308).toArray 61 = 293 := by
    decide +kernel
  have hb : 61 < (primesBelow 308).length := by decide +kernel
  have read (i : ℕ) (hi : i ≤ 61) := clusterRead_eq 308 i (hi.trans_lt hb)
  rwa [read 4 (by decide), read 9 (by decide), read 24 (by decide), read 30 (by decide),
    read 61 le_rfl] at readings

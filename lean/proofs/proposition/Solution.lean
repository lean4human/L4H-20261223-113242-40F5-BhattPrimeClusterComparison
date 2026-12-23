import Target
import Bhatt.Wheel
import Bhatt.Prefix

private theorem primeAt_mono : StrictMono bhattPrime :=
  fun _ _ h => (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr h

private theorem primeAt_prime (i : ℕ) : (bhattPrime i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

private theorem coprime_residue {p m : ℕ} (h : p.Coprime m) : (p % m).Coprime m := by
  change Nat.gcd (p % m) m = 1
  rw [← Nat.gcd_rec m p, Nat.gcd_comm]
  exact h

private theorem cluster_le_wheel {m d cap i n : ℕ} (hm : 0 < m)
    (hwheel : WheelValid m d cap) (hcluster : bhattCluster d i n)
    (hc : ∀ j < n, (bhattPrime (i + j)).Coprime m) : n ≤ cap := by
  let residue (j : ℕ) := bhattPrime (i + j) % m
  have hres (j : ℕ) (hj : j < n) : (residue j).Coprime m := coprime_residue (hc j hj)
  have hdec (j : ℕ) (hj : j + 1 < n) :
      wheelRank m d cap (residue (j + 1)) < wheelRank m d cap (residue j) := by
    let p := bhattPrime (i + j)
    let q := bhattPrime (i + j + 1)
    have hpq : p < q := primeAt_mono (by omega)
    have hgap : q ≤ p + d := hcluster.2.2.1 j hj
    have hre : (residue j + (q - p)) % m = residue (j + 1) := by
      change (p % m + (q - p)) % m = bhattPrime (i + (j + 1)) % m
      rw [Nat.mod_add_mod, Nat.add_sub_of_le hpq.le, ← Nat.add_assoc]
    have hv := (hwheel (residue j) (Nat.mod_lt _ hm) (hres j (by omega))).2
    exact hre ▸ hv (q - p) (by omega) (by omega) (hre.symm ▸ hres (j + 1) hj)
  have hrank : ∀ j < n, j + wheelRank m d cap (residue j) ≤ cap := by
    intro j
    induction j with
    | zero =>
      intro hj
      simpa using (hwheel (residue 0) (Nat.mod_lt _ hm) (hres 0 hj)).1
    | succ j ih =>
      intro hj
      have hprev := ih (by omega)
      have hnext := hdec j hj
      omega
  have hn := hcluster.1
  have hlast := hrank (n - 1) (by omega)
  have hp := wheelRank_positive m d cap (residue (n - 1))
  omega

private theorem later_cluster_index {d first i n : ℕ} (hfirst : bhattCluster d 0 first)
    (hi : 0 < i) (hcluster : bhattCluster d i n) : first ≤ i := by
  by_contra! hlt
  obtain rfl | hbefore := hcluster.2.1
  · omega
  · have hwithin := hfirst.2.2.1 (i - 1) (by omega)
    simp only [Nat.zero_add] at hwithin
    rw [show i - 1 + 1 = i by omega] at hwithin
    omega

private theorem max_from_wheel {m d cap first threshold : ℕ} (hm : 0 < m)
    (hcap : cap < first) (hfirst : bhattCluster d 0 first) (hcutoff : bhattPrime first = threshold)
    (hfactor : ∀ p ∈ m.primeFactors, p < threshold) (hwheel : WheelValid m d cap) :
    bhattMax d first cap := by
  refine ⟨hfirst, ?_⟩
  intro i n hi hcluster
  have hindex := later_cluster_index hfirst hi hcluster
  have hb := cluster_le_wheel hm hwheel hcluster ?_
  · exact ⟨hb, hb.trans_lt hcap⟩
  intro j _
  apply (primeAt_prime (i + j)).coprime_iff_not_dvd.mpr
  intro hdvd
  have hsmall := hfactor _ ((primeAt_prime (i + j)).mem_primeFactors hdvd hm.ne')
  have hlarge : threshold ≤ bhattPrime (i + j) := by
    rw [← hcutoff]
    exact primeAt_mono.monotone (by omega)
  omega

theorem wishpool_solution : wishpool_target_prop := by
  obtain ⟨h2, h4, h6, h12, hsecond⟩ := first_clusters
  obtain ⟨hp4, hp9, hp24, hp30, hp61⟩ := prime_cutoffs
  refine ⟨?_, ?_, ?_, h12, hsecond, hp30, hp61⟩
  · apply max_from_wheel (m := 6) (by decide) (by decide) h2 hp4 _ wheel_two
    have h : (6 : ℕ).primeFactors = {2, 3} := by decide +kernel
    simp [h]
  · apply max_from_wheel (m := 30) (by decide) (by decide) h4 hp9 _ wheel_four
    have h : (30 : ℕ).primeFactors = {2, 3, 5} := by decide +kernel
    simp [h]
  · apply max_from_wheel (m := 2310) (by decide) (by decide) h6 hp24 _ wheel_six
    have h : (2310 : ℕ).primeFactors = {2, 3, 5, 7, 11} := by decide +kernel
    simp [h]

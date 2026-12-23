import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.List.Range
import Mathlib.Tactic.FinCases

def wheelRank (m d : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | fuel + 1, r =>
    match (List.range' 1 d).find? (fun g => decide ((r + g).Coprime m)) with
    | none => 1
    | some g => 1 + wheelRank m d fuel ((r + g) % m)

def wheelRow (m d cap r : ℕ) : Bool :=
  if r.Coprime m then
    let rank := wheelRank m d cap r
    decide (rank ≤ cap) &&
      (List.range' 1 d).all fun g =>
        let next := (r + g) % m
        !decide (next.Coprime m) || decide (wheelRank m d cap next < rank)
  else true

def WheelValid (m d cap : ℕ) : Prop :=
  ∀ r < m, r.Coprime m →
    wheelRank m d cap r ≤ cap ∧
    ∀ g, 0 < g → g ≤ d → ((r + g) % m).Coprime m →
      wheelRank m d cap ((r + g) % m) < wheelRank m d cap r

theorem wheelRank_positive (m d cap r : ℕ) : 0 < wheelRank m d cap r := by
  cases cap with
  | zero => exact Nat.zero_lt_one
  | succ fuel =>
    simp only [wheelRank]
    split <;> omega

theorem wheelRow_sound {m d cap r : ℕ} (hr : r.Coprime m) (h : wheelRow m d cap r = true) :
    wheelRank m d cap r ≤ cap ∧
    ∀ g, 0 < g → g ≤ d → ((r + g) % m).Coprime m →
      wheelRank m d cap ((r + g) % m) < wheelRank m d cap r := by
  simp only [wheelRow, ite_eq_left hr, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine ⟨h.1, ?_⟩
  intro g hg hgd hnext
  have hmem : g ∈ List.range' 1 d := by
    rw [List.mem_range'_1]
    omega
  simpa [hnext] using h.2 g hmem

theorem wheelValid_of_chunks {m d cap rows width : ℕ} (hw : 0 < width)
    (hm : m ≤ rows * width)
    (h : ∀ j : Fin rows, ((List.range' (j.val * width) width).all (wheelRow m d cap)) = true) :
    WheelValid m d cap := by
  intro r hr hcop
  have hj : r / width < rows := (Nat.div_lt_iff_lt_mul hw).mpr (hr.trans_le hm)
  have hlower : r / width * width ≤ r := Nat.div_mul_le_self r width
  have hupper : r < r / width * width + width := by
    have he := Nat.mod_add_div r width
    have hh := Nat.mod_lt r hw
    rw [Nat.mul_comm width, Nat.add_comm] at he
    omega
  have hmem : r ∈ List.range' (r / width * width) width := by
    rw [List.mem_range'_1]
    omega
  exact wheelRow_sound hcop (List.all_eq_true.mp (h ⟨r / width, hj⟩) r hmem)

theorem wheelValid_of_single {m d cap : ℕ}
    (h : (List.range m).all (wheelRow m d cap) = true) : WheelValid m d cap := by
  intro r hr hcop
  exact wheelRow_sound hcop (List.all_eq_true.mp h r (List.mem_range.mpr hr))

theorem wheel_two : WheelValid 6 2 2 := by
  apply wheelValid_of_single
  decide +kernel

theorem wheel_four : WheelValid 30 4 6 := by
  apply wheelValid_of_single
  decide +kernel

theorem wheel_six : WheelValid 2310 6 19 := by
  apply wheelValid_of_chunks (rows := 33) (width := 70) (by decide) (by decide)
  intro j
  fin_cases j <;> decide +kernel

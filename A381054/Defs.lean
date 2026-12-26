import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # OEIS A381054: definitions, exactly as in the written proof

`√` is the real square root and `⌊ ⌋` the integer floor, so there is no truncated subtraction.
-/

namespace A381054

/-- `d m`: the largest divisor of `m` that is `≤ √m`. -/
noncomputable def d (m : ℕ) : ℕ := sSup {δ : ℕ | δ ∣ m ∧ (δ : ℝ) ≤ √(m : ℝ)}

/-- `e m = m / d m`. -/
noncomputable def e (m : ℕ) : ℕ := m / d m

/-- `C m = ⌊√(e m)⌋ - ⌊√(d m)⌋`, an integer. -/
noncomputable def C (m : ℕ) : ℤ := ⌊√(e m : ℝ)⌋ - ⌊√(d m : ℝ)⌋

/-- `A n = min {k ≥ 1 : C (n k) = 1}`. That this set is nonempty for `n ≥ 9` is proved in `Main`. -/
noncomputable def A (n : ℕ) : ℕ := sInf {k : ℕ | 1 ≤ k ∧ C (n * k) = 1}

theorem cast_le_sqrt {δ m : ℕ} : (δ : ℝ) ≤ √(m : ℝ) ↔ δ * δ ≤ m := by
  rw [Real.le_sqrt (Nat.cast_nonneg δ) (Nat.cast_nonneg m), sq]
  exact_mod_cast Iff.rfl

/-- `d m` really is the greatest element of its set, for every `m ≥ 1`. -/
theorem d_isGreatest {m : ℕ} (hm : 0 < m) :
    IsGreatest {δ : ℕ | δ ∣ m ∧ (δ : ℝ) ≤ √(m : ℝ)} (d m) := by
  have hne : {δ : ℕ | δ ∣ m ∧ (δ : ℝ) ≤ √(m : ℝ)}.Nonempty :=
    ⟨1, one_dvd m, cast_le_sqrt.mpr (by omega)⟩
  have hb : BddAbove {δ : ℕ | δ ∣ m ∧ (δ : ℝ) ≤ √(m : ℝ)} :=
    ⟨m, fun δ hδ => Nat.le_of_dvd hm hδ.1⟩
  exact ⟨Nat.sSup_mem hne hb, fun δ hδ => le_csSup hb hδ⟩

/-- To identify `d m`, exhibit a divisor `p ≤ √m` that no other such divisor exceeds. -/
theorem d_eq {m p : ℕ} (hm : 0 < m) (hp : p ∣ m) (h1 : p * p ≤ m)
    (h : ∀ δ, δ ∣ m → δ * δ ≤ m → δ ≤ p) : d m = p := by
  have hg := d_isGreatest hm
  apply le_antisymm
  · exact h _ hg.1.1 (cast_le_sqrt.mp hg.1.2)
  · exact hg.2 ⟨hp, cast_le_sqrt.mpr h1⟩

theorem floor_sqrt_eq {m t : ℕ} (h1 : t * t ≤ m) (h2 : m < (t + 1) * (t + 1)) :
    ⌊√(m : ℝ)⌋ = (t : ℤ) := by
  rw [Real.floor_real_sqrt_eq_nat_sqrt, ← Nat.eq_sqrt.mpr ⟨h1, h2⟩]

theorem e_eq {p q : ℕ} (hp : 0 < p) (hd : d (p * q) = p) : e (p * q) = q := by
  rw [e, hd, Nat.mul_div_cancel_left q hp]

/-- If `d (p q) = p` and `⌊√p⌋ = t`, `⌊√q⌋ = t + 1`, then `C (p q) = 1`. -/
theorem C_eq_one_of_d {p q t : ℕ} (hp : 0 < p) (hd : d (p * q) = p)
    (h1 : t * t ≤ p) (h2 : p < (t + 1) * (t + 1))
    (h3 : (t + 1) * (t + 1) ≤ q) (h4 : q < (t + 2) * (t + 2)) : C (p * q) = 1 := by
  rw [C, e_eq hp hd, hd, floor_sqrt_eq h1 h2, floor_sqrt_eq h3 h4]
  push_cast; ring

end A381054

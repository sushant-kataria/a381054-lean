import A381054.Defs

/-! # Independent `native_decide` run of the doc's Python script

Not used by the theorem. It searches `k` directly, as the script does, with integer square roots.
It trusts the Lean compiler as well as the kernel. -/

namespace A381054

/-- Largest divisor of `m` that is `≤ Nat.sqrt m`, by downward search. -/
def dN (m : ℕ) : ℕ := Nat.findGreatest (fun δ => δ ∣ m) (Nat.sqrt m)

/-- `C m = 1`, in integers without subtraction. -/
def COneN (m : ℕ) : Bool := decide (Nat.sqrt (m / dN m) = Nat.sqrt (dN m) + 1)

/-- The computable `dN` is the real-valued definition `d`. -/
theorem d_eq_dN {m : ℕ} (hm : 0 < m) : d m = dN m := by
  have h1 : 1 ≤ Nat.sqrt m := Nat.le_sqrt.mpr (by omega)
  refine d_eq hm (Nat.findGreatest_spec (P := fun δ => δ ∣ m) h1 (one_dvd m))
    (Nat.le_sqrt.mp (Nat.findGreatest_le _)) ?_
  intro δ hδ hδ2
  exact Nat.le_findGreatest (Nat.le_sqrt.mpr hδ2) hδ

/-- The computable test decides the real statement `C m = 1`. -/
theorem COneN_iff {m : ℕ} (hm : 0 < m) : COneN m = true ↔ C m = 1 := by
  rw [COneN, decide_eq_true_eq, C, e, d_eq_dN hm, Real.floor_real_sqrt_eq_nat_sqrt,
    Real.floor_real_sqrt_eq_nat_sqrt]
  omega

theorem finite_native : ∀ n < 576, 9 ≤ n → ¬ n.Prime →
    ∃ k < (Nat.sqrt n - 1) ^ 2, 1 ≤ k ∧ COneN (n * k) = true := by
  native_decide

/-- The same search, stated for the real definition of `C`. -/
theorem finite_native_C {n : ℕ} (h9 : 9 ≤ n) (h : n < 576) (hc : ¬ n.Prime) :
    ∃ k, 1 ≤ k ∧ k < (Nat.sqrt n - 1) ^ 2 ∧ C (n * k) = 1 := by
  obtain ⟨k, hk, hk1, hC⟩ := finite_native n h h9 hc
  exact ⟨k, hk1, hk, (COneN_iff (Nat.mul_pos (by omega) hk1)).mp hC⟩

end A381054

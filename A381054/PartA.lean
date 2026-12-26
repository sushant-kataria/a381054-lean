import A381054.Defs

/-! # Part A: primes `p ≥ 11` -/

namespace A381054

/-- **Claim 1**, first half: `d (p k) = k` for `1 ≤ k < p`. -/
theorem claim1_d {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hkp : k < p) : d (p * k) = k := by
  have hpos : 0 < p * k := Nat.mul_pos hp.pos hk
  refine d_eq hpos (dvd_mul_left k p) (Nat.mul_le_mul_right k hkp.le) ?_
  intro δ hδ hδ2
  have hδpos : 0 < δ := Nat.pos_of_dvd_of_pos hδ hpos
  have hδp : δ < p := by
    by_contra hc
    nlinarith [Nat.mul_le_mul (not_lt.mp hc) (not_lt.mp hc)]
  have hcop : Nat.Coprime δ p :=
    ((Nat.Prime.coprime_iff_not_dvd hp).mpr (Nat.not_dvd_of_pos_of_lt hδpos hδp)).symm
  exact Nat.le_of_dvd hk (hcop.dvd_of_dvd_mul_left hδ)

/-- **Claim 1**, second half: `e (p k) = p`. -/
theorem claim1_e {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hkp : k < p) : e (p * k) = p := by
  rw [e, claim1_d hp hk hkp, Nat.mul_div_cancel _ hk]

/-- **Claim 2**: `C (p k) = ⌊√p⌋ - ⌊√k⌋`. -/
theorem claim2 {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hkp : k < p) :
    C (p * k) = ⌊√(p : ℝ)⌋ - ⌊√(k : ℝ)⌋ := by
  rw [C, claim1_e hp hk hkp, claim1_d hp hk hkp]

/-- **Part A**: `(r - 1)²` is the least `k ≥ 1` with `C (p k) = 1`. -/
theorem partA_isLeast {p : ℕ} (hp : p.Prime) (h11 : 11 ≤ p) :
    IsLeast {k : ℕ | 1 ≤ k ∧ C (p * k) = 1} ((Nat.sqrt p - 1) ^ 2) := by
  obtain ⟨u, hu⟩ : ∃ u, Nat.sqrt p = u + 1 :=
    ⟨Nat.sqrt p - 1, by have : 3 ≤ Nat.sqrt p := Nat.le_sqrt.mpr (by omega); omega⟩
  have hu2 : 2 ≤ u := by have : 3 ≤ Nat.sqrt p := Nat.le_sqrt.mpr (by omega); omega
  have hle : (u + 1) * (u + 1) ≤ p := hu ▸ Nat.sqrt_le p
  rw [hu, Nat.add_sub_cancel]
  have hlt : u ^ 2 < p := by nlinarith
  refine ⟨⟨by nlinarith, ?_⟩, ?_⟩
  · rw [claim2 hp (by nlinarith) hlt, Real.floor_real_sqrt_eq_nat_sqrt, hu,
      floor_sqrt_eq (t := u) (by nlinarith) (by nlinarith)]
    push_cast; ring
  · rintro k ⟨hk1, hkC⟩
    by_contra hc
    have hkp : k < p := by omega
    rw [claim2 hp hk1 hkp, Real.floor_real_sqrt_eq_nat_sqrt, Real.floor_real_sqrt_eq_nat_sqrt,
      hu] at hkC
    have hs : Nat.sqrt k = u := by push_cast at hkC; omega
    have := Nat.sqrt_le k
    rw [hs] at this
    nlinarith

end A381054

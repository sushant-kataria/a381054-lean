import A381054.Defs

/-! # Key lemma: recognizing the closest factor pair -/

namespace A381054

/-- The two forms of the hypothesis agree. -/
theorem gap_iff_sqrt {p q : ℕ} (hp : 0 < p) :
    ((q : ℝ) - p < √(p : ℝ) + √(q : ℝ)) ↔ √(q : ℝ) - √(p : ℝ) < 1 := by
  have h1 : 0 < √(p : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hp)
  have h2 : 0 ≤ √(q : ℝ) := Real.sqrt_nonneg _
  have h3 := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) p)
  have h4 := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) q)
  have hs : 0 < √(p : ℝ) + √(q : ℝ) := by linarith
  have e1 : (q : ℝ) - p = (√(q : ℝ) - √(p : ℝ)) * (√(p : ℝ) + √(q : ℝ)) := by
    nlinarith
  rw [e1]
  constructor
  · intro h; by_contra hc; nlinarith
  · intro h; nlinarith

/-- **Closest-factor lemma.** If `0 < p ≤ q` and `q - p < √p + √q`, then `d (p q) = p`. -/
theorem closest_d {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q)
    (h : (q : ℝ) - p < √(p : ℝ) + √(q : ℝ)) : d (p * q) = p := by
  have hq : 0 < q := by omega
  refine d_eq (Nat.mul_pos hp hq) (dvd_mul_right p q) (Nat.mul_le_mul_left p hpq) ?_
  rintro δ ⟨ε, hε⟩ hδ2
  by_contra hc
  have hpδ : p < δ := not_le.mp hc
  -- step 1: δ + ε < p + q
  have hδq : δ < q := by
    by_contra hc'
    nlinarith
  have hsum : δ + ε < p + q := by
    by_contra hc'
    have h1 : p + q ≤ δ + ε := not_lt.mp hc'
    have h2 := Nat.mul_le_mul_left δ h1
    zify at h2 hpδ hδq hε
    nlinarith [mul_pos (sub_pos.mpr hpδ) (sub_pos.mpr hδq)]
  -- step 3: p + q < 2 √(p q) + 1
  have hs1 := (gap_iff_sqrt hp).mp h
  have a0 : 0 ≤ √(p : ℝ) := Real.sqrt_nonneg _
  have b0 : 0 ≤ √(q : ℝ) := Real.sqrt_nonneg _
  have a2 := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) p)
  have b2 := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) q)
  have hab : √(p : ℝ) ≤ √(q : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hpq)
  have h3 : (p : ℝ) + q < 2 * (√(p : ℝ) * √(q : ℝ)) + 1 := by nlinarith
  -- step 2 (AM-GM): 2 √(p q) ≤ δ + ε
  have h2 : 2 * (√(p : ℝ) * √(q : ℝ)) ≤ (δ : ℝ) + ε := by
    have hεR : (p : ℝ) * q = δ * ε := by exact_mod_cast hε
    have hsq : (√(p : ℝ) * √(q : ℝ)) * (√(p : ℝ) * √(q : ℝ)) = δ * ε := by
      rw [← hεR, ← a2, ← b2]; simp only [Real.sqrt_mul_self a0, Real.sqrt_mul_self b0]; ring
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    nlinarith [sq_nonneg ((δ : ℝ) - ε)]
  -- two distinct integers in an interval of length 1
  have h4 : ((p + q : ℕ) : ℝ) < ((δ + ε + 1 : ℕ) : ℝ) := by push_cast; linarith
  have h5 : p + q < δ + ε + 1 := by exact_mod_cast h4
  omega

theorem closest_e {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q)
    (h : (q : ℝ) - p < √(p : ℝ) + √(q : ℝ)) : e (p * q) = q :=
  e_eq hp (closest_d hp hpq h)

/-- "In particular": if also `⌊√q⌋ = ⌊√p⌋ + 1`, then `C (p q) = 1`. -/
theorem closest_C {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q)
    (h : (q : ℝ) - p < √(p : ℝ) + √(q : ℝ))
    (hf : ⌊√(q : ℝ)⌋ = ⌊√(p : ℝ)⌋ + 1) : C (p * q) = 1 := by
  rw [C, closest_e hp hpq h, closest_d hp hpq h, hf]; ring

/-- An all-integer way to supply the gap hypothesis: `(q - p)² + 1 < 2 (p + q)`. -/
theorem gap_of_int {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q)
    (h : ((q : ℤ) - p) ^ 2 + 1 < 2 * (p + q)) : (q : ℝ) - p < √(p : ℝ) + √(q : ℝ) := by
  rw [gap_iff_sqrt hp]
  have a0 : 0 ≤ √(p : ℝ) := Real.sqrt_nonneg _
  have b0 : 0 ≤ √(q : ℝ) := Real.sqrt_nonneg _
  have a2 := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) p)
  have b2 := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) q)
  have hR : ((q : ℝ) - p) ^ 2 + 1 < 2 * (p + q) := by exact_mod_cast h
  set a := √(p : ℝ)
  set b := √(q : ℝ)
  rw [← a2, ← b2] at hR
  by_contra hc
  have hba : 1 ≤ b - a := not_lt.mp hc
  -- ((b-a)² - 1)((b+a)² - 1) ≥ 0 contradicts hR
  have h1 : 0 ≤ (b - a) ^ 2 - 1 := by nlinarith
  have h2 : 0 ≤ (b + a) ^ 2 - 1 := by nlinarith
  nlinarith [mul_nonneg h1 h2]

/-- The form used in Part B. -/
theorem C_eq_one {p q t : ℕ} (hp : 0 < p) (hpq : p ≤ q)
    (hgap : ((q : ℤ) - p) ^ 2 + 1 < 2 * (p + q))
    (h1 : t * t ≤ p) (h2 : p < (t + 1) * (t + 1))
    (h3 : (t + 1) * (t + 1) ≤ q) (h4 : q < (t + 2) * (t + 2)) : C (p * q) = 1 :=
  C_eq_one_of_d hp (closest_d hp hpq (gap_of_int hp hpq hgap)) h1 h2 h3 h4

end A381054

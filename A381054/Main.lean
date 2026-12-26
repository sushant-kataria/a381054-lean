import A381054.Finite
import A381054.PartA
import A381054.PartB

/-! # The theorem -/

namespace A381054

/-- Every composite `n ≥ 9` has a good `k`. -/
theorem composite_good {n : ℕ} (h9 : 9 ≤ n) (hc : ¬ n.Prime) : Good n := by
  rcases Nat.lt_or_ge n 576 with h | h
  · exact partC h9 h hc
  · exact partB h hc

theorem eleven_le {n : ℕ} (h9 : 9 ≤ n) (hp : n.Prime) : 11 ≤ n := by
  by_contra h
  have : n = 9 ∨ n = 10 := by omega
  rcases this with rfl | rfl
  · have := hp.eq_one_or_self_of_dvd 3 (by norm_num); omega
  · have := hp.eq_one_or_self_of_dvd 2 (by norm_num); omega

/-- For `n ≥ 9` the minimum defining `A n` exists and is attained (so `sInf` is a true minimum). -/
theorem A_isLeast {n : ℕ} (h9 : 9 ≤ n) : IsLeast {k : ℕ | 1 ≤ k ∧ C (n * k) = 1} (A n) := by
  have hne : {k : ℕ | 1 ≤ k ∧ C (n * k) = 1}.Nonempty := by
    by_cases hp : n.Prime
    · exact ⟨_, (partA_isLeast hp (eleven_le h9 hp)).1⟩
    · obtain ⟨k, hk1, _, hkC⟩ := composite_good h9 hp
      exact ⟨k, hk1, hkC⟩
  exact ⟨Nat.sInf_mem hne, fun k hk => Nat.sInf_le hk⟩

theorem cast_target {n : ℕ} (h9 : 9 ≤ n) :
    (((Nat.sqrt n - 1) ^ 2 : ℕ) : ℤ) = (⌊√(n : ℝ)⌋ - 1) ^ 2 := by
  have : 1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
  rw [Real.floor_real_sqrt_eq_nat_sqrt, Nat.cast_pow, Nat.cast_sub this, Nat.cast_one]

/-- `A n = (⌊√n⌋ - 1)²` for prime `n ≥ 9`. -/
theorem A_prime {n : ℕ} (h9 : 9 ≤ n) (hp : n.Prime) : (A n : ℤ) = (⌊√(n : ℝ)⌋ - 1) ^ 2 := by
  rw [← cast_target h9, (A_isLeast h9).unique (partA_isLeast hp (eleven_le h9 hp))]

/-- `A n < (⌊√n⌋ - 1)²` for composite `n ≥ 9`. -/
theorem A_composite {n : ℕ} (h9 : 9 ≤ n) (hc : ¬ n.Prime) :
    (A n : ℤ) < (⌊√(n : ℝ)⌋ - 1) ^ 2 := by
  obtain ⟨k, hk1, hk2, hkC⟩ := composite_good h9 hc
  have : A n ≤ k := (A_isLeast h9).2 ⟨hk1, hkC⟩
  rw [← cast_target h9]
  exact_mod_cast lt_of_le_of_lt this hk2

/-- **Theorem.** For `n ≥ 9`, `A n = (⌊√n⌋ - 1)²` exactly when `n` is prime. -/
theorem A381054_conjecture (n : ℕ) (h9 : 9 ≤ n) :
    (A n : ℤ) = (⌊√(n : ℝ)⌋ - 1) ^ 2 ↔ n.Prime := by
  constructor
  · intro h
    by_contra hc
    exact absurd h (A_composite h9 hc).ne
  · exact A_prime h9

end A381054

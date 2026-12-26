import A381054.ClosestFactor

/-! # Part B: composites `n ≥ 576`, written `n = a b` with `2 ≤ a ≤ b` -/

namespace A381054

/-- What each construction must deliver: a `k` with `1 ≤ k < (s - 1)²` and `C (n k) = 1`. -/
def Good (n : ℕ) : Prop := ∃ k, 1 ≤ k ∧ k < (Nat.sqrt n - 1) ^ 2 ∧ C (n * k) = 1

/-- **Fact.** `x = b v ≤ n - 3 √n`, where `v = max 1 (a - 3)`. -/
theorem fact {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (hn : 576 ≤ a * b) :
    ((b * max 1 (a - 3) : ℕ) : ℝ) ≤ ((a * b : ℕ) : ℝ) - 3 * √((a * b : ℕ) : ℝ) := by
  have r2 := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) (a * b))
  have r0 := Real.sqrt_nonneg ((a * b : ℕ) : ℝ)
  have r24 : (24 : ℝ) ≤ √((a * b : ℕ) : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    have : (576 : ℝ) ≤ ((a * b : ℕ) : ℝ) := by exact_mod_cast hn
    linarith
  have hrb : √((a * b : ℕ) : ℝ) ≤ b := by
    rw [Real.sqrt_le_left (Nat.cast_nonneg b)]
    have : a * b ≤ b ^ 2 := by nlinarith
    exact_mod_cast this
  set r := √((a * b : ℕ) : ℝ)
  rcases Nat.lt_or_ge a 4 with h | h
  · have hv : max 1 (a - 3) = 1 := by omega
    rw [hv, mul_one]
    have : 2 * b ≤ a * b := Nat.mul_le_mul_right b ha
    have h2 : (2 : ℝ) * b ≤ ((a * b : ℕ) : ℝ) := by exact_mod_cast this
    nlinarith
  · obtain ⟨m, rfl⟩ : ∃ m, a = m + 3 := ⟨a - 3, by omega⟩
    have hv : max 1 (m + 3 - 3) = m := by omega
    rw [hv]
    have : ((b * m : ℕ) : ℝ) = (((m + 3) * b : ℕ) : ℝ) - 3 * b := by push_cast; ring
    rw [this]; linarith

/-- **Size of `k`** in Case 1. -/
theorem size_case1 {n x y t k : ℕ} (hn : 576 ≤ n) (hfact : (x : ℝ) ≤ n - 3 * √(n : ℝ))
    (ht : t * t ≤ x) (hy : y ≤ x + 2 * t) (hk : n * k = x * y) : k < (Nat.sqrt n - 1) ^ 2 := by
  have r2 := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) n)
  have r24 : (24 : ℝ) ≤ √(n : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    have : (576 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hs : √(n : ℝ) < (Nat.sqrt n : ℝ) + 1 := by
    rw [Real.sqrt_lt' (by positivity)]
    have := Nat.lt_succ_sqrt n
    have h' : n < (Nat.sqrt n + 1) ^ 2 := by rw [sq]; exact this
    exact_mod_cast h'
  set r := √(n : ℝ)
  have htR : (t : ℝ) * t ≤ x := by exact_mod_cast ht
  have hyR : (y : ℝ) ≤ x + 2 * t := by exact_mod_cast hy
  have hkR : (n : ℝ) * k = x * y := by exact_mod_cast hk
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have htr : (t : ℝ) < r := by
    by_contra hc
    nlinarith [not_lt.mp hc]
  have hxt : (x : ℝ) + t < r * (r - 2) := by nlinarith
  have hxy : (x : ℝ) * y ≤ (x + t) * (x + t) := by nlinarith [mul_le_mul_of_nonneg_left hyR hx0]
  have hlt : ((x : ℝ) + t) * (x + t) < (r * (r - 2)) * (r * (r - 2)) :=
    mul_self_lt_mul_self (by linarith) hxt
  have hk2 : (k : ℝ) < (r - 2) * (r - 2) := by
    have hr2 : 0 < r * r := by nlinarith
    have : (r * r) * k < (r * r) * ((r - 2) * (r - 2)) := by
      rw [r2, hkR, ← r2]; nlinarith
    exact lt_of_mul_lt_mul_left this hr2.le
  have hs1 : 1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
  have hfin : (k : ℝ) < ((Nat.sqrt n : ℝ) - 1) * ((Nat.sqrt n : ℝ) - 1) := by nlinarith
  have hc : ((((Nat.sqrt n - 1) ^ 2 : ℕ)) : ℝ) = ((Nat.sqrt n : ℝ) - 1) * ((Nat.sqrt n : ℝ) - 1) := by
    rw [Nat.cast_pow, Nat.cast_sub hs1]; push_cast; ring
  rw [← hc] at hfin
  exact_mod_cast hfin

/-- **Branch 1a**: `t² ≤ x < t² + t`, with `y = a ⌊(t² - 1)/a⌋` and `(p, q) = (y, x)`. -/
theorem case1a {a b v t : ℕ} (ha : 2 ≤ a) (hn : 576 ≤ a * b) (hv : 1 ≤ v)
    (hfact : ((b * v : ℕ) : ℝ) ≤ ((a * b : ℕ) : ℝ) - 3 * √((a * b : ℕ) : ℝ))
    (hat : a ≤ t) (h1 : t * t ≤ b * v) (h2 : b * v < t * t + t) : Good (a * b) := by
  obtain ⟨w, hw⟩ : ∃ w, w = (t * t - 1) / a := ⟨_, rfl⟩
  have hdm := Nat.div_add_mod (t * t - 1) a
  have hmod := Nat.mod_lt (t * t - 1) (by omega : 0 < a)
  rw [← hw] at hdm
  have htt : a * a ≤ t * t := Nat.mul_le_mul hat hat
  have haa : 2 * a ≤ a * a := Nat.mul_le_mul_right a ha
  have hyu : a * w < t * t := by omega
  have hyl : t * t ≤ a * w + a := by omega
  have hypos : 0 < a * w := by omega
  have hw1 : 1 ≤ w := Nat.pos_of_mul_pos_left hypos |> fun h => h
  have hkey : (a * b) * (v * w) = (b * v) * (a * w) := by ring
  refine ⟨v * w, Nat.mul_pos hv hw1, size_case1 hn hfact h1 (by omega) hkey, ?_⟩
  rw [hkey, mul_comm]
  generalize b * v = x at *
  generalize a * w = y at *
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
  have e1 : (u + 1) * (u + 1) = u * u + 2 * u + 1 := by ring
  have e2 : (u + 2) * (u + 2) = u * u + 4 * u + 4 := by ring
  refine C_eq_one (t := u) hypos (by omega) ?_ (by omega) hyu h1 (by omega)
  -- gap: x - y ≤ t + a - 1 ≤ 2 u + 1
  obtain ⟨g, rfl⟩ : ∃ g, x = y + g := ⟨x - y, by omega⟩
  have g1 : g ≤ 2 * u + 1 := by omega
  have g2 : g * g ≤ (2 * u + 1) * (2 * u + 1) := Nat.mul_le_mul g1 g1
  have g3 : (2 * u + 1) * (2 * u + 1) = 4 * (u * u) + 4 * u + 1 := by ring
  have g4 : g * g + 1 < 2 * (y + (y + g)) := by omega
  have g5 : ((g : ℤ)) * g + 1 < 2 * (y + (y + g)) := by exact_mod_cast g4
  push_cast
  linarith [show ((y : ℤ) + g - y) ^ 2 = g * g by ring]

/-- **Branch 1b**: `t² + t ≤ x < (t + 1)²`, with `y = a ⌈(t + 1)²/a⌉` and `(p, q) = (x, y)`. -/
theorem case1b {a b v t : ℕ} (ha : 2 ≤ a) (hn : 576 ≤ a * b) (hv : 1 ≤ v)
    (hfact : ((b * v : ℕ) : ℝ) ≤ ((a * b : ℕ) : ℝ) - 3 * √((a * b : ℕ) : ℝ))
    (hat : a ≤ t) (h1 : t * t + t ≤ b * v) (h2 : b * v < (t + 1) * (t + 1)) : Good (a * b) := by
  obtain ⟨w, hw⟩ : ∃ w, w = ((t + 1) * (t + 1) + a - 1) / a := ⟨_, rfl⟩
  have hdm := Nat.div_add_mod ((t + 1) * (t + 1) + a - 1) a
  have hmod := Nat.mod_lt ((t + 1) * (t + 1) + a - 1) (by omega : 0 < a)
  rw [← hw] at hdm
  have hyl : (t + 1) * (t + 1) ≤ a * w := by omega
  have hyu : a * w < (t + 1) * (t + 1) + a := by omega
  have hypos : 0 < a * w := by omega
  have hw1 : 1 ≤ w := Nat.pos_of_mul_pos_left hypos |> fun h => h
  have hkey : (a * b) * (v * w) = (b * v) * (a * w) := by ring
  have hexp : (t + 1) * (t + 1) = t * t + 2 * t + 1 := by ring
  refine ⟨v * w, Nat.mul_pos hv hw1,
    size_case1 hn hfact (by omega : t * t ≤ b * v) (by omega) hkey, ?_⟩
  rw [hkey]
  generalize b * v = x at *
  generalize a * w = y at *
  refine C_eq_one (t := t) (by nlinarith) (by omega) ?_ (by omega) h2 hyl (by nlinarith)
  zify at *
  have g1 : (y : ℤ) - x ≤ 2 * t := by nlinarith
  have g0 : 0 ≤ (y : ℤ) - x := by nlinarith
  have g2 : ((y : ℤ) - x) ^ 2 ≤ (2 * t) ^ 2 := by nlinarith
  nlinarith

/-- **Case 1**: `x = b v ≥ a²`. -/
theorem case1 {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (hn : 576 ≤ a * b)
    (hx : a * a ≤ b * max 1 (a - 3)) : Good (a * b) := by
  have hf := fact ha hab hn
  have hv : 1 ≤ max 1 (a - 3) := le_max_left _ _
  generalize max 1 (a - 3) = v at *
  have hat : a ≤ Nat.sqrt (b * v) := Nat.le_sqrt.mpr hx
  have h1 := Nat.sqrt_le (b * v)
  have h2 := Nat.lt_succ_sqrt (b * v)
  rcases Nat.lt_or_ge (b * v) (Nat.sqrt (b * v) * Nat.sqrt (b * v) + Nat.sqrt (b * v)) with h | h
  · exact case1a ha hn hv hf hat h1 h
  · exact case1b ha hn hv hf hat h h2

/-- **Case 2**, reduction: `x < a²` forces `a = m + 3` with `m ≥ 10` and `b = a + c`, `c ≤ 3`. -/
theorem case2_reduce {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (hn : 576 ≤ a * b)
    (hx : b * max 1 (a - 3) < a * a) : ∃ m c, 10 ≤ m ∧ c ≤ 3 ∧ a = m + 3 ∧ b = m + 3 + c := by
  have ha4 : 4 ≤ a := by
    by_contra hc
    have hv : max 1 (a - 3) = 1 := by omega
    rw [hv, mul_one] at hx
    have : a = 2 ∨ a = 3 := by omega
    rcases this with rfl | rfl <;> omega
  obtain ⟨m, rfl⟩ : ∃ m, a = m + 3 := ⟨a - 3, by omega⟩
  have hv : max 1 (m + 3 - 3) = m := by omega
  rw [hv] at hx
  have hm : 10 ≤ m := by
    by_contra hc
    have : m ≤ 9 := by omega
    interval_cases m <;> omega
  have hb : b ≤ m + 6 := by
    by_contra hc
    have : m + 7 ≤ b := by omega
    nlinarith
  exact ⟨m, b - (m + 3), hm, by omega, rfl, by omega⟩

theorem size_case2 {n m k : ℕ} (hn : (m + 3) * (m + 3) ≤ n) (hk : k < (m + 2) ^ 2) :
    k < (Nat.sqrt n - 1) ^ 2 := by
  have hs : m + 3 ≤ Nat.sqrt n := Nat.le_sqrt.mpr hn
  exact lt_of_lt_of_le hk (Nat.pow_le_pow_left (by omega) 2)

/-- Row `c = 0`: `n = a²`, `p = a(a-2)`, `q = a(a-1)`, `k = (a-2)(a-1)`; here `a = m + 3`. -/
theorem row0 {m : ℕ} (hm : 10 ≤ m) : Good ((m + 3) * (m + 3)) := by
  refine ⟨(m + 1) * (m + 2), by nlinarith, size_case2 le_rfl (by nlinarith), ?_⟩
  rw [show (m + 3) * (m + 3) * ((m + 1) * (m + 2)) = ((m + 3) * (m + 1)) * ((m + 3) * (m + 2)) by ring]
  refine C_eq_one (t := m + 1) (by positivity) (by nlinarith) ?_
    (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
  push_cast; nlinarith

/-- Row `c = 1`: `n = a(a+1)`, `p = (a+1)(a-3)`, `q = a(a-1)`, `k = (a-3)(a-1)`. -/
theorem row1 {m : ℕ} (hm : 10 ≤ m) : Good ((m + 3) * (m + 3 + 1)) := by
  refine ⟨m * (m + 2), by nlinarith, size_case2 (by nlinarith) (by nlinarith), ?_⟩
  rw [show (m + 3) * (m + 3 + 1) * (m * (m + 2)) = ((m + 4) * m) * ((m + 3) * (m + 2)) by ring]
  refine C_eq_one (t := m + 1) (by positivity) (by nlinarith) ?_
    (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
  push_cast; nlinarith

/-- Row `c = 2`: `n = a(a+2)`, `p = a² - 4`, `q = a²`, `k = a(a-2)`. -/
theorem row2 {m : ℕ} (hm : 10 ≤ m) : Good ((m + 3) * (m + 3 + 2)) := by
  refine ⟨(m + 3) * (m + 1), by nlinarith, size_case2 (by nlinarith) (by nlinarith), ?_⟩
  rw [show (m + 3) * (m + 3 + 2) * ((m + 3) * (m + 1)) = ((m + 1) * (m + 5)) * ((m + 3) * (m + 3)) by ring]
  refine C_eq_one (t := m + 2) (by positivity) (by nlinarith) ?_
    (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
  push_cast; nlinarith

/-- Row `c = 3`: `n = a(a+3)`, `p = a² - 9`, `q = a²`, `k = a(a-3)`. -/
theorem row3 {m : ℕ} (hm : 10 ≤ m) : Good ((m + 3) * (m + 3 + 3)) := by
  refine ⟨(m + 3) * m, by nlinarith, size_case2 (by nlinarith) (by nlinarith), ?_⟩
  rw [show (m + 3) * (m + 3 + 3) * ((m + 3) * m) = (m * (m + 6)) * ((m + 3) * (m + 3)) by ring]
  refine C_eq_one (t := m + 2) (by positivity) (by nlinarith) ?_
    (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
  push_cast; nlinarith

/-- **Case 2**: `x = b v < a²`. -/
theorem case2 {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (hn : 576 ≤ a * b)
    (hx : b * max 1 (a - 3) < a * a) : Good (a * b) := by
  obtain ⟨m, c, hm, hc, rfl, rfl⟩ := case2_reduce ha hab hn hx
  interval_cases c
  · exact row0 hm
  · exact row1 hm
  · exact row2 hm
  · exact row3 hm

/-- **Part B.** -/
theorem partB {n : ℕ} (hn : 576 ≤ n) (hc : ¬ n.Prime) : Good n := by
  obtain ⟨b, hb⟩ := n.minFac_dvd
  have ha : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
  have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hc
  generalize n.minFac = a at *
  subst hb
  have hab : a ≤ b := by
    by_contra h
    nlinarith
  rcases Nat.lt_or_ge (b * max 1 (a - 3)) (a * a) with h | h
  · exact case2 ha hab hn h
  · exact case1 ha hab hn h

end A381054

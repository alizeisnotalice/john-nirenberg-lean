module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Exact rational enclosures for real powers by raising to integer powers. -/

namespace JohnNirenberg.PowerBounds

theorem upper {x y r : ℝ} (m : ℤ) (n : ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hn : n ≠ 0) (hr : r * n = m) (h : x ^ m ≤ y ^ n) : x ^ r ≤ y := by
  apply le_of_pow_le_pow_left₀ hn hy
  rw [← Real.rpow_mul_natCast hx, hr, Real.rpow_intCast]
  exact h

theorem lower {x y r : ℝ} (m : ℤ) (n : ℕ) (hx : 0 ≤ x)
    (hn : n ≠ 0) (hr : r * n = m) (h : y ^ n ≤ x ^ m) : y ≤ x ^ r := by
  apply le_of_pow_le_pow_left₀ hn (Real.rpow_nonneg hx r)
  rw [← Real.rpow_mul_natCast hx, hr, Real.rpow_intCast]
  exact h

theorem two_one_64 : (2 : ℝ) ^ (1 / 64 : ℝ) ≤ 66250 / 65536 := by
  apply upper 1 64 <;> norm_num

theorem two_neg_three_eighths : (2 : ℝ) ^ (-(3 / 8) : ℝ) ≤ 50536 / 65536 := by
  apply upper (-3) 8 <;> norm_num

theorem two_neg_three_eighths_lower :
    50535 / 65536 ≤ (2 : ℝ) ^ (-(3 / 8) : ℝ) := by
  apply lower (-3) 8 <;> norm_num

theorem two_one_quarter : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 77936 / 65536 := by
  apply upper 1 4 <;> norm_num

theorem two_one_half : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 92682 / 65536 := by
  apply upper 1 2 <;> norm_num

end JohnNirenberg.PowerBounds

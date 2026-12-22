module

public import JohnNirenberg.Constants
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! Exact scalar constants in the parent estimate and in (24). -/
noncomputable section
namespace JohnNirenberg.Three
open PowerBounds

def b : ℝ := 2 ^ (-(11 / 2) : ℝ)
def k : ℝ := 3 / (1 - b)
def D : ℝ := k / 4
def K : ℝ := 7 + Real.sqrt 2
def η : ℝ := 5 / 128
def δ (m : ℕ) : ℝ := 1 / 2 ^ m
def σ : ℝ := 1 / 2 ^ 17
def massFloor : ℝ := (1 - 1 / 2 ^ 5) / 3
def errCeil : ℝ := 1 / 2 ^ 8
def budget : ℝ := D * massFloor - errCeil - 3 * k / L

theorem b_pos : 0 < b := Real.rpow_pos_of_pos (by norm_num) _
theorem b_lower : 1448 / 65536 ≤ b := by unfold b; apply lower (-11) 2 <;> norm_num
theorem b_upper : b ≤ 1449 / 65536 := by unfold b; apply upper (-11) 2 <;> norm_num
theorem b_lt_one : b < 1 := b_upper.trans_lt (by norm_num)
theorem k_pos : 0 < k := div_pos (by norm_num) (sub_pos.mpr b_lt_one)
theorem D_pos : 0 < D := div_pos k_pos (by norm_num)
theorem K_pos : 0 < K := by unfold K; positivity
theorem K_upper : K ≤ 7 + 92682 / 65536 := by
  rw [K, Real.sqrt_eq_rpow]
  exact add_le_add_right two_one_half _
theorem k_lower : 201050 / 65536 ≤ k := by
  apply (le_div_iff₀ (sub_pos.mpr b_lt_one)).mpr
  linarith [b_lower]
theorem k_upper : k ≤ 201054 / 65536 := by
  apply (div_le_iff₀ (sub_pos.mpr b_lt_one)).mpr
  linarith [b_upper]
theorem budget_pos : 0 < budget := by
  unfold budget D massFloor errCeil L
  linarith [k_lower]

/-- The coefficient comparison in (24), retaining the exact Haar factor. -/
theorem packing_coeff : K * b / budget ≤ coeff := by
  apply (div_le_iff₀ budget_pos).mpr
  refine (mul_le_mul K_upper b_upper b_pos.le (by norm_num)).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right two_neg_three_eighths_lower budget_pos.le)
  unfold budget D massFloor errCeil L
  linarith [k_lower]

theorem k_square_bound : k^2 / b < 448 := by
  apply (div_lt_iff₀ b_pos).mpr
  have hk := pow_le_pow_left₀ k_pos.le k_upper 2
  linarith [b_lower]

def error (m : ℕ) : ℝ :=
  k ^ 2 * δ m / b * (2 + 3 * η * Real.log (b / (δ m)^2))

theorem log_bound (m : ℕ) (hm : m ≤ 21) : Real.log (b / (δ m)^2) < 30 := by
  have hδ : 0 < δ m := by unfold δ; positivity
  rw [Real.log_div b_pos.ne' (pow_pos hδ 2).ne', Real.log_pow, δ, one_div, Real.log_inv,
    Real.log_pow, b, Real.log_rpow (by norm_num : (0:ℝ) < 2)]
  have hm' : (m : ℝ) ≤ 21 := by exact_mod_cast hm
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  nlinarith [Real.log_two_lt_d9, mul_le_mul_of_nonneg_right hm' hl.le]

theorem error_bound (m : ℕ) (hm : m ≤ 21) :
    error m ≤ 448 * δ m * (2 + 3 * η * 30) := by
  have hδ : 0 < δ m := by unfold δ; positivity
  have hb := b_pos
  unfold error
  rw [show k ^ 2 * δ m / b = k ^ 2 / b * δ m by ring]
  apply le_trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_left (log_bound m hm).le
      (by norm_num [η] : 0 ≤ 3 * η)) 2) (by positivity))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right k_square_bound.le hδ.le)
    (by norm_num [η])

theorem weighted_error :
    error 19 / 2 + error 20 / 4 + error 21 / 4 ≤ errCeil := by
  have h₁ := error_bound 19 (by decide)
  have h₂ := error_bound 20 (by decide)
  have h₃ := error_bound 21 (by decide)
  norm_num [δ, η, errCeil] at h₁ h₂ h₃ ⊢
  linarith

end JohnNirenberg.Three

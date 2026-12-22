module

public import JohnNirenberg.ScalarRatio
public import JohnNirenberg.Budget

@[expose] public section

/-! Two supporting lines for log, split at 5/4, prove the remaining
numerical comparison in (17) without approximating a stationary point. -/
noncomputable section
namespace JohnNirenberg.Three.Scalar
open Real
variable {v : ℝ}

lemma log_line (hv : 0 < v) (n : ℕ) {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (he : 2^n * r * a^2 = 448) :
    v * log (448/v^2) ≤ v * (n * log 2 + (r-1)) + 2 * (a-v) := by
  have eq : 448/v^2 = 2^n * r * (a/v)^2 := by rw [div_pow, ← mul_div_assoc, he]
  rw [eq, log_mul (by positivity) (by positivity), log_mul (by positivity) hr.ne',
    log_pow, log_pow]
  push_cast
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos ha hv)) hv.le
  rw [mul_sub, mul_div_cancel₀ _ hv.ne'] at h
  linarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hr) hv.le]

lemma log_upper (hv : 0 < v) (hu : v ≤ 3) :
    24*v*(15/64)*log (448/v^2) ≤ 24*v+12-v^2 := by
  have hl : log 2 ≤ 694/1000 := by linarith [Real.log_two_lt_d9]
  have ha := mul_le_mul_of_nonneg_left hl hv.le
  rcases le_total v (5/4) with h|h
  · have he := log_line hv 9 (a := 1) (r := 7/8) (by norm_num) (by norm_num) (by norm_num)
    push_cast at he
    linarith [mul_nonneg hv.le (sub_nonneg.mpr h)]
  · have he := log_line hv 8 (a := 3/2) (r := 7/9) (by norm_num) (by norm_num) (by norm_num)
    push_cast at he
    linarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hu)]

lemma log_ratio {z : ℝ} (hz : 0 < z) (he : v = k/b*z) :
    log (b/z^2) ≤ log (448/v^2) := by
  have hb := b_pos
  apply log_le_log (by positivity)
  have h : b/z^2 = (k^2/b)/v^2 := by
    rw [he]
    have hk := k_pos
    field_simp
  rw [h]
  exact div_le_div_of_nonneg_right k_square_bound.le (sq_nonneg _)

theorem comparison {z : ℝ} (hz : 0 < z) (hv : 0 < v) (hu : v ≤ 3) (he : v = k/b*z) :
    (15/64)*log (b/z^2)*(1+exp (-v)^2)*(1-exp (-v))^2 ≤ 1-(1+v)*exp (-v)^2 := by
  have h := (mul_le_mul_of_nonneg_left (log_ratio hz he)
    (show 0 ≤ 24*v*(15/64) by positivity)).trans (log_upper hv hu)
  apply (mul_le_mul_iff_right₀ (show 0 < 24*v by positivity)).mp
  apply le_trans _ (ratio hv.le hu)
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity)) (sq_nonneg _)

end JohnNirenberg.Three.Scalar

module

public import JohnNirenberg.TangentShift

@[expose] public section

/-! The uniform tangent comparison (7). -/
noncomputable section
namespace JohnNirenberg.Three
open Masks Mesh Set Tangent

theorem tangent {t x A : ℝ} (ht : 0 < t) (ha : 0 < A) (ha' : A ≤ 7/8)
    (hrt : t ≤ A^2/2^15) (hrs : σ ≤ A^2/(3*2^11)) (hx : x ∈ Icc (0:ℝ) 1)
    (hl : 147/128*t ≤ x) :
    Φ x ≤ star * (C A*A^(3/5:ℝ)*(x-t) + D₀ A*A^(-2/5:ℝ)*clip σ x^(3/2:ℝ)) := by
  have hxp : 0 < x := by linarith
  have hc : 0 ≤ C A := le_trans (by norm_num) (C_lower ha')
  have hd := D₀_nonneg ha.le
  have hp := clip_nonneg σ x
  have ht' : 0 ≤ x-t := by linarith
  have hfull : C A*A^(3/5:ℝ)*(x-t) + D₀ A*A^(-2/5:ℝ)*clip σ x^(3/2:ℝ) ≤
      star * (C A*A^(3/5:ℝ)*(x-t) + D₀ A*A^(-2/5:ℝ)*clip σ x^(3/2:ℝ)) :=
    le_mul_of_one_le_left (by positivity) star_one
  rcases le_total x (A^2/32) with hr|hr
  · exact ((small ha ha' ht hrt hx hl hr).trans (le_add_of_nonneg_right (by positivity))).trans hfull
  obtain ⟨w, hw, he⟩ := tangent_variable x ha
  rw [phi_eq hxp ha hw he]
  rcases le_total w (9/10) with hm|hm
  · apply le_trans _ hfull
    apply le_trans (mul_le_mul_of_nonneg_left (middle hw hm ha ha') (by positivity))
    exact translated hxp ha ha' he (by linarith) (by norm_num) (by linarith)
  · have hu : A*w^5 ≤ 1 := by
      rw [← he]
      exact Real.sqrt_le_one.mpr hx.2
    have hlx : A^2/3 ≤ x := by
      have hh : 1/3 ≤ w^10 := (show (1:ℝ)/3 ≤ (9/10)^10 by norm_num).trans
        (pow_le_pow_left₀ (by norm_num) hm 10)
      have hsq := Real.sq_sqrt hx.1
      rw [he] at hsq
      linarith [mul_le_mul_of_nonneg_left hh (sq_nonneg A)]
    apply le_trans (mul_le_mul_of_nonneg_left (large hw ha ha' hu) (by positivity))
    rw [mul_left_comm _ star]
    exact mul_le_mul_of_nonneg_left (translated hxp ha ha' he
      (by linarith) (by norm_num) (by linarith)) star_pos.le

end JohnNirenberg.Three

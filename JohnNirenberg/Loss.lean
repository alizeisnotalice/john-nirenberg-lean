module

public import JohnNirenberg.Rows.Grid19
public import JohnNirenberg.Rows.Grid20
public import JohnNirenberg.Rows.Grid21

@[expose] public section

/-! The sharp scalar majorant in (10) and a dyadic margin for stopping after
finitely many observations. -/
noncomputable section
namespace JohnNirenberg.Three
open Masks Grid

def loss : ℝ := 2 / (3 * Real.sqrt (3*(b-σ)))
def slack : ℝ := 1 / 2^10

lemma slack_pos : 0 < slack := by norm_num [slack]
lemma σ_lt_b : σ < b := by unfold σ; linarith [b_lower]
lemma loss_pos : 0 < loss := by
  have := sub_pos.mpr σ_lt_b
  unfold loss
  positivity

lemma loss_bound (x : ℝ) : clip b x ≤ loss * clip σ x^(3/2:ℝ) := by
  have h := clip_nonneg σ x
  have ha := sub_pos.mpr σ_lt_b
  have hg := loss_pos
  rcases le_total x b with hx|hx
  · rw [clip, max_eq_right (sub_nonpos.mpr hx)]
    positivity
  have hs : 0 ≤ x-σ := by linarith
  have hb := sub_nonneg.mpr hx
  have hr := Real.sqrt_pos_of_pos (show 0 < 3*(b-σ) by positivity)
  rw [clip, clip, max_eq_left hb, max_eq_left hs, loss, div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
    ← Real.rpow_mul_natCast hs, show (3/2:ℝ)*(↑(2:ℕ)) = ↑(3:ℕ) by norm_num, Real.rpow_natCast]
  have h₁ := mul_nonneg (sq_nonneg (x-b-2*(b-σ))) (show 0 ≤ 4*(x-b)+(b-σ) by linarith)
  linear_combination h₁

lemma loss_upper : loss ≤ 10609/4096 := by
  have ha := sub_pos.mpr σ_lt_b
  rw [loss, div_le_iff₀ (by positivity)]
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  unfold σ
  linarith [b_lower]

theorem weighted_loss : massFloor + slack +
    loss * (endpoint 19 / 2 + endpoint 20 / 4 + endpoint 21 / 4) ≤ 1-b := by
  have upper (m v : ℕ)
      (h : Mesh.powerOK (1/2) (index m (length m)) 640 ⟨0,(v:ℚ)/2^14⟩) :
      endpoint m ≤ (v:ℝ)/2^14 := by
    have hu := (Mesh.power_sound h).2
    push_cast at hu
    exact hu
  have h₁ := upper 19 4419 (by decide +kernel)
  have h₂ := upper 20 4030 (by decide +kernel)
  have h₃ := upper 21 3676 (by decide +kernel)
  have h := mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (div_le_div_of_nonneg_right h₁ zero_le_two)
    (div_le_div_of_nonneg_right h₂ (by norm_num : (0:ℝ) ≤ 4)))
    (div_le_div_of_nonneg_right h₃ (by norm_num : (0:ℝ) ≤ 4))) loss_pos.le
  norm_num [massFloor,slack] at h ⊢
  linarith [loss_upper, b_upper]

theorem grid_bound {d m : ℕ} {u : Sign d → ℝ} (hu : Boolean u)
    (hm : 19 ≤ m ∧ m ≤ 21) (v : Mask d) (n : ℕ) :
    acc n (flow u (δ m) σ (3/2)) v ≤ endpoint m * project u v := by
  apply final_bound (by omega) _ hu
  rcases (show m = 19 ∨ m = 20 ∨ m = 21 by omega) with h|h|h
  · exact h.symm ▸ valid_19
  · exact h.symm ▸ valid_20
  · exact h.symm ▸ valid_21

end JohnNirenberg.Three

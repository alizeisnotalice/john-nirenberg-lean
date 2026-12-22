module

public import JohnNirenberg.Observation
public import JohnNirenberg.Budget

@[expose] public section

/-! Algebraic form of the tangent in (7), with w⁵ = √x / A.
The factor (w-1)² gives a quantitative margin below the point of tangency. -/
noncomputable section
namespace JohnNirenberg.Three
open Mesh

def C (A : ℝ) : ℝ := 2/5 * (1-ε) - 3/5 * ε * A
def D₀ (A : ℝ) : ℝ := 3/5 * (1-ε) + 8/5 * ε * A
def star : ℝ := 1+1/2^10

lemma star_one : 1 ≤ star := by norm_num [star]
lemma star_pos : 0 < star := zero_lt_one.trans_le star_one
lemma σ_pos : 0 < σ := by norm_num [σ]
lemma ε_upper : ε ≤ 1/22 := by
  unfold ε
  apply PowerBounds.upper 1 2 <;> norm_num

lemma C_lower {A : ℝ} (hA : A ≤ 7/8) : 5/14 ≤ C A := by
  unfold C
  linarith [mul_le_mul_of_nonneg_left hA eps_pos.le, ε_upper]

lemma C_upper {A : ℝ} (hA : 0 ≤ A) : C A ≤ 2/5 := by
  unfold C
  linarith [mul_nonneg eps_pos.le hA, eps_pos]

lemma D₀_nonneg {A : ℝ} (hA : 0 ≤ A) : 0 ≤ D₀ A :=
  add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr eps_le))
    (mul_nonneg (mul_nonneg (by norm_num) eps_pos.le) hA)

lemma D₀_upper {A : ℝ} (hA : A ≤ 7/8) : D₀ A ≤ 2/3 := by
  unfold D₀
  linarith [mul_le_mul_of_nonneg_left hA eps_pos.le, ε_upper]

namespace Tangent
variable {w A : ℝ}
def P (w : ℝ) := 2+4*w+6*w^2+3*w^3
def R (w : ℝ) := 3+6*w+9*w^2+12*w^3+15*w^4+10*w^5+5*w^6

lemma gap (w A : ℝ) :
    C A + D₀ A*w^5 - w^3*(1-ε+ε*(A*w^5)) =
    (w-1)^2*((1-ε)*P w - ε*A*R w)/5 := by
  unfold C D₀ P R
  ring

lemma low {A : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) (ha : A ≤ 1) :
    7/20 * (w-1)^2 ≤ C A + D₀ A*w^5 - w^3*(1-ε+ε*(A*w^5)) := by
  have hp : 2+4*w ≤ P w := by
    unfold P
    linarith [sq_nonneg w, pow_nonneg hw 3]
  have hr : R w ≤ 3+57*w := by
    unfold R
    linarith [pow_le_of_le_one hw hw' (by decide : 2 ≠ 0),
      pow_le_of_le_one hw hw' (by decide : 3 ≠ 0), pow_le_of_le_one hw hw' (by decide : 4 ≠ 0),
      pow_le_of_le_one hw hw' (by decide : 5 ≠ 0), pow_le_of_le_one hw hw' (by decide : 6 ≠ 0)]
  have hl := mul_le_mul (show 21/22 ≤ 1-ε by linarith [ε_upper]) hp
    (by positivity) (sub_nonneg.mpr eps_le)
  have hu := mul_le_mul (show ε*A ≤ 1/22 by
      linarith [mul_le_mul_of_nonneg_left ha eps_pos.le, ε_upper])
    hr (by unfold R; positivity) (by norm_num)
  have he : 7/4 ≤ (1-ε)*P w - ε*A*R w := by linarith
  rw [gap]
  linarith [mul_le_mul_of_nonneg_left he (sq_nonneg (w-1))]

lemma high (hw : 1 ≤ w) (ha : 0 ≤ A) (hm : A*w^5 ≤ 1) :
    0 ≤ C A + D₀ A*w^5 - w^3*(1-ε+ε*(A*w^5)) := by
  have hw₀ := zero_le_one.trans hw
  have hp : 3*w ≤ P w := by unfold P; linarith [sq_nonneg w, pow_nonneg hw₀ 3]
  have hr : R w ≤ 60*w^6 := by
    unfold R
    linarith [one_le_pow₀ hw (n := 6), pow_le_pow_right₀ hw (by decide : 1 ≤ 6),
      pow_le_pow_right₀ hw (by decide : 2 ≤ 6), pow_le_pow_right₀ hw (by decide : 3 ≤ 6),
      pow_le_pow_right₀ hw (by decide : 4 ≤ 6), pow_le_pow_right₀ hw (by decide : 5 ≤ 6)]
  have hb : A*R w ≤ 60*w := by
    linarith [mul_le_mul_of_nonneg_left hr ha, mul_le_mul_of_nonneg_right hm hw₀]
  have hl := mul_le_mul (show 21/22 ≤ 1-ε by linarith [ε_upper]) hp
    (by positivity) (sub_nonneg.mpr eps_le)
  have hu := mul_le_mul ε_upper hb (by unfold R; positivity) (by norm_num)
  rw [gap]
  exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by norm_num)

lemma support (hw : 0 ≤ w) (ha : 0 ≤ A) (ha' : A ≤ 1) (hm : A*w^5 ≤ 1) :
    w^3*(1-ε+ε*(A*w^5)) ≤ C A + D₀ A*w^5 := by
  rcases le_total w 1 with h|h
  · exact sub_nonneg.mp ((by positivity : 0 ≤ 7/20 * (w-1)^2).trans (low hw h ha'))
  · exact sub_nonneg.mp (high h ha hm)

end Tangent
end JohnNirenberg.Three

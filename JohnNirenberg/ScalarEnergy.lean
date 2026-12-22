module

public import JohnNirenberg.ScalarLog
public import JohnNirenberg.Potential

@[expose] public section

/-! Damping, pointwise energy and the scalar inequality (16).
Writing the exponential factors as squares keeps the subsequent recursion finite. -/
noncomputable section
namespace JohnNirenberg.Three
open Set Real

def ρ := k/b
def damp (x : ℝ) := exp (-(ρ*x))
def gain (x : ℝ) := 1 - damp x
def charge (z : ℝ) := 3/2 * (gain z)^2 * (1 + (damp z)^2) * log (b / z^2)

variable {x y z : ℝ}

lemma ρ_pos : 0 < ρ := div_pos k_pos b_pos
lemma η_pos : 0 < η := by norm_num [η]
lemma damp_zero : damp 0 = 1 := by simp [damp]
lemma gain_zero : gain 0 = 0 := by simp [gain, damp_zero]
lemma charge_zero : charge 0 = 0 := by simp [charge, gain_zero]

lemma damp_add (x y : ℝ) : damp (x+y) = damp x * damp y := by
  rw [damp, mul_add, neg_add, exp_add]
  rfl

lemma damp_pos (x : ℝ) : 0 < damp x := exp_pos _
lemma damp_anti (h : x ≤ y) : damp y ≤ damp x :=
  Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left h ρ_pos.le))
lemma damp_le (hx : 0 ≤ x) : damp x ≤ 1 := (damp_anti hx).trans_eq damp_zero
lemma damp_sq (hx : 0 ≤ x) : damp x ^ 2 ≤ 1 := pow_le_one₀ (damp_pos _).le (damp_le hx)
lemma gain_nonneg (hx : 0 ≤ x) : 0 ≤ gain x := sub_nonneg.mpr (damp_le hx)
lemma gain_mono (h : x ≤ y) : gain x ≤ gain y := sub_le_sub_left (damp_anti h) _
lemma gain_le (x : ℝ) : gain x ≤ ρ*x := by
  rw [gain, damp]
  linarith [add_one_le_exp (-(ρ*x))]

lemma gain_diff (hx : 0 ≤ x) (h : x ≤ y) : gain y - gain x ≤ ρ * (y-x) := by
  have he : gain y - gain x = damp x * gain (y-x) := by
    unfold gain
    rw [mul_sub, mul_one, ← damp_add, add_sub_cancel]
    ring
  rw [he]
  exact (mul_le_of_le_one_left (gain_nonneg (sub_nonneg.mpr h)) (damp_le hx)).trans (gain_le _)

lemma gain_square_diff (hx : 0 ≤ x) (h : x ≤ y) :
    gain y ^ 2 - gain x ^ 2 ≤ ρ^2 * (y^2 - x^2) := by
  have h₁ := gain_diff hx h
  have h₂ := add_le_add (gain_le y) (gain_le x)
  have hp := mul_le_mul h₁ h₂ (add_nonneg (gain_nonneg (hx.trans h)) (gain_nonneg hx))
    (mul_nonneg ρ_pos.le (sub_nonneg.mpr h))
  linear_combination hp

lemma charge_nonneg (hz : z ∈ Icc (0:ℝ) (b*(1-b))) : 0 ≤ charge z := by
  rcases hz.1.eq_or_lt with h|h
  · rw [← h, charge_zero]
  have h₁ : z ≤ b := hz.2.trans (mul_le_of_le_one_right b_pos.le (by linarith [b_pos]))
  have h₂ := pow_le_of_le_one h.le (h₁.trans b_lt_one.le) (by decide : 2 ≠ 0)
  have h₃ := Real.log_nonneg ((one_le_div (pow_pos h 2)).mpr (h₂.trans h₁))
  unfold charge
  positivity

lemma k_balance : k*(1-b) = 3 := div_mul_cancel₀ _ (sub_pos.mpr b_lt_one).ne'

theorem scalar_energy (hz : z ∈ Icc (0:ℝ) (b*(1-b))) :
    η * charge z + D/b * (b*(1-b)*(1-damp z^2) + z*damp z^2) ≤ 1-damp z^2 := by
  rcases hz.1.eq_or_lt with he|h
  · rw [← he, charge_zero, damp_zero]
    norm_num
  have hv := mul_pos ρ_pos h
  have hb := b_pos.ne'
  have hu : ρ*z ≤ 3 := by
    apply le_trans (mul_le_mul_of_nonneg_left hz.2 ρ_pos.le)
    rw [ρ, ← mul_assoc, div_mul_cancel₀ _ hb, k_balance]
  have hc := Scalar.comparison h hv hu rfl
  change (15/64)*log (b/z^2)*(1+damp z^2)*(1-damp z)^2 ≤ 1-(1+ρ*z)*damp z^2 at hc
  have hd : D/b * (b*(1-b)) = 3/4 := by
    rw [← mul_assoc, div_mul_cancel₀ _ hb, D, div_mul_eq_mul_div, k_balance]
  have he : D/b * z = ρ*z/4 := by unfold D ρ; ring
  rw [mul_add (D/b), ← mul_assoc (D/b) (b*(1-b)), hd, ← mul_assoc (D/b) z, he]
  unfold η charge gain
  linear_combination hc / 4

end JohnNirenberg.Three

module

public import JohnNirenberg.TangentSmall

@[expose] public section

/-! Lower bounds for the two translated powers in the tangent. -/
noncomputable section
namespace JohnNirenberg.Three.Tangent
open Mesh Masks Set
variable {w t x A : ℝ}

lemma shift_power {r : ℝ} (hx : 0 < x) (hr : r ≤ 1) (hs : σ ≤ r*x) :
    (1-3/2*r)*x^(3/2:ℝ) ≤ clip σ x ^ (3/2:ℝ) := by
  have hh := tangent_one (sub_nonneg.mpr hr) (by norm_num : (1:ℝ) ≤ 3/2)
  have hl : 1-3/2*r ≤ (1-r)^(3/2:ℝ) := by linarith
  have he : (1-r)*x ≤ clip σ x := le_trans (by linarith : (1-r)*x ≤ x-σ) (le_max_left _ _)
  apply le_trans (mul_le_mul_of_nonneg_right hl (Real.rpow_nonneg hx.le _))
  rw [← Real.mul_rpow (sub_nonneg.mpr hr) hx.le]
  exact Real.rpow_le_rpow (mul_nonneg (sub_nonneg.mpr hr) hx.le) he (by norm_num)

lemma tangent_variable (x : ℝ) (ha : 0 < A) :
    ∃ w : ℝ, 0 ≤ w ∧ Real.sqrt x = A*w^5 := by
  let v := Real.sqrt x / A
  have hv : 0 ≤ v := div_nonneg (Real.sqrt_nonneg _) ha.le
  refine ⟨v^(1/5:ℝ), Real.rpow_nonneg hv _, ?_⟩
  rw [← Real.rpow_mul_natCast hv, show (1/5:ℝ)*(↑(5:ℕ)) = 1 by norm_num, Real.rpow_one]
  exact (mul_div_cancel₀ _ ha.ne').symm

lemma phi_eq (hx : 0 < x) (ha : 0 < A) (hw : 0 ≤ w) (he : Real.sqrt x = A*w^5) :
    Φ x = (A^(3/5:ℝ)*x) * (w^3*(1-ε+ε*(A*w^5))) := by
  have hp : x^(3/10:ℝ) = A^(3/5:ℝ)*w^3 := by
    rw [show (3/10:ℝ) = (1/2)*(3/5) by norm_num, Real.rpow_mul hx.le, ← Real.sqrt_eq_rpow,
      he, Real.mul_rpow ha.le (pow_nonneg hw _), ← Real.rpow_natCast_mul hw,
      show (↑(5:ℕ):ℝ)*(3/5) = ↑(3:ℕ) by norm_num, Real.rpow_natCast]
  rw [Φ, z, ← Real.sqrt_eq_rpow, he, show (13/10:ℝ) = 3/10+1 by norm_num,
    Real.rpow_add_one' hx.le (by norm_num), hp]
  ring

lemma translated {r l : ℝ} (hx : 0 < x) (ha : 0 < A) (ha' : A ≤ 7/8)
    (he : Real.sqrt x = A*w^5) (hl : t ≤ l*x) (hr : r ≤ 1) (hs : σ ≤ r*x) :
    (A^(3/5:ℝ)*x) * ((1-l)*C A + (1-3/2*r)*D₀ A*w^5) ≤
      C A*A^(3/5:ℝ)*(x-t) + D₀ A*A^(-2/5:ℝ)*clip σ x^(3/2:ℝ) := by
  have hc : 0 ≤ C A := le_trans (by norm_num) (C_lower ha')
  have h₁ := mul_le_mul_of_nonneg_left (show (1-l)*x ≤ x-t by linarith)
    (mul_nonneg hc (Real.rpow_nonneg ha.le (3/5:ℝ)))
  have h₂ := mul_le_mul_of_nonneg_left (shift_power hx hr hs)
    (mul_nonneg (D₀_nonneg ha.le) (Real.rpow_nonneg ha.le (-2/5:ℝ)))
  have hp : A^(3/5:ℝ) = A^(-2/5:ℝ)*A := by
    rw [← Real.rpow_add_one ha.ne', show (-2/5:ℝ)+1 = 3/5 by norm_num]
  have hpow : x^(3/2:ℝ) = A*w^5*x := by
    rw [show (3/2:ℝ) = 1/2+1 by norm_num, Real.rpow_add_one hx.ne', ← Real.sqrt_eq_rpow, he]
  rw [hpow] at h₂
  rw [hp] at h₁ ⊢
  linear_combination h₁ + h₂

lemma middle (hw : 0 ≤ w) (hw' : w ≤ 9/10) (ha : 0 < A) (ha' : A ≤ 7/8) :
    w^3*(1-ε+ε*(A*w^5)) ≤
      (1-1/2^10)*C A + (1-3/2*(1/192))*D₀ A*w^5 := by
  have hg := low hw (by linarith) (show A ≤ 1 by linarith)
  have hg' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/10)
    (show 1/10 ≤ 1-w by linarith) 2
  have hu := mul_le_mul (D₀_upper ha') (pow_le_pow_left₀ hw hw' 5)
    (pow_nonneg hw _) (by norm_num)
  linarith [C_upper ha.le]

lemma large (hw : 0 ≤ w) (ha : 0 < A) (ha' : A ≤ 7/8) (hm : A*w^5 ≤ 1) :
    w^3*(1-ε+ε*(A*w^5)) ≤
      star * ((1-1/2^11)*C A + (1-3/2*(1/2^11))*D₀ A*w^5) := by
  apply le_trans (support hw ha.le (by linarith) hm)
  unfold star
  linarith [C_lower ha', mul_nonneg (D₀_nonneg ha.le) (pow_nonneg hw 5)]

end JohnNirenberg.Three.Tangent

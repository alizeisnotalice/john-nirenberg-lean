module

public import JohnNirenberg.EntropyTriple
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

/-! The symmetric exponential change is 8 cosh(v) sinh²(v/2).
Convexity of sinh replaces the power-series comparison for symmetric pairs. -/
noncomputable section
namespace JohnNirenberg.Three.Entropy
open Set Real

def swing (v t : ℝ) := (1-exp (-(v*t)))^2
def pair (v : ℝ) := swing v 1 + swing v (-1)

lemma pair_eq (v : ℝ) : pair v = 8 * cosh v * sinh (v/2)^2 := by
  have he : cosh v = 1 + 2*sinh (v/2)^2 := by
    have h := cosh_two_mul (v/2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
    linarith [cosh_sq_sub_sinh_sq (v/2)]
  have hi : exp v * exp (-v) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  calc
    pair v = 4 * cosh v * (cosh v-1) := by
      simp only [pair, swing, mul_one, mul_neg, neg_neg, cosh_eq]
      linear_combination -2 * hi
    _ = _ := by rw [he]; ring

lemma sinh_convex : ConvexOn ℝ (Ici 0) sinh := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (f' := cosh) (f'' := sinh) (convex_Ici _)
  · exact continuous_sinh.continuousOn
  · exact fun x _ => (hasDerivAt_sinh x).hasDerivWithinAt
  · exact fun x _ => (hasDerivAt_cosh x).hasDerivWithinAt
  · exact fun _ h => sinh_nonneg_iff.mpr (interior_subset h)

variable {v t s : ℝ}

lemma pair_lower (hv : 0 ≤ v) : 2 * v^2 ≤ pair v := by
  have h : 0 ≤ v/2 := by positivity
  have h₁ := pow_le_pow_left₀ h (self_le_sinh_iff.mpr h) 2
  have h₂ := mul_le_mul_of_nonneg_right (one_le_cosh v) (sq_nonneg (sinh (v/2)))
  rw [pair_eq]
  linarith

lemma pair_upper (hv : 0 ≤ v) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    swing v t + swing v (-t) ≤ t^2 * pair v := by
  have hx : 0 ≤ v*t/2 := by positivity
  have hy : 0 ≤ v/2 := by positivity
  have h₁ := sinh_convex.2 (show v/2 ∈ Ici (0:ℝ) from hy) (show (0:ℝ) ∈ Ici 0 from le_rfl)
    ht (sub_nonneg.mpr ht') (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, sinh_zero] at h₁
  rw [show t*(v/2) = v*t/2 by ring] at h₁
  have h₂ : cosh (v*t) ≤ cosh v := by
    rw [cosh_le_cosh, abs_of_nonneg (mul_nonneg hv ht), abs_of_nonneg hv]
    exact mul_le_of_le_one_right hv ht'
  have h₃ := mul_le_mul h₂ (pow_le_pow_left₀ (sinh_nonneg_iff.mpr hx) h₁ 2)
    (sq_nonneg _) (zero_le_one.trans (one_le_cosh v))
  have he : swing v t + swing v (-t) = pair (v*t) := by simp only [pair, swing, mul_neg, mul_one]
  rw [he, pair_eq, pair_eq]
  linear_combination 8*h₃

lemma positive_side (hv : 0 ≤ v) (ht : 0 ≤ t) (hs : t ≤ s) :
    swing v s - swing v t ≤ v^2 * (s^2 - t^2) := by
  let f := fun x => 1-exp (-(v*x))
  have hn (x : ℝ) (h : 0 ≤ x) : 0 ≤ f x :=
    sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hv h)))
  have hu (x : ℝ) : f x ≤ v*x := by unfold f; linarith [add_one_le_exp (-(v*x))]
  have he : f s - f t = exp (-(v*t)) * f (s-t) := by
    unfold f
    rw [mul_sub, mul_one, ← exp_add, show -(v*t) + -(v*(s-t)) = -(v*s) by ring]
    ring
  have hd : f s - f t ≤ v*(s-t) := by
    rw [he]
    exact (mul_le_of_le_one_left (hn _ (sub_nonneg.mpr hs))
      (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hv ht)))).trans (hu _)
  have hh := mul_le_mul hd (add_le_add (hu s) (hu t))
    (add_nonneg (hn _ (ht.trans hs)) (hn _ ht)) (mul_nonneg hv (sub_nonneg.mpr hs))
  change f s ^ 2 - f t ^ 2 ≤ _
  linear_combination hh

end JohnNirenberg.Three.Entropy

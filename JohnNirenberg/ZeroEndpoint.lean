module

public import JohnNirenberg.PowerShape
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow

@[expose] public section

/-! The endpoint x = 0 in (5c), proved directly by comparing the two
derivatives. Write A and B for the tenth roots of 1+h and 1-h. -/
noncomputable section
open Set
namespace JohnNirenberg.Mesh

private lemma two_mean {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ((x^2 + y^2) / 2)^2 ≤ ((x^9 + y^9) / 2) ^ (4/9 : ℝ) := by
  have hh := (convexOn_rpow (by norm_num : (1:ℝ) ≤ 9/2)).2
    (show x^2 ∈ Ici (0:ℝ) from sq_nonneg x)
    (show y^2 ∈ Ici (0:ℝ) from sq_nonneg y)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have he (v : ℝ) (hv : 0 ≤ v) : (v^2) ^ (9/2 : ℝ) = v^9 := by
    rw [← Real.rpow_natCast_mul hv, show (↑(2:ℕ) : ℝ) * (9/2) = ↑(9:ℕ) by norm_num,
      Real.rpow_natCast]
  simp only [smul_eq_mul, he x hx, he y hy] at hh
  rw [show 1/2*x^2+1/2*y^2 = (x^2+y^2)/2 by ring,
      show 1/2*x^9+1/2*y^9 = (x^9+y^9)/2 by ring] at hh
  have h := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hh
    (by norm_num : (0:ℝ) ≤ 4/9)
  rw [← Real.rpow_mul (by positivity), show (9/2:ℝ)*(4/9) = 2 by norm_num, Real.rpow_two] at h
  exact h

private lemma root_ineq {A B : ℝ} (hB : 0 < B) (hAB : B ≤ A) :
    A^3-B^3 ≤ 3 * ((A^9+B^9)/2)^(4/9:ℝ) * (B⁻¹ - A⁻¹) := by
  have hA := hB.trans_le hAB
  have hp : A * B ≤ (A^2+B^2)/2 := by nlinarith [sq_nonneg (A-B)]
  have hq : A^2+A*B+B^2 ≤ 3*((A^2+B^2)/2) := by linarith
  have hle : A*B*(A^2+A*B+B^2) ≤ 3 * ((A^9+B^9)/2)^(4/9:ℝ) := by
    apply (mul_le_mul hp hq (by positivity) (by positivity)).trans
    convert mul_le_mul_of_nonneg_left (two_mean hA.le hB.le) (by norm_num : (0:ℝ) ≤ 3)
      using 1
    ring
  have hh := mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr hAB)
  apply (mul_le_mul_iff_right₀ (mul_pos hA hB)).mp
  convert hh using 1
  · ring
  · field_simp

private lemma tenth {x : ℝ} (hx : 0 < x) :
    (x ^ (1/10:ℝ))^3 = x ^ (13/10-1:ℝ) ∧
    (x ^ (1/10:ℝ))^9 = x ^ (9/10:ℝ) ∧
    (x ^ (1/10:ℝ))⁻¹ = x ^ (9/10-1:ℝ) := by
  rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_mul_natCast hx.le, ← Real.rpow_neg hx.le]
  norm_num

private def base (h : ℝ) : ℝ := F (13/10) h + 3 * (F (9/10) h) ^ (13/9:ℝ)
private def slope (h : ℝ) : ℝ :=
  dF (13/10) h + 3 * (dF (9/10) h * (13/9) * (F (9/10) h) ^ (13/9-1:ℝ))

private lemma slope_nonpos {h : ℝ} (hh : h ∈ Ioo (0:ℝ) 1) : slope h ≤ 0 := by
  have hx : 0 < 1+h := by linarith [hh.1]
  have hy : 0 < 1-h := by linarith [hh.2]
  have h₁ := Real.rpow_pos_of_pos hy (1/10)
  have h₂ := Real.rpow_le_rpow hy.le (show 1-h ≤ 1+h by linarith [hh.1])
    (by norm_num : (0:ℝ) ≤ 1/10)
  have h₃ := root_ineq h₁ h₂
  obtain ⟨ha, hb, hc⟩ := tenth hx
  obtain ⟨hd, he, hf⟩ := tenth hy
  rw [ha, hb, hc, hd, he, hf] at h₃
  unfold slope dF F
  rw [show (13/9-1:ℝ) = 4/9 by norm_num]
  linear_combination 13/20 * h₃

theorem zero_endpoint {h : ℝ} (hh : h ∈ Icc (0:ℝ) 1) :
    F (13/10) h + 3 * (F (9/10) h) ^ (13/9:ℝ) ≤ 4 := by
  have ha : AntitoneOn base (Icc 0 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := slope) (convex_Icc 0 1)
    · exact ((F_continuous (by norm_num : (0:ℝ) ≤ 13/10)).add
        (continuous_const.mul ((F_continuous (by norm_num : (0:ℝ) ≤ 9/10)).rpow_const
          fun _ => Or.inr (by norm_num : (0:ℝ) ≤ 13/9)))).continuousOn
    · intro t ht
      rw [interior_Icc] at ht
      have ht' : t ∈ Ico (0:ℝ) 1 := ⟨ht.1.le,ht.2⟩
      have hp := (F_deriv (9/10) ht').rpow_const (p := 13/9) (Or.inr (by norm_num))
      exact ((F_deriv (13/10) ht').add (hp.const_mul 3)).hasDerivWithinAt
    · rw [interior_Icc]
      exact fun _ ht => slope_nonpos ht
  have h0 : base 0 = 4 := by norm_num [base,F_zero]
  exact (ha (left_mem_Icc.mpr zero_le_one) hh hh.1).trans h0.le

end JohnNirenberg.Mesh

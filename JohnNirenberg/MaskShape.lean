module

public import JohnNirenberg.PowerShape
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow

@[expose] public section

/-! Comparing normalized power increments in the one-coordinate case of (5). -/
noncomputable section
open Set
namespace JohnNirenberg.Mesh

variable {p q h : ℝ}

private lemma F_neg_compare (hpq : p ≤ q) (hq : q < 2) (hh : h ∈ Ico (0:ℝ) 1) :
    F (q-2) h ≤ F (p-2) h := by
  let t := (2-q)/(2-p)
  have hd : 0 < 2-p := by linarith
  have ht : 0 ≤ t := div_nonneg (by linarith) hd.le
  have ht' : t ≤ 1 := (div_le_one hd).mpr (by linarith)
  have he : (p-2)*t = q-2 := by unfold t; field_simp; ring
  have hlow : 1 ≤ F (p-2) h := by
    rw [← F_zero (p-2)]
    exact F_negative_power (by linarith) ⟨le_rfl,zero_lt_one⟩ hh hh.1
  apply le_trans _ (Real.rpow_le_self_of_one_le hlow ht')
  have hp₁ : 0 ≤ 1+h := by linarith [hh.1]
  have hp₂ : 0 ≤ 1-h := by linarith [hh.2]
  have hg := (Real.concaveOn_rpow ht ht').2
    (show (1+h)^(p-2) ∈ Ici (0:ℝ) from Real.rpow_nonneg hp₁ _)
    (show (1-h)^(p-2) ∈ Ici (0:ℝ) from Real.rpow_nonneg hp₂ _)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul, ← Real.rpow_mul hp₁, ← Real.rpow_mul hp₂, he] at hg
  unfold F
  convert hg using 1
  · ring
  · congr 1; ring

theorem normalized_increment (hp : 1 < p) (hpq : p ≤ q) (hq : q < 2)
    (hh : h ∈ Icc (0:ℝ) 1) :
    p*(p-1)*(F q h - 1) ≤ q*(q-1)*(F p h - 1) := by
  let g := fun t => q*(q-1)*dF p t - p*(p-1)*dF q t
  let f := fun t => q*(q-1)*F p t - p*(p-1)*F q t
  have h₀ : 0 < p := by linarith
  have h₁ : 0 < q := by linarith
  have hpos : 0 ≤ q*(q-1)*(p*(p-1)) :=
    mul_nonneg (mul_nonneg h₁.le (by linarith)) (mul_nonneg h₀.le (by linarith))
  have hg : MonotoneOn g (Ico 0 1) := by
    let g' := fun t => q*(q-1)*(p*(p-1)*F (p-2) t) - p*(p-1)*(q*(q-1)*F (q-2) t)
    have hg' : ∀ t ∈ Ico (0:ℝ) 1, HasDerivAt g (g' t) t := by
      intro t ht
      exact ((dF_deriv p ht).const_mul _).sub ((dF_deriv q ht).const_mul _)
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := g') (convex_Ico 0 1)
    · exact fun t ht => (hg' t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hg' t (interior_subset ht)).hasDerivWithinAt
    · intro t ht
      unfold g'
      linear_combination mul_le_mul_of_nonneg_left (F_neg_compare hpq hq (interior_subset ht)) hpos
  have hf : MonotoneOn f (Icc 0 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) (convex_Icc 0 1)
    · exact ((continuous_const.mul (F_continuous h₀.le)).sub
        (continuous_const.mul (F_continuous h₁.le))).continuousOn
    · intro t ht
      rw [interior_Icc] at ht
      exact (((F_deriv p ⟨ht.1.le,ht.2⟩).const_mul _).sub
        ((F_deriv q ⟨ht.1.le,ht.2⟩).const_mul _)).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hz : g 0 = 0 := by simp [g,dF]
      exact hz.ge.trans (hg ⟨le_rfl,zero_lt_one⟩ ⟨ht.1.le,ht.2⟩ ht.1.le)
  have hm := hf (left_mem_Icc.mpr zero_le_one) hh hh.1
  simp only [f,F_zero] at hm
  linear_combination hm

end JohnNirenberg.Mesh

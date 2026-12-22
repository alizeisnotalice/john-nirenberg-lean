module

public import JohnNirenberg.MaskParameters
public import JohnNirenberg.MaskShape
public import JohnNirenberg.MomentStep
public import JohnNirenberg.FiniteLp
public import Mathlib.Analysis.MeanInequalitiesPow

@[expose] public section

/-! The two extreme values of an unrevealed letter in the direct proof of (5). -/
noncomputable section
open Set
namespace JohnNirenberg.Masks

lemma tangent_one {a r : ℝ} (ha : 0 ≤ a) (hr : 1 ≤ r) :
    1 + r*(a-1) ≤ a^r := by
  have hp := zero_lt_one.trans_le hr
  have hi : 0 ≤ 1-r⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hr)
  have hw := Real.geom_mean_le_arith_mean2_weighted (inv_nonneg.mpr hp.le) hi
    (Real.rpow_nonneg ha r) zero_le_one (by ring)
  rw [Real.rpow_rpow_inv ha hp.ne', Real.one_rpow, mul_one, mul_one] at hw
  have hh := mul_le_mul_of_nonneg_left hw hp.le
  rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hp.ne', mul_sub, mul_inv_cancel₀ hp.ne'] at hh
  linarith

namespace Change
variable {s t : Icc (0:ℝ) 1} {p q : ℝ} (h : Change s t p q)
include h

lemma extreme_zero {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    s.val/2*(x^q+y^q) ≤ (t.val/2*(x^p+y^p))^(q/p) := by
  have ha := Real.rpow_nonneg hx p
  have hb := Real.rpow_nonneg hy p
  rw [Real.mul_rpow (div_nonneg t.property.1 zero_le_two) (add_nonneg ha hb)]
  have hh := Real.add_rpow_le_rpow_add ha hb h.ratio
  rw [h.power_eq hx, h.power_eq hy] at hh
  exact mul_le_mul h.rare hh (add_nonneg (Real.rpow_nonneg hx _) (Real.rpow_nonneg hy _))
    (Real.rpow_nonneg (div_nonneg t.property.1 zero_le_two) _)

lemma normalized {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    1+s.val*(Mesh.F q v-1) ≤ (1+t.val*(Mesh.F p v-1))^(q/p) := by
  have hm := Mesh.normalized_increment h.pgt h.ple (by linarith [h.qhi]) hv
  have hn : 0 ≤ Mesh.F p v := div_nonneg (add_nonneg
    (Real.rpow_nonneg (add_nonneg zero_le_one hv.1) _)
    (Real.rpow_nonneg (sub_nonneg.mpr hv.2) _)) zero_le_two
  have hb : 0 ≤ 1 + t.val*(Mesh.F p v-1) := by
    linarith [mul_nonneg t.property.1 hn, t.property.2]
  apply le_trans _ (tangent_one hb h.ratio)
  rw [add_sub_cancel_left, add_le_add_iff_left, div_mul_eq_mul_div, le_div_iff₀ h.ppos]
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr h.pgt)).mp
  have hs := mul_le_mul_of_nonneg_left hm h.spos.le
  linear_combination hs - q * (Mesh.F p v - 1) * h.balance

lemma extreme_ordered {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) :
    (1-s.val)*((x+y)/2)^q + s.val/2*(x^q+y^q) ≤
      ((1-t.val)*((x+y)/2)^p + t.val/2*(x^p+y^p))^(q/p) := by
  obtain ⟨v,hv,hx',hy'⟩ := Mesh.split_means hy hxy
  let a := (x+y)/2
  have ha : 0 ≤ a := by unfold a; linarith
  have hv₁ := add_nonneg zero_le_one hv.1
  have hv₂ := sub_nonneg.mpr hv.2
  have he (s r : ℝ) :
      (1-s)*a^r + s/2*(x^r+y^r) = a^r*(1+s*(Mesh.F r v-1)) := by
    have hx : x^r = a^r * (1+v)^r := by
      rw [← Real.mul_rpow ha hv₁, ← show x = a*(1+v) from hx']
    have hy : y^r = a^r * (1-v)^r := by
      rw [← Real.mul_rpow ha hv₂, ← show y = a*(1-v) from hy']
    rw [hx, hy, Mesh.F]
    ring
  have hn : 0 ≤ Mesh.F p v := div_nonneg (add_nonneg
    (Real.rpow_nonneg hv₁ _) (Real.rpow_nonneg hv₂ _)) zero_le_two
  have hb : 0 ≤ 1 + t.val*(Mesh.F p v-1) := by
    linarith [mul_nonneg t.property.1 hn, t.property.2]
  rw [he, he, Real.mul_rpow (Real.rpow_nonneg ha p) hb, h.power_eq ha]
  exact mul_le_mul_of_nonneg_left (h.normalized hv) (Real.rpow_nonneg ha _)

lemma extreme_mean {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (1-s.val)*((x+y)/2)^q + s.val/2*(x^q+y^q) ≤
      ((1-t.val)*((x+y)/2)^p + t.val/2*(x^p+y^p))^(q/p) := by
  rcases le_total y x with hxy | hyx
  · exact h.extreme_ordered hy hxy
  · rw [add_comm x y, add_comm (x^q), add_comm (x^p)]
    exact h.extreme_ordered hx hyx

end Change
end JohnNirenberg.Masks

module

public import JohnNirenberg.Masks
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Admissible change of retention and exponent in (5). -/
noncomputable section
open Set
namespace JohnNirenberg.Masks

structure Change (s t : Icc (0:ℝ) 1) (p q : ℝ) : Prop where
  start : 1/4 ≤ s.val
  retention : s.val ≤ t.val
  qlo : 1 < q
  qhi : q ≤ 3/2
  relation : p = 1 + s.val / t.val * (q-1)

namespace Change
variable {s t : Icc (0:ℝ) 1} {p q : ℝ} (h : Change s t p q)
include h

theorem spos : 0 < s.val := by linarith [h.start]
theorem tpos : 0 < t.val := h.spos.trans_le h.retention
theorem pgt : 1 < p := by
  rw [h.relation]
  exact lt_add_of_pos_right _ (mul_pos (div_pos h.spos h.tpos) (sub_pos.mpr h.qlo))

theorem ple : p ≤ q := by
  have hr := (div_le_one h.tpos).mpr h.retention
  have hh := mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr h.qlo.le)
  rw [h.relation]
  linarith

theorem ppos : 0 < p := zero_lt_one.trans h.pgt
theorem ratio : 1 ≤ q/p := (one_le_div h.ppos).mpr h.ple
theorem ratio_pos : 0 < q/p := zero_lt_one.trans_le h.ratio

theorem balance : t.val * (p-1) = s.val * (q-1) := by
  rw [h.relation]
  have ht := h.tpos.ne'
  field_simp
  ring

theorem power_eq {x : ℝ} (hx : 0 ≤ x) :
    (x^p)^(q/p) = x^q := by
  rw [← Real.rpow_mul hx, mul_div_cancel₀ _ h.ppos.ne']

/-- The extreme case where the unrevealed letter has value zero. -/
theorem rare : s.val/2 ≤ (t.val/2)^(q/p) := by
  have hs := h.spos
  have ht := h.tpos
  have hq := sub_nonneg.mpr h.qlo.le
  have hp := h.ppos
  have ha : 0 ≤ 1 - s.val/t.val := sub_nonneg.mpr ((div_le_one ht).mpr h.retention)
  have hb := Real.log_le_sub_one_of_pos (div_pos hs ht)
  have hs₂ : 0 < s.val/2 := by positivity
  have ht₂ : 0 < t.val/2 := by positivity
  have hd : Real.log (s.val/t.val) = Real.log (s.val/2) - Real.log (t.val/2) := by
    rw [Real.log_div hs.ne' ht.ne', Real.log_div hs.ne' (by norm_num),
      Real.log_div ht.ne' (by norm_num)]
    ring
  have hlo : -3 ≤ Real.log (s.val/2) := by
    have hl := Real.log_le_log (by norm_num : (0:ℝ) < 1/2^3)
      (show 1/2^3 ≤ s.val/2 by linarith [h.start])
    rw [one_div, Real.log_inv, Real.log_pow] at hl
    norm_num at hl
    linarith [Real.log_two_lt_d9]
  have hl : -(2+s.val/t.val) ≤ Real.log (t.val/2) := by linarith
  have hx : -p ≤ (q-1) * Real.log (t.val/2) := by
    have hb' := mul_le_mul_of_nonneg_left hl hq
    rw [h.relation]
    linarith [h.qhi]
  have hdiff : q-p = (1-s.val/t.val)*(q-1) := by rw [h.relation]; ring
  apply (Real.log_le_log_iff hs₂ (Real.rpow_pos_of_pos ht₂ (q/p))).mp
  rw [Real.log_rpow ht₂, div_mul_eq_mul_div, le_div_iff₀ hp]
  have h₁ := mul_le_mul_of_nonneg_left hb hp.le
  have h₂ := mul_le_mul_of_nonneg_left hx ha
  rw [← mul_assoc, ← hdiff] at h₂
  rw [hd] at h₁
  linear_combination h₁ + h₂

end Change
end JohnNirenberg.Masks

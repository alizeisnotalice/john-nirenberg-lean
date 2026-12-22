module

public import JohnNirenberg.MaskEndpoints

@[expose] public section

/-! Interpolate in the p-th power of the hidden value using Minkowski. -/
noncomputable section
open Set
namespace JohnNirenberg.Masks

def triple (x y c : ℝ) (a : Option Bool) : ℝ :=
  match a with
  | none => c
  | some true => x
  | some false => y

lemma triple_nonneg {x y c : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 ≤ c)
    (a : Option Bool) : 0 ≤ triple x y c a := by
  cases a with
  | none => exact hc
  | some b => cases b; exact hy; exact hx

namespace Change
variable {s t : Icc (0:ℝ) 1} {p q : ℝ} (h : Change s t p q)
include h

lemma lp_triple {x y c : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 ≤ c) :
    (letter s).lp (q/p) (fun a => (triple x y c a)^p) ≤
      (letter t).avg (fun a => (triple x y c a)^p) ↔
      (1-s.val)*c^q + s.val/2*(x^q+y^q) ≤
      ((1-t.val)*c^p + t.val/2*(x^p+y^p))^(q/p) := by
  have hn := triple_nonneg hx hy hc
  have hp (a) := Real.rpow_nonneg (hn a) p
  rw [Law.lp_le_iff_of_nonneg _ h.ratio_pos hp (Law.avg_nonneg _ hp)]
  simp only [letter_avg, triple, h.power_eq hx, h.power_eq hy, h.power_eq hc]

lemma interp {x y c : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 ≤ c)
    (hcm : c ≤ (x+y)/2) :
    (letter s).lp (q/p) (fun a => (triple x y c a)^p) ≤
      (letter t).avg (fun a => (triple x y c a)^p) := by
  let m := (x+y)/2
  let X (v : ℝ) (a : Option Bool) := (triple x y v a)^p
  have hm : 0 ≤ m := hc.trans hcm
  have hn {v} (hv : 0 ≤ v) (a) : 0 ≤ X v a :=
    Real.rpow_nonneg (triple_nonneg hx hy hv a) _
  have hb : (letter s).lp (q/p) (X 0) ≤ (letter t).avg (X 0) := by
    apply (h.lp_triple hx hy le_rfl).mpr
    rw [Real.zero_rpow (zero_lt_one.trans h.qlo).ne', Real.zero_rpow h.ppos.ne',
      mul_zero, mul_zero, zero_add, zero_add]
    exact h.extreme_zero hx hy
  have ht : (letter s).lp (q/p) (X m) ≤ (letter t).avg (X m) :=
    (h.lp_triple hx hy hm).mpr (h.extreme_mean hx hy)
  rcases hm.eq_or_lt with he | hpos
  · have hcz : c = 0 := le_antisymm (hcm.trans he.ge) hc
    rw [hcz]
    exact hb
  let z := c^p / m^p
  have hm' := Real.rpow_pos_of_pos hpos p
  have hz : 0 ≤ z := div_nonneg (Real.rpow_nonneg hc _) hm'.le
  have hw : 0 ≤ 1-z :=
    sub_nonneg.mpr ((div_le_one hm').mpr (Real.rpow_le_rpow hc hcm h.ppos.le))
  have he : X c = fun a => z * X m a + (1-z) * X 0 a := by
    funext a
    cases a with
    | none =>
      change c^p = c^p / m^p * m^p + (1-z) * (0:ℝ)^p
      rw [div_mul_cancel₀ _ hm'.ne', Real.zero_rpow h.ppos.ne', mul_zero, add_zero]
    | some b => cases b <;> simp only [X, triple] <;> ring
  change (letter s).lp _ (X c) ≤ (letter t).avg (X c)
  rw [he, Law.avg_add, Law.avg_smul, Law.avg_smul]
  apply le_trans ((letter s).lp_add h.ratio (fun a => mul_nonneg hz (hn hm a))
      (fun a => mul_nonneg hw (hn le_rfl a)))
  rw [Law.lp_smul _ h.ratio_pos hz (hn hm), Law.lp_smul _ h.ratio_pos hw (hn le_rfl)]
  exact add_le_add (mul_le_mul_of_nonneg_left ht hz) (mul_le_mul_of_nonneg_left hb hw)

/-- One-coordinate comparison. It only uses convexity at the missing letter. -/
theorem one_letter {X : Option Bool → ℝ} (hn : ∀ a, 0 ≤ X a)
    (hc : X none ≤ (X (some true)+X (some false))/2) :
    (letter s).avg (fun a => (X a)^q) ≤ ((letter t).avg (fun a => (X a)^p))^(q/p) := by
  have he : (fun a => (X a)^q) = fun a => ((X a)^p)^(q/p) :=
    funext fun a => (h.power_eq (hn a)).symm
  have hp (a) := Real.rpow_nonneg (hn a) p
  rw [he, ← Law.lp_le_iff_of_nonneg _ h.ratio_pos hp (Law.avg_nonneg _ hp)]
  have hx : triple (X (some true)) (X (some false)) (X none) = X := by
    funext a
    cases a with
    | none => rfl
    | some b => cases b <;> rfl
  simpa only [hx] using h.interp (hn (some true)) (hn (some false)) (hn none) hc

end Change
end JohnNirenberg.Masks

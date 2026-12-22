module

public import JohnNirenberg.ExpSandwich
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! A global fifth-degree lower bound for x log x. The difference has
second derivative (x-1)⁴/x and minimum zero at x = 1. -/
noncomputable section
namespace JohnNirenberg.Three.Entropy
open Set Real

def P (w : ℝ) := w + w^2/2 - w^3/6 + w^4/12 - w^5/20
def F (x : ℝ) := x * log x - P (x-1)
def F' (x : ℝ) := log x - (x-1) + (x-1)^2/2 - (x-1)^3/3 + (x-1)^4/4

lemma first {x : ℝ} (hx : 0 < x) : HasDerivAt F (F' x) x := by
  have hi := hasDerivAt_id' x
  have h := hi.sub_const 1
  have hd := ((((h.add ((h.pow 2).div_const 2)).sub ((h.pow 3).div_const 6)).add
    ((h.pow 4).div_const 12)).sub ((h.pow 5).div_const 20))
  convert (hi.mul (hasDerivAt_log hx.ne')).sub hd using 1
  · funext t; rfl
  · unfold F'
    simp only [Nat.cast_ofNat, Nat.reduceSub]
    field_simp
    ring

lemma second {x : ℝ} (hx : 0 < x) : HasDerivAt F' ((x-1)^4/x) x := by
  have h := (hasDerivAt_id' x).sub_const 1
  have hd := ((((hasDerivAt_log hx.ne').sub h).add ((h.pow 2).div_const 2)).sub
    ((h.pow 3).div_const 3)).add ((h.pow 4).div_const 4)
  convert hd using 1
  · funext t; rfl
  · simp only [Nat.cast_ofNat, Nat.reduceSub]
    field_simp
    ring

lemma convex : ConvexOn ℝ (Ioi 0) F := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (f' := F') (f'' := fun x => (x-1)^4/x)
    (convex_Ioi _)
  · exact fun _ hx => (first hx).continuousAt.continuousWithinAt
  · exact fun _ hx => (first (interior_subset hx)).hasDerivWithinAt
  · exact fun _ hx => (second (interior_subset hx)).hasDerivWithinAt
  · intro x hx
    exact div_nonneg (by positivity) (le_of_lt (show 0 < x from interior_subset hx))

theorem minorant {x : ℝ} (hx : 0 ≤ x) : P (x-1) ≤ x * log x := by
  rcases hx.eq_or_lt with he|hp
  · rw [← he]
    norm_num [P]
  have hd : derivWithin F (Ioi 1) 1 = 0 := by
    rw [(first zero_lt_one).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi _)]
    norm_num [F']
  have hm := convex.isMinOn_of_rightDeriv_eq_zero
    (by rw [isOpen_Ioi.interior_eq]; exact zero_lt_one) hd
  have he : F 1 = 0 := by norm_num [F,P]
  exact sub_nonneg.mp (he.ge.trans (hm hp))

end JohnNirenberg.Three.Entropy

module

public import JohnNirenberg.JumpStep

@[expose] public section

/-! A finite recursion for the weighted Haar energy of a single jump.
The polynomial below is the affine upper bound for the remaining series
in (22), written in terms of the position p in the current interval. -/
noncomputable section
namespace JohnNirenberg.Three.Tensor
open Set

def τ : ℝ := Real.sqrt 2
lemma τ_sq : τ^2 = 2 := Real.sq_sqrt (by norm_num)
lemma τ_pos : 0 < τ := Real.sqrt_pos_of_pos (by norm_num)
lemma τ_low : 7/5 ≤ τ := by nlinarith [τ_sq, τ_pos]
lemma τ_high : τ ≤ 17/12 := by nlinarith [τ_sq]
lemma τ_one : 1 ≤ τ := by linarith [τ_low]

def farBudget (w p : ℝ) := (w*(2*τ-2)-1)*V p + w*(2-τ)/3

variable {p w q : ℝ}

lemma V_nonneg (h : p ∈ Icc (0:ℝ) 1) : 0 ≤ V p := mul_nonneg h.1 (sub_nonneg.mpr h.2)
lemma V_upper (p : ℝ) : V p ≤ 1/4 := by unfold V; linarith [sq_nonneg (p-1/2)]

lemma far_terminal (hw : 1 ≤ w) (p : ℝ) : (w-1) * V p ≤ farBudget w p := by
  have h : (3-2*τ)*V p ≤ (2-τ)/3 := by
    linarith [mul_le_mul_of_nonneg_left (V_upper p) (show 0 ≤ 3-2*τ by linarith [τ_high]), τ_low]
  unfold farBudget
  linear_combination mul_le_mul_of_nonneg_left h (zero_le_one.trans hw)

lemma far_nonneg (hw : 1 ≤ w) (hp : p ∈ Icc (0:ℝ) 1) : 0 ≤ farBudget w p :=
  (mul_nonneg (sub_nonneg.mpr hw) (V_nonneg hp)).trans (far_terminal hw _)

lemma entry (hp : p ∈ Icc (0:ℝ) 1) : farBudget τ p ≤ η*(8+tent p) := by
  have he : farBudget τ p = (3-2*τ)*V p + 2*(τ-1)/3 := by
    unfold farBudget
    linear_combination (2*V p-1/3)*τ_sq
  have hV : V p = tent p * (1-tent p) := by
    unfold V tent
    rcases le_total p (1-p) with h|h
    · rw [min_eq_left h]
    · rw [min_eq_right h]; ring
  have ht : tent p ≤ 1/2 := by
    unfold tent
    linarith [min_le_left p (1-p),min_le_right p (1-p)]
  have hh := mul_le_mul_of_nonneg_right (show 3-2*τ ≤ 1/5 by linarith [τ_low]) (V_nonneg hp)
  rw [he, η]
  linarith [hV, τ_high, sq_nonneg (tent p - 2/5)]

lemma far_recursion (hw : 1 ≤ w) (h : V p + V q / 2 ≤ 1/3)
    (he : V p - V q / 2 = tent p ^ 2) :
    (w-1)*tent p^2 + farBudget (τ*w) q / 2 ≤ farBudget w p := by
  have h₀ : 0 ≤ w * (3-2*τ) :=
    mul_nonneg (zero_le_one.trans hw) (by linarith [τ_high])
  have hh := mul_le_mul_of_nonneg_left h h₀
  rw [← he]
  unfold farBudget
  linear_combination hh + (w * V q - w/6) * τ_sq

lemma far_left (hw : 1 ≤ w) (h : p ≤ 1/2) :
    (w-1)*tent p^2 + farBudget (τ*w) (2*p) / 2 ≤ farBudget w p := by
  apply far_recursion hw
  · unfold V
    linarith [sq_nonneg (3*p-1)]
  · rw [tent, min_eq_left (by linarith)]
    unfold V
    ring

lemma far_right (hw : 1 ≤ w) (h : 1/2 ≤ p) :
    (w-1)*tent p^2 + farBudget (τ*w) (2*p-1) / 2 ≤ farBudget w p := by
  apply far_recursion hw
  · unfold V
    linarith [sq_nonneg (3*p-2)]
  · rw [tent, min_eq_right (by linarith)]
    unfold V
    ring

end JohnNirenberg.Three.Tensor

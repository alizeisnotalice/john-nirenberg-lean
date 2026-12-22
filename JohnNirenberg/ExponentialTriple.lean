module

public import JohnNirenberg.Swing

@[expose] public section

/-! The second estimate of (13) and the combined bound for either marginal. -/
noncomputable section
namespace JohnNirenberg.Three.Entropy
open Real

def changeSq (v x : ℝ) := (exp (-(v*x)) - exp (-v))^2
def weight (v : ℝ) := (1-exp (-v))^2 * (1+exp (-v)^2)
lemma weight_nonneg (v : ℝ) : 0 ≤ weight v := by unfold weight; positivity

variable {v s t x y c : ℝ}

lemma side_bound (hv : 0 ≤ v) (hs : 0 ≤ s) : swing v s ≤ pair v / 2 * s^2 := by
  have h := positive_side hv le_rfl hs
  rw [show swing v 0 = 0 by simp [swing]] at h
  linear_combination h + (s^2/2)*pair_lower hv

lemma swing_order (hv : 0 ≤ v) (ht : -1 ≤ t) (hs : t ≤ s) (h : 0 ≤ s+t) :
    swing v s + swing v t ≤ pair v / 2 * (s^2+t^2) := by
  rcases le_total 0 t with hp|hp
  · rw [mul_add]
    exact add_le_add (side_bound hv (hp.trans hs)) (side_bound hv hp)
  have ht₀ := neg_nonneg.mpr hp
  have he : -t ≤ s := by linarith
  have h₁ := pair_upper hv ht₀ (by linarith)
  rw [neg_neg] at h₁
  have h₂ := positive_side hv ht₀ he
  have h₃ := mul_le_mul_of_nonneg_right (pair_lower hv)
    (sub_nonneg.mpr (pow_le_pow_left₀ ht₀ he 2))
  linear_combination h₁ + h₂ + h₃/2

lemma swing_all (hv : 0 ≤ v) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : 2 ≤ x+y) :
    swing v (x-1) + swing v (y-1) ≤ pair v / 2 * ((x-1)^2+(y-1)^2) := by
  rcases le_total (y-1) (x-1) with h|h
  · exact swing_order hv (by linarith) h (by linarith)
  · rw [add_comm, add_comm ((x-1)^2)]
    exact swing_order hv (by linarith) h (by linarith)

lemma change_eq (v x : ℝ) : changeSq v x = exp (-v)^2 * swing v (x-1) := by
  rw [changeSq, swing, ← mul_pow, mul_sub, mul_one, ← exp_add,
    show -v + -(v*(x-1)) = -(v*x) by ring]
  ring

lemma weight_eq (v : ℝ) : exp (-v)^2 * pair v = weight v := by
  rw [pair, mul_add, swing, swing, mul_neg, mul_one, neg_neg, ← mul_pow, ← mul_pow,
    mul_sub, mul_one, mul_sub, mul_one, ← exp_add, ← exp_add, neg_add_cancel, exp_zero, weight]
  rw [exp_add]
  ring

lemma change_bound (hv : 0 ≤ v) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : 2 ≤ x+y) :
    changeSq v x + changeSq v y ≤ weight v / 2 * ((x-1)^2+(y-1)^2) := by
  rw [change_eq, change_eq, ← mul_add, ← weight_eq]
  linear_combination exp (-v)^2 * swing_all hv hx hy hxy

theorem change_entropy (hv : 0 ≤ v) (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 ≤ c)
    (hs : x+y+c = 3) (hxy : 2 ≤ x+y) :
    changeSq v x + changeSq v y ≤ weight v * (x*log x+y*log y+c*log c) := by
  have := weight_nonneg v
  linear_combination change_bound hv hx hy hxy + weight v / 2 * triple hx hy hc hs hxy

end JohnNirenberg.Three.Entropy

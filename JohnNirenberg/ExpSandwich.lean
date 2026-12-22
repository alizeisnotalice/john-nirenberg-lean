module

public import JohnNirenberg.FiniteLaw
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-! Rational bounds on exp(-v) from two Padé approximants.
Differentiation after multiplication by exp(v) leaves a single monomial. -/
noncomputable section
namespace JohnNirenberg.Three.Scalar
open Set Real

def N₂ (v : ℝ) := v^2 - 6*v + 12
def Q₂ (v : ℝ) := v^2 + 6*v + 12
def N₃ (v : ℝ) := 12*v^2 - v^3 - 60*v + 120
def Q₃ (v : ℝ) := 12*v^2 + v^3 + 60*v + 120
variable {v : ℝ}

lemma Q₂_pos (hv : 0 ≤ v) : 0 < Q₂ v := by unfold Q₂; positivity
lemma Q₃_pos (hv : 0 ≤ v) : 0 < Q₃ v := by unfold Q₃; positivity

lemma deriv₂ (hv : 0 ≤ v) :
    HasDerivAt (fun x => exp x * N₂ x / Q₂ x) (exp v * v^4 / (Q₂ v)^2) v := by
  have h := hasDerivAt_id' v
  have hn : HasDerivAt N₂ (2*v - 6) v := by
    convert (((h.pow 2).sub (h.const_mul 6)).add_const 12) using 1
    · funext x; rfl
    · norm_num
  have hd : HasDerivAt Q₂ (2*v + 6) v := by
    convert (((h.pow 2).add (h.const_mul 6)).add_const 12) using 1
    · funext x; rfl
    · norm_num
  convert ((hasDerivAt_exp v).mul hn).div hd (Q₂_pos hv).ne' using 1
  simp only [Pi.mul_apply]
  unfold N₂ Q₂
  ring

lemma deriv₃ (hv : 0 ≤ v) :
    HasDerivAt (fun x => exp x * N₃ x / Q₃ x) (-(exp v * v^6) / (Q₃ v)^2) v := by
  have h := hasDerivAt_id' v
  have hn : HasDerivAt N₃ (12*(2*v) - 3*v^2 - 60) v := by
    convert (((((h.pow 2).const_mul 12).sub (h.pow 3)).sub (h.const_mul 60)).add_const 120) using 1
    · funext x; rfl
    · norm_num
  have hd : HasDerivAt Q₃ (12*(2*v) + 3*v^2 + 60) v := by
    convert (((((h.pow 2).const_mul 12).add (h.pow 3)).add (h.const_mul 60)).add_const 120) using 1
    · funext x; rfl
    · norm_num
  convert ((hasDerivAt_exp v).mul hn).div hd (Q₃_pos hv).ne' using 1
  simp only [Pi.mul_apply]
  unfold N₃ Q₃
  ring

theorem exp_upper (hv : 0 ≤ v) : exp (-v) ≤ N₂ v / Q₂ v := by
  have hm : MonotoneOn (fun x => exp x * N₂ x / Q₂ x) (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (f' := fun x => exp x * x^4 / (Q₂ x)^2)
    · exact fun _ hx => (deriv₂ hx).continuousAt.continuousWithinAt
    · exact fun _ hx => (deriv₂ (interior_subset hx)).hasDerivWithinAt
    · intro x _
      positivity
  have he := hm (le_rfl : (0:ℝ) ∈ Ici 0) hv hv
  have hz : exp 0 * N₂ 0 / Q₂ 0 = 1 := by norm_num [N₂,Q₂]
  dsimp only at he
  rw [hz, mul_div_assoc] at he
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _), mul_comm]
  exact he

theorem exp_lower (hv : 0 ≤ v) : N₃ v / Q₃ v ≤ exp (-v) := by
  have hm : AntitoneOn (fun x => exp x * N₃ x / Q₃ x) (Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
      (f' := fun x => -(exp x * x^6) / (Q₃ x)^2)
    · exact fun _ hx => (deriv₃ hx).continuousAt.continuousWithinAt
    · exact fun _ hx => (deriv₃ (interior_subset hx)).hasDerivWithinAt
    · exact fun _ _ => div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
        (sq_nonneg _)
  have he := hm (le_rfl : (0:ℝ) ∈ Ici 0) hv hv
  have hz : exp 0 * N₃ 0 / Q₃ 0 = 1 := by norm_num [N₃,Q₃]
  dsimp only at he
  rw [hz, mul_div_assoc] at he
  rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _), mul_comm]
  exact he

end JohnNirenberg.Three.Scalar

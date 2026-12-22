module

public import JohnNirenberg.Insertion

@[expose] public section

/-! At insertion each side contributes half its edge energy. Centering the
value costs at most the original second moment. -/
noncomputable section
namespace JohnNirenberg.Three.Tensor
open Masks Set
variable {d n : ℕ} (u : Sign d → ℝ)

lemma root_size (i : Fin d) (e : Bool) (j : Fin n) :
    (root u n).size i (e,j) =
      (paths d n).avg (fun w => jumpSq u (Masks.hidden d) w i e j.val) := by
  change (grid d n).avg (fun x => rootJump u i (e,j) x ^ 2) = _
  simp_rw [root_square]
  exact path_avg (fun w : Path d n => jumpSq u (Masks.hidden d) w i e j.val)

lemma root_credit (i : Fin d) (e : Bool) (j : Fin n) :
    credit ((root u n).center i) ((root u n).wt i) ((root u n).atPos i (e,j)) =
      η * (1/2) * (1/3:ℝ)^(j.val+1) := by
  change credit (1/2) 1 (cut e j.val) = _
  rw [credit, ite_eq_left (cut_interior _ _), ite_eq_left (by norm_num [Near])]
  have he : |cut e j.val - 1/2| = offset (1/2) j.val :=
    pos_abs (by norm_num : (0:ℝ) < 1/2) (1/2) (e,j)
  rw [he, offset, mul_assoc]

lemma edge_avg (i : Fin d) (e : Bool) :
    edge u n (Masks.hidden d) i e = ∑ j : Fin n, (1/3:ℝ)^(j.val+1) *
      (root u n).size i (e,j) := by
  simp_rw [root_size]
  unfold edge edgeSum
  simp_rw [← Fin.sum_univ_eq_sum_range]
  rw [Law.avg_sum]
  simp_rw [Law.avg_smul]

lemma root_budget (i : Fin d) (n : ℕ) :
    (root u n).budget i = η * ((edge u n (Masks.hidden d) i true +
      edge u n (Masks.hidden d) i false)/2) := by
  rw [Row.budget, Fintype.sum_prod_type, Fintype.sum_bool, edge_avg, edge_avg]
  simp_rw [root_credit, mul_assoc, ← Finset.mul_sum]
  ring

lemma root_variance (n : ℕ) :
    (grid d n).variance (root u n).value ≤ gainSq (gap u) n (Masks.hidden d) := by
  let X := fun x => G u n ((matrix d n).symm x)
  have he : (grid d n).variance (root u n).value = (grid d n).variance X * 1^2 := by
    apply variance_diff
    intro a b
    simp only [root, rootVal, X, sub_sub_sub_cancel_right, mul_one]
  rw [he, one_pow, mul_one, Law.variance]
  apply (sub_le_self _ (sq_nonneg _)).trans_eq
  exact path_avg (fun w => G u n w ^ 2)

lemma root_cost (n : ℕ) : (root u n).cost ≤ energy u n (Masks.hidden d) := by
  rw [Row.cost, energy, jumpEnergy, Finset.mul_sum]
  exact add_le_add (root_variance u n) (Finset.sum_le_sum fun i _ => (root_budget u i n).le)

end JohnNirenberg.Three.Tensor

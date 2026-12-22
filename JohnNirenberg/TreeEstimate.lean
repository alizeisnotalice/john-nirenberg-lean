module

public import JohnNirenberg.TreeCells

@[expose] public section

/-! The finite stopping tree. The induction carries all the strict ancestor
rows in the local coordinates of the current cube. -/
noncomputable section
namespace JohnNirenberg.Three.Tensor
open Masks MeasureTheory Set
variable {d n k : ℕ} {U : Cube d} {A : Rows d n k}

lemma leaf (hA : A.Valid) {g : Point d → ℝ}
    (he : ∀ x, g x = A.values (label U n x) ^ 2) :
    IntegrableOn g U.carrier volume ∧
    (∫ x in U.carrier, g x ∂volume) ≤ A.score * volume.real U.carrier := by
  rw [funext he]
  refine ⟨label_integrable U (fun a => A.values a ^ 2), ?_⟩
  rw [integral_eq_mean, mean_label U (fun a => A.values a ^ 2)]
  exact mul_le_mul_of_nonneg_right (A.terminal hA) U.real_pos.le

variable (f : Point d → ℝ) (s : ℝ)

lemma insert_score (hA : A.Valid) (U : Cube d) :
    (fair.tensor d).avg (fun v => ((addParent f s U A).restrict v).score) *
      volume.real U.carrier ≤ A.score * volume.real U.carrier + K * cost f s n U := by
  have h := Rows.step (addParent f s U A) (A.insert_fits hA (fun _ => rfl))
  apply (mul_le_mul_of_nonneg_right h U.real_pos.le).trans
  rw [addParent, Rows.score_insert _ (root_mean _ _), add_mul, mul_assoc K, cost]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (root_cost _ _) U.real_pos.le) K_pos.le)

lemma sum_bound (m : ℕ) (hA : A.Valid) (h : ¬s - shift 21 < mean U f) :
    ∑ v, (((addParent f s U A).restrict v).score * volume.real (half U v).carrier +
      K * tree f s (cost f s n) m (half U v)) ≤
    A.score * volume.real U.carrier + K * tree f s (cost f s n) (m+1) U := by
  have he : ∑ v, tree f s (cost f s n) m (half U v) =
      ∑ j : Digit d 2, tree f s (cost f s n) m (U.child j) :=
    Fintype.sum_equiv (halves d) _ _ fun _ => rfl
  conv_rhs => rw [tree, ite_eq_right h, mul_add, ← add_assoc]
  rw [Finset.sum_add_distrib, half_bill, ← Finset.mul_sum, he]
  exact add_le_add (insert_score f s hA U) le_rfl

theorem tree_estimate (m : ℕ) (U : Cube d) (A : Rows d n k) (hA : A.Valid) :
    IntegrableOn (joined f s m U A) U.carrier volume ∧
    (∫ x in U.carrier, joined f s m U A x ∂volume) ≤
      A.score * volume.real U.carrier + K * tree f s (cost f s n) m U := by
  induction m generalizing k U with
  | zero =>
    rw [tree, mul_zero, add_zero]
    exact leaf hA fun x => by simp [joined, sumWeights, tree]
  | succ m ih =>
    by_cases h : s - shift 21 < mean U f
    · rw [tree, ite_eq_left h, mul_zero, add_zero]
      exact leaf hA fun x => by simp [joined, sumWeights, tree, h]
    have hi (v : Sign d) := ih (half U v) ((addParent f s U A).restrict v)
      (A.valid_child hA (fun _ => rfl) (fun _ => rfl) v)
    have hg := U.full_integrable (halves d) (fun v =>
      core_integrable (hi v).1 (joined_child f s m A h v))
    refine ⟨hg, ?_⟩
    rw [half_integral U hg]
    apply le_trans _ (sum_bound f s m hA h)
    apply Finset.sum_le_sum
    intro v _
    apply le_trans _ (hi v).2
    rw [integral_eq_mean, integral_eq_mean, mean_congr (joined_child f s m A h v)]

def empty (d n : ℕ) : Rows d n 0 := Fin.elim0

lemma valid_empty (d n : ℕ) : (empty d n).Valid := fun _ => ready_empty _ _

lemma score_empty (d n : ℕ) : (empty d n).score = 0 := by
  have he : (empty d n).values = fun _ => 0 := by funext x; simp [Rows.values]
  simp [Rows.score, Rows.μ, he, Rows.bill, Law.avg_const]

theorem haar (Q : Cube d) (n : ℕ) : HaarOn Q f s (weight f s n) (cost f s n) := by
  intro m
  have he : joined f s m Q (empty d n) =
      fun x => sumWeights f s (weight f s n) m Q x ^ 2 := by
    funext x
    simp [joined, Rows.values]
  have hh := tree_estimate f s m Q (empty d n) (valid_empty d n)
  rw [he, score_empty, zero_mul, zero_add] at hh
  exact hh

end JohnNirenberg.Three.Tensor

namespace JohnNirenberg.Three

/-- The complete tensor estimate (20), for every finite depth and ternary horizon. -/
theorem tensorEstimate : TensorEstimate := fun _d _hd Q f s n => Tensor.haar f s Q n

end JohnNirenberg.Three

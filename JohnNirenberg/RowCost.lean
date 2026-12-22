module

public import JohnNirenberg.RowSplit

@[expose] public section

/-! Per-coordinate credits pay for the extra weighted variances. The unit
part telescopes by the law of total variance. -/
noncomputable section
namespace JohnNirenberg.Three.Tensor.Row
open Masks
variable {d n : ℕ} (R : Row d n)

def budget (i : Fin d) :=
  ∑ q, credit (R.center i) (R.wt i) (R.atPos i q) * R.size i q

def cost := (grid d n).variance R.value + ∑ i, R.budget i

lemma budget_avg (i : Fin d) :
    (fair.tensor d).avg (fun v => (R.child v).budget i) =
      ∑ q, fair.avg (nextCredit (R.center i) (R.wt i) (R.atPos i q)) * R.size i q := by
  unfold budget
  rw [Law.avg_sum]
  apply Finset.sum_congr rfl
  intro q _
  let J := fun x => (R.jump i q x)^2
  let C := nextCredit (R.center i) (R.wt i) (R.atPos i q)
  simp_rw [child_pos]
  change (fair.tensor d).avg (fun v => C (v i) * childMeans J v) =
    fair.avg C * (grid d n).avg J
  rw [avg_indep fair (R.ignore i q).sq.means, descend_avg]

lemma budget_terminal (i : Fin d) :
    (R.wt i - 1)*(axis n).part i R.value ≤ R.budget i := by
  have h : (R.wt i - 1)*(axis n).part i R.value = (R.wt i - 1)*R.excess i V := by
    by_cases hc : Near (R.center i)
    · simp [R.near i hc]
    · rw [R.part_terminal hc]
  rw [h, excess, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (credit_terminal (R.one i) (R.near i) _) (R.size_nonneg i q)

lemma budget_step (i : Fin d) :
    (R.wt i - 1)*fair.part i (childMeans R.value) +
      (fair.tensor d).avg (fun v => (R.child v).budget i) ≤ R.budget i := by
  have h : (R.wt i - 1)*fair.part i (childMeans R.value) ≤
      (R.wt i - 1)*R.excess i (fun p => tent p^2) := by
    by_cases hc : Near (R.center i)
    · simp [R.near i hc]
    · exact mul_le_mul_of_nonneg_left (R.part_means hc) (sub_nonneg.mpr (R.one i))
  apply (add_le_add h le_rfl).trans
  rw [budget_avg, excess, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro q _
  rw [← mul_assoc, ← add_mul]
  exact mul_le_mul_of_nonneg_right (credit_step (R.one i) (R.near i) _) (R.size_nonneg i q)

lemma cost_terminal :
    (grid d n).variance R.value + ∑ i, (R.wt i - 1)*(axis n).part i R.value ≤ R.cost :=
  add_le_add le_rfl (Finset.sum_le_sum fun i _ => R.budget_terminal i)

lemma cost_step :
    ((fair.tensor d).variance (childMeans R.value) +
      ∑ i, (R.wt i - 1)*fair.part i (childMeans R.value)) +
    (fair.tensor d).avg (fun v => (R.child v).cost) ≤ R.cost := by
  have he : (fair.tensor d).variance (childMeans R.value) +
      (fair.tensor d).avg (fun v => (grid d n).variance (R.child v).value) =
      (grid d n).variance R.value := descend_variance R.value
  simp only [cost, Law.avg_add, Law.avg_sum]
  rw [add_add_add_comm, he, ← Finset.sum_add_distrib]
  exact add_le_add le_rfl (Finset.sum_le_sum fun i _ => R.budget_step i)

end JohnNirenberg.Three.Tensor.Row

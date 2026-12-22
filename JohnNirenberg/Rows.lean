module

public import JohnNirenberg.RowCost

@[expose] public section

/-! Uniform variance bounds for a finite stack, both at a leaf and when
passing to its dyadic children. -/
noncomputable section
namespace JohnNirenberg.Three.Tensor
open Masks
abbrev Rows (d n k : ℕ) := Fin k → Row d n

namespace Rows
variable {d n k : ℕ} (A : Rows d n k)

def Valid : Prop := ∀ i, Ready (fun j => (A j).center i) (fun j => (A j).wt i)
def Fits : Prop := ∀ i, ∑ j, 1 / (A j).wt i ≤ K

def values (x : GridPoint d n) := ∑ j, (A j).value x
def μ := (grid d n).avg (values A)
def bill := ∑ j, (A j).cost
def score := μ A ^ 2 + K * bill A
def restrict (v : Sign d) : Rows d n k := fun j => (A j).child v

lemma fits (h : Valid A) : Fits A := fun i => by
  have := (h i).sum
  linarith

lemma terminal (h : Valid A) :
    (grid d n).avg (fun x => values A x ^ 2) ≤ score A := by
  have hv : (grid d n).variance (values A) ≤ K * bill A :=
    (variance_sum (axis n) (W := fun j => (A j).wt) (fun j => (A j).one) (fits A h)
      (fun j => (A j).value)).trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun j _ => (A j).cost_terminal) K_pos.le)
  rw [Law.variance] at hv
  unfold score μ
  linarith only [hv]

lemma value_restrict (v : Sign d) (x : GridPoint d n) :
    values (restrict A v) x = values A (descend v x) := rfl

lemma μ_restrict (v : Sign d) :
    μ (restrict A v) = ∑ j, childMeans (A j).value v :=
  Law.avg_sum (grid d n) (fun j x => (A j).value (descend v x))

lemma avg_μ : (fair.tensor d).avg (fun v => μ (restrict A v)) = μ A :=
  descend_avg (values A)

lemma step (h : Fits A) :
    (fair.tensor d).avg (fun v => score (restrict A v)) ≤ score A := by
  have hv := variance_sum fair (W := fun j => (A j).wt) (fun j => (A j).one)
    h (fun j => childMeans (A j).value)
  simp_rw [← μ_restrict] at hv
  have he : (fair.tensor d).variance (fun v => μ (restrict A v)) +
      K * (fair.tensor d).avg (fun v => bill (restrict A v)) ≤ K * bill A := by
    apply (add_le_add hv le_rfl).trans
    unfold bill
    rw [← mul_add, Law.avg_sum, ← Finset.sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => (A j).cost_step) K_pos.le
  rw [Law.variance, avg_μ] at he
  unfold score
  rw [Law.avg_add, Law.avg_smul]
  linarith only [he]

def insert (R : Row d n) : Rows d n (k+1) := Fin.cons R A

variable {R : Row d n}

lemma insert_fits (h : Valid A) (hw : ∀ i, R.wt i = 1) : Fits (insert A R) := by
  intro i
  rw [Fin.sum_univ_succ]
  simp only [insert, Fin.cons_zero, Fin.cons_succ, hw, div_one]
  exact (h i).sum

lemma valid_child (h : Valid A) (hc : ∀ i, R.center i = 1/2) (hw : ∀ i, R.wt i = 1)
    (v : Sign d) : Valid (restrict (insert A R) v) := by
  intro i
  have he : (fun j => (restrict (insert A R) v j).center i) =
      push (fun j => (A j).center i) (v i) := by
    funext j
    cases j using Fin.cases <;> simp only [restrict, insert, Row.child, push, hc,
      Fin.cons_zero, Fin.cons_succ]
  have hw' : (fun j => (restrict (insert A R) v j).wt i) =
      pushWeights (fun j => (A j).center i) (fun j => (A j).wt i) (v i) := by
    funext j
    cases j using Fin.cases <;> simp only [restrict, insert, Row.child, pushWeights, hc, hw,
      Fin.cons_zero, Fin.cons_succ]
  rw [he, hw']
  exact (h i).child (v i)

lemma value_insert (R : Row d n) (x : GridPoint d n) :
    values (insert A R) x = R.value x + values A x := by
  rw [values, Fin.sum_univ_succ]
  simp only [insert, Fin.cons_zero, Fin.cons_succ, values]

lemma score_insert (hz : (grid d n).avg R.value = 0) :
    score (insert A R) = score A + K * R.cost := by
  have he : μ (insert A R) = μ A := by
    rw [μ, funext (value_insert A R), Law.avg_add, hz, zero_add]
    rfl
  rw [score, he, score, bill, Fin.sum_univ_succ]
  simp only [insert, Fin.cons_zero, Fin.cons_succ, bill]
  ring

end Rows
end JohnNirenberg.Three.Tensor

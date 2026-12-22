module

public import JohnNirenberg.LabelGeometry

@[expose] public section

/-! The two stages of sampling a grid label, and one-coordinate independence. -/
noncomputable section
namespace JohnNirenberg.Three.Tensor
open Masks Function
variable {d n : ℕ}

def childMeans (F : GridPoint d n → ℝ) (v : Sign d) :=
  (grid d n).avg (fun x => F (descend v x))

lemma descend_avg (F : GridPoint d n → ℝ) :
    (fair.tensor d).avg (childMeans F) = (grid d n).avg F := by
  let U : Cube d := ⟨fun _ => 0, 1, zero_lt_one⟩
  rw [← mean_label U, mean_half (label_integrable U F)]
  apply Law.avg_congr
  intro v
  rw [childMeans, ← mean_label (half U v)]
  exact mean_congr fun _ hx => congrArg F (label_half v hx n).symm

lemma descend_variance (F : GridPoint d n → ℝ) :
    (fair.tensor d).variance (childMeans F) +
      (fair.tensor d).avg (fun v => (grid d n).variance (fun x => F (descend v x))) =
      (grid d n).variance F := by
  simp only [Law.variance, Law.avg_sub, descend_avg]
  have he := descend_avg (fun x => F x^2)
  unfold childMeans at he ⊢
  rw [he]
  ring

lemma fair_avg (f : Bool → ℝ) : fair.avg f = (f false + f true)/2 := by
  simp only [Law.avg, Fintype.sum_bool, fair]
  ring

lemma fair_variance (f : Bool → ℝ) : fair.variance f = ((f false - f true)/2)^2 := by
  rw [Law.variance, fair_avg, fair_avg]
  ring

def Ignores {α : Type} (i : Fin d) (F : (Fin d → α) → ℝ) : Prop :=
  ∀ x a, F (update x i a) = F x

lemma avg_indep {α : Type} [Fintype α] (P : Law α) {i : Fin d} {F : (Fin d → α) → ℝ}
    (h : Ignores i F) (f : α → ℝ) :
    (P.tensor d).avg (fun x => f (x i)*F x) = P.avg f * (P.tensor d).avg F := by
  rw [← P.avg_smooth i (fun x => f (x i)*F x)]
  have he (x) : P.smooth i (fun x => f (x i)*F x) x = P.avg f * F x := by
    simp only [Law.smooth, update_self, h _ _, Law.avg_mul_const]
  rw [funext he, Law.avg_smul]

lemma descend_update (v : Sign d) (x : GridPoint d n) (i : Fin d) (a : Axis n) :
    descend v (update x i a) = update (descend v x) i (down (v i) a) := by
  funext j
  by_cases h : j = i
  · subst j; simp [descend]
  · simp [descend, update_of_ne h]

lemma descend_bit (v : Sign d) (x : GridPoint d n) (i : Fin d) (b : Bool) :
    descend (update v i b) x = update (descend v x) i (down b (x i)) := by
  funext j
  by_cases h : j = i
  · subst j; simp [descend]
  · simp [descend, update_of_ne h]

lemma Ignores.desc {i : Fin d} {F : GridPoint d n → ℝ} (h : Ignores i F) (v : Sign d) :
    Ignores i (fun x => F (descend v x)) := by
  intro x a
  simp only [descend_update, h _ _]

lemma Ignores.means {i : Fin d} {F : GridPoint d n → ℝ} (h : Ignores i F) :
    Ignores i (childMeans F) := by
  intro v b
  apply Law.avg_congr
  intro x
  rw [descend_bit, h _ _]

lemma Ignores.sq {i : Fin d} {F : GridPoint d n → ℝ} (h : Ignores i F) :
    Ignores i (fun x => F x ^ 2) := fun x a => congrArg (· ^ 2) (h x a)

end JohnNirenberg.Three.Tensor

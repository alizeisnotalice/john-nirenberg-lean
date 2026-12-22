module

public import JohnNirenberg.MaskComparison

@[expose] public section

/-! Observing only the signs that are still unknown. The state always has d entries. -/
noncomputable section
open Set
namespace JohnNirenberg.Masks

variable {d : ℕ}

def hidden (d : ℕ) : Mask d := fun _ => none

def merge (m n : Mask d) : Mask d := fun i => (m i).or (n i)

def restrict (u : Sign d → ℝ) (m : Mask d) : Sign d → ℝ :=
  fun v => u (fill m v)

lemma merge_hidden (n : Mask d) : merge (hidden d) n = n := rfl

lemma merge_assoc (m n k : Mask d) : merge (merge m n) k = merge m (merge n k) := by
  funext i
  simp only [merge]
  cases m i <;> rfl

lemma merge_cons (a b : Option Bool) (m n : Mask d) :
    merge (Fin.cons a m) (Fin.cons b n) = Fin.cons (a.or b) (merge m n) := by
  funext i
  cases i using Fin.cases <;> simp [merge]

lemma Boolean.restrict {u : Sign d → ℝ} (hu : Boolean u) (m : Mask d) :
    Boolean (Masks.restrict u m) := fun v => hu (fill m v)

lemma density_restrict (u : Sign d → ℝ) (m : Mask d) :
    density (restrict u m) = project u m := rfl

lemma project_hidden_all (u : Sign d → ℝ) : project u (hidden d) = density u := rfl

lemma project_mem {u : Sign d → ℝ} (hu : Boolean u) (m : Mask d) :
    project u m ∈ Icc (0:ℝ) 1 := (hu.restrict m).density_mem

lemma project_merge (u : Sign d → ℝ) (m n : Mask d) :
    project u (merge m n) = project (restrict u m) n := by
  apply Law.avg_congr
  intro v
  apply congrArg u
  funext i
  simp only [fill, merge]
  cases m i <;> rfl

def observe (s : Icc (0:ℝ) 1) (X : Mask d → ℝ) (m : Mask d) : ℝ :=
  ((letter s).tensor d).avg (fun n => X (merge m n))

lemma observe_project (s : Icc (0:ℝ) 1) (u : Sign d → ℝ) (m : Mask d) :
    observe s (project u) m = project u m := by
  simp only [observe, project_merge, project_avg, density_restrict]

lemma observe_power (s : Icc (0:ℝ) 1) (u : Sign d → ℝ) (m : Mask d) (c p : ℝ) :
    observe s (fun n => clip c (project u n)^p) m = moment s c p (restrict u m) := by
  simp only [observe, project_merge, moment]

lemma compose_letter (X : Option Bool → ℝ) :
    (letter reveal).avg (fun a => (letter quarter).avg (fun b => X (a.or b))) =
      (letter combined).avg X := by
  simp only [letter_avg, reveal, quarter, combined, Option.or]
  ring

lemma compose_law (X : Mask d → ℝ) :
    ((letter reveal).tensor d).avg (fun m =>
      ((letter quarter).tensor d).avg (fun n => X (merge m n))) =
      ((letter combined).tensor d).avg X := by
  induction d with
  | zero =>
    rw [Law.tensor_zero, Law.tensor_zero, Law.tensor_zero]
    exact congrArg X (Subsingleton.elim _ _)
  | succ n ih =>
    rw [Law.tensor_cons, Law.tensor_cons (letter combined), ← compose_letter]
    apply Law.avg_congr
    intro a
    simp_rw [Law.tensor_cons (letter quarter), merge_cons]
    rw [Law.avg_comm]
    exact Law.avg_congr _ fun b => ih (fun m => X (Fin.cons (a.or b) m))

lemma observe_combined (X : Mask d → ℝ) (m : Mask d) :
    observe reveal (observe quarter X) m = observe combined X m := by
  simp only [observe, merge_assoc]
  exact compose_law (fun n => X (merge m n))

/-- All the conditional comparisons (6) on the same state space. -/
theorem comparisons {u : Sign d → ℝ} (hu : Boolean u) {c : ℝ} (hc : 0 ≤ c) (m : Mask d) :
    let R := fun (p : ℝ) (n : Mask d) => clip c (project u n)^p
    observe reveal (R (3/2)) m ≤ project u m ^ (1/24:ℝ) *
      observe reveal (observe quarter (R (13/9))) m ∧
    observe quarter (R (13/9)) m ≤ project u m ^ (1/4:ℝ) * observe reveal (R (7/6)) m ∧
    observe quarter (fun n => project u n ^ (13/9:ℝ)) m ≤ Mesh.Φ (project u m) := by
  dsimp only
  rw [observe_combined, observe_power, observe_power, observe_power, observe_power]
  refine ⟨compare_first hc (hu.restrict m), compare_second hc (hu.restrict m), ?_⟩
  simp only [observe, project_merge]
  exact boolean_moment (hu.restrict m)

end JohnNirenberg.Masks

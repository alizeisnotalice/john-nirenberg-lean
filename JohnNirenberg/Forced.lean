module

public import JohnNirenberg.ProductEntropy
public import JohnNirenberg.EnergyCost

@[expose] public section

/-! Pinning a sign before the next observation agrees with conditioning the
corresponding new letter. If that sign is already known, nothing changes. -/
noncomputable section
namespace JohnNirenberg.Masks
open Function
variable {d : ℕ}

def force (m : Mask d) (i : Fin d) (b : Bool) : Mask d :=
  merge m (update (Masks.hidden d) i (some b))

lemma force_known {m : Mask d} {i : Fin d} (hm : m i ≠ none) (b : Bool) :
    force m i b = m := by
  funext j
  by_cases h : j = i
  · subst j
    unfold force merge
    cases he : m i with
    | none => exact (hm he).elim
    | some c => rfl
  · simp [force, merge, update_of_ne h, Masks.hidden]

lemma force_merge (m n : Mask d) (i : Fin d) (b : Bool) :
    merge (force m i b) n = merge m (update n i (some b)) := by
  rw [force, merge_assoc]
  apply congrArg (merge m)
  funext j
  by_cases h : j = i
  · subst j
    simp [merge]
  · simp [merge, update_of_ne h, Masks.hidden]

lemma pin_force (m : Mask d) (X : Mask d → ℝ) (i : Fin d) (b : Bool) :
    pin (fun n => X (merge m n)) i (some b) = observe reveal X (force m i b) := by
  simp only [pin, observe, ternary, force_merge]

def flip (i : Fin d) (v : Sign d) : Sign d := update v i (!(v i))

lemma flip_twice (i : Fin d) : Involutive (flip i) := by
  intro v
  simp [flip]

lemma avg_flip (i : Fin d) (f : Sign d → ℝ) :
    (fair.tensor d).avg (fun v => f (flip i v)) = (fair.tensor d).avg f := by
  let e : Sign d ≃ Sign d := ⟨flip i,flip i,flip_twice i,flip_twice i⟩
  apply Fintype.sum_equiv e
  intro v
  rfl

lemma fill_pin (m : Mask d) (i : Fin d) (v : Sign d) :
    fill (update m i none) v = fill (update m i (some (v i))) v := by
  funext j
  by_cases h : j = i
  · subst j; simp [fill]
  · simp [fill, update_of_ne h]

lemma flip_pin (m : Mask d) (i : Fin d) (v : Sign d) :
    fill (update m i none) (flip i v) = fill (update m i (some (!(v i)))) v := by
  funext j
  by_cases h : j = i
  · subst j; simp [fill, flip]
  · simp [fill, flip, update_of_ne h]

lemma project_pin (u : Sign d → ℝ) (m : Mask d) (i : Fin d) :
    2 * project u (update m i none) =
      project u (update m i (some true)) + project u (update m i (some false)) := by
  let f := fun v => u (fill (update m i none) v)
  have he : 2 * project u (update m i none) =
      (fair.tensor d).avg (fun v => f v + f (flip i v)) := by
    rw [Law.avg_add, avg_flip, two_mul]
    rfl
  rw [he, project, project, ← Law.avg_add]
  apply Law.avg_congr
  intro v
  unfold f
  rw [fill_pin, flip_pin]
  cases v i <;> simp [add_comm]

lemma project_conditional (u : Sign d → ℝ) (m n : Mask d) (i : Fin d) :
    2 * project u (merge m (update n i none)) =
      project u (merge m (update n i (some true))) +
        project u (merge m (update n i (some false))) := by
  simp only [project_merge]
  exact project_pin _ _ _

end JohnNirenberg.Masks

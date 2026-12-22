module

public import JohnNirenberg.Sensitivity

@[expose] public section

/-! One-coordinate slices on a finite path space. Index j starts at zero,
so j and j+1 here mean first revelation times j+1 and j+2 in the manuscript. -/
noncomputable section
namespace JohnNirenberg.Three
open Masks Function

variable {d n : ℕ}

def hold (w : Path d n) (i : Fin d) (e : Bool) (j : ℕ) : Path d n :=
  fun t => update (w t) i (if j ≤ t.val then some e else none)

lemma hold_zero (a : Mask d) (w : Path d n) (i : Fin d) (e : Bool) :
    hold (Fin.cons a w) i e 0 = Fin.cons (update a i (some e)) (hold w i e 0) := by
  funext t
  cases t using Fin.cases <;> simp [hold]

lemma hold_succ (a : Mask d) (w : Path d n) (i : Fin d) (e : Bool) (j : ℕ) :
    hold (Fin.cons a w) i e (j+1) = Fin.cons (update a i none) (hold w i e j) := by
  funext t
  cases t using Fin.cases <;> simp [hold]

lemma merge_known {m : Mask d} {i : Fin d} (h : m i ≠ none) (a : Mask d) (e : Option Bool) :
    merge m (update a i e) = merge m a := by
  funext j
  by_cases he : j = i
  · subst j
    cases hj : m i with
    | none => exact (h hj).elim
    | some b => simp [merge,hj]
  · simp [merge, update_of_ne he]

lemma still_known {m : Mask d} {i : Fin d} (h : m i ≠ none) (a : Mask d) :
    merge m a i ≠ none := by
  unfold merge
  cases hj : m i with
  | none => exact (h hj).elim
  | some b => simp

lemma merge_visible (m a : Mask d) (i : Fin d) (e : Bool) :
    merge m (update a i (some e)) i ≠ none := by
  simp only [merge, update_self]
  cases m i <;> simp

lemma force_after (m a : Mask d) (i : Fin d) (e : Bool) :
    force (merge m (update a i none)) i e = merge m (update a i (some e)) := by
  rw [force, merge_assoc]
  apply congrArg (merge m)
  funext j
  by_cases he : j = i
  · subst j; simp [merge]
  · simp [merge, update_of_ne he, Masks.hidden]

lemma total_known {m : Mask d} {i : Fin d} (h : m i ≠ none) (z : Mask d → ℝ)
    (w : Path d n) (e : Bool) (j : ℕ) :
    total z n m (hold w i e j) = total z n m w := by
  induction n generalizing m j with
  | zero => rfl
  | succ n ih =>
    rw [← Fin.cons_self_tail w]
    cases j with
    | zero =>
      rw [hold_zero, total_cons, total_cons, merge_known h, ih (still_known h _)]
    | succ j =>
      rw [hold_succ, total_cons, total_cons, merge_known h, ih (still_known h _)]

def slice (u : Sign d → ℝ) (m : Mask d) (w : Path d n) (i : Fin d) (e : Bool) (j : ℕ) :=
  gain (total (gap u) n m (hold w i e j))

def jumpSq (u : Sign d → ℝ) (m : Mask d) (w : Path d n) (i : Fin d) (e : Bool) (j : ℕ) :=
  (slice u m w i e j - slice u m w i e (j+1))^2

lemma jump_known {m : Mask d} {i : Fin d} (h : m i ≠ none)
    (u : Sign d → ℝ) (w : Path d n) (e : Bool) (j : ℕ) : jumpSq u m w i e j = 0 := by
  simp [jumpSq, slice, total_known h]

lemma gain_add (x y : ℝ) : gain (x+y) = gain x + damp x * gain y := by
  unfold gain
  rw [damp_add]
  ring

lemma jump_later (u : Sign d → ℝ) (m a : Mask d) (w : Path d n) (i : Fin d) (e : Bool) (j : ℕ) :
    jumpSq u m (Fin.cons a w) i e (j+1) =
      damp (gap u m)^2 * jumpSq u (merge m (update a i none)) w i e j := by
  simp only [jumpSq, slice, hold_succ, total_cons, gain_add]
  ring

lemma gap_change (u : Sign d → ℝ) (m : Mask d) (w : Path d n) (i : Fin d) (e : Bool) :
    (slice u (force m i e) w i e 0 - slice u m w i e 0)^2 ≤ change u m i e := by
  cases n with
  | zero => simp [slice, total, change, sq_nonneg]
  | succ n =>
    rw [← Fin.cons_self_tail w]
    simp only [slice, hold_zero, total_cons, force_merge, update_idem]
    let t := total (gap u) n (merge m (update (w 0) i (some e))) (hold (Fin.tail w) i e 0)
    have ht : 0 ≤ t := total_nonneg (gap_nonneg _) _ _
    have he : (gain (gap u (force m i e) + t) - gain (gap u m + t))^2 =
        damp t^2 * change u m i e := by
      unfold gain change
      rw [damp_add, damp_add]
      ring
    exact he.le.trans (mul_le_of_le_one_left (sq_nonneg _) (damp_sq ht))

lemma jump_first (u : Sign d → ℝ) (m a : Mask d) (w : Path d n) (i : Fin d) (e : Bool) :
    jumpSq u m (Fin.cons a w) i e 0 ≤
      damp (gap u m)^2 * change u (merge m (update a i none)) i e := by
  let p := merge m (update a i none)
  have he : jumpSq u m (Fin.cons a w) i e 0 = damp (gap u m)^2 *
      (slice u (force p i e) w i e 0 - slice u p w i e 0)^2 := by
    unfold p jumpSq slice
    rw [hold_zero, hold_succ, total_cons, total_cons, gain_add, gain_add, force_after]
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_left (gap_change _ _ _ _ _) (sq_nonneg _)

end JohnNirenberg.Three

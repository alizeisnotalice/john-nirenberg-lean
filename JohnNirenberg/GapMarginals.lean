module

public import JohnNirenberg.Forced

@[expose] public section

/-! The two conditional positive parts in Section 3.1 and their marginals. -/
noncomputable section
namespace JohnNirenberg.Three
open Masks Entropy

variable {d : ℕ} {u : Sign d → ℝ}

def plus (u : Sign d → ℝ) (m n : Mask d) := clip b (project u (merge m n))
def minus (u : Sign d → ℝ) (m n : Mask d) := max (b - project u (merge m n)) 0

lemma plus_nonneg (u : Sign d → ℝ) (m n : Mask d) : 0 ≤ plus u m n := clip_nonneg _ _
lemma minus_nonneg (u : Sign d → ℝ) (m n : Mask d) : 0 ≤ minus u m n := le_max_right _ _

lemma plus_le (hu : Boolean u) (m n : Mask d) : plus u m n ≤ 1 :=
  (clip_le b_pos.le (project_mem hu _).1).trans (project_mem hu _).2
lemma minus_le (hu : Boolean u) (m n : Mask d) : minus u m n ≤ b :=
  max_le (sub_le_self _ (project_mem hu _).1) b_pos.le

lemma convex_pin {X : Mask d → ℝ} (h : ∀ n i,
    2 * X (Function.update n i none) ≤ X (Function.update n i (some true)) +
      X (Function.update n i (some false))) : ConvexLetters X := by
  intro i
  unfold pin
  rw [← Law.avg_smul, ← Law.avg_add]
  exact Law.avg_mono _ (fun n => h n i)

lemma convex_plus (u : Sign d → ℝ) (m : Mask d) : ConvexLetters (plus u m) := by
  apply convex_pin
  intro n i
  have h := project_conditional u m n i
  unfold plus clip
  generalize project u (merge m (Function.update n i none)) = x at h ⊢
  generalize project u (merge m (Function.update n i (some true))) = y at h ⊢
  generalize project u (merge m (Function.update n i (some false))) = z at h ⊢
  rcases max_choice (x-b) 0 with he|he <;> rw [he]
  · linarith [le_max_left (y-b) 0, le_max_left (z-b) 0]
  · linarith [le_max_right (y-b) 0, le_max_right (z-b) 0]

lemma convex_minus (u : Sign d → ℝ) (m : Mask d) : ConvexLetters (minus u m) := by
  apply convex_pin
  intro n i
  have h := project_conditional u m n i
  unfold minus
  generalize project u (merge m (Function.update n i none)) = x at h ⊢
  generalize project u (merge m (Function.update n i (some true))) = y at h ⊢
  generalize project u (merge m (Function.update n i (some false))) = z at h ⊢
  rcases max_choice (b-x) 0 with he|he <;> rw [he]
  · linarith [le_max_left (b-y) 0, le_max_left (b-z) 0]
  · linarith [le_max_right (b-y) 0, le_max_right (b-z) 0]

lemma avg_diff (u : Sign d → ℝ) (m : Mask d) :
    (ternary d).avg (plus u m) - (ternary d).avg (minus u m) = project u m - b := by
  rw [← Law.avg_sub, ← observe_project reveal u m]
  change _ = (ternary d).avg (fun n => project u (merge m n)) - b
  rw [← Law.avg_const (ternary d) b, ← Law.avg_sub]
  apply Law.avg_congr
  intro n
  unfold plus minus clip
  cases le_total (project u (merge m n)) b with
  | inl h => rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring
  | inr h => rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h), sub_zero]

lemma gap_min (u : Sign d → ℝ) (m : Mask d) :
    gap u m = min ((ternary d).avg (plus u m)) ((ternary d).avg (minus u m)) := by
  have he := avg_diff u m
  rw [gap_clip]
  change (ternary d).avg (plus u m) - max (project u m-b) 0 = _
  rcases le_total (project u m) b with h|h
  · rw [max_eq_right (sub_nonpos.mpr h), sub_zero, min_eq_left (by linarith)]
  · rw [max_eq_left (sub_nonneg.mpr h), min_eq_right (by linarith)]
    linarith

lemma forced_min (u : Sign d → ℝ) (m : Mask d) (i : Fin d) (e : Bool) :
    gap u (force m i e) = min (pin (plus u m) i (some e)) (pin (minus u m) i (some e)) := by
  rw [gap_min]
  unfold pin plus minus
  simp only [force_merge]

end JohnNirenberg.Three

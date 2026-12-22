module

public import JohnNirenberg.Observation

@[expose] public section

/-! Finite-depth expectations on the ternary observation tree.
We keep the initial state explicit so that a bound can be restarted at any cell. -/
noncomputable section
namespace JohnNirenberg.Masks
open Set
variable {d : ℕ} {X Y : Mask d → ℝ} {s : Icc (0:ℝ) 1}

lemma obs_mono (s : Icc (0:ℝ) 1) (h : ∀ m, X m ≤ Y m) (m : Mask d) :
    observe s X m ≤ observe s Y m := Law.avg_mono _ fun n => h (merge m n)

lemma obs_nonneg (s : Icc (0:ℝ) 1) (h : ∀ m, 0 ≤ X m) (m : Mask d) :
    0 ≤ observe s X m := Law.avg_nonneg _ fun n => h (merge m n)

lemma obs_const (s : Icc (0:ℝ) 1) (a : ℝ) (m : Mask d) :
    observe s (fun _ => a) m = a := Law.avg_const _ _

lemma obs_add (s : Icc (0:ℝ) 1) (X Y : Mask d → ℝ) (m : Mask d) :
    observe s (fun n => X n + Y n) m = observe s X m + observe s Y m := Law.avg_add _ _ _

lemma obs_sub (s : Icc (0:ℝ) 1) (X Y : Mask d → ℝ) (m : Mask d) :
    observe s (fun n => X n - Y n) m = observe s X m - observe s Y m := Law.avg_sub _ _ _

lemma obs_smul (s : Icc (0:ℝ) 1) (a : ℝ) (X : Mask d → ℝ) (m : Mask d) :
    observe s (fun n => a * X n) m = a * observe s X m := Law.avg_smul _ _ _

def acc : ℕ → (Mask d → ℝ) → Mask d → ℝ
  | 0, _, _ => 0
  | n+1, X, m => X m + observe reveal (acc n X) m

def endAvg : ℕ → (Mask d → ℝ) → Mask d → ℝ
  | 0, X => X
  | n+1, X => observe reveal (endAvg n X)

lemma acc_mono (n : ℕ) (h : ∀ m, X m ≤ Y m) (m : Mask d) : acc n X m ≤ acc n Y m := by
  induction n generalizing m with
  | zero => exact le_rfl
  | succ n ih => exact add_le_add (h m) (obs_mono reveal ih m)

lemma acc_nonneg (n : ℕ) (h : ∀ m, 0 ≤ X m) (m : Mask d) : 0 ≤ acc n X m := by
  induction n generalizing m with
  | zero => exact le_rfl
  | succ n ih => exact add_nonneg (h m) (obs_nonneg reveal ih m)

lemma acc_add (n : ℕ) (X Y : Mask d → ℝ) (m : Mask d) :
    acc n (fun m => X m + Y m) m = acc n X m + acc n Y m := by
  induction n generalizing m with
  | zero => simp [acc]
  | succ n ih =>
    rw [acc, acc, acc, funext ih, obs_add]
    ring

lemma acc_sub (n : ℕ) (X Y : Mask d → ℝ) (m : Mask d) :
    acc n (fun m => X m - Y m) m = acc n X m - acc n Y m := by
  induction n generalizing m with
  | zero => simp [acc]
  | succ n ih =>
    rw [acc, acc, acc, funext ih, obs_sub]
    ring

lemma acc_smul (n : ℕ) (a : ℝ) (X : Mask d → ℝ) (m : Mask d) :
    acc n (fun m => a * X m) m = a * acc n X m := by
  induction n generalizing m with
  | zero => simp [acc]
  | succ n ih =>
    rw [acc, acc, funext ih, obs_smul]
    ring

lemma acc_shift (n : ℕ) (X : Mask d → ℝ) (m : Mask d) :
    acc n (observe reveal X) m = observe reveal (acc n X) m := by
  induction n generalizing m with
  | zero => exact (obs_const reveal 0 m).symm
  | succ n ih =>
    rw [acc, funext ih, show acc (n+1) X = fun m => X m + observe reveal (acc n X) m from rfl,
      obs_add]

lemma acc_shift_le (n : ℕ) (h : ∀ m, 0 ≤ X m) (m : Mask d) :
    acc n (observe reveal X) m ≤ acc (n+1) X m := by
  rw [acc_shift, acc]
  exact le_add_of_nonneg_left (h m)

lemma acc_telescopes (n : ℕ) (X : Mask d → ℝ) (m : Mask d) :
    acc n (fun a => X a - observe reveal X a) m = X m - endAvg n X m := by
  induction n generalizing m with
  | zero => simp [acc, endAvg]
  | succ n ih =>
    rw [acc, funext ih, obs_sub, endAvg]
    ring

lemma end_mono (n : ℕ) (h : ∀ m, X m ≤ Y m) (m : Mask d) :
    endAvg n X m ≤ endAvg n Y m := by
  induction n generalizing m with
  | zero => exact h _
  | succ n ih => exact obs_mono reveal ih m

lemma end_nonneg (n : ℕ) (h : ∀ m, 0 ≤ X m) (m : Mask d) : 0 ≤ endAvg n X m := by
  induction n generalizing m with
  | zero => exact h _
  | succ n ih => exact obs_nonneg reveal ih m

lemma end_project (n : ℕ) (u : Sign d → ℝ) (m : Mask d) :
    endAvg n (project u) m = project u m := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih => rw [endAvg, funext ih, observe_project]

end JohnNirenberg.Masks

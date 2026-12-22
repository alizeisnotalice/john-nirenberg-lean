module

public import JohnNirenberg.ScalarEnergy

@[expose] public section

/-! A finite word of ternary masks is the sample space for a parent.
The chosen depth remains uniform across all levels and all parents. -/
noncomputable section
namespace JohnNirenberg.Three
open Masks
variable {d n : ℕ}

abbrev Path (d n : ℕ) := Fin n → Mask d
def paths (d n : ℕ) := ((letter reveal).tensor d).tensor n

def total (z : Mask d → ℝ) : (n : ℕ) → Mask d → Path d n → ℝ
  | 0, _, _ => 0
  | n+1, m, w => z m + total z n (merge m (w 0)) (Fin.tail w)

lemma total_cons (z : Mask d → ℝ) (m a : Mask d) (w : Path d n) :
    total z (n+1) m (Fin.cons a w) = z m + total z n (merge m a) w := by
  simp [total]

lemma total_mono {x y : Mask d → ℝ} (h : ∀ m, x m ≤ y m) (m : Mask d) (w : Path d n) :
    total x n m w ≤ total y n m w := by
  induction n generalizing m with
  | zero => exact le_rfl
  | succ n ih => exact add_le_add (h m) (ih _ _)

lemma total_nonneg {z : Mask d → ℝ} (hz : ∀ m, 0 ≤ z m) (m : Mask d) (w : Path d n) :
    0 ≤ total z n m w := by
  induction n generalizing m with
  | zero => exact le_rfl
  | succ n ih => exact add_nonneg (hz m) (ih _ _)

def pathMean (z : Mask d → ℝ) (f : ℝ → ℝ) (n : ℕ) (m : Mask d) :=
  (paths d n).avg (fun w => f (total z n m w))

lemma pathMean_zero (z : Mask d → ℝ) (f : ℝ → ℝ) (m : Mask d) :
    pathMean z f 0 m = f 0 := by simp [pathMean, total, Law.avg_const]

lemma pathMean_succ (z : Mask d → ℝ) (f : ℝ → ℝ) (n : ℕ) (m : Mask d) :
    pathMean z f (n+1) m =
      observe reveal (pathMean z (fun x => f (z m + x)) n) m := by
  unfold pathMean paths
  rw [Law.tensor_cons]
  simp only [total_cons, observe]

lemma mean_total (z : Mask d → ℝ) (n : ℕ) (m : Mask d) :
    (paths d n).avg (total z n m) = acc n z m := by
  induction n generalizing m with
  | zero => exact Law.avg_const _ _
  | succ n ih =>
    rw [paths, Law.tensor_cons, acc]
    simp only [total_cons, Law.avg_add, Law.avg_const]
    exact congrArg (z m + ·) (Law.avg_congr _ fun a => ih (merge m a))

lemma mean_gain_le (z : Mask d → ℝ) (n : ℕ) (m : Mask d) :
    pathMean z gain n m ≤ ρ * acc n z m := by
  apply le_trans ((paths d n).avg_mono (fun w => gain_le (total z n m w)))
  rw [Law.avg_smul, mean_total]

def second (z : Mask d → ℝ) := pathMean z (fun x => x^2)
def survival (z : Mask d → ℝ) := pathMean z (fun x => damp x^2)
def gainSq (z : Mask d → ℝ) := pathMean z (fun x => gain x^2)

lemma second_succ (z : Mask d → ℝ) (n : ℕ) (m : Mask d) :
    second z (n+1) m = z m ^ 2 + 2 * z m * observe reveal (acc n z) m +
      observe reveal (second z n) m := by
  rw [second, pathMean_succ]
  have he (a : Mask d) : pathMean z (fun x => (z m + x)^2) n a =
      z m ^ 2 + 2 * z m * acc n z a + second z n a := by
    unfold pathMean
    simp only [add_sq, Law.avg_add, Law.avg_smul, Law.avg_const, mean_total]
    rfl
  rw [funext he, obs_add, obs_add, obs_const, obs_smul]
  rfl

lemma survival_succ (z : Mask d → ℝ) (n : ℕ) (m : Mask d) :
    survival z (n+1) m = damp (z m)^2 * observe reveal (survival z n) m := by
  rw [survival, pathMean_succ]
  have he (a : Mask d) : pathMean z (fun x => damp (z m + x)^2) n a =
      damp (z m)^2 * survival z n a := by
    unfold pathMean
    simp only [damp_add, mul_pow, Law.avg_smul]
    rfl
  rw [funext he, obs_smul]
  rfl

lemma survival_identity (z : Mask d → ℝ) (n : ℕ) (m : Mask d) :
    gainSq z n m = 2 * pathMean z gain n m - (1 - survival z n m) := by
  have he (x : ℝ) : gain x ^ 2 = 2 * gain x - (1 - damp x^2) := by unfold gain; ring
  simp only [gainSq, survival, pathMean, he, Law.avg_sub, Law.avg_smul, Law.avg_const]

def bill (z : Mask d → ℝ) : ℕ → Mask d → ℝ
  | 0, _ => 0
  | n+1, m => charge (z m) + damp (z m)^2 * observe reveal (bill z n) m

end JohnNirenberg.Three

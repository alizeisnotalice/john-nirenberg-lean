module

public import JohnNirenberg.Revelation

@[expose] public section

/-! Transfer of finite product expectations to Lebesgue averages.
The multiplier may be any integrable representative. -/
noncomputable section
namespace JohnNirenberg.Three
open MeasureTheory Set Masks
variable {d n : ℕ} {P U : Cube d} {m : Mask d} {g : Point d → ℝ}

lemma half_subset (P : Cube d) (a : Sign d) : (half P a).carrier ⊆ P.carrier :=
  P.child_subset _

lemma tile_subset (P : Cube d) (a : Mask d) : (tile P a).carrier ⊆ P.carrier :=
  P.child_subset _

lemma integrable_bits_mul (hg : IntegrableOn g U.carrier volume) (u : Sign d → ℝ) :
    IntegrableOn (fun x => u (bits U x) * g x) U.carrier volume := by
  apply U.full_integrable (halves d)
  intro v
  apply core_integrable (U := half U v)
    (Integrable.const_mul (hg.mono_set (half_subset U v)) (u v))
  intro x hx
  simp only [bits_half U v hx]

lemma integrable_bits (U : Cube d) (u : Sign d → ℝ) :
    IntegrableOn (fun x => u (bits U x)) U.carrier volume := by
  simpa only [mul_one] using integrable_bits_mul
    (integrableOn_const (C := (1:ℝ)) U.finite) u

lemma mean_bits (U : Cube d) (u : Sign d → ℝ) :
    mean U (fun x => u (bits U x)) = density u := by
  rw [mean_half (integrable_bits U u)]
  apply Law.avg_congr
  intro v
  exact (mean_congr (U := half U v) (g := fun _ => u v)
    (fun _ hx => congrArg u (bits_half U v hx))).trans (mean_const _ _)

lemma State.density (h : State P U m) (u : Sign d → ℝ) :
    mean U (fun x => u (bits P x)) = project u m := by
  apply Eq.trans _ (mean_bits U (Masks.restrict u m))
  exact mean_congr fun x hx => congrArg u (h x hx)

lemma integrable_word_mul (hg : IntegrableOn g U.carrier volume) (F : Path d n → ℝ) :
    IntegrableOn (fun x => F (word U n x) * g x) U.carrier volume := by
  induction n generalizing U with
  | zero =>
    simpa only [word, IntegrableOn] using Integrable.const_mul hg (F Fin.elim0)
  | succ n ih =>
    apply U.full_integrable (thirds d)
    intro a
    apply core_integrable (U := tile U a)
      (ih (hg.mono_set (tile_subset U a)) (fun w => F (Fin.cons a w)))
    intro x hx
    simp only [word_tile U a hx]

lemma integrable_word (U : Cube d) (F : Path d n → ℝ) :
    IntegrableOn (fun x => F (word U n x)) U.carrier volume := by
  simpa only [mul_one] using integrable_word_mul
    (integrableOn_const (C := (1:ℝ)) U.finite) F

lemma mean_word (U : Cube d) (F : Path d n → ℝ) :
    mean U (fun x => F (word U n x)) = (paths d n).avg F := by
  induction n generalizing U with
  | zero =>
    rw [paths, Law.tensor_zero]
    exact mean_const U (F Fin.elim0)
  | succ n ih =>
    rw [mean_tile (integrable_word U F), paths, Law.tensor_cons]
    apply Law.avg_congr
    intro a
    apply Eq.trans _ (ih (tile U a) (fun w => F (Fin.cons a w)))
    exact mean_congr fun _ hx => congrArg F (word_tile U a hx n)

lemma mean_path (U : Cube d) (z : Mask d → ℝ) (f : ℝ → ℝ) (n : ℕ) (m : Mask d) :
    mean U (fun x => f (total z n m (word U n x))) = pathMean z f n m :=
  mean_word U (fun w => f (total z n m w))

lemma mean_acc (U : Cube d) (z : Mask d → ℝ) (n : ℕ) (m : Mask d) :
    mean U (fun x => total z n m (word U n x)) = acc n z m :=
  (mean_word U (total z n m)).trans (mean_total z n m)

end JohnNirenberg.Three

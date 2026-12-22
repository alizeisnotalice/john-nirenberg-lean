module

public import JohnNirenberg.Row

@[expose] public section

/-! On far coordinates only one jump can contribute. Compute its variance on
the whole interval and bound the variance of the two conditional means. -/
noncomputable section
namespace JohnNirenberg.Three.Tensor
open Masks Set Function
variable {d n : ℕ}

lemma part_ignores {α : Type} [Fintype α] (P : Law α) {F : (Fin d → α) → ℝ}
    {i : Fin d} (h : Ignores i F) : P.part i F = 0 := by
  simp only [Law.part, h _ _, Law.variance_const, Law.avg_const]

lemma variance_diff {α : Type} [Fintype α] (P : Law α) {F G : α → ℝ}
    {r : ℝ} (h : ∀ a b, F a - F b = (G a - G b)*r) :
    P.variance F = P.variance G * r^2 := by
  rw [Law.variance_eq, Law.variance_eq, ← Law.avg_mul_const]
  apply Law.avg_congr
  intro a
  have he : F a - P.avg F = (G a - P.avg G)*r := by
    simpa only [Law.avg_sub, Law.avg_const, Law.avg_mul_const] using
      (P.avg_congr (h a))
  rw [he, mul_pow]

namespace Row
variable (R : Row d n) {i : Fin d} {q : Index n}

def size (i : Fin d) (q : Index n) :=
  (grid d n).avg (fun x => (R.jump i q x)^2)

lemma size_nonneg (i : Fin d) (q : Index n) : 0 ≤ R.size i q :=
  Law.avg_nonneg _ fun _ => sq_nonneg _

def excess (i : Fin d) (f : ℝ → ℝ) :=
  ∑ q, active (R.atPos i q) (f (R.atPos i q)) * R.size i q

lemma only_jump (hf : ¬Near (R.center i)) (hp : R.atPos i q ∈ Ioo (0:ℝ) 1)
    {q' : Index n} (hne : q' ≠ q) : R.atPos i q' ∉ Ioo (0:ℝ) 1 :=
  fun hp' => hne (far_unique hf R.positive hp' hp)

lemma excess_single (hf : ¬Near (R.center i)) (hp : R.atPos i q ∈ Ioo (0:ℝ) 1)
    (f : ℝ → ℝ) : R.excess i f = f (R.atPos i q) * R.size i q := by
  rw [excess, Finset.sum_eq_single q]
  · rw [active, ite_eq_left hp]
  · intro q' _ h
    rw [active, ite_eq_right (R.only_jump hf hp h), zero_mul]
  · simp

lemma diff_single (hf : ¬Near (R.center i)) (hp : R.atPos i q ∈ Ioo (0:ℝ) 1)
    (x : GridPoint d n) (a b : Axis n) :
    R.value (update x i a) - R.value (update x i b) =
      (leftOf (R.atPos i q) a - leftOf (R.atPos i q) b) * R.jump i q x := by
  rw [R.diff, Finset.sum_eq_single q]
  · rfl
  · intro q' _ h
    erw [leftOf_diff (R.only_jump hf hp h), zero_mul]
  · simp

lemma ignore_empty (hp : ∀ q, R.atPos i q ∉ Ioo (0:ℝ) 1) : Ignores i R.value := by
  intro x a
  apply sub_eq_zero.mp
  have h := R.diff i x a (x i)
  rw [update_eq_self] at h
  rw [h]
  exact Finset.sum_eq_zero fun q _ => by erw [leftOf_diff (hp q), zero_mul]

lemma excess_empty (hp : ∀ q, R.atPos i q ∉ Ioo (0:ℝ) 1) (f : ℝ → ℝ) :
    R.excess i f = 0 :=
  Finset.sum_eq_zero fun q _ => by rw [active, ite_eq_right (hp q), zero_mul]

lemma part_terminal (hf : ¬Near (R.center i)) :
    (axis n).part i R.value = R.excess i V := by
  by_cases h : ∃ q, R.atPos i q ∈ Ioo (0:ℝ) 1
  · obtain ⟨q,hp⟩ := h
    rw [R.excess_single hf hp, size, ← Law.avg_smul, Law.part]
    apply Law.avg_congr
    intro x
    rw [variance_diff (axis n) (R.diff_single hf hp x), atPos, var_leftOf (R.align i q)
      (Ioo_subset_Icc_self hp)]
  · push Not at h
    rw [R.excess_empty h, part_ignores _ (R.ignore_empty h)]

lemma means_diff (hf : ¬Near (R.center i)) (hp : R.atPos i q ∈ Ioo (0:ℝ) 1) (v : Sign d) :
    childMeans R.value (update v i false) - childMeans R.value (update v i true) =
    2 * tent (R.atPos i q) * childMeans (R.jump i q) v := by
  let f (a : Axis n) := leftOf (refinePos (R.atPos i q) false) a -
    leftOf (refinePos (R.atPos i q) true) a
  have he : (axis n).avg f = 2 * tent (R.atPos i q) :=
    (Law.avg_sub _ _ _).trans (diff_halves (R.align i q) (Ioo_subset_Icc_self hp))
  rw [childMeans, childMeans, ← Law.avg_sub, ← he, childMeans, grid,
    ← avg_indep (axis n) ((R.ignore i q).desc v) f]
  apply Law.avg_congr
  intro x
  rw [descend_bit, descend_bit, R.diff_single hf hp, atPos, leftOf_down (R.align i q),
    leftOf_down (R.align i q)]
  rfl

lemma part_means (hf : ¬Near (R.center i)) :
    fair.part i (childMeans R.value) ≤ R.excess i (fun p => tent p ^ 2) := by
  by_cases h : ∃ q, R.atPos i q ∈ Ioo (0:ℝ) 1
  · obtain ⟨q,hp⟩ := h
    rw [R.excess_single hf hp, size, ← descend_avg, ← Law.avg_smul, Law.part]
    apply Law.avg_mono
    intro v
    rw [fair_variance, R.means_diff hf hp]
    have hh := (grid d n).avg_sq_le (fun x => R.jump i q (descend v x))
    unfold childMeans
    convert mul_le_mul_of_nonneg_left hh (sq_nonneg (tent (R.atPos i q))) using 1
    ring
  · push Not at h
    rw [R.excess_empty h, part_ignores _ (R.ignore_empty h).means]

end Row
end JohnNirenberg.Three.Tensor

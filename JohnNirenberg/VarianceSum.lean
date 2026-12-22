module

public import JohnNirenberg.Variance
public import JohnNirenberg.Budget

@[expose] public section

/-! The product variance estimate for a stack of ancestors.
The unit part of each weight is charged once by telescoping. -/
noncomputable section
namespace JohnNirenberg.Three.Tensor
open Function Real
variable {α β : Type} [Fintype α] [Fintype β] {d : ℕ} {w : β → ℝ}

lemma weighted_square (hw : ∀ j, 1 ≤ w j) (hs : ∑ j, 1/w j ≤ K) (v : β → ℝ) :
    (∑ j, v j)^2 ≤ K * ∑ j, w j * (v j)^2 := by
  have hp (j) : 0 < w j := zero_lt_one.trans_le (hw j)
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun j => (sqrt (w j))⁻¹) (fun j => sqrt (w j) * v j)
  have he (j) : (sqrt (w j))⁻¹ * (sqrt (w j) * v j) = v j :=
    inv_mul_cancel_left₀ (sqrt_pos_of_pos (hp j)).ne' _
  simp only [he, inv_pow, mul_pow, sq_sqrt (hp _).le] at h
  simp only [one_div] at hs
  exact h.trans (mul_le_mul_of_nonneg_right hs (Finset.sum_nonneg
    fun j _ => mul_nonneg (hp _).le (sq_nonneg _)))

variable (P : Law α)

lemma weighted_variance (hw : ∀ j, 1 ≤ w j) (hs : ∑ j, 1/w j ≤ K) (F : β → α → ℝ) :
    P.variance (fun x => ∑ j, F j x) ≤ K * ∑ j, w j * P.variance (F j) := by
  have h := P.avg_mono (fun x => weighted_square hw hs (fun j => F j x - P.avg (F j)))
  simp only [Finset.sum_sub_distrib, Law.avg_smul, Law.avg_sum, ← Law.variance_eq] at h
  rw [Law.variance_eq, Law.avg_sum]
  exact h

lemma weighted_part (hw : ∀ j, 1 ≤ w j) (hs : ∑ j, 1/w j ≤ K)
    (i : Fin d) (F : β → (Fin d → α) → ℝ) :
    P.part i (fun x => ∑ j, F j x) ≤ K * ∑ j, w j * P.part i (F j) := by
  have h := (P.tensor d).avg_mono (fun x =>
    weighted_variance P hw hs (fun j a => F j (update x i a)))
  simp only [Law.avg_smul, Law.avg_sum] at h
  exact h

def Depends (s : Finset (Fin d)) (F : β → (Fin d → α) → ℝ) : Prop :=
  ∀ j x y, (∀ i ∈ s, x i = y i) → F j x = F j y

omit [Fintype β] in
lemma remove {s : Finset (Fin d)} {i : Fin d} {F : β → (Fin d → α) → ℝ}
    (h : Depends (insert i s) F) : Depends s (fun j => P.smooth i (F j)) := by
  intro j x y hx
  apply P.avg_congr
  intro a
  apply h
  intro k hk
  by_cases he : k = i
  · subst k; simp
  · rw [update_of_ne he, update_of_ne he]
    exact hx k ((Finset.mem_insert.mp hk).resolve_left he)

variable {W : β → Fin d → ℝ}

omit [Fintype β] in
lemma part_budget (hw : ∀ j i, 1 ≤ W j i) (s : Finset (Fin d)) (i : Fin d) (hi : i ∉ s)
    (X : (Fin d → α) → ℝ) (j : β) :
    (P.tensor d).variance (P.smooth i X) +
      (∑ k ∈ s, (W j k-1) * P.part k (P.smooth i X)) + W j i * P.part i X ≤
    (P.tensor d).variance X + ∑ k ∈ insert i s, (W j k-1) * P.part k X := by
  have h := Finset.sum_le_sum (s := s) (fun k hk =>
    mul_le_mul_of_nonneg_left (P.part_smooth (show i ≠ k from fun e => hi (e.symm ▸ hk)) X)
      (sub_nonneg.mpr (hw j k)))
  rw [Finset.sum_insert hi, P.variance_split i X]
  linear_combination h

lemma partial_estimate (hw : ∀ j i, 1 ≤ W j i) (hs : ∀ i, ∑ j, 1 / W j i ≤ K)
    (s : Finset (Fin d)) (F : β → (Fin d → α) → ℝ) (hf : Depends s F) :
    (P.tensor d).variance (fun x => ∑ j, F j x) ≤ K *
      ∑ j, ((P.tensor d).variance (F j) + ∑ i ∈ s, (W j i-1) * P.part i (F j)) := by
  induction s using Finset.induction_on generalizing F with
  | empty =>
    obtain ⟨x⟩ := (P.tensor d).tensor_nonempty
    have he : F = fun j _ => F j x := funext fun j => funext fun y =>
      hf j y x (fun _ h => (Finset.notMem_empty _ h).elim)
    rw [he]
    simp [Law.variance_const]
  | @insert i s hi ih =>
    rw [Law.variance_split _ i, Law.smooth_sum]
    apply (add_le_add (ih _ (remove P hf))
      (weighted_part P (fun j => hw j i) (hs i) i F)).trans
    rw [← mul_add, ← Finset.sum_add_distrib]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun j _ => part_budget P hw s i hi (F j) j) K_pos.le

theorem variance_sum (hw : ∀ j i, 1 ≤ W j i) (hs : ∀ i, ∑ j, 1 / W j i ≤ K)
    (F : β → (Fin d → α) → ℝ) :
    (P.tensor d).variance (fun x => ∑ j, F j x) ≤ K *
      ∑ j, ((P.tensor d).variance (F j) + ∑ i, (W j i-1) * P.part i (F j)) :=
  partial_estimate P hw hs Finset.univ F fun j _ _ h =>
    congrArg (F j) (funext fun i => h i (Finset.mem_univ i))

end JohnNirenberg.Three.Tensor

module

public import JohnNirenberg.Differentiation
public import JohnNirenberg.Decay

@[expose] public section

/-! Section 6. Separate ordinary and large first crossings directly on the tree.
The only geometric input in `firstPassage` is (24) for the large crossings. -/
noncomputable section
open MeasureTheory Set
namespace JohnNirenberg.Dyadic
open Three

variable {d : ℕ} {Q : Cube d} {f : Point d → ℝ}

lemma jump_high (f : Point d → ℝ) (u v : ℝ) (n : ℕ) (Q : Cube d)
    (h : u < mean Q f) :
    jump f u v n Q = if v < mean Q f then volume.real Q.carrier else 0 := by
  cases n <;> simp [jump, h]

theorem split_crossings (hf : IntegrableOn f Q.carrier volume)
    (hb : ∀ U : Cube d, U.carrier ⊆ Q.carrier → oscillation U f ≤ 1)
    (s u : ℝ) (hu : u ≤ s) (n : ℕ) :
    hit f s n Q ≤ jump f u (s - L) n Q + hit f u n Q / (2 * L) := by
  induction n generalizing Q with
  | _ =>
    by_cases h : u < mean Q f
    · rw [jump_high f u _ _ Q h, hit_of_gt f u _ Q h]
      split
      · exact (hit_le _ _ _ _).trans (le_add_of_nonneg_right
          (div_nonneg Q.real_pos.le (mul_pos zero_lt_two L_pos).le))
      · rename_i hlow
        rw [zero_add]
        exact hit_gap hf (hb Q Subset.rfl) _ L_pos (le_of_not_gt hlow)
    · have hs : ¬s < mean Q f := fun hs => h (hu.trans_lt hs)
      first
      | solve | simp [hit, jump, h, hs]
      | rename_i n ih
        simp only [hit, jump, ite_eq_right h, ite_eq_right hs, Finset.sum_div, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ =>
          ih (hf.mono_set (Q.child_subset i)) (fun U hU => hb U (hU.trans (Q.child_subset i)))

/-- Formula (24) specialized to the parents selected by a finite first-passage tree. -/
def PackingFor (Q : Cube d) (f : Point d → ℝ) : Prop :=
  ∀ (s : ℝ), shift 21 ≤ s → ∀ n : ℕ,
    jump f (s - shift 21) (s - L) n Q / volume.real Q.carrier ≤
      coeff * (3 / 4 * upper Q f (s - shift 19 + L) +
                3 / 16 * upper Q f (s - shift 20 + L) +
                1 / 16 * upper Q f (s - shift 21 + L))

theorem firstPassage (hf : Normalized Q f) (hp : PackingFor Q f) :
    FirstPassage (maximal Q f) where
  initial := maximal_initial hf
  crossing := by
    intro s hs
    apply ciSup_le
    intro n
    have h₁ := split_crossings hf.integrable hf.bound s (s - shift 21)
      (by norm_num [shift, L]) n
    have h₂ := div_le_div_of_nonneg_right h₁ Q.real_pos.le
    rw [add_div, div_right_comm (hit f (s - shift 21) n Q)] at h₂
    apply h₂.trans
    unfold step
    have hu (m : ℕ) : upper Q f (s - shift m + L) ≤ maximal Q f (s - shift m) :=
      (upper_antitone Q f (le_add_of_nonneg_right L_pos.le)).trans
        (upper_le_maximal hf.integrable _)
    apply add_le_add
    · apply (hp s hs n).trans
      apply mul_le_mul_of_nonneg_left _ coeff_pos.le
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hu 19) (by norm_num))
        (mul_le_mul_of_nonneg_left (hu 20) (by norm_num)))
        (mul_le_mul_of_nonneg_left (hu 21) (by norm_num))
    · exact div_le_div_of_nonneg_right (le_maximal f _ _ _) (mul_pos zero_lt_two L_pos).le

theorem normalized_tail (hf : Normalized Q f) (hp : PackingFor Q f) (hm : PackingFor Q (-f))
    (s : ℝ) : tail Q f s ≤ (2 : ℝ) ^ (1 - s / R) := by
  by_cases hs : s ≤ 1
  · exact (tail_le_one Q f s).trans (small_threshold hs)
  have hpos := (upper_le_maximal hf.integrable s).trans
    ((firstPassage hf hp).bound s (le_of_not_ge hs))
  have hneg := (upper_le_maximal hf.neg.integrable s).trans
    ((firstPassage hf.neg hm).bound s (le_of_not_ge hs))
  have he : {x ∈ Q.carrier | s < |f x - mean Q f|} =
      {x ∈ Q.carrier | s < f x} ∪ {x ∈ Q.carrier | s < (-f) x} := by
    ext x
    simp only [mem_ofPred_eq, hf.centered, sub_zero, lt_abs, mem_union, Pi.neg_apply, and_or_left]
  rw [← two_decay]
  apply le_trans _ (add_le_add hpos hneg)
  unfold tail upper
  rw [he, ← add_div]
  exact div_le_div_of_nonneg_right (measureReal_union_le _ _) Q.real_pos.le

/-- This declaration deliberately exposes the remaining estimate as an argument. -/
theorem dimensionFree_of_packing
    (pack : ∀ d : ℕ, 1 ≤ d → ∀ (Q : Cube d) (f : Point d → ℝ), Normalized Q f → PackingFor Q f) :
    DimensionFree := by
  intro d hd Q f hf hp ht t _
  have hg := normalize hf hp ht
  have hb := ENNReal.toReal_pos hp.ne' ht.ne
  have h := normalized_tail hg (pack d hd Q _ hg) (pack d hd Q _ hg.neg) (t / (bmo Q f).toReal)
  rw [tail_rescale hf hb] at h
  unfold Three.R at h
  rw [show t / (bmo Q f).toReal / 2 ^ 20 = t / (2 ^ 20 * (bmo Q f).toReal) by ring] at h
  exact h

end JohnNirenberg.Dyadic

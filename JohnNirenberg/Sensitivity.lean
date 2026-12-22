module

public import JohnNirenberg.GapMarginals

@[expose] public section

/-! Conditional squared changes, including the zero-gap state. -/
noncomputable section
namespace JohnNirenberg.Three
open Masks Entropy Real

lemma square_between {x y t : ℝ} (h₁ : min x y ≤ t) (h₂ : t ≤ max x y) (c : ℝ) :
    (t-c)^2 ≤ (x-c)^2 + (y-c)^2 := by
  rcases le_total c t with h|h
  · rcases le_max_iff.mp h₂ with he|he
    · exact (pow_le_pow_left₀ (sub_nonneg.mpr h) (sub_le_sub_right he _) 2).trans
        (le_add_of_nonneg_right (sq_nonneg _))
    · exact (pow_le_pow_left₀ (sub_nonneg.mpr h) (sub_le_sub_right he _) 2).trans
        (le_add_of_nonneg_left (sq_nonneg _))
  · rcases min_le_iff.mp h₁ with he|he
    · linarith only [pow_le_pow_left₀ (sub_nonneg.mpr h) (sub_le_sub_left he c) 2,
        sq_nonneg (y-c)]
    · linarith only [pow_le_pow_left₀ (sub_nonneg.mpr h) (sub_le_sub_left he c) 2,
        sq_nonneg (x-c)]

lemma min_change {A B x y z : ℝ} (ha : 0 < A) (hb : 0 < B)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : z = min A B) :
    (damp (min x y) - damp z)^2 ≤
      changeSq (ρ*z) (x/A) + changeSq (ρ*z) (y/B) := by
  have he (t : ℝ) : changeSq (ρ*z) t = (damp (z*t) - damp z)^2 := by
    rw [changeSq, damp, damp, mul_assoc]
  rw [he, he]
  apply square_between
  · rcases le_total A B with h|h
    · apply min_le_of_left_le
      apply damp_anti
      rw [hz, min_eq_left h, mul_div_cancel₀ _ ha.ne']
      exact min_le_left _ _
    · apply min_le_of_right_le
      apply damp_anti
      rw [hz, min_eq_right h, mul_div_cancel₀ _ hb.ne']
      exact min_le_right _ _
  · rcases le_total x y with h|h
    · apply le_max_of_le_left
      apply damp_anti
      rw [min_eq_left h, hz]
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (div_nonneg hx ha.le)).trans_eq
        (mul_div_cancel₀ _ ha.ne')
    · apply le_max_of_le_right
      apply damp_anti
      rw [min_eq_right h, hz]
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (div_nonneg hy hb.le)).trans_eq
        (mul_div_cancel₀ _ hb.ne')

variable {d : ℕ} {u : Sign d → ℝ}

lemma pinned_zero {X : Mask d → ℝ} (h : ∀ n, 0 ≤ X n) (he : (ternary d).avg X = 0)
    (i : Fin d) (e : Option Bool) : pin X i e = 0 := by
  simp only [pin, ternary_zero h he, Law.avg_const]

lemma force_zero {m : Mask d} (h : gap u m = 0) (i : Fin d) (e : Bool) :
    gap u (force m i e) = 0 := by
  have hh := gap_nonneg u (force m i e)
  rw [forced_min] at hh ⊢
  rw [gap_min] at h
  apply le_antisymm _ hh
  rcases min_choice ((ternary d).avg (plus u m)) ((ternary d).avg (minus u m)) with he|he
  · rw [he] at h
    exact min_le_of_left_le (pinned_zero (plus_nonneg _ _) h _ _).le
  · rw [he] at h
    exact min_le_of_right_le (pinned_zero (minus_nonneg _ _) h _ _).le

def change (u : Sign d → ℝ) (m : Mask d) (i : Fin d) (e : Bool) :=
  (damp (gap u (force m i e)) - damp (gap u m))^2

def sensitivity (u : Sign d → ℝ) (m : Mask d) :=
  ∑ i, (change u m i true + change u m i false) / 2

lemma force_cost {m : Mask d} (h : 0 < gap u m) (i : Fin d) (e : Bool) :
    change u m i e ≤
      changeSq (ρ*gap u m) (Entropy.ratio (plus u m) i (some e)) +
      changeSq (ρ*gap u m) (Entropy.ratio (minus u m) i (some e)) := by
  have ht := h
  rw [gap_min, lt_min_iff] at ht
  rw [change, forced_min]
  exact min_change ht.1 ht.2 (pin_nonneg (plus_nonneg _ _) i _)
    (pin_nonneg (minus_nonneg _ _) i _) (gap_min u m)

lemma sensitivity_bound {m : Mask d} (h : 0 < gap u m) :
    sensitivity u m ≤ ((∑ i, changes (ρ*gap u m) (plus u m) i) +
      (∑ i, changes (ρ*gap u m) (minus u m) i)) / 2 := by
  rw [sensitivity, ← Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_le_sum
  intro i _
  unfold changes
  linarith only [force_cost h i true, force_cost h i false]

lemma log_pair {a c z : ℝ} (hz : 0 < z) (h : z = min a c) :
    log (1/a) + log (b/c) ≤ log (b/z^2) := by
  have ha := h.le.trans (min_le_left _ _)
  have hc := h.le.trans (min_le_right _ _)
  have ha' := hz.trans_le ha
  have hc' := hz.trans_le hc
  have hb := b_pos
  rw [← log_mul (by positivity) (by positivity), div_mul_div_comm, one_mul]
  apply log_le_log (by positivity)
  apply div_le_div_of_nonneg_left hb.le (by positivity)
  rw [sq]
  exact mul_le_mul ha hc hz.le ha'.le

/-- Formula (14). Known coordinates have zero change, so the sum can be taken
over all coordinates, with no assumption about the currently unresolved set. -/
theorem sensitivity_le (hu : Boolean u) (m : Mask d) :
    sensitivity u m ≤ charge (gap u m) := by
  rcases (gap_nonneg u m).eq_or_lt with he|h
  · simp only [sensitivity, change, force_zero he.symm, ← he, sub_self, zero_pow
      (by decide : (2:ℕ) ≠ 0), add_zero, zero_div, Finset.sum_const_zero, charge_zero, le_refl]
  have hh := h
  rw [gap_min, lt_min_iff] at hh
  have hv := mul_nonneg ρ_pos.le h.le
  have h₁ := sum_changes hv (plus_nonneg u m) hh.1 (plus_le hu m) (convex_plus u m)
  have h₂ := sum_changes hv (minus_nonneg u m) hh.2 (minus_le hu m) (convex_minus u m)
  have h₃ := mul_le_mul_of_nonneg_left (log_pair h (gap_min u m)) (weight_nonneg (ρ*gap u m))
  have he : charge (gap u m) = 3/2 * weight (ρ*gap u m) * log (b/gap u m^2) := by
    unfold charge weight gain damp
    ring
  rw [he]
  apply le_trans (sensitivity_bound h)
  linear_combination h₁/2 + h₂/2 + 3/2*h₃

end JohnNirenberg.Three

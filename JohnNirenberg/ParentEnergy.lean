module

public import JohnNirenberg.Edge

@[expose] public section

/-! Inequality (15) and the parent energy (11) on the actual finite path space. -/
noncomputable section
namespace JohnNirenberg.Three
open Masks
variable {d : ℕ} {u : Sign d → ℝ}

def jumpEnergy (u : Sign d → ℝ) (n : ℕ) (m : Mask d) :=
  ∑ i, (edge u n m i true + edge u n m i false)/2

def energy (u : Sign d → ℝ) (n : ℕ) (m : Mask d) :=
  gainSq (gap u) n m + η * jumpEnergy u n m

lemma obs_sum (f : Fin d → Mask d → ℝ) (m : Mask d) :
    observe reveal (fun a => ∑ i, f i a) m = ∑ i, observe reveal (f i) m :=
  avg_sum (fun i n => f i (merge m n))

lemma energy_step (u : Sign d → ℝ) (n : ℕ) (m : Mask d) :
    jumpEnergy u (n+1) m ≤ damp (gap u m)^2 *
      observe reveal (fun a => sensitivity u a + jumpEnergy u n a) m := by
  unfold jumpEnergy sensitivity
  simp_rw [← Finset.sum_add_distrib]
  rw [obs_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h := edge_step u n m i true
  have h' := edge_step u n m i false
  rw [obs_add] at h h'
  rw [obs_add]
  have he (X : Mask d → ℝ) :
      observe reveal (fun m => X m / 2) m = observe reveal X m / 2 := Law.avg_div _ _ _
  rw [he, he, obs_add, obs_add]
  linear_combination h/2 + h'/2

lemma sensitivity_nonneg (u : Sign d → ℝ) (m : Mask d) : 0 ≤ sensitivity u m :=
  Finset.sum_nonneg fun _ _ => div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) zero_le_two

lemma current_and_future (hu : Boolean u) (n : ℕ) (m : Mask d) :
    sensitivity u m + jumpEnergy u (n+1) m ≤ bill (gap u) (n+1) m := by
  induction n generalizing m with
  | zero =>
    simpa [jumpEnergy, edge_one, bill, observe, Law.avg_const] using sensitivity_le hu m
  | succ n ih =>
    rw [bill]
    exact add_le_add (sensitivity_le hu m) ((energy_step _ _ _).trans
      (mul_le_mul_of_nonneg_left (obs_mono reveal ih m) (sq_nonneg _)))

theorem jump_bound (hu : Boolean u) (n : ℕ) (m : Mask d) :
    jumpEnergy u n m ≤ bill (gap u) n m := by
  cases n with
  | zero => simp [jumpEnergy, edge_zero, bill]
  | succ n =>
    exact (le_add_of_nonneg_left (sensitivity_nonneg _ _)).trans (current_and_future hu n m)

/-- The unnormalized estimate (11) with all signs and coordinates included.
The left side uses the same G and jump energy at all cutoffs. -/
theorem parent_energy (hu : Boolean u) {i : ℕ} (hi : 17 ≤ i) (n : ℕ) (m : Mask d) :
    energy u n m ≤ 2 * pathMean (kept u (δ i)) gain n m -
      D/b * acc n (kept u (δ i)) m + error i * project u m / b :=
  (add_le_add le_rfl (mul_le_mul_of_nonneg_left (jump_bound hu n m) η_pos.le)).trans
    (common_energy hu hi n m)

end JohnNirenberg.Three

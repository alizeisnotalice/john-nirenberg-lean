module

public import JohnNirenberg.Paths

@[expose] public section

/-! The finite-depth energy summation (19) and the square cost of removing
gaps at small densities. The first-hit bound is an induction on the horizon. -/
noncomputable section
namespace JohnNirenberg.Three
open Masks Set
variable {d : ℕ} {u : Sign d → ℝ} {l : ℝ}

lemma kept_mem (hu : Boolean u) (l : ℝ) (m : Mask d) :
    kept u l m ∈ Icc (0:ℝ) (b*(1-b)) :=
  ⟨kept_nonneg _ _ _, (kept_le u l m).trans (gap_mem hu _).2⟩

lemma kept_acc_le (hu : Boolean u) (l : ℝ) (n : ℕ) (m : Mask d) :
    acc n (kept u l) m ≤ b*(1-b) :=
  (acc_mono n (kept_le u l) m).trans ((acc_le hu _ _).trans (φ_mem (project_mem hu _)).2)

lemma bill_nonneg {z : Mask d → ℝ} (hz : ∀ m, z m ∈ Icc (0:ℝ) (b*(1-b))) (n : ℕ)
    (m : Mask d) : 0 ≤ bill z n m := by
  induction n generalizing m with
  | zero => exact le_rfl
  | succ n ih =>
    exact add_nonneg (charge_nonneg (hz m))
      (mul_nonneg (sq_nonneg _) (obs_nonneg _ ih m))

lemma damped_sum {z : Mask d → ℝ} (hz : ∀ m, z m ∈ Icc (0:ℝ) (b*(1-b)))
    (hb : ∀ n m, acc n z m ≤ b*(1-b)) (n : ℕ) (m : Mask d) :
    η * bill z n m + D/b * acc n z m ≤ 1 - survival z n m := by
  induction n generalizing m with
  | zero => simp [bill, acc, survival, pathMean_zero, damp_zero]
  | succ n ih =>
    have h₁ := obs_mono reveal ih m
    rw [obs_add, obs_smul, obs_smul, obs_sub, obs_const] at h₁
    have h₂ := scalar_energy (hz m)
    have h₃ := mul_le_mul_of_nonneg_left (hb (n+1) m)
      (mul_nonneg (div_nonneg D_pos.le b_pos.le) (sub_nonneg.mpr (damp_sq (hz m).1)))
    rw [acc] at h₃
    rw [acc, bill, survival_succ]
    linear_combination h₂ + (damp (z m))^2 * h₁ + h₃

theorem kept_energy (hu : Boolean u) (l : ℝ) (n : ℕ) (m : Mask d) :
    gainSq (kept u l) n m + η * bill (kept u l) n m ≤
      2 * pathMean (kept u l) gain n m - D/b * acc n (kept u l) m := by
  rw [survival_identity]
  linarith only [damped_sum (kept_mem hu l) (kept_acc_le hu l) n m]

lemma lost_acc (hu : Boolean u) (hl : 0 ≤ l) (n : ℕ) (m : Mask d) :
    acc n (gap u) m - acc n (kept u l) m ≤ l := by
  induction n generalizing m with
  | zero => simpa [acc] using hl
  | succ n ih =>
    by_cases h : l ≤ project u m
    · have he := obs_mono reveal ih m
      rw [obs_sub, obs_const] at he
      rw [acc, acc, show kept u l m = gap u m by rw [kept, ite_eq_left h]]
      linarith
    · exact (sub_le_self _ (acc_nonneg _ (kept_nonneg u l) _)).trans
        ((acc_density hu _ m).trans (le_of_not_ge h))

lemma lost_second (hu : Boolean u) (hl : 0 ≤ l) (n : ℕ) (m : Mask d) :
    second (gap u) n m - second (kept u l) n m ≤ 2*l * acc n (gap u) m := by
  induction n generalizing m with
  | zero => simp [second, pathMean_zero, acc]
  | succ n ih =>
    have hh := obs_mono reveal ih m
    rw [obs_sub, obs_smul] at hh
    have hg := gap_nonneg u m
    rw [second_succ, second_succ, acc]
    by_cases h : l ≤ project u m
    · have he := obs_mono reveal (lost_acc hu hl n) m
      rw [obs_sub, obs_const] at he
      rw [show kept u l m = gap u m by rw [kept, ite_eq_left h]]
      linear_combination hh + 2 * gap u m * he
    · have he := (acc_density hu (n+1) m).trans (le_of_not_ge h)
      rw [acc] at he
      rw [show kept u l m = 0 by rw [kept, ite_eq_right h]]
      linear_combination hh + 2 * gap u m * he + sq_nonneg (gap u m)

lemma lost_square_cost (hu : Boolean u) (hl : 0 ≤ l) (n : ℕ) (m : Mask d) :
    gainSq (gap u) n m - gainSq (kept u l) n m ≤ ρ^2 * (2*l * project u m) := by
  have hh := (paths d n).avg_mono (fun w =>
    gain_square_diff (total_nonneg (kept_nonneg u l) m w) (total_mono (kept_le u l) m w))
  rw [Law.avg_sub, Law.avg_smul, Law.avg_sub] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left ((lost_second hu hl n m).trans
    (mul_le_mul_of_nonneg_left (acc_density hu n m) (by positivity))) (sq_nonneg _))

end JohnNirenberg.Three

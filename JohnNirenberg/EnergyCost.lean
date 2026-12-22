module

public import JohnNirenberg.SumEnergy

@[expose] public section

/-! The loss at low densities in the energy sum, and (11) with the upper
bound from (15) on the left. The cost is independent of the cutoff. -/
noncomputable section
namespace JohnNirenberg.Three
open Masks Real
variable {d : ℕ} {u : Sign d → ℝ} {l z : ℝ}

def smallCost (l : ℝ) := 3 * ρ^2 * l * log (b / l^2)

lemma log_lower (hl : 0 < l) (hs : l ≤ σ) : 2 ≤ log (b/l^2) := by
  have h : (2:ℝ)^3 ≤ b/l^2 := by
    apply (le_div_iff₀ (by positivity)).mpr
    have he := pow_le_pow_left₀ hl.le hs 2
    unfold σ at he
    linarith [b_lower]
  have hh := log_le_log (by norm_num) h
  rw [log_pow] at hh
  norm_num at hh
  linarith [Real.log_two_gt_d9]

lemma smallCost_nonneg (hl : 0 < l) (hs : l ≤ σ) : 0 ≤ smallCost l :=
  mul_nonneg (by positivity) (zero_le_two.trans (log_lower hl hs))

lemma shifted_log (hz : 0 < z) (hzl : z ≤ l) (hs : l ≤ σ) :
    z * log (b/z^2) ≤ l * log (b/l^2) := by
  have hl := hz.trans_le hzl
  have he : b/z^2 = b/l^2 * (l/z)^2 := by field_simp
  rw [he, log_mul (div_pos b_pos (pow_pos hl _)).ne' (by positivity), log_pow]
  have hh := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hl hz)) hz.le
  rw [mul_sub, mul_div_cancel₀ _ hz.ne', mul_one] at hh
  push_cast
  linarith [mul_le_mul_of_nonneg_left (log_lower hl hs) (sub_nonneg.mpr hzl)]

lemma small_charge (hz : 0 ≤ z) (hzl : z ≤ l) (hs : l ≤ σ) :
    charge z ≤ smallCost l * z := by
  rcases hz.eq_or_lt with he|hp
  · rw [← he, charge_zero, mul_zero]
  have hh := pow_le_pow_left₀ (gain_nonneg hz) (gain_le z) 2
  have hu := mul_le_mul hh (add_le_add_right (damp_sq hz) 1)
    (by positivity) (sq_nonneg _)
  have hl := zero_le_two.trans (log_lower hp (hzl.trans hs))
  have h₁ := mul_le_mul_of_nonneg_right hu hl
  have h₂ := mul_le_mul_of_nonneg_left (shifted_log hp hzl hs)
    (show 0 ≤ ρ^2 * z by positivity)
  unfold charge smallCost
  linear_combination 3/2 * h₁ + 3 * h₂

lemma single_cost (hu : Boolean u) (hl : 0 < l) (hs : l ≤ σ) (m : Mask d) :
    charge (gap u m) ≤ charge (kept u l m) + smallCost l * gap u m := by
  by_cases h : l ≤ project u m
  · rw [kept, ite_eq_left h]
    exact le_add_of_nonneg_right (mul_nonneg (smallCost_nonneg hl hs) (gap_nonneg _ _))
  rw [kept, ite_eq_right h, charge_zero, zero_add]
  exact small_charge (gap_nonneg _ _) ((gap_le hu m).trans
    ((φ_le (project_mem hu m).1).trans (le_of_not_ge h))) hs

lemma lost_charge (hu : Boolean u) (hl : 0 < l) (hs : l ≤ σ) (n : ℕ) (m : Mask d) :
    bill (gap u) n m ≤ bill (kept u l) n m + smallCost l * acc n (gap u) m := by
  induction n generalizing m with
  | zero => simp [bill, acc]
  | succ n ih =>
    have h₀ := single_cost hu hl hs m
    have h₁ := obs_mono reveal ih m
    rw [obs_add, obs_smul] at h₁
    have h₂ := pow_le_pow_left₀ (damp_pos _).le (damp_anti (kept_le u l m)) 2
    have h₃ := mul_le_mul_of_nonneg_right h₂ (obs_nonneg reveal (bill_nonneg (kept_mem hu l) n) m)
    have h₄ := mul_le_mul_of_nonneg_right (damp_sq (gap_nonneg u m))
      (mul_nonneg (smallCost_nonneg hl hs) (obs_nonneg reveal (acc_nonneg n (gap_nonneg u)) m))
    rw [bill, bill, acc]
    linear_combination h₀ + damp (gap u m)^2 * h₁ + h₃ + h₄

def commonCost (u : Sign d → ℝ) (n : ℕ) (m : Mask d) :=
  gainSq (gap u) n m + η * bill (gap u) n m

/-- (11) before division by the initial density, with the accumulated charges
from (15). The two error terms sum exactly to the specified e_i. -/
theorem common_energy (hu : Boolean u) {i : ℕ} (hi : 17 ≤ i) (n : ℕ) (m : Mask d) :
    commonCost u n m ≤ 2 * pathMean (kept u (δ i)) gain n m -
      D/b * acc n (kept u (δ i)) m + error i * project u m / b := by
  have h₁ := lost_charge hu (δ_pos i) (δ_le hi) n m
  have h₂ := mul_le_mul_of_nonneg_left (acc_density hu n m)
    (smallCost_nonneg (δ_pos i) (δ_le hi))
  have h₃ := lost_square_cost hu (δ_pos i).le n m
  have h₄ := kept_energy hu (δ i) n m
  have he : error i * project u m / b = ρ^2 * (2*δ i * project u m) +
      η * (smallCost (δ i) * project u m) := by
    unfold error smallCost ρ
    ring
  rw [he, commonCost]
  have := η_pos
  linear_combination η * h₁ + η * h₂ + h₃ + h₄

end JohnNirenberg.Three

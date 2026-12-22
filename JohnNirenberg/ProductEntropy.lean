module

public import JohnNirenberg.Marginals
public import JohnNirenberg.ExponentialTriple

@[expose] public section

/-! Entropy estimate (12). Compare the density with the product of its own
marginals, whose mean is exactly one. This proof includes vanishing marginals. -/
noncomputable section
namespace JohnNirenberg.Three.Entropy
open Masks Real
variable {d : ℕ} {X : Mask d → ℝ} {R : ℝ}

def ratio (X : Mask d → ℝ) (i : Fin d) (a : Option Bool) :=
  pin X i a / (ternary d).avg X

def H (f : Option Bool → ℝ) :=
  (letter reveal).avg (fun a => f a * log (f a))

lemma pointwise (hn : ∀ m, 0 ≤ X m) (hu : ∀ m, X m ≤ R) (m : Mask d) :
    X m * (∑ i, log (pin X i (m i))) ≤
      log R * X m + (∏ i, pin X i (m i)) - X m := by
  rcases (hn m).eq_or_lt with h|h
  · rw [← h, zero_mul, mul_zero, zero_add, sub_zero]
    exact Finset.prod_nonneg fun _ _ => pin_nonneg hn _ _
  let Y := ∏ i, pin X i (m i)
  have hy : 0 < Y := Finset.prod_pos fun i _ => pin_pos hn h i
  have hh := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hy h)) h.le
  rw [log_div hy.ne' h.ne', mul_sub, mul_sub, mul_div_cancel₀ _ h.ne', mul_one] at hh
  rw [← Real.log_prod (fun i _ => (pin_pos hn h i).ne')]
  change X m * log Y ≤ log R * X m + Y - X m
  linarith [mul_le_mul_of_nonneg_left (log_le_log h (hu m)) h.le]

lemma normalized (hn : ∀ m, 0 ≤ X m) (he : (ternary d).avg X = 1)
    (hu : ∀ m, X m ≤ R) : ∑ i, H (pin X i) ≤ log R := by
  have hh := (ternary d).avg_mono (pointwise hn hu)
  have h₁ : (ternary d).avg (fun m => ∏ i, pin X i (m i)) = 1 := by
    rw [avg_product (pin X)]
    simp only [avg_pin, he, Finset.prod_const_one]
  rw [Law.avg_sub, Law.avg_add, Law.avg_smul, h₁, he, mul_one, add_sub_cancel_right] at hh
  have he' (i) : H (pin X i) =
      (ternary d).avg (fun m => X m * log (pin X i (m i))) :=
    (avg_pin_mul X i (fun a => log (pin X i a))).symm
  simp_rw [he']
  rw [← avg_sum]
  simpa only [Finset.mul_sum] using hh

theorem product_bound (hn : ∀ m, 0 ≤ X m) (he : 0 < (ternary d).avg X)
    (hu : ∀ m, X m ≤ R) :
    ∑ i, H (ratio X i) ≤ log (R / (ternary d).avg X) := by
  let Y := fun m => X m / (ternary d).avg X
  have hy : (ternary d).avg Y = 1 := by
    unfold Y
    rw [Law.avg_div, div_self he.ne']
  have hr : ratio X = pin Y := by
    funext i a
    simp only [ratio, pin, Y, Law.avg_div]
  rw [hr]
  exact normalized (fun m => div_nonneg (hn m) he.le) hy
    (fun m => div_le_div_of_nonneg_right (hu m) he.le)

lemma sum_ratio (he : 0 < (ternary d).avg X) (i : Fin d) :
    ratio X i (some true) + ratio X i (some false) + ratio X i none = 3 := by
  have h := avg_pin X i
  rw [letter_sum] at h
  unfold ratio
  rw [← add_div, ← add_div, div_eq_iff he.ne']
  linarith

def ConvexLetters (X : Mask d → ℝ) : Prop :=
  ∀ i, 2 * pin X i none ≤ pin X i (some true) + pin X i (some false)

lemma ratio_pair (he : 0 < (ternary d).avg X) (hc : ConvexLetters X) (i : Fin d) :
    2 ≤ ratio X i (some true) + ratio X i (some false) := by
  have h := avg_pin X i
  rw [letter_sum] at h
  unfold ratio
  rw [← add_div, le_div_iff₀ he]
  linarith [hc i]

def changes (v : ℝ) (X : Mask d → ℝ) (i : Fin d) :=
  changeSq v (ratio X i (some true)) + changeSq v (ratio X i (some false))

theorem sum_changes {v : ℝ} (hv : 0 ≤ v) (hn : ∀ m, 0 ≤ X m) (he : 0 < (ternary d).avg X)
    (hu : ∀ m, X m ≤ R) (hc : ConvexLetters X) :
    ∑ i, changes v X i ≤ 3 * weight v * log (R / (ternary d).avg X) := by
  have hi (i : Fin d) : changes v X i ≤ 3 * weight v * H (ratio X i) := by
    have ha (a) : 0 ≤ ratio X i a := div_nonneg (pin_nonneg hn i a) he.le
    unfold changes H
    rw [letter_sum]
    apply le_trans (change_entropy hv (ha _) (ha _) (ha _) (sum_ratio he i) (ratio_pair he hc i))
    exact le_of_eq (by ring)
  apply le_trans (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i))
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (product_bound hn he hu)
    (mul_nonneg (by norm_num) (weight_nonneg v))

end JohnNirenberg.Three.Entropy

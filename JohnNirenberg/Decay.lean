module

public import JohnNirenberg.Constants

@[expose] public section

/-! From the three delays in (25) to the exact base-two exponent. -/
noncomputable section
namespace JohnNirenberg.Three

/-- Only the two scalar first-passage facts used in the induction. -/
structure FirstPassage (P : ℝ → ℝ) : Prop where
  initial : ∀ s : ℝ, 0 < s → P s ≤ 1 / (2 * s)
  crossing : ∀ s : ℝ, shift 21 ≤ s →
    P s ≤ step (P (s - shift 19)) (P (s - shift 20)) (P (s - shift 21))

lemma decay_antitone : Antitone decay := by
  intro x y h
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
  exact div_le_div_of_nonneg_right (neg_le_neg h) R_pos.le

lemma decay_R : decay R = 1 / 2 := by
  unfold decay
  rw [neg_div, div_self R_pos.ne', Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    Real.rpow_one, one_div]

lemma decay_two_R : decay (2 * R) = 1 / 4 := by
  unfold decay
  rw [neg_div, mul_div_cancel_right₀ _ R_pos.ne',
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), Real.rpow_two]
  norm_num

lemma FirstPassage.base {P : ℝ → ℝ} (hp : FirstPassage P)
    {s : ℝ} (h : 1 ≤ s) (hu : s ≤ 1 + shift 21) : P s ≤ decay s := by
  refine (hp.initial s (by linarith)).trans ?_
  by_cases hR : s ≤ R
  · apply le_trans _ (decay_antitone hR)
    rw [decay_R]
    gcongr
    linarith
  · have hs : s ≤ 2 * R := hu.trans (by norm_num [shift, L, R])
    apply le_trans _ (decay_antitone hs)
    rw [decay_two_R]
    have hr : 2 ≤ R := by norm_num [R]
    gcongr
    linarith

theorem FirstPassage.bound {P : ℝ → ℝ} (hp : FirstPassage P)
    (s : ℝ) (hs : 1 ≤ s) : P s ≤ decay s := by
  obtain ⟨n, hn⟩ := exists_nat_ge s
  induction n generalizing s with
  | zero => norm_num at hn; linarith
  | succ n ih =>
    by_cases hu : s ≤ 1 + shift 21
    · exact hp.base hs hu
    push Not at hu
    rw [Nat.cast_succ] at hn
    have lower (m : ℕ) (hm : 1 ≤ shift m) (hm' : shift m ≤ shift 21) :
        P (s - shift m) ≤ decay (s - shift m) :=
      ih (s - shift m) (by linarith) (by linarith)
    exact (hp.crossing s (by linarith)).trans
      ((step_mono (lower 19 (by norm_num [shift,L]) (by norm_num [shift,L]))
        (lower 20 (by norm_num [shift,L]) (by norm_num [shift,L]))
        (lower 21 (by norm_num [shift,L]) le_rfl)).trans (step_decay s))

lemma two_decay (s : ℝ) : decay s + decay s = (2 : ℝ) ^ (1 - s / R) := by
  rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_one,
    ← neg_div, ← two_mul]
  rfl

lemma small_threshold {s : ℝ} (hs : s ≤ 1) : 1 ≤ (2 : ℝ) ^ (1 - s / R) := by
  apply Real.one_le_rpow (by norm_num)
  exact sub_nonneg.mpr ((div_le_one R_pos).mpr (hs.trans (by norm_num [R])))

end JohnNirenberg.Three

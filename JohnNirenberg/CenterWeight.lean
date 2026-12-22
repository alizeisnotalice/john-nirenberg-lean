module

public import JohnNirenberg.BadCells

@[expose] public section

/-! Centered weights on an actual cube and their pairings with the level sets. -/
noncomputable section
namespace JohnNirenberg.Three
open MeasureTheory Set Masks

variable {d n : ℕ} {Q P : Cube d} {f : Point d → ℝ} {s : ℝ} {i : ℕ}

/-- A step function on a ternary subdivision with the parent mean removed. -/
def centered (P : Cube d) (F : Path d n → ℝ) :=
  P.carrier.indicator (fun x => F (word P n x) - (paths d n).avg F)

def G (u : Sign d → ℝ) (n : ℕ) (w : Path d n) := gain (total (gap u) n (Masks.hidden d) w)
def W (P : Cube d) (u : Sign d → ℝ) (n : ℕ) := centered P (G u n)

lemma centered_integrable (P : Cube d) (F : Path d n → ℝ) :
    Integrable (centered P F) volume := by
  apply (integrable_indicator_iff P.measurable).mpr
  exact Integrable.sub (integrable_word P F) (integrableOn_const P.finite)

lemma centered_zero (P : Cube d) (F : Path d n → ℝ) :
    (∫ x, centered P F x ∂volume) = 0 := by
  rw [centered, integral_indicator P.measurable, integral_eq_mean, mean_sub (integrable_word P F)
    (integrableOn_const P.finite), mean_const, mean_word, sub_self, zero_mul]

lemma pair_centered (hf : IntegrableOn f Q.carrier volume) (hP : P.carrier ⊆ Q.carrier)
    (F : Path d n → ℝ) (s : ℝ) (i : ℕ) :
    pairing Q f s (centered P F) i =
      (mean P (fun x => F (word P n x) * inside f s i x) -
        (paths d n).avg F * mean P (inside f s i)) * volume.real P.carrier := by
  have he : (level f s i).indicator (centered P F) = P.carrier.indicator (fun x =>
      F (word P n x) * inside f s i x - (paths d n).avg F * inside f s i x) := by
    funext x
    by_cases h : x ∈ level f s i <;> by_cases h' : x ∈ P.carrier <;>
      simp [centered, inside, h, h']
  have hg := int_inside (hf.mono_set hP) s i
  rw [pairing, he, setIntegral_indicator P.measurable, inter_eq_right.mpr hP, integral_eq_mean,
    mean_sub (integrable_word_mul hg F) (Integrable.const_mul hg _), mean_mul]

lemma discarded (hf : Normalized Q f) (hP : P.carrier ⊆ Q.carrier)
    (hi : 1 ≤ i) (s : ℝ) (n : ℕ) :
    tested P (miss f s i) (kept (pick P f s) (δ i)) n (Masks.hidden d) ≤
      density (pick P f s) / L := by
  apply (tested_miss hf hP Subset.rfl (initial P) hi s n).trans
  have h₁ := deficit_bound hf hP s
  have h₂ := acc_density (pick_boolean P f s) n (Masks.hidden d)
  rw [project_hidden_all] at h₂
  have hl := L_pos
  apply (mul_le_mul_iff_right₀ hl).mp
  field_simp
  linarith

lemma gain_test_point (P : Cube d) (u : Sign d → ℝ) (n : ℕ) (x : Point d) :
    gain (total (kept u (δ i)) n (Masks.hidden d) (word P n x)) ≤
      G u n (word P n x) * inside f s i x +
      ρ * (total (kept u (δ i)) n (Masks.hidden d) (word P n x) * miss f s i x) := by
  rw [miss, inside_value]
  split
  · rw [mul_one, sub_self, mul_zero, mul_zero, add_zero]
    exact gain_mono (total_mono (kept_le _ _) _ _)
  · rw [mul_zero, zero_add, sub_zero, mul_one]
    exact gain_le _

lemma gain_test (hf : Normalized Q f) (hP : P.carrier ⊆ Q.carrier)
    (hi : 1 ≤ i) (s : ℝ) (n : ℕ) :
    pathMean (kept (pick P f s) (δ i)) gain n (Masks.hidden d) ≤
      mean P (fun x => G (pick P f s) n (word P n x) * inside f s i x) +
      ρ * (density (pick P f s)/L) := by
  let u := pick P f s
  let T := total (kept u (δ i)) n (Masks.hidden d)
  have hg := hf.integrable.mono_set hP
  have h₁ := integrable_word_mul (int_inside hg s i) (G u n)
  have h₂ := integrable_word_mul (int_miss hg s i) T
  rw [← mean_path P]
  have h := mean_mono (g := fun x => G u n (word P n x) * inside f s i x +
    ρ * (T (word P n x) * miss f s i x)) (integrable_word P (fun w => gain (T w)))
    (Integrable.add h₁ (Integrable.const_mul h₂ ρ)) (gain_test_point P u n)
  rw [mean_add h₁ (Integrable.const_mul h₂ _), mean_mul] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (discarded hf hP hi s n) ρ_pos.le))

end JohnNirenberg.Three

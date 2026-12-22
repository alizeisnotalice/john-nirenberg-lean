module

public import JohnNirenberg.Budget
public import JohnNirenberg.Differentiation

@[expose] public section

/-! Section 5. Nested level sets are tested against the same function W.
Integrals are relative to the original Lebesgue measure. -/
noncomputable section
open MeasureTheory Set
namespace JohnNirenberg.Three
variable {d : ℕ} {Q : Cube d} {f W : Point d → ℝ}

def height (s : ℝ) (m : ℕ) : ℝ := s - shift m + L
def level (f : Point d → ℝ) (s : ℝ) (m : ℕ) : Set (Point d) :=
  {x | height s m < f x}
def test (f : Point d → ℝ) (s : ℝ) (W : Point d → ℝ) (x : Point d) : ℝ :=
  (level f s 19).indicator W x / 2 + (level f s 20).indicator W x / 4 +
    (level f s 21).indicator W x / 4
def testSquare (f : Point d → ℝ) (s : ℝ) (x : Point d) : ℝ :=
  3 / 4 * (level f s 19).indicator (fun _ => (1 : ℝ)) x +
  3 / 16 * (level f s 20).indicator (fun _ => (1 : ℝ)) x +
  1 / 16 * (level f s 21).indicator (fun _ => (1 : ℝ)) x

lemma level_mono (f : Point d → ℝ) (s : ℝ) {m n : ℕ} (h : m ≤ n) :
    level f s m ⊆ level f s n := by
  have hs : shift m ≤ shift n := by
    unfold shift
    gcongr
    norm_num
  intro x hx
  exact lt_of_le_of_lt (add_le_add_left (sub_le_sub_left hs s) L) hx

lemma test_sq (f : Point d → ℝ) (s : ℝ) (x : Point d) :
    (test f s (fun _ => 1) x)^2 = testSquare f s x := by
  have h₁ := level_mono f s (by decide : 19 ≤ 20)
  have h₂ := level_mono f s (by decide : 20 ≤ 21)
  by_cases ha : x ∈ level f s 19
  · norm_num [test, testSquare, ha, h₁ ha, h₂ (h₁ ha)]
  by_cases hb : x ∈ level f s 20
  · norm_num [test, testSquare, ha, hb, h₂ hb]
  by_cases hc : x ∈ level f s 21 <;> norm_num [test, testSquare, ha, hb, hc]

lemma test_mul (f W : Point d → ℝ) (s : ℝ) (x : Point d) :
    test f s W x = W x * test f s (fun _ => 1) x := by
  have he (m : ℕ) : (level f s m).indicator W x =
      W x * (level f s m).indicator (fun _ => (1 : ℝ)) x := by
    by_cases h : x ∈ level f s m <;> simp [h]
  unfold test
  rw [he 19, he 20, he 21]
  ring

lemma square_pointwise (f W : Point d → ℝ) (s : ℝ) (x : Point d) :
    2 * K * test f s W x ≤ W x ^ 2 + K ^ 2 * testSquare f s x := by
  rw [test_mul, ← test_sq]
  nlinarith only [sq_nonneg (W x - K * test f s (fun _ => 1) x)]

lemma measurable_level (hf : IntegrableOn f Q.carrier volume) (s : ℝ) (m : ℕ) :
    NullMeasurableSet (level f s m) (volume.restrict Q.carrier) :=
  nullMeasurableSet_lt aemeasurable_const (Integrable.aemeasurable hf)

lemma integrable_test (hf : IntegrableOn f Q.carrier volume)
    (hw : IntegrableOn W Q.carrier volume) (s : ℝ) :
    IntegrableOn (test f s W) Q.carrier volume := by
  have h (m : ℕ) := Integrable.indicator₀ hw (measurable_level hf s m)
  exact (((h 19).div_const 2).add ((h 20).div_const 4)).add ((h 21).div_const 4)

lemma integrable_unit (hf : IntegrableOn f Q.carrier volume) (s : ℝ) (m : ℕ) :
    Integrable ((level f s m).indicator (fun _ => (1 : ℝ))) (volume.restrict Q.carrier) :=
  Integrable.indicator₀ (integrableOn_const Q.finite) (measurable_level hf s m)

lemma integrable_testSquare (hf : IntegrableOn f Q.carrier volume) (s : ℝ) :
    IntegrableOn (testSquare f s) Q.carrier volume :=
  (((integrable_unit hf s 19).const_mul (3/4)).add
    ((integrable_unit hf s 20).const_mul (3/16))).add ((integrable_unit hf s 21).const_mul (1/16))

lemma integral_unit (hf : IntegrableOn f Q.carrier volume) (s : ℝ) (m : ℕ) :
    (∫ x in Q.carrier, (level f s m).indicator (fun _ => (1 : ℝ)) x ∂volume) =
      volume.real {x ∈ Q.carrier | height s m < f x} := by
  rw [integral_indicator₀ (measurable_level hf s m), setIntegral_const, smul_eq_mul, mul_one,
    Measure.real, Measure.restrict_apply' Q.measurable, inter_comm]
  rfl

theorem integral_testSquare (hf : IntegrableOn f Q.carrier volume) (s : ℝ) :
    (∫ x in Q.carrier, testSquare f s x ∂volume) / volume.real Q.carrier =
      3 / 4 * Dyadic.upper Q f (height s 19) +
      3 / 16 * Dyadic.upper Q f (height s 20) +
      1 / 16 * Dyadic.upper Q f (height s 21) := by
  have ha := (integrable_unit hf s 19).const_mul (3/4)
  have hb := (integrable_unit hf s 20).const_mul (3/16)
  have hc := (integrable_unit hf s 21).const_mul (1/16)
  unfold testSquare
  erw [integral_add (ha.add hb) hc, integral_add ha hb, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_unit hf s 19, integral_unit hf s 20, integral_unit hf s 21]
  unfold Dyadic.upper
  ring

theorem square_integral (hf : IntegrableOn f Q.carrier volume)
    (hw : IntegrableOn W Q.carrier volume)
    (hw₂ : IntegrableOn (fun x => W x ^ 2) Q.carrier volume) (s : ℝ) :
    2 * K * (∫ x in Q.carrier, test f s W x ∂volume) ≤
      (∫ x in Q.carrier, W x ^ 2 ∂volume) +
        K ^ 2 * (∫ x in Q.carrier, testSquare f s x ∂volume) := by
  have h := integral_mono (Integrable.const_mul (integrable_test hf hw s) (2 * K))
    (Integrable.add hw₂ (Integrable.const_mul (integrable_testSquare hf s) (K ^ 2)))
    (square_pointwise f W s)
  simp only [Pi.add_apply] at h
  rw [integral_const_mul, integral_add hw₂
    (Integrable.const_mul (integrable_testSquare hf s) (K ^ 2)), integral_const_mul] at h
  exact h

end JohnNirenberg.Three

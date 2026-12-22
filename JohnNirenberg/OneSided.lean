module

public import JohnNirenberg.Cubes
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Equation (2) and its use on arbitrary subcubes. -/
noncomputable section
open MeasureTheory Set
namespace JohnNirenberg
variable {d : ℕ} {Q : Cube d} {f : Point d → ℝ}

/-- Positive excess over a constant, expressed by the absolute value. -/
def excess (f : Point d → ℝ) (c : ℝ) (x : Point d) : ℝ :=
  (|f x - c| + (f x - c)) / 2

theorem excess_nonneg (f : Point d → ℝ) (c : ℝ) (x : Point d) : 0 ≤ excess f c x := by
  unfold excess
  linarith [neg_le_abs (f x - c)]

theorem sub_le_excess (f : Point d → ℝ) (c : ℝ) (x : Point d) : f x - c ≤ excess f c x := by
  unfold excess
  linarith [le_abs_self (f x - c)]

theorem integrable_excess (hf : IntegrableOn f Q.carrier volume) (c : ℝ) :
    IntegrableOn (excess f c) Q.carrier volume := by
  have hc : IntegrableOn (fun _ : Point d => c) Q.carrier volume := integrableOn_const Q.finite
  have h := Integrable.sub hf hc
  exact (h.abs.add h).div_const _

theorem integral_eq_mean (Q : Cube d) (f : Point d → ℝ) :
    (∫ x in Q.carrier, f x ∂volume) = mean Q f * volume.real Q.carrier := by
  rw [mean_eq, div_mul_cancel₀ _ Q.real_pos.ne']

theorem centered_excess_integral (hf : IntegrableOn f Q.carrier volume) :
    (∫ x in Q.carrier, excess f (mean Q f) x ∂volume) =
      oscillation Q f * volume.real Q.carrier / 2 := by
  have hc : IntegrableOn (fun _ : Point d => mean Q f) Q.carrier volume :=
    integrableOn_const Q.finite
  have h : Integrable (fun x => f x - mean Q f) (volume.restrict Q.carrier) := Integrable.sub hf hc
  unfold excess
  rw [integral_div, integral_add h.abs h, integral_eq_mean, integral_eq_mean, mean_center hf,
    sub_self, zero_mul, add_zero]
  rfl

theorem half_deviation (hf : IntegrableOn f Q.carrier volume) (hb : oscillation Q f ≤ 1) :
    (∫ x in Q.carrier, excess f (mean Q f) x ∂volume) ≤ volume.real Q.carrier / 2 := by
  rw [centered_excess_integral hf]
  exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right hb Q.real_pos.le).trans
    (one_mul _).le) (by norm_num)

theorem mean_gap_le_excess (hf : IntegrableOn f Q.carrier volume) (c : ℝ) :
    (mean Q f - c) * volume.real Q.carrier ≤ ∫ x in Q.carrier, excess f c x ∂volume := by
  have hc : IntegrableOn (fun _ : Point d => c) Q.carrier volume := integrableOn_const Q.finite
  rw [← mean_center hf, ← integral_eq_mean]
  exact setIntegral_mono_on (Integrable.sub hf hc) (integrable_excess hf c)
    Q.measurable (fun x _ => sub_le_excess f c x)

theorem Normalized.neg_bound (hf : Normalized Q f) (U : Cube d) (hu : U.carrier ⊆ Q.carrier) :
    (∫ x in U.carrier, excess (-f) (-(mean U f)) x ∂volume) ≤ volume.real U.carrier / 2 := by
  rw [← mean_neg]
  exact half_deviation (hf.neg.integrable.mono_set hu) (hf.neg.bound U hu)

end JohnNirenberg

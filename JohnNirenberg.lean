module

public import JohnNirenberg.TreeEstimate

@[expose] public section

/-! The finite-cube dimension-free John–Nirenberg inequality, in base two
and in natural exponential form. -/
noncomputable section
namespace JohnNirenberg
open MeasureTheory
open scoped ENNReal

/-- Two-sided tail, centered at the cube mean, with prefactor 2 and
decay rate log(2)/2^20, uniformly in the positive dimension. -/
theorem dimensionFree : DimensionFree :=
  Three.dimensionFree_of_tensor Three.tensorEstimate

theorem rate_pos : 0 < Real.log 2 / (2:ℝ)^20 :=
  div_pos (Real.log_pos (by norm_num)) (by positivity)

lemma base_two (t B : ℝ) :
    (2:ℝ) ^ (1 - t / (2^20 * B)) =
      2 * Real.exp (-(Real.log 2 / 2^20) * t / B) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  have he : Real.log 2 * (1 - t / (2^20 * B)) =
      Real.log 2 + -(Real.log 2 / 2^20) * t / B := by
    rw [← div_div]
    ring
  rw [he, Real.exp_add, Real.exp_log (by norm_num : (0:ℝ) < 2)]

/-- The conclusion with explicit constants, valid on every finite cube. -/
theorem johnNirenberg (d : ℕ) (hd : 1 ≤ d) (Q : Cube d) (f : Point d → ℝ)
    (hf : IntegrableOn f Q.carrier volume) (hp : 0 < bmo Q f) (hb : bmo Q f < ∞)
    (t : ℝ) (ht : 0 < t) :
    volume.real {x ∈ Q.carrier | |f x - mean Q f| > t} / volume.real Q.carrier ≤
      2 * Real.exp (-(Real.log 2 / 2^20) * t / (bmo Q f).toReal) := by
  rw [← base_two]
  exact dimensionFree d hd Q f hf hp hb t ht

theorem exists_constants :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ d : ℕ, 1 ≤ d → ∀ (Q : Cube d) (f : Point d → ℝ),
        IntegrableOn f Q.carrier volume → 0 < bmo Q f → bmo Q f < ∞ →
          ∀ t : ℝ, 0 < t → tail Q f t ≤ C₁ * Real.exp (-C₂ * t / (bmo Q f).toReal) :=
  ⟨2, Real.log 2 / 2^20, zero_lt_two, rate_pos, johnNirenberg⟩

end JohnNirenberg

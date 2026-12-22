import JohnNirenberg.Basic
open MeasureTheory Metric
open scoped ENNReal

namespace Target
noncomputable section

def region {d : ℕ} (Q : JohnNirenberg.Cube d) : Set (Fin d → ℝ) :=
  closedBall Q.center Q.radius

def avg {d : ℕ} (U : JohnNirenberg.Cube d) (f : (Fin d → ℝ) → ℝ) : ℝ :=
  ⨍ x in region U, f x ∂volume

def B {d : ℕ} (Q : JohnNirenberg.Cube d) (f : (Fin d → ℝ) → ℝ) : ℝ≥0∞ :=
  ⨆ (U : JohnNirenberg.Cube d) (_ : region U ⊆ region Q),
    ENNReal.ofReal (⨍ x in region U, |f x - avg U f| ∂volume)

def statement : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ (Q : JohnNirenberg.Cube d) (f : (Fin d → ℝ) → ℝ),
    IntegrableOn f (region Q) volume → 0 < B Q f → B Q f < ∞ → ∀ t : ℝ, 0 < t →
      (volume {x ∈ region Q | |f x - avg Q f| > t}).toReal / (volume (region Q)).toReal ≤
        (2 : ℝ) ^ (1 - t / (2^20 * (B Q f).toReal))

def exponential : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ (Q : JohnNirenberg.Cube d) (f : (Fin d → ℝ) → ℝ),
    IntegrableOn f (region Q) volume → 0 < B Q f → B Q f < ∞ → ∀ t : ℝ, 0 < t →
      (volume {x ∈ region Q | |f x - avg Q f| > t}).toReal / (volume (region Q)).toReal ≤
        2 * Real.exp (-(Real.log 2 / 2^20) * t / (B Q f).toReal)

def existence : Prop :=
  ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
    ∀ d : ℕ, 1 ≤ d → ∀ (Q : JohnNirenberg.Cube d) (f : (Fin d → ℝ) → ℝ),
      IntegrableOn f (region Q) volume → 0 < B Q f → B Q f < ∞ → ∀ t : ℝ, 0 < t →
        (volume {x ∈ region Q | |f x - avg Q f| > t}).toReal / (volume (region Q)).toReal ≤
          C₁ * Real.exp (-C₂ * t / (B Q f).toReal)

example : statement = JohnNirenberg.DimensionFree := rfl

end
end Target

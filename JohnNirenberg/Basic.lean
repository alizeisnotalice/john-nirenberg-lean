module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! The finite-cube problem. The norm on `Fin d → ℝ` is the sup norm.
The BMO supremum is taken in ℝ≥0∞ before we assume finiteness. -/
noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace JohnNirenberg

abbrev Point (d : ℕ) := Fin d → ℝ

structure Cube (d : ℕ) where
  center : Point d
  radius : ℝ
  pos : 0 < radius

variable {d : ℕ}

def Cube.carrier (Q : Cube d) : Set (Point d) := closedBall Q.center Q.radius

def mean (Q : Cube d) (f : Point d → ℝ) : ℝ :=
  ⨍ x in Q.carrier, f x ∂volume

def oscillation (Q : Cube d) (f : Point d → ℝ) : ℝ :=
  mean Q (fun x => |f x - mean Q f|)

def bmo (Q : Cube d) (f : Point d → ℝ) : ℝ≥0∞ :=
  ⨆ (R : Cube d) (_ : R.carrier ⊆ Q.carrier), ENNReal.ofReal (oscillation R f)

def tail (Q : Cube d) (f : Point d → ℝ) (t : ℝ) : ℝ :=
  volume.real {x ∈ Q.carrier | t < |f x - mean Q f|} / volume.real Q.carrier

/-- The public goal, with no grid or auxiliary regularity hypotheses. -/
def DimensionFree : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (Q : Cube d) (f : Point d → ℝ),
    IntegrableOn f Q.carrier volume → 0 < bmo Q f → bmo Q f < ∞ →
    ∀ t : ℝ, 0 < t →
      tail Q f t ≤ (2 : ℝ) ^ (1 - t / (2 ^ 20 * (bmo Q f).toReal))

end JohnNirenberg

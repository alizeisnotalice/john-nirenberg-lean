module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-! The finite-cube question using only Mathlib. A cube is given by its center
and a single positive radius. The two formulations use the ordinary integral
divided by the volume and all positive-side subcubes, including the ambient one. -/

noncomputable section
namespace JohnNirenbergStatement
open MeasureTheory Set
open scoped ENNReal

variable {d : ℕ}

def cube (c : Fin d → ℝ) (r : ℝ) : Set (Fin d → ℝ) :=
  univ.pi fun i => Icc (c i - r) (c i + r)

def average (Q : Set (Fin d → ℝ)) (f : (Fin d → ℝ) → ℝ) : ℝ :=
  (∫ x in Q, f x ∂volume) / volume.real Q

def seminorm (Q : Set (Fin d → ℝ)) (f : (Fin d → ℝ) → ℝ) : ℝ≥0∞ :=
  ⨆ (a : Fin d → ℝ) (s : ℝ) (_ : 0 < s) (_ : cube a s ⊆ Q),
    ENNReal.ofReal (average (cube a s) fun x => |f x - average (cube a s) f|)

/-- Uniformity is expressed by quantifying over dimensions after fixing the constants. -/
def Estimate (C₁ C₂ : ℝ) : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (c : Fin d → ℝ) (r : ℝ), 0 < r →
    ∀ f : (Fin d → ℝ) → ℝ, IntegrableOn f (cube c r) volume →
      0 < seminorm (cube c r) f → seminorm (cube c r) f < ∞ →
      ∀ t : ℝ, 0 < t →
        volume.real {x ∈ cube c r | |f x - average (cube c r) f| > t} /
          volume.real (cube c r) ≤ C₁ * Real.exp (-C₂ * t / (seminorm (cube c r) f).toReal)

def Explicit : Prop := Estimate 2 (Real.log 2 / 2^20)

def Question : Prop := ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ Estimate C₁ C₂

end JohnNirenbergStatement

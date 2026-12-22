module

public import JohnNirenberg.FirstCrossing
public import JohnNirenberg.Testing

@[expose] public section

/-! Completion of the square and the weighted local budget in Section 5. -/
noncomputable section
open MeasureTheory Set
namespace JohnNirenberg.Three
open JohnNirenberg.Dyadic

lemma packing_algebra {T X Y Z : ℝ}
    (henergy : X ≤ K * (2 * Y - budget * T / b))
    (hsquare : 2 * K * Y ≤ X + K ^ 2 * Z)
    (hz : 0 ≤ Z) : T ≤ coeff * Z := by
  apply le_trans _ (mul_le_mul_of_nonneg_right packing_coeff hz)
  have h : K * budget * T / b ≤ K ^ 2 * Z := by
    linear_combination henergy + hsquare
  apply (mul_le_mul_iff_right₀ K_pos).mp
  have he : K * (K * b / budget * Z) = K ^ 2 * Z * b / budget := by ring
  rw [he, le_div_iff₀ budget_pos]
  convert (div_le_iff₀ b_pos).mp h using 1; ring

variable {d : ℕ} {Q : Cube d} {f W : Point d → ℝ}

/-- The inequality just before (24), in unnormalized integrals. -/
structure EnergyWitness (Q : Cube d) (f : Point d → ℝ) (s T : ℝ)
    (W : Point d → ℝ) : Prop where
  integrable : IntegrableOn W Q.carrier volume
  square : IntegrableOn (fun x => W x ^ 2) Q.carrier volume
  energy : (∫ x in Q.carrier, W x ^ 2 ∂volume) ≤
    K * (2 * (∫ x in Q.carrier, test f s W x ∂volume) - budget * T / b)

theorem EnergyWitness.pack (hf : IntegrableOn f Q.carrier volume) {s T : ℝ}
    (h : EnergyWitness Q f s T W) :
    T / volume.real Q.carrier ≤
      coeff * (3 / 4 * upper Q f (height s 19) +
        3 / 16 * upper Q f (height s 20) + 1 / 16 * upper Q f (height s 21)) := by
  have hz : 0 ≤ ∫ x in Q.carrier, testSquare f s x ∂volume :=
    integral_nonneg fun x => (test_sq f s x) ▸ sq_nonneg _
  have hT := packing_algebra h.energy (square_integral hf h.integrable h.square s) hz
  rw [← integral_testSquare hf s, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hT Q.real_pos.le

def BigMass (Q : Cube d) (f : Point d → ℝ) (s : ℝ) (n : ℕ) : ℝ :=
  jump f (s - shift 21) (s - L) n Q

theorem packing_of_energy (hf : IntegrableOn f Q.carrier volume)
    (he : ∀ s, shift 21 ≤ s → ∀ n, ∃ W, EnergyWitness Q f s (BigMass Q f s n) W) :
    PackingFor Q f := by
  intro s hs n
  obtain ⟨W, hw⟩ := he s hs n
  exact hw.pack hf

/-- Single-cutoff bounds (11) and (23) after multiplying by the parent volume.
`X` is the common cost, `A` is the selected volume and `Y` the pairing at that cutoff. -/
def LocalBound (X A Y μ : ℝ) (m : ℕ) : Prop :=
  ∃ G : ℝ, X ≤ 2 * G - (D * μ - error m) * A / b ∧
    G - 3 * k / (2 * L) * A / b ≤ Y

lemma LocalBound.combine {X A Y μ : ℝ} {m : ℕ} (h : LocalBound X A Y μ m) :
    X ≤ 2 * Y - (D * μ - error m - 3 * k / L) * A / b := by
  obtain ⟨G, h₁, h₂⟩ := h
  linear_combination h₁ + 2 * h₂

theorem local_budget {X A Y₁ Y₂ Y₃ μ₁ μ₂ μ₃ : ℝ} (hA : 0 ≤ A)
    (hμ : massFloor ≤ μ₁/2 + μ₂/4 + μ₃/4)
    (h₁ : LocalBound X A Y₁ μ₁ 19) (h₂ : LocalBound X A Y₂ μ₂ 20)
    (h₃ : LocalBound X A Y₃ μ₃ 21) :
    X ≤ 2 * (Y₁/2 + Y₂/4 + Y₃/4) - budget * A / b := by
  have hc : budget ≤ D * (μ₁/2 + μ₂/4 + μ₃/4) -
      (error 19/2 + error 20/4 + error 21/4) - 3 * k / L := by
    unfold budget
    exact sub_le_sub (sub_le_sub (mul_le_mul_of_nonneg_left hμ D_pos.le)
      weighted_error) le_rfl
  have ht := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc hA) b_pos.le
  linear_combination h₁.combine / 2 + h₂.combine / 4 + h₃.combine / 4 + ht

end JohnNirenberg.Three

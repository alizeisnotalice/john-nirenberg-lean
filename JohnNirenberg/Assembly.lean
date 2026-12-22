module

public import JohnNirenberg.Forest

@[expose] public section

/-! The precise interface connecting the parent and tensor estimates to the conclusion. -/
noncomputable section
open MeasureTheory Set
namespace JohnNirenberg.Three
open JohnNirenberg.Dyadic

variable {d : ℕ} {Q : Cube d} {f : Point d → ℝ} {s : ℝ}
  {w : Cube d → Point d → ℝ} {cost : Cube d → ℝ}

def pairing (Q : Cube d) (f : Point d → ℝ) (s : ℝ) (W : Point d → ℝ) (m : ℕ) : ℝ :=
  ∫ x in Q.carrier, (level f s m).indicator W x ∂volume

lemma integral_test (hf : IntegrableOn f Q.carrier volume) {W : Point d → ℝ}
    (hw : IntegrableOn W Q.carrier volume) (s : ℝ) :
    (∫ x in Q.carrier, test f s W x ∂volume) =
      pairing Q f s W 19 / 2 + pairing Q f s W 20 / 4 + pairing Q f s W 21 / 4 := by
  have h (m : ℕ) (r : ℝ) := (Integrable.indicator₀ hw (measurable_level hf s m)).div_const r
  unfold test pairing
  erw [integral_add ((h 19 2).add (h 20 4)) (h 21 4), integral_add (h 19 2) (h 20 4),
    integral_div, integral_div, integral_div]

lemma test_sumWeights (f : Point d → ℝ) (s : ℝ) (w : Cube d → Point d → ℝ)
    (n : ℕ) (Q : Cube d) :
    test f s (sumWeights f s w n Q) = sumWeights f s (fun U => test f s (w U)) n Q := by
  funext x
  rw [test_mul]
  have he := tree_linear f s (fun U => w U x) (fun U => w U x)
    (test f s (fun _ => 1) x) 0 n Q
  simp only [zero_mul, add_zero] at he
  unfold sumWeights
  rw [mul_comm, ← he]
  exact congrArg (fun a => tree f s a n Q) (funext fun U =>
    (mul_comm _ _).trans (test_mul f (w U) s x).symm)

/-- All three cutoffs must use exactly the same weight and energy. -/
structure ParentBounds (Q : Cube d) (f : Point d → ℝ) (s : ℝ)
    (w : Cube d → Point d → ℝ) (cost : Cube d → ℝ) : Prop where
  integrable : ∀ U : Cube d, U.carrier ⊆ Q.carrier → mean U f ≤ s - shift 21 →
    IntegrableOn (w U) Q.carrier volume
  estimates : ∀ U : Cube d, U.carrier ⊆ Q.carrier → mean U f ≤ s - shift 21 →
    ∃ μ₁ μ₂ μ₃ : ℝ, massFloor ≤ μ₁ / 2 + μ₂ / 4 + μ₃ / 4 ∧
      LocalBound (cost U) (selected f s U) (pairing Q f s (w U) 19) μ₁ 19 ∧
      LocalBound (cost U) (selected f s U) (pairing Q f s (w U) 20) μ₂ 20 ∧
      LocalBound (cost U) (selected f s U) (pairing Q f s (w U) 21) μ₃ 21

/-- The required instance of (20), for each finite family of selected parents. -/
def HaarOn (Q : Cube d) (f : Point d → ℝ) (s : ℝ)
    (w : Cube d → Point d → ℝ) (cost : Cube d → ℝ) : Prop :=
  ∀ n : ℕ, IntegrableOn (fun x => sumWeights f s w n Q x ^ 2) Q.carrier volume ∧
    (∫ x in Q.carrier, sumWeights f s w n Q x ^ 2 ∂volume) ≤ K * tree f s cost n Q

theorem assemble_energy (hf : Normalized Q f) (hs : shift 21 ≤ s)
    (h : ParentBounds Q f s w cost) (haar : HaarOn Q f s w cost) (n : ℕ) :
    EnergyWitness Q f s (BigMass Q f s n) (sumWeights f s w n Q) := by
  have hw := (integrate_tree h.integrable n Q Subset.rfl).1
  refine ⟨hw, (haar n).1, (haar n).2.trans (mul_le_mul_of_nonneg_left ?_ K_pos.le)⟩
  have hloc : ∀ U : Cube d, U.carrier ⊆ Q.carrier → mean U f ≤ s - shift 21 →
      cost U ≤ 2 * (∫ x in Q.carrier, test f s (w U) x ∂volume) +
        (-(budget / b)) * selected f s U := by
    intro U hU hlow
    obtain ⟨μ₁, μ₂, μ₃, hμ, h₁, h₂, h₃⟩ := h.estimates U hU hlow
    rw [integral_test hf.integrable (h.integrable U hU hlow)]
    apply (local_budget (selected_nonneg f s U) hμ h₁ h₂ h₃).trans
    exact le_of_eq (by ring)
  have htest := (integrate_tree (f := f) (s := s) (w := fun U => test f s (w U))
    (fun U hU hu => integrable_test hf.integrable (h.integrable U hU hu) s) n Q Subset.rfl).2
  rw [test_sumWeights, htest, bigMass_eq_tree f s n Q (by rw [hf.centered]; linarith)]
  apply (tree_le (s := s) (f := f) (a := cost)
    (a' := fun U => 2 * (∫ x in Q.carrier, test f s (w U) x ∂volume) +
        (-(budget / b)) * selected f s U) hloc n).trans
  rw [tree_linear f s (fun U => ∫ x in Q.carrier, test f s (w U) x ∂volume)
    (selected f s) 2 (-(budget / b))]
  exact le_of_eq (by ring)

def ParentConstruction : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ (Q : Cube d) (f : Point d → ℝ), Normalized Q f →
    ∀ s : ℝ, shift 21 ≤ s → ∃ w cost, ParentBounds Q f s w cost ∧ HaarOn Q f s w cost

/-- Conditional assembly. The missing construction is an explicit argument. -/
theorem dimensionFree_of_parents (h : ParentConstruction) : DimensionFree := by
  apply dimensionFree_of_packing
  intro d hd Q f hf
  apply packing_of_energy hf.integrable
  intro s hs n
  obtain ⟨w, cost, hp, hh⟩ := h d hd Q f hf s hs
  exact ⟨_, assemble_energy hf hs hp hh n⟩

end JohnNirenberg.Three

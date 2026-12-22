module

public import JohnNirenberg.CenterWeight
public import JohnNirenberg.Mass

@[expose] public section

/-! The local construction on Lebesgue cubes. The only remaining input at this
stage of the assembly is the cross-depth inequality (20). -/
noncomputable section
namespace JohnNirenberg.Three
open MeasureTheory Set Masks

variable {d n : ℕ} {Q P : Cube d} {f : Point d → ℝ} {s : ℝ} {i : ℕ} {u : Sign d → ℝ}

lemma bias (hf : Normalized Q f) (hP : P.carrier ⊆ Q.carrier)
    (hp : mean P f ≤ s - shift 21) (hi : i ≤ 21) (hu : Boolean u) (n : ℕ) :
    (paths d n).avg (G u n) * mean P (inside f s i) ≤ ρ * density u * (1/(2*L)) := by
  have h₁ : (paths d n).avg (G u n) ≤ ρ * density u :=
    (mean_gain_le (gap u) n (Masks.hidden d)).trans
      (mul_le_mul_of_nonneg_left (acc_density hu _ _) ρ_pos.le)
  have h₂ : 0 ≤ mean P (inside f s i) :=
    mean_nonneg _ fun x => by rw [inside_value]; split <;> norm_num
  exact mul_le_mul h₁ (inside_small hf hP hp hi) h₂ (mul_nonneg ρ_pos.le hu.density_mem.1)

def weight (f : Point d → ℝ) (s : ℝ) (n : ℕ) (P : Cube d) := W P (pick P f s) n
def cost (f : Point d → ℝ) (s : ℝ) (n : ℕ) (P : Cube d) :=
  energy (pick P f s) n (Masks.hidden d) * volume.real P.carrier

def retained (u : Sign d → ℝ) (n i : ℕ) :=
  pathMean (kept u (δ i)) gain n (Masks.hidden d)

/-- The testing inequality (23) after multiplication by the volume. -/
theorem pairing_lower (hf : Normalized Q f) (hP : P.carrier ⊆ Q.carrier)
    (hp : mean P f ≤ s - shift 21) (hi : 19 ≤ i ∧ i ≤ 21) (n : ℕ) :
    retained (pick P f s) n i * volume.real P.carrier -
      3*k/(2*L)*selected f s P/b ≤ pairing Q f s (weight f s n P) i := by
  rw [weight, W, pair_centered hf.integrable hP, selected_eq]
  have h₁ := gain_test hf hP (show 1 ≤ i by omega) s n
  have h₂ := bias hf hP hp hi.2 (pick_boolean P f s) n
  unfold retained
  unfold ρ at h₁ h₂
  have hv := P.real_pos
  linear_combination volume.real P.carrier * h₁ + volume.real P.carrier * h₂

def μ (u : Sign d → ℝ) (n i : ℕ) :=
  if density u = 0 then massFloor else acc n (kept u (δ i)) (Masks.hidden d) / density u

lemma μ_mul (hu : Boolean u) (n i : ℕ) :
    μ u n i * density u = acc n (kept u (δ i)) (Masks.hidden d) := by
  unfold μ
  split
  next he =>
    have h₁ := (acc_mono n (kept_le u (δ i)) (Masks.hidden d)).trans (acc_density hu _ _)
    rw [project_hidden_all, he] at h₁
    rw [he, mul_zero]
    exact le_antisymm (acc_nonneg _ (kept_nonneg _ _) _) h₁
  next h => exact div_mul_cancel₀ _ h

lemma μ_mass (hu : Boolean u) (hn : Enough d n) (ha : density u ≤ b) :
    massFloor ≤ μ u n 19/2 + μ u n 20/4 + μ u n 21/4 := by
  rcases hu.density_mem.1.eq_or_lt with he|h
  · simp only [μ, ite_eq_left he.symm]
    exact le_of_eq (by ring)
  apply (mul_le_mul_iff_left₀ h).mp
  have hh := mass hn hu ha
  rw [← μ_mul hu, ← μ_mul hu, ← μ_mul hu] at hh
  linear_combination hh

theorem local_bounds (hf : Normalized Q f) (hP : P.carrier ⊆ Q.carrier)
    (hp : mean P f ≤ s - shift 21) (hi : 19 ≤ i ∧ i ≤ 21) (n : ℕ) :
    LocalBound (cost f s n P) (selected f s P) (pairing Q f s (weight f s n P) i)
      (μ (pick P f s) n i) i := by
  refine ⟨retained (pick P f s) n i * volume.real P.carrier, ?_, pairing_lower hf hP hp hi n⟩
  have hu := pick_boolean P f s
  have h := parent_energy hu (i := i) (by omega) n (Masks.hidden d)
  rw [project_hidden_all, ← μ_mul hu] at h
  rw [cost, selected_eq, retained]
  have hv := P.real_pos
  linear_combination volume.real P.carrier * h

theorem parents (hf : Normalized Q f) (s : ℝ) (hn : Enough d n) :
    ParentBounds Q f s (weight f s n) (cost f s n) := by
  constructor
  · intro U _ _
    exact (centered_integrable U (G (pick U f s) n)).integrableOn
  · intro U hU hu
    exact ⟨_,_,_, μ_mass (pick_boolean U f s) hn (density_le hf hU hu),
      local_bounds hf hU hu (i := 19) (by decide) n,
      local_bounds hf hU hu (i := 20) (by decide) n,
      local_bounds hf hU hu (i := 21) (by decide) n⟩

def TensorEstimate : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ (Q : Cube d) (f : Point d → ℝ) (s : ℝ) (n : ℕ),
    HaarOn Q f s (weight f s n) (cost f s n)

theorem dimensionFree_of_tensor (h : TensorEstimate) : DimensionFree := by
  apply dimensionFree_of_parents
  intro d hd Q f hf s _
  obtain ⟨n,hn⟩ := exists_depth d
  exact ⟨_, _, parents hf s hn, h d hd Q f s n⟩

end JohnNirenberg.Three

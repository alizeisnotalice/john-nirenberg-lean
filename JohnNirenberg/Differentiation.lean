module

public import JohnNirenberg.Dyadic

@[expose] public section

/-! Passing from the finite dyadic estimates to the original integrable function.
No measurability assumption on the representative of the function is needed. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology
namespace JohnNirenberg.Dyadic
variable {d : ℕ} {Q : Cube d} {f : Point d → ℝ}

lemma reached_witness (f : Point d → ℝ) (s : ℝ) (n : ℕ) (Q : Cube d) :
    ∀ᵐ x ∂volume, x ∈ Q.carrier → ∃ U : Cube d, U.carrier ⊆ Q.carrier ∧
      x ∈ U.carrier ∧ U.radius = Q.radius / 2 ^ n ∧ (s < mean U f → x ∈ reached f s n Q) := by
  induction n generalizing Q with
  | zero =>
    refine Eventually.of_forall fun x hx => ⟨Q, Subset.rfl, hx, by simp, ?_⟩
    intro h
    simpa [reached, h] using hx
  | succ n ih =>
    have hchild := ae_all_iff.mpr (fun i : Digit d 2 => ih (Q.child i))
    filter_upwards [Q.child_union_ae 2, hchild] with x hu hc
    intro hx
    have hx' : x ∈ ⋃ i : Digit d 2, (Q.child i).core := by rwa [hu]
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx'
    obtain ⟨U, hs, hU, hr, hhit⟩ := hc i ((Q.child i).core_subset hi)
    refine ⟨U, hs.trans (Q.child_subset i), hU, ?_, ?_⟩
    · rw [hr, Cube.child_radius, pow_succ]
      norm_num
      ring
    · intro h
      rw [reached]
      split
      · exact hx
      · exact mem_iUnion.mpr ⟨i, hhit h⟩

theorem differentiate (hf : IntegrableOn f Q.carrier volume) :
    ∀ᵐ x ∂volume, x ∈ Q.carrier → ∀ U : ℕ → Cube d,
      (∀ n, (U n).carrier ⊆ Q.carrier) → (∀ n, x ∈ (U n).carrier) →
      Tendsto (fun n => (U n).radius) atTop (𝓝 0) →
      Tendsto (fun n => mean (U n) f) atTop (𝓝 (f x)) := by
  have hg := (integrable_indicator_iff Q.measurable).mpr hf
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average volume hg.locallyIntegrable 1]
    with x hx
  intro hQ U hsub hmem ht
  have ht' : Tendsto (fun n => (U n).radius) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall fun n => (U n).pos⟩
  have h := hx (fun n => (U n).center) (fun n => (U n).radius) ht'
    (Eventually.of_forall fun n => by rw [one_mul]; exact hmem n)
  rw [indicator_of_mem hQ] at h
  apply h.congr'
  refine Eventually.of_forall fun n => ?_
  exact setAverage_congr_fun (U n).measurable
    (Eventually.of_forall fun _ hy => indicator_of_mem (hsub n hy) f)

theorem upper_ae_reached (hf : IntegrableOn f Q.carrier volume) (s : ℝ) :
    {x ∈ Q.carrier | s < f x} ≤ᵐ[volume] ⋃ n : ℕ, reached f s n Q := by
  have hw := ae_all_iff.mpr (fun n => reached_witness f s n Q)
  filter_upwards [hw, differentiate hf] with x hx hdiff
  intro h
  obtain ⟨hQ, hs⟩ := h
  choose U hU hmem hr hm using fun n => hx n hQ
  have ht := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).const_div_atTop Q.radius
  have he := hdiff hQ U hU hmem (ht.congr' (Eventually.of_forall fun n => (hr n).symm))
  obtain ⟨n, hn⟩ := (he.eventually_const_lt hs).exists
  exact mem_iUnion.mpr ⟨n, hm n hn⟩

def upper (Q : Cube d) (f : Point d → ℝ) (s : ℝ) : ℝ :=
  volume.real {x ∈ Q.carrier | s < f x} / volume.real Q.carrier

theorem upper_le_maximal (hf : IntegrableOn f Q.carrier volume) (s : ℝ) :
    upper Q f s ≤ maximal Q f s := by
  have hsub : (⋃ n, reached f s n Q) ⊆ Q.carrier := iUnion_subset fun n => reached_subset f s n Q
  have hfin := measure_ne_top_of_subset hsub Q.finite
  have hm := measure_mono_ae (upper_ae_reached hf s)
  have hm' := (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top hfin hm) hfin).mpr hm
  have ht : Tendsto (fun n => volume.real (reached f s n Q)) atTop
      (𝓝 (volume.real (⋃ n, reached f s n Q))) :=
    (ENNReal.tendsto_toReal hfin).comp (tendsto_measure_iUnion_atTop (μ := volume)
      (reached_mono f s Q))
  apply (div_le_div_of_nonneg_right hm' Q.real_pos.le).trans
  apply le_of_tendsto (ht.div_const _)
  exact Eventually.of_forall fun n =>
    (div_le_div_of_nonneg_right (reached_le f s n Q) Q.real_pos.le).trans (le_maximal f s n Q)

theorem upper_antitone (Q : Cube d) (f : Point d → ℝ) : Antitone (upper Q f) := by
  intro a b h
  apply div_le_div_of_nonneg_right _ Q.real_pos.le
  exact measureReal_mono (fun _ hx => ⟨hx.1, h.trans_lt hx.2⟩)
    (measure_ne_top_of_subset (fun _ hx => hx.1) Q.finite)

end JohnNirenberg.Dyadic

module

public import JohnNirenberg.Interpolation

@[expose] public section

/-! The scalar comparison (5c) holds at every input density. The exponent
is selected before h, so the result also covers the endpoint h = 1. -/

open Set
namespace JohnNirenberg.Mesh

theorem comparison_all {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ∃ a ∈ Icc (0:ℝ) (9/10), ∀ h ∈ Icc (0:ℝ) 1, comparison a x h ≤ 0 := by
  have hl₀ := hx.1
  have hu₆ : x ≤ density 0 := by simpa [density] using hx.2
  rcases le_total x (density 9) with hu₁ | hl₁
  · refine ⟨(9:ℝ)/10, by constructor <;> norm_num, ?_⟩
    intro h hh
    apply interpolate (Or.inr (by constructor <;> norm_num)) hh (by norm_num) hl₀ hu₁
    · exact endpoint_zero hh
    · exact nonzero_endpoint (i := 9) (d := 9) (by unfold admissible; decide) hh
  rcases le_total x (density 5) with hu₂ | hl₂
  · refine ⟨(8:ℝ)/10, by constructor <;> norm_num, ?_⟩
    intro h hh
    apply interpolate (Or.inr (by constructor <;> norm_num)) hh (by norm_num [density]) hl₁ hu₂
    · exact nonzero_endpoint (i := 8) (d := 9) (by unfold admissible; decide) hh
    · exact nonzero_endpoint (i := 8) (d := 5) (by unfold admissible; decide) hh
  rcases le_total x (density 3) with hu₃ | hl₃
  · refine ⟨(7:ℝ)/10, by constructor <;> norm_num, ?_⟩
    intro h hh
    apply interpolate (Or.inr (by constructor <;> norm_num)) hh (by norm_num [density]) hl₂ hu₃
    · exact nonzero_endpoint (i := 7) (d := 5) (by unfold admissible; decide) hh
    · exact nonzero_endpoint (i := 7) (d := 3) (by unfold admissible; decide) hh
  rcases le_total x (density 2) with hu₄ | hl₄
  · refine ⟨(6:ℝ)/10, by constructor <;> norm_num, ?_⟩
    intro h hh
    apply interpolate (Or.inr (by constructor <;> norm_num)) hh (by norm_num [density]) hl₃ hu₄
    · exact nonzero_endpoint (i := 6) (d := 3) (by unfold admissible; decide) hh
    · exact nonzero_endpoint (i := 6) (d := 2) (by unfold admissible; decide) hh
  rcases le_total x (density 1) with hu₅ | hl₅
  · refine ⟨(5:ℝ)/10, by constructor <;> norm_num, ?_⟩
    intro h hh
    apply interpolate (Or.inr (by constructor <;> norm_num)) hh (by norm_num [density]) hl₄ hu₅
    · exact nonzero_endpoint (i := 5) (d := 2) (by unfold admissible; decide) hh
    · exact nonzero_endpoint (i := 5) (d := 1) (by unfold admissible; decide) hh
  refine ⟨(0:ℝ)/10, by constructor <;> norm_num, ?_⟩
  intro h hh
  apply interpolate (Or.inl (by norm_num)) hh (by norm_num [density]) hl₅ hu₆
  · simpa only [Nat.cast_zero] using nonzero_endpoint (i := 0) (d := 1) (by unfold admissible; decide) hh
  · simpa only [Nat.cast_zero] using nonzero_endpoint (i := 0) (d := 0) (by unfold admissible; decide) hh

end JohnNirenberg.Mesh

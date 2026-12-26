import PaperV2.AllDyadic

noncomputable section
namespace JohnNirenberg.PaperV2
open MeasureTheory Set Three Masks Three.Tensor
open scoped ENNReal
variable {d : ℕ} {Q P U : Cube d} {f : Point d→ ℝ}

/-- Ternary descendants are relative to an arbitrary dyadic parent, not to
some dyadic lattice of the whole space. -/
inductive TriDesc (P : Cube d) : Cube d→ Prop
  | root : TriDesc P P
  | child {U : Cube d} : TriDesc P U → (i : Digit d 3) → TriDesc P (U.child i)

theorem TriDesc.subset (h : TriDesc P U) : U.carrier⊆P.carrier := by
  induction h with
  | root => exact Subset.rfl
  | child h i ih => exact (Cube.child_subset _ i).trans ih

/-- Exactly the countable family in Remark 3.5. -/
def GridTest (Q U : Cube d) : Prop := ∃ P, Desc Q P ∧ TriDesc P U
def GridNorm (Q : Cube d) (f : Point d→ ℝ) : ENNReal :=
  ⨆ (U : Cube d) (_ : GridTest Q U), ENNReal.ofReal (oscillation U f)

structure GridNormalized (Q : Cube d) (f : Point d→ ℝ) : Prop where
  integrable : IntegrableOn f Q.carrier volume
  centered : mean Q f=0
  bound : ∀ P U, Desc Q P→ TriDesc P U→ oscillation U f≤1

theorem GridNormalized.neg (hf : GridNormalized Q f) : GridNormalized Q (-f) := by
  refine ⟨hf.integrable.neg,by rw [mean_neg,hf.centered,neg_zero],?_⟩
  intro P U hP hU
  have he : oscillation U (-f)=oscillation U f := by
    unfold oscillation
    rw [mean_neg]
    simp only [Pi.neg_apply,neg_sub_neg,abs_sub_comm (mean U f)]
  rw [he]
  exact hf.bound P U hP hU

theorem from_normalized (hf : Normalized Q f) : GridNormalized Q f :=
  ⟨hf.integrable,hf.centered,fun _ _ hP hU => hf.bound _ (hU.subset.trans hP.subset)⟩

theorem grid_normalize (hf : IntegrableOn f Q.carrier volume) {B : ℝ} (hB : 0<B)
    (hb : ∀ U, GridTest Q U→ oscillation U f≤B) :
    GridNormalized Q (rescale f (mean Q f) B) := by
  constructor
  · exact (hf.sub (integrableOn_const Q.finite)).div_const _
  · rw [mean_rescale hf,sub_self,zero_div]
  · intro P U hP hU
    rw [oscillation_rescale (hf.mono_set (hU.subset.trans hP.subset)) _ hB,div_le_one hB]
    exact hb U ⟨P,hP,hU⟩

theorem bound_dyadic (hf : GridNormalized Q f) (hP : Desc Q P) : oscillation P f≤1 :=
  hf.bound P P hP TriDesc.root

theorem mean_pospart_grid (hf : GridNormalized Q f) (hP : Desc Q P) (hU : TriDesc P U) :
    mean U (excess f (mean U f))≤1/2 := by
  rw [mean_eq,div_le_iff₀ U.real_pos]
  apply (half_deviation (hf.integrable.mono_set (hU.subset.trans hP.subset)) (hf.bound P U hP hU)).trans
  exact le_of_eq (by ring)

theorem mean_negpart_grid (hf : GridNormalized Q f) (hP : Desc Q P) (hU : TriDesc P U) :
    mean U (excess (-f) (-(mean U f)))≤1/2 := by
  rw [←mean_neg]
  exact mean_pospart_grid hf.neg hP hU

theorem int_deficit_grid (hf : GridNormalized Q f) (hP : Desc Q P) (s : ℝ) :
    IntegrableOn (deficit P f s) P.carrier volume :=
  integrable_bits_mul (integrable_excess (hf.neg.integrable.mono_set hP.subset) _) _

theorem density_le_grid {s : ℝ} (hf : GridNormalized Q f) (hP : Desc Q P)
    (hp : mean P f ≤ s-shift 21) : density (pick P f s)≤b := by
  have hgap : mean P f≤(s-L)-(2:ℝ)^20 := by
    norm_num [shift,L] at hp ⊢
    linarith
  have h₁ := Dyadic.hit_gap (hf.integrable.mono_set hP.subset) (bound_dyadic hf hP) 1 (by norm_num) hgap
  have he : Dyadic.hit f (s-L) 1 P=selected f s P := by
    simp [Dyadic.hit,selected,not_lt.mpr (low_parent hp)]
  rw [he, selected_eq] at h₁
  have h₂ : density (pick P f s) ≤ δ 21 := by
    apply (mul_le_mul_iff_left₀ P.real_pos).mp
    refine h₁.trans_eq ?_
    norm_num [δ,div_eq_mul_inv]
    ring
  exact h₂.trans ((δ_le (by decide)).trans σ_lt_b.le)

end JohnNirenberg.PaperV2

import JohnNirenberg.VarianceSum
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Variance

noncomputable section
namespace JohnNirenberg.PaperV2.Product
open MeasureTheory Set Filter Function Real
open scoped ENNReal
universe u
variable {d : ℕ} {Ω : Fin d→ Type u} [∀ i, MeasurableSpace (Ω i)]
variable (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
abbrev X := ∀ i, Ω i
abbrev P := Measure.pi μ

/-- Independent replacement of coordinate i preserves the product law.
This is proved directly on measurable rectangles. -/
theorem replace_preserving (i : Fin d) :
    MeasurePreserving (fun a : X (Ω:=Ω) × Ω i => update a.1 i a.2)
      ((P μ).prod (μ i)) (P μ) := by
  classical
  refine ⟨measurable_update',?_⟩
  symm
  apply Measure.pi_eq
  intro S hS
  let T := update S i univ
  have hrect : (fun a : X (Ω:=Ω) × Ω i => update a.1 i a.2) ⁻¹' univ.pi S =
      (univ.pi T) ×ˢ S i := by
    ext a
    constructor
    · intro h
      refine ⟨?_,?_⟩
      · intro j _
        by_cases hj : j=i
        · subst j; simp [T]
        · simpa [T,update_of_ne hj] using h j (mem_univ _)
      · simpa using h i (mem_univ _)
    · intro h j _
      by_cases hj : j=i
      · subst j; simpa using h.2
      · simpa [T,update_of_ne hj] using h.1 j (mem_univ _)
  rw [Measure.map_apply measurable_update' (MeasurableSet.univ_pi hS),hrect,Measure.prod_prod,
    Measure.pi_pi]
  have hT : μ i (T i)=1 := by simp [T]
  rw [←Finset.prod_erase (s:=Finset.univ) (a:=i) hT,←Finset.prod_erase_mul Finset.univ (fun j => μ j (S j)) (Finset.mem_univ i)]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [show T j=S j from update_of_ne ((Finset.mem_erase.mp hj).1) _ _]

def smooth (i : Fin d) (F : X (Ω:=Ω)→ ℝ) (x : X (Ω:=Ω)) :=
  ∫ a, F (update x i a) ∂μ i

def Var (F : X (Ω:=Ω)→ ℝ) := (∫ x,F x^2 ∂P μ)-(∫ x,F x ∂P μ)^2
def part (i : Fin d) (F : X (Ω:=Ω)→ ℝ) := ∫ x,(F x-smooth μ i F x)^2 ∂P μ

private theorem replacement_integral (i : Fin d) {F : X (Ω:=Ω)→ ℝ}
    (hf : Integrable F (P μ)) :
    (∫ x,∫ a,F (update x i a) ∂μ i ∂P μ) = ∫ x,F x ∂P μ := by
  have h := replace_preserving μ i
  calc
    _ = ∫ z,F (update z.1 i z.2) ∂(P μ).prod (μ i) :=
      (integral_prod _ (h.integrable_comp_of_integrable hf)).symm
    _ = _ := by
      have hm : AEStronglyMeasurable F (Measure.map (fun z : X (Ω:=Ω) × Ω i => update z.1 i z.2) ((P μ).prod (μ i))) := by
        rw [h.map_eq]; exact hf.aestronglyMeasurable
      have hi := integral_map h.measurable.aemeasurable hm
      rw [h.map_eq] at hi
      exact hi.symm

theorem smooth_integral (i : Fin d) {F : X (Ω:=Ω)→ ℝ} (hf : Integrable F (P μ)) :
    (∫ x,smooth μ i F x ∂P μ) = ∫ x,F x ∂P μ :=
  replacement_integral μ i hf

theorem smooth_same (i : Fin d) (F : X (Ω:=Ω)→ ℝ) (x : X (Ω:=Ω)) (a : Ω i) :
    smooth μ i F (update x i a) = smooth μ i F x := by
  simp [smooth,update_idem]

theorem smooth_meas (i : Fin d) {F : X (Ω:=Ω)→ ℝ} (hf : AEStronglyMeasurable F (P μ)) :
    AEStronglyMeasurable (smooth μ i F) (P μ) :=
  (hf.comp_measurePreserving (replace_preserving μ i)).integral_prod_right'

theorem smooth_congr (i : Fin d) {F G : X (Ω:=Ω)→ ℝ} (h : F=ᵐ[P μ] G) :
    smooth μ i F=ᵐ[P μ] smooth μ i G := by
  have he := (replace_preserving μ i).quasiMeasurePreserving.ae_eq_comp h
  filter_upwards [Measure.ae_ae_of_ae_prod he] with x hx
  exact integral_congr_ae hx

theorem smooth_L2 (i : Fin d) {F : X (Ω:=Ω)→ ℝ} (hf : MemLp F 2 (P μ)) :
    MemLp (smooth μ i F) 2 (P μ) := by
  have hrep := hf.comp_measurePreserving (replace_preserving μ i)
  have hsq := hrep.integrable_sq
  have hI : Integrable (fun x => ∫ a,(F (update x i a))^2 ∂μ i) (P μ) :=
    hsq.integral_prod_left
  apply (memLp_two_iff_integrable_sq (smooth_meas μ i hf.aestronglyMeasurable)).mpr
  refine hI.mono' ((smooth_meas μ i hf.aestronglyMeasurable).pow 2) ?_
  filter_upwards [hsq.prod_right_ae,hrep.aestronglyMeasurable.prodMk_left] with x hx hm
  have hx' : MemLp (fun a=>F (update x i a)) 2 (μ i) := (memLp_two_iff_integrable_sq hm).mpr hx
  have hv := ProbabilityTheory.variance_nonneg (X:=fun a=>F (update x i a)) (μ:=μ i)
  rw [ProbabilityTheory.variance_eq_sub hx'] at hv
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact sub_nonneg.mp hv

theorem smooth_contract (i : Fin d) {F : X (Ω:=Ω)→ ℝ} (hf : MemLp F 2 (P μ)) :
    (∫ x,smooth μ i F x ^2 ∂P μ) ≤ ∫ x,F x^2∂P μ := by
  have hrep := hf.comp_measurePreserving (replace_preserving μ i)
  have hsq := hrep.integrable_sq
  rw [←replacement_integral μ i hf.integrable_sq]
  apply integral_mono_ae (smooth_L2 μ i hf).integrable_sq hsq.integral_prod_left
  filter_upwards [hsq.prod_right_ae,hrep.aestronglyMeasurable.prodMk_left] with x hx hm
  have hv := ProbabilityTheory.variance_nonneg (X:=fun a=>F (update x i a)) (μ:=μ i)
  have hx' : MemLp (fun a=>F (update x i a)) 2 (μ i) := (memLp_two_iff_integrable_sq hm).mpr hx
  rw [ProbabilityTheory.variance_eq_sub hx'] at hv
  exact sub_nonneg.mp hv

theorem smooth_sub (i : Fin d) {F G : X (Ω:=Ω)→ ℝ} (hF : MemLp F 2 (P μ)) (hG : MemLp G 2 (P μ)) :
    smooth μ i (fun x=>F x-G x)=ᵐ[P μ] fun x=>smooth μ i F x-smooth μ i G x := by
  have hi := ((replace_preserving μ i).integrable_comp_of_integrable (hF.integrable (by norm_num))).prod_right_ae
  have hj := ((replace_preserving μ i).integrable_comp_of_integrable (hG.integrable (by norm_num))).prod_right_ae
  filter_upwards [hi,hj] with x hx hy
  exact integral_sub hx hy

theorem smooth_sum {J : Type*} [Fintype J] (i : Fin d)
    (F : J→ X (Ω:=Ω)→ ℝ) (hF : ∀ j, MemLp (F j) 2 (P μ)) :
    smooth μ i (fun x=>∑ j,F j x)=ᵐ[P μ] fun x=>∑ j,smooth μ i (F j) x := by
  have hh (j : J) := ((replace_preserving μ i).integrable_comp_of_integrable ((hF j).integrable (by norm_num))).prod_right_ae
  filter_upwards [ae_all_iff.mpr hh] with x hx
  exact integral_finsetSum Finset.univ (fun j _=>hx j)

theorem smooth_comm {i j : Fin d} (hij : i≠j) {F : X (Ω:=Ω)→ ℝ} (hf : MemLp F 2 (P μ)) :
    smooth μ i (smooth μ j F)=ᵐ[P μ] smooth μ j (smooth μ i F) := by
  have h := (replace_preserving μ j).comp
    (((replace_preserving μ i).prod (MeasurePreserving.id (μ j))).comp
      (measurePreserving_prodAssoc (P μ) (μ i) (μ j)).symm)
  -- Every x-fiber of the two-coordinate replacement is integrable a.e.
  have hh : Integrable (fun z : X (Ω:=Ω) × (Ω i × Ω j) =>
      F (update (update z.1 i z.2.1) j z.2.2)) ((P μ).prod ((μ i).prod (μ j))) :=
    h.integrable_comp_of_integrable (hf.integrable (by norm_num))
  filter_upwards [hh.prod_right_ae] with x hx
  have he : (∫ a, ∫ b,F (update (update x i a) j b) ∂μ j ∂μ i) =
      ∫ b,∫ a,F (update (update x i a) j b) ∂μ i ∂μ j :=
    (integral_prod _ hx).symm.trans (integral_prod_symm _ hx)
  simpa [smooth,update_comm hij] using he

/-- The product projection is orthogonal to its residual, via genuine product
Fubini and the invariance of the averaged function in coordinate i. -/
theorem smooth_cross (i : Fin d) {F : X (Ω:=Ω)→ ℝ} (hf : MemLp F 2 (P μ)) :
    (∫ x,F x*smooth μ i F x ∂P μ) = ∫ x,(smooth μ i F x)^2∂P μ := by
  have hs := smooth_L2 μ i hf
  have hi : Integrable (fun x=>F x*smooth μ i F x) (P μ) :=
    hf.integrable_mul hs
  rw [←replacement_integral μ i hi]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  change (∫ a,F (update x i a)*smooth μ i F (update x i a) ∂μ i)=(smooth μ i F x)^2
  simp_rw [smooth_same]
  rw [integral_mul_const]
  exact (pow_two _).symm

set_option maxHeartbeats 1500000 in
theorem variance_split (i : Fin d) {F : X (Ω:=Ω)→ ℝ} (hf : MemLp F 2 (P μ)) :
    Var μ F = Var μ (smooth μ i F)+part μ i F := by
  have hs := smooth_L2 μ i hf
  have hI : Integrable (fun x=>F x*smooth μ i F x) (P μ) := hf.integrable_mul hs
  have he : part μ i F =
      (∫ x,F x^2∂P μ)-2*(∫ x,F x*smooth μ i F x∂P μ)+(∫ x,smooth μ i F x^2∂P μ) := by
    unfold part
    have h1 : Integrable (fun x=>F x^2) (P μ) := hf.integrable_sq
    have h2 : Integrable (fun x=>2*(F x*smooth μ i F x)) (P μ) := hI.const_mul 2
    have h3 : Integrable (fun x=>(smooth μ i F x)^2) (P μ) := hs.integrable_sq
    have h12 : Integrable (fun x=>F x^2-2*(F x*smooth μ i F x)) (P μ) := h1.sub h2
    calc
      _ = ∫ x,F x^2-2*(F x*smooth μ i F x)+smooth μ i F x^2∂P μ := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun _=>by ring)
      _ = (∫ x,F x^2-2*(F x*smooth μ i F x)∂P μ)+(∫ x,smooth μ i F x^2∂P μ) :=
        integral_add h12 h3
      _ = _ := by rw [integral_sub h1 h2,integral_const_mul]
  rw [he,smooth_cross μ i hf,Var,Var,smooth_integral μ i (hf.integrable (by norm_num))]
  ring

theorem part_contract {i j : Fin d} (hij : i≠j) {F : X (Ω:=Ω)→ ℝ} (hf : MemLp F 2 (P μ)) :
    part μ j (smooth μ i F)≤part μ j F := by
  have h := smooth_contract μ i (hf.sub (smooth_L2 μ j hf))
  unfold part
  refine le_trans (le_of_eq ?_) h
  apply integral_congr_ae
  filter_upwards [smooth_sub μ i hf (smooth_L2 μ j hf),smooth_comm μ hij hf] with x hx hy
  change (smooth μ i F x-smooth μ j (smooth μ i F) x)^2 =
    (smooth μ i (fun x=>F x-smooth μ j F x) x)^2
  rw [hx,hy]

/-- Literal expected one-coordinate variance. The duplicated coordinate in the
outer product average integrates a constant in that coordinate. -/
theorem part_eq_conditional (i : Fin d) {F : X (Ω:=Ω)→ ℝ} (hf : MemLp F 2 (P μ)) :
    part μ i F =
      ∫ x, ∫ a,(F (update x i a)-smooth μ i F x)^2 ∂μ i ∂P μ := by
  unfold part
  have hi : Integrable (fun x=>(F x-smooth μ i F x)^2) (P μ) := (hf.sub (smooth_L2 μ i hf)).integrable_sq
  rw [←replacement_integral μ i hi]
  simp_rw [smooth_same]

end JohnNirenberg.PaperV2.Product

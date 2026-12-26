import PaperV2.ProductVarianceBase

noncomputable section
namespace JohnNirenberg.PaperV2.Product
open MeasureTheory Set Filter Function Real
open scoped ENNReal
universe u v
variable {d : ℕ} {Ω : Fin d→ Type u} [∀ i, MeasurableSpace (Ω i)]
variable (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
variable {J : Type v} [Fintype J] {K : ℝ} {w : J→ ℝ} {W : J→ Fin d→ ℝ}

private theorem weighted_square (hw : ∀ j,1≤w j) (hs : ∑ j,1/w j≤K) (v : J→ ℝ) :
    (∑ j,v j)^2≤K*∑ j,w j*(v j)^2 := by
  have hp (j : J) : 0<w j := zero_lt_one.trans_le (hw j)
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun j=>(sqrt (w j))⁻¹) (fun j=>sqrt (w j)*v j)
  have he (j : J) : (sqrt (w j))⁻¹*(sqrt (w j)*v j)=v j :=
    inv_mul_cancel_left₀ (sqrt_pos_of_pos (hp j)).ne' _
  simp only [he,inv_pow,mul_pow,sq_sqrt (hp _).le] at h
  simp only [one_div] at hs
  exact h.trans (mul_le_mul_of_nonneg_right hs (Finset.sum_nonneg
    fun j _=>mul_nonneg (hp _).le (sq_nonneg _)))

private theorem var_congr {F G : X (Ω:=Ω)→ ℝ} (h : F=ᵐ[P μ] G) :
    Var μ F=Var μ G := by
  unfold Var
  have h' : (fun x=>F x^2)=ᵐ[P μ] (fun x=>G x^2) := by
    filter_upwards [h] with x hx
    rw [hx]
  rw [integral_congr_ae h,integral_congr_ae h']

private theorem var_const (a : ℝ) : Var μ (fun _=>a)=0 := by
  simp [Var]

private theorem weighted_part (hw : ∀ j,1≤w j) (hs : ∑ j,1/w j≤K)
    (i : Fin d) (F : J→ X (Ω:=Ω)→ ℝ) (hF : ∀ j,MemLp (F j) 2 (P μ)) :
    part μ i (fun x=>∑ j,F j x)≤K*∑ j,w j*part μ i (F j) := by
  let D (j : J) := fun x=>F j x-smooth μ i (F j) x
  have hD (j : J) : MemLp (D j) 2 (P μ) := (hF j).sub (smooth_L2 μ i (hF j))
  have hS : MemLp (fun x=>∑ j,F j x) 2 (P μ) :=
    memLp_finsetSum Finset.univ (fun j _=>hF j)
  have hI : Integrable (fun x=>((∑ j,F j x)-smooth μ i (fun x=>∑ j,F j x) x)^2) (P μ) :=
    (hS.sub (smooth_L2 μ i hS)).integrable_sq
  have hI' : Integrable (fun x=>K*∑ j,w j*(D j x)^2) (P μ) :=
    (integrable_finsetSum Finset.univ (fun j _=>(hD j).integrable_sq.const_mul (w j))).const_mul K
  have hh := integral_mono_ae hI hI' (by
    filter_upwards [smooth_sum μ i F hF] with x hx
    rw [hx,←Finset.sum_sub_distrib]
    exact weighted_square hw hs (fun j=>D j x))
  unfold part
  rw [integral_const_mul,integral_finsetSum Finset.univ (fun j _=>(hD j).integrable_sq.const_mul (w j))] at hh
  simpa only [D,integral_const_mul] using hh

private def Depends (s : Finset (Fin d)) (F : J→ X (Ω:=Ω)→ ℝ) : Prop :=
  ∀ j x y,(∀ i∈s,x i=y i)→ F j x=F j y

private theorem remove {s : Finset (Fin d)} {i : Fin d} {F : J→ X (Ω:=Ω)→ ℝ}
    (h : Depends (insert i s) F) :
    Depends s (fun j=>smooth μ i (F j)) := by
  intro j x y hx
  unfold smooth
  apply integral_congr_ae
  apply Eventually.of_forall
  intro a
  apply h
  intro k hk
  by_cases he : k=i
  · subst k; simp
  · rw [update_of_ne he,update_of_ne he]
    exact hx k ((Finset.mem_insert.mp hk).resolve_left he)

private theorem part_budget (hw : ∀ j i,1≤W j i) (s : Finset (Fin d)) (i : Fin d)
    (hi : i∉s) (F : X (Ω:=Ω)→ ℝ) (hF : MemLp F 2 (P μ)) (j : J) :
    Var μ (smooth μ i F) +
      (∑ k∈s,(W j k-1)*part μ k (smooth μ i F)) + W j i*part μ i F ≤
      Var μ F+∑ k∈insert i s,(W j k-1)*part μ k F := by
  have h := Finset.sum_le_sum (s:=s) (fun k hk=>
    mul_le_mul_of_nonneg_left (part_contract μ (show i≠k from fun e=>hi (e.symm▸hk)) hF)
      (sub_nonneg.mpr (hw j k)))
  rw [Finset.sum_insert hi,variance_split μ i hF]
  linear_combination h

private theorem partial_estimate (hK : 0≤K) (hw : ∀ j i,1≤W j i)
    (hs : ∀ i,∑ j,1/W j i≤K)
    (s : Finset (Fin d)) (F : J→ X (Ω:=Ω)→ ℝ) (hf : Depends s F)
    (hF : ∀ j,MemLp (F j) 2 (P μ)) :
    Var μ (fun x=>∑ j,F j x)≤K*
      ∑ j,(Var μ (F j)+∑ i∈s,(W j i-1)*part μ i (F j)) := by
  classical
  induction s using Finset.induction_on generalizing F with
  | empty =>
    obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure (P μ)
    have he : F=fun j _=>F j x := funext fun j=>funext fun y=>
      hf j y x (fun _ h=>(Finset.notMem_empty _ h).elim)
    rw [he]
    simp [var_const]
  | @insert i s hi ih =>
    have hS : MemLp (fun x=>∑ j,F j x) 2 (P μ) :=
      memLp_finsetSum Finset.univ (fun j _=>hF j)
    rw [variance_split μ i hS,var_congr μ (smooth_sum μ i F hF)]
    apply (add_le_add (ih _ (remove μ hf) (fun j=>smooth_L2 μ i (hF j)))
      (weighted_part μ (fun j=>hw j i) (hs i) i F hF)).trans
    rw [←mul_add,←Finset.sum_add_distrib]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun j _=>part_budget μ hw s i hi (F j) (hF j) j) hK

/-- Lemma 7.1 of the original paper, for arbitrary independent coordinate
probability spaces (even different spaces in different coordinates), actual L²
functions, and arbitrary finite families. No finite discrete law hypothesis.
The displayed coordinate variance is literally the expected conditional variance. -/
theorem weighted_product_variance (hK : 0≤K) (hw : ∀ j i,1≤W j i)
    (hs : ∀ i,∑ j,1/W j i≤K)
    (F : J→ X (Ω:=Ω)→ ℝ) (hF : ∀ j,MemLp (F j) 2 (P μ)) :
    ProbabilityTheory.variance (fun x=>∑ j,F j x) (P μ)≤K*
      ∑ j,(ProbabilityTheory.variance (F j) (P μ)+∑ i,(W j i-1)*
        (∫ x,∫ a,(F j (update x i a)-smooth μ i (F j) x)^2∂μ i∂P μ)) := by
  have hS : MemLp (fun x=>∑ j,F j x) 2 (P μ) :=
    memLp_finsetSum Finset.univ (fun j _=>hF j)
  rw [ProbabilityTheory.variance_eq_sub hS]
  simp_rw [ProbabilityTheory.variance_eq_sub (hF _),←part_eq_conditional μ _ (hF _)]
  exact partial_estimate μ hK hw hs Finset.univ F
    (fun j x y h=>congrArg (F j) (funext fun i=>h i (Finset.mem_univ i))) hF

/-- In the article d is positive. The reciprocal-budget assumption itself
implies K≥0, so no extra sign hypothesis is needed. -/
theorem weighted_product_variance_literal (hd : 1≤d) (hw : ∀ j i,1≤W j i)
    (hs : ∀ i,∑ j,1/W j i≤K)
    (F : J→ X (Ω:=Ω)→ ℝ) (hF : ∀ j,MemLp (F j) 2 (P μ)) :
    ProbabilityTheory.variance (fun x=>∑ j,F j x) (P μ)≤K*
      ∑ j,(ProbabilityTheory.variance (F j) (P μ)+∑ i,(W j i-1)*
        (∫ x,∫ a,(F j (update x i a)-smooth μ i (F j) x)^2∂μ i∂P μ)) := by
  let i : Fin d := ⟨0,by omega⟩
  have hK : 0≤K :=
    (Finset.sum_nonneg (fun j _=>one_div_nonneg.mpr (zero_le_one.trans (hw j i)))).trans (hs i)
  exact weighted_product_variance μ hK hw hs F hF

end JohnNirenberg.PaperV2.Product

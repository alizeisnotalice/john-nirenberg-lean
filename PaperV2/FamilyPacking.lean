import PaperV2.FamilyTensor
import PaperV2.GridTests

noncomputable section
namespace JohnNirenberg.PaperV2
open MeasureTheory Set Three Masks Three.Tensor JohnNirenberg.Dyadic
variable {d n : ℕ} {Q : Cube d} {f : Point d → ℝ} {s : ℝ}

private theorem local_family_budget (hf : GridNormalized Q f) (hn : Enough d n)
    {P : Cube d} (hP : Desc Q P) (hlow : mean P f ≤ s-shift 21) :
    cost f s n P ≤
      2*(∫ x in Q.carrier,test f s (Three.weight f s n P) x ∂volume)
        - budget*selected f s P/b := by
  have hμ := μ_mass (pick_boolean P f s) hn (density_le_grid hf hP hlow)
  have h₁ := local_bounds_grid (i:=19) hf hP hlow (by decide) n
  have h₂ := local_bounds_grid (i:=20) hf hP hlow (by decide) n
  have h₃ := local_bounds_grid (i:=21) hf hP hlow (by decide) n
  have hW : IntegrableOn (Three.weight f s n P) Q.carrier volume := (centered_integrable P (G (pick P f s) n)).integrableOn
  rw [integral_test hf.integrable hW s]
  exact local_budget (selected_nonneg f s P) hμ h₁ h₂ h₃

private theorem test_family_sum (F : Finset (Cube d)) (w : Cube d→ Point d→ ℝ) :
    test f s (fun x => ∑ P∈F,w P x) = fun x => ∑ P∈F,test f s (w P) x := by
  classical
  funext x
  simp only [test,Finset.sum_div,←Finset.sum_add_distrib]
  -- Each indicator is exactly multiplication by its zero-one indicator.
  rw [show (level f s 19).indicator (fun y => ∑ P∈F,w P y) x =
      ∑ P∈F,(level f s 19).indicator (w P) x by
        by_cases h : x∈level f s 19 <;> simp [h],
      show (level f s 20).indicator (fun y => ∑ P∈F,w P y) x =
      ∑ P∈F,(level f s 20).indicator (w P) x by
        by_cases h : x∈level f s 20 <;> simp [h],
      show (level f s 21).indicator (fun y => ∑ P∈F,w P y) x =
      ∑ P∈F,(level f s 21).indicator (w P) x by
        by_cases h : x∈level f s 21 <;> simp [h]]
  simp only [Finset.sum_div,←Finset.sum_add_distrib]

/-- Manuscript Proposition 2.1: arbitrary finite family, including any
low-mean descendants of an earlier high-mean cube. The selection formula
counts overlapping parents separately, just as the original statement. -/
theorem arbitrary_packing_grid (hf : GridNormalized Q f) (s : ℝ) (hs : shift 21≤s)
    (F : Finset (Cube d)) (hF : ∀ P∈F, Desc Q P)
    (hlow : ∀ P∈F, mean P f ≤ s-shift 21) :
    (∑ P∈F, selected f s P) ≤
    coeff*(3/4*volume.real (Q.carrier∩level f s 19) +
      3/16*volume.real (Q.carrier∩level f s 20) +
      1/16*volume.real (Q.carrier∩level f s 21)) := by
  classical
  obtain ⟨n,hn⟩ := exists_depth d
  let w := Three.weight f s n
  let W := fun x => ∑ P∈F,w P x
  let T := ∑ P∈F, selected f s P
  have hi (P : Cube d) : IntegrableOn (w P) Q.carrier volume :=
    (centered_integrable P (G (pick P f s) n)).integrableOn
  have hI : IntegrableOn W Q.carrier volume :=
    integrable_finsetSum F (fun P _ => hi P)
  have hh := arbitrary_tensor Q F hF (fun P => pick P f s) n
  change IntegrableOn (fun x => W x ^2) Q.carrier volume ∧
    (∫ x in Q.carrier,W x ^2 ∂volume)≤ K*(∑ P∈F,cost f s n P) at hh
  have htest : (∫ x in Q.carrier,test f s W x ∂volume) =
      ∑ P∈F, ∫ x in Q.carrier,test f s (w P) x ∂volume := by
    rw [show test f s W = fun x => ∑ P∈F,test f s (w P) x from test_family_sum F w]
    exact integral_finsetSum F (fun P _ => integrable_test hf.integrable (hi P) s)
  have hsum := Finset.sum_le_sum (s:=F) (fun P hP => local_family_budget hf hn (hF P hP) (hlow P hP))
  have hen : (∫ x in Q.carrier,W x^2 ∂volume) ≤ K*(2*(∫ x in Q.carrier,test f s W x ∂volume)-budget*T/b) := by
    apply hh.2.trans
    apply mul_le_mul_of_nonneg_left _ K_pos.le
    rw [htest,Finset.mul_sum,show budget*T/b = ∑ P∈F,budget*selected f s P/b by
      simp only [T,Finset.mul_sum,Finset.sum_div],←Finset.sum_sub_distrib]
    exact hsum
  have hz : 0≤∫ x in Q.carrier,testSquare f s x ∂volume :=
    integral_nonneg fun x => (test_sq f s x) ▸ sq_nonneg _
  have hT := packing_algebra hen (square_integral hf.integrable hI hh.1 s) hz
  have ha := (integrable_unit hf.integrable s 19).const_mul (3/4)
  have hb := (integrable_unit hf.integrable s 20).const_mul (3/16)
  have hc := (integrable_unit hf.integrable s 21).const_mul (1/16)
  unfold testSquare at hT
  erw [integral_add (ha.add hb) hc,integral_add ha hb,
    integral_const_mul,integral_const_mul,integral_const_mul,
    integral_unit hf.integrable s 19,integral_unit hf.integrable s 20,integral_unit hf.integrable s 21] at hT
  exact hT

theorem arbitrary_packing (hf : Normalized Q f) (s : ℝ) (hs : shift 21≤s)
    (F : Finset (Cube d)) (hF : ∀ P∈F, Desc Q P)
    (hlow : ∀ P∈F, mean P f ≤ s-shift 21) :
    (∑ P∈F, selected f s P) ≤
    coeff*(3/4*volume.real (Q.carrier∩level f s 19) +
      3/16*volume.real (Q.carrier∩level f s 20) +
      1/16*volume.real (Q.carrier∩level f s 21)) :=
  arbitrary_packing_grid (from_normalized hf) s hs F hF hlow

end JohnNirenberg.PaperV2

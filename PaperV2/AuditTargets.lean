import PaperV2.LiteralTargets
import PaperV2.FamilyPacking

noncomputable section
namespace JohnNirenberg.PaperV2
open MeasureTheory Set Three Masks Function
open scoped ENNReal

/-- The actual closed dyadic children whose means strictly exceed s-L. -/
def selectedDigits {d : ℕ} (f : Point d → ℝ) (s : ℝ) (P : Cube d) :
    Finset (Digit d 2) :=
  Finset.univ.filter (fun i => s-L < mean (P.child i) f)

/-- This is the literal set E_U, with closed boundaries permitted. -/
def selectedUnion {d : ℕ} (f : Point d → ℝ) (s : ℝ) (P : Cube d) :
    Set (Point d) :=
  ⋃ i ∈ selectedDigits f s P, (P.child i).carrier

/-- Boundaries are null, hence the exact volume of the union is the
finite sum used in the arbitrary-family proof. No disjoint-parent assumption. -/
theorem selected_union_volume {d : ℕ} (f : Point d → ℝ) (s : ℝ) (P : Cube d) :
    volume.real (selectedUnion f s P) = selected f s P := by
  classical
  let S := selectedDigits f s P
  have hAE : (⋃ i ∈ S, (P.child i).core) =ᵐ[volume]
      (⋃ i ∈ S, (P.child i).carrier) := by
    have h : ∀ᵐ x ∂volume, ∀ i : Digit d 2,
        x ∈ (P.child i).core ↔ x ∈ (P.child i).carrier :=
      ae_all_iff.mpr (fun i => (P.child i).core_ae)
    filter_upwards [h] with x hx
    simp only [mem_iUnion]
    exact ⟨fun ⟨i,hi,hix⟩ => ⟨i,hi,(hx i).mp hix⟩,
      fun ⟨i,hi,hix⟩ => ⟨i,hi,(hx i).mpr hix⟩⟩
  have hDisj : Set.PairwiseDisjoint (S : Set (Digit d 2))
      (fun i => (P.child i).core) := by
    intro i hi j hj hij
    exact P.child_disjoint hij
  have hMeas : ∀ i ∈ S, MeasurableSet (P.child i).core :=
    fun i _ => (P.child i).core_measurable
  have hFin : ∀ i ∈ S, volume (P.child i).core ≠ ∞ :=
    fun i _ => measure_ne_top_of_subset (P.child i).core_subset (P.child i).finite
  change volume.real (⋃ i ∈ S, (P.child i).carrier) = selected f s P
  rw [← measureReal_congr hAE, measureReal_biUnion_finset hDisj hMeas hFin]
  simp_rw [measureReal_congr (P.child _).core_ae]
  unfold selected
  simp only [S, selectedDigits, Finset.sum_filter]

open JohnNirenberg.Dyadic in
/-- Literal Proposition 2.1 with actual unions, arbitrary ancestor overlaps. -/
theorem arbitrary_packing_unions {d : ℕ} {Q : Cube d} {f : Point d → ℝ}
    (hf : Normalized Q f) (s : ℝ) (hs : shift 21 ≤ s)
    (F : Finset (Cube d)) (hF : ∀ P ∈ F, Desc Q P)
    (hlow : ∀ P ∈ F, mean P f ≤ s-shift 21) :
    (∑ P∈F, volume.real (selectedUnion f s P)) ≤
      coeff*(3/4*volume.real (Q.carrier∩level f s 19) +
        3/16*volume.real (Q.carrier∩level f s 20) +
        1/16*volume.real (Q.carrier∩level f s 21)) := by
  simp_rw [selected_union_volume]
  exact arbitrary_packing hf s hs F hF hlow

/-- Other-coordinate sample paths; the i-th coordinate is absent. -/
abbrev OtherPath {d : ℕ} (i : Fin d) (n : ℕ) :=
  Fin n → {j : Fin d // j ≠ i} → Option Bool

def erasePath {d n : ℕ} (i : Fin d) (w : Three.Path d n) : OtherPath i n :=
  fun t j => w t j.val

def insertHiddenPath {d n : ℕ} (i : Fin d) (w : OtherPath i n) : Three.Path d n :=
  fun t j => if h : j ≠ i then w t ⟨j,h⟩ else none

/-- Genuine marginal expectation of the product path law. This formula is
exactly averaging the other coordinates: the integrand does not read i. -/
def avgOtherPath {d n : ℕ} (i : Fin d) (F : OtherPath i n → ℝ) : ℝ :=
  (paths d n).avg (fun w => F (erasePath i w))

/-- Pinning a coordinate's sign and discovery time completely removes
its original path, not just its terminal value. -/
theorem hold_erasePath {d n : ℕ} (i : Fin d) (w : Three.Path d n) (e : Bool) (j : ℕ) :
    hold (insertHiddenPath i (erasePath i w)) i e j = hold w i e j := by
  funext t l
  by_cases h : l = i
  · subst l
    simp [hold]
  · simp [hold, Function.update_of_ne h, insertHiddenPath, erasePath, h]

/-- The manuscript uses one-based reveal times, j=1,...,n. -/
def oneBasedSlice {d n : ℕ} (u : Sign d → ℝ) (i : Fin d) (w : OtherPath i n)
    (e : Bool) (j : ℕ) : ℝ :=
  slice u (hidden d) (insertHiddenPath i w) i e (j-1)

theorem oneBasedSlice_succ {d n : ℕ} (u : Sign d → ℝ) (i : Fin d)
    (w : Three.Path d n) (e : Bool) (j : ℕ) :
    oneBasedSlice u i (erasePath i w) e (j+1) = slice u (hidden d) w i e j := by
  simp only [oneBasedSlice, Nat.add_sub_cancel, slice, hold_erasePath]

set_option maxHeartbeats 1000000 in
/-- Exact one-coordinate jump energy, in the manuscript time convention;
the average is over the actual other-coordinate marginal. -/
theorem edge_literal {d : ℕ} (u : Sign d → ℝ) (n : ℕ) (i : Fin d) (e : Bool) :
    edge u n (hidden d) i e =
      ∑ j : Fin n, (1/3:ℝ)^(j.val+1) *
        avgOtherPath (n:=n) i (fun w =>
          (oneBasedSlice u i w e (j.val+1) -
            oneBasedSlice u i w e (j.val+1+1))^2) := by
  have h (j : Fin n) :
      (paths d n).avg (fun w => jumpSq u (hidden d) w i e j.val) =
        avgOtherPath (n:=n) i (fun w =>
          (oneBasedSlice u i w e (j.val+1)-oneBasedSlice u i w e (j.val+1+1))^2) := by
    unfold avgOtherPath
    exact (paths d n).avg_congr (fun w => by
      simp only [jumpSq,oneBasedSlice_succ])
  unfold edge edgeSum
  simp_rw [←Fin.sum_univ_eq_sum_range]
  rw [Law.avg_sum]
  simp_rw [Law.avg_smul,h]

/-- Literal equation (jump): sum over i, one-based j, and equally
weighted signs; `E_{-i}` is the actual marginal defined above. -/
theorem jump_energy_literal {d : ℕ} (u : Sign d → ℝ) (n : ℕ) :
    jumpEnergy u n (hidden d) =
      ∑ i : Fin d, ∑ j : Fin n, (1/3:ℝ)^(j.val+1) *
        ((avgOtherPath (n:=n) i (fun w =>
          (oneBasedSlice u i w true (j.val+1) -
            oneBasedSlice u i w true (j.val+1+1))^2) +
        avgOtherPath (n:=n) i (fun w =>
          (oneBasedSlice u i w false (j.val+1) -
            oneBasedSlice u i w false (j.val+1+1))^2))/2) := by
  unfold jumpEnergy
  apply Finset.sum_congr rfl
  intro i _
  rw [edge_literal,edge_literal,←Finset.sum_add_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The manuscript horizon with its exact original exponents. -/
theorem horizon_literal (d n : ℕ) :
    Enough d n ↔ (d:ℝ)*(1/3:ℝ)^n ≤ (1/2:ℝ)^10*(1/2:ℝ)^d := by
  unfold Enough slack
  rw [mul_comm ((1/3:ℝ)^n), show (1:ℝ)/2^10 = (1/2:ℝ)^10 by norm_num]

/-- The exterior cut condition itself persists, independently of credit. -/
theorem cut_stays_outside (p : ℝ) (h : p ∉ Ioo (0:ℝ) 1) :
    2*p ∉ Ioo (0:ℝ) 1 ∧ 2*p-1 ∉ Ioo (0:ℝ) 1 := by
  constructor <;> intro hp <;> exact h ⟨by linarith [hp.1],by linarith [hp.2]⟩

end JohnNirenberg.PaperV2

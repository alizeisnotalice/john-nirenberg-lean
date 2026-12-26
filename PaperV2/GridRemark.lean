import PaperV2.FamilyPacking
import JohnNirenberg

noncomputable section
namespace JohnNirenberg.PaperV2
open MeasureTheory Set Three Masks Three.Tensor JohnNirenberg.Dyadic
open scoped ENNReal
variable {d : ℕ} {Q U : Cube d} {f : Point d→ ℝ} {s : ℝ}
local instance : DecidableEq (Cube d) := Classical.decEq _

/-- The first-crossing prefix, as an actual finite family of distinct cubes. -/
def prunedCubes (f : Point d→ ℝ) (s : ℝ) : ℕ→ Cube d→ Finset (Cube d)
  | 0,_ => ∅
  | m+1,Q => by
    classical
    exact if s-shift 21<mean Q f then ∅ else
      insert Q (Finset.univ.biUnion fun i : Digit d 2 => prunedCubes f s m (Q.child i))

theorem pruned_subset (f : Point d→ ℝ) (s : ℝ) (m : ℕ) (Q : Cube d) :
    prunedCubes f s m Q⊆allCubes m Q := by
  classical
  induction m generalizing Q with
  | zero => simp [prunedCubes]
  | succ m ih =>
    intro U h
    rw [prunedCubes] at h
    split at h
    · exact False.elim (Finset.notMem_empty _ h)
    · simp only [Finset.mem_insert,Finset.mem_biUnion,Finset.mem_univ,true_and] at h
      simp only [allCubes,Finset.mem_insert,Finset.mem_biUnion,Finset.mem_univ,true_and]
      rcases h with rfl|⟨i,hi⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨i,ih _ hi⟩

theorem pruned_low {m : ℕ} (h : U∈prunedCubes f s m Q) :
    mean U f ≤ s-shift 21 := by
  classical
  induction m generalizing Q with
  | zero => simp [prunedCubes] at h
  | succ m ih =>
    rw [prunedCubes] at h
    split at h
    · exact False.elim (Finset.notMem_empty _ h)
    · rename_i hl
      simp only [Finset.mem_insert,Finset.mem_biUnion,Finset.mem_univ,true_and] at h
      rcases h with rfl|⟨i,hi⟩
      · exact le_of_not_gt hl
      · exact ih hi

theorem tree_sum_pruned (a : Cube d→ ℝ) (m : ℕ) (Q : Cube d) :
    tree f s a m Q = ∑ P∈prunedCubes f s m Q,a P := by
  classical
  induction m generalizing Q with
  | zero => simp [tree,prunedCubes]
  | succ m ih =>
    rw [tree,prunedCubes]
    split
    · simp
    · have hroot : Q∉Finset.univ.biUnion (fun i : Digit d 2 => prunedCubes f s m (Q.child i)) := by
        intro h
        obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp h
        exact root_not_children Q m (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,pruned_subset _ _ _ _ hi⟩)
      rw [Finset.sum_insert hroot]
      rw [Finset.sum_biUnion (fun i _ j _ hij => Finset.disjoint_left.mpr
        (fun P hi hj => Finset.disjoint_left.mp (all_child_disjoint Q m hij)
          (pruned_subset _ _ _ _ hi) (pruned_subset _ _ _ _ hj)))]
      simp only [ih]

theorem grid_packing (hf : GridNormalized Q f) : PackingFor Q f := by
  intro s hs m
  let F := prunedCubes f s m Q
  have hF : ∀ P∈F, Desc Q P := fun P hP => in_desc (pruned_subset _ _ _ _ hP)
  have hh := arbitrary_packing_grid hf s hs F hF (fun P hP => pruned_low hP)
  rw [←tree_sum_pruned] at hh
  have hlow : mean Q f≤s-shift 21 := by rw [hf.centered]; linarith
  rw [←bigMass_eq_tree f s m Q hlow] at hh
  apply (div_le_div_of_nonneg_right hh Q.real_pos.le).trans_eq
  unfold upper level height
  simp only [Set.inter_ofPred_eq_sep]
  ring

/-- First passage splitting only requires dyadic testing. -/
theorem split_crossings_grid (hf : IntegrableOn f Q.carrier volume)
    (hb : ∀ U, Desc Q U→ oscillation U f≤1)
    (s u : ℝ) (hu : u≤s) (n : ℕ) :
    hit f s n Q ≤ jump f u (s-L) n Q + hit f u n Q/(2*L) := by
  induction n generalizing Q with
  | _ =>
    by_cases h : u < mean Q f
    · rw [jump_high f u _ _ Q h,hit_of_gt f u _ Q h]
      split
      · exact (hit_le _ _ _ _).trans (le_add_of_nonneg_right
          (div_nonneg Q.real_pos.le (mul_pos zero_lt_two L_pos).le))
      · rename_i hlow
        rw [zero_add]
        exact hit_gap hf (hb Q Desc.root) _ L_pos (le_of_not_gt hlow)
    · have hs : ¬s < mean Q f := fun hs => h (hu.trans_lt hs)
      first
      | solve | simp [hit,jump,h,hs]
      | rename_i n ih
        simp only [hit,jump,ite_eq_right h,ite_eq_right hs,Finset.sum_div,←Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ =>
          ih (hf.mono_set (Q.child_subset i)) (fun U hU => hb U ((Desc.child Desc.root i).trans hU))

theorem maximal_initial_grid (hf : GridNormalized Q f) (s : ℝ) (hs : 0<s) :
    maximal Q f s≤1/(2*s) := by
  apply ciSup_le
  intro n
  have hh := hit_gap hf.integrable (bound_dyadic hf Desc.root) n hs
    (s:=s) (by rw [hf.centered,sub_self])
  rw [div_le_iff₀ Q.real_pos]
  convert hh using 1
  ring

theorem firstPassage_grid (hf : GridNormalized Q f) : FirstPassage (maximal Q f) where
  initial := maximal_initial_grid hf
  crossing := by
    intro s hs
    apply ciSup_le
    intro n
    have h₁ := split_crossings_grid hf.integrable (fun U hU => bound_dyadic hf hU)
      s (s-shift 21) (by norm_num [shift,L]) n
    have h₂ := div_le_div_of_nonneg_right h₁ Q.real_pos.le
    rw [add_div,div_right_comm (hit f (s-shift 21) n Q)] at h₂
    apply h₂.trans
    unfold step
    have hu (m : ℕ) : upper Q f (s-shift m+L) ≤ maximal Q f (s-shift m) :=
      (upper_antitone Q f (le_add_of_nonneg_right L_pos.le)).trans
        (upper_le_maximal hf.integrable _)
    apply add_le_add
    · apply (grid_packing hf s hs n).trans
      apply mul_le_mul_of_nonneg_left _ coeff_pos.le
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hu 19) (by norm_num))
        (mul_le_mul_of_nonneg_left (hu 20) (by norm_num)))
        (mul_le_mul_of_nonneg_left (hu 21) (by norm_num))
    · exact div_le_div_of_nonneg_right (le_maximal f _ _ _) (mul_pos zero_lt_two L_pos).le

theorem normalized_grid_tail (hf : GridNormalized Q f) (s : ℝ) :
    tail Q f s≤(2:ℝ)^(1-s/R) := by
  by_cases hs : s≤1
  · exact (tail_le_one Q f s).trans (small_threshold hs)
  have hpos := (upper_le_maximal hf.integrable s).trans
    ((firstPassage_grid hf).bound s (le_of_not_ge hs))
  have hneg := (upper_le_maximal hf.neg.integrable s).trans
    ((firstPassage_grid hf.neg).bound s (le_of_not_ge hs))
  have he : {x∈Q.carrier | s < |f x-mean Q f|} =
      {x∈Q.carrier | s<f x} ∪ {x∈Q.carrier | s<(-f) x} := by
    ext x
    simp only [mem_ofPred_eq,hf.centered,sub_zero,lt_abs,mem_union,Pi.neg_apply,and_or_left]
  rw [←two_decay]
  apply le_trans _ (add_le_add hpos hneg)
  unfold tail upper
  rw [he,←add_div]
  exact div_le_div_of_nonneg_right (measureReal_union_le _ _) Q.real_pos.le

/-- Remark 3.5. Only the literal dyadic and dyadic-then-ternary subcubes
are tested. No hidden bound on non-grid cubes, and the same absolute rate. -/
theorem grid_remark (hd : 1≤d) (hf : IntegrableOn f Q.carrier volume)
    (B : ℝ) (hB : 0<B) (hb : ∀ U, GridTest Q U→ oscillation U f≤B)
    (t : ℝ) (ht : 0<t) :
    tail Q f t ≤ 2 * Real.exp (-(Real.log 2 / (2:ℝ)^20)*t/B) := by
  have hg := grid_normalize hf hB hb
  have h := normalized_grid_tail hg (t/B)
  rw [tail_rescale hf hB] at h
  unfold R at h
  rw [show t/B/(2:ℝ)^20=t/(2^20*B) by ring,JohnNirenberg.base_two] at h
  exact h

end JohnNirenberg.PaperV2

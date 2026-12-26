import PaperV2.AllDyadic

noncomputable section
open MeasureTheory Set
namespace JohnNirenberg.PaperV2
open Three Masks Three.Tensor
variable {d n k : ℕ} {U : Cube d} {A : Rows d n k}

/-- The full-tree tensor argument works with an arbitrary independent choice of a
Boolean selection on each parent; zero selections do not contribute. -/
def fullWeight (u : Cube d→ Sign d→ ℝ) (n : ℕ) (Q : Cube d) := W Q (u Q) n
def fullCost (u : Cube d→ Sign d→ ℝ) (n : ℕ) (Q : Cube d) :=
  energy (u Q) n (hidden d)*volume.real Q.carrier
def fullSum (u : Cube d→ Sign d→ ℝ) (n m : ℕ) (Q : Cube d) (x : Point d) :=
  fullTree (fun V => fullWeight u n V x) m Q

private theorem full_vanishes (u : Cube d→ Sign d→ ℝ) (n m : ℕ)
    {x : Point d} (hx : x∉U.carrier) : fullSum u n m U x = 0 := by
  unfold fullSum
  induction m generalizing U with
  | zero => rfl
  | succ m ih =>
    rw [fullTree,fullWeight,W,centered,indicator_of_notMem hx,zero_add]
    exact Finset.sum_eq_zero fun j _ => ih (fun h => hx (U.child_subset j h))

private theorem full_subtree (u : Cube d→ Sign d→ ℝ) (n m : ℕ) (v : Sign d)
    {x : Point d} (hx : x∈(half U v).core) :
    fullSum u n (m+1) U x = fullWeight u n U x+fullSum u n m (half U v) x := by
  unfold fullSum
  rw [fullTree,Finset.sum_eq_single (halves d v)]
  · rfl
  · intro j _ hj
    exact full_vanishes u n m (fun hx' => hj (unique_cell hx hx'))
  · simp

def fullJoined (u : Cube d→ Sign d→ ℝ) (m : ℕ) (U : Cube d) (A : Rows d n k) (x : Point d) :=
  (A.values (label U n x) + fullSum u n m U x)^2
def fullInsert (u : Cube d→ Sign d→ ℝ) (U : Cube d) (A : Rows d n k) :=
  A.insert (root (u U) n)

private theorem full_joined_child (u : Cube d→ Sign d→ ℝ) (m : ℕ)
    (A : Rows d n k) (v : Sign d) :
    EqOn (fullJoined u m (half U v) ((fullInsert u U A).restrict v))
      (fullJoined u (m+1) U A) (half U v).core := by
  intro x hx
  have hx' := U.core_subset (U.core_child _ hx)
  rw [fullJoined,fullJoined,full_subtree u n m v hx,fullInsert,Rows.value_restrict,
    ←label_half v hx n,Rows.value_insert,root_value _ _ _ hx',fullWeight]
  ring

private theorem full_insert_score (u : Cube d→ Sign d→ ℝ) (hA : A.Valid) (U : Cube d) :
    (fair.tensor d).avg (fun v => ((fullInsert u U A).restrict v).score) *
      volume.real U.carrier ≤ A.score * volume.real U.carrier + K * fullCost u n U := by
  have h := Rows.step (fullInsert u U A) (A.insert_fits hA (fun _ => rfl))
  apply (mul_le_mul_of_nonneg_right h U.real_pos.le).trans
  rw [fullInsert,Rows.score_insert _ (root_mean _ _),add_mul,mul_assoc K,fullCost]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (root_cost _ _) U.real_pos.le) K_pos.le)

private theorem full_sum_bound (u : Cube d→ Sign d→ ℝ) (m : ℕ) (hA : A.Valid) :
    ∑ v, (((fullInsert u U A).restrict v).score * volume.real (half U v).carrier +
      K * fullTree (fullCost u n) m (half U v)) ≤
    A.score * volume.real U.carrier + K * fullTree (fullCost u n) (m+1) U := by
  have he : ∑ v, fullTree (fullCost u n) m (half U v) =
      ∑ j : Digit d 2, fullTree (fullCost u n) m (U.child j) :=
    Fintype.sum_equiv (halves d) _ _ fun _ => rfl
  conv_rhs => rw [fullTree,mul_add,←add_assoc]
  rw [Finset.sum_add_distrib,half_bill,←Finset.mul_sum,he]
  exact add_le_add (full_insert_score u hA U) le_rfl

private theorem full_tree_estimate (u : Cube d→ Sign d→ ℝ) (m : ℕ) (U : Cube d)
    (A : Rows d n k) (hA : A.Valid) :
    IntegrableOn (fullJoined u m U A) U.carrier volume ∧
    (∫ x in U.carrier,fullJoined u m U A x ∂volume) ≤
      A.score * volume.real U.carrier + K * fullTree (fullCost u n) m U := by
  induction m generalizing k U with
  | zero =>
    rw [fullTree,mul_zero,add_zero]
    exact leaf hA fun x => by simp [fullJoined,fullSum,fullTree]
  | succ m ih =>
    have hi (v : Sign d) := ih (half U v) ((fullInsert u U A).restrict v)
      (A.valid_child hA (fun _ => rfl) (fun _ => rfl) v)
    have hg := U.full_integrable (halves d) (fun v =>
      core_integrable (hi v).1 (full_joined_child u m A v))
    refine ⟨hg, ?_⟩
    rw [half_integral U hg]
    apply le_trans _ (full_sum_bound u m hA)
    apply Finset.sum_le_sum
    intro v _
    apply le_trans _ (hi v).2
    rw [integral_eq_mean,integral_eq_mean,mean_congr (full_joined_child u m A v)]

theorem full_tensor (u : Cube d→ Sign d→ ℝ) (Q : Cube d) (n m : ℕ) :
    IntegrableOn (fun x => fullSum u n m Q x ^ 2) Q.carrier volume ∧
    (∫ x in Q.carrier,fullSum u n m Q x ^ 2 ∂volume) ≤ K*fullTree (fullCost u n) m Q := by
  have he : fullJoined u m Q (empty d n) = fun x => fullSum u n m Q x ^ 2 := by
    funext x
    simp [fullJoined,Rows.values]
  have hh := full_tree_estimate u m Q (empty d n) (valid_empty d n)
  rw [he,score_empty,zero_mul,zero_add] at hh
  exact hh

private theorem gap_zero (m : Mask d) : gap (fun _ : Sign d => 0) m = 0 := by
  have hp : ∀ m : Mask d, potential (fun _ : Sign d => 0) m=0 := by
    intro m
    simp [potential,Masks.project,Law.avg_const,φ_small b_pos.le]
  rw [gap,hp,show potential (fun _ : Sign d => 0)=fun _ => 0 from funext hp,obs_const,sub_zero]

private theorem total_zero (n : ℕ) (m : Mask d) (w : Three.Path d n) :
    total (gap (fun _ : Sign d => 0)) n m w=0 := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih => rw [total,gap_zero,ih,add_zero]

private theorem weight_zero (P : Cube d) (n : ℕ) : W P (fun _ => 0) n = fun _ => 0 := by
  have h : G (fun _ : Sign d => 0) n = fun _ => 0 := by
    funext w; rw [G,total_zero,gain_zero]
  rw [W,centered,h,Law.avg_const]
  simp

private theorem energy_zero (n : ℕ) (m : Mask d) : energy (fun _ : Sign d => 0) n m=0 := by
  have h : ∀ w : Three.Path d n, gain (total (gap (fun _ : Sign d => 0)) n m w)=0 :=
    fun w => by rw [total_zero,gain_zero]
  have h' (i : Fin d) (e : Bool) : edge (fun _ : Sign d => 0) n m i e=0 := by
    simp [edge,edgeSum,jumpSq,slice,total_zero,gain_zero,Law.avg_const]
  simp [energy,gainSq,pathMean,h,jumpEnergy,h',Law.avg_const]

/-- The manuscript's Proposition 3.3 (tensor estimate) for an
arbitrary finite family of distinct dyadic cubes, with arbitrary Boolean selections
on those cubes and one common finite ternary horizon. No first-crossing restriction. -/
theorem arbitrary_tensor (Q : Cube d) (F : Finset (Cube d)) (hF : ∀ P∈F, Desc Q P)
    (u : Cube d→ Sign d→ ℝ) (n : ℕ) :
    IntegrableOn (fun x => (∑ P∈F, W P (u P) n x)^2) Q.carrier volume ∧
    (∫ x in Q.carrier, (∑ P∈F, W P (u P) n x)^2 ∂volume) ≤
      K*∑ P∈F, energy (u P) n (hidden d)*volume.real P.carrier := by
  classical
  obtain ⟨m,hm⟩ := family_depth F hF
  let v (P : Cube d) := if P∈F then u P else fun _ => 0
  have hw (x : Point d) :
      fullSum v n m Q x = ∑ P∈F, W P (u P) n x := by
    rw [fullSum,fullTree_sum]
    calc
      _ = ∑ P∈F, fullWeight v n P x := (Finset.sum_subset hm (fun P _ hnot => by
        simp [fullWeight,v,hnot,weight_zero])).symm
      _ = _ := Finset.sum_congr rfl (fun P hP => by simp [fullWeight,v,hP])
  have hc : fullTree (fullCost v n) m Q =
      ∑ P∈F, energy (u P) n (hidden d)*volume.real P.carrier := by
    rw [fullTree_sum]
    calc
      _ = ∑ P∈F, fullCost v n P := (Finset.sum_subset hm (fun P _ h => by simp [fullCost,v,h,energy_zero])).symm
      _ = _ := Finset.sum_congr rfl (fun P hP => by simp [fullCost,v,hP])
  simpa only [hw,hc] using full_tensor v Q n m

end JohnNirenberg.PaperV2

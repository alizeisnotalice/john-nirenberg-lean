module

public import JohnNirenberg.Potential

@[expose] public section

/-! A single finite horizon depending only on d works for all Boolean selections
and for the three cutoffs simultaneously. -/
noncomputable section
namespace JohnNirenberg.Three
open Masks

def hole (a : Option Bool) : ℝ := if a = none then 1 else 0
def holes {d : ℕ} (m : Mask d) : ℝ := ∑ i, hole (m i)
variable {d : ℕ} {u : Sign d → ℝ}

lemma hole_nonneg (a) : 0 ≤ hole a := by unfold hole; split <;> norm_num
lemma holes_nonneg (m : Mask d) : 0 ≤ holes m :=
  Finset.sum_nonneg fun _ _ => hole_nonneg _

lemma holes_cons (a : Option Bool) (m : Mask d) :
    holes (d := d+1) (Fin.cons a m) = hole a + holes m := by
  rw [holes, Fin.sum_univ_succ]
  simp [holes]

lemma holes_step (m : Mask d) : observe reveal holes m = 1/3 * holes m := by
  induction d with
  | zero =>
    rw [observe, Law.tensor_zero]
    simp [holes]
  | succ n ih =>
    have he (a : Option Bool) (v : Mask n) :
        observe reveal holes (d := n+1) (Fin.cons a v) = 1/3 * holes (Fin.cons a v) := by
      rw [observe, Law.tensor_cons, holes_cons]
      simp_rw [merge_cons, holes_cons, Law.avg_add, Law.avg_const]
      change (letter reveal).avg (fun b => hole (a.or b)) + observe reveal holes v = _
      rw [ih, letter_avg]
      cases a <;> norm_num [reveal, hole, Option.or]
      ring
    simpa only [Fin.cons_self_tail] using he (m 0) (Fin.tail m)

lemma end_holes (n : ℕ) (m : Mask d) :
    endAvg n holes m = (1/3:ℝ)^n * holes m := by
  induction n generalizing m with
  | zero => simp [endAvg]
  | succ n ih =>
    rw [endAvg, funext ih, obs_smul, holes_step, pow_succ, mul_assoc]

lemma resolved (hu : Boolean u) {m : Mask d} (hm : ∀ i, m i ≠ none) :
    project u m = 0 ∨ project u m = 1 := by
  let v : Sign d := fun _ => false
  have he : (fun w => u (fill m w)) = fun _ => u (fill m v) := by
    funext w
    apply congrArg u
    funext i
    unfold fill
    cases hi : m i with
    | none => exact (hm i hi).elim
    | some b => rfl
  rw [project, he, Law.avg_const]
  exact hu _

lemma potential_holes (hu : Boolean u) (m : Mask d) : potential u m ≤ holes m := by
  by_cases h : ∃ i, m i = none
  · obtain ⟨i,hi⟩ := h
    have h' : hole (m i) ≤ holes m := Finset.single_le_sum
      (f := fun j => hole (m j)) (fun _ _ => hole_nonneg _) (Finset.mem_univ i)
    rw [hi, show hole none = 1 by rfl] at h'
    exact (φ_le (project_mem hu _).1).trans ((project_mem hu _).2.trans h')
  · push Not at h
    have he : potential u m = 0 := by
      unfold potential
      rcases resolved hu h with e|e
      · rw [e, φ_small b_pos.le, mul_zero]
      · rw [e, φ_large b_lt_one.le, sub_self, mul_zero]
    rw [he]
    exact holes_nonneg m

lemma density_min (hu : Boolean u) (hp : 0 < density u) : (1/2:ℝ)^d ≤ density u := by
  by_cases h : ∃ v, u v = 1
  · obtain ⟨v,hv⟩ := h
    have he : (fair.tensor d).mass v * u v ≤ density u :=
      Finset.single_le_sum (f := fun w => (fair.tensor d).mass w * u w)
        (fun w _ => mul_nonneg (Law.nonneg _ _) (hu.nonneg w)) (Finset.mem_univ v)
    simpa [Law.tensor, fair, hv] using he
  · have he : u = fun _ => 0 := funext fun v => (hu v).resolve_right (fun hv => h ⟨v,hv⟩)
    rw [he, density, Law.avg_const] at hp
    exact (lt_irrefl _ hp).elim

def Enough (d n : ℕ) : Prop := (1/3:ℝ)^n * (d:ℝ) ≤ slack * (1/2:ℝ)^d

theorem exists_depth (d : ℕ) : ∃ n, Enough d n := by
  have hs := slack_pos
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one
    (show 0 < slack * (1/2:ℝ)^d / (d+1) by positivity) (by norm_num : (1/3:ℝ) < 1)
  have h := (lt_div_iff₀ (by positivity)).mp hn
  refine ⟨n, ?_⟩
  unfold Enough
  linarith [show 0 ≤ (1/3:ℝ)^n by positivity]

theorem terminal {n : ℕ} (hn : Enough d n) (hu : Boolean u) :
    endAvg n (potential u) (hidden d) ≤ slack * density u := by
  rcases hu.density_mem.1.eq_or_lt with he|hp
  · have h := end_mono n (X := potential u) (Y := project u)
      (fun m => φ_le (project_mem hu m).1) (hidden d)
    rw [end_project, project_hidden_all, ← he] at h
    rwa [← he, mul_zero]
  · have h := end_mono n (potential_holes hu) (hidden d)
    rw [end_holes, show holes (hidden d) = d by simp [holes, Masks.hidden, hole]] at h
    exact h.trans (hn.trans (mul_le_mul_of_nonneg_left (density_min hu hp) slack_pos.le))

/-- Unnormalized form of (4). This also covers the empty union of children. -/
theorem mass {n : ℕ} (hn : Enough d n) (hu : Boolean u) (ha : density u ≤ b) :
    massFloor * density u ≤ acc n (kept u (δ 19)) (hidden d) / 2 +
      acc n (kept u (δ 20)) (hidden d) / 4 + acc n (kept u (δ 21)) (hidden d) / 4 :=
  mass_at_depth hu n (hidden d) ha (terminal hn hu)

end JohnNirenberg.Three

import PaperV2.NumberedScalar
import JohnNirenbergStatement.Solution

noncomputable section
namespace JohnNirenberg.PaperV2
open Three Masks MeasureTheory Set Real

/-- Exact parent-pairing normalization of manuscript Lemma 3.4. -/
theorem pairing_literal {d : ℕ} {Q P : Cube d} {f : Point d→ℝ} {s : ℝ}
    (hf : Normalized Q f) (hP : P.carrier⊆Q.carrier)
    (hp : mean P f≤s-shift 21) (hm : 19≤m ∧ m≤21) (n : ℕ) :
    (∫ x in Q.carrier,(level f s m).indicator (Three.weight f s n P) x ∂volume)/
      volume.real P.carrier ≥
      retained (pick P f s) n m - 3*k/(2*L)*density (pick P f s)/b := by
  have h := pairing_lower hf hP hp hm n
  rw [selected_eq] at h
  apply (le_div_iff₀ P.real_pos).mpr
  convert h using 1 <;> first | rfl | ring

/-- The scalar-energy lemma uses the ordinary exponential with variance
parameter v=ρz. The proof in the library uses its square, exp(−2v). -/
theorem scalar_literal {z : ℝ} (hz : z∈Icc (0:ℝ) (b*(1-b))) :
    η*charge z + D*((1-b)*(1-exp (-2*ρ*z))+(z/b)*exp (-2*ρ*z)) ≤ 1-exp (-2*ρ*z) := by
  have h := scalar_energy hz
  have he : damp z^2=exp (-2*ρ*z) := by
    rw [damp,←exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [he] at h
  have hb := b_pos.ne'
  convert h using 1 <;> field_simp <;> ring

/-- Revealed-sign hypercontractivity with exactly the paper's clipped Lᵖ norms. -/
theorem mask_literal {d : ℕ} {s t : Icc (0:ℝ) 1} {q : ℝ}
    (hs : 1/4≤s.val) (hst : s.val≤t.val) (hq : 1<q) (hq' : q≤3/2)
    (σ : ℝ) (u : Sign d→ℝ) :
    ((letter s).tensor d).lp q (fun a=>clip σ (project u a))≤
      ((letter t).tensor d).lp (1+s.val/t.val*(q-1)) (fun a=>clip σ (project u a)) :=
  Change.norm_bound ⟨hs,hst,hq,hq',rfl⟩ σ u

open Three.Tensor in
theorem cut_outside (c ξ p : ℝ) (h : p∉Ioo (0:ℝ) 1) :
    nextCredit c ξ p false=0 ∧ nextCredit c ξ p true=0 := by
  have h' : p≤0 ∨ 1≤p := by
    by_contra! hn
    exact h hn
  refine ⟨inactive_child c ξ (b:=false) ?_,inactive_child c ξ (b:=true) ?_⟩
  · rw [refine_false]
    intro hp
    rcases h' with h'|h' <;> linarith [hp.1,hp.2]
  · rw [refine_true]
    intro hp
    rcases h' with h'|h' <;> linarith [hp.1,hp.2]

end JohnNirenberg.PaperV2

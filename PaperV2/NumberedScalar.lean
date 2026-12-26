import JohnNirenberg
import JohnNirenberg.Rows.Grid19
import JohnNirenberg.Rows.Grid20
import JohnNirenberg.Rows.Grid21

noncomputable section
namespace JohnNirenberg.PaperV2
open Three Masks Set Real

/-- The strict weighted error bound asserted alongside the parent energy
inequality. The rational comparison already has strict slack. -/
theorem weighted_error_strict :
    error 19/2+error 20/4+error 21/4 < 1/2^8 := by
  have h₁ := error_bound 19 (by decide)
  have h₂ := error_bound 20 (by decide)
  have h₃ := error_bound 21 (by decide)
  norm_num [δ,η] at h₁ h₂ h₃ ⊢
  linarith

/-- Literal two-summand real inequality in Lemma tangent. -/
theorem tangent_literal {x A t : ℝ} (ht : 0<t) (hA : 0<A) (hA' : A≤7/8)
    (hrt : t≤A^2/2^15) (hrs : σ≤A^2/(3*2^11)) (hx : x≤1)
    (hl : (2:ℝ)^(1/5:ℝ)*t≤x) :
    Mesh.Φ x≤star*(C A*A^(3/5:ℝ)*(x-t)+D₀ A*A^(-2/5:ℝ)*clip σ x^(3/2:ℝ)) := by
  have hb : (147:ℝ)/128≤2^(1/5:ℝ) := by apply PowerBounds.lower 1 5 <;> norm_num
  have hx0 : 0≤x := (mul_nonneg (by positivity) ht.le).trans hl
  exact Three.tangent ht hA hA' hrt hrs ⟨hx0,hx⟩
    ((mul_le_mul_of_nonneg_right hb ht.le).trans hl)

/-- The final caps in the three flows are exactly the real exponents printed in
the paper, not merely upper enclosures for those exponents. -/
theorem cap_literal (m : ℕ) (hm : 19≤m ∧ m≤21) :
    Grid.endpoint m = (2:ℝ)^(-2-(3+17*((m:ℝ)-20))/128) := by
  unfold Grid.endpoint Grid.cap Grid.halfPower
  rw [one_div,Real.inv_rpow (by norm_num),←Real.rpow_neg (by norm_num)]
  congr 1
  rcases (show m=19 ∨ m=20 ∨ m=21 by omega) with rfl|rfl|rfl <;>
    norm_num [Grid.index,Grid.length]

theorem flow_literal {d : ℕ} (u : Sign d→ ℝ) (hu : Boolean u) (m N : ℕ)
    (hm : 19≤m ∧ m≤21) :
    acc N (flow u (δ m) σ (3/2)) (hidden d) ≤
      (2:ℝ)^(-2-(3+17*((m:ℝ)-20))/128)*density u := by
  have h := grid_bound hu hm (hidden d) N
  rwa [cap_literal m hm,project_hidden_all] at h

/-- Both inequalities in the triple lemma at their exact constants. -/
theorem triple_literal {x y c v : ℝ} (hx : 0≤x) (hy : 0≤y) (hc : 0≤c)
    (hs : x+y+c=3) (hxy : 2≤x+y) (hv : 0<v) :
    (x-1)^2+(y-1)^2≤2*(x*log x+y*log y+c*log c) ∧
    (exp (-v*x)-exp (-v))^2+(exp (-v*y)-exp (-v))^2≤
      (1/2)*(1-exp (-v))^2*(1+exp (-2*v))*((x-1)^2+(y-1)^2) := by
  refine ⟨Three.Entropy.triple hx hy hc hs hxy,?_⟩
  have h := Three.Entropy.change_bound hv.le hx hy hxy
  unfold Three.Entropy.changeSq Three.Entropy.weight at h
  have he : exp (-2*v)=exp (-v)^2 := by
    rw [←exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [he]
  convert h using 1 <;> ring

open Three.Tensor in
theorem cut_literal (c ξ p : ℝ) (hw : 1≤ξ) (hn : Near c → ξ=1)
    (hp : 0<p ∧ p<1) :
    (ξ-1)*V p≤credit c ξ p ∧
    (ξ-1)*tent p^2+(nextCredit c ξ p false+nextCredit c ξ p true)/2≤credit c ξ p := by
  have h₁ := credit_terminal hw hn p
  have h₂ := credit_step hw hn p
  have hp' : p∈Ioo (0:ℝ) 1 := hp
  rw [active,ite_eq_left hp'] at h₁ h₂
  rw [fair_avg] at h₂
  exact ⟨h₁,h₂⟩

end JohnNirenberg.PaperV2

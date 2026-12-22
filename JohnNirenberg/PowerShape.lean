module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Shape of the divided differences in (5d). We compare second derivatives
at two scales instead of summing generalized binomial series at h = 1. -/
noncomputable section
open Set
namespace JohnNirenberg.Mesh

def F (r h : ℝ) : ℝ := ((1+h)^r + (1-h)^r) / 2
def V (r h : ℝ) : ℝ := if h = 0 then r*(r-1)/2 else (F r h - 1) / h^2
def J (a h : ℝ) : ℝ := (1 - (F a h) ^ (4/9 : ℝ)) / h^2

lemma F_zero (r : ℝ) : F r 0 = 1 := by simp [F]

lemma F_as_V (r h : ℝ) : F r h = 1 + h^2 * V r h := by
  by_cases he : h = 0
  · simp [he, F_zero]
  · simp only [V, ite_eq_right he]
    field_simp
    ring

lemma F_nonneg (r : ℝ) {h : ℝ} (hh : h ∈ Icc (0:ℝ) 1) : 0 ≤ F r h := by
  exact div_nonneg (add_nonneg (Real.rpow_nonneg (by linarith [hh.1]) _)
    (Real.rpow_nonneg (sub_nonneg.mpr hh.2) _)) zero_le_two

lemma F_continuous {r : ℝ} (hr : 0 ≤ r) : Continuous (F r) := by
  unfold F
  exact (((continuous_const.add continuous_id').rpow_const fun _ => Or.inr hr).add
    ((continuous_const.sub continuous_id').rpow_const fun _ => Or.inr hr)).div_const _

def dF (r h : ℝ) : ℝ := r * ((1+h)^(r-1) - (1-h)^(r-1)) / 2

lemma F_deriv (r : ℝ) {h : ℝ} (hh : h ∈ Ico (0:ℝ) 1) :
    HasDerivAt (F r) (dF r h) h := by
  have hp : 1+h ≠ 0 := by linarith [hh.1]
  have hm : 1-h ≠ 0 := by linarith [hh.2]
  have a := ((hasDerivAt_id' h).const_add 1).rpow_const (p := r) (Or.inl hp)
  have b := ((hasDerivAt_id' h).const_sub 1).rpow_const (p := r) (Or.inl hm)
  unfold F dF
  convert (a.add b).div_const 2 using 1; ring

lemma dF_deriv (r : ℝ) {h : ℝ} (hh : h ∈ Ico (0:ℝ) 1) :
    HasDerivAt (dF r) (r*(r-1) * F (r-2) h) h := by
  have hp : 1+h ≠ 0 := by linarith [hh.1]
  have hm : 1-h ≠ 0 := by linarith [hh.2]
  have a := ((hasDerivAt_id' h).const_add 1).rpow_const (p := r-1) (Or.inl hp)
  have b := ((hasDerivAt_id' h).const_sub 1).rpow_const (p := r-1) (Or.inl hm)
  unfold dF F
  convert ((a.sub b).const_mul r).div_const 2 using 1
  rw [show r - 1 - 1 = r - 2 by ring]
  ring

lemma F_negative_power {r : ℝ} (hr : r ≤ 0) :
    MonotoneOn (F r) (Ico 0 1) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := dF r) (convex_Ico 0 1)
  · exact fun x hx => (F_deriv r hx).continuousAt.continuousWithinAt
  · exact fun x hx => (F_deriv r (interior_subset hx)).hasDerivWithinAt
  · intro x hx
    have h : x ∈ Ico (0:ℝ) 1 := interior_subset hx
    have he : (1+x)^(r-1) ≤ (1-x)^(r-1) :=
      Real.rpow_le_rpow_of_nonpos (by linarith [h.2]) (by linarith [h.1]) (by linarith)
    exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos hr (sub_nonpos.mpr he)) zero_le_two

private def E (r u t : ℝ) : ℝ :=
  if u = 0 then r*(r-1)/2 * t^2 else (F r (u*t) - 1) / u^2

private def E' (r u t : ℝ) : ℝ :=
  if u = 0 then r*(r-1) * t else dF r (u*t) / u

private lemma scale_mem {u t : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (ht : t ∈ Ico (0:ℝ) 1) :
    u*t ∈ Ico (0:ℝ) 1 := by
  exact ⟨mul_nonneg hu.1 ht.1, (mul_le_of_le_one_left ht.1 hu.2).trans_lt ht.2⟩

private lemma E_continuous {r : ℝ} (hr : 0 ≤ r) (u : ℝ) : Continuous (E r u) := by
  unfold E
  by_cases hu : u = 0
  · simp only [ite_eq_left hu]
    fun_prop
  · simp only [ite_eq_right hu]
    exact (((F_continuous hr).comp (continuous_const.mul continuous_id')).sub
      continuous_const).div_const _

private lemma E_deriv (r : ℝ) {u t : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (ht : t ∈ Ico (0:ℝ) 1) :
    HasDerivAt (E r u) (E' r u t) t := by
  unfold E E'
  by_cases he : u = 0
  · simp only [ite_eq_left he]
    convert (((hasDerivAt_id' t).pow 2).const_mul (r*(r-1)/2)) using 1; norm_num; ring
  · simp only [ite_eq_right he]
    have h := (F_deriv r (scale_mem hu ht)).comp t ((hasDerivAt_id' t).const_mul u)
    have hd := (h.sub_const 1).div_const (u^2)
    rw [show dF r (u*t) * (u*1) / u^2 = dF r (u*t) / u by field_simp] at hd
    exact hd

private lemma E'_deriv (r : ℝ) {u t : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (ht : t ∈ Ico (0:ℝ) 1) :
    HasDerivAt (E' r u) (r*(r-1)*F (r-2) (u*t)) t := by
  unfold E'
  by_cases he : u = 0
  · subst u
    simp only [↓reduceIte, zero_mul, F_zero, mul_one]
    simpa using (hasDerivAt_id' t).const_mul (r*(r-1))
  · simp only [ite_eq_right he]
    have h := (dF_deriv r (scale_mem hu ht)).comp t ((hasDerivAt_id' t).const_mul u)
    have hd := h.div_const u
    rw [mul_one, mul_div_cancel_right₀ _ he] at hd
    exact hd

private lemma compare_scale {r u v : ℝ} (hr : 0 ≤ r) (hu : u ∈ Icc (0:ℝ) 1)
    (hv : v ∈ Icc (0:ℝ) 1) (h : ∀ t ∈ Ico (0:ℝ) 1,
      r*(r-1)*F (r-2) (u*t) ≤ r*(r-1)*F (r-2) (v*t)) :
    V r u ≤ V r v := by
  have zero : (0:ℝ) ∈ Ico (0:ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  have hd : MonotoneOn (fun t => E' r v t - E' r u t) (Ico 0 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun t => r*(r-1)*F (r-2) (v*t) - r*(r-1)*F (r-2) (u*t)) (convex_Ico 0 1)
    · intro x hx
      exact ((E'_deriv r hv hx).sub (E'_deriv r hu hx)).continuousAt.continuousWithinAt
    · intro x hx
      exact ((E'_deriv r hv (interior_subset hx)).sub
        (E'_deriv r hu (interior_subset hx))).hasDerivWithinAt
    · exact fun x hx => sub_nonneg.mpr (h x (interior_subset hx))
  have hd' : MonotoneOn (fun t => E r v t - E r u t) (Icc 0 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => E' r v t - E' r u t)
      (convex_Icc 0 1) ((E_continuous hr v).sub (E_continuous hr u)).continuousOn
    · intro t ht
      rw [interior_Icc] at ht
      exact ((E_deriv r hv ⟨ht.1.le,ht.2⟩).sub (E_deriv r hu ⟨ht.1.le,ht.2⟩)).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have h0 (a : ℝ) : E' r a 0 = 0 := by simp [E', dF]
      simpa only [h0, sub_self] using hd zero ⟨ht.1.le, ht.2⟩ ht.1.le
  have h0 (a : ℝ) : E r a 0 = 0 := by simp [E, F_zero]
  have h1 (a : ℝ) : E r a 1 = V r a := by simp [E,V]
  have hfin := hd' (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simpa only [h0, h1, sub_self, sub_nonneg] using hfin

theorem V_mono {r : ℝ} (h₁ : 1 ≤ r) (h₂ : r ≤ 2) : MonotoneOn (V r) (Icc 0 1) := by
  intro u hu v hv huv
  apply compare_scale (zero_le_one.trans h₁) hu hv
  intro t ht
  exact mul_le_mul_of_nonneg_left
    (F_negative_power (sub_nonpos.mpr h₂) (scale_mem hu ht) (scale_mem hv ht)
      (mul_le_mul_of_nonneg_right huv ht.1))
    (mul_nonneg (zero_le_one.trans h₁) (sub_nonneg.mpr h₁))

theorem V_anti {r : ℝ} (h₀ : 0 ≤ r) (h₁ : r ≤ 1) : AntitoneOn (V r) (Icc 0 1) := by
  intro u hu v hv huv
  apply compare_scale h₀ hv hu
  intro t ht
  exact mul_le_mul_of_nonpos_left
    (F_negative_power (by linarith : r-2 ≤ 0) (scale_mem hu ht) (scale_mem hv ht)
      (mul_le_mul_of_nonneg_right huv ht.1))
    (mul_nonpos_of_nonneg_of_nonpos h₀ (sub_nonpos.mpr h₁))

lemma J_bounds {a h : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hh : h ∈ Ioc (0:ℝ) 1) :
    4 / 9 * (-V a h) ≤ J a h ∧ J a h ≤ -V a h := by
  have hf := F_nonneg a ⟨hh.1.le, hh.2⟩
  have hv : V a h ≤ 0 := by
    have hle := V_anti ha.1 ha.2 (left_mem_Icc.mpr zero_le_one) ⟨hh.1.le, hh.2⟩ hh.1.le
    have ha' := mul_nonpos_of_nonneg_of_nonpos ha.1 (sub_nonpos.mpr ha.2)
    simp only [V, ↓reduceIte] at hle
    exact hle.trans (div_nonpos_of_nonpos_of_nonneg ha' zero_le_two)
  have hu : F a h ≤ 1 := by
    rw [F_as_V]; exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hv)
  have hlow := Real.self_le_rpow_of_le_one hf hu (by norm_num : (4/9:ℝ) ≤ 1)
  have hhigh := Real.geom_mean_le_arith_mean2_weighted (by norm_num : (0:ℝ) ≤ 4/9)
    (by norm_num : (0:ℝ) ≤ 5/9) hf zero_le_one (by norm_num)
  rw [Real.one_rpow, mul_one] at hhigh
  have hpos := hh.1
  simp only [J, V, ite_eq_right hpos.ne']
  constructor <;> field_simp <;> linarith

end JohnNirenberg.Mesh

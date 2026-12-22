module

public import JohnNirenberg.MeshCells

@[expose] public section

/-! The executable test and its real-variable interpretation. In a row, a = i/10
and x = 2^(-d). All powers of 1 ± h have denominator 90 in the exponent. -/
noncomputable section
open Set
namespace JohnNirenberg.Mesh

def ε : ℝ := (1 / 2^9 : ℝ) ^ (1/2 : ℝ)
def y (x : ℝ) : ℝ := x ^ (13/90 : ℝ)
def z (x : ℝ) : ℝ := ε * x ^ (1/2 : ℝ)
def density (d : ℕ) : ℝ := 1 / 2 ^ d
def bracket (g : ℝ → ℝ → ℝ) (a x h : ℝ) : ℝ :=
  (1-ε) * g (13/10 - 4/9*a) h + z x * g (9/5 - 4/9*a) h - y x * g (13/9 - 4/9*a) h

def residual (a x h : ℝ) : ℝ :=
  1/4 * ((1-ε)*V (13/10) h + z x * V (9/5) h) +
    3/4 * (bracket V a x h - J a h * bracket F a x h)

def epsBox := binary 12439554047901
lemma eps_sound : Box.Holds epsBox ε := by
  have h : powerOK (1/2^9) 1 2 epsBox := by decide +kernel
  simpa [ε] using power_sound h

structure CellData where
  ynum : ℕ
  root : ℕ
  w : Ends
  wh : Ends
  wl : Ends
  whl : Ends
  pl : Ends
  a : Ends

def bracketBox (e z y b₁ b₂ b₃ : Box) : Box :=
  ((e.mul b₁).add (z.mul b₂)).sub (y.mul b₃)

def residualBox (i j : ℕ) (c : CellData) : Box :=
  let e := (Box.exactQ 1).sub epsBox
  let yb := binary c.ynum
  let zb := epsBox.mul (binary c.root)
  let first := (e.mul (vBox 117 j c.w)).add (zb.mul (vBox 162 j c.wh))
  let br (g : ℕ → ℕ → Ends → Box) := bracketBox e zb yb
    (g (117-4*i) j c.wl) (g (162-4*i) j c.whl) (g (130-4*i) j c.pl)
  (first.scale (1/4)).add (((br vBox).sub ((jBox (9*i) j c.a).mul (br fBox))).scale (3/4))

def good (i d j : ℕ) (c : CellData) : Prop :=
  i ≤ 9 ∧ powerOK (1 / 2^d) 13 90 (binary c.ynum) ∧
    powerOK (1 / 2^d) 1 2 (binary c.root) ∧
    endsOK 117 j c.w ∧ endsOK 162 j c.wh ∧
    endsOK (117-4*i) j c.wl ∧ endsOK (162-4*i) j c.whl ∧
    endsOK (130-4*i) j c.pl ∧ endsOK (9*i) j c.a ∧
    (residualBox i j c).hi < -(1/2^14)

instance (i d j : ℕ) (c : CellData) : Decidable (good i d j c) := by
  unfold good; infer_instance

def Row (i d : ℕ) : Prop := ∀ j : Fin 32, ∃ c : CellData, good i d j.val c

private lemma br_sound {i : ℕ} {g : ℝ → ℝ → ℝ} {x h : ℝ} {yb zb b₁ b₂ b₃ : Box}
    (hi : i ≤ 9) (hy : yb.Holds (y x)) (hz : zb.Holds (z x))
    (h₁ : b₁.Holds (g (expon (117-4*i)) h))
    (h₂ : b₂.Holds (g (expon (162-4*i)) h))
    (h₃ : b₃.Holds (g (expon (130-4*i)) h)) :
    (bracketBox ((Box.exactQ 1).sub epsBox) zb yb b₁ b₂ b₃).Holds
      (bracket g (i/10) x h) := by
  have hh := (((((Box.point 1).sub eps_sound).mul h₁).add (hz.mul h₂))).sub (hy.mul h₃)
  have he₁ : expon (117-4*i) = 13/10 - 4/9*((i:ℝ)/10) := by
    unfold expon; rw [Nat.cast_sub (by omega)]; push_cast; ring
  have he₂ : expon (162-4*i) = 9/5 - 4/9*((i:ℝ)/10) := by
    unfold expon; rw [Nat.cast_sub (by omega)]; push_cast; ring
  have he₃ : expon (130-4*i) = 13/9 - 4/9*((i:ℝ)/10) := by
    unfold expon; rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [Rat.cast_one, he₁, he₂, he₃] at hh
  exact hh

theorem residual_sound {i d j : ℕ} {c : CellData} {h : ℝ}
    (hg : InCell j h) (hc : good i d j c) :
    residual (i/10) (density d) h < -(1/2^14) := by
  obtain ⟨hi,hy,hr,hw,hwh,hwl,hwhl,hpl,ha,hcap⟩ := hc
  have hY : (binary c.ynum).Holds (y (density d)) := by
    simpa [y,density] using power_sound hy
  have hZ : (epsBox.mul (binary c.root)).Holds (z (density d)) := by
    unfold z
    apply eps_sound.mul
    simpa [density] using power_sound hr
  have hbV := br_sound hi hY hZ (v_sound hg hwl) (v_sound hg hwhl) (v_sound hg hpl)
  have hbF := br_sound hi hY hZ (f_sound hg hwl) (f_sound hg hwhl) (f_sound hg hpl)
  have hfirst := (((Box.point 1).sub eps_sound).mul (v_sound hg hw)).add
    (hZ.mul (v_sound hg hwh))
  have hJ := j_sound hg ha (by omega)
  have he := (hfirst.scale (1/4)).add ((hbV.sub (hJ.mul hbF)).scale (3/4))
  have he₁ : expon 117 = 13/10 := by norm_num [expon]
  have he₂ : expon 162 = 9/5 := by norm_num [expon]
  have he₃ : expon (9*i) = (i:ℝ)/10 := by unfold expon; push_cast; ring
  rw [he₁, he₂, he₃] at he
  have ht := he.cap (q := -(1/2^14)) hcap
  push_cast at ht
  exact ht

theorem row_sound {i d : ℕ} (hc : Row i d) {h : ℝ} (hh : h ∈ Ioc (0:ℝ) 1) :
    residual (i/10) (density d) h < -(1/2^14) := by
  obtain ⟨j, hj⟩ := coverage hh
  obtain ⟨c, hgood⟩ := hc j
  exact residual_sound hj hgood

end JohnNirenberg.Mesh

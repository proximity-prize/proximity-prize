-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Sky019

set_option autoImplicit false
set_option Elab.async true
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisDualCatalog -/
section
namespace Iris71.Dual
open Certificate
def Axis.allowed (a : Axis) (W : Window) : Bool :=
  match a.family with
  | .full => decide (a.G ≤ W.G ∧ a.H ≤ W.H ∧ a.J ≤ W.H)
  | .weak => decide (a.G ≤ W.g ∧ a.H ≤ W.h ∧ a.J ≤ W.C)
  | .front => decide (a.H ≤ W.H ∧ a.J ≤ W.C)
  | .back => decide (a.H ≤ W.C ∧ a.J ≤ W.H)
  | .base => decide (a.H ≤ W.C ∧ a.J ≤ W.C)
/-- A single entry can consume at most the entire pressure of its bin. -/
def individual (k q g m : ℕ) : ℕ :=
  max g («over» (times m q) (k*500000))
theorem individual_bound {k q g m : ℕ} {x n : ℚ}
    (hn : 0 ≤ n) (hq : val q*n ≤ rat 200 k) (hg : val g*n ≤ x) (hm : val m ≤ x) :
    val (individual k q g m)*n ≤ x := by
  rw [individual,val_max,max_mul_of_nonneg _ _ hn]
  refine max_le hg ?_
  rcases Nat.eq_zero_or_pos k with h|h
  · subst k
    simp only [Nat.zero_mul,«over»,Nat.div_zero,val_zero,zero_mul]
    exact (val_nn _).trans hm
  have hp : 0 < val (k*500000) := val_pos (by omega)
  have he : rat 200 k = val (k*500000) := by
    norm_num [val,rat,unit]
    ring
  rw [he] at hq
  have hh := (over_le (times m q) (k*500000)).trans (times_le m q)
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = (val («over» (times m q) (k*500000))*val (k*500000))*n := by ring
    _ ≤ val m*val q*n := mul_le_mul_of_nonneg_right hh hn
    _ = val m*(val q*n) := by ring
    _ ≤ val m*val (k*500000) := mul_le_mul_of_nonneg_left hq (val_nn _)
    _ ≤ _ := mul_le_mul_of_nonneg_right hm hp.le
def Axis.passes (a : Axis) (k : ℕ) (s : Score) (P : Phase) (W : Window) : Bool :=
  !a.allowed W ||
    let q := P.payoutN W.r (a.rate P W.r)
    s.pass a.family (individual k q a.g a.G)
      (max (individual k q a.h a.H) (times P.s q)) (individual k q a.j a.J) q
structure Catalog where
  size : ℕ
  item : ℕ → Axis
def Catalog.valid (D : Catalog) : Bool :=
  allN D.size fun i => (D.item i).check
def Catalog.axes (D : Catalog) (k : ℕ) (s : Score) (P : Phase) (W : Window) : Bool :=
  allN D.size fun i => (D.item i).passes k s P W
def Catalog.Contains (D : Catalog) (P : Phase) (z : Entry) : Prop :=
  ∃ i < D.size, (D.item i).Matches P z
variable {a : Axis} {P : Phase} {z : Entry} {W : Window}
variable {p : Parameters} {w : Weights} {D : Catalog}
theorem Axis.Matches.allowed (hm : a.Matches P z) (hw : W.Inside z) :
    a.allowed W = true := by
  have hf := hm.family
  have h₁ := hw.G
  have h₂ := hw.H
  have h₃ := hw.J
  have h₄ := hw.g
  have h₅ := hw.h
  have hh := val_le.mp (hm.H.trans hw.front)
  have hj := val_le.mp (hm.J.trans hw.back)
  unfold Entry.sG at h₁
  unfold Entry.sH at h₂
  unfold Entry.sJ at h₃
  unfold Entry.g at h₄
  unfold Entry.h at h₅
  rw [hf] at h₁ h₂ h₃ h₄ h₅
  unfold Axis.allowed
  cases he : a.family <;> rw [he] at h₁ h₂ h₃ h₄ h₅ <;> apply decide_eq_true
  · exact ⟨val_le.mp (hm.G.trans h₁),val_le.mp (hm.H.trans h₂),val_le.mp (hm.J.trans h₃)⟩
  · exact ⟨val_le.mp (hm.G.trans h₄),val_le.mp (hm.H.trans h₅),hj⟩
  · exact ⟨val_le.mp (hm.H.trans h₂),hj⟩
  · exact ⟨hh,val_le.mp (hm.J.trans h₃)⟩
  · exact ⟨hh,hj⟩
theorem Catalog.sound {k : ℕ} (hp : 0 < P.C) (hd : D.valid = true)
    (hi : W.Inside z) (hc : Charged P z) (hm : D.Contains P z)
    (hk : z.Q ≤ rat 200 k) (hs : D.axes k (w.atTime p W.t) P W = true) :
    z.N ≤ w.charge p z := by
  obtain ⟨i,hj,h⟩ := hm
  have ha := allN_eq.mp hs i hj
  change (D.item i).passes k _ _ _ = true at ha
  rw [Axis.passes,h.allowed hi,Bool.not_true,Bool.false_or] at ha
  have hq := h.charge hi hp hc.toBasic (allN_eq.mp hd i hj)
  have hl := hq.trans hk
  refine Score.sound hi.right hc.samples ⟨h.family,individual_bound hc.samples hl h.g h.G,?_,
    individual_bound hc.samples hl h.j h.J,hq⟩ ha
  rw [val_max,max_mul_of_nonneg _ _ hc.samples]
  exact max_le (individual_bound hc.samples hl h.h h.H) (hc.height_paid hq)
theorem Axis.Matches.of_bounds {g h j b N : ℚ}
    (hf : z.family = a.family) (hg : val a.G ≤ g) (hh : val a.H ≤ h) (hj : val a.J ≤ j)
    (hg' : g ≤ z.G) (hh' : h ≤ z.H) (hj' : j ≤ z.J) (hn : z.N ≤ N)
    (hc : val a.g*N ≤ g) (hd : val a.h*N ≤ h) (he : val a.j*N ≤ j)
    (hz : val a.z*N ≤ b)
    (hq : a.z = 0 → P.Plain z)
    (ha : a.z ≠ 0 → ∀ x ≥ 0, x*z.N ≤ b → P.AxisPaid z x) :
    a.Matches P z := by
  refine ⟨hf,hg.trans hg',hh.trans hh',hj.trans hj',?_,?_,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left hn (val_nn _)).trans (hc.trans hg')
  · exact (mul_le_mul_of_nonneg_left hn (val_nn _)).trans (hd.trans hh')
  · exact (mul_le_mul_of_nonneg_left hn (val_nn _)).trans (he.trans hj')
  · split
    · exact hq ‹_›
    · exact ha ‹_› _ (val_nn _) ((mul_le_mul_of_nonneg_left hn (val_nn _)).trans hz)
end Iris71.Dual
end

/- IrisDualLinks -/
section
namespace Iris71.Dual
def lowDegree (x : ℚ) := max 10 (val 610000000*x)
def jetDegree (x : ℚ) := val 364500000*x
def Phase.lowRate (P : Phase) (x : ℚ) :=
  7132*reciprocal (P.L₀*lowDegree x) / lowDegree x
def areaCost (x : ℚ) := max (val 3720000000*x) (val 1330000000*x^2+2)
def Phase.properRate (P : Phase) (x : ℚ) :=
  38991*reciprocal (P.L₂*x) / areaCost x
def graphCost (x h : ℚ) := val 205849*x^2+val 3824*h^2+val 327*x*h
def invDegree (x r v : ℚ) :=
  max (jetDegree x) (max (2/r) (val 182300000*x+(1+v)/(2*r)))
def Phase.Projected (P : Phase) (z : Entry) (D : ℚ → ℚ) : Prop :=
  ∀ cap ≥ z.H, P.Paid z (fun r => P.direct r (val 101000000*D r) cap)
def Phase.LargePaid (P : Phase) (z : Entry) : Prop :=
  ∀ x ≥ z.G, ∀ v ≥ 0, 1+val 119700000*x ≤ v^2 →
    P.Projected z (fun r => invDegree x r v)
def Phase.Sleeping (P : Phase) (z : Entry) : Prop :=
  ∀ x ≥ z.G, ∀ h ≥ z.J-z.G/2, 0 < reciprocal (P.L₂*x) →
    ∀ y ≥ 0, (x^2*h/reciprocal (P.L₂*x))^3 ≤ y^4 →
      z.N ≤ val 552028*x*h + val 147937*y
inductive LowCase : Family → ℕ → ℕ → Prop where
  | medium : LowCase .weak (246*unit) 0
  | front : LowCase .front (246*unit) 0
  | cheap : LowCase .base 362221118 0
inductive Linked (P : Phase) (z : Entry) : Prop where
  | proper (hf : z.family = .full)
      (hb : ∀ x ≥ z.G, Price z (P.properRate x) 0 246)
      (hq : ∀ x ≥ z.G, P.Projected z (fun _ => jetDegree x))
  | graph (hf : z.family = .full)
      (hb : ∀ x ≥ z.G, ∀ h ≥ z.H-z.G/2, Price z (1/graphCost x h) 0 246)
      (hq : P.LargePaid z)
  | dormant (hf : z.family = .full) (hb : P.Sleeping z) (hq : P.LargePaid z)
  | low {top ρ : ℕ} (hf : LowCase z.family top ρ)
      (hb : ∀ x ≥ z.G, Price z (P.lowRate x) (val ρ) (val top))
      (hq : ∀ x ≥ z.G, P.Projected z (fun _ => lowDegree x))
inductive Local (P : Phase) (D : Catalog) (z : Entry) : Prop where
  | free (ht : z.t = val 5703000) (hf : z.family = .base) (hq : P.Plain z)
  | small (hc : Small P z) (hq : P.Plain z)
  | axis (hc : Charged P z) (ha : D.Contains P z)
  | linked (hc : Charged P z) (hg : val 15000000 ≤ z.G) (hl : Linked P z)
end Iris71.Dual
end

/- IrisSheet -/
section
namespace Iris71.Dual
open Census
structure Sheet where
  N : ℚ
  n : ℚ
  H : ℚ
  samples : 0 ≤ N
  degree : 0 ≤ n
  height : 0 ≤ H
def Sheet.mass (C : Sheet) := C.H+B*C.n
def Sheet.q (C : Sheet) (E t : ℚ) := (t-val 250000)*C.mass/norm E
def Sheet.Span (C : Sheet) (P : Phase) (d : ℚ) :=
  reciprocal (P.L*d)*C.N*scale ≤ d*p*C.H
def Sheet.Cartesian (C : Sheet) (P : Phase) (E t : ℚ) :=
  C.Span P (val 101000000*((E+2)/(t-val 250000))) ∧
  ((E+2)/(t-val 250000) ≤ 600 → C.Span P ((E+2)/(t-val 250000)))
def Sheet.PlaneCharge (C : Sheet) (P : Phase) (d cap : ℚ) :=
  ∀ x ≥ 0, x*d ≤ reciprocal (P.L*d) → x*(8*cap) ≤ 1 → x*C.N*scale ≤ p*C.mass
variable {P : Phase} {C : Sheet} {E r d d' cap : ℚ} {z : Entry}
theorem Active.available (ha : Active z r) : 0 < z.t-val 250000 := ha.2.1.trans_le ha.2.2
theorem Sheet.height_mass (C : Sheet) : C.H ≤ C.mass :=
  le_add_of_nonneg_right (mul_nonneg B_pos.le C.degree)
theorem Sheet.mass_nn (C : Sheet) : 0 ≤ C.mass := C.height.trans C.height_mass
theorem Sheet.Span.mono (h : C.Span P d) (hle : d ≤ d') : C.Span P d' := by
  have hh := reciprocal_anti (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg P.L))
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh C.samples)
    scale_pos.le)
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle p_pos.le) C.height)
theorem Sheet.Span.charge (h : C.Span P d) (hd : 0 < d) : C.PlaneCharge P d cap := by
  intro x _ hx _
  unfold Span at h
  apply le_of_mul_le_mul_right _ hd
  linarith only [h,mul_le_mul_of_nonneg_right hx (mul_nonneg C.samples scale_pos.le),
    mul_le_mul_of_nonneg_left C.height_mass (mul_nonneg hd.le p_pos.le)]
theorem Sheet.cut_charge (h : C.N*scale ≤ 8*cap*p*C.mass) :
    C.PlaneCharge P d cap := by
  intro x hx _ hk
  linarith only [mul_le_mul_of_nonneg_left h hx,
    mul_le_mul_of_nonneg_right hk (mul_nonneg p_pos.le C.mass_nn)]
theorem Sheet.rate {y : ℚ} (hf : Frame P E) (ha : Active z r)
    (hy : y*C.N*scale ≤ P.base*r*p*C.mass) : y*C.N ≤ C.q E z.t := by
  apply (le_div_iff₀ (norm_pos hf.positive)).mpr
  apply le_of_mul_le_mul_right _ scale_pos
  have ht := mul_le_mul_of_nonneg_right ha.2.2 (mul_nonneg C.mass_nn scale_pos.le)
  have hb := mul_le_mul_of_nonneg_right hf.base (mul_nonneg ha.2.1.le C.mass_nn)
  linarith only [mul_le_mul_of_nonneg_right hy (norm_pos hf.positive).le,ht,hb]
theorem Sheet.line_charge (hf : Frame P E) (ha : Active z r)
    (hd : 0 < d) (h : C.Span P d) : P.line r d*C.N ≤ C.q E z.t := by
  apply rate hf ha
  unfold Phase.line
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
  apply (div_le_iff₀ hd).mpr
  have hr := mul_nonneg (Nat.cast_nonneg P.base) ha.2.1.le
  linarith only [mul_le_mul_of_nonneg_left h hr,mul_le_mul_of_nonneg_left C.height_mass
    (mul_nonneg hr (mul_nonneg hd.le p_pos.le))]
theorem Frame.cart_pos (hf : Frame P E) : 0 < val P.C := by
  apply lt_of_lt_of_le _ hf.cart
  exact mul_pos (val_pos (by decide)) (by linarith only [hf.positive])
theorem Sheet.Cartesian.bound (h : C.Cartesian P E z.t) (hf : Frame P E)
    (ha : Active z r) : P.cart r*C.N ≤ C.q E z.t := by
  unfold Phase.cart Phase.cartSize
  split
  · rename_i ht
    have h₀ := hf.cart
    rw [show val 101000000 = 101/100 by norm_num [val,unit,Certificate.rat]] at h₀
    have h₁ : 100*P.C ≤ 101*P.narrow := by unfold Phase.narrow;omega
    have h₂ := val_le.mpr h₁
    rw [val_scale,val_scale] at h₂
    norm_num at h₂
    have hv : E+2 ≤ val P.narrow := by linarith only [h₀,h₂]
    have hpos : 0 < val P.narrow := by linarith only [hv,hf.positive]
    have hc : (E+2)/(z.t-val 250000) ≤ 600 := by
      apply (div_le_iff₀ ha.available).mpr
      have hu := val_le.mpr ht.2
      have hl := ht.1.trans ha.2.2
      rw [show val 2000000000 = 20 by norm_num [val,unit,Certificate.rat]] at hu
      rw [show val 4000000 = 4/100 by norm_num [val,unit,Certificate.rat]] at hl
      linarith only [h₀,hu,hl]
    apply line_charge hf ha (div_pos hpos ha.2.1)
    exact Span.mono (h.2 hc) (div_le_div₀ hpos.le hv ha.2.1 ha.2.2)
  · apply line_charge hf ha (div_pos hf.cart_pos ha.2.1)
    apply Span.mono h.1
    rw [← mul_div_assoc]
    exact div_le_div₀ hf.cart_pos.le hf.cart ha.2.1 ha.2.2
theorem Phase.line_nn (P : Phase) (hr : 0 ≤ r) (hd : 0 ≤ d) :
    0 ≤ P.line r d :=
  div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hr) (reciprocal_nn _)) hd
theorem Phase.direct_nn (P : Phase) (hr : 0 ≤ r) (hd : 0 ≤ d) (hc : 0 ≤ cap) :
    0 ≤ P.direct r d cap :=
  le_min (P.line_nn hr hd) (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hr) (by positivity))
theorem Sheet.PlaneCharge.bound (h : C.PlaneCharge P d cap) (hf : Frame P E)
    (ha : Active z r) (hd : 0 < d) (hc : 0 < cap) :
    P.direct r d cap*C.N ≤ C.q E z.t := by
  have hr := ha.2.1
  have ht := P.direct_nn hr.le hd.le hc.le
  have h₀ := (min_le_left (P.line r d) (P.base*r/(8*cap)))
  have h₁ := (min_le_right (P.line r d) (P.base*r/(8*cap)))
  change P.direct r d cap ≤ _ at h₀ h₁
  apply rate hf ha
  rcases Nat.eq_zero_or_pos P.base with hz|hp
  · have hy : P.direct r d cap ≤ 0 := by simpa [hz] using h₁
    rw [le_antisymm hy ht,hz]
    simp
  have he := mul_pos (Nat.cast_pos (α := ℚ) |>.mpr hp) hr
  have hb := h (P.direct r d cap/(P.base*r)) (div_nonneg ht he.le)
    (by
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ he).mpr
      linarith only [(le_div_iff₀ hd).mp h₀])
    (by
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ he).mpr
      linarith only [(le_div_iff₀ (by positivity : (0:ℚ)<8*cap)).mp h₁])
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div] at hb
  linarith only [(div_le_iff₀ he).mp hb]
end Iris71.Dual
end

/- IrisGeoSheet -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71.Multi
open Koala73.Geometry (dim)
open Iris71.Dual Iris71.Census
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {C J : Ideal R} {P : Phase} {b : K} {G : Decoders} {Γ t : Finset K}
variable {h d w : ℕ} {D x N : ℚ}
def surfaceLoss (C : Ideal R) := surfaceN C + 800000*surfaceJ C
def surfaceSheet (C : Ideal R) (hd : dim C ≤ 2) (N : ℚ) : Sheet :=
  ⟨max 0 ((N-surfaceLoss C)/scale),surfaceN C,surfaceH C,le_max_left _ _,
    surfaceN_nn hd,surfaceH_nn hd⟩
theorem sheet_count (C : Ideal R) (hd : dim C ≤ 2) (N : ℚ) :
    N ≤ (surfaceSheet C hd N).N*scale + surfaceLoss C := by
  rw [← sub_le_iff_le_add]
  exact (div_le_iff₀ scale_pos).mp (le_max_right (0:ℚ) ((N-surfaceLoss C)/scale))
theorem surfaceLoss_nn (hd : dim C ≤ 2) : 0 ≤ surfaceLoss C :=
  add_nonneg (surfaceN_nn hd) (mul_nonneg (by norm_num) (surfaceJ_nn hd))
theorem p_eq : (p7000:ℚ) = Census.p := by norm_num [p7000,Census.p]
theorem price_ceiling (hL : P.L ≤ 72868) (hd : D ≤ 3252) :
    D ≤ 800000*reciprocal (P.L*D) := by
  have hl : (P.L:ℚ) ≤ 72868 := by exact_mod_cast hL
  have hx := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg P.L)
  have hr := reciprocal_anti (v:=72868*3252) (by linarith only [hl,hx] : P.L*D ≤ _)
  apply hd.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℚ) ≤ 800000))
  norm_num [reciprocal]
theorem sheet_after {M : ℚ} (hd : dim C ≤ 2) (hx : 0 ≤ x) (hM : 0 ≤ M)
    (h : x*N ≤ M+x*surfaceLoss C) :
    x*(surfaceSheet C hd N).N*scale ≤ M := by
  unfold surfaceSheet
  dsimp only
  rw [mul_max_of_nonneg _ _ hx,mul_zero,max_mul_of_nonneg _ _ scale_pos.le,zero_mul,
    ← mul_div_assoc,div_mul_cancel₀ _ scale_pos.ne']
  exact max_le hM (by linarith only [h])
theorem sheet_span (hd : dim C ≤ 2) (hL : P.L ≤ 72868) (hD : 0 ≤ D) (hu : D ≤ 3252)
    (h : reciprocal (P.L*D)*N ≤ D*(p7000*surfaceH C+surfaceJ C)+reciprocal (P.L*D)*surfaceN C) :
    (surfaceSheet C hd N).Span P D := by
  apply sheet_after hd (reciprocal_nn _) (mul_nonneg (mul_nonneg hD p_pos.le) (surfaceH_nn hd))
  unfold surfaceLoss
  rw [p_eq] at h
  linarith only [h,mul_le_mul_of_nonneg_right (price_ceiling hL hu) (surfaceJ_nn hd)]
variable {E₀ : Type} [Field E₀] [Algebra Ω E₀] [Algebra (Generic 2) E₀]
variable [IsScalarTower Ω (Generic 2) E₀] {f₀ : R →ₐ[Ω] E₀}
theorem Fibre2.samples (hf₀ : Fibre2 C f₀) {δ : ℚ} (hδ : δ = 101/100 ∨ (δ = 1 ∧ D ≤ 600)) (hC : C.IsPrime) (hd : dim C = 2)
    (hi : seedIdeal C = ⊥) (hz : span (Generic 2) (f₀ '' (frame d w : Set R)) = ⊤)
    (h₁ : 1 ≤ d) (hD : (d:ℚ) ≤ D) (hw : 88024*(w:ℚ) ≤ 28896*D)
    (hH : surfaceJ C ≤ 3490000) (hn : surfaceN C < p7000)
    (hg : On G b C Γ) (pk : Packet G b t h) (ht : Tuning P h) (hΓ : Γ ⊆ t) :
    reciprocal (P.L*(δ*D))*Γ.card ≤ (δ*D)*(p7000*surfaceH C+surfaceJ C)+
      reciprocal (P.L*(δ*D))*surfaceN C := by
  apply graph_aggregate hC hd hi hn hg pk ht hΓ (reciprocal_nn _) _ le_rfl
  · intro J hj hdJ hl hm hs hu hn' Γ' hsub hg'
    apply via_line hj hdJ hs
    intro E _ _ _ _ _ f hf
    rw [hf.vanish,pEquation,map_sub,map_pow,sub_eq_zero] at hm
    obtain ⟨d',w',he,hd',hw',hz'⟩ := hf₀.padded hδ hC hd hi hz hD hw hH hf hj hdJ hs hl hm
    exact (hf.full_price hdJ.le hu hg' pk ht (hsub.trans hΓ) hn' (h₁.trans he) hd' hw' hz').trans
      (le_add_of_nonneg_right (mul_nonneg (reciprocal_nn _) (lineN_nn hdJ.le)))
  have he : (1:ℚ) ≤ d := by exact_mod_cast h₁
  have hv : reciprocal (P.L*(δ*D)) ≤ 10/89 := min_le_left _ _
  rcases hδ with rfl|⟨rfl,_⟩ <;> linarith only [hv,he,hD]
end Iris71.Geo
end
end

/- IrisCensus -/
section
noncomputable section
namespace Iris71.Census
open Polynomial Module Rect
open scoped Polynomial.Bivariate
variable (k : Type*) {E : Type*} [Field k] [Field E] [Algebra k E] [FiniteDimensional k E]
structure Receipt (α β : E) (n' H N : ℚ) : Prop where
  generate : Algebra.adjoin k ({α,β} : Set E) = ⊤
  small : finrank k E ≤ 1000 → N ≤ 10281*H
  value : ∀ F : k[X][Y], Prime F → aevalAeval α β F = 0 → horizontal F = 0 →
    0 < F.natDegree → F.natDegree ≤ 1000 → N ≤ 10281*H
  span : let A := breadth 9 (finrank k E) 1000
    support k α β A 1000 = ⊤ → N ≤ 10281/1000*(A*n'+1000*H)
  seed : ∀ F : k[X][Y], Prime F → aevalAeval α β F = 0 → F.natDegree = 0 →
    N ≤ p*horizontal F+n' ∨ n' = p*finrank k E
  relation : ∀ F : k[X][Y], Prime F → aevalAeval α β F = 0 →
    0 < F.natDegree → 0 < horizontal F →
    Narrow 9 v 1000 (finrank k E) (horizontal F) F.natDegree →
    finrank k (evalGrid k α β (horizontal F) F.natDegree).range =
      horizontal F*F.natDegree+horizontal F+F.natDegree →
    ∃ δ : ℚ, δ*finrank k E ≤
      ((horizontal F : ℚ)*F.natDegree+horizontal F+F.natDegree)*
        ((horizontal F : ℚ)*n'+(F.natDegree : ℚ)*H) ∧
      N ≤ 89/10*F.natDegree*(p*horizontal F+δ)+F.natDegree
variable {k} {α β : E} {n' H N u : ℚ}
theorem Receipt.price (h : Receipt k α β n' H N)
    (hc : Caps u (finrank k E) n' H) : Price (finrank k E) n' H N := by
  rcases test.alternative (by decide : (0:ℕ) < 1000) h.generate with h₀|⟨F,hp,hf,h₀⟩
  · apply Price.rectangle
    have hh := h.span h₀
    have hl : (breadth 9 (finrank k E) 1000 : ℚ) ≤ 9*finrank k E/1000 := by
      unfold breadth
      push_cast
      exact Nat.floor_le (by positivity)
    linarith only [hh,mul_le_mul_of_nonneg_right hl hc.reverse]
  rcases h₀ with ⟨hz,ha⟩|⟨hj,hn,hr⟩
  · rcases h.seed F hp hf hz with he|he
    · apply Price.seed
      push_cast at ha
      linarith only [he,mul_le_mul_of_nonneg_left ha p_pos.le]
    · apply Price.value
      apply h.small
      have hh : (finrank k E : ℚ) ≤ 1000 := by
        have ht := hc.small
        unfold p at he ht
        linarith only [ht,he]
      exact_mod_cast hh
  rcases Nat.eq_zero_or_pos (horizontal F) with hz|ha
  · apply Price.value
    apply h.value F hp hf hz hj
    have hh : (F.natDegree : ℚ) ≤ 1000 := by
      have hv := hn.vertical
      push_cast at hv
      linarith only [hv]
    exact_mod_cast hh
  obtain ⟨δ,hd,he⟩ := h.relation F hp hf hj ha hn hr
  exact Price.relation (by exact_mod_cast ha) (by exact_mod_cast hj) hn hd he
theorem Receipt.bound (h : Receipt k α β n' H N)
    (hc : Caps u (finrank k E) n' H) : N ≤ bill u (finrank k E) n' H :=
  (h.price hc).bound hc
end Iris71.Census
end
end

/- IrisAssign -/
section
namespace Iris71.Dual
open Census Finset
structure Curve where
  N : ℚ
  n : ℚ
  samples : 0 ≤ N
  degree : 0 ≤ n
def Curve.q (L : Curve) (E t : ℚ) := (t-9/20000)*gap*L.n/(norm E*E)
def Curve.Main (L : Curve) (t : ℚ) := L.N ≤ μ (t-9/20000)*p*L.n/scale
def main (u n n' H N : ℚ) := max 0 ((N-error u n n' H)/scale)
theorem Curve.after_loss {u n n' H N : ℚ} (h : Caps u n n' H)
    (hp : Census.Price n n' H N) :
    main u n n' H N ≤ μ u*p*n/scale := by
  apply max_le
  · exact div_nonneg (mul_nonneg (mul_nonneg (μ_pos _).le p_pos.le) h.degree.le) scale_pos.le
  · apply div_le_div_of_nonneg_right _ scale_pos.le
    exact sub_le_iff_le_add.mpr (hp.bound h)
variable {E r : ℚ} {P : Phase} {z : Entry} {C : Sheet} {L : Curve}
theorem Phase.eta_nn (P : Phase) (hr : 0 ≤ r) : 0 ≤ P.eta r := by
  unfold eta
  split
  · exact mul_nonneg (Nat.cast_nonneg _) hr
  split
  · exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg hr (val_nn _))
  exact mul_nonneg (Nat.cast_nonneg _) hr
theorem Phase.cart_nn (P : Phase) (hr : 0 ≤ r) : 0 ≤ P.cart r :=
  P.line_nn hr (div_nonneg (val_nn _) hr)
theorem Curve.Main.bound (hm : L.Main z.t) (hf : Frame P E)
    (ha : Active z r) : P.eta r * L.N ≤ L.q E z.t :=
  (mul_le_mul_of_nonneg_left hm (P.eta_nn ha.2.1.le)).trans (hf.eta_bill ha L.degree)
structure Allocation {ι κ : Type*} (P : Phase) (E : ℚ) (z : Entry)
    (I : Finset ι) (J : Finset κ) (s : ι → Sheet) (l : κ → Curve) : Prop where
  cart : ∀ i ∈ I, val 900000 < z.t → (s i).Cartesian P E z.t
  curve : ∀ j ∈ J, val 900000 < z.t → (l j).Main z.t
  samples : val 900000 < z.t → z.N ≤ (∑ i ∈ I, (s i).N) + ∑ j ∈ J, (l j).N
  charge : val 900000 < z.t →
    (∑ i ∈ I, (s i).q E z.t) + (∑ j ∈ J, (l j).q E z.t) ≤ z.Q
variable {ι κ : Type*} {I : Finset ι} {J : Finset κ} {s : ι → Sheet} {l : κ → Curve}
theorem Allocation.paid_at (h : Allocation P E z I J s l) (hf : Frame P E)
    (ha : Active z r) {x : ℚ} (hx : ∀ i ∈ I, x*(s i).N ≤ (s i).q E z.t) :
    P.payout r x*z.N ≤ z.Q := by
  have hp : 0 ≤ P.payout r x :=
    le_min (P.eta_nn ha.2.1.le) (le_max_of_le_left (P.cart_nn ha.2.1.le))
  apply (mul_le_mul_of_nonneg_left (h.samples ha.1) hp).trans
  apply le_trans _ (h.charge ha.1)
  rw [mul_add,mul_sum,mul_sum]
  apply add_le_add <;> apply sum_le_sum
  · intro i hi
    apply (mul_le_mul_of_nonneg_right (min_le_right _ _) (s i).samples).trans
    rw [max_mul_of_nonneg _ _ (s i).samples]
    exact max_le ((h.cart i hi ha.1).bound hf ha) (hx i hi)
  · intro i hi
    apply (mul_le_mul_of_nonneg_right (min_le_left _ _) (l i).samples).trans
    exact (h.curve i hi ha.1).bound hf ha
theorem Allocation.paid (h : Allocation P E z I J s l) (hf : Frame P E)
    {f : ℚ → ℚ} (hx : ∀ i ∈ I, ∀ r, Active z r → f r*(s i).N ≤ (s i).q E z.t) :
    P.Paid z f := fun r ha => h.paid_at hf ha (fun i hi => hx i hi r ha)
theorem Allocation.plain (h : Allocation P E z I J s l) (hf : Frame P E) :
    P.Plain z := by
  apply h.paid hf
  intro i hi r ha
  apply le_trans _ ((h.cart i hi ha.1).bound hf ha)
  exact mul_le_mul_of_nonneg_right (P.cart_nn ha.2.1.le) (s i).samples
theorem Allocation.projected (h : Allocation P E z I J s l) (hf : Frame P E)
    (hh : 0 < z.H) {D : ℚ → ℚ} (hd : ∀ r, Active z r → 0 < D r)
    (hc : ∀ i ∈ I, ∀ r, Active z r → (s i).PlaneCharge P (val 101000000 * D r) z.H) :
    P.Projected z D := by
  intro cap hcap
  apply h.paid hf
  intro i hi r ha
  have hm : (s i).PlaneCharge P (val 101000000 * D r) cap := by
    intro x hx h₁ h₂
    apply hc i hi r ha x hx h₁
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcap (by norm_num : (0:ℚ) ≤ 8)) hx).trans h₂
  exact hm.bound hf ha (mul_pos (val_pos (by decide)) (hd _ ha)) (hh.trans_le hcap)
end Iris71.Dual
end

/- IrisAxisIncome -/
section
namespace Iris71.Dual
open Census
theorem reciprocal_tangent {x : ℚ} (hx : 0 ≤ x) :
    (1-126/100*x/274860000)/(891/100) ≤ reciprocal x := by
  let e := max 0 (1-x/274860000)
  have he : 0 ≤ e := le_max_left _ _
  have hv : 1-126/100*x/274860000 ≤ 126/100*e-26/100 := by
    linarith only [show 1-x/274860000 ≤ e from le_max_right _ _]
  apply le_min
  · linarith only [hx]
  apply le_trans (div_le_div_of_nonneg_right hv (by norm_num : (0:ℚ) ≤ 891/100))
  change _ ≤ e^2/(4001/1000*(1+e))
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  linarith only [sq_nonneg (e-13/25),sq_nonneg e]
def Phase.Tangent (P : Phase) : Prop :=
  ∀ d : ℚ, 0 ≤ d → (52152-val P.loss*d)*val 101000000*p ≤
    (1-126/100*(P.L*(val 101000000*d))/274860000)/(891/100)*scale
theorem tangent_first : first.Tangent := by
  intro d hd
  norm_num [first,val,Certificate.rat,unit,p,scale]
  linarith only [hd]
theorem tangent_second : second.Tangent := by
  intro d hd
  norm_num [second,val,Certificate.rat,unit,p,scale]
  linarith only [hd]
variable {P : Phase} {C : Sheet} {E r f d x u : ℚ} {z : Entry}
theorem Sheet.Span.tangent (h : C.Span P (val 101000000*d)) (hp : P.Tangent)
    (hd : 0 < d) : (52152/d-val P.loss)*C.N ≤ C.H := by
  have h₀ := reciprocal_tangent (mul_nonneg (Nat.cast_nonneg P.L)
    (mul_nonneg (val_nn 101000000) hd.le))
  have h₁ := (hp d hd.le).trans (mul_le_mul_of_nonneg_right h₀ scale_pos.le)
  have h₂ := mul_le_mul_of_nonneg_right h₁ C.samples
  apply le_of_mul_le_mul_right _ (mul_pos (val_pos (show 0 < 101000000 by decide)) p_pos)
  apply le_of_mul_le_mul_right _ hd
  unfold Span at h
  field_simp
  linarith only [h,h₂]
private theorem local_line {d r : ℚ} (hd : 0 < d)
    (hc : d*r ≤ val P.C) (hl : P.L ≤ 68984) (hv : P.C ≤ 1960000000) :
    (52152-max 0 (209/10-280*r)*d)*val 101000000*p ≤
      reciprocal (P.L*(val 101000000*d))*scale := by
  let e := max 0 (1-P.L*(val 101000000*d)/274860000)
  have he : 0 ≤ e := le_max_left _ _
  have hh : 1-(68984:ℚ)*(101/100*d)/274860000 ≤ e := by
    apply le_trans _ (le_max_right _ _)
    have hb : (P.L:ℚ) ≤ 68984 := by exact_mod_cast hl
    norm_num [val,unit,Certificate.rat]
    linarith only [mul_le_mul_of_nonneg_right hb hd.le]
  have ht : (val P.C) ≤ 98/5 := (val_le.mpr hv).trans (by norm_num [val,unit,Certificate.rat])
  have h₁ := mul_le_mul_of_nonneg_right (le_max_right (0:ℚ) (209/10-280*r)) hd.le
  have h₂ : (969*e-289)/1369/(4001/1000) ≤ e^2/(4001/1000*(1+e)) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith only [sq_nonneg (20*e-17)]
  change _ ≤ min (10/89) (e^2/(4001/1000*(1+e))) * scale
  rw [min_mul_of_nonneg _ _ scale_pos.le]
  apply le_min
  · have h₀ := mul_nonneg (le_max_left (0:ℚ) (209/10-280*r)) hd.le
    norm_num [val,unit,Certificate.rat,p,scale]
    linarith only [h₀]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h₂ scale_pos.le)
  norm_num [val,unit,Certificate.rat,p,scale]
  linarith only [hc.trans ht,h₁,hd,hh]
theorem Sheet.Span.adjust {r : ℚ} (h : C.Span P (val 101000000*d))
    (hp : P.Tangent) (hd : 0 < d) (hc : d*r ≤ val P.C) :
    (52152/d-P.allowance r)*C.N ≤ C.H := by
  unfold Phase.allowance
  split
  · rename_i hcfg
    rcases min_choice (val P.loss) (max 0 (209/10-280*r)) with he|he
    · rw [he]
      exact h.tangent hp hd
    rw [he]
    have h₂ := mul_le_mul_of_nonneg_right (local_line hd hc hcfg.1 hcfg.2) C.samples
    apply le_of_mul_le_mul_right _ (mul_pos (val_pos (show 0 < 101000000 by decide)) p_pos)
    apply le_of_mul_le_mul_right _ hd
    unfold Span at h
    generalize max (0:ℚ) (209/10-280*r) = loss at h₂ ⊢
    field_simp
    linarith only [h,h₂]
  exact h.tangent hp hd
structure Sheet.Axis (C : Sheet) (P : Phase) (r f : ℚ) : Prop where
  span : ∃ d : ℚ, 0 < d ∧ d*r ≤ val P.C ∧ f*max 0 (d-23) ≤ C.n ∧
    C.Span P (val 101000000*d)
theorem Sheet.Axis.bound (h : C.Axis P r f) (hf : Frame P E)
    (hp : P.Tangent) (ha : Active z r) (hx : x*C.N ≤ B*f)
    (hu : ∀ d : ℚ, 0 < d → d*r ≤ val P.C →
      u ≤ 52152*r/d + x*r*max 0 (d-23)) :
    val P.axis * max 0 (u-P.allowance r*r)*C.N ≤ C.q E z.t := by
  obtain ⟨d,hd,hc,hn,hs⟩ := h.span
  have h₀ : (u-P.allowance r*r)*C.N ≤ r*C.mass := by
    have he := hu d hd hc
    rw [← div_mul_eq_mul_div] at he
    unfold mass
    have h₁ := mul_le_mul_of_nonneg_right hx (le_max_left 0 (d-23))
    have h₂ := mul_le_mul_of_nonneg_left hn B_pos.le
    linarith only [mul_le_mul_of_nonneg_left (hs.adjust hp hd hc) ha.2.1.le,
      mul_le_mul_of_nonneg_left h₁ ha.2.1.le,mul_le_mul_of_nonneg_left h₂ ha.2.1.le,
      mul_le_mul_of_nonneg_right he C.samples]
  have h₁ : max 0 (u-P.allowance r*r)*C.N ≤ (z.t-val 250000)*C.mass := by
    rw [max_mul_of_nonneg _ _ C.samples,zero_mul]
    exact max_le (mul_nonneg ha.available.le C.mass_nn)
      (h₀.trans (mul_le_mul_of_nonneg_right ha.2.2 C.mass_nn))
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left h₁ (val_nn _)).trans
  apply (le_div_iff₀ (norm_pos hf.positive)).mpr
  linarith only [mul_le_mul_of_nonneg_right hf.axis (mul_nonneg ha.available.le C.mass_nn)]
theorem Allocation.axis {ι κ : Type*} {I : Finset ι} {J : Finset κ}
    {s : ι → Sheet} {l : κ → Curve} (h : Allocation P E z I J s l)
    (hf : Frame P E) (hp : P.Tangent)
    (hx : ∀ i ∈ I, x*(s i).N ≤ B*f)
    (hs : ∀ i ∈ I, ∀ r, Active z r → (s i).Axis P r f) :
    P.AxisPaid z x := by
  intro r ha u hu
  exact h.paid_at hf ha (fun i hi => (hs i hi r ha).bound hf hp ha (hx i hi) hu)
end Iris71.Dual
end

/- IrisPlaneDirect -/
section
noncomputable section
open Polynomial Finset Module
open scoped Polynomial.Bivariate
namespace Iris71.Plane
structure Fits (x y j l w : ℕ) : Prop where
  vertical : y ≤ w+1
  horizontal : x+w ≤ l+y+1
  size : j+2*x*y < l*y+w*(x-y)+y^2+2*x+y
theorem direct_fits {x y j d t : ℕ} (hxy : y ≤ x) (hy : 0 < y) (hd : 0 < d)
    (hj : j ≤ d*(y^2+2*(x-y)*y+(x-y))+t) :
    Fits x y j (2*d*x+t-1) (2*d*y-1) := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hxy
  rw [Nat.add_sub_cancel_left] at hj
  have h₀ : y ≤ d*y := Nat.le_mul_of_pos_left _ hd
  have h₁ : b ≤ d*b := Nat.le_mul_of_pos_left _ hd
  have hw : 2*d*y-1+1 = 2*d*y := Nat.sub_add_cancel (by nlinarith only [hy,h₀])
  have hl : 2*d*(y+b)+t-1+1 = 2*d*(y+b)+t := by
    apply Nat.sub_add_cancel
    nlinarith only [hy,h₀,h₁,Nat.zero_le t,Nat.zero_le b]
  refine ⟨by nlinarith only [hw,h₀,hy],?_,?_⟩
  · nlinarith only [hw,hl,h₁,Nat.zero_le t,Nat.zero_le b]
  · rw [Nat.add_sub_cancel_left]
    have hz : b ≤ b*y := Nat.le_mul_of_pos_right _ hy
    have hq₀ : b ≤ y^2+2*b*y := by nlinarith
    have hq : d*b+(y^2+2*b*y) ≤ d*(y^2+2*b*y)+b := by
      have h₃ := Nat.le_mul_of_pos_left (y^2+2*b*y-b) hd
      have h₄ := Nat.sub_add_cancel hq₀
      nlinarith only [h₃,h₄,congrArg (d * ·) h₄]
    have ht : t ≤ t*y := Nat.le_mul_of_pos_right _ hy
    nlinarith only [hj,hy,hq,ht,congrArg (· * y) hl,congrArg (· * b) hw]
variable {k E : Type*} [Field k] [Field E] [Algebra k E] [FiniteDimensional k E]
variable {α β : E} {F : k[X][Y]} {l w : ℕ}
theorem Fits.span (hp : Prime F) (hF : aevalAeval α β F = 0)
    (hy : 0 < F.natDegree) (hgen : Algebra.adjoin k ({α,β} : Set E) = ⊤)
    (h : Fits (total F) F.natDegree (finrank k E) l w) :
    support k α β l w = ⊤ :=
  interpolation hp hF hy h.vertical h.horizontal hgen h.size
theorem direct_span {d t : ℕ} (hp : Prime F) (hF : aevalAeval α β F = 0)
    (hy : 0 < F.natDegree) (hgen : Algebra.adjoin k ({α,β} : Set E) = ⊤)
    (hd : 0 < d)
    (hj : finrank k E ≤ d*(F.natDegree^2+2*(total F-F.natDegree)*F.natDegree+
      (total F-F.natDegree))+t) :
    support k α β (2*d*total F+t-1) (2*d*F.natDegree-1) = ⊤ :=
  (direct_fits (vertical_le_total _) hy hd hj).span hp hF hy hgen
end Iris71.Plane
end
end

/- IrisPlaneRound -/
section
noncomputable section
open Polynomial Finset Module
open scoped Polynomial.Bivariate
namespace Iris71.Plane
def fee (θ x y : ℚ) := θ*x+(1-θ)*y
def area (x y : ℚ) := 2*x*y-y^2
structure Room (θ x y j D : ℚ) : Prop where
  horizontal : x ≤ D
  vertical : y ≤ θ*D
  size : j+area x y ≤ D*fee θ x y+x+y
  gap : (1-θ)*D ≤ x → j+x^2 ≤ D*x+2*x
def Provides (θ D : ℚ) (x y j : ℕ) : Prop :=
  ∃ l w : ℕ, (l : ℚ) ≤ D ∧ (w : ℚ) ≤ θ*D ∧ Fits x y j l w
variable {θ x y j D l w : ℚ}
theorem Room.full (h : Room θ x y j D) (hxy : y ≤ x) (hy : 0 < y)
    (hl : D < l+1) (hw : θ*D < w+1) :
    j+2*x*y < l*y+w*(x-y)+y^2+2*x+y := by
  have hs := h.size
  unfold area fee at hs
  linarith only [hs,mul_lt_mul_of_pos_right hl hy,
    mul_le_mul_of_nonneg_right hw.le (sub_nonneg.mpr hxy)]
theorem Room.narrow (h : Room θ x y j D) (hxy : y ≤ x) (hy : 0 < y)
    (hl : D < l+1) (hw : w+x = l+1+y) (hw' : w ≤ θ*D) :
    j+2*x*y < l*y+w*(x-y)+y^2+2*x+y := by
  have hs := h.gap (by linarith only [hl,hw,hw',hy])
  linarith only [hs,mul_lt_mul_of_pos_right hl (hy.trans_le hxy),congrArg (· * (x-y)) hw]
theorem Room.round {x y j : ℕ} (h : Room θ x y j D) (hxy : y ≤ x) (hy : 0 < y) :
    Provides θ D x y j := by
  let l := ⌊D⌋₊
  let w := min ⌊θ*D⌋₊ (l+1+y-x)
  have h₁ : x ≤ l := Nat.le_floor h.horizontal
  have h₂ := Nat.le_floor h.vertical
  have h₃ : (w : ℚ) ≤ θ*D :=
    (Nat.cast_le.mpr (min_le_left _ _)).trans
      (Nat.floor_le ((Nat.cast_nonneg _).trans h.vertical))
  refine ⟨l,w,Nat.floor_le ((Nat.cast_nonneg _).trans h.horizontal),h₃,?_,?_,?_⟩
  · unfold w
    omega
  · unfold w
    omega
  · apply (Nat.cast_lt (α := ℚ)).mp
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_add,
      Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hxy,Nat.cast_pow,
      Nat.cast_mul,Nat.cast_ofNat]
    have hxy' : (y : ℚ) ≤ x := by exact_mod_cast hxy
    have hy' : 0 < (y : ℚ) := by exact_mod_cast hy
    have hl : D < (l : ℚ)+1 := Nat.lt_floor_add_one _
    rcases min_choice ⌊θ*D⌋₊ (l+1+y-x) with h₄|h₄
    · apply h.full hxy' hy' hl
      rw [show w = ⌊θ*D⌋₊ from h₄]
      exact Nat.lt_floor_add_one _
    · apply h.narrow hxy' hy' hl _ h₃
      exact_mod_cast (show w+x = l+1+y by unfold w; omega)
variable {k E : Type*} [Field k] [Field E] [Algebra k E] [FiniteDimensional k E]
variable {α β : E} {F : k[X][Y]}
theorem Room.span (hp : Prime F) (hF : aevalAeval α β F = 0)
    (hy : 0 < F.natDegree) (hgen : Algebra.adjoin k ({α,β} : Set E) = ⊤)
    (h : Room θ (total F) F.natDegree (finrank k E) D) :
    ∃ l w : ℕ, (l : ℚ) ≤ D ∧ (w : ℚ) ≤ θ*D ∧ support k α β l w = ⊤ := by
  obtain ⟨l,w,hl,hw,hfit⟩ := h.round (vertical_le_total F) hy
  exact ⟨l,w,hl,hw,hfit.span hp hF hy hgen⟩
end Iris71.Plane
end
end

/- IrisPlaneFee -/
section
namespace Iris71.Plane
def a (θ : ℚ) := θ-θ^2/2
structure Slope (θ : ℚ) : Prop where
  lo : 1/4 ≤ θ
  hi : θ ≤ 1/3
variable {θ x y D : ℚ}
theorem Slope.pos (h : Slope θ) : 0 < θ := by linarith only [h.lo]
theorem Slope.lt (h : Slope θ) : θ < 1 := by linarith only [h.hi]
theorem Slope.ap (h : Slope θ) : 0 < a θ := by
  unfold a
  nlinarith only [h.pos,h.lt]
theorem Slope.a_le (_h : Slope θ) : a θ ≤ θ := by
  unfold a
  nlinarith only [sq_nonneg θ]
theorem Slope.fee_le (h : Slope θ) (hxy : y ≤ x) : fee θ x y ≤ x := by
  unfold fee
  nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr h.lt.le)]
theorem Slope.le_fee (h : Slope θ) (hxy : y ≤ x) : y ≤ fee θ x y := by
  unfold fee
  nlinarith only [mul_le_mul_of_nonneg_left hxy h.pos.le]
theorem Slope.fee_mono (h : Slope θ) {u v : ℚ} (hxu : x ≤ u) (hyv : y ≤ v) :
    fee θ x y ≤ fee θ u v := by
  unfold fee
  exact add_le_add (mul_le_mul_of_nonneg_left hxu h.pos.le)
    (mul_le_mul_of_nonneg_left hyv (sub_nonneg.mpr h.lt.le))
theorem Slope.horizontal (h : Slope θ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hd : fee θ x y ≤ D*a θ) : x ≤ D := by
  apply le_of_mul_le_mul_right _ h.ap
  unfold fee at hd
  linarith only [hd,mul_le_mul_of_nonneg_left h.a_le hx,
    mul_nonneg (sub_nonneg.mpr h.lt.le) hy]
theorem Slope.vertical (h : Slope θ) (hxy : y ≤ x) (hy : 0 ≤ y)
    (hd : fee θ x y ≤ D*a θ) : y ≤ θ*D := by
  have hp : 0 ≤ D := (hy.trans hxy).trans (h.horizontal (hy.trans hxy) hy hd)
  linarith only [h.le_fee hxy,hd,mul_le_mul_of_nonneg_left h.a_le hp]
theorem area_square (θ x y : ℚ) : 2*a θ*area x y ≤ (fee θ x y)^2 := by
  unfold a area fee
  linarith only [sq_nonneg (θ*x-y)]
theorem area_le (hxy : y ≤ x) (hy : 1 ≤ y) : x ≤ area x y := by
  unfold area
  linarith only [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ y by linarith),
    mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ x by linarith)]
theorem Slope.area_gap (h : Slope θ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    a θ*(area x y+x^2) ≤ x*fee θ x y := by
  have hp : 0 ≤ 1-3*θ+θ^2 := by linarith only [h.hi,sq_nonneg θ]
  have h₁ := mul_nonneg hp (mul_nonneg hx hy)
  have h₂ := mul_nonneg h.ap.le (sq_nonneg y)
  unfold fee a area at *
  linarith only [h₁,h₂,sq_nonneg (θ*x)]
theorem Slope.large_fee (h : Slope θ) (hxy : y ≤ x) (hy : 1 ≤ y)
    (hb : 2 ≤ y ∨ 4 ≤ x) : 2-θ ≤ fee θ x y := by
  rcases hb with hb|hb
  · linarith only [h.pos,h.le_fee hxy,hb]
  · have h₁ := h.fee_mono hb hy
    unfold fee at *
    linarith only [h₁,h.lo]
theorem Slope.actual : Slope (28896/88024) := by constructor <;> norm_num
end Iris71.Plane
end

/- IrisPlaneProper -/
section
namespace Iris71.Plane
variable {θ x y d t j D G : ℚ}
structure Proper (x y d t j : ℚ) : Prop where
  xy : y ≤ x
  vertical : 1 ≤ y
  degree : 1 ≤ d
  excess : 0 ≤ t
  cutoff : j ≤ d*(area x y+x-y)+t
def curveFee (θ x y d t : ℚ) := d * fee θ x y+θ*t/2
theorem Proper.large (h : Proper x y d t j) (hθ : Slope θ) :
    fee θ x y ≤ curveFee θ x y d t := by
  have hp : 0 ≤ fee θ x y := le_trans (by linarith only [h.vertical]) (hθ.le_fee h.xy)
  unfold curveFee
  linarith only [mul_nonneg (sub_nonneg.mpr h.degree) hp,mul_nonneg hθ.pos.le h.excess]
theorem Proper.plane_bound (h : Proper x y d t j) :
    j+area x y ≤ 2*d*area x y+t+x+y := by
  have hq := area_le h.xy h.vertical
  linarith only [h.cutoff,mul_nonneg (sub_nonneg.mpr h.degree) (sub_nonneg.mpr hq),
    mul_nonneg (sub_nonneg.mpr h.degree) (show 0 ≤ y by linarith only [h.vertical]),h.vertical]
theorem Proper.gap_bound (h : Proper x y d t j) :
    j+x^2 ≤ d*(area x y+x^2)+t+2*x := by
  have hx := h.vertical.trans h.xy
  have hx' : x ≤ x^2 := by nlinarith
  linarith only [h.cutoff,hx,
    mul_nonneg (sub_nonneg.mpr h.degree) (sub_nonneg.mpr hx'),
    mul_nonneg (show 0 ≤ d by linarith only [h.degree]) (show 0 ≤ y by linarith only [h.vertical])]
theorem Proper.room (h : Proper x y d t j) (hθ : Slope θ)
    (hb : 2 ≤ y ∨ 4 ≤ x) (hd : curveFee θ x y d t ≤ D*a θ) :
    Room θ x y j D := by
  have hy : 0 ≤ y := by linarith only [h.vertical]
  have hx := hy.trans h.xy
  have hf := hy.trans (hθ.le_fee h.xy)
  have hp := hθ.large_fee h.xy h.vertical hb
  have h₁ : 2*a θ ≤ θ*fee θ x y := by
    have hz := mul_le_mul_of_nonneg_left hp hθ.pos.le
    unfold a
    linarith only [hz]
  have h₂ := h.large hθ
  refine ⟨hθ.horizontal hx hy (h₂.trans hd),hθ.vertical h.xy hy (h₂.trans hd),?_,?_⟩
  · apply le_trans h.plane_bound
    apply add_le_add_left
    apply add_le_add_left
    apply le_of_mul_le_mul_right _ hθ.ap
    unfold curveFee at hd
    linarith only [mul_le_mul_of_nonneg_right hd hf,
      mul_le_mul_of_nonneg_left (area_square θ x y) (show 0 ≤ d by linarith only [h.degree]),
      mul_le_mul_of_nonneg_right h₁ h.excess]
  · intro _
    apply le_trans h.gap_bound
    apply add_le_add_left
    apply le_of_mul_le_mul_right _ hθ.ap
    have h₃ := h₁.trans (mul_le_mul_of_nonneg_left (hθ.fee_le h.xy) hθ.pos.le)
    unfold curveFee at hd
    linarith only [mul_le_mul_of_nonneg_right hd hx,
      mul_le_mul_of_nonneg_left (hθ.area_gap hx hy) (show 0 ≤ d by linarith only [h.degree]),
      mul_le_mul_of_nonneg_right h₃ h.excess]
theorem Proper.high (h : Proper x y d t j) (hθ : Slope θ)
    (hb : 2 ≤ y ∨ 4 ≤ x) (hg : curveFee θ x y d t ≤ G) :
    Room θ x y j (G/a θ) := by
  apply h.room hθ hb
  rwa [div_mul_cancel₀ _ hθ.ap.ne']
theorem Proper.low_degree (h : Proper x 1 d t j) (hθ : Slope θ)
    (hx : x ≤ 6) (hg : curveFee θ x 1 d t ≤ G) :
    j ≤ 2*G/θ := by
  have hx' : 0 ≤ x := by linarith only [h.xy]
  have hxθ := mul_le_mul_of_nonneg_right hθ.hi hx'
  have h₁ : θ*(area x 1+x-1) ≤ 2*fee θ x 1 := by
    unfold area fee
    linarith only [hxθ,hx]
  apply (le_div_iff₀ hθ.pos).mpr
  unfold curveFee at hg
  linarith only [hg,mul_le_mul_of_nonneg_right h.cutoff hθ.pos.le,
    mul_le_mul_of_nonneg_left h₁ (show 0 ≤ d by linarith only [h.degree])]
theorem Proper.low (h : Proper x 1 d t j) (hθ : Slope θ)
    (hx : x ≤ 6) (hg : curveFee θ x 1 d t ≤ G)
    (hD : 2*G/θ+x ≤ D*fee θ x 1) :
    Room θ x 1 j D := by
  have hx' := h.xy
  have hf : 1 ≤ fee θ x 1 := hθ.le_fee h.xy
  have hf' := (h.large hθ).trans hg
  have h₀ : 2*fee θ x 1 ≤ (2*G/θ)*θ := by
    rw [div_mul_cancel₀ _ hθ.pos.ne']
    linarith only [hf']
  have hD' : 6 ≤ D := by
    apply le_of_mul_le_mul_right _ (show 0 < fee θ x 1 by linarith only [hf])
    have h₁ : 6*fee θ x 1 ≤ 2*G/θ := by
      apply (le_div_iff₀ hθ.pos).mpr
      linarith only [hf',mul_le_mul_of_nonneg_right hθ.hi
        (show 0 ≤ fee θ x 1 by linarith only [hf])]
    linarith only [h₁,hD,hx']
  have hd : 2 ≤ θ*D := by
    apply le_of_mul_le_mul_right _ (show 0 < fee θ x 1 by linarith only [hf])
    linarith only [h₀,mul_le_mul_of_nonneg_left hD hθ.pos.le,
      mul_nonneg hθ.pos.le (show 0 ≤ x by linarith only [hx'])]
  have hj := h.low_degree hθ hx hg
  refine ⟨hx.trans hD',by linarith only [hd],?_,?_⟩
  · unfold area
    linarith only [hj,hD]
  · intro _
    have h₁ : 4 ≤ (1-θ)*D := by
      nlinarith only [hθ.hi,hD']
    have h₂ := mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hx')
    unfold fee at hD
    linarith only [hj,hD,h₂,mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr hx)]
end Iris71.Plane
end

/- IrisPlaneInvariant -/
section
namespace Iris71.Plane
variable {θ x y j t r z D f G : ℚ}
theorem Slope.ratio (hθ : Slope θ) (hf : 0 < f) (hf' : f ≤ G)
    (h : 4*a θ*(G-f) ≤ θ*f^2) (hz : 1 ≤ z) (hz' : θ*G ≤ 4*a θ*(z^2-z)) :
    G ≤ z*f := by
  have hp := hf.trans_le hf'
  have h₁ : 0 < G+(z-1)*f := add_pos_of_pos_of_nonneg hp
    (mul_nonneg (sub_nonneg.mpr hz) hf.le)
  apply le_of_mul_le_mul_right _ (mul_pos hθ.ap h₁)
  linarith only [mul_le_mul_of_nonneg_right h hp.le,
    mul_le_mul_of_nonneg_right hz' (sq_nonneg f)]
theorem Slope.ratio_sqrt (hθ : Slope θ) {u : ℚ} (hu : 1 ≤ u)
    (hs : 1+θ*G/a θ ≤ u^2) :
    1 ≤ (1+u)/2 ∧ θ*G ≤ 4*a θ*(((1+u)/2)^2-(1+u)/2) := by
  refine ⟨by linarith only [hu],?_⟩
  have hh := mul_le_mul_of_nonneg_right hs hθ.ap.le
  rw [add_mul,div_mul_cancel₀ _ hθ.ap.ne'] at hh
  linarith only [hh]
theorem Slope.central (hθ : Slope θ) (hx : (1-θ)*D ≤ x)
    (hx' : θ*x ≤ D*a θ) (hd : 0 ≤ D) : D^2*a θ/2 ≤ x*(D-x) := by
  have hx₀ : θ*D/2 ≤ x := by
    linarith only [hx,mul_le_mul_of_nonneg_right hθ.hi hd,hd]
  have hx₁ : x ≤ D-θ*D/2 := by
    apply le_of_mul_le_mul_left _ hθ.pos
    unfold a at hx'
    linarith only [hx']
  unfold a
  linarith only [mul_nonneg (sub_nonneg.mpr hx₀) (sub_nonneg.mpr hx₁)]
theorem Slope.invariant (hθ : Slope θ) (hxy : y ≤ x) (hy : 1 ≤ y) (hr : 0 < r)
    (ht : 0 ≤ t) (ht' : t+x ≤ area x y)
    (hG : G = fee θ x y + θ*t/2)
    (hj : j*r ≤ G)
    (hz : 1 ≤ z) (hz' : θ*G ≤ 4*a θ*(z^2-z))
    (h₁ : G ≤ D*a θ) (h₂ : 2 ≤ D*r) (h₃ : G/(2*a θ)+z/r ≤ D) :
    Room θ x y j D := by
  have hy₀ : 0 ≤ y := by linarith only [hy]
  have hx := hy₀.trans hxy
  have hf : 0 < fee θ x y := (show 0 < y by linarith only [hy]).trans_le (hθ.le_fee hxy)
  have hf' : fee θ x y ≤ G := by linarith only [hG,mul_nonneg hθ.pos.le ht]
  have hp := hf.trans_le hf'
  have hd := hθ.horizontal hx hy₀ (hf'.trans h₁)
  have hD := hx.trans hd
  refine ⟨hd,hθ.vertical hxy hy₀ (hf'.trans h₁),?_,?_⟩
  · have hgap : 4*a θ*(G-fee θ x y) ≤ θ*(fee θ x y)^2 := by
      have ht₁ : t ≤ area x y := by linarith only [ht',hx]
      rw [hG]
      linarith only [mul_le_mul_of_nonneg_left (area_square θ x y) hθ.pos.le,
        mul_le_mul_of_nonneg_left ht₁ (mul_nonneg hθ.pos.le hθ.ap.le)]
    have hz₁ := hθ.ratio hf hf' hgap hz hz'
    have hj₁ : j ≤ (z/r)*fee θ x y := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hr]
      exact hj.trans hz₁
    have hq : area x y ≤ G/(2*a θ)*fee θ x y := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (mul_pos (by norm_num) hθ.ap)]
      linarith only [area_square θ x y,mul_le_mul_of_nonneg_right hf' hf.le]
    linarith only [mul_le_mul_of_nonneg_right h₃ hf.le,hq,hj₁,hx,hy₀]
  · intro hsmall
    have hx' : θ*x ≤ D*a θ := by
      have hh := hf'.trans h₁
      unfold fee at hh
      linarith only [hh,mul_nonneg (sub_nonneg.mpr hθ.lt.le) hy₀]
    have hj₁ : j ≤ D*G/2 := by
      apply le_of_mul_le_mul_right _ hr
      linarith only [hj,mul_le_mul_of_nonneg_right h₂ hp.le]
    linarith only [hθ.central hsmall hx' hD,mul_le_mul_of_nonneg_left h₁ hD,hj₁,hx]
end Iris71.Plane
end

/- IrisSheetPlane -/
section
namespace Iris71.Dual
open Plane Polynomial Module
open scoped Polynomial.Bivariate
theorem slope : Slope θ := by constructor <;> norm_num [θ]
theorem jet_charge {G : ℚ} (hg : 0 ≤ G) : G ≤ jetDegree G*a θ := by
  norm_num [jetDegree,val,Certificate.rat,unit,a,θ]
  linarith only [hg]
theorem low_charge {G : ℚ} (hg : 0 ≤ G) : 2*G/θ ≤ lowDegree G := by
  apply le_max_of_le_right
  norm_num [val,Certificate.rat,unit,θ]
  linarith only [hg]
theorem inv_charge {G r v : ℚ} (hg : 0 ≤ G) :
    G/(2*a θ)+((1+v)/2)/r ≤ invDegree G r v := by
  apply le_max_of_le_right
  apply le_max_of_le_right
  rw [show (1+v)/2/r = (1+v)/(2*r) by ring]
  apply add_le_add_left
  norm_num [val,Certificate.rat,unit,a,θ]
  linarith only [hg]
def Sheet.Reads (C : Sheet) (P : Phase) (x y j : ℚ) :=
  ∀ D, Room θ x y j D → C.Span P (val 101000000*D)
variable {P : Phase} {C : Sheet} {G x y j d t r v E : ℚ} {z : Entry}
theorem Sheet.reads_of_projection {k L : Type*} [Field k] [Field L] [Algebra k L]
    [FiniteDimensional k L] {α β : L} {F : k[X][Y]}
    (hp : Prime F) (hF : aevalAeval α β F = 0) (hy : 0 < F.natDegree)
    (hgen : Algebra.adjoin k ({α,β} : Set L) = ⊤)
    (he : ∀ (D : ℚ) (l w : ℕ), (l : ℚ) ≤ D → (w : ℚ) ≤ θ*D →
      support k α β l w = ⊤ → C.Span P (val 101000000*D)) :
    C.Reads P (total F) F.natDegree (finrank k L) := by
  intro D hr
  obtain ⟨l,w,hl,hw,hs⟩ := hr.span hp hF hy hgen
  exact he D l w hl hw hs
theorem Sheet.Reads.proper (h : C.Reads P x y j)
    (hp : Proper x y d t j) (hb : 2 ≤ y ∨ 4 ≤ x)
    (hg : curveFee θ x y d t ≤ G) : C.Span P (val 101000000*jetDegree G) := by
  have hf := (hp.large slope).trans hg
  have h₀ := hp.vertical.trans ((slope.le_fee hp.xy).trans hf)
  exact h _ (hp.room slope hb (hg.trans (jet_charge (by linarith only [h₀]))))
theorem Sheet.Reads.invariant (h : C.Reads P x y j)
    (hxy : y ≤ x) (hy : 1 ≤ y) (hr : 0 < r) (ht : 0 ≤ t)
    (ht' : t+x ≤ area x y) (hG : z.G = fee θ x y + θ*t/2)
    (hj : j*r ≤ z.G) (hg : z.G ≤ G)
    (hv : 0 ≤ v) (hv' : 1+val 119700000*G ≤ v^2) :
    C.Span P (val 101000000*invDegree G r v) := by
  have h₀ : 0 ≤ z.G := by
    linarith only [hG,hy,slope.le_fee hxy,mul_nonneg θ_pos.le ht]
  have h₁ := h₀.trans hg
  have h₂ : 1+θ*z.G/a θ ≤ v^2 := by
    apply le_trans _ hv'
    have h₃ : θ/a θ ≤ val 119700000 := by norm_num [a,θ,val,unit,Certificate.rat]
    rw [mul_comm θ, mul_div_assoc, mul_comm (val 119700000)]
    exact add_le_add le_rfl (mul_le_mul hg h₃ (div_nonneg θ_pos.le slope.ap.le) h₁)
  have h₄ : 1 ≤ v := by
    by_contra! hvlt
    linarith only [hv',mul_nonneg (val_nn 119700000) h₁,
      mul_pos (sub_pos.mpr hvlt) (show 0 < 1+v by linarith only [hv])]
  obtain ⟨ha,hb⟩ := slope.ratio_sqrt h₄ h₂
  apply h
  apply slope.invariant hxy hy hr ht ht' hG hj ha hb
  · exact (hg.trans (jet_charge h₁)).trans (mul_le_mul_of_nonneg_right
      (le_max_left _ _) slope.ap.le)
  · apply (div_le_iff₀ hr).mp
    exact le_max_of_le_right (le_max_left _ _)
  · apply le_trans _ (inv_charge h₁)
    exact add_le_add (div_le_div_of_nonneg_right hg (mul_nonneg (by norm_num) slope.ap.le)) le_rfl
end Iris71.Dual
end

/- IrisSheetCut -/
section
namespace Iris71.Dual
open Plane Census Finset
variable {P : Phase} {C : Sheet} {g h d d' b a₁ j n H H' : ℚ}
theorem Sheet.PlaneCharge.mono (hc : C.PlaneCharge P d h) (hd : d ≤ d') :
    C.PlaneCharge P d' h := by
  intro x hx hh ht
  apply hc x hx _ ht
  exact (mul_le_mul_of_nonneg_left hd hx).trans
    (hh.trans (reciprocal_anti (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _))))
theorem Sheet.PlaneCharge.sum {ι : Type*} {I : Finset ι} {s : ι → Sheet}
    (hs : ∀ i ∈ I, (s i).PlaneCharge P d h)
    (hn : C.N ≤ ∑ i ∈ I, (s i).N)
    (hm : (∑ i ∈ I, (s i).mass) ≤ C.mass) : C.PlaneCharge P d h := by
  intro x hx hh ht
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn hx) scale_pos.le)
  apply le_trans _ (mul_le_mul_of_nonneg_left hm p_pos.le)
  rw [mul_sum,sum_mul,mul_sum]
  exact sum_le_sum fun i hi => hs i hi x hx hh ht
theorem accidental (hg : 1 ≤ g) (ha : a₁ ≤ 397000)
    (hn : 0 ≤ n) (hn' : 13/2000*n ≤ g)
    (hH : H' ≤ 1720000)
    (hq : p*j ≤ (g+1)*H'/θ+a₁*n) : j ≤ g/θ := by
  have h₀ := mul_le_mul_of_nonneg_left hH (show 0 ≤ g+1 by linarith only [hg])
  have h₁ := mul_le_mul_of_nonneg_right ha hn
  norm_num [θ,p] at hq ⊢
  linarith only [hg,hn',hq,h₀,h₁]
theorem outside {x : ℚ} (hg : 1 ≤ g) (hh : g/2 ≤ h) (ha : a₁ ≤ 397000)
    (hb : 2*a θ*b ≤ 4*B*h) (hH : 0 ≤ H) (hn : 0 ≤ n)
    (hx : 0 ≤ x) (hd : x*(val 101000000*(g/θ)) ≤ 10/89) (ht : x*(8*h) ≤ 1) :
    x*((g+1)/θ*p*H+(p*b+a₁)*n) ≤ p*(H+B*n) := by
  have h₀ : x*((g+1)/θ) ≤ 1 := by
    have he := mul_le_mul_of_nonneg_left hg hx
    norm_num [θ,val,unit,Certificate.rat] at hd ⊢
    linarith only [he,hd]
  have h₁ : p*b+a₁ ≤ 8*h*p*B := by
    norm_num [a,θ,B,p] at hb ⊢
    linarith only [hg,hh,hb,ha]
  have h₂ : x*(p*b+a₁) ≤ p*B := by
    linarith only [mul_le_mul_of_nonneg_left h₁ hx,
      mul_le_mul_of_nonneg_right ht (mul_nonneg p_pos.le B_pos.le)]
  linarith only [mul_le_mul_of_nonneg_right h₀ (mul_nonneg p_pos.le hH),
    mul_le_mul_of_nonneg_right h₂ hn]
theorem Sheet.outside_charge (hg : 1 ≤ g) (hh : g/2 ≤ h)
    (ha : a₁ ≤ 397000) (hb : 2*a θ*b ≤ 4*B*h)
    (hq : C.N*scale ≤ (g+1)/θ*p*C.H+(p*b+a₁)*C.n) :
    C.PlaneCharge P (val 101000000*(g/θ)) h := by
  intro x hx hd ht
  rw [mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left hq hx)
  exact outside hg hh ha hb C.height C.degree hx (hd.trans (min_le_left _ _)) ht
theorem Sheet.scalar_charge (hg : 0 < g)
    (hs : C.Span P (val 101000000*(g/θ))) :
    C.PlaneCharge P (val 101000000*(g/θ)) h :=
  hs.charge (mul_pos (val_pos (by decide)) (div_pos hg θ_pos))
theorem Sheet.accidental_charge (hg : 1 ≤ g) (ha : a₁ ≤ 397000)
    (hn : 0 ≤ n) (hn' : 13/2000*n ≤ g) (hH : H' ≤ 1720000)
    (hq : p*j ≤ (g+1)*H'/θ+a₁*n) (hs : C.Span P (val 101000000*j)) :
    C.PlaneCharge P (val 101000000*(g/θ)) h :=
  scalar_charge (by linarith only [hg]) (hs.mono (mul_le_mul_of_nonneg_left
    (accidental hg ha hn hn' hH hq) (val_nn _)))
end Iris71.Dual
end

/- IrisAway -/
section
set_option maxHeartbeats 1250000
noncomputable section
namespace Iris71.Dual
open Plane Census
def awayDegree (g : ℚ) := val 101000000*(g/θ)
def awayRate (x : ℚ) := min 1 (800000*x)
variable {x g h a₁ b H n N j : ℚ} {P : Phase}
theorem away_one (hg : 1 ≤ g) : 1 ≤ awayDegree g := by
  norm_num [awayDegree,val,unit,Certificate.rat,θ]
  linarith only [hg]
theorem away_low (hg : 1 ≤ g) (hx : 0 ≤ x)
    (hd : x*awayDegree g ≤ reciprocal (P.L*awayDegree g)) : 7*x ≤ awayRate x := by
  have hh := (mul_le_mul_of_nonneg_left (away_one hg) hx).trans (hd.trans (min_le_left _ _))
  exact le_min (by linarith only [hh]) (by linarith only [hx])
theorem away_accident (hg : 1 ≤ g) (ha : a₁ ≤ 1000000) (hn : 0 ≤ n) (hn' : 13/2000*n ≤ g)
    (hH : H ≤ 3490000) (hq : p*j ≤ (g+1)*H/θ+a₁*n) : j ≤ awayDegree g := by
  have h₀ := mul_le_mul_of_nonneg_left hH (show 0 ≤ g+1 by linarith only [hg])
  have h₁ := mul_le_mul_of_nonneg_right ha hn
  norm_num [θ,p,awayDegree,val,unit,Certificate.rat] at hq ⊢
  linarith only [hg,hn',hq,h₀,h₁]
theorem away_slope (hg : 1 ≤ g) (hu : awayDegree g ≤ 3252) (hx : 0 ≤ x)
    (hd : x*awayDegree g ≤ reciprocal (P.L*awayDegree g)) :
    x*((g+1)/θ) ≤ awayRate x := by
  have he := mul_le_mul_of_nonneg_left hg hx
  have hh := hd.trans (min_le_left _ _)
  have hh' := mul_le_mul_of_nonneg_left hu hx
  norm_num [θ,awayDegree,val,unit,Certificate.rat] at hh hh' ⊢
  exact le_min (by linarith only [hh,he]) (by linarith only [hh',he,hx])
theorem away_cost (hg : 1 ≤ g) (hu : awayDegree g ≤ 3252) (hh : g/2 ≤ h)
    (ha : a₁ ≤ 1000000) (hb : 2*a θ*b ≤ 4*B*h) (hH : 0 ≤ H) (hn : 0 ≤ n)
    (hx : 0 ≤ x) (hd : x*awayDegree g ≤ reciprocal (P.L*awayDegree g)) (ht : x*(8*h) ≤ 1)
    (hc : N ≤ (g+1)/θ*H+(p*b+a₁)*n) :
    x*N ≤ awayRate x*H+(p*B+x)*n := by
  have h₁ : p*b+a₁ ≤ 8*h*p*B := by
    norm_num [a,θ,B,p] at hb ⊢
    linarith only [hg,hh,hb,ha]
  have h₂ : x*(p*b+a₁) ≤ p*B+x := by
    linarith only [hx,mul_le_mul_of_nonneg_left h₁ hx,
      mul_le_mul_of_nonneg_right ht (mul_nonneg p_pos.le B_pos.le)]
  linarith only [mul_le_mul_of_nonneg_left hc hx,
    mul_le_mul_of_nonneg_right (away_slope hg hu hx hd) hH,mul_le_mul_of_nonneg_right h₂ hn]
theorem away_scalar (hg : 1 ≤ g) (hu : awayDegree g ≤ 3252)
    (hL : P.L ≤ 72868) (hH : 0 ≤ H) (hn : 0 ≤ N)
    (hx : 0 ≤ x) (hd : x*awayDegree g ≤ reciprocal (P.L*awayDegree g))
    (hc : reciprocal (P.L*awayDegree g)*N ≤ awayDegree g*H) :
    x*N ≤ awayRate x*H := by
  rw [awayRate,min_mul_of_nonneg _ _ hH]
  apply le_min
  · apply le_of_mul_le_mul_left _ (show 0 < awayDegree g by linarith only [away_one hg])
    linarith only [hc,mul_le_mul_of_nonneg_right hd hn]
  have h₀ := Geo.price_ceiling hL hu
  have hr : 0 < reciprocal (P.L*awayDegree g) := by linarith only [h₀,away_one hg]
  have hh : N ≤ 800000*H := by
    apply le_of_mul_le_mul_left _ hr
    linarith only [hc,mul_le_mul_of_nonneg_right h₀ hH]
  linarith only [mul_le_mul_of_nonneg_left hh hx]
end Iris71.Dual
end
end

/- AtlasRestrict71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry Module
open scoped Classical
variable {σ τ ι K : Type} [Field K] [Fintype τ] [Fintype ι]
variable (e : (τ ⊕ ι) ≃ σ)
variable {A : ι → ℕ} {F : Set (σ →₀ ℕ)} {H : Set (τ →₀ ℕ)}
variable {V : Submodule K (MvPolynomial σ K)} {f : MvPolynomial σ K}
def keep (d : σ →₀ ℕ) : τ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => d (e (.inl j))
def omitExp (d : σ →₀ ℕ) : ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => d (e (.inr j))
@[simp] theorem keep_at (d : σ →₀ ℕ) (j : τ) : keep e d j = d (e (.inl j)) := rfl
@[simp] theorem omit_at (d : σ →₀ ℕ) (j : ι) : omitExp e d j = d (e (.inr j)) := rfl
theorem generic_monomial (d : σ →₀ ℕ) (c : K) :
    generic e K (monomial d c) =
    monomial (keep e d) (coeffMap K ι (monomial (omitExp e d) c)) := by
  induction d using Finsupp.induction with
  | zero =>
    rw [show keep e 0 = 0 by ext; simp,show omitExp e 0 = 0 by ext; simp]
    simp only [monomial_zero',← algebraMap_eq,AlgHom.commutes]
    rfl
  | single_add i n d _ _ ih =>
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [add_comm,monomial_add_single,map_mul,map_pow,ih]
    cases j with
    | inl j =>
      rw [generic_left,← monomial_add_single]
      have h₁ : keep e (d + Finsupp.single (e (.inl j)) n) =
          keep e d + Finsupp.single j n := by ext i;simp [Finsupp.single_apply]
      have he : omitExp e (d + Finsupp.single (e (.inl j)) n) = omitExp e d := by
        ext i;simp
      rw [he,h₁]
    | inr j =>
      have he : keep e (d + Finsupp.single (e (.inr j)) n) = keep e d := by
        ext i;simp
      have ht : omitExp e (d + Finsupp.single (e (.inr j)) n) =
          omitExp e d + Finsupp.single j n := by
        ext i;simp [Finsupp.single_apply]
      rw [he,ht,monomial_add_single,map_mul,map_pow]
      rw [show MvPolynomial.X (e (.inr j)) = seedPoly e K j from rfl,generic_right,algebraMap_eq,
        ←map_pow,mul_comm,C_mul_monomial,mul_comm]
theorem generic_left_le (h : ∀ d ∈ F, keep e d ∈ H) (hv : V ≤ restrictSupport K F) :
    liftSystem (Param K ι) (generic e K) V ≤ restrictSupport (Param K ι) H := by
  apply Submodule.span_le.mpr
  rintro _ ⟨f,hf,rfl⟩
  simp only [AlgHom.toLinearMap_apply]
  rw [as_sum f,map_sum]
  apply Submodule.sum_mem
  intro d hd
  rw [generic_monomial]
  apply (mem_restrictSupport_iff _).mpr
  intro a ha
  have he := mem_support_iff.mp ha
  rw [coeff_monomial] at he
  split at he
  · subst a
    exact h d ((mem_restrictSupport_iff _).mp (hv hf) hd)
  · contradiction
theorem generic_right_mem (h : ∀ d ∈ F, omitExp e d ∈ cubeSet A)
    (hf : f ∈ restrictSupport K F) (a : τ →₀ ℕ) :
    (generic e K f).coeff a ∈ (cube K A).map (coeffMap K ι).toLinearMap := by
  rw [as_sum f,map_sum,coeff_sum]
  apply Submodule.sum_mem
  intro d hd
  rw [generic_monomial,coeff_monomial]
  split
  · refine Submodule.mem_map_of_mem ?_
    apply (mem_restrictSupport_iff _).mpr
    intro b hb
    change b ∈ (monomial (omitExp e d) (f.coeff d)).support at hb
    have he := mem_support_iff.mp hb
    rw [coeff_monomial] at he
    split at he
    · subst b
      exact h d ((mem_restrictSupport_iff _).mp hf hd)
    · contradiction
  · exact Submodule.zero_mem _
theorem generic_lift_le (h : ∀ a ∈ H, ∃ d ∈ F, keep e d = a ∧ omitExp e d = 0) :
    restrictSupport (Param K ι) H ≤ liftSystem (Param K ι) (generic e K) (restrictSupport K F) := by
  intro f hf
  rw [as_sum f]
  apply Submodule.sum_mem
  intro a ha
  obtain ⟨d,hd,rfl,h₀⟩ := h _ ((mem_restrictSupport_iff _).mp hf ha)
  have hx : monomial d 1 ∈ restrictSupport K F := by
    rw [mem_restrictSupport_iff]
    simpa [support_monomial] using hd
  have hu := change_mem (Param K ι) (generic e K) hx
  rw [generic_monomial,h₀,monomial_zero',map_one,map_one] at hu
  simpa only [smul_monomial,smul_eq_mul,mul_one] using
    Submodule.smul_mem _ (f.coeff (keep e d)) hu
end Atlas71.Multi
end
end

/- AtlasWOrd71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ K L : Type} [Field K] [Field L] [Algebra K L]
variable {x : σ → K} {w : σ → ℕ} {d : σ →₀ ℕ} {f g : MvPolynomial σ K} {s t : ℕ}
def WOrd (w : σ → ℕ) (x : σ → K) (f : MvPolynomial σ K) (t : ℕ) :=
  ∀ d ∈ (around x f).support, t ≤ Finsupp.weight w d
theorem around_eval (x : σ → K) (f : MvPolynomial σ K) :
    (around x f).coeff 0 = aeval x f := by
  change (constantCoeff.comp (around x).toRingHom) f = (aeval x).toRingHom f
  congr 1
  ext <;> simp [around]
theorem around_partial (x : σ → K) (i : σ) (f : MvPolynomial σ K) :
    around x (pderiv i f) = pderiv i (around x f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [around]
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add,map_add]
  | mul_X p j hp =>
    rw [pderiv_mul,map_add,map_mul,map_mul,hp,map_mul,pderiv_mul]
    by_cases h : j = i
    · subst j; simp [around]
    · simp [around,pderiv_X_of_ne h]
theorem support_partial {i : σ} (h : d ∈ (pderiv i f).support) :
    d + Finsupp.single i 1 ∈ f.support := by
  rw [mem_support_iff,coeff_pderiv] at h
  exact mem_support_iff.mpr (left_ne_zero_of_mul h)
theorem support_remove {i : σ} (h : d ∈ f.support) (hp : 0 < d i)
    (hc : (d i : K) ≠ 0) : d - Finsupp.single i 1 ∈ (pderiv i f).support := by
  have hi : Finsupp.single i 1 ≤ d := Finsupp.single_le_iff.mpr hp
  rw [mem_support_iff,coeff_pderiv,tsub_add_cancel_of_le hi,← Nat.cast_add_one]
  rw [Finsupp.tsub_apply,Finsupp.single_eq_same,Nat.sub_add_cancel hp]
  exact mul_ne_zero (mem_support_iff.mp h) hc
theorem WOrd.lower (h : WOrd w x f t) (hs : s ≤ t) : WOrd w x f s :=
  fun d hd => hs.trans (h d hd)
theorem WOrd.partial (h : WOrd w x f t) (i : σ) :
    WOrd w x (pderiv i f) (t - w i) := by
  intro d hd
  rw [around_partial] at hd
  have hh := h _ (support_partial hd)
  rw [map_add,Finsupp.weight_single,one_smul] at hh
  omega
theorem WOrd.mul (h : WOrd w x f t) (h' : WOrd w x g s) :
    WOrd w x (f*g) (t+s) := by
  intro d hd
  rw [map_mul] at hd
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hd)
  rw [map_add]
  exact Nat.add_le_add (h a ha) (h' b hb)
theorem WOrd.vanish (h : WOrd w x f t) (ht : 0 < t) : aeval x f = 0 := by
  by_contra hn
  rw [← around_eval] at hn
  have hu := h _ (mem_support_iff.mpr hn)
  rw [map_zero] at hu;omega
end Atlas71.Multi
end
end

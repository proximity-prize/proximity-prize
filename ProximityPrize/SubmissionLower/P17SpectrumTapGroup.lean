import ProximityPrize.SubmissionLower.P17SpectrumGroup
import ProximityPrize.SubmissionLower.P17Slateord9_17Group
import ProximityPrize.SubmissionLower.P17CreditWidthGroup
import ProximityPrize.SubmissionLower.P17CreditClearGroup

section PartP16SpectrumTap
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact.Spectrum
open Finset JointSeed Koala73.Geometry Koala73.Geometry.HalyardP16 Koala73.PinePivot16
open scoped Classical

open Koala73.Loom Layers Raw Census Bevel Bevel.Flat Biv MvPolynomial Module
open scoped Pointwise
variable {k : Type} [Field k] {a b d e g i j l m n p q r s t u w y z v L M A U δ : ℕ}
  {F G H Q R : Form k} {α β : k} {T : Fare}

def tap (T : Fare) (b u a w y l i j p q M r δ : ℕ) :=
  let z := Bevel.Flat.localTrim b u a w y i
  let v := z+l-(b+u)
  decide (b+u≤l+z ∧ easy a w z i ∧ easy (a-b) (w-u) v (i-j) ∧
    p*(costFast a w i + fastLine (a-b) (w-u) v (i-j)) + q*T.due (M-r*j) ≤
    δ + p*(costFast (a-b) (w-u) (i-j) + fastLine a w z i))

def control (T : Fare) (b u a w y l m e p q M r δ : ℕ) :=
  decide (b≤a ∧ u≤w ∧ l≤a+w-y) && hotTest (a-b) (w-u) m &&
  Flat.check (fun j => tap T b u a w y l (m-e*j) j p q M r δ) (b+u+1)

theorem fast_bulk (hi : easy a w z i) :
    costFast a w i = Bevel.bill a w w w (a+w-z) i + fastLine a w z i := by
  have ha := hi.1
  rw [←cost_fast (by omega : w≤a),←full_bulk (by omega : w≤2*w+1) le_rfl]
  exact (plain_of hi).exact

theorem tap_ok (h : tap T b u a w y l i j p q M r δ=true) (hd : b≤a) (ht : u≤w) (hm : l≤a+w-y) :
    p*Bevel.bill a w w w (localCap b u a w y i) i + q*T.due (M-r*j) ≤
    δ+p*Bevel.bill (a-b) (w-u) (w-u) (w-u) (localCap b u a w y i - l) (i-j) := by
  simp only [tap,decide_eq_true_eq] at h
  obtain ⟨hl,ha,hb,h⟩ := h
  rw [fast_bulk ha,fast_bulk hb] at h
  have hw := hb.1
  have hw' := ha.1
  have hy := ha.2.1
  have hv := hb.2.1
  unfold localCap
  rw [show a+w-Bevel.Flat.localTrim b u a w y i-l =
      a-b+(w-u)-(Bevel.Flat.localTrim b u a w y i+l-(b+u)) by omega]
  simp only [mul_add] at h
  omega

theorem local_bound [CharP k 2130706433] (hH : H ∈ frame k b u u u l)
    (h : control T b u a w y l m e p q M r δ=true)
    (hp : Precision α β H j) (hj : j≤b+u) (d n : ℕ) :
    p*finrank k ((stock k a w w w (a+w-y) d n).map
      (modTestC H α β (a-b) (w-u) (w-u) (w-u)
        (localCap b u a w y (m-e*j)-l) (m-e*j))) + q*T.due (M-r*j) ≤ δ := by
  simp only [control,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hb,hu,hl⟩,ht⟩,hs⟩ := h
  obtain ⟨t,ht,hB⟩ := hotTest_sound ht
  have hs' : tap T b u a w y l (m-e*j) j p q M r δ=true :=
    Flat.checked (p:=fun j => tap T b u a w y l (m-e*j) j p q M r δ) hs (Nat.lt_succ_of_le hj)
  have he := tap_ok (T:=T) (i:=m-e*j) (j:=j) (y:=y) (p:=p) (q:=q) (M:=M) (r:=r) hs' hb hu hl
  have hc : a+w-y ≤ localCap b u a w y (m-e*j) :=
    Nat.sub_le_sub_left (min_le_left ..) _
  have hl' : stock k a w w w (a+w-y) d n ≤
      frame k a w w w (localCap b u a w y (m-e*j)) := by
    intro P hP
    obtain ⟨h0,h1,h2,h3,h4⟩ := joint_box.mp (stock_le hP)
    exact joint_box.mpr ⟨h0,h1,h2,h3,h4.trans hc⟩
  have hx := modTest_boundC hH hb hu hu hu (hl.trans hc) hp hB
    (show m-e*j-j ≤ t by omega) _ hl'
  have hu' := (Nat.add_le_add_right (Nat.mul_le_mul_left p hx) (q*T.due (M-r*j))).trans he
  rw [mul_add,add_right_comm] at hu'
  exact Nat.le_of_add_le_add_right hu'

end Pine71.Contact.Spectrum
end
end PartP16SpectrumTap

section PartP16SpectrumCover
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact.Spectrum
open Finset JointSeed Koala73.Geometry Koala73.Geometry.HalyardP16 Koala73.PinePivot16
open scoped Classical

open Koala73.Loom Layers Raw Census Bevel Bevel.Flat Biv MvPolynomial Module
open scoped Pointwise
variable {k : Type} [Field k] {a b d e g i j l m n p q r s t u w y z v L M A U δ : ℕ}
  {F G H Q R : Form k} {α β : k} {T : Fare}

def Gain (T : Fare) (d L b u a w y l m e p q M r δ : ℕ) :=
  let n := limitAt d L m e
  262144*δ + p*volume (a-b) (w-u) (w-u) (w-u) (a+w-y-l) d (n-L) + q*(d*T.degree) <
    p*volume a w w w (a+w-y) d n + q*((M*178305-r*L)*T.count)

variable {ι : Type} [Fintype ι] {pin msg : ι → k} {μ : ι → ℕ}
theorem cover [CharP k 2130706433]
    (hv : Valid A U T) (hM : M ≤ 219)
    (hh : Raw.Atom R H) (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hc : Fintype.card ι=262144)
    (hm : control T H.totalDegree (Raw.index H) a w y (topSlope H) m e p q M r δ=true)
    (hg : Gain T d (altitude d H) H.totalDegree (Raw.index H) a w y (topSlope H) m e p q M r δ) :
    (∃ F ∈ physical k a w w d (limitAt d (altitude d H) m e),
      ¬ H ∣ F ∧ congruent pin msg (fun i => m-e*μ i) H F) ∨
    (∃ F ∈ physical k A U U d (M*178305-r*altitude d H),F ≠ 0 ∧
      ∀ i,lineX (pin i)^(M-r*μ i) ∣ tube (pin i) (msg i) F) := by
  let n := limitAt d (altitude d H) m e
  let rc := ∑ i,T.due (M-r*μ i)
  by_cases hx : rc + d*T.degree < (M*178305-r*altitude d H)*T.count
  · exact Or.inr (hv (r:=fun i => M-r*μ i) (fun i => by omega) hx)
  left
  have hf : H ∈ frame k H.totalDegree (Raw.index H) (Raw.index H) (Raw.index H) (topSlope H) :=
    joint_box.mpr ⟨le_rfl,le_rfl,(index_caps H).1,(index_caps H).2,le_rfl⟩
  have h₀ : p*volume a w w w (a+w-y) d n + q*rc ≤
      262144*δ + p*finrank k (reserveC pin msg (fun i => m-e*μ i) H a w w w (a+w-y) d n) := by
    let f (i : ι) := modTestC H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H) (w-Raw.index H) (localCap H.totalDegree (Raw.index H) a w y (m-e*μ i)-topSlope H) (m-e*μ i)
    let Target (i : ι) := Image (pin i) (m-e*μ i) ⧸ shadowC H (pin i) (msg i)
      (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H) (w-Raw.index H) (localCap H.totalDegree (Raw.index H) a w y (m-e*μ i)-topSlope H) (m-e*μ i)
    let _ : ∀ i,AddCommGroup (Target i) := fun i => by unfold Target;infer_instance
    let _ : ∀ i,Module k (Target i) := fun i => by unfold Target;infer_instance
    have ht := simultaneous (V:=stock k a w w w (a+w-y) d n)
      (W:=reserveC pin msg (fun i => m-e*μ i) H a w w w (a+w-y) d n) (P:=Target) f (by
        intro F hF hh
        refine in_reserveC.mpr ⟨hF,fun i => ?_⟩
        obtain ⟨G,_,hg⟩ := modTest_zeroC.mp (hh i)
        exact ⟨G,hg⟩)
    rw [stock_dim] at ht

    have hb := Nat.add_le_add_right (Nat.mul_le_mul_left p ht) (q*rc)
    rw [mul_add,add_right_comm] at hb
    refine hb.trans (Nat.add_le_add_right ?_ _)
    unfold rc
    rw [mul_sum,mul_sum,←sum_add_distrib,←hc,←card_univ,←smul_eq_mul,←sum_const]
    exact sum_le_sum fun i _ => local_bound hf hm (hp i) (contact_bound hh (hp i).divides) d n
  by_contra! h
  have he : reserveC pin msg (fun i => m-e*μ i) H a w w w (a+w-y) d n ≤
      multipleC H a w w w (a+w-y) (Raw.index H) (Raw.index H) (topSlope H) d n := by
    intro F hF
    obtain ⟨hs,hu⟩ := in_reserveC.mp hF
    apply factor_physicalC (.inr le_rfl) (.inr le_rfl) (.inl rfl) hs
    by_contra hn
    exact h F (stock_full hs) hn hu
  have h₁ := (Submodule.finrank_mono (R:=k) (M:=Form k) he).trans (multiple_dimC ..)

  have h₂ := Nat.add_le_add_left (Nat.mul_le_mul_left p h₁) (262144*δ)
  have h₃ := Nat.mul_le_mul_left q (le_of_not_gt hx)
  rw [mul_add] at h₃
  have h₄ := h₀.trans h₂
  unfold Gain at hg
  dsimp only at hg
  unfold n at h₄
  omega

end Pine71.Contact.Spectrum
end
end PartP16SpectrumCover

section PartP16SpectrumPass
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact.Spectrum
open Finset JointSeed Koala73.Geometry Koala73.Geometry.HalyardP16 Koala73.PinePivot16
open scoped Classical

open Koala73.Loom Layers Raw Census Bevel Bevel.Flat Biv MvPolynomial Module
open scoped Pointwise
variable {k : Type} [Field k] {a b d e g i j l m n p q r s t u w y z v L M A U δ : ℕ}
  {F G H Q R : Form k} {α β : k} {T : Fare}

def surplus (T : Fare) (d L b u a w y l m e p q M r : ℕ) :=
  let n := limitAt d L m e
  let t := a+w-y
  p*(n*valueCount a w w w t + d*valueDegree (a-b) (w-u) (w-u) (w-u) (t-l))
    + q*((M*178305-r*L)*T.count) -
  (p*((n-L)*valueCount (a-b) (w-u) (w-u) (w-u) (t-l) + d*valueDegree a w w w t)
    + q*(d*T.degree))

theorem surplus_ok (ha : d*a≤limitAt d L m e) (hb : d*(a-b)≤limitAt d L m e-L)
    (hc : easy a w (a+w-(a+w-y)) 0)
    (hd : easy (a-b) (w-u) (a-b+(w-u)-(a+w-y-l)) 0)
    (hs : 262144*δ < surplus T d L b u a w y l m e p q M r) :
    Gain T d L b u a w y l m e p q M r δ := by
  have hh := congrArg (fun z => p*z) (column_identity ha hc)
  have he := congrArg (fun z => p*z) (column_identity hb hd)
  simp only [mul_add] at hh he
  simp only [surplus,mul_add] at hs
  unfold Gain
  dsimp only
  omega

theorem interpolate (h₁ : Gain T d i b u a w y l m e p q M r δ)
    (h₂ : Gain T d n b u a w y l m e p q M r δ) (h₃ : Biv.allowed d n m e)
    (hf : r*n≤M*178305) (hd : d*a≤limitAt d n m e) (hi : i≤j) (hl : j≤n) :
    Gain T d j b u a w y l m e p q M r δ := by
  obtain ⟨v,s,hr,hg⟩ := weights hi hl
  have ha := h₃.mono (hi.trans hl)
  have hb := h₃.mono hl
  have hx := hg.limits (OnLine.fixed v s d) ha hb h₃
  have he := hx.sub hg ha.limit hb.limit h₃.limit
  have hy := (OnLine.fixed v s _).sub (hg.scale r)
    ((Nat.mul_le_mul_left r (hi.trans hl)).trans hf) ((Nat.mul_le_mul_left r hl).trans hf) hf
  have ht {k : ℕ} (hk : k≤n) : d*a≤limitAt d k m e :=
    hd.trans (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
      (Nat.add_le_add_right hk _) _)) _)
  have hc := (((OnLine.fixed v s (262144*δ)).below.add
    ((he.volume_hi (a-b) (w-u) (a+w-y-l) d).mul p)).add
    (OnLine.fixed v s (q*(d*T.degree))).below)
  have hr' := hx.volume_eq (w:=w) (a+w-y) (ht (hi.trans hl)) (ht hl) hd
  have hh := (hr'.scale p).add ((hy.right T.count).scale q)
  exact hc.strict hh hr h₁ h₂

structure Pass where
  last : ℕ
  a : ℕ
  w : ℕ
  m : ℕ
  e : ℕ
  M : ℕ
  r : ℕ
  q : ℕ
  y : ℕ

def unit := 1000000
def test (T : Fare) (b u n i l : ℕ) (x : Pass) :=
  let d := 132140
  let v := min (surplus T d i b u x.a x.w x.y l x.m x.e unit x.q x.M x.r)
    (surplus T d x.last b u x.a x.w x.y l x.m x.e unit x.q x.M x.r)
  decide (x.e*(x.last+46165)+x.last ≤ x.m*178305 ∧ 0<x.r ∧
    x.r*x.last ≤ x.M*178305 ∧ x.M≤219 ∧ (Tests.Below b u (x.a+b) (x.w+u) n ∨ Tight 132140 b u n x.a x.w x.m) ∧
    d*x.a≤limitAt d x.last x.m x.e ∧
    d*(x.a-b)≤limitAt d x.last x.m x.e-x.last ∧
    easy x.a x.w (x.a+x.w-(x.a+x.w-x.y)) 0 ∧
    easy (x.a-b) (x.w-u) (x.a-b+(x.w-u)-(x.a+x.w-x.y-l)) 0 ∧ 0<v) &&
  control T b u x.a x.w x.y l x.m x.e unit x.q x.M x.r ((v-1)/262144)

def Usable (T : Fare) (b u n L l : ℕ) :=
  ∃ a w y m e M r p q δ, 0<r ∧
    control T b u a w y l m e p q M r δ=true ∧
    Gain T 132140 L b u a w y l m e p q M r δ ∧
    (Tests.Below b u (a+b) (w+u) n ∨ Tight 132140 b u n a w m) ∧ M≤219

theorem test_ok {x : Pass} (h : test T b u n i l x = true) (hi : i≤j) (hl : j≤x.last) :
    Usable T b u n j l := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨he,hr,hM,ht,hb,ha,hd,hf,hg,hv⟩,hm⟩ := h
  have hs : allowed 132140 x.last x.m x.e :=
    ⟨by decide,by rwa [show x.last+178305-132140=x.last+46165 by omega]⟩
  have hm' := hs.mono (hi.trans hl)
  have ha' : limitAt 132140 x.last x.m x.e ≤ limitAt 132140 i x.m x.e :=
    Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
      (Nat.add_le_add_right (hi.trans hl) _) _)) _
  have aux {x : ℕ} (h : 0 < x) : 262144*((x-1)/262144)<x := by omega
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp (aux hv)
  exact ⟨_,_,_,_,_,_,_,_,_,_,hr,hm,
    interpolate (surplus_ok (ha.trans ha') (hd.trans ((Nat.sub_le_sub_right ha' _).trans (Nat.sub_le_sub_left (hi.trans hl) _))) hf hg h₁)
      (surplus_ok ha hd hf hg h₂) hs hM ha hi hl,hb,ht⟩

end Pine71.Contact.Spectrum
end
end PartP16SpectrumPass

section PartP16SpectrumRaw
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact.Spectrum
open Finset JointSeed Koala73.Geometry Koala73.Geometry.HalyardP16 Koala73.PinePivot16
open scoped Classical

open Koala73.Loom Layers Raw Census Bevel Bevel.Flat Biv MvPolynomial Module
open scoped Pointwise
variable {k : Type} [Field k] {a b d e g i j l m n p q r s t u w y z v L M A U δ : ℕ}
  {F G H Q R : Form k} {α β : k} {T : Fare}

def Straight (T : Fare) (d L b u a w m e M r p q δ : ℕ) :=
  let n := limitAt d L m e
  262144*δ + p*columns (a-b) (w-u) (w-u) d (n-L) + q*(d*T.degree) <
    p*columns a w w d n + q*((M*178305-r*L)*T.count)
structure Meter (T : Fare) (b u a w m e M r p q δ : ℕ) : Prop where
  degree : b≤a
  width : u≤w
  enough : ∃ n,m≤n ∧ Balanced (a-b) (w-u) n
  tariff : ∀ j≤b+u, p*shortCost a w (m-e*j)+q*T.due (M-r*j)
    ≤ δ+p*shortCost (a-b) (w-u) (m-(e+1)*j)

variable {ι : Type} [Fintype ι] {pin msg : ι → k}
theorem Meter.cover [CharP k 2130706433] {μ : ι → ℕ} (ht : Valid A U T) (hM : M ≤ 219)
    (h : Meter T H.totalDegree (Raw.index H) a w m e M r p q δ)
    (hh : Atom R H) (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hc : Fintype.card ι=262144)
    (hg : Straight T d (altitude d H) H.totalDegree (Raw.index H) a w m e M r p q δ) :
    (∃ F ∈ physical k a w w d (limitAt d (altitude d H) m e),
      ¬ H ∣ F ∧ congruent pin msg (fun i => m-e*μ i) H F) ∨
    (∃ F ∈ physical k A U U d (M*178305-r*altitude d H),F ≠ 0 ∧
      ∀ i,lineX (pin i)^(M-r*μ i) ∣ tube (pin i) (msg i) F) := by
  let n := limitAt d (altitude d H) m e
  let rankCost (i : ι) := leftRank H a w d n (m-e*μ i) (pin i) (msg i)
  let rightCost (i : ι) := T.due (M-r*μ i)
  have hb : p*(∑ i,rankCost i)+q*(∑ i,rightCost i) ≤ 262144*δ := by
    rw [mul_sum,mul_sum,←sum_add_distrib,←hc,←card_univ,←smul_eq_mul,←sum_const]
    refine sum_le_sum fun i _ => ?_
    obtain ⟨t,ht,hbal⟩ := h.enough
    have hr := modTest_bound (H:=H) (full_box.mpr ⟨le_rfl,le_rfl⟩)
      h.degree h.width (hp i) hbal (show m-e*μ i-μ i ≤ t by omega)
      (physical k a w w d n) phys_le
    have hl := h.tariff _ (contact_bound hh (hp i).divides)
    rw [Nat.succ_mul,←Nat.sub_sub] at hl
    have hx := (Nat.add_le_add_right (Nat.mul_le_mul_left p hr) (q*rightCost i)).trans hl
    rw [mul_add,add_right_comm] at hx
    exact Nat.le_of_add_le_add_right hx

  by_cases he : (∑ i,rightCost i) + d*T.degree < (M*178305-r*altitude d H)*T.count
  · exact Or.inr (ht (r:=fun i => M-r*μ i) (fun i => by omega) he)
  left
  apply split_pick (r₀:=fun i => m-e*μ i)
  by_contra! hn
  have ha := Nat.mul_le_mul_left p hn
  have hc := Nat.mul_le_mul_left q (le_of_not_gt he)
  rw [mul_add] at ha hc
  unfold Straight at hg
  dsimp only at hg
  unfold rankCost n at hb
  omega

def side (T : Fare) (d L b u a w m e M r p q δ : ℕ) :=
  let n := limitAt d L m e
  262144*δ+p*columns (a-b) (w-u) (w-u) d (n-L)
    +p*(d*degBox a w)+q*(d*T.degree)
    < p*(n*sizeBox a w)+q*((M*178305-r*L)*T.count)

theorem side_ok (hx : side T d L b u a w m e M r p q δ) :
    Straight T d L b u a w m e M r p q δ := by
  have he := Nat.mul_le_mul_left p (linear_lower a w d (limitAt d L m e))
  rw [mul_add] at he
  simp only [Straight,side] at *
  omega

variable {r₁ : ℕ}
theorem sides_ok (h₁ : side T d i b u a w m e M r₁ p q δ)
    (h₂ : side T d l b u a w m e M r₁ p q δ) (h₃ : Biv.allowed d l m e)
    (hf : r₁*l≤M*178305) (hi : i≤j) (hl : j≤l) :
    Straight T d j b u a w m e M r₁ p q δ := by
  obtain ⟨r,s,hr,hg⟩ := weights hi hl
  have ha := h₃.mono (hi.trans hl)
  have hb := h₃.mono hl
  have hx := hg.limits (OnLine.fixed r s d) ha hb h₃
  have he := hx.sub hg ha.limit hb.limit h₃.limit
  have hy := (OnLine.fixed r s _).sub (hg.scale r₁)
    ((Nat.mul_le_mul_left r₁ (hi.trans hl)).trans hf) ((Nat.mul_le_mul_left r₁ hl).trans hf) hf
  have hc := ((((OnLine.fixed r s (262144*δ)).below.add
    ((he.columns (a-b) (w-u) d).mul p)).add
    (OnLine.fixed r s (p*(d*degBox a w))).below).add
    (OnLine.fixed r s (q*(d*T.degree))).below)
  have hd := ((hx.right (sizeBox a w)).scale p).add ((hy.right (T.count)).scale q)
  exact side_ok (hc.strict hd hr h₁ h₂)

def endTest (T : Fare) (d L b u a w m e M r₁ p q δ : ℕ) :=
  let n := limitAt d L m e
  decide (0<d ∧ w≤a ∧ w-u≤a-b ∧ d*(w-u)≤n-L ∧
    262144*δ+p*columnsFast (a-b) (w-u) d (n-L)
      +p*(d*degFast a w)+q*(d*T.degree)
      < p*(n*massFast a w)+q*((M*178305-r₁*L)*T.count))

theorem end_ok (h₀ : endTest T d L b u a w m e M r₁ p q δ=true) :
    side T d L b u a w m e M r₁ p q δ := by
  simp only [endTest,decide_eq_true_eq] at h₀
  obtain ⟨hd,ha,ht,hw,he⟩ := h₀
  unfold side
  dsimp only
  rw [columns_fast hd ht hw,deg_fast ha,mass_fast ha]
  exact he

def direct (T : Fare) (b u a w m e M r₁ p q δ : ℕ) :=
  decide (b≤a ∧ u≤w ∧ w≤a ∧ w-u≤a-b) &&
    hot (a-b) (w-u) m &&
    Tests.check (fun j => decide (p*costFast a w (m-e*j)+q*T.due (M-r₁*j) ≤
      δ+p*costFast (a-b) (w-u) (m-(e+1)*j))) (b+u+1)

theorem direct_ok (h : direct T b u a w m e M r₁ p q δ=true) :
    Meter T b u a w m e M r₁ p q δ := by
  simp only [direct,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hb,hu,hw,ht⟩,hg⟩,hj⟩ := h
  refine ⟨hb,hu,hot_sound ht hg,fun j h => ?_⟩
  unfold shortCost
  rw [cost_fast hw,cost_fast ht]
  exact of_decide_eq_true (Tests.checked hj (Nat.lt_succ_of_le h))

def Fast (T : Fare) (L b u n : ℕ) :=
  ∃ a w m e M r p q δ, 0<r ∧ Meter T b u a w m e M r p q δ ∧
    Straight T 132140 L b u a w m e M r p q δ ∧ (Tests.Below b u (a+b) (w+u) n ∨ Tight 132140 b u n a w m) ∧ M≤219

def quick (T : Fare) (b u n i : ℕ) (x : TwinStep) :=
  let d := 132140
  let a := x.degree
  let w := x.width
  let m := x.depth
  let e := x.charge
  let j := x.high
  let M := x.cover
  let r₁ := x.copies
  let p := x.first
  let q := x.second
  let δ := x.bill
  decide (e*(j+178305-d)+j ≤ m*178305 ∧ 0<r₁ ∧ r₁*j≤M*178305 ∧ M≤219 ∧
    (Tests.Below b u (a+b) (w+u) n ∨ Tight 132140 b u n a w m)) &&
    endTest T d i b u a w m e M r₁ p q δ &&
    endTest T d j b u a w m e M r₁ p q δ && direct T b u a w m e M r₁ p q δ

theorem quick_ok {x : TwinStep} (h : quick T b u n i x=true)
    (hi : i≤L) (hl : L≤x.high) : Fast T L b u n := by
  simp only [quick,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨he,hr,hf,hm,hb⟩,h₁⟩,h₂⟩,hc⟩ := h
  exact ⟨_,_,_,_,_,_,_,_,_,hr,direct_ok hc,
    sides_ok (end_ok h₁) (end_ok h₂) ⟨by decide,he⟩ hf hi hl,hb,hm⟩

def rapid (T : Fare) (b u n j : ℕ) : ℕ → List TwinStep → Bool
  | i,[] => decide (j < i)
  | i,x::xs => quick T b u n i x && rapid T b u n j (x.high+1) xs

theorem rapid_ok {xs : List TwinStep} (h : rapid T b u n j i xs=true)
    (hi : i≤L) (hl : L≤j) : Fast T L b u n := by
  induction xs generalizing i with
  | nil =>
    rw [rapid,decide_eq_true_eq] at h
    omega
  | cons x xs ih =>
    rw [rapid,Bool.and_eq_true] at h
    by_cases hx : L≤x.high
    · exact quick_ok h.1 hi hx
    exact ih h.2 (by omega)


end Pine71.Contact.Spectrum
end
end PartP16SpectrumRaw

section PartP16SpectrumPlan
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact.Spectrum
open Finset JointSeed Koala73.Geometry Koala73.Geometry.HalyardP16 Koala73.PinePivot16
open scoped Classical

open Koala73.Loom Layers Raw Census Bevel Bevel.Flat Biv MvPolynomial Module
open scoped Pointwise
variable {k : Type} [Field k] {a b d e g i j l m n p q r s t u w y z v L M A U δ : ℕ}
  {F G H Q R : Form k} {α β : k} {T : Fare}

def Zone (b u n A U i j g v : ℕ) :=
  ∀ L l, i ≤ L → L ≤ j → b+g ≤ l → l ≤ b+v →
    (∃ T, Valid A U T ∧ Usable T b u n L l) ∨ (∃ T, Valid A U T ∧ Fast T L b u n) ∨ TwinUsable L b u n A U

def checkRun (T : Fare) (b u n j g v : ℕ) : ℕ → List Pass → Bool
  | i,[] => decide (j < i)
  | i,x::xs =>
    Flat.check (fun k => test T b u n i (b+g+k) x) (v+1-g) &&
      checkRun T b u n j g v (x.last+1) xs

theorem zone {xs : List Pass} (hf : Valid A U T)
    (h : checkRun T b u n j g v i xs = true) : Zone b u n A U i j g v := by
  intro L l hi hj hg hv
  induction xs generalizing i with
  | nil =>
    rw [checkRun,decide_eq_true_eq] at h
    omega
  | cons x xs ih =>
    rw [checkRun,Bool.and_eq_true] at h
    by_cases hx : L ≤ x.last
    · have h₀ := Flat.checked h.1 (show l-(b+g)<v+1-g by omega)
      rw [show b+g+(l-(b+g))=l by omega] at h₀
      exact Or.inl ⟨T,hf,test_ok h₀ hi hx⟩
    exact ih h.2 (by omega)

theorem tail {xs : List TwinStep}
    (h : twinSchedule b u n A U i xs = true) :
    Zone b u n A U i ((b+u)*178305) g v := by
  intro L l hi hj _ _
  exact Or.inr (Or.inr (twinSchedule.sound h hi hj))

theorem fastZone {xs : List TwinStep} (hf : Valid A U T)
    (h : rapid T b u n j i xs = true) : Zone b u n A U i j g v := by
  intro L l hi hj _ _
  exact Or.inr (Or.inl ⟨T,hf,rapid_ok h hi hj⟩)

theorem join {z : ℕ} (h : Zone b u n A U i z g v)
    (h' : Zone b u n A U (z+1) j g v) : Zone b u n A U i j g v := by
  intro L l hi hj hg hv
  by_cases hx : L ≤ z
  · exact h L l hi hx hg hv
  exact h' L l (by omega) hj hg hv

theorem sides {z : ℕ} (h : Zone b u n A U i j g z)
    (h' : Zone b u n A U i j (z+1) v) : Zone b u n A U i j g v := by
  intro L l hi hj hg hv
  by_cases hx : l ≤ b+z
  · exact h L l hi hj hg hx
  exact h' L l hi hj (by omega) hv

variable {ι : Type} [Fintype ι] {pin msg : ι → k} {μ : ι → ℕ}

theorem Zone.obtainPair [CharP k 2130706433]
    (s : Zone H.totalDegree (Raw.index H) n A U i j 0 (Raw.index H))
    (hh : Raw.Atom R H) (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hc : Fintype.card ι=262144)
    (lo : i ≤ altitude 132140 H) (hi : altitude 132140 H ≤ j) :
    ∃ a w m e M r, 0<r ∧ (Tests.Below H.totalDegree (Raw.index H) (a+H.totalDegree)
      (w+Raw.index H) n ∨ Tight 132140 H.totalDegree (Raw.index H) n a w m) ∧ M≤219 ∧
      ((∃ F ∈ physical k a w w 132140 (limitAt 132140 (altitude 132140 H) m e),
        ¬ H ∣ F ∧ congruent pin msg (fun i => m-e*μ i) H F) ∨
      (∃ F ∈ physical k A U U 132140 (M*178305-r*altitude 132140 H),F ≠ 0 ∧
        ∀ i,lineX (pin i)^(M-r*μ i) ∣ tube (pin i) (msg i) F)) := by
  obtain ⟨hl,hu⟩ := slope_range H
  rcases s _ _ lo hi hl hu with
    ⟨T,ht,a,w,y,m,e,M,r,p,q,δ,hr,hm,hg,hb,hM⟩|
    ⟨T,ht,a,w,m,e,M,r,p,q,δ,hr,hm,hg,hb,hM⟩|⟨a,w,m,e,M,r,p,q,δ,hr,hm,hg,hb,hM⟩
  · exact ⟨a,w,m,e,M,r,hr,hb,hM,cover ht hM hh hp hc hm hg⟩
  · exact ⟨a,w,m,e,M,r,hr,hb,hM,hm.cover ht hM hh hp hc hg⟩
  · exact ⟨a,w,m,e,M,r,hr,Or.inl hb,hM,hm.cover hh hp hc hg⟩

open ProximityPrize.Benchmark Koala73.Protocol
local notation "Coord" => Fin 4

theorem removeHigh {ι : Type} {pin msg : ι → k} [CharP k 2130706433] (hH : Atom R H) (hh : (H.totalDegree+Raw.index H)*178305 ≤ altitude d H)
    (hf : F ≠ 0) (ha : altitude d F < m*178305) (hp : accepts pin msg m F)
    (hb : F ∈ Contact.box k a w w) :
    ∃ G ∈ Contact.box k a w w,¬H ∣ G ∧ ∃ n,n≤m ∧ altitude d G < n*178305 ∧ accepts pin msg n G := by
  suffices ∀ q,∀ F ∈ Contact.box k a w w,F.totalDegree < q → F ≠ 0 →
      ∀ m,altitude d F < m*178305 → accepts pin msg m F →
      ∃ G ∈ Contact.box k a w w,¬H ∣ G ∧ ∃ n,n≤m ∧ altitude d G < n*178305 ∧ accepts pin msg n G from
    this (F.totalDegree+1) F hb (Nat.lt_succ_self _) hf m ha hp
  intro q
  induction q with
  | zero => exact fun _ _ h => False.elim (Nat.not_lt_zero _ h)
  | succ q ih =>
    intro F hb hq hf m ha hp
    by_cases he : H ∣ F
    · obtain ⟨G,rfl⟩ := he
      have hn := right_ne_zero_of_mul hf
      have hr := hH.prime.ne_zero
      rw [full_box,totalDegree_mul_of_isDomain hr hn,index_mul hr hn] at hb
      rw [totalDegree_mul_of_isDomain hr hn] at hq
      rw [altitude_mul hr hn] at ha
      have hd := hH.degree_pos
      obtain ⟨G₁,hZ,hz,ℓ,hℓ,hℓ',hacc⟩ := ih G (full_box.mpr ⟨by omega,by omega⟩) (by omega) hn
        (m-(H.totalDegree+Raw.index H)) (by rw [Nat.sub_mul];omega) (by
          intro i
          obtain ⟨j,hj⟩ := precision_exists hH (pin i) (msg i)
          exact (pow_dvd_pow _ (Nat.sub_le_sub_left (contact_bound hH hj.divides) _)).trans
            (hj.cancel.mp (hp i)))
      exact ⟨G₁,hZ,hz,ℓ,hℓ.trans (Nat.sub_le ..),hℓ',hacc⟩
    exact ⟨F,hb,he,m,le_rfl,ha,hp⟩

theorem plan (red : A+b≤295 ∧ U+u≤128) (tall : Tight 132140 b u n 295 128 219)
    (s : Zone b u n A U (132140*b) ((b+u)*178305) 0 u) :
    TwinPlan b u n A U := by
  constructor
  intro k _ E _ _ _ _ _ _ fam ρ R H hb hu src h fit
  subst b u
  by_cases ht : (H.totalDegree+Raw.index H)*178305 ≤ altitude 132140 H
  · exfalso
    obtain ⟨P₀,hs,h₀⟩ := new_seed ρ fam
    obtain ⟨G,hb,hn,t,hℓ,hg,ha⟩ := removeHigh h.toAtom ht hs.ne hs.height h₀
      (full_box.mpr ⟨hs.degree,hs.order⟩)
    obtain ⟨table⟩ := src.table
    apply tight_section h table src.seed hb hn _ (hg.trans_le (Nat.mul_le_mul_right _ hℓ)) tall
    intro z hz h₁ _
    obtain ⟨s,hc,hs⟩ := chosen ρ fam hz
    apply read_congruent (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (fit z hz))
      hs (μ:=fun _ => t) (H:=H) _ h₁
    · rw [sum_const,smul_eq_mul,hc,mul_comm]
      exact hg
    exact fun i => ⟨0,by rw [mul_zero,sub_zero];exact ha i⟩
  choose μ hμ using fun i => precision_exists h.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨a,w,m,e,M,r,hr,hb,hM,hs⟩ :=
    s.obtainPair h.toAtom hμ IRSProfile.card_index (altitude_degree _ h.prime.ne_zero) (le_of_not_ge ht)
  rcases hs with
    ⟨F,hF,hn,he⟩|⟨F,hF,h0,hg⟩
  · exfalso
    obtain ⟨table⟩ := src.table
    have hf : F ≠ 0 := fun h => hn (h ▸ dvd_zero H)
    obtain ⟨x,hx⟩ := support_nonempty.mpr hf
    have hp := (Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
    obtain ⟨hb₀,hh⟩ := (physical_iff hp).mp hF
    rcases hb with hb | hb
    · refine hb.sound.not_ge (regular_section h table.toSetup hb₀ hn ?_).le
      intro z hz h₁ h₂
      obtain ⟨s,hc,hs⟩ := chosen ρ fam hz
      exact regular_vanish (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (fit z hz))
        hs hc hμ he h₁ h₂ hh
    refine tight_section h table src.seed hb₀ hn ?_ (hh.trans_le (Nat.sub_le ..)) hb
    intro z hz h₁ h₂
    obtain ⟨s,hc,hs⟩ := chosen ρ fam hz
    exact regular_vanish (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (fit z hz))
      hs hc hμ he h₁ h₂ hh
  obtain ⟨x,hx⟩ := support_nonempty.mpr h0
  have hp := (Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
  obtain ⟨ha,hh⟩ := (physical_iff hp).mp hF
  obtain ⟨ht,hu⟩ := full_box.mp ha
  have hH := h.prime.ne_zero
  have hx (j : ℕ) : altitude 132140 (H^j*F) = j*altitude 132140 H + altitude 132140 F := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',mul_assoc,altitude_mul hH (mul_ne_zero (pow_ne_zero _ hH) h0),
        ih, Nat.succ_mul]
      omega
  have hf : altitude 132140 (H^r*F) < M*178305 := by
    rw [hx]
    omega
  have hk : altitude 132140 (H*F) < M*178305 := by
    rw [altitude_mul hH h0]
    have := Nat.mul_le_mul_right (altitude 132140 H) (show 1≤r from hr)
    omega
  have had : accepts (grid ρ) (word ρ fam) M (H^r*F) := by
    intro i
    rw [map_mul,map_pow]
    refine (pow_dvd_pow _ (show M≤μ i*r+(M-r*μ i) by rw [mul_comm (μ i)]; omega)).trans ?_
    rw [pow_add,pow_mul]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd (hμ i).divides r) (hg i)
  refine regular_tail src.seed h.toAtom h0 ht hu
    (by have := red.1;omega) (by have := red.2;omega)
    (lt_of_lt_of_le hk (Nat.mul_le_mul_right _ hM)) ?_
  intro z hz
  have hv : eval ((fieldJet E ρ fam) z) ((MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)) (H^r*F)) = 0 := by
    rw [←aeval_eq_eval,←thick_one]
    exact sample_order (j:=0) (g:=46165) hz (fit z hz) (by decide)
      (by rw [mul_zero,add_zero];exact hf) had
  rw [map_mul,map_pow,eval_mul,eval_pow] at hv
  rw [map_mul,eval_mul]
  rcases mul_eq_zero.mp hv with h|h
  · rw [eq_zero_of_pow_eq_zero h,zero_mul]
  · rw [h,mul_zero]



end Pine71.Contact.Spectrum
end
end PartP16SpectrumPlan

section PartP16FenceSpan
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Credits
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Layers Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {E : Type} [Field E] {b u i j m n a w q r t z l v : ℕ}
  {F G D : MvPolynomial Coord E} {f : Family} {y : K → Coord → E}
open Raw Tests Contact
variable {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP E 2130706433] [Infinite E]
  {R H : MvPolynomial Coord (Polynomial k)} {ls : List Line} {L : Line}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)


variable {P Q : MvPolynomial Coord (Polynomial k)}
local notation "ix" => Raw.index

variable {ρ : K →+* k} [CharP k 2130706433]
local notation "jets" => fieldJet E ρ f

variable {W V : Trial} {A U B J p d e x : ℕ}

def Span (b u p n : ℕ) : Prop :=
  ∀ {k : Type} [Field k] {E : Type} [Field E] [Algebra (Polynomial k) E]
    [IsFractionRing (Polynomial k) E] [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
    {f : Family} {ρ : K →+* k} {R H : Form k},
    Source ρ f R E → H.totalDegree=b → Raw.index H=u →
    Rich f (fieldJet E ρ f) R H p → (hits f (fieldJet E ρ f) H).card ≤ n → False

def Summit (b u p : ℕ) := Span b u p target

theorem Span.join (s : Span b u p n) (t : Span b u x m) (hx : x ≤ n) : Span b u p m := by
  intro k _ E _ _ _ _ _ _ f ρ R H src hb hu h hm
  by_cases hn : (hits f (fieldJet E ρ f) H).card ≤ n
  · exact s src hb hu h hn
  exact t src hb hu ⟨h.toAtom,h.full,hx.trans_lt (lt_of_not_ge hn)⟩ hm

theorem Summit.use (s : Summit b u p) (src : Source ρ f R E) (hb : H.totalDegree=b) (hu : ix H=u)
    (h : Rich f jets R H p) : False := by
  exact s src hb hu h ((card_le_card h.full.inside).trans src.seed.count.symm.le)

theorem Summit.cheap (hc : Cheap b u n) : Summit b u n := by
  intro k _ E _ _ _ _ _ _ f ρ R H src hb hu h _
  subst b u
  exact h.large.not_ge (cheapHits src h hc)

theorem Summit.grid (gc : GridCertificate 132140 b u p) : Summit b u p := by
  intro k _ E _ _ _ _ _ _ f ρ R H src hb hu h _
  subst b u
  exact grid_reject src h gc le_rfl src.fits

theorem Span.clear (hs : TwinPlan b u p A U) (hw : Clear W B J)
    (hi : W.r≤b ∧ W.t≤u ∧ Ahead b u p W.z ∧ A≤B ∧ U≤J ∧ n+295+W.price J<target) :
    Span b u p n := by
  intro k _ E _ _ _ _ _ _ f ρ R H src hb hu h hn
  subst b u
  obtain ⟨g⟩ := src.table
  obtain ⟨F,hF,hA,hU⟩ := hs.seed src h src.fits
  have hh : Rich f (fieldJet E ρ f) (H*F) H p := ⟨⟨h.prime,dvd_mul_right ..,h.positive⟩,h.full,h.large⟩
  have hF' := right_ne_zero_of_mul hF.ne
  obtain ⟨hr,ht,hz,ha,hu,hc⟩ := hi
  refine hw.close g hF (hh.reserve g.toSetup hr ht hz.sound) ?_ ?_ ?_
  · rw [totalDegree_mul_of_isDomain h.prime.ne_zero hF'];omega
  · rw [index_mul h.prime.ne_zero hF'];omega
  exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn _) _) hc

def transfer (W : Trial) := limits W (fun b u => decide
  (InRange b u ∧ openingPrice b u ≤ W.price u ∧ Below b u (295+b) (128+u) (W.price u)))

theorem cold (hs : TwinPlan b u (openingPrice b u) A U)
    (hw : Taxed W A U)
    (hi : 0<A ∧ 0<U ∧ W.r≤b ∧ W.t≤u ∧ Ahead b u (openingPrice b u) W.z ∧
      n+295+W.price U<target ∧ transfer W=true)
    (cap : Summit b u n) : Eliminate b u := by
  intro k _ E _ _ _ _ _ _ f ρ R H src no hb hu h
  subst b u
  obtain ⟨g⟩ := src.table
  by_cases hn : (hits f (fieldJet E ρ f) H).card ≤ n
  · obtain ⟨F,hF,hA,hU⟩ := hs.seed src h src.fits
    have hh : Rich f (fieldJet E ρ f) (H*F) H (openingPrice H.totalDegree (ix H)) :=
      ⟨⟨h.prime,dvd_mul_right ..,h.positive⟩,h.full,h.large⟩
    have hF' := right_ne_zero_of_mul hF.ne
    obtain ⟨ha',hu',hr,ht,h₁,h₂,h₃⟩ := hi
    have ha : (H*F).totalDegree ≤ A+H.totalDegree := by
      rw [totalDegree_mul_of_isDomain h.prime.ne_zero hF'];omega
    have hu : ix (H*F) ≤ U+ix H := by rw [index_mul h.prime.ne_zero hF'];omega
    obtain ⟨Q,hq⟩ := hF.retry_cap (W:=W) g.toSetup hh.divides hu
      (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn _) _) h₂)
    obtain ⟨hq',hL⟩ := hq.focus_tax g hF hw ha' hu'
      (by rw [limitA,if_neg (Nat.ne_of_gt ha')];exact ha)
      (by rw [limitU,if_neg (Nat.ne_of_gt hu')];exact hu)
      (hh.reserve g.toSetup hr ht h₁.sound)
    unfold transfer at h₃
    obtain ⟨hi,hp,hb⟩ := of_decide_eq_true (limits_sound h₃ (hq'.possible hF hL))
    have ret := hq.return_to src.seed h.divides g.toSetup hq' hb
    exact no Q ⟨ret.toAtom,hp.trans_lt hq'.large⟩ hi
  exact cap.use src rfl rfl ⟨h.toAtom,h.full,lt_of_not_ge hn⟩


end Pine71.Credits
end
end PartP16FenceSpan

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import ProximityPrize.SubmissionLower.Query7108
import ProximityPrize.SubmissionLower.ScalarGrid
import ProximityPrize.SubmissionLower.CrestValue

set_option linter.all false
set_option Elab.async false

section UnitCrestBase
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000
open Aster71

section

noncomputable section
namespace Scalar7109.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

def OnLine (p q a b c : ℕ) := (p+q)*b=p*a+q*c
def BelowLine (p q a b c : ℕ) := (p+q)*b≤p*a+q*c

theorem weights (hl : a≤b) (hh : b≤c) : ∃ p q,0<p+q ∧ OnLine p q a b c := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hl
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hh
  by_cases hz : 0<t+s
  · exact ⟨t,s,hz,by unfold OnLine;ring⟩
  exact ⟨1,0,by decide,by unfold OnLine;simp;omega⟩

theorem OnLine.below (h : OnLine p q a b c) : BelowLine p q a b c := h.le

theorem OnLine.fixed (p q u : ℕ) : OnLine p q u u u := Nat.add_mul _ _ _

theorem OnLine.add (h : OnLine p q a b c) (k : OnLine p q i j l) :
    OnLine p q (a+i) (b+j) (c+l) := by
  unfold OnLine at *
  rw [Nat.mul_add,h,k]
  ring

theorem OnLine.scale (h : OnLine p q a b c) (v : ℕ) :
    OnLine p q (v*a) (v*b) (v*c) := by
  unfold OnLine at *
  rw [mul_left_comm,h]
  ring

theorem OnLine.sub (h : OnLine p q a b c) (k : OnLine p q i j l)
    (ha : i≤a) (hb : j≤b) (hc : l≤c) :
    OnLine p q (a-i) (b-j) (c-l) := by
  unfold OnLine at *
  have hp := Nat.mul_le_mul_left p ha
  have hq := Nat.mul_le_mul_left q hc
  rw [Nat.mul_sub,h,k,Nat.mul_sub,Nat.mul_sub]
  omega

theorem OnLine.cut (h : OnLine p q a b c) (k : OnLine p q i j l) :
    BelowLine p q (a-i) (b-j) (c-l) := by
  unfold BelowLine
  rw [Nat.mul_sub,h,k,Nat.mul_sub,Nat.mul_sub]
  omega

theorem BelowLine.add (h : BelowLine p q a b c) (k : BelowLine p q i j l) :
    BelowLine p q (a+i) (b+j) (c+l) := by
  unfold BelowLine at *
  rw [Nat.mul_add,Nat.mul_add p,Nat.mul_add q]
  omega

theorem BelowLine.strict (h : BelowLine p q a b c) (k : OnLine p q i j l)
    (hp : 0<p+q) (ha : a < i) (hc : c < l) : b < j := by
  have h₁ := Nat.mul_le_mul_left p ha
  have h₂ := Nat.mul_le_mul_left q hc
  rw [Nat.mul_succ] at h₁ h₂
  refine Nat.lt_of_mul_lt_mul_left (show (p+q)*b < (p+q)*j from ?_)
  unfold OnLine at k
  unfold BelowLine at h
  omega

end Scalar7109.Biv
end
end

section

noncomputable section
namespace Scalar7109.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

variable {L D P Q : ℕ}

theorem OnLine.right (h : OnLine p q a b c) (d : ℕ) :
    OnLine p q (a*d) (b*d) (c*d) := by simpa only [mul_comm d] using h.scale d

theorem OnLine.columns (h : OnLine p q i j l) (a w d : ℕ) :
    BelowLine p q (Contact.columns a w w d i) (Contact.columns a w w d j)
      (Contact.columns a w w d l) := by
  simp only [Contact.columns,BelowLine,mul_sum,←sum_add_distrib]
  exact sum_le_sum fun x _ => h.cut (OnLine.fixed p q (d*x.degree))

def allowed (d L m e : ℕ) :=
  d≤178324 ∧ e*(L+178324-d)+L≤m*178324

theorem allowed.mono (h : allowed d L m e) (hi : i≤L) : allowed d i m e := by
  exact ⟨h.1,(Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
    (Nat.add_le_add_right hi _) _)) hi).trans h.2⟩

theorem allowed.fee (h : allowed d L m e) : e*(L+178324-d)≤m*178324 :=
  (Nat.le_add_right _ _).trans h.2

theorem allowed.limit (h : allowed d L m e) : L≤Contact.limitAt d L m e := by
  have := h.2
  unfold Contact.limitAt
  omega

theorem OnLine.limits (h : OnLine p q i j l) (g : OnLine p q a b c)
    (hi : allowed a i m e) (hj : allowed b j m e) (hl : allowed c l m e) :
    OnLine p q (Contact.limitAt a i m e) (Contact.limitAt b j m e) (Contact.limitAt c l m e) := by
  have he := (h.add (OnLine.fixed p q 178324)).sub g (hi.1.trans (Nat.le_add_left _ _))
    (hj.1.trans (Nat.le_add_left _ _)) (hl.1.trans (Nat.le_add_left _ _))
  exact (OnLine.fixed p q _).sub (he.scale e) hi.fee hj.fee hl.fee

def relaxed (d L b u a w m e δ : ℕ) :=
  let n := Contact.limitAt d L m e
  262144*δ+Contact.columns (a-b) (w-u) (w-u) d (n-L)+d*degBox a w < n*sizeBox a w

theorem relaxed.sound {δ : ℕ} (h : relaxed d L b u a w m e δ) :
    Contact.Gain d L b u a w m e δ :=
  Nat.lt_of_add_lt_add_right (lt_of_lt_of_le h (linear_lower a w d _))

theorem interpolate {δ : ℕ} (h₁ : relaxed d i b u a w m e δ)
    (h₂ : relaxed d l b u a w m e δ) (h₃ : allowed d l m e) (hi : i≤j) (hl : j≤l) :
    Contact.Gain d j b u a w m e δ := by
  obtain ⟨p,q,hp,hg⟩ := weights hi hl
  have ha := h₃.mono (hi.trans hl)
  have hb := h₃.mono hl
  have hx := hg.limits (OnLine.fixed p q d) ha hb h₃
  have he := hx.sub hg ha.limit hb.limit h₃.limit
  have hr := (((OnLine.fixed p q (262144*δ)).below.add
    (he.columns (a-b) (w-u) d)).add (OnLine.fixed p q (d*degBox a w)).below)
  exact relaxed.sound (hr.strict (hx.right _) hp h₁ h₂)

end Scalar7109.Biv
end
end

section

noncomputable section
namespace Scalar7109.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

variable {δ L : ℕ}

def endTest (d L b u a w m e δ : ℕ) :=
  let n := Contact.limitAt d L m e
  decide (0<d ∧ w≤a ∧ w-u≤a-b ∧ d*(w-u)≤n-L ∧
    262144*δ+columnsFast (a-b) (w-u) d (n-L)+d*degFast a w < n*massFast a w)

theorem end_sound (h : endTest d L b u a w m e δ=true) : relaxed d L b u a w m e δ := by
  simp only [endTest,decide_eq_true_eq] at h
  obtain ⟨hd,ha,ht,hw,he⟩ := h
  unfold relaxed
  dsimp only
  rw [columns_fast hd ht hw,deg_fast ha,mass_fast ha]
  exact he

structure Step where
  total : ℕ
  width : ℕ
  depth : ℕ
  step : ℕ
  high : ℕ
  toll : ℕ

def Step.passes (d b u n i : ℕ) (x : Step) :=
  let a := x.total
  let w := x.width
  let m := x.depth
  let e := x.step
  let j := x.high
  let δ := x.toll
  decide (d≤178324 ∧ e*(j+178324-d)+j ≤ m*178324 ∧ Tests.Below b u (a+b) (w+u) n) &&
    endTest d i b u a w m e δ && endTest d j b u a w m e δ && meterTest b u a w m e δ

def usable (d b u n L : ℕ) :=
  ∃ a w m e δ,Contact.Meter b u a w m e δ ∧ Contact.Gain d L b u a w m e δ ∧
    Tests.Below b u (a+b) (w+u) n

theorem Step.sound {x : Step} (h : x.passes d b u n i=true) (hi : i≤L) (hl : L≤x.high) :
    usable d b u n L := by
  simp only [passes,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hd,he,hb⟩,h₁⟩,h₂⟩,hm⟩ := h
  exact ⟨_,_,_,_,_,meter_sound hm,interpolate (end_sound h₁) (end_sound h₂) ⟨hd,he⟩ hi hl,hb⟩

def schedule (d b u n : ℕ) : ℕ → List Step → Bool
  | i,[] => decide ((b+u)*178324 < i)
  | i,x::xs => x.passes d b u n i && schedule d b u n (x.high+1) xs

theorem schedule_sound {xs : List Step} (h : schedule d b u n i xs=true)
    (hi : i≤L) (hl : L≤(b+u)*178324) : usable d b u n L := by
  induction xs generalizing i with
  | nil =>
    rw [schedule,decide_eq_true_eq] at h
    omega
  | cons x xs ih =>
    rw [schedule,Bool.and_eq_true] at h
    by_cases hx : L≤x.high
    · exact x.sound h.1 hi hx
    exact ih h.2 (by omega)

def gridTest (d b u n : ℕ) (xs : List Step) :=
  decide (Tests.Below b u (94+b) (39+u) n) && schedule d b u n (d*b) xs

theorem grid_sound {xs : List Step} (h : gridTest d b u n xs=true) :
    Contact.GridCertificate d b u n := by
  rw [gridTest,Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1,fun _ hi hl => schedule_sound h.2 hi hl⟩

end Scalar7109.Biv
end
end
end UnitCrestBase

section UnitCrestGrid
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 24000
open Aster71
open Aster71.Swell.Lens Aster71.Swell.Lens.Crest
section
noncomputable section
namespace Aster71.Bevel.Flat
open Aster71.Bevel Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {Y₀ : ℕ}

open Aster71.Biv
variable {Y₁ δ : ℕ}

variable {T : Ledger}
def gridMeter (b u a w y l m e : ℕ) (T : Ledger) :=
  decide (b≤a ∧ u≤w ∧ l≤a+w-y) && hotTest (a-b) (w-u) m &&
  check (fun j => testOrder b u a w y l (m-e*j) j (T.fee j)) (b+u+1)

theorem grid_local_fee [CharP k 2130706433] (hH : H ∈ frame k b u u u l)
    (h : gridMeter b u a w Y₀ l m e T=true)
    (hp : Precision α β H j) (hj : j≤b+u) (d n : ℕ) :
    finrank k ((stock k a w w w (a+w-Y₀) d n).map
      (modTestC H α β (a-b) (w-u) (w-u) (w-u)
        (localCap b u a w Y₀ (m-e*j)-l) (m-e*j))) ≤ T.fee j := by
  simp only [gridMeter,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hb,hu,hl⟩,ht⟩,hs⟩ := h
  obtain ⟨t,ht,hB⟩ := hotTest_sound ht
  have he := checked hs (Nat.lt_succ_of_le hj)
  simp only [testOrder,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨⟨hz,hi,hv⟩,hs⟩ := he
  let z := localTrim b u a w Y₀ (m-e*j)
  have hc : a+w-Y₀ ≤ localCap b u a w Y₀ (m-e*j) :=
    Nat.sub_le_sub_left (min_le_left ..) _
  have hl' : stock k a w w w (a+w-Y₀) d n ≤
      frame k a w w w (localCap b u a w Y₀ (m-e*j)) := by
    intro P hP
    obtain ⟨h0,h1,h2,h3,h4⟩ := joint_box.mp (stock_le hP)
    exact joint_box.mpr ⟨h0,h1,h2,h3,h4.trans hc⟩
  have hx := modTest_boundC hH hb hu hu hu (hl.trans hc) hp hB
    (show m-e*j-j ≤ t by omega) _ hl'
  apply Nat.le_of_add_le_add_right
  refine hx.trans ?_
  have ea := plain_of hi
  have ev := plain_of hv
  unfold localCap
  rw [show a+w-z-l=a-b+(w-u)-(z+l-(b+u)) by omega]
  exact step_sound ea ev hs

end Aster71.Bevel.Flat
end
end

section
noncomputable section
namespace Aster71.Bevel.Flat
open Aster71.Bevel Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {Y₀ : ℕ}

variable {Y₁ δ : ℕ}
variable {T : Ledger}
variable {ι : Type} [Fintype ι] {pin msg : ι → k} {μ : ι → ℕ}
  [CharP k 2130706433]

theorem grid_separate (hh : Raw.Atom R H) (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hc : Fintype.card ι=262144)
    (hcost : (∑ i, T.fee (μ i)) ≤ 262144*δ)
    (hm : gridMeter H.totalDegree (Raw.index H) a w Y₀ (topSlope H) m e T=true)
    (hg : advantage H.totalDegree (Raw.index H) a w Y₀ (topSlope H) d n (altitude d H) δ) :
    ∃ F ∈ physical k a w w d n,¬H ∣ F ∧ congruent pin msg (fun i => m-e*μ i) H F := by
  have hf : H ∈ frame k H.totalDegree (Raw.index H) (Raw.index H) (Raw.index H) (topSlope H) :=
    joint_box.mpr ⟨le_rfl,le_rfl,(index_caps H).1,(index_caps H).2,le_rfl⟩
  have h₀ : volume a w w w (a+w-Y₀) d n ≤ 262144*δ +
      finrank k (reserveC pin msg (fun i => m-e*μ i) H a w w w (a+w-Y₀) d n) := by
    let f (i : ι) := modTestC H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H) (w-Raw.index H) (localCap H.totalDegree (Raw.index H) a w Y₀ (m-e*μ i)-topSlope H) (m-e*μ i)
    let T (i : ι) := Image (pin i) (m-e*μ i) ⧸ shadowC H (pin i) (msg i)
      (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H) (w-Raw.index H) (localCap H.totalDegree (Raw.index H) a w Y₀ (m-e*μ i)-topSlope H) (m-e*μ i)
    let _ : ∀ i,AddCommGroup (T i) := fun i => by unfold T;infer_instance
    let _ : ∀ i,Module k (T i) := fun i => by unfold T;infer_instance
    have ht := simultaneous (V:=stock k a w w w (a+w-Y₀) d n)
      (W:=reserveC pin msg (fun i => m-e*μ i) H a w w w (a+w-Y₀) d n) (P:=T) f (by
        intro F hF hh
        refine in_reserveC.mpr ⟨hF,fun i => ?_⟩
        obtain ⟨G,_,hg⟩ := modTest_zeroC.mp (hh i)
        exact ⟨G,hg⟩)
    rw [stock_dim] at ht
    refine ht.trans (Nat.add_le_add_right ?_ _)
    refine le_trans ?_ hcost
    exact sum_le_sum fun i _ => grid_local_fee hf hm (hp i) (contact_bound hh (hp i).divides) d n
  by_contra! h
  have he : reserveC pin msg (fun i => m-e*μ i) H a w w w (a+w-Y₀) d n ≤
      multipleC H a w w w (a+w-Y₀) (Raw.index H) (Raw.index H) (topSlope H) d n := by
    intro F hF
    obtain ⟨hs,hu⟩ := in_reserveC.mp hF
    apply factor_physicalC (.inr le_rfl) (.inr le_rfl) (.inl rfl) hs
    by_contra hn
    exact h F (stock_full hs) hn hu
  have h₁ := (Submodule.finrank_mono (R:=k) (M:=Form k) he).trans (multiple_dimC ..)
  exact hg.not_ge (h₀.trans (Nat.add_le_add_left h₁ _))

end Aster71.Bevel.Flat
end
end

open Aster71
section


namespace Scalar7109.Biv
open Aster71.Contact Aster71.Bevel Aster71.Bevel.Flat
open scoped Classical
variable {b u a w y l i j p q t d m e δ : ℕ}

theorem flat_between
    (hl : volumeTest b u a w y l d (limitAt d i m e) i δ = true)
    (hr : volumeTest b u a w y l d (limitAt d t m e) t δ = true)
    (h₃ : allowed d t m e) (hi : i≤j) (ht : j≤t) :
    advantage b u a w y l d (limitAt d j m e) j δ := by
  obtain ⟨p,q,hp,hg⟩ := weights hi ht
  have ha := h₃.mono (hi.trans ht)
  have hb := h₃.mono ht
  have hx := hg.limits (OnLine.fixed p q d) ha hb h₃
  have he := hx.sub hg ha.limit hb.limit h₃.limit
  apply volume_sound
  simp only [volumeTest,decide_eq_true_eq] at hl hr ⊢
  obtain ⟨h₁,h₂,hf,hs,hl⟩ := hl
  obtain ⟨h₄,h₅,_,_,hr⟩ := hr
  have hlim : limitAt d t m e ≤ limitAt d j m e := by
    exact Nat.sub_le_sub_left (Nat.mul_le_mul_left _
      (Nat.sub_le_sub_right (Nat.add_le_add_right ht _) _)) _
  refine ⟨h₄.trans hlim,h₅.trans (by omega),hf,hs,?_⟩
  let r := a+w-y
  have hleft := ((OnLine.fixed p q (262144*δ)).add
    (he.right (valueCount (a-b) (w-u) (w-u) (w-u) (r-l)))).add
    (OnLine.fixed p q (d*valueDegree a w w w r))
  have hright := (hx.right (valueCount a w w w r)).add
    (OnLine.fixed p q (d*valueDegree (a-b) (w-u) (w-u) (w-u) (r-l)))
  exact hleft.below.strict hright hp hl hr

structure Tile where
  a : ℕ
  w : ℕ
  m : ℕ
  e : ℕ
  y : ℕ
  δ : ℕ
  fees : List ℕ

namespace Tile
def book (x : Tile) (t : ℕ) : Ledger :=
  ⟨t,131071,x.δ,10000000000000000000000000,x.fees⟩

def good (x : Tile) (b u n g i t : ℕ) :=
  decide (x.e*(t+178324-131071)+t ≤ x.m*178324 ∧ Tests.Below b u (x.a+b) (x.w+u) n) &&
  gridMeter b u x.a x.w x.y (b+g) x.m x.e (x.book t) &&
  volumeTest b u x.a x.w x.y (b+g) 131071 (limitAt 131071 i x.m x.e) i x.δ &&
  volumeTest b u x.a x.w x.y (b+g) 131071 (limitAt 131071 t x.m x.e) t x.δ
end Tile

def panelFrame (b u g : ℕ) : Frame := ⟨b,u,g,2,1⟩
def wants : Wants := ⟨0,0,false⟩
inductive Panel
  | one (x : Tile) (p : Ledger.Proof)
  | two (x y : Tile) (p : Duplex.Proof)

def Panel.pass (b u n g i t : ℕ) : Panel → Bool
  | .one x p => x.good b u n g i t && (x.book t).check (panelFrame b u g) wants p
  | .two x y p => x.good b u n g i t && y.good b u n g i t &&
      Duplex.check (x.book t) (y.book t) (panelFrame b u g) wants p
end Scalar7109.Biv
end

section
noncomputable section
namespace Scalar7109.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Aster71.Layers (Prior flat flat_mem flat_standard)
open Aster71.Census
open Scalar7109.Layers Scalar7109.Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.tile (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.tile (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {δ : ℕ}

local notation "jets" => fieldJet E ρ fam

open Aster71.Bevel Aster71.Bevel.Flat Scalar7109.Biv
variable {μ : I → ℕ} {g : ℕ}

theorem anchor (hh : Rich fam jets R H n)
    (hb : H.totalDegree = 10) (hu : Raw.index H = 4) (hl : topSlope H = 10+g) :
    (panelFrame 10 4 g).Contains H ∧ Witness.Present (panelFrame 10 4 g) wants H := by
  constructor
  · intro x hx
    have hd := (le_totalDegree hx).trans hb.le
    have hg := (Finset.le_sup (f:=fun y => Finsupp.weight Bevel.slope y) hx).trans hl.le
    have hi : ord x ≤ Raw.index H := Finset.le_sup (f:=fun x : Shape => ord x) hx
    rw [hu,ord_eq] at hi
    rw [slope_eq] at hg
    refine ⟨hd,by simp only [slotOf,Slot.size,deg_eq];omega,hg,?_,hi,?_⟩ <;>
      simp only [panelFrame,slotOf] <;> omega
  intro w
  have hn := support_nonempty.mpr hh.prime.ne_zero
  cases w with
  | degree =>
    obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup hn (fun x => x.degree)
    exact ⟨x,hx,beq_iff_eq.mpr (he.symm.trans hb)⟩
  | weight =>
    obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup hn (fun x => ord x)
    refine ⟨x,hx,beq_iff_eq.mpr ?_⟩
    change (slotOf x).wt = 4
    rw [← hu,show Raw.index H=ord x from he,ord_eq]
    rfl
  | slope =>
    obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup hn (fun x => Finsupp.weight Bevel.slope x)
    have hg : Finsupp.weight Bevel.slope x = 10+g := he.symm.trans hl
    rw [slope_eq] at hg
    exact ⟨x,hx,beq_iff_eq.mpr hg⟩
  | _ =>
    obtain ⟨x,hx⟩ := hn
    exact ⟨x,hx,by simp [Witness.relevant,wants]⟩

theorem scalar_sites (src : Source ρ fam R E)
    (hh : Rich fam jets R H n) (hb : H.totalDegree = 10) (hd : Fits fam 131071)
    (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i)) :
    Sites (grid ρ) (word ρ fam) μ H 10 131071 fam.labels (fun z => (fam.g z).map ρ) := by
  refine ⟨grid_inj ρ,IRSProfile.card_index,hp,hb.le,?_,?_,?_,fun z hz => chosen ρ fam hz⟩
  · rw [←src.seed.count]
    decide
  · intro z hz z' hz' he
    by_contra hn
    exact fam.distinct hz hz' hn (Polynomial.map_injective _ ρ.injective he)
  · exact fun z hz => (Polynomial.natDegree_map_le ..).trans (hd z hz)

theorem tile_cost (src : Source ρ fam R E) (h : Rich fam jets R H n)
    (hd : Fits fam 131071) (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hl : topSlope H = H.totalDegree+g) {tile : Tile}
    (ht : tile.good H.totalDegree (Raw.index H) n g i t = true)
    (hi : i ≤ altitude 131071 H) (hj : altitude 131071 H ≤ t)
    (hc : (∑ i, (tile.book t).fee (μ i)) ≤ 262144*(tile.book t).total 131071) : False := by
  simp only [Tile.good,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨ha,hb⟩,hm⟩,h₁⟩,h₂⟩ := ht
  have hg := flat_between h₁ h₂ ⟨by decide,ha⟩ hi hj
  rw [←hl] at hm hg
  rw [Ledger.total,show (tile.book t).degree=131071 from rfl,Nat.sub_self,mul_zero,add_zero] at hc
  obtain ⟨F,hF,hn,he⟩ := grid_separate h.toAtom.native hp IRSProfile.card_index hc hm hg
  obtain ⟨table⟩ := src.table
  have hf : F ≠ 0 := fun h => hn (h ▸ dvd_zero H)
  obtain ⟨x,hx⟩ := support_nonempty.mpr hf
  have hpos := (Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
  obtain ⟨hbox,hh⟩ := (physical_iff hpos).mp hF
  apply hb.sound.not_ge
  apply le_of_lt
  apply regular_section h table.toSetup hbox hn
  intro z hz he₁ he₂
  obtain ⟨s,hc',hs⟩ := chosen ρ fam hz
  exact regular_vanish (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (hd z hz))
    hs hc' hp he he₁ he₂ hh

theorem block (src : Source ρ fam R E) (h : Rich fam jets R H n)
    (hd : Fits fam 131071) (hb : H.totalDegree = 10) (hu : Raw.index H = 4)
    (hl : topSlope H = 10+g) {P : Panel}
    (ht : Panel.pass 10 4 n g i t P = true)
    (hi : i ≤ altitude 131071 H) (hj : altitude 131071 H ≤ t) : False := by
  choose μ hμ using fun i => precision_exists h.toAtom.native (grid ρ i) (word ρ fam i)
  have hm (i : I) : μ i ≤ (panelFrame 10 4 g).B+(panelFrame 10 4 g).U := by
    have he := contact_bound h.toAtom.native (hμ i).divides
    rwa [hb,show Aster71.Raw.index H = 4 from hu] at he
  have hs := scalar_sites src h hb hd hμ
  obtain ⟨hc,hw⟩ := anchor h hb hu hl
  have hcst (x : Tile) (ha : x.good 10 4 n g i t = true) :=
    tile_cost src h hd hμ (g:=g) (tile:=x) (by rwa [hb])
      (i:=i) (t:=t) (by rwa [hb,hu]) hi hj
  cases P with
  | one x p =>
    rw [Panel.pass,Bool.and_eq_true] at ht
    apply hcst x ht.1
    exact Ledger.sound hc hw hs le_rfl (by decide) hj hm ht.2
  | two x y p =>
    simp only [Panel.pass,Bool.and_eq_true] at ht
    rcases Duplex.sound (T:=x.book t) (U:=y.book t) hc hw hs le_rfl (by decide) hj hm rfl hj ht.2 with h|h
    · exact hcst y ht.1.2 h
    · exact hcst x ht.1.1 h
end Scalar7109.Contact
end
end

namespace Scalar7109.Biv
def Cover (g i j : ℕ) : Prop :=
  ∀ l, i ≤ l → l ≤ j → ∃ a b P, Panel.pass 10 4 19400000000000000 g a b P = true ∧ a ≤ l ∧ l ≤ b

theorem Cover.cell {g i j : ℕ} (P : Panel)
    (ht : Panel.pass 10 4 19400000000000000 g i j P = true) : Cover g i j :=
  fun _ ha hb => ⟨i,j,P,ht,ha,hb⟩

theorem Cover.join {g i m j : ℕ} (h : Cover g i m) (t : Cover g (m+1) j) : Cover g i j := by
  intro l hi hj
  by_cases le : l ≤ m
  · exact h l hi le
  exact t l (by omega) hj

structure Ten : Prop where
  high : ∀ j,1425000 ≤ j → j ≤ 14*178324 → usable 131071 10 4 19400000000000000 j
  low : ∀ g,g ≤ 4 → Cover g 1310710 1424999
end Scalar7109.Biv

section
noncomputable section
namespace Scalar7109.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Aster71.Layers (Prior flat flat_mem flat_standard)
open Aster71.Census
open Scalar7109.Layers Scalar7109.Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {δ : ℕ}

local notation "jets" => fieldJet E ρ fam

open Aster71.Bevel Scalar7109.Biv

theorem degree_ten (src : Source ρ fam R E)
    (h : Rich fam jets R H 19400000000000000)
    (hb : H.totalDegree = 10) (hu : Raw.index H = 4) (hd : Fits fam 131071) (P : Ten) : False := by
  have hc : Tests.Below H.totalDegree (Raw.index H) (94+H.totalDegree) (39+Raw.index H)
      19400000000000000 := by rw [hb,hu];decide +kernel
  by_cases he : (H.totalDegree+Raw.index H)*178324 ≤ altitude 131071 H
  · exact hc.sound.not_ge (tall_cost h src he le_rfl hd).le
  rw [hb,hu] at he
  by_cases hl : 1425000 ≤ altitude 131071 H
  · have hh := P.high (altitude 131071 H) hl (le_of_not_ge he)
    have hh : usable 131071 H.totalDegree (Raw.index H) 19400000000000000 (altitude 131071 H) := by rw [hb,hu]; exact hh
    obtain ⟨a,w,m,e,δ,hm,hg,hc⟩ := hh
    exact hc.sound.not_ge (grid_cost h src hd hm hg).le
  have h₀ := altitude_degree 131071 h.prime.ne_zero
  rw [hb] at h₀
  obtain ⟨ha,hb'⟩ := slope_range H
  rw [hb] at ha hb'
  rw [show Aster71.Raw.index H = 4 from hu] at hb'
  obtain ⟨g,hg⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨i,j,T,ht,hi,hj⟩ := P.low g (by omega) _ h₀ (by omega)
  exact block src h hd hb hu hg ht hi hj
end Scalar7109.Contact
end
end
end UnitCrestGrid

section UnitCrestIndex0Part0
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 56000000
set_option maxRecDepth 32000
open Aster71
namespace Scalar7109.Biv
private def ten_0_p0_0 : Panel := .one ⟨29912,13385,27652,723,4704,15214746675004568,[13035733505385576,13440418415789120,13823313929420769,14179740138549971,14496779887180792,14768619926202439,14989730918981686,15155208584135574,15261154957842957,15304752749006441,15284049912925576,15198183908127525,15046736756862831,14829433157823949,14546188544419053]⟩ ⟨[
  ⟨⟨⟨8,4,[⟨⟨0,2,0⟩,1⟩]⟩,.regular,10,0,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(1,1),(2,2),(2,2),(2,2),(3,3),(4,4),(5,5),(6,6)],[[⟨0,5,[⟨1,.tube ⟨2,0,0⟩⟩,⟨1,.tube ⟨0,2,0⟩⟩,⟨2130706432,.tube ⟨1,1,0⟩⟩]⟩,⟨3,3,[⟨1,.tube ⟨2,0,0⟩⟩,⟨2130706427,.tube ⟨1,0,0⟩⟩]⟩],[⟨0,4,[]⟩,⟨3,2,[]⟩],[⟨0,3,[]⟩,⟨3,1,[]⟩]]⟩,26467789634736,0⟩,
  ⟨⟨⟨7,4,[⟨⟨2,1,0⟩,2130706432⟩,⟨⟨0,2,0⟩,1⟩]⟩,.regular,10,0,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(1,1),(2,2),(2,2),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7)],[[⟨0,5,[⟨11,.tube ⟨2,0,0⟩⟩,⟨1,.tube ⟨0,2,0⟩⟩,⟨2130706427,.tube ⟨1,1,0⟩⟩,⟨2130706430,.tube ⟨3,0,0⟩⟩,⟨2130706418,.tube ⟨1,0,0⟩⟩,⟨1,.tube ⟨2,1,0⟩⟩,⟨15,.tube ⟨0,1,0⟩⟩]⟩,⟨3,3,[⟨1,.tube ⟨2,0,0⟩⟩,⟨2130706428,.tube ⟨1,0,0⟩⟩,⟨14,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,4,[⟨6,.earlier 0⟩]⟩,⟨3,2,[⟨6,.earlier 0⟩]⟩],[⟨0,3,[]⟩,⟨3,1,[]⟩],[⟨0,2,[]⟩,⟨3,0,[]⟩]]⟩,64262316873154,0⟩,
  ⟨⟨⟨2,4,[⟨⟨0,2,0⟩,1⟩]⟩,.regular,10,4,[(0,0),(0,1),(0,2),(0,2),(0,2),(1,3),(1,4),(1,5),(2,6),(3,7),(3,8),(4,9),(5,10),(6,11),(7,12)],[[⟨0,5,[⟨1,.tube ⟨2,0,0⟩⟩,⟨1,.tube ⟨0,2,0⟩⟩,⟨2130706432,.tube ⟨1,1,0⟩⟩]⟩,⟨3,3,[⟨1,.tube ⟨2,0,0⟩⟩]⟩],[⟨0,5,[⟨1,.tube ⟨2,0,0⟩⟩,⟨1,.tube ⟨0,2,0⟩⟩,⟨2130706432,.tube ⟨1,1,0⟩⟩]⟩,⟨4,3,[⟨1,.tube ⟨2,0,0⟩⟩]⟩],[⟨0,5,[⟨1,.tube ⟨2,0,0⟩⟩,⟨1,.tube ⟨0,2,0⟩⟩,⟨2130706432,.tube ⟨1,1,0⟩⟩]⟩],[⟨0,5,[⟨1,.tube ⟨2,0,0⟩⟩,⟨1,.tube ⟨0,2,0⟩⟩,⟨2130706432,.tube ⟨1,1,0⟩⟩]⟩,⟨4,4,[⟨1,.tube ⟨2,0,0⟩⟩,⟨2130706431,.tube ⟨1,0,0⟩⟩,⟨2,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,5,[⟨1,.tube ⟨2,0,0⟩⟩,⟨1,.tube ⟨0,2,0⟩⟩,⟨2130706432,.tube ⟨1,1,0⟩⟩]⟩,⟨4,3,[⟨1,.tube ⟨2,0,0⟩⟩,⟨2130706430,.tube ⟨1,0,0⟩⟩,⟨5,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,5,[⟨1,.tube ⟨2,0,0⟩⟩,⟨2130706432,.tube ⟨1,1,0⟩⟩,⟨1,.tube ⟨0,2,0⟩⟩]⟩,⟨2,4,[⟨1,.earlier 0⟩,⟨1,.tube ⟨3,0,0⟩⟩,⟨15,.tube ⟨1,0,0⟩⟩,⟨2130706428,.tube ⟨2,0,0⟩⟩,⟨2130706403,.tube ⟨0,0,0⟩⟩,⟨2130706432,.tube ⟨0,0,1⟩⟩]⟩,⟨4,2,[⟨1,.earlier 0⟩,⟨1,.tube ⟨1,0,0⟩⟩]⟩],[⟨0,4,[⟨1,.earlier 1⟩]⟩,⟨2,3,[⟨1,.earlier 1⟩]⟩,⟨4,1,[⟨1,.earlier 1⟩]⟩],[⟨0,3,[]⟩,⟨2,2,[]⟩,⟨4,0,[]⟩],[⟨0,2,[]⟩,⟨2,1,[]⟩,⟨4,0,[]⟩]]⟩,20312515271365,0⟩,
  ⟨⟨⟨6,4,[⟨⟨4,0,0⟩,2130706431⟩,⟨⟨2,1,0⟩,1⟩]⟩,.regular,10,0,[(0,0),(0,0),(0,0),(0,0),(1,1),(1,1),(2,2),(2,2),(3,3),(3,3),(4,4),(5,5),(6,6),(7,7),(8,8)],[[⟨0,5,[⟨9,.tube ⟨3,0,0⟩⟩,⟨30,.tube ⟨1,0,0⟩⟩,⟨2130706413,.tube ⟨2,0,0⟩⟩,⟨2130706432,.tube ⟨2,1,0⟩⟩,⟨2130706423,.tube ⟨0,1,0⟩⟩,⟨4,.tube ⟨1,1,0⟩⟩,⟨2130706431,.tube ⟨4,0,0⟩⟩,⟨2130706403,.tube ⟨0,0,0⟩⟩]⟩,⟨2,4,[⟨1,.tube ⟨3,0,0⟩⟩,⟨10,.tube ⟨1,0,0⟩⟩,⟨2130706429,.tube ⟨2,0,0⟩⟩,⟨2130706417,.tube ⟨0,0,0⟩⟩,⟨2130706432,.tube ⟨0,0,1⟩⟩]⟩,⟨3,3,[⟨2130706432,.tube ⟨2,0,0⟩⟩,⟨1,.earlier 0⟩,⟨4,.tube ⟨1,0,0⟩⟩,⟨2130706424,.tube ⟨0,0,0⟩⟩]⟩,⟨4,2,[⟨1,.tube ⟨1,0,0⟩⟩,⟨2130706429,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,4,[⟨4,.earlier 0⟩,⟨2130706429,.earlier 1⟩]⟩,⟨2,3,[⟨4,.earlier 0⟩,⟨2130706429,.earlier 1⟩]⟩,⟨3,2,[⟨4,.earlier 0⟩,⟨2130706429,.earlier 1⟩]⟩,⟨4,1,[⟨4,.earlier 0⟩,⟨2130706429,.earlier 1⟩]⟩],[⟨0,3,[]⟩,⟨2,2,[]⟩,⟨3,1,[]⟩,⟨4,0,[]⟩],[⟨0,2,[]⟩,⟨2,1,[]⟩,⟨3,0,[]⟩],[⟨0,1,[]⟩,⟨2,0,[]⟩]]⟩,26467552109533,0⟩,
  ⟨⟨⟨4,4,[⟨⟨4,0,0⟩,2130706427⟩,⟨⟨2,1,0⟩,1⟩]⟩,.regular,10,1,[(0,0),(0,0),(0,1),(1,1),(1,1),(1,2),(2,2),(2,3),(3,4),(4,5),(5,6),(6,7),(7,8),(8,9),(9,10)],[[⟨0,5,[⟨9,.tube ⟨3,0,0⟩⟩,⟨9,.tube ⟨1,0,0⟩⟩,⟨2130706423,.tube ⟨2,0,0⟩⟩,⟨2130706432,.tube ⟨2,1,0⟩⟩,⟨2130706430,.tube ⟨0,1,0⟩⟩,⟨2,.tube ⟨1,1,0⟩⟩,⟨2130706427,.tube ⟨4,0,0⟩⟩,⟨2130706427,.tube ⟨0,0,0⟩⟩]⟩,⟨3,4,[⟨2130706431,.tube ⟨2,0,0⟩⟩,⟨1,.tube ⟨3,0,0⟩⟩,⟨3,.tube ⟨1,0,0⟩⟩,⟨3,.tube ⟨0,0,1⟩⟩,⟨2130706427,.tube ⟨0,0,0⟩⟩]⟩,⟨4,2,[⟨1,.tube ⟨1,0,0⟩⟩,⟨2130706427,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,5,[⟨18,.tube ⟨3,0,0⟩⟩,⟨36,.tube ⟨1,0,0⟩⟩,⟨2130706403,.tube ⟨2,0,0⟩⟩,⟨2130706431,.tube ⟨2,1,0⟩⟩,⟨2130706421,.tube ⟨0,1,0⟩⟩,⟨6,.tube ⟨1,1,0⟩⟩,⟨2130706427,.tube ⟨4,0,0⟩⟩,⟨2130706403,.tube ⟨0,0,0⟩⟩]⟩,⟨3,4,[⟨2130706427,.tube ⟨2,0,0⟩⟩,⟨12,.tube ⟨1,0,0⟩⟩,⟨2130706415,.tube ⟨0,0,0⟩⟩,⟨2,.tube ⟨3,0,0⟩⟩]⟩,⟨4,2,[⟨2,.tube ⟨1,0,0⟩⟩,⟨2130706425,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,4,[⟨3,.earlier 0⟩]⟩,⟨3,3,[⟨3,.earlier 0⟩]⟩,⟨4,1,[⟨3,.earlier 0⟩]⟩],[⟨0,3,[⟨1,.earlier 0⟩]⟩,⟨3,2,[⟨1,.earlier 0⟩]⟩,⟨4,0,[⟨1,.earlier 0⟩]⟩],[⟨0,2,[]⟩,⟨3,1,[]⟩,⟨4,0,[]⟩],[⟨0,1,[]⟩,⟨3,0,[]⟩],[⟨0,0,[]⟩]]⟩,21873589299124,0⟩,
  ⟨⟨⟨3,4,[⟨⟨2,1,0⟩,1⟩]⟩,.weighted,3,0,[(0,0),(0,4),(0,4),(0,7),(0,8),(0,11),(0,12),(0,15),(0,17),(0,21),(0,25),(0,29),(0,33),(0,37),(0,41)],[[⟨0,5,[⟨3,.tube ⟨3,0,0⟩⟩,⟨1,.tube ⟨1,0,0⟩⟩,⟨2130706431,.tube ⟨2,0,0⟩⟩,⟨2130706432,.tube ⟨2,1,0⟩⟩,⟨2130706432,.tube ⟨0,1,0⟩⟩,⟨1,.tube ⟨1,1,0⟩⟩]⟩,⟨2,4,[⟨1,.tube ⟨3,0,0⟩⟩,⟨1,.tube ⟨1,0,0⟩⟩,⟨2130706432,.tube ⟨2,0,0⟩⟩,⟨2130706432,.tube ⟨0,0,1⟩⟩]⟩,⟨3,3,[⟨2130706432,.tube ⟨2,0,0⟩⟩,⟨1,.earlier 2⟩,⟨1,.tube ⟨1,0,0⟩⟩]⟩,⟨4,2,[⟨1,.tube ⟨1,0,0⟩⟩]⟩],[⟨0,5,[⟨3,.tube ⟨1,0,0⟩⟩,⟨3,.tube ⟨3,0,0⟩⟩,⟨2,.tube ⟨1,1,0⟩⟩,⟨2130706432,.tube ⟨2,1,0⟩⟩,⟨2130706430,.tube ⟨0,1,0⟩⟩,⟨2130706429,.tube ⟨2,0,0⟩⟩]⟩,⟨2,4,[⟨1065353216,.earlier 0⟩,⟨1065353215,.tube ⟨0,0,1⟩⟩,⟨2130706430,.tube ⟨0,0,0⟩⟩,⟨1065353218,.tube ⟨3,0,0⟩⟩,⟨1065353221,.tube ⟨1,0,0⟩⟩,⟨2130706430,.tube ⟨2,0,0⟩⟩]⟩,⟨3,3,[⟨1065353216,.earlier 0⟩,⟨1065353215,.tube ⟨2,0,0⟩⟩,⟨1065353218,.earlier 2⟩,⟨3,.tube ⟨1,0,0⟩⟩,⟨2130706430,.tube ⟨0,0,0⟩⟩]⟩,⟨4,1,[⟨1,.earlier 0⟩,⟨6,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,5,[⟨6,.tube ⟨1,0,0⟩⟩,⟨3,.tube ⟨3,0,0⟩⟩,⟨2130706432,.tube ⟨2,1,0⟩⟩,⟨2130706427,.tube ⟨0,1,0⟩⟩,⟨3,.tube ⟨1,1,0⟩⟩,⟨2130706427,.tube ⟨2,0,0⟩⟩]⟩,⟨2,4,[⟨2130706432,.earlier 0⟩,⟨2130706430,.tube ⟨0,0,1⟩⟩,⟨2130706412,.tube ⟨0,0,0⟩⟩,⟨3,.tube ⟨3,0,0⟩⟩,⟨18,.tube ⟨1,0,0⟩⟩,⟨2130706424,.tube ⟨2,0,0⟩⟩]⟩,⟨3,3,[⟨2130706432,.earlier 0⟩,⟨2130706430,.tube ⟨2,0,0⟩⟩,⟨3,.earlier 2⟩,⟨9,.tube ⟨1,0,0⟩⟩,⟨2130706418,.tube ⟨0,0,0⟩⟩]⟩,⟨4,2,[⟨1,.tube ⟨1,0,0⟩⟩,⟨2130706432,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,5,[⟨3,.tube ⟨3,0,0⟩⟩,⟨10,.tube ⟨1,0,0⟩⟩,⟨2130706432,.tube ⟨2,1,0⟩⟩,⟨2130706423,.tube ⟨0,1,0⟩⟩,⟨4,.tube ⟨1,1,0⟩⟩,⟨2130706425,.tube ⟨2,0,0⟩⟩]⟩,⟨3,4,[⟨2130706429,.tube ⟨2,0,0⟩⟩,⟨1,.tube ⟨3,0,0⟩⟩,⟨10,.tube ⟨1,0,0⟩⟩,⟨2130706423,.tube ⟨0,0,0⟩⟩,⟨2130706430,.tube ⟨0,0,1⟩⟩]⟩,⟨4,3,[⟨1,.tube ⟨1,0,0⟩⟩,⟨2130706431,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,0,[⟨1598029825,.earlier 1⟩]⟩],[⟨0,0,[]⟩],[⟨0,0,[]⟩],[⟨0,0,[]⟩]]⟩,51527979467792,0⟩,
  ⟨⟨⟨2,4,[⟨⟨1,0,1⟩,1⟩]⟩,.weighted,6,0,[(0,0),(0,3),(0,4),(0,7),(0,10),(0,13),(0,16),(0,19),(0,22),(0,25),(0,28),(0,31),(0,34),(0,38),(0,42)],[[⟨0,5,[⟨2130706432,.tube ⟨1,1,0⟩⟩,⟨1,.tube ⟨0,1,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706432,.tube ⟨0,0,1⟩⟩]⟩,⟨1,4,[⟨2130706432,.tube ⟨1,1,0⟩⟩,⟨1,.tube ⟨0,1,0⟩⟩,⟨1,.tube ⟨2,0,0⟩⟩,⟨2130706432,.earlier 3⟩,⟨2130706432,.tube ⟨0,0,1⟩⟩]⟩,⟨4,3,[⟨1,.tube ⟨0,1,0⟩⟩]⟩],[⟨0,5,[⟨2130706432,.tube ⟨1,1,0⟩⟩,⟨2,.tube ⟨0,1,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706431,.tube ⟨0,0,1⟩⟩]⟩,⟨1,4,[⟨2130706432,.tube ⟨1,1,0⟩⟩,⟨2,.tube ⟨0,1,0⟩⟩,⟨2,.tube ⟨2,0,0⟩⟩,⟨2130706432,.earlier 3⟩,⟨2130706432,.tube ⟨0,0,1⟩⟩,⟨2130706432,.tube ⟨3,0,0⟩⟩,⟨2130706432,.tube ⟨1,0,0⟩⟩,⟨1,.earlier 0⟩]⟩,⟨4,3,[⟨1,.tube ⟨0,1,0⟩⟩]⟩],[⟨0,5,[⟨2130706432,.tube ⟨1,1,0⟩⟩,⟨3,.tube ⟨0,1,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706430,.tube ⟨0,0,1⟩⟩]⟩,⟨1,4,[⟨2130706432,.tube ⟨1,1,0⟩⟩,⟨3,.tube ⟨0,1,0⟩⟩,⟨1,.tube ⟨0,0,0⟩⟩,⟨3,.tube ⟨2,0,0⟩⟩,⟨2130706432,.earlier 3⟩,⟨2130706432,.tube ⟨0,0,1⟩⟩,⟨2130706432,.tube ⟨3,0,0⟩⟩,⟨2130706430,.tube ⟨1,0,0⟩⟩,⟨355117739,.earlier 1⟩,⟨1775588695,.earlier 0⟩]⟩,⟨4,3,[⟨1,.tube ⟨0,1,0⟩⟩]⟩],[⟨0,5,[⟨2130706432,.tube ⟨1,1,0⟩⟩,⟨4,.tube ⟨0,1,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706429,.tube ⟨0,0,1⟩⟩]⟩,⟨1,4,[⟨2130706432,.tube ⟨1,1,0⟩⟩,⟨4,.tube ⟨0,1,0⟩⟩,⟨4,.tube ⟨0,0,0⟩⟩,⟨4,.tube ⟨2,0,0⟩⟩,⟨2130706432,.earlier 3⟩,⟨2130706432,.tube ⟨0,0,1⟩⟩,⟨2130706432,.tube ⟨3,0,0⟩⟩,⟨2130706427,.tube ⟨1,0,0⟩⟩,⟨355117739,.earlier 1⟩,⟨1420470956,.earlier 0⟩]⟩,⟨4,3,[⟨1,.tube ⟨0,1,0⟩⟩,⟨2130706432,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,5,[⟨2130706432,.tube ⟨1,1,0⟩⟩,⟨5,.tube ⟨0,1,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706428,.tube ⟨0,0,1⟩⟩]⟩,⟨1,4,[⟨2130706432,.tube ⟨1,1,0⟩⟩,⟨5,.tube ⟨0,1,0⟩⟩,⟨10,.tube ⟨0,0,0⟩⟩,⟨5,.tube ⟨2,0,0⟩⟩,⟨2130706432,.earlier 3⟩,⟨2130706432,.tube ⟨0,0,1⟩⟩,⟨2130706432,.tube ⟨3,0,0⟩⟩,⟨2130706423,.tube ⟨1,0,0⟩⟩,⟨1065353217,.earlier 2⟩,⟨1065353217,.earlier 0⟩]⟩,⟨4,3,[⟨1,.tube ⟨0,1,0⟩⟩,⟨2130706431,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,5,[⟨2130706432,.tube ⟨1,1,0⟩⟩,⟨6,.tube ⟨0,1,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706427,.tube ⟨0,0,1⟩⟩]⟩,⟨1,4,[⟨2130706432,.tube ⟨1,1,0⟩⟩,⟨6,.tube ⟨0,1,0⟩⟩,⟨20,.tube ⟨0,0,0⟩⟩,⟨6,.tube ⟨2,0,0⟩⟩,⟨2130706432,.tube ⟨0,0,1⟩⟩,⟨2130706432,.tube ⟨3,0,0⟩⟩,⟨2130706418,.tube ⟨1,0,0⟩⟩,⟨2130706432,.earlier 4⟩]⟩,⟨4,3,[⟨1,.tube ⟨0,1,0⟩⟩]⟩],[⟨0,5,[⟨2130706432,.tube ⟨1,1,0⟩⟩,⟨7,.tube ⟨0,1,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706426,.tube ⟨0,0,1⟩⟩]⟩,⟨1,4,[⟨2130706432,.tube ⟨1,1,0⟩⟩,⟨7,.tube ⟨0,1,0⟩⟩,⟨2130706412,.tube ⟨0,0,0⟩⟩,⟨1,.tube ⟨2,0,0⟩⟩,⟨2130706432,.earlier 5⟩,⟨2130706432,.tube ⟨0,0,1⟩⟩]⟩,⟨4,3,[⟨1,.tube ⟨0,1,0⟩⟩]⟩],[⟨0,0,[]⟩],[⟨0,0,[]⟩]]⟩,19331671565753,0⟩],.weight,[⟨2,⟨0,2,0⟩,[⟨1,.earlier 4⟩]⟩,⟨2,⟨1,0,1⟩,[⟨1,.earlier 0⟩]⟩,⟨3,⟨2,1,0⟩,[⟨1,.earlier 1⟩]⟩,⟨3,⟨0,2,0⟩,[⟨1,.earlier 4⟩]⟩,⟨3,⟨1,0,1⟩,[⟨1,.earlier 0⟩]⟩,⟨4,⟨4,0,0⟩,[⟨355117739,.earlier 1⟩,⟨1775588694,.earlier 2⟩]⟩,⟨4,⟨2,1,0⟩,[⟨1,.earlier 1⟩]⟩,⟨4,⟨0,2,0⟩,[⟨1,.earlier 4⟩]⟩,⟨4,⟨1,0,1⟩,[⟨1,.earlier 0⟩]⟩,⟨5,⟨4,0,0⟩,[⟨710235478,.earlier 1⟩,⟨1775588694,.earlier 2⟩]⟩,⟨5,⟨2,1,0⟩,[⟨1,.earlier 1⟩]⟩,⟨5,⟨0,2,0⟩,[⟨1,.earlier 4⟩]⟩,⟨5,⟨1,0,1⟩,[⟨1,.earlier 0⟩]⟩,⟨6,⟨4,0,0⟩,[⟨1065353217,.earlier 1⟩,⟨1065353216,.earlier 3⟩]⟩,⟨6,⟨2,1,0⟩,[⟨1,.earlier 1⟩]⟩,⟨6,⟨0,2,0⟩,[⟨1,.earlier 4⟩]⟩,⟨6,⟨1,0,1⟩,[⟨1,.earlier 0⟩]⟩,⟨7,⟨2,1,0⟩,[⟨1,.earlier 4⟩,⟨2130706432,.earlier 5⟩]⟩,⟨7,⟨0,2,0⟩,[⟨1,.earlier 4⟩]⟩,⟨7,⟨1,0,1⟩,[⟨1,.earlier 0⟩]⟩,⟨8,⟨0,2,0⟩,[⟨1,.earlier 6⟩]⟩,⟨8,⟨1,0,1⟩,[⟨1,.earlier 0⟩]⟩]⟩
private theorem ten_0_p0_0c : Cover 0 1310710 1349995 := Cover.cell ten_0_p0_0 (by decide +kernel)

private def ten_0_p0_1 : Panel := .one ⟨29912,13385,28013,749,4704,15447853579893997,[13511277522240711,13877113425103174,14218119901374910,14540764724932243,14825486797465248,15066057296620899,15256467075685125,15391299817008381,15466144680549654,15477814872696566,15424127396821506,15304041403075642,15117102979880763,14863029063515687,14541734710581272]⟩ ⟨[
  ⟨⟨⟨2,4,[⟨⟨0,2,0⟩,1⟩]⟩,.regular,10,4,[(0,0),(0,1),(0,2),(0,2),(0,2),(0,3),(0,4),(1,5),(2,6),(2,7),(2,8),(3,9),(4,10),(5,11),(6,12)],[[⟨0,5,[⟨1,.tube ⟨2,0,0⟩⟩,⟨1,.tube ⟨0,2,0⟩⟩,⟨2130706432,.tube ⟨1,1,0⟩⟩]⟩,⟨3,3,[⟨1,.tube ⟨2,0,0⟩⟩]⟩],[⟨0,5,[⟨1,.tube ⟨2,0,0⟩⟩,⟨1,.tube ⟨0,2,0⟩⟩,⟨2130706432,.tube ⟨1,1,0⟩⟩]⟩,⟨4,3,[⟨1,.tube ⟨2,0,0⟩⟩]⟩],[⟨0,5,[⟨1,.tube ⟨2,0,0⟩⟩,⟨1,.tube ⟨0,2,0⟩⟩,⟨2130706432,.tube ⟨1,1,0⟩⟩]⟩],[⟨0,5,[⟨1,.tube ⟨2,0,0⟩⟩,⟨1,.tube ⟨0,2,0⟩⟩,⟨2130706432,.tube ⟨1,1,0⟩⟩]⟩],[⟨0,5,[⟨1,.tube ⟨2,0,0⟩⟩,⟨1,.tube ⟨0,2,0⟩⟩,⟨2130706432,.tube ⟨1,1,0⟩⟩]⟩],[⟨0,5,[⟨1,.tube ⟨2,0,0⟩⟩,⟨1,.tube ⟨0,2,0⟩⟩,⟨2130706432,.tube ⟨1,1,0⟩⟩]⟩,⟨3,4,[⟨2130706429,.tube ⟨2,0,0⟩⟩,⟨10,.tube ⟨1,0,0⟩⟩,⟨1,.tube ⟨3,0,0⟩⟩,⟨2130706413,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,5,[⟨1,.tube ⟨2,0,0⟩⟩,⟨1,.tube ⟨0,2,0⟩⟩,⟨2130706432,.tube ⟨1,1,0⟩⟩]⟩,⟨3,3,[⟨1,.tube ⟨2,0,0⟩⟩,⟨2130706427,.tube ⟨1,0,0⟩⟩]⟩],[⟨0,4,[]⟩,⟨3,2,[]⟩],[⟨0,3,[]⟩,⟨3,1,[]⟩]]⟩,17495863681484,0⟩,
  ⟨⟨⟨3,4,[⟨⟨2,1,0⟩,1⟩]⟩,.regular,10,3,[(0,0),(0,1),(0,1),(0,1),(0,2),(1,3),(1,3),(1,4),(2,5),(3,6),(3,7),(4,8),(5,9),(6,10),(7,11)],[[⟨0,5,[⟨3,.tube ⟨3,0,0⟩⟩,⟨1,.tube ⟨1,0,0⟩⟩,⟨2130706431,.tube ⟨2,0,0⟩⟩,⟨2130706432,.tube ⟨2,1,0⟩⟩,⟨2130706432,.tube ⟨0,1,0⟩⟩,⟨1,.tube ⟨1,1,0⟩⟩]⟩,⟨2,4,[⟨1,.tube ⟨3,0,0⟩⟩,⟨1,.tube ⟨1,0,0⟩⟩,⟨2130706432,.tube ⟨2,0,0⟩⟩,⟨2130706432,.tube ⟨0,0,1⟩⟩]⟩,⟨4,2,[⟨1,.tube ⟨1,0,0⟩⟩]⟩],[⟨0,5,[⟨3,.tube ⟨3,0,0⟩⟩,⟨3,.tube ⟨1,0,0⟩⟩,⟨2130706429,.tube ⟨2,0,0⟩⟩,⟨2130706432,.tube ⟨2,1,0⟩⟩,⟨2130706430,.tube ⟨0,1,0⟩⟩,⟨2,.tube ⟨1,1,0⟩⟩]⟩,⟨3,4,[⟨2130706431,.tube ⟨2,0,0⟩⟩,⟨1,.tube ⟨3,0,0⟩⟩,⟨3,.tube ⟨1,0,0⟩⟩,⟨2130706430,.tube ⟨0,0,1⟩⟩]⟩],[⟨0,5,[⟨3,.tube ⟨3,0,0⟩⟩,⟨6,.tube ⟨1,0,0⟩⟩,⟨2130706427,.tube ⟨2,0,0⟩⟩,⟨2130706432,.tube ⟨2,1,0⟩⟩,⟨2130706427,.tube ⟨0,1,0⟩⟩,⟨3,.tube ⟨1,1,0⟩⟩]⟩,⟨4,4,[⟨1,.tube ⟨1,0,0⟩⟩,⟨2130706432,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,5,[⟨3,.tube ⟨3,0,0⟩⟩,⟨10,.tube ⟨1,0,0⟩⟩,⟨2130706425,.tube ⟨2,0,0⟩⟩,⟨2130706432,.tube ⟨2,1,0⟩⟩,⟨2130706423,.tube ⟨0,1,0⟩⟩,⟨4,.tube ⟨1,1,0⟩⟩]⟩,⟨4,3,[⟨1,.tube ⟨1,0,0⟩⟩,⟨2130706431,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,5,[⟨3,.tube ⟨3,0,0⟩⟩,⟨15,.tube ⟨1,0,0⟩⟩,⟨2130706423,.tube ⟨2,0,0⟩⟩,⟨2130706432,.tube ⟨2,1,0⟩⟩,⟨2130706418,.tube ⟨0,1,0⟩⟩,⟨5,.tube ⟨1,1,0⟩⟩]⟩,⟨2,4,[⟨1,.tube ⟨3,0,0⟩⟩,⟨15,.tube ⟨1,0,0⟩⟩,⟨2130706428,.tube ⟨2,0,0⟩⟩,⟨2130706403,.tube ⟨0,0,0⟩⟩,⟨2130706432,.tube ⟨0,0,1⟩⟩]⟩,⟨4,2,[⟨1,.tube ⟨1,0,0⟩⟩]⟩],[⟨0,4,[]⟩,⟨2,3,[]⟩,⟨4,1,[]⟩],[⟨0,3,[]⟩,⟨2,2,[]⟩,⟨4,0,[]⟩],[⟨0,2,[]⟩,⟨2,1,[]⟩,⟨4,0,[]⟩]]⟩,18448743729518,0⟩,
  ⟨⟨⟨6,4,[⟨⟨4,0,0⟩,2130706431⟩,⟨⟨2,1,0⟩,1⟩]⟩,.regular,10,1,[(0,0),(0,0),(0,0),(0,0),(0,1),(1,1),(1,1),(1,2),(2,3),(3,3),(3,4),(4,5),(5,6),(6,7),(7,8)],[[⟨0,5,[⟨1,.earlier 0⟩,⟨2130706431,.tube ⟨4,0,0⟩⟩,⟨2130706403,.tube ⟨0,0,0⟩⟩,⟨20,.tube ⟨1,0,0⟩⟩,⟨2130706421,.tube ⟨2,0,0⟩⟩,⟨6,.tube ⟨3,0,0⟩⟩]⟩,⟨2,4,[⟨2130706432,.tube ⟨0,0,1⟩⟩,⟨2130706417,.tube ⟨0,0,0⟩⟩,⟨1,.tube ⟨3,0,0⟩⟩,⟨10,.tube ⟨1,0,0⟩⟩,⟨2130706429,.tube ⟨2,0,0⟩⟩]⟩,⟨4,2,[⟨1,.tube ⟨1,0,0⟩⟩,⟨2130706429,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,5,[⟨4,.earlier 0⟩]⟩,⟨2,4,[⟨4,.earlier 0⟩]⟩,⟨4,2,[⟨4,.earlier 0⟩]⟩],[⟨0,4,[]⟩,⟨2,3,[]⟩,⟨4,1,[]⟩],[⟨0,3,[]⟩,⟨2,2,[]⟩,⟨4,0,[]⟩],[⟨0,2,[]⟩,⟨2,1,[]⟩,⟨4,0,[]⟩]]⟩,19337442856671,0⟩,
  ⟨⟨⟨2,4,[⟨⟨1,0,1⟩,1⟩]⟩,.weighted,6,0,[(0,0),(0,3),(0,4),(0,7),(0,10),(0,13),(0,16),(0,18),(0,21),(0,25),(0,28),(0,31),(0,34),(0,38),(0,42)],[[⟨0,5,[⟨2130706432,.tube ⟨1,1,0⟩⟩,⟨1,.tube ⟨0,1,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706432,.tube ⟨0,0,1⟩⟩]⟩,⟨1,4,[⟨2130706432,.tube ⟨1,1,0⟩⟩,⟨1,.tube ⟨0,1,0⟩⟩,⟨1,.tube ⟨2,0,0⟩⟩,⟨2130706432,.earlier 2⟩,⟨2130706432,.tube ⟨0,0,1⟩⟩]⟩,⟨4,3,[⟨1,.tube ⟨0,1,0⟩⟩]⟩],[⟨0,5,[⟨2130706432,.tube ⟨1,1,0⟩⟩,⟨2,.tube ⟨0,1,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706431,.tube ⟨0,0,1⟩⟩]⟩,⟨1,4,[⟨2130706432,.tube ⟨1,1,0⟩⟩,⟨2,.tube ⟨0,1,0⟩⟩,⟨2,.tube ⟨2,0,0⟩⟩,⟨2130706432,.earlier 2⟩,⟨2130706432,.tube ⟨0,0,1⟩⟩,⟨2130706432,.tube ⟨3,0,0⟩⟩,⟨2130706432,.tube ⟨1,0,0⟩⟩,⟨1,.earlier 1⟩]⟩,⟨4,3,[⟨1,.tube ⟨0,1,0⟩⟩]⟩],[⟨0,5,[⟨2130706432,.tube ⟨1,1,0⟩⟩,⟨3,.tube ⟨0,1,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706430,.tube ⟨0,0,1⟩⟩]⟩,⟨2,4,[⟨2130706432,.tube ⟨1,1,0⟩⟩,⟨3,.tube ⟨0,1,0⟩⟩,⟨2,.tube ⟨2,0,0⟩⟩,⟨2130706432,.earlier 2⟩,⟨1065353216,.tube ⟨3,0,0⟩⟩,⟨1065353215,.tube ⟨1,0,0⟩⟩,⟨1065353217,.earlier 1⟩,⟨1065353215,.tube ⟨0,0,1⟩⟩]⟩,⟨4,3,[⟨1,.tube ⟨0,1,0⟩⟩]⟩],[⟨0,5,[⟨2130706432,.tube ⟨1,1,0⟩⟩,⟨4,.tube ⟨0,1,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706429,.tube ⟨0,0,1⟩⟩]⟩,⟨2,4,[⟨2130706432,.tube ⟨1,1,0⟩⟩,⟨4,.tube ⟨0,1,0⟩⟩,⟨1065353219,.tube ⟨2,0,0⟩⟩,⟨2130706432,.earlier 2⟩,⟨1065353217,.tube ⟨0,0,0⟩⟩,⟨1065353216,.tube ⟨3,0,0⟩⟩,⟨2130706430,.tube ⟨1,0,0⟩⟩,⟨1065353217,.earlier 1⟩,⟨1065353215,.tube ⟨0,0,1⟩⟩]⟩,⟨4,3,[⟨1,.tube ⟨0,1,0⟩⟩,⟨2130706432,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,5,[⟨2130706432,.tube ⟨1,1,0⟩⟩,⟨5,.tube ⟨0,1,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706428,.tube ⟨0,0,1⟩⟩]⟩,⟨1,4,[⟨2130706432,.tube ⟨1,1,0⟩⟩,⟨5,.tube ⟨0,1,0⟩⟩,⟨10,.tube ⟨0,0,0⟩⟩,⟨5,.tube ⟨2,0,0⟩⟩,⟨2130706432,.earlier 2⟩,⟨2130706432,.tube ⟨0,0,1⟩⟩,⟨2130706432,.tube ⟨3,0,0⟩⟩,⟨2130706423,.tube ⟨1,0,0⟩⟩,⟨1065353217,.earlier 1⟩,⟨1065353217,.earlier 0⟩]⟩,⟨4,3,[⟨1,.tube ⟨0,1,0⟩⟩,⟨2130706431,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,5,[⟨2130706432,.tube ⟨1,1,0⟩⟩,⟨6,.tube ⟨0,1,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706427,.tube ⟨0,0,1⟩⟩]⟩,⟨1,4,[⟨2130706432,.tube ⟨1,1,0⟩⟩,⟨6,.tube ⟨0,1,0⟩⟩,⟨20,.tube ⟨0,0,0⟩⟩,⟨6,.tube ⟨2,0,0⟩⟩,⟨2130706432,.earlier 2⟩,⟨2130706432,.tube ⟨0,0,1⟩⟩,⟨2130706432,.tube ⟨3,0,0⟩⟩,⟨2130706418,.tube ⟨1,0,0⟩⟩,⟨1,.earlier 1⟩]⟩,⟨4,3,[⟨1,.tube ⟨0,1,0⟩⟩]⟩],[⟨0,5,[⟨2130706432,.tube ⟨1,1,0⟩⟩,⟨7,.tube ⟨0,1,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706426,.tube ⟨0,0,1⟩⟩]⟩,⟨1,4,[⟨2130706432,.tube ⟨1,1,0⟩⟩,⟨7,.tube ⟨0,1,0⟩⟩,⟨2130706412,.tube ⟨0,0,0⟩⟩,⟨1,.tube ⟨2,0,0⟩⟩,⟨2130706432,.earlier 2⟩,⟨2130706432,.tube ⟨0,0,1⟩⟩]⟩],[⟨0,0,[]⟩],[⟨0,0,[]⟩]]⟩,22080043701771,0⟩,
  ⟨⟨⟨4,4,[⟨⟨4,0,0⟩,1⟩]⟩,.regular,10,1,[(0,0),(0,1),(1,1),(1,1),(1,2),(2,2),(2,3),(3,3),(3,4),(4,5),(5,6),(6,7),(7,8),(8,9),(9,10)],[[⟨0,5,[⟨1,.tube ⟨4,0,0⟩⟩,⟨1,.tube ⟨0,0,0⟩⟩,⟨2130706432,.tube ⟨1,0,0⟩⟩,⟨1,.tube ⟨2,0,0⟩⟩,⟨2130706432,.tube ⟨3,0,0⟩⟩]⟩,⟨2,4,[⟨1065353217,.earlier 2⟩,⟨1,.tube ⟨2,0,0⟩⟩,⟨1065353216,.tube ⟨3,0,0⟩⟩,⟨1065353215,.tube ⟨1,0,0⟩⟩,⟨1065353217,.tube ⟨0,0,1⟩⟩,⟨1,.tube ⟨0,0,0⟩⟩]⟩,⟨3,3,[⟨1065353217,.tube ⟨2,0,0⟩⟩,⟨1065353216,.earlier 3⟩,⟨2130706432,.tube ⟨1,0,0⟩⟩,⟨1065353217,.earlier 2⟩,⟨1,.tube ⟨0,0,0⟩⟩]⟩,⟨4,1,[⟨1,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,5,[⟨1,.tube ⟨4,0,0⟩⟩,⟨5,.tube ⟨0,0,0⟩⟩,⟨2130706429,.tube ⟨1,0,0⟩⟩,⟨3,.tube ⟨2,0,0⟩⟩,⟨2130706431,.tube ⟨3,0,0⟩⟩]⟩,⟨2,4,[⟨1065353217,.earlier 2⟩,⟨1065353218,.tube ⟨2,0,0⟩⟩,⟨1065353216,.tube ⟨3,0,0⟩⟩,⟨2130706430,.tube ⟨1,0,0⟩⟩,⟨1065353220,.tube ⟨0,0,0⟩⟩,⟨1065353217,.tube ⟨0,0,1⟩⟩]⟩,⟨3,3,[⟨1065353217,.tube ⟨2,0,0⟩⟩,⟨1065353216,.earlier 3⟩,⟨1065353215,.tube ⟨1,0,0⟩⟩,⟨1065353217,.earlier 2⟩,⟨1065353219,.tube ⟨0,0,0⟩⟩]⟩,⟨4,1,[⟨1,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,4,[⟨1065353216,.earlier 1⟩,⟨1065353217,.earlier 2⟩]⟩,⟨2,3,[⟨1065353216,.earlier 1⟩,⟨1065353217,.earlier 2⟩]⟩,⟨3,2,[⟨1065353216,.earlier 1⟩,⟨1065353217,.earlier 2⟩]⟩,⟨4,0,[⟨1065353216,.earlier 1⟩,⟨1065353217,.earlier 2⟩]⟩],[⟨0,3,[]⟩,⟨2,2,[]⟩,⟨3,1,[]⟩,⟨4,0,[]⟩],[⟨0,2,[]⟩,⟨2,1,[]⟩,⟨3,0,[]⟩],[⟨0,1,[]⟩,⟨2,0,[]⟩],[⟨0,0,[]⟩]]⟩,11805102986609,0⟩],.weight,[⟨2,⟨0,2,0⟩,[⟨1,.earlier 4⟩]⟩,⟨2,⟨1,0,1⟩,[⟨1,.earlier 1⟩]⟩,⟨3,⟨2,1,0⟩,[⟨1,.earlier 3⟩]⟩,⟨3,⟨0,2,0⟩,[⟨1,.earlier 4⟩]⟩,⟨3,⟨1,0,1⟩,[⟨1,.earlier 1⟩]⟩,⟨4,⟨4,0,0⟩,[⟨1,.earlier 0⟩]⟩,⟨4,⟨2,1,0⟩,[⟨1,.earlier 3⟩]⟩,⟨4,⟨0,2,0⟩,[⟨1,.earlier 4⟩]⟩,⟨4,⟨1,0,1⟩,[⟨1,.earlier 1⟩]⟩,⟨5,⟨4,0,0⟩,[⟨1,.earlier 0⟩]⟩,⟨5,⟨2,1,0⟩,[⟨1,.earlier 3⟩]⟩,⟨5,⟨0,2,0⟩,[⟨1,.earlier 4⟩]⟩,⟨5,⟨1,0,1⟩,[⟨1,.earlier 1⟩]⟩,⟨6,⟨4,0,0⟩,[⟨1065353216,.earlier 2⟩,⟨1065353217,.earlier 3⟩]⟩,⟨6,⟨2,1,0⟩,[⟨1,.earlier 3⟩]⟩,⟨6,⟨0,2,0⟩,[⟨1,.earlier 4⟩]⟩,⟨6,⟨1,0,1⟩,[⟨1,.earlier 1⟩]⟩,⟨7,⟨2,1,0⟩,[⟨1,.earlier 3⟩]⟩,⟨7,⟨0,2,0⟩,[⟨1,.earlier 4⟩]⟩,⟨7,⟨1,0,1⟩,[⟨1,.earlier 1⟩]⟩,⟨8,⟨0,2,0⟩,[⟨1,.earlier 4⟩]⟩,⟨8,⟨1,0,1⟩,[⟨1,.earlier 1⟩]⟩]⟩
private theorem ten_0_p0_1c : Cover 0 1349996 1387497 := Cover.cell ten_0_p0_1 (by decide +kernel)

private def ten_0_p0_2 : Panel := .one ⟨29912,13385,28171,749,4704,15673519895345689,[13722697294590448,14086139412987562,14425383130534127,14744741509676755,15029740795137325,15271428400062840,15463761046477993,15601216782730786,15679208152385188,15694364031868988,15644383464065090,15528062277281473,15344908025555984,15094615814143329,14777029437764030]⟩ ⟨[
  ⟨⟨⟨2,4,[⟨⟨0,2,0⟩,1⟩]⟩,.regular,10,4,[(0,0),(0,1),(0,2),(0,2),(0,2),(0,3),(0,4),(1,5),(2,6),(2,7),(2,8),(3,9),(4,10),(5,11),(6,12)],[[⟨0,5,[⟨1,.tube ⟨2,0,0⟩⟩,⟨1,.tube ⟨0,2,0⟩⟩,⟨2130706432,.tube ⟨1,1,0⟩⟩]⟩,⟨3,3,[⟨1,.tube ⟨2,0,0⟩⟩]⟩],[⟨0,5,[⟨1,.tube ⟨2,0,0⟩⟩,⟨1,.tube ⟨0,2,0⟩⟩,⟨2130706432,.tube ⟨1,1,0⟩⟩]⟩,⟨4,3,[⟨1,.tube ⟨2,0,0⟩⟩]⟩],[⟨0,5,[⟨1,.tube ⟨2,0,0⟩⟩,⟨1,.tube ⟨0,2,0⟩⟩,⟨2130706432,.tube ⟨1,1,0⟩⟩]⟩],[⟨0,5,[⟨1,.tube ⟨2,0,0⟩⟩,⟨1,.tube ⟨0,2,0⟩⟩,⟨2130706432,.tube ⟨1,1,0⟩⟩]⟩],[⟨0,5,[⟨1,.tube ⟨2,0,0⟩⟩,⟨1,.tube ⟨0,2,0⟩⟩,⟨2130706432,.tube ⟨1,1,0⟩⟩]⟩],[⟨0,5,[⟨1,.tube ⟨2,0,0⟩⟩,⟨1,.tube ⟨0,2,0⟩⟩,⟨2130706432,.tube ⟨1,1,0⟩⟩]⟩,⟨3,4,[⟨2130706429,.tube ⟨2,0,0⟩⟩,⟨10,.tube ⟨1,0,0⟩⟩,⟨1,.tube ⟨3,0,0⟩⟩,⟨2130706413,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,5,[⟨1,.tube ⟨2,0,0⟩⟩,⟨1,.tube ⟨0,2,0⟩⟩,⟨2130706432,.tube ⟨1,1,0⟩⟩]⟩,⟨3,3,[⟨1,.tube ⟨2,0,0⟩⟩,⟨2130706427,.tube ⟨1,0,0⟩⟩]⟩],[⟨0,4,[]⟩,⟨3,2,[]⟩],[⟨0,3,[]⟩,⟨3,1,[]⟩]]⟩,18280425163475,0⟩,
  ⟨⟨⟨3,4,[⟨⟨2,1,0⟩,1⟩]⟩,.regular,10,3,[(0,0),(0,1),(0,1),(0,1),(0,2),(1,3),(1,3),(1,4),(2,5),(3,6),(3,7),(4,8),(5,9),(6,10),(7,11)],[[⟨0,5,[⟨3,.tube ⟨3,0,0⟩⟩,⟨1,.tube ⟨1,0,0⟩⟩,⟨2130706431,.tube ⟨2,0,0⟩⟩,⟨2130706432,.tube ⟨2,1,0⟩⟩,⟨2130706432,.tube ⟨0,1,0⟩⟩,⟨1,.tube ⟨1,1,0⟩⟩]⟩,⟨2,4,[⟨1,.tube ⟨3,0,0⟩⟩,⟨1,.tube ⟨1,0,0⟩⟩,⟨2130706432,.tube ⟨2,0,0⟩⟩,⟨2130706432,.tube ⟨0,0,1⟩⟩]⟩,⟨4,2,[⟨1,.tube ⟨1,0,0⟩⟩]⟩],[⟨0,5,[⟨3,.tube ⟨3,0,0⟩⟩,⟨3,.tube ⟨1,0,0⟩⟩,⟨2130706429,.tube ⟨2,0,0⟩⟩,⟨2130706432,.tube ⟨2,1,0⟩⟩,⟨2130706430,.tube ⟨0,1,0⟩⟩,⟨2,.tube ⟨1,1,0⟩⟩]⟩,⟨3,4,[⟨2130706431,.tube ⟨2,0,0⟩⟩,⟨1,.tube ⟨3,0,0⟩⟩,⟨3,.tube ⟨1,0,0⟩⟩,⟨2130706430,.tube ⟨0,0,1⟩⟩]⟩],[⟨0,5,[⟨3,.tube ⟨3,0,0⟩⟩,⟨6,.tube ⟨1,0,0⟩⟩,⟨2130706427,.tube ⟨2,0,0⟩⟩,⟨2130706432,.tube ⟨2,1,0⟩⟩,⟨2130706427,.tube ⟨0,1,0⟩⟩,⟨3,.tube ⟨1,1,0⟩⟩]⟩,⟨4,4,[⟨1,.tube ⟨1,0,0⟩⟩,⟨2130706432,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,5,[⟨3,.tube ⟨3,0,0⟩⟩,⟨10,.tube ⟨1,0,0⟩⟩,⟨2130706425,.tube ⟨2,0,0⟩⟩,⟨2130706432,.tube ⟨2,1,0⟩⟩,⟨2130706423,.tube ⟨0,1,0⟩⟩,⟨4,.tube ⟨1,1,0⟩⟩]⟩,⟨4,3,[⟨1,.tube ⟨1,0,0⟩⟩,⟨2130706431,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,5,[⟨3,.tube ⟨3,0,0⟩⟩,⟨15,.tube ⟨1,0,0⟩⟩,⟨2130706423,.tube ⟨2,0,0⟩⟩,⟨2130706432,.tube ⟨2,1,0⟩⟩,⟨2130706418,.tube ⟨0,1,0⟩⟩,⟨5,.tube ⟨1,1,0⟩⟩]⟩,⟨2,4,[⟨1,.tube ⟨3,0,0⟩⟩,⟨15,.tube ⟨1,0,0⟩⟩,⟨2130706428,.tube ⟨2,0,0⟩⟩,⟨2130706403,.tube ⟨0,0,0⟩⟩,⟨2130706432,.tube ⟨0,0,1⟩⟩]⟩,⟨4,2,[⟨1,.tube ⟨1,0,0⟩⟩]⟩],[⟨0,4,[]⟩,⟨2,3,[]⟩,⟨4,1,[]⟩],[⟨0,3,[]⟩,⟨2,2,[]⟩,⟨4,0,[]⟩],[⟨0,2,[]⟩,⟨2,1,[]⟩,⟨4,0,[]⟩]]⟩,13568669044938,0⟩,
  ⟨⟨⟨6,4,[⟨⟨4,0,0⟩,2130706431⟩,⟨⟨2,1,0⟩,1⟩]⟩,.regular,10,1,[(0,0),(0,0),(0,0),(0,0),(0,1),(1,1),(1,1),(1,2),(2,3),(3,3),(3,4),(4,5),(5,6),(6,7),(7,8)],[[⟨0,5,[⟨1,.earlier 0⟩,⟨2130706431,.tube ⟨4,0,0⟩⟩,⟨2130706403,.tube ⟨0,0,0⟩⟩,⟨20,.tube ⟨1,0,0⟩⟩,⟨2130706421,.tube ⟨2,0,0⟩⟩,⟨6,.tube ⟨3,0,0⟩⟩]⟩,⟨2,4,[⟨2130706432,.tube ⟨0,0,1⟩⟩,⟨2130706417,.tube ⟨0,0,0⟩⟩,⟨1,.tube ⟨3,0,0⟩⟩,⟨10,.tube ⟨1,0,0⟩⟩,⟨2130706429,.tube ⟨2,0,0⟩⟩]⟩,⟨4,2,[⟨1,.tube ⟨1,0,0⟩⟩,⟨2130706429,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,5,[⟨4,.earlier 0⟩]⟩,⟨2,4,[⟨4,.earlier 0⟩]⟩,⟨4,2,[⟨4,.earlier 0⟩]⟩],[⟨0,4,[]⟩,⟨2,3,[]⟩,⟨4,1,[]⟩],[⟨0,3,[]⟩,⟨2,2,[]⟩,⟨4,0,[]⟩],[⟨0,2,[]⟩,⟨2,1,[]⟩,⟨4,0,[]⟩]]⟩,21331396979824,0⟩,
  ⟨⟨⟨2,4,[⟨⟨1,0,1⟩,1⟩]⟩,.weighted,6,0,[(0,0),(0,3),(0,4),(0,7),(0,10),(0,13),(0,16),(0,18),(0,21),(0,25),(0,28),(0,31),(0,34),(0,38),(0,42)],[[⟨0,5,[⟨2130706432,.tube ⟨1,1,0⟩⟩,⟨1,.tube ⟨0,1,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706432,.tube ⟨0,0,1⟩⟩]⟩,⟨1,4,[⟨2130706432,.tube ⟨1,1,0⟩⟩,⟨1,.tube ⟨0,1,0⟩⟩,⟨1,.tube ⟨2,0,0⟩⟩,⟨2130706432,.earlier 2⟩,⟨2130706432,.tube ⟨0,0,1⟩⟩]⟩,⟨4,3,[⟨1,.tube ⟨0,1,0⟩⟩]⟩],[⟨0,5,[⟨2130706432,.tube ⟨1,1,0⟩⟩,⟨2,.tube ⟨0,1,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706431,.tube ⟨0,0,1⟩⟩]⟩,⟨1,4,[⟨2130706432,.tube ⟨1,1,0⟩⟩,⟨2,.tube ⟨0,1,0⟩⟩,⟨2,.tube ⟨2,0,0⟩⟩,⟨2130706432,.earlier 2⟩,⟨2130706432,.tube ⟨0,0,1⟩⟩,⟨2130706432,.tube ⟨3,0,0⟩⟩,⟨2130706432,.tube ⟨1,0,0⟩⟩,⟨1,.earlier 1⟩]⟩,⟨4,3,[⟨1,.tube ⟨0,1,0⟩⟩]⟩],[⟨0,5,[⟨2130706432,.tube ⟨1,1,0⟩⟩,⟨3,.tube ⟨0,1,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706430,.tube ⟨0,0,1⟩⟩]⟩,⟨2,4,[⟨2130706432,.tube ⟨1,1,0⟩⟩,⟨3,.tube ⟨0,1,0⟩⟩,⟨2,.tube ⟨2,0,0⟩⟩,⟨2130706432,.earlier 2⟩,⟨1065353216,.tube ⟨3,0,0⟩⟩,⟨1065353215,.tube ⟨1,0,0⟩⟩,⟨1065353217,.earlier 1⟩,⟨1065353215,.tube ⟨0,0,1⟩⟩]⟩,⟨4,3,[⟨1,.tube ⟨0,1,0⟩⟩]⟩],[⟨0,5,[⟨2130706432,.tube ⟨1,1,0⟩⟩,⟨4,.tube ⟨0,1,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706429,.tube ⟨0,0,1⟩⟩]⟩,⟨2,4,[⟨2130706432,.tube ⟨1,1,0⟩⟩,⟨4,.tube ⟨0,1,0⟩⟩,⟨1065353219,.tube ⟨2,0,0⟩⟩,⟨2130706432,.earlier 2⟩,⟨1065353217,.tube ⟨0,0,0⟩⟩,⟨1065353216,.tube ⟨3,0,0⟩⟩,⟨2130706430,.tube ⟨1,0,0⟩⟩,⟨1065353217,.earlier 1⟩,⟨1065353215,.tube ⟨0,0,1⟩⟩]⟩,⟨4,3,[⟨1,.tube ⟨0,1,0⟩⟩,⟨2130706432,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,5,[⟨2130706432,.tube ⟨1,1,0⟩⟩,⟨5,.tube ⟨0,1,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706428,.tube ⟨0,0,1⟩⟩]⟩,⟨1,4,[⟨2130706432,.tube ⟨1,1,0⟩⟩,⟨5,.tube ⟨0,1,0⟩⟩,⟨10,.tube ⟨0,0,0⟩⟩,⟨5,.tube ⟨2,0,0⟩⟩,⟨2130706432,.earlier 2⟩,⟨2130706432,.tube ⟨0,0,1⟩⟩,⟨2130706432,.tube ⟨3,0,0⟩⟩,⟨2130706423,.tube ⟨1,0,0⟩⟩,⟨1065353217,.earlier 1⟩,⟨1065353217,.earlier 0⟩]⟩,⟨4,3,[⟨1,.tube ⟨0,1,0⟩⟩,⟨2130706431,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,5,[⟨2130706432,.tube ⟨1,1,0⟩⟩,⟨6,.tube ⟨0,1,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706427,.tube ⟨0,0,1⟩⟩]⟩,⟨1,4,[⟨2130706432,.tube ⟨1,1,0⟩⟩,⟨6,.tube ⟨0,1,0⟩⟩,⟨20,.tube ⟨0,0,0⟩⟩,⟨6,.tube ⟨2,0,0⟩⟩,⟨2130706432,.earlier 2⟩,⟨2130706432,.tube ⟨0,0,1⟩⟩,⟨2130706432,.tube ⟨3,0,0⟩⟩,⟨2130706418,.tube ⟨1,0,0⟩⟩,⟨1,.earlier 1⟩]⟩,⟨4,3,[⟨1,.tube ⟨0,1,0⟩⟩]⟩],[⟨0,5,[⟨2130706432,.tube ⟨1,1,0⟩⟩,⟨7,.tube ⟨0,1,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706426,.tube ⟨0,0,1⟩⟩]⟩,⟨1,4,[⟨2130706432,.tube ⟨1,1,0⟩⟩,⟨7,.tube ⟨0,1,0⟩⟩,⟨2130706412,.tube ⟨0,0,0⟩⟩,⟨1,.tube ⟨2,0,0⟩⟩,⟨2130706432,.earlier 2⟩,⟨2130706432,.tube ⟨0,0,1⟩⟩]⟩],[⟨0,0,[]⟩],[⟨0,0,[]⟩]]⟩,22205480899489,0⟩,
  ⟨⟨⟨4,4,[⟨⟨4,0,0⟩,1⟩]⟩,.regular,10,1,[(0,0),(0,1),(1,1),(1,1),(1,2),(2,2),(2,3),(3,3),(3,4),(4,5),(5,6),(6,7),(7,8),(8,9),(9,10)],[[⟨0,5,[⟨1,.tube ⟨4,0,0⟩⟩,⟨1,.tube ⟨0,0,0⟩⟩,⟨2130706432,.tube ⟨1,0,0⟩⟩,⟨1,.tube ⟨2,0,0⟩⟩,⟨2130706432,.tube ⟨3,0,0⟩⟩]⟩,⟨2,4,[⟨1065353217,.earlier 2⟩,⟨1,.tube ⟨2,0,0⟩⟩,⟨1065353216,.tube ⟨3,0,0⟩⟩,⟨1065353215,.tube ⟨1,0,0⟩⟩,⟨1065353217,.tube ⟨0,0,1⟩⟩,⟨1,.tube ⟨0,0,0⟩⟩]⟩,⟨3,3,[⟨1065353217,.tube ⟨2,0,0⟩⟩,⟨1065353216,.earlier 3⟩,⟨2130706432,.tube ⟨1,0,0⟩⟩,⟨1065353217,.earlier 2⟩,⟨1,.tube ⟨0,0,0⟩⟩]⟩,⟨4,1,[⟨1,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,5,[⟨1,.tube ⟨4,0,0⟩⟩,⟨5,.tube ⟨0,0,0⟩⟩,⟨2130706429,.tube ⟨1,0,0⟩⟩,⟨3,.tube ⟨2,0,0⟩⟩,⟨2130706431,.tube ⟨3,0,0⟩⟩]⟩,⟨2,4,[⟨1065353217,.earlier 2⟩,⟨1065353218,.tube ⟨2,0,0⟩⟩,⟨1065353216,.tube ⟨3,0,0⟩⟩,⟨2130706430,.tube ⟨1,0,0⟩⟩,⟨1065353220,.tube ⟨0,0,0⟩⟩,⟨1065353217,.tube ⟨0,0,1⟩⟩]⟩,⟨3,3,[⟨1065353217,.tube ⟨2,0,0⟩⟩,⟨1065353216,.earlier 3⟩,⟨1065353215,.tube ⟨1,0,0⟩⟩,⟨1065353217,.earlier 2⟩,⟨1065353219,.tube ⟨0,0,0⟩⟩]⟩,⟨4,1,[⟨1,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,4,[⟨1065353216,.earlier 1⟩,⟨1065353217,.earlier 2⟩]⟩,⟨2,3,[⟨1065353216,.earlier 1⟩,⟨1065353217,.earlier 2⟩]⟩,⟨3,2,[⟨1065353216,.earlier 1⟩,⟨1065353217,.earlier 2⟩]⟩,⟨4,0,[⟨1065353216,.earlier 1⟩,⟨1065353217,.earlier 2⟩]⟩],[⟨0,3,[]⟩,⟨2,2,[]⟩,⟨3,1,[]⟩,⟨4,0,[]⟩],[⟨0,2,[]⟩,⟨2,1,[]⟩,⟨3,0,[]⟩],[⟨0,1,[]⟩,⟨2,0,[]⟩],[⟨0,0,[]⟩]]⟩,5821046100789,0⟩],.weight,[⟨2,⟨0,2,0⟩,[⟨1,.earlier 4⟩]⟩,⟨2,⟨1,0,1⟩,[⟨1,.earlier 1⟩]⟩,⟨3,⟨2,1,0⟩,[⟨1,.earlier 3⟩]⟩,⟨3,⟨0,2,0⟩,[⟨1,.earlier 4⟩]⟩,⟨3,⟨1,0,1⟩,[⟨1,.earlier 1⟩]⟩,⟨4,⟨4,0,0⟩,[⟨1,.earlier 0⟩]⟩,⟨4,⟨2,1,0⟩,[⟨1,.earlier 3⟩]⟩,⟨4,⟨0,2,0⟩,[⟨1,.earlier 4⟩]⟩,⟨4,⟨1,0,1⟩,[⟨1,.earlier 1⟩]⟩,⟨5,⟨4,0,0⟩,[⟨1,.earlier 0⟩]⟩,⟨5,⟨2,1,0⟩,[⟨1,.earlier 3⟩]⟩,⟨5,⟨0,2,0⟩,[⟨1,.earlier 4⟩]⟩,⟨5,⟨1,0,1⟩,[⟨1,.earlier 1⟩]⟩,⟨6,⟨4,0,0⟩,[⟨1065353216,.earlier 2⟩,⟨1065353217,.earlier 3⟩]⟩,⟨6,⟨2,1,0⟩,[⟨1,.earlier 3⟩]⟩,⟨6,⟨0,2,0⟩,[⟨1,.earlier 4⟩]⟩,⟨6,⟨1,0,1⟩,[⟨1,.earlier 1⟩]⟩,⟨7,⟨2,1,0⟩,[⟨1,.earlier 3⟩]⟩,⟨7,⟨0,2,0⟩,[⟨1,.earlier 4⟩]⟩,⟨7,⟨1,0,1⟩,[⟨1,.earlier 1⟩]⟩,⟨8,⟨0,2,0⟩,[⟨1,.earlier 4⟩]⟩,⟨8,⟨1,0,1⟩,[⟨1,.earlier 1⟩]⟩]⟩
private theorem ten_0_p0_2c : Cover 0 1387498 1424999 := Cover.cell ten_0_p0_2 (by decide +kernel)

theorem ten_0_p0 : Cover 0 1310710 1424999 := (Cover.join ten_0_p0_0c (Cover.join ten_0_p0_1c ten_0_p0_2c))

end Scalar7109.Biv
end UnitCrestIndex0Part0

section UnitCrestIndex1Part0
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 56000000
set_option maxRecDepth 32000
open Aster71
namespace Scalar7109.Biv
private def ten_1_p0_0 : Panel := .one ⟨34218,15344,31859,874,5379,25918454712544838,[22861689872322540,23470200007139407,24038764488667271,24562436941321408,25018789437468685,25396704485378308,25685554098913786,25875971419396834,25960594266088169,25934254503884127,25793882010456703,25538194038327221,25166387662036869,24677959808821202,24073836677113577]⟩ ⟨[
  ⟨⟨⟨5,4,[⟨⟨4,0,0⟩,1⟩,⟨⟨2,1,0⟩,2130706432⟩,⟨⟨0,2,0⟩,1⟩,⟨⟨1,0,1⟩,1⟩]⟩,.regular,10,3,[(0,0),(0,0),(0,0),(0,0),(0,1),(0,1),(0,2),(0,3),(1,4),(1,4),(2,5),(3,6),(4,7),(4,8),(5,9)],[[⟨0,5,[⟨10,.tube ⟨2,0,0⟩⟩,⟨2130706428,.tube ⟨1,1,0⟩⟩,⟨10,.tube ⟨0,1,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706429,.tube ⟨0,0,1⟩⟩,⟨1,.tube ⟨0,2,0⟩⟩,⟨2130706428,.tube ⟨3,0,0⟩⟩,⟨2130706423,.tube ⟨1,0,0⟩⟩,⟨1,.tube ⟨2,1,0⟩⟩,⟨1,.tube ⟨4,0,0⟩⟩,⟨5,.tube ⟨0,0,0⟩⟩]⟩,⟨1,4,[⟨4,.tube ⟨2,0,0⟩⟩,⟨4,.tube ⟨0,0,0⟩⟩,⟨2130706432,.tube ⟨1,1,0⟩⟩,⟨4,.tube ⟨0,1,0⟩⟩,⟨2130706432,.tube ⟨0,0,1⟩⟩,⟨2130706432,.tube ⟨3,0,0⟩⟩,⟨2130706427,.tube ⟨1,0,0⟩⟩]⟩,⟨4,3,[⟨1,.tube ⟨2,0,0⟩⟩,⟨1,.tube ⟨0,1,0⟩⟩,⟨2130706430,.tube ⟨1,0,0⟩⟩,⟨3,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,5,[⟨40,.tube ⟨2,0,0⟩⟩,⟨2130706413,.tube ⟨1,1,0⟩⟩,⟨50,.tube ⟨0,1,0⟩⟩,⟨4,.tube ⟨1,0,1⟩⟩,⟨2130706413,.tube ⟨0,0,1⟩⟩,⟨4,.tube ⟨0,2,0⟩⟩,⟨2130706418,.tube ⟨3,0,0⟩⟩,⟨2130706383,.tube ⟨1,0,0⟩⟩,⟨3,.tube ⟨2,1,0⟩⟩,⟨2,.tube ⟨4,0,0⟩⟩,⟨30,.tube ⟨0,0,0⟩⟩]⟩,⟨2,4,[⟨16,.tube ⟨2,0,0⟩⟩,⟨2130706429,.tube ⟨1,1,0⟩⟩,⟨20,.tube ⟨0,1,0⟩⟩,⟨24,.tube ⟨0,0,0⟩⟩,⟨2130706430,.tube ⟨3,0,0⟩⟩,⟨2130706403,.tube ⟨1,0,0⟩⟩,⟨2130706428,.tube ⟨0,0,1⟩⟩]⟩],[⟨0,5,[⟨100,.tube ⟨2,0,0⟩⟩,⟨2130706383,.tube ⟨1,1,0⟩⟩,⟨150,.tube ⟨0,1,0⟩⟩,⟨10,.tube ⟨1,0,1⟩⟩,⟨2130706373,.tube ⟨0,0,1⟩⟩,⟨10,.tube ⟨0,2,0⟩⟩,⟨2130706403,.tube ⟨3,0,0⟩⟩,⟨2130706283,.tube ⟨1,0,0⟩⟩,⟨6,.tube ⟨2,1,0⟩⟩,⟨3,.tube ⟨4,0,0⟩⟩,⟨105,.tube ⟨0,0,0⟩⟩]⟩,⟨3,4,[⟨40,.tube ⟨2,0,0⟩⟩,⟨2130706423,.tube ⟨1,1,0⟩⟩,⟨60,.tube ⟨0,1,0⟩⟩,⟨2130706427,.tube ⟨3,0,0⟩⟩,⟨2130706343,.tube ⟨1,0,0⟩⟩,⟨84,.tube ⟨0,0,0⟩⟩,⟨2130706418,.tube ⟨0,0,1⟩⟩]⟩],[⟨0,5,[⟨140,.tube ⟨2,0,0⟩⟩,⟨2130706333,.tube ⟨1,1,0⟩⟩,⟨350,.tube ⟨0,1,0⟩⟩,⟨20,.tube ⟨1,0,1⟩⟩,⟨2130706293,.tube ⟨0,0,1⟩⟩,⟨20,.tube ⟨0,2,0⟩⟩,⟨2130706403,.tube ⟨3,0,0⟩⟩,⟨2130706223,.tube ⟨1,0,0⟩⟩,⟨10,.tube ⟨2,1,0⟩⟩]⟩,⟨4,4,[⟨20,.tube ⟨2,0,0⟩⟩,⟨20,.tube ⟨0,1,0⟩⟩,⟨2130706323,.tube ⟨1,0,0⟩⟩]⟩],[⟨0,5,[⟨35,.tube ⟨2,0,0⟩⟩,⟨2130706363,.tube ⟨1,1,0⟩⟩,⟨280,.tube ⟨0,1,0⟩⟩,⟨35,.tube ⟨1,0,1⟩⟩,⟨2130706153,.tube ⟨0,0,1⟩⟩,⟨35,.tube ⟨0,2,0⟩⟩]⟩,⟨1,4,[⟨35,.tube ⟨2,0,0⟩⟩,⟨2130705453,.tube ⟨0,0,0⟩⟩,⟨2130706398,.tube ⟨1,1,0⟩⟩,⟨280,.tube ⟨0,1,0⟩⟩,⟨2130706398,.tube ⟨0,0,1⟩⟩]⟩,⟨4,3,[⟨35,.tube ⟨2,0,0⟩⟩,⟨35,.tube ⟨0,1,0⟩⟩]⟩],[⟨0,4,[]⟩,⟨1,3,[]⟩,⟨4,2,[]⟩]]⟩,21073635469567,0⟩,
  ⟨⟨⟨8,4,[⟨⟨2,1,0⟩,2130706432⟩,⟨⟨0,2,0⟩,1⟩]⟩,.regular,10,1,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,1),(1,2),(2,2),(2,2),(2,3),(3,4),(4,5),(5,6)],[[⟨0,5,[⟨1,.tube ⟨0,2,0⟩⟩,⟨2130706426,.tube ⟨1,1,0⟩⟩,⟨13,.tube ⟨2,0,0⟩⟩,⟨2130706430,.tube ⟨3,0,0⟩⟩,⟨2130706412,.tube ⟨1,0,0⟩⟩,⟨1,.tube ⟨2,1,0⟩⟩,⟨21,.tube ⟨0,1,0⟩⟩]⟩,⟨3,3,[⟨1,.tube ⟨2,0,0⟩⟩,⟨2130706427,.tube ⟨1,0,0⟩⟩,⟨20,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,5,[⟨7,.tube ⟨0,2,0⟩⟩,⟨2130706426,.tube ⟨1,1,0⟩⟩,⟨7,.tube ⟨2,0,0⟩⟩]⟩,⟨3,3,[⟨7,.tube ⟨2,0,0⟩⟩,⟨2130706384,.tube ⟨1,0,0⟩⟩]⟩],[⟨0,4,[]⟩,⟨3,2,[]⟩]]⟩,16476393722538,0⟩,
  ⟨⟨⟨2,4,[⟨⟨0,2,0⟩,1065353217⟩,⟨⟨1,0,1⟩,1⟩]⟩,.regular,10,4,[(0,0),(0,1),(0,1),(0,2),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(4,9),(5,10),(6,11),(7,12)],[[⟨0,5,[⟨1065353217,.tube ⟨2,0,0⟩⟩,⟨1065353215,.tube ⟨1,1,0⟩⟩,⟨1,.tube ⟨0,1,0⟩⟩,⟨1065353217,.tube ⟨0,2,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706432,.tube ⟨0,0,1⟩⟩]⟩,⟨3,4,[⟨1065353217,.tube ⟨2,0,0⟩⟩,⟨2130706432,.tube ⟨1,1,0⟩⟩,⟨1,.tube ⟨0,1,0⟩⟩]⟩,⟨4,3,[⟨1065353217,.tube ⟨2,0,0⟩⟩,⟨1,.tube ⟨0,1,0⟩⟩]⟩],[⟨0,5,[⟨1065353217,.tube ⟨2,0,0⟩⟩,⟨1065353215,.tube ⟨1,1,0⟩⟩,⟨2,.tube ⟨0,1,0⟩⟩,⟨1065353217,.tube ⟨0,2,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706431,.tube ⟨0,0,1⟩⟩]⟩,⟨4,4,[⟨1065353217,.tube ⟨2,0,0⟩⟩,⟨1,.tube ⟨0,1,0⟩⟩]⟩],[⟨0,5,[⟨1065353217,.tube ⟨2,0,0⟩⟩,⟨1065353215,.tube ⟨1,1,0⟩⟩,⟨3,.tube ⟨0,1,0⟩⟩,⟨1065353217,.tube ⟨0,2,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706430,.tube ⟨0,0,1⟩⟩]⟩],[⟨0,5,[⟨4,.tube ⟨0,1,0⟩⟩,⟨1065353217,.tube ⟨0,2,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706429,.tube ⟨0,0,1⟩⟩,⟨1065353215,.tube ⟨1,1,0⟩⟩,⟨1065353217,.tube ⟨2,0,0⟩⟩]⟩],[⟨0,5,[⟨1065353217,.tube ⟨0,2,0⟩⟩,⟨5,.tube ⟨0,1,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706428,.tube ⟨0,0,1⟩⟩,⟨1065353215,.tube ⟨1,1,0⟩⟩,⟨1065353217,.tube ⟨2,0,0⟩⟩]⟩,⟨4,4,[⟨1864368129,.tube ⟨3,0,0⟩⟩,⟨1,.tube ⟨0,1,0⟩⟩,⟨799014912,.tube ⟨1,0,0⟩⟩,⟨532676607,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,5,[⟨1065353217,.tube ⟨0,2,0⟩⟩,⟨6,.tube ⟨0,1,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706427,.tube ⟨0,0,1⟩⟩,⟨1065353215,.tube ⟨1,1,0⟩⟩,⟨1065353217,.tube ⟨2,0,0⟩⟩]⟩,⟨3,4,[⟨3,.tube ⟨2,0,0⟩⟩,⟨2130706432,.tube ⟨1,1,0⟩⟩,⟨6,.tube ⟨0,1,0⟩⟩,⟨2130706428,.tube ⟨1,0,0⟩⟩,⟨1065353216,.tube ⟨3,0,0⟩⟩,⟨2,.tube ⟨0,0,0⟩⟩,⟨1065353214,.tube ⟨0,0,1⟩⟩]⟩,⟨4,3,[⟨1065353217,.tube ⟨2,0,0⟩⟩,⟨1,.tube ⟨0,1,0⟩⟩,⟨2130706431,.tube ⟨1,0,0⟩⟩,⟨1065353218,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,4,[⟨319605965,.earlier 1⟩,⟨1065353216,.earlier 0⟩]⟩,⟨3,3,[⟨319605965,.earlier 1⟩,⟨1065353216,.earlier 0⟩]⟩,⟨4,2,[⟨319605965,.earlier 1⟩,⟨1065353216,.earlier 0⟩]⟩],[⟨0,3,[⟨182631980,.earlier 1⟩,⟨1674126483,.earlier 0⟩]⟩,⟨3,2,[⟨182631980,.earlier 1⟩,⟨1674126483,.earlier 0⟩]⟩,⟨4,1,[⟨182631980,.earlier 1⟩,⟨1674126483,.earlier 0⟩]⟩],[⟨0,2,[]⟩,⟨3,1,[]⟩,⟨4,0,[]⟩]]⟩,15488565986079,0⟩,
  ⟨⟨⟨3,4,[⟨⟨2,1,0⟩,2130706427⟩,⟨⟨0,2,0⟩,1⟩]⟩,.regular,10,3,[(0,0),(0,0),(0,1),(0,1),(0,2),(0,2),(1,3),(1,4),(2,5),(2,6),(3,7),(4,8),(5,9),(6,10),(7,11)],[[⟨0,5,[⟨13,.tube ⟨2,0,0⟩⟩,⟨2130706426,.tube ⟨1,1,0⟩⟩,⟨1,.tube ⟨0,2,0⟩⟩,⟨2130706415,.tube ⟨3,0,0⟩⟩,⟨2130706427,.tube ⟨1,0,0⟩⟩,⟨6,.tube ⟨2,1,0⟩⟩,⟨6,.tube ⟨0,1,0⟩⟩]⟩,⟨3,4,[⟨6,.tube ⟨2,0,0⟩⟩,⟨2130706427,.tube ⟨1,0,0⟩⟩,⟨2130706428,.tube ⟨3,0,0⟩⟩]⟩,⟨4,3,[⟨1,.tube ⟨2,0,0⟩⟩,⟨2130706427,.tube ⟨1,0,0⟩⟩]⟩],[⟨0,5,[⟨26,.tube ⟨2,0,0⟩⟩,⟨2130706419,.tube ⟨1,1,0⟩⟩,⟨2,.tube ⟨0,2,0⟩⟩,⟨2130706415,.tube ⟨3,0,0⟩⟩,⟨2130706415,.tube ⟨1,0,0⟩⟩,⟨6,.tube ⟨2,1,0⟩⟩,⟨18,.tube ⟨0,1,0⟩⟩]⟩,⟨4,4,[⟨2,.tube ⟨2,0,0⟩⟩,⟨2130706425,.tube ⟨1,0,0⟩⟩]⟩],[⟨0,5,[⟨2130706415,.tube ⟨3,0,0⟩⟩,⟨2130706412,.tube ⟨1,1,0⟩⟩,⟨3,.tube ⟨0,2,0⟩⟩,⟨2130706397,.tube ⟨1,0,0⟩⟩,⟨6,.tube ⟨2,1,0⟩⟩,⟨36,.tube ⟨0,1,0⟩⟩,⟨39,.tube ⟨2,0,0⟩⟩]⟩],[⟨0,5,[⟨2130706373,.tube ⟨1,0,0⟩⟩,⟨2130706405,.tube ⟨1,1,0⟩⟩,⟨4,.tube ⟨0,2,0⟩⟩,⟨2130706415,.tube ⟨3,0,0⟩⟩,⟨6,.tube ⟨2,1,0⟩⟩,⟨60,.tube ⟨0,1,0⟩⟩,⟨52,.tube ⟨2,0,0⟩⟩]⟩,⟨4,4,[⟨1,.tube ⟨3,0,0⟩⟩,⟨2130706424,.tube ⟨1,0,0⟩⟩,⟨18,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,5,[⟨2130706398,.tube ⟨1,1,0⟩⟩,⟨5,.tube ⟨0,2,0⟩⟩,⟨65,.tube ⟨2,0,0⟩⟩,⟨6,.tube ⟨2,1,0⟩⟩,⟨90,.tube ⟨0,1,0⟩⟩,⟨2130706415,.tube ⟨3,0,0⟩⟩,⟨2130706343,.tube ⟨1,0,0⟩⟩]⟩,⟨3,4,[⟨10,.tube ⟨2,0,0⟩⟩,⟨2130706393,.tube ⟨1,0,0⟩⟩,⟨2130706432,.tube ⟨3,0,0⟩⟩,⟨52,.tube ⟨0,0,0⟩⟩,⟨13,.tube ⟨0,0,1⟩⟩]⟩,⟨4,3,[⟨5,.tube ⟨2,0,0⟩⟩,⟨2130706407,.tube ⟨1,0,0⟩⟩,⟨63,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,4,[⟨6,.earlier 1⟩]⟩,⟨3,3,[⟨6,.earlier 1⟩]⟩,⟨4,2,[⟨6,.earlier 1⟩]⟩],[⟨0,3,[⟨1,.earlier 1⟩]⟩,⟨3,2,[⟨1,.earlier 1⟩]⟩,⟨4,1,[⟨1,.earlier 1⟩]⟩],[⟨0,2,[]⟩,⟨3,1,[]⟩,⟨4,0,[]⟩]]⟩,21073313857427,0⟩,
  ⟨⟨⟨4,4,[⟨⟨4,0,0⟩,3⟩,⟨⟨2,1,0⟩,1065353215⟩,⟨⟨0,2,0⟩,1⟩,⟨⟨1,0,1⟩,1⟩]⟩,.regular,10,0,[(0,0),(0,0),(0,0),(1,1),(1,1),(2,2),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7),(8,8),(9,9),(10,10)],[[⟨0,5,[⟨1,.earlier 1⟩,⟨1598029825,.earlier 0⟩,⟨3,.tube ⟨4,0,0⟩⟩,⟨3,.tube ⟨0,0,0⟩⟩,⟨2130706430,.tube ⟨1,0,0⟩⟩,⟨3,.tube ⟨2,0,0⟩⟩,⟨2130706430,.tube ⟨3,0,0⟩⟩]⟩,⟨3,4,[⟨1065353215,.tube ⟨3,0,0⟩⟩,⟨2130706432,.tube ⟨1,1,0⟩⟩,⟨3,.tube ⟨0,1,0⟩⟩,⟨1065353212,.tube ⟨1,0,0⟩⟩,⟨4,.tube ⟨2,0,0⟩⟩,⟨1065353215,.tube ⟨0,0,1⟩⟩,⟨3,.tube ⟨0,0,0⟩⟩]⟩,⟨4,3,[⟨1,.tube ⟨2,0,0⟩⟩,⟨1,.tube ⟨0,1,0⟩⟩,⟨1065353214,.tube ⟨1,0,0⟩⟩,⟨3,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,4,[⟨3,.earlier 3⟩]⟩,⟨3,3,[⟨3,.earlier 3⟩]⟩,⟨4,2,[⟨3,.earlier 3⟩]⟩],[⟨0,3,[⟨1065353218,.earlier 3⟩]⟩,⟨3,2,[⟨1065353218,.earlier 3⟩]⟩,⟨4,1,[⟨1065353218,.earlier 3⟩]⟩],[⟨0,2,[⟨1,.earlier 3⟩]⟩,⟨3,1,[⟨1,.earlier 3⟩]⟩,⟨4,0,[⟨1,.earlier 3⟩]⟩],[⟨0,1,[⟨532676609,.earlier 3⟩]⟩,⟨3,0,[⟨532676609,.earlier 3⟩]⟩],[⟨0,0,[⟨1704565147,.earlier 3⟩]⟩],[⟨0,0,[]⟩]]⟩,10983497977688,0⟩,
  ⟨⟨⟨2,4,[⟨⟨0,2,0⟩,2130706431⟩,⟨⟨1,0,1⟩,1⟩]⟩,.weighted,6,0,[(0,0),(0,4),(0,7),(0,8),(0,11),(0,14),(0,16),(0,19),(0,21),(0,25),(0,28),(0,31),(0,34),(0,38),(0,42)],[[⟨0,5,[⟨1,.earlier 2⟩,⟨1065353214,.tube ⟨2,0,0⟩⟩,⟨1065353219,.tube ⟨1,1,0⟩⟩,⟨1065353214,.tube ⟨0,2,0⟩⟩]⟩,⟨1,4,[⟨6,.earlier 2⟩,⟨2130706428,.tube ⟨2,0,0⟩⟩,⟨5,.tube ⟨1,1,0⟩⟩,⟨2130706428,.tube ⟨0,1,0⟩⟩,⟨5,.tube ⟨0,0,1⟩⟩]⟩,⟨3,3,[⟨1,.earlier 2⟩,⟨1065353214,.tube ⟨2,0,0⟩⟩]⟩],[⟨0,5,[⟨2130706431,.tube ⟨0,2,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706431,.tube ⟨0,0,1⟩⟩,⟨2130706431,.tube ⟨2,0,0⟩⟩,⟨2,.tube ⟨0,1,0⟩⟩,⟨1,.tube ⟨1,1,0⟩⟩]⟩,⟨1,4,[⟨1065353225,.earlier 2⟩,⟨1598029826,.earlier 1⟩,⟨1065353224,.tube ⟨3,0,0⟩⟩,⟨1065353224,.tube ⟨1,0,0⟩⟩,⟨2130706418,.tube ⟨2,0,0⟩⟩,⟨1065353224,.tube ⟨0,0,1⟩⟩,⟨1065353224,.tube ⟨1,1,0⟩⟩,⟨2130706418,.tube ⟨0,1,0⟩⟩]⟩,⟨3,3,[⟨1,.earlier 2⟩,⟨1065353217,.earlier 1⟩,⟨2130706430,.tube ⟨2,0,0⟩⟩,⟨3,.tube ⟨1,0,0⟩⟩]⟩,⟨4,2,[⟨1,.earlier 2⟩,⟨1065353214,.earlier 1⟩,⟨2130706418,.tube ⟨1,0,0⟩⟩]⟩],[⟨0,5,[⟨3,.tube ⟨0,1,0⟩⟩,⟨2130706431,.tube ⟨0,2,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706430,.tube ⟨0,0,1⟩⟩,⟨1,.tube ⟨1,1,0⟩⟩,⟨2130706431,.tube ⟨2,0,0⟩⟩]⟩,⟨1,4,[⟨11,.earlier 2⟩,⟨1598029826,.earlier 1⟩,⟨15,.tube ⟨3,0,0⟩⟩,⟨45,.tube ⟨1,0,0⟩⟩,⟨2130706418,.tube ⟨0,0,0⟩⟩,⟨2130706388,.tube ⟨2,0,0⟩⟩,⟨15,.tube ⟨0,0,1⟩⟩,⟨15,.tube ⟨1,1,0⟩⟩,⟨2130706388,.tube ⟨0,1,0⟩⟩,⟨5,.earlier 0⟩]⟩,⟨3,3,[⟨1065353215,.earlier 2⟩,⟨1598029821,.tube ⟨2,0,0⟩⟩,⟨1065353224,.tube ⟨1,0,0⟩⟩,⟨1065353209,.tube ⟨0,0,0⟩⟩,⟨1065353219,.earlier 0⟩]⟩,⟨4,2,[⟨1,.earlier 2⟩,⟨532676607,.earlier 1⟩,⟨1065353209,.tube ⟨1,0,0⟩⟩]⟩],[⟨0,5,[⟨4,.tube ⟨0,1,0⟩⟩,⟨2130706431,.tube ⟨0,2,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706429,.tube ⟨0,0,1⟩⟩,⟨1,.tube ⟨1,1,0⟩⟩,⟨2130706431,.tube ⟨2,0,0⟩⟩]⟩,⟨2,4,[⟨10,.tube ⟨1,1,0⟩⟩,⟨2130706393,.tube ⟨0,1,0⟩⟩,⟨11,.earlier 2⟩,⟨2130706428,.tube ⟨0,0,0⟩⟩,⟨2130706408,.tube ⟨2,0,0⟩⟩,⟨15,.tube ⟨0,0,1⟩⟩,⟨1775588695,.earlier 1⟩,⟨30,.tube ⟨1,0,0⟩⟩,⟨5,.tube ⟨3,0,0⟩⟩]⟩,⟨3,3,[⟨10,.earlier 4⟩,⟨2130706424,.earlier 2⟩,⟨2130706428,.tube ⟨2,0,0⟩⟩,⟨15,.tube ⟨1,0,0⟩⟩,⟨2130706408,.tube ⟨0,0,0⟩⟩,⟨355117738,.earlier 1⟩]⟩],[⟨0,5,[⟨2130706431,.tube ⟨0,2,0⟩⟩,⟨5,.tube ⟨0,1,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706428,.tube ⟨0,0,1⟩⟩,⟨1,.tube ⟨1,1,0⟩⟩,⟨2130706431,.tube ⟨2,0,0⟩⟩]⟩,⟨1,4,[⟨1065353209,.earlier 4⟩,⟨16,.earlier 2⟩,⟨2130706418,.tube ⟨3,0,0⟩⟩,⟨2130706283,.tube ⟨1,0,0⟩⟩,⟨150,.tube ⟨0,0,0⟩⟩,⟨75,.tube ⟨2,0,0⟩⟩,⟨2130706418,.tube ⟨0,0,1⟩⟩,⟨2130706418,.tube ⟨1,1,0⟩⟩,⟨75,.tube ⟨0,1,0⟩⟩,⟨1598029826,.earlier 1⟩]⟩,⟨4,3,[⟨2130706431,.tube ⟨2,0,0⟩⟩,⟨1,.tube ⟨0,1,0⟩⟩,⟨6,.tube ⟨1,0,0⟩⟩,⟨2130706421,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,5,[⟨2130706431,.tube ⟨0,2,0⟩⟩,⟨6,.tube ⟨0,1,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706427,.tube ⟨0,0,1⟩⟩,⟨1,.tube ⟨1,1,0⟩⟩,⟨2130706431,.tube ⟨2,0,0⟩⟩]⟩,⟨1,4,[⟨1065353214,.earlier 4⟩,⟨1065353235,.earlier 2⟩,⟨1065353209,.tube ⟨3,0,0⟩⟩,⟨1065353104,.tube ⟨1,0,0⟩⟩,⟨150,.tube ⟨0,0,0⟩⟩,⟨45,.tube ⟨2,0,0⟩⟩,⟨1065353209,.tube ⟨0,0,1⟩⟩,⟨1065353209,.tube ⟨1,1,0⟩⟩,⟨45,.tube ⟨0,1,0⟩⟩,⟨1598029826,.earlier 1⟩]⟩,⟨4,3,[⟨2130706431,.tube ⟨2,0,0⟩⟩,⟨1,.tube ⟨0,1,0⟩⟩,⟨8,.tube ⟨1,0,0⟩⟩,⟨2130706412,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,5,[⟨2130706431,.tube ⟨2,0,0⟩⟩,⟨2130706431,.tube ⟨0,2,0⟩⟩,⟨7,.tube ⟨0,1,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706426,.tube ⟨0,0,1⟩⟩,⟨1,.tube ⟨1,1,0⟩⟩]⟩,⟨1,4,[⟨852282573,.earlier 4⟩,⟨2130706430,.earlier 3⟩,⟨2130706428,.tube ⟨3,0,0⟩⟩,⟨2130706328,.tube ⟨1,0,0⟩⟩,⟨175,.tube ⟨0,0,0⟩⟩,⟨35,.tube ⟨2,0,0⟩⟩,⟨2130706428,.tube ⟨0,0,1⟩⟩,⟨2130706428,.tube ⟨1,1,0⟩⟩,⟨35,.tube ⟨0,1,0⟩⟩]⟩,⟨4,3,[⟨2130706431,.tube ⟨2,0,0⟩⟩,⟨1,.tube ⟨0,1,0⟩⟩,⟨10,.tube ⟨1,0,0⟩⟩]⟩],[⟨0,0,[⟨182631980,.earlier 4⟩,⟨1521933166,.earlier 3⟩]⟩],[⟨0,0,[]⟩]]⟩,22944217382405,0⟩],.weight,[⟨2,⟨0,2,0⟩,[⟨426141287,.earlier 3⟩,⟨1704565146,.earlier 0⟩]⟩,⟨2,⟨1,0,1⟩,[⟨1278423860,.earlier 0⟩,⟨852282574,.earlier 3⟩]⟩,⟨3,⟨2,1,0⟩,[⟨284094191,.earlier 0⟩,⟨1846612242,.earlier 3⟩,⟨1775588694,.earlier 2⟩]⟩,⟨3,⟨0,2,0⟩,[⟨1704565146,.earlier 0⟩,⟨426141287,.earlier 3⟩]⟩,⟨3,⟨1,0,1⟩,[⟨852282574,.earlier 3⟩,⟨1278423860,.earlier 0⟩]⟩,⟨4,⟨4,0,0⟩,[⟨710235478,.earlier 1⟩,⟨1420470955,.earlier 3⟩,⟨887794347,.earlier 2⟩]⟩,⟨4,⟨2,1,0⟩,[⟨568188382,.earlier 0⟩,⟨1562518051,.earlier 3⟩,⟨1775588694,.earlier 2⟩]⟩,⟨4,⟨0,2,0⟩,[⟨1704565146,.earlier 0⟩,⟨426141287,.earlier 3⟩]⟩,⟨4,⟨1,0,1⟩,[⟨852282574,.earlier 3⟩,⟨1278423860,.earlier 0⟩]⟩,⟨5,⟨4,0,0⟩,[⟨1775588694,.earlier 2⟩,⟨1,.earlier 5⟩,⟨2130706432,.earlier 3⟩]⟩,⟨5,⟨2,1,0⟩,[⟨852282573,.earlier 0⟩,⟨1278423860,.earlier 3⟩,⟨1775588694,.earlier 2⟩]⟩,⟨5,⟨0,2,0⟩,[⟨426141287,.earlier 3⟩,⟨1704565146,.earlier 0⟩]⟩,⟨5,⟨1,0,1⟩,[⟨852282574,.earlier 3⟩,⟨1278423860,.earlier 0⟩]⟩,⟨6,⟨4,0,0⟩,[⟨532676608,.earlier 2⟩,⟨1065353217,.earlier 5⟩,⟨2130706431,.earlier 3⟩]⟩,⟨6,⟨2,1,0⟩,[⟨1136376764,.earlier 0⟩,⟨994329669,.earlier 3⟩,⟨1775588694,.earlier 2⟩]⟩,⟨6,⟨0,2,0⟩,[⟨426141287,.earlier 3⟩,⟨1704565146,.earlier 0⟩]⟩,⟨6,⟨1,0,1⟩,[⟨852282574,.earlier 3⟩,⟨1278423860,.earlier 0⟩]⟩,⟨7,⟨4,0,0⟩,[⟨1420470955,.earlier 2⟩,⟨710235478,.earlier 5⟩,⟨1420470952,.earlier 3⟩]⟩,⟨7,⟨2,1,0⟩,[⟨1420470955,.earlier 0⟩,⟨710235478,.earlier 3⟩,⟨1775588694,.earlier 2⟩]⟩,⟨7,⟨0,2,0⟩,[⟨426141287,.earlier 3⟩,⟨1704565146,.earlier 0⟩]⟩,⟨7,⟨1,0,1⟩,[⟨852282574,.earlier 3⟩,⟨1278423860,.earlier 0⟩]⟩,⟨8,⟨2,1,0⟩,[⟨1704565146,.earlier 0⟩,⟨127842386,.earlier 5⟩,⟨852282572,.earlier 4⟩]⟩,⟨8,⟨0,2,0⟩,[⟨852282573,.earlier 4⟩,⟨1704565146,.earlier 0⟩,⟨127842386,.earlier 5⟩]⟩,⟨8,⟨1,0,1⟩,[⟨1704565146,.earlier 4⟩,⟨255684772,.earlier 5⟩,⟨1278423860,.earlier 0⟩]⟩,⟨9,⟨0,2,0⟩,[⟨913159900,.earlier 4⟩]⟩,⟨9,⟨1,0,1⟩,[⟨1217546533,.earlier 4⟩,⟨182631980,.earlier 5⟩]⟩]⟩
private theorem ten_1_p0_0c : Cover 1 1310710 1321423 := Cover.cell ten_1_p0_0 (by decide +kernel)

private def ten_1_p0_1 : Panel := .one ⟨34218,15344,31947,874,5379,26099557271017138,[23035969304571901,23642344317954064,24208008430402896,24731171016405325,25187739913044444,25566593742971460,25857061353474569,26049665523397911,26136879277448979,26113384133645143,25975965784264463,25723273580189205,25354482250796716,24869070271049283,24267618536088303]⟩ ⟨[
  ⟨⟨⟨5,4,[⟨⟨4,0,0⟩,1⟩,⟨⟨2,1,0⟩,2130706432⟩,⟨⟨0,2,0⟩,1⟩,⟨⟨1,0,1⟩,1⟩]⟩,.regular,10,3,[(0,0),(0,0),(0,0),(0,0),(0,1),(0,1),(0,2),(0,3),(1,4),(1,4),(2,5),(3,6),(4,7),(4,8),(5,9)],[[⟨0,5,[⟨10,.tube ⟨2,0,0⟩⟩,⟨2130706428,.tube ⟨1,1,0⟩⟩,⟨10,.tube ⟨0,1,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706429,.tube ⟨0,0,1⟩⟩,⟨1,.tube ⟨0,2,0⟩⟩,⟨2130706428,.tube ⟨3,0,0⟩⟩,⟨2130706423,.tube ⟨1,0,0⟩⟩,⟨1,.tube ⟨2,1,0⟩⟩,⟨1,.tube ⟨4,0,0⟩⟩,⟨5,.tube ⟨0,0,0⟩⟩]⟩,⟨1,4,[⟨4,.tube ⟨2,0,0⟩⟩,⟨4,.tube ⟨0,0,0⟩⟩,⟨2130706432,.tube ⟨1,1,0⟩⟩,⟨4,.tube ⟨0,1,0⟩⟩,⟨2130706432,.tube ⟨0,0,1⟩⟩,⟨2130706432,.tube ⟨3,0,0⟩⟩,⟨2130706427,.tube ⟨1,0,0⟩⟩]⟩,⟨4,3,[⟨1,.tube ⟨2,0,0⟩⟩,⟨1,.tube ⟨0,1,0⟩⟩,⟨2130706430,.tube ⟨1,0,0⟩⟩,⟨3,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,5,[⟨40,.tube ⟨2,0,0⟩⟩,⟨2130706413,.tube ⟨1,1,0⟩⟩,⟨50,.tube ⟨0,1,0⟩⟩,⟨4,.tube ⟨1,0,1⟩⟩,⟨2130706413,.tube ⟨0,0,1⟩⟩,⟨4,.tube ⟨0,2,0⟩⟩,⟨2130706418,.tube ⟨3,0,0⟩⟩,⟨2130706383,.tube ⟨1,0,0⟩⟩,⟨3,.tube ⟨2,1,0⟩⟩,⟨2,.tube ⟨4,0,0⟩⟩,⟨30,.tube ⟨0,0,0⟩⟩]⟩,⟨2,4,[⟨16,.tube ⟨2,0,0⟩⟩,⟨2130706429,.tube ⟨1,1,0⟩⟩,⟨20,.tube ⟨0,1,0⟩⟩,⟨24,.tube ⟨0,0,0⟩⟩,⟨2130706430,.tube ⟨3,0,0⟩⟩,⟨2130706403,.tube ⟨1,0,0⟩⟩,⟨2130706428,.tube ⟨0,0,1⟩⟩]⟩],[⟨0,5,[⟨100,.tube ⟨2,0,0⟩⟩,⟨2130706383,.tube ⟨1,1,0⟩⟩,⟨150,.tube ⟨0,1,0⟩⟩,⟨10,.tube ⟨1,0,1⟩⟩,⟨2130706373,.tube ⟨0,0,1⟩⟩,⟨10,.tube ⟨0,2,0⟩⟩,⟨2130706403,.tube ⟨3,0,0⟩⟩,⟨2130706283,.tube ⟨1,0,0⟩⟩,⟨6,.tube ⟨2,1,0⟩⟩,⟨3,.tube ⟨4,0,0⟩⟩,⟨105,.tube ⟨0,0,0⟩⟩]⟩,⟨3,4,[⟨40,.tube ⟨2,0,0⟩⟩,⟨2130706423,.tube ⟨1,1,0⟩⟩,⟨60,.tube ⟨0,1,0⟩⟩,⟨2130706427,.tube ⟨3,0,0⟩⟩,⟨2130706343,.tube ⟨1,0,0⟩⟩,⟨84,.tube ⟨0,0,0⟩⟩,⟨2130706418,.tube ⟨0,0,1⟩⟩]⟩],[⟨0,5,[⟨140,.tube ⟨2,0,0⟩⟩,⟨2130706333,.tube ⟨1,1,0⟩⟩,⟨350,.tube ⟨0,1,0⟩⟩,⟨20,.tube ⟨1,0,1⟩⟩,⟨2130706293,.tube ⟨0,0,1⟩⟩,⟨20,.tube ⟨0,2,0⟩⟩,⟨2130706403,.tube ⟨3,0,0⟩⟩,⟨2130706223,.tube ⟨1,0,0⟩⟩,⟨10,.tube ⟨2,1,0⟩⟩]⟩,⟨4,4,[⟨20,.tube ⟨2,0,0⟩⟩,⟨20,.tube ⟨0,1,0⟩⟩,⟨2130706323,.tube ⟨1,0,0⟩⟩]⟩],[⟨0,5,[⟨35,.tube ⟨2,0,0⟩⟩,⟨2130706363,.tube ⟨1,1,0⟩⟩,⟨280,.tube ⟨0,1,0⟩⟩,⟨35,.tube ⟨1,0,1⟩⟩,⟨2130706153,.tube ⟨0,0,1⟩⟩,⟨35,.tube ⟨0,2,0⟩⟩]⟩,⟨1,4,[⟨35,.tube ⟨2,0,0⟩⟩,⟨2130705453,.tube ⟨0,0,0⟩⟩,⟨2130706398,.tube ⟨1,1,0⟩⟩,⟨280,.tube ⟨0,1,0⟩⟩,⟨2130706398,.tube ⟨0,0,1⟩⟩]⟩,⟨4,3,[⟨35,.tube ⟨2,0,0⟩⟩,⟨35,.tube ⟨0,1,0⟩⟩]⟩],[⟨0,4,[]⟩,⟨1,3,[]⟩,⟨4,2,[]⟩]]⟩,21598232302111,0⟩,
  ⟨⟨⟨8,4,[⟨⟨2,1,0⟩,2130706432⟩,⟨⟨0,2,0⟩,1⟩]⟩,.regular,10,1,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,1),(1,2),(2,2),(2,2),(2,3),(3,4),(4,5),(5,6)],[[⟨0,5,[⟨1,.tube ⟨0,2,0⟩⟩,⟨2130706426,.tube ⟨1,1,0⟩⟩,⟨13,.tube ⟨2,0,0⟩⟩,⟨2130706430,.tube ⟨3,0,0⟩⟩,⟨2130706412,.tube ⟨1,0,0⟩⟩,⟨1,.tube ⟨2,1,0⟩⟩,⟨21,.tube ⟨0,1,0⟩⟩]⟩,⟨3,3,[⟨1,.tube ⟨2,0,0⟩⟩,⟨2130706427,.tube ⟨1,0,0⟩⟩,⟨20,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,5,[⟨7,.tube ⟨0,2,0⟩⟩,⟨2130706426,.tube ⟨1,1,0⟩⟩,⟨7,.tube ⟨2,0,0⟩⟩]⟩,⟨3,3,[⟨7,.tube ⟨2,0,0⟩⟩,⟨2130706384,.tube ⟨1,0,0⟩⟩]⟩],[⟨0,4,[]⟩,⟨3,2,[]⟩]]⟩,16326696216039,0⟩,
  ⟨⟨⟨2,4,[⟨⟨0,2,0⟩,1065353217⟩,⟨⟨1,0,1⟩,1⟩]⟩,.regular,10,4,[(0,0),(0,1),(0,1),(0,2),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(4,9),(5,10),(6,11),(7,12)],[[⟨0,5,[⟨1065353217,.tube ⟨2,0,0⟩⟩,⟨1065353215,.tube ⟨1,1,0⟩⟩,⟨1,.tube ⟨0,1,0⟩⟩,⟨1065353217,.tube ⟨0,2,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706432,.tube ⟨0,0,1⟩⟩]⟩,⟨3,4,[⟨1065353217,.tube ⟨2,0,0⟩⟩,⟨2130706432,.tube ⟨1,1,0⟩⟩,⟨1,.tube ⟨0,1,0⟩⟩]⟩,⟨4,3,[⟨1065353217,.tube ⟨2,0,0⟩⟩,⟨1,.tube ⟨0,1,0⟩⟩]⟩],[⟨0,5,[⟨1065353217,.tube ⟨2,0,0⟩⟩,⟨1065353215,.tube ⟨1,1,0⟩⟩,⟨2,.tube ⟨0,1,0⟩⟩,⟨1065353217,.tube ⟨0,2,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706431,.tube ⟨0,0,1⟩⟩]⟩,⟨4,4,[⟨1065353217,.tube ⟨2,0,0⟩⟩,⟨1,.tube ⟨0,1,0⟩⟩]⟩],[⟨0,5,[⟨1065353217,.tube ⟨2,0,0⟩⟩,⟨1065353215,.tube ⟨1,1,0⟩⟩,⟨3,.tube ⟨0,1,0⟩⟩,⟨1065353217,.tube ⟨0,2,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706430,.tube ⟨0,0,1⟩⟩]⟩],[⟨0,5,[⟨4,.tube ⟨0,1,0⟩⟩,⟨1065353217,.tube ⟨0,2,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706429,.tube ⟨0,0,1⟩⟩,⟨1065353215,.tube ⟨1,1,0⟩⟩,⟨1065353217,.tube ⟨2,0,0⟩⟩]⟩],[⟨0,5,[⟨1065353217,.tube ⟨0,2,0⟩⟩,⟨5,.tube ⟨0,1,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706428,.tube ⟨0,0,1⟩⟩,⟨1065353215,.tube ⟨1,1,0⟩⟩,⟨1065353217,.tube ⟨2,0,0⟩⟩]⟩,⟨4,4,[⟨1864368129,.tube ⟨3,0,0⟩⟩,⟨1,.tube ⟨0,1,0⟩⟩,⟨799014912,.tube ⟨1,0,0⟩⟩,⟨532676607,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,5,[⟨1065353217,.tube ⟨0,2,0⟩⟩,⟨6,.tube ⟨0,1,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706427,.tube ⟨0,0,1⟩⟩,⟨1065353215,.tube ⟨1,1,0⟩⟩,⟨1065353217,.tube ⟨2,0,0⟩⟩]⟩,⟨3,4,[⟨3,.tube ⟨2,0,0⟩⟩,⟨2130706432,.tube ⟨1,1,0⟩⟩,⟨6,.tube ⟨0,1,0⟩⟩,⟨2130706428,.tube ⟨1,0,0⟩⟩,⟨1065353216,.tube ⟨3,0,0⟩⟩,⟨2,.tube ⟨0,0,0⟩⟩,⟨1065353214,.tube ⟨0,0,1⟩⟩]⟩,⟨4,3,[⟨1065353217,.tube ⟨2,0,0⟩⟩,⟨1,.tube ⟨0,1,0⟩⟩,⟨2130706431,.tube ⟨1,0,0⟩⟩,⟨1065353218,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,4,[⟨319605965,.earlier 1⟩,⟨1065353216,.earlier 0⟩]⟩,⟨3,3,[⟨319605965,.earlier 1⟩,⟨1065353216,.earlier 0⟩]⟩,⟨4,2,[⟨319605965,.earlier 1⟩,⟨1065353216,.earlier 0⟩]⟩],[⟨0,3,[⟨182631980,.earlier 1⟩,⟨1674126483,.earlier 0⟩]⟩,⟨3,2,[⟨182631980,.earlier 1⟩,⟨1674126483,.earlier 0⟩]⟩,⟨4,1,[⟨182631980,.earlier 1⟩,⟨1674126483,.earlier 0⟩]⟩],[⟨0,2,[]⟩,⟨3,1,[]⟩,⟨4,0,[]⟩]]⟩,15239280591626,0⟩,
  ⟨⟨⟨3,4,[⟨⟨2,1,0⟩,2130706427⟩,⟨⟨0,2,0⟩,1⟩]⟩,.regular,10,3,[(0,0),(0,0),(0,1),(0,1),(0,2),(0,2),(1,3),(1,4),(2,5),(2,6),(3,7),(4,8),(5,9),(6,10),(7,11)],[[⟨0,5,[⟨13,.tube ⟨2,0,0⟩⟩,⟨2130706426,.tube ⟨1,1,0⟩⟩,⟨1,.tube ⟨0,2,0⟩⟩,⟨2130706415,.tube ⟨3,0,0⟩⟩,⟨2130706427,.tube ⟨1,0,0⟩⟩,⟨6,.tube ⟨2,1,0⟩⟩,⟨6,.tube ⟨0,1,0⟩⟩]⟩,⟨3,4,[⟨6,.tube ⟨2,0,0⟩⟩,⟨2130706427,.tube ⟨1,0,0⟩⟩,⟨2130706428,.tube ⟨3,0,0⟩⟩]⟩,⟨4,3,[⟨1,.tube ⟨2,0,0⟩⟩,⟨2130706427,.tube ⟨1,0,0⟩⟩]⟩],[⟨0,5,[⟨26,.tube ⟨2,0,0⟩⟩,⟨2130706419,.tube ⟨1,1,0⟩⟩,⟨2,.tube ⟨0,2,0⟩⟩,⟨2130706415,.tube ⟨3,0,0⟩⟩,⟨2130706415,.tube ⟨1,0,0⟩⟩,⟨6,.tube ⟨2,1,0⟩⟩,⟨18,.tube ⟨0,1,0⟩⟩]⟩,⟨4,4,[⟨2,.tube ⟨2,0,0⟩⟩,⟨2130706425,.tube ⟨1,0,0⟩⟩]⟩],[⟨0,5,[⟨2130706415,.tube ⟨3,0,0⟩⟩,⟨2130706412,.tube ⟨1,1,0⟩⟩,⟨3,.tube ⟨0,2,0⟩⟩,⟨2130706397,.tube ⟨1,0,0⟩⟩,⟨6,.tube ⟨2,1,0⟩⟩,⟨36,.tube ⟨0,1,0⟩⟩,⟨39,.tube ⟨2,0,0⟩⟩]⟩],[⟨0,5,[⟨2130706373,.tube ⟨1,0,0⟩⟩,⟨2130706405,.tube ⟨1,1,0⟩⟩,⟨4,.tube ⟨0,2,0⟩⟩,⟨2130706415,.tube ⟨3,0,0⟩⟩,⟨6,.tube ⟨2,1,0⟩⟩,⟨60,.tube ⟨0,1,0⟩⟩,⟨52,.tube ⟨2,0,0⟩⟩]⟩,⟨4,4,[⟨1,.tube ⟨3,0,0⟩⟩,⟨2130706424,.tube ⟨1,0,0⟩⟩,⟨18,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,5,[⟨2130706398,.tube ⟨1,1,0⟩⟩,⟨5,.tube ⟨0,2,0⟩⟩,⟨65,.tube ⟨2,0,0⟩⟩,⟨6,.tube ⟨2,1,0⟩⟩,⟨90,.tube ⟨0,1,0⟩⟩,⟨2130706415,.tube ⟨3,0,0⟩⟩,⟨2130706343,.tube ⟨1,0,0⟩⟩]⟩,⟨3,4,[⟨10,.tube ⟨2,0,0⟩⟩,⟨2130706393,.tube ⟨1,0,0⟩⟩,⟨2130706432,.tube ⟨3,0,0⟩⟩,⟨52,.tube ⟨0,0,0⟩⟩,⟨13,.tube ⟨0,0,1⟩⟩]⟩,⟨4,3,[⟨5,.tube ⟨2,0,0⟩⟩,⟨2130706407,.tube ⟨1,0,0⟩⟩,⟨63,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,4,[⟨6,.earlier 1⟩]⟩,⟨3,3,[⟨6,.earlier 1⟩]⟩,⟨4,2,[⟨6,.earlier 1⟩]⟩],[⟨0,3,[⟨1,.earlier 1⟩]⟩,⟨3,2,[⟨1,.earlier 1⟩]⟩,⟨4,1,[⟨1,.earlier 1⟩]⟩],[⟨0,2,[]⟩,⟨3,1,[]⟩,⟨4,0,[]⟩]]⟩,21597850873007,0⟩,
  ⟨⟨⟨4,4,[⟨⟨4,0,0⟩,3⟩,⟨⟨2,1,0⟩,1065353215⟩,⟨⟨0,2,0⟩,1⟩,⟨⟨1,0,1⟩,1⟩]⟩,.regular,10,0,[(0,0),(0,0),(0,0),(1,1),(1,1),(2,2),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7),(8,8),(9,9),(10,10)],[[⟨0,5,[⟨1,.earlier 1⟩,⟨1598029825,.earlier 0⟩,⟨3,.tube ⟨4,0,0⟩⟩,⟨3,.tube ⟨0,0,0⟩⟩,⟨2130706430,.tube ⟨1,0,0⟩⟩,⟨3,.tube ⟨2,0,0⟩⟩,⟨2130706430,.tube ⟨3,0,0⟩⟩]⟩,⟨3,4,[⟨1065353215,.tube ⟨3,0,0⟩⟩,⟨2130706432,.tube ⟨1,1,0⟩⟩,⟨3,.tube ⟨0,1,0⟩⟩,⟨1065353212,.tube ⟨1,0,0⟩⟩,⟨4,.tube ⟨2,0,0⟩⟩,⟨1065353215,.tube ⟨0,0,1⟩⟩,⟨3,.tube ⟨0,0,0⟩⟩]⟩,⟨4,3,[⟨1,.tube ⟨2,0,0⟩⟩,⟨1,.tube ⟨0,1,0⟩⟩,⟨1065353214,.tube ⟨1,0,0⟩⟩,⟨3,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,4,[⟨3,.earlier 3⟩]⟩,⟨3,3,[⟨3,.earlier 3⟩]⟩,⟨4,2,[⟨3,.earlier 3⟩]⟩],[⟨0,3,[⟨1065353218,.earlier 3⟩]⟩,⟨3,2,[⟨1065353218,.earlier 3⟩]⟩,⟨4,1,[⟨1065353218,.earlier 3⟩]⟩],[⟨0,2,[⟨1,.earlier 3⟩]⟩,⟨3,1,[⟨1,.earlier 3⟩]⟩,⟨4,0,[⟨1,.earlier 3⟩]⟩],[⟨0,1,[⟨532676609,.earlier 3⟩]⟩,⟨3,0,[⟨532676609,.earlier 3⟩]⟩],[⟨0,0,[⟨1704565147,.earlier 3⟩]⟩],[⟨0,0,[]⟩]]⟩,10468998842290,0⟩,
  ⟨⟨⟨2,4,[⟨⟨0,2,0⟩,2130706431⟩,⟨⟨1,0,1⟩,1⟩]⟩,.weighted,6,0,[(0,0),(0,4),(0,7),(0,8),(0,11),(0,14),(0,16),(0,19),(0,21),(0,25),(0,28),(0,31),(0,34),(0,38),(0,42)],[[⟨0,5,[⟨1,.earlier 2⟩,⟨1065353214,.tube ⟨2,0,0⟩⟩,⟨1065353219,.tube ⟨1,1,0⟩⟩,⟨1065353214,.tube ⟨0,2,0⟩⟩]⟩,⟨1,4,[⟨6,.earlier 2⟩,⟨2130706428,.tube ⟨2,0,0⟩⟩,⟨5,.tube ⟨1,1,0⟩⟩,⟨2130706428,.tube ⟨0,1,0⟩⟩,⟨5,.tube ⟨0,0,1⟩⟩]⟩,⟨3,3,[⟨1,.earlier 2⟩,⟨1065353214,.tube ⟨2,0,0⟩⟩]⟩],[⟨0,5,[⟨2130706431,.tube ⟨0,2,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706431,.tube ⟨0,0,1⟩⟩,⟨2130706431,.tube ⟨2,0,0⟩⟩,⟨2,.tube ⟨0,1,0⟩⟩,⟨1,.tube ⟨1,1,0⟩⟩]⟩,⟨1,4,[⟨1065353225,.earlier 2⟩,⟨1598029826,.earlier 1⟩,⟨1065353224,.tube ⟨3,0,0⟩⟩,⟨1065353224,.tube ⟨1,0,0⟩⟩,⟨2130706418,.tube ⟨2,0,0⟩⟩,⟨1065353224,.tube ⟨0,0,1⟩⟩,⟨1065353224,.tube ⟨1,1,0⟩⟩,⟨2130706418,.tube ⟨0,1,0⟩⟩]⟩,⟨3,3,[⟨1,.earlier 2⟩,⟨1065353217,.earlier 1⟩,⟨2130706430,.tube ⟨2,0,0⟩⟩,⟨3,.tube ⟨1,0,0⟩⟩]⟩,⟨4,2,[⟨1,.earlier 2⟩,⟨1065353214,.earlier 1⟩,⟨2130706418,.tube ⟨1,0,0⟩⟩]⟩],[⟨0,5,[⟨3,.tube ⟨0,1,0⟩⟩,⟨2130706431,.tube ⟨0,2,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706430,.tube ⟨0,0,1⟩⟩,⟨1,.tube ⟨1,1,0⟩⟩,⟨2130706431,.tube ⟨2,0,0⟩⟩]⟩,⟨1,4,[⟨11,.earlier 2⟩,⟨1598029826,.earlier 1⟩,⟨15,.tube ⟨3,0,0⟩⟩,⟨45,.tube ⟨1,0,0⟩⟩,⟨2130706418,.tube ⟨0,0,0⟩⟩,⟨2130706388,.tube ⟨2,0,0⟩⟩,⟨15,.tube ⟨0,0,1⟩⟩,⟨15,.tube ⟨1,1,0⟩⟩,⟨2130706388,.tube ⟨0,1,0⟩⟩,⟨5,.earlier 0⟩]⟩,⟨3,3,[⟨1065353215,.earlier 2⟩,⟨1598029821,.tube ⟨2,0,0⟩⟩,⟨1065353224,.tube ⟨1,0,0⟩⟩,⟨1065353209,.tube ⟨0,0,0⟩⟩,⟨1065353219,.earlier 0⟩]⟩,⟨4,2,[⟨1,.earlier 2⟩,⟨532676607,.earlier 1⟩,⟨1065353209,.tube ⟨1,0,0⟩⟩]⟩],[⟨0,5,[⟨4,.tube ⟨0,1,0⟩⟩,⟨2130706431,.tube ⟨0,2,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706429,.tube ⟨0,0,1⟩⟩,⟨1,.tube ⟨1,1,0⟩⟩,⟨2130706431,.tube ⟨2,0,0⟩⟩]⟩,⟨2,4,[⟨10,.tube ⟨1,1,0⟩⟩,⟨2130706393,.tube ⟨0,1,0⟩⟩,⟨11,.earlier 2⟩,⟨2130706428,.tube ⟨0,0,0⟩⟩,⟨2130706408,.tube ⟨2,0,0⟩⟩,⟨15,.tube ⟨0,0,1⟩⟩,⟨1775588695,.earlier 1⟩,⟨30,.tube ⟨1,0,0⟩⟩,⟨5,.tube ⟨3,0,0⟩⟩]⟩,⟨3,3,[⟨10,.earlier 4⟩,⟨2130706424,.earlier 2⟩,⟨2130706428,.tube ⟨2,0,0⟩⟩,⟨15,.tube ⟨1,0,0⟩⟩,⟨2130706408,.tube ⟨0,0,0⟩⟩,⟨355117738,.earlier 1⟩]⟩],[⟨0,5,[⟨2130706431,.tube ⟨0,2,0⟩⟩,⟨5,.tube ⟨0,1,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706428,.tube ⟨0,0,1⟩⟩,⟨1,.tube ⟨1,1,0⟩⟩,⟨2130706431,.tube ⟨2,0,0⟩⟩]⟩,⟨1,4,[⟨1065353209,.earlier 4⟩,⟨16,.earlier 2⟩,⟨2130706418,.tube ⟨3,0,0⟩⟩,⟨2130706283,.tube ⟨1,0,0⟩⟩,⟨150,.tube ⟨0,0,0⟩⟩,⟨75,.tube ⟨2,0,0⟩⟩,⟨2130706418,.tube ⟨0,0,1⟩⟩,⟨2130706418,.tube ⟨1,1,0⟩⟩,⟨75,.tube ⟨0,1,0⟩⟩,⟨1598029826,.earlier 1⟩]⟩,⟨4,3,[⟨2130706431,.tube ⟨2,0,0⟩⟩,⟨1,.tube ⟨0,1,0⟩⟩,⟨6,.tube ⟨1,0,0⟩⟩,⟨2130706421,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,5,[⟨2130706431,.tube ⟨0,2,0⟩⟩,⟨6,.tube ⟨0,1,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706427,.tube ⟨0,0,1⟩⟩,⟨1,.tube ⟨1,1,0⟩⟩,⟨2130706431,.tube ⟨2,0,0⟩⟩]⟩,⟨1,4,[⟨1065353214,.earlier 4⟩,⟨1065353235,.earlier 2⟩,⟨1065353209,.tube ⟨3,0,0⟩⟩,⟨1065353104,.tube ⟨1,0,0⟩⟩,⟨150,.tube ⟨0,0,0⟩⟩,⟨45,.tube ⟨2,0,0⟩⟩,⟨1065353209,.tube ⟨0,0,1⟩⟩,⟨1065353209,.tube ⟨1,1,0⟩⟩,⟨45,.tube ⟨0,1,0⟩⟩,⟨1598029826,.earlier 1⟩]⟩,⟨4,3,[⟨2130706431,.tube ⟨2,0,0⟩⟩,⟨1,.tube ⟨0,1,0⟩⟩,⟨8,.tube ⟨1,0,0⟩⟩,⟨2130706412,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,5,[⟨2130706431,.tube ⟨2,0,0⟩⟩,⟨2130706431,.tube ⟨0,2,0⟩⟩,⟨7,.tube ⟨0,1,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706426,.tube ⟨0,0,1⟩⟩,⟨1,.tube ⟨1,1,0⟩⟩]⟩,⟨1,4,[⟨852282573,.earlier 4⟩,⟨2130706430,.earlier 3⟩,⟨2130706428,.tube ⟨3,0,0⟩⟩,⟨2130706328,.tube ⟨1,0,0⟩⟩,⟨175,.tube ⟨0,0,0⟩⟩,⟨35,.tube ⟨2,0,0⟩⟩,⟨2130706428,.tube ⟨0,0,1⟩⟩,⟨2130706428,.tube ⟨1,1,0⟩⟩,⟨35,.tube ⟨0,1,0⟩⟩]⟩,⟨4,3,[⟨2130706431,.tube ⟨2,0,0⟩⟩,⟨1,.tube ⟨0,1,0⟩⟩,⟨10,.tube ⟨1,0,0⟩⟩]⟩],[⟨0,0,[⟨182631980,.earlier 4⟩,⟨1521933166,.earlier 3⟩]⟩],[⟨0,0,[]⟩]]⟩,23848122749112,0⟩],.weight,[⟨2,⟨0,2,0⟩,[⟨426141287,.earlier 3⟩,⟨1704565146,.earlier 0⟩]⟩,⟨2,⟨1,0,1⟩,[⟨1278423860,.earlier 0⟩,⟨852282574,.earlier 3⟩]⟩,⟨3,⟨2,1,0⟩,[⟨284094191,.earlier 0⟩,⟨1846612242,.earlier 3⟩,⟨1775588694,.earlier 2⟩]⟩,⟨3,⟨0,2,0⟩,[⟨1704565146,.earlier 0⟩,⟨426141287,.earlier 3⟩]⟩,⟨3,⟨1,0,1⟩,[⟨852282574,.earlier 3⟩,⟨1278423860,.earlier 0⟩]⟩,⟨4,⟨4,0,0⟩,[⟨710235478,.earlier 1⟩,⟨1420470955,.earlier 3⟩,⟨887794347,.earlier 2⟩]⟩,⟨4,⟨2,1,0⟩,[⟨568188382,.earlier 0⟩,⟨1562518051,.earlier 3⟩,⟨1775588694,.earlier 2⟩]⟩,⟨4,⟨0,2,0⟩,[⟨1704565146,.earlier 0⟩,⟨426141287,.earlier 3⟩]⟩,⟨4,⟨1,0,1⟩,[⟨852282574,.earlier 3⟩,⟨1278423860,.earlier 0⟩]⟩,⟨5,⟨4,0,0⟩,[⟨1775588694,.earlier 2⟩,⟨1,.earlier 5⟩,⟨2130706432,.earlier 3⟩]⟩,⟨5,⟨2,1,0⟩,[⟨852282573,.earlier 0⟩,⟨1278423860,.earlier 3⟩,⟨1775588694,.earlier 2⟩]⟩,⟨5,⟨0,2,0⟩,[⟨426141287,.earlier 3⟩,⟨1704565146,.earlier 0⟩]⟩,⟨5,⟨1,0,1⟩,[⟨852282574,.earlier 3⟩,⟨1278423860,.earlier 0⟩]⟩,⟨6,⟨4,0,0⟩,[⟨532676608,.earlier 2⟩,⟨1065353217,.earlier 5⟩,⟨2130706431,.earlier 3⟩]⟩,⟨6,⟨2,1,0⟩,[⟨1136376764,.earlier 0⟩,⟨994329669,.earlier 3⟩,⟨1775588694,.earlier 2⟩]⟩,⟨6,⟨0,2,0⟩,[⟨426141287,.earlier 3⟩,⟨1704565146,.earlier 0⟩]⟩,⟨6,⟨1,0,1⟩,[⟨852282574,.earlier 3⟩,⟨1278423860,.earlier 0⟩]⟩,⟨7,⟨4,0,0⟩,[⟨1420470955,.earlier 2⟩,⟨710235478,.earlier 5⟩,⟨1420470952,.earlier 3⟩]⟩,⟨7,⟨2,1,0⟩,[⟨1420470955,.earlier 0⟩,⟨710235478,.earlier 3⟩,⟨1775588694,.earlier 2⟩]⟩,⟨7,⟨0,2,0⟩,[⟨426141287,.earlier 3⟩,⟨1704565146,.earlier 0⟩]⟩,⟨7,⟨1,0,1⟩,[⟨852282574,.earlier 3⟩,⟨1278423860,.earlier 0⟩]⟩,⟨8,⟨2,1,0⟩,[⟨1704565146,.earlier 0⟩,⟨127842386,.earlier 5⟩,⟨852282572,.earlier 4⟩]⟩,⟨8,⟨0,2,0⟩,[⟨852282573,.earlier 4⟩,⟨1704565146,.earlier 0⟩,⟨127842386,.earlier 5⟩]⟩,⟨8,⟨1,0,1⟩,[⟨1704565146,.earlier 4⟩,⟨255684772,.earlier 5⟩,⟨1278423860,.earlier 0⟩]⟩,⟨9,⟨0,2,0⟩,[⟨913159900,.earlier 4⟩]⟩,⟨9,⟨1,0,1⟩,[⟨1217546533,.earlier 4⟩,⟨182631980,.earlier 5⟩]⟩]⟩
private theorem ten_1_p0_1c : Cover 1 1321424 1339224 := Cover.cell ten_1_p0_1 (by decide +kernel)

private def ten_1_p0_2 : Panel := .one ⟨34218,15344,32065,874,5379,26344526112305776,[23270939927088263,23874462309159283,24436109005257915,24958537328728320,25415345124293996,25795403576842005,26087990866223334,26283490677636140,26374159071315925,26354470717861096,26221014753073375,25972342962452018,25607599673323495,25126238185330240,24528479786895654]⟩ ⟨[
  ⟨⟨⟨5,4,[⟨⟨4,0,0⟩,1⟩,⟨⟨2,1,0⟩,2130706432⟩,⟨⟨0,2,0⟩,1⟩,⟨⟨1,0,1⟩,1⟩]⟩,.regular,10,3,[(0,0),(0,0),(0,0),(0,0),(0,1),(0,1),(0,2),(0,3),(1,4),(1,4),(2,5),(3,6),(4,7),(4,8),(5,9)],[[⟨0,5,[⟨10,.tube ⟨2,0,0⟩⟩,⟨2130706428,.tube ⟨1,1,0⟩⟩,⟨10,.tube ⟨0,1,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706429,.tube ⟨0,0,1⟩⟩,⟨1,.tube ⟨0,2,0⟩⟩,⟨2130706428,.tube ⟨3,0,0⟩⟩,⟨2130706423,.tube ⟨1,0,0⟩⟩,⟨1,.tube ⟨2,1,0⟩⟩,⟨1,.tube ⟨4,0,0⟩⟩,⟨5,.tube ⟨0,0,0⟩⟩]⟩,⟨1,4,[⟨4,.tube ⟨2,0,0⟩⟩,⟨4,.tube ⟨0,0,0⟩⟩,⟨2130706432,.tube ⟨1,1,0⟩⟩,⟨4,.tube ⟨0,1,0⟩⟩,⟨2130706432,.tube ⟨0,0,1⟩⟩,⟨2130706432,.tube ⟨3,0,0⟩⟩,⟨2130706427,.tube ⟨1,0,0⟩⟩]⟩,⟨4,3,[⟨1,.tube ⟨2,0,0⟩⟩,⟨1,.tube ⟨0,1,0⟩⟩,⟨2130706430,.tube ⟨1,0,0⟩⟩,⟨3,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,5,[⟨40,.tube ⟨2,0,0⟩⟩,⟨2130706413,.tube ⟨1,1,0⟩⟩,⟨50,.tube ⟨0,1,0⟩⟩,⟨4,.tube ⟨1,0,1⟩⟩,⟨2130706413,.tube ⟨0,0,1⟩⟩,⟨4,.tube ⟨0,2,0⟩⟩,⟨2130706418,.tube ⟨3,0,0⟩⟩,⟨2130706383,.tube ⟨1,0,0⟩⟩,⟨3,.tube ⟨2,1,0⟩⟩,⟨2,.tube ⟨4,0,0⟩⟩,⟨30,.tube ⟨0,0,0⟩⟩]⟩,⟨2,4,[⟨16,.tube ⟨2,0,0⟩⟩,⟨2130706429,.tube ⟨1,1,0⟩⟩,⟨20,.tube ⟨0,1,0⟩⟩,⟨24,.tube ⟨0,0,0⟩⟩,⟨2130706430,.tube ⟨3,0,0⟩⟩,⟨2130706403,.tube ⟨1,0,0⟩⟩,⟨2130706428,.tube ⟨0,0,1⟩⟩]⟩],[⟨0,5,[⟨100,.tube ⟨2,0,0⟩⟩,⟨2130706383,.tube ⟨1,1,0⟩⟩,⟨150,.tube ⟨0,1,0⟩⟩,⟨10,.tube ⟨1,0,1⟩⟩,⟨2130706373,.tube ⟨0,0,1⟩⟩,⟨10,.tube ⟨0,2,0⟩⟩,⟨2130706403,.tube ⟨3,0,0⟩⟩,⟨2130706283,.tube ⟨1,0,0⟩⟩,⟨6,.tube ⟨2,1,0⟩⟩,⟨3,.tube ⟨4,0,0⟩⟩,⟨105,.tube ⟨0,0,0⟩⟩]⟩,⟨3,4,[⟨40,.tube ⟨2,0,0⟩⟩,⟨2130706423,.tube ⟨1,1,0⟩⟩,⟨60,.tube ⟨0,1,0⟩⟩,⟨2130706427,.tube ⟨3,0,0⟩⟩,⟨2130706343,.tube ⟨1,0,0⟩⟩,⟨84,.tube ⟨0,0,0⟩⟩,⟨2130706418,.tube ⟨0,0,1⟩⟩]⟩],[⟨0,5,[⟨140,.tube ⟨2,0,0⟩⟩,⟨2130706333,.tube ⟨1,1,0⟩⟩,⟨350,.tube ⟨0,1,0⟩⟩,⟨20,.tube ⟨1,0,1⟩⟩,⟨2130706293,.tube ⟨0,0,1⟩⟩,⟨20,.tube ⟨0,2,0⟩⟩,⟨2130706403,.tube ⟨3,0,0⟩⟩,⟨2130706223,.tube ⟨1,0,0⟩⟩,⟨10,.tube ⟨2,1,0⟩⟩]⟩,⟨4,4,[⟨20,.tube ⟨2,0,0⟩⟩,⟨20,.tube ⟨0,1,0⟩⟩,⟨2130706323,.tube ⟨1,0,0⟩⟩]⟩],[⟨0,5,[⟨35,.tube ⟨2,0,0⟩⟩,⟨2130706363,.tube ⟨1,1,0⟩⟩,⟨280,.tube ⟨0,1,0⟩⟩,⟨35,.tube ⟨1,0,1⟩⟩,⟨2130706153,.tube ⟨0,0,1⟩⟩,⟨35,.tube ⟨0,2,0⟩⟩]⟩,⟨1,4,[⟨35,.tube ⟨2,0,0⟩⟩,⟨2130705453,.tube ⟨0,0,0⟩⟩,⟨2130706398,.tube ⟨1,1,0⟩⟩,⟨280,.tube ⟨0,1,0⟩⟩,⟨2130706398,.tube ⟨0,0,1⟩⟩]⟩,⟨4,3,[⟨35,.tube ⟨2,0,0⟩⟩,⟨35,.tube ⟨0,1,0⟩⟩]⟩],[⟨0,4,[]⟩,⟨1,3,[]⟩,⟨4,2,[]⟩]]⟩,21790153064148,0⟩,
  ⟨⟨⟨8,4,[⟨⟨2,1,0⟩,2130706432⟩,⟨⟨0,2,0⟩,1⟩]⟩,.regular,10,1,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,1),(1,2),(2,2),(2,2),(2,3),(3,4),(4,5),(5,6)],[[⟨0,5,[⟨1,.tube ⟨0,2,0⟩⟩,⟨2130706426,.tube ⟨1,1,0⟩⟩,⟨13,.tube ⟨2,0,0⟩⟩,⟨2130706430,.tube ⟨3,0,0⟩⟩,⟨2130706412,.tube ⟨1,0,0⟩⟩,⟨1,.tube ⟨2,1,0⟩⟩,⟨21,.tube ⟨0,1,0⟩⟩]⟩,⟨3,3,[⟨1,.tube ⟨2,0,0⟩⟩,⟨2130706427,.tube ⟨1,0,0⟩⟩,⟨20,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,5,[⟨7,.tube ⟨0,2,0⟩⟩,⟨2130706426,.tube ⟨1,1,0⟩⟩,⟨7,.tube ⟨2,0,0⟩⟩]⟩,⟨3,3,[⟨7,.tube ⟨2,0,0⟩⟩,⟨2130706384,.tube ⟨1,0,0⟩⟩]⟩],[⟨0,4,[]⟩,⟨3,2,[]⟩]]⟩,15451038688264,0⟩,
  ⟨⟨⟨2,4,[⟨⟨0,2,0⟩,1065353217⟩,⟨⟨1,0,1⟩,1⟩]⟩,.regular,10,4,[(0,0),(0,1),(0,1),(0,2),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(4,9),(5,10),(6,11),(7,12)],[[⟨0,5,[⟨1065353217,.tube ⟨2,0,0⟩⟩,⟨1065353215,.tube ⟨1,1,0⟩⟩,⟨1,.tube ⟨0,1,0⟩⟩,⟨1065353217,.tube ⟨0,2,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706432,.tube ⟨0,0,1⟩⟩]⟩,⟨3,4,[⟨1065353217,.tube ⟨2,0,0⟩⟩,⟨2130706432,.tube ⟨1,1,0⟩⟩,⟨1,.tube ⟨0,1,0⟩⟩]⟩,⟨4,3,[⟨1065353217,.tube ⟨2,0,0⟩⟩,⟨1,.tube ⟨0,1,0⟩⟩]⟩],[⟨0,5,[⟨1065353217,.tube ⟨2,0,0⟩⟩,⟨1065353215,.tube ⟨1,1,0⟩⟩,⟨2,.tube ⟨0,1,0⟩⟩,⟨1065353217,.tube ⟨0,2,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706431,.tube ⟨0,0,1⟩⟩]⟩,⟨4,4,[⟨1065353217,.tube ⟨2,0,0⟩⟩,⟨1,.tube ⟨0,1,0⟩⟩]⟩],[⟨0,5,[⟨1065353217,.tube ⟨2,0,0⟩⟩,⟨1065353215,.tube ⟨1,1,0⟩⟩,⟨3,.tube ⟨0,1,0⟩⟩,⟨1065353217,.tube ⟨0,2,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706430,.tube ⟨0,0,1⟩⟩]⟩],[⟨0,5,[⟨4,.tube ⟨0,1,0⟩⟩,⟨1065353217,.tube ⟨0,2,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706429,.tube ⟨0,0,1⟩⟩,⟨1065353215,.tube ⟨1,1,0⟩⟩,⟨1065353217,.tube ⟨2,0,0⟩⟩]⟩],[⟨0,5,[⟨1065353217,.tube ⟨0,2,0⟩⟩,⟨5,.tube ⟨0,1,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706428,.tube ⟨0,0,1⟩⟩,⟨1065353215,.tube ⟨1,1,0⟩⟩,⟨1065353217,.tube ⟨2,0,0⟩⟩]⟩,⟨4,4,[⟨1864368129,.tube ⟨3,0,0⟩⟩,⟨1,.tube ⟨0,1,0⟩⟩,⟨799014912,.tube ⟨1,0,0⟩⟩,⟨532676607,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,5,[⟨1065353217,.tube ⟨0,2,0⟩⟩,⟨6,.tube ⟨0,1,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706427,.tube ⟨0,0,1⟩⟩,⟨1065353215,.tube ⟨1,1,0⟩⟩,⟨1065353217,.tube ⟨2,0,0⟩⟩]⟩,⟨3,4,[⟨3,.tube ⟨2,0,0⟩⟩,⟨2130706432,.tube ⟨1,1,0⟩⟩,⟨6,.tube ⟨0,1,0⟩⟩,⟨2130706428,.tube ⟨1,0,0⟩⟩,⟨1065353216,.tube ⟨3,0,0⟩⟩,⟨2,.tube ⟨0,0,0⟩⟩,⟨1065353214,.tube ⟨0,0,1⟩⟩]⟩,⟨4,3,[⟨1065353217,.tube ⟨2,0,0⟩⟩,⟨1,.tube ⟨0,1,0⟩⟩,⟨2130706431,.tube ⟨1,0,0⟩⟩,⟨1065353218,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,4,[⟨319605965,.earlier 1⟩,⟨1065353216,.earlier 0⟩]⟩,⟨3,3,[⟨319605965,.earlier 1⟩,⟨1065353216,.earlier 0⟩]⟩,⟨4,2,[⟨319605965,.earlier 1⟩,⟨1065353216,.earlier 0⟩]⟩],[⟨0,3,[⟨182631980,.earlier 1⟩,⟨1674126483,.earlier 0⟩]⟩,⟨3,2,[⟨182631980,.earlier 1⟩,⟨1674126483,.earlier 0⟩]⟩,⟨4,1,[⟨182631980,.earlier 1⟩,⟨1674126483,.earlier 0⟩]⟩],[⟨0,2,[]⟩,⟨3,1,[]⟩,⟨4,0,[]⟩]]⟩,14239916715104,0⟩,
  ⟨⟨⟨3,4,[⟨⟨2,1,0⟩,2130706427⟩,⟨⟨0,2,0⟩,1⟩]⟩,.regular,10,3,[(0,0),(0,0),(0,1),(0,1),(0,2),(0,2),(1,3),(1,4),(2,5),(2,6),(3,7),(4,8),(5,9),(6,10),(7,11)],[[⟨0,5,[⟨13,.tube ⟨2,0,0⟩⟩,⟨2130706426,.tube ⟨1,1,0⟩⟩,⟨1,.tube ⟨0,2,0⟩⟩,⟨2130706415,.tube ⟨3,0,0⟩⟩,⟨2130706427,.tube ⟨1,0,0⟩⟩,⟨6,.tube ⟨2,1,0⟩⟩,⟨6,.tube ⟨0,1,0⟩⟩]⟩,⟨3,4,[⟨6,.tube ⟨2,0,0⟩⟩,⟨2130706427,.tube ⟨1,0,0⟩⟩,⟨2130706428,.tube ⟨3,0,0⟩⟩]⟩,⟨4,3,[⟨1,.tube ⟨2,0,0⟩⟩,⟨2130706427,.tube ⟨1,0,0⟩⟩]⟩],[⟨0,5,[⟨26,.tube ⟨2,0,0⟩⟩,⟨2130706419,.tube ⟨1,1,0⟩⟩,⟨2,.tube ⟨0,2,0⟩⟩,⟨2130706415,.tube ⟨3,0,0⟩⟩,⟨2130706415,.tube ⟨1,0,0⟩⟩,⟨6,.tube ⟨2,1,0⟩⟩,⟨18,.tube ⟨0,1,0⟩⟩]⟩,⟨4,4,[⟨2,.tube ⟨2,0,0⟩⟩,⟨2130706425,.tube ⟨1,0,0⟩⟩]⟩],[⟨0,5,[⟨2130706415,.tube ⟨3,0,0⟩⟩,⟨2130706412,.tube ⟨1,1,0⟩⟩,⟨3,.tube ⟨0,2,0⟩⟩,⟨2130706397,.tube ⟨1,0,0⟩⟩,⟨6,.tube ⟨2,1,0⟩⟩,⟨36,.tube ⟨0,1,0⟩⟩,⟨39,.tube ⟨2,0,0⟩⟩]⟩],[⟨0,5,[⟨2130706373,.tube ⟨1,0,0⟩⟩,⟨2130706405,.tube ⟨1,1,0⟩⟩,⟨4,.tube ⟨0,2,0⟩⟩,⟨2130706415,.tube ⟨3,0,0⟩⟩,⟨6,.tube ⟨2,1,0⟩⟩,⟨60,.tube ⟨0,1,0⟩⟩,⟨52,.tube ⟨2,0,0⟩⟩]⟩,⟨4,4,[⟨1,.tube ⟨3,0,0⟩⟩,⟨2130706424,.tube ⟨1,0,0⟩⟩,⟨18,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,5,[⟨2130706398,.tube ⟨1,1,0⟩⟩,⟨5,.tube ⟨0,2,0⟩⟩,⟨65,.tube ⟨2,0,0⟩⟩,⟨6,.tube ⟨2,1,0⟩⟩,⟨90,.tube ⟨0,1,0⟩⟩,⟨2130706415,.tube ⟨3,0,0⟩⟩,⟨2130706343,.tube ⟨1,0,0⟩⟩]⟩,⟨3,4,[⟨10,.tube ⟨2,0,0⟩⟩,⟨2130706393,.tube ⟨1,0,0⟩⟩,⟨2130706432,.tube ⟨3,0,0⟩⟩,⟨52,.tube ⟨0,0,0⟩⟩,⟨13,.tube ⟨0,0,1⟩⟩]⟩,⟨4,3,[⟨5,.tube ⟨2,0,0⟩⟩,⟨2130706407,.tube ⟨1,0,0⟩⟩,⟨63,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,4,[⟨6,.earlier 1⟩]⟩,⟨3,3,[⟨6,.earlier 1⟩]⟩,⟨4,2,[⟨6,.earlier 1⟩]⟩],[⟨0,3,[⟨1,.earlier 1⟩]⟩,⟨3,2,[⟨1,.earlier 1⟩]⟩,⟨4,1,[⟨1,.earlier 1⟩]⟩],[⟨0,2,[]⟩,⟨3,1,[]⟩,⟨4,0,[]⟩]]⟩,21789664090043,0⟩,
  ⟨⟨⟨4,4,[⟨⟨4,0,0⟩,3⟩,⟨⟨2,1,0⟩,1065353215⟩,⟨⟨0,2,0⟩,1⟩,⟨⟨1,0,1⟩,1⟩]⟩,.regular,10,0,[(0,0),(0,0),(0,0),(1,1),(1,1),(2,2),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7),(8,8),(9,9),(10,10)],[[⟨0,5,[⟨1,.earlier 1⟩,⟨1598029825,.earlier 0⟩,⟨3,.tube ⟨4,0,0⟩⟩,⟨3,.tube ⟨0,0,0⟩⟩,⟨2130706430,.tube ⟨1,0,0⟩⟩,⟨3,.tube ⟨2,0,0⟩⟩,⟨2130706430,.tube ⟨3,0,0⟩⟩]⟩,⟨3,4,[⟨1065353215,.tube ⟨3,0,0⟩⟩,⟨2130706432,.tube ⟨1,1,0⟩⟩,⟨3,.tube ⟨0,1,0⟩⟩,⟨1065353212,.tube ⟨1,0,0⟩⟩,⟨4,.tube ⟨2,0,0⟩⟩,⟨1065353215,.tube ⟨0,0,1⟩⟩,⟨3,.tube ⟨0,0,0⟩⟩]⟩,⟨4,3,[⟨1,.tube ⟨2,0,0⟩⟩,⟨1,.tube ⟨0,1,0⟩⟩,⟨1065353214,.tube ⟨1,0,0⟩⟩,⟨3,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,4,[⟨3,.earlier 3⟩]⟩,⟨3,3,[⟨3,.earlier 3⟩]⟩,⟨4,2,[⟨3,.earlier 3⟩]⟩],[⟨0,3,[⟨1065353218,.earlier 3⟩]⟩,⟨3,2,[⟨1065353218,.earlier 3⟩]⟩,⟨4,1,[⟨1065353218,.earlier 3⟩]⟩],[⟨0,2,[⟨1,.earlier 3⟩]⟩,⟨3,1,[⟨1,.earlier 3⟩]⟩,⟨4,0,[⟨1,.earlier 3⟩]⟩],[⟨0,1,[⟨532676609,.earlier 3⟩]⟩,⟨3,0,[⟨532676609,.earlier 3⟩]⟩],[⟨0,0,[⟨1704565147,.earlier 3⟩]⟩],[⟨0,0,[]⟩]]⟩,9269236761868,0⟩,
  ⟨⟨⟨2,4,[⟨⟨0,2,0⟩,2130706431⟩,⟨⟨1,0,1⟩,1⟩]⟩,.weighted,6,0,[(0,0),(0,4),(0,7),(0,8),(0,11),(0,14),(0,16),(0,19),(0,21),(0,25),(0,28),(0,31),(0,34),(0,38),(0,42)],[[⟨0,5,[⟨1,.earlier 2⟩,⟨1065353214,.tube ⟨2,0,0⟩⟩,⟨1065353219,.tube ⟨1,1,0⟩⟩,⟨1065353214,.tube ⟨0,2,0⟩⟩]⟩,⟨1,4,[⟨6,.earlier 2⟩,⟨2130706428,.tube ⟨2,0,0⟩⟩,⟨5,.tube ⟨1,1,0⟩⟩,⟨2130706428,.tube ⟨0,1,0⟩⟩,⟨5,.tube ⟨0,0,1⟩⟩]⟩,⟨3,3,[⟨1,.earlier 2⟩,⟨1065353214,.tube ⟨2,0,0⟩⟩]⟩],[⟨0,5,[⟨2130706431,.tube ⟨0,2,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706431,.tube ⟨0,0,1⟩⟩,⟨2130706431,.tube ⟨2,0,0⟩⟩,⟨2,.tube ⟨0,1,0⟩⟩,⟨1,.tube ⟨1,1,0⟩⟩]⟩,⟨1,4,[⟨1065353225,.earlier 2⟩,⟨1598029826,.earlier 1⟩,⟨1065353224,.tube ⟨3,0,0⟩⟩,⟨1065353224,.tube ⟨1,0,0⟩⟩,⟨2130706418,.tube ⟨2,0,0⟩⟩,⟨1065353224,.tube ⟨0,0,1⟩⟩,⟨1065353224,.tube ⟨1,1,0⟩⟩,⟨2130706418,.tube ⟨0,1,0⟩⟩]⟩,⟨3,3,[⟨1,.earlier 2⟩,⟨1065353217,.earlier 1⟩,⟨2130706430,.tube ⟨2,0,0⟩⟩,⟨3,.tube ⟨1,0,0⟩⟩]⟩,⟨4,2,[⟨1,.earlier 2⟩,⟨1065353214,.earlier 1⟩,⟨2130706418,.tube ⟨1,0,0⟩⟩]⟩],[⟨0,5,[⟨3,.tube ⟨0,1,0⟩⟩,⟨2130706431,.tube ⟨0,2,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706430,.tube ⟨0,0,1⟩⟩,⟨1,.tube ⟨1,1,0⟩⟩,⟨2130706431,.tube ⟨2,0,0⟩⟩]⟩,⟨1,4,[⟨11,.earlier 2⟩,⟨1598029826,.earlier 1⟩,⟨15,.tube ⟨3,0,0⟩⟩,⟨45,.tube ⟨1,0,0⟩⟩,⟨2130706418,.tube ⟨0,0,0⟩⟩,⟨2130706388,.tube ⟨2,0,0⟩⟩,⟨15,.tube ⟨0,0,1⟩⟩,⟨15,.tube ⟨1,1,0⟩⟩,⟨2130706388,.tube ⟨0,1,0⟩⟩,⟨5,.earlier 0⟩]⟩,⟨3,3,[⟨1065353215,.earlier 2⟩,⟨1598029821,.tube ⟨2,0,0⟩⟩,⟨1065353224,.tube ⟨1,0,0⟩⟩,⟨1065353209,.tube ⟨0,0,0⟩⟩,⟨1065353219,.earlier 0⟩]⟩,⟨4,2,[⟨1,.earlier 2⟩,⟨532676607,.earlier 1⟩,⟨1065353209,.tube ⟨1,0,0⟩⟩]⟩],[⟨0,5,[⟨4,.tube ⟨0,1,0⟩⟩,⟨2130706431,.tube ⟨0,2,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706429,.tube ⟨0,0,1⟩⟩,⟨1,.tube ⟨1,1,0⟩⟩,⟨2130706431,.tube ⟨2,0,0⟩⟩]⟩,⟨2,4,[⟨10,.tube ⟨1,1,0⟩⟩,⟨2130706393,.tube ⟨0,1,0⟩⟩,⟨11,.earlier 2⟩,⟨2130706428,.tube ⟨0,0,0⟩⟩,⟨2130706408,.tube ⟨2,0,0⟩⟩,⟨15,.tube ⟨0,0,1⟩⟩,⟨1775588695,.earlier 1⟩,⟨30,.tube ⟨1,0,0⟩⟩,⟨5,.tube ⟨3,0,0⟩⟩]⟩,⟨3,3,[⟨10,.earlier 4⟩,⟨2130706424,.earlier 2⟩,⟨2130706428,.tube ⟨2,0,0⟩⟩,⟨15,.tube ⟨1,0,0⟩⟩,⟨2130706408,.tube ⟨0,0,0⟩⟩,⟨355117738,.earlier 1⟩]⟩],[⟨0,5,[⟨2130706431,.tube ⟨0,2,0⟩⟩,⟨5,.tube ⟨0,1,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706428,.tube ⟨0,0,1⟩⟩,⟨1,.tube ⟨1,1,0⟩⟩,⟨2130706431,.tube ⟨2,0,0⟩⟩]⟩,⟨1,4,[⟨1065353209,.earlier 4⟩,⟨16,.earlier 2⟩,⟨2130706418,.tube ⟨3,0,0⟩⟩,⟨2130706283,.tube ⟨1,0,0⟩⟩,⟨150,.tube ⟨0,0,0⟩⟩,⟨75,.tube ⟨2,0,0⟩⟩,⟨2130706418,.tube ⟨0,0,1⟩⟩,⟨2130706418,.tube ⟨1,1,0⟩⟩,⟨75,.tube ⟨0,1,0⟩⟩,⟨1598029826,.earlier 1⟩]⟩,⟨4,3,[⟨2130706431,.tube ⟨2,0,0⟩⟩,⟨1,.tube ⟨0,1,0⟩⟩,⟨6,.tube ⟨1,0,0⟩⟩,⟨2130706421,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,5,[⟨2130706431,.tube ⟨0,2,0⟩⟩,⟨6,.tube ⟨0,1,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706427,.tube ⟨0,0,1⟩⟩,⟨1,.tube ⟨1,1,0⟩⟩,⟨2130706431,.tube ⟨2,0,0⟩⟩]⟩,⟨1,4,[⟨1065353214,.earlier 4⟩,⟨1065353235,.earlier 2⟩,⟨1065353209,.tube ⟨3,0,0⟩⟩,⟨1065353104,.tube ⟨1,0,0⟩⟩,⟨150,.tube ⟨0,0,0⟩⟩,⟨45,.tube ⟨2,0,0⟩⟩,⟨1065353209,.tube ⟨0,0,1⟩⟩,⟨1065353209,.tube ⟨1,1,0⟩⟩,⟨45,.tube ⟨0,1,0⟩⟩,⟨1598029826,.earlier 1⟩]⟩,⟨4,3,[⟨2130706431,.tube ⟨2,0,0⟩⟩,⟨1,.tube ⟨0,1,0⟩⟩,⟨8,.tube ⟨1,0,0⟩⟩,⟨2130706412,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,5,[⟨2130706431,.tube ⟨2,0,0⟩⟩,⟨2130706431,.tube ⟨0,2,0⟩⟩,⟨7,.tube ⟨0,1,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706426,.tube ⟨0,0,1⟩⟩,⟨1,.tube ⟨1,1,0⟩⟩]⟩,⟨1,4,[⟨852282573,.earlier 4⟩,⟨2130706430,.earlier 3⟩,⟨2130706428,.tube ⟨3,0,0⟩⟩,⟨2130706328,.tube ⟨1,0,0⟩⟩,⟨175,.tube ⟨0,0,0⟩⟩,⟨35,.tube ⟨2,0,0⟩⟩,⟨2130706428,.tube ⟨0,0,1⟩⟩,⟨2130706428,.tube ⟨1,1,0⟩⟩,⟨35,.tube ⟨0,1,0⟩⟩]⟩,⟨4,3,[⟨2130706431,.tube ⟨2,0,0⟩⟩,⟨1,.tube ⟨0,1,0⟩⟩,⟨10,.tube ⟨1,0,0⟩⟩]⟩],[⟨0,0,[⟨182631980,.earlier 4⟩,⟨1521933166,.earlier 3⟩]⟩],[⟨0,0,[]⟩]]⟩,24758103030204,0⟩],.weight,[⟨2,⟨0,2,0⟩,[⟨426141287,.earlier 3⟩,⟨1704565146,.earlier 0⟩]⟩,⟨2,⟨1,0,1⟩,[⟨1278423860,.earlier 0⟩,⟨852282574,.earlier 3⟩]⟩,⟨3,⟨2,1,0⟩,[⟨284094191,.earlier 0⟩,⟨1846612242,.earlier 3⟩,⟨1775588694,.earlier 2⟩]⟩,⟨3,⟨0,2,0⟩,[⟨1704565146,.earlier 0⟩,⟨426141287,.earlier 3⟩]⟩,⟨3,⟨1,0,1⟩,[⟨852282574,.earlier 3⟩,⟨1278423860,.earlier 0⟩]⟩,⟨4,⟨4,0,0⟩,[⟨710235478,.earlier 1⟩,⟨1420470955,.earlier 3⟩,⟨887794347,.earlier 2⟩]⟩,⟨4,⟨2,1,0⟩,[⟨568188382,.earlier 0⟩,⟨1562518051,.earlier 3⟩,⟨1775588694,.earlier 2⟩]⟩,⟨4,⟨0,2,0⟩,[⟨1704565146,.earlier 0⟩,⟨426141287,.earlier 3⟩]⟩,⟨4,⟨1,0,1⟩,[⟨852282574,.earlier 3⟩,⟨1278423860,.earlier 0⟩]⟩,⟨5,⟨4,0,0⟩,[⟨1775588694,.earlier 2⟩,⟨1,.earlier 5⟩,⟨2130706432,.earlier 3⟩]⟩,⟨5,⟨2,1,0⟩,[⟨852282573,.earlier 0⟩,⟨1278423860,.earlier 3⟩,⟨1775588694,.earlier 2⟩]⟩,⟨5,⟨0,2,0⟩,[⟨426141287,.earlier 3⟩,⟨1704565146,.earlier 0⟩]⟩,⟨5,⟨1,0,1⟩,[⟨852282574,.earlier 3⟩,⟨1278423860,.earlier 0⟩]⟩,⟨6,⟨4,0,0⟩,[⟨532676608,.earlier 2⟩,⟨1065353217,.earlier 5⟩,⟨2130706431,.earlier 3⟩]⟩,⟨6,⟨2,1,0⟩,[⟨1136376764,.earlier 0⟩,⟨994329669,.earlier 3⟩,⟨1775588694,.earlier 2⟩]⟩,⟨6,⟨0,2,0⟩,[⟨426141287,.earlier 3⟩,⟨1704565146,.earlier 0⟩]⟩,⟨6,⟨1,0,1⟩,[⟨852282574,.earlier 3⟩,⟨1278423860,.earlier 0⟩]⟩,⟨7,⟨4,0,0⟩,[⟨1420470955,.earlier 2⟩,⟨710235478,.earlier 5⟩,⟨1420470952,.earlier 3⟩]⟩,⟨7,⟨2,1,0⟩,[⟨1420470955,.earlier 0⟩,⟨710235478,.earlier 3⟩,⟨1775588694,.earlier 2⟩]⟩,⟨7,⟨0,2,0⟩,[⟨426141287,.earlier 3⟩,⟨1704565146,.earlier 0⟩]⟩,⟨7,⟨1,0,1⟩,[⟨852282574,.earlier 3⟩,⟨1278423860,.earlier 0⟩]⟩,⟨8,⟨2,1,0⟩,[⟨1704565146,.earlier 0⟩,⟨127842386,.earlier 5⟩,⟨852282572,.earlier 4⟩]⟩,⟨8,⟨0,2,0⟩,[⟨852282573,.earlier 4⟩,⟨1704565146,.earlier 0⟩,⟨127842386,.earlier 5⟩]⟩,⟨8,⟨1,0,1⟩,[⟨1704565146,.earlier 4⟩,⟨255684772,.earlier 5⟩,⟨1278423860,.earlier 0⟩]⟩,⟨9,⟨0,2,0⟩,[⟨913159900,.earlier 4⟩]⟩,⟨9,⟨1,0,1⟩,[⟨1217546533,.earlier 4⟩,⟨182631980,.earlier 5⟩]⟩]⟩
private theorem ten_1_p0_2c : Cover 1 1339225 1363347 := Cover.cell ten_1_p0_2 (by decide +kernel)

private def ten_1_p0_3 : Panel := .one ⟨34218,15344,32216,874,5379,26658835293078856,[23573739496913830,24173581284888212,24731966714275792,25251339364845382,25708371960207972,26089879378861074,26385099097285175,26584238050148894,26679296238022211,26664464509979460,26536083544729220,26292559443128373,25933006267949425,25456837439118682,24863966067900391]⟩ ⟨[
  ⟨⟨⟨5,4,[⟨⟨4,0,0⟩,1⟩,⟨⟨2,1,0⟩,2130706432⟩,⟨⟨0,2,0⟩,1⟩,⟨⟨1,0,1⟩,1⟩]⟩,.regular,10,3,[(0,0),(0,0),(0,0),(0,0),(0,1),(0,1),(0,2),(0,3),(1,4),(1,4),(2,5),(3,6),(4,7),(4,8),(5,9)],[[⟨0,5,[⟨10,.tube ⟨2,0,0⟩⟩,⟨2130706428,.tube ⟨1,1,0⟩⟩,⟨10,.tube ⟨0,1,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706429,.tube ⟨0,0,1⟩⟩,⟨1,.tube ⟨0,2,0⟩⟩,⟨2130706428,.tube ⟨3,0,0⟩⟩,⟨2130706423,.tube ⟨1,0,0⟩⟩,⟨1,.tube ⟨2,1,0⟩⟩,⟨1,.tube ⟨4,0,0⟩⟩,⟨5,.tube ⟨0,0,0⟩⟩]⟩,⟨1,4,[⟨4,.tube ⟨2,0,0⟩⟩,⟨4,.tube ⟨0,0,0⟩⟩,⟨2130706432,.tube ⟨1,1,0⟩⟩,⟨4,.tube ⟨0,1,0⟩⟩,⟨2130706432,.tube ⟨0,0,1⟩⟩,⟨2130706432,.tube ⟨3,0,0⟩⟩,⟨2130706427,.tube ⟨1,0,0⟩⟩]⟩,⟨4,3,[⟨1,.tube ⟨2,0,0⟩⟩,⟨1,.tube ⟨0,1,0⟩⟩,⟨2130706430,.tube ⟨1,0,0⟩⟩,⟨3,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,5,[⟨40,.tube ⟨2,0,0⟩⟩,⟨2130706413,.tube ⟨1,1,0⟩⟩,⟨50,.tube ⟨0,1,0⟩⟩,⟨4,.tube ⟨1,0,1⟩⟩,⟨2130706413,.tube ⟨0,0,1⟩⟩,⟨4,.tube ⟨0,2,0⟩⟩,⟨2130706418,.tube ⟨3,0,0⟩⟩,⟨2130706383,.tube ⟨1,0,0⟩⟩,⟨3,.tube ⟨2,1,0⟩⟩,⟨2,.tube ⟨4,0,0⟩⟩,⟨30,.tube ⟨0,0,0⟩⟩]⟩,⟨2,4,[⟨16,.tube ⟨2,0,0⟩⟩,⟨2130706429,.tube ⟨1,1,0⟩⟩,⟨20,.tube ⟨0,1,0⟩⟩,⟨24,.tube ⟨0,0,0⟩⟩,⟨2130706430,.tube ⟨3,0,0⟩⟩,⟨2130706403,.tube ⟨1,0,0⟩⟩,⟨2130706428,.tube ⟨0,0,1⟩⟩]⟩],[⟨0,5,[⟨100,.tube ⟨2,0,0⟩⟩,⟨2130706383,.tube ⟨1,1,0⟩⟩,⟨150,.tube ⟨0,1,0⟩⟩,⟨10,.tube ⟨1,0,1⟩⟩,⟨2130706373,.tube ⟨0,0,1⟩⟩,⟨10,.tube ⟨0,2,0⟩⟩,⟨2130706403,.tube ⟨3,0,0⟩⟩,⟨2130706283,.tube ⟨1,0,0⟩⟩,⟨6,.tube ⟨2,1,0⟩⟩,⟨3,.tube ⟨4,0,0⟩⟩,⟨105,.tube ⟨0,0,0⟩⟩]⟩,⟨3,4,[⟨40,.tube ⟨2,0,0⟩⟩,⟨2130706423,.tube ⟨1,1,0⟩⟩,⟨60,.tube ⟨0,1,0⟩⟩,⟨2130706427,.tube ⟨3,0,0⟩⟩,⟨2130706343,.tube ⟨1,0,0⟩⟩,⟨84,.tube ⟨0,0,0⟩⟩,⟨2130706418,.tube ⟨0,0,1⟩⟩]⟩],[⟨0,5,[⟨140,.tube ⟨2,0,0⟩⟩,⟨2130706333,.tube ⟨1,1,0⟩⟩,⟨350,.tube ⟨0,1,0⟩⟩,⟨20,.tube ⟨1,0,1⟩⟩,⟨2130706293,.tube ⟨0,0,1⟩⟩,⟨20,.tube ⟨0,2,0⟩⟩,⟨2130706403,.tube ⟨3,0,0⟩⟩,⟨2130706223,.tube ⟨1,0,0⟩⟩,⟨10,.tube ⟨2,1,0⟩⟩]⟩,⟨4,4,[⟨20,.tube ⟨2,0,0⟩⟩,⟨20,.tube ⟨0,1,0⟩⟩,⟨2130706323,.tube ⟨1,0,0⟩⟩]⟩],[⟨0,5,[⟨35,.tube ⟨2,0,0⟩⟩,⟨2130706363,.tube ⟨1,1,0⟩⟩,⟨280,.tube ⟨0,1,0⟩⟩,⟨35,.tube ⟨1,0,1⟩⟩,⟨2130706153,.tube ⟨0,0,1⟩⟩,⟨35,.tube ⟨0,2,0⟩⟩]⟩,⟨1,4,[⟨35,.tube ⟨2,0,0⟩⟩,⟨2130705453,.tube ⟨0,0,0⟩⟩,⟨2130706398,.tube ⟨1,1,0⟩⟩,⟨280,.tube ⟨0,1,0⟩⟩,⟨2130706398,.tube ⟨0,0,1⟩⟩]⟩,⟨4,3,[⟨35,.tube ⟨2,0,0⟩⟩,⟨35,.tube ⟨0,1,0⟩⟩]⟩],[⟨0,4,[]⟩,⟨1,3,[]⟩,⟨4,2,[]⟩]]⟩,23001277707773,0⟩,
  ⟨⟨⟨8,4,[⟨⟨2,1,0⟩,2130706432⟩,⟨⟨0,2,0⟩,1⟩]⟩,.regular,10,1,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,1),(1,2),(2,2),(2,2),(2,3),(3,4),(4,5),(5,6)],[[⟨0,5,[⟨1,.tube ⟨0,2,0⟩⟩,⟨2130706426,.tube ⟨1,1,0⟩⟩,⟨13,.tube ⟨2,0,0⟩⟩,⟨2130706430,.tube ⟨3,0,0⟩⟩,⟨2130706412,.tube ⟨1,0,0⟩⟩,⟨1,.tube ⟨2,1,0⟩⟩,⟨21,.tube ⟨0,1,0⟩⟩]⟩,⟨3,3,[⟨1,.tube ⟨2,0,0⟩⟩,⟨2130706427,.tube ⟨1,0,0⟩⟩,⟨20,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,5,[⟨7,.tube ⟨0,2,0⟩⟩,⟨2130706426,.tube ⟨1,1,0⟩⟩,⟨7,.tube ⟨2,0,0⟩⟩]⟩,⟨3,3,[⟨7,.tube ⟨2,0,0⟩⟩,⟨2130706384,.tube ⟨1,0,0⟩⟩]⟩],[⟨0,4,[]⟩,⟨3,2,[]⟩]]⟩,14135421479478,0⟩,
  ⟨⟨⟨2,4,[⟨⟨0,2,0⟩,1065353217⟩,⟨⟨1,0,1⟩,1⟩]⟩,.regular,10,4,[(0,0),(0,1),(0,1),(0,2),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(4,9),(5,10),(6,11),(7,12)],[[⟨0,5,[⟨1065353217,.tube ⟨2,0,0⟩⟩,⟨1065353215,.tube ⟨1,1,0⟩⟩,⟨1,.tube ⟨0,1,0⟩⟩,⟨1065353217,.tube ⟨0,2,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706432,.tube ⟨0,0,1⟩⟩]⟩,⟨3,4,[⟨1065353217,.tube ⟨2,0,0⟩⟩,⟨2130706432,.tube ⟨1,1,0⟩⟩,⟨1,.tube ⟨0,1,0⟩⟩]⟩,⟨4,3,[⟨1065353217,.tube ⟨2,0,0⟩⟩,⟨1,.tube ⟨0,1,0⟩⟩]⟩],[⟨0,5,[⟨1065353217,.tube ⟨2,0,0⟩⟩,⟨1065353215,.tube ⟨1,1,0⟩⟩,⟨2,.tube ⟨0,1,0⟩⟩,⟨1065353217,.tube ⟨0,2,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706431,.tube ⟨0,0,1⟩⟩]⟩,⟨4,4,[⟨1065353217,.tube ⟨2,0,0⟩⟩,⟨1,.tube ⟨0,1,0⟩⟩]⟩],[⟨0,5,[⟨1065353217,.tube ⟨2,0,0⟩⟩,⟨1065353215,.tube ⟨1,1,0⟩⟩,⟨3,.tube ⟨0,1,0⟩⟩,⟨1065353217,.tube ⟨0,2,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706430,.tube ⟨0,0,1⟩⟩]⟩],[⟨0,5,[⟨4,.tube ⟨0,1,0⟩⟩,⟨1065353217,.tube ⟨0,2,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706429,.tube ⟨0,0,1⟩⟩,⟨1065353215,.tube ⟨1,1,0⟩⟩,⟨1065353217,.tube ⟨2,0,0⟩⟩]⟩],[⟨0,5,[⟨1065353217,.tube ⟨0,2,0⟩⟩,⟨5,.tube ⟨0,1,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706428,.tube ⟨0,0,1⟩⟩,⟨1065353215,.tube ⟨1,1,0⟩⟩,⟨1065353217,.tube ⟨2,0,0⟩⟩]⟩,⟨4,4,[⟨1864368129,.tube ⟨3,0,0⟩⟩,⟨1,.tube ⟨0,1,0⟩⟩,⟨799014912,.tube ⟨1,0,0⟩⟩,⟨532676607,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,5,[⟨1065353217,.tube ⟨0,2,0⟩⟩,⟨6,.tube ⟨0,1,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706427,.tube ⟨0,0,1⟩⟩,⟨1065353215,.tube ⟨1,1,0⟩⟩,⟨1065353217,.tube ⟨2,0,0⟩⟩]⟩,⟨3,4,[⟨3,.tube ⟨2,0,0⟩⟩,⟨2130706432,.tube ⟨1,1,0⟩⟩,⟨6,.tube ⟨0,1,0⟩⟩,⟨2130706428,.tube ⟨1,0,0⟩⟩,⟨1065353216,.tube ⟨3,0,0⟩⟩,⟨2,.tube ⟨0,0,0⟩⟩,⟨1065353214,.tube ⟨0,0,1⟩⟩]⟩,⟨4,3,[⟨1065353217,.tube ⟨2,0,0⟩⟩,⟨1,.tube ⟨0,1,0⟩⟩,⟨2130706431,.tube ⟨1,0,0⟩⟩,⟨1065353218,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,4,[⟨319605965,.earlier 1⟩,⟨1065353216,.earlier 0⟩]⟩,⟨3,3,[⟨319605965,.earlier 1⟩,⟨1065353216,.earlier 0⟩]⟩,⟨4,2,[⟨319605965,.earlier 1⟩,⟨1065353216,.earlier 0⟩]⟩],[⟨0,3,[⟨182631980,.earlier 1⟩,⟨1674126483,.earlier 0⟩]⟩,⟨3,2,[⟨182631980,.earlier 1⟩,⟨1674126483,.earlier 0⟩]⟩,⟨4,1,[⟨182631980,.earlier 1⟩,⟨1674126483,.earlier 0⟩]⟩],[⟨0,2,[]⟩,⟨3,1,[]⟩,⟨4,0,[]⟩]]⟩,12703840609057,0⟩,
  ⟨⟨⟨3,4,[⟨⟨2,1,0⟩,2130706427⟩,⟨⟨0,2,0⟩,1⟩]⟩,.regular,10,3,[(0,0),(0,0),(0,1),(0,1),(0,2),(0,2),(1,3),(1,4),(2,5),(2,6),(3,7),(4,8),(5,9),(6,10),(7,11)],[[⟨0,5,[⟨13,.tube ⟨2,0,0⟩⟩,⟨2130706426,.tube ⟨1,1,0⟩⟩,⟨1,.tube ⟨0,2,0⟩⟩,⟨2130706415,.tube ⟨3,0,0⟩⟩,⟨2130706427,.tube ⟨1,0,0⟩⟩,⟨6,.tube ⟨2,1,0⟩⟩,⟨6,.tube ⟨0,1,0⟩⟩]⟩,⟨3,4,[⟨6,.tube ⟨2,0,0⟩⟩,⟨2130706427,.tube ⟨1,0,0⟩⟩,⟨2130706428,.tube ⟨3,0,0⟩⟩]⟩,⟨4,3,[⟨1,.tube ⟨2,0,0⟩⟩,⟨2130706427,.tube ⟨1,0,0⟩⟩]⟩],[⟨0,5,[⟨26,.tube ⟨2,0,0⟩⟩,⟨2130706419,.tube ⟨1,1,0⟩⟩,⟨2,.tube ⟨0,2,0⟩⟩,⟨2130706415,.tube ⟨3,0,0⟩⟩,⟨2130706415,.tube ⟨1,0,0⟩⟩,⟨6,.tube ⟨2,1,0⟩⟩,⟨18,.tube ⟨0,1,0⟩⟩]⟩,⟨4,4,[⟨2,.tube ⟨2,0,0⟩⟩,⟨2130706425,.tube ⟨1,0,0⟩⟩]⟩],[⟨0,5,[⟨2130706415,.tube ⟨3,0,0⟩⟩,⟨2130706412,.tube ⟨1,1,0⟩⟩,⟨3,.tube ⟨0,2,0⟩⟩,⟨2130706397,.tube ⟨1,0,0⟩⟩,⟨6,.tube ⟨2,1,0⟩⟩,⟨36,.tube ⟨0,1,0⟩⟩,⟨39,.tube ⟨2,0,0⟩⟩]⟩],[⟨0,5,[⟨2130706373,.tube ⟨1,0,0⟩⟩,⟨2130706405,.tube ⟨1,1,0⟩⟩,⟨4,.tube ⟨0,2,0⟩⟩,⟨2130706415,.tube ⟨3,0,0⟩⟩,⟨6,.tube ⟨2,1,0⟩⟩,⟨60,.tube ⟨0,1,0⟩⟩,⟨52,.tube ⟨2,0,0⟩⟩]⟩,⟨4,4,[⟨1,.tube ⟨3,0,0⟩⟩,⟨2130706424,.tube ⟨1,0,0⟩⟩,⟨18,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,5,[⟨2130706398,.tube ⟨1,1,0⟩⟩,⟨5,.tube ⟨0,2,0⟩⟩,⟨65,.tube ⟨2,0,0⟩⟩,⟨6,.tube ⟨2,1,0⟩⟩,⟨90,.tube ⟨0,1,0⟩⟩,⟨2130706415,.tube ⟨3,0,0⟩⟩,⟨2130706343,.tube ⟨1,0,0⟩⟩]⟩,⟨3,4,[⟨10,.tube ⟨2,0,0⟩⟩,⟨2130706393,.tube ⟨1,0,0⟩⟩,⟨2130706432,.tube ⟨3,0,0⟩⟩,⟨52,.tube ⟨0,0,0⟩⟩,⟨13,.tube ⟨0,0,1⟩⟩]⟩,⟨4,3,[⟨5,.tube ⟨2,0,0⟩⟩,⟨2130706407,.tube ⟨1,0,0⟩⟩,⟨63,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,4,[⟨6,.earlier 1⟩]⟩,⟨3,3,[⟨6,.earlier 1⟩]⟩,⟨4,2,[⟨6,.earlier 1⟩]⟩],[⟨0,3,[⟨1,.earlier 1⟩]⟩,⟨3,2,[⟨1,.earlier 1⟩]⟩,⟨4,1,[⟨1,.earlier 1⟩]⟩],[⟨0,2,[]⟩,⟨3,1,[]⟩,⟨4,0,[]⟩]]⟩,23000488641642,0⟩,
  ⟨⟨⟨4,4,[⟨⟨4,0,0⟩,3⟩,⟨⟨2,1,0⟩,1065353215⟩,⟨⟨0,2,0⟩,1⟩,⟨⟨1,0,1⟩,1⟩]⟩,.regular,10,0,[(0,0),(0,0),(0,0),(1,1),(1,1),(2,2),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7),(8,8),(9,9),(10,10)],[[⟨0,5,[⟨1,.earlier 1⟩,⟨1598029825,.earlier 0⟩,⟨3,.tube ⟨4,0,0⟩⟩,⟨3,.tube ⟨0,0,0⟩⟩,⟨2130706430,.tube ⟨1,0,0⟩⟩,⟨3,.tube ⟨2,0,0⟩⟩,⟨2130706430,.tube ⟨3,0,0⟩⟩]⟩,⟨3,4,[⟨1065353215,.tube ⟨3,0,0⟩⟩,⟨2130706432,.tube ⟨1,1,0⟩⟩,⟨3,.tube ⟨0,1,0⟩⟩,⟨1065353212,.tube ⟨1,0,0⟩⟩,⟨4,.tube ⟨2,0,0⟩⟩,⟨1065353215,.tube ⟨0,0,1⟩⟩,⟨3,.tube ⟨0,0,0⟩⟩]⟩,⟨4,3,[⟨1,.tube ⟨2,0,0⟩⟩,⟨1,.tube ⟨0,1,0⟩⟩,⟨1065353214,.tube ⟨1,0,0⟩⟩,⟨3,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,4,[⟨3,.earlier 3⟩]⟩,⟨3,3,[⟨3,.earlier 3⟩]⟩,⟨4,2,[⟨3,.earlier 3⟩]⟩],[⟨0,3,[⟨1065353218,.earlier 3⟩]⟩,⟨3,2,[⟨1065353218,.earlier 3⟩]⟩,⟨4,1,[⟨1065353218,.earlier 3⟩]⟩],[⟨0,2,[⟨1,.earlier 3⟩]⟩,⟨3,1,[⟨1,.earlier 3⟩]⟩,⟨4,0,[⟨1,.earlier 3⟩]⟩],[⟨0,1,[⟨532676609,.earlier 3⟩]⟩,⟨3,0,[⟨532676609,.earlier 3⟩]⟩],[⟨0,0,[⟨1704565147,.earlier 3⟩]⟩],[⟨0,0,[]⟩]]⟩,7504342721115,0⟩,
  ⟨⟨⟨2,4,[⟨⟨0,2,0⟩,2130706431⟩,⟨⟨1,0,1⟩,1⟩]⟩,.weighted,6,0,[(0,0),(0,4),(0,7),(0,8),(0,11),(0,14),(0,16),(0,19),(0,21),(0,25),(0,28),(0,31),(0,34),(0,38),(0,42)],[[⟨0,5,[⟨1,.earlier 2⟩,⟨1065353214,.tube ⟨2,0,0⟩⟩,⟨1065353219,.tube ⟨1,1,0⟩⟩,⟨1065353214,.tube ⟨0,2,0⟩⟩]⟩,⟨1,4,[⟨6,.earlier 2⟩,⟨2130706428,.tube ⟨2,0,0⟩⟩,⟨5,.tube ⟨1,1,0⟩⟩,⟨2130706428,.tube ⟨0,1,0⟩⟩,⟨5,.tube ⟨0,0,1⟩⟩]⟩,⟨3,3,[⟨1,.earlier 2⟩,⟨1065353214,.tube ⟨2,0,0⟩⟩]⟩],[⟨0,5,[⟨2130706431,.tube ⟨0,2,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706431,.tube ⟨0,0,1⟩⟩,⟨2130706431,.tube ⟨2,0,0⟩⟩,⟨2,.tube ⟨0,1,0⟩⟩,⟨1,.tube ⟨1,1,0⟩⟩]⟩,⟨1,4,[⟨1065353225,.earlier 2⟩,⟨1598029826,.earlier 1⟩,⟨1065353224,.tube ⟨3,0,0⟩⟩,⟨1065353224,.tube ⟨1,0,0⟩⟩,⟨2130706418,.tube ⟨2,0,0⟩⟩,⟨1065353224,.tube ⟨0,0,1⟩⟩,⟨1065353224,.tube ⟨1,1,0⟩⟩,⟨2130706418,.tube ⟨0,1,0⟩⟩]⟩,⟨3,3,[⟨1,.earlier 2⟩,⟨1065353217,.earlier 1⟩,⟨2130706430,.tube ⟨2,0,0⟩⟩,⟨3,.tube ⟨1,0,0⟩⟩]⟩,⟨4,2,[⟨1,.earlier 2⟩,⟨1065353214,.earlier 1⟩,⟨2130706418,.tube ⟨1,0,0⟩⟩]⟩],[⟨0,5,[⟨3,.tube ⟨0,1,0⟩⟩,⟨2130706431,.tube ⟨0,2,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706430,.tube ⟨0,0,1⟩⟩,⟨1,.tube ⟨1,1,0⟩⟩,⟨2130706431,.tube ⟨2,0,0⟩⟩]⟩,⟨1,4,[⟨11,.earlier 2⟩,⟨1598029826,.earlier 1⟩,⟨15,.tube ⟨3,0,0⟩⟩,⟨45,.tube ⟨1,0,0⟩⟩,⟨2130706418,.tube ⟨0,0,0⟩⟩,⟨2130706388,.tube ⟨2,0,0⟩⟩,⟨15,.tube ⟨0,0,1⟩⟩,⟨15,.tube ⟨1,1,0⟩⟩,⟨2130706388,.tube ⟨0,1,0⟩⟩,⟨5,.earlier 0⟩]⟩,⟨3,3,[⟨1065353215,.earlier 2⟩,⟨1598029821,.tube ⟨2,0,0⟩⟩,⟨1065353224,.tube ⟨1,0,0⟩⟩,⟨1065353209,.tube ⟨0,0,0⟩⟩,⟨1065353219,.earlier 0⟩]⟩,⟨4,2,[⟨1,.earlier 2⟩,⟨532676607,.earlier 1⟩,⟨1065353209,.tube ⟨1,0,0⟩⟩]⟩],[⟨0,5,[⟨4,.tube ⟨0,1,0⟩⟩,⟨2130706431,.tube ⟨0,2,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706429,.tube ⟨0,0,1⟩⟩,⟨1,.tube ⟨1,1,0⟩⟩,⟨2130706431,.tube ⟨2,0,0⟩⟩]⟩,⟨2,4,[⟨10,.tube ⟨1,1,0⟩⟩,⟨2130706393,.tube ⟨0,1,0⟩⟩,⟨11,.earlier 2⟩,⟨2130706428,.tube ⟨0,0,0⟩⟩,⟨2130706408,.tube ⟨2,0,0⟩⟩,⟨15,.tube ⟨0,0,1⟩⟩,⟨1775588695,.earlier 1⟩,⟨30,.tube ⟨1,0,0⟩⟩,⟨5,.tube ⟨3,0,0⟩⟩]⟩,⟨3,3,[⟨10,.earlier 4⟩,⟨2130706424,.earlier 2⟩,⟨2130706428,.tube ⟨2,0,0⟩⟩,⟨15,.tube ⟨1,0,0⟩⟩,⟨2130706408,.tube ⟨0,0,0⟩⟩,⟨355117738,.earlier 1⟩]⟩],[⟨0,5,[⟨2130706431,.tube ⟨0,2,0⟩⟩,⟨5,.tube ⟨0,1,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706428,.tube ⟨0,0,1⟩⟩,⟨1,.tube ⟨1,1,0⟩⟩,⟨2130706431,.tube ⟨2,0,0⟩⟩]⟩,⟨1,4,[⟨1065353209,.earlier 4⟩,⟨16,.earlier 2⟩,⟨2130706418,.tube ⟨3,0,0⟩⟩,⟨2130706283,.tube ⟨1,0,0⟩⟩,⟨150,.tube ⟨0,0,0⟩⟩,⟨75,.tube ⟨2,0,0⟩⟩,⟨2130706418,.tube ⟨0,0,1⟩⟩,⟨2130706418,.tube ⟨1,1,0⟩⟩,⟨75,.tube ⟨0,1,0⟩⟩,⟨1598029826,.earlier 1⟩]⟩,⟨4,3,[⟨2130706431,.tube ⟨2,0,0⟩⟩,⟨1,.tube ⟨0,1,0⟩⟩,⟨6,.tube ⟨1,0,0⟩⟩,⟨2130706421,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,5,[⟨2130706431,.tube ⟨0,2,0⟩⟩,⟨6,.tube ⟨0,1,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706427,.tube ⟨0,0,1⟩⟩,⟨1,.tube ⟨1,1,0⟩⟩,⟨2130706431,.tube ⟨2,0,0⟩⟩]⟩,⟨1,4,[⟨1065353214,.earlier 4⟩,⟨1065353235,.earlier 2⟩,⟨1065353209,.tube ⟨3,0,0⟩⟩,⟨1065353104,.tube ⟨1,0,0⟩⟩,⟨150,.tube ⟨0,0,0⟩⟩,⟨45,.tube ⟨2,0,0⟩⟩,⟨1065353209,.tube ⟨0,0,1⟩⟩,⟨1065353209,.tube ⟨1,1,0⟩⟩,⟨45,.tube ⟨0,1,0⟩⟩,⟨1598029826,.earlier 1⟩]⟩,⟨4,3,[⟨2130706431,.tube ⟨2,0,0⟩⟩,⟨1,.tube ⟨0,1,0⟩⟩,⟨8,.tube ⟨1,0,0⟩⟩,⟨2130706412,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,5,[⟨2130706431,.tube ⟨2,0,0⟩⟩,⟨2130706431,.tube ⟨0,2,0⟩⟩,⟨7,.tube ⟨0,1,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706426,.tube ⟨0,0,1⟩⟩,⟨1,.tube ⟨1,1,0⟩⟩]⟩,⟨1,4,[⟨852282573,.earlier 4⟩,⟨2130706430,.earlier 3⟩,⟨2130706428,.tube ⟨3,0,0⟩⟩,⟨2130706328,.tube ⟨1,0,0⟩⟩,⟨175,.tube ⟨0,0,0⟩⟩,⟨35,.tube ⟨2,0,0⟩⟩,⟨2130706428,.tube ⟨0,0,1⟩⟩,⟨2130706428,.tube ⟨1,1,0⟩⟩,⟨35,.tube ⟨0,1,0⟩⟩]⟩,⟨4,3,[⟨2130706431,.tube ⟨2,0,0⟩⟩,⟨1,.tube ⟨0,1,0⟩⟩,⟨10,.tube ⟨1,0,0⟩⟩]⟩],[⟨0,0,[⟨182631980,.earlier 4⟩,⟨1521933166,.earlier 3⟩]⟩],[⟨0,0,[]⟩]]⟩,28162483467210,0⟩],.weight,[⟨2,⟨0,2,0⟩,[⟨426141287,.earlier 3⟩,⟨1704565146,.earlier 0⟩]⟩,⟨2,⟨1,0,1⟩,[⟨1278423860,.earlier 0⟩,⟨852282574,.earlier 3⟩]⟩,⟨3,⟨2,1,0⟩,[⟨284094191,.earlier 0⟩,⟨1846612242,.earlier 3⟩,⟨1775588694,.earlier 2⟩]⟩,⟨3,⟨0,2,0⟩,[⟨1704565146,.earlier 0⟩,⟨426141287,.earlier 3⟩]⟩,⟨3,⟨1,0,1⟩,[⟨852282574,.earlier 3⟩,⟨1278423860,.earlier 0⟩]⟩,⟨4,⟨4,0,0⟩,[⟨710235478,.earlier 1⟩,⟨1420470955,.earlier 3⟩,⟨887794347,.earlier 2⟩]⟩,⟨4,⟨2,1,0⟩,[⟨568188382,.earlier 0⟩,⟨1562518051,.earlier 3⟩,⟨1775588694,.earlier 2⟩]⟩,⟨4,⟨0,2,0⟩,[⟨1704565146,.earlier 0⟩,⟨426141287,.earlier 3⟩]⟩,⟨4,⟨1,0,1⟩,[⟨852282574,.earlier 3⟩,⟨1278423860,.earlier 0⟩]⟩,⟨5,⟨4,0,0⟩,[⟨1775588694,.earlier 2⟩,⟨1,.earlier 5⟩,⟨2130706432,.earlier 3⟩]⟩,⟨5,⟨2,1,0⟩,[⟨852282573,.earlier 0⟩,⟨1278423860,.earlier 3⟩,⟨1775588694,.earlier 2⟩]⟩,⟨5,⟨0,2,0⟩,[⟨426141287,.earlier 3⟩,⟨1704565146,.earlier 0⟩]⟩,⟨5,⟨1,0,1⟩,[⟨852282574,.earlier 3⟩,⟨1278423860,.earlier 0⟩]⟩,⟨6,⟨4,0,0⟩,[⟨532676608,.earlier 2⟩,⟨1065353217,.earlier 5⟩,⟨2130706431,.earlier 3⟩]⟩,⟨6,⟨2,1,0⟩,[⟨1136376764,.earlier 0⟩,⟨994329669,.earlier 3⟩,⟨1775588694,.earlier 2⟩]⟩,⟨6,⟨0,2,0⟩,[⟨426141287,.earlier 3⟩,⟨1704565146,.earlier 0⟩]⟩,⟨6,⟨1,0,1⟩,[⟨852282574,.earlier 3⟩,⟨1278423860,.earlier 0⟩]⟩,⟨7,⟨4,0,0⟩,[⟨1420470955,.earlier 2⟩,⟨710235478,.earlier 5⟩,⟨1420470952,.earlier 3⟩]⟩,⟨7,⟨2,1,0⟩,[⟨1420470955,.earlier 0⟩,⟨710235478,.earlier 3⟩,⟨1775588694,.earlier 2⟩]⟩,⟨7,⟨0,2,0⟩,[⟨426141287,.earlier 3⟩,⟨1704565146,.earlier 0⟩]⟩,⟨7,⟨1,0,1⟩,[⟨852282574,.earlier 3⟩,⟨1278423860,.earlier 0⟩]⟩,⟨8,⟨2,1,0⟩,[⟨1704565146,.earlier 0⟩,⟨127842386,.earlier 5⟩,⟨852282572,.earlier 4⟩]⟩,⟨8,⟨0,2,0⟩,[⟨852282573,.earlier 4⟩,⟨1704565146,.earlier 0⟩,⟨127842386,.earlier 5⟩]⟩,⟨8,⟨1,0,1⟩,[⟨1704565146,.earlier 4⟩,⟨255684772,.earlier 5⟩,⟨1278423860,.earlier 0⟩]⟩,⟨9,⟨0,2,0⟩,[⟨913159900,.earlier 4⟩]⟩,⟨9,⟨1,0,1⟩,[⟨1217546533,.earlier 4⟩,⟨182631980,.earlier 5⟩]⟩]⟩
private theorem ten_1_p0_3c : Cover 1 1363348 1394173 := Cover.cell ten_1_p0_3 (by decide +kernel)

private def ten_1_p0_4 : Panel := .one ⟨34218,15344,32368,874,5379,26979277820117045,[23880959735409532,24477011915041080,25032804034824069,25548173764520012,26005335564724585,26388205372430417,26685977518612677,26888709530844121,26988142327472445,26978189213614721,26854918466183292,26616584730063693,26262264289989033,25791336224188330,25203529978766124]⟩ ⟨[
  ⟨⟨⟨5,4,[⟨⟨4,0,0⟩,1⟩,⟨⟨2,1,0⟩,2130706432⟩,⟨⟨0,2,0⟩,1⟩,⟨⟨1,0,1⟩,1⟩]⟩,.regular,10,3,[(0,0),(0,0),(0,0),(0,0),(0,1),(0,1),(0,2),(0,3),(1,4),(1,4),(2,5),(3,6),(4,7),(4,8),(5,9)],[[⟨0,5,[⟨10,.tube ⟨2,0,0⟩⟩,⟨2130706428,.tube ⟨1,1,0⟩⟩,⟨10,.tube ⟨0,1,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706429,.tube ⟨0,0,1⟩⟩,⟨1,.tube ⟨0,2,0⟩⟩,⟨2130706428,.tube ⟨3,0,0⟩⟩,⟨2130706423,.tube ⟨1,0,0⟩⟩,⟨1,.tube ⟨2,1,0⟩⟩,⟨1,.tube ⟨4,0,0⟩⟩,⟨5,.tube ⟨0,0,0⟩⟩]⟩,⟨1,4,[⟨4,.tube ⟨2,0,0⟩⟩,⟨4,.tube ⟨0,0,0⟩⟩,⟨2130706432,.tube ⟨1,1,0⟩⟩,⟨4,.tube ⟨0,1,0⟩⟩,⟨2130706432,.tube ⟨0,0,1⟩⟩,⟨2130706432,.tube ⟨3,0,0⟩⟩,⟨2130706427,.tube ⟨1,0,0⟩⟩]⟩,⟨4,3,[⟨1,.tube ⟨2,0,0⟩⟩,⟨1,.tube ⟨0,1,0⟩⟩,⟨2130706430,.tube ⟨1,0,0⟩⟩,⟨3,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,5,[⟨40,.tube ⟨2,0,0⟩⟩,⟨2130706413,.tube ⟨1,1,0⟩⟩,⟨50,.tube ⟨0,1,0⟩⟩,⟨4,.tube ⟨1,0,1⟩⟩,⟨2130706413,.tube ⟨0,0,1⟩⟩,⟨4,.tube ⟨0,2,0⟩⟩,⟨2130706418,.tube ⟨3,0,0⟩⟩,⟨2130706383,.tube ⟨1,0,0⟩⟩,⟨3,.tube ⟨2,1,0⟩⟩,⟨2,.tube ⟨4,0,0⟩⟩,⟨30,.tube ⟨0,0,0⟩⟩]⟩,⟨2,4,[⟨16,.tube ⟨2,0,0⟩⟩,⟨2130706429,.tube ⟨1,1,0⟩⟩,⟨20,.tube ⟨0,1,0⟩⟩,⟨24,.tube ⟨0,0,0⟩⟩,⟨2130706430,.tube ⟨3,0,0⟩⟩,⟨2130706403,.tube ⟨1,0,0⟩⟩,⟨2130706428,.tube ⟨0,0,1⟩⟩]⟩],[⟨0,5,[⟨100,.tube ⟨2,0,0⟩⟩,⟨2130706383,.tube ⟨1,1,0⟩⟩,⟨150,.tube ⟨0,1,0⟩⟩,⟨10,.tube ⟨1,0,1⟩⟩,⟨2130706373,.tube ⟨0,0,1⟩⟩,⟨10,.tube ⟨0,2,0⟩⟩,⟨2130706403,.tube ⟨3,0,0⟩⟩,⟨2130706283,.tube ⟨1,0,0⟩⟩,⟨6,.tube ⟨2,1,0⟩⟩,⟨3,.tube ⟨4,0,0⟩⟩,⟨105,.tube ⟨0,0,0⟩⟩]⟩,⟨3,4,[⟨40,.tube ⟨2,0,0⟩⟩,⟨2130706423,.tube ⟨1,1,0⟩⟩,⟨60,.tube ⟨0,1,0⟩⟩,⟨2130706427,.tube ⟨3,0,0⟩⟩,⟨2130706343,.tube ⟨1,0,0⟩⟩,⟨84,.tube ⟨0,0,0⟩⟩,⟨2130706418,.tube ⟨0,0,1⟩⟩]⟩],[⟨0,5,[⟨140,.tube ⟨2,0,0⟩⟩,⟨2130706333,.tube ⟨1,1,0⟩⟩,⟨350,.tube ⟨0,1,0⟩⟩,⟨20,.tube ⟨1,0,1⟩⟩,⟨2130706293,.tube ⟨0,0,1⟩⟩,⟨20,.tube ⟨0,2,0⟩⟩,⟨2130706403,.tube ⟨3,0,0⟩⟩,⟨2130706223,.tube ⟨1,0,0⟩⟩,⟨10,.tube ⟨2,1,0⟩⟩]⟩,⟨4,4,[⟨20,.tube ⟨2,0,0⟩⟩,⟨20,.tube ⟨0,1,0⟩⟩,⟨2130706323,.tube ⟨1,0,0⟩⟩]⟩],[⟨0,5,[⟨35,.tube ⟨2,0,0⟩⟩,⟨2130706363,.tube ⟨1,1,0⟩⟩,⟨280,.tube ⟨0,1,0⟩⟩,⟨35,.tube ⟨1,0,1⟩⟩,⟨2130706153,.tube ⟨0,0,1⟩⟩,⟨35,.tube ⟨0,2,0⟩⟩]⟩,⟨1,4,[⟨35,.tube ⟨2,0,0⟩⟩,⟨2130705453,.tube ⟨0,0,0⟩⟩,⟨2130706398,.tube ⟨1,1,0⟩⟩,⟨280,.tube ⟨0,1,0⟩⟩,⟨2130706398,.tube ⟨0,0,1⟩⟩]⟩,⟨4,3,[⟨35,.tube ⟨2,0,0⟩⟩,⟨35,.tube ⟨0,1,0⟩⟩]⟩],[⟨0,4,[]⟩,⟨1,3,[]⟩,⟨4,2,[]⟩]]⟩,21146780505369,0⟩,
  ⟨⟨⟨8,4,[⟨⟨2,1,0⟩,2130706432⟩,⟨⟨0,2,0⟩,1⟩]⟩,.regular,10,1,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,1),(1,2),(2,2),(2,2),(2,3),(3,4),(4,5),(5,6)],[[⟨0,5,[⟨1,.tube ⟨0,2,0⟩⟩,⟨2130706426,.tube ⟨1,1,0⟩⟩,⟨13,.tube ⟨2,0,0⟩⟩,⟨2130706430,.tube ⟨3,0,0⟩⟩,⟨2130706412,.tube ⟨1,0,0⟩⟩,⟨1,.tube ⟨2,1,0⟩⟩,⟨21,.tube ⟨0,1,0⟩⟩]⟩,⟨3,3,[⟨1,.tube ⟨2,0,0⟩⟩,⟨2130706427,.tube ⟨1,0,0⟩⟩,⟨20,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,5,[⟨7,.tube ⟨0,2,0⟩⟩,⟨2130706426,.tube ⟨1,1,0⟩⟩,⟨7,.tube ⟨2,0,0⟩⟩]⟩,⟨3,3,[⟨7,.tube ⟨2,0,0⟩⟩,⟨2130706384,.tube ⟨1,0,0⟩⟩]⟩],[⟨0,4,[]⟩,⟨3,2,[]⟩]]⟩,9072010775700,0⟩,
  ⟨⟨⟨2,4,[⟨⟨0,2,0⟩,1065353217⟩,⟨⟨1,0,1⟩,1⟩]⟩,.regular,10,4,[(0,0),(0,1),(0,1),(0,2),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(4,9),(5,10),(6,11),(7,12)],[[⟨0,5,[⟨1065353217,.tube ⟨2,0,0⟩⟩,⟨1065353215,.tube ⟨1,1,0⟩⟩,⟨1,.tube ⟨0,1,0⟩⟩,⟨1065353217,.tube ⟨0,2,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706432,.tube ⟨0,0,1⟩⟩]⟩,⟨3,4,[⟨1065353217,.tube ⟨2,0,0⟩⟩,⟨2130706432,.tube ⟨1,1,0⟩⟩,⟨1,.tube ⟨0,1,0⟩⟩]⟩,⟨4,3,[⟨1065353217,.tube ⟨2,0,0⟩⟩,⟨1,.tube ⟨0,1,0⟩⟩]⟩],[⟨0,5,[⟨1065353217,.tube ⟨2,0,0⟩⟩,⟨1065353215,.tube ⟨1,1,0⟩⟩,⟨2,.tube ⟨0,1,0⟩⟩,⟨1065353217,.tube ⟨0,2,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706431,.tube ⟨0,0,1⟩⟩]⟩,⟨4,4,[⟨1065353217,.tube ⟨2,0,0⟩⟩,⟨1,.tube ⟨0,1,0⟩⟩]⟩],[⟨0,5,[⟨1065353217,.tube ⟨2,0,0⟩⟩,⟨1065353215,.tube ⟨1,1,0⟩⟩,⟨3,.tube ⟨0,1,0⟩⟩,⟨1065353217,.tube ⟨0,2,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706430,.tube ⟨0,0,1⟩⟩]⟩],[⟨0,5,[⟨4,.tube ⟨0,1,0⟩⟩,⟨1065353217,.tube ⟨0,2,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706429,.tube ⟨0,0,1⟩⟩,⟨1065353215,.tube ⟨1,1,0⟩⟩,⟨1065353217,.tube ⟨2,0,0⟩⟩]⟩],[⟨0,5,[⟨1065353217,.tube ⟨0,2,0⟩⟩,⟨5,.tube ⟨0,1,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706428,.tube ⟨0,0,1⟩⟩,⟨1065353215,.tube ⟨1,1,0⟩⟩,⟨1065353217,.tube ⟨2,0,0⟩⟩]⟩,⟨4,4,[⟨1864368129,.tube ⟨3,0,0⟩⟩,⟨1,.tube ⟨0,1,0⟩⟩,⟨799014912,.tube ⟨1,0,0⟩⟩,⟨532676607,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,5,[⟨1065353217,.tube ⟨0,2,0⟩⟩,⟨6,.tube ⟨0,1,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706427,.tube ⟨0,0,1⟩⟩,⟨1065353215,.tube ⟨1,1,0⟩⟩,⟨1065353217,.tube ⟨2,0,0⟩⟩]⟩,⟨3,4,[⟨3,.tube ⟨2,0,0⟩⟩,⟨2130706432,.tube ⟨1,1,0⟩⟩,⟨6,.tube ⟨0,1,0⟩⟩,⟨2130706428,.tube ⟨1,0,0⟩⟩,⟨1065353216,.tube ⟨3,0,0⟩⟩,⟨2,.tube ⟨0,0,0⟩⟩,⟨1065353214,.tube ⟨0,0,1⟩⟩]⟩,⟨4,3,[⟨1065353217,.tube ⟨2,0,0⟩⟩,⟨1,.tube ⟨0,1,0⟩⟩,⟨2130706431,.tube ⟨1,0,0⟩⟩,⟨1065353218,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,4,[⟨319605965,.earlier 1⟩,⟨1065353216,.earlier 0⟩]⟩,⟨3,3,[⟨319605965,.earlier 1⟩,⟨1065353216,.earlier 0⟩]⟩,⟨4,2,[⟨319605965,.earlier 1⟩,⟨1065353216,.earlier 0⟩]⟩],[⟨0,3,[⟨182631980,.earlier 1⟩,⟨1674126483,.earlier 0⟩]⟩,⟨3,2,[⟨182631980,.earlier 1⟩,⟨1674126483,.earlier 0⟩]⟩,⟨4,1,[⟨182631980,.earlier 1⟩,⟨1674126483,.earlier 0⟩]⟩],[⟨0,2,[]⟩,⟨3,1,[]⟩,⟨4,0,[]⟩]]⟩,7774222891907,0⟩,
  ⟨⟨⟨3,4,[⟨⟨2,1,0⟩,2130706427⟩,⟨⟨0,2,0⟩,1⟩]⟩,.regular,10,3,[(0,0),(0,0),(0,1),(0,1),(0,2),(0,2),(1,3),(1,4),(2,5),(2,6),(3,7),(4,8),(5,9),(6,10),(7,11)],[[⟨0,5,[⟨13,.tube ⟨2,0,0⟩⟩,⟨2130706426,.tube ⟨1,1,0⟩⟩,⟨1,.tube ⟨0,2,0⟩⟩,⟨2130706415,.tube ⟨3,0,0⟩⟩,⟨2130706427,.tube ⟨1,0,0⟩⟩,⟨6,.tube ⟨2,1,0⟩⟩,⟨6,.tube ⟨0,1,0⟩⟩]⟩,⟨3,4,[⟨6,.tube ⟨2,0,0⟩⟩,⟨2130706427,.tube ⟨1,0,0⟩⟩,⟨2130706428,.tube ⟨3,0,0⟩⟩]⟩,⟨4,3,[⟨1,.tube ⟨2,0,0⟩⟩,⟨2130706427,.tube ⟨1,0,0⟩⟩]⟩],[⟨0,5,[⟨26,.tube ⟨2,0,0⟩⟩,⟨2130706419,.tube ⟨1,1,0⟩⟩,⟨2,.tube ⟨0,2,0⟩⟩,⟨2130706415,.tube ⟨3,0,0⟩⟩,⟨2130706415,.tube ⟨1,0,0⟩⟩,⟨6,.tube ⟨2,1,0⟩⟩,⟨18,.tube ⟨0,1,0⟩⟩]⟩,⟨4,4,[⟨2,.tube ⟨2,0,0⟩⟩,⟨2130706425,.tube ⟨1,0,0⟩⟩]⟩],[⟨0,5,[⟨2130706415,.tube ⟨3,0,0⟩⟩,⟨2130706412,.tube ⟨1,1,0⟩⟩,⟨3,.tube ⟨0,2,0⟩⟩,⟨2130706397,.tube ⟨1,0,0⟩⟩,⟨6,.tube ⟨2,1,0⟩⟩,⟨36,.tube ⟨0,1,0⟩⟩,⟨39,.tube ⟨2,0,0⟩⟩]⟩],[⟨0,5,[⟨2130706373,.tube ⟨1,0,0⟩⟩,⟨2130706405,.tube ⟨1,1,0⟩⟩,⟨4,.tube ⟨0,2,0⟩⟩,⟨2130706415,.tube ⟨3,0,0⟩⟩,⟨6,.tube ⟨2,1,0⟩⟩,⟨60,.tube ⟨0,1,0⟩⟩,⟨52,.tube ⟨2,0,0⟩⟩]⟩,⟨4,4,[⟨1,.tube ⟨3,0,0⟩⟩,⟨2130706424,.tube ⟨1,0,0⟩⟩,⟨18,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,5,[⟨2130706398,.tube ⟨1,1,0⟩⟩,⟨5,.tube ⟨0,2,0⟩⟩,⟨65,.tube ⟨2,0,0⟩⟩,⟨6,.tube ⟨2,1,0⟩⟩,⟨90,.tube ⟨0,1,0⟩⟩,⟨2130706415,.tube ⟨3,0,0⟩⟩,⟨2130706343,.tube ⟨1,0,0⟩⟩]⟩,⟨3,4,[⟨10,.tube ⟨2,0,0⟩⟩,⟨2130706393,.tube ⟨1,0,0⟩⟩,⟨2130706432,.tube ⟨3,0,0⟩⟩,⟨52,.tube ⟨0,0,0⟩⟩,⟨13,.tube ⟨0,0,1⟩⟩]⟩,⟨4,3,[⟨5,.tube ⟨2,0,0⟩⟩,⟨2130706407,.tube ⟨1,0,0⟩⟩,⟨63,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,4,[⟨6,.earlier 1⟩]⟩,⟨3,3,[⟨6,.earlier 1⟩]⟩,⟨4,2,[⟨6,.earlier 1⟩]⟩],[⟨0,3,[⟨1,.earlier 1⟩]⟩,⟨3,2,[⟨1,.earlier 1⟩]⟩,⟨4,1,[⟨1,.earlier 1⟩]⟩],[⟨0,2,[]⟩,⟨3,1,[]⟩,⟨4,0,[]⟩]]⟩,21145241102261,0⟩,
  ⟨⟨⟨4,4,[⟨⟨4,0,0⟩,3⟩,⟨⟨2,1,0⟩,1065353215⟩,⟨⟨0,2,0⟩,1⟩,⟨⟨1,0,1⟩,1⟩]⟩,.regular,10,0,[(0,0),(0,0),(0,0),(1,1),(1,1),(2,2),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7),(8,8),(9,9),(10,10)],[[⟨0,5,[⟨1,.earlier 1⟩,⟨1598029825,.earlier 0⟩,⟨3,.tube ⟨4,0,0⟩⟩,⟨3,.tube ⟨0,0,0⟩⟩,⟨2130706430,.tube ⟨1,0,0⟩⟩,⟨3,.tube ⟨2,0,0⟩⟩,⟨2130706430,.tube ⟨3,0,0⟩⟩]⟩,⟨3,4,[⟨1065353215,.tube ⟨3,0,0⟩⟩,⟨2130706432,.tube ⟨1,1,0⟩⟩,⟨3,.tube ⟨0,1,0⟩⟩,⟨1065353212,.tube ⟨1,0,0⟩⟩,⟨4,.tube ⟨2,0,0⟩⟩,⟨1065353215,.tube ⟨0,0,1⟩⟩,⟨3,.tube ⟨0,0,0⟩⟩]⟩,⟨4,3,[⟨1,.tube ⟨2,0,0⟩⟩,⟨1,.tube ⟨0,1,0⟩⟩,⟨1065353214,.tube ⟨1,0,0⟩⟩,⟨3,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,4,[⟨3,.earlier 3⟩]⟩,⟨3,3,[⟨3,.earlier 3⟩]⟩,⟨4,2,[⟨3,.earlier 3⟩]⟩],[⟨0,3,[⟨1065353218,.earlier 3⟩]⟩,⟨3,2,[⟨1065353218,.earlier 3⟩]⟩,⟨4,1,[⟨1065353218,.earlier 3⟩]⟩],[⟨0,2,[⟨1,.earlier 3⟩]⟩,⟨3,1,[⟨1,.earlier 3⟩]⟩,⟨4,0,[⟨1,.earlier 3⟩]⟩],[⟨0,1,[⟨532676609,.earlier 3⟩]⟩,⟨3,0,[⟨532676609,.earlier 3⟩]⟩],[⟨0,0,[⟨1704565147,.earlier 3⟩]⟩],[⟨0,0,[]⟩]]⟩,3928989754185,0⟩,
  ⟨⟨⟨2,4,[⟨⟨0,2,0⟩,2130706431⟩,⟨⟨1,0,1⟩,1⟩]⟩,.weighted,6,0,[(0,0),(0,4),(0,7),(0,8),(0,11),(0,14),(0,16),(0,19),(0,21),(0,25),(0,28),(0,31),(0,34),(0,38),(0,42)],[[⟨0,5,[⟨1,.earlier 2⟩,⟨1065353214,.tube ⟨2,0,0⟩⟩,⟨1065353219,.tube ⟨1,1,0⟩⟩,⟨1065353214,.tube ⟨0,2,0⟩⟩]⟩,⟨1,4,[⟨6,.earlier 2⟩,⟨2130706428,.tube ⟨2,0,0⟩⟩,⟨5,.tube ⟨1,1,0⟩⟩,⟨2130706428,.tube ⟨0,1,0⟩⟩,⟨5,.tube ⟨0,0,1⟩⟩]⟩,⟨3,3,[⟨1,.earlier 2⟩,⟨1065353214,.tube ⟨2,0,0⟩⟩]⟩],[⟨0,5,[⟨2130706431,.tube ⟨0,2,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706431,.tube ⟨0,0,1⟩⟩,⟨2130706431,.tube ⟨2,0,0⟩⟩,⟨2,.tube ⟨0,1,0⟩⟩,⟨1,.tube ⟨1,1,0⟩⟩]⟩,⟨1,4,[⟨1065353225,.earlier 2⟩,⟨1598029826,.earlier 1⟩,⟨1065353224,.tube ⟨3,0,0⟩⟩,⟨1065353224,.tube ⟨1,0,0⟩⟩,⟨2130706418,.tube ⟨2,0,0⟩⟩,⟨1065353224,.tube ⟨0,0,1⟩⟩,⟨1065353224,.tube ⟨1,1,0⟩⟩,⟨2130706418,.tube ⟨0,1,0⟩⟩]⟩,⟨3,3,[⟨1,.earlier 2⟩,⟨1065353217,.earlier 1⟩,⟨2130706430,.tube ⟨2,0,0⟩⟩,⟨3,.tube ⟨1,0,0⟩⟩]⟩,⟨4,2,[⟨1,.earlier 2⟩,⟨1065353214,.earlier 1⟩,⟨2130706418,.tube ⟨1,0,0⟩⟩]⟩],[⟨0,5,[⟨3,.tube ⟨0,1,0⟩⟩,⟨2130706431,.tube ⟨0,2,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706430,.tube ⟨0,0,1⟩⟩,⟨1,.tube ⟨1,1,0⟩⟩,⟨2130706431,.tube ⟨2,0,0⟩⟩]⟩,⟨1,4,[⟨11,.earlier 2⟩,⟨1598029826,.earlier 1⟩,⟨15,.tube ⟨3,0,0⟩⟩,⟨45,.tube ⟨1,0,0⟩⟩,⟨2130706418,.tube ⟨0,0,0⟩⟩,⟨2130706388,.tube ⟨2,0,0⟩⟩,⟨15,.tube ⟨0,0,1⟩⟩,⟨15,.tube ⟨1,1,0⟩⟩,⟨2130706388,.tube ⟨0,1,0⟩⟩,⟨5,.earlier 0⟩]⟩,⟨3,3,[⟨1065353215,.earlier 2⟩,⟨1598029821,.tube ⟨2,0,0⟩⟩,⟨1065353224,.tube ⟨1,0,0⟩⟩,⟨1065353209,.tube ⟨0,0,0⟩⟩,⟨1065353219,.earlier 0⟩]⟩,⟨4,2,[⟨1,.earlier 2⟩,⟨532676607,.earlier 1⟩,⟨1065353209,.tube ⟨1,0,0⟩⟩]⟩],[⟨0,5,[⟨4,.tube ⟨0,1,0⟩⟩,⟨2130706431,.tube ⟨0,2,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706429,.tube ⟨0,0,1⟩⟩,⟨1,.tube ⟨1,1,0⟩⟩,⟨2130706431,.tube ⟨2,0,0⟩⟩]⟩,⟨2,4,[⟨10,.tube ⟨1,1,0⟩⟩,⟨2130706393,.tube ⟨0,1,0⟩⟩,⟨11,.earlier 2⟩,⟨2130706428,.tube ⟨0,0,0⟩⟩,⟨2130706408,.tube ⟨2,0,0⟩⟩,⟨15,.tube ⟨0,0,1⟩⟩,⟨1775588695,.earlier 1⟩,⟨30,.tube ⟨1,0,0⟩⟩,⟨5,.tube ⟨3,0,0⟩⟩]⟩,⟨3,3,[⟨10,.earlier 4⟩,⟨2130706424,.earlier 2⟩,⟨2130706428,.tube ⟨2,0,0⟩⟩,⟨15,.tube ⟨1,0,0⟩⟩,⟨2130706408,.tube ⟨0,0,0⟩⟩,⟨355117738,.earlier 1⟩]⟩],[⟨0,5,[⟨2130706431,.tube ⟨0,2,0⟩⟩,⟨5,.tube ⟨0,1,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706428,.tube ⟨0,0,1⟩⟩,⟨1,.tube ⟨1,1,0⟩⟩,⟨2130706431,.tube ⟨2,0,0⟩⟩]⟩,⟨1,4,[⟨1065353209,.earlier 4⟩,⟨16,.earlier 2⟩,⟨2130706418,.tube ⟨3,0,0⟩⟩,⟨2130706283,.tube ⟨1,0,0⟩⟩,⟨150,.tube ⟨0,0,0⟩⟩,⟨75,.tube ⟨2,0,0⟩⟩,⟨2130706418,.tube ⟨0,0,1⟩⟩,⟨2130706418,.tube ⟨1,1,0⟩⟩,⟨75,.tube ⟨0,1,0⟩⟩,⟨1598029826,.earlier 1⟩]⟩,⟨4,3,[⟨2130706431,.tube ⟨2,0,0⟩⟩,⟨1,.tube ⟨0,1,0⟩⟩,⟨6,.tube ⟨1,0,0⟩⟩,⟨2130706421,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,5,[⟨2130706431,.tube ⟨0,2,0⟩⟩,⟨6,.tube ⟨0,1,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706427,.tube ⟨0,0,1⟩⟩,⟨1,.tube ⟨1,1,0⟩⟩,⟨2130706431,.tube ⟨2,0,0⟩⟩]⟩,⟨1,4,[⟨1065353214,.earlier 4⟩,⟨1065353235,.earlier 2⟩,⟨1065353209,.tube ⟨3,0,0⟩⟩,⟨1065353104,.tube ⟨1,0,0⟩⟩,⟨150,.tube ⟨0,0,0⟩⟩,⟨45,.tube ⟨2,0,0⟩⟩,⟨1065353209,.tube ⟨0,0,1⟩⟩,⟨1065353209,.tube ⟨1,1,0⟩⟩,⟨45,.tube ⟨0,1,0⟩⟩,⟨1598029826,.earlier 1⟩]⟩,⟨4,3,[⟨2130706431,.tube ⟨2,0,0⟩⟩,⟨1,.tube ⟨0,1,0⟩⟩,⟨8,.tube ⟨1,0,0⟩⟩,⟨2130706412,.tube ⟨0,0,0⟩⟩]⟩],[⟨0,5,[⟨2130706431,.tube ⟨2,0,0⟩⟩,⟨2130706431,.tube ⟨0,2,0⟩⟩,⟨7,.tube ⟨0,1,0⟩⟩,⟨1,.tube ⟨1,0,1⟩⟩,⟨2130706426,.tube ⟨0,0,1⟩⟩,⟨1,.tube ⟨1,1,0⟩⟩]⟩,⟨1,4,[⟨852282573,.earlier 4⟩,⟨2130706430,.earlier 3⟩,⟨2130706428,.tube ⟨3,0,0⟩⟩,⟨2130706328,.tube ⟨1,0,0⟩⟩,⟨175,.tube ⟨0,0,0⟩⟩,⟨35,.tube ⟨2,0,0⟩⟩,⟨2130706428,.tube ⟨0,0,1⟩⟩,⟨2130706428,.tube ⟨1,1,0⟩⟩,⟨35,.tube ⟨0,1,0⟩⟩]⟩,⟨4,3,[⟨2130706431,.tube ⟨2,0,0⟩⟩,⟨1,.tube ⟨0,1,0⟩⟩,⟨10,.tube ⟨1,0,0⟩⟩]⟩],[⟨0,0,[⟨182631980,.earlier 4⟩,⟨1521933166,.earlier 3⟩]⟩],[⟨0,0,[]⟩]]⟩,34604738744550,0⟩],.weight,[⟨2,⟨0,2,0⟩,[⟨426141287,.earlier 3⟩,⟨1704565146,.earlier 0⟩]⟩,⟨2,⟨1,0,1⟩,[⟨1278423860,.earlier 0⟩,⟨852282574,.earlier 3⟩]⟩,⟨3,⟨2,1,0⟩,[⟨284094191,.earlier 0⟩,⟨1846612242,.earlier 3⟩,⟨1775588694,.earlier 2⟩]⟩,⟨3,⟨0,2,0⟩,[⟨1704565146,.earlier 0⟩,⟨426141287,.earlier 3⟩]⟩,⟨3,⟨1,0,1⟩,[⟨852282574,.earlier 3⟩,⟨1278423860,.earlier 0⟩]⟩,⟨4,⟨4,0,0⟩,[⟨710235478,.earlier 1⟩,⟨1420470955,.earlier 3⟩,⟨887794347,.earlier 2⟩]⟩,⟨4,⟨2,1,0⟩,[⟨568188382,.earlier 0⟩,⟨1562518051,.earlier 3⟩,⟨1775588694,.earlier 2⟩]⟩,⟨4,⟨0,2,0⟩,[⟨1704565146,.earlier 0⟩,⟨426141287,.earlier 3⟩]⟩,⟨4,⟨1,0,1⟩,[⟨852282574,.earlier 3⟩,⟨1278423860,.earlier 0⟩]⟩,⟨5,⟨4,0,0⟩,[⟨1775588694,.earlier 2⟩,⟨1,.earlier 5⟩,⟨2130706432,.earlier 3⟩]⟩,⟨5,⟨2,1,0⟩,[⟨852282573,.earlier 0⟩,⟨1278423860,.earlier 3⟩,⟨1775588694,.earlier 2⟩]⟩,⟨5,⟨0,2,0⟩,[⟨426141287,.earlier 3⟩,⟨1704565146,.earlier 0⟩]⟩,⟨5,⟨1,0,1⟩,[⟨852282574,.earlier 3⟩,⟨1278423860,.earlier 0⟩]⟩,⟨6,⟨4,0,0⟩,[⟨532676608,.earlier 2⟩,⟨1065353217,.earlier 5⟩,⟨2130706431,.earlier 3⟩]⟩,⟨6,⟨2,1,0⟩,[⟨1136376764,.earlier 0⟩,⟨994329669,.earlier 3⟩,⟨1775588694,.earlier 2⟩]⟩,⟨6,⟨0,2,0⟩,[⟨426141287,.earlier 3⟩,⟨1704565146,.earlier 0⟩]⟩,⟨6,⟨1,0,1⟩,[⟨852282574,.earlier 3⟩,⟨1278423860,.earlier 0⟩]⟩,⟨7,⟨4,0,0⟩,[⟨1420470955,.earlier 2⟩,⟨710235478,.earlier 5⟩,⟨1420470952,.earlier 3⟩]⟩,⟨7,⟨2,1,0⟩,[⟨1420470955,.earlier 0⟩,⟨710235478,.earlier 3⟩,⟨1775588694,.earlier 2⟩]⟩,⟨7,⟨0,2,0⟩,[⟨426141287,.earlier 3⟩,⟨1704565146,.earlier 0⟩]⟩,⟨7,⟨1,0,1⟩,[⟨852282574,.earlier 3⟩,⟨1278423860,.earlier 0⟩]⟩,⟨8,⟨2,1,0⟩,[⟨1704565146,.earlier 0⟩,⟨127842386,.earlier 5⟩,⟨852282572,.earlier 4⟩]⟩,⟨8,⟨0,2,0⟩,[⟨852282573,.earlier 4⟩,⟨1704565146,.earlier 0⟩,⟨127842386,.earlier 5⟩]⟩,⟨8,⟨1,0,1⟩,[⟨1704565146,.earlier 4⟩,⟨255684772,.earlier 5⟩,⟨1278423860,.earlier 0⟩]⟩,⟨9,⟨0,2,0⟩,[⟨913159900,.earlier 4⟩]⟩,⟨9,⟨1,0,1⟩,[⟨1217546533,.earlier 4⟩,⟨182631980,.earlier 5⟩]⟩]⟩
private theorem ten_1_p0_4c : Cover 1 1394174 1424999 := Cover.cell ten_1_p0_4 (by decide +kernel)

theorem ten_1_p0 : Cover 1 1310710 1424999 := (Cover.join ten_1_p0_0c (Cover.join ten_1_p0_1c (Cover.join ten_1_p0_2c (Cover.join ten_1_p0_3c ten_1_p0_4c))))

end Scalar7109.Biv
end UnitCrestIndex1Part0

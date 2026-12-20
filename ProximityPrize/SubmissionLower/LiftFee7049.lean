import ProximityPrize.SubmissionLower.LiftBill7049

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

namespace Koala7049.Lift

open MvPolynomial Finset
open Koala7000.IsolatedJet22J (BaseField Poly4 p7000 jetPoint)
open Koala7000.Bezout3Cap (DimLE4 pointKer4)
open Koala7014.Bezout4Cap
open Koala7044.Five
open Koala7044.Seed
open scoped Classical BigOperators ENat

noncomputable section

local instance ringLiftFee7049 : CommRing Poly5 := inferInstance

open K1 (K)
open Koala7014.CascadePair (mixedDeg4_surf_indep sum_surfs_mixedDeg4_le_I4 minimalPrime_pair_dim2
  minimalPrime_surfCut_dim1)
open Koala7014.CascadePair.Surface (md md_add md_scale md_mono md_strip swap nn)
open Koala7000.StaticDiff (vertical_prime_count one_le_mixedDeg4_J0J0_of_vertical_surf
  algY_equation one_le_curveDeg4_J0_of_vertical one_le_curveDeg4_U_of_domZ)
variable {S : Ideal Poly4} {A B C : Class4} {D : ℕ}

variable {p q : Poly4} {x y : Class4} {T R : Finset (Ideal Poly4)}

structure Stamp where
  a : Class4
  n : Class4

def blank : Stamp := ⟨zeroClass4,zeroClass4⟩

def gap (a b : Class4) : Class4 := ((b.1.1 - a.1.1, b.1.2.1 - a.1.2.1,
    b.1.2.2.1 - a.1.2.2.1, b.1.2.2.2 - a.1.2.2.2), b.2 - a.2)

def Stamp.good (v : Stamp) : Prop := Chamber4 v.a.1 ∧ Chamber4 v.n.1
def Stamp.val (v : Stamp) (S : Ideal Poly4) := md S v.a v.n

def grows (x y : Class4) : Prop := leClass4 x y ∧ Chamber4 (gap x y).1
def Up (v w : Stamp) : Prop := grows v.a w.a ∧ grows v.n w.n

lemma grows.eq (h : grows x y) : addClass4 x (gap x y) = y := by
  rcases x with ⟨⟨d,t,u,w⟩,a⟩
  rcases y with ⟨⟨D,T,U,W⟩,b⟩
  obtain ⟨⟨h1,h2,h3,h4⟩,h5⟩ := h.1
  simp only [gap,addClass4,addCap4,Nat.add_sub_of_le h1,Nat.add_sub_of_le h2,
    Nat.add_sub_of_le h3,Nat.add_sub_of_le h4,Nat.add_sub_of_le h5]

variable {v w : Stamp}
lemma Up.good (h : Up v w) (hv : v.good) : w.good := by
  exact ⟨h.1.eq ▸ (show Chamber4 (addClass4 v.a (gap v.a w.a)).1 from chamber4_add hv.1 h.1.2),
    h.2.eq ▸ (show Chamber4 (addClass4 v.n (gap v.n w.n)).1 from chamber4_add hv.2 h.2.2)⟩

lemma Up.diff (h : Up v w) (hv : v.good) (hd : DimLE4 S 2) :
    w.val S - v.val S = md S (gap v.a w.a) w.n + md S v.a (gap v.n w.n) := by
  have he := md_add (A:=w.n) (B:=v.a) (C:=gap v.a w.a) hd (h.good hv).2 hv.1 h.1.2
  rw [h.1.eq,swap S w.n w.a,swap S w.n v.a,swap S w.n (gap v.a w.a)] at he
  have he' := md_add (A:=v.a) (B:=v.n) (C:=gap v.n w.n) hd hv.1 hv.2 h.2.2
  rw [h.2.eq] at he'
  unfold Stamp.val
  linarith only [he,he']

lemma blank_good : blank.good := ⟨chamber4_zero,chamber4_zero⟩

lemma blank_zero (hd : DimLE4 S 2) : blank.val S = 0 := by
  have h := md_scale (A:=zeroClass4) (B:=zeroClass4) hd chamber4_zero chamber4_zero 0
  simpa [blank,Stamp.val,zeroClass4,zeroCap4,scaleClass4,scaleCap4] using h

def jumpFee (x y : Class4) (v w : Stamp) : ℤ :=
  I4 x y (gap v.a w.a) w.n + I4 x y v.a (gap v.n w.n)

structure PairBound (p q : Poly4) (x y : Class4) : Prop where
  irr : Irreducible p
  nd : ¬ p ∣ q
  hx : Chamber4 x.1
  hy : Chamber4 y.1
  hp : HasCap4 p x
  hq : HasCap4 q y

def Under (p q : Poly4) (T : Finset (Ideal Poly4)) :=
  ∀ S ∈ T, (Ideal.span {p,q}).IsMinimalPrime S

lemma PairBound.sum (b : PairBound p q x y) (hu : Under p q T)
    (ha : Chamber4 A.1) (hb : Chamber4 B.1) :
    ∑ S ∈ T, md S A B ≤ (I4 x y A B : ℚ) :=
  sum_surfs_mixedDeg4_le_I4 b.hx b.hy ha hb b.irr b.nd b.hp b.hq T hu

lemma PairBound.one (b : PairBound p q x y) (hm : (Ideal.span {p,q}).IsMinimalPrime S)
    (ha : Chamber4 A.1) (hb : Chamber4 B.1) :
    md S A B ≤ (I4 x y A B : ℚ) := by
  simpa only [Finset.sum_singleton] using b.sum (T:={S})
    (fun R hr => (Finset.mem_singleton.mp hr).symm ▸ hm) ha hb

lemma PairBound.pay (b : PairBound p q x y) (hu : Under p q T)
    (h : Up v w) (hv : v.good) :
    (∑ S ∈ T, w.val S) ≤ (∑ S ∈ T, v.val S) + (jumpFee x y v w : ℚ) := by
  rw [←sub_le_iff_le_add',←Finset.sum_sub_distrib]
  have he := Finset.sum_congr (s₂:=T) rfl fun S hS => h.diff hv
    (minimalPrime_pair_dim2 b.irr b.nd (hu S hS)).1
  rw [he,Finset.sum_add_distrib,jumpFee,Int.cast_add]
  exact add_le_add (b.sum hu h.1.2 (h.good hv).2) (b.sum hu hv.1 h.2.2)


end
end Koala7049.Lift

import ProximityPrize.SubmissionLower.Z6970H2307PointBand00
import ProximityPrize.SubmissionLower.Bundle6970_feb6f6db8d90c5a1
import ProximityPrize.SubmissionLower.Bundle6970_8dda02edfee3d014
import ProximityPrize.SubmissionLower.Bundle6970_131ec758c10490c0
import ProximityPrize.SubmissionLower.Z6970CompanionBook
import ProximityPrize.SubmissionLower.Z6969Pack0836
import ProximityPrize.SubmissionLower.Z6970ExpandedRankBudget
import ProximityPrize.SubmissionLower.Z6970H2307OrderExclusions
import ProximityPrize.SubmissionLower.Z6970H2307LeadingBase
set_option Elab.async false

-- merged module Z6970H2307PointTable
section Merged_Z6970H2307PointTable

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace Height2307PointCertificates

theorem pointTable : Height2307Allocation.PointTable order book G Gated := by
  intro k x valid shapeBound fits
  fin_cases k
  · exact bandPaid00 x valid shapeBound fits
  · exact bandPaid01 x valid shapeBound fits
  · exact bandPaid02 x valid shapeBound fits
  · exact bandPaid03 x valid shapeBound fits
  · exact bandPaid04 x valid shapeBound fits
  · exact bandPaid05 x valid shapeBound fits
  · exact bandPaid06 x valid shapeBound fits
  · exact bandPaid07 x valid shapeBound fits
  · exact bandPaid08 x valid shapeBound fits
  · exact bandPaid09 x valid shapeBound fits
  · exact bandPaid10 x valid shapeBound fits
  · exact bandPaid11 x valid shapeBound fits
  · exact bandPaid12 x valid shapeBound fits
  · exact bandPaid13 x valid shapeBound fits
  · exact bandPaid14 x valid shapeBound fits
  · exact bandPaid15 x valid shapeBound fits
  · exact bandPaid16 x valid shapeBound fits
  · exact bandPaid17 x valid shapeBound fits
  · exact bandPaid18 x valid shapeBound fits
  · exact bandPaid19 x valid shapeBound fits
  · exact bandPaid20 x valid shapeBound fits
  · exact bandPaid21 x valid shapeBound fits
  · exact bandPaid22 x valid shapeBound fits
  · exact bandPaid23 x valid shapeBound fits
  · exact bandPaid24 x valid shapeBound fits
  · exact bandPaid25 x valid shapeBound fits
  · exact bandPaid26 x valid shapeBound fits
  · exact bandPaid27 x valid shapeBound fits
  · exact bandPaid28 x valid shapeBound fits
  · exact bandPaid29 x valid shapeBound fits
  · exact bandPaid30 x valid shapeBound fits
  · exact bandPaid31 x valid shapeBound fits
  · exact bandPaid32 x valid shapeBound fits
  · exact bandPaid33 x valid shapeBound fits
  · exact bandPaid34 x valid shapeBound fits
  · exact bandPaid35 x valid shapeBound fits
  · exact bandPaid36 x valid shapeBound fits
  · exact bandPaid37 x valid shapeBound fits
  · exact bandPaid38 x valid shapeBound fits
  · exact bandPaid39 x valid shapeBound fits
  · exact bandPaid40 x valid shapeBound fits
  · exact bandPaid41 x valid shapeBound fits

end Height2307PointCertificates

end Merged_Z6970H2307PointTable

-- merged module Z6970CompanionValue
section Merged_Z6970CompanionValue
set_option autoImplicit false
set_option Elab.async false

namespace Height2307Companion
open K1_13 (Shape InBox mixed32 chart liftedChart ceilDiv)

def surface (p q : Shape) : ℕ :=
  let L : ℕ := 133379
  let g : Shape := ⟨max p.b (p.j+1),p.j+1,min (p.t+1) ((p.j+1)/3)⟩
  let a := liftedChart (L+1) p
  let b := liftedChart (L+2) p
  min (mixed32 p q (chart (L+1) p) (chart (L+2) p))
    (mixed32 p q a b + (L+1)*mixed32 p q g b + (L+2)*mixed32 p q g a)

def value (x : Shape) (l : ℕ) : ℕ :=
  let p := x.chamber
  let q : Shape := ⟨4024,1679,500⟩
  let h := chart 133379 p
  let numerator := ceilDiv (surface p q) 32 +
    ceilDiv ((82414+2*46352)*x.b*q.b*(chart 133380 p).b) 46352
  let aux := q.plus (p.scale 4)
  let curves := mixed32 p q aux h + 2*x.t*mixed32 p p p h
  let points := mixed32 p q aux p + 2*x.t*mixed32 p p p p
  ceilDiv numerator l + 2*133378*x.b*q.b +
    ceilDiv (82414*curves + 2*46352*points) (32*46352)

def Corners (ord : ℕ → ℕ → ℕ) (cost : Shape → ℕ) : Prop :=
  ∀ (x y : Shape) (m b j : ℕ), legal x → InBox x y → 3*y.t ≤ y.j →
    b ≤ x.b → j ≤ x.j → 0<m → m≤ord b j → cost x ≤ value y m

structure Anchor where
  k : ℕ
  b : ℕ
  j : ℕ
  m : ℕ
  deriving DecidableEq

def Supports (tab : List Anchor) (k : ℕ) (ord : ℕ → ℕ → ℕ) : Prop :=
  (∀ b j, 1 ≤ ord b j) ∧ ∀ a ∈ tab, a.k=k → a.m ≤ ord a.b a.j

def Within (r : Rule) (cost : Shape → ℕ) : Prop :=
  ∀ x, legal x → InBox x r.cap → cost x ≤ charge r.byDegree r.rate x

end Height2307Companion

end Merged_Z6970CompanionValue

-- merged module Z6970CompanionAnchors
section Merged_Z6970CompanionAnchors

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

namespace Height2307Companion
open K1_13 (Shape InBox)

def anchors : List Anchor := [⟨0,14,8,5⟩,⟨0,21,6,2⟩,⟨0,17,9,11⟩,⟨0,29,6,10⟩,⟨0,1,10,7⟩,⟨0,25,5,3⟩,⟨0,30,3,4⟩,⟨0,2,9,3⟩,⟨0,10,8,2⟩,⟨0,16,7,2⟩,⟨0,21,10,16⟩,⟨0,48,3,20⟩,⟨0,7,14,21⟩,⟨0,27,4,3⟩,⟨0,32,9,19⟩,⟨0,1,11,11⟩,⟨0,4,9,4⟩,⟨0,6,9,5⟩,⟨0,10,10,11⟩,⟨0,18,7,3⟩,⟨0,19,7,4⟩,⟨0,22,7,7⟩,⟨0,24,5,2⟩,⟨0,33,10,21⟩,⟨2,2,6,5⟩,⟨2,3,9,22⟩,⟨2,14,4,2⟩,⟨2,1,7,11⟩,⟨2,1,11,27⟩,⟨2,1,12,30⟩,⟨2,4,6,7⟩,⟨2,7,5,2⟩,⟨2,9,5,4⟩,⟨2,11,6,12⟩,⟨2,11,13,34⟩,⟨3,1,10,25⟩,⟨3,3,6,7⟩,⟨3,6,5,2⟩,⟨3,13,4,2⟩,⟨3,1,6,5⟩,⟨3,1,9,22⟩,⟨3,1,12,30⟩,⟨3,8,5,4⟩,⟨3,9,6,12⟩,⟨3,13,13,35⟩,⟨4,12,4,2⟩,⟨4,1,9,22⟩,⟨4,1,12,31⟩,⟨4,2,6,7⟩,⟨4,5,5,2⟩,⟨4,7,5,4⟩,⟨4,7,6,11⟩,⟨5,4,5,2⟩,⟨5,1,8,19⟩,⟨5,1,10,27⟩,⟨5,3,6,9⟩,⟨5,5,5,3⟩,⟨5,11,4,2⟩,⟨6,3,5,2⟩,⟨6,1,6,8⟩,⟨6,1,8,20⟩,⟨6,1,10,27⟩,⟨7,7,13,37⟩,⟨7,1,6,9⟩,⟨7,1,9,25⟩,⟨7,1,10,28⟩,⟨7,2,5,2⟩,⟨7,2,13,36⟩,⟨7,3,5,3⟩,⟨8,1,6,11⟩,⟨8,1,8,22⟩,⟨8,1,9,26⟩,⟨8,2,5,3⟩,⟨8,4,11,33⟩,⟨9,1,5,3⟩,⟨10,7,4,2⟩,⟨10,1,5,5⟩,⟨10,1,6,13⟩,⟨10,1,8,24⟩,⟨10,1,9,28⟩,⟨10,6,12,37⟩,⟨11,2,5,7⟩,⟨11,1,8,25⟩,⟨11,1,9,29⟩,⟨11,2,12,37⟩,⟨12,1,5,7⟩,⟨13,1,5,9⟩,⟨13,1,7,22⟩,⟨13,1,9,30⟩,⟨13,3,12,39⟩,⟨14,1,5,5⟩,⟨20,1,3,8⟩,⟨20,1,4,20⟩,⟨20,1,6,35⟩,⟨20,1,9,46⟩]

theorem anchor0 (f : ℕ → ℕ → ℕ) (h : Supports anchors 0 f) : 5 ≤ f 14 8 :=
  h.2 (⟨0,14,8,5⟩ : Anchor) (by decide +kernel) rfl

theorem anchor1 (f : ℕ → ℕ → ℕ) (h : Supports anchors 0 f) : 2 ≤ f 21 6 :=
  h.2 (⟨0,21,6,2⟩ : Anchor) (by decide +kernel) rfl

theorem anchor2 (f : ℕ → ℕ → ℕ) (h : Supports anchors 0 f) : 11 ≤ f 17 9 :=
  h.2 (⟨0,17,9,11⟩ : Anchor) (by decide +kernel) rfl

theorem anchor3 (f : ℕ → ℕ → ℕ) (h : Supports anchors 0 f) : 10 ≤ f 29 6 :=
  h.2 (⟨0,29,6,10⟩ : Anchor) (by decide +kernel) rfl

theorem anchor4 (f : ℕ → ℕ → ℕ) (h : Supports anchors 0 f) : 7 ≤ f 1 10 :=
  h.2 (⟨0,1,10,7⟩ : Anchor) (by decide +kernel) rfl

theorem anchor5 (f : ℕ → ℕ → ℕ) (h : Supports anchors 0 f) : 3 ≤ f 25 5 :=
  h.2 (⟨0,25,5,3⟩ : Anchor) (by decide +kernel) rfl

theorem anchor6 (f : ℕ → ℕ → ℕ) (h : Supports anchors 0 f) : 4 ≤ f 30 3 :=
  h.2 (⟨0,30,3,4⟩ : Anchor) (by decide +kernel) rfl

theorem anchor7 (f : ℕ → ℕ → ℕ) (h : Supports anchors 0 f) : 3 ≤ f 2 9 :=
  h.2 (⟨0,2,9,3⟩ : Anchor) (by decide +kernel) rfl

theorem anchor8 (f : ℕ → ℕ → ℕ) (h : Supports anchors 0 f) : 2 ≤ f 10 8 :=
  h.2 (⟨0,10,8,2⟩ : Anchor) (by decide +kernel) rfl

theorem anchor9 (f : ℕ → ℕ → ℕ) (h : Supports anchors 0 f) : 2 ≤ f 16 7 :=
  h.2 (⟨0,16,7,2⟩ : Anchor) (by decide +kernel) rfl

theorem anchor10 (f : ℕ → ℕ → ℕ) (h : Supports anchors 0 f) : 16 ≤ f 21 10 :=
  h.2 (⟨0,21,10,16⟩ : Anchor) (by decide +kernel) rfl

theorem anchor11 (f : ℕ → ℕ → ℕ) (h : Supports anchors 0 f) : 20 ≤ f 48 3 :=
  h.2 (⟨0,48,3,20⟩ : Anchor) (by decide +kernel) rfl

theorem anchor12 (f : ℕ → ℕ → ℕ) (h : Supports anchors 0 f) : 21 ≤ f 7 14 :=
  h.2 (⟨0,7,14,21⟩ : Anchor) (by decide +kernel) rfl

theorem anchor13 (f : ℕ → ℕ → ℕ) (h : Supports anchors 0 f) : 3 ≤ f 27 4 :=
  h.2 (⟨0,27,4,3⟩ : Anchor) (by decide +kernel) rfl

theorem anchor14 (f : ℕ → ℕ → ℕ) (h : Supports anchors 0 f) : 19 ≤ f 32 9 :=
  h.2 (⟨0,32,9,19⟩ : Anchor) (by decide +kernel) rfl

theorem anchor15 (f : ℕ → ℕ → ℕ) (h : Supports anchors 0 f) : 11 ≤ f 1 11 :=
  h.2 (⟨0,1,11,11⟩ : Anchor) (by decide +kernel) rfl

theorem anchor16 (f : ℕ → ℕ → ℕ) (h : Supports anchors 0 f) : 4 ≤ f 4 9 :=
  h.2 (⟨0,4,9,4⟩ : Anchor) (by decide +kernel) rfl

theorem anchor17 (f : ℕ → ℕ → ℕ) (h : Supports anchors 0 f) : 5 ≤ f 6 9 :=
  h.2 (⟨0,6,9,5⟩ : Anchor) (by decide +kernel) rfl

theorem anchor18 (f : ℕ → ℕ → ℕ) (h : Supports anchors 0 f) : 11 ≤ f 10 10 :=
  h.2 (⟨0,10,10,11⟩ : Anchor) (by decide +kernel) rfl

theorem anchor19 (f : ℕ → ℕ → ℕ) (h : Supports anchors 0 f) : 3 ≤ f 18 7 :=
  h.2 (⟨0,18,7,3⟩ : Anchor) (by decide +kernel) rfl

theorem anchor20 (f : ℕ → ℕ → ℕ) (h : Supports anchors 0 f) : 4 ≤ f 19 7 :=
  h.2 (⟨0,19,7,4⟩ : Anchor) (by decide +kernel) rfl

theorem anchor21 (f : ℕ → ℕ → ℕ) (h : Supports anchors 0 f) : 7 ≤ f 22 7 :=
  h.2 (⟨0,22,7,7⟩ : Anchor) (by decide +kernel) rfl

theorem anchor22 (f : ℕ → ℕ → ℕ) (h : Supports anchors 0 f) : 2 ≤ f 24 5 :=
  h.2 (⟨0,24,5,2⟩ : Anchor) (by decide +kernel) rfl

theorem anchor23 (f : ℕ → ℕ → ℕ) (h : Supports anchors 0 f) : 21 ≤ f 33 10 :=
  h.2 (⟨0,33,10,21⟩ : Anchor) (by decide +kernel) rfl

theorem anchor24 (f : ℕ → ℕ → ℕ) (h : Supports anchors 2 f) : 5 ≤ f 2 6 :=
  h.2 (⟨2,2,6,5⟩ : Anchor) (by decide +kernel) rfl

theorem anchor25 (f : ℕ → ℕ → ℕ) (h : Supports anchors 2 f) : 22 ≤ f 3 9 :=
  h.2 (⟨2,3,9,22⟩ : Anchor) (by decide +kernel) rfl

theorem anchor26 (f : ℕ → ℕ → ℕ) (h : Supports anchors 2 f) : 2 ≤ f 14 4 :=
  h.2 (⟨2,14,4,2⟩ : Anchor) (by decide +kernel) rfl

theorem anchor27 (f : ℕ → ℕ → ℕ) (h : Supports anchors 2 f) : 11 ≤ f 1 7 :=
  h.2 (⟨2,1,7,11⟩ : Anchor) (by decide +kernel) rfl

theorem anchor28 (f : ℕ → ℕ → ℕ) (h : Supports anchors 2 f) : 27 ≤ f 1 11 :=
  h.2 (⟨2,1,11,27⟩ : Anchor) (by decide +kernel) rfl

theorem anchor29 (f : ℕ → ℕ → ℕ) (h : Supports anchors 2 f) : 30 ≤ f 1 12 :=
  h.2 (⟨2,1,12,30⟩ : Anchor) (by decide +kernel) rfl

theorem anchor30 (f : ℕ → ℕ → ℕ) (h : Supports anchors 2 f) : 7 ≤ f 4 6 :=
  h.2 (⟨2,4,6,7⟩ : Anchor) (by decide +kernel) rfl

theorem anchor31 (f : ℕ → ℕ → ℕ) (h : Supports anchors 2 f) : 2 ≤ f 7 5 :=
  h.2 (⟨2,7,5,2⟩ : Anchor) (by decide +kernel) rfl

theorem anchor32 (f : ℕ → ℕ → ℕ) (h : Supports anchors 2 f) : 4 ≤ f 9 5 :=
  h.2 (⟨2,9,5,4⟩ : Anchor) (by decide +kernel) rfl

theorem anchor33 (f : ℕ → ℕ → ℕ) (h : Supports anchors 2 f) : 12 ≤ f 11 6 :=
  h.2 (⟨2,11,6,12⟩ : Anchor) (by decide +kernel) rfl

theorem anchor34 (f : ℕ → ℕ → ℕ) (h : Supports anchors 2 f) : 34 ≤ f 11 13 :=
  h.2 (⟨2,11,13,34⟩ : Anchor) (by decide +kernel) rfl

theorem anchor35 (f : ℕ → ℕ → ℕ) (h : Supports anchors 3 f) : 25 ≤ f 1 10 :=
  h.2 (⟨3,1,10,25⟩ : Anchor) (by decide +kernel) rfl

theorem anchor36 (f : ℕ → ℕ → ℕ) (h : Supports anchors 3 f) : 7 ≤ f 3 6 :=
  h.2 (⟨3,3,6,7⟩ : Anchor) (by decide +kernel) rfl

theorem anchor37 (f : ℕ → ℕ → ℕ) (h : Supports anchors 3 f) : 2 ≤ f 6 5 :=
  h.2 (⟨3,6,5,2⟩ : Anchor) (by decide +kernel) rfl

theorem anchor38 (f : ℕ → ℕ → ℕ) (h : Supports anchors 3 f) : 2 ≤ f 13 4 :=
  h.2 (⟨3,13,4,2⟩ : Anchor) (by decide +kernel) rfl

theorem anchor39 (f : ℕ → ℕ → ℕ) (h : Supports anchors 3 f) : 5 ≤ f 1 6 :=
  h.2 (⟨3,1,6,5⟩ : Anchor) (by decide +kernel) rfl

theorem anchor40 (f : ℕ → ℕ → ℕ) (h : Supports anchors 3 f) : 22 ≤ f 1 9 :=
  h.2 (⟨3,1,9,22⟩ : Anchor) (by decide +kernel) rfl

theorem anchor41 (f : ℕ → ℕ → ℕ) (h : Supports anchors 3 f) : 30 ≤ f 1 12 :=
  h.2 (⟨3,1,12,30⟩ : Anchor) (by decide +kernel) rfl

theorem anchor42 (f : ℕ → ℕ → ℕ) (h : Supports anchors 3 f) : 4 ≤ f 8 5 :=
  h.2 (⟨3,8,5,4⟩ : Anchor) (by decide +kernel) rfl

theorem anchor43 (f : ℕ → ℕ → ℕ) (h : Supports anchors 3 f) : 12 ≤ f 9 6 :=
  h.2 (⟨3,9,6,12⟩ : Anchor) (by decide +kernel) rfl

theorem anchor44 (f : ℕ → ℕ → ℕ) (h : Supports anchors 3 f) : 35 ≤ f 13 13 :=
  h.2 (⟨3,13,13,35⟩ : Anchor) (by decide +kernel) rfl

theorem anchor45 (f : ℕ → ℕ → ℕ) (h : Supports anchors 4 f) : 2 ≤ f 12 4 :=
  h.2 (⟨4,12,4,2⟩ : Anchor) (by decide +kernel) rfl

theorem anchor46 (f : ℕ → ℕ → ℕ) (h : Supports anchors 4 f) : 22 ≤ f 1 9 :=
  h.2 (⟨4,1,9,22⟩ : Anchor) (by decide +kernel) rfl

theorem anchor47 (f : ℕ → ℕ → ℕ) (h : Supports anchors 4 f) : 31 ≤ f 1 12 :=
  h.2 (⟨4,1,12,31⟩ : Anchor) (by decide +kernel) rfl

theorem anchor48 (f : ℕ → ℕ → ℕ) (h : Supports anchors 4 f) : 7 ≤ f 2 6 :=
  h.2 (⟨4,2,6,7⟩ : Anchor) (by decide +kernel) rfl

theorem anchor49 (f : ℕ → ℕ → ℕ) (h : Supports anchors 4 f) : 2 ≤ f 5 5 :=
  h.2 (⟨4,5,5,2⟩ : Anchor) (by decide +kernel) rfl

theorem anchor50 (f : ℕ → ℕ → ℕ) (h : Supports anchors 4 f) : 4 ≤ f 7 5 :=
  h.2 (⟨4,7,5,4⟩ : Anchor) (by decide +kernel) rfl

theorem anchor51 (f : ℕ → ℕ → ℕ) (h : Supports anchors 4 f) : 11 ≤ f 7 6 :=
  h.2 (⟨4,7,6,11⟩ : Anchor) (by decide +kernel) rfl

theorem anchor52 (f : ℕ → ℕ → ℕ) (h : Supports anchors 5 f) : 2 ≤ f 4 5 :=
  h.2 (⟨5,4,5,2⟩ : Anchor) (by decide +kernel) rfl

theorem anchor53 (f : ℕ → ℕ → ℕ) (h : Supports anchors 5 f) : 19 ≤ f 1 8 :=
  h.2 (⟨5,1,8,19⟩ : Anchor) (by decide +kernel) rfl

theorem anchor54 (f : ℕ → ℕ → ℕ) (h : Supports anchors 5 f) : 27 ≤ f 1 10 :=
  h.2 (⟨5,1,10,27⟩ : Anchor) (by decide +kernel) rfl

theorem anchor55 (f : ℕ → ℕ → ℕ) (h : Supports anchors 5 f) : 9 ≤ f 3 6 :=
  h.2 (⟨5,3,6,9⟩ : Anchor) (by decide +kernel) rfl

theorem anchor56 (f : ℕ → ℕ → ℕ) (h : Supports anchors 5 f) : 3 ≤ f 5 5 :=
  h.2 (⟨5,5,5,3⟩ : Anchor) (by decide +kernel) rfl

theorem anchor57 (f : ℕ → ℕ → ℕ) (h : Supports anchors 5 f) : 2 ≤ f 11 4 :=
  h.2 (⟨5,11,4,2⟩ : Anchor) (by decide +kernel) rfl

theorem anchor58 (f : ℕ → ℕ → ℕ) (h : Supports anchors 6 f) : 2 ≤ f 3 5 :=
  h.2 (⟨6,3,5,2⟩ : Anchor) (by decide +kernel) rfl

theorem anchor59 (f : ℕ → ℕ → ℕ) (h : Supports anchors 6 f) : 8 ≤ f 1 6 :=
  h.2 (⟨6,1,6,8⟩ : Anchor) (by decide +kernel) rfl

theorem anchor60 (f : ℕ → ℕ → ℕ) (h : Supports anchors 6 f) : 20 ≤ f 1 8 :=
  h.2 (⟨6,1,8,20⟩ : Anchor) (by decide +kernel) rfl

theorem anchor61 (f : ℕ → ℕ → ℕ) (h : Supports anchors 6 f) : 27 ≤ f 1 10 :=
  h.2 (⟨6,1,10,27⟩ : Anchor) (by decide +kernel) rfl

theorem anchor62 (f : ℕ → ℕ → ℕ) (h : Supports anchors 7 f) : 37 ≤ f 7 13 :=
  h.2 (⟨7,7,13,37⟩ : Anchor) (by decide +kernel) rfl

theorem anchor63 (f : ℕ → ℕ → ℕ) (h : Supports anchors 7 f) : 9 ≤ f 1 6 :=
  h.2 (⟨7,1,6,9⟩ : Anchor) (by decide +kernel) rfl

theorem anchor64 (f : ℕ → ℕ → ℕ) (h : Supports anchors 7 f) : 25 ≤ f 1 9 :=
  h.2 (⟨7,1,9,25⟩ : Anchor) (by decide +kernel) rfl

theorem anchor65 (f : ℕ → ℕ → ℕ) (h : Supports anchors 7 f) : 28 ≤ f 1 10 :=
  h.2 (⟨7,1,10,28⟩ : Anchor) (by decide +kernel) rfl

theorem anchor66 (f : ℕ → ℕ → ℕ) (h : Supports anchors 7 f) : 2 ≤ f 2 5 :=
  h.2 (⟨7,2,5,2⟩ : Anchor) (by decide +kernel) rfl

theorem anchor67 (f : ℕ → ℕ → ℕ) (h : Supports anchors 7 f) : 36 ≤ f 2 13 :=
  h.2 (⟨7,2,13,36⟩ : Anchor) (by decide +kernel) rfl

theorem anchor68 (f : ℕ → ℕ → ℕ) (h : Supports anchors 7 f) : 3 ≤ f 3 5 :=
  h.2 (⟨7,3,5,3⟩ : Anchor) (by decide +kernel) rfl

theorem anchor69 (f : ℕ → ℕ → ℕ) (h : Supports anchors 8 f) : 11 ≤ f 1 6 :=
  h.2 (⟨8,1,6,11⟩ : Anchor) (by decide +kernel) rfl

theorem anchor70 (f : ℕ → ℕ → ℕ) (h : Supports anchors 8 f) : 22 ≤ f 1 8 :=
  h.2 (⟨8,1,8,22⟩ : Anchor) (by decide +kernel) rfl

theorem anchor71 (f : ℕ → ℕ → ℕ) (h : Supports anchors 8 f) : 26 ≤ f 1 9 :=
  h.2 (⟨8,1,9,26⟩ : Anchor) (by decide +kernel) rfl

theorem anchor72 (f : ℕ → ℕ → ℕ) (h : Supports anchors 8 f) : 3 ≤ f 2 5 :=
  h.2 (⟨8,2,5,3⟩ : Anchor) (by decide +kernel) rfl

theorem anchor73 (f : ℕ → ℕ → ℕ) (h : Supports anchors 8 f) : 33 ≤ f 4 11 :=
  h.2 (⟨8,4,11,33⟩ : Anchor) (by decide +kernel) rfl

theorem anchor74 (f : ℕ → ℕ → ℕ) (h : Supports anchors 9 f) : 3 ≤ f 1 5 :=
  h.2 (⟨9,1,5,3⟩ : Anchor) (by decide +kernel) rfl

theorem anchor75 (f : ℕ → ℕ → ℕ) (h : Supports anchors 10 f) : 2 ≤ f 7 4 :=
  h.2 (⟨10,7,4,2⟩ : Anchor) (by decide +kernel) rfl

theorem anchor76 (f : ℕ → ℕ → ℕ) (h : Supports anchors 10 f) : 5 ≤ f 1 5 :=
  h.2 (⟨10,1,5,5⟩ : Anchor) (by decide +kernel) rfl

theorem anchor77 (f : ℕ → ℕ → ℕ) (h : Supports anchors 10 f) : 13 ≤ f 1 6 :=
  h.2 (⟨10,1,6,13⟩ : Anchor) (by decide +kernel) rfl

theorem anchor78 (f : ℕ → ℕ → ℕ) (h : Supports anchors 10 f) : 24 ≤ f 1 8 :=
  h.2 (⟨10,1,8,24⟩ : Anchor) (by decide +kernel) rfl

theorem anchor79 (f : ℕ → ℕ → ℕ) (h : Supports anchors 10 f) : 28 ≤ f 1 9 :=
  h.2 (⟨10,1,9,28⟩ : Anchor) (by decide +kernel) rfl

theorem anchor80 (f : ℕ → ℕ → ℕ) (h : Supports anchors 10 f) : 37 ≤ f 6 12 :=
  h.2 (⟨10,6,12,37⟩ : Anchor) (by decide +kernel) rfl

theorem anchor81 (f : ℕ → ℕ → ℕ) (h : Supports anchors 11 f) : 7 ≤ f 2 5 :=
  h.2 (⟨11,2,5,7⟩ : Anchor) (by decide +kernel) rfl

theorem anchor82 (f : ℕ → ℕ → ℕ) (h : Supports anchors 11 f) : 25 ≤ f 1 8 :=
  h.2 (⟨11,1,8,25⟩ : Anchor) (by decide +kernel) rfl

theorem anchor83 (f : ℕ → ℕ → ℕ) (h : Supports anchors 11 f) : 29 ≤ f 1 9 :=
  h.2 (⟨11,1,9,29⟩ : Anchor) (by decide +kernel) rfl

theorem anchor84 (f : ℕ → ℕ → ℕ) (h : Supports anchors 11 f) : 37 ≤ f 2 12 :=
  h.2 (⟨11,2,12,37⟩ : Anchor) (by decide +kernel) rfl

theorem anchor85 (f : ℕ → ℕ → ℕ) (h : Supports anchors 12 f) : 7 ≤ f 1 5 :=
  h.2 (⟨12,1,5,7⟩ : Anchor) (by decide +kernel) rfl

theorem anchor86 (f : ℕ → ℕ → ℕ) (h : Supports anchors 13 f) : 9 ≤ f 1 5 :=
  h.2 (⟨13,1,5,9⟩ : Anchor) (by decide +kernel) rfl

theorem anchor87 (f : ℕ → ℕ → ℕ) (h : Supports anchors 13 f) : 22 ≤ f 1 7 :=
  h.2 (⟨13,1,7,22⟩ : Anchor) (by decide +kernel) rfl

theorem anchor88 (f : ℕ → ℕ → ℕ) (h : Supports anchors 13 f) : 30 ≤ f 1 9 :=
  h.2 (⟨13,1,9,30⟩ : Anchor) (by decide +kernel) rfl

theorem anchor89 (f : ℕ → ℕ → ℕ) (h : Supports anchors 13 f) : 39 ≤ f 3 12 :=
  h.2 (⟨13,3,12,39⟩ : Anchor) (by decide +kernel) rfl

theorem anchor90 (f : ℕ → ℕ → ℕ) (h : Supports anchors 14 f) : 5 ≤ f 1 5 :=
  h.2 (⟨14,1,5,5⟩ : Anchor) (by decide +kernel) rfl

theorem anchor91 (f : ℕ → ℕ → ℕ) (h : Supports anchors 20 f) : 8 ≤ f 1 3 :=
  h.2 (⟨20,1,3,8⟩ : Anchor) (by decide +kernel) rfl

theorem anchor92 (f : ℕ → ℕ → ℕ) (h : Supports anchors 20 f) : 20 ≤ f 1 4 :=
  h.2 (⟨20,1,4,20⟩ : Anchor) (by decide +kernel) rfl

theorem anchor93 (f : ℕ → ℕ → ℕ) (h : Supports anchors 20 f) : 35 ≤ f 1 6 :=
  h.2 (⟨20,1,6,35⟩ : Anchor) (by decide +kernel) rfl

theorem anchor94 (f : ℕ → ℕ → ℕ) (h : Supports anchors 20 f) : 46 ≤ f 1 9 :=
  h.2 (⟨20,1,9,46⟩ : Anchor) (by decide +kernel) rfl

end Height2307Companion

end Merged_Z6970CompanionAnchors

-- merged module Bundle6970_7998bebe72a7a065
section Merged_Bundle6970_7998bebe72a7a065

section Pack_Z6970CompanionFees00

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

namespace Height2307Companion
open K1_13 (Shape InBox)

theorem fee1_3_1_1 : value ⟨1,3,1⟩ 1 = 145518067411104 := by decide +kernel

theorem fee2_4_1_1 : value ⟨2,4,1⟩ 1 = 1005118269738545 := by decide +kernel

theorem fee2_5_1_1 : value ⟨2,5,1⟩ 1 = 2865618541287163 := by decide +kernel

theorem fee2_5_1_3 : value ⟨2,5,1⟩ 3 = 965475803153464 := by decide +kernel

theorem fee3_5_1_1 : value ⟨3,5,1⟩ 1 = 2865635836600980 := by decide +kernel

theorem fee3_5_1_2 : value ⟨3,5,1⟩ 2 = 1440520672056869 := by decide +kernel

theorem fee3_7_2_5 : value ⟨3,7,2⟩ 5 = 2425646495596934 := by decide +kernel

theorem fee3_8_2_1 : value ⟨3,8,2⟩ 1 = 19717043512674622 := by decide +kernel

theorem fee3_8_2_7 : value ⟨3,8,2⟩ 7 = 2861112106047649 := by decide +kernel

theorem fee4_4_1_1 : value ⟨4,4,1⟩ 1 = 1005144749429944 := by decide +kernel

theorem fee4_4_1_2 : value ⟨4,4,1⟩ 2 = 506584879838023 := by decide +kernel

theorem fee4_5_1_1 : value ⟨4,5,1⟩ 1 = 2865653131914797 := by decide +kernel

end Height2307Companion
end Pack_Z6970CompanionFees00

section Pack_Z6970CompanionFees01

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

namespace Height2307Companion
open K1_13 (Shape InBox)

theorem fee4_5_1_2 : value ⟨4,5,1⟩ 2 = 1440529856426850 := by decide +kernel

theorem fee4_6_1_3 : value ⟨4,6,1⟩ 3 = 1977539038381290 := by decide +kernel

theorem fee4_6_1_11 : value ⟨4,6,1⟩ 11 = 557390553451245 := by decide +kernel

theorem fee4_6_2_3 : value ⟨4,6,2⟩ 3 = 2182173594241684 := by decide +kernel

theorem fee4_8_1_31 : value ⟨4,8,1⟩ 31 = 565284705152960 := by decide +kernel

theorem fee4_8_2_1 : value ⟨4,8,2⟩ 1 = 19717072974392791 := by decide +kernel

theorem fee4_8_2_7 : value ⟨4,8,2⟩ 7 = 2861117234944082 := by decide +kernel

theorem fee4_9_1_46 : value ⟨4,9,1⟩ 46 = 574383712170791 := by decide +kernel

theorem fee4_10_2_16 : value ⟨4,10,2⟩ 16 = 2742343669826157 := by decide +kernel

theorem fee5_4_1_1 : value ⟨5,4,1⟩ 1 = 1290183778600344 := by decide +kernel

theorem fee5_5_1_1 : value ⟨5,5,1⟩ 1 = 2865670427228614 := by decide +kernel

theorem fee5_5_1_2 : value ⟨5,5,1⟩ 2 = 1440539040796830 := by decide +kernel

end Height2307Companion
end Pack_Z6970CompanionFees01

section Pack_Z6970CompanionFees02

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

namespace Height2307Companion
open K1_13 (Shape InBox)

theorem fee5_5_1_3 : value ⟨5,5,1⟩ 3 = 965495245319569 := by decide +kernel

theorem fee5_7_1_8 : value ⟨5,7,1⟩ 8 = 1308922131804049 := by decide +kernel

theorem fee5_8_2_1 : value ⟨5,8,2⟩ 1 = 19717102436110961 := by decide +kernel

theorem fee5_9_1_18 : value ⟨5,9,1⟩ 18 = 1366072296328551 := by decide +kernel

theorem fee5_10_1_25 : value ⟨5,10,1⟩ 25 = 1388672722862431 := by decide +kernel

theorem fee5_11_1_33 : value ⟨5,11,1⟩ 33 = 1430783657172211 := by decide +kernel

theorem fee6_4_1_1 : value ⟨6,4,1⟩ 1 = 1575230918706978 := by decide +kernel

theorem fee6_5_1_1 : value ⟨6,5,1⟩ 1 = 3479082269561117 := by decide +kernel

theorem fee6_5_1_2 : value ⟨6,5,1⟩ 2 = 1748090438000514 := by decide +kernel

theorem fee6_5_1_3 : value ⟨6,5,1⟩ 3 = 1171093160813646 := by decide +kernel

theorem fee6_7_1_7 : value ⟨6,7,1⟩ 7 = 1490727665992704 := by decide +kernel

theorem fee6_8_2_1 : value ⟨6,8,2⟩ 1 = 19717131897829130 := by decide +kernel

end Height2307Companion
end Pack_Z6970CompanionFees02

section Pack_Z6970CompanionFees03

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

namespace Height2307Companion
open K1_13 (Shape InBox)

theorem fee6_10_1_21 : value ⟨6,10,1⟩ 21 = 1637355675856334 := by decide +kernel

theorem fee6_10_1_22 : value ⟨6,10,1⟩ 22 = 1566707829379451 := by decide +kernel

theorem fee6_11_1_28 : value ⟨6,11,1⟩ 28 = 1667921095463393 := by decide +kernel

theorem fee6_11_1_30 : value ⟨6,11,1⟩ 30 = 1563581635652061 := by decide +kernel

theorem fee6_12_1_37 : value ⟨6,12,1⟩ 37 = 1668445592710835 := by decide +kernel

theorem fee6_12_1_39 : value ⟨6,12,1⟩ 39 = 1589275447697825 := by decide +kernel

theorem fee6_13_1_36 : value ⟨6,13,1⟩ 36 = 2167821865059093 := by decide +kernel

theorem fee7_4_1_1 : value ⟨7,4,1⟩ 1 = 1860286169749847 := by decide +kernel

theorem fee7_4_1_2 : value ⟨7,4,1⟩ 2 = 936014120348065 := by decide +kernel

theorem fee7_5_1_2 : value ⟨7,5,1⟩ 2 = 2055645890672315 := by decide +kernel

theorem fee7_6_1_1 : value ⟨7,6,1⟩ 1 = 6931519731428990 := by decide +kernel

theorem fee7_6_2_1 : value ⟨7,6,2⟩ 1 = 7578096547665412 := by decide +kernel

end Height2307Companion
end Pack_Z6970CompanionFees03

section Pack_Z6970CompanionFees04

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

namespace Height2307Companion
open K1_13 (Shape InBox)

theorem fee7_8_1_1 : value ⟨7,8,1⟩ 1 = 16028451824349056 := by decide +kernel

theorem fee7_8_1_5 : value ⟨7,8,1⟩ 5 = 3245571938973816 := by decide +kernel

theorem fee7_8_2_1 : value ⟨7,8,2⟩ 1 = 19717161359547300 := by decide +kernel

theorem fee7_10_1_3 : value ⟨7,10,1⟩ 3 = 10962884650640465 := by decide +kernel

theorem fee7_10_3_3 : value ⟨7,10,3⟩ 3 = 14885952097104539 := by decide +kernel

theorem fee7_13_1_37 : value ⟨7,13,1⟩ 37 = 2113248069230020 := by decide +kernel

theorem fee7_18_4_11 : value ⟨7,18,4⟩ 11 = 25597114738948922 := by decide +kernel

theorem fee8_4_1_1 : value ⟨8,4,1⟩ 1 = 2145349531728951 := by decide +kernel

theorem fee8_5_1_2 : value ⟨8,5,1⟩ 2 = 2363205398812233 := by decide +kernel

theorem fee8_5_1_3 : value ⟨8,5,1⟩ 3 = 1582297102738035 := by decide +kernel

theorem fee8_8_1_8 : value ⟨8,8,1⟩ 8 = 2047181571682534 := by decide +kernel

theorem fee8_8_2_1 : value ⟨8,8,2⟩ 1 = 19717190821265469 := by decide +kernel

end Height2307Companion
end Pack_Z6970CompanionFees04

section Pack_Z6970CompanionFees05

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

namespace Height2307Companion
open K1_13 (Shape InBox)

theorem fee8_11_1_22 : value ⟨8,11,1⟩ 22 = 2094770173788980 := by decide +kernel

theorem fee8_12_1_28 : value ⟨8,12,1⟩ 28 = 2164678084924276 := by decide +kernel

theorem fee8_13_1_37 : value ⟨8,13,1⟩ 37 = 2113250457943532 := by decide +kernel

theorem fee9_3_1_1 : value ⟨9,3,1⟩ 1 = 538848109969879 := by decide +kernel

theorem fee9_4_1_1 : value ⟨9,4,1⟩ 1 = 2430421004644291 := by decide +kernel

theorem fee9_4_1_2 : value ⟨9,4,1⟩ 2 = 1222320558028680 := by decide +kernel

theorem fee9_5_1_2 : value ⟨9,5,1⟩ 2 = 2670768962420270 := by decide +kernel

theorem fee9_5_1_4 : value ⟨9,5,1⟩ 4 = 1346470212542386 := by decide +kernel

theorem fee9_7_1_9 : value ⟨9,7,1⟩ 9 = 1525578608009140 := by decide +kernel

theorem fee9_8_1_1 : value ⟨9,8,1⟩ 1 = 18267481582475656 := by decide +kernel

theorem fee9_8_1_7 : value ⟨9,8,1⟩ 7 = 2654997588780844 := by decide +kernel

theorem fee9_8_2_1 : value ⟨9,8,2⟩ 1 = 22064481967072149 := by decide +kernel

end Height2307Companion
end Pack_Z6970CompanionFees05

section Pack_Z6970CompanionFees06

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

namespace Height2307Companion
open K1_13 (Shape InBox)

theorem fee9_10_1_21 : value ⟨9,10,1⟩ 21 = 1637364110310232 := by decide +kernel

theorem fee9_11_1_16 : value ⟨9,11,1⟩ 16 = 2841750842624874 := by decide +kernel

theorem fee9_11_1_28 : value ⟨9,11,1⟩ 28 = 1667928660887865 := by decide +kernel

theorem fee9_12_1_37 : value ⟨9,12,1⟩ 37 = 1668452430029632 := by decide +kernel

theorem fee9_13_1_27 : value ⟨9,13,1⟩ 27 = 2840936768655252 := by decide +kernel

theorem fee10_4_1_1 : value ⟨10,4,1⟩ 1 = 2715500588495866 := by decide +kernel

theorem fee10_5_1_2 : value ⟨10,5,1⟩ 2 = 2978336581496423 := by decide +kernel

theorem fee10_6_2_1 : value ⟨10,6,2⟩ 1 = 10825679234833691 := by decide +kernel

theorem fee10_7_2_1 : value ⟨10,7,2⟩ 1 = 16959339313351744 := by decide +kernel

theorem fee10_8_1_1 : value ⟨10,8,1⟩ 1 = 20506489989820321 := by decide +kernel

theorem fee10_8_1_7 : value ⟨10,8,1⟩ 7 = 2977482117351989 := by decide +kernel

theorem fee10_8_2_1 : value ⟨10,8,2⟩ 1 = 24411781223815063 := by decide +kernel

end Height2307Companion
end Pack_Z6970CompanionFees06

section Pack_Z6970CompanionFees07

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

namespace Height2307Companion
open K1_13 (Shape InBox)

theorem fee10_8_2_2 : value ⟨10,8,2⟩ 2 = 12234871012002529 := by decide +kernel

theorem fee10_9_2_2 : value ⟨10,9,2⟩ 2 = 16538766034390276 := by decide +kernel

theorem fee10_15_2_7 : value ⟨10,15,2⟩ 7 = 20775836785249562 := by decide +kernel

theorem fee11_4_1_1 : value ⟨11,4,1⟩ 1 = 3000588283283676 := by decide +kernel

theorem fee11_7_2_1 : value ⟨11,7,2⟩ 1 = 18619832146816433 := by decide +kernel

theorem fee11_8_1_7 : value ⟨11,8,1⟩ 7 = 3299967804628311 := by decide +kernel

theorem fee11_8_2_2 : value ⟨11,8,2⟩ 2 = 13410066002871135 := by decide +kernel

theorem fee11_13_1_4 : value ⟨11,13,1⟩ 4 = 18322438688835708 := by decide +kernel

theorem fee12_3_1_1 : value ⟨12,3,1⟩ 1 = 735613444510857 := by decide +kernel

theorem fee12_4_1_1 : value ⟨12,4,1⟩ 1 = 3285684089007720 := by decide +kernel

theorem fee12_4_1_2 : value ⟨12,4,1⟩ 2 = 1651810630560484 := by decide +kernel

theorem fee12_5_1_3 : value ⟨12,5,1⟩ 3 = 2404737430331754 := by decide +kernel

end Height2307Companion
end Pack_Z6970CompanionFees07

section Pack_Z6970CompanionFees08

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

namespace Height2307Companion
open K1_13 (Shape InBox)

theorem fee12_8_1_9 : value ⟨12,8,1⟩ 9 = 2831266632583567 := by decide +kernel

theorem fee12_11_1_18 : value ⟨12,11,1⟩ 18 = 2809719698926070 := by decide +kernel

theorem fee12_13_1_22 : value ⟨12,13,1⟩ 22 = 3452862650472987 := by decide +kernel

theorem fee12_13_1_24 : value ⟨12,13,1⟩ 24 = 3177499886061931 := by decide +kernel

theorem fee12_13_1_27 : value ⟨12,13,1⟩ 27 = 2840945396226196 := by decide +kernel

theorem fee13_4_1_1 : value ⟨13,4,1⟩ 1 = 3570788005668000 := by decide +kernel

theorem fee13_6_2_1 : value ⟨13,6,2⟩ 1 = 14073334920428087 := by decide +kernel

theorem fee13_7_1_1 : value ⟨13,7,1⟩ 1 = 19759697711652490 := by decide +kernel

theorem fee14_4_1_1 : value ⟨14,4,1⟩ 1 = 3855900033264515 := by decide +kernel

theorem fee14_4_1_2 : value ⟨14,4,1⟩ 2 = 1938157622922275 := by decide +kernel

theorem fee14_7_1_1 : value ⟨14,7,1⟩ 1 = 21350138853221419 := by decide +kernel

theorem fee14_7_2_1 : value ⟨14,7,2⟩ 1 = 23601359312827910 := by decide +kernel

end Height2307Companion
end Pack_Z6970CompanionFees08

section Pack_Z6970CompanionFees09

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

namespace Height2307Companion
open K1_13 (Shape InBox)

theorem fee14_8_2_2 : value ⟨14,8,2⟩ 2 = 16935675308285657 := by decide +kernel

theorem fee15_3_1_1 : value ⟨15,3,1⟩ 1 = 932451777477952 := by decide +kernel

theorem fee15_4_1_2 : value ⟨15,4,1⟩ 2 = 2081337202305347 := by decide +kernel

theorem fee15_5_1_4 : value ⟨15,5,1⟩ 4 = 2274276342006321 := by decide +kernel

theorem fee15_6_1_1 : value ⟨15,6,1⟩ 1 = 15320048988543131 := by decide +kernel

theorem fee15_7_1_1 : value ⟨15,7,1⟩ 1 = 22940588105726584 := by decide +kernel

theorem fee15_7_2_1 : value ⟨15,7,2⟩ 1 = 25261884590037539 := by decide +kernel

theorem fee15_8_1_2 : value ⟨15,8,1⟩ 2 = 15886476953202785 := by decide +kernel

theorem fee15_8_1_11 : value ⟨15,8,1⟩ 11 = 2946786895342829 := by decide +kernel

theorem fee15_9_1_2 : value ⟨15,9,1⟩ 2 = 20764869964020384 := by decide +kernel

theorem fee15_11_1_22 : value ⟨15,11,1⟩ 22 = 2989145966221893 := by decide +kernel

theorem fee15_13_1_31 : value ⟨15,13,1⟩ 31 = 2960988237523918 := by decide +kernel

end Height2307Companion
end Pack_Z6970CompanionFees09

section Pack_Z6970CompanionFees10

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

namespace Height2307Companion
open K1_13 (Shape InBox)

theorem fee15_16_2_7 : value ⟨15,16,2⟩ 7 = 24904701424652026 := by decide +kernel

theorem fee16_5_1_1 : value ⟨16,5,1⟩ 1 = 9613646794379078 := by decide +kernel

theorem fee16_6_1_1 : value ⟨16,6,1⟩ 1 = 16368651644895456 := by decide +kernel

theorem fee16_6_2_1 : value ⟨16,6,2⟩ 1 = 17321063604448599 := by decide +kernel

theorem fee16_7_1_2 : value ⟨16,7,1⟩ 2 = 12295396651212085 := by decide +kernel

theorem fee16_7_2_2 : value ⟨16,7,2⟩ 2 = 13491808618502686 := by decide +kernel

theorem fee16_8_1_2 : value ⟨16,8,1⟩ 2 = 17007537430738270 := by decide +kernel

theorem fee17_6_1_1 : value ⟨17,6,1⟩ 1 = 17417262412184017 := by decide +kernel

theorem fee17_6_2_1 : value ⟨17,6,2⟩ 1 = 18403656054327906 := by decide +kernel

theorem fee17_7_1_2 : value ⟨17,7,1⟩ 2 = 13091931079907210 := by decide +kernel

theorem fee17_7_2_2 : value ⟨17,7,2⟩ 2 = 14323389857433455 := by decide +kernel

theorem fee17_8_1_2 : value ⟨17,8,1⟩ 2 = 18128601963741872 := by decide +kernel

end Height2307Companion
end Pack_Z6970CompanionFees10

section Pack_Z6970CompanionFees11

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

namespace Height2307Companion
open K1_13 (Shape InBox)

theorem fee17_8_2_2 : value ⟨17,8,2⟩ 2 = 20461321112913236 := by decide +kernel

theorem fee17_10_2_3 : value ⟨17,10,2⟩ 3 = 23428712977791703 := by decide +kernel

theorem fee17_10_3_3 : value ⟨17,10,3⟩ 3 = 23723061402447722 := by decide +kernel

theorem fee17_11_1_4 : value ⟨17,11,1⟩ 4 = 18316580926131516 := by decide +kernel

theorem fee17_14_1_6 : value ⟨17,14,1⟩ 6 = 19492962304841641 := by decide +kernel

theorem fee17_15_1_6 : value ⟨17,15,1⟩ 6 = 22021074621688363 := by decide +kernel

theorem fee18_3_1_1 : value ⟨18,3,1⟩ 1 = 1129363108871162 := by decide +kernel

theorem fee18_4_1_2 : value ⟨18,4,1⟩ 2 = 2510900273263267 := by decide +kernel

theorem fee18_5_1_4 : value ⟨18,5,1⟩ 4 = 2738206781148082 := by decide +kernel

theorem fee18_8_1_12 : value ⟨18,8,1⟩ 12 = 3275354977156491 := by decide +kernel

theorem fee18_10_1_21 : value ⟨18,10,1⟩ 21 = 3136928172849736 := by decide +kernel

theorem fee18_11_1_25 : value ⟨18,11,1⟩ 25 = 3236822764100834 := by decide +kernel

end Height2307Companion
end Pack_Z6970CompanionFees11

section Pack_Z6970CompanionFees12

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

namespace Height2307Companion
open K1_13 (Shape InBox)

theorem fee18_12_1_30 : value ⟨18,12,1⟩ 30 = 3237485219946528 := by decide +kernel

theorem fee18_13_1_5 : value ⟨18,13,1⟩ 5 = 21792541757493535 := by decide +kernel

theorem fee18_13_1_35 : value ⟨18,13,1⟩ 35 = 3263697354174580 := by decide +kernel

theorem fee19_3_1_1 : value ⟨19,3,1⟩ 1 = 1195016441208035 := by decide +kernel

theorem fee19_4_1_2 : value ⟨19,4,1⟩ 2 = 2654096074518808 := by decide +kernel

theorem fee19_5_1_4 : value ⟨19,5,1⟩ 4 = 2892854316330119 := by decide +kernel

theorem fee19_6_2_1 : value ⟨19,6,2⟩ 1 = 20568865286895226 := by decide +kernel

theorem fee19_8_1_12 : value ⟨19,8,1⟩ 12 = 3464753652903875 := by decide +kernel

theorem fee19_10_1_20 : value ⟨19,10,1⟩ 20 = 3484641401900038 := by decide +kernel

theorem fee19_11_1_25 : value ⟨19,11,1⟩ 25 = 3434120799408782 := by decide +kernel

theorem fee19_12_1_29 : value ⟨19,12,1⟩ 29 = 3552048629423175 := by decide +kernel

theorem fee19_13_1_34 : value ⟨19,13,1⟩ 34 = 3568106171270387 := by decide +kernel

end Height2307Companion
end Pack_Z6970CompanionFees12

section Pack_Z6970CompanionFees13

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

namespace Height2307Companion
open K1_13 (Shape InBox)

theorem fee20_5_1_1 : value ⟨20,5,1⟩ 1 = 12067699710520844 := by decide +kernel

theorem fee20_6_1_1 : value ⟨20,6,1⟩ 1 = 20563143379667108 := by decide +kernel

theorem fee20_6_2_1 : value ⟨20,6,2⟩ 1 = 21651482069583238 := by decide +kernel

theorem fee20_7_2_2 : value ⟨20,7,2⟩ 2 = 16818157907034466 := by decide +kernel

theorem fee20_8_2_2 : value ⟨20,8,2⟩ 2 = 23987003416753872 := by decide +kernel

theorem fee20_10_2_4 : value ⟨20,10,2⟩ 4 = 20500628232579762 := by decide +kernel

theorem fee21_4_1_1 : value ⟨21,4,1⟩ 1 = 5851911332654703 := by decide +kernel

theorem fee21_6_1_1 : value ⟨21,6,1⟩ 1 = 21611786590700610 := by decide +kernel

theorem fee21_6_2_1 : value ⟨21,6,2⟩ 1 = 22734106963207486 := by decide +kernel

theorem fee21_14_2_7 : value ⟨21,14,2⟩ 7 = 24628533039140756 := by decide +kernel

theorem fee22_5_1_1 : value ⟨22,5,1⟩ 1 = 13294774834209138 := by decide +kernel

theorem fee22_6_1_1 : value ⟨22,6,1⟩ 1 = 22660437912670345 := by decide +kernel

end Height2307Companion
end Pack_Z6970CompanionFees13

section Pack_Z6970CompanionFees14

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

namespace Height2307Companion
open K1_13 (Shape InBox)

theorem fee22_6_2_1 : value ⟨22,6,2⟩ 1 = 23816739967767968 := by decide +kernel

theorem fee23_5_1_1 : value ⟨23,5,1⟩ 1 = 13908324562457638 := by decide +kernel

theorem fee23_6_1_2 : value ⟨23,6,1⟩ 2 = 11885205969193010 := by decide +kernel

theorem fee24_4_1_1 : value ⟨24,4,1⟩ 1 = 6707466410722594 := by decide +kernel

theorem fee24_5_1_1 : value ⟨24,5,1⟩ 1 = 14521882401642372 := by decide +kernel

theorem fee24_5_1_2 : value ⟨24,5,1⟩ 2 = 7284709072714917 := by decide +kernel

theorem fee24_6_1_2 : value ⟨24,6,1⟩ 2 = 12410612610948081 := by decide +kernel

theorem fee24_6_2_2 : value ⟨24,6,2⟩ 2 = 13023198089796718 := by decide +kernel

theorem fee25_5_1_1 : value ⟨25,5,1⟩ 1 = 15135448351763342 := by decide +kernel

theorem fee25_6_2_2 : value ⟨25,6,2⟩ 2 = 13565606608050014 := by decide +kernel

theorem fee26_4_1_1 : value ⟨26,4,1⟩ 1 = 7277877017449032 := by decide +kernel

theorem fee26_7_2_2 : value ⟨26,7,2⟩ 2 = 21807803503875663 := by decide +kernel

end Height2307Companion
end Pack_Z6970CompanionFees14

section Pack_Z6970CompanionFees15

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

namespace Height2307Companion
open K1_13 (Shape InBox)

theorem fee26_8_2_3 : value ⟨26,8,2⟩ 3 = 20728079223089204 := by decide +kernel

theorem fee26_9_2_4 : value ⟨26,9,2⟩ 4 = 20911463874329263 := by decide +kernel

theorem fee26_16_2_11 : value ⟨26,16,2⟩ 11 = 25043573189706746 := by decide +kernel

theorem fee27_4_1_2 : value ⟨27,4,1⟩ 2 = 3799808481415375 := by decide +kernel

theorem fee28_5_1_1 : value ⟨28,5,1⟩ 1 = 16976194867743663 := by decide +kernel

theorem fee28_6_1_2 : value ⟨28,6,1⟩ 2 = 14512279732649544 := by decide +kernel

theorem fee28_7_1_2 : value ⟨28,7,1⟩ 2 = 21854077456449332 := by decide +kernel

theorem fee28_8_1_3 : value ⟨28,8,1⟩ 3 = 20344096552862831 := by decide +kernel

theorem fee28_9_1_4 : value ⟨28,9,1⟩ 4 = 20192095350848606 := by decide +kernel

theorem fee29_5_1_1 : value ⟨29,5,1⟩ 1 = 17589793261609573 := by decide +kernel

theorem fee29_6_1_2 : value ⟨29,6,1⟩ 2 = 15037706651745203 := by decide +kernel

theorem fee29_7_1_2 : value ⟨29,7,1⟩ 2 = 22650660550761866 := by decide +kernel

end Height2307Companion
end Pack_Z6970CompanionFees15

section Pack_Z6970CompanionFees16

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

namespace Height2307Companion
open K1_13 (Shape InBox)

theorem fee29_8_1_3 : value ⟨29,8,1⟩ 3 = 21092526645979803 := by decide +kernel

theorem fee29_15_1_11 : value ⟨29,15,1⟩ 11 = 21905038703438518 := by decide +kernel

theorem fee31_4_1_1 : value ⟨31,4,1⟩ 1 = 8704045475649238 := by decide +kernel

theorem fee31_5_1_1 : value ⟨31,5,1⟩ 1 = 18817014382150098 := by decide +kernel

theorem fee31_5_1_2 : value ⟨31,5,1⟩ 2 = 9438193395230805 := by decide +kernel

theorem fee31_6_1_2 : value ⟨31,6,1⟩ 2 = 16088572656340875 := by decide +kernel

theorem fee31_6_2_2 : value ⟨31,6,2⟩ 2 = 16820142882400260 := by decide +kernel

theorem fee31_7_1_3 : value ⟨31,7,1⟩ 3 = 16195492130009322 := by decide +kernel

theorem fee31_8_1_3 : value ⟨31,8,1⟩ 3 = 22589394943149983 := by decide +kernel

theorem fee31_8_2_3 : value ⟨31,8,2⟩ 3 = 24650776877501709 := by decide +kernel

theorem fee31_10_2_5 : value ⟨31,10,2⟩ 5 = 24942802090741557 := by decide +kernel

theorem fee31_10_3_5 : value ⟨31,10,3⟩ 5 = 25203461466402339 := by decide +kernel

end Height2307Companion
end Pack_Z6970CompanionFees16

section Pack_Z6970CompanionFees17

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

namespace Height2307Companion
open K1_13 (Shape InBox)

theorem fee31_14_1_10 : value ⟨31,14,1⟩ 10 = 22673107440527205 := by decide +kernel

theorem fee32_4_1_1 : value ⟨32,4,1⟩ 1 = 8989303500097984 := by decide +kernel

theorem fee32_6_2_2 : value ⟨32,6,2⟩ 2 = 17362579788930378 := by decide +kernel

theorem fee32_7_2_3 : value ⟨32,7,2⟩ 3 = 17899441704810388 := by decide +kernel

theorem fee32_8_2_4 : value ⟨32,8,2⟩ 4 = 19107937966857169 := by decide +kernel

theorem fee32_10_2_6 : value ⟨32,10,2⟩ 6 = 21460024812118072 := by decide +kernel

theorem fee33_13_1_10 : value ⟨33,13,1⟩ 10 = 20986346523846349 := by decide +kernel

theorem fee38_4_1_1 : value ⟨38,4,1⟩ 1 = 10701021976451400 := by decide +kernel

theorem fee38_5_1_1 : value ⟨38,5,1⟩ 1 = 23112543798533342 := by decide +kernel

theorem fee38_6_2_2 : value ⟨38,6,2⟩ 2 = 20617286392941560 := by decide +kernel

theorem fee38_8_2_4 : value ⟨38,8,2⟩ 4 = 22643068858543808 := by decide +kernel

theorem fee38_10_2_7 : value ⟨38,10,2⟩ 7 = 21744523819337027 := by decide +kernel

end Height2307Companion
end Pack_Z6970CompanionFees17

section Pack_Z6970CompanionFees18

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

namespace Height2307Companion
open K1_13 (Shape InBox)

theorem fee38_14_2_13 : value ⟨38,14,2⟩ 13 = 23579726122132526 := by decide +kernel

theorem fee38_18_2_20 : value ⟨38,18,2⟩ 20 = 25210044204218711 := by decide +kernel

theorem fee42_15_1_16 : value ⟨42,15,1⟩ 16 = 22256514133558721 := by decide +kernel

theorem fee49_4_1_1 : value ⟨49,4,1⟩ 1 = 13839930888970643 := by decide +kernel

theorem fee49_6_2_3 : value ⟨49,6,2⟩ 3 = 17762537907153223 := by decide +kernel

theorem fee49_9_2_7 : value ⟨49,9,2⟩ 7 = 22229358925235281 := by decide +kernel

theorem fee49_13_2_14 : value ⟨49,13,2⟩ 14 = 24164069282089908 := by decide +kernel

theorem fee49_16_2_21 : value ⟨49,16,2⟩ 21 = 24548373651472974 := by decide +kernel

theorem fee52_3_1_1 : value ⟨52,3,1⟩ 1 = 3366126643552746 := by decide +kernel

theorem fee52_4_1_3 : value ⟨52,4,1⟩ 3 = 4943721082860078 := by decide +kernel

theorem fee54_4_1_1 : value ⟨54,4,1⟩ 1 = 15267032104837884 := by decide +kernel

theorem fee54_6_1_3 : value ⟨54,6,1⟩ 3 = 18825742611688516 := by decide +kernel

end Height2307Companion
end Pack_Z6970CompanionFees18

section Pack_Z6970CompanionFees19

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

namespace Height2307Companion
open K1_13 (Shape InBox)

theorem fee54_9_1_7 : value ⟨54,9,1⟩ 7 = 22796550233450310 := by decide +kernel

theorem fee54_15_1_21 : value ⟨54,15,1⟩ 21 = 22062130217145008 := by decide +kernel

theorem fee58_5_1_2 : value ⟨58,5,1⟩ 2 = 17746351527658033 := by decide +kernel

theorem fee58_8_1_6 : value ⟨58,8,1⟩ 6 = 21500611289313425 := by decide +kernel

theorem fee58_14_1_19 : value ⟨58,14,1⟩ 19 = 22881802984792296 := by decide +kernel

theorem fee62_5_1_2 : value ⟨62,5,1⟩ 2 = 18977441208522391 := by decide +kernel

theorem fee62_5_1_3 : value ⟨62,5,1⟩ 3 = 12688891446559026 := by decide +kernel

theorem fee62_6_2_3 : value ⟨62,6,2⟩ 3 = 22473859997378122 := by decide +kernel

theorem fee62_8_1_7 : value ⟨62,8,1⟩ 7 = 19748274298784696 := by decide +kernel

theorem fee62_10_3_10 : value ⟨62,10,3⟩ 10 = 24844596852784434 := by decide +kernel

theorem fee62_13_1_18 : value ⟨62,13,1⟩ 18 = 22303738770547328 := by decide +kernel

theorem fee63_6_2_3 : value ⟨63,6,2⟩ 3 = 22836288314451765 := by decide +kernel

end Height2307Companion
end Pack_Z6970CompanionFees19

section Pack_Z6970CompanionFees20

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

namespace Height2307Companion
open K1_13 (Shape InBox)

theorem fee63_10_2_10 : value ⟨63,10,2⟩ 10 = 25009896720313198 := by decide +kernel

theorem fee123_5_1_6 : value ⟨123,5,1⟩ 6 = 12729826268548296 := by decide +kernel

theorem fee124_10_3_20 : value ⟨124,10,3⟩ 20 = 24853846547806999 := by decide +kernel

theorem fee125_10_2_20 : value ⟨125,10,2⟩ 20 = 24844149113612884 := by decide +kernel

end Height2307Companion
end Pack_Z6970CompanionFees20

end Merged_Bundle6970_7998bebe72a7a065

-- merged module Bundle6970_40f9df008f04cc7f
section Merged_Bundle6970_40f9df008f04cc7f

section Pack_Z6970CompanionGroup00

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

namespace Height2307Companion
open K1_13 (Shape InBox)

theorem group0 (ord : ℕ → ℕ → ℕ) (cost : Shape → ℕ) (ho : Supports anchors 0 ord)
    (corner : Corners ord cost) : Within rule0 cost := by
  intro x hx hcap
  change x.b ≤ 123 ∧ x.j ≤ 5 ∧ x.t ≤ 1 at hcap
  obtain ⟨hB,hJ,hT⟩ := hcap
  obtain ⟨ha,hd,hc,he⟩ := (show legal x from hx)
  change 1 ≤ x.t at ha
  change 3*x.t ≤ x.j at hd
  change x.t ≤ x.b at hc
  change x.j ≤ 2*x.b+x.t at he
  change cost x ≤ 13908324562457638
  by_cases h_b62 : x.b ≤ 62
  · by_cases h_b31 : x.b ≤ 31
    · by_cases h_j4 : x.j ≤ 4
      · have hp := corner x ⟨31,4,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤31 by omega),(show x.j≤4 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
        rw [fee31_4_1_1] at hp
        exact hp.trans (by decide)
      · by_cases h_b16 : x.b ≤ 16
        · have hp := corner x ⟨16,5,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤16 by omega),(show x.j≤5 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
          rw [fee16_5_1_1] at hp
          exact hp.trans (by decide)
        · by_cases h_b24 : x.b ≤ 24
          · by_cases h_b20 : x.b ≤ 20
            · have hp := corner x ⟨20,5,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤20 by omega),(show x.j≤5 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
              rw [fee20_5_1_1] at hp
              exact hp.trans (by decide)
            · by_cases h_b22 : x.b ≤ 22
              · have hp := corner x ⟨22,5,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤22 by omega),(show x.j≤5 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
                rw [fee22_5_1_1] at hp
                exact hp.trans (by decide)
              · by_cases h_b23 : x.b ≤ 23
                · have hp := corner x ⟨23,5,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤23 by omega),(show x.j≤5 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
                  rw [fee23_5_1_1] at hp
                  exact hp.trans (by decide)
                · have hp := corner x ⟨24,5,1⟩ 2 24 5 hx (by exact ⟨(show x.b≤24 by omega),(show x.j≤5 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 2 ≤ 2) (anchor22 ord ho))
                  rw [fee24_5_1_2] at hp
                  exact hp.trans (by decide)
          · have hp := corner x ⟨31,5,1⟩ 2 25 5 hx (by exact ⟨(show x.b≤31 by omega),(show x.j≤5 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 2 ≤ 3) (anchor5 ord ho))
            rw [fee31_5_1_2] at hp
            exact hp.trans (by decide)
    · have hp := corner x ⟨62,5,1⟩ 3 30 3 hx (by exact ⟨(show x.b≤62 by omega),(show x.j≤5 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 3 ≤ 4) (anchor6 ord ho))
      rw [fee62_5_1_3] at hp
      exact hp.trans (by decide)
  · have hp := corner x ⟨123,5,1⟩ 6 48 3 hx (by exact ⟨(show x.b≤123 by omega),(show x.j≤5 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 6 ≤ 20) (anchor11 ord ho))
    rw [fee123_5_1_6] at hp
    exact hp.trans (by decide)

end Height2307Companion
end Pack_Z6970CompanionGroup00

section Pack_Z6970CompanionGroup01

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

namespace Height2307Companion
open K1_13 (Shape InBox)

theorem group1 (ord : ℕ → ℕ → ℕ) (cost : Shape → ℕ) (ho : Supports anchors 0 ord)
    (corner : Corners ord cost) : Within rule1 cost := by
  intro x hx hcap
  change x.b ≤ 54 ∧ x.j ≤ 15 ∧ x.t ≤ 1 at hcap
  obtain ⟨hB,hJ,hT⟩ := hcap
  obtain ⟨ha,hd,hc,he⟩ := (show legal x from hx)
  change 1 ≤ x.t at ha
  change 3*x.t ≤ x.j at hd
  change x.t ≤ x.b at hc
  change x.j ≤ 2*x.b+x.t at he
  change cost x ≤ 22940588105726584
  by_cases h_j9 : x.j ≤ 9
  · by_cases h_j6 : x.j ≤ 6
    · by_cases h_j4 : x.j ≤ 4
      · have hp := corner x ⟨54,4,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤54 by omega),(show x.j≤4 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
        rw [fee54_4_1_1] at hp
        exact hp.trans (by decide)
      · by_cases h_b28 : x.b ≤ 28
        · by_cases h_b15 : x.b ≤ 15
          · have hp := corner x ⟨15,6,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤15 by omega),(show x.j≤6 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
            rw [fee15_6_1_1] at hp
            exact hp.trans (by decide)
          · by_cases h_j5 : x.j ≤ 5
            · have hp := corner x ⟨28,5,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤28 by omega),(show x.j≤5 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
              rw [fee28_5_1_1] at hp
              exact hp.trans (by decide)
            · by_cases h_b22 : x.b ≤ 22
              · have hp := corner x ⟨22,6,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤22 by omega),(show x.j≤6 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
                rw [fee22_6_1_1] at hp
                exact hp.trans (by decide)
              · have hp := corner x ⟨28,6,1⟩ 2 21 6 hx (by exact ⟨(show x.b≤28 by omega),(show x.j≤6 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 2 ≤ 2) (anchor1 ord ho))
                rw [fee28_6_1_2] at hp
                exact hp.trans (by decide)
        · have hp := corner x ⟨54,6,1⟩ 3 25 5 hx (by exact ⟨(show x.b≤54 by omega),(show x.j≤6 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 3 ≤ 3) (anchor5 ord ho))
          rw [fee54_6_1_3] at hp
          exact hp.trans (by decide)
    · by_cases h_b28 : x.b ≤ 28
      · by_cases h_b15 : x.b ≤ 15
        · by_cases h_j8 : x.j ≤ 8
          · by_cases h_b9 : x.b ≤ 9
            · have hp := corner x ⟨9,8,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤9 by omega),(show x.j≤8 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
              rw [fee9_8_1_1] at hp
              exact hp.trans (by decide)
            · by_cases h_j7 : x.j ≤ 7
              · have hp := corner x ⟨15,7,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤15 by omega),(show x.j≤7 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
                rw [fee15_7_1_1] at hp
                exact hp.trans (by decide)
              · have hp := corner x ⟨15,8,1⟩ 2 10 8 hx (by exact ⟨(show x.b≤15 by omega),(show x.j≤8 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 2 ≤ 2) (anchor8 ord ho))
                rw [fee15_8_1_2] at hp
                exact hp.trans (by decide)
          · have hp := corner x ⟨15,9,1⟩ 2 2 9 hx (by exact ⟨(show x.b≤15 by omega),(show x.j≤9 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 2 ≤ 3) (anchor7 ord ho))
            rw [fee15_9_1_2] at hp
            exact hp.trans (by decide)
        · by_cases h_j8 : x.j ≤ 8
          · by_cases h_j7 : x.j ≤ 7
            · have hp := corner x ⟨28,7,1⟩ 2 16 7 hx (by exact ⟨(show x.b≤28 by omega),(show x.j≤7 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 2 ≤ 2) (anchor9 ord ho))
              rw [fee28_7_1_2] at hp
              exact hp.trans (by decide)
            · have hp := corner x ⟨28,8,1⟩ 3 14 8 hx (by exact ⟨(show x.b≤28 by omega),(show x.j≤8 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 3 ≤ 5) (anchor0 ord ho))
              rw [fee28_8_1_3] at hp
              exact hp.trans (by decide)
          · have hp := corner x ⟨28,9,1⟩ 4 14 8 hx (by exact ⟨(show x.b≤28 by omega),(show x.j≤9 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 4 ≤ 5) (anchor0 ord ho))
            rw [fee28_9_1_4] at hp
            exact hp.trans (by decide)
      · have hp := corner x ⟨54,9,1⟩ 7 29 6 hx (by exact ⟨(show x.b≤54 by omega),(show x.j≤9 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 7 ≤ 10) (anchor3 ord ho))
        rw [fee54_9_1_7] at hp
        exact hp.trans (by decide)
  · by_cases h_b29 : x.b ≤ 29
    · by_cases h_b17 : x.b ≤ 17
      · have hp := corner x ⟨17,15,1⟩ 6 1 10 hx (by exact ⟨(show x.b≤17 by omega),(show x.j≤15 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 6 ≤ 7) (anchor4 ord ho))
        rw [fee17_15_1_6] at hp
        exact hp.trans (by decide)
      · have hp := corner x ⟨29,15,1⟩ 11 17 9 hx (by exact ⟨(show x.b≤29 by omega),(show x.j≤15 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 11 ≤ 11) (anchor2 ord ho))
        rw [fee29_15_1_11] at hp
        exact hp.trans (by decide)
    · by_cases h_b42 : x.b ≤ 42
      · have hp := corner x ⟨42,15,1⟩ 16 21 10 hx (by exact ⟨(show x.b≤42 by omega),(show x.j≤15 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 16 ≤ 16) (anchor10 ord ho))
        rw [fee42_15_1_16] at hp
        exact hp.trans (by decide)
      · have hp := corner x ⟨54,15,1⟩ 21 33 10 hx (by exact ⟨(show x.b≤54 by omega),(show x.j≤15 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 21 ≤ 21) (anchor23 ord ho))
        rw [fee54_15_1_21] at hp
        exact hp.trans (by decide)

end Height2307Companion
end Pack_Z6970CompanionGroup01

section Pack_Z6970CompanionGroup02

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

namespace Height2307Companion
open K1_13 (Shape InBox)

theorem group2 (ord : ℕ → ℕ → ℕ) (cost : Shape → ℕ) (ho : Supports anchors 0 ord)
    (corner : Corners ord cost) : Within rule2 cost := by
  intro x hx hcap
  change x.b ≤ 124 ∧ x.j ≤ 10 ∧ x.t ≤ 3 at hcap
  obtain ⟨hB,hJ,hT⟩ := hcap
  obtain ⟨ha,hd,hc,he⟩ := (show legal x from hx)
  change 1 ≤ x.t at ha
  change 3*x.t ≤ x.j at hd
  change x.t ≤ x.b at hc
  change x.j ≤ 2*x.b+x.t at he
  change cost x ≤ 25261884590037539
  by_cases h_b62 : x.b ≤ 62
  · by_cases h_b31 : x.b ≤ 31
    · by_cases h_t2 : x.t ≤ 2
      · by_cases h_j6 : x.j ≤ 6
        · by_cases h_j4 : x.j ≤ 4
          · have hp := corner x ⟨31,4,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤31 by omega),(show x.j≤4 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
            rw [fee31_4_1_1] at hp
            exact hp.trans (by decide)
          · by_cases h_b16 : x.b ≤ 16
            · have hp := corner x ⟨16,6,2⟩ 1 0 0 hx (by exact ⟨(show x.b≤16 by omega),(show x.j≤6 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
              rw [fee16_6_2_1] at hp
              exact hp.trans (by decide)
            · by_cases h_b24 : x.b ≤ 24
              · by_cases h_j5 : x.j ≤ 5
                · have hp := corner x ⟨24,5,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤24 by omega),(show x.j≤5 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
                  rw [fee24_5_1_1] at hp
                  exact hp.trans (by decide)
                · by_cases h_b20 : x.b ≤ 20
                  · have hp := corner x ⟨20,6,2⟩ 1 0 0 hx (by exact ⟨(show x.b≤20 by omega),(show x.j≤6 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
                    rw [fee20_6_2_1] at hp
                    exact hp.trans (by decide)
                  · have hp := corner x ⟨24,6,2⟩ 2 21 6 hx (by exact ⟨(show x.b≤24 by omega),(show x.j≤6 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 2 ≤ 2) (anchor1 ord ho))
                    rw [fee24_6_2_2] at hp
                    exact hp.trans (by decide)
              · have hp := corner x ⟨31,6,2⟩ 2 25 5 hx (by exact ⟨(show x.b≤31 by omega),(show x.j≤6 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 2 ≤ 3) (anchor5 ord ho))
                rw [fee31_6_2_2] at hp
                exact hp.trans (by decide)
        · by_cases h_b17 : x.b ≤ 17
          · by_cases h_j8 : x.j ≤ 8
            · by_cases h_b10 : x.b ≤ 10
              · have hp := corner x ⟨10,8,2⟩ 1 0 0 hx (by exact ⟨(show x.b≤10 by omega),(show x.j≤8 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
                rw [fee10_8_2_1] at hp
                exact hp.trans (by decide)
              · by_cases h_j7 : x.j ≤ 7
                · by_cases h_b14 : x.b ≤ 14
                  · have hp := corner x ⟨14,7,2⟩ 1 0 0 hx (by exact ⟨(show x.b≤14 by omega),(show x.j≤7 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
                    rw [fee14_7_2_1] at hp
                    exact hp.trans (by decide)
                  · by_cases h_b16 : x.b ≤ 16
                    · by_cases h_b15 : x.b ≤ 15
                      · have hp := corner x ⟨15,7,2⟩ 1 0 0 hx (by exact ⟨(show x.b≤15 by omega),(show x.j≤7 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
                        rw [fee15_7_2_1] at hp
                        exact hp.trans (by decide)
                      · have hp := corner x ⟨16,7,2⟩ 2 16 7 hx (by exact ⟨(show x.b≤16 by omega),(show x.j≤7 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 2 ≤ 2) (anchor9 ord ho))
                        rw [fee16_7_2_2] at hp
                        exact hp.trans (by decide)
                    · have hp := corner x ⟨17,7,2⟩ 2 16 7 hx (by exact ⟨(show x.b≤17 by omega),(show x.j≤7 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 2 ≤ 2) (anchor9 ord ho))
                      rw [fee17_7_2_2] at hp
                      exact hp.trans (by decide)
                · have hp := corner x ⟨17,8,2⟩ 2 10 8 hx (by exact ⟨(show x.b≤17 by omega),(show x.j≤8 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 2 ≤ 2) (anchor8 ord ho))
                  rw [fee17_8_2_2] at hp
                  exact hp.trans (by decide)
            · have hp := corner x ⟨17,10,2⟩ 3 2 9 hx (by exact ⟨(show x.b≤17 by omega),(show x.j≤10 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 3 ≤ 3) (anchor7 ord ho))
              rw [fee17_10_2_3] at hp
              exact hp.trans (by decide)
          · by_cases h_j8 : x.j ≤ 8
            · have hp := corner x ⟨31,8,2⟩ 3 18 7 hx (by exact ⟨(show x.b≤31 by omega),(show x.j≤8 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 3 ≤ 3) (anchor19 ord ho))
              rw [fee31_8_2_3] at hp
              exact hp.trans (by decide)
            · have hp := corner x ⟨31,10,2⟩ 5 14 8 hx (by exact ⟨(show x.b≤31 by omega),(show x.j≤10 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 5 ≤ 5) (anchor0 ord ho))
              rw [fee31_10_2_5] at hp
              exact hp.trans (by decide)
      · by_cases h_b17 : x.b ≤ 17
        · have hp := corner x ⟨17,10,3⟩ 3 2 9 hx (by exact ⟨(show x.b≤17 by omega),(show x.j≤10 by omega),(show x.t≤3 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 3 ≤ 3) (anchor7 ord ho))
          rw [fee17_10_3_3] at hp
          exact hp.trans (by decide)
        · have hp := corner x ⟨31,10,3⟩ 5 14 8 hx (by exact ⟨(show x.b≤31 by omega),(show x.j≤10 by omega),(show x.t≤3 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 5 ≤ 5) (anchor0 ord ho))
          rw [fee31_10_3_5] at hp
          exact hp.trans (by decide)
    · by_cases h_j6 : x.j ≤ 6
      · have hp := corner x ⟨62,6,2⟩ 3 30 3 hx (by exact ⟨(show x.b≤62 by omega),(show x.j≤6 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 3 ≤ 4) (anchor6 ord ho))
        rw [fee62_6_2_3] at hp
        exact hp.trans (by decide)
      · have hp := corner x ⟨62,10,3⟩ 10 29 6 hx (by exact ⟨(show x.b≤62 by omega),(show x.j≤10 by omega),(show x.t≤3 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 10 ≤ 10) (anchor3 ord ho))
        rw [fee62_10_3_10] at hp
        exact hp.trans (by decide)
  · have hp := corner x ⟨124,10,3⟩ 20 48 3 hx (by exact ⟨(show x.b≤124 by omega),(show x.j≤10 by omega),(show x.t≤3 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 20 ≤ 20) (anchor11 ord ho))
    rw [fee124_10_3_20] at hp
    exact hp.trans (by decide)

end Height2307Companion
end Pack_Z6970CompanionGroup02

section Pack_Z6970CompanionGroup03

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

namespace Height2307Companion
open K1_13 (Shape InBox)

theorem group3 (ord : ℕ → ℕ → ℕ) (cost : Shape → ℕ) (ho : Supports anchors 0 ord)
    (corner : Corners ord cost) : Within rule3 cost := by
  intro x hx hcap
  change x.b ≤ 52 ∧ x.j ≤ 4 ∧ x.t ≤ 1 at hcap
  obtain ⟨hB,hJ,hT⟩ := hcap
  obtain ⟨ha,hd,hc,he⟩ := (show legal x from hx)
  change 1 ≤ x.t at ha
  change 3*x.t ≤ x.j at hd
  change x.t ≤ x.b at hc
  change x.j ≤ 2*x.b+x.t at he
  change cost x ≤ 7277877017449032
  by_cases h_j3 : x.j ≤ 3
  · have hp := corner x ⟨52,3,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤52 by omega),(show x.j≤3 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
    rw [fee52_3_1_1] at hp
    exact hp.trans (by decide)
  · by_cases h_b27 : x.b ≤ 27
    · by_cases h_b14 : x.b ≤ 14
      · have hp := corner x ⟨14,4,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤14 by omega),(show x.j≤4 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
        rw [fee14_4_1_1] at hp
        exact hp.trans (by decide)
      · by_cases h_b21 : x.b ≤ 21
        · have hp := corner x ⟨21,4,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤21 by omega),(show x.j≤4 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
          rw [fee21_4_1_1] at hp
          exact hp.trans (by decide)
        · by_cases h_b24 : x.b ≤ 24
          · have hp := corner x ⟨24,4,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤24 by omega),(show x.j≤4 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
            rw [fee24_4_1_1] at hp
            exact hp.trans (by decide)
          · by_cases h_b26 : x.b ≤ 26
            · have hp := corner x ⟨26,4,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤26 by omega),(show x.j≤4 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
              rw [fee26_4_1_1] at hp
              exact hp.trans (by decide)
            · have hp := corner x ⟨27,4,1⟩ 2 27 4 hx (by exact ⟨(show x.b≤27 by omega),(show x.j≤4 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 2 ≤ 3) (anchor13 ord ho))
              rw [fee27_4_1_2] at hp
              exact hp.trans (by decide)
    · have hp := corner x ⟨52,4,1⟩ 3 27 4 hx (by exact ⟨(show x.b≤52 by omega),(show x.j≤4 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 3 ≤ 3) (anchor13 ord ho))
      rw [fee52_4_1_3] at hp
      exact hp.trans (by decide)

end Height2307Companion
end Pack_Z6970CompanionGroup03

section Pack_Z6970CompanionGroup04

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

namespace Height2307Companion
open K1_13 (Shape InBox)

theorem group4 (ord : ℕ → ℕ → ℕ) (cost : Shape → ℕ) (ho : Supports anchors 0 ord)
    (corner : Corners ord cost) : Within rule4 cost := by
  intro x hx hcap
  change x.b ≤ 7 ∧ x.j ≤ 10 ∧ x.t ≤ 1 at hcap
  obtain ⟨hB,hJ,hT⟩ := hcap
  obtain ⟨ha,hd,hc,he⟩ := (show legal x from hx)
  change 1 ≤ x.t at ha
  change 3*x.t ≤ x.j at hd
  change x.t ≤ x.b at hc
  change x.j ≤ 2*x.b+x.t at he
  change cost x ≤ 16028451824349056
  by_cases h_j6 : x.j ≤ 6
  · have hp := corner x ⟨7,6,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤7 by omega),(show x.j≤6 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
    rw [fee7_6_1_1] at hp
    exact hp.trans (by decide)
  · by_cases h_j8 : x.j ≤ 8
    · have hp := corner x ⟨7,8,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤7 by omega),(show x.j≤8 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
      rw [fee7_8_1_1] at hp
      exact hp.trans (by decide)
    · have hp := corner x ⟨7,10,1⟩ 3 2 9 hx (by exact ⟨(show x.b≤7 by omega),(show x.j≤10 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 3 ≤ 3) (anchor7 ord ho))
      rw [fee7_10_1_3] at hp
      exact hp.trans (by decide)

end Height2307Companion
end Pack_Z6970CompanionGroup04

section Pack_Z6970CompanionGroup05

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

namespace Height2307Companion
open K1_13 (Shape InBox)

theorem group5 (ord : ℕ → ℕ → ℕ) (cost : Shape → ℕ) (ho : Supports anchors 0 ord)
    (corner : Corners ord cost) : Within rule5 cost := by
  intro x hx hcap
  change x.b ≤ 49 ∧ x.j ≤ 16 ∧ x.t ≤ 2 at hcap
  obtain ⟨hB,hJ,hT⟩ := hcap
  obtain ⟨ha,hd,hc,he⟩ := (show legal x from hx)
  change 1 ≤ x.t at ha
  change 3*x.t ≤ x.j at hd
  change x.t ≤ x.b at hc
  change x.j ≤ 2*x.b+x.t at he
  change cost x ≤ 25261884590037539
  by_cases h_j9 : x.j ≤ 9
  · by_cases h_j6 : x.j ≤ 6
    · by_cases h_j4 : x.j ≤ 4
      · have hp := corner x ⟨49,4,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤49 by omega),(show x.j≤4 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
        rw [fee49_4_1_1] at hp
        exact hp.trans (by decide)
      · by_cases h_b25 : x.b ≤ 25
        · by_cases h_b13 : x.b ≤ 13
          · have hp := corner x ⟨13,6,2⟩ 1 0 0 hx (by exact ⟨(show x.b≤13 by omega),(show x.j≤6 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
            rw [fee13_6_2_1] at hp
            exact hp.trans (by decide)
          · by_cases h_j5 : x.j ≤ 5
            · have hp := corner x ⟨25,5,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤25 by omega),(show x.j≤5 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
              rw [fee25_5_1_1] at hp
              exact hp.trans (by decide)
            · by_cases h_b19 : x.b ≤ 19
              · have hp := corner x ⟨19,6,2⟩ 1 0 0 hx (by exact ⟨(show x.b≤19 by omega),(show x.j≤6 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
                rw [fee19_6_2_1] at hp
                exact hp.trans (by decide)
              · by_cases h_b22 : x.b ≤ 22
                · have hp := corner x ⟨22,6,2⟩ 1 0 0 hx (by exact ⟨(show x.b≤22 by omega),(show x.j≤6 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
                  rw [fee22_6_2_1] at hp
                  exact hp.trans (by decide)
                · have hp := corner x ⟨25,6,2⟩ 2 21 6 hx (by exact ⟨(show x.b≤25 by omega),(show x.j≤6 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 2 ≤ 2) (anchor1 ord ho))
                  rw [fee25_6_2_2] at hp
                  exact hp.trans (by decide)
        · have hp := corner x ⟨49,6,2⟩ 3 25 5 hx (by exact ⟨(show x.b≤49 by omega),(show x.j≤6 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 3 ≤ 3) (anchor5 ord ho))
          rw [fee49_6_2_3] at hp
          exact hp.trans (by decide)
    · by_cases h_b26 : x.b ≤ 26
      · by_cases h_j8 : x.j ≤ 8
        · by_cases h_b14 : x.b ≤ 14
          · by_cases h_b8 : x.b ≤ 8
            · have hp := corner x ⟨8,8,2⟩ 1 0 0 hx (by exact ⟨(show x.b≤8 by omega),(show x.j≤8 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
              rw [fee8_8_2_1] at hp
              exact hp.trans (by decide)
            · by_cases h_j7 : x.j ≤ 7
              · have hp := corner x ⟨14,7,2⟩ 1 0 0 hx (by exact ⟨(show x.b≤14 by omega),(show x.j≤7 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
                rw [fee14_7_2_1] at hp
                exact hp.trans (by decide)
              · by_cases h_b11 : x.b ≤ 11
                · by_cases h_b10 : x.b ≤ 10
                  · have hp := corner x ⟨10,8,2⟩ 1 0 0 hx (by exact ⟨(show x.b≤10 by omega),(show x.j≤8 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
                    rw [fee10_8_2_1] at hp
                    exact hp.trans (by decide)
                  · have hp := corner x ⟨11,8,2⟩ 2 10 8 hx (by exact ⟨(show x.b≤11 by omega),(show x.j≤8 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 2 ≤ 2) (anchor8 ord ho))
                    rw [fee11_8_2_2] at hp
                    exact hp.trans (by decide)
                · have hp := corner x ⟨14,8,2⟩ 2 10 8 hx (by exact ⟨(show x.b≤14 by omega),(show x.j≤8 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 2 ≤ 2) (anchor8 ord ho))
                  rw [fee14_8_2_2] at hp
                  exact hp.trans (by decide)
          · by_cases h_j7 : x.j ≤ 7
            · by_cases h_b20 : x.b ≤ 20
              · by_cases h_b17 : x.b ≤ 17
                · by_cases h_b16 : x.b ≤ 16
                  · by_cases h_b15 : x.b ≤ 15
                    · have hp := corner x ⟨15,7,2⟩ 1 0 0 hx (by exact ⟨(show x.b≤15 by omega),(show x.j≤7 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
                      rw [fee15_7_2_1] at hp
                      exact hp.trans (by decide)
                    · have hp := corner x ⟨16,7,2⟩ 2 16 7 hx (by exact ⟨(show x.b≤16 by omega),(show x.j≤7 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 2 ≤ 2) (anchor9 ord ho))
                      rw [fee16_7_2_2] at hp
                      exact hp.trans (by decide)
                  · have hp := corner x ⟨17,7,2⟩ 2 16 7 hx (by exact ⟨(show x.b≤17 by omega),(show x.j≤7 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 2 ≤ 2) (anchor9 ord ho))
                    rw [fee17_7_2_2] at hp
                    exact hp.trans (by decide)
                · have hp := corner x ⟨20,7,2⟩ 2 16 7 hx (by exact ⟨(show x.b≤20 by omega),(show x.j≤7 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 2 ≤ 2) (anchor9 ord ho))
                  rw [fee20_7_2_2] at hp
                  exact hp.trans (by decide)
              · have hp := corner x ⟨26,7,2⟩ 2 21 6 hx (by exact ⟨(show x.b≤26 by omega),(show x.j≤7 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 2 ≤ 2) (anchor1 ord ho))
                rw [fee26_7_2_2] at hp
                exact hp.trans (by decide)
            · have hp := corner x ⟨26,8,2⟩ 3 14 8 hx (by exact ⟨(show x.b≤26 by omega),(show x.j≤8 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 3 ≤ 5) (anchor0 ord ho))
              rw [fee26_8_2_3] at hp
              exact hp.trans (by decide)
        · have hp := corner x ⟨26,9,2⟩ 4 4 9 hx (by exact ⟨(show x.b≤26 by omega),(show x.j≤9 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 4 ≤ 4) (anchor16 ord ho))
          rw [fee26_9_2_4] at hp
          exact hp.trans (by decide)
      · have hp := corner x ⟨49,9,2⟩ 7 22 7 hx (by exact ⟨(show x.b≤49 by omega),(show x.j≤9 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 7 ≤ 7) (anchor21 ord ho))
        rw [fee49_9_2_7] at hp
        exact hp.trans (by decide)
  · by_cases h_b26 : x.b ≤ 26
    · by_cases h_b15 : x.b ≤ 15
      · have hp := corner x ⟨15,16,2⟩ 7 1 10 hx (by exact ⟨(show x.b≤15 by omega),(show x.j≤16 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 7 ≤ 7) (anchor4 ord ho))
        rw [fee15_16_2_7] at hp
        exact hp.trans (by decide)
      · have hp := corner x ⟨26,16,2⟩ 11 10 10 hx (by exact ⟨(show x.b≤26 by omega),(show x.j≤16 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 11 ≤ 11) (anchor18 ord ho))
        rw [fee26_16_2_11] at hp
        exact hp.trans (by decide)
    · by_cases h_j13 : x.j ≤ 13
      · have hp := corner x ⟨49,13,2⟩ 14 21 10 hx (by exact ⟨(show x.b≤49 by omega),(show x.j≤13 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 14 ≤ 16) (anchor10 ord ho))
        rw [fee49_13_2_14] at hp
        exact hp.trans (by decide)
      · have hp := corner x ⟨49,16,2⟩ 21 7 14 hx (by exact ⟨(show x.b≤49 by omega),(show x.j≤16 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 21 ≤ 21) (anchor12 ord ho))
        rw [fee49_16_2_21] at hp
        exact hp.trans (by decide)

end Height2307Companion
end Pack_Z6970CompanionGroup05

section Pack_Z6970CompanionGroup06

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

namespace Height2307Companion
open K1_13 (Shape InBox)

theorem group6 (ord : ℕ → ℕ → ℕ) (cost : Shape → ℕ) (ho : Supports anchors 0 ord)
    (corner : Corners ord cost) : Within rule6 cost := by
  intro x hx hcap
  change x.b ≤ 7 ∧ x.j ≤ 18 ∧ x.t ≤ 4 at hcap
  obtain ⟨hB,hJ,hT⟩ := hcap
  obtain ⟨ha,hd,hc,he⟩ := (show legal x from hx)
  change 1 ≤ x.t at ha
  change 3*x.t ≤ x.j at hd
  change x.t ≤ x.b at hc
  change x.j ≤ 2*x.b+x.t at he
  change cost x ≤ 6572347837558208*x.b
  by_cases h_j10 : x.j ≤ 10
  · by_cases h_j6 : x.j ≤ 6
    · by_cases h_j4 : x.j ≤ 4
      · have hp := corner x ⟨7,4,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤7 by omega),(show x.j≤4 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
        rw [fee7_4_1_1] at hp
        have lb : 1≤x.b := by omega
        exact hp.trans ((by decide : 1860286169749847 ≤ 6572347837558208*1).trans (Nat.mul_le_mul_left 6572347837558208 lb))
      · have hp := corner x ⟨7,6,2⟩ 1 0 0 hx (by exact ⟨(show x.b≤7 by omega),(show x.j≤6 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
        rw [fee7_6_2_1] at hp
        have lb : 2≤x.b := by omega
        exact hp.trans ((by decide : 7578096547665412 ≤ 6572347837558208*2).trans (Nat.mul_le_mul_left 6572347837558208 lb))
    · by_cases h_j8 : x.j ≤ 8
      · by_cases h_b5 : x.b ≤ 5
        · by_cases h_b4 : x.b ≤ 4
          · by_cases h_b3 : x.b ≤ 3
            · have hp := corner x ⟨3,8,2⟩ 1 0 0 hx (by exact ⟨(show x.b≤3 by omega),(show x.j≤8 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
              rw [fee3_8_2_1] at hp
              have lb : 3≤x.b := by omega
              exact hp.trans ((by decide : 19717043512674622 ≤ 6572347837558208*3).trans (Nat.mul_le_mul_left 6572347837558208 lb))
            · have hp := corner x ⟨4,8,2⟩ 1 0 0 hx (by exact ⟨(show x.b≤4 by omega),(show x.j≤8 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
              rw [fee4_8_2_1] at hp
              have lb : 4≤x.b := by omega
              exact hp.trans ((by decide : 19717072974392791 ≤ 6572347837558208*4).trans (Nat.mul_le_mul_left 6572347837558208 lb))
          · have hp := corner x ⟨5,8,2⟩ 1 0 0 hx (by exact ⟨(show x.b≤5 by omega),(show x.j≤8 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
            rw [fee5_8_2_1] at hp
            have lb : 5≤x.b := by omega
            exact hp.trans ((by decide : 19717102436110961 ≤ 6572347837558208*5).trans (Nat.mul_le_mul_left 6572347837558208 lb))
        · have hp := corner x ⟨7,8,2⟩ 1 0 0 hx (by exact ⟨(show x.b≤7 by omega),(show x.j≤8 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
          rw [fee7_8_2_1] at hp
          have lb : 6≤x.b := by omega
          exact hp.trans ((by decide : 19717161359547300 ≤ 6572347837558208*6).trans (Nat.mul_le_mul_left 6572347837558208 lb))
      · have hp := corner x ⟨7,10,3⟩ 3 2 9 hx (by exact ⟨(show x.b≤7 by omega),(show x.j≤10 by omega),(show x.t≤3 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 3 ≤ 3) (anchor7 ord ho))
        rw [fee7_10_3_3] at hp
        have lb : 3≤x.b := by omega
        exact hp.trans ((by decide : 14885952097104539 ≤ 6572347837558208*3).trans (Nat.mul_le_mul_left 6572347837558208 lb))
  · have hp := corner x ⟨7,18,4⟩ 11 1 11 hx (by exact ⟨(show x.b≤7 by omega),(show x.j≤18 by omega),(show x.t≤4 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 11 ≤ 11) (anchor15 ord ho))
    rw [fee7_18_4_11] at hp
    have lb : 4≤x.b := by omega
    exact hp.trans ((by decide : 25597114738948922 ≤ 6572347837558208*4).trans (Nat.mul_le_mul_left 6572347837558208 lb))

end Height2307Companion
end Pack_Z6970CompanionGroup06

section Pack_Z6970CompanionGroup07

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

namespace Height2307Companion
open K1_13 (Shape InBox)

theorem group7 (ord : ℕ → ℕ → ℕ) (cost : Shape → ℕ) (ho : Supports anchors 0 ord)
    (corner : Corners ord cost) : Within rule7 cost := by
  intro x hx hcap
  change x.b ≤ 58 ∧ x.j ≤ 14 ∧ x.t ≤ 1 at hcap
  obtain ⟨hB,hJ,hT⟩ := hcap
  obtain ⟨ha,hd,hc,he⟩ := (show legal x from hx)
  change 1 ≤ x.t at ha
  change 3*x.t ≤ x.j at hd
  change x.t ≤ x.b at hc
  change x.j ≤ 2*x.b+x.t at he
  change cost x ≤ 22940588105726584
  by_cases h_j8 : x.j ≤ 8
  · by_cases h_b29 : x.b ≤ 29
    · by_cases h_j5 : x.j ≤ 5
      · have hp := corner x ⟨29,5,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤29 by omega),(show x.j≤5 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
        rw [fee29_5_1_1] at hp
        exact hp.trans (by decide)
      · by_cases h_b16 : x.b ≤ 16
        · by_cases h_b9 : x.b ≤ 9
          · have hp := corner x ⟨9,8,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤9 by omega),(show x.j≤8 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
            rw [fee9_8_1_1] at hp
            exact hp.trans (by decide)
          · by_cases h_j7 : x.j ≤ 7
            · by_cases h_j6 : x.j ≤ 6
              · have hp := corner x ⟨16,6,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤16 by omega),(show x.j≤6 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
                rw [fee16_6_1_1] at hp
                exact hp.trans (by decide)
              · by_cases h_b13 : x.b ≤ 13
                · have hp := corner x ⟨13,7,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤13 by omega),(show x.j≤7 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
                  rw [fee13_7_1_1] at hp
                  exact hp.trans (by decide)
                · by_cases h_b15 : x.b ≤ 15
                  · have hp := corner x ⟨15,7,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤15 by omega),(show x.j≤7 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
                    rw [fee15_7_1_1] at hp
                    exact hp.trans (by decide)
                  · have hp := corner x ⟨16,7,1⟩ 2 16 7 hx (by exact ⟨(show x.b≤16 by omega),(show x.j≤7 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 2 ≤ 2) (anchor9 ord ho))
                    rw [fee16_7_1_2] at hp
                    exact hp.trans (by decide)
            · have hp := corner x ⟨16,8,1⟩ 2 10 8 hx (by exact ⟨(show x.b≤16 by omega),(show x.j≤8 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 2 ≤ 2) (anchor8 ord ho))
              rw [fee16_8_1_2] at hp
              exact hp.trans (by decide)
        · by_cases h_j7 : x.j ≤ 7
          · by_cases h_j6 : x.j ≤ 6
            · by_cases h_b23 : x.b ≤ 23
              · by_cases h_b20 : x.b ≤ 20
                · have hp := corner x ⟨20,6,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤20 by omega),(show x.j≤6 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
                  rw [fee20_6_1_1] at hp
                  exact hp.trans (by decide)
                · have hp := corner x ⟨23,6,1⟩ 2 21 6 hx (by exact ⟨(show x.b≤23 by omega),(show x.j≤6 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 2 ≤ 2) (anchor1 ord ho))
                  rw [fee23_6_1_2] at hp
                  exact hp.trans (by decide)
              · have hp := corner x ⟨29,6,1⟩ 2 21 6 hx (by exact ⟨(show x.b≤29 by omega),(show x.j≤6 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 2 ≤ 2) (anchor1 ord ho))
                rw [fee29_6_1_2] at hp
                exact hp.trans (by decide)
            · have hp := corner x ⟨29,7,1⟩ 2 16 7 hx (by exact ⟨(show x.b≤29 by omega),(show x.j≤7 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 2 ≤ 2) (anchor9 ord ho))
              rw [fee29_7_1_2] at hp
              exact hp.trans (by decide)
          · have hp := corner x ⟨29,8,1⟩ 3 14 8 hx (by exact ⟨(show x.b≤29 by omega),(show x.j≤8 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 3 ≤ 5) (anchor0 ord ho))
            rw [fee29_8_1_3] at hp
            exact hp.trans (by decide)
    · by_cases h_j5 : x.j ≤ 5
      · have hp := corner x ⟨58,5,1⟩ 2 30 3 hx (by exact ⟨(show x.b≤58 by omega),(show x.j≤5 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 2 ≤ 4) (anchor6 ord ho))
        rw [fee58_5_1_2] at hp
        exact hp.trans (by decide)
      · have hp := corner x ⟨58,8,1⟩ 6 29 6 hx (by exact ⟨(show x.b≤58 by omega),(show x.j≤8 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 6 ≤ 10) (anchor3 ord ho))
        rw [fee58_8_1_6] at hp
        exact hp.trans (by decide)
  · by_cases h_b31 : x.b ≤ 31
    · by_cases h_b17 : x.b ≤ 17
      · by_cases h_j11 : x.j ≤ 11
        · have hp := corner x ⟨17,11,1⟩ 4 4 9 hx (by exact ⟨(show x.b≤17 by omega),(show x.j≤11 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 4 ≤ 4) (anchor16 ord ho))
          rw [fee17_11_1_4] at hp
          exact hp.trans (by decide)
        · have hp := corner x ⟨17,14,1⟩ 6 1 10 hx (by exact ⟨(show x.b≤17 by omega),(show x.j≤14 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 6 ≤ 7) (anchor4 ord ho))
          rw [fee17_14_1_6] at hp
          exact hp.trans (by decide)
      · have hp := corner x ⟨31,14,1⟩ 10 17 9 hx (by exact ⟨(show x.b≤31 by omega),(show x.j≤14 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 10 ≤ 11) (anchor2 ord ho))
        rw [fee31_14_1_10] at hp
        exact hp.trans (by decide)
    · have hp := corner x ⟨58,14,1⟩ 19 32 9 hx (by exact ⟨(show x.b≤58 by omega),(show x.j≤14 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 19 ≤ 19) (anchor14 ord ho))
      rw [fee58_14_1_19] at hp
      exact hp.trans (by decide)

end Height2307Companion
end Pack_Z6970CompanionGroup07

section Pack_Z6970CompanionGroup08

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

namespace Height2307Companion
open K1_13 (Shape InBox)

theorem group8 (ord : ℕ → ℕ → ℕ) (cost : Shape → ℕ) (ho : Supports anchors 0 ord)
    (corner : Corners ord cost) : Within rule8 cost := by
  intro x hx hcap
  change x.b ≤ 62 ∧ x.j ≤ 13 ∧ x.t ≤ 1 at hcap
  obtain ⟨hB,hJ,hT⟩ := hcap
  obtain ⟨ha,hd,hc,he⟩ := (show legal x from hx)
  change 1 ≤ x.t at ha
  change 3*x.t ≤ x.j at hd
  change x.t ≤ x.b at hc
  change x.j ≤ 2*x.b+x.t at he
  change cost x ≤ 22940588105726584
  by_cases h_j8 : x.j ≤ 8
  · by_cases h_b31 : x.b ≤ 31
    · by_cases h_j5 : x.j ≤ 5
      · have hp := corner x ⟨31,5,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤31 by omega),(show x.j≤5 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
        rw [fee31_5_1_1] at hp
        exact hp.trans (by decide)
      · by_cases h_b17 : x.b ≤ 17
        · by_cases h_b10 : x.b ≤ 10
          · have hp := corner x ⟨10,8,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤10 by omega),(show x.j≤8 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
            rw [fee10_8_1_1] at hp
            exact hp.trans (by decide)
          · by_cases h_j7 : x.j ≤ 7
            · by_cases h_j6 : x.j ≤ 6
              · have hp := corner x ⟨17,6,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤17 by omega),(show x.j≤6 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
                rw [fee17_6_1_1] at hp
                exact hp.trans (by decide)
              · by_cases h_b14 : x.b ≤ 14
                · have hp := corner x ⟨14,7,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤14 by omega),(show x.j≤7 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
                  rw [fee14_7_1_1] at hp
                  exact hp.trans (by decide)
                · by_cases h_b16 : x.b ≤ 16
                  · by_cases h_b15 : x.b ≤ 15
                    · have hp := corner x ⟨15,7,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤15 by omega),(show x.j≤7 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
                      rw [fee15_7_1_1] at hp
                      exact hp.trans (by decide)
                    · have hp := corner x ⟨16,7,1⟩ 2 16 7 hx (by exact ⟨(show x.b≤16 by omega),(show x.j≤7 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 2 ≤ 2) (anchor9 ord ho))
                      rw [fee16_7_1_2] at hp
                      exact hp.trans (by decide)
                  · have hp := corner x ⟨17,7,1⟩ 2 16 7 hx (by exact ⟨(show x.b≤17 by omega),(show x.j≤7 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 2 ≤ 2) (anchor9 ord ho))
                    rw [fee17_7_1_2] at hp
                    exact hp.trans (by decide)
            · have hp := corner x ⟨17,8,1⟩ 2 10 8 hx (by exact ⟨(show x.b≤17 by omega),(show x.j≤8 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 2 ≤ 2) (anchor8 ord ho))
              rw [fee17_8_1_2] at hp
              exact hp.trans (by decide)
        · by_cases h_j7 : x.j ≤ 7
          · by_cases h_j6 : x.j ≤ 6
            · by_cases h_b24 : x.b ≤ 24
              · by_cases h_b21 : x.b ≤ 21
                · have hp := corner x ⟨21,6,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤21 by omega),(show x.j≤6 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
                  rw [fee21_6_1_1] at hp
                  exact hp.trans (by decide)
                · have hp := corner x ⟨24,6,1⟩ 2 21 6 hx (by exact ⟨(show x.b≤24 by omega),(show x.j≤6 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 2 ≤ 2) (anchor1 ord ho))
                  rw [fee24_6_1_2] at hp
                  exact hp.trans (by decide)
              · have hp := corner x ⟨31,6,1⟩ 2 21 6 hx (by exact ⟨(show x.b≤31 by omega),(show x.j≤6 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 2 ≤ 2) (anchor1 ord ho))
                rw [fee31_6_1_2] at hp
                exact hp.trans (by decide)
            · have hp := corner x ⟨31,7,1⟩ 3 18 7 hx (by exact ⟨(show x.b≤31 by omega),(show x.j≤7 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 3 ≤ 3) (anchor19 ord ho))
              rw [fee31_7_1_3] at hp
              exact hp.trans (by decide)
          · have hp := corner x ⟨31,8,1⟩ 3 14 8 hx (by exact ⟨(show x.b≤31 by omega),(show x.j≤8 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 3 ≤ 5) (anchor0 ord ho))
            rw [fee31_8_1_3] at hp
            exact hp.trans (by decide)
    · by_cases h_j5 : x.j ≤ 5
      · have hp := corner x ⟨62,5,1⟩ 2 30 3 hx (by exact ⟨(show x.b≤62 by omega),(show x.j≤5 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 2 ≤ 4) (anchor6 ord ho))
        rw [fee62_5_1_2] at hp
        exact hp.trans (by decide)
      · have hp := corner x ⟨62,8,1⟩ 7 29 6 hx (by exact ⟨(show x.b≤62 by omega),(show x.j≤8 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 7 ≤ 10) (anchor3 ord ho))
        rw [fee62_8_1_7] at hp
        exact hp.trans (by decide)
  · by_cases h_b33 : x.b ≤ 33
    · by_cases h_b18 : x.b ≤ 18
      · by_cases h_b11 : x.b ≤ 11
        · have hp := corner x ⟨11,13,1⟩ 4 4 9 hx (by exact ⟨(show x.b≤11 by omega),(show x.j≤13 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 4 ≤ 4) (anchor16 ord ho))
          rw [fee11_13_1_4] at hp
          exact hp.trans (by decide)
        · have hp := corner x ⟨18,13,1⟩ 5 6 9 hx (by exact ⟨(show x.b≤18 by omega),(show x.j≤13 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 5 ≤ 5) (anchor17 ord ho))
          rw [fee18_13_1_5] at hp
          exact hp.trans (by decide)
      · have hp := corner x ⟨33,13,1⟩ 10 17 9 hx (by exact ⟨(show x.b≤33 by omega),(show x.j≤13 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 10 ≤ 11) (anchor2 ord ho))
        rw [fee33_13_1_10] at hp
        exact hp.trans (by decide)
    · have hp := corner x ⟨62,13,1⟩ 18 32 9 hx (by exact ⟨(show x.b≤62 by omega),(show x.j≤13 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 18 ≤ 19) (anchor14 ord ho))
      rw [fee62_13_1_18] at hp
      exact hp.trans (by decide)

end Height2307Companion
end Pack_Z6970CompanionGroup08

section Pack_Z6970CompanionGroup09

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

namespace Height2307Companion
open K1_13 (Shape InBox)

theorem group9 (ord : ℕ → ℕ → ℕ) (cost : Shape → ℕ) (ho : Supports anchors 0 ord)
    (corner : Corners ord cost) : Within rule9 cost := by
  intro x hx hcap
  change x.b ≤ 10 ∧ x.j ≤ 15 ∧ x.t ≤ 2 at hcap
  obtain ⟨hB,hJ,hT⟩ := hcap
  obtain ⟨ha,hd,hc,he⟩ := (show legal x from hx)
  change 1 ≤ x.t at ha
  change 3*x.t ≤ x.j at hd
  change x.t ≤ x.b at hc
  change x.j ≤ 2*x.b+x.t at he
  change cost x ≤ 22064481967072149
  by_cases h_j9 : x.j ≤ 9
  · by_cases h_j6 : x.j ≤ 6
    · have hp := corner x ⟨10,6,2⟩ 1 0 0 hx (by exact ⟨(show x.b≤10 by omega),(show x.j≤6 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
      rw [fee10_6_2_1] at hp
      exact hp.trans (by decide)
    · by_cases h_j8 : x.j ≤ 8
      · by_cases h_j7 : x.j ≤ 7
        · have hp := corner x ⟨10,7,2⟩ 1 0 0 hx (by exact ⟨(show x.b≤10 by omega),(show x.j≤7 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
          rw [fee10_7_2_1] at hp
          exact hp.trans (by decide)
        · by_cases h_b6 : x.b ≤ 6
          · have hp := corner x ⟨6,8,2⟩ 1 0 0 hx (by exact ⟨(show x.b≤6 by omega),(show x.j≤8 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
            rw [fee6_8_2_1] at hp
            exact hp.trans (by decide)
          · by_cases h_b8 : x.b ≤ 8
            · have hp := corner x ⟨8,8,2⟩ 1 0 0 hx (by exact ⟨(show x.b≤8 by omega),(show x.j≤8 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
              rw [fee8_8_2_1] at hp
              exact hp.trans (by decide)
            · by_cases h_b9 : x.b ≤ 9
              · have hp := corner x ⟨9,8,2⟩ 1 0 0 hx (by exact ⟨(show x.b≤9 by omega),(show x.j≤8 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
                rw [fee9_8_2_1] at hp
                exact hp.trans (by decide)
              · have hp := corner x ⟨10,8,2⟩ 2 10 8 hx (by exact ⟨(show x.b≤10 by omega),(show x.j≤8 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 2 ≤ 2) (anchor8 ord ho))
                rw [fee10_8_2_2] at hp
                exact hp.trans (by decide)
      · have hp := corner x ⟨10,9,2⟩ 2 2 9 hx (by exact ⟨(show x.b≤10 by omega),(show x.j≤9 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 2 ≤ 3) (anchor7 ord ho))
        rw [fee10_9_2_2] at hp
        exact hp.trans (by decide)
  · have hp := corner x ⟨10,15,2⟩ 7 1 10 hx (by exact ⟨(show x.b≤10 by omega),(show x.j≤15 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 7 ≤ 7) (anchor4 ord ho))
    rw [fee10_15_2_7] at hp
    exact hp.trans (by decide)

end Height2307Companion
end Pack_Z6970CompanionGroup09

section Pack_Z6970CompanionGroup10

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

namespace Height2307Companion
open K1_13 (Shape InBox)

theorem group10 (ord : ℕ → ℕ → ℕ) (cost : Shape → ℕ) (ho : Supports anchors 0 ord)
    (corner : Corners ord cost) : Within rule10 cost := by
  intro x hx hcap
  change x.b ≤ 38 ∧ x.j ≤ 18 ∧ x.t ≤ 2 at hcap
  obtain ⟨hB,hJ,hT⟩ := hcap
  obtain ⟨ha,hd,hc,he⟩ := (show legal x from hx)
  change 1 ≤ x.t at ha
  change 3*x.t ≤ x.j at hd
  change x.t ≤ x.b at hc
  change x.j ≤ 2*x.b+x.t at he
  change cost x ≤ 25261884590037539
  by_cases h_j10 : x.j ≤ 10
  · by_cases h_j6 : x.j ≤ 6
    · by_cases h_j4 : x.j ≤ 4
      · have hp := corner x ⟨38,4,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤38 by omega),(show x.j≤4 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
        rw [fee38_4_1_1] at hp
        exact hp.trans (by decide)
      · by_cases h_b20 : x.b ≤ 20
        · have hp := corner x ⟨20,6,2⟩ 1 0 0 hx (by exact ⟨(show x.b≤20 by omega),(show x.j≤6 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
          rw [fee20_6_2_1] at hp
          exact hp.trans (by decide)
        · by_cases h_j5 : x.j ≤ 5
          · have hp := corner x ⟨38,5,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤38 by omega),(show x.j≤5 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
            rw [fee38_5_1_1] at hp
            exact hp.trans (by decide)
          · have hp := corner x ⟨38,6,2⟩ 2 21 6 hx (by exact ⟨(show x.b≤38 by omega),(show x.j≤6 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 2 ≤ 2) (anchor1 ord ho))
            rw [fee38_6_2_2] at hp
            exact hp.trans (by decide)
    · by_cases h_b20 : x.b ≤ 20
      · by_cases h_j8 : x.j ≤ 8
        · by_cases h_b11 : x.b ≤ 11
          · by_cases h_j7 : x.j ≤ 7
            · have hp := corner x ⟨11,7,2⟩ 1 0 0 hx (by exact ⟨(show x.b≤11 by omega),(show x.j≤7 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
              rw [fee11_7_2_1] at hp
              exact hp.trans (by decide)
            · by_cases h_b7 : x.b ≤ 7
              · have hp := corner x ⟨7,8,2⟩ 1 0 0 hx (by exact ⟨(show x.b≤7 by omega),(show x.j≤8 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
                rw [fee7_8_2_1] at hp
                exact hp.trans (by decide)
              · by_cases h_b9 : x.b ≤ 9
                · have hp := corner x ⟨9,8,2⟩ 1 0 0 hx (by exact ⟨(show x.b≤9 by omega),(show x.j≤8 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
                  rw [fee9_8_2_1] at hp
                  exact hp.trans (by decide)
                · have hp := corner x ⟨11,8,2⟩ 2 10 8 hx (by exact ⟨(show x.b≤11 by omega),(show x.j≤8 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 2 ≤ 2) (anchor8 ord ho))
                  rw [fee11_8_2_2] at hp
                  exact hp.trans (by decide)
          · by_cases h_j7 : x.j ≤ 7
            · by_cases h_b16 : x.b ≤ 16
              · by_cases h_b14 : x.b ≤ 14
                · have hp := corner x ⟨14,7,2⟩ 1 0 0 hx (by exact ⟨(show x.b≤14 by omega),(show x.j≤7 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
                  rw [fee14_7_2_1] at hp
                  exact hp.trans (by decide)
                · by_cases h_b15 : x.b ≤ 15
                  · have hp := corner x ⟨15,7,2⟩ 1 0 0 hx (by exact ⟨(show x.b≤15 by omega),(show x.j≤7 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
                    rw [fee15_7_2_1] at hp
                    exact hp.trans (by decide)
                  · have hp := corner x ⟨16,7,2⟩ 2 16 7 hx (by exact ⟨(show x.b≤16 by omega),(show x.j≤7 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 2 ≤ 2) (anchor9 ord ho))
                    rw [fee16_7_2_2] at hp
                    exact hp.trans (by decide)
              · have hp := corner x ⟨20,7,2⟩ 2 16 7 hx (by exact ⟨(show x.b≤20 by omega),(show x.j≤7 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 2 ≤ 2) (anchor9 ord ho))
                rw [fee20_7_2_2] at hp
                exact hp.trans (by decide)
            · have hp := corner x ⟨20,8,2⟩ 2 10 8 hx (by exact ⟨(show x.b≤20 by omega),(show x.j≤8 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 2 ≤ 2) (anchor8 ord ho))
              rw [fee20_8_2_2] at hp
              exact hp.trans (by decide)
        · have hp := corner x ⟨20,10,2⟩ 4 4 9 hx (by exact ⟨(show x.b≤20 by omega),(show x.j≤10 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 4 ≤ 4) (anchor16 ord ho))
          rw [fee20_10_2_4] at hp
          exact hp.trans (by decide)
      · by_cases h_j8 : x.j ≤ 8
        · have hp := corner x ⟨38,8,2⟩ 4 19 7 hx (by exact ⟨(show x.b≤38 by omega),(show x.j≤8 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 4 ≤ 4) (anchor20 ord ho))
          rw [fee38_8_2_4] at hp
          exact hp.trans (by decide)
        · have hp := corner x ⟨38,10,2⟩ 7 17 9 hx (by exact ⟨(show x.b≤38 by omega),(show x.j≤10 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 7 ≤ 11) (anchor2 ord ho))
          rw [fee38_10_2_7] at hp
          exact hp.trans (by decide)
  · by_cases h_j14 : x.j ≤ 14
    · by_cases h_b21 : x.b ≤ 21
      · have hp := corner x ⟨21,14,2⟩ 7 1 10 hx (by exact ⟨(show x.b≤21 by omega),(show x.j≤14 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 7 ≤ 7) (anchor4 ord ho))
        rw [fee21_14_2_7] at hp
        exact hp.trans (by decide)
      · have hp := corner x ⟨38,14,2⟩ 13 21 10 hx (by exact ⟨(show x.b≤38 by omega),(show x.j≤14 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 13 ≤ 16) (anchor10 ord ho))
        rw [fee38_14_2_13] at hp
        exact hp.trans (by decide)
    · have hp := corner x ⟨38,18,2⟩ 20 7 14 hx (by exact ⟨(show x.b≤38 by omega),(show x.j≤18 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 20 ≤ 21) (anchor12 ord ho))
      rw [fee38_18_2_20] at hp
      exact hp.trans (by decide)

end Height2307Companion
end Pack_Z6970CompanionGroup10

section Pack_Z6970CompanionGroup11

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

namespace Height2307Companion
open K1_13 (Shape InBox)

theorem group11 (ord : ℕ → ℕ → ℕ) (cost : Shape → ℕ) (ho : Supports anchors 0 ord)
    (corner : Corners ord cost) : Within rule11 cost := by
  intro x hx hcap
  change x.b ≤ 125 ∧ x.j ≤ 10 ∧ x.t ≤ 2 at hcap
  obtain ⟨hB,hJ,hT⟩ := hcap
  obtain ⟨ha,hd,hc,he⟩ := (show legal x from hx)
  change 1 ≤ x.t at ha
  change 3*x.t ≤ x.j at hd
  change x.t ≤ x.b at hc
  change x.j ≤ 2*x.b+x.t at he
  change cost x ≤ 25261884590037539
  by_cases h_b63 : x.b ≤ 63
  · by_cases h_b32 : x.b ≤ 32
    · by_cases h_j6 : x.j ≤ 6
      · by_cases h_j4 : x.j ≤ 4
        · have hp := corner x ⟨32,4,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤32 by omega),(show x.j≤4 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
          rw [fee32_4_1_1] at hp
          exact hp.trans (by decide)
        · by_cases h_b17 : x.b ≤ 17
          · have hp := corner x ⟨17,6,2⟩ 1 0 0 hx (by exact ⟨(show x.b≤17 by omega),(show x.j≤6 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
            rw [fee17_6_2_1] at hp
            exact hp.trans (by decide)
          · by_cases h_b25 : x.b ≤ 25
            · by_cases h_j5 : x.j ≤ 5
              · have hp := corner x ⟨25,5,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤25 by omega),(show x.j≤5 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
                rw [fee25_5_1_1] at hp
                exact hp.trans (by decide)
              · by_cases h_b21 : x.b ≤ 21
                · have hp := corner x ⟨21,6,2⟩ 1 0 0 hx (by exact ⟨(show x.b≤21 by omega),(show x.j≤6 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
                  rw [fee21_6_2_1] at hp
                  exact hp.trans (by decide)
                · have hp := corner x ⟨25,6,2⟩ 2 21 6 hx (by exact ⟨(show x.b≤25 by omega),(show x.j≤6 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 2 ≤ 2) (anchor1 ord ho))
                  rw [fee25_6_2_2] at hp
                  exact hp.trans (by decide)
            · have hp := corner x ⟨32,6,2⟩ 2 25 5 hx (by exact ⟨(show x.b≤32 by omega),(show x.j≤6 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 2 ≤ 3) (anchor5 ord ho))
              rw [fee32_6_2_2] at hp
              exact hp.trans (by decide)
      · by_cases h_b17 : x.b ≤ 17
        · by_cases h_j8 : x.j ≤ 8
          · by_cases h_b10 : x.b ≤ 10
            · have hp := corner x ⟨10,8,2⟩ 1 0 0 hx (by exact ⟨(show x.b≤10 by omega),(show x.j≤8 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
              rw [fee10_8_2_1] at hp
              exact hp.trans (by decide)
            · by_cases h_j7 : x.j ≤ 7
              · by_cases h_b14 : x.b ≤ 14
                · have hp := corner x ⟨14,7,2⟩ 1 0 0 hx (by exact ⟨(show x.b≤14 by omega),(show x.j≤7 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
                  rw [fee14_7_2_1] at hp
                  exact hp.trans (by decide)
                · by_cases h_b16 : x.b ≤ 16
                  · by_cases h_b15 : x.b ≤ 15
                    · have hp := corner x ⟨15,7,2⟩ 1 0 0 hx (by exact ⟨(show x.b≤15 by omega),(show x.j≤7 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
                      rw [fee15_7_2_1] at hp
                      exact hp.trans (by decide)
                    · have hp := corner x ⟨16,7,2⟩ 2 16 7 hx (by exact ⟨(show x.b≤16 by omega),(show x.j≤7 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 2 ≤ 2) (anchor9 ord ho))
                      rw [fee16_7_2_2] at hp
                      exact hp.trans (by decide)
                  · have hp := corner x ⟨17,7,2⟩ 2 16 7 hx (by exact ⟨(show x.b≤17 by omega),(show x.j≤7 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 2 ≤ 2) (anchor9 ord ho))
                    rw [fee17_7_2_2] at hp
                    exact hp.trans (by decide)
              · have hp := corner x ⟨17,8,2⟩ 2 10 8 hx (by exact ⟨(show x.b≤17 by omega),(show x.j≤8 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 2 ≤ 2) (anchor8 ord ho))
                rw [fee17_8_2_2] at hp
                exact hp.trans (by decide)
          · have hp := corner x ⟨17,10,2⟩ 3 2 9 hx (by exact ⟨(show x.b≤17 by omega),(show x.j≤10 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 3 ≤ 3) (anchor7 ord ho))
            rw [fee17_10_2_3] at hp
            exact hp.trans (by decide)
        · by_cases h_j8 : x.j ≤ 8
          · by_cases h_j7 : x.j ≤ 7
            · have hp := corner x ⟨32,7,2⟩ 3 18 7 hx (by exact ⟨(show x.b≤32 by omega),(show x.j≤7 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 3 ≤ 3) (anchor19 ord ho))
              rw [fee32_7_2_3] at hp
              exact hp.trans (by decide)
            · have hp := corner x ⟨32,8,2⟩ 4 14 8 hx (by exact ⟨(show x.b≤32 by omega),(show x.j≤8 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 4 ≤ 5) (anchor0 ord ho))
              rw [fee32_8_2_4] at hp
              exact hp.trans (by decide)
          · have hp := corner x ⟨32,10,2⟩ 6 17 9 hx (by exact ⟨(show x.b≤32 by omega),(show x.j≤10 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 6 ≤ 11) (anchor2 ord ho))
            rw [fee32_10_2_6] at hp
            exact hp.trans (by decide)
    · by_cases h_j6 : x.j ≤ 6
      · have hp := corner x ⟨63,6,2⟩ 3 30 3 hx (by exact ⟨(show x.b≤63 by omega),(show x.j≤6 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 3 ≤ 4) (anchor6 ord ho))
        rw [fee63_6_2_3] at hp
        exact hp.trans (by decide)
      · have hp := corner x ⟨63,10,2⟩ 10 29 6 hx (by exact ⟨(show x.b≤63 by omega),(show x.j≤10 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 10 ≤ 10) (anchor3 ord ho))
        rw [fee63_10_2_10] at hp
        exact hp.trans (by decide)
  · have hp := corner x ⟨125,10,2⟩ 20 48 3 hx (by exact ⟨(show x.b≤125 by omega),(show x.j≤10 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 20 ≤ 20) (anchor11 ord ho))
    rw [fee125_10_2_20] at hp
    exact hp.trans (by decide)

end Height2307Companion
end Pack_Z6970CompanionGroup11

section Pack_Z6970CompanionGroup12

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

namespace Height2307Companion
open K1_13 (Shape InBox)

theorem group12 (ord : ℕ → ℕ → ℕ) (cost : Shape → ℕ) (ho : Supports anchors 2 ord)
    (corner : Corners ord cost) : Within rule12 cost := by
  intro x hx hcap
  change x.b ≤ 19 ∧ x.j ≤ 13 ∧ x.t ≤ 1 at hcap
  obtain ⟨hB,hJ,hT⟩ := hcap
  obtain ⟨ha,hd,hc,he⟩ := (show legal x from hx)
  change 1 ≤ x.t at ha
  change 3*x.t ≤ x.j at hd
  change x.t ≤ x.b at hc
  change x.j ≤ 2*x.b+x.t at he
  change cost x ≤ 3570788005668000
  by_cases h_j8 : x.j ≤ 8
  · by_cases h_j5 : x.j ≤ 5
    · by_cases h_j4 : x.j ≤ 4
      · by_cases h_j3 : x.j ≤ 3
        · have hp := corner x ⟨19,3,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤19 by omega),(show x.j≤3 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
          rw [fee19_3_1_1] at hp
          exact hp.trans (by decide)
        · by_cases h_b10 : x.b ≤ 10
          · have hp := corner x ⟨10,4,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤10 by omega),(show x.j≤4 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
            rw [fee10_4_1_1] at hp
            exact hp.trans (by decide)
          · by_cases h_b15 : x.b ≤ 15
            · by_cases h_b13 : x.b ≤ 13
              · have hp := corner x ⟨13,4,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤13 by omega),(show x.j≤4 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
                rw [fee13_4_1_1] at hp
                exact hp.trans (by decide)
              · have hp := corner x ⟨15,4,1⟩ 2 14 4 hx (by exact ⟨(show x.b≤15 by omega),(show x.j≤4 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 2 ≤ 2) (anchor26 ord ho))
                rw [fee15_4_1_2] at hp
                exact hp.trans (by decide)
            · have hp := corner x ⟨19,4,1⟩ 2 14 4 hx (by exact ⟨(show x.b≤19 by omega),(show x.j≤4 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 2 ≤ 2) (anchor26 ord ho))
              rw [fee19_4_1_2] at hp
              exact hp.trans (by decide)
      · by_cases h_b10 : x.b ≤ 10
        · by_cases h_b6 : x.b ≤ 6
          · have hp := corner x ⟨6,5,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤6 by omega),(show x.j≤5 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
            rw [fee6_5_1_1] at hp
            exact hp.trans (by decide)
          · have hp := corner x ⟨10,5,1⟩ 2 7 5 hx (by exact ⟨(show x.b≤10 by omega),(show x.j≤5 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 2 ≤ 2) (anchor31 ord ho))
            rw [fee10_5_1_2] at hp
            exact hp.trans (by decide)
        · have hp := corner x ⟨19,5,1⟩ 4 9 5 hx (by exact ⟨(show x.b≤19 by omega),(show x.j≤5 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 4 ≤ 4) (anchor32 ord ho))
          rw [fee19_5_1_4] at hp
          exact hp.trans (by decide)
    · by_cases h_b11 : x.b ≤ 11
      · by_cases h_b7 : x.b ≤ 7
        · have hp := corner x ⟨7,8,1⟩ 5 2 6 hx (by exact ⟨(show x.b≤7 by omega),(show x.j≤8 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 5 ≤ 5) (anchor24 ord ho))
          rw [fee7_8_1_5] at hp
          exact hp.trans (by decide)
        · have hp := corner x ⟨11,8,1⟩ 7 4 6 hx (by exact ⟨(show x.b≤11 by omega),(show x.j≤8 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 7 ≤ 7) (anchor30 ord ho))
          rw [fee11_8_1_7] at hp
          exact hp.trans (by decide)
      · have hp := corner x ⟨19,8,1⟩ 12 11 6 hx (by exact ⟨(show x.b≤19 by omega),(show x.j≤8 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 12 ≤ 12) (anchor33 ord ho))
        rw [fee19_8_1_12] at hp
        exact hp.trans (by decide)
  · by_cases h_j11 : x.j ≤ 11
    · by_cases h_j10 : x.j ≤ 10
      · have hp := corner x ⟨19,10,1⟩ 20 3 9 hx (by exact ⟨(show x.b≤19 by omega),(show x.j≤10 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 20 ≤ 22) (anchor25 ord ho))
        rw [fee19_10_1_20] at hp
        exact hp.trans (by decide)
      · have hp := corner x ⟨19,11,1⟩ 25 1 11 hx (by exact ⟨(show x.b≤19 by omega),(show x.j≤11 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 25 ≤ 27) (anchor28 ord ho))
        rw [fee19_11_1_25] at hp
        exact hp.trans (by decide)
    · by_cases h_j12 : x.j ≤ 12
      · have hp := corner x ⟨19,12,1⟩ 29 1 12 hx (by exact ⟨(show x.b≤19 by omega),(show x.j≤12 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 29 ≤ 30) (anchor29 ord ho))
        rw [fee19_12_1_29] at hp
        exact hp.trans (by decide)
      · by_cases h_b12 : x.b ≤ 12
        · have hp := corner x ⟨12,13,1⟩ 22 3 9 hx (by exact ⟨(show x.b≤12 by omega),(show x.j≤13 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 22 ≤ 22) (anchor25 ord ho))
          rw [fee12_13_1_22] at hp
          exact hp.trans (by decide)
        · have hp := corner x ⟨19,13,1⟩ 34 11 13 hx (by exact ⟨(show x.b≤19 by omega),(show x.j≤13 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 34 ≤ 34) (anchor34 ord ho))
          rw [fee19_13_1_34] at hp
          exact hp.trans (by decide)

end Height2307Companion
end Pack_Z6970CompanionGroup12

section Pack_Z6970CompanionGroup13

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

namespace Height2307Companion
open K1_13 (Shape InBox)

theorem group13 (ord : ℕ → ℕ → ℕ) (cost : Shape → ℕ) (ho : Supports anchors 2 ord)
    (corner : Corners ord cost) : Within rule13 cost := by
  intro x hx hcap
  change x.b ≤ 4 ∧ x.j ≤ 10 ∧ x.t ≤ 2 at hcap
  obtain ⟨hB,hJ,hT⟩ := hcap
  obtain ⟨ha,hd,hc,he⟩ := (show legal x from hx)
  change 1 ≤ x.t at ha
  change 3*x.t ≤ x.j at hd
  change x.t ≤ x.b at hc
  change x.j ≤ 2*x.b+x.t at he
  change cost x ≤ 2865653131914797
  by_cases h_j6 : x.j ≤ 6
  · by_cases h_t1 : x.t ≤ 1
    · by_cases h_j4 : x.j ≤ 4
      · have hp := corner x ⟨4,4,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤4 by omega),(show x.j≤4 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
        rw [fee4_4_1_1] at hp
        exact hp.trans (by decide)
      · by_cases h_j5 : x.j ≤ 5
        · have hp := corner x ⟨4,5,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤4 by omega),(show x.j≤5 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
          rw [fee4_5_1_1] at hp
          exact hp.trans (by decide)
        · have hp := corner x ⟨4,6,1⟩ 3 2 6 hx (by exact ⟨(show x.b≤4 by omega),(show x.j≤6 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 3 ≤ 5) (anchor24 ord ho))
          rw [fee4_6_1_3] at hp
          exact hp.trans (by decide)
    · have hp := corner x ⟨4,6,2⟩ 3 2 6 hx (by exact ⟨(show x.b≤4 by omega),(show x.j≤6 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 3 ≤ 5) (anchor24 ord ho))
      rw [fee4_6_2_3] at hp
      exact hp.trans (by decide)
  · by_cases h_j8 : x.j ≤ 8
    · have hp := corner x ⟨4,8,2⟩ 7 1 7 hx (by exact ⟨(show x.b≤4 by omega),(show x.j≤8 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 7 ≤ 11) (anchor27 ord ho))
      rw [fee4_8_2_7] at hp
      exact hp.trans (by decide)
    · have hp := corner x ⟨4,10,2⟩ 16 3 9 hx (by exact ⟨(show x.b≤4 by omega),(show x.j≤10 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 16 ≤ 22) (anchor25 ord ho))
      rw [fee4_10_2_16] at hp
      exact hp.trans (by decide)

end Height2307Companion
end Pack_Z6970CompanionGroup13

section Pack_Z6970CompanionGroup14

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

namespace Height2307Companion
open K1_13 (Shape InBox)

theorem group14 (ord : ℕ → ℕ → ℕ) (cost : Shape → ℕ) (ho : Supports anchors 3 ord)
    (corner : Corners ord cost) : Within rule14 cost := by
  intro x hx hcap
  change x.b ≤ 18 ∧ x.j ≤ 13 ∧ x.t ≤ 1 at hcap
  obtain ⟨hB,hJ,hT⟩ := hcap
  obtain ⟨ha,hd,hc,he⟩ := (show legal x from hx)
  change 1 ≤ x.t at ha
  change 3*x.t ≤ x.j at hd
  change x.t ≤ x.b at hc
  change x.j ≤ 2*x.b+x.t at he
  change cost x ≤ 3285684089007720
  by_cases h_j8 : x.j ≤ 8
  · by_cases h_j5 : x.j ≤ 5
    · by_cases h_j4 : x.j ≤ 4
      · by_cases h_j3 : x.j ≤ 3
        · have hp := corner x ⟨18,3,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤18 by omega),(show x.j≤3 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
          rw [fee18_3_1_1] at hp
          exact hp.trans (by decide)
        · by_cases h_b10 : x.b ≤ 10
          · have hp := corner x ⟨10,4,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤10 by omega),(show x.j≤4 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
            rw [fee10_4_1_1] at hp
            exact hp.trans (by decide)
          · by_cases h_b14 : x.b ≤ 14
            · by_cases h_b12 : x.b ≤ 12
              · have hp := corner x ⟨12,4,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤12 by omega),(show x.j≤4 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
                rw [fee12_4_1_1] at hp
                exact hp.trans (by decide)
              · have hp := corner x ⟨14,4,1⟩ 2 13 4 hx (by exact ⟨(show x.b≤14 by omega),(show x.j≤4 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 2 ≤ 2) (anchor38 ord ho))
                rw [fee14_4_1_2] at hp
                exact hp.trans (by decide)
            · have hp := corner x ⟨18,4,1⟩ 2 13 4 hx (by exact ⟨(show x.b≤18 by omega),(show x.j≤4 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 2 ≤ 2) (anchor38 ord ho))
              rw [fee18_4_1_2] at hp
              exact hp.trans (by decide)
      · by_cases h_b10 : x.b ≤ 10
        · by_cases h_b6 : x.b ≤ 6
          · by_cases h_b4 : x.b ≤ 4
            · have hp := corner x ⟨4,5,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤4 by omega),(show x.j≤5 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
              rw [fee4_5_1_1] at hp
              exact hp.trans (by decide)
            · by_cases h_b5 : x.b ≤ 5
              · have hp := corner x ⟨5,5,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤5 by omega),(show x.j≤5 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
                rw [fee5_5_1_1] at hp
                exact hp.trans (by decide)
              · have hp := corner x ⟨6,5,1⟩ 2 6 5 hx (by exact ⟨(show x.b≤6 by omega),(show x.j≤5 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 2 ≤ 2) (anchor37 ord ho))
                rw [fee6_5_1_2] at hp
                exact hp.trans (by decide)
          · have hp := corner x ⟨10,5,1⟩ 2 6 5 hx (by exact ⟨(show x.b≤10 by omega),(show x.j≤5 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 2 ≤ 2) (anchor37 ord ho))
            rw [fee10_5_1_2] at hp
            exact hp.trans (by decide)
        · have hp := corner x ⟨18,5,1⟩ 4 8 5 hx (by exact ⟨(show x.b≤18 by omega),(show x.j≤5 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 4 ≤ 4) (anchor42 ord ho))
          rw [fee18_5_1_4] at hp
          exact hp.trans (by decide)
    · by_cases h_b10 : x.b ≤ 10
      · have hp := corner x ⟨10,8,1⟩ 7 3 6 hx (by exact ⟨(show x.b≤10 by omega),(show x.j≤8 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 7 ≤ 7) (anchor36 ord ho))
        rw [fee10_8_1_7] at hp
        exact hp.trans (by decide)
      · have hp := corner x ⟨18,8,1⟩ 12 9 6 hx (by exact ⟨(show x.b≤18 by omega),(show x.j≤8 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 12 ≤ 12) (anchor43 ord ho))
        rw [fee18_8_1_12] at hp
        exact hp.trans (by decide)
  · by_cases h_j11 : x.j ≤ 11
    · by_cases h_j10 : x.j ≤ 10
      · have hp := corner x ⟨18,10,1⟩ 21 1 9 hx (by exact ⟨(show x.b≤18 by omega),(show x.j≤10 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 21 ≤ 22) (anchor40 ord ho))
        rw [fee18_10_1_21] at hp
        exact hp.trans (by decide)
      · have hp := corner x ⟨18,11,1⟩ 25 1 10 hx (by exact ⟨(show x.b≤18 by omega),(show x.j≤11 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 25 ≤ 25) (anchor35 ord ho))
        rw [fee18_11_1_25] at hp
        exact hp.trans (by decide)
    · by_cases h_b12 : x.b ≤ 12
      · have hp := corner x ⟨12,13,1⟩ 24 1 10 hx (by exact ⟨(show x.b≤12 by omega),(show x.j≤13 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 24 ≤ 25) (anchor35 ord ho))
        rw [fee12_13_1_24] at hp
        exact hp.trans (by decide)
      · by_cases h_j12 : x.j ≤ 12
        · have hp := corner x ⟨18,12,1⟩ 30 1 12 hx (by exact ⟨(show x.b≤18 by omega),(show x.j≤12 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 30 ≤ 30) (anchor41 ord ho))
          rw [fee18_12_1_30] at hp
          exact hp.trans (by decide)
        · have hp := corner x ⟨18,13,1⟩ 35 13 13 hx (by exact ⟨(show x.b≤18 by omega),(show x.j≤13 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 35 ≤ 35) (anchor44 ord ho))
          rw [fee18_13_1_35] at hp
          exact hp.trans (by decide)

end Height2307Companion
end Pack_Z6970CompanionGroup14

section Pack_Z6970CompanionGroup15

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

namespace Height2307Companion
open K1_13 (Shape InBox)

theorem group15 (ord : ℕ → ℕ → ℕ) (cost : Shape → ℕ) (ho : Supports anchors 3 ord)
    (corner : Corners ord cost) : Within rule15 cost := by
  intro x hx hcap
  change x.b ≤ 3 ∧ x.j ≤ 8 ∧ x.t ≤ 2 at hcap
  obtain ⟨hB,hJ,hT⟩ := hcap
  obtain ⟨ha,hd,hc,he⟩ := (show legal x from hx)
  change 1 ≤ x.t at ha
  change 3*x.t ≤ x.j at hd
  change x.t ≤ x.b at hc
  change x.j ≤ 2*x.b+x.t at he
  change cost x ≤ 2865635836600980
  by_cases h_j5 : x.j ≤ 5
  · have hp := corner x ⟨3,5,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤3 by omega),(show x.j≤5 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
    rw [fee3_5_1_1] at hp
    exact hp.trans (by decide)
  · by_cases h_j7 : x.j ≤ 7
    · have hp := corner x ⟨3,7,2⟩ 5 1 6 hx (by exact ⟨(show x.b≤3 by omega),(show x.j≤7 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 5 ≤ 5) (anchor39 ord ho))
      rw [fee3_7_2_5] at hp
      exact hp.trans (by decide)
    · have hp := corner x ⟨3,8,2⟩ 7 3 6 hx (by exact ⟨(show x.b≤3 by omega),(show x.j≤8 by omega),(show x.t≤2 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 7 ≤ 7) (anchor36 ord ho))
      rw [fee3_8_2_7] at hp
      exact hp.trans (by decide)

end Height2307Companion
end Pack_Z6970CompanionGroup15

section Pack_Z6970CompanionGroup16

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

namespace Height2307Companion
open K1_13 (Shape InBox)

theorem group16 (ord : ℕ → ℕ → ℕ) (cost : Shape → ℕ) (ho : Supports anchors 4 ord)
    (corner : Corners ord cost) : Within rule16 cost := by
  intro x hx hcap
  change x.b ≤ 15 ∧ x.j ≤ 13 ∧ x.t ≤ 1 at hcap
  obtain ⟨hB,hJ,hT⟩ := hcap
  obtain ⟨ha,hd,hc,he⟩ := (show legal x from hx)
  change 1 ≤ x.t at ha
  change 3*x.t ≤ x.j at hd
  change x.t ≤ x.b at hc
  change x.j ≤ 2*x.b+x.t at he
  change cost x ≤ 3000588283283676
  by_cases h_j8 : x.j ≤ 8
  · by_cases h_j5 : x.j ≤ 5
    · by_cases h_j4 : x.j ≤ 4
      · by_cases h_j3 : x.j ≤ 3
        · have hp := corner x ⟨15,3,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤15 by omega),(show x.j≤3 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
          rw [fee15_3_1_1] at hp
          exact hp.trans (by decide)
        · by_cases h_b8 : x.b ≤ 8
          · have hp := corner x ⟨8,4,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤8 by omega),(show x.j≤4 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
            rw [fee8_4_1_1] at hp
            exact hp.trans (by decide)
          · by_cases h_b12 : x.b ≤ 12
            · by_cases h_b10 : x.b ≤ 10
              · have hp := corner x ⟨10,4,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤10 by omega),(show x.j≤4 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
                rw [fee10_4_1_1] at hp
                exact hp.trans (by decide)
              · by_cases h_b11 : x.b ≤ 11
                · have hp := corner x ⟨11,4,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤11 by omega),(show x.j≤4 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
                  rw [fee11_4_1_1] at hp
                  exact hp.trans (by decide)
                · have hp := corner x ⟨12,4,1⟩ 2 12 4 hx (by exact ⟨(show x.b≤12 by omega),(show x.j≤4 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 2 ≤ 2) (anchor45 ord ho))
                  rw [fee12_4_1_2] at hp
                  exact hp.trans (by decide)
            · have hp := corner x ⟨15,4,1⟩ 2 12 4 hx (by exact ⟨(show x.b≤15 by omega),(show x.j≤4 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 2 ≤ 2) (anchor45 ord ho))
              rw [fee15_4_1_2] at hp
              exact hp.trans (by decide)
      · by_cases h_b8 : x.b ≤ 8
        · by_cases h_b5 : x.b ≤ 5
          · have hp := corner x ⟨5,5,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤5 by omega),(show x.j≤5 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
            rw [fee5_5_1_1] at hp
            exact hp.trans (by decide)
          · have hp := corner x ⟨8,5,1⟩ 2 5 5 hx (by exact ⟨(show x.b≤8 by omega),(show x.j≤5 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 2 ≤ 2) (anchor49 ord ho))
            rw [fee8_5_1_2] at hp
            exact hp.trans (by decide)
        · have hp := corner x ⟨15,5,1⟩ 4 7 5 hx (by exact ⟨(show x.b≤15 by omega),(show x.j≤5 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 4 ≤ 4) (anchor50 ord ho))
          rw [fee15_5_1_4] at hp
          exact hp.trans (by decide)
    · by_cases h_b9 : x.b ≤ 9
      · have hp := corner x ⟨9,8,1⟩ 7 2 6 hx (by exact ⟨(show x.b≤9 by omega),(show x.j≤8 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 7 ≤ 7) (anchor48 ord ho))
        rw [fee9_8_1_7] at hp
        exact hp.trans (by decide)
      · have hp := corner x ⟨15,8,1⟩ 11 7 6 hx (by exact ⟨(show x.b≤15 by omega),(show x.j≤8 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 11 ≤ 11) (anchor51 ord ho))
        rw [fee15_8_1_11] at hp
        exact hp.trans (by decide)
  · by_cases h_j11 : x.j ≤ 11
    · have hp := corner x ⟨15,11,1⟩ 22 1 9 hx (by exact ⟨(show x.b≤15 by omega),(show x.j≤11 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 22 ≤ 22) (anchor46 ord ho))
      rw [fee15_11_1_22] at hp
      exact hp.trans (by decide)
    · have hp := corner x ⟨15,13,1⟩ 31 1 12 hx (by exact ⟨(show x.b≤15 by omega),(show x.j≤13 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 31 ≤ 31) (anchor47 ord ho))
      rw [fee15_13_1_31] at hp
      exact hp.trans (by decide)

end Height2307Companion
end Pack_Z6970CompanionGroup16

section Pack_Z6970CompanionGroup17

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

namespace Height2307Companion
open K1_13 (Shape InBox)

theorem group17 (ord : ℕ → ℕ → ℕ) (cost : Shape → ℕ) (ho : Supports anchors 5 ord)
    (corner : Corners ord cost) : Within rule17 cost := by
  intro x hx hcap
  change x.b ≤ 12 ∧ x.j ≤ 13 ∧ x.t ≤ 1 at hcap
  obtain ⟨hB,hJ,hT⟩ := hcap
  obtain ⟨ha,hd,hc,he⟩ := (show legal x from hx)
  change 1 ≤ x.t at ha
  change 3*x.t ≤ x.j at hd
  change x.t ≤ x.b at hc
  change x.j ≤ 2*x.b+x.t at he
  change cost x ≤ 2865635836600980
  by_cases h_j8 : x.j ≤ 8
  · by_cases h_j5 : x.j ≤ 5
    · by_cases h_j4 : x.j ≤ 4
      · by_cases h_j3 : x.j ≤ 3
        · have hp := corner x ⟨12,3,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤12 by omega),(show x.j≤3 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
          rw [fee12_3_1_1] at hp
          exact hp.trans (by decide)
        · by_cases h_b7 : x.b ≤ 7
          · have hp := corner x ⟨7,4,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤7 by omega),(show x.j≤4 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
            rw [fee7_4_1_1] at hp
            exact hp.trans (by decide)
          · by_cases h_b10 : x.b ≤ 10
            · have hp := corner x ⟨10,4,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤10 by omega),(show x.j≤4 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
              rw [fee10_4_1_1] at hp
              exact hp.trans (by decide)
            · have hp := corner x ⟨12,4,1⟩ 2 11 4 hx (by exact ⟨(show x.b≤12 by omega),(show x.j≤4 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 2 ≤ 2) (anchor57 ord ho))
              rw [fee12_4_1_2] at hp
              exact hp.trans (by decide)
      · by_cases h_b7 : x.b ≤ 7
        · by_cases h_b4 : x.b ≤ 4
          · by_cases h_b3 : x.b ≤ 3
            · have hp := corner x ⟨3,5,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤3 by omega),(show x.j≤5 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
              rw [fee3_5_1_1] at hp
              exact hp.trans (by decide)
            · have hp := corner x ⟨4,5,1⟩ 2 4 5 hx (by exact ⟨(show x.b≤4 by omega),(show x.j≤5 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 2 ≤ 2) (anchor52 ord ho))
              rw [fee4_5_1_2] at hp
              exact hp.trans (by decide)
          · have hp := corner x ⟨7,5,1⟩ 2 4 5 hx (by exact ⟨(show x.b≤7 by omega),(show x.j≤5 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 2 ≤ 2) (anchor52 ord ho))
            rw [fee7_5_1_2] at hp
            exact hp.trans (by decide)
        · have hp := corner x ⟨12,5,1⟩ 3 5 5 hx (by exact ⟨(show x.b≤12 by omega),(show x.j≤5 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 3 ≤ 3) (anchor56 ord ho))
          rw [fee12_5_1_3] at hp
          exact hp.trans (by decide)
    · have hp := corner x ⟨12,8,1⟩ 9 3 6 hx (by exact ⟨(show x.b≤12 by omega),(show x.j≤8 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 9 ≤ 9) (anchor55 ord ho))
      rw [fee12_8_1_9] at hp
      exact hp.trans (by decide)
  · by_cases h_j11 : x.j ≤ 11
    · have hp := corner x ⟨12,11,1⟩ 18 1 8 hx (by exact ⟨(show x.b≤12 by omega),(show x.j≤11 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 18 ≤ 19) (anchor53 ord ho))
      rw [fee12_11_1_18] at hp
      exact hp.trans (by decide)
    · have hp := corner x ⟨12,13,1⟩ 27 1 10 hx (by exact ⟨(show x.b≤12 by omega),(show x.j≤13 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 27 ≤ 27) (anchor54 ord ho))
      rw [fee12_13_1_27] at hp
      exact hp.trans (by decide)

end Height2307Companion
end Pack_Z6970CompanionGroup17

section Pack_Z6970CompanionGroup18

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

namespace Height2307Companion
open K1_13 (Shape InBox)

theorem group18 (ord : ℕ → ℕ → ℕ) (cost : Shape → ℕ) (ho : Supports anchors 6 ord)
    (corner : Corners ord cost) : Within rule18 cost := by
  intro x hx hcap
  change x.b ≤ 9 ∧ x.j ≤ 13 ∧ x.t ≤ 1 at hcap
  obtain ⟨hB,hJ,hT⟩ := hcap
  obtain ⟨ha,hd,hc,he⟩ := (show legal x from hx)
  change 1 ≤ x.t at ha
  change 3*x.t ≤ x.j at hd
  change x.t ≤ x.b at hc
  change x.j ≤ 2*x.b+x.t at he
  change cost x ≤ 2865618541287163
  by_cases h_j8 : x.j ≤ 8
  · by_cases h_j5 : x.j ≤ 5
    · by_cases h_j4 : x.j ≤ 4
      · have hp := corner x ⟨9,4,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤9 by omega),(show x.j≤4 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
        rw [fee9_4_1_1] at hp
        exact hp.trans (by decide)
      · by_cases h_b5 : x.b ≤ 5
        · by_cases h_b3 : x.b ≤ 3
          · by_cases h_b2 : x.b ≤ 2
            · have hp := corner x ⟨2,5,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤2 by omega),(show x.j≤5 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
              rw [fee2_5_1_1] at hp
              exact hp.trans (by decide)
            · have hp := corner x ⟨3,5,1⟩ 2 3 5 hx (by exact ⟨(show x.b≤3 by omega),(show x.j≤5 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 2 ≤ 2) (anchor58 ord ho))
              rw [fee3_5_1_2] at hp
              exact hp.trans (by decide)
          · have hp := corner x ⟨5,5,1⟩ 2 3 5 hx (by exact ⟨(show x.b≤5 by omega),(show x.j≤5 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 2 ≤ 2) (anchor58 ord ho))
            rw [fee5_5_1_2] at hp
            exact hp.trans (by decide)
        · have hp := corner x ⟨9,5,1⟩ 2 3 5 hx (by exact ⟨(show x.b≤9 by omega),(show x.j≤5 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 2 ≤ 2) (anchor58 ord ho))
          rw [fee9_5_1_2] at hp
          exact hp.trans (by decide)
    · have hp := corner x ⟨9,8,1⟩ 7 1 6 hx (by exact ⟨(show x.b≤9 by omega),(show x.j≤8 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 7 ≤ 8) (anchor59 ord ho))
      rw [fee9_8_1_7] at hp
      exact hp.trans (by decide)
  · by_cases h_j11 : x.j ≤ 11
    · have hp := corner x ⟨9,11,1⟩ 16 1 8 hx (by exact ⟨(show x.b≤9 by omega),(show x.j≤11 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 16 ≤ 20) (anchor60 ord ho))
      rw [fee9_11_1_16] at hp
      exact hp.trans (by decide)
    · have hp := corner x ⟨9,13,1⟩ 27 1 10 hx (by exact ⟨(show x.b≤9 by omega),(show x.j≤13 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 27 ≤ 27) (anchor61 ord ho))
      rw [fee9_13_1_27] at hp
      exact hp.trans (by decide)

end Height2307Companion
end Pack_Z6970CompanionGroup18

section Pack_Z6970CompanionGroup19

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

namespace Height2307Companion
open K1_13 (Shape InBox)

theorem group19 (ord : ℕ → ℕ → ℕ) (cost : Shape → ℕ) (ho : Supports anchors 7 ord)
    (corner : Corners ord cost) : Within rule19 cost := by
  intro x hx hcap
  change x.b ≤ 8 ∧ x.j ≤ 13 ∧ x.t ≤ 1 at hcap
  obtain ⟨hB,hJ,hT⟩ := hcap
  obtain ⟨ha,hd,hc,he⟩ := (show legal x from hx)
  change 1 ≤ x.t at ha
  change 3*x.t ≤ x.j at hd
  change x.t ≤ x.b at hc
  change x.j ≤ 2*x.b+x.t at he
  change cost x ≤ 2167821865059093
  by_cases h_j8 : x.j ≤ 8
  · by_cases h_j5 : x.j ≤ 5
    · by_cases h_j4 : x.j ≤ 4
      · have hp := corner x ⟨8,4,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤8 by omega),(show x.j≤4 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
        rw [fee8_4_1_1] at hp
        exact hp.trans (by decide)
      · by_cases h_b5 : x.b ≤ 5
        · have hp := corner x ⟨5,5,1⟩ 2 2 5 hx (by exact ⟨(show x.b≤5 by omega),(show x.j≤5 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 2 ≤ 2) (anchor66 ord ho))
          rw [fee5_5_1_2] at hp
          exact hp.trans (by decide)
        · have hp := corner x ⟨8,5,1⟩ 3 3 5 hx (by exact ⟨(show x.b≤8 by omega),(show x.j≤5 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 3 ≤ 3) (anchor68 ord ho))
          rw [fee8_5_1_3] at hp
          exact hp.trans (by decide)
    · have hp := corner x ⟨8,8,1⟩ 8 1 6 hx (by exact ⟨(show x.b≤8 by omega),(show x.j≤8 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 8 ≤ 9) (anchor63 ord ho))
      rw [fee8_8_1_8] at hp
      exact hp.trans (by decide)
  · by_cases h_j11 : x.j ≤ 11
    · have hp := corner x ⟨8,11,1⟩ 22 1 9 hx (by exact ⟨(show x.b≤8 by omega),(show x.j≤11 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 22 ≤ 25) (anchor64 ord ho))
      rw [fee8_11_1_22] at hp
      exact hp.trans (by decide)
    · by_cases h_j12 : x.j ≤ 12
      · have hp := corner x ⟨8,12,1⟩ 28 1 10 hx (by exact ⟨(show x.b≤8 by omega),(show x.j≤12 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 28 ≤ 28) (anchor65 ord ho))
        rw [fee8_12_1_28] at hp
        exact hp.trans (by decide)
      · by_cases h_b7 : x.b ≤ 7
        · by_cases h_b6 : x.b ≤ 6
          · have hp := corner x ⟨6,13,1⟩ 36 2 13 hx (by exact ⟨(show x.b≤6 by omega),(show x.j≤13 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 36 ≤ 36) (anchor67 ord ho))
            rw [fee6_13_1_36] at hp
            exact hp.trans (by decide)
          · have hp := corner x ⟨7,13,1⟩ 37 7 13 hx (by exact ⟨(show x.b≤7 by omega),(show x.j≤13 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 37 ≤ 37) (anchor62 ord ho))
            rw [fee7_13_1_37] at hp
            exact hp.trans (by decide)
        · have hp := corner x ⟨8,13,1⟩ 37 7 13 hx (by exact ⟨(show x.b≤8 by omega),(show x.j≤13 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 37 ≤ 37) (anchor62 ord ho))
          rw [fee8_13_1_37] at hp
          exact hp.trans (by decide)

end Height2307Companion
end Pack_Z6970CompanionGroup19

section Pack_Z6970CompanionGroup20

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

namespace Height2307Companion
open K1_13 (Shape InBox)

theorem group20 (ord : ℕ → ℕ → ℕ) (cost : Shape → ℕ) (ho : Supports anchors 8 ord)
    (corner : Corners ord cost) : Within rule20 cost := by
  intro x hx hcap
  change x.b ≤ 5 ∧ x.j ≤ 11 ∧ x.t ≤ 1 at hcap
  obtain ⟨hB,hJ,hT⟩ := hcap
  obtain ⟨ha,hd,hc,he⟩ := (show legal x from hx)
  change 1 ≤ x.t at ha
  change 3*x.t ≤ x.j at hd
  change x.t ≤ x.b at hc
  change x.j ≤ 2*x.b+x.t at he
  change cost x ≤ 1430783657172211
  by_cases h_j7 : x.j ≤ 7
  · by_cases h_j5 : x.j ≤ 5
    · by_cases h_j4 : x.j ≤ 4
      · have hp := corner x ⟨5,4,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤5 by omega),(show x.j≤4 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
        rw [fee5_4_1_1] at hp
        exact hp.trans (by decide)
      · have hp := corner x ⟨5,5,1⟩ 3 2 5 hx (by exact ⟨(show x.b≤5 by omega),(show x.j≤5 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 3 ≤ 3) (anchor72 ord ho))
        rw [fee5_5_1_3] at hp
        exact hp.trans (by decide)
    · have hp := corner x ⟨5,7,1⟩ 8 1 6 hx (by exact ⟨(show x.b≤5 by omega),(show x.j≤7 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 8 ≤ 11) (anchor69 ord ho))
      rw [fee5_7_1_8] at hp
      exact hp.trans (by decide)
  · by_cases h_j9 : x.j ≤ 9
    · have hp := corner x ⟨5,9,1⟩ 18 1 8 hx (by exact ⟨(show x.b≤5 by omega),(show x.j≤9 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 18 ≤ 22) (anchor70 ord ho))
      rw [fee5_9_1_18] at hp
      exact hp.trans (by decide)
    · by_cases h_j10 : x.j ≤ 10
      · have hp := corner x ⟨5,10,1⟩ 25 1 9 hx (by exact ⟨(show x.b≤5 by omega),(show x.j≤10 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 25 ≤ 26) (anchor71 ord ho))
        rw [fee5_10_1_25] at hp
        exact hp.trans (by decide)
      · have hp := corner x ⟨5,11,1⟩ 33 4 11 hx (by exact ⟨(show x.b≤5 by omega),(show x.j≤11 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 33 ≤ 33) (anchor73 ord ho))
        rw [fee5_11_1_33] at hp
        exact hp.trans (by decide)

end Height2307Companion
end Pack_Z6970CompanionGroup20

section Pack_Z6970CompanionGroup21

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

namespace Height2307Companion
open K1_13 (Shape InBox)

theorem group21 (ord : ℕ → ℕ → ℕ) (cost : Shape → ℕ) (ho : Supports anchors 9 ord)
    (corner : Corners ord cost) : Within rule21 cost := by
  intro x hx hcap
  change x.b ≤ 2 ∧ x.j ≤ 5 ∧ x.t ≤ 1 at hcap
  obtain ⟨hB,hJ,hT⟩ := hcap
  obtain ⟨ha,hd,hc,he⟩ := (show legal x from hx)
  change 1 ≤ x.t at ha
  change 3*x.t ≤ x.j at hd
  change x.t ≤ x.b at hc
  change x.j ≤ 2*x.b+x.t at he
  change cost x ≤ 1005118269738545
  by_cases h_j4 : x.j ≤ 4
  · have hp := corner x ⟨2,4,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤2 by omega),(show x.j≤4 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
    rw [fee2_4_1_1] at hp
    exact hp.trans (by decide)
  · have hp := corner x ⟨2,5,1⟩ 3 1 5 hx (by exact ⟨(show x.b≤2 by omega),(show x.j≤5 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 3 ≤ 3) (anchor74 ord ho))
    rw [fee2_5_1_3] at hp
    exact hp.trans (by decide)

end Height2307Companion
end Pack_Z6970CompanionGroup21

section Pack_Z6970CompanionGroup22

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

namespace Height2307Companion
open K1_13 (Shape InBox)

theorem group22 (ord : ℕ → ℕ → ℕ) (cost : Shape → ℕ) (ho : Supports anchors 10 ord)
    (corner : Corners ord cost) : Within rule22 cost := by
  intro x hx hcap
  change x.b ≤ 9 ∧ x.j ≤ 12 ∧ x.t ≤ 1 at hcap
  obtain ⟨hB,hJ,hT⟩ := hcap
  obtain ⟨ha,hd,hc,he⟩ := (show legal x from hx)
  change 1 ≤ x.t at ha
  change 3*x.t ≤ x.j at hd
  change x.t ≤ x.b at hc
  change x.j ≤ 2*x.b+x.t at he
  change cost x ≤ 1668452430029632
  by_cases h_j7 : x.j ≤ 7
  · by_cases h_j5 : x.j ≤ 5
    · by_cases h_j4 : x.j ≤ 4
      · by_cases h_j3 : x.j ≤ 3
        · have hp := corner x ⟨9,3,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤9 by omega),(show x.j≤3 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
          rw [fee9_3_1_1] at hp
          exact hp.trans (by decide)
        · by_cases h_b5 : x.b ≤ 5
          · have hp := corner x ⟨5,4,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤5 by omega),(show x.j≤4 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
            rw [fee5_4_1_1] at hp
            exact hp.trans (by decide)
          · by_cases h_b7 : x.b ≤ 7
            · by_cases h_b6 : x.b ≤ 6
              · have hp := corner x ⟨6,4,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤6 by omega),(show x.j≤4 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
                rw [fee6_4_1_1] at hp
                exact hp.trans (by decide)
              · have hp := corner x ⟨7,4,1⟩ 2 7 4 hx (by exact ⟨(show x.b≤7 by omega),(show x.j≤4 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 2 ≤ 2) (anchor75 ord ho))
                rw [fee7_4_1_2] at hp
                exact hp.trans (by decide)
            · have hp := corner x ⟨9,4,1⟩ 2 7 4 hx (by exact ⟨(show x.b≤9 by omega),(show x.j≤4 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 2 ≤ 2) (anchor75 ord ho))
              rw [fee9_4_1_2] at hp
              exact hp.trans (by decide)
      · have hp := corner x ⟨9,5,1⟩ 4 1 5 hx (by exact ⟨(show x.b≤9 by omega),(show x.j≤5 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 4 ≤ 5) (anchor76 ord ho))
        rw [fee9_5_1_4] at hp
        exact hp.trans (by decide)
    · have hp := corner x ⟨9,7,1⟩ 9 1 6 hx (by exact ⟨(show x.b≤9 by omega),(show x.j≤7 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 9 ≤ 13) (anchor77 ord ho))
      rw [fee9_7_1_9] at hp
      exact hp.trans (by decide)
  · by_cases h_j10 : x.j ≤ 10
    · have hp := corner x ⟨9,10,1⟩ 21 1 8 hx (by exact ⟨(show x.b≤9 by omega),(show x.j≤10 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 21 ≤ 24) (anchor78 ord ho))
      rw [fee9_10_1_21] at hp
      exact hp.trans (by decide)
    · by_cases h_j11 : x.j ≤ 11
      · have hp := corner x ⟨9,11,1⟩ 28 1 9 hx (by exact ⟨(show x.b≤9 by omega),(show x.j≤11 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 28 ≤ 28) (anchor79 ord ho))
        rw [fee9_11_1_28] at hp
        exact hp.trans (by decide)
      · have hp := corner x ⟨9,12,1⟩ 37 6 12 hx (by exact ⟨(show x.b≤9 by omega),(show x.j≤12 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 37 ≤ 37) (anchor80 ord ho))
        rw [fee9_12_1_37] at hp
        exact hp.trans (by decide)

end Height2307Companion
end Pack_Z6970CompanionGroup22

section Pack_Z6970CompanionGroup23

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

namespace Height2307Companion
open K1_13 (Shape InBox)

theorem group23 (ord : ℕ → ℕ → ℕ) (cost : Shape → ℕ) (ho : Supports anchors 11 ord)
    (corner : Corners ord cost) : Within rule23 cost := by
  intro x hx hcap
  change x.b ≤ 6 ∧ x.j ≤ 12 ∧ x.t ≤ 1 at hcap
  obtain ⟨hB,hJ,hT⟩ := hcap
  obtain ⟨ha,hd,hc,he⟩ := (show legal x from hx)
  change 1 ≤ x.t at ha
  change 3*x.t ≤ x.j at hd
  change x.t ≤ x.b at hc
  change x.j ≤ 2*x.b+x.t at he
  change cost x ≤ 1668445592710835
  by_cases h_j7 : x.j ≤ 7
  · by_cases h_j5 : x.j ≤ 5
    · by_cases h_j4 : x.j ≤ 4
      · have hp := corner x ⟨6,4,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤6 by omega),(show x.j≤4 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
        rw [fee6_4_1_1] at hp
        exact hp.trans (by decide)
      · have hp := corner x ⟨6,5,1⟩ 3 2 5 hx (by exact ⟨(show x.b≤6 by omega),(show x.j≤5 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 3 ≤ 7) (anchor81 ord ho))
        rw [fee6_5_1_3] at hp
        exact hp.trans (by decide)
    · have hp := corner x ⟨6,7,1⟩ 7 2 5 hx (by exact ⟨(show x.b≤6 by omega),(show x.j≤7 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 7 ≤ 7) (anchor81 ord ho))
      rw [fee6_7_1_7] at hp
      exact hp.trans (by decide)
  · by_cases h_j10 : x.j ≤ 10
    · have hp := corner x ⟨6,10,1⟩ 21 1 8 hx (by exact ⟨(show x.b≤6 by omega),(show x.j≤10 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 21 ≤ 25) (anchor82 ord ho))
      rw [fee6_10_1_21] at hp
      exact hp.trans (by decide)
    · by_cases h_j11 : x.j ≤ 11
      · have hp := corner x ⟨6,11,1⟩ 28 1 9 hx (by exact ⟨(show x.b≤6 by omega),(show x.j≤11 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 28 ≤ 29) (anchor83 ord ho))
        rw [fee6_11_1_28] at hp
        exact hp.trans (by decide)
      · have hp := corner x ⟨6,12,1⟩ 37 2 12 hx (by exact ⟨(show x.b≤6 by omega),(show x.j≤12 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 37 ≤ 37) (anchor84 ord ho))
        rw [fee6_12_1_37] at hp
        exact hp.trans (by decide)

end Height2307Companion
end Pack_Z6970CompanionGroup23

section Pack_Z6970CompanionGroup24

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

namespace Height2307Companion
open K1_13 (Shape InBox)

theorem group24 (ord : ℕ → ℕ → ℕ) (cost : Shape → ℕ) (ho : Supports anchors 12 ord)
    (corner : Corners ord cost) : Within rule24 cost := by
  intro x hx hcap
  change x.b ≤ 2 ∧ x.j ≤ 5 ∧ x.t ≤ 1 at hcap
  obtain ⟨hB,hJ,hT⟩ := hcap
  obtain ⟨ha,hd,hc,he⟩ := (show legal x from hx)
  change 1 ≤ x.t at ha
  change 3*x.t ≤ x.j at hd
  change x.t ≤ x.b at hc
  change x.j ≤ 2*x.b+x.t at he
  change cost x ≤ 1005118269738545
  by_cases h_j4 : x.j ≤ 4
  · have hp := corner x ⟨2,4,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤2 by omega),(show x.j≤4 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
    rw [fee2_4_1_1] at hp
    exact hp.trans (by decide)
  · have hp := corner x ⟨2,5,1⟩ 3 1 5 hx (by exact ⟨(show x.b≤2 by omega),(show x.j≤5 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 3 ≤ 7) (anchor85 ord ho))
    rw [fee2_5_1_3] at hp
    exact hp.trans (by decide)

end Height2307Companion
end Pack_Z6970CompanionGroup24

section Pack_Z6970CompanionGroup25

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

namespace Height2307Companion
open K1_13 (Shape InBox)

theorem group25 (ord : ℕ → ℕ → ℕ) (cost : Shape → ℕ) (ho : Supports anchors 13 ord)
    (corner : Corners ord cost) : Within rule25 cost := by
  intro x hx hcap
  change x.b ≤ 6 ∧ x.j ≤ 12 ∧ x.t ≤ 1 at hcap
  obtain ⟨hB,hJ,hT⟩ := hcap
  obtain ⟨ha,hd,hc,he⟩ := (show legal x from hx)
  change 1 ≤ x.t at ha
  change 3*x.t ≤ x.j at hd
  change x.t ≤ x.b at hc
  change x.j ≤ 2*x.b+x.t at he
  change cost x ≤ 1589275447697825
  by_cases h_j7 : x.j ≤ 7
  · by_cases h_j5 : x.j ≤ 5
    · by_cases h_j4 : x.j ≤ 4
      · have hp := corner x ⟨6,4,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤6 by omega),(show x.j≤4 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
        rw [fee6_4_1_1] at hp
        exact hp.trans (by decide)
      · have hp := corner x ⟨6,5,1⟩ 3 1 5 hx (by exact ⟨(show x.b≤6 by omega),(show x.j≤5 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 3 ≤ 9) (anchor86 ord ho))
        rw [fee6_5_1_3] at hp
        exact hp.trans (by decide)
    · have hp := corner x ⟨6,7,1⟩ 7 1 5 hx (by exact ⟨(show x.b≤6 by omega),(show x.j≤7 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 7 ≤ 9) (anchor86 ord ho))
      rw [fee6_7_1_7] at hp
      exact hp.trans (by decide)
  · by_cases h_j10 : x.j ≤ 10
    · have hp := corner x ⟨6,10,1⟩ 22 1 7 hx (by exact ⟨(show x.b≤6 by omega),(show x.j≤10 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 22 ≤ 22) (anchor87 ord ho))
      rw [fee6_10_1_22] at hp
      exact hp.trans (by decide)
    · by_cases h_j11 : x.j ≤ 11
      · have hp := corner x ⟨6,11,1⟩ 30 1 9 hx (by exact ⟨(show x.b≤6 by omega),(show x.j≤11 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 30 ≤ 30) (anchor88 ord ho))
        rw [fee6_11_1_30] at hp
        exact hp.trans (by decide)
      · have hp := corner x ⟨6,12,1⟩ 39 3 12 hx (by exact ⟨(show x.b≤6 by omega),(show x.j≤12 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 39 ≤ 39) (anchor89 ord ho))
        rw [fee6_12_1_39] at hp
        exact hp.trans (by decide)

end Height2307Companion
end Pack_Z6970CompanionGroup25

section Pack_Z6970CompanionGroup26

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

namespace Height2307Companion
open K1_13 (Shape InBox)

theorem group26 (ord : ℕ → ℕ → ℕ) (cost : Shape → ℕ) (ho : Supports anchors 14 ord)
    (corner : Corners ord cost) : Within rule26 cost := by
  intro x hx hcap
  change x.b ≤ 2 ∧ x.j ≤ 5 ∧ x.t ≤ 1 at hcap
  obtain ⟨hB,hJ,hT⟩ := hcap
  obtain ⟨ha,hd,hc,he⟩ := (show legal x from hx)
  change 1 ≤ x.t at ha
  change 3*x.t ≤ x.j at hd
  change x.t ≤ x.b at hc
  change x.j ≤ 2*x.b+x.t at he
  change cost x ≤ 1005118269738545
  by_cases h_j4 : x.j ≤ 4
  · have hp := corner x ⟨2,4,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤2 by omega),(show x.j≤4 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
    rw [fee2_4_1_1] at hp
    exact hp.trans (by decide)
  · have hp := corner x ⟨2,5,1⟩ 3 1 5 hx (by exact ⟨(show x.b≤2 by omega),(show x.j≤5 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 3 ≤ 5) (anchor90 ord ho))
    rw [fee2_5_1_3] at hp
    exact hp.trans (by decide)

end Height2307Companion
end Pack_Z6970CompanionGroup26

section Pack_Z6970CompanionGroup27

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

namespace Height2307Companion
open K1_13 (Shape InBox)

theorem group27 (ord : ℕ → ℕ → ℕ) (cost : Shape → ℕ) (ho : Supports anchors 17 ord)
    (corner : Corners ord cost) : Within rule27 cost := by
  intro x hx hcap
  change x.b ≤ 1 ∧ x.j ≤ 3 ∧ x.t ≤ 1 at hcap
  obtain ⟨hB,hJ,hT⟩ := hcap
  obtain ⟨ha,hd,hc,he⟩ := (show legal x from hx)
  change 1 ≤ x.t at ha
  change 3*x.t ≤ x.j at hd
  change x.t ≤ x.b at hc
  change x.j ≤ 2*x.b+x.t at he
  change cost x ≤ 145518067411104
  have hp := corner x ⟨1,3,1⟩ 1 0 0 hx (by exact ⟨(show x.b≤1 by omega),(show x.j≤3 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (ho.1 0 0)
  rw [fee1_3_1_1] at hp
  exact hp.trans (by decide)

end Height2307Companion
end Pack_Z6970CompanionGroup27

section Pack_Z6970CompanionGroup28

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

namespace Height2307Companion
open K1_13 (Shape InBox)

theorem group28 (ord : ℕ → ℕ → ℕ) (cost : Shape → ℕ) (ho : Supports anchors 20 ord)
    (corner : Corners ord cost) : Within rule28 cost := by
  intro x hx hcap
  change x.b ≤ 4 ∧ x.j ≤ 9 ∧ x.t ≤ 1 at hcap
  obtain ⟨hB,hJ,hT⟩ := hcap
  obtain ⟨ha,hd,hc,he⟩ := (show legal x from hx)
  change 1 ≤ x.t at ha
  change 3*x.t ≤ x.j at hd
  change x.t ≤ x.b at hc
  change x.j ≤ 2*x.b+x.t at he
  change cost x ≤ 574383712170791
  by_cases h_j6 : x.j ≤ 6
  · by_cases h_j4 : x.j ≤ 4
    · have hp := corner x ⟨4,4,1⟩ 2 1 3 hx (by exact ⟨(show x.b≤4 by omega),(show x.j≤4 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 2 ≤ 8) (anchor91 ord ho))
      rw [fee4_4_1_2] at hp
      exact hp.trans (by decide)
    · have hp := corner x ⟨4,6,1⟩ 11 1 4 hx (by exact ⟨(show x.b≤4 by omega),(show x.j≤6 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 11 ≤ 20) (anchor92 ord ho))
      rw [fee4_6_1_11] at hp
      exact hp.trans (by decide)
  · by_cases h_j8 : x.j ≤ 8
    · have hp := corner x ⟨4,8,1⟩ 31 1 6 hx (by exact ⟨(show x.b≤4 by omega),(show x.j≤8 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 31 ≤ 35) (anchor93 ord ho))
      rw [fee4_8_1_31] at hp
      exact hp.trans (by decide)
    · have hp := corner x ⟨4,9,1⟩ 46 1 9 hx (by exact ⟨(show x.b≤4 by omega),(show x.j≤9 by omega),(show x.t≤1 by omega)⟩) (by decide) (by omega) (by omega) (by decide) (le_trans (by decide : 46 ≤ 46) (anchor94 ord ho))
      rw [fee4_9_1_46] at hp
      exact hp.trans (by decide)

end Height2307Companion
end Pack_Z6970CompanionGroup28

end Merged_Bundle6970_40f9df008f04cc7f

-- merged module Z6970CompanionFromPrices
section Merged_Z6970CompanionFromPrices

set_option Elab.async false
set_option autoImplicit false
namespace Height2307Companion
open K1_13 (Shape)
open scoped BigOperators

theorem sealed_rules (k : ℕ) (ord : ℕ → ℕ → ℕ) (price : Shape → ℕ)
    (ho : Supports anchors k ord) (hc : Corners ord price) {r : Rule} (hr : r ∈ rules)
    (same : k=r.band) : Within r price := by
  simp only [rules,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21 | h22 | h23 | h24 | h25 | h26 | h27 | h28
  · subst r
    subst k
    exact group0 ord price ho hc
  · subst r
    subst k
    exact group1 ord price ho hc
  · subst r
    subst k
    exact group2 ord price ho hc
  · subst r
    subst k
    exact group3 ord price ho hc
  · subst r
    subst k
    exact group4 ord price ho hc
  · subst r
    subst k
    exact group5 ord price ho hc
  · subst r
    subst k
    exact group6 ord price ho hc
  · subst r
    subst k
    exact group7 ord price ho hc
  · subst r
    subst k
    exact group8 ord price ho hc
  · subst r
    subst k
    exact group9 ord price ho hc
  · subst r
    subst k
    exact group10 ord price ho hc
  · subst r
    subst k
    exact group11 ord price ho hc
  · subst r
    subst k
    exact group12 ord price ho hc
  · subst r
    subst k
    exact group13 ord price ho hc
  · subst r
    subst k
    exact group14 ord price ho hc
  · subst r
    subst k
    exact group15 ord price ho hc
  · subst r
    subst k
    exact group16 ord price ho hc
  · subst r
    subst k
    exact group17 ord price ho hc
  · subst r
    subst k
    exact group18 ord price ho hc
  · subst r
    subst k
    exact group19 ord price ho hc
  · subst r
    subst k
    exact group20 ord price ho hc
  · subst r
    subst k
    exact group21 ord price ho hc
  · subst r
    subst k
    exact group22 ord price ho hc
  · subst r
    subst k
    exact group23 ord price ho hc
  · subst r
    subst k
    exact group24 ord price ho hc
  · subst r
    subst k
    exact group25 ord price ho hc
  · subst r
    subst k
    exact group26 ord price ho hc
  · subst r
    subst k
    exact group27 ord price ho hc
  · subst r
    subst k
    exact group28 ord price ho hc

theorem with_ordinary_prices {ι : Type*} {s : Finset ι} {a : ι → Shape} {cost : ι → ℕ}
    {k debt : ℕ} {r : Shape} (ord : ℕ → ℕ → ℕ) (price : Shape → ℕ)
    (ho : Supports anchors k ord) (hc : Corners ord price)
    (hbook : book k r = some debt) (ha : ∀ i ∈ s, legal (a i))
    (hb : (∑ i ∈ s, (a i).b) ≤ r.b) (hj : (∑ i ∈ s, (a i).j) ≤ r.j)
    (ht : (∑ i ∈ s, (a i).t) ≤ r.t) (fee : ∀ i ∈ s, cost i ≤ price (a i)) :
    (∑ i ∈ s, cost i) ≤ debt := by
  apply fromRules_sound hbook ha hb hj ht
  intro plan mem same i hi hcap
  exact (fee i hi).trans ((sealed_rules k ord price ho hc mem same) (a i) (ha i hi) hcap)
end Height2307Companion

end Merged_Z6970CompanionFromPrices

-- merged module Z6970CompanionOrdinary
section Merged_Z6970CompanionOrdinary

set_option autoImplicit false
set_option Elab.async false

namespace Height2307Companion
open K1_13 (Shape InBox)
open Low6969Prices (physicalPriceOld)

theorem old_antitone (x : Shape) {m n : ℕ} (hp : 0<m) (hm : m≤n) :
    physicalPriceOld x n ≤ physicalPriceOld x m := by
  unfold physicalPriceOld
  dsimp only
  exact Nat.add_le_add_right (Nat.add_le_add_right (K1_13_8.ceilDiv_anti _ hp hm) _) _

theorem ordinary_tile {x y : Shape} {l m : ℕ}
    (hi : InBox x y) (hx : 3*x.t ≤ x.j) (hy : 3*y.t ≤ y.j)
    (hp : 0<m) (hm : m≤l) :
    physicalPriceOld x l ≤ physicalPriceOld y m :=
  (old_antitone x hp hm).trans (Low6969Monotone.physical_mono hi hx hy m)

theorem physical_corners (ord : ℕ → ℕ → ℕ)
    (mono : ∀ {b j B J}, b ≤ B → j ≤ J → ord b j ≤ ord B J) :
    Corners ord (fun x => physicalPriceOld x (ord x.b x.j)) := by
  intro x y m b j hx hfit hy hb hj hp hm
  have h := ordinary_tile hfit hx.2.1 hy hp (hm.trans (mono hb hj))
  exact h

end Height2307Companion

end Merged_Z6970CompanionOrdinary

-- merged module Z6970CompanionInvoice
section Merged_Z6970CompanionInvoice

set_option autoImplicit false
set_option Elab.async false

namespace Height2307Companion
open K1_13 (Shape InBox)
open Low6969Prices (physicalPriceOld)
open Low6969RetainedCut (contractedPrice)

theorem contract_le_old (x floor : Shape) (l : ℕ) :
    contractedPrice x floor l 179 ≤ physicalPriceOld x l := by
  apply le_trans _ (Low6969Monotone.physicalPrice_le_old x l 179)
  dsimp only [contractedPrice]
  split <;> split <;> first | exact le_rfl | exact min_le_left _ _ | exact (min_le_left _ _).trans (min_le_left _ _)

end Height2307Companion

end Merged_Z6970CompanionInvoice

-- merged module Z6970CompanionSupport
section Merged_Z6970CompanionSupport

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

namespace Height2307Companion
open Height2307Orders (order lookup thresholds Threshold)

private theorem oneLookup (b j : ℕ) (rows : List Threshold) : 1 ≤ lookup b j rows := by
  induction rows with
  | nil => exact le_rfl
  | cons p rs ih => exact ih.trans (le_max_right _ _)

theorem monoLookup {a j b J : ℕ} (hab : a ≤ b) (hj : j ≤ J)
    (rows : List Threshold) : lookup a j rows ≤ lookup b J rows := by
  induction rows with
  | nil => exact le_rfl
  | cons p rs ih =>
    dsimp only [lookup]
    by_cases smaller : p.b ≤ a ∧ p.j ≤ j
    · have larger : p.b ≤ b ∧ p.j ≤ J := ⟨smaller.1.trans hab,smaller.2.trans hj⟩
      simp only [if_pos smaller,if_pos larger]
      exact max_le_max le_rfl ih
    · simp only [if_neg smaller]
      exact max_le ((oneLookup b J rs).trans (le_max_right _ _)) (ih.trans (le_max_right _ _))

private def bandOf (n : ℕ) : Fin 42 := ⟨n%42, Nat.mod_lt n (by decide)⟩

private theorem anchorPayments :
    anchors.all (fun p => decide (p.m ≤ order (bandOf p.k) p.b p.j)) = true := by
  decide +kernel

theorem supports_order (k : Fin 42) : Supports anchors k.val (order k) := by
  refine ⟨fun b j => oneLookup b j (thresholds k), ?_⟩
  intro p hp same
  have h := of_decide_eq_true ((List.all_eq_true.mp anchorPayments) p hp)
  have hk : bandOf p.k = k := by apply Fin.ext; change p.k%42=k.val; rw [same,Nat.mod_eq_of_lt k.isLt]
  rwa [hk] at h

end Height2307Companion

end Merged_Z6970CompanionSupport

-- merged module Z6970CompanionSound
section Merged_Z6970CompanionSound

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Height2307Companion
open K1_13 (Shape InBox)
open Height2307Orders (order lookup thresholds Threshold)
open Height2307Bands (Band start)
open Low6969RetainedCut (contractedPrice)
open scoped BigOperators

theorem book_sound : Height2307Allocation.Companion
    (fun k x => order k x.b x.j) (fun k r => book k.val r) := by
  intro k rest debt hbook n a cost partners valid fit paid
  apply with_ordinary_prices (order k) (fun x => Low6969Prices.physicalPriceOld x (order k x.b x.j))
    (supports_order k) (physical_corners _ (fun hb hj => monoLookup hb hj (thresholds k)))
    hbook _ fit.1 fit.2.1 fit.2.2 (fun i hi => (paid i hi).trans (contract_le_old _ _ _))
  intro i hi
  obtain ⟨⟨hT,hJ,hB⟩,hshape⟩ := valid i hi
  exact ⟨hT,hJ,by omega,hshape⟩

end Height2307Companion

end Merged_Z6970CompanionSound

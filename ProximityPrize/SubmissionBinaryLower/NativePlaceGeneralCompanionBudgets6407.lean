import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralCompanionPlaces6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralDegree6407
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ucP ucB
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 3200000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
private noncomputable def support (u:G):Finset L:=
 (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
private theorem uAPu (u:G) (A:Finset L) (h:support u⊆A):
  (∑ x∈A,ord x u)=spatialDegree u:=
 ujp _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)
private theorem nz (p:K[X]) (pn:p≠0):planeMap p≠0:=
 fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
theorem uCZ9 {D:ubN} (S:ubh D)
  (p0:S.P0≠0) (bn:D.gj 1≠0) (p q r:K[X]) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (R T:E) (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (cap: ∀ i,D.k i<=3):
  let J:=uCZX S p q
  let k:=spatialDegree (udG p q r)
  let U:=spatialDegree (ud5 S q r)
  let l:ℤ:=(D.n0+D.n1:ℕ)
  (-4*l<= k+J+U /\
   2*((ratModel (ext T)).denom.natDegree:ℤ)<=2*k+((D.gj 2).natDegree:ℤ)+6*l):=by
 let a:=ext (planeMap (D.gj 2))
 let k:=ext (udG p q r)
 let U:=ext (ud5 S q r)
 let J:=ext (ukS S p q)
 let t:=ext T
 let Jden:=(ratModel J).denom.roots.toFinset
 let Tden:=(ratModel t).denom.roots.toFinset
 have aN:=nz _ D.ucc
 have kN:=ukF S p q r p2 q2 r2
 have uN:=ukT S p0 q r q2 r2
 have place (x:L):=uAis S p0 bn p q r qn p2 q2 r2 R T Tn norm cap x
 constructor
 ·let A:=(Jden∪support k)∪support U
  have row (x:L) (_:x∈A):
    -4*ucY D x<= ord x k+((-ord x J).toNat:ℤ)+ord x U:=by
   have h:=(place x).1
   change -4*ucY D x<= ord x k+max 0 (-ord x J)+ord x U at h
   omega
  have res:=Finset.sum_le_sum row
  have jc:Jden⊆A:=Finset.subset_union_left.trans Finset.subset_union_left
  have kc:support k⊆A:=Finset.subset_union_right.trans Finset.subset_union_left
  rw[<-Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,<-Nat.cast_sum,
   uxK J A jc,uAPu k A kc,uAPu U A Finset.subset_union_right] at res
  have lo:=umP D A
  rw[uec jK _ kN,uec jK _ uN] at res
  change -4*((D.n0+D.n1:ℕ):ℤ)<= spatialDegree (udG p q r)+
   ((ratModel J).denom.natDegree:ℤ)+spatialDegree (ud5 S q r)
  omega
 ·let A:=(Tden∪support k)∪support a
  have row (x:L) (_:x∈A):
    2*((-ord x t).toNat:ℤ)<=2*ord x k+ord x a+6*ucY D x:=by
   have h:=(place x).2
   change 2*max 0 (-ord x t)<=2*ord x k+ord x a+6*ucY D x at h
   omega
  have res:=Finset.sum_le_sum row
  have tc:Tden⊆A:=Finset.subset_union_left.trans Finset.subset_union_left
  have kc:support k⊆A:=Finset.subset_union_right.trans Finset.subset_union_left
  rw[<-Finset.mul_sum,<-Nat.cast_sum,uxK t A tc,Finset.sum_add_distrib,
   Finset.sum_add_distrib,<-Finset.mul_sum,<-Finset.mul_sum,uAPu k A kc,
   uAPu a A Finset.subset_union_right] at res
  have lo:=umP D A
  rw[uec jK _ kN,uec jK _ aN,spatialDegree_algebraMap] at res
  change 2*((ratModel t).denom.natDegree:ℤ)<=
   2*spatialDegree (udG p q r)+((D.gj 2).natDegree:ℤ)+6*((D.n0+D.n1:ℕ):ℤ)
  omega
theorem uA9Z {D:ubN} (S:ubh D)
  (p0:S.P0≠0) (bn:D.gj 1≠0) (p q r:K[X]) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (R T:E) (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (cap: ∀ i,D.k i<=3):
  -2*spatialDegree T<=2*spatialDegree (udG p q r)+
   ((D.gj 2).natDegree:ℤ)+6*((D.n0+D.n1:ℕ):ℤ):=by
 have h:=(uCZ9 S p0 bn p q r qn p2 q2 r2 R T Tn norm cap).2
 rw[<-uec jK T Tn]
 change -2*(((ratModel (ext T)).num.natDegree:ℤ)-(ratModel (ext T)).denom.natDegree)<=_
 have n:0<=((ratModel (ext T)).num.natDegree:ℤ):=by positivity
 omega
theorem uA9a {D:ubN} (S:ubh D)
  (p0:S.P0≠0) (bn:D.gj 1≠0) (p q r:K[X]) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (R T:E) (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (cap: ∀ i,D.k i<=3):
  -spatialDegree T+4*(D.n3:ℤ)<= spatialDegree (udG p q r)+
   3*((D.n0+D.n1:ℕ):ℤ):=by
 let k:=ext (udG p q r)
 let t:=ext T
 let Tden:=(ratModel t).denom.roots.toFinset
 have kN:=ukF S p q r p2 q2 r2
 let A:=(Tden∪support k)∪uqV D
 have row (x:L) (_:x∈A):
   ((-ord x t).toNat:ℤ)+4*uk3 D x<= ord x k+3*ucY D x:=by
  have h:=u7t S p0 bn p q r qn p2 q2 r2 R T Tn norm cap x
  change max 0 (-ord x t)+4*uk3 D x<= ord x k+3*ucY D x at h
  omega
 have res:=Finset.sum_le_sum row
 have tc:Tden⊆A:=Finset.subset_union_left.trans Finset.subset_union_left
 have kc:support k⊆A:=Finset.subset_union_right.trans Finset.subset_union_left
 rw[Finset.sum_add_distrib,<-Nat.cast_sum,uxK t A tc,
  <-Finset.mul_sum,u8w D cap A Finset.subset_union_right,
  Finset.sum_add_distrib,<-Finset.mul_sum,uAPu k A kc] at res
 have lo:=umP D A
 rw[uec jK _ kN] at res
 rw[<-uec jK T Tn]
 change -(((ratModel t).num.natDegree:ℤ)-(ratModel t).denom.natDegree)+4*(D.n3:ℤ)<=_
 have n:0<=((ratModel t).num.natDegree:ℤ):=by positivity
 omega

import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralCompanionPlaces6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralDegree6407
set_option Elab.async false
set_option linter.all false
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
private theorem K3 (u:G) (A:Finset L) (h:support u⊆A):
  (∑ x∈A,ord x u)=Mb u:=
 ujp _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)
private theorem nz (p:K[X]) (pn:p≠0):KT p≠0:=
 fun z=>pn ((IsFractionRing.injective K[X] E) (by simpa [KT] using z))
theorem SRl {D:Mt} (S:Ra D)
  (p0:S.P0≠0) (bn:D.gj 1≠0) (p q r:K[X]) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (R T:E) (Tn:T≠0) (norm:(D.f1.map KT).eval (iV S)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4)
  (Kw:∀ i,D.k i<=3):
  let J:=SR5 S p q
  let k:=Mb (udG p q r)
  let U:=Mb (ud5 S q r)
  let l:ℤ:=(D.n0+D.n1:ℕ)
  (-4*l<=k+J+U/\
   2*((ratModel (ext T)).denom.natDegree:ℤ)<=2*k+((D.gj 2).natDegree:ℤ)+6*l):=by
 let a:=ext (KT (D.gj 2))
 let k:=ext (udG p q r)
 let U:=ext (ud5 S q r)
 let J:=ext (ukS S p q)
 let t:=ext T
 let K4:=(ratModel J).denom.roots.toFinset
 let K2:=(ratModel t).denom.roots.toFinset
 have aN:=nz _ D.ucc
 have kN:=ukF S p q r p2 q2 r2
 have uN:=ukT S p0 q r q2 r2
 have BbG (x:L):=Jpl S p0 bn p q r qn p2 q2 r2 R T Tn norm Kw x
 constructor
 .let A:=(K4∪support k)∪support U
  have row (x:L) (_:x∈A):
    -4*oM D x<=ord x k+((-ord x J).toNat:ℤ)+ord x U:=by
   have h:=(BbG x).1
   change -4*oM D x<=ord x k+max 0 (-ord x J)+ord x U at h
   omega
  have res:=Finset.sum_le_sum row
  have jc:K4⊆A:=Finset.subset_union_left.trans Finset.subset_union_left
  have kc:support k⊆A:=Finset.subset_union_right.trans Finset.subset_union_left
  rw[<-Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,<-Nat.cast_sum,
   uxK J A jc,K3 k A kc,K3 U A Finset.subset_union_right] at res
  have lo:=umP D A
  rw[uec jK _ kN,uec jK _ uN] at res
  change -4*((D.n0+D.n1:ℕ):ℤ)<=Mb (udG p q r)+
   ((ratModel J).denom.natDegree:ℤ)+Mb (ud5 S q r)
  omega
 .let A:=(K2∪support k)∪support a
  have row (x:L) (_:x∈A):
    2*((-ord x t).toNat:ℤ)<=2*ord x k+ord x a+6*oM D x:=by
   have h:=(BbG x).2
   change 2*max 0 (-ord x t)<=2*ord x k+ord x a+6*oM D x at h
   omega
  have res:=Finset.sum_le_sum row
  have tc:K2⊆A:=Finset.subset_union_left.trans Finset.subset_union_left
  have kc:support k⊆A:=Finset.subset_union_right.trans Finset.subset_union_left
  rw[<-Finset.mul_sum,<-Nat.cast_sum,uxK t A tc,Finset.sum_add_distrib,
   Finset.sum_add_distrib,<-Finset.mul_sum,<-Finset.mul_sum,K3 k A kc,
   K3 a A Finset.subset_union_right] at res
  have lo:=umP D A
  rw[uec jK _ kN,uec jK _ aN,AAJ] at res
  change 2*((ratModel t).denom.natDegree:ℤ)<=
   2*Mb (udG p q r)+((D.gj 2).natDegree:ℤ)+6*((D.n0+D.n1:ℕ):ℤ)
  omega
theorem Mr0 {D:Mt} (S:Ra D)
  (p0:S.P0≠0) (bn:D.gj 1≠0) (p q r:K[X]) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (R T:E) (Tn:T≠0) (norm:(D.f1.map KT).eval (iV S)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4)
  (Kw:∀ i,D.k i<=3):
  -2*Mb T<=2*Mb (udG p q r)+
   ((D.gj 2).natDegree:ℤ)+6*((D.n0+D.n1:ℕ):ℤ):=by
 have h:=(SRl S p0 bn p q r qn p2 q2 r2 R T Tn norm Kw).2
 rw[<-uec jK T Tn]
 change -2*(((ratModel (ext T)).num.natDegree:ℤ)-(ratModel (ext T)).denom.natDegree)<=_
 have n:0<=((ratModel (ext T)).num.natDegree:ℤ):=by positivity
 omega
theorem Mr1 {D:Mt} (S:Ra D)
  (p0:S.P0≠0) (bn:D.gj 1≠0) (p q r:K[X]) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (R T:E) (Tn:T≠0) (norm:(D.f1.map KT).eval (iV S)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4)
  (Kw:∀ i,D.k i<=3):
  -Mb T+4*(D.n3:ℤ)<=Mb (udG p q r)+
   3*((D.n0+D.n1:ℕ):ℤ):=by
 let k:=ext (udG p q r)
 let t:=ext T
 let K2:=(ratModel t).denom.roots.toFinset
 have kN:=ukF S p q r p2 q2 r2
 let A:=(K2∪support k)∪uqV D
 have row (x:L) (_:x∈A):
   ((-ord x t).toNat:ℤ)+4*uk3 D x<=ord x k+3*oM D x:=by
  have h:=u7t S p0 bn p q r qn p2 q2 r2 R T Tn norm Kw x
  change max 0 (-ord x t)+4*uk3 D x<=ord x k+3*oM D x at h
  omega
 have res:=Finset.sum_le_sum row
 have tc:K2⊆A:=Finset.subset_union_left.trans Finset.subset_union_left
 have kc:support k⊆A:=Finset.subset_union_right.trans Finset.subset_union_left
 rw[Finset.sum_add_distrib,<-Nat.cast_sum,uxK t A tc,
  <-Finset.mul_sum,u8w D Kw A Finset.subset_union_right,
  Finset.sum_add_distrib,<-Finset.mul_sum,K3 k A kc] at res
 have lo:=umP D A
 rw[uec jK _ kN] at res
 rw[<-uec jK T Tn]
 change -(((ratModel t).num.natDegree:ℤ)-(ratModel t).denom.natDegree)+4*(D.n3:ℤ)<=_
 have n:0<=((ratModel t).num.natDegree:ℤ):=by positivity
 omega

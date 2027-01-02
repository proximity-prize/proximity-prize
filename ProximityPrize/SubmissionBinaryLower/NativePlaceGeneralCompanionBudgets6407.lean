import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralCompanionPlaces6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralDegree6407
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl lY Hv Fl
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
private lemma drA(u:G)(A:Finset L)(h:support u⊆A):
  (∑ x∈A,ord x u)=jO u:=
 ujp _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)
private lemma nz(p:K[X])(a:p≠0):ji p≠0:=
 fun z=>a ((IsFractionRing.injective K[X] E) (by simpa [ji] using z))
lemma l4F{D:kA}(S:pX D)
  (p0:S.P0≠0)(u:D.gj 1≠0)(p q r:K[X])(y:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (j:q^2=(D.gj 2*D.gj 1).derivative)(m:r^2=(D.gj 1*D.gj 0).derivative)
  (R T:E)(o:T≠0)(norm:(D.f1.map ji).eval (Ec S)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (cap: ∀ i,D.k i<=3):
  let J:=l42 S p q
  let k:=jO (PE p q r)
  let U:=jO (Uy S q r)
  let l:ℤ:=(D.n0+D.n1:ℕ)
  (-4*l<=k+J+U /\
   2*((ratModel (ext T)).denom.natDegree:ℤ)<=2*k+((D.gj 2).natDegree:ℤ)+6*l):=by
 let a:=ext (ji (D.gj 2))
 let k:=ext (PE p q r)
 let U:=ext (Uy S q r)
 let J:=ext (ukS S p q)
 let t:=ext T
 let d:=(ratModel J).denom.roots.toFinset
 let e:=(ratModel t).denom.roots.toFinset
 have s:=nz _ D.GV
 have n:=ukF S p q r p2 j m
 have B:=ukT S p0 q r j m
 have b (x:L):=ft9 S p0 u p q r y p2 j m R T o norm cap x
 constructor
 ·let A:=(d∪support k)∪support U
  have f (x:L)(_:x∈A):
    -4*Fb D x<=ord x k+((-ord x J).toNat:ℤ)+ord x U:=by
   have h:=(b x).1
   change -4*Fb D x<=ord x k+max 0 (-ord x J)+ord x U at h
   omega
  have c:=Finset.sum_le_sum f
  have v:d⊆A:=Finset.subset_union_left.trans Finset.subset_union_left
  have g:support k⊆A:=Finset.subset_union_right.trans Finset.subset_union_left
  rw[<-Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,<-Nat.cast_sum,
   uxK J A v,drA k A g,drA U A Finset.subset_union_right] at c
  have w:=umP D A
  rw[uec jK _ n,uec jK _ B] at c
  change -4*((D.n0+D.n1:ℕ):ℤ)<=jO (PE p q r)+
   ((ratModel J).denom.natDegree:ℤ)+jO (Uy S q r)
  omega
 ·let A:=(e∪support k)∪support a
  have f (x:L)(_:x∈A):
    2*((-ord x t).toNat:ℤ)<=2*ord x k+ord x a+6*Fb D x:=by
   have h:=(b x).2
   change 2*max 0 (-ord x t)<=2*ord x k+ord x a+6*Fb D x at h
   omega
  have c:=Finset.sum_le_sum f
  have z:e⊆A:=Finset.subset_union_left.trans Finset.subset_union_left
  have g:support k⊆A:=Finset.subset_union_right.trans Finset.subset_union_left
  rw[<-Finset.mul_sum,<-Nat.cast_sum,uxK t A z,Finset.sum_add_distrib,
   Finset.sum_add_distrib,<-Finset.mul_sum,<-Finset.mul_sum,drA k A g,
   drA a A Finset.subset_union_right] at c
  have w:=umP D A
  rw[uec jK _ n,uec jK _ s,spatialDegree_algebraMap] at c
  change 2*((ratModel t).denom.natDegree:ℤ)<=
   2*jO (PE p q r)+((D.gj 2).natDegree:ℤ)+6*((D.n0+D.n1:ℕ):ℤ)
  omega
lemma hBS{D:kA}(S:pX D)
  (p0:S.P0≠0)(b:D.gj 1≠0)(p q r:K[X])(d:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (c:q^2=(D.gj 2*D.gj 1).derivative)(e:r^2=(D.gj 1*D.gj 0).derivative)
  (R T:E)(a:T≠0)(norm:(D.f1.map ji).eval (Ec S)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (cap: ∀ i,D.k i<=3):
  -2*jO T<=2*jO (PE p q r)+
   ((D.gj 2).natDegree:ℤ)+6*((D.n0+D.n1:ℕ):ℤ):=by
 have h:=(l4F S p0 b p q r d p2 c e R T a norm cap).2
 rw[<-uec jK T a]
 change -2*(((ratModel (ext T)).num.natDegree:ℤ)-(ratModel (ext T)).denom.natDegree)<=_
 have n:0<=((ratModel (ext T)).num.natDegree:ℤ):=by positivity
 omega
lemma hBT{D:kA}(S:pX D)
  (p0:S.P0≠0)(g:D.gj 1≠0)(p q r:K[X])(m:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (e:q^2=(D.gj 2*D.gj 1).derivative)(f:r^2=(D.gj 1*D.gj 0).derivative)
  (R T:E)(d:T≠0)(norm:(D.f1.map ji).eval (Ec S)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (cap: ∀ i,D.k i<=3):
  -jO T+4*(D.n3:ℤ)<=jO (PE p q r)+
   3*((D.n0+D.n1:ℕ):ℤ):=by
 let k:=ext (PE p q r)
 let t:=ext T
 let a:=(ratModel t).denom.roots.toFinset
 have j:=ukF S p q r p2 e f
 let A:=(a∪support k)∪uqV D
 have c (x:L)(_:x∈A):
   ((-ord x t).toNat:ℤ)+4*uk3 D x<=ord x k+3*Fb D x:=by
  have h:=u7t S p0 g p q r m p2 e f R T d norm cap x
  change max 0 (-ord x t)+4*uk3 D x<=ord x k+3*Fb D x at h
  omega
 have b:=Finset.sum_le_sum c
 have o:a⊆A:=Finset.subset_union_left.trans Finset.subset_union_left
 have l:support k⊆A:=Finset.subset_union_right.trans Finset.subset_union_left
 rw[Finset.sum_add_distrib,<-Nat.cast_sum,uxK t A o,
  <-Finset.mul_sum,u8w D cap A Finset.subset_union_right,
  Finset.sum_add_distrib,<-Finset.mul_sum,drA k A l] at b
 have s:=umP D A
 rw[uec jK _ j] at b
 rw[<-uec jK T d]
 change -(((ratModel t).num.natDegree:ℤ)-(ratModel t).denom.natDegree)+4*(D.n3:ℤ)<=_
 have n:0<=((ratModel t).num.natDegree:ℤ):=by positivity
 omega

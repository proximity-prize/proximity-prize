import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralCompanionPlaces6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralDegree6407
set_option Elab.async false
set_option linter.all false
noncomputable section
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open Polynomial ubl ubY ubY.ubN
open uu7 ucP ucB
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 7400
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation (priority := high) "X" => Polynomial.X
private noncomputable def uAHL (u:FractionRing L[X]):Finset L:=
 (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
private theorem uAkH (u:FractionRing L[X]) (A:Finset L) (h:uAHL u⊆A):
  (∑ x∈A,ord x u)=spatialDegree u:=
 ujp _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)
private theorem nz (p:K[X]) (pn:p≠0):planeMap p≠0:=
 fun e=> pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using e))
theorem uCZ4 {D:ubN} (S:ubh D)
  (p0:S.P0≠0) (bn:D.gj 1≠0) (p q r:K[X]) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (R T:E) (norm:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (Ds:umN D q≠0) (cap: ∀ i,D.k i<=3)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<527182):
  1048576+4*(D.n3:ℤ)+spatialDegree (rationalOdd (udN D))<=
   spatialDegree (planeMap q*ud5 S q r)+
    spatialDegree (umN D q)+4*((D.n0+D.n1:ℕ):ℤ):=by
 let f:=umN D q
 let u:=ud5 S q r
 let w:=f*u
 let g:=ext w
 have un:u≠0:=ukT S p0 q r q2 r2
 have wn:w≠0:=mul_ne_zero Ds un
 have On:rationalOdd (udN D)≠0:=
  fun z=> Ds (by unfold umN;rw[z,mul_zero,umm])
 let A:=uAHL g ∪ uqV D
 have row (x:L) (_:x∈A):
   4*uk3 D x<=ord x g+4*ucY D x:=by
  have nn:0<= ucY D x:=by
   unfold ucY
   split<;>omega
  unfold uk3
  by_cases hx:x∈uqV D
  ·rw[if_pos hx]
   obtain ⟨i,hi,ix'⟩:=Finset.mem_map.mp hx
   have hk:D.k i=3:=(Finset.mem_filter.mp hi).2
   have ix:x=jK (BinaryIRSProfile.domain i):=ix'.symm
   have h:=uCaB S p0 bn p q r qn p2 q2 r2 R T norm Ds i hk x ix
   change 4<= ord x g at h
   omega
  ·rw[if_neg hx]
   have h:=uCaA S p0 bn p q r qn p2 q2 r2 R T norm Ds cap x
   change -4*ucY D x<= ord x g at h
   omega
 have res:=Finset.sum_le_sum row
 rw[<- Finset.mul_sum,u8w D cap A Finset.subset_union_right,
  Finset.sum_add_distrib,<-Finset.mul_sum,uAkH g A Finset.subset_union_left] at res
 have lo:=umP D A
 rw[uec jK _ wn] at res
 have deg:4*(D.n3:ℤ)<= spatialDegree w+4*((D.n0+D.n1:ℕ):ℤ):=by omega
 have qDegree:=utm bn q qn q2 width On
 rw[show spatialDegree w=spatialDegree f+spatialDegree u from uc8 Ds un] at deg
 change 1048576+4*(D.n3:ℤ)+spatialDegree (rationalOdd (udN D))<=
  spatialDegree (planeMap q*u)+spatialDegree f+4*((D.n0+D.n1:ℕ):ℤ)
 rw[uc8 (nz _ qn) un,spatialDegree_algebraMap]
 omega
end
section
open ubY ubY.ubh ubY.ubN uea
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
set_option maxRecDepth 3400
set_option maxHeartbeats 1000000
local notation "I" => BinaryIRSProfile.Index

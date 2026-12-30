import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralCompanionPlaces6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralDegree6407
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open Polynomial ubl ubY ubY.Mt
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
private noncomputable def G3m (u:FractionRing L[X]):Finset L:=
 (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
private theorem Jqe (u:FractionRing L[X]) (A:Finset L) (h:G3m u⊆A):
  (∑ x∈A,ord x u)=Mb u:=
 ujp _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)
private theorem nz (p:K[X]) (pn:p≠0):KT p≠0:=
 fun e=>pn ((IsFractionRing.injective K[X] E) (by simpa [KT] using e))
theorem SRg {D:Mt} (S:Ra D)
  (p0:S.P0≠0) (bn:D.gj 1≠0) (p q r:K[X]) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (R T:E) (norm:(D.f1.map KT).eval (iV S)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4)
  (Ds:umN D q≠0) (Kw:∀ i,D.k i<=3)
  (width:D.Mg+1-5*wY+2*(D.n0+D.n1)<531403):
  1048576+4*(D.n3:ℤ)+Mb (ABB (udN D))<=
   Mb (KT q*ud5 S q r)+
    Mb (umN D q)+4*((D.n0+D.n1:ℕ):ℤ):=by
 let f:=umN D q
 let u:=ud5 S q r
 let w:=f*u
 let g:=ext w
 have un:u≠0:=ukT S p0 q r q2 r2
 have wn:w≠0:=mul_ne_zero Ds un
 have On:ABB (udN D)≠0:=
  fun z=>Ds (by unfold umN;rw[z,mul_zero,umm])
 let A:=G3m g ∪ uqV D
 have row (x:L) (_:x∈A):
   4*uk3 D x<=ord x g+4*oM D x:=by
  have nn:0<=oM D x:=by
   unfold oM
   split<;>omega
  unfold uk3
  by_cases hx:x∈uqV D
  .rw[if_pos hx]
   obtain ⟨i,hi,ix'⟩:=Finset.mem_map.mp hx
   have hk:D.k i=3:=(Finset.mem_filter.mp hi).2
   have ix:x=jK (BinaryIRSProfile.domain i):=ix'.symm
   have h:=SSc S p0 bn p q r qn p2 q2 r2 R T norm Ds i hk x ix
   change 4<=ord x g at h
   omega
  .rw[if_neg hx]
   have h:=SSb S p0 bn p q r qn p2 q2 r2 R T norm Ds Kw x
   change -4*oM D x<=ord x g at h
   omega
 have res:=Finset.sum_le_sum row
 rw[<-Finset.mul_sum,u8w D Kw A Finset.subset_union_right,
  Finset.sum_add_distrib,<-Finset.mul_sum,Jqe g A Finset.subset_union_left] at res
 have lo:=umP D A
 rw[uec jK _ wn] at res
 have deg:4*(D.n3:ℤ)<=Mb w+4*((D.n0+D.n1:ℕ):ℤ):=by omega
 have Nc:=utm bn q qn q2 width On
 rw[show Mb w=Mb f+Mb u from uc8 Ds un] at deg
 change 1048576+4*(D.n3:ℤ)+Mb (ABB (udN D))<=
  Mb (KT q*u)+Mb f+4*((D.n0+D.n1:ℕ):ℤ)
 rw[uc8 (nz _ qn) un,AAJ]
 omega
end
section
open ubY ubY.Ra ubY.Mt uea
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
set_option maxRecDepth 3400
set_option maxHeartbeats 1000000
local notation "I" => BinaryIRSProfile.Index

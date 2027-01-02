import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralCompanionPlaces6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralDegree6407
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open Polynomial ubl lY lY.kA
open uu7 Hv Fl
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
local notation (priority:=high) "X" => Polynomial.X
private noncomputable def ekO (u:FractionRing L[X]):Finset L:=
 (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
private lemma hDi(u:FractionRing L[X])(A:Finset L)(h:ekO u⊆A):
  (∑ x∈A,ord x u)=jO u:=
 ujp _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)
private lemma nz(p:K[X])(a:p≠0):ji p≠0:=
 fun e=>a ((IsFractionRing.injective K[X] E) (by simpa [ji] using e))
lemma l4A{D:kA}(S:pX D)
  (p0:S.P0≠0)(j:D.gj 1≠0)(p q r:K[X])(e:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (d:q^2=(D.gj 2*D.gj 1).derivative)(n:r^2=(D.gj 1*D.gj 0).derivative)
  (R T:E)(norm:(D.f1.map ji).eval (Ec S)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (a:umN D q≠0)(cap: ∀ i,D.k i<=3)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<537681):
  1048576+4*(D.n3:ℤ)+jO (Hj (St D))<=
   jO (ji q*Uy S q r)+
    jO (umN D q)+4*((D.n0+D.n1:ℕ):ℤ):=by
 let f:=umN D q
 let u:=Uy S q r
 let w:=f*u
 let g:=ext w
 have s:u≠0:=ukT S p0 q r d n
 have B:w≠0:=mul_ne_zero a s
 have t:Hj (St D)≠0:=
  fun z=>a (by unfold umN;rw[z,mul_zero,umm])
 let A:=ekO g∪uqV D
 have o (x:L)(_:x∈A):
   4*uk3 D x<=ord x g+4*Fb D x:=by
  have G:0<=Fb D x:=by
   unfold Fb
   split<;>omega
  unfold uk3
  by_cases m:x∈uqV D
  ·rw[if_pos m]
   obtain⟨i,hi,ix'⟩:=Finset.mem_map.mp m
   have v:D.k i=3:=(Finset.mem_filter.mp hi).2
   have y:x=jK (BinaryIRSProfile.domain i):=ix'.symm
   have h:=l5E S p0 j p q r e p2 d n R T norm a i v x y
   change 4<=ord x g at h
   omega
  ·rw[if_neg m]
   have h:=l5D S p0 j p q r e p2 d n R T norm a cap x
   change -4*Fb D x<=ord x g at h
   omega
 have c:=Finset.sum_le_sum o
 rw[<- Finset.mul_sum,u8w D cap A Finset.subset_union_right,
  Finset.sum_add_distrib,<-Finset.mul_sum,hDi g A Finset.subset_union_left] at c
 have C:=umP D A
 rw[uec jK _ B] at c
 have l:4*(D.n3:ℤ)<=jO w+4*((D.n0+D.n1:ℕ):ℤ):=by omega
 have b:=utm j q e d width t
 rw[show jO w=jO f+jO u from EU a s] at l
 change 1048576+4*(D.n3:ℤ)+jO (Hj (St D))<=
  jO (ji q*u)+jO f+4*((D.n0+D.n1:ℕ):ℤ)
 rw[EU (nz _ e) s,spatialDegree_algebraMap]
 omega
end
section
open lY lY.pX lY.kA uea
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
set_option maxRecDepth 3400
set_option maxHeartbeats 1000000
local notation "I" => BinaryIRSProfile.Index

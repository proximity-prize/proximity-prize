import ProximityPrize.SubmissionBinaryLower.LowRidge74
import ProximityPrize.SubmissionBinaryLower.FlatSquare69
import ProximityPrize.SubmissionBinaryLower.SharpThin69
import ProximityPrize.SubmissionBinaryLower.TopBand70
import ProximityPrize.SubmissionBinaryLower.FourTight69
import ProximityPrize.SubmissionBinaryLower.CrossExtra65
import ProximityPrize.SubmissionBinaryLower.CrossEighth64
import ProximityPrize.SubmissionBinaryLower.CrossResidue64
import ProximityPrize.SubmissionBinaryLower.CrossLo63
import ProximityPrize.SubmissionBinaryLower.CrossMu63
import ProximityPrize.SubmissionBinaryLower.CrossPb63
import ProximityPrize.SubmissionBinaryLower.CrossNq63
import ProximityPrize.SubmissionBinaryLower.CrossNr63
import ProximityPrize.SubmissionBinaryLower.TightPolar51
import ProximityPrize.SubmissionBinaryLower.SquarePlaces6430
import ProximityPrize.SubmissionBinaryLower.SquarePure64
import ProximityPrize.SubmissionBinaryLower.NativeJetProtocol6407
import ProximityPrize.SubmissionBinaryLower.ThinTotal69
import ProximityPrize.SubmissionBinaryLower.EvenPayer61
set_option Elab.async false
set_option linter.all false
section
section
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.NonzeroFields
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl ubY uu7 ubQ
open ucP ucB ueD
set_option maxHeartbeats 1950000
set_option maxRecDepth 6400
local notation "Fld" => BinaryIRSProfile.Field
local notation "E" => FractionRing Fld[X]
local notation (priority := high) "X" => Polynomial.X
private theorem uABa (p:Fld[X]) (h:p≠0):planeMap p≠0:=
 fun e=> h ((IsFractionRing.injective Fld[X] E) (by simpa using e))
private theorem uA8N:Ndom≠0:=fun z=> by
 have h:=udu
 rw[z,natDegree_zero] at h
 omega
noncomputable def kval (p q r:Fld[X]):E:=
 ((planeMap p)^2+planeMap q*planeMap r)/(planeMap Ndom)^2
noncomputable def polarValue {D:ubN} (R:E) (scale:Fld):E:=
 planeMap (C scale)*(planeMap (D.gj 2))^2*R^4
theorem nonzero_k {D:ubN} (S:ubh D) (p q r:Fld[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative):kval p q r≠0:=by
 have Mn:=uABa _ uA8N
 have sat:(planeMap Ndom)^2*kval p q r=(planeMap p)^2+planeMap q*planeMap r:=by
  unfold kval
  field_simp
 have vol:=u4q S (planeMap p) (planeMap q) (planeMap r)
  (planeMap Ndom) (kval p q r)
  (by rw[← map_pow,p2]) (by rw[← map_pow,q2]) (by rw[← map_pow,r2]) sat
 have pn:=uABa _ (mt (uhb _).mp S.hp)
 have qn:=uABa _ (mt (uhb _).mp S.ut9)
 intro e
 exact (mul_ne_zero (pow_ne_zero 2 pn) qn) (by simpa [e] using vol.symm)
theorem uAtO {D:ubN} (S:ubh D) (p q r:Fld[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative):
  (S.Q2.natDegree:ℤ)=spatialDegree (kval p q r)+4194304-2*S.p.natDegree:=by
 have mn:=uABa _ uA8N
 have dn:=uABa _ (mt (uhb _).mp S.hp)
 have qn:=uABa _ (mt (uhb _).mp S.ut9)
 have kn:=nonzero_k S p q r p2 q2 r2
 have sat:(planeMap Ndom)^2*kval p q r=(planeMap p)^2+planeMap q*planeMap r:=by
  unfold kval
  field_simp
 have h:=u4q S (planeMap p) (planeMap q) (planeMap r)
  (planeMap Ndom) (kval p q r)
  (by rw[← map_pow,p2]) (by rw[← map_pow,q2]) (by rw[← map_pow,r2]) sat
 have degrees:=congrArg spatialDegree h
 rw[uc8 (pow_ne_zero 4 mn) (pow_ne_zero 2 kn),
  uc8 (pow_ne_zero 2 dn) qn,udA mn,udA kn,
  udA dn,spatialDegree_algebraMap,spatialDegree_algebraMap,spatialDegree_algebraMap,
  ujX S.p,ujX S.Q2,udu] at degrees
 push_cast at degrees
 omega
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.NonzeroFields
end
section
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.NonzeroFields
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl ubY uu7 ubQ
open ucP ucB
set_option maxHeartbeats 1950000
set_option maxRecDepth 8500
local notation "Fld" => BinaryIRSProfile.Field
local notation "E" => FractionRing Fld[X]
local notation (priority := high) "X" => Polynomial.X
structure Geometry {D:ubN} (S:ubh D) where
 p:Fld[X]
 q:Fld[X]
 r:Fld[X]
 R:E
 scale:Fld
 pSquare:p^2=(D.gj 2*D.gj 0).derivative
 qSquare:q^2=(D.gj 2*D.gj 1).derivative
 rSquare:r^2=(D.gj 1*D.gj 0).derivative
 qNonzero:q≠0
 RNonzero:R≠0
 scaleNonzero:scale≠0
 fourth:(planeMap q*planeValue S+planeMap p)^2 =
  (planeMap Ndom)^2*polarValue (D:=D) R scale
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.NonzeroFields
end
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ubY.ubN
open ucP ucB ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 7300
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] Ndom
private noncomputable def uAHL (u:FractionRing L[X]):Finset L:=
 (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
private theorem uAkH (u:FractionRing L[X]) (A:Finset L) (h:uAHL u⊆A):
  (∑ x∈A,ord x u)=spatialDegree u:=
 ujp _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)
private theorem nz (a:K[X]) (an:a≠0):planeMap a≠0:=
 fun z=> an ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private theorem mn₀:Ndom≠0:=fun z=> by
 have d:=udu
 rw[z,natDegree_zero] at d
 omega
private theorem mn:planeMap Ndom≠0:=nz _ mn₀
private theorem uDAq (t l a φ ρ k v:ℤ)
  (strict:1000*t+1360*l<332187001+1053*v) (v0:0≤ v) (l0:0≤ l) (aCap:a≤ t)
  (φMin:v-l≤φ) (kMin:4*v-2*l≤ k)
  (mass:4*v≤k+2*(a+2*ρ)+4*l) (res:a+4*ρ+4*k+2097152≤9*t-24)
  (degree:1048576+2*φ+2*ρ≤ k∨1048576+2*φ+2*ρ≤2*a+4*ρ):False:=by
 rcases degree with h|h<;>linarith
theorem uCaN {D:ubN}
  (bn:D.gj 1≠0) (cap: ∀ i,D.k i≤3) (O₀:rationalOdd (udN D)≠0):
  (D.n3:ℤ)-((D.n0+D.n1:ℕ):ℤ)≤ spatialDegree (rationalOdd (udN D)):=by
 let a:=ext (planeMap (D.gj 2))
 let b:=ext (planeMap (D.gj 1))
 let M:=ext (planeMap Ndom)
 let f:=ext (udN D)
 let O:=ext (rationalOdd (udN D))
 have an:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.ucc)
 have bn':b≠0:=(_root_.map_ne_zero ext).mpr (nz _ bn)
 have Mn':M≠0:=(_root_.map_ne_zero ext).mpr mn
 have On:O≠0:=(_root_.map_ne_zero ext).mpr O₀
 have fEq:f=a*b/M:=by
  dsimp only[f,a,b,M,udN]
  rw[map_div₀,map_mul,map_mul]
 have fd:rationalDerivative f=O^2:=by
  dsimp only[f,O]
  rw[uh8]
  exact map_pow ext _ _
 have fn:f≠0:=fEq.symm ▸ div_ne_zero (mul_ne_zero an bn') Mn'
 have fdn:rationalDerivative f≠0:=fd.symm ▸ pow_ne_zero _ On
 let A:=uAHL O ∪ uqV D
 have row (x:L) (_:x∈A):
   uk3 D x≤ord x O+ucY D x:=by
  have a0:0≤ ord x a:=by dsimp only[a];rw[ucj];positivity
  have b0:0≤ ord x b:=by dsimp only[b];rw[ucj];positivity
  have fdeg:ord x f=ord x a+ord x b-ord x M:=by
   rw[fEq,ord_div x (mul_ne_zero an bn') Mn',ord_mul x an bn']
  have contact (i:I) (ix:x=jK (BinaryIRSProfile.domain i)):
    ((2*D.k i-3:ℕ):ℤ)≤ ord x b:=by
   dsimp only[b]
   rw[ix,ucj,←eq_rootMultiplicity_map (jK).injective]
   have h:=(le_rootMultiplicity_iff bn).mpr (ujA.ul2 i)
   change 2*D.k i-3≤(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i) at h
   omega
  have nn:0≤ ucY D x:=by
   unfold ucY
   split<;>omega
  let m:=2*(uk3 D x-ucY D x)
  have h:m≤ord x f:=by
   unfold m uk3
   by_cases hx:x∈uqV D
   ·rw[if_pos hx]
    obtain ⟨i,hi,ix'⟩:=Finset.mem_map.mp hx
    have hk:D.k i=3:=(Finset.mem_filter.mp hi).2
    have ix:x=jK (BinaryIRSProfile.domain i):=ix'.symm
    have mo:ord x M=1:=ulo x ⟨i,ix⟩
    have u:=contact i ix
    omega
   rw[if_neg hx]
   by_cases site: ∃ i:I,x=jK (BinaryIRSProfile.domain i)
   ·obtain ⟨i,ix⟩:=site
    have mo:ord x M=1:=ulo x ⟨i,ix⟩
    by_cases hi:2≤ D.k i
    ·have u:=contact i ix
     omega
    ·have allow:ucY D x=1:=by
      unfold ucY
      apply if_pos
      exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,ix.symm⟩
     omega
   ·have mo:ord x M=0:=usX x site
    omega
  have hd:=usS x fn fdn m h
  rw[fd,ord_pow x On] at hd
  unfold m at hd
  change 2*(uk3 D x-ucY D x)-
    2*(uk3 D x-ucY D x)%2≤2*ord x O at hd
  omega
 have res:=Finset.sum_le_sum row
 rw[u8w D cap A Finset.subset_union_right,
  Finset.sum_add_distrib,uAkH O A Finset.subset_union_left] at res
 have lo:=umP D A
 rw[uec jK _ O₀] at res
 omega
theorem uCZ0 {D:ubN} (S:ubh D)
  (p q r:K[X]) (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative):
  4*(D.n3:ℤ)-2*((D.n0+D.n1:ℕ):ℤ)≤ spatialDegree (udG p q r):=by
 have h:=BetaKernel.Table.NonzeroFields.uAtO S p q r p2 q2 r2
 change (S.Q2.natDegree:ℤ)=spatialDegree (udG p q r)+4194304-2*S.p.natDegree at h
 have p:=D.n_sum_eq_N
 change D.n0+D.n1+D.n2+D.n3=2097152 at p
 have g:=S.uARA
 have s₂:=S.U_counts_ineqs.2.1
 have s₃:=S.U_counts_ineqs.2.2.1
 omega
theorem uA9h {D:ubN} (S:ubh D)
  (p q r:K[X]) (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative):
  -2*((D.n0+D.n1:ℕ):ℤ)≤ spatialDegree (udG p q r):=by
 have h:=BetaKernel.Table.NonzeroFields.uAtO S p q r p2 q2 r2
 change (S.Q2.natDegree:ℤ)=spatialDegree (udG p q r)+4194304-2*S.p.natDegree at h
 have p:=D.n_sum_eq_N
 change D.n0+D.n1+D.n2+D.n3=2097152 at p
 have g:=S.uARA
 have s₂:=S.U_counts_ineqs.2.1
 have s₃:=S.U_counts_ineqs.2.2.1
 omega
theorem uCaL {D:ubN} (S:ubh D)
  (bn:D.gj 1≠0) (p q r:K[X]) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (R:E) (norm:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4)
  (O_ne:rationalOdd (udN D)≠0)
  (cap: ∀ i,D.k i≤3) (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<525072)
  (gate:1000*((D.W_F:ℤ)-5242874)+1360*((D.n0+D.n1:ℕ):ℤ)<332187001+1053*(D.n3:ℤ)):False:=by
 let a:=planeMap (D.gj 2)
 let M:=planeMap Ndom
 let Q:=planeMap q
 let k:=udG p q r
 let O:=rationalOdd (udN D)
 let H:=(D.f1.map planeMap).eval (planeValue S)
 let u:=ud5 S q r
 let J:=ukS S p q
 let t:ℤ:=(D.W_F:ℤ)-5242874
 let l:ℤ:=(D.n0+D.n1:ℕ)
 have aN:a≠0:=nz _ D.ucc
 have Qn:Q≠0:=nz _ qn
 have kN:k≠0:=ukF S p q r p2 q2 r2
 have Hform:H=a*(M^3*R^4):=((div_eq_iff aN).mp norm).trans (mul_comm _ _)
 have det:(planeMap p)^2+Q*planeMap r=M^2*k:=by
  unfold M k udG
  rw[mul_comm ((planeMap Ndom)^2),div_mul_cancel₀ _ (pow_ne_zero _ mn)]
 have res:=uAVK S (planeMap p) Q (planeMap r) M k
  (by rw[←map_pow,p2]) (by unfold Q;rw[←map_pow,q2]) (by rw[←map_pow,r2]) det
 change planeMap D.ResY=H*M^8*k^4 at res
 have Rn:R≠0:=fun z=> nz _ D.ResY_ne_zero (by
  simp only[res,Hform,z,zero_pow (by decide:(4:ℕ)≠0),mul_zero,zero_mul])
 have result:planeMap D.ResY=a*M^11*R^4*k^4:=by rw[res,Hform];ring
 have dRes:=congrArg spatialDegree result
 rw[spatialDegree_algebraMap,
  uc8 (mul_ne_zero (mul_ne_zero aN (pow_ne_zero _ mn)) (pow_ne_zero _ Rn)) (pow_ne_zero _ kN),
  uc8 (mul_ne_zero aN (pow_ne_zero _ mn)) (pow_ne_zero _ Rn),
  uc8 aN (pow_ne_zero _ mn),udA mn,udA Rn,udA kN] at dRes
 change (D.ResY.natDegree:ℤ)=spatialDegree (planeMap (D.gj 2))+11*spatialDegree (planeMap Ndom)+
  4*spatialDegree R+4*spatialDegree k at dRes
 rw[spatialDegree_algebraMap,spatialDegree_algebraMap,udu] at dRes
 have rp:=D.uABI
 have wf:=D.hWF_lo
 change 5242875≤ D.W_F+1 at wf
 change D.ResY.natDegree≤9*D.W_F-26214375+5 at rp
 have resCap:((D.gj 2).natDegree:ℤ)+4*spatialDegree R+4*spatialDegree k+2097152≤9*t-24:=by
  unfold t
  omega
 have aB:=D.uh3 2
 change (D.gj 2).natDegree≤ D.W_F+1-5242875 at aB
 have aCap:((D.gj 2).natDegree:ℤ)≤ t:=by unfold t;omega
 have norm0:H/a=M^3*R^4+M^4*(0:E)^4:=by
  change (D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=_
  rw[norm,zero_pow (by decide:(4:ℕ)≠0),mul_zero,add_zero]
 obtain ⟨γ,g4,gl⟩:=u0r S p q p2 q2 R 0 norm0
 let g:=planeMap (C γ)
 have gn:g≠0:=nz _ (C_ne_zero.mpr (fun z=> ue4.2.1
  (by rw[←g4,z,zero_pow (by decide:(4:ℕ)≠0)])))
 have gl':J=a*(g*R)^2:=by
  unfold J ukS
  change (Q*planeValue S+planeMap p)/M=_
  rw[show Q*planeValue S+planeMap p=M*a*(g*R)^2 from gl]
  rw[mul_assoc M a,mul_comm M,mul_div_cancel_right₀ _ mn]
 have Jn:J≠0:=gl'.symm ▸ mul_ne_zero aN (pow_ne_zero _ (mul_ne_zero gn Rn))
 have degJ:spatialDegree J=((D.gj 2).natDegree:ℤ)+2*spatialDegree R:=by
  rw[gl',uc8 aN (pow_ne_zero _ (mul_ne_zero gn Rn)),udA (mul_ne_zero gn Rn),
   uc8 gn Rn]
  dsimp only[a,g]
  rw[spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C]
  norm_num
 have mass:4*(D.n3:ℤ)≤spatialDegree k+2*(((D.gj 2).natDegree:ℤ)+2*spatialDegree R)+4*l:=by
  rw[←degJ]
  exact uCaU S p q r bn qn p2 q2 r2 cap Jn
 have kMin:4*(D.n3:ℤ)-2*l≤ spatialDegree k:=uCZ0 S p q r p2 q2 r2
 have φMin:(D.n3:ℤ)-l≤ spatialDegree O:=uCaN bn cap O_ne
 have uq:=(u4w S p q r p2 q2 r2 R 0 norm0).1
 have uEq:u=O*R^2:=by
  unfold u ud5
  rw[add_comm (planeMap r),uq]
  change (M^2*(O*R^2+Q*(0:E)^2))/M^2=_
  rw[zero_pow (by decide:(2:ℕ)≠0),mul_zero,add_zero,mul_comm (M^2),
   mul_div_cancel_right₀ _ (pow_ne_zero _ mn)]
 have eqE:spatialDegree (Q*u)=1048576+2*spatialDegree O+2*spatialDegree R:=by
  rw[uEq,uc8 Qn (mul_ne_zero O_ne (pow_ne_zero _ Rn)),
   uc8 O_ne (pow_ne_zero _ Rn),udA Rn]
  dsimp only[Q]
  rw[spatialDegree_algebraMap,utm bn q qn q2 width O_ne]
  ring
 have Eu:Q*u ≠0:=by rw[uEq];exact mul_ne_zero Qn (mul_ne_zero O_ne (pow_ne_zero _ Rn))
 have rel:Q*u=k+planeMap (C (Ndom.coeff 1))*a^2*R^4:=
  utn S p q r p2 q2 r2 R 0 norm0
 have Ln:planeMap (C (Ndom.coeff 1))≠0:=nz _ (C_ne_zero.mpr ue4.2.1)
 have b:=ukm (rel ▸ Eu)
 rw[←rel,eqE,uc8 (mul_ne_zero Ln (pow_ne_zero _ aN)) (pow_ne_zero _ Rn),
  uc8 Ln (pow_ne_zero _ aN),udA aN,udA Rn] at b
 dsimp only[a] at b
 rw[spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C] at b
 have castb:1048576+2*spatialDegree O+2*spatialDegree R≤
   max (spatialDegree k) (2*((D.gj 2).natDegree:ℤ)+4*spatialDegree R):=by
  simpa only [Nat.cast_zero,Nat.cast_ofNat,zero_add] using b
 exact uDAq t l _ _ _ _ (D.n3:ℤ) gate (by positivity) (by unfold l;positivity) aCap
  φMin kMin mass resCap (le_max_iff.mp castb)
end ProximityPrize.SubmissionBinaryLower.ubQ
end
namespace ProximityPrize.SubmissionBinaryLower.uxZ
open Polynomial ubl ubY ubQ ucb
open ucB ucP ucZ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
section NativeGlobal311
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] Ndom
private theorem nz (p:K[X]) (pn:p≠0):planeMap p≠0:=
 fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private theorem Mn:planeMap Ndom≠0:=nz _ (fun z=> by
 have h:=udu
 rw[z,natDegree_zero] at h
 omega)
private noncomputable def support (u:G):Finset L:=
 (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
private theorem ujZ (u:E) (un:u≠0) (s:Finset L) (h:support (ext u)⊆s):
  (∑ x∈s,ord x (ext u))=spatialDegree u:=by
 rw[ujp _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)]
 exact uec jK u un
/-- In the square branch the determinant and the product of the
shifted quotient with q have even order at every geometric point.
This lets a point of odd leading order count twice in the sum. -/
private theorem uBAq {D:ubN} {s:ubh D} {p q r:K[X]}
  (d:NativeNonzeroSquareData s p q r)
  (kn:udG p q r≠0) (un:ud5 s q r≠0)
  (qn:planeMap q≠0) (x:L):
  (ord x (ext (udG p q r))+
    ord x (ext (ud5 s q r))+ord x (ext (planeMap q)))%2=0:=by
 have det:udG p q r=d.determinant^2:=by
  unfold udG
  rw[d.determinant_sq,mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ Mn)]
 have shift:ud5 s q r*planeMap q=(planeMap q*d.T)^2:=by
  unfold ud5
  rw[add_comm,d.centre]
  rw[show planeMap q*(planeMap Ndom)^2*d.T^2=planeMap q*d.T^2*(planeMap Ndom)^2 by ring,
    mul_div_cancel_right₀ _ (pow_ne_zero 2 Mn)]
  ring
 have h:=mul_ne_zero kn (mul_ne_zero un qn)
 have prod:udG p q r*(ud5 s q r*planeMap q)=
    (d.determinant*(planeMap q*d.T))^2:=by rw[det,shift,←mul_pow]
 have ne:ext (d.determinant*(planeMap q*d.T))≠0:=by
  apply (_root_.map_ne_zero ext).mpr
  intro eq
  rw[eq,zero_pow (by decide:(2:ℕ)≠0)] at prod
  exact h prod
 have eq:=congrArg (fun u:E=>ord x (ext u)) prod
 simp only[map_mul,map_pow] at eq
 rw[ord_mul x ((_root_.map_ne_zero ext).mpr kn)
      (mul_ne_zero ((_root_.map_ne_zero ext).mpr un) ((_root_.map_ne_zero ext).mpr qn)),
    ord_mul x ((_root_.map_ne_zero ext).mpr un) ((_root_.map_ne_zero ext).mpr qn)] at eq
 simp only[map_mul] at ne
 rw[ord_pow x ne] at eq
 omega
private theorem uCek (u c i a:ℤ)
  (hi:0≤ i) (hc:0≤ c) (par:u%2=0) (raw:5*c+a%2≤u+5*i):
  4*c+2*(a%2)≤u+6*i:=by omega

/-- At an exceptional double site each nonzero loss pays for a short leading
root. For zero loss the pole is maximal. If the leading order were two, the
derivative of the shifted product would have a pole, except for the boundary
case of a simple middle Wronskian. There the polar has impossible parity. -/
private theorem uCBB (x:L) {a M Q V P R:G}
  (an:a≠0) (mn:M≠0) (qn:Q≠0) (mo:ord x M=1)
  (ao:ord x a=2) (qo:1≤ord x Q)
  (pn:P=0∨1≤ord x P)
  (vn:V≠0) (vo:ord x V=1-2*ord x Q)
  (ad:rationalDerivative (a*V)=0∨0≤ord x (rationalDerivative (a*V)))
  (line:Q*V+P=M*(a*R^2)):False:=by
 have av:ord x (a*V)=3-2*ord x Q:=by rw[ord_mul x an vn];omega
 obtain ⟨nz',de⟩:=uq2 x (mul_ne_zero an vn) (by omega)
 have pos:=ad.resolve_left nz'
 have q1:ord x Q=1:=by omega
 have qv:ord x (Q*V)=0:=by rw[ord_mul x qn vn];omega
 have val:Q*V+P≠0 ∧ ord x (Q*V+P)=0:=by
  rcases pn with pz|p1
  ·rw[pz,add_zero];exact ⟨mul_ne_zero qn vn,qv⟩
  ·by_cases hp:P=0
   ·rw[hp,add_zero];exact ⟨mul_ne_zero qn vn,qv⟩
   obtain ⟨n,h⟩:=uiJ x (mul_ne_zero qn vn) hp (by omega)
   exact ⟨n,h.trans qv⟩
 rw[line] at val
 have rn:R≠0:=by
  intro eq
  apply val.1
  rw[eq,zero_pow (by decide:(2:ℕ)≠0),mul_zero,mul_zero]
 have zz:=val.2
 rw[ord_mul x mn (mul_ne_zero an (pow_ne_zero _ rn)),
    ord_mul x an (pow_ne_zero _ rn),ord_pow x rn] at zz
 omega

private theorem uCA9 (x:L) {a M Q V P R:G} {m K₀ U₀:ℤ}
  (an:a≠0) (mn:M≠0) (qn:Q≠0) (mo:ord x M=1)
  (ap:1≤ord x a) (aq:ord x a≤2*ord x Q)
  (pn:P=0∨1≤ord x P) (m0:0≤m) (mq:m≤2*ord x Q)
  (kc:2*((m+1)/2)≤K₀) (uc: -U₀≤max 0 (2*m-ord x Q))
  (deep:0<m→V≠0∧ord x V=1-m)
  (ad:rationalDerivative (a*V)=0∨0≤ord x (rationalDerivative (a*V)))
  (line:Q*V+P=M*(a*R^2))
  (odd:ord x a%2≤K₀+U₀+ord x Q)
  (par:(K₀+U₀+ord x Q)%2=0):
  4≤ord x a+2*(K₀+U₀+ord x Q):=by
 by_contra! bad
 have ao:ord x a=2:=by omega
 have me:m=2*ord x Q:=by omega
 obtain ⟨vn,vo⟩:=deep (by omega)
 exact uCBB x an mn qn mo ao (by omega) pn vn (by omega) ad line
private theorem uAuX {D:ubN} {s:ubh D} {p q r:K[X]}
  (d:NativeNonzeroSquareData s p q r) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p ^ 2=(D.gj 2*D.gj 0).derivative)
  (q2:q ^ 2=(D.gj 2*D.gj 1).derivative) (r2:r ^ 2=(D.gj 1*D.gj 0).derivative)
  (cap:∀ i,D.k i≤3)
  (primitive:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x:L)
  (j:I) (ix:x=jK (BinaryIRSProfile.domain j)) (hj:j∈ujU D):
  let k:=ext (udG p q r)
  let u:=ext (ud5 s q r)
  let Q:=ext (planeMap q)
  let a:=ext (planeMap (D.gj 2))
  4≤ord x a+2*(ord x k+ord x u+ord x Q+4*ucY D x-6*udQ D x) ∧
   (2≤(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain j) ∨
    2≤(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain j)):=by
 let a:=ext (planeMap (D.gj 2))
 let b:=ext (planeMap (D.gj 1))
 let M:=ext (planeMap Ndom)
 let v:=ext (planeValue s)
 let P₀:=ext (planeMap p)
 let Q₀:=ext (planeMap q)
 let B₀:=ext (planeMap r)
 let k:=ext (udG p q r)
 let u:=ext (ud5 s q r)
 let i₀:=ucY D x
 let c₀:=udQ D x
 have aN:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.ucc)
 have bN:b≠0:=(_root_.map_ne_zero ext).mpr (nz _ bn)
 have mN:M≠0:=(_root_.map_ne_zero ext).mpr Mn
 have qN:Q₀≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn)
 have kN:k≠0:=(_root_.map_ne_zero ext).mpr (ukF s p q r p2 q2 r2)
 have uN:u≠0:=(_root_.map_ne_zero ext).mpr (ukT s p0 q r q2 r2)
 let l:=ext (planeMap (C (Ndom.coeff 1)))
 have ln:l≠0:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr ue4.2.1))
 have lc:ord x l=0:=uiZ x _
 have ab:l*(a*b)=M*Q₀^2:=by
  simpa only [l,a,b,M,Q₀,map_mul,map_pow] using congrArg (fun z => ext (planeMap z)) d.q_square
 have abOrd:=congrArg (ord x) ab
 rw[ord_mul x ln (mul_ne_zero aN bN),lc,zero_add,ord_mul x aN bN,
  ord_mul x mN (pow_ne_zero 2 qN),ord_pow x qN] at abOrd
 change ord x a+ord x b=ord x M+2*ord x Q₀ at abOrd
 have cs:c₀=0∨c₀=1:=by unfold c₀ udQ; split<;>simp
 have det:M ^ 2*k=P₀ ^ 2+Q₀*B₀:=by
  have h:(planeMap Ndom) ^ 2*udG p q r=(planeMap p) ^ 2+planeMap q*planeMap r:=by
   unfold udG
   rw[mul_comm ((planeMap Ndom) ^ 2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only [M,k,P₀,Q₀,B₀,map_mul,map_pow,map_add] using congrArg ext h
 have quo:M ^ 2*u=B₀+Q₀*v ^ 2:=by
  have h:(planeMap Ndom) ^ 2*ud5 s q r=planeMap r+planeMap q*(planeValue s) ^ 2:=by
   unfold ud5
   rw[mul_comm ((planeMap Ndom) ^ 2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only [M,u,B₀,Q₀,v,map_mul,map_pow,map_add] using congrArg ext h
 have poll (p:K[X]):0≤ord x (ext (planeMap p)):=by rw[ucj]; positivity
 have a0:0≤ord x a:=poll _
 have b0:0≤ord x b:=poll _
 let shiftedV (y:K):=ext (planeValue s+planeMap (C y))
 let shiftedP (y:K):=ext (planeMap (p+q*C y))
 let shiftedR (y:K):=ext (planeMap (r+q*(C y) ^ 2))
 obtain ⟨two,root⟩:=(Finset.mem_filter.mp hj).2
 have hi:2≤D.k j:=two.ge
 have me:ord x M=1:=ulo x ⟨j,ix⟩
 have cr:=upg D j x ix
 have low:i₀=0:=by
  unfold i₀ ucY
  apply if_neg
  intro hx
  obtain ⟨i,mi,h⟩:=Finset.mem_map.mp hx
  change jK (BinaryIRSProfile.domain i)=x at h
  have ij:=BinaryIRSProfile.domain.injective ((jK).injective (h.trans ix))
  have bad:=(Finset.mem_filter.mp mi).2
  rw[ij] at bad; omega
 let y:=D.y j
 let yy:=ext (planeMap (C y))
 have vY:shiftedV y=v+yy:=by simp only[shiftedV,v,yy,map_add]
 have pY:shiftedP y=P₀+Q₀*yy:=by simp only[shiftedP,P₀,Q₀,yy,map_add,map_mul]
 have rY:shiftedR y=B₀+Q₀*yy ^ 2:=by simp only[shiftedR,B₀,Q₀,yy,map_add,map_mul,map_pow]
 obtain ⟨e₁,e₂,e₃⟩:=uuy Q₀ P₀ B₀ v yy
 have dY:M ^ 2*k=(shiftedP y) ^ 2+Q₀*shiftedR y:=by rw[pY,rY,e₂]; exact det
 have uY:M ^ 2*u=shiftedR y+Q₀*(shiftedV y) ^ 2:=by rw[vY,rY,e₃]; exact quo
 have credit:c₀=(if D.k j=3 then 1 else 0):=cr
 have c0:0 ≤ c₀:=by rw[credit]; split<;>omega
 have co:=uADj s j hi (cap j) (primitive j) bn p q r qn p2 q2 r2 x ix
 have co':(shiftedP y=0∨1+2*c₀≤ord x (shiftedP y))∧2*c₀≤ord x Q₀ ∧
   (shiftedR y=0∨2+2*c₀≤ord x (shiftedR y)) ∧
   (shiftedV y≠0 → ord x (shiftedV y)≤0 →
    (shiftedP y=0∨3+4*c₀≤2*ord x (shiftedP y)+ord x (shiftedV y)) ∧
    1+4*c₀≤2*ord x Q₀+ord x (shiftedV y) ∧
     (shiftedR y=0∨5+4*c₀≤2*ord x (shiftedR y)+ord x (shiftedV y))):=by
  rw[credit]; exact co
 obtain ⟨pC,qC,rC,mix⟩:=co'
 obtain ⟨m,m0,mC,kC,uC,_,_,deep⟩:=uADn (p:=shiftedP y) (q:=Q₀)
  (r:=shiftedR y) (V:=shiftedV y) (M:=M) (k:=k) (U:=u)
  x qN mN kN uN dY uY me c₀ c0 pC qC rC mix
 have b1:1≤ord x b:=by
  dsimp only[b]
  rw[ix,ucj,← eq_rootMultiplicity_map (jK).injective]
  have d:=(rootMultiplicity_pos bn).mpr (upT j hi)
  omega
 obtain ⟨ad,bd⟩:=u4x s j (cap j)
 have ad':rationalDerivative (a*shiftedV y)=0∨0≤ord x (rationalDerivative (a*shiftedV y)):=by
  dsimp only[a,shiftedV]
  rw[← map_mul,uh8,ix]
  exact uqD _ _ 0 (ad.imp_right ((Int.natCast_nonneg _).trans ·))
 let R:=ext (planeMap (C d.gamma)*d.R)
 have line:Q₀*shiftedV y+shiftedP y=M*(a*R^2):=by
  rw[vY,pY,e₁]
  have hl:=d.line
  rw[d.polar_eq] at hl
  simpa only [Q₀,v,P₀,M,a,R,map_mul,map_add,map_pow] using congrArg ext hl
 have ap:1≤ord x a:=by
  dsimp only[a]
  rw[ix,ucj,← eq_rootMultiplicity_map (jK).injective]
  have hh:=(rootMultiplicity_pos D.ucc).mpr (show (D.gj 2).IsRoot (BinaryIRSProfile.domain j) from root)
  omega
 have ze:c₀=0:=by rw[credit,two];decide
 have odd:= (uBOR d p0 bn qn p2 q2 r2 cap primitive x).2.1
 change 5*c₀+ord x a%2≤ord x k+ord x u+ord x Q₀+5*i₀ at odd
 have par:=uBAq d (ukF s p q r p2 q2 r2)
    (ukT s p0 q r q2 r2) (nz _ qn) x
 constructor
 case right =>
  have g:2≤ord x a∨2≤ord x b:=by omega
  dsimp only[a,b] at g
  rw[ix,ucj,ucj,← eq_rootMultiplicity_map (jK).injective,
    ← eq_rootMultiplicity_map (jK).injective] at g
  omega
 change 4≤ord x a+2*(ord x k+ord x u+ord x Q₀+4*i₀-6*c₀)
 simp only [low,ze,mul_zero,add_zero,zero_add,sub_zero] at odd pC mC kC ⊢
 exact uCA9 x aN mN qN me ap (by linarith only[b1,me,abOrd]) pC m0 mC kC uC deep ad' line odd par
def uBON (t n m v z exc:ℤ):Prop:=
 ∀ e₂ f₁:ℤ,0≤z→0≤e₂→e₂=exc→e₂+3*v≤279039→0≤f₁→e₂≤f₁→
 (2610*z+2008*(n+m+e₂)+668*v≤787748890+390*f₁ ∧
 1047986929300+995867*z≤4000000*t+6244350*n+2980436*m-3540346*v+137184*f₁-135987*e₂)
def BetaObjective (D:ubN):Prop:=
  uBON ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3
   (uby.denominator (D.gj 2)).natDegree (ujU D).card ∧ D.gj 1≠0 ∧
   ∀ j∈ujU D, 2≤(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain j) ∨
      2≤(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain j)
set_option maxHeartbeats 4000000 in
private theorem project (t k e l n m v z exc:ℤ) (hn:0≤ n) (hm:0≤ m) (hv:0≤ v)
  (hw:t+2*(n+m)<525072) (hz:z≤ t) (hl:l=n+m) (first:6*v≤ k+e+4*l)
  (pair:4*v+2*z≤k+e+6*l) (second:5*v+z≤ k+e+5*l) (upper:k+e≤4*t-1047000)
  (third:6*v≤ e+2*t+2*l) (odd:5*v+z≤ e+2*t+3*l) (noCross:1000000*t+2436490*n+1218181*m-1087331*v-67688*z<297500*1000000)
  (noLead:1000000*t+2490636*n+1245221*m-1108016*v-63613*z<299931*1000000)
  (noLow:1000000*t+2157363*n+1078506*m-1072975*v-131578*z<278887*1000000)
  (strong:4*exc≤t+2*(4*t-1047000+4*l-6*v))
  (cap:k+e≤6*t+2*l-2097152∨e≤2*t-1048576):
  uBON t n m v z exc:=by
 subst l
 intro e₂ f₁ sz nn same high nf cash
 subst e₂
 rcases cap with c|c <;> constructor <;> linarith
private theorem upper {D:ubN} (S:ubh D)
  (q r:K[X]) (qn:q≠0) (un:ud5 S q r≠0)
  (capr:(r.natDegree:ℤ)≤(D.W_F:ℤ)-5242874+3*wY-1)
  (capq:(q.natDegree:ℤ)≤(D.W_F:ℤ)-5242874)
  (epcap:max 0 (spatialDegree (planeValue S)-wY)≤1050140)
  (k l:ℤ) (kl: -2*l≤ k)
  (kcap:k+max 0 (spatialDegree (planeValue S)-wY)+5≤2*((D.W_F:ℤ)-5242874)):
  k+spatialDegree (planeMap q*ud5 S q r)≤4*((D.W_F:ℤ)-5242874)-1047000 ∧
  (k+spatialDegree (planeMap q*ud5 S q r)≤6*((D.W_F:ℤ)-5242874)+2*l-2097152 ∨
   spatialDegree (planeMap q*ud5 S q r)≤2*((D.W_F:ℤ)-5242874)-1048576):=by
 let v:=planeValue S
 let p:=planeMap r+planeMap q*v^2
 have pn:p≠0:=fun z=> un (by change p/(planeMap Ndom)^2=0;rw[z,zero_div])
 have de:spatialDegree (planeMap q*ud5 S q r)=
   (q.natDegree:ℤ)+spatialDegree p-4194304:=by
  rw[uc8 (nz _ qn) un,spatialDegree_algebraMap]
  change (q.natDegree:ℤ)+spatialDegree (p/(planeMap Ndom)^2)=_
  rw[ufz pn (pow_ne_zero _ Mn),udA Mn,spatialDegree_algebraMap,udu]
  norm_num
  ring
 rw[de]
 have nn:(wY:ℤ)=1048575:=by decide
 have hp:spatialDegree p≤ r.natDegree ∨
   spatialDegree p≤ q.natDegree+2*spatialDegree v:=by
  by_cases vn:v=0
  ·left
   unfold p
   rw[vn,zero_pow (by decide:(2:ℕ)≠0),mul_zero,add_zero,spatialDegree_algebraMap]
  ·have h:=ukm pn
   change spatialDegree p≤ max (spatialDegree (planeMap r)) (spatialDegree (planeMap q*v^2)) at h
   rw[spatialDegree_algebraMap,uc8 (nz _ qn) (pow_ne_zero _ vn),
    spatialDegree_algebraMap,udA vn] at h
   exact le_max_iff.mp h
 rcases hp with first|second
 ·have ep:=le_max_left (0:ℤ) (spatialDegree (planeValue S)-wY)
  refine ⟨?_,Or.inr ?_⟩<;>linarith only[kcap,first,capr,capq,nn,ep]
 ·have ep:=le_max_right (0:ℤ) (spatialDegree v-wY)
  change k+max 0 (spatialDegree v-wY)+5≤2*((D.W_F:ℤ)-5242874) at kcap
  change max 0 (spatialDegree v-wY)≤1050140 at epcap
  refine ⟨?_,Or.inl ?_⟩<;>linarith only[second,capq,kcap,ep,epcap,nn,kl]
theorem uCbi {D:ubN} {s:ubh D} {p q r:K[X]}
  (d:NativeNonzeroSquareData s p q r) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (cap: ∀ i,D.k i≤3)
  (zcap:(uby.denominator (D.gj 2)).natDegree≤D.W_F+1-5242875)
  (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<525072):
  ujH D∨BetaObjective D:=by
 let a:=planeMap (D.gj 2)
 let k:=udG p q r
 let u:=ud5 s q r
 let Q:=planeMap q
 let lead:=((D.gj 2).map jK).roots.toFinset
 let set:=(support (ext Q) ∪ (support (ext k) ∪ support (ext u))) ∪
   (support (ext a) ∪ (lead ∪ uil D))
 have kn:=ukF s p q r p2 q2 r2
 have un:=ukT s p0 q r q2 r2
 have cs:support (ext k) ∪ support (ext u) ⊆ set:=
  Finset.subset_union_right.trans Finset.subset_union_left
 have ks:=ujZ k kn set (Finset.subset_union_left.trans cs)
 have us:=ujZ u un set (Finset.subset_union_right.trans cs)
 have qs:=ujZ Q (nz _ qn) set (Finset.subset_union_left.trans Finset.subset_union_left)
 have co:lead ∪ uil D ⊆ set:=
  Finset.subset_union_right.trans Finset.subset_union_right
 have three:=uo9 D cap set (Finset.subset_union_right.trans co)
 have slots:=umP D set
 let z:ℤ:=(uby.denominator (D.gj 2)).natDegree
 let odd (x:L):=ord x (ext a)%2
 have osum:(∑ x∈set,odd x)=z:=by
  have h:=unq jK (D.gj 2) D.ucc set
   (Finset.subset_union_left.trans co)
  unfold z
  rw[h,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[odd,a]
  rw[ucj];omega
 have row (x:L):=uBOR d p0 bn qn p2 q2 r2 cap primitive x
 have pair (x:L):4*udQ D x+2*odd x≤
    ord x (ext k)+ord x (ext u)+ord x (ext Q)+6*ucY D x:=by
  exact uCek _ _ _ (ord x (ext a)) (by unfold ucY;split<;>decide)
    (by unfold udQ;split<;>decide) (uBAq d kn un (nz _ qn) x) (row x).2.1
 let exset:=(ujU D).map uh4
 have aroot (j:I) (hj:j∈ujU D):
    jK (BinaryIRSProfile.domain j)∈lead:=by
  apply Multiset.mem_toFinset.mpr
  exact (mem_roots ((Polynomial.map_ne_zero_iff (jK).injective).mpr D.ucc)).mpr (by
    change eval (jK (BinaryIRSProfile.domain j)) ((D.gj 2).map jK)=0
    rw[eval_map_apply,(Finset.mem_filter.mp hj).2.2,map_zero])
 have es:exset⊆set:=by
  intro x hx
  obtain ⟨j,hj,rfl⟩:=Finset.mem_map.mp hx
  exact co (Finset.mem_union_left _ (aroot j hj))
 have extra (x:L): (if x∈exset then (4:ℤ) else 0) ≤
    ord x (ext a)+2*(ord x (ext k)+ord x (ext u)+ord x (ext Q)+4*ucY D x-
      6*udQ D x):=by
  split
  next hx=>
   obtain ⟨j,hj,ix⟩:=Finset.mem_map.mp hx
   exact (uAuX d p0 bn qn p2 q2 r2 cap primitive x j ix.symm hj).1
  next =>
   have aa:0≤ord x (ext a):=by dsimp only[a];rw[ucj];positivity
   exact add_nonneg aa (mul_nonneg (by decide) (sub_nonneg.mpr (row x).1))
 have ax:=ujZ a (nz _ D.ucc) set
  (Finset.subset_union_left.trans Finset.subset_union_right)
 have mass:=Finset.sum_le_sum (s:=set) (fun x _=>extra x)
 rw[← Finset.sum_filter,show set.filter (fun x=> x∈exset)=exset from
   Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr es),Finset.sum_const,
   nsmul_eq_mul,show exset.card=(ujU D).card from Finset.card_map _] at mass
 simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,ax,ks,us,qs,three] at mass
 have enough (j:I) (hj:j∈ujU D):
    2≤(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain j) ∨
    2≤(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain j):=
  (uAuX d p0 bn qn p2 q2 r2 cap primitive _ j rfl hj).2
 have joint:=Finset.sum_le_sum (s:=set) (fun x _=>pair x)
 simp only[Finset.sum_add_distrib,←Finset.mul_sum,ks,us,qs,three,osum] at joint
 have h:=Finset.sum_le_sum (s:=set) (fun x _=> (row x).1)
 have h₂:=Finset.sum_le_sum (s:=set) (fun x _=> (row x).2.1)
 have h₃:=Finset.sum_le_sum (s:=set) (fun x _=> (row x).2.2.1)
 have h₄:=Finset.sum_le_sum (s:=set) (fun x _=> (row x).2.2.2)
 change (∑ x∈set,6*udQ D x) ≤
  ∑ x∈set,(ord x (ext k)+ord x (ext u)+ord x (ext Q)+4*ucY D x) at h
 change (∑ x∈set,(5*udQ D x+odd x)) ≤
  ∑ x∈set,(ord x (ext k)+ord x (ext u)+ord x (ext Q)+5*ucY D x) at h₂
 change (∑ x∈set,6*udQ D x) ≤
  ∑ x∈set,(ord x (ext u)+3*ord x (ext Q)+2*ucY D x) at h₃
 change (∑ x∈set,(5*udQ D x+odd x)) ≤
  ∑ x∈set,(ord x (ext u)+3*ord x (ext Q)+3*ucY D x) at h₄
 simp only[Finset.sum_add_distrib,←Finset.mul_sum,ks,us,qs,three,osum] at h h₂ h₃ h₄
 let t:=(D.W_F:ℤ)-5242874
 let l:ℤ:=(D.n0+D.n1:ℕ)
 let ε:=max 0 (spatialDegree (planeValue s)-wY)
 have w:(wY:ℤ)=1048575:=by decide
 have kc:spatialDegree k+ε+5≤2*t:=by
  have hk:=u4z s kn p2 q2 r2
  change spatialDegree k+ε+5≤2*((D.W_F:ℤ)+1-5242875) at hk
  unfold t;linarith only[hk]
 have ep:ε≤1050140:=by
  have hk: -2*((D.n0+D.n1:ℕ):ℤ)≤ spatialDegree k:=uA9h s p q r p2 q2 r2
  change D.W_F+1-5242875+2*(D.n0+D.n1)<525072 at width
  unfold t at kc
  clear * - kc hk width;omega
 have qc:(q.natDegree:ℤ)≤ t:=by
  have hq:=uCam bn qn d.q_square
  have ha:=D.uh3 2
  have hb:=D.uh3 1
  have lo:=D.hWF_lo
  change 5242875≤ D.W_F+1 at lo
  change (D.gj 2).natDegree≤ D.W_F+1-5242875 at ha
  change (D.gj 1).natDegree≤ D.W_F+1-3145725 at hb
  unfold t;clear * - hq ha hb lo;omega
 have hi:=upper s q r qn un (uAGm s r r2) qc ep
  (spatialDegree k) l (uA9h s p q r p2 q2 r2) kc
 have hu:spatialDegree k+(spatialDegree Q+spatialDegree u)≤4*t-1047000:=by
  rw[uc8 (nz _ qn) un] at hi;exact hi.1
 change (∑ x∈set,ucY D x)≤ l at slots
 rw[uc8 (nz _ qn) un] at hi
 have ql:spatialDegree Q≤t:=by unfold Q;rw[spatialDegree_algebraMap];exact qc
 have hz:z≤t:=by
  have lo:=D.hWF_lo
  change 5242875≤D.W_F+1 at lo
  unfold z t;clear * - zcap lo;omega
 by_cases matchCross:297500*1000000≤1000000*t+2436490*(D.n0:ℤ)+1218181*(D.n1:ℤ)-
   1087331*(D.n3:ℤ)-67688*z
 ·exact Or.inl (Or.inl matchCross)
 by_cases matchLead:299931*1000000≤1000000*t+2490636*(D.n0:ℤ)+1245221*(D.n1:ℤ)-1108016*(D.n3:ℤ)-63613*z
 ·exact Or.inl (Or.inr (Or.inl matchLead))
 by_cases matchLow:278887*1000000≤1000000*t+2157363*(D.n0:ℤ)+1078506*(D.n1:ℤ)-1072975*(D.n3:ℤ)-131578*z
 · left
   right;right;left
   exact le_trans matchLow (le_add_of_nonneg_right (by positivity))
 right
 have leadcap:spatialDegree a≤t:=by
  have ha:=D.uh3 2
  have lo:=D.hWF_lo
  change 5242875≤ D.W_F+1 at lo
  change (D.gj 2).natDegree≤ D.W_F+1-5242875 at ha
  unfold a t;rw[spatialDegree_algebraMap];omega
 have strong:4*((ujU D).card:ℤ)≤t+2*(4*t-1047000+4*l-6*D.n3):=by
  linarith only [mass,leadcap,slots,hu]
 refine ⟨?_,bn,enough⟩
 exact project t (spatialDegree k) (spatialDegree Q+spatialDegree u) l D.n0 D.n1 D.n3 z (ujU D).card
  (by positivity) (by positivity) (by positivity)
  (by unfold t;norm_num[wY] at width;omega) hz (by simp[l])
  (by linarith only[h,slots]) (by linarith only[joint,slots]) (by linarith only[h₂,slots]) hu (by linarith only[h₃,slots,ql]) (by linarith only[h₄,slots,ql]) (lt_of_not_ge matchCross) (lt_of_not_ge matchLead) (lt_of_not_ge matchLow) strong hi.2
end NativeGlobal311
end ProximityPrize.SubmissionBinaryLower.uxZ
section
namespace ProximityPrize.SubmissionBinaryLower.ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucZ ucK
open udD (G_val)
open ubY ubQ uby ujF
open udR ucF
open udj (three regular)
open ucg (count ueQ)
open ucu (exceptionalCount)
open ucB (planeMap planeValue)
section
open BetaKernel.NativeTypes
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
variable {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
variable {S:Finset K} {P:K→ K[X]} {Az:K→ Finset I} {z:K}
theorem uCh3 (hq:q=1∨q=2) (window:ResidualWindow f)
  (derivativeGate:ujF.DerivativeGate f)
  (sh69:1000*(f.WF-5242874)+1278*(2*count f.k 0+count f.k 1)≤316180000+1210*count f.k 3)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)≤525071)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)≤320561000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<80501)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (s:ubh d.D) (p0:s.P0=0)
  {p Q r:K[X]} (data:NativeFlatBetaData s p Q r) (G:PlaceInputs d.D p Q r)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree) (no:¬ufn.J60.other d.D):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i≤3:=d.orders ▸ low.orderCap i
 have counts:=ueQ d cap
 have width:d.D.W_F+1-5*wY+2*(d.D.n0+d.D.n1)<525072:=by
  rw[d.weight,counts.1,counts.2.1]
  norm_num[wY]
  omega
 have threeCount:(three f).card=count f.k 3:=rfl
 have triples:count f.k 3≤93013:=by clear * - threeCount ev;omega
 exact ufn.uBVA hq f window.lower (le_trans window.weightCap (by decide))
  (window.height.trans (Nat.mul_le_mul_right _ (by decide))) cap sh69 plane tight42 (by omega) derivativeGate (by omega)
  (by omega) (by omega) den red S P Az native gap d s p0
  (uA9X s G.middle width) data G stable no
end
section
open BetaKernel.NativeTypes
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
variable {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
variable {S:Finset K} {P:K→ K[X]} {Az:K→ Finset I} {z:K}
theorem uDAk {p:K[X]} {a:Finset I}
    (d:NativeAt f z p a):ucl.uo7 d.D=une.uo7 f:=by
 ext i
 simp only [ucl.uo7,une.uo7,Finset.mem_filter,d.orders,
    d.slopeFibre i,d.oddStable i 3 (Or.inl rfl),d.oddStable i 5 (Or.inr rfl),d.shift4Stable72 i]

theorem uCcb {p:K[X]} {a:Finset I}
    (d:NativeAt f z p a):ucl.u2S d.D=une.ones f:=by
 ext i
 rw[ucl.u2S,une.ones,Finset.mem_filter,Finset.mem_filter]
 simp only [Finset.mem_univ,true_and,d.orders,ne_eq,d.slopeFibre i,d.oddStable i 5 (.inr rfl)]
 by_cases na:ueK.exceptional f i
 ·simp [na]
 ·rw [d.slopeDegree71 i na]

theorem uChy (hq:q=1∨q=2) (window:ResidualWindow f)
  (gate:DerivativeGate f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)≤525071)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)≤320561000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<80501)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (clean:uqb.CubicJetsStable f z)
  (ready:uiU.Ready f S) (hzS:z∈S)
  (row:ujH d.D):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i≤3:=d.orders ▸ low.orderCap i
 have counts:=ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)≤ f.WF at w
 have upper:=window.weightCap
 have threeCount:(three f).card=count f.k 3:=rfl
 unfold DerivativeGate at gate
 unfold ujH at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable,← ucu.uss d] at row
 rcases uAFH hq window plane tight42 native gap cap den red with paid|saved
 ·exact paid
 rcases row with row | row | row | row | row | row | row | row | row | (row | row | row | row | row | row | row | row | row | row | row) | (row | row | row | row | row | row | row)
 ·have pass:=uAQU.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) saved row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   uAQU.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold uhT escapeReserve denominatorReserve
  omega
 ·have pass:=uAYU.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) saved row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   uAYU.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold uhT escapeReserve denominatorReserve
  omega
 ·have pass:=uAQX.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) saved row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   uAQX.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold uhT escapeReserve denominatorReserve
  omega
 ·have pass:=uAQb.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   uAQb.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold uhT escapeReserve denominatorReserve
  omega
 ·have pass:=uAQY.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   uAQY.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold uhT escapeReserve denominatorReserve
  omega
 ·have pass:=uAQZ.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   uAQZ.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold uhT escapeReserve denominatorReserve
  omega
 ·have pass:=uAYX.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   uAYX.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold uhT escapeReserve denominatorReserve
  omega
 ·have pass:=uAC1.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   uAC1.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold uhT escapeReserve denominatorReserve
  omega
 ·have pass:=uAQa.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   uAQa.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold uhT escapeReserve denominatorReserve
  omega
 ·have pass:=uACy.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   uACy.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold uhT escapeReserve denominatorReserve
  omega
 ·have pass:=uAC0.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   uAC0.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold uhT escapeReserve denominatorReserve
  omega
 ·have pass:=uAYW.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   uAYW.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold uhT escapeReserve denominatorReserve
  omega
 ·have pass:=uAQP.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) saved row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   uAQP.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold uhT escapeReserve denominatorReserve
  omega
 ·have pass:=uAQN.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) saved row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   uAQN.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold uhT escapeReserve denominatorReserve
  omega
 ·have pass:=uAQO.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   uAQO.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold uhT escapeReserve denominatorReserve
  omega
 ·have pass:=uAQM.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) saved row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   uAQM.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold uhT escapeReserve denominatorReserve
  omega
 ·have pass:=uAQL.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) saved row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   uAQL.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold uhT escapeReserve denominatorReserve
  omega
 ·have pass:=uAQe.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) saved row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   uAQe.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold uhT escapeReserve denominatorReserve
  omega
 ·have pass:=uAYb.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) saved row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   uAYb.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold uhT escapeReserve denominatorReserve
  omega
 ·have pass:=uAC2.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   uAC2.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold uhT escapeReserve denominatorReserve
  omega
 ·have pass:=uAYV.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) saved row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   uAYV.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold uhT escapeReserve denominatorReserve
  omega
 ·have pass:=uAYZ.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   uAYZ.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold uhT escapeReserve denominatorReserve
  omega
 ·rw[u52.uAGX d] at row
  have pass:=u52.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (udc f).card (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) (Int.natCast_nonneg _) (u52.uAmp f) row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   u52.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold uhT escapeReserve denominatorReserve
  omega
 ·rw[uAC4.uAGX d] at row
  have pass:=uAC4.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (udc f).card (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) (Int.natCast_nonneg _) (uAC4.uAmp f) row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   uAC4.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold uhT escapeReserve denominatorReserve
  omega
 ·rw[u52.uAGX d,uCcb d,uDAk d] at row
  rcases row with row | row
  ·obtain ⟨small,line73,room,cut⟩:=row
   have size:(une.extra f).card≤51000:=by
    rw[une.extra_card]
    have:=une.ones_count f
    omega
   obtain ⟨hE,gateE,hd,safe⟩:=ready
   have oc:((uiU.spots d.D).card:ℤ)≤hE.natDegree:=
     Int.ofNat_le.mpr (uiU.spot_max d (safe z hzS).1 (safe z hzS).2)
   have mm:(une.ones f).card≤51000:=by
     rw[une.extra_card] at size;clear * - size;omega
   have cap73:hE.natDegree+5242874≤f.WF:=by
    let aa:=uiU.cf f.F 1 4
    have an:aa≠0:=by
     unfold aa uiU.cf
     rw[←f.quartic,coeff_natDegree]
     apply leadingCoeff_ne_zero.mpr
     intro z73
     have qu:=f.quartic
     rw[z73,natDegree_zero] at qu
     exact (by decide : (0:ℕ) ≠ 4) qu
    have ht73:hE.natDegree≤aa.natDegree:=natDegree_le_of_dvd (gateE.all 4) an
    have bound:aa.natDegree+4*1048575+1048574≤f.WF:=
     (ug4 _ _ _).mp f.fw.le 1 4 aa.natDegree
       (by change aa.coeff _≠0;rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr an)
    omega
   have lineCost73:7296*(une.extra f).card+320*hE.natDegree≤450000000:=by
    rw[une.extra_card]
    have:=une.ones_count f
    omega
   have mcost:=lineCost73
   rw[une.extra_card] at mcost
   have pass:=une.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) den.natDegree (udc f).card (une.ones f).card (une.uo7 f).card hE.natDegree
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (by omega) (by omega) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by omega) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast mm) (by exact_mod_cast hd) (by omega)
    (by linarith only[room,oc]) (by linarith only[cut,oc])
   obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
    une.ugZ hq f window cap upper (by omega) den red S P Az native gap size hE gateE hd lineCost73 (fun z hz=>(safe z hz).1) pass
   refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
   unfold uhT escapeReserve denominatorReserve
   omega
  ·obtain ⟨small,line73,room,cut⟩:=row
   have size:(une.extra f).card≤51000:=by
    rw[une.extra_card]
    have:=une.ones_count f
    omega
   obtain ⟨hE,gateE,hd,safe⟩:=ready
   have oc:((uiU.spots d.D).card:ℤ)≤hE.natDegree:=
     Int.ofNat_le.mpr (uiU.spot_max d (safe z hzS).1 (safe z hzS).2)
   have mm:(une.ones f).card≤51000:=by
     rw[une.extra_card] at size;clear * - size;omega
   have cap73:hE.natDegree+5242874≤f.WF:=by
    let aa:=uiU.cf f.F 1 4
    have an:aa≠0:=by
     unfold aa uiU.cf
     rw[←f.quartic,coeff_natDegree]
     apply leadingCoeff_ne_zero.mpr
     intro z73
     have qu:=f.quartic
     rw[z73,natDegree_zero] at qu
     exact (by decide : (0:ℕ) ≠ 4) qu
    have ht73:hE.natDegree≤aa.natDegree:=natDegree_le_of_dvd (gateE.all 4) an
    have bound:aa.natDegree+4*1048575+1048574≤f.WF:=
     (ug4 _ _ _).mp f.fw.le 1 4 aa.natDegree
       (by change aa.coeff _≠0;rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr an)
    omega
   have lineCost73:7296*(une.extra f).card+600*hE.natDegree≤450000000:=by
    rw[une.extra_card]
    have:=une.ones_count f
    omega
   have mcost:=lineCost73
   rw[une.extra_card] at mcost
   have pass:=une.cross_pass75 q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) den.natDegree (udc f).card (une.ones f).card (une.uo7 f).card hE.natDegree
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (by omega) (by omega) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by omega) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast mm) (by exact_mod_cast hd) (by omega)
    (by linarith only[room,oc]) (by linarith only[cut,oc])
   obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
    une.ugZ75 hq f window cap upper (by omega) den red S P Az native gap size hE gateE hd lineCost73 (fun z hz=>(safe z hz).1) pass
   refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
   unfold uhT escapeReserve denominatorReserve
   omega
 ·rw[u52.uAGX d] at row
  obtain ⟨small,room,cut⟩:=row
  have pass:=u1U.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) den.natDegree (udc f).card
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by omega) (by omega) (Int.natCast_nonneg _) (by omega) (by linarith only[room]) (by linarith only[cut])
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   u1U.ugZ hq f window cap upper (by omega) den red S P Az native gap (by omega) pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold uhT escapeReserve denominatorReserve
  omega
 ·rcases row with row|ridge
  ·obtain ⟨room,cut⟩:=row
   have thin:=Finset.card_le_card (uu8.uoc f)
   rw[uu8.ud4] at thin
   have small:(udc f).card≤279038:=by omega
   have pass:=uu8.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) den.natDegree (udc f).card
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (by omega) (by omega) (Int.natCast_nonneg _) (by omega) (by omega) (by omega)
    (by have hroom:=room (by omega); linarith only[hroom]) (by linarith only[cut])
   obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
    uu8.ugZ hq f window cap upper (by omega) den red S P Az native gap small pass
   refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
   unfold uhT escapeReserve denominatorReserve
   omega
  have thin:=Finset.card_le_card (uu8.uoc f)
  rw[uu8.ud4] at thin
  have small:(udc f).card≤279038:=by omega
  have rr:=ridge (by omega)
  have pays:FamilyPayment u₀ u₁ q S P Az (5939900000000000000*q+2097152*(42*q)):=by
   by_cases hh:ucK.mixed q f.F≤37*q
   ·have pass:=ut2.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) den.natDegree (udc f).card
     (Int.natCast_nonneg _) (by have lo:=window.lower;omega) rr
    exact ut2.ugZ hq f window cap upper (by omega) den red S P Az native gap small hh pass
   obtain ⟨tw,nw,th,_⟩:=rr
   have l1:52000≤count f.k 1:=by omega
   have l3:count f.k 3≤970:=by omega
   exact uAnu.pay hq f window cap (by omega) (by omega) l1 l3 S P Az native
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=pays
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold uhT escapeReserve denominatorReserve
  omega
end
section
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
open ufn
open BetaKernel.NativeTypes in
private theorem uDdl {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
 {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az):
 (ujU d.D).card≤(umK f).card+(denominator (d.D.gj 2)).natDegree:=by
 let D:=d.D
 let L:=AlgebraicClosure K
 let g:=algebraMap K L
 let p:=(D.gj 2).map g
 let U:=ujU D
 let V:=U \ umK f
 let S:=V.map uh4
 have sub:S⊆p.roots.toFinset:=by
  intro x hx
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
  apply Multiset.mem_toFinset.mpr
  have nz:p≠0:=(Polynomial.map_ne_zero_iff g.injective).mpr D.ucc
  apply (mem_roots nz).mpr
  change eval (g (BinaryIRSProfile.domain i)) ((D.gj 2).map g)=0
  rw[eval_map_apply,(Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2.2,map_zero]
 have bound:S.card≤∑x∈S,p.rootMultiplicity x%2:=by
  rw[show S.card=(∑ _x∈S,(1:ℕ)) by simp]
  apply Finset.sum_le_sum
  intro x hx
  have pos:p.rootMultiplicity x>0:=by
   rw[←count_roots];exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (sub hx))
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
  have ht:=(Finset.mem_sdiff.mp hi).1
  have miss:=(Finset.mem_sdiff.mp hi).2
  have hole:¬2≤(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i):=by
   intro n
   apply miss
   change i∈ujU d.D at ht
   rw[urY] at ht
   obtain ⟨two,ex⟩:=(Finset.mem_filter.mp ht).2
   exact Finset.mem_union_left _ (uAzv d i (by rw[←d.orders];exact two) ((d.slopeFibre i).mp ex) n)
  unfold p at pos ⊢
  rw[show uh4 i=g (BinaryIRSProfile.domain i) from rfl,
    ←eq_rootMultiplicity_map g.injective] at pos ⊢
  clear * - pos hole
  omega
 have eq:=unq g (D.gj 2) D.ucc p.roots.toFinset
  (Finset.Subset.refl _)
 have low:V.card≤(denominator (D.gj 2)).natDegree:=by
  rw[eq,←show S.card=V.card from Finset.card_map _]
  exact bound.trans (Finset.sum_le_sum_of_subset sub)
 have partition:U.card=V.card+(U ∩ umK f).card:=(Finset.card_sdiff_add_card_inter U (umK f)).symm
 have lr:=(Finset.card_le_card (Finset.inter_subset_right (s₁:=U) (s₂:=umK f)))
 change U.card≤(umK f).card+(denominator (D.gj 2)).natDegree
 omega
variable {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
variable {S:Finset K} {P:K→ K[X]} {Az:K→ Finset I} {z:K}
set_option maxHeartbeats 900000 in
theorem uCiB (hq:q=1∨q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)≤525071)
  (short:1000*(f.WF-5242874)+1300*(2*count f.k 0+count f.k 1)≤317102000+1197*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<80501)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:uxZ.BetaObjective d.D):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i≤3:=d.orders ▸ low.orderCap i
 have counts:=ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)≤ f.WF at w
 have upper:=window.weightCap
 unfold uxZ.BetaObjective at row
 obtain ⟨row,bn,enough⟩:=row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at row
 have height:=window.height
 have ht:=window.lower
 have eq:(three f).card=count f.k 3:=rfl
 have ex:(ujU d.D).card=exceptionalCount f:=by
  rw[urY,ucu.uss d]
  rfl
 have cov:(ujU d.D).card≤(udc f).card:=by
  apply Finset.card_le_card
  intro i hi
  obtain ⟨two,root⟩:=(Finset.mem_filter.mp hi).2
  rcases enough i hi with aa|bb
  ·rw[urY] at hi
   exact uAzv d i (by rw[←d.orders];exact two)
     ((d.slopeFibre i).mp (Finset.mem_filter.mp hi).2.2) aa
  ·have pos:=(rootMultiplicity_pos d.D.ucc).mpr (show (d.D.gj 2).IsRoot (BinaryIRSProfile.domain i) from root)
   exact uAzx d i two bn (by omega) bb
 rw[ex] at cov
 have en:(exceptionalCount f:ℤ)+3*(count f.k 3:ℤ)≤279039:=by clear * - ev eq;omega
 have cash:(exceptionalCount f:ℤ)≤(uoD f).card:=by
  have sub:udc f⊆umK f:=fun _ hi=>Finset.mem_union_left _ hi
  have h:=Finset.card_le_card sub
  rw[uBFq]
  clear * - en cov h;omega
 have bill:=row (exceptionalCount f) (uoD f).card (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by rw[ex]) en (Int.natCast_nonneg _) cash
 have twoBound:(exceptionalCount f:ℤ)≤(upS f).card:=by
  have h: min 279039 (udc f).card≤(upS f).card:=(uASe f).choose_spec.2.2
  clear * - en cov h;omega
 have paid:uARV.AffinePassFor f den.natDegree false:=
  uARV.uxc q hq (by clear * - ht;omega) (by clear * - upper;omega)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by clear * - plane ht;omega) (by clear * - en;omega)
   (by clear * - w;omega) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by clear * - short ht;omega) en bill.1 (by linarith only[bill.2,twoBound])
 exact uARV.uzB hq f window.lower (le_trans window.weightCap (by decide)) height
  den red cap (by omega) (by omega) S P Az native gap
  (uARV.uzX hq f window.lower height cap den red paid)

theorem uCh9 (hq:q=1∨q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)≤525071)
  (short:1000*(f.WF-5242874)+1300*(2*count f.k 0+count f.k 1)≤317102000+1197*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<80501)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:uxZ.uAQ9 d.D):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i≤3:=d.orders ▸ low.orderCap i
 have counts:=ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)≤ f.WF at w
 have upper:=window.weightCap
 unfold uxZ.uAQ9 at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at row
 have height:=window.height
 have ht:=window.lower
 have eq:(three f).card=count f.k 3:=rfl
 have ex:(ujU d.D).card=exceptionalCount f:=by
  rw[urY,ucu.uss d]
  rfl
 have cov:=uDdl d
 rw[ex,stable] at cov
 have en:(exceptionalCount f:ℤ)+3*(count f.k 3:ℤ)≤279039:=by clear * - ev eq;omega
 have cash:(241132:ℤ)≤(uns f).card ∨
   (exceptionalCount f:ℤ)-den.natDegree≤(uns f).card:=by
  rw[uBFp]
  clear * - cov;omega
 have bill:=row (exceptionalCount f) (uns f).card (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by rw[ex]) (by clear * - en;omega) (Int.natCast_nonneg _) cash
 have paid:uARW.AffinePassFor f den.natDegree false:=
  uARW.uxc q hq (by clear * - ht;omega) (by clear * - upper;omega)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by clear * - plane ht;omega) (by clear * - en;omega)
   (by clear * - w;omega) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by clear * - short ht;omega) en bill.1 (by linarith only[bill.2,Int.natCast_nonneg (uri f).card])
 exact uARW.uzB hq f window.lower (le_trans window.weightCap (by decide)) height
  den red cap (by omega) (by omega) S P Az native gap
  (uARW.uzX hq f window.lower height cap den red paid)

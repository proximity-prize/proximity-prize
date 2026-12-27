import ProximityPrize.SubmissionBinaryLower.FlatSquare69
import ProximityPrize.SubmissionBinaryLower.SharpThin69
import ProximityPrize.SubmissionBinaryLower.TopBand70
import ProximityPrize.SubmissionBinaryLower.SquareLarge67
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
open B6401Params B6407Table4Common B6407Table4NonK B6407NativePlace
open B6407ExteriorNative B6407TerminalResultant B6407ProfileTowerMinors
set_option maxHeartbeats 1950000
set_option maxRecDepth 6400
local notation "Fld" => BinaryIRSProfile.Field
local notation "E" => FractionRing Fld[X]
local notation (priority := high) "X" => Polynomial.X
private theorem poly_nonzero (p:Fld[X]) (h:p≠0):planeMap p≠0:=
 fun e=> h ((IsFractionRing.injective Fld[X] E) (by simpa using e))
private theorem locator_nonzero:Ndom≠0:=fun z=> by
 have h:=locator_degree
 rw[z,natDegree_zero] at h
 omega
noncomputable def kval (p q r:Fld[X]):E:=
 ((planeMap p)^2+planeMap q*planeMap r)/(planeMap Ndom)^2
noncomputable def polarValue {D:KerD45Data} (R:E) (scale:Fld):E:=
 planeMap (C scale)*(planeMap (D.gj 2))^2*R^4
theorem nonzero_k {D:KerD45Data} (S:KerD45Syzygy D) (p q r:Fld[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative):kval p q r≠0:=by
 have Mn:=poly_nonzero _ locator_nonzero
 have sat:(planeMap Ndom)^2*kval p q r=(planeMap p)^2+planeMap q*planeMap r:=by
  unfold kval
  field_simp
 have vol:=mapped_native_k_square S (planeMap p) (planeMap q) (planeMap r)
  (planeMap Ndom) (kval p q r)
  (by rw[← map_pow,p2]) (by rw[← map_pow,q2]) (by rw[← map_pow,r2]) sat
 have pn:=poly_nonzero _ (mt (comp_X_sq_eq_zero_iff _).mp S.hp)
 have qn:=poly_nonzero _ (mt (comp_X_sq_eq_zero_iff _).mp S.Q2_ne_zero)
 intro e
 exact (mul_ne_zero (pow_ne_zero 2 pn) qn) (by simpa [e] using vol.symm)
theorem determinant_degree {D:KerD45Data} (S:KerD45Syzygy D) (p q r:Fld[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative):
  (S.Q2.natDegree:ℤ)=spatialDegree (kval p q r)+4194304-2*S.p.natDegree:=by
 have mn:=poly_nonzero _ locator_nonzero
 have dn:=poly_nonzero _ (mt (comp_X_sq_eq_zero_iff _).mp S.hp)
 have qn:=poly_nonzero _ (mt (comp_X_sq_eq_zero_iff _).mp S.Q2_ne_zero)
 have kn:=nonzero_k S p q r p2 q2 r2
 have sat:(planeMap Ndom)^2*kval p q r=(planeMap p)^2+planeMap q*planeMap r:=by
  unfold kval
  field_simp
 have h:=mapped_native_k_square S (planeMap p) (planeMap q) (planeMap r)
  (planeMap Ndom) (kval p q r)
  (by rw[← map_pow,p2]) (by rw[← map_pow,q2]) (by rw[← map_pow,r2]) sat
 have degrees:=congrArg spatialDegree h
 rw[spatialDegree_mul (pow_ne_zero 4 mn) (pow_ne_zero 2 kn),
  spatialDegree_mul (pow_ne_zero 2 dn) qn,spatialDegree_pow mn,spatialDegree_pow kn,
  spatialDegree_pow dn,spatialDegree_algebraMap,spatialDegree_algebraMap,spatialDegree_algebraMap,
  natDegree_comp_X_sq S.p,natDegree_comp_X_sq S.Q2,locator_degree] at degrees
 push_cast at degrees
 omega
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.NonzeroFields
end
section
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.NonzeroFields
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6407Table4Common B6407Table4NonK B6407NativePlace
open B6407ExteriorNative B6407TerminalResultant
set_option maxHeartbeats 1950000
set_option maxRecDepth 8500
local notation "Fld" => BinaryIRSProfile.Field
local notation "E" => FractionRing Fld[X]
local notation (priority := high) "X" => Polynomial.X
structure Geometry {D:KerD45Data} (S:KerD45Syzygy D) where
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
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407Table4Common.KerD45Data
open B6407ExteriorNative B6407TerminalResultant B6407ProfileTowerMinors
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
private noncomputable def polarSupport41 (u:FractionRing L[X]):Finset L:=
 (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
private theorem polarSupport41_sum (u:FractionRing L[X]) (A:Finset L) (h:polarSupport41 u⊆A):
  (∑ x∈A,ord x u)=spatialDegree u:=
 sum_ord_eq_intDegree _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)
private theorem nz (a:K[X]) (an:a≠0):planeMap a≠0:=
 fun z=> an ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private theorem mn₀:Ndom≠0:=fun z=> by
 have d:=locator_degree
 rw[z,natDegree_zero] at d
 omega
private theorem mn:planeMap Ndom≠0:=nz _ mn₀
private theorem pure_polar_arithmetic (t l a φ ρ k v:ℤ)
  (strict:1000*t+1360*l<330350001+1053*v) (v0:0≤ v) (l0:0≤ l) (aCap:a≤ t)
  (φMin:v-l≤φ) (kMin:4*v-2*l≤ k)
  (mass:4*v≤k+2*(a+2*ρ)+4*l) (res:a+4*ρ+4*k+2097152≤9*t-24)
  (degree:1048576+2*φ+2*ρ≤ k∨1048576+2*φ+2*ρ≤2*a+4*ρ):False:=by
 rcases degree with h|h<;>linarith
theorem native_odd_degree_lower41 {D:KerD45Data}
  (bn:D.gj 1≠0) (cap: ∀ i,D.k i≤3) (O₀:rationalOdd (nativeBetaCoefficient D)≠0):
  (D.n3:ℤ)-((D.n0+D.n1:ℕ):ℤ)≤ spatialDegree (rationalOdd (nativeBetaCoefficient D)):=by
 let a:=ext (planeMap (D.gj 2))
 let b:=ext (planeMap (D.gj 1))
 let M:=ext (planeMap Ndom)
 let f:=ext (nativeBetaCoefficient D)
 let O:=ext (rationalOdd (nativeBetaCoefficient D))
 have an:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.g2_ne_zero)
 have bn':b≠0:=(_root_.map_ne_zero ext).mpr (nz _ bn)
 have Mn':M≠0:=(_root_.map_ne_zero ext).mpr mn
 have On:O≠0:=(_root_.map_ne_zero ext).mpr O₀
 have fEq:f=a*b/M:=by
  dsimp only[f,a,b,M,nativeBetaCoefficient]
  rw[map_div₀,map_mul,map_mul]
 have fd:rationalDerivative f=O^2:=by
  dsimp only[f,O]
  rw[rationalDerivative_extend]
  exact map_pow ext _ _
 have fn:f≠0:=fEq.symm ▸ div_ne_zero (mul_ne_zero an bn') Mn'
 have fdn:rationalDerivative f≠0:=fd.symm ▸ pow_ne_zero _ On
 let A:=polarSupport41 O ∪ threePolarNodes D
 have row (x:L) (_:x∈A):
   threeSiteIndicator D x≤ord x O+squarePolarAllowance D x:=by
  have a0:0≤ ord x a:=by dsimp only[a];rw[extended_polynomial_order];positivity
  have b0:0≤ ord x b:=by dsimp only[b];rw[extended_polynomial_order];positivity
  have fdeg:ord x f=ord x a+ord x b-ord x M:=by
   rw[fEq,ord_div x (mul_ne_zero an bn') Mn',ord_mul x an bn']
  have contact (i:I) (ix:x=jK (BinaryIRSProfile.domain i)):
    ((2*D.k i-3:ℕ):ℤ)≤ ord x b:=by
   dsimp only[b]
   rw[ix,extended_polynomial_order,←eq_rootMultiplicity_map (jK).injective]
   have h:=(le_rootMultiplicity_iff bn).mpr (B6407HighThreeProfile.native_middle_contact i)
   change 2*D.k i-3≤(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i) at h
   omega
  have nn:0≤ squarePolarAllowance D x:=by
   unfold squarePolarAllowance
   split<;>omega
  let m:=2*(threeSiteIndicator D x-squarePolarAllowance D x)
  have h:m≤ord x f:=by
   unfold m threeSiteIndicator
   by_cases hx:x∈threePolarNodes D
   ·rw[if_pos hx]
    obtain ⟨i,hi,ix'⟩:=Finset.mem_map.mp hx
    have hk:D.k i=3:=(Finset.mem_filter.mp hi).2
    have ix:x=jK (BinaryIRSProfile.domain i):=ix'.symm
    have mo:ord x M=1:=square_polar_order_locator x ⟨i,ix⟩
    have u:=contact i ix
    omega
   rw[if_neg hx]
   by_cases site: ∃ i:I,x=jK (BinaryIRSProfile.domain i)
   ·obtain ⟨i,ix⟩:=site
    have mo:ord x M=1:=square_polar_order_locator x ⟨i,ix⟩
    by_cases hi:2≤ D.k i
    ·have u:=contact i ix
     omega
    ·have allow:squarePolarAllowance D x=1:=by
      unfold squarePolarAllowance
      apply if_pos
      exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,ix.symm⟩
     omega
   ·have mo:ord x M=0:=square_polar_order_locator_exterior x site
    omega
  have hd:=rational_derivative_lower_of_bound x fn fdn m h
  rw[fd,ord_pow x On] at hd
  unfold m at hd
  change 2*(threeSiteIndicator D x-squarePolarAllowance D x)-
    2*(threeSiteIndicator D x-squarePolarAllowance D x)%2≤2*ord x O at hd
  omega
 have res:=Finset.sum_le_sum row
 rw[sum_threeSiteIndicator_eq D cap A Finset.subset_union_right,
  Finset.sum_add_distrib,polarSupport41_sum O A Finset.subset_union_left] at res
 have lo:=sum_allowance_le D A
 rw[spatialDegree_extend jK _ O₀] at res
 omega
theorem native_determinant_degree_lower51 {D:KerD45Data} (S:KerD45Syzygy D)
  (p q r:K[X]) (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative):
  4*(D.n3:ℤ)-2*((D.n0+D.n1:ℕ):ℤ)≤ spatialDegree (nativeDeterminantValue p q r):=by
 have h:=BetaKernel.Table.NonzeroFields.determinant_degree S p q r p2 q2 r2
 change (S.Q2.natDegree:ℤ)=spatialDegree (nativeDeterminantValue p q r)+4194304-2*S.p.natDegree at h
 have p:=D.n_sum_eq_N
 change D.n0+D.n1+D.n2+D.n3=2097152 at p
 have g:=S.Q2_U_bound
 have s₂:=S.U_counts_ineqs.2.1
 have s₃:=S.U_counts_ineqs.2.2.1
 omega
theorem native_determinant_degree_lower {D:KerD45Data} (S:KerD45Syzygy D)
  (p q r:K[X]) (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative):
  -2*((D.n0+D.n1:ℕ):ℤ)≤ spatialDegree (nativeDeterminantValue p q r):=by
 have h:=BetaKernel.Table.NonzeroFields.determinant_degree S p q r p2 q2 r2
 change (S.Q2.natDegree:ℤ)=spatialDegree (nativeDeterminantValue p q r)+4194304-2*S.p.natDegree at h
 have p:=D.n_sum_eq_N
 change D.n0+D.n1+D.n2+D.n3=2097152 at p
 have g:=S.Q2_U_bound
 have s₂:=S.U_counts_ineqs.2.1
 have s₃:=S.U_counts_ineqs.2.2.1
 omega
theorem native_nonsquare_Tzero_excluded {D:KerD45Data} (S:KerD45Syzygy D)
  (bn:D.gj 1≠0) (p q r:K[X]) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (R:E) (norm:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4)
  (O_ne:rationalOdd (nativeBetaCoefficient D)≠0)
  (cap: ∀ i,D.k i≤3) (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<520856)
  (gate:1000*((D.W_F:ℤ)-5242874)+1360*((D.n0+D.n1:ℕ):ℤ)<330350001+1053*(D.n3:ℤ)):False:=by
 let a:=planeMap (D.gj 2)
 let M:=planeMap Ndom
 let Q:=planeMap q
 let k:=nativeDeterminantValue p q r
 let O:=rationalOdd (nativeBetaCoefficient D)
 let H:=(D.f1.map planeMap).eval (planeValue S)
 let u:=nativeShiftedQuotient S q r
 let J:=nativePolarQuotient S p q
 let t:ℤ:=(D.W_F:ℤ)-5242874
 let l:ℤ:=(D.n0+D.n1:ℕ)
 have aN:a≠0:=nz _ D.g2_ne_zero
 have Qn:Q≠0:=nz _ qn
 have kN:k≠0:=native_determinant_nonzero S p q r p2 q2 r2
 have Hform:H=a*(M^3*R^4):=((div_eq_iff aN).mp norm).trans (mul_comm _ _)
 have det:(planeMap p)^2+Q*planeMap r=M^2*k:=by
  unfold M k nativeDeterminantValue
  rw[mul_comm ((planeMap Ndom)^2),div_mul_cancel₀ _ (pow_ne_zero _ mn)]
 have res:=mapped_native_resultant S (planeMap p) Q (planeMap r) M k
  (by rw[←map_pow,p2]) (by unfold Q;rw[←map_pow,q2]) (by rw[←map_pow,r2]) det
 change planeMap D.ResY=H*M^8*k^4 at res
 have Rn:R≠0:=fun z=> nz _ D.ResY_ne_zero (by
  simp only[res,Hform,z,zero_pow (by decide:(4:ℕ)≠0),mul_zero,zero_mul])
 have result:planeMap D.ResY=a*M^11*R^4*k^4:=by rw[res,Hform];ring
 have dRes:=congrArg spatialDegree result
 rw[spatialDegree_algebraMap,
  spatialDegree_mul (mul_ne_zero (mul_ne_zero aN (pow_ne_zero _ mn)) (pow_ne_zero _ Rn)) (pow_ne_zero _ kN),
  spatialDegree_mul (mul_ne_zero aN (pow_ne_zero _ mn)) (pow_ne_zero _ Rn),
  spatialDegree_mul aN (pow_ne_zero _ mn),spatialDegree_pow mn,spatialDegree_pow Rn,spatialDegree_pow kN] at dRes
 change (D.ResY.natDegree:ℤ)=spatialDegree (planeMap (D.gj 2))+11*spatialDegree (planeMap Ndom)+
  4*spatialDegree R+4*spatialDegree k at dRes
 rw[spatialDegree_algebraMap,spatialDegree_algebraMap,locator_degree] at dRes
 have rp:=D.natDegree_ResY_le
 have wf:=D.hWF_lo
 change 5242875≤ D.W_F+1 at wf
 change D.ResY.natDegree≤9*D.W_F-26214375+5 at rp
 have resCap:((D.gj 2).natDegree:ℤ)+4*spatialDegree R+4*spatialDegree k+2097152≤9*t-24:=by
  unfold t
  omega
 have aB:=D.natDegree_gj_le 2
 change (D.gj 2).natDegree≤ D.W_F+1-5242875 at aB
 have aCap:((D.gj 2).natDegree:ℤ)≤ t:=by unfold t;omega
 have norm0:H/a=M^3*R^4+M^4*(0:E)^4:=by
  change (D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=_
  rw[norm,zero_pow (by decide:(4:ℕ)≠0),mul_zero,add_zero]
 obtain ⟨γ,g4,gl⟩:=native_normalized_plane_fourth S p q p2 q2 R 0 norm0
 let g:=planeMap (C γ)
 have gn:g≠0:=nz _ (C_ne_zero.mpr (fun z=> locator_structure.2.1
  (by rw[←g4,z,zero_pow (by decide:(4:ℕ)≠0)])))
 have gl':J=a*(g*R)^2:=by
  unfold J nativePolarQuotient
  change (Q*planeValue S+planeMap p)/M=_
  rw[show Q*planeValue S+planeMap p=M*a*(g*R)^2 from gl]
  rw[mul_assoc M a,mul_comm M,mul_div_cancel_right₀ _ mn]
 have Jn:J≠0:=gl'.symm ▸ mul_ne_zero aN (pow_ne_zero _ (mul_ne_zero gn Rn))
 have degJ:spatialDegree J=((D.gj 2).natDegree:ℤ)+2*spatialDegree R:=by
  rw[gl',spatialDegree_mul aN (pow_ne_zero _ (mul_ne_zero gn Rn)),spatialDegree_pow (mul_ne_zero gn Rn),
   spatialDegree_mul gn Rn]
  dsimp only[a,g]
  rw[spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C]
  norm_num
 have mass:4*(D.n3:ℤ)≤spatialDegree k+2*(((D.gj 2).natDegree:ℤ)+2*spatialDegree R)+4*l:=by
  rw[←degJ]
  exact native_polar_signed_degree66 S p q r bn qn p2 q2 r2 cap Jn
 have kMin:4*(D.n3:ℤ)-2*l≤ spatialDegree k:=native_determinant_degree_lower51 S p q r p2 q2 r2
 have φMin:(D.n3:ℤ)-l≤ spatialDegree O:=native_odd_degree_lower41 bn cap O_ne
 have uq:=(native_general_companion S p q r p2 q2 r2 R 0 norm0).1
 have uEq:u=O*R^2:=by
  unfold u nativeShiftedQuotient
  rw[add_comm (planeMap r),uq]
  change (M^2*(O*R^2+Q*(0:E)^2))/M^2=_
  rw[zero_pow (by decide:(2:ℕ)≠0),mul_zero,add_zero,mul_comm (M^2),
   mul_div_cancel_right₀ _ (pow_ne_zero _ mn)]
 have eqE:spatialDegree (Q*u)=1048576+2*spatialDegree O+2*spatialDegree R:=by
  rw[uEq,spatialDegree_mul Qn (mul_ne_zero O_ne (pow_ne_zero _ Rn)),
   spatialDegree_mul O_ne (pow_ne_zero _ Rn),spatialDegree_pow Rn]
  dsimp only[Q]
  rw[spatialDegree_algebraMap,native_nonsquare_q_degree bn q qn q2 width O_ne]
  ring
 have Eu:Q*u ≠0:=by rw[uEq];exact mul_ne_zero Qn (mul_ne_zero O_ne (pow_ne_zero _ Rn))
 have rel:Q*u=k+planeMap (C (Ndom.coeff 1))*a^2*R^4:=
  native_shifted_main_polar_relation S p q r p2 q2 r2 R 0 norm0
 have Ln:planeMap (C (Ndom.coeff 1))≠0:=nz _ (C_ne_zero.mpr locator_structure.2.1)
 have b:=spatialDegree_add_le (rel ▸ Eu)
 rw[←rel,eqE,spatialDegree_mul (mul_ne_zero Ln (pow_ne_zero _ aN)) (pow_ne_zero _ Rn),
  spatialDegree_mul Ln (pow_ne_zero _ aN),spatialDegree_pow aN,spatialDegree_pow Rn] at b
 dsimp only[a] at b
 rw[spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C] at b
 have castb:1048576+2*spatialDegree O+2*spatialDegree R≤
   max (spatialDegree k) (2*((D.gj 2).natDegree:ℤ)+4*spatialDegree R):=by
  simpa only [Nat.cast_zero,Nat.cast_ofNat,zero_add] using b
 exact pure_polar_arithmetic t l _ _ _ _ (D.n3:ℤ) gate (by positivity) (by unfold l;positivity) aCap
  φMin kMin mass resCap (le_max_iff.mp castb)
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end
namespace ProximityPrize.SubmissionBinaryLower.Square6430
open Polynomial B6401Params B6407Table4Common B6407NativePlace B6407NativeLabelAssembly
open B6407TerminalResultant B6407ExteriorNative B6402HardFactor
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
 have h:=locator_degree
 rw[z,natDegree_zero] at h
 omega)
private noncomputable def support (u:G):Finset L:=
 (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
private theorem sum_extension (u:E) (un:u≠0) (s:Finset L) (h:support (ext u)⊆s):
  (∑ x∈s,ord x (ext u))=spatialDegree u:=by
 rw[sum_ord_eq_intDegree _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)]
 exact spatialDegree_extend jK u un
/-- In the square branch the determinant and the product of the
shifted quotient with q have even order at every geometric point.
This lets a point of odd leading order count twice in the sum. -/
private theorem pair_order66 {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]}
  (d:NativeNonzeroSquareData s p q r)
  (kn:nativeDeterminantValue p q r≠0) (un:nativeShiftedQuotient s q r≠0)
  (qn:planeMap q≠0) (x:L):
  (ord x (ext (nativeDeterminantValue p q r))+
    ord x (ext (nativeShiftedQuotient s q r))+ord x (ext (planeMap q)))%2=0:=by
 have det:nativeDeterminantValue p q r=d.determinant^2:=by
  unfold nativeDeterminantValue
  rw[d.determinant_sq,mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ Mn)]
 have shift:nativeShiftedQuotient s q r*planeMap q=(planeMap q*d.T)^2:=by
  unfold nativeShiftedQuotient
  rw[add_comm,d.centre]
  rw[show planeMap q*(planeMap Ndom)^2*d.T^2=planeMap q*d.T^2*(planeMap Ndom)^2 by ring,
    mul_div_cancel_right₀ _ (pow_ne_zero 2 Mn)]
  ring
 have h:=mul_ne_zero kn (mul_ne_zero un qn)
 have prod:nativeDeterminantValue p q r*(nativeShiftedQuotient s q r*planeMap q)=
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
private theorem pair_round66 (u c i a:ℤ)
  (hi:0≤ i) (hc:0≤ c) (par:u%2=0) (raw:5*c+a%2≤u+5*i):
  4*c+2*(a%2)≤u+6*i:=by omega

/-- At an exceptional double site each nonzero loss pays for a short leading
root. For zero loss the pole is maximal. If the leading order were two, the
derivative of the shifted product would have a pole, except for the boundary
case of a simple middle Wronskian. There the polar has impossible parity. -/
private theorem even_deep68 (x:L) {a M Q V P R:G}
  (an:a≠0) (mn:M≠0) (qn:Q≠0) (mo:ord x M=1)
  (ao:ord x a=2) (qo:1≤ord x Q)
  (pn:P=0∨1≤ord x P)
  (vn:V≠0) (vo:ord x V=1-2*ord x Q)
  (ad:rationalDerivative (a*V)=0∨0≤ord x (rationalDerivative (a*V)))
  (line:Q*V+P=M*(a*R^2)):False:=by
 have av:ord x (a*V)=3-2*ord x Q:=by rw[ord_mul x an vn];omega
 obtain ⟨nz',de⟩:=rational_derivative_odd_order x (mul_ne_zero an vn) (by omega)
 have pos:=ad.resolve_left nz'
 have q1:ord x Q=1:=by omega
 have qv:ord x (Q*V)=0:=by rw[ord_mul x qn vn];omega
 have val:Q*V+P≠0 ∧ ord x (Q*V+P)=0:=by
  rcases pn with pz|p1
  ·rw[pz,add_zero];exact ⟨mul_ne_zero qn vn,qv⟩
  ·by_cases hp:P=0
   ·rw[hp,add_zero];exact ⟨mul_ne_zero qn vn,qv⟩
   obtain ⟨n,h⟩:=ord_add_of_lt x (mul_ne_zero qn vn) hp (by omega)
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

private theorem even_cost68 (x:L) {a M Q V P R:G} {m K₀ U₀:ℤ}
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
 exact even_deep68 x an mn qn mo ao (by omega) pn vn (by omega) ad line
private theorem even_site68 {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]}
  (d:NativeNonzeroSquareData s p q r) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p ^ 2=(D.gj 2*D.gj 0).derivative)
  (q2:q ^ 2=(D.gj 2*D.gj 1).derivative) (r2:r ^ 2=(D.gj 1*D.gj 0).derivative)
  (cap:∀ i,D.k i≤3)
  (primitive:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x:L)
  (j:I) (ix:x=jK (BinaryIRSProfile.domain j)) (hj:j∈nativeExceptionalTwoSites D):
  let k:=ext (nativeDeterminantValue p q r)
  let u:=ext (nativeShiftedQuotient s q r)
  let Q:=ext (planeMap q)
  let a:=ext (planeMap (D.gj 2))
  4≤ord x a+2*(ord x k+ord x u+ord x Q+4*squarePolarAllowance D x-6*alphaThreeCredit D x) ∧
   (2≤(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain j) ∨
    2≤(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain j)):=by
 let a:=ext (planeMap (D.gj 2))
 let b:=ext (planeMap (D.gj 1))
 let M:=ext (planeMap Ndom)
 let v:=ext (planeValue s)
 let P₀:=ext (planeMap p)
 let Q₀:=ext (planeMap q)
 let B₀:=ext (planeMap r)
 let k:=ext (nativeDeterminantValue p q r)
 let u:=ext (nativeShiftedQuotient s q r)
 let i₀:=squarePolarAllowance D x
 let c₀:=alphaThreeCredit D x
 have aN:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.g2_ne_zero)
 have bN:b≠0:=(_root_.map_ne_zero ext).mpr (nz _ bn)
 have mN:M≠0:=(_root_.map_ne_zero ext).mpr Mn
 have qN:Q₀≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn)
 have kN:k≠0:=(_root_.map_ne_zero ext).mpr (native_determinant_nonzero s p q r p2 q2 r2)
 have uN:u≠0:=(_root_.map_ne_zero ext).mpr (native_shifted_quotient_nonzero s p0 q r q2 r2)
 let l:=ext (planeMap (C (Ndom.coeff 1)))
 have ln:l≠0:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr locator_structure.2.1))
 have lc:ord x l=0:=extended_constant_order x _
 have ab:l*(a*b)=M*Q₀^2:=by
  simpa only [l,a,b,M,Q₀,map_mul,map_pow] using congrArg (fun z => ext (planeMap z)) d.q_square
 have abOrd:=congrArg (ord x) ab
 rw[ord_mul x ln (mul_ne_zero aN bN),lc,zero_add,ord_mul x aN bN,
  ord_mul x mN (pow_ne_zero 2 qN),ord_pow x qN] at abOrd
 change ord x a+ord x b=ord x M+2*ord x Q₀ at abOrd
 have cs:c₀=0∨c₀=1:=by unfold c₀ alphaThreeCredit; split<;>simp
 have det:M ^ 2*k=P₀ ^ 2+Q₀*B₀:=by
  have h:(planeMap Ndom) ^ 2*nativeDeterminantValue p q r=(planeMap p) ^ 2+planeMap q*planeMap r:=by
   unfold nativeDeterminantValue
   rw[mul_comm ((planeMap Ndom) ^ 2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only [M,k,P₀,Q₀,B₀,map_mul,map_pow,map_add] using congrArg ext h
 have quo:M ^ 2*u=B₀+Q₀*v ^ 2:=by
  have h:(planeMap Ndom) ^ 2*nativeShiftedQuotient s q r=planeMap r+planeMap q*(planeValue s) ^ 2:=by
   unfold nativeShiftedQuotient
   rw[mul_comm ((planeMap Ndom) ^ 2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only [M,u,B₀,Q₀,v,map_mul,map_pow,map_add] using congrArg ext h
 have poll (p:K[X]):0≤ord x (ext (planeMap p)):=by rw[extended_polynomial_order]; positivity
 have a0:0≤ord x a:=poll _
 have b0:0≤ord x b:=poll _
 let shiftedV (y:K):=ext (planeValue s+planeMap (C y))
 let shiftedP (y:K):=ext (planeMap (p+q*C y))
 let shiftedR (y:K):=ext (planeMap (r+q*(C y) ^ 2))
 obtain ⟨two,root⟩:=(Finset.mem_filter.mp hj).2
 have hi:2≤D.k j:=two.ge
 have me:ord x M=1:=square_polar_order_locator x ⟨j,ix⟩
 have cr:=alphaThreeCredit_at D j x ix
 have low:i₀=0:=by
  unfold i₀ squarePolarAllowance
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
 obtain ⟨e₁,e₂,e₃⟩:=translated_sums Q₀ P₀ B₀ v yy
 have dY:M ^ 2*k=(shiftedP y) ^ 2+Q₀*shiftedR y:=by rw[pY,rY,e₂]; exact det
 have uY:M ^ 2*u=shiftedR y+Q₀*(shiftedV y) ^ 2:=by rw[vY,rY,e₃]; exact quo
 have credit:c₀=(if D.k j=3 then 1 else 0):=cr
 have c0:0 ≤ c₀:=by rw[credit]; split<;>omega
 have co:=alpha_high_contact_extension s j hi (cap j) (primitive j) bn p q r qn p2 q2 r2 x ix
 have co':(shiftedP y=0∨1+2*c₀≤ord x (shiftedP y))∧2*c₀≤ord x Q₀ ∧
   (shiftedR y=0∨2+2*c₀≤ord x (shiftedR y)) ∧
   (shiftedV y≠0 → ord x (shiftedV y)≤0 →
    (shiftedP y=0∨3+4*c₀≤2*ord x (shiftedP y)+ord x (shiftedV y)) ∧
    1+4*c₀≤2*ord x Q₀+ord x (shiftedV y) ∧
     (shiftedR y=0∨5+4*c₀≤2*ord x (shiftedR y)+ord x (shiftedV y))):=by
  rw[credit]; exact co
 obtain ⟨pC,qC,rC,mix⟩:=co'
 obtain ⟨m,m0,mC,kC,uC,_,_,deep⟩:=alpha_plane_high_full (p:=shiftedP y) (q:=Q₀)
  (r:=shiftedR y) (V:=shiftedV y) (M:=M) (k:=k) (U:=u)
  x qN mN kN uN dY uY me c₀ c0 pC qC rC mix
 have b1:1≤ord x b:=by
  dsimp only[b]
  rw[ix,extended_polynomial_order,← eq_rootMultiplicity_map (jK).injective]
  have d:=(rootMultiplicity_pos bn).mpr (native_middle_root_of_high_site j hi)
  omega
 obtain ⟨ad,bd⟩:=native_high_shifted_contacts s j (cap j)
 have ad':rationalDerivative (a*shiftedV y)=0∨0≤ord x (rationalDerivative (a*shiftedV y)):=by
  dsimp only[a,shiftedV]
  rw[← map_mul,rationalDerivative_extend,ix]
  exact extended_order_at_least _ _ 0 (ad.imp_right ((Int.natCast_nonneg _).trans ·))
 let R:=ext (planeMap (C d.gamma)*d.R)
 have line:Q₀*shiftedV y+shiftedP y=M*(a*R^2):=by
  rw[vY,pY,e₁]
  have hl:=d.line
  rw[d.polar_eq] at hl
  simpa only [Q₀,v,P₀,M,a,R,map_mul,map_add,map_pow] using congrArg ext hl
 have ap:1≤ord x a:=by
  dsimp only[a]
  rw[ix,extended_polynomial_order,← eq_rootMultiplicity_map (jK).injective]
  have hh:=(rootMultiplicity_pos D.g2_ne_zero).mpr (show (D.gj 2).IsRoot (BinaryIRSProfile.domain j) from root)
  omega
 have ze:c₀=0:=by rw[credit,two];decide
 have odd:= (square_places d p0 bn qn p2 q2 r2 cap primitive x).2.1
 change 5*c₀+ord x a%2≤ord x k+ord x u+ord x Q₀+5*i₀ at odd
 have par:=pair_order66 d (native_determinant_nonzero s p q r p2 q2 r2)
    (native_shifted_quotient_nonzero s p0 q r q2 r2) (nz _ qn) x
 constructor
 case right =>
  have g:2≤ord x a∨2≤ord x b:=by omega
  dsimp only[a,b] at g
  rw[ix,extended_polynomial_order,extended_polynomial_order,← eq_rootMultiplicity_map (jK).injective,
    ← eq_rootMultiplicity_map (jK).injective] at g
  omega
 change 4≤ord x a+2*(ord x k+ord x u+ord x Q₀+4*i₀-6*c₀)
 simp only [low,ze,mul_zero,add_zero,zero_add,sub_zero] at odd pC mC kC ⊢
 exact even_cost68 x aN mN qN me ap (by linarith only[b1,me,abOrd]) pC m0 mC kC uC deep ad' line odd par
def squareBounds53 (t n m v z exc:ℤ):Prop:=
 (∀ e₂ f₁:ℤ,0≤z→0≤e₂→e₂=exc→e₂+3*v≤272094→e₂≤78000→0≤f₁→e₂≤f₁→
 (2504*z+1778*(n+m+e₂)+596*v≤461316740+494*f₁ ∧
 1048397763216+969466*z≤4000000*t+6383809*n+2969147*m-3544122*v+244142*f₁-242966*e₂)) ∧
 (∀ e₂ f₁:ℤ,0≤z→0≤e₂→e₂=exc→e₂+3*v≤272094→78000≤e₂→0≤f₁→e₂≤f₁→
 (2214*z+1588*(n+m+e₂)+408*v≤395071040+494*f₁ ∧
 1064408741908+819469*z≤4000000*t+6940772*n+3296889*m-3746931*v+294072*f₁-84369*e₂))
def BetaObjective (D:KerD45Data):Prop:=
  squareBounds53 ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3
   (B6407ScaledShearPullback.denominator (D.gj 2)).natDegree (nativeExceptionalTwoSites D).card ∧ D.gj 1≠0 ∧
   ∀ j∈nativeExceptionalTwoSites D, 2≤(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain j) ∨
      2≤(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain j)
set_option maxHeartbeats 4000000 in
private theorem project (t k e l n m v z exc:ℤ) (hn:0≤ n) (hm:0≤ m) (hv:0≤ v)
  (hw:t+2*(n+m)<520856) (hz:z≤ t) (hl:l=n+m) (first:6*v≤ k+e+4*l)
  (pair:4*v+2*z≤k+e+6*l) (second:5*v+z≤ k+e+5*l) (upper:k+e≤4*t-1048576)
  (third:6*v≤ e+2*t+2*l) (odd:5*v+z≤ e+2*t+3*l) (noCross:1000000*t+2436490*n+1218181*m-1087331*v-67688*z<296041*1000000)
  (noLead:1000000*t+2490636*n+1245221*m-1108016*v-63613*z<298360*1000000)
  (noLow:1000000*t+2157363*n+1078506*m-1072975*v-131578*z<277608*1000000)
  (strong:4*exc≤t+2*(4*t-1048576+4*l-6*v))
  (cap:k+e≤6*t+2*l-2097152∨e≤2*t-1048576):
  squareBounds53 t n m v z exc:=by
 subst l
 constructor <;> intro e₂ f₁ sz nn _ high bracket nf cash <;>
   rcases cap with c|c <;> constructor <;> linarith
private theorem upper {D:KerD45Data} (S:KerD45Syzygy D)
  (q r:K[X]) (qn:q≠0) (un:nativeShiftedQuotient S q r≠0)
  (capr:(r.natDegree:ℤ)≤(D.W_F:ℤ)-5242874+3*wY-1)
  (capq:(q.natDegree:ℤ)≤(D.W_F:ℤ)-5242874)
  (epcap:max 0 (spatialDegree (planeValue S)-wY)≤1048576)
  (k l:ℤ) (kl: -2*l≤ k)
  (kcap:k+max 0 (spatialDegree (planeValue S)-wY)+5≤2*((D.W_F:ℤ)-5242874)):
  k+spatialDegree (planeMap q*nativeShiftedQuotient S q r)≤4*((D.W_F:ℤ)-5242874)-1048576 ∧
  (k+spatialDegree (planeMap q*nativeShiftedQuotient S q r)≤6*((D.W_F:ℤ)-5242874)+2*l-2097152 ∨
   spatialDegree (planeMap q*nativeShiftedQuotient S q r)≤2*((D.W_F:ℤ)-5242874)-1048576):=by
 let v:=planeValue S
 let p:=planeMap r+planeMap q*v^2
 have pn:p≠0:=fun z=> un (by change p/(planeMap Ndom)^2=0;rw[z,zero_div])
 have de:spatialDegree (planeMap q*nativeShiftedQuotient S q r)=
   (q.natDegree:ℤ)+spatialDegree p-4194304:=by
  rw[spatialDegree_mul (nz _ qn) un,spatialDegree_algebraMap]
  change (q.natDegree:ℤ)+spatialDegree (p/(planeMap Ndom)^2)=_
  rw[spatialDegree_div pn (pow_ne_zero _ Mn),spatialDegree_pow Mn,spatialDegree_algebraMap,locator_degree]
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
  ·have h:=spatialDegree_add_le pn
   change spatialDegree p≤ max (spatialDegree (planeMap r)) (spatialDegree (planeMap q*v^2)) at h
   rw[spatialDegree_algebraMap,spatialDegree_mul (nz _ qn) (pow_ne_zero _ vn),
    spatialDegree_algebraMap,spatialDegree_pow vn] at h
   exact le_max_iff.mp h
 rcases hp with first|second
 ·have ep:=le_max_left (0:ℤ) (spatialDegree (planeValue S)-wY)
  refine ⟨?_,Or.inr ?_⟩<;>linarith only[kcap,first,capr,capq,nn,ep]
 ·have ep:=le_max_right (0:ℤ) (spatialDegree v-wY)
  change k+max 0 (spatialDegree v-wY)+5≤2*((D.W_F:ℤ)-5242874) at kcap
  change max 0 (spatialDegree v-wY)≤1048576 at epcap
  refine ⟨?_,Or.inl ?_⟩<;>linarith only[second,capq,kcap,ep,epcap,nn,kl]
theorem nonzero_square_objective {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]}
  (d:NativeNonzeroSquareData s p q r) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (cap: ∀ i,D.k i≤3)
  (zcap:(B6407ScaledShearPullback.denominator (D.gj 2)).natDegree≤D.W_F+1-5242875)
  (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<520856):
  CrossObjective6430 D∨BetaObjective D:=by
 let a:=planeMap (D.gj 2)
 let k:=nativeDeterminantValue p q r
 let u:=nativeShiftedQuotient s q r
 let Q:=planeMap q
 let lead:=((D.gj 2).map jK).roots.toFinset
 let set:=(support (ext Q) ∪ (support (ext k) ∪ support (ext u))) ∪
   (support (ext a) ∪ (lead ∪ alphaThreeSites D))
 have kn:=native_determinant_nonzero s p q r p2 q2 r2
 have un:=native_shifted_quotient_nonzero s p0 q r q2 r2
 have cs:support (ext k) ∪ support (ext u) ⊆ set:=
  Finset.subset_union_right.trans Finset.subset_union_left
 have ks:=sum_extension k kn set (Finset.subset_union_left.trans cs)
 have us:=sum_extension u un set (Finset.subset_union_right.trans cs)
 have qs:=sum_extension Q (nz _ qn) set (Finset.subset_union_left.trans Finset.subset_union_left)
 have co:lead ∪ alphaThreeSites D ⊆ set:=
  Finset.subset_union_right.trans Finset.subset_union_right
 have three:=sum_three_credit D cap set (Finset.subset_union_right.trans co)
 have slots:=sum_allowance_le D set
 let z:ℤ:=(B6407ScaledShearPullback.denominator (D.gj 2)).natDegree
 let odd (x:L):=ord x (ext a)%2
 have osum:(∑ x∈set,odd x)=z:=by
  have h:=reduced_leading_degree_eq_odd_sum jK (D.gj 2) D.g2_ne_zero set
   (Finset.subset_union_left.trans co)
  unfold z
  rw[h,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[odd,a]
  rw[extended_polynomial_order];omega
 have row (x:L):=square_places d p0 bn qn p2 q2 r2 cap primitive x
 have pair (x:L):4*alphaThreeCredit D x+2*odd x≤
    ord x (ext k)+ord x (ext u)+ord x (ext Q)+6*squarePolarAllowance D x:=by
  exact pair_round66 _ _ _ (ord x (ext a)) (by unfold squarePolarAllowance;split<;>decide)
    (by unfold alphaThreeCredit;split<;>decide) (pair_order66 d kn un (nz _ qn) x) (row x).2.1
 let exset:=(nativeExceptionalTwoSites D).map nativeDomainEmbedding
 have aroot (j:I) (hj:j∈nativeExceptionalTwoSites D):
    jK (BinaryIRSProfile.domain j)∈lead:=by
  apply Multiset.mem_toFinset.mpr
  exact (mem_roots ((Polynomial.map_ne_zero_iff (jK).injective).mpr D.g2_ne_zero)).mpr (by
    change eval (jK (BinaryIRSProfile.domain j)) ((D.gj 2).map jK)=0
    rw[eval_map_apply,(Finset.mem_filter.mp hj).2.2,map_zero])
 have es:exset⊆set:=by
  intro x hx
  obtain ⟨j,hj,rfl⟩:=Finset.mem_map.mp hx
  exact co (Finset.mem_union_left _ (aroot j hj))
 have extra (x:L): (if x∈exset then (4:ℤ) else 0) ≤
    ord x (ext a)+2*(ord x (ext k)+ord x (ext u)+ord x (ext Q)+4*squarePolarAllowance D x-
      6*alphaThreeCredit D x):=by
  split
  next hx=>
   obtain ⟨j,hj,ix⟩:=Finset.mem_map.mp hx
   exact (even_site68 d p0 bn qn p2 q2 r2 cap primitive x j ix.symm hj).1
  next =>
   have aa:0≤ord x (ext a):=by dsimp only[a];rw[extended_polynomial_order];positivity
   exact add_nonneg aa (mul_nonneg (by decide) (sub_nonneg.mpr (row x).1))
 have ax:=sum_extension a (nz _ D.g2_ne_zero) set
  (Finset.subset_union_left.trans Finset.subset_union_right)
 have mass:=Finset.sum_le_sum (s:=set) (fun x _=>extra x)
 rw[← Finset.sum_filter,show set.filter (fun x=> x∈exset)=exset from
   Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr es),Finset.sum_const,
   nsmul_eq_mul,show exset.card=(nativeExceptionalTwoSites D).card from Finset.card_map _] at mass
 simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,ax,ks,us,qs,three] at mass
 have enough (j:I) (hj:j∈nativeExceptionalTwoSites D):
    2≤(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain j) ∨
    2≤(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain j):=
  (even_site68 d p0 bn qn p2 q2 r2 cap primitive _ j rfl hj).2
 have joint:=Finset.sum_le_sum (s:=set) (fun x _=>pair x)
 simp only[Finset.sum_add_distrib,←Finset.mul_sum,ks,us,qs,three,osum] at joint
 have h:=Finset.sum_le_sum (s:=set) (fun x _=> (row x).1)
 have h₂:=Finset.sum_le_sum (s:=set) (fun x _=> (row x).2.1)
 have h₃:=Finset.sum_le_sum (s:=set) (fun x _=> (row x).2.2.1)
 have h₄:=Finset.sum_le_sum (s:=set) (fun x _=> (row x).2.2.2)
 change (∑ x∈set,6*alphaThreeCredit D x) ≤
  ∑ x∈set,(ord x (ext k)+ord x (ext u)+ord x (ext Q)+4*squarePolarAllowance D x) at h
 change (∑ x∈set,(5*alphaThreeCredit D x+odd x)) ≤
  ∑ x∈set,(ord x (ext k)+ord x (ext u)+ord x (ext Q)+5*squarePolarAllowance D x) at h₂
 change (∑ x∈set,6*alphaThreeCredit D x) ≤
  ∑ x∈set,(ord x (ext u)+3*ord x (ext Q)+2*squarePolarAllowance D x) at h₃
 change (∑ x∈set,(5*alphaThreeCredit D x+odd x)) ≤
  ∑ x∈set,(ord x (ext u)+3*ord x (ext Q)+3*squarePolarAllowance D x) at h₄
 simp only[Finset.sum_add_distrib,←Finset.mul_sum,ks,us,qs,three,osum] at h h₂ h₃ h₄
 let t:=(D.W_F:ℤ)-5242874
 let l:ℤ:=(D.n0+D.n1:ℕ)
 let ε:=max 0 (spatialDegree (planeValue s)-wY)
 have w:(wY:ℤ)=1048575:=by decide
 have kc:spatialDegree k+ε+5≤2*t:=by
  have hk:=native_wronskian_quotient_cap s kn p2 q2 r2
  change spatialDegree k+ε+5≤2*((D.W_F:ℤ)+1-5242875) at hk
  unfold t;linarith only[hk]
 have ep:ε≤1048576:=by
  have hk: -2*((D.n0+D.n1:ℕ):ℤ)≤ spatialDegree k:=native_determinant_degree_lower s p q r p2 q2 r2
  change D.W_F+1-5242875+2*(D.n0+D.n1)<520856 at width
  unfold t at kc
  clear * - kc hk width;omega
 have qc:(q.natDegree:ℤ)≤ t:=by
  have hq:=native_square_middle_q_degree bn qn d.q_square
  have ha:=D.natDegree_gj_le 2
  have hb:=D.natDegree_gj_le 1
  have lo:=D.hWF_lo
  change 5242875≤ D.W_F+1 at lo
  change (D.gj 2).natDegree≤ D.W_F+1-5242875 at ha
  change (D.gj 1).natDegree≤ D.W_F+1-3145725 at hb
  unfold t;clear * - hq ha hb lo;omega
 have hi:=upper s q r qn un (native_r_wronskian_degree_cap s r r2) qc ep
  (spatialDegree k) l (native_determinant_degree_lower s p q r p2 q2 r2) kc
 have hu:spatialDegree k+(spatialDegree Q+spatialDegree u)≤4*t-1048576:=by
  rw[spatialDegree_mul (nz _ qn) un] at hi;exact hi.1
 change (∑ x∈set,squarePolarAllowance D x)≤ l at slots
 rw[spatialDegree_mul (nz _ qn) un] at hi
 have ql:spatialDegree Q≤t:=by unfold Q;rw[spatialDegree_algebraMap];exact qc
 have hz:z≤t:=by
  have lo:=D.hWF_lo
  change 5242875≤D.W_F+1 at lo
  unfold z t;clear * - zcap lo;omega
 by_cases matchCross:296041*1000000≤1000000*t+2436490*(D.n0:ℤ)+1218181*(D.n1:ℤ)-
   1087331*(D.n3:ℤ)-67688*z
 ·exact Or.inl (Or.inl matchCross)
 by_cases matchLead:298360*1000000≤1000000*t+2490636*(D.n0:ℤ)+1245221*(D.n1:ℤ)-1108016*(D.n3:ℤ)-63613*z
 ·exact Or.inl (Or.inr (Or.inl matchLead))
 by_cases matchLow:277608*1000000≤1000000*t+2157363*(D.n0:ℤ)+1078506*(D.n1:ℤ)-1072975*(D.n3:ℤ)-131578*z
 · left
   right;right;left
   exact le_trans matchLow (le_add_of_nonneg_right (by positivity))
 right
 have leadcap:spatialDegree a≤t:=by
  have ha:=D.natDegree_gj_le 2
  have lo:=D.hWF_lo
  change 5242875≤ D.W_F+1 at lo
  change (D.gj 2).natDegree≤ D.W_F+1-5242875 at ha
  unfold a t;rw[spatialDegree_algebraMap];omega
 have strong:4*((nativeExceptionalTwoSites D).card:ℤ)≤t+2*(4*t-1048576+4*l-6*D.n3):=by
  linarith only [mass,leadcap,slots,hu]
 refine ⟨?_,bn,enough⟩
 exact project t (spatialDegree k) (spatialDegree Q+spatialDegree u) l D.n0 D.n1 D.n3 z (nativeExceptionalTwoSites D).card
  (by positivity) (by positivity) (by positivity)
  (by unfold t;norm_num[wY] at width;omega) hz (by simp[l])
  (by linarith only[h,slots]) (by linarith only[joint,slots]) (by linarith only[h₂,slots]) hu (by linarith only[h₃,slots,ql]) (by linarith only[h₄,slots,ql]) (lt_of_not_ge matchCross) (lt_of_not_ge matchLead) (lt_of_not_ge matchLow) strong hi.2
end NativeGlobal311
end ProximityPrize.SubmissionBinaryLower.Square6430
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY Ndom)
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6402MixedDegree
open B6401FactorBound (G_val)
open B6407Table4Common B6407NativePlace B6407ScaledShearPullback B6407SmallGateOrdinary
open B6407GradedShear B6407HomogeneousShear
open B6407MixedTotal (three regular)
open B6407GateOrdinary (count same_counts)
open B6407H16Total (exceptionalCount)
open B6407TerminalResultant (planeMap planeValue)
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
theorem payment_of_flat_beta6430 (hq:q=1∨q=2) (window:ResidualWindow f)
  (derivativeGate:B6407SmallGateOrdinary.DerivativeGate f)
  (sh69:1000*(f.WF-5242874)+1278*(2*count f.k 0+count f.k 1)≤315050000+1210*count f.k 3)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)≤520855)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)≤319150000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<80501)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (s:KerD45Syzygy d.D) (p0:s.P0=0)
  {p Q r:K[X]} (data:NativeFlatBetaData s p Q r) (G:PlaceInputs d.D p Q r)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree) (no:¬BetaDirect6430.J60.other d.D):
  FamilyPayment u₀ u₁ q S P Az (coreBudget6430 q):=by
 have ev:=window_charge6430 window
 have cap (i:I):f.k i≤3:=d.orders ▸ low.orderCap i
 have counts:=same_counts d cap
 have width:d.D.W_F+1-5*wY+2*(d.D.n0+d.D.n1)<520856:=by
  rw[d.weight,counts.1,counts.2.1]
  norm_num[wY]
  omega
 have threeCount:(three f).card=count f.k 3:=rfl
 have triples:count f.k 3≤90698:=by clear * - threeCount ev;omega
 exact BetaDirect6430.beta_direct_close_6430 hq f window.lower (le_trans window.weightCap (by decide))
  (window.height.trans (Nat.mul_le_mul_right _ (by decide))) cap sh69 plane tight42 (by omega) derivativeGate (by omega)
  (by omega) (by omega) den red S P Az native gap d s p0
  (native_M21_nonzero_of_middle s G.middle width) data G stable no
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
theorem pure_eq72 {p:K[X]} {a:Finset I}
    (d:NativeAt f z p a):AlphaTerminalLog6430.pureFive72 d.D=B64TopBand70.pureFive72 f:=by
 ext i
 simp only [AlphaTerminalLog6430.pureFive72,B64TopBand70.pureFive72,Finset.mem_filter,d.orders,
    d.slopeFibre i,d.oddStable i 3 (Or.inl rfl),d.oddStable i 5 (Or.inr rfl),d.shift4Stable72 i]

theorem one_eq71 {p:K[X]} {a:Finset I}
    (d:NativeAt f z p a):AlphaTerminalLog6430.narrowOne71 d.D=B64TopBand70.ones f:=by
 ext i
 rw[AlphaTerminalLog6430.narrowOne71,B64TopBand70.ones,Finset.mem_filter,Finset.mem_filter]
 simp only [Finset.mem_univ,true_and,d.orders,ne_eq,d.slopeFibre i,d.oddStable i 5 (.inr rfl)]
 by_cases na:B6407LabelFibre.exceptional f i
 ·simp [na]
 ·rw [d.slopeDegree71 i na]

theorem payment_of_cross6430 (hq:q=1∨q=2) (window:ResidualWindow f)
  (gate:DerivativeGate f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)≤520855)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)≤319150000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<80501)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (clean:B6407LowTangent.CubicJetsStable f z)
  (ready:Outer72.Ready f S) (hzS:z∈S)
  (row:CrossObjective6430 d.D):
  FamilyPayment u₀ u₁ q S P Az (coreBudget6430 q):=by
 have ev:=window_charge6430 window
 have cap (i:I):f.k i≤3:=d.orders ▸ low.orderCap i
 have counts:=same_counts d cap
 have w:=(factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)≤ f.WF at w
 have upper:=window.weightCap
 have threeCount:(three f).card=count f.k 3:=rfl
 unfold DerivativeGate at gate
 unfold CrossObjective6430 at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable,← B6407H16Total.exceptional_eq_native d] at row
 rcases freshSplit64 hq window plane tight42 native gap cap den red with paid|saved
 ·exact paid
 rcases row with row | row | row | row | row | row | row | row | row | (row | row | row | row | row | row | row | row | row | row | row) | (row | row | row | row | row | row | row)
 ·have pass:=B6430CrossDirectShear.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) saved row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B6430CrossDirectShear.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·have pass:=B6432CrossCompanionShear.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) saved row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B6432CrossCompanionShear.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·have pass:=B6438LowerCrossShear.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) saved row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B6438LowerCrossShear.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·have pass:=B6440Quotient.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B6440Quotient.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·have pass:=B6439Fourth3.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B6439Fourth3.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·have pass:=B6439Fourth4.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B6439Fourth4.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·have pass:=B6450Supplement0.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B6450Supplement0.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·have pass:=B6450Supplement1.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B6450Supplement1.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·have pass:=B6440Product.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B6440Product.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·have pass:=B6443XX.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B6443XX.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·have pass:=B6449Fresh.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B6449Fresh.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·have pass:=B6449Plain.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B6449Plain.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·have pass:=B63CrossPb.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) saved row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B63CrossPb.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·have pass:=B63CrossNq.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) saved row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B63CrossNq.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·have pass:=B63CrossNr.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B63CrossNr.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·have pass:=B63CrossMu.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) saved row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B63CrossMu.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·have pass:=B63CrossLo.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) saved row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B63CrossLo.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·have pass:=B64CrossResidue.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) saved row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B64CrossResidue.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·have pass:=B65CrossExtra.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) saved row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B65CrossExtra.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·have pass:=B66CrossExtra.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B66CrossExtra.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·have pass:=B6447Even.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) saved row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B6447Even.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·have pass:=B6461Even.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B6461Even.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·rw[B64CrossE8.narrow_eq65 d] at row
  have pass:=B64CrossE8.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (thinTwos46 f).card (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) (Int.natCast_nonneg _) (B64CrossE8.thin_count65 f) row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B64CrossE8.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·rw[B69CrossRight.narrow_eq65 d] at row
  have pass:=B69CrossRight.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (thinTwos46 f).card (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) (Int.natCast_nonneg _) (B69CrossRight.thin_count65 f) row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B69CrossRight.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·rw[B64CrossE8.narrow_eq65 d,one_eq71 d,pure_eq72 d] at row
  obtain ⟨small,line73,room,cut⟩:=row
  have size:(B64TopBand70.extra f).card≤43000:=by
   rw[B64TopBand70.extra_card]
   have:=B64TopBand70.ones_count f
   omega
  obtain ⟨hE,gateE,hd,safe⟩:=ready
  have oc:((Outer72.spots d.D).card:ℤ)≤hE.natDegree:=
    Int.ofNat_le.mpr (Outer72.spot_max d (safe z hzS).1 (safe z hzS).2)
  have mm:(B64TopBand70.ones f).card≤43000:=by
    rw[B64TopBand70.extra_card] at size;clear * - size;omega
  have cap73:hE.natDegree+5242874≤f.WF:=by
   let aa:=Outer72.cf f.F 1 4
   have an:aa≠0:=by
    unfold aa Outer72.cf
    rw[←f.quartic,coeff_natDegree]
    apply leadingCoeff_ne_zero.mpr
    intro z73
    have qu:=f.quartic
    rw[z73,natDegree_zero] at qu
    exact (by decide : (0:ℕ) ≠ 4) qu
   have ht73:hE.natDegree≤aa.natDegree:=natDegree_le_of_dvd (gateE.all 4) an
   have bound:aa.natDegree+4*1048575+1048574≤f.WF:=
    (wdeg_le_iff _ _ _).mp f.fw.le 1 4 aa.natDegree
      (by change aa.coeff _≠0;rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr an)
   omega
  have lineCost73:7296*(B64TopBand70.extra f).card+320*hE.natDegree≤390120320:=by
   rw[B64TopBand70.extra_card]
   have:=B64TopBand70.ones_count f
   omega
  have mcost:=lineCost73
  rw[B64TopBand70.extra_card] at mcost
  have pass:=B64TopBand70.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) den.natDegree (thinTwos46 f).card (B64TopBand70.ones f).card (B64TopBand70.pureFive72 f).card hE.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by omega) (by omega) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by omega) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast mm) (by exact_mod_cast hd) (by omega)
   (by linarith only[room,oc]) (by linarith only[cut,oc])
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B64TopBand70.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap size hE gateE hd lineCost73 (fun z hz=>(safe z hz).1) pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·rw[B64CrossE8.narrow_eq65 d] at row
  obtain ⟨small,room,cut⟩:=row
  have pass:=B64SharpThin69.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) den.natDegree (thinTwos46 f).card
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by omega) (by omega) (Int.natCast_nonneg _) (by omega) (by linarith only[room]) (by linarith only[cut])
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B64SharpThin69.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap (by omega) pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·obtain ⟨room,cut⟩:=row
  have thin:=Finset.card_le_card (B64FlatSquare69.thin_le65 f)
  rw[B64FlatSquare69.excTwo_card_eq] at thin
  have small:(thinTwos46 f).card≤272093:=by omega
  have pass:=B64FlatSquare69.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) den.natDegree (thinTwos46 f).card
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by omega) (by omega) (Int.natCast_nonneg _) (by omega) (by omega) (by omega)
   (by have hroom:=room (by omega); linarith only[hroom]) (by linarith only[cut])
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B64FlatSquare69.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap small pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
end
section
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
open BetaDirect6430
open BetaKernel.NativeTypes in
private theorem square_odd54 {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
 {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az):
 (nativeExceptionalTwoSites d.D).card≤(eligible46 f).card+(denominator (d.D.gj 2)).natDegree:=by
 let D:=d.D
 let L:=AlgebraicClosure K
 let g:=algebraMap K L
 let p:=(D.gj 2).map g
 let U:=nativeExceptionalTwoSites D
 let V:=U \ eligible46 f
 let S:=V.map nativeDomainEmbedding
 have sub:S⊆p.roots.toFinset:=by
  intro x hx
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
  apply Multiset.mem_toFinset.mpr
  have nz:p≠0:=(Polynomial.map_ne_zero_iff g.injective).mpr D.g2_ne_zero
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
   change i∈nativeExceptionalTwoSites d.D at ht
   rw[nativeExceptionalTwoSites_fibre] at ht
   obtain ⟨two,ex⟩:=(Finset.mem_filter.mp ht).2
   exact Finset.mem_union_left _ (hit_even54 d i (by rw[←d.orders];exact two) ((d.slopeFibre i).mp ex) n)
  unfold p at pos ⊢
  rw[show nativeDomainEmbedding i=g (BinaryIRSProfile.domain i) from rfl,
    ←eq_rootMultiplicity_map g.injective] at pos ⊢
  clear * - pos hole
  omega
 have eq:=reduced_leading_degree_eq_odd_sum g (D.gj 2) D.g2_ne_zero p.roots.toFinset
  (Finset.Subset.refl _)
 have low:V.card≤(denominator (D.gj 2)).natDegree:=by
  rw[eq,←show S.card=V.card from Finset.card_map _]
  exact bound.trans (Finset.sum_le_sum_of_subset sub)
 have partition:U.card=V.card+(U ∩ eligible46 f).card:=(Finset.card_sdiff_add_card_inter U (eligible46 f)).symm
 have lr:=(Finset.card_le_card (Finset.inter_subset_right (s₁:=U) (s₂:=eligible46 f)))
 change U.card≤(eligible46 f).card+(denominator (D.gj 2)).natDegree
 omega
variable {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
variable {S:Finset K} {P:K→ K[X]} {Az:K→ Finset I} {z:K}
set_option maxHeartbeats 900000 in
theorem payment_of_square_beta6430 (hq:q=1∨q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)≤520855)
  (short:1000*(f.WF-5242874)+1300*(2*count f.k 0+count f.k 1)≤315865000+1197*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<80501)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:Square6430.BetaObjective d.D):
  FamilyPayment u₀ u₁ q S P Az (coreBudget6430 q):=by
 have ev:=window_charge6430 window
 have cap (i:I):f.k i≤3:=d.orders ▸ low.orderCap i
 have counts:=same_counts d cap
 have w:=(factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)≤ f.WF at w
 have upper:=window.weightCap
 unfold Square6430.BetaObjective at row
 obtain ⟨row,bn,enough⟩:=row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at row
 have height:=window.height
 have ht:=window.lower
 have eq:(three f).card=count f.k 3:=rfl
 have ex:(nativeExceptionalTwoSites d.D).card=exceptionalCount f:=by
  rw[nativeExceptionalTwoSites_fibre,B6407H16Total.exceptional_eq_native d]
  rfl
 have cov:(nativeExceptionalTwoSites d.D).card≤(eligible46 f).card:=by
  apply Finset.card_le_card
  intro i hi
  apply Finset.mem_union_left
  obtain ⟨two,root⟩:=(Finset.mem_filter.mp hi).2
  rcases enough i hi with aa|bb
  ·rw[nativeExceptionalTwoSites_fibre] at hi
   exact hit_even54 d i (by rw[←d.orders];exact two)
     ((d.slopeFibre i).mp (Finset.mem_filter.mp hi).2.2) aa
  ·have pos:=(rootMultiplicity_pos d.D.g2_ne_zero).mpr (show (d.D.gj 2).IsRoot (BinaryIRSProfile.domain i) from root)
   exact hit_thinTwos46 d i two bn (by omega) bb
 rw[ex] at cov
 have en:(exceptionalCount f:ℤ)+3*(count f.k 3:ℤ)≤272094:=by clear * - ev eq;omega
 rcases (show (exceptionalCount f:ℤ)≤78000∨78000≤(exceptionalCount f:ℤ) by omega) with side|side
 ·have cash:(exceptionalCount f:ℤ)≤(selectedSmall67 f).card:=by
   rw[selectedSmall67_card]
   clear * - en side cov;omega
  have bill:=row.1 (exceptionalCount f) (selectedSmall67 f).card (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (by rw[ex]) en side (Int.natCast_nonneg _) cash
  have oneBound:(markedOnesSmall67 f).card≤count f.k 1:=by
   apply Finset.card_le_card
   intro i hi
   exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mem_shallowOnes.mp (Finset.mem_inter.mp hi).2).1⟩
  have twoBound:((selectedSmall67 f).card:ℤ)≤(markedTwosSmall67 f).card+(count f.k 1:ℤ):=by
   rw[credit_cardSmall67,Nat.cast_add]
   clear * - oneBound;omega
  have paid:SquarePayer60.AffinePassFor f den.natDegree false:=
   SquarePayer60.affinePass_of_common q hq (by clear * - ht;omega) (by clear * - upper;omega)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (by clear * - plane ht;omega) (by clear * - en;omega)
    (by clear * - w;omega) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (by clear * - short ht;omega) en bill.1 (by linarith only[bill.2,twoBound])
  exact SquarePayer60.payment_6430_of_surplus hq f window.lower (le_trans window.weightCap (by decide)) height
   den red cap (by omega) (by omega) S P Az native gap
   (SquarePayer60.surplus_of_affine hq f window.lower height cap den red paid)
 ·have cash:(exceptionalCount f:ℤ)≤(selectedLarge67 f).card:=by
   rw[selectedLarge67_card]
   clear * - en side cov;omega
  have bill:=row.2 (exceptionalCount f) (selectedLarge67 f).card (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (by rw[ex]) en side (Int.natCast_nonneg _) cash
  have oneBound:(markedOnesLarge67 f).card≤count f.k 1:=by
   apply Finset.card_le_card
   intro i hi
   exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mem_shallowOnes.mp (Finset.mem_inter.mp hi).2).1⟩
  have twoBound:((selectedLarge67 f).card:ℤ)≤(markedTwosLarge67 f).card+(count f.k 1:ℤ):=by
   rw[credit_cardLarge67,Nat.cast_add]
   clear * - oneBound;omega
  have paid:SquareLarge67.AffinePassFor f den.natDegree false:=
   SquareLarge67.affinePass_of_common q hq (by clear * - ht;omega) (by clear * - upper;omega)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (by clear * - plane ht;omega) (by clear * - en;omega)
    (by clear * - w;omega) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (by clear * - short ht;omega) en bill.1 (by linarith only[bill.2,twoBound])
  exact SquareLarge67.payment_6430_of_surplus hq f window.lower (le_trans window.weightCap (by decide)) height
   den red cap (by omega) (by omega) S P Az native gap
   (SquareLarge67.surplus_of_affine hq f window.lower height cap den red paid)


theorem payment_of_pure_beta64 (hq:q=1∨q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)≤520855)
  (short:1000*(f.WF-5242874)+1300*(2*count f.k 0+count f.k 1)≤315865000+1197*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<80501)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:Square6430.PureBetaObjective64 d.D):
  FamilyPayment u₀ u₁ q S P Az (coreBudget6430 q):=by
 have ev:=window_charge6430 window
 have cap (i:I):f.k i≤3:=d.orders ▸ low.orderCap i
 have counts:=same_counts d cap
 have w:=(factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)≤ f.WF at w
 have upper:=window.weightCap
 unfold Square6430.PureBetaObjective64 at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at row
 have height:=window.height
 have ht:=window.lower
 have eq:(three f).card=count f.k 3:=rfl
 have ex:(nativeExceptionalTwoSites d.D).card=exceptionalCount f:=by
  rw[nativeExceptionalTwoSites_fibre,B6407H16Total.exceptional_eq_native d]
  rfl
 have cov:=square_odd54 d
 rw[ex,stable] at cov
 have en:(exceptionalCount f:ℤ)+3*(count f.k 3:ℤ)≤272094:=by clear * - ev eq;omega
 have cash:(241132:ℤ)≤(selected60 f).card ∨
   (exceptionalCount f:ℤ)-den.natDegree≤(selected60 f).card:=by
  rw[selected60_card]
  clear * - cov;omega
 have bill:=row (exceptionalCount f) (selected60 f).card (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by rw[ex]) (by clear * - en;omega) (Int.natCast_nonneg _) cash
 have paid:SquarePure64.AffinePassFor f den.natDegree false:=
  SquarePure64.affinePass_of_common q hq (by clear * - ht;omega) (by clear * - upper;omega)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by clear * - plane ht;omega) (by clear * - en;omega)
   (by clear * - w;omega) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by clear * - short ht;omega) en bill.1 (by linarith only[bill.2,Int.natCast_nonneg (tightMarked60 f).card])
 exact SquarePure64.payment_6430_of_surplus hq f window.lower (le_trans window.weightCap (by decide)) height
  den red cap (by omega) (by omega) S P Az native gap
  (SquarePure64.surplus_of_affine hq f window.lower height cap den red paid)

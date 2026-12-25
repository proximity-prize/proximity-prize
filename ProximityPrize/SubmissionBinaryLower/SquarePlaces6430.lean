import ProximityPrize.SubmissionBinaryLower.FlatLeading6430
import ProximityPrize.SubmissionBinaryLower.FarkasCore
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.mul 2 (.v 3)) (.mul 2 (.v 4))) (.mul 8 (.v 5))) (.v 6)) (.add (.add (.add (.k 2097152) (.mul 2 (.v 0))) (.mul 8 (.v 1))) (.v 2))
private noncomputable def fr1:FQ.R:=.le (.add (.mul 8 (.v 1)) (.v 2)) (.add (.add (.add (.mul 2 (.v 4)) (.mul 2 (.v 7))) (.mul 8 (.v 8))) (.v 6))
private noncomputable def fr2:FQ.R:=.le (.v 8) (.v 5)
private noncomputable def fr3:FQ.R:=.eq (.sub (.add (.k 1048576) (.v 0)) (.v 3)) (.neg (.v 7))
private noncomputable def fr4:FQ.R:=.lt (.add (.add (.add (.mul 2 (.v 2)) (.mul 2 (.v 3))) (.mul 8 (.v 4))) (.v 5)) (.add (.add (.add (.k 2097152) (.mul 2 (.v 0))) (.mul 8 (.v 1))) (.v 8))
private noncomputable def fr5:FQ.R:=.le (.add (.mul 8 (.v 1)) (.v 8)) (.add (.add (.add (.mul 2 (.v 3)) (.mul 2 (.v 6))) (.mul 8 (.v 7))) (.v 5))
private noncomputable def fr6:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fr7:FQ.R:=.eq (.sub (.add (.k 1048576) (.v 0)) (.v 2)) (.neg (.v 6))
private noncomputable def fr8:FQ.R:=.lt (.sub (.mul 2 (.v 0)) (.v 3)) (.add (.v 1) (.v 2))
private noncomputable def fr9:FQ.R:=.eq (.v 4) (.k 0)
private noncomputable def fr10:FQ.R:=.eq (.v 5) (.mul 2 (.v 6))
private noncomputable def fr11:FQ.R:=.eq (.v 2) (.sub (.sub (.v 0) (.v 4)) (.v 5))
private noncomputable def fr12:FQ.R:=.eq (.add (.v 3) (.v 1)) (.add (.v 7) (.mul 2 (.v 6)))
private noncomputable def fr13:FQ.R:=.eq (.v 7) (.v 0)
private noncomputable def fr14:FQ.R:=.lt (.add (.v 1) (.v 2)) (.sub (.mul 2 (.v 0)) (.v 3))
private noncomputable def fr15:FQ.R:=.lt (.sub (.v 1) (.v 0)) (.neg (.v 0))
private noncomputable def fr16:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr17:FQ.R:=.lt (.sub (.v 0) (.k 1)) (.neg (.k 0))
private noncomputable def fr18:FQ.R:=.le (.k 1) (.v 0)
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr0,fr1,fr2,fr3],[1,1,8,2]⟩,⟨[fr4,fr5,fr6,fr7],[1,1,8,2]⟩]
private theorem frk0:FQ.allOk 9 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr8,fr9,fr10,fr11,fr12,fr13],[1,(-1),(-1),1,1,1]⟩,⟨[fr14,fr9,fr10,fr11,fr12,fr13],[1,1,1,(-1),(-1),(-1)]⟩]
private theorem frk1:FQ.allOk 8 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr15,fr16],[1,1]⟩]
private theorem frk2:FQ.allOk 2 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc3:List FQ.C:=[⟨[fr17,fr18],[1,1]⟩]
private theorem frk3:FQ.allOk 1 frc3=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open B6407ExteriorNative
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 770000
attribute [local irreducible] Ndom
set_option maxRecDepth 4900
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
private theorem nz (p:K[X]) (pn:p≠0):planeMap p≠0:=
 fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private noncomputable def support (u:G):Finset L:=
 (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
private theorem sum_extension (u:E) (un:u≠0) (s:Finset L) (h:support (ext u)⊆s):
  (∑ x∈s,ord x (ext u))=spatialDegree u:=by
 rw[sum_ord_eq_intDegree _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)]
 exact spatialDegree_extend jK u un
private theorem Mn:planeMap Ndom≠0:=nz _ (fun z => by
 have h:=locator_degree
 rw[z,natDegree_zero] at h
 omega)
private theorem flat_one60 {D:KerD45Data} (S:KerD45Syzygy D)
  (p0:S.P0≠0) (p q r:K[X]) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (x:L)
  (low1:squarePolarAllowance D x=1)
  (one:orderOneCredit D x=1)
  (R T:E) (norm:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (cap:∀i,D.k i≤3)
  (al:2*max 0 (-ord x (ext (nativePolarQuotient S p q)))≤ord x (ext (planeMap (D.gj 2)))+2) :
  1≤2*ord x (ext (nativeDeterminantValue p q r))+2*ord x (ext (nativeShiftedQuotient S q r))+
   8+ord x (ext (planeMap (D.gj 2))):=by
 let v:=ext (planeValue S)
 let P:=ext (planeMap p)
 let Q:=ext (planeMap q)
 let B:=ext (planeMap r)
 let M:=ext (planeMap Ndom)
 let k:=ext (nativeDeterminantValue p q r)
 let J:=ext (nativePolarQuotient S p q)
 let U:=ext (nativeShiftedQuotient S q r)
 have qN:Q≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn)
 have mN:M≠0:=(_root_.map_ne_zero ext).mpr Mn
 have kN:k≠0:=(_root_.map_ne_zero ext).mpr (native_determinant_nonzero S p q r p2 q2 r2)
 have uN:U≠0:=(_root_.map_ne_zero ext).mpr (native_shifted_quotient_nonzero S p0 q r q2 r2)
 have hxLow:x∈squarePolarLowNodes D:=by
  by_contra h
  unfold squarePolarAllowance at low1
  rw[if_neg h] at low1
  omega
 obtain ⟨i,_,ix'⟩:=Finset.mem_map.mp hxLow
 have me:ord x M=1:=square_polar_order_locator x ⟨i,ix'.symm⟩
 have line:M*J=Q*v+P:=by
  have h:planeMap Ndom*nativePolarQuotient S p q=planeMap q*planeValue S+planeMap p:=by
   unfold nativePolarQuotient
   rw[mul_comm (planeMap Ndom),div_mul_cancel₀ _ Mn]
  simpa only [M,J,Q,P,v,map_mul,map_add] using congrArg ext h
 have det:M^2*k=P^2+Q*B:=by
  have h:(planeMap Ndom)^2*nativeDeterminantValue p q r=(planeMap p)^2+planeMap q*planeMap r:=by
   unfold nativeDeterminantValue
   rw[mul_comm ((planeMap Ndom)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only [M,k,P,Q,B,map_mul,map_pow,map_add] using congrArg ext h
 have quot:M^2*U=B+Q*v^2:=by
  have h:(planeMap Ndom)^2*nativeShiftedQuotient S q r=planeMap r+planeMap q*(planeValue S)^2:=by
   unfold nativeShiftedQuotient
   rw[mul_comm ((planeMap Ndom)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only [M,U,B,Q,v,map_mul,map_pow,map_add] using congrArg ext h
 have P0:0≤ ord x P:=by dsimp only[P]; rw[extended_polynomial_order]; positivity
 have Q0:0≤ ord x Q:=by dsimp only[Q]; rw[extended_polynomial_order]; positivity
 have B0:0≤ ord x B:=by dsimp only[B]; rw[extended_polynomial_order]; positivity
 have Pv:0≤ ord x (P^2*v):=polynomial_product_regular S 2 0 p p2 x
 have Qv:0≤ ord x (Q^2*v):=polynomial_product_regular S 2 1 q q2 x
 have Bv:0≤ ord x (B^2*v):=polynomial_product_regular S 1 0 r r2 x
 have kBound:max 0 (-ord x v)-2≤ ord x k:=by
  have h:=general_determinant_order_off_high (p:=P) (q:=Q) (r:=B) (M:=M) (v:=v) (k:=k)
   x qN mN kN det P0 Q0 B0 Pv Qv Bv
  rw[me] at h
  omega
 let m:=max 0 (-ord x v)
 let a:=ord x (ext (planeMap (D.gj 2)))
 have an:0≤a:=by unfold a;rw[extended_polynomial_order];positivity
 change 2*max 0 (-ord x J)≤a+2 at al
 change 1≤2*ord x k+2*ord x U+8+a
 have ma:0≤m:=le_max_left _ _
 have mq:m≤2*ord x Q:=by
  by_cases z:v=0
  ·unfold m
   rw[z,general_ord_zero]
   omega
  rw[ord_mul x (pow_ne_zero _ qN) z,ord_pow x qN] at Qv
  unfold m
  omega
 have uq:Q*v^2=0∨max (-2*m) (min 0 (1+ord x J)-m)≤ord x (Q*v^2):=by
  by_cases z:v=0
  ·left;rw[z,zero_pow (by decide:2≠0),mul_zero]
  have t:Q*v=M*J+P:=by rw[line,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have qv:=mul_ne_zero qN z
  have lj:M*J=0∨1+ord x J≤ord x (M*J):=by
   by_cases b:J=0
   ·left;rw[b,mul_zero]
   right;rw[ord_mul x mN b,me]
  have b:=general_ord_add_lower x (show M*J+P≠0 by rw[←t];exact qv) lj (.inr P0)
  rw[←t,ord_mul x qN z] at b
  right
  rw[ord_mul x qN (pow_ne_zero _ z),ord_pow x z]
  clear * - b Q0
  unfold m
  omega
 have u:=general_ord_add_lower x (show B+Q*v^2≠0 by rw[←quot];exact mul_ne_zero (pow_ne_zero _ mN) uN)
  (.inr B0) uq
 rw[←quot,ord_mul x (pow_ne_zero _ mN) uN,ord_pow x mN,me] at u
 change m-2≤ ord x k at kBound
 by_cases c:a=0∨0<m
 ·have pos:0<m→ext (planeValue S+planeMap (C 0))≠0 ∧
    ord x (ext (planeValue S+planeMap (C 0)))=1-squarePolarAllowance D x-m:=by
   intro hm
   rw[map_zero,map_zero,add_zero,low1]
   change v≠0∧ord x v=_
   unfold m at hm ⊢
   constructor
   ·intro z;rw[z,general_ord_zero] at hm;omega
   omega
  have d:=one_determinant48 S p q r qn p2 q2 r2 R T norm x 0 1 m me ma mq pos one c
  have vn:0≤alphaThreeCredit D x:=by unfold alphaThreeCredit;split<;>omega
  change m+1≤ord x k-4*alphaThreeCredit D x+2*squarePolarAllowance D x at d
  clear * - al an ma low1 u d vn
  omega
 clear * - ma c u an kBound
 omega
private theorem flat_project (t a k e φ ε z v l n0 n1 ρ:ℤ)
  (p:l=n0+n1) (n0p:0≤ n0) (n1p:0≤ n1) (vp:0≤ v) (zp:0≤ z)
  (aCap:a≤ t) (ecap:0≤ε) (kcap:k+ε+5≤2*t)
  (phiCap:2*φ+ε+3≤2*t) (Rlo:524288+4*v≤ρ+k+3*l)
  (pole:2*a+4*ρ≤ max k e)
  (cmp:e≤φ+t-4∨e≤2*φ+2*ε-2)
  (comb:2097152+2*φ+8*v+z≤2*e+2*k+8*l+a)
  (more:2097152+2*φ+8*v+n1≤2*e+2*k+8*l+a):
  294594*1000000≤1000000*t+2490636*n0+1245221*n1-1108016*v-63613*z ∨
  291217*1000000≤1000000*t+2476003*n0+1237926*n1-1146104*v-72630*z ∨
  287448*1000000≤1000000*t+2387812*n0+1193814*n1-1107063*v-79247*z:=by
 by_contra! hbad
 rcases le_max_iff.mp pole with h|h<;>rcases cmp with h'|h'<;>linarith
theorem flat_objective6430 {D:KerD45Data}
  (s:KerD45Syzygy D) (p0:s.P0≠0)
  (p q r:K[X]) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (On:rationalOdd (nativeBetaCoefficient D)≠0)
  (qd:q.derivative=0) (prod:nativeDifferentiatedProduct D q=0)
  (R T:E) (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<508141)
  (gateI:3000*((D.W_F:ℤ)-5242874)+4059*((D.n0+D.n1:ℕ):ℤ)<1017480000+2473*(D.n3:ℤ))
  (cap: ∀ i,D.k i≤3)
  (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0):
  CrossObjective6430 D:=by
 let t:ℤ:=(D.W_F:ℤ)-5242874
 let l:ℤ:=(D.n0+D.n1:ℕ)
 let a:ℤ:=(D.gj 2).natDegree
 let Kd:=nativeDeterminantValue p q r
 let k:=spatialDegree Kd
 let E₀:=planeMap q*nativeShiftedQuotient s q r
 let e:=spatialDegree E₀
 let ε:=max 0 (spatialDegree (planeValue s)-wY)
 let φ:=spatialDegree (rationalOdd (nativeBetaCoefficient D))
 let ρ:=spatialDegree R
 have bn:D.gj 1≠0:=fun z=> p0 (native_P0_zero_of_middle_zero s z)
 have w0:5242874≤ D.W_F:=by
  have h:=D.hWF_lo
  change 5242875≤ D.W_F+1 at h
  omega
 have w:(wY:ℤ)=1048575:=by decide
 have qdeg:=native_nonsquare_q_degree bn q qn q2 width On
 have uN:=native_shifted_quotient_nonzero s p0 q r q2 r2
 have kN:Kd≠0:=native_determinant_nonzero s p q r p2 q2 r2
 have EN:E₀≠0:=mul_ne_zero (nz _ qn) uN
 have phiCap:2*φ+ε+3≤2*t:=by
  have u:=native_wronskian_cap_with_excess s 2 1 q qn q2
  change 2*(q.natDegree:ℤ)+ε≤2*(D.W_F:ℤ)+1-2*(2:ℤ)*wY-2*(1:ℤ)*wY-2*wY at u
  change (q.natDegree:ℤ)=1048576+φ at qdeg
  unfold t
  omega
 have kcap:k+ε+5≤2*t:=by
  have h:=native_wronskian_quotient_cap s kN p2 q2 r2
  change k+ε+5≤2*((D.W_F:ℤ)+1-5242875) at h
  unfold t
  omega
 have aCap:a≤ t:=by
  have e:=D.natDegree_gj_le 2
  change (D.gj 2).natDegree≤ D.W_F+1-5242875 at e
  unfold a t
  omega
 have ⟨Rn,Rlo⟩:=native_R_degree_lower_no_a_three s p0 bn p q r qn p2 q2 r2 R T Tn norm cap gateI
 have Rlo':524288+4*(D.n3:ℤ)≤ρ+k+3*l:=Rlo
 have loss:(1048576+φ)-e= -spatialDegree (nativeShiftedQuotient s q r):=by
  unfold e E₀
  rw[spatialDegree_mul (nz _ qn) uN,spatialDegree_algebraMap,qdeg]
  ring
 have rcap:=native_r_wronskian_degree_cap s r r2
 have cmp:=native_shifted_degree_max s q r qn uN qdeg rcap
 have polar:=native_polar_degree_comparison s p q r p2 q2 r2 R T Rn norm
 let u:=nativeShiftedQuotient s q r
 let a₀:=planeMap (D.gj 2)
 let lead:=((D.gj 2).map jK).roots.toFinset
 let set:=(support (ext Kd) ∪ support (ext u)) ∪
   (support (ext a₀) ∪ (lead ∪ (threePolarNodes D∪orderOneSites D)))
 have ks:=sum_extension Kd kN set (Finset.subset_union_left.trans Finset.subset_union_left)
 have us:=sum_extension u uN set (Finset.subset_union_right.trans Finset.subset_union_left)
 have ca:support (ext a₀)⊆set:=Finset.subset_union_left.trans Finset.subset_union_right
 have co:lead ∪ (threePolarNodes D∪orderOneSites D)⊆set:=Finset.subset_union_right.trans Finset.subset_union_right
 have three:=sum_threeSiteIndicator_eq D cap set ((Finset.subset_union_left.trans Finset.subset_union_right).trans co)
 have one:=sum_one_credit D set ((Finset.subset_union_right.trans Finset.subset_union_right).trans co)
 have slots:=sum_allowance_le D set
 have asum:=sum_extension a₀ (nz _ D.g2_ne_zero) set ca
 have asum':(∑ x∈set,ord x (ext a₀))=((D.gj 2).natDegree:ℤ):=by
  dsimp only[a₀] at asum
  rw[spatialDegree_algebraMap] at asum
  exact asum
 let z:ℤ:=(B6407ScaledShearPullback.denominator (D.gj 2)).natDegree
 let odd (x:L):=ord x (ext a₀)%2
 have osum:(∑ x∈set,odd x)=z:=by
  have h:=reduced_leading_degree_eq_odd_sum jK (D.gj 2) D.g2_ne_zero set
   (Finset.subset_union_left.trans co)
  unfold z
  rw[h,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[odd,a₀]
  rw[extended_polynomial_order];omega
 have row (x:L) (_:x∈set):
   8*threeSiteIndicator D x+odd x≤2*ord x (ext Kd)+2*ord x (ext u)+
    8*squarePolarAllowance D x+ord x (ext a₀):=by
  let J:=ext (nativePolarQuotient s p q)
  let i:=squarePolarAllowance D x
  have al:2*max 0 (-ord x J)≤ ord x (ext a₀)-odd x+2*i:=
   flat_leading6430 s bn p q r qn p2 q2 r2 On qd prod R T norm cap x
  have aa:0≤ ord x (ext a₀):=by unfold a₀;rw[extended_polynomial_order];positivity
  have ii:i=0∨i=1:=by unfold i squarePolarAllowance;split<;>simp
  change 8*threeSiteIndicator D x+odd x≤2*ord x (ext Kd)+2*ord x (ext u)+8*i+ord x (ext a₀)
  by_cases tr:x∈threePolarNodes D
  ·have ht:threeSiteIndicator D x=1:=if_pos tr
   have h:4≤ ord x (ext Kd)+max 0 (-ord x J)+ord x (ext u):=
    companion_three6430 s p0 bn p q r qn p2 q2 r2 cap primitive x tr
   clear * - al ii ht h
   omega
  have ht:threeSiteIndicator D x=0:=if_neg tr
  have h: -4*i≤ ord x (ext Kd)+max 0 (-ord x J)+ord x (ext u):=
   (native_general_companion_places s p0 bn p q r qn p2 q2 r2 R T Tn norm cap x).1
  rcases ii with i0|i1
  ·clear * - al h i0 ht
   omega
  by_cases jp:ord x J<0
  ·have h': -3≤ ord x (ext Kd)+(-ord x J)+ord x (ext u):=
    native_general_companion_place_low_neg_J s p0 p q r qn p2 q2 r2 x i1 jp
   clear * - al h' i1 jp ht
   omega
  ·clear * - h aa ht jp i1
   unfold odd at *
   omega
 have row1 (x:L) (hx:x∈set):
   8*threeSiteIndicator D x+orderOneCredit D x≤2*ord x (ext Kd)+2*ord x (ext u)+
    8*squarePolarAllowance D x+ord x (ext a₀):=by
  by_cases is1:orderOneCredit D x=1
  swap
  ·have h:=row x hx
   unfold odd at h
   clear * - h is1
   have z:orderOneCredit D x=0:=by
    unfold orderOneCredit at is1 ⊢
    by_cases v:x∈orderOneSites D
    ·rw[if_pos v] at is1;exact (is1 rfl).elim
    exact if_neg v
   omega
  have i:squarePolarAllowance D x=1:=by
   have h:=(one_allowance6430 D x).2
   rw[is1] at h
   clear * - h
   unfold squarePolarAllowance at h ⊢
   by_cases v:x∈squarePolarLowNodes D
   ·exact if_pos v
   rw[if_neg v] at h;omega
  have zero:threeSiteIndicator D x=0:=by
   clear * - is1
   unfold orderOneCredit at is1
   unfold threeSiteIndicator
   split
   ·rename_i tr
    obtain ⟨j,hj,ej⟩:=Finset.mem_map.mp tr
    obtain ⟨h,hh,eh⟩:=Finset.mem_map.mp (show x∈orderOneSites D from by by_contra h;rw[if_neg h] at is1;omega)
    have eq:=BinaryIRSProfile.domain.injective ((jK).injective (ej.trans eh.symm))
    have t: D.k j=3:=(Finset.mem_filter.mp hj).2
    have s1:D.k h=1:=(Finset.mem_filter.mp hh).2
    rw[eq] at t
    omega
   rfl
  have al:=flat_leading6430 s bn p q r qn p2 q2 r2 On qd prod R T norm cap x
  have v:=flat_one60 s p0 p q r qn p2 q2 r2 x i is1 R T norm cap (by clear * - al i;dsimp only at al;omega)
  rw[zero,is1,i]
  exact (by simpa only [mul_zero,zero_add,mul_one,Kd,u,a₀] using v)
 have sum1:=Finset.sum_le_sum row1
 simp only[Finset.sum_add_distrib,←Finset.mul_sum,ks,us,asum',one,three] at sum1
 change 8*(D.n3:ℤ)+(D.n1:ℤ)≤2*k+2*spatialDegree u+8*(∑ x∈set,squarePolarAllowance D x)+a at sum1
 have summed:=Finset.sum_le_sum row
 simp only[Finset.sum_add_distrib,←Finset.mul_sum,ks,us,asum',osum,three] at summed
 change 8*(D.n3:ℤ)+z≤2*k+2*spatialDegree u+8*(∑ x∈set,squarePolarAllowance D x)+a at summed
 have combo:2097152+2*φ+8*(D.n3:ℤ)+z≤2*e+2*k+8*l+a:=by
  change (∑ x∈set,squarePolarAllowance D x)≤l at slots
  change (1048576+φ)-e= -spatialDegree u at loss
  exact Int.not_lt.mp fun ζ=>FQ.f9 frk0 0 ⟨ζ,summed,slots,loss,trivial⟩
 have combo1:2097152+2*φ+8*(D.n3:ℤ)+D.n1≤2*e+2*k+8*l+a:=by
  change (∑ x∈set,squarePolarAllowance D x)≤l at slots
  change (1048576+φ)-e= -spatialDegree u at loss
  exact Int.not_lt.mp fun ζ=>FQ.f9 frk0 1 ⟨ζ,sum1,slots,loss,trivial⟩
 have pr:=flat_project t a k e φ ε z D.n3 l D.n0 D.n1 ρ (by simp[l])
  (by positivity) (by positivity) (by positivity) (by unfold z;positivity)
  aCap (le_max_left _ _) kcap phiCap Rlo' polar cmp combo combo1
 unfold CrossObjective6430
 rcases pr with p|p|p
 ·right;left;exact p
 ·iterate 7 right
  left
  have ex:0≤(B6407H16Total.nativeExceptional D:ℤ):=by positivity
  dsimp only[t,z] at p
  linarith only[p,ex]
 iterate 10 right
 exact Or.inl p
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
namespace ProximityPrize.SubmissionBinaryLower.FirstDiscriminant6430
open Polynomial B6401Params B6407Table4Common B6407NativePlace B6407NativeLabelAssembly
open B6407TerminalResultant B6407ExteriorNative B6402HardFactor
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
section GenericOddOrder
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "ι" => (algebraMap F[X] E)
theorem alpha_odd_order_exact (x:F) {f:E} (fn:f≠0) (hodd:ord x f % 2≠0):
  rationalOdd f≠0∧ord x (rationalOdd f)=ord x f/2:=by
 let U:=rationalOdd f
 let ev:=rationalEven f
 have un:U≠0:=by
  intro z
  have hf:f=ev^2:=by
   have h:=rational_even_add_odd f
   change f=ev^2+ι (Polynomial.X:F[X])*U^2 at h
   rw[z,zero_pow (by decide:(2:ℕ)≠0),mul_zero,add_zero] at h
   exact h
  have evn:ev≠0:=fun e=> fn (by rw[hf,e,zero_pow (by decide:(2:ℕ)≠0)])
  have ho:ord x f=2*ord x ev:=by rw[hf,ord_pow x evn 2];norm_num
  omega
 refine ⟨un, ?_⟩
 let s:F:=(frobeniusEquiv F 2).symm x
 have hs:s^2=x:=by
  have h:=frobenius_apply_frobeniusEquiv_symm F 2 x
  rw[frobenius_def] at h
  exact h
 let E₁:E:=ev+ι (Polynomial.C s)*U
 let Xx:F[X]:=Polynomial.X-Polynomial.C x
 have hXx_ne:Xx≠0:=Polynomial.X_sub_C_ne_zero x
 have hXx_ord:ord x (ι Xx)=1:=by
  rw[ord_algebraMap]
  change (Polynomial.rootMultiplicity x (Polynomial.X-Polynomial.C x):ℤ)=1
  rw[Polynomial.rootMultiplicity_X_sub_C]
  simp
 have hιXx_ne:ι Xx≠0:=fun z=> hXx_ne
  ((IsFractionRing.injective F[X] E) (by simpa using z))
 let T₁:E:=ι Xx*U^2
 have hT₁_ne:T₁≠0:=mul_ne_zero hιXx_ne (pow_ne_zero 2 un)
 have hT₁_ord:ord x T₁=1+2*ord x U:=by
  rw[ord_mul x hιXx_ne (pow_ne_zero 2 un),hXx_ord,ord_pow x un 2];norm_num
 have hX_split:(Polynomial.X:F[X])=Xx+Polynomial.C s^2:=by
  dsimp only[Xx]
  rw[← Polynomial.C_pow,hs]
  ring
 have hf_eq:f=E₁^2+T₁:=by
  have h:=rational_even_add_odd f
  change f=ev^2+ι (Polynomial.X:F[X])*U^2 at h
  rw[hX_split,map_add,map_pow] at h
  have hsq:E₁^2=ev^2+(ι (Polynomial.C s))^2*U^2:=by
   dsimp only[E₁]
   rw[add_pow_char _ _ 2,mul_pow]
  dsimp only[T₁]
  linear_combination h-hsq
 change ord x U=ord x f/2
 by_cases hE:E₁=0
 ·have hft:f=T₁:=by rw[hf_eq,hE,zero_pow (by decide:(2:ℕ)≠0),zero_add]
  rw[hft,hT₁_ord]
  omega
 ·have hE2_ne:E₁^2≠0:=pow_ne_zero 2 hE
  have hE2_ord:ord x (E₁^2)=2*ord x E₁:=by rw[ord_pow x hE 2];norm_num
  rcases lt_or_gt_of_ne (show ord x (E₁^2)≠ord x T₁ by omega) with hlt | hgt
  ·have ha:=(ord_add_of_lt x hE2_ne hT₁_ne hlt).2
   rw[← hf_eq,hE2_ord] at ha
   omega
  ·have ha:=(ord_add_of_lt x hT₁_ne hE2_ne hgt).2
   rw[add_comm,← hf_eq,hT₁_ord] at ha
   omega
theorem alpha_odd_order_min_le (x:F) {f V P Q yn yd nu gamma G:E}
  (fn:f≠0) (pn:P≠0) (qn:Q≠0) (gn:gamma≠0) (Gn:G≠0)
  (g0:ord x gamma=0) (dy:0≤ord x yd)
  (Peq:P=rationalOdd f*yn^2+V*yd^2)
  (Qeq:Q=gamma^2*V+nu^2*rationalOdd f)
  (Geq:G=gamma*yn+nu*yd)
  (hodd:ord x f % 2≠0):
  min (ord x P) (ord x Q)≤ord x f/2+2*ord x G:=by
 obtain ⟨un,hu⟩:=alpha_odd_order_exact x fn hodd
 have hid:rationalOdd f*G^2=gamma^2*P+yd^2*Q:=by
  rw[Peq,Qeq,Geq,add_pow_char _ _ 2,mul_pow,mul_pow]
  linear_combination -(gamma^2*V*yd^2)*CharTwo.two_eq_zero (R:=E)
 have hUG_ne:rationalOdd f*G^2≠0:=mul_ne_zero un (pow_ne_zero 2 Gn)
 have h1:gamma^2*P=0∨ord x P≤ord x (gamma^2*P):=by
  right
  rw[ord_mul x (pow_ne_zero 2 gn) pn,ord_pow x gn,g0]
  omega
 have h2:yd^2*Q=0∨ord x Q≤ord x (yd^2*Q):=by
  by_cases hyn:yd=0
  ·left;rw[hyn,zero_pow (by decide:(2:ℕ)≠0),zero_mul]
  ·right
   rw[ord_mul x (pow_ne_zero 2 hyn) qn,ord_pow x hyn]
   omega
 have hlo:=general_ord_add_lower x (hid ▸ hUG_ne) h1 h2
 rw[← hid,ord_mul x un (pow_ne_zero 2 Gn),ord_pow x Gn,hu] at hlo
 exact hlo
end GenericOddOrder
section Scalar311
end Scalar311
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
theorem native_odd_order_min_le {D:KerD45Data} {s:KerD45Syzygy D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  (qn:q≠0) (Cn:A.discriminant≠0) (x:L)
  (hodd:ord x (ext A.layer.next) % 2≠0):
  min (ord x (ext A.P)) (ord x (ext A.Q)) ≤
   ord x (ext A.layer.next)/2+2*ord x (ext (planeMap A.G)):=by
 let V:=rationalEven A.layer.next+planeMap (C A.eta)*planeMap (X:K[X])*rationalOdd A.layer.next
 let f:=ext A.layer.next
 let v:=ext V
 let γ:=ext (planeMap (C A.gamma))
 let y:=ext (planeMap A.layer.num)
 let d:=ext (planeMap A.layer.den)
 let nu:=ext (planeMap A.nu)
 let g:=ext (planeMap A.G)
 have fn:f≠0:=(_root_.map_ne_zero ext).mpr A.layer.next_ne
 obtain ⟨pn,Qn,_,_,_,_⟩:=A.discriminant_payer_orders Cn x
 have gn:γ≠0:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr A.gamma_ne))
 have go:ord x γ=0:=extended_constant_order x _
 have dy:0≤ord x d:=by rw[extended_polynomial_order];positivity
 have qN:ext (planeMap q)≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn)
 have hGdef:A.G=C A.gamma*A.layer.num+A.nu*A.layer.den:=by
  unfold NativeAlphaData.G alphaG;exact add_comm _ _
 have Gn:g≠0:=by
  intro z
  have hq:ext (planeMap q)=f*g^2:=by
   have hw:planeMap q=A.layer.next*(planeMap A.G)^2:=A.layer.wronskian
   simpa only [f,g,map_mul,map_pow] using congrArg ext hw
  rw[z,zero_pow (by decide:(2:ℕ)≠0),mul_zero] at hq
  exact qN hq
 have Peq:ext A.P=rationalOdd f*y^2+v*d^2:=by
  have h:A.P=rationalOdd A.layer.next*(planeMap A.layer.num)^2+V*(planeMap A.layer.den)^2:=
   odd_mul_alphaY _ _ _ _
  rw[h,map_add,map_mul,map_mul,map_pow,map_pow]
  change ext (rationalOdd A.layer.next)*y^2+v*d^2=_
  rw[← rationalOdd_extend]
 have Qeq:ext A.Q=γ^2*v+nu^2*rationalOdd f:=by
  have h:A.Q=(planeMap (C A.gamma))^2*V+(planeMap A.nu)^2*rationalOdd A.layer.next:=
   alpha_locator_odd A.loc A.layer.next
  rw[h,map_add,map_mul,map_mul,map_pow,map_pow]
  change γ^2*v+nu^2*ext (rationalOdd A.layer.next)=_
  rw[← rationalOdd_extend]
 have Geq:g=γ*y+nu*d:=by
  simpa only [g,γ,y,nu,d,map_add,map_mul] using congrArg (fun u=> ext (planeMap u)) hGdef
 exact alpha_odd_order_min_le x fn pn Qn gn Gn go dy Peq Qeq Geq hodd
end NativeGlobal311
end ProximityPrize.SubmissionBinaryLower.FirstDiscriminant6430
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
private theorem nz (p:K[X]) (pn:p≠0):planeMap p≠0 :=
 fun z => pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private theorem Mn:planeMap Ndom≠0:=nz _ (fun z => by
 have h:=locator_degree
 rw[z,natDegree_zero] at h
 omega)
private theorem square_local {a b Q M k u V:G} (x:L) (e m i c:ℤ)
  (bn:b≠0) (me:ord x M=e) (site:i=0∨i=1) (cs:c=0∨c=1)
  (a0:0≤ ord x a) (bH : -i≤ ord x b-e)
  (ab:ord x a+ord x b=ord x M+2*ord x Q)
  (m0:0≤ m) (mC:m+4*c≤2*ord x Q)
  (kC:2*((m+1)/2)-2*i+4*c≤ ord x k)
  (uC : -ord x u≤ max 0 (2*m-ord x Q)+2*i)
  (deep:0< m → V≠0∧ord x V=e-i-m)
  (bd:rationalDerivative (b*V)=0∨2*(e-i)≤ ord x (rationalDerivative (b*V))) :
  6*c≤ ord x k+ord x u+ord x Q+4*i ∧
   5*c+ord x a%2≤ ord x k+ord x u+ord x Q+5*i ∧
   6*c≤ ord x u+3*ord x Q+2*i ∧
   5*c+ord x a%2≤ ord x u+3*ord x Q+3*i:=by
 have h:6*c≤ ord x k+ord x u+ord x Q+4*i:=by
  clear * - mC kC uC m0 cs; omega
 have h₃:6*c≤ ord x u+3*ord x Q+2*i:=by
  clear * - mC uC m0 cs; omega
 have impossible (ii:i=0) (ao:ord x a%2=1) (mm:m=2*ord x Q) (mp:0< m):False:=by
  obtain ⟨vn,vo⟩:=deep mp
  have bv:ord x (b*V)=2*e-ord x a:=by
   rw[ord_mul x bn vn]
   exact Int.le_antisymm (Int.not_lt.mp fun ζ=>FQ.f8 frk1 0 ⟨ζ,ii,mm,vo,ab,me,trivial⟩) (Int.not_lt.mp fun ζ=>FQ.f8 frk1 1 ⟨ζ,ii,mm,vo,ab,me,trivial⟩)
  obtain ⟨nd,od⟩:=rational_derivative_odd_order x (mul_ne_zero bn vn)
   (by clear * - ao bv; omega)
  have cb:=bd.resolve_left nd
  clear * - cb od ii a0 bv; omega
 have outside:¬ (i=0∧ord x a%2=1∧m=2*ord x Q∧0< m):=fun h => impossible h.1 h.2.1 h.2.2.1 h.2.2.2
 refine ⟨h,?_,h₃,?_⟩
 ·clear * - mC kC uC m0 cs site h ab me a0 bH outside; omega
 ·clear * - mC uC m0 cs site h₃ ab me a0 bH outside; omega
theorem square_places {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]}
  (d:NativeNonzeroSquareData s p q r) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p ^ 2=(D.gj 2*D.gj 0).derivative)
  (q2:q ^ 2=(D.gj 2*D.gj 1).derivative) (r2:r ^ 2=(D.gj 1*D.gj 0).derivative)
  (cap:∀ i,D.k i≤3)
  (primitive:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x:L) :
  let k:=ext (nativeDeterminantValue p q r)
  let u:=ext (nativeShiftedQuotient s q r)
  let Q:=ext (planeMap q)
  let a:=ext (planeMap (D.gj 2))
  let i:=squarePolarAllowance D x
  let c:=alphaThreeCredit D x
  6*c≤ ord x k+ord x u+ord x Q+4*i ∧
   5*c+ord x a%2≤ ord x k+ord x u+ord x Q+5*i ∧
   6*c≤ ord x u+3*ord x Q+2*i ∧
   5*c+ord x a%2≤ ord x u+3*ord x Q+3*i:=by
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
 have off (e:ℤ) (me:ord x M=e) (low:i₀=e) (site:e=0∨e=1) (credit:c₀=0) :
   6*c₀≤ ord x k+ord x u+ord x Q₀+4*i₀ ∧
   5*c₀+ord x a%2≤ ord x k+ord x u+ord x Q₀+5*i₀ ∧
   6*c₀≤ ord x u+3*ord x Q₀+2*i₀ ∧
   5*c₀+ord x a%2≤ ord x u+3*ord x Q₀+3*i₀:=by
  have Pv:0≤ord x (P₀ ^ 2*v):=polynomial_product_regular s 2 0 p p2 x
  have Qv:0≤ord x (Q₀ ^ 2*v):=polynomial_product_regular s 2 1 q q2 x
  have Bv:0≤ord x (B₀ ^ 2*v):=polynomial_product_regular s 1 0 r r2 x
  obtain ⟨m,m0,mC,kC,uC,_,_,deep⟩:=alpha_plane_off_high_full (p:=P₀) (q:=Q₀) (r:=B₀) (V:=v)
   (M:=M) (k:=k) (U:=u) x qN mN kN uN det quo e me (poll _) (poll _) (poll _) Pv Qv Bv
  have bd:=coefficient_derivative_regular s 1 x
  rw[credit,low]
  exact square_local (a:=a) (Q:=Q₀) (k:=k) (u:=u) (V:=v) x e m e 0
   bN me site (Or.inl rfl) a0 (by exact Int.not_lt.mp fun ζ=>FQ.f2 frk2 0 ⟨ζ,b0,trivial⟩) abOrd m0
   (by simpa using mC) (by simpa using kC) uC
   (by simpa only [sub_self,zero_sub] using deep) (Or.inr (by rw[sub_self,mul_zero]; exact bd))
 by_cases loc:∃ j:I,x=jK (BinaryIRSProfile.domain j)
 ·obtain ⟨j,ix⟩:=loc
  have me:ord x M=1:=square_polar_order_locator x ⟨j,ix⟩
  have cr:=alphaThreeCredit_at D j x ix
  by_cases hi:2≤D.k j
  ·have low:i₀=0:=by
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
   obtain ⟨_,e₂,e₃⟩:=translated_sums Q₀ P₀ B₀ v yy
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
   have bd':rationalDerivative (b*shiftedV y)=0∨2*(1-i₀)≤ord x (rationalDerivative (b*shiftedV y)):=by
    dsimp only[b,shiftedV]
    rw[low,← map_mul,rationalDerivative_extend,ix]
    have d:(2:ℤ)≤↑(2*D.k j-2:ℕ):=by omega
    exact extended_order_at_least _ _ 2 (bd.imp_right (d.trans ·))
   exact square_local (a:=a) (Q:=Q₀) (k:=k) (u:=u) (V:=shiftedV y) x 1 m i₀ c₀
    bN me (Or.inl low) cs a0 (by rw[low]; exact Int.not_lt.mp fun ζ=>FQ.f1 frk3 0 ⟨ζ,b1,trivial⟩) abOrd m0 mC
    (by simpa only [low,mul_zero,sub_zero] using kC)
    (by simpa only [low,mul_zero,add_zero] using uC)
    (by simpa only [low,sub_zero] using deep) bd'
  ·have low:i₀=1:=by
    unfold i₀ squarePolarAllowance
    apply if_pos
    exact Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,ix.symm⟩
   have credit:c₀=0:=by rw[show c₀=alphaThreeCredit D x from rfl,cr,if_neg (by omega)]
   exact off 1 me low (Or.inr rfl) credit
 ·have me:ord x M=0:=square_polar_order_locator_exterior x loc
  have low:i₀=0:=by
   unfold i₀ squarePolarAllowance
   apply if_neg
   intro h
   obtain ⟨i,_,e⟩:=Finset.mem_map.mp h
   exact loc ⟨i,e.symm⟩
  exact off 0 me low (Or.inl rfl) (alphaThreeCredit_exterior D x loc)

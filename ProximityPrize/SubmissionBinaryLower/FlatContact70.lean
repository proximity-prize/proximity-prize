import ProximityPrize.SubmissionBinaryLower.FlatPivot70
set_option Elab.async false

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Flat70
open B6407ExteriorNative
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2300000
attribute [local irreducible] Ndom
set_option maxRecDepth 4900
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
set_option maxHeartbeats 650000
open B6407TerminalCompanion
private theorem extended_ne6430 (z:K[X]) (h:z≠0) : ext (planeMap z)≠0:=en70 (nz _ h)
theorem flat_infinity70 {D:KerD45Data} (S:KerD45Syzygy D)
  (p0:S.P0≠0) (bn:D.gj 1≠0) (p q r:K[X]) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (R T:E) (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (cap: ∀ i,D.k i≤3)
  (gate:1000*((D.W_F:ℤ)-5242874)+1360*((D.n0+D.n1:ℕ):ℤ)<330350001+1053*(D.n3:ℤ)):
  R≠0 ∧ 4*spatialDegree R=2097152+4*spatialDegree T ∧
  524288+4*(D.n3:ℤ)≤ spatialDegree R+spatialDegree (nativeDeterminantValue p q r)+
   3*((D.n0+D.n1:ℕ):ℤ):=by
 let a:=planeMap (D.gj 2)
 let M:=planeMap Ndom
 let H:=(D.f1.map planeMap).eval (planeValue S)
 let k:=nativeDeterminantValue p q r
 let U:=M*T^4
 let w:=R^4+U
 let t:ℤ:=(D.W_F:ℤ)-5242874
 let l:ℤ:=(D.n0+D.n1:ℕ)
 let ε:=max 0 (spatialDegree (planeValue S)-wY)
 have aN:=nz _ D.g2_ne_zero
 have mn:M≠0:=Mn
 have Md:=locator_structure.2.1
 have md:rationalDerivative M=planeMap (C (Ndom.coeff 1)):=by
  dsimp only[M]
  rw[rationalDerivative_algebraMap,locator_structure.1]
 have mDn:rationalDerivative M≠0:=md.symm ▸ nz _ (C_ne_zero.mpr Md)
 have mU:ord (0:K) (rationalDerivative M)=0:=by rw[md,ord_algebraMap,rootMultiplicity_C,Nat.cast_zero]
 have HN:H≠0:=(general_quartic_T_upper_order (0:K) aN mn Tn mDn mU norm).1
 have UN:U≠0:=mul_ne_zero mn (pow_ne_zero _ Tn)
 have form:H/a=M^3*w:=by
  unfold w U
  rw[norm]
  ring
 have wn:w≠0:=fun z=> div_ne_zero HN aN (by rw[form,z,mul_zero])
 have h:=native_slope_spatial_cap S HN
 change spatialDegree H≤ t+4194300+4*ε at h
 have hT:=native_T_degree_lower S p0 bn p q r qn p2 q2 r2 R T Tn norm cap
 have hT3:=native_T_degree_lower_no_a_three S p0 bn p q r qn p2 q2 r2 R T Tn norm cap
 change -spatialDegree T+4*(D.n3:ℤ)≤ spatialDegree k+3*l at hT3
 have kN:k≠0:=native_determinant_nonzero S p q r p2 q2 r2
 have kcap':=native_wronskian_quotient_cap S kN p2 q2 r2
 change spatialDegree k+ε+5≤2*((D.W_F:ℤ)+1-5242875) at kcap'
 have kcap:spatialDegree k+ε+5≤2*t:=by unfold t;omega
 have A:=D.natDegree_gj_le 2
 have wf:=D.hWF_lo
 change (D.gj 2).natDegree≤ D.W_F+1-5242875 at A
 change 5242875≤ D.W_F+1 at wf
 have acap:((D.gj 2).natDegree:ℤ)≤ t:=by unfold t;omega
 have dw:=congrArg spatialDegree form
 rw[spatialDegree_div HN aN,spatialDegree_mul (pow_ne_zero _ mn) wn,spatialDegree_pow mn] at dw
 dsimp only[a,M] at dw
 rw[spatialDegree_algebraMap,spatialDegree_algebraMap,locator_degree] at dw
 have dU:spatialDegree U=2097152+4*spatialDegree T:=by
  unfold U
  rw[spatialDegree_mul mn (pow_ne_zero _ Tn),spatialDegree_pow Tn]
  dsimp only[M]
  rw[spatialDegree_algebraMap,locator_degree]
  rfl
 have dominant (b:spatialDegree U≤ spatialDegree w):False:=by
  have hLower:((D.gj 2).natDegree:ℤ)+8388608+4*spatialDegree T≤ spatialDegree H:=by omega
  change 1000*t+1360*l<330350001+1053*(D.n3:ℤ) at gate
  have v0:0≤(D.n3:ℤ):=by positivity
  have l0:0≤ l:=by unfold l;positivity
  clear * - hT3 kcap h hLower acap gate v0 l0
  omega
 have Rn:R≠0:=by
  intro z
  apply dominant
  unfold w
  rw[z,zero_pow (by decide:(4:ℕ)≠0),zero_add]
 have same:4*spatialDegree R=2097152+4*spatialDegree T:=by
  by_contra h
  have p:spatialDegree (R^4)≠spatialDegree U:=by
   rw[spatialDegree_pow Rn,dU]
   exact h
  rcases lt_or_gt_of_ne p with left|right
  ·have d:=(spatialDegree_add_of_lt (pow_ne_zero _ Rn) UN left).2
   apply dominant
   change spatialDegree U≤ spatialDegree (R^4+U)
   rw[d]
  ·have d:=(spatialDegree_add_of_lt UN (pow_ne_zero _ Rn) right).2
   apply dominant
   change spatialDegree U≤ spatialDegree (R^4+U)
   rw[add_comm,d]
   exact right.le
 refine ⟨Rn,same,?_⟩
 change 524288+4*(D.n3:ℤ)≤ spatialDegree R+spatialDegree k+3*l
 omega
private theorem determinant_budget6430 (x:L) {p q r M k:FractionRing L[X]}
  (qn:q≠0) (Mn:M≠0) (kn:k≠0)
  (det:M^2*k=p^2+q*r) (s:ℤ)
  (pB:p=0∨s≤2*ord x p) (rB:r=0∨s≤ ord x q+ord x r):
  s-2*ord x M≤ ord x k:=by
 have pb:p^2=0∨s≤ ord x (p^2):=by
  by_cases z:p=0
  ·exact Or.inl (by rw[z,zero_pow (by decide:(2:ℕ)≠0)])
  rw[ord_pow x z]
  exact Or.inr (by simpa only [Nat.cast_ofNat] using pB.resolve_left z)
 have qb:q*r=0∨s≤ ord x (q*r):=by
  by_cases z:r=0
  ·exact Or.inl (by rw[z,mul_zero])
  rw[ord_mul x qn z]
  exact Or.inr (rB.resolve_left z)
 have m:=general_ord_add_lower x (det ▸ mul_ne_zero (pow_ne_zero _ Mn) kn) pb qb
 rw[min_self,←det,ord_mul x (pow_ne_zero _ Mn) kn,ord_pow x Mn] at m
 omega
theorem regular70 {D:KerD45Data} {s:KerD45Syzygy D} {p q:K[X]} {R:E}
  (γ0:K) (gn0:γ0≠0)
  (lin:planeMap q*planeValue s+planeMap p=planeMap Ndom*planeMap (D.gj 2)*(planeMap (C γ0)*R)^2) (qn:q≠0) (r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Rn:R≠0) (x:L) (b:orderOneCredit D x=1)
  (a:ord x (ext (planeMap (D.gj 2)))=1)
  (k:ord x (ext (nativeDeterminantValue p q r))= -2):
  0≤ord x (ext R):=by
 have mem:x∈orderOneSites D:=by
  by_contra h
  rw[orderOneCredit,if_neg h] at b;omega
 obtain ⟨j,hj,hx⟩:=Finset.mem_map.mp mem
 have ix:x=jK (BinaryIRSProfile.domain j):=hx.symm
 have one:D.k j=1:=(Finset.mem_filter.mp hj).2
 have cc:alphaThreeCredit D x=0:=(alphaThreeCredit_at D j x ix).trans (if_neg (by omega))
 have loc:ord x (ext (planeMap Ndom))=1:=square_polar_order_locator x ⟨j,ix⟩
 have mn:ext (planeMap Ndom)≠0:=extended_ne6430 _ (fun h=> by
  have hd:=locator_degree
  rw[h,natDegree_zero] at hd;omega)
 have kn:=(_root_.map_ne_zero ext).mpr (native_determinant_nonzero s p q r p2 q2 r2)
 let z:=C (D.y j)
 let P:=ext (planeMap (p+q*z))
 let V:=ext (planeValue s+planeMap z)
 let Q:=ext (planeMap q)
 have q0:0≤ord x Q:=by unfold Q;rw[extended_polynomial_order];positivity
 have qn':=extended_ne6430 _ qn
 have fit:Q*V=0∨1≤ ord x (Q*V):=by
  by_cases zero:V=0
  ·left;rw[zero,mul_zero]
  right
  rw[ord_mul x qn' zero]
  change 1≤ord x Q+ord x V
  by_contra! low
  obtain ⟨hp,hr⟩:=native_order_one_mixed_extension s j one p q r p2 q2 r2 x ix zero
  change P=0∨1≤2*ord x P+ord x V at hp
  change _=0∨1≤2*ord x (ext (planeMap (r+q*z^2)))+ord x V at hr
  have h:=determinant_budget6430 x qn' mn kn (native_terminal_shifted_determinant p q r z)
   1 (hp.imp_right (by intro w;change 1≤2*ord x P;omega))
   (hr.imp_right (by intro w;change 1≤ ord x Q+ord x (ext (planeMap (r+q*z^2)));omega))
  clear * - h k cc loc
  omega
 have ph:P=0∨1≤ ord x P:=by
  by_cases zero:p+q*z=0
  ·left;unfold P;rw[zero,map_zero,map_zero]
  right
  have va:(D.gj 2).eval (BinaryIRSProfile.domain j)=0:=by
   rw[ix,extended_polynomial_order,←eq_rootMultiplicity_map (jK).injective] at a
   exact (rootMultiplicity_pos D.g2_ne_zero).mp (by omega)
  have vc:(D.f1.eval z).eval (BinaryIRSProfile.domain j)=0:=by
   have dv:(Polynomial.X-C (BinaryIRSProfile.domain j))^(2*D.k j-1)∣D.f1.eval z:=native_shifted_slope_contact j
   rw[one,show 2*(1:ℕ)-1=1 by decide,pow_one] at dv
   exact dvd_iff_isRoot.mp dv
  have vanish:(p+q*z).eval (BinaryIRSProfile.domain j)=0:=by
   have h:=congrArg (Polynomial.eval (BinaryIRSProfile.domain j))
    (native_shifted_wronskians p q r z p2 q2 r2).1
   rw[eval_pow,derivative_mul] at h
   simpa [eval_add,eval_mul,va,vc] using h
  have h:=(rootMultiplicity_pos zero).mpr vanish
  unfold P
  rw[ix,extended_polynomial_order,←eq_rootMultiplicity_map (jK).injective]
  omega
 let γ:=ext (planeMap (C γ0))
 have gn:γ≠0:=extended_ne6430 _ (C_ne_zero.mpr gn0)
 have go:ord x γ=0:=extended_constant_order x _
 have rn:=(_root_.map_ne_zero ext).mpr Rn
 have an:=extended_ne6430 _ D.g2_ne_zero
 have eq:Q*V+P=ext (planeMap Ndom)*ext (planeMap (D.gj 2))*(γ*ext R)^2:=by
  have lin1:planeMap q*(planeValue s+planeMap z)+planeMap (p+q*z)=
     planeMap Ndom*planeMap (D.gj 2)*(planeMap (C γ0)*R)^2:=by
   rw[map_add,map_mul,mul_add,add_add_add_comm,CharTwo.add_self_eq_zero,add_zero,lin]
  simpa only [Q,V,P,z,γ,map_add,map_mul,map_pow] using congrArg ext lin1
 have w:=general_ord_add_lower x (eq.symm ▸ mul_ne_zero (mul_ne_zero mn an) (pow_ne_zero 2 (mul_ne_zero gn rn))) fit ph
 rw[eq,ord_mul x (mul_ne_zero mn an) (pow_ne_zero 2 (mul_ne_zero gn rn)),ord_mul x mn an,
  ord_pow x (mul_ne_zero gn rn),ord_mul x gn rn] at w
 clear * - w a go loc
 omega

theorem flat_one70 {D:KerD45Data} (S:KerD45Syzygy D)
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
   8+ord x (ext (planeMap (D.gj 2))) ∧
   (ord x (ext (planeMap (D.gj 2)))=1 →
    ord x (ext (nativeDeterminantValue p q r))+ord x (ext (nativeShiftedQuotient S q r))= -4 →
    ord x (ext (nativeDeterminantValue p q r))= -2):=by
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
 change 1≤2*ord x k+2*ord x U+8+a ∧ (a=1→ ord x k+ord x U= -4→ ord x k= -2)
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

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Flat70

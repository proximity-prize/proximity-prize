import ProximityPrize.SubmissionBinaryLower.FlatContact70
import ProximityPrize.SubmissionBinaryLower.FlatSums70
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
theorem odd_regular70 {D:KerD45Data} (bn:D.gj 1≠0)
   (On:rationalOdd (nativeBetaCoefficient D)≠0)
   (od:rationalDerivative (rationalOdd (nativeBetaCoefficient D))=0)
   (x:L):0≤ord x (ext (rationalOdd (nativeBetaCoefficient D))) ∧
    ord x (ext (planeMap (D.gj 2)))≤2*ord x (ext (rationalOdd (nativeBetaCoefficient D)))+2:=by
 have cn:=nz _ (mul_ne_zero D.g2_ne_zero bn)
 have bn':nativeBetaCoefficient D≠0:=div_ne_zero cn Mn
 -- The locator has only simple zeros. Differentiation can remove
 -- one further copy of a zero of the leading coefficient.
 have ha:=extended_polynomial_order x (D.gj 2)
 have low:ord x (ext (planeMap (D.gj 2)))-1≤ord x (ext (nativeBetaCoefficient D)):=by
  rw[nativeBetaCoefficient,map_div₀,ord_div x (en70 cn) (en70 Mn),
   map_mul,map_mul,ord_mul x (en70 (nz _ D.g2_ne_zero)) (en70 (nz _ bn)),
   extended_polynomial_order,extended_polynomial_order]
  by_cases loc:∃ i,x=jK (BinaryIRSProfile.domain i)
  ·rw[square_polar_order_locator x loc];omega
  rw[square_polar_order_locator_exterior x loc];omega
 have e:rationalDerivative (ext (nativeBetaCoefficient D))=(ext (rationalOdd (nativeBetaCoefficient D)))^2:=by
  rw[rationalDerivative_extend,←map_pow];rfl
 have up:=rational_derivative_lower_order x (en70 bn') (e.symm ▸ pow_ne_zero 2 (en70 On))
 rw[e,ord_pow x (en70 On)] at up
 have ev:=even70 x On od
 omega
theorem native_bound70 {D:KerD45Data}
  (s:KerD45Syzygy D) (p0:s.P0≠0)
  (p q r:K[X]) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (On:rationalOdd (nativeBetaCoefficient D)≠0)
  (qd:q.derivative=0) (prod:nativeDifferentiatedProduct D q=0)
  (R T:E) (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (cap:∀i,D.k i≤3) (Rn:R≠0)
  (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) :
  Bound ((D.gj 2).natDegree) (spatialDegree (rationalOdd (nativeBetaCoefficient D)))
    (spatialDegree (nativeDeterminantValue p q r)) (spatialDegree (nativeShiftedQuotient s q r))
    (spatialDegree R) (spatialDegree T) (D.n0+D.n1) D.n1 (spatialDegree (nativeBetaCoefficient D)) (B6407ScaledShearPullback.denominator (D.gj 2)).natDegree D.n3:=by
 have bn:D.gj 1≠0:=fun z=> p0 (native_P0_zero_of_middle_zero s z)
 have bN:nativeBetaCoefficient D≠0:=div_ne_zero (nz _ (mul_ne_zero D.g2_ne_zero bn)) Mn
 let k:=nativeDeterminantValue p q r
 let u:=nativeShiftedQuotient s q r
 let Q:=planeMap q
 let a:=planeMap (D.gj 2)
 let o:=rationalOdd (nativeBetaCoefficient D)
 let lam:=planeMap (C (Ndom.coeff 1))
 have kn:k≠0:=native_determinant_nonzero s p q r p2 q2 r2
 have un:u≠0:=native_shifted_quotient_nonzero s p0 q r q2 r2
 have qN:Q≠0:=nz _ qn
 have an:a≠0:=nz _ D.g2_ne_zero
 have ln:lam≠0:=nz _ (C_ne_zero.mpr locator_structure.2.1)
 have ld:spatialDegree lam=0:=by unfold lam;rw[spatialDegree_algebraMap,natDegree_C,Nat.cast_zero]
 have qd':rationalDerivative Q=0:=by unfold Q;rw[rationalDerivative_algebraMap,qd,map_zero]
 have od:rationalDerivative o=0:=by
  change rationalDerivative (Q*o)=0 at prod
  rw[rationalDerivative_mul,qd',zero_mul,zero_add] at prod
  exact (mul_eq_zero.mp prod).resolve_left qN
 obtain ⟨comp,_,kd⟩:=native_general_companion s p q r p2 q2 r2 R T norm
 have kd':rationalDerivative k=0:=by
  change rationalDerivative k=nativeDifferentiatedProduct D q*R^2 at kd
  rw[kd,prod,zero_mul]
 have rel:u=o*R^2+Q*T^2:=by
  unfold u nativeShiftedQuotient
  rw[add_comm (planeMap r),comp,mul_comm ((planeMap Ndom)^2),mul_div_cancel_right₀ _ (pow_ne_zero _ Mn)]
 have ud:rationalDerivative u=0:=by
  rw[rel,rationalDerivative_add,rationalDerivative_mul,rationalDerivative_mul,od,qd',
   rationalDerivative_square,rationalDerivative_square]
  ring
 let d:Data:=⟨a,Q,o,k,u,R,T,lam,an,qN,On,kn,un,Rn,Tn,ln,fun x=> extended_constant_order x _,ld,
  rel,native_shifted_main_polar_relation s p q r p2 q2 r2 R T norm,od⟩
 have vd:rationalDerivative d.V=0:=by
  change rationalDerivative (k*u)=0
  rw[rationalDerivative_mul,kd',ud,mul_zero,zero_mul,zero_add]
 obtain ⟨γ,γ4,lin⟩:=native_normalized_plane_fourth s p q p2 q2 R T norm
 have gn:γ≠0:=by
  intro eq;apply locator_structure.2.1;rw[←γ4,eq,zero_pow (by decide)]
 have gl:(planeMap (C γ)^2)^2=lam:=by
  unfold lam
  rw[←γ4,map_pow,map_pow];ring
 have sites (x:L):Data.Site d x (orderOneCredit D x) (squarePolarAllowance D x) ∧
    (threeSiteIndicator D x=0 ∨ threeSiteIndicator D x=1 ∧
     4-3*squarePolarAllowance D x≤Data.atX x d.k ∧ 4-3*squarePolarAllowance D x≤Data.atX x d.P ∧
     4≤Data.atX x d.V+max 0 (-(Data.atX x d.a+2*Data.atX x d.R))):=by
  let i:=orderOneCredit D x
  let l:=squarePolarAllowance D x
  let A:=ord x (ext a)
  let J:=ord x (ext (nativePolarQuotient s p q))
  let B:=ord x (ext R)
  let Zk:=ord x (ext k)
  let U:=ord x (ext u)
  have ja:J=A+2*B:=by
   have h:nativePolarQuotient s p q=a*(planeMap (C γ)*R)^2:=by
    unfold nativePolarQuotient
    rw[lin,mul_assoc,mul_comm (planeMap Ndom),mul_div_cancel_right₀ _ Mn]
   have nn:=en70 (nz _ (C_ne_zero.mpr gn))
   unfold J A B
   rw[h,map_mul,map_pow,map_mul,ord_mul x (en70 an) (pow_ne_zero _ (mul_ne_zero nn (en70 Rn))),
    ord_pow x (mul_ne_zero nn (en70 Rn)),ord_mul x nn (en70 Rn),extended_constant_order]
   simp
  have fj:2*max 0 (-J)≤A-A%2+2*l:=flat_leading6430 s bn p q r qn p2 q2 r2 On qd prod R T norm cap x
  have v0: -4*l≤Zk+max 0 (-J)+U:=(native_general_companion_places s p0 bn p q r qn p2 q2 r2 R T Tn norm cap x).1
  have t0:max 0 (-ord x (ext T))+4*threeSiteIndicator D x≤Zk+3*l:=
   native_general_T_place_no_a_three s p0 bn p q r qn p2 q2 r2 R T Tn norm cap x
  have lo:l=0∨l=1:=by unfold l squarePolarAllowance;split<;>simp
  have io:i=0∨i=1:=by unfold i orderOneCredit;split<;>simp
  have il:i≤l:=(one_allowance6430 D x).2
  have ha:0≤A:=by unfold A a;rw[extended_polynomial_order];positivity
  have hq:0≤ord x (ext Q):=by unfold Q;rw[extended_polynomial_order];positivity
  have th:0≤threeSiteIndicator D x:=by unfold threeSiteIndicator;split<;>omega
  have ek:Zk%2=0:=even70 x kn kd'
  have one (h:i=1):1≤2*Zk+2*U+8+A ∧ (A=1→ Zk+U= -4→ Zk= -2):=by
   have l1:l=1:=by clear * - il h lo;omega
   exact flat_one70 s p0 p q r qn p2 q2 r2 x l1 h R T norm cap (by change 2*max 0 (-J)≤A+2;clear * - fj l1;omega)
  constructor
  swap
  ·by_cases tr:x∈threePolarNodes D
   ·have tr1:threeSiteIndicator D x=1:=if_pos tr
    have trb:4≤Zk+max 0 (-J)+U:=companion_three6430 s p0 bn p q r qn p2 q2 r2 cap primitive x tr
    refine .inr ⟨tr1,?_,?_,?_⟩
    ·change 4-3*l≤Zk;clear * - t0 tr1;omega
    ·rw[d.atP];change 4-3*l≤Zk+ord x (ext T);clear * - t0 tr1;omega
    ·rw[d.atV];change 4≤Zk+U+max 0 (-(A+2*B));clear * - ja trb;omega
   exact .inl (if_neg tr)
  refine ⟨lo,io,il,ha,hq,(odd_regular70 bn On od x).1,(odd_regular70 bn On od x).2,ek,even70 x d.vn vd,?_,?_,?_,?_,?_,?_⟩
  ·change -2*l≤Zk;clear * - lo ek t0 th;omega
  ·rw[d.atP];change -3*l≤Zk+ord x (ext T);clear * - t0 th;omega
  ·rw[d.atV];change i≤2*(Zk+U)+8*l+A
   rcases io with i0|i1
   ·rcases lo with l0|l1
    ·clear * - i0 l0 fj v0;omega
    by_cases jp:J<0
    ·have h: -3≤Zk+(-J)+U:=native_general_companion_place_low_neg_J s p0 p q r qn p2 q2 r2 x l1 jp
     clear * - i0 l1 h fj;omega
    clear * - i0 l1 v0 ha jp;omega
   have h:=(one i1).1
   clear * - h i1 il;omega
  ·rw[ja] at fj;exact fj
  ·rw[d.atV];change -4*l≤Zk+U+max 0 (-(A+2*B));clear * - ja v0;omega
  ·rw[d.atV];intro i1 a1 v4
   exact regular70 (s:=s) γ gn lin qn r p2 q2 r2 Rn x i1 a1 ((one i1).2 a1 v4)
 have ht:=d.global_bound D rfl (fun x=>(sites x).1) cap (fun x=>(sites x).2) (native_general_q_squared q q2) bN gl
 change Bound (spatialDegree (planeMap (D.gj 2))) _ _ _ _ _ _ _ _ _ _ at ht
 rw[spatialDegree_algebraMap] at ht
 exact ht

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Flat70

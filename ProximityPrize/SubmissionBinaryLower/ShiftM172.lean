import ProximityPrize.SubmissionBinaryLower.GroupOfThirdGlobal6438
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionWitness6430
set_option Elab.async false

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
noncomputable section
open B6430Wall1R B6430Wall1Hasse2 BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1600000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
private theorem order_lift72 (x:L) {a b c P Q Z₀ J₀:EL}
 (an:a≠0) (qn:Q≠0) (jn:J₀≠0) (ha:ord x a=3) (hb:1≤ord x b)
 (hc:c=0 ∨ 3≤ord x c) (hq:ord x Q=7) (hj:ord x J₀=8)
 (rel:a*Z₀^2=b*P^2+c*Q^2) (det:P^2+J₀^2=Q*Z₀):
 P=0 ∨ 6≤ord x P:=by
 by_cases pn:P=0
 ·exact .inl pn
 right
 by_contra! hh
 obtain ⟨nz,od⟩:=ord_add_of_lt x (pow_ne_zero 2 pn) (pow_ne_zero 2 jn)
  (by rw[ord_pow x pn,ord_pow x jn,hj];norm_num;omega)
 rw[det] at nz od
 have zn:=right_ne_zero_of_mul nz
 rw[ord_mul x qn zn,ord_pow x pn,hq] at od
 have ne:b*P^2+c*Q^2≠0:=rel ▸ mul_ne_zero an (pow_ne_zero 2 zn)
 have lo:=general_ord_add_lower x ne (u:=1+2*ord x P) (v:=17)
  (by
   by_cases bn:b=0
   ·left;rw[bn,zero_mul]
   right;rw[ord_mul x bn (pow_ne_zero 2 pn),ord_pow x pn];norm_num;omega)
  (by
   by_cases cn:c=0
   ·left;rw[cn,zero_mul]
   have cl:=hc.resolve_left cn
   right;rw[ord_mul x cn (pow_ne_zero 2 qn),ord_pow x qn,hq];norm_num;omega)
 rw[←rel,ord_mul x an (pow_ne_zero 2 zn),ord_pow x zn,ha] at lo
 norm_num at lo od
 omega
theorem shiftRr71M (data:A.TerminalData B r) (input:NativeInputs A r)
 (i:BinaryIRSProfile.Index) (two:D.k i=2) (x:L) (atNode:x=(algebraMap K L) (BinaryIRSProfile.domain i))
 (ha:ord x (ext (planeMap (D.gj 2)))=3)
 (hb:1≤ord x (ext (planeMap (D.gj 1))))
 (hq:ord x (ext (planeMap q))=7)
 (hk:ord x (ext A.terminalK)=7) :
 let M:=ext (planeMap Ndom)
 let V:=ext (planeValue s+planeMap (C (D.y i)))
 let a:=ext (planeMap (D.gj 2))
 let Q:=ext (planeMap q)
 let R0:=ext R
 let c:=ext (planeMap (C A.gamma))
 let rem:= a*V + (M/Q)*(c*a*R0)^2
 rem=0 ∨ 2≤ord x rem:=by
 intro M V a Q R0 c rem
 let y:=C (D.y i)
 let P:=ext (planeMap (p+q*y))
 let Z₀:=ext (planeMap (r+q*y^2))
 let d:=D.f1.eval y
 let J₀:=M*(ext A.terminalK)
 have nz (f:K[X]) (fn:f≠0):ext (planeMap f)≠0:=by
  apply (_root_.map_ne_zero _).mpr
  exact fun h=>fn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using h))
 have an:=nz _ D.g2_ne_zero
 have qn:Q≠0:=nz _ input.qn
 have mn:M≠0:=nz _ (fun h=> by have t:=B6407ExteriorNative.locator_degree;rw[h,natDegree_zero] at t;omega)
 have kn:ext A.terminalK≠0:=(_root_.map_ne_zero _).mpr data.root_ne
 have jn:J₀≠0:=mul_ne_zero mn kn
 have hj:ord x J₀=8:=by
  rw[ord_mul x mn kn,hk,square_polar_order_locator x ⟨i,atNode⟩];decide
 have dc:ext (planeMap d)=0 ∨ 3≤ord x (ext (planeMap d)):=by
  by_cases dn:d=0
  ·left;rw[dn,map_zero,map_zero]
  right
  have low:2*D.k i-1≤d.rootMultiplicity (BinaryIRSProfile.domain i):=
   (le_rootMultiplicity_iff dn).mpr (native_shifted_slope_contact i)
  rw[atNode,extended_polynomial_order,←eq_rootMultiplicity_map (algebraMap K L).injective]
  omega
 obtain ⟨ps,rs⟩:=native_shifted_wronskians p q r y input.p2 input.q2 input.r2
 have eq:=polynomial_wronskian_relation (D.gj 2) (D.gj 1) d (p+q*y) q (r+q*y^2) ps input.q2 rs
 rw[add_assoc,CharTwo.add_eq_zero] at eq
 have rel:=congrArg (fun v:K[X]=>ext (planeMap v)) eq
 simp only[map_add,map_mul,map_pow] at rel
 have det:P^2+J₀^2=Q*Z₀:=by
  have dd:=congrArg (fun v:E=>ext v) data.det
  simp only[nativeDeterminantValue,map_div₀,map_add,map_pow,map_mul] at dd
  rw[div_eq_iff (pow_ne_zero 2 mn)] at dd
  unfold P J₀ Z₀ Q M
  rw[mul_pow,mul_comm _ ((ext A.terminalK)^2),←dd]
  simp only[map_add,map_mul,map_pow,add_pow_char _ _ 2]
  linear_combination (ext (planeMap p))^2*CharTwo.two_eq_zero (R:=EL)
 have pay:=order_lift72 x (P:=P) (Z₀:=Z₀) an qn jn ha hb dc hq hj (by simpa only[P,Z₀,Q,map_add,map_mul,map_pow] using rel) det
 have remeq:rem=a*P/Q:=by
  unfold rem V P
  rw[A.line]
  simp only[map_add,map_mul,map_div₀,map_pow]
  change a * (ext (planeMap p)/Q+c^2*M*a*R0^2/Q+ext (planeMap y))+
   M/Q*(c*a*R0)^2=a*(ext (planeMap p)+Q*ext (planeMap y))/Q
  field_simp[qn]
  linear_combination M*(c*a*R0)^2*CharTwo.two_eq_zero (R:=EL)
 rw[remeq]
 by_cases pn:P=0
 ·left;rw[pn,mul_zero,zero_div]
 right
 rw[ord_div x (mul_ne_zero an pn) qn,ord_mul x an pn,ha,hq]
 have:=pay.resolve_left pn
 omega

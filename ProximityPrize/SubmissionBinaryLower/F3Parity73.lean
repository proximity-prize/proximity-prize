import ProximityPrize.SubmissionBinaryLower.ContactLog72
set_option Elab.async false

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
section
open B6430Wall1R B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 2300000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

private def LB73 (x:L) (u:EL) (j:ℤ) : Prop := u=0 ∨ j≤ord x u
private theorem lb73add {x:L} {u v:EL} {j:ℤ} (a:LB73 x u j) (b:LB73 x v j):LB73 x (u+v) j:=by
 rcases a with rfl|ha
 ·rwa[zero_add]
 rcases b with rfl|hb
 ·rw[add_zero];exact .inr ha
 by_cases hu:u=0
 ·rw[hu,zero_add];exact .inr hb
 by_cases hv:v=0
 ·rw[hv,add_zero];exact .inr ha
 by_cases nn:u+v=0
 ·exact .inl nn
 exact .inr ((le_min ha hb).trans (min_le_ord_add x hu hv nn))

private theorem twoSteps73 (x:L) {a b c p q r k:EL}
 (an:a≠0) (bn:b≠0) (qn:q≠0) (kn:k≠0) (c0:LB73 x c 0)
 (ao:ord x a=0) (bm:0≤ord x b)
 (triangle:a*r^2+b*p^2+c*q^2=0) (disc:p^2+q*r=k^2)
 (lo:ord x k<ord x q) (odd:(ord x q-ord x k)%2=1):2≤ord x b:=by
 by_contra! small
 have d2:a*r^2+b*q*r+c*q^2=b*k^2:=by
  linear_combination triangle + b*disc - (b*p^2)*CharTwo.two_eq_zero (R:=EL)
 have bk:ord x (b*k^2)=ord x b+2*ord x k:=by rw[ord_mul x bn (pow_ne_zero 2 kn),ord_pow x kn];simp
 have bkn:=mul_ne_zero bn (pow_ne_zero 2 kn)
 have cq (j:ℤ) (j0:j≤2*ord x q):LB73 x (c*q^2) j:=by
  by_cases cn:c=0
  ·left;rw[cn,zero_mul]
  right
  rw[ord_mul x cn (pow_ne_zero 2 qn),ord_pow x qn,Nat.cast_ofNat]
  have:=c0.resolve_left cn
  omega
 have above (hr:r=0 ∨ ord x k<ord x r):False:=by
  have goal:LB73 x (a*r^2+b*q*r) (2*ord x k+2):=by
   by_cases rn:r=0
   ·left;simp[rn]
   have:=hr.resolve_left rn
   apply lb73add
   ·right;rw[ord_mul x an (pow_ne_zero 2 rn),ord_pow x rn,Nat.cast_ofNat];omega
   right;rw[ord_mul x (mul_ne_zero bn qn) rn,ord_mul x bn qn];omega
  have u:=lb73add goal (cq _ (by omega))
  rw[d2] at u
  have:=u.resolve_left bkn
  omega
 have rn:r≠0:=fun e=>above (.inl e)
 have diff:q*r=(p+k)^2:=by
  rw[add_pow_char _ _ 2]
  linear_combination disc - (p^2)*CharTwo.two_eq_zero (R:=EL)
 have nn:p+k≠0:=by intro e;apply mul_ne_zero qn rn;rw[diff,e];simp
 have eq:=congrArg (ord x) diff
 rw[ord_mul x qn rn,ord_pow x nn,Nat.cast_ofNat] at eq
 have lt:ord x r<ord x k:=by
  have:=not_or.mp (show ¬(r=0∨ord x k<ord x r) from above)
  omega
 have mid:LB73 x (b*q*r) (2*ord x r+1):=by
  right;rw[ord_mul x (mul_ne_zero bn qn) rn,ord_mul x bn qn];omega
 have hk:LB73 x (b*k^2) (2*ord x r+1):=.inr (by omega)
 have u:=lb73add (lb73add mid (cq _ (by omega))) hk
 have id73:b*q*r+c*q^2+b*k^2=a*r^2:=by
  linear_combination -d2 + (b*q*r+c*q^2)*CharTwo.two_eq_zero (R:=EL)
 rw[id73] at u
 have impossible:=u.resolve_left (mul_ne_zero an (pow_ne_zero 2 rn))
 rw[ord_mul x an (pow_ne_zero 2 rn),ord_pow x rn,Nat.cast_ofNat] at impossible
 omega

theorem outerParity73 (data:A.TerminalData B r) (input:NativeInputs A r) (x:L)
  (outside:ord x (ext (planeMap Ndom))=0) (lead:ord x (ext (planeMap (D.gj 2)))=0)
  (lo:ord x (ext A.terminalK)<ord x (ext (planeMap q)))
  (odd:(ord x (ext (planeMap q))-ord x (ext A.terminalK))%2=1):
  2≤ord x (ext (planeMap (D.gj 1))):=by
 have dz: D.gj 2*r^2+D.gj 1*p^2+D.gj 0*q^2=0:=by
  rw[input.r2,input.p2,input.q2,derivative_mul,derivative_mul,derivative_mul]
  linear_combination (D.gj 2*D.gj 0*derivative (D.gj 1)+D.gj 1*D.gj 0*derivative (D.gj 2)+D.gj 1*D.gj 2*derivative (D.gj 0))*CharTwo.two_eq_zero (R:=K[X])
 have tri:=congrArg (fun a=>ext (planeMap a)) dz
 simp only[map_add,map_mul,map_pow,map_zero] at tri
 have nz:Ndom≠0:=by intro y;have h:=B6407ExteriorNative.locator_degree;rw[y,natDegree_zero] at h;omega
 have det:=data.det
 unfold nativeDeterminantValue at det
 have eq:=congrArg ext ((div_eq_iff (pow_ne_zero 2 (plane_ne nz))).mp det)
 rw[←mul_pow] at eq
 simp only[map_add,map_mul,map_pow] at eq
 have kn:=mul_ne_zero (extend_ne data.root_ne) (extN5 nz)
 have ko:ord x (ext A.terminalK*ext (planeMap Ndom))=ord x (ext A.terminalK):=by
  rw[ord_mul x (extend_ne data.root_ne) (extN5 nz),outside,add_zero]
 refine twoSteps73 x (extN5 D.g2_ne_zero) (extN5 input.bn) (extN5 input.qn) kn ?_ lead ?_ tri eq
    (by rwa[ko]) (by rwa[ko])
 ·right;rw[extended_polynomial_order];exact Int.natCast_nonneg _
 rw[extended_polynomial_order];exact Int.natCast_nonneg _
theorem criticalF373 (data:A.TerminalData B r) (input:NativeInputs A r) (x:L)
 {kind:TerminalSiteKind} {m:ℤ} (atx:TerminalSiteAt D x kind)
 (pr:TerminalPointRows kind (data.pointNumbers x m)) :
 let n:=data.pointNumbers x m
 n.secondNumerator=8 → 2*n.terminalDenominator+n.finalSource=6 →
 n.secondNumerator-n.firstDirection=10 → n.determinantRoot=5 → kind.lowAllowance=0 →
 n.leading=0 → n.finalSource=0 → 3≤n.middle:=by
 intro n hg hr _ hw hi ha he
 have out:kind.isNode=0:=by
  by_contra h
  have h1:kind.isNode=1:=by cases kind <;> first | rfl | exact False.elim (h rfl)
  have no:n.finalSource=if 0<n.secondNumerator then 1 else 0:=pr.originY1 h1
  rw[hg,if_pos (by decide)] at no
  omega
 have t:n.firstCoefficient=2*n.secondCoefficient+n.finalSource:=pr.second_factor
 have d:n.terminalDenominator=n.secondCoefficient+n.crossPolynomial:=pr.D_eq
 have non: -kind.lowAllowance≤n.firstCoefficient:=pr.source_lower
 have cl:min (n.firstNumerator+n.secondDenominator) (n.secondNumerator+n.firstDenominator)≤n.crossPolynomial:=pr.cross_low
 have cu:min n.crossPolynomial (n.secondNumerator+n.firstDenominator)≤n.firstNumerator+n.secondDenominator:=pr.cross_upper_first
 have fd:0≤n.firstDenominator:=pr.first_denominator_nonneg
 have cc:n.secondNumerator=0∨n.secondDenominator=0:=pr.coprime_second
 have wr:n.wronskianOrder=n.firstCoefficient+2*n.firstNumerator:=pr.wronskian
 have dq:n.wronskianOrder=6:=by omega
 have om:=atx.site_values.1.trans out
 have mm:=outerParity73 data input x om ha
 have m2:2≤n.middle:=by
  change ord x (ext (planeMap q))=6 at dq
  change ord x (ext A.terminalK)=5 at hw
  specialize mm (by omega) (by omega)
  change 2≤ord x (ext (planeMap (D.gj 1)))-ord x (ext (planeMap Ndom))
  omega
 have e:n.leading+n.middle=2*n.firstCoefficient+n.initialSource:=pr.first_factor
 have y:n.initialSource=0 ∨ n.initialSource=1:=pr.first_source_simple
 omega
end
end ProximityPrize.SubmissionBinaryLower.T60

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

local notation "∂" => rationalDerivative

private theorem contactAux72 (x:L) {a b f d:EL} (an:a≠0) (bn:b≠0) (fn:f≠0)
 (eq:f+1=a+b) (dn:d≠0) (sn:∂ a/a+d≠0) (fp:0<ord x f) (bp:0<ord x b) :
 min (min (ord x f-1) (ord x b-1)) (ord x d)≤ord x (∂ a/a+d):=by
 by_cases z:∂ a=0
 ·rw[z,zero_div,zero_add];exact min_le_right _ _
 have e:f+b=a+1:=by
   rw[←add_zero (f+b),←Z5.add_zero 1,←add_assoc,add_right_comm f b 1,eq,add_assoc a,Z5.add_zero,add_zero]
 have dh:∂ (a+1)=∂ a:=by
  rw[rationalDerivative_add,←map_one (algebraMap L[X] EL),rationalDerivative_algebraMap,derivative_one,map_zero,add_zero]
 have pn:a+1≠0:=Z5.nz (by rw[dh];exact z)
 have lo:=min_le_ord_add x fn bn (show f+b≠0 by rw[e];exact pn)
 rw[e] at lo
 have hi:0<ord x (a+1):=lt_of_lt_of_le (lt_min fp bp) lo
 have hu:=(ord_add_of_lt x (one_ne_zero:(1:EL)≠0) pn (by simpa only [ord_one] using hi)).2
 rw[add_comm 1,add_assoc,Z5.add_zero,add_zero,ord_one] at hu
 have hd:=rational_derivative_lower_order x pn (by rw[dh];exact z)
 rw[dh] at hd
 have hl:=min_le_ord_add x (div_ne_zero z an) dn sn
 rw[ord_div x z an,hu] at hl
 clear * - hl hd lo;omega

theorem contactDirection72 (data:A.TerminalData B r) (x:L) (m:ℤ) :
 ord x (ext data.direction)=(data.pointNumbers x m).firstDirection-(data.pointNumbers x m).secondNumerator:=by
 change _=ord x (ext R)-ord x (ext (planeMap (A.secondG B)))
 have z:=congrArg (ord x) (congrArg ext data.R_eq)
 rw[map_mul,ord_mul x (extN5 data.secondG_ne) (extend_ne data.direction_ne)] at z
 exact (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans z.symm))

theorem contactMiddle72 (data:A.TerminalData B r) (input:NativeInputs A r) (x:L) (m:ℤ) :
 ord x (ext (planeMap (D.gj 1)/planeMap Ndom))=(data.pointNumbers x m).middle:=by
 have mn:Ndom≠0:=by intro hz;have a:=B6407ExteriorNative.locator_degree;rw[hz,natDegree_zero] at a;omega
 rw[map_div₀,ord_div x (extN5 input.bn) (extN5 mn)]
 rfl

theorem contactFee72 (data:A.TerminalData B r) (input:NativeInputs A r) (x:L) (e:K[X])
 (dPow:B.den=e^(2^5)) {f:EL} (hf:rho data=f^((2:ℕ)^0))
 {kind:TerminalSiteKind} {m:ℤ} (pr:TerminalPointRows kind (data.pointNumbers x m))
 (dn:∂ (ext (planeMap (D.gj 1)/planeMap Ndom)*ext data.direction)≠0) :
 let n:=data.pointNumbers x m
 let i:=kind.lowAllowance
 let g:=n.secondNumerator
 let r:=2*n.terminalDenominator+n.finalSource
 let w:=g-n.firstDirection
 let l:=ext (planeMap (D.gj 1)/planeMap Ndom)
 let h:=ord x (∂ (l*ext data.direction)/(l*ext data.direction))+ord x l
 ∀ b:ℤ,b≤n.middle →
   b-(b-w)%2≤h ∧
   (0<ord x f → r+i<2*g →
    min (min (b+ord x f-1) (b+g-(r+i)/2-1)) (2*r-n.finalSource-n.leading)≤h):=by
 intro n i g t w l h b low
 have lm:ord x l=n.middle:=contactMiddle72 data input x m
 have ud:ord x (ext data.direction)= -w:=by rw[contactDirection72 data x m];dsimp only[w,g,n];omega
 have nz:=Z5.nz dn
 constructor
 ·have lo:=rational_derivative_lower_order x nz dn
  have h1:ord x (l*ext data.direction)=n.middle-w:=by
    rw[ord_mul x (left_ne_zero_of_mul nz) (extend_ne data.direction_ne),lm,ud];omega
  change ord x (l*ext data.direction)-ord x (l*ext data.direction)%2≤_ at lo
  dsimp only[h]
  rw[ord_div x dn nz,lm,h1]
  rw[h1] at lo
  clear * - lo low;omega
 intro fp gap
 let a:=ext (rhoErrorA data)
 let c:=ext (rhoErrorB A B)
 let d:=(ext (A.terminalCross B))^4/((ext (planeMap (C A.gamma)))^4*ext (A.terminalY B)*ext (planeMap A.Y))
 have bn:c≠0:=extend_ne (div_ne_zero (mul_ne_zero (plane_ne data.secondG_ne) (plane_ne A.layer.den_ne)) data.terminalCross_ne)
 have ng:=extN5 (C_ne_zero.mpr A.gamma_ne)
 have ny:ext (planeMap A.Y)≠0:=extN5 (alphaY_separable A.layer.coprime).ne_zero
 have nt:=extend_ne (A.terminalY_ne B)
 have nc:=extend_ne data.terminalCross_ne
 have nd:d≠0:=div_ne_zero (pow_ne_zero _ nc) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ng) nt) ny)
 have hm:=pr.middle_lower
 have ff:=pr.first_factor
 have ss:=pr.second_factor
 have er:=pr.D_eq
 have ii:=pr.first_source_simple
 have fr:=pr.first_denominator_nonneg
 have co:ord x c=g+n.firstDenominator-n.crossPolynomial:=(rho_error_orders data x).2
 have bl:g-(t+i)/2≤ord x c:=by
   rw[co]
   dsimp only[t,n,i]
   have nn:=pr.leading_nonneg
   have ni:0≤kind.lowAllowance:=by cases kind <;> decide
   clear * - hm ff ss er ii fr nn ni;omega
 have bp:0<ord x c:=by clear * - bl gap;omega
 have dc:ord x d=4*n.crossPolynomial-n.finalSource-n.initialSource:=by
  have zg:ord x (ext (planeMap (C A.gamma)))=0:=by
   rw[extended_polynomial_order]
   simp [A.gamma_ne]
  dsimp only[d]
  rw[ord_div x (pow_ne_zero _ nc) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ng) nt) ny),ord_pow x nc,
     ord_mul x (mul_ne_zero (pow_ne_zero _ ng) nt) ny,ord_mul x (pow_ne_zero _ ng) nt,ord_pow x ng,zg]
  change (↑(4:ℕ):ℤ)*n.crossPolynomial-((↑(4:ℕ):ℤ)*0+n.finalSource+n.initialSource)=_
  norm_num;ring
 have line:ord x d+n.middle=2*t-n.finalSource-n.leading:=by
  rw[dc]
  dsimp only[t,n]
  clear * - ff ss er;omega
 have he:∂ a/a+d=∂ (l*ext data.direction)/(l*ext data.direction):=contactLog72 data e dPow
 have e1:f+1=a+c:=by
  have hh:rho data=f:=by simpa using hf
  rw[←hh];exact rho_add_one data
 have fn:f≠0:=by
  have hh:rho data=f:=by simpa using hf
  rw[←hh];exact rho_ne data
 have cost:=contactAux72 x (contactNonzero72 data) bn fn e1 nd (by rw[he];exact div_ne_zero dn nz) fp bp
 rw[he] at cost
 dsimp only[h];rw[lm]
 clear * - cost line low bl;omega
end
end ProximityPrize.SubmissionBinaryLower.T60

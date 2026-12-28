import ProximityPrize.SubmissionBinaryLower.FlatRatio72
import ProximityPrize.SubmissionBinaryLower.ContactLog72
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
section
open ube ufC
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
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

local notation "∂" => rationalDerivative

private theorem uBhP (x:L) {a b f d:EL} (an:a≠0) (bn:b≠0) (fn:f≠0)
 (eq:f+1=a+b) (dn:d≠0) (sn:∂ a/a+d≠0) (fp:0<ord x f) (bp:0<ord x b) :
 min (min (ord x f-1) (ord x b-1)) (ord x d)≤ord x (∂ a/a+d):=by
 by_cases z:∂ a=0
 ·rw[z,zero_div,zero_add];exact min_le_right _ _
 have e:f+b=a+1:=by
   rw[←add_zero (f+b),←Z5.add_zero 1,←add_assoc,add_right_comm f b 1,eq,add_assoc a,Z5.add_zero,add_zero]
 have dh:∂ (a+1)=∂ a:=by
  rw[ufR,←map_one (algebraMap L[X] EL),ufU,derivative_one,map_zero,add_zero]
 have pn:a+1≠0:=Z5.nz (by rw[dh];exact z)
 have lo:=ulG x fn bn (show f+b≠0 by rw[e];exact pn)
 rw[e] at lo
 have hi:0<ord x (a+1):=lt_of_lt_of_le (lt_min fp bp) lo
 have hu:=(uiJ x (one_ne_zero:(1:EL)≠0) pn (by simpa only [ord_one] using hi)).2
 rw[add_comm 1,add_assoc,Z5.add_zero,add_zero,ord_one] at hu
 have hd:=ugV x pn (by rw[dh];exact z)
 rw[dh] at hd
 have hl:=ulG x (div_ne_zero z an) dn sn
 rw[ord_div x z an,hu] at hl
 clear * - hl hd lo;omega

theorem uBhV (data:A.TerminalData B r) (x:L) (m:ℤ) :
 ord x (ext data.direction)=(data.pointNumbers x m).firstDirection-(data.pointNumbers x m).secondNumerator:=by
 change _=ord x (ext R)-ord x (ext (planeMap (A.secondG B)))
 have z:=congrArg (ord x) (congrArg ext data.R_eq)
 rw[map_mul,ord_mul x (extN5 data.secondG_ne) (extend_ne data.direction_ne)] at z
 exact (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans z.symm))

theorem uBhg (data:A.TerminalData B r) (input:NativeInputs A r) (x:L) (m:ℤ) :
 ord x (ext (planeMap (D.gj 1)/planeMap Ndom))=(data.pointNumbers x m).middle:=by
 have mn:Ndom≠0:=by intro hz;have a:=ucP.udu;rw[hz,natDegree_zero] at a;omega
 rw[map_div₀,ord_div x (extN5 input.bn) (extN5 mn)]
 rfl

theorem uBhW (data:A.TerminalData B r) (input:NativeInputs A r) (x:L) (e:K[X])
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
 have lm:ord x l=n.middle:=uBhg data input x m
 have ud:ord x (ext data.direction)= -w:=by rw[uBhV data x m];dsimp only[w,g,n];omega
 have nz:=Z5.nz dn
 constructor
 ·have lo:=ugV x nz dn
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
 have ny:ext (planeMap A.Y)≠0:=extN5 (uic A.layer.coprime).ne_zero
 have nt:=extend_ne (A.ulL B)
 have nc:=extend_ne data.terminalCross_ne
 have nd:d≠0:=div_ne_zero (pow_ne_zero _ nc) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ng) nt) ny)
 have hm:=pr.middle_lower
 have ff:=pr.first_factor
 have ss:=pr.second_factor
 have er:=pr.D_eq
 have ii:=pr.first_source_simple
 have fr:=pr.first_denominator_nonneg
 have co:ord x c=g+n.firstDenominator-n.crossPolynomial:=(u2r data x).2
 have bl:g-(t+i)/2≤ord x c:=by
   rw[co]
   dsimp only[t,n,i]
   have nn:=pr.leading_nonneg
   have ni:0≤kind.lowAllowance:=by cases kind <;> decide
   clear * - hm ff ss er ii fr nn ni;omega
 have bp:0<ord x c:=by clear * - bl gap;omega
 have dc:ord x d=4*n.crossPolynomial-n.finalSource-n.initialSource:=by
  have zg:ord x (ext (planeMap (C A.gamma)))=0:=by
   rw[ucj]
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
 have he:∂ a/a+d=∂ (l*ext data.direction)/(l*ext data.direction):=uAsH data e dPow
 have e1:f+1=a+c:=by
  have hh:rho data=f:=by simpa using hf
  rw[←hh];exact uwA data
 have fn:f≠0:=by
  have hh:rho data=f:=by simpa using hf
  rw[←hh];exact rho_ne data
 have cost:=uBhP x (u39 data) bn fn e1 nd (by rw[he];exact div_ne_zero dn nz) fp bp
 rw[he] at cost
 dsimp only[h];rw[lm]
 clear * - cost line low bl;omega
/-- The order of a nonzero sum follows the smaller summand unless the orders tie. -/
def ContactOrder72 (a b c : ℤ) : Prop :=
 (c=a ∧ a≤b) ∨ (c=b ∧ b≤a) ∨ (a=b ∧ a≤c)

private theorem contact_order (x:L) {a b c:EL} (an:a≠0) (bn:b≠0) (cn:c≠0)
 (eq:c=a+b) : ContactOrder72 (ord x a) (ord x b) (ord x c) := by
 subst c
 unfold ContactOrder72
 rcases lt_trichotomy (ord x a) (ord x b) with lo|tie|hi
 · left
   rw[(uiJ x an bn lo).2]
   exact ⟨rfl,lo.le⟩
 · right
   right
   exact ⟨tie,by simpa only [←tie,min_self] using ulG x an bn cn⟩
 right
 left
 rw[add_comm,(uiJ x bn an hi).2]
 exact ⟨rfl,hi.le⟩

private theorem contact_even (x:L) {a:EL} (h:∂ a≠0) : ord x (∂ a)%2=0 := by
 have odd:rationalOdd a≠0:=by
  intro hz
  apply h
  rw[rationalDerivative,hz,zero_pow (by decide)]
 rw[rationalDerivative,ord_pow x odd,Nat.cast_ofNat]
 omega

/-- Orders from the two summands of the contact identity and their derivatives. -/
structure LogContact72 (r e w g a z mid fd cross u n D chi h : ℤ) : Prop where
 unit : ContactOrder72 u 0 n
 value : ContactOrder72 (z+a+2*g-w-r) (g+fd-cross) n
 parity : (h-w)%2=0 ∧ (D+u)%2=0
 chi_lower : fd-cross-1≤chi ∧ chi%2=0
 derivative :
  (h=2*r-e-a ∧ D+u=g+chi) ∨
  ∃ order:ℤ, ContactOrder72 h (2*r-e-a) order ∧
   (z+a+2*g-w-r+order-mid)%2=0 ∧ -1≤order-mid ∧
   ContactOrder72 (z+a+2*g-w-r+order-mid) (g+chi) (D+u)

/-- Equal zero derivative is handled before introducing a charge for its order. -/
structure LogContactZero72 (r e w g a z mid fd cross u n D h : ℤ) : Prop where
 unit : ContactOrder72 u 0 n
 value : ContactOrder72 (z+a+2*g-w-r) (g+fd-cross) n
 parity : (h-w)%2=0 ∧ (D+u)%2=0
 derivative :
  ContactOrder72 h (2*r-e-a) (D+u-(z+a+2*g-w-r)+mid) ∧
   -1≤D+u-(z+a+2*g-w-r)

theorem contact_derivative (data:A.TerminalData B r) (input:NativeInputs A r) (x:L)
 (J e:K[X]) (gPow:A.secondG B=J^(2^5)) (dPow:B.den=e^(2^5))
 {f:EL} (df:∂ f≠0) (hf:rho data=f^((2:ℕ)^0))
 {kind:TerminalSiteKind} {m:ℤ} (pr:TerminalPointRows kind (data.pointNumbers x m))
 (dl:∂ (ext (planeMap (D.gj 1)/planeMap Ndom)*ext data.direction)≠0) :
 let s:=data.pointNumbers x m
 let t:=2*s.terminalDenominator+s.finalSource
 let w:=s.secondNumerator-s.firstDirection
 let u:=ord x f
 let n:=ord x (f+1)
 let o:=ord x (∂ f/f)
 let l:=ext (planeMap (D.gj 1)/planeMap Ndom)
 let h:=ord x (∂ (l*ext data.direction)/(l*ext data.direction))+ord x l
 (∂ (uuL A B)=0 →
  LogContactZero72 t s.finalSource w s.secondNumerator s.leading s.secondDenominator
   s.middle s.firstDenominator s.crossPolynomial u n o h) ∧
 (∂ (uuL A B)≠0 →
  LogContact72 t s.finalSource w s.secondNumerator s.leading s.secondDenominator
   s.middle s.firstDenominator s.crossPolynomial u n o (ord x (∂ (uuL A B))) h) := by
 intro s t w u n o l h
 let H:=ext (rhoErrorA data)
 let G:=ext (planeMap (A.secondG B))
 let U:=uuL A B
 let V:=l*ext data.direction
 let Lg:=∂ V/V
 let C₀:=(ext (A.terminalCross B))^4/((ext (planeMap (C A.gamma)))^4*ext (A.terminalY B)*ext (planeMap A.Y))
 have hn:H≠0:=u39 data
 have gn:G≠0:=extN5 data.secondG_ne
 have fd:planeMap A.layer.den≠0:=plane_ne A.layer.den_ne
 have cross:A.terminalCross B≠0:=right_ne_zero_of_mul data.den_ne
 have un:U≠0:=extend_ne (div_ne_zero fd cross)
 have ng:=extN5 (C_ne_zero.mpr A.gamma_ne)
 have ny:ext (planeMap A.Y)≠0:=extN5 (uic A.layer.coprime).ne_zero
 have nt:=extend_ne (A.ulL B)
 have nc:=extend_ne cross
 have cn:C₀≠0:=div_ne_zero (pow_ne_zero _ nc) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ng) nt) ny)
 have vn:V≠0:=Z5.nz dl
 have Ln:Lg≠0:=div_ne_zero dl vn
 have fn:f≠0:=Z5.nz df
 have fw:f+1≠0:=by
  intro hz
  have eq:f=1:=(eq_neg_of_add_eq_zero_left hz).trans (CharTwo.neg_eq _)
  apply df
  rw[eq,Z5.derivative_one]
 have hfr:rho data=f:=by simpa using hf
 have fval:f+1=H+G*U:=by
  rw[←hfr,uwA]
  change _=ext (rhoErrorA data)+ext (planeMap (A.secondG B))*ext (planeMap A.layer.den/A.terminalCross B)
  rw[←map_mul,←mul_div_assoc]
  rfl
 have lm:ord x l=s.middle:=uBhg data input x m
 have gd:ord x G=s.secondNumerator:=rfl
 have vd:ord x V=s.middle-w:=by
  dsimp only[V]
  rw[ord_mul x (left_ne_zero_of_mul vn) (extend_ne data.direction_ne),lm,uBhV data x m]
  change s.middle+(s.firstDirection-s.secondNumerator)=_
  dsimp only[w]
  omega
 have lgord:ord x Lg=h-s.middle:=by
  change ord x Lg=ord x Lg+ord x l-s.middle
  rw[lm]
  omega
 have init:ContactOrder72 u 0 n:=by
  simpa only [ord_one] using contact_order x fn one_ne_zero fw rfl
 have ho:ord x H=s.secondDenominator+s.leading+2*s.secondNumerator-w-t:=by
  have q:ord x H=s.secondDenominator+s.leading+
    2*(s.secondNumerator-3*s.terminalDenominator)+s.resultantDirection-
      2*s.terminalVOrder-s.finalSource:=(u2r data x).1
  have ve:=pr.V_eq
  have se:=pr.S_eq
  have de:=pr.det_eq
  dsimp only[s,t,w] at *
  clear * - q ve se de
  omega
 have uo:ord x U=s.firstDenominator-s.crossPolynomial:=by
  dsimp only[U,uuL]
  rw[map_div₀,ord_div x (extend_ne fd) nc]
  rfl
 have co:ord x C₀=2*t-s.finalSource-s.leading-s.middle:=by
  have zg:ord x (ext (planeMap (C A.gamma)))=0:=by
   rw[ucj]
   simp [A.gamma_ne]
  dsimp only[C₀]
  rw[ord_div x (pow_ne_zero _ nc) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ng) nt) ny),ord_pow x nc,
    ord_mul x (mul_ne_zero (pow_ne_zero _ ng) nt) ny,ord_mul x (pow_ne_zero _ ng) nt,ord_pow x ng,zg]
  change ↑(4:ℕ)*s.crossPolynomial-(↑(4:ℕ)*0+s.finalSource+s.initialSource)=_
  norm_num
  have ff:=pr.first_factor
  have sf:=pr.second_factor
  have te:=pr.D_eq
  dsimp only[s,t] at *
  clear * - ff sf te
  omega
 have fullOrder:ContactOrder72 (s.secondDenominator+s.leading+2*s.secondNumerator-w-t)
     (s.secondNumerator+s.firstDenominator-s.crossPolynomial) n:=by
  have b:=contact_order x hn (mul_ne_zero gn un) fw fval
  rw[ord_mul x gn un,ho,gd,uo,←add_sub_assoc] at b
  exact b
 have fo:ord x (∂ f)=o+u:=by
  dsimp only[o,u]
  rw[ord_div x df fn,sub_add_cancel]
 have even:(h-w)%2=0 ∧ (o+u)%2=0:=by
  constructor
  ·have he:=contact_even x dl
   have ho:h=ord x Lg+ord x l:=rfl
   have hv:ord x Lg=ord x (∂ V)-(s.middle-w):=ord_div x dl vn |>.trans (by rw[vd])
   have e:h-w=ord x (∂ V):=by clear * - ho hv lm;omega
   rwa[e]
  rw[←fo]
  exact contact_even x df
 have dg:∂ G=0:=by
  dsimp only[G]
  rw[gPow,show (2:ℕ)^5=16*2 by decide,pow_mul,map_pow,map_pow,Z5.uzS]
 have dev:∂ f=∂ H+G*∂ U:=by
  have p:=congrArg rationalDerivative fval
  rw[ufR,Z5.derivative_one,add_zero,ufR,ugO,dg,zero_mul,zero_add] at p
  exact p
 have lg:∂ H/H+C₀=Lg:=uAsH data e dPow
 have caseH (dh:∂ H≠0) :
   ContactOrder72 h (2*t-s.finalSource-s.leading) (ord x (∂ H)-ord x H+s.middle) ∧
   -1≤ord x (∂ H)-ord x H:=by
  have ident:∂ H/H=Lg+C₀:=by
   rw[←lg,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have b:=contact_order x Ln cn (div_ne_zero dh hn) ident
  rw[ord_div x dh hn,lgord,co] at b
  have lower:=ugV x hn dh
  change ord x H-ord x H%2≤_ at lower
  constructor
  ·unfold ContactOrder72 at b ⊢
   omega
  omega
 constructor
 ·intro dz
  change ∂ U=0 at dz
  have de:∂ f=∂ H:=by rwa[dz,mul_zero,add_zero] at dev
  have dh:∂ H≠0:=by rw[←de];exact df
  have eq:ord x (∂ H)=o+u:=de ▸ fo
  have b:=caseH dh
  rw[eq,ho] at b
  exact ⟨init,fullOrder,even,b⟩
 intro dz
 change ∂ U≠0 at dz
 have dord:=ord_mul x gn dz
 have chilo: s.firstDenominator-s.crossPolynomial-1≤ord x (∂ U) ∧ ord x (∂ U)%2=0:=by
  have b:=ugV x un dz
  change ord x U-ord x U%2≤_ at b
  rw[uo] at b
  exact ⟨by omega,contact_even x dz⟩
 by_cases dh:∂ H=0
 ·have a:ord x C₀=ord x Lg:=by
   rw[dh,zero_div,zero_add] at lg
   rw[lg]
  have b:=congrArg (ord x) dev
  rw[dh,zero_add,fo,dord,gd] at b
  refine ⟨init,fullOrder,even,chilo,.inl ⟨?_,b⟩⟩
  clear * - a co lgord
  omega
 have p:=caseH dh
 have Hder:=contact_even x dh
 have T:=contact_order x dh (mul_ne_zero gn dz) df dev
 rw[fo,dord,gd] at T
 let j:=ord x (∂ H)-ord x H+s.middle
 have eq:s.secondDenominator+s.leading+2*s.secondNumerator-w-t+j-s.middle=ord x (∂ H):=by
  dsimp only[j]
  clear * - ho
  omega
 refine ⟨init,fullOrder,even,chilo,.inr ⟨j,p.1,?_,?_,?_⟩⟩
 ·rwa[eq]
 ·dsimp only[j]
  omega
 rwa[eq]
end
end ProximityPrize.SubmissionBinaryLower.T60

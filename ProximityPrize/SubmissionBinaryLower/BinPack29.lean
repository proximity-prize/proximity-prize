import ProximityPrize.SubmissionBinaryLower.BinPack26
import ProximityPrize.SubmissionBinaryLower.BinPack25
import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 12000
section
section EarlierProof
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60.Z5
open Polynomial ubQ
open scoped BigOperators Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000
variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "∂" => rationalDerivative


variable {Y₀ M f W : FractionRing (Polynomial F)} {l : ℕ}
def usl (big:Bool) (m q:ℤ) : Prop :=
 if big then m%2=0 ∨ (m-1)%8=0 else
 max (m-m%8) (m+2-(m+2)%8-4) ≤ q

private lemma uDIS {m a b:ℤ} (sm:l<3)
 (low:m-m%2≤(2:ℤ)^l*a) (hi:a-a%2≤b) :
 max (m-m%8) (m+2-(m+2)%8-4) ≤ (2:ℤ)^l*b := by
 rw[max_le_iff]
 interval_cases l <;> norm_num at * <;> omega

private lemma uBFC (mn:M≠0) (sm:l<4)
 (de:∂ M=W^(2^l)) (dw:∂ W≠0) (x:F) :
 usl (decide (l=3)) (ord x M) ((2:ℤ)^l * ord x (∂ W)) := by
 have wn:=nz dw
 have dm:∂ M≠0:=by rw[de];exact pow_ne_zero _ wn
 unfold usl
 split
 ·rename_i h
  have eq:l=3:=of_decide_eq_true h
  by_cases ht:ord x M%2=0
  ·exact Or.inl ht
  have a:=(uq2 x mn (by omega)).2
  rw[de,ord_pow x wn,eq] at a
  norm_num at a
  omega
 ·rename_i h
  have hl:l≠3:=by intro eq;exact h (decide_eq_true eq)
  have a:=ugV x mn dm
  rw[de,ord_pow x wn,Nat.cast_pow,Nat.cast_ofNat] at a
  exact uDIS (by omega : l<3) a (ugV x wn dw)

def uAn4 (Y₀ f:E) : Prop :=
 ∃ (big:Bool) (zh:E), spatialDegree zh≤0 ∧
  (∀ x:F, usl big (ord x (Y₀*f)) (ord x zh+ord x (Y₀*f))) ∧
  (∀ x:F, Near Y₀ f x → usl big (ord x Y₀+ord x (f+1)) (ord x zh+ord x Y₀)) ∧
  (big=true → uAQw Y₀ f ∨ Hard72 Y₀ f)

private lemma uju (s:Split Y₀) (df:∂ f≠0) (sm:l<4)
 (de:∂ (Y₀*f)=W^(2^l)) (dw:∂ W≠0)
 (pick:l=3 → uAQw Y₀ f ∨ Hard72 Y₀ f) : uAn4 Y₀ f := by
 have wn:=nz dw
 have mn:=mul_ne_zero s.nz (nz df)
 have dm:∂ (Y₀*f)≠0:=by rw[de];exact pow_ne_zero _ wn
 have dwn:=pow_ne_zero (2^l) dw
 refine ⟨decide (l=3),(∂ W)^(2^l)/(Y₀*f),?_,?_,?_,fun q=>pick (of_decide_eq_true q)⟩
 ·have a:=ujh (Y₀*f) dm
  have b:=ujh W dw
  rw[de,udA wn] at a
  rw[ufz dwn mn,udA dw]
  exact sub_nonpos.mpr (le_trans (mul_le_mul_of_nonneg_left (by omega : spatialDegree (∂ W)≤spatialDegree W) (by positivity)) (by omega))
 ·intro x
  rw[ord_div x dwn mn,sub_add_cancel,ord_pow x dw,Nat.cast_pow,Nat.cast_ofNat]
  exact uBFC mn sm de dw x
 rintro x ⟨_,_,_,hu,_⟩
 obtain ⟨V,dv,hv⟩:=s.simple l sm
 have de':∂ (Y₀*(f+1))=(W+V)^(2^l):=by
  rw[cancel_pow,←hv,←de,mul_add,mul_one,ufR]
 have dz:∂ (W+V)=∂ W:=ds_shift dv
 have dn:∂ (W+V)≠0:=by rw[dz];exact dw
 have fn:∂ (f+1)≠0:=by rw[ufR,derivative_one,_root_.add_zero];exact df
 have low:=uBFC (mul_ne_zero s.nz (nz fn)) sm de' dn x
 rw[ord_mul x s.nz (nz fn),dz] at low
 rw[ord_div x dwn mn,ord_mul x s.nz (nz df),hu,_root_.add_zero,sub_add_cancel,
    ord_pow x dw,Nat.cast_pow,Nat.cast_ofNat]
 exact low

theorem uDij (s:Split Y₀) (df:∂ f≠0) (tw:∀x:F,ord x (Y₀*f)%4≤1) :
 (∃R:E,∂ (Y₀*f)=R^(2^4)) ∨
 ∃ T:E, spatialDegree T≤0 ∧ ((First Y₀ f T ∧ uAn4 Y₀ f) ∨ Second Y₀ f T) := by
 have mn:=mul_ne_zero s.nz (nz df)
 rcases u84 (∂ (Y₀*f)) 4 with ⟨R,dr⟩|⟨l,sm,W,dw,de⟩
 ·exact Or.inl ⟨R,dr⟩
 have dm:∂ (Y₀*f)≠0:=by rw[de];exact pow_ne_zero _ (nz dw)
 right
 rcases u84 (Y₀*f/∂ (Y₀*f)+Y₀/∂ Y₀) 4 with ⟨R,dr⟩|⟨h,hs,U,du,eq⟩
 ·have bound:=utG (nz dw) dw
  have wn:=div_ne_zero dw (nz dw)
  have pay:=fun x=>uA8P s mn dm R dr sm de dw x (tw x)
  refine ⟨_,?_,Or.inr ⟨pay,?_⟩⟩
  ·rw[udA wn]
   exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
  rintro x ⟨ey,eu,uy,fu,nh⟩
  refine ⟨uA8Q s df dm R dr x ey uy fu nh,?_⟩
  rw[add_comm (ord x (f+1))]
  exact log_near s df dm sm de dw x ey eu uy fu nh (pay x)
 refine ⟨_,uBDf s mn dm hs eq du,Or.inl ⟨⟨uAkz s mn dm hs eq du,?_⟩,uju s df sm de dw (by intro il;subst l;exact fork72 s df de dw hs eq du)⟩⟩
 rintro x ⟨ey,_,uy,fu,nh⟩
 exact ratio_near s df dm hs eq du x ey uy fu nh
end ProximityPrize.SubmissionBinaryLower.T60.Z5
end EarlierProof
end
section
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
end
end ProximityPrize.SubmissionBinaryLower.T60
end
section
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

private def LB73 (x:L) (u:EL) (j:ℤ) : Prop := u=0 ∨ j≤ord x u
private theorem uAUc {x:L} {u v:EL} {j:ℤ} (a:LB73 x u j) (b:LB73 x v j):LB73 x (u+v) j:=by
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
 exact .inr ((le_min ha hb).trans (ulG x hu hv nn))

private theorem uDzB (x:L) {a b c p q r k:EL}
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
   apply uAUc
   ·right;rw[ord_mul x an (pow_ne_zero 2 rn),ord_pow x rn,Nat.cast_ofNat];omega
   right;rw[ord_mul x (mul_ne_zero bn qn) rn,ord_mul x bn qn];omega
  have u:=uAUc goal (cq _ (by omega))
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
 have u:=uAUc (uAUc mid (cq _ (by omega))) hk
 have id73:b*q*r+c*q^2+b*k^2=a*r^2:=by
  linear_combination -d2 + (b*q*r+c*q^2)*CharTwo.two_eq_zero (R:=EL)
 rw[id73] at u
 have impossible:=u.resolve_left (mul_ne_zero an (pow_ne_zero 2 rn))
 rw[ord_mul x an (pow_ne_zero 2 rn),ord_pow x rn,Nat.cast_ofNat] at impossible
 omega

theorem uBAY (data:A.TerminalData B r) (input:NativeInputs A r) (x:L)
  (outside:ord x (ext (planeMap Ndom))=0) (lead:ord x (ext (planeMap (D.gj 2)))=0)
  (lo:ord x (ext A.terminalK)<ord x (ext (planeMap q)))
  (odd:(ord x (ext (planeMap q))-ord x (ext A.terminalK))%2=1):
  2≤ord x (ext (planeMap (D.gj 1))):=by
 have dz: D.gj 2*r^2+D.gj 1*p^2+D.gj 0*q^2=0:=by
  rw[input.r2,input.p2,input.q2,derivative_mul,derivative_mul,derivative_mul]
  linear_combination (D.gj 2*D.gj 0*derivative (D.gj 1)+D.gj 1*D.gj 0*derivative (D.gj 2)+D.gj 1*D.gj 2*derivative (D.gj 0))*CharTwo.two_eq_zero (R:=K[X])
 have tri:=congrArg (fun a=>ext (planeMap a)) dz
 simp only[map_add,map_mul,map_pow,map_zero] at tri
 have nz:Ndom≠0:=by intro y;have h:=ucP.udu;rw[y,natDegree_zero] at h;omega
 have det:=data.det
 unfold udG at det
 have eq:=congrArg ext ((div_eq_iff (pow_ne_zero 2 (plane_ne nz))).mp det)
 rw[←mul_pow] at eq
 simp only[map_add,map_mul,map_pow] at eq
 have kn:=mul_ne_zero (extend_ne data.root_ne) (extN5 nz)
 have ko:ord x (ext A.terminalK*ext (planeMap Ndom))=ord x (ext A.terminalK):=by
  rw[ord_mul x (extend_ne data.root_ne) (extN5 nz),outside,add_zero]
 refine uDzB x (extN5 D.ucc) (extN5 input.bn) (extN5 input.qn) kn ?_ lead ?_ tri eq
    (by rwa[ko]) (by rwa[ko])
 ·right;rw[ucj];exact Int.natCast_nonneg _
 rw[ucj];exact Int.natCast_nonneg _
theorem uAcm (data:A.TerminalData B r) (input:NativeInputs A r) (x:L)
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
 have non: -kind.lowAllowance≤n.firstCoefficient:=pr.uiX
 have cl:min (n.firstNumerator+n.secondDenominator) (n.secondNumerator+n.firstDenominator)≤n.crossPolynomial:=pr.cross_low
 have cu:min n.crossPolynomial (n.secondNumerator+n.firstDenominator)≤n.firstNumerator+n.secondDenominator:=pr.cross_upper_first
 have fd:0≤n.firstDenominator:=pr.first_denominator_nonneg
 have cc:n.secondNumerator=0∨n.secondDenominator=0:=pr.coprime_second
 have wr:n.wronskianOrder=n.firstCoefficient+2*n.firstNumerator:=pr.wronskian
 have dq:n.wronskianOrder=6:=by omega
 have om:=atx.site_values.1.trans out
 have mm:=uBAY data input x om ha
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
end
section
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
noncomputable def uuL (A:NativeAlphaData s p q R T)
 (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q) : EL :=
 ext (planeMap A.layer.den/A.terminalCross B)


private theorem uCD1 (data:A.TerminalData B r) (x:L)
 {kind:TerminalSiteKind} {m:ℤ} (pr:TerminalPointRows kind (data.pointNumbers x m)) :
 let n:=data.pointNumbers x m
 0<n.crossPolynomial → n.crossPolynomial<n.secondNumerator → n.firstDenominator=0:=by
  intro n xp xl
  have ha:0<n.firstNumerator:=by
   have hu:=pr.cross_upper_first
   have hz:=pr.coprime_second
   have hd:=pr.first_denominator_nonneg
   dsimp only[n] at *
   clear * - hu hz hd xp xl
   omega
  let jK:=algebraMap K L
  have cp:IsCoprime A.G A.layer.den:=by
   obtain ⟨u,v,h⟩:=A.layer.coprime
   let iv:=C A.gamma⁻¹
   have unit:iv*C A.gamma=1:=by rw[show iv=C A.gamma⁻¹ from rfl,←C_mul,inv_mul_cancel₀ A.gamma_ne,map_one]
   refine ⟨u*iv,v-u*iv*A.nu,?_⟩
   unfold NativeAlphaData.G alphaG
   calc
    _=u*(iv*C A.gamma)*A.layer.num+v*A.layer.den:=by ring
    _=_:=by rw[unit,mul_one,h]
  change 0<ord x (ext (planeMap A.G)) at ha
  change ord x (ext (planeMap A.layer.den))=0
  rw[ucj] at ha ⊢
  have gm:(A.G.map jK).eval x=0:=by
   by_contra nx
   rw[rootMultiplicity_eq_zero nx,Nat.cast_zero] at ha
   exact lt_irrefl _ ha
  have dm:(A.layer.den.map jK).eval x≠0:=by
   intro en
   obtain ⟨u,v,h⟩:=cp.map (Polynomial.mapRingHom jK)
   have H:=congrArg (eval x) h
   change (u*A.G.map jK+v*A.layer.den.map jK).eval x=(1:L[X]).eval x at H
   simp only[eval_add,eval_mul,eval_one,gm,en,mul_zero,add_zero] at H
   exact zero_ne_one H
  rw[rootMultiplicity_eq_zero dm,Nat.cast_zero]

private theorem uCD7 (x:L) {b a h:EL} (bn:b≠0) (an:a≠0) (hn:h≠0) (hs:h=a+b) :
  ((ord x h=ord x a ∧ ord x h≤ord x b) ∨ (ord x b=ord x h ∧ ord x h≤ord x a) ∨
    (ord x b=ord x a ∧ ord x a≤ord x h)):=by
 subst h
 rcases lt_trichotomy (ord x a) (ord x b) with l|eq|r
 · left;rw[(uiJ x an bn l).2];exact ⟨rfl,l.le⟩
 · right;right;exact ⟨eq.symm,by simpa only [eq,min_self] using ulG x an bn hn⟩
 · right;left;rw[add_comm,(uiJ x bn an r).2];exact ⟨rfl,r.le⟩

theorem uAu9 (data:A.TerminalData B r) (x:L) (J e:K[X])
 (gPow:A.secondG B=J^(2^5)) (dPow:B.den=e^(2^5))
 {f:EL} (df:∂ f≠0) (hf:rho data=f^((2:ℕ)^0))
 {kind:TerminalSiteKind} {m:ℤ} (pr:TerminalPointRows kind (data.pointNumbers x m))
 (dz:∂ (ext (planeMap (D.gj 1)/planeMap Ndom)*ext data.direction)=0) :
 let n:=data.pointNumbers x m
 let i:=kind.lowAllowance
 let g:=n.secondNumerator
 let z:=n.secondDenominator
 let a:=n.leading
 let t:=2*n.terminalDenominator+n.finalSource
 let w:=g-n.firstDirection
 let u:=ord x f
 let l:=ord x (∂ f/f)
 (∂ (uuL A B)=0 → z+a+2*g-w-t-n.finalSource-1≤l+u) ∧
 (∂ (uuL A B)≠0 → ush i t n.finalSource w g a z u l (ord x (∂ (uuL A B)))):=by

 intro n i g z a t w u l
 let h:=ext (rhoErrorA data)
 let b:=uuL A B
 let G:=ext (planeMap (A.secondG B))
 let d:=(ext (A.terminalCross B))^4/((ext (planeMap (C A.gamma)))^4*ext (A.terminalY B)*ext (planeMap A.Y))
 have ng:=extN5 (C_ne_zero.mpr A.gamma_ne)
 have ny:ext (planeMap A.Y)≠0:=extN5 (uic A.layer.coprime).ne_zero
 have nt:=extend_ne (A.ulL B)
 have nc:=extend_ne data.terminalCross_ne
 have nd:d≠0:=div_ne_zero (pow_ne_zero _ nc) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ng) nt) ny)
 have dc:ord x d=4*n.crossPolynomial-n.finalSource-n.initialSource:=by
  have zg:ord x (ext (planeMap (C A.gamma)))=0:=by
   rw[ucj]
   simp [A.gamma_ne]
  dsimp only[d]
  rw[ord_div x (pow_ne_zero _ nc) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ng) nt) ny),ord_pow x nc,
     ord_mul x (mul_ne_zero (pow_ne_zero _ ng) nt) ny,ord_mul x (pow_ne_zero _ ng) nt,ord_pow x ng,zg]
  change (↑(4:ℕ):ℤ)*n.crossPolynomial-((↑(4:ℕ):ℤ)*0+n.finalSource+n.initialSource)=_
  norm_num;ring
 have hn:h≠0:=u39 data
 have log:∂ h/h=d:=by
   have eq:∂ h/h+d=0:=by rw[show ∂ h/h+d=_ from uAsH data e dPow,dz,zero_div]
   exact (eq_neg_of_add_eq_zero_left eq).trans (CharTwo.neg_eq _)
 have dh:∂ h≠0:=by intro h0;rw[h0,zero_div] at log;exact nd log.symm
 have ds:ord x (∂ h)=z+a+2*g-w-t+4*n.crossPolynomial-n.finalSource-n.initialSource:=by
   have oa:ord x h=z+a+2*(g-3*n.terminalDenominator)+n.resultantDirection-2*n.terminalVOrder-n.finalSource:=
     (u2r data x).1
   have oh:=congrArg (ord x) log
   rw[ord_div x dh hn,dc,oa] at oh
   have vv:n.terminalVOrder=n.determinantRoot-2*n.terminalDenominator:=pr.V_eq
   have ss:n.resultantDirection=n.determinant+n.firstDirection-n.secondNumerator:=pr.S_eq
   have det:n.determinant=2*n.determinantRoot:=pr.det_eq
   dsimp only[w,t,g] at *
   clear * - oh vv ss det
   omega
 have og:∂ G=0:=by
   dsimp only[G]
   rw[gPow,show (2:ℕ)^5=16*2 by decide,pow_mul,map_pow,map_pow,Z5.uzS]
 have hh:rho data=f:=by simpa using hf
 have ident:f+1=h+G*b:=by
   rw[←hh,uwA]
   change _=ext (rhoErrorA data)+ext (planeMap (A.secondG B))*ext (planeMap A.layer.den/A.terminalCross B)
   rw[←map_mul,←mul_div_assoc]
   rfl
 have sum:∂ f=∂ h+G*∂ b:=by
   have p:=congrArg rationalDerivative ident
   rw[ufR,←map_one (algebraMap L[X] EL),ufU,derivative_one,
     map_zero,add_zero,ufR,ugO,og,zero_mul,zero_add] at p
   exact p
 have lu:l+u=ord x (∂ f):=by
   dsimp only[l,u];rw[ord_div x df (Z5.nz df),sub_add_cancel]
 have xn:0≤n.crossPolynomial:=pr.cross_polynomial_nonneg
 have ys:n.initialSource=0∨n.initialSource=1:=pr.first_source_simple
 constructor
 · intro bz
   change ∂ b=0 at bz
   rw[bz,mul_zero,add_zero] at sum
   rw[lu,sum,ds]
   clear * - xn ys
   omega
 intro db
 change ∂ b≠0 at db
 have bn:b≠0:=Z5.nz db
 have bo:ord x b=n.firstDenominator-n.crossPolynomial:=by
   dsimp only[b,uuL]
   rw[map_div₀,ord_div x (extN5 A.layer.den_ne) nc];rfl
 have xx:2*n.crossPolynomial≤t+i:=by
   have lo: -i≤n.firstCoefficient:=pr.uiX
   have de:n.terminalDenominator=n.secondCoefficient+n.crossPolynomial:=pr.D_eq
   have se:n.firstCoefficient=2*n.secondCoefficient+n.finalSource:=pr.second_factor
   dsimp only[t];clear * - lo de se;omega
 refine ⟨n.crossPolynomial,n.initialSource,xn,xx,by clear * - ys;omega,by clear * - ys;omega,?_,?_,?_,?_⟩
 · change ord x (∂ b)%2=0
   have rn:rationalOdd b≠0:=by intro h;apply db;rw[rationalDerivative,h,zero_pow (by decide)]
   rw[rationalDerivative,ord_pow x rn,Nat.cast_ofNat]
   omega
 · have lo:=ugV x bn db
   rw[bo] at lo
   have nn:0≤n.firstDenominator:=pr.first_denominator_nonneg
   change _≤ord x (∂ b)
   clear * - lo nn;omega
 · intro xp xl odd
   have den:n.firstDenominator=0:=uCD1 data x pr xp xl
   rw[den] at bo
   have bo':ord x b%2=1:=by clear * - bo odd;omega
   change ord x (∂ b)=_
   rw[(uq2 x bn bo').2,bo,zero_sub]
 · have gn:G≠0:=extN5 data.secondG_ne
   have tri:=uCD7 x (mul_ne_zero gn db) dh df sum
   have go:ord x G=g:=rfl
   rw[ord_mul x gn db,go,add_comm g,ds,←lu] at tri
   exact tri
end
end ProximityPrize.SubmissionBinaryLower.T60
end
section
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
/-- Order of the derivative of the first numerator times its denominator. -/
noncomputable def ur9 (A:NativeAlphaData s p q R T):EL:=
 ∂ (ext (planeMap A.G)*ext (planeMap A.layer.den))

private theorem uAFA (x:L) {v:EL} (vn:v≠0) (dv:∂ v=0):ord x v%2=0:=by
 by_contra n
 exact (uq2 x vn (by omega)).1 dv

private theorem uCDc (A:NativeAlphaData s p q R T) (x:L):
 0<ord x (ext (planeMap A.G)) → ord x (ext (planeMap A.layer.den))=0:=by
  intro ha
  let jK:=algebraMap K L
  have cp:IsCoprime A.G A.layer.den:=by
   obtain ⟨u,v,h⟩:=A.layer.coprime
   let iv:=C A.gamma⁻¹
   have unit:iv*C A.gamma=1:=by rw[show iv=C A.gamma⁻¹ from rfl,←C_mul,inv_mul_cancel₀ A.gamma_ne,map_one]
   refine ⟨u*iv,v-u*iv*A.nu,?_⟩
   unfold NativeAlphaData.G alphaG
   calc
    _=u*(iv*C A.gamma)*A.layer.num+v*A.layer.den:=by ring
    _=_:=by rw[unit,mul_one,h]
  rw[ucj] at ha ⊢
  have gm:(A.G.map jK).eval x=0:=by
   by_contra nx
   rw[rootMultiplicity_eq_zero nx,Nat.cast_zero] at ha
   exact lt_irrefl _ ha
  have dm:(A.layer.den.map jK).eval x≠0:=by
   intro en
   obtain ⟨u,v,h⟩:=cp.map (Polynomial.mapRingHom jK)
   have H:=congrArg (eval x) h
   change (u*A.G.map jK+v*A.layer.den.map jK).eval x=(1:L[X]).eval x at H
   simp only[eval_add,eval_mul,eval_one,gm,en,mul_zero,add_zero] at H
   exact zero_ne_one H
  rw[rootMultiplicity_eq_zero dm,Nat.cast_zero]

theorem uAnT (data:A.TerminalData B r) (J e:K[X])
 (gPow:A.secondG B=J^(2^5)) (dPow:B.den=e^(2^5)):
 ∂ (ext (A.terminalCross B)*ext (planeMap A.layer.den))=ext (planeMap B.den)*ur9 A:=by
 have dg:∂ (ext (planeMap (A.secondG B)))=0:=by
  rw[gPow,show (2:ℕ)^5=16*2 by decide,pow_mul,map_pow,map_pow,uhJ]
 have dd:∂ (ext (planeMap B.den))=0:=by
  rw[dPow,show (2:ℕ)^5=16*2 by decide,pow_mul,map_pow,map_pow,uhJ]
 have eq:ext (A.terminalCross B)*ext (planeMap A.layer.den)=
   ext (planeMap B.den)*(ext (planeMap A.G)*ext (planeMap A.layer.den))+
    ext (planeMap (A.secondG B))*(ext (planeMap A.layer.den))^2:=by
  rw[data.cross_eq,map_add,map_mul,map_mul];ring
 rw[eq,ufR,ugO,dd,zero_mul,zero_add,
  ugO (ext (planeMap (A.secondG B))),dg,uhJ,zero_mul,mul_zero,
  zero_add,add_zero]
 rfl

theorem uD1L (data:A.TerminalData B r) (J e:K[X])
 (gPow:A.secondG B=J^(2^5)) (dPow:B.den=e^(2^5)) (dr:∂ (rho data)=0):
 ∂ (ext (rhoErrorA data))=ext (planeMap (A.secondG B))*
    (ext (planeMap B.den)*ur9 A)/(ext (A.terminalCross B))^2:=by
 have dg:∂ (ext (planeMap (A.secondG B)))=0:=by
  rw[gPow,show (2:ℕ)^5=16*2 by decide,pow_mul,map_pow,map_pow,uhJ]
 have eq:=congrArg rationalDerivative (uwA data)
 rw[ufR,dr,←map_one (algebraMap L[X] EL),ufU,derivative_one,
    map_zero,zero_add,ufR] at eq
 have val:∂ (ext (rhoErrorA data))=∂ (ext (rhoErrorB A B)):=
   (eq_neg_of_add_eq_zero_left eq.symm).trans (CharTwo.neg_eq _)
 rw[val,rhoErrorB,map_div₀,map_mul,uv7 _ _ (extend_ne data.terminalCross_ne),
    ugO,dg,zero_mul,zero_add,←uAnT data J e gPow dPow,ugO]
 ring

theorem uD1J (data:A.TerminalData B r) (qn:q≠0) (J e:K[X])
 (gPow:A.secondG B=J^(2^5)) (dPow:B.den=e^(2^5)) (dr:∂ (rho data)=0) (x:L)
 {kind:TerminalSiteKind} {m:ℤ} (pr:TerminalPointRows kind (data.pointNumbers x m)):
 let n:=data.pointNumbers x m
 let a:=n.leading
 let w:=n.secondNumerator-n.firstDirection
 let t:=2*n.terminalDenominator+n.finalSource
 let C₀:=n.crossPolynomial
 let g:=n.secondNumerator
 let wt:=ord x (ur9 A)
 (ur9 A=0 → (a-w-t)%2=0 ∧ (t-n.firstCoefficient)%4=0) ∧
 (ur9 A≠0 → 0≤wt ∧ wt%2=0 ∧ a+g-w-n.firstCoefficient≤wt+1 ∧ (0<g→C₀-C₀%2≤wt)):=by
 intro n a w t C₀ g wt
 have dd:∂ (ext (planeMap B.den))=0:=by
  rw[dPow,show (2:ℕ)^5=16*2 by decide,pow_mul,map_pow,map_pow,uhJ]
 have hn:=u39 data
 have dn:=extN5 B.den_ne
 have cn:=extend_ne data.terminalCross_ne
 have gn:=extN5 data.secondG_ne
 have dn1:=extN5 A.layer.den_ne
 have dz:n.secondDenominator%2=0:=uAFA x dn dd
 have oa:ord x (ext (rhoErrorA data))=n.secondDenominator+a+2*g-w-t:=by
  have o:ord x (ext (rhoErrorA data))=n.secondDenominator+a+2*(g-3*n.terminalDenominator)+
    n.resultantDirection-2*n.terminalVOrder-n.finalSource:=(u2r data x).1
  have vv:n.terminalVOrder=n.determinantRoot-2*n.terminalDenominator:=pr.V_eq
  have ss:n.resultantDirection=n.determinant+n.firstDirection-g:=pr.S_eq
  have de:n.determinant=2*n.determinantRoot:=pr.det_eq
  dsimp only[t,w]
  change n.resultantDirection=n.determinant+n.firstDirection-n.secondNumerator at ss
  dsimp only[g] at *
  clear * - o vv ss de
  omega
 have prod:=uAnT data J e gPow dPow
 have rel:=uD1L data J e gPow dPow dr
 have tf:t=n.firstCoefficient+2*C₀:=by
  have sf:n.firstCoefficient=2*n.secondCoefficient+n.finalSource:=pr.second_factor
  have de:n.terminalDenominator=n.secondCoefficient+C₀:=pr.D_eq
  unfold t;omega
 have fd:0≤n.firstDenominator:=pr.first_denominator_nonneg
 constructor
 ·intro z
  rw[z,mul_zero] at prod
  rw[z,mul_zero,mul_zero,zero_div] at rel
  have lead:=uAFA x hn rel
  have c:=uAFA x (mul_ne_zero cn dn1) prod
  rw[ord_mul x cn dn1] at c
  change (C₀+n.firstDenominator)%2=0 at c
  have di:n.firstDenominator%2=0:=by
   have ge:planeMap q=A.layer.next*(planeMap A.G)^2:=A.layer.wronskian
   have gn1:planeMap A.G≠0:=fun nz=>plane_ne qn (by rw[ge,nz,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
   have f:=uAFA x (mul_ne_zero (extend_ne gn1) dn1) z
   rw[ord_mul x (extend_ne gn1) dn1] at f
   change (n.firstNumerator+n.firstDenominator)%2=0 at f
   have fc:0<n.firstNumerator→n.firstDenominator=0:=uCDc A x
   have nn:0≤n.firstNumerator:=pr.first_numerator_nonneg
   clear * - fc nn f
   omega
  clear * - di c dz lead oa tf
  omega
 intro nz
 have even:wt%2=0:=uAFA x nz (uhJ _)
 have nn:0≤wt:=by
  unfold wt ur9
  rw[←map_mul,←map_mul,uh8,ufU,ucj]
  exact Int.natCast_nonneg _
 refine ⟨nn,even,?_,?_⟩
 ·have nd:∂ (ext (rhoErrorA data))≠0:=by
   rw[rel];exact div_ne_zero (mul_ne_zero gn (mul_ne_zero dn nz)) (pow_ne_zero 2 cn)
  have h:=ugV x hn nd
  rw[rel,ord_div x (mul_ne_zero gn (mul_ne_zero dn nz)) (pow_ne_zero 2 cn),
    ord_mul x gn (mul_ne_zero dn nz),ord_mul x dn nz,ord_pow x cn,oa] at h
  change n.secondDenominator+a+2*g-w-t-(n.secondDenominator+a+2*g-w-t)%2≤
    g+(n.secondDenominator+wt)-(↑(2:ℕ):ℤ)*C₀ at h
  clear * - tf h
  omega
 intro pos
 have nd:∂ (ext (A.terminalCross B)*ext (planeMap A.layer.den))≠0:=by
  rw[prod];exact mul_ne_zero dn nz
 have h:=ugV x (mul_ne_zero cn dn1) nd
 rw[prod,ord_mul x cn dn1,ord_mul x dn nz] at h
 change C₀+n.firstDenominator-(C₀+n.firstDenominator)%2≤n.secondDenominator+wt at h
 have cop:g=0∨n.secondDenominator=0:=pr.coprime_second
 clear * - pos cop h fd even
 omega
theorem uD1M (data:A.TerminalData B r) (input:NativeInputs A r) (J e:K[X])
 (gPow:A.secondG B=J^(2^5)) (dPow:B.den=e^(2^5))
 (sites:Finset L) (cover:terminalSupport (ur9 A)⊆sites) (nz:ur9 A≠0):
 2*(∑x∈sites,ord x (ur9 A))≤
   spatialDegree A.P-spatialDegree B.next+2*(A.layer.den.natDegree:ℤ)-2*B.den.natDegree-2:=by
 rw[ucW _ _ cover]
 have prod:=uAnT data J e gPow dPow
 have cn:=data.terminalCross_ne
 have dn:=plane_ne A.layer.den_ne
 have en:=plane_ne B.den_ne
 have nzd:∂ (ext (A.terminalCross B)*ext (planeMap A.layer.den))≠0:=by
  rw[prod]
  exact mul_ne_zero (extend_ne en) nz
 have b:=ujh _ nzd
 rw[prod,uc8 (extend_ne en) nz,uec _ _ en,
   uc8 (extend_ne cn) (extend_ne dn),uec _ _ cn,
   uec _ _ dn,spatialDegree_algebraMap,spatialDegree_algebraMap] at b
 have d:= (utx data input.bn input.qn input.q2 input.width).2.2.2.2
 rw[uec _ _ data.den_ne,NativeAlphaData.terminalD,uc8 B.next_ne cn] at d
 omega

end
structure PointEven74 (i b v k r e w a c j G f:ℤ):Prop where
 base:0≤ i∧0≤b∧b≤ i∧0≤v∧v+i≤1∧ -i≤k∧0≤r∧0≤e∧e≤1∧0≤a∧2*w-r-6*i≤4*k∧4*v-3*i+b≤2*k-w
 three:v=0 ∨ (v=1 ∧ a=1∧w+4≤2*k∧1≤r)
 ords:0≤G ∧ G%32=0 ∧ c=G-32*((G/32)%2) ∧ (k-r+w)%16=0
 fst: -i≤f ∧ f≤r ∧ a-i-1≤2*f ∧ f%2=e ∧ (r-f)%2=0
 branches:(G=0 ∧ j=0 ∧ 2*w-2*i≤a ∧ (i=0 ∨ e=0) ∧ w≤r+i ∧ (e=0 ∨ w<r) ∧ (0≤w ∨ -w≤k) ∧
   (v=0 ∨ (e=0 ∧ 2≤r ∧ w≤0 ∧ (0≤w ∨ 1-w≤k)))) ∨
   (32≤G ∧ j=e ∧ i+v≤e ∧ (w≤r+i ∨ (r+i<w ∧ w=2*G+a-r ∧ w≤2*r+i-4*v ∧ 5*w≤4*G+4*r-2*e+5*i+2)))

end ProximityPrize.SubmissionBinaryLower.T60
end
section
open ProximityPrize.SubmissionBinaryLower.CutSumF
private abbrev _cq4b5_0:_F:=(_p (_s (_n (-1)) (_a (_a (_s (_s (_a (_s (_s (_s (_a (_m 2098 _v8) (_m 1902 _v1)) (_m 4000 _v5)) (_m 926 _v0)) (_m 1123 _v7)) (_m 6344 _v3)) (_m 1384 _v9)) (_m 4680 _v2)) (_m 538 (_m 2 _v10))) (_m 1560 _v4))))
private abbrev _cq4b5_1:_F:=(_p (_s (_s _v1 _v5) (_m 2 _v6)))
private abbrev _cq4b5_2:_F:=(_p (_g (_s (_s _v1 _v5) (_m 2 _v6))))
private abbrev _cq4b5_3:_F:=(_p (_s (_s (_n 1) _v3) _v2))
private abbrev _cq4b5_4:_F:=(_p (_s (_a (_s (_s (_m 2 _v8) _v0) (_m 4 _v2)) (_m 3 _v3)) _v9))
private abbrev _cq4b5_5:_F:=(_p (_g (_s _v7 (_m 8 _v12))))
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 9000000
set_option maxRecDepth 7000
variable {i b v k r e w g a z u n D y c H E : ℤ} {j:ℕ}
theorem uCHJ (spill:2*w≤r+2*i ∨ w+e≤r+g+i) (mid:Middle69 i v k r e w g a)
 (ft:Frame 3 1 i b v k r e w g a z u n D) (hp:HPass g u n y)
 (adj:g=0 → u%4=3 → -1≤y) :
  0≤2098*k+1902*r-4000*e-926*w-1123*g+6344*i-1384*b-4680*v+538*(2*D)+1560*y:=by
 obtain ⟨st,an,zn,gd0,zd4,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 obtain ⟨ms,mtr,mz,ml⟩:=mid
 obtain ⟨hl,h0z,hu1,hs,hnu⟩:=hp
 norm_num at ord cs gd0 zd4
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have mt:=mtr g0
  have avoid:¬(r=1 ∧ w=1):=fun p=>mz g0 p.1 p.2
  have hu0:=h0z g0
  have hu3:=adj g0
  have h0: 0≤ i:=by clear * - ii;omega
  have h1: 0≤ i-b:=by clear * - bi;omega
  have h2: 0≤ b:=by clear * - bn;omega
  have h3: 0≤ v:=by clear * - vn;omega
  have h4: 0≤ 1-i-v:=by clear * - iv;omega
  have h6: 0≤ 1-e:=by clear * - eu;omega
  have h7: 0≤ r:=by clear * - rn;omega
  have h8: 0≤ k+i:=by clear * - ki;omega
  have h9: 0≤ 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h10: 0≤ a:=by clear * - an;omega
  have h11: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)):=by clear * - er;omega
  have h12: 0≤ 2*(u-z/2)-k+r-w ∧ 0≤ -(2*(u-z/2)-k+r-w):=by clear * - ord zd4;omega
  have h15: 0≤ D+1:=by clear * - lo;omega
  have h16: 0≤ g ∧ 0≤ -(g):=by clear * - g0;omega
  have h17: 0≤ r+i-w:=by clear * - wi;omega
  have h18: 0≤ w ∨ 0≤ k+w:=by clear * - zero;omega
  have h19: 0≤ -v ∨ 0≤ r-2 ∧ 0≤ -w:=by clear * - z3 iv ii;omega
  have h21: 0≤ 2*D+k-r+w ∨ 0≤ 2*D-k+r-w:=by clear * - zl;omega
  have h22: 0≤ -v ∨ 0≤ k-1+2*w ∧ 0≤ 1-2*w-k ∨ 0≤ 2*k-2-r+2*w:=by clear * - mt iv ii;omega
  have h23: 0≤ -r ∨ 0≤ r-2 ∨ 0≤ -w ∨ 0≤ w-2:=by clear * - avoid;omega
  have h24: 0≤ k-a-2*g+2*w ∨ 0≤ 2*k-r+2*w:=by clear * - ms;omega
  have h27: 0≤ y+2:=by clear * - hl;omega
  have h28: 0≤ (u-z/2)-4*((u-z/2)/4) ∧ 0≤ 3-(u-z/2)+4*((u-z/2)/4):=by clear * - ii;omega
  have h30: 0≤ (u-z/2)-4*((u-z/2)/4)-1 ∨ 0≤ y:=by clear * - hu0 zd4;omega
  have h31: 0≤ r+2*i-2*w ∨ 0≤ r+i-w-e:=by clear * - spill g0;omega
  have h32: 0≤ 4*((u-z/2)/4)-(u-z/2)+2 ∨ 0≤ y+1:=by clear * - hu3 zd4;omega
  have h33: 0≤ k-r+w-1 ∨ 0≤ -1-k+r-w ∨ 0≤ y:=by clear * - hu0 zd4 ord;omega
  by_contra! bad64
  have bad: 0≤ -1-(2098*k+1902*r-4000*e-926*w-1123*g+6344*i-1384*b-4680*v+538*(2*D)+1560*y):=by clear * - bad64;omega
  exact _go 20 (_B 8 (_B 4 (_B 2 (_B 1 (_L w) (_L r)) (_B 3 (_L v) (_L i))) (_B 6 (_B 5 (_L y) (_L e)) (_B 7 (_L ((r-e)/2)) (_L g)))) (_B 12 (_B 10 (_B 9 (_L k) (_L b)) (_B 11 (_L D) (_L a))) (_B 14 (_B 13 (_L (0:ℤ)) (_L u)) (_B 15 (_L (z/2)) (_L ((u-z/2)/4)))))) (_B 20 (_B 10 (_B 5 (_B 2 (_B 1 (_L _cq4b5_0) (_L (_p _v3))) (_B 3 (_L (_p (_s _v3 _v9))) (_B 4 (_L (_p _v11)) (_L _cq4b5_1)))) (_B 7 (_B 6 (_L _cq4b5_2) (_L (_p (_s (_a (_s (_m 2 (_s _v13 _v14)) _v8) _v1) _v0)))) (_B 8 (_L (_p (_g (_s (_a (_s (_m 2 (_s _v13 _v14)) _v8) _v1) _v0)))) (_B 9 (_L (_p (_a _v10 (_n 1)))) (_L (_p _v7)))))) (_B 15 (_B 12 (_B 11 (_L (_p (_g _v7))) (_L (_p (_s (_a _v1 _v3) _v0)))) (_B 13 (_L (_al (_p _v0) (_p (_a _v8 _v0)))) (_B 14 (_L (_al (_p (_g _v2)) (_bo (_p (_s _v1 (_n 2))) (_p (_g _v0))))) (_L (_p _v9))))) (_B 17 (_B 16 (_L (_al (_p (_a (_s (_a (_m 2 _v10) _v8) _v1) _v0)) (_p (_s (_a (_s (_m 2 _v10) _v8) _v1) _v0)))) (_L (_al (_p (_g _v2)) (_al (_bo (_p (_a (_s _v8 (_n 1)) (_m 2 _v0))) (_p (_s (_s (_n 1) (_m 2 _v0)) _v8))) (_p (_a (_s (_s (_m 2 _v8) (_n 2)) _v1) (_m 2 _v0))))))) (_B 18 (_L (_al (_p (_g _v1)) (_al (_p (_s _v1 (_n 2))) (_al (_p (_g _v0)) (_p (_s _v0 (_n 2))))))) (_B 19 (_L (_al (_p (_a (_s (_s _v8 _v11) (_m 2 _v7)) (_m 2 _v0))) (_p (_a (_s (_m 2 _v8) _v1) (_m 2 _v0))))) (_L (_p (_a _v4 (_n 2))))))))) (_B 30 (_B 25 (_B 22 (_B 21 (_L (_p (_s (_s _v13 _v14) (_m 4 _v15)))) (_L (_p (_a (_s (_n 3) (_s _v13 _v14)) (_m 4 _v15))))) (_B 23 (_L (_p _v2)) (_B 24 (_L (_al (_p (_s (_s (_s _v13 _v14) (_m 4 _v15)) (_n 1))) (_p _v4))) (_L (_al (_p (_s (_a _v1 (_m 2 _v3)) (_m 2 _v0))) (_p (_s (_s (_a _v1 _v3) _v0) _v5))))))) (_B 27 (_B 26 (_L (_al (_p (_a (_s (_m 4 _v15) (_s _v13 _v14)) (_n 2))) (_p (_a _v4 (_n 1))))) (_L (_al (_p (_s (_a (_s _v8 _v1) _v0) (_n 1))) (_al (_p (_s (_a (_s (_n (-1)) _v8) _v1) _v0)) (_p _v4))))) (_B 28 (_L _cq4b5_3) (_B 29 (_L (_p (_s (_n 1) _v5))) (_L (_p _v1)))))) (_B 35 (_B 32 (_B 31 (_L (_p (_a _v8 _v3))) (_L _cq4b5_4)) (_B 33 (_L _0) (_B 34 (_L _0) (_L _0)))) (_B 37 (_B 36 (_L _0) (_L _0)) (_B 38 (_L _0) (_B 39 (_L _0) (_L _0))))))) (_C 6 (-1) (_V 4 0x220011d011c0105) (_C 1 0 (_J 23 (_C 15 (-1) (_J 12 (_V 8 0x8220121011e011b01160215010c0106) (_V 5 0x82201210215010c0106)) (_J 13 (_V 14 0x106402a20bd00a847d002a010640a5c186029312480a342f4028b04630a2810d028808320a1c3e8028405680a081e402810100) (_Z 13 33))) (_J 15 (_J 13 (_V 12 0x23102a11f400a800c3029f06180a5c086828f06180a340ab028b04630a283e80284025c0a082a702810100) (_Z 13 33)) (_J 13 (_V 12 0x29302a11f400a80061029f07440a781860297021a0a3c30e028d04630a283e8028403e40a0824502810100) (_Z 13 33)))) (_E (_s _v13 _v14) (-1) (_J 12 (_C 15 (-1) (_J 13 (_J 18 (_C 1 1 (_V 9 0x2240422011e011b01160112020902060103) (_C 6 0 (_V 4 0x2250124011c0105) (_J 25 (_C 6 1 (_V 15 0xc1300a8c85c02a605680a7c224029e20580a70c13029903580a5818602930cf80a48563428904340a20609828610b80a1433e02830100) (_V 12 0xedc0a98106429f08320a70186029301e40a35ec30118c28a04340a201db8284014f0a082cb82810100)) (_E (_s _v13 _v14) (-2) (_V 13 0x1db80a98249029f08950a787d0029c0c300a64118c29207fe0a3021a02880edc0a18118c28301ac0a082f8c2810200) (_C 8 0 (_V 13 0x48700a949ba02a71bdc0a98632029f0aa80a7049202992c480a58224028e0d290a2832702880dee0a1c90e02840300) (_V 13 0x7a00a941cf02a20bd00a9c2f4029c06180a64492028d04630a2810d0288039e0a180f4028405680a084d802810100)))))) (_J 25 (_V 13 0x79700a8c0fc029f0fa00a70797029906180a4c1f0029202880a34118c28a04340a203cb828601780a082e002810100) (_V 12 0x79702a203f00a7c3e8029c06180a641f0029202880a34118c28a04340a203cb828601780a082e002810100))) (_C 6 0 (_V 4 0x225011c010d0105) (_J 25 (_C 6 1 (_V 14 0x7800a9965c02a304920a7c28f029e13600a70597029906180a4c308828c04630a2810d02880b2e0a180f00285d6020100) (_V 14 0x33e02a607900a8c124829f09240a70079029906180a4c079828c04630a2810d0288f206067c0a13580828f02810100)) (_E (_s _v13 _v14) (-2) (_V 12 0xedc0a98124829f067c0a783e8029c06180a64218828c04630a2810d0288076e0a1b58080f002810100) (_C 2 0 (_V 12 0x41902a61f400a9449202a706180a642f402a404630a2810d028808320a1c3e8028405680a084d802810100) (_V 12 0x3b702a20cf80a9c1f4029f0fa00a70186029902680a382e8028c04630a2810d0288076e0a1805602810100)))))) (_V 3 0x42301220114)) (_C 15 (-1) (_C 6 0 (_V 6 0x2240222011c010c01060105) (_C 2 0 (_J 25 (_C 6 1 (_V 7 0x2260823011c0219010c01060105) (_V 12 0xedc0a980a202a503f00a7c20c829c06180a4d4830118c28a04340a201db828401780a082e002810100)) (_E (_s _v13 _v14) (-2) (_V 12 0x3b702a602880a940fc029f0fa00a70186029907c00a30118c28a04340a201db828601780a082e002810100) (_C 8 0 (_V 13 0x1bdc0a9921c02a426e80a9c632029f0aa80a7049202992c480a58224028e0d290a2832702880dee0a1c90e02840300) (_V 13 0x12480a941e802a4073c0a882f402a70bd00a70186029904630a2810d0288039e0a180f4028405680a084d802810100)))) (_J 16 (_Z 16 37) (_J 16 (_C 0 (-1) (_V 12 0x6dc02a70edc0a883e8029c12480a6c18602930fa00a40118c28a04340a201db828605680a0896a02810100) (_V 6 0x5270725011f031b0226010e)) (_V 12 0x79702a203f00a7c3e8029c02880a6c186029307c00a40118c28a04340a203cb828601780a0838202810100))))) (_V 3 0x42301220114))) (_J 13 (_J 24 (_C 3 0 (_C 8 0 (_V 6 0x22402230422012101180207) (_J 17 (_Z 17 33) (_J 17 (_C 6 0 (_V 4 0x225011c01110105) (_J 15 (_V 13 0x13700a9430c02a205e80a7017a029806180a4c086828f12480a34118c28a06180a1c26e028405680a081e402810100) (_V 13 0x13700a9452602a205e80a7017a029806180a4c086828f12480a34118c28a0a4c0a1c26e028405680a081e402810100))) (_J 17 (_J 23 (_C 15 (-1) (_V 3 0x42501220115) (_V 13 0x41900a943e802a10fa00a70419029706180a4c2f4029112480a34118c28a04340a2020c828705680a084d802810100)) (_J 15 (_V 11 0x6180a9026202a10fa00a70186029705b80a44086828f12480a34118c28a05680a084d802810100) (_V 11 0xa4c0a9015502a10fa00a70186029701840a44086828f12480a34118c28a05680a084d802810100))) (_V 12 0x2f802a310640a883e8029c0fa00a60186029313700a44492028d04630a2810d028808320a1c15a02820100))))) (_C 8 (-1) (_V 7 0x22404220121021b011802160207) (_J 23 (_C 15 (-1) (_V 3 0x42501220115) (_V 13 0x41900a941e402a309b80a843e8029c05e80a60419029706180a4c492028d04630a2810d028808320a1c15a02820100)) (_V 11 0x8320a903f082a3059f0a843e8029c01cf0a60186029712480a34118c28a04340a2015a02820100)))) (_J 26 (_E (_s _v13 _v14) 0 (_V 3 0x223011a0106) (_V 12 0x41902a303d00a840f4029c0bd00a60186029312480a34118c28a04340a2020c828705680a081e402810100)) (_J 26 (_V 3 0x222011a0107) (_J 15 (_V 12 0x30c02a203d00a840f4029c06180a682f40298021a0a3c492028d04630a28186028705680a081e402810100) (_V 12 0x52602a203d00a840f4029c06180a682f40298021a0a3c492028d04630a28293028705680a081e402810100))))) (_C 6 0 (_V 4 0x224011c010d0105) (_J 15 (_V 12 0x7d002a40c300a88492029b06180a4c086828f0bd00a8c118c28a06180a1c3e8028405680a0896a02810100) (_V 12 0x7d002a414980a88492029b06180a4c086828f0bd00a8c118c28a0a4c0a1c3e8028405680a0896a02810100))))))) 32 ⟨⟨⟨⟨⟨bad,h0⟩,⟨h1,⟨h10,h11.1⟩⟩⟩,⟨⟨h11.2,h12.1⟩,⟨h12.2,⟨h15,h16.1⟩⟩⟩⟩,⟨⟨⟨h16.2,h17⟩,⟨h18,⟨h19,h2⟩⟩⟩,⟨⟨h21,h22⟩,⟨h23,⟨h24,h27⟩⟩⟩⟩⟩,⟨⟨⟨⟨h28.1,h28.2⟩,⟨h3,⟨h30,h31⟩⟩⟩,⟨⟨h32,h33⟩,⟨h4,⟨h6,h7⟩⟩⟩⟩,⟨⟨⟨h8,h9⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0: 0≤ i:=by clear * - ii;omega
  have h1: 0≤ i-b:=by clear * - bi;omega
  have h4: 0≤ 1-i-v:=by clear * - iv;omega
  have h6: 0≤ 1-e:=by clear * - eu;omega
  have h8: 0≤ k+i:=by clear * - ki;omega
  have h9: 0≤ 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h11: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)):=by clear * - er;omega
  have h15: 0≤ D+1:=by clear * - lo;omega
  have h16: 0≤ g-8:=by clear * - ge gd0;omega
  have h17: 0≤ g-8*(g/8) ∧ 0≤ -(g-8*(g/8)):=by clear * - gd0;omega
  have h20: 0≤ r-g:=by clear * - gr;omega
  have h21: 0≤ w+r-2*g ∨ 0≤ r+i-2*g:=by clear * - far;omega
  have h28: 0≤ y+2:=by clear * - hl;omega
  by_contra! bad64
  have bad: 0≤ -1-(2098*k+1902*r-4000*e-926*w-1123*g+6344*i-1384*b-4680*v+538*(2*D)+1560*y):=by clear * - bad64;omega
  exact _go 18 (_B 6 (_B 3 (_B 1 (_L w) (_B 2 (_L r) (_L v))) (_B 4 (_L i) (_B 5 (_L y) (_L e)))) (_B 9 (_B 7 (_L ((r-e)/2)) (_B 8 (_L g) (_L k))) (_B 11 (_B 10 (_L b) (_L D)) (_B 12 (_L (0:ℤ)) (_L (g/8)))))) (_B 9 (_B 4 (_B 2 (_B 1 (_L _cq4b5_0) (_L (_p _v3))) (_B 3 (_L (_p (_s _v3 _v9))) (_L _cq4b5_1))) (_B 6 (_B 5 (_L _cq4b5_2) (_L (_p (_a _v10 (_n 1))))) (_B 7 (_L (_p (_s _v7 (_n 8)))) (_B 8 (_L (_p (_s _v7 (_m 8 _v12)))) (_L _cq4b5_5))))) (_B 13 (_B 11 (_B 10 (_L (_p (_s _v1 _v7))) (_L (_al (_p (_s (_a _v0 _v1) (_m 2 _v7))) (_p (_s (_a _v1 _v3) (_m 2 _v7)))))) (_B 12 (_L (_p (_a _v4 (_n 2)))) (_L _cq4b5_3))) (_B 15 (_B 14 (_L (_p (_s (_n 1) _v5))) (_L (_p (_a _v8 _v3)))) (_B 16 (_L _cq4b5_4) (_B 17 (_L _0) (_L _0)))))) (_J 10 (_C 6 3 (_V 5 0x210010d010901060104) (_C 12 1 (_V 13 0x6da02910de60a40106428f08ad0a34079028c06180a2dec280db428804340a141bcc283014f0a0834482810100) (_V 12 0x1c300a44106428f0fa00a34079028c06180a2dec281bcc28903860a1c10d0285014f0a0834482810100))) (_V 11 0xe7828ff60e0fa00a340f4028c06180a2c1db828a0a790a1810d028501ca0a081e402810100)) 16 ⟨⟨⟨⟨bad,h0⟩,⟨h1,h11.1⟩⟩,⟨⟨h11.2,h15⟩,⟨h16,⟨h17.1,h17.2⟩⟩⟩⟩,⟨⟨⟨h20,h21⟩,⟨h28,h4⟩⟩,⟨⟨h6,h8⟩,⟨h9,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have near:=hnu un np
  have h0: 0≤ i:=by clear * - ii;omega
  have h1: 0≤ i-b:=by clear * - bi;omega
  have h2: 0≤ b:=by clear * - bn;omega
  have h3: 0≤ v:=by clear * - vn;omega
  have h4: 0≤ 1-i-v:=by clear * - iv;omega
  have h6: 0≤ 1-e:=by clear * - eu;omega
  have h7: 0≤ r:=by clear * - rn;omega
  have h8: 0≤ k+i:=by clear * - ki;omega
  have h9: 0≤ 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h10: 0≤ a:=by clear * - an;omega
  have h11: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)):=by clear * - er;omega
  have h16: 0≤ g-8:=by clear * - ge gd0;omega
  have h17: 0≤ g-8*(g/8) ∧ 0≤ -(g-8*(g/8)):=by clear * - gd0;omega
  have h19: 0≤ e-v:=by clear * - ve iv ii en;omega
  have h20: 0≤ k-r+w ∧ 0≤ -(k-r+w):=by clear * - kn;omega
  have h23: 0≤ -v ∨ 0≤ r-2:=by clear * - vr iv ii;omega
  have h24: 0≤ 2*n-a-2*g+w+r ∨ 0≤ 4*n-2*g+r+i:=by clear * - nv0;omega
  have h25: 0≤ r+i-g+2*D:=by clear * - lg;omega
  have h34: 0≤ y-n+2:=by clear * - near;omega
  have h35: 0≤ 3-n ∨ 0≤ y-3:=by clear * - near;omega
  by_contra! bad64
  have bad: 0≤ -1-(2098*k+1902*r-4000*e-926*w-1123*g+6344*i-1384*b-4680*v+538*(2*D)+1560*y):=by clear * - bad64;omega
  exact _go 19 (_B 8 (_B 4 (_B 2 (_B 1 (_L w) (_L r)) (_B 3 (_L v) (_L i))) (_B 6 (_B 5 (_L y) (_L e)) (_B 7 (_L ((r-e)/2)) (_L g)))) (_B 12 (_B 10 (_B 9 (_L k) (_L b)) (_B 11 (_L D) (_L a))) (_B 14 (_B 13 (_L (g/8)) (_L (0:ℤ))) (_B 15 (_L (0:ℤ)) (_B 16 (_L (0:ℤ)) (_L n)))))) (_B 17 (_B 8 (_B 4 (_B 2 (_B 1 (_L _cq4b5_0) (_L (_p _v3))) (_B 3 (_L (_p (_s _v3 _v9))) (_L (_p _v11)))) (_B 6 (_B 5 (_L _cq4b5_1) (_L _cq4b5_2)) (_B 7 (_L (_p (_s _v7 (_n 8)))) (_L (_p (_s _v7 (_m 8 _v12))))))) (_B 12 (_B 10 (_B 9 (_L _cq4b5_5) (_L (_p (_s _v5 _v2)))) (_B 11 (_L (_p _v9)) (_L (_p (_a (_s _v8 _v1) _v0))))) (_B 14 (_B 13 (_L (_p (_g (_a (_s _v8 _v1) _v0)))) (_L (_al (_p (_g _v2)) (_p (_s _v1 (_n 2)))))) (_B 15 (_L (_al (_p (_a (_a (_s (_s (_m 2 _v16) _v11) (_m 2 _v7)) _v0) _v1)) (_p (_a (_a (_s (_m 4 _v16) (_m 2 _v7)) _v1) _v3)))) (_B 16 (_L (_p (_a (_s (_a _v1 _v3) _v7) (_m 2 _v10)))) (_L (_p _v2))))))) (_B 25 (_B 21 (_B 19 (_B 18 (_L (_p (_a (_s _v4 _v16) (_n 2)))) (_L (_al (_p (_s (_n 3) _v16)) (_p (_s _v4 (_n 3)))))) (_B 20 (_L _cq4b5_3) (_L (_p (_s (_n 1) _v5))))) (_B 23 (_B 22 (_L (_p _v1)) (_L (_p (_a _v8 _v3)))) (_B 24 (_L _cq4b5_4) (_L _0)))) (_B 29 (_B 27 (_B 26 (_L _0) (_L _0)) (_B 28 (_L _0) (_L _0))) (_B 31 (_B 30 (_L _0) (_L _0)) (_B 32 (_L _0) (_B 33 (_L _0) (_L _0))))))) (_J 14 (_V 13 0x4920a5c049829630150fa00a501860291021a0a3c0c3028e02180a300f3c286030c0a0f58081bf02810100) (_J 18 (_C 8 0 (_V 12 0x4680a6015a02970fa00a52a04c598029206180a441000290021a0a3c1c7828e01ca0a2c2fcc2860100) (_C 3 0 (_C 6 1 (_V 7 0x21a011901140412010e02060105) (_C 10 1 (_V 12 0x8400a6c0fc02970fa00a500a2029306180a4418e828f01860a39482c138c28601780a0819202810100) (_C 7 8 (_C 16 2 (_V 12 0x18e80a7410d029b03f00a5c3e8029402880a4c186029107c00a39482c2c7428601780a0819202810100) (_V 13 0x186029d04630a7010d029b0f800a680fc029707e00a500a2029306180a45482c1f0028401780a0838202810100)) (_V 12 0xb1d0a7010d029b03f00a5c3e8029402880a4c63a029206180a441f0028e520b01780a0819202810100)))) (_V 12 0x21d80a642f402980fa00a504920293c01206180a44086828f01b60a380e7828c01230a1815a02820100))) (_C 6 (-1) (_V 4 0x218011501140105) (_J 13 (_C 1 0 (_C 12 1 (_V 13 0x492029a09fa0a647d0029803f00a5c1860292021a0a3c0a2028d520b02490a203e8028401780a0825982810100) (_V 14 0x186029a0b800a647d0029803f00a5c1860291021a0a3c061828e02880a35482f0c1c3e8028401780a081f802810100)) (_C 7 8 (_C 10 3 (_C 8 (-1) (_V 11 0x209a0a701b6c29a1bd00a645ab82972ee00a50492029223e00a40193828f0bd40a2c19d828a0300) (_C 6 0 (_V 12 0x2f4029c228c0a6c7c8029d1f300a50186029213600a3c492028d039e0a303bf42860f900a1415a02820100) (_V 12 0x2490a682d3029d03f00a5c27e829406180a48086828f02880a35482c169828401780a0825982810100))) (_C 8 0 (_C 3 0 (_V 7 0x31c0119031d01170410010b010a) (_V 11 0x10d029b04630a681f002990b800a740fc02970fa00a50186029202880a35482c05e02820100)) (_V 11 0xbd00a7010d029b04630a680f402990fa00a50186029212480a340e7828c05680a084d802810100))) (_C 12 1 (_V 3 0x81b011a0108) (_C 16 7 (_V 13 0x420029c48180a6c0fc02970fa00a501860291021a0a3c169828e02880a35482c240c28701780a080f002810100) (_C 10 7 (_C 8 (-1) (_V 7 0x119031e011703130710010b010a) (_C 3 0 (_C 6 0 (_V 8 0x81b0220011f021d0114010f01070105) (_C 12 2 (_V 14 0x6180a7049202a10b4c0a800fc029709fa0a501860291021a0a3c0a2028d520b02490a20169828401780a0825982810100) (_V 13 0x9c602a108400a740fc02970fa00a501860291063a0a3c061828e02880a35482c138c28701780a080f002810100))) (_V 12 0x6180a70375c29f0a170a78124829d93170fa00a50186029104630a3c3ff028d030b0a3013542820100))) (_C 8 (-1) (_V 7 0x119031e011703130710010b010a) (_C 3 0 (_C 8 0 (_V 7 0x1190320031f01170410010b010a) (_C 12 2 (_V 13 0x6180a700f4029923180a842f402a004340a743e8029406180a44492028d039e0a30118c28805680a084d802810100) (_V 13 0x301906180a842f402a00fa00a501860291021a0a3c061828e12480a340e7828cc30705680a083f002810100))) (_V 12 0xf31910830a7c2f4029e01860a743e8029406180a44055c28f01860a38492028d039e0a3015a02820100)))))))) (_C 6 0 (_V 4 0x2190114010d0105) (_C 10 2 (_V 11 0x2d3029a03f00a5c3e8029402880a4c186029207c00a3d482c0d7428601780a0819202810100) (_C 12 1 (_V 13 0x8c6029b04340a683e0029903f00a5c1f8029402880a4c1860292520b04630a201f0028401780a0838202810100) (_C 8 2 (_C 2 0 (_C 10 6 (_V 13 0x9c6029b08400a780a2029d03f00a5c3e8029406180a4418e828f01860a39482c138c28701780a080f002810100) (_C 16 7 (_V 13 0x163a029b18e80a7c10d029e02880a740fc02970fa00a50186029107c00a39482c2c7428701780a080f002810100) (_C 12 2 (_V 14 0xf800a648c602a006180a7c10d029e02880a740fc029707e00a501860291520b04630a201f0028401780a082e002810100) (_V 14 0x210029906180a800a2029d03f00a5c2e0029406180a44086828f01860a39482f0c1c108028401780a081f802810100)))) (_V 9 0x31c0219081d01170313010b010a01090104)) (_V 14 0xbd00a70186029b60190f700a50492029306180a44086828f01860a380e7828cc307300405680a0888202810100))))))))) 24 ⟨⟨⟨⟨⟨bad,h0⟩,⟨h1,h10⟩⟩,⟨⟨h11.1,h11.2⟩,⟨h16,h17.1⟩⟩⟩,⟨⟨⟨h17.2,h19⟩,⟨h2,h20.1⟩⟩,⟨⟨h20.2,h23⟩,⟨h24,⟨h25,h3⟩⟩⟩⟩⟩,⟨⟨⟨⟨h34,h35⟩,⟨h4,h6⟩⟩,⟨⟨h7,h8⟩,⟨h9,_r0⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have h0: 0≤ i:=by clear * - ii;omega
  have h1: 0≤ i-b:=by clear * - bi;omega
  have h2: 0≤ b:=by clear * - bn;omega
  have h3: 0≤ v:=by clear * - vn;omega
  have h4: 0≤ 1-i-v:=by clear * - iv;omega
  have h6: 0≤ 1-e:=by clear * - eu;omega
  have h9: 0≤ 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h10: 0≤ a:=by clear * - an;omega
  have h11: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)):=by clear * - er;omega
  have h12: 0≤ 2*u-z-k+r-w ∧ 0≤ -(2*u-z-k+r-w):=by clear * - ord zd4;omega
  have h13: 0≤ D+u-2*(u/2):=by clear * - lo;omega
  have h14: 0≤ u-2*(u/2) ∧ 0≤ 1-u+2*(u/2):=by clear * - ii;omega
  have h15: 0≤ D+1:=by clear * - lo;omega
  have h16: 0≤ g-8:=by clear * - ge gd0;omega
  have h17: 0≤ g-8*(g/8) ∧ 0≤ -(g-8*(g/8)):=by clear * - gd0;omega
  have h18: 0≤ z ∧ 0≤ -(z):=by clear * - zz;omega
  have h20: 0≤ w-2*g-a+r ∧ 0≤ -(w-2*g-a+r):=by clear * - wm;omega
  have h21: 0≤ 2*r+i-4*v-w:=by clear * - wv;omega
  have h22: 0≤ 4*g+4*r-2*e+5*i+2-5*w:=by clear * - wp;omega
  have h23: 0≤ -v ∨ 0≤ a-1 ∧ 0≤ 1-a:=by clear * - va iv ii;omega
  have h27: 0≤ y+2:=by clear * - hl;omega
  have h28: 0≤ u-4*(u/4) ∧ 0≤ 3-u+4*(u/4):=by clear * - ii;omega
  have h29: 0≤ u-4*(u/4)-1 ∨ 0≤ y+1:=by clear * - hu1;omega
  have h30: 0≤ y ∨ 0≤ g-9 ∨ 0≤ -u ∨ 0≤ u-4*(u/4)-2 ∨ 0≤ 4*(u/4)-u:=by clear * - hs ge gd0;omega
  by_contra! bad64
  have bad: 0≤ -1-(2098*k+1902*r-4000*e-926*w-1123*g+6344*i-1384*b-4680*v+538*(2*D)+1560*y):=by clear * - bad64;omega
  exact _go 23 (_B 10 (_B 5 (_B 2 (_B 1 (_L w) (_L r)) (_B 3 (_L v) (_B 4 (_L i) (_L y)))) (_B 7 (_B 6 (_L e) (_L ((r-e)/2))) (_B 8 (_L g) (_B 9 (_L k) (_L b))))) (_B 15 (_B 12 (_B 11 (_L D) (_L a)) (_B 13 (_L (g/8)) (_B 14 (_L u) (_L (0:ℤ))))) (_B 17 (_B 16 (_L (0:ℤ)) (_L (0:ℤ))) (_B 18 (_L (u/2)) (_B 19 (_L (u/4)) (_L z)))))) (_B 25 (_B 12 (_B 6 (_B 3 (_B 1 (_L _cq4b5_0) (_B 2 (_L (_p _v3)) (_L (_p (_s _v3 _v9))))) (_B 4 (_L (_p _v11)) (_B 5 (_L _cq4b5_1) (_L _cq4b5_2)))) (_B 9 (_B 7 (_L (_p (_s (_a (_s (_s (_m 2 _v13) _v19) _v8) _v1) _v0))) (_B 8 (_L (_p (_g (_s (_a (_s (_s (_m 2 _v13) _v19) _v8) _v1) _v0)))) (_L (_p (_s (_a _v10 _v13) (_m 2 _v17)))))) (_B 10 (_L (_p (_s _v13 (_m 2 _v17)))) (_B 11 (_L (_p (_a (_s (_n 1) _v13) (_m 2 _v17)))) (_L (_p (_a _v10 (_n 1)))))))) (_B 18 (_B 15 (_B 13 (_L (_p (_s _v7 (_n 8)))) (_B 14 (_L (_p (_s _v7 (_m 8 _v12)))) (_L _cq4b5_5))) (_B 16 (_L (_p _v19)) (_B 17 (_L (_p (_g _v19))) (_L (_p _v9))))) (_B 21 (_B 19 (_L (_p (_a (_s (_s _v0 (_m 2 _v7)) _v11) _v1))) (_B 20 (_L (_p (_g (_a (_s (_s _v0 (_m 2 _v7)) _v11) _v1)))) (_L (_p (_s (_s (_a (_m 2 _v1) _v3) (_m 4 _v2)) _v0))))) (_B 23 (_B 22 (_L (_p (_s (_a (_a (_s (_a (_m 4 _v7) (_m 4 _v1)) (_m 2 _v5)) (_m 5 _v3)) (_n 2)) (_m 5 _v0)))) (_L (_al (_p (_g _v2)) (_bo (_p (_s _v11 (_n 1))) (_p (_s (_n 1) _v11)))))) (_B 24 (_L (_p (_a _v4 (_n 2)))) (_L (_p (_s _v13 (_m 4 _v18))))))))) (_B 37 (_B 31 (_B 28 (_B 26 (_L (_p (_a (_s (_n 3) _v13) (_m 4 _v18)))) (_B 27 (_L (_al (_p (_s (_s _v13 (_m 4 _v18)) (_n 1))) (_p (_a _v4 (_n 1))))) (_L (_p _v2)))) (_B 29 (_L (_al (_p _v4) (_al (_p (_s _v7 (_n 9))) (_al (_p (_g _v13)) (_al (_p (_s (_s _v13 (_m 4 _v18)) (_n 2))) (_p (_s (_m 4 _v18) _v13))))))) (_B 30 (_L _cq4b5_3) (_L (_p (_s (_n 1) _v5)))))) (_B 34 (_B 32 (_L _cq4b5_4) (_B 33 (_L _0) (_L _0))) (_B 35 (_L _0) (_B 36 (_L _0) (_L _0))))) (_B 43 (_B 40 (_B 38 (_L _0) (_B 39 (_L _0) (_L _0))) (_B 41 (_L _0) (_B 42 (_L _0) (_L _0)))) (_B 46 (_B 44 (_L _0) (_B 45 (_L _0) (_L _0))) (_B 48 (_B 47 (_L _0) (_L _0)) (_B 49 (_L _0) (_L _0))))))) (_C 17 0 (_V 15 0xde602a01b700a7d388029e12580a6c79e029717400a49a044379828f18910a30541028b1bcc0a28379828617400a0ca6602810500) (_C 6 2 (_C 18 0 (_V 14 0x10220a21011f051e031d071b041903120111020f060c020605050303) (_C 18 1 (_J 28 (_C 8 4 (_V 12 0x3d082a40fd30a7c7d0029e0c300a708c6029b02170a502ab829205030a44325828c08680a2c2ab82830200) (_V 13 0x8320a9178a02a13eb40a78186029c3b380a6c4d802940fc20a486c8428c04340a2cbc502850fc20a0c15a02820100)) (_J 28 (_V 9 0x621031e011d021c051b0114011203050103) (_J 28 (_V 3 0x422011c0118) (_J 28 (_C 17 2 (_V 4 0x2240422011c010a) (_V 16 0x83202a43d600a84b94029e3b380a6c186029713600a501e4029208320a402af428c0c300a2410d028808320a1c7ac028507900a0c15a02820100)) (_V 14 0x10230a21011f051e031d041c071b03120111020f060c020605050303))))) (_V 16 0x419003a374a40a858d6029e161c0a6d064029818600a5c2af429517cf0a50790029220c80a40434028b20c80a1ce9482851e400a0c56802820400))) (_C 8 4 (_C 3 0 (_V 15 0x14f80a8c61a02a208680a803d0029f0fa00a78aae029b06180a5c262029209d80a4408682900ead0a3010d0288021a0a1c26202830100) (_C 12 1 (_V 16 0x23180a9038202a30f800a8405202a003f00a7c1f8029e02880a741860297521004630a380e4028ba408520707c00a1005e02820100) (_V 13 0x53c80a9037982a20b0c0a7c3e8029e085c0a74891029b06180a5c1db829205a40a4429e428d04340a2c1db82830100))) (_J 22 (_C 7 8 (_C 17 1 (_C 1 7 (_V 9 0x225042401220112010f020c020a01060103) (_V 14 0xf402a50e780a90118c2a30bd00a883e8029e06180a5c4920296039e0a3c10d028b073c0a280e7828605680a084d802810100)) (_C 18 0 (_V 4 0x425022401190109) (_J 26 (_J 28 (_V 15 0x5202a404630a8c3e002a103f00a7c1f8029e06180a700a20296521003900a2e9021481c1f0028401780a082e002810100) (_J 28 (_Z 28 35) (_J 28 (_V 3 0x224011c0109) (_J 28 (_C 17 2 (_V 4 0x2260425011c010a) (_V 15 0xa3e80a9914bc2a33dc00a845e8029e1e780a5d6da02960bd00a54a3e82903cf00a24541028828fa0a1c7b802841b080a0897402810500)) (_Z 26 28))))) (_J 28 (_V 15 0x5202a404630a8c3e002a103f00a7c1f8029e06180a700a20296521003900a2e9021481c1f0028401780a082e002810100) (_J 28 (_Z 28 35) (_J 28 (_V 3 0x224011c0109) (_J 28 (_V 15 0x147d00e9514bc2a33dc00a845e8029e51f40a7079e029a5b680a582f4029528fa0a40541028b28fa0a1c7b802841b080a0897402810500) (_C 18 1 (_V 16 0x39002a608680a90118c2a30f800a840fc029f07e00a780e4029c06180a680a20296521004340a21481c1f0028401780a082e002810100) (_V 15 0x147d00e9914bc2a33dc00a845e8029e1e780a6947d02985b680a582f4029528fa0a40541028b28fa0a1c7b802841b080a0897402810500))))))))) (_C 12 1 (_V 3 0x8240123010e) (_C 1 10 (_V 8 0x3251024011d051b01140112020d0103) (_C 8 9 (_V 13 0x18fa0a9821702a575980a90632029f2ee00a78b12029b12480a5c37b829208900a443acc28d0c9c0a2c37b82830300) (_C 17 4 (_C 6 5 (_V 12 0x126102404280427021e0112010f020d020a010602050103) (_V 16 0xc4882a81b680a9c700c29f452f0a78097029b24900a5c34a429206da0a3c64e028b0db40a281b6828618910a1034a4283046d0a08f0e82810600)) (_C 8 10 (_C 3 0 (_V 10 0x125032903280427011f041b0111011002090107) (_C 12 2 (_V 15 0x25202a525180aa821002a904b80aa021a02a705680a7c3e0029e03580a6c18602971015021a0a40128c28e04340a2008682870100) (_V 13 0x53c80aa837982a80b0c0a7c3e8029e085c0a74891029b06180a5c1db829205a40a4429e428d04340a2c1db82830100))) (_C 5 0 (_V 12 0xe7c2a51f400aa420c829f09ec0a6c30c0297036d0a50118c29208680a2c118c283029e0a084bbc2810200) (_C 0 22 (_C 3 0 (_C 17 5 (_C 13 10 (_V 15 0x1d5a0ab462442a810d00a9c049829f1f400a7830c02971ff80a58118c2920a790a3c21a02880a790a18118c28309aa0a0891d02810200) (_C 7 16 (_C 8 11 (_V 9 0x125052f042e0a2d052b0229011505100507) (_V 14 0xf402a50bd00abc118c2ae0e780ab03e8029e06180a5c4920296039e0a3c10d028b073c0a280e7828605680a084d802810100)) (_V 14 0x6b742ae10640ab46dc02aa0fa00a78186029712480a583e8029208320a4010d028b08320a1c3e8028305680a084d802810100))) (_V 15 0x189600eb15dec2aaaa560a79248029708950a54db602942b7c0a49896029092400a24c9c028862580a1cadf028340e00a0a1afc2810c00)) (_V 12 0x29e42a526c00aac2e7c2aa10640aa07d0029e0c300a5c924029604630a4821a028b04630a0c2b402820200)) (_C 1 11 (_V 12 0x10c1c2ab1b210aa841902a81f400a79d9c029b0c300a5c9b0029404630a4821a028b04630a0c2b402820200) (_C 6 5 (_V 4 0x22c012b011e0105) (_C 12 2 (_V 13 0x8c602ad0edc0ab1eca8106429f08320a78186029701e40a58118c28e04340a2c1db8284014f0a082cb82810100) (_C 10 (-1) (_C 7 26 (_C 12 3 (_C 17 7 (_V 16 0x37980ac712202ad1b700a7d388029e12580a6c79e029717400a49a044379828f18910a34541028b1bcc0a28379828617400a0ca6602810500) (_V 16 0x49c203b102bbd80ec1b6c02ae712c0a78db602970dba0a54a48829403740a492708290577b0a3a4e1028849c20a1c0dd028330a80a0902702810900)) (_V 3 0x830012f010d)) (_V 12 0xe7c2af0c4b0a7cacc029e12480a5c0760295016b0a5030502920c9c0a2c305028303ed0a085b9c2810300)) (_V 13 0xc9c0ab873e02ad0c4b0a7cacc029e12480a5c0760295016b0a503050292039f0a34305028303ed0a085b9c2810300))))))))))))) (_C 17 1 (_C 6 3 (_V 11 0x42504240122021e01160112010f020c020a01060205) (_V 16 0xc4882a51b680a90700c29f452f0a78097029b24900a5c34a42960d290a481b6828f19380a2c36d028a06da0a186244284046d0a08f0e82810600)) (_C 18 0 (_V 4 0x425022401190109) (_J 26 (_C 13 6 (_C 17 2 (_C 12 1 (_J 28 (_V 17 0x3c80a9c12e02a8092c0a84124829f0b0a0a78186029c01e60a580798292f20f970e04340a2c079028af20604960a13580828f02810100) (_J 28 (_V 3 0x828011c010e) (_J 28 (_V 3 0x224011c0109) (_J 28 (_V 4 0x2270425011c010a) (_Z 26 28))))) (_V 16 0x37980a9f12202a81b700a7d388029e12580a6c79e029717400a585d0029268110de60a3c624428d15040a2c6f3028a0de60a18a6602810500)) (_C 12 1 (_V 17 0x20c80a9e5be02a81b740a84079829e06180a5c1cf82a304920a501cf829308320a404b7c28e0c300a2410d028808320a1c36e828405680a083b382810100) (_V 16 0x2a080a9cc3402a6c4880aa06dc029f4e200a78496029b1e780a5c5d0029617400a49a044379828f18910a3454102880de60a18a6602810500))) (_C 12 1 (_V 16 0x25be02a710640a986dd02a101e60a781860297073e0a8c1248294073e0a4c20c829012df0a3810d028b08320a1c36e828405680a083b382810100) (_C 17 4 (_V 16 0xc4880a9cde602a81b700a7d388029e12580a6c79e029717400a585d0029268110de60a3c624428d15040a2c6f3028a0de60a18a6602810500) (_C 1 10 (_V 16 0x4a4a03a73a1c0aa421a02a8030c0a7c672029d13b00a6c186029724640a581f4029524640a48086829025250a3410d0288021a0a1c09702820100) (_C 17 5 (_C 3 0 (_C 6 5 (_V 9 0x3027122c052b071e051601150512060d0905) (_C 12 2 (_V 17 0x4dd80ab461a02ac08680aa00c3029f036c0a78186029d06180a5c0ab02a302ac0a4c086829009bb0a3810d0288021a0a1c30d0284025c0a084d802810100) (_V 16 0xc4880ab4de602aa1b700a7d388029e12580a6c79e029717400a585d0029268110de60a3c624428d15040a2c6f3028a0de60a18a6602810500))) (_V 15 0x3c3a0aac6da02aa18910aa4700c29f5dc00a78097029b24900a5c34a42960d290a481b6828f19380a2c36d028a06da0a1811b42820600)) (_C 12 2 (_V 16 0xaef603ab0127080ea9c4b029e36d80a5c0dd02960dba0a54a48829403740a492708290577b0a39b6c028925d40a21270828730a80a0902702810900) (_V 13 0x1cf80aac312c29f2b300a7849202970c140a580760295016b0a503050292039f0a34327028b03ed0a085b9c2810300))))))) (_C 13 4 (_V 16 0x9bb02a632700a90c4882a11c030a7d14bc29e025c0a6c924029a0d290a5834a429206da0a3c64e028806da0a186244284046d0a08f0e82810600) (_C 7 8 (_J 28 (_V 13 0x9ec2a70b100a84106429f0a180a78186029cf4167914f41204340a2c1620284014f0a082ad42810100) (_J 28 (_Z 28 39) (_J 28 (_Z 28 38) (_J 28 (_V 16 0x4b7c2a741900a946dd02a101e60a78419029c06180a681cf82a304920a501cf829308320a4010d028b08320a1c36e828405680a083b382810100) (_C 18 1 (_V 3 0x1260428011c) (_V 16 0x4b7c2a741900aa06dd02a101e60a78186029a10640a601cf82a304920a501cf829308320a4010d028b08320a1c36e828405680a083b382810100)))))) (_C 12 1 (_V 3 0x1270828010e) (_C 6 5 (_V 14 0x225a82a9019eb80ea051f429f7d6b0a7879e029a3a4d0a582ad4295025d0a50e93429233d70a34541028b44b50a141a2c2820500) (_V 13 0x15ba0aa4625829f4ded0a78924029a121f0a5809ec29502d60a50487c29219380a2c2b7428407da0a08cf5c2810600)))))))))))) 32 ⟨⟨⟨⟨⟨bad,⟨h0,h1⟩⟩,⟨h10,⟨h11.1,h11.2⟩⟩⟩,⟨⟨h12.1,⟨h12.2,h13⟩⟩,⟨h14.1,⟨h14.2,h15⟩⟩⟩⟩,⟨⟨⟨h16,⟨h17.1,h17.2⟩⟩,⟨h18.1,⟨h18.2,h2⟩⟩⟩,⟨⟨h20.1,⟨h20.2,h21⟩⟩,⟨⟨h22,h23⟩,⟨h27,h28.1⟩⟩⟩⟩⟩,⟨⟨⟨⟨h28.2,⟨h29,h3⟩⟩,⟨h30,⟨h4,h6⟩⟩⟩,⟨⟨h9,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.T60
end

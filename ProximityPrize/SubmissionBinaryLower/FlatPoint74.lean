import ProximityPrize.SubmissionBinaryLower.TSpill73
import ProximityPrize.SubmissionBinaryLower.ThinSite69
import ProximityPrize.SubmissionBinaryLower.IntSum73
import ProximityPrize.SubmissionBinaryLower.GroupOfThirdGlobal6438
set_option Elab.async false
set_option linter.all false
noncomputable section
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
 if big then m%2=0 \/ (m-1)%8=0 else
 max (m-m%8) (m+2-(m+2)%8-4) <= q
private lemma uDIS {m a b:ℤ} (sm:l<3)
 (low:m-m%2<=(2:ℤ)^l*a) (hi:a-a%2<=b) :
 max (m-m%8) (m+2-(m+2)%8-4) <= (2:ℤ)^l*b := by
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
 ∃ (big:Bool) (zh:E), spatialDegree zh<=0 /\
  (∀ x:F, usl big (ord x (Y₀*f)) (ord x zh+ord x (Y₀*f))) /\
  (∀ x:F, Near Y₀ f x -> usl big (ord x Y₀+ord x (f+1)) (ord x zh+ord x Y₀)) /\
  (big=true -> uAQw Y₀ f \/ Hard72 Y₀ f)
private lemma uju (s:Split Y₀) (df:∂ f≠0) (sm:l<4)
 (de:∂ (Y₀*f)=W^(2^l)) (dw:∂ W≠0)
 (pick:l=3 -> uAQw Y₀ f \/ Hard72 Y₀ f) : uAn4 Y₀ f := by
 have wn:=nz dw
 have mn:=mul_ne_zero s.nz (nz df)
 have dm:∂ (Y₀*f)≠0:=by rw[de];exact pow_ne_zero _ wn
 have dwn:=pow_ne_zero (2^l) dw
 refine ⟨decide (l=3),(∂ W)^(2^l)/(Y₀*f),?_,?_,?_,fun q=>pick (of_decide_eq_true q)⟩
 ·have a:=ujh (Y₀*f) dm
  have b:=ujh W dw
  rw[de,udA wn] at a
  rw[ufz dwn mn,udA dw]
  exact sub_nonpos.mpr (le_trans (mul_le_mul_of_nonneg_left (by omega : spatialDegree (∂ W)<=spatialDegree W) (by positivity)) (by omega))
 ·intro x
  rw[ord_div x dwn mn,sub_add_cancel,ord_pow x dw,Nat.cast_pow,Nat.cast_ofNat]
  exact uBFC mn sm de dw x
 rintro x ⟨_,_,_,hu,_⟩
 obtain ⟨V,dv,hv⟩:=s.simple l sm
 have de':∂ (Y₀*(f+1))=(W+V)^(2^l):=by
  rw[cancel_pow,<-hv,<-de,mul_add,mul_one,ufR]
 have dz:∂ (W+V)=∂ W:=ds_shift dv
 have dn:∂ (W+V)≠0:=by rw[dz];exact dw
 have fn:∂ (f+1)≠0:=by rw[ufR,derivative_one,_root_.add_zero];exact df
 have low:=uBFC (mul_ne_zero s.nz (nz fn)) sm de' dn x
 rw[ord_mul x s.nz (nz fn),dz] at low
 rw[ord_div x dwn mn,ord_mul x s.nz (nz df),hu,_root_.add_zero,sub_add_cancel,
    ord_pow x dw,Nat.cast_pow,Nat.cast_ofNat]
 exact low
def SecondSplit76 (Y₀ f T:E) : Prop :=
 ((∀x:F, -4<=ord x T) /\ spatialDegree T<= -2) \/
 ((∀x:F, ord x (Y₀*f)%8<=1) /\ spatialDegree T<= -8)
private theorem secondSplit76 (s:Split Y₀) (mn:Y₀*f≠0) (dm:∂ (Y₀*f)≠0)
    (R:E) (eq:Y₀*f/∂ (Y₀*f)+Y₀/∂ Y₀=R^(16:ℕ))
    (sm:l<4) (de:∂ (Y₀*f)=W^(2^l)) (dw:∂ W≠0) :
    SecondSplit76 Y₀ f ((∂ W/W)^(2^l)):=by
 have wn:=nz dw
 have ln:=div_ne_zero dw wn
 have bound:=utG wn dw
 have pos:0<l:=by
  by_contra! h
  have zl:l=0:=by omega
  rw[zl,pow_zero,pow_one] at de
  apply dw
  rw[<-de]
  exact uzS (rationalOdd (Y₀*f))
 have degree : spatialDegree ((∂ W/W)^(2^l))<= -((2:ℤ)^l):=by
  rw[udA ln,Nat.cast_pow,Nat.cast_ofNat]
  simpa only[mul_neg_one] using mul_le_mul_of_nonneg_left bound (show 0<=(2:ℤ)^l by positivity)
 by_cases large:l=3
 ·subst l
  right
  constructor
  ·intro x
   have b:=uAk3 mn dm x
   have d:=uDPn s _ R eq (div_ne_zero mn dm) x
   rw[ord_div x mn dm,de,ord_pow x wn,Nat.cast_pow,Nat.cast_ofNat] at b d
   norm_num at b d
   by_cases neg:ord x (Y₀*f)-8*ord x W<0
   ·obtain ⟨k,hk⟩:=d (by omega)
    omega
   omega
  ·norm_num at degree ⊢
   exact degree
 left
 have small:l=1 \/ l=2:=by omega
 constructor
 ·intro x
  have lower:=ugV x wn dw
  rw[ord_pow x ln,ord_div x dw wn,Nat.cast_pow,Nat.cast_ofNat]
  rcases small with h|h <;> rw[h] <;> norm_num <;> omega
 ·rcases small with h|h <;> subst l <;> norm_num at degree ⊢ <;> omega
theorem uDij76 (s:Split Y₀) (df:∂ f≠0) (tw:∀x:F,ord x (Y₀*f)%4<=1) :
 (∃R:E,∂ (Y₀*f)=R^(2^4)) \/
 ∃ T:E, spatialDegree T<=0 /\
   ((First Y₀ f T /\ uAn4 Y₀ f) \/ (Second Y₀ f T /\ SecondSplit76 Y₀ f T)) := by
 have mn:=mul_ne_zero s.nz (nz df)
 rcases u84 (∂ (Y₀*f)) 4 with ⟨R,dr⟩|⟨l,sm,W,dw,de⟩
 ·exact Or.inl ⟨R,dr⟩
 have dm:∂ (Y₀*f)≠0:=by rw[de];exact pow_ne_zero _ (nz dw)
 right
 rcases u84 (Y₀*f/∂ (Y₀*f)+Y₀/∂ Y₀) 4 with ⟨R,dr⟩|⟨h,hs,U,du,eq⟩
 ·have bound:=utG (nz dw) dw
  have wn:=div_ne_zero dw (nz dw)
  have pay:=fun x=>uA8P s mn dm R dr sm de dw x (tw x)
  refine ⟨_,?_,Or.inr ⟨⟨pay,?_⟩,secondSplit76 s mn dm R dr sm de dw⟩⟩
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
private def LB73 (x:L) (u:EL) (j:ℤ) : Prop := u=0 \/ j<=ord x u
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
 (ao:ord x a=0) (bm:0<=ord x b)
 (triangle:a*r^2+b*p^2+c*q^2=0) (disc:p^2+q*r=k^2)
 (lo:ord x k<ord x q) (odd:(ord x q-ord x k)%2=1):2<=ord x b:=by
 by_contra! small
 have d2:a*r^2+b*q*r+c*q^2=b*k^2:=by
  linear_combination triangle + b*disc - (b*p^2)*CharTwo.two_eq_zero (R:=EL)
 have bk:ord x (b*k^2)=ord x b+2*ord x k:=by rw[ord_mul x bn (pow_ne_zero 2 kn),ord_pow x kn];simp
 have bkn:=mul_ne_zero bn (pow_ne_zero 2 kn)
 have cq (j:ℤ) (j0:j<=2*ord x q):LB73 x (c*q^2) j:=by
  by_cases cn:c=0
  ·left;rw[cn,zero_mul]
  right
  rw[ord_mul x cn (pow_ne_zero 2 qn),ord_pow x qn,Nat.cast_ofNat]
  have:=c0.resolve_left cn
  omega
 have above (hr:r=0 \/ ord x k<ord x r):False:=by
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
  have:=not_or.mp (show ¬(r=0\/ord x k<ord x r) from above)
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
  2<=ord x (ext (planeMap (D.gj 1))):=by
 have dz: D.gj 2*r^2+D.gj 1*p^2+D.gj 0*q^2=0:=by
  rw[input.r2,input.p2,input.q2,derivative_mul,derivative_mul,derivative_mul]
  linear_combination (D.gj 2*D.gj 0*derivative (D.gj 1)+D.gj 1*D.gj 0*derivative (D.gj 2)+D.gj 1*D.gj 2*derivative (D.gj 0))*CharTwo.two_eq_zero (R:=K[X])
 have tri:=congrArg (fun a=>ext (planeMap a)) dz
 simp only[map_add,map_mul,map_pow,map_zero] at tri
 have nz:Ndom≠0:=by intro y;have h:=ucP.udu;rw[y,natDegree_zero] at h;omega
 have det:=data.det
 unfold udG at det
 have eq:=congrArg ext ((div_eq_iff (pow_ne_zero 2 (plane_ne nz))).mp det)
 rw[<-mul_pow] at eq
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
 n.secondNumerator=8 -> 2*n.terminalDenominator+n.finalSource=6 ->
 n.secondNumerator-n.firstDirection=10 -> n.determinantRoot=5 -> kind.lowAllowance=0 ->
 n.leading=0 -> n.finalSource=0 -> 3<=n.middle:=by
 intro n hg hr _ hw hi ha he
 have out:kind.isNode=0:=by
  by_contra h
  have h1:kind.isNode=1:=by cases kind <;> first | rfl | exact False.elim (h rfl)
  have no:n.finalSource=if 0<n.secondNumerator then 1 else 0:=pr.originY1 h1
  rw[hg,if_pos (by decide)] at no
  omega
 have t:n.firstCoefficient=2*n.secondCoefficient+n.finalSource:=pr.second_factor
 have d:n.terminalDenominator=n.secondCoefficient+n.crossPolynomial:=pr.D_eq
 have non: -kind.lowAllowance<=n.firstCoefficient:=pr.uiX
 have cl:min (n.firstNumerator+n.secondDenominator) (n.secondNumerator+n.firstDenominator)<=n.crossPolynomial:=pr.cross_low
 have cu:min n.crossPolynomial (n.secondNumerator+n.firstDenominator)<=n.firstNumerator+n.secondDenominator:=pr.cross_upper_first
 have fd:0<=n.firstDenominator:=pr.first_denominator_nonneg
 have cc:n.secondNumerator=0\/n.secondDenominator=0:=pr.coprime_second
 have wr:n.wronskianOrder=n.firstCoefficient+2*n.firstNumerator:=pr.wronskian
 have dq:n.wronskianOrder=6:=by omega
 have om:=atx.site_values.1.trans out
 have mm:=uBAY data input x om ha
 have m2:2<=n.middle:=by
  change ord x (ext (planeMap q))=6 at dq
  change ord x (ext A.terminalK)=5 at hw
  specialize mm (by omega) (by omega)
  change 2<=ord x (ext (planeMap (D.gj 1)))-ord x (ext (planeMap Ndom))
  omega
 have e:n.leading+n.middle=2*n.firstCoefficient+n.initialSource:=pr.first_factor
 have y:n.initialSource=0 \/ n.initialSource=1:=pr.first_source_simple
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
 0<n.crossPolynomial -> n.crossPolynomial<n.secondNumerator -> n.firstDenominator=0:=by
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
   have unit:iv*C A.gamma=1:=by rw[show iv=C A.gamma⁻¹ from rfl,<-C_mul,inv_mul_cancel₀ A.gamma_ne,map_one]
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
  ((ord x h=ord x a /\ ord x h<=ord x b) \/ (ord x b=ord x h /\ ord x h<=ord x a) \/
    (ord x b=ord x a /\ ord x a<=ord x h)):=by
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
 (∂ (uuL A B)=0 -> z+a+2*g-w-t-n.finalSource-1<=l+u) /\
 (∂ (uuL A B)≠0 -> ush i t n.finalSource w g a z u l (ord x (∂ (uuL A B)))):=by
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
   rw[<-hh,uwA]
   change _=ext (rhoErrorA data)+ext (planeMap (A.secondG B))*ext (planeMap A.layer.den/A.terminalCross B)
   rw[<-map_mul,<-mul_div_assoc]
   rfl
 have sum:∂ f=∂ h+G*∂ b:=by
   have p:=congrArg rationalDerivative ident
   rw[ufR,<-map_one (algebraMap L[X] EL),ufU,derivative_one,
     map_zero,add_zero,ufR,ugO,og,zero_mul,zero_add] at p
   exact p
 have lu:l+u=ord x (∂ f):=by
   dsimp only[l,u];rw[ord_div x df (Z5.nz df),sub_add_cancel]
 have xn:0<=n.crossPolynomial:=pr.cross_polynomial_nonneg
 have ys:n.initialSource=0\/n.initialSource=1:=pr.first_source_simple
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
 have xx:2*n.crossPolynomial<=t+i:=by
   have lo: -i<=n.firstCoefficient:=pr.uiX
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
   have nn:0<=n.firstDenominator:=pr.first_denominator_nonneg
   change _<=ord x (∂ b)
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
   rw[ord_mul x gn db,go,add_comm g,ds,<-lu] at tri
   exact tri
def ush75 (i r e w g a z u D χ mid : ℤ) : Prop :=
 ∃ xx y₀:ℤ, a-y₀+4*xx=2*r-mid /\ 0<=xx /\ 2*xx<=r+i /\ 0<=y₀ /\ y₀<=1 /\
  χ%2=0 /\ -xx-1<=χ /\ (0<xx -> xx<g -> xx%2=1 -> χ= -xx-1) /\
  let ds:=z+a+2*g-w-r+4*xx-e-y₀
  ((D+u=ds /\ D+u<=χ+g) \/ (χ+g=D+u /\ D+u<=ds) \/ (χ+g=ds /\ ds<=D+u))
theorem uAu9_75 (data:A.TerminalData B r) (x:L) (J e:K[X])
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
 (∂ (uuL A B)=0 -> z+a+2*g-w-t-n.finalSource-1<=l+u) /\
 (∂ (uuL A B)≠0 -> ush75 i t n.finalSource w g a z u l (ord x (∂ (uuL A B))) n.middle):=by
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
   rw[<-hh,uwA]
   change _=ext (rhoErrorA data)+ext (planeMap (A.secondG B))*ext (planeMap A.layer.den/A.terminalCross B)
   rw[<-map_mul,<-mul_div_assoc]
   rfl
 have sum:∂ f=∂ h+G*∂ b:=by
   have p:=congrArg rationalDerivative ident
   rw[ufR,<-map_one (algebraMap L[X] EL),ufU,derivative_one,
     map_zero,add_zero,ufR,ugO,og,zero_mul,zero_add] at p
   exact p
 have lu:l+u=ord x (∂ f):=by
   dsimp only[l,u];rw[ord_div x df (Z5.nz df),sub_add_cancel]
 have xn:0<=n.crossPolynomial:=pr.cross_polynomial_nonneg
 have ys:n.initialSource=0\/n.initialSource=1:=pr.first_source_simple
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
 have xx:2*n.crossPolynomial<=t+i:=by
   have lo: -i<=n.firstCoefficient:=pr.uiX
   have de:n.terminalDenominator=n.secondCoefficient+n.crossPolynomial:=pr.D_eq
   have se:n.firstCoefficient=2*n.secondCoefficient+n.finalSource:=pr.second_factor
   dsimp only[t];clear * - lo de se;omega
 refine ⟨n.crossPolynomial,n.initialSource,?_,xn,xx,by clear * - ys;omega,by clear * - ys;omega,?_,?_,?_,?_⟩
 · have h1:=pr.first_factor
   have h2:=pr.second_factor
   have h3:=pr.D_eq
   dsimp only[n,t,a] at *
   clear * - h1 h2 h3
   omega
 · change ord x (∂ b)%2=0
   have rn:rationalOdd b≠0:=by intro h;apply db;rw[rationalDerivative,h,zero_pow (by decide)]
   rw[rationalDerivative,ord_pow x rn,Nat.cast_ofNat]
   omega
 · have lo:=ugV x bn db
   rw[bo] at lo
   have nn:0<=n.firstDenominator:=pr.first_denominator_nonneg
   change _<=ord x (∂ b)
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
   rw[ord_mul x gn db,go,add_comm g,ds,<-lu] at tri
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
noncomputable def ur9 (A:NativeAlphaData s p q R T):EL:=
 ∂ (ext (planeMap A.G)*ext (planeMap A.layer.den))
private theorem uAFA (x:L) {v:EL} (vn:v≠0) (dv:∂ v=0):ord x v%2=0:=by
 by_contra n
 exact (uq2 x vn (by omega)).1 dv
private theorem uCDc (A:NativeAlphaData s p q R T) (x:L):
 0<ord x (ext (planeMap A.G)) -> ord x (ext (planeMap A.layer.den))=0:=by
  intro ha
  let jK:=algebraMap K L
  have cp:IsCoprime A.G A.layer.den:=by
   obtain ⟨u,v,h⟩:=A.layer.coprime
   let iv:=C A.gamma⁻¹
   have unit:iv*C A.gamma=1:=by rw[show iv=C A.gamma⁻¹ from rfl,<-C_mul,inv_mul_cancel₀ A.gamma_ne,map_one]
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
 rw[ufR,dr,<-map_one (algebraMap L[X] EL),ufU,derivative_one,
    map_zero,zero_add,ufR] at eq
 have val:∂ (ext (rhoErrorA data))=∂ (ext (rhoErrorB A B)):=
   (eq_neg_of_add_eq_zero_left eq.symm).trans (CharTwo.neg_eq _)
 rw[val,rhoErrorB,map_div₀,map_mul,uv7 _ _ (extend_ne data.terminalCross_ne),
    ugO,dg,zero_mul,zero_add,<-uAnT data J e gPow dPow,ugO]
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
 (ur9 A=0 -> (a-w-t)%2=0 /\ (t-n.firstCoefficient)%4=0) /\
 (ur9 A≠0 -> 0<=wt /\ wt%2=0 /\ a+g-w-n.firstCoefficient<=wt+1 /\ (0<g->C₀-C₀%2<=wt)):=by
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
 have fd:0<=n.firstDenominator:=pr.first_denominator_nonneg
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
   have fc:0<n.firstNumerator->n.firstDenominator=0:=uCDc A x
   have nn:0<=n.firstNumerator:=pr.first_numerator_nonneg
   clear * - fc nn f
   omega
  clear * - di c dz lead oa tf
  omega
 intro nz
 have even:wt%2=0:=uAFA x nz (uhJ _)
 have nn:0<=wt:=by
  unfold wt ur9
  rw[<-map_mul,<-map_mul,uh8,ufU,ucj]
  exact Int.natCast_nonneg _
 refine ⟨nn,even,?_,?_⟩
 ·have nd:∂ (ext (rhoErrorA data))≠0:=by
   rw[rel];exact div_ne_zero (mul_ne_zero gn (mul_ne_zero dn nz)) (pow_ne_zero 2 cn)
  have h:=ugV x hn nd
  rw[rel,ord_div x (mul_ne_zero gn (mul_ne_zero dn nz)) (pow_ne_zero 2 cn),
    ord_mul x gn (mul_ne_zero dn nz),ord_mul x dn nz,ord_pow x cn,oa] at h
  change n.secondDenominator+a+2*g-w-t-(n.secondDenominator+a+2*g-w-t)%2<=
    g+(n.secondDenominator+wt)-(↑(2:ℕ):ℤ)*C₀ at h
  clear * - tf h
  omega
 intro pos
 have nd:∂ (ext (A.terminalCross B)*ext (planeMap A.layer.den))≠0:=by
  rw[prod];exact mul_ne_zero dn nz
 have h:=ugV x (mul_ne_zero cn dn1) nd
 rw[prod,ord_mul x cn dn1,ord_mul x dn nz] at h
 change C₀+n.firstDenominator-(C₀+n.firstDenominator)%2<=n.secondDenominator+wt at h
 have cop:g=0\/n.secondDenominator=0:=pr.coprime_second
 clear * - pos cop h fd even
 omega
theorem uD1M (data:A.TerminalData B r) (input:NativeInputs A r) (J e:K[X])
 (gPow:A.secondG B=J^(2^5)) (dPow:B.den=e^(2^5))
 (sites:Finset L) (cover:terminalSupport (ur9 A)⊆sites) (nz:ur9 A≠0):
 2*(∑x∈sites,ord x (ur9 A))<=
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
 base:0<= i/\0<=b/\b<= i/\0<=v/\v+i<=1/\ -i<=k/\0<=r/\0<=e/\e<=1/\0<=a/\2*w-r-6*i<=4*k/\4*v-3*i+b<=2*k-w
 three:v=0 \/ (v=1 /\ a=1/\w+4<=2*k/\1<=r)
 ords:0<=G /\ G%32=0 /\ c=G-32*((G/32)%2) /\ (k-r+w)%16=0
 fst: -i<=f /\ f<=r /\ a-i-1<=2*f /\ f%2=e /\ (r-f)%2=0
 branches:(G=0 /\ j=0 /\ 2*w-2*i<=a /\ (i=0 \/ e=0) /\ w<=r+i /\ (e=0 \/ w<r) /\ (0<=w \/ -w<=k) /\
   (v=0 \/ (e=0 /\ 2<=r /\ w<=0 /\ (0<=w \/ 1-w<=k)))) \/
   (32<=G /\ j=e /\ i+v<=e /\ (w<=r+i \/ (r+i<w /\ w=2*G+a-r /\ w<=2*r+i-4*v /\ 5*w<=4*G+4*r-2*e+5*i+2)))
end ProximityPrize.SubmissionBinaryLower.T60
end
section
set_option maxHeartbeats 15000000
set_option maxRecDepth 12000
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
variable {i b v k r e w g a z u n D d χ : ℤ}
namespace F74A0
open ugQ
private def tbl : Lean.RArray Formula := (.branch 30 (.branch 15 (.branch 7 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 14))) (.branch 2 (.leaf (.le (.num 0) (.add (.neg (.var 9)) (.var 14)))) (.leaf (.le (.num 0) (.var 9))))) (.branch 5 (.branch 4 (.leaf (.le (.num 0) (.var 18))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 14))) (.neg (.var 18)))))) (.branch 6 (.leaf (.le (.num 0) (.var 12))) (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 12)))))))) (.branch 11 (.branch 9 (.branch 8 (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 4)) (.neg (.var 12))) (.var 16)))) (.leaf (.le (.num 0) (.var 4)))) (.branch 10 (.leaf (.le (.num 0) (.var 16))) (.leaf (.le (.num 0) (.add (.var 14) (.var 15)))))) (.branch 13 (.branch 12 (.leaf (.le (.num 0) (.add (.add (.add (.add (.neg (.var 9)) (.mulL (3) (.var 14))) (.mulL (2) (.var 15))) (.mulL (-4) (.var 18))) (.neg (.var 19))))) (.leaf (.le (.num 0) (.var 8)))) (.branch 14 (.leaf (.le (.num 0) (.var 22))) (.leaf (.le (.num 0) (.add (.mulL (-32) (.var 2)) (.var 13)))))))) (.branch 22 (.branch 18 (.branch 16 (.leaf (.le (.num 0) (.add (.mulL (32) (.var 2)) (.neg (.var 13))))) (.branch 17 (.leaf (.le (.num 0) (.add (.mulL (-32) (.var 7)) (.var 22)))) (.leaf (.le (.num 0) (.add (.mulL (32) (.var 7)) (.neg (.var 22))))))) (.branch 20 (.branch 19 (.leaf (.le (.num 0) (.add (.add (.var 2) (.mulL (-2) (.var 3))) (.neg (.var 7))))) (.leaf (.le (.num 0) (.add (.add (.add (.num 1) (.neg (.var 2))) (.mulL (2) (.var 3))) (.var 7))))) (.branch 21 (.leaf (.le (.num 0) (.add (.add (.add (.add (.var 15) (.neg (.var 16))) (.neg (.var 17))) (.var 19)) (.var 22)))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.neg (.var 15)) (.var 16)) (.var 17)) (.neg (.var 19))) (.neg (.var 22)))))))) (.branch 26 (.branch 24 (.branch 23 (.leaf (.le (.num 0) (.add (.add (.mulL (-8) (.var 6)) (.var 12)) (.var 17)))) (.leaf (.le (.num 0) (.add (.add (.add (.num 1) (.mulL (8) (.var 6))) (.neg (.var 12))) (.neg (.var 17)))))) (.branch 25 (.leaf (.le (.num 0) (.add (.add (.add (.var 1) (.mulL (-8) (.var 6))) (.mulL (2) (.var 12))) (.var 17)))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.num 2) (.var 1)) (.mulL (8) (.var 6))) (.mulL (-2) (.var 12))) (.neg (.var 17))))))) (.branch 28 (.branch 27 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.mulL (-4458) (.var 3)) (.mulL (-1600) (.var 6))) (.mulL (-4458) (.var 7))) (.var 11)) (.mulL (200) (.var 12))) (.mulL (200) (.var 17))))) (.leaf (.le (.num 0) (.var 20)))) (.branch 29 (.leaf (.le (.num 0) (.add (.add (.var 14) (.var 16)) (.mulL (-2) (.var 20))))) (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 21)))))))))) (.branch 45 (.branch 37 (.branch 33 (.branch 31 (.leaf (.le (.num 0) (.add (.mulL (2) (.var 0)) (.neg (.var 10))))) (.branch 32 (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 0)) (.var 10)))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.var 10)) (.var 20)))))) (.branch 35 (.branch 34 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.var 8)) (.var 10)) (.var 12)) (.neg (.var 13))) (.var 16)) (.var 19)) (.mulL (-4) (.var 20))) (.var 21)) (.neg (.var 22)))) (.le (.num 0) (.add (.add (.add (.neg (.var 1)) (.var 10)) (.var 13)) (.neg (.var 17)))))) (.leaf (.le (.num 0) (.var 5)))) (.branch 36 (.leaf (.le (.num 0) (.neg (.var 13)))) (.leaf (.le (.num 0) (.var 13)))))) (.branch 41 (.branch 39 (.branch 38 (.leaf (.le (.num 0) (.add (.add (.var 14) (.var 16)) (.neg (.var 19))))) (.leaf (.le (.num 0) (.add (.add (.var 14) (.var 15)) (.var 19))))) (.branch 40 (.leaf (.alt (.le (.num 0) (.neg (.var 18))) (.both (.le (.num 0) (.add (.neg (.num 2)) (.var 16))) (.le (.num 0) (.neg (.var 19)))))) (.leaf (.alt (.le (.num 0) (.neg (.var 19))) (.alt (.le (.num 0) (.add (.neg (.num 1)) (.var 14))) (.le (.num 0) (.add (.neg (.num 2)) (.var 8)))))))) (.branch 43 (.branch 42 (.leaf (.alt (.le (.num 0) (.neg (.var 12))) (.le (.num 0) (.add (.neg (.var 14)) (.neg (.var 18)))))) (.leaf (.le (.num 0) (.add (.add (.add (.mulL (-1600) (.var 6)) (.var 11)) (.mulL (200) (.var 12))) (.mulL (200) (.var 17)))))) (.branch 44 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.neg (.var 1))) (.mulL (-88) (.var 5))) (.mulL (13) (.var 9))) (.mulL (-78) (.var 10))) (.neg (.var 11))) (.mulL (85) (.var 12))) (.mulL (101) (.var 13))) (.mulL (-389) (.var 14))) (.mulL (-201) (.var 15))) (.mulL (-86) (.var 16))) (.mulL (573) (.var 18))) (.mulL (68) (.var 19))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 6)))) (.le (.num 0) (.var 6)))))))) (.branch 52 (.branch 48 (.branch 46 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 1)))) (.le (.num 0) (.var 1)))) (.branch 47 (.leaf (.alt (.le (.num 0) (.neg (.var 14))) (.le (.num 0) (.add (.neg (.num 1)) (.var 14))))) (.leaf (.alt (.le (.num 0) (.neg (.var 15))) (.le (.num 0) (.add (.neg (.num 1)) (.var 15))))))) (.branch 50 (.branch 49 (.leaf (.alt (.le (.num 0) (.neg (.var 18))) (.le (.num 0) (.add (.neg (.num 1)) (.var 18))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 2)) (.neg (.var 19)))) (.le (.num 0) (.add (.num 1) (.var 19)))))) (.branch 51 (.leaf (.alt (.le (.num 0) (.add (.num 7) (.neg (.var 16)))) (.le (.num 0) (.add (.neg (.num 8)) (.var 16))))) (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.num 5) (.var 0)) (.neg (.var 10))) (.neg (.var 14))) (.neg (.var 16)))) (.le (.num 0) (.add (.add (.add (.add (.neg (.num 6)) (.neg (.var 0))) (.var 10)) (.var 14)) (.var 16)))))))) (.branch 56 (.branch 54 (.branch 53 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 3)))) (.le (.num 0) (.var 3)))) (.leaf (.alt (.le (.num 0) (.add (.add (.add (.neg (.num 1)) (.mulL (-2) (.var 14))) (.neg (.var 15))) (.mulL (2) (.var 18)))) (.le (.num 0) (.add (.add (.mulL (2) (.var 14)) (.var 15)) (.mulL (-2) (.var 18))))))) (.branch 55 (.leaf (.alt (.le (.num 0) (.add (.num 4) (.neg (.var 20)))) (.le (.num 0) (.add (.neg (.num 5)) (.var 20))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 0)))) (.le (.num 0) (.var 0)))))) (.branch 58 (.branch 57 (.leaf (.alt (.le (.num 0) (.neg (.var 12))) (.le (.num 0) (.add (.neg (.num 1)) (.var 12))))) (.leaf (.alt (.le (.num 0) (.add (.num 2) (.neg (.var 19)))) (.le (.num 0) (.add (.neg (.num 3)) (.var 19)))))) (.branch 59 (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 15)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 15))))) (.leaf (.alt (.le (.num 0) (.neg (.var 6))) (.le (.num 0) (.add (.neg (.num 1)) (.var 6)))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 sumFalse c tbl
  (.step 44 (.step 45 (.step 46 (.step 41 (.step 47 (.sum 22 17 0x14185e1281499405cbc016002056008150f484c328118b00442701004e0380080c9ec02e1780a85e01a47a05904804) (.step 48 (.sum 20 17 0xf48606705e12852bc0580085600854328462c0442704013838008327b02e1782a1781a0a816040048f800) (.step 49 (.sum 21 17 0x86862094292f0160010ac008543e0260ca118580882704009c1c0020c8f605c1782a0bc0d47a0200d0054b000) (.step 50 (.sum 16 11 0x1064186238608058102e102a101a0816100a18080804) (.step 51 (.sum 14 6 0x8199864410103e20e1800) (.step 53 (.sum 13 5 0x106a4312059008800) (.step 54 (.sum 21 18 0x450d88686a04833122180100a5100580042b0021506508c2c044114200120f0010648582e11015088068b401006802) (.sum 19 15 0xbc1b104352a052010ac0215194232c0444e080ac0e004196382e4402d56020dc0246000)))))))) (.sum 22 17 0x1418520de16a340580061580185419c13097846210110750400ea0e0390324e60b84682a11a068868161cc01154000)) (.sum 21 17 0x11d05c5e02c002158010a8328461602209c10027070008323d81705e0a82f0340a8163380a04a031e901004004)) (.step 41 (.step 48 (.sum 22 17 0x1418600e41480185a8d0160018560061506704c25e118840441d41003a8385ca0b84682a11a068868161cc01012800) (.step 49 (.sum 21 17 0x8686209829002169780b0008560042a1f01306508c2c0441382004e0e0f705c1782a0bc0d47a0200d0054b000) (.step 53 (.sum 13 5 0x106a4312059008800) (.step 51 (.sum 16 13 0x2066186a18624860c0581040103e0838182e182a181a180a1808) (.step 54 (.sum 21 18 0x450d80906643435122180110a40085a8802c002158010a8328461602208a100090788602e11015088068b401006802) (.sum 19 15 0xbc1b104352a852010b402158042a32846580889c101581c6402e4402d56020dc0246000)))))) (.sum 22 17 0x14185200616a340580061580185419c13097846210110750400ea0e17282e11a0a84681a21a0583900c1cc01154000))) (.step 53 (.sum 14 6 0x61a884c20590082012000) (.step 39 (.step 33 (.step 41 (.step 40 (.step 47 (.step 55 (.sum 15 13 0x506e10bc4140829084280b02121020283c107420b04140818) (.step 52 (.sum 24 21 0x9c006804285005205202704210484e00085600085401b84802c04402703a09c03600083006482e4e002602702002701e027018006816057814004012057800) (.sum 29 20 0x8358034013801b801a00bc08f805208240270c90016000100ac080004a028ac2300b0011004e007c00080340004018019200a07b60048064802200f6c0e001a005801f002402f0000))) (.step 55 (.sum 23 19 0x112c1b8758280f40520c908447a1399202c0008560010a80c8120160221e804044b0781920e81581c0008300c905019206003401091000) (.sum 21 15 0x1381b8c90bc220501582947a138010ac00854194230b01104e07c00830324170ac0480d004bc000))) (.step 40 (.step 52 (.sum 25 21 0x1da006803cc28048a1480ed08415604e00102b000815006b09402304805802200961000ed0741b483600101806480b9da004c07682003b40f01da06019202c0af004) (.sum 30 22 0xdf5c01a010500500ab60148027004214520138da40058000a0158264804a041ae1180dc004402700100027003a000a00d0002803200f400b81b48028189c009018d802200c4e0700270018008400580008004)) (.step 55 (.sum 22 19 0x36906e1da1411e8521da1095604e008158020540d6128538462c0111da0406d20f07683a0080c98e02e1da068c90162bc01079800) (.step 47 (.step 52 (.sum 26 22 0xb2801a007985e00841b80b285006121480b284202e2138002856000a15002484a01a21200dc04400420f80b283a0b280d800283207c60b965002602ca0800b281e04e0058117804) (.sum 30 23 0x3e970068037801780ea006e0138014031b8052013801083dc804e3ed00160002805609fe01280fab84603700110075003e013800e81380036000a00d0002803007da00a0987002406a2008804c381c01bc005804e8004)) (.sum 21 20 0x3002f1141b8090a0340520242147a138480b0008560042a0ac1285c08c2c0441141f0120e82406c00830300170120a00d00491000))))) (.step 52 (.sum 25 21 0x1da006803b42105581380040ac00205401ac25008c12016008802584003b41d06d20d800406418e02e76801301da0800ed03c07681806480b047a03015e008079800) (.step 55 (.step 40 (.sum 23 19 0x3ac1422583706484223d09cc901600042b0008540640900b0110f402022583c0c90740ac0e0004180648280c90303d003003401091000) (.step 40 (.sum 12 3 0x850852806) (.step 45 (.sum 22 19 0x11e85a1da1436906e55814876842008158020540d6128538462c0111da0406d20f07683a4820c86f82e1da068c90162bc011cf800) (.step 57 (.sum 24 20 0x22987200105a11e050a9006e11e04223b04e6400580010560010540b904805804447804054803c11e03a0c802805601a00081623b00c00c802177000) (.step 58 (.sum 14 6 0x41d08726148816e018804) (.sum 23 18 0xda43a00285a04e0a009c10a8a4270028560050a82c01286ac230dc04413808009c0e8fa01702701a04202c3ee030004022b9800)))))) (.step 47 (.sum 29 20 0x86802f013801ba0d600d00d10052192002c000201580a2b08c02c0044013801f000200d0001006006480281ed80120192008803db038086801608f8008023e0038399000c0800004) (.step 45 (.sum 21 16 0x1082d1921789c0dd1e84e0042b00215044094328461602209c0f8430644282e090080240380d0049a000) (.step 40 (.sum 21 16 0x10c28002168c90bc4e06e8f427002158010a80084a194230b01104e07c6402e2a8080aa0380d004bb800) (.step 40 (.sum 12 3 0x850852806) (.step 56 (.sum 21 19 0xbc1c0090a00085a3242f1141b8090851e84e0042b0021504d0942e0461602208a0f80907412036320170120680d00495800) (.step 59 (.sum 21 18 0x2200ec008700042d21a1789c0dd1e84e0042b0021506508c2c0441381f2180b8440542201a090080240380d004bc000) (.sum 29 21 0x3200076000402d0002017809c00dd04b006808f40270002015810c0094050d8460160022009c00f8001006806400281e580120190008803cb038012001000480070216003000d00040360000)))))))))) (.step 52 (.sum 24 20 0x9c006802704210484e00085600085400b84c03284602c04402703200083003d82e02702a4e002602702002701e00681607301400801000400e030800) (.step 56 (.sum 29 19 0x35201c20d600d0027004208f40271170016000100ac086804a03c2c2300b001100010068027803003240140f6c00900c9004401ed81c00900080024003800d00040358000) (.step 47 (.step 55 (.step 41 (.sum 12 2 0x852870) (.sum 18 18 0x8148206e0617a006810160084604100103c020e0082c020a1002402088081c02058080c100180804)) (.step 45 (.sum 20 16 0xc705a9c06e1b85ec90707404e5c86a010560105465046580444e03ec803244016ac0105600e37004) (.step 41 (.sum 12 2 0x852870) (.sum 29 21 0xcf8052000402d013801b821700bc000807082580340c80016000100ac050d8460160022009c00f8001006806400281e580120190008803cb038086001608f0008023c0038392000c07f8004)))) (.sum 21 17 0x8685e0083809c10a3d09c280580042b002150b308c2c04413c190de0b8440542201a090080240380d004bc000))))) (.step 33 (.step 55 (.sum 23 20 0xa9a0dc23e1088b027b240580010ac0021502e82402c04447c080a9a0f047c1d0008320020581920a01580d08f81823c01847a020034011da800) (.step 41 (.step 52 (.sum 24 21 0x9c006805105202704204904f00404e06486a00085600085401b84802c04402703a09c03600083206382e4e002602702002701e027018055808006802048800) (.sum 29 19 0x41ac01a011f00a404e006e0434027823e013864800b00008056028ac2300b0011004e007c00080340004018019200a07b60048064802200f6c0e047a002000d00041da8000)) (.step 52 (.sum 24 21 0x9c006805585202704204904f00404e06486a00085600085401b84802c04402703a09c03600083206382e4e002602702002701e02701805100c006802048800) (.sum 29 20 0x81580340472014809c00dc085804f0474027000401a863800b000080560282c2300b0011004e007c00080340004019018e00a07760048063802200eec0e0236003000d00041d68000)))) (.step 41 (.step 52 (.sum 24 19 0x9c006800305202704200404e05806a00085600085401484c03284602c04402783203c82e02702a4e002602702002701e00f816030808009004) (.sum 25 18 0x32400d00dd852013821021a13c11f09c45c05800042b000215017c08c02c044013c1801920a192004806482203240e047a02000d0041da800)) (.step 52 (.sum 24 19 0x9c006803085202704200404e05806a00085600085401484c03284602c04402783203c82e02702a4e002602702002701e00f81600300c009004) (.sum 29 20 0x8358034047a014810d009e07c004e192002c000201580a2b08c02c00440138020004e00e0001006800080320008016019200a07b60048064802200f6c0e023a003000d00041c70000)))))))
  h (by decide +kernel)
theorem row (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 <= 1)
 (nd:u=0 -> 0<n -> 0<g -> n-n%2 <= D /\ (D+e<=0 \/ 8∣D+2*e))
 (no:0<g -> i<=e) (pol:g=0 -> w<=0 \/ 1<= i \/ 2<= a) (src:g=0 -> e=1 -> i+v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g -> r+i<2*g -> w+r<a+2*g -> u=0 /\ 0<n /\
   (a+2*g-w-r<=n \/ 2*g-r-i<=2*n))
 (pay:2229*((g-z)/32-((g-z)/32)%2+2*(z/32))-200*((e+u)%8)<=d)
 (near:u=0 -> 0<n -> 0<g -> (n+e)%8<=1 /\
  2229*((g-z)/32-((g-z)/32)%2+2*(z/32))+800*((n+e)/8-((n+e)/8)%2)-200*e<=d)
 (cuts:ush i r e w g a z u D χ)
 (g0:g=0) (wi:w<=r+i) (zero:w<0 -> -w<=k) (z3:v=1 -> 2<=r/\w<=0/\(w<0 -> 1-w<=k)) (zl:-(k-r+w)<=D \/ k-r+w<=D) :
 0<=201*k+86*r-85*e-68*w-101*g+D+389*i-13*b-573*v+78*χ+d+88*uhd i v r w g := by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 have sn:0<=uhd i v r w g:=by unfold uhd;split <;> simp
 have sm0:=mid.small g0
 by_contra! bad
 have f0 : 0 <= i := by clear * - ii;omega
 have f1 : 0 <= (-b)+i := by clear * - bi;omega
 have f2 : 0 <= b := by clear * - bn;omega
 have f3 : 0 <= v := by clear * - vn;omega
 have f4 : 0 <= 1+(-i)+(-v) := by clear * - iv;omega
 have f5 : 0 <= e := by clear * - en;omega
 have f6 : 0 <= 1+(-e) := by clear * - eu;omega
 have f7 : 0 <= (-2)*((r-e)/2)+(-e)+r := by clear * - er;omega
 have f8 : 0 <= ((r-e)/2) := by clear * - er rn en eu;omega
 have f9 : 0 <= r := by clear * - rn;omega
 have f10 : 0 <= i+k := by clear * - ki;omega
 have f11 : 0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
 have f12 : 0 <= a := by clear * - an;omega
 have f13 : 0 <= z := by clear * - zn;omega
 have f14 : 0 <= (-32)*(g/32)+g := by clear * - gd;omega
 have f15 : 0 <= (32)*(g/32)+(-g) := by clear * - gd;omega
 have f16 : 0 <= (-32)*(z/32)+z := by clear * - zd;omega
 have f17 : 0 <= (32)*(z/32)+(-z) := by clear * - zd;omega
 have f18 : 0 <= (g/32)+(-2)*(((g-z)/32)/2)+(-(z/32)) := by clear * - gd zd;omega
 have f19 : 0 <= 1+(-(g/32))+(2)*(((g-z)/32)/2)+(z/32) := by clear * - gd zd;omega
 have f20 : 0 <= k+(-r)+(-u)+w+z := by clear * - ord;omega
 have f21 : 0 <= (-k)+r+u+(-w)+(-z) := by clear * - ord;omega
 have f22 : 0 <= (-8)*((e+u)/8)+e+u := by clear * - tw;omega
 have f23 : 0 <= 1+(8)*((e+u)/8)+(-e)+(-u) := by clear * - tw;omega
 have f24 : 0 <= D+(-8)*((e+u)/8)+(2)*e+u := by clear * - tw en eu lo;omega
 have f25 : 0 <= 2+D+(8)*((e+u)/8)+(-2)*e+(-u) := by clear * - tw en eu lo;omega
 have f26 : 0 <= (-4458)*(((g-z)/32)/2)+(-1600)*((e+u)/8)+(-4458)*(z/32)+d+(200)*e+(200)*u := by clear * - pay zd;omega
 have f27 : 0 <= xx := by clear * - xn;omega
 have f28 : 0 <= i+r+(-2)*xx := by clear * - xu;omega
 have f29 : 0 <= 1+(-y0) := by clear * - yu;omega
 have f30 : 0 <= (2)*(χ/2)+(-χ) := by clear * - xe;omega
 have f31 : 0 <= (-2)*(χ/2)+χ := by clear * - xe;omega
 have f32 : 0 <= 1+χ+xx := by clear * - xl;omega
 have f33 : (0 <= (-a)+χ+e+(-g)+r+w+(-4)*xx+y0+(-z) \/ 0 <= (-D)+χ+g+(-u)) := by clear * - tie;omega
 have f34 : 0 <= (uhd i v r w g) := by clear * - sn;omega
 have f35 : 0 <= (-g) := by clear * - g0;omega
 have f36 : 0 <= g := by clear * - g0;omega
 have f37 : 0 <= i+r+(-w) := by clear * - wi;omega
 have f38 : 0 <= i+k+w := by clear * - zero ki ii;omega
 have f39 : (0 <= (-v) \/ (0 <= (-2)+r /\ 0 <= (-w))) := by clear * - z3 vn iv ii;omega
 have f40 : (0 <= (-w) \/ (0 <= (-1)+i \/ 0 <= (-2)+a)) := by clear * - pol g0;omega
 have f41 : (0 <= (-e) \/ 0 <= (-i)+(-v)) := by clear * - src g0 eu;omega
 have f42 : 0 <= (-1600)*((e+u)/8)+d+(200)*e+(200)*u := by clear * - pay gd zd g0 zn;omega
 have f43 : 0 <= (-1)+(-D)+(-88)*(uhd i v r w g)+(13)*b+(-78)*χ+(-d)+(85)*e+(101)*g+(-389)*i+(-201)*k+(-86)*r+(573)*v+(68)*w := by clear * - bad;omega
 have f44 : (0 <= (-1)+(-((e+u)/8)) \/ 0 <= ((e+u)/8)) := by clear * - ii;omega
 have f45 : (0 <= (-1)+(-D) \/ 0 <= D) := by clear * - ii;omega
 have f46 : (0 <= (-i) \/ 0 <= (-1)+i) := by clear * - ii;omega
 have f47 : (0 <= (-k) \/ 0 <= (-1)+k) := by clear * - ii;omega
 have f48 : (0 <= (-v) \/ 0 <= (-1)+v) := by clear * - ii;omega
 have f49 : (0 <= (-2)+(-w) \/ 0 <= 1+w) := by clear * - ii;omega
 have f50 : (0 <= 7+(-r) \/ 0 <= (-8)+r) := by clear * - ii;omega
 have f51 : (0 <= 5+(χ/2)+(-χ)+(-i)+(-r) \/ 0 <= (-6)+(-(χ/2))+χ+i+r) := by clear * - ii;omega
 have f52 : (0 <= (-1)+(-(((g-z)/32)/2)) \/ 0 <= (((g-z)/32)/2)) := by clear * - ii;omega
 have f53 : (0 <= (-1)+(-2)*i+(-k)+(2)*v \/ 0 <= (2)*i+k+(-2)*v) := by clear * - ii;omega
 have f54 : (0 <= 4+(-xx) \/ 0 <= (-5)+xx) := by clear * - ii;omega
 have f55 : (0 <= (-1)+(-(χ/2)) \/ 0 <= (χ/2)) := by clear * - ii;omega
 have f56 : (0 <= (-e) \/ 0 <= (-1)+e) := by clear * - ii;omega
 have f57 : (0 <= 2+(-w) \/ 0 <= (-3)+w) := by clear * - ii;omega
 have f58 : (0 <= 1+(-k) \/ 0 <= (-2)+k) := by clear * - ii;omega
 have f59 : (0 <= (-((e+u)/8)) \/ 0 <= (-1)+((e+u)/8)) := by clear * - ii;omega
 exact cert (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf (χ/2)) (.leaf D)) (.branch 3 (.leaf (g/32)) (.branch 4 (.leaf (((g-z)/32)/2)) (.leaf ((r-e)/2))))) (.branch 8 (.branch 6 (.leaf (uhd i v r w g)) (.branch 7 (.leaf ((e+u)/8)) (.leaf (z/32)))) (.branch 9 (.leaf a) (.branch 10 (.leaf b) (.leaf χ))))) (.branch 17 (.branch 14 (.branch 12 (.leaf d) (.branch 13 (.leaf e) (.leaf g))) (.branch 15 (.leaf i) (.branch 16 (.leaf k) (.leaf r)))) (.branch 20 (.branch 18 (.leaf u) (.branch 19 (.leaf v) (.leaf w))) (.branch 21 (.leaf xx) (.branch 22 (.leaf y0) (.leaf z)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨⟨f3,f4⟩,⟨f5,f6⟩⟩⟩,⟨⟨⟨f7,f8⟩,⟨f9,f10⟩⟩,⟨⟨f11,f12⟩,⟨f13,f14⟩⟩⟩⟩,⟨⟨⟨f15,⟨f16,f17⟩⟩,⟨⟨f18,f19⟩,⟨f20,f21⟩⟩⟩,⟨⟨⟨f22,f23⟩,⟨f24,f25⟩⟩,⟨⟨f26,f27⟩,⟨f28,f29⟩⟩⟩⟩⟩,⟨⟨⟨⟨f30,⟨f31,f32⟩⟩,⟨⟨f33,f34⟩,⟨f35,f36⟩⟩⟩,⟨⟨⟨f37,f38⟩,⟨f39,f40⟩⟩,⟨⟨f41,f42⟩,⟨f43,f44⟩⟩⟩⟩,⟨⟨⟨f45,⟨f46,f47⟩⟩,⟨⟨f48,f49⟩,⟨f50,f51⟩⟩⟩,⟨⟨⟨f52,f53⟩,⟨f54,f55⟩⟩,⟨⟨f56,f57⟩,⟨f58,f59⟩⟩⟩⟩⟩⟩
end F74A0
namespace F74A1
open ugQ
private def tbl : Lean.RArray Formula := (.branch 29 (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 13))) (.branch 2 (.leaf (.le (.num 0) (.var 8))) (.leaf (.le (.num 0) (.var 17))))) (.branch 5 (.branch 4 (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 13))) (.neg (.var 17))))) (.leaf (.le (.num 0) (.var 11)))) (.branch 6 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 11))))) (.leaf (.le (.num 0) (.add (.add (.mulL (2) (.var 4)) (.var 11)) (.neg (.var 15)))))))) (.branch 10 (.branch 8 (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 4)) (.neg (.var 11))) (.var 15)))) (.branch 9 (.leaf (.le (.num 0) (.var 4))) (.leaf (.le (.num 0) (.var 15))))) (.branch 12 (.branch 11 (.leaf (.le (.num 0) (.add (.var 13) (.var 14)))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.neg (.var 8)) (.mulL (3) (.var 13))) (.mulL (2) (.var 14))) (.mulL (-4) (.var 17))) (.neg (.var 18)))))) (.branch 13 (.leaf (.le (.num 0) (.var 7))) (.leaf (.le (.num 0) (.var 21))))))) (.branch 21 (.branch 17 (.branch 15 (.leaf (.le (.num 0) (.add (.mulL (32) (.var 2)) (.neg (.var 12))))) (.branch 16 (.leaf (.le (.num 0) (.add (.mulL (-32) (.var 6)) (.var 21)))) (.leaf (.le (.num 0) (.add (.mulL (32) (.var 6)) (.neg (.var 21))))))) (.branch 19 (.branch 18 (.leaf (.le (.num 0) (.add (.add (.add (.num 1) (.neg (.var 2))) (.mulL (2) (.var 3))) (.var 6)))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.var 14) (.neg (.var 15))) (.neg (.var 16))) (.var 18)) (.var 21))))) (.branch 20 (.leaf (.le (.num 0) (.add (.add (.add (.add (.neg (.var 14)) (.var 15)) (.var 16)) (.neg (.var 18))) (.neg (.var 21))))) (.leaf (.le (.num 0) (.add (.num 1) (.var 1))))))) (.branch 25 (.branch 23 (.branch 22 (.leaf (.le (.num 0) (.add (.add (.mulL (-8) (.var 5)) (.var 11)) (.var 16)))) (.leaf (.le (.num 0) (.add (.add (.add (.num 1) (.mulL (8) (.var 5))) (.neg (.var 11))) (.neg (.var 16)))))) (.branch 24 (.leaf (.le (.num 0) (.add (.add (.add (.var 1) (.mulL (-8) (.var 5))) (.mulL (2) (.var 11))) (.var 16)))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.num 2) (.var 1)) (.mulL (8) (.var 5))) (.mulL (-2) (.var 11))) (.neg (.var 16))))))) (.branch 27 (.branch 26 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.mulL (-4458) (.var 3)) (.mulL (-1600) (.var 5))) (.mulL (-4458) (.var 6))) (.var 10)) (.mulL (200) (.var 11))) (.mulL (200) (.var 16))))) (.leaf (.le (.num 0) (.var 19)))) (.branch 28 (.leaf (.le (.num 0) (.add (.add (.var 13) (.var 15)) (.mulL (-2) (.var 19))))) (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 20)))))))))) (.branch 44 (.branch 36 (.branch 32 (.branch 30 (.leaf (.le (.num 0) (.add (.mulL (2) (.var 0)) (.neg (.var 9))))) (.branch 31 (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 0)) (.var 9)))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.var 9)) (.var 19)))))) (.branch 34 (.branch 33 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.var 7)) (.var 9)) (.var 11)) (.neg (.var 12))) (.var 15)) (.var 18)) (.mulL (-4) (.var 19))) (.var 20)) (.neg (.var 21)))) (.le (.num 0) (.add (.add (.add (.neg (.var 1)) (.var 9)) (.var 12)) (.neg (.var 16)))))) (.leaf (.le (.num 0) (.neg (.var 12))))) (.branch 35 (.leaf (.le (.num 0) (.var 12))) (.leaf (.le (.num 0) (.add (.add (.var 13) (.var 15)) (.neg (.var 18)))))))) (.branch 40 (.branch 38 (.branch 37 (.leaf (.le (.num 0) (.add (.add (.var 13) (.var 14)) (.var 18)))) (.leaf (.alt (.le (.num 0) (.neg (.var 17))) (.both (.le (.num 0) (.add (.neg (.num 2)) (.var 15))) (.le (.num 0) (.neg (.var 18))))))) (.branch 39 (.leaf (.le (.num 0) (.add (.add (.add (.mulL (-1600) (.var 5)) (.var 10)) (.mulL (200) (.var 11))) (.mulL (200) (.var 16))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-141) (.var 1))) (.mulL (-141) (.var 9))) (.neg (.var 10))) (.mulL (520) (.var 11))) (.mulL (241) (.var 12))) (.mulL (-948) (.var 13))) (.mulL (-341) (.var 14))) (.mulL (-661) (.var 15))) (.mulL (1211) (.var 17))) (.mulL (325) (.var 18))) (.mulL (129) (.var 21))))))) (.branch 42 (.branch 41 (.leaf (.alt (.le (.num 0) (.neg (.var 21))) (.le (.num 0) (.add (.neg (.num 1)) (.var 21))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 5)))) (.le (.num 0) (.var 5))))) (.branch 43 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 0)))) (.le (.num 0) (.var 0)))) (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 15)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 15))))))))) (.branch 51 (.branch 47 (.branch 45 (.leaf (.alt (.le (.num 0) (.neg (.var 11))) (.le (.num 0) (.add (.neg (.num 1)) (.var 11))))) (.branch 46 (.leaf (.alt (.le (.num 0) (.neg (.var 19))) (.le (.num 0) (.add (.neg (.num 1)) (.var 19))))) (.leaf (.alt (.le (.num 0) (.neg (.var 5))) (.le (.num 0) (.add (.neg (.num 1)) (.var 5))))))) (.branch 49 (.branch 48 (.leaf (.alt (.le (.num 0) (.neg (.var 18))) (.le (.num 0) (.add (.neg (.num 1)) (.var 18))))) (.leaf (.alt (.le (.num 0) (.neg (.var 13))) (.le (.num 0) (.add (.neg (.num 1)) (.var 13)))))) (.branch 50 (.leaf (.alt (.le (.num 0) (.neg (.var 6))) (.le (.num 0) (.add (.neg (.num 1)) (.var 6))))) (.leaf (.alt (.le (.num 0) (.add (.num 3) (.neg (.var 5)))) (.le (.num 0) (.add (.neg (.num 4)) (.var 5)))))))) (.branch 55 (.branch 53 (.branch 52 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 2)) (.neg (.var 3)))) (.le (.num 0) (.add (.num 1) (.var 3))))) (.leaf (.alt (.le (.num 0) (.add (.num 15) (.neg (.var 0)))) (.le (.num 0) (.add (.neg (.num 16)) (.var 0)))))) (.branch 54 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-2) (.var 13))) (.neg (.var 14))) (.mulL (2) (.var 17))) (.var 18))) (.le (.num 0) (.add (.add (.add (.mulL (2) (.var 13)) (.var 14)) (.mulL (-2) (.var 17))) (.neg (.var 18)))))) (.leaf (.alt (.le (.num 0) (.add (.num 29) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 30)) (.var 9))))))) (.branch 57 (.branch 56 (.leaf (.alt (.le (.num 0) (.add (.num 14) (.neg (.var 0)))) (.le (.num 0) (.add (.neg (.num 15)) (.var 0))))) (.leaf (.alt (.le (.num 0) (.add (.num 4) (.neg (.var 5)))) (.le (.num 0) (.add (.neg (.num 5)) (.var 5)))))) (.branch 58 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 14)))) (.le (.num 0) (.var 14)))) (.leaf (.alt (.le (.num 0) (.neg (.var 4))) (.le (.num 0) (.add (.neg (.num 1)) (.var 4)))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 sumFalse c tbl
  (.step 32 (.step 40 (.step 41 (.sum 26 18 0xc5c0148046840000a13800284c13f612021404204680f8046838034e0b88f582c02340a062e02614c8068046818090a0582c9806090a008046800) (.step 37 (.step 42 (.sum 24 18 0x89105421104a0e084000104e00104c17b0460108423f503e44883a0e083803983608d03003b02c05f81a0e08180aa81625b80a0aa802) (.step 43 (.step 44 (.sum 23 15 0x5341604682a25d84aaa80a43ac1400042700084c29a08c1e21082341e04682e1550485400405400708d000) (.step 46 (.step 47 (.sum 22 17 0x7985e2341608d05450e128ec0521781400084e0021307884211a0f04683007609046816b400416800e11a00906800) (.step 48 (.sum 16 11 0x1860185e805c10581056102c1026101a081620040802) (.sum 22 17 0x8d0606701708d058234150a184a0341400084e0021307884211a0f0468301440b0338261bc05a2e01045c0386f002))) (.sum 23 16 0xaa80b82341512ec250eb05000109c002130a682307884208d07811a0c0468150aa8242a00202a00386000508d000))) (.sum 22 15 0x1fa8564681521104a2041400104e0041309a8463c41088d03c2340c03b02c2aa0597b00a2aa0091a000))) (.step 42 (.sum 24 19 0xd830541e184b0ec05216804000084e00084c0ef8445a003e6c183a16803804683001d82410a01a16801804681624300a14380604680224a000) (.sum 22 15 0x11a05426a12e9504a2041400104e004130f10422340f08d0300ec0b0aa8165ec02a110062aa00bc5800)))) (.step 37 (.step 49 (.sum 17 3 0x4018810a00820) (.step 50 (.sum 26 18 0x208019214006206be128046840000213800084c011a120032042011a0e011a034011a0c012182c041009810a01e011a06002b816044405002b802) (.step 51 (.sum 28 21 0xa350066108804a0468040000804e093c046019a844046803811a00340008032046803001d802c9750022006001e04ba81c046801805540160e08010070400e093c00a05540020468000) (.step 52 (.step 44 (.sum 30 21 0x933985804a6c1a2b89006641e40190948c04a07d56100002804e1a3921180652842025360e81f558381f5580d00028032028ac0c00bdd02e083c809015c482007d560600a2b016028ac0080cba800) (.step 43 (.step 53 (.sum 13 5 0x106a42b211902c802) (.step 54 (.step 48 (.step 55 (.step 56 (.sum 18 17 0x4070081b81060021a81856c0188104004110103a040e04034020b00826060781018020281004) (.sum 28 20 0x55400700bdb06e01858600a2b0568b5006625d804a0a55840000804e1f2584602cd84405ed83a0a5583829560340008032046803008d002a0aa8024045a8200a5581820d580a)) (.sum 13 3 0x41b90d883c)) (.step 56 (.step 57 (.sum 33 19 0x10879e1c91db310d5993b00664036e03204036e1284cbb10800045a84e0017142606cd681084cbb107099762034000bc0190997620c0201b70480cc9d820132ec40c4ec57c0413b15f01c1bc0f006) (.sum 25 18 0x3270e47480700ed03077801884bb094046840000427000213006408404683808d01a011a0c020d0580e902607780f011a06006c02001b00e)) (.sum 28 20 0x25d4070046806005ed86a8b5006619fd04a0468040000804e0d5d0460320042046803811a00340008032046803002e282a04ba824045a82004680180f3b010079d80e0d5d00a))) (.sum 35 17 0x265d886c0b53710d4132ec4162546e80330116a006412895509400116a138000094260419328420008900640997620c006f03c160022d402404a8dd0405b04040405b04040704cbb1000))) (.step 53 (.step 56 (.sum 26 18 0x20801c01e486a8500188046840000213800084c00c810804683804680d004683004860b0104026042807804681807260580ff8040726008046800) (.sum 29 20 0x25d40380253615a2d400cc33fa04a046802000040138414f08c0640042046801c08d000d0002006408d003002e2815025d4090116a04008d001802f6c0b0a7d40280bdb00408d0000)) (.sum 21 17 0xaa86a62c2b30018a1109446840004270021307d08c320422341c4680d08d0601d82c0300f11a0620801446800)))) (.sum 28 19 0x8d00688b50066029406415d804a000804e025584808d00460788042046803c00080320468030018582c0052824045a820040001618550100c2a80e0400002067a800))))) (.step 42 (.sum 25 18 0x31700a832f84b10a0280a5410000209c00104c0d202229500f98b807429503804681800ec0b052a0300aa81620800508440181550043c5800) (.step 46 (.sum 22 16 0x8101708d0544281280084e0021300d0481e21084683c11a0c05e02c1020986f0161f4028a18061bc00921800) (.step 49 (.sum 25 16 0xeb0031155017011a0a814d04b0fa825000213800109807884202341e011a0c011a0540aa82407581005a00284bb00c437800) (.step 48 (.step 50 (.sum 26 18 0x20801900178608500188046840000213800084c0286120032042011a0e011a034011a0c012182c041009810a01e011a060086816010e018086802) (.step 58 (.sum 13 4 0x83a212901880a) (.sum 23 18 0x21403a0600642730962341000082700104c0c80842340e11a01a08d03005e0580300904680c0a481642801c8a4018524013ef800))) (.sum 28 20 0x3c58060a350062127804b208004a08d0040001004e01e584208d00382340034001003208d003003b002c8b5002200c001e045a81c08d00180aa8016208000a21100060aa8002))))))) (.step 53 (.sum 22 15 0x24106a11a1000084e002131040462fc108788300520b846826018069990162800287b80666400908800) (.step 58 (.step 37 (.step 45 (.step 42 (.sum 13 4 0x82a216907c83a) (.step 44 (.step 41 (.sum 24 17 0xb1005208d05402f07400084e00084c12e84807884204683c04683017f82c16202612181a06f01601780c08d0080a180606f002) (.step 49 (.sum 25 15 0x7580188aa80a41f505804682a097612800109c00084c0a682301e210808d07804682e05541203ac08015002408d000) (.step 52 (.sum 25 16 0xe903477801881400b025d84a097c20000213800109808d0480d402103a40e81da06008902e097c1303bc07829a02801b012) (.step 50 (.sum 28 18 0x1dac06411a006813fa8584bb004a001004e11a0048223a8460ab584208d003c001003208d0030076582c03b58268b50022045a820045a81c07658140360012) (.step 51 (.sum 28 17 0xa3500660a0005825d804a0468040000804e08d00480e90046073584200080320640030029002804680269750022006001e04ba81c064001401b0012) (.sum 28 17 0x8b50066029406408d00680c2a85825d804a000804e08d0048134a8460788042046803c00080320468030018582c0052824045a820018581401b0012)))))) (.step 49 (.step 41 (.sum 24 15 0xa5405208d05808d05424284a00084e00084c0a804807884204683c04683016802c14a82610a01a14d01401b006) (.step 47 (.sum 24 17 0x3305e0ec052bc006208d05808d05414384a08d06a00084e00084c07884204683c04683001d82405e0202d001016800e0c0000) (.sum 23 17 0x8d05e8c00c410c1602902a0cd84a1900d40761000042700084c09408c2581081481e06403003b04c08c080e30080e300e))) (.sum 22 16 0x30018864058442128a686a11a1000084e0021304a8482fc108788300520b84682601807a0801041003842800)))) (.sum 21 17 0x11405a6ac251021000109c0084c5c8210180f91a06c7583008c17102098c402c270147d0081f40384601462002)) (.sum 13 4 0x42541d101880a)) (.sum 22 17 0x20e0741021000084e0021300d0482e41080603e00c0d8758300460b8408261bc0590700e19c020a18061bc0091e800))))
  h (by decide +kernel)
theorem row (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 <= 1)
 (nd:u=0 -> 0<n -> 0<g -> n-n%2 <= D /\ (D+e<=0 \/ 8∣D+2*e))
 (no:0<g -> i<=e) (pol:g=0 -> w<=0 \/ 1<= i \/ 2<= a) (src:g=0 -> e=1 -> i+v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g -> r+i<2*g -> w+r<a+2*g -> u=0 /\ 0<n /\
   (a+2*g-w-r<=n \/ 2*g-r-i<=2*n))
 (pay:2229*((g-z)/32-((g-z)/32)%2+2*(z/32))-200*((e+u)%8)<=d)
 (near:u=0 -> 0<n -> 0<g -> (n+e)%8<=1 /\
  2229*((g-z)/32-((g-z)/32)%2+2*(z/32))+800*((n+e)/8-((n+e)/8)%2)-200*e<=d)
 (cuts:ush i r e w g a z u D χ)
 (g0:g=0) (wi:w<=r+i) (zero:w<0 -> -w<=k) (z3:v=1 -> 2<=r/\w<=0/\(w<0 -> 1-w<=k)) (zl:-(k-r+w)<=D \/ k-r+w<=D) :
 0<=341*k+661*r-520*e-325*w-241*g+141*D+948*i-1211*v+141*χ+d-129*z := by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 have sn:0<=uhd i v r w g:=by unfold uhd;split <;> simp
 have sm0:=mid.small g0
 by_contra! bad
 have f0 : 0 <= i := by clear * - ii;omega
 have f1 : 0 <= b := by clear * - bn;omega
 have f2 : 0 <= v := by clear * - vn;omega
 have f3 : 0 <= 1+(-i)+(-v) := by clear * - iv;omega
 have f4 : 0 <= e := by clear * - en;omega
 have f5 : 0 <= 1+(-e) := by clear * - eu;omega
 have f6 : 0 <= (2)*((r-e)/2)+e+(-r) := by clear * - er;omega
 have f7 : 0 <= (-2)*((r-e)/2)+(-e)+r := by clear * - er;omega
 have f8 : 0 <= ((r-e)/2) := by clear * - er rn en eu;omega
 have f9 : 0 <= r := by clear * - rn;omega
 have f10 : 0 <= i+k := by clear * - ki;omega
 have f11 : 0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
 have f12 : 0 <= a := by clear * - an;omega
 have f13 : 0 <= z := by clear * - zn;omega
 have f14 : 0 <= (32)*(g/32)+(-g) := by clear * - gd;omega
 have f15 : 0 <= (-32)*(z/32)+z := by clear * - zd;omega
 have f16 : 0 <= (32)*(z/32)+(-z) := by clear * - zd;omega
 have f17 : 0 <= 1+(-(g/32))+(2)*(((g-z)/32)/2)+(z/32) := by clear * - gd zd;omega
 have f18 : 0 <= k+(-r)+(-u)+w+z := by clear * - ord;omega
 have f19 : 0 <= (-k)+r+u+(-w)+(-z) := by clear * - ord;omega
 have f20 : 0 <= 1+D := by clear * - lo;omega
 have f21 : 0 <= (-8)*((e+u)/8)+e+u := by clear * - tw;omega
 have f22 : 0 <= 1+(8)*((e+u)/8)+(-e)+(-u) := by clear * - tw;omega
 have f23 : 0 <= D+(-8)*((e+u)/8)+(2)*e+u := by clear * - tw en eu lo;omega
 have f24 : 0 <= 2+D+(8)*((e+u)/8)+(-2)*e+(-u) := by clear * - tw en eu lo;omega
 have f25 : 0 <= (-4458)*(((g-z)/32)/2)+(-1600)*((e+u)/8)+(-4458)*(z/32)+d+(200)*e+(200)*u := by clear * - pay zd;omega
 have f26 : 0 <= xx := by clear * - xn;omega
 have f27 : 0 <= i+r+(-2)*xx := by clear * - xu;omega
 have f28 : 0 <= 1+(-y0) := by clear * - yu;omega
 have f29 : 0 <= (2)*(χ/2)+(-χ) := by clear * - xe;omega
 have f30 : 0 <= (-2)*(χ/2)+χ := by clear * - xe;omega
 have f31 : 0 <= 1+χ+xx := by clear * - xl;omega
 have f32 : (0 <= (-a)+χ+e+(-g)+r+w+(-4)*xx+y0+(-z) \/ 0 <= (-D)+χ+g+(-u)) := by clear * - tie;omega
 have f33 : 0 <= (-g) := by clear * - g0;omega
 have f34 : 0 <= g := by clear * - g0;omega
 have f35 : 0 <= i+r+(-w) := by clear * - wi;omega
 have f36 : 0 <= i+k+w := by clear * - zero ki ii;omega
 have f37 : (0 <= (-v) \/ (0 <= (-2)+r /\ 0 <= (-w))) := by clear * - z3 vn iv ii;omega
 have f38 : 0 <= (-1600)*((e+u)/8)+d+(200)*e+(200)*u := by clear * - pay gd zd g0 zn;omega
 have f39 : 0 <= (-1)+(-141)*D+(-141)*χ+(-d)+(520)*e+(241)*g+(-948)*i+(-341)*k+(-661)*r+(1211)*v+(325)*w+(129)*z := by clear * - bad;omega
 have f40 : (0 <= (-z) \/ 0 <= (-1)+z) := by clear * - ii;omega
 have f41 : (0 <= (-1)+(-((e+u)/8)) \/ 0 <= ((e+u)/8)) := by clear * - ii;omega
 have f42 : (0 <= (-1)+(-(χ/2)) \/ 0 <= (χ/2)) := by clear * - ii;omega
 have f43 : (0 <= 1+(-r) \/ 0 <= (-2)+r) := by clear * - ii;omega
 have f44 : (0 <= (-e) \/ 0 <= (-1)+e) := by clear * - ii;omega
 have f45 : (0 <= (-xx) \/ 0 <= (-1)+xx) := by clear * - ii;omega
 have f46 : (0 <= (-((e+u)/8)) \/ 0 <= (-1)+((e+u)/8)) := by clear * - ii;omega
 have f47 : (0 <= (-w) \/ 0 <= (-1)+w) := by clear * - ii;omega
 have f48 : (0 <= (-i) \/ 0 <= (-1)+i) := by clear * - ii;omega
 have f49 : (0 <= (-(z/32)) \/ 0 <= (-1)+(z/32)) := by clear * - ii;omega
 have f50 : (0 <= 3+(-((e+u)/8)) \/ 0 <= (-4)+((e+u)/8)) := by clear * - ii;omega
 have f51 : (0 <= (-2)+(-(((g-z)/32)/2)) \/ 0 <= 1+(((g-z)/32)/2)) := by clear * - ii;omega
 have f52 : (0 <= 15+(-(χ/2)) \/ 0 <= (-16)+(χ/2)) := by clear * - ii;omega
 have f53 : (0 <= (-1)+(-2)*i+(-k)+(2)*v+w \/ 0 <= (2)*i+k+(-2)*v+(-w)) := by clear * - ii;omega
 have f54 : (0 <= 29+(-χ) \/ 0 <= (-30)+χ) := by clear * - ii;omega
 have f55 : (0 <= 14+(-(χ/2)) \/ 0 <= (-15)+(χ/2)) := by clear * - ii;omega
 have f56 : (0 <= 4+(-((e+u)/8)) \/ 0 <= (-5)+((e+u)/8)) := by clear * - ii;omega
 have f57 : (0 <= (-1)+(-k) \/ 0 <= k) := by clear * - ii;omega
 have f58 : (0 <= (-((r-e)/2)) \/ 0 <= (-1)+((r-e)/2)) := by clear * - ii;omega
 exact cert (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf (χ/2)) (.leaf D)) (.branch 3 (.leaf (g/32)) (.branch 4 (.leaf (((g-z)/32)/2)) (.leaf ((r-e)/2))))) (.branch 8 (.branch 6 (.leaf ((e+u)/8)) (.branch 7 (.leaf (z/32)) (.leaf a))) (.branch 9 (.leaf b) (.branch 10 (.leaf χ) (.leaf d))))) (.branch 16 (.branch 13 (.branch 12 (.leaf e) (.leaf g)) (.branch 14 (.leaf i) (.branch 15 (.leaf k) (.leaf r)))) (.branch 19 (.branch 17 (.leaf u) (.branch 18 (.leaf v) (.leaf w))) (.branch 20 (.leaf xx) (.branch 21 (.leaf y0) (.leaf z)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨⟨f3,f4⟩,⟨f5,f6⟩⟩⟩,⟨⟨f7,⟨f8,f9⟩⟩,⟨⟨f10,f11⟩,⟨f12,f13⟩⟩⟩⟩,⟨⟨⟨f14,⟨f15,f16⟩⟩,⟨⟨f17,f18⟩,⟨f19,f20⟩⟩⟩,⟨⟨⟨f21,f22⟩,⟨f23,f24⟩⟩,⟨⟨f25,f26⟩,⟨f27,f28⟩⟩⟩⟩⟩,⟨⟨⟨⟨f29,⟨f30,f31⟩⟩,⟨⟨f32,f33⟩,⟨f34,f35⟩⟩⟩,⟨⟨⟨f36,f37⟩,⟨f38,f39⟩⟩,⟨⟨f40,f41⟩,⟨f42,f43⟩⟩⟩⟩,⟨⟨⟨f44,⟨f45,f46⟩⟩,⟨⟨f47,f48⟩,⟨f49,f50⟩⟩⟩,⟨⟨⟨f51,f52⟩,⟨f53,f54⟩⟩,⟨⟨f55,f56⟩,⟨f57,f58⟩⟩⟩⟩⟩⟩
end F74A1
namespace F74T0
open ugQ
private def tbl : Lean.RArray Formula := (.branch 27 (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 15))) (.branch 2 (.leaf (.le (.num 0) (.add (.neg (.var 10)) (.var 15)))) (.leaf (.le (.num 0) (.var 10))))) (.branch 4 (.leaf (.le (.num 0) (.var 20))) (.branch 5 (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 15))) (.neg (.var 20))))) (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 13)))))))) (.branch 9 (.branch 7 (.leaf (.le (.num 0) (.add (.add (.mulL (2) (.var 6)) (.var 13)) (.neg (.var 18))))) (.branch 8 (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 6)) (.neg (.var 13))) (.var 18)))) (.leaf (.le (.num 0) (.var 6))))) (.branch 11 (.branch 10 (.leaf (.le (.num 0) (.add (.var 15) (.var 16)))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.neg (.var 10)) (.mulL (3) (.var 15))) (.mulL (2) (.var 16))) (.mulL (-4) (.var 20))) (.neg (.var 21)))))) (.branch 12 (.leaf (.le (.num 0) (.var 9))) (.leaf (.le (.num 0) (.var 23))))))) (.branch 20 (.branch 16 (.branch 14 (.leaf (.le (.num 0) (.add (.mulL (32) (.var 2)) (.neg (.var 14))))) (.branch 15 (.leaf (.le (.num 0) (.add (.mulL (32) (.var 8)) (.neg (.var 23))))) (.leaf (.le (.num 0) (.add (.add (.add (.num 1) (.neg (.var 2))) (.mulL (2) (.var 3))) (.var 8)))))) (.branch 18 (.branch 17 (.leaf (.le (.num 0) (.add (.add (.add (.add (.var 16) (.neg (.var 18))) (.neg (.var 19))) (.var 21)) (.var 23)))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.neg (.var 16)) (.var 18)) (.var 19)) (.neg (.var 21))) (.neg (.var 23)))))) (.branch 19 (.leaf (.le (.num 0) (.add (.add (.var 15) (.var 18)) (.mulL (-2) (.var 22))))) (.leaf (.le (.num 0) (.add (.mulL (2) (.var 0)) (.neg (.var 11)))))))) (.branch 23 (.branch 21 (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 0)) (.var 11)))) (.branch 22 (.leaf (.le (.num 0) (.add (.add (.num 1) (.var 11)) (.var 22)))) (.leaf (.le (.num 0) (.var 7))))) (.branch 25 (.branch 24 (.leaf (.le (.num 0) (.add (.neg (.num 32)) (.var 14)))) (.leaf (.le (.num 0) (.add (.neg (.num 1)) (.var 2))))) (.branch 26 (.leaf (.le (.num 0) (.neg (.var 23)))) (.leaf (.le (.num 0) (.add (.var 13) (.neg (.var 15)))))))))) (.branch 41 (.branch 34 (.branch 30 (.branch 28 (.leaf (.le (.num 0) (.add (.var 13) (.neg (.var 20))))) (.branch 29 (.leaf (.le (.num 0) (.add (.add (.add (.add (.var 7) (.mulL (-2) (.var 15))) (.mulL (-2) (.var 18))) (.mulL (4) (.var 20))) (.var 21)))) (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.neg (.var 9)) (.mulL (-2) (.var 14))) (.var 17)) (.var 18)) (.var 21))) (.le (.num 0) (.add (.add (.add (.mulL (-2) (.var 14)) (.var 15)) (.mulL (2) (.var 17))) (.var 18))))))) (.branch 32 (.branch 31 (.leaf (.le (.num 0) (.add (.add (.add (.var 1) (.neg (.var 14))) (.var 15)) (.var 18)))) (.leaf (.alt (.le (.num 0) (.neg (.var 20))) (.le (.num 0) (.add (.neg (.num 2)) (.var 18)))))) (.branch 33 (.leaf (.le (.num 0) (.neg (.var 19)))) (.leaf (.le (.num 0) (.var 19)))))) (.branch 37 (.branch 35 (.leaf (.le (.num 0) (.add (.add (.mulL (-8) (.var 4)) (.var 13)) (.var 17)))) (.branch 36 (.leaf (.le (.num 0) (.add (.add (.add (.num 1) (.mulL (8) (.var 4))) (.neg (.var 13))) (.neg (.var 17))))) (.leaf (.le (.num 0) (.add (.var 4) (.mulL (-2) (.var 5))))))) (.branch 39 (.branch 38 (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 4))) (.mulL (2) (.var 5))))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.var 1)) (.neg (.var 17)))))) (.branch 40 (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL (-4458) (.var 3)) (.mulL (-1600) (.var 5))) (.mulL (-4458) (.var 8))) (.var 12)) (.mulL (200) (.var 13))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.neg (.var 1))) (.mulL (-88) (.var 7))) (.mulL (13) (.var 10))) (.mulL (-78) (.var 11))) (.neg (.var 12))) (.mulL (85) (.var 13))) (.mulL (101) (.var 14))) (.mulL (-389) (.var 15))) (.mulL (-201) (.var 16))) (.mulL (-86) (.var 18))) (.mulL (573) (.var 20))) (.mulL (68) (.var 21))))))))) (.branch 48 (.branch 44 (.branch 42 (.leaf (.alt (.le (.num 0) (.add (.num 5) (.neg (.var 4)))) (.le (.num 0) (.add (.neg (.num 6)) (.var 4))))) (.branch 43 (.leaf (.alt (.le (.num 0) (.neg (.var 7))) (.le (.num 0) (.add (.neg (.num 1)) (.var 7))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 0)))) (.le (.num 0) (.var 0)))))) (.branch 46 (.branch 45 (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 5)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 5))))) (.leaf (.alt (.le (.num 0) (.neg (.var 3))) (.le (.num 0) (.add (.neg (.num 1)) (.var 3)))))) (.branch 47 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 16)))) (.le (.num 0) (.var 16)))) (.leaf (.alt (.le (.num 0) (.neg (.var 15))) (.le (.num 0) (.add (.neg (.num 1)) (.var 15)))))))) (.branch 51 (.branch 49 (.leaf (.alt (.le (.num 0) (.neg (.var 13))) (.le (.num 0) (.add (.neg (.num 1)) (.var 13))))) (.branch 50 (.leaf (.alt (.le (.num 0) (.neg (.var 21))) (.le (.num 0) (.add (.neg (.num 1)) (.var 21))))) (.leaf (.alt (.le (.num 0) (.neg (.var 6))) (.le (.num 0) (.add (.neg (.num 1)) (.var 6))))))) (.branch 53 (.branch 52 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 3)) (.neg (.var 11)))) (.le (.num 0) (.add (.num 2) (.var 11))))) (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 21)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 21)))))) (.branch 54 (.leaf (.alt (.le (.num 0) (.add (.num 2) (.neg (.var 16)))) (.le (.num 0) (.add (.neg (.num 3)) (.var 16))))) (.leaf (.alt (.le (.num 0) (.neg (.var 20))) (.le (.num 0) (.add (.neg (.num 1)) (.var 20)))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 sumFalse c tbl
  (.step 29 (.sum 28 23 0x65003a0010050001004e001004c320004a064004605f804004ac0388b50030065002e00d402c04e002a027002405f80228b5001e045a81c0a52818065001609440140b9000a1170008087400414dc000) (.step 31 (.step 41 (.step 42 (.step 43 (.sum 16 15 0xe0563054803e204030380834702a702638242022201810141010080e1004) (.step 44 (.sum 19 15 0x1001600c2a0083e0407480128202301040030700e0d8041a0402e0204404060040a00804) (.step 45 (.sum 27 21 0x3cb005a64000b013801580b702a11d803e00100a0002013810e020000803c085c07009c00a010e011640001e02750380c800681ab40c043201423a002023a00381e500207e6000) (.sum 28 21 0x8b5005a320005804e00561900052096803e019003a0008050000804e0320046000803c02c002c0270028045a81c045a818022001402080120230010011800e04b000a01b80040228000)))) (.step 44 (.sum 29 22 0x21e000b017c003e05d001d00040140002009c001004c5cc002505cc011804a00800580038022801b004400d116a006010f002e0270015009c009004a00448b5001e022d40e01aaa0600ee002806a0004) (.step 43 (.step 45 (.step 46 (.sum 14 11 0x185c210883420c882020510102039008c018804) (.step 47 (.sum 27 21 0x8805e79600b45c8015990002c0e0803e00100a00020138094020000803c058007038000a85c801307000240250045900007809d40e032001a04c50300ee00504740050350004) (.sum 27 21 0x100005e16500b8f2c016990002c1ce803e00100a00020138270020000803c058007009c00a809c01204e0022c80003c04ea07019000d061a8180840020084003836c0050068002))) (.sum 28 20 0x8b5005a02c005408e803e019003a0008050000804e190004a03200460020042000803c027002a01380240020020045a81c043a818024001401a801205c800a01d800400f0000)) (.step 45 (.step 48 (.sum 29 21 0x10b80605b0802d03a801592c000b008400540a0c01f00060140003009c0208042000c01e01d400a004100412c0001e01d7c0e02580068034f03008680140a00008028000380e600080b28000) (.step 49 (.sum 27 21 0xb280620b100c0f2c016827002b320005839d007c0020140004027064804200100780b000e0286c1902700280c90041900007809d40e032001a39c002039c00380340011138000) (.sum 27 21 0x67806279600b4138015990002c056803e00100a000201382bc020000803c058007009c00a02bc011640001e02750380c8006835940c05e00140ac00200ac003831c0050578004))) (.sum 28 21 0x8b5005a04e0056320005802c00541900052096803e019003a0008050000804e0320046000803c0270028045a81c045a818022001402080120230010011800e04b000a01b80040228000))))) (.sum 29 23 0x116a0148704007c01e583a001002800080138c80009403cb0460250020000800f0160007009c002a02700120128008a2d4003c08b501c045a80d035540601dc00282a750100a9d40702a6a0281a80008131a800)) (.step 45 (.step 50 (.sum 13 4 0x83220f901880a) (.step 49 (.step 44 (.sum 30 22 0xbac00160165006206a000e8001005000040138001004c69e0012834f004603240108058003808c800d808358320cc2a0b804e002a009c00900c9002022d40078045a81c0116a06816b0008003400081c40000) (.step 51 (.sum 27 22 0xd40033328005816500c4fac0168004028000804e001009801001200040220648042058007014560c8e780150e780240c90041940007809940e032801a11e001473a00200340011fb0000) (.sum 27 22 0x138033328005816500c473c0191f5802d0008050001009c002013002002400080440c900840b000e02c401b05158320c90041940007809940e032801a1cf001c5d8002003400128a0000))) (.step 44 (.sum 29 22 0x21e000b00ba003a0008028000401380020098b98004a0b98023009401000b0007005600360aa5417013800a804e0048025002245a800f0116a07008b503406aa81803b800a05ac00200d4000815a0000) (.step 52 (.step 51 (.sum 27 22 0xd400330b2806865000b0fac0168004028000804e001009801001200040220648042058007014560c8e780150e780240c90041940007809940e032801a11e001473a00200340011fb0000) (.step 53 (.step 48 (.sum 27 20 0x1fe00c009c019990002c0e0006479600b40020140004027012804000100780b000e070401b0128022c80003c04ea07019000d026281807700281c000381a80020678000) (.step 54 (.sum 28 22 0x1ce806c058806002700660b2806832800581cf00648b5005a0008050000804e000804c00400480008044064804202c00380648032013282e06480208b5001e045a81a0e7800e00680021140000) (.sum 14 6 0xe1b106a21888146020804))) (.sum 27 21 0xe7806a04e00ccca001601a80313eb005a00100a000201380040260040048001008820c010016001c0830022ca0003c04ca07019400d096281811e001473a00200340012e28000))) (.sum 30 22 0xe7901a15e0005800fe0191a8d005a000700e80038050000e0138003804c0bac01001340038044400a808880240bac008abc0001e0226607015e001a0dd260602d54014007f00383c5c00a054200202a7c004))))) (.sum 29 20 0xd0f802d006d00f809780740018050000c02700060130960009409600460104021021000b00ea005403a802401040100343e070160f030086801408ac005050600200e6000816f4000))))
  h (by decide +kernel)
theorem row (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 <= 1)
 (nd:u=0 -> 0<n -> 0<g -> n-n%2 <= D /\ (D+e<=0 \/ 8∣D+2*e))
 (no:0<g -> i<=e) (pol:g=0 -> w<=0 \/ 1<= i \/ 2<= a) (src:g=0 -> e=1 -> i+v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g -> r+i<2*g -> w+r<a+2*g -> u=0 /\ 0<n /\
   (a+2*g-w-r<=n \/ 2*g-r-i<=2*n))
 (pay:2229*((g-z)/32-((g-z)/32)%2+2*(z/32))-200*((e+u)%8)<=d)
 (near:u=0 -> 0<n -> 0<g -> (n+e)%8<=1 /\
  2229*((g-z)/32-((g-z)/32)%2+2*(z/32))+800*((n+e)/8-((n+e)/8)%2)-200*e<=d)
 (cuts:ush i r e w g a z u D χ)
 (ge:4<=g) (zz:z=0) (ve:v=1 -> e=1) (kn:k=r-w) (lg:g-D<=r+i) (vr:v=1 -> 2<=r) (un:u=0) (np:0<n) (nv:a+2*g-w-r<=n \/ 2*g-r-i<=2*n) :
 0<=201*k+86*r-85*e-68*w-101*g+D+389*i-13*b-573*v+78*χ+d+88*uhd i v r w g := by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 have sn:0<=uhd i v r w g:=by unfold uhd;split <;> simp
 have gp:0<g:=by omega
 have sg:2*r-w+2*i-4*v<=uhd i v r w g:=by unfold uhd;rw [if_neg gp.ne'];exact le_max_right _ _
 obtain ⟨nd1,nd2⟩:=nd un np gp
 obtain ⟨near1,near2⟩:=near un np gp
 by_contra! bad
 have f0 : 0 <= i := by clear * - ii;omega
 have f1 : 0 <= (-b)+i := by clear * - bi;omega
 have f2 : 0 <= b := by clear * - bn;omega
 have f3 : 0 <= v := by clear * - vn;omega
 have f4 : 0 <= 1+(-i)+(-v) := by clear * - iv;omega
 have f5 : 0 <= 1+(-e) := by clear * - eu;omega
 have f6 : 0 <= (2)*((r-e)/2)+e+(-r) := by clear * - er;omega
 have f7 : 0 <= (-2)*((r-e)/2)+(-e)+r := by clear * - er;omega
 have f8 : 0 <= ((r-e)/2) := by clear * - er rn en eu;omega
 have f9 : 0 <= i+k := by clear * - ki;omega
 have f10 : 0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
 have f11 : 0 <= a := by clear * - an;omega
 have f12 : 0 <= z := by clear * - zn;omega
 have f13 : 0 <= (32)*(g/32)+(-g) := by clear * - gd;omega
 have f14 : 0 <= (32)*(z/32)+(-z) := by clear * - zd;omega
 have f15 : 0 <= 1+(-(g/32))+(2)*(((g-z)/32)/2)+(z/32) := by clear * - gd zd;omega
 have f16 : 0 <= k+(-r)+(-u)+w+z := by clear * - ord;omega
 have f17 : 0 <= (-k)+r+u+(-w)+(-z) := by clear * - ord;omega
 have f18 : 0 <= i+r+(-2)*xx := by clear * - xu;omega
 have f19 : 0 <= (2)*(χ/2)+(-χ) := by clear * - xe;omega
 have f20 : 0 <= (-2)*(χ/2)+χ := by clear * - xe;omega
 have f21 : 0 <= 1+χ+xx := by clear * - xl;omega
 have f22 : 0 <= (uhd i v r w g) := by clear * - sn;omega
 have f23 : 0 <= (-32)+g := by clear * - ge gd;omega
 have f24 : 0 <= (-1)+(g/32) := by clear * - ge gd;omega
 have f25 : 0 <= (-z) := by clear * - zz;omega
 have f26 : 0 <= e+(-i) := by clear * - ge no;omega
 have f27 : 0 <= e+(-v) := by clear * - ve vn iv ii en;omega
 have f28 : 0 <= (uhd i v r w g)+(-2)*i+(-2)*r+(4)*v+w := by clear * - sg;omega
 have f29 : (0 <= (-a)+(-2)*g+n+r+w \/ 0 <= (-2)*g+i+(2)*n+r) := by clear * - nv;omega
 have f30 : 0 <= D+(-g)+i+r := by clear * - lg;omega
 have f31 : (0 <= (-v) \/ 0 <= (-2)+r) := by clear * - vr ii vn iv;omega
 have f32 : 0 <= (-u) := by clear * - un;omega
 have f33 : 0 <= u := by clear * - un;omega
 have f34 : 0 <= (-8)*((n+e)/8)+e+n := by clear * - np near1;omega
 have f35 : 0 <= 1+(8)*((n+e)/8)+(-e)+(-n) := by clear * - np near1;omega
 have f36 : 0 <= ((n+e)/8)+(-2)*(((n+e)/8)/2) := by clear * - np near1;omega
 have f37 : 0 <= 1+(-((n+e)/8))+(2)*(((n+e)/8)/2) := by clear * - np near1;omega
 have f38 : 0 <= 1+D+(-n) := by clear * - nd1;omega
 have f39 : 0 <= (-4458)*(((g-z)/32)/2)+(-1600)*(((n+e)/8)/2)+(-4458)*(z/32)+d+(200)*e := by clear * - near2 zd;omega
 have f40 : 0 <= (-1)+(-D)+(-88)*(uhd i v r w g)+(13)*b+(-78)*χ+(-d)+(85)*e+(101)*g+(-389)*i+(-201)*k+(-86)*r+(573)*v+(68)*w := by clear * - bad;omega
 have f41 : (0 <= 5+(-((n+e)/8)) \/ 0 <= (-6)+((n+e)/8)) := by clear * - ii;omega
 have f42 : (0 <= (-(uhd i v r w g)) \/ 0 <= (-1)+(uhd i v r w g)) := by clear * - ii;omega
 have f43 : (0 <= (-1)+(-(χ/2)) \/ 0 <= (χ/2)) := by clear * - ii;omega
 have f44 : (0 <= 1+(-(((n+e)/8)/2)) \/ 0 <= (-2)+(((n+e)/8)/2)) := by clear * - ii;omega
 have f45 : (0 <= (-(((g-z)/32)/2)) \/ 0 <= (-1)+(((g-z)/32)/2)) := by clear * - ii;omega
 have f46 : (0 <= (-1)+(-k) \/ 0 <= k) := by clear * - ii;omega
 have f47 : (0 <= (-i) \/ 0 <= (-1)+i) := by clear * - ii;omega
 have f48 : (0 <= (-e) \/ 0 <= (-1)+e) := by clear * - ii;omega
 have f49 : (0 <= (-w) \/ 0 <= (-1)+w) := by clear * - ii;omega
 have f50 : (0 <= (-((r-e)/2)) \/ 0 <= (-1)+((r-e)/2)) := by clear * - ii;omega
 have f51 : (0 <= (-3)+(-χ) \/ 0 <= 2+χ) := by clear * - ii;omega
 have f52 : (0 <= 1+(-w) \/ 0 <= (-2)+w) := by clear * - ii;omega
 have f53 : (0 <= 2+(-k) \/ 0 <= (-3)+k) := by clear * - ii;omega
 have f54 : (0 <= (-v) \/ 0 <= (-1)+v) := by clear * - ii;omega
 exact cert (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf (χ/2)) (.branch 2 (.leaf D) (.leaf (g/32)))) (.branch 4 (.leaf (((g-z)/32)/2)) (.branch 5 (.leaf ((n+e)/8)) (.leaf (((n+e)/8)/2))))) (.branch 9 (.branch 7 (.leaf ((r-e)/2)) (.branch 8 (.leaf (uhd i v r w g)) (.leaf (z/32)))) (.branch 10 (.leaf a) (.branch 11 (.leaf b) (.leaf χ))))) (.branch 18 (.branch 15 (.branch 13 (.leaf d) (.branch 14 (.leaf e) (.leaf g))) (.branch 16 (.leaf i) (.branch 17 (.leaf k) (.leaf n)))) (.branch 21 (.branch 19 (.leaf r) (.branch 20 (.leaf u) (.leaf v))) (.branch 22 (.leaf w) (.branch 23 (.leaf xx) (.leaf z)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨⟨f9,f10⟩,⟨f11,f12⟩⟩⟩⟩,⟨⟨⟨f13,⟨f14,f15⟩⟩,⟨⟨f16,f17⟩,⟨f18,f19⟩⟩⟩,⟨⟨f20,⟨f21,f22⟩⟩,⟨⟨f23,f24⟩,⟨f25,f26⟩⟩⟩⟩⟩,⟨⟨⟨⟨f27,⟨f28,f29⟩⟩,⟨⟨f30,f31⟩,⟨f32,f33⟩⟩⟩,⟨⟨f34,⟨f35,f36⟩⟩,⟨⟨f37,f38⟩,⟨f39,f40⟩⟩⟩⟩,⟨⟨⟨f41,⟨f42,f43⟩⟩,⟨⟨f44,f45⟩,⟨f46,f47⟩⟩⟩,⟨⟨f48,⟨f49,f50⟩⟩,⟨⟨f51,f52⟩,⟨f53,f54⟩⟩⟩⟩⟩⟩
end F74T0
namespace F74T1
open ugQ
private def tbl : Lean.RArray Formula := (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 14))) (.branch 2 (.leaf (.le (.num 0) (.var 9))) (.leaf (.le (.num 0) (.var 19))))) (.branch 4 (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 14))) (.neg (.var 19))))) (.branch 5 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 12))))) (.leaf (.le (.num 0) (.add (.add (.mulL (2) (.var 6)) (.var 12)) (.neg (.var 17)))))))) (.branch 9 (.branch 7 (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 6)) (.neg (.var 12))) (.var 17)))) (.branch 8 (.leaf (.le (.num 0) (.add (.neg (.var 12)) (.var 17)))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.neg (.var 9)) (.mulL (3) (.var 14))) (.mulL (2) (.var 15))) (.mulL (-4) (.var 19))) (.neg (.var 20))))))) (.branch 10 (.leaf (.le (.num 0) (.var 8))) (.branch 11 (.leaf (.le (.num 0) (.var 22))) (.leaf (.le (.num 0) (.add (.mulL (32) (.var 2)) (.neg (.var 13))))))))) (.branch 18 (.branch 15 (.branch 13 (.leaf (.le (.num 0) (.add (.mulL (-32) (.var 7)) (.var 22)))) (.branch 14 (.leaf (.le (.num 0) (.add (.mulL (32) (.var 7)) (.neg (.var 22))))) (.leaf (.le (.num 0) (.add (.add (.add (.num 1) (.neg (.var 2))) (.mulL (2) (.var 3))) (.var 7)))))) (.branch 16 (.leaf (.le (.num 0) (.add (.add (.add (.add (.var 15) (.neg (.var 17))) (.neg (.var 18))) (.var 20)) (.var 22)))) (.branch 17 (.leaf (.le (.num 0) (.add (.add (.add (.add (.neg (.var 15)) (.var 17)) (.var 18)) (.neg (.var 20))) (.neg (.var 22))))) (.leaf (.le (.num 0) (.add (.add (.var 14) (.var 17)) (.mulL (-2) (.var 21)))))))) (.branch 21 (.branch 19 (.leaf (.le (.num 0) (.add (.mulL (2) (.var 0)) (.neg (.var 10))))) (.branch 20 (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 0)) (.var 10)))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.var 10)) (.var 21)))))) (.branch 22 (.leaf (.le (.num 0) (.add (.neg (.num 32)) (.var 13)))) (.branch 23 (.leaf (.le (.num 0) (.neg (.var 22)))) (.leaf (.le (.num 0) (.add (.var 12) (.neg (.var 14)))))))))) (.branch 36 (.branch 30 (.branch 27 (.branch 25 (.leaf (.le (.num 0) (.add (.var 12) (.neg (.var 19))))) (.branch 26 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.neg (.var 8)) (.mulL (-2) (.var 13))) (.var 16)) (.var 17)) (.var 20))) (.le (.num 0) (.add (.add (.add (.mulL (-2) (.var 13)) (.var 14)) (.mulL (2) (.var 16))) (.var 17))))) (.leaf (.le (.num 0) (.add (.add (.add (.var 1) (.neg (.var 13))) (.var 14)) (.var 17)))))) (.branch 28 (.leaf (.alt (.le (.num 0) (.neg (.var 19))) (.le (.num 0) (.add (.neg (.num 2)) (.var 17))))) (.branch 29 (.leaf (.le (.num 0) (.neg (.var 18)))) (.leaf (.le (.num 0) (.var 18)))))) (.branch 33 (.branch 31 (.leaf (.le (.num 0) (.add (.add (.mulL (-8) (.var 4)) (.var 12)) (.var 16)))) (.branch 32 (.leaf (.le (.num 0) (.add (.add (.add (.num 1) (.mulL (8) (.var 4))) (.neg (.var 12))) (.neg (.var 16))))) (.leaf (.le (.num 0) (.add (.var 4) (.mulL (-2) (.var 5))))))) (.branch 34 (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 4))) (.mulL (2) (.var 5))))) (.branch 35 (.leaf (.le (.num 0) (.add (.add (.num 1) (.var 1)) (.neg (.var 16))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL (-4458) (.var 3)) (.mulL (-1600) (.var 5))) (.mulL (-4458) (.var 7))) (.var 11)) (.mulL (200) (.var 12))))))))) (.branch 42 (.branch 39 (.branch 37 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-141) (.var 1))) (.mulL (-141) (.var 10))) (.neg (.var 11))) (.mulL (520) (.var 12))) (.mulL (241) (.var 13))) (.mulL (-948) (.var 14))) (.mulL (-341) (.var 15))) (.mulL (-661) (.var 17))) (.mulL (1211) (.var 19))) (.mulL (325) (.var 20))) (.mulL (129) (.var 22))))) (.branch 38 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 15)))) (.le (.num 0) (.var 15)))) (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 5)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 5))))))) (.branch 40 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 3)) (.neg (.var 10)))) (.le (.num 0) (.add (.num 2) (.var 10))))) (.branch 41 (.leaf (.alt (.le (.num 0) (.neg (.var 6))) (.le (.num 0) (.add (.neg (.num 1)) (.var 6))))) (.leaf (.alt (.le (.num 0) (.neg (.var 3))) (.le (.num 0) (.add (.neg (.num 1)) (.var 3)))))))) (.branch 45 (.branch 43 (.leaf (.alt (.le (.num 0) (.add (.num 31) (.neg (.var 16)))) (.le (.num 0) (.add (.neg (.num 32)) (.var 16))))) (.branch 44 (.leaf (.alt (.le (.num 0) (.neg (.var 14))) (.le (.num 0) (.add (.neg (.num 1)) (.var 14))))) (.leaf (.alt (.le (.num 0) (.neg (.var 21))) (.le (.num 0) (.add (.neg (.num 1)) (.var 21))))))) (.branch 46 (.leaf (.alt (.le (.num 0) (.neg (.var 20))) (.le (.num 0) (.add (.neg (.num 1)) (.var 20))))) (.branch 47 (.leaf (.alt (.le (.num 0) (.neg (.var 12))) (.le (.num 0) (.add (.neg (.num 1)) (.var 12))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 0)))) (.le (.num 0) (.var 0))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 sumFalse c tbl
  (.step 25 (.sum 29 22 0x5a6006400300480018023069c01112c0008412c003e18b801c0e8fe0a834e00500d3802218b8010687c00701a1f0340d0f8161327c0a0b4c00487160020101800e3214004016200180a7000838b0002) (.step 27 (.step 37 (.sum 14 10 0x612883a20b882c20788102039006c010802) (.step 38 (.sum 30 21 0x2de0004c028400d81e7803200040120001004602340111a1000420d0800f8067003801c800b8323a82a023400a00468022019c00808b5001c0116a068045a81600aea0500de0010028800180de0002) (.step 39 (.sum 29 21 0x533504e45a80260678012895c006c0ab583200100240008011823400881e5804201e581f056000e0c9aa050326a8220ac001045a80070116a03408b5016070a80a04c80040ac6a0101320002) (.step 40 (.step 41 (.step 42 (.sum 28 20 0x5c100544c80050640004c29a004a4bb00362e0803200100480010046145003808d00345a2a82a08d0028046802214500208b5001c045a81a045a816109a814264000a5340008) (.step 43 (.step 44 (.step 45 (.step 46 (.step 47 (.sum 13 4 0x82f2161050824) (.sum 28 19 0x11a005e121b05c013f85a7960052640004c15da03600100480010046059b03808d003408d0026059b020c80001c027501a06400160d758101ae500e0d758020a0f800)) (.sum 27 18 0x23402e14d005a08d00b0f2c014990002625d80360010090002011855401d04680341aeb05811a00a055400f640001c02750340c80058d740071938000)) (.sum 14 11 0x185a615a05040e1020405081040290088010802)) (.sum 13 6 0x20b08568282089014808)) (.sum 29 19 0x6db015808d00a956b00521900026053401284bb006c00080480004023011a011014500700468028011a011028a0081e200038032d81803c400b00bca050109801c0e34008))) (.sum 28 19 0x8b500520a180360190032000804800080461900042032003e03380380468034046802802340220338020045a81a038a81406f0010094400e0a1c00806f000200a4000)) (.sum 29 21 0x761505008d002722d4013050c006c0ab583200100240008011823400881e5804201e581f033800e019c004116a001c045a80d022d40580aea0281bc00101d8540606caa0203780004188a800))))) (.step 40 (.sum 13 4 0x82820d9014808) (.step 38 (.sum 30 21 0x2de0004c079e00c800100480004011808d004468400108342003e019c00e00508030008600b8323a82a023400a00468022019c00808b5001c0116a068045a81600aea0500de001003ca00180de0002) (.step 39 (.sum 29 21 0x647504e45a802602ad60c80040090002004608d002207960108079607c0ce00383b0a8140ec2a08819c004116a001c045a80d022d40580aea0281bc00102b1a8040a180018378000405e0000) (.step 41 (.sum 29 21 0x156b005202340271e20013045c00a000080480004023011a01104680080046803c019c01c028600c007fb0580338020788000e00cb60600f1002c06f001008b800604e400200de000408d0000) (.sum 28 19 0x8b50052046804e1b5805003c40320008048000804604680441900042032003e03380380a180300338020045a81a038a81406f00100dac00c0fcc00806f0002050c000)))))))
  h (by decide +kernel)
theorem row (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 <= 1)
 (nd:u=0 -> 0<n -> 0<g -> n-n%2 <= D /\ (D+e<=0 \/ 8∣D+2*e))
 (no:0<g -> i<=e) (pol:g=0 -> w<=0 \/ 1<= i \/ 2<= a) (src:g=0 -> e=1 -> i+v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g -> r+i<2*g -> w+r<a+2*g -> u=0 /\ 0<n /\
   (a+2*g-w-r<=n \/ 2*g-r-i<=2*n))
 (pay:2229*((g-z)/32-((g-z)/32)%2+2*(z/32))-200*((e+u)%8)<=d)
 (near:u=0 -> 0<n -> 0<g -> (n+e)%8<=1 /\
  2229*((g-z)/32-((g-z)/32)%2+2*(z/32))+800*((n+e)/8-((n+e)/8)%2)-200*e<=d)
 (cuts:ush i r e w g a z u D χ)
 (ge:4<=g) (zz:z=0) (ve:v=1 -> e=1) (kn:k=r-w) (lg:g-D<=r+i) (vr:v=1 -> 2<=r) (un:u=0) (np:0<n) (nv:a+2*g-w-r<=n \/ 2*g-r-i<=2*n) :
 0<=341*k+661*r-520*e-325*w-241*g+141*D+948*i-1211*v+141*χ+d-129*z := by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 have sn:0<=uhd i v r w g:=by unfold uhd;split <;> simp
 have gp:0<g:=by omega
 have sg:2*r-w+2*i-4*v<=uhd i v r w g:=by unfold uhd;rw [if_neg gp.ne'];exact le_max_right _ _
 obtain ⟨nd1,nd2⟩:=nd un np gp
 obtain ⟨near1,near2⟩:=near un np gp
 by_contra! bad
 have f0 : 0 <= i := by clear * - ii;omega
 have f1 : 0 <= b := by clear * - bn;omega
 have f2 : 0 <= v := by clear * - vn;omega
 have f3 : 0 <= 1+(-i)+(-v) := by clear * - iv;omega
 have f4 : 0 <= 1+(-e) := by clear * - eu;omega
 have f5 : 0 <= (2)*((r-e)/2)+e+(-r) := by clear * - er;omega
 have f6 : 0 <= (-2)*((r-e)/2)+(-e)+r := by clear * - er;omega
 have f7 : 0 <= (-e)+r := by clear * - er rn en eu;omega
 have f8 : 0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
 have f9 : 0 <= a := by clear * - an;omega
 have f10 : 0 <= z := by clear * - zn;omega
 have f11 : 0 <= (32)*(g/32)+(-g) := by clear * - gd;omega
 have f12 : 0 <= (-32)*(z/32)+z := by clear * - zd;omega
 have f13 : 0 <= (32)*(z/32)+(-z) := by clear * - zd;omega
 have f14 : 0 <= 1+(-(g/32))+(2)*(((g-z)/32)/2)+(z/32) := by clear * - gd zd;omega
 have f15 : 0 <= k+(-r)+(-u)+w+z := by clear * - ord;omega
 have f16 : 0 <= (-k)+r+u+(-w)+(-z) := by clear * - ord;omega
 have f17 : 0 <= i+r+(-2)*xx := by clear * - xu;omega
 have f18 : 0 <= (2)*(χ/2)+(-χ) := by clear * - xe;omega
 have f19 : 0 <= (-2)*(χ/2)+χ := by clear * - xe;omega
 have f20 : 0 <= 1+χ+xx := by clear * - xl;omega
 have f21 : 0 <= (-32)+g := by clear * - ge gd;omega
 have f22 : 0 <= (-z) := by clear * - zz;omega
 have f23 : 0 <= e+(-i) := by clear * - ge no;omega
 have f24 : 0 <= e+(-v) := by clear * - ve vn iv ii en;omega
 have f25 : (0 <= (-a)+(-2)*g+n+r+w \/ 0 <= (-2)*g+i+(2)*n+r) := by clear * - nv;omega
 have f26 : 0 <= D+(-g)+i+r := by clear * - lg;omega
 have f27 : (0 <= (-v) \/ 0 <= (-2)+r) := by clear * - vr ii vn iv;omega
 have f28 : 0 <= (-u) := by clear * - un;omega
 have f29 : 0 <= u := by clear * - un;omega
 have f30 : 0 <= (-8)*((n+e)/8)+e+n := by clear * - np near1;omega
 have f31 : 0 <= 1+(8)*((n+e)/8)+(-e)+(-n) := by clear * - np near1;omega
 have f32 : 0 <= ((n+e)/8)+(-2)*(((n+e)/8)/2) := by clear * - np near1;omega
 have f33 : 0 <= 1+(-((n+e)/8))+(2)*(((n+e)/8)/2) := by clear * - np near1;omega
 have f34 : 0 <= 1+D+(-n) := by clear * - nd1;omega
 have f35 : 0 <= (-4458)*(((g-z)/32)/2)+(-1600)*(((n+e)/8)/2)+(-4458)*(z/32)+d+(200)*e := by clear * - near2 zd;omega
 have f36 : 0 <= (-1)+(-141)*D+(-141)*χ+(-d)+(520)*e+(241)*g+(-948)*i+(-341)*k+(-661)*r+(1211)*v+(325)*w+(129)*z := by clear * - bad;omega
 have f37 : (0 <= (-1)+(-k) \/ 0 <= k) := by clear * - ii;omega
 have f38 : (0 <= 1+(-(((n+e)/8)/2)) \/ 0 <= (-2)+(((n+e)/8)/2)) := by clear * - ii;omega
 have f39 : (0 <= (-3)+(-χ) \/ 0 <= 2+χ) := by clear * - ii;omega
 have f40 : (0 <= (-((r-e)/2)) \/ 0 <= (-1)+((r-e)/2)) := by clear * - ii;omega
 have f41 : (0 <= (-(((g-z)/32)/2)) \/ 0 <= (-1)+(((g-z)/32)/2)) := by clear * - ii;omega
 have f42 : (0 <= 31+(-n) \/ 0 <= (-32)+n) := by clear * - ii;omega
 have f43 : (0 <= (-i) \/ 0 <= (-1)+i) := by clear * - ii;omega
 have f44 : (0 <= (-xx) \/ 0 <= (-1)+xx) := by clear * - ii;omega
 have f45 : (0 <= (-w) \/ 0 <= (-1)+w) := by clear * - ii;omega
 have f46 : (0 <= (-e) \/ 0 <= (-1)+e) := by clear * - ii;omega
 have f47 : (0 <= (-1)+(-(χ/2)) \/ 0 <= (χ/2)) := by clear * - ii;omega
 exact cert (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf (χ/2)) (.leaf D)) (.branch 3 (.leaf (g/32)) (.branch 4 (.leaf (((g-z)/32)/2)) (.leaf ((n+e)/8))))) (.branch 8 (.branch 6 (.leaf (((n+e)/8)/2)) (.branch 7 (.leaf ((r-e)/2)) (.leaf (z/32)))) (.branch 9 (.leaf a) (.branch 10 (.leaf b) (.leaf χ))))) (.branch 17 (.branch 14 (.branch 12 (.leaf d) (.branch 13 (.leaf e) (.leaf g))) (.branch 15 (.leaf i) (.branch 16 (.leaf k) (.leaf n)))) (.branch 20 (.branch 18 (.leaf r) (.branch 19 (.leaf u) (.leaf v))) (.branch 21 (.leaf w) (.branch 22 (.leaf xx) (.leaf z)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨f9,⟨f10,f11⟩⟩⟩⟩,⟨⟨⟨f12,⟨f13,f14⟩⟩,⟨f15,⟨f16,f17⟩⟩⟩,⟨⟨f18,⟨f19,f20⟩⟩,⟨f21,⟨f22,f23⟩⟩⟩⟩⟩,⟨⟨⟨⟨f24,⟨f25,f26⟩⟩,⟨f27,⟨f28,f29⟩⟩⟩,⟨⟨f30,⟨f31,f32⟩⟩,⟨f33,⟨f34,f35⟩⟩⟩⟩,⟨⟨⟨f36,⟨f37,f38⟩⟩,⟨f39,⟨f40,f41⟩⟩⟩,⟨⟨f42,⟨f43,f44⟩⟩,⟨f45,⟨f46,f47⟩⟩⟩⟩⟩⟩
end F74T1
namespace F74L0
open ugQ
private def tbl : Lean.RArray Formula := (.branch 28 (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 15))) (.branch 2 (.leaf (.le (.num 0) (.add (.neg (.var 10)) (.var 15)))) (.leaf (.le (.num 0) (.var 10))))) (.branch 5 (.branch 4 (.leaf (.le (.num 0) (.var 19))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 15))) (.neg (.var 19)))))) (.branch 6 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 13))))) (.leaf (.le (.num 0) (.add (.add (.mulL (2) (.var 4)) (.var 13)) (.neg (.var 17)))))))) (.branch 10 (.branch 8 (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 4)) (.neg (.var 13))) (.var 17)))) (.branch 9 (.leaf (.le (.num 0) (.add (.add (.add (.add (.neg (.var 10)) (.mulL (3) (.var 15))) (.mulL (2) (.var 16))) (.mulL (-4) (.var 19))) (.neg (.var 20))))) (.leaf (.le (.num 0) (.var 9))))) (.branch 12 (.branch 11 (.leaf (.le (.num 0) (.var 23))) (.leaf (.le (.num 0) (.add (.mulL (32) (.var 2)) (.neg (.var 14)))))) (.branch 13 (.leaf (.le (.num 0) (.add (.mulL (32) (.var 8)) (.neg (.var 23))))) (.leaf (.le (.num 0) (.add (.add (.add (.num 1) (.neg (.var 2))) (.mulL (2) (.var 3))) (.var 8)))))))) (.branch 21 (.branch 17 (.branch 15 (.leaf (.le (.num 0) (.add (.add (.add (.add (.var 16) (.neg (.var 17))) (.neg (.var 18))) (.var 20)) (.var 23)))) (.branch 16 (.leaf (.le (.num 0) (.add (.add (.add (.add (.neg (.var 16)) (.var 17)) (.var 18)) (.neg (.var 20))) (.neg (.var 23))))) (.leaf (.le (.num 0) (.add (.num 1) (.var 1)))))) (.branch 19 (.branch 18 (.leaf (.le (.num 0) (.add (.add (.mulL (-8) (.var 6)) (.var 13)) (.var 18)))) (.leaf (.le (.num 0) (.add (.add (.add (.num 1) (.mulL (8) (.var 6))) (.neg (.var 13))) (.neg (.var 18)))))) (.branch 20 (.leaf (.le (.num 0) (.add (.add (.add (.add (.num 2) (.var 1)) (.mulL (8) (.var 6))) (.mulL (-2) (.var 13))) (.neg (.var 18))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.mulL (-4458) (.var 3)) (.mulL (-1600) (.var 6))) (.mulL (-4458) (.var 8))) (.var 12)) (.mulL (200) (.var 13))) (.mulL (200) (.var 18)))))))) (.branch 24 (.branch 22 (.leaf (.le (.num 0) (.add (.add (.var 15) (.var 17)) (.mulL (-2) (.var 21))))) (.branch 23 (.leaf (.le (.num 0) (.var 22))) (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 22))))))) (.branch 26 (.branch 25 (.leaf (.le (.num 0) (.add (.mulL (2) (.var 0)) (.neg (.var 11))))) (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 0)) (.var 11))))) (.branch 27 (.leaf (.le (.num 0) (.add (.add (.num 1) (.var 11)) (.var 21)))) (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 7)) (.var 21))))))))) (.branch 42 (.branch 35 (.branch 31 (.branch 29 (.leaf (.alt (.le (.num 0) (.neg (.var 21))) (.alt (.le (.num 0) (.add (.neg (.var 14)) (.var 21))) (.alt (.le (.num 0) (.add (.mulL (2) (.var 7)) (.neg (.var 21)))) (.le (.num 0) (.add (.add (.neg (.num 1)) (.neg (.var 11))) (.neg (.var 21)))))))) (.branch 30 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.var 1)) (.var 9)) (.neg (.var 13))) (.mulL (2) (.var 14))) (.neg (.var 17))) (.neg (.var 18))) (.neg (.var 20))) (.mulL (4) (.var 21))) (.neg (.var 22))) (.var 23))) (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.var 9) (.neg (.var 11))) (.neg (.var 13))) (.var 14)) (.neg (.var 17))) (.neg (.var 20))) (.mulL (4) (.var 21))) (.neg (.var 22))) (.var 23))))) (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.var 9)) (.var 11)) (.var 13)) (.neg (.var 14))) (.var 17)) (.var 20)) (.mulL (-4) (.var 21))) (.var 22)) (.neg (.var 23)))) (.le (.num 0) (.add (.add (.add (.neg (.var 1)) (.var 11)) (.var 14)) (.neg (.var 18)))))))) (.branch 33 (.branch 32 (.leaf (.le (.num 0) (.var 5))) (.leaf (.le (.num 0) (.add (.neg (.num 32)) (.var 14))))) (.branch 34 (.leaf (.le (.num 0) (.add (.neg (.num 1)) (.var 2)))) (.leaf (.le (.num 0) (.neg (.var 23))))))) (.branch 38 (.branch 36 (.leaf (.le (.num 0) (.add (.var 13) (.neg (.var 15))))) (.branch 37 (.leaf (.le (.num 0) (.add (.var 13) (.neg (.var 19))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.var 5) (.mulL (-2) (.var 15))) (.mulL (-2) (.var 17))) (.mulL (4) (.var 19))) (.var 20)))))) (.branch 40 (.branch 39 (.leaf (.le (.num 0) (.add (.add (.add (.var 9) (.mulL (2) (.var 14))) (.neg (.var 17))) (.neg (.var 20))))) (.leaf (.le (.num 0) (.add (.add (.add (.neg (.var 9)) (.mulL (-2) (.var 14))) (.var 17)) (.var 20))))) (.branch 41 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.num 2) (.mulL (-2) (.var 13))) (.mulL (4) (.var 14))) (.mulL (5) (.var 15))) (.mulL (4) (.var 17))) (.mulL (-5) (.var 20))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.neg (.var 1))) (.mulL (-88) (.var 5))) (.mulL (13) (.var 10))) (.mulL (-78) (.var 11))) (.neg (.var 12))) (.mulL (85) (.var 13))) (.mulL (101) (.var 14))) (.mulL (-389) (.var 15))) (.mulL (-201) (.var 16))) (.mulL (-86) (.var 17))) (.mulL (573) (.var 19))) (.mulL (68) (.var 20))))))))) (.branch 49 (.branch 45 (.branch 43 (.leaf (.alt (.le (.num 0) (.add (.num 6) (.neg (.var 21)))) (.le (.num 0) (.add (.neg (.num 7)) (.var 21))))) (.branch 44 (.leaf (.alt (.le (.num 0) (.add (.num 3) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 4)) (.var 7))))) (.leaf (.alt (.le (.num 0) (.add (.num 5) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 6)) (.var 6))))))) (.branch 47 (.branch 46 (.leaf (.alt (.le (.num 0) (.add (.num 10) (.neg (.var 4)))) (.le (.num 0) (.add (.neg (.num 11)) (.var 4))))) (.leaf (.alt (.le (.num 0) (.neg (.var 3))) (.le (.num 0) (.add (.neg (.num 1)) (.var 3)))))) (.branch 48 (.leaf (.alt (.le (.num 0) (.neg (.var 15))) (.le (.num 0) (.add (.neg (.num 1)) (.var 15))))) (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.add (.num 15) (.var 0)) (.neg (.var 11))) (.neg (.var 13))) (.neg (.var 14))) (.mulL (2) (.var 21)))) (.le (.num 0) (.add (.add (.add (.add (.add (.neg (.num 16)) (.neg (.var 0))) (.var 11)) (.var 13)) (.var 14)) (.mulL (-2) (.var 21))))))))) (.branch 52 (.branch 50 (.leaf (.alt (.le (.num 0) (.neg (.var 13))) (.le (.num 0) (.add (.neg (.num 1)) (.var 13))))) (.branch 51 (.leaf (.alt (.le (.num 0) (.add (.num 23) (.neg (.var 17)))) (.le (.num 0) (.add (.neg (.num 24)) (.var 17))))) (.leaf (.alt (.le (.num 0) (.neg (.var 19))) (.le (.num 0) (.add (.neg (.num 1)) (.var 19))))))) (.branch 54 (.branch 53 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 1)))) (.le (.num 0) (.var 1)))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 2)) (.neg (.var 0)))) (.le (.num 0) (.add (.num 1) (.var 0)))))) (.branch 55 (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 2)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 2))))) (.leaf (.alt (.le (.num 0) (.add (.num 11) (.neg (.var 4)))) (.le (.num 0) (.add (.neg (.num 12)) (.var 4)))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 sumFalse c tbl
  (.step 29 (.step 30 (.sum 29 21 0xea003c075001d000c0148266009c08d804ad0f8021013401000f5007c0030028076801305ac00901d4003da1f001a0687c0c06ebe05026600241a280100090005098c00202f700083258000) (.sum 29 20 0x75001e000c0148266009c08d804ad0f8021013401000f5007c0030028076801305ac00901d4003da1f001a0687c0c06ebe05026600241a280100090005098c00202f700083258000)) (.step 42 (.sum 14 9 0x285420e884e2120844210083420b0806) (.step 30 (.step 28 (.sum 12 2 0x838854) (.step 28 (.sum 30 21 0xe980038061800f0005005200de0140186004c06e00128b974840061800b8440002a001400a000500260f8c0092b89001a0571206015c48160b8920501f680100aec0028a37000806d60010a070000) (.step 28 (.step 43 (.sum 13 3 0x4159070854) (.step 44 (.step 45 (.sum 16 14 0x505a8058184e30401024101e101418120810280c180a180838060804) (.step 46 (.step 47 (.step 48 (.sum 13 9 0x106041e213109084041920b9028806) (.step 49 (.sum 28 23 0xbf806204e00608b5005c1fc005813800560008052043804e02c004a086804804c284009c0036027003000080280a38024000802003f801e8b5001a045a81603f80140438012052001004b80040248000) (.step 50 (.step 51 (.sum 30 24 0x13ce81980f07862d0f8017047f905a12d60160750005603a800f0003005202b9e130108004a0ea000d80ea002e000c00a000300260baec090096b01ed0f800681a1f0160602c05003b881205e3604023fc80e0e1940102347802) (.sum 16 13 0x206628641062185e8058184e30401024101e1014181208100804)) (.step 52 (.sum 30 23 0x2ebb06808ff219343e005c12d60160750005603a800f0003005202b9e130108004a067181203a8003603a800b800300280bbac098096b01ed0f800681a1f0160602c05003b881205e3604035740080547601058bb800) (.step 53 (.sum 28 24 0xe6506a00080688b5005c1fc00584d1405609a283c0008052056a84c02c004a268a036073283009a282e00080280a3802403f801e8b5001a045a8160d9a81404380120520010085280a086800804b80040ab0000) (.step 55 (.sum 13 4 0x837219101880a) (.sum 27 21 0xe1006e09c00d400201a1f5802e094005800100a40b001282c4024027003200100501da009009400f650001a02650300ca005812d40a03b80100e1001c22000201a80020f00000))))))) (.sum 30 24 0x2062417b43e005c11fe41684b580581d4001580ea003c000c01480ae784c042001280f078460ea000d80ea002e000c00a000300260baec090096b01ed0f800681a1f0160602c05003b881205e3604023fc80e13ce8020151d804)) (.sum 30 22 0xae240170034805a05600160027003c000a014806ac04e037000f809c0034009c00b80028028000a009821c802400ac007815c481806b92050091c0120443004001a400e02cf0028155800803c100101efc000))) (.step 54 (.sum 33 23 0x4dd0c01b0711000b015f00056015f001e000240148045800a00157004c00f00c2200c6000f815f0006c02be002e00048014000240088001200400711001c272e800d009cba060185a002c01670012043a000505094002000ea000416810000) (.sum 33 21 0x12e31006c015f001e000b40148021700a00832004e07bc001f02be000d0057c005c002d00280016801308bec00930fa200340c3e88180166800b03bf2205015e0002411aa801007b580050783c00201ec3000828370000)))) (.step 54 (.sum 17 9 0x1006c041c020f050a8084c0417020581028080a) (.sum 33 21 0x12e31006c015f001e000b40148021700a00832004e07bc001f02be000d0057c005c002d00280016801308bec00930fa200340c3e88180166800b03bf2205015e0002411aa801007b580050783c00201ec3000828370000))))) (.sum 29 20 0x75001e000c0148266009c08d804a08efc2001ea00f800600500ed00260b5801203a8007b43e00340d0f8180687c0b06ebe05026600241a280100090005098c00202f700083258000))))
  h (by decide +kernel)
theorem row (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 <= 1)
 (nd:u=0 -> 0<n -> 0<g -> n-n%2 <= D /\ (D+e<=0 \/ 8∣D+2*e))
 (no:0<g -> i<=e) (pol:g=0 -> w<=0 \/ 1<= i \/ 2<= a) (src:g=0 -> e=1 -> i+v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g -> r+i<2*g -> w+r<a+2*g -> u=0 /\ 0<n /\
   (a+2*g-w-r<=n \/ 2*g-r-i<=2*n))
 (pay:2229*((g-z)/32-((g-z)/32)%2+2*(z/32))-200*((e+u)%8)<=d)
 (near:u=0 -> 0<n -> 0<g -> (n+e)%8<=1 /\
  2229*((g-z)/32-((g-z)/32)%2+2*(z/32))+800*((n+e)/8-((n+e)/8)%2)-200*e<=d)
 (cuts:ush i r e w g a z u D χ)
 (ge:4<=g) (zz:z=0) (ve:v=1 -> e=1) (wm:w=2*g+a-r) (wp:5*w<=4*g+4*r-2*e+5*i+2) (wv:g<=r \/ w<=2*r+i-4*v) (va:g<=r \/ (v=1 -> a=1)) :
 0<=201*k+86*r-85*e-68*w-101*g+D+389*i-13*b-573*v+78*χ+d+88*uhd i v r w g := by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 have sn:0<=uhd i v r w g:=by unfold uhd;split <;> simp
 have gp:0<g:=by omega
 have sg:2*r-w+2*i-4*v<=uhd i v r w g:=by unfold uhd;rw [if_neg gp.ne'];exact le_max_right _ _
 by_contra! bad
 have f0 : 0 <= i := by clear * - ii;omega
 have f1 : 0 <= (-b)+i := by clear * - bi;omega
 have f2 : 0 <= b := by clear * - bn;omega
 have f3 : 0 <= v := by clear * - vn;omega
 have f4 : 0 <= 1+(-i)+(-v) := by clear * - iv;omega
 have f5 : 0 <= 1+(-e) := by clear * - eu;omega
 have f6 : 0 <= (2)*((r-e)/2)+e+(-r) := by clear * - er;omega
 have f7 : 0 <= (-2)*((r-e)/2)+(-e)+r := by clear * - er;omega
 have f8 : 0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
 have f9 : 0 <= a := by clear * - an;omega
 have f10 : 0 <= z := by clear * - zn;omega
 have f11 : 0 <= (32)*(g/32)+(-g) := by clear * - gd;omega
 have f12 : 0 <= (32)*(z/32)+(-z) := by clear * - zd;omega
 have f13 : 0 <= 1+(-(g/32))+(2)*(((g-z)/32)/2)+(z/32) := by clear * - gd zd;omega
 have f14 : 0 <= k+(-r)+(-u)+w+z := by clear * - ord;omega
 have f15 : 0 <= (-k)+r+u+(-w)+(-z) := by clear * - ord;omega
 have f16 : 0 <= 1+D := by clear * - lo;omega
 have f17 : 0 <= (-8)*((e+u)/8)+e+u := by clear * - tw;omega
 have f18 : 0 <= 1+(8)*((e+u)/8)+(-e)+(-u) := by clear * - tw;omega
 have f19 : 0 <= 2+D+(8)*((e+u)/8)+(-2)*e+(-u) := by clear * - tw en eu lo;omega
 have f20 : 0 <= (-4458)*(((g-z)/32)/2)+(-1600)*((e+u)/8)+(-4458)*(z/32)+d+(200)*e+(200)*u := by clear * - pay zd;omega
 have f21 : 0 <= i+r+(-2)*xx := by clear * - xu;omega
 have f22 : 0 <= y0 := by clear * - yn;omega
 have f23 : 0 <= 1+(-y0) := by clear * - yu;omega
 have f24 : 0 <= (2)*(χ/2)+(-χ) := by clear * - xe;omega
 have f25 : 0 <= (-2)*(χ/2)+χ := by clear * - xe;omega
 have f26 : 0 <= 1+χ+xx := by clear * - xl;omega
 have f27 : 0 <= (-2)*(xx/2)+xx := by clear * - xn;omega
 have f28 : (0 <= (-xx) \/ (0 <= (-g)+xx \/ (0 <= (2)*(xx/2)+(-xx) \/ 0 <= (-1)+(-χ)+(-xx)))) := by clear * - odd;omega
 have f29 : (0 <= (-D)+a+(-e)+(2)*g+(-r)+(-u)+(-w)+(4)*xx+(-y0)+z \/ 0 <= a+(-χ)+(-e)+g+(-r)+(-w)+(4)*xx+(-y0)+z) := by clear * - tie;omega
 have f30 : (0 <= (-a)+χ+e+(-g)+r+w+(-4)*xx+y0+(-z) \/ 0 <= (-D)+χ+g+(-u)) := by clear * - tie;omega
 have f31 : 0 <= (uhd i v r w g) := by clear * - sn;omega
 have f32 : 0 <= (-32)+g := by clear * - ge gd;omega
 have f33 : 0 <= (-1)+(g/32) := by clear * - ge gd;omega
 have f34 : 0 <= (-z) := by clear * - zz;omega
 have f35 : 0 <= e+(-i) := by clear * - ge no;omega
 have f36 : 0 <= e+(-v) := by clear * - ve vn iv ii en;omega
 have f37 : 0 <= (uhd i v r w g)+(-2)*i+(-2)*r+(4)*v+w := by clear * - sg;omega
 have f38 : 0 <= a+(2)*g+(-r)+(-w) := by clear * - wm;omega
 have f39 : 0 <= (-a)+(-2)*g+r+w := by clear * - wm;omega
 have f40 : 0 <= 2+(-2)*e+(4)*g+(5)*i+(4)*r+(-5)*w := by clear * - wp;omega
 have f41 : 0 <= (-1)+(-D)+(-88)*(uhd i v r w g)+(13)*b+(-78)*χ+(-d)+(85)*e+(101)*g+(-389)*i+(-201)*k+(-86)*r+(573)*v+(68)*w := by clear * - bad;omega
 have f42 : (0 <= 6+(-xx) \/ 0 <= (-7)+xx) := by clear * - ii;omega
 have f43 : (0 <= 3+(-(xx/2)) \/ 0 <= (-4)+(xx/2)) := by clear * - ii;omega
 have f44 : (0 <= 5+(-((e+u)/8)) \/ 0 <= (-6)+((e+u)/8)) := by clear * - ii;omega
 have f45 : (0 <= 10+(-((r-e)/2)) \/ 0 <= (-11)+((r-e)/2)) := by clear * - ii;omega
 have f46 : (0 <= (-(((g-z)/32)/2)) \/ 0 <= (-1)+(((g-z)/32)/2)) := by clear * - ii;omega
 have f47 : (0 <= (-i) \/ 0 <= (-1)+i) := by clear * - ii;omega
 have f48 : (0 <= 15+(χ/2)+(-χ)+(-e)+(-g)+(2)*xx \/ 0 <= (-16)+(-(χ/2))+χ+e+g+(-2)*xx) := by clear * - ii;omega
 have f49 : (0 <= (-e) \/ 0 <= (-1)+e) := by clear * - ii;omega
 have f50 : (0 <= 23+(-r) \/ 0 <= (-24)+r) := by clear * - ii;omega
 have f51 : (0 <= (-v) \/ 0 <= (-1)+v) := by clear * - ii;omega
 have f52 : (0 <= (-1)+(-D) \/ 0 <= D) := by clear * - ii;omega
 have f53 : (0 <= (-2)+(-(χ/2)) \/ 0 <= 1+(χ/2)) := by clear * - ii;omega
 have f54 : (0 <= 1+(-(g/32)) \/ 0 <= (-2)+(g/32)) := by clear * - ii;omega
 have f55 : (0 <= 11+(-((r-e)/2)) \/ 0 <= (-12)+((r-e)/2)) := by clear * - ii;omega
 exact cert (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf (χ/2)) (.branch 2 (.leaf D) (.leaf (g/32)))) (.branch 4 (.leaf (((g-z)/32)/2)) (.branch 5 (.leaf ((r-e)/2)) (.leaf (uhd i v r w g))))) (.branch 9 (.branch 7 (.leaf ((e+u)/8)) (.branch 8 (.leaf (xx/2)) (.leaf (z/32)))) (.branch 10 (.leaf a) (.branch 11 (.leaf b) (.leaf χ))))) (.branch 18 (.branch 15 (.branch 13 (.leaf d) (.branch 14 (.leaf e) (.leaf g))) (.branch 16 (.leaf i) (.branch 17 (.leaf k) (.leaf r)))) (.branch 21 (.branch 19 (.leaf u) (.branch 20 (.leaf v) (.leaf w))) (.branch 22 (.leaf xx) (.branch 23 (.leaf y0) (.leaf z)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨⟨f3,f4⟩,⟨f5,f6⟩⟩⟩,⟨⟨f7,⟨f8,f9⟩⟩,⟨⟨f10,f11⟩,⟨f12,f13⟩⟩⟩⟩,⟨⟨⟨f14,⟨f15,f16⟩⟩,⟨⟨f17,f18⟩,⟨f19,f20⟩⟩⟩,⟨⟨f21,⟨f22,f23⟩⟩,⟨⟨f24,f25⟩,⟨f26,f27⟩⟩⟩⟩⟩,⟨⟨⟨⟨f28,⟨f29,f30⟩⟩,⟨⟨f31,f32⟩,⟨f33,f34⟩⟩⟩,⟨⟨f35,⟨f36,f37⟩⟩,⟨⟨f38,f39⟩,⟨f40,f41⟩⟩⟩⟩,⟨⟨⟨f42,⟨f43,f44⟩⟩,⟨⟨f45,f46⟩,⟨f47,f48⟩⟩⟩,⟨⟨f49,⟨f50,f51⟩⟩,⟨⟨f52,f53⟩,⟨f54,f55⟩⟩⟩⟩⟩⟩
end F74L0
namespace F74L1
open ugQ
private def tbl : Lean.RArray Formula := (.branch 26 (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 14))) (.branch 2 (.leaf (.le (.num 0) (.var 9))) (.leaf (.le (.num 0) (.var 18))))) (.branch 4 (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 14))) (.neg (.var 18))))) (.branch 5 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 12))))) (.leaf (.le (.num 0) (.add (.add (.mulL (2) (.var 4)) (.var 12)) (.neg (.var 16)))))))) (.branch 9 (.branch 7 (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 4)) (.neg (.var 12))) (.var 16)))) (.branch 8 (.leaf (.le (.num 0) (.add (.add (.add (.add (.neg (.var 9)) (.mulL (3) (.var 14))) (.mulL (2) (.var 15))) (.mulL (-4) (.var 18))) (.neg (.var 19))))) (.leaf (.le (.num 0) (.var 8))))) (.branch 11 (.branch 10 (.leaf (.le (.num 0) (.var 22))) (.leaf (.le (.num 0) (.add (.mulL (32) (.var 2)) (.neg (.var 13)))))) (.branch 12 (.leaf (.le (.num 0) (.add (.mulL (-32) (.var 7)) (.var 22)))) (.leaf (.le (.num 0) (.add (.mulL (32) (.var 7)) (.neg (.var 22))))))))) (.branch 19 (.branch 16 (.branch 14 (.leaf (.le (.num 0) (.add (.add (.add (.num 1) (.neg (.var 2))) (.mulL (2) (.var 3))) (.var 7)))) (.branch 15 (.leaf (.le (.num 0) (.add (.add (.add (.add (.var 15) (.neg (.var 16))) (.neg (.var 17))) (.var 19)) (.var 22)))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.neg (.var 15)) (.var 16)) (.var 17)) (.neg (.var 19))) (.neg (.var 22))))))) (.branch 17 (.leaf (.le (.num 0) (.add (.num 1) (.var 1)))) (.branch 18 (.leaf (.le (.num 0) (.add (.add (.mulL (-8) (.var 5)) (.var 12)) (.var 17)))) (.leaf (.le (.num 0) (.add (.add (.add (.num 1) (.mulL (8) (.var 5))) (.neg (.var 12))) (.neg (.var 17)))))))) (.branch 22 (.branch 20 (.leaf (.le (.num 0) (.add (.add (.add (.add (.num 2) (.var 1)) (.mulL (8) (.var 5))) (.mulL (-2) (.var 12))) (.neg (.var 17))))) (.branch 21 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.mulL (-4458) (.var 3)) (.mulL (-1600) (.var 5))) (.mulL (-4458) (.var 7))) (.var 11)) (.mulL (200) (.var 12))) (.mulL (200) (.var 17))))) (.leaf (.le (.num 0) (.add (.add (.var 14) (.var 16)) (.mulL (-2) (.var 20))))))) (.branch 24 (.branch 23 (.leaf (.le (.num 0) (.var 21))) (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 21)))))) (.branch 25 (.leaf (.le (.num 0) (.add (.mulL (2) (.var 0)) (.neg (.var 10))))) (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 0)) (.var 10))))))))) (.branch 39 (.branch 32 (.branch 29 (.branch 27 (.leaf (.le (.num 0) (.add (.add (.num 1) (.var 10)) (.var 20)))) (.branch 28 (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 6)) (.var 20)))) (.leaf (.alt (.le (.num 0) (.neg (.var 20))) (.alt (.le (.num 0) (.add (.neg (.var 13)) (.var 20))) (.alt (.le (.num 0) (.add (.mulL (2) (.var 6)) (.neg (.var 20)))) (.le (.num 0) (.add (.add (.neg (.num 1)) (.neg (.var 10))) (.neg (.var 20)))))))))) (.branch 30 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.var 1)) (.var 8)) (.neg (.var 12))) (.mulL (2) (.var 13))) (.neg (.var 16))) (.neg (.var 17))) (.neg (.var 19))) (.mulL (4) (.var 20))) (.neg (.var 21))) (.var 22))) (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.var 8) (.neg (.var 10))) (.neg (.var 12))) (.var 13)) (.neg (.var 16))) (.neg (.var 19))) (.mulL (4) (.var 20))) (.neg (.var 21))) (.var 22))))) (.branch 31 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.var 8)) (.var 10)) (.var 12)) (.neg (.var 13))) (.var 16)) (.var 19)) (.mulL (-4) (.var 20))) (.var 21)) (.neg (.var 22)))) (.le (.num 0) (.add (.add (.add (.neg (.var 1)) (.var 10)) (.var 13)) (.neg (.var 17)))))) (.leaf (.le (.num 0) (.add (.neg (.num 32)) (.var 13))))))) (.branch 35 (.branch 33 (.leaf (.le (.num 0) (.add (.neg (.num 1)) (.var 2)))) (.branch 34 (.leaf (.le (.num 0) (.neg (.var 22)))) (.leaf (.le (.num 0) (.add (.var 12) (.neg (.var 14))))))) (.branch 37 (.branch 36 (.leaf (.le (.num 0) (.add (.var 12) (.neg (.var 18))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 13)) (.var 16))) (.le (.num 0) (.add (.add (.add (.var 14) (.mulL (2) (.var 16))) (.mulL (-4) (.var 18))) (.neg (.var 19))))))) (.branch 38 (.leaf (.le (.num 0) (.add (.add (.add (.var 8) (.mulL (2) (.var 13))) (.neg (.var 16))) (.neg (.var 19))))) (.leaf (.le (.num 0) (.add (.add (.add (.neg (.var 8)) (.mulL (-2) (.var 13))) (.var 16)) (.var 19)))))))) (.branch 46 (.branch 42 (.branch 40 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.num 2) (.mulL (-2) (.var 12))) (.mulL (4) (.var 13))) (.mulL (5) (.var 14))) (.mulL (4) (.var 16))) (.mulL (-5) (.var 19))))) (.branch 41 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-141) (.var 1))) (.mulL (-141) (.var 10))) (.neg (.var 11))) (.mulL (520) (.var 12))) (.mulL (241) (.var 13))) (.mulL (-948) (.var 14))) (.mulL (-341) (.var 15))) (.mulL (-661) (.var 16))) (.mulL (1211) (.var 18))) (.mulL (325) (.var 19))) (.mulL (129) (.var 22))))) (.leaf (.alt (.le (.num 0) (.add (.num 6) (.neg (.var 20)))) (.le (.num 0) (.add (.neg (.num 7)) (.var 20))))))) (.branch 44 (.branch 43 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 3)) (.neg (.var 0)))) (.le (.num 0) (.add (.num 2) (.var 0))))) (.leaf (.alt (.le (.num 0) (.neg (.var 3))) (.le (.num 0) (.add (.neg (.num 1)) (.var 3)))))) (.branch 45 (.leaf (.alt (.le (.num 0) (.add (.num 3) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 4)) (.var 6))))) (.leaf (.alt (.le (.num 0) (.add (.num 43) (.neg (.var 17)))) (.le (.num 0) (.add (.neg (.num 44)) (.var 17)))))))) (.branch 49 (.branch 47 (.leaf (.alt (.le (.num 0) (.add (.num 5) (.neg (.var 5)))) (.le (.num 0) (.add (.neg (.num 6)) (.var 5))))) (.branch 48 (.leaf (.alt (.le (.num 0) (.add (.num 10) (.neg (.var 4)))) (.le (.num 0) (.add (.neg (.num 11)) (.var 4))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 0)))) (.le (.num 0) (.var 0)))))) (.branch 51 (.branch 50 (.leaf (.alt (.le (.num 0) (.add (.num 21) (.neg (.var 15)))) (.le (.num 0) (.add (.neg (.num 22)) (.var 15))))) (.leaf (.alt (.le (.num 0) (.add (.num 23) (.neg (.var 16)))) (.le (.num 0) (.add (.neg (.num 24)) (.var 16)))))) (.branch 52 (.leaf (.alt (.le (.num 0) (.neg (.var 14))) (.le (.num 0) (.add (.neg (.num 1)) (.var 14))))) (.leaf (.alt (.le (.num 0) (.neg (.var 18))) (.le (.num 0) (.add (.neg (.num 1)) (.var 18)))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 sumFalse c tbl
  (.step 36 (.sum 30 18 0x247a01200050050026a0138128b842ae2401001ff803e0b0400d0160802a001400a02c10026049c0092b89001a05712060354800e18c80020a5500060d520008e768000) (.step 30 (.step 29 (.sum 31 20 0x9ea007413d400f0115e02400090050022b809c2666013272e8020016e003e0012005027a80098171001104f5001e9cba003409cba06016f74090999801010f2001c18ca002043c800100508000) (.step 28 (.sum 14 9 0x283820e884c211884220f883420b0804) (.step 41 (.sum 14 9 0x285220e884c211884220f883420b0804) (.step 28 (.sum 30 20 0x602260e0128b83c0014014009a804e04a2e12911d283e066120d0128b82e29fc00a800500280b0400981270024ae24006815c481805712050354800e1d6ae020a5500060d5200085580000) (.step 28 (.step 42 (.step 43 (.step 44 (.sum 13 3 0x4161070852) (.sum 18 12 0x10162005604150083c021282036020c0082e400680816020500808)) (.sum 32 20 0xc5910056027a803c0b9fa048001680500416e04e1003404c09ea0034027a802e001680280c648026052f80246120001a093588180309001400598812127dc0100efc400e1b9c40080efc4002064b4000)) (.step 44 (.sum 13 3 0x4161070852) (.step 45 (.step 46 (.step 47 (.sum 16 14 0x505e805c184c303e1024101e10121810080e280a1808180638040802) (.step 43 (.step 48 (.step 49 (.sum 30 24 0x1e4818808d0060e2ac015827ec05e016401704680058023400f0000805002340128068384208d000d80468030023400b80008028011a0098028a024002c807a0b0001a02ff60581058014025d803813f600c025d8008013e000) (.step 50 (.step 51 (.step 52 (.sum 28 21 0x25d806819380628b50056036005e748005c2340058046803c0008050013a83e11a0036046802e0008028046802610680240e9001e8b5001a045a8140ef0012046801001b000c1da0000) (.sum 16 13 0x306818662864805c184c1046303e1024101e10121810080e0802)) (.sum 28 22 0x88200663420062f68005c2f8005805c005405f003c0010050049004c01300448b5004017c003602e003205f002e001002808d002622800241ed001e8b5001a045a818210a8120a800104bb0006)) (.sum 30 22 0x45c019270b0056067001702340058011a00f00008050011a012803fd842046800d8046802e000200a0046802601440090033801e5f800068079581602fc005006f000e034200200a1800601bc000812e8000))) (.sum 28 21 0x8d00608b50056161005e2e4005c000805003d804c04f8046048283e04680320008028046802607a002405c801e8b5001a045a81401c001203d8010083800e0b0800c083800204f8000)) (.sum 28 20 0x8b50056161005e2e4005c08d0054000805003d804c04f8046002803e04680320008028046802607a002405c801e045a818061a81203d8010083800e0b0800c083800204f8000))) (.sum 15 4 0x80b821684110808)) (.step 46 (.sum 15 5 0x405c10b421184120804) (.step 43 (.sum 32 21 0xc7a100560ffc005c069c005800d3803c01c6204800018050007ea04e007b404a04a38842034e003600d3802e0001802800d3802200d3802001ff801c70e0001a02b60816038700140058401004e1c008014ec000) (.sum 31 19 0x11cf4015827a802a02532048000900a0034581381d96026027a80320009005009ea0098084c0120390001a04acd03000720050008f40903b2c01005fe801c141b002017fa00101424000)))))) (.step 43 (.sum 18 10 0x8015808380a148083c02128082e400680816020500808) (.sum 32 20 0xc5910056027a803c0b9fa048001680500416e04e1003404c09ea0034027a802e001680280c648026052f80246120001a093588180309001400598812127dc0100efc400e1b9c40080efc4002064b4000))))))) (.sum 31 19 0x13d400f0115e02400090050022b809c266601301f0741f000900280e10004c0b88008027a800f4e5d001a04e5d03009cba05016f74090999801010f2001c2452002043c800100508000)))
  h (by decide +kernel)
theorem row (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 <= 1)
 (nd:u=0 -> 0<n -> 0<g -> n-n%2 <= D /\ (D+e<=0 \/ 8∣D+2*e))
 (no:0<g -> i<=e) (pol:g=0 -> w<=0 \/ 1<= i \/ 2<= a) (src:g=0 -> e=1 -> i+v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g -> r+i<2*g -> w+r<a+2*g -> u=0 /\ 0<n /\
   (a+2*g-w-r<=n \/ 2*g-r-i<=2*n))
 (pay:2229*((g-z)/32-((g-z)/32)%2+2*(z/32))-200*((e+u)%8)<=d)
 (near:u=0 -> 0<n -> 0<g -> (n+e)%8<=1 /\
  2229*((g-z)/32-((g-z)/32)%2+2*(z/32))+800*((n+e)/8-((n+e)/8)%2)-200*e<=d)
 (cuts:ush i r e w g a z u D χ)
 (ge:4<=g) (zz:z=0) (ve:v=1 -> e=1) (wm:w=2*g+a-r) (wp:5*w<=4*g+4*r-2*e+5*i+2) (wv:g<=r \/ w<=2*r+i-4*v) (va:g<=r \/ (v=1 -> a=1)) :
 0<=341*k+661*r-520*e-325*w-241*g+141*D+948*i-1211*v+141*χ+d-129*z := by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 have sn:0<=uhd i v r w g:=by unfold uhd;split <;> simp
 have gp:0<g:=by omega
 have sg:2*r-w+2*i-4*v<=uhd i v r w g:=by unfold uhd;rw [if_neg gp.ne'];exact le_max_right _ _
 by_contra! bad
 have f0 : 0 <= i := by clear * - ii;omega
 have f1 : 0 <= b := by clear * - bn;omega
 have f2 : 0 <= v := by clear * - vn;omega
 have f3 : 0 <= 1+(-i)+(-v) := by clear * - iv;omega
 have f4 : 0 <= 1+(-e) := by clear * - eu;omega
 have f5 : 0 <= (2)*((r-e)/2)+e+(-r) := by clear * - er;omega
 have f6 : 0 <= (-2)*((r-e)/2)+(-e)+r := by clear * - er;omega
 have f7 : 0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
 have f8 : 0 <= a := by clear * - an;omega
 have f9 : 0 <= z := by clear * - zn;omega
 have f10 : 0 <= (32)*(g/32)+(-g) := by clear * - gd;omega
 have f11 : 0 <= (-32)*(z/32)+z := by clear * - zd;omega
 have f12 : 0 <= (32)*(z/32)+(-z) := by clear * - zd;omega
 have f13 : 0 <= 1+(-(g/32))+(2)*(((g-z)/32)/2)+(z/32) := by clear * - gd zd;omega
 have f14 : 0 <= k+(-r)+(-u)+w+z := by clear * - ord;omega
 have f15 : 0 <= (-k)+r+u+(-w)+(-z) := by clear * - ord;omega
 have f16 : 0 <= 1+D := by clear * - lo;omega
 have f17 : 0 <= (-8)*((e+u)/8)+e+u := by clear * - tw;omega
 have f18 : 0 <= 1+(8)*((e+u)/8)+(-e)+(-u) := by clear * - tw;omega
 have f19 : 0 <= 2+D+(8)*((e+u)/8)+(-2)*e+(-u) := by clear * - tw en eu lo;omega
 have f20 : 0 <= (-4458)*(((g-z)/32)/2)+(-1600)*((e+u)/8)+(-4458)*(z/32)+d+(200)*e+(200)*u := by clear * - pay zd;omega
 have f21 : 0 <= i+r+(-2)*xx := by clear * - xu;omega
 have f22 : 0 <= y0 := by clear * - yn;omega
 have f23 : 0 <= 1+(-y0) := by clear * - yu;omega
 have f24 : 0 <= (2)*(χ/2)+(-χ) := by clear * - xe;omega
 have f25 : 0 <= (-2)*(χ/2)+χ := by clear * - xe;omega
 have f26 : 0 <= 1+χ+xx := by clear * - xl;omega
 have f27 : 0 <= (-2)*(xx/2)+xx := by clear * - xn;omega
 have f28 : (0 <= (-xx) \/ (0 <= (-g)+xx \/ (0 <= (2)*(xx/2)+(-xx) \/ 0 <= (-1)+(-χ)+(-xx)))) := by clear * - odd;omega
 have f29 : (0 <= (-D)+a+(-e)+(2)*g+(-r)+(-u)+(-w)+(4)*xx+(-y0)+z \/ 0 <= a+(-χ)+(-e)+g+(-r)+(-w)+(4)*xx+(-y0)+z) := by clear * - tie;omega
 have f30 : (0 <= (-a)+χ+e+(-g)+r+w+(-4)*xx+y0+(-z) \/ 0 <= (-D)+χ+g+(-u)) := by clear * - tie;omega
 have f31 : 0 <= (-32)+g := by clear * - ge gd;omega
 have f32 : 0 <= (-1)+(g/32) := by clear * - ge gd;omega
 have f33 : 0 <= (-z) := by clear * - zz;omega
 have f34 : 0 <= e+(-i) := by clear * - ge no;omega
 have f35 : 0 <= e+(-v) := by clear * - ve vn iv ii en;omega
 have f36 : (0 <= (-g)+r \/ 0 <= i+(2)*r+(-4)*v+(-w)) := by clear * - wv;omega
 have f37 : 0 <= a+(2)*g+(-r)+(-w) := by clear * - wm;omega
 have f38 : 0 <= (-a)+(-2)*g+r+w := by clear * - wm;omega
 have f39 : 0 <= 2+(-2)*e+(4)*g+(5)*i+(4)*r+(-5)*w := by clear * - wp;omega
 have f40 : 0 <= (-1)+(-141)*D+(-141)*χ+(-d)+(520)*e+(241)*g+(-948)*i+(-341)*k+(-661)*r+(1211)*v+(325)*w+(129)*z := by clear * - bad;omega
 have f41 : (0 <= 6+(-xx) \/ 0 <= (-7)+xx) := by clear * - ii;omega
 have f42 : (0 <= (-3)+(-(χ/2)) \/ 0 <= 2+(χ/2)) := by clear * - ii;omega
 have f43 : (0 <= (-(((g-z)/32)/2)) \/ 0 <= (-1)+(((g-z)/32)/2)) := by clear * - ii;omega
 have f44 : (0 <= 3+(-(xx/2)) \/ 0 <= (-4)+(xx/2)) := by clear * - ii;omega
 have f45 : (0 <= 43+(-u) \/ 0 <= (-44)+u) := by clear * - ii;omega
 have f46 : (0 <= 5+(-((e+u)/8)) \/ 0 <= (-6)+((e+u)/8)) := by clear * - ii;omega
 have f47 : (0 <= 10+(-((r-e)/2)) \/ 0 <= (-11)+((r-e)/2)) := by clear * - ii;omega
 have f48 : (0 <= (-1)+(-(χ/2)) \/ 0 <= (χ/2)) := by clear * - ii;omega
 have f49 : (0 <= 21+(-k) \/ 0 <= (-22)+k) := by clear * - ii;omega
 have f50 : (0 <= 23+(-r) \/ 0 <= (-24)+r) := by clear * - ii;omega
 have f51 : (0 <= (-i) \/ 0 <= (-1)+i) := by clear * - ii;omega
 have f52 : (0 <= (-v) \/ 0 <= (-1)+v) := by clear * - ii;omega
 exact cert (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf (χ/2)) (.leaf D)) (.branch 3 (.leaf (g/32)) (.branch 4 (.leaf (((g-z)/32)/2)) (.leaf ((r-e)/2))))) (.branch 8 (.branch 6 (.leaf ((e+u)/8)) (.branch 7 (.leaf (xx/2)) (.leaf (z/32)))) (.branch 9 (.leaf a) (.branch 10 (.leaf b) (.leaf χ))))) (.branch 17 (.branch 14 (.branch 12 (.leaf d) (.branch 13 (.leaf e) (.leaf g))) (.branch 15 (.leaf i) (.branch 16 (.leaf k) (.leaf r)))) (.branch 20 (.branch 18 (.leaf u) (.branch 19 (.leaf v) (.leaf w))) (.branch 21 (.leaf xx) (.branch 22 (.leaf y0) (.leaf z)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨⟨f9,f10⟩,⟨f11,f12⟩⟩⟩⟩,⟨⟨⟨f13,⟨f14,f15⟩⟩,⟨f16,⟨f17,f18⟩⟩⟩,⟨⟨f19,⟨f20,f21⟩⟩,⟨⟨f22,f23⟩,⟨f24,f25⟩⟩⟩⟩⟩,⟨⟨⟨⟨f26,⟨f27,f28⟩⟩,⟨f29,⟨f30,f31⟩⟩⟩,⟨⟨f32,⟨f33,f34⟩⟩,⟨⟨f35,f36⟩,⟨f37,f38⟩⟩⟩⟩,⟨⟨⟨f39,⟨f40,f41⟩⟩,⟨⟨f42,f43⟩,⟨f44,f45⟩⟩⟩,⟨⟨f46,⟨f47,f48⟩⟩,⟨⟨f49,f50⟩,⟨f51,f52⟩⟩⟩⟩⟩⟩
end F74L1
namespace F74B0
open ugQ
private noncomputable def tbl : Lean.RArray Formula := (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 11))) (.leaf (.le (.num 0) (.var 6)))) (.branch 3 (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 11))) (.neg (.var 15))))) (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 9))))))) (.branch 6 (.branch 5 (.leaf (.le (.num 0) (.add (.add (.add (.add (.neg (.var 6)) (.mulL (3) (.var 11))) (.mulL (2) (.var 12))) (.mulL (-4) (.var 15))) (.neg (.var 16))))) (.leaf (.le (.num 0) (.var 18)))) (.branch 7 (.leaf (.le (.num 0) (.add (.mulL (32) (.var 5)) (.neg (.var 18))))) (.branch 8 (.leaf (.le (.num 0) (.add (.add (.add (.num 1) (.neg (.var 1))) (.mulL (2) (.var 2))) (.var 5)))) (.leaf (.le (.num 0) (.add (.add (.add (.num 1) (.mulL (8) (.var 4))) (.neg (.var 9))) (.neg (.var 14))))))))) (.branch 14 (.branch 11 (.branch 10 (.leaf (.le (.num 0) (.add (.add (.add (.add (.num 2) (.var 0)) (.mulL (8) (.var 4))) (.mulL (-2) (.var 9))) (.neg (.var 14))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.mulL (-4458) (.var 2)) (.mulL (-1600) (.var 4))) (.mulL (-4458) (.var 5))) (.var 8)) (.mulL (200) (.var 9))) (.mulL (200) (.var 14)))))) (.branch 12 (.leaf (.le (.num 0) (.add (.add (.var 11) (.var 13)) (.mulL (-2) (.var 17))))) (.branch 13 (.leaf (.le (.num 0) (.add (.add (.num 1) (.var 7)) (.var 17)))) (.leaf (.le (.num 0) (.add (.neg (.num 32)) (.var 10))))))) (.branch 16 (.branch 15 (.leaf (.le (.num 0) (.add (.neg (.num 1)) (.var 1)))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.var 3) (.mulL (-2) (.var 11))) (.mulL (-2) (.var 13))) (.mulL (4) (.var 15))) (.var 16))))) (.branch 17 (.leaf (.le (.num 0) (.add (.neg (.var 10)) (.var 13)))) (.branch 18 (.leaf (.le (.num 0) (.add (.add (.var 11) (.var 13)) (.neg (.var 16))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.neg (.var 0))) (.mulL (-88) (.var 3))) (.mulL (13) (.var 6))) (.mulL (-78) (.var 7))) (.neg (.var 8))) (.mulL (85) (.var 9))) (.mulL (101) (.var 10))) (.mulL (-389) (.var 11))) (.mulL (-201) (.var 12))) (.mulL (-86) (.var 13))) (.mulL (573) (.var 15))) (.mulL (68) (.var 16))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 sumFalse c tbl
  (.sum 28 19 0x1002403780220a78020058001e8b5001c042801a04e00180270016001001400100120c700108b5000e045a80c045a80a0648008054000620b000405780022b40000)
  h (by decide +kernel)
theorem row (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 <= 1)
 (nd:u=0 -> 0<n -> 0<g -> n-n%2 <= D /\ (D+e<=0 \/ 8∣D+2*e))
 (no:0<g -> i<=e) (pol:g=0 -> w<=0 \/ 1<= i \/ 2<= a) (src:g=0 -> e=1 -> i+v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g -> r+i<2*g -> w+r<a+2*g -> u=0 /\ 0<n /\
   (a+2*g-w-r<=n \/ 2*g-r-i<=2*n))
 (pay:2229*((g-z)/32-((g-z)/32)%2+2*(z/32))-200*((e+u)%8)<=d)
 (near:u=0 -> 0<n -> 0<g -> (n+e)%8<=1 /\
  2229*((g-z)/32-((g-z)/32)%2+2*(z/32))+800*((n+e)/8-((n+e)/8)%2)-200*e<=d)
 (cuts:ush i r e w g a z u D χ)
 (ge:4<=g) (zz:z=0) (ve:v=1 -> e=1) (gr:g<=r) (far:2*g<=w+r\/2*g-i<=r) (fd:5*g<=4*r\/2*g<=w+r)
 (wi:w<=r+i) (wc:w<=2*r+i) (away:2*g<=r+i \/ a+2*g<=w+r) :
 0<=201*k+86*r-85*e-68*w-101*g+D+389*i-13*b-573*v+78*χ+d+88*uhd i v r w g := by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 have sn:0<=uhd i v r w g:=by unfold uhd;split <;> simp
 have gp:0<g:=by omega
 have sg:2*r-w+2*i-4*v<=uhd i v r w g:=by unfold uhd;rw [if_neg gp.ne'];exact le_max_right _ _
 by_contra! bad
 have f0 : 0 <= i := by clear * - ii;omega
 have f1 : 0 <= b := by clear * - bn;omega
 have f2 : 0 <= 1+(-i)+(-v) := by clear * - iv;omega
 have f3 : 0 <= 1+(-e) := by clear * - eu;omega
 have f4 : 0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
 have f5 : 0 <= z := by clear * - zn;omega
 have f6 : 0 <= (32)*(z/32)+(-z) := by clear * - zd;omega
 have f7 : 0 <= 1+(-(g/32))+(2)*(((g-z)/32)/2)+(z/32) := by clear * - gd zd;omega
 have f8 : 0 <= 1+(8)*((e+u)/8)+(-e)+(-u) := by clear * - tw;omega
 have f9 : 0 <= 2+D+(8)*((e+u)/8)+(-2)*e+(-u) := by clear * - tw en eu lo;omega
 have f10 : 0 <= (-4458)*(((g-z)/32)/2)+(-1600)*((e+u)/8)+(-4458)*(z/32)+d+(200)*e+(200)*u := by clear * - pay zd;omega
 have f11 : 0 <= i+r+(-2)*xx := by clear * - xu;omega
 have f12 : 0 <= 1+χ+xx := by clear * - xl;omega
 have f13 : 0 <= (-32)+g := by clear * - ge gd;omega
 have f14 : 0 <= (-1)+(g/32) := by clear * - ge gd;omega
 have f15 : 0 <= (uhd i v r w g)+(-2)*i+(-2)*r+(4)*v+w := by clear * - sg;omega
 have f16 : 0 <= (-g)+r := by clear * - gr;omega
 have f17 : 0 <= i+r+(-w) := by clear * - wi;omega
 have f18 : 0 <= (-1)+(-D)+(-88)*(uhd i v r w g)+(13)*b+(-78)*χ+(-d)+(85)*e+(101)*g+(-389)*i+(-201)*k+(-86)*r+(573)*v+(68)*w := by clear * - bad;omega
 exact cert (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf D) (.leaf (g/32))) (.branch 3 (.leaf (((g-z)/32)/2)) (.leaf (uhd i v r w g)))) (.branch 6 (.branch 5 (.leaf ((e+u)/8)) (.leaf (z/32))) (.branch 7 (.leaf b) (.branch 8 (.leaf χ) (.leaf d))))) (.branch 14 (.branch 11 (.branch 10 (.leaf e) (.leaf g)) (.branch 12 (.leaf i) (.branch 13 (.leaf k) (.leaf r)))) (.branch 16 (.branch 15 (.leaf u) (.leaf v)) (.branch 17 (.leaf w) (.branch 18 (.leaf xx) (.leaf z)))))) ⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,⟨f7,f8⟩⟩⟩⟩,⟨⟨⟨f9,f10⟩,⟨f11,⟨f12,f13⟩⟩⟩,⟨⟨f14,f15⟩,⟨f16,⟨f17,f18⟩⟩⟩⟩⟩
end F74B0
namespace F74B1
open ugQ
private noncomputable def tbl : Lean.RArray Formula := (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 10))) (.leaf (.le (.num 0) (.var 5)))) (.branch 3 (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 10))) (.neg (.var 14))))) (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 8))))))) (.branch 6 (.branch 5 (.leaf (.le (.num 0) (.add (.add (.add (.add (.neg (.var 5)) (.mulL (3) (.var 10))) (.mulL (2) (.var 11))) (.mulL (-4) (.var 14))) (.neg (.var 15))))) (.leaf (.le (.num 0) (.add (.mulL (32) (.var 4)) (.neg (.var 17)))))) (.branch 7 (.leaf (.le (.num 0) (.add (.add (.add (.num 1) (.neg (.var 1))) (.mulL (2) (.var 2))) (.var 4)))) (.branch 8 (.leaf (.le (.num 0) (.add (.num 1) (.var 0)))) (.leaf (.le (.num 0) (.add (.add (.add (.num 1) (.mulL (8) (.var 3))) (.neg (.var 8))) (.neg (.var 13))))))))) (.branch 13 (.branch 11 (.branch 10 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.mulL (-4458) (.var 2)) (.mulL (-1600) (.var 3))) (.mulL (-4458) (.var 4))) (.var 7)) (.mulL (200) (.var 8))) (.mulL (200) (.var 13))))) (.leaf (.le (.num 0) (.add (.add (.var 10) (.var 12)) (.mulL (-2) (.var 16)))))) (.branch 12 (.leaf (.le (.num 0) (.add (.add (.num 1) (.var 6)) (.var 16)))) (.leaf (.le (.num 0) (.add (.neg (.num 32)) (.var 9)))))) (.branch 15 (.branch 14 (.leaf (.le (.num 0) (.add (.neg (.num 1)) (.var 1)))) (.leaf (.le (.num 0) (.neg (.var 17))))) (.branch 16 (.leaf (.le (.num 0) (.add (.neg (.var 9)) (.var 12)))) (.branch 17 (.leaf (.le (.num 0) (.add (.add (.var 10) (.var 12)) (.neg (.var 15))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-141) (.var 0))) (.mulL (-141) (.var 6))) (.neg (.var 7))) (.mulL (520) (.var 8))) (.mulL (241) (.var 9))) (.mulL (-948) (.var 10))) (.mulL (-341) (.var 11))) (.mulL (-661) (.var 12))) (.mulL (1211) (.var 14))) (.mulL (325) (.var 15))) (.mulL (129) (.var 17))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 sumFalse c tbl
  (.sum 28 18 0x1002209a80201b4001e03b581c8b5001a0c3001808d0016046801400100120c8001008d000e8b5000c045a80a0aa8008208000621100040aa80022e48000)
  h (by decide +kernel)
theorem row (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 <= 1)
 (nd:u=0 -> 0<n -> 0<g -> n-n%2 <= D /\ (D+e<=0 \/ 8∣D+2*e))
 (no:0<g -> i<=e) (pol:g=0 -> w<=0 \/ 1<= i \/ 2<= a) (src:g=0 -> e=1 -> i+v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g -> r+i<2*g -> w+r<a+2*g -> u=0 /\ 0<n /\
   (a+2*g-w-r<=n \/ 2*g-r-i<=2*n))
 (pay:2229*((g-z)/32-((g-z)/32)%2+2*(z/32))-200*((e+u)%8)<=d)
 (near:u=0 -> 0<n -> 0<g -> (n+e)%8<=1 /\
  2229*((g-z)/32-((g-z)/32)%2+2*(z/32))+800*((n+e)/8-((n+e)/8)%2)-200*e<=d)
 (cuts:ush i r e w g a z u D χ)
 (ge:4<=g) (zz:z=0) (ve:v=1 -> e=1) (gr:g<=r) (far:2*g<=w+r\/2*g-i<=r) (fd:5*g<=4*r\/2*g<=w+r)
 (wi:w<=r+i) (wc:w<=2*r+i) (away:2*g<=r+i \/ a+2*g<=w+r) :
 0<=341*k+661*r-520*e-325*w-241*g+141*D+948*i-1211*v+141*χ+d-129*z := by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 have sn:0<=uhd i v r w g:=by unfold uhd;split <;> simp
 have gp:0<g:=by omega
 have sg:2*r-w+2*i-4*v<=uhd i v r w g:=by unfold uhd;rw [if_neg gp.ne'];exact le_max_right _ _
 by_contra! bad
 have f0 : 0 <= i := by clear * - ii;omega
 have f1 : 0 <= b := by clear * - bn;omega
 have f2 : 0 <= 1+(-i)+(-v) := by clear * - iv;omega
 have f3 : 0 <= 1+(-e) := by clear * - eu;omega
 have f4 : 0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w) := by clear * - so;omega
 have f5 : 0 <= (32)*(z/32)+(-z) := by clear * - zd;omega
 have f6 : 0 <= 1+(-(g/32))+(2)*(((g-z)/32)/2)+(z/32) := by clear * - gd zd;omega
 have f7 : 0 <= 1+D := by clear * - lo;omega
 have f8 : 0 <= 1+(8)*((e+u)/8)+(-e)+(-u) := by clear * - tw;omega
 have f9 : 0 <= (-4458)*(((g-z)/32)/2)+(-1600)*((e+u)/8)+(-4458)*(z/32)+d+(200)*e+(200)*u := by clear * - pay zd;omega
 have f10 : 0 <= i+r+(-2)*xx := by clear * - xu;omega
 have f11 : 0 <= 1+χ+xx := by clear * - xl;omega
 have f12 : 0 <= (-32)+g := by clear * - ge gd;omega
 have f13 : 0 <= (-1)+(g/32) := by clear * - ge gd;omega
 have f14 : 0 <= (-z) := by clear * - zz;omega
 have f15 : 0 <= (-g)+r := by clear * - gr;omega
 have f16 : 0 <= i+r+(-w) := by clear * - wi;omega
 have f17 : 0 <= (-1)+(-141)*D+(-141)*χ+(-d)+(520)*e+(241)*g+(-948)*i+(-341)*k+(-661)*r+(1211)*v+(325)*w+(129)*z := by clear * - bad;omega
 exact cert (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf D) (.leaf (g/32))) (.branch 3 (.leaf (((g-z)/32)/2)) (.leaf ((e+u)/8)))) (.branch 6 (.branch 5 (.leaf (z/32)) (.leaf b)) (.branch 7 (.leaf χ) (.branch 8 (.leaf d) (.leaf e))))) (.branch 13 (.branch 11 (.branch 10 (.leaf g) (.leaf i)) (.branch 12 (.leaf k) (.leaf r))) (.branch 15 (.branch 14 (.leaf u) (.leaf v)) (.branch 16 (.leaf w) (.branch 17 (.leaf xx) (.leaf z)))))) ⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,⟨f7,f8⟩⟩⟩⟩,⟨⟨⟨f9,f10⟩,⟨f11,f12⟩⟩,⟨⟨f13,f14⟩,⟨f15,⟨f16,f17⟩⟩⟩⟩⟩
end F74B1
theorem uCD4 (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 <= 1)
 (nd:u=0 -> 0<n -> 0<g -> n-n%2 <= D /\ (D+e<=0 \/ 8∣D+2*e))
 (no:0<g -> i<=e) (pol:g=0 -> w<=0 \/ 1<= i \/ 2<= a) (src:g=0 -> e=1 -> i+v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g -> r+i<2*g -> w+r<a+2*g -> u=0 /\ 0<n /\
   (a+2*g-w-r<=n \/ 2*g-r-i<=2*n))
 (pay:2229*((g-z)/32-((g-z)/32)%2+2*(z/32))-200*((e+u)%8)<=d)
 (near:u=0 -> 0<n -> 0<g -> (n+e)%8<=1 /\
  2229*((g-z)/32-((g-z)/32)%2+2*(z/32))+800*((n+e)/8-((n+e)/8)%2)-200*e<=d)
 (cuts:ush i r e w g a z u D χ) :
 0<=201*k+86*r-85*e-68*w-101*g+D+389*i-13*b-573*v+78*χ+d+88*uhd i v r w g /\
 0<=341*k+661*r-520*e-325*w-241*g+141*D+948*i-1211*v+141*χ+d-129*z := by
 have ii:=ft.st.ii
 have cs:=ft.cases
 have ord:=ft.ord
 simp only [pow_zero, one_mul, cond_true] at cs ord
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 · exact ⟨F74A0.row ft tw nd no pol src mid strong pay near cuts g0 wi zero z3 zl,
          F74A1.row ft tw nd no pol src mid strong pay near cuts g0 wi zero z3 zl⟩
 have gp:0<g:=by omega
 have help1:=F74T1.row ft tw nd no pol src mid strong pay near cuts ge zz ve
 have help0:=F74T0.row ft tw nd no pol src mid strong pay near cuts ge zz ve
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 · by_cases away:2*g<=r+i \/ a+2*g<=w+r
   · by_cases wi:w<=r+i
     · exact ⟨F74B0.row ft tw nd no pol src mid strong pay near cuts ge zz ve gr far fd wi wc away,
          F74B1.row ft tw nd no pol src mid strong pay near cuts ge zz ve gr far fd wi wc away⟩
     have wm:=wf.resolve_left wi
     have wp:5*w<=4*g+4*r-2*e+5*i+2:=by
      have ml:=mid.large
      have en:=ft.st.en
      clear * - ml gr wi ge en
      omega
     exact ⟨F74L0.row ft tw nd no pol src mid strong pay near cuts ge zz ve wm wp (.inl gr) (.inl gr),
          F74L1.row ft tw nd no pol src mid strong pay near cuts ge zz ve wm wp (.inl gr) (.inl gr)⟩
   obtain ⟨un,np,nv⟩:=strong gp (by omega) (by omega)
   have lo:=(nd un np gp).1
   exact ⟨help0 (by clear * - un ord zz;omega) (by clear * - gr ii lo np;omega) (by clear * - ge gr;omega) un np nv,
          help1 (by clear * - un ord zz;omega) (by clear * - gr ii lo np;omega) (by clear * - ge gr;omega) un np nv⟩
 · exact ⟨help0 kn lg vr un np nv0,
          help1 kn lg vr un np nv0⟩
 · exact ⟨F74L0.row ft tw nd no pol src mid strong pay near cuts ge zz ve wm wp (.inr wv) (.inr va),
          F74L1.row ft tw nd no pol src mid strong pay near cuts ge zz ve wm wp (.inr wv) (.inr va)⟩
variable {d₁ d₂:ℤ}
namespace F75A
open ugQ
private def tbl : Lean.RArray Formula := (.branch 35 (.branch 17 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 0))) (.leaf (.le (.num 0) (.var 1)))) (.branch 3 (.leaf (.le (.num 0) (.add (.var 0) (.neg (.var 1))))) (.leaf (.le (.num 0) (.var 2))))) (.branch 6 (.branch 5 (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 0))) (.neg (.var 2))))) (.leaf (.le (.num 0) (.var 3)))) (.branch 7 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 3))))) (.leaf (.le (.num 0) (.var 4)))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (.le (.num 0) (.var 5))) (.leaf (.le (.num 0) (.var 6)))) (.branch 11 (.leaf (.le (.num 0) (.add (.add (.var 4) (.neg (.var 3))) (.mulL (-2) (.var 7))))) (.leaf (.le (.num 0) (.add (.add (.neg (.var 4)) (.var 3)) (.mulL (2) (.var 7))))))) (.branch 14 (.branch 13 (.leaf (.le (.num 0) (.var 7))) (.leaf (.le (.num 0) (.add (.var 8) (.var 0))))) (.branch 15 (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL (2) (.var 8)) (.neg (.var 9))) (.mulL (3) (.var 0))) (.neg (.var 1))) (.mulL (-4) (.var 2))))) (.branch 16 (.leaf (.le (.num 0) (.add (.var 10) (.mulL (-32) (.var 11))))) (.leaf (.le (.num 0) (.add (.neg (.var 10)) (.mulL (32) (.var 11)))))))))) (.branch 26 (.branch 21 (.branch 19 (.branch 18 (.leaf (.le (.num 0) (.add (.var 6) (.mulL (-32) (.var 12))))) (.leaf (.le (.num 0) (.add (.neg (.var 6)) (.mulL (32) (.var 12)))))) (.branch 20 (.leaf (.le (.num 0) (.add (.add (.var 11) (.neg (.var 12))) (.mulL (-2) (.var 13))))) (.leaf (.le (.num 0) (.add (.add (.add (.num 1) (.neg (.var 11))) (.var 12)) (.mulL (2) (.var 13))))))) (.branch 23 (.branch 22 (.leaf (.le (.num 0) (.add (.add (.add (.add (.var 8) (.neg (.var 4))) (.var 9)) (.var 6)) (.neg (.var 14))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.neg (.var 8)) (.var 4)) (.neg (.var 9))) (.neg (.var 6))) (.var 14))))) (.branch 24 (.leaf (.le (.num 0) (.add (.add (.var 3) (.var 14)) (.mulL (-8) (.var 15))))) (.branch 25 (.leaf (.le (.num 0) (.add (.add (.add (.num 1) (.neg (.var 3))) (.neg (.var 14))) (.mulL (8) (.var 15))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.num 2) (.mulL (-2) (.var 3))) (.var 16)) (.neg (.var 14))) (.mulL (8) (.var 15))))))))) (.branch 30 (.branch 28 (.branch 27 (.leaf (.le (.num 0) (.add (.add (.var 17) (.mulL (-2) (.var 12))) (.mulL (-2) (.var 13))))) (.leaf (.le (.num 0) (.var 18)))) (.branch 29 (.leaf (.le (.num 0) (.add (.add (.var 4) (.var 0)) (.mulL (-2) (.var 18))))) (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 19))))))) (.branch 32 (.branch 31 (.leaf (.le (.num 0) (.add (.var 20) (.mulL (-2) (.var 21))))) (.leaf (.le (.num 0) (.add (.neg (.var 20)) (.mulL (2) (.var 21)))))) (.branch 33 (.leaf (.le (.num 0) (.add (.add (.num 1) (.var 20)) (.var 18)))) (.branch 34 (.leaf (.le (.num 0) (.add (.var 18) (.mulL (-2) (.var 22))))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 18))) (.mulL (2) (.var 22))))))))))) (.branch 53 (.branch 44 (.branch 39 (.branch 37 (.branch 36 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.var 4) (.var 3)) (.var 9)) (.neg (.var 10))) (.neg (.var 6))) (.neg (.var 5))) (.var 20)) (.mulL (-4) (.var 18))) (.var 19))) (.le (.num 0) (.add (.add (.add (.var 10) (.neg (.var 16))) (.neg (.var 14))) (.var 20))))) (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.var 4) (.var 3)) (.var 9)) (.mulL (-2) (.var 10))) (.var 16)) (.neg (.var 6))) (.neg (.var 5))) (.var 14)) (.mulL (-4) (.var 18))) (.var 19))) (.le (.num 0) (.add (.add (.add (.neg (.var 10)) (.var 16)) (.var 14)) (.neg (.var 20))))))) (.branch 38 (.leaf (.le (.num 0) (.var 10))) (.leaf (.le (.num 0) (.neg (.var 10)))))) (.branch 41 (.branch 40 (.leaf (.le (.num 0) (.add (.add (.var 4) (.neg (.var 9))) (.var 0)))) (.leaf (.alt (.le (.num 0) (.var 9)) (.le (.num 0) (.add (.var 8) (.var 9)))))) (.branch 42 (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.both (.le (.num 0) (.add (.neg (.num 2)) (.var 4))) (.le (.num 0) (.neg (.var 9)))))) (.branch 43 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.var 8) (.neg (.var 4))) (.var 9)) (.var 16))) (.le (.num 0) (.add (.add (.add (.neg (.var 8)) (.var 4)) (.neg (.var 9))) (.var 16))))) (.leaf (.alt (.le (.num 0) (.neg (.var 9))) (.alt (.le (.num 0) (.add (.neg (.num 1)) (.var 0))) (.le (.num 0) (.add (.neg (.num 2)) (.var 5)))))))))) (.branch 48 (.branch 46 (.branch 45 (.leaf (.alt (.le (.num 0) (.neg (.var 3))) (.le (.num 0) (.add (.neg (.var 0)) (.neg (.var 2)))))) (.leaf (.le (.num 0) (.var 17)))) (.branch 47 (.leaf (.le (.num 0) (.add (.add (.var 8) (.var 9)) (.var 0)))) (.leaf (.le (.num 0) (.var 23))))) (.branch 50 (.branch 49 (.leaf (.le (.num 0) (.add (.add (.add (.mulL (2) (.var 3)) (.mulL (2) (.var 14))) (.mulL (-16) (.var 15))) (.var 24)))) (.leaf (.le (.num 0) (.add (.num 2) (.var 24))))) (.branch 51 (.leaf (.le (.num 0) (.add (.add (.add (.mulL (2) (.var 3)) (.var 16)) (.var 14)) (.mulL (-8) (.var 15))))) (.branch 52 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-54) (.var 8))) (.mulL (-19) (.var 4))) (.mulL (19) (.var 3))) (.mulL (16) (.var 9))) (.mulL (27) (.var 10))) (.mulL (-108) (.var 0))) (.mulL (38) (.var 1))) (.mulL (108) (.var 2))) (.mulL (-174) (.var 17))) (.mulL (12) (.var 6))) (.mulL (-19) (.var 20))) (.mulL (-27) (.var 24))) (.mulL (-19) (.var 23))))) (.leaf (.alt (.le (.num 0) (.neg (.var 21))) (.le (.num 0) (.add (.neg (.num 1)) (.var 21)))))))))) (.branch 62 (.branch 57 (.branch 55 (.branch 54 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 13)))) (.le (.num 0) (.var 13)))) (.leaf (.alt (.le (.num 0) (.neg (.var 8))) (.le (.num 0) (.add (.neg (.num 1)) (.var 8)))))) (.branch 56 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 15)))) (.le (.num 0) (.var 15)))) (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.le (.num 0) (.add (.neg (.num 1)) (.var 2))))))) (.branch 59 (.branch 58 (.leaf (.alt (.le (.num 0) (.neg (.var 9))) (.le (.num 0) (.add (.neg (.num 1)) (.var 9))))) (.leaf (.alt (.le (.num 0) (.neg (.var 4))) (.le (.num 0) (.add (.neg (.num 1)) (.var 4)))))) (.branch 60 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 21)))) (.le (.num 0) (.var 21)))) (.branch 61 (.leaf (.alt (.le (.num 0) (.neg (.var 22))) (.le (.num 0) (.add (.neg (.num 1)) (.var 22))))) (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 7))))))))) (.branch 66 (.branch 64 (.branch 63 (.leaf (.alt (.le (.num 0) (.neg (.var 15))) (.le (.num 0) (.add (.neg (.num 1)) (.var 15))))) (.leaf (.alt (.le (.num 0) (.add (.num 2) (.neg (.var 16)))) (.le (.num 0) (.add (.neg (.num 3)) (.var 16)))))) (.branch 65 (.leaf (.alt (.le (.num 0) (.add (.num 3) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 4)) (.var 7))))) (.leaf (.alt (.le (.num 0) (.neg (.var 3))) (.le (.num 0) (.add (.neg (.num 1)) (.var 3))))))) (.branch 68 (.branch 67 (.leaf (.alt (.le (.num 0) (.add (.num 3) (.neg (.var 16)))) (.le (.num 0) (.add (.neg (.num 4)) (.var 16))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 20)))) (.le (.num 0) (.var 20))))) (.branch 69 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 3)) (.neg (.var 21)))) (.le (.num 0) (.add (.num 2) (.var 21))))) (.branch 70 (.leaf (.alt (.le (.num 0) (.add (.num 4) (.neg (.var 18)))) (.le (.num 0) (.add (.neg (.num 5)) (.var 18))))) (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 8)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 8))))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 sumFalse c tbl
  (.step 35 (.step 53 (.step 43 (.sum 20 18 0xe006a00c660dc6209c5e5745a0405600c4c0984609c3a264367042803c2203c200dc1c09c101340c05c0408400) (.step 43 (.sum 19 19 0x1801a806330dc62138bd5d168302b0244e098981e118122007c3a3886cc10a00e1101c201b8381f0408a0605c04) (.sum 19 19 0x1801a806330dc62138bd5d1683c2b0244e098981e118122007c3a3886cc10a00e1101c201b838450302e0206400))) (.step 59 (.step 43 (.step 54 (.step 55 (.sum 24 19 0x85006e04e06c011c661d8c6214cc5e17845cbe545a19644c04284610a440042c3a10a43010a42c1c8c1c07ac12042c1008540c0404080d0c04) (.sum 15 13 0x507680dc21b082b0c4a108c910161f0c3a185c30a8608140c)) (.step 44 (.sum 19 17 0x4c076018cc371884e2f5745a260b0101582226098464c880990f84e1d0dc1c07824270402e0208400) (.sum 19 18 0x2603b1b06c018cc371884e2f5745a6c0b0461582226098464c880990f84e1d03c12138204d0309a0259400))) (.step 43 (.step 44 (.step 54 (.sum 19 17 0x4c076100d8031986e3109c5eae8b44c1602226098464c880990f84e1d11c1c0782427040820301c04) (.sum 22 19 0x7006ca401a802c6610f1882fc5e1ad168390585481582644e0e91300984609910009c3a5210d014c2402f07009c1038102053c04)) (.sum 12 3 0x858856c06)) (.step 60 (.step 61 (.step 62 (.sum 20 21 0x5807c2f07ac907600c660dc6209c5e5745a1605608c4a160465844064c3e1643a0b4300b42c1341c17c161b4122c40c0340819406) (.sum 21 20 0x6c03e2041ea6e0ec00c6606e30027178ae8b4210562222704f1284208c844404de1f0850e83685440c16432060d90202680815400)) (.step 54 (.sum 19 17 0x4c076100d8031986e3109c5eae8b4261582226098464c880990f84e1d11c1c078244d030820301c04) (.step 41 (.sum 23 19 0x2601e84c03c05806cd200d40111983623104c45e1600a41c31302622204c44057086824109818212004c1e0808381310502c202098400) (.sum 19 17 0x4c076018cc371884e2f5745a130ac1014c2226098464c880990f84e1d0dc1c078244d0302e0208400)))) (.sum 19 17 0x38078018cc371884e2f5745a0f0ac0913832260784638884091003e1d0dc1c03824450302e0206400)))) (.step 54 (.step 55 (.sum 19 16 0x260ed301b8143600c661b8c427178722e5745a1b898270f04e1809c2c198380f048220406c04) (.step 43 (.sum 26 20 0x2601d86c006e03601b3c9006a001119806c46001311780ac056052313004c43c0ae10d00d842a6e41098108424037307806c41c092106012441400b1010040400) (.step 43 (.step 44 (.sum 26 19 0x980761b001bbc9006a001119806c460013117812405806c015811844e052313004c43c0ae10d00d842a6e41098108424037307800c40e06c1020098404) (.sum 12 3 0x858856c06)) (.step 44 (.step 41 (.sum 26 22 0x2301d86c006eec401a800446601b118004c45e04a816000605606a814811e44e04f313000604601190f000643a00610d82b843403610a9ad042604090900d6c1e0019020098404) (.sum 26 22 0x1b001b80d806ca6401a800446601b118004c45e05c016004c05603e014c0d805202c313004c04601310e81304360ae10d00d842a48410980bc424024307806c41c00b1010040400)) (.sum 26 20 0x2601d86c006e08c01b3c9006a001119806c4600131178198058052313004c43c0ae10d00d842a6e41098108424037307811841c09210601244141121018080402))))) (.step 41 (.step 43 (.sum 23 18 0x4c03b0d806cd200d40111983623104c45e0800ac6c01483862604c43c57086824109818212004c1e1308301310504c202118400) (.step 43 (.sum 23 19 0x2601d86c03669006a0088cc1b11882622f0d80563600a41011383862604c43c57086824109818212004c1e03083003105020206098404) (.step 57 (.sum 23 18 0x4c03b0400721b00d9a401a80223306c4620988bc6c01483862604c43c57086824109818212004c1e1308301310504c202118400) (.step 62 (.sum 19 16 0x980f84c1d80c392486c018cc371884e2f5745a6c0a4371304e1e09c30138580f0489a0223400) (.sum 26 22 0x1b001f008c076ec401a800446601b118004c45e00181581aa052047913813cc4c001811804643c00190e80184360ae10d00d842a6b41098102424035b07812a40c0019020098404))))) (.step 44 (.step 55 (.sum 21 16 0x1c83b3901b8038cc28c620e62f09f1720a8b428c4c0e61e0730c0398582341c056090590202c80811c00) (.sum 26 19 0x980761b001bbc9006a001119806c4600131178124058046014c124052052313004c43c0ae10d00d842a6e4109810842403730781b040802610102c8400)) (.sum 23 18 0x4c03b0d806cd200d40111983623104c45e3600b010014c26029070c4c098878ae10d04821303042400983c1310304c2022c8400)))))) (.step 42 (.step 53 (.sum 22 19 0x2a006a00719828c620731780b45c4151681c8540eb1301c8460730b15042802b0880ac2008d07039418073050164080590102e400) (.step 54 (.step 55 (.sum 19 16 0x980dc0a1b006330dc62138bc39172ba2d098542e898261184e181342c1983835048220406c04) (.step 44 (.step 41 (.sum 26 18 0x1b001ba99006a001119806c460013117812405801301501b00520461138148c4c01301182b843402310a921042602f1090090c1e0031038098404) (.sum 24 19 0x47806e08f06cae006a008466090c62047c6009845e12705809805403705312705217044c09804657043400942c0574240d841c058404080400)) (.sum 26 20 0x1b001b823006ca6401a800446601b118004c45e066016004c054052313004c0460ae10d008c42a48410980bc424024307811841c09210601244141121018080402))) (.step 41 (.sum 19 17 0x2306c018cc27188223009c5eae8b406151b0291744c1308c210c84e1603418038280f0489a0223400) (.step 44 (.step 55 (.sum 21 16 0x72037007198518c41cc5e13e2e415168390a84544c0e4230730c0728582341c13a090590202c80811c00) (.sum 26 19 0x6c006ea6401a800446601b118004c45e049016004c054046014c124052052313004c0460ae10d008c42a48410980bc42402430781b040802610102c8400)) (.sum 19 16 0x360d8031986e3109c5eae8b4d81604c2a08053130a45d1304c2309c2c07824270309a0259400))))) (.step 53 (.sum 23 18 0x2a00350034660698c40731801ca2f04f45c4148b41d51301c823039432072858a810a00aa1101542008c8380b102016202023400) (.step 52 (.step 40 (.step 43 (.step 55 (.step 63 (.step 36 (.sum 21 20 0x4c3f4c01b8048cc364621322f073172b88b40c85011a260261204c88009c3a132180730b06c8380e41204e080270302c80803c00) (.sum 24 21 0x5807e29006e81006a00446606c46204c45e02305001ec4c0580480a44400524382b843405243000642a15042603642400ac1e06941c00640a00c40802f404)) (.step 64 (.step 44 (.sum 21 15 0x981f8048cc364621322f0a5172b88b42605808c281711304c08c2642c1a60e0390480c81017c04) (.sum 15 9 0x108080dc317042c0c30185830586090c06)) (.step 44 (.sum 20 18 0x70800c07e014661b4621345e0c45cae45a0f8580b0502744c0c0460744003c380c42c1b41c03c140b40400c00) (.step 65 (.sum 20 18 0xf882070800c07e014661b4621345e0c45cae45a0b0502744c0c0460744003c380c42c1b41c03c140b40400c00) (.step 66 (.step 36 (.sum 21 21 0x98840e0403001b8048cc364621322f03b172b88b40c85011a260261204c88009c3a0c21803b0b06c8380e41404e080270302c80811c00) (.sum 26 21 0xd80840118208124080f2401a800446601b118804c45e06c016011805601c31300d804804911000924380ae10d00d842a6e4109810842403730780924140261010236400)) (.sum 21 15 0x98210048cc364621322f0a5172b88b40605808c281711304c08c2642c1a60e0390484c81817c04)))))) (.step 41 (.step 67 (.step 58 (.sum 15 8 0x110c41d20370c641898211920c1414) (.step 59 (.sum 26 20 0xf201d800c0741b001bbc9006a001119806c460013117811805606c0148148c4c08c11001e443e04610e02b843403610a9b9042604210900dcc1e0491030098404) (.sum 13 3 0x221a0ecc3c))) (.sum 26 18 0x1302186c006ef2401a800446601b118004c45e04601581b005205231302b843403610a9b9042604210900dcc1e09210601244140261010118400)) (.step 44 (.sum 26 21 0x6c006e86401a8040068001119806c460013117812405801b015004c05200b0140148c4c01b011802043e0ae10d006c42a384109809c42401c307806c41c00b1010040400) (.sum 26 19 0x6c006ef2401a800446601b118004c45e06c016011805303f8148148c4c01311000264380ae10d00d842a6e41098108424037307812440c02610102a2400)))) (.step 43 (.step 59 (.step 44 (.step 55 (.step 63 (.step 36 (.sum 20 21 0xd87e460769806e014661b4621345e0345cae45a0d8580a8560d848364402343e0dc3a1343005c2c1b41c02c1a074120dc100b404) (.sum 26 21 0x19407e27801ba9b006a0031198144462039117808c056005713019404809e110013c43820a10d013c43001610a8cb042603a1090065c1e046107005840a02c10200b0404)) (.sum 21 15 0x981f8048cc364621322f0a5172b88b42605808c281711304c08c2642c1a60e0390480c81017c04)) (.sum 15 7 0x41da0370c6420b031304230c3e)) (.sum 12 3 0x858856c06)) (.step 55 (.sum 21 16 0x2603b4c01b8048cc364621322f0a5172b88b4118501b2260990f04c8602642c1a60e0390480c81017c04) (.step 44 (.sum 27 21 0x144006edf600d401a01a0006233014446001c88bc0db01600e402b011805407b3898046011801a21f082843402e0854bec1098100212017dc1e023083804f103805820400b0404) (.sum 12 3 0x858856c06)))) (.step 44 (.step 55 (.step 63 (.step 36 (.sum 21 20 0x4c3f4c01b8048cc364621322f073172b88b40985804c2b0321404689809848132200270e84c8601cc2c1b20e0390482c80803c00) (.sum 24 21 0x5807e29006e81006a00446606c46204c45e02305001ec4c0580480a44400524382b843405243000642a15042603642400ac1e06941c00640a00c40802f404)) (.sum 21 15 0x981f8048cc364621322f0a5172b88b42605808c281711304c08c2642c1a60e0390480c81017c04)) (.sum 25 21 0x6c006ecc803502001a00088cc06c46002622f01011702480b008c054016028052313011808c04043e15c21a01310a942084c07c42402860f01b107001881c02c404)) (.step 55 (.step 64 (.sum 15 9 0x108080dc317042c0c30185830586090c06) (.step 65 (.sum 23 18 0x1304104c080d200d40111983623104c45e0580a01c31302622002643857086824109818212004c1e0d88380990501620201a400) (.step 54 (.step 66 (.step 36 (.sum 21 21 0x98840e0403001b8190d8024661b231099178368b95c45a04c2b08d130130902644004e1d0610c01d8583641c0720a0270302c80805400) (.sum 19 17 0x1084011040420018364006a070b0041200a2000c3802854810980a120141e02838030503e0301402)) (.sum 21 15 0x98210048cc364621322f0a5172b88b40605808c281711304c08c2642c1a60e0390484c81817c04)) (.sum 20 19 0x4c06e3286c5006a014661b4621345e8645a520581b44c1344009c382843409c3009c2c02c2406c1c09c0c1fc0481c00)))) (.step 54 (.step 67 (.step 59 (.sum 18 18 0x81d8406e061b2006a081600c4c05100143e030e00c2e030a90426030900c1e030700c0c110180c02) (.sum 13 3 0x221a0ecc3c)) (.sum 26 19 0x4c0861b001b823006cf2401a800446601b118004c45e0660160148c4c0ae10d00d842a6e41098108424037307811841c09210601244141121018080402)) (.sum 20 15 0x4906c0146611c6209c601345eae45a6c058030502e44c13046134321342c0741226404b2400)))))) (.step 55 (.step 63 (.step 36 (.sum 23 20 0x390fce401b8032330a24620e48bc1bb1720a22d06944c0390901c91000e61d0724300ab8582570701520901cc100398180c90202760203cc00) (.step 68 (.sum 26 21 0x27808801601fa9b006a00311981444620391178151c4c016012027844004f10f813c43820a10d005842a32c10980e8424019707811841c03910300b040802c101008c400) (.sum 15 8 0x211021fa0370c4a109030f06180c0a))) (.step 64 (.sum 15 7 0x42020370850186030b060b0c12) (.step 54 (.step 69 (.sum 23 18 0x260450980800580d9a401a80223306c4620988bc0b11703862604c44057086824109818212004c1e0d883813105016202014400) (.sum 23 18 0x2604502606cd200d40111983623104c45e0540a01c31302622004c43857086824109818212004c1e0d48381310300420402e404)) (.step 56 (.sum 20 18 0x30801007e6c0704606c014661b4621345eae45a2b44c100460344001c381042c01c140441211c0c2640444c00) (.step 70 (.sum 14 6 0x62338702140c1c7020c02) (.sum 20 18 0x4608c030801007e014661b4621345eae45a2b44c100460344001c381042c01c140441211c0c6c40826404b0c00)))))) (.step 54 (.step 44 (.sum 25 21 0x6c006e01603660401a81180d000446603623001311780808b812405804902a00e014029189809204602321f0ae10d008c85495042603b212012b0780d883802c404) (.step 67 (.step 59 (.sum 18 18 0x81d8406e061b2006a081600c4c05100143e030e00c2e030a90426030900c1e030700c0c110180c02) (.sum 13 3 0x221a0ecc3c)) (.sum 26 19 0x4c0861b001b823006cf2401a800446601b118004c45e0660160148c4c0ae10d00d842a6e41098108424037307811841c09210601244141121018080402))) (.step 41 (.sum 19 17 0xc06e460d803198423105c60138bd5d169b0291744c1308c270c842160341803828090489a0223400) (.step 44 (.sum 27 21 0x144006edf600d401a01a0006233014446001c88bc0db016008c02a013c05207b3898046011801a21f082843402e0854bec1098100212017dc1e023083802c102005820201c8400) (.sum 24 19 0x47806e1b906cae006a008466044c62093c6009845e36005807705308f05217044c09804657043409843200942c05742408f40c130404590400)))))) (.step 41 (.step 55 (.sum 21 16 0x720370e41a0038cc28c620e62f09f1720a8b411852146260730f0398601cc2c11a0e02b0480981016404) (.step 54 (.sum 25 20 0x13003702301b33200d4098068002233011918804c8c004c45e05e62601310f057086804c42a50821301f10900a183c08c41c09820c026105010080c00c404) (.sum 19 20 0x460d9001a8583400c661b8c427179ba2d040546c0a447130202305c3c40868110b012120341803828210309a0223400))) (.step 44 (.sum 25 18 0x27600d41c806800623305111881c88bc05845c07202c03901482a38980e443c41421a06c109812084800dc1e08c20e02c1020160808170400) (.sum 25 18 0x27600d41c806800623305111881c88bc05845c05802c03901482a38980e443c41421a06c109812084800dc1e08c20e0391030160808170400)))))))
  h (by decide +kernel)
theorem row (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 <= 1)
 (nd:u=0 -> 0<n -> 0<g -> n-n%2 <= D /\ (D+e<=0 \/ 8∣D+2*e))
 (no:0<g -> i<=e) (pol:g=0 -> w<=0 \/ 1<= i \/ 2<= a) (src:g=0 -> e=1 -> i+v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g -> r+i<2*g -> w+r<a+2*g -> u=0 /\ 0<n /\
   (a+2*g-w-r<=n \/ 2*g-r-i<=2*n))
 (pay1:(g-z)/32-((g-z)/32)%2+2*(z/32)<=d₁)
 (pay2:-2*((e+u)%8)<=d₂)
 (near:u=0 -> 0<n -> 0<g -> (n+e)%8<=1 /\
  8*((n+e)/8-((n+e)/8)%2)-2*e<=d₂)
 (cuts:ush i r e w g a z u D χ)
 (g0:g=0) (wi:w<=r+i) (zero:w<0 -> -w<=k) (z3:v=1 -> 2<=r/\w<=0/\(w<0 -> 1-w<=k)) (zl:-(k-r+w)<=D \/ k-r+w<=D) :
 0<=54*k+19*r-19*e-16*w-27*g+108*i-38*b-108*v+19*χ+174*d₁+19*uhd i v r w g-12*z+27*d₂ := by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 have sn:0<=uhd i v r w g:=by unfold uhd;split <;> simp
 have sm0:=mid.small g0
 by_contra! bad
 have f0 : 0 <= i := by clear * - ii;omega
 have f1 : 0 <= b := by clear * - bn;omega
 have f2 : 0 <= i+(-b) := by clear * - bi;omega
 have f3 : 0 <= v := by clear * - vn;omega
 have f4 : 0 <= (1)+(-i)+(-v) := by clear * - iv;omega
 have f5 : 0 <= e := by clear * - en;omega
 have f6 : 0 <= (1)+(-e) := by clear * - eu;omega
 have f7 : 0 <= r := by clear * - rn;omega
 have f8 : 0 <= a := by clear * - an;omega
 have f9 : 0 <= z := by clear * - zn;omega
 have f10 : 0 <= r+(-e)+(-2)*((r-e)/2) := by clear * - er;omega
 have f11 : 0 <= (-r)+e+(2)*((r-e)/2) := by clear * - er;omega
 have f12 : 0 <= ((r-e)/2) := by clear * - er rn en eu;omega
 have f13 : 0 <= k+i := by clear * - ki;omega
 have f14 : 0 <= (2)*k+(-w)+(3)*i+(-b)+(-4)*v := by clear * - so;omega
 have f15 : 0 <= g+(-32)*(g/32) := by clear * - gd;omega
 have f16 : 0 <= (-g)+(32)*(g/32) := by clear * - gd;omega
 have f17 : 0 <= z+(-32)*(z/32) := by clear * - zd;omega
 have f18 : 0 <= (-z)+(32)*(z/32) := by clear * - zd;omega
 have f19 : 0 <= (g/32)+(-(z/32))+(-2)*(((g-z)/32)/2) := by clear * - gd zd;omega
 have f20 : 0 <= (1)+(-(g/32))+(z/32)+(2)*(((g-z)/32)/2) := by clear * - gd zd;omega
 have f21 : 0 <= k+(-r)+w+z+(-u) := by clear * - ord;omega
 have f22 : 0 <= (-k)+r+(-w)+(-z)+u := by clear * - ord;omega
 have f23 : 0 <= e+u+(-8)*((e+u)/8) := by clear * - tw;omega
 have f24 : 0 <= (1)+(-e)+(-u)+(8)*((e+u)/8) := by clear * - tw;omega
 have f25 : 0 <= (2)+(-2)*e+D+(-u)+(8)*((e+u)/8) := by clear * - tw en eu lo;omega
 have f26 : 0 <= d₁+(-2)*(z/32)+(-2)*(((g-z)/32)/2) := by clear * - pay1 zd;omega
 have f27 : 0 <= xx := by clear * - xn;omega
 have f28 : 0 <= r+i+(-2)*xx := by clear * - xu;omega
 have f29 : 0 <= (1)+(-y0) := by clear * - yu;omega
 have f30 : 0 <= χ+(-2)*(χ/2) := by clear * - xe;omega
 have f31 : 0 <= (-χ)+(2)*(χ/2) := by clear * - xe;omega
 have f32 : 0 <= (1)+χ+xx := by clear * - xl;omega
 have f33 : 0 <= xx+(-2)*(xx/2) := by clear * - xn;omega
 have f34 : 0 <= (1)+(-xx)+(2)*(xx/2) := by clear * - xn;omega
 have f35 : (0 <= r+e+w+(-g)+(-z)+(-a)+χ+(-4)*xx+y0 \/ 0 <= g+(-D)+(-u)+χ) := by clear * - tie;omega
 have f36 : (0 <= r+e+w+(-2)*g+D+(-z)+(-a)+u+(-4)*xx+y0 \/ 0 <= (-g)+D+u+(-χ)) := by clear * - tie;omega
 have f37 : 0 <= g := by clear * - g0;omega
 have f38 : 0 <= (-g) := by clear * - g0;omega
 have f39 : 0 <= r+(-w)+i := by clear * - wi;omega
 have f40 : (0 <= w \/ 0 <= k+w) := by clear * - zero;omega
 have f41 : (0 <= (-v) \/ (0 <= (-2)+r /\ 0 <= (-w))) := by clear * - z3 vn iv ii;omega
 have f42 : (0 <= k+(-r)+w+D \/ 0 <= (-k)+r+(-w)+D) := by clear * - zl;omega
 have f43 : (0 <= (-w) \/ (0 <= (-1)+i \/ 0 <= (-2)+a)) := by clear * - pol g0;omega
 have f44 : (0 <= (-e) \/ 0 <= (-i)+(-v)) := by clear * - src g0 eu;omega
 have f45 : 0 <= d₁ := by clear * - pay1 g0 gd zd zn;omega
 have f46 : 0 <= k+w+i := by clear * - zero ki ii;omega
 have f47 : 0 <= (uhd i v r w g) := by clear * - sn;omega
 have f48 : 0 <= (2)*e+(2)*u+(-16)*((e+u)/8)+d₂ := by clear * - pay2;omega
 have f49 : 0 <= (2)+d₂ := by clear * - pay2 tw;omega
 have f50 : 0 <= (2)*e+D+u+(-8)*((e+u)/8) := by clear * - tw en eu lo;omega
 have f51 : 0 <= (-1)+(-54)*k+(-19)*r+(19)*e+(16)*w+(27)*g+(-108)*i+(38)*b+(108)*v+(-174)*d₁+(12)*z+(-19)*χ+(-27)*d₂+(-19)*(uhd i v r w g) := by clear * - bad;omega
 have f52 : (0 <= (-(χ/2)) \/ 0 <= (-1)+(χ/2)) := by clear * - ii;omega
 have f53 : (0 <= (-1)+(-(((g-z)/32)/2)) \/ 0 <= (((g-z)/32)/2)) := by clear * - ii;omega
 have f54 : (0 <= (-k) \/ 0 <= (-1)+k) := by clear * - ii;omega
 have f55 : (0 <= (-1)+(-((e+u)/8)) \/ 0 <= ((e+u)/8)) := by clear * - ii;omega
 have f56 : (0 <= (-v) \/ 0 <= (-1)+v) := by clear * - ii;omega
 have f57 : (0 <= (-w) \/ 0 <= (-1)+w) := by clear * - ii;omega
 have f58 : (0 <= (-r) \/ 0 <= (-1)+r) := by clear * - ii;omega
 have f59 : (0 <= (-1)+(-(χ/2)) \/ 0 <= (χ/2)) := by clear * - ii;omega
 have f60 : (0 <= (-(xx/2)) \/ 0 <= (-1)+(xx/2)) := by clear * - ii;omega
 have f61 : (0 <= (1)+(-((r-e)/2)) \/ 0 <= (-2)+((r-e)/2)) := by clear * - ii;omega
 have f62 : (0 <= (-((e+u)/8)) \/ 0 <= (-1)+((e+u)/8)) := by clear * - ii;omega
 have f63 : (0 <= (2)+(-D) \/ 0 <= (-3)+D) := by clear * - ii;omega
 have f64 : (0 <= (3)+(-((r-e)/2)) \/ 0 <= (-4)+((r-e)/2)) := by clear * - ii;omega
 have f65 : (0 <= (-e) \/ 0 <= (-1)+e) := by clear * - ii;omega
 have f66 : (0 <= (3)+(-D) \/ 0 <= (-4)+D) := by clear * - ii;omega
 have f67 : (0 <= (-1)+(-χ) \/ 0 <= χ) := by clear * - ii;omega
 have f68 : (0 <= (-3)+(-(χ/2)) \/ 0 <= (2)+(χ/2)) := by clear * - ii;omega
 have f69 : (0 <= (4)+(-xx) \/ 0 <= (-5)+xx) := by clear * - ii;omega
 have f70 : (0 <= (1)+(-k) \/ 0 <= (-2)+k) := by clear * - ii;omega
 exact cert (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf i) (.branch 2 (.leaf b) (.leaf v))) (.branch 4 (.leaf e) (.branch 5 (.leaf r) (.leaf a)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf ((r-e)/2)) (.leaf k))) (.branch 10 (.leaf w) (.branch 11 (.leaf g) (.leaf (g/32)))))) (.branch 18 (.branch 15 (.branch 13 (.leaf (z/32)) (.branch 14 (.leaf (((g-z)/32)/2)) (.leaf u))) (.branch 16 (.leaf ((e+u)/8)) (.branch 17 (.leaf D) (.leaf d₁)))) (.branch 21 (.branch 19 (.leaf xx) (.branch 20 (.leaf y0) (.leaf χ))) (.branch 23 (.branch 22 (.leaf (χ/2)) (.leaf (xx/2))) (.branch 24 (.leaf (uhd i v r w g)) (.leaf d₂)))))) ⟨⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,f7⟩⟩⟩,⟨⟨⟨f8,f9⟩,⟨f10,f11⟩⟩,⟨⟨f12,f13⟩,⟨f14,⟨f15,f16⟩⟩⟩⟩⟩,⟨⟨⟨⟨f17,f18⟩,⟨f19,f20⟩⟩,⟨⟨f21,f22⟩,⟨f23,⟨f24,f25⟩⟩⟩⟩,⟨⟨⟨f26,f27⟩,⟨f28,f29⟩⟩,⟨⟨f30,f31⟩,⟨f32,⟨f33,f34⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f35,f36⟩,⟨f37,f38⟩⟩,⟨⟨f39,f40⟩,⟨f41,⟨f42,f43⟩⟩⟩⟩,⟨⟨⟨f44,f45⟩,⟨f46,f47⟩⟩,⟨⟨f48,f49⟩,⟨f50,⟨f51,f52⟩⟩⟩⟩⟩,⟨⟨⟨⟨f53,f54⟩,⟨f55,f56⟩⟩,⟨⟨f57,f58⟩,⟨f59,⟨f60,f61⟩⟩⟩⟩,⟨⟨⟨f62,f63⟩,⟨f64,f65⟩⟩,⟨⟨f66,f67⟩,⟨f68,⟨f69,f70⟩⟩⟩⟩⟩⟩⟩
end F75A
namespace F75B
open ugQ
private noncomputable def tbl : Lean.RArray Formula := (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 0))) (.leaf (.le (.num 0) (.add (.var 0) (.neg (.var 1)))))) (.branch 3 (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 0))) (.neg (.var 2))))) (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 3))))))) (.branch 6 (.branch 5 (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL (2) (.var 4)) (.neg (.var 5))) (.mulL (3) (.var 0))) (.neg (.var 1))) (.mulL (-4) (.var 2))))) (.leaf (.le (.num 0) (.add (.neg (.var 6)) (.mulL (32) (.var 7)))))) (.branch 7 (.leaf (.le (.num 0) (.add (.add (.var 8) (.var 0)) (.mulL (-2) (.var 9))))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.var 10)) (.var 9))))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (.le (.num 0) (.add (.neg (.num 32)) (.var 6)))) (.leaf (.le (.num 0) (.neg (.var 11))))) (.branch 11 (.leaf (.le (.num 0) (.add (.var 8) (.neg (.var 6))))) (.leaf (.le (.num 0) (.add (.add (.var 8) (.neg (.var 5))) (.var 0)))))) (.branch 14 (.branch 13 (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL (-2) (.var 8)) (.var 5)) (.mulL (-2) (.var 0))) (.mulL (4) (.var 2))) (.var 12)))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.var 13)) (.neg (.var 7)))))) (.branch 15 (.leaf (.le (.num 0) (.add (.num 2) (.var 14)))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-54) (.var 4))) (.mulL (-19) (.var 8))) (.mulL (19) (.var 3))) (.mulL (16) (.var 5))) (.mulL (27) (.var 6))) (.mulL (-108) (.var 0))) (.mulL (38) (.var 1))) (.mulL (108) (.var 2))) (.mulL (-174) (.var 13))) (.mulL (12) (.var 11))) (.mulL (-19) (.var 10))) (.mulL (-27) (.var 14))) (.mulL (-19) (.var 12)))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 sumFalse c tbl
  (.sum 23 16 0x1083c361072b820d09841808082c4f10503020908fc1013081c13103015e050d840813080c9810102c201384400)
  h (by decide +kernel)
theorem row (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 <= 1)
 (nd:u=0 -> 0<n -> 0<g -> n-n%2 <= D /\ (D+e<=0 \/ 8∣D+2*e))
 (no:0<g -> i<=e) (pol:g=0 -> w<=0 \/ 1<= i \/ 2<= a) (src:g=0 -> e=1 -> i+v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g -> r+i<2*g -> w+r<a+2*g -> u=0 /\ 0<n /\
   (a+2*g-w-r<=n \/ 2*g-r-i<=2*n))
 (pay1:(g-z)/32-((g-z)/32)%2+2*(z/32)<=d₁)
 (pay2:-2*((e+u)%8)<=d₂)
 (near:u=0 -> 0<n -> 0<g -> (n+e)%8<=1 /\
  8*((n+e)/8-((n+e)/8)%2)-2*e<=d₂)
 (cuts:ush i r e w g a z u D χ)
 (ge:4<=g) (zz:z=0) (ve:v=1 -> e=1) (gr:g<=r) (far:2*g<=w+r\/2*g-i<=r) (fd:5*g<=4*r\/2*g<=w+r)
 (wi:w<=r+i) (wc:w<=2*r+i) (away:2*g<=r+i \/ a+2*g<=w+r) :
 0<=54*k+19*r-19*e-16*w-27*g+108*i-38*b-108*v+19*χ+174*d₁+19*uhd i v r w g-12*z+27*d₂ := by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 have sn:0<=uhd i v r w g:=by unfold uhd;split <;> simp
 have gp:0<g:=by omega
 have sg:2*r-w+2*i-4*v<=uhd i v r w g:=by unfold uhd;rw [if_neg gp.ne'];exact le_max_right _ _
 by_contra! bad
 have f0 : 0 <= i := by clear * - ii;omega
 have f1 : 0 <= i+(-b) := by clear * - bi;omega
 have f2 : 0 <= (1)+(-i)+(-v) := by clear * - iv;omega
 have f3 : 0 <= (1)+(-e) := by clear * - eu;omega
 have f4 : 0 <= (2)*k+(-w)+(3)*i+(-b)+(-4)*v := by clear * - so;omega
 have f5 : 0 <= (-g)+(32)*(g/32) := by clear * - gd;omega
 have f6 : 0 <= r+i+(-2)*xx := by clear * - xu;omega
 have f7 : 0 <= (1)+χ+xx := by clear * - xl;omega
 have f8 : 0 <= (-32)+g := by clear * - ge gd;omega
 have f9 : 0 <= (-z) := by clear * - zz;omega
 have f10 : 0 <= r+(-g) := by clear * - gr;omega
 have f11 : 0 <= r+(-w)+i := by clear * - wi;omega
 have f12 : 0 <= (-2)*r+w+(-2)*i+(4)*v+(uhd i v r w g) := by clear * - sg;omega
 have f13 : 0 <= (1)+d₁+(-(g/32)) := by clear * - pay1 zz gd;omega
 have f14 : 0 <= (2)+d₂ := by clear * - pay2 tw;omega
 have f15 : 0 <= (-1)+(-54)*k+(-19)*r+(19)*e+(16)*w+(27)*g+(-108)*i+(38)*b+(108)*v+(-174)*d₁+(12)*z+(-19)*χ+(-27)*d₂+(-19)*(uhd i v r w g) := by clear * - bad;omega
 exact cert (.branch 7 (.branch 3 (.branch 1 (.leaf i) (.branch 2 (.leaf b) (.leaf v))) (.branch 5 (.branch 4 (.leaf e) (.leaf k)) (.branch 6 (.leaf w) (.leaf g)))) (.branch 11 (.branch 9 (.branch 8 (.leaf (g/32)) (.leaf r)) (.branch 10 (.leaf xx) (.leaf χ))) (.branch 13 (.branch 12 (.leaf z) (.leaf (uhd i v r w g))) (.branch 14 (.leaf d₁) (.leaf d₂))))) ⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,f7⟩⟩⟩,⟨⟨⟨f8,f9⟩,⟨f10,f11⟩⟩,⟨⟨f12,f13⟩,⟨f14,f15⟩⟩⟩⟩
end F75B
namespace F75L
open ugQ
private def tbl : Lean.RArray Formula := (.branch 47 (.branch 23 (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 0))) (.leaf (.le (.num 0) (.var 1)))) (.branch 3 (.leaf (.le (.num 0) (.add (.var 0) (.neg (.var 1))))) (.branch 4 (.leaf (.le (.num 0) (.var 2))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 0))) (.neg (.var 2)))))))) (.branch 8 (.branch 6 (.leaf (.le (.num 0) (.var 3))) (.branch 7 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 3))))) (.leaf (.le (.num 0) (.var 4))))) (.branch 9 (.leaf (.le (.num 0) (.var 5))) (.branch 10 (.leaf (.le (.num 0) (.add (.add (.var 6) (.neg (.var 3))) (.mulL (-2) (.var 7))))) (.leaf (.le (.num 0) (.add (.add (.neg (.var 6)) (.var 3)) (.mulL (2) (.var 7))))))))) (.branch 17 (.branch 14 (.branch 12 (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL (2) (.var 8)) (.neg (.var 9))) (.mulL (3) (.var 0))) (.neg (.var 1))) (.mulL (-4) (.var 2))))) (.branch 13 (.leaf (.le (.num 0) (.add (.var 10) (.mulL (-32) (.var 11))))) (.leaf (.le (.num 0) (.add (.neg (.var 10)) (.mulL (32) (.var 11))))))) (.branch 15 (.leaf (.le (.num 0) (.add (.var 5) (.mulL (-32) (.var 12))))) (.branch 16 (.leaf (.le (.num 0) (.add (.neg (.var 5)) (.mulL (32) (.var 12))))) (.leaf (.le (.num 0) (.add (.add (.add (.num 1) (.neg (.var 11))) (.var 12)) (.mulL (2) (.var 13)))))))) (.branch 20 (.branch 18 (.leaf (.le (.num 0) (.add (.add (.add (.add (.var 8) (.neg (.var 6))) (.var 9)) (.var 5)) (.neg (.var 14))))) (.branch 19 (.leaf (.le (.num 0) (.add (.add (.add (.add (.neg (.var 8)) (.var 6)) (.neg (.var 9))) (.neg (.var 5))) (.var 14)))) (.leaf (.le (.num 0) (.add (.add (.add (.num 1) (.neg (.var 3))) (.neg (.var 14))) (.mulL (8) (.var 15))))))) (.branch 21 (.leaf (.le (.num 0) (.add (.add (.add (.add (.num 2) (.mulL (-2) (.var 3))) (.var 16)) (.neg (.var 14))) (.mulL (8) (.var 15))))) (.branch 22 (.leaf (.le (.num 0) (.add (.add (.var 17) (.mulL (-2) (.var 12))) (.mulL (-2) (.var 13))))) (.leaf (.le (.num 0) (.var 18)))))))) (.branch 35 (.branch 29 (.branch 26 (.branch 24 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 18))))) (.branch 25 (.leaf (.le (.num 0) (.add (.var 19) (.mulL (-2) (.var 20))))) (.leaf (.le (.num 0) (.add (.neg (.var 19)) (.mulL (2) (.var 20))))))) (.branch 27 (.leaf (.le (.num 0) (.add (.add (.num 1) (.var 19)) (.var 21)))) (.branch 28 (.leaf (.le (.num 0) (.add (.var 21) (.mulL (-2) (.var 22))))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 21))) (.mulL (2) (.var 22)))))))) (.branch 32 (.branch 30 (.leaf (.alt (.le (.num 0) (.neg (.var 21))) (.alt (.le (.num 0) (.add (.neg (.var 10)) (.var 21))) (.alt (.le (.num 0) (.add (.neg (.var 21)) (.mulL (2) (.var 22)))) (.le (.num 0) (.add (.add (.neg (.num 1)) (.neg (.var 19))) (.neg (.var 21)))))))) (.branch 31 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.var 6)) (.neg (.var 3))) (.neg (.var 9))) (.mulL (2) (.var 10))) (.neg (.var 16))) (.var 5)) (.var 4)) (.neg (.var 14))) (.mulL (4) (.var 21))) (.neg (.var 18)))) (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.var 6)) (.neg (.var 3))) (.neg (.var 9))) (.var 10)) (.var 5)) (.var 4)) (.neg (.var 19))) (.mulL (4) (.var 21))) (.neg (.var 18)))))) (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.var 6) (.var 3)) (.var 9)) (.neg (.var 10))) (.neg (.var 5))) (.neg (.var 4))) (.var 19)) (.mulL (-4) (.var 21))) (.var 18))) (.le (.num 0) (.add (.add (.add (.var 10) (.neg (.var 16))) (.neg (.var 14))) (.var 19))))))) (.branch 33 (.leaf (.le (.num 0) (.add (.neg (.num 32)) (.var 10)))) (.branch 34 (.leaf (.le (.num 0) (.neg (.var 5)))) (.leaf (.le (.num 0) (.add (.var 3) (.neg (.var 0))))))))) (.branch 41 (.branch 38 (.branch 36 (.leaf (.le (.num 0) (.add (.var 3) (.neg (.var 2))))) (.branch 37 (.leaf (.le (.num 0) (.add (.add (.add (.neg (.var 6)) (.neg (.var 9))) (.mulL (2) (.var 10))) (.var 4)))) (.leaf (.le (.num 0) (.add (.add (.add (.var 6) (.var 9)) (.mulL (-2) (.var 10))) (.neg (.var 4))))))) (.branch 39 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.num 2) (.mulL (4) (.var 6))) (.mulL (-2) (.var 3))) (.mulL (-5) (.var 9))) (.mulL (4) (.var 10))) (.mulL (5) (.var 0))))) (.branch 40 (.leaf (.alt (.le (.num 0) (.add (.var 6) (.neg (.var 10)))) (.le (.num 0) (.add (.add (.add (.mulL (2) (.var 6)) (.neg (.var 9))) (.var 0)) (.mulL (-4) (.var 2)))))) (.leaf (.alt (.le (.num 0) (.add (.var 6) (.neg (.var 10)))) (.alt (.le (.num 0) (.neg (.var 2))) (.both (.le (.num 0) (.add (.neg (.num 1)) (.var 4))) (.le (.num 0) (.add (.num 1) (.neg (.var 4))))))))))) (.branch 44 (.branch 42 (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL (-2) (.var 6)) (.var 9)) (.mulL (-2) (.var 0))) (.mulL (4) (.var 2))) (.var 23)))) (.branch 43 (.leaf (.le (.num 0) (.add (.add (.num 1) (.var 17)) (.neg (.var 11))))) (.leaf (.le (.num 0) (.var 23))))) (.branch 45 (.leaf (.le (.num 0) (.add (.add (.add (.mulL (2) (.var 3)) (.mulL (2) (.var 14))) (.mulL (-16) (.var 15))) (.var 24)))) (.branch 46 (.leaf (.le (.num 0) (.add (.num 2) (.var 24)))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-54) (.var 8))) (.mulL (-19) (.var 6))) (.mulL (19) (.var 3))) (.mulL (16) (.var 9))) (.mulL (27) (.var 10))) (.mulL (-108) (.var 0))) (.mulL (38) (.var 1))) (.mulL (108) (.var 2))) (.mulL (-174) (.var 17))) (.mulL (12) (.var 5))) (.mulL (-19) (.var 19))) (.mulL (-27) (.var 24))) (.mulL (-19) (.var 23))))))))))) (.branch 71 (.branch 59 (.branch 53 (.branch 50 (.branch 48 (.leaf (.alt (.le (.num 0) (.add (.num 5) (.neg (.var 15)))) (.le (.num 0) (.add (.neg (.num 6)) (.var 15))))) (.branch 49 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 4)) (.neg (.var 20)))) (.le (.num 0) (.add (.num 3) (.var 20))))) (.leaf (.alt (.le (.num 0) (.add (.num 3) (.neg (.var 22)))) (.le (.num 0) (.add (.neg (.num 4)) (.var 22))))))) (.branch 51 (.leaf (.alt (.le (.num 0) (.add (.num 12) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 13)) (.var 7))))) (.branch 52 (.leaf (.alt (.le (.num 0) (.neg (.var 17))) (.le (.num 0) (.add (.neg (.num 1)) (.var 17))))) (.leaf (.alt (.le (.num 0) (.add (.num 26) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 27)) (.var 6)))))))) (.branch 56 (.branch 54 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 19)))) (.le (.num 0) (.var 19)))) (.branch 55 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 20)))) (.le (.num 0) (.var 20)))) (.leaf (.alt (.le (.num 0) (.add (.num 22) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 23)) (.var 6))))))) (.branch 57 (.leaf (.alt (.le (.num 0) (.add (.num 10) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 11)) (.var 7))))) (.branch 58 (.leaf (.alt (.le (.num 0) (.add (.num 21) (.neg (.var 8)))) (.le (.num 0) (.add (.neg (.num 22)) (.var 8))))) (.leaf (.alt (.le (.num 0) (.add (.num 23) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 24)) (.var 6))))))))) (.branch 65 (.branch 62 (.branch 60 (.leaf (.alt (.le (.num 0) (.add (.num 11) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 12)) (.var 7))))) (.branch 61 (.leaf (.alt (.le (.num 0) (.add (.num 36) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 37)) (.var 10))))) (.leaf (.alt (.le (.num 0) (.neg (.var 1))) (.le (.num 0) (.add (.neg (.num 1)) (.var 1))))))) (.branch 63 (.leaf (.alt (.le (.num 0) (.add (.num 24) (.neg (.var 8)))) (.le (.num 0) (.add (.neg (.num 25)) (.var 8))))) (.branch 64 (.leaf (.alt (.le (.num 0) (.add (.num 6) (.neg (.var 15)))) (.le (.num 0) (.add (.neg (.num 7)) (.var 15))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 5)) (.neg (.var 20)))) (.le (.num 0) (.add (.num 4) (.var 20)))))))) (.branch 68 (.branch 66 (.leaf (.alt (.le (.num 0) (.add (.num 4) (.neg (.var 22)))) (.le (.num 0) (.add (.neg (.num 5)) (.var 22))))) (.branch 67 (.leaf (.alt (.le (.num 0) (.add (.num 57) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 58)) (.var 9))))) (.leaf (.alt (.le (.num 0) (.add (.num 30) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 31)) (.var 6))))))) (.branch 69 (.leaf (.alt (.le (.num 0) (.add (.num 14) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 15)) (.var 7))))) (.branch 70 (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 11)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 11))))) (.leaf (.alt (.le (.num 0) (.add (.num 7) (.neg (.var 15)))) (.le (.num 0) (.add (.neg (.num 8)) (.var 15)))))))))) (.branch 83 (.branch 77 (.branch 74 (.branch 72 (.leaf (.alt (.le (.num 0) (.neg (.var 13))) (.le (.num 0) (.add (.neg (.num 1)) (.var 13))))) (.branch 73 (.leaf (.alt (.le (.num 0) (.add (.num 49) (.neg (.var 8)))) (.le (.num 0) (.add (.neg (.num 50)) (.var 8))))) (.leaf (.alt (.le (.num 0) (.add (.num 73) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 74)) (.var 10))))))) (.branch 75 (.leaf (.alt (.le (.num 0) (.add (.num 24) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 25)) (.var 7))))) (.branch 76 (.leaf (.alt (.le (.num 0) (.add (.num 7) (.neg (.var 22)))) (.le (.num 0) (.add (.neg (.num 8)) (.var 22))))) (.leaf (.alt (.le (.num 0) (.add (.num 2) (.neg (.var 11)))) (.le (.num 0) (.add (.neg (.num 3)) (.var 11)))))))) (.branch 80 (.branch 78 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 9)) (.neg (.var 20)))) (.le (.num 0) (.add (.num 8) (.var 20))))) (.branch 79 (.leaf (.alt (.le (.num 0) (.add (.num 19) (.neg (.var 21)))) (.le (.num 0) (.add (.neg (.num 20)) (.var 21))))) (.leaf (.alt (.le (.num 0) (.add (.num 2) (.neg (.var 23)))) (.le (.num 0) (.add (.neg (.num 3)) (.var 23))))))) (.branch 81 (.leaf (.alt (.le (.num 0) (.add (.num 63) (.neg (.var 8)))) (.le (.num 0) (.add (.neg (.num 64)) (.var 8))))) (.branch 82 (.leaf (.alt (.le (.num 0) (.add (.num 64) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 65)) (.var 6))))) (.leaf (.alt (.le (.num 0) (.add (.num 2) (.neg (.var 17)))) (.le (.num 0) (.add (.neg (.num 3)) (.var 17))))))))) (.branch 89 (.branch 86 (.branch 84 (.leaf (.alt (.le (.num 0) (.add (.num 15) (.neg (.var 15)))) (.le (.num 0) (.add (.neg (.num 16)) (.var 15))))) (.branch 85 (.leaf (.alt (.le (.num 0) (.add (.num 128) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 129)) (.var 9))))) (.leaf (.alt (.le (.num 0) (.add (.num 130) (.neg (.var 14)))) (.le (.num 0) (.add (.neg (.num 131)) (.var 14))))))) (.branch 87 (.leaf (.alt (.le (.num 0) (.add (.num 31) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 32)) (.var 7))))) (.branch 88 (.leaf (.alt (.le (.num 0) (.add (.num 20) (.neg (.var 15)))) (.le (.num 0) (.add (.neg (.num 21)) (.var 15))))) (.leaf (.alt (.le (.num 0) (.add (.num 41) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 42)) (.var 7)))))))) (.branch 92 (.branch 90 (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 13)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 13))))) (.branch 91 (.leaf (.alt (.le (.num 0) (.add (.num 41) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 42)) (.var 10))))) (.leaf (.alt (.le (.num 0) (.add (.num 58) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 59)) (.var 9))))))) (.branch 93 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 18)) (.neg (.var 19)))) (.le (.num 0) (.add (.num 17) (.var 19))))) (.branch 94 (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.le (.num 0) (.add (.neg (.num 1)) (.var 2))))) (.leaf (.alt (.le (.num 0) (.add (.num 13) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 14)) (.var 7))))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 sumFalse c tbl
  (.step 31 (.step 30 (.sum 25 20 0xc22e06911681c88b008c45682822a04f11484f089416044609162007200f83900781c84280e4212020b0686d882c0a841013c2070581030048808230400) (.step 39 (.sum 25 18 0x508b843845ad9822a0be1148fd009c04044c04c22405211085e388009803e13021a02610b81b38344384161882062f81020370809310400) (.step 47 (.step 48 (.step 51 (.sum 17 11 0x40198a0c104540624020f848682c3206170306818200c0c) (.sum 20 20 0x570669c0606805e00c5c0dc5a09c52024481183e464344e43211c2e0d4260d4241441618c100fc0e0e40c0c4080140219400)) (.step 49 (.step 29 (.sum 14 8 0x3128c42310083ca0e8c3430b0c0a) (.step 29 (.sum 13 4 0x8313101074c38) (.step 29 (.sum 15 10 0x2031106018943108620083c407430c06160c0a) (.sum 15 9 0x506018943108620083c4074b0c06160c0a)))) (.step 53 (.step 54 (.step 55 (.step 56 (.sum 16 14 0x5070805e1c4a3440142614240c162c1414101c0e1c0c1c083c060c02) (.sum 17 19 0x1c1c0c0dc606cc0312017838901c44181f310d86864342e0a1305090182c3c12220807038480c0c02)) (.step 51 (.step 40 (.sum 25 18 0x7200c040005e00c22e0a2116a0a08a81c845226c02818811181408842d2c400e42180201098100848082c1a16420b1da1030190808490400) (.step 40 (.sum 24 21 0x4d86e79b0660e406204005e001c5c028c5a8a045401cc5206205001cc4801c83e07243601cc2e00842600842404541a02cc16012c1003140c00cc04049400) (.step 57 (.sum 26 21 0x6e287216941b9c8006227b017803045c144116a0a04540e411483cd85000f712839003e39010d839042e04f709813dc2404150689204160a370405e2c0c0801018200402) (.step 58 (.sum 15 14 0x83a087220d9018a02f0850188020f921b0c32185c30986121410) (.step 59 (.sum 13 4 0x83b21d1828c0c) (.sum 22 20 0x1041db8906613018800c5c03716be0454027148040510371200dc460260f8264360270b81f41a03705820c1200f04018c0801701033c00)))))) (.sum 19 20 0xae0cd30189c02f00c5c1b8b41515826290244a1307c990d84e17074260e8484505856080bc0e188181102012020e400))) (.sum 13 3 0x41b10d4c30)) (.step 40 (.sum 25 17 0x1c806a20002f00611705108b50504540e422913601401408842d2c4004021302010901058342c84160a42061881020190808ab0400) (.step 40 (.sum 23 18 0x4c03568005e0108b836116ab822a0984521100a03e11281c223143c401a084c34109015e0d1404160e08203e1038082010d0400) (.sum 23 18 0x4c03568005e0108b836116ab822a0984521f00a03e11281c223143c401a084c34109015e0d1404160e082022102008201158400)))))) (.step 60 (.step 51 (.sum 28 18 0x834e066195005e000f45c0195458011d4568d8045400d484e00a7c4c0039448030244603a5442003903e00e4434003942e032a422046c41a063340c023a404) (.step 49 (.sum 24 20 0x366066a0006259805e00545c02dc5a059c5805f45605604e019c4c0ed44a00e4461dc4420ed03c50043814c4340ed42c0b342202dc16090c0402dc00) (.step 59 (.sum 20 21 0x78076570664c062b805e00c5c0245a0bc5809c523204e0244a13c420983e2643609c2e17422024163c4140bc0e6640c7440611404) (.sum 20 21 0x2e07826076ae066980625805e0145c15c5a05c58134560584e13448044421303e4c4361342e0b42215c16134121e40c10c0415c00)))) (.step 51 (.sum 17 4 0x43c4019a08a80c1a) (.step 48 (.step 49 (.sum 15 9 0x878a0c43128621083c587030d06160c0a) (.step 50 (.step 61 (.sum 21 20 0x2c3d15c199040c95c062220300031701b8b409c521042703d1205707cae436112190af0b81b82c4141412e08073038ec8185c406) (.step 62 (.sum 21 19 0x1041f0360f457066ae031110180018b80dc5a04e2903d1205707cae436112190af0b85c82c25c100e6070d5030828109d406) (.sum 19 19 0x6c1f0c83d57066a40c930188062e0dc5a138a47413812250983e4c86c270b94a0a03c101781cf1030c2032c404))) (.step 52 (.step 63 (.sum 21 22 0x1300fc290682b8330d0192380c4340600062e037168138a40b44811c1f2390d83486423c2e09a1304d0902e82c1a412186080630380880404400) (.sum 23 19 0x10e01f8e90341b30662dc0c800b17021e2c02fc521ef09c0131301322509bc4201307c0990d004e1708742216e8240bf0390920305f404)) (.step 40 (.sum 21 17 0x21878d983300b170878b42fc523f4280111301389014c4204c1f0990d01385c43c1618a062f90203780931400) (.step 40 (.step 64 (.step 63 (.sum 20 20 0x9c0806807e5706600c5c0dc5a09c520c050024481183e464344e43211c2e0d4260d4241441618c100fc0e0e40c014020d400) (.step 65 (.step 66 (.sum 22 19 0x64084ef0200d807e15c19800c5c03716009c521701402a4481860f9864347790c861c2e06d08840c100df0388640c04d01036400) (.step 67 (.step 68 (.step 69 (.sum 26 19 0x3e0008a01c82201838840d9819800545c021d16805f452037a140055c4c004d120029442004c0f804c434004d0b81f041a021d0580394140277020037404) (.sum 19 9 0x6008a0910c03130162501444068300b0380e0401c06)) (.step 70 (.sum 17 18 0x10118708830437820038901c44181f310d1e864342e0a1305090182c3c12220807038480c0c02) (.sum 23 19 0x10e0230b70441d20863660cc00b17021e2c02fc521ef09c0131301322509bc4201307c0990d004e1708742216e8240bf0390920305f404))) (.step 69 (.sum 25 18 0x2e4011402288603984206cc1980058b8043c5a017e2902f8140036898009c4800a62100260f804c868009c2e05ca0d010f05800681801bc04) (.sum 17 10 0x20114508206250310810782c38061a030b018300c0a)))) (.step 69 (.sum 17 11 0x40228810410800624020f8486c0c3206170306818200c0c) (.step 71 (.sum 18 5 0x2008e402280c42410800c1c) (.step 72 (.step 73 (.sum 28 18 0x270092f4b008e00b445c12fc45a0d5c45600a044c083044a02ac03e0ab043402ac42e7a5842a07a5c1e12fc41601e1c100adc40e0ec840c07bc4040820400) (.sum 25 19 0x5b0248514121b3008e00a22e08711682f88a414504e0cf22501300f826086804c42e6cc21503670786c282c035c100f5207072103087080c069402)) (.step 74 (.sum 27 20 0x378012832a02428c8047003c45c0ca88b411d115832a027005844c06d089403900f81c821a00e442e51908540a330786f020a00a0c10089881c4a21030474202085c400) (.step 75 (.sum 25 21 0x8c00960e804a6cc02380288b821c45a0b222b00611480c00a015844a05562102500f08c087021043404a21636610a81b383c21c41607420903110381b8808170400) (.step 76 (.sum 26 22 0x940026026009603a02500d809015c023800445c01b116804c4520b3014001c44c013112001444601300f813043601310b82b842a00af07812841a01d1048047c100261010124400) (.step 77 (.step 78 (.step 79 (.step 80 (.sum 20 16 0x30a00089e1189cb009800c5204c4a03c4403c420383c03c3403c2c05c1801c160140e0440601c02) (.step 81 (.step 83 (.sum 27 20 0xff3814c834e28008684f005045c10e08b4d98115037ea2934e0850058d894234f11809801f04c0434026085c3fcf0987f9e1201b341a1ac78200fdb0385f020223da400) (.sum 22 18 0x360298218a2300273370980031700dc580271585745408c13824c4a1171082483c0b90d024c2c06d0881741815901813404)) (.step 84 (.sum 23 18 0x200541c80a27ed1380211706c22d5704541308a492e14056625014c462198842b20f0a261a0acc2c0578343610582c2021b0400) (.step 83 (.sum 16 11 0x10a880a6089e0c520c44142614240c1614100c0a0c02) (.sum 27 19 0x10e0029831c0514b7089c00508b810e1160d9822a02f845228330a00b2113073f62508a6c46319d88439fa0f08bb61a0e7ec2c10e084403670682f820202f8400))))) (.sum 23 18 0xe44f0ab09c94a1300071701462d10545400809c0c51281762101c83c0728680730b00ea0c028c1602981c04101808602014400)) (.step 85 (.step 82 (.step 80 (.step 83 (.sum 23 21 0x6800a6a1c13855c2680422e0d845aae08a82611486002804bc4828707c2af0c8a1e170d04261a08480af068a020b1b3c101f081c42f030082010d0400) (.sum 22 20 0x36029a290a40982802609c0031700dc58a0115009c5206c1380844805f1080983e0270b81b422051068134160070382e40c02d02067406)) (.step 81 (.step 86 (.sum 26 20 0xc5002b08700a0bb1827117309a00a117043845a6cc11502f84521cc01381f044c0127120bb183e22e70c8bb1c2e03670698a04142747040b6840e8da70305f0404) (.sum 15 14 0x185630a2813882684270c48188840f8a19142e382450406072406)) (.sum 25 18 0x1d5a14807e8a205f04e000b1700878b5060454017e2902f814000889802fc48017c1f00bf0b8106834043c16008e08015d030037808073400))) (.sum 22 18 0x342ab660a40151708745a16315806c5200d1304044a0711081303e1310d01342e0350908dc1614d0386c40c0c301041400)) (.step 82 (.sum 26 18 0x2882a9ff60a4039027000345c0145168039456880115009a05000aa138021c4c00e512008d44200e40f803942e028908811041a00bd030072404) (.step 87 (.sum 22 19 0x680aed982900545c21d16858c5601b1480344c1011281c44204c0f84c43404d0b80d4260350908dc1614d0385f40c0c301041400) (.step 88 (.sum 23 19 0x8d82c21c0571b30a40058b810f16017e290f784e0098980991284de2100983e04c8680270b843a1111b41405f81c7490310920305f404) (.step 89 (.sum 26 22 0xff002c80c70b010e02b81b30a4000b170043c5800bf1481cc05000b3130009c48066b10800983e00990d0009c2e021d089fe042003fd0700ff41a018f048003c0c017d01002fc00) (.sum 27 19 0x162c02c805a22e12fc45a1ab88ad3801150050226083044a05fd8840ab00f855821a02ac42e58b08540b1707813820d12fc41615b881c3b210303de2020820400))))))) (.sum 22 16 0x2ac26b3f09801317079c5a15715b0f45401113045c4a0d910855c3000706079c161170384dc0c0c701034400)))))))))) (.step 63 (.sum 22 18 0x1c82015807e15e1a20a06600d1705145a0e51488e0500a3128394300ad0982b42419b058074100a30380e40c02f01077400) (.step 90 (.sum 23 15 0x35c2d03904051007e4140cc00d17028a2c0394561340a00aa13810e260c64420728602890884c206072404) (.step 69 (.sum 17 3 0x22d201140c1a) (.step 71 (.sum 18 5 0x2008e402280c42410800c1c) (.sum 26 18 0xc3c023818008a156020002445c0f311682ac456008113022c44a00a31082ac43061e10a8187c1e00310603cc41608b103826c40c06310101a0400)))))) (.step 64 (.step 65 (.step 91 (.step 69 (.sum 17 10 0x2011450800624020f848682c3206170306818200c0c) (.sum 25 18 0x14516da0008a0d9833000b1700878b402fc52047428021512817c88c014c42004c1f00990d001385c0d0418021e0b03dd030037808087400)) (.step 68 (.sum 17 14 0x12111e0801428031301890303e621a3d0c8685c4c141a081b03058102c06) (.step 69 (.sum 21 9 0x60b69004500c220070a200c4c01e2400b1101283401c12) (.sum 17 10 0x20114508206250310810782c38061a030b018300c0a)))) (.step 69 (.sum 17 11 0x40228810410800624020f8486c0c3206170306818200c0c) (.step 71 (.sum 18 5 0x2008e402280c42410800c1c) (.step 92 (.step 76 (.sum 17 9 0x28b8804c03120107c243406170306818200c0c) (.step 78 (.step 81 (.sum 20 12 0x48a20789c900980285000c4c0444a02c4401c420183c01c3401c2c04c18) (.sum 22 18 0x82288f709ce5c26000c5c03716857454027148040510af128264460d71082f83c0e50d02fc2c0690600dc160170101b400)) (.step 80 (.sum 26 18 0x4022e05d80a0528827003845c17a116a61045410a11486a005004f01380d844c05df12852883e14a30b8130c1a2351058288c101e83030084402) (.step 81 (.sum 26 18 0x22e62e18a00a221c0282ec609c00a117043845a6cc11502f84522da014073004e07c1130049c482ec60f8bb1c2e03670689d1c102b270305f0404) (.step 82 (.step 83 (.sum 23 20 0x157171a0029a8704e00845c1b08b55c11504c2290f805009789050e0f8a1e170d04261a08480af068a020b1b3c1021781830102008201190400) (.step 93 (.sum 22 18 0x982eb890a40822882609c0031700dc5af8115009c520101440dc480260f809c2e07d0680dc1600f0401340c0170101b400) (.sum 25 19 0x1f02e851014cffb0a403904e00071700518b001cc5688022a008614408f09c03e44802362100720f803985c05142204420d0229030072808021c00))) (.step 89 (.sum 25 19 0x4e002c9e96148016c5c12fe2d06af1582b70a001444c083225041b1080ab07c15643402ae17270108009c83804e41a12fe0b07650301ef808104400) (.sum 27 19 0x162c02c805a22e12fc45a1ab88ad380115056e02800a044c10608940bfb10815601f0ab0434055885cb1610a8162e0f027041a25f882c3b210303de2020820400))))))) (.step 76 (.sum 28 19 0x4e00098f4b008e00b445c12fc45a0d5c4560adc05000a044c083044a02ac03e0ab043402ac42e7a5842a07a5c1e027041a12fc41601e1c100ec840c07bc4040820400) (.sum 22 15 0x558b8cfc26004c5c1e716855c56c3d1504585001113045c4a0d910801c181e70584dc0c0c701034400)))))) (.step 63 (.sum 20 21 0x6807e570668c0621006000c5c0dc5a09c520f850024481183e464360843211c2e0d4260d4241441618c100e40c0c4080140219400) (.step 94 (.sum 25 18 0x10cc17817c08087003f1b301980148b810e45805f22909001402d709c0dcc4c1202250a5110817c86021c422219a0a155103030481017c404) (.step 65 (.step 29 (.sum 14 8 0x21e0c4a310883ca0e8c3430b0c0a) (.step 29 (.sum 14 9 0x18784180c4820fa03a30c8c2e3040c0c) (.step 29 (.sum 25 20 0x86604115402019500fc519066003e2e032b16011d8ac02d85105742700f51303d889407044620462108660f10cc0742a843010ce16065508823a80802dc00) (.sum 22 20 0x23c2f3560803601f8570660031700dc58027158230510c3128364461d31085383c5380e9ab43014f0b01b42211f04840c0a04d01023400)))) (.step 69 (.sum 17 11 0x40228810410600624020f8486c0c3206170306818200c0c) (.step 71 (.sum 18 5 0x2008e402280c42410800c1c) (.sum 26 18 0xc3c023818008a156020002445c0f311682ac45608b014002044c08b1128028c420ab10c187842a061f07800c4180f3105826c40c06310101a0400)))))))))))) (.sum 22 15 0x1878c3c198ab06001317079c5a1571580444c117128364421570c079c161170384dc0c0c701034400))))))) (.sum 25 18 0x308b81a445a07222c023115a0a08a813c45213c225048b10039007c1c84280e4212020b0686d882c0a841013c2070581020048808390400))
  h (by decide +kernel)
theorem row (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 <= 1)
 (nd:u=0 -> 0<n -> 0<g -> n-n%2 <= D /\ (D+e<=0 \/ 8∣D+2*e))
 (no:0<g -> i<=e) (pol:g=0 -> w<=0 \/ 1<= i \/ 2<= a) (src:g=0 -> e=1 -> i+v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g -> r+i<2*g -> w+r<a+2*g -> u=0 /\ 0<n /\
   (a+2*g-w-r<=n \/ 2*g-r-i<=2*n))
 (pay1:(g-z)/32-((g-z)/32)%2+2*(z/32)<=d₁)
 (pay2:-2*((e+u)%8)<=d₂)
 (near:u=0 -> 0<n -> 0<g -> (n+e)%8<=1 /\
  8*((n+e)/8-((n+e)/8)%2)-2*e<=d₂)
 (cuts:ush i r e w g a z u D χ)
 (ge:4<=g) (zz:z=0) (ve:v=1 -> e=1) (wm:w=2*g+a-r) (wp:5*w<=4*g+4*r-2*e+5*i+2) (wv:g<=r \/ w<=2*r+i-4*v) (va:g<=r \/ (v=1 -> a=1)) :
 0<=54*k+19*r-19*e-16*w-27*g+108*i-38*b-108*v+19*χ+174*d₁+19*uhd i v r w g-12*z+27*d₂ := by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 have sn:0<=uhd i v r w g:=by unfold uhd;split <;> simp
 have gp:0<g:=by omega
 have sg:2*r-w+2*i-4*v<=uhd i v r w g:=by unfold uhd;rw [if_neg gp.ne'];exact le_max_right _ _
 by_contra! bad
 have f0 : 0 <= i := by clear * - ii;omega
 have f1 : 0 <= b := by clear * - bn;omega
 have f2 : 0 <= i+(-b) := by clear * - bi;omega
 have f3 : 0 <= v := by clear * - vn;omega
 have f4 : 0 <= (1)+(-i)+(-v) := by clear * - iv;omega
 have f5 : 0 <= e := by clear * - en;omega
 have f6 : 0 <= (1)+(-e) := by clear * - eu;omega
 have f7 : 0 <= a := by clear * - an;omega
 have f8 : 0 <= z := by clear * - zn;omega
 have f9 : 0 <= r+(-e)+(-2)*((r-e)/2) := by clear * - er;omega
 have f10 : 0 <= (-r)+e+(2)*((r-e)/2) := by clear * - er;omega
 have f11 : 0 <= (2)*k+(-w)+(3)*i+(-b)+(-4)*v := by clear * - so;omega
 have f12 : 0 <= g+(-32)*(g/32) := by clear * - gd;omega
 have f13 : 0 <= (-g)+(32)*(g/32) := by clear * - gd;omega
 have f14 : 0 <= z+(-32)*(z/32) := by clear * - zd;omega
 have f15 : 0 <= (-z)+(32)*(z/32) := by clear * - zd;omega
 have f16 : 0 <= (1)+(-(g/32))+(z/32)+(2)*(((g-z)/32)/2) := by clear * - gd zd;omega
 have f17 : 0 <= k+(-r)+w+z+(-u) := by clear * - ord;omega
 have f18 : 0 <= (-k)+r+(-w)+(-z)+u := by clear * - ord;omega
 have f19 : 0 <= (1)+(-e)+(-u)+(8)*((e+u)/8) := by clear * - tw;omega
 have f20 : 0 <= (2)+(-2)*e+D+(-u)+(8)*((e+u)/8) := by clear * - tw en eu lo;omega
 have f21 : 0 <= d₁+(-2)*(z/32)+(-2)*(((g-z)/32)/2) := by clear * - pay1 zd;omega
 have f22 : 0 <= y0 := by clear * - yn;omega
 have f23 : 0 <= (1)+(-y0) := by clear * - yu;omega
 have f24 : 0 <= χ+(-2)*(χ/2) := by clear * - xe;omega
 have f25 : 0 <= (-χ)+(2)*(χ/2) := by clear * - xe;omega
 have f26 : 0 <= (1)+χ+xx := by clear * - xl;omega
 have f27 : 0 <= xx+(-2)*(xx/2) := by clear * - xn;omega
 have f28 : 0 <= (1)+(-xx)+(2)*(xx/2) := by clear * - xn;omega
 have f29 : (0 <= (-xx) \/ (0 <= (-g)+xx \/ (0 <= (-xx)+(2)*(xx/2) \/ 0 <= (-1)+(-χ)+(-xx)))) := by clear * - odd;omega
 have f30 : (0 <= (-r)+(-e)+(-w)+(2)*g+(-D)+z+a+(-u)+(4)*xx+(-y0) \/ 0 <= (-r)+(-e)+(-w)+g+z+a+(-χ)+(4)*xx+(-y0)) := by clear * - tie;omega
 have f31 : (0 <= r+e+w+(-g)+(-z)+(-a)+χ+(-4)*xx+y0 \/ 0 <= g+(-D)+(-u)+χ) := by clear * - tie;omega
 have f32 : 0 <= (-32)+g := by clear * - ge gd;omega
 have f33 : 0 <= (-z) := by clear * - zz;omega
 have f34 : 0 <= e+(-i) := by clear * - ge no;omega
 have f35 : 0 <= e+(-v) := by clear * - ve vn iv ii en;omega
 have f36 : 0 <= (-r)+(-w)+(2)*g+a := by clear * - wm;omega
 have f37 : 0 <= r+w+(-2)*g+(-a) := by clear * - wm;omega
 have f38 : 0 <= (2)+(4)*r+(-2)*e+(-5)*w+(4)*g+(5)*i := by clear * - wp;omega
 have f39 : (0 <= r+(-g) \/ 0 <= (2)*r+(-w)+i+(-4)*v) := by clear * - wv;omega
 have f40 : (0 <= r+(-g) \/ (0 <= (-v) \/ (0 <= (-1)+a /\ 0 <= (1)+(-a)))) := by clear * - va vn iv ii;omega
 have f41 : 0 <= (-2)*r+w+(-2)*i+(4)*v+(uhd i v r w g) := by clear * - sg;omega
 have f42 : 0 <= (1)+d₁+(-(g/32)) := by clear * - pay1 zz gd;omega
 have f43 : 0 <= (uhd i v r w g) := by clear * - sn;omega
 have f44 : 0 <= (2)*e+(2)*u+(-16)*((e+u)/8)+d₂ := by clear * - pay2;omega
 have f45 : 0 <= (2)+d₂ := by clear * - pay2 tw;omega
 have f46 : 0 <= (-1)+(-54)*k+(-19)*r+(19)*e+(16)*w+(27)*g+(-108)*i+(38)*b+(108)*v+(-174)*d₁+(12)*z+(-19)*χ+(-27)*d₂+(-19)*(uhd i v r w g) := by clear * - bad;omega
 have f47 : (0 <= (5)+(-((e+u)/8)) \/ 0 <= (-6)+((e+u)/8)) := by clear * - ii;omega
 have f48 : (0 <= (-4)+(-(χ/2)) \/ 0 <= (3)+(χ/2)) := by clear * - ii;omega
 have f49 : (0 <= (3)+(-(xx/2)) \/ 0 <= (-4)+(xx/2)) := by clear * - ii;omega
 have f50 : (0 <= (12)+(-((r-e)/2)) \/ 0 <= (-13)+((r-e)/2)) := by clear * - ii;omega
 have f51 : (0 <= (-d₁) \/ 0 <= (-1)+d₁) := by clear * - ii;omega
 have f52 : (0 <= (26)+(-r) \/ 0 <= (-27)+r) := by clear * - ii;omega
 have f53 : (0 <= (-1)+(-χ) \/ 0 <= χ) := by clear * - ii;omega
 have f54 : (0 <= (-1)+(-(χ/2)) \/ 0 <= (χ/2)) := by clear * - ii;omega
 have f55 : (0 <= (22)+(-r) \/ 0 <= (-23)+r) := by clear * - ii;omega
 have f56 : (0 <= (10)+(-((r-e)/2)) \/ 0 <= (-11)+((r-e)/2)) := by clear * - ii;omega
 have f57 : (0 <= (21)+(-k) \/ 0 <= (-22)+k) := by clear * - ii;omega
 have f58 : (0 <= (23)+(-r) \/ 0 <= (-24)+r) := by clear * - ii;omega
 have f59 : (0 <= (11)+(-((r-e)/2)) \/ 0 <= (-12)+((r-e)/2)) := by clear * - ii;omega
 have f60 : (0 <= (36)+(-g) \/ 0 <= (-37)+g) := by clear * - ii;omega
 have f61 : (0 <= (-b) \/ 0 <= (-1)+b) := by clear * - ii;omega
 have f62 : (0 <= (24)+(-k) \/ 0 <= (-25)+k) := by clear * - ii;omega
 have f63 : (0 <= (6)+(-((e+u)/8)) \/ 0 <= (-7)+((e+u)/8)) := by clear * - ii;omega
 have f64 : (0 <= (-5)+(-(χ/2)) \/ 0 <= (4)+(χ/2)) := by clear * - ii;omega
 have f65 : (0 <= (4)+(-(xx/2)) \/ 0 <= (-5)+(xx/2)) := by clear * - ii;omega
 have f66 : (0 <= (57)+(-w) \/ 0 <= (-58)+w) := by clear * - ii;omega
 have f67 : (0 <= (30)+(-r) \/ 0 <= (-31)+r) := by clear * - ii;omega
 have f68 : (0 <= (14)+(-((r-e)/2)) \/ 0 <= (-15)+((r-e)/2)) := by clear * - ii;omega
 have f69 : (0 <= (1)+(-(g/32)) \/ 0 <= (-2)+(g/32)) := by clear * - ii;omega
 have f70 : (0 <= (7)+(-((e+u)/8)) \/ 0 <= (-8)+((e+u)/8)) := by clear * - ii;omega
 have f71 : (0 <= (-(((g-z)/32)/2)) \/ 0 <= (-1)+(((g-z)/32)/2)) := by clear * - ii;omega
 have f72 : (0 <= (49)+(-k) \/ 0 <= (-50)+k) := by clear * - ii;omega
 have f73 : (0 <= (73)+(-g) \/ 0 <= (-74)+g) := by clear * - ii;omega
 have f74 : (0 <= (24)+(-((r-e)/2)) \/ 0 <= (-25)+((r-e)/2)) := by clear * - ii;omega
 have f75 : (0 <= (7)+(-(xx/2)) \/ 0 <= (-8)+(xx/2)) := by clear * - ii;omega
 have f76 : (0 <= (2)+(-(g/32)) \/ 0 <= (-3)+(g/32)) := by clear * - ii;omega
 have f77 : (0 <= (-9)+(-(χ/2)) \/ 0 <= (8)+(χ/2)) := by clear * - ii;omega
 have f78 : (0 <= (19)+(-xx) \/ 0 <= (-20)+xx) := by clear * - ii;omega
 have f79 : (0 <= (2)+(-(uhd i v r w g)) \/ 0 <= (-3)+(uhd i v r w g)) := by clear * - ii;omega
 have f80 : (0 <= (63)+(-k) \/ 0 <= (-64)+k) := by clear * - ii;omega
 have f81 : (0 <= (64)+(-r) \/ 0 <= (-65)+r) := by clear * - ii;omega
 have f82 : (0 <= (2)+(-d₁) \/ 0 <= (-3)+d₁) := by clear * - ii;omega
 have f83 : (0 <= (15)+(-((e+u)/8)) \/ 0 <= (-16)+((e+u)/8)) := by clear * - ii;omega
 have f84 : (0 <= (128)+(-w) \/ 0 <= (-129)+w) := by clear * - ii;omega
 have f85 : (0 <= (130)+(-u) \/ 0 <= (-131)+u) := by clear * - ii;omega
 have f86 : (0 <= (31)+(-((r-e)/2)) \/ 0 <= (-32)+((r-e)/2)) := by clear * - ii;omega
 have f87 : (0 <= (20)+(-((e+u)/8)) \/ 0 <= (-21)+((e+u)/8)) := by clear * - ii;omega
 have f88 : (0 <= (41)+(-((r-e)/2)) \/ 0 <= (-42)+((r-e)/2)) := by clear * - ii;omega
 have f89 : (0 <= (1)+(-(((g-z)/32)/2)) \/ 0 <= (-2)+(((g-z)/32)/2)) := by clear * - ii;omega
 have f90 : (0 <= (41)+(-g) \/ 0 <= (-42)+g) := by clear * - ii;omega
 have f91 : (0 <= (58)+(-w) \/ 0 <= (-59)+w) := by clear * - ii;omega
 have f92 : (0 <= (-18)+(-χ) \/ 0 <= (17)+χ) := by clear * - ii;omega
 have f93 : (0 <= (-v) \/ 0 <= (-1)+v) := by clear * - ii;omega
 have f94 : (0 <= (13)+(-((r-e)/2)) \/ 0 <= (-14)+((r-e)/2)) := by clear * - ii;omega
 exact cert (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf i) (.branch 2 (.leaf b) (.leaf v))) (.branch 4 (.leaf e) (.branch 5 (.leaf a) (.leaf z)))) (.branch 9 (.branch 7 (.leaf r) (.branch 8 (.leaf ((r-e)/2)) (.leaf k))) (.branch 10 (.leaf w) (.branch 11 (.leaf g) (.leaf (g/32)))))) (.branch 18 (.branch 15 (.branch 13 (.leaf (z/32)) (.branch 14 (.leaf (((g-z)/32)/2)) (.leaf u))) (.branch 16 (.leaf ((e+u)/8)) (.branch 17 (.leaf D) (.leaf d₁)))) (.branch 21 (.branch 19 (.leaf y0) (.branch 20 (.leaf χ) (.leaf (χ/2)))) (.branch 23 (.branch 22 (.leaf xx) (.leaf (xx/2))) (.branch 24 (.leaf (uhd i v r w g)) (.leaf d₂)))))) ⟨⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,⟨f3,f4⟩⟩⟩,⟨⟨f5,⟨f6,f7⟩⟩,⟨f8,⟨f9,f10⟩⟩⟩⟩,⟨⟨⟨f11,⟨f12,f13⟩⟩,⟨f14,⟨f15,f16⟩⟩⟩,⟨⟨f17,⟨f18,f19⟩⟩,⟨f20,⟨f21,f22⟩⟩⟩⟩⟩,⟨⟨⟨⟨f23,⟨f24,f25⟩⟩,⟨f26,⟨f27,f28⟩⟩⟩,⟨⟨f29,⟨f30,f31⟩⟩,⟨f32,⟨f33,f34⟩⟩⟩⟩,⟨⟨⟨f35,⟨f36,f37⟩⟩,⟨f38,⟨f39,f40⟩⟩⟩,⟨⟨f41,⟨f42,f43⟩⟩,⟨f44,⟨f45,f46⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f47,⟨f48,f49⟩⟩,⟨f50,⟨f51,f52⟩⟩⟩,⟨⟨f53,⟨f54,f55⟩⟩,⟨f56,⟨f57,f58⟩⟩⟩⟩,⟨⟨⟨f59,⟨f60,f61⟩⟩,⟨f62,⟨f63,f64⟩⟩⟩,⟨⟨f65,⟨f66,f67⟩⟩,⟨f68,⟨f69,f70⟩⟩⟩⟩⟩,⟨⟨⟨⟨f71,⟨f72,f73⟩⟩,⟨f74,⟨f75,f76⟩⟩⟩,⟨⟨f77,⟨f78,f79⟩⟩,⟨f80,⟨f81,f82⟩⟩⟩⟩,⟨⟨⟨f83,⟨f84,f85⟩⟩,⟨f86,⟨f87,f88⟩⟩⟩,⟨⟨f89,⟨f90,f91⟩⟩,⟨f92,⟨f93,f94⟩⟩⟩⟩⟩⟩⟩
end F75L
namespace F75T
open ugQ
private def tbl : Lean.RArray Formula := (.branch 40 (.branch 20 (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 0))) (.leaf (.le (.num 0) (.var 1)))) (.branch 3 (.leaf (.le (.num 0) (.add (.var 0) (.neg (.var 1))))) (.branch 4 (.leaf (.le (.num 0) (.var 2))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 0))) (.neg (.var 2)))))))) (.branch 7 (.branch 6 (.leaf (.le (.num 0) (.var 3))) (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 3)))))) (.branch 8 (.leaf (.le (.num 0) (.var 4))) (.branch 9 (.leaf (.le (.num 0) (.var 5))) (.leaf (.le (.num 0) (.var 6))))))) (.branch 15 (.branch 12 (.branch 11 (.leaf (.le (.num 0) (.add (.add (.var 4) (.neg (.var 3))) (.mulL (-2) (.var 7))))) (.leaf (.le (.num 0) (.add (.add (.neg (.var 4)) (.var 3)) (.mulL (2) (.var 7)))))) (.branch 13 (.leaf (.le (.num 0) (.var 7))) (.branch 14 (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL (2) (.var 8)) (.neg (.var 9))) (.mulL (3) (.var 0))) (.neg (.var 1))) (.mulL (-4) (.var 2))))) (.leaf (.le (.num 0) (.add (.var 10) (.mulL (-32) (.var 11)))))))) (.branch 17 (.branch 16 (.leaf (.le (.num 0) (.add (.neg (.var 10)) (.mulL (32) (.var 11))))) (.leaf (.le (.num 0) (.add (.var 6) (.mulL (-32) (.var 12)))))) (.branch 18 (.leaf (.le (.num 0) (.add (.neg (.var 6)) (.mulL (32) (.var 12))))) (.branch 19 (.leaf (.le (.num 0) (.add (.add (.add (.num 1) (.neg (.var 11))) (.var 12)) (.mulL (2) (.var 13))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.var 8) (.neg (.var 4))) (.var 9)) (.var 6)) (.neg (.var 14)))))))))) (.branch 30 (.branch 25 (.branch 22 (.branch 21 (.leaf (.le (.num 0) (.add (.add (.add (.add (.neg (.var 8)) (.var 4)) (.neg (.var 9))) (.neg (.var 6))) (.var 14)))) (.leaf (.le (.num 0) (.add (.add (.var 15) (.mulL (-2) (.var 12))) (.mulL (-2) (.var 13)))))) (.branch 23 (.leaf (.le (.num 0) (.var 16))) (.branch 24 (.leaf (.le (.num 0) (.add (.add (.var 4) (.var 0)) (.mulL (-2) (.var 16))))) (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 17)))))))) (.branch 27 (.branch 26 (.leaf (.le (.num 0) (.add (.var 18) (.mulL (-2) (.var 19))))) (.leaf (.le (.num 0) (.add (.neg (.var 18)) (.mulL (2) (.var 19)))))) (.branch 28 (.leaf (.le (.num 0) (.add (.add (.num 1) (.var 18)) (.var 16)))) (.branch 29 (.leaf (.le (.num 0) (.add (.var 16) (.mulL (-2) (.var 20))))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 16))) (.mulL (2) (.var 20))))))))) (.branch 35 (.branch 32 (.branch 31 (.leaf (.alt (.le (.num 0) (.neg (.var 16))) (.alt (.le (.num 0) (.add (.neg (.var 10)) (.var 16))) (.alt (.le (.num 0) (.add (.neg (.var 16)) (.mulL (2) (.var 20)))) (.le (.num 0) (.add (.add (.neg (.num 1)) (.neg (.var 18))) (.neg (.var 16)))))))) (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.var 4) (.var 3)) (.var 9)) (.neg (.var 10))) (.neg (.var 6))) (.neg (.var 5))) (.var 18)) (.mulL (-4) (.var 16))) (.var 17))) (.le (.num 0) (.add (.add (.add (.var 10) (.neg (.var 21))) (.neg (.var 14))) (.var 18)))))) (.branch 33 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.var 4) (.var 3)) (.var 9)) (.mulL (-2) (.var 10))) (.var 21)) (.neg (.var 6))) (.neg (.var 5))) (.var 14)) (.mulL (-4) (.var 16))) (.var 17))) (.le (.num 0) (.add (.add (.add (.neg (.var 10)) (.var 21)) (.var 14)) (.neg (.var 18)))))) (.branch 34 (.leaf (.le (.num 0) (.add (.neg (.num 32)) (.var 10)))) (.leaf (.le (.num 0) (.neg (.var 6))))))) (.branch 37 (.branch 36 (.leaf (.le (.num 0) (.add (.var 3) (.neg (.var 0))))) (.leaf (.le (.num 0) (.add (.var 3) (.neg (.var 2)))))) (.branch 38 (.leaf (.le (.num 0) (.var 14))) (.branch 39 (.leaf (.le (.num 0) (.neg (.var 14)))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.var 21)) (.neg (.var 22))))))))))) (.branch 60 (.branch 50 (.branch 45 (.branch 42 (.branch 41 (.leaf (.le (.num 0) (.add (.add (.add (.var 4) (.neg (.var 10))) (.var 0)) (.var 21)))) (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.le (.num 0) (.add (.neg (.num 2)) (.var 4)))))) (.branch 43 (.leaf (.le (.num 0) (.add (.add (.var 3) (.var 22)) (.mulL (-8) (.var 23))))) (.branch 44 (.leaf (.le (.num 0) (.add (.add (.add (.num 1) (.neg (.var 3))) (.neg (.var 22))) (.mulL (8) (.var 23))))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 23))) (.mulL (2) (.var 24)))))))) (.branch 47 (.branch 46 (.leaf (.le (.num 0) (.add (.add (.mulL (2) (.var 3)) (.mulL (-16) (.var 24))) (.var 25)))) (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.var 4) (.var 9)) (.mulL (-2) (.var 10))) (.neg (.var 5))) (.var 22))) (.le (.num 0) (.add (.add (.add (.var 4) (.mulL (-2) (.var 10))) (.var 0)) (.mulL (2) (.var 22))))))) (.branch 48 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 3)) (.neg (.var 21)))) (.both (.le (.num 0) (.add (.add (.mulL (2) (.var 3)) (.var 21)) (.mulL (-8) (.var 26)))) (.le (.num 0) (.add (.add (.mulL (-2) (.var 3)) (.neg (.var 21))) (.mulL (8) (.var 26))))))) (.branch 49 (.leaf (.le (.num 0) (.add (.mulL (2) (.var 3)) (.var 25)))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL (-2) (.var 4)) (.var 9)) (.mulL (-2) (.var 0))) (.mulL (4) (.var 2))) (.var 27)))))))) (.branch 55 (.branch 52 (.branch 51 (.leaf (.le (.num 0) (.add (.add (.num 1) (.var 15)) (.neg (.var 11))))) (.leaf (.le (.num 0) (.var 27)))) (.branch 53 (.leaf (.le (.num 0) (.add (.num 2) (.var 25)))) (.branch 54 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-54) (.var 8))) (.mulL (-19) (.var 4))) (.mulL (19) (.var 3))) (.mulL (16) (.var 9))) (.mulL (27) (.var 10))) (.mulL (-108) (.var 0))) (.mulL (38) (.var 1))) (.mulL (108) (.var 2))) (.mulL (-174) (.var 15))) (.mulL (12) (.var 6))) (.mulL (-19) (.var 18))) (.mulL (-27) (.var 25))) (.mulL (-19) (.var 27))))) (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 24)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 24)))))))) (.branch 57 (.branch 56 (.leaf (.alt (.le (.num 0) (.add (.num 31) (.neg (.var 25)))) (.le (.num 0) (.add (.neg (.num 32)) (.var 25))))) (.leaf (.alt (.le (.num 0) (.add (.num 31) (.neg (.var 22)))) (.le (.num 0) (.add (.neg (.num 32)) (.var 22)))))) (.branch 58 (.leaf (.alt (.le (.num 0) (.neg (.var 7))) (.le (.num 0) (.add (.neg (.num 1)) (.var 7))))) (.branch 59 (.leaf (.alt (.le (.num 0) (.neg (.var 20))) (.le (.num 0) (.add (.neg (.num 1)) (.var 20))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 8)))) (.le (.num 0) (.var 8))))))))) (.branch 70 (.branch 65 (.branch 62 (.branch 61 (.leaf (.alt (.le (.num 0) (.neg (.var 16))) (.le (.num 0) (.add (.neg (.num 1)) (.var 16))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 19)))) (.le (.num 0) (.var 19))))) (.branch 63 (.leaf (.alt (.le (.num 0) (.neg (.var 4))) (.le (.num 0) (.add (.neg (.num 1)) (.var 4))))) (.branch 64 (.leaf (.alt (.le (.num 0) (.neg (.var 8))) (.le (.num 0) (.add (.neg (.num 1)) (.var 8))))) (.leaf (.alt (.le (.num 0) (.neg (.var 0))) (.le (.num 0) (.add (.neg (.num 1)) (.var 0)))))))) (.branch 67 (.branch 66 (.leaf (.alt (.le (.num 0) (.add (.num 36) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 37)) (.var 10))))) (.leaf (.alt (.le (.num 0) (.add (.num 4) (.neg (.var 23)))) (.le (.num 0) (.add (.neg (.num 5)) (.var 23)))))) (.branch 68 (.leaf (.alt (.le (.num 0) (.add (.num 5) (.neg (.var 26)))) (.le (.num 0) (.add (.neg (.num 6)) (.var 26))))) (.branch 69 (.leaf (.alt (.le (.num 0) (.neg (.var 15))) (.le (.num 0) (.add (.neg (.num 1)) (.var 15))))) (.leaf (.alt (.le (.num 0) (.add (.num 38) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 39)) (.var 10))))))))) (.branch 75 (.branch 72 (.branch 71 (.leaf (.alt (.le (.num 0) (.add (.num 4) (.neg (.var 26)))) (.le (.num 0) (.add (.neg (.num 5)) (.var 26))))) (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 11)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 11)))))) (.branch 73 (.leaf (.alt (.le (.num 0) (.add (.num 32) (.neg (.var 22)))) (.le (.num 0) (.add (.neg (.num 33)) (.var 22))))) (.branch 74 (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 7))))) (.leaf (.alt (.le (.num 0) (.add (.num 32) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 33)) (.var 10)))))))) (.branch 78 (.branch 76 (.leaf (.alt (.le (.num 0) (.neg (.var 13))) (.le (.num 0) (.add (.neg (.num 1)) (.var 13))))) (.branch 77 (.leaf (.alt (.le (.num 0) (.add (.num 39) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 40)) (.var 10))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 2)) (.neg (.var 19)))) (.le (.num 0) (.add (.num 1) (.var 19))))))) (.branch 79 (.leaf (.alt (.le (.num 0) (.add (.num 2) (.neg (.var 8)))) (.le (.num 0) (.add (.neg (.num 3)) (.var 8))))) (.branch 80 (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.le (.num 0) (.add (.neg (.num 1)) (.var 2))))) (.leaf (.alt (.le (.num 0) (.add (.num 44) (.neg (.var 22)))) (.le (.num 0) (.add (.neg (.num 45)) (.var 22))))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 sumFalse c tbl
  (.step 46 (.sum 25 21 0x2846a0222346cc11905f08c43f405c1fa22d7e811607e88ac37844c244e210be10d82f885c37842806ce0f17d10683308243f441037620613c1020008804868400) (.step 31 (.sum 23 22 0x4235027466ae08c81c51883602e0d845ad808b03611583b2260c3c4213007c2610c13021607642805783c44d068572090984104108183610200ea02158400) (.step 47 (.sum 25 19 0x611a84c88d10504640e42310091180fd00bc3f405c3f42270201130bb08900a04442f162107210d81c885c08042804160f0b210680908100c8404) (.step 54 (.sum 27 20 0xac000d800611a882823201c846207e80b80a21169fa022c07e84560100898044112005022205e2c42039086c03910b80402140082c1e0590834144102006420204c8400) (.step 41 (.step 55 (.step 56 (.step 57 (.step 59 (.sum 14 11 0x18763128c463110c2630694183051408d018c02) (.sum 24 20 0x2c8076560072590070d8006c00846a5704640984622c805c0d845a5c005209845008044c4e3c4209803e11842802bc1e2b04160b84124f840c130404)) (.sum 27 21 0xbc507208160e144001b001823520a046407208c40a1617028822d0c40052020089c050111008001f0290436029085c04010a0082a0f059041a0bc58281f370300c82020552c00)) (.step 60 (.step 61 (.sum 13 4 0x83d21e186cc34) (.step 62 (.sum 16 6 0x107c086e806c0c5a24181414) (.step 63 (.step 64 (.sum 14 9 0x188061f887c3128c443098c1a9018c02) (.step 59 (.sum 14 9 0x87c61d8c4a3110c263069c08f018c02) (.step 65 (.step 66 (.sum 25 20 0x564042184e2001670f826007a2c803b6c001b00208d4ae046409823102b21703608b41594565c002908c113026086423042802ba0f05c104866e818260404) (.sum 24 20 0x4c00841448823600800b007c2c8076d8006c00846a5704640984620d845a0984545c005209844e08044c09803e11842802bc1e0b84122e040c130404)) (.step 57 (.step 67 (.step 32 (.sum 15 14 0x2043108210ec81c842f944c108030c12160c28282c50486080c0c) (.step 68 (.sum 17 4 0x80440220a08c80c1e) (.sum 20 19 0x570886c086360800b07c2e07a2c876d806c00c6a09c620d85f0dc5a5c0521f44c0d8401743211c280bc1209c0c13404))) (.step 68 (.sum 22 19 0x2890881302183608002c1f02c8763601b000c6ab8119009c620261780dc5a1701480844c0260f811c2805d0780bc120df03013404) (.sum 20 21 0x570884c0862a8802c876010720986e00c6a09c620985e0b85c1745ab8458174565c0520844c0983e11c2800c160bc123440c13404))) (.step 69 (.sum 24 19 0xac88a1000800c807e13007a3c0072d8006c00846a5704640984620d845a10005201844a07844409843201842602bc1e13041a1e041406840c) (.step 67 (.step 32 (.sum 26 22 0xb4a228c4008608201fa88006c00611a9050464072118818805f0a2116839044c0d401001c803e0d410c0d4042c08210a0082c1e12410684384120d4104071840c0401018100402) (.sum 15 9 0x88a810c420083d085f189851184200c32)) (.step 68 (.sum 17 4 0x4454022208c80c1e) (.sum 20 21 0x570884c086048800c87e250720986e00c6a09c620985e0b85c1745ab845817456100520b44a07c440983e01c261341a12c142140c)))))))) (.step 70 (.sum 24 21 0x92008c2c807e13007a074070d8006c00846a57046409846212405f0d845a5c00520b045007444e11844c003c4209843211842802bc1e0b84121304042b0400) (.step 57 (.step 68 (.sum 22 19 0x4c08ca242202c87e02c1f0d806c0031aae04640271880985e0371685c0520211300983e0470a01741e02f04837c0c04d01036400) (.step 67 (.sum 20 20 0x570886c0862c87e1307a05072d806c00c6a09c620d85f0dc5a5c0520dc5011c4c09c3211c2802c160bc120c40c1340428c00) (.sum 20 21 0x570884c0862c87e010720986e00c6a09c620985e0b85c1745ab8458174565c0520844c0983e11c2800c160bc123440c134042ac00))) (.step 68 (.sum 24 20 0xe408c79b08809b07228806c001c6a8a046401cc6201c85e028c5a062052014c4a00a44401c83e00842804541e02cc1a04dc1405940c00cc04049400) (.sum 22 19 0x20a0881c81e8e507200d1a8394620a21705145aa21160514563101481044c051110394320410a05941a1cb05017c0c06501069c00))))))) (.step 57 (.step 58 (.step 30 (.sum 12 2 0x87883c) (.step 30 (.sum 13 4 0x83a3109078c3a) (.step 30 (.sum 13 3 0x21e20e883c) (.step 70 (.sum 15 9 0x408c20f041c8438085f189c31186170c16) (.step 67 (.step 71 (.sum 17 9 0x1008e2046021e010bc0c4a041f020f0183c140c) (.sum 17 8 0x80471021820e4085f06280311818380c16)) (.sum 16 15 0x808610781072106e105e085c145a84581456144a0c46103e103c0c16440c)))))) (.sum 14 7 0x207441c8c4650e0c2e305940c)) (.step 58 (.step 72 (.sum 27 21 0x40b0900e400e83d541ca880036003046a41408c80e41188102c2e051045a18800a404011300a0222039043a072086c04010a0082a0f059041a0f5582818170300c8202071ac00) (.step 63 (.step 65 (.sum 26 20 0x81620855807e0e401d0d40072a2001b001846a41411901c84620a2116814844a09a11101c843a07210d8148426020b07849041a1a8105003840c0401018100402) (.step 66 (.sum 26 21 0x22c00840eae2081ac07e04c01d0d8006c00211a8570464026118822c05c03611684584560191128210446031111009843a02610d806442600af07817c41a00c101804c402) (.step 67 (.step 30 (.sum 12 2 0x87883c) (.step 30 (.sum 13 4 0x44141d1078c3a) (.step 30 (.sum 13 3 0x21e20e883c) (.step 68 (.sum 17 11 0x4022081080878823203150189c0c4a041f020f0183c0c0c) (.sum 21 22 0x15c110d80862f03f0981d1160e5b006c00a3504d188360be0d85c0da2d06d1383489432c461322204d0e82686c1a4261ea0d1170507880c17402))))) (.step 30 (.sum 12 2 0x87883c) (.step 30 (.sum 13 4 0x44141d1078c3a) (.step 30 (.sum 13 3 0x21e20e883c) (.sum 16 19 0x8086187e1078106e105e085c145a845814561c4a0c44103e103c0c260c1a340c240844060c02))))))) (.step 66 (.sum 25 22 0x507121ee40842c803f09801d02ce0e5b0006c0082352b811902608c40ac85c0d822d0f731597000a423044c09821d04c10d846085005741e059e0a05c10484c0808613c00) (.step 64 (.step 30 (.sum 12 2 0x87883c) (.step 30 (.sum 13 4 0x83a3109078c3a) (.step 30 (.sum 13 3 0x21e20e883c) (.step 68 (.sum 17 11 0x4022081080878823203150189c0c4a041f020f0183c0c0c) (.step 67 (.step 32 (.sum 20 20 0x5708844078d806c00c6a09c620dc5a0c0520d44c024420f8400f83e0603c0fc300d4281441a16c120fc103440c014020d400) (.sum 21 21 0xae0886c0431641f8b80e82c07200c377201b0028d4134620d82f873169700a43e44c0d8200b90e85c86c234280b20a05d0484c8086c400)) (.sum 23 21 0x10508872810c0122002b03c07286e0038d40731883942f04d85c1368b53611604da2b0620520d58940291103941f05603c0108500b3068ce60600cc04)))))) (.step 68 (.sum 22 21 0x289088130210360800b21f8160723601b000c6ab8119009c6203716809c5417014809c4e0211300983e0470a01741e02d0500bc1208d03013404) (.sum 20 20 0xae0885e8805907e26074110720146a134620d85c1b45ad84581b456b80522344c1343a134362342808c141741225c0c26404)))))) (.step 73 (.step 66 (.sum 27 23 0x8160210aa503a0120072a2000d800c11a90502320390462050b0b81441168205a2b0c40052020089c050111008001f0aa5438052086c1a6b0b8080214010541e0b20834024105048aa060190404) (.step 61 (.step 63 (.step 67 (.step 68 (.sum 17 11 0x402208108107a823203150189c0c4a041f030d0183c0c0c) (.sum 21 22 0x15c110d80860c83f0d81d05e0e5b006c00a3504d188360be0d85c0da2d0801483689c0344a0262303d11036870134360ba1700d0984c83417c14)) (.sum 16 16 0x10928086207a106e105e085c145a84581456144a103e14340c163c0c0c080c06)) (.step 67 (.step 68 (.sum 17 11 0x402208108107a823203150189c0c4a041f030d0183c0c0c) (.sum 21 22 0x158124ae0886c0431641faa80e9b006c00a3504d188360be0d85c0da2d2e01483689c2344c5521c04d0d8bd85c234282b20b05d048d281826404)) (.sum 16 16 0x10928086207a106e105e085c145a84581456144a103e14340c163c0c0c080c06))) (.step 63 (.step 67 (.step 32 (.sum 25 24 0x410049720021a88010956007800c23541411903908c439005f14422d5101160f408986e2c422ac02007200f8ab086041042804160f124106882082c8484122ac208248103020080c100402) (.sum 24 24 0xac8086d800841a687e51207a7a60743bc07201046aae046413046215905f1b045ad804581e2052121c4c0f7c441590403d34382894321e9c2e037c2605741e267c1a1de414007c02)) (.step 68 (.sum 24 20 0x79b0880e408605587e0d407228806c001c6a8a046401cc6201c85e028c5a03144a026c4401c83e014c2604541e04941a06a41403cc0c010406010402) (.sum 20 21 0x570884c0861107e280720986e00c6a09c620985e0b85c1745ab8458174560a0520cc4a094440983e0342614c1a144141fc0c01c02))) (.step 67 (.step 32 (.sum 25 24 0x410049720021a88010956007800c23541411903908c439005f14422d5101160f408986e2c422ac02007200f8ab086041042804160f124106882082c8484122ac208248103020080c100402) (.sum 24 24 0x5600925640866c00842c807e28907ad8007400846a5704640984620ac85f0d845a6c04585c00521c4c4c0ac8406c0438144c3236042e11842802bc1e2b04160b841239f40c130404)) (.sum 25 24 0x5600492600218b200fd5ee07406c83700411a95c08c813046209802f05121705128b5448458144a2b2e0014820089813003e57ba1c15ef0b846085005741e2b020b05c10496f2818260404))))) (.step 66 (.sum 27 22 0x5e28492058084a2000d800c11a90502320390462050b0b81441168205a2b0c40052020089c050111008001f0290436029085c04010a0082a0f059041a0bc58280f0b0300c82020552c00) (.step 68 (.sum 24 21 0x9b09279b0880e408428806c001c6a8a046401cc62028c5a01cc5406205201cc4e014c4a00a44401c83e00842804541e02cc1a04dc1403cc0c00cc04049400) (.sum 22 19 0xac0928282200346a0e51882885c14516a88458145158c4052041130144440e50d81cc2e0410a05941a1590503440c0650104d400)))))))) (.step 63 (.step 74 (.sum 23 18 0x5644a08007e1b00dc0211a83923357046404c8c40c01484c2280e444a1588882600f82621302bc1e1e48344c10604c20a03e404) (.step 58 (.step 57 (.step 61 (.step 59 (.sum 14 11 0x18763128c463110c2630694183051408d018c02) (.step 66 (.sum 24 21 0xac808440707a1400762200721b006e01046aae04641304620ac85c1594565c0052333c50273c4a33383e203c340c042805741e17041a1104160e740c0f0404) (.step 67 (.step 68 (.sum 17 11 0x402208108107a823203150189c0c4a041f030d0183c0c0c) (.sum 19 19 0x15c22360433e07a590ed581c86c3700c6a138c43617ee029364502e894a20f8fa1a11c285682c2f048ce0613404)) (.step 71 (.sum 17 9 0x1008e2043041e810bc0c4a041f030d0183c140c) (.step 75 (.sum 18 5 0x20096402380c44410900c20) (.sum 25 22 0x20a012c18407a00623503911881440b814445a51022c05111586200a41a64500b322506980f818486882842a020214020b0882c883404841801220a00cb048408818064404)))))) (.step 62 (.step 67 (.step 66 (.step 68 (.sum 17 4 0x44a4022208c80c1e) (.sum 22 19 0x20a088a202103707a1441b80346a0e51982885c1451581405207714033c4a0611203a4440760f81bc320590984641a0250382c404)) (.step 70 (.sum 15 6 0x2046408410be31506270c0a) (.step 68 (.sum 22 19 0x4c08ca242201087e00a1f00d86e0031a804466b8119005c620261780f44a02f1100983e0170981741e04d0683941807305008400) (.step 71 (.sum 22 19 0x2e008e130230570880421f80287c0361b800c6a01119805c620261780f44a02f1100983e0170981741e04d0683941807305008400) (.sum 17 8 0x80471021810f8085f06280311818380c0a))))) (.step 68 (.sum 22 19 0x2890881302180587e0361f00d86e0031a809c66b811900985e03d1280bc440260f805c2605d0780dc1a0e50601cc1401701008400) (.step 71 (.sum 22 19 0x2e008e15c2204c0860421f80287c0361b800c6a01119805c620261780f44a02f1100983e0170981741e04d0683941807305008400) (.step 75 (.sum 18 5 0x20096402380c44410900c20) (.sum 23 21 0x5700960580fc1d81f04c03d00446a0988cc0d81703622d3604580d88ac0b11281862204c4325708540b109815e1106c41a2e08302e10501620200a400))))) (.step 64 (.sum 14 9 0x188061f887c3128c443098c1a9018c02) (.step 67 (.step 59 (.sum 14 9 0x87c61d8c4a3110c263069c08f018c02) (.step 66 (.sum 24 19 0xac808463c8800b387c26007a5900761b006e01046aae04641304620ac85c159456b8005223044c02944613043223042805741e170412260404) (.step 32 (.sum 24 21 0xa408610008001487e1b006e01046a0dbc66ae0464054c6201485f0a944c14484013003e144c3051242c094c2805741e204c1a119412144c1024bc0c05bc04) (.step 68 (.sum 22 19 0x2890881302103608002c1f02c8760361b800c6ab8119009c620271505c0520271380844c0260f811c2805d0780bc1204d03013404) (.sum 19 18 0x2b8446c086611005a1f1703d0a0761b0dc031a84e310d85f5c0a44f1308e230d8402e864190a05e0d07c04))))) (.step 68 (.sum 24 18 0x79b0880e408604908004d87c02886e001c6a8a046401cc6201c85e062052014c4a00a44401c83e00842804541e02cc1a055c0c00cc04) (.step 71 (.sum 24 18 0x8a008e1050880e408604908004d87c02886e001c6a01cc6201c85e062052014c4a00a44401c83e00842804541e02cc1a055c0c00cc04) (.step 75 (.sum 18 5 0x20096402380c44410900c20) (.sum 25 20 0x82804b06982003940f81c807a00623503911881440b814445a51022c05111586200a404044c07221920a10a8080850082c220b220d00cb048450818064404)))))))) (.step 66 (.sum 24 20 0xac80846a007e8570721b006e01046aae04641304620ac85c1594561e044a454c462a044413043609842e1e042605741e41041a42bc144c04061b0402) (.step 67 (.step 30 (.step 32 (.sum 23 21 0x5b89438010c0e01f86c03700846a0808cd5c11902c23103805f1608983401004c01f0d04306808581e10a015e0f13041a1d08243410407c206080400) (.sum 23 20 0xac810d8e61fbb08390d806e0108d55c11904c2310ac85f2788951c7119246220ac8402890785130d8f461302bc1e601834ec3053212031d0c02)) (.step 30 (.sum 13 4 0x44a41d1078c3a) (.step 30 (.step 32 (.sum 23 21 0x5b89438010c0e01f86c03700846a0808cd5c11902c23103805f1608983401004c01f0d04306808581e10a015e0f13041a1d08243410407c206080400) (.sum 23 21 0x564086c730fca241d3b08390d806e0108d55c11904c2310ac85f2788951c7119246220ac8402890785130d8f461302bc1e601834ec3053212031d0c02)) (.step 60 (.step 32 (.sum 25 20 0xa544a08201f85100dc01846a82823207211884108983500401a801f06200f06a0860ec842c104214020b0789208344384121a8208146103020080c100402) (.sum 23 20 0xac810d8e61f8a243c7610721b00dc0211aab82320984621590be4f112a38e23248c441590805130d8f461302bc1e601834ec3053212031d0c02)) (.step 68 (.sum 17 11 0x4022081080878823203150189c0c4a041f020f0183c0c0c) (.sum 20 21 0xae088d8086af07e26074c10721b06e0146a134621b05f0d85c1b44e3544a83c46414441343a13436354265841a60c14a840632402)))))) (.step 30 (.step 68 (.sum 24 19 0x79b0880e408605587e0d407202886e001c6a8a046401cc6201c85e03144a026c4401c83e014c2604541e04941a06a414014c0a010406010402) (.sum 20 19 0xae0883587e700720146a134620d85c1b45ad84581b4560cc4a0a44618c441303c134360cc262fc1a384140640609c02)) (.step 30 (.sum 13 4 0x44a41d1078c3a) (.step 30 (.step 68 (.sum 24 19 0x79b0880e408605587e0d407202886e001c6a8a046401cc6201c85e03144a026c4401c83e014c2604541e04941a06a414014c0a010406010402) (.sum 20 20 0xae0883587e26074700720146a134620d85c1b45ad84581b4560cc4a0a44618c441303c134360cc262fc1a384140640609c02)) (.step 61 (.step 68 (.sum 17 10 0x201104086083d4119010bc0c4a041f030d0183c140c) (.sum 20 20 0xae0883587e26074700720146a134620d85c1b45ad84581b4560cc4a0a44618c441343a134360cc262fc1a384140640609c02)) (.sum 13 4 0x83d20f1864c2c)))))))) (.step 66 (.sum 24 20 0xac808419007e9ee0741b006e01046aae04641304620ac85c15945606905203044a0294460f04444f7438130436313c2e03042605741e26041a197408) (.step 68 (.sum 22 21 0x2890881302100c87e1e01d00d86e0031aae046402718809c5400814809c4e02d12807c440260f83c4380790b801c2605d0781341a04d0300e408) (.step 67 (.sum 21 20 0xae0446c0218790fd360741b0370091a84c8c43605f0d82e0c81486c89c09c4a232230871113687026436306170270989f83403c02) (.step 71 (.sum 24 20 0x8a008e1050880e408613607402886e001c6a01cc6201c85e05d852014c4a00a44401c83e09b43804dc2e00842804541e02cc1a055c0c004c0800cc04) (.step 75 (.sum 18 5 0x20096402380c44410900c20) (.sum 23 20 0xae012c1001f91003a00446a0988c40d81703622d3604580d88ac1901480262211043809886c2b90b95c21502bc221188342e10302620400c404)))))))) (.step 58 (.step 61 (.step 57 (.step 76 (.sum 23 19 0x2b22616403f59007aac00e43601b8042355704641308c5700149b022824844a6c007cb210d08c21402bc1e56082c2e1049a4206130404) (.step 67 (.step 68 (.sum 17 4 0x44c4022208c80c1e) (.sum 19 19 0x15c22360432c87e7c0f5581c86c3700c6a138c43617ee029364502e894a20f8fa1a11c285682c2f048ce0613404)) (.step 68 (.sum 17 10 0x201104086083d4119010bc0c4a041f030d0183c140c) (.sum 20 20 0xae0885907e9707aac0720146a134620d85c1b45ad84581b456b80525ec503bc4a5e83e4bc342342856416174128440c26404)))) (.step 70 (.sum 23 19 0x15902316403f0d806e0108d55c11904c2310ac85f1290b93fc1480de2812944e1008983051204c01f11842805783c2e1048982022b0400) (.step 68 (.sum 17 10 0x81190088083d4119010bc0c4a041f030d0183c140c) (.step 67 (.step 71 (.sum 25 20 0xbf004708b023061e1101c107203cc3700131a80ab8c404585e09302900b712803c88804583e00821b00210b80308500bf41e042e0d038305004b8080d3400) (.sum 24 23 0xe5008e105088394086039074001c6a01cc6207285f04d85c028c5a144458028c56072c4e00844c062448004c4600a44401cc3a01cc36008428072c1c02cc1a039c0a00cc04)) (.step 71 (.sum 17 9 0x1008e2043041e810bc0c4a041f030d0183c140c) (.step 75 (.sum 18 5 0x20096402380c44410900c20) (.sum 25 22 0x20a012c1c80741ca03900311a81c88c40a205c0a222d28811602888ac31005202022603910e81c886c82842a020214020b0882c88341ca41401960901790300c88081a6400))))))) (.step 66 (.sum 24 20 0xac808459007e0f907a1b006e01046aae04641304620ac85c159456b570520b3c5017cc4c0294480b383e07cc3223042805741e170412260404560400) (.step 76 (.step 68 (.sum 22 20 0xa242204c0840b21f80d86e0031aae046402718809c5417014809c4e0211300983e0470a01741e0590600b41402f0480840c04d01036400) (.sum 19 18 0x6c4c57088590fc401e86c3700c6a138c5701480e281044c0307c210c88e1413418138282f0489a0234c00)) (.step 62 (.step 68 (.sum 17 4 0x44c4022208c80c1e) (.sum 20 19 0xae0885907e3887c0146a134620d85c1b45ad84581b456b8052134501044c1303e234285c4182e41417412264044bc00)) (.step 71 (.sum 17 3 0x2262011c0c1e) (.step 75 (.sum 18 5 0x20096402380c44410900c20) (.sum 23 20 0xae012c5901f81103e09807a0088d41311881b02e06c45a6c08b01b11597002908c44c098864ae10a84621402bc2210f8242e10304c20217a400))))))) (.step 77 (.step 64 (.step 66 (.sum 26 21 0x178a09a816021009008014401b803046a82811903904620a1617040b4562f1414810044e01ed12014044404000f8e554362f150d072ac2e04010a010541e1641068190404) (.step 68 (.sum 17 11 0x426a01104084823203150189c0c4a041f030d0183c0c0c) (.sum 22 20 0x56026a0a0880242000346a0e51883085c14516a88458145158c4052041138144440400f8d54362b10d06ac2e0410a05941a22903019404))) (.step 66 (.sum 25 21 0xbb709a816042002a1f85100dc01846a82823207211882890b8205c56317029020f13807b88c09cc44041c1f1c810d8bb786839042e041e14020b0785898340cbc04) (.step 67 (.step 68 (.sum 17 11 0x426a01104084823203150189c0c4a041f030d0183c0c0c) (.sum 22 20 0x56026a0a088a20218600801441b80346a0e51885105f0a2170c40521451381044c1a5118144443950d8ac4341cb0b81042816506819404)) (.step 68 (.sum 17 10 0x2135008820434119010bc0c4a041f030d0183c140c) (.sum 22 19 0x14c09a8282200907e00d1a8394620a21705145aa21160514563401481344c045110df4362990d06fc2e04d0a05641a2290301c404))))) (.step 64 (.step 66 (.sum 26 21 0x72009a81602100900807aa81d051006e00c11aa0a04640e4118820585c102d158bc5052040113007b4480501110f554380e410c87aac2e04010a010541e1641068190404) (.step 67 (.step 68 (.sum 24 21 0x79b0880e408400488013607402886e001c6a8a046401cc6201cc5406205201cc4e014c4a00a44401c83e09b43804dc2e00842804541e02cc1a03940c00cc04) (.sum 22 23 0x7209a82822170086024201ca0740b81b80346a0e51882e05f0a21702345a461160234563101482e44e041130144443950e0394321cb0b81042816506819404)) (.step 68 (.sum 24 20 0x79b0880e408600488013607402886e001c6a8a046401cc6201c85e062052014c4a00a44401c83e09b43804dc2e00842804541e02cc1a055c0c00cc04) (.sum 22 20 0x1c826a0a088024201ca07400d1a8394620a21705145aa21160514563101481044c051110e54380e50c872c2e0410a05941a22903019404)))) (.step 67 (.sum 24 22 0x26009aac80866e208059007e2ce0741b006e01046aae046413046215905f0ac85cb8005215944e23044c1824461674381304320b3c2e23042805741e170412260404) (.step 68 (.sum 22 20 0xa242204c0860ac2002c87e0b01d00d86e0031aae04640271880985e1701480844c0260f81643802d0b811c2805d0780bc1207303013404) (.sum 20 20 0x2609aae088560805907e220740146a134620d85c1b45ad84581b456b80522344c114381343208c2e23428174122e40c26404)))))))) (.step 58 (.step 56 (.step 57 (.sum 13 4 0x839214982cc0c) (.step 74 (.step 78 (.step 79 (.sum 26 20 0x18802782058940e401d09b0072a2001b001846a41411901c84620a2116808044c02811101c843a07210d8080428020b0782c841a136105020040c0321010490400) (.sum 15 11 0x10278c4e1072189431206220c2618343050e040c02)) (.sum 24 20 0x2c809c0ac894130074160072d8006c00846a5704640984620d845a11844c09843a09843611842802bc1e0b04140b841219840c5c0408130404920400)) (.sum 26 20 0x1eaa25039007426c01c288006c00611a905046407211884d805c0a2116808044c02811101c843a07210d8080428020b0782c841a1b6103062040803210105d8400))) (.step 57 (.sum 13 4 0x839214982cc0c) (.step 30 (.step 61 (.sum 13 4 0x83d20f186cc34) (.step 70 (.sum 28 22 0x922c08c0e4007a1eaa0720a2f870a20006c006046a41404640720462124585f040b05c0a2045a1245c4e020044c1880448028044407204320200428020a41e0b2041a0f5541403204040e35400) (.step 68 (.sum 24 20 0xe408c79b08809b07228806c001c6a8a046401cc6201c85e028c5a014c4a00a44401c83e00842804541e02cc1a04dc1405940c06240800cc040ab400) (.step 55 (.step 67 (.step 32 (.sum 20 21 0x5708830086d806c00c6a09c620605f0dc5a1344c084420f8400983e0fc303e42c0d4281441a16c120fc102840c0c4080140219400) (.sum 22 20 0x414221440862281e89b072a201b001c6a0731882885f0a316830c4c0c51200a4440a2100454320210a02cc1a137050314080330107a400)) (.sum 22 21 0x105088390218560720721b801c6a0731881c85e08a1704545a8a1160454560531280a4440720f8084280b30682b4141bf0306240803301088c00)) (.step 63 (.sum 20 19 0xae0883587e2607a700720146a134620d85c1b45ad84581b4560cc4a0a44618c44134320cc262fc1a384140640609c02) (.step 67 (.sum 23 20 0x6cc1110e02180bc3f0be07a2dc0e421c1b802a3505f46210e0be10e17043a27022c4c2cc8900671102fa19022c281198342dd05018e020bfc00) (.step 80 (.step 71 (.sum 24 19 0x8a008e1050880e408604f07202886e001c6a01cc6601c85e027c4a01d44401c83e00b42604541e02341a027c1402e40c016408016404039400) (.sum 24 18 0x9b0a0e5008e10508803907a02886e001c6a01cc6204d85c00844c00a44401cc32008428072c1c02cc1a01cc0c06240800cc0405dc00)) (.step 71 (.sum 24 21 0x450a08a008e10508804f072001c6a01cc66028c5a144458028c5601cc4e027c4a01d44401c83e00b42604541e02341a027c1401dc0c016408016404039400) (.step 75 (.sum 18 5 0x20096402380c44410900c20) (.sum 25 21 0x10500960e403d0e501c80188d40e446205102e05111694408b014445602022603910c90508540404280416110591068394828032c1202f2060c410200c88084b6400)))))))))) (.step 30 (.sum 13 4 0x83a3109078c3a) (.step 30 (.step 61 (.sum 13 5 0x107a83a20f186cc34) (.step 70 (.sum 28 22 0x922c08c0e4007a1eaa0720a2f870a20006c006046a41404640720462124585f040b05c0a2045a1245c4e020044c1880448028044407204320200428020a41e0b2041a0f5541403204040e35400) (.step 68 (.sum 24 20 0xe408c79b08809b07228806c001c6a8a046401cc6201c85e028c5a014c4a00a44401c83e00842804541e02cc1a04dc1405940c06240800cc040ab400) (.step 55 (.step 67 (.step 32 (.sum 20 21 0x5708830086d806c00c6a09c620605f0dc5a1344c084420f8400983e0fc303e42c0d4281441a16c120fc102840c0c4080140219400) (.sum 22 20 0x414221440862281e89b072a201b001c6a0731882885f0a316830c4c0c51200a4440a2100454320210a02cc1a137050314080330107a400)) (.sum 22 21 0x105088390218560720721b801c6a0731881c85e08a1704545a8a1160454560531280a4440720f8084280b30682b4141bf0306240803301088c00)) (.step 63 (.sum 20 19 0xae0883587e2607a700720146a134620d85c1b45ad84581b4560cc4a0a44618c44134320cc262fc1a384140640609c02) (.step 67 (.sum 23 20 0x6cc1110e02180bc3f0be07a2dc0e421c1b802a3505f46210e0be10e17043a27022c4c2cc8900671102fa19022c281198342dd05018e020bfc00) (.step 80 (.step 71 (.sum 24 19 0x8a008e1050880e408604f07202886e001c6a01cc6601c85e027c4a01d44401c83e00b42604541e02341a027c1402e40c016408016404039400) (.sum 24 18 0x9b0a0e5008e10508803907a02886e001c6a01cc6204d85c00844c00a44401cc32008428072c1c02cc1a01cc0c06240800cc0405dc00)) (.step 71 (.sum 24 21 0x450a08a008e10508804f072001c6a01cc66028c5a144458028c5601cc4e027c4a01d44401c83e00b42604541e02341a027c1401dc0c016408016404039400) (.step 75 (.sum 18 5 0x20096402380c44410900c20) (.sum 25 21 0x10500960e403d0e501c80188d40e446205102e05111694408b014445602022603910c90508540404280416110591068394828032c1202f2060c410200c88084b6400)))))))))) (.step 61 (.step 78 (.step 68 (.sum 17 9 0x10088083d021c208c80c4e0625020f818680c1e) (.step 66 (.sum 22 21 0x5789c570221b00841301d0d3072d801b00246a0991881b05c0d91683645604b1280dc480ab1102643a0990d812c2616306869c140030200cc02) (.step 71 (.sum 17 10 0x2011c4084083d03150189c0c4a041f030d0183c0c0c) (.step 75 (.sum 18 5 0x20096402380c44410900c20) (.sum 23 22 0x5784e5700961300e86981c80223504c46206c0b81b1169b022c06c45604a89406d12014e2204c43a09886cae10a812a1302bc2216283434d05000a04019402))))) (.step 66 (.sum 25 22 0xb20138ac808413003a059c1cb6000d801046a57023204c11881590b81b045a0aca2b08c113170089013043a09821b08c10a00ae83c0b3c140b8209380f0304c0808613c00) (.step 71 (.sum 17 10 0x2011c4084083d03150189c0c4a041f030d0183c0c0c) (.step 75 (.sum 18 5 0x20096402380c44410900c20) (.sum 23 22 0xb204e5700961300e81101c80223504c46206c0b81b1169b022c06c4561188981310e82621b2b842a1188500af0881120a087c1212c818b810204c20245a400))))) (.sum 13 4 0x83d20f1864c2c))))))) (.step 73 (.step 63 (.step 66 (.sum 25 21 0xac80840d403f28381d36000d801046a57023204c11881590b81b045a0aca2b00e11281f088850743809821b0c6f0b807084c05741e13420d0cdd0303c0810008402) (.step 67 (.step 32 (.sum 25 24 0x62004351002104100fda8007400c23541411903908c418805f14422d51011607208982d2c421a802007200f9a80870350430104214020b0789208344384121a82081c6103020080c100402) (.step 61 (.step 68 (.sum 17 11 0x402208108107a823203150189c0c4a041f030d0183c0c0c) (.sum 22 21 0x15c0886c02183507e4b01d36006c0091a8264620d817c1785c0d91682f44e07d110070402590e02d4361870b8074261350682640c0f102001402)) (.sum 24 22 0x5640860d407e28907a790074d8006c00846a5704640984620ac85f0d845a090c4c07c4440ac8403c8438144c321e442e01c42602bc1e13441a0ef40c0f0408004402))) (.step 68 (.sum 23 21 0x51208813010c06a1f87903a1b006c0028d570119009a3101305e0368b405b12807e2201303e0f28700f30b801e1302e41e04d8341bd0300f204000c02) (.step 71 (.sum 23 21 0x5c008e15c1102602180d43f0f20743600d80051a809a3101305e0368b405b12807e2201303e0f28700f30b801e1302e41e04d8341bd0300f204000c02) (.step 75 (.sum 18 5 0x20096402380c44410900c20) (.sum 23 21 0x5700960d40fc9601d00223504c46206c0b81b1169b022c06c45601c89404b1109621c04c43617885cae10a80721302bc221348342e10303c204002402)))))) (.step 66 (.sum 27 23 0x8700248564042059007e87dc0e86c001b00082350ae046402608c405121700d822d0159456026089c040113009801f21f743821f785c08c10a002ba0f10e041602e0824505d0305c02040260404) (.step 68 (.sum 24 23 0xbb09279b0880e40842ac07428806c001c6a8a046401cc62028c5a01cc5401cc4e014c4a00a44401c83e1564380ab42e00842804541e02cc1a05dc160e7c0c06240800cc04) (.sum 23 20 0x4381242b82202c83f4340740028d404d18806c2e01b45a1b08b006d15811a2621a43802686c45b0b811a1410e41602e8244f10305c204026404)))) (.step 66 (.sum 27 22 0x5e28492058084a2000d800c11a90502320390462050b0b81441168205a2b010044e028088804000f814821b014842e020085004150782c820d05e2c14078581831010200c82021192c00) (.step 61 (.step 70 (.sum 15 6 0x2046408410be31506270c0a) (.step 71 (.sum 17 9 0x1008e2046041e810bc0c4a041f030d0183c140c) (.step 75 (.sum 18 5 0x20096402380c44410900c20) (.sum 25 21 0x105009615804900311a81c88c40a205c0a222d28811602888ac04044c07221b01c90b905085404042804161105910682b0828032c120682060c410200c8808444400)))) (.step 68 (.sum 24 21 0x9b09279b0880e408428806c001c6a8a046401cc62028c5a01cc5401cc4e014c4a00a44401c83e00842804541e02cc1a04dc1403cc0c06240800cc040ab400) (.sum 22 19 0xe50928282207207a00d1a8394620a21705145aa2116051456041130144440e50c81042816506872c1405f030c44080650112dc00)))))))))))
  h (by decide +kernel)
theorem row (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 <= 1)
 (nd:u=0 -> 0<n -> 0<g -> n-n%2 <= D /\ (D+e<=0 \/ 8∣D+2*e))
 (no:0<g -> i<=e) (pol:g=0 -> w<=0 \/ 1<= i \/ 2<= a) (src:g=0 -> e=1 -> i+v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g -> r+i<2*g -> w+r<a+2*g -> u=0 /\ 0<n /\
   (a+2*g-w-r<=n \/ 2*g-r-i<=2*n))
 (pay1:(g-z)/32-((g-z)/32)%2+2*(z/32)<=d₁)
 (pay2:-2*((e+u)%8)<=d₂)
 (near:u=0 -> 0<n -> 0<g -> (n+e)%8<=1 /\
  8*((n+e)/8-((n+e)/8)%2)-2*e<=d₂)
 (cuts:ush i r e w g a z u D χ)
 (ge:4<=g) (zz:z=0) (ve:v=1 -> e=1) (kn:k=r-w) (lg:g-D<=r+i) (vr:v=1 -> 2<=r) (un:u=0) (np:0<n) (nv:a+2*g-w-r<=n \/ 2*g-r-i<=2*n) :
 0<=54*k+19*r-19*e-16*w-27*g+108*i-38*b-108*v+19*χ+174*d₁+19*uhd i v r w g-12*z+27*d₂ := by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 have sn:0<=uhd i v r w g:=by unfold uhd;split <;> simp
 have gp:0<g:=by omega
 have sg:2*r-w+2*i-4*v<=uhd i v r w g:=by unfold uhd;rw [if_neg gp.ne'];exact le_max_right _ _
 obtain ⟨nd1,nd2⟩:=nd un np gp
 obtain ⟨near1,near2⟩:=near un np gp
 by_contra! bad
 have f0 : 0 <= i := by clear * - ii;omega
 have f1 : 0 <= b := by clear * - bn;omega
 have f2 : 0 <= i+(-b) := by clear * - bi;omega
 have f3 : 0 <= v := by clear * - vn;omega
 have f4 : 0 <= (1)+(-i)+(-v) := by clear * - iv;omega
 have f5 : 0 <= e := by clear * - en;omega
 have f6 : 0 <= (1)+(-e) := by clear * - eu;omega
 have f7 : 0 <= r := by clear * - rn;omega
 have f8 : 0 <= a := by clear * - an;omega
 have f9 : 0 <= z := by clear * - zn;omega
 have f10 : 0 <= r+(-e)+(-2)*((r-e)/2) := by clear * - er;omega
 have f11 : 0 <= (-r)+e+(2)*((r-e)/2) := by clear * - er;omega
 have f12 : 0 <= ((r-e)/2) := by clear * - er rn en eu;omega
 have f13 : 0 <= (2)*k+(-w)+(3)*i+(-b)+(-4)*v := by clear * - so;omega
 have f14 : 0 <= g+(-32)*(g/32) := by clear * - gd;omega
 have f15 : 0 <= (-g)+(32)*(g/32) := by clear * - gd;omega
 have f16 : 0 <= z+(-32)*(z/32) := by clear * - zd;omega
 have f17 : 0 <= (-z)+(32)*(z/32) := by clear * - zd;omega
 have f18 : 0 <= (1)+(-(g/32))+(z/32)+(2)*(((g-z)/32)/2) := by clear * - gd zd;omega
 have f19 : 0 <= k+(-r)+w+z+(-u) := by clear * - ord;omega
 have f20 : 0 <= (-k)+r+(-w)+(-z)+u := by clear * - ord;omega
 have f21 : 0 <= d₁+(-2)*(z/32)+(-2)*(((g-z)/32)/2) := by clear * - pay1 zd;omega
 have f22 : 0 <= xx := by clear * - xn;omega
 have f23 : 0 <= r+i+(-2)*xx := by clear * - xu;omega
 have f24 : 0 <= (1)+(-y0) := by clear * - yu;omega
 have f25 : 0 <= χ+(-2)*(χ/2) := by clear * - xe;omega
 have f26 : 0 <= (-χ)+(2)*(χ/2) := by clear * - xe;omega
 have f27 : 0 <= (1)+χ+xx := by clear * - xl;omega
 have f28 : 0 <= xx+(-2)*(xx/2) := by clear * - xn;omega
 have f29 : 0 <= (1)+(-xx)+(2)*(xx/2) := by clear * - xn;omega
 have f30 : (0 <= (-xx) \/ (0 <= (-g)+xx \/ (0 <= (-xx)+(2)*(xx/2) \/ 0 <= (-1)+(-χ)+(-xx)))) := by clear * - odd;omega
 have f31 : (0 <= r+e+w+(-g)+(-z)+(-a)+χ+(-4)*xx+y0 \/ 0 <= g+(-D)+(-u)+χ) := by clear * - tie;omega
 have f32 : (0 <= r+e+w+(-2)*g+D+(-z)+(-a)+u+(-4)*xx+y0 \/ 0 <= (-g)+D+u+(-χ)) := by clear * - tie;omega
 have f33 : 0 <= (-32)+g := by clear * - ge gd;omega
 have f34 : 0 <= (-z) := by clear * - zz;omega
 have f35 : 0 <= e+(-i) := by clear * - ge no;omega
 have f36 : 0 <= e+(-v) := by clear * - ve vn iv ii en;omega
 have f37 : 0 <= u := by clear * - un;omega
 have f38 : 0 <= (-u) := by clear * - un;omega
 have f39 : 0 <= (1)+D+(-n) := by clear * - nd1;omega
 have f40 : 0 <= r+(-g)+i+D := by clear * - lg;omega
 have f41 : (0 <= (-v) \/ 0 <= (-2)+r) := by clear * - vr vn iv ii;omega
 have f42 : 0 <= e+n+(-8)*((n+e)/8) := by clear * - near1;omega
 have f43 : 0 <= (1)+(-e)+(-n)+(8)*((n+e)/8) := by clear * - near1;omega
 have f44 : 0 <= (1)+(-((n+e)/8))+(2)*(((n+e)/8)/2) := by clear * - near1;omega
 have f45 : 0 <= (2)*e+(-16)*(((n+e)/8)/2)+d₂ := by clear * - near2;omega
 have f46 : (0 <= r+w+(-2)*g+(-a)+n \/ 0 <= r+(-2)*g+i+(2)*n) := by clear * - nv;omega
 have f47 : (0 <= (-e)+(-D) \/ (0 <= (2)*e+D+(-8)*((D+2*e)/8) /\ 0 <= (-2)*e+(-D)+(8)*((D+2*e)/8))) := by clear * - nd2;omega
 have f48 : 0 <= (2)*e+d₂ := by clear * - near2 np en;omega
 have f49 : 0 <= (-2)*r+w+(-2)*i+(4)*v+(uhd i v r w g) := by clear * - sg;omega
 have f50 : 0 <= (1)+d₁+(-(g/32)) := by clear * - pay1 zz gd;omega
 have f51 : 0 <= (uhd i v r w g) := by clear * - sn;omega
 have f52 : 0 <= (2)+d₂ := by clear * - pay2 tw;omega
 have f53 : 0 <= (-1)+(-54)*k+(-19)*r+(19)*e+(16)*w+(27)*g+(-108)*i+(38)*b+(108)*v+(-174)*d₁+(12)*z+(-19)*χ+(-27)*d₂+(-19)*(uhd i v r w g) := by clear * - bad;omega
 have f54 : (0 <= (1)+(-(((n+e)/8)/2)) \/ 0 <= (-2)+(((n+e)/8)/2)) := by clear * - ii;omega
 have f55 : (0 <= (31)+(-d₂) \/ 0 <= (-32)+d₂) := by clear * - ii;omega
 have f56 : (0 <= (31)+(-n) \/ 0 <= (-32)+n) := by clear * - ii;omega
 have f57 : (0 <= (-((r-e)/2)) \/ 0 <= (-1)+((r-e)/2)) := by clear * - ii;omega
 have f58 : (0 <= (-(xx/2)) \/ 0 <= (-1)+(xx/2)) := by clear * - ii;omega
 have f59 : (0 <= (-1)+(-k) \/ 0 <= k) := by clear * - ii;omega
 have f60 : (0 <= (-xx) \/ 0 <= (-1)+xx) := by clear * - ii;omega
 have f61 : (0 <= (-1)+(-(χ/2)) \/ 0 <= (χ/2)) := by clear * - ii;omega
 have f62 : (0 <= (-r) \/ 0 <= (-1)+r) := by clear * - ii;omega
 have f63 : (0 <= (-k) \/ 0 <= (-1)+k) := by clear * - ii;omega
 have f64 : (0 <= (-i) \/ 0 <= (-1)+i) := by clear * - ii;omega
 have f65 : (0 <= (36)+(-g) \/ 0 <= (-37)+g) := by clear * - ii;omega
 have f66 : (0 <= (4)+(-((n+e)/8)) \/ 0 <= (-5)+((n+e)/8)) := by clear * - ii;omega
 have f67 : (0 <= (5)+(-((D+2*e)/8)) \/ 0 <= (-6)+((D+2*e)/8)) := by clear * - ii;omega
 have f68 : (0 <= (-d₁) \/ 0 <= (-1)+d₁) := by clear * - ii;omega
 have f69 : (0 <= (38)+(-g) \/ 0 <= (-39)+g) := by clear * - ii;omega
 have f70 : (0 <= (4)+(-((D+2*e)/8)) \/ 0 <= (-5)+((D+2*e)/8)) := by clear * - ii;omega
 have f71 : (0 <= (1)+(-(g/32)) \/ 0 <= (-2)+(g/32)) := by clear * - ii;omega
 have f72 : (0 <= (32)+(-n) \/ 0 <= (-33)+n) := by clear * - ii;omega
 have f73 : (0 <= (1)+(-((r-e)/2)) \/ 0 <= (-2)+((r-e)/2)) := by clear * - ii;omega
 have f74 : (0 <= (32)+(-g) \/ 0 <= (-33)+g) := by clear * - ii;omega
 have f75 : (0 <= (-(((g-z)/32)/2)) \/ 0 <= (-1)+(((g-z)/32)/2)) := by clear * - ii;omega
 have f76 : (0 <= (39)+(-g) \/ 0 <= (-40)+g) := by clear * - ii;omega
 have f77 : (0 <= (-2)+(-(χ/2)) \/ 0 <= (1)+(χ/2)) := by clear * - ii;omega
 have f78 : (0 <= (2)+(-k) \/ 0 <= (-3)+k) := by clear * - ii;omega
 have f79 : (0 <= (-v) \/ 0 <= (-1)+v) := by clear * - ii;omega
 have f80 : (0 <= (44)+(-n) \/ 0 <= (-45)+n) := by clear * - ii;omega
 exact cert (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf i) (.branch 2 (.leaf b) (.leaf v))) (.branch 5 (.branch 4 (.leaf e) (.leaf r)) (.branch 6 (.leaf a) (.leaf z)))) (.branch 10 (.branch 8 (.leaf ((r-e)/2)) (.branch 9 (.leaf k) (.leaf w))) (.branch 12 (.branch 11 (.leaf g) (.leaf (g/32))) (.branch 13 (.leaf (z/32)) (.leaf (((g-z)/32)/2)))))) (.branch 21 (.branch 17 (.branch 15 (.leaf u) (.branch 16 (.leaf d₁) (.leaf xx))) (.branch 19 (.branch 18 (.leaf y0) (.leaf χ)) (.branch 20 (.leaf (χ/2)) (.leaf (xx/2))))) (.branch 24 (.branch 22 (.leaf D) (.branch 23 (.leaf n) (.leaf ((n+e)/8)))) (.branch 26 (.branch 25 (.leaf (((n+e)/8)/2)) (.leaf d₂)) (.branch 27 (.leaf ((D+2*e)/8)) (.leaf (uhd i v r w g))))))) ⟨⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,⟨f3,f4⟩⟩⟩,⟨⟨f5,f6⟩,⟨f7,⟨f8,f9⟩⟩⟩⟩,⟨⟨⟨f10,f11⟩,⟨f12,⟨f13,f14⟩⟩⟩,⟨⟨f15,f16⟩,⟨f17,⟨f18,f19⟩⟩⟩⟩⟩,⟨⟨⟨⟨f20,f21⟩,⟨f22,⟨f23,f24⟩⟩⟩,⟨⟨f25,f26⟩,⟨f27,⟨f28,f29⟩⟩⟩⟩,⟨⟨⟨f30,f31⟩,⟨f32,⟨f33,f34⟩⟩⟩,⟨⟨f35,f36⟩,⟨f37,⟨f38,f39⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f40,f41⟩,⟨f42,⟨f43,f44⟩⟩⟩,⟨⟨f45,f46⟩,⟨f47,⟨f48,f49⟩⟩⟩⟩,⟨⟨⟨f50,f51⟩,⟨f52,⟨f53,f54⟩⟩⟩,⟨⟨f55,f56⟩,⟨f57,⟨f58,f59⟩⟩⟩⟩⟩,⟨⟨⟨⟨f60,f61⟩,⟨f62,⟨f63,f64⟩⟩⟩,⟨⟨f65,f66⟩,⟨f67,⟨f68,f69⟩⟩⟩⟩,⟨⟨⟨f70,f71⟩,⟨f72,⟨f73,f74⟩⟩⟩,⟨⟨f75,⟨f76,f77⟩⟩,⟨f78,⟨f79,f80⟩⟩⟩⟩⟩⟩⟩
end F75T
theorem uCD4_75 (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8 <= 1)
 (nd:u=0 -> 0<n -> 0<g -> n-n%2 <= D /\ (D+e<=0 \/ 8∣D+2*e))
 (no:0<g -> i<=e) (pol:g=0 -> w<=0 \/ 1<= i \/ 2<= a) (src:g=0 -> e=1 -> i+v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g -> r+i<2*g -> w+r<a+2*g -> u=0 /\ 0<n /\
   (a+2*g-w-r<=n \/ 2*g-r-i<=2*n))
 (pay1:(g-z)/32-((g-z)/32)%2+2*(z/32)<=d₁)
 (pay2:-2*((e+u)%8)<=d₂)
 (near:u=0 -> 0<n -> 0<g -> (n+e)%8<=1 /\
  8*((n+e)/8-((n+e)/8)%2)-2*e<=d₂)
 (cuts:ush i r e w g a z u D χ) :
 0<=54*k+19*r-19*e-16*w-27*g+108*i-38*b-108*v+19*χ+174*d₁+19*uhd i v r w g-12*z+27*d₂ := by
 have ii:=ft.st.ii
 have cs:=ft.cases
 have ord:=ft.ord
 simp only [pow_zero, one_mul, cond_true] at cs ord
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 · exact F75A.row ft tw nd no pol src mid strong pay1 pay2 near cuts g0 wi zero z3 zl
 have gp:0<g:=by omega
 have help0:=F75T.row ft tw nd no pol src mid strong pay1 pay2 near cuts ge zz ve
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 · by_cases away:2*g<=r+i \/ a+2*g<=w+r
   · by_cases wi:w<=r+i
     · exact F75B.row ft tw nd no pol src mid strong pay1 pay2 near cuts ge zz ve gr far fd wi wc away
     have wm:=wf.resolve_left wi
     have wp:5*w<=4*g+4*r-2*e+5*i+2:=by
      have ml:=mid.large
      have en:=ft.st.en
      clear * - ml gr wi ge en
      omega
     exact F75L.row ft tw nd no pol src mid strong pay1 pay2 near cuts ge zz ve wm wp (.inl gr) (.inl gr)
   obtain ⟨un,np,nv⟩:=strong gp (by omega) (by omega)
   have lo:=(nd un np gp).1
   exact help0 (by clear * - un ord zz;omega) (by clear * - gr ii lo np;omega) (by clear * - ge gr;omega) un np nv
 · exact help0 kn lg vr un np nv0
 · exact F75L.row ft tw nd no pol src mid strong pay1 pay2 near cuts ge zz ve wm wp (.inr wv) (.inr va)
end ProximityPrize.SubmissionBinaryLower.T60
end

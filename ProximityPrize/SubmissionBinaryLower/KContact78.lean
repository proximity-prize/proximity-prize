import ProximityPrize.SubmissionBinaryLower.F3Contact73
import ProximityPrize.SubmissionBinaryLower.AuxCaps70
set_option Elab.async false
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
set_option maxHeartbeats 7000000
set_option maxRecDepth 7000
local notation "ι" => (algebraMap L[X] EL)
private theorem kr78 (P:L[X]) (h:P.derivative=0): ∃Q,P=Q^2:=by
  have term: ∀n,∃Q:L[X],monomial n (P.coeff n)=Q^2:=by
   intro n
   by_cases hn:n%2=0
   .obtain ⟨x,e⟩:=IsAlgClosed.exists_pow_nat_eq (P.coeff n) (show 0<2 by decide)
    exact ⟨monomial (n/2) x,by rw[pow_two,monomial_mul_monomial,show n/2+n/2=n by omega,<-pow_two,e]⟩
   .have e:=congrArg (fun z:L[X]=>z.coeff (n-1)) h
    rw[coeff_derivative,<-Nat.cast_succ,show Nat.succ (n-1)=n by omega,CharTwo.natCast_eq_mod,
      show n%2=1 by omega,Nat.cast_one,mul_one,coeff_zero,show n-1+1=n by omega] at e
    exact ⟨0,by rw[e,map_zero,zero_pow (by decide:(2:ℕ)≠0)]⟩
  have all:∀s:Finset ℕ,∃Q:L[X],(∑n∈s,monomial n (P.coeff n))=Q^2:=by
   intro s
   induction s using Finset.induction_on with
   | empty=> exact ⟨0,by simp⟩
   | @insert n s hn ih=>
    obtain ⟨a,ae⟩:=term n
    obtain ⟨b,be⟩:=ih
    exact ⟨a+b,by rw[Finset.sum_insert hn,ae,be,CharTwo.add_sq]⟩
  simpa only [<-as_sum_support] using all P.support
private theorem kr78b (p:L[X]) : p.derivative.derivative=0:=by
 ext n
 rw[coeff_derivative,coeff_derivative,coeff_zero,←Nat.cast_succ,←Nat.cast_succ]
 rw[mul_assoc,CharTwo.natCast_eq_mod,CharTwo.natCast_eq_mod (n+1)]
 rcases (show (n+1+1)%2=0 ∨ (n+1)%2=0 by omega) with h|h <;> simp [h]
private theorem kr78c (p:L[X]) (a:L) (h:twist a p=0) : twist a p.derivative=0:=by
 have c:(hasseDeriv 2 p).derivative=hasseDeriv 2 p.derivative:=by
  change (derivative.comp (hasseDeriv 2)) p=((hasseDeriv 2).comp derivative) p
  rw[←hasseDeriv_one,hasseDeriv_comp,hasseDeriv_comp]
  rfl
 have q:=congrArg derivative h
 unfold twist at q ⊢
 simp only[derivative_add,derivative_C_mul,kr78b,c,derivative_zero] at q ⊢
 exact q
private theorem kr78d (p:L[X]) (a:L) (h:twist a p=0) (d:p.derivative=0) :
 ∃ q,p=q^4:=by
 obtain ⟨r,rfl⟩:=kr78 p d
 rw[pow_two,tw_mul,add_comm (r*twist a r) _,mul_comm (twist a r) _,add_assoc,CharTwo.add_self_eq_zero,add_zero] at h
 obtain ⟨q,rfl⟩:=kr78 r (by simpa using h)
 exact ⟨q,by ring⟩
theorem kWr78 (Y₀:L[X]) (a:L) (f:EL)
 (hy:twist a Y₀=0) (ht:twist a (mpol Y₀ f)=0) :
 ∃ q:EL,(ι Y₀)^2*∂ f=q^4:=by
 let P:=mpol Y₀ f
 obtain ⟨q,hq⟩:=kr78d (Y₀*P).derivative a
   (by rw[derivative_mul,tw_add,tw_mul,tw_mul,kr78c Y₀ a hy,kr78c P a ht,hy,show twist a P=0 from ht,kr78b,kr78b];ring)
   (kr78b _)
 let Q:=(ratModel f).denom
 let N:=(ratModel f).num
 have qn:ι Q≠0:=by
  intro h
  exact (ratModel f).denom_ne_zero (IsFractionRing.injective L[X] EL (by rw[h,map_zero]))
 have fr:f=ι N/ι Q:=by
  apply ratModel.injective
  rw[map_div₀,AlgEquiv.commutes,AlgEquiv.commutes]
  exact (ratModel f).num_div_denom.symm
 have he:ι (Y₀*P)=(ι Y₀)^2*(ι Q)^4*f:=by
  change ι (Y₀*(Y₀*N*Q^3))=_
  rw[fr,map_mul,map_mul,map_mul,map_pow]
  field_simp
 have eq:=congrArg rationalDerivative he
 rw[ufU,hq,map_pow,ugO,ugO,Z5.uzS,show (ι Q)^4=((ι Q)^2)^2 by ring,Z5.uzS,zero_mul,mul_zero,add_zero,zero_mul,zero_add] at eq
 refine ⟨ι q/ι Q,?_⟩
 rw[div_pow,eq];field_simp
private theorem kRise78 (x:L) {G W q P b:EL} (gn:G≠0) (wn:W≠0) (bn:∂ b≠0)
 (eq:q^4+G^4*b^2=W^4*P) :
 P≠0 ∧ ord x P + 4*ord x W - 4*ord x G - 2 ≤ 2*ord x (∂ b):=by
 let r:EL:=(q^2+G^2*b)/W^2
 have e:W^2*r=q^2+G^2*b:=mul_div_cancel₀ _ (pow_ne_zero _ wn)
 have ep:P=r^2:=by
  apply mul_left_cancel₀ (pow_ne_zero 4 wn)
  rw[←eq,show W^4*r^2=(W^2*r)^2 by ring,e,CharTwo.add_sq]
  ring
 have de:=congrArg rationalDerivative e
 rw[ugO,Z5.uzS,zero_mul,zero_add,ufR,Z5.uzS,zero_add,ugO,Z5.uzS,zero_mul,zero_add] at de
 have dn:∂ r≠0:=by intro h;rw[h,mul_zero] at de;exact mul_ne_zero (pow_ne_zero _ gn) bn de.symm
 have rn:=Z5.nz dn
 have od:=congrArg (ord x) de
 rw[ord_mul x (pow_ne_zero _ wn) dn,ord_mul x (pow_ne_zero _ gn) bn,ord_pow x gn,ord_pow x wn] at od
 rw[ep,ord_pow x rn]
 have lo:=ugV x rn dn
 norm_num at od ⊢
 exact ⟨rn,by omega⟩
private theorem kAlt78 (x:L) {G W q P b c:EL} (gn:G≠0) (wn:W≠0) (bn:∂ b≠0)
 (eq:q^4+G^4*b^2=W^4*(c^4+G^4*P)) :
 P≠0 ∧ ord x P + 4*ord x W - 2 ≤ 2*ord x (∂ b):=by
 have eq':(q+W*c)^4+G^4*b^2=W^4*(G^4*P):=by
  rw[show (q+W*c)^4=q^4+(W*c)^4 from add_pow_char_pow _ _ 2 2,mul_pow]
  linear_combination eq+CharTwo.two_eq_zero (R:=EL)*W^4*c^4
 have pp:=kRise78 x gn wn bn eq'
 have np:=right_ne_zero_of_mul pp.1
 have hh:=pp.2
 rw[ord_mul x (pow_ne_zero _ gn) np,ord_pow x gn] at hh
 norm_num at hh
 exact ⟨np,by omega⟩
private theorem kCD78 (data:A.TerminalData B r) (x:L)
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
theorem kLoc78 (data:A.TerminalData B r) (x:L) (J e:K[X])
 (gPow:A.secondG B=J^(2^3)) (dPow:B.den=e^(2^3))
 {f:EL} (df:∂ f≠0) (hf:rho data=f^((2:ℕ)^0))
 {kind:TerminalSiteKind} {m:ℤ} (pr:TerminalPointRows kind (data.pointNumbers x m))
 (dz:∂ (ext (planeMap (D.gj 1)/planeMap Ndom)*ext data.direction)=0)
 (db:∂ (ux6 A B)≠0)
 {q R₀:EL} (q0:(ext (A.terminalY B))^2*∂ f=q^4)
 (m0:∂ (ext (A.terminalY B)*f)=R₀^4)
 (dd:∂ (ext (A.terminalY B)*rationalOdd (ux6 A B))≠0) :
 let n:=data.pointNumbers x m
 let g:=n.secondNumerator
 let t:=2*n.terminalDenominator+n.finalSource
 let w:=g-n.firstDirection
 let xx0:=n.crossPolynomial
 let H:=ord x (∂ (ux6 A B))
 let psi:=2*ord x (∂ (ext (A.terminalY B)*rationalOdd (ux6 A B)))
 (psi≥4*xx0+n.secondDenominator+n.leading+g-w-t+n.finalSource-n.initialSource-2) ∧
 (0<xx0 ∧ g>xx0 → psi≥3*xx0-2 ∨ psi≥4*xx0+n.finalSource+H-2):=by
 intro n g t w xx0 H psi
 let h:=ext (rhoErrorA data)
 let b:=ux6 A B
 let y:=ext (A.terminalY B)
 let l:=ext (planeMap A.Y)
 let G:=ext (planeMap (A.secondG B))
 let c:=ext (A.terminalCross B)
 let v:=ext (planeMap A.layer.den)
 let a:=ext (planeMap (C A.gamma))
 let u:=ext (planeMap B.den)
 let s₀:=ext (planeMap J)^2
 let W:=c/(a*v)
 let b₁:=y*rationalOdd b
 have gp:G=s₀^4:=by dsimp only[G,s₀];rw[gPow,map_pow,map_pow,←pow_mul];rfl
 have sn:s₀≠0:=by
  have ng:G≠0:=extN5 data.secondG_ne
  rw[gp] at ng
  exact fun h=>ng (by rw[h,zero_pow (by decide)])
 have vv:v≠0:=extN5 A.layer.den_ne
 have nn:u≠0:=extN5 B.den_ne
 have cn:c≠0:=extend_ne data.terminalCross_ne
 have an:a≠0:=extN5 (C_ne_zero.mpr A.gamma_ne)
 have wn:W≠0:=div_ne_zero cn (mul_ne_zero an vv)
 have yn:y≠0:=extend_ne (A.ulL B)
 have ln:l≠0:=extN5 (uic A.layer.coprime).ne_zero
 have hn:h≠0:=u39 data
 have lg:∂ h/h=c^4/(a^4*y*l):=by
  have eq:∂ h/h+c^4/(a^4*y*l)=0:=by rw[show ∂ h/h+c^4/(a^4*y*l)=_ from uAsJ data e dPow,dz,zero_div]
  exact (eq_neg_of_add_eq_zero_left eq).trans (CharTwo.neg_eq _)
 have dh:∂ h≠0:=by
  intro z;rw[z,zero_div] at lg
  exact div_ne_zero (pow_ne_zero _ cn) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ an) yn) ln) lg.symm
 have dg:∂ G=0:=by rw[gp,show s₀^4=(s₀^2)^2 by ring,Z5.uzS]
 have ident:f+1=h+G*b:=by
  have hh:rho data=f:=by simpa using hf
  rw[←hh,uwA]
  change _=ext (rhoErrorA data)+ext (planeMap (A.secondG B))*ext (planeMap A.layer.den/A.terminalCross B)
  rw[←map_mul,←mul_div_assoc];rfl
 have one:∂ (1:EL)=0:=by simpa using Z5.uzS (1:EL)
 have sum:∂ f=∂ h+G*∂ b:=by
  have p:=congrArg rationalDerivative ident
  rw[ufR,one,add_zero,ufR,ugO,dg,zero_mul,zero_add] at p
  exact p
 have eq:q^4+s₀^4*b₁^2=y^2*∂ h:=by
  change y^2*∂ f=q^4 at q0
  rw[←q0,sum,←gp,show b₁^2=y^2*∂ b from mul_pow _ _ _]
  linear_combination CharTwo.two_eq_zero (R:=EL)*y^2*G*∂ b
 have og:4*ord x s₀=g:=by
  change _=ord x G;rw[gp,ord_pow x sn];norm_num
 have oc:ord x c=xx0:=rfl
 have oa:ord x a=0:=by dsimp only[a];rw[ucj];simp [A.gamma_ne]
 have oy:ord x y=n.finalSource:=rfl
 constructor
 ·have pp:=(kRise78 x sn (show (1:EL)≠0 from one_ne_zero) dd
    (eq.trans (show y^2*∂ h=(1:EL)^4*(y^2*∂ h) by simp))).2
  have ol:=congrArg (ord x) lg
  rw[ord_div x dh hn,ord_div x (pow_ne_zero 4 cn) (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 an) yn) ln),
     ord_mul x (mul_ne_zero (pow_ne_zero 4 an) yn) ln,ord_mul x (pow_ne_zero 4 an) yn,
     ord_pow x cn,ord_pow x an,oc,oa,oy] at ol
  have oh:ord x h=n.secondDenominator+n.leading+2*(g-3*n.terminalDenominator)+n.resultantDirection-2*n.terminalVOrder-n.finalSource:=(u2r data x).1
  have vv:n.terminalVOrder=n.determinantRoot-2*n.terminalDenominator:=pr.V_eq
  have ss:n.resultantDirection=n.determinant+n.firstDirection-n.secondNumerator:=pr.S_eq
  have det:n.determinant=2*n.determinantRoot:=pr.det_eq
  have o1:ord x (1:EL)=0:=by have p:=ord_mul x (one_ne_zero (α:=EL)) one_ne_zero;rw[mul_one] at p;omega
  rw[ord_mul x (pow_ne_zero 2 yn) dh,ord_pow x yn,oy,o1] at pp
  have oll:ord x l=n.initialSource:=rfl
  rw[oll] at ol
  dsimp only[g,t,w,psi] at *
  norm_num at ol pp
  clear * - pp ol oh vv ss det og
  omega
 ·rintro ⟨hp,hg⟩
  have ov:ord x v=0:=kCD78 data x pr hp hg
  have hv:∂ (h*y)*l=h*y*v^4:=by
   have dz0:∂ (h*y*l)/(h*y*l)=0:=by
    rw[show ∂ (h*y*l)/(h*y*l)=_ from uBhf data e dPow,dz,zero_div]
   have hz:∂ (h*y*l)=0:=(div_eq_zero_iff.mp dz0).resolve_right (mul_ne_zero (mul_ne_zero hn yn) ln)
   rw[ugO,show ∂ l=v^4 from uBhX A] at hz
   exact (eq_neg_of_add_eq_zero_left hz).trans (CharTwo.neg_eq _)
  have eq1:y^2*∂ h=W^4*∂ (h*y):=by
   rw[(div_eq_iff hn).mp lg,show ∂ (h*y)=h*y*v^4/l from (eq_div_iff ln).mpr hv]
   unfold W
   field_simp
   <;>ring
  have eq2:∂ (h*y)=(R₀+u)^4+s₀^4*∂ (y*b):=by
   have ir:y*(f+1)=h*y+G*(y*b):=by rw[ident];ring
   rw[mul_add,mul_one] at ir
   have it:=congrArg rationalDerivative ir
   change ∂ (y*f)=R₀^4 at m0
   rw[ufR,m0,show ∂ y=u^4 from z5dy67,ufR,ugO G,dg,zero_mul,zero_add] at it
   rw[show (R₀+u)^4=R₀^4+u^4 from add_pow_char_pow _ _ 2 2,←gp,it,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have pp:=kAlt78 x sn wn dd (eq.trans (eq1.trans (congrArg (W^4*·) eq2)))
  have lo:=pp.2
  rw[show W=c/(a*v) from rfl,ord_div x cn (mul_ne_zero an vv),ord_mul x an vv,oa,ov,oc] at lo
  have bn:b≠0:=Z5.nz db
  have bo:ord x b= -xx0:=by
   change ord x (ext (planeMap A.layer.den/A.terminalCross B))=_
   rw[map_div₀,ord_div x vv cn,ov,oc,zero_sub]
  have dy:∂ y≠0:=by rw[show ∂ y=u^4 from z5dy67];exact pow_ne_zero _ nn
  have pn:=pp.1
  rw[ugO] at pn lo
  have lp:=ulG x (mul_ne_zero dy bn) (mul_ne_zero yn db) pn
  rw[ord_mul x dy bn,ord_mul x yn db,bo,oy,show ∂ y=u^4 from z5dy67,ord_pow x nn] at lp
  have un:0≤ord x u:=pr.second_denominator_nonneg
  rw[show ∂ y=u^4 from z5dy67] at lo
  norm_num at lp
  dsimp only[psi,H]
  dsimp only[b] at lo lp
  clear * - lp un lo
  omega
theorem kM78 (Y₀:L[X]) (a:L) (f:EL)
 (ht:twist a (mpol Y₀ f)=0) :
 ∃ q:EL,∂ (ι Y₀*f)=q^4:=by
 obtain ⟨q,hq⟩:=kr78d (mpol Y₀ f).derivative a (kr78c _ a ht) (kr78b _)
 let Q:=(ratModel f).denom
 let N:=(ratModel f).num
 have qn:ι Q≠0:=by
  intro h
  exact (ratModel f).denom_ne_zero (IsFractionRing.injective L[X] EL (by rw[h,map_zero]))
 have fr:f=ι N/ι Q:=by
  apply ratModel.injective
  rw[map_div₀,AlgEquiv.commutes,AlgEquiv.commutes]
  exact (ratModel f).num_div_denom.symm
 have he:ι (mpol Y₀ f)=(ι Q)^4*(ι Y₀*f):=by
  change ι (Y₀*N*Q^3)=_
  rw[fr,map_mul,map_mul,map_pow]
  field_simp
 have eq:=congrArg rationalDerivative he
 rw[ufU,hq,map_pow,ugO,show (ι Q)^4=((ι Q)^2)^2 by ring,Z5.uzS,zero_mul,zero_add] at eq
 refine ⟨ι q/ι Q,?_⟩
 rw[div_pow,eq];field_simp
private theorem kOrd78 {y b:EL} (x:L) (yn:y≠0) (db:∂ b≠0) :
 2*ord x (y*rationalOdd b)=ord x (∂ b)+2*ord x y:=by
 have no:rationalOdd b≠0:=by intro h;apply db;rw[rationalDerivative,h,zero_pow (by decide)]
 rw[ord_mul x yn no,rationalDerivative,ord_pow x no,Nat.cast_ofNat]
 ring
theorem kParity78 {y b:EL} (x:L) (yn:y≠0) (db:∂ b≠0)
 (dd:∂ (y*rationalOdd b)=0) :
 (ord x (∂ b)+2*ord x y)%4=0:=by
 have no:rationalOdd b≠0:=by intro h;apply db;rw[rationalDerivative,h,zero_pow (by decide)]
 have pp:=kOrd78 x yn db
 obtain ⟨t,ht⟩:=(uh9 _).mp dd
 have nt:t≠0:=by intro hz;apply mul_ne_zero yn no;rw[ht,hz,zero_pow (by decide)]
 rw[ht,ord_pow x nt,Nat.cast_ofNat] at pp
 omega
theorem kLow78 {y b:EL} (x:L) (yn:y≠0) (db:∂ b≠0)
 (dd:∂ (y*rationalOdd b)≠0) :
 let H:=ord x (∂ b)
 let psi:=2*ord x (∂ (y*rationalOdd b))
 let e:=ord x y
 (psi≥H+2*e-2) ∧ (0≤H+2*e → 0≤psi) ∧ psi%4=0:=by
 have pp:=kOrd78 x yn db
 have ll:=ugV x (Z5.nz dd) dd
 have no:rationalOdd (y*rationalOdd b)≠0:=by intro h;apply dd;rw[rationalDerivative,h,zero_pow (by decide)]
 dsimp only
 have pd:ord x (∂ (y*rationalOdd b))%2=0:=by rw[rationalDerivative,ord_pow x no,Nat.cast_ofNat];omega
 omega
private theorem kDeg78 (data:A.TerminalData B r) (input:NativeInputs A r) (bc:∂ (ux6 A B)≠0) :
 let x:=terminalCoordinates A B r
 (spatialDegree (∂ (ux6 A B)):ℚ)≤x 16-(x 17-x 19)/2:=by
 dsimp only
 have lo:=ujh _ bc
 have mv:=plane_ne A.layer.den_ne
 rw[ux6,uec _ _ (div_ne_zero mv data.terminalCross_ne),ufz mv data.terminalCross_ne,spatialDegree_algebraMap] at lo
 obtain ⟨_,dd,_⟩:=data.signed_degree_rows input.bn input.qn input.q2 input.width
 change 2*spatialDegree (B.next*A.terminalCross B)=spatialDegree A.P+spatialDegree B.next at dd
 rw[uc8 B.next_ne data.terminalCross_ne] at dd
 change _≤(↑(↑A.layer.den.natDegree:ℤ):ℚ)-((spatialDegree A.P:ℚ)-(spatialDegree B.next:ℚ))/2
 have hi:=congrArg (fun n:ℤ=>(n:ℚ)) dd
 have hl:=Int.cast_le (R:=ℚ).mpr lo
 push_cast at hi hl ⊢
 rw[ux6]
 linarith only[hi,hl]
theorem kSumH78 (data:A.TerminalData B r) (input:NativeInputs A r) (bc:∂ (ux6 A B)≠0)
 (S:Finset L) (hs:terminalSupport (∂ (ux6 A B))⊆S) :
 let x:=terminalCoordinates A B r
 ((∑ l∈S,ord l (∂ (ux6 A B)):ℤ):ℚ)≤x 16-(x 17-x 19)/2:=by
 dsimp only
 rw[ucW _ S hs]
 exact kDeg78 data input bc
theorem kSumPsi78 (data:A.TerminalData B r) (input:NativeInputs A r) (bc:∂ (ux6 A B)≠0)
 (dd:∂ (ext (A.terminalY B)*rationalOdd (ux6 A B))≠0)
 (S:Finset L) (hs:terminalSupport (∂ (ext (A.terminalY B)*rationalOdd (ux6 A B)))⊆S) :
 let x:=terminalCoordinates A B r
 ((∑ l∈S,2*ord l (∂ (ext (A.terminalY B)*rationalOdd (ux6 A B))):ℤ):ℚ)≤2*yDegree x+x 16-(x 17-x 19)/2:=by
 dsimp only
 rw[←Finset.mul_sum,ucW _ S hs]
 have no:rationalOdd (ux6 A B)≠0:=by intro h;apply bc;rw[rationalDerivative,h,zero_pow (by decide)]
 have deg:=kDeg78 data input bc
 have lo:=ujh _ dd
 rw[uc8 (extend_ne (A.ulL B)) no,uec _ _ (A.ulL B)] at lo
 have ye:=umx (A:=A) (B:=B) (r:=r)
 have ep:spatialDegree (∂ (ux6 A B))=2*spatialDegree (rationalOdd (ux6 A B)):=by
  rw[rationalDerivative,udA no,Nat.cast_ofNat]
 have hi:=congrArg (fun n:ℤ=>(n:ℚ)) ep
 have hl:=Int.cast_le (R:=ℚ).mpr lo
 rw[show A.terminalY B=planeMap (alphaY (C A.eta) B.num B.den) from rfl,spatialDegree_algebraMap] at hl
 dsimp only at deg
 push_cast at hi hl ye ⊢
 rw[show A.terminalY B=planeMap (alphaY (C A.eta) B.num B.den) from rfl]
 linarith only[hi,hl,ye,deg]
end
end ProximityPrize.SubmissionBinaryLower.T60

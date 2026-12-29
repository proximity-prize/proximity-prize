import ProximityPrize.SubmissionBinaryLower.FlatCuts72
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
 . left;rw[(uiJ x an bn l).2];exact ⟨rfl,l.le⟩
 . right;right;exact ⟨eq.symm,by simpa only [eq,min_self] using ulG x an bn hn⟩
 . right;left;rw[add_comm,(uiJ x bn an r).2];exact ⟨rfl,r.le⟩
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
 . intro bz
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
 . change ord x (∂ b)%2=0
   have rn:rationalOdd b≠0:=by intro h;apply db;rw[rationalDerivative,h,zero_pow (by decide)]
   rw[rationalDerivative,ord_pow x rn,Nat.cast_ofNat]
   omega
 . have lo:=ugV x bn db
   rw[bo] at lo
   have nn:0<=n.firstDenominator:=pr.first_denominator_nonneg
   change _<=ord x (∂ b)
   clear * - lo nn;omega
 . intro xp xl odd
   have den:n.firstDenominator=0:=uCD1 data x pr xp xl
   rw[den] at bo
   have bo':ord x b%2=1:=by clear * - bo odd;omega
   change ord x (∂ b)=_
   rw[(uq2 x bn bo').2,bo,zero_sub]
 . have gn:G≠0:=extN5 data.secondG_ne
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
 . intro bz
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
 . have h1:=pr.first_factor
   have h2:=pr.second_factor
   have h3:=pr.D_eq
   dsimp only[n,t,a] at *
   clear * - h1 h2 h3
   omega
 . change ord x (∂ b)%2=0
   have rn:rationalOdd b≠0:=by intro h;apply db;rw[rationalDerivative,h,zero_pow (by decide)]
   rw[rationalDerivative,ord_pow x rn,Nat.cast_ofNat]
   omega
 . have lo:=ugV x bn db
   rw[bo] at lo
   have nn:0<=n.firstDenominator:=pr.first_denominator_nonneg
   change _<=ord x (∂ b)
   clear * - lo nn;omega
 . intro xp xl odd
   have den:n.firstDenominator=0:=uCD1 data x pr xp xl
   rw[den] at bo
   have bo':ord x b%2=1:=by clear * - bo odd;omega
   change ord x (∂ b)=_
   rw[(uq2 x bn bo').2,bo,zero_sub]
 . have gn:G≠0:=extN5 data.secondG_ne
   have tri:=uCD7 x (mul_ne_zero gn db) dh df sum
   have go:ord x G=g:=rfl
   rw[ord_mul x gn db,go,add_comm g,ds,<-lu] at tri
   exact tri
end
end ProximityPrize.SubmissionBinaryLower.T60

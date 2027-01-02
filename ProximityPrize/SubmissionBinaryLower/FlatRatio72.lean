import ProximityPrize.SubmissionBinaryLower.FlatCuts72
import ProximityPrize.SubmissionBinaryLower.ContactLog72
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl lY Fl ubQ
section
open jZ ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] jF
set_option maxHeartbeats 2300000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:kA} {s:pX D} {p q r:K[X]} {R T:E}
variable {A:CQ s p q R T}
variable {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}

local notation "∂" => rationalDerivative
noncomputable def uuL (A:CQ s p q R T)
 (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q):EL:=
 ext (ji A.lU.den/A.arz B)


private lemma hVh (data:A.OR B r) (x:L)
 {c:oY} {m:ℤ} (f:aaH c (data.Em x m)):
 let n:=data.Em x m
 0<n.crossPolynomial->n.crossPolynomial<n.secondNumerator->n.firstDenominator=0:=by
  intro n w t
  have e:0<n.firstNumerator:=by
   have p:=f.cross_upper_first
   have q:=f.coprime_second
   have o:=f.first_denominator_nonneg
   dsimp only[n] at *
   clear*-p q o w t
   omega
  let b:=algebraMap K L
  have g:IsCoprime A.G A.lU.den:=by
   obtain⟨u,v,h⟩:=A.lU.coprime
   let a:=C A.gamma⁻¹
   have d:a*C A.gamma=1:=by rw[show a=C A.gamma⁻¹ from rfl,←C_mul,inv_mul_cancel₀ A.gamma_ne,map_one]
   refine⟨u*a,v-u*a*A.nu,?_⟩
   unfold CQ.G aDT
   calc
    _=u*(a*C A.gamma)*A.lU.num+v*A.lU.den:=by ring
    _=_:=by rw[d,mul_one,h]
  change 0<ord x (ext (ji A.G)) at e
  change ord x (ext (ji A.lU.den))=0
  rw[LD] at e ⊢
  have l:(A.G.map b).eval x=0:=by
   by_contra s
   rw[rootMultiplicity_eq_zero s,Nat.cast_zero] at e
   exact lt_irrefl _ e
  have j:(A.lU.den.map b).eval x≠0:=by
   intro k
   obtain⟨u,v,h⟩:=g.map (Polynomial.mapRingHom b)
   have H:=congrArg (eval x) h
   change (u*A.G.map b+v*A.lU.den.map b).eval x=(1:L[X]).eval x at H
   simp only[eval_add,eval_mul,eval_one,l,k,mul_zero,add_zero] at H
   exact zero_ne_one H
  rw[rootMultiplicity_eq_zero j,Nat.cast_zero]

private lemma hVi (x:L) {b a h:EL} (d:b≠0) (c:a≠0) (f:h≠0) (g:h=a+b):
  ((ord x h=ord x a/\ord x h≤ord x b)\/(ord x b=ord x h/\ord x h≤ord x a) ∨
    (ord x b=ord x a/\ord x a≤ord x h)):=by
 subst h
 rcases lt_trichotomy (ord x a) (ord x b) with l|e|r
 · left;rw[(uiJ x c d l).2];exact⟨rfl,l.le⟩
 · right;right;exact⟨e.symm,by simpa only[e,min_self] using ulG x c d f⟩
 · right;left;rw[add_comm,(uiJ x d c r).2];exact⟨rfl,r.le⟩

lemma hJp (data:A.OR B r) (x:L) (J e:K[X])
 (y:A.tA B=J^(2^5)) (v:B.den=e^(2^5))
 {f:EL} (S:∂ f≠0) (hf:rho data=f^((2:ℕ)^0))
 {j:oY} {m:ℤ} (c:aaH j (data.Em x m))
 (dz:∂ (ext (ji (D.gj 1)/ji jF)*ext data.direction)=0):
 let n:=data.Em x m
 let i:=j.qW
 let g:=n.secondNumerator
 let z:=n.secondDenominator
 let a:=n.leading
 let t:=2*n.terminalDenominator+n.finalSource
 let w:=g-n.firstDirection
 let u:=ord x f
 let l:=ord x (∂ f/f)
 (∂ (uuL A B)=0->z+a+2*g-w-t-n.finalSource-1≤l+u) ∧
 (∂ (uuL A B)≠0->ush i t n.finalSource w g a z u l (ord x (∂ (uuL A B)))):=by

 intro n i g z a t w u l
 let h:=ext (apk data)
 let b:=uuL A B
 let G:=ext (ji (A.tA B))
 let d:=(ext (A.arz B))^4/((ext (ji (C A.gamma)))^4*ext (A.Rq B)*ext (ji A.Y))
 have H:=agf (C_ne_zero.mpr A.gamma_ne)
 have T:ext (ji A.Y)≠0:=agf (uic A.lU.coprime).ne_zero
 have P:=agx (A.ulL B)
 have O:=agx data.aOH
 have nd:d≠0:=div_ne_zero (pow_ne_zero _ O) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ H) P) T)
 have dc:ord x d=4*n.crossPolynomial-n.finalSource-n.initialSource:=by
  have zg:ord x (ext (ji (C A.gamma)))=0:=by
   rw[LD]
   simp[A.gamma_ne]
  dsimp only[d]
  rw[Xq x (pow_ne_zero _ O) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ H) P) T),tI x O,
     sC x (mul_ne_zero (pow_ne_zero _ H) P) T,sC x (pow_ne_zero _ H) P,tI x H,zg]
  change (↑(4:ℕ):ℤ)*n.crossPolynomial-((↑(4:ℕ):ℤ)*0+n.finalSource+n.initialSource)=_
  norm_num;ring
 have hn:h≠0:=u39 data
 have o:∂ h/h=d:=by
   have eq:∂ h/h+d=0:=by rw[show ∂ h/h+d=_ from ejb data e v,dz,zero_div]
   exact(eq_neg_of_add_eq_zero_left eq).trans (CharTwo.neg_eq _)
 have dh:∂ h≠0:=by intro h0;rw[h0,zero_div] at o;exact nd o.symm
 have ds:ord x (∂ h)=z+a+2*g-w-t+4*n.crossPolynomial-n.finalSource-n.initialSource:=by
   have oa:ord x h=z+a+2*(g-3*n.terminalDenominator)+n.resultantDirection-2*n.terminalVOrder-n.finalSource:=
     (u2r data x).1
   have oh:=congrArg (ord x) o
   rw[Xq x dh hn,dc,oa] at oh
   have vv:n.terminalVOrder=n.determinantRoot-2*n.terminalDenominator:=c.V_eq
   have ss:n.resultantDirection=n.determinant+n.firstDirection-n.secondNumerator:=c.S_eq
   have R:n.determinant=2*n.determinantRoot:=c.det_eq
   dsimp only[w,t,g] at *
   clear*-oh vv ss R
   omega
 have og:∂ G=0:=by
   dsimp only[G]
   rw[y,show (2:ℕ)^5=16*2 by decide,pow_mul,map_pow,map_pow,Z5.uzS]
 have hh:rho data=f:=by simpa using hf
 have k:f+1=h+G*b:=by
   rw[←hh,uwA]
   change _=ext (apk data)+ext (ji (A.tA B))*ext (ji A.lU.den/A.arz B)
   rw[←map_mul,←mul_div_assoc]
   rfl
 have q:∂ f=∂ h+G*∂ b:=by
   have p:=congrArg rationalDerivative k
   rw[ufR,←map_one (algebraMap L[X] EL),ufU,derivative_one,
     map_zero,add_zero,ufR,TA,og,zero_mul,zero_add] at p
   exact p
 have lu:l+u=ord x (∂ f):=by
   dsimp only[l,u];rw[Xq x S (Z5.nz S),sub_add_cancel]
 have xn:0≤n.crossPolynomial:=c.cross_polynomial_nonneg
 have V:n.initialSource=0\/n.initialSource=1:=c.first_source_simple
 constructor
 · intro F
   change ∂ b=0 at F
   rw[F,mul_zero,add_zero] at q
   rw[lu,q,ds]
   clear*-xn V
   omega
 intro s
 change ∂ b≠0 at s
 have W:b≠0:=Z5.nz s
 have M:ord x b=n.firstDenominator-n.crossPolynomial:=by
   dsimp only[b,uuL]
   rw[map_div₀,Xq x (agf A.lU.abU) O];rfl
 have xx:2*n.crossPolynomial≤t+i:=by
   have N: -i≤n.firstCoefficient:=c.uiX
   have de:n.terminalDenominator=n.secondCoefficient+n.crossPolynomial:=c.D_eq
   have se:n.firstCoefficient=2*n.secondCoefficient+n.finalSource:=c.second_factor
   dsimp only[t];clear*-N de se;omega
 refine⟨n.crossPolynomial,n.initialSource,xn,xx,by clear*-V;omega,by clear*-V;omega,?_,?_,?_,?_⟩
 · change ord x (∂ b)%2=0
   have rn:Hj b≠0:=by intro h;apply s;rw[rationalDerivative,h,zero_pow (by decide)]
   rw[rationalDerivative,tI x rn,Nat.cast_ofNat]
   omega
 · have N:=ugV x W s
   rw[M] at N
   have nn:0≤n.firstDenominator:=c.first_denominator_nonneg
   change _≤ord x (∂ b)
   clear*-N nn;omega
 · intro xp xl U
   have den:n.firstDenominator=0:=hVh data x c xp xl
   rw[den] at M
   have Q:ord x b%2=1:=by clear*-M U;omega
   change ord x (∂ b)=_
   rw[(uq2 x W Q).2,M,zero_sub]
 · have gn:G≠0:=agf data.secondG_ne
   have I:=hVi x (mul_ne_zero gn s) dh S q
   have go:ord x G=g:=rfl
   rw[sC x gn s,go,add_comm g,ds,←lu] at I
   exact I
def aTq (i r e w g a z u D χ c:ℤ):Prop:=
 ∃ xx y₀:ℤ,a-y₀+4*xx=2*r-c/\0≤xx/\2*xx≤r+i/\0≤y₀/\y₀≤1 ∧
  χ%2=0 ∧ -xx-1≤χ/\(0<xx->xx<g->xx%2=1 → χ= -xx-1) ∧
  let b:=z+a+2*g-w-r+4*xx-e-y₀
  ((D+u=b/\D+u≤χ+g)\/(χ+g=D+u/\D+u≤b)\/(χ+g=b/\b≤D+u))


lemma iZm (data:A.OR B r) (x:L) (J e:K[X])
 (y:A.tA B=J^(2^5)) (v:B.den=e^(2^5))
 {f:EL} (S:∂ f≠0) (hf:rho data=f^((2:ℕ)^0))
 {j:oY} {m:ℤ} (c:aaH j (data.Em x m))
 (dz:∂ (ext (ji (D.gj 1)/ji jF)*ext data.direction)=0):
 let n:=data.Em x m
 let i:=j.qW
 let g:=n.secondNumerator
 let z:=n.secondDenominator
 let a:=n.leading
 let t:=2*n.terminalDenominator+n.finalSource
 let w:=g-n.firstDirection
 let u:=ord x f
 let l:=ord x (∂ f/f)
 (∂ (uuL A B)=0->z+a+2*g-w-t-n.finalSource-1≤l+u) ∧
 (∂ (uuL A B)≠0->aTq i t n.finalSource w g a z u l (ord x (∂ (uuL A B))) n.middle):=by

 intro n i g z a t w u l
 let h:=ext (apk data)
 let b:=uuL A B
 let G:=ext (ji (A.tA B))
 let d:=(ext (A.arz B))^4/((ext (ji (C A.gamma)))^4*ext (A.Rq B)*ext (ji A.Y))
 have H:=agf (C_ne_zero.mpr A.gamma_ne)
 have T:ext (ji A.Y)≠0:=agf (uic A.lU.coprime).ne_zero
 have P:=agx (A.ulL B)
 have O:=agx data.aOH
 have nd:d≠0:=div_ne_zero (pow_ne_zero _ O) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ H) P) T)
 have dc:ord x d=4*n.crossPolynomial-n.finalSource-n.initialSource:=by
  have zg:ord x (ext (ji (C A.gamma)))=0:=by
   rw[LD]
   simp[A.gamma_ne]
  dsimp only[d]
  rw[Xq x (pow_ne_zero _ O) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ H) P) T),tI x O,
     sC x (mul_ne_zero (pow_ne_zero _ H) P) T,sC x (pow_ne_zero _ H) P,tI x H,zg]
  change (↑(4:ℕ):ℤ)*n.crossPolynomial-((↑(4:ℕ):ℤ)*0+n.finalSource+n.initialSource)=_
  norm_num;ring
 have hn:h≠0:=u39 data
 have o:∂ h/h=d:=by
   have eq:∂ h/h+d=0:=by rw[show ∂ h/h+d=_ from ejb data e v,dz,zero_div]
   exact(eq_neg_of_add_eq_zero_left eq).trans (CharTwo.neg_eq _)
 have dh:∂ h≠0:=by intro h0;rw[h0,zero_div] at o;exact nd o.symm
 have ds:ord x (∂ h)=z+a+2*g-w-t+4*n.crossPolynomial-n.finalSource-n.initialSource:=by
   have oa:ord x h=z+a+2*(g-3*n.terminalDenominator)+n.resultantDirection-2*n.terminalVOrder-n.finalSource:=
     (u2r data x).1
   have oh:=congrArg (ord x) o
   rw[Xq x dh hn,dc,oa] at oh
   have vv:n.terminalVOrder=n.determinantRoot-2*n.terminalDenominator:=c.V_eq
   have ss:n.resultantDirection=n.determinant+n.firstDirection-n.secondNumerator:=c.S_eq
   have R:n.determinant=2*n.determinantRoot:=c.det_eq
   dsimp only[w,t,g] at *
   clear*-oh vv ss R
   omega
 have og:∂ G=0:=by
   dsimp only[G]
   rw[y,show (2:ℕ)^5=16*2 by decide,pow_mul,map_pow,map_pow,Z5.uzS]
 have hh:rho data=f:=by simpa using hf
 have k:f+1=h+G*b:=by
   rw[←hh,uwA]
   change _=ext (apk data)+ext (ji (A.tA B))*ext (ji A.lU.den/A.arz B)
   rw[←map_mul,←mul_div_assoc]
   rfl
 have q:∂ f=∂ h+G*∂ b:=by
   have p:=congrArg rationalDerivative k
   rw[ufR,←map_one (algebraMap L[X] EL),ufU,derivative_one,
     map_zero,add_zero,ufR,TA,og,zero_mul,zero_add] at p
   exact p
 have lu:l+u=ord x (∂ f):=by
   dsimp only[l,u];rw[Xq x S (Z5.nz S),sub_add_cancel]
 have xn:0≤n.crossPolynomial:=c.cross_polynomial_nonneg
 have V:n.initialSource=0\/n.initialSource=1:=c.first_source_simple
 constructor
 · intro F
   change ∂ b=0 at F
   rw[F,mul_zero,add_zero] at q
   rw[lu,q,ds]
   clear*-xn V
   omega
 intro s
 change ∂ b≠0 at s
 have W:b≠0:=Z5.nz s
 have M:ord x b=n.firstDenominator-n.crossPolynomial:=by
   dsimp only[b,uuL]
   rw[map_div₀,Xq x (agf A.lU.abU) O];rfl
 have xx:2*n.crossPolynomial≤t+i:=by
   have N: -i≤n.firstCoefficient:=c.uiX
   have de:n.terminalDenominator=n.secondCoefficient+n.crossPolynomial:=c.D_eq
   have se:n.firstCoefficient=2*n.secondCoefficient+n.finalSource:=c.second_factor
   dsimp only[t];clear*-N de se;omega
 refine⟨n.crossPolynomial,n.initialSource,?_,xn,xx,by clear*-V;omega,by clear*-V;omega,?_,?_,?_,?_⟩
 · have h1:=c.first_factor
   have h2:=c.second_factor
   have h3:=c.D_eq
   dsimp only[n,t,a] at *
   clear*-h1 h2 h3
   omega
 · change ord x (∂ b)%2=0
   have rn:Hj b≠0:=by intro h;apply s;rw[rationalDerivative,h,zero_pow (by decide)]
   rw[rationalDerivative,tI x rn,Nat.cast_ofNat]
   omega
 · have N:=ugV x W s
   rw[M] at N
   have nn:0≤n.firstDenominator:=c.first_denominator_nonneg
   change _≤ord x (∂ b)
   clear*-N nn;omega
 · intro xp xl U
   have den:n.firstDenominator=0:=hVh data x c xp xl
   rw[den] at M
   have Q:ord x b%2=1:=by clear*-M U;omega
   change ord x (∂ b)=_
   rw[(uq2 x W Q).2,M,zero_sub]
 · have gn:G≠0:=agf data.secondG_ne
   have I:=hVi x (mul_ne_zero gn s) dh S q
   have go:ord x G=g:=rfl
   rw[sC x gn s,go,add_comm g,ds,←lu] at I
   exact I

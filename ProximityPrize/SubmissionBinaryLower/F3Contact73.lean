import ProximityPrize.SubmissionBinaryLower.ContactFee72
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
private lemma lr5 {g l y k w z a v u:E} (d:w≠0) (yn:y≠0) (f:v≠0)
 (b:g*l=w^2*y) (e:E):
 (e^(2^3)*(a^2*g)*z^2*(k^2*u)/(v^2*(1:E)))*y=
  (e^4*a*g*z*k/(v*w))^2*(l*u):=by
 rw[mul_one,div_mul_eq_mul_div]
 have c:g*y=g^2*l/w^2:=by
  rw[eq_div_iff (pow_ne_zero 2 d)]
  linear_combination -g*b
 rw[show e^(2^3)*(a^2*g)*z^2*(k^2*u)*y=e^8*a^2*z^2*k^2*u*(g*y) by norm_num;ring,c]
 field_simp
 <;>ring

lemma lr3 (data:A.OR B r) (e:K[X]) (b:B.den=e^(2^3)):
 ∃ C₀:EL,ext (apk data)*ext (A.Rq B)*ext (ji A.Y)=
   C₀^2*(ext (ji (D.gj 1)/ji jF)*ext data.direction):=by
 have c:ji (D.gj 2)*(ji (D.gj 1)/ji jF)=A.lU.next^2*ji A.Y:=by
  rw[←mul_div_assoc,←map_mul]
  exact A.lU.factor
 have y:ji A.Y≠0:=adZ (uic A.lU.coprime).ne_zero
 have a:=lr5 (k:=A.adO) (u:=data.direction) (a:=ji (C A.gamma))
   (z:=A.bcW B) A.lU.next_ne y data.aMX c (ji e)
 have h:apk data*A.Rq B*ji A.Y=
   (ji e^4*ji (C A.gamma)*ji (D.gj 2)*A.bcW B*A.adO/(A.apl B*A.lU.next))^2*
   (ji (D.gj 1)/ji jF*data.direction):=by
  rw[←a,apk,CQ.OR.S,data.det,b,map_pow,mul_one,
     ←div_div,div_mul_cancel₀ _ (A.ulL B)]
 refine⟨ext (ji e^4*ji (C A.gamma)*ji (D.gj 2)*A.bcW B*A.adO/(A.apl B*A.lU.next)),?_⟩
 simpa only[map_mul,map_pow] using congrArg ext h

private lemma l0E {b c:EL} (n:c^2*b≠0):
 ∂ (c^2*b)/(c^2*b)=∂ b/b:=by
 have a:=left_ne_zero_of_mul n
 rw[TA,Z5.uzS,zero_mul,zero_add,mul_div_mul_left _ _ a]

lemma lr1 (data:A.OR B r) (e:K[X]) (a:B.den=e^(2^3)):
 ∂ (ext (apk data)*ext (A.Rq B)*ext (ji A.Y))/
   (ext (apk data)*ext (A.Rq B)*ext (ji A.Y))=
 ∂ (ext (ji (D.gj 1)/ji jF)*ext data.direction)/
   (ext (ji (D.gj 1)/ji jF)*ext data.direction):=by
 obtain⟨c,h⟩:=lr3 data e a
 rw[h]
 apply l0E
 rw[←h]
 exact mul_ne_zero (mul_ne_zero (u39 data) (agx (A.ulL B)))
   (agf (uic A.lU.coprime).ne_zero)

lemma fw8 (data:A.OR B r) (e:K[X]) (a:B.den=e^(2^3)):
 ∂ (ext (apk data))/ext (apk data)+(ext (A.arz B))^4/
   ((ext (ji (C A.gamma)))^4*ext (A.Rq B)*ext (ji A.Y))=
 ∂ (ext (ji (D.gj 1)/ji jF)*ext data.direction)/
   (ext (ji (D.gj 1)/ji jF)*ext data.direction):=
 (hHE data).symm.trans (lr1 data e a)
end
end ProximityPrize.SubmissionBinaryLower.T60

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

private lemma lrN (x:L) {a b f d:EL} (j:a≠0) (n:b≠0) (r:f≠0)
 (q:f+1=a+b) (p:d≠0) (u:∂ a/a+d≠0) (s:0<ord x f) (o:0<ord x b):
 min (min (ord x f-1) (ord x b-1)) (ord x d)≤ord x (∂ a/a+d):=by
 by_cases z:∂ a=0
 ·rw[z,zero_div,zero_add];exact min_le_right _ _
 have e:f+b=a+1:=by
   rw[←add_zero (f+b),←Z5.add_zero 1,←add_assoc,add_right_comm f b 1,q,add_assoc a,Z5.add_zero,add_zero]
 have c:∂ (a+1)=∂ a:=by
  rw[ufR,←map_one (algebraMap L[X] EL),ufU,derivative_one,map_zero,add_zero]
 have h:a+1≠0:=Z5.nz (by rw[c];exact z)
 have g:=ulG x r n (show f+b≠0 by rw[e];exact h)
 rw[e] at g
 have t:0<ord x (a+1):=lt_of_lt_of_le (lt_min s o) g
 have m:=(uiJ x (one_ne_zero:(1:EL)≠0) h (by simpa only[ord_one] using t)).2
 rw[add_comm 1,add_assoc,Z5.add_zero,add_zero,ord_one] at m
 have k:=ugV x h (by rw[c];exact z)
 rw[c] at k
 have l:=ulG x (div_ne_zero z j) p u
 rw[Xq x z j,m] at l
 clear*-l k g;omega

lemma b9M (data:A.OR B r) (x:L) (m:ℤ):
 ord x (ext data.direction)=(data.Em x m).firstDirection-(data.Em x m).secondNumerator:=by
 change _=ord x (ext R)-ord x (ext (ji (A.tA B)))
 have z:=congrArg (ord x) (congrArg ext data.R_eq)
 rw[map_mul,sC x (agf data.secondG_ne) (agx data.direction_ne)] at z
 exact(eq_sub_iff_add_eq.mpr ((add_comm _ _).trans z.symm))

lemma u38 (data:A.OR B r) (b:aeF A r) (x:L) (m:ℤ):
 ord x (ext (ji (D.gj 1)/ji jF))=(data.Em x m).middle:=by
 have d:jF≠0:=by intro c;have a:=Hv.UZ;rw[c,natDegree_zero] at a;omega
 rw[map_div₀,Xq x (agf b.bn) (agf d)]
 rfl

lemma hHD (data:A.OR B r) (o:aeF A r) (x:L) (e:K[X])
 (q:B.den=e^(2^3)) {f:EL} (T:rho data=f^((2:ℕ)^0))
 {j:oY} {m:ℤ} (p:aaH j (data.Em x m))
 (y:∂ (ext (ji (D.gj 1)/ji jF)*ext data.direction)≠0):
 let n:=data.Em x m
 let i:=j.qW
 let g:=n.secondNumerator
 let r:=2*n.terminalDenominator+n.finalSource
 let w:=g-n.firstDirection
 let l:=ext (ji (D.gj 1)/ji jF)
 let h:=ord x (∂ (l*ext data.direction)/(l*ext data.direction))+ord x l
 ∀ b:ℤ,b≤n.middle →
   b-(b-w)%2≤h ∧
   (0<ord x f->r+i<2*g →
    min (min (b+ord x f-1) (b+g-(r+i)/2-1)) (2*r-n.finalSource-n.leading)≤h):=by
 intro n i g t w l h b u
 have I:ord x l=n.middle:=u38 data o x m
 have ud:ord x (ext data.direction)= -w:=by rw[b9M data x m];dsimp only[w,g,n];omega
 have nz:=Z5.nz y
 constructor
 ·have J:=ugV x nz y
  have R:ord x (l*ext data.direction)=n.middle-w:=by
    rw[sC x (left_ne_zero_of_mul nz) (agx data.direction_ne),I,ud];omega
  change ord x (l*ext data.direction)-ord x (l*ext data.direction)%2≤_ at J
  dsimp only[h]
  rw[Xq x y nz,I,R]
  rw[R] at J
  clear*-J u;omega
 intro fp G
 let a:=ext (apk data)
 let c:=ext (aQ5 A B)
 let d:=(ext (A.arz B))^4/((ext (ji (C A.gamma)))^4*ext (A.Rq B)*ext (ji A.Y))
 have V:c≠0:=agx (div_ne_zero (mul_ne_zero (adZ data.secondG_ne) (adZ A.lU.abU)) data.aOH)
 have v:=agf (C_ne_zero.mpr A.gamma_ne)
 have N:ext (ji A.Y)≠0:=agf (uic A.lU.coprime).ne_zero
 have z:=agx (A.ulL B)
 have M:=agx data.aOH
 have nd:d≠0:=div_ne_zero (pow_ne_zero _ M) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ v) z) N)
 have hm:=p.middle_lower
 have Q:=p.first_factor
 have U:=p.second_factor
 have P:=p.D_eq
 have ii:=p.first_source_simple
 have fr:=p.first_denominator_nonneg
 have F:ord x c=g+n.firstDenominator-n.crossPolynomial:=(u2r data x).2
 have O:g-(t+i)/2≤ord x c:=by
   rw[F]
   dsimp only[t,n,i]
   have nn:=p.leading_nonneg
   have ni:0≤j.qW:=by cases j <;> decide
   clear*-hm Q U P ii fr nn ni;omega
 have W:0<ord x c:=by clear*-O G;omega
 have dc:ord x d=4*n.crossPolynomial-n.finalSource-n.initialSource:=by
  have zg:ord x (ext (ji (C A.gamma)))=0:=by
   rw[LD]
   simp[A.gamma_ne]
  dsimp only[d]
  rw[Xq x (pow_ne_zero _ M) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ v) z) N),tI x M,
     sC x (mul_ne_zero (pow_ne_zero _ v) z) N,sC x (pow_ne_zero _ v) z,tI x v,zg]
  change (↑(4:ℕ):ℤ)*n.crossPolynomial-((↑(4:ℕ):ℤ)*0+n.finalSource+n.initialSource)=_
  norm_num;ring
 have s:ord x d+n.middle=2*t-n.finalSource-n.leading:=by
  rw[dc]
  dsimp only[t,n]
  clear*-Q U P;omega
 have S:∂ a/a+d=∂ (l*ext data.direction)/(l*ext data.direction):=fw8 data e q
 have e1:f+1=a+c:=by
  have H:rho data=f:=by simpa using T
  rw[←H];exact uwA data
 have fn:f≠0:=by
  have H:rho data=f:=by simpa using T
  rw[←H];exact aXd data
 have k:=lrN x (u39 data) V fn e1 nd (by rw[S];exact div_ne_zero y nz) fp W
 rw[S] at k
 dsimp only[h];rw[I]
 clear*-k s u O;omega
lemma ihk (data:A.OR B r) (j:aeF A r) (x:L) (e:K[X])
 (u:B.den=e^(2^3)) {f:EL} (hf:rho data=f^((2:ℕ)^2))
 {I:oY} {m:ℤ} (o:aaH I (data.Em x m))
 (gd:8∣(data.Em x m).secondNumerator) (zd:8∣(data.Em x m).secondDenominator):
 let n:=data.Em x m
 let g:=n.secondNumerator
 let t:=2*n.terminalDenominator+n.finalSource
 let w:=g-n.firstDirection
 let l:=ext (ji (D.gj 1)/ji jF)
 let v:=l*ext data.direction
 let N:=(t-n.firstCoefficient)/2
 let F:=n.middle+w+n.firstCoefficient-n.leading-g+(N-N%2)
 let h:=ord x (∂ v/v)+ord x l
 (∂ v=0->F≤2*t-n.finalSource-n.leading/\(n.middle-w)%2=0) ∧
 (∂ v≠0->min F (2*t-n.finalSource-n.leading)≤h/\n.middle-(n.middle-w)%2≤h):=by
 intro n g t w l v N F h
 have W:ord x l=n.middle:=u38 data j x m
 have ud:ord x (ext data.direction)= -w:=by rw[b9M data x m];dsimp only[w,g,n];omega
 have mn:jF≠0:=by intro hz;have hh:=Hv.UZ;rw[hz,natDegree_zero] at hh;omega
 have ln:l≠0:=agx (div_ne_zero (adZ j.bn) (adZ mn))
 have P:v≠0:=mul_ne_zero ln (agx data.direction_ne)
 have Q:ord x v=n.middle-w:=by rw[show v=l*ext data.direction from rfl,sC x ln (agx data.direction_ne),W,ud];omega
 let a:=ext (apk data)
 let c:=ext (aQ5 A B)
 let d:=(ext (A.arz B))^4/((ext (ji (C A.gamma)))^4*ext (A.Rq B)*ext (ji A.Y))
 have bn:c≠0:=agx (div_ne_zero (mul_ne_zero (adZ data.secondG_ne) (adZ A.lU.abU)) data.aOH)
 have M:=agf (C_ne_zero.mpr A.gamma_ne)
 have i:ext (ji A.Y)≠0:=agf (uic A.lU.coprime).ne_zero
 have O:=agx (A.ulL B)
 have J:=agx data.aOH
 have nd:d≠0:=div_ne_zero (pow_ne_zero _ J) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ M) O) i)
 have hm:=o.middle_lower
 have ff:=o.first_factor
 have ss:=o.second_factor
 have er:=o.D_eq
 have ii:=o.first_source_simple
 have fr:=o.first_denominator_nonneg
 have co:ord x c=g+n.firstDenominator-n.crossPolynomial:=(u2r data x).2
 have dc:ord x d=4*n.crossPolynomial-n.finalSource-n.initialSource:=by
  have zg:ord x (ext (ji (C A.gamma)))=0:=by
   rw[LD]
   simp[A.gamma_ne]
  dsimp only[d]
  rw[Xq x (pow_ne_zero _ J) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ M) O) i),tI x J,
     sC x (mul_ne_zero (pow_ne_zero _ M) O) i,sC x (pow_ne_zero _ M) O,tI x M,zg]
  change (↑(4:ℕ):ℤ)*n.crossPolynomial-((↑(4:ℕ):ℤ)*0+n.finalSource+n.initialSource)=_
  norm_num;ring
 have k:ord x d+n.middle=2*t-n.finalSource-n.leading:=by
  rw[dc]
  dsimp only[t,n]
  clear*-ff ss er;omega
 have H:∂ a/a+d=∂ (l*ext data.direction)/(l*ext data.direction):=fw8 data e u
 have R:t-n.firstCoefficient=2*n.crossPolynomial:=by
  dsimp only[t,n];clear*-ss er;omega
 have an:a≠0:=u39 data
 have lo (p:∂ a≠0):F≤ord x (∂ a/a)+n.middle:=by
  have S:∂ c=∂ a:=by
   have e1:f^((2:ℕ)^2)+1=a+c:=hf ▸ uwA data
   have wa:∂ (1:EL)=0:=by rw[←map_one (algebraMap L[X] EL),ufU,derivative_one,map_zero]
   have hd:=congrArg rationalDerivative e1
   rw[ufR,ufR,wa,add_zero,show (2:ℕ)^2=2*2 by decide,pow_mul,Z5.uzS] at hd
   exact(eq_neg_of_add_eq_zero_right hd.symm).trans (CharTwo.neg_eq _)
  have bc:g+n.secondDenominator-n.crossPolynomial-n.crossPolynomial%2≤ord x (∂ a):=by
   by_cases gz:g=0
   ·have s:∂ (c+1)=∂ a:=by
     rw[ufR,←map_one (algebraMap L[X] EL),ufU,derivative_one,map_zero,add_zero,S]
    have pn:c+1≠0:=Z5.nz (by rw[s];exact p)
    have pc:c+1=ext (ji A.G)*ext (ji B.den)/ext (A.arz B):=by
     dsimp only[c,aQ5]
     rw[map_div₀,map_mul,div_add_one J,← map_mul,←map_add]
     congr 2
     rw[data.aIC,add_comm (ji A.G*ji B.den),←add_assoc,Z5.add_zero,zero_add,map_mul]
    have pd:ord x (c+1)=n.firstNumerator+n.secondDenominator-n.crossPolynomial:=by
     have pp:=pn
     rw[pc] at pp ⊢
     have nn:=left_ne_zero_of_mul (div_ne_zero_iff.mp pp).1
     rw[Xq x (div_ne_zero_iff.mp pp).1 J,sC x nn (agf B.abU)]
     rfl
    have h0:=ugV x pn (by rw[s];exact p)
    rw[s,pd] at h0
    have first:0≤n.firstNumerator:=o.first_numerator_nonneg
    change 8∣n.secondDenominator at zd
    clear*-gz h0 first zd;omega
   have b:=ugV x bn (by rw[S];exact p)
   rw[S,co] at b
   have zero:g=0\/n.secondDenominator=0:=o.coprime_second
   change 8∣g at gd
   change 0≤n.firstDenominator at fr
   clear*-b zero gz gd fr;omega
  have oa:ord x a=n.secondDenominator+n.leading+2*(g-3*n.terminalDenominator)+n.resultantDirection-2*n.terminalVOrder-n.finalSource:=(u2r data x).1
  have vv:n.terminalVOrder=n.determinantRoot-2*n.terminalDenominator:=o.V_eq
  have wb:n.resultantDirection=n.determinant+n.firstDirection-n.secondNumerator:=o.S_eq
  have T:n.determinant=2*n.determinantRoot:=o.det_eq
  rw[Xq x p an]
  dsimp only[F,N,w,t,g] at *
  clear*-bc oa vv wb T R;omega
 change ∂ a/a+d=∂ v/v at H
 constructor
 ·intro dz
  have V:∂ a/a=d:=by rw[dz,zero_div] at H;exact(eq_neg_of_add_eq_zero_left H).trans (CharTwo.neg_eq _)
  have p:∂ a≠0:=by intro z;rw[z,zero_div] at V;exact nd V.symm
  have q:=lo p
  rw[V,k] at q
  refine⟨q,?_⟩
  obtain⟨y,hy⟩:=(uh9 v).mp dz
  have yn:y≠0:=by intro e;apply P;rw[hy,e];simp
  rw[hy,tI x yn,Nat.cast_ofNat] at Q
  clear*-Q;omega
 intro U
 constructor
 ·unfold h
  rw[W,←H]
  by_cases p:∂ a=0
  ·rw[p,zero_div,zero_add,k];exact min_le_right _ _
  have q:=lo p
  have mm:=ulG x (div_ne_zero p an) nd (by rw[H];exact div_ne_zero U P)
  clear*-q mm k;omega
 have b:=ugV x P U
 rw[Q] at b
 unfold h
 rw[Xq x U P,W,Q]
 clear*-b;omega

end
end ProximityPrize.SubmissionBinaryLower.T60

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
noncomputable def ux6 (A:CQ s p q R T)
 (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q):EL:=
 ext (ji A.lU.den/A.arz B)


private lemma lOC (data:A.OR B r) (x:L)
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

private lemma lOH (x:L) {b a h:EL} (d:b≠0) (c:a≠0) (f:h≠0) (g:h=a+b):
  ((ord x h=ord x a/\ord x h≤ord x b)\/(ord x b=ord x h/\ord x h≤ord x a) ∨
    (ord x b=ord x a/\ord x a≤ord x h)):=by
 subst h
 rcases lt_trichotomy (ord x a) (ord x b) with l|e|r
 · left;rw[(uiJ x c d l).2];exact⟨rfl,l.le⟩
 · right;right;exact⟨e.symm,by simpa only[e,min_self] using ulG x c d f⟩
 · right;left;rw[add_comm,(uiJ x d c r).2];exact⟨rfl,r.le⟩

def u55 (i r e w g a z u D χ c b:ℤ):Prop:=
 0≤c/\2*c≤r+i/\0≤b/\b≤1 ∧
  χ%2=0 ∧ -c-1≤χ/\(0<c->c<g->c%2=1 → χ= -c-1) ∧
  let d:=z+a+2*g-w-r+4*c-e-b
  ((D+u=d/\D+u≤χ+g)\/(χ+g=D+u/\D+u≤d)\/(χ+g=d/\d≤D+u))

lemma cMO (data:A.OR B r) (x:L) (J e:K[X])
 (y:A.tA B=J^(2^3)) (v:B.den=e^(2^3))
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
 (∂ (ux6 A B)=0->z+a+2*g-w-t-n.finalSource-1≤l+u) ∧
 (∂ (ux6 A B)≠0->u55 i t n.finalSource w g a z u l (ord x (∂ (ux6 A B))) n.crossPolynomial n.initialSource):=by

 intro n i g z a t w u l
 let h:=ext (apk data)
 let b:=ux6 A B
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
   have eq:∂ h/h+d=0:=by rw[show ∂ h/h+d=_ from fw8 data e v,dz,zero_div]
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
   rw[y,show (2:ℕ)^3=4*2 by decide,pow_mul,map_pow,map_pow,Z5.uzS]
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
   dsimp only[b,ux6]
   rw[map_div₀,Xq x (agf A.lU.abU) O];rfl
 have xx:2*n.crossPolynomial≤t+i:=by
   have N: -i≤n.firstCoefficient:=c.uiX
   have de:n.terminalDenominator=n.secondCoefficient+n.crossPolynomial:=c.D_eq
   have se:n.firstCoefficient=2*n.secondCoefficient+n.finalSource:=c.second_factor
   dsimp only[t];clear*-N de se;omega
 refine⟨xn,xx,by clear*-V;omega,by clear*-V;omega,?_,?_,?_,?_⟩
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
   have den:n.firstDenominator=0:=lOC data x c xp xl
   rw[den] at M
   have Q:ord x b%2=1:=by clear*-M U;omega
   change ord x (∂ b)=_
   rw[(uq2 x W Q).2,M,zero_sub]
 · have gn:G≠0:=agf data.secondG_ne
   have I:=lOH x (mul_ne_zero gn s) dh S q
   have go:ord x G=g:=rfl
   rw[sC x gn s,go,add_comm g,ds,←lu] at I
   exact I

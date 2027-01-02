import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceGeneralTPoleLocal6407
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl lY lY.kA
open Hv Fl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
attribute [local irreducible] jF
private lemma nz(p:K[X])(a:p≠0):ji p≠0:=
 fun z=>a ((IsFractionRing.injective K[X] E) (by simpa [ji] using z))
private lemma Mn:ji jF≠0:=nz _ (fun z=>by
 have h:=UZ
 rw[z,natDegree_zero] at h
 omega)
lemma uuk(D:kA)(y:K):
  D.f1.eval (C y)=D.gj 2*(C y)^4+D.gj 1*(C y)^2+D.gj 0:=by
 rw[D.umE,Fin.sum_univ_three]
 simp[eval_add,eval_mul,eval_C,eval_pow,eval_X]
 ring
lemma u5G{F:Type*} [Field F] [CharP F 2](a b c v y:F):
  a*(v+y)^4+b*(v+y)^2+(a*y^4+b*y^2+c)=a*v^4+b*v^2+c:=by
 have d:(v+y)^4=v^4+y^4:=by
  rw[show (4:ℕ)=2*2 by decide,pow_mul,add_pow_char _ _ 2,add_pow_char _ _ 2,<-pow_mul,<-pow_mul]
 rw[d,add_pow_char _ _ 2]
 linear_combination (a*y^4+b*y^2)*CharTwo.two_eq_zero (R:=F)
lemma ft9{D:kA}(S:pX D)
  (p0:S.P0≠0)(bn:D.gj 1≠0)(p q r:K[X])(qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative)(r2:r^2=(D.gj 1*D.gj 0).derivative)
  (R T:E)(Tn:T≠0)(norm:(D.f1.map ji).eval (Ec S)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (cap:∀ i,D.k i<=3)(x:L):
  let a:=ext (ji (D.gj 2))
  let j:=ext (ukS S p q)
  let k:=ext (PE p q r)
  let u:=ext (Uy S q r)
  let g:=Fb D x
  (-4*g<=ord x k+max 0 (-ord x j)+ord x u /\
   2*max 0 (-ord x (ext T))<=2*ord x k+ord x a+6*g):=by
 let a:=ext (ji (D.gj 2))
 let b:=ext (ji (D.gj 1))
 let c:=ext (ji (D.gj 0))
 let v:=ext (Ec S)
 let P:=ext (ji p)
 let Q:=ext (ji q)
 let B:=ext (ji r)
 let M:=ext (ji jF)
 let H:=ext ((D.f1.map ji).eval (Ec S))
 let k:=ext (PE p q r)
 let J:=ext (ukS S p q)
 let U:=ext (Uy S q r)
 let A:=ext R
 let s:=ext T
 let g:=Fb D x
 have aN:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.GV)
 have qN:Q≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn)
 have mN:M≠0:=(_root_.map_ne_zero ext).mpr Mn
 have kN:k≠0:=(_root_.map_ne_zero ext).mpr (ukF S p q r p2 q2 r2)
 have uN:U≠0:=(_root_.map_ne_zero ext).mpr (ukT S p0 q r q2 r2)
 have tN:s≠0:=(_root_.map_ne_zero ext).mpr Tn
 have O:rationalDerivative M=ext (ji (C (jF.coeff 1))):=by
  dsimp only[M]
  rw[uh8,ufU,ue4.1]
 have md:rationalDerivative M≠0:=O.symm ▸
  (_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr ue4.2.1))
 have wb:ord x (rationalDerivative M)=0:=by rw[O,uiZ]
 have eq:H/a=M^3*A^4+M^4*s^4:=by
  simpa only[H,a,M,A,s,map_div₀,map_add,map_mul,map_pow] using congrArg ext norm
 have W:H=a*v^4+b*v^2+c:=by
  have e:=(unF S).1
  have Q:(D.f1.map ji).eval (Ec S)=
    ji (D.gj 2)*(Ec S)^4+ji (D.gj 1)*(Ec S)^2+
    ji (D.gj 0):=by
   rw[e]
   simp only[quartic,eval_add,eval_mul,eval_pow,eval_X,eval_C]
  simpa only[H,a,b,c,v,map_add,map_mul,map_pow] using congrArg ext Q
 have F:M*J=Q*v+P:=by
  have h:ji jF*ukS S p q=ji q*Ec S+ji p:=by
   unfold ukS
   rw[mul_comm (ji jF),div_mul_cancel₀ _ Mn]
  simpa only[M,J,Q,P,v,map_mul,map_add] using congrArg ext h
 have wg:M^2*k=P^2+Q*B:=by
  have h:(ji jF)^2*PE p q r=(ji p)^2+ji q*ji r:=by
   unfold PE
   rw[mul_comm ((ji jF)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only[M,k,P,Q,B,map_mul,map_pow,map_add] using congrArg ext h
 have wa:M^2*U=B+Q*v^2:=by
  have h:(ji jF)^2*Uy S q r=ji r+ji q*(Ec S)^2:=by
   unfold Uy
   rw[mul_comm ((ji jF)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only[M,U,B,Q,v,map_mul,map_pow,map_add] using congrArg ext h
 have a0:0<=ord x a:=by dsimp only[a];rw[LD];positivity
 have b0:0<=ord x b:=by dsimp only[b];rw[LD];positivity
 have c0:0<=ord x c:=by dsimp only[c];rw[LD];positivity
 have P0:0<=ord x P:=by dsimp only[P];rw[LD];positivity
 have Q0:0<=ord x Q:=by dsimp only[Q];rw[LD];positivity
 have B0:0<=ord x B:=by dsimp only[B];rw[LD];positivity
 have Pv:0<=ord x (P^2*v):=umt S 2 0 p p2 x
 have Qv:0<=ord x (Q^2*v):=umt S 2 1 q q2 x
 have Bv:0<=ord x (B^2*v):=umt S 1 0 r r2 x
 have N:max 0 (-ord x v)-2*ord x M<=ord x k:=
  cMP (p:=P) (q:=Q) (r:=B) (M:=M) (v:=v) (k:=k)
   x qN mN kN wg P0 Q0 B0 Pv Qv Bv
 change -4*g<=ord x k+max 0 (-ord x J)+ord x U /\
  2*max 0 (-ord x s)<=2*ord x k+ord x a+6*g
 have wi (e:ℤ)(e01:e=0\/e=1)(me:ord x M=e)(el:g=e):
   -4*g<=ord x k+max 0 (-ord x J)+ord x U /\
   2*max 0 (-ord x s)<=2*ord x k+ord x a+6*g:=by
  simpa only[el] using lSL (a:=a) (b:=b) (c:=c)
   (p:=P) (q:=Q) (r:=B) (v:=v) (H:=H) (M:=M) (J:=J) (k:=k) (U:=U) (R:=A) (T:=s)
   x aN qN mN tN uN md wb eq W F wa a0 b0 c0 P0 Q0 B0 e e01 me N
 by_cases G:∃ i:I,x=jK (BinaryIRSProfile.domain i)
 ·obtain⟨i,ix⟩:=G
  have me:ord x M=1:=ulo x ⟨i,ix⟩
  by_cases hi:2<=D.k i
  ·have lo:g=0:=by
    unfold g Fb
    apply if_neg
    intro hx
    obtain⟨j,h,e⟩:=Finset.mem_map.mp hx
    change jK (BinaryIRSProfile.domain j)=x at e
    have ij:=BinaryIRSProfile.domain.injective ((jK).injective (e.trans ix))
    have wj:=(Finset.mem_filter.mp h).2
    rw[ij] at wj
    omega
   let y:=D.y i
   let f:=ext (ji (C y))
   let V:=ext (Ec S+ji (C y))
   let m:=ext (ji (p+q*C y))
   let w:=ext (ji (r+q*(C y)^2))
   let cy:=D.f1.eval (C y)
   let l:=ext (ji cy)
   have Ve:V=v+f:=by simp only[V,v,f,map_add]
   have Pe:m=P+Q*f:=by simp only[m,P,Q,f,map_add,map_mul]
   have Be:w=B+Q*f^2:=by simp only[w,B,Q,f,map_add,map_mul,map_pow]
   obtain⟨e₁,e₂,e₃⟩:=uuy Q P B v f
   have we:M*J=Q*V+m:=by rw[Ve,Pe,e₁];exact F
   have wh:M^2*k=m^2+Q*w:=by rw[Pe,Be,e₂];exact wg
   have wf:M^2*U=w+Q*V^2:=by rw[Be,Ve,e₃];exact wa
   have P1:m=0\/1<=ord x m:=by
    rw[ix]
    apply uqD _ _ 1
    have d:=(dja i hi p q r p2 q2 r2).1
    exact d.imp (by intro z;rw[z,map_zero]) (by intro z;rw[ord_algebraMap];exact_mod_cast z)
   obtain⟨B2,mixed⟩:=djp S p q r qn bn p2 q2 r2 i hi (cap i) x ix
   obtain⟨k0,km⟩:=hK8 (p:=m) (q:=Q) (r:=w) (V:=V) (M:=M)
    (k:=k) x qN mN kN wh me Q0 P1 B2 mixed
   have wc:l=a*f^4+b*f^2+c:=by
    dsimp only[l,cy]
    rw[uuk]
    simp only[a,b,c,f,map_add,map_mul,map_pow]
   have wd:H=a*V^4+b*V^2+l:=by
    rw[Ve,wc,u5G]
    exact W
   have b1:1<=ord x b:=by
    dsimp only[b]
    rw[ix,LD,<-eq_rootMultiplicity_map (jK).injective]
    have d:=(rootMultiplicity_pos bn).mpr (upT i hi)
    omega
   have c3:l=0\/3<=ord x l:=by
    by_cases z:cy=0
    ·exact Or.inl (by dsimp only[l];rw[z,map_zero,map_zero])
    have t:2*D.k i-1<=cy.rootMultiplicity (BinaryIRSProfile.domain i):=
     (le_rootMultiplicity_iff z).mpr (uqS i)
    right
    dsimp only[l]
    rw[ix,LD,<-eq_rootMultiplicity_map (jK).injective]
    omega
   rw[lo,mul_zero,mul_zero,add_zero]
   refine⟨lSM (p:=m) (q:=Q) (r:=w) (V:=V) (M:=M)
    (J:=J) (k:=k) (U:=U) x qN mN uN we wf me Q0 B2 k0 ?_,?_⟩
   ·intro n o
    exact⟨(mixed n o).1,km n o⟩
   ·exact lSG (a:=a) (b:=b) (c:=l) (V:=V) (H:=H) (M:=M)
     (R:=A) (T:=s) (k:=k) x aN mN tN md wb eq wd a0 b1 c3 me k0 km
  ·have lo:g=1:=by
    unfold g Fb
    apply if_pos
    exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,ix.symm⟩
   exact wi 1 (Or.inr rfl) me lo
 ·have me:=usX x G
  have lo:g=0:=by
   unfold g Fb
   apply if_neg
   intro h
   obtain⟨i,_,eq⟩:=Finset.mem_map.mp h
   exact G ⟨i,eq.symm⟩
  exact wi 0 (Or.inl rfl) me lo
private lemma lm7(x:L)(u:L[X])(j:u.derivative≠0):
  2*(u.rootMultiplicity x/2)<=u.derivative.rootMultiplicity x:=by
 set d:=u.rootMultiplicity x
 obtain⟨f,hf⟩:=pow_rootMultiplicity_dvd u x
 have b:u.derivative=(C (d:L)*(Polynomial.X-C x)^(d-1))*f+(Polynomial.X-C x)^d*f.derivative:=by
  rw[hf,derivative_mul,derivative_pow,derivative_sub,derivative_X,derivative_C,sub_zero,mul_one]
 have c:(Polynomial.X-C x)^(2*(d/2))∣u.derivative:=by
  rw[b]
  rcases Nat.even_or_odd d with ⟨s,g⟩ | ⟨s,g⟩
  ·have h:(d:L)=0:=by
    rw[g,Nat.cast_add,CharTwo.add_self_eq_zero]
   rw[h,map_zero,zero_mul,zero_mul,zero_add]
   have a:2*(d/2)=d:=by omega
   rw[a]
   exact dvd_mul_right _ _
  ·have a:2*(d/2)=d-1:=by omega
   rw[a]
   refine dvd_add ?_ ?_
   ·exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
   ·have e:d-1<=d:=by omega
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ e) _
 exact(le_rootMultiplicity_iff j).mpr c
private lemma u98(x:L)(z u w:K[X])(m:z^2=(u*w).derivative):
  ext (ji z)=0 \/
   (ord x (ext (ji u))+ord x (ext (ji w)))/2<=ord x (ext (ji z)):=by
 by_cases k:z=0
 ·exact Or.inl (by rw[k,map_zero,map_zero])
 right
 have g:(u*w).derivative≠0:=fun h=>pow_ne_zero 2 k (m.trans h)
 have d:u*w≠0:=fun h=>g (by rw[h,derivative_zero])
 have f:u≠0:=left_ne_zero_of_mul d
 have j:w≠0:=right_ne_zero_of_mul d
 have c:u.map jK≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr f
 have e:w.map jK≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr j
 have a:((u*w).map jK).derivative≠0:=by
  rw[derivative_map]
  exact(Polynomial.map_ne_zero_iff (jK).injective).mpr g
 have b:(z.map jK)^2=((u*w).map jK).derivative:=by
  rw[<- Polynomial.map_pow,m,<- derivative_map]
 have l:=lm7 x ((u*w).map jK) a
 rw[<- b,pow_two,rootMultiplicity_mul (mul_ne_zero ((Polynomial.map_ne_zero_iff (jK).injective).mpr k)
  ((Polynomial.map_ne_zero_iff (jK).injective).mpr k)),Polynomial.map_mul,
  rootMultiplicity_mul (mul_ne_zero c e)] at l
 rw[LD,LD,LD]
 omega
private lemma hGO(a b c p q:K[X])(y:K)
  (p2:p^2=(a*c).derivative)(h:q^2=(a*b).derivative):
  (p+q*C y)^2=(a*(a*(C y)^4+b*(C y)^2+c)).derivative:=by
 have f:(p+q*C y)^2=p^2+q^2*(C y)^2:=by
  rw[add_pow_char _ _ 2,mul_pow]
 have e:((a*(C y)^2)^2).derivative=0:=by
  rw[pow_two,derivative_mul,mul_comm (derivative _) _,CharTwo.add_self_eq_zero]
 have g:a*(a*(C y)^4+b*(C y)^2+c)=(a*(C y)^2)^2+a*b*(C y)^2+a*c:=by ring
 have d:((C y:K[X])^2).derivative=0:=by
  rw[<- map_pow,derivative_C]
 rw[f,g,derivative_add,derivative_add,e,zero_add,derivative_mul,d,mul_zero,add_zero,p2,h,add_comm]
lemma l4E{D:kA}(S:pX D)
  (p0:S.P0≠0)(bn:D.gj 1≠0)(p q r:K[X])(qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative)(r2:r^2=(D.gj 1*D.gj 0).derivative)
  (R T:E)(Tn:T≠0)(norm:(D.f1.map ji).eval (Ec S)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (cap:∀ i,D.k i<=3)(x:L):
  let k:=ext (PE p q r)
  let o:=Fb D x
  max 0 (-ord x (ext T))<=ord x k+3*o:=by
 let a:=ext (ji (D.gj 2))
 let b:=ext (ji (D.gj 1))
 let c:=ext (ji (D.gj 0))
 let v:=ext (Ec S)
 let P:=ext (ji p)
 let Q:=ext (ji q)
 let B:=ext (ji r)
 let M:=ext (ji jF)
 let H:=ext ((D.f1.map ji).eval (Ec S))
 let k:=ext (PE p q r)
 let s:=ext R
 let n:=ext T
 let o:=Fb D x
 have aN:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.GV)
 have qN:Q≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn)
 have N:M≠0:=(_root_.map_ne_zero ext).mpr Mn
 have kN:k≠0:=(_root_.map_ne_zero ext).mpr (ukF S p q r p2 q2 r2)
 have tN:n≠0:=(_root_.map_ne_zero ext).mpr Tn
 have F:rationalDerivative M=ext (ji (C (jF.coeff 1))):=by
  dsimp only[M]
  rw[uh8,ufU,ue4.1]
 have md:rationalDerivative M≠0:=F.symm ▸
  (_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr ue4.2.1))
 have wb:ord x (rationalDerivative M)=0:=by rw[F,uiZ]
 have eq:H/a=M^3*s^4+M^4*n^4:=by
  simpa only[H,a,M,s,n,map_div₀,map_add,map_mul,map_pow] using congrArg ext norm
 have wa:H=a*v^4+b*v^2+c:=by
  have e:=(unF S).1
  have Q':(D.f1.map ji).eval (Ec S)=
    ji (D.gj 2)*(Ec S)^4+ji (D.gj 1)*(Ec S)^2+
    ji (D.gj 0):=by
   rw[e]
   simp only[quartic,eval_add,eval_mul,eval_pow,eval_X,eval_C]
  simpa only[H,a,b,c,v,map_add,map_mul,map_pow] using congrArg ext Q'
 have O:M^2*k=P^2+Q*B:=by
  have h:(ji jF)^2*PE p q r=(ji p)^2+ji q*ji r:=by
   unfold PE
   rw[mul_comm ((ji jF)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only[M,k,P,Q,B,map_mul,map_pow,map_add] using congrArg ext h
 have a0:0<=ord x a:=by dsimp only[a];rw[LD];positivity
 have b0:0<=ord x b:=by dsimp only[b];rw[LD];positivity
 have c0:0<=ord x c:=by dsimp only[c];rw[LD];positivity
 have P0:0<=ord x P:=by dsimp only[P];rw[LD];positivity
 have Q0:0<=ord x Q:=by dsimp only[Q];rw[LD];positivity
 have B0:0<=ord x B:=by dsimp only[B];rw[LD];positivity
 have Pv:0<=ord x (P^2*v):=umt S 2 0 p p2 x
 have Qv:0<=ord x (Q^2*v):=umt S 2 1 q q2 x
 have Bv:0<=ord x (B^2*v):=umt S 1 0 r r2 x
 have W:max 0 (-ord x v)-2*ord x M<=ord x k:=
  cMP (p:=P) (q:=Q) (r:=B) (M:=M) (v:=v) (k:=k)
   x qN N kN O P0 Q0 B0 Pv Qv Bv
 have pA:P=0\/ord x a/2<=ord x P:=by
  rcases u98 x p (D.gj 2) (D.gj 0) p2 with h | h
  ·exact Or.inl h
  ·right;change (ord x a+ord x c)/2<=ord x P at h;omega
 have qA:Q=0\/ord x a/2<=ord x Q:=by
  rcases u98 x q (D.gj 2) (D.gj 1) q2 with h | h
  ·exact Or.inl h
  ·right;change (ord x a+ord x b)/2<=ord x Q at h;omega
 have U (e:ℤ)(u:ord x M=e):ord x a/2-2*e<=ord x k:=by
  have we:P^2=0\/ord x a/2<=ord x (P^2):=by
   rcases pA with h | h
   ·exact Or.inl (by rw[h,zero_pow (by decide)])
   ·by_cases pz:P=0
    ·exact Or.inl (by rw[pz,zero_pow (by decide)])
    ·right;rw[tI x pz];omega
  have wf:Q*B=0\/ord x a/2<=ord x (Q*B):=by
   rcases qA with h | h
   ·exact Or.inl (by rw[h,zero_mul])
   ·by_cases bz:B=0
    ·exact Or.inl (by rw[bz,mul_zero])
    ·right;rw[sC x qN bz];omega
  have wg:=uhn x (O ▸ mul_ne_zero (pow_ne_zero _ N) kN) we wf
  rw[min_self,<- O,sC x (pow_ne_zero _ N) kN,tI x N,u] at wg
  omega
 change max 0 (-ord x n)<=ord x k+3*o
 have wk (e:ℤ)(e01:e=0\/e=1)(u:ord x M=e)(el:o=e):
   max 0 (-ord x n)<=ord x k+3*o:=by
  rw[el]
  exact lSK (a:=a) (b:=b) (c:=c) (v:=v) (H:=H) (M:=M)
   (R:=s) (T:=n) (k:=k) x aN N tN md wb eq wa a0 b0 c0 e e01 u
   (by rwa [u] at W) (U e u)
 by_cases J:∃ i:I,x=jK (BinaryIRSProfile.domain i)
 ·obtain⟨i,ix⟩:=J
  have u:ord x M=1:=ulo x ⟨i,ix⟩
  by_cases hi:2<=D.k i
  ·have lo:o=0:=by
    unfold o Fb
    apply if_neg
    intro hx
    obtain⟨j,h,e⟩:=Finset.mem_map.mp hx
    change jK (BinaryIRSProfile.domain j)=x at e
    have ij:=BinaryIRSProfile.domain.injective ((jK).injective (e.trans ix))
    have wm:=(Finset.mem_filter.mp h).2
    rw[ij] at wm
    omega
   let y:=D.y i
   let g:=ext (ji (C y))
   let V:=ext (Ec S+ji (C y))
   let f:=ext (ji (p+q*C y))
   let l:=ext (ji (r+q*(C y)^2))
   let cy:=D.f1.eval (C y)
   let m:=ext (ji cy)
   have Ve:V=v+g:=by simp only[V,v,g,map_add]
   have Pe:f=P+Q*g:=by simp only[f,P,Q,g,map_add,map_mul]
   have Be:l=B+Q*g^2:=by simp only[l,B,Q,g,map_add,map_mul,map_pow]
   obtain⟨_,e₂,_⟩:=uuy Q P B v g
   have w:M^2*k=f^2+Q*l:=by rw[Pe,Be,e₂];exact O
   have P1:f=0\/1<=ord x f:=by
    rw[ix]
    apply uqD _ _ 1
    have d:=(dja i hi p q r p2 q2 r2).1
    exact d.imp (by intro z;rw[z,map_zero]) (by intro z;rw[ord_algebraMap];exact_mod_cast z)
   obtain⟨B2,mixed⟩:=djp S p q r qn bn p2 q2 r2 i hi (cap i) x ix
   obtain⟨k0,km⟩:=hK8 (p:=f) (q:=Q) (r:=l) (V:=V) (M:=M)
    (k:=k) x qN N kN w u Q0 P1 B2 mixed
   have wc:m=a*g^4+b*g^2+c:=by
    dsimp only[m,cy]
    rw[uuk]
    simp only[a,b,c,g,map_add,map_mul,map_pow]
   have wd:H=a*V^4+b*V^2+m:=by
    rw[Ve,wc,u5G]
    exact wa
   have b1:1<=ord x b:=by
    dsimp only[b]
    rw[ix,LD,<-eq_rootMultiplicity_map (jK).injective]
    have d:=(rootMultiplicity_pos bn).mpr (upT i hi)
    omega
   have c3:m=0\/3<=ord x m:=by
    by_cases z:cy=0
    ·exact Or.inl (by dsimp only[m];rw[z,map_zero,map_zero])
    have t:2*D.k i-1<=cy.rootMultiplicity (BinaryIRSProfile.domain i):=
     (le_rootMultiplicity_iff z).mpr (uqS i)
    right
    dsimp only[m]
    rw[ix,LD,<-eq_rootMultiplicity_map (jK).injective]
    omega
   have wp:(ord x a+1)/2<=ord x Q:=by
    rcases u98 x q (D.gj 2) (D.gj 1) q2 with h | h
    ·exact(qN h).elim
    ·change (ord x a+ord x b)/2<=ord x Q at h;omega
   have wi:f=0\/(ord x a+3)/2<=ord x f:=by
    have A:=hGO (D.gj 2) (D.gj 1) (D.gj 0) p q y p2 q2
    rw[<- uuk D y] at A
    change (p+q*C y)^2=(D.gj 2*cy).derivative at A
    rcases c3 with wn | wq
    ·have wj:cy=0:=by
      by_contra wh
      exact((_root_.map_ne_zero ext).mpr (nz _ wh)) wn
     rw[wj,mul_zero,derivative_zero] at A
     have wo:p+q*C y=0:=by
      by_contra wh
      exact pow_ne_zero 2 wh A
     exact Or.inl (by dsimp only[f];rw[wo,map_zero,map_zero])
    ·rcases u98 x (p+q*C y) (D.gj 2) cy A with h | h
     ·exact Or.inl h
     ·right;change (ord x a+ord x m)/2<=ord x f at h;omega
   have G:(ord x a+1)/2<=ord x k:=by
    have we:f^2=0\/(ord x a+1)/2+2<=ord x (f^2):=by
     rcases wi with h | h
     ·exact Or.inl (by rw[h,zero_pow (by decide)])
     ·by_cases pz:f=0
      ·exact Or.inl (by rw[pz,zero_pow (by decide)])
      ·right;rw[tI x pz];omega
    have wf:Q*l=0\/(ord x a+1)/2+2<=ord x (Q*l):=by
     have wl:l=0\/2<=ord x l:=B2
     rcases wl with h | h
     ·exact Or.inl (by rw[h,mul_zero])
     ·by_cases bz:l=0
      ·exact Or.inl (by rw[bz,mul_zero])
      ·right;rw[sC x qN bz];omega
    have wg:=uhn x (w ▸ mul_ne_zero (pow_ne_zero _ N) kN) we wf
    rw[min_self,<- w,sC x (pow_ne_zero _ N) kN,tI x N,u] at wg
    omega
   rw[lo,mul_zero,add_zero]
   exact lSH (a:=a) (b:=b) (c:=m) (V:=V) (H:=H) (M:=M)
    (R:=s) (T:=n) (k:=k) x aN N tN md wb eq wd a0 b1 c3 u k0 km G
  ·have lo:o=1:=by
    unfold o Fb
    apply if_pos
    exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,ix.symm⟩
   exact wk 1 (Or.inr rfl) u lo
 ·have u:=usX x J
  have lo:o=0:=by
   unfold o Fb
   apply if_neg
   intro h
   obtain⟨i,_,eq⟩:=Finset.mem_map.mp h
   exact J ⟨i,eq.symm⟩
  exact wk 0 (Or.inl rfl) u lo
lemma flj{D:kA}(S:pX D)
  (p0:S.P0≠0)(p q r:K[X])(G:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (l:q^2=(D.gj 2*D.gj 1).derivative)(m:r^2=(D.gj 1*D.gj 0).derivative)
  (x:L)
  (b:Fb D x=1)
  (d:ord x (ext (ukS S p q))<0):
  let j:=ext (ukS S p q)
  let k:=ext (PE p q r)
  let u:=ext (Uy S q r)
  (-3:ℤ)<=ord x k+(-ord x j)+ord x u:=by
 let v:=ext (Ec S)
 let P:=ext (ji p)
 let Q:=ext (ji q)
 let B:=ext (ji r)
 let M:=ext (ji jF)
 let k:=ext (PE p q r)
 let J:=ext (ukS S p q)
 let U:=ext (Uy S q r)
 have w:Q≠0:=(_root_.map_ne_zero ext).mpr (nz _ G)
 have s:M≠0:=(_root_.map_ne_zero ext).mpr Mn
 have C:k≠0:=(_root_.map_ne_zero ext).mpr (ukF S p q r p2 l m)
 have H:U≠0:=(_root_.map_ne_zero ext).mpr (ukT S p0 q r l m)
 have c:x∈uxJ D:=by
  by_contra h
  unfold Fb at b
  rw[if_neg h] at b
  omega
 obtain⟨i,_,ix'⟩:=Finset.mem_map.mp c
 have t:ord x M=1:=ulo x ⟨i,ix'.symm⟩
 have e:M*J=Q*v+P:=by
  have h:ji jF*ukS S p q=ji q*Ec S+ji p:=by
   unfold ukS
   rw[mul_comm (ji jF),div_mul_cancel₀ _ Mn]
  simpa only[M,J,Q,P,v,map_mul,map_add] using congrArg ext h
 have g:M^2*k=P^2+Q*B:=by
  have h:(ji jF)^2*PE p q r=(ji p)^2+ji q*ji r:=by
   unfold PE
   rw[mul_comm ((ji jF)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only[M,k,P,Q,B,map_mul,map_pow,map_add] using congrArg ext h
 have f:M^2*U=B+Q*v^2:=by
  have h:(ji jF)^2*Uy S q r=ji r+ji q*(Ec S)^2:=by
   unfold Uy
   rw[mul_comm ((ji jF)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only[M,U,B,Q,v,map_mul,map_pow,map_add] using congrArg ext h
 have P0:0<=ord x P:=by dsimp only[P];rw[LD];positivity
 have o:0<=ord x Q:=by dsimp only[Q];rw[LD];positivity
 have n:0<=ord x B:=by dsimp only[B];rw[LD];positivity
 have z:0<=ord x (P^2*v):=umt S 2 0 p p2 x
 have A:0<=ord x (Q^2*v):=umt S 2 1 q l x
 have y:0<=ord x (B^2*v):=umt S 1 0 r m x
 have a:max 0 (-ord x v)-2<=ord x k:=by
  have h:=cMP (p:=P) (q:=Q) (r:=B) (M:=M) (v:=v) (k:=k)
   x w s C g P0 o n z A y
  rw[t] at h
  omega
 exact lSO x w s H e f t P0 o n a d
noncomputable def uqV (D:kA):Finset L:=
 ((Finset.univ:Finset I).filter fun i=>D.k i=3).map
  ⟨fun i=>jK (BinaryIRSProfile.domain i),fun _ _ h=>
   BinaryIRSProfile.domain.injective ((jK).injective h)⟩
noncomputable def uk3 (D:kA)(x:L):ℤ:=
 if x∈uqV D then 1 else 0
lemma mLQ(D:kA)(cap:∀ i,D.k i<=3):(uqV D).card=D.n3:=by
 unfold uqV kA.n3
 rw[Finset.card_map]
 exact congrArg Finset.card (by
  ext i
  simp only[Finset.mem_filter,Finset.mem_univ,true_and]
  have h:=cap i
  omega)
lemma u8w(D:kA)(cap:∀ i,D.k i<=3)
  (S:Finset L)(h:uqV D⊆S):
  (∑ x∈S,uk3 D x)=(D.n3:ℤ):=by
 unfold uk3
 rw[<-Finset.sum_filter]
 simp only[Finset.sum_const,nsmul_eq_mul,mul_one]
 have a:S.filter (·∈uqV D)=uqV D:=by
  ext x
  simp only[Finset.mem_filter,and_iff_right_iff_imp]
  exact fun b=>h b
 rw[a,mLQ D cap]
lemma u7t{D:kA}(S:pX D)
  (p0:S.P0≠0)(bn:D.gj 1≠0)(p q r:K[X])(qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative)(r2:r^2=(D.gj 1*D.gj 0).derivative)
  (R T:E)(Tn:T≠0)(norm:(D.f1.map ji).eval (Ec S)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (cap:∀ i,D.k i<=3)(x:L):
  let k:=ext (PE p q r)
  let wr:=Fb D x
  max 0 (-ord x (ext T))+4*uk3 D x<=ord x k+3*wr:=by
 by_cases h3:x∈uqV D
 ·obtain⟨i,hi3,ix'⟩:=Finset.mem_map.mp h3
  have wg:D.k i=3:=(Finset.mem_filter.mp hi3).2
  have ix:x=jK (BinaryIRSProfile.domain i):=ix'.symm
  have wj:uk3 D x=1:=by unfold uk3;simp[h3]
  have lo:Fb D x=0:=by
   unfold Fb
   have wh:x∉uxJ D:=by
    intro hx
    obtain⟨j,h,e⟩:=Finset.mem_map.mp hx
    change jK (BinaryIRSProfile.domain j)=x at e
    have ij:=BinaryIRSProfile.domain.injective ((jK).injective (e.trans ix))
    have wl:=(Finset.mem_filter.mp h).2
    rw[ij] at wl
    omega
   simp[wh]
  let a:=ext (ji (D.gj 2))
  let b:=ext (ji (D.gj 1))
  let c:=ext (ji (D.gj 0))
  let v:=ext (Ec S)
  let P:=ext (ji p)
  let Q:=ext (ji q)
  let B:=ext (ji r)
  let M:=ext (ji jF)
  let H:=ext ((D.f1.map ji).eval (Ec S))
  let k:=ext (PE p q r)
  let w:=ext R
  let o:=ext T
  have aN:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.GV)
  have qN:Q≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn)
  have mN:M≠0:=(_root_.map_ne_zero ext).mpr Mn
  have kN:k≠0:=(_root_.map_ne_zero ext).mpr (ukF S p q r p2 q2 r2)
  have tN:o≠0:=(_root_.map_ne_zero ext).mpr Tn
  have J:rationalDerivative M=ext (ji (C (jF.coeff 1))):=by
   dsimp only[M]
   rw[uh8,ufU,ue4.1]
  have md:rationalDerivative M≠0:=J.symm ▸
   (_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr ue4.2.1))
  have wk:ord x (rationalDerivative M)=0:=by rw[J,uiZ]
  have eq:H/a=M^3*w^4+M^4*o^4:=by
   simpa only[H,a,M,w,o,map_div₀,map_add,map_mul,map_pow] using congrArg ext norm
  have we:H=a*v^4+b*v^2+c:=by
   have e:=(unF S).1
   have Q':(D.f1.map ji).eval (Ec S)=
     ji (D.gj 2)*(Ec S)^4+ji (D.gj 1)*(Ec S)^2+
     ji (D.gj 0):=by
    rw[e]
    simp only[quartic,eval_add,eval_mul,eval_pow,eval_X,eval_C]
   simpa only[H,a,b,c,v,map_add,map_mul,map_pow] using congrArg ext Q'
  have wm:M^2*k=P^2+Q*B:=by
   have h:(ji jF)^2*PE p q r=(ji p)^2+ji q*ji r:=by
    unfold PE
    rw[mul_comm ((ji jF)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
   simpa only[M,k,P,Q,B,map_mul,map_pow,map_add] using congrArg ext h
  have me:ord x M=1:=ulo x ⟨i,ix⟩
  let y:=D.y i
  let m:=ext (ji (C y))
  let V:=ext (Ec S+ji (C y))
  let d:=ext (ji (p+q*C y))
  let f:=ext (ji (r+q*(C y)^2))
  let W:=D.f1.eval (C y)
  let n:=ext (ji W)
  have Ve:V=v+m:=by simp only[V,v,m,map_add]
  have Pe:d=P+Q*m:=by simp only[d,P,Q,m,map_add,map_mul]
  have Be:f=B+Q*m^2:=by simp only[f,B,Q,m,map_add,map_mul,map_pow]
  obtain⟨_,e₂,_⟩:=uuy Q P B v m
  have s:M^2*k=d^2+Q*f:=by rw[Pe,Be,e₂];exact wm
  have O:n=a*m^4+b*m^2+c:=by
   dsimp only[n,W]
   rw[uuk]
   simp only[a,b,c,m,map_add,map_mul,map_pow]
  have U:H=a*V^4+b*V^2+n:=by
   rw[Ve,O,u5G]
   exact we
  have a1:1<=ord x a:=by
   dsimp only[a]
   rw[ix,LD,<-eq_rootMultiplicity_map (jK).injective]
   have h:=(le_rootMultiplicity_iff D.GV).mpr (D.utB i)
   omega
  have b3:3<=ord x b:=by
   dsimp only[b]
   rw[ix,LD,<-eq_rootMultiplicity_map (jK).injective]
   have h:=(le_rootMultiplicity_iff bn).mpr (ujA.ul2 i)
   omega
  have c5:n=0\/5<=ord x n:=by
   by_cases z:W=0
   ·exact Or.inl (by dsimp only[n];rw[z,map_zero,map_zero])
   have t:2*D.k i-1<=W.rootMultiplicity (BinaryIRSProfile.domain i):=
    (le_rootMultiplicity_iff z).mpr (uqS i)
   right
   dsimp only[n]
   rw[ix,LD,<-eq_rootMultiplicity_map (jK).injective]
   omega
  have B4:f=0\/4<=ord x f:=by
   rw[ix]
   apply uqD (BinaryIRSProfile.domain i) (ji (r+q*(C y)^2)) 4
   have gr:=fua i wg bn p q r p2 q2 r2
   exact gr.imp (by intro z;rw[z,map_zero])
    (by intro h;rw[ord_algebraMap];exact_mod_cast h)
  have ws:(ord x a+3)/2<=ord x Q:=by
   rcases u98 x q (D.gj 2) (D.gj 1) q2 with h|h
   ·exact(qN h).elim
   ·change (ord x a+ord x b)/2<=ord x Q at h;omega
  have wd:d=0\/(ord x a+5)/2<=ord x d:=by
   have A:=hGO (D.gj 2) (D.gj 1) (D.gj 0) p q y p2 q2
   rw[<-uuk D y] at A
   change (p+q*C y)^2=(D.gj 2*W).derivative at A
   obtain wp|wv:=c5
   ·have wf:W=0:=by
     by_contra wc
     exact((_root_.map_ne_zero ext).mpr (nz _ wc)) wp
    rw[wf,mul_zero,derivative_zero] at A
    have wq:p+q*C y=0:=by
     by_contra wc
     exact pow_ne_zero 2 wc A
    exact Or.inl (by dsimp only[d];rw[wq,map_zero,map_zero])
   ·rcases u98 x (p+q*C y) (D.gj 2) W A with h|h
    ·exact Or.inl h
    ·right;change (ord x a+ord x n)/2<=ord x d at h;omega
  have ka:(ord x a+3)/2+2<=ord x k:=by
   have F:d^2=0\/(ord x a+3)/2+4<=ord x (d^2):=by
    rcases wd with h|h
    ·exact Or.inl (by rw[h,zero_pow (by decide)])
    ·by_cases pz:d=0
     ·exact Or.inl (by rw[pz,zero_pow (by decide)])
     ·right;rw[tI x pz];omega
   have wa:Q*f=0\/(ord x a+3)/2+4<=ord x (Q*f):=by
    obtain h|h:=B4
    ·exact Or.inl (by rw[h,mul_zero])
    ·by_cases bz:f=0
     ·exact Or.inl (by rw[bz,mul_zero])
     ·right;rw[sC x qN bz];omega
   have wb:=uhn x (s ▸ mul_ne_zero (pow_ne_zero _ mN) kN) F wa
   rw[min_self,<-s,sC x (pow_ne_zero _ mN) kN,tI x mN,me] at wb
   omega
  have k4:4<=ord x k:=by omega
  have km:V≠0->ord x V<=0->5-ord x V<=ord x k:=by
   intro Vn _
   let N:=BinaryIRSProfile.domain i
   let V0:=Ec S+ji (C y)
   have G:V0≠0:=fun z=>Vn (by dsimp only[V];rw[show Ec S+ji (C y)=V0 from rfl,z,map_zero])
   obtain⟨ap,mq,br⟩:=hB5 S i wg bn p q r qn p2 q2 r2 G
   have g (u:E)(un:u≠0):ord x (ext u)=ord N u:=by
    rw[ix,aWQ jK N u un]
   have wo:d=0\/7<=2*ord x d+ord x V:=by
    rcases ap with z|l
    ·exact Or.inl (by dsimp only[d];rw[z,map_zero])
    by_cases z:ji (p+q*C y)=0
    ·exact Or.inl (by dsimp only[d];rw[z,map_zero])
    exact Or.inr (by dsimp only[d,V];rw[g _ z,g V0 G];exact l)
   have wu:5<=2*ord x Q+ord x V:=by
    dsimp only[Q,V]
    rw[g _ (nz _ qn),g V0 G]
    exact mq
   have wn:f=0\/9<=2*ord x f+ord x V:=by
    rcases br with z|l
    ·exact Or.inl (by dsimp only[f];rw[z,map_zero])
    by_cases z:ji (r+q*(C y)^2)=0
    ·exact Or.inl (by dsimp only[f];rw[z,map_zero])
    exact Or.inr (by dsimp only[f,V];rw[g _ z,g V0 G];exact l)
   have F:d^2=0\/7-ord x V<=ord x (d^2):=by
    obtain h|h:=wo
    ·exact Or.inl (by rw[h,zero_pow (by decide)])
    ·by_cases pz:d=0
     ·exact Or.inl (by rw[pz,zero_pow (by decide)])
     ·right;rw[tI x pz];omega
   have wa:Q*f=0\/7-ord x V<=ord x (Q*f):=by
    obtain h|h:=wn
    ·exact Or.inl (by rw[h,mul_zero])
    ·by_cases bz:f=0
     ·exact Or.inl (by rw[bz,mul_zero])
     ·right;rw[sC x qN bz];omega
   have wb:=uhn x (s ▸ mul_ne_zero (pow_ne_zero _ mN) kN) F wa
   rw[min_self,<-s,sC x (pow_ne_zero _ mN) kN,tI x mN,me] at wb
   omega
  have wt:=lSI (a:=a) (b:=b) (c:=n) (V:=V) (H:=H) (M:=M)
   (R:=w) (T:=o) (k:=k) x aN mN tN md wk eq U a1 b3 c5 me k4 km ka
  dsimp only[k,o] at wt
  dsimp only
  rw[wj,lo]
  omega
 ·have wi:uk3 D x=0:=by unfold uk3;simp[h3]
  have h:=l4E S p0 bn p q r qn p2 q2 r2 R T Tn norm cap x
  dsimp only at h ⊢
  rw[wi]
  omega

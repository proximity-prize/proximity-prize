import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceGeneralTPoleLocal6407
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ubY.Mt
open ucP ucB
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
attribute [local irreducible] LY
private theorem nz (p:K[X]) (pn:p≠0):KT p≠0:=
 fun z=>pn ((IsFractionRing.injective K[X] E) (by simpa [KT] using z))
private theorem Mn:KT LY≠0:=nz _ (fun z=>by
 have h:=udu
 rw[z,natDegree_zero] at h
 omega)
theorem uuk (D:Mt) (y:K):
  D.f1.eval (C y)=D.gj 2*(C y)^4+D.gj 1*(C y)^2+D.gj 0:=by
 rw[D.umE,Fin.sum_univ_three]
 simp[eval_add,eval_mul,eval_C,eval_pow,eval_X]
 ring
theorem u5G {F:Type*} [Field F] [CharP F 2] (a b c v y:F):
  a*(v+y)^4+b*(v+y)^2+(a*y^4+b*y^2+c)=a*v^4+b*v^2+c:=by
 have mX:(v+y)^4=v^4+y^4:=by
  rw[show (4:ℕ)=2*2 by decide,pow_mul,add_pow_char _ _ 2,add_pow_char _ _ 2,<-pow_mul,<-pow_mul]
 rw[mX,add_pow_char _ _ 2]
 linear_combination (a*y^4+b*y^2)*CharTwo.two_eq_zero (R:=F)
theorem Jpl {D:Mt} (S:Ra D)
  (p0:S.P0≠0) (bn:D.gj 1≠0) (p q r:K[X]) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (R T:E) (Tn:T≠0) (norm:(D.f1.map KT).eval (iV S)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4)
  (Kw:∀ i,D.k i<=3) (x:L):
  let a:=ext (KT (D.gj 2))
  let j:=ext (ukS S p q)
  let k:=ext (udG p q r)
  let u:=ext (ud5 S q r)
  let low:=oM D x
  (-4*low<=ord x k+max 0 (-ord x j)+ord x u/\
   2*max 0 (-ord x (ext T))<=2*ord x k+ord x a+6*low):=by
 let a:=ext (KT (D.gj 2))
 let b:=ext (KT (D.gj 1))
 let c:=ext (KT (D.gj 0))
 let v:=ext (iV S)
 let P:=ext (KT p)
 let Q:=ext (KT q)
 let B:=ext (KT r)
 let M:=ext (KT LY)
 let H:=ext ((D.f1.map KT).eval (iV S))
 let k:=ext (udG p q r)
 let J:=ext (ukS S p q)
 let U:=ext (ud5 S q r)
 let AIv:=ext R
 let tP:=ext T
 let low:=oM D x
 have aN:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.ucc)
 have qN:Q≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn)
 have mN:M≠0:=(_root_.map_ne_zero ext).mpr Mn
 have kN:k≠0:=(_root_.map_ne_zero ext).mpr (ukF S p q r p2 q2 r2)
 have uN:U≠0:=(_root_.map_ne_zero ext).mpr (ukT S p0 q r q2 r2)
 have tN:tP≠0:=(_root_.map_ne_zero ext).mpr Tn
 have D3u:Ou M=ext (KT (C (LY.coeff 1))):=by
  dsimp only[M]
  rw[uh8,ufU,ue4.1]
 have md:Ou M≠0:=D3u.symm ▸
  (_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr ue4.2.1))
 have unit:ord x (Ou M)=0:=by rw[D3u,uiZ]
 have eq:H/a=M^3*AIv^4+M^4*tP^4:=by
  simpa only [H,a,M,AIv,tP,map_div₀,map_add,map_mul,map_pow] using congrArg ext norm
 have form:H=a*v^4+b*v^2+c:=by
  have e:=(unF S).1
  have Q:(D.f1.map KT).eval (iV S)=
    KT (D.gj 2)*(iV S)^4+KT (D.gj 1)*(iV S)^2+
    KT (D.gj 0):=by
   rw[e]
   simp only[Uu,eval_add,eval_mul,eval_pow,eval_X,eval_C]
  simpa only [H,a,b,c,v,map_add,map_mul,map_pow] using congrArg ext Q
 have line:M*J=Q*v+P:=by
  have h:KT LY*ukS S p q=KT q*iV S+KT p:=by
   unfold ukS
   rw[mul_comm (KT LY),div_mul_cancel₀ _ Mn]
  simpa only [M,J,Q,P,v,map_mul,map_add] using congrArg ext h
 have det:M^2*k=P^2+Q*B:=by
  have h:(KT LY)^2*udG p q r=(KT p)^2+KT q*KT r:=by
   unfold udG
   rw[mul_comm ((KT LY)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only [M,k,P,Q,B,map_mul,map_pow,map_add] using congrArg ext h
 have quot:M^2*U=B+Q*v^2:=by
  have h:(KT LY)^2*ud5 S q r=KT r+KT q*(iV S)^2:=by
   unfold ud5
   rw[mul_comm ((KT LY)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only [M,U,B,Q,v,map_mul,map_pow,map_add] using congrArg ext h
 have a0:0<=ord x a:=by dsimp only[a];rw[ucj];positivity
 have b0:0<=ord x b:=by dsimp only[b];rw[ucj];positivity
 have c0:0<=ord x c:=by dsimp only[c];rw[ucj];positivity
 have P0:0<=ord x P:=by dsimp only[P];rw[ucj];positivity
 have Q0:0<=ord x Q:=by dsimp only[Q];rw[ucj];positivity
 have B0:0<=ord x B:=by dsimp only[B];rw[ucj];positivity
 have Pv:0<=ord x (P^2*v):=umt S 2 0 p p2 x
 have Qv:0<=ord x (Q^2*v):=umt S 2 1 q q2 x
 have Bv:0<=ord x (B^2*v):=umt S 1 0 r r2 x
 have Dnz:max 0 (-ord x v)-2*ord x M<=ord x k:=
  GBE (p:=P) (q:=Q) (r:=B) (M:=M) (v:=v) (k:=k)
   x qN mN kN det P0 Q0 B0 Pv Qv Bv
 change -4*low<=ord x k+max 0 (-ord x J)+ord x U/\
  2*max 0 (-ord x tP)<=2*ord x k+ord x a+6*low
 have off (e:ℤ) (e01:e=0\/e=1) (me:ord x M=e) (el:low=e):
   -4*low<=ord x k+max 0 (-ord x J)+ord x U/\
   2*max 0 (-ord x tP)<=2*ord x k+ord x a+6*low:=by
  simpa only [el] using SHE (a:=a) (b:=b) (c:=c)
   (p:=P) (q:=Q) (r:=B) (v:=v) (H:=H) (M:=M) (J:=J) (k:=k) (U:=U) (R:=AIv) (T:=tP)
   x aN qN mN tN uN md unit eq form line quot a0 b0 c0 P0 Q0 B0 e e01 me Dnz
 by_cases site:∃ i:I,x=jK (BinaryIRSProfile.domain i)
 .obtain ⟨i,ix⟩:=site
  have me:ord x M=1:=ulo x ⟨i,ix⟩
  by_cases hi:2<=D.k i
  .have lo:low=0:=by
    unfold low oM
    apply if_neg
    intro hx
    obtain ⟨j,h,e⟩:=Finset.mem_map.mp hx
    change jK (BinaryIRSProfile.domain j)=x at e
    have ij:=BinaryIRSProfile.domain.injective ((jK).injective (e.trans ix))
    have KG:=(Finset.mem_filter.mp h).2
    rw[ij] at KG
    omega
   let y:=D.y i
   let Ws:=ext (KT (C y))
   let V:=ext (iV S+KT (C y))
   let lN:=ext (KT (p+q*C y))
   let APc:=ext (KT (r+q*(C y)^2))
   let cy:=D.f1.eval (C y)
   let XP:=ext (KT cy)
   have Ve:V=v+Ws:=by simp only[V,v,Ws,map_add]
   have Pe:lN=P+Q*Ws:=by simp only[lN,P,Q,Ws,map_add,map_mul]
   have Be:APc=B+Q*Ws^2:=by simp only[APc,B,Q,Ws,map_add,map_mul,map_pow]
   obtain ⟨AdM,Af5,BgM⟩:=uuy Q P B v Ws
   have DQZ:M*J=Q*V+lN:=by rw[Ve,Pe,AdM];exact line
   have CIw:M^2*k=lN^2+Q*APc:=by rw[Pe,Be,Af5];exact det
   have IyR:M^2*U=APc+Q*V^2:=by rw[Be,Ve,BgM];exact quot
   have P1:lN=0\/1<=ord x lN:=by
    rw[ix]
    apply uqD _ _ 1
    have d:=(G3L i hi p q r p2 q2 r2).1
    exact d.imp (by intro z;rw[z,map_zero]) (by intro z;rw[AKm];exact_mod_cast z)
   obtain ⟨B2,UT⟩:=G3X S p q r qn bn p2 q2 r2 i hi (Kw i) x ix
   obtain ⟨k0,km⟩:=My2 (p:=lN) (q:=Q) (r:=APc) (V:=V) (M:=M)
    (k:=k) x qN mN kN CIw me Q0 P1 B2 UT
   have K5:XP=a*Ws^4+b*Ws^2+c:=by
    dsimp only[XP,cy]
    rw[uuk]
    simp only[a,b,c,Ws,map_add,map_mul,map_pow]
   have A3S:H=a*V^4+b*V^2+XP:=by
    rw[Ve,K5,u5G]
    exact form
   have b1:1<=ord x b:=by
    dsimp only[b]
    rw[ix,ucj,<-eq_rootMultiplicity_map (jK).injective]
    have d:=(rootMultiplicity_pos bn).mpr (upT i hi)
    omega
   have c3:XP=0\/3<=ord x XP:=by
    by_cases z:cy=0
    .exact Or.inl (by dsimp only[XP];rw[z,map_zero,map_zero])
    have t:2*D.k i-1<=cy.rootMultiplicity (BinaryIRSProfile.domain i):=
     (le_rootMultiplicity_iff z).mpr (uqS i)
    right
    dsimp only[XP]
    rw[ix,ucj,<-eq_rootMultiplicity_map (jK).injective]
    omega
   rw[lo,mul_zero,mul_zero,add_zero]
   refine ⟨SHF (p:=lN) (q:=Q) (r:=APc) (V:=V) (M:=M)
    (J:=J) (k:=k) (U:=U) x qN mN uN DQZ IyR me Q0 B2 k0 ?_,?_⟩
   .intro n o
    exact ⟨(UT n o).1,km n o⟩
   .exact SG9 (a:=a) (b:=b) (c:=XP) (V:=V) (H:=H) (M:=M)
     (R:=AIv) (T:=tP) (k:=k) x aN mN tN md unit eq A3S a0 b1 c3 me k0 km
  .have lo:low=1:=by
    unfold low oM
    apply if_pos
    exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,ix.symm⟩
   exact off 1 (Or.inr rfl) me lo
 .have me:=usX x site
  have lo:low=0:=by
   unfold low oM
   apply if_neg
   intro h
   obtain ⟨i,_,eq⟩:=Finset.mem_map.mp h
   exact site ⟨i,eq.symm⟩
  exact off 0 (Or.inl rfl) me lo
private theorem LR (x:L) (u:L[X]) (un:u.derivative≠0):
  2*(u.rootMultiplicity x/2)<=u.derivative.rootMultiplicity x:=by
 set d:=u.rootMultiplicity x
 obtain ⟨f,hf⟩:=pow_rootMultiplicity_dvd u x
 have Hrx:u.derivative=(C (d:L)*(Polynomial.X-C x) ^ (d-1))*f+(Polynomial.X-C x) ^ d*f.derivative:=by
  rw[hf,derivative_mul,derivative_pow,derivative_sub,derivative_X,derivative_C,sub_zero,mul_one]
 have AuL:(Polynomial.X-C x) ^ (2*(d/2))∣u.derivative:=by
  rw[Hrx]
  rcases Nat.even_or_odd d with ⟨s,hs⟩ | ⟨s,hs⟩
  .have h2:(d:L)=0:=by
    rw[hs,Nat.cast_add,CharTwo.add_self_eq_zero]
   rw[h2,map_zero,zero_mul,zero_mul,zero_add]
   have hds:2*(d/2)=d:=by omega
   rw[hds]
   exact dvd_mul_right _ _
  .have hds:2*(d/2)=d-1:=by omega
   rw[hds]
   refine dvd_add ?_ ?_
   .exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
   .have hle:d-1<=d:=by omega
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ hle) _
 exact (le_rootMultiplicity_iff un).mpr AuL
private theorem K4 (x:L) (z u w:K[X]) (sq:z ^ 2=(u*w).derivative):
  ext (KT z)=0 \/
   (ord x (ext (KT u))+ord x (ext (KT w)))/2<=ord x (ext (KT z)):=by
 by_cases zn:z=0
 .exact Or.inl (by rw[zn,map_zero,map_zero])
 right
 have L5:(u*w).derivative≠0:=fun h=>pow_ne_zero 2 zn (sq.trans h)
 have K9:u*w≠0:=fun h=>L5 (by rw[h,derivative_zero])
 have Lg:u≠0:=left_ne_zero_of_mul K9
 have Ln:w≠0:=right_ne_zero_of_mul K9
 have L9:u.map jK≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr Lg
 have LC:w.map jK≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr Ln
 have L6:((u*w).map jK).derivative≠0:=by
  rw[derivative_map]
  exact (Polynomial.map_ne_zero_iff (jK).injective).mpr L5
 have L7:(z.map jK) ^ 2=((u*w).map jK).derivative:=by
  rw[<-Polynomial.map_pow,sq,<-derivative_map]
 have hrm:=LR x ((u*w).map jK) L6
 rw[<-L7,pow_two,rootMultiplicity_mul (mul_ne_zero ((Polynomial.map_ne_zero_iff (jK).injective).mpr zn)
  ((Polynomial.map_ne_zero_iff (jK).injective).mpr zn)),Polynomial.map_mul,
  rootMultiplicity_mul (mul_ne_zero L9 LC)] at hrm
 rw[ucj,ucj,ucj]
 omega
private theorem Kj (a b c p q:K[X]) (y:K)
  (p2:p ^ 2=(a*c).derivative) (q2:q ^ 2=(a*b).derivative):
  (p+q*C y) ^ 2=(a*(a*(C y) ^ 4+b*(C y) ^ 2+c)).derivative:=by
 have h1:(p+q*C y) ^ 2=p ^ 2+q ^ 2*(C y) ^ 2:=by
  rw[add_pow_char _ _ 2,mul_pow]
 have hsq:((a*(C y) ^ 2) ^ 2).derivative=0:=by
  rw[pow_two,derivative_mul,mul_comm (derivative _) _,CharTwo.add_self_eq_zero]
 have h2:a*(a*(C y) ^ 4+b*(C y) ^ 2+c)=(a*(C y) ^ 2) ^ 2+a*b*(C y) ^ 2+a*c:=by ring
 have hcy:((C y:K[X]) ^ 2).derivative=0:=by
  rw[<-map_pow,derivative_C]
 rw[h1,h2,derivative_add,derivative_add,hsq,zero_add,derivative_mul,hcy,mul_zero,add_zero,p2,q2,add_comm]
theorem SRk {D:Mt} (S:Ra D)
  (p0:S.P0≠0) (bn:D.gj 1≠0) (p q r:K[X]) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (R T:E) (Tn:T≠0) (norm:(D.f1.map KT).eval (iV S)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4)
  (Kw:∀ i,D.k i<=3) (x:L):
  let k:=ext (udG p q r)
  let low:=oM D x
  max 0 (-ord x (ext T))<=ord x k+3*low:=by
 let a:=ext (KT (D.gj 2))
 let b:=ext (KT (D.gj 1))
 let c:=ext (KT (D.gj 0))
 let v:=ext (iV S)
 let P:=ext (KT p)
 let Q:=ext (KT q)
 let B:=ext (KT r)
 let M:=ext (KT LY)
 let H:=ext ((D.f1.map KT).eval (iV S))
 let k:=ext (udG p q r)
 let AIv:=ext R
 let tP:=ext T
 let low:=oM D x
 have aN:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.ucc)
 have qN:Q≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn)
 have mN:M≠0:=(_root_.map_ne_zero ext).mpr Mn
 have kN:k≠0:=(_root_.map_ne_zero ext).mpr (ukF S p q r p2 q2 r2)
 have tN:tP≠0:=(_root_.map_ne_zero ext).mpr Tn
 have D3u:Ou M=ext (KT (C (LY.coeff 1))):=by
  dsimp only[M]
  rw[uh8,ufU,ue4.1]
 have md:Ou M≠0:=D3u.symm ▸
  (_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr ue4.2.1))
 have unit:ord x (Ou M)=0:=by rw[D3u,uiZ]
 have eq:H/a=M^3*AIv^4+M^4*tP^4:=by
  simpa only [H,a,M,AIv,tP,map_div₀,map_add,map_mul,map_pow] using congrArg ext norm
 have form:H=a*v^4+b*v^2+c:=by
  have e:=(unF S).1
  have Q':(D.f1.map KT).eval (iV S)=
    KT (D.gj 2)*(iV S)^4+KT (D.gj 1)*(iV S)^2+
    KT (D.gj 0):=by
   rw[e]
   simp only[Uu,eval_add,eval_mul,eval_pow,eval_X,eval_C]
  simpa only [H,a,b,c,v,map_add,map_mul,map_pow] using congrArg ext Q'
 have det:M^2*k=P^2+Q*B:=by
  have h:(KT LY)^2*udG p q r=(KT p)^2+KT q*KT r:=by
   unfold udG
   rw[mul_comm ((KT LY)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only [M,k,P,Q,B,map_mul,map_pow,map_add] using congrArg ext h
 have a0:0<=ord x a:=by dsimp only[a];rw[ucj];positivity
 have b0:0<=ord x b:=by dsimp only[b];rw[ucj];positivity
 have c0:0<=ord x c:=by dsimp only[c];rw[ucj];positivity
 have P0:0<=ord x P:=by dsimp only[P];rw[ucj];positivity
 have Q0:0<=ord x Q:=by dsimp only[Q];rw[ucj];positivity
 have B0:0<=ord x B:=by dsimp only[B];rw[ucj];positivity
 have Pv:0<=ord x (P^2*v):=umt S 2 0 p p2 x
 have Qv:0<=ord x (Q^2*v):=umt S 2 1 q q2 x
 have Bv:0<=ord x (B^2*v):=umt S 1 0 r r2 x
 have Dnz:max 0 (-ord x v)-2*ord x M<=ord x k:=
  GBE (p:=P) (q:=Q) (r:=B) (M:=M) (v:=v) (k:=k)
   x qN mN kN det P0 Q0 B0 Pv Qv Bv
 have pA:P=0\/ord x a/2<=ord x P:=by
  rcases K4 x p (D.gj 2) (D.gj 0) p2 with h | h
  .exact Or.inl h
  .right;change (ord x a+ord x c)/2<=ord x P at h;omega
 have qA:Q=0\/ord x a/2<=ord x Q:=by
  rcases K4 x q (D.gj 2) (D.gj 1) q2 with h | h
  .exact Or.inl h
  .right;change (ord x a+ord x b)/2<=ord x Q at h;omega
 have kA_off (e:ℤ) (me:ord x M=e):ord x a/2-2*e<=ord x k:=by
  have hP2:P ^ 2=0\/ord x a/2<=ord x (P ^ 2):=by
   rcases pA with h | h
   .exact Or.inl (by rw[h,zero_pow (by decide)])
   .by_cases pz:P=0
    .exact Or.inl (by rw[pz,zero_pow (by decide)])
    .right;rw[Vj x pz];omega
  have K2:Q*B=0\/ord x a/2<=ord x (Q*B):=by
   rcases qA with h | h
   .exact Or.inl (by rw[h,zero_mul])
   .by_cases bz:B=0
    .exact Or.inl (by rw[bz,mul_zero])
    .right;rw[Tp x qN bz];omega
  have K3:=uhn x (det ▸ mul_ne_zero (pow_ne_zero _ mN) kN) hP2 K2
  rw[min_self,<-det,Tp x (pow_ne_zero _ mN) kN,Vj x mN,me] at K3
  omega
 change max 0 (-ord x tP)<=ord x k+3*low
 have off (e:ℤ) (e01:e=0\/e=1) (me:ord x M=e) (el:low=e):
   max 0 (-ord x tP)<=ord x k+3*low:=by
  rw[el]
  exact SHD (a:=a) (b:=b) (c:=c) (v:=v) (H:=H) (M:=M)
   (R:=AIv) (T:=tP) (k:=k) x aN mN tN md unit eq form a0 b0 c0 e e01 me
   (by rwa [me] at Dnz) (kA_off e me)
 by_cases site:∃ i:I,x=jK (BinaryIRSProfile.domain i)
 .obtain ⟨i,ix⟩:=site
  have me:ord x M=1:=ulo x ⟨i,ix⟩
  by_cases hi:2<=D.k i
  .have lo:low=0:=by
    unfold low oM
    apply if_neg
    intro hx
    obtain ⟨j,h,e⟩:=Finset.mem_map.mp hx
    change jK (BinaryIRSProfile.domain j)=x at e
    have ij:=BinaryIRSProfile.domain.injective ((jK).injective (e.trans ix))
    have KG:=(Finset.mem_filter.mp h).2
    rw[ij] at KG
    omega
   let y:=D.y i
   let Ws:=ext (KT (C y))
   let V:=ext (iV S+KT (C y))
   let lN:=ext (KT (p+q*C y))
   let APc:=ext (KT (r+q*(C y)^2))
   let cy:=D.f1.eval (C y)
   let XP:=ext (KT cy)
   have Ve:V=v+Ws:=by simp only[V,v,Ws,map_add]
   have Pe:lN=P+Q*Ws:=by simp only[lN,P,Q,Ws,map_add,map_mul]
   have Be:APc=B+Q*Ws^2:=by simp only[APc,B,Q,Ws,map_add,map_mul,map_pow]
   obtain ⟨_,Af5,_⟩:=uuy Q P B v Ws
   have CIw:M^2*k=lN^2+Q*APc:=by rw[Pe,Be,Af5];exact det
   have P1:lN=0\/1<=ord x lN:=by
    rw[ix]
    apply uqD _ _ 1
    have d:=(G3L i hi p q r p2 q2 r2).1
    exact d.imp (by intro z;rw[z,map_zero]) (by intro z;rw[AKm];exact_mod_cast z)
   obtain ⟨B2,UT⟩:=G3X S p q r qn bn p2 q2 r2 i hi (Kw i) x ix
   obtain ⟨k0,km⟩:=My2 (p:=lN) (q:=Q) (r:=APc) (V:=V) (M:=M)
    (k:=k) x qN mN kN CIw me Q0 P1 B2 UT
   have K5:XP=a*Ws^4+b*Ws^2+c:=by
    dsimp only[XP,cy]
    rw[uuk]
    simp only[a,b,c,Ws,map_add,map_mul,map_pow]
   have A3S:H=a*V^4+b*V^2+XP:=by
    rw[Ve,K5,u5G]
    exact form
   have b1:1<=ord x b:=by
    dsimp only[b]
    rw[ix,ucj,<-eq_rootMultiplicity_map (jK).injective]
    have d:=(rootMultiplicity_pos bn).mpr (upT i hi)
    omega
   have c3:XP=0\/3<=ord x XP:=by
    by_cases z:cy=0
    .exact Or.inl (by dsimp only[XP];rw[z,map_zero,map_zero])
    have t:2*D.k i-1<=cy.rootMultiplicity (BinaryIRSProfile.domain i):=
     (le_rootMultiplicity_iff z).mpr (uqS i)
    right
    dsimp only[XP]
    rw[ix,ucj,<-eq_rootMultiplicity_map (jK).injective]
    omega
   have LI:(ord x a+1)/2<=ord x Q:=by
    rcases K4 x q (D.gj 2) (D.gj 1) q2 with h | h
    .exact (qN h).elim
    .change (ord x a+ord x b)/2<=ord x Q at h;omega
   have K7:lN=0\/(ord x a+3)/2<=ord x lN:=by
    have hsq:=Kj (D.gj 2) (D.gj 1) (D.gj 0) p q y p2 q2
    rw[<-uuk D y] at hsq
    change (p+q*C y) ^ 2=(D.gj 2*cy).derivative at hsq
    rcases c3 with hc0 | hc3
    .have K8:cy=0:=by
      by_contra UA
      exact ((_root_.map_ne_zero ext).mpr (nz _ UA)) hc0
     rw[K8,mul_zero,derivative_zero] at hsq
     have hp0:p+q*C y=0:=by
      by_contra UA
      exact pow_ne_zero 2 UA hsq
     exact Or.inl (by dsimp only[lN];rw[hp0,map_zero,map_zero])
    .rcases K4 x (p+q*C y) (D.gj 2) cy hsq with h | h
     .exact Or.inl h
     .right;change (ord x a+ord x XP)/2<=ord x lN at h;omega
   have L8:(ord x a+1)/2<=ord x k:=by
    have hP2:lN ^ 2=0\/(ord x a+1)/2+2<=ord x (lN ^ 2):=by
     rcases K7 with h | h
     .exact Or.inl (by rw[h,zero_pow (by decide)])
     .by_cases pz:lN=0
      .exact Or.inl (by rw[pz,zero_pow (by decide)])
      .right;rw[Vj x pz];omega
    have K2:Q*APc=0\/(ord x a+1)/2+2<=ord x (Q*APc):=by
     have B2':APc=0\/2<=ord x APc:=B2
     rcases B2' with h | h
     .exact Or.inl (by rw[h,mul_zero])
     .by_cases bz:APc=0
      .exact Or.inl (by rw[bz,mul_zero])
      .right;rw[Tp x qN bz];omega
    have K3:=uhn x (CIw ▸ mul_ne_zero (pow_ne_zero _ mN) kN) hP2 K2
    rw[min_self,<-CIw,Tp x (pow_ne_zero _ mN) kN,Vj x mN,me] at K3
    omega
   rw[lo,mul_zero,add_zero]
   exact SHA (a:=a) (b:=b) (c:=XP) (V:=V) (H:=H) (M:=M)
    (R:=AIv) (T:=tP) (k:=k) x aN mN tN md unit eq A3S a0 b1 c3 me k0 km L8
  .have lo:low=1:=by
    unfold low oM
    apply if_pos
    exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,ix.symm⟩
   exact off 1 (Or.inr rfl) me lo
 .have me:=usX x site
  have lo:low=0:=by
   unfold low oM
   apply if_neg
   intro h
   obtain ⟨i,_,eq⟩:=Finset.mem_map.mp h
   exact site ⟨i,eq.symm⟩
  exact off 0 (Or.inl rfl) me lo
theorem Jhu {D:Mt} (S:Ra D)
  (p0:S.P0≠0) (p q r:K[X]) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (x:L)
  (DgN:oM D x=1)
  (Moz:ord x (ext (ukS S p q))<0):
  let j:=ext (ukS S p q)
  let k:=ext (udG p q r)
  let u:=ext (ud5 S q r)
  (-3:ℤ)<=ord x k+(-ord x j)+ord x u:=by
 let v:=ext (iV S)
 let P:=ext (KT p)
 let Q:=ext (KT q)
 let B:=ext (KT r)
 let M:=ext (KT LY)
 let k:=ext (udG p q r)
 let J:=ext (ukS S p q)
 let U:=ext (ud5 S q r)
 have qN:Q≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn)
 have mN:M≠0:=(_root_.map_ne_zero ext).mpr Mn
 have kN:k≠0:=(_root_.map_ne_zero ext).mpr (ukF S p q r p2 q2 r2)
 have uN:U≠0:=(_root_.map_ne_zero ext).mpr (ukT S p0 q r q2 r2)
 have Gcj:x∈uxJ D:=by
  by_contra h
  unfold oM at DgN
  rw[if_neg h] at DgN
  omega
 obtain ⟨i,_,ix'⟩:=Finset.mem_map.mp Gcj
 have me:ord x M=1:=ulo x ⟨i,ix'.symm⟩
 have line:M*J=Q*v+P:=by
  have h:KT LY*ukS S p q=KT q*iV S+KT p:=by
   unfold ukS
   rw[mul_comm (KT LY),div_mul_cancel₀ _ Mn]
  simpa only [M,J,Q,P,v,map_mul,map_add] using congrArg ext h
 have det:M^2*k=P^2+Q*B:=by
  have h:(KT LY)^2*udG p q r=(KT p)^2+KT q*KT r:=by
   unfold udG
   rw[mul_comm ((KT LY)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only [M,k,P,Q,B,map_mul,map_pow,map_add] using congrArg ext h
 have quot:M^2*U=B+Q*v^2:=by
  have h:(KT LY)^2*ud5 S q r=KT r+KT q*(iV S)^2:=by
   unfold ud5
   rw[mul_comm ((KT LY)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only [M,U,B,Q,v,map_mul,map_pow,map_add] using congrArg ext h
 have P0:0<=ord x P:=by dsimp only[P];rw[ucj];positivity
 have Q0:0<=ord x Q:=by dsimp only[Q];rw[ucj];positivity
 have B0:0<=ord x B:=by dsimp only[B];rw[ucj];positivity
 have Pv:0<=ord x (P^2*v):=umt S 2 0 p p2 x
 have Qv:0<=ord x (Q^2*v):=umt S 2 1 q q2 x
 have Bv:0<=ord x (B^2*v):=umt S 1 0 r r2 x
 have Dnz:max 0 (-ord x v)-2<=ord x k:=by
  have h:=GBE (p:=P) (q:=Q) (r:=B) (M:=M) (v:=v) (k:=k)
   x qN mN kN det P0 Q0 B0 Pv Qv Bv
  rw[me] at h
  omega
 exact SHH x qN mN uN line quot me P0 Q0 B0 Dnz Moz
noncomputable def uqV (D:Mt):Finset L:=
 ((Finset.univ:Finset I).filter fun i=>D.k i=3).map
  ⟨fun i=>jK (BinaryIRSProfile.domain i),fun _ _ h=>
   BinaryIRSProfile.domain.injective ((jK).injective h)⟩
noncomputable def uk3 (D:Mt) (x:L):ℤ:=
 if x∈uqV D then 1 else 0
theorem S2g (D:Mt) (Kw:∀ i,D.k i<=3):(uqV D).card=D.n3:=by
 unfold uqV Mt.n3
 rw[Finset.card_map]
 exact congrArg Finset.card (by
  ext i
  simp only[Finset.mem_filter,Finset.mem_univ,true_and]
  have h:=Kw i
  omega)
theorem u8w (D:Mt) (Kw:∀ i,D.k i<=3)
  (S:Finset L) (h:uqV D⊆S):
  (∑ x∈S,uk3 D x)=(D.n3:ℤ):=by
 unfold uk3
 rw[<-Finset.sum_filter]
 simp only[Finset.sum_const,nsmul_eq_mul,mul_one]
 have eq:S.filter (·∈uqV D)=uqV D:=by
  ext x
  simp only[Finset.mem_filter,and_iff_right_iff_imp]
  exact fun hx=>h hx
 rw[eq,S2g D Kw]
theorem u7t {D:Mt} (S:Ra D)
  (p0:S.P0≠0) (bn:D.gj 1≠0) (p q r:K[X]) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (R T:E) (Tn:T≠0) (norm:(D.f1.map KT).eval (iV S)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4)
  (Kw:∀ i,D.k i<=3) (x:L):
  let k:=ext (udG p q r)
  let low:=oM D x
  max 0 (-ord x (ext T))+4*uk3 D x<=ord x k+3*low:=by
 by_cases h3:x∈uqV D
 .obtain ⟨i,hi3,ix'⟩:=Finset.mem_map.mp h3
  have hk3:D.k i=3:=(Finset.mem_filter.mp hi3).2
  have ix:x=jK (BinaryIRSProfile.domain i):=ix'.symm
  have LP:uk3 D x=1:=by unfold uk3;simp[h3]
  have lo:oM D x=0:=by
   unfold oM
   have hnot:x∉uxJ D:=by
    intro hx
    obtain ⟨j,h,e⟩:=Finset.mem_map.mp hx
    change jK (BinaryIRSProfile.domain j)=x at e
    have ij:=BinaryIRSProfile.domain.injective ((jK).injective (e.trans ix))
    have KG:=(Finset.mem_filter.mp h).2
    rw[ij] at KG
    omega
   simp[hnot]
  let a:=ext (KT (D.gj 2))
  let b:=ext (KT (D.gj 1))
  let c:=ext (KT (D.gj 0))
  let v:=ext (iV S)
  let P:=ext (KT p)
  let Q:=ext (KT q)
  let B:=ext (KT r)
  let M:=ext (KT LY)
  let H:=ext ((D.f1.map KT).eval (iV S))
  let k:=ext (udG p q r)
  let AIv:=ext R
  let tP:=ext T
  have aN:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.ucc)
  have qN:Q≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn)
  have mN:M≠0:=(_root_.map_ne_zero ext).mpr Mn
  have kN:k≠0:=(_root_.map_ne_zero ext).mpr (ukF S p q r p2 q2 r2)
  have tN:tP≠0:=(_root_.map_ne_zero ext).mpr Tn
  have D3u:Ou M=ext (KT (C (LY.coeff 1))):=by
   dsimp only[M]
   rw[uh8,ufU,ue4.1]
  have md:Ou M≠0:=D3u.symm ▸
   (_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr ue4.2.1))
  have unit:ord x (Ou M)=0:=by rw[D3u,uiZ]
  have eq:H/a=M^3*AIv^4+M^4*tP^4:=by
   simpa only [H,a,M,AIv,tP,map_div₀,map_add,map_mul,map_pow] using congrArg ext norm
  have form:H=a*v^4+b*v^2+c:=by
   have e:=(unF S).1
   have Q':(D.f1.map KT).eval (iV S)=
     KT (D.gj 2)*(iV S)^4+KT (D.gj 1)*(iV S)^2+
     KT (D.gj 0):=by
    rw[e]
    simp only[Uu,eval_add,eval_mul,eval_pow,eval_X,eval_C]
   simpa only [H,a,b,c,v,map_add,map_mul,map_pow] using congrArg ext Q'
  have det:M^2*k=P^2+Q*B:=by
   have h:(KT LY)^2*udG p q r=(KT p)^2+KT q*KT r:=by
    unfold udG
    rw[mul_comm ((KT LY)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
   simpa only [M,k,P,Q,B,map_mul,map_pow,map_add] using congrArg ext h
  have me:ord x M=1:=ulo x ⟨i,ix⟩
  let y:=D.y i
  let Ws:=ext (KT (C y))
  let V:=ext (iV S+KT (C y))
  let lN:=ext (KT (p+q*C y))
  let APc:=ext (KT (r+q*(C y)^2))
  let cy:=D.f1.eval (C y)
  let XP:=ext (KT cy)
  have Ve:V=v+Ws:=by simp only[V,v,Ws,map_add]
  have Pe:lN=P+Q*Ws:=by simp only[lN,P,Q,Ws,map_add,map_mul]
  have Be:APc=B+Q*Ws^2:=by simp only[APc,B,Q,Ws,map_add,map_mul,map_pow]
  obtain ⟨_,Af5,_⟩:=uuy Q P B v Ws
  have CIw:M^2*k=lN^2+Q*APc:=by rw[Pe,Be,Af5];exact det
  have K5:XP=a*Ws^4+b*Ws^2+c:=by
   dsimp only[XP,cy]
   rw[uuk]
   simp only[a,b,c,Ws,map_add,map_mul,map_pow]
  have A3S:H=a*V^4+b*V^2+XP:=by
   rw[Ve,K5,u5G]
   exact form
  have a1:1<=ord x a:=by
   dsimp only[a]
   rw[ix,ucj,<-eq_rootMultiplicity_map (jK).injective]
   have h:=(le_rootMultiplicity_iff D.ucc).mpr (D.utB i)
   omega
  have b3:3<=ord x b:=by
   dsimp only[b]
   rw[ix,ucj,<-eq_rootMultiplicity_map (jK).injective]
   have h:=(le_rootMultiplicity_iff bn).mpr (ujA.ul2 i)
   omega
  have c5:XP=0\/5<=ord x XP:=by
   by_cases z:cy=0
   .exact Or.inl (by dsimp only[XP];rw[z,map_zero,map_zero])
   have t:2*D.k i-1<=cy.rootMultiplicity (BinaryIRSProfile.domain i):=
    (le_rootMultiplicity_iff z).mpr (uqS i)
   right
   dsimp only[XP]
   rw[ix,ucj,<-eq_rootMultiplicity_map (jK).injective]
   omega
  have B4:APc=0\/4<=ord x APc:=by
   rw[ix]
   apply uqD (BinaryIRSProfile.domain i) (KT (r+q*(C y)^2)) 4
   have gr:=Jpm i hk3 bn p q r p2 q2 r2
   exact gr.imp (by intro z;rw[z,map_zero])
    (by intro h;rw[AKm];exact_mod_cast h)
  have LI:(ord x a+3)/2<=ord x Q:=by
   rcases K4 x q (D.gj 2) (D.gj 1) q2 with h|h
   .exact (qN h).elim
   .change (ord x a+ord x b)/2<=ord x Q at h;omega
  have K7:lN=0\/(ord x a+5)/2<=ord x lN:=by
   have hsq:=Kj (D.gj 2) (D.gj 1) (D.gj 0) p q y p2 q2
   rw[<-uuk D y] at hsq
   change (p+q*C y)^2=(D.gj 2*cy).derivative at hsq
   obtain hc0|hc5:=c5
   .have K8:cy=0:=by
     by_contra UA
     exact ((_root_.map_ne_zero ext).mpr (nz _ UA)) hc0
    rw[K8,mul_zero,derivative_zero] at hsq
    have hp0:p+q*C y=0:=by
     by_contra UA
     exact pow_ne_zero 2 UA hsq
    exact Or.inl (by dsimp only[lN];rw[hp0,map_zero,map_zero])
   .rcases K4 x (p+q*C y) (D.gj 2) cy hsq with h|h
    .exact Or.inl h
    .right;change (ord x a+ord x XP)/2<=ord x lN at h;omega
  have ka:(ord x a+3)/2+2<=ord x k:=by
   have hP2:lN^2=0\/(ord x a+3)/2+4<=ord x (lN^2):=by
    rcases K7 with h|h
    .exact Or.inl (by rw[h,zero_pow (by decide)])
    .by_cases pz:lN=0
     .exact Or.inl (by rw[pz,zero_pow (by decide)])
     .right;rw[Vj x pz];omega
   have K2:Q*APc=0\/(ord x a+3)/2+4<=ord x (Q*APc):=by
    obtain h|h:=B4
    .exact Or.inl (by rw[h,mul_zero])
    .by_cases bz:APc=0
     .exact Or.inl (by rw[bz,mul_zero])
     .right;rw[Tp x qN bz];omega
   have K3:=uhn x (CIw ▸ mul_ne_zero (pow_ne_zero _ mN) kN) hP2 K2
   rw[min_self,<-CIw,Tp x (pow_ne_zero _ mN) kN,Vj x mN,me] at K3
   omega
  have k4:4<=ord x k:=by omega
  have km:V≠0 ->ord x V<=0 ->5-ord x V<=ord x k:=by
   intro Vn _
   let AFb:=BinaryIRSProfile.domain i
   let V0:=iV S+KT (C y)
   have K6:V0≠0:=fun z=>Vn (by dsimp only[V];rw[show iV S+KT (C y)=V0 from rfl,z,map_zero])
   obtain ⟨ap,mq,br⟩:=Mr9 S i hk3 bn p q r qn p2 q2 r2 K6
   have localOrd (u:E) (un:u≠0):ord x (ext u)=ord AFb u:=by
    rw[ix,Ccf jK AFb u un]
   have Lq:lN=0\/7<=2*ord x lN+ord x V:=by
    rcases ap with z|l
    .exact Or.inl (by dsimp only[lN];rw[z,map_zero])
    by_cases z:KT (p+q*C y)=0
    .exact Or.inl (by dsimp only[lN];rw[z,map_zero])
    exact Or.inr (by dsimp only[lN,V];rw[localOrd _ z,localOrd V0 K6];exact l)
   have Zr:5<=2*ord x Q+ord x V:=by
    dsimp only[Q,V]
    rw[localOrd _ (nz _ qn),localOrd V0 K6]
    exact mq
   have Lo:APc=0\/9<=2*ord x APc+ord x V:=by
    rcases br with z|l
    .exact Or.inl (by dsimp only[APc];rw[z,map_zero])
    by_cases z:KT (r+q*(C y)^2)=0
    .exact Or.inl (by dsimp only[APc];rw[z,map_zero])
    exact Or.inr (by dsimp only[APc,V];rw[localOrd _ z,localOrd V0 K6];exact l)
   have hP2:lN^2=0\/7-ord x V<=ord x (lN^2):=by
    obtain h|h:=Lq
    .exact Or.inl (by rw[h,zero_pow (by decide)])
    .by_cases pz:lN=0
     .exact Or.inl (by rw[pz,zero_pow (by decide)])
     .right;rw[Vj x pz];omega
   have K2:Q*APc=0\/7-ord x V<=ord x (Q*APc):=by
    obtain h|h:=Lo
    .exact Or.inl (by rw[h,mul_zero])
    .by_cases bz:APc=0
     .exact Or.inl (by rw[bz,mul_zero])
     .right;rw[Tp x qN bz];omega
   have K3:=uhn x (CIw ▸ mul_ne_zero (pow_ne_zero _ mN) kN) hP2 K2
   rw[min_self,<-CIw,Tp x (pow_ne_zero _ mN) kN,Vj x mN,me] at K3
   omega
  have res:=SHB (a:=a) (b:=b) (c:=XP) (V:=V) (H:=H) (M:=M)
   (R:=AIv) (T:=tP) (k:=k) x aN mN tN md unit eq A3S a1 b3 c5 me k4 km ka
  dsimp only[k,tP] at res
  dsimp only
  rw[LP,lo]
  omega
 .have LL:uk3 D x=0:=by unfold uk3;simp[h3]
  have h:=SRk S p0 bn p q r qn p2 q2 r2 R T Tn norm Kw x
  dsimp only at h ⊢
  rw[LL]
  omega

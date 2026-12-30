import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceGeneralTPoleLocal6407
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ubY.ubN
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
attribute [local irreducible] Ndom
private lemma nz (p:K[X])(a:p≠0):planeMap p≠0 :=
 fun z=>a ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private lemma Mn:planeMap Ndom≠0:=nz _ (fun z=>by
 have h:=udu;rw[z,natDegree_zero] at h;omega)
lemma uuk (D:ubN)(y:K) :
  D.f1.eval (C y)=D.gj 2*(C y)^4+D.gj 1*(C y)^2+D.gj 0:=by
 rw[D.umE,Fin.sum_univ_three];simp[eval_add,eval_mul,eval_C,eval_pow,eval_X];ring
lemma u5G {F:Type*} [Field F] [CharP F 2](a b c v y:F) :
  a*(v+y)^4+b*(v+y)^2+(a*y^4+b*y^2+c)=a*v^4+b*v^2+c:=by
 have d:(v+y)^4=v^4+y^4:=by
  rw[show (4:ℕ)=2*2 by decide,pow_mul,add_pow_char _ _ 2,add_pow_char _ _ 2,<-pow_mul,<-pow_mul]
 rw[d,add_pow_char _ _ 2];linear_combination (a*y^4+b*y^2)*CharTwo.two_eq_zero (R:=F)
lemma uAis {D:ubN}(S:ubh D)(p0:S.P0≠0)(bn:D.gj 1≠0)(p q r:K[X])(qn:q≠0)(p2:p^2=(D.gj 2*D.gj 0).derivative)(w:q^2=(D.gj 2*D.gj 1).derivative)(r2:r^2=(D.gj 1*D.gj 0).derivative)(R T:E)(Tn:T≠0)(norm:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)(cap:∀ i,D.k i<=3)(x:L) :
  let a:=ext (planeMap (D.gj 2));let j:=ext (ukS S p q);let k:=ext (udG p q r);let u:=ext (ud5 S q r);let f:=ucY D x
  (-4*f<= ord x k+max 0 (-ord x j)+ord x u /\
   2*max 0 (-ord x (ext T))<=2*ord x k+ord x a+6*f):=by
 let a:=ext (planeMap (D.gj 2));let b:=ext (planeMap (D.gj 1));let c:=ext (planeMap (D.gj 0));let v:=ext (planeValue S);let P:=ext (planeMap p);let Q:=ext (planeMap q);let B:=ext (planeMap r);let M:=ext (planeMap Ndom);let H:=ext ((D.f1.map planeMap).eval (planeValue S));let k:=ext (udG p q r);let J:=ext (ukS S p q);let U:=ext (ud5 S q r);let R₀:=ext R;let T₀:=ext T;let f:=ucY D x;have aN:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.ucc);have qN:Q≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn);have s:M≠0:=(_root_.map_ne_zero ext).mpr Mn;have kN:k≠0:=(_root_.map_ne_zero ext).mpr (ukF S p q r p2 w r2);have uN:U≠0:=(_root_.map_ne_zero ext).mpr (ukT S p0 q r w r2);have tN:T₀≠0:=(_root_.map_ne_zero ext).mpr Tn
 have ab:rationalDerivative M=ext (planeMap (C (Ndom.coeff 1))):=by
  dsimp only[M];rw[uh8,ufU,ue4.1]
 have md:rationalDerivative M≠0:=ab.symm ▸
  (_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr ue4.2.1))
 have unit:ord x (rationalDerivative M)=0:=by rw[ab,uiZ]
 have eq:H/a=M^3*R₀^4+M^4*T₀^4:=by
  simpa only [H,a,M,R₀,T₀,map_div₀,map_add,map_mul,map_pow] using congrArg ext norm
 have ac:H=a*v^4+b*v^2+c:=by
  have e:=(unF S).1
  have Q:(D.f1.map planeMap).eval (planeValue S)=
    planeMap (D.gj 2)*(planeValue S)^4+planeMap (D.gj 1)*(planeValue S)^2+
    planeMap (D.gj 0):=by
   rw[e];simp only[quartic,eval_add,eval_mul,eval_pow,eval_X,eval_C]
  simpa only [H,a,b,c,v,map_add,map_mul,map_pow] using congrArg ext Q
 have ad:M*J=Q*v+P:=by
  have h:planeMap Ndom*ukS S p q=planeMap q*planeValue S+planeMap p:=by
   unfold ukS;rw[mul_comm (planeMap Ndom),div_mul_cancel₀ _ Mn]
  simpa only [M,J,Q,P,v,map_mul,map_add] using congrArg ext h
 have af:M^2*k=P^2+Q*B:=by
  have h:(planeMap Ndom)^2*udG p q r=(planeMap p)^2+planeMap q*planeMap r:=by
   unfold udG;rw[mul_comm ((planeMap Ndom)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only [M,k,P,Q,B,map_mul,map_pow,map_add] using congrArg ext h
 have ae:M^2*U=B+Q*v^2:=by
  have h:(planeMap Ndom)^2*ud5 S q r=planeMap r+planeMap q*(planeValue S)^2:=by
   unfold ud5;rw[mul_comm ((planeMap Ndom)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only [M,U,B,Q,v,map_mul,map_pow,map_add] using congrArg ext h
 have a0:0<= ord x a:=by dsimp only[a];rw[ucj];positivity
 have b0:0<= ord x b:=by dsimp only[b];rw[ucj];positivity
 have c0:0<= ord x c:=by dsimp only[c];rw[ucj];positivity
 have P0:0<= ord x P:=by dsimp only[P];rw[ucj];positivity
 have Q0:0<= ord x Q:=by dsimp only[Q];rw[ucj];positivity
 have B0:0<= ord x B:=by dsimp only[B];rw[ucj];positivity
 have Pv:0<= ord x (P^2*v):=umt S 2 0 p p2 x;have Qv:0<= ord x (Q^2*v):=umt S 2 1 q w x;have Bv:0<= ord x (B^2*v):=umt S 1 0 r r2 x
 have ah:max 0 (-ord x v)-2*ord x M<= ord x k :=
  uAFf (p:=P) (q:=Q) (r:=B) (M:=M) (v:=v) (k:=k)
   x qN s kN af P0 Q0 B0 Pv Qv Bv
 change -4*f<= ord x k+max 0 (-ord x J)+ord x U /\
  2*max 0 (-ord x T₀)<=2*ord x k+ord x a+6*f
 have ag (e:ℤ) (e01:e=0\/e=1) (me:ord x M=e) (el:f=e) :
   -4*f<= ord x k+max 0 (-ord x J)+ord x U /\
   2*max 0 (-ord x T₀)<=2*ord x k+ord x a+6*f:=by
  simpa only [el] using uCII (a:=a) (b:=b) (c:=c)
   (p:=P) (q:=Q) (r:=B) (v:=v) (H:=H) (M:=M) (J:=J) (k:=k) (U:=U) (R:=R₀) (T:=T₀)
   x aN qN s tN uN md unit eq ac ad ae a0 b0 c0 P0 Q0 B0 e e01 me ah
 by_cases aa:∃ i:I,x=jK (BinaryIRSProfile.domain i)
 .obtain ⟨i,ix⟩:=aa
  have me:ord x M=1:=ulo x ⟨i,ix⟩
  by_cases hi:2<= D.k i
  .have lo:f=0:=by
    unfold f ucY;apply if_neg;intro hx;obtain ⟨j,h,e⟩:=Finset.mem_map.mp hx;change jK (BinaryIRSProfile.domain j)=x at e;have ij:=BinaryIRSProfile.domain.injective ((jK).injective (e.trans ix));have an:=(Finset.mem_filter.mp h).2;rw[ij] at an;omega
   let y:=D.y i;let g:=ext (planeMap (C y));let V:=ext (planeValue S+planeMap (C y));let l:=ext (planeMap (p+q*C y));let m:=ext (planeMap (r+q*(C y)^2));let cy:=D.f1.eval (C y);let C₀:=ext (planeMap cy);have Ve:V=v+g:=by simp only[V,v,g,map_add]
   have Pe:l=P+Q*g:=by simp only[l,P,Q,g,map_add,map_mul]
   have Be:m=B+Q*g^2:=by simp only[m,B,Q,g,map_add,map_mul,map_pow]
   obtain ⟨e₁,e₂,e₃⟩:=uuy Q P B v g;have ak:M*J=Q*V+l:=by rw[Ve,Pe,e₁];exact ad
   have am:M^2*k=l^2+Q*m:=by rw[Pe,Be,e₂];exact af
   have al:M^2*U=m+Q*V^2:=by rw[Be,Ve,e₃];exact ae
   have P1:l=0\/1<= ord x l:=by
    rw[ix];apply uqD _ _ 1;have d:=(uAGg i hi p q r p2 w r2).1;exact d.imp (by intro z;rw[z,map_zero]) (by intro z;rw[ord_algebraMap];exact_mod_cast z)
   obtain ⟨B2,mixed⟩:=uAH0 S p q r qn bn p2 w r2 i hi (cap i) x ix
   obtain ⟨k0,km⟩:=uAwI (p:=l) (q:=Q) (r:=m) (V:=V) (M:=M)
    (k:=k) x qN s kN am me Q0 P1 B2 mixed
   have ai:C₀=a*g^4+b*g^2+c:=by
    dsimp only[C₀,cy];rw[uuk];simp only[a,b,c,g,map_add,map_mul,map_pow]
   have aj:H=a*V^4+b*V^2+C₀:=by
    rw[Ve,ai,u5G];exact ac
   have b1:1<= ord x b:=by
    dsimp only[b];rw[ix,ucj,<-eq_rootMultiplicity_map (jK).injective];have d:=(rootMultiplicity_pos bn).mpr (upT i hi);omega
   have c3:C₀=0\/3<= ord x C₀:=by
    by_cases z:cy=0
    .exact Or.inl (by dsimp only[C₀];rw[z,map_zero,map_zero])
    have t:2*D.k i-1<= cy.rootMultiplicity (BinaryIRSProfile.domain i) :=
     (le_rootMultiplicity_iff z).mpr (uqS i)
    right
    dsimp only[C₀];rw[ix,ucj,<-eq_rootMultiplicity_map (jK).injective];omega
   rw[lo,mul_zero,mul_zero,add_zero]
   refine ⟨uCIJ (p:=l) (q:=Q) (r:=m) (V:=V) (M:=M)
    (J:=J) (k:=k) (U:=U) x qN s uN ak al me Q0 B2 k0 ?_,?_⟩
   .intro n o
    exact ⟨(mixed n o).1,km n o⟩
   .exact uCID (a:=a) (b:=b) (c:=C₀) (V:=V) (H:=H) (M:=M)
     (R:=R₀) (T:=T₀) (k:=k) x aN s tN md unit eq aj a0 b1 c3 me k0 km
  .have lo:f=1:=by
    unfold f ucY;apply if_pos;exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,ix.symm⟩
   exact ag 1 (Or.inr rfl) me lo
 .have me:=usX x aa
  have lo:f=0:=by
   unfold f ucY;apply if_neg;intro h;obtain ⟨i,_,eq⟩:=Finset.mem_map.mp h;exact aa ⟨i,eq.symm⟩
  exact ag 0 (Or.inl rfl) me lo
private lemma uBb1 (x:L)(u:L[X])(un:u.derivative≠0) :
  2*(u.rootMultiplicity x/2)<=u.derivative.rootMultiplicity x:=by
 set d:=u.rootMultiplicity x
 obtain ⟨f,hf⟩:=pow_rootMultiplicity_dvd u x
 have b:u.derivative=(C (d:L)*(Polynomial.X-C x) ^ (d-1))*f+(Polynomial.X-C x) ^ d*f.derivative:=by
  rw[hf,derivative_mul,derivative_pow,derivative_sub,derivative_X,derivative_C,sub_zero,mul_one]
 have c:(Polynomial.X-C x) ^ (2*(d/2))∣u.derivative:=by
  rw[b];rcases Nat.even_or_odd d with ⟨s,hs⟩ | ⟨s,hs⟩
  .have h2:(d:L)=0:=by
    rw[hs,Nat.cast_add,CharTwo.add_self_eq_zero]
   rw[h2,map_zero,zero_mul,zero_mul,zero_add];have a:2*(d/2)=d:=by omega
   rw[a];exact dvd_mul_right _ _
  .have a:2*(d/2)=d-1:=by omega
   rw[a];refine dvd_add ?_ ?_
   .exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
   .have e:d-1<=d:=by omega
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ e) _
 exact (le_rootMultiplicity_iff un).mpr c
private lemma u98 (x:L)(z u w:K[X])(b:z ^ 2=(u*w).derivative) :
  ext (planeMap z)=0 \/
   (ord x (ext (planeMap u))+ord x (ext (planeMap w)))/2<=ord x (ext (planeMap z)):=by
 by_cases a:z=0
 .exact Or.inl (by rw[a,map_zero,map_zero])
 right
 have uwn:(u*w).derivative≠0:=fun h=>pow_ne_zero 2 a (b.trans h)
 have uw_nz:u*w≠0:=fun h=>uwn (by rw[h,derivative_zero])
 have u_nz:u≠0:=left_ne_zero_of_mul uw_nz;have w_nz:w≠0:=right_ne_zero_of_mul uw_nz;have umap_nz:u.map jK≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr u_nz;have d:w.map jK≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr w_nz
 have uw_map_der:((u*w).map jK).derivative≠0:=by
  rw[derivative_map];exact (Polynomial.map_ne_zero_iff (jK).injective).mpr uwn
 have c:(z.map jK) ^ 2=((u*w).map jK).derivative:=by
  rw[<- Polynomial.map_pow,b,<- derivative_map]
 have e:=uBb1 x ((u*w).map jK) uw_map_der
 rw[<- c,pow_two,rootMultiplicity_mul (mul_ne_zero ((Polynomial.map_ne_zero_iff (jK).injective).mpr a)
  ((Polynomial.map_ne_zero_iff (jK).injective).mpr a)),Polynomial.map_mul,
  rootMultiplicity_mul (mul_ne_zero umap_nz d)] at e
 rw[ucj,ucj,ucj];omega
private lemma uArR (a b c p q:K[X])(y:K)(p2:p ^ 2=(a*c).derivative)(f:q ^ 2=(a*b).derivative) :
  (p+q*C y) ^ 2=(a*(a*(C y) ^ 4+b*(C y) ^ 2+c)).derivative:=by
 have h1:(p+q*C y) ^ 2=p ^ 2+q ^ 2*(C y) ^ 2:=by
  rw[add_pow_char _ _ 2,mul_pow]
 have e:((a*(C y) ^ 2) ^ 2).derivative=0:=by
  rw[pow_two,derivative_mul,mul_comm (derivative _) _,CharTwo.add_self_eq_zero]
 have h2:a*(a*(C y) ^ 4+b*(C y) ^ 2+c)=(a*(C y) ^ 2) ^ 2+a*b*(C y) ^ 2+a*c:=by ring
 have d:((C y:K[X]) ^ 2).derivative=0:=by
  rw[<- map_pow,derivative_C]
 rw[h1,h2,derivative_add,derivative_add,e,zero_add,derivative_mul,d,mul_zero,add_zero,p2,f,add_comm]
lemma uCZ8 {D:ubN}(S:ubh D)(p0:S.P0≠0)(bn:D.gj 1≠0)(p q r:K[X])(qn:q≠0)(p2:p^2=(D.gj 2*D.gj 0).derivative)(s:q^2=(D.gj 2*D.gj 1).derivative)(r2:r^2=(D.gj 1*D.gj 0).derivative)(R T:E)(Tn:T≠0)(norm:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)(cap:∀ i,D.k i<=3)(x:L) :
  let k:=ext (udG p q r);let g:=ucY D x
  max 0 (-ord x (ext T))<= ord x k+3*g:=by
 let a:=ext (planeMap (D.gj 2));let b:=ext (planeMap (D.gj 1));let c:=ext (planeMap (D.gj 0));let v:=ext (planeValue S);let P:=ext (planeMap p);let Q:=ext (planeMap q);let B:=ext (planeMap r);let M:=ext (planeMap Ndom);let H:=ext ((D.f1.map planeMap).eval (planeValue S));let k:=ext (udG p q r);let R₀:=ext R;let T₀:=ext T;let g:=ucY D x;have aN:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.ucc);have qN:Q≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn);have m:M≠0:=(_root_.map_ne_zero ext).mpr Mn;have w:k≠0:=(_root_.map_ne_zero ext).mpr (ukF S p q r p2 s r2);have tN:T₀≠0:=(_root_.map_ne_zero ext).mpr Tn
 have ah:rationalDerivative M=ext (planeMap (C (Ndom.coeff 1))):=by
  dsimp only[M];rw[uh8,ufU,ue4.1]
 have md:rationalDerivative M≠0:=ah.symm ▸
  (_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr ue4.2.1))
 have unit:ord x (rationalDerivative M)=0:=by rw[ah,uiZ]
 have eq:H/a=M^3*R₀^4+M^4*T₀^4:=by
  simpa only [H,a,M,R₀,T₀,map_div₀,map_add,map_mul,map_pow] using congrArg ext norm
 have ai:H=a*v^4+b*v^2+c:=by
  have e:=(unF S).1
  have Q':(D.f1.map planeMap).eval (planeValue S)=
    planeMap (D.gj 2)*(planeValue S)^4+planeMap (D.gj 1)*(planeValue S)^2+
    planeMap (D.gj 0):=by
   rw[e];simp only[quartic,eval_add,eval_mul,eval_pow,eval_X,eval_C]
  simpa only [H,a,b,c,v,map_add,map_mul,map_pow] using congrArg ext Q'
 have ab:M^2*k=P^2+Q*B:=by
  have h:(planeMap Ndom)^2*udG p q r=(planeMap p)^2+planeMap q*planeMap r:=by
   unfold udG;rw[mul_comm ((planeMap Ndom)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only [M,k,P,Q,B,map_mul,map_pow,map_add] using congrArg ext h
 have a0:0<= ord x a:=by dsimp only[a];rw[ucj];positivity
 have b0:0<= ord x b:=by dsimp only[b];rw[ucj];positivity
 have c0:0<= ord x c:=by dsimp only[c];rw[ucj];positivity
 have P0:0<= ord x P:=by dsimp only[P];rw[ucj];positivity
 have Q0:0<= ord x Q:=by dsimp only[Q];rw[ucj];positivity
 have B0:0<= ord x B:=by dsimp only[B];rw[ucj];positivity
 have Pv:0<= ord x (P^2*v):=umt S 2 0 p p2 x;have Qv:0<= ord x (Q^2*v):=umt S 2 1 q s x;have Bv:0<= ord x (B^2*v):=umt S 1 0 r r2 x
 have al:max 0 (-ord x v)-2*ord x M<= ord x k :=
  uAFf (p:=P) (q:=Q) (r:=B) (M:=M) (v:=v) (k:=k)
   x qN m w ab P0 Q0 B0 Pv Qv Bv
 have pA:P=0\/ord x a/2<=ord x P:=by
  rcases u98 x p (D.gj 2) (D.gj 0) p2 with h | h
  .exact Or.inl h
  .right;change (ord x a+ord x c)/2<=ord x P at h;omega
 have qA:Q=0\/ord x a/2<=ord x Q:=by
  rcases u98 x q (D.gj 2) (D.gj 1) s with h | h
  .exact Or.inl h
  .right;change (ord x a+ord x b)/2<=ord x Q at h;omega
 have ak (e:ℤ) (me:ord x M=e):ord x a/2-2*e<=ord x k:=by
  have ae:P ^ 2=0\/ord x a/2<=ord x (P ^ 2):=by
   rcases pA with h | h
   .exact Or.inl (by rw[h,zero_pow (by decide)])
   .by_cases pz:P=0
    .exact Or.inl (by rw[pz,zero_pow (by decide)])
    .right;rw[ord_pow x pz];omega
  have af:Q*B=0\/ord x a/2<=ord x (Q*B):=by
   rcases qA with h | h
   .exact Or.inl (by rw[h,zero_mul])
   .by_cases bz:B=0
    .exact Or.inl (by rw[bz,mul_zero])
    .right;rw[ord_mul x qN bz];omega
  have ag:=uhn x (ab ▸ mul_ne_zero (pow_ne_zero _ m) w) ae af;rw[min_self,<- ab,ord_mul x (pow_ne_zero _ m) w,ord_pow x m,me] at ag;omega
 change max 0 (-ord x T₀)<= ord x k+3*g
 have off (e:ℤ) (e01:e=0\/e=1) (me:ord x M=e) (el:g=e) :
   max 0 (-ord x T₀)<= ord x k+3*g:=by
  rw[el]
  exact uCIH (a:=a) (b:=b) (c:=c) (v:=v) (H:=H) (M:=M)
   (R:=R₀) (T:=T₀) (k:=k) x aN m tN md unit eq ai a0 b0 c0 e e01 me
   (by rwa [me] at al) (ak e me)
 by_cases ad:∃ i:I,x=jK (BinaryIRSProfile.domain i)
 .obtain ⟨i,ix⟩:=ad
  have me:ord x M=1:=ulo x ⟨i,ix⟩
  by_cases hi:2<= D.k i
  .have lo:g=0:=by
    unfold g ucY;apply if_neg;intro hx;obtain ⟨j,h,e⟩:=Finset.mem_map.mp hx;change jK (BinaryIRSProfile.domain j)=x at e;have ij:=BinaryIRSProfile.domain.injective ((jK).injective (e.trans ix));have ar:=(Finset.mem_filter.mp h).2;rw[ij] at ar;omega
   let y:=D.y i;let l:=ext (planeMap (C y));let V:=ext (planeValue S+planeMap (C y));let f:=ext (planeMap (p+q*C y));let n:=ext (planeMap (r+q*(C y)^2));let o:=D.f1.eval (C y);let C₀:=ext (planeMap o);have Ve:V=v+l:=by simp only[V,v,l,map_add]
   have Pe:f=P+Q*l:=by simp only[f,P,Q,l,map_add,map_mul]
   have Be:n=B+Q*l^2:=by simp only[n,B,Q,l,map_add,map_mul,map_pow]
   obtain ⟨_,e₂,_⟩:=uuy Q P B v l;have ac:M^2*k=f^2+Q*n:=by rw[Pe,Be,e₂];exact ab
   have P1:f=0\/1<= ord x f:=by
    rw[ix];apply uqD _ _ 1;have d:=(uAGg i hi p q r p2 s r2).1;exact d.imp (by intro z;rw[z,map_zero]) (by intro z;rw[ord_algebraMap];exact_mod_cast z)
   obtain ⟨B2,mixed⟩:=uAH0 S p q r qn bn p2 s r2 i hi (cap i) x ix
   obtain ⟨k0,km⟩:=uAwI (p:=f) (q:=Q) (r:=n) (V:=V) (M:=M)
    (k:=k) x qN m w ac me Q0 P1 B2 mixed
   have am:C₀=a*l^4+b*l^2+c:=by
    dsimp only[C₀,o];rw[uuk];simp only[a,b,c,l,map_add,map_mul,map_pow]
   have an:H=a*V^4+b*V^2+C₀:=by
    rw[Ve,am,u5G];exact ai
   have b1:1<= ord x b:=by
    dsimp only[b];rw[ix,ucj,<-eq_rootMultiplicity_map (jK).injective];have d:=(rootMultiplicity_pos bn).mpr (upT i hi);omega
   have c3:C₀=0\/3<= ord x C₀:=by
    by_cases z:o=0
    .exact Or.inl (by dsimp only[C₀];rw[z,map_zero,map_zero])
    have t:2*D.k i-1<= o.rootMultiplicity (BinaryIRSProfile.domain i) :=
     (le_rootMultiplicity_iff z).mpr (uqS i)
    right
    dsimp only[C₀];rw[ix,ucj,<-eq_rootMultiplicity_map (jK).injective];omega
   have av:(ord x a+1)/2<=ord x Q:=by
    rcases u98 x q (D.gj 2) (D.gj 1) s with h | h
    .exact (qN h).elim
    .change (ord x a+ord x b)/2<=ord x Q at h;omega
   have ao:f=0\/(ord x a+3)/2<=ord x f:=by
    have aa:=uArR (D.gj 2) (D.gj 1) (D.gj 0) p q y p2 s;rw[<- uuk D y] at aa;change (p+q*C y) ^ 2=(D.gj 2*o).derivative at aa;rcases c3 with hc0 | hc3
    .have ap:o=0:=by
      by_contra hne
      exact ((_root_.map_ne_zero ext).mpr (nz _ hne)) hc0
     rw[ap,mul_zero,derivative_zero] at aa
     have au:p+q*C y=0:=by
      by_contra hne
      exact pow_ne_zero 2 hne aa
     exact Or.inl (by dsimp only[f];rw[au,map_zero,map_zero])
    .rcases u98 x (p+q*C y) (D.gj 2) o aa with h | h
     .exact Or.inl h
     .right;change (ord x a+ord x C₀)/2<=ord x f at h;omega
   have aj:(ord x a+1)/2<=ord x k:=by
    have ae:f ^ 2=0\/(ord x a+1)/2+2<=ord x (f ^ 2):=by
     rcases ao with h | h
     .exact Or.inl (by rw[h,zero_pow (by decide)])
     .by_cases pz:f=0
      .exact Or.inl (by rw[pz,zero_pow (by decide)])
      .right;rw[ord_pow x pz];omega
    have af:Q*n=0\/(ord x a+1)/2+2<=ord x (Q*n):=by
     have aq:n=0\/2<=ord x n:=B2;rcases aq with h | h
     .exact Or.inl (by rw[h,mul_zero])
     .by_cases bz:n=0
      .exact Or.inl (by rw[bz,mul_zero])
      .right;rw[ord_mul x qN bz];omega
    have ag:=uhn x (ac ▸ mul_ne_zero (pow_ne_zero _ m) w) ae af;rw[min_self,<- ac,ord_mul x (pow_ne_zero _ m) w,ord_pow x m,me] at ag;omega
   rw[lo,mul_zero,add_zero]
   exact uCIE (a:=a) (b:=b) (c:=C₀) (V:=V) (H:=H) (M:=M)
    (R:=R₀) (T:=T₀) (k:=k) x aN m tN md unit eq an a0 b1 c3 me k0 km aj
  .have lo:g=1:=by
    unfold g ucY;apply if_pos;exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,ix.symm⟩
   exact off 1 (Or.inr rfl) me lo
 .have me:=usX x ad
  have lo:g=0:=by
   unfold g ucY;apply if_neg;intro h;obtain ⟨i,_,eq⟩:=Finset.mem_map.mp h;exact ad ⟨i,eq.symm⟩
  exact off 0 (Or.inl rfl) me lo
lemma uA9j {D:ubN}(S:ubh D)(p0:S.P0≠0)(p q r:K[X])(qn:q≠0)(p2:p^2=(D.gj 2*D.gj 0).derivative)(a:q^2=(D.gj 2*D.gj 1).derivative)(b:r^2=(D.gj 1*D.gj 0).derivative)(x:L)(c:ucY D x=1)(n:ord x (ext (ukS S p q))<0) :
  let j:=ext (ukS S p q);let k:=ext (udG p q r);let u:=ext (ud5 S q r)
  (-3:ℤ)<=ord x k+(-ord x j)+ord x u:=by
 let v:=ext (planeValue S);let P:=ext (planeMap p);let Q:=ext (planeMap q);let B:=ext (planeMap r);let M:=ext (planeMap Ndom);let k:=ext (udG p q r);let J:=ext (ukS S p q);let U:=ext (ud5 S q r);have g:Q≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn);have f:M≠0:=(_root_.map_ne_zero ext).mpr Mn;have kN:k≠0:=(_root_.map_ne_zero ext).mpr (ukF S p q r p2 a b);have uN:U≠0:=(_root_.map_ne_zero ext).mpr (ukT S p0 q r a b)
 have m:x∈uxJ D:=by
  by_contra h
  unfold ucY at c;rw[if_neg h] at c;omega
 obtain ⟨i,_,ix'⟩:=Finset.mem_map.mp m;have me:ord x M=1:=ulo x ⟨i,ix'.symm⟩
 have o:M*J=Q*v+P:=by
  have h:planeMap Ndom*ukS S p q=planeMap q*planeValue S+planeMap p:=by
   unfold ukS;rw[mul_comm (planeMap Ndom),div_mul_cancel₀ _ Mn]
  simpa only [M,J,Q,P,v,map_mul,map_add] using congrArg ext h
 have t:M^2*k=P^2+Q*B:=by
  have h:(planeMap Ndom)^2*udG p q r=(planeMap p)^2+planeMap q*planeMap r:=by
   unfold udG;rw[mul_comm ((planeMap Ndom)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only [M,k,P,Q,B,map_mul,map_pow,map_add] using congrArg ext h
 have s:M^2*U=B+Q*v^2:=by
  have h:(planeMap Ndom)^2*ud5 S q r=planeMap r+planeMap q*(planeValue S)^2:=by
   unfold ud5;rw[mul_comm ((planeMap Ndom)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only [M,U,B,Q,v,map_mul,map_pow,map_add] using congrArg ext h
 have P0:0<= ord x P:=by dsimp only[P];rw[ucj];positivity
 have e:0<= ord x Q:=by dsimp only[Q];rw[ucj];positivity
 have d:0<= ord x B:=by dsimp only[B];rw[ucj];positivity
 have y:0<= ord x (P^2*v):=umt S 2 0 p p2 x;have z:0<= ord x (Q^2*v):=umt S 2 1 q a x;have w:0<= ord x (B^2*v):=umt S 1 0 r b x
 have l:max 0 (-ord x v)-2<= ord x k:=by
  have h:=uAFf (p:=P) (q:=Q) (r:=B) (M:=M) (v:=v) (k:=k)
   x g f kN t P0 e d y z w
  rw[me] at h;omega
 exact uCIL x g f uN o s me P0 e d l n
noncomputable def uqV (D:ubN):Finset L :=
 ((Finset.univ:Finset I).filter fun i=>D.k i=3).map
  ⟨fun i=>jK (BinaryIRSProfile.domain i),fun _ _ h =>
   BinaryIRSProfile.domain.injective ((jK).injective h)⟩
noncomputable def uk3 (D:ubN)(x:L):ℤ :=
 if x∈uqV D then 1 else 0
lemma uDik (D:ubN)(cap:∀ i,D.k i<=3):(uqV D).card=D.n3:=by
 unfold uqV ubN.n3;rw[Finset.card_map]
 exact congrArg Finset.card (by
  ext i;simp only[Finset.mem_filter,Finset.mem_univ,true_and];have h:=cap i;omega)
lemma u8w (D:ubN)(cap:∀ i,D.k i<=3)(S:Finset L)(h:uqV D⊆S) :
  (∑ x∈S,uk3 D x)=(D.n3:ℤ):=by
 unfold uk3
 rw[<-Finset.sum_filter]
 simp only[Finset.sum_const,nsmul_eq_mul,mul_one]
 have eq:S.filter (·∈uqV D)=uqV D:=by
  ext x
  simp only[Finset.mem_filter,and_iff_right_iff_imp]
  exact fun hx=>h hx
 rw[eq,uDik D cap]
lemma u7t {D:ubN}(S:ubh D)(p0:S.P0≠0)(bn:D.gj 1≠0)(p q r:K[X])(qn:q≠0)(p2:p^2=(D.gj 2*D.gj 0).derivative)(s:q^2=(D.gj 2*D.gj 1).derivative)(r2:r^2=(D.gj 1*D.gj 0).derivative)(R T:E)(Tn:T≠0)(norm:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)(cap:∀ i,D.k i<=3)(x:L) :
  let k:=ext (udG p q r);let ay:=ucY D x
  max 0 (-ord x (ext T))+4*uk3 D x<= ord x k+3*ay:=by
 by_cases h3:x∈uqV D
 .obtain ⟨i,hi3,ix'⟩:=Finset.mem_map.mp h3
  have ah:D.k i=3:=(Finset.mem_filter.mp hi3).2;have ix:x=jK (BinaryIRSProfile.domain i):=ix'.symm;have aq:uk3 D x=1:=by unfold uk3;simp[h3]
  have lo:ucY D x=0:=by
   unfold ucY
   have an:x∉uxJ D:=by
    intro hx;obtain ⟨j,h,e⟩:=Finset.mem_map.mp hx;change jK (BinaryIRSProfile.domain j)=x at e;have ij:=BinaryIRSProfile.domain.injective ((jK).injective (e.trans ix));have ar:=(Finset.mem_filter.mp h).2;rw[ij] at ar;omega
   simp[an]
  let a:=ext (planeMap (D.gj 2));let b:=ext (planeMap (D.gj 1));let c:=ext (planeMap (D.gj 0));let v:=ext (planeValue S);let P:=ext (planeMap p);let Q:=ext (planeMap q);let B:=ext (planeMap r);let M:=ext (planeMap Ndom);let H:=ext ((D.f1.map planeMap).eval (planeValue S));let k:=ext (udG p q r);let R₀:=ext R;let T₀:=ext T;have aN:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.ucc);have qN:Q≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn);have n:M≠0:=(_root_.map_ne_zero ext).mpr Mn;have kN:k≠0:=(_root_.map_ne_zero ext).mpr (ukF S p q r p2 s r2);have tN:T₀≠0:=(_root_.map_ne_zero ext).mpr Tn
  have af:rationalDerivative M=ext (planeMap (C (Ndom.coeff 1))):=by
   dsimp only[M];rw[uh8,ufU,ue4.1]
  have md:rationalDerivative M≠0:=af.symm ▸
   (_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr ue4.2.1))
  have unit:ord x (rationalDerivative M)=0:=by rw[af,uiZ]
  have eq:H/a=M^3*R₀^4+M^4*T₀^4:=by
   simpa only [H,a,M,R₀,T₀,map_div₀,map_add,map_mul,map_pow] using congrArg ext norm
  have al:H=a*v^4+b*v^2+c:=by
   have e:=(unF S).1
   have Q':(D.f1.map planeMap).eval (planeValue S)=
     planeMap (D.gj 2)*(planeValue S)^4+planeMap (D.gj 1)*(planeValue S)^2+
     planeMap (D.gj 0):=by
    rw[e];simp only[quartic,eval_add,eval_mul,eval_pow,eval_X,eval_C]
   simpa only [H,a,b,c,v,map_add,map_mul,map_pow] using congrArg ext Q'
  have au:M^2*k=P^2+Q*B:=by
   have h:(planeMap Ndom)^2*udG p q r=(planeMap p)^2+planeMap q*planeMap r:=by
    unfold udG;rw[mul_comm ((planeMap Ndom)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
   simpa only [M,k,P,Q,B,map_mul,map_pow,map_add] using congrArg ext h
  have me:ord x M=1:=ulo x ⟨i,ix⟩;let y:=D.y i;let g:=ext (planeMap (C y));let V:=ext (planeValue S+planeMap (C y));let d:=ext (planeMap (p+q*C y));let f:=ext (planeMap (r+q*(C y)^2));let m:=D.f1.eval (C y);let C₀:=ext (planeMap m);have Ve:V=v+g:=by simp only[V,v,g,map_add]
  have Pe:d=P+Q*g:=by simp only[d,P,Q,g,map_add,map_mul]
  have Be:f=B+Q*g^2:=by simp only[f,B,Q,g,map_add,map_mul,map_pow]
  obtain ⟨_,e₂,_⟩:=uuy Q P B v g;have aa:M^2*k=d^2+Q*f:=by rw[Pe,Be,e₂];exact au
  have ai:C₀=a*g^4+b*g^2+c:=by
   dsimp only[C₀,m];rw[uuk];simp only[a,b,c,g,map_add,map_mul,map_pow]
  have aj:H=a*V^4+b*V^2+C₀:=by
   rw[Ve,ai,u5G];exact al
  have a1:1<= ord x a:=by
   dsimp only[a];rw[ix,ucj,<-eq_rootMultiplicity_map (jK).injective];have h:=(le_rootMultiplicity_iff D.ucc).mpr (D.utB i);omega
  have b3:3<= ord x b:=by
   dsimp only[b];rw[ix,ucj,<-eq_rootMultiplicity_map (jK).injective];have h:=(le_rootMultiplicity_iff bn).mpr (ujA.ul2 i);omega
  have c5:C₀=0\/5<= ord x C₀:=by
   by_cases z:m=0
   .exact Or.inl (by dsimp only[C₀];rw[z,map_zero,map_zero])
   have t:2*D.k i-1<= m.rootMultiplicity (BinaryIRSProfile.domain i) :=
    (le_rootMultiplicity_iff z).mpr (uqS i)
   right
   dsimp only[C₀];rw[ix,ucj,<-eq_rootMultiplicity_map (jK).injective];omega
  have B4:f=0\/4<= ord x f:=by
   rw[ix];apply uqD (BinaryIRSProfile.domain i) (planeMap (r+q*(C y)^2)) 4;have gr:=uAiu i ah bn p q r p2 s r2
   exact gr.imp (by intro z;rw[z,map_zero])
    (by intro h;rw[ord_algebraMap];exact_mod_cast h)
  have aA:(ord x a+3)/2<= ord x Q:=by
   rcases u98 x q (D.gj 2) (D.gj 1) s with h|h
   .exact (qN h).elim
   .change (ord x a+ord x b)/2<= ord x Q at h;omega
  have ak:d=0\/(ord x a+5)/2<= ord x d:=by
   have w:=uArR (D.gj 2) (D.gj 1) (D.gj 0) p q y p2 s;rw[<-uuk D y] at w;change (p+q*C y)^2=(D.gj 2*m).derivative at w;obtain hc0|hc5:=c5
   .have am:m=0:=by
     by_contra hne
     exact ((_root_.map_ne_zero ext).mpr (nz _ hne)) hc0
    rw[am,mul_zero,derivative_zero] at w
    have ax:p+q*C y=0:=by
     by_contra hne
     exact pow_ne_zero 2 hne w
    exact Or.inl (by dsimp only[d];rw[ax,map_zero,map_zero])
   .rcases u98 x (p+q*C y) (D.gj 2) m w with h|h
    .exact Or.inl h
    .right;change (ord x a+ord x C₀)/2<= ord x d at h;omega
  have ka:(ord x a+3)/2+2<= ord x k:=by
   have ac:d^2=0\/(ord x a+3)/2+4<= ord x (d^2):=by
    rcases ak with h|h
    .exact Or.inl (by rw[h,zero_pow (by decide)])
    .by_cases pz:d=0
     .exact Or.inl (by rw[pz,zero_pow (by decide)])
     .right;rw[ord_pow x pz];omega
   have ad:Q*f=0\/(ord x a+3)/2+4<= ord x (Q*f):=by
    obtain h|h:=B4
    .exact Or.inl (by rw[h,mul_zero])
    .by_cases bz:f=0
     .exact Or.inl (by rw[bz,mul_zero])
     .right;rw[ord_mul x qN bz];omega
   have ae:=uhn x (aa ▸ mul_ne_zero (pow_ne_zero _ n) kN) ac ad;rw[min_self,<-aa,ord_mul x (pow_ne_zero _ n) kN,ord_pow x n,me] at ae;omega
  have k4:4<= ord x k:=by omega
  have km:V≠0 -> ord x V<=0 -> 5-ord x V<= ord x k:=by
   intro Vn _;let ag:=BinaryIRSProfile.domain i;let V0:=planeValue S+planeMap (C y);have ab:V0≠0:=fun z=>Vn (by dsimp only[V];rw[show planeValue S+planeMap (C y)=V0 from rfl,z,map_zero])
   obtain ⟨ap,mq,br⟩:=uA9m S i ah bn p q r qn p2 s r2 ab
   have o (u:E) (un:u≠0):ord x (ext u)=ord ag u:=by
    rw[ix,ord_extend jK ag u un]
   have aw:d=0\/7<=2*ord x d+ord x V:=by
    rcases ap with z|l
    .exact Or.inl (by dsimp only[d];rw[z,map_zero])
    by_cases z:planeMap (p+q*C y)=0
    .exact Or.inl (by dsimp only[d];rw[z,map_zero])
    exact Or.inr (by dsimp only[d,V];rw[o _ z,o V0 ab];exact l)
   have aB:5<=2*ord x Q+ord x V:=by
    dsimp only[Q,V];rw[o _ (nz _ qn),o V0 ab];exact mq
   have av:f=0\/9<=2*ord x f+ord x V:=by
    rcases br with z|l
    .exact Or.inl (by dsimp only[f];rw[z,map_zero])
    by_cases z:planeMap (r+q*(C y)^2)=0
    .exact Or.inl (by dsimp only[f];rw[z,map_zero])
    exact Or.inr (by dsimp only[f,V];rw[o _ z,o V0 ab];exact l)
   have ac:d^2=0\/7-ord x V<= ord x (d^2):=by
    obtain h|h:=aw
    .exact Or.inl (by rw[h,zero_pow (by decide)])
    .by_cases pz:d=0
     .exact Or.inl (by rw[pz,zero_pow (by decide)])
     .right;rw[ord_pow x pz];omega
   have ad:Q*f=0\/7-ord x V<= ord x (Q*f):=by
    obtain h|h:=av
    .exact Or.inl (by rw[h,mul_zero])
    .by_cases bz:f=0
     .exact Or.inl (by rw[bz,mul_zero])
     .right;rw[ord_mul x qN bz];omega
   have ae:=uhn x (aa ▸ mul_ne_zero (pow_ne_zero _ n) kN) ac ad;rw[min_self,<-aa,ord_mul x (pow_ne_zero _ n) kN,ord_pow x n,me] at ae;omega
  have az:=uCIF (a:=a) (b:=b) (c:=C₀) (V:=V) (H:=H) (M:=M)
   (R:=R₀) (T:=T₀) (k:=k) x aN n tN md unit eq aj a1 b3 c5 me k4 km ka
  dsimp only[k,T₀] at az;dsimp only;rw[aq,lo];omega
 .have ao:uk3 D x=0:=by unfold uk3;simp[h3]
  have h:=uCZ8 S p0 bn p q r qn p2 s r2 R T Tn norm cap x;dsimp only at h ⊢;rw[ao];omega

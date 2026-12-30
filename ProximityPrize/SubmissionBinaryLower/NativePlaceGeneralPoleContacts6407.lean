import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralCompanion6407
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open Polynomial ubY ucP ucB
open uu7 ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 3400000
set_option maxRecDepth 7300
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "J" => (algebraMap L[X] G)
noncomputable def uxJ (D:ubN):Finset L :=
 ((Finset.univ:Finset I).filter fun i=>D.k i<2).map
  ⟨fun i=>jK (BinaryIRSProfile.domain i),fun _ _ h =>
   BinaryIRSProfile.domain.injective ((jK).injective h)⟩
noncomputable def ucY (D:ubN)(x:L):ℤ :=
 if x∈uxJ D then 1 else 0
lemma ucj (x:L)(p:K[X]) :
  ord x (ext (planeMap p))=((p.map jK).rootMultiplicity x:ℤ):=by
 rw[show planeMap p=algebraMap K[X] E p from rfl,extend_algebraMap,ord_algebraMap]
lemma uiZ (x:L)(c:K):ord x (ext (planeMap (C c)))=0:=by rw[ucj,Polynomial.map_C,rootMultiplicity_C,Nat.cast_zero]
lemma uqD (x:K)(z:E)(n:ℤ)(bound:z=0\/n<= ord x z) :
  ext z=0\/n<= ord (jK x) (ext z):=by
 by_cases h:z=0
 .exact Or.inl (by rw[h,map_zero])
 .exact Or.inr (ord_extend jK x z h ▸ bound.resolve_left h)
lemma ulo (x:L) :
  (∃ i:I,x=jK (BinaryIRSProfile.domain i)) -> ord x (ext (planeMap Ndom))=1:=by
 rintro ⟨i,rfl⟩;obtain ⟨_,_,_,_,_,_,_,_,_,_,root,_⟩:=Ndom_decomp;rw[ucj,<-eq_rootMultiplicity_map (jK).injective,root i,Nat.cast_one]
lemma usX (x:L)(a:¬∃ i:I,x=jK (BinaryIRSProfile.domain i)) :
  ord x (ext (planeMap Ndom))=0:=by
 obtain ⟨_,_,_,_,_,_,_,_,_,_,_,root⟩:=Ndom_decomp;rw[ucj,rootMultiplicity_eq_zero (mt (root x).mp a),Nat.cast_zero]
lemma umt
  {D:ubN}(S:ubh D)(a q:Fin 3)(p:K[X])(b:p^2=(D.gj a*D.gj q).derivative)(x:L) :
  0<= ord x ((ext (planeMap p))^2*ext (planeValue S)):=by
 rw[<-map_pow,<-map_pow,b,<-map_mul,uy7,ucj];positivity
lemma u1m {D:ubN}(S:ubh D)(a:Fin 3)(x:L) :
  0<= ord x (rationalDerivative (ext (planeMap (D.gj a))*ext (planeValue S))):=by
 rw[<-map_mul,uh8,us8,ucj];positivity
end
section
open Polynomial ubl ubY ubY.ubN
open ucP ucB uu7
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 4200000
set_option maxRecDepth 7300
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "J" => (algebraMap L[X] G)
lemma uDdj (D:ubN):(uxJ D).card=D.n0+D.n1:=by
 unfold uxJ;rw[Finset.card_map];let z:=(Finset.univ:Finset I).filter (fun i=>D.k i=0)
 let o:=(Finset.univ:Finset I).filter (fun i=>D.k i=1)
 have b:(Finset.univ.filter fun i=>D.k i<2)=z∪o:=by
  ext i;simp only[z,o,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union];omega
 have a:Disjoint z o:=by
  apply Finset.disjoint_left.mpr;intro i iz io;have f:=(Finset.mem_filter.mp iz).2;have e:=(Finset.mem_filter.mp io).2;omega
 rw[b,Finset.card_union_of_disjoint a];have d:z.card=D.n0:=by unfold n0;rfl
 have c:o.card=D.n1:=by unfold n1;rfl
 rw[d,c]
lemma umP (D:ubN)(S:Finset L) :
  (∑ x∈S,ucY D x)<=((D.n0+D.n1:ℕ):ℤ):=by
 unfold ucY
 rw[<-Finset.sum_filter]
 simp only[Finset.sum_const,nsmul_eq_mul,Nat.cast_ofNat,mul_one]
 rw[<-uDdj D]
 exact_mod_cast Finset.card_le_card (show S.filter (·∈uxJ D)⊆uxJ D from
  fun x hx=>(Finset.mem_filter.mp hx).2)
end
section
open Polynomial
section
set_option maxHeartbeats 2300000
lemma uCIU (e m θ d h:ℤ)(g:e=0\/e=1)(m0:0<= m)(n:0<=θ)(a:min (-2*e) (θ-2*m-2*e)<= h)(c:θ< m -> 2*m-θ-2*e<= d)(f:m<=θ -> θ-1-e<= d)(b:e=0 -> θ=m -> θ<= d) :
  -4*e<= d+h:=by
 by_cases j:θ< m
 .have k:=c j
  rw[min_eq_right (by omega)] at a
  omega
 have ds:=f (by omega)
 rcases g with he | he
 .by_cases i:θ=m
  .have l:=b he i
   obtain h₁|h₁:=le_total (-2*e) (θ-2*m-2*e)
   .rw[min_eq_left h₁] at a
    omega
   .rw[min_eq_right h₁] at a
    omega
  .obtain h₁|h₁:=le_total (-2*e) (θ-2*m-2*e)
   .rw[min_eq_left h₁] at a
    omega
   .rw[min_eq_right h₁] at a
    omega
 .obtain h₁|h₁:=le_total (-2*e) (θ-2*m-2*e)
  .rw[min_eq_left h₁] at a
   omega
  .rw[min_eq_right h₁] at a
   omega
lemma uCIS (m θ d h:ℤ)(m0:0<= m)(g:0<=θ)(a:min 0 (θ-2*m-2)<= h)(c:θ<= m -> 2*m+2-θ<= d)(e:m<θ -> m+1<= d) :
  0<= d+h:=by
 by_cases f:θ<= m
 .have b:=c f
  rw[min_eq_right (by omega)] at a
  omega
 have b:=e (by omega)
 rcases le_total (0:ℤ) (θ-2*m-2) with h₁|h₁
 .rw[min_eq_left h₁] at a
  omega
 .rw[min_eq_right h₁] at a
  omega
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
lemma usS (x:F) {f:E}(b:f≠0)(a:rationalDerivative f≠0)(m:ℤ)(h:m<= ord x f) :
  m-m%2<= ord x (rationalDerivative f):=by
 have d:=ugV x b a;omega
lemma uAVu (x:F) {a v:E}(b:a≠0)(c:v≠0)(k:0<= ord x a)
  {m:ℤ}(i:0< m)(j:m%2=1)(d:ord x v= -m)(g:rationalDerivative (a*v)=0\/0<= ord x (rationalDerivative (a*v))) :
  1<= ord x a:=by
 by_contra h
 have e:ord x a=0:=by omega
 obtain ⟨dn,ordD⟩:=uq2 x (mul_ne_zero b c) (by
  rw[ord_mul x b c,e,d];omega)
 have f:=g.resolve_left dn;rw[ordD,ord_mul x b c,e,d] at f;omega
lemma uCIM (x:F) {a b v M f O:E}(c:a≠0)(e:b≠0)(o:v≠0)(l:M≠0)(n:O≠0)(s:0<= ord x a)(t:0<= ord x b)(q:rationalDerivative (a*v)=0\/0<= ord x (rationalDerivative (a*v)))(r:rationalDerivative (b*v)=0\/0<= ord x (rationalDerivative (b*v)))
  {m:ℤ}(i:0< m)(k:m%2=1)(j:ord x v= -m)(p:ord x M=0)(g:f=a*b/M)(of:rationalDerivative f=O^2) :
  1<= ord x O:=by
 have z:=uAVu x c o s i k j q;have bb:=uAVu x e o t i k j r;have y:f≠0:=g.symm ▸ div_ne_zero (mul_ne_zero c e) l;have w:rationalDerivative f≠0:=of.symm ▸ pow_ne_zero _ n
 have h:2<= ord x f:=by
  rw[g,ord_div x (mul_ne_zero c e) l,ord_mul x c e,p,sub_zero];omega
 have d:=usS x y w 2 h;rw[of,ord_pow x n] at d;omega
end
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6600
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
lemma uli (x:F):ord x (0:E)=0 :=
 uDdn x
lemma umm:rationalDerivative (0:E)=0:=by rw[<-map_zero (algebraMap F[X] E),ufU,derivative_zero,map_zero]
lemma uhn (x:F) {a b:E}(c:a+b≠0) {u v:ℤ}(f:a=0\/u<= ord x a)(g:b=0\/v<= ord x b) :
  min u v<= ord x (a+b):=by
 by_cases d:a=0
 .rw[d,zero_add] at c ⊢
  exact (min_le_right _ _).trans (g.resolve_left c)
 by_cases e:b=0
 .rw[e,add_zero] at c ⊢
  exact (min_le_left _ _).trans (f.resolve_left c)
 exact (min_le_min (f.resolve_left d) (g.resolve_left e)).trans (ulG x d e c)
lemma uAAp (x:F) {q v p M a g R:E}(c:q≠0)(d:v≠0)(m:M≠0)(n:a≠0)(f:g≠0)(s:ord x g=0)(k:q*v+p=M*a*(g*R)^2)(o:p=0\/ord x q+ord x v< ord x p) :
  R≠0/\ord x q+ord x v=ord x M+ord x a+2*ord x R:=by
 have l:=mul_ne_zero c d
 have h:q*v+p≠0/\ord x (q*v+p)=ord x q+ord x v:=by
  by_cases i:p=0
  .rw[i,add_zero,ord_mul x c d]
   exact ⟨l,rfl⟩
  have j:=o.resolve_left i;rw[<-ord_mul x c d] at j;have r:=uiJ x l i j;exact ⟨r.1,r.2.trans (ord_mul x c d)⟩
 have b:R≠0:=fun z=>h.1 (by
  rw[k,z,mul_zero,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
 have e:=congrArg (ord x) k
 rw[h.2,ord_mul x (mul_ne_zero m n) (pow_ne_zero _ (mul_ne_zero f b)),
  ord_mul x m n,ord_pow x (mul_ne_zero f b),ord_mul x f b,s,zero_add] at e
 exact ⟨b,by simpa only [Nat.cast_ofNat] using e⟩
lemma uATm (x:F) {q v r M U:E}(f:q≠0)(a:M≠0)(c:U≠0)(b:M^2*U=r+q*v^2)(h : -ord x v<= max 0 (-ord x v))(e:r=0\/0<= ord x r) :
  min 0 (ord x q-2*max 0 (-ord x v))-2*ord x M<= ord x U:=by
 have n:r+q*v^2≠0:=b ▸ mul_ne_zero (pow_ne_zero _ a) c
 have g:q*v^2=0\/ord x q-2*max 0 (-ord x v)<= ord x (q*v^2):=by
  by_cases z:v=0
  .exact Or.inl (by rw[z,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
  rw[ord_mul x f (pow_ne_zero _ z),ord_pow x z];exact Or.inr (by omega)
 have d:=uhn x n e g;rw[<-b,ord_mul x (pow_ne_zero _ a) c,ord_pow x a] at d;omega
lemma uCIV (x:F) {a b p q r v M f O g R k U:E}(t:a≠0)(bn:b≠0)(c:q≠0)(i:M≠0)(gn:g≠0)(w:k≠0)(Un:U≠0)(gu:ord x g=0)(ds:rationalDerivative (q*O)≠0)(ai:q*v+p=M*a*(g*R)^2)(ac:M^2*k=p^2+q*r)(ab:rationalDerivative k=rationalDerivative (q*O)*R^2)(ak:M^2*U=r+q*v^2)(ah:f=a*b/M)(of:rationalDerivative f=O^2)(e:ℤ)(o:ord x M=e)(ad:e=0\/e=1)(a0:0<= ord x a)(b0:0<= ord x b)(p0:0<= ord x p)(q0:0<= ord x q)(r0:0<= ord x r)(aw : -e<= ord x O)(aq:0<= ord x (p^2*v))(ar:0<= ord x (q^2*v))(av:0<= ord x (r^2*v))(aD:rationalDerivative (a*v)=0\/0<= ord x (rationalDerivative (a*v)))(bD:rationalDerivative (b*v)=0\/0<= ord x (rationalDerivative (b*v))) :
  -4*e<= ord x (rationalDerivative (q*O)*U):=by
 let θ:=ord x q;let m:=max 0 (-ord x v);let d:=ord x (rationalDerivative (q*O));let h:=ord x U;have n:O≠0:=fun z=>ds (by rw[z,mul_zero,umm])
 have ae:=mul_ne_zero c n;have aj:=ugV x ae ds;rw[ord_mul x c n] at aj;have m0:0<= m:=le_max_left _ _;have vm : -ord x v<= m:=le_max_right _ _
 have vn (mp:0< m):v≠0:=fun z=>by
  unfold m at mp;rw[z,uli,neg_zero,max_self] at mp;omega
 have aa (mp:0< m):ord x v= -m:=by
  unfold m at mp ⊢
  have neg:ord x v<0:=by
   by_contra! h
   rw[max_eq_left (by omega)] at mp
   omega
  rw[max_eq_right (by omega),neg_neg]
 have l:=uATm x c i Un ak vm (Or.inr r0);rw[o] at l
 have hb:min (-2*e) (θ-2*m-2*e)<= h:=by
  change min 0 (θ-2*m)-2*e<= h at l;rcases le_total (0:ℤ) (θ-2*m) with hi|hi
  .rw[min_eq_left hi] at l
   rw[min_eq_left (by omega)]
   omega
  .rw[min_eq_right hi] at l
   rw[min_eq_right (by omega)]
   omega
 have ag (f:θ< m):2*m-θ-2*e<= d:=by
  have mp:0< m:=by change 0<=θ at q0;omega
  have j:=vn mp;have vo:=aa mp
  have s:=uAAp x c j i t gn gu ai (Or.inr (by
   rw[vo];change θ-m< ord x p;omega))
  have y:=s.2;rw[vo,o] at y;change θ + -m=e+ord x a+2*ord x R at y
  have ao:p^2=0\/m<= ord x (p^2):=by
   by_cases z:p=0
   .exact Or.inl (by rw[z,zero_pow (by decide:(2:ℕ)≠0)])
   rw[ord_mul x (pow_ne_zero _ z) j,vo] at aq;exact Or.inr (by omega)
  have au:q*r=0\/m<= ord x (q*r):=by
   by_cases z:r=0
   .exact Or.inl (by rw[z,mul_zero])
   rw[ord_mul x (pow_ne_zero _ c) j,ord_pow x c,vo] at ar;rw[ord_mul x (pow_ne_zero _ z) j,ord_pow x z,vo] at av;rw[ord_mul x c z];exact Or.inr (by omega)
  have b:=uhn x (ac ▸ mul_ne_zero (pow_ne_zero _ i) w) ao au;rw[min_self,<-ac,ord_mul x (pow_ne_zero _ i) w,ord_pow x i,o] at b
  have dk:=usS x w (ab.symm ▸ mul_ne_zero ds (pow_ne_zero _ s.1))
   (m-2*e) (by omega)
  rw[ab,ord_mul x ds (pow_ne_zero _ s.1),ord_pow x s.1] at dk;change (m-2*e)-(m-2*e)%2<= d+2*ord x R at dk;rcases ad with e0 | e1
  .by_cases od:m%2=1
   .have ap:=uAVu x t j a0 mp od vo aD
    omega
   .omega
  .omega
 have al (_:m<=θ):θ-1-e<= d:=by
  unfold θ d;omega
 have af (e0:e=0) (qeq:θ=m):θ<= d:=by
  by_cases ax:m%2=0
  .have d0:=usS x ae ds m (by
    rw[ord_mul x c n];change θ+ord x O>= m;omega)
   change m-m%2<= d at d0;omega
  .have am:m%2=1:=by omega
   have mp:0< m:=by omega
   have Bo:=uCIM x t bn (vn mp) i n a0 b0 aD bD mp am
    (aa mp) (o.trans e0) ah of
   unfold θ d at *;omega
 rw[ord_mul x ds Un];exact uCIU e m θ d h ad m0 q0 hb ag al af
end
section
set_option maxHeartbeats 3300000
set_option maxRecDepth 6900
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
private lemma uBlg (x:F) {a b q M f O lam:E}(g:a≠0)(h:b≠0)(l:q≠0)(c:M≠0)(d:O≠0)(o:lam≠0)(j:ord x M=1)(r:ord x O=0)(n:ord x lam=0)(w:1<= ord x q)(v:1<= ord x b)(t:q^2=lam*f+M*O^2)(i:f=a*b/M) :
  ord x a<=1:=by
 have e:lam*f=M*O^2+q^2:=by
  rw[t];linear_combination -(M*O^2)*CharTwo.two_eq_zero (R:=E)
 have m:f≠0:=i.symm ▸ div_ne_zero (mul_ne_zero g h) c
 have k:ord x (M*O^2)=1:=by
  rw[ord_mul x c (pow_ne_zero _ d),ord_pow x d,j,r];norm_num
 have s:ord x (q^2)=2*ord x q:=by rw[ord_pow x l];rfl
 have p:ord x (M*O^2)< ord x (q^2):=by rw[k,s];omega
 have z:=uiJ x (mul_ne_zero c (pow_ne_zero _ d)) (pow_ne_zero _ l) p;have zz:=z.2
 rw[<-e,ord_mul x o m,n,zero_add,i,ord_div x (mul_ne_zero g h) c,
  ord_mul x g h,j,k] at zz
 omega
lemma uCIR (x:F) {a b p q r V M f O g R k U lam:E}(an:a≠0)(bn:b≠0)(i:q≠0)(c:M≠0)(gn:g≠0)(ln:lam≠0)(t:k≠0)(s:U≠0)(gu:ord x g=0)(l0:ord x lam=0)(ds:rationalDerivative (q*O)≠0)(ac:q*V+p=M*a*(g*R)^2)(ae:M^2*k=p^2+q*r)(y:rationalDerivative k=rationalDerivative (q*O)*R^2)(w:M^2*U=r+q*V^2)(ah:f=a*b/M)(qf:q^2=lam*f+M*O^2)(j:ord x M=1)(a0:0<= ord x a)(b1:1<= ord x b)(q0:0<= ord x q)(O0:0<= ord x O)(r2:r=0\/2<= ord x r)(ak:V≠0 -> ord x V<=0 ->
   (p=0\/3<=2*ord x p+ord x V)/\(1<=2*ord x q+ord x V) /\
   (r=0\/5<=2*ord x r+ord x V)) :
  0<= ord x (rationalDerivative (q*O)*U):=by
 let θ:=ord x q;let d:=ord x (rationalDerivative (q*O));let h:=ord x U;have On:O≠0:=fun z=>ds (by rw[z,mul_zero,umm])
 have al:=mul_ne_zero i On;have ad:=ugV x al ds;rw[ord_mul x i On] at ad;change θ+ord x O-(θ+ord x O)%2<= d at ad;rw[ord_mul x ds s];change 0<= d+h;have n:r+q*V^2≠0:=w ▸ mul_ne_zero (pow_ne_zero _ c) s
 have aa:(V=0\/1<= ord x V) -> 0<= d+h:=by
  intro e
  have qV:q*V^2=0\/2<= ord x (q*V^2):=by
   by_cases z:V=0
   .exact Or.inl (by rw[z,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
   rw[ord_mul x i (pow_ne_zero _ z),ord_pow x z];exact Or.inr (by have h:=e.resolve_left z;omega)
  have o:=uhn x n r2 qV;rw[min_self,<-w,ord_mul x (pow_ne_zero _ c) s,ord_pow x c,j] at o;have qz:0<=θ:=q0;change 2<=2+h at o;omega
 by_cases z:V=0
 .exact aa (Or.inl z)
 by_cases o:1<= ord x V
 .exact aa (Or.inr o)
 let m:=-ord x V;have l:ord x V= -m:=by simp only[m,neg_neg]
 have m0:0<= m:=by unfold m;omega
 obtain ⟨pp,qq,rr⟩:=ak z (by omega)
 rw[l] at pp qq rr;change 1<=2*θ+ -m at qq
 have qv:q*V^2=0\/θ-2*m<= ord x (q*V^2):=by
  rw[ord_mul x i (pow_ne_zero _ z),ord_pow x z,l];exact Or.inr (by unfold θ;omega)
 have h0:=uhn x n r2 qv;rw[<-w,ord_mul x (pow_ne_zero _ c) s,ord_pow x c,j] at h0
 have hb:min 0 (θ-2*m-2)<= h:=by
  change min 2 (θ-2*m)<=2+h at h0;rcases le_total (2:ℤ) (θ-2*m) with p|p
  .rw[min_eq_left p] at h0
   rw[min_eq_left (by omega)]
   omega
  .rw[min_eq_right p] at h0
   rw[min_eq_right (by omega)]
   omega
 have ab (extra:ℤ)
   (pPay:p=0\/m+3+extra<=2*ord x p)
   (rPay:r=0\/m+3+extra<=θ+ord x r) :
   m+1+extra<= ord x k:=by
  have a:p^2=0\/m+3+extra<= ord x (p^2):=by
   by_cases pz:p=0
   .exact Or.inl (by rw[pz,zero_pow (by decide:(2:ℕ)≠0)])
   rw[ord_pow x pz];exact Or.inr (by simpa only [Nat.cast_ofNat] using pPay.resolve_left pz)
  have b:q*r=0\/m+3+extra<= ord x (q*r):=by
   by_cases rz:r=0
   .exact Or.inl (by rw[rz,mul_zero])
   rw[ord_mul x i rz];exact Or.inr (rPay.resolve_left rz)
  have e:=uhn x (ae ▸ mul_ne_zero (pow_ne_zero _ c) t) a b;rw[min_self,<-ae,ord_mul x (pow_ne_zero _ c) t,ord_pow x c,j] at e;omega
 have kd (Rn:R≠0):m+1<= d+2*ord x R:=by
  have dz:rationalDerivative k≠0:=y.symm ▸ mul_ne_zero ds (pow_ne_zero _ Rn)
  by_cases af:m%2=0
  .have e:=ab 1 (pp.imp_right (by omega)) (rr.imp_right (by omega))
   have u:=usS x t dz (m+2) (by omega)
   rw[y,ord_mul x ds (pow_ne_zero _ Rn),ord_pow x Rn] at u;change (m+2)-(m+2)%2<= d+2*ord x R at u;omega
  .have e:=ab 0 (pp.imp_right (by omega)) (rr.imp_right (by omega))
   have u:=usS x t dz (m+1) (by omega)
   rw[y,ord_mul x ds (pow_ne_zero _ Rn),ord_pow x Rn] at u;change (m+1)-(m+1)%2<= d+2*ord x R at u;omega
 have ag (r:θ<= m):2*m+2-θ<= d:=by
  have v:p=0\/ord x q+ord x V< ord x p:=by
   rw[l];change p=0\/θ+ -m< ord x p;exact pp.imp_right (by omega)
  obtain ⟨Rn,eq⟩:=uAAp x i z c an gn gu ac v;rw[l,j] at eq;change θ + -m=1+ord x a+2*ord x R at eq;have k:=kd Rn;omega
 have ai (r:m<θ):m+1<= d:=by
  by_cases ao:m+2<=θ
  .omega
  have am:θ=m+1:=by omega
  by_cases ap:1<= ord x O
  .omega
  have aj:ord x O=0:=by omega
  by_cases af:θ%2=0
  .omega
  have la:=uBlg x an bn i c On ln j aj l0 (by change 1<=θ;omega) b1 qf ah
  have v:p=0\/ord x q+ord x V< ord x p:=by
   rw[l];change p=0\/θ+ -m< ord x p;exact pp.imp_right (by omega)
  obtain ⟨Rn,eq⟩:=uAAp x i z c an gn gu ac v;rw[l,j] at eq;change θ+ -m=1+ord x a+2*ord x R at eq;have k:=kd Rn;omega
 exact uCIS m θ d h m0 q0 hb ag ai
lemma uCIT (x:F) {a b p q r V M f O g R k U lam:E}(an:a≠0)(bn:b≠0)(i:q≠0)(c:M≠0)(gn:g≠0)(ln:lam≠0)(v:k≠0)(j:U≠0)(gu:ord x g=0)(l0:ord x lam=0)(ds:rationalDerivative (q*O)≠0)(ag:q*V+p=M*a*(g*R)^2)(ad:M^2*k=p^2+q*r)(ac:rationalDerivative k=rationalDerivative (q*O)*R^2)(t:M^2*U=r+q*V^2)(ak:f=a*b/M)(qf:q^2=lam*f+M*O^2)(l:ord x M=1)(a0:1<= ord x a)(b1:1<= ord x b)(q0:2<= ord x q)(O0:1<= ord x O)(r2:r=0\/4<= ord x r)(ah:V≠0 -> ord x V<=0 ->
   (p=0\/7<=2*ord x p+ord x V)/\(5<=2*ord x q+ord x V) /\
   (r=0\/9<=2*ord x r+ord x V)) :
  4<= ord x (rationalDerivative (q*O)*U):=by
 let θ:=ord x q;let d:=ord x (rationalDerivative (q*O));let h:=ord x U;have On:O≠0:=fun z=>ds (by rw[z,mul_zero,umm])
 have ai:=mul_ne_zero i On;have ab:=ugV x ai ds;rw[ord_mul x i On] at ab;change θ+ord x O-(θ+ord x O)%2<= d at ab;rw[ord_mul x ds j];change 4<= d+h;have n:r+q*V^2≠0:=t ▸ mul_ne_zero (pow_ne_zero _ c) j
 have aa:(V=0\/1<= ord x V) -> 4<= d+h:=by
  intro e
  have qV:q*V^2=0\/4<= ord x (q*V^2):=by
   by_cases z:V=0
   .exact Or.inl (by rw[z,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
   rw[ord_mul x i (pow_ne_zero _ z),ord_pow x z];exact Or.inr (by have h:=e.resolve_left z;omega)
  have o:=uhn x n r2 qV;rw[min_self,<-t,ord_mul x (pow_ne_zero _ c) j,ord_pow x c,l] at o;have qz:2<=θ:=q0;change 4<=2+h at o;omega
 by_cases z:V=0
 .exact aa (Or.inl z)
 by_cases o:1<= ord x V
 .exact aa (Or.inr o)
 let m:=-ord x V;have s:ord x V= -m:=by simp only[m,neg_neg]
 have m0:0<= m:=by unfold m;omega
 obtain ⟨pp,qq,rr⟩:=ah z (by omega)
 rw[s] at pp qq rr;change 5<=2*θ+ -m at qq
 have qv:q*V^2=0\/θ-2*m<= ord x (q*V^2):=by
  rw[ord_mul x i (pow_ne_zero _ z),ord_pow x z,s];exact Or.inr (by unfold θ;omega)
 have h0:=uhn x n r2 qv;rw[<-t,ord_mul x (pow_ne_zero _ c) j,ord_pow x c,l] at h0
 have hb:min 2 (θ-2*m-2)<= h:=by
  change min 4 (θ-2*m)<=2+h at h0;rcases le_total (4:ℤ) (θ-2*m) with p|p
  .rw[min_eq_left p] at h0
   rw[min_eq_left (by omega)]
   omega
  .rw[min_eq_right p] at h0
   rw[min_eq_right (by omega)]
   omega
 have af (extra:ℤ)
   (pPay:p=0\/m+3+extra<=2*ord x p)
   (rPay:r=0\/m+3+extra<=θ+ord x r) :
   m+1+extra<= ord x k:=by
  have a:p^2=0\/m+3+extra<= ord x (p^2):=by
   by_cases w:p=0
   .exact Or.inl (by rw[w,zero_pow (by decide:(2:ℕ)≠0)])
   rw[ord_pow x w];exact Or.inr (by simpa only [Nat.cast_ofNat] using pPay.resolve_left w)
  have b:q*r=0\/m+3+extra<= ord x (q*r):=by
   by_cases y:r=0
   .exact Or.inl (by rw[y,mul_zero])
   rw[ord_mul x i y];exact Or.inr (rPay.resolve_left y)
  have e:=uhn x (ad ▸ mul_ne_zero (pow_ne_zero _ c) v) a b;rw[min_self,<-ad,ord_mul x (pow_ne_zero _ c) v,ord_pow x c,l] at e;omega
 have kd (Rn:R≠0):m+4<= d+2*ord x R:=by
  have dz:rationalDerivative k≠0:=ac.symm ▸ mul_ne_zero ds (pow_ne_zero _ Rn);have e:=af 4 (pp.imp_right (by omega)) (rr.imp_right (by omega))
  have u:=usS x v dz (m+5) (by omega)
  rw[ac,ord_mul x ds (pow_ne_zero _ Rn),ord_pow x Rn] at u;change (m+5)-(m+5)%2<= d+2*ord x R at u;omega
 by_cases aj:θ<= m+2
 .have ae:p=0\/ord x q+ord x V< ord x p:=by
   rw[s];change p=0\/θ+ -m< ord x p;exact pp.imp_right (by omega)
  obtain ⟨Rn,eq⟩:=uAAp x i z c an gn gu ag ae;rw[s,l] at eq;change θ + -m=1+ord x a+2*ord x R at eq;have k1:=kd Rn;rw[min_eq_right (by omega)] at hb
  omega
 .omega
end
end
section
open Polynomial ubY udk ucB
open ujA ubl ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
private lemma nz (p:K[X])(a:p≠0):planeMap p≠0 :=
 fun z=>a ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private lemma uASJ (x:K)(a b:E)(d:a≠0)(n m:ℤ)(h:n<= ord x a)(k:b=0\/m<= ord x b) :
  a*b=0\/n+m<= ord x (a*b):=by
 by_cases c:b=0
 .exact Or.inl (by rw[c,mul_zero])
 rw[ord_mul x d c];exact Or.inr (add_le_add h (k.resolve_left c))
lemma uA9k {D:ubN}(i:I)(l:2<= D.k i)(f:D.gj 1≠0)(p q r:K[X])(p2:p^2=(D.gj 2*D.gj 0).derivative)(m:q^2=(D.gj 2*D.gj 1).derivative)(n:r^2=(D.gj 1*D.gj 0).derivative) :
  let x:=BinaryIRSProfile.domain i;let a:=r+q*(C (D.y i))^2
  a=0\/2<= a.rootMultiplicity x:=by
 let x:=BinaryIRSProfile.domain i;let y:=C (D.y i);let a:=r+q*y^2;let c:=D.f1.eval y;have j:a^2=(D.gj 1*c).derivative:=(urZ p q r y p2 m n).2
 by_cases b:a=0
 .exact Or.inl b
 have h:(D.gj 1*c).derivative≠0:=fun e=>pow_ne_zero _ b (j.trans e)
 have g:c≠0:=fun z=>h (by rw[z,mul_zero,derivative_zero])
 have s:0<(D.gj 1).rootMultiplicity x :=
  (rootMultiplicity_pos f).mpr (upT i l)
 have o:2*D.k i-1<= c.rootMultiplicity x :=
  (le_rootMultiplicity_iff g).mpr (uqS i)
 have d:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero (D.gj 1*c) x h;rw[rootMultiplicity_mul (mul_ne_zero f g),<-j,pow_two,rootMultiplicity_mul (mul_ne_zero b b)] at d;exact Or.inr (by change 2<= a.rootMultiplicity x;omega)
lemma uA9l {D:ubN}(S:ubh D)(i:I)(hi:2<= D.k i)(cap:D.k i<=3)(w:D.gj 1≠0)(p q r:K[X])(n:q≠0)(p2:p^2=(D.gj 2*D.gj 0).derivative)(q2:q^2=(D.gj 2*D.gj 1).derivative)(r2:r^2=(D.gj 1*D.gj 0).derivative)(g:planeValue S+planeMap (C (D.y i))≠0) :
  let x:=BinaryIRSProfile.domain i
  let V:=planeValue S+planeMap (C (D.y i))
  let P:=planeMap (p+q*C (D.y i))
  let Q:=planeMap q
  let R:=planeMap (r+q*(C (D.y i))^2)
  (P=0\/3<=2*ord x P+ord x V) /\
  (1<=2*ord x Q+ord x V) /\
  (R=0\/5<=2*ord x R+ord x V):=by
 let x:=BinaryIRSProfile.domain i
 let y:=C (D.y i)
 let δ:=S.p.comp (X^2)
 let U:=S.R+δ*y
 let V:=planeValue S+planeMap y
 let P:=p+q*y
 let R:=r+q*y^2
 let c:=D.f1.eval y
 have j:δ≠0:=fun z=>S.hp ((uhb _).mp z)
 have v:V=planeMap U/planeMap δ:=by
  unfold V U
  change planeMap S.R/planeMap δ+planeMap y=_
  rw[map_add,map_mul,add_div]
  field_simp[nz _ j]<;>ring
 have un:U≠0:=fun z=>g (by change V=0;rw[v,z,map_zero,zero_div])
 have ah:(X-C x)^8∣y-C (D.y i):=by
  unfold y
  rw[sub_self]
  exact dvd_zero _
 obtain ⟨dc,db,da⟩:=u0q S i (by omega) y derivative_C ah
 obtain ⟨ps,rs⟩:=urZ p q r y p2 q2 r2
 have bs:0<(D.gj 1).rootMultiplicity x :=
  (rootMultiplicity_pos w).mpr (upT i hi)
 have f (a u:K[X]) (un:u≠0) (u2:u^2=(a*c).derivative):c≠0 :=
  fun z=>pow_ne_zero _ un (by rw[u2,z,mul_zero,derivative_zero])
 have s (f:c≠0):2*D.k i-1<= c.rootMultiplicity x :=
  (le_rootMultiplicity_iff f).mpr (uqS i)
 have ab:planeMap P=0\/3<=2*ord x (planeMap P)+ord x V:=by
  by_cases l:P=0
  .exact Or.inl (by rw[l,map_zero])
  have m:=uw6 x (D.gj 2) c U δ P (2*D.k i-4) (2*D.k i)
   un j l ps da dc
  rw[<-v] at m
  have h:=s (f (D.gj 2) P l ps)
  right
  rw[ord_algebraMap]
  apply le_trans _ m
  apply le_min<;>omega
 have ae:planeMap R=0\/5<=2*ord x (planeMap R)+ord x V:=by
  by_cases o:R=0
  .exact Or.inl (by rw[o,map_zero])
  have m:=uw6 x (D.gj 1) c U δ R (2*D.k i-2) (2*D.k i)
   un j o rs db dc
  rw[<-v] at m
  have h:=s (f (D.gj 1) R o rs)
  right
  rw[ord_algebraMap]
  apply le_trans _ m
  apply le_min<;>omega
 have ad:1<=2*ord x (planeMap q)+ord x V:=by
  let a:=planeMap (D.gj 2)
  let b:=planeMap (D.gj 1)
  let d:=rationalDerivative (a*V)
  let e:=rationalDerivative (b*V)
  have eq:(planeMap q)^2*V=a*e+b*d:=uAiy S q q2 (D.y i)
  have en:(planeMap q)^2*V≠0:=mul_ne_zero (pow_ne_zero _ (nz _ n)) g
  obtain ⟨ac,bc⟩:=u4x S i cap
  have aa:0<= ord x a:=by change 0<= ord x (planeMap (D.gj 2));rw[ord_algebraMap];positivity
  have bb:1<= ord x b:=by change 1<= ord x (planeMap (D.gj 1));rw[ord_algebraMap];omega
  have af:d=0\/0<= ord x d :=
   ac.imp_right ((by positivity:(0:ℤ)<=↑(2*D.k i-4:ℕ)).trans ·)
  have ag:e=0\/2<= ord x e:=by
   have r:(2:ℤ)<=↑(2*D.k i-2:ℕ):=by omega
   exact bc.imp_right (r.trans ·)
  have t:=uhn x (eq ▸ en)
   (uASJ x a e (nz _ D.ucc) 0 2 aa ag)
   (uASJ x b d (nz _ w) 1 0 bb af)
  rw[<-eq,ord_mul x (pow_ne_zero _ (nz _ n)) g,ord_pow x (nz _ n)] at t
  exact t
 exact ⟨ab,ad,ae⟩
lemma uAiu {D:ubN}(i:I)(s:D.k i=3)(f:D.gj 1≠0)(p q r:K[X])(p2:p^2=(D.gj 2*D.gj 0).derivative)(m:q^2=(D.gj 2*D.gj 1).derivative)(n:r^2=(D.gj 1*D.gj 0).derivative) :
  let x:=BinaryIRSProfile.domain i;let a:=r+q*(C (D.y i))^2
  a=0\/4<= a.rootMultiplicity x:=by
 let x:=BinaryIRSProfile.domain i;let y:=C (D.y i);let a:=r+q*y^2;let c:=D.f1.eval y;have l:a^2=(D.gj 1*c).derivative:=(urZ p q r y p2 m n).2
 by_cases b:a=0
 .exact Or.inl b
 have j:(D.gj 1*c).derivative≠0:=fun e=>pow_ne_zero _ b (l.trans e)
 have g:c≠0:=fun z=>j (by rw[z,mul_zero,derivative_zero])
 have t:3<=(D.gj 1).rootMultiplicity x:=by
  have h:=(le_rootMultiplicity_iff f).mpr (ujA.ul2 i);change 2*D.k i-3<=(D.gj 1).rootMultiplicity x at h;omega
 have o:5<= c.rootMultiplicity x:=by
  have h:=(le_rootMultiplicity_iff g).mpr (uqS i);change 2*D.k i-1<= c.rootMultiplicity x at h;omega
 have d:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero (D.gj 1*c) x j;rw[rootMultiplicity_mul (mul_ne_zero f g),<-l,pow_two,rootMultiplicity_mul (mul_ne_zero b b)] at d;exact Or.inr (by change 4<= a.rootMultiplicity x;omega)
lemma uA9m {D:ubN}(S:ubh D)(i:I)(ak:D.k i=3)(w:D.gj 1≠0)(p q r:K[X])(n:q≠0)(p2:p^2=(D.gj 2*D.gj 0).derivative)(q2:q^2=(D.gj 2*D.gj 1).derivative)(r2:r^2=(D.gj 1*D.gj 0).derivative)(g:planeValue S+planeMap (C (D.y i))≠0) :
  let x:=BinaryIRSProfile.domain i
  let V:=planeValue S+planeMap (C (D.y i))
  let P:=planeMap (p+q*C (D.y i))
  let Q:=planeMap q
  let R:=planeMap (r+q*(C (D.y i))^2)
  (P=0\/7<=2*ord x P+ord x V) /\
  (5<=2*ord x Q+ord x V) /\
  (R=0\/9<=2*ord x R+ord x V):=by
 let x:=BinaryIRSProfile.domain i
 let y:=C (D.y i)
 let δ:=S.p.comp (X^2)
 let U:=S.R+δ*y
 let V:=planeValue S+planeMap y
 let P:=p+q*y
 let R:=r+q*y^2
 let c:=D.f1.eval y
 have j:δ≠0:=fun z=>S.hp ((uhb _).mp z)
 have v:V=planeMap U/planeMap δ:=by
  unfold V U
  change planeMap S.R/planeMap δ+planeMap y=_
  rw[map_add,map_mul,add_div]
  field_simp[nz _ j]
 have un:U≠0:=fun z=>g (by change V=0;rw[v,z,map_zero,zero_div])
 have ah:(X-C x)^8∣y-C (D.y i):=by
  unfold y
  rw[sub_self]
  exact dvd_zero _
 obtain ⟨dc,db,da⟩:=u0q S i (by omega) y derivative_C ah
 obtain ⟨ps,rs⟩:=urZ p q r y p2 q2 r2
 have ai:1<=(D.gj 2).rootMultiplicity x:=by
  have h:=(le_rootMultiplicity_iff D.ucc).mpr (D.utB i)
  change 2*D.k i-5<=(D.gj 2).rootMultiplicity x at h
  omega
 have aj:3<=(D.gj 1).rootMultiplicity x:=by
  have h:=(le_rootMultiplicity_iff w).mpr (ujA.ul2 i)
  change 2*D.k i-3<=(D.gj 1).rootMultiplicity x at h
  omega
 have f (a u:K[X]) (un:u≠0) (u2:u^2=(a*c).derivative):c≠0 :=
  fun z=>pow_ne_zero _ un (by rw[u2,z,mul_zero,derivative_zero])
 have s (f:c≠0):5<= c.rootMultiplicity x:=by
  have h:=(le_rootMultiplicity_iff f).mpr (uqS i)
  change 2*D.k i-1<= c.rootMultiplicity x at h
  omega
 have ab:planeMap P=0\/7<=2*ord x (planeMap P)+ord x V:=by
  by_cases l:P=0
  .exact Or.inl (by rw[l,map_zero])
  have m:=uw6 x (D.gj 2) c U δ P (2*D.k i-4) (2*D.k i)
   un j l ps da dc
  rw[<-v] at m
  have h:=s (f (D.gj 2) P l ps)
  right
  rw[ord_algebraMap]
  apply le_trans _ m
  apply le_min<;>omega
 have ae:planeMap R=0\/9<=2*ord x (planeMap R)+ord x V:=by
  by_cases o:R=0
  .exact Or.inl (by rw[o,map_zero])
  have m:=uw6 x (D.gj 1) c U δ R (2*D.k i-2) (2*D.k i)
   un j o rs db dc
  rw[<-v] at m
  have h:=s (f (D.gj 1) R o rs)
  right
  rw[ord_algebraMap]
  apply le_trans _ m
  apply le_min<;>omega
 have ad:5<=2*ord x (planeMap q)+ord x V:=by
  let a:=planeMap (D.gj 2)
  let b:=planeMap (D.gj 1)
  let d:=rationalDerivative (a*V)
  let e:=rationalDerivative (b*V)
  have eq:(planeMap q)^2*V=a*e+b*d:=uAiy S q q2 (D.y i)
  have en:(planeMap q)^2*V≠0:=mul_ne_zero (pow_ne_zero _ (nz _ n)) g
  obtain ⟨ac,bc⟩:=u4x S i (by omega)
  have aa:1<= ord x a:=by change 1<= ord x (planeMap (D.gj 2));rw[ord_algebraMap];omega
  have bb:3<= ord x b:=by change 3<= ord x (planeMap (D.gj 1));rw[ord_algebraMap];omega
  have af:d=0\/2<= ord x d:=by
   have r:(2:ℤ)<=↑(2*D.k i-4:ℕ):=by omega
   exact ac.imp_right (r.trans ·)
  have ag:e=0\/4<= ord x e:=by
   have r:(4:ℤ)<=↑(2*D.k i-2:ℕ):=by omega
   exact bc.imp_right (r.trans ·)
  have t:=uhn x (eq ▸ en)
   (uASJ x a e (nz _ D.ucc) 1 4 aa ag)
   (uASJ x b d (nz _ w) 3 2 bb af)
  rw[<-eq,ord_mul x (pow_ne_zero _ (nz _ n)) g,ord_pow x (nz _ n)] at t
  exact t
 exact ⟨ab,ad,ae⟩

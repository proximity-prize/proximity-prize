import ProximityPrize.SubmissionBinaryLower.B6401ContactKerD
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 800000
namespace ProximityPrize.SubmissionBinaryLower
namespace ubw
open Polynomial ubi
open scoped BigOperators
def ulV (wY W s:ℕ):Finset (ℕ × ℕ × ℕ × ℕ):=
 (Finset.range (s+1)).biUnion fun k=>
  (Finset.range 2).biUnion fun r=>
   if k+r<=s then
    let c:=k*(wY-1)+r*wY
    if c<=W then
     let d:=W-c;let e:=d/(2*wY)
     (Finset.range (e+1)).biUnion fun b=>
      (Finset.range ((d-2*b*wY)/2+1)).image fun a=> (k,r,b,a)
    else ∅
   else ∅
abbrev KerDIdx (wY W s:ℕ):={ e:ℕ × ℕ × ℕ × ℕ // e∈ulV wY W s }
lemma uew (wY W s:ℕ)(e:0<wY)(k r b a:ℕ):
  (k,r,b,a)∈ulV wY W s ↔
   r<2/\k+r<=s/\k*(wY-1)+r*wY+2*b*wY+2*a<=W:=by
 unfold ulV;simp only[Finset.mem_biUnion,Finset.mem_range,Finset.mem_image,Prod.mk.injEq];constructor
 .rintro ⟨k',hk',r',hr',hmem⟩
  split_ifs at hmem with hkr hcost
  .simp only[Finset.mem_biUnion,Finset.mem_range,Finset.mem_image,Prod.mk.injEq] at hmem
   rcases hmem with ⟨b',hb',a',ha',rfl,rfl,rfl,rfl⟩;refine ⟨hr',hkr,?_⟩
   have d:2*b'*wY<=W-(k'*(wY-1)+r'*wY):=by
    have h1:b'*(2*wY)<=((W-(k'*(wY-1)+r'*wY))/(2*wY))*(2*wY):=
     Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp hb')
    have h2:=Nat.div_mul_le_self (W-(k'*(wY-1)+r'*wY)) (2*wY);linarith
   omega
  .simp at hmem
  .simp at hmem
 .rintro ⟨hr,hkr,hle⟩
  refine ⟨k,by omega,r,hr,?_⟩
  have hcost:k*(wY-1)+r*wY<=W:=by omega
  simp only[hkr,↓reduceIte,hcost];simp only[Finset.mem_biUnion,Finset.mem_range,Finset.mem_image,Prod.mk.injEq]
  have hb:b<(W-(k*(wY-1)+r*wY))/(2*wY)+1:=by
   have:b*(2*wY)<=W-(k*(wY-1)+r*wY):=by
    have c:b*(2*wY)=2*b*wY:=by ring
    omega
   have:=(Nat.le_div_iff_mul_le (by omega:0<2*wY)).mpr this
   omega
  have ha:a<(W-(k*(wY-1)+r*wY)-2*b*wY)/2+1:=by omega
  exact ⟨b,hb,a,ha,by simp⟩
lemma u6Q (wY W s:ℕ)(d:0<wY):
  (ulV wY W s).card=udw wY W s:=by
 unfold ulV udw;rw[Finset.card_biUnion]
 .apply Finset.sum_congr rfl
  intro k _;rw[Finset.card_biUnion]
  .apply Finset.sum_congr rfl
   intro r _
   by_cases c:k+r<=s
   .simp only[c,↓reduceIte]
    by_cases a:k*(wY-1)+r*wY<=W
    .simp only[a,↓reduceIte]
     rw[Finset.card_biUnion]
     .trans ∑ b∈Finset.range ((W-(k*(wY-1)+r*wY))/(2*wY)+1),
        ((W-(k*(wY-1)+r*wY)-2*b*wY)/2+1)
      .apply Finset.sum_congr rfl
       intro b _;rw[Finset.card_image_of_injective]
       .exact Finset.card_range _
       .intro f a2 h;exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2
      .exact uAXZ wY (W-(k*(wY-1)+r*wY)) d
     .intro g _ b2 _ hne
      dsimp only[Function.onFun];rw[Finset.disjoint_left];intro x hx1 hx2;simp only[Finset.mem_image] at hx1 hx2;rcases hx1 with ⟨_,_,rfl⟩;rcases hx2 with ⟨_,_,h⟩;exact hne (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1.symm
    .simp[a]
   .simp[c]
  .intro e _ r2 _ hne
   dsimp only[Function.onFun];rw[Finset.disjoint_left];intro x hx1 hx2;split_ifs at hx1<;>[skip;simp at hx1;simp at hx1]
   split_ifs at hx2<;>[skip;simp at hx2;simp at hx2]
   simp only[Finset.mem_biUnion,Finset.mem_image] at hx1 hx2;rcases hx1 with ⟨_,_,_,_,rfl⟩;rcases hx2 with ⟨_,_,_,_,h⟩;exact hne (Prod.mk.inj (Prod.mk.inj h).2).1.symm
 .intro i _ k2 _ hne
  dsimp only[Function.onFun];rw[Finset.disjoint_left];intro x hx1 hx2;simp only[Finset.mem_biUnion] at hx1 hx2;rcases hx1 with ⟨e,_,hx1⟩;rcases hx2 with ⟨r2,_,hx2⟩;split_ifs at hx1<;>[skip;simp at hx1;simp at hx1]
  split_ifs at hx2<;>[skip;simp at hx2;simp at hx2]
  simp only[Finset.mem_biUnion,Finset.mem_image] at hx1 hx2;rcases hx1 with ⟨_,_,_,_,rfl⟩;rcases hx2 with ⟨_,_,_,_,h⟩;exact hne (Prod.mk.inj h).1.symm
lemma u3u (wY W s:ℕ)(a:0<wY):
  Fintype.card (KerDIdx wY W s)=udw wY W s:=by
 rw[Fintype.card_coe,u6Q wY W s a]
section ContactBasis
variable {A:Type*} [CommRing A]
noncomputable def cC (a:A):ContactPoly A:=C (C (C a))
noncomputable def cX:ContactPoly A:=C (C X)
noncomputable def cY:ContactPoly A:=C X
noncomputable def cR:ContactPoly A:=X
lemma coeff_cC (a:A)(k j i:ℕ):
  (((cC a).coeff k).coeff j).coeff i=if k=0/\j=0/\i=0 then a else 0:=by
 unfold cC
 by_cases d:k=0<;>by_cases c:j=0<;>by_cases b:i=0 <;>
  simp[d,c,b,coeff_C]
lemma coeff_cX (k j i:ℕ):
  (((cX:ContactPoly A).coeff k).coeff j).coeff i=if k=0/\j=0/\i=1 then 1 else 0:=by
 unfold cX
 by_cases c:k=0<;>by_cases b:j=0<;>by_cases a:i=1 <;>
  simp[c,b,a,coeff_C,coeff_X,eq_comm]
lemma coeff_cY (k j i:ℕ):
  (((cY:ContactPoly A).coeff k).coeff j).coeff i=if k=0/\j=1/\i=0 then 1 else 0:=by
 unfold cY
 by_cases c:k=0<;>by_cases b:j=1<;>by_cases a:i=0 <;>
  simp[c,b,a,coeff_C,coeff_X,coeff_one,eq_comm]
lemma coeff_cR (k j i:ℕ):
  (((cR:ContactPoly A).coeff k).coeff j).coeff i=if k=1/\j=0/\i=0 then 1 else 0:=by
 unfold cR
 by_cases c:k=1<;>by_cases b:j=0<;>by_cases a:i=0 <;>
  simp[c,b,a,coeff_C,coeff_X,coeff_one,eq_comm]
lemma uASp (a:A):contactDeriv (cC a)=0:=by
 ext k j i;rw[uhv,coeff_add,coeff_add,coeff_dXBi,coeff_derivative]
 have h1:(((cC a).coeff k).coeff j).coeff (i+1)=0:=by rw[coeff_cC];simp
 rw[h1,zero_mul,zero_add]
 cases k with
 | zero=> simp only[↓reduceIte,coeff_zero]
 | succ k'=>
   simp only[Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,coeff_derivative];rw[show ((j:Polynomial A)+1)=C ((j:A)+1) by simp,coeff_mul_C]
   have h2:(((cC a).coeff k').coeff (j+1)).coeff i=0:=by rw[coeff_cC];simp
   rw[h2,zero_mul,coeff_zero,coeff_zero,coeff_zero]
lemma uBhU:contactDeriv (cX:ContactPoly A)=1:=by
 ext k j i;rw[uhv,coeff_add,coeff_add,coeff_dXBi,coeff_derivative]
 have h2:(if k=0 then (0:BiPoly A) else ((cX:ContactPoly A).coeff (k-1)).derivative).coeff j=0:=by
  cases k with
  | zero=> simp
  | succ k'=>
    ext i';simp only[Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,coeff_derivative,coeff_zero];rw[show ((j:Polynomial A)+1)=C ((j:A)+1) by simp,coeff_mul_C,coeff_cX];simp
 rw[h2,coeff_zero,add_zero,coeff_cX]
 change (if k=0/\j=0/\i+1=1 then (1:A) else 0)*((i:A)+1) =
  (((cC (1:A)).coeff k).coeff j).coeff i
 rw[coeff_cC]
 by_cases c:k=0<;>by_cases b:j=0<;>by_cases a:i=0 <;>
  simp[c,b,a]
lemma uAsF:contactDeriv (cY:ContactPoly A)=cR:=by
 ext k j i;rw[uhv,coeff_add,coeff_add,coeff_dXBi,coeff_derivative];have h1:(((cY:ContactPoly A).coeff k).coeff j).coeff (i+1)=0:=by rw[coeff_cY];simp
 rw[h1,zero_mul,zero_add,coeff_cR]
 cases k with
 | zero=> simp
 | succ k'=>
   simp only[Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,coeff_derivative];rw[show ((j:Polynomial A)+1)=C ((j:A)+1) by simp,coeff_mul_C,coeff_cY]
   by_cases c:k'=0<;>by_cases b:j=0<;>by_cases a:i=0 <;>
    simp[c,b,a]
lemma uAci:contactDeriv (cR:ContactPoly A)=0:=by
 ext k j i;rw[uhv,coeff_add,coeff_add,coeff_dXBi,coeff_derivative,coeff_zero];have h1:(((cR:ContactPoly A).coeff k).coeff j).coeff (i+1)=0:=by rw[coeff_cR];simp
 rw[h1,zero_mul,zero_add]
 cases k with
 | zero=> simp
 | succ k'=>
   simp only[Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,coeff_derivative];rw[show ((j:Polynomial A)+1)=C ((j:A)+1) by simp,coeff_mul_C]
   have h2:(((cR:ContactPoly A).coeff k').coeff (j+1)).coeff i=0:=by rw[coeff_cR];simp
   rw[h2,zero_mul,coeff_zero,coeff_zero]
lemma uAck [CharP A 2](P:ContactPoly A):contactDeriv (P^2)=0:=by
 rw[sq,urS]
 have h2:(2:ContactPoly A)=0:=by
  ext k j i;rw[show (2:ContactPoly A)=cC 2 by rfl,coeff_cC,coeff_zero]
  split_ifs<;>simp[CharTwo.two_eq_zero]
 calc
  contactDeriv P*P+P*contactDeriv P
   = (2:ContactPoly A)*(P*contactDeriv P):=by ring
  _=0:=by rw[h2,zero_mul]
lemma uBhT [CharP A 2]:
  contactDeriv ((cY:ContactPoly A)+cX*cR)=0:=by
 rw[u37,urS,uAsF,uBhU,uAci]
 have h2:(2:ContactPoly A)=0:=by
  ext k j i;rw[show (2:ContactPoly A)=cC 2 by rfl,coeff_cC,coeff_zero]
  split_ifs<;>simp[CharTwo.two_eq_zero]
 calc
  cR+(1*cR+cX*0)=(2:ContactPoly A)*cR:=by ring
  _=0:=by rw[h2,zero_mul]
lemma uAAN (P:ContactPoly A)(n:ℕ)(a:contactDeriv P=0):
  contactDeriv (P^n)=0:=by
 induction n with
 | zero=>
   rw[pow_zero];exact uASp 1
 | succ n ih=>
   rw[pow_succ,urS,ih,a,zero_mul,mul_zero,add_zero]
noncomputable def ucS (e:ℕ × ℕ × ℕ × ℕ):ContactPoly A:=
 cR^e.1*(cY+cX*cR)^e.2.1*(cX^2)^e.2.2.2*(cY^2)^e.2.2.1
lemma uAcj [CharP A 2](e:ℕ × ℕ × ℕ × ℕ):
  contactDeriv (ucS (A:=A) e)=0:=by
 unfold ucS;have h1:contactDeriv (cR (A:=A)^e.1)=0:=uAAN _ _ uAci
 have h2:contactDeriv ((cY (A:=A)+cX*cR)^e.2.1)=0:=
  uAAN _ _ uBhT
 have h3:contactDeriv ((cX (A:=A)^2)^e.2.2.2)=0:=
  uAAN _ _ (uAck cX)
 have h4:contactDeriv ((cY (A:=A)^2)^e.2.2.1)=0:=
  uAAN _ _ (uAck cY)
 simp[urS,h1,h2,h3,h4]
lemma uAas (k r b a:ℕ)(x:r<2)(c e d:ℕ):
  (((ucS (A:=A) (k,r,b,a)).coeff c).coeff e).coeff d =
   if r=0 then
    (if c=k/\e=2*b/\d=2*a then 1 else 0)
   else
    (if (c=k/\e=2*b+1/\d=2*a) \/
      (c=k+1/\e=2*b/\d=2*a+1) then 1 else 0):=by
 have g: ∀ (m n l:ℕ),
   (cR (A:=A)^m*cY^n*cX^l)=monomial m (monomial n (monomial l 1)):=by
  intro m n l;unfold cR cY cX
  rw[<- C_mul_X_pow_eq_monomial,<- C_mul_X_pow_eq_monomial,<- C_mul_X_pow_eq_monomial,
   map_one,one_mul,map_mul,map_pow,map_pow,map_pow]
  ring
 have s:r=0\/r=1:=by omega
 rcases s with rfl | rfl
 .have i:ucS (A:=A) (k,0,b,a) =
    cR^k*cY^(2*b)*cX^(2*a):=by
   unfold ucS;rw[pow_zero,mul_one,<- pow_mul,<- pow_mul];ring
  rw[i,g];simp only[↓reduceIte,coeff_monomial]
  by_cases h1:c=k<;>by_cases h2:e=2*b<;>by_cases h3:d=2*a <;>
   simp[h1,h2,h3,eq_comm]
 .have i:ucS (A:=A) (k,1,b,a) =
    cR^k*cY^(2*b+1)*cX^(2*a) +
    cR^(k+1)*cY^(2*b)*cX^(2*a+1):=by
   unfold ucS;rw[pow_one,<- pow_mul,<- pow_mul]
   have t:(cX:ContactPoly A)^(2*a+1)=cX*cX^(2*a):=by rw[pow_succ']
   have v:(cY:ContactPoly A)^(2*b+1)=cY*cY^(2*b):=by rw[pow_succ']
   have w:(cR:ContactPoly A)^(k+1)=cR*cR^k:=by rw[pow_succ']
   rw[t,v,w];ring
  rw[i,g,g,coeff_add,coeff_add,coeff_add];simp only[one_ne_zero,↓reduceIte]
  by_cases o:c=k/\e=2*b+1/\d=2*a
  .rcases o with ⟨rfl,rfl,rfl⟩
   have j: ¬ (c+1=c):=by omega
   simp[coeff_monomial,j]
  .by_cases p:c=k+1/\e=2*b/\d=2*a+1
   .rcases p with ⟨rfl,rfl,rfl⟩
    have j: ¬ (k=k+1):=by omega
    simp[coeff_monomial,j]
   .simp only[o,p,or_self,↓reduceIte]
    have h1:(((monomial k (monomial (2*b+1) (monomial (2*a) (1:A)))).coeff c).coeff e).coeff d=0:=by
     by_cases hk:k=c
     .subst hk
      by_cases f:2*b+1=e
      .subst f
       have q:2*a≠d:=fun h=> o ⟨rfl,rfl,h.symm⟩
       simp[coeff_monomial,q]
      .simp[coeff_monomial,f]
     .simp[coeff_monomial,hk]
    have h2:(((monomial (k+1) (monomial (2*b) (monomial (2*a+1) (1:A)))).coeff c).coeff e).coeff d=0:=by
     by_cases hk:k+1=c
     .subst hk
      by_cases f:2*b=e
      .subst f
       have q:2*a+1≠d:=fun h=> p ⟨rfl,rfl,h.symm⟩
       simp[coeff_monomial,q]
      .simp[coeff_monomial,f]
     .simp[coeff_monomial,hk]
    rw[h1,h2,add_zero]
lemma uha {wY W s:ℕ}(t:0<wY)(c:KerDIdx wY W s→A)(g f d:ℕ):
  (((∑ e:KerDIdx wY W s,cC (c e)*ucS e.1).coeff g).coeff f).coeff d =
   if f % 2=0/\d % 2=0 then
    if h:(g,0,f/2,d/2)∈ulV wY W s then c ⟨_,h⟩ else 0
   else if f % 2=1/\d % 2=0 then
    if h:(g,1,f/2,d/2)∈ulV wY W s then c ⟨_,h⟩ else 0
   else if f % 2=0/\d % 2=1/\0<g then
    if h:(g - 1,1,f/2,d/2)∈ulV wY W s then c ⟨_,h⟩ else 0
   else 0:=by
 classical
 have p: ∀ (a:A) (P:ContactPoly A) (k j i:ℕ),
   (((cC a*P).coeff k).coeff j).coeff i=a*(((P.coeff k).coeff j).coeff i):=by
  intro a P k j i;unfold cC;simp[coeff_C_mul]
 rw[udi,udi,udi]
 simp_rw[p]
 have o: ∀ e:KerDIdx wY W s,
   c e*(((ucS (A:=A) e.1).coeff g).coeff f).coeff d =
   if (e.1.2.1=0/\g=e.1.1/\f=2*e.1.2.2.1/\d=2*e.1.2.2.2) \/
     (e.1.2.1=1/\((g=e.1.1/\f=2*e.1.2.2.1+1/\d=2*e.1.2.2.2) \/
             (g=e.1.1+1/\f=2*e.1.2.2.1/\d=2*e.1.2.2.2+1))) then c e else 0:=by
  intro ⟨⟨k,r,b,a⟩,he⟩;have v:=((uew wY W s t k r b a).mp he).1;rw[uAas k r b a v];have q:r=0\/r=1:=by omega
  rcases q with rfl | rfl <;>
   simp only[↓reduceIte,one_ne_zero,zero_ne_one,false_and,true_and,false_or,or_false] <;>
   split_ifs<;>simp
 simp_rw[o]
 by_cases m:f % 2=0/\d % 2=0
 .simp only[m,↓reduceIte]
  rcases m with ⟨hj,hi⟩
  by_cases l:(g,0,f/2,d/2)∈ulV wY W s
  .rw[dif_pos l,Finset.sum_eq_single ⟨(g,0,f/2,d/2),l⟩]
   .simp;omega
   .intro ⟨⟨k,r,b,a⟩,he⟩ _ hne
    split_ifs with hcond
    .exfalso;apply hne;apply Subtype.ext
     rcases hcond with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩⟩ <;>
      [simp;omega;omega]
    .rfl
   .intro h;exact absurd (Finset.mem_univ _) h
  .rw[dif_neg l]
   apply Finset.sum_eq_zero;intro ⟨⟨k,r,b,a⟩,he⟩ _;split_ifs with hcond
   .exfalso;apply l
    rcases hcond with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩⟩
    .simpa using he
    .omega
    .omega
   .rfl
 .simp only[m,↓reduceIte]
  by_cases h10:f % 2=1/\d % 2=0
  .simp only[h10,↓reduceIte]
   rcases h10 with ⟨hj,hi⟩
   by_cases l:(g,1,f/2,d/2)∈ulV wY W s
   .rw[dif_pos l,Finset.sum_eq_single ⟨(g,1,f/2,d/2),l⟩]
    .simp;omega
    .intro ⟨⟨k,r,b,a⟩,he⟩ _ hne
     split_ifs with hcond
     .exfalso;apply hne;apply Subtype.ext
      rcases hcond with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩⟩ <;>
       [omega;(ext<;>dsimp<;>omega);omega]
     .rfl
    .intro h;exact absurd (Finset.mem_univ _) h
   .rw[dif_neg l]
    apply Finset.sum_eq_zero;intro ⟨⟨k,r,b,a⟩,he⟩ _;split_ifs with hcond
    .exfalso;apply l
     rcases hcond with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩⟩
     .omega
     .have:(2*b+1)/2=b:=by omega
      have:(2*a)/2=a:=by omega
      simpa [*] using he
     .omega
    .rfl
  .simp only[h10,↓reduceIte]
   by_cases n:f % 2=0/\d % 2=1/\0<g
   .simp only[n,↓reduceIte]
    rcases n with ⟨hj,hi,hk⟩
    by_cases l:(g - 1,1,f/2,d/2)∈ulV wY W s
    .rw[dif_pos l,Finset.sum_eq_single ⟨(g - 1,1,f/2,d/2),l⟩]
     .simp;omega
     .intro ⟨⟨k,r,b,a⟩,he⟩ _ hne
      split_ifs with hcond
      .exfalso;apply hne;apply Subtype.ext
       rcases hcond with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩⟩ <;>
        [omega;omega;(ext<;>dsimp<;>omega)]
      .rfl
     .intro h;exact absurd (Finset.mem_univ _) h
    .rw[dif_neg l]
     apply Finset.sum_eq_zero;intro ⟨⟨k,r,b,a⟩,he⟩ _;split_ifs with hcond
     .exfalso;apply l
      rcases hcond with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩⟩
      .omega
      .omega
      .have h1:k+1-1=k:=by omega
       have h2:(2*b)/2=b:=by omega
       have h3:(2*a+1)/2=a:=by omega
       simpa [h1,h2,h3] using he
     .rfl
   .simp only[n,↓reduceIte]
    apply Finset.sum_eq_zero;intro ⟨⟨k,r,b,a⟩,he⟩ _;split_ifs with hcond
    .exfalso
     rcases hcond with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩⟩ <;>
      omega
    .rfl
lemma upr [CharP A 2] {wY W s:ℕ}(aw:1<=wY)(Q:ContactPoly A):
  (contactDeriv Q=0/\Q.natDegree<=s/\wdeg wY Q<=W) ↔
   ∃! c:KerDIdx wY W s→A,Q = ∑ e:KerDIdx wY W s,cC (c e)*ucS e.1:=by
 have d:0<wY:=by omega
 have an: ∀ c1 c2:KerDIdx wY W s→A,
   (∑ e,cC (c1 e)*ucS (A:=A) e.1)=(∑ e,cC (c2 e)*ucS e.1)->c1=c2:=by
  intro c1 c2 heq
  funext ⟨⟨k,r,b,a⟩,he⟩
  have hr:=((uew wY W s d k r b a).mp he).1
  have aq:r=0\/r=1:=by omega
  rcases aq with rfl | rfl
  .have h:=congrArg (fun P:ContactPoly A=> ((P.coeff k).coeff (2*b)).coeff (2*a)) heq
   rw[uha d,uha d] at h
   simpa [he] using h
  .have h:=congrArg (fun P:ContactPoly A=> ((P.coeff k).coeff (2*b+1)).coeff (2*a)) heq
   rw[uha d,uha d] at h
   have ak:(2*b+1) % 2=1:=by omega
   have al:(2*a) % 2=0:=by omega
   have ai:(2*b+1)/2=b:=by omega
   have aj:(2*a)/2=a:=by omega
   simpa [ak,al,ai,aj,he] using h
 constructor
 .rintro ⟨hDQ,hdeg,hw⟩
  let c:KerDIdx wY W s→A:=fun ⟨⟨k,r,b,a⟩,_⟩=>
   if r=0 then ((Q.coeff k).coeff (2*b)).coeff (2*a)
   else ((Q.coeff k).coeff (2*b+1)).coeff (2*a)
  have ad:Q = ∑ e:KerDIdx wY W s,cC (c e)*ucS e.1:=by
   have aa: ∀ k j i,
     ((Q.coeff k).coeff j).coeff (i+1)*((i+1:ℕ):A) +
     (if k=0 then 0 else ((Q.coeff (k-1)).coeff (j+1)).coeff i*((j+1:ℕ):A))=0:=by
    intro k j i
    have h:=congrArg (fun P:ContactPoly A=> ((P.coeff k).coeff j).coeff i) hDQ
    rw[uhv,coeff_add,coeff_add,coeff_dXBi,coeff_derivative,coeff_zero] at h
    cases k with
    | zero=> simpa using h
    | succ k'=>
      simp only[Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,coeff_derivative] at h
      rw[show ((j:Polynomial A)+1)=C ((j:A)+1) by simp,coeff_mul_C] at h
      simpa [Nat.cast_add,Nat.cast_one] using h
   have q: ∀ (a:A) (n:ℕ),n % 2=1→a*(n:A)=a:=by
    intro a n hn
    have:(n:A)=1:=by
     rw[show n=2*(n/2)+1 by omega]
     push_cast;simp[CharTwo.two_eq_zero]
    rw[this,mul_one]
   have af: ∀ (a:A) (n:ℕ),n % 2=0→a*(n:A)=0:=by
    intro a n hn
    have:(n:A)=0:=by
     rw[show n=2*(n/2) by omega]
     push_cast;simp[CharTwo.two_eq_zero]
    rw[this,mul_zero]
   have h11: ∀ k j i,j % 2=1→i % 2=1->((Q.coeff k).coeff j).coeff i=0:=by
    intro k j i hj hi
    have h:=aa (k+1) (j-1) i
    have y:(i+1) % 2=0:=by omega
    have z:j-1+1=j:=by omega
    simp only[Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,z] at h
    rw[af _ _ y,zero_add,q _ _ hj] at h
    exact h
   have ah: ∀ j i,j % 2=0→i % 2=1->((Q.coeff 0).coeff j).coeff i=0:=by
    intro j i _ hi
    have h:=aa 0 j (i-1)
    have y:i-1+1=i:=by omega
    simp only[↓reduceIte,add_zero,y] at h
    rw[q _ _ hi] at h
    exact h
   have ab: ∀ k j i,0<k->j % 2=0→i % 2=1 ->
     ((Q.coeff k).coeff j).coeff i=((Q.coeff (k-1)).coeff (j+1)).coeff (i-1):=by
    intro k j i hk hj hi
    have h:=aa k j (i-1)
    have y:i-1+1=i:=by omega
    have z:(j+1) % 2=1:=by omega
    have ar:k≠0:=by omega
    simp only[ar,↓reduceIte,y] at h
    rw[q _ _ hi,q _ _ z] at h
    have ae:=congrArg (·+((Q.coeff (k-1)).coeff (j+1)).coeff (i-1)) h
    rw[add_assoc,CharTwo.add_self_eq_zero,add_zero,zero_add] at ae
    exact ae
   have am: ∀ j i,j % 2=1→i % 2=0->((Q.coeff s).coeff j).coeff i=0:=by
    intro j i hj _
    have h:=aa (s+1) (j-1) i
    have z:j-1+1=j:=by omega
    have ao:Q.coeff (s+1)=0:=coeff_eq_zero_of_natDegree_lt (by omega)
    simp only[Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,z,ao,coeff_zero,zero_mul,zero_add] at h
    rw[q _ _ hj] at h
    exact h
   ext k' j' i'
   rw[uha d]
   by_cases m:j' % 2=0/\i' % 2=0
   .simp only[m,↓reduceIte]
    rcases m with ⟨hj,hi⟩
    by_cases g:(k',0,j'/2,i'/2)∈ulV wY W s
    .rw[dif_pos g];dsimp[c];simp[show 2*(j'/2)=j' by omega,show 2*(i'/2)=i' by omega]
    .rw[dif_neg g]
     by_contra hnz
     apply g
     rw[uew wY W s d]
     have ac:k'<=s:=le_trans (le_natDegree_of_ne_zero (fun h0=> hnz (by simp[h0]))) hdeg
     have x:=(ug4 wY W Q).mp hw k' j' i' hnz
     refine ⟨by omega,by omega,?_⟩
     have p:2*(j'/2)=j':=by omega
     have o:2*(i'/2)=i':=by omega
     nlinarith only[x,p,o]
   .simp only[m,↓reduceIte]
    by_cases h10:j' % 2=1/\i' % 2=0
    .simp only[h10,↓reduceIte]
     rcases h10 with ⟨hj,hi⟩
     by_cases g:(k',1,j'/2,i'/2)∈ulV wY W s
     .rw[dif_pos g];dsimp[c]
      simp[show 2*(j'/2)+1=j' by omega,show 2*(i'/2)=i' by omega]
     .rw[dif_neg g]
      by_contra hnz
      apply g
      rw[uew wY W s d]
      have ac:k'<=s:=le_trans (le_natDegree_of_ne_zero (fun h0=> hnz (by simp[h0]))) hdeg
      have ax:k'<s:=by
       by_contra hge
       have av:k'=s:=by omega
       subst av;exact hnz (am j' i' hj hi)
      have x:=(ug4 wY W Q).mp hw k' j' i' hnz
      refine ⟨by omega,by omega,?_⟩
      have p:2*(j'/2)+1=j':=by omega
      have o:2*(i'/2)=i':=by omega
      nlinarith only[x,p,o]
    .simp only[h10,↓reduceIte]
     by_cases l:j' % 2=0/\i' % 2=1/\0<k'
     .simp only[l,↓reduceIte]
      rcases l with ⟨hj,hi,hk⟩
      rw[ab k' j' i' hk hj hi]
      by_cases g:(k' - 1,1,j'/2,i'/2)∈ulV wY W s
      .rw[dif_pos g];dsimp[c]
       simp[show 2*(j'/2)+1=j'+1 by omega,show 2*(i'/2)=i' - 1 by omega]
      .rw[dif_neg g]
       by_contra hnz
       apply g
       rw[uew wY W s d]
       have ac:k'<=s:=by
        rw[<- ab k' j' i' hk hj hi] at hnz
        exact le_trans (le_natDegree_of_ne_zero (fun h0=> hnz (by simp[h0]))) hdeg
       have x:(i' - 1)+(j'+1)*wY+(k' - 1)*(wY-1)<=W:=
        (ug4 wY W Q).mp hw (k' - 1) (j'+1) (i' - 1) hnz
       refine ⟨by omega,by omega,?_⟩
       have p:2*(j'/2)=j':=by omega
       have o:2*(i'/2)=i' - 1:=by omega
       nlinarith only[x,p,o]
     .simp only[l,↓reduceIte]
      have ag:(j' % 2=1/\i' % 2=1)\/(k'=0/\j' % 2=0/\i' % 2=1):=by omega
      rcases ag with ⟨hj,hi⟩ | ⟨rfl,hj,hi⟩
      .exact h11 k' j' i' hj hi
      .exact ah j' i' hj hi
  exact ⟨c,ad,fun c' hc'=> an c' c (hc'.symm.trans ad)⟩
 .rintro ⟨c,rfl,_⟩
  refine ⟨?_,?_,?_⟩
  ·
   have ap: ∀ (s':Finset (KerDIdx wY W s)) (f:KerDIdx wY W s->ContactPoly A),
     contactDeriv (∑ e∈s',f e) = ∑ e∈s',contactDeriv (f e):=by
    intro s' f;classical
    induction s' using Finset.induction_on with
    | empty=> ext k j i;simp[uhv,coeff_dXBi]
    | insert a s' ha ih=> rw[Finset.sum_insert ha,u37,ih,Finset.sum_insert ha]
   rw[ap]
   apply Finset.sum_eq_zero
   intro e _
   rw[urS,uASp,uAcj,zero_mul,mul_zero,add_zero]
  .rw[natDegree_le_iff_coeff_eq_zero]
   intro k' hk'
   ext j' i'
   rw[uha d,coeff_zero,coeff_zero]
   by_cases m:j' % 2=0/\i' % 2=0
   .simp only[m,↓reduceIte]
    by_cases t:(k',0,j'/2,i'/2)∈ulV wY W s
    .exfalso;have:=((uew wY W s d _ _ _ _).mp t).2.1;omega
    .simp[t]
   .simp only[m,↓reduceIte]
    by_cases h10:j' % 2=1/\i' % 2=0
    .simp only[h10,↓reduceIte]
     by_cases v:(k',1,j'/2,i'/2)∈ulV wY W s
     .exfalso;have:=((uew wY W s d _ _ _ _).mp v).2.1;omega
     .simp[v]
    .simp only[h10,↓reduceIte]
     by_cases l:j' % 2=0/\i' % 2=1/\0<k'
     .simp only[l,↓reduceIte]
      by_cases w:(k' - 1,1,j'/2,i'/2)∈ulV wY W s
      .exfalso;have:=((uew wY W s d _ _ _ _).mp w).2.1;omega
      .simp[w]
     .simp[l]
  .rw[ug4]
   intro k' j' i' hne
   rw[uha d] at hne
   by_cases m:j' % 2=0/\i' % 2=0
   .simp only[m,↓reduceIte] at hne
    by_cases t:(k',0,j'/2,i'/2)∈ulV wY W s
    .have hw:=((uew wY W s d _ _ _ _).mp t).2.2
     have p:2*(j'/2)=j':=by omega
     have o:2*(i'/2)=i':=by omega
     nlinarith only[hw,p,o]
    .simp[t] at hne
   .simp only[m,↓reduceIte] at hne
    by_cases h10:j' % 2=1/\i' % 2=0
    .simp only[h10,↓reduceIte] at hne
     by_cases v:(k',1,j'/2,i'/2)∈ulV wY W s
     .have hw:=((uew wY W s d _ _ _ _).mp v).2.2
      have p:2*(j'/2)+1=j':=by omega
      have o:2*(i'/2)=i':=by omega
      nlinarith only[hw,p,o]
     .simp[v] at hne
    .simp only[h10,↓reduceIte] at hne
     by_cases l:j' % 2=0/\i' % 2=1/\0<k'
     .simp only[l,↓reduceIte] at hne
      by_cases w:(k' - 1,1,j'/2,i'/2)∈ulV wY W s
      .have hw:=((uew wY W s d _ _ _ _).mp w).2.2
       have h1:2*(j'/2)=j':=by omega
       have h2:2*(i'/2)+1=i':=by omega
       have au:1<=k':=l.2.2
       have h3:(k' - 1)*(wY-1)+1*wY=k'*(wY-1)+1:=by zify [aw,au];ring
       nlinarith only[hw,h1,h2,h3]
      .simp[w] at hne
     .simp[l] at hne
private lemma sum_kerDBasisPoly_injective {wY W s:ℕ}(c:0<wY) {f g:KerDIdx wY W s→A}(d:(∑ e:KerDIdx wY W s,cC (f e)*ucS e.1)=(∑ e:KerDIdx wY W s,cC (g e)*ucS e.1)):
  f=g:=by
 funext ⟨⟨k,r,b,a⟩,he⟩;have i:=((uew wY W s c k r b a).mp he).1;rcases (show r=0\/r=1 by omega) with rfl | rfl
 .have h:=congrArg (fun P:ContactPoly A=> ((P.coeff k).coeff (2*b)).coeff (2*a)) d
  rw[uha c,uha c] at h;simpa [he] using h
 .have h:=congrArg (fun P:ContactPoly A=> ((P.coeff k).coeff (2*b+1)).coeff (2*a)) d
  rw[uha c,uha c] at h;have h1:(2*b+1) % 2=1:=by omega
  have h2:(2*a) % 2=0:=by omega
  have h3:(2*b+1)/2=b:=by omega
  have h4:(2*a)/2=a:=by omega
  simpa [h1,h2,h3,h4,he] using h
private lemma kerD_sum_kerDBasisPoly [CharP A 2] {wY W s:ℕ}(a:1<=wY)(c:KerDIdx wY W s→A):
  contactDeriv (∑ e:KerDIdx wY W s,cC (c e)*ucS e.1)=0 /\
  (∑ e:KerDIdx wY W s,cC (c e)*ucS e.1).natDegree<=s /\
  wdeg wY (∑ e:KerDIdx wY W s,cC (c e)*ucS e.1)<=W:=
 (upr a _).mpr ⟨c,rfl,fun _ hc'=> sum_kerDBasisPoly_injective (by omega) hc'.symm⟩
end ContactBasis
abbrev LocalPoly (A:Type*) [CommRing A]:=Polynomial (Polynomial (Polynomial A))
section LocalRing
variable {A:Type*} [CommRing A]
noncomputable def locC (a:A):LocalPoly A:=C (C (C a))
noncomputable def locR:LocalPoly A:=C (C X)
noncomputable def locW:LocalPoly A:=C X
noncomputable def locT:LocalPoly A:=X
noncomputable def localU:LocalPoly A:=locW^2+locT*locR^2
noncomputable def twCoeff (H:LocalPoly A)(p q:ℕ):Polynomial A:=(H.coeff p).coeff q
def twOrdGE (H:LocalPoly A)(m:ℕ):Prop:=
 ∀ p q,p+q < m->twCoeff H p q=0
lemma unY (H:LocalPoly A):twOrdGE H 0:=by intro p q hpq;omega
lemma u3K (m:ℕ):twOrdGE (0:LocalPoly A) m:=by intro p q _;simp[twCoeff]
lemma uwI {a b:LocalPoly A} {m:ℕ}(h1:twOrdGE a m)(h2:twOrdGE b m):
  twOrdGE (a+b) m:=by
 intro p q hpq;have c:=h1 p q hpq;have d:=h2 p q hpq;unfold twCoeff at c d ⊢;simp[c,d]
lemma uxQ {a b:LocalPoly A} {m:ℕ}(h1:twOrdGE a m)(h2:twOrdGE b m):
  twOrdGE (a-b) m:=by
 intro p q hpq;have c:=h1 p q hpq;have d:=h2 p q hpq;unfold twCoeff at c d ⊢;simp[c,d]
lemma upx {ι:Type*}(S:Finset ι)(f:ι->LocalPoly A) {m:ℕ}(b: ∀ i∈S,twOrdGE (f i) m):twOrdGE (∑ i∈S,f i) m:=by
 classical
 induction S using Finset.induction_on with
 | empty=> simp[u3K]
 | insert a S ha ih=>
   rw[Finset.sum_insert ha]
   exact uwI (b a (Finset.mem_insert_self _ _))
    (ih fun y hy=> b y (Finset.mem_insert_of_mem hy))
lemma u1J {H:LocalPoly A} {a b:ℕ}(c:a<=b)(h:twOrdGE H b):
  twOrdGE H a:=fun p q hpq=> h p q (lt_of_lt_of_le hpq c)
lemma ulc {d e:LocalPoly A} {b c:ℕ}(h1:twOrdGE d b)(h2:twOrdGE e c):
  twOrdGE (d*e) (b+c):=by
 intro p q hpq;unfold twCoeff;rw[coeff_mul,udi];apply Finset.sum_eq_zero;intro x hx;rw[coeff_mul];apply Finset.sum_eq_zero;intro y hy;have h:=Finset.mem_antidiagonal.mp hx;have i:=Finset.mem_antidiagonal.mp hy
 by_cases f:x.1+y.1 < b
 .have a:=h1 x.1 y.1 f;unfold twCoeff at a;rw[a,zero_mul]
 .have g:x.2+y.2 < c:=by omega
  have a:=h2 x.2 y.2 g;unfold twCoeff at a;rw[a,mul_zero]
lemma uACY:twOrdGE (locW:LocalPoly A) 1:=by
 intro p q hpq;have hp:p=0:=by omega
 have a:q=0:=by omega
 subst hp;subst a;simp[twCoeff,locW]
lemma uAXt:twOrdGE (locT:LocalPoly A) 1:=by
 intro p q hpq;have hp:p=0:=by omega
 have a:q=0:=by omega
 subst hp;subst a;simp[twCoeff,locT]
lemma uAm8:twOrdGE (localU:LocalPoly A) 1:=by
 unfold localU;apply uwI
 .rw[sq];exact u1J (by omega) (ulc uACY uACY)
 .exact u1J (by omega) (ulc uAXt (unY _))
lemma u3L {H:LocalPoly A} {k:ℕ}(h:twOrdGE H k)(n:ℕ):
  twOrdGE (H^n) (k*n):=by
 induction n with
 | zero=> simp[unY]
 | succ n ih=>
   rw[pow_succ,Nat.mul_succ];exact ulc ih h
lemma uAGt [IsDomain A] {F V:LocalPoly A} {k l:ℕ}(n:twOrdGE F k)(s: ∃ p q,p+q=k/\twCoeff F p q≠0)(h: ¬ twOrdGE V l): ¬ twOrdGE (F*V) (k+l):=by
 classical
 have a: ∃ d<l,∃ p q,p+q=d/\twCoeff V p q≠0:=by
  unfold twOrdGE at h;push Not at h
  rcases h with ⟨p,q,hpq,hne⟩;exact ⟨p+q,hpq,p,q,rfl,hne⟩
 obtain ⟨d,hd_lt,hd_ex,hVd⟩:
   ∃ d<l,(∃ p q,p+q=d/\twCoeff V p q≠0)/\twOrdGE V d:=by
  refine ⟨Nat.find a,(Nat.find_spec a).1,(Nat.find_spec a).2,?_⟩;intro p q hpq
  by_contra hne
  exact Nat.find_min a hpq ⟨lt_trans hpq (Nat.find_spec a).1,p,q,rfl,hne⟩
 obtain ⟨pF,hpF_le,hpF_nz,hpF_max⟩:
   ∃ pF≤k,twCoeff F pF (k-pF)≠0/\∀ p≤k,pF<p->twCoeff F p (k-p)=0:=by
  let b:=(Finset.range (k+1)).filter fun p=> twCoeff F p (k-p)≠0
  have f:b.Nonempty:=by
   rcases s with ⟨p,q,hpq,hne⟩;refine ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩⟩
   rwa [show k-p=q by omega]
  refine ⟨b.max' f,
   Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem b f)).1),
   (Finset.mem_filter.mp (Finset.max'_mem b f)).2,?_⟩
  intro p hp hgt
  by_contra hnz
  exact not_lt_of_ge (Finset.le_max' b p (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hnz⟩)) hgt
 obtain ⟨pV,hpV_le,hpV_nz,hpV_max⟩:
   ∃ pV≤d,twCoeff V pV (d-pV)≠0/\∀ p≤d,pV<p->twCoeff V p (d-p)=0:=by
  let c:=(Finset.range (d+1)).filter fun p=> twCoeff V p (d-p)≠0
  have g:c.Nonempty:=by
   rcases hd_ex with ⟨p,q,hpq,hne⟩;refine ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩⟩
   rwa [show d-p=q by omega]
  refine ⟨c.max' g,
   Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem c g)).1),
   (Finset.mem_filter.mp (Finset.max'_mem c g)).2,?_⟩
  intro p hp hgt
  by_contra hnz
  exact not_lt_of_ge (Finset.le_max' c p (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hnz⟩)) hgt
 intro v;have e:=v (pF+pV) ((k-pF)+(d-pV)) (by omega)
 unfold twCoeff at e;rw[coeff_mul,udi] at e
 have o:(∑ x∈Finset.antidiagonal (pF+pV),(F.coeff x.1*V.coeff x.2).coeff ((k-pF)+(d-pV))) =
   twCoeff F pF (k-pF)*twCoeff V pV (d-pV):=by
  rw[Finset.sum_eq_single (pF,pV)]
  .rw[coeff_mul]
   rw[Finset.sum_eq_single (k-pF,d-pV)]
   .rfl
   .intro y hy hne
    have r:=Finset.mem_antidiagonal.mp hy;have t: ¬ (y.1=k-pF/\y.2=d-pV):=fun ⟨h1,h2⟩=> hne (Prod.ext h1 h2)
    by_cases i:pF+y.1<k
    .have hz:=n pF y.1 i;unfold twCoeff at hz;rw[hz,zero_mul]
    .have j:pV+y.2<d:=by omega
     have hz:=hVd pV y.2 j;unfold twCoeff at hz;rw[hz,mul_zero]
   .intro m;exact (m (Finset.mem_antidiagonal.mpr rfl)).elim
  .intro x hx hne
   rw[coeff_mul];apply Finset.sum_eq_zero;intro y hy;have aa:=Finset.mem_antidiagonal.mp hx;have r:=Finset.mem_antidiagonal.mp hy;have t: ¬ (x.1=pF/\x.2=pV):=fun ⟨h1,h2⟩=> hne (Prod.ext h1 h2)
   by_cases i:x.1+y.1<k
   .have hz:=n x.1 y.1 i;unfold twCoeff at hz;rw[hz,zero_mul]
   .by_cases j:x.2+y.2<d
    .have hz:=hVd x.2 y.2 j;unfold twCoeff at hz;rw[hz,mul_zero]
    .have ab:x.1+y.1=k:=by omega
     have ac:x.2+y.2=d:=by omega
     by_cases w:x.1>pF
     .have hz:=hpF_max x.1 (by omega) w
      unfold twCoeff at hz;have:y.1=k-x.1:=by omega
      rw[this,hz,zero_mul]
     .have z:x.2>pV:=by omega
      have hz:=hpV_max x.2 (by omega) z
      unfold twCoeff at hz;have:y.2=d-x.2:=by omega
      rw[this,hz,mul_zero]
  .intro m;exact (m (Finset.mem_antidiagonal.mpr rfl)).elim
 rw[o] at e;exact mul_ne_zero hpF_nz hpV_nz e
def uvv (m s:ℕ):Finset (ℕ × ℕ × ℕ × ℕ):=
 (Finset.range (min (s+1) m)).biUnion fun q=>
  let c:=m-q;let d:=(Finset.range c).biUnion fun a=> (Finset.range (c-a)).image fun b=> (a,b)
  (d.image fun ab=> (q,0,ab.1,ab.2)) ∪
  (if q+1<=s then d.image fun ab=> (q,1,ab.1,ab.2) else ∅) ∪
  (if q+2<=s then
   ((Finset.Ico 2 (s-q+1)).biUnion fun j=>
    (Finset.range c).image fun b=> (q,j,0,b))
  else ∅)
abbrev LocalBasisIdx (m s:ℕ):={ e:ℕ × ℕ × ℕ × ℕ // e∈uvv m s }
lemma ujg (m s q j a b:ℕ):
  (q,j,a,b)∈uvv m s ↔
   q+j<=s/\q+a+b < m/\(j<2\/a=0):=by
 unfold uvv
 simp only[Finset.mem_biUnion,Finset.mem_range,Finset.mem_union,Finset.mem_image,
  Finset.mem_Ico,Prod.mk.injEq]
 constructor
 .rintro ⟨q',hq',hmem⟩
  rcases hmem with (⟨⟨a',b'⟩,⟨a'',ha'',b'',hb'',rfl,rfl⟩,rfl,rfl,rfl,rfl⟩ | h1) | h2
  .exact ⟨by omega,by omega,Or.inl (by omega)⟩
  .split_ifs at h1 with hqs
   .simp only[Finset.mem_image,Finset.mem_biUnion,Finset.mem_range,Prod.mk.injEq] at h1
    rcases h1 with ⟨⟨a',b'⟩,⟨a'',ha'',b'',hb'',rfl,rfl⟩,rfl,rfl,rfl,rfl⟩;exact ⟨by omega,by omega,Or.inl (by omega)⟩
   .simp at h1
  .split_ifs at h2 with hqs
   .simp only[Finset.mem_biUnion,Finset.mem_Ico,Finset.mem_image,Finset.mem_range,
     Prod.mk.injEq] at h2
    rcases h2 with ⟨j',hj',b',hb',rfl,rfl,rfl,rfl⟩;exact ⟨by omega,by omega,Or.inr rfl⟩
   .simp at h2
 .rintro ⟨hqs,hlt,hja⟩
  refine ⟨q,by omega,?_⟩
  rcases (show j=0\/j=1\/2<=j by omega) with rfl | rfl | hj2
  .left;left
   exact ⟨(a,b),⟨a,by omega,b,by omega,by simp⟩,by simp⟩
  .left;right
   have h1:q+1<=s:=by omega
   simp only[h1,↓reduceIte,Finset.mem_image,Finset.mem_biUnion,Finset.mem_range,Prod.mk.injEq];exact ⟨(a,b),⟨a,by omega,b,by omega,by simp⟩,by simp⟩
  .right
   have c:a=0:=by omega
   subst c;have h2:q+2<=s:=by omega
   simp only[h2,↓reduceIte,Finset.mem_biUnion,Finset.mem_Ico,Finset.mem_image,
    Finset.mem_range,Prod.mk.injEq]
   exact ⟨j,⟨hj2,by omega⟩,b,by omega,by simp⟩
lemma card_tri (n:ℕ):
  ((Finset.range n).biUnion fun a=> (Finset.range (n-a)).image fun b=> (a,b)).card =
   n*(n+1)/2:=by
 rw[Finset.card_biUnion]
 .trans ∑ a∈Finset.range n,(n-a)
  .apply Finset.sum_congr rfl
   intro a _;rw[Finset.card_image_of_injective _ (fun _ _ h=> (Prod.mk.inj h).2),Finset.card_range]
  .induction n with
   | zero=> simp
   | succ k ih=>
     rw[Finset.sum_range_succ'];simp only[Nat.sub_zero,Nat.succ_sub_succ_eq_sub];rw[ih];have:(k+1)*(k+1+1)=k*(k+1)+2*(k+1):=by ring
     omega
 .intro c _ a2 _ hne
  dsimp only[Function.onFun];rw[Finset.disjoint_left];intro x hx1 hx2;simp only[Finset.mem_image] at hx1 hx2;rcases hx1 with ⟨_,_,rfl⟩;rcases hx2 with ⟨_,_,h⟩
  exact hne (Prod.mk.inj h).1.symm
lemma uAqH (m s:ℕ):
  (uvv m s).card=rankKerD m s:=by
 unfold uvv rankKerD;rw[Finset.card_biUnion]
 .apply Finset.sum_congr rfl
  intro q hq;have w:q < min (s+1) m:=Finset.mem_range.mp hq;let c:=m-q;let g:=(Finset.range c).biUnion fun a=> (Finset.range (c-a)).image fun b=> (a,b)
  let e:=g.image fun ab=> (q,0,ab.1,ab.2)
  let d:=if q+1<=s then g.image fun ab=> (q,1,ab.1,ab.2) else ∅
  let f:=if q+2<=s then
    (Finset.Ico 2 (s-q+1)).biUnion fun j=> (Finset.range c).image fun b=> (q,j,0,b)
   else ∅
  have k:Disjoint e d:=by
   rw[Finset.disjoint_left];intro x hx0 hx1
   simp only[e,Finset.mem_image] at hx0;rcases hx0 with ⟨_,_,rfl⟩
   dsimp[d] at hx1;split_ifs at hx1 with h
   .simp only[Finset.mem_image] at hx1;rcases hx1 with ⟨_,_,h'⟩;simp at h'
   .simp at hx1
  have i:Disjoint (e ∪ d) f:=by
   rw[Finset.disjoint_left];intro x hx01 hx2
   dsimp[f] at hx2;split_ifs at hx2 with h
   .simp only[Finset.mem_biUnion,Finset.mem_Ico,Finset.mem_image] at hx2
    rcases hx2 with ⟨j,hj,_,_,rfl⟩;rcases Finset.mem_union.mp hx01 with hx0 | hx1
    .simp only[e,Finset.mem_image] at hx0;rcases hx0 with ⟨_,_,h'⟩
     have:j=0:=(Prod.mk.inj (Prod.mk.inj h').2).1.symm;omega
    .dsimp[d] at hx1;split_ifs at hx1 with h1
     .simp only[Finset.mem_image] at hx1;rcases hx1 with ⟨_,_,h'⟩
      have:j=1:=(Prod.mk.inj (Prod.mk.inj h').2).1.symm;omega
     .simp at hx1
   .simp at hx2
  change (e ∪ d ∪ f).card=_;rw[Finset.card_union_of_disjoint i,Finset.card_union_of_disjoint k]
  have n:e.card=c*(c+1)/2:=by
   rw[Finset.card_image_of_injective,card_tri];intro l ab2 h;have h1:=Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2;exact Prod.ext h1.1 h1.2
  have o:d.card=if q+1<=s then c*(c+1)/2 else 0:=by
   dsimp[d];split_ifs with h
   .rw[Finset.card_image_of_injective,card_tri]
    intro l ab2 h';have h1:=Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h').2).2;exact Prod.ext h1.1 h1.2
   .simp
  have p:f.card=if q+2<=s then (s-1-q)*c else 0:=by
   dsimp[f];split_ifs with h
   .rw[Finset.card_biUnion]
    .trans ∑ _j∈Finset.Ico 2 (s-q+1),c
     .apply Finset.sum_congr rfl;intro j _
      rw[Finset.card_image_of_injective _ (fun _ _ h'=> (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h').2).2).2),
       Finset.card_range]
     .rw[Finset.sum_const,Nat.card_Ico,smul_eq_mul]
      congr 1;omega
    .intro y _ j2 _ hne
     dsimp only[Function.onFun];rw[Finset.disjoint_left];intro x hx1 hx2
     simp only[Finset.mem_image] at hx1 hx2;rcases hx1 with ⟨_,_,rfl⟩;rcases hx2 with ⟨_,_,h'⟩
     exact hne (Prod.mk.inj (Prod.mk.inj h').2).1.symm
   .simp
  rw[n,o,p]
 .intro v _ q2 _ hne
  dsimp only[Function.onFun];rw[Finset.disjoint_left];intro x hx1 hx2
  have r:x.1=v:=by
   rcases Finset.mem_union.mp hx1 with h01 | h2
   .rcases Finset.mem_union.mp h01 with h0 | h1
    .simp only[Finset.mem_image] at h0;rcases h0 with ⟨_,_,rfl⟩;rfl
    .split_ifs at h1<;>[skip;simp at h1]
     simp only[Finset.mem_image] at h1;rcases h1 with ⟨_,_,rfl⟩;rfl
   .split_ifs at h2<;>[skip;simp at h2]
    simp only[Finset.mem_biUnion,Finset.mem_image] at h2;rcases h2 with ⟨_,_,_,_,rfl⟩;rfl
  have t:x.1=q2:=by
   rcases Finset.mem_union.mp hx2 with h01 | h2
   .rcases Finset.mem_union.mp h01 with h0 | h1
    .simp only[Finset.mem_image] at h0;rcases h0 with ⟨_,_,rfl⟩;rfl
    .split_ifs at h1<;>[skip;simp at h1]
     simp only[Finset.mem_image] at h1;rcases h1 with ⟨_,_,rfl⟩;rfl
   .split_ifs at h2<;>[skip;simp at h2]
    simp only[Finset.mem_biUnion,Finset.mem_image] at h2;rcases h2 with ⟨_,_,_,_,rfl⟩;rfl
  exact hne (r.symm.trans t)
lemma u3v (m s:ℕ):
  Fintype.card (LocalBasisIdx m s)=rankKerD m s:=by
 rw[Fintype.card_coe,uAqH]
noncomputable def udE (e:ℕ × ℕ × ℕ × ℕ):LocalPoly A:=
 locW^e.1*locR^e.2.1*locT^e.2.2.1*localU^e.2.2.2
lemma uAP4 (q j a b p c:ℕ)(k:p+c<=q+a+b):
  twCoeff (udE (A:=A) (q,j,a,b)) p c =
   if p=a+b/\c=q then X^(j+2*b) else 0:=by
 have i: ∀ b:ℕ,∃ rest:LocalPoly A,twOrdGE rest (b+1) /\
   localU (A:=A)^b=locT^b*locR^(2*b)+rest:=by
  intro h
  induction h with
  | zero=> exact ⟨0,u3K 1,by simp⟩
  | succ b ih=>
    rcases ih with ⟨rest,hrest,hEq⟩;refine ⟨locW^2*(locT^b*locR^(2*b))+(locW^2+locT*locR^2)*rest,?_,?_⟩
    .apply uwI
     .have h1:twOrdGE (locW (A:=A)^2) 2:=by
       rw[show (2:ℕ)=1*2 by rfl];exact u3L uACY 2
      have h2:twOrdGE (locT (A:=A)^b*locR^(2*b)) b:=by
       simpa using ulc (u3L uAXt b) (unY (locR^(2*b)))
      exact u1J (by omega) (ulc h1 h2)
     .have h1:twOrdGE (localU (A:=A)) 1:=uAm8
      exact u1J (by omega) (ulc h1 hrest)
    .rw[pow_succ,hEq,localU]
     have:locT (A:=A)^(b+1)*locR^(2*(b+1)) =
       (locT^b*locR^(2*b))*(locT*locR^2):=by
      rw[pow_succ,show 2*(b+1)=2*b+2 by omega,pow_add];ring
     rw[this];ring
 rcases i b with ⟨rest,hrest,hUeq⟩
 have f:udE (A:=A) (q,j,a,b) =
   locT^(a+b)*locW^q*locR^(j+2*b) +
   locW^q*locR^j*locT^a*rest:=by
  unfold udE;rw[hUeq,pow_add,pow_add];ring
 have e:twOrdGE (locW (A:=A)^q*locR^j*locT^a*rest) (q+a+b+1):=by
  have h1:twOrdGE (locW (A:=A)^q) q:=by
   simpa using u3L uACY q
  have h2:twOrdGE (locT (A:=A)^a) a:=by
   simpa using u3L uAXt a
  have h3:twOrdGE (locW (A:=A)^q*locR^j*locT^a) (q+a):=by
   have:=ulc (ulc h1 (unY (locR^j))) h2;simpa [add_zero] using this
  exact u1J (by omega) (ulc h3 hrest)
 rw[f];have d:=e p c (by omega)
 unfold twCoeff at d ⊢;rw[coeff_add,coeff_add,d,add_zero]
 have g:(locT (A:=A)^(a+b)*locW^q*locR^(j+2*b)) =
   monomial (a+b) (monomial q (X^(j+2*b))):=by
  unfold locT locW locR;rw[<- C_mul_X_pow_eq_monomial,<- C_mul_X_pow_eq_monomial,map_mul,map_pow,map_pow,map_pow];ring
 rw[g]
 by_cases h1:p=a+b<;>by_cases h2:c=q<;>simp[h1,h2,coeff_monomial,eq_comm]
lemma uA31 {m s:ℕ} {a b:LocalBasisIdx m s}(i:a.1.2.2.1+a.1.2.2.2=b.1.2.2.1+b.1.2.2.2)(c:a.1.1=b.1.1)(g:a.1.2.1+2*a.1.2.2.2=b.1.2.1+2*b.1.2.2.2):
  a=b:=by
 rcases a with ⟨⟨q1,j1,a1,b1⟩,h1⟩;rcases b with ⟨⟨q2,j2,a2,b2⟩,h2⟩;dsimp at i c g;subst c;have e:=((ujg m s q1 j1 a1 b1).mp h1).2.2;have f:=((ujg m s q1 j2 a2 b2).mp h2).2.2;have j:(j1:ℤ)-2*a1=(j2:ℤ)-2*a2:=by omega
 apply Subtype.ext
 have d:j1=j2/\a1=a2:=by
  rcases e with hj1 | rfl<;>rcases f with hj2 | rfl<;>omega
 rcases d with ⟨rfl,rfl⟩;have h:b1=b2:=by omega
 subst h;rfl
lemma u4l (m s:ℕ)(c:LocalBasisIdx m s→A)(q:twOrdGE (∑ e:LocalBasisIdx m s,locC (c e)*udE e.1) m):
  ∀ e:LocalBasisIdx m s,c e=0:=by
 classical
 by_contra hnot
 push Not at hnot
 let k:=Finset.univ.filter fun e:LocalBasisIdx m s=> c e≠0
 have o:k.Nonempty:=by
  rcases hnot with ⟨e,he⟩;exact ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩
 let d (e:LocalBasisIdx m s):ℕ:=e.1.1+e.1.2.2.1+e.1.2.2.2;obtain ⟨e0,he0_mem,he0_min⟩:=Finset.exists_min_image k d o;have n:c e0≠0:=(Finset.mem_filter.mp he0_mem).2
 have t:d e0 < m:=
  ((ujg m s _ _ _ _).mp e0.2).2.1
 let p0:=e0.1.2.2.1+e0.1.2.2.2;let b:=e0.1.1;have p:=q p0 b (by dsimp[p0,b,d] at *;omega)
 have f:=congrArg (fun P:Polynomial A=> P.coeff (e0.1.2.1+2*e0.1.2.2.2)) p
 rw[coeff_zero] at f
 have i: ∀ (a:A) (H:LocalPoly A),
   twCoeff (locC a*H) p0 b=C a*twCoeff H p0 b:=by
  intro a H;unfold locC twCoeff;simp[coeff_C_mul]
 unfold twCoeff at f;rw[udi,udi,udi] at f
 have l:(∑ e:LocalBasisIdx m s,(((locC (c e)*udE e.1).coeff p0).coeff b).coeff
   (e0.1.2.1+2*e0.1.2.2.2))=c e0:=by
  rw[Finset.sum_eq_single e0]
  .have h:=i (c e0) (udE e0.1)
   change (twCoeff (locC (c e0)*udE e0.1) p0 b).coeff _=c e0
   have g:=uAP4 (A:=A) e0.1.1 e0.1.2.1 e0.1.2.2.1 e0.1.2.2.2 p0 b
    (by dsimp[p0,b];omega)
   rw[h,show udE (A:=A) e0.1=udE (e0.1.1,e0.1.2.1,e0.1.2.2.1,e0.1.2.2.2) from rfl,g];simp[p0,b,coeff_C_mul,coeff_X_pow]
  .intro e _ hne
   by_cases j:c e=0
   .simp[j,locC]
   .have r:d e0<=d e:=he0_min e (Finset.mem_filter.mpr ⟨Finset.mem_univ _,j⟩)
    change (twCoeff (locC (c e)*udE e.1) p0 b).coeff _=0
    have g:=uAP4 (A:=A) e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2 p0 b
     (by dsimp[p0,b,d] at r ⊢;omega)
    rw[i,show udE (A:=A) e.1=udE (e.1.1,e.1.2.1,e.1.2.2.1,e.1.2.2.2) from rfl,g];split_ifs with hpq
    .rw[coeff_C_mul,coeff_X_pow]
     split_ifs with hR
     .exfalso;exact hne (uA31 hpq.1.symm hpq.2.symm hR.symm)
     .ring
    .simp
  .intro h;exact absurd (Finset.mem_univ _) h
 rw[l] at f;exact n f
def ufB (m s:ℕ):ℕ->ℕ->ℕ->ℕ->(LocalBasisIdx m s->ℕ)
 | q,j,0,b=> fun e=> if e.1=(q,j,0,b) then 1 else 0
 | q,j,a+1,b=>
   if q+(a+1)+b>=m then fun _=> 0
   else if j<2 then fun e=> if e.1=(q,j,a+1,b) then 1 else 0
   else fun e=>
    ufB m s q (j-2) a (b+1) e +
    ufB m s (q+2) (j-2) a b e
lemma u5s [CharP A 2](m s q j a b:ℕ)(g:q+j<=s):
  twOrdGE (udE (A:=A) (q,j,a,b) -
   ∑ e:LocalBasisIdx m s,locC ((ufB m s q j a b e:ℕ):A)*udE e.1) m:=by
 induction a generalizing q j b with
 | zero=>
   by_cases r:q+0+b < m
   .have f:(q,j,0,b)∈uvv m s:=
     (ujg m s q j 0 b).mpr ⟨g,r,Or.inr rfl⟩
    have d:(∑ e:LocalBasisIdx m s,
      locC ((ufB m s q j 0 b e:ℕ):A)*udE e.1) =
      udE (q,j,0,b):=by
     rw[Finset.sum_eq_single ⟨(q,j,0,b),f⟩]
     .simp[ufB,locC]
     .intro e _ hne
      have c:e.1≠(q,j,0,b):=fun h=> hne (Subtype.ext h)
      simp[ufB,c,locC]
     .intro h;exact absurd (Finset.mem_univ _) h
    rw[d,sub_self];exact u3K m
   .have d:(∑ e:LocalBasisIdx m s,
      locC ((ufB m s q j 0 b e:ℕ):A)*udE e.1)=0:=by
     apply Finset.sum_eq_zero;intro e _
     rcases e with ⟨⟨q',j',a',b'⟩,he⟩
     have c:(q',j',a',b')≠(q,j,0,b):=by
      intro h
      simp only[Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl,rfl,rfl⟩
      have:=((ujg m s q' j' 0 b').mp he).2.1
      omega
     simp[ufB,c,locC]
    rw[d,sub_zero (G:=LocalPoly A)]
    unfold udE
    have h1:twOrdGE (locW (A:=A)^q) q:=by simpa using u3L uACY q
    have h2:twOrdGE (localU (A:=A)^b) b:=by simpa using u3L uAm8 b
    have h3:=ulc (ulc (ulc h1 (unY (locR^j))) (unY (locT (A:=A)^0))) h2
    exact u1J (by omega) h3
 | succ a ih=>
   unfold ufB
   split_ifs with hge hj2
   .simp only[Nat.cast_zero,locC,map_zero,zero_mul,Finset.sum_const_zero]
    rw[sub_zero (G:=LocalPoly A)]
    unfold udE
    have h1:twOrdGE (locW (A:=A)^q) q:=by simpa using u3L uACY q
    have h2:twOrdGE (locT (A:=A)^(a+1)) (a+1):=by simpa using u3L uAXt (a+1)
    have h3:twOrdGE (localU (A:=A)^b) b:=by simpa using u3L uAm8 b
    have h4:=ulc (ulc (ulc h1 (unY (locR^j))) h2) h3
    exact u1J (by omega) h4
   .have f:(q,j,a+1,b)∈uvv m s:=
     (ujg m s q j (a+1) b).mpr ⟨g,by omega,Or.inl hj2⟩
    have d:(∑ e:LocalBasisIdx m s,
      locC (((if e.1=(q,j,a+1,b) then 1 else 0:ℕ):A))*udE e.1) =
      udE (q,j,a+1,b):=by
     rw[Finset.sum_eq_single ⟨(q,j,a+1,b),f⟩]
     .simp[locC]
     .intro e _ hne
      have c:e.1≠(q,j,a+1,b):=fun h=> hne (Subtype.ext h)
      simp[c,locC]
     .intro h;exact absurd (Finset.mem_univ _) h
    rw[d,sub_self];exact u3K m
   ·
    have l:udE (A:=A) (q,j,a+1,b) =
      udE (q,j-2,a,b+1)+udE (q+2,j-2,a,b):=by
     unfold udE;dsimp only
     have k:j=(j-2)+2:=by omega
     have n:locT (A:=A)*locR^2=localU+locW^2:=by
      unfold localU
      have o:locW (A:=A)^2+locW^2=0:=by
       have h2:(2:LocalPoly A)=0:=by
        ext p q' e;rw[show (2:LocalPoly A)=locC 2 by rfl,locC]
        simp[CharTwo.two_eq_zero]
       calc
        locW^2+locW^2=(2:LocalPoly A)*locW^2:=by ring
        _=0:=by rw[h2,zero_mul]
      calc
       locT*locR^2=(locW^2+locW^2)+locT*locR^2:=by rw[o,zero_add]
       _=(locW^2+locT*locR^2)+locW^2:=by ring
     have t:locR (A:=A)^j=locR^(j-2)*locR^2:=by
      rw[<- pow_add,<- k]
     calc
      locW^q*locR^j*locT^(a+1)*localU^b
       = locW^q*(locR^(j-2)*locR^2)*(locT^a*locT)*localU^b:=by
         rw[t,pow_succ locT a]
      _=locW^q*locR^(j-2)*locT^a*localU^b*(locT*locR^2):=by ring
      _=locW^q*locR^(j-2)*locT^a*localU^b*(localU+locW^2):=by rw[n]
      _=locW^q*locR^(j-2)*locT^a*localU^(b+1) +
        locW^(q+2)*locR^(j-2)*locT^a*localU^b:=by rw[pow_add,pow_succ];ring
    have i:(∑ e:LocalBasisIdx m s,
      locC (((ufB m s q (j-2) a (b+1) e +
          ufB m s (q+2) (j-2) a b e:ℕ):A))*udE e.1) =
      (∑ e:LocalBasisIdx m s,
       locC ((ufB m s q (j-2) a (b+1) e:ℕ):A)*udE e.1) +
      (∑ e:LocalBasisIdx m s,
       locC ((ufB m s (q+2) (j-2) a b e:ℕ):A)*udE e.1):=by
     rw[<- Finset.sum_add_distrib]
     apply Finset.sum_congr rfl;intro e _
     simp only[Nat.cast_add,locC,map_add,add_mul]
    rw[l,i,show ∀ x1 x2 y1 y2:LocalPoly A,(x1+x2)-(y1+y2)=(x1-y1)+(x2-y2) by
     intros;ring]
    exact uwI (ih q (j-2) (b+1) (by omega)) (ih (q+2) (j-2) b (by omega))
noncomputable def udF (x0 y0:A)(e:ℕ × ℕ × ℕ × ℕ):LocalPoly A:=
 locR^e.1*(locC y0+locC x0*locR+locW)^e.2.1 *
  (locC (x0^2)+locT)^e.2.2.2*(locC (y0^2)+localU)^e.2.2.1
noncomputable def ugP (m s:ℕ)(x0 y0:A)(e:ℕ × ℕ × ℕ × ℕ)(c:LocalBasisIdx m s):A:=
 let (k,r,b,a):=e
 ∑ a'∈Finset.range (a+1),
  ∑ b'∈Finset.range (b+1),
   (Nat.choose a a':A)*(x0^2)^(a-a') *
   ((Nat.choose b b':A)*(y0^2)^(b-b')) *
   (if r=0 then
    ((ufB m s 0 k a' b' c:ℕ):A)
    else
    y0*((ufB m s 0 k a' b' c:ℕ):A) +
    x0*((ufB m s 0 (k+1) a' b' c:ℕ):A) +
    ((ufB m s 1 k a' b' c:ℕ):A))
lemma u1I [CharP A 2](m s:ℕ)(x0 y0:A)(k r b a:ℕ)(q:r<2)(p:k+r<=s):
  twOrdGE (udF x0 y0 (k,r,b,a) -
   ∑ idx:LocalBasisIdx m s,locC (ugP m s x0 y0 (k,r,b,a) idx)*udE idx.1) m:=by
 have j:(locC (x0^2)+locT)^a =
   ∑ a'∈Finset.range (a+1),locC ((Nat.choose a a':A)*(x0^2)^(a-a'))*locT^a':=by
  rw[add_comm,add_pow (R:=LocalPoly A)];apply Finset.sum_congr rfl;intro a' _
  have h:locC (x0^2)^(a-a')*(Nat.choose a a':LocalPoly A) =
    locC ((Nat.choose a a':A)*(x0^2)^(a-a')):=by
   unfold locC;simp only[map_mul,map_pow,map_natCast];ring
  rw[mul_assoc,h];ring
 have l:(locC (y0^2)+localU)^b =
   ∑ b'∈Finset.range (b+1),locC ((Nat.choose b b':A)*(y0^2)^(b-b'))*localU^b':=by
  rw[add_comm,add_pow (R:=LocalPoly A)];apply Finset.sum_congr rfl;intro b' _
  have h:locC (y0^2)^(b-b')*(Nat.choose b b':LocalPoly A) =
    locC ((Nat.choose b b':A)*(y0^2)^(b-b')):=by
   unfold locC;simp only[map_mul,map_pow,map_natCast];ring
  rw[mul_assoc,h];ring
 have d: ∀ (c:A) (H:LocalPoly A),twOrdGE H m->twOrdGE (locC c*H) m:=fun c H hH=> by
  simpa using ulc (unY (locC c)) hH
 have o:r=0\/r=1:=by omega
 have n:udF x0 y0 (k,r,b,a) -
   ∑ idx:LocalBasisIdx m s,locC (ugP m s x0 y0 (k,r,b,a) idx)*udE idx.1 =
   ∑ a'∈Finset.range (a+1),∑ b'∈Finset.range (b+1),
    locC ((Nat.choose a a':A)*(x0^2)^(a-a') *
     ((Nat.choose b b':A)*(y0^2)^(b-b'))) *
    (if r=0 then
     (udE (0,k,a',b') -
      ∑ idx:LocalBasisIdx m s,locC ((ufB m s 0 k a' b' idx:ℕ):A)*udE idx.1)
     else
     locC y0*(udE (0,k,a',b') -
      ∑ idx:LocalBasisIdx m s,locC ((ufB m s 0 k a' b' idx:ℕ):A)*udE idx.1) +
     locC x0*(udE (0,k+1,a',b') -
      ∑ idx:LocalBasisIdx m s,locC ((ufB m s 0 (k+1) a' b' idx:ℕ):A)*udE idx.1) +
     (udE (1,k,a',b') -
      ∑ idx:LocalBasisIdx m s,locC ((ufB m s 1 k a' b' idx:ℕ):A)*udE idx.1)):=by
  unfold udF ugP;rw[j,l]
  simp_rw[locC]
  have i: ∀ (f:ℕ->ℕ->LocalBasisIdx m s->LocalPoly A),
    (∑ idx:LocalBasisIdx m s,∑ a'∈Finset.range (a+1),∑ b'∈Finset.range (b+1),f a' b' idx) =
    ∑ a'∈Finset.range (a+1),∑ b'∈Finset.range (b+1),∑ idx:LocalBasisIdx m s,f a' b' idx:=by
   intro f;rw[Finset.sum_comm];apply Finset.sum_congr rfl;intro a' _;rw[Finset.sum_comm]
  rcases o with rfl | rfl
  .simp only[pow_zero,mul_one,↓reduceIte]
   have e:locR (A:=A)^k *
     (∑ a'∈Finset.range (a+1),C (C (C ((Nat.choose a a':A)*(x0^2)^(a-a'))))*locT^a') *
     (∑ b'∈Finset.range (b+1),C (C (C ((Nat.choose b b':A)*(y0^2)^(b-b'))))*localU^b') =
     ∑ a'∈Finset.range (a+1),∑ b'∈Finset.range (b+1),
      C (C (C ((Nat.choose a a':A)*(x0^2)^(a-a') *
       ((Nat.choose b b':A)*(y0^2)^(b-b')))))*udE (0,k,a',b'):=by
    conv_lhs=> arg 1;rw[Finset.mul_sum]
    rw[Finset.sum_mul];apply Finset.sum_congr rfl;intro a' _
    rw[Finset.mul_sum];apply Finset.sum_congr rfl;intro b' _
    unfold udE;simp only[pow_zero,one_mul,map_mul];ring
   rw[e]
   have g:(∑ idx:LocalBasisIdx m s,
     C (C (C (∑ a'∈Finset.range (a+1),∑ b'∈Finset.range (b+1),
      (Nat.choose a a':A)*(x0^2)^(a-a') *
       ((Nat.choose b b':A)*(y0^2)^(b-b')) *
       ((ufB m s 0 k a' b' idx:ℕ):A))))*udE idx.1) =
     ∑ a'∈Finset.range (a+1),∑ b'∈Finset.range (b+1),
      C (C (C ((Nat.choose a a':A)*(x0^2)^(a-a') *
       ((Nat.choose b b':A)*(y0^2)^(b-b'))))) *
      ∑ idx:LocalBasisIdx m s,
       C (C (C ((ufB m s 0 k a' b' idx:ℕ):A)))*udE idx.1:=by
    simp_rw[map_sum,Finset.sum_mul]
    rw[i];apply Finset.sum_congr rfl;intro a' _
    apply Finset.sum_congr rfl;intro b' _
    rw[Finset.mul_sum];apply Finset.sum_congr rfl;intro idx _
    simp only[map_mul];ring
   rw[g,<- Finset.sum_sub_distrib (G:=LocalPoly A)];apply Finset.sum_congr rfl;intro a' _
   rw[<- Finset.sum_sub_distrib (G:=LocalPoly A)];apply Finset.sum_congr rfl;intro b' _
   ring
  .simp only[pow_one,one_ne_zero,↓reduceIte]
   have e:locR (A:=A)^k*(C (C (C y0))+C (C (C x0))*locR+locW) *
     (∑ a'∈Finset.range (a+1),C (C (C ((Nat.choose a a':A)*(x0^2)^(a-a'))))*locT^a') *
     (∑ b'∈Finset.range (b+1),C (C (C ((Nat.choose b b':A)*(y0^2)^(b-b'))))*localU^b') =
     ∑ a'∈Finset.range (a+1),∑ b'∈Finset.range (b+1),
      C (C (C ((Nat.choose a a':A)*(x0^2)^(a-a') *
       ((Nat.choose b b':A)*(y0^2)^(b-b'))))) *
      (C (C (C y0))*udE (0,k,a',b') +
       C (C (C x0))*udE (0,k+1,a',b') +
       udE (1,k,a',b')):=by
    conv_lhs=> arg 1;rw[Finset.mul_sum]
    rw[Finset.sum_mul];apply Finset.sum_congr rfl;intro a' _
    rw[Finset.mul_sum];apply Finset.sum_congr rfl;intro b' _
    unfold udE;simp only[pow_zero,pow_one,one_mul,map_mul,pow_succ];ring
   rw[e]
   have g:(∑ idx:LocalBasisIdx m s,
     C (C (C (∑ a'∈Finset.range (a+1),∑ b'∈Finset.range (b+1),
      (Nat.choose a a':A)*(x0^2)^(a-a') *
       ((Nat.choose b b':A)*(y0^2)^(b-b')) *
       (y0*((ufB m s 0 k a' b' idx:ℕ):A) +
        x0*((ufB m s 0 (k+1) a' b' idx:ℕ):A) +
        ((ufB m s 1 k a' b' idx:ℕ):A)))))*udE idx.1) =
     ∑ a'∈Finset.range (a+1),∑ b'∈Finset.range (b+1),
      C (C (C ((Nat.choose a a':A)*(x0^2)^(a-a') *
       ((Nat.choose b b':A)*(y0^2)^(b-b'))))) *
      (C (C (C y0))*(∑ idx:LocalBasisIdx m s,
        C (C (C ((ufB m s 0 k a' b' idx:ℕ):A)))*udE idx.1) +
       C (C (C x0))*(∑ idx:LocalBasisIdx m s,
        C (C (C ((ufB m s 0 (k+1) a' b' idx:ℕ):A)))*udE idx.1) +
       (∑ idx:LocalBasisIdx m s,
        C (C (C ((ufB m s 1 k a' b' idx:ℕ):A)))*udE idx.1)):=by
    simp_rw[map_sum,Finset.sum_mul]
    rw[i];apply Finset.sum_congr rfl;intro a' _
    apply Finset.sum_congr rfl;intro b' _
    simp_rw[mul_add,Finset.mul_sum,<- Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro idx _
    simp only[map_mul,map_add];ring
   rw[g,<- Finset.sum_sub_distrib (G:=LocalPoly A)];apply Finset.sum_congr rfl;intro a' _
   rw[<- Finset.sum_sub_distrib (G:=LocalPoly A)];apply Finset.sum_congr rfl;intro b' _
   ring
 rw[n];apply upx;intro a' _
 apply upx;intro b' _
 apply d;split_ifs with hr0
 .exact u5s m s 0 k a' b' (by omega)
 .apply uwI
  .apply uwI
   .exact d _ _ (u5s m s 0 k a' b' (by omega))
   .exact d _ _ (u5s m s 0 (k+1) a' b' (by omega))
  .exact u5s m s 1 k a' b' (by omega)
noncomputable def evalContact {F:Type*} [CommRing F](Q:ContactPoly F)(P:Polynomial F):
  Polynomial F:=
 (Q.map (evalRingHom P)).eval P.derivative
lemma uAEq {F:Type*} [CommRing F](a b:ContactPoly F)(P:Polynomial F):
  evalContact (a+b) P=evalContact a P+evalContact b P:=by
 unfold evalContact;simp[Polynomial.map_add,eval_add]
lemma upN {F:Type*} [CommRing F](a b:ContactPoly F)(P:Polynomial F):
  evalContact (a*b) P=evalContact a P*evalContact b P:=by
 unfold evalContact;simp[Polynomial.map_mul,eval_mul]
lemma u4I {F:Type*} [CommRing F](a:F)(P:Polynomial F):
  evalContact (cC a) P=C a:=by
 unfold evalContact cC;simp
lemma uCAq {F:Type*} [CommRing F](P:Polynomial F):
  evalContact cX P=X:=by
 unfold evalContact cX;simp
lemma uCAr {F:Type*} [CommRing F](P:Polynomial F):
  evalContact cY P=P:=by
 unfold evalContact cY;simp
lemma uCAp {F:Type*} [CommRing F](P:Polynomial F):
  evalContact cR P=P.derivative:=by
 unfold evalContact cR;simp
lemma u4J {F ι:Type*} [CommRing F](S:Finset ι)(f:ι->ContactPoly F)(P:Polynomial F):
  evalContact (∑ i∈S,f i) P = ∑ i∈S,evalContact (f i) P:=by
 classical
 induction S using Finset.induction_on with
 | empty=> unfold evalContact;simp
 | insert a s ha ih=> rw[Finset.sum_insert ha,uAEq,ih,Finset.sum_insert ha]
lemma uy6 {F:Type*} [CommRing F](D W:ℕ)(h:1<=D)(Q:ContactPoly F)(P:Polynomial F)(d:P.natDegree<=D)(e:wdeg D Q<=W):
  (evalContact Q P).natDegree<=W:=by
 have g:P.derivative.natDegree<=D-1:=by
  exact (natDegree_derivative_le P).trans (Nat.sub_le_sub_right d 1)
 unfold evalContact
 rw[eval_eq_sum_range]
 refine (natDegree_sum_le _ _).trans (Finset.sup_le fun k _=> ?_)
 dsimp only[Function.comp_apply]
 rw[coeff_map]
 by_cases c:Q.coeff k=0
 .simp[c]
 .rw[coe_evalRingHom,eval_eq_sum_range,Finset.sum_mul]
  refine (natDegree_sum_le _ _).trans (Finset.sup_le fun j _=> ?_)
  by_cases a:(Q.coeff k).coeff j=0
  .simp[a]
  .have f:((Q.coeff k).coeff j).natDegree+j*D+k*(D-1)<=W:=by
    have b:((Q.coeff k).coeff j).coeff ((Q.coeff k).coeff j).natDegree≠0:=
     leadingCoeff_ne_zero.mpr a
    exact (ug4 D W Q).mp e k j _ b
   calc
    (((Q.coeff k).coeff j)*P^j*P.derivative^k).natDegree
     <= (((Q.coeff k).coeff j)*P^j).natDegree+(P.derivative^k).natDegree:=natDegree_mul_le
    _≤(((Q.coeff k).coeff j).natDegree+(P^j).natDegree)+k*P.derivative.natDegree:=
      Nat.add_le_add natDegree_mul_le natDegree_pow_le
    _≤((Q.coeff k).coeff j).natDegree+j*P.natDegree+k*(D-1):=by
      have:=natDegree_pow_le (p:=P) (n:=j)
      nlinarith
    _<=W:=by nlinarith
noncomputable def evalLocal {F:Type*} [CommRing F](x0 y0:F)(P:Polynomial F):
  LocalPoly F →+* Polynomial F:=
 eval₂RingHom
  (eval₂RingHom
   (eval₂RingHom C P.derivative)
   (P-C y0-(X-C x0)*P.derivative))
  ((X-C x0)^2)
lemma uwm {F:Type*} [CommRing F](x0 y0 a:F)(P:Polynomial F):
  evalLocal x0 y0 P (locC a)=C a:=by
 unfold evalLocal locC;simp
lemma uAd0 {F:Type*} [CommRing F](x0 y0:F)(P:Polynomial F):
  evalLocal x0 y0 P locR=P.derivative:=by
 unfold evalLocal locR;simp
lemma uAd2 {F:Type*} [CommRing F](x0 y0:F)(P:Polynomial F):
  evalLocal x0 y0 P locW=P-C y0-(X-C x0)*P.derivative:=by
 unfold evalLocal locW;simp
lemma uAd1 {F:Type*} [CommRing F](x0 y0:F)(P:Polynomial F):
  evalLocal x0 y0 P locT=(X-C x0)^2:=by
 unfold evalLocal locT;simp
lemma uCAt {F:Type*} [CommRing F] [CharP F 2](x0 y0:F)(P:Polynomial F):
  evalLocal x0 y0 P localU=P^2+C (y0^2):=by
 unfold localU
 rw[map_add,map_pow,map_mul,map_pow,uAd2,uAd1,uAd0]
 have h2:(2:Polynomial F)=0:=by simp[CharTwo.two_eq_zero]
 have c: ∀ a b:Polynomial F,(a-b)^2=a^2+b^2:=fun a b=> by
  calc
   (a-b)^2=a^2+b^2-2*a*b:=by ring
   _=a^2+b^2:=by rw[h2];ring
 rw[c,c,mul_pow,map_pow]
 have d: ∀ a:Polynomial F,a+a=0:=fun a=> by
  calc
   a+a=2*a:=by ring
   _=0:=by rw[h2,zero_mul]
 calc
  P^2+C y0^2+(X-C x0)^2*P.derivative^2+(X-C x0)^2*P.derivative^2
   = P^2+C y0^2+((X-C x0)^2*P.derivative^2+(X-C x0)^2*P.derivative^2):=by ring
  _=P^2+C y0^2:=by rw[d,add_zero]
lemma u4K {F:Type*} [CommRing F] [CharP F 2](x0 y0:F)(P:Polynomial F)(e:ℕ × ℕ × ℕ × ℕ):
  evalLocal x0 y0 P (udF x0 y0 e)=evalContact (ucS e) P:=by
 unfold udF ucS
 have h2:(2:Polynomial F)=0:=by simp[CharTwo.two_eq_zero]
 have d: ∀ a:Polynomial F,a+a=0:=fun a=> by
  calc
   a+a=2*a:=by ring
   _=0:=by rw[h2,zero_mul]
 have c: ∀ a b:Polynomial F,a-b=a+b:=fun a b=> by
  calc
   a-b=a+b-2*b:=by ring
   _=a+b:=by rw[h2];ring
 have g:evalLocal x0 y0 P (locC (x0^2)+locT)=X^2:=by
  rw[map_add,uwm,uAd1,map_pow,c]
  calc
   C x0^2+(X+C x0)^2=(C x0^2+C x0^2)+2*X*C x0+X^2:=by ring
   _=X^2:=by rw[d,h2];ring
 have h:evalLocal x0 y0 P (locC (y0^2)+localU)=P^2:=by
  rw[map_add,uwm,uCAt]
  calc
   C (y0^2)+(P^2+C (y0^2))=P^2+(C (y0^2)+C (y0^2)):=by ring
   _=P^2:=by rw[d,add_zero]
 have f:evalLocal x0 y0 P (locC y0+locC x0*locR+locW)=P+X*P.derivative:=by
  rw[map_add,map_add,map_mul,uwm,uwm,uAd0,uAd2]
  rw[c,c,c]
  calc
   C y0+C x0*P.derivative+(P+C y0+(X+C x0)*P.derivative)
    = (C y0+C y0)+(C x0*P.derivative+C x0*P.derivative)+(P+X*P.derivative):=by ring
   _=P+X*P.derivative:=by rw[d,d,zero_add,zero_add]
 simp only[map_mul,map_pow,uAd0,g,h,f,
  upN,uAEq,uCAp,uCAr,uCAq,
  show ∀ (Q:ContactPoly F) (n:ℕ),evalContact (Q^n) P=(evalContact Q P)^n from
   fun Q n=> by induction n with
    | zero=> unfold evalContact;simp
    | succ n ih=> rw[pow_succ,pow_succ,upN,ih]]
lemma uBOL {F:Type*} [CommRing F] [CharP F 2](x0:F)(P:Polynomial F):
  (X-C x0)^2∣P-C (P.eval x0)-(X-C x0)*P.derivative:=by
 let W:Polynomial F:=P-C (P.eval x0)-(X-C x0)*P.derivative
 have e:W.eval x0=0:=by simp[W]
 obtain ⟨Q,hQ⟩:=dvd_iff_isRoot.mpr e
 have c:P.derivative.derivative=0:=by
  ext n
  rw[coeff_derivative,coeff_derivative,coeff_zero]
  have h2:(((n+1:ℕ):F)+1)*((n:F)+1)=0:=by
   have f:2∣(n+2)*(n+1):=by
    rcases Nat.even_or_odd n with ⟨k,rfl⟩ | ⟨k,rfl⟩
    .exact ⟨(k+1)*(2*k+1),by ring⟩
    .exact ⟨(2*k+3)*(k+1),by ring⟩
   obtain ⟨t,ht⟩:=f
   have b:(((n+1:ℕ):F)+1)*((n:F)+1)=(((n+2)*(n+1):ℕ):F):=by
    push_cast;ring
   rw[b,ht,Nat.cast_mul,Nat.cast_ofNat,CharTwo.two_eq_zero,zero_mul]
  calc
   P.coeff (n+1+1)*(((n+1:ℕ):F)+1)*((n:F)+1)
    = P.coeff (n+1+1)*((((n+1:ℕ):F)+1)*((n:F)+1)):=by ring
   _=0:=by rw[h2,mul_zero]
 have a:W.derivative=0:=by
  dsimp[W]
  rw[derivative_sub,derivative_sub,derivative_C,sub_zero,derivative_mul,
   derivative_sub,derivative_X,derivative_C,sub_zero,one_mul,c,mul_zero,add_zero,sub_self]
 have d:Q.eval x0=0:=by
  rw[hQ,derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,one_mul] at a
  have h:=congrArg (fun R:Polynomial F=> R.eval x0) a
  simpa using h
 obtain ⟨R,hR⟩:=dvd_iff_isRoot.mpr d
 refine ⟨R,?_⟩
 change W=_
 rw[hQ,hR,sq,mul_assoc]
lemma uAHO {F:Type*} [CommRing F] [CharP F 2](x0 y0:F)(P:Polynomial F)(c:P.eval x0=y0) {H:LocalPoly F} {m:ℕ}(b:twOrdGE H m):
  (X-C x0)^(2*m)∣evalLocal x0 y0 P H:=by
 have a:(X-C x0)^2∣(P-C y0-(X-C x0)*P.derivative):=by
  rw[<- c];exact uBOL x0 P
 rw[evalLocal];change (X-C x0)^(2*m)∣eval₂ _ _ H;rw[eval₂_eq_sum_range];apply Finset.dvd_sum;intro p _
 change (X-C x0)^(2*m)∣eval₂ _ _ (H.coeff p)*_;rw[eval₂_eq_sum_range,Finset.sum_mul];apply Finset.dvd_sum;intro q _
 by_cases d:p+q < m
 .have e:(H.coeff p).coeff q=0:=b p q d
  simp[e]
 .have f:m<=p+q:=by omega
  have h1:(X-C x0)^(2*q)∣(P-C y0-(X-C x0)*P.derivative)^q:=by
   rw[pow_mul];exact pow_dvd_pow_of_dvd a q
  have h2:(X-C x0)^(2*p)=((X-C x0)^2)^p:=by rw[pow_mul]
  have h3:(X-C x0)^(2*m)∣(X-C x0)^(2*q)*(X-C x0)^(2*p):=by
   rw[<- pow_add];exact pow_dvd_pow _ (by omega)
  rw[<- h2,mul_assoc];exact h3.trans (dvd_mul_of_dvd_right (mul_dvd_mul h1 dvd_rfl) _)
noncomputable def ubu {F:Type*} [CommRing F](Q:ContactPoly (Polynomial F))(z:F):
  ContactPoly F:=
 Q.map (Polynomial.mapRingHom (Polynomial.mapRingHom (evalRingHom z)))
noncomputable def evalZLocal {F:Type*} [CommRing F](H:LocalPoly (Polynomial F))(z:F):
  LocalPoly F:=
 H.map (Polynomial.mapRingHom (Polynomial.mapRingHom (evalRingHom z)))
lemma uAEr {F:Type*} [CommRing F](a b:LocalPoly (Polynomial F))(z:F):
  evalZLocal (a+b) z=evalZLocal a z+evalZLocal b z:=by
 unfold evalZLocal;simp[Polynomial.map_add]
lemma usr {F:Type*} [CommRing F](a b:LocalPoly (Polynomial F))(z:F):
  evalZLocal (a*b) z=evalZLocal a z*evalZLocal b z:=by
 unfold evalZLocal;simp[Polynomial.map_mul]
lemma uwo {F:Type*} [CommRing F](a:Polynomial F)(z:F):
  evalZLocal (locC a) z=locC (a.eval z):=by
 unfold evalZLocal locC;simp
lemma uCAw {F:Type*} [CommRing F](z:F):
  evalZLocal (locR:LocalPoly (Polynomial F)) z=locR:=by
 unfold evalZLocal locR;simp
lemma uAuO {F:Type*} [CommRing F](z:F):
  evalZLocal (locW:LocalPoly (Polynomial F)) z=locW:=by
 unfold evalZLocal locW;simp
lemma uAuN {F:Type*} [CommRing F](z:F):
  evalZLocal (locT:LocalPoly (Polynomial F)) z=locT:=by
 unfold evalZLocal locT;simp
lemma uCAx {F:Type*} [CommRing F](z:F):
  evalZLocal (localU:LocalPoly (Polynomial F)) z=localU:=by
 unfold localU;rw[uAEr,usr]
 simp[evalZLocal,locW,locT,locR]
lemma uya {F:Type*} [CommRing F](x0:F)(y0:Polynomial F)(e:ℕ × ℕ × ℕ × ℕ)(z:F):
  evalZLocal (udF (C x0) y0 e) z=udF x0 (y0.eval z) e:=by
 unfold udF
 have a: ∀ (H:LocalPoly (Polynomial F)) (n:ℕ),
   evalZLocal (H^n) z=(evalZLocal H z)^n:=fun H n=> by
  unfold evalZLocal;rw[Polynomial.map_pow]
 simp[usr,uAEr,a,uCAw,uAuO,
  uAuN,uCAx,uwo]
lemma utd {F:Type*} [CommRing F](e:ℕ × ℕ × ℕ × ℕ)(z:F):
  ubu (ucS e) z=ucS e:=by
 unfold ucS ubu cR cY cX;simp[Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add]
lemma utc {F:Type*} [CommRing F](a:Polynomial F)(z:F):
  ubu (cC a) z=cC (a.eval z):=by
 unfold ubu cC;simp
lemma u9B {F:Type*} [CommRing F] {H:LocalPoly (Polynomial F)} {m:ℕ}(h:twOrdGE H m)(z:F):twOrdGE (evalZLocal H z) m:=by
 intro p q hpq;unfold evalZLocal twCoeff;rw[coeff_map,coe_mapRingHom,coeff_map,show (H.coeff p).coeff q=0 from h p q hpq,map_zero]
lemma uAAg {F I J:Type*} [Field F] [Fintype I] [Fintype J](L:(I->F) →ₗ[F] (J->F))(c:Fintype.card J < Fintype.card I):
  ∃ v:I->F,v≠0/\L v=0:=by
 by_contra h
 push Not at h
 have a:Function.Injective L:=by
  rw[<- LinearMap.ker_eq_bot,Submodule.eq_bot_iff];intro v hv
  by_contra hne
  exact h v hne hv
 have b:=LinearMap.finrank_le_finrank_of_injective a;rw[Module.finrank_pi,Module.finrank_pi] at b;omega
lemma uCBb {K a j:Type*} [Field K]
  [Fintype a] [Fintype j] [DecidableEq a](T:(j->K) →ₗ[K] (a->K))(hT:Function.Injective T):
  ∃ I0:Finset a,
   I0.card+Fintype.card j=Fintype.card a /\
   ∀ v:a->K,(∀ b ∉ I0,v b=0)->v∈LinearMap.range T->v=0:=by
 classical
 let P (S:Finset a):Prop:=
  ∀ v:a->K,(∀ b ∉ S,v b=0)->v∈LinearMap.range T->v=0
 have y:P ∅ :=fun v hv _=> by funext b;exact hv b (Finset.notMem_empty b)
 let l:=Finset.univ.filter P
 have o:l.Nonempty:=⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_univ _,y⟩⟩
 obtain ⟨I0,hI0_mem,hI0_max⟩:=Finset.exists_max_image l Finset.card o
 have m:P I0:=(Finset.mem_filter.mp hI0_mem).2
 let g:Submodule K (a->K):=
  {carrier:={ v | ∀ b ∉ I0,v b=0 }
   add_mem':=fun ha hb b h=> by simp[ha b h,hb b h]
   zero_mem':=fun _ _=> rfl
   smul_mem':=fun c _ ha b h=> by simp[ha b h] }
 have r:Disjoint g (LinearMap.range T):=by
  rw[Submodule.disjoint_def];exact m
 have t:g ⊔ LinearMap.range T = ⊤ :=by
  rw[eq_top_iff]
  intro v _
  rw[show v = ∑ b:a,v b • Pi.single b 1 from by
   funext b';simp[Finset.sum_apply,Pi.single_apply]]
  apply Submodule.sum_mem
  intro b _
  apply Submodule.smul_mem
  by_cases hb:b∈I0
  .exact Submodule.mem_sup_left (fun b' hb'=> by
    have ab:b'≠b:=fun h=> hb' (h ▸ hb)
    simp[Pi.single_apply,ab])
  ·
   have k: ¬ P (insert b I0):=by
    intro x
    have s:insert b I0∈l:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,x⟩
    have aa:=hI0_max (insert b I0) s
    rw[Finset.card_insert_of_notMem hb] at aa
    omega
   unfold P at k;push Not at k
   rcases k with ⟨w,hw_supp,hw_rng,hw_ne⟩
   have ac:w b≠0:=by
    intro h0
    apply hw_ne
    exact m w (fun b' hb'=> by
     by_cases d:b'=b
     .subst d;exact h0
     .exact hw_supp b' (by simp[hb',d])) hw_rng
   let u:a->K:=w-w b • Pi.single b (1:K)
   have hu:u∈g:=by
    intro b' hb'
    by_cases d:b'=b
    .subst d;simp[u]
    .have h0:=hw_supp b' (by simp[hb',d])
     simp[u,h0,d]
   have z:Pi.single b (1:K)=(-(w b)⁻¹ • u)+(w b)⁻¹ • w:=by
    funext b'
    simp only[u,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
    by_cases d:b'=b
    .subst d;simp[inv_mul_cancel₀ ac]
    .simp[d]
   rw[z]
   exact Submodule.add_mem_sup (Submodule.smul_mem _ _ hu) (Submodule.smul_mem _ _ hw_rng)
 have n:=Submodule.finrank_sup_add_finrank_inf_eq g (LinearMap.range T)
 rw[t,r.eq_bot,finrank_top,finrank_bot,add_zero,Module.finrank_pi] at n
 have q:Module.finrank K (LinearMap.range T)=Fintype.card j:=by
  rw[LinearMap.finrank_range_of_inj hT,Module.finrank_pi]
 have p:Module.finrank K g=I0.card:=by
  let e:g ≃ₗ[K] (I0->K):=
   {toFun:=fun v i=> v.1 i.1
    invFun:=fun f=> ⟨fun b=> if h:b∈I0 then f ⟨b,h⟩ else 0,
     fun b hb=> dif_neg hb⟩
    left_inv:=fun ⟨v,hv⟩=> Subtype.ext (funext fun b=> by
     by_cases h:b∈I0
     .simp[h]
     .simp[h,(hv b h).symm])
    right_inv:=fun f=> funext fun ⟨b,hb⟩=> by simp[hb]
    map_add':=fun _ _=> rfl
    map_smul':=fun _ _=> rfl }
  rw[LinearEquiv.finrank_eq e,Module.finrank_pi,Fintype.card_coe]
 rw[q,p] at n
 exact ⟨I0,n.symm,m⟩
noncomputable def uhA {F:Type*} [CommRing F] {wY W_F d m s:ℕ}(x0 y0:F)(b:KerDIdx wY W_F d->F)(c:ℕ × ℕ × ℕ × ℕ)(a:LocalBasisIdx m s):F:=
 let (q2,j2,a2,b2):=c
 ∑ e1:KerDIdx wY W_F d,
  let (k1,r1,b1,a1):=e1.1
  b e1 *
  ∑ a'∈Finset.range (a1+1),
   ∑ b'∈Finset.range (b1+1),
    (Nat.choose a1 a':F)*(x0^2)^(a1-a') *
    ((Nat.choose b1 b':F)*(y0^2)^(b1-b')) *
    (if r1=0 then
     ((ufB m s q2 (k1+j2) (a'+a2) (b'+b2) a:ℕ):F)
     else
     y0*((ufB m s q2 (k1+j2) (a'+a2) (b'+b2) a:ℕ):F) +
     x0*((ufB m s q2 (k1+1+j2) (a'+a2) (b'+b2) a:ℕ):F) +
     ((ufB m s (q2+1) (k1+j2) (a'+a2) (b'+b2) a:ℕ):F))
lemma uACZ {F:Type*} [CommRing F] [CharP F 2] {wY W_F d m s:ℕ}(aa:0<wY)(hd:d<=s)(x0 y0:F)(h:KerDIdx wY W_F d->F)(g:ℕ × ℕ × ℕ × ℕ)(w:g.1+g.2.1<=s-d):
  twOrdGE ((∑ e1:KerDIdx wY W_F d,locC (h e1)*udF x0 y0 e1.1)*udE g -
   ∑ idx:LocalBasisIdx m s,locC (uhA x0 y0 h g idx)*udE idx.1) m:=by
 have j: ∀ (c:F) (H:LocalPoly F),twOrdGE H m->twOrdGE (locC c*H) m:=fun c H hH=> by
  simpa using ulc (unY (locC c)) hH
 have t:(∑ e1:KerDIdx wY W_F d,locC (h e1)*udF x0 y0 e1.1)*udE g -
   ∑ idx:LocalBasisIdx m s,locC (uhA x0 y0 h g idx)*udE idx.1 =
   ∑ e1:KerDIdx wY W_F d,locC (h e1) *
    (udF x0 y0 e1.1*udE g -
     ∑ idx:LocalBasisIdx m s,locC (
      let (k1,r1,b1,a1):=e1.1
      let (q2,j2,a2,b2):=g
      ∑ a'∈Finset.range (a1+1),∑ b'∈Finset.range (b1+1),
       (Nat.choose a1 a':F)*(x0^2)^(a1-a') *
       ((Nat.choose b1 b':F)*(y0^2)^(b1-b')) *
       (if r1=0 then
        ((ufB m s q2 (k1+j2) (a'+a2) (b'+b2) idx:ℕ):F)
        else
        y0*((ufB m s q2 (k1+j2) (a'+a2) (b'+b2) idx:ℕ):F) +
        x0*((ufB m s q2 (k1+1+j2) (a'+a2) (b'+b2) idx:ℕ):F) +
        ((ufB m s (q2+1) (k1+j2) (a'+a2) (b'+b2) idx:ℕ):F))) *
      udE idx.1):=by
  rw[Finset.sum_mul]
  unfold uhA
  simp_rw[locC,map_sum,Finset.sum_mul]
  rw[Finset.sum_comm,<- Finset.sum_sub_distrib (G:=LocalPoly F)]
  apply Finset.sum_congr rfl;intro e1 _
  have k: ∀ x y z:LocalPoly F,x*(y-z)=x*y-x*z:=fun x y z=>
   eq_sub_of_add_eq (G:=LocalPoly F) (by rw[<- mul_add,sub_add_cancel (G:=LocalPoly F)])
  rw[mul_assoc,k];congr 1
  refine (Finset.sum_congr rfl fun idx _=> ?_).trans (Finset.mul_sum _ _ _).symm
  simp only[map_mul,map_sum,Finset.mul_sum,Finset.sum_mul,mul_assoc]
 rw[t]
 apply upx;intro e1 _
 apply j
 rcases e1 with ⟨⟨k1,r1,b1,a1⟩,he1⟩
 rcases g with ⟨q2,j2,a2,b2⟩
 dsimp only at w ⊢
 have ab:=(uew wY W_F d aa k1 r1 b1 a1).mp he1
 have p:(locC (x0^2)+locT)^a1 =
   ∑ a'∈Finset.range (a1+1),locC ((Nat.choose a1 a':F)*(x0^2)^(a1-a'))*locT^a':=by
  rw[add_comm,add_pow (R:=LocalPoly F)];apply Finset.sum_congr rfl;intro a' _
  have o:locC (x0^2)^(a1-a')*(Nat.choose a1 a':LocalPoly F) =
    locC ((Nat.choose a1 a':F)*(x0^2)^(a1-a')):=by
   unfold locC;simp only[map_mul,map_pow,map_natCast];ring
  rw[mul_assoc,o];ring
 have q:(locC (y0^2)+localU)^b1 =
   ∑ b'∈Finset.range (b1+1),locC ((Nat.choose b1 b':F)*(y0^2)^(b1-b'))*localU^b':=by
  rw[add_comm,add_pow (R:=LocalPoly F)];apply Finset.sum_congr rfl;intro b' _
  have o:locC (y0^2)^(b1-b')*(Nat.choose b1 b':LocalPoly F) =
    locC ((Nat.choose b1 b':F)*(y0^2)^(b1-b')):=by
   unfold locC;simp only[map_mul,map_pow,map_natCast];ring
  rw[mul_assoc,o];ring
 have r: ∀ (f:ℕ->ℕ->LocalBasisIdx m s->LocalPoly F),
   (∑ idx:LocalBasisIdx m s,∑ a'∈Finset.range (a1+1),∑ b'∈Finset.range (b1+1),f a' b' idx) =
   ∑ a'∈Finset.range (a1+1),∑ b'∈Finset.range (b1+1),∑ idx:LocalBasisIdx m s,f a' b' idx:=by
  intro f;rw[Finset.sum_comm];apply Finset.sum_congr rfl;intro a' _;rw[Finset.sum_comm]
 have v:r1=0\/r1=1:=by omega
 rcases v with rfl | rfl
 .have n:udF x0 y0 (k1,0,b1,a1)*udE (q2,j2,a2,b2) -
    ∑ idx:LocalBasisIdx m s,locC (
     ∑ a'∈Finset.range (a1+1),∑ b'∈Finset.range (b1+1),
      (Nat.choose a1 a':F)*(x0^2)^(a1-a') *
      ((Nat.choose b1 b':F)*(y0^2)^(b1-b')) *
      ((ufB m s q2 (k1+j2) (a'+a2) (b'+b2) idx:ℕ):F))*udE idx.1 =
    ∑ a'∈Finset.range (a1+1),∑ b'∈Finset.range (b1+1),
     locC ((Nat.choose a1 a':F)*(x0^2)^(a1-a') *
      ((Nat.choose b1 b':F)*(y0^2)^(b1-b'))) *
     (udE (q2,k1+j2,a'+a2,b'+b2) -
      ∑ idx:LocalBasisIdx m s,locC ((ufB m s q2 (k1+j2) (a'+a2) (b'+b2) idx:ℕ):F) *
       udE idx.1):=by
   unfold udF;rw[pow_zero,mul_one,p,q]
   have l:locR^k1 *
     (∑ a'∈Finset.range (a1+1),locC ((Nat.choose a1 a':F)*(x0^2)^(a1-a'))*locT^a') *
     (∑ b'∈Finset.range (b1+1),locC ((Nat.choose b1 b':F)*(y0^2)^(b1-b'))*localU^b') *
     udE (q2,j2,a2,b2) =
     ∑ a'∈Finset.range (a1+1),∑ b'∈Finset.range (b1+1),
      locC ((Nat.choose a1 a':F)*(x0^2)^(a1-a') *
       ((Nat.choose b1 b':F)*(y0^2)^(b1-b'))) *
      udE (q2,k1+j2,a'+a2,b'+b2):=by
    conv_lhs=> arg 1;arg 1;rw[Finset.mul_sum]
    rw[Finset.sum_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl;intro a' _
    conv_lhs=> arg 1;rw[Finset.mul_sum]
    rw[Finset.sum_mul]
    apply Finset.sum_congr rfl;intro b' _
    unfold udE locC;simp only[map_mul,pow_add];ring
   rw[l]
   simp_rw[locC,map_sum,Finset.sum_mul]
   rw[r,<- Finset.sum_sub_distrib (G:=LocalPoly F)]
   apply Finset.sum_congr rfl;intro a' _
   rw[<- Finset.sum_sub_distrib (G:=LocalPoly F)]
   apply Finset.sum_congr rfl;intro b' _
   have k: ∀ x y z:LocalPoly F,x*(y-z)=x*y-x*z:=fun x y z=>
   eq_sub_of_add_eq (G:=LocalPoly F) (by rw[<- mul_add,sub_add_cancel (G:=LocalPoly F)])
   rw[k];congr 1
   refine (Finset.sum_congr rfl fun idx _=> ?_).trans (Finset.mul_sum _ _ _).symm
   simp only[map_mul];ring
  simp only[↓reduceIte]
  rw[n]
  apply upx;intro a' _;apply upx;intro b' _;apply j
  exact u5s m s q2 (k1+j2) (a'+a2) (b'+b2) (by omega)
 .have n:udF x0 y0 (k1,1,b1,a1)*udE (q2,j2,a2,b2) -
    ∑ idx:LocalBasisIdx m s,locC (
     ∑ a'∈Finset.range (a1+1),∑ b'∈Finset.range (b1+1),
      (Nat.choose a1 a':F)*(x0^2)^(a1-a') *
      ((Nat.choose b1 b':F)*(y0^2)^(b1-b')) *
      (y0*((ufB m s q2 (k1+j2) (a'+a2) (b'+b2) idx:ℕ):F) +
       x0*((ufB m s q2 (k1+1+j2) (a'+a2) (b'+b2) idx:ℕ):F) +
       ((ufB m s (q2+1) (k1+j2) (a'+a2) (b'+b2) idx:ℕ):F))) *
     udE idx.1 =
    ∑ a'∈Finset.range (a1+1),∑ b'∈Finset.range (b1+1),
     locC ((Nat.choose a1 a':F)*(x0^2)^(a1-a') *
      ((Nat.choose b1 b':F)*(y0^2)^(b1-b'))) *
     (locC y0*(udE (q2,k1+j2,a'+a2,b'+b2) -
       ∑ idx:LocalBasisIdx m s,locC ((ufB m s q2 (k1+j2) (a'+a2) (b'+b2) idx:ℕ):F)*udE idx.1) +
      locC x0*(udE (q2,k1+1+j2,a'+a2,b'+b2) -
       ∑ idx:LocalBasisIdx m s,locC ((ufB m s q2 (k1+1+j2) (a'+a2) (b'+b2) idx:ℕ):F)*udE idx.1) +
      (udE (q2+1,k1+j2,a'+a2,b'+b2) -
       ∑ idx:LocalBasisIdx m s,locC ((ufB m s (q2+1) (k1+j2) (a'+a2) (b'+b2) idx:ℕ):F)*udE idx.1)):=by
   unfold udF;rw[pow_one,p,q]
   have l:locR^k1*(locC y0+locC x0*locR+locW) *
     (∑ a'∈Finset.range (a1+1),locC ((Nat.choose a1 a':F)*(x0^2)^(a1-a'))*locT^a') *
     (∑ b'∈Finset.range (b1+1),locC ((Nat.choose b1 b':F)*(y0^2)^(b1-b'))*localU^b') *
     udE (q2,j2,a2,b2) =
     ∑ a'∈Finset.range (a1+1),∑ b'∈Finset.range (b1+1),
      locC ((Nat.choose a1 a':F)*(x0^2)^(a1-a') *
       ((Nat.choose b1 b':F)*(y0^2)^(b1-b'))) *
      (locC y0*udE (q2,k1+j2,a'+a2,b'+b2) +
       locC x0*udE (q2,k1+1+j2,a'+a2,b'+b2) +
       udE (q2+1,k1+j2,a'+a2,b'+b2)):=by
    conv_lhs=> arg 1;arg 1;rw[Finset.mul_sum]
    rw[Finset.sum_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl;intro a' _
    conv_lhs=> arg 1;rw[Finset.mul_sum]
    rw[Finset.sum_mul]
    apply Finset.sum_congr rfl;intro b' _
    unfold udE locC;simp only[map_mul,pow_add,pow_succ];ring
   rw[l]
   simp_rw[locC,map_sum,Finset.sum_mul]
   rw[r,<- Finset.sum_sub_distrib (G:=LocalPoly F)]
   apply Finset.sum_congr rfl;intro a' _
   rw[<- Finset.sum_sub_distrib (G:=LocalPoly F)]
   apply Finset.sum_congr rfl;intro b' _
   have k: ∀ x y z:LocalPoly F,x*(y-z)=x*y-x*z:=fun x y z=>
    eq_sub_of_add_eq (G:=LocalPoly F) (by rw[<- mul_add,sub_add_cancel (G:=LocalPoly F)])
   simp_rw[mul_add,k,Finset.mul_sum]
   have h3: ∀ (f1 f2 f3:LocalBasisIdx m s->LocalPoly F),
     (∑ i,f1 i)+(∑ i,f2 i)+(∑ i,f3 i) = ∑ i,(f1 i+f2 i+f3 i):=by
    intro f1 f2 f3;rw[<- Finset.sum_add_distrib,<- Finset.sum_add_distrib]
   rw[show ∀ a b c d e f:LocalPoly F,(a-d)+(b-e)+(c-f)=(a+b+c)-(d+e+f) by intros;ring]
   refine congrArg₂ (· - ·) rfl ?_
   rw[h3];apply Finset.sum_congr rfl;intro idx _
   simp only[map_mul,map_add];ring
  simp only[one_ne_zero,↓reduceIte]
  rw[n]
  apply upx;intro a' _;apply upx;intro b' _;apply j
  apply uwI
  .apply uwI
   .exact j _ _ (u5s m s q2 (k1+j2) (a'+a2) (b'+b2) (by omega))
   .exact j _ _ (u5s m s q2 (k1+1+j2) (a'+a2) (b'+b2) (by omega))
  .exact u5s m s (q2+1) (k1+j2) (a'+a2) (b'+b2) (by omega)
end LocalRing
def yWeightSum (wY W s:ℕ):ℕ:=
 ∑ e∈ulV wY W s,(2*e.2.2.1+e.2.1)
def uAnZ (wY b r:ℕ):ℕ:=
 let a:=b/(2*wY);let c:=b/2+1
 r*((a+1)*c-wY*a*(a+1)/2) +
  (a*(a+1)*c-wY*a*(a+1)*(2*a+1)/3)
def uACk (wY W s:ℕ):ℕ:=
 ∑ k∈Finset.range (s+1),
  ∑ r∈Finset.range 2,
   if k+r<=s then
    let a:=k*(wY-1)+r*wY
    if a<=W then uAnZ wY (W-a) r
    else 0
   else 0
private lemma uDhD (wY c r:ℕ)(ae:0<wY):
  let a:=c/(2*wY)
  ∑ b∈Finset.range (a+1),(2*b+r)*((c-2*b*wY)/2+1) =
   uAnZ wY c r:=by
 intro a
 let d:=c/2+1
 have aa: ∀ b∈Finset.range (a+1),
   (2*b+r)*((c-2*b*wY)/2+1)=(2*b+r)*(d-b*wY):=by
  intro b hb
  have f:b<=a:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
  have ac:2*(b*wY)<=c:=by
   have h1:b*(2*wY)<=c/(2*wY)*(2*wY):=Nat.mul_le_mul_right _ f
   have h2:c/(2*wY)*(2*wY)<=c:=Nat.div_mul_le_self c (2*wY)
   linarith
  have ad:(c-2*b*wY)/2=c/2-b*wY:=by
   rw[show 2*b*wY=2*(b*wY) by ring];omega
  have af:b*wY<=c/2:=by omega
  congr 1;dsimp[d];omega
 rw[Finset.sum_congr rfl aa]
 have s:(∑ b∈Finset.range (a+1),(2*b+r)*(d-b*wY)) =
   r*(∑ b∈Finset.range (a+1),(d-b*wY)) +
   (∑ b∈Finset.range (a+1),2*b*(d-b*wY)):=by
  rw[Finset.mul_sum,<- Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro b _;ring
 rw[s]
 have o: ∑ b∈Finset.range (a+1),(d-b*wY) =
   (a+1)*d-wY*a*(a+1)/2:=by
  have g:=uAXZ wY c ae
  dsimp only at g
  rw[<- g];apply Finset.sum_congr rfl;intro b hb
  have f:b<=a:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
  have ac:2*(b*wY)<=c:=by
   have h1:b*(2*wY)<=c/(2*wY)*(2*wY):=Nat.mul_le_mul_right _ f
   have h2:c/(2*wY)*(2*wY)<=c:=Nat.div_mul_le_self c (2*wY)
   linarith
  have ad:(c-2*b*wY)/2=c/2-b*wY:=by
   rw[show 2*b*wY=2*(b*wY) by ring];omega
  dsimp[d];omega
 have l:a*wY<=d:=by
  have h0:2*(a*wY)<=c:=by
   have:=Nat.div_mul_le_self c (2*wY);dsimp[a] at *;linarith
  dsimp[d];omega
 have p: ∑ b∈Finset.range (a+1),2*b*(d-b*wY) =
   a*(a+1)*d-wY*a*(a+1)*(2*a+1)/3:=by
  have e: ∀ n:ℕ,3∣n*(n+1)*(2*n+1):=by
   intro n
   have hm:n % 3<3:=Nat.mod_lt n (by norm_num)
   set q:=n/3;set t:=n % 3
   have h:n=3*q+t:=by omega
   rw[h];interval_cases t
   .exact ⟨q*(3*q+1)*(6*q+1),by ring⟩
   .exact ⟨(3*q+1)*(3*q+2)*(2*q+1),by ring⟩
   .exact ⟨(3*q+2)*(q+1)*(6*q+5),by ring⟩
  have z: ∀ n:ℕ,n<=a+1 ->
    (∑ b∈Finset.range n,((2*b*(d-b*wY):ℕ):ℤ)) =
     (((n-1)*n*d:ℕ):ℤ)-(wY:ℤ)*(((n-1)*n*(2*(n-1)+1)/3:ℕ):ℤ):=by
   intro n h
   induction n with
   | zero=> simp
   | succ m ih=>
     rw[Finset.sum_range_succ,ih (by omega)]
     have ab:m*wY<=d:=(Nat.mul_le_mul_right wY (by omega:m<=a)).trans l
     have w:m*(m+1)*(2*m+1)/3 =
       (m-1)*m*(2*(m-1)+1)/3+2*m*m:=by
      cases m with
      | zero=> simp
      | succ k=>
        simp only[Nat.add_sub_cancel]
        obtain ⟨u,hu⟩:=e k
        obtain ⟨v,hv⟩:=e (k+1)
        rw[hu,hv,Nat.mul_div_right _ (by norm_num),Nat.mul_div_right _ (by norm_num)]
        have ag:3*v=3*u+6*((k+1)*(k+1)):=by
         rw[<- hu,<- hv];ring
        have h2:2*(k+1)*(k+1)=2*((k+1)*(k+1)):=by ring
        rw[h2];omega
     rw[Nat.add_sub_cancel,w]
     have y:((2*m*(d-m*wY):ℕ):ℤ)=2*(m:ℤ)*((d:ℤ)-(m:ℤ)*(wY:ℤ)):=by
      rw[Nat.cast_mul,Nat.cast_sub ab];push_cast;ring
     rw[y]
     cases m with
     | zero=> simp
     | succ k=> simp only[Nat.add_sub_cancel];push_cast;ring
  have j:wY*a*(a+1)*(2*a+1)/3<=a*(a+1)*d:=by
   cases hb:a with
   | zero=> simp
   | succ k=>
     have i:(k+1)*wY<=d:=by rwa [<- hb]
     have h3:2*(k+1)+1<=3*(k+1):=by omega
     have h1:wY*(k+1)*(k+1+1)*(2*(k+1)+1) <=
       3*((k+1)*(k+1+1)*d):=by
      calc
       wY*(k+1)*(k+1+1)*(2*(k+1)+1)
        <= wY*(k+1)*(k+1+1)*(3*(k+1)):=Nat.mul_le_mul_left _ h3
       _=3*((k+1)*(k+1+1)*((k+1)*wY)):=by ring
       _≤3*((k+1)*(k+1+1)*d):=by
         exact Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left _ i)
     omega
  have x:wY*a*(a+1)*(2*a+1)/3 =
    wY*(a*(a+1)*(2*a+1)/3):=by
   rw[show wY*a*(a+1)*(2*a+1)=wY*(a*(a+1)*(2*a+1)) by ring]
   exact Nat.mul_div_assoc wY (e a)
  have hZ:((∑ b∈Finset.range (a+1),2*b*(d-b*wY):ℕ):ℤ) =
    ((a*(a+1)*d-wY*a*(a+1)*(2*a+1)/3:ℕ):ℤ):=by
   rw[Nat.cast_sum,z (a+1) le_rfl,Nat.add_sub_cancel,Nat.cast_sub j,x]
   push_cast;ring
  exact_mod_cast hZ
 rw[o,p];rfl
lemma uD10 (wY W s:ℕ)(d:0<wY):
  yWeightSum wY W s=uACk wY W s:=by
 unfold yWeightSum ulV uACk;rw[Finset.sum_biUnion]
 .apply Finset.sum_congr rfl;intro k _
  rw[Finset.sum_biUnion]
  .apply Finset.sum_congr rfl;intro r _
   by_cases c:k+r<=s
   .simp only[c,↓reduceIte]
    by_cases a:k*(wY-1)+r*wY<=W
    .simp only[a,↓reduceIte]
     rw[Finset.sum_biUnion]
     .trans ∑ b∈Finset.range ((W-(k*(wY-1)+r*wY))/(2*wY)+1),
        (2*b+r)*((W-(k*(wY-1)+r*wY)-2*b*wY)/2+1)
      .apply Finset.sum_congr rfl;intro b _
       rw[Finset.sum_image]
       .simp[Finset.sum_const,smul_eq_mul,mul_comm]
       .intro f _ a2 _ h;exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2
      .exact uDhD wY (W-(k*(wY-1)+r*wY)) r d
     .intro g _ b2 _ hne
      dsimp only[Function.onFun];rw[Finset.disjoint_left];intro x hx1 hx2
      simp only[Finset.mem_image] at hx1 hx2;rcases hx1 with ⟨_,_,rfl⟩;rcases hx2 with ⟨_,_,h⟩
      exact hne (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1.symm
    .simp[a]
   .simp[c]
  .intro e _ r2 _ hne
   dsimp only[Function.onFun];rw[Finset.disjoint_left];intro x hx1 hx2
   split_ifs at hx1<;>[skip;simp at hx1;simp at hx1]
   split_ifs at hx2<;>[skip;simp at hx2;simp at hx2]
   simp only[Finset.mem_biUnion,Finset.mem_image] at hx1 hx2;rcases hx1 with ⟨_,_,_,_,rfl⟩;rcases hx2 with ⟨_,_,_,_,h⟩
   exact hne (Prod.mk.inj (Prod.mk.inj h).2).1.symm
 .intro i _ k2 _ hne
  dsimp only[Function.onFun];rw[Finset.disjoint_left];intro x hx1 hx2
  simp only[Finset.mem_biUnion] at hx1 hx2;rcases hx1 with ⟨e,_,hx1⟩;rcases hx2 with ⟨r2,_,hx2⟩
  split_ifs at hx1<;>[skip;simp at hx1;simp at hx1]
  split_ifs at hx2<;>[skip;simp at hx2;simp at hx2]
  simp only[Finset.mem_biUnion,Finset.mem_image] at hx1 hx2;rcases hx1 with ⟨_,_,_,_,rfl⟩;rcases hx2 with ⟨_,_,_,_,h⟩
  exact hne (Prod.mk.inj h).1.symm
noncomputable def wYZ {F:Type*} [CommRing F](dy:ℕ)(P:ContactPoly (Polynomial F)):ℕ:=
 P.support.sup fun k=>
  (P.coeff k).support.sup fun j=>
   ((P.coeff k).coeff j).support.sup fun i=>
    (((P.coeff k).coeff j).coeff i).natDegree+dy*j
lemma wYZ_le_iff {F:Type*} [CommRing F](dy D:ℕ)(P:ContactPoly (Polynomial F)):
  wYZ dy P<=D ↔
   ∀ k j i,((P.coeff k).coeff j).coeff i≠0 ->
    (((P.coeff k).coeff j).coeff i).natDegree+dy*j<=D:=by
 unfold wYZ;simp only[Finset.sup_le_iff,mem_support_iff];constructor
 .intro h k j i hi
  have a:(P.coeff k).coeff j≠0:=fun h0=> hi (by simp[h0])
  have b:P.coeff k≠0:=fun h0=> a (by simp[h0])
  exact h k b j a i hi
 .intro h k _ j _ i hi
  exact h k j i hi
lemma unG {F:Type*} [CommRing F] {dy D:ℕ} {P:ContactPoly (Polynomial F)}(h:wYZ dy P<=D)(k j i:ℕ):
  (((P.coeff k).coeff j).coeff i).natDegree<=D:=by
 by_cases h0:((P.coeff k).coeff j).coeff i=0
 .simp[h0]
 .have:=(wYZ_le_iff dy D P).mp h k j i h0;omega
lemma wYZ_mul {F:Type*} [CommRing F] [IsDomain F](dy:ℕ) {P Q:ContactPoly (Polynomial F)}(hP:P≠0)(hQ:Q≠0):
  wYZ dy (P*Q)=wYZ dy P+wYZ dy Q:=by
 classical
 apply le_antisymm
 .rw[wYZ_le_iff]
  intro k j i hne
  rw[coeff_mul,um8,um8] at hne
  have al:((((P*Q).coeff k).coeff j).coeff i).natDegree+dy*j<=wYZ dy P+wYZ dy Q:=by
   rw[coeff_mul,um8,um8]
   have aJ:(∑ x∈Finset.antidiagonal k,((P.coeff x.1*Q.coeff x.2).coeff j).coeff i).natDegree <=
     wYZ dy P+wYZ dy Q-dy*j:=by
    refine (natDegree_sum_le _ _).trans (Finset.sup_le fun x hx=> ?_)
    dsimp only[Function.comp_apply]
    rw[coeff_mul,um8]
    refine (natDegree_sum_le _ _).trans (Finset.sup_le fun y hy=> ?_)
    dsimp only[Function.comp_apply]
    rw[coeff_mul]
    refine (natDegree_sum_le _ _).trans (Finset.sup_le fun z hz=> ?_)
    dsimp only[Function.comp_apply]
    by_cases f:((P.coeff x.1).coeff y.1).coeff z.1*((Q.coeff x.2).coeff y.2).coeff z.2=0
    .simp[f]
    .have az:=(wYZ_le_iff dy (wYZ dy P) P).mp le_rfl x.1 y.1 z.1 (left_ne_zero_of_mul f)
     have aA:=(wYZ_le_iff dy (wYZ dy Q) Q).mp le_rfl x.2 y.2 z.2 (right_ne_zero_of_mul f)
     have b:y.1+y.2=j:=Finset.mem_antidiagonal.mp hy
     have aI:(((P.coeff x.1).coeff y.1).coeff z.1*((Q.coeff x.2).coeff y.2).coeff z.2).natDegree <=
       (((P.coeff x.1).coeff y.1).coeff z.1).natDegree+(((Q.coeff x.2).coeff y.2).coeff z.2).natDegree:=
      natDegree_mul_le
     have:dy*j=dy*y.1+dy*y.2:=by rw[<- b];ring
     omega
   obtain ⟨x,_,hne1⟩:=Finset.exists_ne_zero_of_sum_ne_zero hne
   rw[coeff_mul,um8] at hne1
   obtain ⟨y,hy,hne2⟩:=Finset.exists_ne_zero_of_sum_ne_zero hne1
   rw[coeff_mul] at hne2
   obtain ⟨z,_,hne3⟩:=Finset.exists_ne_zero_of_sum_ne_zero hne2
   have az:=(wYZ_le_iff dy (wYZ dy P) P).mp le_rfl x.1 y.1 z.1 (left_ne_zero_of_mul hne3)
   have aA:=(wYZ_le_iff dy (wYZ dy Q) Q).mp le_rfl x.2 y.2 z.2 (right_ne_zero_of_mul hne3)
   have b:y.1+y.2=j:=Finset.mem_antidiagonal.mp hy
   have:dy*j=dy*y.1+dy*y.2:=by rw[<- b];ring
   omega
  exact al
 ·
  let g (R:ContactPoly (Polynomial F)):Finset (ℕ × ℕ × ℕ × ℕ):=
   R.support.biUnion fun k=>
    (R.coeff k).support.biUnion fun j=>
     ((R.coeff k).coeff j).support.biUnion fun i=>
      (((R.coeff k).coeff j).coeff i).support.image fun t=> (k,j,i,t)
  have c: ∀ (R:ContactPoly (Polynomial F)) (k j i t:ℕ),
    (k,j,i,t)∈g R↔(((R.coeff k).coeff j).coeff i).coeff t≠0:=by
   intro R k j i t
   simp only[g,Finset.mem_biUnion,Finset.mem_image,mem_support_iff,Prod.mk.injEq]
   constructor
   .rintro ⟨k',_,j',_,i',_,t',ht',rfl,rfl,rfl,rfl⟩;exact ht'
   .intro ht
    have d:((R.coeff k).coeff j).coeff i≠0:=fun h=> ht (by simp[h])
    have b:(R.coeff k).coeff j≠0:=fun h=> d (by simp[h])
    have n:R.coeff k≠0:=fun h=> b (by simp[h])
    exact ⟨k,n,j,b,i,d,t,ht,rfl,rfl,rfl,rfl⟩
  have ak: ∀ (R:ContactPoly (Polynomial F)),R≠0->(g R).Nonempty:=by
   intro R hR
   obtain ⟨k,n⟩:=Polynomial.support_nonempty.mpr hR
   obtain ⟨j,b⟩:=Polynomial.support_nonempty.mpr (mem_support_iff.mp n)
   obtain ⟨i,d⟩:=Polynomial.support_nonempty.mpr (mem_support_iff.mp b)
   obtain ⟨t,ht⟩:=Polynomial.support_nonempty.mpr (mem_support_iff.mp d)
   exact ⟨(k,j,i,t),(c R k j i t).mpr (mem_support_iff.mp ht)⟩
  let m (p:ℕ × ℕ × ℕ × ℕ):ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ:=
   toLex (p.2.2.2+dy*p.2.1,toLex (p.1,toLex (p.2.1,p.2.2.1)))
  obtain ⟨pM,hpM_mem,hpM_max⟩:=Finset.exists_max_image (g P) m (ak P hP)
  obtain ⟨qM,hqM_mem,hqM_max⟩:=Finset.exists_max_image (g Q) m (ak Q hQ)
  have ax:wYZ dy P=pM.2.2.2+dy*pM.2.1:=by
   apply le_antisymm
   .rw[wYZ_le_iff];intro k j i d
    have a:=leadingCoeff_ne_zero.mpr d
    have s:=hpM_max (k,j,i,(((P.coeff k).coeff j).coeff i).natDegree) ((c P _ _ _ _).mpr a)
    exact (Prod.Lex.le_iff.mp s).elim le_of_lt (fun h=> h.1.le)
   .have aa:=(c P _ _ _ _).mp hpM_mem
    have o:((P.coeff pM.1).coeff pM.2.1).coeff pM.2.2.1≠0:=fun h=> aa (by simp[h])
    have q:=le_natDegree_of_ne_zero aa
    have r:=(wYZ_le_iff dy (wYZ dy P) P).mp le_rfl pM.1 pM.2.1 pM.2.2.1 o
    exact (Nat.add_le_add_right q _).trans r
  have ay:wYZ dy Q=qM.2.2.2+dy*qM.2.1:=by
   apply le_antisymm
   .rw[wYZ_le_iff];intro k j i d
    have a:=leadingCoeff_ne_zero.mpr d
    have s:=hqM_max (k,j,i,(((Q.coeff k).coeff j).coeff i).natDegree) ((c Q _ _ _ _).mpr a)
    exact (Prod.Lex.le_iff.mp s).elim le_of_lt (fun h=> h.1.le)
   .have ab:=(c Q _ _ _ _).mp hqM_mem
    have o:((Q.coeff qM.1).coeff qM.2.1).coeff qM.2.2.1≠0:=fun h=> ab (by simp[h])
    have q:=le_natDegree_of_ne_zero ab
    have r:=(wYZ_le_iff dy (wYZ dy Q) Q).mp le_rfl qM.1 qM.2.1 qM.2.2.1 o
    exact (Nat.add_le_add_right q _).trans r
  have l: ∀ k1 k2 j1 j2 i1 i2 t1 t2,
    k1+k2=pM.1+qM.1->j1+j2=pM.2.1+qM.2.1 ->
    i1+i2=pM.2.2.1+qM.2.2.1->t1+t2=pM.2.2.2+qM.2.2.2 ->
    (((P.coeff k1).coeff j1).coeff i1).coeff t1*(((Q.coeff k2).coeff j2).coeff i2).coeff t2≠0 ->
    (k1,j1,i1,t1)=pM/\(k2,j2,i2,t2)=qM:=by
   intro k1 k2 j1 j2 i1 i2 t1 t2 n b d ht f
   have ai:=hpM_max (k1,j1,i1,t1) ((c P _ _ _ _).mpr (left_ne_zero_of_mul f))
   have aj:=hqM_max (k2,j2,i2,t2) ((c Q _ _ _ _).mpr (right_ne_zero_of_mul f))
   have aM:t1+dy*j1<=pM.2.2.2+dy*pM.2.1:=
    (Prod.Lex.le_iff.mp ai).elim le_of_lt (fun h=> h.1.le)
   have aN:t2+dy*j2<=qM.2.2.2+dy*qM.2.1:=
    (Prod.Lex.le_iff.mp aj).elim le_of_lt (fun h=> h.1.le)
   have aK:(t1+dy*j1)+(t2+dy*j2)=(pM.2.2.2+dy*pM.2.1)+(qM.2.2.2+dy*qM.2.1):=by
    have:(t1+t2)+dy*(j1+j2)=(pM.2.2.2+qM.2.2.2)+dy*(pM.2.1+qM.2.1):=by rw[ht,b]
    linarith
   have av:t1+dy*j1=pM.2.2.2+dy*pM.2.1:=by omega
   have aw:t2+dy*j2=qM.2.2.2+dy*qM.2.1:=by omega
   have ae:toLex (k1,toLex (j1,i1))<=toLex (pM.1,toLex (pM.2.1,pM.2.2.1)):=by
    rcases Prod.Lex.le_iff.mp ai with a | ⟨_,h2⟩
    .exfalso;dsimp[m] at a;omega
    .exact h2
   have ag:toLex (k2,toLex (j2,i2))<=toLex (qM.1,toLex (qM.2.1,qM.2.2.1)):=by
    rcases Prod.Lex.le_iff.mp aj with a | ⟨_,h2⟩
    .exfalso;dsimp[m] at a;omega
    .exact h2
   have aG:k1<=pM.1:=(Prod.Lex.le_iff.mp ae).elim le_of_lt (fun h=> h.1.le)
   have aH:k2<=qM.1:=(Prod.Lex.le_iff.mp ag).elim le_of_lt (fun h=> h.1.le)
   have ap:k1=pM.1:=by omega
   have aq:k2=qM.1:=by omega
   have af:toLex (j1,i1)<=toLex (pM.2.1,pM.2.2.1):=by
    rcases Prod.Lex.le_iff.mp ae with a | ⟨_,h2⟩
    .exfalso;simp at a;omega
    .exact h2
   have ah:toLex (j2,i2)<=toLex (qM.2.1,qM.2.2.1):=by
    rcases Prod.Lex.le_iff.mp ag with a | ⟨_,h2⟩
    .exfalso;simp at a;omega
    .exact h2
   have aE:j1<=pM.2.1:=(Prod.Lex.le_iff.mp af).elim le_of_lt (fun h=> h.1.le)
   have aF:j2<=qM.2.1:=(Prod.Lex.le_iff.mp ah).elim le_of_lt (fun h=> h.1.le)
   have ac:j1=pM.2.1:=by omega
   have ad:j2=qM.2.1:=by omega
   have aC:i1<=pM.2.2.1:=by
    rcases Prod.Lex.le_iff.mp af with a | ⟨_,h2⟩
    .exfalso;simp at a;omega
    .exact h2
   have aD:i2<=qM.2.2.1:=by
    rcases Prod.Lex.le_iff.mp ah with a | ⟨_,h2⟩
    .exfalso;simp at a;omega
    .exact h2
   have am:i1=pM.2.2.1:=by omega
   have an:i2=qM.2.2.1:=by omega
   have ar:t1=pM.2.2.2:=by rw[ac] at av;omega
   have au:t2=qM.2.2.2:=by rw[ad] at aw;omega
   exact ⟨Prod.ext ap (Prod.ext ac (Prod.ext am ar)),
    Prod.ext aq (Prod.ext ad (Prod.ext an au))⟩
  have v:
    ((((P*Q).coeff (pM.1+qM.1)).coeff (pM.2.1+qM.2.1)).coeff (pM.2.2.1+qM.2.2.1)).coeff
     (pM.2.2.2+qM.2.2.2)≠0:=by
   rw[coeff_mul,um8,um8,um8]
   rw[Finset.sum_eq_single (pM.1,qM.1)]
   .rw[coeff_mul,um8,um8]
    rw[Finset.sum_eq_single (pM.2.1,qM.2.1)]
    .rw[coeff_mul,um8]
     rw[Finset.sum_eq_single (pM.2.2.1,qM.2.2.1)]
     .rw[coeff_mul]
      rw[Finset.sum_eq_single (pM.2.2.2,qM.2.2.2)]
      .exact mul_ne_zero ((c P _ _ _ _).mp hpM_mem) ((c Q _ _ _ _).mp hqM_mem)
      .intro w hw hne
       by_contra hnz
       have:=l pM.1 qM.1 pM.2.1 qM.2.1 pM.2.2.1 qM.2.2.1 w.1 w.2
        rfl rfl rfl (Finset.mem_antidiagonal.mp hw) hnz
       exact hne (Prod.ext (congrArg (fun t=> t.2.2.2) this.1) (congrArg (fun t=> t.2.2.2) this.2))
      .intro e;simp at e
     .intro x hx hne
      rw[coeff_mul];apply Finset.sum_eq_zero;intro w hw
      by_contra hnz
      have:=l pM.1 qM.1 pM.2.1 qM.2.1 x.1 x.2 w.1 w.2
       rfl rfl (Finset.mem_antidiagonal.mp hx) (Finset.mem_antidiagonal.mp hw) hnz
      exact hne (Prod.ext (congrArg (fun t=> t.2.2.1) this.1) (congrArg (fun t=> t.2.2.1) this.2))
     .intro e;simp at e
    .intro y hy hne
     rw[coeff_mul,um8];apply Finset.sum_eq_zero;intro x hx
     rw[coeff_mul];apply Finset.sum_eq_zero;intro w hw
     by_contra hnz
     have:=l pM.1 qM.1 y.1 y.2 x.1 x.2 w.1 w.2
      rfl (Finset.mem_antidiagonal.mp hy) (Finset.mem_antidiagonal.mp hx) (Finset.mem_antidiagonal.mp hw) hnz
     exact hne (Prod.ext (congrArg (fun t=> t.2.1) this.1) (congrArg (fun t=> t.2.1) this.2))
    .intro e;simp at e
   .intro z hz hne
    rw[coeff_mul,um8,um8];apply Finset.sum_eq_zero;intro y hy
    rw[coeff_mul,um8];apply Finset.sum_eq_zero;intro x hx
    rw[coeff_mul];apply Finset.sum_eq_zero;intro w hw
    by_contra hnz
    have:=l z.1 z.2 y.1 y.2 x.1 x.2 w.1 w.2
     (Finset.mem_antidiagonal.mp hz) (Finset.mem_antidiagonal.mp hy)
     (Finset.mem_antidiagonal.mp hx) (Finset.mem_antidiagonal.mp hw) hnz
    exact hne (Prod.ext (congrArg (fun t=> t.1) this.1) (congrArg (fun t=> t.1) this.2))
   .intro e;simp at e
  have ao:(((P*Q).coeff (pM.1+qM.1)).coeff (pM.2.1+qM.2.1)).coeff (pM.2.2.1+qM.2.2.1)≠0:=
   fun h0=> v (by simp[h0])
  have aB:pM.2.2.2+qM.2.2.2 <=
    ((((P*Q).coeff (pM.1+qM.1)).coeff (pM.2.1+qM.2.1)).coeff (pM.2.2.1+qM.2.2.1)).natDegree:=
   le_natDegree_of_ne_zero v
  have aL:=(wYZ_le_iff dy (wYZ dy (P*Q)) (P*Q)).mp le_rfl
   (pM.1+qM.1) (pM.2.1+qM.2.1) (pM.2.2.1+qM.2.2.1) ao
  rw[ax,ay]
  have:dy*(pM.2.1+qM.2.1)=dy*pM.2.1+dy*qM.2.1:=by ring
  omega
lemma uBP8 {F:Type*} [CommRing F] [IsDomain F] {D_ZF:ℕ}
  {Q H:ContactPoly (Polynomial F)}(e:Q.map (Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.compRingHom (X^2))))=H^2)(f:wYZ 1 Q<=D_ZF):
  wYZ 2 H<=D_ZF:=by
 by_cases a:H=0
 .subst a;simp[wYZ]
 .have c:wYZ 2 (H^2)=2*wYZ 2 H:=by
   rw[sq,wYZ_mul 2 a a];omega
  have d:wYZ 2 (Q.map (Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.compRingHom (X^2)))))<=2*D_ZF:=by
   rw[wYZ_le_iff];intro k j i hnz;simp only[coe_mapRingHom,coeff_map,coe_compRingHom] at hnz ⊢
   have b:((Q.coeff k).coeff j).coeff i≠0:=by
    intro h0;exact hnz (by rw[h0,zero_comp])
   have h1:=(wYZ_le_iff 1 D_ZF Q).mp f k j i b
   have g:(((Q.coeff k).coeff j).coeff i |>.comp (X^2)).natDegree <=
     2*(((Q.coeff k).coeff j).coeff i).natDegree:=
    natDegree_comp_le.trans ((Nat.mul_le_mul_left _ (natDegree_X_pow_le 2)).trans (by omega))
   omega
  rw[e,c] at d;omega
lemma uAVa {F:Type*} [Field F] {wY W s m dy:ℕ}(n:1<=wY)(x0:F)(y0:Polynomial F)(h:y0.natDegree<=dy)(e:KerDIdx wY W s)(c:LocalBasisIdx m s):
  (ugP m s (C x0) y0 e.1 c).natDegree<=dy*(2*e.1.2.2.1+e.1.2.1):=by
 rcases e with ⟨⟨k,r,b,a⟩,he⟩
 have l:=(uew wY W s (by omega) k r b a).mp he
 unfold ugP
 refine (natDegree_sum_le _ _).trans (Finset.sup_le fun a' _=> ?_)
 refine (natDegree_sum_le _ _).trans (Finset.sup_le fun b' hb'=> ?_)
 have j:b'<=b:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hb')
 have f:(((Nat.choose a a':Polynomial F)*(C x0^2)^(a-a'))).natDegree=0:=by
  have:(Nat.choose a a':Polynomial F)*(C x0^2)^(a-a') =
    C ((Nat.choose a a':F)*(x0^2)^(a-a')):=by simp
  rw[this,natDegree_C]
 have i:((Nat.choose b b':Polynomial F)*(y0^2)^(b-b')).natDegree<=2*dy*(b-b'):=by
  calc
   _≤(Nat.choose b b':Polynomial F).natDegree+((y0^2)^(b-b')).natDegree:=
      natDegree_mul_le
   _≤0+(b-b')*(y0^2).natDegree:=by
      rw[natDegree_natCast];exact Nat.add_le_add_left natDegree_pow_le 0
   _≤(b-b')*(2*dy):=by
      rw[zero_add];exact Nat.mul_le_mul_left _ (natDegree_pow_le.trans (by omega))
   _=2*dy*(b-b'):=by ring
 have d:(if r=0 then
    ((ufB m s 0 k a' b' c:ℕ):Polynomial F)
    else
    y0*((ufB m s 0 k a' b' c:ℕ):Polynomial F) +
    C x0*((ufB m s 0 (k+1) a' b' c:ℕ):Polynomial F) +
    ((ufB m s 1 k a' b' c:ℕ):Polynomial F)).natDegree<=dy*r:=by
  split_ifs with hr0
  .simp[natDegree_natCast]
  .have g:r=1:=by omega
   subst g;rw[mul_one]
   refine (natDegree_add_le _ _).trans (max_le ?_ (by simp[natDegree_natCast]))
   refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
   .exact natDegree_mul_le.trans (by simp[natDegree_natCast,h])
   .exact natDegree_mul_le.trans (by simp[natDegree_C,natDegree_natCast])
 calc
  _≤((Nat.choose a a':Polynomial F)*(C x0^2)^(a-a') *
      ((Nat.choose b b':Polynomial F)*(y0^2)^(b-b'))).natDegree+dy*r:=
     natDegree_mul_le.trans (Nat.add_le_add_left d _)
  _≤(0+2*dy*(b-b'))+dy*r:=
     Nat.add_le_add_right (natDegree_mul_le.trans (by rw[f];exact Nat.add_le_add_left i 0)) _
  _<=dy*(2*b+r):=by have:b-b'<=b:=Nat.sub_le b b';nlinarith
lemma uAAP {F:Type*} [CommRing F] [CharP F 2] {wY W s dy D:ℕ}(g:0<wY)(c:KerDIdx wY W s->Polynomial F)(h:wYZ dy (∑ e:KerDIdx wY W s,cC (c e)*ucS e.1)<=D):
  ∀ e:KerDIdx wY W s,c e≠0->(c e).natDegree+dy*(2*e.1.2.2.1+e.1.2.1)<=D:=by
 intro ⟨⟨k,r,b,a⟩,he⟩ hne;have i:=((uew wY W s g k r b a).mp he).1;rcases (show r=0\/r=1 by omega) with rfl | rfl
 .have d:(((∑ e:KerDIdx wY W s,cC (c e)*ucS e.1).coeff k).coeff (2*b)).coeff (2*a) =
    c ⟨(k,0,b,a),he⟩:=by
   rw[uha g];simp[he]
  have f:=(wYZ_le_iff dy D _).mp h k (2*b) (2*a) (d.symm ▸ hne);rw[d] at f;simpa using f
 .have d:(((∑ e:KerDIdx wY W s,cC (c e)*ucS e.1).coeff k).coeff (2*b+1)).coeff (2*a) =
    c ⟨(k,1,b,a),he⟩:=by
   rw[uha g];have h1:(2*b+1) % 2=1:=by omega
   have h2:(2*a) % 2=0:=by omega
   have h3:(2*b+1)/2=b:=by omega
   have h4:(2*a)/2=a:=by omega
   simp[h1,h2,h3,h4,he]
  have f:=(wYZ_le_iff dy D _).mp h k (2*b+1) (2*a) (d.symm ▸ hne);rw[d] at f;simpa using f
lemma uAif {F:Type*} [Field F] {wY W_F d m s dy D_ZF:ℕ}(o:1<=wY)(x0:F)(y0:Polynomial F)(j:y0.natDegree<=dy)(c:KerDIdx wY W_F d->Polynomial F)(f: ∀ e1,c e1≠0->(c e1).natDegree+dy*(2*e1.1.2.2.1+e1.1.2.1)<=D_ZF)(a:ℕ × ℕ × ℕ × ℕ)(b:LocalBasisIdx m s):
  (uhA (C x0) y0 c a b).natDegree<=D_ZF:=by
 unfold uhA
 refine (natDegree_sum_le _ _).trans (Finset.sup_le fun e1 _=> ?_)
 by_cases h0:c e1=0
 .simp[h0]
 .rcases e1 with ⟨⟨k1,r1,b1,a1⟩,he1⟩
  have n:=(uew wY W_F d (by omega) k1 r1 b1 a1).mp he1
  have e:=f ⟨(k1,r1,b1,a1),he1⟩ h0
  dsimp only at e
  refine natDegree_mul_le.trans ((Nat.add_le_add_left ?_ _).trans e)
  refine (natDegree_sum_le _ _).trans (Finset.sup_le fun a' _=> ?_)
  refine (natDegree_sum_le _ _).trans (Finset.sup_le fun b' hb'=> ?_)
  have l:b'<=b1:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hb')
  have h:(((Nat.choose a1 a':Polynomial F)*(C x0^2)^(a1-a'))).natDegree=0:=by
   have:(Nat.choose a1 a':Polynomial F)*(C x0^2)^(a1-a') =
     C ((Nat.choose a1 a':F)*(x0^2)^(a1-a')):=by simp
   rw[this,natDegree_C]
  have k:((Nat.choose b1 b':Polynomial F)*(y0^2)^(b1-b')).natDegree<=2*dy*(b1-b'):=by
   calc
    _<=(Nat.choose b1 b':Polynomial F).natDegree+((y0^2)^(b1-b')).natDegree:=natDegree_mul_le
    _<=0+(b1-b')*(y0^2).natDegree:=by rw[natDegree_natCast];exact Nat.add_le_add_left natDegree_pow_le 0
    _<=(b1-b')*(2*dy):=by rw[zero_add];exact Nat.mul_le_mul_left _ (natDegree_pow_le.trans (by omega))
    _=2*dy*(b1-b'):=by ring
  have g:(if r1=0 then
     ((ufB m s a.1 (k1+a.2.1) (a'+a.2.2.1) (b'+a.2.2.2) b:ℕ):Polynomial F)
     else
     y0*((ufB m s a.1 (k1+a.2.1) (a'+a.2.2.1) (b'+a.2.2.2) b:ℕ):Polynomial F) +
     C x0*((ufB m s a.1 (k1+1+a.2.1) (a'+a.2.2.1) (b'+a.2.2.2) b:ℕ):Polynomial F) +
     ((ufB m s (a.1+1) (k1+a.2.1) (a'+a.2.2.1) (b'+a.2.2.2) b:ℕ):Polynomial F)).natDegree
     <= dy*r1:=by
   split_ifs with hr0
   .simp[natDegree_natCast]
   .have i:r1=1:=by omega
    subst i;rw[mul_one]
    refine (natDegree_add_le _ _).trans (max_le ?_ (by simp[natDegree_natCast]))
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    .exact natDegree_mul_le.trans (by simp[natDegree_natCast,j])
    .exact natDegree_mul_le.trans (by simp[natDegree_C,natDegree_natCast])
  calc
   _≤((Nat.choose a1 a':Polynomial F)*(C x0^2)^(a1-a') *
       ((Nat.choose b1 b':Polynomial F)*(y0^2)^(b1-b'))).natDegree+dy*r1:=
      natDegree_mul_le.trans (Nat.add_le_add_left g _)
   _≤(0+2*dy*(b1-b'))+dy*r1:=
      Nat.add_le_add_right (natDegree_mul_le.trans (by rw[h];exact Nat.add_le_add_left k 0)) _
   _<=dy*(2*b1+r1):=by have:b1-b'<=b1:=Nat.sub_le b1 b';nlinarith
lemma u9H {F:Type*} [CommRing F] [CharP F 2] {wY W s dy D:ℕ}(h:0<wY)(c:KerDIdx wY W s->Polynomial F)(d: ∀ e:KerDIdx wY W s,c e≠0->(c e).natDegree+dy*(2*e.1.2.2.1+e.1.2.1)<=D):
  wYZ dy (∑ e:KerDIdx wY W s,cC (c e)*ucS e.1)<=D:=by
 rw[wYZ_le_iff];intro k j i hnz;rw[uha h] at hnz ⊢
 by_cases f:j % 2=0/\i % 2=0
 .simp only[f,and_self,↓reduceIte] at hnz ⊢
  split_ifs at hnz ⊢ with hm1
  .have a:=d ⟨(k,0,j/2,i/2),hm1⟩ hnz
   dsimp only at a;have b:2*(j/2)+0=j:=by omega
   rw[b] at a;exact a
  .exact absurd rfl hnz
 .simp only[f,↓reduceIte] at hnz ⊢
  by_cases h10:j % 2=1/\i % 2=0
  .simp only[h10,and_self,↓reduceIte] at hnz ⊢
   split_ifs at hnz ⊢ with hm2
   .have a:=d ⟨(k,1,j/2,i/2),hm2⟩ hnz
    dsimp only at a;have b:2*(j/2)+1=j:=by omega
    rw[b] at a;exact a
   .exact absurd rfl hnz
  .simp only[h10,↓reduceIte] at hnz ⊢
   by_cases g:j % 2=0/\i % 2=1/\0<k
   .simp only[g,and_self,↓reduceIte] at hnz ⊢
    split_ifs at hnz ⊢ with hm3
    .have a:=d ⟨(k-1,1,j/2,i/2),hm3⟩ hnz
     dsimp only at a;have b:j<=2*(j/2)+1:=by omega
     nlinarith
    .exact absurd rfl hnz
   .simp only[g,↓reduceIte] at hnz;exact absurd rfl hnz
lemma uCBi {F ι:Type*} [Field F] [CharP F 2] [Fintype ι](x:ι->F)(y:ι->Polynomial F) {dy wY W0 s0 m0 D_ZF:ℕ}(q:1<=wY)(hy: ∀ i,(y i).natDegree<=dy)(z:dy*(W0/wY)<=D_ZF)(ak:Fintype.card ι*rankKerD m0 s0*(D_ZF+1)+dy*yWeightSum wY W0 s0 <
   udw wY W0 s0*(D_ZF+1)):
  ∃ (Q:ContactPoly (Polynomial F))(f_coord:KerDIdx wY W0 s0->Polynomial F),
   Q = ∑ e:KerDIdx wY W0 s0,cC (f_coord e)*ucS e.1 /\
   Q≠0/\contactDeriv Q=0/\Q.natDegree<=s0/\wdeg wY Q<=W0 /\
   wYZ dy Q<=D_ZF /\
   (∀ e:KerDIdx wY W0 s0,(f_coord e).natDegree+dy*(2*e.1.2.2.1+e.1.2.1)<=D_ZF) /\
   ∀ i:ι,twOrdGE (∑ e:KerDIdx wY W0 s0,locC (f_coord e)*udF (C (x i)) (y i) e.1) m0:=by
 classical
 let cap (e:KerDIdx wY W0 s0):ℕ:=D_ZF+1-dy*(2*e.1.2.2.1+e.1.2.1)
 have n: ∀ e:KerDIdx wY W0 s0,dy*(2*e.1.2.2.1+e.1.2.1)<=D_ZF:=by
  intro ⟨⟨k,r,b,a⟩,he⟩;have f:=(uew wY W0 s0 (by omega) k r b a).mp he
  have h1:(2*b+r)*wY<=W0:=by nlinarith only[f.2.2]
  have h2:2*b+r<=W0/wY:=(Nat.le_div_iff_mul_le (by omega:0<wY)).mpr h1
  exact (Nat.mul_le_mul_left dy h2).trans z
 let I:=Σ e:KerDIdx wY W0 s0,Fin (cap e);let J:=ι × LocalBasisIdx m0 s0 × Fin (D_ZF+1)
 let d (v:I->F) (e:KerDIdx wY W0 s0):Polynomial F:=
  ∑ t:Fin (cap e),C (v ⟨e,t⟩)*X^t.val
 let L:(I->F) →ₗ[F] (J->F):=
  {toFun:=fun v j=>
    let (i,idx,t):=j
    (∑ e:KerDIdx wY W0 s0,d v e*ugP m0 s0 (C (x i)) (y i) e.1 idx).coeff t.val
   map_add':=by
    intro s v2;funext ⟨i,idx,t⟩
    have m: ∀ e,d (s+v2) e=d s e+d v2 e:=fun e=> by
     dsimp[d];simp[add_mul,Finset.sum_add_distrib]
    simp only[m,add_mul,Finset.sum_add_distrib,coeff_add,udi,Pi.add_apply]
   map_smul':=by
    intro a v;funext ⟨i,idx,t⟩
    have m: ∀ e,d (a • v) e=C a*d v e:=fun e=> by
     dsimp[d];simp[Finset.mul_sum,mul_assoc]
    simp only[m,mul_assoc,<- Finset.mul_sum,udi,coeff_C_mul,Pi.smul_apply,
     smul_eq_mul,RingHom.id_apply] }
 have aa:Fintype.card J<Fintype.card I:=by
  have al:Fintype.card I+dy*yWeightSum wY W0 s0=udw wY W0 s0*(D_ZF+1):=by
   simp only[I,Fintype.card_sigma,Fintype.card_fin]
   have w:dy*yWeightSum wY W0 s0 = ∑ e:KerDIdx wY W0 s0,dy*(2*e.1.2.2.1+e.1.2.1):=by
    unfold yWeightSum;rw[Finset.mul_sum,<- Finset.sum_coe_sort]
   rw[w,<- Finset.sum_add_distrib]
   trans ∑ _e:KerDIdx wY W0 s0,(D_ZF+1)
   .apply Finset.sum_congr rfl;intro e _
    have ah:=n e;dsimp[cap];omega
   .rw[Finset.sum_const,Finset.card_univ,smul_eq_mul,u3u wY W0 s0 (by omega)]
  simp only[J,Fintype.card_prod,Fintype.card_fin,u3v m0 s0,<- mul_assoc];omega
 obtain ⟨v,hv_ne,hLv⟩:=uAAg L aa;let Q:ContactPoly (Polynomial F):=∑ e:KerDIdx wY W0 s0,cC (d v e)*ucS e.1
 have ad:Q≠0:=by
  intro o;apply hv_ne;funext ⟨e,t⟩
  have ag:d v e=0:=by
   rcases e with ⟨⟨k,r,b,a⟩,he⟩;have hr:=((uew wY W0 s0 (by omega) k r b a).mp he).1
   rcases (show r=0\/r=1 by omega) with rfl | rfl
   .have h:=congrArg (fun P:ContactPoly (Polynomial F)=> ((P.coeff k).coeff (2*b)).coeff (2*a)) o
    dsimp only[Q] at h;rw[uha (by omega),coeff_zero,coeff_zero,coeff_zero] at h
    simpa [he] using h
   .have h:=congrArg (fun P:ContactPoly (Polynomial F)=> ((P.coeff k).coeff (2*b+1)).coeff (2*a)) o
    dsimp only[Q] at h;rw[uha (by omega),coeff_zero,coeff_zero,coeff_zero] at h
    have h1:(2*b+1) % 2=1:=by omega
    have h2:(2*a) % 2=0:=by omega
    have h3:(2*b+1)/2=b:=by omega
    have h4:(2*a)/2=a:=by omega
    simpa [h1,h2,h3,h4,he] using h
  have ht:=congrArg (fun p:Polynomial F=> p.coeff t.val) ag
  dsimp only[d] at ht;rw[udi,coeff_zero,Finset.sum_eq_single t] at ht
  .simpa [coeff_C_mul,coeff_X_pow] using ht
  .intro t' _ hne;have:t'.val≠t.val:=fun h=> hne (Fin.ext h)
   simp[coeff_C_mul,coeff_X_pow,this.symm]
  .intro h;exact absurd (Finset.mem_univ _) h
 have l:contactDeriv Q=0/\Q.natDegree<=s0/\wdeg wY Q<=W0:=by
  refine (upr q Q).mpr ⟨d v,rfl,?_⟩;intro c' hc';funext ⟨⟨k,r,b,a⟩,he⟩
  have hr:=((uew wY W0 s0 (by omega) k r b a).mp he).1
  rcases (show r=0\/r=1 by omega) with rfl | rfl
  .have h:=congrArg (fun P:ContactPoly (Polynomial F)=> ((P.coeff k).coeff (2*b)).coeff (2*a)) hc'
   dsimp only[Q] at h;rw[uha (by omega),uha (by omega)] at h
   simpa [he] using h.symm
  .have h:=congrArg (fun P:ContactPoly (Polynomial F)=> ((P.coeff k).coeff (2*b+1)).coeff (2*a)) hc'
   dsimp only[Q] at h;rw[uha (by omega),uha (by omega)] at h
   have h1:(2*b+1) % 2=1:=by omega
   have h2:(2*a) % 2=0:=by omega
   have h3:(2*b+1)/2=b:=by omega
   have h4:(2*a)/2=a:=by omega
   simpa [h1,h2,h3,h4,he] using h.symm
 have g: ∀ e:KerDIdx wY W0 s0,(d v e).natDegree+dy*(2*e.1.2.2.1+e.1.2.1)<=D_ZF:=by
  intro e;have ah:=n e
  have ae:(d v e).natDegree<=D_ZF-dy*(2*e.1.2.2.1+e.1.2.1):=by
   refine (natDegree_sum_le _ _).trans (Finset.sup_le fun t _=> ?_)
   have ht:=t.isLt;dsimp[cap] at ht
   exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  omega
 have aj:wYZ dy Q<=D_ZF:=u9H (by omega) (d v) (fun e _=> g e)
 refine ⟨Q,d v,rfl,ad,l.1,l.2.1,l.2.2,aj,g,?_⟩;intro i
 have ac: ∀ idx:LocalBasisIdx m0 s0,
   (∑ e:KerDIdx wY W0 s0,d v e*ugP m0 s0 (C (x i)) (y i) e.1 idx)=0:=by
  intro idx
  have ae:(∑ e:KerDIdx wY W0 s0,d v e*ugP m0 s0 (C (x i)) (y i) e.1 idx).natDegree<=D_ZF:=by
   refine (natDegree_sum_le _ _).trans (Finset.sup_le fun e _=> natDegree_mul_le.trans ?_)
   have h1:=g e;have h2:=uAVa q (x i) (y i) (hy i) e idx;omega
  ext t;rw[coeff_zero]
  by_cases ht:t<D_ZF+1
  .exact congrFun hLv (i,idx,⟨t,ht⟩)
  .exact coeff_eq_zero_of_natDegree_lt (by omega)
 have af:(∑ e:KerDIdx wY W0 s0,locC (d v e)*udF (C (x i)) (y i) e.1) =
   ∑ e:KerDIdx wY W0 s0,locC (d v e) *
    (udF (C (x i)) (y i) e.1 -
     ∑ idx:LocalBasisIdx m0 s0,locC (ugP m0 s0 (C (x i)) (y i) e.1 idx)*udE idx.1):=by
  have ab:(∑ e:KerDIdx wY W0 s0,locC (d v e) *
    ∑ idx:LocalBasisIdx m0 s0,locC (ugP m0 s0 (C (x i)) (y i) e.1 idx)*udE idx.1)=0:=by
   simp_rw[Finset.mul_sum];rw[Finset.sum_comm]
   apply Finset.sum_eq_zero;intro idx _
   have hsum:(∑ e:KerDIdx wY W0 s0,locC (d v e) *
      (locC (ugP m0 s0 (C (x i)) (y i) e.1 idx)*udE idx.1)) =
     locC (∑ e:KerDIdx wY W0 s0,d v e*ugP m0 s0 (C (x i)) (y i) e.1 idx) *
      udE idx.1:=by
    rw[show locC (∑ e:KerDIdx wY W0 s0,d v e*ugP m0 s0 (C (x i)) (y i) e.1 idx) =
       ∑ e:KerDIdx wY W0 s0,locC (d v e*ugP m0 s0 (C (x i)) (y i) e.1 idx)
       from by unfold locC;simp[map_sum],Finset.sum_mul]
    apply Finset.sum_congr rfl;intro e _;unfold locC;simp[map_mul,mul_assoc]
   rw[hsum,ac idx];simp[locC]
  rw[<- sub_zero (G:=LocalPoly (Polynomial F)) (∑ e:KerDIdx wY W0 s0,_),<- ab,
   <- Finset.sum_sub_distrib (G:=LocalPoly (Polynomial F))]
  apply Finset.sum_congr rfl;intro e _
  have ai: ∀ a b c:LocalPoly (Polynomial F),a*(b-c)=a*b-a*c:=fun a b c=>
   eq_sub_of_add_eq (G:=LocalPoly (Polynomial F)) (by rw[<- mul_add,sub_add_cancel (G:=LocalPoly (Polynomial F))])
  exact (ai _ _ _).symm
 rw[af];apply upx;intro e _
 have f:=(uew wY W0 s0 (by omega) e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
 simpa using ulc (unY _)
  (u1I m0 s0 (C (x i)) (y i) e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2 f.1 f.2.1)
private lemma evalLocal_evalZLocal_sum_kerD {F:Type*} [Field F] [CharP F 2] {wY W s:ℕ}(x0:F)(y0:Polynomial F)(z:F)(P:Polynomial F)(c:KerDIdx wY W s->Polynomial F):
  evalLocal x0 (y0.eval z) P (evalZLocal (∑ e:KerDIdx wY W s,locC (c e)*udF (C x0) y0 e.1) z) =
  evalContact (ubu (∑ e:KerDIdx wY W s,cC (c e)*ucS e.1) z) P:=by
 rw[show evalZLocal (∑ e:KerDIdx wY W s,locC (c e)*udF (C x0) y0 e.1) z =
    ∑ e:KerDIdx wY W s,evalZLocal (locC (c e)*udF (C x0) y0 e.1) z
    from by unfold evalZLocal;rw[Polynomial.map_sum],
   show ubu (∑ e:KerDIdx wY W s,cC (c e)*ucS e.1) z =
    ∑ e:KerDIdx wY W s,ubu (cC (c e)*ucS e.1) z
    from by unfold ubu;rw[Polynomial.map_sum],
   map_sum,u4J]
 apply Finset.sum_congr rfl;intro e _
 rw[usr,uwo,uya,map_mul,uwm,u4K,
  show ubu (cC (c e)*ucS e.1) z=ubu (cC (c e)) z*ubu (ucS e.1) z
   from by unfold ubu;rw[Polynomial.map_mul],
  utc,utd,upN,u4I]
private lemma wdeg_evalZContact_sum_le {F:Type*} [Field F] [CharP F 2] {wY W s:ℕ}(b:1<=wY)(c:KerDIdx wY W s->Polynomial F)(z:F):
  wdeg wY (ubu (∑ e:KerDIdx wY W s,cC (c e)*ucS e.1) z)<=W:=by
 have a:ubu (∑ e:KerDIdx wY W s,cC (c e)*ucS e.1) z =
   ∑ e:KerDIdx wY W s,cC ((c e).eval z)*ucS e.1:=by
  unfold ubu;simp only[Polynomial.map_sum,Polynomial.map_mul]
  apply Finset.sum_congr rfl;intro e _
  change ubu (cC (c e)) z*ubu (ucS e.1) z=_;rw[utc,utd]
 rw[a];exact (kerD_sum_kerDBasisPoly b _).2.2
private lemma kerD_map_lift {F:Type*} [Field F] [CharP F 2] {wY W s:ℕ} {P:ContactPoly (Polynomial F)}(h:contactDeriv P=0/\P.natDegree<=s/\wdeg wY P<=W):
  let a:ContactPoly (Polynomial F) →+* ContactPoly (RatFunc F):=
   Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap (Polynomial F) (RatFunc F))))
  contactDeriv (a P)=0/\(a P).natDegree<=s/\wdeg wY (a P)<=W:=by
 intro a;let alg:Polynomial F →+* RatFunc F:=algebraMap (Polynomial F) (RatFunc F);refine ⟨?_,?_,?_⟩
 .refine Polynomial.ext fun k'=> Polynomial.ext fun j'=> Polynomial.ext fun i'=> ?_
  have h0:=congrArg (fun Q:ContactPoly (Polynomial F)=> ((Q.coeff k').coeff j').coeff i') h.1
  rw[uhv,coeff_add,coeff_add,coeff_dXBi,coeff_derivative] at h0 ⊢;simp only[a,coe_mapRingHom,coeff_map,coeff_zero] at h0 ⊢
  cases k' with
  | zero=> simpa [alg] using congrArg alg h0
  | succ k''=>
    simp only[Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,coeff_derivative,
     coe_mapRingHom,coeff_map] at h0 ⊢
    rw[show ((j':Polynomial (Polynomial F))+1)=(C ((j':Polynomial F)+1):Polynomial (Polynomial F)) by simp,coeff_mul_C] at h0
    rw[show ((j':Polynomial (RatFunc F))+1)=(C ((j':RatFunc F)+1):Polynomial (RatFunc F)) by simp,coeff_mul_C]
    have:=congrArg alg h0;simpa [alg] using this
 .rw[natDegree_le_iff_coeff_eq_zero];intro k' hk'
  simp only[a,coe_mapRingHom,coeff_map,coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h.2.1 hk'),map_zero]
 .rw[ug4];intro k' j' i' hnz
  simp only[a,coe_mapRingHom,coeff_map] at hnz;have b:((P.coeff k').coeff j').coeff i'≠0:=fun h0=> hnz (by rw[h0,map_zero])
  exact (ug4 wY W P).mp h.2.2 k' j' i' b
lemma uAuM {F ι:Type*} [Field F] [CharP F 2] [DecidableEq ι](x:ι ↪ F)(y:ι->Polynomial F) {wY W0 s0 m0 A:ℕ}(b:1<=wY)(r:W0<2*A*m0)(a:KerDIdx wY W0 s0->Polynomial F)(p: ∀ i:ι,twOrdGE (∑ e:KerDIdx wY W0 s0,locC (a e)*udF (C (x i)) (y i) e.1) m0)(z:F)(P:Polynomial F)(s:P.natDegree<=wY)(Az:Finset ι)(q:A<=Az.card)(l: ∀ i∈Az,P.eval (x i)=(y i).eval z):
  evalContact (ubu (∑ e:KerDIdx wY W0 s0,cC (a e)*ucS e.1) z) P=0:=by
 by_contra hne
 let Q:=∑ e:KerDIdx wY W0 s0,cC (a e)*ucS e.1
 let E:=evalContact (ubu Q z) P
 have d: ∀ i∈Az,(X-C (x i))^(2*m0)∣E:=by
  intro i hi
  have n:E=evalLocal (x i) ((y i).eval z) P
    (evalZLocal (∑ e:KerDIdx wY W0 s0,locC (a e)*udF (C (x i)) (y i) e.1) z):=
   (evalLocal_evalZLocal_sum_kerD (x i) (y i) z P a).symm
  rw[n]
  exact uAHO (x i) ((y i).eval z) P (l i hi) (u9B (p i) z)
 have f:(∏ i∈Az,(X-C (x i))^(2*m0))∣E:=by
  apply Finset.prod_dvd_of_coprime
  .intro i _ j _ hij
   apply IsCoprime.pow
   have m:x i≠x j:=fun h=> hij (x.injective h)
   refine ⟨C (x j-x i)⁻¹,-C (x j-x i)⁻¹,?_⟩
   have o:x j-x i≠0:=sub_ne_zero.mpr m.symm
   calc
    C (x j-x i)⁻¹*(X-C (x i)) + -C (x j-x i)⁻¹*(X-C (x j))
     = C (x j-x i)⁻¹*C (x j-x i):=by rw[map_sub];ring
    _=1:=by rw[<- map_mul,inv_mul_cancel₀ o,map_one]
  .exact d
 have c:(∏ i∈Az,(X-C (x i))^(2*m0)).natDegree=Az.card*(2*m0):=by
  rw[natDegree_prod _ _ (fun i _=> pow_ne_zero _ (X_sub_C_ne_zero _))]
  simp[natDegree_pow,natDegree_X_sub_C]
 have g:Az.card*(2*m0)<=E.natDegree:=by
  rw[<- c];exact natDegree_le_of_dvd f hne
 have k:E.natDegree<=W0:=
  uy6 wY W0 b _ P s (wdeg_evalZContact_sum_le b a z)
 nlinarith only[r,q,g,k]
lemma uAug {F ι:Type*} [Field F] [CharP F 2] [Fintype ι] [DecidableEq ι](x:ι ↪ F)(y:ι->Polynomial F) {dy wY W_F d D_ZF m s W o:ℕ}(w:1<=wY)(hd:d<=s)(hW:W_F<=W)(bx:D_ZF<=o)(a0:dy*(W/wY)<=o)(hy: ∀ i,(y i).natDegree<=dy)(g:KerDIdx wY W_F d->Polynomial F)(aX:wYZ dy (∑ e:KerDIdx wY W_F d,cC (g e)*ucS e.1)<=D_ZF)(ax:(∑ e:KerDIdx wY W_F d,cC (g e)*ucS e.1)≠0)(a1:(∑ e:KerDIdx wY W_F d,cC (g e)*ucS e.1).natDegree=d)(aR:wdeg wY (∑ e:KerDIdx wY W_F d,cC (g e)*ucS e.1)=W_F)(k:ι->ℕ)(ao: ∀ i,
   let Fi:=∑ e:KerDIdx wY W_F d,locC (g e)*udF (C (x i)) (y i) e.1
   k i<=m/\(k i < m->twOrdGE Fi (k i)/\∃ p q,p+q=k i/\twCoeff Fi p q≠0))
  (hsurplus:
   Fintype.card ι*rankKerD m s*(o+1) +
    dy*(udw wY W s-udw wY (W-W_F) (s-d))*(W/wY) <
   (udw wY W s-udw wY (W-W_F) (s-d))*(o+1) +
   (∑ i:ι,rankKerD (m-k i) (s-d))*(o - D_ZF+1)):
  ∃ G:ContactPoly (Polynomial F),
   G≠0/\contactDeriv G=0/\G.natDegree<=s/\wdeg wY G<=W /\
   wYZ dy G<=o /\
   (∀ k' j' i',(((G.coeff k').coeff j').coeff i').natDegree<=o) /\
   (¬ ∃ Q':ContactPoly (RatFunc F),
    G.map (Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap (Polynomial F) (RatFunc F)))) =
    (∑ e:KerDIdx wY W_F d,cC (g e)*ucS e.1).map
     (Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap (Polynomial F) (RatFunc F))))*Q') /\
   (∀ (A:ℕ),W<2*A*m -> ∀ (z:F) (P:Polynomial F),
    P.natDegree<=wY ->
    ∀ (Az:Finset ι),A<=Az.card ->
    (∀ i∈Az,P.eval (x i)=(y i).eval z) ->
    evalContact (ubu (∑ e:KerDIdx wY W_F d,cC (g e)*ucS e.1) z) P=0 ->
    evalContact (ubu G z) P=0) /\
   (∃ (g_coord:KerDIdx wY W s->Polynomial F)
     (v_coord: ∀ i:ι,LocalBasisIdx (m-k i) (s-d)->Polynomial F),
    G = ∑ e:KerDIdx wY W s,cC (g_coord e)*ucS e.1 /\
    ∀ i:ι,twOrdGE
     ((∑ e:KerDIdx wY W s,locC (g_coord e)*udF (C (x i)) (y i) e.1) -
      (∑ e1:KerDIdx wY W_F d,locC (g e1)*udF (C (x i)) (y i) e1.1) *
      (∑ b:LocalBasisIdx (m-k i) (s-d),locC (v_coord i b)*udE b.1)) m):=by
 classical
 let Fpoly:ContactPoly (Polynomial F):=∑ e:KerDIdx wY W_F d,cC (g e)*ucS e.1
 let alg:Polynomial F →+* RatFunc F:=algebraMap (Polynomial F) (RatFunc F)
 let n:ContactPoly (Polynomial F) →+* ContactPoly (RatFunc F):=
  Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.mapRingHom alg))
 have ab:n Fpoly≠0:=by
  intro h0;apply ax
  apply Polynomial.ext;intro k';apply Polynomial.ext;intro j';apply Polynomial.ext;intro i'
  have h:=congrArg (fun P:ContactPoly (RatFunc F)=> ((P.coeff k').coeff j').coeff i') h0
  simp only[n,coe_mapRingHom,coeff_map,coeff_zero] at h
  have bn:((Fpoly.coeff k').coeff j').coeff i'=0:=
   (IsFractionRing.injective (Polynomial F) (RatFunc F)) (by rw[map_zero];exact h)
  simpa only [Fpoly,coeff_zero] using bn
 have aQ:contactDeriv Fpoly=0/\Fpoly.natDegree<=d/\wdeg wY Fpoly<=W_F:=
  kerD_sum_kerDBasisPoly w g
 have bv:CharP (RatFunc F) 2:=charP_of_injective_ringHom (IsFractionRing.injective (Polynomial F) (RatFunc F)) 2
 have ad:contactDeriv (n Fpoly)=0/\(n Fpoly).natDegree<=d/\wdeg wY (n Fpoly)<=W_F:=
  kerD_map_lift aQ
 let v (W' s':ℕ) (c:KerDIdx wY W' s'->RatFunc F):ContactPoly (RatFunc F):=
  ∑ e:KerDIdx wY W' s',cC (c e)*ucS e.1
 let aa (Q:ContactPoly (RatFunc F)) (e:KerDIdx wY W s):RatFunc F:=
  if e.1.2.1=0 then ((Q.coeff e.1.1).coeff (2*e.1.2.2.1)).coeff (2*e.1.2.2.2)
  else ((Q.coeff e.1.1).coeff (2*e.1.2.2.1+1)).coeff (2*e.1.2.2.2)
 let T:(KerDIdx wY (W - W_F) (s - d)->RatFunc F) →ₗ[RatFunc F] (KerDIdx wY W s->RatFunc F):=
  {toFun:=fun c=> aa (n Fpoly*v (W-W_F) (s-d) c)
   map_add':=fun c1 c2=> by
    funext e
    have bg:v (W-W_F) (s-d) (c1+c2) =
      v (W-W_F) (s-d) c1+v (W-W_F) (s-d) c2:=by
     dsimp[v];rw[<- Finset.sum_add_distrib]
     apply Finset.sum_congr rfl;intro e' _;simp[cC,add_mul]
    dsimp[aa];rw[bg,mul_add];split_ifs<;>simp
   map_smul':=fun a c=> by
    funext e
    have bd:v (W-W_F) (s-d) (a • c) =
      cC a*v (W-W_F) (s-d) c:=by
     dsimp[v];rw[Finset.mul_sum]
     apply Finset.sum_congr rfl;intro e' _;simp[cC,mul_assoc]
    have bj: ∀ P:ContactPoly (RatFunc F),n Fpoly*(cC a*P)=cC a*(n Fpoly*P):=fun P=> by ring
    dsimp[aa];rw[bd,bj];split_ifs<;>simp[cC,coeff_C_mul] }
 have ah: ∀ c,v W s (T c)=n Fpoly*v (W-W_F) (s-d) c:=by
  intro c
  let Q:=n Fpoly*v (W-W_F) (s-d) c
  have bs:contactDeriv (v (W-W_F) (s-d) c)=0 /\
    (v (W-W_F) (s-d) c).natDegree<=s-d /\
    wdeg wY (v (W-W_F) (s-d) c)<=W-W_F:=
   kerD_sum_kerDBasisPoly w c
  have a2:contactDeriv Q=0/\Q.natDegree<=s/\wdeg wY Q<=W:=by
   refine ⟨?_,?_,?_⟩
   .dsimp[Q];rw[urS,ad.1,bs.1,zero_mul,mul_zero,add_zero]
   .dsimp[Q];exact natDegree_mul_le.trans (by omega)
   .by_cases h0:v (W-W_F) (s-d) c=0
    .simp[Q,h0,wdeg]
    .dsimp[Q];rw[wdeg_mul wY ab h0];omega
  obtain ⟨c',hQc',_⟩:=(upr w Q).mp a2
  have a5:c'=T c:=by
   funext ⟨⟨k',r,b,a⟩,he⟩
   have hr:=((uew wY W s (by omega) k' r b a).mp he).1
   rcases (show r=0\/r=1 by omega) with rfl | rfl
   .have h:=congrArg (fun P:ContactPoly (RatFunc F)=> ((P.coeff k').coeff (2*b)).coeff (2*a)) hQc'
    rw[uha (by omega)] at h
    simpa [T,aa,Q,he] using h.symm
   .have h:=congrArg (fun P:ContactPoly (RatFunc F)=> ((P.coeff k').coeff (2*b+1)).coeff (2*a)) hQc'
    rw[uha (by omega)] at h
    have h1:(2*b+1) % 2=1:=by omega
    have h2:(2*a) % 2=0:=by omega
    have h3:(2*b+1)/2=b:=by omega
    have h4:(2*a)/2=a:=by omega
    simpa [T,aa,Q,h1,h2,h3,h4,he] using h.symm
  rw[<- a5];exact hQc'.symm
 have aW:Function.Injective T:=by
  intro c1 c2 h
  have bc:n Fpoly*v (W-W_F) (s-d) c1=n Fpoly*v (W-W_F) (s-d) c2:=by
   rw[<- ah,<- ah,h]
  exact sum_kerDBasisPoly_injective (by omega) (mul_left_cancel₀ ab bc)
 obtain ⟨I0,hI0_card,hI0_disj⟩:=uCBb T aW
 let cap (e:KerDIdx wY W s):ℕ:=o+1-dy*(2*e.1.2.2.1+e.1.2.1)
 have ap: ∀ e:KerDIdx wY W s,dy*(2*e.1.2.2.1+e.1.2.1)<=dy*(W/wY):=by
  intro ⟨⟨k',r,b,a⟩,he⟩
  have af:=(uew wY W s (by omega) k' r b a).mp he
  have h1:(2*b+r)*wY<=W:=by nlinarith only[af.2.2]
  exact Nat.mul_le_mul_left dy ((Nat.le_div_iff_mul_le (by omega:0<wY)).mpr h1)
 let ag:=Σ e:{ e:KerDIdx wY W s // e∈I0 },Fin (cap e.1)
 let aA:=(Σ i:ι,LocalBasisIdx (m-k i) (s-d)) × Fin (o - D_ZF+1)
 let ac:=ag ⊕ aA
 let aj:=ι × LocalBasisIdx m s × Fin (o+1)
 let f (u:ac->F) (e:KerDIdx wY W s):Polynomial F:=
  if h:e∈I0 then ∑ t:Fin (cap e),C (u (Sum.inl ⟨⟨e,h⟩,t⟩))*X^t.val else 0
 let l (u:ac->F) (i:ι) (b:LocalBasisIdx (m-k i) (s-d)):Polynomial F:=
  ∑ t:Fin (o - D_ZF+1),C (u (Sum.inr (⟨i,b⟩,t)))*X^t.val
 let L:(ac->F) →ₗ[F] (aj->F):=
  {toFun:=fun u j=>
    let (i,idx,t):=j
    ((∑ e:KerDIdx wY W s,f u e*ugP m s (C (x i)) (y i) e.1 idx) -
     (∑ b:LocalBasisIdx (m-k i) (s-d),l u i b*uhA (C (x i)) (y i) g b.1 idx)).coeff t.val
   map_add':=by
    intro u1 u2;funext ⟨i,idx,t⟩
    have hg: ∀ e,f (u1+u2) e=f u1 e+f u2 e:=fun e=> by
     dsimp[f];split_ifs<;>[simp[add_mul,Finset.sum_add_distrib];simp]
    have hv: ∀ b,l (u1+u2) i b=l u1 i b+l u2 i b:=fun b=> by
     dsimp[l];simp[add_mul,Finset.sum_add_distrib]
    simp only[hg,hv,add_mul,Finset.sum_add_distrib,coeff_sub,coeff_add,Pi.add_apply];ring
   map_smul':=by
    intro a u;funext ⟨i,idx,t⟩
    have hg: ∀ e,f (a • u) e=C a*f u e:=fun e=> by
     dsimp[f];split_ifs<;>[simp[Finset.mul_sum,mul_assoc];simp]
    have hv: ∀ b,l (a • u) i b=C a*l u i b:=fun b=> by
     dsimp[l];simp[Finset.mul_sum,mul_assoc]
    simp only[hg,hv,mul_assoc,<- Finset.mul_sum,<- mul_sub,coeff_C_mul,Pi.smul_apply,
     smul_eq_mul,RingHom.id_apply] }
 have a6:Fintype.card aj<Fintype.card ac:=by
  have aS:I0.card=udw wY W s-udw wY (W-W_F) (s-d):=by
   rw[u3u wY W s (by omega),u3u wY (W-W_F) (s-d) (by omega)] at hI0_card
   omega
  have aT:I0.card*(o+1)<=Fintype.card ag+dy*I0.card*(W/wY):=by
   have h1:I0.card*(o+1-dy*(W/wY))<=Fintype.card ag:=by
    simp only[ag,Fintype.card_sigma,Fintype.card_fin]
    calc
     I0.card*(o+1-dy*(W/wY))
      = ∑ _e:{ e:KerDIdx wY W s // e∈I0 },(o+1-dy*(W/wY)):=by
        rw[Finset.sum_const,Finset.card_univ,Fintype.card_coe,smul_eq_mul]
     _ ≤ ∑ e:{ e:KerDIdx wY W s // e∈I0 },cap e.1:=by
        apply Finset.sum_le_sum;intro e _
        have:=ap e.1;dsimp[cap];omega
   have az:I0.card*(o+1)-dy*I0.card*(W/wY)=I0.card*(o+1-dy*(W/wY)):=by
    rw[Nat.mul_sub_left_distrib];congr 1;ring
   have bw:dy*I0.card*(W/wY)<=I0.card*(o+1):=by
    calc
     dy*I0.card*(W/wY)=I0.card*(dy*(W/wY)):=by ring
     _<=I0.card*(o+1):=Nat.mul_le_mul_left _ (by omega)
   omega
  simp only[ac,aA,aj,Fintype.card_sum,Fintype.card_prod,Fintype.card_sigma,
   Fintype.card_fin,u3v]
  rw[aS] at aT
  have hJ:Fintype.card ι*(rankKerD m s*(o+1))=Fintype.card ι*rankKerD m s*(o+1):=by ring
  omega
 obtain ⟨u,hu_ne,hLu⟩:=uAAg L a6
 let G:ContactPoly (Polynomial F):=∑ e:KerDIdx wY W s,cC (f u e)*ucS e.1
 have aq: ∀ e:KerDIdx wY W s,(f u e).natDegree+dy*(2*e.1.2.2.1+e.1.2.1)<=o:=by
  intro e
  have hle:=(ap e).trans a0
  have bi:(f u e).natDegree<=o - dy*(2*e.1.2.2.1+e.1.2.1):=by
   dsimp[f];split_ifs
   .refine (natDegree_sum_le _ _).trans (Finset.sup_le fun t _=> ?_)
    have ht:=t.isLt;dsimp[cap] at ht
    exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
   .simp
  omega
 have aK:=uAAP (by omega) g aX
 have ai: ∀ i:ι,
   twOrdGE ((∑ e:KerDIdx wY W s,locC (f u e)*udF (C (x i)) (y i) e.1) -
    (∑ e1:KerDIdx wY W_F d,locC (g e1)*udF (C (x i)) (y i) e1.1) *
    (∑ b:LocalBasisIdx (m-k i) (s-d),locC (l u i b)*udE b.1)) m:=by
  intro i
  have aL: ∀ idx:LocalBasisIdx m s,
    (∑ e:KerDIdx wY W s,f u e*ugP m s (C (x i)) (y i) e.1 idx) -
    (∑ b:LocalBasisIdx (m-k i) (s-d),l u i b*uhA (C (x i)) (y i) g b.1 idx)=0:=by
   intro idx
   have a8:(∑ e:KerDIdx wY W s,f u e*ugP m s (C (x i)) (y i) e.1 idx).natDegree<=o:=by
    refine (natDegree_sum_le _ _).trans (Finset.sup_le fun e _=> natDegree_mul_le.trans ?_)
    have h1:=aq e
    have h2:=uAVa w (x i) (y i) (hy i) e idx
    omega
   have a9:(∑ b:LocalBasisIdx (m-k i) (s-d),
     l u i b*uhA (C (x i)) (y i) g b.1 idx).natDegree<=o:=by
    refine (natDegree_sum_le _ _).trans (Finset.sup_le fun b _=> natDegree_mul_le.trans ?_)
    have hv:(l u i b).natDegree<=o - D_ZF:=
     (natDegree_sum_le _ _).trans (Finset.sup_le fun t _=>
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp t.isLt))
    have bB:=uAif w (x i) (y i) (hy i) g aK b.1 idx
    omega
   have bi:=(natDegree_sub_le _ _).trans (max_le a8 a9)
   ext t;rw[coeff_zero]
   by_cases ht:t<o+1
   .exact congrFun hLu (i,idx,⟨t,ht⟩)
   .exact coeff_eq_zero_of_natDegree_lt (by omega)
  have h1:twOrdGE ((∑ e:KerDIdx wY W s,locC (f u e)*udF (C (x i)) (y i) e.1) -
    ∑ idx:LocalBasisIdx m s,locC (∑ e:KerDIdx wY W s,f u e*ugP m s (C (x i)) (y i) e.1 idx) *
     udE idx.1) m:=by
   have al:(∑ e:KerDIdx wY W s,locC (f u e)*udF (C (x i)) (y i) e.1) -
     ∑ idx:LocalBasisIdx m s,locC (∑ e:KerDIdx wY W s,f u e*ugP m s (C (x i)) (y i) e.1 idx) *
      udE idx.1 =
     ∑ e:KerDIdx wY W s,locC (f u e) *
      (udF (C (x i)) (y i) e.1 -
       ∑ idx:LocalBasisIdx m s,locC (ugP m s (C (x i)) (y i) e.1 idx)*udE idx.1):=by
    simp_rw[locC,map_sum,Finset.sum_mul]
    rw[Finset.sum_comm,<- Finset.sum_sub_distrib (G:=LocalPoly (Polynomial F))]
    apply Finset.sum_congr rfl;intro e _
    have am: ∀ a b c:LocalPoly (Polynomial F),a*(b-c)=a*b-a*c:=fun a b c=>
     eq_sub_of_add_eq (G:=LocalPoly (Polynomial F)) (by rw[<- mul_add,sub_add_cancel (G:=LocalPoly (Polynomial F))])
    rw[am];congr 1
    refine (Finset.sum_congr rfl fun idx _=> ?_).trans (Finset.mul_sum _ _ _).symm
    simp only[map_mul,mul_assoc]
   rw[al];apply upx;intro e _
   have af:=(uew wY W s (by omega) e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
   simpa using ulc (unY _)
    (u1I m s (C (x i)) (y i) e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2 af.1 af.2.1)
  have h2:twOrdGE ((∑ e1:KerDIdx wY W_F d,locC (g e1)*udF (C (x i)) (y i) e1.1) *
    (∑ b:LocalBasisIdx (m-k i) (s-d),locC (l u i b)*udE b.1) -
    ∑ idx:LocalBasisIdx m s,locC (∑ b:LocalBasisIdx (m-k i) (s-d),
     l u i b*uhA (C (x i)) (y i) g b.1 idx)*udE idx.1) m:=by
   have al:(∑ e1:KerDIdx wY W_F d,locC (g e1)*udF (C (x i)) (y i) e1.1) *
     (∑ b:LocalBasisIdx (m-k i) (s-d),locC (l u i b)*udE b.1) -
     ∑ idx:LocalBasisIdx m s,locC (∑ b:LocalBasisIdx (m-k i) (s-d),
      l u i b*uhA (C (x i)) (y i) g b.1 idx)*udE idx.1 =
     ∑ b:LocalBasisIdx (m-k i) (s-d),locC (l u i b) *
      ((∑ e1:KerDIdx wY W_F d,locC (g e1)*udF (C (x i)) (y i) e1.1)*udE b.1 -
       ∑ idx:LocalBasisIdx m s,locC (uhA (C (x i)) (y i) g b.1 idx)*udE idx.1):=by
    have bo:(∑ e1:KerDIdx wY W_F d,locC (g e1)*udF (C (x i)) (y i) e1.1) *
      (∑ b:LocalBasisIdx (m-k i) (s-d),locC (l u i b)*udE b.1) =
      ∑ b:LocalBasisIdx (m-k i) (s-d),
       (∑ e1:KerDIdx wY W_F d,locC (g e1)*udF (C (x i)) (y i) e1.1) *
       (locC (l u i b)*udE b.1):=Finset.mul_sum _ _ _
    have bp:(∑ idx:LocalBasisIdx m s,locC (∑ b:LocalBasisIdx (m-k i) (s-d),
       l u i b*uhA (C (x i)) (y i) g b.1 idx)*udE idx.1) =
      ∑ b:LocalBasisIdx (m-k i) (s-d),∑ idx:LocalBasisIdx m s,
       locC (l u i b*uhA (C (x i)) (y i) g b.1 idx)*udE idx.1:=by
     trans ∑ idx:LocalBasisIdx m s,∑ b:LocalBasisIdx (m-k i) (s-d),
       locC (l u i b*uhA (C (x i)) (y i) g b.1 idx)*udE idx.1
     .apply Finset.sum_congr rfl;intro idx _;unfold locC;simp only[map_sum,Finset.sum_mul]
     .exact Finset.sum_comm
    rw[bo,bp,<- Finset.sum_sub_distrib (G:=LocalPoly (Polynomial F))]
    apply Finset.sum_congr rfl;intro b _
    have am: ∀ a b' c:LocalPoly (Polynomial F),a*(b' - c)=a*b' - a*c:=fun a b' c=>
     eq_sub_of_add_eq (G:=LocalPoly (Polynomial F)) (by rw[<- mul_add,sub_add_cancel (G:=LocalPoly (Polynomial F))])
    rw[am]
    refine congrArg₂ (· - ·) (by rw[<- mul_assoc,mul_comm _ (locC (l u i b)),mul_assoc]) ?_
    refine (Finset.sum_congr rfl fun idx _=> ?_).trans (Finset.mul_sum _ _ _).symm
    unfold locC;simp only[map_mul,mul_assoc]
   rw[al];apply upx;intro b _
   have hb:=((ujg (m-k i) (s-d) _ _ _ _).mp b.2).1
   simpa using ulc (unY _)
    (uACZ (by omega) hd (C (x i)) (y i) g b.1 hb)
  have aU:(∑ idx:LocalBasisIdx m s,locC (∑ e:KerDIdx wY W s,
    f u e*ugP m s (C (x i)) (y i) e.1 idx)*udE idx.1) =
    ∑ idx:LocalBasisIdx m s,locC (∑ b:LocalBasisIdx (m-k i) (s-d),
     l u i b*uhA (C (x i)) (y i) g b.1 idx)*udE idx.1:=by
   apply Finset.sum_congr rfl;intro idx _;rw[sub_eq_zero.mp (aL idx)]
  have a7:=uxQ h1 h2
  rwa [aU,sub_sub_sub_cancel_right] at a7
 have ay:G≠0:=by
  intro br
  have aB: ∀ e:KerDIdx wY W s,f u e=0:=by
   have bt:(∑ e:KerDIdx wY W s,cC (f u e)*ucS e.1) =
     ∑ e:KerDIdx wY W s,cC (0:Polynomial F)*ucS e.1:=by
    change G=_;rw[br];symm;apply Finset.sum_eq_zero;intro e _;simp[cC]
   exact congrFun (sum_kerDBasisPoly_injective (by omega) bt)
  have bu: ∀ i:ι,∀ b:LocalBasisIdx (m-k i) (s-d),l u i b=0:=by
   intro i
   by_cases aC:k i < m
   .have hloc:=ai i
    simp only[aB,locC,map_zero,zero_mul,Finset.sum_const_zero,zero_sub] at hloc
    have bl:twOrdGE ((∑ e1:KerDIdx wY W_F d,locC (g e1)*udF (C (x i)) (y i) e1.1) *
      (∑ b:LocalBasisIdx (m-k i) (s-d),locC (l u i b)*udE b.1)) m:=by
     intro p q hpq;have:=hloc p q hpq
     unfold twCoeff at this ⊢;rw[coeff_sub,coeff_sub,coeff_zero,coeff_zero] at this
     exact (sub_eq_zero.mp this).symm
    have a4:twOrdGE (∑ b:LocalBasisIdx (m-k i) (s-d),locC (l u i b)*udE b.1) (m-k i):=by
     by_contra hnot
     have av:=(ao i).2 aC
     have aw:=uAGt av.1 av.2 hnot
     rw[Nat.add_sub_cancel' (le_of_lt aC)] at aw
     exact aw bl
    exact u4l (m-k i) (s-d) (l u i) a4
   .intro b;exfalso
    have hle:=(ao i).1
    have h0:m-k i=0:=by omega
    have bA:=((ujg (m-k i) (s-d) _ _ _ _).mp b.2).2.1
    omega
  apply hu_ne;funext x'
  rcases x' with ⟨⟨e,he⟩,t⟩ | ⟨⟨i,b⟩,t⟩
  .have hc:=aB e;dsimp only[f] at hc;rw[dif_pos he] at hc
   have ht:=congrArg (fun p:Polynomial F=> p.coeff t.val) hc
   rw[udi,coeff_zero,Finset.sum_eq_single t] at ht
   .simpa [coeff_C_mul,coeff_X_pow] using ht
   .intro t' _ hne;have:t'.val≠t.val:=fun h=> hne (Fin.ext h)
    simp[coeff_C_mul,coeff_X_pow,this.symm]
   .intro h;exact absurd (Finset.mem_univ _) h
  .have hc:=bu i b;dsimp only[l] at hc
   have ht:=congrArg (fun p:Polynomial F=> p.coeff t.val) hc
   rw[udi,coeff_zero,Finset.sum_eq_single t] at ht
   .simpa [coeff_C_mul,coeff_X_pow] using ht
   .intro t' _ hne;have:t'.val≠t.val:=fun h=> hne (Fin.ext h)
    simp[coeff_C_mul,coeff_X_pow,this.symm]
   .intro h;exact absurd (Finset.mem_univ _) h
 have ae:contactDeriv G=0/\G.natDegree<=s/\wdeg wY G<=W:=
  kerD_sum_kerDBasisPoly w (f u)
 have aD:wYZ dy G<=o:=u9H (by omega) (f u) (fun e _=> aq e)
 refine ⟨G,ay,ae.1,ae.2.1,ae.2.2,aD,unG aD,?_,?_,⟨f u,l u,rfl,ai⟩⟩
 ·
  rintro ⟨Q',hQ'0⟩
  have hQ':n G=n Fpoly*Q':=hQ'0
  have an:n G≠0:=by
   intro h0;apply ay
   refine Polynomial.ext fun k'=> Polynomial.ext fun j'=> Polynomial.ext fun i'=> ?_
   have h:=congrArg (fun P:ContactPoly (RatFunc F)=> ((P.coeff k').coeff j').coeff i') h0
   simp only[n,coe_mapRingHom,coeff_map,coeff_zero] at h
   exact (IsFractionRing.injective (Polynomial F) (RatFunc F)) (by simp only[coeff_zero,map_zero];exact h)
  have au:Q'≠0:=by intro h0;rw[h0,mul_zero] at hQ';exact an hQ'
  have aG:contactDeriv (n G)=0/\(n G).natDegree<=s/\wdeg wY (n G)<=W:=
   kerD_map_lift ae
  have aF:(n Fpoly).natDegree=d:=by
   have ak:=IsFractionRing.injective (Polynomial F) (RatFunc F)
   have ba: ∀ k',(n Fpoly).coeff k'≠0↔Fpoly.coeff k'≠0:=by
    intro k';simp only[n,coe_mapRingHom,coeff_map,ne_eq]
    constructor
    .intro h h0;apply h;rw[h0,Polynomial.map_zero]
    .intro h h0;apply h
     refine Polynomial.ext fun j'=> Polynomial.ext fun i'=> ?_
     have:=congrArg (fun p:BiPoly (RatFunc F)=> (p.coeff j').coeff i') h0
     simp only[coe_mapRingHom,coeff_map,coeff_zero] at this
     exact ak (by simp only[coeff_zero,map_zero];exact this)
   apply le_antisymm ad.2.1
   by_cases bz:d=0
   .omega
   .apply le_natDegree_of_ne_zero;rw[ba,<- a1];exact leadingCoeff_ne_zero.mpr ax
  have aE:wdeg wY (n Fpoly)=W_F:=by
   have ak:=IsFractionRing.injective (Polynomial F) (RatFunc F)
   apply le_antisymm ad.2.2
   rw[<- aR,ug4];intro k' j' i' hnz
   have bm:(((n Fpoly).coeff k').coeff j').coeff i'≠0:=by
    simp only[n,coe_mapRingHom,coeff_map];intro h0;exact hnz (ak (by rw[map_zero];exact h0))
   exact (ug4 wY (wdeg wY (n Fpoly)) (n Fpoly)).mp le_rfl k' j' i' bm
  have aV:contactDeriv Q'=0/\Q'.natDegree<=s-d/\wdeg wY Q'<=W-W_F:=by
   refine ⟨?_,?_,?_⟩
   .have hD:=congrArg contactDeriv hQ'
    rw[aG.1,urS,ad.1,zero_mul,zero_add] at hD
    exact (mul_eq_zero.mp hD.symm).resolve_left ab
   .have aM:=natDegree_mul ab au;rw[<- hQ',aF] at aM;omega
   .have aZ:=wdeg_mul wY ab au;rw[<- hQ',aE] at aZ;omega
  obtain ⟨c1,hc1,_⟩:=(upr w Q').mp aV
  have bh:Q'=v (W-W_F) (s-d) c1:=hc1
  have ar:v W s (fun e=> alg (f u e))=n G:=by
   dsimp only[v,G,n];rw[map_sum]
   apply Finset.sum_congr rfl;intro e _;rw[map_mul];congr 1
   .unfold cC;simp[alg,coe_mapRingHom]
   .unfold ucS cR cY cX;simp[map_mul,map_pow,map_add,coe_mapRingHom]
  have a3:T c1=fun e=> alg (f u e):=
   sum_kerDBasisPoly_injective (by omega) (by change v W s (T c1)=v W s (fun e=> alg (f u e));rw[ah,<- bh,<- hQ',ar])
  have aO:(fun e=> alg (f u e))=0:=
   hI0_disj (fun e=> alg (f u e)) (fun e he=> by dsimp only[f];rw[dif_neg he,map_zero]) ⟨c1,a3⟩
  apply an;rw[<- ar];dsimp only[v]
  apply Finset.sum_eq_zero;intro e _;rw[congrFun aO e];simp[cC]
 ·
  intro A hWlt z P hP Az hAz hagree hFvan
  by_contra hGvan
  let E:=evalContact (ubu G z) P
  have aI: ∀ i∈Az,(X-C (x i))^(2*m)∣E:=by
   intro i hi
   have aY:=u9B (ai i) z
   have hdvd:=uAHO (x i) ((y i).eval z) P (hagree i hi) aY
   have bq:evalLocal (x i) ((y i).eval z) P
     (evalZLocal ((∑ e:KerDIdx wY W s,locC (f u e)*udF (C (x i)) (y i) e.1) -
      (∑ e1:KerDIdx wY W_F d,locC (g e1)*udF (C (x i)) (y i) e1.1) *
      (∑ b:LocalBasisIdx (m-k i) (s-d),locC (l u i b)*udE b.1)) z)=E:=by
    have az:evalZLocal ((∑ e:KerDIdx wY W s,locC (f u e)*udF (C (x i)) (y i) e.1) -
      (∑ e1:KerDIdx wY W_F d,locC (g e1)*udF (C (x i)) (y i) e1.1) *
      (∑ b:LocalBasisIdx (m-k i) (s-d),locC (l u i b)*udE b.1)) z =
      evalZLocal (∑ e:KerDIdx wY W s,locC (f u e)*udF (C (x i)) (y i) e.1) z -
      evalZLocal (∑ e1:KerDIdx wY W_F d,locC (g e1)*udF (C (x i)) (y i) e1.1) z *
      evalZLocal (∑ b:LocalBasisIdx (m-k i) (s-d),locC (l u i b)*udE b.1) z:=by
     rw[<- usr]
     exact eq_sub_of_add_eq (G:=LocalPoly F)
      (by rw[<- uAEr,sub_add_cancel (G:=LocalPoly (Polynomial F))])
    rw[az,map_sub,map_mul]
    have bf:evalLocal (x i) ((y i).eval z) P
      (evalZLocal (∑ e:KerDIdx wY W s,locC (f u e)*udF (C (x i)) (y i) e.1) z)=E:=
     evalLocal_evalZLocal_sum_kerD (x i) (y i) z P (f u)
    have be:evalLocal (x i) ((y i).eval z) P
      (evalZLocal (∑ e1:KerDIdx wY W_F d,locC (g e1)*udF (C (x i)) (y i) e1.1) z)=0:=
     (evalLocal_evalZLocal_sum_kerD (x i) (y i) z P g).trans hFvan
    rw[bf,be,zero_mul,sub_zero]
   rwa [bq] at hdvd
  have aJ:(∏ i∈Az,(X-C (x i))^(2*m))∣E:=by
   apply Finset.prod_dvd_of_coprime
   .intro i _ j _ hij
    apply IsCoprime.pow
    have bb:x i≠x j:=fun h=> hij (x.injective h)
    refine ⟨C (x j-x i)⁻¹,-C (x j-x i)⁻¹,?_⟩
    have bk:x j-x i≠0:=sub_ne_zero.mpr bb.symm
    calc
     C (x j-x i)⁻¹*(X-C (x i)) + -C (x j-x i)⁻¹*(X-C (x j))
      = C (x j-x i)⁻¹*C (x j-x i):=by rw[map_sub];ring
     _=1:=by rw[<- map_mul,inv_mul_cancel₀ bk,map_one]
   .exact aI
  have aH:(∏ i∈Az,(X-C (x i))^(2*m)).natDegree=Az.card*(2*m):=by
   rw[natDegree_prod _ _ (fun i _=> pow_ne_zero _ (X_sub_C_ne_zero _))]
   simp[natDegree_pow,natDegree_X_sub_C]
  have aN:Az.card*(2*m)<=E.natDegree:=by
   rw[<- aH];exact natDegree_le_of_dvd aJ hGvan
  have aP:E.natDegree<=W:=
   uy6 wY W w _ P hP (wdeg_evalZContact_sum_le w (f u) z)
  nlinarith only[hWlt,hAz,aN,aP]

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
    let cost:=k*(wY-1)+r*wY
    if cost<=W then
     let D82:=W-cost
     let AQ1:=D82/(2*wY)
     (Finset.range (AQ1+1)).biUnion fun b=>
      (Finset.range ((D82-2*b*wY)/2+1)).image fun a=>(k,r,b,a)
    else ∅
   else ∅
abbrev UK (wY W s:ℕ):={ e:ℕ × ℕ × ℕ × ℕ//e∈ulV wY W s}
lemma uew (wY W s:ℕ) (hwY:0<wY) (k r b a:ℕ):
  (k,r,b,a)∈ulV wY W s↔
   r<2/\k+r<=s/\k*(wY-1)+r*wY+2*b*wY+2*a<=W:=by
 unfold ulV
 simp only[Finset.mem_biUnion,Finset.mem_range,Finset.mem_image,Prod.mk.injEq]
 constructor
 .rintro ⟨k',hk',r',hr',AEr⟩
  split_ifs at AEr with hkr Bmh
  .simp only[Finset.mem_biUnion,Finset.mem_range,Finset.mem_image,Prod.mk.injEq] at AEr
   rcases AEr with ⟨b',hb',a',ha',rfl,rfl,rfl,rfl⟩
   refine ⟨hr',hkr,?_⟩
   have hbw:2*b'*wY<=W-(k'*(wY-1)+r'*wY):=by
    have h1:b'*(2*wY)<=((W-(k'*(wY-1)+r'*wY))/(2*wY))*(2*wY):=
     Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp hb')
    have h2:=Nat.div_mul_le_self (W-(k'*(wY-1)+r'*wY)) (2*wY)
    linarith
   omega
  .simp at AEr
  .simp at AEr
 .rintro ⟨hr,hkr,hle⟩
  refine ⟨k,by omega,r,hr,?_⟩
  have Bmh:k*(wY-1)+r*wY<=W:=by omega
  simp only[hkr,↓reduceIte,Bmh]
  simp only[Finset.mem_biUnion,Finset.mem_range,Finset.mem_image,Prod.mk.injEq]
  have hb:b<(W-(k*(wY-1)+r*wY))/(2*wY)+1:=by
   have:b*(2*wY)<=W-(k*(wY-1)+r*wY):=by
    have Bhj:b*(2*wY)=2*b*wY:=by ring
    omega
   have:=(Nat.le_div_iff_mul_le (by omega:0<2*wY)).mpr this
   omega
  have ha:a<(W-(k*(wY-1)+r*wY)-2*b*wY)/2+1:=by omega
  exact ⟨b,hb,a,ha,by simp⟩
theorem u6Q (wY W s:ℕ) (hwY:0<wY):
  (ulV wY W s).card=udw wY W s:=by
 unfold ulV udw
 rw[Finset.card_biUnion]
 .apply Finset.sum_congr rfl
  intro k _
  rw[Finset.card_biUnion]
  .apply Finset.sum_congr rfl
   intro r _
   by_cases hkr:k+r<=s
   .simp only[hkr,↓reduceIte]
    by_cases Bmh:k*(wY-1)+r*wY<=W
    .simp only[Bmh,↓reduceIte]
     rw[Finset.card_biUnion]
     .trans ∑ b∈Finset.range ((W-(k*(wY-1)+r*wY))/(2*wY)+1),
        ((W-(k*(wY-1)+r*wY)-2*b*wY)/2+1)
      .apply Finset.sum_congr rfl
       intro b _
       rw[Finset.card_image_of_injective]
       .exact Finset.card_range _
       .intro a1 a2 h;exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2
      .exact ID2 wY (W-(k*(wY-1)+r*wY)) hwY
     .intro b1 _ b2 _ UA
      dsimp only[Function.onFun]
      rw[Finset.disjoint_left]
      intro x hx1 hx2
      simp only[Finset.mem_image] at hx1 hx2
      rcases hx1 with ⟨_,_,rfl⟩
      rcases hx2 with ⟨_,_,h⟩
      exact UA (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1.symm
    .simp[Bmh]
   .simp[hkr]
  .intro r1 _ r2 _ UA
   dsimp only[Function.onFun]
   rw[Finset.disjoint_left]
   intro x hx1 hx2
   split_ifs at hx1<;>[skip;simp at hx1;simp at hx1]
   split_ifs at hx2<;>[skip;simp at hx2;simp at hx2]
   simp only[Finset.mem_biUnion,Finset.mem_image] at hx1 hx2
   rcases hx1 with ⟨_,_,_,_,rfl⟩
   rcases hx2 with ⟨_,_,_,_,h⟩
   exact UA (Prod.mk.inj (Prod.mk.inj h).2).1.symm
 .intro k1 _ k2 _ UA
  dsimp only[Function.onFun]
  rw[Finset.disjoint_left]
  intro x hx1 hx2
  simp only[Finset.mem_biUnion] at hx1 hx2
  rcases hx1 with ⟨r1,_,hx1⟩
  rcases hx2 with ⟨r2,_,hx2⟩
  split_ifs at hx1<;>[skip;simp at hx1;simp at hx1]
  split_ifs at hx2<;>[skip;simp at hx2;simp at hx2]
  simp only[Finset.mem_biUnion,Finset.mem_image] at hx1 hx2
  rcases hx1 with ⟨_,_,_,_,rfl⟩
  rcases hx2 with ⟨_,_,_,_,h⟩
  exact UA (Prod.mk.inj h).1.symm
lemma u3u (wY W s:ℕ) (hwY:0<wY):
  Fintype.card (UK wY W s)=udw wY W s:=by
 rw[Fintype.card_coe,u6Q wY W s hwY]
section ContactBasis
variable {A:Type*} [CommRing A]
noncomputable def cC (a:A):Wa A:=C (C (C a))
noncomputable def cX:Wa A:=C (C X)
noncomputable def cY:Wa A:=C X
noncomputable def cR:Wa A:=X
lemma GUP (a:A) (k j i:ℕ):
  (((cC a).coeff k).coeff j).coeff i=if k=0/\j=0/\i=0 then a else 0:=by
 unfold cC
 by_cases hk:k=0<;>by_cases hj:j=0<;>by_cases hi:i=0<;>
  simp[hk,hj,hi,coeff_C]
lemma LJw (k j i:ℕ):
  (((cX:Wa A).coeff k).coeff j).coeff i=if k=0/\j=0/\i=1 then 1 else 0:=by
 unfold cX
 by_cases hk:k=0<;>by_cases hj:j=0<;>by_cases hi:i=1<;>
  simp[hk,hj,hi,coeff_C,coeff_X,eq_comm]
lemma LJx (k j i:ℕ):
  (((cY:Wa A).coeff k).coeff j).coeff i=if k=0/\j=1/\i=0 then 1 else 0:=by
 unfold cY
 by_cases hk:k=0<;>by_cases hj:j=1<;>by_cases hi:i=0<;>
  simp[hk,hj,hi,coeff_C,coeff_X,coeff_one,eq_comm]
lemma IeH (k j i:ℕ):
  (((cR:Wa A).coeff k).coeff j).coeff i=if k=1/\j=0/\i=0 then 1 else 0:=by
 unfold cR
 by_cases hk:k=1<;>by_cases hj:j=0<;>by_cases hi:i=0<;>
  simp[hk,hj,hi,coeff_C,coeff_X,coeff_one,eq_comm]
lemma IBA (a:A):ADM (cC a)=0:=by
 ext k j i;rw[uhv,coeff_add,coeff_add,ATa,coeff_derivative]
 have h1:(((cC a).coeff k).coeff j).coeff (i+1)=0:=by rw[GUP];simp
 rw[h1,zero_mul,zero_add]
 cases k with
 | zero=>simp only[↓reduceIte,coeff_zero]
 | succ k'=>
   simp only[Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,coeff_derivative]
   rw[show ((j:Polynomial A)+1)=C ((j:A)+1) by simp,coeff_mul_C]
   have h2:(((cC a).coeff k').coeff (j+1)).coeff i=0:=by rw[GUP];simp
   rw[h2,zero_mul,coeff_zero,coeff_zero,coeff_zero]
lemma Rqg:ADM (cX:Wa A)=1:=by
 ext k j i
 rw[uhv,coeff_add,coeff_add,ATa,coeff_derivative]
 have h2:(if k=0 then (0:Nd A) else ((cX:Wa A).coeff (k-1)).derivative).coeff j=0:=by
  cases k with
  | zero=>simp
  | succ k'=>
    ext i'
    simp only[Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,coeff_derivative,coeff_zero]
    rw[show ((j:Polynomial A)+1)=C ((j:A)+1) by simp,coeff_mul_C,LJw];simp
 rw[h2,coeff_zero,add_zero,LJw]
 change (if k=0/\j=0/\i+1=1 then (1:A) else 0)*((i:A)+1)=
  (((cC (1:A)).coeff k).coeff j).coeff i
 rw[GUP]
 by_cases hk:k=0<;>by_cases hj:j=0<;>by_cases hi:i=0<;>
  simp[hk,hj,hi]
lemma Mv8:ADM (cY:Wa A)=cR:=by
 ext k j i
 rw[uhv,coeff_add,coeff_add,ATa,coeff_derivative]
 have h1:(((cY:Wa A).coeff k).coeff j).coeff (i+1)=0:=by rw[LJx];simp
 rw[h1,zero_mul,zero_add,IeH]
 cases k with
 | zero=>simp
 | succ k'=>
   simp only[Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,coeff_derivative]
   rw[show ((j:Polynomial A)+1)=C ((j:A)+1) by simp,coeff_mul_C,LJx]
   by_cases hk:k'=0<;>by_cases hj:j=0<;>by_cases hi:i=0<;>
    simp[hk,hj,hi]
lemma JlZ:ADM (cR:Wa A)=0:=by
 ext k j i
 rw[uhv,coeff_add,coeff_add,ATa,coeff_derivative,coeff_zero]
 have h1:(((cR:Wa A).coeff k).coeff j).coeff (i+1)=0:=by rw[IeH];simp
 rw[h1,zero_mul,zero_add]
 cases k with
 | zero=>simp
 | succ k'=>
   simp only[Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,coeff_derivative]
   rw[show ((j:Polynomial A)+1)=C ((j:A)+1) by simp,coeff_mul_C]
   have h2:(((cR:Wa A).coeff k').coeff (j+1)).coeff i=0:=by rw[IeH];simp
   rw[h2,zero_mul,coeff_zero,coeff_zero]
lemma Jlb [CharP A 2] (P:Wa A):ADM (P^2)=0:=by
 rw[sq,urS]
 have h2:(2:Wa A)=0:=by
  ext k j i;rw[show (2:Wa A)=cC 2 by rfl,GUP,coeff_zero]
  split_ifs<;>simp[CharTwo.two_eq_zero]
 calc
  ADM P*P+P*ADM P
   =(2:Wa A)*(P*ADM P):=by ring
  _=0:=by rw[h2,zero_mul]
lemma Rqf [CharP A 2]:
  ADM ((cY:Wa A)+cX*cR)=0:=by
 rw[u37,urS,Mv8,Rqg,JlZ]
 have h2:(2:Wa A)=0:=by
  ext k j i;rw[show (2:Wa A)=cC 2 by rfl,GUP,coeff_zero]
  split_ifs<;>simp[CharTwo.two_eq_zero]
 calc
  cR+(1*cR+cX*0)=(2:Wa A)*cR:=by ring
  _=0:=by rw[h2,zero_mul]
lemma F9V (P:Wa A) (n:ℕ) (hP:ADM P=0):
  ADM (P^n)=0:=by
 induction n with
 | zero=>
   rw[pow_zero];exact IBA 1
 | succ n ih=>
   rw[pow_succ,urS,ih,hP,zero_mul,mul_zero,add_zero]
noncomputable def ucS (e:ℕ × ℕ × ℕ × ℕ):Wa A:=
 cR^e.1*(cY+cX*cR)^e.2.1*(cX^2)^e.2.2.2*(cY^2)^e.2.2.1
lemma Jla [CharP A 2] (e:ℕ × ℕ × ℕ × ℕ):
  ADM (ucS (A:=A) e)=0:=by
 unfold ucS
 have h1:ADM (cR (A:=A)^e.1)=0:=F9V _ _ JlZ
 have h2:ADM ((cY (A:=A)+cX*cR)^e.2.1)=0:=
  F9V _ _ Rqf
 have h3:ADM ((cX (A:=A)^2)^e.2.2.2)=0:=
  F9V _ _ (Jlb cX)
 have h4:ADM ((cY (A:=A)^2)^e.2.2.1)=0:=
  F9V _ _ (Jlb cY)
 simp[urS,h1,h2,h3,h4]
lemma Jjt (k r b a:ℕ) (hr:r<2) (k' j' i':ℕ):
  (((ucS (A:=A) (k,r,b,a)).coeff k').coeff j').coeff i'=
   if r=0 then
    (if k'=k/\j'=2*b/\i'=2*a then 1 else 0)
   else
    (if (k'=k/\j'=2*b+1/\i'=2*a) \/
      (k'=k+1/\j'=2*b/\i'=2*a+1) then 1 else 0):=by
 have BSh:∀ (m n l:ℕ),
   (cR (A:=A)^m*cY^n*cX^l)=monomial m (monomial n (monomial l 1)):=by
  intro m n l
  unfold cR cY cX
  rw[<-C_mul_X_pow_eq_monomial,<-C_mul_X_pow_eq_monomial,<-C_mul_X_pow_eq_monomial,
   map_one,one_mul,map_mul,map_pow,map_pow,map_pow]
  ring
 have K3:r=0\/r=1:=by omega
 rcases K3 with rfl | rfl
 .have heq:ucS (A:=A) (k,0,b,a)=
    cR^k*cY^(2*b)*cX^(2*a):=by
   unfold ucS;rw[pow_zero,mul_one,<-pow_mul,<-pow_mul];ring
  rw[heq,BSh]
  simp only[↓reduceIte,coeff_monomial]
  by_cases h1:k'=k<;>by_cases h2:j'=2*b<;>by_cases h3:i'=2*a<;>
   simp[h1,h2,h3,eq_comm]
 .have heq:ucS (A:=A) (k,1,b,a)=
    cR^k*cY^(2*b+1)*cX^(2*a)+
    cR^(k+1)*cY^(2*b)*cX^(2*a+1):=by
   unfold ucS;rw[pow_one,<-pow_mul,<-pow_mul]
   have h2a:(cX:Wa A)^(2*a+1)=cX*cX^(2*a):=by rw[pow_succ']
   have h2b:(cY:Wa A)^(2*b+1)=cY*cY^(2*b):=by rw[pow_succ']
   have hk1:(cR:Wa A)^(k+1)=cR*cR^k:=by rw[pow_succ']
   rw[h2a,h2b,hk1];ring
  rw[heq,BSh,BSh,coeff_add,coeff_add,coeff_add]
  simp only[one_ne_zero,↓reduceIte]
  by_cases hA:k'=k/\j'=2*b+1/\i'=2*a
  .rcases hA with ⟨rfl,rfl,rfl⟩
   have UA:¬ (k'+1=k'):=by omega
   simp[coeff_monomial,UA]
  .by_cases hB:k'=k+1/\j'=2*b/\i'=2*a+1
   .rcases hB with ⟨rfl,rfl,rfl⟩
    have UA:¬ (k=k+1):=by omega
    simp[coeff_monomial,UA]
   .simp only[hA,hB,or_self,↓reduceIte]
    have h1:(((monomial k (monomial (2*b+1) (monomial (2*a) (1:A)))).coeff k').coeff j').coeff i'=0:=by
     by_cases hk:k=k'
     .subst hk
      by_cases hj:2*b+1=j'
      .subst hj
       have hi:2*a≠i':=fun h=>hA ⟨rfl,rfl,h.symm⟩
       simp[coeff_monomial,hi]
      .simp[coeff_monomial,hj]
     .simp[coeff_monomial,hk]
    have h2:(((monomial (k+1) (monomial (2*b) (monomial (2*a+1) (1:A)))).coeff k').coeff j').coeff i'=0:=by
     by_cases hk:k+1=k'
     .subst hk
      by_cases hj:2*b=j'
      .subst hj
       have hi:2*a+1≠i':=fun h=>hB ⟨rfl,rfl,h.symm⟩
       simp[coeff_monomial,hi]
      .simp[coeff_monomial,hj]
     .simp[coeff_monomial,hk]
    rw[h1,h2,add_zero]
lemma uha {wY W s:ℕ} (hwY:0<wY) (c:UK wY W s→A) (k' j' i':ℕ):
  (((∑ e:UK wY W s,cC (c e)*ucS e.1).coeff k').coeff j').coeff i'=
   if j' % 2=0/\i' % 2=0 then
    if h:(k',0,j'/2,i'/2)∈ulV wY W s then c ⟨_,h⟩ else 0
   else if j' % 2=1/\i' % 2=0 then
    if h:(k',1,j'/2,i'/2)∈ulV wY W s then c ⟨_,h⟩ else 0
   else if j' % 2=0/\i' % 2=1/\0<k' then
    if h:(k' -1,1,j'/2,i'/2)∈ulV wY W s then c ⟨_,h⟩ else 0
   else 0:=by
 classical
 have hmul:∀ (a:A) (P:Wa A) (k j i:ℕ),
   (((cC a*P).coeff k).coeff j).coeff i=a*(((P.coeff k).coeff j).coeff i):=by
  intro a P k j i;unfold cC;simp[coeff_C_mul]
 rw[udi,udi,udi]
 simp_rw[hmul]
 have Axc:∀ e:UK wY W s,
   c e*(((ucS (A:=A) e.1).coeff k').coeff j').coeff i'=
   if (e.1.2.1=0/\k'=e.1.1/\j'=2*e.1.2.2.1/\i'=2*e.1.2.2.2) \/
     (e.1.2.1=1/\((k'=e.1.1/\j'=2*e.1.2.2.1+1/\i'=2*e.1.2.2.2) \/
             (k'=e.1.1+1/\j'=2*e.1.2.2.1/\i'=2*e.1.2.2.2+1))) then c e else 0:=by
  intro ⟨⟨k,r,b,a⟩,he⟩
  have hr:=((uew wY W s hwY k r b a).mp he).1
  rw[Jjt k r b a hr]
  have K3:r=0\/r=1:=by omega
  rcases K3 with rfl | rfl<;>
   simp only[↓reduceIte,one_ne_zero,zero_ne_one,false_and,true_and,false_or,or_false]<;>
   split_ifs<;>simp
 simp_rw[Axc]
 by_cases h00:j' % 2=0/\i' % 2=0
 .simp only[h00,↓reduceIte]
  rcases h00 with ⟨hj,hi⟩
  by_cases AEr:(k',0,j'/2,i'/2)∈ulV wY W s
  .rw[dif_pos AEr,Finset.sum_eq_single ⟨(k',0,j'/2,i'/2),AEr⟩]
   .simp;omega
   .intro ⟨⟨k,r,b,a⟩,he⟩ _ UA
    split_ifs with CjJ
    .exfalso;apply UA;apply Subtype.ext
     rcases CjJ with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩⟩<;>
      [simp;omega;omega]
    .rfl
   .intro h;exact absurd (Finset.mem_univ _) h
  .rw[dif_neg AEr]
   apply Finset.sum_eq_zero
   intro ⟨⟨k,r,b,a⟩,he⟩ _
   split_ifs with CjJ
   .exfalso;apply AEr
    rcases CjJ with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩⟩
    .simpa using he
    .omega
    .omega
   .rfl
 .simp only[h00,↓reduceIte]
  by_cases TD:j' % 2=1/\i' % 2=0
  .simp only[TD,↓reduceIte]
   rcases TD with ⟨hj,hi⟩
   by_cases AEr:(k',1,j'/2,i'/2)∈ulV wY W s
   .rw[dif_pos AEr,Finset.sum_eq_single ⟨(k',1,j'/2,i'/2),AEr⟩]
    .simp;omega
    .intro ⟨⟨k,r,b,a⟩,he⟩ _ UA
     split_ifs with CjJ
     .exfalso;apply UA;apply Subtype.ext
      rcases CjJ with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩⟩<;>
       [omega;(ext<;>dsimp<;>omega);omega]
     .rfl
    .intro h;exact absurd (Finset.mem_univ _) h
   .rw[dif_neg AEr]
    apply Finset.sum_eq_zero
    intro ⟨⟨k,r,b,a⟩,he⟩ _
    split_ifs with CjJ
    .exfalso;apply AEr
     rcases CjJ with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩⟩
     .omega
     .have:(2*b+1)/2=b:=by omega
      have:(2*a)/2=a:=by omega
      simpa [*] using he
     .omega
    .rfl
  .simp only[TD,↓reduceIte]
   by_cases h01:j' % 2=0/\i' % 2=1/\0<k'
   .simp only[h01,↓reduceIte]
    rcases h01 with ⟨hj,hi,hk⟩
    by_cases AEr:(k' -1,1,j'/2,i'/2)∈ulV wY W s
    .rw[dif_pos AEr,Finset.sum_eq_single ⟨(k' -1,1,j'/2,i'/2),AEr⟩]
     .simp;omega
     .intro ⟨⟨k,r,b,a⟩,he⟩ _ UA
      split_ifs with CjJ
      .exfalso;apply UA;apply Subtype.ext
       rcases CjJ with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩⟩<;>
        [omega;omega;(ext<;>dsimp<;>omega)]
      .rfl
     .intro h;exact absurd (Finset.mem_univ _) h
    .rw[dif_neg AEr]
     apply Finset.sum_eq_zero
     intro ⟨⟨k,r,b,a⟩,he⟩ _
     split_ifs with CjJ
     .exfalso;apply AEr
      rcases CjJ with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩⟩
      .omega
      .omega
      .have h1:k+1-1=k:=by omega
       have h2:(2*b)/2=b:=by omega
       have h3:(2*a+1)/2=a:=by omega
       simpa [h1,h2,h3] using he
     .rfl
   .simp only[h01,↓reduceIte]
    apply Finset.sum_eq_zero
    intro ⟨⟨k,r,b,a⟩,he⟩ _
    split_ifs with CjJ
    .exfalso
     rcases CjJ with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩⟩<;>
      omega
    .rfl
theorem upr [CharP A 2] {wY W s:ℕ} (hwY:1<=wY) (Q:Wa A):
  (ADM Q=0/\Q.natDegree<=s/\AAE wY Q<=W)↔
   ∃! c:UK wY W s→A,Q=∑ e:UK wY W s,cC (c e)*ucS e.1:=by
 have AsN:0<wY:=by omega
 have DQY:∀ c1 c2:UK wY W s→A,
   (∑ e,cC (c1 e)*ucS (A:=A) e.1)=(∑ e,cC (c2 e)*ucS e.1)->c1=c2:=by
  intro c1 c2 heq
  funext ⟨⟨k,r,b,a⟩,he⟩
  have hr:=((uew wY W s AsN k r b a).mp he).1
  have K3:r=0\/r=1:=by omega
  rcases K3 with rfl | rfl
  .have h:=congrArg (fun P:Wa A=>((P.coeff k).coeff (2*b)).coeff (2*a)) heq
   rw[uha AsN,uha AsN] at h
   simpa [he] using h
  .have h:=congrArg (fun P:Wa A=>((P.coeff k).coeff (2*b+1)).coeff (2*a)) heq
   rw[uha AsN,uha AsN] at h
   have Po:(2*b+1) % 2=1:=by omega
   have Ldd:(2*a) % 2=0:=by omega
   have GcH:(2*b+1)/2=b:=by omega
   have Ldc:(2*a)/2=a:=by omega
   simpa [Po,Ldd,GcH,Ldc,he] using h
 constructor
 .rintro ⟨hDQ,AOH,hw⟩
  let c:UK wY W s→A:=fun ⟨⟨k,r,b,a⟩,_⟩=>
   if r=0 then ((Q.coeff k).coeff (2*b)).coeff (2*a)
   else ((Q.coeff k).coeff (2*b+1)).coeff (2*a)
  have MP:Q=∑ e:UK wY W s,cC (c e)*ucS e.1:=by
   have L6:∀ k j i,
     ((Q.coeff k).coeff j).coeff (i+1)*((i+1:ℕ):A)+
     (if k=0 then 0 else ((Q.coeff (k-1)).coeff (j+1)).coeff i*((j+1:ℕ):A))=0:=by
    intro k j i
    have h:=congrArg (fun P:Wa A=>((P.coeff k).coeff j).coeff i) hDQ
    rw[uhv,coeff_add,coeff_add,ATa,coeff_derivative,coeff_zero] at h
    cases k with
    | zero=>simpa using h
    | succ k'=>
      simp only[Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,coeff_derivative] at h
      rw[show ((j:Polynomial A)+1)=C ((j:A)+1) by simp,coeff_mul_C] at h
      simpa [Nat.cast_add,Nat.cast_one] using h
   have K5:∀ (a:A) (n:ℕ),n % 2=1→a*(n:A)=a:=by
    intro a n hn
    have:(n:A)=1:=by
     rw[show n=2*(n/2)+1 by omega]
     push_cast;simp[CharTwo.two_eq_zero]
    rw[this,mul_one]
   have Mx:∀ (a:A) (n:ℕ),n % 2=0→a*(n:A)=0:=by
    intro a n hn
    have:(n:A)=0:=by
     rw[show n=2*(n/2) by omega]
     push_cast;simp[CharTwo.two_eq_zero]
    rw[this,mul_zero]
   have Qr:∀ k j i,j % 2=1→i % 2=1->((Q.coeff k).coeff j).coeff i=0:=by
    intro k j i hj hi
    have h:=L6 (k+1) (j-1) i
    have hi1:(i+1) % 2=0:=by omega
    have hj1:j-1+1=j:=by omega
    simp only[Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,hj1] at h
    rw[Mx _ _ hi1,zero_add,K5 _ _ hj] at h
    exact h
   have P8:∀ j i,j % 2=0→i % 2=1->((Q.coeff 0).coeff j).coeff i=0:=by
    intro j i _ hi
    have h:=L6 0 j (i-1)
    have hi1:i-1+1=i:=by omega
    simp only[↓reduceIte,add_zero,hi1] at h
    rw[K5 _ _ hi] at h
    exact h
   have Lw:∀ k j i,0<k->j % 2=0→i % 2=1 ->
     ((Q.coeff k).coeff j).coeff i=((Q.coeff (k-1)).coeff (j+1)).coeff (i-1):=by
    intro k j i hk hj hi
    have h:=L6 k j (i-1)
    have hi1:i-1+1=i:=by omega
    have hj1:(j+1) % 2=1:=by omega
    have hk0:k≠0:=by omega
    simp only[hk0,↓reduceIte,hi1] at h
    rw[K5 _ _ hi,K5 _ _ hj1] at h
    have AyQ:=congrArg (·+((Q.coeff (k-1)).coeff (j+1)).coeff (i-1)) h
    rw[add_assoc,CharTwo.add_self_eq_zero,add_zero,zero_add] at AyQ
    exact AyQ
   have Q3:∀ j i,j % 2=1→i % 2=0->((Q.coeff s).coeff j).coeff i=0:=by
    intro j i hj _
    have h:=L6 (s+1) (j-1) i
    have hj1:j-1+1=j:=by omega
    have QL:Q.coeff (s+1)=0:=coeff_eq_zero_of_natDegree_lt (by omega)
    simp only[Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,hj1,QL,coeff_zero,zero_mul,zero_add] at h
    rw[K5 _ _ hj] at h
    exact h
   ext k' j' i'
   rw[uha AsN]
   by_cases h00:j' % 2=0/\i' % 2=0
   .simp only[h00,↓reduceIte]
    rcases h00 with ⟨hj,hi⟩
    by_cases AEr:(k',0,j'/2,i'/2)∈ulV wY W s
    .rw[dif_pos AEr];dsimp[c];simp[show 2*(j'/2)=j' by omega,show 2*(i'/2)=i' by omega]
    .rw[dif_neg AEr]
     by_contra hnz
     apply AEr
     rw[uew wY W s AsN]
     have M9:k'<=s:=le_trans (le_natDegree_of_ne_zero (fun h0=>hnz (by simp[h0]))) AOH
     have Cyb:=(ug4 wY W Q).mp hw k' j' i' hnz
     refine ⟨by omega,by omega,?_⟩
     have hj2:2*(j'/2)=j':=by omega
     have hi2:2*(i'/2)=i':=by omega
     nlinarith only[Cyb,hj2,hi2]
   .simp only[h00,↓reduceIte]
    by_cases TD:j' % 2=1/\i' % 2=0
    .simp only[TD,↓reduceIte]
     rcases TD with ⟨hj,hi⟩
     by_cases AEr:(k',1,j'/2,i'/2)∈ulV wY W s
     .rw[dif_pos AEr];dsimp[c]
      simp[show 2*(j'/2)+1=j' by omega,show 2*(i'/2)=i' by omega]
     .rw[dif_neg AEr]
      by_contra hnz
      apply AEr
      rw[uew wY W s AsN]
      have M9:k'<=s:=le_trans (le_natDegree_of_ne_zero (fun h0=>hnz (by simp[h0]))) AOH
      have SW:k'<s:=by
       by_contra hge
       have hks:k'=s:=by omega
       subst hks;exact hnz (Q3 j' i' hj hi)
      have Cyb:=(ug4 wY W Q).mp hw k' j' i' hnz
      refine ⟨by omega,by omega,?_⟩
      have hj2:2*(j'/2)+1=j':=by omega
      have hi2:2*(i'/2)=i':=by omega
      nlinarith only[Cyb,hj2,hi2]
    .simp only[TD,↓reduceIte]
     by_cases h01:j' % 2=0/\i' % 2=1/\0<k'
     .simp only[h01,↓reduceIte]
      rcases h01 with ⟨hj,hi,hk⟩
      rw[Lw k' j' i' hk hj hi]
      by_cases AEr:(k' -1,1,j'/2,i'/2)∈ulV wY W s
      .rw[dif_pos AEr];dsimp[c]
       simp[show 2*(j'/2)+1=j'+1 by omega,show 2*(i'/2)=i' -1 by omega]
      .rw[dif_neg AEr]
       by_contra hnz
       apply AEr
       rw[uew wY W s AsN]
       have M9:k'<=s:=by
        rw[<-Lw k' j' i' hk hj hi] at hnz
        exact le_trans (le_natDegree_of_ne_zero (fun h0=>hnz (by simp[h0]))) AOH
       have Cyb:(i' -1)+(j'+1)*wY+(k' -1)*(wY-1)<=W:=
        (ug4 wY W Q).mp hw (k' -1) (j'+1) (i' -1) hnz
       refine ⟨by omega,by omega,?_⟩
       have hj2:2*(j'/2)=j':=by omega
       have hi2:2*(i'/2)=i' -1:=by omega
       nlinarith only[Cyb,hj2,hi2]
     .simp only[h01,↓reduceIte]
      have BVB:(j' % 2=1/\i' % 2=1)\/(k'=0/\j' % 2=0/\i' % 2=1):=by omega
      rcases BVB with ⟨hj,hi⟩ | ⟨rfl,hj,hi⟩
      .exact Qr k' j' i' hj hi
      .exact P8 j' i' hj hi
  exact ⟨c,MP,fun c' hc'=>DQY c' c (hc'.symm.trans MP)⟩
 .rintro ⟨c,rfl,_⟩
  refine ⟨?_,?_,?_⟩
  ·
   have ASi:∀ (s':Finset (UK wY W s)) (f:UK wY W s->Wa A),
     ADM (∑ e∈s',f e)=∑ e∈s',ADM (f e):=by
    intro s' f;classical
    induction s' using Finset.induction_on with
    | empty=>ext k j i;simp[uhv,ATa]
    | insert a s' ha ih=>rw[Finset.sum_insert ha,u37,ih,Finset.sum_insert ha]
   rw[ASi]
   apply Finset.sum_eq_zero
   intro e _
   rw[urS,IBA,Jla,zero_mul,mul_zero,add_zero]
  .rw[natDegree_le_iff_coeff_eq_zero]
   intro k' hk'
   ext j' i'
   rw[uha AsN,coeff_zero,coeff_zero]
   by_cases h00:j' % 2=0/\i' % 2=0
   .simp only[h00,↓reduceIte]
    by_cases D23:(k',0,j'/2,i'/2)∈ulV wY W s
    .exfalso;have:=((uew wY W s AsN _ _ _ _).mp D23).2.1;omega
    .simp[D23]
   .simp only[h00,↓reduceIte]
    by_cases TD:j' % 2=1/\i' % 2=0
    .simp only[TD,↓reduceIte]
     by_cases FKO:(k',1,j'/2,i'/2)∈ulV wY W s
     .exfalso;have:=((uew wY W s AsN _ _ _ _).mp FKO).2.1;omega
     .simp[FKO]
    .simp only[TD,↓reduceIte]
     by_cases h01:j' % 2=0/\i' % 2=1/\0<k'
     .simp only[h01,↓reduceIte]
      by_cases DFh:(k' -1,1,j'/2,i'/2)∈ulV wY W s
      .exfalso;have:=((uew wY W s AsN _ _ _ _).mp DFh).2.1;omega
      .simp[DFh]
     .simp[h01]
  .rw[ug4]
   intro k' j' i' UA
   rw[uha AsN] at UA
   by_cases h00:j' % 2=0/\i' % 2=0
   .simp only[h00,↓reduceIte] at UA
    by_cases D23:(k',0,j'/2,i'/2)∈ulV wY W s
    .have hw:=((uew wY W s AsN _ _ _ _).mp D23).2.2
     have hj2:2*(j'/2)=j':=by omega
     have hi2:2*(i'/2)=i':=by omega
     nlinarith only[hw,hj2,hi2]
    .simp[D23] at UA
   .simp only[h00,↓reduceIte] at UA
    by_cases TD:j' % 2=1/\i' % 2=0
    .simp only[TD,↓reduceIte] at UA
     by_cases FKO:(k',1,j'/2,i'/2)∈ulV wY W s
     .have hw:=((uew wY W s AsN _ _ _ _).mp FKO).2.2
      have hj2:2*(j'/2)+1=j':=by omega
      have hi2:2*(i'/2)=i':=by omega
      nlinarith only[hw,hj2,hi2]
     .simp[FKO] at UA
    .simp only[TD,↓reduceIte] at UA
     by_cases h01:j' % 2=0/\i' % 2=1/\0<k'
     .simp only[h01,↓reduceIte] at UA
      by_cases DFh:(k' -1,1,j'/2,i'/2)∈ulV wY W s
      .have hw:=((uew wY W s AsN _ _ _ _).mp DFh).2.2
       have h1:2*(j'/2)=j':=by omega
       have h2:2*(i'/2)+1=i':=by omega
       have hk1:1<=k':=h01.2.2
       have h3:(k' -1)*(wY-1)+1*wY=k'*(wY-1)+1:=by zify [hwY,hk1];ring
       nlinarith only[hw,h1,h2,h3]
      .simp[DFh] at UA
     .simp[h01] at UA
private lemma K8 {wY W s:ℕ} (hwY:0<wY) {c1 c2:UK wY W s→A}
  (heq:(∑ e:UK wY W s,cC (c1 e)*ucS e.1)=(∑ e:UK wY W s,cC (c2 e)*ucS e.1)):
  c1=c2:=by
 funext ⟨⟨k,r,b,a⟩,he⟩
 have hr:=((uew wY W s hwY k r b a).mp he).1
 rcases (show r=0\/r=1 by omega) with rfl | rfl
 .have h:=congrArg (fun P:Wa A=>((P.coeff k).coeff (2*b)).coeff (2*a)) heq
  rw[uha hwY,uha hwY] at h
  simpa [he] using h
 .have h:=congrArg (fun P:Wa A=>((P.coeff k).coeff (2*b+1)).coeff (2*a)) heq
  rw[uha hwY,uha hwY] at h
  have h1:(2*b+1) % 2=1:=by omega
  have h2:(2*a) % 2=0:=by omega
  have h3:(2*b+1)/2=b:=by omega
  have h4:(2*a)/2=a:=by omega
  simpa [h1,h2,h3,h4,he] using h
private lemma K9 [CharP A 2] {wY W s:ℕ} (hwY:1<=wY) (c:UK wY W s→A):
  ADM (∑ e:UK wY W s,cC (c e)*ucS e.1)=0/\
  (∑ e:UK wY W s,cC (c e)*ucS e.1).natDegree<=s/\
  AAE wY (∑ e:UK wY W s,cC (c e)*ucS e.1)<=W:=
 (upr hwY _).mpr ⟨c,rfl,fun _ hc'=>K8 (by omega) hc'.symm⟩
end ContactBasis
abbrev AHu (A:Type*) [CommRing A]:=Polynomial (Polynomial (Polynomial A))
section LocalRing
variable {A:Type*} [CommRing A]
noncomputable def YS (a:A):AHu A:=C (C (C a))
noncomputable def Afd:AHu A:=C (C X)
noncomputable def Ahq:AHu A:=C X
noncomputable def AkW:AHu A:=X
noncomputable def localU:AHu A:=Ahq^2+AkW*Afd^2
noncomputable def AVm (H:AHu A) (p q:ℕ):Polynomial A:=(H.coeff p).coeff q
def AHM (H:AHu A) (m:ℕ):Prop:=
 ∀ p q,p+q<m->AVm H p q=0
lemma unY (H:AHu A):AHM H 0:=by
 intro p q hpq;omega
lemma u3K (m:ℕ):AHM (0:AHu A) m:=by
 intro p q _;simp[AVm]
lemma uwI {H1 H2:AHu A} {m:ℕ} (h1:AHM H1 m) (h2:AHM H2 m):
  AHM (H1+H2) m:=by
 intro p q hpq
 have ha:=h1 p q hpq
 have hb:=h2 p q hpq
 unfold AVm at ha hb ⊢
 simp[ha,hb]
lemma uxQ {H1 H2:AHu A} {m:ℕ} (h1:AHM H1 m) (h2:AHM H2 m):
  AHM (H1-H2) m:=by
 intro p q hpq
 have ha:=h1 p q hpq
 have hb:=h2 p q hpq
 unfold AVm at ha hb ⊢
 simp[ha,hb]
lemma upx {ι:Type*} (S:Finset ι) (f:ι->AHu A) {m:ℕ}
  (hf:∀ i∈S,AHM (f i) m):AHM (∑ i∈S,f i) m:=by
 classical
 induction S using Finset.induction_on with
 | empty=>simp[u3K]
 | insert a S ha ih=>
   rw[Finset.sum_insert ha]
   exact uwI (hf a (Finset.mem_insert_self _ _))
    (ih fun y hy=>hf y (Finset.mem_insert_of_mem hy))
lemma u1J {H:AHu A} {m1 m2:ℕ} (hle:m1<=m2) (h:AHM H m2):
  AHM H m1:=fun p q hpq=>h p q (lt_of_lt_of_le hpq hle)
lemma ulc {H1 H2:AHu A} {m1 m2:ℕ} (h1:AHM H1 m1) (h2:AHM H2 m2):
  AHM (H1*H2) (m1+m2):=by
 intro p q hpq
 unfold AVm
 rw[coeff_mul,udi]
 apply Finset.sum_eq_zero
 intro x hx
 rw[coeff_mul]
 apply Finset.sum_eq_zero
 intro y hy
 have Sm:=Finset.mem_antidiagonal.mp hx
 have Sn:=Finset.mem_antidiagonal.mp hy
 by_cases EeG:x.1+y.1<m1
 .have hz:=h1 x.1 y.1 EeG;unfold AVm at hz;rw[hz,zero_mul]
 .have Cle:x.2+y.2<m2:=by omega
  have hz:=h2 x.2 y.2 Cle;unfold AVm at hz;rw[hz,mul_zero]
lemma GAy:AHM (Ahq:AHu A) 1:=by
 intro p q hpq
 have hp:p=0:=by omega
 have hq:q=0:=by omega
 subst hp;subst hq;simp[AVm,Ahq]
lemma IEE:AHM (AkW:AHu A) 1:=by
 intro p q hpq
 have hp:p=0:=by omega
 have hq:q=0:=by omega
 subst hp;subst hq;simp[AVm,AkW]
lemma Jru:AHM (localU:AHu A) 1:=by
 unfold localU
 apply uwI
 .rw[sq];exact u1J (by omega) (ulc GAy GAy)
 .exact u1J (by omega) (ulc IEE (unY _))
lemma u3L {H:AHu A} {k:ℕ} (h:AHM H k) (n:ℕ):
  AHM (H^n) (k*n):=by
 induction n with
 | zero=>simp[unY]
 | succ n ih=>
   rw[pow_succ,Nat.mul_succ]
   exact ulc ih h
theorem G3S [IsDomain A] {F V:AHu A} {k l:ℕ}
  (MZ:AHM F k) (Q8:∃ p q,p+q=k/\AVm F p q≠0)
  (LP:¬ AHM V l):¬ AHM (F*V) (k+l):=by
 classical
 have K7:∃ d<l,∃ p q,p+q=d/\AVm V p q≠0:=by
  unfold AHM at LP;push Not at LP
  rcases LP with ⟨p,q,hpq,UA⟩
  exact ⟨p+q,hpq,p,q,rfl,UA⟩
 obtain ⟨d,PR,hd_ex,hVd⟩:
   ∃ d<l,(∃ p q,p+q=d/\AVm V p q≠0)/\AHM V d:=by
  refine ⟨Nat.find K7,(Nat.find_spec K7).1,(Nat.find_spec K7).2,?_⟩
  intro p q hpq
  by_contra UA
  exact Nat.find_min K7 hpq ⟨lt_trans hpq (Nat.find_spec K7).1,p,q,rfl,UA⟩
 obtain ⟨pF,hpF_le,hpF_nz,hpF_max⟩:
   ∃ pF≤k,AVm F pF (k-pF)≠0/\∀ p≤k,pF<p->AVm F p (k-p)=0:=by
  let sF:=(Finset.range (k+1)).filter fun p=>AVm F p (k-p)≠0
  have LC:sF.Nonempty:=by
   rcases Q8 with ⟨p,q,hpq,UA⟩
   refine ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩⟩
   rwa [show k-p=q by omega]
  refine ⟨sF.max' LC,
   Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem sF LC)).1),
   (Finset.mem_filter.mp (Finset.max'_mem sF LC)).2,?_⟩
  intro p hp hgt
  by_contra hnz
  exact not_lt_of_ge (Finset.le_max' sF p (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hnz⟩)) hgt
 obtain ⟨pV,hpV_le,hpV_nz,hpV_max⟩:
   ∃ pV≤d,AVm V pV (d-pV)≠0/\∀ p≤d,pV<p->AVm V p (d-p)=0:=by
  let sV:=(Finset.range (d+1)).filter fun p=>AVm V p (d-p)≠0
  have LI:sV.Nonempty:=by
   rcases hd_ex with ⟨p,q,hpq,UA⟩
   refine ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩⟩
   rwa [show d-p=q by omega]
  refine ⟨sV.max' LI,
   Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem sV LI)).1),
   (Finset.mem_filter.mp (Finset.max'_mem sV LI)).2,?_⟩
  intro p hp hgt
  by_contra hnz
  exact not_lt_of_ge (Finset.le_max' sV p (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hnz⟩)) hgt
 intro hFV
 have hzero:=hFV (pF+pV) ((k-pF)+(d-pV)) (by omega)
 unfold AVm at hzero
 rw[coeff_mul,udi] at hzero
 have FGr:(∑ x∈Finset.antidiagonal (pF+pV),(F.coeff x.1*V.coeff x.2).coeff ((k-pF)+(d-pV)))=
   AVm F pF (k-pF)*AVm V pV (d-pV):=by
  rw[Finset.sum_eq_single (pF,pV)]
  .rw[coeff_mul]
   rw[Finset.sum_eq_single (k-pF,d-pV)]
   .rfl
   .intro y hy UA
    have P7:=Finset.mem_antidiagonal.mp hy
    have COk:¬ (y.1=k-pF/\y.2=d-pV):=fun ⟨h1,h2⟩=>UA (Prod.ext h1 h2)
    by_cases EeG:pF+y.1<k
    .have hz:=MZ pF y.1 EeG;unfold AVm at hz;rw[hz,zero_mul]
    .have Cle:pV+y.2<d:=by omega
     have hz:=hVd pV y.2 Cle;unfold AVm at hz;rw[hz,mul_zero]
   .intro hnot;exact (hnot (Finset.mem_antidiagonal.mpr rfl)).elim
  .intro x hx UA
   rw[coeff_mul]
   apply Finset.sum_eq_zero
   intro y hy
   have S5:=Finset.mem_antidiagonal.mp hx
   have P7:=Finset.mem_antidiagonal.mp hy
   have COk:¬ (x.1=pF/\x.2=pV):=fun ⟨h1,h2⟩=>UA (Prod.ext h1 h2)
   by_cases EeG:x.1+y.1<k
   .have hz:=MZ x.1 y.1 EeG;unfold AVm at hz;rw[hz,zero_mul]
   .by_cases Cle:x.2+y.2<d
    .have hz:=hVd x.2 y.2 Cle;unfold AVm at hz;rw[hz,mul_zero]
    .have FRl:x.1+y.1=k:=by omega
     have FRm:x.2+y.2=d:=by omega
     by_cases hx1:x.1>pF
     .have hz:=hpF_max x.1 (by omega) hx1
      unfold AVm at hz
      have:y.1=k-x.1:=by omega
      rw[this,hz,zero_mul]
     .have hx2:x.2>pV:=by omega
      have hz:=hpV_max x.2 (by omega) hx2
      unfold AVm at hz
      have:y.2=d-x.2:=by omega
      rw[this,hz,mul_zero]
  .intro hnot;exact (hnot (Finset.mem_antidiagonal.mpr rfl)).elim
 rw[FGr] at hzero
 exact mul_ne_zero hpF_nz hpV_nz hzero
def uvv (m s:ℕ):Finset (ℕ × ℕ × ℕ × ℕ):=
 (Finset.range (min (s+1) m)).biUnion fun q=>
  let mq:=m-q
  let tri:=(Finset.range mq).biUnion fun a=>(Finset.range (mq-a)).image fun b=>(a,b)
  (tri.image fun ab=>(q,0,ab.1,ab.2)) ∪
  (if q+1<=s then tri.image fun ab=>(q,1,ab.1,ab.2) else ∅) ∪
  (if q+2<=s then
   ((Finset.Ico 2 (s-q+1)).biUnion fun j=>
    (Finset.range mq).image fun b=>(q,j,0,b))
  else ∅)
abbrev AAY (m s:ℕ):={ e:ℕ × ℕ × ℕ × ℕ//e∈uvv m s}
lemma ujg (m s q j a b:ℕ):
  (q,j,a,b)∈uvv m s↔
   q+j<=s/\q+a+b<m/\(j<2\/a=0):=by
 unfold uvv
 simp only[Finset.mem_biUnion,Finset.mem_range,Finset.mem_union,Finset.mem_image,
  Finset.mem_Ico,Prod.mk.injEq]
 constructor
 .rintro ⟨q',hq',AEr⟩
  rcases AEr with (⟨⟨a',b'⟩,⟨a'',ha'',b'',hb'',rfl,rfl⟩,rfl,rfl,rfl,rfl⟩ | h1) | h2
  .exact ⟨by omega,by omega,Or.inl (by omega)⟩
  .split_ifs at h1 with hqs
   .simp only[Finset.mem_image,Finset.mem_biUnion,Finset.mem_range,Prod.mk.injEq] at h1
    rcases h1 with ⟨⟨a',b'⟩,⟨a'',ha'',b'',hb'',rfl,rfl⟩,rfl,rfl,rfl,rfl⟩
    exact ⟨by omega,by omega,Or.inl (by omega)⟩
   .simp at h1
  .split_ifs at h2 with hqs
   .simp only[Finset.mem_biUnion,Finset.mem_Ico,Finset.mem_image,Finset.mem_range,
     Prod.mk.injEq] at h2
    rcases h2 with ⟨j',hj',b',hb',rfl,rfl,rfl,rfl⟩
    exact ⟨by omega,by omega,Or.inr rfl⟩
   .simp at h2
 .rintro ⟨hqs,hlt,hja⟩
  refine ⟨q,by omega,?_⟩
  rcases (show j=0\/j=1\/2<=j by omega) with rfl | rfl | hj2
  .left;left
   exact ⟨(a,b),⟨a,by omega,b,by omega,by simp⟩,by simp⟩
  .left;right
   have h1:q+1<=s:=by omega
   simp only[h1,↓reduceIte,Finset.mem_image,Finset.mem_biUnion,Finset.mem_range,Prod.mk.injEq]
   exact ⟨(a,b),⟨a,by omega,b,by omega,by simp⟩,by simp⟩
  .right
   have ha0:a=0:=by omega
   subst ha0
   have h2:q+2<=s:=by omega
   simp only[h2,↓reduceIte,Finset.mem_biUnion,Finset.mem_Ico,Finset.mem_image,
    Finset.mem_range,Prod.mk.injEq]
   exact ⟨j,⟨hj2,by omega⟩,b,by omega,by simp⟩
lemma IeE (n:ℕ):
  ((Finset.range n).biUnion fun a=>(Finset.range (n-a)).image fun b=>(a,b)).card=
   n*(n+1)/2:=by
 rw[Finset.card_biUnion]
 .trans ∑ a∈Finset.range n,(n-a)
  .apply Finset.sum_congr rfl
   intro a _
   rw[Finset.card_image_of_injective _ (fun _ _ h=>(Prod.mk.inj h).2),Finset.card_range]
  .induction n with
   | zero=>simp
   | succ k ih=>
     rw[Finset.sum_range_succ']
     simp only[Nat.sub_zero,Nat.succ_sub_succ_eq_sub]
     rw[ih]
     have:(k+1)*(k+1+1)=k*(k+1)+2*(k+1):=by ring
     omega
 .intro a1 _ a2 _ UA
  dsimp only[Function.onFun]
  rw[Finset.disjoint_left]
  intro x hx1 hx2
  simp only[Finset.mem_image] at hx1 hx2
  rcases hx1 with ⟨_,_,rfl⟩;rcases hx2 with ⟨_,_,h⟩
  exact UA (Prod.mk.inj h).1.symm
theorem MuM (m s:ℕ):
  (uvv m s).card=Qc m s:=by
 unfold uvv Qc
 rw[Finset.card_biUnion]
 .apply Finset.sum_congr rfl
  intro q hq
  have O9X:q<min (s+1) m:=Finset.mem_range.mp hq
  let mq:=m-q
  let tri:=(Finset.range mq).biUnion fun a=>(Finset.range (mq-a)).image fun b=>(a,b)
  let S0:=tri.image fun ab=>(q,0,ab.1,ab.2)
  let S1:=if q+1<=s then tri.image fun ab=>(q,1,ab.1,ab.2) else ∅
  let S2:=if q+2<=s then
    (Finset.Ico 2 (s-q+1)).biUnion fun j=>(Finset.range mq).image fun b=>(q,j,0,b)
   else ∅
  have I8D:Disjoint S0 S1:=by
   rw[Finset.disjoint_left];intro x hx0 hx1
   simp only[S0,Finset.mem_image] at hx0;rcases hx0 with ⟨_,_,rfl⟩
   dsimp[S1] at hx1;split_ifs at hx1 with h
   .simp only[Finset.mem_image] at hx1;rcases hx1 with ⟨_,_,h'⟩;simp at h'
   .simp at hx1
  have IuF:Disjoint (S0 ∪ S1) S2:=by
   rw[Finset.disjoint_left];intro x hx01 hx2
   dsimp[S2] at hx2;split_ifs at hx2 with h
   .simp only[Finset.mem_biUnion,Finset.mem_Ico,Finset.mem_image] at hx2
    rcases hx2 with ⟨j,hj,_,_,rfl⟩
    rcases Finset.mem_union.mp hx01 with hx0 | hx1
    .simp only[S0,Finset.mem_image] at hx0;rcases hx0 with ⟨_,_,h'⟩
     have:j=0:=(Prod.mk.inj (Prod.mk.inj h').2).1.symm;omega
    .dsimp[S1] at hx1;split_ifs at hx1 with h1
     .simp only[Finset.mem_image] at hx1;rcases hx1 with ⟨_,_,h'⟩
      have:j=1:=(Prod.mk.inj (Prod.mk.inj h').2).1.symm;omega
     .simp at hx1
   .simp at hx2
  change (S0 ∪ S1 ∪ S2).card=_
  rw[Finset.card_union_of_disjoint IuF,Finset.card_union_of_disjoint I8D]
  have hc0:S0.card=mq*(mq+1)/2:=by
   rw[Finset.card_image_of_injective,IeE]
   intro ab1 ab2 h
   have h1:=Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2
   exact Prod.ext h1.1 h1.2
  have hc1:S1.card=if q+1<=s then mq*(mq+1)/2 else 0:=by
   dsimp[S1];split_ifs with h
   .rw[Finset.card_image_of_injective,IeE]
    intro ab1 ab2 h'
    have h1:=Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h').2).2
    exact Prod.ext h1.1 h1.2
   .simp
  have hc2:S2.card=if q+2<=s then (s-1-q)*mq else 0:=by
   dsimp[S2];split_ifs with h
   .rw[Finset.card_biUnion]
    .trans ∑ _j∈Finset.Ico 2 (s-q+1),mq
     .apply Finset.sum_congr rfl;intro j _
      rw[Finset.card_image_of_injective _ (fun _ _ h'=>(Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h').2).2).2),
       Finset.card_range]
     .rw[Finset.sum_const,Nat.card_Ico,smul_eq_mul]
      congr 1;omega
    .intro j1 _ j2 _ UA
     dsimp only[Function.onFun]
     rw[Finset.disjoint_left];intro x hx1 hx2
     simp only[Finset.mem_image] at hx1 hx2
     rcases hx1 with ⟨_,_,rfl⟩;rcases hx2 with ⟨_,_,h'⟩
     exact UA (Prod.mk.inj (Prod.mk.inj h').2).1.symm
   .simp
  rw[hc0,hc1,hc2]
 .intro q1 _ q2 _ UA
  dsimp only[Function.onFun]
  rw[Finset.disjoint_left];intro x hx1 hx2
  have hq1:x.1=q1:=by
   rcases Finset.mem_union.mp hx1 with h01 | h2
   .rcases Finset.mem_union.mp h01 with h0 | h1
    .simp only[Finset.mem_image] at h0;rcases h0 with ⟨_,_,rfl⟩;rfl
    .split_ifs at h1<;>[skip;simp at h1]
     simp only[Finset.mem_image] at h1;rcases h1 with ⟨_,_,rfl⟩;rfl
   .split_ifs at h2<;>[skip;simp at h2]
    simp only[Finset.mem_biUnion,Finset.mem_image] at h2;rcases h2 with ⟨_,_,_,_,rfl⟩;rfl
  have hq2:x.1=q2:=by
   rcases Finset.mem_union.mp hx2 with h01 | h2
   .rcases Finset.mem_union.mp h01 with h0 | h1
    .simp only[Finset.mem_image] at h0;rcases h0 with ⟨_,_,rfl⟩;rfl
    .split_ifs at h1<;>[skip;simp at h1]
     simp only[Finset.mem_image] at h1;rcases h1 with ⟨_,_,rfl⟩;rfl
   .split_ifs at h2<;>[skip;simp at h2]
    simp only[Finset.mem_biUnion,Finset.mem_image] at h2;rcases h2 with ⟨_,_,_,_,rfl⟩;rfl
  exact UA (hq1.symm.trans hq2)
lemma u3v (m s:ℕ):
  Fintype.card (AAY m s)=Qc m s:=by
 rw[Fintype.card_coe,MuM]
noncomputable def udE (e:ℕ × ℕ × ℕ × ℕ):AHu A:=
 Ahq^e.1*Afd^e.2.1*AkW^e.2.2.1*localU^e.2.2.2
lemma HB6 (q j a b p q':ℕ) (hle:p+q'<=q+a+b):
  AVm (udE (A:=A) (q,j,a,b)) p q'=
   if p=a+b/\q'=q then X^(j+2*b) else 0:=by
 have hU:∀ b:ℕ,∃ ADd:AHu A,AHM ADd (b+1)/\
   localU (A:=A)^b=AkW^b*Afd^(2*b)+ADd:=by
  intro b'
  induction b' with
  | zero=>exact ⟨0,u3K 1,by simp⟩
  | succ b ih=>
    rcases ih with ⟨ADd,CMk,hEq⟩
    refine ⟨Ahq^2*(AkW^b*Afd^(2*b))+(Ahq^2+AkW*Afd^2)*ADd,?_,?_⟩
    .apply uwI
     .have h1:AHM (Ahq (A:=A)^2) 2:=by
       rw[show (2:ℕ)=1*2 by rfl];exact u3L GAy 2
      have h2:AHM (AkW (A:=A)^b*Afd^(2*b)) b:=by
       simpa using ulc (u3L IEE b) (unY (Afd^(2*b)))
      exact u1J (by omega) (ulc h1 h2)
     .have h1:AHM (localU (A:=A)) 1:=Jru
      exact u1J (by omega) (ulc h1 CMk)
    .rw[pow_succ,hEq,localU]
     have:AkW (A:=A)^(b+1)*Afd^(2*(b+1))=
       (AkW^b*Afd^(2*b))*(AkW*Afd^2):=by
      rw[pow_succ,show 2*(b+1)=2*b+2 by omega,pow_add];ring
     rw[this];ring
 rcases hU b with ⟨ADd,CMk,hUeq⟩
 have P9:udE (A:=A) (q,j,a,b)=
   AkW^(a+b)*Ahq^q*Afd^(j+2*b)+
   Ahq^q*Afd^j*AkW^a*ADd:=by
  unfold udE
  rw[hUeq,pow_add,pow_add];ring
 have N0:AHM (Ahq (A:=A)^q*Afd^j*AkW^a*ADd) (q+a+b+1):=by
  have h1:AHM (Ahq (A:=A)^q) q:=by
   simpa using u3L GAy q
  have h2:AHM (AkW (A:=A)^a) a:=by
   simpa using u3L IEE a
  have h3:AHM (Ahq (A:=A)^q*Afd^j*AkW^a) (q+a):=by
   have:=ulc (ulc h1 (unY (Afd^j))) h2
   simpa [add_zero] using this
  exact u1J (by omega) (ulc h3 CMk)
 rw[P9]
 have hrb:=N0 p q' (by omega)
 unfold AVm at hrb ⊢
 rw[coeff_add,coeff_add,hrb,add_zero]
 have BSh:(AkW (A:=A)^(a+b)*Ahq^q*Afd^(j+2*b))=
   monomial (a+b) (monomial q (X^(j+2*b))):=by
  unfold AkW Ahq Afd
  rw[<-C_mul_X_pow_eq_monomial,<-C_mul_X_pow_eq_monomial,map_mul,map_pow,map_pow,map_pow]
  ring
 rw[BSh]
 by_cases h1:p=a+b<;>by_cases h2:q'=q<;>simp[h1,h2,coeff_monomial,eq_comm]
lemma Mpy {m s:ℕ} {e1 e2:AAY m s}
  (hp:e1.1.2.2.1+e1.1.2.2.2=e2.1.2.2.1+e2.1.2.2.2)
  (hq:e1.1.1=e2.1.1)
  (hR:e1.1.2.1+2*e1.1.2.2.2=e2.1.2.1+2*e2.1.2.2.2):
  e1=e2:=by
 rcases e1 with ⟨⟨q1,j1,a1,b1⟩,h1⟩
 rcases e2 with ⟨⟨q2,j2,a2,b2⟩,h2⟩
 dsimp at hp hq hR
 subst hq
 have Qv:=((ujg m s q1 j1 a1 b1).mp h1).2.2
 have RK:=((ujg m s q1 j2 a2 b2).mp h2).2.2
 have CRv:(j1:ℤ)-2*a1=(j2:ℤ)-2*a2:=by omega
 apply Subtype.ext
 have FKM:j1=j2/\a1=a2:=by
  rcases Qv with hj1 | rfl<;>rcases RK with hj2 | rfl<;>omega
 rcases FKM with ⟨rfl,rfl⟩
 have hb:b1=b2:=by omega
 subst hb;rfl
theorem u4l (m s:ℕ) (c:AAY m s→A)
  (Amv:AHM (∑ e:AAY m s,YS (c e)*udE e.1) m):
  ∀ e:AAY m s,c e=0:=by
 classical
 by_contra hnot
 push Not at hnot
 let nz:=Finset.univ.filter fun e:AAY m s=>c e≠0
 have Ilw:nz.Nonempty:=by
  rcases hnot with ⟨e,he⟩;exact ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩
 let DeB (e:AAY m s):ℕ:=e.1.1+e.1.2.2.1+e.1.2.2.2
 obtain ⟨e0,he0_mem,he0_min⟩:=Finset.exists_min_image nz DeB Ilw
 have GYS:c e0≠0:=(Finset.mem_filter.mp he0_mem).2
 have PR:DeB e0<m:=
  ((ujg m s _ _ _ _).mp e0.2).2.1
 let p0:=e0.1.2.2.1+e0.1.2.2.2
 let q0:=e0.1.1
 have hzero:=Amv p0 q0 (by dsimp[p0,q0,DeB] at*;omega)
 have hR0:=congrArg (fun P:Polynomial A=>P.coeff (e0.1.2.1+2*e0.1.2.2.2)) hzero
 rw[coeff_zero] at hR0
 have hmul:∀ (a:A) (H:AHu A),
   AVm (YS a*H) p0 q0=C a*AVm H p0 q0:=by
  intro a H;unfold YS AVm;simp[coeff_C_mul]
 unfold AVm at hR0
 rw[udi,udi,udi] at hR0
 have DnY:(∑ e:AAY m s,(((YS (c e)*udE e.1).coeff p0).coeff q0).coeff
   (e0.1.2.1+2*e0.1.2.2.2))=c e0:=by
  rw[Finset.sum_eq_single e0]
  .have h:=hmul (c e0) (udE e0.1)
   change (AVm (YS (c e0)*udE e0.1) p0 q0).coeff _=c e0
   have AVb:=HB6 (A:=A) e0.1.1 e0.1.2.1 e0.1.2.2.1 e0.1.2.2.2 p0 q0
    (by dsimp[p0,q0];omega)
   rw[h,show udE (A:=A) e0.1=udE (e0.1.1,e0.1.2.1,e0.1.2.2.1,e0.1.2.2.2) from rfl,AVb]
   simp[p0,q0,coeff_C_mul,coeff_X_pow]
  .intro e _ UA
   by_cases hce:c e=0
   .simp[hce,YS]
   .have hle:DeB e0<=DeB e:=he0_min e (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hce⟩)
    change (AVm (YS (c e)*udE e.1) p0 q0).coeff _=0
    have AVb:=HB6 (A:=A) e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2 p0 q0
     (by dsimp[p0,q0,DeB] at hle ⊢;omega)
    rw[hmul,show udE (A:=A) e.1=udE (e.1.1,e.1.2.1,e.1.2.2.1,e.1.2.2.2) from rfl,AVb]
    split_ifs with hpq
    .rw[coeff_C_mul,coeff_X_pow]
     split_ifs with hR
     .exfalso;exact UA (Mpy hpq.1.symm hpq.2.symm hR.symm)
     .ring
    .simp
  .intro h;exact absurd (Finset.mem_univ _) h
 rw[DnY] at hR0
 exact GYS hR0
def ufB (m s:ℕ):ℕ->ℕ->ℕ->ℕ->(AAY m s->ℕ)
 | q,j,0,b=>fun e=>if e.1=(q,j,0,b) then 1 else 0
 | q,j,a+1,b=>
   if q+(a+1)+b>=m then fun _=>0
   else if j<2 then fun e=>if e.1=(q,j,a+1,b) then 1 else 0
   else fun e=>
    ufB m s q (j-2) a (b+1) e+
    ufB m s (q+2) (j-2) a b e
theorem u5s [CharP A 2] (m s q j a b:ℕ) (hqs:q+j<=s):
  AHM (udE (A:=A) (q,j,a,b) -
   ∑ e:AAY m s,YS ((ufB m s q j a b e:ℕ):A)*udE e.1) m:=by
 induction a generalizing q j b with
 | zero=>
   by_cases hlt:q+0+b<m
   .have AEr:(q,j,0,b)∈uvv m s:=
     (ujg m s q j 0 b).mpr ⟨hqs,hlt,Or.inr rfl⟩
    have ACa:(∑ e:AAY m s,
      YS ((ufB m s q j 0 b e:ℕ):A)*udE e.1)=
      udE (q,j,0,b):=by
     rw[Finset.sum_eq_single ⟨(q,j,0,b),AEr⟩]
     .simp[ufB,YS]
     .intro e _ UA
      have COk:e.1≠(q,j,0,b):=fun h=>UA (Subtype.ext h)
      simp[ufB,COk,YS]
     .intro h;exact absurd (Finset.mem_univ _) h
    rw[ACa,sub_self];exact u3K m
   .have ACa:(∑ e:AAY m s,
      YS ((ufB m s q j 0 b e:ℕ):A)*udE e.1)=0:=by
     apply Finset.sum_eq_zero;intro e _
     rcases e with ⟨⟨q',j',a',b'⟩,he⟩
     have COk:(q',j',a',b')≠(q,j,0,b):=by
      intro h
      simp only[Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl,rfl,rfl⟩
      have:=((ujg m s q' j' 0 b').mp he).2.1
      omega
     simp[ufB,COk,YS]
    rw[ACa,sub_zero (G:=AHu A)]
    unfold udE
    have h1:AHM (Ahq (A:=A)^q) q:=by simpa using u3L GAy q
    have h2:AHM (localU (A:=A)^b) b:=by simpa using u3L Jru b
    have h3:=ulc (ulc (ulc h1 (unY (Afd^j))) (unY (AkW (A:=A)^0))) h2
    exact u1J (by omega) h3
 | succ a ih=>
   unfold ufB
   split_ifs with hge hj2
   .simp only[Nat.cast_zero,YS,map_zero,zero_mul,Finset.sum_const_zero]
    rw[sub_zero (G:=AHu A)]
    unfold udE
    have h1:AHM (Ahq (A:=A)^q) q:=by simpa using u3L GAy q
    have h2:AHM (AkW (A:=A)^(a+1)) (a+1):=by simpa using u3L IEE (a+1)
    have h3:AHM (localU (A:=A)^b) b:=by simpa using u3L Jru b
    have h4:=ulc (ulc (ulc h1 (unY (Afd^j))) h2) h3
    exact u1J (by omega) h4
   .have AEr:(q,j,a+1,b)∈uvv m s:=
     (ujg m s q j (a+1) b).mpr ⟨hqs,by omega,Or.inl hj2⟩
    have ACa:(∑ e:AAY m s,
      YS (((if e.1=(q,j,a+1,b) then 1 else 0:ℕ):A))*udE e.1)=
      udE (q,j,a+1,b):=by
     rw[Finset.sum_eq_single ⟨(q,j,a+1,b),AEr⟩]
     .simp[YS]
     .intro e _ UA
      have COk:e.1≠(q,j,a+1,b):=fun h=>UA (Subtype.ext h)
      simp[COk,YS]
     .intro h;exact absurd (Finset.mem_univ _) h
    rw[ACa,sub_self];exact u3K m
   ·
    have A96:udE (A:=A) (q,j,a+1,b)=
      udE (q,j-2,a,b+1)+udE (q+2,j-2,a,b):=by
     unfold udE;dsimp only
     have FKM:j=(j-2)+2:=by omega
     have Rd:AkW (A:=A)*Afd^2=localU+Ahq^2:=by
      unfold localU
      have h2w:Ahq (A:=A)^2+Ahq^2=0:=by
       have h2:(2:AHu A)=0:=by
        ext p q' e;rw[show (2:AHu A)=YS 2 by rfl,YS]
        simp[CharTwo.two_eq_zero]
       calc
        Ahq^2+Ahq^2=(2:AHu A)*Ahq^2:=by ring
        _=0:=by rw[h2,zero_mul]
      calc
       AkW*Afd^2=(Ahq^2+Ahq^2)+AkW*Afd^2:=by rw[h2w,zero_add]
       _=(Ahq^2+AkW*Afd^2)+Ahq^2:=by ring
     have hR:Afd (A:=A)^j=Afd^(j-2)*Afd^2:=by
      rw[<-pow_add,<-FKM]
     calc
      Ahq^q*Afd^j*AkW^(a+1)*localU^b
       =Ahq^q*(Afd^(j-2)*Afd^2)*(AkW^a*AkW)*localU^b:=by
         rw[hR,pow_succ AkW a]
      _=Ahq^q*Afd^(j-2)*AkW^a*localU^b*(AkW*Afd^2):=by ring
      _=Ahq^q*Afd^(j-2)*AkW^a*localU^b*(localU+Ahq^2):=by rw[Rd]
      _=Ahq^q*Afd^(j-2)*AkW^a*localU^(b+1)+
        Ahq^(q+2)*Afd^(j-2)*AkW^a*localU^b:=by rw[pow_add,pow_succ];ring
    have Ie6:(∑ e:AAY m s,
      YS (((ufB m s q (j-2) a (b+1) e+
          ufB m s (q+2) (j-2) a b e:ℕ):A))*udE e.1)=
      (∑ e:AAY m s,
       YS ((ufB m s q (j-2) a (b+1) e:ℕ):A)*udE e.1)+
      (∑ e:AAY m s,
       YS ((ufB m s (q+2) (j-2) a b e:ℕ):A)*udE e.1):=by
     rw[<-Finset.sum_add_distrib]
     apply Finset.sum_congr rfl;intro e _
     simp only[Nat.cast_add,YS,map_add,add_mul]
    rw[A96,Ie6,show ∀ x1 x2 y1 y2:AHu A,(x1+x2)-(y1+y2)=(x1-y1)+(x2-y2) by
     intros;ring]
    exact uwI (ih q (j-2) (b+1) (by omega)) (ih (q+2) (j-2) b (by omega))
noncomputable def udF (x0 y0:A) (e:ℕ × ℕ × ℕ × ℕ):AHu A:=
 Afd^e.1*(YS y0+YS x0*Afd+Ahq)^e.2.1*
  (YS (x0^2)+AkW)^e.2.2.2*(YS (y0^2)+localU)^e.2.2.1
noncomputable def ugP (m s:ℕ) (x0 y0:A) (e:ℕ × ℕ × ℕ × ℕ) (idx:AAY m s):A:=
 let (k,r,b,a):=e
 ∑ a'∈Finset.range (a+1),
  ∑ b'∈Finset.range (b+1),
   (Nat.choose a a':A)*(x0^2)^(a-a')*
   ((Nat.choose b b':A)*(y0^2)^(b-b'))*
   (if r=0 then
    ((ufB m s 0 k a' b' idx:ℕ):A)
    else
    y0*((ufB m s 0 k a' b' idx:ℕ):A)+
    x0*((ufB m s 0 (k+1) a' b' idx:ℕ):A)+
    ((ufB m s 1 k a' b' idx:ℕ):A))
theorem u1I [CharP A 2] (m s:ℕ) (x0 y0:A) (k r b a:ℕ)
  (hr:r<2) (hks:k+r<=s):
  AHM (udF x0 y0 (k,r,b,a) -
   ∑ idx:AAY m s,YS (ugP m s x0 y0 (k,r,b,a) idx)*udE idx.1) m:=by
 have Fo1:(YS (x0^2)+AkW)^a=
   ∑ a'∈Finset.range (a+1),YS ((Nat.choose a a':A)*(x0^2)^(a-a'))*AkW^a':=by
  rw[add_comm,add_pow (R:=AHu A)]
  apply Finset.sum_congr rfl;intro a' _
  have hc:YS (x0^2)^(a-a')*(Nat.choose a a':AHu A)=
    YS ((Nat.choose a a':A)*(x0^2)^(a-a')):=by
   unfold YS;simp only[map_mul,map_pow,map_natCast];ring
  rw[mul_assoc,hc];ring
 have Fo2:(YS (y0^2)+localU)^b=
   ∑ b'∈Finset.range (b+1),YS ((Nat.choose b b':A)*(y0^2)^(b-b'))*localU^b':=by
  rw[add_comm,add_pow (R:=AHu A)]
  apply Finset.sum_congr rfl;intro b' _
  have hc:YS (y0^2)^(b-b')*(Nat.choose b b':AHu A)=
    YS ((Nat.choose b b':A)*(y0^2)^(b-b')):=by
   unfold YS;simp only[map_mul,map_pow,map_natCast];ring
  rw[mul_assoc,hc];ring
 have C6p:∀ (c:A) (H:AHu A),AHM H m->AHM (YS c*H) m:=fun c H hH=>by
  simpa using ulc (unY (YS c)) hH
 have K3:r=0\/r=1:=by omega
 have CRv:udF x0 y0 (k,r,b,a) -
   ∑ idx:AAY m s,YS (ugP m s x0 y0 (k,r,b,a) idx)*udE idx.1=
   ∑ a'∈Finset.range (a+1),∑ b'∈Finset.range (b+1),
    YS ((Nat.choose a a':A)*(x0^2)^(a-a')*
     ((Nat.choose b b':A)*(y0^2)^(b-b')))*
    (if r=0 then
     (udE (0,k,a',b') -
      ∑ idx:AAY m s,YS ((ufB m s 0 k a' b' idx:ℕ):A)*udE idx.1)
     else
     YS y0*(udE (0,k,a',b') -
      ∑ idx:AAY m s,YS ((ufB m s 0 k a' b' idx:ℕ):A)*udE idx.1)+
     YS x0*(udE (0,k+1,a',b') -
      ∑ idx:AAY m s,YS ((ufB m s 0 (k+1) a' b' idx:ℕ):A)*udE idx.1)+
     (udE (1,k,a',b') -
      ∑ idx:AAY m s,YS ((ufB m s 1 k a' b' idx:ℕ):A)*udE idx.1)):=by
  unfold udF ugP
  rw[Fo1,Fo2]
  simp_rw[YS]
  have Bhj:∀ (f:ℕ->ℕ->AAY m s->AHu A),
    (∑ idx:AAY m s,∑ a'∈Finset.range (a+1),∑ b'∈Finset.range (b+1),f a' b' idx)=
    ∑ a'∈Finset.range (a+1),∑ b'∈Finset.range (b+1),∑ idx:AAY m s,f a' b' idx:=by
   intro f
   rw[Finset.sum_comm]
   apply Finset.sum_congr rfl;intro a' _;rw[Finset.sum_comm]
  rcases K3 with rfl | rfl
  .simp only[pow_zero,mul_one,↓reduceIte]
   have EeF:Afd (A:=A)^k*
     (∑ a'∈Finset.range (a+1),C (C (C ((Nat.choose a a':A)*(x0^2)^(a-a'))))*AkW^a')*
     (∑ b'∈Finset.range (b+1),C (C (C ((Nat.choose b b':A)*(y0^2)^(b-b'))))*localU^b')=
     ∑ a'∈Finset.range (a+1),∑ b'∈Finset.range (b+1),
      C (C (C ((Nat.choose a a':A)*(x0^2)^(a-a')*
       ((Nat.choose b b':A)*(y0^2)^(b-b')))))*udE (0,k,a',b'):=by
    conv_lhs=>arg 1;rw[Finset.mul_sum]
    rw[Finset.sum_mul]
    apply Finset.sum_congr rfl;intro a' _
    rw[Finset.mul_sum]
    apply Finset.sum_congr rfl;intro b' _
    unfold udE;simp only[pow_zero,one_mul,map_mul];ring
   rw[EeF]
   have Gp8:(∑ idx:AAY m s,
     C (C (C (∑ a'∈Finset.range (a+1),∑ b'∈Finset.range (b+1),
      (Nat.choose a a':A)*(x0^2)^(a-a')*
       ((Nat.choose b b':A)*(y0^2)^(b-b'))*
       ((ufB m s 0 k a' b' idx:ℕ):A))))*udE idx.1)=
     ∑ a'∈Finset.range (a+1),∑ b'∈Finset.range (b+1),
      C (C (C ((Nat.choose a a':A)*(x0^2)^(a-a')*
       ((Nat.choose b b':A)*(y0^2)^(b-b')))))*
      ∑ idx:AAY m s,
       C (C (C ((ufB m s 0 k a' b' idx:ℕ):A)))*udE idx.1:=by
    simp_rw[map_sum,Finset.sum_mul]
    rw[Bhj]
    apply Finset.sum_congr rfl;intro a' _
    apply Finset.sum_congr rfl;intro b' _
    rw[Finset.mul_sum]
    apply Finset.sum_congr rfl;intro idx _
    simp only[map_mul];ring
   rw[Gp8,<-Finset.sum_sub_distrib (G:=AHu A)]
   apply Finset.sum_congr rfl;intro a' _
   rw[<-Finset.sum_sub_distrib (G:=AHu A)]
   apply Finset.sum_congr rfl;intro b' _
   ring
  .simp only[pow_one,one_ne_zero,↓reduceIte]
   have EeF:Afd (A:=A)^k*(C (C (C y0))+C (C (C x0))*Afd+Ahq)*
     (∑ a'∈Finset.range (a+1),C (C (C ((Nat.choose a a':A)*(x0^2)^(a-a'))))*AkW^a')*
     (∑ b'∈Finset.range (b+1),C (C (C ((Nat.choose b b':A)*(y0^2)^(b-b'))))*localU^b')=
     ∑ a'∈Finset.range (a+1),∑ b'∈Finset.range (b+1),
      C (C (C ((Nat.choose a a':A)*(x0^2)^(a-a')*
       ((Nat.choose b b':A)*(y0^2)^(b-b')))))*
      (C (C (C y0))*udE (0,k,a',b')+
       C (C (C x0))*udE (0,k+1,a',b')+
       udE (1,k,a',b')):=by
    conv_lhs=>arg 1;rw[Finset.mul_sum]
    rw[Finset.sum_mul]
    apply Finset.sum_congr rfl;intro a' _
    rw[Finset.mul_sum]
    apply Finset.sum_congr rfl;intro b' _
    unfold udE;simp only[pow_zero,pow_one,one_mul,map_mul,pow_succ];ring
   rw[EeF]
   have Gp8:(∑ idx:AAY m s,
     C (C (C (∑ a'∈Finset.range (a+1),∑ b'∈Finset.range (b+1),
      (Nat.choose a a':A)*(x0^2)^(a-a')*
       ((Nat.choose b b':A)*(y0^2)^(b-b'))*
       (y0*((ufB m s 0 k a' b' idx:ℕ):A)+
        x0*((ufB m s 0 (k+1) a' b' idx:ℕ):A)+
        ((ufB m s 1 k a' b' idx:ℕ):A)))))*udE idx.1)=
     ∑ a'∈Finset.range (a+1),∑ b'∈Finset.range (b+1),
      C (C (C ((Nat.choose a a':A)*(x0^2)^(a-a')*
       ((Nat.choose b b':A)*(y0^2)^(b-b')))))*
      (C (C (C y0))*(∑ idx:AAY m s,
        C (C (C ((ufB m s 0 k a' b' idx:ℕ):A)))*udE idx.1)+
       C (C (C x0))*(∑ idx:AAY m s,
        C (C (C ((ufB m s 0 (k+1) a' b' idx:ℕ):A)))*udE idx.1)+
       (∑ idx:AAY m s,
        C (C (C ((ufB m s 1 k a' b' idx:ℕ):A)))*udE idx.1)):=by
    simp_rw[map_sum,Finset.sum_mul]
    rw[Bhj]
    apply Finset.sum_congr rfl;intro a' _
    apply Finset.sum_congr rfl;intro b' _
    simp_rw[mul_add,Finset.mul_sum,<-Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro idx _
    simp only[map_mul,map_add];ring
   rw[Gp8,<-Finset.sum_sub_distrib (G:=AHu A)]
   apply Finset.sum_congr rfl;intro a' _
   rw[<-Finset.sum_sub_distrib (G:=AHu A)]
   apply Finset.sum_congr rfl;intro b' _
   ring
 rw[CRv]
 apply upx;intro a' _
 apply upx;intro b' _
 apply C6p
 split_ifs with hr0
 .exact u5s m s 0 k a' b' (by omega)
 .apply uwI
  .apply uwI
   .exact C6p _ _ (u5s m s 0 k a' b' (by omega))
   .exact C6p _ _ (u5s m s 0 (k+1) a' b' (by omega))
  .exact u5s m s 1 k a' b' (by omega)
noncomputable def ABm {F:Type*} [CommRing F] (Q:Wa F) (P:Polynomial F):
  Polynomial F:=
 (Q.map (evalRingHom P)).eval P.derivative
lemma G2L {F:Type*} [CommRing F] (Q1 Q2:Wa F) (P:Polynomial F):
  ABm (Q1+Q2) P=ABm Q1 P+ABm Q2 P:=by
 unfold ABm;simp[Polynomial.map_add,eval_add]
lemma upN {F:Type*} [CommRing F] (Q1 Q2:Wa F) (P:Polynomial F):
  ABm (Q1*Q2) P=ABm Q1 P*ABm Q2 P:=by
 unfold ABm;simp[Polynomial.map_mul,eval_mul]
lemma u4I {F:Type*} [CommRing F] (a:F) (P:Polynomial F):
  ABm (cC a) P=C a:=by
 unfold ABm cC;simp
lemma SBm {F:Type*} [CommRing F] (P:Polynomial F):
  ABm cX P=X:=by
 unfold ABm cX;simp
lemma SBn {F:Type*} [CommRing F] (P:Polynomial F):
  ABm cY P=P:=by
 unfold ABm cY;simp
lemma SBl {F:Type*} [CommRing F] (P:Polynomial F):
  ABm cR P=P.derivative:=by
 unfold ABm cR;simp
lemma u4J {F ι:Type*} [CommRing F] (S:Finset ι) (f:ι->Wa F) (P:Polynomial F):
  ABm (∑ i∈S,f i) P=∑ i∈S,ABm (f i) P:=by
 classical
 induction S using Finset.induction_on with
 | empty=>unfold ABm;simp
 | insert a s ha ih=>rw[Finset.sum_insert ha,G2L,ih,Finset.sum_insert ha]
theorem uy6 {F:Type*} [CommRing F] (D W:ℕ) (hD:1<=D)
  (Q:Wa F) (P:Polynomial F) (hP:P.natDegree<=D) (hw:AAE D Q<=W):
  (ABm Q P).natDegree<=W:=by
 have hPd:P.derivative.natDegree<=D-1:=by
  exact (natDegree_derivative_le P).trans (Nat.sub_le_sub_right hP 1)
 unfold ABm
 rw[eval_eq_sum_range]
 refine (natDegree_sum_le _ _).trans (Finset.sup_le fun k _=>?_)
 dsimp only[Function.comp_apply]
 rw[coeff_map]
 by_cases hqk:Q.coeff k=0
 .simp[hqk]
 .rw[coe_evalRingHom,eval_eq_sum_range,Finset.sum_mul]
  refine (natDegree_sum_le _ _).trans (Finset.sup_le fun j _=>?_)
  by_cases hqj:(Q.coeff k).coeff j=0
  .simp[hqj]
  .have S3:((Q.coeff k).coeff j).natDegree+j*D+k*(D-1)<=W:=by
    have hnz:((Q.coeff k).coeff j).coeff ((Q.coeff k).coeff j).natDegree≠0:=
     leadingCoeff_ne_zero.mpr hqj
    exact (ug4 D W Q).mp hw k j _ hnz
   calc
    (((Q.coeff k).coeff j)*P^j*P.derivative^k).natDegree
     <=(((Q.coeff k).coeff j)*P^j).natDegree+(P.derivative^k).natDegree:=natDegree_mul_le
    _≤(((Q.coeff k).coeff j).natDegree+(P^j).natDegree)+k*P.derivative.natDegree:=
      Nat.add_le_add natDegree_mul_le natDegree_pow_le
    _≤((Q.coeff k).coeff j).natDegree+j*P.natDegree+k*(D-1):=by
      have:=natDegree_pow_le (p:=P) (n:=j)
      nlinarith
    _<=W:=by nlinarith
noncomputable def Boz {F:Type*} [CommRing F] (x0 y0:F) (P:Polynomial F):
  AHu F→+*Polynomial F:=
 eval₂RingHom
  (eval₂RingHom
   (eval₂RingHom C P.derivative)
   (P-C y0-(X-C x0)*P.derivative))
  ((X-C x0)^2)
lemma uwm {F:Type*} [CommRing F] (x0 y0 a:F) (P:Polynomial F):
  Boz x0 y0 P (YS a)=C a:=by
 unfold Boz YS;simp
lemma Jlo {F:Type*} [CommRing F] (x0 y0:F) (P:Polynomial F):
  Boz x0 y0 P Afd=P.derivative:=by
 unfold Boz Afd;simp
lemma Jlq {F:Type*} [CommRing F] (x0 y0:F) (P:Polynomial F):
  Boz x0 y0 P Ahq=P-C y0-(X-C x0)*P.derivative:=by
 unfold Boz Ahq;simp
lemma Jlp {F:Type*} [CommRing F] (x0 y0:F) (P:Polynomial F):
  Boz x0 y0 P AkW=(X-C x0)^2:=by
 unfold Boz AkW;simp
lemma SBo {F:Type*} [CommRing F] [CharP F 2] (x0 y0:F) (P:Polynomial F):
  Boz x0 y0 P localU=P^2+C (y0^2):=by
 unfold localU
 rw[map_add,map_pow,map_mul,map_pow,Jlq,Jlp,Jlo]
 have h2:(2:Polynomial F)=0:=by simp[CharTwo.two_eq_zero]
 have hsq:∀ a b:Polynomial F,(a-b)^2=a^2+b^2:=fun a b=>by
  calc
   (a-b)^2=a^2+b^2-2*a*b:=by ring
   _=a^2+b^2:=by rw[h2];ring
 rw[hsq,hsq,mul_pow,map_pow]
 have AyQ:∀ a:Polynomial F,a+a=0:=fun a=>by
  calc
   a+a=2*a:=by ring
   _=0:=by rw[h2,zero_mul]
 calc
  P^2+C y0^2+(X-C x0)^2*P.derivative^2+(X-C x0)^2*P.derivative^2
   =P^2+C y0^2+((X-C x0)^2*P.derivative^2+(X-C x0)^2*P.derivative^2):=by ring
  _=P^2+C y0^2:=by rw[AyQ,add_zero]
theorem u4K {F:Type*} [CommRing F] [CharP F 2]
  (x0 y0:F) (P:Polynomial F) (e:ℕ × ℕ × ℕ × ℕ):
  Boz x0 y0 P (udF x0 y0 e)=ABm (ucS e) P:=by
 unfold udF ucS
 have h2:(2:Polynomial F)=0:=by simp[CharTwo.two_eq_zero]
 have AyQ:∀ a:Polynomial F,a+a=0:=fun a=>by
  calc
   a+a=2*a:=by ring
   _=0:=by rw[h2,zero_mul]
 have Kj:∀ a b:Polynomial F,a-b=a+b:=fun a b=>by
  calc
   a-b=a+b-2*b:=by ring
   _=a+b:=by rw[h2];ring
 have hX2:Boz x0 y0 P (YS (x0^2)+AkW)=X^2:=by
  rw[map_add,uwm,Jlp,map_pow,Kj]
  calc
   C x0^2+(X+C x0)^2=(C x0^2+C x0^2)+2*X*C x0+X^2:=by ring
   _=X^2:=by rw[AyQ,h2];ring
 have hY2:Boz x0 y0 P (YS (y0^2)+localU)=P^2:=by
  rw[map_add,uwm,SBo]
  calc
   C (y0^2)+(P^2+C (y0^2))=P^2+(C (y0^2)+C (y0^2)):=by ring
   _=P^2:=by rw[AyQ,add_zero]
 have Gpu:Boz x0 y0 P (YS y0+YS x0*Afd+Ahq)=P+X*P.derivative:=by
  rw[map_add,map_add,map_mul,uwm,uwm,Jlo,Jlq]
  rw[Kj,Kj,Kj]
  calc
   C y0+C x0*P.derivative+(P+C y0+(X+C x0)*P.derivative)
    =(C y0+C y0)+(C x0*P.derivative+C x0*P.derivative)+(P+X*P.derivative):=by ring
   _=P+X*P.derivative:=by rw[AyQ,AyQ,zero_add,zero_add]
 simp only[map_mul,map_pow,Jlo,hX2,hY2,Gpu,
  upN,G2L,SBl,SBn,SBm,
  show ∀ (Q:Wa F) (n:ℕ),ABm (Q^n) P=(ABm Q P)^n from
   fun Q n=>by induction n with
    | zero=>unfold ABm;simp
    | succ n ih=>rw[pow_succ,pow_succ,upN,ih]]
theorem M5m {F:Type*} [CommRing F] [CharP F 2] (x0:F) (P:Polynomial F):
  (X-C x0)^2∣P-C (P.eval x0)-(X-C x0)*P.derivative:=by
 let W:Polynomial F:=P-C (P.eval x0)-(X-C x0)*P.derivative
 have hW0:W.eval x0=0:=by simp[W]
 obtain ⟨Q,hQ⟩:=dvd_iff_isRoot.mpr hW0
 have Q9:P.derivative.derivative=0:=by
  ext n
  rw[coeff_derivative,coeff_derivative,coeff_zero]
  have h2:(((n+1:ℕ):F)+1)*((n:F)+1)=0:=by
   have hev:2∣(n+2)*(n+1):=by
    rcases Nat.even_or_odd n with ⟨k,rfl⟩ | ⟨k,rfl⟩
    .exact ⟨(k+1)*(2*k+1),by ring⟩
    .exact ⟨(2*k+3)*(k+1),by ring⟩
   obtain ⟨t,ht⟩:=hev
   have BHC:(((n+1:ℕ):F)+1)*((n:F)+1)=(((n+2)*(n+1):ℕ):F):=by
    push_cast;ring
   rw[BHC,ht,Nat.cast_mul,Nat.cast_ofNat,CharTwo.two_eq_zero,zero_mul]
  calc
   P.coeff (n+1+1)*(((n+1:ℕ):F)+1)*((n:F)+1)
    =P.coeff (n+1+1)*((((n+1:ℕ):F)+1)*((n:F)+1)):=by ring
   _=0:=by rw[h2,mul_zero]
 have Mc:W.derivative=0:=by
  dsimp[W]
  rw[derivative_sub,derivative_sub,derivative_C,sub_zero,derivative_mul,
   derivative_sub,derivative_X,derivative_C,sub_zero,one_mul,Q9,mul_zero,add_zero,sub_self]
 have PD:Q.eval x0=0:=by
  rw[hQ,derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,one_mul] at Mc
  have h:=congrArg (fun R:Polynomial F=>R.eval x0) Mc
  simpa using h
 obtain ⟨R,hR⟩:=dvd_iff_isRoot.mpr PD
 refine ⟨R,?_⟩
 change W=_
 rw[hQ,hR,sq,mul_assoc]
theorem G3o {F:Type*} [CommRing F] [CharP F 2]
  (x0 y0:F) (P:Polynomial F) (Rf:P.eval x0=y0) {H:AHu F} {m:ℕ}
  (AdN:AHM H m):
  (X-C x0)^(2*m)∣Boz x0 y0 P H:=by
 have P5:(X-C x0)^2∣(P-C y0-(X-C x0)*P.derivative):=by
  rw[<-Rf];exact M5m x0 P
 rw[Boz]
 change (X-C x0)^(2*m)∣eval₂ _ _ H
 rw[eval₂_eq_sum_range]
 apply Finset.dvd_sum;intro p _
 change (X-C x0)^(2*m)∣eval₂ _ _ (H.coeff p)*_
 rw[eval₂_eq_sum_range,Finset.sum_mul]
 apply Finset.dvd_sum;intro q _
 by_cases hlt:p+q<m
 .have hz:(H.coeff p).coeff q=0:=AdN p q hlt
  simp[hz]
 .have hge:m<=p+q:=by omega
  have h1:(X-C x0)^(2*q)∣(P-C y0-(X-C x0)*P.derivative)^q:=by
   rw[pow_mul];exact pow_dvd_pow_of_dvd P5 q
  have h2:(X-C x0)^(2*p)=((X-C x0)^2)^p:=by rw[pow_mul]
  have h3:(X-C x0)^(2*m)∣(X-C x0)^(2*q)*(X-C x0)^(2*p):=by
   rw[<-pow_add];exact pow_dvd_pow _ (by omega)
  rw[<-h2,mul_assoc]
  exact h3.trans (dvd_mul_of_dvd_right (mul_dvd_mul h1 dvd_rfl) _)
noncomputable def ZG {F:Type*} [CommRing F] (Q:Wa (Polynomial F)) (z:F):
  Wa F:=
 Q.map (Polynomial.mapRingHom (Polynomial.mapRingHom (evalRingHom z)))
noncomputable def Axa {F:Type*} [CommRing F] (H:AHu (Polynomial F)) (z:F):
  AHu F:=
 H.map (Polynomial.mapRingHom (Polynomial.mapRingHom (evalRingHom z)))
lemma G2M {F:Type*} [CommRing F] (H1 H2:AHu (Polynomial F)) (z:F):
  Axa (H1+H2) z=Axa H1 z+Axa H2 z:=by
 unfold Axa;simp[Polynomial.map_add]
lemma usr {F:Type*} [CommRing F] (H1 H2:AHu (Polynomial F)) (z:F):
  Axa (H1*H2) z=Axa H1 z*Axa H2 z:=by
 unfold Axa;simp[Polynomial.map_mul]
lemma uwo {F:Type*} [CommRing F] (a:Polynomial F) (z:F):
  Axa (YS a) z=YS (a.eval z):=by
 unfold Axa YS;simp
lemma SBr {F:Type*} [CommRing F] (z:F):
  Axa (Afd:AHu (Polynomial F)) z=Afd:=by
 unfold Axa Afd;simp
lemma Mxl {F:Type*} [CommRing F] (z:F):
  Axa (Ahq:AHu (Polynomial F)) z=Ahq:=by
 unfold Axa Ahq;simp
lemma Mxk {F:Type*} [CommRing F] (z:F):
  Axa (AkW:AHu (Polynomial F)) z=AkW:=by
 unfold Axa AkW;simp
lemma SBs {F:Type*} [CommRing F] (z:F):
  Axa (localU:AHu (Polynomial F)) z=localU:=by
 unfold localU;rw[G2M,usr]
 simp[Axa,Ahq,AkW,Afd]
lemma uya {F:Type*} [CommRing F] (x0:F) (y0:Polynomial F)
  (e:ℕ × ℕ × ℕ × ℕ) (z:F):
  Axa (udF (C x0) y0 e) z=udF x0 (y0.eval z) e:=by
 unfold udF
 have BUH:∀ (H:AHu (Polynomial F)) (n:ℕ),
   Axa (H^n) z=(Axa H z)^n:=fun H n=>by
  unfold Axa;rw[Polynomial.map_pow]
 simp[usr,G2M,BUH,SBr,Mxl,
  Mxk,SBs,uwo]
lemma utd {F:Type*} [CommRing F] (e:ℕ × ℕ × ℕ × ℕ) (z:F):
  ZG (ucS e) z=ucS e:=by
 unfold ucS ZG cR cY cX
 simp[Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add]
lemma utc {F:Type*} [CommRing F] (a:Polynomial F) (z:F):
  ZG (cC a) z=cC (a.eval z):=by
 unfold ZG cC;simp
lemma u9B {F:Type*} [CommRing F] {H:AHu (Polynomial F)} {m:ℕ}
  (h:AHM H m) (z:F):AHM (Axa H z) m:=by
 intro p q hpq
 unfold Axa AVm
 rw[coeff_map,coe_mapRingHom,coeff_map,show (H.coeff p).coeff q=0 from h p q hpq,map_zero]
lemma F9j {F I J:Type*} [Field F] [Fintype I] [Fintype J]
  (L:(I->F)→ₗ[F] (J->F)) (hlt:Fintype.card J<Fintype.card I):
  ∃ v:I->F,v≠0/\L v=0:=by
 by_contra h
 push Not at h
 have hinj:Function.Injective L:=by
  rw[<-LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
  intro v hv
  by_contra UA
  exact h v UA hv
 have hle:=LinearMap.finrank_le_finrank_of_injective hinj
 rw[Module.finrank_pi,Module.finrank_pi] at hle
 omega
lemma SCK {K B0 B1:Type*} [Field K]
  [Fintype B0] [Fintype B1] [DecidableEq B0]
  (T:(B1->K)→ₗ[K] (B0->K)) (hT:Function.Injective T):
  ∃ I0:Finset B0,
   I0.card+Fintype.card B1=Fintype.card B0/\
   ∀ v:B0->K,(∀ b ∉ I0,v b=0)->v∈LinearMap.range T->v=0:=by
 classical
 let P (S:Finset B0):Prop:=
  ∀ v:B0->K,(∀ b ∉ S,v b=0)->v∈LinearMap.range T->v=0
 have hP0:P ∅:=fun v hv _=>by funext b;exact hv b (Finset.notMem_empty b)
 let valid:=Finset.univ.filter P
 have N1:valid.Nonempty:=⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hP0⟩⟩
 obtain ⟨I0,hI0_mem,hI0_max⟩:=Finset.exists_max_image valid Finset.card N1
 have Lo:P I0:=(Finset.mem_filter.mp hI0_mem).2
 let K4:Submodule K (B0->K):=
  {carrier:={ v | ∀ b ∉ I0,v b=0}
   add_mem':=fun ha hb b h=>by simp[ha b h,hb b h]
   zero_mem':=fun _ _=>rfl
   smul_mem':=fun c _ ha b h=>by simp[ha b h]}
 have C7Q:Disjoint K4 (LinearMap.range T):=by
  rw[Submodule.disjoint_def];exact Lo
 have FRy:K4 ⊔ LinearMap.range T=⊤:=by
  rw[eq_top_iff]
  intro v _
  rw[show v=∑ b:B0,v b • Pi.single b 1 from by
   funext b';simp[Finset.sum_apply,Pi.single_apply]]
  apply Submodule.sum_mem
  intro b _
  apply Submodule.smul_mem
  by_cases hb:b∈I0
  .exact Submodule.mem_sup_left (fun b' hb'=>by
    have UA:b'≠b:=fun h=>hb' (h ▸ hb)
    simp[Pi.single_apply,UA])
  ·
   have Ln:¬ P (insert b I0):=by
    intro hP'
    have C7S:insert b I0∈valid:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,hP'⟩
    have hle:=hI0_max (insert b I0) C7S
    rw[Finset.card_insert_of_notMem hb] at hle
    omega
   unfold P at Ln;push Not at Ln
   rcases Ln with ⟨w,hw_supp,hw_rng,hw_ne⟩
   have hwb:w b≠0:=by
    intro h0
    apply hw_ne
    exact Lo w (fun b' hb'=>by
     by_cases hbb':b'=b
     .subst hbb';exact h0
     .exact hw_supp b' (by simp[hb',hbb'])) hw_rng
   let u:B0->K:=w-w b • Pi.single b (1:K)
   have hu:u∈K4:=by
    intro b' hb'
    by_cases hbb':b'=b
    .subst hbb';simp[u]
    .have h0:=hw_supp b' (by simp[hb',hbb'])
     simp[u,h0,hbb']
   have heq:Pi.single b (1:K)=(-(w b)⁻¹ • u)+(w b)⁻¹ • w:=by
    funext b'
    simp only[u,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
    by_cases hbb':b'=b
    .subst hbb';simp[inv_mul_cancel₀ hwb]
    .simp[hbb']
   rw[heq]
   exact Submodule.add_mem_sup (Submodule.smul_mem _ _ hu) (Submodule.smul_mem _ _ hw_rng)
 have Csz:=Submodule.finrank_sup_add_finrank_inf_eq K4 (LinearMap.range T)
 rw[FRy,C7Q.eq_bot,finrank_top,finrank_bot,add_zero,Module.finrank_pi] at Csz
 have Pe:Module.finrank K (LinearMap.range T)=Fintype.card B1:=by
  rw[LinearMap.finrank_range_of_inj hT,Module.finrank_pi]
 have Nr:Module.finrank K K4=I0.card:=by
  let e:K4 ≃ₗ[K] (I0->K):=
   {toFun:=fun v i=>v.1 i.1
    invFun:=fun f=>⟨fun b=>if h:b∈I0 then f ⟨b,h⟩ else 0,
     fun b hb=>dif_neg hb⟩
    left_inv:=fun ⟨v,hv⟩=>Subtype.ext (funext fun b=>by
     by_cases h:b∈I0
     .simp[h]
     .simp[h,(hv b h).symm])
    right_inv:=fun f=>funext fun ⟨b,hb⟩=>by simp[hb]
    map_add':=fun _ _=>rfl
    map_smul':=fun _ _=>rfl}
  rw[LinearEquiv.finrank_eq e,Module.finrank_pi,Fintype.card_coe]
 rw[Pe,Nr] at Csz
 exact ⟨I0,Csz.symm,Lo⟩
noncomputable def uhA {F:Type*} [CommRing F] {wY Mg d m s:ℕ}
  (x0 y0:F) (WZ:UK wY Mg d->F) (e2:ℕ × ℕ × ℕ × ℕ)
  (idx:AAY m s):F:=
 let (q2,j2,a2,b2):=e2
 ∑ e1:UK wY Mg d,
  let (k1,r1,b1,a1):=e1.1
  WZ e1*
  ∑ a'∈Finset.range (a1+1),
   ∑ b'∈Finset.range (b1+1),
    (Nat.choose a1 a':F)*(x0^2)^(a1-a')*
    ((Nat.choose b1 b':F)*(y0^2)^(b1-b'))*
    (if r1=0 then
     ((ufB m s q2 (k1+j2) (a'+a2) (b'+b2) idx:ℕ):F)
     else
     y0*((ufB m s q2 (k1+j2) (a'+a2) (b'+b2) idx:ℕ):F)+
     x0*((ufB m s q2 (k1+1+j2) (a'+a2) (b'+b2) idx:ℕ):F)+
     ((ufB m s (q2+1) (k1+j2) (a'+a2) (b'+b2) idx:ℕ):F))
theorem GAz {F:Type*} [CommRing F] [CharP F 2] {wY Mg d m s:ℕ}
  (hwY:0<wY) (hd:d<=s) (x0 y0:F) (WZ:UK wY Mg d->F)
  (e2:ℕ × ℕ × ℕ × ℕ) (he2:e2.1+e2.2.1<=s-d):
  AHM ((∑ e1:UK wY Mg d,YS (WZ e1)*udF x0 y0 e1.1)*udE e2 -
   ∑ idx:AAY m s,YS (uhA x0 y0 WZ e2 idx)*udE idx.1) m:=by
 have C6p:∀ (c:F) (H:AHu F),AHM H m->AHM (YS c*H) m:=fun c H hH=>by
  simpa using ulc (unY (YS c)) hH
 have Nz:(∑ e1:UK wY Mg d,YS (WZ e1)*udF x0 y0 e1.1)*udE e2 -
   ∑ idx:AAY m s,YS (uhA x0 y0 WZ e2 idx)*udE idx.1=
   ∑ e1:UK wY Mg d,YS (WZ e1)*
    (udF x0 y0 e1.1*udE e2 -
     ∑ idx:AAY m s,YS (
      let (k1,r1,b1,a1):=e1.1
      let (q2,j2,a2,b2):=e2
      ∑ a'∈Finset.range (a1+1),∑ b'∈Finset.range (b1+1),
       (Nat.choose a1 a':F)*(x0^2)^(a1-a')*
       ((Nat.choose b1 b':F)*(y0^2)^(b1-b'))*
       (if r1=0 then
        ((ufB m s q2 (k1+j2) (a'+a2) (b'+b2) idx:ℕ):F)
        else
        y0*((ufB m s q2 (k1+j2) (a'+a2) (b'+b2) idx:ℕ):F)+
        x0*((ufB m s q2 (k1+1+j2) (a'+a2) (b'+b2) idx:ℕ):F)+
        ((ufB m s (q2+1) (k1+j2) (a'+a2) (b'+b2) idx:ℕ):F)))*
      udE idx.1):=by
  rw[Finset.sum_mul]
  unfold uhA
  simp_rw[YS,map_sum,Finset.sum_mul]
  rw[Finset.sum_comm,<-Finset.sum_sub_distrib (G:=AHu F)]
  apply Finset.sum_congr rfl;intro e1 _
  have hms:∀ x y z:AHu F,x*(y-z)=x*y-x*z:=fun x y z=>
   eq_sub_of_add_eq (G:=AHu F) (by rw[<-mul_add,sub_add_cancel (G:=AHu F)])
  rw[mul_assoc,hms];congr 1
  refine (Finset.sum_congr rfl fun idx _=>?_).trans (Finset.mul_sum _ _ _).symm
  simp only[map_mul,map_sum,Finset.mul_sum,Finset.sum_mul,mul_assoc]
 rw[Nz]
 apply upx;intro e1 _
 apply C6p
 rcases e1 with ⟨⟨k1,r1,b1,a1⟩,he1⟩
 rcases e2 with ⟨q2,j2,a2,b2⟩
 dsimp only at he2 ⊢
 have AEr:=(uew wY Mg d hwY k1 r1 b1 a1).mp he1
 have Fo1:(YS (x0^2)+AkW)^a1=
   ∑ a'∈Finset.range (a1+1),YS ((Nat.choose a1 a':F)*(x0^2)^(a1-a'))*AkW^a':=by
  rw[add_comm,add_pow (R:=AHu F)];apply Finset.sum_congr rfl;intro a' _
  have hc:YS (x0^2)^(a1-a')*(Nat.choose a1 a':AHu F)=
    YS ((Nat.choose a1 a':F)*(x0^2)^(a1-a')):=by
   unfold YS;simp only[map_mul,map_pow,map_natCast];ring
  rw[mul_assoc,hc];ring
 have Fo2:(YS (y0^2)+localU)^b1=
   ∑ b'∈Finset.range (b1+1),YS ((Nat.choose b1 b':F)*(y0^2)^(b1-b'))*localU^b':=by
  rw[add_comm,add_pow (R:=AHu F)];apply Finset.sum_congr rfl;intro b' _
  have hc:YS (y0^2)^(b1-b')*(Nat.choose b1 b':AHu F)=
    YS ((Nat.choose b1 b':F)*(y0^2)^(b1-b')):=by
   unfold YS;simp only[map_mul,map_pow,map_natCast];ring
  rw[mul_assoc,hc];ring
 have Bhj:∀ (f:ℕ->ℕ->AAY m s->AHu F),
   (∑ idx:AAY m s,∑ a'∈Finset.range (a1+1),∑ b'∈Finset.range (b1+1),f a' b' idx)=
   ∑ a'∈Finset.range (a1+1),∑ b'∈Finset.range (b1+1),∑ idx:AAY m s,f a' b' idx:=by
  intro f;rw[Finset.sum_comm];apply Finset.sum_congr rfl;intro a' _;rw[Finset.sum_comm]
 have K3:r1=0\/r1=1:=by omega
 rcases K3 with rfl | rfl
 .have hEq:udF x0 y0 (k1,0,b1,a1)*udE (q2,j2,a2,b2) -
    ∑ idx:AAY m s,YS (
     ∑ a'∈Finset.range (a1+1),∑ b'∈Finset.range (b1+1),
      (Nat.choose a1 a':F)*(x0^2)^(a1-a')*
      ((Nat.choose b1 b':F)*(y0^2)^(b1-b'))*
      ((ufB m s q2 (k1+j2) (a'+a2) (b'+b2) idx:ℕ):F))*udE idx.1=
    ∑ a'∈Finset.range (a1+1),∑ b'∈Finset.range (b1+1),
     YS ((Nat.choose a1 a':F)*(x0^2)^(a1-a')*
      ((Nat.choose b1 b':F)*(y0^2)^(b1-b')))*
     (udE (q2,k1+j2,a'+a2,b'+b2) -
      ∑ idx:AAY m s,YS ((ufB m s q2 (k1+j2) (a'+a2) (b'+b2) idx:ℕ):F)*
       udE idx.1):=by
   unfold udF;rw[pow_zero,mul_one,Fo1,Fo2]
   have EeF:Afd^k1*
     (∑ a'∈Finset.range (a1+1),YS ((Nat.choose a1 a':F)*(x0^2)^(a1-a'))*AkW^a')*
     (∑ b'∈Finset.range (b1+1),YS ((Nat.choose b1 b':F)*(y0^2)^(b1-b'))*localU^b')*
     udE (q2,j2,a2,b2)=
     ∑ a'∈Finset.range (a1+1),∑ b'∈Finset.range (b1+1),
      YS ((Nat.choose a1 a':F)*(x0^2)^(a1-a')*
       ((Nat.choose b1 b':F)*(y0^2)^(b1-b')))*
      udE (q2,k1+j2,a'+a2,b'+b2):=by
    conv_lhs=>arg 1;arg 1;rw[Finset.mul_sum]
    rw[Finset.sum_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl;intro a' _
    conv_lhs=>arg 1;rw[Finset.mul_sum]
    rw[Finset.sum_mul]
    apply Finset.sum_congr rfl;intro b' _
    unfold udE YS;simp only[map_mul,pow_add];ring
   rw[EeF]
   simp_rw[YS,map_sum,Finset.sum_mul]
   rw[Bhj,<-Finset.sum_sub_distrib (G:=AHu F)]
   apply Finset.sum_congr rfl;intro a' _
   rw[<-Finset.sum_sub_distrib (G:=AHu F)]
   apply Finset.sum_congr rfl;intro b' _
   have hms:∀ x y z:AHu F,x*(y-z)=x*y-x*z:=fun x y z=>
   eq_sub_of_add_eq (G:=AHu F) (by rw[<-mul_add,sub_add_cancel (G:=AHu F)])
   rw[hms];congr 1
   refine (Finset.sum_congr rfl fun idx _=>?_).trans (Finset.mul_sum _ _ _).symm
   simp only[map_mul];ring
  simp only[↓reduceIte]
  rw[hEq]
  apply upx;intro a' _;apply upx;intro b' _;apply C6p
  exact u5s m s q2 (k1+j2) (a'+a2) (b'+b2) (by omega)
 .have hEq:udF x0 y0 (k1,1,b1,a1)*udE (q2,j2,a2,b2) -
    ∑ idx:AAY m s,YS (
     ∑ a'∈Finset.range (a1+1),∑ b'∈Finset.range (b1+1),
      (Nat.choose a1 a':F)*(x0^2)^(a1-a')*
      ((Nat.choose b1 b':F)*(y0^2)^(b1-b'))*
      (y0*((ufB m s q2 (k1+j2) (a'+a2) (b'+b2) idx:ℕ):F)+
       x0*((ufB m s q2 (k1+1+j2) (a'+a2) (b'+b2) idx:ℕ):F)+
       ((ufB m s (q2+1) (k1+j2) (a'+a2) (b'+b2) idx:ℕ):F)))*
     udE idx.1=
    ∑ a'∈Finset.range (a1+1),∑ b'∈Finset.range (b1+1),
     YS ((Nat.choose a1 a':F)*(x0^2)^(a1-a')*
      ((Nat.choose b1 b':F)*(y0^2)^(b1-b')))*
     (YS y0*(udE (q2,k1+j2,a'+a2,b'+b2) -
       ∑ idx:AAY m s,YS ((ufB m s q2 (k1+j2) (a'+a2) (b'+b2) idx:ℕ):F)*udE idx.1)+
      YS x0*(udE (q2,k1+1+j2,a'+a2,b'+b2) -
       ∑ idx:AAY m s,YS ((ufB m s q2 (k1+1+j2) (a'+a2) (b'+b2) idx:ℕ):F)*udE idx.1)+
      (udE (q2+1,k1+j2,a'+a2,b'+b2) -
       ∑ idx:AAY m s,YS ((ufB m s (q2+1) (k1+j2) (a'+a2) (b'+b2) idx:ℕ):F)*udE idx.1)):=by
   unfold udF;rw[pow_one,Fo1,Fo2]
   have EeF:Afd^k1*(YS y0+YS x0*Afd+Ahq)*
     (∑ a'∈Finset.range (a1+1),YS ((Nat.choose a1 a':F)*(x0^2)^(a1-a'))*AkW^a')*
     (∑ b'∈Finset.range (b1+1),YS ((Nat.choose b1 b':F)*(y0^2)^(b1-b'))*localU^b')*
     udE (q2,j2,a2,b2)=
     ∑ a'∈Finset.range (a1+1),∑ b'∈Finset.range (b1+1),
      YS ((Nat.choose a1 a':F)*(x0^2)^(a1-a')*
       ((Nat.choose b1 b':F)*(y0^2)^(b1-b')))*
      (YS y0*udE (q2,k1+j2,a'+a2,b'+b2)+
       YS x0*udE (q2,k1+1+j2,a'+a2,b'+b2)+
       udE (q2+1,k1+j2,a'+a2,b'+b2)):=by
    conv_lhs=>arg 1;arg 1;rw[Finset.mul_sum]
    rw[Finset.sum_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl;intro a' _
    conv_lhs=>arg 1;rw[Finset.mul_sum]
    rw[Finset.sum_mul]
    apply Finset.sum_congr rfl;intro b' _
    unfold udE YS;simp only[map_mul,pow_add,pow_succ];ring
   rw[EeF]
   simp_rw[YS,map_sum,Finset.sum_mul]
   rw[Bhj,<-Finset.sum_sub_distrib (G:=AHu F)]
   apply Finset.sum_congr rfl;intro a' _
   rw[<-Finset.sum_sub_distrib (G:=AHu F)]
   apply Finset.sum_congr rfl;intro b' _
   have hms:∀ x y z:AHu F,x*(y-z)=x*y-x*z:=fun x y z=>
    eq_sub_of_add_eq (G:=AHu F) (by rw[<-mul_add,sub_add_cancel (G:=AHu F)])
   simp_rw[mul_add,hms,Finset.mul_sum]
   have h3:∀ (f1 f2 f3:AAY m s->AHu F),
     (∑ i,f1 i)+(∑ i,f2 i)+(∑ i,f3 i)=∑ i,(f1 i+f2 i+f3 i):=by
    intro f1 f2 f3;rw[<-Finset.sum_add_distrib,<-Finset.sum_add_distrib]
   rw[show ∀ a b c d e f:AHu F,(a-d)+(b-e)+(c-f)=(a+b+c)-(d+e+f) by intros;ring]
   refine congrArg₂ (· -·) rfl ?_
   rw[h3];apply Finset.sum_congr rfl;intro idx _
   simp only[map_mul,map_add];ring
  simp only[one_ne_zero,↓reduceIte]
  rw[hEq]
  apply upx;intro a' _;apply upx;intro b' _;apply C6p
  apply uwI
  .apply uwI
   .exact C6p _ _ (u5s m s q2 (k1+j2) (a'+a2) (b'+b2) (by omega))
   .exact C6p _ _ (u5s m s q2 (k1+1+j2) (a'+a2) (b'+b2) (by omega))
  .exact u5s m s (q2+1) (k1+j2) (a'+a2) (b'+b2) (by omega)
end LocalRing
def CLu (wY W s:ℕ):ℕ:=
 ∑ e∈ulV wY W s,(2*e.2.2.1+e.2.1)
def Jsk (wY rem r:ℕ):ℕ:=
 let AQ1:=rem/(2*wY)
 let c0:=rem/2+1
 r*((AQ1+1)*c0-wY*AQ1*(AQ1+1)/2)+
  (AQ1*(AQ1+1)*c0-wY*AQ1*(AQ1+1)*(2*AQ1+1)/3)
def GA8 (wY W s:ℕ):ℕ:=
 ∑ k∈Finset.range (s+1),
  ∑ r∈Finset.range 2,
   if k+r<=s then
    let cost:=k*(wY-1)+r*wY
    if cost<=W then Jsk wY (W-cost) r
    else 0
   else 0
private lemma Re (wY rem r:ℕ) (hwY:0<wY):
  let AQ1:=rem/(2*wY)
  ∑ b∈Finset.range (AQ1+1),(2*b+r)*((rem-2*b*wY)/2+1)=
   Jsk wY rem r:=by
 intro AQ1
 let c0:=rem/2+1
 have Axc:∀ b∈Finset.range (AQ1+1),
   (2*b+r)*((rem-2*b*wY)/2+1)=(2*b+r)*(c0-b*wY):=by
  intro b hb
  have FRj:b<=AQ1:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
  have hmul:2*(b*wY)<=rem:=by
   have h1:b*(2*wY)<=rem/(2*wY)*(2*wY):=Nat.mul_le_mul_right _ FRj
   have h2:rem/(2*wY)*(2*wY)<=rem:=Nat.div_mul_le_self rem (2*wY)
   linarith
  have AQ2:(rem-2*b*wY)/2=rem/2-b*wY:=by
   rw[show 2*b*wY=2*(b*wY) by ring];omega
  have CfE:b*wY<=rem/2:=by omega
  congr 1;dsimp[c0];omega
 rw[Finset.sum_congr rfl Axc]
 have A4x:(∑ b∈Finset.range (AQ1+1),(2*b+r)*(c0-b*wY))=
   r*(∑ b∈Finset.range (AQ1+1),(c0-b*wY))+
   (∑ b∈Finset.range (AQ1+1),2*b*(c0-b*wY)):=by
  rw[Finset.mul_sum,<-Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro b _;ring
 rw[A4x]
 have O0:∑ b∈Finset.range (AQ1+1),(c0-b*wY)=
   (AQ1+1)*c0-wY*AQ1*(AQ1+1)/2:=by
  have hEq:=ID2 wY rem hwY
  dsimp only at hEq
  rw[<-hEq];apply Finset.sum_congr rfl;intro b hb
  have FRj:b<=AQ1:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
  have hmul:2*(b*wY)<=rem:=by
   have h1:b*(2*wY)<=rem/(2*wY)*(2*wY):=Nat.mul_le_mul_right _ FRj
   have h2:rem/(2*wY)*(2*wY)<=rem:=Nat.div_mul_le_self rem (2*wY)
   linarith
  have AQ2:(rem-2*b*wY)/2=rem/2-b*wY:=by
   rw[show 2*b*wY=2*(b*wY) by ring];omega
  dsimp[c0];omega
 have Nn:AQ1*wY<=c0:=by
  have h0:2*(AQ1*wY)<=rem:=by
   have:=Nat.div_mul_le_self rem (2*wY);dsimp[AQ1] at*;linarith
  dsimp[c0];omega
 have O2:∑ b∈Finset.range (AQ1+1),2*b*(c0-b*wY)=
   AQ1*(AQ1+1)*c0-wY*AQ1*(AQ1+1)*(2*AQ1+1)/3:=by
  have LR:∀ n:ℕ,3∣n*(n+1)*(2*n+1):=by
   intro n
   have hm:n % 3<3:=Nat.mod_lt n (by norm_num)
   set q:=n/3;set t:=n % 3
   have hn:n=3*q+t:=by omega
   rw[hn];interval_cases t
   .exact ⟨q*(3*q+1)*(6*q+1),by ring⟩
   .exact ⟨(3*q+1)*(3*q+2)*(2*q+1),by ring⟩
   .exact ⟨(3*q+2)*(q+1)*(6*q+5),by ring⟩
  have EZx:∀ n:ℕ,n<=AQ1+1 ->
    (∑ b∈Finset.range n,((2*b*(c0-b*wY):ℕ):ℤ))=
     (((n-1)*n*c0:ℕ):ℤ)-(wY:ℤ)*(((n-1)*n*(2*(n-1)+1)/3:ℕ):ℤ):=by
   intro n hn
   induction n with
   | zero=>simp
   | succ m ih=>
     rw[Finset.sum_range_succ,ih (by omega)]
     have I8P:m*wY<=c0:=(Nat.mul_le_mul_right wY (by omega:m<=AQ1)).trans Nn
     have On:m*(m+1)*(2*m+1)/3=
       (m-1)*m*(2*(m-1)+1)/3+2*m*m:=by
      cases m with
      | zero=>simp
      | succ k=>
        simp only[Nat.add_sub_cancel]
        obtain ⟨u,hu⟩:=LR k
        obtain ⟨v,hv⟩:=LR (k+1)
        rw[hu,hv,Nat.mul_div_right _ (by norm_num),Nat.mul_div_right _ (by norm_num)]
        have Clh:3*v=3*u+6*((k+1)*(k+1)):=by
         rw[<-hu,<-hv];ring
        have h2:2*(k+1)*(k+1)=2*((k+1)*(k+1)):=by ring
        rw[h2];omega
     rw[Nat.add_sub_cancel,On]
     have Iuk:((2*m*(c0-m*wY):ℕ):ℤ)=2*(m:ℤ)*((c0:ℤ)-(m:ℤ)*(wY:ℤ)):=by
      rw[Nat.cast_mul,Nat.cast_sub I8P];push_cast;ring
     rw[Iuk]
     cases m with
     | zero=>simp
     | succ k=>simp only[Nat.add_sub_cancel];push_cast;ring
  have GWg:wY*AQ1*(AQ1+1)*(2*AQ1+1)/3<=AQ1*(AQ1+1)*c0:=by
   cases hb:AQ1 with
   | zero=>simp
   | succ k=>
     have N4:(k+1)*wY<=c0:=by rwa [<-hb]
     have h3:2*(k+1)+1<=3*(k+1):=by omega
     have h1:wY*(k+1)*(k+1+1)*(2*(k+1)+1)<=
       3*((k+1)*(k+1+1)*c0):=by
      calc
       wY*(k+1)*(k+1+1)*(2*(k+1)+1)
        <=wY*(k+1)*(k+1+1)*(3*(k+1)):=Nat.mul_le_mul_left _ h3
       _=3*((k+1)*(k+1+1)*((k+1)*wY)):=by ring
       _≤3*((k+1)*(k+1+1)*c0):=by
         exact Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left _ N4)
     omega
  have Pq:wY*AQ1*(AQ1+1)*(2*AQ1+1)/3=
    wY*(AQ1*(AQ1+1)*(2*AQ1+1)/3):=by
   rw[show wY*AQ1*(AQ1+1)*(2*AQ1+1)=wY*(AQ1*(AQ1+1)*(2*AQ1+1)) by ring]
   exact Nat.mul_div_assoc wY (LR AQ1)
  have hZ:((∑ b∈Finset.range (AQ1+1),2*b*(c0-b*wY):ℕ):ℤ)=
    ((AQ1*(AQ1+1)*c0-wY*AQ1*(AQ1+1)*(2*AQ1+1)/3:ℕ):ℤ):=by
   rw[Nat.cast_sum,EZx (AQ1+1) le_rfl,Nat.add_sub_cancel,Nat.cast_sub GWg,Pq]
   push_cast;ring
  exact_mod_cast hZ
 rw[O0,O2];rfl
theorem SeR (wY W s:ℕ) (hwY:0<wY):
  CLu wY W s=GA8 wY W s:=by
 unfold CLu ulV GA8
 rw[Finset.sum_biUnion]
 .apply Finset.sum_congr rfl;intro k _
  rw[Finset.sum_biUnion]
  .apply Finset.sum_congr rfl;intro r _
   by_cases hkr:k+r<=s
   .simp only[hkr,↓reduceIte]
    by_cases Bmh:k*(wY-1)+r*wY<=W
    .simp only[Bmh,↓reduceIte]
     rw[Finset.sum_biUnion]
     .trans ∑ b∈Finset.range ((W-(k*(wY-1)+r*wY))/(2*wY)+1),
        (2*b+r)*((W-(k*(wY-1)+r*wY)-2*b*wY)/2+1)
      .apply Finset.sum_congr rfl;intro b _
       rw[Finset.sum_image]
       .simp[Finset.sum_const,smul_eq_mul,mul_comm]
       .intro a1 _ a2 _ h;exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2
      .exact Re wY (W-(k*(wY-1)+r*wY)) r hwY
     .intro b1 _ b2 _ UA
      dsimp only[Function.onFun];rw[Finset.disjoint_left];intro x hx1 hx2
      simp only[Finset.mem_image] at hx1 hx2
      rcases hx1 with ⟨_,_,rfl⟩;rcases hx2 with ⟨_,_,h⟩
      exact UA (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1.symm
    .simp[Bmh]
   .simp[hkr]
  .intro r1 _ r2 _ UA
   dsimp only[Function.onFun];rw[Finset.disjoint_left];intro x hx1 hx2
   split_ifs at hx1<;>[skip;simp at hx1;simp at hx1]
   split_ifs at hx2<;>[skip;simp at hx2;simp at hx2]
   simp only[Finset.mem_biUnion,Finset.mem_image] at hx1 hx2
   rcases hx1 with ⟨_,_,_,_,rfl⟩;rcases hx2 with ⟨_,_,_,_,h⟩
   exact UA (Prod.mk.inj (Prod.mk.inj h).2).1.symm
 .intro k1 _ k2 _ UA
  dsimp only[Function.onFun];rw[Finset.disjoint_left];intro x hx1 hx2
  simp only[Finset.mem_biUnion] at hx1 hx2
  rcases hx1 with ⟨r1,_,hx1⟩;rcases hx2 with ⟨r2,_,hx2⟩
  split_ifs at hx1<;>[skip;simp at hx1;simp at hx1]
  split_ifs at hx2<;>[skip;simp at hx2;simp at hx2]
  simp only[Finset.mem_biUnion,Finset.mem_image] at hx1 hx2
  rcases hx1 with ⟨_,_,_,_,rfl⟩;rcases hx2 with ⟨_,_,_,_,h⟩
  exact UA (Prod.mk.inj h).1.symm
noncomputable def wYZ {F:Type*} [CommRing F] (dy:ℕ) (P:Wa (Polynomial F)):ℕ:=
 P.support.sup fun k=>
  (P.coeff k).support.sup fun j=>
   ((P.coeff k).coeff j).support.sup fun i=>
    (((P.coeff k).coeff j).coeff i).natDegree+dy*j
lemma CLt {F:Type*} [CommRing F] (dy D:ℕ) (P:Wa (Polynomial F)):
  wYZ dy P<=D↔
   ∀ k j i,((P.coeff k).coeff j).coeff i≠0 ->
    (((P.coeff k).coeff j).coeff i).natDegree+dy*j<=D:=by
 unfold wYZ
 simp only[Finset.sup_le_iff,mem_support_iff]
 constructor
 .intro h k j i hi
  have hj:(P.coeff k).coeff j≠0:=fun h0=>hi (by simp[h0])
  have hk:P.coeff k≠0:=fun h0=>hj (by simp[h0])
  exact h k hk j hj i hi
 .intro h k _ j _ i hi
  exact h k j i hi
lemma unG {F:Type*} [CommRing F] {dy D:ℕ} {P:Wa (Polynomial F)}
  (h:wYZ dy P<=D) (k j i:ℕ):
  (((P.coeff k).coeff j).coeff i).natDegree<=D:=by
 by_cases h0:((P.coeff k).coeff j).coeff i=0
 .simp[h0]
 .have:=(CLt dy D P).mp h k j i h0;omega
theorem EXu {F:Type*} [CommRing F] [IsDomain F] (dy:ℕ) {P Q:Wa (Polynomial F)}
  (hP:P≠0) (hQ:Q≠0):
  wYZ dy (P*Q)=wYZ dy P+wYZ dy Q:=by
 classical
 apply le_antisymm
 .rw[CLt]
  intro k j i UA
  rw[coeff_mul,um8,um8] at UA
  have GWY:((((P*Q).coeff k).coeff j).coeff i).natDegree+dy*j<=wYZ dy P+wYZ dy Q:=by
   rw[coeff_mul,um8,um8]
   have AQ2:(∑ x∈Finset.antidiagonal k,((P.coeff x.1*Q.coeff x.2).coeff j).coeff i).natDegree<=
     wYZ dy P+wYZ dy Q-dy*j:=by
    refine (natDegree_sum_le _ _).trans (Finset.sup_le fun x hx=>?_)
    dsimp only[Function.comp_apply]
    rw[coeff_mul,um8]
    refine (natDegree_sum_le _ _).trans (Finset.sup_le fun y hy=>?_)
    dsimp only[Function.comp_apply]
    rw[coeff_mul]
    refine (natDegree_sum_le _ _).trans (Finset.sup_le fun z hz=>?_)
    dsimp only[Function.comp_apply]
    by_cases BCl:((P.coeff x.1).coeff y.1).coeff z.1*((Q.coeff x.2).coeff y.2).coeff z.2=0
    .simp[BCl]
    .have hp1:=(CLt dy (wYZ dy P) P).mp le_rfl x.1 y.1 z.1 (left_ne_zero_of_mul BCl)
     have hq2:=(CLt dy (wYZ dy Q) Q).mp le_rfl x.2 y.2 z.2 (right_ne_zero_of_mul BCl)
     have hj:y.1+y.2=j:=Finset.mem_antidiagonal.mp hy
     have hmul:(((P.coeff x.1).coeff y.1).coeff z.1*((Q.coeff x.2).coeff y.2).coeff z.2).natDegree<=
       (((P.coeff x.1).coeff y.1).coeff z.1).natDegree+(((Q.coeff x.2).coeff y.2).coeff z.2).natDegree:=
      natDegree_mul_le
     have:dy*j=dy*y.1+dy*y.2:=by rw[<-hj];ring
     omega
   obtain ⟨x,_,hne1⟩:=Finset.exists_ne_zero_of_sum_ne_zero UA
   rw[coeff_mul,um8] at hne1
   obtain ⟨y,hy,EMy⟩:=Finset.exists_ne_zero_of_sum_ne_zero hne1
   rw[coeff_mul] at EMy
   obtain ⟨z,_,D7L⟩:=Finset.exists_ne_zero_of_sum_ne_zero EMy
   have hp1:=(CLt dy (wYZ dy P) P).mp le_rfl x.1 y.1 z.1 (left_ne_zero_of_mul D7L)
   have hq2:=(CLt dy (wYZ dy Q) Q).mp le_rfl x.2 y.2 z.2 (right_ne_zero_of_mul D7L)
   have hj:y.1+y.2=j:=Finset.mem_antidiagonal.mp hy
   have:dy*j=dy*y.1+dy*y.2:=by rw[<-hj];ring
   omega
  exact GWY
 ·
  let supp4 (R:Wa (Polynomial F)):Finset (ℕ × ℕ × ℕ × ℕ):=
   R.support.biUnion fun k=>
    (R.coeff k).support.biUnion fun j=>
     ((R.coeff k).coeff j).support.biUnion fun i=>
      (((R.coeff k).coeff j).coeff i).support.image fun t=>(k,j,i,t)
  have K2:∀ (R:Wa (Polynomial F)) (k j i t:ℕ),
    (k,j,i,t)∈supp4 R↔(((R.coeff k).coeff j).coeff i).coeff t≠0:=by
   intro R k j i t
   simp only[supp4,Finset.mem_biUnion,Finset.mem_image,mem_support_iff,Prod.mk.injEq]
   constructor
   .rintro ⟨k',_,j',_,i',_,t',ht',rfl,rfl,rfl,rfl⟩;exact ht'
   .intro ht
    have hi:((R.coeff k).coeff j).coeff i≠0:=fun h=>ht (by simp[h])
    have hj:(R.coeff k).coeff j≠0:=fun h=>hi (by simp[h])
    have hk:R.coeff k≠0:=fun h=>hj (by simp[h])
    exact ⟨k,hk,j,hj,i,hi,t,ht,rfl,rfl,rfl,rfl⟩
  have MT:∀ (R:Wa (Polynomial F)),R≠0->(supp4 R).Nonempty:=by
   intro R hR
   obtain ⟨k,hk⟩:=Polynomial.support_nonempty.mpr hR
   obtain ⟨j,hj⟩:=Polynomial.support_nonempty.mpr (mem_support_iff.mp hk)
   obtain ⟨i,hi⟩:=Polynomial.support_nonempty.mpr (mem_support_iff.mp hj)
   obtain ⟨t,ht⟩:=Polynomial.support_nonempty.mpr (mem_support_iff.mp hi)
   exact ⟨(k,j,i,t),(K2 R k j i t).mpr (mem_support_iff.mp ht)⟩
  let score (p:ℕ × ℕ × ℕ × ℕ):ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ:=
   toLex (p.2.2.2+dy*p.2.1,toLex (p.1,toLex (p.2.1,p.2.2.1)))
  obtain ⟨pM,hpM_mem,hpM_max⟩:=Finset.exists_max_image (supp4 P) score (MT P hP)
  obtain ⟨qM,hqM_mem,hqM_max⟩:=Finset.exists_max_image (supp4 Q) score (MT Q hQ)
  have I8i:wYZ dy P=pM.2.2.2+dy*pM.2.1:=by
   apply le_antisymm
   .rw[CLt];intro k j i hi
    have hlt:=leadingCoeff_ne_zero.mpr hi
    have hle:=hpM_max (k,j,i,(((P.coeff k).coeff j).coeff i).natDegree) ((K2 P _ _ _ _).mpr hlt)
    exact (Prod.Lex.le_iff.mp hle).elim le_of_lt (fun h=>h.1.le)
   .have Lx:=(K2 P _ _ _ _).mp hpM_mem
    have Lg:((P.coeff pM.1).coeff pM.2.1).coeff pM.2.2.1≠0:=fun h=>Lx (by simp[h])
    have B6h:=le_natDegree_of_ne_zero Lx
    have CfE:=(CLt dy (wYZ dy P) P).mp le_rfl pM.1 pM.2.1 pM.2.2.1 Lg
    exact (Nat.add_le_add_right B6h _).trans CfE
  have I8j:wYZ dy Q=qM.2.2.2+dy*qM.2.1:=by
   apply le_antisymm
   .rw[CLt];intro k j i hi
    have hlt:=leadingCoeff_ne_zero.mpr hi
    have hle:=hqM_max (k,j,i,(((Q.coeff k).coeff j).coeff i).natDegree) ((K2 Q _ _ _ _).mpr hlt)
    exact (Prod.Lex.le_iff.mp hle).elim le_of_lt (fun h=>h.1.le)
   .have M5:=(K2 Q _ _ _ _).mp hqM_mem
    have Lg:((Q.coeff qM.1).coeff qM.2.1).coeff qM.2.2.1≠0:=fun h=>M5 (by simp[h])
    have B6h:=le_natDegree_of_ne_zero M5
    have CfE:=(CLt dy (wYZ dy Q) Q).mp le_rfl qM.1 qM.2.1 qM.2.2.1 Lg
    exact (Nat.add_le_add_right B6h _).trans CfE
  have DQY:∀ k1 k2 j1 j2 i1 i2 t1 t2,
    k1+k2=pM.1+qM.1->j1+j2=pM.2.1+qM.2.1 ->
    i1+i2=pM.2.2.1+qM.2.2.1->t1+t2=pM.2.2.2+qM.2.2.2 ->
    (((P.coeff k1).coeff j1).coeff i1).coeff t1*(((Q.coeff k2).coeff j2).coeff i2).coeff t2≠0 ->
    (k1,j1,i1,t1)=pM/\(k2,j2,i2,t2)=qM:=by
   intro k1 k2 j1 j2 i1 i2 t1 t2 hk hj hi ht BCl
   have Gp0:=hpM_max (k1,j1,i1,t1) ((K2 P _ _ _ _).mpr (left_ne_zero_of_mul BCl))
   have Gp1:=hqM_max (k2,j2,i2,t2) ((K2 Q _ _ _ _).mpr (right_ne_zero_of_mul BCl))
   have hw1:t1+dy*j1<=pM.2.2.2+dy*pM.2.1:=
    (Prod.Lex.le_iff.mp Gp0).elim le_of_lt (fun h=>h.1.le)
   have hw2:t2+dy*j2<=qM.2.2.2+dy*qM.2.1:=
    (Prod.Lex.le_iff.mp Gp1).elim le_of_lt (fun h=>h.1.le)
   have I8g:(t1+dy*j1)+(t2+dy*j2)=(pM.2.2.2+dy*pM.2.1)+(qM.2.2.2+dy*qM.2.1):=by
    have:(t1+t2)+dy*(j1+j2)=(pM.2.2.2+qM.2.2.2)+dy*(pM.2.1+qM.2.1):=by rw[ht,hj]
    linarith
   have Iuo:t1+dy*j1=pM.2.2.2+dy*pM.2.1:=by omega
   have Iup:t2+dy*j2=qM.2.2.2+dy*qM.2.1:=by omega
   have GcQ:toLex (k1,toLex (j1,i1))<=toLex (pM.1,toLex (pM.2.1,pM.2.2.1)):=by
    rcases Prod.Lex.le_iff.mp Gp0 with hlt | ⟨_,h2⟩
    .exfalso;dsimp[score] at hlt;omega
    .exact h2
   have GcR:toLex (k2,toLex (j2,i2))<=toLex (qM.1,toLex (qM.2.1,qM.2.2.1)):=by
    rcases Prod.Lex.le_iff.mp Gp1 with hlt | ⟨_,h2⟩
    .exfalso;dsimp[score] at hlt;omega
    .exact h2
   have O9U:k1<=pM.1:=(Prod.Lex.le_iff.mp GcQ).elim le_of_lt (fun h=>h.1.le)
   have O9V:k2<=qM.1:=(Prod.Lex.le_iff.mp GcR).elim le_of_lt (fun h=>h.1.le)
   have Hei:k1=pM.1:=by omega
   have Hej:k2=qM.1:=by omega
   have MM:toLex (j1,i1)<=toLex (pM.2.1,pM.2.2.1):=by
    rcases Prod.Lex.le_iff.mp GcQ with hlt | ⟨_,h2⟩
    .exfalso;simp at hlt;omega
    .exact h2
   have MN:toLex (j2,i2)<=toLex (qM.2.1,qM.2.2.1):=by
    rcases Prod.Lex.le_iff.mp GcR with hlt | ⟨_,h2⟩
    .exfalso;simp at hlt;omega
    .exact h2
   have O9S:j1<=pM.2.1:=(Prod.Lex.le_iff.mp MM).elim le_of_lt (fun h=>h.1.le)
   have O9T:j2<=qM.2.1:=(Prod.Lex.le_iff.mp MN).elim le_of_lt (fun h=>h.1.le)
   have GcM:j1=pM.2.1:=by omega
   have GcN:j2=qM.2.1:=by omega
   have SF:i1<=pM.2.2.1:=by
    rcases Prod.Lex.le_iff.mp MM with hlt | ⟨_,h2⟩
    .exfalso;simp at hlt;omega
    .exact h2
   have SS:i2<=qM.2.2.1:=by
    rcases Prod.Lex.le_iff.mp MN with hlt | ⟨_,h2⟩
    .exfalso;simp at hlt;omega
    .exact h2
   have IuL:i1=pM.2.2.1:=by omega
   have IuM:i2=qM.2.2.1:=by omega
   have Q4:t1=pM.2.2.2:=by rw[GcM] at Iuo;omega
   have Q6:t2=qM.2.2.2:=by rw[GcN] at Iup;omega
   exact ⟨Prod.ext Hei (Prod.ext GcM (Prod.ext IuL Q4)),
    Prod.ext Hej (Prod.ext GcN (Prod.ext IuM Q6))⟩
  have HTc:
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
      .exact mul_ne_zero ((K2 P _ _ _ _).mp hpM_mem) ((K2 Q _ _ _ _).mp hqM_mem)
      .intro w hw UA
       by_contra hnz
       have:=DQY pM.1 qM.1 pM.2.1 qM.2.1 pM.2.2.1 qM.2.2.1 w.1 w.2
        rfl rfl rfl (Finset.mem_antidiagonal.mp hw) hnz
       exact UA (Prod.ext (congrArg (fun t=>t.2.2.2) this.1) (congrArg (fun t=>t.2.2.2) this.2))
      .intro hnot;simp at hnot
     .intro x hx UA
      rw[coeff_mul];apply Finset.sum_eq_zero;intro w hw
      by_contra hnz
      have:=DQY pM.1 qM.1 pM.2.1 qM.2.1 x.1 x.2 w.1 w.2
       rfl rfl (Finset.mem_antidiagonal.mp hx) (Finset.mem_antidiagonal.mp hw) hnz
      exact UA (Prod.ext (congrArg (fun t=>t.2.2.1) this.1) (congrArg (fun t=>t.2.2.1) this.2))
     .intro hnot;simp at hnot
    .intro y hy UA
     rw[coeff_mul,um8];apply Finset.sum_eq_zero;intro x hx
     rw[coeff_mul];apply Finset.sum_eq_zero;intro w hw
     by_contra hnz
     have:=DQY pM.1 qM.1 y.1 y.2 x.1 x.2 w.1 w.2
      rfl (Finset.mem_antidiagonal.mp hy) (Finset.mem_antidiagonal.mp hx) (Finset.mem_antidiagonal.mp hw) hnz
     exact UA (Prod.ext (congrArg (fun t=>t.2.1) this.1) (congrArg (fun t=>t.2.1) this.2))
    .intro hnot;simp at hnot
   .intro z hz UA
    rw[coeff_mul,um8,um8];apply Finset.sum_eq_zero;intro y hy
    rw[coeff_mul,um8];apply Finset.sum_eq_zero;intro x hx
    rw[coeff_mul];apply Finset.sum_eq_zero;intro w hw
    by_contra hnz
    have:=DQY z.1 z.2 y.1 y.2 x.1 x.2 w.1 w.2
     (Finset.mem_antidiagonal.mp hz) (Finset.mem_antidiagonal.mp hy)
     (Finset.mem_antidiagonal.mp hx) (Finset.mem_antidiagonal.mp hw) hnz
    exact UA (Prod.ext (congrArg (fun t=>t.1) this.1) (congrArg (fun t=>t.1) this.2))
   .intro hnot;simp at hnot
  have Pn:(((P*Q).coeff (pM.1+qM.1)).coeff (pM.2.1+qM.2.1)).coeff (pM.2.2.1+qM.2.2.1)≠0:=
   fun h0=>HTc (by simp[h0])
  have Rt:pM.2.2.2+qM.2.2.2<=
    ((((P*Q).coeff (pM.1+qM.1)).coeff (pM.2.1+qM.2.1)).coeff (pM.2.2.1+qM.2.2.1)).natDegree:=
   le_natDegree_of_ne_zero HTc
  have hlb:=(CLt dy (wYZ dy (P*Q)) (P*Q)).mp le_rfl
   (pM.1+qM.1) (pM.2.1+qM.2.1) (pM.2.2.1+qM.2.2.1) Pn
  rw[I8i,I8j]
  have:dy*(pM.2.1+qM.2.1)=dy*pM.2.1+dy*qM.2.1:=by ring
  omega
theorem Rfm {F:Type*} [CommRing F] [IsDomain F] {AXI:ℕ}
  {Q H:Wa (Polynomial F)}
  (hsq:Q.map (Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.compRingHom (X^2))))=H^2)
  (hw:wYZ 1 Q<=AXI):
  wYZ 2 H<=AXI:=by
 by_cases hH:H=0
 .subst hH;simp[wYZ]
 .have h2H:wYZ 2 (H^2)=2*wYZ 2 H:=by
   rw[sq,EXu 2 hH hH];omega
  have Si:wYZ 2 (Q.map (Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.compRingHom (X^2)))))<=2*AXI:=by
   rw[CLt]
   intro k j i hnz
   simp only[coe_mapRingHom,coeff_map,coe_compRingHom] at hnz ⊢
   have Q0:((Q.coeff k).coeff j).coeff i≠0:=by
    intro h0;exact hnz (by rw[h0,zero_comp])
   have h1:=(CLt 1 AXI Q).mp hw k j i Q0
   have hcomp:(((Q.coeff k).coeff j).coeff i |>.comp (X^2)).natDegree<=
     2*(((Q.coeff k).coeff j).coeff i).natDegree:=
    natDegree_comp_le.trans ((Nat.mul_le_mul_left _ (natDegree_X_pow_le 2)).trans (by omega))
   omega
  rw[hsq,h2H] at Si
  omega
lemma ICm {F:Type*} [Field F] {wY W s m dy:ℕ} (hwY:1<=wY)
  (x0:F) (y0:Polynomial F) (hy0:y0.natDegree<=dy)
  (e:UK wY W s) (idx:AAY m s):
  (ugP m s (C x0) y0 e.1 idx).natDegree<=dy*(2*e.1.2.2.1+e.1.2.1):=by
 rcases e with ⟨⟨k,r,b,a⟩,he⟩
 have AEr:=(uew wY W s (by omega) k r b a).mp he
 unfold ugP
 refine (natDegree_sum_le _ _).trans (Finset.sup_le fun a' _=>?_)
 refine (natDegree_sum_le _ _).trans (Finset.sup_le fun b' hb'=>?_)
 have NL:b'<=b:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hb')
 have hC1:(((Nat.choose a a':Polynomial F)*(C x0^2)^(a-a'))).natDegree=0:=by
  have:(Nat.choose a a':Polynomial F)*(C x0^2)^(a-a')=
    C ((Nat.choose a a':F)*(x0^2)^(a-a')):=by simp
  rw[this,natDegree_C]
 have hY:((Nat.choose b b':Polynomial F)*(y0^2)^(b-b')).natDegree<=2*dy*(b-b'):=by
  calc
   _≤(Nat.choose b b':Polynomial F).natDegree+((y0^2)^(b-b')).natDegree:=
      natDegree_mul_le
   _≤0+(b-b')*(y0^2).natDegree:=by
      rw[natDegree_natCast];exact Nat.add_le_add_left natDegree_pow_le 0
   _≤(b-b')*(2*dy):=by
      rw[zero_add];exact Nat.mul_le_mul_left _ (natDegree_pow_le.trans (by omega))
   _=2*dy*(b-b'):=by ring
 have LL:(if r=0 then
    ((ufB m s 0 k a' b' idx:ℕ):Polynomial F)
    else
    y0*((ufB m s 0 k a' b' idx:ℕ):Polynomial F)+
    C x0*((ufB m s 0 (k+1) a' b' idx:ℕ):Polynomial F)+
    ((ufB m s 1 k a' b' idx:ℕ):Polynomial F)).natDegree<=dy*r:=by
  split_ifs with hr0
  .simp[natDegree_natCast]
  .have hr1:r=1:=by omega
   subst hr1;rw[mul_one]
   refine (natDegree_add_le _ _).trans (max_le ?_ (by simp[natDegree_natCast]))
   refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
   .exact natDegree_mul_le.trans (by simp[natDegree_natCast,hy0])
   .exact natDegree_mul_le.trans (by simp[natDegree_C,natDegree_natCast])
 calc
  _≤((Nat.choose a a':Polynomial F)*(C x0^2)^(a-a')*
      ((Nat.choose b b':Polynomial F)*(y0^2)^(b-b'))).natDegree+dy*r:=
     natDegree_mul_le.trans (Nat.add_le_add_left LL _)
  _≤(0+2*dy*(b-b'))+dy*r:=
     Nat.add_le_add_right (natDegree_mul_le.trans (by rw[hC1];exact Nat.add_le_add_left hY 0)) _
  _<=dy*(2*b+r):=by have:b-b'<=b:=Nat.sub_le b b';nlinarith
lemma F9W {F:Type*} [CommRing F] [CharP F 2] {wY W s dy D:ℕ} (hwY:0<wY)
  (c:UK wY W s->Polynomial F)
  (hw:wYZ dy (∑ e:UK wY W s,cC (c e)*ucS e.1)<=D):
  ∀ e:UK wY W s,c e≠0->(c e).natDegree+dy*(2*e.1.2.2.1+e.1.2.1)<=D:=by
 intro ⟨⟨k,r,b,a⟩,he⟩ UA
 have hr:=((uew wY W s hwY k r b a).mp he).1
 rcases (show r=0\/r=1 by omega) with rfl | rfl
 .have A2R:(((∑ e:UK wY W s,cC (c e)*ucS e.1).coeff k).coeff (2*b)).coeff (2*a)=
    c ⟨(k,0,b,a),he⟩:=by
   rw[uha hwY];simp[he]
  have hle:=(CLt dy D _).mp hw k (2*b) (2*a) (A2R.symm ▸ UA)
  rw[A2R] at hle;simpa using hle
 .have A2R:(((∑ e:UK wY W s,cC (c e)*ucS e.1).coeff k).coeff (2*b+1)).coeff (2*a)=
    c ⟨(k,1,b,a),he⟩:=by
   rw[uha hwY]
   have h1:(2*b+1) % 2=1:=by omega
   have h2:(2*a) % 2=0:=by omega
   have h3:(2*b+1)/2=b:=by omega
   have h4:(2*a)/2=a:=by omega
   simp[h1,h2,h3,h4,he]
  have hle:=(CLt dy D _).mp hw k (2*b+1) (2*a) (A2R.symm ▸ UA)
  rw[A2R] at hle;simpa using hle
lemma Jpb {F:Type*} [Field F] {wY Mg d m s dy AXI:ℕ} (hwY:1<=wY)
  (x0:F) (y0:Polynomial F) (hy0:y0.natDegree<=dy)
  (WZ:UK wY Mg d->Polynomial F)
  (Nt:∀ e1,WZ e1≠0->(WZ e1).natDegree+dy*(2*e1.1.2.2.1+e1.1.2.1)<=AXI)
  (e2:ℕ × ℕ × ℕ × ℕ) (idx:AAY m s):
  (uhA (C x0) y0 WZ e2 idx).natDegree<=AXI:=by
 unfold uhA
 refine (natDegree_sum_le _ _).trans (Finset.sup_le fun e1 _=>?_)
 by_cases h0:WZ e1=0
 .simp[h0]
 .rcases e1 with ⟨⟨k1,r1,b1,a1⟩,he1⟩
  have AEr:=(uew wY Mg d (by omega) k1 r1 b1 a1).mp he1
  have Md:=Nt ⟨(k1,r1,b1,a1),he1⟩ h0
  dsimp only at Md
  refine natDegree_mul_le.trans ((Nat.add_le_add_left ?_ _).trans Md)
  refine (natDegree_sum_le _ _).trans (Finset.sup_le fun a' _=>?_)
  refine (natDegree_sum_le _ _).trans (Finset.sup_le fun b' hb'=>?_)
  have NL:b'<=b1:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hb')
  have hC1:(((Nat.choose a1 a':Polynomial F)*(C x0^2)^(a1-a'))).natDegree=0:=by
   have:(Nat.choose a1 a':Polynomial F)*(C x0^2)^(a1-a')=
     C ((Nat.choose a1 a':F)*(x0^2)^(a1-a')):=by simp
   rw[this,natDegree_C]
  have hY:((Nat.choose b1 b':Polynomial F)*(y0^2)^(b1-b')).natDegree<=2*dy*(b1-b'):=by
   calc
    _<=(Nat.choose b1 b':Polynomial F).natDegree+((y0^2)^(b1-b')).natDegree:=natDegree_mul_le
    _<=0+(b1-b')*(y0^2).natDegree:=by rw[natDegree_natCast];exact Nat.add_le_add_left natDegree_pow_le 0
    _<=(b1-b')*(2*dy):=by rw[zero_add];exact Nat.mul_le_mul_left _ (natDegree_pow_le.trans (by omega))
    _=2*dy*(b1-b'):=by ring
  have LL:(if r1=0 then
     ((ufB m s e2.1 (k1+e2.2.1) (a'+e2.2.2.1) (b'+e2.2.2.2) idx:ℕ):Polynomial F)
     else
     y0*((ufB m s e2.1 (k1+e2.2.1) (a'+e2.2.2.1) (b'+e2.2.2.2) idx:ℕ):Polynomial F)+
     C x0*((ufB m s e2.1 (k1+1+e2.2.1) (a'+e2.2.2.1) (b'+e2.2.2.2) idx:ℕ):Polynomial F)+
     ((ufB m s (e2.1+1) (k1+e2.2.1) (a'+e2.2.2.1) (b'+e2.2.2.2) idx:ℕ):Polynomial F)).natDegree
     <=dy*r1:=by
   split_ifs with hr0
   .simp[natDegree_natCast]
   .have hr1:r1=1:=by omega
    subst hr1;rw[mul_one]
    refine (natDegree_add_le _ _).trans (max_le ?_ (by simp[natDegree_natCast]))
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    .exact natDegree_mul_le.trans (by simp[natDegree_natCast,hy0])
    .exact natDegree_mul_le.trans (by simp[natDegree_C,natDegree_natCast])
  calc
   _≤((Nat.choose a1 a':Polynomial F)*(C x0^2)^(a1-a')*
       ((Nat.choose b1 b':Polynomial F)*(y0^2)^(b1-b'))).natDegree+dy*r1:=
      natDegree_mul_le.trans (Nat.add_le_add_left LL _)
   _≤(0+2*dy*(b1-b'))+dy*r1:=
      Nat.add_le_add_right (natDegree_mul_le.trans (by rw[hC1];exact Nat.add_le_add_left hY 0)) _
   _<=dy*(2*b1+r1):=by have:b1-b'<=b1:=Nat.sub_le b1 b';nlinarith
lemma u9H {F:Type*} [CommRing F] [CharP F 2] {wY W s dy D:ℕ} (hwY:0<wY)
  (c:UK wY W s->Polynomial F)
  (hc:∀ e:UK wY W s,c e≠0->(c e).natDegree+dy*(2*e.1.2.2.1+e.1.2.1)<=D):
  wYZ dy (∑ e:UK wY W s,cC (c e)*ucS e.1)<=D:=by
 rw[CLt]
 intro k j i hnz
 rw[uha hwY] at hnz ⊢
 by_cases h00:j % 2=0/\i % 2=0
 .simp only[h00,and_self,↓reduceIte] at hnz ⊢
  split_ifs at hnz ⊢ with hm1
  .have hle:=hc ⟨(k,0,j/2,i/2),hm1⟩ hnz
   dsimp only at hle
   have hj:2*(j/2)+0=j:=by omega
   rw[hj] at hle;exact hle
  .exact absurd rfl hnz
 .simp only[h00,↓reduceIte] at hnz ⊢
  by_cases TD:j % 2=1/\i % 2=0
  .simp only[TD,and_self,↓reduceIte] at hnz ⊢
   split_ifs at hnz ⊢ with hm2
   .have hle:=hc ⟨(k,1,j/2,i/2),hm2⟩ hnz
    dsimp only at hle
    have hj:2*(j/2)+1=j:=by omega
    rw[hj] at hle;exact hle
   .exact absurd rfl hnz
  .simp only[TD,↓reduceIte] at hnz ⊢
   by_cases h01:j % 2=0/\i % 2=1/\0<k
   .simp only[h01,and_self,↓reduceIte] at hnz ⊢
    split_ifs at hnz ⊢ with hm3
    .have hle:=hc ⟨(k-1,1,j/2,i/2),hm3⟩ hnz
     dsimp only at hle
     have hj:j<=2*(j/2)+1:=by omega
     nlinarith
    .exact absurd rfl hnz
   .simp only[h01,↓reduceIte] at hnz;exact absurd rfl hnz
theorem SCR {F ι:Type*} [Field F] [CharP F 2] [Fintype ι]
  (x:ι->F) (y:ι->Polynomial F) {dy wY W0 s0 m0 AXI:ℕ}
  (hwY:1<=wY) (hy:∀ i,(y i).natDegree<=dy)
  (DFf:dy*(W0/wY)<=AXI)
  (D0T:Fintype.card ι*Qc m0 s0*(AXI+1)+dy*CLu wY W0 s0<
   udw wY W0 s0*(AXI+1)):
  ∃ (Q:Wa (Polynomial F)) (WZ:UK wY W0 s0->Polynomial F),
   Q=∑ e:UK wY W0 s0,cC (WZ e)*ucS e.1/\
   Q≠0/\ADM Q=0/\Q.natDegree<=s0/\AAE wY Q<=W0/\
   wYZ dy Q<=AXI/\
   (∀ e:UK wY W0 s0,(WZ e).natDegree+dy*(2*e.1.2.2.1+e.1.2.1)<=AXI)/\
   ∀ i:ι,AHM (∑ e:UK wY W0 s0,YS (WZ e)*udF (C (x i)) (y i) e.1) m0:=by
 classical
 let Kw (e:UK wY W0 s0):ℕ:=AXI+1-dy*(2*e.1.2.2.1+e.1.2.1)
 have D1x:∀ e:UK wY W0 s0,dy*(2*e.1.2.2.1+e.1.2.1)<=AXI:=by
  intro ⟨⟨k,r,b,a⟩,he⟩
  have AEr:=(uew wY W0 s0 (by omega) k r b a).mp he
  have h1:(2*b+r)*wY<=W0:=by nlinarith only[AEr.2.2]
  have h2:2*b+r<=W0/wY:=(Nat.le_div_iff_mul_le (by omega:0<wY)).mpr h1
  exact (Nat.mul_le_mul_left dy h2).trans DFf
 let I:=Σ e:UK wY W0 s0,Fin (Kw e)
 let J:=ι × AAY m0 s0 × Fin (AXI+1)
 let cPoly (v:I->F) (e:UK wY W0 s0):Polynomial F:=
  ∑ t:Fin (Kw e),C (v ⟨e,t⟩)*X^t.val
 let L:(I->F)→ₗ[F] (J->F):=
  {toFun:=fun v j=>
    let (i,idx,t):=j
    (∑ e:UK wY W0 s0,cPoly v e*ugP m0 s0 (C (x i)) (y i) e.1 idx).coeff t.val
   map_add':=by
    intro v1 v2;funext ⟨i,idx,t⟩
    have hc:∀ e,cPoly (v1+v2) e=cPoly v1 e+cPoly v2 e:=fun e=>by
     dsimp[cPoly];simp[add_mul,Finset.sum_add_distrib]
    simp only[hc,add_mul,Finset.sum_add_distrib,coeff_add,udi,Pi.add_apply]
   map_smul':=by
    intro a v;funext ⟨i,idx,t⟩
    have hc:∀ e,cPoly (a • v) e=C a*cPoly v e:=fun e=>by
     dsimp[cPoly];simp[Finset.mul_sum,mul_assoc]
    simp only[hc,mul_assoc,<-Finset.mul_sum,udi,coeff_C_mul,Pi.smul_apply,
     smul_eq_mul,RingHom.id_apply]}
 have AeP:Fintype.card J<Fintype.card I:=by
  have SE:Fintype.card I+dy*CLu wY W0 s0=udw wY W0 s0*(AXI+1):=by
   simp only[I,Fintype.card_sigma,Fintype.card_fin]
   have Il3:dy*CLu wY W0 s0=∑ e:UK wY W0 s0,dy*(2*e.1.2.2.1+e.1.2.1):=by
    unfold CLu;rw[Finset.mul_sum,<-Finset.sum_coe_sort]
   rw[Il3,<-Finset.sum_add_distrib]
   trans ∑ _e:UK wY W0 s0,(AXI+1)
   .apply Finset.sum_congr rfl;intro e _
    have hle:=D1x e
    dsimp[Kw];omega
   .rw[Finset.sum_const,Finset.card_univ,smul_eq_mul,u3u wY W0 s0 (by omega)]
  simp only[J,Fintype.card_prod,Fintype.card_fin,u3v m0 s0,<-mul_assoc]
  omega
 obtain ⟨v,hv_ne,hLv⟩:=F9j L AeP
 let Q:Wa (Polynomial F):=∑ e:UK wY W0 s0,cC (cPoly v e)*ucS e.1
 have FRi:Q≠0:=by
  intro PD;apply hv_ne;funext ⟨e,t⟩
  have hc0:cPoly v e=0:=by
   rcases e with ⟨⟨k,r,b,a⟩,he⟩
   have hr:=((uew wY W0 s0 (by omega) k r b a).mp he).1
   rcases (show r=0\/r=1 by omega) with rfl | rfl
   .have h:=congrArg (fun P:Wa (Polynomial F)=>((P.coeff k).coeff (2*b)).coeff (2*a)) PD
    dsimp only[Q] at h;rw[uha (by omega),coeff_zero,coeff_zero,coeff_zero] at h
    simpa [he] using h
   .have h:=congrArg (fun P:Wa (Polynomial F)=>((P.coeff k).coeff (2*b+1)).coeff (2*a)) PD
    dsimp only[Q] at h;rw[uha (by omega),coeff_zero,coeff_zero,coeff_zero] at h
    have h1:(2*b+1) % 2=1:=by omega
    have h2:(2*a) % 2=0:=by omega
    have h3:(2*b+1)/2=b:=by omega
    have h4:(2*a)/2=a:=by omega
    simpa [h1,h2,h3,h4,he] using h
  have ht:=congrArg (fun p:Polynomial F=>p.coeff t.val) hc0
  dsimp only[cPoly] at ht;rw[udi,coeff_zero,Finset.sum_eq_single t] at ht
  .simpa [coeff_C_mul,coeff_X_pow] using ht
  .intro t' _ UA;have:t'.val≠t.val:=fun h=>UA (Fin.ext h)
   simp[coeff_C_mul,coeff_X_pow,this.symm]
  .intro h;exact absurd (Finset.mem_univ _) h
 have K6:ADM Q=0/\Q.natDegree<=s0/\AAE wY Q<=W0:=by
  refine (upr hwY Q).mpr ⟨cPoly v,rfl,?_⟩
  intro c' hc';funext ⟨⟨k,r,b,a⟩,he⟩
  have hr:=((uew wY W0 s0 (by omega) k r b a).mp he).1
  rcases (show r=0\/r=1 by omega) with rfl | rfl
  .have h:=congrArg (fun P:Wa (Polynomial F)=>((P.coeff k).coeff (2*b)).coeff (2*a)) hc'
   dsimp only[Q] at h;rw[uha (by omega),uha (by omega)] at h
   simpa [he] using h.symm
  .have h:=congrArg (fun P:Wa (Polynomial F)=>((P.coeff k).coeff (2*b+1)).coeff (2*a)) hc'
   dsimp only[Q] at h;rw[uha (by omega),uha (by omega)] at h
   have h1:(2*b+1) % 2=1:=by omega
   have h2:(2*a) % 2=0:=by omega
   have h3:(2*b+1)/2=b:=by omega
   have h4:(2*a)/2=a:=by omega
   simpa [h1,h2,h3,h4,he] using h.symm
 have L9:∀ e:UK wY W0 s0,(cPoly v e).natDegree+dy*(2*e.1.2.2.1+e.1.2.1)<=AXI:=by
  intro e
  have hle:=D1x e
  have AOH:(cPoly v e).natDegree<=AXI-dy*(2*e.1.2.2.1+e.1.2.1):=by
   refine (natDegree_sum_le _ _).trans (Finset.sup_le fun t _=>?_)
   have ht:=t.isLt;dsimp[Kw] at ht
   exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  omega
 have hwQ:wYZ dy Q<=AXI:=u9H (by omega) (cPoly v) (fun e _=>L9 e)
 refine ⟨Q,cPoly v,rfl,FRi,K6.1,K6.2.1,K6.2.2,hwQ,L9,?_⟩
 intro i
 have C9g:∀ idx:AAY m0 s0,
   (∑ e:UK wY W0 s0,cPoly v e*ugP m0 s0 (C (x i)) (y i) e.1 idx)=0:=by
  intro idx
  have AOH:(∑ e:UK wY W0 s0,cPoly v e*ugP m0 s0 (C (x i)) (y i) e.1 idx).natDegree<=AXI:=by
   refine (natDegree_sum_le _ _).trans (Finset.sup_le fun e _=>natDegree_mul_le.trans ?_)
   have h1:=L9 e
   have h2:=ICm hwY (x i) (y i) (hy i) e idx
   omega
  ext t;rw[coeff_zero]
  by_cases ht:t<AXI+1
  .exact congrFun hLv (i,idx,⟨t,ht⟩)
  .exact coeff_eq_zero_of_natDegree_lt (by omega)
 have hEq:(∑ e:UK wY W0 s0,YS (cPoly v e)*udF (C (x i)) (y i) e.1)=
   ∑ e:UK wY W0 s0,YS (cPoly v e)*
    (udF (C (x i)) (y i) e.1 -
     ∑ idx:AAY m0 s0,YS (ugP m0 s0 (C (x i)) (y i) e.1 idx)*udE idx.1):=by
  have hzero:(∑ e:UK wY W0 s0,YS (cPoly v e)*
    ∑ idx:AAY m0 s0,YS (ugP m0 s0 (C (x i)) (y i) e.1 idx)*udE idx.1)=0:=by
   simp_rw[Finset.mul_sum];rw[Finset.sum_comm]
   apply Finset.sum_eq_zero;intro idx _
   have ACa:(∑ e:UK wY W0 s0,YS (cPoly v e)*
      (YS (ugP m0 s0 (C (x i)) (y i) e.1 idx)*udE idx.1))=
     YS (∑ e:UK wY W0 s0,cPoly v e*ugP m0 s0 (C (x i)) (y i) e.1 idx)*
      udE idx.1:=by
    rw[show YS (∑ e:UK wY W0 s0,cPoly v e*ugP m0 s0 (C (x i)) (y i) e.1 idx)=
       ∑ e:UK wY W0 s0,YS (cPoly v e*ugP m0 s0 (C (x i)) (y i) e.1 idx)
       from by unfold YS;simp[map_sum],Finset.sum_mul]
    apply Finset.sum_congr rfl;intro e _;unfold YS;simp[map_mul,mul_assoc]
   rw[ACa,C9g idx];simp[YS]
  rw[<-sub_zero (G:=AHu (Polynomial F)) (∑ e:UK wY W0 s0,_),<-hzero,
   <-Finset.sum_sub_distrib (G:=AHu (Polynomial F))]
  apply Finset.sum_congr rfl;intro e _
  have hms:∀ a b c:AHu (Polynomial F),a*(b-c)=a*b-a*c:=fun a b c=>
   eq_sub_of_add_eq (G:=AHu (Polynomial F)) (by rw[<-mul_add,sub_add_cancel (G:=AHu (Polynomial F))])
  exact (hms _ _ _).symm
 rw[hEq];apply upx;intro e _
 have AEr:=(uew wY W0 s0 (by omega) e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
 simpa using ulc (unY _)
  (u1I m0 s0 (C (x i)) (y i) e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2 AEr.1 AEr.2.1)
private lemma L7 {F:Type*} [Field F] [CharP F 2] {wY W s:ℕ}
  (x0:F) (y0:Polynomial F) (z:F) (P:Polynomial F) (c:UK wY W s->Polynomial F):
  Boz x0 (y0.eval z) P (Axa (∑ e:UK wY W s,YS (c e)*udF (C x0) y0 e.1) z)=
  ABm (ZG (∑ e:UK wY W s,cC (c e)*ucS e.1) z) P:=by
 rw[show Axa (∑ e:UK wY W s,YS (c e)*udF (C x0) y0 e.1) z=
    ∑ e:UK wY W s,Axa (YS (c e)*udF (C x0) y0 e.1) z
    from by unfold Axa;rw[Polynomial.map_sum],
   show ZG (∑ e:UK wY W s,cC (c e)*ucS e.1) z=
    ∑ e:UK wY W s,ZG (cC (c e)*ucS e.1) z
    from by unfold ZG;rw[Polynomial.map_sum],
   map_sum,u4J]
 apply Finset.sum_congr rfl;intro e _
 rw[usr,uwo,uya,map_mul,uwm,u4K,
  show ZG (cC (c e)*ucS e.1) z=ZG (cC (c e)) z*ZG (ucS e.1) z
   from by unfold ZG;rw[Polynomial.map_mul],
  utc,utd,upN,u4I]
private lemma Lq {F:Type*} [Field F] [CharP F 2] {wY W s:ℕ} (hwY:1<=wY)
  (c:UK wY W s->Polynomial F) (z:F):
  AAE wY (ZG (∑ e:UK wY W s,cC (c e)*ucS e.1) z)<=W:=by
 have AEr:ZG (∑ e:UK wY W s,cC (c e)*ucS e.1) z=
   ∑ e:UK wY W s,cC ((c e).eval z)*ucS e.1:=by
  unfold ZG;simp only[Polynomial.map_sum,Polynomial.map_mul]
  apply Finset.sum_congr rfl;intro e _
  change ZG (cC (c e)) z*ZG (ucS e.1) z=_
  rw[utc,utd]
 rw[AEr];exact (K9 hwY _).2.2
private lemma Ls {F:Type*} [Field F] [CharP F 2] {wY W s:ℕ} {P:Wa (Polynomial F)}
  (h:ADM P=0/\P.natDegree<=s/\AAE wY P<=W):
  let AV2:Wa (Polynomial F)→+*Wa (RatFunc F):=
   Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap (Polynomial F) (RatFunc F))))
  ADM (AV2 P)=0/\(AV2 P).natDegree<=s/\AAE wY (AV2 P)<=W:=by
 intro AV2
 let alg:Polynomial F→+*RatFunc F:=algebraMap (Polynomial F) (RatFunc F)
 refine ⟨?_,?_,?_⟩
 .refine Polynomial.ext fun k'=>Polynomial.ext fun j'=>Polynomial.ext fun i'=>?_
  have h0:=congrArg (fun Q:Wa (Polynomial F)=>((Q.coeff k').coeff j').coeff i') h.1
  rw[uhv,coeff_add,coeff_add,ATa,coeff_derivative] at h0 ⊢
  simp only[AV2,coe_mapRingHom,coeff_map,coeff_zero] at h0 ⊢
  cases k' with
  | zero=>simpa [alg] using congrArg alg h0
  | succ k''=>
    simp only[Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,coeff_derivative,
     coe_mapRingHom,coeff_map] at h0 ⊢
    rw[show ((j':Polynomial (Polynomial F))+1)=(C ((j':Polynomial F)+1):Polynomial (Polynomial F)) by simp,coeff_mul_C] at h0
    rw[show ((j':Polynomial (RatFunc F))+1)=(C ((j':RatFunc F)+1):Polynomial (RatFunc F)) by simp,coeff_mul_C]
    have:=congrArg alg h0;simpa [alg] using this
 .rw[natDegree_le_iff_coeff_eq_zero];intro k' hk'
  simp only[AV2,coe_mapRingHom,coeff_map,coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h.2.1 hk'),map_zero]
 .rw[ug4];intro k' j' i' hnz
  simp only[AV2,coe_mapRingHom,coeff_map] at hnz
  have CZO:((P.coeff k').coeff j').coeff i'≠0:=fun h0=>hnz (by rw[h0,map_zero])
  exact (ug4 wY W P).mp h.2.2 k' j' i' CZO
theorem Mxj {F ι:Type*} [Field F] [CharP F 2] [DecidableEq ι]
  (x:ι ↪ F) (y:ι->Polynomial F) {wY W0 s0 m0 A:ℕ}
  (hwY:1<=wY) (hW0:W0<2*A*m0)
  (WZ:UK wY W0 s0->Polynomial F)
  (Amv:∀ i:ι,AHM (∑ e:UK wY W0 s0,YS (WZ e)*udF (C (x i)) (y i) e.1) m0)
  (z:F) (P:Polynomial F) (hP:P.natDegree<=wY)
  (Az:Finset ι) (hAz:A<=Az.card)
  (BSG:∀ i∈Az,P.eval (x i)=(y i).eval z):
  ABm (ZG (∑ e:UK wY W0 s0,cC (WZ e)*ucS e.1) z) P=0:=by
 by_contra UA
 let Q:=∑ e:UK wY W0 s0,cC (WZ e)*ucS e.1
 let E:=ABm (ZG Q z) P
 have FEj:∀ i∈Az,(X-C (x i))^(2*m0)∣E:=by
  intro i hi
  have Q7:E=Boz (x i) ((y i).eval z) P
    (Axa (∑ e:UK wY W0 s0,YS (WZ e)*udF (C (x i)) (y i) e.1) z):=
   (L7 (x i) (y i) z P WZ).symm
  rw[Q7]
  exact G3o (x i) ((y i).eval z) P (BSG i hi) (u9B (Amv i) z)
 have Dzo:(∏ i∈Az,(X-C (x i))^(2*m0))∣E:=by
  apply Finset.prod_dvd_of_coprime
  .intro i _ j _ hij
   apply IsCoprime.pow
   have FKQ:x i≠x j:=fun h=>hij (x.injective h)
   refine ⟨C (x j-x i)⁻¹,-C (x j-x i)⁻¹,?_⟩
   have COk:x j-x i≠0:=sub_ne_zero.mpr FKQ.symm
   calc
    C (x j-x i)⁻¹*(X-C (x i))+ -C (x j-x i)⁻¹*(X-C (x j))
     =C (x j-x i)⁻¹*C (x j-x i):=by rw[map_sub];ring
    _=1:=by rw[<-map_mul,inv_mul_cancel₀ COk,map_one]
  .exact FEj
 have FEi:(∏ i∈Az,(X-C (x i))^(2*m0)).natDegree=Az.card*(2*m0):=by
  rw[natDegree_prod _ _ (fun i _=>pow_ne_zero _ (X_sub_C_ne_zero _))]
  simp[natDegree_pow,natDegree_X_sub_C]
 have FGn:Az.card*(2*m0)<=E.natDegree:=by
  rw[<-FEi];exact natDegree_le_of_dvd Dzo UA
 have FHr:E.natDegree<=W0:=
  uy6 wY W0 hwY _ P hP (Lq hwY WZ z)
 nlinarith only[hW0,hAz,FGn,FHr]
theorem Mxz {F ι:Type*} [Field F] [CharP F 2] [Fintype ι] [DecidableEq ι]
  (x:ι ↪ F) (y:ι->Polynomial F) {dy wY Mg d AXI m s W AWW:ℕ}
  (hwY:1<=wY) (hd:d<=s) (hW:Mg<=W) (hDZ:AXI<=AWW)
  (DFf:dy*(W/wY)<=AWW)
  (hy:∀ i,(y i).natDegree<=dy)
  (WZ:UK wY Mg d->Polynomial F)
  (CC3:wYZ dy (∑ e:UK wY Mg d,cC (WZ e)*ucS e.1)<=AXI)
  (Bp2:(∑ e:UK wY Mg d,cC (WZ e)*ucS e.1)≠0)
  (Bhf:(∑ e:UK wY Mg d,cC (WZ e)*ucS e.1).natDegree=d)
  (ByB:AAE wY (∑ e:UK wY Mg d,cC (WZ e)*ucS e.1)=Mg)
  (k:ι->ℕ)
  (Bxx:∀ i,
   let Fi:=∑ e:UK wY Mg d,YS (WZ e)*udF (C (x i)) (y i) e.1
   k i<=m/\(k i<m->AHM Fi (k i)/\∃ p q,p+q=k i/\AVm Fi p q≠0))
  (D0T:
   Fintype.card ι*Qc m s*(AWW+1)+
    dy*(udw wY W s-udw wY (W-Mg) (s-d))*(W/wY)<
   (udw wY W s-udw wY (W-Mg) (s-d))*(AWW+1)+
   (∑ i:ι,Qc (m-k i) (s-d))*(AWW -AXI+1)):
  ∃ G:Wa (Polynomial F),
   G≠0/\ADM G=0/\G.natDegree<=s/\AAE wY G<=W/\
   wYZ dy G<=AWW/\
   (∀ k' j' i',(((G.coeff k').coeff j').coeff i').natDegree<=AWW)/\
   (¬ ∃ Q':Wa (RatFunc F),
    G.map (Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap (Polynomial F) (RatFunc F))))=
    (∑ e:UK wY Mg d,cC (WZ e)*ucS e.1).map
     (Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap (Polynomial F) (RatFunc F))))*Q')/\
   (∀ (A:ℕ),W<2*A*m ->∀ (z:F) (P:Polynomial F),
    P.natDegree<=wY ->
    ∀ (Az:Finset ι),A<=Az.card ->
    (∀ i∈Az,P.eval (x i)=(y i).eval z) ->
    ABm (ZG (∑ e:UK wY Mg d,cC (WZ e)*ucS e.1) z) P=0 ->
    ABm (ZG G z) P=0)/\
   (∃ (BCe:UK wY W s->Polynomial F)
     (BIf:∀ i:ι,AAY (m-k i) (s-d)->Polynomial F),
    G=∑ e:UK wY W s,cC (BCe e)*ucS e.1/\
    ∀ i:ι,AHM
     ((∑ e:UK wY W s,YS (BCe e)*udF (C (x i)) (y i) e.1) -
      (∑ e1:UK wY Mg d,YS (WZ e1)*udF (C (x i)) (y i) e1.1)*
      (∑ b:AAY (m-k i) (s-d),YS (BIf i b)*udE b.1)) m):=by
 classical
 let XB:Wa (Polynomial F):=∑ e:UK wY Mg d,cC (WZ e)*ucS e.1
 let alg:Polynomial F→+*RatFunc F:=algebraMap (Polynomial F) (RatFunc F)
 let AV2:Wa (Polynomial F)→+*Wa (RatFunc F):=
  Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.mapRingHom alg))
 have EWz:AV2 XB≠0:=by
  intro h0;apply Bp2
  apply Polynomial.ext;intro k';apply Polynomial.ext;intro j';apply Polynomial.ext;intro i'
  have h:=congrArg (fun P:Wa (RatFunc F)=>((P.coeff k').coeff j').coeff i') h0
  simp only[AV2,coe_mapRingHom,coeff_map,coeff_zero] at h
  have h0':((XB.coeff k').coeff j').coeff i'=0:=
   (IsFractionRing.injective (Polynomial F) (RatFunc F)) (by rw[map_zero];exact h)
  simpa only [XB,coeff_zero] using h0'
 have N6:ADM XB=0/\XB.natDegree<=d/\AAE wY XB<=Mg:=
  K9 hwY WZ
 have Rh:CharP (RatFunc F) 2:=charP_of_injective_ringHom (IsFractionRing.injective (Polynomial F) (RatFunc F)) 2
 have L5:ADM (AV2 XB)=0/\(AV2 XB).natDegree<=d/\AAE wY (AV2 XB)<=Mg:=
  Ls N6
 let toPolyRat (W' s':ℕ) (c:UK wY W' s'->RatFunc F):Wa (RatFunc F):=
  ∑ e:UK wY W' s',cC (c e)*ucS e.1
 let coordRat (Q:Wa (RatFunc F)) (e:UK wY W s):RatFunc F:=
  if e.1.2.1=0 then ((Q.coeff e.1.1).coeff (2*e.1.2.2.1)).coeff (2*e.1.2.2.2)
  else ((Q.coeff e.1.1).coeff (2*e.1.2.2.1+1)).coeff (2*e.1.2.2.2)
 let T:(UK wY (W -Mg) (s -d)->RatFunc F)→ₗ[RatFunc F] (UK wY W s->RatFunc F):=
  {toFun:=fun c=>coordRat (AV2 XB*toPolyRat (W-Mg) (s-d) c)
   map_add':=fun c1 c2=>by
    funext e
    have AyQ:toPolyRat (W-Mg) (s-d) (c1+c2)=
      toPolyRat (W-Mg) (s-d) c1+toPolyRat (W-Mg) (s-d) c2:=by
     dsimp[toPolyRat];rw[<-Finset.sum_add_distrib]
     apply Finset.sum_congr rfl;intro e' _;simp[cC,add_mul]
    dsimp[coordRat];rw[AyQ,mul_add];split_ifs<;>simp
   map_smul':=fun a c=>by
    funext e
    have hsmul:toPolyRat (W-Mg) (s-d) (a • c)=
      cC a*toPolyRat (W-Mg) (s-d) c:=by
     dsimp[toPolyRat];rw[Finset.mul_sum]
     apply Finset.sum_congr rfl;intro e' _;simp[cC,mul_assoc]
    have hmul:∀ P:Wa (RatFunc F),AV2 XB*(cC a*P)=cC a*(AV2 XB*P):=fun P=>by ring
    dsimp[coordRat];rw[hsmul,hmul];split_ifs<;>simp[cC,coeff_C_mul]}
 have L8:∀ c,toPolyRat W s (T c)=AV2 XB*toPolyRat (W-Mg) (s-d) c:=by
  intro c
  let Q:=AV2 XB*toPolyRat (W-Mg) (s-d) c
  have QW:ADM (toPolyRat (W-Mg) (s-d) c)=0/\
    (toPolyRat (W-Mg) (s-d) c).natDegree<=s-d/\
    AAE wY (toPolyRat (W-Mg) (s-d) c)<=W-Mg:=
   K9 hwY c
  have K6:ADM Q=0/\Q.natDegree<=s/\AAE wY Q<=W:=by
   refine ⟨?_,?_,?_⟩
   .dsimp[Q];rw[urS,L5.1,QW.1,zero_mul,mul_zero,add_zero]
   .dsimp[Q];exact natDegree_mul_le.trans (by omega)
   .by_cases h0:toPolyRat (W-Mg) (s-d) c=0
    .simp[Q,h0,AAE]
    .dsimp[Q];rw[CCt wY EWz h0];omega
  obtain ⟨c',hQc',_⟩:=(upr hwY Q).mp K6
  have PL:c'=T c:=by
   funext ⟨⟨k',r,b,a⟩,he⟩
   have hr:=((uew wY W s (by omega) k' r b a).mp he).1
   rcases (show r=0\/r=1 by omega) with rfl | rfl
   .have h:=congrArg (fun P:Wa (RatFunc F)=>((P.coeff k').coeff (2*b)).coeff (2*a)) hQc'
    rw[uha (by omega)] at h
    simpa [T,coordRat,Q,he] using h.symm
   .have h:=congrArg (fun P:Wa (RatFunc F)=>((P.coeff k').coeff (2*b+1)).coeff (2*a)) hQc'
    rw[uha (by omega)] at h
    have h1:(2*b+1) % 2=1:=by omega
    have h2:(2*a) % 2=0:=by omega
    have h3:(2*b+1)/2=b:=by omega
    have h4:(2*a)/2=a:=by omega
    simpa [T,coordRat,Q,h1,h2,h3,h4,he] using h.symm
  rw[<-PL];exact hQc'.symm
 have N9:Function.Injective T:=by
  intro c1 c2 h
  have BCl:AV2 XB*toPolyRat (W-Mg) (s-d) c1=AV2 XB*toPolyRat (W-Mg) (s-d) c2:=by
   rw[<-L8,<-L8,h]
  exact K8 (by omega) (mul_left_cancel₀ EWz BCl)
 obtain ⟨I0,hI0_card,hI0_disj⟩:=SCK T N9
 let Kw (e:UK wY W s):ℕ:=AWW+1-dy*(2*e.1.2.2.1+e.1.2.1)
 have D1x:∀ e:UK wY W s,dy*(2*e.1.2.2.1+e.1.2.1)<=dy*(W/wY):=by
  intro ⟨⟨k',r,b,a⟩,he⟩
  have AEr:=(uew wY W s (by omega) k' r b a).mp he
  have h1:(2*b+r)*wY<=W:=by nlinarith only[AEr.2.2]
  exact Nat.mul_le_mul_left dy ((Nat.le_div_iff_mul_le (by omega:0<wY)).mpr h1)
 let I_G:=Σ e:{ e:UK wY W s//e∈I0},Fin (Kw e.1)
 let I_V:=(Σ i:ι,AAY (m-k i) (s-d)) × Fin (AWW -AXI+1)
 let CyF:=I_G ⊕ I_V
 let D2Z:=ι × AAY m s × Fin (AWW+1)
 let gPoly (u:CyF->F) (e:UK wY W s):Polynomial F:=
  if h:e∈I0 then ∑ t:Fin (Kw e),C (u (Sum.inl ⟨⟨e,h⟩,t⟩))*X^t.val else 0
 let vPoly (u:CyF->F) (i:ι) (b:AAY (m-k i) (s-d)):Polynomial F:=
  ∑ t:Fin (AWW -AXI+1),C (u (Sum.inr (⟨i,b⟩,t)))*X^t.val
 let L:(CyF->F)→ₗ[F] (D2Z->F):=
  {toFun:=fun u j=>
    let (i,idx,t):=j
    ((∑ e:UK wY W s,gPoly u e*ugP m s (C (x i)) (y i) e.1 idx) -
     (∑ b:AAY (m-k i) (s-d),vPoly u i b*uhA (C (x i)) (y i) WZ b.1 idx)).coeff t.val
   map_add':=by
    intro u1 u2;funext ⟨i,idx,t⟩
    have hg:∀ e,gPoly (u1+u2) e=gPoly u1 e+gPoly u2 e:=fun e=>by
     dsimp[gPoly];split_ifs<;>[simp[add_mul,Finset.sum_add_distrib];simp]
    have hv:∀ b,vPoly (u1+u2) i b=vPoly u1 i b+vPoly u2 i b:=fun b=>by
     dsimp[vPoly];simp[add_mul,Finset.sum_add_distrib]
    simp only[hg,hv,add_mul,Finset.sum_add_distrib,coeff_sub,coeff_add,Pi.add_apply];ring
   map_smul':=by
    intro a u;funext ⟨i,idx,t⟩
    have hg:∀ e,gPoly (a • u) e=C a*gPoly u e:=fun e=>by
     dsimp[gPoly];split_ifs<;>[simp[Finset.mul_sum,mul_assoc];simp]
    have hv:∀ b,vPoly (a • u) i b=C a*vPoly u i b:=fun b=>by
     dsimp[vPoly];simp[Finset.mul_sum,mul_assoc]
    simp only[hg,hv,mul_assoc,<-Finset.mul_sum,<-mul_sub,coeff_C_mul,Pi.smul_apply,
     smul_eq_mul,RingHom.id_apply]}
 have AeP:Fintype.card D2Z<Fintype.card CyF:=by
  have N7:I0.card=udw wY W s-udw wY (W-Mg) (s-d):=by
   rw[u3u wY W s (by omega),u3u wY (W-Mg) (s-d) (by omega)] at hI0_card
   omega
  have Ilc:I0.card*(AWW+1)<=Fintype.card I_G+dy*I0.card*(W/wY):=by
   have h1:I0.card*(AWW+1-dy*(W/wY))<=Fintype.card I_G:=by
    simp only[I_G,Fintype.card_sigma,Fintype.card_fin]
    calc
     I0.card*(AWW+1-dy*(W/wY))
      =∑ _e:{ e:UK wY W s//e∈I0},(AWW+1-dy*(W/wY)):=by
        rw[Finset.sum_const,Finset.card_univ,Fintype.card_coe,smul_eq_mul]
     _≤∑ e:{ e:UK wY W s//e∈I0},Kw e.1:=by
        apply Finset.sum_le_sum;intro e _
        have:=D1x e.1;dsimp[Kw];omega
   have AQ2:I0.card*(AWW+1)-dy*I0.card*(W/wY)=I0.card*(AWW+1-dy*(W/wY)):=by
    rw[Nat.mul_sub_left_distrib];congr 1;ring
   have Rv:dy*I0.card*(W/wY)<=I0.card*(AWW+1):=by
    calc
     dy*I0.card*(W/wY)=I0.card*(dy*(W/wY)):=by ring
     _<=I0.card*(AWW+1):=Nat.mul_le_mul_left _ (by omega)
   omega
  simp only[CyF,I_V,D2Z,Fintype.card_sum,Fintype.card_prod,Fintype.card_sigma,
   Fintype.card_fin,u3v]
  rw[N7] at Ilc
  have hJ:Fintype.card ι*(Qc m s*(AWW+1))=Fintype.card ι*Qc m s*(AWW+1):=by ring
  omega
 obtain ⟨u,DQX,hLu⟩:=F9j L AeP
 let G:Wa (Polynomial F):=∑ e:UK wY W s,cC (gPoly u e)*ucS e.1
 have Erq:∀ e:UK wY W s,(gPoly u e).natDegree+dy*(2*e.1.2.2.1+e.1.2.1)<=AWW:=by
  intro e
  have hle:=(D1x e).trans DFf
  have AOH:(gPoly u e).natDegree<=AWW -dy*(2*e.1.2.2.1+e.1.2.1):=by
   dsimp[gPoly];split_ifs
   .refine (natDegree_sum_le _ _).trans (Finset.sup_le fun t _=>?_)
    have ht:=t.isLt;dsimp[Kw] at ht
    exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
   .simp
  omega
 have GTe:=F9W (by omega) WZ CC3
 have DzZ:∀ i:ι,
   AHM ((∑ e:UK wY W s,YS (gPoly u e)*udF (C (x i)) (y i) e.1) -
    (∑ e1:UK wY Mg d,YS (WZ e1)*udF (C (x i)) (y i) e1.1)*
    (∑ b:AAY (m-k i) (s-d),YS (vPoly u i b)*udE b.1)) m:=by
  intro i
  have FFb:∀ idx:AAY m s,
    (∑ e:UK wY W s,gPoly u e*ugP m s (C (x i)) (y i) e.1 idx) -
    (∑ b:AAY (m-k i) (s-d),vPoly u i b*uhA (C (x i)) (y i) WZ b.1 idx)=0:=by
   intro idx
   have CRu:(∑ e:UK wY W s,gPoly u e*ugP m s (C (x i)) (y i) e.1 idx).natDegree<=AWW:=by
    refine (natDegree_sum_le _ _).trans (Finset.sup_le fun e _=>natDegree_mul_le.trans ?_)
    have h1:=Erq e
    have h2:=ICm hwY (x i) (y i) (hy i) e idx
    omega
   have B1W:(∑ b:AAY (m-k i) (s-d),
     vPoly u i b*uhA (C (x i)) (y i) WZ b.1 idx).natDegree<=AWW:=by
    refine (natDegree_sum_le _ _).trans (Finset.sup_le fun b _=>natDegree_mul_le.trans ?_)
    have hv:(vPoly u i b).natDegree<=AWW -AXI:=
     (natDegree_sum_le _ _).trans (Finset.sup_le fun t _=>
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp t.isLt))
    have hnf:=Jpb hwY (x i) (y i) (hy i) WZ GTe b.1 idx
    omega
   have AOH:=(natDegree_sub_le _ _).trans (max_le CRu B1W)
   ext t;rw[coeff_zero]
   by_cases ht:t<AWW+1
   .exact congrFun hLu (i,idx,⟨t,ht⟩)
   .exact coeff_eq_zero_of_natDegree_lt (by omega)
  have h1:AHM ((∑ e:UK wY W s,YS (gPoly u e)*udF (C (x i)) (y i) e.1) -
    ∑ idx:AAY m s,YS (∑ e:UK wY W s,gPoly u e*ugP m s (C (x i)) (y i) e.1 idx)*
     udE idx.1) m:=by
   have Ahi:(∑ e:UK wY W s,YS (gPoly u e)*udF (C (x i)) (y i) e.1) -
     ∑ idx:AAY m s,YS (∑ e:UK wY W s,gPoly u e*ugP m s (C (x i)) (y i) e.1 idx)*
      udE idx.1=
     ∑ e:UK wY W s,YS (gPoly u e)*
      (udF (C (x i)) (y i) e.1 -
       ∑ idx:AAY m s,YS (ugP m s (C (x i)) (y i) e.1 idx)*udE idx.1):=by
    simp_rw[YS,map_sum,Finset.sum_mul]
    rw[Finset.sum_comm,<-Finset.sum_sub_distrib (G:=AHu (Polynomial F))]
    apply Finset.sum_congr rfl;intro e _
    have hms:∀ a b c:AHu (Polynomial F),a*(b-c)=a*b-a*c:=fun a b c=>
     eq_sub_of_add_eq (G:=AHu (Polynomial F)) (by rw[<-mul_add,sub_add_cancel (G:=AHu (Polynomial F))])
    rw[hms];congr 1
    refine (Finset.sum_congr rfl fun idx _=>?_).trans (Finset.mul_sum _ _ _).symm
    simp only[map_mul,mul_assoc]
   rw[Ahi];apply upx;intro e _
   have AEr:=(uew wY W s (by omega) e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
   simpa using ulc (unY _)
    (u1I m s (C (x i)) (y i) e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2 AEr.1 AEr.2.1)
  have h2:AHM ((∑ e1:UK wY Mg d,YS (WZ e1)*udF (C (x i)) (y i) e1.1)*
    (∑ b:AAY (m-k i) (s-d),YS (vPoly u i b)*udE b.1) -
    ∑ idx:AAY m s,YS (∑ b:AAY (m-k i) (s-d),
     vPoly u i b*uhA (C (x i)) (y i) WZ b.1 idx)*udE idx.1) m:=by
   have Ahi:(∑ e1:UK wY Mg d,YS (WZ e1)*udF (C (x i)) (y i) e1.1)*
     (∑ b:AAY (m-k i) (s-d),YS (vPoly u i b)*udE b.1) -
     ∑ idx:AAY m s,YS (∑ b:AAY (m-k i) (s-d),
      vPoly u i b*uhA (C (x i)) (y i) WZ b.1 idx)*udE idx.1=
     ∑ b:AAY (m-k i) (s-d),YS (vPoly u i b)*
      ((∑ e1:UK wY Mg d,YS (WZ e1)*udF (C (x i)) (y i) e1.1)*udE b.1 -
       ∑ idx:AAY m s,YS (uhA (C (x i)) (y i) WZ b.1 idx)*udE idx.1):=by
    have h2a:(∑ e1:UK wY Mg d,YS (WZ e1)*udF (C (x i)) (y i) e1.1)*
      (∑ b:AAY (m-k i) (s-d),YS (vPoly u i b)*udE b.1)=
      ∑ b:AAY (m-k i) (s-d),
       (∑ e1:UK wY Mg d,YS (WZ e1)*udF (C (x i)) (y i) e1.1)*
       (YS (vPoly u i b)*udE b.1):=Finset.mul_sum _ _ _
    have h2b:(∑ idx:AAY m s,YS (∑ b:AAY (m-k i) (s-d),
       vPoly u i b*uhA (C (x i)) (y i) WZ b.1 idx)*udE idx.1)=
      ∑ b:AAY (m-k i) (s-d),∑ idx:AAY m s,
       YS (vPoly u i b*uhA (C (x i)) (y i) WZ b.1 idx)*udE idx.1:=by
     trans ∑ idx:AAY m s,∑ b:AAY (m-k i) (s-d),
       YS (vPoly u i b*uhA (C (x i)) (y i) WZ b.1 idx)*udE idx.1
     .apply Finset.sum_congr rfl;intro idx _;unfold YS;simp only[map_sum,Finset.sum_mul]
     .exact Finset.sum_comm
    rw[h2a,h2b,<-Finset.sum_sub_distrib (G:=AHu (Polynomial F))]
    apply Finset.sum_congr rfl;intro b _
    have hms:∀ a b' c:AHu (Polynomial F),a*(b' -c)=a*b' -a*c:=fun a b' c=>
     eq_sub_of_add_eq (G:=AHu (Polynomial F)) (by rw[<-mul_add,sub_add_cancel (G:=AHu (Polynomial F))])
    rw[hms]
    refine congrArg₂ (· -·) (by rw[<-mul_assoc,mul_comm _ (YS (vPoly u i b)),mul_assoc]) ?_
    refine (Finset.sum_congr rfl fun idx _=>?_).trans (Finset.mul_sum _ _ _).symm
    unfold YS;simp only[map_mul,mul_assoc]
   rw[Ahi];apply upx;intro b _
   have hb:=((ujg (m-k i) (s-d) _ _ _ _).mp b.2).1
   simpa using ulc (unY _)
    (GAz (by omega) hd (C (x i)) (y i) WZ b.1 hb)
  have EYQ:(∑ idx:AAY m s,YS (∑ e:UK wY W s,
    gPoly u e*ugP m s (C (x i)) (y i) e.1 idx)*udE idx.1)=
    ∑ idx:AAY m s,YS (∑ b:AAY (m-k i) (s-d),
     vPoly u i b*uhA (C (x i)) (y i) WZ b.1 idx)*udE idx.1:=by
   apply Finset.sum_congr rfl;intro idx _;rw[sub_eq_zero.mp (FFb idx)]
  have AZ0:=uxQ h1 h2
  rwa [EYQ,sub_sub_sub_cancel_right] at AZ0
 have DIb:G≠0:=by
  intro hG0
  have hg0:∀ e:UK wY W s,gPoly u e=0:=by
   have heq:(∑ e:UK wY W s,cC (gPoly u e)*ucS e.1)=
     ∑ e:UK wY W s,cC (0:Polynomial F)*ucS e.1:=by
    change G=_;rw[hG0];symm;apply Finset.sum_eq_zero;intro e _;simp[cC]
   exact congrFun (K8 (by omega) heq)
  have hv0:∀ i:ι,∀ b:AAY (m-k i) (s-d),vPoly u i b=0:=by
   intro i
   by_cases hkm:k i<m
   .have AxE:=DzZ i
    simp only[hg0,YS,map_zero,zero_mul,Finset.sum_const_zero,zero_sub] at AxE
    have Aum:AHM ((∑ e1:UK wY Mg d,YS (WZ e1)*udF (C (x i)) (y i) e1.1)*
      (∑ b:AAY (m-k i) (s-d),YS (vPoly u i b)*udE b.1)) m:=by
     intro p q hpq;have:=AxE p q hpq
     unfold AVm at this ⊢;rw[coeff_sub,coeff_sub,coeff_zero,coeff_zero] at this
     exact (sub_eq_zero.mp this).symm
    have GcA:AHM (∑ b:AAY (m-k i) (s-d),YS (vPoly u i b)*udE b.1) (m-k i):=by
     by_contra hnot
     have Etv:=(Bxx i).2 hkm
     have A01:=G3S Etv.1 Etv.2 hnot
     rw[Nat.add_sub_cancel' (le_of_lt hkm)] at A01
     exact A01 Aum
    exact u4l (m-k i) (s-d) (vPoly u i) GcA
   .intro b;exfalso
    have hle:=(Bxx i).1
    have h0:m-k i=0:=by omega
    have hlt:=((ujg (m-k i) (s-d) _ _ _ _).mp b.2).2.1
    omega
  apply DQX;funext x'
  rcases x' with ⟨⟨e,he⟩,t⟩ | ⟨⟨i,b⟩,t⟩
  .have hc:=hg0 e;dsimp only[gPoly] at hc;rw[dif_pos he] at hc
   have ht:=congrArg (fun p:Polynomial F=>p.coeff t.val) hc
   rw[udi,coeff_zero,Finset.sum_eq_single t] at ht
   .simpa [coeff_C_mul,coeff_X_pow] using ht
   .intro t' _ UA;have:t'.val≠t.val:=fun h=>UA (Fin.ext h)
    simp[coeff_C_mul,coeff_X_pow,this.symm]
   .intro h;exact absurd (Finset.mem_univ _) h
  .have hc:=hv0 i b;dsimp only[vPoly] at hc
   have ht:=congrArg (fun p:Polynomial F=>p.coeff t.val) hc
   rw[udi,coeff_zero,Finset.sum_eq_single t] at ht
   .simpa [coeff_C_mul,coeff_X_pow] using ht
   .intro t' _ UA;have:t'.val≠t.val:=fun h=>UA (Fin.ext h)
    simp[coeff_C_mul,coeff_X_pow,this.symm]
   .intro h;exact absurd (Finset.mem_univ _) h
 have C7O:ADM G=0/\G.natDegree<=s/\AAE wY G<=W:=
  K9 hwY (gPoly u)
 have hwG:wYZ dy G<=AWW:=u9H (by omega) (gPoly u) (fun e _=>Erq e)
 refine ⟨G,DIb,C7O.1,C7O.2.1,C7O.2.2,hwG,unG hwG,?_,?_,⟨gPoly u,vPoly u,rfl,DzZ⟩⟩
 ·
  rintro ⟨Q',hQ'0⟩
  have hQ':AV2 G=AV2 XB*Q':=hQ'0
  have Fl2:AV2 G≠0:=by
   intro h0;apply DIb
   refine Polynomial.ext fun k'=>Polynomial.ext fun j'=>Polynomial.ext fun i'=>?_
   have h:=congrArg (fun P:Wa (RatFunc F)=>((P.coeff k').coeff j').coeff i') h0
   simp only[AV2,coe_mapRingHom,coeff_map,coeff_zero] at h
   exact (IsFractionRing.injective (Polynomial F) (RatFunc F)) (by simp only[coeff_zero,map_zero];exact h)
  have Fr1:Q'≠0:=by intro h0;rw[h0,mul_zero] at hQ';exact Fl2 hQ'
  have Mr:ADM (AV2 G)=0/\(AV2 G).natDegree<=s/\AAE wY (AV2 G)<=W:=
   Ls C7O
  have Mp:(AV2 XB).natDegree=d:=by
   have hinj:=IsFractionRing.injective (Polynomial F) (RatFunc F)
   have Py:∀ k',(AV2 XB).coeff k'≠0↔XB.coeff k'≠0:=by
    intro k';simp only[AV2,coe_mapRingHom,coeff_map,ne_eq]
    constructor
    .intro h h0;apply h;rw[h0,Polynomial.map_zero]
    .intro h h0;apply h
     refine Polynomial.ext fun j'=>Polynomial.ext fun i'=>?_
     have:=congrArg (fun p:Nd (RatFunc F)=>(p.coeff j').coeff i') h0
     simp only[coe_mapRingHom,coeff_map,coeff_zero] at this
     exact hinj (by simp only[coeff_zero,map_zero];exact this)
   apply le_antisymm L5.2.1
   by_cases hd0:d=0
   .omega
   .apply le_natDegree_of_ne_zero;rw[Py,<-Bhf];exact leadingCoeff_ne_zero.mpr Bp2
  have Mo:AAE wY (AV2 XB)=Mg:=by
   have hinj:=IsFractionRing.injective (Polynomial F) (RatFunc F)
   apply le_antisymm L5.2.2
   rw[<-ByB,ug4];intro k' j' i' hnz
   have CZO:(((AV2 XB).coeff k').coeff j').coeff i'≠0:=by
    simp only[AV2,coe_mapRingHom,coeff_map];intro h0;exact hnz (hinj (by rw[map_zero];exact h0))
   exact (ug4 wY (AAE wY (AV2 XB)) (AV2 XB)).mp le_rfl k' j' i' CZO
  have N8:ADM Q'=0/\Q'.natDegree<=s-d/\AAE wY Q'<=W-Mg:=by
   refine ⟨?_,?_,?_⟩
   .have hD:=congrArg ADM hQ'
    rw[Mr.1,urS,L5.1,zero_mul,zero_add] at hD
    exact (mul_eq_zero.mp hD.symm).resolve_left EWz
   .have N2:=natDegree_mul EWz Fr1;rw[<-hQ',Mp] at N2;omega
   .have P6:=CCt wY EWz Fr1;rw[<-hQ',Mo] at P6;omega
  obtain ⟨c1,hc1,_⟩:=(upr hwY Q').mp N8
  have Qn:Q'=toPolyRat (W-Mg) (s-d) c1:=hc1
  have M8:toPolyRat W s (fun e=>alg (gPoly u e))=AV2 G:=by
   dsimp only[toPolyRat,G,AV2];rw[map_sum]
   apply Finset.sum_congr rfl;intro e _;rw[map_mul];congr 1
   .unfold cC;simp[alg,coe_mapRingHom]
   .unfold ucS cR cY cX;simp[map_mul,map_pow,map_add,coe_mapRingHom]
  have Etw:T c1=fun e=>alg (gPoly u e):=
   K8 (by omega) (by change toPolyRat W s (T c1)=toPolyRat W s (fun e=>alg (gPoly u e));rw[L8,<-Qn,<-hQ',M8])
  have N5:(fun e=>alg (gPoly u e))=0:=
   hI0_disj (fun e=>alg (gPoly u e)) (fun e he=>by dsimp only[gPoly];rw[dif_neg he,map_zero]) ⟨c1,Etw⟩
  apply Fl2;rw[<-M8];dsimp only[toPolyRat]
  apply Finset.sum_eq_zero;intro e _;rw[congrFun N5 e];simp[cC]
 ·
  intro A hWlt z P hP Az hAz BSG A1m
  by_contra D2t
  let E:=ABm (ZG G z) P
  have FEj:∀ i∈Az,(X-C (x i))^(2*m)∣E:=by
   intro i hi
   have GYX:=u9B (DzZ i) z
   have AuL:=G3o (x i) ((y i).eval z) P (BSG i hi) GYX
   have hEv:Boz (x i) ((y i).eval z) P
     (Axa ((∑ e:UK wY W s,YS (gPoly u e)*udF (C (x i)) (y i) e.1) -
      (∑ e1:UK wY Mg d,YS (WZ e1)*udF (C (x i)) (y i) e1.1)*
      (∑ b:AAY (m-k i) (s-d),YS (vPoly u i b)*udE b.1)) z)=E:=by
    have AQ2:Axa ((∑ e:UK wY W s,YS (gPoly u e)*udF (C (x i)) (y i) e.1) -
      (∑ e1:UK wY Mg d,YS (WZ e1)*udF (C (x i)) (y i) e1.1)*
      (∑ b:AAY (m-k i) (s-d),YS (vPoly u i b)*udE b.1)) z=
      Axa (∑ e:UK wY W s,YS (gPoly u e)*udF (C (x i)) (y i) e.1) z -
      Axa (∑ e1:UK wY Mg d,YS (WZ e1)*udF (C (x i)) (y i) e1.1) z*
      Axa (∑ b:AAY (m-k i) (s-d),YS (vPoly u i b)*udE b.1) z:=by
     rw[<-usr]
     exact eq_sub_of_add_eq (G:=AHu F)
      (by rw[<-G2M,sub_add_cancel (G:=AHu (Polynomial F))])
    rw[AQ2,map_sub,map_mul]
    have Gpp:Boz (x i) ((y i).eval z) P
      (Axa (∑ e:UK wY W s,YS (gPoly u e)*udF (C (x i)) (y i) e.1) z)=E:=
     L7 (x i) (y i) z P (gPoly u)
    have Gpo:Boz (x i) ((y i).eval z) P
      (Axa (∑ e1:UK wY Mg d,YS (WZ e1)*udF (C (x i)) (y i) e1.1) z)=0:=
     (L7 (x i) (y i) z P WZ).trans A1m
    rw[Gpp,Gpo,zero_mul,sub_zero]
   rwa [hEv] at AuL
  have Dzo:(∏ i∈Az,(X-C (x i))^(2*m))∣E:=by
   apply Finset.prod_dvd_of_coprime
   .intro i _ j _ hij
    apply IsCoprime.pow
    have FKQ:x i≠x j:=fun h=>hij (x.injective h)
    refine ⟨C (x j-x i)⁻¹,-C (x j-x i)⁻¹,?_⟩
    have COk:x j-x i≠0:=sub_ne_zero.mpr FKQ.symm
    calc
     C (x j-x i)⁻¹*(X-C (x i))+ -C (x j-x i)⁻¹*(X-C (x j))
      =C (x j-x i)⁻¹*C (x j-x i):=by rw[map_sub];ring
     _=1:=by rw[<-map_mul,inv_mul_cancel₀ COk,map_one]
   .exact FEj
  have FEi:(∏ i∈Az,(X-C (x i))^(2*m)).natDegree=Az.card*(2*m):=by
   rw[natDegree_prod _ _ (fun i _=>pow_ne_zero _ (X_sub_C_ne_zero _))]
   simp[natDegree_pow,natDegree_X_sub_C]
  have FGn:Az.card*(2*m)<=E.natDegree:=by
   rw[<-FEi];exact natDegree_le_of_dvd Dzo D2t
  have FHr:E.natDegree<=W:=
   uy6 wY W hwY _ P hP (Lq hwY (gPoly u) z)
  nlinarith only[hWlt,hAz,FGn,FHr]

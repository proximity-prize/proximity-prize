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
def ulV (wY W s:ℕ):Finset (ℕ×ℕ×ℕ×ℕ):=
 (Finset.range (s+1)).biUnion fun k=>
  (Finset.range 2).biUnion fun r=>
   if k+r<=s then
    let c:=k*(wY-1)+r*wY
    if c<=W then
     let d:=W-c
     let e:=d/(2*wY)
     (Finset.range (e+1)).biUnion fun b=>
      (Finset.range ((d-2*b*wY)/2+1)).image fun a=>(k,r,b,a)
    else ∅
   else ∅
abbrev KerDIdx (wY W s:ℕ):={e:ℕ×ℕ×ℕ×ℕ // e∈ulV wY W s}
lemma uew (wY W s:ℕ) (m:0<wY) (k r b a:ℕ):
  (k,r,b,a)∈ulV wY W s ↔
   r<2/\k+r<=s/\k*(wY-1)+r*wY+2*b*wY+2*a<=W:=by
 unfold ulV
 simp only[Finset.mem_biUnion,Finset.mem_range,Finset.mem_image,Prod.mk.injEq]
 constructor
 ·rintro⟨k',hk',r',hr',hmem⟩
  split_ifs at hmem with c hcost
  ·simp only[Finset.mem_biUnion,Finset.mem_range,Finset.mem_image,Prod.mk.injEq] at hmem
   rcases hmem with ⟨f,d,n,h,rfl,rfl,rfl,rfl⟩
   refine⟨hr',c, ?_⟩
   have l:2*f*wY<=W-(k'*(wY-1)+r'*wY):=by
    have o:f*(2*wY)<=((W-(k'*(wY-1)+r'*wY))/(2*wY))*(2*wY):=
     Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp d)
    have p:=Nat.div_mul_le_self (W-(k'*(wY-1)+r'*wY)) (2*wY)
    linarith
   omega
  ·simp at hmem
  ·simp at hmem
 ·rintro⟨hr,c,hle⟩
  refine⟨k,by omega,r,hr, ?_⟩
  have hcost:k*(wY-1)+r*wY<=W:=by omega
  simp only[c, ↓reduceIte,hcost]
  simp only[Finset.mem_biUnion,Finset.mem_range,Finset.mem_image,Prod.mk.injEq]
  have j:b<(W-(k*(wY-1)+r*wY))/(2*wY)+1:=by
   have:b*(2*wY)<=W-(k*(wY-1)+r*wY):=by
    have e:b*(2*wY)=2*b*wY:=by ring
    omega
   have:=(Nat.le_div_iff_mul_le (by omega:0<2*wY)).mpr this
   omega
  have g:a<(W-(k*(wY-1)+r*wY)-2*b*wY)/2+1:=by omega
  exact⟨b,j,a,g,by simp⟩
theorem u6Q (wY W s:ℕ) (g:0<wY):
  (ulV wY W s).card=udw wY W s:=by
 unfold ulV udw
 rw[Finset.card_biUnion]
 ·apply Finset.sum_congr rfl
  intro k _
  rw[Finset.card_biUnion]
  ·apply Finset.sum_congr rfl
   intro r _
   by_cases f:k+r<=s
   ·simp only[f, ↓reduceIte]
    by_cases d:k*(wY-1)+r*wY<=W
    ·simp only[d, ↓reduceIte]
     rw[Finset.card_biUnion]
     ·trans∑b∈Finset.range ((W-(k*(wY-1)+r*wY))/(2*wY)+1),
        ((W-(k*(wY-1)+r*wY)-2*b*wY)/2+1)
      ·apply Finset.sum_congr rfl
       intro b _
       rw[Finset.card_image_of_injective]
       ·exact Finset.card_range _
       ·intro m n h;exact(Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2
      ·exact eia wY (W-(k*(wY-1)+r*wY)) g
     ·intro o _ p _ e
      dsimp only[Function.onFun]
      rw[Finset.disjoint_left]
      intro x a c
      simp only[Finset.mem_image] at a c
      rcases a with ⟨_,_,rfl⟩
      rcases c with ⟨_,_,h⟩
      exact e (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1.symm
    ·simp[d]
   ·simp[f]
  ·intro j _ l _ e
   dsimp only[Function.onFun]
   rw[Finset.disjoint_left]
   intro x a c
   split_ifs at a<;>[skip;simp at a;simp at a]
   split_ifs at c<;>[skip;simp at c;simp at c]
   simp only[Finset.mem_biUnion,Finset.mem_image] at a c
   rcases a with ⟨_,_,_,_,rfl⟩
   rcases c with ⟨_,_,_,_,h⟩
   exact e (Prod.mk.inj (Prod.mk.inj h).2).1.symm
 ·intro q _ t _ e
  dsimp only[Function.onFun]
  rw[Finset.disjoint_left]
  intro x a c
  simp only[Finset.mem_biUnion] at a c
  rcases a with ⟨j,_,a⟩
  rcases c with ⟨l,_,c⟩
  split_ifs at a<;>[skip;simp at a;simp at a]
  split_ifs at c<;>[skip;simp at c;simp at c]
  simp only[Finset.mem_biUnion,Finset.mem_image] at a c
  rcases a with ⟨_,_,_,_,rfl⟩
  rcases c with ⟨_,_,_,_,h⟩
  exact e (Prod.mk.inj h).1.symm
lemma u3u (wY W s:ℕ) (a:0<wY):
  Fintype.card (KerDIdx wY W s)=udw wY W s:=by
 rw[Fintype.card_coe,u6Q wY W s a]
section ContactBasis
variable {A:Type*} [CommRing A]
noncomputable def cC (a:A):ContactPoly A:=C (C (C a))
noncomputable def cX:ContactPoly A:=C (C X)
noncomputable def cY:ContactPoly A:=C X
noncomputable def cR:ContactPoly A:=X
lemma cRA (a:A) (k j i:ℕ):
  (((cC a).coeff k).coeff j).coeff i=if k=0/\j=0/\i=0 then a else 0:=by
 unfold cC
 by_cases d:k=0<;>by_cases c:j=0<;>by_cases b:i=0<;>
  simp[d,c,b,coeff_C]
lemma fSU (k j i:ℕ):
  (((cX:ContactPoly A).coeff k).coeff j).coeff i=if k=0/\j=0/\i=1 then 1 else 0:=by
 unfold cX
 by_cases c:k=0<;>by_cases b:j=0<;>by_cases a:i=1<;>
  simp[c,b,a,coeff_C,coeff_X,eq_comm]
lemma fSV (k j i:ℕ):
  (((cY:ContactPoly A).coeff k).coeff j).coeff i=if k=0/\j=1/\i=0 then 1 else 0:=by
 unfold cY
 by_cases c:k=0<;>by_cases b:j=1<;>by_cases a:i=0<;>
  simp[c,b,a,coeff_C,coeff_X,coeff_one,eq_comm]
lemma erW (k j i:ℕ):
  (((cR:ContactPoly A).coeff k).coeff j).coeff i=if k=1/\j=0/\i=0 then 1 else 0:=by
 unfold cR
 by_cases c:k=1<;>by_cases b:j=0<;>by_cases a:i=0<;>
  simp[c,b,a,coeff_C,coeff_X,coeff_one,eq_comm]
lemma uASp (a:A):contactDeriv (cC a)=0:=by
 ext k j i;rw[uhv,coeff_add,coeff_add,coeff_dXBi,coeff_derivative]
 have b:(((cC a).coeff k).coeff j).coeff (i+1)=0:=by rw[cRA];simp
 rw[b,zero_mul,zero_add]
 cases k with
 | zero=>simp only[↓reduceIte,coeff_zero]
 | succ k'=>
  simp only[Nat.succ_ne_zero, ↓reduceIte,Nat.add_sub_cancel,coeff_derivative]
  rw[show ((j:Polynomial A)+1)=C ((j:A)+1) by simp,coeff_mul_C]
  have c:(((cC a).coeff k').coeff (j+1)).coeff i=0:=by rw[cRA];simp
  rw[c,zero_mul,coeff_zero,coeff_zero,coeff_zero]
lemma lrR:contactDeriv (cX:ContactPoly A)=1:=by
 ext k j i
 rw[uhv,coeff_add,coeff_add,coeff_dXBi,coeff_derivative]
 have a:(if k=0 then (0:BiPoly A) else ((cX:ContactPoly A).coeff (k-1)).derivative).coeff j=0:=by
  cases k with
  | zero=>simp
  | succ k'=>
   ext i'
   simp only[Nat.succ_ne_zero, ↓reduceIte,Nat.add_sub_cancel,coeff_derivative,coeff_zero]
   rw[show ((j:Polynomial A)+1)=C ((j:A)+1) by simp,coeff_mul_C,fSU];simp
 rw[a,coeff_zero,add_zero,fSU]
 change (if k=0/\j=0/\i+1=1 then (1:A) else 0)*((i:A)+1) =
  (((cC (1:A)).coeff k).coeff j).coeff i
 rw[cRA]
 by_cases d:k=0<;>by_cases c:j=0<;>by_cases b:i=0<;>
  simp[d,c,b]
lemma hHC:contactDeriv (cY:ContactPoly A)=cR:=by
 ext k j i
 rw[uhv,coeff_add,coeff_add,coeff_dXBi,coeff_derivative]
 have a:(((cY:ContactPoly A).coeff k).coeff j).coeff (i+1)=0:=by rw[fSV];simp
 rw[a,zero_mul,zero_add,erW]
 cases k with
 | zero=>simp
 | succ k'=>
  simp only[Nat.succ_ne_zero, ↓reduceIte,Nat.add_sub_cancel,coeff_derivative]
  rw[show ((j:Polynomial A)+1)=C ((j:A)+1) by simp,coeff_mul_C,fSV]
  by_cases d:k'=0<;>by_cases c:j=0<;>by_cases b:i=0<;>
   simp[d,c,b]
lemma fpF:contactDeriv (cR:ContactPoly A)=0:=by
 ext k j i
 rw[uhv,coeff_add,coeff_add,coeff_dXBi,coeff_derivative,coeff_zero]
 have a:(((cR:ContactPoly A).coeff k).coeff j).coeff (i+1)=0:=by rw[erW];simp
 rw[a,zero_mul,zero_add]
 cases k with
 | zero=>simp
 | succ k'=>
  simp only[Nat.succ_ne_zero, ↓reduceIte,Nat.add_sub_cancel,coeff_derivative]
  rw[show ((j:Polynomial A)+1)=C ((j:A)+1) by simp,coeff_mul_C]
  have b:(((cR:ContactPoly A).coeff k').coeff (j+1)).coeff i=0:=by rw[erW];simp
  rw[b,zero_mul,coeff_zero,coeff_zero]
lemma eiB [CharP A 2] (P:ContactPoly A):contactDeriv (P^2)=0:=by
 rw[sq,urS]
 have a:(2:ContactPoly A)=0:=by
  ext k j i;rw[show (2:ContactPoly A)=cC 2 by rfl,cRA,coeff_zero]
  split_ifs<;>simp[CharTwo.two_eq_zero]
 calc
  contactDeriv P*P+P*contactDeriv P
   = (2:ContactPoly A)*(P*contactDeriv P):=by ring
  _=0:=by rw[a,zero_mul]
lemma lrQ [CharP A 2]:
  contactDeriv ((cY:ContactPoly A)+cX*cR)=0:=by
 rw[u37,urS,hHC,lrR,fpF]
 have a:(2:ContactPoly A)=0:=by
  ext k j i;rw[show (2:ContactPoly A)=cC 2 by rfl,cRA,coeff_zero]
  split_ifs<;>simp[CharTwo.two_eq_zero]
 calc
  cR+(1*cR+cX*0)=(2:ContactPoly A)*cR:=by ring
  _=0:=by rw[a,zero_mul]
lemma co4 (P:ContactPoly A) (n:ℕ) (a:contactDeriv P=0):
  contactDeriv (P^n)=0:=by
 induction n with
 | zero=>
   rw[pow_zero];exact uASp 1
 | succ n ih=>
   rw[pow_succ,urS,ih,a,zero_mul,mul_zero,add_zero]
noncomputable def ucS (e:ℕ×ℕ×ℕ×ℕ):ContactPoly A:=
 cR^e.1*(cY+cX*cR)^e.2.1*(cX^2)^e.2.2.2*(cY^2)^e.2.2.1
lemma uAcj [CharP A 2] (e:ℕ×ℕ×ℕ×ℕ):
  contactDeriv (ucS (A:=A) e)=0:=by
 unfold ucS
 have a:contactDeriv (cR (A:=A)^e.1)=0:=co4 _ _ fpF
 have b:contactDeriv ((cY (A:=A)+cX*cR)^e.2.1)=0:=
  co4 _ _ lrQ
 have c:contactDeriv ((cX (A:=A)^2)^e.2.2.2)=0:=
  co4 _ _ (eiB cX)
 have d:contactDeriv ((cY (A:=A)^2)^e.2.2.1)=0:=
  co4 _ _ (eiB cY)
 simp[urS,a,b,c,d]
lemma fnU (k r b a:ℕ) (C:r<2) (c f e:ℕ):
  (((ucS (A:=A) (k,r,b,a)).coeff c).coeff f).coeff e =
   if r=0 then
    (if c=k/\f=2*b/\e=2*a then 1 else 0)
   else
    (if (c=k/\f=2*b+1/\e=2*a) \/
      (c=k+1/\f=2*b/\e=2*a+1) then 1 else 0):=by
 have d: ∀ (m n l:ℕ),
   (cR (A:=A)^m*cY^n*cX^l)=monomial m (monomial n (monomial l 1)):=by
  intro m n l
  unfold cR cY cX
  rw[<- C_mul_X_pow_eq_monomial,<- C_mul_X_pow_eq_monomial,<- C_mul_X_pow_eq_monomial,
   map_one,one_mul,map_mul,map_pow,map_pow,map_pow]
  ring
 have q:r=0\/r=1:=by omega
 rcases q with rfl | rfl
 ·have g:ucS (A:=A) (k,0,b,a) =
    cR^k*cY^(2*b)*cX^(2*a):=by
   unfold ucS;rw[pow_zero,mul_one,<- pow_mul,<- pow_mul];ring
  rw[g,d]
  simp only[↓reduceIte,coeff_monomial]
  by_cases s:c=k<;>by_cases t:f=2*b<;>by_cases B:e=2*a<;>
   simp[s,t,B,eq_comm]
 ·have g:ucS (A:=A) (k,1,b,a) =
    cR^k*cY^(2*b+1)*cX^(2*a) +
    cR^(k+1)*cY^(2*b)*cX^(2*a+1):=by
   unfold ucS;rw[pow_one,<- pow_mul,<- pow_mul]
   have u:(cX:ContactPoly A)^(2*a+1)=cX*cX^(2*a):=by rw[pow_succ']
   have v:(cY:ContactPoly A)^(2*b+1)=cY*cY^(2*b):=by rw[pow_succ']
   have z:(cR:ContactPoly A)^(k+1)=cR*cR^k:=by rw[pow_succ']
   rw[u,v,z];ring
  rw[g,d,d,coeff_add,coeff_add,coeff_add]
  simp only[one_ne_zero, ↓reduceIte]
  by_cases w:c=k/\f=2*b+1/\e=2*a
  ·rcases w with ⟨rfl,rfl,rfl⟩
   have j: ¬ (c+1=c):=by omega
   simp[coeff_monomial,j]
  ·by_cases x:c=k+1/\f=2*b/\e=2*a+1
   ·rcases x with ⟨rfl,rfl,rfl⟩
    have j: ¬ (k=k+1):=by omega
    simp[coeff_monomial,j]
   ·simp only[w,x,or_self, ↓reduceIte]
    have s:(((monomial k (monomial (2*b+1) (monomial (2*a) (1:A)))).coeff c).coeff f).coeff e=0:=by
     by_cases p:k=c
     ·subst p
      by_cases o:2*b+1=f
      ·subst o
       have y:2*a≠e:=fun h=>w ⟨rfl,rfl,h.symm⟩
       simp[coeff_monomial,y]
      ·simp[coeff_monomial,o]
     ·simp[coeff_monomial,p]
    have t:(((monomial (k+1) (monomial (2*b) (monomial (2*a+1) (1:A)))).coeff c).coeff f).coeff e=0:=by
     by_cases p:k+1=c
     ·subst p
      by_cases o:2*b=f
      ·subst o
       have y:2*a+1≠e:=fun h=>x ⟨rfl,rfl,h.symm⟩
       simp[coeff_monomial,y]
      ·simp[coeff_monomial,o]
     ·simp[coeff_monomial,p]
    rw[s,t,add_zero]
lemma uha {wY W s:ℕ} (x:0<wY) (c:KerDIdx wY W s->A) (m l g:ℕ):
  (((∑ e:KerDIdx wY W s,cC (c e)*ucS e.1).coeff m).coeff l).coeff g =
   if l % 2=0/\g % 2=0 then
    if h:(m,0,l/2,g/2)∈ulV wY W s then c ⟨_,h⟩ else 0
   else if l % 2=1/\g % 2=0 then
    if h:(m,1,l/2,g/2)∈ulV wY W s then c ⟨_,h⟩ else 0
   else if l % 2=0/\g % 2=1/\0<m then
    if h:(m-1,1,l/2,g/2)∈ulV wY W s then c ⟨_,h⟩ else 0
   else 0:=by
 classical
 have v: ∀ (a:A) (P:ContactPoly A) (k j i:ℕ),
   (((cC a*P).coeff k).coeff j).coeff i=a*(((P.coeff k).coeff j).coeff i):=by
  intro a P k j i;unfold cC;simp[coeff_C_mul]
 rw[udi,udi,udi]
 simp_rw[v]
 have u: ∀ e:KerDIdx wY W s,
   c e*(((ucS (A:=A) e.1).coeff m).coeff l).coeff g =
   if (e.1.2.1=0/\m=e.1.1/\l=2*e.1.2.2.1/\g=2*e.1.2.2.2) \/
     (e.1.2.1=1/\((m=e.1.1/\l=2*e.1.2.2.1+1/\g=2*e.1.2.2.2) \/
             (m=e.1.1+1/\l=2*e.1.2.2.1/\g=2*e.1.2.2.2+1))) then c e else 0:=by
  intro ⟨⟨k,r,b,a⟩,n⟩
  have E:=((uew wY W s x k r b a).mp n).1
  rw[fnU k r b a E]
  have w:r=0\/r=1:=by omega
  rcases w with rfl | rfl<;>
   simp only[↓reduceIte,one_ne_zero,zero_ne_one,false_and,true_and,false_or,or_false]<;>
   split_ifs<;>simp
 simp_rw[u]
 by_cases p:l % 2=0/\g % 2=0
 ·simp only[p, ↓reduceIte]
  rcases p with ⟨z,y⟩
  by_cases f:(m,0,l/2,g/2)∈ulV wY W s
  ·rw[dif_pos f,Finset.sum_eq_single ⟨(m,0,l/2,g/2),f⟩]
   ·simp;omega
   ·intro ⟨⟨k,r,b,a⟩,n⟩ _ o
    split_ifs with d
    ·exfalso;apply o;apply Subtype.ext
     rcases d with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩⟩<;>
      [simp;omega;omega]
    ·rfl
   ·intro h;exact absurd (Finset.mem_univ _) h
  ·rw[dif_neg f]
   apply Finset.sum_eq_zero
   intro ⟨⟨k,r,b,a⟩,n⟩ _
   split_ifs with d
   ·exfalso;apply f
    rcases d with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩⟩
    ·simpa using n
    ·omega
    ·omega
   ·rfl
 ·simp only[p, ↓reduceIte]
  by_cases t:l % 2=1/\g % 2=0
  ·simp only[t, ↓reduceIte]
   rcases t with ⟨z,y⟩
   by_cases f:(m,1,l/2,g/2)∈ulV wY W s
   ·rw[dif_pos f,Finset.sum_eq_single ⟨(m,1,l/2,g/2),f⟩]
    ·simp;omega
    ·intro ⟨⟨k,r,b,a⟩,n⟩ _ o
     split_ifs with d
     ·exfalso;apply o;apply Subtype.ext
      rcases d with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩⟩<;>
       [omega;(ext<;>dsimp<;>omega);omega]
     ·rfl
    ·intro h;exact absurd (Finset.mem_univ _) h
   ·rw[dif_neg f]
    apply Finset.sum_eq_zero
    intro ⟨⟨k,r,b,a⟩,n⟩ _
    split_ifs with d
    ·exfalso;apply f
     rcases d with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩⟩
     ·omega
     ·have:(2*b+1)/2=b:=by omega
      have:(2*a)/2=a:=by omega
      simpa [*] using n
     ·omega
    ·rfl
  ·simp only[t, ↓reduceIte]
   by_cases q:l % 2=0/\g % 2=1/\0<m
   ·simp only[q, ↓reduceIte]
    rcases q with ⟨z,y,G⟩
    by_cases f:(m-1,1,l/2,g/2)∈ulV wY W s
    ·rw[dif_pos f,Finset.sum_eq_single ⟨(m-1,1,l/2,g/2),f⟩]
     ·simp;omega
     ·intro ⟨⟨k,r,b,a⟩,n⟩ _ o
      split_ifs with d
      ·exfalso;apply o;apply Subtype.ext
       rcases d with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩⟩<;>
        [omega;omega;(ext<;>dsimp<;>omega)]
      ·rfl
     ·intro h;exact absurd (Finset.mem_univ _) h
    ·rw[dif_neg f]
     apply Finset.sum_eq_zero
     intro ⟨⟨k,r,b,a⟩,n⟩ _
     split_ifs with d
     ·exfalso;apply f
      rcases d with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩⟩
      ·omega
      ·omega
      ·have B:k+1-1=k:=by omega
       have C:(2*b)/2=b:=by omega
       have D:(2*a+1)/2=a:=by omega
       simpa [B,C,D] using n
     ·rfl
   ·simp only[q, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro ⟨⟨k,r,b,a⟩,n⟩ _
    split_ifs with d
    ·exfalso
     rcases d with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩⟩<;>
      omega
    ·rfl
theorem upr [CharP A 2] {wY W s:ℕ} (wn:1<=wY) (Q:ContactPoly A):
  (contactDeriv Q=0/\Q.natDegree<=s/\wdeg wY Q<=W) ↔
   ∃! c:KerDIdx wY W s->A,Q = ∑ e:KerDIdx wY W s,cC (c e)*ucS e.1:=by
 have d:0<wY:=by omega
 have wc: ∀ c1 c2:KerDIdx wY W s->A,
   (∑ e,cC (c1 e)*ucS (A:=A) e.1)=(∑ e,cC (c2 e)*ucS e.1)->c1=c2:=by
  intro c1 c2 we
  funext ⟨⟨k,r,b,a⟩,he⟩
  have hr:=((uew wY W s d k r b a).mp he).1
  have wg:r=0\/r=1:=by omega
  rcases wg with rfl | rfl
  ·have h:=congrArg (fun P:ContactPoly A=>((P.coeff k).coeff (2*b)).coeff (2*a)) we
   rw[uha d,uha d] at h
   simpa [he] using h
  ·have h:=congrArg (fun P:ContactPoly A=>((P.coeff k).coeff (2*b+1)).coeff (2*a)) we
   rw[uha d,uha d] at h
   have F:(2*b+1) % 2=1:=by omega
   have wa:(2*a) % 2=0:=by omega
   have U:(2*b+1)/2=b:=by omega
   have V:(2*a)/2=a:=by omega
   simpa [F,wa,U,V,he] using h
 constructor
 ·rintro⟨hDQ,hdeg,hw⟩
  let c:KerDIdx wY W s->A:=fun ⟨⟨k,r,b,a⟩,_⟩=>
   if r=0 then ((Q.coeff k).coeff (2*b)).coeff (2*a)
   else ((Q.coeff k).coeff (2*b+1)).coeff (2*a)
  have R:Q = ∑ e:KerDIdx wY W s,cC (c e)*ucS e.1:=by
   have q: ∀ k j i,
     ((Q.coeff k).coeff j).coeff (i+1)*((i+1:ℕ):A) +
     (if k=0 then 0 else ((Q.coeff (k-1)).coeff (j+1)).coeff i*((j+1:ℕ):A))=0:=by
    intro k j i
    have h:=congrArg (fun P:ContactPoly A=>((P.coeff k).coeff j).coeff i) hDQ
    rw[uhv,coeff_add,coeff_add,coeff_dXBi,coeff_derivative,coeff_zero] at h
    cases k with
    | zero=>simpa using h
    | succ p=>
      simp only[Nat.succ_ne_zero, ↓reduceIte,Nat.add_sub_cancel,coeff_derivative] at h
      rw[show ((j:Polynomial A)+1)=C ((j:A)+1) by simp,coeff_mul_C] at h
      simpa [Nat.cast_add,Nat.cast_one] using h
   have m: ∀ (a:A) (n:ℕ),n % 2=1->a*(n:A)=a:=by
    intro a n hn
    have:(n:A)=1:=by
     rw[show n=2*(n/2)+1 by omega]
     push_cast;simp[CharTwo.two_eq_zero]
    rw[this,mul_one]
   have I: ∀ (a:A) (n:ℕ),n % 2=0->a*(n:A)=0:=by
    intro a n hn
    have:(n:A)=0:=by
     rw[show n=2*(n/2) by omega]
     push_cast;simp[CharTwo.two_eq_zero]
    rw[this,mul_zero]
   have wh: ∀ k j i,j % 2=1->i % 2=1->((Q.coeff k).coeff j).coeff i=0:=by
    intro k j i K J
    have h:=q (k+1) (j-1) i
    have L:(i+1) % 2=0:=by omega
    have M:j-1+1=j:=by omega
    simp only[Nat.succ_ne_zero, ↓reduceIte,Nat.add_sub_cancel,M] at h
    rw[I _ _ L,zero_add,m _ _ K] at h
    exact h
   have T: ∀ j i,j % 2=0->i % 2=1->((Q.coeff 0).coeff j).coeff i=0:=by
    intro j i _ J
    have h:=q 0 j (i-1)
    have L:i-1+1=i:=by omega
    simp only[↓reduceIte,add_zero,L] at h
    rw[m _ _ J] at h
    exact h
   have B: ∀ k j i,0<k->j % 2=0->i % 2=1 ->
     ((Q.coeff k).coeff j).coeff i=((Q.coeff (k-1)).coeff (j+1)).coeff (i-1):=by
    intro k j i hk K J
    have h:=q k j (i-1)
    have L:i-1+1=i:=by omega
    have M:(j+1) % 2=1:=by omega
    have wj:k≠0:=by omega
    simp only[wj, ↓reduceIte,L] at h
    rw[m _ _ J,m _ _ M] at h
    have S:=congrArg (·+((Q.coeff (k-1)).coeff (j+1)).coeff (i-1)) h
    rw[add_assoc,CharTwo.add_self_eq_zero,add_zero,zero_add] at S
    exact S
   have wb: ∀ j i,j % 2=1->i % 2=0->((Q.coeff s).coeff j).coeff i=0:=by
    intro j i K _
    have h:=q (s+1) (j-1) i
    have M:j-1+1=j:=by omega
    have wd:Q.coeff (s+1)=0:=coeff_eq_zero_of_natDegree_lt (by omega)
    simp only[Nat.succ_ne_zero, ↓reduceIte,Nat.add_sub_cancel,M,wd,coeff_zero,zero_mul,zero_add] at h
    rw[m _ _ K] at h
    exact h
   ext p l g
   rw[uha d]
   by_cases D:l % 2=0/\g % 2=0
   ·simp only[D, ↓reduceIte]
    rcases D with ⟨K,J⟩
    by_cases o:(p,0,l/2,g/2)∈ulV wY W s
    ·rw[dif_pos o];dsimp[c];simp[show 2*(l/2)=l by omega,show 2*(g/2)=g by omega]
    ·rw[dif_neg o]
     by_contra z
     apply o
     rw[uew wY W s d]
     have N:p<=s:=le_trans (le_natDegree_of_ne_zero (fun h0=>z (by simp[h0]))) hdeg
     have w:=(ug4 wY W Q).mp hw p l g z
     refine⟨by omega,by omega, ?_⟩
     have H:2*(l/2)=l:=by omega
     have G:2*(g/2)=g:=by omega
     nlinarith only[w,H,G]
   ·simp only[D, ↓reduceIte]
    by_cases E:l % 2=1/\g % 2=0
    ·simp only[E, ↓reduceIte]
     rcases E with ⟨K,J⟩
     by_cases o:(p,1,l/2,g/2)∈ulV wY W s
     ·rw[dif_pos o];dsimp[c]
      simp[show 2*(l/2)+1=l by omega,show 2*(g/2)=g by omega]
     ·rw[dif_neg o]
      by_contra z
      apply o
      rw[uew wY W s d]
      have N:p<=s:=le_trans (le_natDegree_of_ne_zero (fun h0=>z (by simp[h0]))) hdeg
      have wl:p<s:=by
       by_contra wo
       have wm:p=s:=by omega
       subst wm;exact z (wb l g K J)
      have w:=(ug4 wY W Q).mp hw p l g z
      refine⟨by omega,by omega, ?_⟩
      have H:2*(l/2)+1=l:=by omega
      have G:2*(g/2)=g:=by omega
      nlinarith only[w,H,G]
    ·simp only[E, ↓reduceIte]
     by_cases x:l % 2=0/\g % 2=1/\0<p
     ·simp only[x, ↓reduceIte]
      rcases x with ⟨K,J,hk⟩
      rw[B p l g hk K J]
      by_cases o:(p-1,1,l/2,g/2)∈ulV wY W s
      ·rw[dif_pos o];dsimp[c]
       simp[show 2*(l/2)+1=l+1 by omega,show 2*(g/2)=g-1 by omega]
      ·rw[dif_neg o]
       by_contra z
       apply o
       rw[uew wY W s d]
       have N:p<=s:=by
        rw[<- B p l g hk K J] at z
        exact le_trans (le_natDegree_of_ne_zero (fun h0=>z (by simp[h0]))) hdeg
       have w:(g-1)+(l+1)*wY+(p-1)*(wY-1)<=W:=
        (ug4 wY W Q).mp hw (p-1) (l+1) (g-1) z
       refine⟨by omega,by omega, ?_⟩
       have H:2*(l/2)=l:=by omega
       have G:2*(g/2)=g-1:=by omega
       nlinarith only[w,H,G]
     ·simp only[x, ↓reduceIte]
      have O:(l % 2=1/\g % 2=1)\/(p=0/\l % 2=0/\g % 2=1):=by omega
      rcases O with ⟨K,J⟩ | ⟨rfl,K,J⟩
      ·exact wh p l g K J
      ·exact T l g K J
  exact⟨c,R,fun c' wi=>wc c' c (wi.symm.trans R)⟩
 ·rintro⟨c,rfl,_⟩
  refine⟨?_, ?_, ?_⟩
  ·
   have wf: ∀ (s':Finset (KerDIdx wY W s)) (f:KerDIdx wY W s->ContactPoly A),
     contactDeriv (∑ e∈s',f e) = ∑ e∈s',contactDeriv (f e):=by
    intro s' f;classical
    induction s' using Finset.induction_on with
    | empty=>ext k j i;simp[uhv,coeff_dXBi]
    | insert a s' ha ih=>rw[Finset.sum_insert ha,u37,ih,Finset.sum_insert ha]
   rw[wf]
   apply Finset.sum_eq_zero
   intro e _
   rw[urS,uASp,uAcj,zero_mul,mul_zero,add_zero]
  ·rw[natDegree_le_iff_coeff_eq_zero]
   intro p wp
   ext l g
   rw[uha d,coeff_zero,coeff_zero]
   by_cases D:l % 2=0/\g % 2=0
   ·simp only[D, ↓reduceIte]
    by_cases t:(p,0,l/2,g/2)∈ulV wY W s
    ·exfalso;have:=((uew wY W s d _ _ _ _).mp t).2.1;omega
    ·simp[t]
   ·simp only[D, ↓reduceIte]
    by_cases E:l % 2=1/\g % 2=0
    ·simp only[E, ↓reduceIte]
     by_cases u:(p,1,l/2,g/2)∈ulV wY W s
     ·exfalso;have:=((uew wY W s d _ _ _ _).mp u).2.1;omega
     ·simp[u]
    ·simp only[E, ↓reduceIte]
     by_cases x:l % 2=0/\g % 2=1/\0<p
     ·simp only[x, ↓reduceIte]
      by_cases v:(p-1,1,l/2,g/2)∈ulV wY W s
      ·exfalso;have:=((uew wY W s d _ _ _ _).mp v).2.1;omega
      ·simp[v]
     ·simp[x]
  ·rw[ug4]
   intro p l g y
   rw[uha d] at y
   by_cases D:l % 2=0/\g % 2=0
   ·simp only[D, ↓reduceIte] at y
    by_cases t:(p,0,l/2,g/2)∈ulV wY W s
    ·have hw:=((uew wY W s d _ _ _ _).mp t).2.2
     have H:2*(l/2)=l:=by omega
     have G:2*(g/2)=g:=by omega
     nlinarith only[hw,H,G]
    ·simp[t] at y
   ·simp only[D, ↓reduceIte] at y
    by_cases E:l % 2=1/\g % 2=0
    ·simp only[E, ↓reduceIte] at y
     by_cases u:(p,1,l/2,g/2)∈ulV wY W s
     ·have hw:=((uew wY W s d _ _ _ _).mp u).2.2
      have H:2*(l/2)+1=l:=by omega
      have G:2*(g/2)=g:=by omega
      nlinarith only[hw,H,G]
     ·simp[u] at y
    ·simp only[E, ↓reduceIte] at y
     by_cases x:l % 2=0/\g % 2=1/\0<p
     ·simp only[x, ↓reduceIte] at y
      by_cases v:(p-1,1,l/2,g/2)∈ulV wY W s
      ·have hw:=((uew wY W s d _ _ _ _).mp v).2.2
       have h1:2*(l/2)=l:=by omega
       have h2:2*(g/2)+1=g:=by omega
       have wk:1<=p:=x.2.2
       have h3:(p-1)*(wY-1)+1*wY=p*(wY-1)+1:=by zify [wn,wk];ring
       nlinarith only[hw,h1,h2,h3]
      ·simp[v] at y
     ·simp[x] at y
private lemma dtR {wY W s:ℕ} (c:0<wY) {f g:KerDIdx wY W s->A}
  (d:(∑ e:KerDIdx wY W s,cC (f e)*ucS e.1)=(∑ e:KerDIdx wY W s,cC (g e)*ucS e.1)):
  f=g:=by
 funext ⟨⟨k,r,b,a⟩,he⟩
 have o:=((uew wY W s c k r b a).mp he).1
 rcases(show r=0\/r=1 by omega) with rfl | rfl
 ·have h:=congrArg (fun P:ContactPoly A=>((P.coeff k).coeff (2*b)).coeff (2*a)) d
  rw[uha c,uha c] at h
  simpa [he] using h
 ·have h:=congrArg (fun P:ContactPoly A=>((P.coeff k).coeff (2*b+1)).coeff (2*a)) d
  rw[uha c,uha c] at h
  have j:(2*b+1) % 2=1:=by omega
  have l:(2*a) % 2=0:=by omega
  have m:(2*b+1)/2=b:=by omega
  have n:(2*a)/2=a:=by omega
  simpa [j,l,m,n,he] using h
private lemma dtT [CharP A 2] {wY W s:ℕ} (b:1<=wY) (c:KerDIdx wY W s->A):
  contactDeriv (∑ e:KerDIdx wY W s,cC (c e)*ucS e.1)=0 /\
  (∑ e:KerDIdx wY W s,cC (c e)*ucS e.1).natDegree<=s /\
  wdeg wY (∑ e:KerDIdx wY W s,cC (c e)*ucS e.1)<=W:=
 (upr b _).mpr ⟨c,rfl,fun _ a=>dtR (by omega) a.symm⟩
end ContactBasis
abbrev LocalPoly (A:Type*) [CommRing A]:=Polynomial (Polynomial (Polynomial A))
section LocalRing
variable {A:Type*} [CommRing A]
noncomputable def locC (a:A):LocalPoly A:=C (C (C a))
noncomputable def adW:LocalPoly A:=C (C X)
noncomputable def aee:LocalPoly A:=C X
noncomputable def ags:LocalPoly A:=X
noncomputable def localU:LocalPoly A:=aee^2+ags*adW^2
noncomputable def acO (H:LocalPoly A) (p q:ℕ):Polynomial A:=(H.coeff p).coeff q
def twOrdGE (H:LocalPoly A) (m:ℕ):Prop:=
 ∀ p q,p+q < m->acO H p q=0
lemma unY (H:LocalPoly A):twOrdGE H 0:=by
 intro p q a;omega
lemma u3K (m:ℕ):twOrdGE (0:LocalPoly A) m:=by
 intro p q _;simp[acO]
lemma uwI {b c:LocalPoly A} {m:ℕ} (h1:twOrdGE b m) (h2:twOrdGE c m):
  twOrdGE (b+c) m:=by
 intro p q a
 have d:=h1 p q a
 have e:=h2 p q a
 unfold acO at d e ⊢
 simp[d,e]
lemma uxQ {b c:LocalPoly A} {m:ℕ} (h1:twOrdGE b m) (h2:twOrdGE c m):
  twOrdGE (b-c) m:=by
 intro p q a
 have d:=h1 p q a
 have e:=h2 p q a
 unfold acO at d e ⊢
 simp[d,e]
lemma upx {ι:Type*} (S:Finset ι) (f:ι->LocalPoly A) {m:ℕ}
  (b: ∀ i∈S,twOrdGE (f i) m):twOrdGE (∑ i∈S,f i) m:=by
 classical
 induction S using Finset.induction_on with
 | empty=>simp[u3K]
 | insert a S ha ih=>
   rw[Finset.sum_insert ha]
   exact uwI (b a (Finset.mem_insert_self _ _))
    (ih fun y c=>b y (Finset.mem_insert_of_mem c))
lemma u1J {H:LocalPoly A} {c d:ℕ} (a:c<=d) (h:twOrdGE H d):
 twOrdGE H c:=fun p q b=>h p q (lt_of_lt_of_le b a)
lemma ulc {f g:LocalPoly A} {d e:ℕ} (h1:twOrdGE f d) (h2:twOrdGE g e):
  twOrdGE (f*g) (d+e):=by
 intro p q h
 unfold acO
 rw[coeff_mul,udi]
 apply Finset.sum_eq_zero
 intro x l
 rw[coeff_mul]
 apply Finset.sum_eq_zero
 intro y m
 have j:=Finset.mem_antidiagonal.mp l
 have k:=Finset.mem_antidiagonal.mp m
 by_cases a:x.1+y.1 < d
 ·have c:=h1 x.1 y.1 a;unfold acO at c;rw[c,zero_mul]
 ·have b:x.2+y.2 < e:=by omega
  have c:=h2 x.2 y.2 b;unfold acO at c;rw[c,mul_zero]
lemma cMu:twOrdGE (aee:LocalPoly A) 1:=by
 intro p q b
 have a:p=0:=by omega
 have c:q=0:=by omega
 subst a;subst c;simp[acO,aee]
lemma eio:twOrdGE (ags:LocalPoly A) 1:=by
 intro p q b
 have a:p=0:=by omega
 have c:q=0:=by omega
 subst a;subst c;simp[acO,ags]
lemma fvX:twOrdGE (localU:LocalPoly A) 1:=by
 unfold localU
 apply uwI
 ·rw[sq];exact u1J (by omega) (ulc cMu cMu)
 ·exact u1J (by omega) (ulc eio (unY _))
lemma u3L {H:LocalPoly A} {k:ℕ} (h:twOrdGE H k) (n:ℕ):
  twOrdGE (H^n) (k*n):=by
 induction n with
 | zero=>simp[unY]
 | succ n ih=>
   rw[pow_succ,Nat.mul_succ]
   exact ulc ih h
theorem djk [IsDomain A] {F V:LocalPoly A} {k l:ℕ}
  (v:twOrdGE F k) (u: ∃ p q,p+q=k/\acO F p q≠0)
  (g: ¬ twOrdGE V l): ¬ twOrdGE (F*V) (k+l):=by
 classical
 have e: ∃ d<l,∃ p q,p+q=d/\acO V p q≠0:=by
  unfold twOrdGE at g;push Not at g
  rcases g with ⟨p,q,h,hne⟩
  exact⟨p+q,h,p,q,rfl,hne⟩
 obtain⟨d,hd_lt,hd_ex,hVd⟩:
   ∃ d<l,(∃ p q,p+q=d/\acO V p q≠0)/\twOrdGE V d:=by
  refine⟨Nat.find e,(Nat.find_spec e).1,(Nat.find_spec e).2, ?_⟩
  intro p q h
  by_contra hne
  exact Nat.find_min e h ⟨lt_trans h (Nat.find_spec e).1,p,q,rfl,hne⟩
 obtain⟨pF,hpF_le,hpF_nz,hpF_max⟩:
   ∃ pF ≤k,acO F pF (k-pF)≠0/\∀ p ≤k,pF<p->acO F p (k-p)=0:=by
  let z:=(Finset.range (k+1)).filter fun p=>acO F p (k-p)≠0
  have a:z.Nonempty:=by
   rcases u with ⟨p,q,h,hne⟩
   refine⟨p,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
   rwa [show k-p=q by omega]
  refine⟨z.max' a,
   Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem z a)).1),
   (Finset.mem_filter.mp (Finset.max'_mem z a)).2, ?_⟩
  intro p M s
  by_contra t
  exact not_lt_of_ge (Finset.le_max' z p (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),t⟩)) s
 obtain⟨pV,hpV_le,hpV_nz,hpV_max⟩:
   ∃ pV ≤d,acO V pV (d-pV)≠0/\∀ p ≤d,pV<p->acO V p (d-p)=0:=by
  let B:=(Finset.range (d+1)).filter fun p=>acO V p (d-p)≠0
  have b:B.Nonempty:=by
   rcases hd_ex with ⟨p,q,h,hne⟩
   refine⟨p,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
   rwa [show d-p=q by omega]
  refine⟨B.max' b,
   Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem B b)).1),
   (Finset.mem_filter.mp (Finset.max'_mem B b)).2, ?_⟩
  intro p M s
  by_contra t
  exact not_lt_of_ge (Finset.le_max' B p (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),t⟩)) s
 intro G
 have c:=G (pF+pV) ((k-pF)+(d-pV)) (by omega)
 unfold acO at c
 rw[coeff_mul,udi] at c
 have o:(∑ x∈Finset.antidiagonal (pF+pV),(F.coeff x.1*V.coeff x.2).coeff ((k-pF)+(d-pV))) =
   acO F pF (k-pF)*acO V pV (d-pV):=by
  rw[Finset.sum_eq_single (pF,pV)]
  ·rw[coeff_mul]
   rw[Finset.sum_eq_single (k-pF,d-pV)]
   ·rfl
   ·intro y J hne
    have r:=Finset.mem_antidiagonal.mp J
    have w: ¬ (y.1=k-pF/\y.2=d-pV):=fun ⟨D,E⟩=> hne (Prod.ext D E)
    by_cases j:pF+y.1<k
    ·have f:=v pF y.1 j;unfold acO at f;rw[f,zero_mul]
    ·have m:pV+y.2<d:=by omega
     have f:=hVd pV y.2 m;unfold acO at f;rw[f,mul_zero]
   ·intro n;exact(n (Finset.mem_antidiagonal.mpr rfl)).elim
  ·intro x N hne
   rw[coeff_mul]
   apply Finset.sum_eq_zero
   intro y J
   have C:=Finset.mem_antidiagonal.mp N
   have r:=Finset.mem_antidiagonal.mp J
   have w: ¬ (x.1=pF/\x.2=pV):=fun ⟨D,E⟩=> hne (Prod.ext D E)
   by_cases j:x.1+y.1<k
   ·have f:=v x.1 y.1 j;unfold acO at f;rw[f,zero_mul]
   ·by_cases m:x.2+y.2<d
    ·have f:=hVd x.2 y.2 m;unfold acO at f;rw[f,mul_zero]
    ·have K:x.1+y.1=k:=by omega
     have L:x.2+y.2=d:=by omega
     by_cases H:x.1>pF
     ·have f:=hpF_max x.1 (by omega) H
      unfold acO at f
      have:y.1=k-x.1:=by omega
      rw[this,f,zero_mul]
     ·have I:x.2>pV:=by omega
      have f:=hpV_max x.2 (by omega) I
      unfold acO at f
      have:y.2=d-x.2:=by omega
      rw[this,f,mul_zero]
  ·intro n;exact(n (Finset.mem_antidiagonal.mpr rfl)).elim
 rw[o] at c
 exact mul_ne_zero hpF_nz hpV_nz c
def uvv (m s:ℕ):Finset (ℕ×ℕ×ℕ×ℕ):=
 (Finset.range (min (s+1) m)).biUnion fun q=>
  let e:=m-q
  let d:=(Finset.range e).biUnion fun a=>(Finset.range (e-a)).image fun b=>(a,b)
  (d.image fun c=>(q,0,c.1,c.2)) ∪
  (if q+1<=s then d.image fun c=>(q,1,c.1,c.2) else ∅) ∪
  (if q+2<=s then
   ((Finset.Ico 2 (s-q+1)).biUnion fun j=>
    (Finset.range e).image fun b=>(q,j,0,b))
  else ∅)
abbrev IL (m s:ℕ):={e:ℕ×ℕ×ℕ×ℕ // e∈uvv m s}
lemma ujg (m s q j a b:ℕ):
  (q,j,a,b)∈uvv m s ↔
   q+j<=s/\q+a+b < m/\(j<2\/a=0):=by
 unfold uvv
 simp only[Finset.mem_biUnion,Finset.mem_range,Finset.mem_union,Finset.mem_image,
  Finset.mem_Ico,Prod.mk.injEq]
 constructor
 ·rintro⟨q',hq',hmem⟩
  rcases hmem with (⟨⟨n,l⟩,⟨f,c,g,d,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩ | h1) | h2
  ·exact⟨by omega,by omega,Or.inl (by omega)⟩
  ·split_ifs at h1 with e
   ·simp only[Finset.mem_image,Finset.mem_biUnion,Finset.mem_range,Prod.mk.injEq] at h1
    rcases h1 with ⟨⟨n,l⟩,⟨f,c,g,d,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩
    exact⟨by omega,by omega,Or.inl (by omega)⟩
   ·simp at h1
  ·split_ifs at h2 with e
   ·simp only[Finset.mem_biUnion,Finset.mem_Ico,Finset.mem_image,Finset.mem_range,
     Prod.mk.injEq] at h2
    rcases h2 with ⟨r,p,l,o,rfl,rfl,rfl,rfl⟩
    exact⟨by omega,by omega,Or.inr rfl⟩
   ·simp at h2
 ·rintro⟨e,hlt,hja⟩
  refine⟨q,by omega, ?_⟩
  rcases(show j=0\/j=1\/2<=j by omega) with rfl | rfl | k
  ·left;left
   exact⟨(a,b),⟨a,by omega,b,by omega,by simp⟩,by simp⟩
  ·left;right
   have h1:q+1<=s:=by omega
   simp only[h1, ↓reduceIte,Finset.mem_image,Finset.mem_biUnion,Finset.mem_range,Prod.mk.injEq]
   exact⟨(a,b),⟨a,by omega,b,by omega,by simp⟩,by simp⟩
  ·right
   have h:a=0:=by omega
   subst h
   have h2:q+2<=s:=by omega
   simp only[h2, ↓reduceIte,Finset.mem_biUnion,Finset.mem_Ico,Finset.mem_image,
    Finset.mem_range,Prod.mk.injEq]
   exact⟨j,⟨k,by omega⟩,b,by omega,by simp⟩
lemma erT (n:ℕ):
  ((Finset.range n).biUnion fun a=>(Finset.range (n-a)).image fun b=>(a,b)).card =
   n*(n+1)/2:=by
 rw[Finset.card_biUnion]
 ·trans∑a∈Finset.range n,(n-a)
  ·apply Finset.sum_congr rfl
   intro a _
   rw[Finset.card_image_of_injective _ (fun _ _ h=>(Prod.mk.inj h).2),Finset.card_range]
  ·induction n with
   | zero=>simp
   | succ k ih=>
     rw[Finset.sum_range_succ']
     simp only[Nat.sub_zero,Nat.succ_sub_succ_eq_sub]
     rw[ih]
     have:(k+1)*(k+1+1)=k*(k+1)+2*(k+1):=by ring
     omega
 ·intro f _ g _ e
  dsimp only[Function.onFun]
  rw[Finset.disjoint_left]
  intro x c d
  simp only[Finset.mem_image] at c d
  rcases c with ⟨_,_,rfl⟩;rcases d with ⟨_,_,h⟩
  exact e (Prod.mk.inj h).1.symm
theorem hFC (m s:ℕ):
  (uvv m s).card=rankKerD m s:=by
 unfold uvv rankKerD
 rw[Finset.card_biUnion]
 ·apply Finset.sum_congr rfl
  intro q J
  have I:q < min (s+1) m:=Finset.mem_range.mp J
  let k:=m-q
  let z:=(Finset.range k).biUnion fun a=>(Finset.range (k-a)).image fun b=>(a,b)
  let r:=z.image fun u=>(q,0,u.1,u.2)
  let l:=if q+1<=s then z.image fun u=>(q,1,u.1,u.2) else ∅
  let t:=if q+2<=s then
    (Finset.Ico 2 (s-q+1)).biUnion fun j=>(Finset.range k).image fun b=>(q,j,0,b)
   else ∅
  have w:Disjoint r l:=by
   rw[Finset.disjoint_left];intro x f c
   simp only[r,Finset.mem_image] at f;rcases f with ⟨_,_,rfl⟩
   dsimp[l] at c;split_ifs at c with h
   ·simp only[Finset.mem_image] at c;rcases c with ⟨_,_,e⟩;simp at e
   ·simp at c
  have o:Disjoint (r∪l) t:=by
   rw[Finset.disjoint_left];intro x y d
   dsimp[t] at d;split_ifs at d with h
   ·simp only[Finset.mem_biUnion,Finset.mem_Ico,Finset.mem_image] at d
    rcases d with ⟨j,M,_,_,rfl⟩
    rcases Finset.mem_union.mp y with f | c
    ·simp only[r,Finset.mem_image] at f;rcases f with ⟨_,_,e⟩
     have:j=0:=(Prod.mk.inj (Prod.mk.inj e).2).1.symm;omega
    ·dsimp[l] at c;split_ifs at c with h1
     ·simp only[Finset.mem_image] at c;rcases c with ⟨_,_,e⟩
      have:j=1:=(Prod.mk.inj (Prod.mk.inj e).2).1.symm;omega
     ·simp at c
   ·simp at d
  change (r∪l∪t).card=_
  rw[Finset.card_union_of_disjoint o,Finset.card_union_of_disjoint w]
  have C:r.card=k*(k+1)/2:=by
   rw[Finset.card_image_of_injective,erT]
   intro A B h
   have h1:=Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2
   exact Prod.ext h1.1 h1.2
  have D:l.card=if q+1<=s then k*(k+1)/2 else 0:=by
   dsimp[l];split_ifs with h
   ·rw[Finset.card_image_of_injective,erT]
    intro A B e
    have h1:=Prod.mk.inj (Prod.mk.inj (Prod.mk.inj e).2).2
    exact Prod.ext h1.1 h1.2
   ·simp
  have E:t.card=if q+2<=s then (s-1-q)*k else 0:=by
   dsimp[t];split_ifs with h
   ·rw[Finset.card_biUnion]
    ·trans∑_j∈Finset.Ico 2 (s-q+1),k
     ·apply Finset.sum_congr rfl;intro j _
      rw[Finset.card_image_of_injective _ (fun _ _ e=>(Prod.mk.inj (Prod.mk.inj (Prod.mk.inj e).2).2).2),
       Finset.card_range]
     ·rw[Finset.sum_const,Nat.card_Ico,smul_eq_mul]
      congr 1;omega
    ·intro N _ O _ p
     dsimp only[Function.onFun]
     rw[Finset.disjoint_left];intro x c d
     simp only[Finset.mem_image] at c d
     rcases c with ⟨_,_,rfl⟩;rcases d with ⟨_,_,e⟩
     exact p (Prod.mk.inj (Prod.mk.inj e).2).1.symm
   ·simp
  rw[C,D,E]
 ·intro K _ L _ p
  dsimp only[Function.onFun]
  rw[Finset.disjoint_left];intro x c d
  have G:x.1=K:=by
   rcases Finset.mem_union.mp c with n | g
   ·rcases Finset.mem_union.mp n with v | h1
    ·simp only[Finset.mem_image] at v;rcases v with ⟨_,_,rfl⟩;rfl
    ·split_ifs at h1<;>[skip;simp at h1]
     simp only[Finset.mem_image] at h1;rcases h1 with ⟨_,_,rfl⟩;rfl
   ·split_ifs at g<;>[skip;simp at g]
    simp only[Finset.mem_biUnion,Finset.mem_image] at g;rcases g with ⟨_,_,_,_,rfl⟩;rfl
  have H:x.1=L:=by
   rcases Finset.mem_union.mp d with n | g
   ·rcases Finset.mem_union.mp n with v | h1
    ·simp only[Finset.mem_image] at v;rcases v with ⟨_,_,rfl⟩;rfl
    ·split_ifs at h1<;>[skip;simp at h1]
     simp only[Finset.mem_image] at h1;rcases h1 with ⟨_,_,rfl⟩;rfl
   ·split_ifs at g<;>[skip;simp at g]
    simp only[Finset.mem_biUnion,Finset.mem_image] at g;rcases g with ⟨_,_,_,_,rfl⟩;rfl
  exact p (G.symm.trans H)
lemma u3v (m s:ℕ):
  Fintype.card (IL m s)=rankKerD m s:=by
 rw[Fintype.card_coe,hFC]
noncomputable def SI (e:ℕ×ℕ×ℕ×ℕ):LocalPoly A:=
 aee^e.1*adW^e.2.1*ags^e.2.2.1*localU^e.2.2.2
lemma dqP (q j a b p q':ℕ) (t:p+q'<=q+a+b):
  acO (SI (A:=A) (q,j,a,b)) p q' =
   if p=a+b/\q'=q then X^(j+2*b) else 0:=by
 have s: ∀ b:ℕ,∃ c:LocalPoly A,twOrdGE c (b+1) /\
   localU (A:=A)^b=ags^b*adW^(2*b)+c:=by
  intro o
  induction o with
  | zero=>exact⟨0,u3K 1,by simp⟩
  | succ b ih=>
    rcases ih with ⟨c,d,n⟩
    refine⟨aee^2*(ags^b*adW^(2*b))+(aee^2+ags*adW^2)*c, ?_, ?_⟩
    ·apply uwI
     ·have f:twOrdGE (aee (A:=A)^2) 2:=by
       rw[show (2:ℕ)=1*2 by rfl];exact u3L cMu 2
      have h:twOrdGE (ags (A:=A)^b*adW^(2*b)) b:=by
       simpa using ulc (u3L eio b) (unY (adW^(2*b)))
      exact u1J (by omega) (ulc f h)
     ·have f:twOrdGE (localU (A:=A)) 1:=fvX
      exact u1J (by omega) (ulc f d)
    ·rw[pow_succ,n,localU]
     have:ags (A:=A)^(b+1)*adW^(2*(b+1)) =
       (ags^b*adW^(2*b))*(ags*adW^2):=by
      rw[pow_succ,show 2*(b+1)=2*b+2 by omega,pow_add];ring
     rw[this];ring
 rcases s b with ⟨c,d,k⟩
 have g:SI (A:=A) (q,j,a,b) =
   ags^(a+b)*aee^q*adW^(j+2*b) +
   aee^q*adW^j*ags^a*c:=by
  unfold SI
  rw[k,pow_add,pow_add];ring
 have e:twOrdGE (aee (A:=A)^q*adW^j*ags^a*c) (q+a+b+1):=by
  have f:twOrdGE (aee (A:=A)^q) q:=by
   simpa using u3L cMu q
  have h:twOrdGE (ags (A:=A)^a) a:=by
   simpa using u3L eio a
  have r:twOrdGE (aee (A:=A)^q*adW^j*ags^a) (q+a):=by
   have:=ulc (ulc f (unY (adW^j))) h
   simpa [add_zero] using this
  exact u1J (by omega) (ulc r d)
 rw[g]
 have m:=e p q' (by omega)
 unfold acO at m ⊢
 rw[coeff_add,coeff_add,m,add_zero]
 have l:(ags (A:=A)^(a+b)*aee^q*adW^(j+2*b)) =
   monomial (a+b) (monomial q (X^(j+2*b))):=by
  unfold ags aee adW
  rw[<- C_mul_X_pow_eq_monomial,<- C_mul_X_pow_eq_monomial,map_mul,map_pow,map_pow,map_pow]
  ring
 rw[l]
 by_cases f:p=a+b<;>by_cases h:q'=q<;>simp[f,h,coeff_monomial,eq_comm]
lemma hzz {m s:ℕ} {a b:IL m s}
  (x:a.1.2.2.1+a.1.2.2.2=b.1.2.2.1+b.1.2.2.2)
  (o:a.1.1=b.1.1)
  (t:a.1.2.1+2*a.1.2.2.2=b.1.2.1+2*b.1.2.2.2):
  a=b:=by
 rcases a with ⟨⟨p,j,f,l⟩,q⟩
 rcases b with ⟨⟨y,k,g,n⟩,r⟩
 dsimp at x o t
 subst o
 have d:=((ujg m s p j f l).mp q).2.2
 have e:=((ujg m s p k g n).mp r).2.2
 have h:(j:ℤ)-2*f=(k:ℤ)-2*g:=by omega
 apply Subtype.ext
 have c:j=k/\f=g:=by
  rcases d with v | rfl<;>rcases e with w | rfl<;>omega
 rcases c with ⟨rfl,rfl⟩
 have u:l=n:=by omega
 subst u;rfl
theorem u4l (m s:ℕ) (c:IL m s->A)
  (u:twOrdGE (∑ e:IL m s,locC (c e)*SI e.1) m):
  ∀ e:IL m s,c e=0:=by
 classical
 by_contra p
 push Not at p
 let y:=Finset.univ.filter fun e:IL m s=>c e≠0
 have n:y.Nonempty:=by
  rcases p with ⟨e,B⟩;exact⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,B⟩⟩
 let b (e:IL m s):ℕ:=e.1.1+e.1.2.2.1+e.1.2.2.2
 obtain⟨e0,he0_mem,he0_min⟩:=Finset.exists_min_image y b n
 have l:c e0≠0:=(Finset.mem_filter.mp he0_mem).2
 have v:b e0 < m:=
  ((ujg m s _ _ _ _).mp e0.2).2.1
 let d:=e0.1.2.2.1+e0.1.2.2.2
 let f:=e0.1.1
 have q:=u d f (by dsimp[d,f,b] at *;omega)
 have g:=congrArg (fun P:Polynomial A=>P.coeff (e0.1.2.1+2*e0.1.2.2.2)) q
 rw[coeff_zero] at g
 have o: ∀ (a:A) (H:LocalPoly A),
   acO (locC a*H) d f=C a*acO H d f:=by
  intro a H;unfold locC acO;simp[coeff_C_mul]
 unfold acO at g
 rw[udi,udi,udi] at g
 have k:(∑ e:IL m s,(((locC (c e)*SI e.1).coeff d).coeff f).coeff
   (e0.1.2.1+2*e0.1.2.2.2))=c e0:=by
  rw[Finset.sum_eq_single e0]
  ·have h:=o (c e0) (SI e0.1)
   change (acO (locC (c e0)*SI e0.1) d f).coeff _=c e0
   have j:=dqP (A:=A) e0.1.1 e0.1.2.1 e0.1.2.2.1 e0.1.2.2.2 d f
    (by dsimp[d,f];omega)
   rw[h,show SI (A:=A) e0.1=SI (e0.1.1,e0.1.2.1,e0.1.2.2.1,e0.1.2.2.2) from rfl,j]
   simp[d,f,coeff_C_mul,coeff_X_pow]
  ·intro e _ x
   by_cases r:c e=0
   ·simp[r,locC]
   ·have w:b e0<=b e:=he0_min e (Finset.mem_filter.mpr ⟨Finset.mem_univ _,r⟩)
    change (acO (locC (c e)*SI e.1) d f).coeff _=0
    have j:=dqP (A:=A) e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2 d f
     (by dsimp[d,f,b] at w ⊢;omega)
    rw[o,show SI (A:=A) e.1=SI (e.1.1,e.1.2.1,e.1.2.2.1,e.1.2.2.2) from rfl,j]
    split_ifs with t
    ·rw[coeff_C_mul,coeff_X_pow]
     split_ifs with z
     ·exfalso;exact x (hzz t.1.symm t.2.symm z.symm)
     ·ring
    ·simp
  ·intro h;exact absurd (Finset.mem_univ _) h
 rw[k] at g
 exact l g
def ufB (m s:ℕ):ℕ→ℕ→ℕ→ℕ->(IL m s→ℕ)
 | q,j,0,b=>fun e=>if e.1=(q,j,0,b) then 1 else 0
 | q,j,a+1,b=>
  if q+(a+1)+b>=m then fun _=>0
  else if j<2 then fun e=>if e.1=(q,j,a+1,b) then 1 else 0
  else fun e=>
   ufB m s q (j-2) a (b+1) e +
   ufB m s (q+2) (j-2) a b e
theorem u5s [CharP A 2] (m s q j a b:ℕ) (r:q+j<=s):
  twOrdGE (SI (A:=A) (q,j,a,b) -
   ∑ e:IL m s,locC ((ufB m s q j a b e:ℕ):A)*SI e.1) m:=by
 induction a generalizing q j b with
 | zero=>
   by_cases y:q+0+b < m
   ·have g:(q,j,0,b)∈uvv m s:=
     (ujg m s q j 0 b).mpr ⟨r,y,Or.inr rfl⟩
    have d:(∑ e:IL m s,
      locC ((ufB m s q j 0 b e:ℕ):A)*SI e.1) =
      SI (q,j,0,b):=by
     rw[Finset.sum_eq_single ⟨(q,j,0,b),g⟩]
     ·simp[ufB,locC]
     ·intro e _ l
      have c:e.1≠(q,j,0,b):=fun h=>l (Subtype.ext h)
      simp[ufB,c,locC]
     ·intro h;exact absurd (Finset.mem_univ _) h
    rw[d,sub_self];exact u3K m
   ·have d:(∑ e:IL m s,
      locC ((ufB m s q j 0 b e:ℕ):A)*SI e.1)=0:=by
     apply Finset.sum_eq_zero;intro e _
     rcases e with ⟨⟨z,C,D,B⟩,I⟩
     have c:(z,C,D,B)≠(q,j,0,b):=by
      intro h
      simp only[Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl,rfl,rfl⟩
      have:=((ujg m s z C 0 B).mp I).2.1
      omega
     simp[ufB,c,locC]
    rw[d,sub_zero (G:=LocalPoly A)]
    unfold SI
    have u:twOrdGE (aee (A:=A)^q) q:=by simpa using u3L cMu q
    have o:twOrdGE (localU (A:=A)^b) b:=by simpa using u3L fvX b
    have w:=ulc (ulc (ulc u (unY (adW^j))) (unY (ags (A:=A)^0))) o
    exact u1J (by omega) w
 | succ a ih=>
   unfold ufB
   split_ifs with J x
   ·simp only[Nat.cast_zero,locC,map_zero,zero_mul,Finset.sum_const_zero]
    rw[sub_zero (G:=LocalPoly A)]
    unfold SI
    have u:twOrdGE (aee (A:=A)^q) q:=by simpa using u3L cMu q
    have o:twOrdGE (ags (A:=A)^(a+1)) (a+1):=by simpa using u3L eio (a+1)
    have w:twOrdGE (localU (A:=A)^b) b:=by simpa using u3L fvX b
    have E:=ulc (ulc (ulc u (unY (adW^j))) o) w
    exact u1J (by omega) E
   ·have g:(q,j,a+1,b)∈uvv m s:=
     (ujg m s q j (a+1) b).mpr ⟨r,by omega,Or.inl x⟩
    have d:(∑ e:IL m s,
      locC (((if e.1=(q,j,a+1,b) then 1 else 0:ℕ):A))*SI e.1) =
      SI (q,j,a+1,b):=by
     rw[Finset.sum_eq_single ⟨(q,j,a+1,b),g⟩]
     ·simp[locC]
     ·intro e _ l
      have c:e.1≠(q,j,a+1,b):=fun h=>l (Subtype.ext h)
      simp[c,locC]
     ·intro h;exact absurd (Finset.mem_univ _) h
    rw[d,sub_self];exact u3K m
   ·
    have n:SI (A:=A) (q,j,a+1,b) =
      SI (q,j-2,a,b+1)+SI (q+2,j-2,a,b):=by
     unfold SI;dsimp only
     have k:j=(j-2)+2:=by omega
     have t:ags (A:=A)*adW^2=localU+aee^2:=by
      unfold localU
      have v:aee (A:=A)^2+aee^2=0:=by
       have o:(2:LocalPoly A)=0:=by
        ext p z e;rw[show (2:LocalPoly A)=locC 2 by rfl,locC]
        simp[CharTwo.two_eq_zero]
       calc
        aee^2+aee^2=(2:LocalPoly A)*aee^2:=by ring
        _=0:=by rw[o,zero_mul]
      calc
       ags*adW^2=(aee^2+aee^2)+ags*adW^2:=by rw[v,zero_add]
       _=(aee^2+ags*adW^2)+aee^2:=by ring
     have H:adW (A:=A)^j=adW^(j-2)*adW^2:=by
      rw[<- pow_add,<- k]
     calc
      aee^q*adW^j*ags^(a+1)*localU^b
       = aee^q*(adW^(j-2)*adW^2)*(ags^a*ags)*localU^b:=by
         rw[H,pow_succ ags a]
      _=aee^q*adW^(j-2)*ags^a*localU^b*(ags*adW^2):=by ring
      _=aee^q*adW^(j-2)*ags^a*localU^b*(localU+aee^2):=by rw[t]
      _=aee^q*adW^(j-2)*ags^a*localU^(b+1) +
        aee^(q+2)*adW^(j-2)*ags^a*localU^b:=by rw[pow_add,pow_succ];ring
    have f:(∑ e:IL m s,
      locC (((ufB m s q (j-2) a (b+1) e +
          ufB m s (q+2) (j-2) a b e:ℕ):A))*SI e.1) =
      (∑ e:IL m s,
       locC ((ufB m s q (j-2) a (b+1) e:ℕ):A)*SI e.1) +
      (∑ e:IL m s,
       locC ((ufB m s (q+2) (j-2) a b e:ℕ):A)*SI e.1):=by
     rw[<- Finset.sum_add_distrib]
     apply Finset.sum_congr rfl;intro e _
     simp only[Nat.cast_add,locC,map_add,add_mul]
    rw[n,f,show ∀ x1 x2 y1 y2:LocalPoly A,(x1+x2)-(y1+y2)=(x1-y1)+(x2-y2) by
     intros;ring]
    exact uwI (ih q (j-2) (b+1) (by omega)) (ih (q+2) (j-2) b (by omega))
noncomputable def udF (x0 y0:A) (e:ℕ×ℕ×ℕ×ℕ):LocalPoly A:=
 adW^e.1*(locC y0+locC x0*adW+aee)^e.2.1 *
  (locC (x0^2)+ags)^e.2.2.2*(locC (y0^2)+localU)^e.2.2.1
noncomputable def ugP (m s:ℕ) (x0 y0:A) (e:ℕ×ℕ×ℕ×ℕ) (c:IL m s):A:=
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
theorem u1I [CharP A 2] (m s:ℕ) (x0 y0:A) (k r b a:ℕ)
  (y:r<2) (w:k+r<=s):
  twOrdGE (udF x0 y0 (k,r,b,a) -
   ∑ d:IL m s,locC (ugP m s x0 y0 (k,r,b,a) d)*SI d.1) m:=by
 have o:(locC (x0^2)+ags)^a =
   ∑ e∈Finset.range (a+1),locC ((Nat.choose a e:A)*(x0^2)^(a-e))*ags^e:=by
  rw[add_comm,add_pow (R:=LocalPoly A)]
  apply Finset.sum_congr rfl;intro e _
  have u:locC (x0^2)^(a-e)*(Nat.choose a e:LocalPoly A) =
    locC ((Nat.choose a e:A)*(x0^2)^(a-e)):=by
   unfold locC;simp only[map_mul,map_pow,map_natCast];ring
  rw[mul_assoc,u];ring
 have p:(locC (y0^2)+localU)^b =
   ∑ g∈Finset.range (b+1),locC ((Nat.choose b g:A)*(y0^2)^(b-g))*localU^g:=by
  rw[add_comm,add_pow (R:=LocalPoly A)]
  apply Finset.sum_congr rfl;intro g _
  have u:locC (y0^2)^(b-g)*(Nat.choose b g:LocalPoly A) =
    locC ((Nat.choose b g:A)*(y0^2)^(b-g)):=by
   unfold locC;simp only[map_mul,map_pow,map_natCast];ring
  rw[mul_assoc,u];ring
 have h: ∀ (c:A) (H:LocalPoly A),twOrdGE H m->twOrdGE (locC c*H) m:=fun c H v=>by
  simpa using ulc (unY (locC c)) v
 have t:r=0\/r=1:=by omega
 have q:udF x0 y0 (k,r,b,a) -
   ∑ d:IL m s,locC (ugP m s x0 y0 (k,r,b,a) d)*SI d.1 =
   ∑ e∈Finset.range (a+1), ∑ g∈Finset.range (b+1),
    locC ((Nat.choose a e:A)*(x0^2)^(a-e) *
     ((Nat.choose b g:A)*(y0^2)^(b-g))) *
    (if r=0 then
     (SI (0,k,e,g) -
      ∑ d:IL m s,locC ((ufB m s 0 k e g d:ℕ):A)*SI d.1)
     else
     locC y0*(SI (0,k,e,g) -
      ∑ d:IL m s,locC ((ufB m s 0 k e g d:ℕ):A)*SI d.1) +
     locC x0*(SI (0,k+1,e,g) -
      ∑ d:IL m s,locC ((ufB m s 0 (k+1) e g d:ℕ):A)*SI d.1) +
     (SI (1,k,e,g) -
      ∑ d:IL m s,locC ((ufB m s 1 k e g d:ℕ):A)*SI d.1)):=by
  unfold udF ugP
  rw[o,p]
  simp_rw[locC]
  have j: ∀ (f:ℕ→ℕ->IL m s->LocalPoly A),
    (∑ d:IL m s, ∑ e∈Finset.range (a+1), ∑ g∈Finset.range (b+1),f e g d) =
    ∑ e∈Finset.range (a+1), ∑ g∈Finset.range (b+1), ∑ d:IL m s,f e g d:=by
   intro f
   rw[Finset.sum_comm]
   apply Finset.sum_congr rfl;intro e _;rw[Finset.sum_comm]
  rcases t with rfl | rfl
  ·simp only[pow_zero,mul_one, ↓reduceIte]
   have l:adW (A:=A)^k *
     (∑ e∈Finset.range (a+1),C (C (C ((Nat.choose a e:A)*(x0^2)^(a-e))))*ags^e) *
     (∑ g∈Finset.range (b+1),C (C (C ((Nat.choose b g:A)*(y0^2)^(b-g))))*localU^g) =
     ∑ e∈Finset.range (a+1), ∑ g∈Finset.range (b+1),
      C (C (C ((Nat.choose a e:A)*(x0^2)^(a-e) *
       ((Nat.choose b g:A)*(y0^2)^(b-g)))))*SI (0,k,e,g):=by
    conv_lhs=>arg 1;rw[Finset.mul_sum]
    rw[Finset.sum_mul]
    apply Finset.sum_congr rfl;intro e _
    rw[Finset.mul_sum]
    apply Finset.sum_congr rfl;intro g _
    unfold SI;simp only[pow_zero,one_mul,map_mul];ring
   rw[l]
   have n:(∑ d:IL m s,
     C (C (C (∑ e∈Finset.range (a+1), ∑ g∈Finset.range (b+1),
      (Nat.choose a e:A)*(x0^2)^(a-e) *
       ((Nat.choose b g:A)*(y0^2)^(b-g)) *
       ((ufB m s 0 k e g d:ℕ):A))))*SI d.1) =
     ∑ e∈Finset.range (a+1), ∑ g∈Finset.range (b+1),
      C (C (C ((Nat.choose a e:A)*(x0^2)^(a-e) *
       ((Nat.choose b g:A)*(y0^2)^(b-g))))) *
      ∑ d:IL m s,
       C (C (C ((ufB m s 0 k e g d:ℕ):A)))*SI d.1:=by
    simp_rw[map_sum,Finset.sum_mul]
    rw[j]
    apply Finset.sum_congr rfl;intro e _
    apply Finset.sum_congr rfl;intro g _
    rw[Finset.mul_sum]
    apply Finset.sum_congr rfl;intro d _
    simp only[map_mul];ring
   rw[n,<- Finset.sum_sub_distrib (G:=LocalPoly A)]
   apply Finset.sum_congr rfl;intro e _
   rw[<- Finset.sum_sub_distrib (G:=LocalPoly A)]
   apply Finset.sum_congr rfl;intro g _
   ring
  ·simp only[pow_one,one_ne_zero, ↓reduceIte]
   have l:adW (A:=A)^k*(C (C (C y0))+C (C (C x0))*adW+aee) *
     (∑ e∈Finset.range (a+1),C (C (C ((Nat.choose a e:A)*(x0^2)^(a-e))))*ags^e) *
     (∑ g∈Finset.range (b+1),C (C (C ((Nat.choose b g:A)*(y0^2)^(b-g))))*localU^g) =
     ∑ e∈Finset.range (a+1), ∑ g∈Finset.range (b+1),
      C (C (C ((Nat.choose a e:A)*(x0^2)^(a-e) *
       ((Nat.choose b g:A)*(y0^2)^(b-g))))) *
      (C (C (C y0))*SI (0,k,e,g) +
       C (C (C x0))*SI (0,k+1,e,g) +
       SI (1,k,e,g)):=by
    conv_lhs=>arg 1;rw[Finset.mul_sum]
    rw[Finset.sum_mul]
    apply Finset.sum_congr rfl;intro e _
    rw[Finset.mul_sum]
    apply Finset.sum_congr rfl;intro g _
    unfold SI;simp only[pow_zero,pow_one,one_mul,map_mul,pow_succ];ring
   rw[l]
   have n:(∑ d:IL m s,
     C (C (C (∑ e∈Finset.range (a+1), ∑ g∈Finset.range (b+1),
      (Nat.choose a e:A)*(x0^2)^(a-e) *
       ((Nat.choose b g:A)*(y0^2)^(b-g)) *
       (y0*((ufB m s 0 k e g d:ℕ):A) +
        x0*((ufB m s 0 (k+1) e g d:ℕ):A) +
        ((ufB m s 1 k e g d:ℕ):A)))))*SI d.1) =
     ∑ e∈Finset.range (a+1), ∑ g∈Finset.range (b+1),
      C (C (C ((Nat.choose a e:A)*(x0^2)^(a-e) *
       ((Nat.choose b g:A)*(y0^2)^(b-g))))) *
      (C (C (C y0))*(∑ d:IL m s,
        C (C (C ((ufB m s 0 k e g d:ℕ):A)))*SI d.1) +
       C (C (C x0))*(∑ d:IL m s,
        C (C (C ((ufB m s 0 (k+1) e g d:ℕ):A)))*SI d.1) +
       (∑ d:IL m s,
        C (C (C ((ufB m s 1 k e g d:ℕ):A)))*SI d.1)):=by
    simp_rw[map_sum,Finset.sum_mul]
    rw[j]
    apply Finset.sum_congr rfl;intro e _
    apply Finset.sum_congr rfl;intro g _
    simp_rw[mul_add,Finset.mul_sum,<- Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro d _
    simp only[map_mul,map_add];ring
   rw[n,<- Finset.sum_sub_distrib (G:=LocalPoly A)]
   apply Finset.sum_congr rfl;intro e _
   rw[<- Finset.sum_sub_distrib (G:=LocalPoly A)]
   apply Finset.sum_congr rfl;intro g _
   ring
 rw[q]
 apply upx;intro e _
 apply upx;intro g _
 apply h
 split_ifs with x
 ·exact u5s m s 0 k e g (by omega)
 ·apply uwI
  ·apply uwI
   ·exact h _ _ (u5s m s 0 k e g (by omega))
   ·exact h _ _ (u5s m s 0 (k+1) e g (by omega))
  ·exact u5s m s 1 k e g (by omega)
noncomputable def evalContact {F:Type*} [CommRing F] (Q:ContactPoly F) (P:Polynomial F):
  Polynomial F:=
 (Q.map (evalRingHom P)).eval P.derivative
lemma cMN {F:Type*} [CommRing F] (a b:ContactPoly F) (P:Polynomial F):
  evalContact (a+b) P=evalContact a P+evalContact b P:=by
 unfold evalContact;simp[Polynomial.map_add,eval_add]
lemma upN {F:Type*} [CommRing F] (a b:ContactPoly F) (P:Polynomial F):
  evalContact (a*b) P=evalContact a P*evalContact b P:=by
 unfold evalContact;simp[Polynomial.map_mul,eval_mul]
lemma u4I {F:Type*} [CommRing F] (a:F) (P:Polynomial F):
  evalContact (cC a) P=C a:=by
 unfold evalContact cC;simp
lemma lMG {F:Type*} [CommRing F] (P:Polynomial F):
  evalContact cX P=X:=by
 unfold evalContact cX;simp
lemma lMH {F:Type*} [CommRing F] (P:Polynomial F):
  evalContact cY P=P:=by
 unfold evalContact cY;simp
lemma lMF {F:Type*} [CommRing F] (P:Polynomial F):
  evalContact cR P=P.derivative:=by
 unfold evalContact cR;simp
lemma u4J {F ι:Type*} [CommRing F] (S:Finset ι) (f:ι->ContactPoly F) (P:Polynomial F):
  evalContact (∑ i∈S,f i) P = ∑ i∈S,evalContact (f i) P:=by
 classical
 induction S using Finset.induction_on with
 | empty=>unfold evalContact;simp
 | insert a s ha ih=>rw[Finset.sum_insert ha,cMN,ih,Finset.sum_insert ha]
theorem uy6 {F:Type*} [CommRing F] (D W:ℕ) (h:1<=D)
  (Q:ContactPoly F) (P:Polynomial F) (e:P.natDegree<=D) (g:wdeg D Q<=W):
  (evalContact Q P).natDegree<=W:=by
 have f:P.derivative.natDegree<=D-1:=by
  exact(natDegree_derivative_le P).trans (Nat.sub_le_sub_right e 1)
 unfold evalContact
 rw[eval_eq_sum_range]
 refine(natDegree_sum_le _ _).trans (Finset.sup_le fun k _=> ?_)
 dsimp only[Function.comp_apply]
 rw[coeff_map]
 by_cases d:Q.coeff k=0
 ·simp[d]
 ·rw[coe_evalRingHom,eval_eq_sum_range,Finset.sum_mul]
  refine(natDegree_sum_le _ _).trans (Finset.sup_le fun j _=> ?_)
  by_cases a:(Q.coeff k).coeff j=0
  ·simp[a]
  ·have b:((Q.coeff k).coeff j).natDegree+j*D+k*(D-1)<=W:=by
    have c:((Q.coeff k).coeff j).coeff ((Q.coeff k).coeff j).natDegree≠0:=
     leadingCoeff_ne_zero.mpr a
    exact(ug4 D W Q).mp g k j _ c
   calc
    (((Q.coeff k).coeff j)*P^j*P.derivative^k).natDegree
     <= (((Q.coeff k).coeff j)*P^j).natDegree+(P.derivative^k).natDegree:=natDegree_mul_le
    _<=(((Q.coeff k).coeff j).natDegree+(P^j).natDegree)+k*P.derivative.natDegree:=
      Nat.add_le_add natDegree_mul_le natDegree_pow_le
    _<=((Q.coeff k).coeff j).natDegree+j*P.natDegree+k*(D-1):=by
      have:=natDegree_pow_le (p:=P) (n:=j)
      nlinarith
    _<=W:=by nlinarith
noncomputable def aEV {F:Type*} [CommRing F] (x0 y0:F) (P:Polynomial F):
  LocalPoly F →+* Polynomial F:=
 eval₂RingHom
  (eval₂RingHom
   (eval₂RingHom C P.derivative)
   (P-C y0-(X-C x0)*P.derivative))
  ((X-C x0)^2)
lemma uwm {F:Type*} [CommRing F] (x0 y0 a:F) (P:Polynomial F):
  aEV x0 y0 P (locC a)=C a:=by
 unfold aEV locC;simp
lemma fpR {F:Type*} [CommRing F] (x0 y0:F) (P:Polynomial F):
  aEV x0 y0 P adW=P.derivative:=by
 unfold aEV adW;simp
lemma fpT {F:Type*} [CommRing F] (x0 y0:F) (P:Polynomial F):
  aEV x0 y0 P aee=P-C y0-(X-C x0)*P.derivative:=by
 unfold aEV aee;simp
lemma fpS {F:Type*} [CommRing F] (x0 y0:F) (P:Polynomial F):
  aEV x0 y0 P ags=(X-C x0)^2:=by
 unfold aEV ags;simp
lemma lMI {F:Type*} [CommRing F] [CharP F 2] (x0 y0:F) (P:Polynomial F):
  aEV x0 y0 P localU=P^2+C (y0^2):=by
 unfold localU
 rw[map_add,map_pow,map_mul,map_pow,fpT,fpS,fpR]
 have e:(2:Polynomial F)=0:=by simp[CharTwo.two_eq_zero]
 have d: ∀ a b:Polynomial F,(a-b)^2=a^2+b^2:=fun a b=>by
  calc
   (a-b)^2=a^2+b^2-2*a*b:=by ring
   _=a^2+b^2:=by rw[e];ring
 rw[d,d,mul_pow,map_pow]
 have c: ∀ a:Polynomial F,a+a=0:=fun a=>by
  calc
   a+a=2*a:=by ring
   _=0:=by rw[e,zero_mul]
 calc
  P^2+C y0^2+(X-C x0)^2*P.derivative^2+(X-C x0)^2*P.derivative^2
   = P^2+C y0^2+((X-C x0)^2*P.derivative^2+(X-C x0)^2*P.derivative^2):=by ring
  _=P^2+C y0^2:=by rw[c,add_zero]
theorem u4K {F:Type*} [CommRing F] [CharP F 2]
  (x0 y0:F) (P:Polynomial F) (e:ℕ×ℕ×ℕ×ℕ):
  aEV x0 y0 P (udF x0 y0 e)=evalContact (ucS e) P:=by
 unfold udF ucS
 have g:(2:Polynomial F)=0:=by simp[CharTwo.two_eq_zero]
 have d: ∀ a:Polynomial F,a+a=0:=fun a=>by
  calc
   a+a=2*a:=by ring
   _=0:=by rw[g,zero_mul]
 have c: ∀ a b:Polynomial F,a-b=a+b:=fun a b=>by
  calc
   a-b=a+b-2*b:=by ring
   _=a+b:=by rw[g];ring
 have h:aEV x0 y0 P (locC (x0^2)+ags)=X^2:=by
  rw[map_add,uwm,fpS,map_pow,c]
  calc
   C x0^2+(X+C x0)^2=(C x0^2+C x0^2)+2*X*C x0+X^2:=by ring
   _=X^2:=by rw[d,g];ring
 have j:aEV x0 y0 P (locC (y0^2)+localU)=P^2:=by
  rw[map_add,uwm,lMI]
  calc
   C (y0^2)+(P^2+C (y0^2))=P^2+(C (y0^2)+C (y0^2)):=by ring
   _=P^2:=by rw[d,add_zero]
 have f:aEV x0 y0 P (locC y0+locC x0*adW+aee)=P+X*P.derivative:=by
  rw[map_add,map_add,map_mul,uwm,uwm,fpR,fpT]
  rw[c,c,c]
  calc
   C y0+C x0*P.derivative+(P+C y0+(X+C x0)*P.derivative)
    = (C y0+C y0)+(C x0*P.derivative+C x0*P.derivative)+(P+X*P.derivative):=by ring
   _=P+X*P.derivative:=by rw[d,d,zero_add,zero_add]
 simp only[map_mul,map_pow,fpR,h,j,f,
  upN,cMN,lMF,lMH,lMG,
  show ∀ (Q:ContactPoly F) (n:ℕ),evalContact (Q^n) P=(evalContact Q P)^n from
   fun Q n=>by induction n with
    | zero=>unfold evalContact;simp
    | succ n ih=>rw[pow_succ,pow_succ,upN,ih]]
theorem hSX {F:Type*} [CommRing F] [CharP F 2] (x0:F) (P:Polynomial F):
  (X-C x0)^2∣P-C (P.eval x0)-(X-C x0)*P.derivative:=by
 let W:Polynomial F:=P-C (P.eval x0)-(X-C x0)*P.derivative
 have e:W.eval x0=0:=by simp[W]
 obtain⟨Q,hQ⟩:=dvd_iff_isRoot.mpr e
 have b:P.derivative.derivative=0:=by
  ext n
  rw[coeff_derivative,coeff_derivative,coeff_zero]
  have g:(((n+1:ℕ):F)+1)*((n:F)+1)=0:=by
   have f:2∣(n+2)*(n+1):=by
    rcases Nat.even_or_odd n with ⟨k,rfl⟩ | ⟨k,rfl⟩
    ·exact⟨(k+1)*(2*k+1),by ring⟩
    ·exact⟨(2*k+3)*(k+1),by ring⟩
   obtain⟨t,ht⟩:=f
   have a:(((n+1:ℕ):F)+1)*((n:F)+1)=(((n+2)*(n+1):ℕ):F):=by
    push_cast;ring
   rw[a,ht,Nat.cast_mul,Nat.cast_ofNat,CharTwo.two_eq_zero,zero_mul]
  calc
   P.coeff (n+1+1)*(((n+1:ℕ):F)+1)*((n:F)+1)
    = P.coeff (n+1+1)*((((n+1:ℕ):F)+1)*((n:F)+1)):=by ring
   _=0:=by rw[g,mul_zero]
 have c:W.derivative=0:=by
  dsimp[W]
  rw[derivative_sub,derivative_sub,derivative_C,sub_zero,derivative_mul,
   derivative_sub,derivative_X,derivative_C,sub_zero,one_mul,b,mul_zero,add_zero,sub_self]
 have d:Q.eval x0=0:=by
  rw[hQ,derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,one_mul] at c
  have h:=congrArg (fun R:Polynomial F=>R.eval x0) c
  simpa using h
 obtain⟨R,hR⟩:=dvd_iff_isRoot.mpr d
 refine⟨R, ?_⟩
 change W=_
 rw[hQ,hR,sq,mul_assoc]
theorem djw {F:Type*} [CommRing F] [CharP F 2]
  (x0 y0:F) (P:Polynomial F) (c:P.eval x0=y0) {H:LocalPoly F} {m:ℕ}
  (b:twOrdGE H m):
  (X-C x0)^(2*m)∣aEV x0 y0 P H:=by
 have a:(X-C x0)^2∣(P-C y0-(X-C x0)*P.derivative):=by
  rw[<- c];exact hSX x0 P
 rw[aEV]
 change (X-C x0)^(2*m)∣eval₂ _ _ H
 rw[eval₂_eq_sum_range]
 apply Finset.dvd_sum;intro p _
 change (X-C x0)^(2*m)∣eval₂ _ _ (H.coeff p)*_
 rw[eval₂_eq_sum_range,Finset.sum_mul]
 apply Finset.dvd_sum;intro q _
 by_cases d:p+q < m
 ·have j:(H.coeff p).coeff q=0:=b p q d
  simp[j]
 ·have h:m<=p+q:=by omega
  have e:(X-C x0)^(2*q)∣(P-C y0-(X-C x0)*P.derivative)^q:=by
   rw[pow_mul];exact pow_dvd_pow_of_dvd a q
  have f:(X-C x0)^(2*p)=((X-C x0)^2)^p:=by rw[pow_mul]
  have g:(X-C x0)^(2*m)∣(X-C x0)^(2*q)*(X-C x0)^(2*p):=by
   rw[<- pow_add];exact pow_dvd_pow _ (by omega)
  rw[<- f,mul_assoc]
  exact g.trans (dvd_mul_of_dvd_right (mul_dvd_mul e dvd_rfl) _)
noncomputable def ubu {F:Type*} [CommRing F] (Q:ContactPoly (Polynomial F)) (z:F):
  ContactPoly F:=
 Q.map (Polynomial.mapRingHom (Polynomial.mapRingHom (evalRingHom z)))
noncomputable def akV {F:Type*} [CommRing F] (H:LocalPoly (Polynomial F)) (z:F):
  LocalPoly F:=
 H.map (Polynomial.mapRingHom (Polynomial.mapRingHom (evalRingHom z)))
lemma dh1 {F:Type*} [CommRing F] (a b:LocalPoly (Polynomial F)) (z:F):
  akV (a+b) z=akV a z+akV b z:=by
 unfold akV;simp[Polynomial.map_add]
lemma usr {F:Type*} [CommRing F] (a b:LocalPoly (Polynomial F)) (z:F):
  akV (a*b) z=akV a z*akV b z:=by
 unfold akV;simp[Polynomial.map_mul]
lemma uwo {F:Type*} [CommRing F] (a:Polynomial F) (z:F):
  akV (locC a) z=locC (a.eval z):=by
 unfold akV locC;simp
lemma lML {F:Type*} [CommRing F] (z:F):
  akV (adW:LocalPoly (Polynomial F)) z=adW:=by
 unfold akV adW;simp
lemma uAuO {F:Type*} [CommRing F] (z:F):
  akV (aee:LocalPoly (Polynomial F)) z=aee:=by
 unfold akV aee;simp
lemma hJA {F:Type*} [CommRing F] (z:F):
  akV (ags:LocalPoly (Polynomial F)) z=ags:=by
 unfold akV ags;simp
lemma lMM {F:Type*} [CommRing F] (z:F):
  akV (localU:LocalPoly (Polynomial F)) z=localU:=by
 unfold localU;rw[dh1,usr]
 simp[akV,aee,ags,adW]
lemma uya {F:Type*} [CommRing F] (x0:F) (y0:Polynomial F)
  (e:ℕ×ℕ×ℕ×ℕ) (z:F):
  akV (udF (C x0) y0 e) z=udF x0 (y0.eval z) e:=by
 unfold udF
 have a: ∀ (H:LocalPoly (Polynomial F)) (n:ℕ),
   akV (H^n) z=(akV H z)^n:=fun H n=>by
  unfold akV;rw[Polynomial.map_pow]
 simp[usr,dh1,a,lML,uAuO,
  hJA,lMM,uwo]
lemma utd {F:Type*} [CommRing F] (e:ℕ×ℕ×ℕ×ℕ) (z:F):
  ubu (ucS e) z=ucS e:=by
 unfold ucS ubu cR cY cX
 simp[Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add]
lemma utc {F:Type*} [CommRing F] (a:Polynomial F) (z:F):
  ubu (cC a) z=cC (a.eval z):=by
 unfold ubu cC;simp
lemma u9B {F:Type*} [CommRing F] {H:LocalPoly (Polynomial F)} {m:ℕ}
  (h:twOrdGE H m) (z:F):twOrdGE (akV H z) m:=by
 intro p q a
 unfold akV acO
 rw[coeff_map,coe_mapRingHom,coeff_map,show (H.coeff p).coeff q=0 from h p q a,map_zero]
lemma cLo {F I J:Type*} [Field F] [Fintype I] [Fintype J]
  (L:(I->F)→ₗ[F] (J->F)) (d:Fintype.card J < Fintype.card I):
  ∃ v:I->F,v≠0/\L v=0:=by
 by_contra h
 push Not at h
 have a:Function.Injective L:=by
  rw[<- LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
  intro v e
  by_contra c
  exact h v c e
 have b:=LinearMap.finrank_le_finrank_of_injective a
 rw[Module.finrank_pi,Module.finrank_pi] at b
 omega
lemma lNl {K n B:Type*} [Field K]
  [Fintype n] [Fintype B] [DecidableEq n]
  (T:(B->K)→ₗ[K] (n->K)) (M:Function.Injective T):
  ∃ I0:Finset n,
   I0.card+Fintype.card B=Fintype.card n /\
   ∀ v:n->K,(∀ b ∉ I0,v b=0)->v∈LinearMap.range T->v=0:=by
 classical
 let P (S:Finset n):Prop:=
  ∀ v:n->K,(∀ b ∉ S,v b=0)->v∈LinearMap.range T->v=0
 have D:P ∅ :=fun v J _=>by funext b;exact J b (Finset.notMem_empty b)
 let l:=Finset.univ.filter P
 have k:l.Nonempty:=⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_univ _,D⟩⟩
 obtain⟨I0,hI0_mem,hI0_max⟩:=Finset.exists_max_image l Finset.card k
 have o:P I0:=(Finset.mem_filter.mp hI0_mem).2
 let a:Submodule K (n->K):=
  {carrier:={v | ∀ b ∉ I0,v b=0}
   add_mem':=fun E hb b h=>by simp[E b h,hb b h]
   zero_mem':=fun _ _=>rfl
   smul_mem':=fun c _ E b h=>by simp[E b h]}
 have x:Disjoint a (LinearMap.range T):=by
  rw[Submodule.disjoint_def];exact o
 have A:a⊔LinearMap.range T = ⊤ :=by
  rw[eq_top_iff]
  intro v _
  rw[show v = ∑ b:n,v b • Pi.single b 1 from by
   funext r;simp[Finset.sum_apply,Pi.single_apply]]
  apply Submodule.sum_mem
  intro b _
  apply Submodule.smul_mem
  by_cases hb:b∈I0
  ·exact Submodule.mem_sup_left (fun r p=>by
    have I:r≠b:=fun h=>p (h ▸ hb)
    simp[Pi.single_apply,I])
  ·
   have j: ¬ P (insert b I0):=by
    intro C
    have y:insert b I0∈l:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,C⟩
    have H:=hI0_max (insert b I0) y
    rw[Finset.card_insert_of_notMem hb] at H
    omega
   unfold P at j;push Not at j
   rcases j with ⟨w,g,m,z⟩
   have L:w b≠0:=by
    intro h0
    apply z
    exact o w (fun r p=>by
     by_cases d:r=b
     ·subst d;exact h0
     ·exact g r (by simp[p,d])) m
   let u:n->K:=w-w b • Pi.single b (1:K)
   have N:u∈a:=by
    intro r p
    by_cases d:r=b
    ·subst d;simp[u]
    ·have h0:=g r (by simp[p,d])
     simp[u,h0,d]
   have G:Pi.single b (1:K)=(-(w b)⁻¹ • u)+(w b)⁻¹ • w:=by
    funext r
    simp only[u,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
    by_cases d:r=b
    ·subst d;simp[inv_mul_cancel₀ L]
    ·simp[d]
   rw[G]
   exact Submodule.add_mem_sup (Submodule.smul_mem _ _ N) (Submodule.smul_mem _ _ m)
 have q:=Submodule.finrank_sup_add_finrank_inf_eq a (LinearMap.range T)
 rw[A,x.eq_bot,finrank_top,finrank_bot,add_zero,Module.finrank_pi] at q
 have t:Module.finrank K (LinearMap.range T)=Fintype.card B:=by
  rw[LinearMap.finrank_range_of_inj M,Module.finrank_pi]
 have s:Module.finrank K a=I0.card:=by
  let e:a ≃ₗ[K] (I0->K):=
   {toFun:=fun v i=>v.1 i.1
    invFun:=fun f=>⟨fun b=>if h:b∈I0 then f ⟨b,h⟩ else 0,
     fun b hb=>dif_neg hb⟩
    left_inv:=fun ⟨v,J⟩=> Subtype.ext (funext fun b=>by
     by_cases h:b∈I0
     ·simp[h]
     ·simp[h,(J b h).symm])
    right_inv:=fun f=>funext fun ⟨b,hb⟩=> by simp[hb]
    map_add':=fun _ _=>rfl
    map_smul':=fun _ _=>rfl}
  rw[LinearEquiv.finrank_eq e,Module.finrank_pi,Fintype.card_coe]
 rw[t,s] at q
 exact⟨I0,q.symm,o⟩
noncomputable def uhA {F:Type*} [CommRing F] {wY W_F d m s:ℕ}
  (x0 y0:F) (a:KerDIdx wY W_F d->F) (c:ℕ×ℕ×ℕ×ℕ)
  (b:IL m s):F:=
 let (q2,j2,a2,b2):=c
 ∑ e1:KerDIdx wY W_F d,
  let (k1,r1,b1,a1):=e1.1
  a e1 *
  ∑ a'∈Finset.range (a1+1),
   ∑ b'∈Finset.range (b1+1),
    (Nat.choose a1 a':F)*(x0^2)^(a1-a') *
    ((Nat.choose b1 b':F)*(y0^2)^(b1-b')) *
    (if r1=0 then
     ((ufB m s q2 (k1+j2) (a'+a2) (b'+b2) b:ℕ):F)
     else
     y0*((ufB m s q2 (k1+j2) (a'+a2) (b'+b2) b:ℕ):F) +
     x0*((ufB m s q2 (k1+1+j2) (a'+a2) (b'+b2) b:ℕ):F) +
     ((ufB m s (q2+1) (k1+j2) (a'+a2) (b'+b2) b:ℕ):F))
theorem cMv {F:Type*} [CommRing F] [CharP F 2] {wY W_F d m s:ℕ}
  (T:0<wY) (hd:d<=s) (x0 y0:F) (n:KerDIdx wY W_F d->F)
  (E:ℕ×ℕ×ℕ×ℕ) (S:E.1+E.2.1<=s-d):
  twOrdGE ((∑ A:KerDIdx wY W_F d,locC (n A)*udF x0 y0 A.1)*SI E -
   ∑ g:IL m s,locC (uhA x0 y0 n E g)*SI g.1) m:=by
 have r: ∀ (c:F) (H:LocalPoly F),twOrdGE H m->twOrdGE (locC c*H) m:=fun c H W=>by
  simpa using ulc (unY (locC c)) W
 have I:(∑ A:KerDIdx wY W_F d,locC (n A)*udF x0 y0 A.1)*SI E -
   ∑ g:IL m s,locC (uhA x0 y0 n E g)*SI g.1 =
   ∑ A:KerDIdx wY W_F d,locC (n A) *
    (udF x0 y0 A.1*SI E -
     ∑ g:IL m s,locC (
      let (o,L,l,k):=A.1
      let (u,t,p,q):=E
      ∑ h∈Finset.range (k+1), ∑ j∈Finset.range (l+1),
       (Nat.choose k h:F)*(x0^2)^(k-h) *
       ((Nat.choose l j:F)*(y0^2)^(l-j)) *
       (if L=0 then
        ((ufB m s u (o+t) (h+p) (j+q) g:ℕ):F)
        else
        y0*((ufB m s u (o+t) (h+p) (j+q) g:ℕ):F) +
        x0*((ufB m s u (o+1+t) (h+p) (j+q) g:ℕ):F) +
        ((ufB m s (u+1) (o+t) (h+p) (j+q) g:ℕ):F))) *
      SI g.1):=by
  rw[Finset.sum_mul]
  unfold uhA
  simp only[locC,map_sum,Finset.sum_mul]
  rw[Finset.sum_comm,<- Finset.sum_sub_distrib (G:=LocalPoly F)]
  apply Finset.sum_congr rfl;intro A _
  have D: ∀ x y z:LocalPoly F,x*(y-z)=x*y-x*z:=fun x y z=>
   eq_sub_of_add_eq (G:=LocalPoly F) (by rw[<- mul_add,sub_add_cancel (G:=LocalPoly F)])
  rw[mul_assoc,D];congr 1
  refine(Finset.sum_congr rfl fun g _=> ?_).trans (Finset.mul_sum _ _ _).symm
  simp only[map_mul,map_sum,Finset.mul_sum,Finset.sum_mul,mul_assoc]
 rw[I]
 apply upx;intro A _
 apply r
 rcases A with ⟨⟨o,L,l,k⟩,Q⟩
 rcases E with ⟨u,t,p,q⟩
 dsimp only at S ⊢
 have U:=(uew wY W_F d T o L l k).mp Q
 have v:(locC (x0^2)+ags)^k =
   ∑ h∈Finset.range (k+1),locC ((Nat.choose k h:F)*(x0^2)^(k-h))*ags^h:=by
  rw[add_comm,add_pow (R:=LocalPoly F)];apply Finset.sum_congr rfl;intro h _
  have P:locC (x0^2)^(k-h)*(Nat.choose k h:LocalPoly F) =
    locC ((Nat.choose k h:F)*(x0^2)^(k-h)):=by
   unfold locC;simp only[map_mul,map_pow,map_natCast];ring
  rw[mul_assoc,P];ring
 have w:(locC (y0^2)+localU)^l =
   ∑ j∈Finset.range (l+1),locC ((Nat.choose l j:F)*(y0^2)^(l-j))*localU^j:=by
  rw[add_comm,add_pow (R:=LocalPoly F)];apply Finset.sum_congr rfl;intro j _
  have P:locC (y0^2)^(l-j)*(Nat.choose l j:LocalPoly F) =
    locC ((Nat.choose l j:F)*(y0^2)^(l-j)):=by
   unfold locC;simp only[map_mul,map_pow,map_natCast];ring
  rw[mul_assoc,P];ring
 have B: ∀ (f:ℕ→ℕ->IL m s->LocalPoly F),
   (∑ g:IL m s, ∑ h∈Finset.range (k+1), ∑ j∈Finset.range (l+1),f h j g) =
   ∑ h∈Finset.range (k+1), ∑ j∈Finset.range (l+1), ∑ g:IL m s,f h j g:=by
  intro f;rw[Finset.sum_comm];apply Finset.sum_congr rfl;intro h _;rw[Finset.sum_comm]
 have K:L=0\/L=1:=by omega
 rcases K with rfl | rfl
 ·have J:udF x0 y0 (o,0,l,k)*SI (u,t,p,q) -
    ∑ g:IL m s,locC (
     ∑ h∈Finset.range (k+1), ∑ j∈Finset.range (l+1),
      (Nat.choose k h:F)*(x0^2)^(k-h) *
      ((Nat.choose l j:F)*(y0^2)^(l-j)) *
      ((ufB m s u (o+t) (h+p) (j+q) g:ℕ):F))*SI g.1 =
    ∑ h∈Finset.range (k+1), ∑ j∈Finset.range (l+1),
     locC ((Nat.choose k h:F)*(x0^2)^(k-h) *
      ((Nat.choose l j:F)*(y0^2)^(l-j))) *
     (SI (u,o+t,h+p,j+q) -
      ∑ g:IL m s,locC ((ufB m s u (o+t) (h+p) (j+q) g:ℕ):F) *
       SI g.1):=by
   unfold udF;rw[pow_zero,mul_one,v,w]
   have C:adW^o *
     (∑ h∈Finset.range (k+1),locC ((Nat.choose k h:F)*(x0^2)^(k-h))*ags^h) *
     (∑ j∈Finset.range (l+1),locC ((Nat.choose l j:F)*(y0^2)^(l-j))*localU^j) *
     SI (u,t,p,q) =
     ∑ h∈Finset.range (k+1), ∑ j∈Finset.range (l+1),
      locC ((Nat.choose k h:F)*(x0^2)^(k-h) *
       ((Nat.choose l j:F)*(y0^2)^(l-j))) *
      SI (u,o+t,h+p,j+q):=by
    conv_lhs=>arg 1;arg 1;rw[Finset.mul_sum]
    rw[Finset.sum_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl;intro h _
    conv_lhs=>arg 1;rw[Finset.mul_sum]
    rw[Finset.sum_mul]
    apply Finset.sum_congr rfl;intro j _
    unfold SI locC;simp only[map_mul,pow_add];ring
   rw[C]
   simp_rw[locC,map_sum,Finset.sum_mul]
   rw[B,<- Finset.sum_sub_distrib (G:=LocalPoly F)]
   apply Finset.sum_congr rfl;intro h _
   rw[<- Finset.sum_sub_distrib (G:=LocalPoly F)]
   apply Finset.sum_congr rfl;intro j _
   have D: ∀ x y z:LocalPoly F,x*(y-z)=x*y-x*z:=fun x y z=>
   eq_sub_of_add_eq (G:=LocalPoly F) (by rw[<- mul_add,sub_add_cancel (G:=LocalPoly F)])
   rw[D];congr 1
   refine(Finset.sum_congr rfl fun g _=> ?_).trans (Finset.mul_sum _ _ _).symm
   simp only[map_mul];ring
  simp only[↓reduceIte]
  rw[J]
  apply upx;intro h _;apply upx;intro j _;apply r
  exact u5s m s u (o+t) (h+p) (j+q) (by omega)
 ·have J:udF x0 y0 (o,1,l,k)*SI (u,t,p,q) -
    ∑ g:IL m s,locC (
     ∑ h∈Finset.range (k+1), ∑ j∈Finset.range (l+1),
      (Nat.choose k h:F)*(x0^2)^(k-h) *
      ((Nat.choose l j:F)*(y0^2)^(l-j)) *
      (y0*((ufB m s u (o+t) (h+p) (j+q) g:ℕ):F) +
       x0*((ufB m s u (o+1+t) (h+p) (j+q) g:ℕ):F) +
       ((ufB m s (u+1) (o+t) (h+p) (j+q) g:ℕ):F))) *
     SI g.1 =
    ∑ h∈Finset.range (k+1), ∑ j∈Finset.range (l+1),
     locC ((Nat.choose k h:F)*(x0^2)^(k-h) *
      ((Nat.choose l j:F)*(y0^2)^(l-j))) *
     (locC y0*(SI (u,o+t,h+p,j+q) -
       ∑ g:IL m s,locC ((ufB m s u (o+t) (h+p) (j+q) g:ℕ):F)*SI g.1) +
      locC x0*(SI (u,o+1+t,h+p,j+q) -
       ∑ g:IL m s,locC ((ufB m s u (o+1+t) (h+p) (j+q) g:ℕ):F)*SI g.1) +
      (SI (u+1,o+t,h+p,j+q) -
       ∑ g:IL m s,locC ((ufB m s (u+1) (o+t) (h+p) (j+q) g:ℕ):F)*SI g.1)):=by
   unfold udF;rw[pow_one,v,w]
   have C:adW^o*(locC y0+locC x0*adW+aee) *
     (∑ h∈Finset.range (k+1),locC ((Nat.choose k h:F)*(x0^2)^(k-h))*ags^h) *
     (∑ j∈Finset.range (l+1),locC ((Nat.choose l j:F)*(y0^2)^(l-j))*localU^j) *
     SI (u,t,p,q) =
     ∑ h∈Finset.range (k+1), ∑ j∈Finset.range (l+1),
      locC ((Nat.choose k h:F)*(x0^2)^(k-h) *
       ((Nat.choose l j:F)*(y0^2)^(l-j))) *
      (locC y0*SI (u,o+t,h+p,j+q) +
       locC x0*SI (u,o+1+t,h+p,j+q) +
       SI (u+1,o+t,h+p,j+q)):=by
    conv_lhs=>arg 1;arg 1;rw[Finset.mul_sum]
    rw[Finset.sum_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl;intro h _
    conv_lhs=>arg 1;rw[Finset.mul_sum]
    rw[Finset.sum_mul]
    apply Finset.sum_congr rfl;intro j _
    unfold SI locC;simp only[map_mul,pow_add,pow_succ];ring
   rw[C]
   simp_rw[locC,map_sum,Finset.sum_mul]
   rw[B,<- Finset.sum_sub_distrib (G:=LocalPoly F)]
   apply Finset.sum_congr rfl;intro h _
   rw[<- Finset.sum_sub_distrib (G:=LocalPoly F)]
   apply Finset.sum_congr rfl;intro j _
   have D: ∀ x y z:LocalPoly F,x*(y-z)=x*y-x*z:=fun x y z=>
    eq_sub_of_add_eq (G:=LocalPoly F) (by rw[<- mul_add,sub_add_cancel (G:=LocalPoly F)])
   simp_rw[mul_add,D,Finset.mul_sum]
   have V: ∀ (M N O:IL m s->LocalPoly F),
     (∑ i,M i)+(∑ i,N i)+(∑ i,O i) = ∑ i,(M i+N i+O i):=by
    intro M N O;rw[<- Finset.sum_add_distrib,<- Finset.sum_add_distrib]
   rw[show ∀ a b c d e f:LocalPoly F,(a-d)+(b-e)+(c-f)=(a+b+c)-(d+e+f) by intros;ring]
   refine congrArg₂ (· - ·) rfl ?_
   rw[V];apply Finset.sum_congr rfl;intro g _
   simp only[map_mul,map_add];ring
  simp only[one_ne_zero, ↓reduceIte]
  rw[J]
  apply upx;intro h _;apply upx;intro j _;apply r
  apply uwI
  ·apply uwI
   ·exact r _ _ (u5s m s u (o+t) (h+p) (j+q) (by omega))
   ·exact r _ _ (u5s m s u (o+1+t) (h+p) (j+q) (by omega))
  ·exact u5s m s (u+1) (o+t) (h+p) (j+q) (by omega)
end LocalRing
def yWeightSum (wY W s:ℕ):ℕ:=
 ∑ e∈ulV wY W s,(2*e.2.2.1+e.2.1)
def fwT (wY b r:ℕ):ℕ:=
 let a:=b/(2*wY)
 let c:=b/2+1
 r*((a+1)*c-wY*a*(a+1)/2) +
  (a*(a+1)*c-wY*a*(a+1)*(2*a+1)/3)
def cMD (wY W s:ℕ):ℕ:=
 ∑ k∈Finset.range (s+1),
  ∑ r∈Finset.range 2,
   if k+r<=s then
    let a:=k*(wY-1)+r*wY
    if a<=W then fwT wY (W-a) r
    else 0
   else 0
private lemma mKs (wY c r:ℕ) (I:0<wY):
  let a:=c/(2*wY)
  ∑ b∈Finset.range (a+1),(2*b+r)*((c-2*b*wY)/2+1) =
   fwT wY c r:=by
 intro a
 let d:=c/2+1
 have z: ∀ b∈Finset.range (a+1),
   (2*b+r)*((c-2*b*wY)/2+1)=(2*b+r)*(d-b*wY):=by
  intro b C
  have f:b<=a:=Nat.lt_succ_iff.mp (Finset.mem_range.mp C)
  have E:2*(b*wY)<=c:=by
   have H:b*(2*wY)<=c/(2*wY)*(2*wY):=Nat.mul_le_mul_right _ f
   have A:c/(2*wY)*(2*wY)<=c:=Nat.div_mul_le_self c (2*wY)
   rw[<- mul_assoc,mul_comm 2 b,mul_assoc];exact H.trans A
  have G:(c-2*b*wY)/2=c/2-b*wY:=by
   rw[show 2*b*wY=2*(b*wY) by ring];omega
  have J:b*wY<=c/2:=by omega
  congr 1;dsimp[d];omega
 rw[Finset.sum_congr rfl z]
 have p:(∑ b∈Finset.range (a+1),(2*b+r)*(d-b*wY)) =
   r*(∑ b∈Finset.range (a+1),(d-b*wY)) +
   (∑ b∈Finset.range (a+1),2*b*(d-b*wY)):=by
  rw[Finset.mul_sum,<- Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro b _;ring
 rw[p]
 have l: ∑ b∈Finset.range (a+1),(d-b*wY) =
   (a+1)*d-wY*a*(a+1)/2:=by
  have B:=eia wY c I
  dsimp only at B
  rw[<- B];apply Finset.sum_congr rfl;intro b C
  have f:b<=a:=Nat.lt_succ_iff.mp (Finset.mem_range.mp C)
  have E:2*(b*wY)<=c:=by
   have H:b*(2*wY)<=c/(2*wY)*(2*wY):=Nat.mul_le_mul_right _ f
   have A:c/(2*wY)*(2*wY)<=c:=Nat.div_mul_le_self c (2*wY)
   rw[<- mul_assoc,mul_comm 2 b,mul_assoc];exact H.trans A
  have G:(c-2*b*wY)/2=c/2-b*wY:=by
   rw[show 2*b*wY=2*(b*wY) by ring];omega
  dsimp[d];omega
 have j:a*wY<=d:=by
  have O:2*(a*wY)<=c:=by
   have:=Nat.div_mul_le_self c (2*wY);dsimp[a];rw[<- mul_assoc,mul_comm 2,mul_assoc];exact this
  dsimp[d];omega
 have o: ∑ b∈Finset.range (a+1),2*b*(d-b*wY) =
   a*(a+1)*d-wY*a*(a+1)*(2*a+1)/3:=by
  have e: ∀ n:ℕ,3∣n*(n+1)*(2*n+1):=by
   intro n
   have P:n % 3<3:=Nat.mod_lt n (by norm_num)
   set q:=n/3;set t:=n % 3
   have K:n=3*q+t:=by omega
   rw[K];interval_cases t
   ·exact⟨q*(3*q+1)*(6*q+1),by ring⟩
   ·exact⟨(3*q+1)*(3*q+2)*(2*q+1),by ring⟩
   ·exact⟨(3*q+2)*(q+1)*(6*q+5),by ring⟩
  have y: ∀ n:ℕ,n<=a+1 ->
    (∑ b∈Finset.range n,((2*b*(d-b*wY):ℕ):ℤ)) =
     (((n-1)*n*d:ℕ):ℤ)-(wY:ℤ)*(((n-1)*n*(2*(n-1)+1)/3:ℕ):ℤ):=by
   intro n K
   induction n with
   | zero=>simp
   | succ m ih=>
     rw[Finset.sum_range_succ,ih (by omega)]
     have D:m*wY<=d:=(Nat.mul_le_mul_right wY (by omega:m<=a)).trans j
     have s:m*(m+1)*(2*m+1)/3 =
       (m-1)*m*(2*(m-1)+1)/3+2*m*m:=by
      cases m with
      | zero=>simp
      | succ k=>
        simp only[Nat.add_sub_cancel]
        obtain⟨u,hu⟩:=e k
        obtain⟨v,hv⟩:=e (k+1)
        rw[hu,hv,Nat.mul_div_right _ (by norm_num),Nat.mul_div_right _ (by norm_num)]
        have L:3*v=3*u+6*((k+1)*(k+1)):=by
         rw[<- hu,<- hv];ring
        have A:2*(k+1)*(k+1)=2*((k+1)*(k+1)):=by ring
        rw[A];omega
     rw[Nat.add_sub_cancel,s]
     have x:((2*m*(d-m*wY):ℕ):ℤ)=2*(m:ℤ)*((d:ℤ)-(m:ℤ)*(wY:ℤ)):=by
      rw[Nat.cast_mul,Nat.cast_sub D];push_cast;ring
     rw[x]
     cases m with
     | zero=>simp
     | succ k=>simp only[Nat.add_sub_cancel];push_cast;ring
  have h:wY*a*(a+1)*(2*a+1)/3<=a*(a+1)*d:=by
   cases C:a with
   | zero=>simp
   | succ k=>
     have g:(k+1)*wY<=d:=by rwa [<- C]
     have M:2*(k+1)+1<=3*(k+1):=by omega
     have H:wY*(k+1)*(k+1+1)*(2*(k+1)+1) <=
       3*((k+1)*(k+1+1)*d):=by
      calc
       wY*(k+1)*(k+1+1)*(2*(k+1)+1)
        <= wY*(k+1)*(k+1+1)*(3*(k+1)):=Nat.mul_le_mul_left _ M
       _=3*((k+1)*(k+1+1)*((k+1)*wY)):=by ring
       _<=3*((k+1)*(k+1+1)*d):=by
         exact Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left _ g)
     omega
  have w:wY*a*(a+1)*(2*a+1)/3 =
    wY*(a*(a+1)*(2*a+1)/3):=by
   rw[show wY*a*(a+1)*(2*a+1)=wY*(a*(a+1)*(2*a+1)) by ring]
   exact Nat.mul_div_assoc wY (e a)
  have N:((∑ b∈Finset.range (a+1),2*b*(d-b*wY):ℕ):ℤ) =
    ((a*(a+1)*d-wY*a*(a+1)*(2*a+1)/3:ℕ):ℤ):=by
   rw[Nat.cast_sum,y (a+1) le_rfl,Nat.add_sub_cancel,Nat.cast_sub h,w]
   push_cast;ring
  exact_mod_cast N
 rw[l,o];rfl
theorem mfd (wY W s:ℕ) (g:0<wY):
  yWeightSum wY W s=cMD wY W s:=by
 unfold yWeightSum ulV cMD
 rw[Finset.sum_biUnion]
 ·apply Finset.sum_congr rfl;intro k _
  rw[Finset.sum_biUnion]
  ·apply Finset.sum_congr rfl;intro r _
   by_cases f:k+r<=s
   ·simp only[f, ↓reduceIte]
    by_cases d:k*(wY-1)+r*wY<=W
    ·simp only[d, ↓reduceIte]
     rw[Finset.sum_biUnion]
     ·trans∑b∈Finset.range ((W-(k*(wY-1)+r*wY))/(2*wY)+1),
        (2*b+r)*((W-(k*(wY-1)+r*wY)-2*b*wY)/2+1)
      ·apply Finset.sum_congr rfl;intro b _
       rw[Finset.sum_image]
       ·simp[Finset.sum_const,smul_eq_mul,mul_comm]
       ·intro m _ n _ h;exact(Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2
      ·exact mKs wY (W-(k*(wY-1)+r*wY)) r g
     ·intro o _ p _ e
      dsimp only[Function.onFun];rw[Finset.disjoint_left];intro x a c
      simp only[Finset.mem_image] at a c
      rcases a with ⟨_,_,rfl⟩;rcases c with ⟨_,_,h⟩
      exact e (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1.symm
    ·simp[d]
   ·simp[f]
  ·intro j _ l _ e
   dsimp only[Function.onFun];rw[Finset.disjoint_left];intro x a c
   split_ifs at a<;>[skip;simp at a;simp at a]
   split_ifs at c<;>[skip;simp at c;simp at c]
   simp only[Finset.mem_biUnion,Finset.mem_image] at a c
   rcases a with ⟨_,_,_,_,rfl⟩;rcases c with ⟨_,_,_,_,h⟩
   exact e (Prod.mk.inj (Prod.mk.inj h).2).1.symm
 ·intro q _ t _ e
  dsimp only[Function.onFun];rw[Finset.disjoint_left];intro x a c
  simp only[Finset.mem_biUnion] at a c
  rcases a with ⟨j,_,a⟩;rcases c with ⟨l,_,c⟩
  split_ifs at a<;>[skip;simp at a;simp at a]
  split_ifs at c<;>[skip;simp at c;simp at c]
  simp only[Finset.mem_biUnion,Finset.mem_image] at a c
  rcases a with ⟨_,_,_,_,rfl⟩;rcases c with ⟨_,_,_,_,h⟩
  exact e (Prod.mk.inj h).1.symm
noncomputable def wYZ {F:Type*} [CommRing F] (dy:ℕ) (P:ContactPoly (Polynomial F)):ℕ:=
 P.support.sup fun k=>
  (P.coeff k).support.sup fun j=>
   ((P.coeff k).coeff j).support.sup fun i=>
    (((P.coeff k).coeff j).coeff i).natDegree+dy*j
lemma aQ1 {F:Type*} [CommRing F] (dy D:ℕ) (P:ContactPoly (Polynomial F)):
  wYZ dy P<=D ↔
   ∀ k j i,((P.coeff k).coeff j).coeff i≠0 ->
    (((P.coeff k).coeff j).coeff i).natDegree+dy*j<=D:=by
 unfold wYZ
 simp only[Finset.sup_le_iff,mem_support_iff]
 constructor
 ·intro h k j i a
  have c:(P.coeff k).coeff j≠0:=fun b=>a (by simp[b])
  have d:P.coeff k≠0:=fun b=>c (by simp[b])
  exact h k d j c i a
 ·intro h k _ j _ i a
  exact h k j i a
lemma unG {F:Type*} [CommRing F] {dy D:ℕ} {P:ContactPoly (Polynomial F)}
  (h:wYZ dy P<=D) (k j i:ℕ):
  (((P.coeff k).coeff j).coeff i).natDegree<=D:=by
 by_cases a:((P.coeff k).coeff j).coeff i=0
 ·simp[a]
 ·have:=(aQ1 dy D P).mp h k j i a;omega
theorem bPY {F:Type*} [CommRing F] [IsDomain F] (dy:ℕ) {P Q:ContactPoly (Polynomial F)}
  (hP:P≠0) (hQ:Q≠0):
  wYZ dy (P*Q)=wYZ dy P+wYZ dy Q:=by
 classical
 apply le_antisymm
 ·rw[aQ1]
  intro k j i g
  rw[coeff_mul,um8,um8] at g
  have A:((((P*Q).coeff k).coeff j).coeff i).natDegree+dy*j<=wYZ dy P+wYZ dy Q:=by
   rw[coeff_mul,um8,um8]
   have ww:(∑ x∈Finset.antidiagonal k,((P.coeff x.1*Q.coeff x.2).coeff j).coeff i).natDegree <=
     wYZ dy P+wYZ dy Q-dy*j:=by
    refine(natDegree_sum_le _ _).trans (Finset.sup_le fun x hx=> ?_)
    dsimp only[Function.comp_apply]
    rw[coeff_mul,um8]
    refine(natDegree_sum_le _ _).trans (Finset.sup_le fun y hy=> ?_)
    dsimp only[Function.comp_apply]
    rw[coeff_mul]
    refine(natDegree_sum_le _ _).trans (Finset.sup_le fun z hz=> ?_)
    dsimp only[Function.comp_apply]
    by_cases c:((P.coeff x.1).coeff y.1).coeff z.1*((Q.coeff x.2).coeff y.2).coeff z.2=0
    ·simp[c]
    ·have wt:=(aQ1 dy (wYZ dy P) P).mp le_rfl x.1 y.1 z.1 (left_ne_zero_of_mul c)
     have wu:=(aQ1 dy (wYZ dy Q) Q).mp le_rfl x.2 y.2 z.2 (right_ne_zero_of_mul c)
     have K:y.1+y.2=j:=Finset.mem_antidiagonal.mp hy
     have wv:(((P.coeff x.1).coeff y.1).coeff z.1*((Q.coeff x.2).coeff y.2).coeff z.2).natDegree <=
       (((P.coeff x.1).coeff y.1).coeff z.1).natDegree+(((Q.coeff x.2).coeff y.2).coeff z.2).natDegree:=
      natDegree_mul_le
     have:dy*j=dy*y.1+dy*y.2:=by rw[<- K];ring
     omega
   obtain⟨x,_,hne1⟩:=Finset.exists_ne_zero_of_sum_ne_zero g
   rw[coeff_mul,um8] at hne1
   obtain⟨y,hy,hne2⟩:=Finset.exists_ne_zero_of_sum_ne_zero hne1
   rw[coeff_mul] at hne2
   obtain⟨z,_,hne3⟩:=Finset.exists_ne_zero_of_sum_ne_zero hne2
   have wt:=(aQ1 dy (wYZ dy P) P).mp le_rfl x.1 y.1 z.1 (left_ne_zero_of_mul hne3)
   have wu:=(aQ1 dy (wYZ dy Q) Q).mp le_rfl x.2 y.2 z.2 (right_ne_zero_of_mul hne3)
   have K:y.1+y.2=j:=Finset.mem_antidiagonal.mp hy
   have:dy*j=dy*y.1+dy*y.2:=by rw[<- K];ring
   omega
  exact A
 ·
  let f (R:ContactPoly (Polynomial F)):Finset (ℕ×ℕ×ℕ×ℕ):=
   R.support.biUnion fun k=>
    (R.coeff k).support.biUnion fun j=>
     ((R.coeff k).coeff j).support.biUnion fun i=>
      (((R.coeff k).coeff j).coeff i).support.image fun t=>(k,j,i,t)
  have a: ∀ (R:ContactPoly (Polynomial F)) (k j i t:ℕ),
    (k,j,i,t)∈f R↔(((R.coeff k).coeff j).coeff i).coeff t≠0:=by
   intro R k j i t
   simp only[f,Finset.mem_biUnion,Finset.mem_image,mem_support_iff,Prod.mk.injEq]
   constructor
   ·rintro⟨k',_,j',_,i',_,t',ht',rfl,rfl,rfl,rfl⟩;exact ht'
   ·intro ht
    have N:((R.coeff k).coeff j).coeff i≠0:=fun h=>ht (by simp[h])
    have K:(R.coeff k).coeff j≠0:=fun h=>N (by simp[h])
    have hk:R.coeff k≠0:=fun h=>K (by simp[h])
    exact⟨k,hk,j,K,i,N,t,ht,rfl,rfl,rfl,rfl⟩
  have V: ∀ (R:ContactPoly (Polynomial F)),R≠0->(f R).Nonempty:=by
   intro R hR
   obtain⟨k,hk⟩:=Polynomial.support_nonempty.mpr hR
   obtain⟨j,K⟩:=Polynomial.support_nonempty.mpr (mem_support_iff.mp hk)
   obtain⟨i,N⟩:=Polynomial.support_nonempty.mpr (mem_support_iff.mp K)
   obtain⟨t,ht⟩:=Polynomial.support_nonempty.mpr (mem_support_iff.mp N)
   exact⟨(k,j,i,t),(a R k j i t).mpr (mem_support_iff.mp ht)⟩
  let m (p:ℕ×ℕ×ℕ×ℕ):ℕ×ₗ ℕ×ₗ ℕ×ₗ ℕ:=
   toLex (p.2.2.2+dy*p.2.1,toLex (p.1,toLex (p.2.1,p.2.2.1)))
  obtain⟨pM,hpM_mem,hpM_max⟩:=Finset.exists_max_image (f P) m (V P hP)
  obtain⟨qM,hqM_mem,hqM_max⟩:=Finset.exists_max_image (f Q) m (V Q hQ)
  have wl:wYZ dy P=pM.2.2.2+dy*pM.2.1:=by
   apply le_antisymm
   ·rw[aQ1];intro k j i N
    have b:=leadingCoeff_ne_zero.mpr N
    have wf:=hpM_max (k,j,i,(((P.coeff k).coeff j).coeff i).natDegree) ((a P _ _ _ _).mpr b)
    exact(Prod.Lex.le_iff.mp wf).elim le_of_lt (fun h=>h.1.le)
   ·have q:=(a P _ _ _ _).mp hpM_mem
    have n:((P.coeff pM.1).coeff pM.2.1).coeff pM.2.2.1≠0:=fun h=>q (by simp[h])
    have D:=le_natDegree_of_ne_zero q
    have E:=(aQ1 dy (wYZ dy P) P).mp le_rfl pM.1 pM.2.1 pM.2.2.1 n
    exact(Nat.add_le_add_right D _).trans E
  have wm:wYZ dy Q=qM.2.2.2+dy*qM.2.1:=by
   apply le_antisymm
   ·rw[aQ1];intro k j i N
    have b:=leadingCoeff_ne_zero.mpr N
    have wf:=hqM_max (k,j,i,(((Q.coeff k).coeff j).coeff i).natDegree) ((a Q _ _ _ _).mpr b)
    exact(Prod.Lex.le_iff.mp wf).elim le_of_lt (fun h=>h.1.le)
   ·have r:=(a Q _ _ _ _).mp hqM_mem
    have n:((Q.coeff qM.1).coeff qM.2.1).coeff qM.2.2.1≠0:=fun h=>r (by simp[h])
    have D:=le_natDegree_of_ne_zero r
    have E:=(aQ1 dy (wYZ dy Q) Q).mp le_rfl qM.1 qM.2.1 qM.2.2.1 n
    exact(Nat.add_le_add_right D _).trans E
  have l: ∀ W k2 s u O S L M,
    W+k2=pM.1+qM.1->s+u=pM.2.1+qM.2.1 ->
    O+S=pM.2.2.1+qM.2.2.1->L+M=pM.2.2.2+qM.2.2.2 ->
    (((P.coeff W).coeff s).coeff O).coeff L*(((Q.coeff k2).coeff u).coeff S).coeff M≠0 ->
    (W,s,O,L)=pM/\(k2,u,S,M)=qM:=by
   intro W k2 s u O S L M hk K N ht c
   have T:=hpM_max (W,s,O,L) ((a P _ _ _ _).mpr (left_ne_zero_of_mul c))
   have U:=hqM_max (k2,u,S,M) ((a Q _ _ _ _).mpr (right_ne_zero_of_mul c))
   have wz:L+dy*s<=pM.2.2.2+dy*pM.2.1:=
    (Prod.Lex.le_iff.mp T).elim le_of_lt (fun h=>h.1.le)
   have wA:M+dy*u<=qM.2.2.2+dy*qM.2.1:=
    (Prod.Lex.le_iff.mp U).elim le_of_lt (fun h=>h.1.le)
   have wx:(L+dy*s)+(M+dy*u)=(pM.2.2.2+dy*pM.2.1)+(qM.2.2.2+dy*qM.2.1):=by
    have:(L+M)+dy*(s+u)=(pM.2.2.2+qM.2.2.2)+dy*(pM.2.1+qM.2.1):=by rw[ht,K]
    linarith
   have wi:L+dy*s=pM.2.2.2+dy*pM.2.1:=by omega
   have wj:M+dy*u=qM.2.2.2+dy*qM.2.1:=by omega
   have G:toLex (W,toLex (s,O))<=toLex (pM.1,toLex (pM.2.1,pM.2.2.1)):=by
    rcases Prod.Lex.le_iff.mp T with b | ⟨_,v⟩
    ·exfalso;dsimp[m] at b;omega
    ·exact v
   have I:toLex (k2,toLex (u,S))<=toLex (qM.1,toLex (qM.2.1,qM.2.2.1)):=by
    rcases Prod.Lex.le_iff.mp U with b | ⟨_,v⟩
    ·exfalso;dsimp[m] at b;omega
    ·exact v
   have wr:W<=pM.1:=(Prod.Lex.le_iff.mp G).elim le_of_lt (fun h=>h.1.le)
   have ws:k2<=qM.1:=(Prod.Lex.le_iff.mp I).elim le_of_lt (fun h=>h.1.le)
   have wd:W=pM.1:=by omega
   have we:k2=qM.1:=by omega
   have H:toLex (s,O)<=toLex (pM.2.1,pM.2.2.1):=by
    rcases Prod.Lex.le_iff.mp G with b | ⟨_,v⟩
    ·exfalso;simp at b;omega
    ·exact v
   have J:toLex (u,S)<=toLex (qM.2.1,qM.2.2.1):=by
    rcases Prod.Lex.le_iff.mp I with b | ⟨_,v⟩
    ·exfalso;simp at b;omega
    ·exact v
   have wp:s<=pM.2.1:=(Prod.Lex.le_iff.mp H).elim le_of_lt (fun h=>h.1.le)
   have wq:u<=qM.2.1:=(Prod.Lex.le_iff.mp J).elim le_of_lt (fun h=>h.1.le)
   have B:s=pM.2.1:=by omega
   have C:u=qM.2.1:=by omega
   have wn:O<=pM.2.2.1:=by
    rcases Prod.Lex.le_iff.mp H with b | ⟨_,v⟩
    ·exfalso;simp at b;omega
    ·exact v
   have wo:S<=qM.2.2.1:=by
    rcases Prod.Lex.le_iff.mp J with b | ⟨_,v⟩
    ·exfalso;simp at b;omega
    ·exact v
   have wa:O=pM.2.2.1:=by omega
   have wb:S=qM.2.2.1:=by omega
   have wg:L=pM.2.2.2:=by rw[B] at wi;omega
   have wh:M=qM.2.2.2:=by rw[C] at wj;omega
   exact⟨Prod.ext wd (Prod.ext B (Prod.ext wa wg)),
    Prod.ext we (Prod.ext C (Prod.ext wb wh))⟩
  have d:
    ((((P*Q).coeff (pM.1+qM.1)).coeff (pM.2.1+qM.2.1)).coeff (pM.2.2.1+qM.2.2.1)).coeff
     (pM.2.2.2+qM.2.2.2)≠0:=by
   rw[coeff_mul,um8,um8,um8]
   rw[Finset.sum_eq_single (pM.1,qM.1)]
   ·rw[coeff_mul,um8,um8]
    rw[Finset.sum_eq_single (pM.2.1,qM.2.1)]
    ·rw[coeff_mul,um8]
     rw[Finset.sum_eq_single (pM.2.2.1,qM.2.2.1)]
     ·rw[coeff_mul]
      rw[Finset.sum_eq_single (pM.2.2.2,qM.2.2.2)]
      ·exact mul_ne_zero ((a P _ _ _ _).mp hpM_mem) ((a Q _ _ _ _).mp hqM_mem)
      ·intro w hw g
       by_contra o
       have:=l pM.1 qM.1 pM.2.1 qM.2.1 pM.2.2.1 qM.2.2.1 w.1 w.2
        rfl rfl rfl (Finset.mem_antidiagonal.mp hw) o
       exact g (Prod.ext (congrArg (fun t=>t.2.2.2) this.1) (congrArg (fun t=>t.2.2.2) this.2))
      ·intro e;simp at e
     ·intro x hx g
      rw[coeff_mul];apply Finset.sum_eq_zero;intro w hw
      by_contra o
      have:=l pM.1 qM.1 pM.2.1 qM.2.1 x.1 x.2 w.1 w.2
       rfl rfl (Finset.mem_antidiagonal.mp hx) (Finset.mem_antidiagonal.mp hw) o
      exact g (Prod.ext (congrArg (fun t=>t.2.2.1) this.1) (congrArg (fun t=>t.2.2.1) this.2))
     ·intro e;simp at e
    ·intro y hy g
     rw[coeff_mul,um8];apply Finset.sum_eq_zero;intro x hx
     rw[coeff_mul];apply Finset.sum_eq_zero;intro w hw
     by_contra o
     have:=l pM.1 qM.1 y.1 y.2 x.1 x.2 w.1 w.2
      rfl (Finset.mem_antidiagonal.mp hy) (Finset.mem_antidiagonal.mp hx) (Finset.mem_antidiagonal.mp hw) o
     exact g (Prod.ext (congrArg (fun t=>t.2.1) this.1) (congrArg (fun t=>t.2.1) this.2))
    ·intro e;simp at e
   ·intro z hz g
    rw[coeff_mul,um8,um8];apply Finset.sum_eq_zero;intro y hy
    rw[coeff_mul,um8];apply Finset.sum_eq_zero;intro x hx
    rw[coeff_mul];apply Finset.sum_eq_zero;intro w hw
    by_contra o
    have:=l z.1 z.2 y.1 y.2 x.1 x.2 w.1 w.2
     (Finset.mem_antidiagonal.mp hz) (Finset.mem_antidiagonal.mp hy)
     (Finset.mem_antidiagonal.mp hx) (Finset.mem_antidiagonal.mp hw) o
    exact g (Prod.ext (congrArg (fun t=>t.1) this.1) (congrArg (fun t=>t.1) this.2))
   ·intro e;simp at e
  have wc:(((P*Q).coeff (pM.1+qM.1)).coeff (pM.2.1+qM.2.1)).coeff (pM.2.2.1+qM.2.2.1)≠0:=
   fun h0=>d (by simp[h0])
  have wk:pM.2.2.2+qM.2.2.2 <=
    ((((P*Q).coeff (pM.1+qM.1)).coeff (pM.2.1+qM.2.1)).coeff (pM.2.2.1+qM.2.2.1)).natDegree:=
   le_natDegree_of_ne_zero d
  have wy:=(aQ1 dy (wYZ dy (P*Q)) (P*Q)).mp le_rfl
   (pM.1+qM.1) (pM.2.1+qM.2.1) (pM.2.2.1+qM.2.2.1) wc
  rw[wl,wm]
  have:dy*(pM.2.1+qM.2.1)=dy*pM.2.1+dy*qM.2.1:=by ring
  omega
theorem leL {F:Type*} [CommRing F] [IsDomain F] {D_ZF:ℕ}
  {Q H:ContactPoly (Polynomial F)}
  (g:Q.map (Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.compRingHom (X^2))))=H^2)
  (l:wYZ 1 Q<=D_ZF):
  wYZ 2 H<=D_ZF:=by
 by_cases d:H=0
 ·subst d;simp[wYZ]
 ·have c:wYZ 2 (H^2)=2*wYZ 2 H:=by
   rw[sq,bPY 2 d d];omega
  have e:wYZ 2 (Q.map (Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.compRingHom (X^2)))))<=2*D_ZF:=by
   rw[aQ1]
   intro k j i b
   simp only[coe_mapRingHom,coeff_map,coe_compRingHom] at b ⊢
   have a:((Q.coeff k).coeff j).coeff i≠0:=by
    intro h;exact b (by rw[h,zero_comp])
   have m:=(aQ1 1 D_ZF Q).mp l k j i a
   have f:(((Q.coeff k).coeff j).coeff i |>.comp (X^2)).natDegree <=
     2*(((Q.coeff k).coeff j).coeff i).natDegree:=
    natDegree_comp_le.trans ((Nat.mul_le_mul_left _ (natDegree_X_pow_le 2)).trans (by omega))
   omega
  rw[g,c] at e
  omega
lemma egW {F:Type*} [Field F] {wY W s m dy:ℕ} (v:1<=wY)
  (x0:F) (y0:Polynomial F) (o:y0.natDegree<=dy)
  (e:KerDIdx wY W s) (f:IL m s):
  (ugP m s (C x0) y0 e.1 f).natDegree<=dy*(2*e.1.2.2.1+e.1.2.1):=by
 rcases e with ⟨⟨k,r,b,a⟩,t⟩
 have p:=(uew wY W s (by omega) k r b a).mp t
 unfold ugP
 refine(natDegree_sum_le _ _).trans (Finset.sup_le fun d _=> ?_)
 refine(natDegree_sum_le _ _).trans (Finset.sup_le fun c l=> ?_)
 have h:c<=b:=Nat.lt_succ_iff.mp (Finset.mem_range.mp l)
 have j:(((Nat.choose a d:Polynomial F)*(C x0^2)^(a-d))).natDegree=0:=by
  have:(Nat.choose a d:Polynomial F)*(C x0^2)^(a-d) =
    C ((Nat.choose a d:F)*(x0^2)^(a-d)):=by simp
  rw[this,natDegree_C]
 have q:((Nat.choose b c:Polynomial F)*(y0^2)^(b-c)).natDegree<=2*dy*(b-c):=by
  calc
   _<=(Nat.choose b c:Polynomial F).natDegree+((y0^2)^(b-c)).natDegree:=
      natDegree_mul_le
   _<=0+(b-c)*(y0^2).natDegree:=by
      rw[natDegree_natCast];exact Nat.add_le_add_left natDegree_pow_le 0
   _<=(b-c)*(2*dy):=by
      rw[zero_add];exact Nat.mul_le_mul_left _ (natDegree_pow_le.trans (by omega))
   _=2*dy*(b-c):=by ring
 have g:(if r=0 then
    ((ufB m s 0 k d c f:ℕ):Polynomial F)
    else
    y0*((ufB m s 0 k d c f:ℕ):Polynomial F) +
    C x0*((ufB m s 0 (k+1) d c f:ℕ):Polynomial F) +
    ((ufB m s 1 k d c f:ℕ):Polynomial F)).natDegree<=dy*r:=by
  split_ifs with u
  ·simp[natDegree_natCast]
  ·have n:r=1:=by omega
   subst n;rw[mul_one]
   refine(natDegree_add_le _ _).trans (max_le ?_ (by simp[natDegree_natCast]))
   refine(natDegree_add_le _ _).trans (max_le ?_ ?_)
   ·exact natDegree_mul_le.trans (by simp[natDegree_natCast,o])
   ·exact natDegree_mul_le.trans (by simp[natDegree_C,natDegree_natCast])
 calc
  _<=((Nat.choose a d:Polynomial F)*(C x0^2)^(a-d) *
      ((Nat.choose b c:Polynomial F)*(y0^2)^(b-c))).natDegree+dy*r:=
     natDegree_mul_le.trans (Nat.add_le_add_left g _)
  _<=(0+2*dy*(b-c))+dy*r:=
     Nat.add_le_add_right (natDegree_mul_le.trans (by rw[j];exact Nat.add_le_add_left q 0)) _
  _<=dy*(2*b+r):=by
    rw[zero_add,mul_add,show dy*(2*b)=2*dy*b by ring]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left (2*dy) (Nat.sub_le b c)) _
lemma cLd {F:Type*} [CommRing F] [CharP F 2] {wY W s dy D:ℕ} (g:0<wY)
  (c:KerDIdx wY W s->Polynomial F)
  (l:wYZ dy (∑ e:KerDIdx wY W s,cC (c e)*ucS e.1)<=D):
  ∀ e:KerDIdx wY W s,c e≠0->(c e).natDegree+dy*(2*e.1.2.2.1+e.1.2.1)<=D:=by
 intro ⟨⟨k,r,b,a⟩,h⟩ j
 have q:=((uew wY W s g k r b a).mp h).1
 rcases(show r=0\/r=1 by omega) with rfl | rfl
 ·have d:(((∑ e:KerDIdx wY W s,cC (c e)*ucS e.1).coeff k).coeff (2*b)).coeff (2*a) =
    c ⟨(k,0,b,a),h⟩:=by
   rw[uha g];simp[h]
  have f:=(aQ1 dy D _).mp l k (2*b) (2*a) (d.symm ▸ j)
  rw[d] at f;simpa using f
 ·have d:(((∑ e:KerDIdx wY W s,cC (c e)*ucS e.1).coeff k).coeff (2*b+1)).coeff (2*a) =
    c ⟨(k,1,b,a),h⟩:=by
   rw[uha g]
   have m:(2*b+1) % 2=1:=by omega
   have n:(2*a) % 2=0:=by omega
   have o:(2*b+1)/2=b:=by omega
   have p:(2*a)/2=a:=by omega
   simp[m,n,o,p,h]
  have f:=(aQ1 dy D _).mp l k (2*b+1) (2*a) (d.symm ▸ j)
  rw[d] at f;simpa using f
lemma ft3 {F:Type*} [Field F] {wY W_F d m s dy D_ZF:ℕ} (B:1<=wY)
  (x0:F) (y0:Polynomial F) (w:y0.natDegree<=dy)
  (a:KerDIdx wY W_F d->Polynomial F)
  (j: ∀ l,a l≠0->(a l).natDegree+dy*(2*l.1.2.2.1+l.1.2.1)<=D_ZF)
  (e:ℕ×ℕ×ℕ×ℕ) (g:IL m s):
  (uhA (C x0) y0 a e g).natDegree<=D_ZF:=by
 unfold uhA
 refine(natDegree_sum_le _ _).trans (Finset.sup_le fun l _=> ?_)
 by_cases x:a l=0
 ·simp[x]
 ·rcases l with ⟨⟨o,k,b,h⟩,p⟩
  have y:=(uew wY W_F d (by omega) o k b h).mp p
  have q:=j ⟨(o,k,b,h),p⟩ x
  dsimp only at q
  refine natDegree_mul_le.trans ((Nat.add_le_add_left ?_ _).trans q)
  refine(natDegree_sum_le _ _).trans (Finset.sup_le fun f _=> ?_)
  refine(natDegree_sum_le _ _).trans (Finset.sup_le fun c u=> ?_)
  have r:c<=b:=Nat.lt_succ_iff.mp (Finset.mem_range.mp u)
  have t:(((Nat.choose h f:Polynomial F)*(C x0^2)^(h-f))).natDegree=0:=by
   have:(Nat.choose h f:Polynomial F)*(C x0^2)^(h-f) =
     C ((Nat.choose h f:F)*(x0^2)^(h-f)):=by simp
   rw[this,natDegree_C]
  have z:((Nat.choose b c:Polynomial F)*(y0^2)^(b-c)).natDegree<=2*dy*(b-c):=by
   calc
    _<=(Nat.choose b c:Polynomial F).natDegree+((y0^2)^(b-c)).natDegree:=natDegree_mul_le
    _<=0+(b-c)*(y0^2).natDegree:=by rw[natDegree_natCast];exact Nat.add_le_add_left natDegree_pow_le 0
    _<=(b-c)*(2*dy):=by rw[zero_add];exact Nat.mul_le_mul_left _ (natDegree_pow_le.trans (by omega))
    _=2*dy*(b-c):=by ring
  have n:(if k=0 then
     ((ufB m s e.1 (o+e.2.1) (f+e.2.2.1) (c+e.2.2.2) g:ℕ):Polynomial F)
     else
     y0*((ufB m s e.1 (o+e.2.1) (f+e.2.2.1) (c+e.2.2.2) g:ℕ):Polynomial F) +
     C x0*((ufB m s e.1 (o+1+e.2.1) (f+e.2.2.1) (c+e.2.2.2) g:ℕ):Polynomial F) +
     ((ufB m s (e.1+1) (o+e.2.1) (f+e.2.2.1) (c+e.2.2.2) g:ℕ):Polynomial F)).natDegree
     <= dy*k:=by
   split_ifs with A
   ·simp[natDegree_natCast]
   ·have v:k=1:=by omega
    subst v;rw[mul_one]
    refine(natDegree_add_le _ _).trans (max_le ?_ (by simp[natDegree_natCast]))
    refine(natDegree_add_le _ _).trans (max_le ?_ ?_)
    ·exact natDegree_mul_le.trans (by simp[natDegree_natCast,w])
    ·exact natDegree_mul_le.trans (by simp[natDegree_C,natDegree_natCast])
  calc
   _<=((Nat.choose h f:Polynomial F)*(C x0^2)^(h-f) *
       ((Nat.choose b c:Polynomial F)*(y0^2)^(b-c))).natDegree+dy*k:=
      natDegree_mul_le.trans (Nat.add_le_add_left n _)
   _<=(0+2*dy*(b-c))+dy*k:=
      Nat.add_le_add_right (natDegree_mul_le.trans (by rw[t];exact Nat.add_le_add_left z 0)) _
   _<=dy*(2*b+k):=by
     rw[zero_add,mul_add,show dy*(2*b)=2*dy*b by ring]
     exact Nat.add_le_add_right (Nat.mul_le_mul_left (2*dy) (Nat.sub_le b c)) _
lemma u9H {F:Type*} [CommRing F] [CharP F 2] {wY W s dy D:ℕ} (p:0<wY)
  (c:KerDIdx wY W s->Polynomial F)
  (l: ∀ e:KerDIdx wY W s,c e≠0->(c e).natDegree+dy*(2*e.1.2.2.1+e.1.2.1)<=D):
  wYZ dy (∑ e:KerDIdx wY W s,cC (c e)*ucS e.1)<=D:=by
 rw[aQ1]
 intro k j i a
 rw[uha p] at a ⊢
 by_cases d:j % 2=0/\i % 2=0
 ·simp only[d,and_self, ↓reduceIte] at a ⊢
  split_ifs at a ⊢ with m
  ·have b:=l ⟨(k,0,j/2,i/2),m⟩ a
   dsimp only at b
   have h:2*(j/2)+0=j:=by omega
   rw[h] at b;exact b
  ·exact absurd rfl a
 ·simp only[d, ↓reduceIte] at a ⊢
  by_cases g:j % 2=1/\i % 2=0
  ·simp only[g,and_self, ↓reduceIte] at a ⊢
   split_ifs at a ⊢ with n
   ·have b:=l ⟨(k,1,j/2,i/2),n⟩ a
    dsimp only at b
    have h:2*(j/2)+1=j:=by omega
    rw[h] at b;exact b
   ·exact absurd rfl a
  ·simp only[g, ↓reduceIte] at a ⊢
   by_cases f:j % 2=0/\i % 2=1/\0<k
   ·simp only[f,and_self, ↓reduceIte] at a ⊢
    split_ifs at a ⊢ with o
    ·have b:=l ⟨(k-1,1,j/2,i/2),o⟩ a
     dsimp only at b
     have h:j<=2*(j/2)+1:=by omega
     nlinarith
    ·exact absurd rfl a
   ·simp only[f, ↓reduceIte] at a;exact absurd rfl a
theorem uCBi {F ι:Type*} [Field F] [CharP F 2] [Fintype ι]
  (x:ι->F) (y:ι->Polynomial F) {dy wY W0 s0 m0 D_ZF:ℕ}
  (S:1<=wY) (hy: ∀ i,(y i).natDegree<=dy)
  (u:dy*(W0/wY)<=D_ZF)
  (E:Fintype.card ι*rankKerD m0 s0*(D_ZF+1)+dy*yWeightSum wY W0 s0 <
   udw wY W0 s0*(D_ZF+1)):
  ∃ (Q:ContactPoly (Polynomial F)) (f_coord:KerDIdx wY W0 s0->Polynomial F),
   Q = ∑ e:KerDIdx wY W0 s0,cC (f_coord e)*ucS e.1 /\
   Q≠0/\contactDeriv Q=0/\Q.natDegree<=s0/\wdeg wY Q<=W0 /\
   wYZ dy Q<=D_ZF /\
   (∀ e:KerDIdx wY W0 s0,(f_coord e).natDegree+dy*(2*e.1.2.2.1+e.1.2.1)<=D_ZF) /\
   ∀ i:ι,twOrdGE (∑ e:KerDIdx wY W0 s0,locC (f_coord e)*udF (C (x i)) (y i) e.1) m0:=by
 classical
 let o (e:KerDIdx wY W0 s0):ℕ:=D_ZF+1-dy*(2*e.1.2.2.1+e.1.2.1)
 have m: ∀ e:KerDIdx wY W0 s0,dy*(2*e.1.2.2.1+e.1.2.1)<=D_ZF:=by
  intro ⟨⟨k,r,b,a⟩,q⟩
  have n:=(uew wY W0 s0 (by omega) k r b a).mp q
  have B:(2*b+r)*wY<=W0:=by nlinarith only[n.2.2]
  have D:2*b+r<=W0/wY:=(Nat.le_div_iff_mul_le (by omega:0<wY)).mpr B
  exact(Nat.mul_le_mul_left dy D).trans u
 let I:=Σ e:KerDIdx wY W0 s0,Fin (o e)
 let J:=ι×IL m0 s0×Fin (D_ZF+1)
 let d (v:I->F) (e:KerDIdx wY W0 s0):Polynomial F:=
  ∑ t:Fin (o e),C (v ⟨e,t⟩)*X^t.val
 let L:(I->F)→ₗ[F] (J->F):=
  {toFun:=fun v j=>
    let (i,f,t):=j
    (∑ e:KerDIdx wY W0 s0,d v e*ugP m0 s0 (C (x i)) (y i) e.1 f).coeff t.val
   map_add':=by
    intro v1 v2;funext ⟨i,f,t⟩
    have hc: ∀ e,d (v1+v2) e=d v1 e+d v2 e:=fun e=>by
     dsimp only[d];rw[<- Finset.sum_add_distrib]
     apply Finset.sum_congr rfl;intro t' _;rw[Pi.add_apply,map_add,add_mul]
    simp only[hc,add_mul,Finset.sum_add_distrib,coeff_add,udi,Pi.add_apply]
   map_smul':=by
    intro a v;funext ⟨i,f,t⟩
    have hc: ∀ e,d (a • v) e=C a*d v e:=fun e=>by
     dsimp only[d];rw[Finset.mul_sum]
     apply Finset.sum_congr rfl;intro t' _;rw[Pi.smul_apply,smul_eq_mul,map_mul,mul_assoc]
    simp only[hc,mul_assoc,<- Finset.mul_sum,udi,coeff_C_mul,Pi.smul_apply,
     smul_eq_mul,RingHom.id_apply]}
 have w:Fintype.card J<Fintype.card I:=by
  have W:Fintype.card I+dy*yWeightSum wY W0 s0=udw wY W0 s0*(D_ZF+1):=by
   simp only[I,Fintype.card_sigma,Fintype.card_fin]
   have s:dy*yWeightSum wY W0 s0 = ∑ e:KerDIdx wY W0 s0,dy*(2*e.1.2.2.1+e.1.2.1):=by
    unfold yWeightSum;rw[Finset.mul_sum,<- Finset.sum_coe_sort]
   rw[s,<- Finset.sum_add_distrib]
   trans∑_e:KerDIdx wY W0 s0,(D_ZF+1)
   ·apply Finset.sum_congr rfl;intro e _
    have wb:=m e
    dsimp[o];omega
   ·rw[Finset.sum_const,Finset.card_univ,smul_eq_mul,u3u wY W0 s0 (by omega)]
  simp only[J,Fintype.card_prod,Fintype.card_fin,u3v m0 s0,<- mul_assoc]
  omega
 obtain⟨v,hv_ne,hLv⟩:=cLo L w
 let Q:ContactPoly (Polynomial F):= ∑ e:KerDIdx wY W0 s0,cC (d v e)*ucS e.1
 have M:Q≠0:=by
  intro K;apply hv_ne;funext ⟨e,t⟩
  have wa:d v e=0:=by
   rcases e with ⟨⟨k,r,b,a⟩,q⟩
   have hr:=((uew wY W0 s0 (by omega) k r b a).mp q).1
   rcases(show r=0\/r=1 by omega) with rfl | rfl
   ·have h:=congrArg (fun P:ContactPoly (Polynomial F)=>((P.coeff k).coeff (2*b)).coeff (2*a)) K
    dsimp only[Q] at h;rw[uha (by omega),coeff_zero,coeff_zero,coeff_zero] at h
    simpa [q] using h
   ·have h:=congrArg (fun P:ContactPoly (Polynomial F)=>((P.coeff k).coeff (2*b+1)).coeff (2*a)) K
    dsimp only[Q] at h;rw[uha (by omega),coeff_zero,coeff_zero,coeff_zero] at h
    have B:(2*b+1) % 2=1:=by omega
    have D:(2*a) % 2=0:=by omega
    have T:(2*b+1)/2=b:=by omega
    have U:(2*a)/2=a:=by omega
    simpa [B,D,T,U,q] using h
  have z:=congrArg (fun p:Polynomial F=>p.coeff t.val) wa
  dsimp only[d] at z;rw[udi,coeff_zero,Finset.sum_eq_single t] at z
  ·simpa [coeff_C_mul,coeff_X_pow] using z
  ·intro t' _ wd;have:t'.val≠t.val:=fun h=>wd (Fin.ext h)
   simp[coeff_C_mul,coeff_X_pow,this.symm]
  ·intro h;exact absurd (Finset.mem_univ _) h
 have l:contactDeriv Q=0/\Q.natDegree<=s0/\wdeg wY Q<=W0:=by
  refine(upr S Q).mpr ⟨d v,rfl, ?_⟩
  intro c' N;funext ⟨⟨k,r,b,a⟩,q⟩
  have hr:=((uew wY W0 s0 (by omega) k r b a).mp q).1
  rcases(show r=0\/r=1 by omega) with rfl | rfl
  ·have h:=congrArg (fun P:ContactPoly (Polynomial F)=>((P.coeff k).coeff (2*b)).coeff (2*a)) N
   dsimp only[Q] at h;rw[uha (by omega),uha (by omega)] at h
   simpa [q] using h.symm
  ·have h:=congrArg (fun P:ContactPoly (Polynomial F)=>((P.coeff k).coeff (2*b+1)).coeff (2*a)) N
   dsimp only[Q] at h;rw[uha (by omega),uha (by omega)] at h
   have B:(2*b+1) % 2=1:=by omega
   have D:(2*a) % 2=0:=by omega
   have T:(2*b+1)/2=b:=by omega
   have U:(2*a)/2=a:=by omega
   simpa [B,D,T,U,q] using h.symm
 have g: ∀ e:KerDIdx wY W0 s0,(d v e).natDegree+dy*(2*e.1.2.2.1+e.1.2.1)<=D_ZF:=by
  intro e
  have wb:=m e
  have O:(d v e).natDegree<=D_ZF-dy*(2*e.1.2.2.1+e.1.2.1):=by
   refine(natDegree_sum_le _ _).trans (Finset.sup_le fun t _=> ?_)
   have z:=t.isLt;dsimp[o] at z
   exact(natDegree_C_mul_X_pow_le _ _).trans (by omega)
  omega
 have we:wYZ dy Q<=D_ZF:=u9H (by omega) (d v) (fun e _=>g e)
 refine⟨Q,d v,rfl,M,l.1,l.2.1,l.2.2,we,g, ?_⟩
 intro i
 have H: ∀ f:IL m0 s0,
   (∑ e:KerDIdx wY W0 s0,d v e*ugP m0 s0 (C (x i)) (y i) e.1 f)=0:=by
  intro f
  have O:(∑ e:KerDIdx wY W0 s0,d v e*ugP m0 s0 (C (x i)) (y i) e.1 f).natDegree<=D_ZF:=by
   refine(natDegree_sum_le _ _).trans (Finset.sup_le fun e _=>natDegree_mul_le.trans ?_)
   have B:=g e
   have D:=egW S (x i) (y i) (hy i) e f
   omega
  ext t;rw[coeff_zero]
  by_cases z:t<D_ZF+1
  ·exact congrFun hLv (i,f,⟨t,z⟩)
  ·exact coeff_eq_zero_of_natDegree_lt (by omega)
 have V:(∑ e:KerDIdx wY W0 s0,locC (d v e)*udF (C (x i)) (y i) e.1) =
   ∑ e:KerDIdx wY W0 s0,locC (d v e) *
    (udF (C (x i)) (y i) e.1 -
     ∑ f:IL m0 s0,locC (ugP m0 s0 (C (x i)) (y i) e.1 f)*SI f.1):=by
  have A:(∑ e:KerDIdx wY W0 s0,locC (d v e) *
    ∑ f:IL m0 s0,locC (ugP m0 s0 (C (x i)) (y i) e.1 f)*SI f.1)=0:=by
   simp_rw[Finset.mul_sum];rw[Finset.sum_comm]
   apply Finset.sum_eq_zero;intro f _
   have R:(∑ e:KerDIdx wY W0 s0,locC (d v e) *
      (locC (ugP m0 s0 (C (x i)) (y i) e.1 f)*SI f.1)) =
     locC (∑ e:KerDIdx wY W0 s0,d v e*ugP m0 s0 (C (x i)) (y i) e.1 f) *
      SI f.1:=by
    rw[show locC (∑ e:KerDIdx wY W0 s0,d v e*ugP m0 s0 (C (x i)) (y i) e.1 f) =
       ∑ e:KerDIdx wY W0 s0,locC (d v e*ugP m0 s0 (C (x i)) (y i) e.1 f)
       from by simp only[locC,map_sum],Finset.sum_mul]
    apply Finset.sum_congr rfl;intro e _;simp only[locC,map_mul,mul_assoc]
   rw[R,H f,locC,map_zero,map_zero,map_zero,zero_mul]
  rw[<- sub_zero (G:=LocalPoly (Polynomial F)) (∑ e:KerDIdx wY W0 s0,_),<- A,
   <- Finset.sum_sub_distrib (G:=LocalPoly (Polynomial F))]
  apply Finset.sum_congr rfl;intro e _
  have wc: ∀ a b c:LocalPoly (Polynomial F),a*(b-c)=a*b-a*c:=fun a b c=>
   eq_sub_of_add_eq (G:=LocalPoly (Polynomial F)) (by rw[<- mul_add,sub_add_cancel (G:=LocalPoly (Polynomial F))])
  exact(wc _ _ _).symm
 rw[V];apply upx;intro e _
 have n:=(uew wY W0 s0 (by omega) e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
 simpa only[zero_add] using ulc (unY (locC (d v e)))
  (u1I m0 s0 (C (x i)) (y i) e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2 n.1 n.2.1)
private lemma ek2 {F:Type*} [Field F] [CharP F 2] {wY W s:ℕ}
  (x0:F) (y0:Polynomial F) (z:F) (P:Polynomial F) (c:KerDIdx wY W s->Polynomial F):
  aEV x0 (y0.eval z) P (akV (∑ e:KerDIdx wY W s,locC (c e)*udF (C x0) y0 e.1) z) =
  evalContact (ubu (∑ e:KerDIdx wY W s,cC (c e)*ucS e.1) z) P:=by
 rw[show akV (∑ e:KerDIdx wY W s,locC (c e)*udF (C x0) y0 e.1) z =
    ∑ e:KerDIdx wY W s,akV (locC (c e)*udF (C x0) y0 e.1) z
    from by unfold akV;rw[Polynomial.map_sum],
   show ubu (∑ e:KerDIdx wY W s,cC (c e)*ucS e.1) z =
    ∑ e:KerDIdx wY W s,ubu (cC (c e)*ucS e.1) z
    from by unfold ubu;rw[Polynomial.map_sum],
   map_sum,u4J]
 apply Finset.sum_congr rfl;intro e _
 rw[usr,uwo,uya,map_mul,uwm,u4K,
  show ubu (cC (c e)*ucS e.1) z=ubu (cC (c e)) z*ubu (ucS e.1) z
   from by unfold ubu;rw[Polynomial.map_mul],
  utc,utd,upN,u4I]
private lemma fz4 {F:Type*} [Field F] [CharP F 2] {wY W s:ℕ} (b:1<=wY)
  (c:KerDIdx wY W s->Polynomial F) (z:F):
  wdeg wY (ubu (∑ e:KerDIdx wY W s,cC (c e)*ucS e.1) z)<=W:=by
 have a:ubu (∑ e:KerDIdx wY W s,cC (c e)*ucS e.1) z =
   ∑ e:KerDIdx wY W s,cC ((c e).eval z)*ucS e.1:=by
  unfold ubu;simp only[Polynomial.map_sum,Polynomial.map_mul]
  apply Finset.sum_congr rfl;intro e _
  change ubu (cC (c e)) z*ubu (ucS e.1) z=_
  rw[utc,utd]
 rw[a];exact(dtT b _).2.2
private lemma fGg {F:Type*} [Field F] [CharP F 2] {wY W s:ℕ} {P:ContactPoly (Polynomial F)}
  (h:contactDeriv P=0/\P.natDegree<=s/\wdeg wY P<=W):
  let a:ContactPoly (Polynomial F) →+* ContactPoly (RatFunc F):=
   Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap (Polynomial F) (RatFunc F))))
  contactDeriv (a P)=0/\(a P).natDegree<=s/\wdeg wY (a P)<=W:=by
 intro a
 let e:Polynomial F →+* RatFunc F:=algebraMap (Polynomial F) (RatFunc F)
 refine⟨?_, ?_, ?_⟩
 ·refine Polynomial.ext fun d=>Polynomial.ext fun c=>Polynomial.ext fun k=> ?_
  have b:=congrArg (fun Q:ContactPoly (Polynomial F)=>((Q.coeff d).coeff c).coeff k) h.1
  rw[uhv,coeff_add,coeff_add,coeff_dXBi,coeff_derivative] at b ⊢
  simp only[a,coe_mapRingHom,coeff_map,coeff_zero] at b ⊢
  cases d with
  | zero=>
    simp only[↓reduceIte,coeff_zero,add_zero] at b ⊢
    have f:=congrArg e b
    simp only[RingHom.map_mul,RingHom.map_add,map_natCast,RingHom.map_one,RingHom.map_zero] at f
    exact f
  | succ k''=>
    simp only[Nat.succ_ne_zero, ↓reduceIte,Nat.add_sub_cancel,coeff_derivative,
     coe_mapRingHom,coeff_map] at b ⊢
    rw[show ((c:Polynomial (Polynomial F))+1)=(C ((c:Polynomial F)+1):Polynomial (Polynomial F)) by
      rw[map_add,map_natCast,map_one],coeff_mul_C] at b
    rw[show ((c:Polynomial (RatFunc F))+1)=(C ((c:RatFunc F)+1):Polynomial (RatFunc F)) by
      rw[map_add,map_natCast,map_one],coeff_mul_C,coeff_map]
    have f:=congrArg e b
    simp only[RingHom.map_add,RingHom.map_mul,map_natCast,RingHom.map_one,RingHom.map_zero] at f
    exact f
 ·rw[natDegree_le_iff_coeff_eq_zero];intro d l
  simp only[a,coe_mapRingHom,coeff_map,coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h.2.1 l),map_zero]
 ·rw[ug4];intro d c k g
  simp only[a,coe_mapRingHom,coeff_map] at g
  have j:((P.coeff d).coeff c).coeff k≠0:=fun b=>g (by rw[b,map_zero])
  exact(ug4 wY W P).mp h.2.2 d c k j
theorem uAuM {F ι:Type*} [Field F] [CharP F 2] [DecidableEq ι]
  (x:ι ↪ F) (y:ι->Polynomial F) {wY W0 s0 m0 A:ℕ}
  (p:1<=wY) (r:W0<2*A*m0)
  (a:KerDIdx wY W0 s0->Polynomial F)
  (o: ∀ i:ι,twOrdGE (∑ e:KerDIdx wY W0 s0,locC (a e)*udF (C (x i)) (y i) e.1) m0)
  (z:F) (P:Polynomial F) (u:P.natDegree<=wY)
  (Az:Finset ι) (q:A<=Az.card)
  (k: ∀ i∈Az,P.eval (x i)=(y i).eval z):
  evalContact (ubu (∑ e:KerDIdx wY W0 s0,cC (a e)*ucS e.1) z) P=0:=by
 by_contra t
 let Q:= ∑ e:KerDIdx wY W0 s0,cC (a e)*ucS e.1
 let E:=evalContact (ubu Q z) P
 have c: ∀ i∈Az,(X-C (x i))^(2*m0)∣E:=by
  intro i v
  have m:E=aEV (x i) ((y i).eval z) P
    (akV (∑ e:KerDIdx wY W0 s0,locC (a e)*udF (C (x i)) (y i) e.1) z):=
   (ek2 (x i) (y i) z P a).symm
  rw[m]
  exact djw (x i) ((y i).eval z) P (k i v) (u9B (o i) z)
 have d:(∏ i∈Az,(X-C (x i))^(2*m0))∣E:=by
  apply Finset.prod_dvd_of_coprime
  ·intro i _ j _ s
   apply IsCoprime.pow
   have l:x i≠x j:=fun h=>s (x.injective h)
   refine⟨C (x j-x i)⁻¹,-C (x j-x i)⁻¹, ?_⟩
   have n:x j-x i≠0:=sub_ne_zero.mpr l.symm
   calc
    C (x j-x i)⁻¹*(X-C (x i)) + -C (x j-x i)⁻¹*(X-C (x j))
     = C (x j-x i)⁻¹*C (x j-x i):=by rw[map_sub];ring
    _=1:=by rw[<- map_mul,inv_mul_cancel₀ n,map_one]
  ·exact c
 have b:(∏ i∈Az,(X-C (x i))^(2*m0)).natDegree=Az.card*(2*m0):=by
  rw[natDegree_prod _ _ (fun i _=>pow_ne_zero _ (X_sub_C_ne_zero _))]
  simp[natDegree_pow,natDegree_X_sub_C]
 have f:Az.card*(2*m0)<=E.natDegree:=by
  rw[<- b];exact natDegree_le_of_dvd d t
 have g:E.natDegree<=W0:=
  uy6 wY W0 p _ P u (fz4 p a z)
 nlinarith only[r,q,f,g]
private lemma imw {F:Type*} [Field F] [CharP F 2] {wY W s m:ℕ}
  (k:0<wY) (x0:F) (y0:Polynomial F) (d:KerDIdx wY W s->Polynomial F) :
  twOrdGE ((∑ e:KerDIdx wY W s,locC (d e)*udF (C x0) y0 e.1) -
   ∑ f:IL m s,locC (∑ e:KerDIdx wY W s,d e*ugP m s (C x0) y0 e.1 f) *
    SI f.1) m:=by
 have h:(∑ e:KerDIdx wY W s,locC (d e)*udF (C x0) y0 e.1) -
   ∑ f:IL m s,locC (∑ e:KerDIdx wY W s,d e*ugP m s (C x0) y0 e.1 f) *
    SI f.1 =
   ∑ e:KerDIdx wY W s,locC (d e) *
    (udF (C x0) y0 e.1 -
     ∑ f:IL m s,locC (ugP m s (C x0) y0 e.1 f)*SI f.1):=by
  simp only[locC,map_sum,Finset.sum_mul]
  rw[Finset.sum_comm,<- Finset.sum_sub_distrib (G:=LocalPoly (Polynomial F))]
  apply Finset.sum_congr rfl;intro e _
  have j: ∀ a b c:LocalPoly (Polynomial F),a*(b-c)=a*b-a*c:=fun a b c=>
   eq_sub_of_add_eq (G:=LocalPoly (Polynomial F)) (by rw[<- mul_add,sub_add_cancel (G:=LocalPoly (Polynomial F))])
  rw[j];congr 1
  refine(Finset.sum_congr rfl fun f _=> ?_).trans (Finset.mul_sum _ _ _).symm
  simp only[map_mul,mul_assoc]
 rw[h];apply upx;intro e _
 have g:=(uew wY W s k e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
 simpa only[zero_add] using ulc (unY (locC (d e)))
  (u1I m s (C x0) y0 e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2 g.1 g.2.1)
private lemma imx {F:Type*} [Field F] [CharP F 2] {wY W_F d m s mk:ℕ}
  (o:0<wY) (q:d<=s) (x0:F) (y0:Polynomial F)
  (e:KerDIdx wY W_F d->Polynomial F)
  (f:IL mk (s-d)->Polynomial F) :
  twOrdGE ((∑ e1:KerDIdx wY W_F d,locC (e e1)*udF (C x0) y0 e1.1) *
   (∑ b:IL mk (s-d),locC (f b)*SI b.1) -
   ∑ g:IL m s,locC (∑ b:IL mk (s-d),
    f b*uhA (C x0) y0 e b.1 g)*SI g.1) m:=by
 have h:(∑ e1:KerDIdx wY W_F d,locC (e e1)*udF (C x0) y0 e1.1) *
   (∑ b:IL mk (s-d),locC (f b)*SI b.1) -
   ∑ g:IL m s,locC (∑ b:IL mk (s-d),
    f b*uhA (C x0) y0 e b.1 g)*SI g.1 =
   ∑ b:IL mk (s-d),locC (f b) *
    ((∑ e1:KerDIdx wY W_F d,locC (e e1)*udF (C x0) y0 e1.1)*SI b.1 -
     ∑ g:IL m s,locC (uhA (C x0) y0 e b.1 g)*SI g.1):=by
  have k:(∑ e1:KerDIdx wY W_F d,locC (e e1)*udF (C x0) y0 e1.1) *
    (∑ b:IL mk (s-d),locC (f b)*SI b.1) =
    ∑ b:IL mk (s-d),
     (∑ e1:KerDIdx wY W_F d,locC (e e1)*udF (C x0) y0 e1.1) *
     (locC (f b)*SI b.1):=Finset.mul_sum _ _ _
  have l:(∑ g:IL m s,locC (∑ b:IL mk (s-d),
     f b*uhA (C x0) y0 e b.1 g)*SI g.1) =
    ∑ b:IL mk (s-d), ∑ g:IL m s,
     locC (f b*uhA (C x0) y0 e b.1 g)*SI g.1:=by
   trans∑g:IL m s, ∑ b:IL mk (s-d),
     locC (f b*uhA (C x0) y0 e b.1 g)*SI g.1
   ·apply Finset.sum_congr rfl;intro g _;simp only[locC,map_sum,Finset.sum_mul]
   ·exact Finset.sum_comm
  rw[k,l,<- Finset.sum_sub_distrib (G:=LocalPoly (Polynomial F))]
  apply Finset.sum_congr rfl;intro b _
  have n: ∀ a j c:LocalPoly (Polynomial F),a*(j-c)=a*j-a*c:=fun a j c=>
   eq_sub_of_add_eq (G:=LocalPoly (Polynomial F)) (by rw[<- mul_add,sub_add_cancel (G:=LocalPoly (Polynomial F))])
  rw[n]
  refine congrArg₂ (· - ·) (by rw[<- mul_assoc,mul_comm _ (locC (f b)),mul_assoc]) ?_
  refine(Finset.sum_congr rfl fun g _=> ?_).trans (Finset.mul_sum _ _ _).symm
  simp only[locC,map_mul,mul_assoc]
 rw[h];apply upx;intro b _
 have p:=((ujg mk (s-d) _ _ _ _).mp b.2).1
 simpa only[zero_add] using ulc (unY (locC (f b)))
  (cMv o q (C x0) y0 e b.1 p)
private lemma iiz {F:Type*} [Field F] (e:ℕ×ℕ×ℕ×ℕ) :
  (Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.mapRingHom
    (algebraMap (Polynomial F) (RatFunc F))))) (ucS e)=ucS e:=by
 simp only[ucS,cR,cY,cX,map_mul,map_pow,map_add,coe_mapRingHom,Polynomial.map_C,Polynomial.map_X]
theorem hJR {F ι:Type*} [Field F] [CharP F 2] [Fintype ι] [DecidableEq ι]
  (x:ι ↪ F) (y:ι->Polynomial F) {dy wY W_F d D_ZF m s W D_Z':ℕ}
  (S:1<=wY) (hd:d<=s) (hW:W_F<=W) (xy:D_ZF<=D_Z')
  (wL:dy*(W/wY)<=D_Z')
  (hy: ∀ i,(y i).natDegree<=dy)
  (g:KerDIdx wY W_F d->Polynomial F)
  (wE:wYZ dy (∑ e:KerDIdx wY W_F d,cC (g e)*ucS e.1)<=D_ZF)
  (wH:(∑ e:KerDIdx wY W_F d,cC (g e)*ucS e.1)≠0)
  (wM:(∑ e:KerDIdx wY W_F d,cC (g e)*ucS e.1).natDegree=d)
  (wx:wdeg wY (∑ e:KerDIdx wY W_F d,cC (g e)*ucS e.1)=W_F)
  (k:ι→ℕ)
  (N: ∀ i,
   let Fi:= ∑ e:KerDIdx wY W_F d,locC (g e)*udF (C (x i)) (y i) e.1
   k i<=m/\(k i < m->twOrdGE Fi (k i)/\∃ p q,p+q=k i/\acO Fi p q≠0))
  (w4:
   Fintype.card ι*rankKerD m s*(D_Z'+1) +
    dy*(udw wY W s-udw wY (W-W_F) (s-d))*(W/wY) <
   (udw wY W s-udw wY (W-W_F) (s-d))*(D_Z'+1) +
   (∑ i:ι,rankKerD (m-k i) (s-d))*(D_Z'-D_ZF+1)):
  ∃ G:ContactPoly (Polynomial F),
   G≠0/\contactDeriv G=0/\G.natDegree<=s/\wdeg wY G<=W /\
   wYZ dy G<=D_Z' /\
   (∀ U j' i',(((G.coeff U).coeff j').coeff i').natDegree<=D_Z') /\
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
     (v_coord: ∀ i:ι,IL (m-k i) (s-d)->Polynomial F),
    G = ∑ e:KerDIdx wY W s,cC (g_coord e)*ucS e.1 /\
    ∀ i:ι,twOrdGE
     ((∑ e:KerDIdx wY W s,locC (g_coord e)*udF (C (x i)) (y i) e.1) -
      (∑ e1:KerDIdx wY W_F d,locC (g e1)*udF (C (x i)) (y i) e1.1) *
      (∑ b:IL (m-k i) (s-d),locC (v_coord i b)*SI b.1)) m):=by
 classical
 let o:ContactPoly (Polynomial F):= ∑ e:KerDIdx wY W_F d,cC (g e)*ucS e.1
 let wc:Polynomial F →+* RatFunc F:=algebraMap (Polynomial F) (RatFunc F)
 let n:ContactPoly (Polynomial F) →+* ContactPoly (RatFunc F):=
  Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.mapRingHom wc))
 have I:n o≠0:=by
  intro h0;apply wH
  apply Polynomial.ext;intro U;apply Polynomial.ext;intro j';apply Polynomial.ext;intro i'
  have h:=congrArg (fun P:ContactPoly (RatFunc F)=>((P.coeff U).coeff j').coeff i') h0
  simp only[n,coe_mapRingHom,coeff_map,coeff_zero] at h
  have xn:((o.coeff U).coeff j').coeff i'=0:=
   (IsFractionRing.injective (Polynomial F) (RatFunc F)) (by rw[map_zero];exact h)
  simpa only [o,coeff_zero] using xn
 have ww:contactDeriv o=0/\o.natDegree<=d/\wdeg wY o<=W_F:=
  dtT S g
 have wQ:CharP (RatFunc F) 2:=charP_of_injective_ringHom (IsFractionRing.injective (Polynomial F) (RatFunc F)) 2
 have B:contactDeriv (n o)=0/\(n o).natDegree<=d/\wdeg wY (n o)<=W_F:=
  fGg ww
 let f (W' s':ℕ) (c:KerDIdx wY W' s'->RatFunc F):ContactPoly (RatFunc F):=
  ∑ e:KerDIdx wY W' s',cC (c e)*ucS e.1
 let H (Q:ContactPoly (RatFunc F)) (e:KerDIdx wY W s):RatFunc F:=
  if e.1.2.1=0 then ((Q.coeff e.1.1).coeff (2*e.1.2.2.1)).coeff (2*e.1.2.2.2)
  else ((Q.coeff e.1.1).coeff (2*e.1.2.2.1+1)).coeff (2*e.1.2.2.2)
 let T:(KerDIdx wY (W-W_F) (s-d)->RatFunc F)→ₗ[RatFunc F] (KerDIdx wY W s->RatFunc F):=
  {toFun:=fun c=>H (n o*f (W-W_F) (s-d) c)
   map_add':=fun c1 c2=>by
    funext e
    have w9:f (W-W_F) (s-d) (c1+c2) =
      f (W-W_F) (s-d) c1+f (W-W_F) (s-d) c2:=by
     dsimp only[f];rw[<- Finset.sum_add_distrib]
     apply Finset.sum_congr rfl;intro e' _;simp only[Pi.add_apply,cC,map_add,add_mul]
    simp only[Pi.add_apply];dsimp only[H];rw[w9,mul_add];split_ifs<;>simp only[coeff_add]
   map_smul':=fun a c=>by
    funext e
    have w3:f (W-W_F) (s-d) (a • c) =
      cC a*f (W-W_F) (s-d) c:=by
     dsimp only[f];rw[Finset.mul_sum]
     apply Finset.sum_congr rfl;intro e' _;simp only[Pi.smul_apply,smul_eq_mul,cC,map_mul,mul_assoc]
    have xh: ∀ P:ContactPoly (RatFunc F),n o*(cC a*P)=cC a*(n o*P):=fun P=>by ring
    simp only[Pi.smul_apply,smul_eq_mul,RingHom.id_apply];dsimp only[H];rw[w3,xh];split_ifs<;>simp only[cC,coeff_C_mul]}
 have w: ∀ c,f W s (T c)=n o*f (W-W_F) (s-d) c:=by
  intro c
  let Q:=n o*f (W-W_F) (s-d) c
  have xr:contactDeriv (f (W-W_F) (s-d) c)=0 /\
    (f (W-W_F) (s-d) c).natDegree<=s-d /\
    wdeg wY (f (W-W_F) (s-d) c)<=W-W_F:=
   dtT S c
  have wP:contactDeriv Q=0/\Q.natDegree<=s/\wdeg wY Q<=W:=by
   refine⟨?_, ?_, ?_⟩
   ·dsimp[Q];rw[urS,B.1,xr.1,zero_mul,mul_zero,add_zero]
   ·dsimp[Q];exact natDegree_mul_le.trans (by omega)
   ·by_cases h0:f (W-W_F) (s-d) c=0
    ·simp[Q,h0,wdeg]
    ·dsimp[Q];rw[wdeg_mul wY I h0];omega
  obtain⟨c',hQc',_⟩:=(upr S Q).mp wP
  have wT:c'=T c:=by
   funext ⟨⟨U,r,b,a⟩,he⟩
   have hr:=((uew wY W s (by omega) U r b a).mp he).1
   rcases(show r=0\/r=1 by omega) with rfl | rfl
   ·have h:=congrArg (fun P:ContactPoly (RatFunc F)=>((P.coeff U).coeff (2*b)).coeff (2*a)) hQc'
    rw[uha (by omega)] at h
    simpa [T,H,Q,he] using h.symm
   ·have h:=congrArg (fun P:ContactPoly (RatFunc F)=>((P.coeff U).coeff (2*b+1)).coeff (2*a)) hQc'
    rw[uha (by omega)] at h
    have h1:(2*b+1) % 2=1:=by omega
    have h2:(2*a) % 2=0:=by omega
    have h3:(2*b+1)/2=b:=by omega
    have h4:(2*a)/2=a:=by omega
    simpa [T,H,Q,h1,h2,h3,h4,he] using h.symm
  rw[<- wT];exact hQc'.symm
 have wC:Function.Injective T:=by
  intro c1 c2 h
  have w2:n o*f (W-W_F) (s-d) c1=n o*f (W-W_F) (s-d) c2:=by
   rw[<- w,<- w,h]
  exact dtR (by omega) (mul_left_cancel₀ I w2)
 obtain⟨I0,hI0_card,hI0_disj⟩:=lNl T wC
 let wm (e:KerDIdx wY W s):ℕ:=D_Z'+1-dy*(2*e.1.2.2.1+e.1.2.1)
 have wh: ∀ e:KerDIdx wY W s,dy*(2*e.1.2.2.1+e.1.2.1)<=dy*(W/wY):=by
  intro ⟨⟨U,r,b,a⟩,he⟩
  have xg:=(uew wY W s (by omega) U r b a).mp he
  have h1:(2*b+r)*wY<=W:=by nlinarith only[xg.2.2]
  exact Nat.mul_le_mul_left dy ((Nat.le_div_iff_mul_le (by omega:0<wY)).mpr h1)
 let wu:=Σ e:{e:KerDIdx wY W s // e∈I0},Fin (wm e.1)
 let w5:=(Σ i:ι,IL (m-k i) (s-d))×Fin (D_Z'-D_ZF+1)
 let K:=wu ⊕ w5
 let wb:=ι×IL m s×Fin (D_Z'+1)
 let l (u:K->F) (e:KerDIdx wY W s):Polynomial F:=
  if h:e∈I0 then∑t:Fin (wm e),C (u (Sum.inl ⟨⟨e,h⟩,t⟩))*X^t.val else 0
 let v (u:K->F) (i:ι) (b:IL (m-k i) (s-d)):Polynomial F:=
  ∑ t:Fin (D_Z'-D_ZF+1),C (u (Sum.inr (⟨i,b⟩,t)))*X^t.val
 let L:(K->F)→ₗ[F] (wb->F):=
  {toFun:=fun u j=>
    let (i,D,t):=j
    ((∑ e:KerDIdx wY W s,l u e*ugP m s (C (x i)) (y i) e.1 D) -
     (∑ b:IL (m-k i) (s-d),v u i b*uhA (C (x i)) (y i) g b.1 D)).coeff t.val
   map_add':=by
    intro u1 u2;funext ⟨i,D,t⟩
    have hg: ∀ e,l (u1+u2) e=l u1 e+l u2 e:=fun e=>by
     dsimp only[l];split_ifs
     ·rw[<- Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro t' _;rw[Pi.add_apply,map_add,add_mul]
     ·rw[add_zero]
    have hv: ∀ b,v (u1+u2) i b=v u1 i b+v u2 i b:=fun b=>by
     dsimp only[v];rw[<- Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro t' _;rw[Pi.add_apply,map_add,add_mul]
    simp only[hg,hv,add_mul,Finset.sum_add_distrib,coeff_sub,coeff_add,Pi.add_apply];ring
   map_smul':=by
    intro a u;funext ⟨i,D,t⟩
    have hg: ∀ e,l (a • u) e=C a*l u e:=fun e=>by
     dsimp only[l];split_ifs
     ·rw[Finset.mul_sum];apply Finset.sum_congr rfl;intro t' _;rw[Pi.smul_apply,smul_eq_mul,map_mul,mul_assoc]
     ·rw[mul_zero]
    have hv: ∀ b,v (a • u) i b=C a*v u i b:=fun b=>by
     dsimp only[v];rw[Finset.mul_sum];apply Finset.sum_congr rfl;intro t' _;rw[Pi.smul_apply,smul_eq_mul,map_mul,mul_assoc]
    simp only[hg,hv,mul_assoc,<- Finset.mul_sum,<- mul_sub,coeff_C_mul,Pi.smul_apply,
     smul_eq_mul,RingHom.id_apply]}
 have wU:Fintype.card wb<Fintype.card K:=by
  have wy:I0.card=udw wY W s-udw wY (W-W_F) (s-d):=by
   rw[u3u wY W s (by omega),u3u wY (W-W_F) (s-d) (by omega)] at hI0_card
   omega
  have wz:I0.card*(D_Z'+1)<=Fintype.card wu+dy*I0.card*(W/wY):=by
   have h1:I0.card*(D_Z'+1-dy*(W/wY))<=Fintype.card wu:=by
    simp only[wu,Fintype.card_sigma,Fintype.card_fin]
    calc
     I0.card*(D_Z'+1-dy*(W/wY))
      = ∑ _e:{e:KerDIdx wY W s // e∈I0},(D_Z'+1-dy*(W/wY)):=by
        rw[Finset.sum_const,Finset.card_univ,Fintype.card_coe,smul_eq_mul]
     _ <= ∑ e:{e:KerDIdx wY W s // e∈I0},wm e.1:=by
        apply Finset.sum_le_sum;intro e _
        have:=wh e.1;dsimp[wm];omega
   have wK:I0.card*(D_Z'+1)-dy*I0.card*(W/wY)=I0.card*(D_Z'+1-dy*(W/wY)):=by
    rw[Nat.mul_sub_left_distrib];congr 1;ring
   have xf:dy*I0.card*(W/wY)<=I0.card*(D_Z'+1):=by
    calc
     dy*I0.card*(W/wY)=I0.card*(dy*(W/wY)):=by ring
     _<=I0.card*(D_Z'+1):=Nat.mul_le_mul_left _ (by omega)
   omega
  simp only[K,w5,wb,Fintype.card_sum,Fintype.card_prod,Fintype.card_sigma,
   Fintype.card_fin,u3v]
  rw[wy] at wz
  have hJ:Fintype.card ι*(rankKerD m s*(D_Z'+1))=Fintype.card ι*rankKerD m s*(D_Z'+1):=by ring
  omega
 obtain⟨u,hu_ne,hLu⟩:=cLo L wU
 let G:ContactPoly (Polynomial F):= ∑ e:KerDIdx wY W s,cC (l u e)*ucS e.1
 have wi: ∀ e:KerDIdx wY W s,(l u e).natDegree+dy*(2*e.1.2.2.1+e.1.2.1)<=D_Z':=by
  intro e
  have xu:=(wh e).trans wL
  have xb:(l u e).natDegree<=D_Z'-dy*(2*e.1.2.2.1+e.1.2.1):=by
   dsimp[l];split_ifs
   ·refine(natDegree_sum_le _ _).trans (Finset.sup_le fun t _=> ?_)
    have ht:=t.isLt;dsimp[wm] at ht
    exact(natDegree_C_mul_X_pow_le _ _).trans (by omega)
   ·simp
  omega
 have wg:=cLd (by omega) g wE
 have J: ∀ i:ι,
   twOrdGE ((∑ e:KerDIdx wY W s,locC (l u e)*udF (C (x i)) (y i) e.1) -
    (∑ e1:KerDIdx wY W_F d,locC (g e1)*udF (C (x i)) (y i) e1.1) *
    (∑ b:IL (m-k i) (s-d),locC (v u i b)*SI b.1)) m:=by
  intro i
  have wj: ∀ D:IL m s,
    (∑ e:KerDIdx wY W s,l u e*ugP m s (C (x i)) (y i) e.1 D) -
    (∑ b:IL (m-k i) (s-d),v u i b*uhA (C (x i)) (y i) g b.1 D)=0:=by
   intro D
   have wW:(∑ e:KerDIdx wY W s,l u e*ugP m s (C (x i)) (y i) e.1 D).natDegree<=D_Z':=by
    refine(natDegree_sum_le _ _).trans (Finset.sup_le fun e _=>natDegree_mul_le.trans ?_)
    have h1:=wi e
    have h2:=egW S (x i) (y i) (hy i) e D
    omega
   have wX:(∑ b:IL (m-k i) (s-d),
     v u i b*uhA (C (x i)) (y i) g b.1 D).natDegree<=D_Z':=by
    refine(natDegree_sum_le _ _).trans (Finset.sup_le fun b _=>natDegree_mul_le.trans ?_)
    have hv:(v u i b).natDegree<=D_Z'-D_ZF:=
     (natDegree_sum_le _ _).trans (Finset.sup_le fun t _=>
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp t.isLt))
    have xB:=ft3 S (x i) (y i) (hy i) g wg b.1 D
    omega
   have xb:=(natDegree_sub_le _ _).trans (max_le wW wX)
   ext t;rw[coeff_zero]
   by_cases ht:t<D_Z'+1
   ·exact congrFun hLu (i,D,⟨t,ht⟩)
   ·exact coeff_eq_zero_of_natDegree_lt (by omega)
  have h1:=imw (m:=m) (by omega) (x i) (y i) (l u)
  have h2:=imx (m:=m) (by omega) hd (x i) (y i) g (v u i)
  have wA:(∑ D:IL m s,locC (∑ e:KerDIdx wY W s,
    l u e*ugP m s (C (x i)) (y i) e.1 D)*SI D.1) =
    ∑ D:IL m s,locC (∑ b:IL (m-k i) (s-d),
     v u i b*uhA (C (x i)) (y i) g b.1 D)*SI D.1:=by
   apply Finset.sum_congr rfl;intro D _;rw[sub_eq_zero.mp (wj D)]
  have wV:=uxQ h1 h2
  rwa [wA,sub_sub_sub_cancel_right] at wV
 have wI:G≠0:=by
  intro xq
  have xd: ∀ e:KerDIdx wY W s,l u e=0:=by
   have xs:(∑ e:KerDIdx wY W s,cC (l u e)*ucS e.1) =
     ∑ e:KerDIdx wY W s,cC (0:Polynomial F)*ucS e.1:=by
    change G=_;rw[xq];symm;apply Finset.sum_eq_zero;intro e _;simp[cC]
   exact congrFun (dtR (by omega) xs)
  have xx: ∀ i:ι,∀ b:IL (m-k i) (s-d),v u i b=0:=by
   intro i
   by_cases xe:k i < m
   ·have wJ:=J i
    simp only[xd,locC,map_zero,zero_mul,Finset.sum_const_zero,zero_sub] at wJ
    have xj:twOrdGE ((∑ e1:KerDIdx wY W_F d,locC (g e1)*udF (C (x i)) (y i) e1.1) *
      (∑ b:IL (m-k i) (s-d),locC (v u i b)*SI b.1)) m:=by
     intro p q xw;have:=wJ p q xw
     unfold acO at this ⊢;rw[coeff_sub,coeff_sub,coeff_zero,coeff_zero] at this
     exact(sub_eq_zero.mp this).symm
    have wS:twOrdGE (∑ b:IL (m-k i) (s-d),locC (v u i b)*SI b.1) (m-k i):=by
     by_contra xk
     have wp:=(N i).2 xe
     have wq:=djk wp.1 wp.2 xk
     rw[Nat.add_sub_cancel' (le_of_lt xe)] at wq
     exact wq xj
    exact u4l (m-k i) (s-d) (v u i) wS
   ·intro b;exfalso
    have xu:=(N i).1
    have h0:m-k i=0:=by omega
    have xA:=((ujg (m-k i) (s-d) _ _ _ _).mp b.2).2.1
    omega
  apply hu_ne;funext x'
  rcases x' with ⟨⟨e,he⟩,t⟩ | ⟨⟨i,b⟩,t⟩
  ·have hc:=xd e;dsimp only[l] at hc;rw[dif_pos he] at hc
   have ht:=congrArg (fun p:Polynomial F=>p.coeff t.val) hc
   rw[udi,coeff_zero,Finset.sum_eq_single t] at ht
   ·simpa [coeff_C_mul,coeff_X_pow] using ht
   ·intro t' _ wZ;have:t'.val≠t.val:=fun h=>wZ (Fin.ext h)
    simp[coeff_C_mul,coeff_X_pow,this.symm]
   ·intro h;exact absurd (Finset.mem_univ _) h
  ·have hc:=xx i b;dsimp only[v] at hc
   have ht:=congrArg (fun p:Polynomial F=>p.coeff t.val) hc
   rw[udi,coeff_zero,Finset.sum_eq_single t] at ht
   ·simpa [coeff_C_mul,coeff_X_pow] using ht
   ·intro t' _ wZ;have:t'.val≠t.val:=fun h=>wZ (Fin.ext h)
    simp[coeff_C_mul,coeff_X_pow,this.symm]
   ·intro h;exact absurd (Finset.mem_univ _) h
 have R:contactDeriv G=0/\G.natDegree<=s/\wdeg wY G<=W:=
  dtT S (l u)
 have xm:wYZ dy G<=D_Z':=u9H (by omega) (l u) (fun e _=>wi e)
 refine⟨G,wI,R.1,R.2.1,R.2.2,xm,unG xm, ?_, ?_,⟨l u,v u,rfl,J⟩⟩
 ·
  rintro⟨Q',hQ'0⟩
  have wk:n G=n o*Q':=hQ'0
  have M:n G≠0:=by
   intro h0;apply wI
   refine Polynomial.ext fun U=>Polynomial.ext fun j'=>Polynomial.ext fun i'=> ?_
   have h:=congrArg (fun P:ContactPoly (RatFunc F)=>((P.coeff U).coeff j').coeff i') h0
   simp only[n,coe_mapRingHom,coeff_map,coeff_zero] at h
   exact(IsFractionRing.injective (Polynomial F) (RatFunc F)) (by simp only[coeff_zero,map_zero];exact h)
  have wo:Q'≠0:=by intro h0;rw[h0,mul_zero] at wk;exact M wk
  have wa:contactDeriv (n G)=0/\(n G).natDegree<=s/\wdeg wY (n G)<=W:=
   fGg R
  have V:(n o).natDegree=d:=by
   have wr:=IsFractionRing.injective (Polynomial F) (RatFunc F)
   have w0: ∀ U,(n o).coeff U≠0↔o.coeff U≠0:=by
    intro U;simp only[n,coe_mapRingHom,coeff_map,ne_eq]
    constructor
    ·intro h h0;apply h;rw[h0,Polynomial.map_zero]
    ·intro h h0;apply h
     refine Polynomial.ext fun j'=>Polynomial.ext fun i'=> ?_
     have:=congrArg (fun p:BiPoly (RatFunc F)=>(p.coeff j').coeff i') h0
     simp only[coe_mapRingHom,coeff_map,coeff_zero] at this
     exact wr (by simp only[coeff_zero,map_zero];exact this)
   apply le_antisymm B.2.1
   by_cases xz:d=0
   ·omega
   ·apply le_natDegree_of_ne_zero;rw[w0,<- wM];exact leadingCoeff_ne_zero.mpr wH
  have O:wdeg wY (n o)=W_F:=by
   have wr:=IsFractionRing.injective (Polynomial F) (RatFunc F)
   apply le_antisymm B.2.2
   rw[<- wx,ug4];intro U j' i' xv
   have xl:(((n o).coeff U).coeff j').coeff i'≠0:=by
    simp only[n,coe_mapRingHom,coeff_map];intro h0;exact xv (wr (by rw[map_zero];exact h0))
   exact(ug4 wY (wdeg wY (n o)) (n o)).mp le_rfl U j' i' xl
  have wB:contactDeriv Q'=0/\Q'.natDegree<=s-d/\wdeg wY Q'<=W-W_F:=by
   refine⟨?_, ?_, ?_⟩
   ·have hD:=congrArg contactDeriv wk
    rw[wa.1,urS,B.1,zero_mul,zero_add] at hD
    exact(mul_eq_zero.mp hD.symm).resolve_left I
   ·have wl:=natDegree_mul I wo;rw[<- wk,V] at wl;omega
   ·have wG:=wdeg_mul wY I wo;rw[<- wk,O] at wG;omega
  obtain⟨c1,hc1,_⟩:=(upr S Q').mp wB
  have xa:Q'=f (W-W_F) (s-d) c1:=hc1
  have wn:f W s (fun e=>wc (l u e))=n G:=by
   dsimp only[f,G,n];rw[map_sum]
   apply Finset.sum_congr rfl;intro e _;rw[map_mul];congr 1
   ·simp only[cC,wc,coe_mapRingHom,Polynomial.map_C]
   ·exact(iiz e.1).symm
  have wR:T c1=fun e=>wc (l u e):=
   dtR (by omega) (by change f W s (T c1)=f W s (fun e=>wc (l u e));rw[w,<- xa,<- wk,wn])
  have wt:(fun e=>wc (l u e))=0:=
   hI0_disj (fun e=>wc (l u e)) (fun e he=>by dsimp only[l];rw[dif_neg he,map_zero]) ⟨c1,wR⟩
  apply M;rw[<- wn];dsimp only[f]
  apply Finset.sum_eq_zero;intro e _;rw[congrFun wt e];simp[cC]
 ·
  intro A w8 z P hP Az xo wD wN
  by_contra wO
  let E:=evalContact (ubu G z) P
  have we: ∀ i∈Az,(X-C (x i))^(2*m)∣E:=by
   intro i hi
   have wF:=u9B (J i) z
   have xc:=djw (x i) ((y i).eval z) P (wD i hi) wF
   have xp:aEV (x i) ((y i).eval z) P
     (akV ((∑ e:KerDIdx wY W s,locC (l u e)*udF (C (x i)) (y i) e.1) -
      (∑ e1:KerDIdx wY W_F d,locC (g e1)*udF (C (x i)) (y i) e1.1) *
      (∑ b:IL (m-k i) (s-d),locC (v u i b)*SI b.1)) z)=E:=by
    have wK:akV ((∑ e:KerDIdx wY W s,locC (l u e)*udF (C (x i)) (y i) e.1) -
      (∑ e1:KerDIdx wY W_F d,locC (g e1)*udF (C (x i)) (y i) e1.1) *
      (∑ b:IL (m-k i) (s-d),locC (v u i b)*SI b.1)) z =
      akV (∑ e:KerDIdx wY W s,locC (l u e)*udF (C (x i)) (y i) e.1) z -
      akV (∑ e1:KerDIdx wY W_F d,locC (g e1)*udF (C (x i)) (y i) e1.1) z *
      akV (∑ b:IL (m-k i) (s-d),locC (v u i b)*SI b.1) z:=by
     rw[<- usr]
     exact eq_sub_of_add_eq (G:=LocalPoly F)
      (by rw[<- dh1,sub_add_cancel (G:=LocalPoly (Polynomial F))])
    rw[wK,map_sub,map_mul]
    have w7:aEV (x i) ((y i).eval z) P
      (akV (∑ e:KerDIdx wY W s,locC (l u e)*udF (C (x i)) (y i) e.1) z)=E:=
     ek2 (x i) (y i) z P (l u)
    have w6:aEV (x i) ((y i).eval z) P
      (akV (∑ e1:KerDIdx wY W_F d,locC (g e1)*udF (C (x i)) (y i) e1.1) z)=0:=
     (ek2 (x i) (y i) z P g).trans wN
    rw[w7,w6,zero_mul,sub_zero]
   rwa [xp] at xc
  have wf:(∏ i∈Az,(X-C (x i))^(2*m))∣E:=by
   apply Finset.prod_dvd_of_coprime
   ·intro i _ j _ xt
    apply IsCoprime.pow
    have w1:x i≠x j:=fun h=>xt (x.injective h)
    refine⟨C (x j-x i)⁻¹,-C (x j-x i)⁻¹, ?_⟩
    have xi:x j-x i≠0:=sub_ne_zero.mpr w1.symm
    calc
     C (x j-x i)⁻¹*(X-C (x i)) + -C (x j-x i)⁻¹*(X-C (x j))
      = C (x j-x i)⁻¹*C (x j-x i):=by rw[map_sub];ring
     _=1:=by rw[<- map_mul,inv_mul_cancel₀ xi,map_one]
   ·exact we
  have wd:(∏ i∈Az,(X-C (x i))^(2*m)).natDegree=Az.card*(2*m):=by
   rw[natDegree_prod _ _ (fun i _=>pow_ne_zero _ (X_sub_C_ne_zero _))]
   simp[natDegree_pow,natDegree_X_sub_C]
  have ws:Az.card*(2*m)<=E.natDegree:=by
   rw[<- wd];exact natDegree_le_of_dvd wf wO
  have wv:E.natDegree<=W:=
   uy6 wY W S _ P hP (fz4 S (l u) z)
  nlinarith only[w8,xo,ws,wv]

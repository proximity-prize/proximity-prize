import ProximityPrize.SubmissionBinaryLower.B6401ContactKerD
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
set_option Elab.async false
set_option linter.all false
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
     let rem0:=W-cost
     let bmax:=rem0/(2*wY)
     (Finset.range (bmax+1)).biUnion fun b=>
      (Finset.range ((rem0-2*b*wY)/2+1)).image fun a=> (k,r,b,a)
    else ∅
   else ∅
abbrev Jsx (wY W s:ℕ):={ e:ℕ × ℕ × ℕ × ℕ // e∈ulV wY W s }
lemma uew (wY W s:ℕ) (hwY:0<wY) (k r b a:ℕ):
  (k,r,b,a)∈ulV wY W s ↔
   r<2/\k+r<=s/\k*(wY-1)+r*wY+2*b*wY+2*a<=W:=by
 unfold ulV
 simp only[Finset.mem_biUnion,Finset.mem_range,Finset.mem_image,Prod.mk.injEq]
 constructor
 ·rintro ⟨k',hk',r',hr',hmem⟩
  split_ifs at hmem with hkr a8
  ·simp only[Finset.mem_biUnion,Finset.mem_range,Finset.mem_image,Prod.mk.injEq] at hmem
   rcases hmem with ⟨b',hb',a',ha',rfl,rfl,rfl,rfl⟩
   refine ⟨hr',hkr,?_⟩
   have hbw:2*b'*wY<=W-(k'*(wY-1)+r'*wY):=by
    have h1:b'*(2*wY)<=((W-(k'*(wY-1)+r'*wY))/(2*wY))*(2*wY):=
     Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp hb')
    have h2:=Nat.div_mul_le_self (W-(k'*(wY-1)+r'*wY)) (2*wY)
    linarith
   omega
  ·simp at hmem
  ·simp at hmem
 ·rintro ⟨hr,hkr,hle⟩
  refine ⟨k,by omega,r,hr,?_⟩
  have a8:k*(wY-1)+r*wY<=W:=by omega
  simp only[hkr,↓reduceIte,a8]
  simp only[Finset.mem_biUnion,Finset.mem_range,Finset.mem_image,Prod.mk.injEq]
  have hb:b<(W-(k*(wY-1)+r*wY))/(2*wY)+1:=by
   have:b*(2*wY)<=W-(k*(wY-1)+r*wY):=by
    have hcomm:b*(2*wY)=2*b*wY:=by ring
    omega
   have:=(Nat.le_div_iff_mul_le (by omega:0<2*wY)).mpr this
   omega
  have ha:a<(W-(k*(wY-1)+r*wY)-2*b*wY)/2+1:=by omega
  exact ⟨b,hb,a,ha,by simp⟩
theorem u6Q (wY W s:ℕ) (a8:0<wY):
  (ulV wY W s).card=udw wY W s:=by
 unfold ulV udw
 rw[Finset.card_biUnion]
 ·apply Finset.sum_congr rfl
  intro k _
  rw[Finset.card_biUnion]
  ·apply Finset.sum_congr rfl
   intro r _
   by_cases hkr:k+r<=s
   ·simp only[hkr,↓reduceIte]
    by_cases hcost:k*(wY-1)+r*wY<=W
    ·simp only[hcost,↓reduceIte]
     rw[Finset.card_biUnion]
     ·trans ∑ b∈Finset.range ((W-(k*(wY-1)+r*wY))/(2*wY)+1),
        ((W-(k*(wY-1)+r*wY)-2*b*wY)/2+1)
      ·apply Finset.sum_congr rfl
       intro b _
       rw[Finset.card_image_of_injective]
       ·exact Finset.card_range _
       ·intro a1 a2 h;exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2
      ·exact Jot wY (W-(k*(wY-1)+r*wY)) a8
     ·intro b1 _ b2 _ hne
      dsimp only[Function.onFun]
      rw[Finset.disjoint_left]
      intro x hx1 hx2
      simp only[Finset.mem_image] at hx1 hx2
      rcases hx1 with ⟨_,_,rfl⟩
      rcases hx2 with ⟨_,_,h⟩
      exact hne (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1.symm
    ·simp[hcost]
   ·simp[hkr]
  ·intro r1 _ r2 _ hne
   dsimp only[Function.onFun]
   rw[Finset.disjoint_left]
   intro x hx1 hx2
   split_ifs at hx1<;>[skip;simp at hx1;simp at hx1]
   split_ifs at hx2<;>[skip;simp at hx2;simp at hx2]
   simp only[Finset.mem_biUnion,Finset.mem_image] at hx1 hx2
   rcases hx1 with ⟨_,_,_,_,rfl⟩
   rcases hx2 with ⟨_,_,_,_,h⟩
   exact hne (Prod.mk.inj (Prod.mk.inj h).2).1.symm
 ·intro k1 _ k2 _ hne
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
  exact hne (Prod.mk.inj h).1.symm
lemma u3u (wY W s:ℕ) (a8:0<wY):
  Fintype.card (Jsx wY W s)=udw wY W s:=by
 rw[Fintype.card_coe,u6Q wY W s a8]
section ContactBasis
variable {A:Type*} [CommRing A]
noncomputable def cC (a:A):Jf9 A:=C (C (C a))
noncomputable def cX:Jf9 A:=C (C X)
noncomputable def cY:Jf9 A:=C X
noncomputable def cR:Jf9 A:=X
lemma cM (a:A) (k j i:ℕ):
  (((cC a).coeff k).coeff j).coeff i=if k=0/\j=0/\i=0 then a else 0:=by
 unfold cC
 by_cases hk:k=0<;>by_cases hj:j=0<;>by_cases hi:i=0 <;>
  simp[hk,hj,hi,coeff_C]
lemma cV (k j i:ℕ):
  (((cX:Jf9 A).coeff k).coeff j).coeff i=if k=0/\j=0/\i=1 then 1 else 0:=by
 unfold cX
 by_cases hk:k=0<;>by_cases hj:j=0<;>by_cases hi:i=1 <;>
  simp[hk,hj,hi,coeff_C,coeff_X,eq_comm]
lemma c_ (k j i:ℕ):
  (((cY:Jf9 A).coeff k).coeff j).coeff i=if k=0/\j=1/\i=0 then 1 else 0:=by
 unfold cY
 by_cases hk:k=0<;>by_cases hj:j=1<;>by_cases hi:i=0 <;>
  simp[hk,hj,hi,coeff_C,coeff_X,coeff_one,eq_comm]
lemma cS (k j i:ℕ):
  (((cR:Jf9 A).coeff k).coeff j).coeff i=if k=1/\j=0/\i=0 then 1 else 0:=by
 unfold cR
 by_cases hk:k=1<;>by_cases hj:j=0<;>by_cases hi:i=0 <;>
  simp[hk,hj,hi,coeff_C,coeff_X,coeff_one,eq_comm]
lemma JZZ (a:A):JfU (cC a)=0:=by
 ext k j i;rw[uhv,coeff_add,coeff_add,coeff_dXBi,coeff_derivative]
 have h1:(((cC a).coeff k).coeff j).coeff (i+1)=0:=by rw[cM];simp
 rw[h1,zero_mul,zero_add]
 cases k with
 | zero=> simp only[↓reduceIte,coeff_zero]
 | succ k'=>
   simp only[Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,coeff_derivative]
   rw[show ((j:Polynomial A)+1)=C ((j:A)+1) by simp,coeff_mul_C]
   have h2:(((cC a).coeff k').coeff (j+1)).coeff i=0:=by rw[cM];simp
   rw[h2,zero_mul,coeff_zero,coeff_zero,coeff_zero]
lemma eG:JfU (cX:Jf9 A)=1:=by
 ext k j i
 rw[uhv,coeff_add,coeff_add,coeff_dXBi,coeff_derivative]
 have h2:(if k=0 then (0:Jas A) else ((cX:Jf9 A).coeff (k-1)).derivative).coeff j=0:=by
  cases k with
  | zero=> simp
  | succ k'=>
    ext i'
    simp only[Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,coeff_derivative,coeff_zero]
    rw[show ((j:Polynomial A)+1)=C ((j:A)+1) by simp,coeff_mul_C,cV];simp
 rw[h2,coeff_zero,add_zero,cV]
 change (if k=0/\j=0/\i+1=1 then (1:A) else 0)*((i:A)+1) =
  (((cC (1:A)).coeff k).coeff j).coeff i
 rw[cM]
 by_cases hk:k=0<;>by_cases hj:j=0<;>by_cases hi:i=0 <;>
  simp[hk,hj,hi]
lemma yIx:JfU (cY:Jf9 A)=cR:=by
 ext k j i
 rw[uhv,coeff_add,coeff_add,coeff_dXBi,coeff_derivative]
 have h1:(((cY:Jf9 A).coeff k).coeff j).coeff (i+1)=0:=by rw[c_];simp
 rw[h1,zero_mul,zero_add,cS]
 cases k with
 | zero=> simp
 | succ k'=>
   simp only[Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,coeff_derivative]
   rw[show ((j:Polynomial A)+1)=C ((j:A)+1) by simp,coeff_mul_C,c_]
   by_cases hk:k'=0<;>by_cases hj:j=0<;>by_cases hi:i=0 <;>
    simp[hk,hj,hi]
lemma wlw:JfU (cR:Jf9 A)=0:=by
 ext k j i
 rw[uhv,coeff_add,coeff_add,coeff_dXBi,coeff_derivative,coeff_zero]
 have h1:(((cR:Jf9 A).coeff k).coeff j).coeff (i+1)=0:=by rw[cS];simp
 rw[h1,zero_mul,zero_add]
 cases k with
 | zero=> simp
 | succ k'=>
   simp only[Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,coeff_derivative]
   rw[show ((j:Polynomial A)+1)=C ((j:A)+1) by simp,coeff_mul_C]
   have h2:(((cR:Jf9 A).coeff k').coeff (j+1)).coeff i=0:=by rw[cS];simp
   rw[h2,zero_mul,coeff_zero,coeff_zero]
lemma wlx [CharP A 2] (P:Jf9 A):JfU (P^2)=0:=by
 rw[sq,urS]
 have h2:(2:Jf9 A)=0:=by
  ext k j i;rw[show (2:Jf9 A)=cC 2 by rfl,cM,coeff_zero]
  split_ifs<;>simp[CharTwo.two_eq_zero]
 calc
  JfU P*P+P*JfU P
   = (2:Jf9 A)*(P*JfU P):=by ring
  _=0:=by rw[h2,zero_mul]
lemma eI [CharP A 2]:
  JfU ((cY:Jf9 A)+cX*cR)=0:=by
 rw[u37,urS,yIx,eG,wlw]
 have h2:(2:Jf9 A)=0:=by
  ext k j i;rw[show (2:Jf9 A)=cC 2 by rfl,cM,coeff_zero]
  split_ifs<;>simp[CharTwo.two_eq_zero]
 calc
  cR+(1*cR+cX*0)=(2:Jf9 A)*cR:=by ring
  _=0:=by rw[h2,zero_mul]
lemma JXP (P:Jf9 A) (n:ℕ) (hP:JfU P=0):
  JfU (P^n)=0:=by
 induction n with
 | zero=>
   rw[pow_zero];exact JZZ 1
 | succ n ih=>
   rw[pow_succ,urS,ih,hP,zero_mul,mul_zero,add_zero]
noncomputable def ucS (e:ℕ × ℕ × ℕ × ℕ):Jf9 A:=
 cR^e.1*(cY+cX*cR)^e.2.1*(cX^2)^e.2.2.2*(cY^2)^e.2.2.1
lemma wly [CharP A 2] (e:ℕ × ℕ × ℕ × ℕ):
  JfU (ucS (A:=A) e)=0:=by
 unfold ucS
 have h1:JfU (cR (A:=A)^e.1)=0:=JXP _ _ wlw
 have h2:JfU ((cY (A:=A)+cX*cR)^e.2.1)=0:=
  JXP _ _ eI
 have h3:JfU ((cX (A:=A)^2)^e.2.2.2)=0:=
  JXP _ _ (wlx cX)
 have h4:JfU ((cY (A:=A)^2)^e.2.2.1)=0:=
  JXP _ _ (wlx cY)
 simp[urS,h1,h2,h3,h4]
lemma wlz (k r b a:ℕ) (hr:r<2) (k' j' i':ℕ):
  (((ucS (A:=A) (k,r,b,a)).coeff k').coeff j').coeff i' =
   if r=0 then
    (if k'=k/\j'=2*b/\i'=2*a then 1 else 0)
   else
    (if (k'=k/\j'=2*b+1/\i'=2*a)\/
      (k'=k+1/\j'=2*b/\i'=2*a+1) then 1 else 0):=by
 have a8: ∀ (m n l:ℕ),
   (cR (A:=A)^m*cY^n*cX^l)=monomial m (monomial n (monomial l 1)):=by
  intro m n l
  unfold cR cY cX
  rw[← C_mul_X_pow_eq_monomial,← C_mul_X_pow_eq_monomial,← C_mul_X_pow_eq_monomial,
   map_one,one_mul,map_mul,map_pow,map_pow,map_pow]
  ring
 have aj:r=0\/r=1:=by omega
 rcases aj with rfl|rfl
 ·have ai:ucS (A:=A) (k,0,b,a) =
    cR^k*cY^(2*b)*cX^(2*a):=by
   unfold ucS;rw[pow_zero,mul_one,← pow_mul,← pow_mul];ring
  rw[ai,a8]
  simp only[↓reduceIte,coeff_monomial]
  by_cases h1:k'=k<;>by_cases h2:j'=2*b<;>by_cases h3:i'=2*a <;>
   simp[h1,h2,h3,eq_comm]
 ·have ai:ucS (A:=A) (k,1,b,a) =
    cR^k*cY^(2*b+1)*cX^(2*a) +
    cR^(k+1)*cY^(2*b)*cX^(2*a+1):=by
   unfold ucS;rw[pow_one,← pow_mul,← pow_mul]
   have am:(cX:Jf9 A)^(2*a+1)=cX*cX^(2*a):=by rw[pow_succ']
   have ak:(cY:Jf9 A)^(2*b+1)=cY*cY^(2*b):=by rw[pow_succ']
   have al:(cR:Jf9 A)^(k+1)=cR*cR^k:=by rw[pow_succ']
   rw[am,ak,al];ring
  rw[ai,a8,a8,coeff_add,coeff_add,coeff_add]
  simp only[one_ne_zero,↓reduceIte]
  by_cases hA:k'=k/\j'=2*b+1/\i'=2*a
  ·rcases hA with ⟨rfl,rfl,rfl⟩
   have a9: ¬ (k'+1=k'):=by omega
   simp[coeff_monomial,a9]
  ·by_cases hB:k'=k+1/\j'=2*b/\i'=2*a+1
   ·rcases hB with ⟨rfl,rfl,rfl⟩
    have a9: ¬ (k=k+1):=by omega
    simp[coeff_monomial,a9]
   ·simp only[hA,hB,or_self,↓reduceIte]
    have h1:(((monomial k (monomial (2*b+1) (monomial (2*a) (1:A)))).coeff k').coeff j').coeff i'=0:=by
     by_cases hk:k=k'
     ·subst hk
      by_cases hj:2*b+1=j'
      ·subst hj
       have hi:2*a≠i':=fun h=> hA ⟨rfl,rfl,h.symm⟩
       simp[coeff_monomial,hi]
      ·simp[coeff_monomial,hj]
     ·simp[coeff_monomial,hk]
    have h2:(((monomial (k+1) (monomial (2*b) (monomial (2*a+1) (1:A)))).coeff k').coeff j').coeff i'=0:=by
     by_cases hk:k+1=k'
     ·subst hk
      by_cases hj:2*b=j'
      ·subst hj
       have hi:2*a+1≠i':=fun h=> hB ⟨rfl,rfl,h.symm⟩
       simp[coeff_monomial,hi]
      ·simp[coeff_monomial,hj]
     ·simp[coeff_monomial,hk]
    rw[h1,h2,add_zero]
lemma uha {wY W s:ℕ} (ai:0<wY) (c:Jsx wY W s->A) (k' j' i':ℕ):
  (((∑ e:Jsx wY W s,cC (c e)*ucS e.1).coeff k').coeff j').coeff i' =
   if j' % 2=0/\i' % 2=0 then
    if h:(k',0,j'/2,i'/2)∈ulV wY W s then c ⟨_,h⟩ else 0
   else if j' % 2=1/\i' % 2=0 then
    if h:(k',1,j'/2,i'/2)∈ulV wY W s then c ⟨_,h⟩ else 0
   else if j' % 2=0/\i' % 2=1/\0<k' then
    if h:(k' - 1,1,j'/2,i'/2)∈ulV wY W s then c ⟨_,h⟩ else 0
   else 0:=by
 classical
 have hmul: ∀ (a:A) (P:Jf9 A) (k j i:ℕ),
   (((cC a*P).coeff k).coeff j).coeff i=a*(((P.coeff k).coeff j).coeff i):=by
  intro a P k j i;unfold cC;simp[coeff_C_mul]
 rw[udi,udi,udi]
 simp_rw[hmul]
 have a8: ∀ e:Jsx wY W s,
   c e*(((ucS (A:=A) e.1).coeff k').coeff j').coeff i' =
   if (e.1.2.1=0/\k'=e.1.1/\j'=2*e.1.2.2.1/\i'=2*e.1.2.2.2)\/
     (e.1.2.1=1/\((k'=e.1.1/\j'=2*e.1.2.2.1+1/\i'=2*e.1.2.2.2)\/
             (k'=e.1.1+1/\j'=2*e.1.2.2.1/\i'=2*e.1.2.2.2+1))) then c e else 0:=by
  intro ⟨⟨k,r,b,a⟩,he⟩
  have hr:=((uew wY W s ai k r b a).mp he).1
  rw[wlz k r b a hr]
  have a9:r=0\/r=1:=by omega
  rcases a9 with rfl|rfl <;>
   simp only[↓reduceIte,one_ne_zero,zero_ne_one,false_and,true_and,false_or,or_false] <;>
   split_ifs<;>simp
 simp_rw[a8]
 by_cases h00:j' % 2=0/\i' % 2=0
 ·simp only[h00,↓reduceIte]
  rcases h00 with ⟨hj,hi⟩
  by_cases hmem:(k',0,j'/2,i'/2)∈ulV wY W s
  ·rw[dif_pos hmem,Finset.sum_eq_single ⟨(k',0,j'/2,i'/2),hmem⟩]
   ·simp;omega
   ·intro ⟨⟨k,r,b,a⟩,he⟩ _ hne
    split_ifs with hcond
    ·exfalso;apply hne;apply Subtype.ext
     rcases hcond with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩⟩ <;>
      [simp;omega;omega]
    ·rfl
   ·intro h;exact absurd (Finset.mem_univ _) h
  ·rw[dif_neg hmem]
   apply Finset.sum_eq_zero
   intro ⟨⟨k,r,b,a⟩,he⟩ _
   split_ifs with hcond
   ·exfalso;apply hmem
    rcases hcond with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩⟩
    ·simpa using he
    ·omega
    ·omega
   ·rfl
 ·simp only[h00,↓reduceIte]
  by_cases h10:j' % 2=1/\i' % 2=0
  ·simp only[h10,↓reduceIte]
   rcases h10 with ⟨hj,hi⟩
   by_cases hmem:(k',1,j'/2,i'/2)∈ulV wY W s
   ·rw[dif_pos hmem,Finset.sum_eq_single ⟨(k',1,j'/2,i'/2),hmem⟩]
    ·simp;omega
    ·intro ⟨⟨k,r,b,a⟩,he⟩ _ hne
     split_ifs with hcond
     ·exfalso;apply hne;apply Subtype.ext
      rcases hcond with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩⟩ <;>
       [omega;(ext<;>dsimp<;>omega);omega]
     ·rfl
    ·intro h;exact absurd (Finset.mem_univ _) h
   ·rw[dif_neg hmem]
    apply Finset.sum_eq_zero
    intro ⟨⟨k,r,b,a⟩,he⟩ _
    split_ifs with hcond
    ·exfalso;apply hmem
     rcases hcond with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩⟩
     ·omega
     ·have:(2*b+1)/2=b:=by omega
      have:(2*a)/2=a:=by omega
      simpa [*] using he
     ·omega
    ·rfl
  ·simp only[h10,↓reduceIte]
   by_cases h01:j' % 2=0/\i' % 2=1/\0<k'
   ·simp only[h01,↓reduceIte]
    rcases h01 with ⟨hj,hi,hk⟩
    by_cases hmem:(k' - 1,1,j'/2,i'/2)∈ulV wY W s
    ·rw[dif_pos hmem,Finset.sum_eq_single ⟨(k' - 1,1,j'/2,i'/2),hmem⟩]
     ·simp;omega
     ·intro ⟨⟨k,r,b,a⟩,he⟩ _ hne
      split_ifs with hcond
      ·exfalso;apply hne;apply Subtype.ext
       rcases hcond with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩⟩ <;>
        [omega;omega;(ext<;>dsimp<;>omega)]
      ·rfl
     ·intro h;exact absurd (Finset.mem_univ _) h
    ·rw[dif_neg hmem]
     apply Finset.sum_eq_zero
     intro ⟨⟨k,r,b,a⟩,he⟩ _
     split_ifs with hcond
     ·exfalso;apply hmem
      rcases hcond with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩⟩
      ·omega
      ·omega
      ·have h1:k+1-1=k:=by omega
       have h2:(2*b)/2=b:=by omega
       have h3:(2*a+1)/2=a:=by omega
       simpa [h1,h2,h3] using he
     ·rfl
   ·simp only[h01,↓reduceIte]
    apply Finset.sum_eq_zero
    intro ⟨⟨k,r,b,a⟩,he⟩ _
    split_ifs with hcond
    ·exfalso
     rcases hcond with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩⟩ <;>
      omega
    ·rfl
theorem upr [CharP A 2] {wY W s:ℕ} (aJ:1<=wY) (Q:Jf9 A):
  (JfU Q=0/\Q.natDegree<=s/\wdeg wY Q<=W) ↔
   ∃! c:Jsx wY W s->A,Q = ∑ e:Jsx wY W s,cC (c e)*ucS e.1:=by
 have a8:0<wY:=by omega
 have aF: ∀ c1 c2:Jsx wY W s->A,
   (∑ e,cC (c1 e)*ucS (A:=A) e.1)=(∑ e,cC (c2 e)*ucS e.1)->c1=c2:=by
  intro c1 c2 heq
  funext ⟨⟨k,r,b,a⟩,he⟩
  have hr:=((uew wY W s a8 k r b a).mp he).1
  have aG:r=0\/r=1:=by omega
  rcases aG with rfl|rfl
  ·have h:=congrArg (fun P:Jf9 A=> ((P.coeff k).coeff (2*b)).coeff (2*a)) heq
   rw[uha a8,uha a8] at h
   simpa [he] using h
  ·have h:=congrArg (fun P:Jf9 A=> ((P.coeff k).coeff (2*b+1)).coeff (2*a)) heq
   rw[uha a8,uha a8] at h
   have aC:(2*b+1) % 2=1:=by omega
   have aA:(2*a) % 2=0:=by omega
   have aw:(2*b+1)/2=b:=by omega
   have aD:(2*a)/2=a:=by omega
   simpa [aC,aA,aw,aD,he] using h
 constructor
 ·rintro ⟨hDQ,hdeg,hw⟩
  let c:Jsx wY W s->A:=fun ⟨⟨k,r,b,a⟩,_⟩=>
   if r=0 then ((Q.coeff k).coeff (2*b)).coeff (2*a)
   else ((Q.coeff k).coeff (2*b+1)).coeff (2*a)
  have aq:Q = ∑ e:Jsx wY W s,cC (c e)*ucS e.1:=by
   have ai: ∀ k j i,
     ((Q.coeff k).coeff j).coeff (i+1)*((i+1:ℕ):A) +
     (if k=0 then 0 else ((Q.coeff (k-1)).coeff (j+1)).coeff i*((j+1:ℕ):A))=0:=by
    intro k j i
    have h:=congrArg (fun P:Jf9 A=> ((P.coeff k).coeff j).coeff i) hDQ
    rw[uhv,coeff_add,coeff_add,coeff_dXBi,coeff_derivative,coeff_zero] at h
    cases k with
    | zero=> simpa using h
    | succ k'=>
      simp only[Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,coeff_derivative] at h
      rw[show ((j:Polynomial A)+1)=C ((j:A)+1) by simp,coeff_mul_C] at h
      simpa [Nat.cast_add,Nat.cast_one] using h
   have a9: ∀ (a:A) (n:ℕ),n % 2=1->a*(n:A)=a:=by
    intro a n hn
    have:(n:A)=1:=by
     rw[show n=2*(n/2)+1 by omega]
     push_cast;simp[CharTwo.two_eq_zero]
    rw[this,mul_one]
   have aj: ∀ (a:A) (n:ℕ),n % 2=0->a*(n:A)=0:=by
    intro a n hn
    have:(n:A)=0:=by
     rw[show n=2*(n/2) by omega]
     push_cast;simp[CharTwo.two_eq_zero]
    rw[this,mul_zero]
   have h11: ∀ k j i,j % 2=1->i % 2=1->((Q.coeff k).coeff j).coeff i=0:=by
    intro k j i hj hi
    have h:=ai (k+1) (j-1) i
    have ak:(i+1) % 2=0:=by omega
    have ao:j-1+1=j:=by omega
    simp only[Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,ao] at h
    rw[aj _ _ ak,zero_add,a9 _ _ hj] at h
    exact h
   have aB: ∀ j i,j % 2=0->i % 2=1->((Q.coeff 0).coeff j).coeff i=0:=by
    intro j i _ hi
    have h:=ai 0 j (i-1)
    have ak:i-1+1=i:=by omega
    simp only[↓reduceIte,add_zero,ak] at h
    rw[a9 _ _ hi] at h
    exact h
   have h_match': ∀ k j i,0<k->j % 2=0->i % 2=1 →
     ((Q.coeff k).coeff j).coeff i=((Q.coeff (k-1)).coeff (j+1)).coeff (i-1):=by
    intro k j i hk hj hi
    have h:=ai k j (i-1)
    have ak:i-1+1=i:=by omega
    have ao:(j+1) % 2=1:=by omega
    have aI:k≠0:=by omega
    simp only[aI,↓reduceIte,ak] at h
    rw[a9 _ _ hi,a9 _ _ ao] at h
    have hadd:=congrArg (·+((Q.coeff (k-1)).coeff (j+1)).coeff (i-1)) h
    rw[add_assoc,CharTwo.add_self_eq_zero,add_zero,zero_add] at hadd
    exact hadd
   have av: ∀ j i,j % 2=1->i % 2=0->((Q.coeff s).coeff j).coeff i=0:=by
    intro j i hj _
    have h:=ai (s+1) (j-1) i
    have ao:j-1+1=j:=by omega
    have aH:Q.coeff (s+1)=0:=coeff_eq_zero_of_natDegree_lt (by omega)
    simp only[Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,ao,aH,coeff_zero,zero_mul,zero_add] at h
    rw[a9 _ _ hj] at h
    exact h
   ext k' j' i'
   rw[uha a8]
   by_cases h00:j' % 2=0/\i' % 2=0
   ·simp only[h00,↓reduceIte]
    rcases h00 with ⟨hj,hi⟩
    by_cases hmem:(k',0,j'/2,i'/2)∈ulV wY W s
    ·rw[dif_pos hmem];dsimp[c];simp[show 2*(j'/2)=j' by omega,show 2*(i'/2)=i' by omega]
    ·rw[dif_neg hmem]
     by_contra hnz
     apply hmem
     rw[uew wY W s a8]
     have am:k'<=s:=le_trans (le_natDegree_of_ne_zero (fun h0=> hnz (by simp[h0]))) hdeg
     have al:=(ug4 wY W Q).mp hw k' j' i' hnz
     refine ⟨by omega,by omega,?_⟩
     have:2*(j'/2)=j':=by omega
     have:2*(i'/2)=i':=by omega
     nlinarith
   ·simp only[h00,↓reduceIte]
    by_cases h10:j' % 2=1/\i' % 2=0
    ·simp only[h10,↓reduceIte]
     rcases h10 with ⟨hj,hi⟩
     by_cases hmem:(k',1,j'/2,i'/2)∈ulV wY W s
     ·rw[dif_pos hmem];dsimp[c]
      simp[show 2*(j'/2)+1=j' by omega,show 2*(i'/2)=i' by omega]
     ·rw[dif_neg hmem]
      by_contra hnz
      apply hmem
      rw[uew wY W s a8]
      have am:k'<=s:=le_trans (le_natDegree_of_ne_zero (fun h0=> hnz (by simp[h0]))) hdeg
      have hk_lt:k'<s:=by
       by_contra hge
       have aL:k'=s:=by omega
       subst aL;exact hnz (av j' i' hj hi)
      have al:=(ug4 wY W Q).mp hw k' j' i' hnz
      refine ⟨by omega,by omega,?_⟩
      have:2*(j'/2)+1=j':=by omega
      have:2*(i'/2)=i':=by omega
      nlinarith
    ·simp only[h10,↓reduceIte]
     by_cases h01:j' % 2=0/\i' % 2=1/\0<k'
     ·simp only[h01,↓reduceIte]
      rcases h01 with ⟨hj,hi,hk⟩
      rw[h_match' k' j' i' hk hj hi]
      by_cases hmem:(k' - 1,1,j'/2,i'/2)∈ulV wY W s
      ·rw[dif_pos hmem];dsimp[c]
       simp[show 2*(j'/2)+1=j'+1 by omega,show 2*(i'/2)=i' - 1 by omega]
      ·rw[dif_neg hmem]
       by_contra hnz
       apply hmem
       rw[uew wY W s a8]
       have am:k'<=s:=by
        rw[← h_match' k' j' i' hk hj hi] at hnz
        exact le_trans (le_natDegree_of_ne_zero (fun h0=> hnz (by simp[h0]))) hdeg
       have al:(i' - 1)+(j'+1)*wY+(k' - 1)*(wY-1)<=W:=
        (ug4 wY W Q).mp hw (k' - 1) (j'+1) (i' - 1) hnz
       refine ⟨by omega,by omega,?_⟩
       have:2*(j'/2)=j':=by omega
       have:2*(i'/2)=i' - 1:=by omega
       nlinarith
     ·simp only[h01,↓reduceIte]
      have ap:(j' % 2=1/\i' % 2=1)\/(k'=0/\j' % 2=0/\i' % 2=1):=by omega
      rcases ap with ⟨hj,hi⟩|⟨rfl,hj,hi⟩
      ·exact h11 k' j' i' hj hi
      ·exact aB j' i' hj hi
  exact ⟨c,aq,fun c' hc'=> aF c' c (hc'.symm.trans aq)⟩
 ·rintro ⟨c,rfl,_⟩
  refine ⟨?_,?_,?_⟩
  ·
   have hlin: ∀ (s':Finset (Jsx wY W s)) (f:Jsx wY W s->Jf9 A),
     JfU (∑ e∈s',f e) = ∑ e∈s',JfU (f e):=by
    intro s' f;classical
    induction s' using Finset.induction_on with
    | empty=> ext k j i;simp[uhv,coeff_dXBi]
    | insert a s' ha ih=> rw[Finset.sum_insert ha,u37,ih,Finset.sum_insert ha]
   rw[hlin]
   apply Finset.sum_eq_zero
   intro e _
   rw[urS,JZZ,wly,zero_mul,mul_zero,add_zero]
  ·rw[natDegree_le_iff_coeff_eq_zero]
   intro k' hk'
   ext j' i'
   rw[uha a8,coeff_zero,coeff_zero]
   by_cases h00:j' % 2=0/\i' % 2=0
   ·simp only[h00,↓reduceIte]
    by_cases hmem1:(k',0,j'/2,i'/2)∈ulV wY W s
    ·exfalso;have:=((uew wY W s a8 _ _ _ _).mp hmem1).2.1;omega
    ·simp[hmem1]
   ·simp only[h00,↓reduceIte]
    by_cases h10:j' % 2=1/\i' % 2=0
    ·simp only[h10,↓reduceIte]
     by_cases hmem2:(k',1,j'/2,i'/2)∈ulV wY W s
     ·exfalso;have:=((uew wY W s a8 _ _ _ _).mp hmem2).2.1;omega
     ·simp[hmem2]
    ·simp only[h10,↓reduceIte]
     by_cases h01:j' % 2=0/\i' % 2=1/\0<k'
     ·simp only[h01,↓reduceIte]
      by_cases hmem3:(k' - 1,1,j'/2,i'/2)∈ulV wY W s
      ·exfalso;have:=((uew wY W s a8 _ _ _ _).mp hmem3).2.1;omega
      ·simp[hmem3]
     ·simp[h01]
  ·rw[ug4]
   intro k' j' i' hne
   rw[uha a8] at hne
   by_cases h00:j' % 2=0/\i' % 2=0
   ·simp only[h00,↓reduceIte] at hne
    by_cases hmem1:(k',0,j'/2,i'/2)∈ulV wY W s
    ·have hw:=((uew wY W s a8 _ _ _ _).mp hmem1).2.2
     have:2*(j'/2)=j':=by omega
     have:2*(i'/2)=i':=by omega
     nlinarith
    ·simp[hmem1] at hne
   ·simp only[h00,↓reduceIte] at hne
    by_cases h10:j' % 2=1/\i' % 2=0
    ·simp only[h10,↓reduceIte] at hne
     by_cases hmem2:(k',1,j'/2,i'/2)∈ulV wY W s
     ·have hw:=((uew wY W s a8 _ _ _ _).mp hmem2).2.2
      have:2*(j'/2)+1=j':=by omega
      have:2*(i'/2)=i':=by omega
      nlinarith
     ·simp[hmem2] at hne
    ·simp only[h10,↓reduceIte] at hne
     by_cases h01:j' % 2=0/\i' % 2=1/\0<k'
     ·simp only[h01,↓reduceIte] at hne
      by_cases hmem3:(k' - 1,1,j'/2,i'/2)∈ulV wY W s
      ·have hw:=((uew wY W s a8 _ _ _ _).mp hmem3).2.2
       have h1:2*(j'/2)=j':=by omega
       have h2:2*(i'/2)+1=i':=by omega
       have aK:1<=k':=h01.2.2
       have h3:(k' - 1)*(wY-1)+1*wY=k'*(wY-1)+1:=by zify [aJ,aK];ring
       nlinarith
      ·simp[hmem3] at hne
     ·simp[h01] at hne
end ContactBasis
abbrev JsD (A:Type*) [CommRing A]:=Polynomial (Polynomial (Polynomial A))
section LocalRing
variable {A:Type*} [CommRing A]
noncomputable def JQF (a:A):JsD A:=C (C (C a))
noncomputable def JQX:JsD A:=C (C X)
noncomputable def JQY:JsD A:=C X
noncomputable def JQZ:JsD A:=X
noncomputable def JQT:JsD A:=JQY^2+JQZ*JQX^2
noncomputable def JQK (H:JsD A) (p q:ℕ):Polynomial A:=(H.coeff p).coeff q
def JsG (H:JsD A) (m:ℕ):Prop:=
 ∀ p q,p+q < m->JQK H p q=0
lemma unY (H:JsD A):JsG H 0:=by
 intro p q hpq;omega
lemma u3K (m:ℕ):JsG (0:JsD A) m:=by
 intro p q _;simp[JQK]
lemma uwI {H1 H2:JsD A} {m:ℕ} (h1:JsG H1 m) (h2:JsG H2 m):
  JsG (H1+H2) m:=by
 intro p q hpq
 have ha:=h1 p q hpq
 have hb:=h2 p q hpq
 unfold JQK at ha hb ⊢
 simp[ha,hb]
lemma uxQ {H1 H2:JsD A} {m:ℕ} (h1:JsG H1 m) (h2:JsG H2 m):
  JsG (H1-H2) m:=by
 intro p q hpq
 have ha:=h1 p q hpq
 have hb:=h2 p q hpq
 unfold JQK at ha hb ⊢
 simp[ha,hb]
lemma upx {ι:Type*} (S:Finset ι) (f:ι->JsD A) {m:ℕ}
  (hf: ∀ i∈S,JsG (f i) m):JsG (∑ i∈S,f i) m:=by
 classical
 induction S using Finset.induction_on with
 | empty=> simp[u3K]
 | insert a S ha ih=>
   rw[Finset.sum_insert ha]
   exact uwI (hf a (Finset.mem_insert_self _ _))
    (ih fun y hy=> hf y (Finset.mem_insert_of_mem hy))
lemma u1J {H:JsD A} {m1 m2:ℕ} (a8:m1<=m2) (h:JsG H m2):
 JsG H m1:=fun p q hpq=> h p q (lt_of_lt_of_le hpq a8)
lemma ulc {H1 H2:JsD A} {m1 m2:ℕ} (h1:JsG H1 m1) (h2:JsG H2 m2):
  JsG (H1*H2) (m1+m2):=by
 intro p q hpq
 unfold JQK
 rw[coeff_mul,udi]
 apply Finset.sum_eq_zero
 intro x hx
 rw[coeff_mul]
 apply Finset.sum_eq_zero
 intro y hy
 have hpx:=Finset.mem_antidiagonal.mp hx
 have hqy:=Finset.mem_antidiagonal.mp hy
 by_cases hlt1:x.1+y.1 < m1
 ·have hz:=h1 x.1 y.1 hlt1;unfold JQK at hz;rw[hz,zero_mul]
 ·have a8:x.2+y.2 < m2:=by omega
  have hz:=h2 x.2 y.2 a8;unfold JQK at hz;rw[hz,mul_zero]
lemma dO:JsG (JQY:JsD A) 1:=by
 intro p q hpq
 have hp:p=0:=by omega
 have hq:q=0:=by omega
 subst hp;subst hq;simp[JQK,JQY]
lemma dS:JsG (JQZ:JsD A) 1:=by
 intro p q hpq
 have hp:p=0:=by omega
 have hq:q=0:=by omega
 subst hp;subst hq;simp[JQK,JQZ]
lemma d_:JsG (JQT:JsD A) 1:=by
 unfold JQT
 apply uwI
 ·rw[sq];exact u1J (by omega) (ulc dO dO)
 ·exact u1J (by omega) (ulc dS (unY _))
lemma dT {H:JsD A} {k:ℕ} (h:JsG H k) (n:ℕ):
  JsG (H^n) (k*n):=by
 induction n with
 | zero=> simp[unY]
 | succ n ih=>
   rw[pow_succ,Nat.mul_succ]
   exact ulc ih h
theorem JXX [IsDomain A] {F V:JsD A} {k l:ℕ}
  (aD:JsG F k) (aC: ∃ p q,p+q=k/\JQK F p q≠0)
  (ak: ¬ JsG V l): ¬ JsG (F*V) (k+l):=by
 classical
 have aj: ∃ d<l,∃ p q,p+q=d/\JQK V p q≠0:=by
  unfold JsG at ak;push Not at ak
  rcases ak with ⟨p,q,hpq,hne⟩
  exact ⟨p+q,hpq,p,q,rfl,hne⟩
 obtain ⟨d,hd_lt,aA,aB⟩:
   ∃ d<l,(∃ p q,p+q=d/\JQK V p q≠0)/\JsG V d:=by
  refine ⟨Nat.find aj,(Nat.find_spec aj).1,(Nat.find_spec aj).2,?_⟩
  intro p q hpq
  by_contra hne
  exact Nat.find_min aj hpq ⟨lt_trans hpq (Nat.find_spec aj).1,p,q,rfl,hne⟩
 obtain ⟨pF,hpF_le,aq,al⟩:
   ∃ pF≤k,JQK F pF (k-pF)≠0/\∀ p≤k,pF<p->JQK F p (k-p)=0:=by
  let sF:=(Finset.range (k+1)).filter fun p=> JQK F p (k-p)≠0
  have a9:sF.Nonempty:=by
   rcases aC with ⟨p,q,hpq,hne⟩
   refine ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩⟩
   rwa [show k-p=q by omega]
  refine ⟨sF.max' a9,
   Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem sF a9)).1),
   (Finset.mem_filter.mp (Finset.max'_mem sF a9)).2,?_⟩
  intro p hp hgt
  by_contra hnz
  exact not_lt_of_ge (Finset.le_max' sF p (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hnz⟩)) hgt
 obtain ⟨pV,hpV_le,aw,am⟩:
   ∃ pV≤d,JQK V pV (d-pV)≠0/\∀ p≤d,pV<p->JQK V p (d-p)=0:=by
  let sV:=(Finset.range (d+1)).filter fun p=> JQK V p (d-p)≠0
  have a8:sV.Nonempty:=by
   rcases aA with ⟨p,q,hpq,hne⟩
   refine ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩⟩
   rwa [show d-p=q by omega]
  refine ⟨sV.max' a8,
   Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem sV a8)).1),
   (Finset.mem_filter.mp (Finset.max'_mem sV a8)).2,?_⟩
  intro p hp hgt
  by_contra hnz
  exact not_lt_of_ge (Finset.le_max' sV p (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hnz⟩)) hgt
 intro hFV
 have ai:=hFV (pF+pV) ((k-pF)+(d-pV)) (by omega)
 unfold JQK at ai
 rw[coeff_mul,udi] at ai
 have ap:(∑ x∈Finset.antidiagonal (pF+pV),(F.coeff x.1*V.coeff x.2).coeff ((k-pF)+(d-pV))) =
   JQK F pF (k-pF)*JQK V pV (d-pV):=by
  rw[Finset.sum_eq_single (pF,pV)]
  ·rw[coeff_mul]
   rw[Finset.sum_eq_single (k-pF,d-pV)]
   ·rfl
   ·intro y hy hne
    have av:=Finset.mem_antidiagonal.mp hy
    have hne': ¬ (y.1=k-pF/\y.2=d-pV):=fun ⟨h1,h2⟩=> hne (Prod.ext h1 h2)
    by_cases hlt1:pF+y.1<k
    ·have hz:=aD pF y.1 hlt1;unfold JQK at hz;rw[hz,zero_mul]
    ·have ao:pV+y.2<d:=by omega
     have hz:=aB pV y.2 ao;unfold JQK at hz;rw[hz,mul_zero]
   ·intro hnot;exact (hnot (Finset.mem_antidiagonal.mpr rfl)).elim
  ·intro x hx hne
   rw[coeff_mul]
   apply Finset.sum_eq_zero
   intro y hy
   have hx_sum:=Finset.mem_antidiagonal.mp hx
   have av:=Finset.mem_antidiagonal.mp hy
   have hne': ¬ (x.1=pF/\x.2=pV):=fun ⟨h1,h2⟩=> hne (Prod.ext h1 h2)
   by_cases hlt1:x.1+y.1<k
   ·have hz:=aD x.1 y.1 hlt1;unfold JQK at hz;rw[hz,zero_mul]
   ·by_cases ao:x.2+y.2<d
    ·have hz:=aB x.2 y.2 ao;unfold JQK at hz;rw[hz,mul_zero]
    ·have heq1:x.1+y.1=k:=by omega
     have heq2:x.2+y.2=d:=by omega
     by_cases hx1:x.1>pF
     ·have hz:=al x.1 (by omega) hx1
      unfold JQK at hz
      have:y.1=k-x.1:=by omega
      rw[this,hz,zero_mul]
     ·have aI:x.2>pV:=by omega
      have hz:=am x.2 (by omega) aI
      unfold JQK at hz
      have:y.2=d-x.2:=by omega
      rw[this,hz,mul_zero]
  ·intro hnot;exact (hnot (Finset.mem_antidiagonal.mpr rfl)).elim
 rw[ap] at ai
 exact mul_ne_zero aq aw ai
def uvv (m s:ℕ):Finset (ℕ × ℕ × ℕ × ℕ):=
 (Finset.range (min (s+1) m)).biUnion fun q=>
  let mq:=m-q
  let tri:=(Finset.range mq).biUnion fun a=> (Finset.range (mq-a)).image fun b=> (a,b)
  (tri.image fun ab=> (q,0,ab.1,ab.2)) ∪
  (if q+1<=s then tri.image fun ab=> (q,1,ab.1,ab.2) else ∅) ∪
  (if q+2<=s then
   ((Finset.Ico 2 (s-q+1)).biUnion fun j=>
    (Finset.range mq).image fun b=> (q,j,0,b))
  else ∅)
abbrev Jsr (m s:ℕ):={ e:ℕ × ℕ × ℕ × ℕ // e∈uvv m s }
lemma ujg (m s q j a b:ℕ):
  (q,j,a,b)∈uvv m s ↔
   q+j<=s/\q+a+b < m/\(j<2\/a=0):=by
 unfold uvv
 simp only[Finset.mem_biUnion,Finset.mem_range,Finset.mem_union,Finset.mem_image,
  Finset.mem_Ico,Prod.mk.injEq]
 constructor
 ·rintro ⟨q',hq',hmem⟩
  rcases hmem with (⟨⟨a',b'⟩,⟨a'',ha'',b'',hb'',rfl,rfl⟩,rfl,rfl,rfl,rfl⟩|h1)|h2
  ·exact ⟨by omega,by omega,Or.inl (by omega)⟩
  ·split_ifs at h1 with hqs
   ·simp only[Finset.mem_image,Finset.mem_biUnion,Finset.mem_range,Prod.mk.injEq] at h1
    rcases h1 with ⟨⟨a',b'⟩,⟨a'',ha'',b'',hb'',rfl,rfl⟩,rfl,rfl,rfl,rfl⟩
    exact ⟨by omega,by omega,Or.inl (by omega)⟩
   ·simp at h1
  ·split_ifs at h2 with hqs
   ·simp only[Finset.mem_biUnion,Finset.mem_Ico,Finset.mem_image,Finset.mem_range,
     Prod.mk.injEq] at h2
    rcases h2 with ⟨j',hj',b',hb',rfl,rfl,rfl,rfl⟩
    exact ⟨by omega,by omega,Or.inr rfl⟩
   ·simp at h2
 ·rintro ⟨hqs,hlt,hja⟩
  refine ⟨q,by omega,?_⟩
  rcases (show j=0\/j=1\/2<=j by omega) with rfl|rfl|hj2
  ·left;left
   exact ⟨(a,b),⟨a,by omega,b,by omega,by simp⟩,by simp⟩
  ·left;right
   have h1:q+1<=s:=by omega
   simp only[h1,↓reduceIte,Finset.mem_image,Finset.mem_biUnion,Finset.mem_range,Prod.mk.injEq]
   exact ⟨(a,b),⟨a,by omega,b,by omega,by simp⟩,by simp⟩
  ·right
   have a8:a=0:=by omega
   subst a8
   have h2:q+2<=s:=by omega
   simp only[h2,↓reduceIte,Finset.mem_biUnion,Finset.mem_Ico,Finset.mem_image,
    Finset.mem_range,Prod.mk.injEq]
   exact ⟨j,⟨hj2,by omega⟩,b,by omega,by simp⟩
lemma card_tri (n:ℕ):
  ((Finset.range n).biUnion fun a=> (Finset.range (n-a)).image fun b=> (a,b)).card =
   n*(n+1)/2:=by
 rw[Finset.card_biUnion]
 ·trans ∑ a∈Finset.range n,(n-a)
  ·apply Finset.sum_congr rfl
   intro a _
   rw[Finset.card_image_of_injective _ (fun _ _ h=> (Prod.mk.inj h).2),Finset.card_range]
  ·induction n with
   | zero=> simp
   | succ k ih=>
     rw[Finset.sum_range_succ']
     simp only[Nat.sub_zero,Nat.succ_sub_succ_eq_sub]
     rw[ih]
     have:(k+1)*(k+1+1)=k*(k+1)+2*(k+1):=by ring
     omega
 ·intro a1 _ a2 _ hne
  dsimp only[Function.onFun]
  rw[Finset.disjoint_left]
  intro x hx1 hx2
  simp only[Finset.mem_image] at hx1 hx2
  rcases hx1 with ⟨_,_,rfl⟩;rcases hx2 with ⟨_,_,h⟩
  exact hne (Prod.mk.inj h).1.symm
theorem yIN (m s:ℕ):
  (uvv m s).card=Jcl m s:=by
 unfold uvv Jcl
 rw[Finset.card_biUnion]
 ·apply Finset.sum_congr rfl
  intro q hq
  have hq_lt:q < min (s+1) m:=Finset.mem_range.mp hq
  let mq:=m-q
  let tri:=(Finset.range mq).biUnion fun a=> (Finset.range (mq-a)).image fun b=> (a,b)
  let S0:=tri.image fun ab=> (q,0,ab.1,ab.2)
  let S1:=if q+1<=s then tri.image fun ab=> (q,1,ab.1,ab.2) else ∅
  let S2:=if q+2<=s then
    (Finset.Ico 2 (s-q+1)).biUnion fun j=> (Finset.range mq).image fun b=> (q,j,0,b)
   else ∅
  have a9:Disjoint S0 S1:=by
   rw[Finset.disjoint_left];intro x hx0 hx1
   simp only[S0,Finset.mem_image] at hx0;rcases hx0 with ⟨_,_,rfl⟩
   dsimp[S1] at hx1;split_ifs at hx1 with h
   ·simp only[Finset.mem_image] at hx1;rcases hx1 with ⟨_,_,h'⟩;simp at h'
   ·simp at hx1
  have a8:Disjoint (S0 ∪ S1) S2:=by
   rw[Finset.disjoint_left];intro x hx01 hx2
   dsimp[S2] at hx2;split_ifs at hx2 with h
   ·simp only[Finset.mem_biUnion,Finset.mem_Ico,Finset.mem_image] at hx2
    rcases hx2 with ⟨j,hj,_,_,rfl⟩
    rcases Finset.mem_union.mp hx01 with hx0|hx1
    ·simp only[S0,Finset.mem_image] at hx0;rcases hx0 with ⟨_,_,h'⟩
     have:j=0:=(Prod.mk.inj (Prod.mk.inj h').2).1.symm;omega
    ·dsimp[S1] at hx1;split_ifs at hx1 with h1
     ·simp only[Finset.mem_image] at hx1;rcases hx1 with ⟨_,_,h'⟩
      have:j=1:=(Prod.mk.inj (Prod.mk.inj h').2).1.symm;omega
     ·simp at hx1
   ·simp at hx2
  change (S0 ∪ S1 ∪ S2).card=_
  rw[Finset.card_union_of_disjoint a8,Finset.card_union_of_disjoint a9]
  have ai:S0.card=mq*(mq+1)/2:=by
   rw[Finset.card_image_of_injective,card_tri]
   intro ab1 ab2 h
   have h1:=Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2
   exact Prod.ext h1.1 h1.2
  have ak:S1.card=if q+1<=s then mq*(mq+1)/2 else 0:=by
   dsimp[S1];split_ifs with h
   ·rw[Finset.card_image_of_injective,card_tri]
    intro ab1 ab2 h'
    have h1:=Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h').2).2
    exact Prod.ext h1.1 h1.2
   ·simp
  have al:S2.card=if q+2<=s then (s-1-q)*mq else 0:=by
   dsimp[S2];split_ifs with h
   ·rw[Finset.card_biUnion]
    ·trans ∑ _j∈Finset.Ico 2 (s-q+1),mq
     ·apply Finset.sum_congr rfl;intro j _
      rw[Finset.card_image_of_injective _ (fun _ _ h'=> (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h').2).2).2),
       Finset.card_range]
     ·rw[Finset.sum_const,Nat.card_Ico,smul_eq_mul]
      congr 1;omega
    ·intro j1 _ j2 _ hne
     dsimp only[Function.onFun]
     rw[Finset.disjoint_left];intro x hx1 hx2
     simp only[Finset.mem_image] at hx1 hx2
     rcases hx1 with ⟨_,_,rfl⟩;rcases hx2 with ⟨_,_,h'⟩
     exact hne (Prod.mk.inj (Prod.mk.inj h').2).1.symm
   ·simp
  rw[ai,ak,al]
 ·intro q1 _ q2 _ hne
  dsimp only[Function.onFun]
  rw[Finset.disjoint_left];intro x hx1 hx2
  have hq1:x.1=q1:=by
   rcases Finset.mem_union.mp hx1 with h01|h2
   ·rcases Finset.mem_union.mp h01 with h0|h1
    ·simp only[Finset.mem_image] at h0;rcases h0 with ⟨_,_,rfl⟩;rfl
    ·split_ifs at h1<;>[skip;simp at h1]
     simp only[Finset.mem_image] at h1;rcases h1 with ⟨_,_,rfl⟩;rfl
   ·split_ifs at h2<;>[skip;simp at h2]
    simp only[Finset.mem_biUnion,Finset.mem_image] at h2;rcases h2 with ⟨_,_,_,_,rfl⟩;rfl
  have hq2:x.1=q2:=by
   rcases Finset.mem_union.mp hx2 with h01|h2
   ·rcases Finset.mem_union.mp h01 with h0|h1
    ·simp only[Finset.mem_image] at h0;rcases h0 with ⟨_,_,rfl⟩;rfl
    ·split_ifs at h1<;>[skip;simp at h1]
     simp only[Finset.mem_image] at h1;rcases h1 with ⟨_,_,rfl⟩;rfl
   ·split_ifs at h2<;>[skip;simp at h2]
    simp only[Finset.mem_biUnion,Finset.mem_image] at h2;rcases h2 with ⟨_,_,_,_,rfl⟩;rfl
  exact hne (hq1.symm.trans hq2)
lemma u3v (m s:ℕ):
  Fintype.card (Jsr m s)=Jcl m s:=by
 rw[Fintype.card_coe,yIN]
noncomputable def udE (e:ℕ × ℕ × ℕ × ℕ):JsD A:=
 JQY^e.1*JQX^e.2.1*JQZ^e.2.2.1*JQT^e.2.2.2
lemma JXY (q j a b p q':ℕ) (hle:p+q'<=q+a+b):
  JQK (udE (A:=A) (q,j,a,b)) p q' =
   if p=a+b/\q'=q then X^(j+2*b) else 0:=by
 have hU: ∀ b:ℕ,∃ rest:JsD A,JsG rest (b+1)/\
   JQT (A:=A)^b=JQZ^b*JQX^(2*b)+rest:=by
  intro b'
  induction b' with
  | zero=> exact ⟨0,u3K 1,by simp⟩
  | succ b ih=>
    rcases ih with ⟨rest,hrest,hEq⟩
    refine ⟨JQY^2*(JQZ^b*JQX^(2*b))+(JQY^2+JQZ*JQX^2)*rest,?_,?_⟩
    ·apply uwI
     ·have h1:JsG (JQY (A:=A)^2) 2:=by
       rw[show (2:ℕ)=1*2 by rfl];exact dT dO 2
      have h2:JsG (JQZ (A:=A)^b*JQX^(2*b)) b:=by
       simpa using ulc (dT dS b) (unY (JQX^(2*b)))
      exact u1J (by omega) (ulc h1 h2)
     ·have h1:JsG (JQT (A:=A)) 1:=d_
      exact u1J (by omega) (ulc h1 hrest)
    ·rw[pow_succ,hEq,JQT]
     have:JQZ (A:=A)^(b+1)*JQX^(2*(b+1)) =
       (JQZ^b*JQX^(2*b))*(JQZ*JQX^2):=by
      rw[pow_succ,show 2*(b+1)=2*b+2 by omega,pow_add];ring
     rw[this];ring
 rcases hU b with ⟨rest,hrest,hUeq⟩
 have a9:udE (A:=A) (q,j,a,b) =
   JQZ^(a+b)*JQY^q*JQX^(j+2*b) +
   JQY^q*JQX^j*JQZ^a*rest:=by
  unfold udE
  rw[hUeq,pow_add,pow_add];ring
 have a8:JsG (JQY (A:=A)^q*JQX^j*JQZ^a*rest) (q+a+b+1):=by
  have h1:JsG (JQY (A:=A)^q) q:=by
   simpa using dT dO q
  have h2:JsG (JQZ (A:=A)^a) a:=by
   simpa using dT dS a
  have h3:JsG (JQY (A:=A)^q*JQX^j*JQZ^a) (q+a):=by
   have:=ulc (ulc h1 (unY (JQX^j))) h2
   simpa [add_zero] using this
  exact u1J (by omega) (ulc h3 hrest)
 rw[a9]
 have hrb:=a8 p q' (by omega)
 unfold JQK at hrb ⊢
 rw[coeff_add,coeff_add,hrb,add_zero]
 have ai:(JQZ (A:=A)^(a+b)*JQY^q*JQX^(j+2*b)) =
   monomial (a+b) (monomial q (X^(j+2*b))):=by
  unfold JQZ JQY JQX
  rw[← C_mul_X_pow_eq_monomial,← C_mul_X_pow_eq_monomial,map_mul,map_pow,map_pow,map_pow]
  ring
 rw[ai]
 by_cases h1:p=a+b<;>by_cases h2:q'=q<;>simp[h1,h2,coeff_monomial,eq_comm]
lemma yIR {m s:ℕ} {e1 e2:Jsr m s}
  (hp:e1.1.2.2.1+e1.1.2.2.2=e2.1.2.2.1+e2.1.2.2.2)
  (hq:e1.1.1=e2.1.1)
  (hR:e1.1.2.1+2*e1.1.2.2.2=e2.1.2.1+2*e2.1.2.2.2):
  e1=e2:=by
 rcases e1 with ⟨⟨q1,j1,a1,b1⟩,h1⟩
 rcases e2 with ⟨⟨q2,j2,a2,b2⟩,h2⟩
 dsimp at hp hq hR
 subst hq
 have ai:=((ujg m s q1 j1 a1 b1).mp h1).2.2
 have a9:=((ujg m s q1 j2 a2 b2).mp h2).2.2
 have hdiff:(j1:ℤ)-2*a1=(j2:ℤ)-2*a2:=by omega
 apply Subtype.ext
 have a8:j1=j2/\a1=a2:=by
  rcases ai with hj1|rfl<;>rcases a9 with hj2|rfl<;>omega
 rcases a8 with ⟨rfl,rfl⟩
 have hb:b1=b2:=by omega
 subst hb;rfl
theorem u4l (m s:ℕ) (c:Jsr m s->A)
  (hvan:JsG (∑ e:Jsr m s,JQF (c e)*udE e.1) m):
  ∀ e:Jsr m s,c e=0:=by
 classical
 by_contra hnot
 push Not at hnot
 let nz:=Finset.univ.filter fun e:Jsr m s=> c e≠0
 have am:nz.Nonempty:=by
  rcases hnot with ⟨e,he⟩;exact ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩
 let degE (e:Jsr m s):ℕ:=e.1.1+e.1.2.2.1+e.1.2.2.2
 obtain ⟨e0,a8,aj⟩:=Finset.exists_min_image nz degE am
 have al:c e0≠0:=(Finset.mem_filter.mp a8).2
 have hd_lt:degE e0 < m:=
  ((ujg m s _ _ _ _).mp e0.2).2.1
 let p0:=e0.1.2.2.1+e0.1.2.2.2
 let q0:=e0.1.1
 have ao:=hvan p0 q0 (by dsimp[p0,q0,degE] at *;omega)
 have ai:=congrArg (fun P:Polynomial A=> P.coeff (e0.1.2.1+2*e0.1.2.2.2)) ao
 rw[coeff_zero] at ai
 have hmul: ∀ (a:A) (H:JsD A),
   JQK (JQF a*H) p0 q0=C a*JQK H p0 q0:=by
  intro a H;unfold JQF JQK;simp[coeff_C_mul]
 unfold JQK at ai
 rw[udi,udi,udi] at ai
 have a9:(∑ e:Jsr m s,(((JQF (c e)*udE e.1).coeff p0).coeff q0).coeff
   (e0.1.2.1+2*e0.1.2.2.2))=c e0:=by
  rw[Finset.sum_eq_single e0]
  ·have h:=hmul (c e0) (udE e0.1)
   change (JQK (JQF (c e0)*udE e0.1) p0 q0).coeff _=c e0
   have ak:=JXY (A:=A) e0.1.1 e0.1.2.1 e0.1.2.2.1 e0.1.2.2.2 p0 q0
    (by dsimp[p0,q0];omega)
   rw[h,show udE (A:=A) e0.1=udE (e0.1.1,e0.1.2.1,e0.1.2.2.1,e0.1.2.2.2) from rfl,ak]
   simp[p0,q0,coeff_C_mul,coeff_X_pow]
  ·intro e _ hne
   by_cases hce:c e=0
   ·simp[hce,JQF]
   ·have ap:degE e0<=degE e:=aj e (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hce⟩)
    change (JQK (JQF (c e)*udE e.1) p0 q0).coeff _=0
    have ak:=JXY (A:=A) e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2 p0 q0
     (by dsimp[p0,q0,degE] at ap ⊢;omega)
    rw[hmul,show udE (A:=A) e.1=udE (e.1.1,e.1.2.1,e.1.2.2.1,e.1.2.2.2) from rfl,ak]
    split_ifs with hpq
    ·rw[coeff_C_mul,coeff_X_pow]
     split_ifs with hR
     ·exfalso;exact hne (yIR hpq.1.symm hpq.2.symm hR.symm)
     ·ring
    ·simp
  ·intro h;exact absurd (Finset.mem_univ _) h
 rw[a9] at ai
 exact al ai
def ufB (m s:ℕ):ℕ->ℕ->ℕ->ℕ->(Jsr m s->ℕ)
 | q,j,0,b=> fun e=> if e.1=(q,j,0,b) then 1 else 0
 | q,j,a+1,b=>
   if q+(a+1)+b>=m then fun _=> 0
   else if j<2 then fun e=> if e.1=(q,j,a+1,b) then 1 else 0
   else fun e=>
    ufB m s q (j-2) a (b+1) e +
    ufB m s (q+2) (j-2) a b e
theorem dX [CharP A 2] (m s q j a b:ℕ) (al:q+j<=s):
  JsG (udE (A:=A) (q,j,a,b) -
   ∑ e:Jsr m s,JQF ((ufB m s q j a b e:ℕ):A)*udE e.1) m:=by
 induction a generalizing q j b with
 | zero=>
   by_cases hlt:q+0+b < m
   ·have ai:(q,j,0,b)∈uvv m s:=
     (ujg m s q j 0 b).mpr ⟨al,hlt,Or.inr rfl⟩
    have a8:(∑ e:Jsr m s,
      JQF ((ufB m s q j 0 b e:ℕ):A)*udE e.1) =
      udE (q,j,0,b):=by
     rw[Finset.sum_eq_single ⟨(q,j,0,b),ai⟩]
     ·simp[ufB,JQF]
     ·intro e _ hne
      have hne':e.1≠(q,j,0,b):=fun h=> hne (Subtype.ext h)
      simp[ufB,hne',JQF]
     ·intro h;exact absurd (Finset.mem_univ _) h
    rw[a8,sub_self];exact u3K m
   ·have a8:(∑ e:Jsr m s,
      JQF ((ufB m s q j 0 b e:ℕ):A)*udE e.1)=0:=by
     apply Finset.sum_eq_zero;intro e _
     rcases e with ⟨⟨q',j',a',b'⟩,he⟩
     have hne':(q',j',a',b')≠(q,j,0,b):=by
      intro h
      simp only[Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl,rfl,rfl⟩
      have:=((ujg m s q' j' 0 b').mp he).2.1
      omega
     simp[ufB,hne',JQF]
    rw[a8,sub_zero (G:=JsD A)]
    unfold udE
    have h1:JsG (JQY (A:=A)^q) q:=by simpa using dT dO q
    have h2:JsG (JQT (A:=A)^b) b:=by simpa using dT d_ b
    have h3:=ulc (ulc (ulc h1 (unY (JQX^j))) (unY (JQZ (A:=A)^0))) h2
    exact u1J (by omega) h3
 | succ a ih=>
   unfold ufB
   split_ifs with hge hj2
   ·simp only[Nat.cast_zero,JQF,map_zero,zero_mul,Finset.sum_const_zero]
    rw[sub_zero (G:=JsD A)]
    unfold udE
    have h1:JsG (JQY (A:=A)^q) q:=by simpa using dT dO q
    have h2:JsG (JQZ (A:=A)^(a+1)) (a+1):=by simpa using dT dS (a+1)
    have h3:JsG (JQT (A:=A)^b) b:=by simpa using dT d_ b
    have h4:=ulc (ulc (ulc h1 (unY (JQX^j))) h2) h3
    exact u1J (by omega) h4
   ·have ai:(q,j,a+1,b)∈uvv m s:=
     (ujg m s q j (a+1) b).mpr ⟨al,by omega,Or.inl hj2⟩
    have a8:(∑ e:Jsr m s,
      JQF (((if e.1=(q,j,a+1,b) then 1 else 0:ℕ):A))*udE e.1) =
      udE (q,j,a+1,b):=by
     rw[Finset.sum_eq_single ⟨(q,j,a+1,b),ai⟩]
     ·simp[JQF]
     ·intro e _ hne
      have hne':e.1≠(q,j,a+1,b):=fun h=> hne (Subtype.ext h)
      simp[hne',JQF]
     ·intro h;exact absurd (Finset.mem_univ _) h
    rw[a8,sub_self];exact u3K m
   ·
    have aj:udE (A:=A) (q,j,a+1,b) =
      udE (q,j-2,a,b+1)+udE (q+2,j-2,a,b):=by
     unfold udE;dsimp only
     have ak:j=(j-2)+2:=by omega
     have am:JQZ (A:=A)*JQX^2=JQT+JQY^2:=by
      unfold JQT
      have ao:JQY (A:=A)^2+JQY^2=0:=by
       have h2:(2:JsD A)=0:=by
        ext p q' e;rw[show (2:JsD A)=JQF 2 by rfl,JQF]
        simp[CharTwo.two_eq_zero]
       calc
        JQY^2+JQY^2=(2:JsD A)*JQY^2:=by ring
        _=0:=by rw[h2,zero_mul]
      calc
       JQZ*JQX^2=(JQY^2+JQY^2)+JQZ*JQX^2:=by rw[ao,zero_add]
       _=(JQY^2+JQZ*JQX^2)+JQY^2:=by ring
     have hR:JQX (A:=A)^j=JQX^(j-2)*JQX^2:=by
      rw[← pow_add,← ak]
     calc
      JQY^q*JQX^j*JQZ^(a+1)*JQT^b
       = JQY^q*(JQX^(j-2)*JQX^2)*(JQZ^a*JQZ)*JQT^b:=by
         rw[hR,pow_succ JQZ a]
      _=JQY^q*JQX^(j-2)*JQZ^a*JQT^b*(JQZ*JQX^2):=by ring
      _=JQY^q*JQX^(j-2)*JQZ^a*JQT^b*(JQT+JQY^2):=by rw[am]
      _=JQY^q*JQX^(j-2)*JQZ^a*JQT^(b+1) +
        JQY^(q+2)*JQX^(j-2)*JQZ^a*JQT^b:=by rw[pow_add,pow_succ];ring
    have a9:(∑ e:Jsr m s,
      JQF (((ufB m s q (j-2) a (b+1) e +
          ufB m s (q+2) (j-2) a b e:ℕ):A))*udE e.1) =
      (∑ e:Jsr m s,
       JQF ((ufB m s q (j-2) a (b+1) e:ℕ):A)*udE e.1) +
      (∑ e:Jsr m s,
       JQF ((ufB m s (q+2) (j-2) a b e:ℕ):A)*udE e.1):=by
     rw[← Finset.sum_add_distrib]
     apply Finset.sum_congr rfl;intro e _
     simp only[Nat.cast_add,JQF,map_add,add_mul]
    rw[aj,a9,show ∀ x1 x2 y1 y2:JsD A,(x1+x2)-(y1+y2)=(x1-y1)+(x2-y2) by
     intros;ring]
    exact uwI (ih q (j-2) (b+1) (by omega)) (ih (q+2) (j-2) b (by omega))
noncomputable def udF (x0 y0:A) (e:ℕ × ℕ × ℕ × ℕ):JsD A:=
 JQX^e.1*(JQF y0+JQF x0*JQX+JQY)^e.2.1 *
  (JQF (x0^2)+JQZ)^e.2.2.2*(JQF (y0^2)+JQT)^e.2.2.1
noncomputable def ugP (m s:ℕ) (x0 y0:A) (e:ℕ × ℕ × ℕ × ℕ) (idx:Jsr m s):A:=
 let (k,r,b,a):=e
 ∑ a'∈Finset.range (a+1),
  ∑ b'∈Finset.range (b+1),
   (Nat.choose a a':A)*(x0^2)^(a-a') *
   ((Nat.choose b b':A)*(y0^2)^(b-b')) *
   (if r=0 then
    ((ufB m s 0 k a' b' idx:ℕ):A)
    else
    y0*((ufB m s 0 k a' b' idx:ℕ):A) +
    x0*((ufB m s 0 (k+1) a' b' idx:ℕ):A) +
    ((ufB m s 1 k a' b' idx:ℕ):A))
theorem u1I [CharP A 2] (m s:ℕ) (x0 y0:A) (k r b a:ℕ)
  (hr:r<2) (hks:k+r<=s):
  JsG (udF x0 y0 (k,r,b,a) -
   ∑ idx:Jsr m s,JQF (ugP m s x0 y0 (k,r,b,a) idx)*udE idx.1) m:=by
 have aj:(JQF (x0^2)+JQZ)^a =
   ∑ a'∈Finset.range (a+1),JQF ((Nat.choose a a':A)*(x0^2)^(a-a'))*JQZ^a':=by
  rw[add_comm,add_pow (R:=JsD A)]
  apply Finset.sum_congr rfl;intro a' _
  have hc:JQF (x0^2)^(a-a')*(Nat.choose a a':JsD A) =
    JQF ((Nat.choose a a':A)*(x0^2)^(a-a')):=by
   unfold JQF;simp only[map_mul,map_pow,map_natCast];ring
  rw[mul_assoc,hc];ring
 have ai:(JQF (y0^2)+JQT)^b =
   ∑ b'∈Finset.range (b+1),JQF ((Nat.choose b b':A)*(y0^2)^(b-b'))*JQT^b':=by
  rw[add_comm,add_pow (R:=JsD A)]
  apply Finset.sum_congr rfl;intro b' _
  have hc:JQF (y0^2)^(b-b')*(Nat.choose b b':JsD A) =
    JQF ((Nat.choose b b':A)*(y0^2)^(b-b')):=by
   unfold JQF;simp only[map_mul,map_pow,map_natCast];ring
  rw[mul_assoc,hc];ring
 have hscale: ∀ (c:A) (H:JsD A),JsG H m->JsG (JQF c*H) m:=fun c H hH=> by
  simpa using ulc (unY (JQF c)) hH
 have al:r=0\/r=1:=by omega
 have ak:udF x0 y0 (k,r,b,a) -
   ∑ idx:Jsr m s,JQF (ugP m s x0 y0 (k,r,b,a) idx)*udE idx.1 =
   ∑ a'∈Finset.range (a+1),∑ b'∈Finset.range (b+1),
    JQF ((Nat.choose a a':A)*(x0^2)^(a-a') *
     ((Nat.choose b b':A)*(y0^2)^(b-b'))) *
    (if r=0 then
     (udE (0,k,a',b') -
      ∑ idx:Jsr m s,JQF ((ufB m s 0 k a' b' idx:ℕ):A)*udE idx.1)
     else
     JQF y0*(udE (0,k,a',b') -
      ∑ idx:Jsr m s,JQF ((ufB m s 0 k a' b' idx:ℕ):A)*udE idx.1) +
     JQF x0*(udE (0,k+1,a',b') -
      ∑ idx:Jsr m s,JQF ((ufB m s 0 (k+1) a' b' idx:ℕ):A)*udE idx.1) +
     (udE (1,k,a',b') -
      ∑ idx:Jsr m s,JQF ((ufB m s 1 k a' b' idx:ℕ):A)*udE idx.1)):=by
  unfold udF ugP
  rw[aj,ai]
  simp_rw[JQF]
  have hcomm: ∀ (f:ℕ->ℕ->Jsr m s->JsD A),
    (∑ idx:Jsr m s,∑ a'∈Finset.range (a+1),∑ b'∈Finset.range (b+1),f a' b' idx) =
    ∑ a'∈Finset.range (a+1),∑ b'∈Finset.range (b+1),∑ idx:Jsr m s,f a' b' idx:=by
   intro f
   rw[Finset.sum_comm]
   apply Finset.sum_congr rfl;intro a' _;rw[Finset.sum_comm]
  rcases al with rfl|rfl
  ·simp only[pow_zero,mul_one,↓reduceIte]
   have a9:JQX (A:=A)^k *
     (∑ a'∈Finset.range (a+1),C (C (C ((Nat.choose a a':A)*(x0^2)^(a-a'))))*JQZ^a') *
     (∑ b'∈Finset.range (b+1),C (C (C ((Nat.choose b b':A)*(y0^2)^(b-b'))))*JQT^b') =
     ∑ a'∈Finset.range (a+1),∑ b'∈Finset.range (b+1),
      C (C (C ((Nat.choose a a':A)*(x0^2)^(a-a') *
       ((Nat.choose b b':A)*(y0^2)^(b-b')))))*udE (0,k,a',b'):=by
    conv_lhs=> arg 1;rw[Finset.mul_sum]
    rw[Finset.sum_mul]
    apply Finset.sum_congr rfl;intro a' _
    rw[Finset.mul_sum]
    apply Finset.sum_congr rfl;intro b' _
    unfold udE;simp only[pow_zero,one_mul,map_mul];ring
   rw[a9]
   have a8:(∑ idx:Jsr m s,
     C (C (C (∑ a'∈Finset.range (a+1),∑ b'∈Finset.range (b+1),
      (Nat.choose a a':A)*(x0^2)^(a-a') *
       ((Nat.choose b b':A)*(y0^2)^(b-b')) *
       ((ufB m s 0 k a' b' idx:ℕ):A))))*udE idx.1) =
     ∑ a'∈Finset.range (a+1),∑ b'∈Finset.range (b+1),
      C (C (C ((Nat.choose a a':A)*(x0^2)^(a-a') *
       ((Nat.choose b b':A)*(y0^2)^(b-b'))))) *
      ∑ idx:Jsr m s,
       C (C (C ((ufB m s 0 k a' b' idx:ℕ):A)))*udE idx.1:=by
    simp_rw[map_sum,Finset.sum_mul]
    rw[hcomm]
    apply Finset.sum_congr rfl;intro a' _
    apply Finset.sum_congr rfl;intro b' _
    rw[Finset.mul_sum]
    apply Finset.sum_congr rfl;intro idx _
    simp only[map_mul];ring
   rw[a8,← Finset.sum_sub_distrib (G:=JsD A)]
   apply Finset.sum_congr rfl;intro a' _
   rw[← Finset.sum_sub_distrib (G:=JsD A)]
   apply Finset.sum_congr rfl;intro b' _
   ring
  ·simp only[pow_one,one_ne_zero,↓reduceIte]
   have a9:JQX (A:=A)^k*(C (C (C y0))+C (C (C x0))*JQX+JQY) *
     (∑ a'∈Finset.range (a+1),C (C (C ((Nat.choose a a':A)*(x0^2)^(a-a'))))*JQZ^a') *
     (∑ b'∈Finset.range (b+1),C (C (C ((Nat.choose b b':A)*(y0^2)^(b-b'))))*JQT^b') =
     ∑ a'∈Finset.range (a+1),∑ b'∈Finset.range (b+1),
      C (C (C ((Nat.choose a a':A)*(x0^2)^(a-a') *
       ((Nat.choose b b':A)*(y0^2)^(b-b'))))) *
      (C (C (C y0))*udE (0,k,a',b') +
       C (C (C x0))*udE (0,k+1,a',b') +
       udE (1,k,a',b')):=by
    conv_lhs=> arg 1;rw[Finset.mul_sum]
    rw[Finset.sum_mul]
    apply Finset.sum_congr rfl;intro a' _
    rw[Finset.mul_sum]
    apply Finset.sum_congr rfl;intro b' _
    unfold udE;simp only[pow_zero,pow_one,one_mul,map_mul,pow_succ];ring
   rw[a9]
   have a8:(∑ idx:Jsr m s,
     C (C (C (∑ a'∈Finset.range (a+1),∑ b'∈Finset.range (b+1),
      (Nat.choose a a':A)*(x0^2)^(a-a') *
       ((Nat.choose b b':A)*(y0^2)^(b-b')) *
       (y0*((ufB m s 0 k a' b' idx:ℕ):A) +
        x0*((ufB m s 0 (k+1) a' b' idx:ℕ):A) +
        ((ufB m s 1 k a' b' idx:ℕ):A)))))*udE idx.1) =
     ∑ a'∈Finset.range (a+1),∑ b'∈Finset.range (b+1),
      C (C (C ((Nat.choose a a':A)*(x0^2)^(a-a') *
       ((Nat.choose b b':A)*(y0^2)^(b-b'))))) *
      (C (C (C y0))*(∑ idx:Jsr m s,
        C (C (C ((ufB m s 0 k a' b' idx:ℕ):A)))*udE idx.1) +
       C (C (C x0))*(∑ idx:Jsr m s,
        C (C (C ((ufB m s 0 (k+1) a' b' idx:ℕ):A)))*udE idx.1) +
       (∑ idx:Jsr m s,
        C (C (C ((ufB m s 1 k a' b' idx:ℕ):A)))*udE idx.1)):=by
    simp_rw[map_sum,Finset.sum_mul]
    rw[hcomm]
    apply Finset.sum_congr rfl;intro a' _
    apply Finset.sum_congr rfl;intro b' _
    simp_rw[mul_add,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro idx _
    simp only[map_mul,map_add];ring
   rw[a8,← Finset.sum_sub_distrib (G:=JsD A)]
   apply Finset.sum_congr rfl;intro a' _
   rw[← Finset.sum_sub_distrib (G:=JsD A)]
   apply Finset.sum_congr rfl;intro b' _
   ring
 rw[ak]
 apply upx;intro a' _
 apply upx;intro b' _
 apply hscale
 split_ifs with hr0
 ·exact dX m s 0 k a' b' (by omega)
 ·apply uwI
  ·apply uwI
   ·exact hscale _ _ (dX m s 0 k a' b' (by omega))
   ·exact hscale _ _ (dX m s 0 (k+1) a' b' (by omega))
  ·exact dX m s 1 k a' b' (by omega)
noncomputable def Jsy {F:Type*} [CommRing F] (Q:Jf9 F) (P:Polynomial F):
  Polynomial F:=
 (Q.map (evalRingHom P)).eval P.derivative
lemma JXZ {F:Type*} [CommRing F] (Q1 Q2:Jf9 F) (P:Polynomial F):
  Jsy (Q1+Q2) P=Jsy Q1 P+Jsy Q2 P:=by
 unfold Jsy;simp[Polynomial.map_add,eval_add]
lemma upN {F:Type*} [CommRing F] (Q1 Q2:Jf9 F) (P:Polynomial F):
  Jsy (Q1*Q2) P=Jsy Q1 P*Jsy Q2 P:=by
 unfold Jsy;simp[Polynomial.map_mul,eval_mul]
lemma u4I {F:Type*} [CommRing F] (a:F) (P:Polynomial F):
  Jsy (cC a) P=C a:=by
 unfold Jsy cC;simp
lemma eO {F:Type*} [CommRing F] (P:Polynomial F):
  Jsy cX P=X:=by
 unfold Jsy cX;simp
lemma eP {F:Type*} [CommRing F] (P:Polynomial F):
  Jsy cY P=P:=by
 unfold Jsy cY;simp
lemma eS {F:Type*} [CommRing F] (P:Polynomial F):
  Jsy cR P=P.derivative:=by
 unfold Jsy cR;simp
lemma u4J {F ι:Type*} [CommRing F] (S:Finset ι) (f:ι->Jf9 F) (P:Polynomial F):
  Jsy (∑ i∈S,f i) P = ∑ i∈S,Jsy (f i) P:=by
 classical
 induction S using Finset.induction_on with
 | empty=> unfold Jsy;simp
 | insert a s ha ih=> rw[Finset.sum_insert ha,JXZ,ih,Finset.sum_insert ha]
theorem uy6 {F:Type*} [CommRing F] (D W:ℕ) (hD:1<=D)
  (Q:Jf9 F) (P:Polynomial F) (hP:P.natDegree<=D) (hw:wdeg D Q<=W):
  (Jsy Q P).natDegree<=W:=by
 have hPd:P.derivative.natDegree<=D-1:=by
  exact (natDegree_derivative_le P).trans (Nat.sub_le_sub_right hP 1)
 unfold Jsy
 rw[eval_eq_sum_range]
 refine (natDegree_sum_le _ _).trans (Finset.sup_le fun k _=> ?_)
 dsimp only[Function.comp_apply]
 rw[coeff_map]
 by_cases hqk:Q.coeff k=0
 ·simp[hqk]
 ·rw[coe_evalRingHom,eval_eq_sum_range,Finset.sum_mul]
  refine (natDegree_sum_le _ _).trans (Finset.sup_le fun j _=> ?_)
  by_cases hqj:(Q.coeff k).coeff j=0
  ·simp[hqj]
  ·have hi_deg:((Q.coeff k).coeff j).natDegree+j*D+k*(D-1)<=W:=by
    have a9:((Q.coeff k).coeff j).coeff ((Q.coeff k).coeff j).natDegree≠0:=
     leadingCoeff_ne_zero.mpr hqj
    exact (ug4 D W Q).mp hw k j _ a9
   calc
    (((Q.coeff k).coeff j)*P^j*P.derivative^k).natDegree
     <=(((Q.coeff k).coeff j)*P^j).natDegree+(P.derivative^k).natDegree:=natDegree_mul_le
    _<=(((Q.coeff k).coeff j).natDegree+(P^j).natDegree)+k*P.derivative.natDegree:=
      Nat.add_le_add natDegree_mul_le natDegree_pow_le
    _<=((Q.coeff k).coeff j).natDegree+j*P.natDegree+k*(D-1):=by
      have:=natDegree_pow_le (p:=P) (n:=j)
      nlinarith
    _<=W:=by nlinarith
noncomputable def JQW {F:Type*} [CommRing F] (x0 y0:F) (P:Polynomial F):
  JsD F →+* Polynomial F:=
 eval₂RingHom
  (eval₂RingHom
   (eval₂RingHom C P.derivative)
   (P-C y0-(X-C x0)*P.derivative))
  ((X-C x0)^2)
lemma uwm {F:Type*} [CommRing F] (x0 y0 a:F) (P:Polynomial F):
  JQW x0 y0 P (JQF a)=C a:=by
 unfold JQW JQF;simp
lemma eE {F:Type*} [CommRing F] (x0 y0:F) (P:Polynomial F):
  JQW x0 y0 P JQX=P.derivative:=by
 unfold JQW JQX;simp
lemma wlA {F:Type*} [CommRing F] (x0 y0:F) (P:Polynomial F):
  JQW x0 y0 P JQY=P-C y0-(X-C x0)*P.derivative:=by
 unfold JQW JQY;simp
lemma wlP {F:Type*} [CommRing F] (x0 y0:F) (P:Polynomial F):
  JQW x0 y0 P JQZ=(X-C x0)^2:=by
 unfold JQW JQZ;simp
lemma eX {F:Type*} [CommRing F] [CharP F 2] (x0 y0:F) (P:Polynomial F):
  JQW x0 y0 P JQT=P^2+C (y0^2):=by
 unfold JQT
 rw[map_add,map_pow,map_mul,map_pow,wlA,wlP,eE]
 have h2:(2:Polynomial F)=0:=by simp[CharTwo.two_eq_zero]
 have hsq: ∀ a b:Polynomial F,(a-b)^2=a^2+b^2:=fun a b=> by
  calc
   (a-b)^2=a^2+b^2-2*a*b:=by ring
   _=a^2+b^2:=by rw[h2];ring
 rw[hsq,hsq,mul_pow,map_pow]
 have hadd: ∀ a:Polynomial F,a+a=0:=fun a=> by
  calc
   a+a=2*a:=by ring
   _=0:=by rw[h2,zero_mul]
 calc
  P^2+C y0^2+(X-C x0)^2*P.derivative^2+(X-C x0)^2*P.derivative^2
   = P^2+C y0^2+((X-C x0)^2*P.derivative^2+(X-C x0)^2*P.derivative^2):=by ring
  _=P^2+C y0^2:=by rw[hadd,add_zero]
theorem u4K {F:Type*} [CommRing F] [CharP F 2]
  (x0 y0:F) (P:Polynomial F) (e:ℕ × ℕ × ℕ × ℕ):
  JQW x0 y0 P (udF x0 y0 e)=Jsy (ucS e) P:=by
 unfold udF ucS
 have h2:(2:Polynomial F)=0:=by simp[CharTwo.two_eq_zero]
 have hadd: ∀ a:Polynomial F,a+a=0:=fun a=> by
  calc
   a+a=2*a:=by ring
   _=0:=by rw[h2,zero_mul]
 have a8: ∀ a b:Polynomial F,a-b=a+b:=fun a b=> by
  calc
   a-b=a+b-2*b:=by ring
   _=a+b:=by rw[h2];ring
 have aj:JQW x0 y0 P (JQF (x0^2)+JQZ)=X^2:=by
  rw[map_add,uwm,wlP,map_pow,a8]
  calc
   C x0^2+(X+C x0)^2=(C x0^2+C x0^2)+2*X*C x0+X^2:=by ring
   _=X^2:=by rw[hadd,h2];ring
 have ai:JQW x0 y0 P (JQF (y0^2)+JQT)=P^2:=by
  rw[map_add,uwm,eX]
  calc
   C (y0^2)+(P^2+C (y0^2))=P^2+(C (y0^2)+C (y0^2)):=by ring
   _=P^2:=by rw[hadd,add_zero]
 have a9:JQW x0 y0 P (JQF y0+JQF x0*JQX+JQY)=P+X*P.derivative:=by
  rw[map_add,map_add,map_mul,uwm,uwm,eE,wlA]
  rw[a8,a8,a8]
  calc
   C y0+C x0*P.derivative+(P+C y0+(X+C x0)*P.derivative)
    = (C y0+C y0)+(C x0*P.derivative+C x0*P.derivative)+(P+X*P.derivative):=by ring
   _=P+X*P.derivative:=by rw[hadd,hadd,zero_add,zero_add]
 simp only[map_mul,map_pow,eE,aj,ai,a9,
  upN,JXZ,eS,eP,eO,
  show ∀ (Q:Jf9 F) (n:ℕ),Jsy (Q^n) P=(Jsy Q P)^n from
   fun Q n=> by induction n with
    | zero=> unfold Jsy;simp
    | succ n ih=> rw[pow_succ,pow_succ,upN,ih]]
theorem yIS {F:Type*} [CommRing F] [CharP F 2] (x0:F) (P:Polynomial F):
  (X-C x0)^2∣P-C (P.eval x0)-(X-C x0)*P.derivative:=by
 let W:Polynomial F:=P-C (P.eval x0)-(X-C x0)*P.derivative
 have aj:W.eval x0=0:=by simp[W]
 obtain ⟨Q,hQ⟩:=dvd_iff_isRoot.mpr aj
 have a9:P.derivative.derivative=0:=by
  ext n
  rw[coeff_derivative,coeff_derivative,coeff_zero]
  have h2:(((n+1:ℕ):F)+1)*((n:F)+1)=0:=by
   have ak:2∣(n+2)*(n+1):=by
    rcases Nat.even_or_odd n with ⟨k,rfl⟩|⟨k,rfl⟩
    ·exact ⟨(k+1)*(2*k+1),by ring⟩
    ·exact ⟨(2*k+3)*(k+1),by ring⟩
   obtain ⟨t,ht⟩:=ak
   have a8:(((n+1:ℕ):F)+1)*((n:F)+1)=(((n+2)*(n+1):ℕ):F):=by
    push_cast;ring
   rw[a8,ht,Nat.cast_mul,Nat.cast_ofNat,CharTwo.two_eq_zero,zero_mul]
  calc
   P.coeff (n+1+1)*(((n+1:ℕ):F)+1)*((n:F)+1)
    = P.coeff (n+1+1)*((((n+1:ℕ):F)+1)*((n:F)+1)):=by ring
   _=0:=by rw[h2,mul_zero]
 have ai:W.derivative=0:=by
  dsimp[W]
  rw[derivative_sub,derivative_sub,derivative_C,sub_zero,derivative_mul,
   derivative_sub,derivative_X,derivative_C,sub_zero,one_mul,a9,mul_zero,add_zero,sub_self]
 have al:Q.eval x0=0:=by
  rw[hQ,derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,one_mul] at ai
  have h:=congrArg (fun R:Polynomial F=> R.eval x0) ai
  simpa using h
 obtain ⟨R,hR⟩:=dvd_iff_isRoot.mpr al
 refine ⟨R,?_⟩
 change W=_
 rw[hQ,hR,sq,mul_assoc]
theorem JY1 {F:Type*} [CommRing F] [CharP F 2]
  (x0 y0:F) (P:Polynomial F) (ai:P.eval x0=y0) {H:JsD F} {m:ℕ}
  (a9:JsG H m):
  (X-C x0)^(2*m)∣JQW x0 y0 P H:=by
 have a8:(X-C x0)^2∣(P-C y0-(X-C x0)*P.derivative):=by
  rw[← ai];exact yIS x0 P
 rw[JQW]
 change (X-C x0)^(2*m)∣eval₂ _ _ H
 rw[eval₂_eq_sum_range]
 apply Finset.dvd_sum;intro p _
 change (X-C x0)^(2*m)∣eval₂ _ _ (H.coeff p)*_
 rw[eval₂_eq_sum_range,Finset.sum_mul]
 apply Finset.dvd_sum;intro q _
 by_cases hlt:p+q < m
 ·have hz:(H.coeff p).coeff q=0:=a9 p q hlt
  simp[hz]
 ·have hge:m<=p+q:=by omega
  have h1:(X-C x0)^(2*q)∣(P-C y0-(X-C x0)*P.derivative)^q:=by
   rw[pow_mul];exact pow_dvd_pow_of_dvd a8 q
  have h2:(X-C x0)^(2*p)=((X-C x0)^2)^p:=by rw[pow_mul]
  have h3:(X-C x0)^(2*m)∣(X-C x0)^(2*q)*(X-C x0)^(2*p):=by
   rw[← pow_add];exact pow_dvd_pow _ (by omega)
  rw[← h2,mul_assoc]
  exact h3.trans (dvd_mul_of_dvd_right (mul_dvd_mul h1 dvd_rfl) _)
noncomputable def ubu {F:Type*} [CommRing F] (Q:Jf9 (Polynomial F)) (z:F):
  Jf9 F:=
 Q.map (Polynomial.mapRingHom (Polynomial.mapRingHom (evalRingHom z)))
noncomputable def JQN {F:Type*} [CommRing F] (H:JsD (Polynomial F)) (z:F):
  JsD F:=
 H.map (Polynomial.mapRingHom (Polynomial.mapRingHom (evalRingHom z)))
lemma JY2 {F:Type*} [CommRing F] (H1 H2:JsD (Polynomial F)) (z:F):
  JQN (H1+H2) z=JQN H1 z+JQN H2 z:=by
 unfold JQN;simp[Polynomial.map_add]
lemma usr {F:Type*} [CommRing F] (H1 H2:JsD (Polynomial F)) (z:F):
  JQN (H1*H2) z=JQN H1 z*JQN H2 z:=by
 unfold JQN;simp[Polynomial.map_mul]
lemma uwo {F:Type*} [CommRing F] (a:Polynomial F) (z:F):
  JQN (JQF a) z=JQF (a.eval z):=by
 unfold JQN JQF;simp
lemma eY {F:Type*} [CommRing F] (z:F):
  JQN (JQX:JsD (Polynomial F)) z=JQX:=by
 unfold JQN JQX;simp
lemma yIT {F:Type*} [CommRing F] (z:F):
  JQN (JQY:JsD (Polynomial F)) z=JQY:=by
 unfold JQN JQY;simp
lemma yJ3 {F:Type*} [CommRing F] (z:F):
  JQN (JQZ:JsD (Polynomial F)) z=JQZ:=by
 unfold JQN JQZ;simp
lemma eZ {F:Type*} [CommRing F] (z:F):
  JQN (JQT:JsD (Polynomial F)) z=JQT:=by
 unfold JQT;rw[JY2,usr]
 simp[JQN,JQY,JQZ,JQX]
lemma uya {F:Type*} [CommRing F] (x0:F) (y0:Polynomial F)
  (e:ℕ × ℕ × ℕ × ℕ) (z:F):
  JQN (udF (C x0) y0 e) z=udF x0 (y0.eval z) e:=by
 unfold udF
 have a8: ∀ (H:JsD (Polynomial F)) (n:ℕ),
   JQN (H^n) z=(JQN H z)^n:=fun H n=> by
  unfold JQN;rw[Polynomial.map_pow]
 simp[usr,JY2,a8,eY,yIT,
  yJ3,eZ,uwo]
lemma utd {F:Type*} [CommRing F] (e:ℕ × ℕ × ℕ × ℕ) (z:F):
  ubu (ucS e) z=ucS e:=by
 unfold ucS ubu cR cY cX
 simp[Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add]
lemma utc {F:Type*} [CommRing F] (a:Polynomial F) (z:F):
  ubu (cC a) z=cC (a.eval z):=by
 unfold ubu cC;simp
lemma u9B {F:Type*} [CommRing F] {H:JsD (Polynomial F)} {m:ℕ}
  (h:JsG H m) (z:F):JsG (JQN H z) m:=by
 intro p q hpq
 unfold JQN JQK
 rw[coeff_map,coe_mapRingHom,coeff_map,show (H.coeff p).coeff q=0 from h p q hpq,map_zero]
lemma JXR {F I J:Type*} [Field F] [Fintype I] [Fintype J]
  (L:(I->F) →ₗ[F] (J->F)) (hlt:Fintype.card J < Fintype.card I):
  ∃ v:I->F,v≠0/\L v=0:=by
 by_contra h
 push Not at h
 have a8:Function.Injective L:=by
  rw[← LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
  intro v hv
  by_contra hne
  exact h v hne hv
 have a9:=LinearMap.finrank_le_finrank_of_injective a8
 rw[Module.finrank_pi,Module.finrank_pi] at a9
 omega
lemma e_ {K B0 B1:Type*} [Field K]
  [Fintype B0] [Fintype B1] [DecidableEq B0]
  (T:(B1->K) →ₗ[K] (B0->K)) (hT:Function.Injective T):
  ∃ I0:Finset B0,
   I0.card+Fintype.card B1=Fintype.card B0/\
   ∀ v:B0->K,(∀ b ∉ I0,v b=0)->v∈LinearMap.range T->v=0:=by
 classical
 let P (S:Finset B0):Prop:=
  ∀ v:B0->K,(∀ b ∉ S,v b=0)->v∈LinearMap.range T->v=0
 have aD:P ∅ :=fun v hv _=> by funext b;exact hv b (Finset.notMem_empty b)
 let valid:=Finset.univ.filter P
 have a9:valid.Nonempty:=⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_univ _,aD⟩⟩
 obtain ⟨I0,al,am⟩:=Finset.exists_max_image valid Finset.card a9
 have ak:P I0:=(Finset.mem_filter.mp al).2
 let a8:Submodule K (B0->K):=
  {carrier:={ v | ∀ b ∉ I0,v b=0 }
   add_mem':=fun ha hb b h=> by simp[ha b h,hb b h]
   zero_mem':=fun _ _=> rfl
   smul_mem':=fun c _ ha b h=> by simp[ha b h] }
 have ap:Disjoint a8 (LinearMap.range T):=by
  rw[Submodule.disjoint_def];exact ak
 have av:a8 ⊔ LinearMap.range T = ⊤ :=by
  rw[eq_top_iff]
  intro v _
  rw[show v = ∑ b:B0,v b • Pi.single b 1 from by
   funext b';simp[Finset.sum_apply,Pi.single_apply]]
  apply Submodule.sum_mem
  intro b _
  apply Submodule.smul_mem
  by_cases hb:b∈I0
  ·exact Submodule.mem_sup_left (fun b' hb'=> by
    have aw:b'≠b:=fun h=> hb' (h ▸ hb)
    simp[Pi.single_apply,aw])
  ·
   have ai: ¬ P (insert b I0):=by
    intro hP'
    have hmem':insert b I0∈valid:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,hP'⟩
    have aA:=am (insert b I0) hmem'
    rw[Finset.card_insert_of_notMem hb] at aA
    omega
   unfold P at ai;push Not at ai
   rcases ai with ⟨w,hw_supp,hw_rng,hw_ne⟩
   have aB:w b≠0:=by
    intro h0
    apply hw_ne
    exact ak w (fun b' hb'=> by
     by_cases hbb':b'=b
     ·subst hbb';exact h0
     ·exact hw_supp b' (by simp[hb',hbb'])) hw_rng
   let u:B0->K:=w-w b • Pi.single b (1:K)
   have hu:u∈a8:=by
    intro b' hb'
    by_cases hbb':b'=b
    ·subst hbb';simp[u]
    ·have h0:=hw_supp b' (by simp[hb',hbb'])
     simp[u,h0,hbb']
   have aC:Pi.single b (1:K)=(-(w b)⁻¹ • u)+(w b)⁻¹ • w:=by
    funext b'
    simp only[u,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
    by_cases hbb':b'=b
    ·subst hbb';simp[inv_mul_cancel₀ aB]
    ·simp[hbb']
   rw[aC]
   exact Submodule.add_mem_sup (Submodule.smul_mem _ _ hu) (Submodule.smul_mem _ _ hw_rng)
 have aj:=Submodule.finrank_sup_add_finrank_inf_eq a8 (LinearMap.range T)
 rw[av,ap.eq_bot,finrank_top,finrank_bot,add_zero,Module.finrank_pi] at aj
 have aq:Module.finrank K (LinearMap.range T)=Fintype.card B1:=by
  rw[LinearMap.finrank_range_of_inj hT,Module.finrank_pi]
 have ao:Module.finrank K a8=I0.card:=by
  let e:a8 ≃ₗ[K] (I0->K):=
   {toFun:=fun v i=> v.1 i.1
    invFun:=fun f=> ⟨fun b=> if h:b∈I0 then f ⟨b,h⟩ else 0,
     fun b hb=> dif_neg hb⟩
    left_inv:=fun ⟨v,hv⟩=> Subtype.ext (funext fun b=> by
     by_cases h:b∈I0
     ·simp[h]
     ·simp[h,(hv b h).symm])
    right_inv:=fun f=> funext fun ⟨b,hb⟩=> by simp[hb]
    map_add':=fun _ _=> rfl
    map_smul':=fun _ _=> rfl }
  rw[LinearEquiv.finrank_eq e,Module.finrank_pi,Fintype.card_coe]
 rw[aq,ao] at aj
 exact ⟨I0,aj.symm,ak⟩
noncomputable def uhA {F:Type*} [CommRing F] {wY W_F d m s:ℕ}
  (x0 y0:F) (f_coord:Jsx wY W_F d->F) (e2:ℕ × ℕ × ℕ × ℕ)
  (idx:Jsr m s):F:=
 let (q2,j2,a2,b2):=e2
 ∑ e1:Jsx wY W_F d,
  let (k1,r1,b1,a1):=e1.1
  f_coord e1 *
  ∑ a'∈Finset.range (a1+1),
   ∑ b'∈Finset.range (b1+1),
    (Nat.choose a1 a':F)*(x0^2)^(a1-a') *
    ((Nat.choose b1 b':F)*(y0^2)^(b1-b')) *
    (if r1=0 then
     ((ufB m s q2 (k1+j2) (a'+a2) (b'+b2) idx:ℕ):F)
     else
     y0*((ufB m s q2 (k1+j2) (a'+a2) (b'+b2) idx:ℕ):F) +
     x0*((ufB m s q2 (k1+1+j2) (a'+a2) (b'+b2) idx:ℕ):F) +
     ((ufB m s (q2+1) (k1+j2) (a'+a2) (b'+b2) idx:ℕ):F))
theorem JXS {F:Type*} [CommRing F] [CharP F 2] {wY W_F d m s:ℕ}
  (am:0<wY) (hd:d<=s) (x0 y0:F) (f_coord:Jsx wY W_F d->F)
  (e2:ℕ × ℕ × ℕ × ℕ) (ao:e2.1+e2.2.1<=s-d):
  JsG ((∑ e1:Jsx wY W_F d,JQF (f_coord e1)*udF x0 y0 e1.1)*udE e2 -
   ∑ idx:Jsr m s,JQF (uhA x0 y0 f_coord e2 idx)*udE idx.1) m:=by
 have hscale: ∀ (c:F) (H:JsD F),JsG H m->JsG (JQF c*H) m:=fun c H hH=> by
  simpa using ulc (unY (JQF c)) hH
 have ak:(∑ e1:Jsx wY W_F d,JQF (f_coord e1)*udF x0 y0 e1.1)*udE e2 -
   ∑ idx:Jsr m s,JQF (uhA x0 y0 f_coord e2 idx)*udE idx.1 =
   ∑ e1:Jsx wY W_F d,JQF (f_coord e1) *
    (udF x0 y0 e1.1*udE e2 -
     ∑ idx:Jsr m s,JQF (
      let (k1,r1,b1,a1):=e1.1
      let (q2,j2,a2,b2):=e2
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
  simp_rw[JQF,map_sum,Finset.sum_mul]
  rw[Finset.sum_comm,← Finset.sum_sub_distrib (G:=JsD F)]
  apply Finset.sum_congr rfl;intro e1 _
  have ai: ∀ x y z:JsD F,x*(y-z)=x*y-x*z:=fun x y z=>
   eq_sub_of_add_eq (G:=JsD F) (by rw[← mul_add,sub_add_cancel (G:=JsD F)])
  rw[mul_assoc,ai];congr 1
  refine (Finset.sum_congr rfl fun idx _=> ?_).trans (Finset.mul_sum _ _ _).symm
  simp only[map_mul,map_sum,Finset.mul_sum,Finset.sum_mul,mul_assoc]
 rw[ak]
 apply upx;intro e1 _
 apply hscale
 rcases e1 with ⟨⟨k1,r1,b1,a1⟩,he1⟩
 rcases e2 with ⟨q2,j2,a2,b2⟩
 dsimp only at ao ⊢
 have hmem:=(uew wY W_F d am k1 r1 b1 a1).mp he1
 have a9:(JQF (x0^2)+JQZ)^a1 =
   ∑ a'∈Finset.range (a1+1),JQF ((Nat.choose a1 a':F)*(x0^2)^(a1-a'))*JQZ^a':=by
  rw[add_comm,add_pow (R:=JsD F)];apply Finset.sum_congr rfl;intro a' _
  have hc:JQF (x0^2)^(a1-a')*(Nat.choose a1 a':JsD F) =
    JQF ((Nat.choose a1 a':F)*(x0^2)^(a1-a')):=by
   unfold JQF;simp only[map_mul,map_pow,map_natCast];ring
  rw[mul_assoc,hc];ring
 have a8:(JQF (y0^2)+JQT)^b1 =
   ∑ b'∈Finset.range (b1+1),JQF ((Nat.choose b1 b':F)*(y0^2)^(b1-b'))*JQT^b':=by
  rw[add_comm,add_pow (R:=JsD F)];apply Finset.sum_congr rfl;intro b' _
  have hc:JQF (y0^2)^(b1-b')*(Nat.choose b1 b':JsD F) =
    JQF ((Nat.choose b1 b':F)*(y0^2)^(b1-b')):=by
   unfold JQF;simp only[map_mul,map_pow,map_natCast];ring
  rw[mul_assoc,hc];ring
 have hcomm: ∀ (f:ℕ->ℕ->Jsr m s->JsD F),
   (∑ idx:Jsr m s,∑ a'∈Finset.range (a1+1),∑ b'∈Finset.range (b1+1),f a' b' idx) =
   ∑ a'∈Finset.range (a1+1),∑ b'∈Finset.range (b1+1),∑ idx:Jsr m s,f a' b' idx:=by
  intro f;rw[Finset.sum_comm];apply Finset.sum_congr rfl;intro a' _;rw[Finset.sum_comm]
 have al:r1=0\/r1=1:=by omega
 rcases al with rfl|rfl
 ·have hEq:udF x0 y0 (k1,0,b1,a1)*udE (q2,j2,a2,b2) -
    ∑ idx:Jsr m s,JQF (
     ∑ a'∈Finset.range (a1+1),∑ b'∈Finset.range (b1+1),
      (Nat.choose a1 a':F)*(x0^2)^(a1-a') *
      ((Nat.choose b1 b':F)*(y0^2)^(b1-b')) *
      ((ufB m s q2 (k1+j2) (a'+a2) (b'+b2) idx:ℕ):F))*udE idx.1 =
    ∑ a'∈Finset.range (a1+1),∑ b'∈Finset.range (b1+1),
     JQF ((Nat.choose a1 a':F)*(x0^2)^(a1-a') *
      ((Nat.choose b1 b':F)*(y0^2)^(b1-b'))) *
     (udE (q2,k1+j2,a'+a2,b'+b2) -
      ∑ idx:Jsr m s,JQF ((ufB m s q2 (k1+j2) (a'+a2) (b'+b2) idx:ℕ):F) *
       udE idx.1):=by
   unfold udF;rw[pow_zero,mul_one,a9,a8]
   have aj:JQX^k1 *
     (∑ a'∈Finset.range (a1+1),JQF ((Nat.choose a1 a':F)*(x0^2)^(a1-a'))*JQZ^a') *
     (∑ b'∈Finset.range (b1+1),JQF ((Nat.choose b1 b':F)*(y0^2)^(b1-b'))*JQT^b') *
     udE (q2,j2,a2,b2) =
     ∑ a'∈Finset.range (a1+1),∑ b'∈Finset.range (b1+1),
      JQF ((Nat.choose a1 a':F)*(x0^2)^(a1-a') *
       ((Nat.choose b1 b':F)*(y0^2)^(b1-b'))) *
      udE (q2,k1+j2,a'+a2,b'+b2):=by
    conv_lhs=> arg 1;arg 1;rw[Finset.mul_sum]
    rw[Finset.sum_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl;intro a' _
    conv_lhs=> arg 1;rw[Finset.mul_sum]
    rw[Finset.sum_mul]
    apply Finset.sum_congr rfl;intro b' _
    unfold udE JQF;simp only[map_mul,pow_add];ring
   rw[aj]
   simp_rw[JQF,map_sum,Finset.sum_mul]
   rw[hcomm,← Finset.sum_sub_distrib (G:=JsD F)]
   apply Finset.sum_congr rfl;intro a' _
   rw[← Finset.sum_sub_distrib (G:=JsD F)]
   apply Finset.sum_congr rfl;intro b' _
   have ai: ∀ x y z:JsD F,x*(y-z)=x*y-x*z:=fun x y z=>
   eq_sub_of_add_eq (G:=JsD F) (by rw[← mul_add,sub_add_cancel (G:=JsD F)])
   rw[ai];congr 1
   refine (Finset.sum_congr rfl fun idx _=> ?_).trans (Finset.mul_sum _ _ _).symm
   simp only[map_mul];ring
  simp only[↓reduceIte]
  rw[hEq]
  apply upx;intro a' _;apply upx;intro b' _;apply hscale
  exact dX m s q2 (k1+j2) (a'+a2) (b'+b2) (by omega)
 ·have hEq:udF x0 y0 (k1,1,b1,a1)*udE (q2,j2,a2,b2) -
    ∑ idx:Jsr m s,JQF (
     ∑ a'∈Finset.range (a1+1),∑ b'∈Finset.range (b1+1),
      (Nat.choose a1 a':F)*(x0^2)^(a1-a') *
      ((Nat.choose b1 b':F)*(y0^2)^(b1-b')) *
      (y0*((ufB m s q2 (k1+j2) (a'+a2) (b'+b2) idx:ℕ):F) +
       x0*((ufB m s q2 (k1+1+j2) (a'+a2) (b'+b2) idx:ℕ):F) +
       ((ufB m s (q2+1) (k1+j2) (a'+a2) (b'+b2) idx:ℕ):F))) *
     udE idx.1 =
    ∑ a'∈Finset.range (a1+1),∑ b'∈Finset.range (b1+1),
     JQF ((Nat.choose a1 a':F)*(x0^2)^(a1-a') *
      ((Nat.choose b1 b':F)*(y0^2)^(b1-b'))) *
     (JQF y0*(udE (q2,k1+j2,a'+a2,b'+b2) -
       ∑ idx:Jsr m s,JQF ((ufB m s q2 (k1+j2) (a'+a2) (b'+b2) idx:ℕ):F)*udE idx.1) +
      JQF x0*(udE (q2,k1+1+j2,a'+a2,b'+b2) -
       ∑ idx:Jsr m s,JQF ((ufB m s q2 (k1+1+j2) (a'+a2) (b'+b2) idx:ℕ):F)*udE idx.1) +
      (udE (q2+1,k1+j2,a'+a2,b'+b2) -
       ∑ idx:Jsr m s,JQF ((ufB m s (q2+1) (k1+j2) (a'+a2) (b'+b2) idx:ℕ):F)*udE idx.1)):=by
   unfold udF;rw[pow_one,a9,a8]
   have aj:JQX^k1*(JQF y0+JQF x0*JQX+JQY) *
     (∑ a'∈Finset.range (a1+1),JQF ((Nat.choose a1 a':F)*(x0^2)^(a1-a'))*JQZ^a') *
     (∑ b'∈Finset.range (b1+1),JQF ((Nat.choose b1 b':F)*(y0^2)^(b1-b'))*JQT^b') *
     udE (q2,j2,a2,b2) =
     ∑ a'∈Finset.range (a1+1),∑ b'∈Finset.range (b1+1),
      JQF ((Nat.choose a1 a':F)*(x0^2)^(a1-a') *
       ((Nat.choose b1 b':F)*(y0^2)^(b1-b'))) *
      (JQF y0*udE (q2,k1+j2,a'+a2,b'+b2) +
       JQF x0*udE (q2,k1+1+j2,a'+a2,b'+b2) +
       udE (q2+1,k1+j2,a'+a2,b'+b2)):=by
    conv_lhs=> arg 1;arg 1;rw[Finset.mul_sum]
    rw[Finset.sum_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl;intro a' _
    conv_lhs=> arg 1;rw[Finset.mul_sum]
    rw[Finset.sum_mul]
    apply Finset.sum_congr rfl;intro b' _
    unfold udE JQF;simp only[map_mul,pow_add,pow_succ];ring
   rw[aj]
   simp_rw[JQF,map_sum,Finset.sum_mul]
   rw[hcomm,← Finset.sum_sub_distrib (G:=JsD F)]
   apply Finset.sum_congr rfl;intro a' _
   rw[← Finset.sum_sub_distrib (G:=JsD F)]
   apply Finset.sum_congr rfl;intro b' _
   have ai: ∀ x y z:JsD F,x*(y-z)=x*y-x*z:=fun x y z=>
    eq_sub_of_add_eq (G:=JsD F) (by rw[← mul_add,sub_add_cancel (G:=JsD F)])
   simp_rw[mul_add,ai,Finset.mul_sum]
   have h3: ∀ (f1 f2 f3:Jsr m s->JsD F),
     (∑ i,f1 i)+(∑ i,f2 i)+(∑ i,f3 i) = ∑ i,(f1 i+f2 i+f3 i):=by
    intro f1 f2 f3;rw[← Finset.sum_add_distrib,← Finset.sum_add_distrib]
   rw[show ∀ a b c d e f:JsD F,(a-d)+(b-e)+(c-f)=(a+b+c)-(d+e+f) by intros;ring]
   refine congrArg₂ (· - ·) rfl ?_
   rw[h3];apply Finset.sum_congr rfl;intro idx _
   simp only[map_mul,map_add];ring
  simp only[one_ne_zero,↓reduceIte]
  rw[hEq]
  apply upx;intro a' _;apply upx;intro b' _;apply hscale
  apply uwI
  ·apply uwI
   ·exact hscale _ _ (dX m s q2 (k1+j2) (a'+a2) (b'+b2) (by omega))
   ·exact hscale _ _ (dX m s q2 (k1+1+j2) (a'+a2) (b'+b2) (by omega))
  ·exact dX m s (q2+1) (k1+j2) (a'+a2) (b'+b2) (by omega)
end LocalRing
def JR0 (wY W s:ℕ):ℕ:=
 ∑ e∈ulV wY W s,(2*e.2.2.1+e.2.1)
def yAd (wY rem r:ℕ):ℕ:=
 let bmax:=rem/(2*wY)
 let c0:=rem/2+1
 r*((bmax+1)*c0-wY*bmax*(bmax+1)/2) +
  (bmax*(bmax+1)*c0-wY*bmax*(bmax+1)*(2*bmax+1)/3)
def JXT (wY W s:ℕ):ℕ:=
 ∑ k∈Finset.range (s+1),
  ∑ r∈Finset.range 2,
   if k+r<=s then
    let cost:=k*(wY-1)+r*wY
    if cost<=W then yAd wY (W-cost) r
    else 0
   else 0
private lemma a7 (wY rem r:ℕ) (aB:0<wY):
  let bmax:=rem/(2*wY)
  ∑ b∈Finset.range (bmax+1),(2*b+r)*((rem-2*b*wY)/2+1) =
   yAd wY rem r:=by
 intro bmax
 let c0:=rem/2+1
 have aw: ∀ b∈Finset.range (bmax+1),
   (2*b+r)*((rem-2*b*wY)/2+1)=(2*b+r)*(c0-b*wY):=by
  intro b hb
  have ai:b<=bmax:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
  have hmul:2*(b*wY)<=rem:=by
   have h1:b*(2*wY)<=rem/(2*wY)*(2*wY):=Nat.mul_le_mul_right _ ai
   have h2:rem/(2*wY)*(2*wY)<=rem:=Nat.div_mul_le_self rem (2*wY)
   linarith
  have hsub:(rem-2*b*wY)/2=rem/2-b*wY:=by
   rw[show 2*b*wY=2*(b*wY) by ring];omega
  have hle2:b*wY<=rem/2:=by omega
  congr 1;dsimp[c0];omega
 rw[Finset.sum_congr rfl aw]
 have al:(∑ b∈Finset.range (bmax+1),(2*b+r)*(c0-b*wY)) =
   r*(∑ b∈Finset.range (bmax+1),(c0-b*wY)) +
   (∑ b∈Finset.range (bmax+1),2*b*(c0-b*wY)):=by
  rw[Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro b _;ring
 rw[al]
 have ak: ∑ b∈Finset.range (bmax+1),(c0-b*wY) =
   (bmax+1)*c0-wY*bmax*(bmax+1)/2:=by
  have hEq:=Jot wY rem aB
  dsimp only at hEq
  rw[← hEq];apply Finset.sum_congr rfl;intro b hb
  have ai:b<=bmax:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
  have hmul:2*(b*wY)<=rem:=by
   have h1:b*(2*wY)<=rem/(2*wY)*(2*wY):=Nat.mul_le_mul_right _ ai
   have h2:rem/(2*wY)*(2*wY)<=rem:=Nat.div_mul_le_self rem (2*wY)
   linarith
  have hsub:(rem-2*b*wY)/2=rem/2-b*wY:=by
   rw[show 2*b*wY=2*(b*wY) by ring];omega
  dsimp[c0];omega
 have a8:bmax*wY<=c0:=by
  have h0:2*(bmax*wY)<=rem:=by
   have:=Nat.div_mul_le_self rem (2*wY);dsimp[bmax] at *;linarith
  dsimp[c0];omega
 have am: ∑ b∈Finset.range (bmax+1),2*b*(c0-b*wY) =
   bmax*(bmax+1)*c0-wY*bmax*(bmax+1)*(2*bmax+1)/3:=by
  have a9: ∀ n:ℕ,3∣n*(n+1)*(2*n+1):=by
   intro n
   have hm:n % 3<3:=Nat.mod_lt n (by norm_num)
   set q:=n/3;set t:=n % 3
   have hn:n=3*q+t:=by omega
   rw[hn];interval_cases t
   ·exact ⟨q*(3*q+1)*(6*q+1),by ring⟩
   ·exact ⟨(3*q+1)*(3*q+2)*(2*q+1),by ring⟩
   ·exact ⟨(3*q+2)*(q+1)*(6*q+5),by ring⟩
  have ap: ∀ n:ℕ,n<=bmax+1 →
    (∑ b∈Finset.range n,((2*b*(c0-b*wY):ℕ):ℤ)) =
     (((n-1)*n*c0:ℕ):ℤ)-(wY:ℤ)*(((n-1)*n*(2*(n-1)+1)/3:ℕ):ℤ):=by
   intro n hn
   induction n with
   | zero=> simp
   | succ m ih=>
     rw[Finset.sum_range_succ,ih (by omega)]
     have aA:m*wY<=c0:=(Nat.mul_le_mul_right wY (by omega:m<=bmax)).trans a8
     have ao:m*(m+1)*(2*m+1)/3 =
       (m-1)*m*(2*(m-1)+1)/3+2*m*m:=by
      cases m with
      | zero=> simp
      | succ k=>
        simp only[Nat.add_sub_cancel]
        obtain ⟨u,hu⟩:=a9 k
        obtain ⟨v,hv⟩:=a9 (k+1)
        rw[hu,hv,Nat.mul_div_right _ (by norm_num),Nat.mul_div_right _ (by norm_num)]
        have hrel:3*v=3*u+6*((k+1)*(k+1)):=by
         rw[← hu,← hv];ring
        have h2:2*(k+1)*(k+1)=2*((k+1)*(k+1)):=by ring
        rw[h2];omega
     rw[Nat.add_sub_cancel,ao]
     have av:((2*m*(c0-m*wY):ℕ):ℤ)=2*(m:ℤ)*((c0:ℤ)-(m:ℤ)*(wY:ℤ)):=by
      rw[Nat.cast_mul,Nat.cast_sub aA];push_cast;ring
     rw[av]
     cases m with
     | zero=> simp
     | succ k=> simp only[Nat.add_sub_cancel];push_cast;ring
  have aj:wY*bmax*(bmax+1)*(2*bmax+1)/3<=bmax*(bmax+1)*c0:=by
   cases hb:bmax with
   | zero=> simp
   | succ k=>
     have a8':(k+1)*wY<=c0:=by rwa [← hb]
     have h3:2*(k+1)+1<=3*(k+1):=by omega
     have h1:wY*(k+1)*(k+1+1)*(2*(k+1)+1)<=
       3*((k+1)*(k+1+1)*c0):=by
      calc
       wY*(k+1)*(k+1+1)*(2*(k+1)+1)
        <=wY*(k+1)*(k+1+1)*(3*(k+1)):=Nat.mul_le_mul_left _ h3
       _=3*((k+1)*(k+1+1)*((k+1)*wY)):=by ring
       _<=3*((k+1)*(k+1+1)*c0):=by
         exact Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left _ a8')
     omega
  have aq:wY*bmax*(bmax+1)*(2*bmax+1)/3 =
    wY*(bmax*(bmax+1)*(2*bmax+1)/3):=by
   rw[show wY*bmax*(bmax+1)*(2*bmax+1)=wY*(bmax*(bmax+1)*(2*bmax+1)) by ring]
   exact Nat.mul_div_assoc wY (a9 bmax)
  have hZ:((∑ b∈Finset.range (bmax+1),2*b*(c0-b*wY):ℕ):ℤ) =
    ((bmax*(bmax+1)*c0-wY*bmax*(bmax+1)*(2*bmax+1)/3:ℕ):ℤ):=by
   rw[Nat.cast_sum,ap (bmax+1) le_rfl,Nat.add_sub_cancel,Nat.cast_sub aj,aq]
   push_cast;ring
  exact_mod_cast hZ
 rw[ak,am];rfl
theorem yQq (wY W s:ℕ) (a8:0<wY):
  JR0 wY W s=JXT wY W s:=by
 unfold JR0 ulV JXT
 rw[Finset.sum_biUnion]
 ·apply Finset.sum_congr rfl;intro k _
  rw[Finset.sum_biUnion]
  ·apply Finset.sum_congr rfl;intro r _
   by_cases hkr:k+r<=s
   ·simp only[hkr,↓reduceIte]
    by_cases hcost:k*(wY-1)+r*wY<=W
    ·simp only[hcost,↓reduceIte]
     rw[Finset.sum_biUnion]
     ·trans ∑ b∈Finset.range ((W-(k*(wY-1)+r*wY))/(2*wY)+1),
        (2*b+r)*((W-(k*(wY-1)+r*wY)-2*b*wY)/2+1)
      ·apply Finset.sum_congr rfl;intro b _
       rw[Finset.sum_image]
       ·simp[Finset.sum_const,smul_eq_mul,mul_comm]
       ·intro a1 _ a2 _ h;exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2
      ·exact a7 wY (W-(k*(wY-1)+r*wY)) r a8
     ·intro b1 _ b2 _ hne
      dsimp only[Function.onFun];rw[Finset.disjoint_left];intro x hx1 hx2
      simp only[Finset.mem_image] at hx1 hx2
      rcases hx1 with ⟨_,_,rfl⟩;rcases hx2 with ⟨_,_,h⟩
      exact hne (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1.symm
    ·simp[hcost]
   ·simp[hkr]
  ·intro r1 _ r2 _ hne
   dsimp only[Function.onFun];rw[Finset.disjoint_left];intro x hx1 hx2
   split_ifs at hx1<;>[skip;simp at hx1;simp at hx1]
   split_ifs at hx2<;>[skip;simp at hx2;simp at hx2]
   simp only[Finset.mem_biUnion,Finset.mem_image] at hx1 hx2
   rcases hx1 with ⟨_,_,_,_,rfl⟩;rcases hx2 with ⟨_,_,_,_,h⟩
   exact hne (Prod.mk.inj (Prod.mk.inj h).2).1.symm
 ·intro k1 _ k2 _ hne
  dsimp only[Function.onFun];rw[Finset.disjoint_left];intro x hx1 hx2
  simp only[Finset.mem_biUnion] at hx1 hx2
  rcases hx1 with ⟨r1,_,hx1⟩;rcases hx2 with ⟨r2,_,hx2⟩
  split_ifs at hx1<;>[skip;simp at hx1;simp at hx1]
  split_ifs at hx2<;>[skip;simp at hx2;simp at hx2]
  simp only[Finset.mem_biUnion,Finset.mem_image] at hx1 hx2
  rcases hx1 with ⟨_,_,_,_,rfl⟩;rcases hx2 with ⟨_,_,_,_,h⟩
  exact hne (Prod.mk.inj h).1.symm
noncomputable def wYZ {F:Type*} [CommRing F] (dy:ℕ) (P:Jf9 (Polynomial F)):ℕ:=
 P.support.sup fun k=>
  (P.coeff k).support.sup fun j=>
   ((P.coeff k).coeff j).support.sup fun i=>
    (((P.coeff k).coeff j).coeff i).natDegree+dy*j
lemma JR1 {F:Type*} [CommRing F] (dy D:ℕ) (P:Jf9 (Polynomial F)):
  wYZ dy P<=D ↔
   ∀ k j i,((P.coeff k).coeff j).coeff i≠0 →
    (((P.coeff k).coeff j).coeff i).natDegree+dy*j<=D:=by
 unfold wYZ
 simp only[Finset.sup_le_iff,mem_support_iff]
 constructor
 ·intro h k j i hi
  have hj:(P.coeff k).coeff j≠0:=fun h0=> hi (by simp[h0])
  have hk:P.coeff k≠0:=fun h0=> hj (by simp[h0])
  exact h k hk j hj i hi
 ·intro h k _ j _ i hi
  exact h k j i hi
lemma unG {F:Type*} [CommRing F] {dy D:ℕ} {P:Jf9 (Polynomial F)}
  (h:wYZ dy P<=D) (k j i:ℕ):
  (((P.coeff k).coeff j).coeff i).natDegree<=D:=by
 by_cases h0:((P.coeff k).coeff j).coeff i=0
 ·simp[h0]
 ·have:=(JR1 dy D P).mp h k j i h0;omega
theorem JXz {F:Type*} [CommRing F] [IsDomain F] (dy:ℕ) {P Q:Jf9 (Polynomial F)}
  (hP:P≠0) (hQ:Q≠0):
  wYZ dy (P*Q)=wYZ dy P+wYZ dy Q:=by
 classical
 apply le_antisymm
 ·rw[JR1]
  intro k j i hne
  rw[coeff_mul,um8,um8] at hne
  have aw:((((P*Q).coeff k).coeff j).coeff i).natDegree+dy*j<=wYZ dy P+wYZ dy Q:=by
   rw[coeff_mul,um8,um8]
   have hsub:(∑ x∈Finset.antidiagonal k,((P.coeff x.1*Q.coeff x.2).coeff j).coeff i).natDegree<=
     wYZ dy P+wYZ dy Q-dy*j:=by
    refine (natDegree_sum_le _ _).trans (Finset.sup_le fun x hx=> ?_)
    dsimp only[Function.comp_apply]
    rw[coeff_mul,um8]
    refine (natDegree_sum_le _ _).trans (Finset.sup_le fun y hy=> ?_)
    dsimp only[Function.comp_apply]
    rw[coeff_mul]
    refine (natDegree_sum_le _ _).trans (Finset.sup_le fun z hz=> ?_)
    dsimp only[Function.comp_apply]
    by_cases hprod:((P.coeff x.1).coeff y.1).coeff z.1*((Q.coeff x.2).coeff y.2).coeff z.2=0
    ·simp[hprod]
    ·have ba:=(JR1 dy (wYZ dy P) P).mp le_rfl x.1 y.1 z.1 (left_ne_zero_of_mul hprod)
     have hq2:=(JR1 dy (wYZ dy Q) Q).mp le_rfl x.2 y.2 z.2 (right_ne_zero_of_mul hprod)
     have hj:y.1+y.2=j:=Finset.mem_antidiagonal.mp hy
     have hmul:(((P.coeff x.1).coeff y.1).coeff z.1*((Q.coeff x.2).coeff y.2).coeff z.2).natDegree<=
       (((P.coeff x.1).coeff y.1).coeff z.1).natDegree+(((Q.coeff x.2).coeff y.2).coeff z.2).natDegree:=
      natDegree_mul_le
     have:dy*j=dy*y.1+dy*y.2:=by rw[← hj];ring
     omega
   obtain ⟨x,_,aN⟩:=Finset.exists_ne_zero_of_sum_ne_zero hne
   rw[coeff_mul,um8] at aN
   obtain ⟨y,hy,aK⟩:=Finset.exists_ne_zero_of_sum_ne_zero aN
   rw[coeff_mul] at aK
   obtain ⟨z,_,aJ⟩:=Finset.exists_ne_zero_of_sum_ne_zero aK
   have ba:=(JR1 dy (wYZ dy P) P).mp le_rfl x.1 y.1 z.1 (left_ne_zero_of_mul aJ)
   have hq2:=(JR1 dy (wYZ dy Q) Q).mp le_rfl x.2 y.2 z.2 (right_ne_zero_of_mul aJ)
   have hj:y.1+y.2=j:=Finset.mem_antidiagonal.mp hy
   have:dy*j=dy*y.1+dy*y.2:=by rw[← hj];ring
   omega
  exact aw
 ·
  let supp4 (R:Jf9 (Polynomial F)):Finset (ℕ × ℕ × ℕ × ℕ):=
   R.support.biUnion fun k=>
    (R.coeff k).support.biUnion fun j=>
     ((R.coeff k).coeff j).support.biUnion fun i=>
      (((R.coeff k).coeff j).coeff i).support.image fun t=> (k,j,i,t)
  have a8: ∀ (R:Jf9 (Polynomial F)) (k j i t:ℕ),
    (k,j,i,t)∈supp4 R↔(((R.coeff k).coeff j).coeff i).coeff t≠0:=by
   intro R k j i t
   simp only[supp4,Finset.mem_biUnion,Finset.mem_image,mem_support_iff,Prod.mk.injEq]
   constructor
   ·rintro ⟨k',_,j',_,i',_,t',ht',rfl,rfl,rfl,rfl⟩;exact ht'
   ·intro ht
    have hi:((R.coeff k).coeff j).coeff i≠0:=fun h=> ht (by simp[h])
    have hj:(R.coeff k).coeff j≠0:=fun h=> hi (by simp[h])
    have hk:R.coeff k≠0:=fun h=> hj (by simp[h])
    exact ⟨k,hk,j,hj,i,hi,t,ht,rfl,rfl,rfl,rfl⟩
  have aM: ∀ (R:Jf9 (Polynomial F)),R≠0->(supp4 R).Nonempty:=by
   intro R hR
   obtain ⟨k,hk⟩:=Polynomial.support_nonempty.mpr hR
   obtain ⟨j,hj⟩:=Polynomial.support_nonempty.mpr (mem_support_iff.mp hk)
   obtain ⟨i,hi⟩:=Polynomial.support_nonempty.mpr (mem_support_iff.mp hj)
   obtain ⟨t,ht⟩:=Polynomial.support_nonempty.mpr (mem_support_iff.mp hi)
   exact ⟨(k,j,i,t),(a8 R k j i t).mpr (mem_support_iff.mp ht)⟩
  let score (p:ℕ × ℕ × ℕ × ℕ):ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ:=
   toLex (p.2.2.2+dy*p.2.1,toLex (p.1,toLex (p.2.1,p.2.2.1)))
  obtain ⟨pM,am,ak⟩:=Finset.exists_max_image (supp4 P) score (aM P hP)
  obtain ⟨qM,ao,al⟩:=Finset.exists_max_image (supp4 Q) score (aM Q hQ)
  have aZ:wYZ dy P=pM.2.2.2+dy*pM.2.1:=by
   apply le_antisymm
   ·rw[JR1];intro k j i hi
    have a9:=leadingCoeff_ne_zero.mpr hi
    have aT:=ak (k,j,i,(((P.coeff k).coeff j).coeff i).natDegree) ((a8 P _ _ _ _).mpr a9)
    exact (Prod.Lex.le_iff.mp aT).elim le_of_lt (fun h=> h.1.le)
   ·have av:=(a8 P _ _ _ _).mp am
    have ap:((P.coeff pM.1).coeff pM.2.1).coeff pM.2.2.1≠0:=fun h=> av (by simp[h])
    have aC:=le_natDegree_of_ne_zero av
    have aH:=(JR1 dy (wYZ dy P) P).mp le_rfl pM.1 pM.2.1 pM.2.2.1 ap
    exact (Nat.add_le_add_right aC _).trans aH
  have b7:wYZ dy Q=qM.2.2.2+dy*qM.2.1:=by
   apply le_antisymm
   ·rw[JR1];intro k j i hi
    have a9:=leadingCoeff_ne_zero.mpr hi
    have aT:=al (k,j,i,(((Q.coeff k).coeff j).coeff i).natDegree) ((a8 Q _ _ _ _).mpr a9)
    exact (Prod.Lex.le_iff.mp aT).elim le_of_lt (fun h=> h.1.le)
   ·have aq:=(a8 Q _ _ _ _).mp ao
    have ap:((Q.coeff qM.1).coeff qM.2.1).coeff qM.2.2.1≠0:=fun h=> aq (by simp[h])
    have aC:=le_natDegree_of_ne_zero aq
    have aH:=(JR1 dy (wYZ dy Q) Q).mp le_rfl qM.1 qM.2.1 qM.2.2.1 ap
    exact (Nat.add_le_add_right aC _).trans aH
  have aj: ∀ k1 k2 j1 j2 i1 i2 t1 t2,
    k1+k2=pM.1+qM.1->j1+j2=pM.2.1+qM.2.1 →
    i1+i2=pM.2.2.1+qM.2.2.1->t1+t2=pM.2.2.2+qM.2.2.2 →
    (((P.coeff k1).coeff j1).coeff i1).coeff t1*(((Q.coeff k2).coeff j2).coeff i2).coeff t2≠0 →
    (k1,j1,i1,t1)=pM/\(k2,j2,i2,t2)=qM:=by
   intro k1 k2 j1 j2 i1 i2 t1 t2 hk hj hi ht hprod
   have aL:=ak (k1,j1,i1,t1) ((a8 P _ _ _ _).mpr (left_ne_zero_of_mul hprod))
   have aO:=al (k2,j2,i2,t2) ((a8 Q _ _ _ _).mpr (right_ne_zero_of_mul hprod))
   have hw1:t1+dy*j1<=pM.2.2.2+dy*pM.2.1:=
    (Prod.Lex.le_iff.mp aL).elim le_of_lt (fun h=> h.1.le)
   have hw2:t2+dy*j2<=qM.2.2.2+dy*qM.2.1:=
    (Prod.Lex.le_iff.mp aO).elim le_of_lt (fun h=> h.1.le)
   have hweq:(t1+dy*j1)+(t2+dy*j2)=(pM.2.2.2+dy*pM.2.1)+(qM.2.2.2+dy*qM.2.1):=by
    have:(t1+t2)+dy*(j1+j2)=(pM.2.2.2+qM.2.2.2)+dy*(pM.2.1+qM.2.1):=by rw[ht,hj]
    linarith
   have aR:t1+dy*j1=pM.2.2.2+dy*pM.2.1:=by omega
   have aY:t2+dy*j2=qM.2.2.2+dy*qM.2.1:=by omega
   have aD:toLex (k1,toLex (j1,i1))<=toLex (pM.1,toLex (pM.2.1,pM.2.2.1)):=by
    rcases Prod.Lex.le_iff.mp aL with a9|⟨_,h2⟩
    ·exfalso;dsimp[score] at a9;omega
    ·exact h2
   have aB:toLex (k2,toLex (j2,i2))<=toLex (qM.1,toLex (qM.2.1,qM.2.2.1)):=by
    rcases Prod.Lex.le_iff.mp aO with a9|⟨_,h2⟩
    ·exfalso;dsimp[score] at a9;omega
    ·exact h2
   have hk1le:k1<=pM.1:=(Prod.Lex.le_iff.mp aD).elim le_of_lt (fun h=> h.1.le)
   have hk2le:k2<=qM.1:=(Prod.Lex.le_iff.mp aB).elim le_of_lt (fun h=> h.1.le)
   have aU:k1=pM.1:=by omega
   have aW:k2=qM.1:=by omega
   have aG:toLex (j1,i1)<=toLex (pM.2.1,pM.2.2.1):=by
    rcases Prod.Lex.le_iff.mp aD with a9|⟨_,h2⟩
    ·exfalso;simp at a9;omega
    ·exact h2
   have aF:toLex (j2,i2)<=toLex (qM.2.1,qM.2.2.1):=by
    rcases Prod.Lex.le_iff.mp aB with a9|⟨_,h2⟩
    ·exfalso;simp at a9;omega
    ·exact h2
   have hj1le:j1<=pM.2.1:=(Prod.Lex.le_iff.mp aG).elim le_of_lt (fun h=> h.1.le)
   have hj2le:j2<=qM.2.1:=(Prod.Lex.le_iff.mp aF).elim le_of_lt (fun h=> h.1.le)
   have aA:j1=pM.2.1:=by omega
   have aI:j2=qM.2.1:=by omega
   have hi1le:i1<=pM.2.2.1:=by
    rcases Prod.Lex.le_iff.mp aG with a9|⟨_,h2⟩
    ·exfalso;simp at a9;omega
    ·exact h2
   have hi2le:i2<=qM.2.2.1:=by
    rcases Prod.Lex.le_iff.mp aF with a9|⟨_,h2⟩
    ·exfalso;simp at a9;omega
    ·exact h2
   have aX:i1=pM.2.2.1:=by omega
   have aS:i2=qM.2.2.1:=by omega
   have aQ:t1=pM.2.2.2:=by rw[aA] at aR;omega
   have aV:t2=qM.2.2.2:=by rw[aI] at aY;omega
   exact ⟨Prod.ext aU (Prod.ext aA (Prod.ext aX aQ)),
    Prod.ext aW (Prod.ext aI (Prod.ext aS aV))⟩
  have ai:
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
      ·exact mul_ne_zero ((a8 P _ _ _ _).mp am) ((a8 Q _ _ _ _).mp ao)
      ·intro w hw hne
       by_contra hnz
       have:=aj pM.1 qM.1 pM.2.1 qM.2.1 pM.2.2.1 qM.2.2.1 w.1 w.2
        rfl rfl rfl (Finset.mem_antidiagonal.mp hw) hnz
       exact hne (Prod.ext (congrArg (fun t=> t.2.2.2) this.1) (congrArg (fun t=> t.2.2.2) this.2))
      ·intro hnot;simp at hnot
     ·intro x hx hne
      rw[coeff_mul];apply Finset.sum_eq_zero;intro w hw
      by_contra hnz
      have:=aj pM.1 qM.1 pM.2.1 qM.2.1 x.1 x.2 w.1 w.2
       rfl rfl (Finset.mem_antidiagonal.mp hx) (Finset.mem_antidiagonal.mp hw) hnz
      exact hne (Prod.ext (congrArg (fun t=> t.2.2.1) this.1) (congrArg (fun t=> t.2.2.1) this.2))
     ·intro hnot;simp at hnot
    ·intro y hy hne
     rw[coeff_mul,um8];apply Finset.sum_eq_zero;intro x hx
     rw[coeff_mul];apply Finset.sum_eq_zero;intro w hw
     by_contra hnz
     have:=aj pM.1 qM.1 y.1 y.2 x.1 x.2 w.1 w.2
      rfl (Finset.mem_antidiagonal.mp hy) (Finset.mem_antidiagonal.mp hx) (Finset.mem_antidiagonal.mp hw) hnz
     exact hne (Prod.ext (congrArg (fun t=> t.2.1) this.1) (congrArg (fun t=> t.2.1) this.2))
    ·intro hnot;simp at hnot
   ·intro z hz hne
    rw[coeff_mul,um8,um8];apply Finset.sum_eq_zero;intro y hy
    rw[coeff_mul,um8];apply Finset.sum_eq_zero;intro x hx
    rw[coeff_mul];apply Finset.sum_eq_zero;intro w hw
    by_contra hnz
    have:=aj z.1 z.2 y.1 y.2 x.1 x.2 w.1 w.2
     (Finset.mem_antidiagonal.mp hz) (Finset.mem_antidiagonal.mp hy)
     (Finset.mem_antidiagonal.mp hx) (Finset.mem_antidiagonal.mp hw) hnz
    exact hne (Prod.ext (congrArg (fun t=> t.1) this.1) (congrArg (fun t=> t.1) this.2))
   ·intro hnot;simp at hnot
  have aP:(((P*Q).coeff (pM.1+qM.1)).coeff (pM.2.1+qM.2.1)).coeff (pM.2.2.1+qM.2.2.1)≠0:=
   fun h0=> ai (by simp[h0])
  have hdeg_ge:pM.2.2.2+qM.2.2.2<=
    ((((P*Q).coeff (pM.1+qM.1)).coeff (pM.2.1+qM.2.1)).coeff (pM.2.2.1+qM.2.2.1)).natDegree:=
   le_natDegree_of_ne_zero ai
  have hlb:=(JR1 dy (wYZ dy (P*Q)) (P*Q)).mp le_rfl
   (pM.1+qM.1) (pM.2.1+qM.2.1) (pM.2.2.1+qM.2.2.1) aP
  rw[aZ,b7]
  have:dy*(pM.2.1+qM.2.1)=dy*pM.2.1+dy*qM.2.1:=by ring
  omega
theorem yQr {F:Type*} [CommRing F] [IsDomain F] {D_ZF:ℕ}
  {Q H:Jf9 (Polynomial F)}
  (hsq:Q.map (Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.compRingHom (X^2))))=H^2)
  (hw:wYZ 1 Q<=D_ZF):
  wYZ 2 H<=D_ZF:=by
 by_cases hH:H=0
 ·subst hH;simp[wYZ]
 ·have a9:wYZ 2 (H^2)=2*wYZ 2 H:=by
   rw[sq,JXz 2 hH hH];omega
  have aj:wYZ 2 (Q.map (Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.compRingHom (X^2)))))<=2*D_ZF:=by
   rw[JR1]
   intro k j i hnz
   simp only[coe_mapRingHom,coeff_map,coe_compRingHom] at hnz ⊢
   have a8:((Q.coeff k).coeff j).coeff i≠0:=by
    intro h0;exact hnz (by rw[h0,zero_comp])
   have h1:=(JR1 1 D_ZF Q).mp hw k j i a8
   have hcomp:(((Q.coeff k).coeff j).coeff i |>.comp (X^2)).natDegree<=
     2*(((Q.coeff k).coeff j).coeff i).natDegree:=
    natDegree_comp_le.trans ((Nat.mul_le_mul_left _ (natDegree_X_pow_le 2)).trans (by omega))
   omega
  rw[hsq,a9] at aj
  omega
lemma J_1 {F:Type*} [Field F] {wY W s m dy:ℕ} (hwY:1<=wY)
  (x0:F) (y0:Polynomial F) (a9:y0.natDegree<=dy)
  (e:Jsx wY W s) (idx:Jsr m s):
  (ugP m s (C x0) y0 e.1 idx).natDegree<=dy*(2*e.1.2.2.1+e.1.2.1):=by
 rcases e with ⟨⟨k,r,b,a⟩,he⟩
 have hmem:=(uew wY W s (by omega) k r b a).mp he
 unfold ugP
 refine (natDegree_sum_le _ _).trans (Finset.sup_le fun a' _=> ?_)
 refine (natDegree_sum_le _ _).trans (Finset.sup_le fun b' hb'=> ?_)
 have hb'_le:b'<=b:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hb')
 have aj:(((Nat.choose a a':Polynomial F)*(C x0^2)^(a-a'))).natDegree=0:=by
  have:(Nat.choose a a':Polynomial F)*(C x0^2)^(a-a') =
    C ((Nat.choose a a':F)*(x0^2)^(a-a')):=by simp
  rw[this,natDegree_C]
 have hY:((Nat.choose b b':Polynomial F)*(y0^2)^(b-b')).natDegree<=2*dy*(b-b'):=by
  calc
   _<=(Nat.choose b b':Polynomial F).natDegree+((y0^2)^(b-b')).natDegree:=
      natDegree_mul_le
   _<=0+(b-b')*(y0^2).natDegree:=by
      rw[natDegree_natCast];exact Nat.add_le_add_left natDegree_pow_le 0
   _<=(b-b')*(2*dy):=by
      rw[zero_add];exact Nat.mul_le_mul_left _ (natDegree_pow_le.trans (by omega))
   _=2*dy*(b-b'):=by ring
 have a8:(if r=0 then
    ((ufB m s 0 k a' b' idx:ℕ):Polynomial F)
    else
    y0*((ufB m s 0 k a' b' idx:ℕ):Polynomial F) +
    C x0*((ufB m s 0 (k+1) a' b' idx:ℕ):Polynomial F) +
    ((ufB m s 1 k a' b' idx:ℕ):Polynomial F)).natDegree<=dy*r:=by
  split_ifs with hr0
  ·simp[natDegree_natCast]
  ·have ai:r=1:=by omega
   subst ai;rw[mul_one]
   refine (natDegree_add_le _ _).trans (max_le ?_ (by simp[natDegree_natCast]))
   refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
   ·exact natDegree_mul_le.trans (by simp[natDegree_natCast,a9])
   ·exact natDegree_mul_le.trans (by simp[natDegree_C,natDegree_natCast])
 calc
  _<=((Nat.choose a a':Polynomial F)*(C x0^2)^(a-a') *
      ((Nat.choose b b':Polynomial F)*(y0^2)^(b-b'))).natDegree+dy*r:=
     natDegree_mul_le.trans (Nat.add_le_add_left a8 _)
  _<=(0+2*dy*(b-b'))+dy*r:=
     Nat.add_le_add_right (natDegree_mul_le.trans (by rw[aj];exact Nat.add_le_add_left hY 0)) _
  _<=dy*(2*b+r):=by have:b-b'<=b:=Nat.sub_le b b';nlinarith
lemma JXU {F:Type*} [CommRing F] [CharP F 2] {wY W s dy D:ℕ} (ai:0<wY)
  (c:Jsx wY W s->Polynomial F)
  (hw:wYZ dy (∑ e:Jsx wY W s,cC (c e)*ucS e.1)<=D):
  ∀ e:Jsx wY W s,c e≠0->(c e).natDegree+dy*(2*e.1.2.2.1+e.1.2.1)<=D:=by
 intro ⟨⟨k,r,b,a⟩,he⟩ hne
 have hr:=((uew wY W s ai k r b a).mp he).1
 rcases (show r=0\/r=1 by omega) with rfl|rfl
 ·have a8:(((∑ e:Jsx wY W s,cC (c e)*ucS e.1).coeff k).coeff (2*b)).coeff (2*a) =
    c ⟨(k,0,b,a),he⟩:=by
   rw[uha ai];simp[he]
  have a9:=(JR1 dy D _).mp hw k (2*b) (2*a) (a8.symm ▸ hne)
  rw[a8] at a9;simpa using a9
 ·have a8:(((∑ e:Jsx wY W s,cC (c e)*ucS e.1).coeff k).coeff (2*b+1)).coeff (2*a) =
    c ⟨(k,1,b,a),he⟩:=by
   rw[uha ai]
   have h1:(2*b+1) % 2=1:=by omega
   have h2:(2*a) % 2=0:=by omega
   have h3:(2*b+1)/2=b:=by omega
   have h4:(2*a)/2=a:=by omega
   simp[h1,h2,h3,h4,he]
  have a9:=(JR1 dy D _).mp hw k (2*b+1) (2*a) (a8.symm ▸ hne)
  rw[a8] at a9;simpa using a9
lemma yIt {F:Type*} [Field F] {wY W_F d m s dy D_ZF:ℕ} (hwY:1<=wY)
  (x0:F) (y0:Polynomial F) (aj:y0.natDegree<=dy)
  (f_coord:Jsx wY W_F d->Polynomial F)
  (a8: ∀ e1,f_coord e1≠0->(f_coord e1).natDegree+dy*(2*e1.1.2.2.1+e1.1.2.1)<=D_ZF)
  (e2:ℕ × ℕ × ℕ × ℕ) (idx:Jsr m s):
  (uhA (C x0) y0 f_coord e2 idx).natDegree<=D_ZF:=by
 unfold uhA
 refine (natDegree_sum_le _ _).trans (Finset.sup_le fun e1 _=> ?_)
 by_cases h0:f_coord e1=0
 ·simp[h0]
 ·rcases e1 with ⟨⟨k1,r1,b1,a1⟩,he1⟩
  have hmem:=(uew wY W_F d (by omega) k1 r1 b1 a1).mp he1
  have ai:=a8 ⟨(k1,r1,b1,a1),he1⟩ h0
  dsimp only at ai
  refine natDegree_mul_le.trans ((Nat.add_le_add_left ?_ _).trans ai)
  refine (natDegree_sum_le _ _).trans (Finset.sup_le fun a' _=> ?_)
  refine (natDegree_sum_le _ _).trans (Finset.sup_le fun b' hb'=> ?_)
  have hb'_le:b'<=b1:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hb')
  have al:(((Nat.choose a1 a':Polynomial F)*(C x0^2)^(a1-a'))).natDegree=0:=by
   have:(Nat.choose a1 a':Polynomial F)*(C x0^2)^(a1-a') =
     C ((Nat.choose a1 a':F)*(x0^2)^(a1-a')):=by simp
   rw[this,natDegree_C]
  have hY:((Nat.choose b1 b':Polynomial F)*(y0^2)^(b1-b')).natDegree<=2*dy*(b1-b'):=by
   calc
    _<=(Nat.choose b1 b':Polynomial F).natDegree+((y0^2)^(b1-b')).natDegree:=natDegree_mul_le
    _<=0+(b1-b')*(y0^2).natDegree:=by rw[natDegree_natCast];exact Nat.add_le_add_left natDegree_pow_le 0
    _<=(b1-b')*(2*dy):=by rw[zero_add];exact Nat.mul_le_mul_left _ (natDegree_pow_le.trans (by omega))
    _=2*dy*(b1-b'):=by ring
  have a9:(if r1=0 then
     ((ufB m s e2.1 (k1+e2.2.1) (a'+e2.2.2.1) (b'+e2.2.2.2) idx:ℕ):Polynomial F)
     else
     y0*((ufB m s e2.1 (k1+e2.2.1) (a'+e2.2.2.1) (b'+e2.2.2.2) idx:ℕ):Polynomial F) +
     C x0*((ufB m s e2.1 (k1+1+e2.2.1) (a'+e2.2.2.1) (b'+e2.2.2.2) idx:ℕ):Polynomial F) +
     ((ufB m s (e2.1+1) (k1+e2.2.1) (a'+e2.2.2.1) (b'+e2.2.2.2) idx:ℕ):Polynomial F)).natDegree
     <=dy*r1:=by
   split_ifs with hr0
   ·simp[natDegree_natCast]
   ·have ak:r1=1:=by omega
    subst ak;rw[mul_one]
    refine (natDegree_add_le _ _).trans (max_le ?_ (by simp[natDegree_natCast]))
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    ·exact natDegree_mul_le.trans (by simp[natDegree_natCast,aj])
    ·exact natDegree_mul_le.trans (by simp[natDegree_C,natDegree_natCast])
  calc
   _<=((Nat.choose a1 a':Polynomial F)*(C x0^2)^(a1-a') *
       ((Nat.choose b1 b':Polynomial F)*(y0^2)^(b1-b'))).natDegree+dy*r1:=
      natDegree_mul_le.trans (Nat.add_le_add_left a9 _)
   _<=(0+2*dy*(b1-b'))+dy*r1:=
      Nat.add_le_add_right (natDegree_mul_le.trans (by rw[al];exact Nat.add_le_add_left hY 0)) _
   _<=dy*(2*b1+r1):=by have:b1-b'<=b1:=Nat.sub_le b1 b';nlinarith
lemma u9H {F:Type*} [CommRing F] [CharP F 2] {wY W s dy D:ℕ} (a9:0<wY)
  (c:Jsx wY W s->Polynomial F)
  (hc: ∀ e:Jsx wY W s,c e≠0->(c e).natDegree+dy*(2*e.1.2.2.1+e.1.2.1)<=D):
  wYZ dy (∑ e:Jsx wY W s,cC (c e)*ucS e.1)<=D:=by
 rw[JR1]
 intro k j i hnz
 rw[uha a9] at hnz ⊢
 by_cases h00:j % 2=0/\i % 2=0
 ·simp only[h00,and_self,↓reduceIte] at hnz ⊢
  split_ifs at hnz ⊢ with hm1
  ·have a8:=hc ⟨(k,0,j/2,i/2),hm1⟩ hnz
   dsimp only at a8
   have hj:2*(j/2)+0=j:=by omega
   rw[hj] at a8;exact a8
  ·exact absurd rfl hnz
 ·simp only[h00,↓reduceIte] at hnz ⊢
  by_cases h10:j % 2=1/\i % 2=0
  ·simp only[h10,and_self,↓reduceIte] at hnz ⊢
   split_ifs at hnz ⊢ with hm2
   ·have a8:=hc ⟨(k,1,j/2,i/2),hm2⟩ hnz
    dsimp only at a8
    have hj:2*(j/2)+1=j:=by omega
    rw[hj] at a8;exact a8
   ·exact absurd rfl hnz
  ·simp only[h10,↓reduceIte] at hnz ⊢
   by_cases h01:j % 2=0/\i % 2=1/\0<k
   ·simp only[h01,and_self,↓reduceIte] at hnz ⊢
    split_ifs at hnz ⊢ with hm3
    ·have a8:=hc ⟨(k-1,1,j/2,i/2),hm3⟩ hnz
     dsimp only at a8
     have hj:j<=2*(j/2)+1:=by omega
     nlinarith
    ·exact absurd rfl hnz
   ·simp only[h01,↓reduceIte] at hnz;exact absurd rfl hnz
theorem yQs {F ι:Type*} [Field F] [CharP F 2] [Fintype ι]
  (x:ι->F) (y:ι->Polynomial F) {dy wY W0 s0 m0 D_ZF:ℕ}
  (aA:1<=wY) (hy: ∀ i,(y i).natDegree<=dy)
  (am:dy*(W0/wY)<=D_ZF)
  (hsurplus:Fintype.card ι*Jcl m0 s0*(D_ZF+1)+dy*JR0 wY W0 s0 <
   udw wY W0 s0*(D_ZF+1)):
  ∃ (Q:Jf9 (Polynomial F)) (f_coord:Jsx wY W0 s0->Polynomial F),
   Q = ∑ e:Jsx wY W0 s0,cC (f_coord e)*ucS e.1/\
   Q≠0/\JfU Q=0/\Q.natDegree<=s0/\wdeg wY Q<=W0/\
   wYZ dy Q<=D_ZF/\
   (∀ e:Jsx wY W0 s0,(f_coord e).natDegree+dy*(2*e.1.2.2.1+e.1.2.1)<=D_ZF)/\
   ∀ i:ι,JsG (∑ e:Jsx wY W0 s0,JQF (f_coord e)*udF (C (x i)) (y i) e.1) m0:=by
 classical
 let cap (e:Jsx wY W0 s0):ℕ:=D_ZF+1-dy*(2*e.1.2.2.1+e.1.2.1)
 have ai: ∀ e:Jsx wY W0 s0,dy*(2*e.1.2.2.1+e.1.2.1)<=D_ZF:=by
  intro ⟨⟨k,r,b,a⟩,he⟩
  have aj:=(uew wY W0 s0 (by omega) k r b a).mp he
  have h1:(2*b+r)*wY<=W0:=by nlinarith [aj.2.2]
  have h2:2*b+r<=W0/wY:=(Nat.le_div_iff_mul_le (by omega:0<wY)).mpr h1
  exact (Nat.mul_le_mul_left dy h2).trans am
 let I:=Σ e:Jsx wY W0 s0,Fin (cap e)
 let J:=ι × Jsr m0 s0 × Fin (D_ZF+1)
 let cPoly (v:I->F) (e:Jsx wY W0 s0):Polynomial F:=
  ∑ t:Fin (cap e),C (v ⟨e,t⟩)*X^t.val
 let L:(I->F) →ₗ[F] (J->F):=
  {toFun:=fun v j=>
    let (i,idx,t):=j
    (∑ e:Jsx wY W0 s0,cPoly v e*ugP m0 s0 (C (x i)) (y i) e.1 idx).coeff t.val
   map_add':=by
    intro v1 v2;funext ⟨i,idx,t⟩
    have hc: ∀ e,cPoly (v1+v2) e=cPoly v1 e+cPoly v2 e:=fun e=> by
     dsimp[cPoly];simp[add_mul,Finset.sum_add_distrib]
    simp only[hc,add_mul,Finset.sum_add_distrib,coeff_add,udi,Pi.add_apply]
   map_smul':=by
    intro a v;funext ⟨i,idx,t⟩
    have hc: ∀ e,cPoly (a • v) e=C a*cPoly v e:=fun e=> by
     dsimp[cPoly];simp[Finset.mul_sum,mul_assoc]
    simp only[hc,mul_assoc,← Finset.mul_sum,udi,coeff_C_mul,Pi.smul_apply,
     smul_eq_mul,RingHom.id_apply] }
 have al:Fintype.card J<Fintype.card I:=by
  have hI_eq:Fintype.card I+dy*JR0 wY W0 s0=udw wY W0 s0*(D_ZF+1):=by
   simp only[I,Fintype.card_sigma,Fintype.card_fin]
   have ak:dy*JR0 wY W0 s0 = ∑ e:Jsx wY W0 s0,dy*(2*e.1.2.2.1+e.1.2.1):=by
    unfold JR0;rw[Finset.mul_sum,← Finset.sum_coe_sort]
   rw[ak,← Finset.sum_add_distrib]
   trans ∑ _e:Jsx wY W0 s0,(D_ZF+1)
   ·apply Finset.sum_congr rfl;intro e _
    have aG:=ai e
    dsimp[cap];omega
   ·rw[Finset.sum_const,Finset.card_univ,smul_eq_mul,u3u wY W0 s0 (by omega)]
  simp only[J,Fintype.card_prod,Fintype.card_fin,u3v m0 s0,← mul_assoc]
  omega
 obtain ⟨v,ap,aC⟩:=JXR L al
 let Q:Jf9 (Polynomial F):= ∑ e:Jsx wY W0 s0,cC (cPoly v e)*ucS e.1
 have av:Q≠0:=by
  intro hQ0;apply ap;funext ⟨e,t⟩
  have aI:cPoly v e=0:=by
   rcases e with ⟨⟨k,r,b,a⟩,he⟩
   have hr:=((uew wY W0 s0 (by omega) k r b a).mp he).1
   rcases (show r=0\/r=1 by omega) with rfl|rfl
   ·have h:=congrArg (fun P:Jf9 (Polynomial F)=> ((P.coeff k).coeff (2*b)).coeff (2*a)) hQ0
    dsimp only[Q] at h;rw[uha (by omega),coeff_zero,coeff_zero,coeff_zero] at h
    simpa [he] using h
   ·have h:=congrArg (fun P:Jf9 (Polynomial F)=> ((P.coeff k).coeff (2*b+1)).coeff (2*a)) hQ0
    dsimp only[Q] at h;rw[uha (by omega),coeff_zero,coeff_zero,coeff_zero] at h
    have h1:(2*b+1) % 2=1:=by omega
    have h2:(2*a) % 2=0:=by omega
    have h3:(2*b+1)/2=b:=by omega
    have h4:(2*a)/2=a:=by omega
    simpa [h1,h2,h3,h4,he] using h
  have ht:=congrArg (fun p:Polynomial F=> p.coeff t.val) aI
  dsimp only[cPoly] at ht;rw[udi,coeff_zero,Finset.sum_eq_single t] at ht
  ·simpa [coeff_C_mul,coeff_X_pow] using ht
  ·intro t' _ hne;have:t'.val≠t.val:=fun h=> hne (Fin.ext h)
   simp[coeff_C_mul,coeff_X_pow,this.symm]
  ·intro h;exact absurd (Finset.mem_univ _) h
 have a9:JfU Q=0/\Q.natDegree<=s0/\wdeg wY Q<=W0:=by
  refine (upr aA Q).mpr ⟨cPoly v,rfl,?_⟩
  intro c' hc';funext ⟨⟨k,r,b,a⟩,he⟩
  have hr:=((uew wY W0 s0 (by omega) k r b a).mp he).1
  rcases (show r=0\/r=1 by omega) with rfl|rfl
  ·have h:=congrArg (fun P:Jf9 (Polynomial F)=> ((P.coeff k).coeff (2*b)).coeff (2*a)) hc'
   dsimp only[Q] at h;rw[uha (by omega),uha (by omega)] at h
   simpa [he] using h.symm
  ·have h:=congrArg (fun P:Jf9 (Polynomial F)=> ((P.coeff k).coeff (2*b+1)).coeff (2*a)) hc'
   dsimp only[Q] at h;rw[uha (by omega),uha (by omega)] at h
   have h1:(2*b+1) % 2=1:=by omega
   have h2:(2*a) % 2=0:=by omega
   have h3:(2*b+1)/2=b:=by omega
   have h4:(2*a)/2=a:=by omega
   simpa [h1,h2,h3,h4,he] using h.symm
 have a8: ∀ e:Jsx wY W0 s0,(cPoly v e).natDegree+dy*(2*e.1.2.2.1+e.1.2.1)<=D_ZF:=by
  intro e
  have aG:=ai e
  have hdeg:(cPoly v e).natDegree<=D_ZF-dy*(2*e.1.2.2.1+e.1.2.1):=by
   refine (natDegree_sum_le _ _).trans (Finset.sup_le fun t _=> ?_)
   have ht:=t.isLt;dsimp[cap] at ht
   exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  omega
 have aD:wYZ dy Q<=D_ZF:=u9H (by omega) (cPoly v) (fun e _=> a8 e)
 refine ⟨Q,cPoly v,rfl,av,a9.1,a9.2.1,a9.2.2,aD,a8,?_⟩
 intro i
 have aw: ∀ idx:Jsr m0 s0,
   (∑ e:Jsx wY W0 s0,cPoly v e*ugP m0 s0 (C (x i)) (y i) e.1 idx)=0:=by
  intro idx
  have hdeg:(∑ e:Jsx wY W0 s0,cPoly v e*ugP m0 s0 (C (x i)) (y i) e.1 idx).natDegree<=D_ZF:=by
   refine (natDegree_sum_le _ _).trans (Finset.sup_le fun e _=> natDegree_mul_le.trans ?_)
   have h1:=a8 e
   have h2:=J_1 aA (x i) (y i) (hy i) e idx
   omega
  ext t;rw[coeff_zero]
  by_cases ht:t<D_ZF+1
  ·exact congrFun aC (i,idx,⟨t,ht⟩)
  ·exact coeff_eq_zero_of_natDegree_lt (by omega)
 have hEq:(∑ e:Jsx wY W0 s0,JQF (cPoly v e)*udF (C (x i)) (y i) e.1) =
   ∑ e:Jsx wY W0 s0,JQF (cPoly v e) *
    (udF (C (x i)) (y i) e.1 -
     ∑ idx:Jsr m0 s0,JQF (ugP m0 s0 (C (x i)) (y i) e.1 idx)*udE idx.1):=by
  have ao:(∑ e:Jsx wY W0 s0,JQF (cPoly v e) *
    ∑ idx:Jsr m0 s0,JQF (ugP m0 s0 (C (x i)) (y i) e.1 idx)*udE idx.1)=0:=by
   simp_rw[Finset.mul_sum];rw[Finset.sum_comm]
   apply Finset.sum_eq_zero;intro idx _
   have aB:(∑ e:Jsx wY W0 s0,JQF (cPoly v e) *
      (JQF (ugP m0 s0 (C (x i)) (y i) e.1 idx)*udE idx.1)) =
     JQF (∑ e:Jsx wY W0 s0,cPoly v e*ugP m0 s0 (C (x i)) (y i) e.1 idx) *
      udE idx.1:=by
    rw[show JQF (∑ e:Jsx wY W0 s0,cPoly v e*ugP m0 s0 (C (x i)) (y i) e.1 idx) =
       ∑ e:Jsx wY W0 s0,JQF (cPoly v e*ugP m0 s0 (C (x i)) (y i) e.1 idx)
       from by unfold JQF;simp[map_sum],Finset.sum_mul]
    apply Finset.sum_congr rfl;intro e _;unfold JQF;simp[map_mul,mul_assoc]
   rw[aB,aw idx];simp[JQF]
  rw[← sub_zero (G:=JsD (Polynomial F)) (∑ e:Jsx wY W0 s0,_),← ao,
   ← Finset.sum_sub_distrib (G:=JsD (Polynomial F))]
  apply Finset.sum_congr rfl;intro e _
  have aH: ∀ a b c:JsD (Polynomial F),a*(b-c)=a*b-a*c:=fun a b c=>
   eq_sub_of_add_eq (G:=JsD (Polynomial F)) (by rw[← mul_add,sub_add_cancel (G:=JsD (Polynomial F))])
  exact (aH _ _ _).symm
 rw[hEq];apply upx;intro e _
 have aj:=(uew wY W0 s0 (by omega) e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
 simpa using ulc (unY _)
  (u1I m0 s0 (C (x i)) (y i) e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2 aj.1 aj.2.1)
theorem yQo {F ι:Type*} [Field F] [CharP F 2] [DecidableEq ι]
  (x:ι ↪ F) (y:ι->Polynomial F) {wY W0 s0 m0 A:ℕ}
  (av:1<=wY) (aA:W0<2*A*m0)
  (f_coord:Jsx wY W0 s0->Polynomial F)
  (hvan: ∀ i:ι,JsG (∑ e:Jsx wY W0 s0,JQF (f_coord e)*udF (C (x i)) (y i) e.1) m0)
  (z:F) (P:Polynomial F) (hP:P.natDegree<=wY)
  (Az:Finset ι) (aw:A<=Az.card)
  (hagree: ∀ i∈Az,P.eval (x i)=(y i).eval z):
  Jsy (ubu (∑ e:Jsx wY W0 s0,cC (f_coord e)*ucS e.1) z) P=0:=by
 by_contra hne
 let Q:= ∑ e:Jsx wY W0 s0,cC (f_coord e)*ucS e.1
 let E:=Jsy (ubu Q z) P
 have ai: ∀ i∈Az,(X-C (x i))^(2*m0)∣E:=by
  intro i hi
  have aq:E=JQW (x i) ((y i).eval z) P
    (JQN (∑ e:Jsx wY W0 s0,JQF (f_coord e)*udF (C (x i)) (y i) e.1) z):=by
   dsimp only[E,Q]
   rw[show ubu (∑ e:Jsx wY W0 s0,cC (f_coord e)*ucS e.1) z =
      ∑ e:Jsx wY W0 s0,ubu (cC (f_coord e)*ucS e.1) z
      from by unfold ubu;rw[Polynomial.map_sum],
     show JQN (∑ e:Jsx wY W0 s0,JQF (f_coord e)*udF (C (x i)) (y i) e.1) z =
      ∑ e:Jsx wY W0 s0,JQN (JQF (f_coord e)*udF (C (x i)) (y i) e.1) z
      from by unfold JQN;rw[Polynomial.map_sum],
     u4J,map_sum]
   apply Finset.sum_congr rfl;intro e _
   rw[show ubu (cC (f_coord e)*ucS e.1) z =
      ubu (cC (f_coord e)) z*ubu (ucS e.1) z
      from by unfold ubu;rw[Polynomial.map_mul],
     utc,utd,upN,u4I,
     usr,uwo,uya,map_mul,
     uwm,u4K]
  rw[aq]
  exact JY1 (x i) ((y i).eval z) P (hagree i hi) (u9B (hvan i) z)
 have a9:(∏ i∈Az,(X-C (x i))^(2*m0))∣E:=by
  apply Finset.prod_dvd_of_coprime
  ·intro i _ j _ hij
   apply IsCoprime.pow
   have ao:x i≠x j:=fun h=> hij (x.injective h)
   refine ⟨C (x j-x i)⁻¹,-C (x j-x i)⁻¹,?_⟩
   have hne':x j-x i≠0:=sub_ne_zero.mpr ao.symm
   calc
    C (x j-x i)⁻¹*(X-C (x i)) + -C (x j-x i)⁻¹*(X-C (x j))
     = C (x j-x i)⁻¹*C (x j-x i):=by rw[map_sub];ring
    _=1:=by rw[← map_mul,inv_mul_cancel₀ hne',map_one]
  ·exact ai
 have a8:(∏ i∈Az,(X-C (x i))^(2*m0)).natDegree=Az.card*(2*m0):=by
  rw[natDegree_prod _ _ (fun i _=> pow_ne_zero _ (X_sub_C_ne_zero _))]
  simp[natDegree_pow,natDegree_X_sub_C]
 have ak:Az.card*(2*m0)<=E.natDegree:=by
  rw[← a8];exact natDegree_le_of_dvd a9 hne
 have am:E.natDegree<=W0:=by
  apply uy6 wY W0 av _ P hP
  have ap:ubu Q z = ∑ e:Jsx wY W0 s0,cC ((f_coord e).eval z)*ucS e.1:=by
   dsimp only[Q];unfold ubu;simp only[Polynomial.map_sum,Polynomial.map_mul]
   apply Finset.sum_congr rfl;intro e _
   change ubu (cC (f_coord e)) z*ubu (ucS e.1) z=_
   rw[utc,utd]
  rw[ap,ug4];intro k' j' i' hnz
  rw[uha (by omega)] at hnz
  by_cases h00:j' % 2=0/\i' % 2=0
  ·simp only[h00,and_self,↓reduceIte] at hnz
   split_ifs at hnz with hm1
   ·have hw:=((uew wY W0 s0 (by omega) _ _ _ _).mp hm1).2.2
    have aj:2*(j'/2)=j':=by omega
    have al:2*(i'/2)=i':=by omega
    nlinarith only[hw,aj,al]
   ·exact absurd rfl hnz
  ·simp only[h00,↓reduceIte] at hnz
   by_cases h10:j' % 2=1/\i' % 2=0
   ·simp only[h10,and_self,↓reduceIte] at hnz
    split_ifs at hnz with hm2
    ·have hw:=((uew wY W0 s0 (by omega) _ _ _ _).mp hm2).2.2
     have aj:2*(j'/2)+1=j':=by omega
     have al:2*(i'/2)=i':=by omega
     nlinarith only[hw,aj,al]
    ·exact absurd rfl hnz
   ·simp only[h10,↓reduceIte] at hnz
    by_cases h01:j' % 2=0/\i' % 2=1/\0<k'
    ·simp only[h01,and_self,↓reduceIte] at hnz
     split_ifs at hnz with hm3
     ·have hw:=((uew wY W0 s0 (by omega) _ _ _ _).mp hm3).2.2
      have aj:2*(j'/2)=j':=by omega
      have al:2*(i'/2)+1=i':=by omega
      have aB:(k' - 1)*(wY-1)+1*wY=k'*(wY-1)+1:=by zify [av,h01.2.2];ring
      nlinarith only[hw,aj,al,aB]
     ·exact absurd rfl hnz
    ·simp only[h01,↓reduceIte] at hnz;exact absurd rfl hnz
 nlinarith only[aA,aw,ak,am]
theorem yQp {F ι:Type*} [Field F] [CharP F 2] [Fintype ι] [DecidableEq ι]
  (x:ι ↪ F) (y:ι->Polynomial F) {dy wY W_F d D_ZF m s W D_Z':ℕ}
  (aw:1<=wY) (hd:d<=s) (hW:W_F<=W) (hDZ:D_ZF<=D_Z')
  (bx:dy*(W/wY)<=D_Z')
  (hy: ∀ i,(y i).natDegree<=dy)
  (f_coord:Jsx wY W_F d->Polynomial F)
  (aX:wYZ dy (∑ e:Jsx wY W_F d,cC (f_coord e)*ucS e.1)<=D_ZF)
  (bj:(∑ e:Jsx wY W_F d,cC (f_coord e)*ucS e.1)≠0)
  (bE:(∑ e:Jsx wY W_F d,cC (f_coord e)*ucS e.1).natDegree=d)
  (b9:wdeg wY (∑ e:Jsx wY W_F d,cC (f_coord e)*ucS e.1)=W_F)
  (k:ι->ℕ)
  (ao: ∀ i,
   let Fi:= ∑ e:Jsx wY W_F d,JQF (f_coord e)*udF (C (x i)) (y i) e.1
   k i<=m/\(k i < m->JsG Fi (k i)/\∃ p q,p+q=k i/\JQK Fi p q≠0))
  (hsurplus:
   Fintype.card ι*Jcl m s*(D_Z'+1) +
    dy*(udw wY W s-udw wY (W-W_F) (s-d))*(W/wY) <
   (udw wY W s-udw wY (W-W_F) (s-d))*(D_Z'+1) +
   (∑ i:ι,Jcl (m-k i) (s-d))*(D_Z' - D_ZF+1)):
  ∃ G:Jf9 (Polynomial F),
   G≠0/\JfU G=0/\G.natDegree<=s/\wdeg wY G<=W/\
   wYZ dy G<=D_Z'/\
   (∀ k' j' i',(((G.coeff k').coeff j').coeff i').natDegree<=D_Z')/\
   (¬ ∃ Q':Jf9 (RatFunc F),
    G.map (Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap (Polynomial F) (RatFunc F)))) =
    (∑ e:Jsx wY W_F d,cC (f_coord e)*ucS e.1).map
     (Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap (Polynomial F) (RatFunc F))))*Q')/\
   (∀ (A:ℕ),W<2*A*m-> ∀ (z:F) (P:Polynomial F),
    P.natDegree<=wY →
    ∀ (Az:Finset ι),A<=Az.card →
    (∀ i∈Az,P.eval (x i)=(y i).eval z) →
    Jsy (ubu (∑ e:Jsx wY W_F d,cC (f_coord e)*ucS e.1) z) P=0 →
    Jsy (ubu G z) P=0)/\
   (∃ (g_coord:Jsx wY W s->Polynomial F)
     (v_coord: ∀ i:ι,Jsr (m-k i) (s-d)->Polynomial F),
    G = ∑ e:Jsx wY W s,cC (g_coord e)*ucS e.1/\
    ∀ i:ι,JsG
     ((∑ e:Jsx wY W s,JQF (g_coord e)*udF (C (x i)) (y i) e.1) -
      (∑ e1:Jsx wY W_F d,JQF (f_coord e1)*udF (C (x i)) (y i) e1.1) *
      (∑ b:Jsr (m-k i) (s-d),JQF (v_coord i b)*udE b.1)) m):=by
 classical
 let Fpoly:Jf9 (Polynomial F):= ∑ e:Jsx wY W_F d,cC (f_coord e)*ucS e.1
 let alg:Polynomial F →+* RatFunc F:=algebraMap (Polynomial F) (RatFunc F)
 let liftC:Jf9 (Polynomial F) →+* Jf9 (RatFunc F):=
  Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.mapRingHom alg))
 have ai:liftC Fpoly≠0:=by
  intro h0;apply bj
  apply Polynomial.ext;intro k';apply Polynomial.ext;intro j';apply Polynomial.ext;intro i'
  have h:=congrArg (fun P:Jf9 (RatFunc F)=> ((P.coeff k').coeff j').coeff i') h0
  simp only[liftC,coe_mapRingHom,coeff_map,coeff_zero] at h
  have h0':((Fpoly.coeff k').coeff j').coeff i'=0:=
   (IsFractionRing.injective (Polynomial F) (RatFunc F)) (by rw[map_zero];exact h)
  simpa only [Fpoly,coeff_zero] using h0'
 have ap:JfU Fpoly=0/\Fpoly.natDegree<=d/\wdeg wY Fpoly<=W_F:=by
  refine (upr aw Fpoly).mpr ⟨f_coord,rfl,?_⟩
  intro c' hc';funext ⟨⟨k',r,b,a⟩,he⟩
  have hr:=((uew wY W_F d (by omega) k' r b a).mp he).1
  rcases (show r=0\/r=1 by omega) with rfl|rfl
  ·have h:=congrArg (fun P:Jf9 (Polynomial F)=> ((P.coeff k').coeff (2*b)).coeff (2*a)) hc'
   dsimp only[Fpoly] at h;rw[uha (by omega),uha (by omega)] at h
   simpa [he] using h.symm
  ·have h:=congrArg (fun P:Jf9 (Polynomial F)=> ((P.coeff k').coeff (2*b+1)).coeff (2*a)) hc'
   dsimp only[Fpoly] at h;rw[uha (by omega),uha (by omega)] at h
   have h1:(2*b+1) % 2=1:=by omega
   have h2:(2*a) % 2=0:=by omega
   have h3:(2*b+1)/2=b:=by omega
   have h4:(2*a)/2=a:=by omega
   simpa [h1,h2,h3,h4,he] using h.symm
 have hRatChar2:CharP (RatFunc F) 2:=charP_of_injective_ringHom (IsFractionRing.injective (Polynomial F) (RatFunc F)) 2
 have a9:JfU (liftC Fpoly)=0/\(liftC Fpoly).natDegree<=d/\wdeg wY (liftC Fpoly)<=W_F:=by
  refine ⟨?_,?_,?_⟩
  ·ext k' j' i'
   have h:=congrArg (fun P:Jf9 (Polynomial F)=> ((P.coeff k').coeff j').coeff i') ap.1
   rw[uhv,coeff_add,coeff_add,coeff_dXBi,coeff_derivative] at h ⊢
   simp only[liftC,coe_mapRingHom,coeff_map,coeff_zero] at h ⊢
   have h1:alg ((((Fpoly.coeff k').coeff j').coeff (i'+1))*((i'+1:ℕ):Polynomial F)) =
     alg (((Fpoly.coeff k').coeff j').coeff (i'+1))*((i'+1:ℕ):RatFunc F):=by simp
   cases k' with
   | zero=> simpa [h1] using congrArg alg h
   | succ k''=>
     simp only[Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,coeff_derivative,
      coe_mapRingHom,coeff_map] at h ⊢
     rw[show ((j':Polynomial (Polynomial F))+1)=C ((j':Polynomial F)+1) by simp,coeff_mul_C] at h
     rw[show ((j':Polynomial (RatFunc F))+1)=C ((j':RatFunc F)+1) by simp,coeff_mul_C]
     have:=congrArg alg h;simpa using this
  ·rw[natDegree_le_iff_coeff_eq_zero];intro k' hk'
   simp only[liftC,coe_mapRingHom,coeff_map,coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ap.2.1 hk'),map_zero]
  ·rw[ug4];intro k' j' i' hnz
   simp only[liftC,coe_mapRingHom,coeff_map] at hnz
   have hnz':((Fpoly.coeff k').coeff j').coeff i'≠0:=fun h0=> hnz (by rw[h0,map_zero])
   exact (ug4 wY W_F Fpoly).mp ap.2.2 k' j' i' hnz'
 let toPolyRat (W' s':ℕ) (c:Jsx wY W' s'->RatFunc F):Jf9 (RatFunc F):=
  ∑ e:Jsx wY W' s',cC (c e)*ucS e.1
 let coordRat (Q:Jf9 (RatFunc F)) (e:Jsx wY W s):RatFunc F:=
  if e.1.2.1=0 then ((Q.coeff e.1.1).coeff (2*e.1.2.2.1)).coeff (2*e.1.2.2.2)
  else ((Q.coeff e.1.1).coeff (2*e.1.2.2.1+1)).coeff (2*e.1.2.2.2)
 let T:(Jsx wY (W - W_F) (s - d)->RatFunc F) →ₗ[RatFunc F] (Jsx wY W s->RatFunc F):=
  {toFun:=fun c=> coordRat (liftC Fpoly*toPolyRat (W-W_F) (s-d) c)
   map_add':=fun c1 c2=> by
    funext e
    have hadd:toPolyRat (W-W_F) (s-d) (c1+c2) =
      toPolyRat (W-W_F) (s-d) c1+toPolyRat (W-W_F) (s-d) c2:=by
     dsimp[toPolyRat];rw[← Finset.sum_add_distrib]
     apply Finset.sum_congr rfl;intro e' _;simp[cC,add_mul]
    dsimp[coordRat];rw[hadd,mul_add];split_ifs<;>simp
   map_smul':=fun a c=> by
    funext e
    have bo:toPolyRat (W-W_F) (s-d) (a • c) =
      cC a*toPolyRat (W-W_F) (s-d) c:=by
     dsimp[toPolyRat];rw[Finset.mul_sum]
     apply Finset.sum_congr rfl;intro e' _;simp[cC,mul_assoc]
    have hmul: ∀ P:Jf9 (RatFunc F),liftC Fpoly*(cC a*P)=cC a*(liftC Fpoly*P):=fun P=> by ring
    dsimp[coordRat];rw[bo,hmul];split_ifs<;>simp[cC,coeff_C_mul] }
 have a8: ∀ c,toPolyRat W s (T c)=liftC Fpoly*toPolyRat (W-W_F) (s-d) c:=by
  intro c
  let Q:=liftC Fpoly*toPolyRat (W-W_F) (s-d) c
  have bV:JfU (toPolyRat (W-W_F) (s-d) c)=0/\
    (toPolyRat (W-W_F) (s-d) c).natDegree<=s-d/\
    wdeg wY (toPolyRat (W-W_F) (s-d) c)<=W-W_F:=by
   refine (upr aw _).mpr ⟨c,rfl,?_⟩
   intro c' hc';funext ⟨⟨k',r,b,a⟩,he⟩
   have hr:=((uew wY (W-W_F) (s-d) (by omega) k' r b a).mp he).1
   rcases (show r=0\/r=1 by omega) with rfl|rfl
   ·have h:=congrArg (fun P:Jf9 (RatFunc F)=> ((P.coeff k').coeff (2*b)).coeff (2*a)) hc'
    dsimp only[toPolyRat] at h;rw[uha (by omega),uha (by omega)] at h
    simpa [he] using h.symm
   ·have h:=congrArg (fun P:Jf9 (RatFunc F)=> ((P.coeff k').coeff (2*b+1)).coeff (2*a)) hc'
    dsimp only[toPolyRat] at h;rw[uha (by omega),uha (by omega)] at h
    have h1:(2*b+1) % 2=1:=by omega
    have h2:(2*a) % 2=0:=by omega
    have h3:(2*b+1)/2=b:=by omega
    have h4:(2*a)/2=a:=by omega
    simpa [h1,h2,h3,h4,he] using h.symm
  have bt:JfU Q=0/\Q.natDegree<=s/\wdeg wY Q<=W:=by
   refine ⟨?_,?_,?_⟩
   ·dsimp[Q];rw[urS,a9.1,bV.1,zero_mul,mul_zero,add_zero]
   ·dsimp[Q];exact natDegree_mul_le.trans (by omega)
   ·by_cases h0:toPolyRat (W-W_F) (s-d) c=0
    ·simp[Q,h0,wdeg]
    ·dsimp[Q];rw[wdeg_mul wY ai h0];omega
  obtain ⟨c',bD',_⟩:=(upr aw Q).mp bt
  have hc'eq:c'=T c:=by
   funext ⟨⟨k',r,b,a⟩,he⟩
   have hr:=((uew wY W s (by omega) k' r b a).mp he).1
   rcases (show r=0\/r=1 by omega) with rfl|rfl
   ·have h:=congrArg (fun P:Jf9 (RatFunc F)=> ((P.coeff k').coeff (2*b)).coeff (2*a)) bD'
    rw[uha (by omega)] at h
    simpa [T,coordRat,Q,he] using h.symm
   ·have h:=congrArg (fun P:Jf9 (RatFunc F)=> ((P.coeff k').coeff (2*b+1)).coeff (2*a)) bD'
    rw[uha (by omega)] at h
    have h1:(2*b+1) % 2=1:=by omega
    have h2:(2*a) % 2=0:=by omega
    have h3:(2*b+1)/2=b:=by omega
    have h4:(2*a)/2=a:=by omega
    simpa [T,coordRat,Q,h1,h2,h3,h4,he] using h.symm
  rw[← hc'eq];exact bD'.symm
 have aW:Function.Injective T:=by
  intro c1 c2 h
  have aq:liftC Fpoly*toPolyRat (W-W_F) (s-d) c1=liftC Fpoly*toPolyRat (W-W_F) (s-d) c2:=by
   rw[← a8,← a8,h]
  have hpoly:=mul_left_cancel₀ ai aq
  funext ⟨⟨k',r,b,a⟩,he⟩
  have hr:=((uew wY (W-W_F) (s-d) (by omega) k' r b a).mp he).1
  rcases (show r=0\/r=1 by omega) with rfl|rfl
  ·have h':=congrArg (fun P:Jf9 (RatFunc F)=> ((P.coeff k').coeff (2*b)).coeff (2*a)) hpoly
   dsimp only[toPolyRat] at h';rw[uha (by omega),uha (by omega)] at h'
   simpa [he] using h'
  ·have h':=congrArg (fun P:Jf9 (RatFunc F)=> ((P.coeff k').coeff (2*b+1)).coeff (2*a)) hpoly
   dsimp only[toPolyRat] at h';rw[uha (by omega),uha (by omega)] at h'
   have h1:(2*b+1) % 2=1:=by omega
   have h2:(2*a) % 2=0:=by omega
   have h3:(2*b+1)/2=b:=by omega
   have h4:(2*a)/2=a:=by omega
   simpa [h1,h2,h3,h4,he] using h'
 obtain ⟨I0,aJ,aM⟩:=e_ T aW
 let cap (e:Jsx wY W s):ℕ:=D_Z'+1-dy*(2*e.1.2.2.1+e.1.2.1)
 have aH: ∀ e:Jsx wY W s,dy*(2*e.1.2.2.1+e.1.2.1)<=dy*(W/wY):=by
  intro ⟨⟨k',r,b,a⟩,he⟩
  have am:=(uew wY W s (by omega) k' r b a).mp he
  have h1:(2*b+r)*wY<=W:=by nlinarith [am.2.2]
  exact Nat.mul_le_mul_left dy ((Nat.le_div_iff_mul_le (by omega:0<wY)).mpr h1)
 let I_G:=Σ e:{ e:Jsx wY W s // e∈I0 },Fin (cap e.1)
 let I_V:=(Σ i:ι,Jsr (m-k i) (s-d)) × Fin (D_Z' - D_ZF+1)
 let I_all:=I_G ⊕ I_V
 let J_all:=ι × Jsr m s × Fin (D_Z'+1)
 let gPoly (u:I_all->F) (e:Jsx wY W s):Polynomial F:=
  if h:e∈I0 then ∑ t:Fin (cap e),C (u (Sum.inl ⟨⟨e,h⟩,t⟩))*X^t.val else 0
 let vPoly (u:I_all->F) (i:ι) (b:Jsr (m-k i) (s-d)):Polynomial F:=
  ∑ t:Fin (D_Z' - D_ZF+1),C (u (Sum.inr (⟨i,b⟩,t)))*X^t.val
 let L:(I_all->F) →ₗ[F] (J_all->F):=
  {toFun:=fun u j=>
    let (i,idx,t):=j
    ((∑ e:Jsx wY W s,gPoly u e*ugP m s (C (x i)) (y i) e.1 idx) -
     (∑ b:Jsr (m-k i) (s-d),vPoly u i b*uhA (C (x i)) (y i) f_coord b.1 idx)).coeff t.val
   map_add':=by
    intro u1 u2;funext ⟨i,idx,t⟩
    have hg: ∀ e,gPoly (u1+u2) e=gPoly u1 e+gPoly u2 e:=fun e=> by
     dsimp[gPoly];split_ifs<;>[simp[add_mul,Finset.sum_add_distrib];simp]
    have hv: ∀ b,vPoly (u1+u2) i b=vPoly u1 i b+vPoly u2 i b:=fun b=> by
     dsimp[vPoly];simp[add_mul,Finset.sum_add_distrib]
    simp only[hg,hv,add_mul,Finset.sum_add_distrib,coeff_sub,coeff_add,Pi.add_apply];ring
   map_smul':=by
    intro a u;funext ⟨i,idx,t⟩
    have hg: ∀ e,gPoly (a • u) e=C a*gPoly u e:=fun e=> by
     dsimp[gPoly];split_ifs<;>[simp[Finset.mul_sum,mul_assoc];simp]
    have hv: ∀ b,vPoly (a • u) i b=C a*vPoly u i b:=fun b=> by
     dsimp[vPoly];simp[Finset.mul_sum,mul_assoc]
    simp only[hg,hv,mul_assoc,← Finset.mul_sum,← mul_sub,coeff_C_mul,Pi.smul_apply,
     smul_eq_mul,RingHom.id_apply] }
 have bq:Fintype.card J_all<Fintype.card I_all:=by
  have be:I0.card=udw wY W s-udw wY (W-W_F) (s-d):=by
   rw[u3u wY W s (by omega),u3u wY (W-W_F) (s-d) (by omega)] at aJ
   omega
  have a_:I0.card*(D_Z'+1)<=Fintype.card I_G+dy*I0.card*(W/wY):=by
   have h1:I0.card*(D_Z'+1-dy*(W/wY))<=Fintype.card I_G:=by
    simp only[I_G,Fintype.card_sigma,Fintype.card_fin]
    calc
     I0.card*(D_Z'+1-dy*(W/wY))
      = ∑ _e:{ e:Jsx wY W s // e∈I0 },(D_Z'+1-dy*(W/wY)):=by
        rw[Finset.sum_const,Finset.card_univ,Fintype.card_coe,smul_eq_mul]
     _<= ∑ e:{ e:Jsx wY W s // e∈I0 },cap e.1:=by
        apply Finset.sum_le_sum;intro e _
        have:=aH e.1;dsimp[cap];omega
   have hsub:I0.card*(D_Z'+1)-dy*I0.card*(W/wY)=I0.card*(D_Z'+1-dy*(W/wY)):=by
    rw[Nat.mul_sub_left_distrib];congr 1;ring
   have hle_mul:dy*I0.card*(W/wY)<=I0.card*(D_Z'+1):=by
    calc
     dy*I0.card*(W/wY)=I0.card*(dy*(W/wY)):=by ring
     _<=I0.card*(D_Z'+1):=Nat.mul_le_mul_left _ (by omega)
   omega
  simp only[I_all,I_V,J_all,Fintype.card_sum,Fintype.card_prod,Fintype.card_sigma,
   Fintype.card_fin,u3v]
  rw[be] at a_
  have hJ:Fintype.card ι*(Jcl m s*(D_Z'+1))=Fintype.card ι*Jcl m s*(D_Z'+1):=by ring
  omega
 obtain ⟨u,bF,ch⟩:=JXR L bq
 let G:Jf9 (Polynomial F):= ∑ e:Jsx wY W s,cC (gPoly u e)*ucS e.1
 have aI: ∀ e:Jsx wY W s,(gPoly u e).natDegree+dy*(2*e.1.2.2.1+e.1.2.1)<=D_Z':=by
  intro e
  have bZ:=(aH e).trans bx
  have hdeg:(gPoly u e).natDegree<=D_Z' - dy*(2*e.1.2.2.1+e.1.2.1):=by
   dsimp[gPoly];split_ifs
   ·refine (natDegree_sum_le _ _).trans (Finset.sup_le fun t _=> ?_)
    have ht:=t.isLt;dsimp[cap] at ht
    exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
   ·simp
  omega
 have aC:=JXU (by omega) f_coord aX
 have aj: ∀ i:ι,
   JsG ((∑ e:Jsx wY W s,JQF (gPoly u e)*udF (C (x i)) (y i) e.1) -
    (∑ e1:Jsx wY W_F d,JQF (f_coord e1)*udF (C (x i)) (y i) e1.1) *
    (∑ b:Jsr (m-k i) (s-d),JQF (vPoly u i b)*udE b.1)) m:=by
  intro i
  have aK: ∀ idx:Jsr m s,
    (∑ e:Jsx wY W s,gPoly u e*ugP m s (C (x i)) (y i) e.1 idx) -
    (∑ b:Jsr (m-k i) (s-d),vPoly u i b*uhA (C (x i)) (y i) f_coord b.1 idx)=0:=by
   intro idx
   have bG:(∑ e:Jsx wY W s,gPoly u e*ugP m s (C (x i)) (y i) e.1 idx).natDegree<=D_Z':=by
    refine (natDegree_sum_le _ _).trans (Finset.sup_le fun e _=> natDegree_mul_le.trans ?_)
    have h1:=aI e
    have h2:=J_1 aw (x i) (y i) (hy i) e idx
    omega
   have hdeg2:(∑ b:Jsr (m-k i) (s-d),
     vPoly u i b*uhA (C (x i)) (y i) f_coord b.1 idx).natDegree<=D_Z':=by
    refine (natDegree_sum_le _ _).trans (Finset.sup_le fun b _=> natDegree_mul_le.trans ?_)
    have hv:(vPoly u i b).natDegree<=D_Z' - D_ZF:=
     (natDegree_sum_le _ _).trans (Finset.sup_le fun t _=>
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp t.isLt))
    have hnf:=yIt aw (x i) (y i) (hy i) f_coord aC b.1 idx
    omega
   have hdeg:=(natDegree_sub_le _ _).trans (max_le bG hdeg2)
   ext t;rw[coeff_zero]
   by_cases ht:t<D_Z'+1
   ·exact congrFun ch (i,idx,⟨t,ht⟩)
   ·exact coeff_eq_zero_of_natDegree_lt (by omega)
  have h1:JsG ((∑ e:Jsx wY W s,JQF (gPoly u e)*udF (C (x i)) (y i) e.1) -
    ∑ idx:Jsr m s,JQF (∑ e:Jsx wY W s,gPoly u e*ugP m s (C (x i)) (y i) e.1 idx) *
     udE idx.1) m:=by
   have aO:(∑ e:Jsx wY W s,JQF (gPoly u e)*udF (C (x i)) (y i) e.1) -
     ∑ idx:Jsr m s,JQF (∑ e:Jsx wY W s,gPoly u e*ugP m s (C (x i)) (y i) e.1 idx) *
      udE idx.1 =
     ∑ e:Jsx wY W s,JQF (gPoly u e) *
      (udF (C (x i)) (y i) e.1 -
       ∑ idx:Jsr m s,JQF (ugP m s (C (x i)) (y i) e.1 idx)*udE idx.1):=by
    simp_rw[JQF,map_sum,Finset.sum_mul]
    rw[Finset.sum_comm,← Finset.sum_sub_distrib (G:=JsD (Polynomial F))]
    apply Finset.sum_congr rfl;intro e _
    have bH: ∀ a b c:JsD (Polynomial F),a*(b-c)=a*b-a*c:=fun a b c=>
     eq_sub_of_add_eq (G:=JsD (Polynomial F)) (by rw[← mul_add,sub_add_cancel (G:=JsD (Polynomial F))])
    rw[bH];congr 1
    refine (Finset.sum_congr rfl fun idx _=> ?_).trans (Finset.mul_sum _ _ _).symm
    simp only[map_mul,mul_assoc]
   rw[aO];apply upx;intro e _
   have am:=(uew wY W s (by omega) e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
   simpa using ulc (unY _)
    (u1I m s (C (x i)) (y i) e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2 am.1 am.2.1)
  have h2:JsG ((∑ e1:Jsx wY W_F d,JQF (f_coord e1)*udF (C (x i)) (y i) e1.1) *
    (∑ b:Jsr (m-k i) (s-d),JQF (vPoly u i b)*udE b.1) -
    ∑ idx:Jsr m s,JQF (∑ b:Jsr (m-k i) (s-d),
     vPoly u i b*uhA (C (x i)) (y i) f_coord b.1 idx)*udE idx.1) m:=by
   have aO:(∑ e1:Jsx wY W_F d,JQF (f_coord e1)*udF (C (x i)) (y i) e1.1) *
     (∑ b:Jsr (m-k i) (s-d),JQF (vPoly u i b)*udE b.1) -
     ∑ idx:Jsr m s,JQF (∑ b:Jsr (m-k i) (s-d),
      vPoly u i b*uhA (C (x i)) (y i) f_coord b.1 idx)*udE idx.1 =
     ∑ b:Jsr (m-k i) (s-d),JQF (vPoly u i b) *
      ((∑ e1:Jsx wY W_F d,JQF (f_coord e1)*udF (C (x i)) (y i) e1.1)*udE b.1 -
       ∑ idx:Jsr m s,JQF (uhA (C (x i)) (y i) f_coord b.1 idx)*udE idx.1):=by
    have cg:(∑ e1:Jsx wY W_F d,JQF (f_coord e1)*udF (C (x i)) (y i) e1.1) *
      (∑ b:Jsr (m-k i) (s-d),JQF (vPoly u i b)*udE b.1) =
      ∑ b:Jsr (m-k i) (s-d),
       (∑ e1:Jsx wY W_F d,JQF (f_coord e1)*udF (C (x i)) (y i) e1.1) *
       (JQF (vPoly u i b)*udE b.1):=Finset.mul_sum _ _ _
    have b_:(∑ idx:Jsr m s,JQF (∑ b:Jsr (m-k i) (s-d),
       vPoly u i b*uhA (C (x i)) (y i) f_coord b.1 idx)*udE idx.1) =
      ∑ b:Jsr (m-k i) (s-d),∑ idx:Jsr m s,
       JQF (vPoly u i b*uhA (C (x i)) (y i) f_coord b.1 idx)*udE idx.1:=by
     trans ∑ idx:Jsr m s,∑ b:Jsr (m-k i) (s-d),
       JQF (vPoly u i b*uhA (C (x i)) (y i) f_coord b.1 idx)*udE idx.1
     ·apply Finset.sum_congr rfl;intro idx _;unfold JQF;simp only[map_sum,Finset.sum_mul]
     ·exact Finset.sum_comm
    rw[cg,b_,← Finset.sum_sub_distrib (G:=JsD (Polynomial F))]
    apply Finset.sum_congr rfl;intro b _
    have bH: ∀ a b' c:JsD (Polynomial F),a*(b' - c)=a*b' - a*c:=fun a b' c=>
     eq_sub_of_add_eq (G:=JsD (Polynomial F)) (by rw[← mul_add,sub_add_cancel (G:=JsD (Polynomial F))])
    rw[bH]
    refine congrArg₂ (· - ·) (by rw[← mul_assoc,mul_comm _ (JQF (vPoly u i b)),mul_assoc]) ?_
    refine (Finset.sum_congr rfl fun idx _=> ?_).trans (Finset.mul_sum _ _ _).symm
    unfold JQF;simp only[map_mul,mul_assoc]
   rw[aO];apply upx;intro b _
   have hb:=((ujg (m-k i) (s-d) _ _ _ _).mp b.2).1
   simpa using ulc (unY _)
    (JXS (by omega) hd (C (x i)) (y i) f_coord b.1 hb)
  have ba:(∑ idx:Jsr m s,JQF (∑ e:Jsx wY W s,
    gPoly u e*ugP m s (C (x i)) (y i) e.1 idx)*udE idx.1) =
    ∑ idx:Jsr m s,JQF (∑ b:Jsr (m-k i) (s-d),
     vPoly u i b*uhA (C (x i)) (y i) f_coord b.1 idx)*udE idx.1:=by
   apply Finset.sum_congr rfl;intro idx _;rw[sub_eq_zero.mp (aK idx)]
  have bm:=uxQ h1 h2
  rwa [ba,sub_sub_sub_cancel_right] at bm
 have bl:G≠0:=by
  intro hG0
  have bL: ∀ e:Jsx wY W s,gPoly u e=0:=by
   intro ⟨⟨k',r,b,a⟩,he⟩
   have hr:=((uew wY W s (by omega) k' r b a).mp he).1
   rcases (show r=0\/r=1 by omega) with rfl|rfl
   ·have h:=congrArg (fun P:Jf9 (Polynomial F)=> ((P.coeff k').coeff (2*b)).coeff (2*a)) hG0
    dsimp only[G] at h;rw[uha (by omega),coeff_zero,coeff_zero,coeff_zero] at h
    simpa [he] using h
   ·have h:=congrArg (fun P:Jf9 (Polynomial F)=> ((P.coeff k').coeff (2*b+1)).coeff (2*a)) hG0
    dsimp only[G] at h;rw[uha (by omega),coeff_zero,coeff_zero,coeff_zero] at h
    have h1:(2*b+1) % 2=1:=by omega
    have h2:(2*a) % 2=0:=by omega
    have h3:(2*b+1)/2=b:=by omega
    have h4:(2*a)/2=a:=by omega
    simpa [h1,h2,h3,h4,he] using h
  have bY: ∀ i:ι,∀ b:Jsr (m-k i) (s-d),vPoly u i b=0:=by
   intro i
   by_cases hkm:k i < m
   ·have bf:=aj i
    simp only[bL,JQF,map_zero,zero_mul,Finset.sum_const_zero,zero_sub] at bf
    have hneg:JsG ((∑ e1:Jsx wY W_F d,JQF (f_coord e1)*udF (C (x i)) (y i) e1.1) *
      (∑ b:Jsr (m-k i) (s-d),JQF (vPoly u i b)*udE b.1)) m:=by
     intro p q hpq;have:=bf p q hpq
     unfold JQK at this ⊢;rw[coeff_sub,coeff_sub,coeff_zero,coeff_zero] at this
     exact (sub_eq_zero.mp this).symm
    have bB:JsG (∑ b:Jsr (m-k i) (s-d),JQF (vPoly u i b)*udE b.1) (m-k i):=by
     by_contra hnot
     have aR:=(ao i).2 hkm
     have aS:=JXX aR.1 aR.2 hnot
     rw[Nat.add_sub_cancel' (le_of_lt hkm)] at aS
     exact aS hneg
    exact u4l (m-k i) (s-d) (vPoly u i) bB
   ·intro b;exfalso
    have bZ:=(ao i).1
    have h0:m-k i=0:=by omega
    have hlt:=((ujg (m-k i) (s-d) _ _ _ _).mp b.2).2.1
    omega
  apply bF;funext x'
  rcases x' with ⟨⟨e,he⟩,t⟩|⟨⟨i,b⟩,t⟩
  ·have hc:=bL e;dsimp only[gPoly] at hc;rw[dif_pos he] at hc
   have ht:=congrArg (fun p:Polynomial F=> p.coeff t.val) hc
   rw[udi,coeff_zero,Finset.sum_eq_single t] at ht
   ·simpa [coeff_C_mul,coeff_X_pow] using ht
   ·intro t' _ hne;have:t'.val≠t.val:=fun h=> hne (Fin.ext h)
    simp[coeff_C_mul,coeff_X_pow,this.symm]
   ·intro h;exact absurd (Finset.mem_univ _) h
  ·have hc:=bY i b;dsimp only[vPoly] at hc
   have ht:=congrArg (fun p:Polynomial F=> p.coeff t.val) hc
   rw[udi,coeff_zero,Finset.sum_eq_single t] at ht
   ·simpa [coeff_C_mul,coeff_X_pow] using ht
   ·intro t' _ hne;have:t'.val≠t.val:=fun h=> hne (Fin.ext h)
    simp[coeff_C_mul,coeff_X_pow,this.symm]
   ·intro h;exact absurd (Finset.mem_univ _) h
 have ak:JfU G=0/\G.natDegree<=s/\wdeg wY G<=W:=by
  refine (upr aw G).mpr ⟨gPoly u,rfl,?_⟩
  intro c' hc';funext ⟨⟨k',r,b,a⟩,he⟩
  have hr:=((uew wY W s (by omega) k' r b a).mp he).1
  rcases (show r=0\/r=1 by omega) with rfl|rfl
  ·have h:=congrArg (fun P:Jf9 (Polynomial F)=> ((P.coeff k').coeff (2*b)).coeff (2*a)) hc'
   dsimp only[G] at h;rw[uha (by omega),uha (by omega)] at h
   simpa [he] using h.symm
  ·have h:=congrArg (fun P:Jf9 (Polynomial F)=> ((P.coeff k').coeff (2*b+1)).coeff (2*a)) hc'
   dsimp only[G] at h;rw[uha (by omega),uha (by omega)] at h
   have h1:(2*b+1) % 2=1:=by omega
   have h2:(2*a) % 2=0:=by omega
   have h3:(2*b+1)/2=b:=by omega
   have h4:(2*a)/2=a:=by omega
   simpa [h1,h2,h3,h4,he] using h.symm
 have bP:wYZ dy G<=D_Z':=u9H (by omega) (gPoly u) (fun e _=> aI e)
 refine ⟨G,bl,ak.1,ak.2.1,ak.2.2,bP,unG bP,?_,?_,⟨gPoly u,vPoly u,rfl,aj⟩⟩
 ·
  rintro ⟨Q',hQ'0⟩
  have hQ':liftC G=liftC Fpoly*Q':=hQ'0
  have al:liftC G≠0:=by
   intro h0;apply bl
   refine Polynomial.ext fun k'=> Polynomial.ext fun j'=> Polynomial.ext fun i'=> ?_
   have h:=congrArg (fun P:Jf9 (RatFunc F)=> ((P.coeff k').coeff j').coeff i') h0
   simp only[liftC,coe_mapRingHom,coeff_map,coeff_zero] at h
   exact (IsFractionRing.injective (Polynomial F) (RatFunc F)) (by simp only[coeff_zero,map_zero];exact h)
  have hQ'ne:Q'≠0:=by intro h0;rw[h0,mul_zero] at hQ';exact al hQ'
  have aB:JfU (liftC G)=0/\(liftC G).natDegree<=s/\wdeg wY (liftC G)<=W:=by
   refine ⟨?_,?_,?_⟩
   ·refine Polynomial.ext fun k'=> Polynomial.ext fun j'=> Polynomial.ext fun i'=> ?_
    have h:=congrArg (fun P:Jf9 (Polynomial F)=> ((P.coeff k').coeff j').coeff i') ak.1
    rw[uhv,coeff_add,coeff_add,coeff_dXBi,coeff_derivative] at h ⊢
    simp only[liftC,coe_mapRingHom,coeff_map,coeff_zero] at h ⊢
    cases k' with
    | zero=> simpa using congrArg alg h
    | succ k''=>
      simp only[Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,coeff_derivative,
       coe_mapRingHom,coeff_map] at h ⊢
      rw[show ((j':Polynomial (Polynomial F))+1)=C ((j':Polynomial F)+1) by simp,coeff_mul_C] at h
      rw[show ((j':Polynomial (RatFunc F))+1)=C ((j':RatFunc F)+1) by simp,coeff_mul_C]
      have:=congrArg alg h;simpa using this
   ·rw[natDegree_le_iff_coeff_eq_zero];intro k' hk'
    simp only[liftC,coe_mapRingHom,coeff_map,coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ak.2.1 hk'),map_zero]
   ·rw[ug4];intro k' j' i' hnz
    simp only[liftC,coe_mapRingHom,coeff_map] at hnz
    have hnz':((G.coeff k').coeff j').coeff i'≠0:=fun h0=> hnz (by rw[h0,map_zero])
    exact (ug4 wY W G).mp ak.2.2 k' j' i' hnz'
  have aA:(liftC Fpoly).natDegree=d:=by
   have aQ:=IsFractionRing.injective (Polynomial F) (RatFunc F)
   have bI: ∀ k',(liftC Fpoly).coeff k'≠0↔Fpoly.coeff k'≠0:=by
    intro k';simp only[liftC,coe_mapRingHom,coeff_map,ne_eq]
    constructor
    ·intro h h0;apply h;rw[h0,Polynomial.map_zero]
    ·intro h h0;apply h
     refine Polynomial.ext fun j'=> Polynomial.ext fun i'=> ?_
     have:=congrArg (fun p:Jas (RatFunc F)=> (p.coeff j').coeff i') h0
     simp only[coe_mapRingHom,coeff_map,coeff_zero] at this
     exact aQ (by simp only[coeff_zero,map_zero];exact this)
   apply le_antisymm a9.2.1
   by_cases hd0:d=0
   ·omega
   ·apply le_natDegree_of_ne_zero;rw[bI,← bE];exact leadingCoeff_ne_zero.mpr bj
  have av:wdeg wY (liftC Fpoly)=W_F:=by
   have aQ:=IsFractionRing.injective (Polynomial F) (RatFunc F)
   apply le_antisymm a9.2.2
   rw[← b9,ug4];intro k' j' i' hnz
   have hnz':(((liftC Fpoly).coeff k').coeff j').coeff i'≠0:=by
    simp only[liftC,coe_mapRingHom,coeff_map];intro h0;exact hnz (aQ (by rw[map_zero];exact h0))
   exact (ug4 wY (wdeg wY (liftC Fpoly)) (liftC Fpoly)).mp le_rfl k' j' i' hnz'
  have hQ'mem:JfU Q'=0/\Q'.natDegree<=s-d/\wdeg wY Q'<=W-W_F:=by
   refine ⟨?_,?_,?_⟩
   ·have hD:=congrArg JfU hQ'
    rw[aB.1,urS,a9.1,zero_mul,zero_add] at hD
    exact (mul_eq_zero.mp hD.symm).resolve_left ai
   ·have aL:=natDegree_mul ai hQ'ne;rw[← hQ',aA] at aL;omega
   ·have aY:=wdeg_mul wY ai hQ'ne;rw[← hQ',av] at aY;omega
  obtain ⟨c1,bu,_⟩:=(upr aw Q').mp hQ'mem
  have bu':Q'=toPolyRat (W-W_F) (s-d) c1:=bu
  have aU:toPolyRat W s (fun e=> alg (gPoly u e))=liftC G:=by
   dsimp only[toPolyRat,G,liftC];rw[map_sum]
   apply Finset.sum_congr rfl;intro e _;rw[map_mul];congr 1
   ·unfold cC;simp[alg,coe_mapRingHom]
   ·unfold ucS cR cY cX;simp[map_mul,map_pow,map_add,coe_mapRingHom]
  have bC:T c1=fun e=> alg (gPoly u e):=by
   have aq:toPolyRat W s (T c1)=toPolyRat W s (fun e=> alg (gPoly u e)):=by
    rw[a8,← bu',← hQ',aU]
   funext ⟨⟨k',r,b,a⟩,he⟩
   have hr:=((uew wY W s (by omega) k' r b a).mp he).1
   rcases (show r=0\/r=1 by omega) with rfl|rfl
   ·have h:=congrArg (fun P:Jf9 (RatFunc F)=> ((P.coeff k').coeff (2*b)).coeff (2*a)) aq
    dsimp only[toPolyRat] at h;rw[uha (by omega),uha (by omega)] at h
    simpa [he] using h
   ·have h:=congrArg (fun P:Jf9 (RatFunc F)=> ((P.coeff k').coeff (2*b+1)).coeff (2*a)) aq
    dsimp only[toPolyRat] at h;rw[uha (by omega),uha (by omega)] at h
    have h1:(2*b+1) % 2=1:=by omega
    have h2:(2*a) % 2=0:=by omega
    have h3:(2*b+1)/2=b:=by omega
    have h4:(2*a)/2=a:=by omega
    simpa [h1,h2,h3,h4,he] using h
  have aN:(fun e=> alg (gPoly u e))=0:=
   aM (fun e=> alg (gPoly u e)) (fun e he=> by dsimp only[gPoly];rw[dif_neg he,map_zero]) ⟨c1,bC⟩
  apply al;rw[← aU];dsimp only[toPolyRat]
  apply Finset.sum_eq_zero;intro e _;rw[congrFun aN e];simp[cC]
 ·
  intro A hWlt z P hP Az hAz hagree hFvan
  by_contra hGvan
  let E:=Jsy (ubu G z) P
  have aG: ∀ i∈Az,(X-C (x i))^(2*m)∣E:=by
   intro i hi
   have aZ:=u9B (aj i) z
   have bM:=JY1 (x i) ((y i).eval z) P (hagree i hi) aZ
   have c9:JQW (x i) ((y i).eval z) P
     (JQN ((∑ e:Jsx wY W s,JQF (gPoly u e)*udF (C (x i)) (y i) e.1) -
      (∑ e1:Jsx wY W_F d,JQF (f_coord e1)*udF (C (x i)) (y i) e1.1) *
      (∑ b:Jsr (m-k i) (s-d),JQF (vPoly u i b)*udE b.1)) z)=E:=by
    have hsub:JQN ((∑ e:Jsx wY W s,JQF (gPoly u e)*udF (C (x i)) (y i) e.1) -
      (∑ e1:Jsx wY W_F d,JQF (f_coord e1)*udF (C (x i)) (y i) e1.1) *
      (∑ b:Jsr (m-k i) (s-d),JQF (vPoly u i b)*udE b.1)) z =
      JQN (∑ e:Jsx wY W s,JQF (gPoly u e)*udF (C (x i)) (y i) e.1) z -
      JQN (∑ e1:Jsx wY W_F d,JQF (f_coord e1)*udF (C (x i)) (y i) e1.1) z *
      JQN (∑ b:Jsr (m-k i) (s-d),JQF (vPoly u i b)*udE b.1) z:=by
     rw[← usr]
     exact eq_sub_of_add_eq (G:=JsD F)
      (by rw[← JY2,sub_add_cancel (G:=JsD (Polynomial F))])
    rw[hsub,map_sub,map_mul]
    have bO:JQW (x i) ((y i).eval z) P
      (JQN (∑ e:Jsx wY W s,JQF (gPoly u e)*udF (C (x i)) (y i) e.1) z)=E:=by
     dsimp only[E,G]
     rw[show JQN (∑ e:Jsx wY W s,_) z = ∑ e:Jsx wY W s,
        JQN (JQF (gPoly u e)*udF (C (x i)) (y i) e.1) z
        from by unfold JQN;simp[Polynomial.map_sum],
       show ubu (∑ e:Jsx wY W s,_) z = ∑ e:Jsx wY W s,
        ubu (cC (gPoly u e)*ucS e.1) z
        from by unfold ubu;simp[Polynomial.map_sum],
       map_sum,u4J]
     apply Finset.sum_congr rfl;intro e _
     rw[usr,uwo,uya,map_mul,uwm,
      u4K,
      show ubu (_*_) z=ubu (cC (gPoly u e)) z*ubu (ucS e.1) z
       from by unfold ubu;simp[Polynomial.map_mul],
      utc,utd,upN,u4I]
    have bN:JQW (x i) ((y i).eval z) P
      (JQN (∑ e1:Jsx wY W_F d,JQF (f_coord e1)*udF (C (x i)) (y i) e1.1) z)=0:=by
     rw[show JQN (∑ e1:Jsx wY W_F d,_) z = ∑ e1:Jsx wY W_F d,
        JQN (JQF (f_coord e1)*udF (C (x i)) (y i) e1.1) z
        from by unfold JQN;simp[Polynomial.map_sum],map_sum]
     trans Jsy (ubu Fpoly z) P
     ·dsimp only[Fpoly]
      rw[show ubu (∑ e1:Jsx wY W_F d,_) z = ∑ e1:Jsx wY W_F d,
         ubu (cC (f_coord e1)*ucS e1.1) z
         from by unfold ubu;simp[Polynomial.map_sum],u4J]
      apply Finset.sum_congr rfl;intro e1 _
      rw[usr,uwo,uya,map_mul,uwm,
       u4K,
       show ubu (_*_) z=ubu (cC (f_coord e1)) z*ubu (ucS e1.1) z
        from by unfold ubu;simp[Polynomial.map_mul],
       utc,utd,upN,u4I]
     ·exact hFvan
    rw[bO,bN,zero_mul,sub_zero]
   rwa [c9] at bM
  have aF:(∏ i∈Az,(X-C (x i))^(2*m))∣E:=by
   apply Finset.prod_dvd_of_coprime
   ·intro i _ j _ hij
    apply IsCoprime.pow
    have bJ:x i≠x j:=fun h=> hij (x.injective h)
    refine ⟨C (x j-x i)⁻¹,-C (x j-x i)⁻¹,?_⟩
    have hne':x j-x i≠0:=sub_ne_zero.mpr bJ.symm
    calc
     C (x j-x i)⁻¹*(X-C (x i)) + -C (x j-x i)⁻¹*(X-C (x j))
      = C (x j-x i)⁻¹*C (x j-x i):=by rw[map_sub];ring
     _=1:=by rw[← map_mul,inv_mul_cancel₀ hne',map_one]
   ·exact aG
  have aD:(∏ i∈Az,(X-C (x i))^(2*m)).natDegree=Az.card*(2*m):=by
   rw[natDegree_prod _ _ (fun i _=> pow_ne_zero _ (X_sub_C_ne_zero _))]
   simp[natDegree_pow,natDegree_X_sub_C]
  have aV:Az.card*(2*m)<=E.natDegree:=by
   rw[← aD];exact natDegree_le_of_dvd aF hGvan
  have b7:E.natDegree<=W:=by
   apply uy6 wY W aw _ P hP
   rw[ug4];intro k' j' i' hnz
   have am:ubu G z = ∑ e:Jsx wY W s,cC ((gPoly u e).eval z)*ucS e.1:=by
    dsimp only[G];unfold ubu;simp only[Polynomial.map_sum,Polynomial.map_mul]
    apply Finset.sum_congr rfl;intro e _
    change ubu (cC (gPoly u e)) z*ubu (ucS e.1) z=_
    rw[utc,utd]
   rw[am,uha (by omega)] at hnz
   by_cases h00:j' % 2=0/\i' % 2=0
   ·simp only[h00,and_self,↓reduceIte] at hnz
    split_ifs at hnz with hm1
    ·have hw:=((uew wY W s (by omega) _ _ _ _).mp hm1).2.2
     have aP:2*(j'/2)=j':=by omega
     have aT:2*(i'/2)=i':=by omega
     nlinarith only[hw,aP,aT]
    ·exact absurd rfl hnz
   ·simp only[h00,↓reduceIte] at hnz
    by_cases h10:j' % 2=1/\i' % 2=0
    ·simp only[h10,and_self,↓reduceIte] at hnz
     split_ifs at hnz with hm2
     ·have hw:=((uew wY W s (by omega) _ _ _ _).mp hm2).2.2
      have aP:2*(j'/2)+1=j':=by omega
      have aT:2*(i'/2)=i':=by omega
      nlinarith only[hw,aP,aT]
     ·exact absurd rfl hnz
    ·simp only[h10,↓reduceIte] at hnz
     by_cases h01:j' % 2=0/\i' % 2=1/\0<k'
     ·simp only[h01,and_self,↓reduceIte] at hnz
      split_ifs at hnz with hm3
      ·have hw:=((uew wY W s (by omega) _ _ _ _).mp hm3).2.2
       have aP:2*(j'/2)=j':=by omega
       have aT:2*(i'/2)+1=i':=by omega
       have bW:(k' - 1)*(wY-1)+1*wY=k'*(wY-1)+1:=by zify [aw,h01.2.2];ring
       nlinarith only[hw,aP,aT,bW]
      ·exact absurd rfl hnz
     ·simp only[h01,↓reduceIte] at hnz;exact absurd rfl hnz
  nlinarith only[hWlt,hAz,aV,b7]

import ProximityPrize.SubmissionBinaryLower.OuterPair72
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.uiU
open Polynomial ubi uck ucK
open scoped BigOperators Classical
noncomputable section
variable {K:Type} [Field K] [CharP K 2]
local notation "A" => Polynomial K
local notation "B" => Polynomial (Polynomial K)
local notation "P" => ContactPoly (Polynomial K)
local notation (priority:=high) "X" => Polynomial.X
open LG
lemma shape{f:P}(h:f.natDegree=1)(g:contactDeriv f=0):
 derivative (cf f 1 4)=head f/\cf f 1 1=0/\cf f 1 3=0:=by
 have e:=uhv f 1
 rw[g,coeff_zero,if_neg (by decide)] at e
 have a:=congrArg (fun p:Polynomial B=>p.coeff 4) e
 change (0:Polynomial B).coeff 4=(_+_:Polynomial B).coeff 4 at a
 rw[coeff_zero,coeff_add,coeff_dXBi,coeff_derivative] at a
 have d:=uhv f 2
 rw[g,coeff_zero,if_neg (by decide),coeff_eq_zero_of_natDegree_lt (by omega:f.natDegree<2)] at d
 have t (i:ℕ):(f.coeff 1).coeff (i+1)*(i+1:B)=0:=by
  have u:=congrArg (fun p:Polynomial B=>p.coeff i) d.symm
  change (_+_:Polynomial B).coeff i=(0:Polynomial B).coeff i at u
  simpa only[coeff_add,coeff_dXBi,coeff_zero,map_zero,zero_add,show 2-1=1 by rfl,coeff_derivative] using u
 have c:(2:B)=0:=CharTwo.two_eq_zero
 have b:(4:B)=0:=by linear_combination 2*c
 refine⟨?_,?_,?_⟩
 ·rw[show ((4:ℕ):B)=0 by simpa using b,zero_add,mul_one] at a
  change derivative ((f.coeff 1).coeff 4)=(f.coeff 0).coeff (4+1)
  have u:=eq_neg_of_add_eq_zero_left a.symm
  simpa [CharTwo.neg_eq] using u
 ·simpa [cf] using t 0
 ·simpa [cf,c] using t 2
lemma degree{f:P}(c:wdeg 1048575 f<=5677590)
 (i:ℕ)(d:i<=4)(a:(f.coeff 1).natDegree=4):
 (cf f 1 i).natDegree+i*1048575+1048574<=5677590:=by
 by_cases b:cf f 1 i=0
 ·rw[b,natDegree_zero];omega
 exact(ug4 _ _ _).mp c 1 i (cf f 1 i).natDegree (by change (cf f 1 i).coeff _≠0;rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr b)
variable {I:Type} [Fintype I]
def nodes(x:I->K):A:=∏i:I,(X-C (x i))
def ezo(x:I->K)(f:P)(h:B)(z:K):Prop:=
 ∀ l:A→+*AlgebraicClosure K,l (nodes x)≠0->l (aq7 (head f) z)≠0 ->
 l (aq7 (cf f 1 4) z)=0->l (aq7 (cf f 1 2) z)=0->l (aq7 (cf f 1 0) z)=0->l (aq7 h z)=0
lemma iGb(x:I->K):amH ((nodes x).map C) 0:=by
 intro i;rw[coeff_map,natDegree_C]
lemma amH.prod{a b:B}{H:ℕ}(e:amH a H)(f:amH b 0)(c:a≠0)(d:b≠0):amH (a*b) H:=by
 have u:TS a<=H:=(uur ..).mpr e
 have v:TS b<=0:=(uur ..).mpr f
 apply(uur ..).mp
 rw[ehG c d];omega
lemma btO{f:P}{q:ℕ}(x:I->K)(sz:Fintype.card I=2097152)
 (fn:f≠0)(U:f.natDegree=1)(iv:contactDeriv f=0)(D:(f.coeff 1).natDegree=4)
 (L:wdeg 1048575 f<=5677590)(ht:mixed q f<=42*q):
 ∃ (h:B)(E:Finset K),Gate f h (mixed q f)/\h.natDegree<=434716 /\
   E.card<=470000000*q /\ ∀z∉E,a5V x f h z/\ezo x f h z:=by
 by_cases J:head f=0
 ·refine⟨1,∅,⟨one_ne_zero,?_,fun _=>one_dvd _,Or.inl rfl⟩,by simp,by simp,?_⟩
  ·intro i;simp[coeff_one];split<;>simp
  intro z w
  refine⟨⟨by simp[aq7],by simp[aq7],by simp[aq7,isCoprime_one_left],fun i=>by simp[aq7,isCoprime_one_left]⟩,?_⟩
  intro l _ N;simp[J,aq7] at N
 let a:=cf f 1 4
 let b:=cf f 1 2
 let c:=cf f 1 0
 let d:=head f*((nodes x).map C)
 have k (r y:ℕ):amH (cf f r y) (mixed q f):=by
  intro i
  by_cases o:(cf f r y).coeff i=0
  ·simp[o]
  exact(Nat.le_add_right _ _).trans ((ujW q _ f).mp le_rfl r y i o)
 have m:a≠0:=by
  unfold a cf
  rw[<-D,coeff_natDegree]
  apply leadingCoeff_ne_zero.mpr
  rw[<-U,coeff_natDegree];exact leadingCoeff_ne_zero.mpr fn
 have H:a.natDegree<=434716:=by have u:=degree L 4 (by decide) D;unfold a;omega
 have V:b.natDegree<=2531866:=by have u:=degree L 2 (by decide) D;unfold b;omega
 have W:c.natDegree<=4629016:=by have u:=degree L 0 (by decide) D;unfold c;omega
 have O:=shape U iv
 have hd:(head f).natDegree<=434716:=by
  rw[<-O.1];exact(natDegree_derivative_le a).trans ((Nat.sub_le ..).trans H)
 have xn:nodes x≠0:=Finset.prod_ne_zero_iff.mpr fun i _=>X_sub_C_ne_zero _
 have xd:(nodes x).natDegree=2097152:=by
  unfold nodes;rw[natDegree_prod _ _ (fun i _=>X_sub_C_ne_zero (x i))];simp[sz]
 have S:(nodes x).map C≠(0:B):=(Polynomial.map_ne_zero_iff C_injective).mpr xn
 have dn:d≠0:=mul_ne_zero J S
 have dd:d.natDegree<=2531868:=by
  refine natDegree_mul_le.trans ?_
  have l:((nodes x).map C:B).natDegree<=(nodes x).natDegree:=natDegree_map_le
  omega
 have pd:amH d (mixed q f):=(k 0 5).prod (iGb x) J S
 obtain⟨j,E,jn,ja,jb,ec,je⟩:=pair (b:=b) m (k 1 4) (k 1 2)
 have pj:amH j (mixed q f):=(k 1 4).dvd m ja
 obtain⟨g,F,gn,gj,gc,fc,ge⟩:=pair (b:=c) jn pj (k 1 0)
 obtain⟨h,o,hg,cp,he⟩:=leave (d:=d) gn
 have M:=hg.trans (gj.trans ja)
 have T:amH h (mixed q f):=(k 1 4).dvd m M
 have Q:=(natDegree_le_of_dvd M m).trans H
 obtain⟨G,uc,u⟩:=fTS o dn T pd cp
 refine⟨h,E∪(F∪G),⟨o,T,?_,Or.inr J⟩,Q,?_,?_⟩
 ·intro y
  by_cases e:4<y
  ·unfold cf;rw[coeff_eq_zero_of_natDegree_lt (D.trans_lt e)];exact dvd_zero _
  interval_cases y
  ·exact hg.trans gc
  ·rw[O.2.1];exact dvd_zero _
  ·exact hg.trans (gj.trans jb)
  ·rw[O.2.2];exact dvd_zero _
  exact M
 ·have jd:=(natDegree_le_of_dvd ja m).trans H
  have v:=Nat.mul_le_mul_right (mixed q f) (Nat.add_le_add_left (Nat.add_le_add H V) 2)
  have v':=Nat.mul_le_mul_right (mixed q f) (Nat.add_le_add_left (Nat.add_le_add jd W) 2)
  have wa:=Nat.mul_le_mul_right (mixed q f) (Nat.add_le_add_left (Nat.add_le_add Q dd) 2)
  have s1:=Finset.card_union_le E (F∪G);have s2:=Finset.card_union_le F G
  rw[add_comm _ 2] at ec fc uc
  omega
 intro z w
 simp only[Finset.mem_union,not_or] at w
 obtain⟨n,r,s⟩:=u z w.2.2
 have R:aq7 d z=aq7 (head f) z*nodes x:=by
  unfold d aq7
  rw[Polynomial.map_mul,Polynomial.map_map]
  have p:(evalRingHom z).comp (C:K→+*A)=RingHom.id K:=by ext;simp
  rw[p,Polynomial.map_id]
 rw[R] at s
 refine⟨⟨n,r,s.of_mul_right_left,?_⟩,?_⟩
 ·intro i
  have di:X-C (x i)∣nodes x:=Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  obtain⟨t,dt⟩:=di;have cp:=s.of_mul_right_right;rw[dt] at cp;exact cp.of_mul_right_left
 intro l lo N ra rb rc
 apply he z l
 ·rw[R,map_mul];exact mul_ne_zero N lo
 exact ge z w.2.1 l (je z w.1 l ra rb) rc

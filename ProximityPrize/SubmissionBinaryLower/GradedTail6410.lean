import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import ProximityPrize.SubmissionBinaryLower.FactorAssemblyS36410
import ProximityPrize.SubmissionBinaryLower.GroupOfZeroMiddleHybridProfile6407
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uAnl
open scoped BigOperators
set_option maxHeartbeats 1200000
private lemma affine_sum (n:ℕ)(A B C D:ℤ):
  6*(∑ j∈Finset.range n,(A-B*j)*(C-D*j))=
   6*n*A*C-3*n*(n-1)*(A*D+B*C)+n*(n-1)*(2*n-1)*B*D:=by
 induction n with
 | zero=> simp
 | succ n ih=>
  rw[Finset.sum_range_succ,mul_add,ih]
  push_cast
  ring
lemma sum6 (n A B C D:ℕ)(c: ∀ j< n,B*j<= A)(d: ∀ j< n,D*j<= C):
  6*((∑ j∈Finset.range n,(A-B*j)*(C-D*j):ℕ):ℤ)=
   6*n*A*C-3*n*(n-1)*(A*D+B*C)+n*(n-1)*(2*n-1)*B*D:=by
 have b:((∑ j∈Finset.range n,(A-B*j)*(C-D*j):ℕ):ℤ)=
   ∑ j∈Finset.range n,((A:ℤ)-B*j)*((C:ℤ)-D*j):=by
  rw[Nat.cast_sum];apply Finset.sum_congr rfl;intro j hj;have a:=Finset.mem_range.mp hj;rw[Nat.cast_mul,Nat.cast_sub (c j a),Nat.cast_sub (d j a),Nat.cast_mul,Nat.cast_mul]
 rw[b,affine_sum]
end ProximityPrize.SubmissionBinaryLower.uAnl
namespace ProximityPrize.SubmissionBinaryLower.ujq
section
open uwO uACt
open uAnl (sum6)
open scoped BigOperators
set_option maxRecDepth 6200
set_option maxHeartbeats 2000000
abbrev mG:ℕ:=15560
abbrev sG:ℕ:=2330
abbrev dG:ℕ:=22555
abbrev WG:ℕ:=23651161889
abbrev seedG (q:ℕ):ℕ:=231730969*q
def ordinaryG (q k:ℕ):ℕ:=
 ∑ j∈Finset.range k,(k-j)*(seedG q+1-q*j)
def colsG (q:ℕ):ℕ:=
 ∑ j∈Finset.range (dG+1),(WG+1-1048575*j)*(seedG q+1-q*j)
def tailFeeG (q:ℕ):ℕ:=
 2715615*(2*(seedG q-q*mG+1))+6340961025*(40*q)
lemma select {I:Type*} [DecidableEq I](E₀ c a:Finset I)(big:578826<=2*E₀.card+c.card+6*a.card):
  ∃ (E F B:Finset I)(half:ℕ),E⊆E₀/\F⊆c/\B⊆a /\
   F.card=2*half /\
   ((E.card+half+3*B.card=289413)\/(E.card=0/\half=0/\B.card=96471)):=by
 by_cases d:96471<=a.card
 .obtain ⟨B,bs,bc⟩:=Finset.exists_subset_card_eq d
  exact ⟨∅,∅,B,0,Finset.empty_subset _,Finset.empty_subset _,bs,rfl,Or.inr ⟨rfl,rfl,bc⟩⟩
 .let b:=a.card
  let e:=min E₀.card (289413-3*b);let h:=289413-3*b-e
  have f:2*h<= c.card:=by
   unfold h e b;omega
  obtain ⟨E,es,ec⟩:=Finset.exists_subset_card_eq (min_le_left E₀.card (289413-3*b));obtain ⟨F,fs,fc⟩:=Finset.exists_subset_card_eq f;refine ⟨E,F,a,h,es,fs,subset_rfl,fc,Or.inl ?_⟩;rw[ec];unfold h e b;omega
def tailDepth {I:Type*} [DecidableEq I](E:Finset I)(i:I):ℕ:=
 if i∈E then 2330 else 1165
def degreeCap {I:Type*} [DecidableEq I](E:Finset I)(i:I):ℕ:=
 if i∈E then 2 else 4
def primary {I:Type*} [DecidableEq I](E F B:Finset I)(i:I):ℕ:=
 mG+(if i∈E∪F then tailDepth E i else 0)+(if i∈B then 6990 else 0)
private lemma full_sum:(∑ l:Fin 2330,(2330-l.val))=2715615:=by decide +kernel
private lemma half_sum:(∑ l:Fin 1165,(1165-l.val))=679195:=by decide +kernel
private lemma ord_exact (q k:ℕ)(e:q=1\/q=2)(f:k<=40000)(b:ℤ)(c:6*b=6*(k:ℤ)*(k:ℤ)*((seedG q+1:ℕ):ℤ) -
    3*(k:ℤ)*((k:ℤ)-1)*((k:ℤ)*(q:ℤ)+((seedG q+1:ℕ):ℤ)) +
    (k:ℤ)*((k:ℤ)-1)*(2*(k:ℤ)-1)*(q:ℤ)):
  (ordinaryG q k:ℤ)=b:=by
 have d (j:ℕ) (h:j< k):q*j<= seedG q+1:=by
  unfold seedG;rcases e with rfl|rfl<;>omega
 have a:=sum6 k k 1 (seedG q+1) q (by intro j hj;simpa using hj.le) d
 simp only[one_mul] at a;change 6*(ordinaryG q k:ℤ)=_ at a
 have h6:6*(ordinaryG q k:ℤ)=6*b:=by
  rw[a,c];ring
 omega
private lemma cols_exact (q:ℕ)(b:q=1\/q=2):
  (colsG q:ℤ)=0xd16c5d97d63327e55ce*(q:ℤ)-0xf29a2f9fad32*(q-1):=by
 have w (j:ℕ) (h:j< dG+1):1048575*j<= WG+1:=by unfold dG WG at *;omega
 have c (j:ℕ) (h:j< dG+1):q*j<= seedG q+1:=by unfold dG seedG at *;rcases b with rfl|rfl<;>omega
 have a:=sum6 (dG+1) (WG+1) 1048575 (seedG q+1) q w c;change 6*(colsG q:ℤ)=_ at a
 generalize (colsG q:ℤ)=v at a ⊢
 rcases b with rfl|rfl<;>norm_num[dG,WG,seedG] at a ⊢<;>omega
private lemma base_order (q:ℕ)(a:q=1\/q=2):
  (ordinaryG q mG:ℤ)=0x63aac4be253334*(q:ℤ)-121064580*(q-1):=
 ord_exact q mG a (by decide) _ (by rcases a with rfl|rfl<;>norm_num[mG,seedG])
private lemma uCXT (q:ℕ)(a:q=1\/q=2):
  (ordinaryG q 16725:ℤ)=0x732645bf1c1472*(q:ℤ)-139871175*(q-1):=
 ord_exact q 16725 a (by decide) _ (by rcases a with rfl|rfl<;>norm_num[seedG])
private lemma exc_order (q:ℕ)(a:q=1\/q=2):
  (ordinaryG q (mG+sG):ℤ)=0x83bfcd476cf5bd*(q:ℤ)-160034995*(q-1):=
 ord_exact q (mG+sG) a (by decide) _ (by rcases a with rfl|rfl<;>norm_num[mG,sG,seedG])
private lemma uCEb (q:ℕ)(a:q=1\/q=2):
  (ordinaryG q (mG+3*sG):ℤ)=0xd15225554e91c7*(q:ℤ)-254262525*(q-1):=
 ord_exact q (mG+3*sG) a (by decide) _ (by rcases a with rfl|rfl<;>norm_num[mG,sG,seedG])
private lemma uCHQ:
 (∑ l:Fin 2330,(2330-l.val)*(dG-mG-(2+1)*(2330-l.val)+1))=6340961025:=by decide +kernel
private lemma uCNQ:
 (∑ l:Fin 1165,(1165-l.val)*(dG-mG-(4+1)*(1165-l.val)+1))=2112975645:=by decide +kernel
private lemma uCdL (q:ℕ):
  tailCost (seedG q-q*mG) (dG-mG) (40*q) 2 2330=tailFeeG q:=by unfold tailCost tailFeeG;rw[full_sum,uCHQ]
lemma uCeo (q:ℕ)(a:q=1\/q=2):
  2*(ordinaryG q 16725+tailCost (seedG q-q*mG) (dG-mG) (40*q) 4 1165) <=
   ordinaryG q (mG+sG)+tailFeeG q+ordinaryG q mG:=by have base:=base_order q a;have b:=exc_order q a;have c:=uCXT q a;apply (Int.ofNat_le).mp;simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat];rw[base,b,c];unfold tailCost;rw[half_sum,uCNQ];rcases a with rfl|rfl<;>norm_num[seedG,mG,dG,tailFeeG]
lemma surplusG (q e b:ℕ)(a:q=1\/q=2)(i:e+b<=2097152)(c:e+3*b=289413\/(e=0/\b=96471)):
  (2097152-e-b)*ordinaryG q mG+e*(ordinaryG q (mG+sG)+tailFeeG q)+b*ordinaryG q (mG+3*sG)<colsG q:=by
 apply Int.ofNat_lt.mp;have f:((2097152-e-b:ℕ):ℤ)=(2097152:ℤ)-(e:ℤ)-(b:ℤ):=by omega
 have g:(0:ℤ)<=(b:ℤ):=by positivity
 have h:(0:ℤ)<=(e:ℤ):=by positivity
 simp only[Nat.cast_add,Nat.cast_mul];rw[f,base_order q a,exc_order q a,uCEb q a,cols_exact q a];unfold tailFeeG;rcases c with hch | ⟨rfl,rfl⟩
 .have d:(e:ℤ)+3*(b:ℤ)=289413:=by exact_mod_cast hch
  rcases a with rfl|rfl<;>norm_num[seedG,mG,dG]<;>linarith only[d,g,h]
 .rcases a with rfl|rfl<;>norm_num[seedG,mG,dG]
lemma uDct (q:ℕ):
  Fintype.card (utQ.Columns 1048575 q WG (seedG q) dG)=colsG q:=by
 rw[utQ.uAr7,colsG];apply Finset.sum_congr rfl;intro j hj;have c:j<=22555:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hj);have a:1048575*j<= WG:=by change 1048575*j<=23651161889;omega
 have b:q*j<= seedG q:=by
  unfold seedG;rw[Nat.mul_comm 231730969 q];exact Nat.mul_le_mul_left q (by omega)
 rw[show WG-1048575*j+1=WG+1-1048575*j by omega,
  show seedG q-q*j+1=seedG q+1-q*j by omega]
private lemma uC95 {I:Type*} [DecidableEq I] [Fintype I](g:Fintype.card I=2097152)(q:ℕ)(E F B:Finset I)(a:Disjoint E F)(d:Disjoint E B)(e:Disjoint F B):
  Fintype.card (OrdRows (primary E F B) q (seedG q))=
   (2097152-E.card-F.card-B.card)*ordinaryG q mG+E.card*ordinaryG q (mG+sG)+
    F.card*ordinaryG q 16725+B.card*ordinaryG q (mG+3*sG):=by
 have te:Disjoint (E∪F) B:=Finset.disjoint_union_left.mpr ⟨d,e⟩;rw[uBAR]
 have m (i:I):
   (∑ j∈Finset.range (primary E F B i),(primary E F B i-j)*(seedG q-q*j+1)) =
    ordinaryG q (primary E F B i):=by
  unfold ordinaryG;apply Finset.sum_congr rfl;intro j hj;have f:=Finset.mem_range.mp hj
  have b:q*j<= seedG q:=by
   unfold seedG;rw[Nat.mul_comm 231730969 q];apply Nat.mul_le_mul_left;unfold primary tailDepth mG at f;split_ifs at f<;>omega
  rw[show seedG q-q*j+1=seedG q+1-q*j by omega]
 simp only[m];let R:=(Finset.univ:Finset I) \ ((E∪F)∪B);have l:(Finset.univ:Finset I)=R∪((E∪F)∪B):=by simp[R,Finset.sdiff_union_of_subset]
 have split:Disjoint R ((E∪F)∪B):=Finset.sdiff_disjoint
 have s:R.card=2097152-E.card-F.card-B.card:=by
  unfold R
  rw[Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,g,
   Finset.card_union_of_disjoint te,Finset.card_union_of_disjoint a,Nat.sub_sub,Nat.sub_sub]
  omega
 rw[l,Finset.sum_union split,Finset.sum_union te,Finset.sum_union a]
 have ar:(∑ i∈R,ordinaryG q (primary E F B i))=R.card*ordinaryG q mG:=by
  rw[show R.card*ordinaryG q mG=∑ _i∈R,ordinaryG q mG by simp[nsmul_eq_mul]]
  apply Finset.sum_congr rfl;intro i hi;have n:=(Finset.mem_sdiff.mp hi).2;have ab:i∉B:=fun h=> n (Finset.mem_union_right _ h)
  have k:i∉E∪F:=fun h=> n (Finset.mem_union_left _ h)
  simp[primary,k,ab]
 have o:(∑ i∈E,ordinaryG q (primary E F B i))=E.card*ordinaryG q (mG+sG):=by
  rw[show E.card*ordinaryG q (mG+sG)=∑ _i∈E,ordinaryG q (mG+sG) by simp[nsmul_eq_mul]]
  apply Finset.sum_congr rfl;intro i hi;have c:i∉B:=fun hb=> Finset.disjoint_left.mp d hi hb
  simp[primary,tailDepth,hi,c,sG]
 have p:(∑ i∈F,ordinaryG q (primary E F B i))=F.card*ordinaryG q 16725:=by
  rw[show F.card*ordinaryG q 16725=∑ _i∈F,ordinaryG q 16725 by simp[nsmul_eq_mul]]
  apply Finset.sum_congr rfl;intro i hi;have r:i∉E:=fun he=> Finset.disjoint_left.mp a he hi
  have c:i∉B:=fun hb=> Finset.disjoint_left.mp e hi hb
  simp[primary,tailDepth,r,hi,c,mG]
 have ab:(∑ i∈B,ordinaryG q (primary E F B i))=B.card*ordinaryG q (mG+3*sG):=by
  rw[show B.card*ordinaryG q (mG+3*sG)=∑ _i∈B,ordinaryG q (mG+3*sG) by simp[nsmul_eq_mul]]
  apply Finset.sum_congr rfl;intro i hi;have n:i∉E∪F:=fun he=> Finset.disjoint_left.mp te he hi
  simp[primary,hi,n,sG]
 rw[ar,o,p,ab,s];ring
lemma dimension {I:Type*} [DecidableEq I] [Fintype I](d:Fintype.card I=2097152)(q:ℕ)(j:q=1\/q=2)(E F B:Finset I)(b:Disjoint E F)(f:Disjoint E B)(g:Disjoint F B)(a:ℕ)(e:F.card=2*a)(k:(E.card+a+3*B.card=289413)\/(E.card=0/\a=0/\B.card=96471)):
  Fintype.card (OrdRows (primary E F B) q (seedG q))+
   (∑ i∈E∪F,tailCost (seedG q-q*mG) (dG-mG) (40*q) (degreeCap E i) (tailDepth E i)) <
    Fintype.card (utQ.Columns 1048575 q WG (seedG q) dG):=by
 rw[uDct,uC95 d q E F B b f g,Finset.sum_union b]
 have n:(∑ i∈E,tailCost (seedG q-q*mG) (dG-mG) (40*q) (degreeCap E i) (tailDepth E i))=
   E.card*tailFeeG q:=by
  rw[show E.card*tailFeeG q=∑ _i∈E,tailFeeG q by simp[nsmul_eq_mul]]
  apply Finset.sum_congr rfl;intro i hi;simpa [degreeCap,tailDepth,hi] using uCdL q
 have o:(∑ i∈F,tailCost (seedG q-q*mG) (dG-mG) (40*q) (degreeCap E i) (tailDepth E i))=
   F.card*tailCost (seedG q-q*mG) (dG-mG) (40*q) 4 1165:=by
  rw[show F.card*tailCost (seedG q-q*mG) (dG-mG) (40*q) 4 1165=
   ∑ _i∈F,tailCost (seedG q-q*mG) (dG-mG) (40*q) 4 1165 by simp[nsmul_eq_mul]]
  apply Finset.sum_congr rfl;intro i hi;have p:i∉E:=fun he=> Finset.disjoint_left.mp b he hi
  simp[degreeCap,tailDepth,p]
 rw[n,o]
 have r:E.card+F.card+B.card<=2097152:=by
  have t:=(Finset.card_le_univ ((E∪F)∪B))
  rw[Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨f,g⟩),
   Finset.card_union_of_disjoint b,d] at t
  exact t
 have c:=surplusG q (E.card+a) B.card j (by omega)
  (k.imp (fun h=> by omega) (fun ⟨he,hh,hb⟩=> ⟨by omega,hb⟩))
 have l:=Nat.mul_le_mul_left a (uCeo q j);have m:2097152-(E.card+a)-B.card=(2097152-E.card-F.card-B.card)+a:=by omega
 rw[m] at c;simp only[e];rw[e] at c;apply lt_of_le_of_lt ?_ c;nlinarith only[l]
end
section
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucK ucZ ucb
open ubx (A)
open ubx (ufs linePow udz)
open uACt ueK
open urL (InBox)
open scoped BigOperators Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
noncomputable def twiceCharge {u₀ u₁:I-> K} {q:ℕ}(f:Model u₀ u₁ q):ℕ:=
 2*(uc1.exceptions f).card+(uld.finiteOnes f).card +
  6*(uc1.forced f).card
abbrev ticketPrice (q:ℕ):ℕ:=0x551555112d714000*q
private def witnessGT (q:ℕ):udo.CapWitness:=
 ⟨true,2562,10968652044,138,60,428025,26450643756,(if q=1 then 37417198648 else 61610169105),0,0⟩
private lemma priced (q:ℕ)(a:q=1\/q=2):
  uhe.allowance 7780 dG WG 674332289 q (seedG q) (ticketPrice q) (witnessGT q)=true:=by
 rcases a with rfl|rfl<;>decide +kernel
lemma uCRz {u₀ u₁:I-> K} {q:ℕ}(v:q=1\/q=2)(f:Model u₀ u₁ q)(height:mixed q f.F<=40*q)(big:578826<= twiceCharge f)(S:Finset K)(P:K-> K[X])(Az:K-> Finset I)(deg: ∀ z∈S,(P z).natDegree<= wY)(ae: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)(ac: ∀ z∈S,A<=(Az z).card)(ab: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)(x: ∀ z∈S,ufs u₀ u₁ (Az z)):
  S.card<=0x5535a97808e60000*q:=by
 classical
 obtain ⟨E,F,B,half,sE,sF,sB,cF,charge⟩:=
  select (uc1.exceptions f) (uld.finiteOnes f)
   (uc1.forced f) big
 have aa (i:I) (hi:i∈E):f.k i=2:=(Finset.mem_filter.mp (sE hi)).2.1
 have av (i:I) (hi:i∈E):exceptional f i:=(Finset.mem_filter.mp (sE hi)).2.2
 have s (i:I) (hi:i∈F):f.k i=1/\exceptional f i:=by
  have p:=sF hi
  change i∈Finset.univ.filter (fun j=> f.k j=1/\exceptional f j) at p
  exact (Finset.mem_filter.mp p).2
 have o (i:I) (hi:i∈B):f.k i=3:=(Finset.mem_filter.mp (sB hi)).2
 have au (i:I) (hi:i∈B):exceptional f i:=uqz f i (o i hi)
 have ef:Disjoint E F:=Finset.disjoint_left.mpr fun i e h=>
  (by decide:(2:ℕ)≠1) ((aa i e).symm.trans (s i h).1)
 have eb:Disjoint E B:=Finset.disjoint_left.mpr fun i e h=>
  (by decide:(2:ℕ)≠3) ((aa i e).symm.trans (o i h))
 have fb:Disjoint F B:=Finset.disjoint_left.mpr fun i e h=>
  (by decide:(1:ℕ)≠3) ((s i e).1.symm.trans (o i h))
 let b:=E∪F
 have t (i:I) (hi:i∈b):exceptional f i:=
  (Finset.mem_union.mp hi).elim (av i) (fun h=> (s i h).2)
 choose tail tdegree tlead tform twitness using fun i:b=> uAjO f i.1 (t i.1 i.2)
 let l (i:I):Polynomial K[X]:=if h:i∈b then tail ⟨i,h⟩ else 1
 have w (i:I) (h:i∈b):l i=tail ⟨i,h⟩:=dite_eq_left h
 have tn (i:I) (hi:i∈b):l i≠0:=by
  rw[w i hi]
  apply leadingCoeff_ne_zero.mp
  rw[tlead ⟨i,hi⟩]
  exact leading_ne f i (t i hi)
 have tb (i:I) (hi:i∈b):InBox (l i) (degreeCap E i) (40*q):=by
  rw[w i hi]
  refine ⟨?_,u1F f i height (t i hi) _ (tform ⟨i,hi⟩)⟩
  by_cases e:i∈E
  .simpa [degreeCap,e,aa i e] using tdegree ⟨i,hi⟩
  .have ff:i∈F:=(Finset.mem_union.mp hi).resolve_left e
   simpa [degreeCap,e,(s i ff).1] using tdegree ⟨i,hi⟩
 have ai:q*dG<= seedG q:=Nat.mul_le_mul_left q (by decide:dG<=231730969) |>.trans_eq (Nat.mul_comm q 231730969)
 have width (i:I) (_:i∈b):mG+(degreeCap E i+1)*tailDepth E i<= dG:=by
  unfold degreeCap tailDepth
  split_ifs<;>decide
 have ag (i:I) (_:i∈b):40*q*tailDepth E i<= seedG q-q*mG:=by
  unfold tailDepth
  rcases v with rfl|rfl<;>split_ifs<;>decide +kernel
 have fee:=dimension BinaryLargeGap.index_card q v E F B ef eb fb half cF charge
 obtain ⟨G,Gn,Gd,Gz,Gspace,Gwt,Gord,Gjet⟩:=
  interpolate BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (ubx.ugF _ _ _) (primary E F B) b l
   (degreeCap E) (tailDepth E) tn tb (by decide:1048575*dG<= WG) ai mG
   (fun i hi=>by unfold primary;rw[if_pos (show i∈E∪F from hi)];omega) width ag fee
 let m:=b∪B
 let r:=m.biUnion fun i=> S.filter fun z=> (leading f i).eval z=0
 let g:=S\r
 have af:r.card<=578826*(40*q):=by
  have site (i:I) (hi:i∈m):exceptional f i:=
   (Finset.mem_union.mp hi).elim (t i) (au i)
  have bound:=uBFo f height m site S
  have c:=(Finset.card_union_le b B).trans (Nat.add_le_add_right (Finset.card_union_le E F) _)
  have d:m.card<=578826:=c.trans (by rcases charge with h | ⟨he,hh,hb⟩<;>omega)
  exact bound.trans (Nat.mul_le_mul_right _ d)
 have back {z:K} (h:z∈g):z∈S:=(Finset.mem_sdiff.mp h).1
 have ad (z:K) (h:z∈g) (i:I) (hi:i∈m):(leading f i).eval z≠0:=by
  intro a
  exact (Finset.mem_sdiff.mp h).2 (Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_filter.mpr ⟨back h,a⟩⟩)
 have y (z:K) (a:z∈S) (i:I):
   i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
  rw[udz]
  exact ab z a i
 have aj:2330*289413<=(∑ i∈b,tailDepth E i)+6990*B.card:=by
  change 2330*289413<=(∑ i∈E∪F,tailDepth E i)+6990*B.card
  rw[Finset.sum_union ef]
  have ee:(∑ i∈E,tailDepth E i)=2330*E.card:=by
   rw[show 2330*E.card=∑ _i∈E,2330 by simp[nsmul_eq_mul,Nat.mul_comm]]
   exact Finset.sum_congr rfl fun i h=> by simp[tailDepth,h]
  have ff:(∑ i∈F,tailDepth E i)=1165*F.card:=by
   rw[show 1165*F.card=∑ _i∈F,1165 by simp[nsmul_eq_mul,Nat.mul_comm]]
   apply Finset.sum_congr rfl
   intro i hi
   have n:i∉E:=fun h=> Finset.disjoint_left.mp ef h hi
   simp[tailDepth,n]
  rw[ee,ff]
  clear*-charge cF
  rcases charge with h | ⟨he,hh,hb⟩<;>omega
 have an (z:K) (a:z∈g):BCHKSSubstitutionVanish.triEval G z (P z)=0:=by
  have ao:B⊆Az z:=by
   intro i hi
   apply (y z (back a) i).mpr
   rw[udz]
   exact ura f i (o i hi) z (ad z a i (Finset.mem_union_right _ hi))
    (P z) (ae z (back a))
  have ar (i:I) (hi:i∈b) (no:i∉Az z):
    ((l i).map (evalRingHom z)).eval ((P z).eval (BinaryIRSProfile.domain i)-(linePow u₀ u₁ q i).eval z)=0:=by
   rw[w i hi,udz]
   rcases (twitness ⟨i,hi⟩ z (ad z a i (Finset.mem_union_left _ hi))).2 (P z) (ae z (back a)) with matchFit|x
   .exact False.elim (no ((y z (back a) i).mpr (by rw[udz];exact matchFit)))
   .exact x
  have aq:WG< mG*(Az z).card+(∑ i∈b,tailDepth E i)+6990*B.card:=by
   have n:A<=(Az z).card:=ac z (back a)
   rw[add_assoc]
   exact (by decide:WG< mG*A+2330*289413).trans_le
    (Nat.add_le_add (Nat.mul_le_mul_left mG n) aj)
  exact capture BinaryIRSProfile.domain (linePow u₀ u₁ q) G z (P z)
   mG 6990 WG (Az z) b B ao l (tailDepth E)
   (fun i hi=> (y z (back a) i).mp hi) Gord Gjet ar (Gspace z (P z) (deg z (back a))) aq
 have al (z:K) (a:z∈g):
   (ucT.Weighted.ubm G wY:ℤ)-
    (∑ i∈Az z,(ucV.lineOrd G (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ))+
    2*(7780:ℤ)*((Az z).card-1476660)<=674332289:=by
  have am (i:I) (_:i∈Az z):(15560:ℤ)<=(ucV.lineOrd G (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ):=by
   have h1:mG<= primary E F B i:=by unfold primary;omega
   have h2:=(ucV.ordGE_iff Gn (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) (primary E F B i)).mp (Gord i)
   exact_mod_cast h1.trans h2
  have ap:(Az z).card*(15560:ℤ)<=∑ i∈Az z,(ucV.lineOrd G (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ):=by
   calc
    (Az z).card*(15560:ℤ)=∑ _i∈Az z,(15560:ℤ):=by simp
    _<=_:=Finset.sum_le_sum am
  have aw:(ucT.Weighted.ubm G wY:ℤ)<=(23651161889:ℤ):=by exact_mod_cast Gwt
  linarith only[ap,aw]
 have ak:S⊆g∪r:=by
  intro z a
  by_cases hb:z∈r
  .exact Finset.mem_union_right _ hb
  .exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨a,hb⟩)
 have pay:=uAQR.uBCG u₀ u₁ 7780 dG (seedG q) WG 674332289 q
  (ticketPrice q) (witnessGT q) v (priced q v) G Gn Gwt Gd Gz g P Az
  (fun z a=> deg z (back a)) an (fun z a=> ac z (back a))
  (fun z a=> ab z (back a)) (fun z a=> x z (back a)) al
 have ah:g.card<= ticketPrice q:=by exact_mod_cast pay
 have bound:=(Finset.card_le_card ak).trans
  ((Finset.card_union_le _ _).trans (Nat.add_le_add ah af))
 unfold ticketPrice at bound
 omega
lemma uCR0 {u₀ u₁:I-> K} {q:ℕ}(g:q=1\/q=2)(f:Model u₀ u₁ q)(height:mixed q f.F<=40*q)(S:Finset K)(P:K-> K[X])(Az:K-> Finset I)(deg: ∀ z∈S,(P z).natDegree<= wY)(e: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)(c: ∀ z∈S,A<=(Az z).card)(a: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)(d: ∀ z∈S,ufs u₀ u₁ (Az z)):
  S.card<=0x5535a97808e60000*q\/twiceCharge f<=578825:=by by_cases b:578826<= twiceCharge f;{exact Or.inl (uCRz g f height b S P Az deg e c a d)};{exact Or.inr (by omega)}

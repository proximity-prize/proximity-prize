import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import ProximityPrize.SubmissionBinaryLower.FactorAssemblyS36410
import ProximityPrize.SubmissionBinaryLower.GroupOfZeroMiddleHybridProfile6407
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uAnl
open scoped BigOperators
set_option maxHeartbeats 1200000
private theorem affine_sum (n:ℕ) (A B C D:ℤ):
  6*(∑ j∈Finset.range n,(A-B*j)*(C-D*j))=
   6*n*A*C-3*n*(n-1)*(A*D+B*C)+n*(n-1)*(2*n-1)*B*D:=by
 induction n with
 | zero=> simp
 | succ n ih=>
  rw[Finset.sum_range_succ,mul_add,ih]
  push_cast
  ring
theorem sum6 (n A B C D:ℕ) (hB: ∀ j< n,B*j<= A) (hD: ∀ j< n,D*j<= C):
  6*((∑ j∈Finset.range n,(A-B*j)*(C-D*j):ℕ):ℤ)=
   6*n*A*C-3*n*(n-1)*(A*D+B*C)+n*(n-1)*(2*n-1)*B*D:=by
 have eq:((∑ j∈Finset.range n,(A-B*j)*(C-D*j):ℕ):ℤ)=
   ∑ j∈Finset.range n,((A:ℤ)-B*j)*((C:ℤ)-D*j):=by
  rw[Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have jn:=Finset.mem_range.mp hj
  rw[Nat.cast_mul,Nat.cast_sub (hB j jn),Nat.cast_sub (hD j jn),Nat.cast_mul,Nat.cast_mul]
 rw[eq,affine_sum]
end ProximityPrize.SubmissionBinaryLower.uAnl
namespace ProximityPrize.SubmissionBinaryLower.ujq
section
open uwO uACt
open uAnl (sum6)
open scoped BigOperators
set_option maxRecDepth 6200
set_option maxHeartbeats 2000000
abbrev mG:ℕ:=15790
abbrev sG:ℕ:=2362
abbrev dG:ℕ:=22881
abbrev WG:ℕ:=23993126689
abbrev seedG (q:ℕ):ℕ:=241191350*q
def ordinaryG (q k:ℕ):ℕ:=
 ∑ j∈Finset.range k,(k-j)*(seedG q+1-q*j)
def colsG (q:ℕ):ℕ:=
 ∑ j∈Finset.range (dG+1),(WG+1-1048575*j)*(seedG q+1-q*j)
def tailFeeG (q:ℕ):ℕ:=
 2790703*(2*(seedG q-q*mG+1))+6605594001*(40*q)
theorem select {I:Type*} [DecidableEq I] (E₀ F₀ B₀:Finset I)
  (big:571890<=2*E₀.card+F₀.card+6*B₀.card):
  ∃ (E F B:Finset I) (half:ℕ),E⊆E₀/\F⊆F₀/\B⊆B₀ /\
   F.card=2*half /\
   ((E.card+half+3*B.card=285945)\/(E.card=0/\half=0/\B.card=95315)):=by
 by_cases hB:95315<=B₀.card
 .obtain ⟨B,bs,bc⟩:=Finset.exists_subset_card_eq hB
  exact ⟨∅, ∅,B,0,Finset.empty_subset _,Finset.empty_subset _,bs,rfl,Or.inr ⟨rfl,rfl,bc⟩⟩
 .let b:=B₀.card
  let e:=min E₀.card (285945-3*b)
  let h:=285945-3*b-e
  have f:2*h<= F₀.card:=by
   unfold h e b
   omega
  obtain ⟨E,es,ec⟩:=Finset.exists_subset_card_eq (min_le_left E₀.card (285945-3*b))
  obtain ⟨F,fs,fc⟩:=Finset.exists_subset_card_eq f
  refine ⟨E,F,B₀,h,es,fs,subset_rfl,fc,Or.inl ?_⟩
  rw[ec]
  unfold h e b
  omega
def tailDepth {I:Type*} [DecidableEq I] (E:Finset I) (i:I):ℕ:=
 if i∈E then 2362 else 1181
def degreeCap {I:Type*} [DecidableEq I] (E:Finset I) (i:I):ℕ:=
 if i∈E then 2 else 4
def primary {I:Type*} [DecidableEq I] (E F B:Finset I) (i:I):ℕ:=
 mG+(if i∈E∪F then tailDepth E i else 0)+(if i∈B then 7086 else 0)
private theorem full_sum:(∑ l:Fin 2362,(2362-l.val))=2790703:=by decide +kernel
private theorem half_sum:(∑ l:Fin 1181,(1181-l.val))=697971:=by decide +kernel
private theorem ord_exact (q k:ℕ) (hq:q=1\/q=2) (hk:k<=40000) (val:ℤ)
  (hval:6*val=6*(k:ℤ)*(k:ℤ)*((seedG q+1:ℕ):ℤ) -
    3*(k:ℤ)*((k:ℤ)-1)*((k:ℤ)*(q:ℤ)+((seedG q+1:ℕ):ℤ)) +
    (k:ℤ)*((k:ℤ)-1)*(2*(k:ℤ)-1)*(q:ℤ)):
  (ordinaryG q k:ℤ)=val:=by
 have fit (j:ℕ) (h:j< k):q*j<= seedG q+1:=by
  unfold seedG;rcases hq with rfl|rfl<;>omega
 have a:=sum6 k k 1 (seedG q+1) q (by intro j hj;simpa using hj.le) fit
 simp only[one_mul] at a
 change 6*(ordinaryG q k:ℤ)=_ at a
 have h6:6*(ordinaryG q k:ℤ)=6*val:=by
  rw[a,hval]
  ring
 omega
private theorem cols_exact (q:ℕ) (hq:q=1\/q=2):
  (colsG q:ℤ)=66208107824645718825840*(q:ℤ)-274513166538005*(q-1):=by
 have w (j:ℕ) (h:j< dG+1):1048575*j<= WG+1:=by unfold dG WG at *;omega
 have fit (j:ℕ) (h:j< dG+1):q*j<= seedG q+1:=by unfold dG seedG at *;rcases hq with rfl|rfl<;>omega
 have a:=sum6 (dG+1) (WG+1) 1048575 (seedG q+1) q w fit
 change 6*(colsG q:ℤ)=_ at a
 generalize (colsG q:ℤ)=v at a ⊢
 rcases hq with rfl|rfl<;>norm_num[dG,WG,seedG] at a ⊢<;>omega
private theorem base_order (q:ℕ) (hq:q=1\/q=2):
  (ordinaryG q mG:ℤ)=30068656325725160*(q:ℤ)-124669945*(q-1):=
 ord_exact q mG hq (by decide) _ (by rcases hq with rfl|rfl<;>norm_num[mG,seedG])
private theorem uCXT (q:ℕ) (hq:q=1\/q=2):
  (ordinaryG q 16971:ℤ)=34734576283654066*(q:ℤ)-144015906*(q-1):=
 ord_exact q 16971 hq (by decide) _ (by rcases hq with rfl|rfl<;>norm_num[seedG])
private theorem exc_order (q:ℕ) (hq:q=1\/q=2):
  (ordinaryG q (mG+sG):ℤ)=39736876861006152*(q:ℤ)-164756628*(q-1):=
 ord_exact q (mG+sG) hq (by decide) _ (by rcases hq with rfl|rfl<;>norm_num[mG,sG,seedG])
private theorem uCEb (q:ℕ) (hq:q=1\/q=2):
  (ordinaryG q (mG+3*sG):ℤ)=63109852420391476*(q:ℤ)-261667126*(q-1):=
 ord_exact q (mG+3*sG) hq (by decide) _ (by rcases hq with rfl|rfl<;>norm_num[mG,sG,seedG])
private theorem uCHQ:
 (∑ l:Fin 2362,(2362-l.val)*(dG-mG-(2+1)*(2362-l.val)+1))=6605594001:=by decide +kernel
private theorem uCNQ:
 (∑ l:Fin 1181,(1181-l.val)*(dG-mG-(4+1)*(1181-l.val)+1))=2201167877:=by decide +kernel
private theorem uCdL (q:ℕ):
  tailCost (seedG q-q*mG) (dG-mG) (40*q) 2 2362=tailFeeG q:=by
 unfold tailCost tailFeeG
 rw[full_sum,uCHQ]
theorem uCeo (q:ℕ) (hq:q=1\/q=2):
  2*(ordinaryG q 16971+tailCost (seedG q-q*mG) (dG-mG) (40*q) 4 1181) <=
   ordinaryG q (mG+sG)+tailFeeG q+ordinaryG q mG:=by
 have base:=base_order q hq
 have exception:=exc_order q hq
 have mid:=uCXT q hq
 apply (Int.ofNat_le).mp
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
 rw[base,exception,mid]
 unfold tailCost
 rw[half_sum,uCNQ]
 rcases hq with rfl|rfl<;>norm_num[seedG,mG,dG,tailFeeG]
theorem surplusG (q e b:ℕ) (hq:q=1\/q=2) (both:e+b<=2097152)
  (charge:e+3*b=285945\/(e=0/\b=95315)):
  (2097152-e-b)*ordinaryG q mG+e*(ordinaryG q (mG+sG)+tailFeeG q)+b*ordinaryG q (mG+3*sG)<colsG q:=by
 apply Int.ofNat_lt.mp
 have hsub:((2097152-e-b:ℕ):ℤ)=(2097152:ℤ)-(e:ℤ)-(b:ℤ):=by omega
 have hb0:(0:ℤ)<=(b:ℤ):=by positivity
 have he0:(0:ℤ)<=(e:ℤ):=by positivity
 simp only[Nat.cast_add,Nat.cast_mul]
 rw[hsub,base_order q hq,exc_order q hq,uCEb q hq,cols_exact q hq]
 unfold tailFeeG
 rcases charge with hch | ⟨rfl,rfl⟩
 .have hchZ:(e:ℤ)+3*(b:ℤ)=285945:=by exact_mod_cast hch
  rcases hq with rfl|rfl<;>norm_num[seedG,mG,dG]<;>linarith only[hchZ,hb0,he0]
 .rcases hq with rfl|rfl<;>norm_num[seedG,mG,dG]
theorem uDct (q:ℕ):
  Fintype.card (utQ.Columns 1048575 q WG (seedG q) dG)=colsG q:=by
 rw[utQ.uAr7,colsG]
 apply Finset.sum_congr rfl
 intro j hj
 have jcap:j<=22881:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
 have a:1048575*j<= WG:=by change 1048575*j<=23993126689;omega
 have b:q*j<= seedG q:=by
  unfold seedG
  rw[Nat.mul_comm 241191350 q]
  exact Nat.mul_le_mul_left q (by omega)
 rw[show WG-1048575*j+1=WG+1-1048575*j by omega,
  show seedG q-q*j+1=seedG q+1-q*j by omega]
private theorem uC95 {I:Type*} [DecidableEq I] [Fintype I] (domain:Fintype.card I=2097152)
  (q:ℕ) (E F B:Finset I) (ef:Disjoint E F) (eb:Disjoint E B) (fb:Disjoint F B):
  Fintype.card (OrdRows (primary E F B) q (seedG q))=
   (2097152-E.card-F.card-B.card)*ordinaryG q mG+E.card*ordinaryG q (mG+sG)+
    F.card*ordinaryG q 16971+B.card*ordinaryG q (mG+3*sG):=by
 have te:Disjoint (E∪F) B:=Finset.disjoint_union_left.mpr ⟨eb,fb⟩
 rw[uBAR]
 have row (i:I):
   (∑ j∈Finset.range (primary E F B i),(primary E F B i-j)*(seedG q-q*j+1)) =
    ordinaryG q (primary E F B i):=by
  unfold ordinaryG
  apply Finset.sum_congr rfl
  intro j hj
  have jr:=Finset.mem_range.mp hj
  have b:q*j<= seedG q:=by
   unfold seedG
   rw[Nat.mul_comm 241191350 q]
   apply Nat.mul_le_mul_left
   unfold primary tailDepth mG at jr
   split_ifs at jr<;>omega
  rw[show seedG q-q*j+1=seedG q+1-q*j by omega]
 simp only[row]
 let R:=(Finset.univ:Finset I) \ ((E∪F)∪B)
 have part:(Finset.univ:Finset I)=R∪((E∪F)∪B):=by simp[R,Finset.sdiff_union_of_subset]
 have split:Disjoint R ((E∪F)∪B):=Finset.sdiff_disjoint
 have rc:R.card=2097152-E.card-F.card-B.card:=by
  unfold R
  rw[Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,domain,
   Finset.card_union_of_disjoint te,Finset.card_union_of_disjoint ef,Nat.sub_sub,Nat.sub_sub]
  omega
 rw[part,Finset.sum_union split,Finset.sum_union te,Finset.sum_union ef]
 have ar:(∑ i∈R,ordinaryG q (primary E F B i))=R.card*ordinaryG q mG:=by
  rw[show R.card*ordinaryG q mG=∑ _i∈R,ordinaryG q mG by simp[nsmul_eq_mul]]
  apply Finset.sum_congr rfl
  intro i hi
  have n:=(Finset.mem_sdiff.mp hi).2
  have ab:i∉B:=fun h=> n (Finset.mem_union_right _ h)
  have atail:i∉E∪F:=fun h=> n (Finset.mem_union_left _ h)
  simp[primary,atail,ab]
 have ae:(∑ i∈E,ordinaryG q (primary E F B i))=E.card*ordinaryG q (mG+sG):=by
  rw[show E.card*ordinaryG q (mG+sG)=∑ _i∈E,ordinaryG q (mG+sG) by simp[nsmul_eq_mul]]
  apply Finset.sum_congr rfl
  intro i hi
  have nb:i∉B:=fun hb=> Finset.disjoint_left.mp eb hi hb
  simp[primary,tailDepth,hi,nb,sG]
 have af:(∑ i∈F,ordinaryG q (primary E F B i))=F.card*ordinaryG q 16971:=by
  rw[show F.card*ordinaryG q 16971=∑ _i∈F,ordinaryG q 16971 by simp[nsmul_eq_mul]]
  apply Finset.sum_congr rfl
  intro i hi
  have ne:i∉E:=fun he=> Finset.disjoint_left.mp ef he hi
  have nb:i∉B:=fun hb=> Finset.disjoint_left.mp fb hi hb
  simp[primary,tailDepth,ne,hi,nb,mG]
 have ab:(∑ i∈B,ordinaryG q (primary E F B i))=B.card*ordinaryG q (mG+3*sG):=by
  rw[show B.card*ordinaryG q (mG+3*sG)=∑ _i∈B,ordinaryG q (mG+3*sG) by simp[nsmul_eq_mul]]
  apply Finset.sum_congr rfl
  intro i hi
  have n:i∉E∪F:=fun he=> Finset.disjoint_left.mp te he hi
  simp[primary,hi,n,sG]
 rw[ar,ae,af,ab,rc]
 ring
theorem dimension {I:Type*} [DecidableEq I] [Fintype I] (domain:Fintype.card I=2097152)
  (q:ℕ) (hq:q=1\/q=2) (E F B:Finset I)
  (ef:Disjoint E F) (eb:Disjoint E B) (fb:Disjoint F B)
  (half:ℕ) (halves:F.card=2*half)
  (charge:(E.card+half+3*B.card=285945)\/(E.card=0/\half=0/\B.card=95315)):
  Fintype.card (OrdRows (primary E F B) q (seedG q))+
   (∑ i∈E∪F,tailCost (seedG q-q*mG) (dG-mG) (40*q) (degreeCap E i) (tailDepth E i)) <
    Fintype.card (utQ.Columns 1048575 q WG (seedG q) dG):=by
 rw[uDct,uC95 domain q E F B ef eb fb,Finset.sum_union ef]
 have ae:(∑ i∈E,tailCost (seedG q-q*mG) (dG-mG) (40*q) (degreeCap E i) (tailDepth E i))=
   E.card*tailFeeG q:=by
  rw[show E.card*tailFeeG q=∑ _i∈E,tailFeeG q by simp[nsmul_eq_mul]]
  apply Finset.sum_congr rfl
  intro i hi
  simpa [degreeCap,tailDepth,hi] using uCdL q
 have af:(∑ i∈F,tailCost (seedG q-q*mG) (dG-mG) (40*q) (degreeCap E i) (tailDepth E i))=
   F.card*tailCost (seedG q-q*mG) (dG-mG) (40*q) 4 1181:=by
  rw[show F.card*tailCost (seedG q-q*mG) (dG-mG) (40*q) 4 1181=
   ∑ _i∈F,tailCost (seedG q-q*mG) (dG-mG) (40*q) 4 1181 by simp[nsmul_eq_mul]]
  apply Finset.sum_congr rfl
  intro i hi
  have ne:i∉E:=fun he=> Finset.disjoint_left.mp ef he hi
  simp[degreeCap,tailDepth,ne]
 rw[ae,af]
 have full:E.card+F.card+B.card<=2097152:=by
  have t:=(Finset.card_le_univ ((E∪F)∪B))
  rw[Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨eb,fb⟩),
   Finset.card_union_of_disjoint ef,domain] at t
  exact t
 have orig:=surplusG q (E.card+half) B.card hq (by omega)
  (charge.imp (fun h=> by omega) (fun ⟨he,hh,hb⟩=> ⟨by omega,hb⟩))
 have paired:=Nat.mul_le_mul_left half (uCeo q hq)
 have rest:2097152-(E.card+half)-B.card=(2097152-E.card-F.card-B.card)+half:=by omega
 rw[rest] at orig
 simp only[halves]
 rw[halves] at orig
 apply lt_of_le_of_lt ?_ orig
 nlinarith only[paired]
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
noncomputable def twiceCharge {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 2*(uc1.exceptions f).card+(uld.finiteOnes f).card +
  6*(uc1.forced f).card
abbrev ticketPrice (q:ℕ):ℕ:=6130900000000000000*q
private def witnessGT (q:ℕ):udo.CapWitness:=
 ⟨true,2461,10968224798,140,62,428103,25298680387,(if q=1 then 36264808033 else 59881370212),0,0⟩
private theorem priced (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 7895 dG WG 675402089 q (seedG q) (ticketPrice q) (witnessGT q)=true:=by
 rcases hq with rfl|rfl<;>decide +kernel
theorem uCRz {u₀ u₁:I-> K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (height:mixed q f.F<=40*q) (big:571890<= twiceCharge f)
  (S:Finset K) (P:K-> K[X]) (Az:K-> Finset I)
  (deg: ∀ z∈S,(P z).natDegree<= wY)
  (van: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)
  (many: ∀ z∈S,A<=(Az z).card)
  (agree: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (bad: ∀ z∈S,ufs u₀ u₁ (Az z)):
  S.card<=6140000000000000000*q:=by
 classical
 obtain ⟨E,F,B,half,sE,sF,sB,cF,charge⟩:=
  select (uc1.exceptions f) (uld.finiteOnes f)
   (uc1.forced f) big
 have two (i:I) (hi:i∈E):f.k i=2:=(Finset.mem_filter.mp (sE hi)).2.1
 have eex (i:I) (hi:i∈E):exceptional f i:=(Finset.mem_filter.mp (sE hi)).2.2
 have one (i:I) (hi:i∈F):f.k i=1/\exceptional f i:=by
  have p:=sF hi
  change i∈Finset.univ.filter (fun j=> f.k j=1/\exceptional f j) at p
  exact (Finset.mem_filter.mp p).2
 have three (i:I) (hi:i∈B):f.k i=3:=(Finset.mem_filter.mp (sB hi)).2
 have bex (i:I) (hi:i∈B):exceptional f i:=uqz f i (three i hi)
 have ef:Disjoint E F:=Finset.disjoint_left.mpr fun i e h=>
  (by decide:(2:ℕ)≠1) ((two i e).symm.trans (one i h).1)
 have eb:Disjoint E B:=Finset.disjoint_left.mpr fun i e h=>
  (by decide:(2:ℕ)≠3) ((two i e).symm.trans (three i h))
 have fb:Disjoint F B:=Finset.disjoint_left.mpr fun i e h=>
  (by decide:(1:ℕ)≠3) ((one i e).1.symm.trans (three i h))
 let tails:=E∪F
 have tex (i:I) (hi:i∈tails):exceptional f i:=
  (Finset.mem_union.mp hi).elim (eex i) (fun h=> (one i h).2)
 choose tail tdegree tlead tform twitness using fun i:tails=> uAjO f i.1 (tex i.1 i.2)
 let Tfun (i:I):Polynomial K[X]:=if h:i∈tails then tail ⟨i,h⟩ else 1
 have lookup (i:I) (h:i∈tails):Tfun i=tail ⟨i,h⟩:=dite_eq_left h
 have tn (i:I) (hi:i∈tails):Tfun i≠0:=by
  rw[lookup i hi]
  apply leadingCoeff_ne_zero.mp
  rw[tlead ⟨i,hi⟩]
  exact leading_ne f i (tex i hi)
 have tb (i:I) (hi:i∈tails):InBox (Tfun i) (degreeCap E i) (40*q):=by
  rw[lookup i hi]
  refine ⟨?_,u1F f i height (tex i hi) _ (tform ⟨i,hi⟩)⟩
  by_cases e:i∈E
  .simpa [degreeCap,e,two i e] using tdegree ⟨i,hi⟩
  .have ff:i∈F:=(Finset.mem_union.mp hi).resolve_left e
   simpa [degreeCap,e,(one i ff).1] using tdegree ⟨i,hi⟩
 have seedRoom:q*dG<= seedG q:=Nat.mul_le_mul_left q (by decide:dG<=241191350) |>.trans_eq (Nat.mul_comm q 241191350)
 have width (i:I) (_:i∈tails):mG+(degreeCap E i+1)*tailDepth E i<= dG:=by
  unfold degreeCap tailDepth
  split_ifs<;>decide
 have heightRoom (i:I) (_:i∈tails):40*q*tailDepth E i<= seedG q-q*mG:=by
  unfold tailDepth
  rcases hq with rfl|rfl<;>split_ifs<;>decide +kernel
 have fee:=dimension BinaryLargeGap.index_card q hq E F B ef eb fb half cF charge
 obtain ⟨G,Gn,Gd,Gz,Gspace,Gwt,Gord,Gjet⟩:=
  interpolate BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (ubx.ugF _ _ _) (primary E F B) tails Tfun
   (degreeCap E) (tailDepth E) tn tb (by decide:1048575*dG<= WG) seedRoom mG
   (fun i hi=>by unfold primary;rw[if_pos (show i∈E∪F from hi)];omega) width heightRoom fee
 let sites:=tails∪B
 let Sbad:=sites.biUnion fun i=> S.filter fun z=> (leading f i).eval z=0
 let good:=S\Sbad
 have Sbad_count:Sbad.card<=571890*(40*q):=by
  have site (i:I) (hi:i∈sites):exceptional f i:=
   (Finset.mem_union.mp hi).elim (tex i) (bex i)
  have bound:=uBFo f height sites site S
  have c:=(Finset.card_union_le tails B).trans (Nat.add_le_add_right (Finset.card_union_le E F) _)
  have d:sites.card<=571890:=c.trans (by rcases charge with h | ⟨he,hh,hb⟩<;>omega)
  exact bound.trans (Nat.mul_le_mul_right _ d)
 have back {z:K} (h:z∈good):z∈S:=(Finset.mem_sdiff.mp h).1
 have safe (z:K) (h:z∈good) (i:I) (hi:i∈sites):(leading f i).eval z≠0:=by
  intro hz
  exact (Finset.mem_sdiff.mp h).2 (Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_filter.mpr ⟨back h,hz⟩⟩)
 have fit (z:K) (hz:z∈S) (i:I):
   i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
  rw[udz]
  exact agree z hz i
 have tailLoad:2362*285945<=(∑ i∈tails,tailDepth E i)+7086*B.card:=by
  change 2362*285945<=(∑ i∈E∪F,tailDepth E i)+7086*B.card
  rw[Finset.sum_union ef]
  have ee:(∑ i∈E,tailDepth E i)=2362*E.card:=by
   rw[show 2362*E.card=∑ _i∈E,2362 by simp[nsmul_eq_mul,Nat.mul_comm]]
   exact Finset.sum_congr rfl fun i h=> by simp[tailDepth,h]
  have ff:(∑ i∈F,tailDepth E i)=1181*F.card:=by
   rw[show 1181*F.card=∑ _i∈F,1181 by simp[nsmul_eq_mul,Nat.mul_comm]]
   apply Finset.sum_congr rfl
   intro i hi
   have n:i∉E:=fun h=> Finset.disjoint_left.mp ef h hi
   simp[tailDepth,n]
  rw[ee,ff]
  clear * - charge cF
  rcases charge with h | ⟨he,hh,hb⟩<;>omega
 have roots (z:K) (hz:z∈good):BCHKSSubstitutionVanish.triEval G z (P z)=0:=by
  have bfit:B⊆Az z:=by
   intro i hi
   apply (fit z (back hz) i).mpr
   rw[udz]
   exact ura f i (three i hi) z (safe z hz i (Finset.mem_union_right _ hi))
    (P z) (van z (back hz))
  have miss (i:I) (hi:i∈tails) (no:i∉Az z):
    ((Tfun i).map (evalRingHom z)).eval ((P z).eval (BinaryIRSProfile.domain i)-(linePow u₀ u₁ q i).eval z)=0:=by
   rw[lookup i hi,udz]
   rcases (twitness ⟨i,hi⟩ z (safe z hz i (Finset.mem_union_left _ hi))).2 (P z) (van z (back hz)) with matchFit|bad
   .exact False.elim (no ((fit z (back hz) i).mpr (by rw[udz];exact matchFit)))
   .exact bad
  have load:WG< mG*(Az z).card+(∑ i∈tails,tailDepth E i)+7086*B.card:=by
   have n:A<=(Az z).card:=many z (back hz)
   rw[add_assoc]
   exact (by decide:WG< mG*A+2362*285945).trans_le
    (Nat.add_le_add (Nat.mul_le_mul_left mG n) tailLoad)
  exact capture BinaryIRSProfile.domain (linePow u₀ u₁ q) G z (P z)
   mG 7086 WG (Az z) tails B bfit Tfun (tailDepth E)
   (fun i hi=> (fit z (back hz) i).mp hi) Gord Gjet miss (Gspace z (P z) (deg z (back hz))) load
 have deficit (z:K) (hz:z∈good):
   (ucT.Weighted.ubm G wY:ℤ)-
    (∑ i∈Az z,(ucV.lineOrd G (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ))+
    2*(7895:ℤ)*((Az z).card-1476740)<=675402089:=by
  have lo_each (i:I) (_:i∈Az z):(15790:ℤ)<=(ucV.lineOrd G (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ):=by
   have h1:mG<= primary E F B i:=by unfold primary;omega
   have h2:=(ucV.ordGE_iff Gn (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) (primary E F B i)).mp (Gord i)
   exact_mod_cast h1.trans h2
  have hsum:(Az z).card*(15790:ℤ)<=∑ i∈Az z,(ucV.lineOrd G (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ):=by
   calc
    (Az z).card*(15790:ℤ)=∑ _i∈Az z,(15790:ℤ):=by simp
    _<=_:=Finset.sum_le_sum lo_each
  have hwt:(ucT.Weighted.ubm G wY:ℤ)<=(23993126689:ℤ):=by exact_mod_cast Gwt
  linarith only[hsum,hwt]
 have covered:S⊆good∪Sbad:=by
  intro z hz
  by_cases hb:z∈Sbad
  .exact Finset.mem_union_right _ hb
  .exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz,hb⟩)
 have pay:=uAQR.uBCG u₀ u₁ 7895 dG (seedG q) WG 675402089 q
  (ticketPrice q) (witnessGT q) hq (priced q hq) G Gn Gwt Gd Gz good P Az
  (fun z hz=> deg z (back hz)) roots (fun z hz=> many z (back hz))
  (fun z hz=> agree z (back hz)) (fun z hz=> bad z (back hz)) deficit
 have goodBound:good.card<= ticketPrice q:=by exact_mod_cast pay
 have bound:=(Finset.card_le_card covered).trans
  ((Finset.card_union_le _ _).trans (Nat.add_le_add goodBound Sbad_count))
 unfold ticketPrice at bound
 omega
theorem uCR0 {u₀ u₁:I-> K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (height:mixed q f.F<=40*q)
  (S:Finset K) (P:K-> K[X]) (Az:K-> Finset I)
  (deg: ∀ z∈S,(P z).natDegree<= wY)
  (van: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)
  (many: ∀ z∈S,A<=(Az z).card)
  (agree: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (bad: ∀ z∈S,ufs u₀ u₁ (Az z)):
  S.card<=6140000000000000000*q\/twiceCharge f<=571889:=by
 by_cases large:571890<= twiceCharge f
 .exact Or.inl (uCRz hq f height large S P Az deg van many agree bad)
 .exact Or.inr (by omega)

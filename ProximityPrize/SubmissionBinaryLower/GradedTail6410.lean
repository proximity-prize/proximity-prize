import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import ProximityPrize.SubmissionBinaryLower.FactorAssemblyS36410
import ProximityPrize.SubmissionBinaryLower.CrossEF71
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.uAnl
open scoped BigOperators
set_option maxHeartbeats 1200000
private theorem qKs (n:ℕ) (A B C D:ℤ):
  6*(∑ j∈Finset.range n,(A-B*j)*(C-D*j))=
   6*n*A*C-3*n*(n-1)*(A*D+B*C)+n*(n-1)*(2*n-1)*B*D:=by
 induction n with
 | zero=>simp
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
 rw[eq,qKs]
end ProximityPrize.SubmissionBinaryLower.uAnl
namespace ProximityPrize.SubmissionBinaryLower.ujq
section
open uwO uACt
open uAnl (sum6)
open scoped BigOperators
set_option maxRecDepth 6200
set_option maxHeartbeats 2000000
abbrev mG:ℕ:=15672
abbrev sG:ℕ:=2342
abbrev dG:ℕ:=22703
abbrev WG:ℕ:=23806347407
abbrev wma (q:ℕ):ℕ:=236266584*q
def wfN (q k:ℕ):ℕ:=
 ∑ j∈Finset.range k,(k-j)*(wma q+1-q*j)
def qOy (q:ℕ):ℕ:=
 ∑ j∈Finset.range (dG+1),(WG+1-1048575*j)*(wma q+1-q*j)
def zaE (q:ℕ):ℕ:=
 2743653*(2*(wma q-q*mG+1))+6439353591*(40*q)
theorem select {I:Type*} [DecidableEq I] (E₀ F₀ B₀:Finset I)
  (big:565008<=2*E₀.card+F₀.card+6*B₀.card):
  ∃ (E F B:Finset I) (half:ℕ),E⊆E₀/\F⊆F₀/\B⊆B₀/\
   F.card=2*half/\
   ((E.card+half+3*B.card=282504)\/(E.card=0/\half=0/\B.card=94168)):=by
 by_cases hB:94168<=B₀.card
 ·obtain ⟨B,bs,bc⟩:=Finset.exists_subset_card_eq hB
  exact ⟨∅,∅,B,0,Finset.empty_subset _,Finset.empty_subset _,bs,rfl,Or.inr ⟨rfl,rfl,bc⟩⟩
 ·let b:=B₀.card
  let e:=min E₀.card (282504-3*b)
  let h:=282504-3*b-e
  have f:2*h<= F₀.card:=by
   unfold h e b
   omega
  obtain ⟨E,es,ec⟩:=Finset.exists_subset_card_eq (min_le_left E₀.card (282504-3*b))
  obtain ⟨F,fs,fc⟩:=Finset.exists_subset_card_eq f
  refine ⟨E,F,B₀,h,es,fs,subset_rfl,fc,Or.inl ?_⟩
  rw[ec]
  unfold h e b
  omega
def wfM {I:Type*} [DecidableEq I] (E:Finset I) (i:I):ℕ:=
 if i∈E then 2342 else 1171
def wkQ {I:Type*} [DecidableEq I] (E:Finset I) (i:I):ℕ:=
 if i∈E then 2 else 4
def primary {I:Type*} [DecidableEq I] (E F B:Finset I) (i:I):ℕ:=
 mG+(if i∈E∪F then wfM E i else 0)+(if i∈B then 7026 else 0)
private theorem xvm:(∑ l:Fin 2342,(2342-l.val))=2743653:=by decide +kernel
private theorem xIx:(∑ l:Fin 1171,(1171-l.val))=686206:=by decide +kernel
private theorem zwF (q k:ℕ) (hq:q=1\/q=2) (hk:k<=40000) (val:ℤ)
  (hval:6*val=6*(k:ℤ)*(k:ℤ)*((wma q+1:ℕ):ℤ) -
    3*(k:ℤ)*((k:ℤ)-1)*((k:ℤ)*(q:ℤ)+((wma q+1:ℕ):ℤ)) +
    (k:ℤ)*((k:ℤ)-1)*(2*(k:ℤ)-1)*(q:ℤ)):
  (wfN q k:ℤ)=val:=by
 have fit (j:ℕ) (h:j< k):q*j<= wma q+1:=by
  unfold wma;rcases hq with rfl|rfl<;>omega
 have a:=sum6 k k 1 (wma q+1) q (by intro j hj;simpa using hj.le) fit
 simp only[one_mul] at a
 change 6*(wfN q k:ℤ)=_ at a
 have h6:6*(wfN q k:ℤ)=6*val:=by
  rw[a,hval]
  ring
 omega
private theorem qN4 (q:ℕ) (hq:q=1\/q=2):
  (qOy q:ℤ)=0xd85562dbd4f012a7020*(q:ℤ)-0xf5cbda53f328*(q-1):=by
 have w (j:ℕ) (h:j< dG+1):1048575*j<= WG+1:=by unfold dG WG at *;omega
 have fit (j:ℕ) (h:j< dG+1):q*j<= wma q+1:=by unfold dG wma at *;rcases hq with rfl|rfl<;>omega
 have a:=sum6 (dG+1) (WG+1) 1048575 (wma q+1) q w fit
 change 6*(qOy q:ℤ)=_ at a
 generalize (qOy q:ℤ)=v at a ⊢
 rcases hq with rfl|rfl<;>norm_num[dG,WG,wma] at a ⊢<;>omega
private theorem zUh (q:ℕ) (hq:q=1\/q=2):
  (wfN q mG:ℤ)=0x671600b7da9a90*(q:ℤ)-122813628*(q-1):=
 zwF q mG hq (by decide) _ (by rcases hq with rfl|rfl<;>norm_num[mG,wma])
private theorem uCXT (q:ℕ) (hq:q=1\/q=2):
  (wfN q 16843:ℤ)=0x7710d5778758f6*(q:ℤ)-141851746*(q-1):=
 zwF q 16843 hq (by decide) _ (by rcases hq with rfl|rfl<;>norm_num[wma])
private theorem qmp (q:ℕ) (hq:q=1\/q=2):
  (wfN q (mG+sG):ℤ)=0x88324cf1b7eb9a*(q:ℤ)-162261105*(q-1):=
 zwF q (mG+sG) hq (by decide) _ (by rcases hq with rfl|rfl<;>norm_num[mG,sG,wma])
private theorem uCEb (q:ℕ) (hq:q=1\/q=2):
  (wfN q (mG+3*sG):ℤ)=0xd83a7ea974aaba*(q:ℤ)-257610951*(q-1):=
 zwF q (mG+3*sG) hq (by decide) _ (by rcases hq with rfl|rfl<;>norm_num[mG,sG,wma])
private theorem uCHQ:
 (∑ l:Fin 2342,(2342-l.val)*(dG-mG-(2+1)*(2342-l.val)+1))=6439353591:=by decide +kernel
private theorem uCNQ:
 (∑ l:Fin 1171,(1171-l.val)*(dG-mG-(4+1)*(1171-l.val)+1))=2145766162:=by decide +kernel
private theorem uCdL (q:ℕ):
  wqx (wma q-q*mG) (dG-mG) (40*q) 2 2342=zaE q:=by
 unfold wqx zaE
 rw[xvm,uCHQ]
theorem uCeo (q:ℕ) (hq:q=1\/q=2):
  2*(wfN q 16843+wqx (wma q-q*mG) (dG-mG) (40*q) 4 1171) <=
   wfN q (mG+sG)+zaE q+wfN q mG:=by
 have base:=zUh q hq
 have exception:=qmp q hq
 have mid:=uCXT q hq
 apply (Int.ofNat_le).mp
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
 rw[base,exception,mid]
 unfold wqx
 rw[xIx,uCNQ]
 rcases hq with rfl|rfl<;>norm_num[wma,mG,dG,zaE]
theorem xEu (q e b:ℕ) (hq:q=1\/q=2) (both:e+b<=2097152)
  (charge:e+3*b=282504\/(e=0/\b=94168)):
  (2097152-e-b)*wfN q mG+e*(wfN q (mG+sG)+zaE q)+b*wfN q (mG+3*sG)<qOy q:=by
 apply Int.ofNat_lt.mp
 have hsub:((2097152-e-b:ℕ):ℤ)=(2097152:ℤ)-(e:ℤ)-(b:ℤ):=by omega
 have hb0:(0:ℤ)<=(b:ℤ):=by positivity
 have he0:(0:ℤ)<=(e:ℤ):=by positivity
 simp only[Nat.cast_add,Nat.cast_mul]
 rw[hsub,zUh q hq,qmp q hq,uCEb q hq,qN4 q hq]
 unfold zaE
 rcases charge with hch | ⟨rfl,rfl⟩
 ·have hchZ:(e:ℤ)+3*(b:ℤ)=282504:=by exact_mod_cast hch
  rcases hq with rfl|rfl<;>norm_num[wma,mG,dG]<;>linarith only[hchZ,hb0,he0]
 ·rcases hq with rfl|rfl<;>norm_num[wma,mG,dG]
theorem uDct (q:ℕ):
  Fintype.card (utQ.Columns 1048575 q WG (wma q) dG)=qOy q:=by
 rw[utQ.uAr7,qOy]
 apply Finset.sum_congr rfl
 intro j hj
 have jcap:j<=22703:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
 have a:1048575*j<= WG:=by change 1048575*j<=23806347407;omega
 have b:q*j<= wma q:=by
  unfold wma
  rw[Nat.mul_comm 236266584 q]
  exact Nat.mul_le_mul_left q (by omega)
 rw[show WG-1048575*j+1=WG+1-1048575*j by omega,
  show wma q-q*j+1=wma q+1-q*j by omega]
private theorem uC95 {I:Type*} [DecidableEq I] [Fintype I] (domain:Fintype.card I=2097152)
  (q:ℕ) (E F B:Finset I) (ef:Disjoint E F) (eb:Disjoint E B) (fb:Disjoint F B):
  Fintype.card (OrdRows (primary E F B) q (wma q))=
   (2097152-E.card-F.card-B.card)*wfN q mG+E.card*wfN q (mG+sG)+
    F.card*wfN q 16843+B.card*wfN q (mG+3*sG):=by
 have te:Disjoint (E∪F) B:=Finset.disjoint_union_left.mpr ⟨eb,fb⟩
 rw[uBAR]
 have row (i:I):
   (∑ j∈Finset.range (primary E F B i),(primary E F B i-j)*(wma q-q*j+1)) =
    wfN q (primary E F B i):=by
  unfold wfN
  apply Finset.sum_congr rfl
  intro j hj
  have jr:=Finset.mem_range.mp hj
  have b:q*j<= wma q:=by
   unfold wma
   rw[Nat.mul_comm 236266584 q]
   apply Nat.mul_le_mul_left
   unfold primary wfM mG at jr
   split_ifs at jr<;>omega
  rw[show wma q-q*j+1=wma q+1-q*j by omega]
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
 have ar:(∑ i∈R,wfN q (primary E F B i))=R.card*wfN q mG:=by
  rw[show R.card*wfN q mG=∑ _i∈R,wfN q mG by simp[nsmul_eq_mul]]
  apply Finset.sum_congr rfl
  intro i hi
  have n:=(Finset.mem_sdiff.mp hi).2
  have ab:i∉B:=fun h=>n (Finset.mem_union_right _ h)
  have atail:i∉E∪F:=fun h=>n (Finset.mem_union_left _ h)
  simp[primary,atail,ab]
 have ae:(∑ i∈E,wfN q (primary E F B i))=E.card*wfN q (mG+sG):=by
  rw[show E.card*wfN q (mG+sG)=∑ _i∈E,wfN q (mG+sG) by simp[nsmul_eq_mul]]
  apply Finset.sum_congr rfl
  intro i hi
  have nb:i∉B:=fun hb=>Finset.disjoint_left.mp eb hi hb
  simp[primary,wfM,hi,nb,sG]
 have af:(∑ i∈F,wfN q (primary E F B i))=F.card*wfN q 16843:=by
  rw[show F.card*wfN q 16843=∑ _i∈F,wfN q 16843 by simp[nsmul_eq_mul]]
  apply Finset.sum_congr rfl
  intro i hi
  have ne:i∉E:=fun he=>Finset.disjoint_left.mp ef he hi
  have nb:i∉B:=fun hb=>Finset.disjoint_left.mp fb hi hb
  simp[primary,wfM,ne,hi,nb,mG]
 have ab:(∑ i∈B,wfN q (primary E F B i))=B.card*wfN q (mG+3*sG):=by
  rw[show B.card*wfN q (mG+3*sG)=∑ _i∈B,wfN q (mG+3*sG) by simp[nsmul_eq_mul]]
  apply Finset.sum_congr rfl
  intro i hi
  have n:i∉E∪F:=fun he=>Finset.disjoint_left.mp te he hi
  simp[primary,hi,n,sG]
 rw[ar,ae,af,ab,rc]
 ring
theorem dimension {I:Type*} [DecidableEq I] [Fintype I] (domain:Fintype.card I=2097152)
  (q:ℕ) (hq:q=1\/q=2) (E F B:Finset I)
  (ef:Disjoint E F) (eb:Disjoint E B) (fb:Disjoint F B)
  (half:ℕ) (halves:F.card=2*half)
  (charge:(E.card+half+3*B.card=282504)\/(E.card=0/\half=0/\B.card=94168)):
  Fintype.card (OrdRows (primary E F B) q (wma q))+
   (∑ i∈E∪F,wqx (wma q-q*mG) (dG-mG) (40*q) (wkQ E i) (wfM E i)) <
    Fintype.card (utQ.Columns 1048575 q WG (wma q) dG):=by
 rw[uDct,uC95 domain q E F B ef eb fb,Finset.sum_union ef]
 have ae:(∑ i∈E,wqx (wma q-q*mG) (dG-mG) (40*q) (wkQ E i) (wfM E i))=
   E.card*zaE q:=by
  rw[show E.card*zaE q=∑ _i∈E,zaE q by simp[nsmul_eq_mul]]
  apply Finset.sum_congr rfl
  intro i hi
  simpa [wkQ,wfM,hi] using uCdL q
 have af:(∑ i∈F,wqx (wma q-q*mG) (dG-mG) (40*q) (wkQ E i) (wfM E i))=
   F.card*wqx (wma q-q*mG) (dG-mG) (40*q) 4 1171:=by
  rw[show F.card*wqx (wma q-q*mG) (dG-mG) (40*q) 4 1171=
   ∑ _i∈F,wqx (wma q-q*mG) (dG-mG) (40*q) 4 1171 by simp[nsmul_eq_mul]]
  apply Finset.sum_congr rfl
  intro i hi
  have ne:i∉E:=fun he=>Finset.disjoint_left.mp ef he hi
  simp[wkQ,wfM,ne]
 rw[ae,af]
 have full:E.card+F.card+B.card<=2097152:=by
  have t:=(Finset.card_le_univ ((E∪F)∪B))
  rw[Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨eb,fb⟩),
   Finset.card_union_of_disjoint ef,domain] at t
  exact t
 have orig:=xEu q (E.card+half) B.card hq (by omega)
  (charge.imp (fun h=>by omega) (fun ⟨he,hh,hb⟩=>⟨by omega,hb⟩))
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
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
noncomputable def twiceCharge {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 2*(uc1.exceptions f).card+(uld.finiteOnes f).card +
  6*(uc1.forced f).card
abbrev zjf (q:ℕ):ℕ:=0x551555112d714000*q
private def qhR (q:ℕ):udo.CapWitness:=
 ⟨true,2518,9290281060,164,64,428181,25943086033,(if q=1 then 35231269941 else 57492090848),0,0⟩
private theorem priced (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 7836 dG WG 661624367 q (wma q) (zjf q) (qhR q)=true:=by
 rcases hq with rfl|rfl<;>decide +kernel
theorem uCRz {u₀ u₁:I-> K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (height:mixed q f.F<=40*q) (big:565008<= twiceCharge f)
  (S:Finset K) (P:K-> K[X]) (Az:K-> Finset I)
  (deg: ∀ z∈S,(P z).natDegree<= wY)
  (van: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)
  (many: ∀ z∈S,A<=(Az z).card)
  (agree: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (bad: ∀ z∈S,ufs u₀ u₁ (Az z)):
  S.card<=0x5535a97808e60000*q:=by
 classical
 obtain ⟨E,F,B,half,sE,sF,sB,cF,charge⟩:=
  select (uc1.exceptions f) (uld.finiteOnes f)
   (uc1.forced f) big
 have two (i:I) (hi:i∈E):f.k i=2:=(Finset.mem_filter.mp (sE hi)).2.1
 have eex (i:I) (hi:i∈E):exceptional f i:=(Finset.mem_filter.mp (sE hi)).2.2
 have one (i:I) (hi:i∈F):f.k i=1/\exceptional f i:=by
  have p:=sF hi
  change i∈Finset.univ.filter (fun j=>f.k j=1/\exceptional f j) at p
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
  (Finset.mem_union.mp hi).elim (eex i) (fun h=>(one i h).2)
 choose tail tdegree tlead tform twitness using fun i:tails=>uAjO f i.1 (tex i.1 i.2)
 let Tfun (i:I):Polynomial K[X]:=if h:i∈tails then tail ⟨i,h⟩ else 1
 have lookup (i:I) (h:i∈tails):Tfun i=tail ⟨i,h⟩:=dite_eq_left h
 have tn (i:I) (hi:i∈tails):Tfun i≠0:=by
  rw[lookup i hi]
  apply leadingCoeff_ne_zero.mp
  rw[tlead ⟨i,hi⟩]
  exact leading_ne f i (tex i hi)
 have tb (i:I) (hi:i∈tails):InBox (Tfun i) (wkQ E i) (40*q):=by
  rw[lookup i hi]
  refine ⟨?_,u1F f i height (tex i hi) _ (tform ⟨i,hi⟩)⟩
  by_cases e:i∈E
  ·simpa [wkQ,e,two i e] using tdegree ⟨i,hi⟩
  ·have ff:i∈F:=(Finset.mem_union.mp hi).resolve_left e
   simpa [wkQ,e,(one i ff).1] using tdegree ⟨i,hi⟩
 have seedRoom:q*dG<= wma q:=Nat.mul_le_mul_left q (by decide:dG<=236266584) |>.trans_eq (Nat.mul_comm q 236266584)
 have width (i:I) (_:i∈tails):mG+(wkQ E i+1)*wfM E i<= dG:=by
  unfold wkQ wfM
  split_ifs<;>decide
 have heightRoom (i:I) (_:i∈tails):40*q*wfM E i<= wma q-q*mG:=by
  unfold wfM
  rcases hq with rfl|rfl<;>split_ifs<;>decide +kernel
 have fee:=dimension BinaryLargeGap.index_card q hq E F B ef eb fb half cF charge
 obtain ⟨G,Gn,Gd,Gz,Gspace,Gwt,Gord,Gjet⟩:=
  interpolate BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (ubx.ugF _ _ _) (primary E F B) tails Tfun
   (wkQ E) (wfM E) tn tb (by decide:1048575*dG<= WG) seedRoom mG
   (fun i hi=>by unfold primary;rw[if_pos (show i∈E∪F from hi)];omega) width heightRoom fee
 let sites:=tails∪B
 let Sbad:=sites.biUnion fun i=>S.filter fun z=>(leading f i).eval z=0
 let good:=S\Sbad
 have Sbad_count:Sbad.card<=565008*(40*q):=by
  have site (i:I) (hi:i∈sites):exceptional f i:=
   (Finset.mem_union.mp hi).elim (tex i) (bex i)
  have bound:=uBFo f height sites site S
  have c:=(Finset.card_union_le tails B).trans (Nat.add_le_add_right (Finset.card_union_le E F) _)
  have d:sites.card<=565008:=c.trans (by rcases charge with h | ⟨he,hh,hb⟩<;>omega)
  exact bound.trans (Nat.mul_le_mul_right _ d)
 have back {z:K} (h:z∈good):z∈S:=(Finset.mem_sdiff.mp h).1
 have safe (z:K) (h:z∈good) (i:I) (hi:i∈sites):(leading f i).eval z≠0:=by
  intro hz
  exact (Finset.mem_sdiff.mp h).2 (Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_filter.mpr ⟨back h,hz⟩⟩)
 have fit (z:K) (hz:z∈S) (i:I):
   i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
  rw[udz]
  exact agree z hz i
 have tailLoad:2342*282504<=(∑ i∈tails,wfM E i)+7026*B.card:=by
  change 2342*282504<=(∑ i∈E∪F,wfM E i)+7026*B.card
  rw[Finset.sum_union ef]
  have ee:(∑ i∈E,wfM E i)=2342*E.card:=by
   rw[show 2342*E.card=∑ _i∈E,2342 by simp[nsmul_eq_mul,Nat.mul_comm]]
   exact Finset.sum_congr rfl fun i h=>by simp[wfM,h]
  have ff:(∑ i∈F,wfM E i)=1171*F.card:=by
   rw[show 1171*F.card=∑ _i∈F,1171 by simp[nsmul_eq_mul,Nat.mul_comm]]
   apply Finset.sum_congr rfl
   intro i hi
   have n:i∉E:=fun h=>Finset.disjoint_left.mp ef h hi
   simp[wfM,n]
  rw[ee,ff]
  clear*-charge cF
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
   ·exact False.elim (no ((fit z (back hz) i).mpr (by rw[udz];exact matchFit)))
   ·exact bad
  have load:WG< mG*(Az z).card+(∑ i∈tails,wfM E i)+7026*B.card:=by
   have n:A<=(Az z).card:=many z (back hz)
   rw[add_assoc]
   exact (by decide:WG< mG*A+2342*282504).trans_le
    (Nat.add_le_add (Nat.mul_le_mul_left mG n) tailLoad)
  exact capture BinaryIRSProfile.domain (linePow u₀ u₁ q) G z (P z)
   mG 7026 WG (Az z) tails B bfit Tfun (wfM E)
   (fun i hi=>(fit z (back hz) i).mp hi) Gord Gjet miss (Gspace z (P z) (deg z (back hz))) load
 have deficit (z:K) (hz:z∈good):
   (ucT.Weighted.ubm G wY:ℤ)-
    (∑ i∈Az z,(ucV.lineOrd G (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ))+
    2*(7836:ℤ)*((Az z).card-1476820)<=661624367:=by
  have lo_each (i:I) (_:i∈Az z):(15672:ℤ)<=(ucV.lineOrd G (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ):=by
   have h1:mG<= primary E F B i:=by unfold primary;omega
   have h2:=(ucV.ordGE_iff Gn (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) (primary E F B i)).mp (Gord i)
   exact_mod_cast h1.trans h2
  have hsum:(Az z).card*(15672:ℤ)<=∑ i∈Az z,(ucV.lineOrd G (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ):=by
   calc
    (Az z).card*(15672:ℤ)=∑ _i∈Az z,(15672:ℤ):=by simp
    _<=_:=Finset.sum_le_sum lo_each
  have hwt:(ucT.Weighted.ubm G wY:ℤ)<=(23806347407:ℤ):=by exact_mod_cast Gwt
  linarith only[hsum,hwt]
 have covered:S⊆good∪Sbad:=by
  intro z hz
  by_cases hb:z∈Sbad
  ·exact Finset.mem_union_right _ hb
  ·exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz,hb⟩)
 have pay:=uAQR.uBCG u₀ u₁ 7836 dG (wma q) WG 661624367 q
  (zjf q) (qhR q) hq (priced q hq) G Gn Gwt Gd Gz good P Az
  (fun z hz=>deg z (back hz)) roots (fun z hz=>many z (back hz))
  (fun z hz=>agree z (back hz)) (fun z hz=>bad z (back hz)) deficit
 have goodBound:good.card<= zjf q:=by exact_mod_cast pay
 have bound:=(Finset.card_le_card covered).trans
  ((Finset.card_union_le _ _).trans (Nat.add_le_add goodBound Sbad_count))
 unfold zjf at bound
 omega
theorem uCR0 {u₀ u₁:I-> K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (height:mixed q f.F<=40*q)
  (S:Finset K) (P:K-> K[X]) (Az:K-> Finset I)
  (deg: ∀ z∈S,(P z).natDegree<= wY)
  (van: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)
  (many: ∀ z∈S,A<=(Az z).card)
  (agree: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (bad: ∀ z∈S,ufs u₀ u₁ (Az z)):
  S.card<=0x5535a97808e60000*q\/twiceCharge f<=565007:=by
 by_cases large:565008<= twiceCharge f
 ·exact Or.inl (uCRz hq f height large S P Az deg van many agree bad)
 ·exact Or.inr (by omega)

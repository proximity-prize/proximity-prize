import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import ProximityPrize.SubmissionBinaryLower.FactorAssemblyS36410
import ProximityPrize.SubmissionBinaryLower.GroupOfZeroMiddleHybridProfile6407
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uAnl
open scoped BigOperators
set_option maxHeartbeats 1200000
private theorem K9 (n:ℕ) (A B C D:ℤ):
  6*(∑ j∈Finset.range n,(A-B*j)*(C-D*j))=
   6*n*A*C-3*n*(n-1)*(A*D+B*C)+n*(n-1)*(2*n-1)*B*D:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[Finset.sum_range_succ,mul_add,ih]
  push_cast
  ring
theorem JgU (n A B C D:ℕ) (hB:∀ j<n,B*j<=A) (hD:∀ j<n,D*j<=C):
  6*((∑ j∈Finset.range n,(A-B*j)*(C-D*j):ℕ):ℤ)=
   6*n*A*C-3*n*(n-1)*(A*D+B*C)+n*(n-1)*(2*n-1)*B*D:=by
 have eq:((∑ j∈Finset.range n,(A-B*j)*(C-D*j):ℕ):ℤ)=
   ∑ j∈Finset.range n,((A:ℤ)-B*j)*((C:ℤ)-D*j):=by
  rw[Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have jn:=Finset.mem_range.mp hj
  rw[Nat.cast_mul,Nat.cast_sub (hB j jn),Nat.cast_sub (hD j jn),Nat.cast_mul,Nat.cast_mul]
 rw[eq,K9]
end ProximityPrize.SubmissionBinaryLower.uAnl
namespace ProximityPrize.SubmissionBinaryLower.ujq
section
open uwO uACt
open uAnl (JgU)
open scoped BigOperators
set_option maxRecDepth 6200
set_option maxHeartbeats 2000000
abbrev mG:ℕ:=15790
abbrev sG:ℕ:=2362
abbrev dG:ℕ:=22888
abbrev WG:ℕ:=24000054905
abbrev BLE (q:ℕ):ℕ:=228592568*q
def BhT (q k:ℕ):ℕ:=
 ∑ j∈Finset.range k,(k-j)*(BLE q+1-q*j)
def Fro (q:ℕ):ℕ:=
 ∑ j∈Finset.range (dG+1),(WG+1-1048575*j)*(BLE q+1-q*j)
def EXL (q:ℕ):ℕ:=
 2790703*(2*(BLE q-q*mG+1))+6625128922*(40*q)
theorem select {I:Type*} [DecidableEq I] (AS6 AFP APc:Finset I)
  (Qm:578826<=2*AS6.card+AFP.card+6*APc.card):
  ∃ (E F B:Finset I) (Bv8:ℕ),E⊆AS6/\F⊆AFP/\B⊆APc/\
   F.card=2*Bv8/\
   ((E.card+Bv8+3*B.card=289413)\/(E.card=0/\Bv8=0/\B.card=96471)):=by
 by_cases hB:96471<=APc.card
 .obtain ⟨B,bs,bc⟩:=Finset.exists_subset_card_eq hB
  exact ⟨∅,∅,B,0,Finset.empty_subset _,Finset.empty_subset _,bs,rfl,Or.inr ⟨rfl,rfl,bc⟩⟩
 .let b:=APc.card
  let e:=min AS6.card (289413-3*b)
  let h:=289413-3*b-e
  have f:2*h<=AFP.card:=by
   unfold h e b
   omega
  obtain ⟨E,es,ec⟩:=Finset.exists_subset_card_eq (min_le_left AS6.card (289413-3*b))
  obtain ⟨F,fs,fc⟩:=Finset.exists_subset_card_eq f
  refine ⟨E,F,APc,h,es,fs,subset_rfl,fc,Or.inl ?_⟩
  rw[ec]
  unfold h e b
  omega
def BhV {I:Type*} [DecidableEq I] (E:Finset I) (i:I):ℕ:=
 if i∈E then 2362 else 1181
def Cw1 {I:Type*} [DecidableEq I] (E:Finset I) (i:I):ℕ:=
 if i∈E then 2 else 4
def ABd {I:Type*} [DecidableEq I] (E F B:Finset I) (i:I):ℕ:=
 mG+(if i∈E∪F then BhV E i else 0)+(if i∈B then 7086 else 0)
private theorem L6:(∑ l:Fin 2362,(2362-l.val))=2790703:=by decide+kernel
private theorem L7:(∑ l:Fin 1181,(1181-l.val))=697971:=by decide+kernel
private theorem K2 (q k:ℕ) (hq:q=1\/q=2) (hk:k<=40000) (val:ℤ)
  (AeF:6*val=6*(k:ℤ)*(k:ℤ)*((BLE q+1:ℕ):ℤ) -
    3*(k:ℤ)*((k:ℤ)-1)*((k:ℤ)*(q:ℤ)+((BLE q+1:ℕ):ℤ))+
    (k:ℤ)*((k:ℤ)-1)*(2*(k:ℤ)-1)*(q:ℤ)):
  (BhT q k:ℤ)=val:=by
 have SP (j:ℕ) (h:j<k):q*j<=BLE q+1:=by
  unfold BLE;rcases hq with rfl|rfl<;>omega
 have a:=JgU k k 1 (BLE q+1) q (by intro j hj;simpa using hj.le) SP
 simp only[one_mul] at a
 change 6*(BhT q k:ℤ)=_ at a
 have h6:6*(BhT q k:ℤ)=6*val:=by
  rw[a,AeF]
  ring
 omega
private theorem Kj (q:ℕ) (hq:q=1\/q=2):
  (Fro q:ℤ)=62785819044029413226250*(q:ℤ)-274671721888734*(q-1):=by
 have w (j:ℕ) (h:j<dG+1):1048575*j<=WG+1:=by unfold dG WG at*;omega
 have SP (j:ℕ) (h:j<dG+1):q*j<=BLE q+1:=by unfold dG BLE at*;rcases hq with rfl|rfl<;>omega
 have a:=JgU (dG+1) (WG+1) 1048575 (BLE q+1) q w SP
 change 6*(Fro q:ℤ)=_ at a
 generalize (Fro q:ℤ)=v at a ⊢
 rcases hq with rfl|rfl<;>norm_num[dG,WG,BLE] at a ⊢<;>omega
private theorem K4 (q:ℕ) (hq:q=1\/q=2):
  (BhT q mG:ℤ)=28497966866718170*(q:ℤ)-124669945*(q-1):=
 K2 q mG hq (by decide) _ (by rcases hq with rfl|rfl<;>norm_num[mG,BLE])
private theorem LR (q:ℕ) (hq:q=1\/q=2):
  (BhT q 16971:ℤ)=32920151279427574*(q:ℤ)-144015906*(q-1):=
 K2 q 16971 hq (by decide) _ (by rcases hq with rfl|rfl<;>norm_num[BLE])
private theorem K5 (q:ℕ) (hq:q=1\/q=2):
  (BhT q (mG+sG):ℤ)=37661144021779056*(q:ℤ)-164756628*(q-1):=
 K2 q (mG+sG) hq (by decide) _ (by rcases hq with rfl|rfl<;>norm_num[mG,sG,BLE])
private theorem LI (q:ℕ) (hq:q=1\/q=2):
  (BhT q (mG+3*sG):ℤ)=59813165343350944*(q:ℤ)-261667126*(q-1):=
 K2 q (mG+3*sG) hq (by decide) _ (by rcases hq with rfl|rfl<;>norm_num[mG,sG,BLE])
private theorem LL:
 (∑ l:Fin 2362,(2362-l.val)*(dG-mG-(2+1)*(2362-l.val)+1))=6625128922:=by decide+kernel
private theorem LP:
 (∑ l:Fin 1181,(1181-l.val)*(dG-mG-(4+1)*(1181-l.val)+1))=2206053674:=by decide+kernel
private theorem Lg (q:ℕ):
  DPT (BLE q-q*mG) (dG-mG) (40*q) 2 2362=EXL q:=by
 unfold DPT EXL
 rw[L6,LL]
theorem SVw (q:ℕ) (hq:q=1\/q=2):
  2*(BhT q 16971+DPT (BLE q-q*mG) (dG-mG) (40*q) 4 1181)<=
   BhT q (mG+sG)+EXL q+BhT q mG:=by
 have base:=K4 q hq
 have exception:=K5 q hq
 have mid:=LR q hq
 apply (Int.ofNat_le).mp
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
 rw[base,exception,mid]
 unfold DPT
 rw[L7,LP]
 rcases hq with rfl|rfl<;>norm_num[BLE,mG,dG,EXL]
theorem OpF (q e b:ℕ) (hq:q=1\/q=2) (both:e+b<=2097152)
  (charge:e+3*b=289413\/(e=0/\b=96471)):
  (2097152-e-b)*BhT q mG+e*(BhT q (mG+sG)+EXL q)+b*BhT q (mG+3*sG)<Fro q:=by
 apply Int.ofNat_lt.mp
 have AQ2:((2097152-e-b:ℕ):ℤ)=(2097152:ℤ)-(e:ℤ)-(b:ℤ):=by omega
 have hb0:(0:ℤ)<=(b:ℤ):=by positivity
 have he0:(0:ℤ)<=(e:ℤ):=by positivity
 simp only[Nat.cast_add,Nat.cast_mul]
 rw[AQ2,K4 q hq,K5 q hq,LI q hq,Kj q hq]
 unfold EXL
 rcases charge with hch | ⟨rfl,rfl⟩
 .have L9:(e:ℤ)+3*(b:ℤ)=289413:=by exact_mod_cast hch
  rcases hq with rfl|rfl<;>norm_num[BLE,mG,dG]<;>linarith only[L9,hb0,he0]
 .rcases hq with rfl|rfl<;>norm_num[BLE,mG,dG]
theorem Sxy (q:ℕ):
  Fintype.card (utQ.B41 1048575 q WG (BLE q) dG)=Fro q:=by
 rw[utQ.MvB,Fro]
 apply Finset.sum_congr rfl
 intro j hj
 have C2T:j<=22888:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
 have a:1048575*j<=WG:=by change 1048575*j<=24000054905;omega
 have b:q*j<=BLE q:=by
  unfold BLE
  rw[Nat.mul_comm 228592568 q]
  exact Nat.mul_le_mul_left q (by omega)
 rw[show WG-1048575*j+1=WG+1-1048575*j by omega,
  show BLE q-q*j+1=BLE q+1-q*j by omega]
private theorem LC {I:Type*} [DecidableEq I] [Fintype I] (domain:Fintype.card I=2097152)
  (q:ℕ) (E F B:Finset I) (ef:Disjoint E F) (eb:Disjoint E B) (fb:Disjoint F B):
  Fintype.card (EHD (ABd E F B) q (BLE q))=
   (2097152-E.card-F.card-B.card)*BhT q mG+E.card*BhT q (mG+sG)+
    F.card*BhT q 16971+B.card*BhT q (mG+3*sG):=by
 have te:Disjoint (E∪F) B:=Finset.disjoint_union_left.mpr ⟨eb,fb⟩
 rw[M1t]
 have row (i:I):
   (∑ j∈Finset.range (ABd E F B i),(ABd E F B i-j)*(BLE q-q*j+1))=
    BhT q (ABd E F B i):=by
  unfold BhT
  apply Finset.sum_congr rfl
  intro j hj
  have jr:=Finset.mem_range.mp hj
  have b:q*j<=BLE q:=by
   unfold BLE
   rw[Nat.mul_comm 228592568 q]
   apply Nat.mul_le_mul_left
   unfold ABd BhV mG at jr
   split_ifs at jr<;>omega
  rw[show BLE q-q*j+1=BLE q+1-q*j by omega]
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
 have ar:(∑ i∈R,BhT q (ABd E F B i))=R.card*BhT q mG:=by
  rw[show R.card*BhT q mG=∑ _i∈R,BhT q mG by simp[nsmul_eq_mul]]
  apply Finset.sum_congr rfl
  intro i hi
  have n:=(Finset.mem_sdiff.mp hi).2
  have ab:i∉B:=fun h=>n (Finset.mem_union_right _ h)
  have L8:i∉E∪F:=fun h=>n (Finset.mem_union_left _ h)
  simp[ABd,L8,ab]
 have ae:(∑ i∈E,BhT q (ABd E F B i))=E.card*BhT q (mG+sG):=by
  rw[show E.card*BhT q (mG+sG)=∑ _i∈E,BhT q (mG+sG) by simp[nsmul_eq_mul]]
  apply Finset.sum_congr rfl
  intro i hi
  have nb:i∉B:=fun hb=>Finset.disjoint_left.mp eb hi hb
  simp[ABd,BhV,hi,nb,sG]
 have af:(∑ i∈F,BhT q (ABd E F B i))=F.card*BhT q 16971:=by
  rw[show F.card*BhT q 16971=∑ _i∈F,BhT q 16971 by simp[nsmul_eq_mul]]
  apply Finset.sum_congr rfl
  intro i hi
  have ne:i∉E:=fun he=>Finset.disjoint_left.mp ef he hi
  have nb:i∉B:=fun hb=>Finset.disjoint_left.mp fb hi hb
  simp[ABd,BhV,ne,hi,nb,mG]
 have ab:(∑ i∈B,BhT q (ABd E F B i))=B.card*BhT q (mG+3*sG):=by
  rw[show B.card*BhT q (mG+3*sG)=∑ _i∈B,BhT q (mG+3*sG) by simp[nsmul_eq_mul]]
  apply Finset.sum_congr rfl
  intro i hi
  have n:i∉E∪F:=fun he=>Finset.disjoint_left.mp te he hi
  simp[ABd,hi,n,sG]
 rw[ar,ae,af,ab,rc]
 ring
theorem dimension {I:Type*} [DecidableEq I] [Fintype I] (domain:Fintype.card I=2097152)
  (q:ℕ) (hq:q=1\/q=2) (E F B:Finset I)
  (ef:Disjoint E F) (eb:Disjoint E B) (fb:Disjoint F B)
  (Bv8:ℕ) (K7:F.card=2*Bv8)
  (charge:(E.card+Bv8+3*B.card=289413)\/(E.card=0/\Bv8=0/\B.card=96471)):
  Fintype.card (EHD (ABd E F B) q (BLE q))+
   (∑ i∈E∪F,DPT (BLE q-q*mG) (dG-mG) (40*q) (Cw1 E i) (BhV E i))<
    Fintype.card (utQ.B41 1048575 q WG (BLE q) dG):=by
 rw[Sxy,LC domain q E F B ef eb fb,Finset.sum_union ef]
 have ae:(∑ i∈E,DPT (BLE q-q*mG) (dG-mG) (40*q) (Cw1 E i) (BhV E i))=
   E.card*EXL q:=by
  rw[show E.card*EXL q=∑ _i∈E,EXL q by simp[nsmul_eq_mul]]
  apply Finset.sum_congr rfl
  intro i hi
  simpa [Cw1,BhV,hi] using Lg q
 have af:(∑ i∈F,DPT (BLE q-q*mG) (dG-mG) (40*q) (Cw1 E i) (BhV E i))=
   F.card*DPT (BLE q-q*mG) (dG-mG) (40*q) 4 1181:=by
  rw[show F.card*DPT (BLE q-q*mG) (dG-mG) (40*q) 4 1181=
   ∑ _i∈F,DPT (BLE q-q*mG) (dG-mG) (40*q) 4 1181 by simp[nsmul_eq_mul]]
  apply Finset.sum_congr rfl
  intro i hi
  have ne:i∉E:=fun he=>Finset.disjoint_left.mp ef he hi
  simp[Cw1,BhV,ne]
 rw[ae,af]
 have full:E.card+F.card+B.card<=2097152:=by
  have t:=(Finset.card_le_univ ((E∪F)∪B))
  rw[Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨eb,fb⟩),
   Finset.card_union_of_disjoint ef,domain] at t
  exact t
 have CJg:=OpF q (E.card+Bv8) B.card hq (by omega)
  (charge.imp (fun h=>by omega) (fun ⟨he,hh,hb⟩=>⟨by omega,hb⟩))
 have FpI:=Nat.mul_le_mul_left Bv8 (SVw q hq)
 have ADd:2097152-(E.card+Bv8)-B.card=(2097152-E.card-F.card-B.card)+Bv8:=by omega
 rw[ADd] at CJg
 simp only[K7]
 rw[K7] at CJg
 apply lt_of_le_of_lt ?_ CJg
 nlinarith only[FpI]
end
section
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucK ucZ ucb
open ubx (A)
open ubx (ufs Tg udz)
open uACt ueK
open urL (Buv)
open scoped BigOperators Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
noncomputable def Epk {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q):ℕ:=
 2*(uc1.BO0 f).card+(uld.BW8 f).card+
  6*(uc1.ACC f).card
abbrev HSr (q:ℕ):ℕ:=6130900000000000000*q
private def K6 (q:ℕ):udo.AQc:=
 ⟨true,2610,10666697615,144,60,428025,26813655242,(if q=1 then 37478255705 else 61550778141),0,0⟩
private theorem B1K (q:ℕ) (hq:q=1\/q=2):
  uhe.A1e 7895 dG WG 683593505 q (BLE q) (HSr q) (K6 q)=true:=by
 rcases hq with rfl|rfl<;>decide+kernel
theorem SNs {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (height:UT q f.F<=40*q) (Qm:578826<=Epk f)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (deg:∀ z∈S,(P z).natDegree<=wY)
  (van:∀ z∈S,ABm (ZG f.F z) (P z)=0)
  (many:∀ z∈S,A<=(Az z).card)
  (agree:∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=Kc i+z^q*Kl i)
  (KG:∀ z∈S,ufs Kc Kl (Az z)):
  S.card<=6140000000000000000*q:=by
 classical
 obtain ⟨E,F,B,Bv8,sE,sF,sB,cF,charge⟩:=
  select (uc1.BO0 f) (uld.BW8 f)
   (uc1.ACC f) Qm
 have two (i:I) (hi:i∈E):f.k i=2:=(Finset.mem_filter.mp (sE hi)).2.1
 have eex (i:I) (hi:i∈E):yY f i:=(Finset.mem_filter.mp (sE hi)).2.2
 have one (i:I) (hi:i∈F):f.k i=1/\yY f i:=by
  have p:=sF hi
  change i∈Finset.univ.filter (fun j=>f.k j=1/\yY f j) at p
  exact (Finset.mem_filter.mp p).2
 have three (i:I) (hi:i∈B):f.k i=3:=(Finset.mem_filter.mp (sB hi)).2
 have bex (i:I) (hi:i∈B):yY f i:=uqz f i (three i hi)
 have ef:Disjoint E F:=Finset.disjoint_left.mpr fun i e h=>
  (by decide:(2:ℕ)≠1) ((two i e).symm.trans (one i h).1)
 have eb:Disjoint E B:=Finset.disjoint_left.mpr fun i e h=>
  (by decide:(2:ℕ)≠3) ((two i e).symm.trans (three i h))
 have fb:Disjoint F B:=Finset.disjoint_left.mpr fun i e h=>
  (by decide:(1:ℕ)≠3) ((one i e).1.symm.trans (three i h))
 let tails:=E∪F
 have tex (i:I) (hi:i∈tails):yY f i:=
  (Finset.mem_union.mp hi).elim (eex i) (fun h=>(one i h).2)
 choose tail tdegree tlead tform twitness using fun i:tails=>Jp9 f i.1 (tex i.1 i.2)
 let Tfun (i:I):Polynomial K[X]:=if h:i∈tails then tail ⟨i,h⟩ else 1
 have lookup (i:I) (h:i∈tails):Tfun i=tail ⟨i,h⟩:=dite_eq_left h
 have tn (i:I) (hi:i∈tails):Tfun i≠0:=by
  rw[lookup i hi]
  apply leadingCoeff_ne_zero.mp
  rw[tlead ⟨i,hi⟩]
  exact B4r f i (tex i hi)
 have tb (i:I) (hi:i∈tails):Buv (Tfun i) (Cw1 E i) (40*q):=by
  rw[lookup i hi]
  refine ⟨?_,u1F f i height (tex i hi) _ (tform ⟨i,hi⟩)⟩
  by_cases e:i∈E
  .simpa [Cw1,e,two i e] using tdegree ⟨i,hi⟩
  .have ff:i∈F:=(Finset.mem_union.mp hi).resolve_left e
   simpa [Cw1,e,(one i ff).1] using tdegree ⟨i,hi⟩
 have DES:q*dG<=BLE q:=Nat.mul_le_mul_left q (by decide:dG<=228592568) |>.trans_eq (Nat.mul_comm q 228592568)
 have width (i:I) (_:i∈tails):mG+(Cw1 E i+1)*BhV E i<=dG:=by
  unfold Cw1 BhV
  split_ifs<;>decide
 have heightRoom (i:I) (_:i∈tails):40*q*BhV E i<=BLE q-q*mG:=by
  unfold BhV
  rcases hq with rfl|rfl<;>split_ifs<;>decide+kernel
 have MO:=dimension BinaryLargeGap.AsL q hq E F B ef eb fb Bv8 cF charge
 obtain ⟨G,Gn,Gd,Gz,Gspace,Gwt,Gord,Gjet⟩:=
  interpolate BinaryIRSProfile.domain (Tg Kc Kl q)
   (ubx.ugF _ _ _) (ABd E F B) tails Tfun
   (Cw1 E) (BhV E) tn tb (by decide:1048575*dG<=WG) DES mG
   (fun i hi=>by unfold ABd;rw[if_pos (show i∈E∪F from hi)];omega) width heightRoom MO
 let ON:=tails∪B
 let K3:=ON.biUnion fun i=>S.filter fun z=>(leading f i).eval z=0
 let good:=S\K3
 have K8:K3.card<=578826*(40*q):=by
  have site (i:I) (hi:i∈ON):yY f i:=
   (Finset.mem_union.mp hi).elim (tex i) (bex i)
  have bound:=M45 f height ON site S
  have c:=(Finset.card_union_le tails B).trans (Nat.add_le_add_right (Finset.card_union_le E F) _)
  have d:ON.card<=578826:=c.trans (by rcases charge with h | ⟨he,hh,hb⟩<;>omega)
  exact bound.trans (Nat.mul_le_mul_right _ d)
 have back {z:K} (h:z∈good):z∈S:=(Finset.mem_sdiff.mp h).1
 have safe (z:K) (h:z∈good) (i:I) (hi:i∈ON):(leading f i).eval z≠0:=by
  intro hz
  exact (Finset.mem_sdiff.mp h).2 (Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_filter.mpr ⟨back h,hz⟩⟩)
 have SP (z:K) (hz:z∈S) (i:I):
   i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(Tg Kc Kl q i).eval z:=by
  rw[udz]
  exact agree z hz i
 have Ife:2362*289413<=(∑ i∈tails,BhV E i)+7086*B.card:=by
  change 2362*289413<=(∑ i∈E∪F,BhV E i)+7086*B.card
  rw[Finset.sum_union ef]
  have ee:(∑ i∈E,BhV E i)=2362*E.card:=by
   rw[show 2362*E.card=∑ _i∈E,2362 by simp[nsmul_eq_mul,Nat.mul_comm]]
   exact Finset.sum_congr rfl fun i h=>by simp[BhV,h]
  have ff:(∑ i∈F,BhV E i)=1181*F.card:=by
   rw[show 1181*F.card=∑ _i∈F,1181 by simp[nsmul_eq_mul,Nat.mul_comm]]
   apply Finset.sum_congr rfl
   intro i hi
   have n:i∉E:=fun h=>Finset.disjoint_left.mp ef h hi
   simp[BhV,n]
  rw[ee,ff]
  clear * - charge cF
  rcases charge with h | ⟨he,hh,hb⟩<;>omega
 have roots (z:K) (hz:z∈good):BCHKSSubstitutionVanish.triEval G z (P z)=0:=by
  have I6m:B⊆Az z:=by
   intro i hi
   apply (SP z (back hz) i).mpr
   rw[udz]
   exact ura f i (three i hi) z (safe z hz i (Finset.mem_union_right _ hi))
    (P z) (van z (back hz))
  have AUr (i:I) (hi:i∈tails) (no:i∉Az z):
    ((Tfun i).map (evalRingHom z)).eval ((P z).eval (BinaryIRSProfile.domain i)-(Tg Kc Kl q i).eval z)=0:=by
   rw[lookup i hi,udz]
   rcases (twitness ⟨i,hi⟩ z (safe z hz i (Finset.mem_union_left _ hi))).2 (P z) (van z (back hz)) with matchFit|KG
   .exact False.elim (no ((SP z (back hz) i).mpr (by rw[udz];exact matchFit)))
   .exact KG
  have load:WG<mG*(Az z).card+(∑ i∈tails,BhV E i)+7086*B.card:=by
   have n:A<=(Az z).card:=many z (back hz)
   rw[add_assoc]
   exact (by decide:WG<mG*A+2362*289413).trans_le
    (Nat.add_le_add (Nat.mul_le_mul_left mG n) Ife)
  exact Bx1 BinaryIRSProfile.domain (Tg Kc Kl q) G z (P z)
   mG 7086 WG (Az z) tails B I6m Tfun (BhV E)
   (fun i hi=>(SP z (back hz) i).mp hi) Gord Gjet AUr (Gspace z (P z) (deg z (back hz))) load
 have AsM (z:K) (hz:z∈good):
   (ucT.Weighted.Vi G wY:ℤ)-
    (∑ i∈Az z,(ucV.YJ G (BinaryIRSProfile.domain i) (Tg Kc Kl q i):ℤ))+
    2*(7895:ℤ)*((Az z).card-1476660)<=683593505:=by
  have lo_each (i:I) (_:i∈Az z):(15790:ℤ)<=(ucV.YJ G (BinaryIRSProfile.domain i) (Tg Kc Kl q i):ℤ):=by
   have h1:mG<=ABd E F B i:=by unfold ABd;omega
   have h2:=(ucV.CRI Gn (BinaryIRSProfile.domain i) (Tg Kc Kl q i) (ABd E F B i)).mp (Gord i)
   exact_mod_cast h1.trans h2
  have ACa:(Az z).card*(15790:ℤ)<=∑ i∈Az z,(ucV.YJ G (BinaryIRSProfile.domain i) (Tg Kc Kl q i):ℤ):=by
   calc
    (Az z).card*(15790:ℤ)=∑ _i∈Az z,(15790:ℤ):=by simp
    _<=_:=Finset.sum_le_sum lo_each
  have hwt:(ucT.Weighted.Vi G wY:ℤ)<=(24000054905:ℤ):=by exact_mod_cast Gwt
  linarith only[ACa,hwt]
 have covered:S⊆good∪K3:=by
  intro z hz
  by_cases hb:z∈K3
  .exact Finset.mem_union_right _ hb
  .exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz,hb⟩)
 have KX:=uAQR.M2V Kc Kl 7895 dG (BLE q) WG 683593505 q
  (HSr q) (K6 q) hq (B1K q hq) G Gn Gwt Gd Gz good P Az
  (fun z hz=>deg z (back hz)) roots (fun z hz=>many z (back hz))
  (fun z hz=>agree z (back hz)) (fun z hz=>KG z (back hz)) AsM
 have L5:good.card<=HSr q:=by exact_mod_cast KX
 have bound:=(Finset.card_le_card covered).trans
  ((Finset.card_union_le _ _).trans (Nat.add_le_add L5 K8))
 unfold HSr at bound
 omega
theorem SNA {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (height:UT q f.F<=40*q)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (deg:∀ z∈S,(P z).natDegree<=wY)
  (van:∀ z∈S,ABm (ZG f.F z) (P z)=0)
  (many:∀ z∈S,A<=(Az z).card)
  (agree:∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=Kc i+z^q*Kl i)
  (KG:∀ z∈S,ufs Kc Kl (Az z)):
  S.card<=6140000000000000000*q\/Epk f<=578825:=by
 by_cases ZU:578826<=Epk f
 .exact Or.inl (SNs hq f height ZU S P Az deg van many agree KG)
 .exact Or.inr (by omega)

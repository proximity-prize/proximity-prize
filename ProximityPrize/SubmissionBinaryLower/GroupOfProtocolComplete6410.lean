import ProximityPrize.SubmissionBinaryLower.PayBypass69
import ProximityPrize.SubmissionBinaryLower.GroupOfScalarListDeg23_6410
import ProximityPrize.SubmissionBinaryLower.GroupOfLargeScalar6430
import ProximityPrize.SubmissionBinaryLower.PurePricing6430
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.upB
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucq ucZ ucK
open udD (G_val cLiftZ umT)
open ubx (A udz)
open uu6 (fits)
open ueK (exceptional uqz leading leading_ne usK ura)
open scoped Classical
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
private theorem uq6 {u:I->K} {F₀:Jf9 K}
  (f:Model u (fun _=> 0) 1) (lift:f.F=cLiftZ F₀):
  mixed 1 f.F<=5:=by
 have zero:wYZ 0 f.F=0:=by rw[lift];exact uu5.u36 F₀
 have coeff: ∀ k j i,(((f.F.coeff k).coeff j).coeff i).natDegree<=0:=
  unG zero.le
 rw[ujW]
 intro k j i hne
 have ak:f.F.coeff k≠0:=fun h0=> hne (by simp[h0])
 have hk:k<=1:=(Polynomial.le_natDegree_of_ne_zero ak).trans f.slope.le
 have ai:(f.F.coeff k).coeff j≠0:=fun h0=> hne (by simp[h0])
 have hj:j<=5:=(Polynomial.le_natDegree_of_ne_zero ai).trans (f.degree k)
 have hdeg0:=coeff k j i
 have h4:k=1->j<=4:=by
  intro hk1;subst hk1
  exact (Polynomial.le_natDegree_of_ne_zero ai).trans f.quartic.le
 rcases (show k=0\/k=1 by omega) with rfl|rfl
 ·omega
 ·have:=h4 rfl;omega
private theorem u2v {u:I->K} {F₀:Jf9 K} (f:Model u (fun _=> 0) 1)
  (lift:f.F=cLiftZ F₀) (i:I) (h3:f.k i=3)
  (P:K[X]) (root:Jsy F₀ P=0):P.eval (BinaryIRSProfile.domain i)=u i:=by
 have hex:exceptional f i:=uqz f i h3
 have aj:leading f i≠0:=leading_ne f i hex
 have hdeg:(leading f i).natDegree<=106*1:=
  usK f ((uq6 f lift).trans (by decide)) i
 have hlt:(leading f i).roots.toFinset.card<Fintype.card K:=by
  rw[BF64.card_ext3]
  exact ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans hdeg)).trans_lt (by norm_num)
 obtain ⟨z,hz⟩: ∃ z:K,z ∉ (leading f i).roots.toFinset:=by
  by_contra hall;push Not at hall
  have:=Finset.card_le_card (show (Finset.univ:Finset K) ⊆ (leading f i).roots.toFinset from fun x _=> hall x)
  rw[Finset.card_univ] at this;omega
 have ai:(leading f i).eval z≠0:=fun h0=>
  hz (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots aj).mpr h0))
 have hvan:Jsy (ubu f.F z) P=0:=by rw[lift,umT];exact root
 simpa using ura f i h3 z ai P hvan
theorem uzN {u:I->K} {F₀:Jf9 K}
  (f:Model u (fun _=> 0) 1) (lift:f.F=cLiftZ F₀)
  (lo:5242874<=f.WF) (hi:f.WF<5872020)
  (charge:uc1.charge f<279039)
  (S:Finset (K[X]))
  (deg: ∀ P∈S,P.natDegree<=wY)
  (many: ∀ P∈S,A<=(fits u P).card)
  (roots: ∀ P∈S,Jsy F₀ P=0)
  (hl:5242874<=f.WF) (hu:f.WF<5872020)
  (low:orderCount f.k 0+orderCount f.k 1<=330000)
  (profile:428600+0*orderCount f.k 3<=
   f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1)
  (gap: ∀ P∈S,((54600-(orderCount f.k 3:ℤ)/40-((min 16800 (((f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1)-428600)/5):ℕ):ℤ))-(orderCount f.k 3:ℤ)/3)<=G_val f.WF f.k (fits u P)+(((fits u P).card-1476900:ℕ):ℤ)):
  S.card<=4146:=by
 by_cases nonempty:S.Nonempty
 ·obtain ⟨P₀,hP₀⟩:=nonempty
  have forced (P:K[X]) (hP:P∈S) (i:I) (h:f.k i=3):i∈fits u P:=
   Finset.mem_filter.mpr ⟨Finset.mem_univ _,u2v f lift i h P (roots P hP)⟩
  obtain ⟨Q,E,cert⟩:=capture (Or.inl rfl) f lo hi hl hu
   ((uq6 f lift).trans (by decide)) charge low profile
  have vanish (z:K) (hz:z ∉ E) (P:K[X]) (hP:P∈S):
    BCHKSSubstitutionVanish.triEval Q z P=0:=by
   have onF:Jsy (ubu f.F z) P=0:=by
    rw[lift,umT]
    exact roots P hP
   exact cert.roots z hz P (fits u P) (deg P hP) onF
    (fun i=> by rw[udz];simp[fits]) (many P hP) (forced P hP) (gap P hP)
  have room:E.card+12464947*1<Fintype.card K:=by
   rw[BF64.card_ext3]
   have he:=cert.exceptions
   norm_num at he ⊢
   omega
  exact (uzo.count Q cert.nonzero _ cert.seed E room S vanish).trans cert.degree
 ·rw[Finset.not_nonempty_iff_eq_empty.mp nonempty,Finset.card_empty]
  exact Nat.zero_le _
end ProximityPrize.SubmissionBinaryLower.upB
end
section
namespace ProximityPrize.SubmissionBinaryLower.uAQW
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
abbrev agreement:ℕ:=1476900
abbrev weight:ℕ:=20653757
def hR (u:I->K) (P:K[X]):Prop:=
 P.natDegree<=wY/\
  agreement<=(Finset.univ.filter fun i:I=> P.eval (BinaryIRSProfile.domain i)=u i).card
def ScalarListBound (cap:ℕ):Prop:=
 ∀ (u:I->K) (T:Finset (K[X])),(∀ P∈T,hR u P)->T.card<=cap
theorem sm:
  2097152*Jcl 7 3<udw wY weight 3:=by
 have hr:Jcl 7 3=158:=by
  unfold Jcl
  rw[show min (3+1) 7=4 by rfl]
  rw[Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,
   Finset.sum_range_succ,Finset.sum_range_zero]
  norm_num
 have hv:udw wY weight 3=331350019:=by
  unfold udw wY weight
  simp only[Finset.sum_range_succ,Finset.sum_range_zero,show (2:ℕ)=1+1 by rfl]
  norm_num
 rw[hr,hv]
 norm_num
theorem zxV (u:I->K):
  ∃ Q:Jf9 K,Q≠0/\JfU Q=0/\Q.natDegree<=3/\wdeg wY Q<=weight/\
   ∀ P:K[X],hR u P->Jsy Q P=0:=by
 classical
 have bf:Fintype.card I*Jcl 7 3*(0+1)+0*JR0 wY weight 3 <
   udw wY weight 3*(0+1):=by
  have be:Fintype.card I=2097152:=BinaryIRSProfile.card_index
  have h0:0*JR0 wY weight 3=0:=Nat.zero_mul _
  have h1:(0:ℕ)+1=1:=rfl
  rw[be,h0,h1,Nat.add_zero,Nat.mul_one,Nat.mul_one]
  exact sm
 obtain ⟨Qz,q_coord,aj,av,_,aq,al,am,_,ap⟩:=
  yQs BinaryIRSProfile.domain (fun i=> Polynomial.C (u i))
   (dy:=0) (wY:=wY) (W0:=weight) (s0:=3) (m0:=7) (D_ZF:=0)
   (by norm_num[wY]) (fun _=> by simp) (by simp) bf
 let Q0:Jf9 K:=ubu Qz 0
 have b7:Q0≠0:=by
  intro h0;apply av
  apply Polynomial.ext;intro k;apply Polynomial.ext;intro j;apply Polynomial.ext;intro i
  have ba:(((Qz.coeff k).coeff j).coeff i).natDegree=0:=
   Nat.eq_zero_of_le_zero (unG am k j i)
  have hC:=Polynomial.eq_C_of_natDegree_eq_zero ba
  have b9:(((Qz.coeff k).coeff j).coeff i).eval 0=0:=by
   have h1:=congrArg (fun Q:Jf9 K=> ((Q.coeff k).coeff j).coeff i) h0
   simpa [Q0,ubu] using h1
  rw[hC,Polynomial.eval_C] at b9
  rw[hC,b9,map_zero,Polynomial.coeff_zero,Polynomial.coeff_zero,Polynomial.coeff_zero]
 have ao:Q0.natDegree<=3:=Polynomial.natDegree_map_le.trans aq
 have ak:wdeg wY Q0<=weight:=by
  rw[ug4]
  intro k j i hnz
  have hnz':((Qz.coeff k).coeff j).coeff i≠0:=
   fun h=> hnz (by simp[Q0,ubu,h])
  exact (ug4 wY weight Qz).mp al k j i hnz'
 let term (e:Jsx wY weight 3):Jf9 K:=
  cC ((q_coord e).eval 0)*ucS e.1
 have bj:Q0 = ∑ e,term e:=by
  dsimp only[Q0]
  rw[aj]
  unfold ubu
  rw[Polynomial.map_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw[Polynomial.map_mul]
  exact congrArg₂ (· * ·) (utc (q_coord e) 0)
   (utd e.1 0)
 have ai:JfU Q0=0:=by
  have hz (U:Finset (Jsx wY weight 3)):JfU (∑ e∈U,term e)=0:=by
   induction U using Finset.induction_on with
   | empty=> ext k j i;simp[uhv,coeff_dXBi]
   | insert e U he ih=>
    rw[Finset.sum_insert he,u37,ih]
    simp[term,urS,JZZ,wly]
  rw[bj]
  exact hz Finset.univ
 refine ⟨Q0,b7,ai,ao,ak,?_⟩
 intro P hP
 obtain ⟨hPdeg,aw⟩:=hP
 dsimp only[Q0]
 rw[aj]
 refine yQo BinaryIRSProfile.domain (fun i=> Polynomial.C (u i))
  (A:=agreement)
  (by norm_num[wY]) (by norm_num[weight,agreement]) q_coord ap 0 P hPdeg
  (Finset.univ.filter fun i:I=> P.eval (BinaryIRSProfile.domain i)=u i) aw ?_
 intro i hi
 simpa [Polynomial.eval_C] using (Finset.mem_filter.mp hi).2
end ProximityPrize.SubmissionBinaryLower.uAQW
end
section
section
namespace ProximityPrize.SubmissionBinaryLower.uAns
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucq ukp ucZ ucK
open ubx (A linePow udz)
open udD (G_val cLiftZ umT uADy uADz
 uz7 u9I kdX)
open uu6 (fits)
open udj (three)
open uACx
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 8000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
private theorem fits_eq (u:I->K) (P:K[X]) [DecidablePred fun i:I=> P.eval (BinaryIRSProfile.domain i)=u i]:
  fits u P=Finset.univ.filter fun i:I=> P.eval (BinaryIRSProfile.domain i)=u i:=by
 ext i;simp[fits]
private theorem a7 [ProximityPrize.SubmissionBinaryLower.ucl.ExpenseProof69] [ProximityPrize.SubmissionBinaryLower.T60.MoveProof69] (core:ucb.kEc)
  {u:I->K} {F₀:Jf9 K}
  (f:Model u (fun _=> 0) 1) (lift:f.F=cLiftZ F₀)
  (lo:5242874<=f.WF) (ai:(f.WF:ℚ)/(wY:ℚ)<28/5)
  (S:Finset (K[X]))
  (deg: ∀ P∈S,P.natDegree<=wY)
  (many: ∀ P∈S,A<=(fits u P).card)
  (roots: ∀ P∈S,Jsy F₀ P=0)
  (shell: ∀ P∈S,u58 u P):
  S.card<=8_000_000_000_016_901:=by
 classical
 by_cases bigCharge:558078<=ujq.kmH f
 ·exact (uAYT.kYh f lift bigCharge S deg many roots).trans (by decide)
 have charge:uc1.charge f<279039:=by
  unfold uc1.charge ujq.kmH at *
  omega
 have hi:f.WF<5872020:=by
  have hw:(0:ℚ)<(wY:ℚ):=by norm_num[wY]
  have hmul:(f.WF:ℚ)*5<28*(wY:ℚ):=
   (div_lt_div_iff₀ hw (by norm_num:(0:ℚ)<5)).mp ai
  have aj:f.WF*5<28*wY:=by exact_mod_cast hmul
  norm_num[wY] at aj
  omega
 let very:Prop:=540000<=f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1
 let ultra:Prop:=428600<=f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1
 let threshold:ℤ:=if ultra then ((if very then (41600-((min 8300 (3*((f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1)-540000)/10):ℕ):ℤ)-(ucg.count f.k 3:ℤ)/204) else (54600-(ucg.count f.k 3:ℤ)/40-((min 16800 (((f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1)-428600)/5):ℕ):ℤ)))-(ucg.count f.k 3:ℤ)/3) else (if ul9.kOZ f.WF f.k then 80501 else 90001)
 have gt:threshold<=(if ul9.kOZ f.WF f.k then 80501 else 90001):=by
  unfold threshold
  by_cases hu:ultra
  ·rw [if_pos hu]
   have bound (a b c:ℕ) :
     (if very then (41600-(a:ℤ)-(c:ℤ)/204) else (54600-(c:ℤ)/40-(b:ℤ)))-(c:ℤ)/3<=54600:=by
    split<;>omega
   refine le_trans (bound _ _ _) ?_
   split<;>decide
  ·rw [if_neg hu]
 let large:=S.filter fun P=> threshold<=G_val f.WF f.k (fits u P)+(if ultra then (((fits u P).card-1476900:ℕ):ℤ) else 0)
 let small:=S.filter fun P=> G_val f.WF f.k (fits u P)+(if ultra then (((fits u P).card-1476900:ℕ):ℤ) else 0)<threshold
 have largeBound:large.card<=16893:=by
  by_cases hu:ultra
  ·by_cases hv:very
   ·have profile:540000+0*usg.orderCount f.k 3<=
      f.WF-5242874+4*usg.orderCount f.k 0+2*usg.orderCount f.k 1:=by
     simpa only [very,ucg.count,usg.orderCount,zero_mul,Nat.add_zero] using hv
    exact (usg.uzN f lift lo hi charge large
     (fun P hP=> deg P (Finset.mem_filter.mp hP).1)
     (fun P hP=> many P (Finset.mem_filter.mp hP).1)
     (fun P hP=> roots P (Finset.mem_filter.mp hP).1)
     (by omega) (by omega) profile (fun P hP=> by simpa only [threshold,if_pos hu,if_pos hv,show usg.orderCount=ucg.count from rfl] using (Finset.mem_filter.mp hP).2)).trans (by decide)
   ·have profile:428600+0*upB.orderCount f.k 3<=
      f.WF-5242874+4*upB.orderCount f.k 0+2*upB.orderCount f.k 1:=by
     simpa only [ultra,ucg.count,upB.orderCount,zero_mul,Nat.add_zero] using hu
    exact (upB.uzN f lift lo hi charge large
     (fun P hP=> deg P (Finset.mem_filter.mp hP).1)
     (fun P hP=> many P (Finset.mem_filter.mp hP).1)
     (fun P hP=> roots P (Finset.mem_filter.mp hP).1)
     (by omega) (by omega) (by have z:=lt_of_not_ge hv;change _<540000 at z;unfold upB.orderCount;unfold ucg.count at z;omega) profile (fun P hP=> by simpa only [threshold,if_pos hu,if_neg hv,show upB.orderCount=ucg.count from rfl] using (Finset.mem_filter.mp hP).2)).trans (by decide)
  exact (uAQV.uzN f lift lo hi charge large
    (fun P hP=> deg P (Finset.mem_filter.mp hP).1)
    (fun P hP=> many P (Finset.mem_filter.mp hP).1)
    (fun P hP=> roots P (Finset.mem_filter.mp hP).1)
    (fun P hP=> by simpa only [threshold,if_neg hu,add_zero] using (Finset.mem_filter.mp hP).2)).trans (by decide)
 have smallBound:small.card<=8_000_000_000_000_001:=
  kYj core f lift lo hi charge small
   (fun P hP=> deg P (Finset.mem_filter.mp hP).1)
   (fun P hP=> many P (Finset.mem_filter.mp hP).1)
   (fun P hP=> roots P (Finset.mem_filter.mp hP).1)
   (fun P hP=> by
    have raw:=lt_of_lt_of_le (Finset.mem_filter.mp hP).2 gt
    have pos:0<=(if ultra then (((fits u P).card-1476900:ℕ):ℤ) else 0):=by split<;>positivity
    exact lt_of_le_of_lt (le_add_of_nonneg_right pos) raw)
   (fun hu P hP=> by
    have hu':ultra:=hu
    simpa only [threshold,if_pos hu',very] using (Finset.mem_filter.mp hP).2)
   (fun P hP=> shell P (Finset.mem_filter.mp hP).1)
 have cover:S ⊆ large ∪ small:=by
  intro P hP
  rcases lt_or_ge (G_val f.WF f.k (fits u P)+(if ultra then (((fits u P).card-1476900:ℕ):ℤ) else 0)) threshold with gap|gap
  ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hP,gap⟩)
  ·exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hP,gap⟩)
 exact (Finset.card_le_card cover).trans
  ((Finset.card_union_le _ _).trans ((Nat.add_le_add largeBound smallBound).trans (by decide)))
private theorem a8 [ProximityPrize.SubmissionBinaryLower.ucl.ExpenseProof69] [ProximityPrize.SubmissionBinaryLower.T60.MoveProof69] (core:ucb.kEc) (u:I->K) (F₀:Jf9 K)
  (b9:Irreducible F₀) (hD:JfU F₀=0)
  (hdeg:F₀.natDegree=1) (hW:wdeg wY F₀<=20653757)
  (T:Finset (K[X]))
  (hT: ∀ P∈T,P.natDegree<=wY/\A<=(fits u P).card/\Jsy F₀ P=0)
  (shell: ∀ P∈T,u58 u P):
  T.card*1048574<=8_000_000_000_016_896*1048574+wdeg wY F₀:=by
 classical
 let W_F:=wdeg wY F₀
 have hWF_hi:(W_F:ℚ)/(wY:ℚ)<=uxT.cMax:=by
  rw[div_le_iff₀ (by decide:(0:ℚ)<wY)]
  have h:(W_F:ℚ)<=20653757:=by exact_mod_cast hW
  norm_num[wY,uxT.cMax];linarith
 obtain ⟨f_coord,ai,_⟩:=
  (upr (wY:=wY) (W:=W_F) (s:=1) (by norm_num[wY]) F₀).mp ⟨hD,le_of_eq hdeg,le_rfl⟩
 have ap:F₀.coeff 1≠0:=by
  rw[← hdeg,Polynomial.coeff_natDegree];exact Polynomial.leadingCoeff_ne_zero.mpr b9.ne_zero
 have hWF_lo:1*(wY-1)<=W_F:=by
  have:=ukB.u3Q (le_rfl:wdeg wY F₀<=W_F) 1 ap;omega
 let Loc (i:I):JsD K:=
  ∑ e:Jsx wY W_F 1,JQF (f_coord e)*udF (BinaryIRSProfile.domain i) (u i) e.1
 have aq: ∀ i:I,Loc i≠0:=fun i=>
  ukB.u4m (BinaryIRSProfile.domain i) (u i) f_coord (ai ▸ b9.ne_zero)
 let k:I->ℕ:=fun i=> ukB.exactTwOrd (Loc i)
 have hvan: ∀ i,JsG (Loc i) (k i):=fun i=> ukB.u5r (aq i)
 have aj:(cLiftZ F₀).natDegree=F₀.natDegree:=uADy F₀
 have am:=uzn.u7W (uu5.irreducible F₀ b9) (by rw[aj];omega)
 have ao:wdeg wY (cLiftZ F₀)=W_F:=uADz
 have ak:=fun i r=> kYg (W_F:=W_F) (d:=1) u f_coord i r
 have aw:2<=(F₀.coeff 1).natDegree →
   Polynomial.resultant (F₀.coeff 0) (F₀.coeff 1) (F₀.coeff 0).natDegree (F₀.coeff 1).natDegree≠0:=by
  intro h2
  have be:1<=((cLiftZ F₀).coeff 1).natDegree:=by
   have:((cLiftZ F₀).coeff 1).natDegree=(F₀.coeff 1).natDegree:=by
    unfold cLiftZ;simp only[Polynomial.coeff_map]
    exact Polynomial.natDegree_map_eq_of_injective (Polynomial.map_injective _ Polynomial.C_injective) _
   omega
  have ⟨_,_,hresZ⟩:=ukB.u06 (cLiftZ F₀) am (by rw[aj,hdeg]) be
  intro h0;apply hresZ
  have ch:Polynomial.resultant ((cLiftZ F₀).coeff 0) ((cLiftZ F₀).coeff 1)
    ((cLiftZ F₀).coeff 0).natDegree ((cLiftZ F₀).coeff 1).natDegree =
    (Polynomial.resultant (F₀.coeff 0) (F₀.coeff 1) (F₀.coeff 0).natDegree (F₀.coeff 1).natDegree).map Polynomial.C:=by
   have cj:((cLiftZ F₀).coeff 0).natDegree=(F₀.coeff 0).natDegree:=by
    unfold cLiftZ;simp only[Polynomial.coeff_map]
    exact Polynomial.natDegree_map_eq_of_injective (Polynomial.map_injective _ Polynomial.C_injective) _
   have cm:((cLiftZ F₀).coeff 1).natDegree=(F₀.coeff 1).natDegree:=by
    unfold cLiftZ;simp only[Polynomial.coeff_map]
    exact Polynomial.natDegree_map_eq_of_injective (Polynomial.map_injective _ Polynomial.C_injective) _
   have cx:(cLiftZ F₀).coeff 0=(F₀.coeff 0).map (Polynomial.mapRingHom Polynomial.C):=by
    unfold cLiftZ;simp only[Polynomial.coeff_map,Polynomial.coe_mapRingHom]
   have cv:(cLiftZ F₀).coeff 1=(F₀.coeff 1).map (Polynomial.mapRingHom Polynomial.C):=by
    unfold cLiftZ;simp only[Polynomial.coeff_map,Polynomial.coe_mapRingHom]
   rw[cj,cm,cx,cv]
   exact Polynomial.resultant_map_map (F₀.coeff 0) (F₀.coeff 1)
    (F₀.coeff 0).natDegree (F₀.coeff 1).natDegree (Polynomial.mapRingHom Polynomial.C)
  rw[ch,h0,Polynomial.map_zero]
 by_cases hT4:(F₀.coeff 1).natDegree=4/\(F₀.coeff 0).natDegree<=5/\(W_F:ℚ)/(wY:ℚ)<28/5
 ·obtain ⟨bf,bq,bl⟩:=hT4
  have b7:5242874<=W_F:=by
   have cs:wdegBi wY (F₀.coeff 1)+(wY-1)<=W_F:=by
    simpa only [one_mul] using ukB.u3Q (le_rfl:wdeg wY F₀<=W_F) 1 ap
   have h1:=u9I wY (F₀.coeff 1) ap
   rw[bf] at h1
   have hw:wY=1048575:=rfl;rw[hw] at cs h1;omega
  let fc:Jsx wY W_F 1->K[X]:=fun e=> Polynomial.C (f_coord e)
  let F:Jf9 K[X]:=cLiftZ F₀
  have av:F = ∑ e,cC (fc e)*ucS e.1:=by rw[← uz7,← ai]
  have cg:JfU F=0:=by
   apply ((upr (wY:=wY) (W:=W_F) (s:=1) (by decide) F).mpr ?_).1
   refine ⟨fc,av,?_⟩
   intro c hc;funext e
   rw[← uck.coord_sum (by decide:0<wY) c e,← hc,av,
    uck.coord_sum (by decide:0<wY)]
  have ba: ∀ j,(F.coeff j).natDegree<=5:=by
   intro j
   have bm:(F.coeff j).natDegree=(F₀.coeff j).natDegree:=by
    unfold F cLiftZ;simp only[Polynomial.coeff_map]
    exact Polynomial.natDegree_map_eq_of_injective (Polynomial.map_injective _ Polynomial.C_injective) _
   rw[bm]
   rcases (show j=0\/j=1\/2<=j by omega) with rfl|rfl|hj2
   ·exact bq
   ·omega
   ·rw[Polynomial.coeff_eq_zero_of_natDegree_lt (by omega:F₀.natDegree<j)];simp
  have bj:(F.coeff 1).natDegree=4:=by
   have bm:(F.coeff 1).natDegree=(F₀.coeff 1).natDegree:=by
    unfold F cLiftZ;simp only[Polynomial.coeff_map]
    exact Polynomial.natDegree_map_eq_of_injective (Polynomial.map_injective _ Polynomial.C_injective) _
   rw[bm,bf]
  have line (i:I):linePow u (fun _=> 0) 1 i=Polynomial.C (u i):=by simp[linePow]
  have cw:wYZ 1 F<=1811:=by
   have h1:wYZ 0 F=0:=uu5.u36 F₀
   have h2:wYZ 1 F<=194:=by
    rw[av]
    apply u9H (by decide:0<wY) fc
    intro e _
    have grade:=unw.u7P wY W_F 1 (by decide) e
    unfold uck.grade at grade
    have room:W_F/(wY-1)<=194:=(Nat.div_le_div_right hW).trans (by decide:20653757/(wY-1)<=194)
    simp only[fc,Polynomial.natDegree_C,zero_add,one_mul]
    clear * - grade room;omega
   exact h2.trans (by decide)
  have hloc_eq (i:I):
    ucz.localized (BinaryIRSProfile.domain i) (linePow u (fun _=> 0) 1 i) fc =
    ∑ e:Jsx wY W_F 1,JQF (Polynomial.C (f_coord e)) *
     udF (Polynomial.C (BinaryIRSProfile.domain i)) (Polynomial.C (u i)) e.1:=by
   rw[line i];rfl
  let f:Model u (fun _=> 0) 1:={
   WF:=W_F,fc:=fc,F:=F,eq:=av,fw:=ao,qz:=cw,
   slope:=aj.trans hdeg,invariant:=cg,
   irreducible:=uu5.irreducible F₀ b9,lifted:=am,
   degree:=ba,quartic:=bj,k:=k,
   ord:=fun i=> (hloc_eq i).symm ▸ (ak i (k i)).1 (hvan i),
   exactOrd:=fun i=> (hloc_eq i).symm ▸
    (ak i (k i)).2 (ukB.uyc (aq i)),
   lower:=(by decide:wY-1<=5242874).trans b7 }
  have qcap:=a7 core f rfl b7 bl T
   (fun P hP=> (hT P hP).1) (fun P hP=> (hT P hP).2.1) (fun P hP=> (hT P hP).2.2) shell
  change T.card*1048574<=8_000_000_000_016_896*1048574+W_F
  omega
 ·by_cases hemp:T.Nonempty
  ·obtain ⟨P₀,hP₀⟩:=hemp
   obtain ⟨c,bt,cq,bo,hδN,hδD,bx,bu,c9,_⟩:=
    uxT.K7O f_coord u k hvan P₀ (hT P₀ hP₀).1 (fits u P₀)
     (hT P₀ hP₀).2.1 (fun i hi=> (Finset.mem_filter.mp hi).2)
     (by rw[← ai];exact (hT P₀ hP₀).2.2) (by rw[← ai];exact ap) hWF_hi
     (by rw[← ai];exact aw) (by rw[← ai];exact hT4)
   have al: ∑ e:Jsx wY W_F 1,cC (Polynomial.C (f_coord e))*ucS e.1=cLiftZ F₀:=by
    rw[← uz7,← ai]
   have ci:(0:ℚ)<(c.δNum:ℚ)/(c.δDen:ℚ):=div_pos (by exact_mod_cast hδN) (by exact_mod_cast hδD)
   have light:=(kYf u c9 le_rfl cq bt bo hWF_lo bx f_coord
    (by rw[al];exact am) (by rw[al,aj,hdeg])
    (by rw[al,ao]) k
    (fun i=> ⟨(ak i (k i)).1 (hvan i),fun _=>
     (ak i (k i)).2 (ukB.uyc (aq i))⟩)
    (ci.trans bu) T (fun P hP=> ⟨(hT P hP).1,(hT P hP).2.1,by rw[← ai];exact (hT P hP).2.2⟩))
   omega
  ·rw[Finset.not_nonempty_iff_eq_empty.mp hemp,Finset.card_empty,zero_mul];exact Nat.zero_le _
private theorem a9 {F₀:Jf9 K}
  (ap:Irreducible F₀) (hd1:1<=F₀.natDegree) (hd3:F₀.natDegree<=3)
  (hW:wdeg wY F₀<=20653757) (aw:JfU F₀≠0)
  (T:Finset (K[X])) (hT: ∀ P∈T,Jsy F₀ P=0):
  T.card<=140:=by
 classical
 have av:1<=wY:=by norm_num[wY]
 have b9: ¬ F₀∣JfU F₀:=by
  rw[Jp0 wY av ap.ne_zero];exact aw
 let dF:=F₀.natDegree
 let dD:=(JfU F₀).natDegree
 have hdD_le:dD<=4:=by
  rw[Polynomial.natDegree_le_iff_coeff_eq_zero];intro k hk
  rw[uhv]
  have bo:F₀.coeff k=0:=Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have bm:F₀.coeff (k-1)=0:=Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  simp only[bo,bm,udD.kds,Polynomial.derivative_zero,ite_self,add_zero]
 let R_el:Jas K:=Polynomial.resultant F₀ (JfU F₀) dF dD
 have ao:R_el≠0:=by
  have am:F₀.IsPrimitive:=ap.isPrimitive (by omega)
  let ι:Jas K →+* FractionRing (Jas K):=algebraMap (Jas K) (FractionRing (Jas K))
  have hι:Function.Injective ι:=IsFractionRing.injective (Jas K) (FractionRing (Jas K))
  have al:Irreducible (F₀.map ι):=am.irreducible_iff_irreducible_map_fraction_map.mp ap
  have aq: ¬ F₀.map ι∣(JfU F₀).map ι:=fun h=>
   b9 (am.dvd_of_fraction_map_dvd_fraction_map h)
  have hcop:IsCoprime (F₀.map ι) ((JfU F₀).map ι):=by
   refine EuclideanDomain.isCoprime_of_dvd (x:=F₀.map ι) (y:=(JfU F₀).map ι) (fun h=> al.ne_zero h.1) ?_
   intro p hp _ hpF hpD
   rcases hpF with ⟨q,hq⟩
   rcases al.isUnit_or_isUnit hq with hu|hqu
   ·exact hp hu
   ·rcases hqu with ⟨u,hu⟩
    exact aq (dvd_trans (⟨(u⁻¹:_),by rw[hq,← hu,mul_assoc,Units.mul_inv,mul_one]⟩:F₀.map ι∣p) hpD)
  intro h0
  have ba:Polynomial.resultant (F₀.map ι) ((JfU F₀).map ι)
    (F₀.map ι).natDegree ((JfU F₀).map ι).natDegree=0:=by
   rw[Polynomial.natDegree_map_eq_of_injective hι,Polynomial.natDegree_map_eq_of_injective hι,
    Polynomial.resultant_map_map]
   change ι R_el=0;rw[h0,map_zero]
  exact Polynomial.resultant_ne_zero _ _ hcop ba
 have aj: ∀ P∈T,R_el.eval P=0:=by
  intro P hP
  have bf:Jsy F₀ P=0:=hT P hP
  have bq:Jsy (JfU F₀) P=0:=by
   rw[kdX,bf,Polynomial.derivative_zero]
  let ψ:Jas K →+* RatFunc K:=(algebraMap (Polynomial K) (RatFunc K)).comp (Polynomial.evalRingHom P)
  have hψ_inj:Function.Injective (algebraMap (Polynomial K) (RatFunc K)):=
   IsFractionRing.injective (Polynomial K) (RatFunc K)
  apply hψ_inj;rw[map_zero]
  change ψ R_el=0
  rw[show ψ R_el=Polynomial.resultant (F₀.map ψ) ((JfU F₀).map ψ) dF dD from
   (Polynomial.resultant_map_map F₀ (JfU F₀) dF dD ψ).symm]
  refine uoN.u7K
   (y:=algebraMap (Polynomial K) (RatFunc K) P.derivative)
   Polynomial.natDegree_map_le Polynomial.natDegree_map_le (by omega) ?_ ?_
  ·have hcomm:(F₀.map ψ).eval (algebraMap (Polynomial K) (RatFunc K) P.derivative) =
     algebraMap (Polynomial K) (RatFunc K) (Jsy F₀ P):=by
    unfold Jsy ψ;rw[← Polynomial.map_map,Polynomial.eval_map_apply]
   simpa [bf] using hcomm
  ·have hcomm:((JfU F₀).map ψ).eval (algebraMap (Polynomial K) (RatFunc K) P.derivative) =
     algebraMap (Polynomial K) (RatFunc K) (Jsy (JfU F₀) P):=by
    unfold Jsy ψ;rw[← Polynomial.map_map,Polynomial.eval_map_apply]
   simpa [bq] using hcomm
 have ak:R_el.natDegree<=140:=by
  have be:wdeg wY (JfU F₀)<=20653757:=by
   have h1:=JoT wY av F₀ aw;omega
  have ai: ∀ (Q:Jf9 K),wdeg wY Q<=20653757-> ∀ k,(Q.coeff k).natDegree<=19:=by
   intro Q hWQ k
   by_cases hk:Q.coeff k=0
   ·simp[hk]
   ·have h1:=ukB.uACg hWQ k
    have h2:=u9I wY (Q.coeff k) hk
    have bl:=h2.trans h1
    have hw:wY=1048575:=rfl;rw[hw] at bl;omega
  unfold R_el Polynomial.resultant
  rw[Matrix.det_apply]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun σ _=> ?_)
  dsimp only[Function.comp_apply]
  have b7: ∀ (u:ℤˣ) (p:Jas K),(u • p).natDegree<=p.natDegree:=fun u p=> by
   rw[Units.smul_def];rcases Int.units_eq_one_or u with rfl|rfl<;>simp
  refine (b7 _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  calc
   ∑ i:Fin (dF+dD),(Polynomial.sylvester F₀ (JfU F₀) dF dD (σ i) i).natDegree
    <= ∑ _i:Fin (dF+dD),19:=by
     apply Finset.sum_le_sum;intro i _
     simp only[Polynomial.sylvester,Matrix.of_apply]
     refine Fin.addCases (fun r=> ?_) (fun r=> ?_) i
     ·simp only[Fin.addCases_left];split_ifs
      ·exact ai _ be _
      ·simp
     ·simp only[Fin.addCases_right];split_ifs
      ·exact ai F₀ hW _
      ·simp
   _=(dF+dD)*19:=by simp
   _<=140:=by omega
 exact (kXQ ao T aj).trans ak
private theorem ab [ProximityPrize.SubmissionBinaryLower.ucl.ExpenseProof69] [ProximityPrize.SubmissionBinaryLower.T60.MoveProof69] (core:ucb.kEc) (u:I->K) (T:Finset (K[X]))
  (hT: ∀ P∈T,P.natDegree<=wY/\A<=(fits u P).card)
  (shell: ∀ P∈T,u58 u P):
  T.card<=24_000_000_000_050_707:=by
 classical
 obtain ⟨Q0,ao,hQ0_deriv,bo,aw,interpolate⟩:=uAQW.zxV u
 have bm: ∀ P∈T,Jsy Q0 P=0:=fun P hP=>
  interpolate P ⟨(hT P hP).1,by rw[← fits_eq u P];exact (hT P hP).2⟩
 let facs:=UniqueFactorizationMonoid.normalizedFactors Q0
 let ak:=facs.filter fun F=> F.natDegree=0
 let ai:=facs.filter fun F=> 1<=F.natDegree
 have b9:facs=ak+ai:=by
  ext F;simp only[ak,ai,Multiset.count_add,Multiset.count_filter]
  by_cases h0:F.natDegree=0
  ·simp[h0]
  ·simp[h0,show 1<=F.natDegree by omega]
 obtain ⟨uQ,cv⟩:=UniqueFactorizationMonoid.prod_normalizedFactors (a:=Q0) ao
 have aj:ak.prod*ai.prod*(uQ:Jf9 K)=Q0:=by
  rw[← Multiset.prod_add,← b9];exact cv
 have ba:ak.prod.natDegree=0:=by
  have bq: ∀ m:Multiset (Jf9 K),(∀ F∈m,F.natDegree=0)->m.prod.natDegree=0:=by
   intro m;induction m using Multiset.induction_on with
   | empty=> intro _;simp
   | cons a s ih=>
     intro h;rw[Multiset.prod_cons]
     exact Nat.eq_zero_of_le_zero (Polynomial.natDegree_mul_le.trans
      (by rw[h a (Multiset.mem_cons_self a s),ih (fun x hx=> h x (Multiset.mem_cons_of_mem hx))]))
  exact bq ak fun F hF=> (Multiset.mem_filter.mp hF).2
 let G0:Jas K:=ak.prod.coeff 0
 have al:ak.prod=Polynomial.C G0:=Polynomial.eq_C_of_natDegree_eq_zero ba
 have b7:G0≠0:=fun h0=> ao (by rw[← aj,al,h0,map_zero,zero_mul,zero_mul])
 have hGcharge:G0.natDegree*1048574<=wdeg wY (Polynomial.C G0):=by
  have h0:(Polynomial.C G0:Jf9 K).coeff 0 ≠ 0:=by
   simpa only [Polynomial.coeff_C_zero] using b7
  have h:=ukB.u3Q
   (le_rfl:wdeg wY (Polynomial.C G0)<=_) 0 h0
  rw [Polynomial.coeff_C_zero] at h
  have g:=u9I wY G0 b7
  rw [zero_mul,add_zero] at h
  exact (Nat.mul_le_mul_left _ (by decide:1048574<=wY)).trans (g.trans h)
 have bl :
     (∑ F∈ai.toFinset,F.natDegree)<=3/\
     G0.natDegree*1048574+(∑ F∈ai.toFinset,wdeg wY F)<=20653757:=by
  have cm:∀ m:Multiset (Jf9 K),m.prod ≠ 0 →
      (∑ F∈m.toFinset,F.natDegree)<=m.prod.natDegree/\
      (∑ F∈m.toFinset,wdeg wY F)<=wdeg wY m.prod:=by
   intro m
   induction m using Multiset.induction_on with
   | empty => simp
   | cons a t ih =>
     rw [Multiset.prod_cons]
     intro ne
     have ha:=left_ne_zero_of_mul ne
     have ht:=right_ne_zero_of_mul ne
     obtain ⟨d,w⟩:=ih ht
     rw [Multiset.toFinset_cons,Polynomial.natDegree_mul ha ht,wdeg_mul wY ha ht]
     by_cases hm:a ∈ t.toFinset
     · rw [Finset.insert_eq_of_mem hm]
       omega
     · rw [Finset.sum_insert hm,Finset.sum_insert hm]
       exact ⟨Nat.add_le_add_left d _,Nat.add_le_add_left w _⟩
  have am:ai.prod≠0:=fun h0=> ao (by rw[← aj,h0,mul_zero,zero_mul])
  have ap:ak.prod≠0:=fun h0=> ao (by rw[← aj,h0,zero_mul,zero_mul])
  obtain ⟨d,w⟩:=cm ai am
  have hd:=bo
  have hw:wdeg wY Q0<=20653757:=aw
  rw [← aj,Polynomial.natDegree_mul (mul_ne_zero ap am) uQ.ne_zero,
      Polynomial.natDegree_mul ap am] at hd
  rw [← aj,wdeg_mul wY (mul_ne_zero ap am) uQ.ne_zero,
      wdeg_mul wY ap am,al] at hw
  omega
 have bf:T ⊆ (T.filter fun P=> G0.eval P=0) ∪
   ai.toFinset.biUnion (fun F0=> T.filter fun P=> Jsy F0 P=0):=by
  intro P hP
  have h0:=bm P hP
  rw[← aj,upN,upN,al] at h0
  have c9:Jsy (uQ:Jf9 K) P≠0:=by
   rcases uQ.isUnit with ⟨v,hv⟩;intro h0'
   have h1:Jsy (1:Jf9 K) P=0:=by
    have hv1:=congrArg (fun q=> Jsy q P) v.mul_inv
    rw[upN,hv,h0',zero_mul] at hv1;exact hv1.symm
   have:Jsy (1:Jf9 K) P=1:=by unfold Jsy;simp
   rw[this] at h1;exact one_ne_zero h1
  have cq:=(mul_eq_zero.mp h0).resolve_right c9
  rcases mul_eq_zero.mp cq with hG|hFprod
  ·exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hP,by simpa [Jsy] using hG⟩)
  ·have hex: ∃ F0∈ai,Jsy F0 P=0:=by
    have bq: ∀ m:Multiset (Jf9 K),Jsy m.prod P=0-> ∃ F0∈m,Jsy F0 P=0:=by
     intro m;induction m using Multiset.induction_on with
     | empty=> intro h;unfold Jsy at h;simp at h
     | cons a s ih=>
       intro h;rw[Multiset.prod_cons,upN] at h
       rcases mul_eq_zero.mp h with ha|hs
       ·exact ⟨a,Multiset.mem_cons_self a s,ha⟩
       ·obtain ⟨F0,bj,cg⟩:=ih hs;exact ⟨F0,Multiset.mem_cons_of_mem bj,cg⟩
    exact bq ai hFprod
   obtain ⟨F0,bj,cg⟩:=hex
   exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨F0,Multiset.mem_toFinset.mpr bj,
    Finset.mem_filter.mpr ⟨hP,cg⟩⟩)
 have be: ∀ F0∈ai.toFinset,
   (T.filter fun P=> Jsy F0 P=0).card*1048574<=
     8_000_000_000_016_896*1048574*F0.natDegree+wdeg wY F0:=by
  intro F0 bj
  have aq:F0∈ai:=Multiset.mem_toFinset.mp bj
  have av:Irreducible F0:=UniqueFactorizationMonoid.irreducible_of_normalized_factor F0 (Multiset.mem_filter.mp aq).1
  have bt:1<=F0.natDegree:=(Multiset.mem_filter.mp aq).2
  have cj:F0∣Q0:=UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (Multiset.mem_filter.mp aq).1
  rcases cj with ⟨Q',hQ'⟩
  have hQ'_ne:Q'≠0:=fun h0=> ao (by rw[hQ',h0,mul_zero])
  have cs:F0.natDegree<=3:=by
   have h:=Polynomial.natDegree_mul av.ne_zero hQ'_ne;rw[← hQ'] at h;omega
  have bu:wdeg wY F0<=20653757:=by
   have h:=wdeg_mul wY av.ne_zero hQ'_ne;rw[← hQ'] at h
   change wdeg wY Q0<=20653757 at aw;omega
  let U:=T.filter fun P=> Jsy F0 P=0
  have hU: ∀ P∈U,P.natDegree<=wY/\A<=(fits u P).card/\Jsy F0 P=0:=fun P hP=>
   ⟨(hT P (Finset.mem_filter.mp hP).1).1,(hT P (Finset.mem_filter.mp hP).1).2,(Finset.mem_filter.mp hP).2⟩
  by_cases hDF:JfU F0≠0
  ·have hc:=a9 av bt cs bu hDF U (fun P hP=> (hU P hP).2.2)
   exact (Nat.mul_le_mul_right 1048574 hc).trans
    ((by decide:140*1048574<=8_000_000_000_016_896*1048574).trans
    ((Nat.le_mul_of_pos_right _ bt).trans (Nat.le_add_right _ _)))
  ·push Not at hDF
   rcases (show F0.natDegree=1\/F0.natDegree=2\/F0.natDegree=3 by omega) with hd|hd|hd
   ·rw[hd,mul_one]
    exact a8 core u F0 av hDF hd bu U hU (fun P hP=> shell P (Finset.mem_filter.mp hP).1)
   ·have hc:=kYl u F0 av hDF hd (bu.trans (by decide)) U hU
    exact (Nat.mul_le_mul_right 1048574 hc).trans
     ((by decide:1500000000050*1048574<=8_000_000_000_016_896*1048574).trans
     ((Nat.le_mul_of_pos_right _ bt).trans (Nat.le_add_right _ _)))
   ·have hc:=kYk u F0 av hDF hd (bu.trans (by decide)) U hU
    exact (Nat.mul_le_mul_right 1048574 hc).trans
     ((by decide:50000000016*1048574<=8_000_000_000_016_896*1048574).trans
     ((Nat.le_mul_of_pos_right _ bt).trans (Nat.le_add_right _ _)))
 have bx:(T.filter fun P=> G0.eval P=0).card<=G0.natDegree:=
  kXQ b7 _ (fun P hP=> (Finset.mem_filter.mp hP).2)
 have total:=(Finset.card_le_card bf).trans
   ((Finset.card_union_le _ _).trans (Nat.add_le_add bx Finset.card_biUnion_le))
 have paid:=Finset.sum_le_sum be
 rw [← Finset.sum_mul,Finset.sum_add_distrib,← Finset.mul_sum] at paid
 obtain ⟨deg,weight⟩:=bl
 omega
theorem zxX [ProximityPrize.SubmissionBinaryLower.ucl.ExpenseProof69] [ProximityPrize.SubmissionBinaryLower.T60.MoveProof69] (core:ucb.kEc):
  uAQW.ScalarListBound 24_000_000_000_053_928:=by
 intro u S agrees
 classical
 let low:=S.filter fun P=> u58 u P
 let high:=S.filter fun P=> ¬ u58 u P
 have upper:high.card<=3221:=kYi u high
  (fun P hP=> (agrees P (Finset.mem_filter.mp hP).1).1)
  (fun P hP=> Nat.le_of_not_gt (Finset.mem_filter.mp hP).2)
 have lower:low.card<=24_000_000_000_050_707:=ab core u low
  (fun P hP=> ⟨(agrees P (Finset.mem_filter.mp hP).1).1,by
   rw[fits_eq u P];exact (agrees P (Finset.mem_filter.mp hP).1).2⟩)
  (fun P hP=> (Finset.mem_filter.mp hP).2)
 have cover:S ⊆ low ∪ high:=by
  intro P hP
  by_cases h:u58 u P
  ·exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hP,h⟩)
  ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hP,h⟩)
 have tot:=(Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add lower upper))
 omega
theorem zxY [ProximityPrize.SubmissionBinaryLower.ucl.ExpenseProof69] [ProximityPrize.SubmissionBinaryLower.T60.MoveProof69] (core:ucb.kEc):
  uAnq.ScalarListBound 24_000_000_000_053_928:=by
 intro u S agrees
 apply zxX core u S
 intro P hP
 exact ⟨(agrees P hP).1,
  (show uAQW.agreement<=uzr.agreement by decide).trans (agrees P hP).2⟩
end ProximityPrize.SubmissionBinaryLower.uAns
end
namespace ProximityPrize.SubmissionBinaryLower.uBQ2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 1200000
theorem uDAa [ProximityPrize.SubmissionBinaryLower.ucl.ExpenseProof69] [ProximityPrize.SubmissionBinaryLower.T60.MoveProof69] (cls:ucb.kEe):ProtocolClaim 6475 79392383 268435456:=by
 have core:ucb.kEc:=ucb.Kaf cls
 have ak:uACw.kFP 9_000_000_000_000_000_000:=by
  intro u₀ u₁ F hirr hD hdeg hf1 hW hZ S P Az hP hmatch hvan
  exact uAnr.quadratic u₀ u₁ F hirr hD hdeg hf1 (hW.trans (by decide)) hZ S P Az hP hmatch hvan
 have aj:uACw.kFR 50_000_100_000_000_000:=by
  intro u₀ u₁ F hirr hD hdeg hW hZ
  exact up5.cubic u₀ u₁ F hirr hD hdeg (hW.trans (by decide)) hZ
 obtain ⟨mcaCap,ai,al⟩:=uAYS.kFS
  (uAnp.KdX core) ak aj
  (by decide) (by decide)
  (by decide +kernel:uAYS.kFQ
   6_140_000_000_000_000_000 12_280_000_000_000_000_000
   9_000_000_000_000_000_000 50_000_100_000_000_000+24_000_000_000_053_928<=2^64)
 exact uAnq.kVN
  (mcaCap:=mcaCap) (listCap:=24_000_000_000_053_928)
  (by omega) ai al (uAns.zxY core)

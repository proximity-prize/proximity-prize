import ProximityPrize.SubmissionBinaryLower.PayBypass69
import ProximityPrize.SubmissionBinaryLower.GroupOfScalarListDeg23_6410
import ProximityPrize.SubmissionBinaryLower.GroupOfLargeScalar6430
import ProximityPrize.SubmissionBinaryLower.PurePricing6430
import ProximityPrize.SubmissionBinaryLower.RatioFit69
import ProximityPrize.SubmissionBinaryLower.RatioPrice69
import ProximityPrize.Benchmark.BinaryTargetLower
import ProximityPrize.SubmissionBinaryLower.ScalarTickets65
set_option Elab.async false
set_option linter.all false
section
/-! The scalar specialization of the Large Iae. The height bound
and ACC-SP proof are adapted from `ScalarListHelpers6410`. -/
namespace ProximityPrize.SubmissionBinaryLower.upB
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucq ucZ ucK
open udD (VJ AtI umT)
open ubx (A udz)
open uu6 (AGy)
open ueK (yY uqz leading B4r usK ura)
open scoped Classical
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
private theorem uq6 {u:I→K} {AFP:Wa K}
  (f:Model u (fun _=>0) 1) (lift:f.F=AtI AFP):
  UT 1 f.F≤5:=by
 have zero:wYZ 0 f.F=0:=by rw[lift];exact uu5.u36 AFP
 have coeff:∀ k j i,(((f.F.coeff k).coeff j).coeff i).natDegree≤0:=
  unG zero.le
 rw[ujW]
 intro k j i UA
 have hkj:f.F.coeff k≠0:=fun h0=>UA (by simp[h0])
 have hk:k≤1:=(Polynomial.le_natDegree_of_ne_zero hkj).trans f.slope.le
 have hja:(f.F.coeff k).coeff j≠0:=fun h0=>UA (by simp[h0])
 have hj:j≤5:=(Polynomial.le_natDegree_of_ne_zero hja).trans (f.degree k)
 have DQS:=coeff k j i
 have h4:k=1→j≤4:=by
  intro hk1;subst hk1
  exact (Polynomial.le_natDegree_of_ne_zero hja).trans f.Uu.le
 rcases (show k=0∨k=1 by omega) with rfl | rfl
 ·omega
 ·have:=h4 rfl;omega
private theorem u2v {u:I→K} {AFP:Wa K} (f:Model u (fun _=>0) 1)
  (lift:f.F=AtI AFP) (i:I) (h3:f.k i=3)
  (P:K[X]) (root:ABm AFP P=0):P.eval (BinaryIRSProfile.domain i)=u i:=by
 have hex:yY f i:=uqz f i h3
 have UA:leading f i≠0:=B4r f i hex
 have AOH:(leading f i).natDegree≤106*1:=
  usK f ((uq6 f lift).trans (by decide)) i
 have hlt:(leading f i).roots.toFinset.card<Fintype.card K:=by
  rw[BF64.card_ext3]
  exact ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans AOH)).trans_lt (by norm_num)
 obtain ⟨z,hz⟩:∃ z:K,z ∉ (leading f i).roots.toFinset:=by
  by_contra A3f;push Not at A3f
  have:=Finset.card_le_card (show (Finset.univ:Finset K) ⊆ (leading f i).roots.toFinset from fun x _=>A3f x)
  rw[Finset.card_univ] at this;omega
 have EZu:(leading f i).eval z≠0:=fun h0=>
  hz (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots UA).mpr h0))
 have Amv:ABm (ZG f.F z) P=0:=by rw[lift,umT];exact root
 simpa using ura f i h3 z EZu P Amv
theorem uzN {u:I→K} {AFP:Wa K}
  (f:Model u (fun _=>0) 1) (lift:f.F=AtI AFP)
  (lo:5242874≤f.WF) (hi:f.WF<5872020)
  (charge:uc1.charge f<289413)
  (S:Finset (K[X]))
  (deg:∀ P∈S,P.natDegree≤wY)
  (many:∀ P∈S,A≤(AGy u P).card)
  (roots:∀ P∈S,ABm AFP P=0)
  (hl:5242874≤f.WF) (hu:f.WF<5872020)
  (low:ACq f.k 0+ACq f.k 1≤302740)
  (Ask:428600+0*ACq f.k 3≤
   f.WF-5242874+4*ACq f.k 0+2*ACq f.k 1)
  (O1:∀ P∈S,((55638-(ACq f.k 3:ℤ)/40-((min 16800 (((f.WF-5242874+4*ACq f.k 0+2*ACq f.k 1)-428600)/5):ℕ):ℤ))-(ACq f.k 3:ℤ)/3)≤VJ f.WF f.k (AGy u P)+(((AGy u P).card-1476660:ℕ):ℤ)):
  S.card≤4147:=by
 by_cases nonempty:S.Nonempty
 ·obtain ⟨lN,CMe⟩:=nonempty
  have ACC (P:K[X]) (hP:P∈S) (i:I) (h:f.k i=3):i∈AGy u P:=
   Finset.mem_filter.mpr ⟨Finset.mem_univ _,u2v f lift i h P (roots P hP)⟩
  obtain ⟨Q,E,cert⟩:=Bx1 (Or.inl rfl) f lo hi hl hu
   ((uq6 f lift).trans (by decide)) charge low Ask
  have Adi (z:K) (hz:z ∉ E) (P:K[X]) (hP:P∈S):
    BCHKSSubstitutionVanish.triEval Q z P=0:=by
   have onF:ABm (ZG f.F z) P=0:=by
    rw[lift,umT]
    exact roots P hP
   exact cert.roots z hz P (AGy u P) (deg P hP) onF
    (fun i=>by rw[udz];simp[AGy]) (many P hP) (ACC P hP) (O1 P hP)
  have vK:E.card+12452345*1<Fintype.card K:=by
   rw[BF64.card_ext3]
   have he:=cert.BO0
   norm_num at he ⊢
   omega
  exact (uzo.count Q cert.nonzero _ cert.AAq E vK S Adi).trans cert.degree
 ·rw[Finset.not_nonempty_iff_eq_empty.mp nonempty,Finset.card_empty]
  exact Nat.zero_le _
end ProximityPrize.SubmissionBinaryLower.upB
end
section
/-! The first scalar interpolant from the 64.19 scalar assembly,specialized
to BAu 1,477,860 and weight 20,653,757 (three AN3 dimensions). -/
namespace ProximityPrize.SubmissionBinaryLower.uAQW
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
abbrev BAu:ℕ:=1476660
abbrev weight:ℕ:=20653757
def LTC (u:I→K) (P:K[X]):Prop:=
 P.natDegree≤wY∧
  BAu≤(Finset.univ.filter fun i:I=>P.eval (BinaryIRSProfile.domain i)=u i).card
def GRV (Kw:ℕ):Prop:=
 ∀ (u:I→K) (T:Finset (K[X])),(∀ P∈T,LTC u P)→T.card≤Kw
theorem SkX:
  2097152*Qc 7 3<udw wY weight 3:=by
 have hr:Qc 7 3=158:=by
  unfold Qc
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
theorem SkW (u:I→K):
  ∃ Q:Wa K,Q≠0∧ADM Q=0∧Q.natDegree≤3∧AAE wY Q≤weight∧
   ∀ P:K[X],LTC u P→ABm Q P=0:=by
 classical
 have A5i:Fintype.card I*Qc 7 3*(0+1)+0*CLu wY weight 3<
   udw wY weight 3*(0+1):=by
  have AeP:Fintype.card I=2097152:=BinaryIRSProfile.card_index
  have h0:0*CLu wY weight 3=0:=Nat.zero_mul _
  have h1:(0:ℕ)+1=1:=rfl
  rw[AeP,h0,h1,Nat.add_zero,Nat.mul_one,Nat.mul_one]
  exact SkX
 obtain ⟨Qz,q_coord,hQz_eq,hQz_ne,_,hQz_deg,hQz_wdeg,hQz_wYZ,_,hQz_van⟩:=
  SCR BinaryIRSProfile.domain (fun i=>Polynomial.C (u i))
   (dy:=0) (wY:=wY) (W0:=weight) (s0:=3) (m0:=7) (AXI:=0)
   (by norm_num[wY]) (fun _=>by simp) (by simp) A5i
 let Q0:Wa K:=ZG Qz 0
 have K2:Q0≠0:=by
  intro h0;apply hQz_ne
  apply Polynomial.ext;intro k;apply Polynomial.ext;intro j;apply Polynomial.ext;intro i
  have DQS:(((Qz.coeff k).coeff j).coeff i).natDegree=0:=
   Nat.eq_zero_of_le_zero (unG hQz_wYZ k j i)
  have hC:=Polynomial.eq_C_of_natDegree_eq_zero DQS
  have Hrz:(((Qz.coeff k).coeff j).coeff i).eval 0=0:=by
   have h1:=congrArg (fun Q:Wa K=>((Q.coeff k).coeff j).coeff i) h0
   simpa [Q0,ZG] using h1
  rw[hC,Polynomial.eval_C] at Hrz
  rw[hC,Hrz,map_zero,Polynomial.coeff_zero,Polynomial.coeff_zero,Polynomial.coeff_zero]
 have K6:Q0.natDegree≤3:=Polynomial.natDegree_map_le.trans hQz_deg
 have K4:AAE wY Q0≤weight:=by
  rw[ug4]
  intro k j i hnz
  have CZO:((Qz.coeff k).coeff j).coeff i≠0:=
   fun h=>hnz (by simp[Q0,ZG,h])
  exact (ug4 wY weight Qz).mp hQz_wdeg k j i CZO
 let term (e:UK wY weight 3):Wa K:=
  cC ((q_coord e).eval 0)*ucS e.1
 have ACa:Q0=∑ e,term e:=by
  dsimp only[Q0]
  rw[hQz_eq]
  unfold ZG
  rw[Polynomial.map_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw[Polynomial.map_mul]
  exact congrArg₂ (·*·) (utc (q_coord e) 0)
   (utd e.1 0)
 have K7:ADM Q0=0:=by
  have hz (U:Finset (UK wY weight 3)):ADM (∑ e∈U,term e)=0:=by
   induction U using Finset.induction_on with
   | empty=>ext k j i;simp[uhv,ATa]
   | insert e U he ih=>
    rw[Finset.sum_insert he,u37,ih]
    simp[term,urS,IBA,Jla]
  rw[ACa]
  exact hz Finset.univ
 refine ⟨Q0,K2,K7,K6,K4,?_⟩
 intro P hP
 obtain ⟨Azg,hPcard⟩:=hP
 dsimp only[Q0]
 rw[hQz_eq]
 refine Mxj BinaryIRSProfile.domain (fun i=>Polynomial.C (u i))
  (A:=BAu)
  (by norm_num[wY]) (by norm_num[weight,BAu]) q_coord hQz_van 0 P Azg
  (Finset.univ.filter fun i:I=>P.eval (BinaryIRSProfile.domain i)=u i) hPcard ?_
 intro i hi
 simpa [Polynomial.eval_C] using (Finset.mem_filter.mp hi).2
end ProximityPrize.SubmissionBinaryLower.uAQW
end
section
section
/-! Scalar list assembly Lcz on the 64.19 scalar proof. The Uu branch
uses the 64.30 alphabet and O1 payments,with oI pricing as an argument. -/
namespace ProximityPrize.SubmissionBinaryLower.uAns
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucq ukp ucZ ucK
open ubx (A Tg udz)
open udD (VJ AtI umT G1i G1j
 uz7 u9I Jmk)
open uu6 (AGy)
open udj (three)
open uACx
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 8000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
private theorem K8 (u:I→K) (P:K[X]) [DecidablePred fun i:I=>P.eval (BinaryIRSProfile.domain i)=u i]:
  AGy u P=Finset.univ.filter fun i:I=>P.eval (BinaryIRSProfile.domain i)=u i:=by
 ext i;simp[AGy]
private theorem Lw [ProximityPrize.SubmissionBinaryLower.ucl.CLh] [ProximityPrize.SubmissionBinaryLower.T60.CiH] (core:ucb.DY3)
  {u:I→K} {AFP:Wa K}
  (f:Model u (fun _=>0) 1) (lift:f.F=AtI AFP)
  (lo:5242874≤f.WF) (Lg:(f.WF:ℚ)/(wY:ℚ)<28/5)
  (S:Finset (K[X]))
  (deg:∀ P∈S,P.natDegree≤wY)
  (many:∀ P∈S,A≤(AGy u P).card)
  (roots:∀ P∈S,ABm AFP P=0)
  (shell:∀ P∈S,u58 u P):
  S.card≤8_000_000_000_016_901:=by
 classical
 by_cases bigCharge:578826≤ujq.Epk f
 ·exact (uAYT.SLA f lift bigCharge S deg many roots).trans (by decide)
 have charge:uc1.charge f<289413:=by
  unfold uc1.charge ujq.Epk at*
  omega
 have hi:f.WF<5872020:=by
  have hw:(0:ℚ)<(wY:ℚ):=by norm_num[wY]
  have hmul:(f.WF:ℚ)*5<28*(wY:ℚ):=
   (div_lt_div_iff₀ hw (by norm_num:(0:ℚ)<5)).mp Lg
  have BHX:f.WF*5<28*wY:=by exact_mod_cast hmul
  norm_num[wY] at BHX
  omega
 let DKT:Prop:=541200≤f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1
 let Cjg:Prop:=428600≤f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1
 let threshold:ℤ:=if Cjg then ((if DKT then (46016-((min 8300 (3*((f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1)-541200)/10):ℕ):ℤ)-(ucg.count f.k 3:ℤ)/204) else (55638-(ucg.count f.k 3:ℤ)/40-((min 16800 (((f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1)-428600)/5):ℕ):ℤ)))-(ucg.count f.k 3:ℤ)/3) else (if ul9.Cw6 f.WF f.k then 82995 else 92900)
 have gt:threshold≤(if ul9.Cw6 f.WF f.k then 82995 else 92900):=by
  unfold threshold
  by_cases hu:Cjg
  ·rw [if_pos hu]
   have bound (a b c:ℕ):
     (if DKT then (46016-(a:ℤ)-(c:ℤ)/204) else (55638-(c:ℤ)/40-(b:ℤ)))-(c:ℤ)/3≤55638:=by
    split<;>omega
   refine le_trans (bound _ _ _) ?_
   split<;>decide
  ·rw [if_neg hu]
 let ZU:=S.filter fun P=>threshold≤VJ f.WF f.k (AGy u P)+(if Cjg then (((AGy u P).card-1476660:ℕ):ℤ) else 0)
 let small:=S.filter fun P=>VJ f.WF f.k (AGy u P)+(if Cjg then (((AGy u P).card-1476660:ℕ):ℤ) else 0)<threshold
 have LHU:ZU.card≤16899:=by
  by_cases hu:Cjg
  ·by_cases hv:DKT
   ·have Ask:541200+0*usg.ACq f.k 3≤
      f.WF-5242874+4*usg.ACq f.k 0+2*usg.ACq f.k 1:=by
     simpa only [DKT,ucg.count,usg.ACq,zero_mul,Nat.add_zero] using hv
    exact (usg.uzN f lift lo hi charge ZU
     (fun P hP=>deg P (Finset.mem_filter.mp hP).1)
     (fun P hP=>many P (Finset.mem_filter.mp hP).1)
     (fun P hP=>roots P (Finset.mem_filter.mp hP).1)
     (by omega) (by omega) Ask (fun P hP=>by simpa only [threshold,if_pos hu,if_pos hv,show usg.ACq=ucg.count from rfl] using (Finset.mem_filter.mp hP).2)).trans (by decide)
   ·have Ask:428600+0*upB.ACq f.k 3≤
      f.WF-5242874+4*upB.ACq f.k 0+2*upB.ACq f.k 1:=by
     simpa only [Cjg,ucg.count,upB.ACq,zero_mul,Nat.add_zero] using hu
    exact (upB.uzN f lift lo hi charge ZU
     (fun P hP=>deg P (Finset.mem_filter.mp hP).1)
     (fun P hP=>many P (Finset.mem_filter.mp hP).1)
     (fun P hP=>roots P (Finset.mem_filter.mp hP).1)
     (by omega) (by omega) (by have z:=lt_of_not_ge hv;change _<541200 at z;unfold upB.ACq;unfold ucg.count at z;omega) Ask (fun P hP=>by simpa only [threshold,if_pos hu,if_neg hv,show upB.ACq=ucg.count from rfl] using (Finset.mem_filter.mp hP).2)).trans (by decide)
  exact (uAQV.uzN f lift lo hi charge ZU
    (fun P hP=>deg P (Finset.mem_filter.mp hP).1)
    (fun P hP=>many P (Finset.mem_filter.mp hP).1)
    (fun P hP=>roots P (Finset.mem_filter.mp hP).1)
    (fun P hP=>by simpa only [threshold,if_neg hu,add_zero] using (Finset.mem_filter.mp hP).2)).trans (by decide)
 have LHr:small.card≤8_000_000_000_000_001:=
  Sxh core f lift lo hi charge small
   (fun P hP=>deg P (Finset.mem_filter.mp hP).1)
   (fun P hP=>many P (Finset.mem_filter.mp hP).1)
   (fun P hP=>roots P (Finset.mem_filter.mp hP).1)
   (fun P hP=>by
    have raw:=lt_of_lt_of_le (Finset.mem_filter.mp hP).2 gt
    have pos:0≤(if Cjg then (((AGy u P).card-1476660:ℕ):ℤ) else 0):=by split<;>positivity
    exact lt_of_le_of_lt (le_add_of_nonneg_right pos) raw)
   (fun hu P hP=>by
    have hu':Cjg:=hu
    simpa only [threshold,if_pos hu',DKT] using (Finset.mem_filter.mp hP).2)
   (fun P hP=>shell P (Finset.mem_filter.mp hP).1)
 have cover:S ⊆ ZU ∪ small:=by
  intro P hP
  rcases lt_or_ge (VJ f.WF f.k (AGy u P)+(if Cjg then (((AGy u P).card-1476660:ℕ):ℤ) else 0)) threshold with O1 | O1
  ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hP,O1⟩)
  ·exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hP,O1⟩)
 exact (Finset.card_le_card cover).trans
  ((Finset.card_union_le _ _).trans ((Nat.add_le_add LHU LHr).trans (by decide)))
private theorem Lx [ProximityPrize.SubmissionBinaryLower.ucl.CLh] [ProximityPrize.SubmissionBinaryLower.T60.CiH] (core:ucb.DY3) (u:I→K) (AFP:Wa K)
  (ADE:Irreducible AFP) (hD:ADM AFP=0)
  (AOH:AFP.natDegree=1) (hW:AAE wY AFP≤20653757)
  (T:Finset (K[X]))
  (hT:∀ P∈T,P.natDegree≤wY∧A≤(AGy u P).card∧ABm AFP P=0)
  (shell:∀ P∈T,u58 u P):
  T.card*1048574≤8_000_000_000_016_896*1048574+AAE wY AFP:=by
 classical
 let Mg:=AAE wY AFP
 have ByD:(Mg:ℚ)/(wY:ℚ)≤uxT.CeM:=by
  rw[div_le_iff₀ (by decide:(0:ℚ)<wY)]
  have h:(Mg:ℚ)≤20653757:=by exact_mod_cast hW
  norm_num[wY,uxT.CeM];linarith
 obtain ⟨WZ,hF0_eq,_⟩:=
  (upr (wY:=wY) (W:=Mg) (s:=1) (by norm_num[wY]) AFP).mp ⟨hD,le_of_eq AOH,le_rfl⟩
 have A92:AFP.coeff 1≠0:=by
  rw[← AOH,Polynomial.coeff_natDegree];exact Polynomial.leadingCoeff_ne_zero.mpr ADE.ne_zero
 have ARc:1*(wY-1)≤Mg:=by
  have:=ukB.u3Q (le_rfl:AAE wY AFP≤Mg) 1 A92;omega
 let Loc (i:I):AHu K:=
  ∑ e:UK wY Mg 1,YS (WZ e)*udF (BinaryIRSProfile.domain i) (u i) e.1
 have Cxm:∀ i:I,Loc i≠0:=fun i=>
  ukB.u4m (BinaryIRSProfile.domain i) (u i) WZ (hF0_eq ▸ ADE.ne_zero)
 let k:I→ℕ:=fun i=>ukB.C57 (Loc i)
 have Amv:∀ i,AHM (Loc i) (k i):=fun i=>ukB.u5r (Cxm i)
 have Ep7:(AtI AFP).natDegree=AFP.natDegree:=G1i AFP
 have Fl3:=uzn.u7W (uu5.irreducible AFP ADE) (by rw[Ep7];omega)
 have GS4:AAE wY (AtI AFP)=Mg:=G1j
 have EW6:=fun i r=>M08 (Mg:=Mg) (d:=1) u WZ i r
 have L6:2≤(AFP.coeff 1).natDegree→
   Polynomial.resultant (AFP.coeff 0) (AFP.coeff 1) (AFP.coeff 0).natDegree (AFP.coeff 1).natDegree≠0:=by
  intro h2
  have LI:1≤((AtI AFP).coeff 1).natDegree:=by
   have:((AtI AFP).coeff 1).natDegree=(AFP.coeff 1).natDegree:=by
    unfold AtI;simp only[Polynomial.coeff_map]
    exact Polynomial.natDegree_map_eq_of_injective (Polynomial.map_injective _ Polynomial.C_injective) _
   omega
  have ⟨_,_,hresZ⟩:=ukB.u06 (AtI AFP) Fl3 (by rw[Ep7,AOH]) LI
  intro h0;apply hresZ
  have Clf:Polynomial.resultant ((AtI AFP).coeff 0) ((AtI AFP).coeff 1)
    ((AtI AFP).coeff 0).natDegree ((AtI AFP).coeff 1).natDegree=
    (Polynomial.resultant (AFP.coeff 0) (AFP.coeff 1) (AFP.coeff 0).natDegree (AFP.coeff 1).natDegree).map Polynomial.C:=by
   have Lo:((AtI AFP).coeff 0).natDegree=(AFP.coeff 0).natDegree:=by
    unfold AtI;simp only[Polynomial.coeff_map]
    exact Polynomial.natDegree_map_eq_of_injective (Polynomial.map_injective _ Polynomial.C_injective) _
   have Lq:((AtI AFP).coeff 1).natDegree=(AFP.coeff 1).natDegree:=by
    unfold AtI;simp only[Polynomial.coeff_map]
    exact Polynomial.natDegree_map_eq_of_injective (Polynomial.map_injective _ Polynomial.C_injective) _
   have hc0:(AtI AFP).coeff 0=(AFP.coeff 0).map (Polynomial.mapRingHom Polynomial.C):=by
    unfold AtI;simp only[Polynomial.coeff_map,Polynomial.coe_mapRingHom]
   have hc1:(AtI AFP).coeff 1=(AFP.coeff 1).map (Polynomial.mapRingHom Polynomial.C):=by
    unfold AtI;simp only[Polynomial.coeff_map,Polynomial.coe_mapRingHom]
   rw[Lo,Lq,hc0,hc1]
   exact Polynomial.resultant_map_map (AFP.coeff 0) (AFP.coeff 1)
    (AFP.coeff 0).natDegree (AFP.coeff 1).natDegree (Polynomial.mapRingHom Polynomial.C)
  rw[Clf,h0,Polynomial.map_zero]
 by_cases hT4:(AFP.coeff 1).natDegree=4∧(AFP.coeff 0).natDegree≤5∧(Mg:ℚ)/(wY:ℚ)<28/5
 ·obtain ⟨hd1_4,hd0_5,hWF_28⟩:=hT4
  have K9:5242874≤Mg:=by
   have hw1:Arr wY (AFP.coeff 1)+(wY-1)≤Mg:=by
    simpa only [one_mul] using ukB.u3Q (le_rfl:AAE wY AFP≤Mg) 1 A92
   have h1:=u9I wY (AFP.coeff 1) A92
   rw[hd1_4] at h1
   have hw:wY=1048575:=rfl;rw[hw] at hw1 h1;omega
  let fc:UK wY Mg 1→K[X]:=fun e=>Polynomial.C (WZ e)
  let F:Wa K[X]:=AtI AFP
  have CjI:F=∑ e,cC (fc e)*ucS e.1:=by rw[← uz7,← hF0_eq]
  have hinv:ADM F=0:=by
   apply ((upr (wY:=wY) (W:=Mg) (s:=1) (by decide) F).mpr ?_).1
   refine ⟨fc,CjI,?_⟩
   intro c hc;funext e
   rw[← uck.EGl (by decide:0<wY) c e,← hc,CjI,
    uck.EGl (by decide:0<wY)]
  have Iey:∀ j,(F.coeff j).natDegree≤5:=by
   intro j
   have hcj:(F.coeff j).natDegree=(AFP.coeff j).natDegree:=by
    unfold F AtI;simp only[Polynomial.coeff_map]
    exact Polynomial.natDegree_map_eq_of_injective (Polynomial.map_injective _ Polynomial.C_injective) _
   rw[hcj]
   rcases (show j=0∨j=1∨2≤j by omega) with rfl | rfl | hj2
   ·exact hd0_5
   ·omega
   ·rw[Polynomial.coeff_eq_zero_of_natDegree_lt (by omega:AFP.natDegree<j)];simp
  have Fo3:(F.coeff 1).natDegree=4:=by
   have hcj:(F.coeff 1).natDegree=(AFP.coeff 1).natDegree:=by
    unfold F AtI;simp only[Polynomial.coeff_map]
    exact Polynomial.natDegree_map_eq_of_injective (Polynomial.map_injective _ Polynomial.C_injective) _
   rw[hcj,hd1_4]
  have line (i:I):Tg u (fun _=>0) 1 i=Polynomial.C (u i):=by simp[Tg]
  have hqz:wYZ 1 F≤1811:=by
   have h1:wYZ 0 F=0:=uu5.u36 AFP
   have h2:wYZ 1 F≤194:=by
    rw[CjI]
    apply u9H (by decide:0<wY) fc
    intro e _
    have ABY:=unw.u7P wY Mg 1 (by decide) e
    unfold uck.ABY at ABY
    have vK:Mg/(wY-1)≤194:=(Nat.div_le_div_right hW).trans (by decide:20653757/(wY-1)≤194)
    simp only[fc,Polynomial.natDegree_C,zero_add,one_mul]
    clear * - ABY vK;omega
   exact h2.trans (by decide)
  have hloc_eq (i:I):
    ucz.localized (BinaryIRSProfile.domain i) (Tg u (fun _=>0) 1 i) fc=
    ∑ e:UK wY Mg 1,YS (Polynomial.C (WZ e))*
     udF (Polynomial.C (BinaryIRSProfile.domain i)) (Polynomial.C (u i)) e.1:=by
   rw[line i];rfl
  let f:Model u (fun _=>0) 1:={
   WF:=Mg,fc:=fc,F:=F,eq:=CjI,fw:=GS4,qz:=hqz,
   slope:=Ep7.trans AOH,invariant:=hinv,
   irreducible:=uu5.irreducible AFP ADE,BCh:=Fl3,
   degree:=Iey,Uu:=Fo3,k:=k,
   ord:=fun i=>(hloc_eq i).symm ▸ (EW6 i (k i)).1 (Amv i),
   ATb:=fun i=>(hloc_eq i).symm ▸
    (EW6 i (k i)).2 (ukB.uyc (Cxm i)),
   lower:=(by decide:wY-1≤5242874).trans K9}
  have AjB:=Lw core f rfl K9 hWF_28 T
   (fun P hP=>(hT P hP).1) (fun P hP=>(hT P hP).2.1) (fun P hP=>(hT P hP).2.2) shell
  --A Uu leading coefficient reserves Bst units of weight.
  change T.card*1048574≤8_000_000_000_016_896*1048574+Mg
  omega
 ·by_cases DeR:T.Nonempty
  ·obtain ⟨lN,CMe⟩:=DeR
   obtain ⟨c,BF6,hs1,Bu3,hδN,DIi,Av9,A5i,hchk1,_⟩:=
    uxT.M6A WZ u k Amv lN (hT lN CMe).1 (AGy u lN)
     (hT lN CMe).2.1 (fun i hi=>(Finset.mem_filter.mp hi).2)
     (by rw[← hF0_eq];exact (hT lN CMe).2.2) (by rw[← hF0_eq];exact A92) ByD
     (by rw[← hF0_eq];exact L6) (by rw[← hF0_eq];exact hT4)
   have FFf:∑ e:UK wY Mg 1,cC (Polynomial.C (WZ e))*ucS e.1=AtI AFP:=by
    rw[← uz7,← hF0_eq]
   have AGG:(0:ℚ)<(c.Agy:ℚ)/(c.AYm:ℚ):=div_pos (by exact_mod_cast hδN) (by exact_mod_cast DIi)
   have At3:=(MuK u hchk1 le_rfl hs1 BF6 Bu3 ARc Av9 WZ
    (by rw[FFf];exact Fl3) (by rw[FFf,Ep7,AOH])
    (by rw[FFf,GS4]) k
    (fun i=>⟨(EW6 i (k i)).1 (Amv i),fun _=>
     (EW6 i (k i)).2 (ukB.uyc (Cxm i))⟩)
    (AGG.trans A5i) T (fun P hP=>⟨(hT P hP).1,(hT P hP).2.1,by rw[← hF0_eq];exact (hT P hP).2.2⟩))
   omega
  ·rw[Finset.not_nonempty_iff_eq_empty.mp DeR,Finset.card_empty,zero_mul];exact Nat.zero_le _
private theorem Ls {AFP:Wa K}
  (ADE:Irreducible AFP) (hd1:1≤AFP.natDegree) (L5:AFP.natDegree≤3)
  (hW:AAE wY AFP≤20653757) (Ed5:ADM AFP≠0)
  (T:Finset (K[X])) (hT:∀ P∈T,ABm AFP P=0):
  T.card≤140:=by
 classical
 have B6k:1≤wY:=by norm_num[wY]
 have CDI:¬ AFP∣ADM AFP:=by
  rw[Jmg wY B6k ADE.ne_zero];exact Ed5
 let dF:=AFP.natDegree
 let dD:=(ADM AFP).natDegree
 have O1h:dD≤4:=by
  rw[Polynomial.natDegree_le_iff_coeff_eq_zero];intro k hk
  rw[uhv]
  have hk1:AFP.coeff k=0:=Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hk2:AFP.coeff (k-1)=0:=Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  simp only[hk1,hk2,udD.FEe,Polynomial.derivative_zero,ite_self,add_zero]
 let DRF:Nd K:=Polynomial.resultant AFP (ADM AFP) dF dD
 have IiM:DRF≠0:=by
  have CMj:AFP.IsPrimitive:=ADE.isPrimitive (by omega)
  let ι:Nd K→+*FractionRing (Nd K):=algebraMap (Nd K) (FractionRing (Nd K))
  have hι:Function.Injective ι:=IsFractionRing.injective (Nd K) (FractionRing (Nd K))
  have Ai0:Irreducible (AFP.map ι):=CMj.irreducible_iff_irreducible_map_fraction_map.mp ADE
  have GYb:¬ AFP.map ι∣(ADM AFP).map ι:=fun h=>
   CDI (CMj.dvd_of_fraction_map_dvd_fraction_map h)
  have BHW:IsCoprime (AFP.map ι) ((ADM AFP).map ι):=by
   refine EuclideanDomain.isCoprime_of_dvd (x:=AFP.map ι) (y:=(ADM AFP).map ι) (fun h=>Ai0.ne_zero h.1) ?_
   intro p hp _ hpF hpD
   rcases hpF with ⟨q,hq⟩
   rcases Ai0.isUnit_or_isUnit hq with hu | hqu
   ·exact hp hu
   ·rcases hqu with ⟨u,hu⟩
    exact GYb (dvd_trans (⟨(u⁻¹:_),by rw[hq,← hu,mul_assoc,Units.mul_inv,mul_one]⟩:AFP.map ι∣p) hpD)
  intro h0
  have FKV:Polynomial.resultant (AFP.map ι) ((ADM AFP).map ι)
    (AFP.map ι).natDegree ((ADM AFP).map ι).natDegree=0:=by
   rw[Polynomial.natDegree_map_eq_of_injective hι,Polynomial.natDegree_map_eq_of_injective hι,
    Polynomial.resultant_map_map]
   change ι DRF=0;rw[h0,map_zero]
  exact Polynomial.resultant_ne_zero _ _ BHW FKV
 have L8:∀ P∈T,DRF.eval P=0:=by
  intro P hP
  have hFP:ABm AFP P=0:=hT P hP
  have hDP:ABm (ADM AFP) P=0:=by
   rw[Jmk,hFP,Polynomial.derivative_zero]
  let ψ:Nd K→+*RatFunc K:=(algebraMap (Polynomial K) (RatFunc K)).comp (Polynomial.evalRingHom P)
  have LP:Function.Injective (algebraMap (Polynomial K) (RatFunc K)):=
   IsFractionRing.injective (Polynomial K) (RatFunc K)
  apply LP;rw[map_zero]
  change ψ DRF=0
  rw[show ψ DRF=Polynomial.resultant (AFP.map ψ) ((ADM AFP).map ψ) dF dD from
   (Polynomial.resultant_map_map AFP (ADM AFP) dF dD ψ).symm]
  refine uoN.u7K
   (y:=algebraMap (Polynomial K) (RatFunc K) P.derivative)
   Polynomial.natDegree_map_le Polynomial.natDegree_map_le (by omega) ?_ ?_
  ·have Bhj:(AFP.map ψ).eval (algebraMap (Polynomial K) (RatFunc K) P.derivative)=
     algebraMap (Polynomial K) (RatFunc K) (ABm AFP P):=by
    unfold ABm ψ;rw[← Polynomial.map_map,Polynomial.eval_map_apply]
   simpa [hFP] using Bhj
  ·have Bhj:((ADM AFP).map ψ).eval (algebraMap (Polynomial K) (RatFunc K) P.derivative)=
     algebraMap (Polynomial K) (RatFunc K) (ABm (ADM AFP) P):=by
    unfold ABm ψ;rw[← Polynomial.map_map,Polynomial.eval_map_apply]
   simpa [hDP] using Bhj
 have L9:DRF.natDegree≤140:=by
  have I77:AAE wY (ADM AFP)≤20653757:=by
   have h1:=Jsc wY B6k AFP Ed5;omega
  have GS1:∀ (Q:Wa K),AAE wY Q≤20653757→∀ k,(Q.coeff k).natDegree≤19:=by
   intro Q hWQ k
   by_cases hk:Q.coeff k=0
   ·simp[hk]
   ·have h1:=ukB.GA4 hWQ k
    have h2:=u9I wY (Q.coeff k) hk
    have hle:=h2.trans h1
    have hw:wY=1048575:=rfl;rw[hw] at hle;omega
  unfold DRF Polynomial.resultant
  rw[Matrix.det_apply]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun σ _=>?_)
  dsimp only[Function.comp_apply]
  have hsmul:∀ (u:ℤˣ) (p:Nd K),(u • p).natDegree≤p.natDegree:=fun u p=>by
   rw[Units.smul_def];rcases Int.units_eq_one_or u with rfl | rfl<;>simp
  refine (hsmul _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  calc
   ∑ i:Fin (dF+dD),(Polynomial.sylvester AFP (ADM AFP) dF dD (σ i) i).natDegree
    ≤∑ _i:Fin (dF+dD),19:=by
     apply Finset.sum_le_sum;intro i _
     simp only[Polynomial.sylvester,Matrix.of_apply]
     refine Fin.addCases (fun r=>?_) (fun r=>?_) i
     ·simp only[Fin.addCases_left];split_ifs
      ·exact GS1 _ I77 _
      ·simp
     ·simp only[Fin.addCases_right];split_ifs
      ·exact GS1 AFP hW _
      ·simp
   _=(dF+dD)*19:=by simp
   _≤140:=by omega
 exact (G08 IiM T L8).trans L9
private theorem M5 [ProximityPrize.SubmissionBinaryLower.ucl.CLh] [ProximityPrize.SubmissionBinaryLower.T60.CiH] (core:ucb.DY3) (u:I→K) (T:Finset (K[X]))
  (hT:∀ P∈T,P.natDegree≤wY∧A≤(AGy u P).card)
  (shell:∀ P∈T,u58 u P):
  T.card≤24_000_000_000_050_707:=by
 classical
 obtain ⟨Q0,K2,K7,K6,K4,interpolate⟩:=uAQW.SkW u
 have LL:∀ P∈T,ABm Q0 P=0:=fun P hP=>
  interpolate P ⟨(hT P hP).1,by rw[← K8 u P];exact (hT P hP).2⟩
 let CTm:=UniqueFactorizationMonoid.normalizedFactors Q0
 let CDG:=CTm.filter fun F=>F.natDegree=0
 let BVF:=CTm.filter fun F=>1≤F.natDegree
 have GSU:CTm=CDG+BVF:=by
  ext F;simp only[CDG,BVF,Multiset.count_add,Multiset.count_filter]
  by_cases h0:F.natDegree=0
  ·simp[h0]
  ·simp[h0,show 1≤F.natDegree by omega]
 obtain ⟨uQ,huQ⟩:=UniqueFactorizationMonoid.prod_normalizedFactors (a:=Q0) K2
 have K3:CDG.prod*BVF.prod*(uQ:Wa K)=Q0:=by
  rw[← Multiset.prod_add,← GSU];exact huQ
 have Fkf:CDG.prod.natDegree=0:=by
  have DIf:∀ m:Multiset (Wa K),(∀ F∈m,F.natDegree=0)→m.prod.natDegree=0:=by
   intro m;induction m using Multiset.induction_on with
   | empty=>intro _;simp
   | cons a s ih=>
     intro h;rw[Multiset.prod_cons]
     exact Nat.eq_zero_of_le_zero (Polynomial.natDegree_mul_le.trans
      (by rw[h a (Multiset.mem_cons_self a s),ih (fun x hx=>h x (Multiset.mem_cons_of_mem hx))]))
  exact DIf CDG fun F hF=>(Multiset.mem_filter.mp hF).2
 let G0:Nd K:=CDG.prod.coeff 0
 have DD7:CDG.prod=Polynomial.C G0:=Polynomial.eq_C_of_natDegree_eq_zero Fkf
 have CqG:G0≠0:=fun h0=>K2 (by rw[← K3,DD7,h0,map_zero,zero_mul,zero_mul])
 --Constant factors and positive-degree factors share a single weight.
 --Sum over the distinct factors. Repetitions add weight but no new roots.
 have M8:G0.natDegree*1048574≤AAE wY (Polynomial.C G0):=by
  have h0:(Polynomial.C G0:Wa K).coeff 0 ≠ 0:=by
   simpa only [Polynomial.coeff_C_zero] using CqG
  have h:=ukB.u3Q
   (le_rfl:AAE wY (Polynomial.C G0)≤_) 0 h0
  rw [Polynomial.coeff_C_zero] at h
  have g:=u9I wY G0 CqG
  rw [zero_mul,add_zero] at h
  exact (Nat.mul_le_mul_left _ (by decide:1048574≤wY)).trans (g.trans h)
 have C6V:
     (∑ F∈BVF.toFinset,F.natDegree)≤3∧
     G0.natDegree*1048574+(∑ F∈BVF.toFinset,AAE wY F)≤20653757:=by
  have ACa:∀ m:Multiset (Wa K),m.prod ≠ 0→
      (∑ F∈m.toFinset,F.natDegree)≤m.prod.natDegree∧
      (∑ F∈m.toFinset,AAE wY F)≤AAE wY m.prod:=by
   intro m
   induction m using Multiset.induction_on with
   | empty=>simp
   | cons a t ih=>
     rw [Multiset.prod_cons]
     intro ne
     have ha:=left_ne_zero_of_mul ne
     have ht:=right_ne_zero_of_mul ne
     obtain ⟨d,w⟩:=ih ht
     rw [Multiset.toFinset_cons,Polynomial.natDegree_mul ha ht,CCt wY ha ht]
     by_cases hm:a∈t.toFinset
     · rw [Finset.insert_eq_of_mem hm]
       omega
     · rw [Finset.sum_insert hm,Finset.sum_insert hm]
       exact ⟨Nat.add_le_add_left d _,Nat.add_le_add_left w _⟩
  have A92:BVF.prod≠0:=fun h0=>K2 (by rw[← K3,h0,mul_zero,zero_mul])
  have B9L:CDG.prod≠0:=fun h0=>K2 (by rw[← K3,h0,zero_mul,zero_mul])
  obtain ⟨d,w⟩:=ACa BVF A92
  have hd:=K6
  have hw:AAE wY Q0≤20653757:=K4
  rw [← K3,Polynomial.natDegree_mul (mul_ne_zero B9L A92) uQ.ne_zero,
      Polynomial.natDegree_mul B9L A92] at hd
  rw [← K3,CCt wY (mul_ne_zero B9L A92) uQ.ne_zero,
      CCt wY B9L A92,DD7] at hw
  omega
 have LC:T ⊆ (T.filter fun P=>G0.eval P=0) ∪
   BVF.toFinset.biUnion (fun F0=>T.filter fun P=>ABm F0 P=0):=by
  intro P hP
  have h0:=LL P hP
  rw[← K3,upN,upN,DD7] at h0
  have DQX:ABm (uQ:Wa K) P≠0:=by
   rcases uQ.isUnit with ⟨v,hv⟩;intro h0'
   have h1:ABm (1:Wa K) P=0:=by
    have hv1:=congrArg (fun q=>ABm q P) v.mul_inv
    rw[upN,hv,h0',zero_mul] at hv1;exact hv1.symm
   have:ABm (1:Wa K) P=1:=by unfold ABm;simp
   rw[this] at h1;exact one_ne_zero h1
  have h01:=(mul_eq_zero.mp h0).resolve_right DQX
  rcases mul_eq_zero.mp h01 with hG | hFprod
  ·exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hP,by simpa [ABm] using hG⟩)
  ·have hex:∃ F0∈BVF,ABm F0 P=0:=by
    have DIf:∀ m:Multiset (Wa K),ABm m.prod P=0→∃ F0∈m,ABm F0 P=0:=by
     intro m;induction m using Multiset.induction_on with
     | empty=>intro h;unfold ABm at h;simp at h
     | cons a s ih=>
       intro h;rw[Multiset.prod_cons,upN] at h
       rcases mul_eq_zero.mp h with ha | hs
       ·exact ⟨a,Multiset.mem_cons_self a s,ha⟩
       ·obtain ⟨F0,hF0,hev⟩:=ih hs;exact ⟨F0,Multiset.mem_cons_of_mem hF0,hev⟩
    exact DIf BVF hFprod
   obtain ⟨F0,hF0,hev⟩:=hex
   exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨F0,Multiset.mem_toFinset.mpr hF0,
    Finset.mem_filter.mpr ⟨hP,hev⟩⟩)
 have L7:∀ F0∈BVF.toFinset,
   (T.filter fun P=>ABm F0 P=0).card*1048574≤
     8_000_000_000_016_896*1048574*F0.natDegree+AAE wY F0:=by
  intro F0 hF0
  have K5:F0∈BVF:=Multiset.mem_toFinset.mp hF0
  have ADE:Irreducible F0:=UniqueFactorizationMonoid.irreducible_of_normalized_factor F0 (Multiset.mem_filter.mp K5).1
  have hd1:1≤F0.natDegree:=(Multiset.mem_filter.mp K5).2
  have AuL:F0∣Q0:=UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (Multiset.mem_filter.mp K5).1
  rcases AuL with ⟨Q',hQ'⟩
  have Kj:Q'≠0:=fun h0=>K2 (by rw[hQ',h0,mul_zero])
  have L5:F0.natDegree≤3:=by
   have h:=Polynomial.natDegree_mul ADE.ne_zero Kj;rw[← hQ'] at h;omega
  have hWF:AAE wY F0≤20653757:=by
   have h:=CCt wY ADE.ne_zero Kj;rw[← hQ'] at h
   change AAE wY Q0≤20653757 at K4;omega
  let U:=T.filter fun P=>ABm F0 P=0
  have hU:∀ P∈U,P.natDegree≤wY∧A≤(AGy u P).card∧ABm F0 P=0:=fun P hP=>
   ⟨(hT P (Finset.mem_filter.mp hP).1).1,(hT P (Finset.mem_filter.mp hP).1).2,(Finset.mem_filter.mp hP).2⟩
  by_cases hDF:ADM F0≠0
  ·have hc:=Ls ADE hd1 L5 hWF hDF U (fun P hP=>(hU P hP).2.2)
   exact (Nat.mul_le_mul_right 1048574 hc).trans
    ((by decide:140*1048574≤8_000_000_000_016_896*1048574).trans
    ((Nat.le_mul_of_pos_right _ hd1).trans (Nat.le_add_right _ _)))
  ·push Not at hDF
   rcases (show F0.natDegree=1∨F0.natDegree=2∨F0.natDegree=3 by omega) with hd | hd | hd
   ·rw[hd,mul_one]
    exact Lx core u F0 ADE hDF hd hWF U hU (fun P hP=>shell P (Finset.mem_filter.mp hP).1)
   ·have hc:=SfT u F0 ADE hDF hd (hWF.trans (by decide)) U hU
    exact (Nat.mul_le_mul_right 1048574 hc).trans
     ((by decide:1500000000050*1048574≤8_000_000_000_016_896*1048574).trans
     ((Nat.le_mul_of_pos_right _ hd1).trans (Nat.le_add_right _ _)))
   ·have hc:=Rrv u F0 ADE hDF hd (hWF.trans (by decide)) U hU
    exact (Nat.mul_le_mul_right 1048574 hc).trans
     ((by decide:50000000016*1048574≤8_000_000_000_016_896*1048574).trans
     ((Nat.le_mul_of_pos_right _ hd1).trans (Nat.le_add_right _ _)))
 have hconst:(T.filter fun P=>G0.eval P=0).card≤G0.natDegree:=
  G08 CqG _ (fun P hP=>(Finset.mem_filter.mp hP).2)
 have total:=(Finset.card_le_card LC).trans
   ((Finset.card_union_le _ _).trans (Nat.add_le_add hconst Finset.card_biUnion_le))
 have RA:=Finset.sum_le_sum L7
 rw [← Finset.sum_mul,Finset.sum_add_distrib,← Finset.mul_sum] at RA
 obtain ⟨deg,weight⟩:=C6V
 omega
theorem SkZ [ProximityPrize.SubmissionBinaryLower.ucl.CLh] [ProximityPrize.SubmissionBinaryLower.T60.CiH] (core:ucb.DY3):
  uAQW.GRV 24_000_000_000_053_928:=by
 intro u S agrees
 classical
 let low:=S.filter fun P=>u58 u P
 let high:=S.filter fun P=>¬ u58 u P
 have upper:high.card≤3221:=SLX u high
  (fun P hP=>(agrees P (Finset.mem_filter.mp hP).1).1)
  (fun P hP=>Nat.le_of_not_gt (Finset.mem_filter.mp hP).2)
 have lower:low.card≤24_000_000_000_050_707:=M5 core u low
  (fun P hP=>⟨(agrees P (Finset.mem_filter.mp hP).1).1,by
   rw[K8 u P];exact (agrees P (Finset.mem_filter.mp hP).1).2⟩)
  (fun P hP=>(Finset.mem_filter.mp hP).2)
 have cover:S ⊆ low ∪ high:=by
  intro P hP
  by_cases h:u58 u P
  ·exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hP,h⟩)
  ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hP,h⟩)
 have tot:=(Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add lower upper))
 omega
theorem SkY [ProximityPrize.SubmissionBinaryLower.ucl.CLh] [ProximityPrize.SubmissionBinaryLower.T60.CiH] (core:ucb.DY3):
  uAnq.GRV 24_000_000_000_053_928:=by
 intro u S agrees
 apply SkZ core u S
 intro P hP
 exact ⟨(agrees P hP).1,
  (show uAQW.BAu≤uzr.BAu by decide).trans (agrees P hP).2⟩
end ProximityPrize.SubmissionBinaryLower.uAns
end
namespace ProximityPrize.SubmissionBinaryLower.uBQ2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 1200000
theorem Sft [ProximityPrize.SubmissionBinaryLower.ucl.CLh] [ProximityPrize.SubmissionBinaryLower.T60.CiH] (cls:ucb.H9e):ProtocolClaim 6478 545 1842:=by
 have core:ucb.DY3:=ucb.SSv cls
 have Ln:uACw.IZz 9_000_000_000_000_000_000:=by
  intro Kc Kl F ADE hD AOH hf1 hW hZ S P Az hP AV1 Amv
  exact uAnr.DEA Kc Kl F ADE hD AOH hf1 (hW.trans (by decide)) hZ S P Az hP AV1 Amv
 have LR:uACw.Ibe 50_000_100_000_000_000:=by
  intro Kc Kl F ADE hD AOH hW hZ
  exact up5.Frq Kc Kl F ADE hD AOH (hW.trans (by decide)) hZ
 obtain ⟨C6s,C6V,IuA⟩:=uAYS.Rho
  (uAnp.SNy core) Ln LR
  (by decide) (by decide)
  (by decide+kernel:uAYS.FGu
   6_140_000_000_000_000_000 12_280_000_000_000_000_000
   9_000_000_000_000_000_000 50_000_100_000_000_000+24_000_000_000_053_928≤2^64)
 exact uAnq.Sfs
  (C6s:=C6s) (DEm:=24_000_000_000_053_928)
  (by omega) C6V IuA (uAns.SkY core)

end ProximityPrize.SubmissionBinaryLower.uBQ2
end
set_option Elab.async false
set_option linter.all false
--This certificate uses the promoted 64.67 proof by patternrecognition9-del
--and the earlier binary lower certificates credited in the submission note.

namespace ProximityPrize.Benchmark.Binary
/--The binary 64.78-bit certificate at radius 545/1842. -/
theorem candidate:ProtocolClaim 6478 545 1842:=by
 letI:ProximityPrize.SubmissionBinaryLower.ucl.CLh:=⟨@ProximityPrize.SubmissionBinaryLower.ucl.SCf⟩
 letI:ProximityPrize.SubmissionBinaryLower.T60.CiH:=by
  constructor
  ·intro x z base gate O7 KX
   rcases KX with h|h|h
   ·exact ProximityPrize.SubmissionBinaryLower.T60.Rg9 base gate h
   ·exact ProximityPrize.SubmissionBinaryLower.T60.RhT base gate h
   exact ProximityPrize.SubmissionBinaryLower.T60.Rex base gate h
  ·intro x z ee db dt du ix sl back gate SP mv bound O7 KX RA
   rcases KX with h|h|h
   ·exact ProximityPrize.SubmissionBinaryLower.T60.RhD gate SP mv bound h RA
   ·exact ProximityPrize.SubmissionBinaryLower.T60.RhU gate SP mv bound h
   exact ProximityPrize.SubmissionBinaryLower.T60.Re8 gate SP mv bound h RA
 exact ProximityPrize.SubmissionBinaryLower.uBQ2.Sft
   ProximityPrize.SubmissionBinaryLower.ubQ.ub2.Wz.Rob
end ProximityPrize.Benchmark.Binary
#print axioms ProximityPrize.Benchmark.Binary.candidate

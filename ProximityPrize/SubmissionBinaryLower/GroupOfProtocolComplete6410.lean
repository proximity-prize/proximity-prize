import ProximityPrize.SubmissionBinaryLower.BinaryAllQuadratics6470
import ProximityPrize.SubmissionBinaryLower.PayBypass69
import ProximityPrize.SubmissionBinaryLower.GroupOfScalarListDeg23_6410
import ProximityPrize.SubmissionBinaryLower.GroupOfLargeScalar6430
import ProximityPrize.SubmissionBinaryLower.PurePricing6430

set_option linter.all false

section
/-! The scalar specialization of the Large interpolation. The height bound
and forced-fit proof are adapted from `ScalarListHelpers6410`. -/
namespace ProximityPrize.SubmissionBinaryLower.BUltra1X42
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor B6402MixedDegree
open B6401FactorBound (G_val cLiftZ evalZContact_cLiftZ)
open B6407HybridP64 (A eval_linePow)
open B6407HardScalarResidual (fits)
open B6407LabelFibre (exceptional order_three_exceptional leading leading_ne leading_seed_cap order_three_fits)
open scoped Classical
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
private theorem scalar_mixed_le_five {u:I→K} {F₀:ContactPoly K}
  (f:Model u (fun _=> 0) 1) (lift:f.F=cLiftZ F₀):
  mixed 1 f.F≤5:=by
 have zero:wYZ 0 f.F=0:=by rw[lift];exact B6402ScalarLift.constant_height F₀
 have coeff: ∀ k j i,(((f.F.coeff k).coeff j).coeff i).natDegree≤0:=
  natDegree_Z_le_of_wYZ zero.le
 rw[mixed_le_iff]
 intro k j i hne
 have hkj:f.F.coeff k≠0:=fun h0=> hne (by simp[h0])
 have hk:k≤1:=(Polynomial.le_natDegree_of_ne_zero hkj).trans f.slope.le
 have hja:(f.F.coeff k).coeff j≠0:=fun h0=> hne (by simp[h0])
 have hj:j≤5:=(Polynomial.le_natDegree_of_ne_zero hja).trans (f.degree k)
 have hdeg0:=coeff k j i
 have h4:k=1→j≤4:=by
  intro hk1;subst hk1
  exact (Polynomial.le_natDegree_of_ne_zero hja).trans f.quartic.le
 rcases (show k=0∨k=1 by omega) with rfl | rfl
 ·omega
 ·have:=h4 rfl;omega
private theorem scalar_order_three_fits {u:I→K} {F₀:ContactPoly K} (f:Model u (fun _=> 0) 1)
  (lift:f.F=cLiftZ F₀) (i:I) (h3:f.k i=3)
  (P:K[X]) (root:evalContact F₀ P=0):P.eval (BinaryIRSProfile.domain i)=u i:=by
 have hex:exceptional f i:=order_three_exceptional f i h3
 have hne:leading f i≠0:=leading_ne f i hex
 have hdeg:(leading f i).natDegree≤106*1:=
  leading_seed_cap f ((scalar_mixed_le_five f lift).trans (by decide)) i
 have hlt:(leading f i).roots.toFinset.card<Fintype.card K:=by
  rw[BF64.card_ext3]
  exact ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans hdeg)).trans_lt (by norm_num)
 obtain ⟨z,hz⟩: ∃ z:K,z ∉ (leading f i).roots.toFinset:=by
  by_contra hall;push Not at hall
  have:=Finset.card_le_card (show (Finset.univ:Finset K) ⊆ (leading f i).roots.toFinset from fun x _=> hall x)
  rw[Finset.card_univ] at this;omega
 have hsafe:(leading f i).eval z≠0:=fun h0=>
  hz (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr h0))
 have hvan:evalContact (evalZContact f.F z) P=0:=by rw[lift,evalZContact_cLiftZ];exact root
 simpa using order_three_fits f i h3 z hsafe P hvan
theorem scalar_card_le_ordinate {u:I→K} {F₀:ContactPoly K}
  (f:Model u (fun _=> 0) 1) (lift:f.F=cLiftZ F₀)
  (lo:5242874≤f.WF) (hi:f.WF<5872020)
  (charge:B6407LabelAlphabet.charge f<261840)
  (S:Finset (K[X]))
  (deg: ∀ P∈S,P.natDegree≤wY)
  (many: ∀ P∈S,A≤(fits u P).card)
  (roots: ∀ P∈S,evalContact F₀ P=0)
  (hl:5242874≤f.WF) (hu:f.WF<5872020)
  (low:orderCount f.k 0+orderCount f.k 1≤345000)
  (profile:429000+0*orderCount f.k 3 ≤
   f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1)
  (gap: ∀ P∈S,((54600-(orderCount f.k 3:ℤ)/40-((min 17300 (((f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1)-429000)/5):ℕ):ℤ))-(orderCount f.k 3:ℤ)/3)≤G_val f.WF f.k (fits u P)+(((fits u P).card-1477300:ℕ):ℤ)):
  S.card≤5422:=by
 by_cases nonempty:S.Nonempty
 ·obtain ⟨P₀,hP₀⟩:=nonempty
  have forced (P:K[X]) (hP:P∈S) (i:I) (h:f.k i=3):i∈fits u P:=
   Finset.mem_filter.mpr ⟨Finset.mem_univ _,scalar_order_three_fits f lift i h P (roots P hP)⟩
  obtain ⟨Q,E,cert⟩:=capture (Or.inl rfl) f lo hi hl hu
   ((scalar_mixed_le_five f lift).trans (by decide)) charge low profile
  have vanish (z:K) (hz:z ∉ E) (P:K[X]) (hP:P∈S):
    BCHKSSubstitutionVanish.triEval Q z P=0:=by
   have onF:evalContact (evalZContact f.F z) P=0:=by
    rw[lift,evalZContact_cLiftZ]
    exact roots P hP
   exact cert.roots z hz P (fits u P) (deg P hP) onF
    (fun i=> by rw[eval_linePow];simp[fits]) (many P hP) (forced P hP) (gap P hP)
  have room:E.card+9517094*1<Fintype.card K:=by
   rw[BF64.card_ext3]
   have he:=cert.exceptions
   norm_num at he ⊢
   omega
  exact (B6402ScalarEquation.count Q cert.nonzero _ cert.seed E room S vanish).trans cert.degree
 ·rw[Finset.not_nonempty_iff_eq_empty.mp nonempty,Finset.card_empty]
  exact Nat.zero_le _
end ProximityPrize.SubmissionBinaryLower.BUltra1X42
end
section
/-! The first scalar interpolant from the 64.19 scalar assembly, specialized
to agreement 1,477,860 and weight 20,653,757 (three surplus dimensions). -/
namespace ProximityPrize.SubmissionBinaryLower.B6430ScalarFirst
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
abbrev agreement:ℕ:=1477300
abbrev weight:ℕ:=20653757
def Agrees (u:I→K) (P:K[X]):Prop:=
 P.natDegree≤wY ∧
  agreement≤(Finset.univ.filter fun i:I=> P.eval (BinaryIRSProfile.domain i)=u i).card
def ScalarListBound (cap:ℕ):Prop:=
 ∀ (u:I→K) (T:Finset (K[X])),(∀ P∈T,Agrees u P)→T.card≤cap
theorem scalar_first_surplus:
  2097152*rankKerD 7 3<varsKerDExact wY weight 3:=by
 have hr:rankKerD 7 3=158:=by
  unfold rankKerD
  rw[show min (3+1) 7=4 by rfl]
  rw[Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,
    Finset.sum_range_succ,Finset.sum_range_zero]
  norm_num
 have hv:varsKerDExact wY weight 3=331350019:=by
  unfold varsKerDExact wY weight
  simp only[Finset.sum_range_succ,Finset.sum_range_zero,show (2:ℕ)=1+1 by rfl]
  norm_num
 rw[hr,hv]
 norm_num
theorem scalar_first (u:I→K):
  ∃ Q:ContactPoly K,Q≠0∧contactDeriv Q=0∧Q.natDegree≤3∧wdeg wY Q≤weight ∧
   ∀ P:K[X],Agrees u P→evalContact Q P=0:=by
 classical
 have hsurp:Fintype.card I*rankKerD 7 3*(0+1)+0*yWeightSum wY weight 3 <
   varsKerDExact wY weight 3*(0+1):=by
  have hcard:Fintype.card I=2097152:=BinaryIRSProfile.card_index
  have h0:0*yWeightSum wY weight 3=0:=Nat.zero_mul _
  have h1:(0:ℕ)+1=1:=rfl
  rw[hcard,h0,h1,Nat.add_zero,Nat.mul_one,Nat.mul_one]
  exact scalar_first_surplus
 obtain ⟨Qz,q_coord,hQz_eq,hQz_ne,_,hQz_deg,hQz_wdeg,hQz_wYZ,_,hQz_van⟩:=
  exists_global_contact_interpolant_wtd BinaryIRSProfile.domain (fun i=> Polynomial.C (u i))
   (dy:=0) (wY:=wY) (W0:=weight) (s0:=3) (m0:=7) (D_ZF:=0)
   (by norm_num[wY]) (fun _=> by simp) (by simp) hsurp
 let Q0:ContactPoly K:=evalZContact Qz 0
 have hQ0_ne:Q0≠0:=by
  intro h0;apply hQz_ne
  apply Polynomial.ext;intro k;apply Polynomial.ext;intro j;apply Polynomial.ext;intro i
  have hdeg0:(((Qz.coeff k).coeff j).coeff i).natDegree=0:=
   Nat.eq_zero_of_le_zero (natDegree_Z_le_of_wYZ hQz_wYZ k j i)
  have hC:=Polynomial.eq_C_of_natDegree_eq_zero hdeg0
  have hev0:(((Qz.coeff k).coeff j).coeff i).eval 0=0:=by
   have h1:=congrArg (fun Q:ContactPoly K=> ((Q.coeff k).coeff j).coeff i) h0
   simpa [Q0,evalZContact] using h1
  rw[hC,Polynomial.eval_C] at hev0
  rw[hC,hev0,map_zero,Polynomial.coeff_zero,Polynomial.coeff_zero,Polynomial.coeff_zero]
 have hQ0_deg:Q0.natDegree≤3:=Polynomial.natDegree_map_le.trans hQz_deg
 have hQ0_wdeg:wdeg wY Q0≤weight:=by
  rw[wdeg_le_iff]
  intro k j i hnz
  have hnz':((Qz.coeff k).coeff j).coeff i≠0:=
   fun h=> hnz (by simp[Q0,evalZContact,h])
  exact (wdeg_le_iff wY weight Qz).mp hQz_wdeg k j i hnz'
 let term (e:KerDIdx wY weight 3):ContactPoly K:=
  cC ((q_coord e).eval 0)*kerDBasisPoly e.1
 have hsum:Q0 = ∑ e,term e:=by
  dsimp only[Q0]
  rw[hQz_eq]
  unfold evalZContact
  rw[Polynomial.map_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw[Polynomial.map_mul]
  exact congrArg₂ (· * ·) (evalZContact_cC (q_coord e) 0)
   (evalZContact_kerDBasisPoly e.1 0)
 have hQ0_deriv:contactDeriv Q0=0:=by
  have hz (U:Finset (KerDIdx wY weight 3)):contactDeriv (∑ e∈U,term e)=0:=by
   induction U using Finset.induction_on with
   | empty=> ext k j i;simp[coeff_contactDeriv,coeff_dXBi]
   | insert e U he ih=>
    rw[Finset.sum_insert he,contactDeriv_add,ih]
    simp[term,contactDeriv_mul,contactDeriv_cC,contactDeriv_kerDBasisPoly]
  rw[hsum]
  exact hz Finset.univ
 refine ⟨Q0,hQ0_ne,hQ0_deriv,hQ0_deg,hQ0_wdeg, ?_⟩
 intro P hP
 obtain ⟨hPdeg,hPcard⟩:=hP
 dsimp only[Q0]
 rw[hQz_eq]
 refine evalContact_eq_zero_of_global_coords BinaryIRSProfile.domain (fun i=> Polynomial.C (u i))
  (A:=agreement)
  (by norm_num[wY]) (by norm_num[weight,agreement]) q_coord hQz_van 0 P hPdeg
  (Finset.univ.filter fun i:I=> P.eval (BinaryIRSProfile.domain i)=u i) hPcard ?_
 intro i hi
 simpa [Polynomial.eval_C] using (Finset.mem_filter.mp hi).2
end ProximityPrize.SubmissionBinaryLower.B6430ScalarFirst
end
section
section
/-! Scalar list assembly based on the 64.19 scalar proof. The quartic branch
uses the 64.30 alphabet and gap payments,with jet pricing as an argument. -/
namespace ProximityPrize.SubmissionBinaryLower.B6410ScalarListComplete
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6401KerD2 B6402HardFactor B6402MixedDegree
open B6407HybridP64 (A linePow eval_linePow)
open B6401FactorBound (G_val cLiftZ evalZContact_cLiftZ cLiftZ_natDegree cLiftZ_wdeg
 cLiftZ_sum_kerDBasisPoly wdegBi_ge_natDegree_mul evalContact_contactDeriv)
open B6407HardScalarResidual (fits)
open B6407MixedTotal (three)
open B6410ScalarListHelpers
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 8000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
private theorem fits_eq (u:I→K) (P:K[X]) [DecidablePred fun i:I=> P.eval (BinaryIRSProfile.domain i)=u i]:
  fits u P=Finset.univ.filter fun i:I=> P.eval (BinaryIRSProfile.domain i)=u i:=by
 ext i;simp[fits]
private theorem hard_quartic_scalar_model [ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430.ExpenseProof69] [ProximityPrize.SubmissionBinaryLower.T60.MoveProof69] (core:B6407NativeLabelAssembly.JetStabilizedPricing)
  {u:I→K} {F₀:ContactPoly K}
  (f:Model u (fun _=> 0) 1) (lift:f.F=cLiftZ F₀)
  (lo:5242874≤ f.WF) (hiRat:(f.WF:ℚ)/(wY:ℚ)<28/5)
  (S:Finset (K[X]))
  (deg: ∀ P∈S,P.natDegree≤ wY)
  (many: ∀ P∈S,A≤(fits u P).card)
  (roots: ∀ P∈S,evalContact F₀ P=0)
  (shell: ∀ P∈S,LowFits6410 u P):
  S.card≤8_000_000_000_016_901:=by
 classical
 by_cases bigCharge:523680≤ B6410GroupedAlphabet.twiceCharge f
 ·exact (B6412ScalarAlphabet.grouped_alphabet_scalar_6412 f lift bigCharge S deg many roots).trans (by decide)
 have charge:B6407LabelAlphabet.charge f<261840:=by
  unfold B6407LabelAlphabet.charge B6410GroupedAlphabet.twiceCharge at *
  omega
 have hi:f.WF<5872020:=by
  have hw:(0:ℚ)<(wY:ℚ):=by norm_num[wY]
  have hmul:(f.WF:ℚ)*5<28*(wY:ℚ):=
   (div_lt_div_iff₀ hw (by norm_num:(0:ℚ)<5)).mp hiRat
  have hnat:f.WF*5<28*wY:=by exact_mod_cast hmul
  norm_num[wY] at hnat
  omega
 let very:Prop:=540000≤ f.WF-5242874+4*B6407GateOrdinary.count f.k 0+2*B6407GateOrdinary.count f.k 1
 let ultra:Prop:=429000≤ f.WF-5242874+4*B6407GateOrdinary.count f.k 0+2*B6407GateOrdinary.count f.k 1
 let threshold:ℤ:=if ultra then ((if very then (36000-((min 8300 (3*((f.WF-5242874+4*B6407GateOrdinary.count f.k 0+2*B6407GateOrdinary.count f.k 1)-540000)/10):ℕ):ℤ)-(B6407GateOrdinary.count f.k 3:ℤ)/204) else (54600-(B6407GateOrdinary.count f.k 3:ℤ)/40-((min 17300 (((f.WF-5242874+4*B6407GateOrdinary.count f.k 0+2*B6407GateOrdinary.count f.k 1)-429000)/5):ℕ):ℤ)))-(B6407GateOrdinary.count f.k 3:ℤ)/3) else (if BLarge0X42.shortBand f.WF f.k then 77501 else 85501)
 have gt:threshold≤(if BLarge0X42.shortBand f.WF f.k then 77501 else 85501):=by
  unfold threshold
  by_cases hu:ultra
  ·rw [if_pos hu]
   have bound (a b c:ℕ) :
     (if very then (36000-(a:ℤ)-(c:ℤ)/204) else (54600-(c:ℤ)/40-(b:ℤ)))-(c:ℤ)/3≤54600:=by
    split<;>omega
   refine le_trans (bound _ _ _) ?_
   split<;>decide
  ·rw [if_neg hu]
 let large:=S.filter fun P=> threshold≤ G_val f.WF f.k (fits u P)+(if ultra then (((fits u P).card-1477300:ℕ):ℤ) else 0)
 let small:=S.filter fun P=> G_val f.WF f.k (fits u P)+(if ultra then (((fits u P).card-1477300:ℕ):ℤ) else 0)<threshold
 have largeBound:large.card≤16900:=by
  by_cases hu:ultra
  ·by_cases hv:very
   ·have profile:540000+0*BUltra0X42.orderCount f.k 3 ≤
      f.WF-5242874+4*BUltra0X42.orderCount f.k 0+2*BUltra0X42.orderCount f.k 1:=by
     simpa only [very,B6407GateOrdinary.count,BUltra0X42.orderCount,zero_mul,Nat.add_zero] using hv
    exact (BUltra0X42.scalar_card_le_ordinate f lift lo hi charge large
     (fun P hP=> deg P (Finset.mem_filter.mp hP).1)
     (fun P hP=> many P (Finset.mem_filter.mp hP).1)
     (fun P hP=> roots P (Finset.mem_filter.mp hP).1)
     (by omega) (by omega) profile (fun P hP=> by simpa only [threshold,if_pos hu,if_pos hv,show BUltra0X42.orderCount=B6407GateOrdinary.count from rfl] using (Finset.mem_filter.mp hP).2)).trans (by decide)
   ·have profile:429000+0*BUltra1X42.orderCount f.k 3 ≤
      f.WF-5242874+4*BUltra1X42.orderCount f.k 0+2*BUltra1X42.orderCount f.k 1:=by
     simpa only [ultra,B6407GateOrdinary.count,BUltra1X42.orderCount,zero_mul,Nat.add_zero] using hu
    exact (BUltra1X42.scalar_card_le_ordinate f lift lo hi charge large
     (fun P hP=> deg P (Finset.mem_filter.mp hP).1)
     (fun P hP=> many P (Finset.mem_filter.mp hP).1)
     (fun P hP=> roots P (Finset.mem_filter.mp hP).1)
     (by omega) (by omega) (by have z:=lt_of_not_ge hv;change _<540000 at z;unfold BUltra1X42.orderCount;unfold B6407GateOrdinary.count at z;omega) profile (fun P hP=> by simpa only [threshold,if_pos hu,if_neg hv,show BUltra1X42.orderCount=B6407GateOrdinary.count from rfl] using (Finset.mem_filter.mp hP).2)).trans (by decide)
  exact (B6430Large.scalar_card_le_ordinate f lift lo hi charge large
    (fun P hP=> deg P (Finset.mem_filter.mp hP).1)
    (fun P hP=> many P (Finset.mem_filter.mp hP).1)
    (fun P hP=> roots P (Finset.mem_filter.mp hP).1)
    (fun P hP=> by simpa only [threshold,if_neg hu,add_zero] using (Finset.mem_filter.mp hP).2)).trans (by decide)
 have smallBound:small.card≤8_000_000_000_000_001:=
  small_gap_scalar_6430 core f lift lo hi charge small
   (fun P hP=> deg P (Finset.mem_filter.mp hP).1)
   (fun P hP=> many P (Finset.mem_filter.mp hP).1)
   (fun P hP=> roots P (Finset.mem_filter.mp hP).1)
   (fun P hP=> by
    have raw:=lt_of_lt_of_le (Finset.mem_filter.mp hP).2 gt
    have pos:0≤(if ultra then (((fits u P).card-1477300:ℕ):ℤ) else 0):=by split<;>positivity
    exact lt_of_le_of_lt (le_add_of_nonneg_right pos) raw)
   (fun hu P hP=> by
    have hu':ultra:=hu
    simpa only [threshold,if_pos hu',very] using (Finset.mem_filter.mp hP).2)
   (fun P hP=> shell P (Finset.mem_filter.mp hP).1)
 have cover:S ⊆ large ∪ small:=by
  intro P hP
  rcases lt_or_ge (G_val f.WF f.k (fits u P)+(if ultra then (((fits u P).card-1477300:ℕ):ℤ) else 0)) threshold with gap | gap
  ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hP,gap⟩)
  ·exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hP,gap⟩)
 exact (Finset.card_le_card cover).trans
  ((Finset.card_union_le _ _).trans ((Nat.add_le_add largeBound smallBound).trans (by decide)))
private theorem linear_scalar_6410 [ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430.ExpenseProof69] [ProximityPrize.SubmissionBinaryLower.T60.MoveProof69] (core:B6407NativeLabelAssembly.JetStabilizedPricing) (u:I→K) (F₀:ContactPoly K)
  (hirr:Irreducible F₀) (hD:contactDeriv F₀=0)
  (hdeg:F₀.natDegree=1) (hW:wdeg wY F₀≤20653757)
  (T:Finset (K[X]))
  (hT: ∀ P∈T,P.natDegree≤ wY∧A≤(fits u P).card∧evalContact F₀ P=0)
  (shell: ∀ P∈T,LowFits6410 u P):
  T.card * 1048574 ≤ 8_000_000_000_016_896 * 1048574 + wdeg wY F₀:=by
 classical
 let W_F:=wdeg wY F₀
 have hWF_hi:(W_F:ℚ)/(wY:ℚ)≤ B6410CertsT1T2.cMax:=by
  rw[div_le_iff₀ (by decide:(0:ℚ)<wY)]
  have h:(W_F:ℚ)≤20653757:=by exact_mod_cast hW
  norm_num[wY,B6410CertsT1T2.cMax];linarith
 obtain ⟨f_coord,hF0_eq,_⟩:=
  (mem_kerD_iff_exists_unique_coords (wY:=wY) (W:=W_F) (s:=1) (by norm_num[wY]) F₀).mp ⟨hD,le_of_eq hdeg,le_rfl⟩
 have hf1_ne:F₀.coeff 1≠0:=by
  rw[← hdeg,Polynomial.coeff_natDegree];exact Polynomial.leadingCoeff_ne_zero.mpr hirr.ne_zero
 have hWF_lo:1*(wY-1)≤ W_F:=by
  have:=B6401PointSurplus.wdegBi_coeff_le_of_wdeg (le_rfl:wdeg wY F₀≤ W_F) 1 hf1_ne;omega
 let Loc (i:I):LocalPoly K:=
  ∑ e:KerDIdx wY W_F 1,locC (f_coord e)*kerDLocalPoly (BinaryIRSProfile.domain i) (u i) e.1
 have hLoc_ne: ∀ i:I,Loc i≠0:=fun i=>
  B6401PointSurplus.localShift_ne_zero (BinaryIRSProfile.domain i) (u i) f_coord (hF0_eq ▸ hirr.ne_zero)
 let k:I→ℕ:=fun i=> B6401PointSurplus.exactTwOrd (Loc i)
 have hvan: ∀ i,twOrdGE (Loc i) (k i):=fun i=> B6401PointSurplus.twOrdGE_exactTwOrd (hLoc_ne i)
 have hdeg_lift:(cLiftZ F₀).natDegree=F₀.natDegree:=cLiftZ_natDegree F₀
 have hirr_rat:=B6401Main.irreducible_liftCRat_of_irred (B6402ScalarLift.irreducible F₀ hirr) (by rw[hdeg_lift];omega)
 have hwdeg_lift:wdeg wY (cLiftZ F₀)=W_F:=cLiftZ_wdeg
 have htw_lift:=fun i r=> htw_lift_const (W_F:=W_F) (d:=1) u f_coord i r
 have hRes_ne_fn:2≤(F₀.coeff 1).natDegree →
   Polynomial.resultant (F₀.coeff 0) (F₀.coeff 1) (F₀.coeff 0).natDegree (F₀.coeff 1).natDegree≠0:=by
  intro h2
  have hd1_lift:1≤((cLiftZ F₀).coeff 1).natDegree:=by
   have:((cLiftZ F₀).coeff 1).natDegree=(F₀.coeff 1).natDegree:=by
    unfold cLiftZ;simp only[Polynomial.coeff_map]
    exact Polynomial.natDegree_map_eq_of_injective (Polynomial.map_injective _ Polynomial.C_injective) _
   omega
  have ⟨_,_,hresZ⟩:=B6401PointSurplus.resY_f0_f1_ne_zero_of_irred_deg1 (cLiftZ F₀) hirr_rat (by rw[hdeg_lift,hdeg]) hd1_lift
  intro h0;apply hresZ
  have hmap:Polynomial.resultant ((cLiftZ F₀).coeff 0) ((cLiftZ F₀).coeff 1)
    ((cLiftZ F₀).coeff 0).natDegree ((cLiftZ F₀).coeff 1).natDegree =
    (Polynomial.resultant (F₀.coeff 0) (F₀.coeff 1) (F₀.coeff 0).natDegree (F₀.coeff 1).natDegree).map Polynomial.C:=by
   have hd0c:((cLiftZ F₀).coeff 0).natDegree=(F₀.coeff 0).natDegree:=by
    unfold cLiftZ;simp only[Polynomial.coeff_map]
    exact Polynomial.natDegree_map_eq_of_injective (Polynomial.map_injective _ Polynomial.C_injective) _
   have hd1c:((cLiftZ F₀).coeff 1).natDegree=(F₀.coeff 1).natDegree:=by
    unfold cLiftZ;simp only[Polynomial.coeff_map]
    exact Polynomial.natDegree_map_eq_of_injective (Polynomial.map_injective _ Polynomial.C_injective) _
   have hc0:(cLiftZ F₀).coeff 0=(F₀.coeff 0).map (Polynomial.mapRingHom Polynomial.C):=by
    unfold cLiftZ;simp only[Polynomial.coeff_map,Polynomial.coe_mapRingHom]
   have hc1:(cLiftZ F₀).coeff 1=(F₀.coeff 1).map (Polynomial.mapRingHom Polynomial.C):=by
    unfold cLiftZ;simp only[Polynomial.coeff_map,Polynomial.coe_mapRingHom]
   rw[hd0c,hd1c,hc0,hc1]
   exact Polynomial.resultant_map_map (F₀.coeff 0) (F₀.coeff 1)
    (F₀.coeff 0).natDegree (F₀.coeff 1).natDegree (Polynomial.mapRingHom Polynomial.C)
  rw[hmap,h0,Polynomial.map_zero]
 by_cases hT4:(F₀.coeff 1).natDegree=4∧(F₀.coeff 0).natDegree≤5∧(W_F:ℚ)/(wY:ℚ)<28/5
 ·obtain ⟨hd1_4,hd0_5,hWF_28⟩:=hT4
  have hWF_5lo:5242874≤ W_F:=by
   have hw1:wdegBi wY (F₀.coeff 1)+(wY-1)≤ W_F:=by
    simpa only [one_mul] using B6401PointSurplus.wdegBi_coeff_le_of_wdeg (le_rfl:wdeg wY F₀≤ W_F) 1 hf1_ne
   have h1:=wdegBi_ge_natDegree_mul wY (F₀.coeff 1) hf1_ne
   rw[hd1_4] at h1
   have hw:wY=1048575:=rfl;rw[hw] at hw1 h1;omega
  let fc:KerDIdx wY W_F 1→K[X]:=fun e=> Polynomial.C (f_coord e)
  let F:ContactPoly K[X]:=cLiftZ F₀
  have hF_eq:F = ∑ e,cC (fc e)*kerDBasisPoly e.1:=by rw[← cLiftZ_sum_kerDBasisPoly,← hF0_eq]
  have hinv:contactDeriv F=0:=by
   apply ((mem_kerD_iff_exists_unique_coords (wY:=wY) (W:=W_F) (s:=1) (by decide) F).mpr ?_).1
   refine ⟨fc,hF_eq, ?_⟩
   intro c hc;funext e
   rw[← B6402SeedCoordinates.coord_sum (by decide:0<wY) c e,← hc,hF_eq,
    B6402SeedCoordinates.coord_sum (by decide:0<wY)]
  have hdeg_all: ∀ j,(F.coeff j).natDegree≤5:=by
   intro j
   have hcj:(F.coeff j).natDegree=(F₀.coeff j).natDegree:=by
    unfold F cLiftZ;simp only[Polynomial.coeff_map]
    exact Polynomial.natDegree_map_eq_of_injective (Polynomial.map_injective _ Polynomial.C_injective) _
   rw[hcj]
   rcases (show j=0∨j=1∨2≤ j by omega) with rfl | rfl | hj2
   ·exact hd0_5
   ·omega
   ·rw[Polynomial.coeff_eq_zero_of_natDegree_lt (by omega:F₀.natDegree<j)];simp
  have hquart:(F.coeff 1).natDegree=4:=by
   have hcj:(F.coeff 1).natDegree=(F₀.coeff 1).natDegree:=by
    unfold F cLiftZ;simp only[Polynomial.coeff_map]
    exact Polynomial.natDegree_map_eq_of_injective (Polynomial.map_injective _ Polynomial.C_injective) _
   rw[hcj,hd1_4]
  have line (i:I):linePow u (fun _=> 0) 1 i=Polynomial.C (u i):=by simp[linePow]
  have hqz:wYZ 1 F≤1811:=by
   have h1:wYZ 0 F=0:=B6402ScalarLift.constant_height F₀
   have h2:wYZ 1 F≤194:=by
    rw[hF_eq]
    apply wYZ_sum_kerDBasisPoly_le (by decide:0<wY) fc
    intro e _
    have grade:=B6402Moments.global_grade_le wY W_F 1 (by decide) e
    unfold B6402SeedCoordinates.grade at grade
    have room:W_F/(wY-1)≤194:=(Nat.div_le_div_right hW).trans (by decide:20653757/(wY-1)≤194)
    simp only[fc,Polynomial.natDegree_C,zero_add,one_mul]
    clear * - grade room;omega
   exact h2.trans (by decide)
  have hloc_eq (i:I):
    B6402PrimarySystem.localized (BinaryIRSProfile.domain i) (linePow u (fun _=> 0) 1 i) fc =
    ∑ e:KerDIdx wY W_F 1,locC (Polynomial.C (f_coord e)) *
     kerDLocalPoly (Polynomial.C (BinaryIRSProfile.domain i)) (Polynomial.C (u i)) e.1:=by
   rw[line i];rfl
  let f:Model u (fun _=> 0) 1:={
   WF:=W_F,fc:=fc,F:=F,eq:=hF_eq,fw:=hwdeg_lift,qz:=hqz,
   slope:=hdeg_lift.trans hdeg,invariant:=hinv,
   irreducible:=B6402ScalarLift.irreducible F₀ hirr,lifted:=hirr_rat,
   degree:=hdeg_all,quartic:=hquart,k:=k,
   ord:=fun i=> (hloc_eq i).symm ▸ (htw_lift i (k i)).1 (hvan i),
   exactOrd:=fun i=> (hloc_eq i).symm ▸
    (htw_lift i (k i)).2 (B6401PointSurplus.exists_twCoeff_exactTwOrd (hLoc_ne i)),
   lower:=(by decide:wY-1≤5242874).trans hWF_5lo }
  have qcap := hard_quartic_scalar_model core f rfl hWF_5lo hWF_28 T
   (fun P hP=> (hT P hP).1) (fun P hP=> (hT P hP).2.1) (fun P hP=> (hT P hP).2.2) shell
  -- A quartic leading coefficient reserves five units of weight.
  change T.card * 1048574 ≤ 8_000_000_000_016_896 * 1048574 + W_F
  omega
 ·by_cases hemp:T.Nonempty
  ·obtain ⟨P₀,hP₀⟩:=hemp
   obtain ⟨c,hmpos,hs1,hcHiD,hδN,hδD,hc_hi,hsurp,hchk1,_⟩:=
    B6410CertsT1T2.t1_surplus_of_point f_coord u k hvan P₀ (hT P₀ hP₀).1 (fits u P₀)
     (hT P₀ hP₀).2.1 (fun i hi=> (Finset.mem_filter.mp hi).2)
     (by rw[← hF0_eq];exact (hT P₀ hP₀).2.2) (by rw[← hF0_eq];exact hf1_ne) hWF_hi
     (by rw[← hF0_eq];exact hRes_ne_fn) (by rw[← hF0_eq];exact hT4)
   have hlift_eq: ∑ e:KerDIdx wY W_F 1,cC (Polynomial.C (f_coord e))*kerDBasisPoly e.1=cLiftZ F₀:=by
    rw[← cLiftZ_sum_kerDBasisPoly,← hF0_eq]
   have hpos:(0:ℚ)<(c.δNum:ℚ)/(c.δDen:ℚ):=div_pos (by exact_mod_cast hδN) (by exact_mod_cast hδD)
   have light := (card_le_of_degZ_zero_surplus_6410 u hchk1 le_rfl hs1 hmpos hcHiD hWF_lo hc_hi f_coord
    (by rw[hlift_eq];exact hirr_rat) (by rw[hlift_eq,hdeg_lift,hdeg])
    (by rw[hlift_eq,hwdeg_lift]) k
    (fun i=> ⟨(htw_lift i (k i)).1 (hvan i),fun _=>
     (htw_lift i (k i)).2 (B6401PointSurplus.exists_twCoeff_exactTwOrd (hLoc_ne i))⟩)
    (hpos.trans hsurp) T (fun P hP=> ⟨(hT P hP).1,(hT P hP).2.1,by rw[← hF0_eq];exact (hT P hP).2.2⟩))
   omega
  ·rw[Finset.not_nonempty_iff_eq_empty.mp hemp,Finset.card_empty,zero_mul];exact Nat.zero_le _
private theorem card_roots_contactDeriv_ne_zero {F₀:ContactPoly K}
  (hirr:Irreducible F₀) (hd1:1≤ F₀.natDegree) (hd3:F₀.natDegree≤3)
  (hW:wdeg wY F₀≤20653757) (hDne:contactDeriv F₀≠0)
  (T:Finset (K[X])) (hT: ∀ P∈T,evalContact F₀ P=0):
  T.card≤140:=by
 classical
 have hwY1:1≤ wY:=by norm_num[wY]
 have hndvd: ¬ F₀∣contactDeriv F₀:=by
  rw[dvd_contactDeriv_iff wY hwY1 hirr.ne_zero];exact hDne
 let dF:=F₀.natDegree
 let dD:=(contactDeriv F₀).natDegree
 have hdD_le:dD≤4:=by
  rw[Polynomial.natDegree_le_iff_coeff_eq_zero];intro k hk
  rw[coeff_contactDeriv]
  have hk1:F₀.coeff k=0:=Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hk2:F₀.coeff (k-1)=0:=Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  simp only[hk1,hk2,B6401FactorBound.dXBi_zero,Polynomial.derivative_zero,ite_self,add_zero]
 let R_el:BiPoly K:=Polynomial.resultant F₀ (contactDeriv F₀) dF dD
 have hRel_ne:R_el≠0:=by
  have hprim:F₀.IsPrimitive:=hirr.isPrimitive (by omega)
  let ι:BiPoly K →+* FractionRing (BiPoly K):=algebraMap (BiPoly K) (FractionRing (BiPoly K))
  have hι:Function.Injective ι:=IsFractionRing.injective (BiPoly K) (FractionRing (BiPoly K))
  have hirrK:Irreducible (F₀.map ι):=hprim.irreducible_iff_irreducible_map_fraction_map.mp hirr
  have hndvdK: ¬ F₀.map ι∣(contactDeriv F₀).map ι:=fun h=>
   hndvd (hprim.dvd_of_fraction_map_dvd_fraction_map h)
  have hcop:IsCoprime (F₀.map ι) ((contactDeriv F₀).map ι):=by
   refine EuclideanDomain.isCoprime_of_dvd (x:=F₀.map ι) (y:=(contactDeriv F₀).map ι) (fun h=> hirrK.ne_zero h.1) ?_
   intro p hp _ hpF hpD
   rcases hpF with ⟨q,hq⟩
   rcases hirrK.isUnit_or_isUnit hq with hu | hqu
   ·exact hp hu
   ·rcases hqu with ⟨u,hu⟩
    exact hndvdK (dvd_trans (⟨(u⁻¹:_),by rw[hq,← hu,mul_assoc,Units.mul_inv,mul_one]⟩:F₀.map ι∣p) hpD)
  intro h0
  have hresK:Polynomial.resultant (F₀.map ι) ((contactDeriv F₀).map ι)
    (F₀.map ι).natDegree ((contactDeriv F₀).map ι).natDegree=0:=by
   rw[Polynomial.natDegree_map_eq_of_injective hι,Polynomial.natDegree_map_eq_of_injective hι,
    Polynomial.resultant_map_map]
   change ι R_el=0;rw[h0,map_zero]
  exact Polynomial.resultant_ne_zero _ _ hcop hresK
 have hRel_eval: ∀ P∈T,R_el.eval P=0:=by
  intro P hP
  have hFP:evalContact F₀ P=0:=hT P hP
  have hDP:evalContact (contactDeriv F₀) P=0:=by
   rw[evalContact_contactDeriv,hFP,Polynomial.derivative_zero]
  let ψ:BiPoly K →+* RatFunc K:=(algebraMap (Polynomial K) (RatFunc K)).comp (Polynomial.evalRingHom P)
  have hψ_inj:Function.Injective (algebraMap (Polynomial K) (RatFunc K)):=
   IsFractionRing.injective (Polynomial K) (RatFunc K)
  apply hψ_inj;rw[map_zero]
  change ψ R_el=0
  rw[show ψ R_el=Polynomial.resultant (F₀.map ψ) ((contactDeriv F₀).map ψ) dF dD from
   (Polynomial.resultant_map_map F₀ (contactDeriv F₀) dF dD ψ).symm]
  refine P64Resultant.fixed_resultant_eq_zero_of_common_root
   (y:=algebraMap (Polynomial K) (RatFunc K) P.derivative)
   Polynomial.natDegree_map_le Polynomial.natDegree_map_le (by omega) ?_ ?_
  ·have hcomm:(F₀.map ψ).eval (algebraMap (Polynomial K) (RatFunc K) P.derivative) =
     algebraMap (Polynomial K) (RatFunc K) (evalContact F₀ P):=by
    unfold evalContact ψ;rw[← Polynomial.map_map,Polynomial.eval_map_apply]
   simpa [hFP] using hcomm
  ·have hcomm:((contactDeriv F₀).map ψ).eval (algebraMap (Polynomial K) (RatFunc K) P.derivative) =
     algebraMap (Polynomial K) (RatFunc K) (evalContact (contactDeriv F₀) P):=by
    unfold evalContact ψ;rw[← Polynomial.map_map,Polynomial.eval_map_apply]
   simpa [hDP] using hcomm
 have hRel_deg:R_el.natDegree≤140:=by
  have hW_D:wdeg wY (contactDeriv F₀)≤20653757:=by
   have h1:=wdeg_contactDeriv_add_one_le wY hwY1 F₀ hDne;omega
  have hdeg_coeff: ∀ (Q:ContactPoly K),wdeg wY Q≤20653757 → ∀ k,(Q.coeff k).natDegree≤19:=by
   intro Q hWQ k
   by_cases hk:Q.coeff k=0
   ·simp[hk]
   ·have h1:=B6401PointSurplus.wdegBi_le_of_wdeg_coeff hWQ k
    have h2:=wdegBi_ge_natDegree_mul wY (Q.coeff k) hk
    have hle:=h2.trans h1
    have hw:wY=1048575:=rfl;rw[hw] at hle;omega
  unfold R_el Polynomial.resultant
  rw[Matrix.det_apply]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun σ _=> ?_)
  dsimp only[Function.comp_apply]
  have hsmul: ∀ (u:ℤˣ) (p:BiPoly K),(u • p).natDegree≤ p.natDegree:=fun u p=> by
   rw[Units.smul_def];rcases Int.units_eq_one_or u with rfl | rfl<;>simp
  refine (hsmul _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  calc
   ∑ i:Fin (dF+dD),(Polynomial.sylvester F₀ (contactDeriv F₀) dF dD (σ i) i).natDegree
    ≤ ∑ _i:Fin (dF+dD),19:=by
     apply Finset.sum_le_sum;intro i _
     simp only[Polynomial.sylvester,Matrix.of_apply]
     refine Fin.addCases (fun r=> ?_) (fun r=> ?_) i
     ·simp only[Fin.addCases_left];split_ifs
      ·exact hdeg_coeff _ hW_D _
      ·simp
     ·simp only[Fin.addCases_right];split_ifs
      ·exact hdeg_coeff F₀ hW _
      ·simp
   _=(dF+dD)*19:=by simp
   _≤140:=by omega
 exact (card_roots_biPoly_le hRel_ne T hRel_eval).trans hRel_deg
private theorem low_scalar_list_6410 [ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430.ExpenseProof69] [ProximityPrize.SubmissionBinaryLower.T60.MoveProof69] (core:B6407NativeLabelAssembly.JetStabilizedPricing) (u:I→K) (T:Finset (K[X]))
  (hT: ∀ P∈T,P.natDegree≤ wY∧A≤(fits u P).card)
  (shell: ∀ P∈T,LowFits6410 u P):
  T.card≤24_000_000_000_050_707:=by
 classical
 obtain ⟨Q0,hQ0_ne,hQ0_deriv,hQ0_deg,hQ0_wdeg,interpolate⟩:=B6430ScalarFirst.scalar_first u
 have hQ0_van: ∀ P∈T,evalContact Q0 P=0:=fun P hP=>
  interpolate P ⟨(hT P hP).1,by rw[← fits_eq u P];exact (hT P hP).2⟩
 let facs:=UniqueFactorizationMonoid.normalizedFactors Q0
 let facs0:=facs.filter fun F=> F.natDegree=0
 let facs1:=facs.filter fun F=> 1≤ F.natDegree
 have hfacs_split:facs=facs0+facs1:=by
  ext F;simp only[facs0,facs1,Multiset.count_add,Multiset.count_filter]
  by_cases h0:F.natDegree=0
  ·simp[h0]
  ·simp[h0,show 1≤ F.natDegree by omega]
 obtain ⟨uQ,huQ⟩:=UniqueFactorizationMonoid.prod_normalizedFactors (a:=Q0) hQ0_ne
 have hQ0_fac:facs0.prod*facs1.prod*(uQ:ContactPoly K)=Q0:=by
  rw[← Multiset.prod_add,← hfacs_split];exact huQ
 have hfacs0_deg0:facs0.prod.natDegree=0:=by
  have hgen: ∀ m:Multiset (ContactPoly K),(∀ F∈m,F.natDegree=0)→m.prod.natDegree=0:=by
   intro m;induction m using Multiset.induction_on with
   | empty=> intro _;simp
   | cons a s ih=>
     intro h;rw[Multiset.prod_cons]
     exact Nat.eq_zero_of_le_zero (Polynomial.natDegree_mul_le.trans
      (by rw[h a (Multiset.mem_cons_self a s),ih (fun x hx=> h x (Multiset.mem_cons_of_mem hx))]))
  exact hgen facs0 fun F hF=> (Multiset.mem_filter.mp hF).2
 let G0:BiPoly K:=facs0.prod.coeff 0
 have hfacs0_eq:facs0.prod=Polynomial.C G0:=Polynomial.eq_C_of_natDegree_eq_zero hfacs0_deg0
 have hG0_ne:G0≠0:=fun h0=> hQ0_ne (by rw[← hQ0_fac,hfacs0_eq,h0,map_zero,zero_mul,zero_mul])
 -- Constant factors and positive-degree factors share a single weight.
 -- Sum over the distinct factors. Repetitions add weight but no new roots.
 have hGcharge : G0.natDegree * 1048574 ≤ wdeg wY (Polynomial.C G0) := by
  have h0 : (Polynomial.C G0 : ContactPoly K).coeff 0 ≠ 0 := by
   simpa only [Polynomial.coeff_C_zero] using hG0_ne
  have h := B6401PointSurplus.wdegBi_coeff_le_of_wdeg
   (le_rfl : wdeg wY (Polynomial.C G0) ≤ _) 0 h0
  rw [Polynomial.coeff_C_zero] at h
  have g := wdegBi_ge_natDegree_mul wY G0 hG0_ne
  rw [zero_mul, add_zero] at h
  exact (Nat.mul_le_mul_left _ (by decide : 1048574 ≤ wY)).trans (g.trans h)
 have hbudget :
     (∑ F∈facs1.toFinset,F.natDegree) ≤ 3 ∧
     G0.natDegree * 1048574 + (∑ F∈facs1.toFinset,wdeg wY F) ≤ 20653757 := by
  have hsum : ∀ m : Multiset (ContactPoly K), m.prod ≠ 0 →
      (∑ F∈m.toFinset,F.natDegree) ≤ m.prod.natDegree ∧
      (∑ F∈m.toFinset,wdeg wY F) ≤ wdeg wY m.prod := by
   intro m
   induction m using Multiset.induction_on with
   | empty => simp
   | cons a t ih =>
     rw [Multiset.prod_cons]
     intro ne
     have ha := left_ne_zero_of_mul ne
     have ht := right_ne_zero_of_mul ne
     obtain ⟨d,w⟩ := ih ht
     rw [Multiset.toFinset_cons, Polynomial.natDegree_mul ha ht, wdeg_mul wY ha ht]
     by_cases hm : a ∈ t.toFinset
     · rw [Finset.insert_eq_of_mem hm]
       omega
     · rw [Finset.sum_insert hm, Finset.sum_insert hm]
       exact ⟨Nat.add_le_add_left d _, Nat.add_le_add_left w _⟩
  have hf1_ne:facs1.prod≠0:=fun h0=> hQ0_ne (by rw[← hQ0_fac,h0,mul_zero,zero_mul])
  have hf0_ne:facs0.prod≠0:=fun h0=> hQ0_ne (by rw[← hQ0_fac,h0,zero_mul,zero_mul])
  obtain ⟨d,w⟩ := hsum facs1 hf1_ne
  have hd := hQ0_deg
  have hw : wdeg wY Q0 ≤ 20653757 := hQ0_wdeg
  rw [← hQ0_fac, Polynomial.natDegree_mul (mul_ne_zero hf0_ne hf1_ne) uQ.ne_zero,
      Polynomial.natDegree_mul hf0_ne hf1_ne] at hd
  rw [← hQ0_fac, wdeg_mul wY (mul_ne_zero hf0_ne hf1_ne) uQ.ne_zero,
      wdeg_mul wY hf0_ne hf1_ne, hfacs0_eq] at hw
  omega
 have hT_cover:T ⊆ (T.filter fun P=> G0.eval P=0) ∪
   facs1.toFinset.biUnion (fun F0=> T.filter fun P=> evalContact F0 P=0):=by
  intro P hP
  have h0:=hQ0_van P hP
  rw[← hQ0_fac,evalContact_mul,evalContact_mul,hfacs0_eq] at h0
  have hu_ne:evalContact (uQ:ContactPoly K) P≠0:=by
   rcases uQ.isUnit with ⟨v,hv⟩;intro h0'
   have h1:evalContact (1:ContactPoly K) P=0:=by
    have hv1:=congrArg (fun q=> evalContact q P) v.mul_inv
    rw[evalContact_mul,hv,h0',zero_mul] at hv1;exact hv1.symm
   have:evalContact (1:ContactPoly K) P=1:=by unfold evalContact;simp
   rw[this] at h1;exact one_ne_zero h1
  have h01:=(mul_eq_zero.mp h0).resolve_right hu_ne
  rcases mul_eq_zero.mp h01 with hG | hFprod
  ·exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hP,by simpa [evalContact] using hG⟩)
  ·have hex: ∃ F0∈facs1,evalContact F0 P=0:=by
    have hgen: ∀ m:Multiset (ContactPoly K),evalContact m.prod P=0 → ∃ F0∈m,evalContact F0 P=0:=by
     intro m;induction m using Multiset.induction_on with
     | empty=> intro h;unfold evalContact at h;simp at h
     | cons a s ih=>
       intro h;rw[Multiset.prod_cons,evalContact_mul] at h
       rcases mul_eq_zero.mp h with ha | hs
       ·exact ⟨a,Multiset.mem_cons_self a s,ha⟩
       ·obtain ⟨F0,hF0,hev⟩:=ih hs;exact ⟨F0,Multiset.mem_cons_of_mem hF0,hev⟩
    exact hgen facs1 hFprod
   obtain ⟨F0,hF0,hev⟩:=hex
   exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨F0,Multiset.mem_toFinset.mpr hF0,
    Finset.mem_filter.mpr ⟨hP,hev⟩⟩)
 have hfac_bound: ∀ F0∈facs1.toFinset,
   (T.filter fun P=> evalContact F0 P=0).card * 1048574 ≤
     8_000_000_000_016_896 * 1048574 * F0.natDegree + wdeg wY F0:=by
  intro F0 hF0
  have hF0_mem:F0∈facs1:=Multiset.mem_toFinset.mp hF0
  have hirr:Irreducible F0:=UniqueFactorizationMonoid.irreducible_of_normalized_factor F0 (Multiset.mem_filter.mp hF0_mem).1
  have hd1:1≤ F0.natDegree:=(Multiset.mem_filter.mp hF0_mem).2
  have hdvd:F0∣Q0:=UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (Multiset.mem_filter.mp hF0_mem).1
  rcases hdvd with ⟨Q',hQ'⟩
  have hQ'_ne:Q'≠0:=fun h0=> hQ0_ne (by rw[hQ',h0,mul_zero])
  have hd3:F0.natDegree≤3:=by
   have h:=Polynomial.natDegree_mul hirr.ne_zero hQ'_ne;rw[← hQ'] at h;omega
  have hWF:wdeg wY F0≤20653757:=by
   have h:=wdeg_mul wY hirr.ne_zero hQ'_ne;rw[← hQ'] at h
   change wdeg wY Q0≤20653757 at hQ0_wdeg;omega
  let U:=T.filter fun P=> evalContact F0 P=0
  have hU: ∀ P∈U,P.natDegree≤ wY∧A≤(fits u P).card∧evalContact F0 P=0:=fun P hP=>
   ⟨(hT P (Finset.mem_filter.mp hP).1).1,(hT P (Finset.mem_filter.mp hP).1).2,(Finset.mem_filter.mp hP).2⟩
  by_cases hDF:contactDeriv F0≠0
  ·have hc:=card_roots_contactDeriv_ne_zero hirr hd1 hd3 hWF hDF U (fun P hP=> (hU P hP).2.2)
   exact (Nat.mul_le_mul_right 1048574 hc).trans
    ((by decide : 140 * 1048574 ≤ 8_000_000_000_016_896 * 1048574).trans
    ((Nat.le_mul_of_pos_right _ hd1).trans (Nat.le_add_right _ _)))
  ·push Not at hDF
   rcases (show F0.natDegree=1∨F0.natDegree=2∨F0.natDegree=3 by omega) with hd | hd | hd
   ·rw[hd,mul_one]
    exact linear_scalar_6410 core u F0 hirr hDF hd hWF U hU (fun P hP=> shell P (Finset.mem_filter.mp hP).1)
   ·have hc := quadratic_scalar_6410 u F0 hirr hDF hd (hWF.trans (by decide)) U hU
    exact (Nat.mul_le_mul_right 1048574 hc).trans
     ((by decide : 1500000000050 * 1048574 ≤ 8_000_000_000_016_896 * 1048574).trans
     ((Nat.le_mul_of_pos_right _ hd1).trans (Nat.le_add_right _ _)))
   ·have hc := cubic_scalar_6410 u F0 hirr hDF hd (hWF.trans (by decide)) U hU
    exact (Nat.mul_le_mul_right 1048574 hc).trans
     ((by decide : 50000000016 * 1048574 ≤ 8_000_000_000_016_896 * 1048574).trans
     ((Nat.le_mul_of_pos_right _ hd1).trans (Nat.le_add_right _ _)))
 have hconst:(T.filter fun P=> G0.eval P=0).card≤G0.natDegree:=
  card_roots_biPoly_le hG0_ne _ (fun P hP=> (Finset.mem_filter.mp hP).2)
 have total := (Finset.card_le_card hT_cover).trans
   ((Finset.card_union_le _ _).trans (Nat.add_le_add hconst Finset.card_biUnion_le))
 have paid := Finset.sum_le_sum hfac_bound
 rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at paid
 obtain ⟨deg,weight⟩ := hbudget
 omega
theorem scalar_list_at_1480504 [ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430.ExpenseProof69] [ProximityPrize.SubmissionBinaryLower.T60.MoveProof69] (core:B6407NativeLabelAssembly.JetStabilizedPricing):
  B6430ScalarFirst.ScalarListBound 24_000_000_000_053_928:=by
 intro u S agrees
 classical
 let low:=S.filter fun P=> LowFits6410 u P
 let high:=S.filter fun P=> ¬ LowFits6410 u P
 have upper:high.card≤3221:=high_list_johnson u high
  (fun P hP=> (agrees P (Finset.mem_filter.mp hP).1).1)
  (fun P hP=> Nat.le_of_not_gt (Finset.mem_filter.mp hP).2)
 have lower:low.card≤24_000_000_000_050_707:=low_scalar_list_6410 core u low
  (fun P hP=> ⟨(agrees P (Finset.mem_filter.mp hP).1).1,by
   rw[fits_eq u P];exact (agrees P (Finset.mem_filter.mp hP).1).2⟩)
  (fun P hP=> (Finset.mem_filter.mp hP).2)
 have cover:S ⊆ low ∪ high:=by
  intro P hP
  by_cases h:LowFits6410 u P
  ·exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hP,h⟩)
  ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hP,h⟩)
 have tot:=(Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add lower upper))
 omega
theorem scalar_list_6410 [ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430.ExpenseProof69] [ProximityPrize.SubmissionBinaryLower.T60.MoveProof69] (core:B6407NativeLabelAssembly.JetStabilizedPricing):
  B6410Protocol.ScalarListBound 24_000_000_000_053_928:=by
 intro u S agrees
 apply scalar_list_at_1480504 core u S
 intro P hP
 exact ⟨(agrees P hP).1,
  (show B6430ScalarFirst.agreement≤ B6410Radius.agreement by decide).trans (agrees P hP).2⟩
end ProximityPrize.SubmissionBinaryLower.B6410ScalarListComplete
end
namespace ProximityPrize.SubmissionBinaryLower.B6410ProtocolComplete
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 1200000
theorem protocol_with_closure47 [ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430.ExpenseProof69] [ProximityPrize.SubmissionBinaryLower.T60.MoveProof69] (cls:B6407NativeLabelAssembly.Close47):ProtocolClaim 6470 79341076 268435456:=by
 have core:B6407NativeLabelAssembly.JetStabilizedPricing:=B6407NativeLabelAssembly.native_pricing6430 cls
 -- Independent 174-band quadratic construction (Mahmoud514).
 -- This is an active input to assemble_s3, not a check of an unused bound.
 have hquad:B6410FactorCases.QuadraticCount 1_000_000_000_000_000_000:=by
  intro u0 u1 F hirr hD hdeg hf1 hW hZ S P Az hP hmatch hvan
  exact BinaryAllQuadratics6470.all_quadratic_6470 F hirr hD hdeg hW hZ hf1 S P Az
    (fun z hz => (hP z hz).1) hvan
    (fun z hz => (hP z hz).2.1) hmatch (fun z hz => (hP z hz).2.2)
 have hcubic:B6410FactorCases.CubicCount 50_000_100_000_000_000:=by
  intro u₀ u₁ F hirr hD hdeg hW hZ
  exact B6410CubicCase.cubic u₀ u₁ F hirr hD hdeg (hW.trans (by decide)) hZ
 obtain ⟨mcaCap,hbudget,hLine⟩:=B6410FactorAssembly.assemble_s3
  (B6410LinearComplete.linear_bound_6410 core) hquad hcubic
  (by decide) (by decide)
  (by decide +kernel:B6410FactorAssembly.lineCap
   6_140_000_000_000_000_000 12_280_000_000_000_000_000
   1_000_000_000_000_000_000 50_000_100_000_000_000+24_000_000_000_053_928≤2^64)
 exact B6410Protocol.protocolClaim6410_of_lineAndList
  (mcaCap:=mcaCap) (listCap:=24_000_000_000_053_928)
  (by omega) hbudget hLine (B6410ScalarListComplete.scalar_list_6410 core)

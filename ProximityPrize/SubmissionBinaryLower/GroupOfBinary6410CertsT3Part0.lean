import ProximityPrize.SubmissionBinaryLower.GroupOfLargeScalar6430
import ProximityPrize.SubmissionBinaryLower.Binary6410CertsT1T2
import ProximityPrize.SubmissionBinaryLower.GradedTail6410
import ProximityPrize.SubmissionBinaryLower.NativeJetProtocol6407





set_option Elab.async false
section
namespace ProximityPrize.SubmissionBinaryLower.B6410LinearComplete
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor B6402MixedDegree
open B6407HybridP64 (A BadOn6407 linePow)
open B6401FactorBound (G_val wdegBiDom_coeff_le_of_wdeg wdegBiDom_ge_natDegree_mul)
open B6407NativeLabelAssembly
open scoped Classical
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem wf_bounds {F:ContactPoly (Polynomial K)}
  (hirr:Irreducible F) (hslope:F.natDegree=1)
  (hquart:(F.coeff 1).natDegree=4)
  (hlt:(wdeg wY F:ℚ)/(wY:ℚ)<28/5):
  5242874≤ wdeg wY F∧wdeg wY F<5872020:=by
 have hf1_ne:F.coeff 1≠0:=by
  rw[← hslope,Polynomial.coeff_natDegree]
  exact Polynomial.leadingCoeff_ne_zero.mpr hirr.ne_zero
 have hw1:B6401SmallAlg.wdegBiDom wY (F.coeff 1)+(wY-1)≤ wdeg wY F:=by
  simpa only [one_mul] using wdegBiDom_coeff_le_of_wdeg (le_rfl:wdeg wY F≤ wdeg wY F) 1 hf1_ne
 have h1:=wdegBiDom_ge_natDegree_mul wY (F.coeff 1) hf1_ne
 rw[hquart] at h1
 have hwQ:(0:ℚ)<(wY:ℚ):=by norm_num[wY]
 have hmul:(wdeg wY F:ℚ)*5<28*(wY:ℚ):=by
  have:=(div_lt_div_iff₀ hwQ (by norm_num:(0:ℚ)<5)).mp hlt
  linarith
 have hnat:wdeg wY F*5<28*wY:=by exact_mod_cast hmul
 have hw:wY=1048575:=rfl
 rw[hw] at hw1 h1 hnat ⊢
 omega
private theorem retained_bound (core:JetStabilizedPricing)
  {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (seed:wYZ q f.F≤1902) (lo:5242874≤ f.WF)
  (hi:f.WF<5872020) (height:mixed q f.F≤42*q)
  (charge:B6407LabelAlphabet.charge f<237600)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (deg: ∀ z∈S,(P z).natDegree≤ wY)
  (onF: ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
  (many: ∀ z∈S,A≤(Az z).card)
  (agree: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (bad: ∀ z∈S,BadOn6407 u₀ u₁ (Az z)):
  S.card≤6_140_000_000_000_000_000*q:=by
 classical
 obtain ⟨excluded,loss,native⟩:=
  retained_supply hq f lo hi.le seed (by omega) S P Az deg onF many agree
 let retained:=S \ excluded
 let very:Prop:=449300≤ f.WF-5242874+4*B6407GateOrdinary.count f.k 0+2*B6407GateOrdinary.count f.k 1
 let ultra:Prop:=429000≤ f.WF-5242874+4*B6407GateOrdinary.count f.k 0+2*B6407GateOrdinary.count f.k 1
 let threshold (size:ℕ):ℤ:=if ultra then ((if very then (53500-((min 8300 (3*((f.WF-5242874+4*B6407GateOrdinary.count f.k 0+2*B6407GateOrdinary.count f.k 1)-449300)/10):ℕ):ℤ)-(B6407GateOrdinary.count f.k 3:ℤ)/204) else (57000-((min 3500 (((f.WF-5242874+4*B6407GateOrdinary.count f.k 0+2*B6407GateOrdinary.count f.k 1)-429000)/5):ℕ):ℤ)))-(B6407GateOrdinary.count f.k 3:ℤ)/3)-((size-1477860:ℕ):ℤ) else (if BLarge0X42.shortBand f.WF f.k then 72501 else 79501)
 have gt (size:ℕ):threshold size≤(if BLarge0X42.shortBand f.WF f.k then 72501 else 79501):=by unfold threshold;split_ifs<;>omega
 let large:=retained.filter fun z=> threshold (Az z).card≤ G_val f.WF f.k (Az z)
 let small:=retained.filter fun z=> G_val f.WF f.k (Az z)<threshold (Az z).card
 have largeBound:large.card≤481_000_000_000_000_000*q:=by
  by_cases hu:ultra
  ·by_cases hv:very
   ·have profile:449300+0*BUltra0X42.orderCount f.k 3 ≤
      f.WF-5242874+4*BUltra0X42.orderCount f.k 0+2*BUltra0X42.orderCount f.k 1:=by
     simpa only [very,B6407GateOrdinary.count,BUltra0X42.orderCount,zero_mul,Nat.add_zero] using hv
    exact (BUltra0X42.labels hq f lo hi height charge large P Az
     (fun z hz=> native z (Finset.mem_filter.mp hz).1)
     (fun z hz=> bad z (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).1)
     (by omega) (by omega) profile (fun z hz=> by simpa only [threshold,if_pos hu,if_pos hv,show BUltra0X42.orderCount=B6407GateOrdinary.count from rfl] using (Finset.mem_filter.mp hz).2)).trans (Nat.mul_le_mul_right q (by decide))
   ·have profile:429000+0*BUltra1X42.orderCount f.k 3 ≤
      f.WF-5242874+4*BUltra1X42.orderCount f.k 0+2*BUltra1X42.orderCount f.k 1:=by
     simpa only [ultra,B6407GateOrdinary.count,BUltra1X42.orderCount,zero_mul,Nat.add_zero] using hu
    exact (BUltra1X42.labels hq f lo hi height charge large P Az
     (fun z hz=> native z (Finset.mem_filter.mp hz).1)
     (fun z hz=> bad z (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).1)
     (by omega) (by omega) (by have z:=lt_of_not_ge hv;change _<449300 at z;unfold BUltra1X42.orderCount;unfold B6407GateOrdinary.count at z;omega) profile (fun z hz=> by simpa only [threshold,if_pos hu,if_neg hv,show BUltra1X42.orderCount=B6407GateOrdinary.count from rfl] using (Finset.mem_filter.mp hz).2)).trans (Nat.mul_le_mul_right q (by decide))
  exact B6430Large.labels hq f lo hi height charge large P Az
    (fun z hz=> native z (Finset.mem_filter.mp hz).1)
    (fun z hz=> bad z (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).1)
    (by have z:=lt_of_not_ge hu;change _<429000 at z;unfold BLarge0X42.orderCount;unfold B6407GateOrdinary.count at z;omega) (fun z hz=> by simpa only [threshold,if_neg hu] using (Finset.mem_filter.mp hz).2)
 have back {z:K} (hz:z∈small):z∈S:=
  (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).1
 have smallBound:small.card≤5_659_000_000_000_000_000*q-500_000_000*q:=
  card_le_of_family_payment hq
   (native_small_payment_6430 core hq f lo hi seed height charge small P Az
    (fun z hz=> native z (Finset.mem_filter.mp hz).1) (fun z hz=> bad z (back hz))
    (fun z hz=> lt_of_lt_of_le (Finset.mem_filter.mp hz).2 (gt (Az z).card))
    (fun hu z hz=> by
     have hu':ultra:=hu
     simpa only [threshold,if_pos hu',very] using (Finset.mem_filter.mp hz).2))
   (fun z hz=> deg z (back hz)) (fun z hz=> many z (back hz))
   (fun z hz=> agree z (back hz)) (fun z hz=> bad z (back hz))
 have cover:S ⊆ excluded ∪ (large ∪ small):=by
  intro z hz
  by_cases he:z∈excluded
  ·exact Finset.mem_union_left _ he
  ·have hr:z∈retained:=Finset.mem_sdiff.mpr ⟨hz,he⟩
   apply Finset.mem_union_right
   rcases lt_or_ge (G_val f.WF f.k (Az z)) (threshold (Az z).card) with gap | gap
   ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr,gap⟩)
   ·exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr,gap⟩)
 have total:=(Finset.card_le_card cover).trans
  ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le large small) _))
 omega
private theorem hard_quartic_model_bound (core:JetStabilizedPricing)
  {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (seed:wYZ q f.F≤1902) (lo:5242874≤ f.WF) (hi:f.WF<5872020)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (deg: ∀ z∈S,(P z).natDegree≤ wY)
  (onF: ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
  (many: ∀ z∈S,A≤(Az z).card)
  (agree: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (bad: ∀ z∈S,BadOn6407 u₀ u₁ (Az z)):
  S.card≤6_140_000_000_000_000_000*q:=by
 have fitted z hz i hi:=(agree z hz i).mp hi
 by_cases dense:118*q+1≤ mixed q f.F
 ·have bound:=BinaryHighFactor6410.high_factor hq f seed lo hi.le dense
   S P Az deg many fitted onF bad
  omega
 rcases B6410GroupedAlphabet.labels_or_small hq f (by omega) S P Az deg onF many agree bad with
  bound | twiceCharge
 ·omega
 have charge:B6407LabelAlphabet.charge f<237600:=by
  unfold B6407LabelAlphabet.charge B6410GroupedAlphabet.twiceCharge at *
  omega
 by_cases sparse:42*q+1≤ mixed q f.F
 ·have threes:(B6407LabelAlphabet.forced f).card≤79200:=by
   unfold B6407LabelAlphabet.charge at charge
   omega
  rcases sparse_width60 f lo hi.le seed S P Az deg onF many agree with small | orders
  ·omega
  have bound:=BinaryHighFactor6410.high_factor_of_low_orders60 hq f seed lo hi.le
   sparse threes orders S P Az deg many fitted onF bad
  omega
 exact retained_bound core hq f seed lo hi (by omega) charge S P Az deg onF many agree bad
theorem linear_bound_6410 (core:B6407NativeLabelAssembly.JetStabilizedPricing):
  B6410FactorCases.LinearFactorBound 6_140_000_000_000_000_000 12_280_000_000_000_000_000:=by
 classical
 intro u₀ u₁ q hq F irr invariant slope hw _ hz S P Az deg onF many agree bad
 let W:=wdeg wY F
 obtain ⟨fc,hF_eq,_⟩:=
  (mem_kerD_iff_exists_unique_coords (wY:=wY) (W:=W) (s:=1) (by decide) F).mp
   ⟨invariant,slope.le,le_rfl⟩
 by_cases case4:(F.coeff 1).natDegree=4∧(F.coeff 0).natDegree≤5∧(W:ℚ)/wY<28/5
 ·obtain ⟨hquart,hdeg0,hlt⟩:=case4
  have ⟨hlo,hhi⟩:=wf_bounds irr slope hquart hlt
  have hdeg_all: ∀ j,(F.coeff j).natDegree≤5:=by
   intro j
   rcases (show j=0∨j=1∨2≤ j by omega) with rfl | rfl | hj2
   ·exact hdeg0
   ·omega
   ·rw[Polynomial.coeff_eq_zero_of_natDegree_lt (by omega:F.natDegree<j)];simp
  let Loc (i:I):LocalPoly (Polynomial K):=
   B6402PrimarySystem.localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) fc
  have hLoc_ne (i:I):Loc i≠0:=
   B6401PointSurplus.localShift_ne_zero (Polynomial.C (BinaryIRSProfile.domain i)) (linePow u₀ u₁ q i) fc
    (hF_eq ▸ irr.ne_zero)
  let k (i:I):ℕ:=B6401PointSurplus.exactTwOrd (Loc i)
  let f:Model u₀ u₁ q:={
   WF:=W
   fc:=fc
   F:=F
   eq:=hF_eq
   fw:=rfl
   qz:=hz.trans (by decide)
   slope:=slope
   invariant:=invariant
   irreducible:=irr
   lifted:=B6401Main.irreducible_liftCRat_of_irred irr (by omega)
   degree:=hdeg_all
   quartic:=hquart
   k:=k
   ord:=fun i=> B6401PointSurplus.twOrdGE_exactTwOrd (hLoc_ne i)
   exactOrd:=fun i=> B6401PointSurplus.exists_twCoeff_exactTwOrd (hLoc_ne i)
   lower:=(by decide:wY-1≤5242874).trans hlo
  }
  have hcard_cap:S.card≤6_140_000_000_000_000_000*q:=
   hard_quartic_model_bound core hq f (f.qz.trans (by decide)) hlo hhi S P Az deg onF many agree bad
  have hQ:(S.card:ℚ)≤((6_140_000_000_000_000_000*q:ℕ):ℚ):=by exact_mod_cast hcard_cap
  rcases hq with rfl | rfl<;>(simp only[↓reduceIte,show (2:ℕ)≠1 by decide];norm_num at hQ ⊢;linarith)
 ·have hW_cMax:(W:ℚ)/(wY:ℚ)≤ B6410CertsT1T2.cMax:=by
   rw[div_le_iff₀ (by decide:(0:ℚ)<wY)]
   have hnat:W≤20751299:=by omega
   have h:(W:ℚ)≤20751299:=by exact_mod_cast hnat
   norm_num[wY,B6410CertsT1T2.cMax]
   linarith
  have seed:wYZ q F≤468:=by omega
  have ci:=B6410CertsT1T2.small_linear (D_ZF:=468) u₀ u₁ hq hW_cMax le_rfl fc
   (hF_eq ▸ B6401Main.irreducible_liftCRat_of_irred irr (by omega))
   (hF_eq ▸ slope) (by rw[← hF_eq]) (hF_eq ▸ seed) S P Az deg (hF_eq ▸ onF) many agree bad (hF_eq ▸ case4)
  rcases hq with rfl | rfl<;>(simp only[↓reduceIte,show (2:ℕ)≠1 by decide];exact ci.trans (by norm_num))
end ProximityPrize.SubmissionBinaryLower.B6410LinearComplete

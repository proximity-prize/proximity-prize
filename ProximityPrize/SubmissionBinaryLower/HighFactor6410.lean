import ProximityPrize.SubmissionBinaryLower.HasseEliminantRoot6407

set_option linter.all false

/-! Agreement-specialized ArkLib and P64 pricing for 64.10, and the high-height
resultant ticket. Re-exports the `A = 1478101` ArkLib/P64 pricing machinery from
`Binary6407Hybrid12` and `B6407CapSound`. -/
namespace ProximityPrize.SubmissionBinaryLower
namespace B6410HybridP64
abbrev A:ℕ:=B6407HybridP64.A
abbrev arklibBoundPowQ:=B6407HybridP64.arklibBoundPowQ
abbrev card_le_of_biPoly_pow:= @B6407HybridP64.card_le_of_biPoly_pow
end B6410HybridP64
namespace B6410CapSound
end B6410CapSound
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.BinaryHighFactor6410
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402DimensionBudget B6402QuotientSpace B6402SeedCoordinates B6402MixedDegree B6402ResidualGap
open B6402HardFactor BinaryWeightedMultiplicity BCHKSSubstitutionVanish P64Caps.Weighted
open B6410HybridP64 (A)
open B6407HybridP64 (BadOn6407 linePow)
open scoped BigOperators
set_option maxHeartbeats 500000
set_option maxRecDepth 3000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private abbrev m:ℕ:=2300
private abbrev s:ℕ:=1601
private abbrev W:ℕ:=2*m*A-1
private abbrev minWF:ℕ:=5*wY-1
private abbrev maxWF:ℕ:=5872020
private abbrev delay (q:ℕ):ℕ:=q*max (W/(wY-1)) (s+2*m)
private abbrev B:ℕ:=(W+s*(maxWF-(wY-1)))/wY
private abbrev seedCap (q:ℕ):ℕ:=(s+1)*(1902+q)+delay q
theorem source_mono {w xWt yWt d q T:ℕ} (hw:1< w) (hXY:xWt≤ yWt)
  (cap:q*(yWt/(w-1))≤ T+1):
  sourceSize w xWt d q T≤sourceSize w yWt d q T:=by
 have capX:=(Nat.mul_le_mul_left q (Nat.div_le_div_right hXY)).trans cap
 rw[←sourceSize_eq w xWt d q T hw capX,←sourceSize_eq w yWt d q T hw cap]
 apply Int.ofNat_le.mpr
 let lift (e:KerDIdx w xWt d):KerDIdx w yWt d:=by
  refine ⟨e.1,?_⟩
  rcases e with ⟨⟨a,b,c,f⟩,he⟩
  have h:=(mem_kerDIdxFinset_iff w xWt d (by omega) a b c f).mp he
  exact (mem_kerDIdxFinset_iff w yWt d (by omega) a b c f).mpr ⟨h.1,h.2.1,h.2.2.trans hXY⟩
 let incl (e:Slots w xWt d q T):Slots w yWt d q T:=⟨lift e.1,e.2⟩
 apply Fintype.card_le_of_injective incl
 rintro ⟨e,i⟩ ⟨f,j⟩ h
 have ef:e=f:=Subtype.ext (congrArg (fun z:Slots w yWt d q T=> z.1.val) h)
 subst f
 exact congrArg (Sigma.mk e) (Fin.ext (congrArg (fun z:Slots w yWt d q T=> z.2.val) h))
open B6402LocalMoments
set_option maxRecDepth 8000
private theorem globalCost69_0:varsKerDExact wY W s=13635785592332940 ∧ gMoment wY W s=36044188831600226400:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_1:varsKerDExact wY (W-5242874) (s-1)=13605718564449169 ∧ gMoment wY (W-5242874) (s-1)=35937810754102558728:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_2:varsKerDExact wY (W-5244608) (s-1)=13605710687894623 ∧ gMoment wY (W-5244608) (s-1)=35937782252227508526:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_3:varsKerDExact wY (W-5246614) (s-1)=13605701575802109 ∧ gMoment wY (W-5246614) (s-1)=35937749279470097508:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_4:varsKerDExact wY (W-5248934) (s-1)=13605691037390029 ∧ gMoment wY (W-5248934) (s-1)=35937711145473490548:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_5:varsKerDExact wY (W-5251618) (s-1)=13605678845537433 ∧ gMoment wY (W-5251618) (s-1)=35937667028384312496:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_6:varsKerDExact wY (W-5254722) (s-1)=13605664745868857 ∧ gMoment wY (W-5254722) (s-1)=35937616007726783184:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_7:varsKerDExact wY (W-5258312) (s-1)=13605648438584647 ∧ gMoment wY (W-5258312) (s-1)=35937556998654447414:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_8:varsKerDExact wY (W-5262464) (s-1)=13605629578460959 ∧ gMoment wY (W-5262464) (s-1)=35937488751950174958:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_9:varsKerDExact wY (W-5267268) (s-1)=13605607756680083 ∧ gMoment wY (W-5267268) (s-1)=35937409788277890546:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_10:varsKerDExact wY (W-5272824) (s-1)=13605582519000119 ∧ gMoment wY (W-5272824) (s-1)=35937318463930843878:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_11:varsKerDExact wY (W-5279250) (s-1)=13605553329415625 ∧ gMoment wY (W-5279250) (s-1)=35937212839335069600:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_12:varsKerDExact wY (W-5286684) (s-1)=13605519561072779 ∧ gMoment wY (W-5286684) (s-1)=35937090646175252298:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_13:varsKerDExact wY (W-5295282) (s-1)=13605480505354217 ∧ gMoment wY (W-5295282) (s-1)=35936949320268861504:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_14:varsKerDExact wY (W-5305228) (s-1)=13605435326454843 ∧ gMoment wY (W-5305228) (s-1)=35936785837195476666:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_15:varsKerDExact wY (W-5316732) (s-1)=13605383070466667 ∧ gMoment wY (W-5316732) (s-1)=35936596745170922154:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_16:varsKerDExact wY (W-5330038) (s-1)=13605322635729853 ∧ gMoment wY (W-5330038) (s-1)=35936378076871067236:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_17:varsKerDExact wY (W-5345430) (s-1)=13605252731130205 ∧ gMoment wY (W-5345430) (s-1)=35936125157258621060:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_18:varsKerDExact wY (W-5363234) (s-1)=13605171872145529 ∧ gMoment wY (W-5363234) (s-1)=35935832603933517648:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_19:varsKerDExact wY (W-5383828) (s-1)=13605078342043843 ∧ gMoment wY (W-5383828) (s-1)=35935494205642280866:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_20:varsKerDExact wY (W-5407648) (s-1)=13604970160679263 ∧ gMoment wY (W-5407648) (s-1)=35935102798081959406:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_21:varsKerDExact wY (W-5435202) (s-1)=13604845020909337 ∧ gMoment wY (W-5435202) (s-1)=35934650033853701744:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_22:varsKerDExact wY (W-5467072) (s-1)=13604700279511807 ∧ gMoment wY (W-5467072) (s-1)=35934126349598981134:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem localCost69_0:rankKerD m s=6210043350 ∧ localMoment m s=13266655293200:=
 fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localCost69_1:rankKerD (m-0) (s-1)=6207152550 ∧ localMoment (m-0) (s-1)=13257857612700:=
 fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localCost69_2:rankKerD (m-1) (s-1)=6201071050 ∧ localMoment (m-1) (s-1)=13240930404200:=
 fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localCost69_3:rankKerD (m-2) (s-1)=6194992751 ∧ localMoment (m-2) (s-1)=13224017913898:=
 fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localCost69_4:rankKerD (m-3) (s-1)=6188917653 ∧ localMoment (m-3) (s-1)=13207120135392:=
 fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_cofactor {q k:ℕ} (hq:q=1∨q=2) (hk:k≤3):
  localSize (m-3) (s-1) q (delay q)≤localSize (m-k) (s-1) q (delay q):=by
 rcases hq with rfl | rfl<;>interval_cases k<;>
  simp only[localSize,localCost69_1.1,localCost69_1.2,localCost69_2.1,localCost69_2.2,localCost69_3.1,localCost69_3.2,localCost69_4.1,localCost69_4.2] <;> decide +kernel
private def surplus (q H:ℕ):ℤ:=
 sourceSize wY W s q (H+delay q)-sourceSize wY (W-minWF) (s-1) q (delay q)
  - (N:ℤ)*(localSize m s q (H+delay q)-localSize (m-3) (s-1) q (delay q))
private theorem scalar {q H:ℕ} (hq:q=1∨q=2) (hH:120*q+1≤ H):0< surplus q H:=by
 have start:0< surplus q (120*q+1):=by
  unfold surplus minWF
  change 0<sourceSize wY W s q (120*q+1+delay q)-sourceSize wY (W-5242874) (s-1) q (delay q) - (N:ℤ)*(localSize m s q (120*q+1+delay q)-localSize (m-3) (s-1) q (delay q))
  simp only[sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_1.1,globalCost69_1.2,localCost69_0.1,localCost69_0.2,localCost69_4.1,localCost69_4.2]
  rcases hq with rfl | rfl<;>decide +kernel
 let slope:ℤ:=(varsKerDExact wY W s:ℤ)-(N:ℤ)*rankKerD m s
 have slope_nonneg:0≤ slope:=by dsimp only[slope];rw[globalCost69_0.1,localCost69_0.1];decide +kernel
 have step:surplus q H=surplus q (120*q+1)+slope*((H:ℤ)-(120*q+1:ℕ)):=by
  unfold surplus slope sourceSize localSize
  push_cast
  ring
 rw[step]
 have h:(0:ℤ)≤(H:ℤ)-(120*q+1:ℕ):=sub_nonneg.mpr (by exact_mod_cast hH)
 exact add_pos_of_pos_of_nonneg start (mul_nonneg slope_nonneg h)
private theorem interpolation_budget {q H WF:ℕ} (hq:q=1∨q=2) (high:120*q+1≤ H)
  (wf:minWF≤ WF) (k:I→ℕ) (hk: ∀ i,k i≤3):
  (∑ i,(localSize (mult m 0 (k i)) s q (H+delay q) -
   localSize (mult m 0 (k i)-k i) (s-1) q (H+delay q-H))) <
  sourceSize wY W s q (H+delay q)-sourceSize wY (W-WF) (s-1) q (H+delay q-H):=by
 have ht:H+delay q-H=delay q:=by omega
 have hm (i:I):mult m 0 (k i)=m:=by simp[mult]
 simp only[ht,hm]
 have fcap:q*((W-minWF)/(wY-1))≤ delay q+1:=by
  exact (((Nat.mul_le_mul_left q (Nat.div_le_div_right (Nat.sub_le W minWF))).trans
   (Nat.mul_le_mul_left q (le_max_left _ _)))).trans (Nat.le_succ _)
 have cf:=source_mono (w:=wY) (xWt:=W-WF) (yWt:=W-minWF) (d:=s-1) (q:=q) (T:=delay q)
  (by decide) (Nat.sub_le_sub_left wf W) fcap
 have cost:=Finset.sum_le_sum (s:=Finset.univ) (fun i (_:i∈(Finset.univ:Finset I))=>
  sub_le_sub_left (local_cofactor hq (hk i)) (localSize m s q (H+delay q)))
 have card:Fintype.card I=N:=by rw[BinaryIRSProfile.card_index];rfl
 simp only[Finset.sum_const,Finset.card_univ,card,nsmul_eq_mul] at cost
 have bound:=scalar hq high
 change 0<_-_-_ at bound
 linarith only[cf,cost,bound]
theorem charge_window (k:I→ℕ) (S:Finset I):
  (-5*(N:ℤ)≤0-∑ i∈S,charge (k i))∧(0-∑ i∈S,charge (k i)≤(N:ℤ)):=by
 have low (i:I) (_:i∈S):(-1:ℤ)≤ charge (k i):=by unfold charge;omega
 have high (i:I) (_:i∈S):charge (k i)≤(5:ℤ):=by unfold charge;omega
 have a:=Finset.sum_le_sum low
 have b:=Finset.sum_le_sum high
 have card:Fintype.card I=N:=by rw[BinaryIRSProfile.card_index];rfl
 have count:S.card≤ N:=card ▸ Finset.card_le_univ S
 simp only[Finset.sum_const,nsmul_eq_mul] at a b
 omega
private theorem ark_ceiling {q:ℕ} (hq:q=1∨q=2):
  max (seedCap q:ℚ) (B6410HybridP64.arklibBoundPowQ q B (seedCap q)) ≤
   if q=1 then 3000000000000000000 else 3000000000000000000:=by
 rcases hq with rfl | rfl<;>decide +kernel
attribute [local irreducible] Polynomial.resultant in
private theorem resultant_seed_bound {L:Type} [Field L] [CharP L 2]
  (F G:ContactPoly (Polynomial L)) (d q H U D:ℕ)
  (hf:mixed q F≤ H) (hg:mixed q G≤ H+D) (hu:H≤ U) (j a:ℕ):
  (((resultant F G 1 d).coeff j).coeff a).natDegree≤(d+1)*U+D:=by
 let p:=((resultant F G 1 d).coeff j).coeff a
 change p.natDegree≤_
 by_cases zero:p=0
 ·rw[zero,Polynomial.natDegree_zero]
  exact Nat.zero_le _
 have ne:p.coeff p.natDegree≠0:=by
  rw[coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr zero
 have hh:=B6402RegularSystem.resultant_weight F G q H (H+D) d hf hg a j p.natDegree ne
 simp only[zero_mul,zero_add,one_mul] at hh
 have hb:p.natDegree≤(d+1)*H+D:=by
  rw[Nat.add_mul,one_mul]
  clear * - hh
  omega
 exact hb.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hu) _)
private theorem ark_below_limit {q:ℕ} (hq:q=1∨q=2):
  (if q=1 then (3000000000000000000:ℚ) else 3000000000000000000)<3001000000000000000:=by
 rcases hq with rfl | rfl<;>decide +kernel
attribute [local irreducible] B6407HybridP64.arklibBoundPowQ Polynomial.resultant in
private theorem ark_from_uniform_budget {u₀ u₁:I→K} {q:ℕ} (qpos:1≤ q)
  (f:Model u₀ u₁ q) (seed:wYZ q f.F≤1902)
  (μ σ weight delayCap wfCap:ℕ) (hi:f.WF≤ wfCap) (hs:1≤σ)
  (wc:q*(weight/(wY-1))≤ delayCap+1) (mc:q*(σ+2*μ)≤ delayCap+1)
  (load:(weight:ℤ)<2*(μ:ℤ)*A)
  (budget:let H:=mixed q f.F
   (∑ i,(localSize (mult μ 0 (f.k i)) σ q (H+delayCap) -
    localSize (mult μ 0 (f.k i)-f.k i) (σ-1) q (H+delayCap-H))) <
   sourceSize wY weight σ q (H+delayCap)-sourceSize wY (weight-f.WF) (σ-1) q (H+delayCap-H))
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (deg: ∀ z∈S,(P z).natDegree≤ wY) (many: ∀ z∈S,A≤(Az z).card)
  (agree: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (onF: ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
  (bad: ∀ z∈S,BadOn6407 u₀ u₁ (Az z)):
  let β:=(weight+σ*(wfCap-(wY-1)))/wY
  let cap:=(σ+1)*(1902+q)+delayCap
  (S.card:ℚ)≤max (cap:ℚ) (B6410HybridP64.arklibBoundPowQ q β cap):=by
 classical
 let H:=mixed q f.F
 let T:=H+delayCap
 have hH:H≤1902+q:=(at_most_input q f.F).trans (by rw[f.slope,mul_one];omega)
 have ht:H≤ T:=Nat.le_add_right _ _
 have tsub:T-H=delayCap:=by omega
 have capW:q*(weight/(wY-1))≤ T-H+1:=by rwa [tsub]
 have capM i:q*(σ+2*mult μ 0 (f.k i))≤ T-H+1:=by
  simpa only [tsub,mult,Nat.sub_zero,Nat.mul_zero,Nat.add_zero] using mc
 have rootLoad:(weight:ℤ)<(2*(μ:ℤ)+3*0)*A-0*(0-(-5*(N:ℤ))):=by simpa only [mul_zero,zero_mul,add_zero,sub_zero] using load
 obtain ⟨G,proper,gW,gT,_,each⟩:=resultant_for_slot (W:=weight) (s:=σ) (m:=μ) (d:=0) (A:=A)
  (by decide:1< wY) hs ht (Nat.zero_le μ)
  BinaryIRSProfile.domain (linePow u₀ u₁ q) (B6407HybridP64.linePow_natDegree_le u₀ u₁ q)
  f.k f.fc f.F f.eq f.fw rfl f.slope f.invariant f.irreducible f.lifted f.ord f.exactOrd
  capW capM budget 0 (-5*(N:ℤ)) (N:ℤ) rootLoad
 let R:=resultant f.F G 1 σ
 have original:=weightedSupportDegree_resultant_le f.F G wY f.WF weight 1 σ f.fw.le gW (by simpa using f.lower)
 have within:weightedSupportDegree R wY≤weight+σ*(f.WF-(wY-1)):=by
  simpa only [R,Nat.one_mul] using original
 have room:=within.trans
  (Nat.add_le_add_left (Nat.mul_le_mul_left σ (Nat.sub_le_sub_right hi (wY-1))) weight)
 have rb:R.natDegree≤(weight+σ*(wfCap-(wY-1)))/wY:=by
  have rcoeff:R.coeff R.natDegree≠0:=by
   rw[coeff_natDegree]
   exact leadingCoeff_ne_zero.mpr proper
  have wr:=coeffWeight_le_of_ne R wY R.natDegree rcoeff
  apply (Nat.le_div_iff_mul_le (by decide:0< wY)).mpr
  rw[Nat.mul_comm]
  exact (Nat.le_add_left _ _).trans (wr.trans room)
 have capR j a:((R.coeff j).coeff a).natDegree≤(σ+1)*(1902+q)+delayCap:=
  resultant_seed_bound f.F G σ q H (1902+q) delayCap le_rfl gT hH j a
 have van z (hz:z∈S):triEval R z (P z)=0:=by
  obtain ⟨low,upper⟩:=charge_window f.k (Az z)
  exact (each z (P z) (Az z) (deg z hz) (many z hz)
   (fun i hi=> by simpa only [B6407HybridP64.eval_linePow] using agree z hz i hi)
   (onF z hz) low upper).1
 exact B6410HybridP64.card_le_of_biPoly_pow u₀ u₁ q qpos R _ _ proper rb capR
  S P Az deg van many agree bad
theorem high_factor {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (seed:wYZ q f.F≤1902)
  (lo:5242874≤ f.WF) (hi:f.WF≤5872020) (high:120*q+1≤ mixed q f.F)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (deg: ∀ z∈S,(P z).natDegree≤ wY) (many: ∀ z∈S,A≤(Az z).card)
  (agree: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (onF: ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
  (bad: ∀ z∈S,BadOn6407 u₀ u₁ (Az z)):
  S.card<3001000000000000000:=by
 have qpos:1≤ q:=by clear * - hq;omega
 have hk i:=BinaryOrderCap.order_le_three (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
 have budget:=interpolation_budget hq high lo f.k hk
 have wc:q*(W/(wY-1))≤ delay q+1:=
  (Nat.mul_le_mul_left q (le_max_left _ _)).trans (Nat.le_succ _)
 have mc:q*(s+2*m)≤ delay q+1:=
  (Nat.mul_le_mul_left q (le_max_right _ _)).trans (Nat.le_succ _)
 apply (Nat.cast_lt (α:=ℚ)).mp
 refine lt_of_le_of_lt ?_ (ark_below_limit hq)
 refine le_trans ?_ (ark_ceiling hq)
 exact ark_from_uniform_budget qpos f seed m s W (delay q) maxWF hi (by decide) wc mc
  (by decide +kernel) budget S P Az deg many agree onF bad
def bandSurplus (v₀ w₀ q H:ℕ):ℤ:=
 sourceSize wY W s q (H+delay q)-sourceSize wY (W-w₀) (s-1) q (delay q)-
  ((N:ℤ)-(v₀:ℤ))*(localSize m s q (H+delay q)-localSize (m-2) (s-1) q (delay q))-
  (v₀:ℤ)*(localSize m s q (H+delay q)-localSize (m-3) (s-1) q (delay q))
private def rebate53 (q:ℕ):ℤ:=if q=1 then 22480965517 else 44955852735
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200
private theorem sparse_scalar53 {q H:ℕ} (v₀ w₀ h₀ r₀:ℕ) (start:0<bandSurplus v₀ w₀ q ((h₀*q+1))+(r₀:ℤ)*rebate53 q)
  (hq:q=1∨q=2) (high:(h₀*q+1)≤ H):
  0< bandSurplus v₀ w₀ q H+(r₀:ℤ)*rebate53 q:=by
 let slope:ℤ:=(varsKerDExact wY W s:ℤ)-(N:ℤ)*rankKerD m s
 have nonnegative:0≤ slope:=by dsimp only[slope];rw[globalCost69_0.1,localCost69_0.1];decide +kernel
 have changeH:bandSurplus v₀ w₀ q H+(r₀:ℤ)*rebate53 q=bandSurplus v₀ w₀ q ((h₀*q+1))+(r₀:ℤ)*rebate53 q+slope*((H:ℤ)-((h₀*q+1):ℕ)):=by
  unfold bandSurplus slope sourceSize localSize
  push_cast
  ring
 rw[changeH]
 exact add_pos_of_pos_of_nonneg start
  (mul_nonneg nonnegative (sub_nonneg.mpr (by exact_mod_cast high)))
private theorem local_price53 {q j:ℕ} (hq:q=1∨q=2) (hj:j≤3):
  localSize (m-2) (s-1) q (delay q)-localSize (m-j) (s-1) q (delay q) ≤
   (if j=3 then localSize (m-2) (s-1) q (delay q)-localSize (m-3) (s-1) q (delay q) else 0)
   - (if j=0 then 2*rebate53 q else 0)-(if j=1 then rebate53 q else 0):=by
 rcases hq with rfl|rfl<;>interval_cases j<;>
  simp only[localSize,localCost69_1.1,localCost69_1.2,localCost69_2.1,localCost69_2.2,localCost69_3.1,localCost69_3.2,localCost69_4.1,localCost69_4.2] <;> decide +kernel
private theorem interpolation53 {q H WF:ℕ} (r₀ w₀:ℕ)
  (start:0<bandSurplus 89600 w₀ q (42*q+1)+(r₀:ℤ)*rebate53 q)
  (hq:q=1∨q=2) (high:42*q+1≤ H) (wf:w₀≤ WF) (k:I→ℕ) (hk:∀ i,k i≤3)
  (count:(Finset.univ.filter fun i=> k i=3).card≤89600)
  (short:r₀≤2*(Finset.univ.filter fun i=> k i=0).card+(Finset.univ.filter fun i=> k i=1).card):
  (∑ i,(localSize (mult m 0 (k i)) s q (H+delay q)-
   localSize (mult m 0 (k i)-k i) (s-1) q (H+delay q-H)))<
   sourceSize wY W s q (H+delay q)-sourceSize wY (W-WF) (s-1) q (H+delay q-H):=by
 have ht:H+delay q-H=delay q:=by omega
 have mi (i:I):mult m 0 (k i)=m:=by simp[mult]
 simp only[ht,mi]
 let a:=localSize m s q (H+delay q)-localSize (m-2) (s-1) q (delay q)
 let b:=localSize (m-2) (s-1) q (delay q)-localSize (m-3) (s-1) q (delay q)
 have bp:0≤ b:=sub_nonneg.mpr (local_cofactor hq (by decide:2≤3))
 let c:=rebate53 q
 have cp:0≤c:=by rcases hq with rfl|rfl<;>decide +kernel
 have site (i:I):
   localSize m s q (H+delay q)-localSize (m-k i) (s-1) q (delay q)≤
    a+(if k i=3 then b else 0)-(if k i=0 then 2*c else 0)-(if k i=1 then c else 0):=by
  have hh:=local_price53 hq (hk i)
  dsimp only[a,b,c]
  linarith only[hh]
 have total:=Finset.sum_le_sum (s:=(Finset.univ:Finset I)) (fun i (_:i∈(Finset.univ:Finset I))=> site i)
 conv_rhs at total =>
  rw[Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_add_distrib,
   ←Finset.sum_filter,←Finset.sum_filter,←Finset.sum_filter]
 have card:Fintype.card I=N:=by rw[BinaryIRSProfile.card_index];rfl
 simp only[Finset.sum_const,nsmul_eq_mul,Finset.card_univ,card] at total
 have vpay:=mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr count) bp
 have rpay:=mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr short) cp
 push_cast at vpay rpay
 have bound:(∑ i:I,(localSize m s q (H+delay q)-localSize (m-k i) (s-1) q (delay q))) ≤
   (N:ℤ)*a+89600*b-(r₀:ℤ)*c:=by
  linarith only[total,vpay,rpay]
 have fcap:q*((W-w₀)/(wY-1))≤ delay q+1:=
  ((Nat.mul_le_mul_left q (Nat.div_le_div_right (Nat.sub_le W w₀))).trans
   (Nat.mul_le_mul_left q (le_max_left _ _))).trans (Nat.le_succ _)
 have cofactor:=source_mono (w:=wY) (xWt:=W-WF) (yWt:=W-w₀) (d:=s-1) (q:=q) (T:=delay q)
  (by decide) (Nat.sub_le_sub_left wf W) fcap
 have surplus:=sparse_scalar53 89600 w₀ 42 r₀ start hq high
 unfold bandSurplus at surplus
 dsimp only[a,b,c] at bound
 push_cast at surplus
 linarith only[bound,cofactor,surplus]
private theorem band72_0 {q:ℕ} (hq:q=1∨q=2):
  0<bandSurplus 89600 5242874 q (42*q+1)+(117694:ℤ)*rebate53 q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_1.1,globalCost69_1.2,localCost69_0.1,localCost69_0.2,localCost69_3.1,localCost69_3.2,localCost69_4.1,localCost69_4.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band72_1 {q:ℕ} (hq:q=1∨q=2):
  0<bandSurplus 89600 5244608 q (42*q+1)+(116691:ℤ)*rebate53 q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_2.1,globalCost69_2.2,localCost69_0.1,localCost69_0.2,localCost69_3.1,localCost69_3.2,localCost69_4.1,localCost69_4.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band72_2 {q:ℕ} (hq:q=1∨q=2):
  0<bandSurplus 89600 5246614 q (42*q+1)+(115531:ℤ)*rebate53 q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_3.1,globalCost69_3.2,localCost69_0.1,localCost69_0.2,localCost69_3.1,localCost69_3.2,localCost69_4.1,localCost69_4.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band72_3 {q:ℕ} (hq:q=1∨q=2):
  0<bandSurplus 89600 5248934 q (42*q+1)+(114189:ℤ)*rebate53 q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_4.1,globalCost69_4.2,localCost69_0.1,localCost69_0.2,localCost69_3.1,localCost69_3.2,localCost69_4.1,localCost69_4.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band72_4 {q:ℕ} (hq:q=1∨q=2):
  0<bandSurplus 89600 5251618 q (42*q+1)+(112637:ℤ)*rebate53 q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_5.1,globalCost69_5.2,localCost69_0.1,localCost69_0.2,localCost69_3.1,localCost69_3.2,localCost69_4.1,localCost69_4.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band72_5 {q:ℕ} (hq:q=1∨q=2):
  0<bandSurplus 89600 5254722 q (42*q+1)+(110842:ℤ)*rebate53 q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_6.1,globalCost69_6.2,localCost69_0.1,localCost69_0.2,localCost69_3.1,localCost69_3.2,localCost69_4.1,localCost69_4.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band72_6 {q:ℕ} (hq:q=1∨q=2):
  0<bandSurplus 89600 5258312 q (42*q+1)+(108766:ℤ)*rebate53 q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_7.1,globalCost69_7.2,localCost69_0.1,localCost69_0.2,localCost69_3.1,localCost69_3.2,localCost69_4.1,localCost69_4.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band72_7 {q:ℕ} (hq:q=1∨q=2):
  0<bandSurplus 89600 5262464 q (42*q+1)+(106364:ℤ)*rebate53 q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_8.1,globalCost69_8.2,localCost69_0.1,localCost69_0.2,localCost69_3.1,localCost69_3.2,localCost69_4.1,localCost69_4.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band72_8 {q:ℕ} (hq:q=1∨q=2):
  0<bandSurplus 89600 5267268 q (42*q+1)+(103586:ℤ)*rebate53 q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_9.1,globalCost69_9.2,localCost69_0.1,localCost69_0.2,localCost69_3.1,localCost69_3.2,localCost69_4.1,localCost69_4.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band72_9 {q:ℕ} (hq:q=1∨q=2):
  0<bandSurplus 89600 5272824 q (42*q+1)+(100373:ℤ)*rebate53 q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_10.1,globalCost69_10.2,localCost69_0.1,localCost69_0.2,localCost69_3.1,localCost69_3.2,localCost69_4.1,localCost69_4.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band72_10 {q:ℕ} (hq:q=1∨q=2):
  0<bandSurplus 89600 5279250 q (42*q+1)+(96656:ℤ)*rebate53 q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_11.1,globalCost69_11.2,localCost69_0.1,localCost69_0.2,localCost69_3.1,localCost69_3.2,localCost69_4.1,localCost69_4.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band72_11 {q:ℕ} (hq:q=1∨q=2):
  0<bandSurplus 89600 5286684 q (42*q+1)+(92357:ℤ)*rebate53 q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_12.1,globalCost69_12.2,localCost69_0.1,localCost69_0.2,localCost69_3.1,localCost69_3.2,localCost69_4.1,localCost69_4.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band72_12 {q:ℕ} (hq:q=1∨q=2):
  0<bandSurplus 89600 5295282 q (42*q+1)+(87384:ℤ)*rebate53 q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_13.1,globalCost69_13.2,localCost69_0.1,localCost69_0.2,localCost69_3.1,localCost69_3.2,localCost69_4.1,localCost69_4.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band72_13 {q:ℕ} (hq:q=1∨q=2):
  0<bandSurplus 89600 5305228 q (42*q+1)+(81632:ℤ)*rebate53 q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_14.1,globalCost69_14.2,localCost69_0.1,localCost69_0.2,localCost69_3.1,localCost69_3.2,localCost69_4.1,localCost69_4.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band72_14 {q:ℕ} (hq:q=1∨q=2):
  0<bandSurplus 89600 5316732 q (42*q+1)+(74979:ℤ)*rebate53 q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_15.1,globalCost69_15.2,localCost69_0.1,localCost69_0.2,localCost69_3.1,localCost69_3.2,localCost69_4.1,localCost69_4.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band72_15 {q:ℕ} (hq:q=1∨q=2):
  0<bandSurplus 89600 5330038 q (42*q+1)+(67283:ℤ)*rebate53 q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_16.1,globalCost69_16.2,localCost69_0.1,localCost69_0.2,localCost69_3.1,localCost69_3.2,localCost69_4.1,localCost69_4.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band72_16 {q:ℕ} (hq:q=1∨q=2):
  0<bandSurplus 89600 5345430 q (42*q+1)+(58381:ℤ)*rebate53 q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_17.1,globalCost69_17.2,localCost69_0.1,localCost69_0.2,localCost69_3.1,localCost69_3.2,localCost69_4.1,localCost69_4.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band72_17 {q:ℕ} (hq:q=1∨q=2):
  0<bandSurplus 89600 5363234 q (42*q+1)+(48084:ℤ)*rebate53 q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_18.1,globalCost69_18.2,localCost69_0.1,localCost69_0.2,localCost69_3.1,localCost69_3.2,localCost69_4.1,localCost69_4.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band72_18 {q:ℕ} (hq:q=1∨q=2):
  0<bandSurplus 89600 5383828 q (42*q+1)+(36174:ℤ)*rebate53 q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_19.1,globalCost69_19.2,localCost69_0.1,localCost69_0.2,localCost69_3.1,localCost69_3.2,localCost69_4.1,localCost69_4.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band72_19 {q:ℕ} (hq:q=1∨q=2):
  0<bandSurplus 89600 5407648 q (42*q+1)+(22397:ℤ)*rebate53 q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_20.1,globalCost69_20.2,localCost69_0.1,localCost69_0.2,localCost69_3.1,localCost69_3.2,localCost69_4.1,localCost69_4.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band72_20 {q:ℕ} (hq:q=1∨q=2):
  0<bandSurplus 89600 5435202 q (42*q+1)+(6462:ℤ)*rebate53 q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_21.1,globalCost69_21.2,localCost69_0.1,localCost69_0.2,localCost69_3.1,localCost69_3.2,localCost69_4.1,localCost69_4.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band72_21 {q:ℕ} (hq:q=1∨q=2):
  0<bandSurplus 89600 5467072 q (42*q+1)+(0:ℤ)*rebate53 q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_22.1,globalCost69_22.2,localCost69_0.1,localCost69_0.2,localCost69_3.1,localCost69_3.2,localCost69_4.1,localCost69_4.2]
 rcases hq with rfl | rfl<;>decide +kernel
theorem high_factor_of_low_orders60 {u₀ u₁:I→K} {q:ℕ}
  (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (seed:wYZ q f.F≤1902)
  (lo:5242874≤ f.WF) (hi:f.WF≤5872020) (high:(42*q+1)≤ mixed q f.F)
  (ncap:(Finset.univ.filter fun i=> f.k i=3).card≤89600)
  (short:237120≤ f.WF-5242874+4*(Finset.univ.filter fun i=> f.k i=0).card+
   2*(Finset.univ.filter fun i=> f.k i=1).card)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (deg: ∀ z∈S,(P z).natDegree≤ wY) (many: ∀ z∈S,A≤(Az z).card)
  (agree: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (onF: ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
  (bad: ∀ z∈S,BadOn6407 u₀ u₁ (Az z)):
  S.card<3001000000000000000:=by
 have qpos:1≤ q:=by omega
 have hk i:=BinaryOrderCap.order_le_three (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
 have budget :
  (∑ i,(localSize (mult m 0 (f.k i)) s q (mixed q f.F+delay q)-
   localSize (mult m 0 (f.k i)-f.k i) (s-1) q (mixed q f.F+delay q-mixed q f.F)))<
   sourceSize wY W s q (mixed q f.F+delay q)-sourceSize wY (W-f.WF) (s-1) q (mixed q f.F+delay q-mixed q f.F):=by
  by_cases h0:f.WF<5244608
  ·exact interpolation53 117694 5242874 (band72_0 hq) hq high (by omega) f.k hk ncap (by omega)
  by_cases h1:f.WF<5246614
  ·exact interpolation53 116691 5244608 (band72_1 hq) hq high (by omega) f.k hk ncap (by omega)
  by_cases h2:f.WF<5248934
  ·exact interpolation53 115531 5246614 (band72_2 hq) hq high (by omega) f.k hk ncap (by omega)
  by_cases h3:f.WF<5251618
  ·exact interpolation53 114189 5248934 (band72_3 hq) hq high (by omega) f.k hk ncap (by omega)
  by_cases h4:f.WF<5254722
  ·exact interpolation53 112637 5251618 (band72_4 hq) hq high (by omega) f.k hk ncap (by omega)
  by_cases h5:f.WF<5258312
  ·exact interpolation53 110842 5254722 (band72_5 hq) hq high (by omega) f.k hk ncap (by omega)
  by_cases h6:f.WF<5262464
  ·exact interpolation53 108766 5258312 (band72_6 hq) hq high (by omega) f.k hk ncap (by omega)
  by_cases h7:f.WF<5267268
  ·exact interpolation53 106364 5262464 (band72_7 hq) hq high (by omega) f.k hk ncap (by omega)
  by_cases h8:f.WF<5272824
  ·exact interpolation53 103586 5267268 (band72_8 hq) hq high (by omega) f.k hk ncap (by omega)
  by_cases h9:f.WF<5279250
  ·exact interpolation53 100373 5272824 (band72_9 hq) hq high (by omega) f.k hk ncap (by omega)
  by_cases h10:f.WF<5286684
  ·exact interpolation53 96656 5279250 (band72_10 hq) hq high (by omega) f.k hk ncap (by omega)
  by_cases h11:f.WF<5295282
  ·exact interpolation53 92357 5286684 (band72_11 hq) hq high (by omega) f.k hk ncap (by omega)
  by_cases h12:f.WF<5305228
  ·exact interpolation53 87384 5295282 (band72_12 hq) hq high (by omega) f.k hk ncap (by omega)
  by_cases h13:f.WF<5316732
  ·exact interpolation53 81632 5305228 (band72_13 hq) hq high (by omega) f.k hk ncap (by omega)
  by_cases h14:f.WF<5330038
  ·exact interpolation53 74979 5316732 (band72_14 hq) hq high (by omega) f.k hk ncap (by omega)
  by_cases h15:f.WF<5345430
  ·exact interpolation53 67283 5330038 (band72_15 hq) hq high (by omega) f.k hk ncap (by omega)
  by_cases h16:f.WF<5363234
  ·exact interpolation53 58381 5345430 (band72_16 hq) hq high (by omega) f.k hk ncap (by omega)
  by_cases h17:f.WF<5383828
  ·exact interpolation53 48084 5363234 (band72_17 hq) hq high (by omega) f.k hk ncap (by omega)
  by_cases h18:f.WF<5407648
  ·exact interpolation53 36174 5383828 (band72_18 hq) hq high (by omega) f.k hk ncap (by omega)
  by_cases h19:f.WF<5435202
  ·exact interpolation53 22397 5407648 (band72_19 hq) hq high (by omega) f.k hk ncap (by omega)
  by_cases h20:f.WF<5467072
  ·exact interpolation53 6462 5435202 (band72_20 hq) hq high (by omega) f.k hk ncap (by omega)
  exact interpolation53 0 5467072 (band72_21 hq) hq high (by omega) f.k hk ncap (by omega)
 have wc:q*(W/(wY-1))≤ delay q+1:=
  (Nat.mul_le_mul_left q (le_max_left _ _)).trans (Nat.le_succ _)
 have mc:q*(s+2*m)≤ delay q+1:=
  (Nat.mul_le_mul_left q (le_max_right _ _)).trans (Nat.le_succ _)
 apply (Nat.cast_lt (α:=ℚ)).mp
 refine lt_of_le_of_lt ?_ (ark_below_limit hq)
 refine le_trans ?_ (ark_ceiling hq)
 exact ark_from_uniform_budget qpos f seed m s W (delay q) maxWF hi (by decide) wc mc
  (by decide +kernel) budget S P Az deg many agree onF bad

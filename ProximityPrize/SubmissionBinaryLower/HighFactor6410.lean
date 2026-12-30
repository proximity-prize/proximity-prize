import ProximityPrize.SubmissionBinaryLower.HasseEliminantRoot6407
set_option Elab.async false
set_option linter.all false
/-! Agreement-specialized ArkLib and P64 pricing for 64.10, and the high-height
resultant ticket. Re-exports the `A = 1478101` ArkLib/P64 pricing machinery from
`Binary6407Hybrid12` and `uAQR`. -/
namespace ProximityPrize.SubmissionBinaryLower
namespace u1T
abbrev A:ℕ:=ubx.A
abbrev uhQ:=ubx.uhQ
abbrev un4:= @ubx.un4
end u1T
namespace uBQ0
end uBQ0
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.uAYd
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucq
open ubt uf8 uck ucK ucU
open ucZ BinaryWeightedMultiplicity BCHKSSubstitutionVanish ucT.Weighted
open u1T (A)
open ubx (ufs linePow)
open scoped BigOperators
set_option maxHeartbeats 500000
set_option maxRecDepth 3000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private abbrev m:ℕ:=300
private abbrev s:ℕ:=210
private abbrev W:ℕ:=2*m*A-1
private abbrev minWF:ℕ:=5*wY-1
private abbrev maxWF:ℕ:=5872020
private abbrev delay (q:ℕ):ℕ:=q*max (W/(wY-1)) (s+2*m)
private abbrev B:ℕ:=(W+s*(maxWF-(wY-1)))/wY
private abbrev seedCap (q:ℕ):ℕ:=(s+1)*(1902+q)+delay q
theorem uAXM {w xWt yWt d q T:ℕ} (hw:1< w) (hXY:xWt≤ yWt)
  (cap:q*(yWt/(w-1))≤ T+1):
  sourceSize w xWt d q T≤sourceSize w yWt d q T:=by
 have capX:=(Nat.mul_le_mul_left q (Nat.div_le_div_right hXY)).trans cap
 rw[←u25 w xWt d q T hw capX,←u25 w yWt d q T hw cap]
 apply Int.ofNat_le.mpr
 let lift (e:KerDIdx w xWt d):KerDIdx w yWt d:=by
  refine ⟨e.1,?_⟩
  rcases e with ⟨⟨a,b,c,f⟩,he⟩
  have h:=(uew w xWt d (by omega) a b c f).mp he
  exact (uew w yWt d (by omega) a b c f).mpr ⟨h.1,h.2.1,h.2.2.trans hXY⟩
 let incl (e:Slots w xWt d q T):Slots w yWt d q T:=⟨lift e.1,e.2⟩
 apply Fintype.card_le_of_injective incl
 rintro ⟨e,i⟩ ⟨f,j⟩ h
 have ef:e=f:=Subtype.ext (congrArg (fun z:Slots w yWt d q T=> z.1.val) h)
 subst f
 exact congrArg (Sigma.mk e) (Fin.ext (congrArg (fun z:Slots w yWt d q T=> z.2.val) h))
open ueS
set_option maxRecDepth 8000
private theorem globalCost69_0:udw wY W s=30478443116285 ∧ gMoment wY W s=10501299021582160:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_1:udw wY (W-5242874) (s-1)=29966733779990 ∧ gMoment wY (W-5242874) (s-1)=10265737925935940:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_2:udw wY (W-5247086) (s-1)=29966409161150 ∧ gMoment wY (W-5247086) (s-1)=10265585634294620:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_3:udw wY (W-5251970) (s-1)=29966032751270 ∧ gMoment wY (W-5251970) (s-1)=10265409045411380:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_4:udw wY (W-5257630) (s-1)=29965596535070 ∧ gMoment wY (W-5257630) (s-1)=10265204398998780:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_5:udw wY (W-5264192) (s-1)=29965090801730 ∧ gMoment wY (W-5264192) (s-1)=10264967139323960:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_6:udw wY (W-5271798) (s-1)=29964504607310 ∧ gMoment wY (W-5271798) (s-1)=10264692132148300:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_7:udw wY (W-5280616) (s-1)=29963825004050 ∧ gMoment wY (W-5280616) (s-1)=10264373303161320:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_8:udw wY (W-5290838) (s-1)=29963037194510 ∧ gMoment wY (W-5290838) (s-1)=10264003710293900:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_9:udw wY (W-5302686) (s-1)=29962124069150 ∧ gMoment wY (W-5302686) (s-1)=10263575326778620:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_10:udw wY (W-5316422) (s-1)=29961065435630 ∧ gMoment wY (W-5316422) (s-1)=10263078679583660:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_11:udw wY (W-5332344) (s-1)=29959838327090 ∧ gMoment wY (W-5332344) (s-1)=10262502994039240:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_12:udw wY (W-5350802) (s-1)=29958415769030 ∧ gMoment wY (W-5350802) (s-1)=10261835615331860:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_13:udw wY (W-5372198) (s-1)=29956766779310 ∧ gMoment wY (W-5372198) (s-1)=10261062008504300:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_14:udw wY (W-5397000) (s-1)=29954855289170 ∧ gMoment wY (W-5397000) (s-1)=10260165252263080:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_15:udw wY (W-5425750) (s-1)=29952639526670 ∧ gMoment wY (W-5425750) (s-1)=10259125749725580:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_16:udw wY (W-5459078) (s-1)=29950070937710 ∧ gMoment wY (W-5459078) (s-1)=10257920722227500:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_17:udw wY (W-5497712) (s-1)=29947093415330 ∧ gMoment wY (W-5497712) (s-1)=10256523847756760:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_18:udw wY (W-5542498) (s-1)=29943641758310 ∧ gMoment wY (W-5542498) (s-1)=10254904537821300:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_19:udw wY (W-5594414) (s-1)=29939640592190 ∧ gMoment wY (W-5594414) (s-1)=10253027431256540:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_20:udw wY (W-5654596) (s-1)=29935002365450 ∧ gMoment wY (W-5654596) (s-1)=10250851454153520:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_21:udw wY (W-5724358) (s-1)=29929625808110 ∧ gMoment wY (W-5724358) (s-1)=10248329096726700:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_22:udw wY (W-5805228) (s-1)=29923393157210 ∧ gMoment wY (W-5805228) (s-1)=10245405111676000:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem unE:rankKerD m s=13905115 ∧ localMoment m s=3875864580:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem u7i:rankKerD (m-0) (s-1)=13855870 ∧ localMoment (m-0) (s-1)=3856280260:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem u7j:rankKerD (m-1) (s-1)=13752115 ∧ localMoment (m-1) (s-1)=3818674015:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ump:rankKerD (m-2) (s-1)=13648779 ∧ localMoment (m-2) (s-1)=3781318332:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem umL:rankKerD (m-3) (s-1)=13545862 ∧ localMoment (m-3) (s-1)=3744212373:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uCTZ {q k:ℕ} (hq:q=1∨q=2) (hk:k≤3):
  localSize (m-3) (s-1) q (delay q)≤localSize (m-k) (s-1) q (delay q):=by
 rcases hq with rfl | rfl<;>interval_cases k<;>
  simp only[localSize,u7i.1,u7i.2,u7j.1,u7j.2,ump.1,ump.2,umL.1,umL.2] <;> decide +kernel
private def surplus (q H:ℕ):ℤ:=
 sourceSize wY W s q (H+delay q)-sourceSize wY (W-minWF) (s-1) q (delay q)
  - (N:ℤ)*(localSize m s q (H+delay q)-localSize (m-3) (s-1) q (delay q))
private theorem scalar {q H:ℕ} (hq:q=1∨q=2) (hH:124*q+1≤ H):0< surplus q H:=by
 have start:0< surplus q (124*q+1):=by
  unfold surplus minWF
  change 0<sourceSize wY W s q (124*q+1+delay q)-sourceSize wY (W-5242874) (s-1) q (delay q) - (N:ℤ)*(localSize m s q (124*q+1+delay q)-localSize (m-3) (s-1) q (delay q))
  simp only[sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_1.1,globalCost69_1.2,unE.1,unE.2,umL.1,umL.2]
  rcases hq with rfl | rfl<;>decide +kernel
 let slope:ℤ:=(udw wY W s:ℤ)-(N:ℤ)*rankKerD m s
 have slope_nonneg:0≤ slope:=by dsimp only[slope];rw[globalCost69_0.1,unE.1];decide +kernel
 have step:surplus q H=surplus q (124*q+1)+slope*((H:ℤ)-(124*q+1:ℕ)):=by
  unfold surplus slope sourceSize localSize
  push_cast
  ring
 rw[step]
 have h:(0:ℤ)≤(H:ℤ)-(124*q+1:ℕ):=sub_nonneg.mpr (by exact_mod_cast hH)
 exact add_pos_of_pos_of_nonneg start (mul_nonneg slope_nonneg h)
private theorem uCPU {q H WF:ℕ} (hq:q=1∨q=2) (high:124*q+1≤ H)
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
 have cf:=uAXM (w:=wY) (xWt:=W-WF) (yWt:=W-minWF) (d:=s-1) (q:=q) (T:=delay q)
  (by decide) (Nat.sub_le_sub_left wf W) fcap
 have cost:=Finset.sum_le_sum (s:=Finset.univ) (fun i (_:i∈(Finset.univ:Finset I))=>
  sub_le_sub_left (uCTZ hq (hk i)) (localSize m s q (H+delay q)))
 have card:Fintype.card I=N:=by rw[BinaryIRSProfile.card_index];rfl
 simp only[Finset.sum_const,Finset.card_univ,card,nsmul_eq_mul] at cost
 have bound:=scalar hq high
 change 0<_-_-_ at bound
 linarith only[cf,cost,bound]
theorem uAaa (k:I→ℕ) (S:Finset I):
  (-5*(N:ℤ)≤0-∑ i∈S,charge (k i))∧(0-∑ i∈S,charge (k i)≤(N:ℤ)):=by
 have low (i:I) (_:i∈S):(-1:ℤ)≤ charge (k i):=by unfold charge;omega
 have high (i:I) (_:i∈S):charge (k i)≤(5:ℤ):=by unfold charge;omega
 have a:=Finset.sum_le_sum low
 have b:=Finset.sum_le_sum high
 have card:Fintype.card I=N:=by rw[BinaryIRSProfile.card_index];rfl
 have count:S.card≤ N:=card ▸ Finset.card_le_univ S
 simp only[Finset.sum_const,nsmul_eq_mul] at a b
 omega
private theorem uARk {q:ℕ} (hq:q=1∨q=2):
  max (seedCap q:ℚ) (u1T.uhQ q B (seedCap q)) ≤
   if q=1 then 3000000000000000000 else 3000000000000000000:=by
 rcases hq with rfl | rfl<;>decide +kernel
attribute [local irreducible] Polynomial.resultant in
private theorem uAlJ {L:Type} [Field L] [CharP L 2]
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
 have hh:=ubo.uv9 F G q H (H+D) d hf hg a j p.natDegree ne
 simp only[zero_mul,zero_add,one_mul] at hh
 have hb:p.natDegree≤(d+1)*H+D:=by
  rw[Nat.add_mul,one_mul]
  clear * - hh
  omega
 exact hb.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hu) _)
private theorem uApG {q:ℕ} (hq:q=1∨q=2):
  (if q=1 then (3000000000000000000:ℚ) else 3000000000000000000)<3001000000000000000:=by
 rcases hq with rfl | rfl<;>decide +kernel
attribute [local irreducible] ubx.uhQ Polynomial.resultant in
private theorem uApH {u₀ u₁:I→K} {q:ℕ} (qpos:1≤ q)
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
  (onF: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)
  (bad: ∀ z∈S,ufs u₀ u₁ (Az z)):
  let β:=(weight+σ*(wfCap-(wY-1)))/wY
  let cap:=(σ+1)*(1902+q)+delayCap
  (S.card:ℚ)≤max (cap:ℚ) (u1T.uhQ q β cap):=by
 classical
 let H:=mixed q f.F
 let T:=H+delayCap
 have hH:H≤1902+q:=(uADo q f.F).trans (by rw[f.slope,mul_one];omega)
 have ht:H≤ T:=Nat.le_add_right _ _
 have tsub:T-H=delayCap:=by omega
 have capW:q*(weight/(wY-1))≤ T-H+1:=by rwa [tsub]
 have capM i:q*(σ+2*mult μ 0 (f.k i))≤ T-H+1:=by
  simpa only [tsub,mult,Nat.sub_zero,Nat.mul_zero,Nat.add_zero] using mc
 have rootLoad:(weight:ℤ)<(2*(μ:ℤ)+3*0)*A-0*(0-(-5*(N:ℤ))):=by simpa only [mul_zero,zero_mul,add_zero,sub_zero] using load
 obtain ⟨G,proper,gW,gT,_,each⟩:=uBEs (W:=weight) (s:=σ) (m:=μ) (d:=0) (A:=A)
  (by decide:1< wY) hs ht (Nat.zero_le μ)
  BinaryIRSProfile.domain (linePow u₀ u₁ q) (ubx.ugF u₀ u₁ q)
  f.k f.fc f.F f.eq f.fw rfl f.slope f.invariant f.irreducible f.lifted f.ord f.exactOrd
  capW capM budget 0 (-5*(N:ℤ)) (N:ℤ) rootLoad
 let R:=resultant f.F G 1 σ
 have original:=uu4 f.F G wY f.WF weight 1 σ f.fw.le gW (by simpa using f.lower)
 have within:ubm R wY≤weight+σ*(f.WF-(wY-1)):=by
  simpa only [R,Nat.one_mul] using original
 have room:=within.trans
  (Nat.add_le_add_left (Nat.mul_le_mul_left σ (Nat.sub_le_sub_right hi (wY-1))) weight)
 have rb:R.natDegree≤(weight+σ*(wfCap-(wY-1)))/wY:=by
  have rcoeff:R.coeff R.natDegree≠0:=by
   rw[coeff_natDegree]
   exact leadingCoeff_ne_zero.mpr proper
  have wr:=ukg R wY R.natDegree rcoeff
  apply (Nat.le_div_iff_mul_le (by decide:0< wY)).mpr
  rw[Nat.mul_comm]
  exact (Nat.le_add_left _ _).trans (wr.trans room)
 have capR j a:((R.coeff j).coeff a).natDegree≤(σ+1)*(1902+q)+delayCap:=
  uAlJ f.F G σ q H (1902+q) delayCap le_rfl gT hH j a
 have van z (hz:z∈S):triEval R z (P z)=0:=by
  obtain ⟨low,upper⟩:=uAaa f.k (Az z)
  exact (each z (P z) (Az z) (deg z hz) (many z hz)
   (fun i hi=> by simpa only [ubx.udz] using agree z hz i hi)
   (onF z hz) low upper).1
 exact u1T.un4 u₀ u₁ q qpos R _ _ proper rb capR
  S P Az deg van many agree bad
theorem uCNr {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (seed:wYZ q f.F≤1902)
  (lo:5242874≤ f.WF) (hi:f.WF≤5872020) (high:124*q+1≤ mixed q f.F)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (deg: ∀ z∈S,(P z).natDegree≤ wY) (many: ∀ z∈S,A≤(Az z).card)
  (agree: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (onF: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)
  (bad: ∀ z∈S,ufs u₀ u₁ (Az z)):
  S.card<3001000000000000000:=by
 have qpos:1≤ q:=by clear * - hq;omega
 have hk i:=BinaryOrderCap.uv1 (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
 have budget:=uCPU hq high lo f.k hk
 have wc:q*(W/(wY-1))≤ delay q+1:=
  (Nat.mul_le_mul_left q (le_max_left _ _)).trans (Nat.le_succ _)
 have mc:q*(s+2*m)≤ delay q+1:=
  (Nat.mul_le_mul_left q (le_max_right _ _)).trans (Nat.le_succ _)
 apply (Nat.cast_lt (α:=ℚ)).mp
 refine lt_of_le_of_lt ?_ (uApG hq)
 refine le_trans ?_ (uARk hq)
 exact uApH qpos f seed m s W (delay q) maxWF hi (by decide) wc mc
  (by decide +kernel) budget S P Az deg many agree onF bad
def bandSurplus (v₀ w₀ q H:ℕ):ℤ:=
 sourceSize wY W s q (H+delay q)-sourceSize wY (W-w₀) (s-1) q (delay q)-
  ((N:ℤ)-(v₀:ℤ))*(localSize m s q (H+delay q)-localSize (m-2) (s-1) q (delay q))-
  (v₀:ℤ)*(localSize m s q (H+delay q)-localSize (m-3) (s-1) q (delay q))
private def umX (q:ℕ):ℤ:=if q=1 then 49963237 else 99823138
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200
private theorem uAmH {q H:ℕ} (v₀ w₀ h₀:ℕ) (r₀:ℤ) (start:0<bandSurplus v₀ w₀ q ((h₀*q+1))+(r₀:ℤ)*umX q)
  (hq:q=1∨q=2) (high:(h₀*q+1)≤ H):
  0< bandSurplus v₀ w₀ q H+(r₀:ℤ)*umX q:=by
 let slope:ℤ:=(udw wY W s:ℤ)-(N:ℤ)*rankKerD m s
 have nonnegative:0≤ slope:=by dsimp only[slope];rw[globalCost69_0.1,unE.1];decide +kernel
 have changeH:bandSurplus v₀ w₀ q H+(r₀:ℤ)*umX q=bandSurplus v₀ w₀ q ((h₀*q+1))+(r₀:ℤ)*umX q+slope*((H:ℤ)-((h₀*q+1):ℕ)):=by
  unfold bandSurplus slope sourceSize localSize
  push_cast
  ring
 rw[changeH]
 exact add_pos_of_pos_of_nonneg start
  (mul_nonneg nonnegative (sub_nonneg.mpr (by exact_mod_cast high)))
private theorem uAh3 {q j:ℕ} (hq:q=1∨q=2) (hj:j≤3):
  localSize (m-2) (s-1) q (delay q)-localSize (m-j) (s-1) q (delay q) ≤
   (if j=3 then umX q else 0)
   - (if j=0 then 2*umX q else 0)-(if j=1 then umX q else 0):=by
 rcases hq with rfl|rfl<;>interval_cases j<;>
  simp only[localSize,u7i.1,u7i.2,u7j.1,u7j.2,ump.1,ump.2,umL.1,umL.2] <;> decide +kernel
private theorem uw2 {q H WF:ℕ} (r₀:ℤ) (w₀:ℕ)
  (start:0<bandSurplus 0 w₀ q (40*q+1)+(r₀:ℤ)*umX q)
  (hq:q=1∨q=2) (high:40*q+1≤ H) (wf:w₀≤ WF) (k:I→ℕ) (hk:∀ i,k i≤3)
  (short:r₀+((Finset.univ.filter fun i=> k i=3).card:ℤ)≤
   2*((Finset.univ.filter fun i=> k i=0).card:ℤ)+(Finset.univ.filter fun i=> k i=1).card):
  (∑ i,(localSize (mult m 0 (k i)) s q (H+delay q)-
   localSize (mult m 0 (k i)-k i) (s-1) q (H+delay q-H)))<
   sourceSize wY W s q (H+delay q)-sourceSize wY (W-WF) (s-1) q (H+delay q-H):=by
 have ht:H+delay q-H=delay q:=by omega
 have mi (i:I):mult m 0 (k i)=m:=by simp[mult]
 simp only[ht,mi]
 let a:=localSize m s q (H+delay q)-localSize (m-2) (s-1) q (delay q)
 let c:=umX q
 have cp:0≤c:=by rcases hq with rfl|rfl<;>decide +kernel
 have site (i:I):
   localSize m s q (H+delay q)-localSize (m-k i) (s-1) q (delay q)≤
    a+(if k i=3 then c else 0)-(if k i=0 then 2*c else 0)-(if k i=1 then c else 0):=by
  have hh:=uAh3 hq (hk i)
  dsimp only[a,c]
  linarith only[hh]
 have total:=Finset.sum_le_sum (s:=(Finset.univ:Finset I)) (fun i (_:i∈(Finset.univ:Finset I))=> site i)
 conv_rhs at total =>
  rw[Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_add_distrib,
   ←Finset.sum_filter,←Finset.sum_filter,←Finset.sum_filter]
 have card:Fintype.card I=N:=by rw[BinaryIRSProfile.card_index];rfl
 simp only[Finset.sum_const,nsmul_eq_mul,Finset.card_univ,card] at total
 have rpay:=mul_le_mul_of_nonneg_right short cp
 have bound:(∑ i:I,(localSize m s q (H+delay q)-localSize (m-k i) (s-1) q (delay q))) ≤
   (N:ℤ)*a-(r₀:ℤ)*c:=by
  linarith only[total,rpay]
 have fcap:q*((W-w₀)/(wY-1))≤ delay q+1:=
  ((Nat.mul_le_mul_left q (Nat.div_le_div_right (Nat.sub_le W w₀))).trans
   (Nat.mul_le_mul_left q (le_max_left _ _))).trans (Nat.le_succ _)
 have cofactor:=uAXM (w:=wY) (xWt:=W-WF) (yWt:=W-w₀) (d:=s-1) (q:=q) (T:=delay q)
  (by decide) (Nat.sub_le_sub_left wf W) fcap
 have surplus:=uAmH 0 w₀ 40 r₀ start hq high
 unfold bandSurplus at surplus
 dsimp only[a,c] at bound
 push_cast at surplus
 linarith only[bound,cofactor,surplus]
private theorem band73_0 {q:ℕ} (hq:q=1∨q=2):
  0<bandSurplus 0 5242874 q (40*q+1)+(115735:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_1.1,globalCost69_1.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band73_1 {q:ℕ} (hq:q=1∨q=2):
  0<bandSurplus 0 5247086 q (40*q+1)+(113293:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_2.1,globalCost69_2.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band73_2 {q:ℕ} (hq:q=1∨q=2):
  0<bandSurplus 0 5251970 q (40*q+1)+(110463:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_3.1,globalCost69_3.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band73_3 {q:ℕ} (hq:q=1∨q=2):
  0<bandSurplus 0 5257630 q (40*q+1)+(107182:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_4.1,globalCost69_4.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band73_4 {q:ℕ} (hq:q=1∨q=2):
  0<bandSurplus 0 5264192 q (40*q+1)+(103379:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_5.1,globalCost69_5.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band73_5 {q:ℕ} (hq:q=1∨q=2):
  0<bandSurplus 0 5271798 q (40*q+1)+(98970:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_6.1,globalCost69_6.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band73_6 {q:ℕ} (hq:q=1∨q=2):
  0<bandSurplus 0 5280616 q (40*q+1)+(93859:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_7.1,globalCost69_7.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band73_7 {q:ℕ} (hq:q=1∨q=2):
  0<bandSurplus 0 5290838 q (40*q+1)+(87935:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_8.1,globalCost69_8.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band73_8 {q:ℕ} (hq:q=1∨q=2):
  0<bandSurplus 0 5302686 q (40*q+1)+(81067:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_9.1,globalCost69_9.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band73_9 {q:ℕ} (hq:q=1∨q=2):
  0<bandSurplus 0 5316422 q (40*q+1)+(73106:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_10.1,globalCost69_10.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band73_10 {q:ℕ} (hq:q=1∨q=2):
  0<bandSurplus 0 5332344 q (40*q+1)+(63877:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_11.1,globalCost69_11.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band73_11 {q:ℕ} (hq:q=1∨q=2):
  0<bandSurplus 0 5350802 q (40*q+1)+(53179:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_12.1,globalCost69_12.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band73_12 {q:ℕ} (hq:q=1∨q=2):
  0<bandSurplus 0 5372198 q (40*q+1)+(40778:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_13.1,globalCost69_13.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band73_13 {q:ℕ} (hq:q=1∨q=2):
  0<bandSurplus 0 5397000 q (40*q+1)+(26403:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_14.1,globalCost69_14.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band73_14 {q:ℕ} (hq:q=1∨q=2):
  0<bandSurplus 0 5425750 q (40*q+1)+(9739:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_15.1,globalCost69_15.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band73_15 {q:ℕ} (hq:q=1∨q=2):
  0<bandSurplus 0 5459078 q (40*q+1)+(-9578:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_16.1,globalCost69_16.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band73_16 {q:ℕ} (hq:q=1∨q=2):
  0<bandSurplus 0 5497712 q (40*q+1)+(-31971:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_17.1,globalCost69_17.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band73_17 {q:ℕ} (hq:q=1∨q=2):
  0<bandSurplus 0 5542498 q (40*q+1)+(-57929:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_18.1,globalCost69_18.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band73_18 {q:ℕ} (hq:q=1∨q=2):
  0<bandSurplus 0 5594414 q (40*q+1)+(-88020:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_19.1,globalCost69_19.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band73_19 {q:ℕ} (hq:q=1∨q=2):
  0<bandSurplus 0 5654596 q (40*q+1)+(-122901:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_20.1,globalCost69_20.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band73_20 {q:ℕ} (hq:q=1∨q=2):
  0<bandSurplus 0 5724358 q (40*q+1)+(-163336:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_21.1,globalCost69_21.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band73_21 {q:ℕ} (hq:q=1∨q=2):
  0<bandSurplus 0 5805228 q (40*q+1)+(-210209:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_22.1,globalCost69_22.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
theorem uCNs {u₀ u₁:I→K} {q:ℕ}
  (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (seed:wYZ q f.F≤1902)
  (lo:5242874≤ f.WF) (hi:f.WF≤5872020) (high:(40*q+1)≤ mixed q f.F)
  (short:235680+2*(Finset.univ.filter fun i=> f.k i=3).card≤ f.WF-5242874+4*(Finset.univ.filter fun i=> f.k i=0).card+
   2*(Finset.univ.filter fun i=> f.k i=1).card)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (deg: ∀ z∈S,(P z).natDegree≤ wY) (many: ∀ z∈S,A≤(Az z).card)
  (agree: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (onF: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)
  (bad: ∀ z∈S,ufs u₀ u₁ (Az z)):
  S.card<3001000000000000000:=by
 have qpos:1≤ q:=by omega
 have hk i:=BinaryOrderCap.uv1 (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
 have budget :
  (∑ i,(localSize (mult m 0 (f.k i)) s q (mixed q f.F+delay q)-
   localSize (mult m 0 (f.k i)-f.k i) (s-1) q (mixed q f.F+delay q-mixed q f.F)))<
   sourceSize wY W s q (mixed q f.F+delay q)-sourceSize wY (W-f.WF) (s-1) q (mixed q f.F+delay q-mixed q f.F):=by
  by_cases h0:f.WF<5247086
  ·exact uw2 (115735) 5242874 (band73_0 hq) hq high (by omega) f.k hk (by omega)
  by_cases h1:f.WF<5251970
  ·exact uw2 (113293) 5247086 (band73_1 hq) hq high (by omega) f.k hk (by omega)
  by_cases h2:f.WF<5257630
  ·exact uw2 (110463) 5251970 (band73_2 hq) hq high (by omega) f.k hk (by omega)
  by_cases h3:f.WF<5264192
  ·exact uw2 (107182) 5257630 (band73_3 hq) hq high (by omega) f.k hk (by omega)
  by_cases h4:f.WF<5271798
  ·exact uw2 (103379) 5264192 (band73_4 hq) hq high (by omega) f.k hk (by omega)
  by_cases h5:f.WF<5280616
  ·exact uw2 (98970) 5271798 (band73_5 hq) hq high (by omega) f.k hk (by omega)
  by_cases h6:f.WF<5290838
  ·exact uw2 (93859) 5280616 (band73_6 hq) hq high (by omega) f.k hk (by omega)
  by_cases h7:f.WF<5302686
  ·exact uw2 (87935) 5290838 (band73_7 hq) hq high (by omega) f.k hk (by omega)
  by_cases h8:f.WF<5316422
  ·exact uw2 (81067) 5302686 (band73_8 hq) hq high (by omega) f.k hk (by omega)
  by_cases h9:f.WF<5332344
  ·exact uw2 (73106) 5316422 (band73_9 hq) hq high (by omega) f.k hk (by omega)
  by_cases h10:f.WF<5350802
  ·exact uw2 (63877) 5332344 (band73_10 hq) hq high (by omega) f.k hk (by omega)
  by_cases h11:f.WF<5372198
  ·exact uw2 (53179) 5350802 (band73_11 hq) hq high (by omega) f.k hk (by omega)
  by_cases h12:f.WF<5397000
  ·exact uw2 (40778) 5372198 (band73_12 hq) hq high (by omega) f.k hk (by omega)
  by_cases h13:f.WF<5425750
  ·exact uw2 (26403) 5397000 (band73_13 hq) hq high (by omega) f.k hk (by omega)
  by_cases h14:f.WF<5459078
  ·exact uw2 (9739) 5425750 (band73_14 hq) hq high (by omega) f.k hk (by omega)
  by_cases h15:f.WF<5497712
  ·exact uw2 (-9578) 5459078 (band73_15 hq) hq high (by omega) f.k hk (by omega)
  by_cases h16:f.WF<5542498
  ·exact uw2 (-31971) 5497712 (band73_16 hq) hq high (by omega) f.k hk (by omega)
  by_cases h17:f.WF<5594414
  ·exact uw2 (-57929) 5542498 (band73_17 hq) hq high (by omega) f.k hk (by omega)
  by_cases h18:f.WF<5654596
  ·exact uw2 (-88020) 5594414 (band73_18 hq) hq high (by omega) f.k hk (by omega)
  by_cases h19:f.WF<5724358
  ·exact uw2 (-122901) 5654596 (band73_19 hq) hq high (by omega) f.k hk (by omega)
  by_cases h20:f.WF<5805228
  ·exact uw2 (-163336) 5724358 (band73_20 hq) hq high (by omega) f.k hk (by omega)
  exact uw2 (-210209) 5805228 (band73_21 hq) hq high (by omega) f.k hk (by omega)
 have wc:q*(W/(wY-1))≤ delay q+1:=
  (Nat.mul_le_mul_left q (le_max_left _ _)).trans (Nat.le_succ _)
 have mc:q*(s+2*m)≤ delay q+1:=
  (Nat.mul_le_mul_left q (le_max_right _ _)).trans (Nat.le_succ _)
 apply (Nat.cast_lt (α:=ℚ)).mp
 refine lt_of_le_of_lt ?_ (uApG hq)
 refine le_trans ?_ (uARk hq)
 exact uApH qpos f seed m s W (delay q) maxWF hi (by decide) wc mc
  (by decide +kernel) budget S P Az deg many agree onF bad

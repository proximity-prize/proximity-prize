import ProximityPrize.SubmissionBinaryLower.DensityCover6407
import ProximityPrize.SubmissionBinaryLower.ScalarEquation
set_option Elab.async false

-- merged module UniformEquation6407
section Merged_UniformEquation6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Density
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402EndpointBudget B6402OrderProfile B6402ResidualGap B6402MixedDegree B6402PrimarySystem
open B6407HybridP64 (A linePow BadOn6407)
open B6401FactorBound (G_val)
open BinaryWeightedMultiplicity B6402LinearCertificate B6402DimensionBudget
open BinaryLargeGap (profile profileOf index_card)
open P64Caps.Weighted P64LineOrder BCHKSSubstitutionVanish
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1400000

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem broad_lower (WF : ℕ) (wlo : wY-1≤WF) (k : I → ℕ) (U : Finset I) :
    -5*(N:ℤ)≤(WF:ℤ)-(wY-1:ℕ)-∑ i∈U,charge (k i) := by
  have point (i : I) (_ : i∈U) : charge (k i)≤5 := by unfold charge; omega
  have top := Finset.sum_le_sum point
  simp only [Finset.sum_const,nsmul_eq_mul] at top
  have count : U.card≤N := index_card ▸ Finset.card_le_univ U
  omega

structure Equation {u₀ u₁ : I → K} {q : ℕ} (f : B6402HardFactor.Model u₀ u₁ q)
    (t : Ticket) (R : BiPoly (Polynomial K)) : Prop where
  proper : R≠0
  weight : weightedSupportDegree R wY≤t.WP
  degree : R.natDegree≤t.B
  height : ∀ j a,((R.coeff j).coeff a).natDegree≤t.plan.cap
  allowance : Binary6407NativeCaps.allowance (t.plan.m-t.d) t.B t.WP t.D q t.plan.cap (slotBudget q) t.witness=true
  witnesses : ∀ (z : K) (P : K[X]) (U : Finset I), P.natDegree≤wY → A≤U.card →
      (∀ i∈U,P.eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i) →
      evalContact (evalZContact f.F z) P=0 → G_val f.WF f.k U<20972 →
      triEval R z P=0 ∧
      (weightedSupportDegree R wY:ℤ) -
        (∑ i∈U,(lineOrd R (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ))+
        (2*(t.plan.m-t.d:ℕ):ℤ)*(U.card-(A:ℤ))≤t.D

theorem uniform_equation {u₀ u₁ : I → K} {q : ℕ} (f : B6402HardFactor.Model u₀ u₁ q)
    (seed : wYZ q f.F≤1755) (t : Ticket) (ticket : Suitable q t)
    (x : Fin 23→ℚ) (counts : ∀ j : Fin 4,x ⟨j.val,by omega⟩=(count f.k j:ℚ)/N)
    (cv : x 22*wY=f.WF) (low : t.plan.lo≤x 22) (high : x 22≤t.plan.hi)
    (L : holds t.plan t.d (5*q) x) (U : holds t.plan t.d ((1755:ℚ)+q) x) :
    ∃ R : BiPoly (Polynomial K), Equation f t R := by
  classical
  have ok := ticket.sound
  simp only [soundTicketFor,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨qe,pm,dm,ps,span,wcap,wW,cap,load,wp,Bcap,dcap⟩,native⟩ := ok
  let p := t.plan
  let H := mixed q f.F
  let T := p.cap-p.s*H
  have hs : H≤1755+q := (at_most_input q f.F).trans (by rw [f.slope,mul_one]; omega)
  have hmin : 5*q≤H := quartic_lower q f.F f.quartic
  have sH := Nat.mul_le_mul_left p.s hs
  change p.s*(1755+q)+(1755+q)+q*max (p.W/(wY-1)) (p.s+2*(p.m+2*t.d))≤p.cap at cap
  have after : (1755+q)+q*max (p.W/(wY-1)) (p.s+2*(p.m+2*t.d))≤T := by
    apply Nat.le_sub_of_add_le
    omega
  have ht : H≤T := hs.trans ((Nat.le_add_right _ _).trans after)
  have tcap : T+p.s*H=p.cap := Nat.sub_add_cancel (by omega)
  have wf : f.WF≤p.WFhi := by
    have e := (mul_le_mul_of_nonneg_right high (Nat.cast_nonneg wY)).trans wcap
    rw [cv] at e
    exact_mod_cast e
  have gc : q*(p.W/(wY-1))≤T-H+1 := by
    have e := Nat.mul_le_mul_left q (le_max_left (p.W/(wY-1)) (p.s+2*(p.m+2*t.d)))
    omega
  have lc i : q*(p.s+2*mult p.m t.d (f.k i))≤T-H+1 := by
    have e := Nat.mul_le_mul_left q (le_max_right (p.W/(wY-1)) (p.s+2*(p.m+2*t.d)))
    rw [ticket.uniform] at e ⊢
    simp only [mult,Nat.sub_zero,Nat.mul_zero,Nat.add_zero] at e ⊢
    have ac := after
    rw [ticket.uniform] at ac
    simp only [Nat.mul_zero,Nat.add_zero] at ac
    omega
  have hk i := BinaryOrderCap.order_le_three (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
  have act := interpolate_height p t.d H (5*q) (1755+q) x (by exact_mod_cast hmin) (by exact_mod_cast hs) L U
  have paid := weighted_paid p t.d f.WF H T f.k hk x counts pm tcap ht (wf.trans wW) wf low high span cv.le act
  rw [show p.q=q from qe] at paid
  let a : ℤ := (f.WF:ℤ)-(wY-1:ℕ)
  have load' : (p.W:ℤ)<(2*(p.m:ℤ)+3*t.d)*A-t.d*(a-(-5*(N:ℤ))) := by
    simpa [ticket.uniform] using load
  obtain ⟨G,proper,gW,gT,_,each⟩ := resultant_for_slot (by decide : 1<wY) ps ht dm
    BinaryIRSProfile.domain (linePow u₀ u₁ q) (B6407HybridP64.linePow_natDegree_le _ _ _)
    f.k f.fc f.F f.eq f.fw rfl f.slope f.invariant f.irreducible f.lifted f.ord f.exactOrd gc lc paid
    a (-5*(N:ℤ)) 20971 load'
  let R := resultant f.F G 1 p.s
  have original := weightedSupportDegree_resultant_le f.F G wY f.WF p.W 1 p.s f.fw.le gW (by simpa using f.lower)
  have before : weightedSupportDegree R wY≤p.W+p.s*(f.WF-(wY-1)) := by simpa only [R,Nat.one_mul] using original
  have room : weightedSupportDegree R wY≤t.WP :=
    before.trans ((Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right wf _)) _).trans wp)
  have rb : R.natDegree≤t.B := by
    have ne : R.coeff R.natDegree≠0 := by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr proper
    have e := (coeffWeight_le_of_ne R wY R.natDegree ne).trans room
    apply le_trans _ Bcap
    apply (Nat.le_div_iff_mul_le (by decide : 0<wY)).mpr
    rw [Nat.mul_comm R.natDegree]
    exact (Nat.le_add_left _ _).trans e
  have hR : ∀ j a, ((R.coeff j).coeff a).natDegree≤p.cap := by
    have degOf {F : ContactPoly (Polynomial K)} {h : ℕ} (mix : mixed q F≤h) :
        ∀ j a b,(((F.coeff j).coeff a).coeff b).natDegree≤h := by
      intro j a b
      by_cases zero : ((F.coeff j).coeff a).coeff b=0
      · simp [zero]
      · exact (Nat.le_add_right _ _).trans ((mixed_le_iff q h F).mp mix j a b zero)
    have d := degZ_resultant_le f.F G 1 p.s H T (degOf (le_rfl : mixed q f.F≤H)) (degOf gT)
    simpa only [Nat.one_mul,tcap] using d
  refine ⟨R,proper,room,rb,hR,native,?_⟩
  intro z P V deg many hit onF gap
  have fit (i : I) (hi : i∈V) : P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z := by
    simpa only [B6407HybridP64.eval_linePow] using hit i hi
  have hi : a-∑ i∈V,charge (f.k i)≤20971 := by
    change (f.WF:ℤ)-(wY-1:ℕ)-∑ i∈V,charge (f.k i)≤20971
    rw [B6402ProfileMatch.charge_gap]
    omega
  obtain ⟨zero,h⟩ := each z P V deg many fit onF (broad_lower f.WF f.lower f.k V) hi
  refine ⟨zero,?_⟩
  have ww := Int.ofNat_le.mpr before
  push_cast [Nat.cast_sub f.lower] at ww
  have dd := Int.ofNat_le.mpr dcap
  push_cast at dd
  change (weightedSupportDegree R wY:ℤ)-_+_≤_
  dsimp only [a] at h
  linarith only [h,ww,dd]

theorem of_witness {u₀ u₁ : I → K} {q : ℕ} (f : B6402HardFactor.Model u₀ u₁ q)
    (fund : Funded q) (seed : wYZ q f.F≤1755)
    (lo : (5242874:ℚ)/1048575≤(f.WF:ℚ)/wY) (hi : (f.WF:ℚ)/wY≤28/5)
    (V : Finset I) (small : Mild f.k V f.WF) (gap : G_val f.WF f.k V<20972) :
    ∃ (t : Ticket) (R : BiPoly (Polynomial K)), Suitable q t ∧ Equation f t R := by
  classical
  obtain ⟨t,lw,uw,ok,left,right⟩ := fund
  let x := profile f.k V f.WF
  have nn j : 0≤x j := by unfold x profile profileOf; split_ifs <;> positivity
  have rows : ∀ r∈source.toList,lhs r x≤r.bound := by
    apply valid_rows f.k V f.WF hi small
    rw [B6402ProfileMatch.charge_gap]
    omega
  have cval : x 22=(f.WF:ℚ)/wY := rfl
  have cs (j : Fin 4) : x ⟨j.val,by omega⟩=(count f.k j:ℚ)/N := by
    change (if j.val<4 then _ else _) = _
    simp only [j.isLt,ite_true]
  have cv : x 22*wY=f.WF := by rw [cval,div_mul_cancel₀ _ (by decide : (wY:ℚ)≠0)]
  obtain ⟨R,h⟩ := uniform_equation f seed t ok x cs cv
    (by rwa [ok.lo,cval]) (by rwa [ok.hi,cval])
    (sound _ _ _ true left x nn rows) (sound _ _ _ true right x nn rows)
  exact ⟨t,R,ok,h⟩

end ProximityPrize.SubmissionBinaryLower.B6407Density

end Merged_UniformEquation6407

-- merged module Binary6407DensityPacket
section Merged_Binary6407DensityPacket
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower
open BinaryWeightedMultiplicity B6402LinearCertificate B6401ContactKerD B6402DimensionBudget B6402LocalMoments
set_option maxRecDepth 16000
set_option maxHeartbeats 20000000
namespace ProximityPrize.SubmissionBinaryLower.B6407Density
attribute [local irreducible] certifies target
theorem src0 : varsKerDExact 1048575 1185879199 40=13122454308075 ∧ gMoment 1048575 1185879199 40=5113149230558170 := ProximityPrize.SubmissionBinaryLower.B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem cof0 : varsKerDExact 1048575 1180007179 39=12681232002575 ∧ gMoment 1048575 1180007179 39=4913421634527910 := ProximityPrize.SubmissionBinaryLower.B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local0n0 : rankKerD 400 40=6178860 ∧ localMoment 400 40=1728418470 := ProximityPrize.SubmissionBinaryLower.B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local0n1 : rankKerD 400 39=6033680 ∧ localMoment 400 39=1685726190 := ProximityPrize.SubmissionBinaryLower.B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local0n2 : rankKerD 399 39=6002860 ∧ localMoment 399 39=1673117010 := ProximityPrize.SubmissionBinaryLower.B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local0n3 : rankKerD 398 39=5972119 ∧ localMoment 398 39=1660570872 := ProximityPrize.SubmissionBinaryLower.B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local0n4 : rankKerD 397 39=5941457 ∧ localMoment 397 39=1648087618 := ProximityPrize.SubmissionBinaryLower.B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem quot0L : B6402ProfileSecant.vquotLbQ 1185879199 1 400 40 (5242874/1048575) = (3585837413010643457/2814747082752000000) := by
  change ((varsKerDExact 1048575 1185879199 40:ℚ)-varsKerDUpperQ 1048575 ((1185879199:ℚ)-(5242874/1048575)*1048575) 39) / _ = _
  rw [src0.1, show ((1185879199:ℚ)-(5242874/1048575)*1048575)=(((1180636325:ℤ):ℚ)/((1:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 39 (by decide) 1180636325 1 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 39 1180636325 1=106493182795707301543 := by decide +kernel
  rw [atom]; decide +kernel
theorem quot0R : B6402ProfileSecant.vquotLbQ 1185879199 1 400 40 (28/5) = (1233737775899682987/938249027584000000) := by
  change ((varsKerDExact 1048575 1185879199 40:ℚ)-varsKerDUpperQ 1048575 ((1185879199:ℚ)-(28/5)*1048575) 39) / _ = _
  rw [src0.1, show ((1185879199:ℚ)-(28/5)*1048575)=(((1180007179:ℤ):ℚ)/((1:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 39 (by decide) 1180007179 1 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 39 1180007179 1=106377806881018896039 := by decide +kernel
  rw [atom]; decide +kernel
def packet1 : Ticket := ⟨⟨1185879199,5872020,400,40,0,0,1,26650360873,(5242874/1048575),(28/5)⟩,0,1378817039,1314,838840,⟨true,6,17179869184,6,16185,417589,78790696,18428571429,0,0⟩⟩
theorem packet1_ok : Suitable 1 packet1 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def packet1e0w : Weights := [(0,(209171181515226693831483149/7011650096000000)),(1,(923581214427345990941711417/652084080803840000)),(2,(68090302100413711727837351/21034950288000000)),(3,(68090302100413711727837351/14023300192000000))]
def packet1e0r : Row := ⟨[(0,(48363741876593/2000)),(1,(117261586333421/4000)),(2,(5509722178116431/160000)),(3,(1265375104893211/32000)),(22,(-596591229672489303/327680000))],(376024141666264556686442329/15133048832000000)⟩
theorem packet1e0c0 : weightedCost packet1.plan packet1.d 0 26650360673 5=3869099350127440 := by
  change ((rankKerD 400 40:ℚ)-rankKerD 400 39)*(26650360673+1)+5*(rankKerD 400 39:ℚ)-1*((localMoment 400 40:ℚ)-localMoment 400 39)=_
  rw [local0n0.1,local0n1.1,local0n0.2,local0n1.2]; decide +kernel
theorem packet1e0c1 : weightedCost packet1.plan packet1.d 1 26650360673 5=4690463453336840 := by
  change ((rankKerD 400 40:ℚ)-rankKerD 399 39)*(26650360673+1)+5*(rankKerD 399 39:ℚ)-1*((localMoment 400 40:ℚ)-localMoment 399 39)=_
  rw [local0n0.1,local0n2.1,local0n0.2,local0n2.2]; decide +kernel
theorem packet1e0c2 : weightedCost packet1.plan packet1.d 2 26650360673 5=5509722178116431 := by
  change ((rankKerD 400 40:ℚ)-rankKerD 398 39)*(26650360673+1)+5*(rankKerD 398 39:ℚ)-1*((localMoment 400 40:ℚ)-localMoment 398 39)=_
  rw [local0n0.1,local0n3.1,local0n0.2,local0n3.2]; decide +kernel
theorem packet1e0c3 : weightedCost packet1.plan packet1.d 3 26650360673 5=6326875524466055 := by
  change ((rankKerD 400 40:ℚ)-rankKerD 397 39)*(26650360673+1)+5*(rankKerD 397 39:ℚ)-1*((localMoment 400 40:ℚ)-localMoment 397 39)=_
  rw [local0n0.1,local0n4.1,local0n0.2,local0n4.2]; decide +kernel
theorem packet1Slope : B6402EndpointBudget.slope packet1.plan=(44771719/655360000) := by
  change (B6402ProfileSecant.vquotLbQ 1185879199 1 400 40 (28/5)-B6402ProfileSecant.vquotLbQ 1185879199 1 400 40 (5242874/1048575))/(_-_)=_
  rw [quot0R,quot0L]; decide +kernel
theorem packet1e0T : (packet1.plan.cap:ℚ)-packet1.plan.s*5=26650360673 := by decide +kernel
theorem packet1e0bound : B6402EndpointBudget.rhs packet1.plan 5=(376024141666264556686442329/15133048832000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [packet1e0T]
  change (B6402ProfileSecant.vquotLbQ 1185879199 1 400 40 (5242874/1048575)-B6402EndpointBudget.slope packet1.plan*(5242874/1048575))*(26650360673+1)+
    (5*(varsKerDExact 1048575 1180007179 39:ℚ)-1*((gMoment 1048575 1185879199 40:ℚ)-gMoment 1048575 1180007179 39))/_=_
  rw [quot0L,packet1Slope,cof0.1,src0.2,cof0.2]; decide +kernel
theorem packet1e0_value : target packet1.plan packet1.d 5=packet1e0r := by
  unfold target; dsimp only
  rw [packet1e0T,packet1e0bound,packet1Slope,packet1e0c0,packet1e0c1,packet1e0c2,packet1e0c3]
  decide +kernel
theorem packet1e0_proof : certifies 23 source packet1e0w packet1e0r true=true := (ProximityPrize.SubmissionBinaryLower.B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
def packet1e1w : Weights := [(0,(589482205453723793366823789/19760104816000000)),(1,(923578245903957443549191497/652084080803840000)),(2,(191890297859370838156300411/59280314448000000)),(3,(191890297859370838156300411/39520209632000000))]
def packet1e1r : Row := ⟨[(0,(24181873416837/1000)),(1,(46904616373047/1600)),(2,(137742953878929/4000)),(3,(3163434650125571/80000)),(22,(-596589661766889923/327680000))],(1059704436459486398240878469/42647683072000000)⟩
theorem packet1e1c0 : weightedCost packet1.plan packet1.d 0 26650290633 1756=3869099746693920 := by
  change ((rankKerD 400 40:ℚ)-rankKerD 400 39)*(26650290633+1)+1756*(rankKerD 400 39:ℚ)-1*((localMoment 400 40:ℚ)-localMoment 400 39)=_
  rw [local0n0.1,local0n1.1,local0n0.2,local0n1.2]; decide +kernel
theorem packet1e1c1 : weightedCost packet1.plan packet1.d 1 26650290633 1756=4690461637304700 := by
  change ((rankKerD 400 40:ℚ)-rankKerD 399 39)*(26650290633+1)+1756*(rankKerD 399 39:ℚ)-1*((localMoment 400 40:ℚ)-localMoment 399 39)=_
  rw [local0n0.1,local0n2.1,local0n0.2,local0n2.2]; decide +kernel
theorem packet1e1c2 : weightedCost packet1.plan packet1.d 2 26650290633 1756=5509718155157160 := by
  change ((rankKerD 400 40:ℚ)-rankKerD 398 39)*(26650290633+1)+1756*(rankKerD 398 39:ℚ)-1*((localMoment 400 40:ℚ)-localMoment 398 39)=_
  rw [local0n0.1,local0n3.1,local0n0.2,local0n3.2]; decide +kernel
theorem packet1e1c3 : weightedCost packet1.plan packet1.d 3 26650290633 1756=6326869300251142 := by
  change ((rankKerD 400 40:ℚ)-rankKerD 397 39)*(26650290633+1)+1756*(rankKerD 397 39:ℚ)-1*((localMoment 400 40:ℚ)-localMoment 397 39)=_
  rw [local0n0.1,local0n4.1,local0n0.2,local0n4.2]; decide +kernel
theorem packet1e1T : (packet1.plan.cap:ℚ)-packet1.plan.s*1756=26650290633 := by decide +kernel
theorem packet1e1bound : B6402EndpointBudget.rhs packet1.plan 1756=(1059704436459486398240878469/42647683072000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [packet1e1T]
  change (B6402ProfileSecant.vquotLbQ 1185879199 1 400 40 (5242874/1048575)-B6402EndpointBudget.slope packet1.plan*(5242874/1048575))*(26650290633+1)+
    (1756*(varsKerDExact 1048575 1180007179 39:ℚ)-1*((gMoment 1048575 1185879199 40:ℚ)-gMoment 1048575 1180007179 39))/_=_
  rw [quot0L,packet1Slope,cof0.1,src0.2,cof0.2]; decide +kernel
theorem packet1e1_value : target packet1.plan packet1.d 1756=packet1e1r := by
  unfold target; dsimp only
  rw [packet1e1T,packet1e1bound,packet1Slope,packet1e1c0,packet1e1c1,packet1e1c2,packet1e1c3]
  decide +kernel
theorem packet1e1_proof : certifies 23 source packet1e1w packet1e1r true=true := (ProximityPrize.SubmissionBinaryLower.B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem funded1 : Funded 1 := by
  refine ⟨packet1,packet1e0w,packet1e1w,packet1_ok,?_,?_⟩
  · rw [show 5*(((1:ℕ):ℚ))=5 by norm_num]
    exact BinaryRowFive.checked_as _ _ packet1e0_value packet1e0_proof
  · rw [show (1755:ℚ)+(((1:ℕ):ℚ))=1756 by norm_num]
    exact BinaryRowFive.checked_as _ _ packet1e1_value packet1e1_proof
def packet2 : Ticket := ⟨⟨1185879199,5872020,400,40,0,0,2,53300780806,(5242874/1048575),(28/5)⟩,0,1378817039,1314,838840,⟨true,6,4294967296,21,16187,417587,78791063,18428571429,0,0⟩⟩
theorem packet2_ok : Suitable 2 packet2 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def packet2e0w : Weights := [(0,(25937255248150103772436914309/434722305952000000)),(1,(3694328950207699820698613587/1304168161607680000)),(2,(8443206814860898965869707091/1304166917856000000)),(3,(8443206814860898965869707091/869444611904000000))]
def packet2e0r : Row := ⟨[(0,(15476414548881/320)),(1,(117261716263221/2000)),(2,(11019456566149581/160000)),(3,(12653765069715887/160000)),(22,(-2386367562862909633/655360000))],(46627045230901798399210684589/938249027584000000)⟩
theorem packet2e0c0 : weightedCost packet2.plan packet2.d 0 53300780406 10=7738207274440500 := by
  change ((rankKerD 400 40:ℚ)-rankKerD 400 39)*(53300780406+1)+10*(rankKerD 400 39:ℚ)-2*((localMoment 400 40:ℚ)-localMoment 400 39)=_
  rw [local0n0.1,local0n1.1,local0n0.2,local0n1.2]; decide +kernel
theorem packet2e0c1 : weightedCost packet2.plan packet2.d 1 53300780406 10=9380937301057680 := by
  change ((rankKerD 400 40:ℚ)-rankKerD 399 39)*(53300780406+1)+10*(rankKerD 399 39:ℚ)-2*((localMoment 400 40:ℚ)-localMoment 399 39)=_
  rw [local0n0.1,local0n2.1,local0n0.2,local0n2.2]; decide +kernel
theorem packet2e0c2 : weightedCost packet2.plan packet2.d 2 53300780406 10=11019456566149581 := by
  change ((rankKerD 400 40:ℚ)-rankKerD 398 39)*(53300780406+1)+10*(rankKerD 398 39:ℚ)-2*((localMoment 400 40:ℚ)-localMoment 398 39)=_
  rw [local0n0.1,local0n3.1,local0n0.2,local0n3.2]; decide +kernel
theorem packet2e0c3 : weightedCost packet2.plan packet2.d 3 53300780406 10=12653765069715887 := by
  change ((rankKerD 400 40:ℚ)-rankKerD 397 39)*(53300780406+1)+10*(rankKerD 397 39:ℚ)-2*((localMoment 400 40:ℚ)-localMoment 397 39)=_
  rw [local0n0.1,local0n4.1,local0n0.2,local0n4.2]; decide +kernel
theorem packet2Slope : B6402EndpointBudget.slope packet2.plan=(44771719/655360000) := by
  change (B6402ProfileSecant.vquotLbQ 1185879199 1 400 40 (28/5)-B6402ProfileSecant.vquotLbQ 1185879199 1 400 40 (5242874/1048575))/(_-_)=_
  rw [quot0R,quot0L]; decide +kernel
theorem packet2e0T : (packet2.plan.cap:ℚ)-packet2.plan.s*10=53300780406 := by decide +kernel
theorem packet2e0bound : B6402EndpointBudget.rhs packet2.plan 10=(46627045230901798399210684589/938249027584000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [packet2e0T]
  change (B6402ProfileSecant.vquotLbQ 1185879199 1 400 40 (5242874/1048575)-B6402EndpointBudget.slope packet2.plan*(5242874/1048575))*(53300780406+1)+
    (10*(varsKerDExact 1048575 1180007179 39:ℚ)-2*((gMoment 1048575 1185879199 40:ℚ)-gMoment 1048575 1180007179 39))/_=_
  rw [quot0L,packet2Slope,cof0.1,src0.2,cof0.2]; decide +kernel
theorem packet2e0_value : target packet2.plan packet2.d 10=packet2e0r := by
  unfold target; dsimp only
  rw [packet2e0T,packet2e0bound,packet2Slope,packet2e0c0,packet2e0c1,packet2e0c2,packet2e0c3]
  decide +kernel
theorem packet2e0_proof : certifies 23 source packet2e0w packet2e0r true=true := (ProximityPrize.SubmissionBinaryLower.B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
def packet2e1w : Weights := [(0,(25937250525002277478089249949/434722305952000000)),(1,(3694323026723565277814853107/1304168161607680000)),(2,(8443194665359384415104587251/1304166917856000000)),(3,(8443194665359384415104587251/869444611904000000))]
def packet2e1r : Row := ⟨[(0,(386910383505053/8000)),(1,(93809354891741/1600)),(2,(5509726276190197/80000)),(3,(6326879429859813/80000)),(22,(-2386364434215185913/655360000))],(46627046047831621949784418829/938249027584000000)⟩
theorem packet2e1c0 : weightedCost packet2.plan packet2.d 0 53300710526 1757=7738207670101060 := by
  change ((rankKerD 400 40:ℚ)-rankKerD 400 39)*(53300710526+1)+1757*(rankKerD 400 39:ℚ)-2*((localMoment 400 40:ℚ)-localMoment 400 39)=_
  rw [local0n0.1,local0n1.1,local0n0.2,local0n1.2]; decide +kernel
theorem packet2e1c1 : weightedCost packet2.plan packet2.d 1 53300710526 1757=9380935489174100 := by
  change ((rankKerD 400 40:ℚ)-rankKerD 399 39)*(53300710526+1)+1757*(rankKerD 399 39:ℚ)-2*((localMoment 400 40:ℚ)-localMoment 399 39)=_
  rw [local0n0.1,local0n2.1,local0n0.2,local0n2.2]; decide +kernel
theorem packet2e1c2 : weightedCost packet2.plan packet2.d 2 53300710526 1757=11019452552380394 := by
  change ((rankKerD 400 40:ℚ)-rankKerD 398 39)*(53300710526+1)+1757*(rankKerD 398 39:ℚ)-2*((localMoment 400 40:ℚ)-localMoment 398 39)=_
  rw [local0n0.1,local0n3.1,local0n0.2,local0n3.2]; decide +kernel
theorem packet2e1c3 : weightedCost packet2.plan packet2.d 3 53300710526 1757=12653758859719626 := by
  change ((rankKerD 400 40:ℚ)-rankKerD 397 39)*(53300710526+1)+1757*(rankKerD 397 39:ℚ)-2*((localMoment 400 40:ℚ)-localMoment 397 39)=_
  rw [local0n0.1,local0n4.1,local0n0.2,local0n4.2]; decide +kernel
theorem packet2e1T : (packet2.plan.cap:ℚ)-packet2.plan.s*1757=53300710526 := by decide +kernel
theorem packet2e1bound : B6402EndpointBudget.rhs packet2.plan 1757=(46627046047831621949784418829/938249027584000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [packet2e1T]
  change (B6402ProfileSecant.vquotLbQ 1185879199 1 400 40 (5242874/1048575)-B6402EndpointBudget.slope packet2.plan*(5242874/1048575))*(53300710526+1)+
    (1757*(varsKerDExact 1048575 1180007179 39:ℚ)-2*((gMoment 1048575 1185879199 40:ℚ)-gMoment 1048575 1180007179 39))/_=_
  rw [quot0L,packet2Slope,cof0.1,src0.2,cof0.2]; decide +kernel
theorem packet2e1_value : target packet2.plan packet2.d 1757=packet2e1r := by
  unfold target; dsimp only
  rw [packet2e1T,packet2e1bound,packet2Slope,packet2e1c0,packet2e1c1,packet2e1c2,packet2e1c3]
  decide +kernel
theorem packet2e1_proof : certifies 23 source packet2e1w packet2e1r true=true := (ProximityPrize.SubmissionBinaryLower.B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem funded2 : Funded 2 := by
  refine ⟨packet2,packet2e0w,packet2e1w,packet2_ok,?_,?_⟩
  · rw [show 5*(((2:ℕ):ℚ))=10 by norm_num]
    exact BinaryRowFive.checked_as _ _ packet2e0_value packet2e0_proof
  · rw [show (1755:ℚ)+(((2:ℕ):ℚ))=1757 by norm_num]
    exact BinaryRowFive.checked_as _ _ packet2e1_value packet2e1_proof
end ProximityPrize.SubmissionBinaryLower.B6407Density

end Merged_Binary6407DensityPacket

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

private theorem charge_gap (W : ℕ) (k : I → ℕ) (S : Finset I) :
    (W:ℤ)-(wY-1:ℕ)-(∑ i∈S,charge (k i))=G_val W k S := by
  have hsum : (∑ i∈S,charge (k i)) =
      (((S.filter fun i => k i = 1).card + 3 * (S.filter fun i => k i = 2).card +
        5 * (S.filter fun i => 3 ≤ k i).card : ℕ) : ℤ) -
      ((S.filter fun i => k i = 0).card : ℤ) := by
    have term (i : I) : charge (k i) = (if k i = 1 then (1:ℤ) else 0) + (if k i = 2 then 3 else 0) +
        (if 3 ≤ k i then 5 else 0) - (if k i = 0 then 1 else 0) := by
      unfold charge; split_ifs <;> omega
    simp only [term, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite,
      Finset.sum_const_zero, add_zero, sub_zero, Finset.sum_const, nsmul_eq_mul]
    push_cast; ring
  unfold G_val
  omega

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
    (seed : wYZ q f.F≤1902) (t : Ticket) (ticket : Suitable q t)
    (x : Fin 23→ℚ) (counts : ∀ j : Fin 4,x ⟨j.val,by omega⟩=(count f.k j:ℚ)/N)
    (cv : x 22*wY=f.WF) (low : t.plan.lo≤x 22) (high : x 22≤t.plan.hi)
    (L : holds t.plan t.d (5*q) x) (U : holds t.plan t.d ((1902:ℚ)+q) x) :
    ∃ R : BiPoly (Polynomial K), Equation f t R := by
  classical
  have ok := ticket.sound
  simp only [soundTicketFor,soundTicketBand,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨qe,pm,dm,ps,span,wcap,wW,cap,load,wp,Bcap,dcap⟩,native⟩ := ok
  let p := t.plan
  let H := mixed q f.F
  let T := p.cap-p.s*H
  have hs : H≤1902+q := (at_most_input q f.F).trans (by rw [f.slope,mul_one]; omega)
  have hmin : 5*q≤H := quartic_lower q f.F f.quartic
  have sH := Nat.mul_le_mul_left p.s hs
  change p.s*(1902+q)+(1902+q)+q*max (p.W/(wY-1)) (p.s+2*(p.m+2*t.d))≤p.cap at cap
  have after : (1902+q)+q*max (p.W/(wY-1)) (p.s+2*(p.m+2*t.d))≤T := by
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
  have act := interpolate_height p t.d H (5*q) (1902+q) x (by exact_mod_cast hmin) (by exact_mod_cast hs) L U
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
    rw [charge_gap]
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
    (fund : Funded q) (seed : wYZ q f.F≤1902)
    (lo : (5242874:ℚ)/1048575≤(f.WF:ℚ)/wY) (hi : (f.WF:ℚ)/wY≤28/5)
    (V : Finset I) (small : Mild f.k V f.WF) (gap : G_val f.WF f.k V<20972) :
    ∃ (t : Ticket) (R : BiPoly (Polynomial K)), Suitable q t ∧ Equation f t R := by
  classical
  obtain ⟨t,lw,uw,ok,left,right⟩ := fund
  let x := profile f.k V f.WF
  have nn j : 0≤x j := by unfold x profile profileOf; split_ifs <;> positivity
  have rows : ∀ r∈source.toList,lhs r x≤r.bound := by
    apply valid_rows f.k V f.WF hi small
    rw [charge_gap]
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
theorem src0 : varsKerDExact 1048575 1185750399 40=13119555921675 ∧ gMoment 1048575 1185750399 40=5111483194186170 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem cof0 : varsKerDExact 1048575 1179878379 39=12678416627775 ∧ gMoment 1048575 1179878379 39=4911811048874310 := B6402DimensionBudget.fm_bridgeEG _ _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local0n0 : rankKerD 400 40=6178860 ∧ localMoment 400 40=1728418470 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local0n1 : rankKerD 400 39=6033680 ∧ localMoment 400 39=1685726190 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local0n2 : rankKerD 399 39=6002860 ∧ localMoment 399 39=1673117010 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local0n3 : rankKerD 398 39=5972119 ∧ localMoment 398 39=1660570872 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local0n4 : rankKerD 397 39=5941457 ∧ localMoment 397 39=1648087618 := B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem quot0L : B6402ProfileSecant.vquotLbQ 1185750399 1 400 40 (5242874/1048575) = (1195049694318704619/938249027584000000) := by
  change ((varsKerDExact 1048575 1185750399 40:ℚ)-varsKerDUpperQ 1048575 ((1185750399:ℚ)-(5242874/1048575)*1048575) 39) / _ = _
  rw [src0.1, show ((1185750399:ℚ)-(5242874/1048575)*1048575)=(((1180507525:ℤ):ℚ)/((1:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 39 (by decide) 1180507525 1 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 39 1180507525 1=106469557721606791143 := by decide +kernel
  rw [atom]; decide +kernel
theorem quot0R : B6402ProfileSecant.vquotLbQ 1185750399 1 400 40 (28/5) = (3700512194271760961/2814747082752000000) := by
  change ((varsKerDExact 1048575 1185750399 40:ℚ)-varsKerDUpperQ 1048575 ((1185750399:ℚ)-(28/5)*1048575) 39) / _ = _
  rw [src0.1, show ((1185750399:ℚ)-(28/5)*1048575)=(((1179878379:ℤ):ℚ)/((1:ℤ):ℚ)) by norm_num]
  rw [←B6407IntFarkas.varsKerDUpperNum_eq 1048575 39 (by decide) 1179878379 1 (by decide)]
  have atom : B6407IntFarkas.varsKerDUpperNum 1048575 39 1179878379 1=106354194610291144039 := by decide +kernel
  rw [atom]; decide +kernel
def packet1 : Ticket := ⟨⟨1185750399,5872020,400,40,0,0,1,26644001856,(5242874/1048575),(28/5)⟩,0,1378688239,1314,838840,⟨true,6,17646275789,5,16179,417434,78809467,19142857143,0,0⟩⟩
theorem packet1_ok : Suitable 1 packet1 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
theorem packet1Slope : B6402EndpointBudget.slope packet1.plan=(2865072041/41943040000) := by
  change (B6402ProfileSecant.vquotLbQ 1185750399 1 400 40 (28/5)-B6402ProfileSecant.vquotLbQ 1185750399 1 400 40 (5242874/1048575))/(_-_)=_
  rw [quot0R,quot0L]; decide +kernel
def packet1e0w : Weights := [(0,(117233606658621/4000)),(1,(8350569457973631811/5242880000)),(2,(136510540372999/40000)),(3,(409531621118997/80000))]
def packet1e0r : Row := ⟨[(0,(193408807401969/8000)),(1,(117233606658621/4000)),(2,(2754203754291417/80000)),(3,(1581341468688301/40000)),(22,(-76336984207828371937/41943040000))],(69908304820211224587673766017/2814747082752000000)⟩
theorem packet1e0c0 : weightedCost packet1.plan packet1.d 0 26644001656 5=3868176148039380 := by
  change ((rankKerD 400 40:ℚ)-rankKerD 400 39)*(26644001656+1)+5*(rankKerD 400 39:ℚ)-1*((localMoment 400 40:ℚ)-localMoment 400 39)=_
  rw [local0n0.1,local0n1.1,local0n0.2,local0n1.2]; decide +kernel
theorem packet1e0c1 : weightedCost packet1.plan packet1.d 1 26644001656 5=4689344266344840 := by
  change ((rankKerD 400 40:ℚ)-rankKerD 399 39)*(26644001656+1)+5*(rankKerD 399 39:ℚ)-1*((localMoment 400 40:ℚ)-localMoment 399 39)=_
  rw [local0n0.1,local0n2.1,local0n0.2,local0n2.2]; decide +kernel
theorem packet1e0c2 : weightedCost packet1.plan packet1.d 2 26644001656 5=5508407508582834 := by
  change ((rankKerD 400 40:ℚ)-rankKerD 398 39)*(26644001656+1)+5*(rankKerD 398 39:ℚ)-1*((localMoment 400 40:ℚ)-localMoment 398 39)=_
  rw [local0n0.1,local0n3.1,local0n0.2,local0n3.2]; decide +kernel
theorem packet1e0c3 : weightedCost packet1.plan packet1.d 3 26644001656 5=6325365874753204 := by
  change ((rankKerD 400 40:ℚ)-rankKerD 397 39)*(26644001656+1)+5*(rankKerD 397 39:ℚ)-1*((localMoment 400 40:ℚ)-localMoment 397 39)=_
  rw [local0n0.1,local0n4.1,local0n0.2,local0n4.2]; decide +kernel
theorem packet1e0T : (packet1.plan.cap:ℚ)-packet1.plan.s*5=26644001656 := by decide +kernel
theorem packet1e0bound : B6402EndpointBudget.rhs packet1.plan 5=(69908304820211224587673766017/2814747082752000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [packet1e0T]
  change (B6402ProfileSecant.vquotLbQ 1185750399 1 400 40 (5242874/1048575)-B6402EndpointBudget.slope packet1.plan*(5242874/1048575))*(26644001656+1)+
    (5*(varsKerDExact 1048575 1179878379 39:ℚ)-1*((gMoment 1048575 1185750399 40:ℚ)-gMoment 1048575 1179878379 39))/_=_
  rw [quot0L,packet1Slope,cof0.1,src0.2,cof0.2]; decide +kernel
theorem packet1e0_value : target packet1.plan packet1.d 5=packet1e0r := by
  unfold target; dsimp only
  rw [packet1e0T,packet1e0bound,packet1Slope,packet1e0c0,packet1e0c1,packet1e0c2,packet1e0c3]; decide +kernel
theorem packet1e0_proof : certifies 23 source packet1e0w packet1e0r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
def packet1e1w : Weights := [(0,(14654194680791/500)),(1,(66804355112657502483/41943040000)),(2,(34127535418119/10000)),(3,(102382606254357/20000))]
def packet1e1r : Row := ⟨[(0,(193408828894921/8000)),(1,(14654194680791/500)),(2,(688550393485997/20000)),(3,(632535912800283/16000)),(22,(-76336766691559019217/41943040000))],(2118433560065592511855685409/85295366144000000)⟩
theorem packet1e1c0 : weightedCost packet1.plan packet1.d 0 26643925736 1903=3868176577898420 := by
  change ((rankKerD 400 40:ℚ)-rankKerD 400 39)*(26643925736+1)+1903*(rankKerD 400 39:ℚ)-1*((localMoment 400 40:ℚ)-localMoment 400 39)=_
  rw [local0n0.1,local0n1.1,local0n0.2,local0n1.2]; decide +kernel
theorem packet1e1c1 : weightedCost packet1.plan packet1.d 1 26643925736 1903=4689342297853120 := by
  change ((rankKerD 400 40:ℚ)-rankKerD 399 39)*(26643925736+1)+1903*(rankKerD 399 39:ℚ)-1*((localMoment 400 40:ℚ)-localMoment 399 39)=_
  rw [local0n0.1,local0n2.1,local0n0.2,local0n2.2]; decide +kernel
theorem packet1e1c2 : weightedCost packet1.plan packet1.d 2 26643925736 1903=5508403147887976 := by
  change ((rankKerD 400 40:ℚ)-rankKerD 398 39)*(26643925736+1)+1903*(rankKerD 398 39:ℚ)-1*((localMoment 400 40:ℚ)-localMoment 398 39)=_
  rw [local0n0.1,local0n3.1,local0n0.2,local0n3.2]; decide +kernel
theorem packet1e1c3 : weightedCost packet1.plan packet1.d 3 26643925736 1903=6325359128002830 := by
  change ((rankKerD 400 40:ℚ)-rankKerD 397 39)*(26643925736+1)+1903*(rankKerD 397 39:ℚ)-1*((localMoment 400 40:ℚ)-localMoment 397 39)=_
  rw [local0n0.1,local0n4.1,local0n0.2,local0n4.2]; decide +kernel
theorem packet1e1T : (packet1.plan.cap:ℚ)-packet1.plan.s*1903=26643925736 := by decide +kernel
theorem packet1e1bound : B6402EndpointBudget.rhs packet1.plan 1903=(2118433560065592511855685409/85295366144000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [packet1e1T]
  change (B6402ProfileSecant.vquotLbQ 1185750399 1 400 40 (5242874/1048575)-B6402EndpointBudget.slope packet1.plan*(5242874/1048575))*(26643925736+1)+
    (1903*(varsKerDExact 1048575 1179878379 39:ℚ)-1*((gMoment 1048575 1185750399 40:ℚ)-gMoment 1048575 1179878379 39))/_=_
  rw [quot0L,packet1Slope,cof0.1,src0.2,cof0.2]; decide +kernel
theorem packet1e1_value : target packet1.plan packet1.d 1903=packet1e1r := by
  unfold target; dsimp only
  rw [packet1e1T,packet1e1bound,packet1Slope,packet1e1c0,packet1e1c1,packet1e1c2,packet1e1c3]; decide +kernel
theorem packet1e1_proof : certifies 23 source packet1e1w packet1e1r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem funded1 : Funded 1 := by
  refine ⟨packet1,packet1e0w,packet1e1w,packet1_ok,?_,?_⟩
  · rw [show 5*(((1:ℕ):ℚ))=5 by norm_num]
    exact BinaryRowFive.checked_as _ _ packet1e0_value packet1e0_proof
  · rw [show (1902:ℚ)+(((1:ℕ):ℚ))=1903 by norm_num]
    exact BinaryRowFive.checked_as _ _ packet1e1_value packet1e1_proof
def packet2 : Ticket := ⟨⟨1185750399,5872020,400,40,0,0,2,53288322857,(5242874/1048575),(28/5)⟩,0,1378688239,1314,838840,⟨true,6,8823137895,10,16179,417434,78809467,19142857143,0,0⟩⟩
theorem packet2_ok : Suitable 2 packet2 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
theorem packet2Slope : B6402EndpointBudget.slope packet2.plan=(2865072041/41943040000) := by
  change (B6402ProfileSecant.vquotLbQ 1185750399 1 400 40 (28/5)-B6402ProfileSecant.vquotLbQ 1185750399 1 400 40 (5242874/1048575))/(_-_)=_
  rw [quot0R,quot0L]; decide +kernel
def packet2e0w : Weights := [(0,(117234308775421/2000)),(1,(33402477879489625343/10485760000)),(2,(136511357940141/20000)),(3,(409534073820423/40000))]
def packet2e0r : Row := ⟨[(0,(193409965735117/4000)),(1,(117234308775421/2000)),(2,(2754220249328843/40000)),(3,(79067546970309/1000)),(22,(-76337441393104098389/20971520000))],(69908723503873791561710760149/1407373541376000000)⟩
theorem packet2e0c0 : weightedCost packet2.plan packet2.d 0 53288322457 10=7736398629404680 := by
  change ((rankKerD 400 40:ℚ)-rankKerD 400 39)*(53288322457+1)+10*(rankKerD 400 39:ℚ)-2*((localMoment 400 40:ℚ)-localMoment 400 39)=_
  rw [local0n0.1,local0n1.1,local0n0.2,local0n1.2]; decide +kernel
theorem packet2e0c1 : weightedCost packet2.plan packet2.d 1 53288322457 10=9378744702033680 := by
  change ((rankKerD 400 40:ℚ)-rankKerD 399 39)*(53288322457+1)+10*(rankKerD 399 39:ℚ)-2*((localMoment 400 40:ℚ)-localMoment 399 39)=_
  rw [local0n0.1,local0n2.1,local0n0.2,local0n2.2]; decide +kernel
theorem packet2e0c2 : weightedCost packet2.plan packet2.d 2 53288322457 10=11016880997315372 := by
  change ((rankKerD 400 40:ℚ)-rankKerD 398 39)*(53288322457+1)+10*(rankKerD 398 39:ℚ)-2*((localMoment 400 40:ℚ)-localMoment 398 39)=_
  rw [local0n0.1,local0n3.1,local0n0.2,local0n3.2]; decide +kernel
theorem packet2e0c3 : weightedCost packet2.plan packet2.d 3 53288322457 10=12650807515249440 := by
  change ((rankKerD 400 40:ℚ)-rankKerD 397 39)*(53288322457+1)+10*(rankKerD 397 39:ℚ)-2*((localMoment 400 40:ℚ)-localMoment 397 39)=_
  rw [local0n0.1,local0n4.1,local0n0.2,local0n4.2]; decide +kernel
theorem packet2e0T : (packet2.plan.cap:ℚ)-packet2.plan.s*10=53288322457 := by decide +kernel
theorem packet2e0bound : B6402EndpointBudget.rhs packet2.plan 10=(69908723503873791561710760149/1407373541376000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [packet2e0T]
  change (B6402ProfileSecant.vquotLbQ 1185750399 1 400 40 (5242874/1048575)-B6402EndpointBudget.slope packet2.plan*(5242874/1048575))*(53288322457+1)+
    (10*(varsKerDExact 1048575 1179878379 39:ℚ)-2*((gMoment 1048575 1185750399 40:ℚ)-gMoment 1048575 1179878379 39))/_=_
  rw [quot0L,packet2Slope,cof0.1,src0.2,cof0.2]; decide +kernel
theorem packet2e0_value : target packet2.plan packet2.d 10=packet2e0r := by
  unfold target; dsimp only
  rw [packet2e0T,packet2e0bound,packet2Slope,packet2e0c0,packet2e0c1,packet2e0c2,packet2e0c3]; decide +kernel
theorem packet2e0_proof : certifies 23 source packet2e0w packet2e0r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
def packet2e1w : Weights := [(0,(234468568442263/4000)),(1,(133609711389484760857/41943040000)),(2,(273022318020013/40000)),(3,(819066954060039/80000))]
def packet2e1r : Row := ⟨[(0,(38681995291789/800)),(1,(234468568442263/4000)),(2,(5508438322905299/80000)),(3,(6325400391358859/80000)),(22,(-76337332864175185309/20971520000))],(69908724832045446937619594869/1407373541376000000)⟩
theorem packet2e1c0 : weightedCost packet2.plan packet2.d 0 53288246697 1904=7736399058357800 := by
  change ((rankKerD 400 40:ℚ)-rankKerD 400 39)*(53288246697+1)+1904*(rankKerD 400 39:ℚ)-2*((localMoment 400 40:ℚ)-localMoment 400 39)=_
  rw [local0n0.1,local0n1.1,local0n0.2,local0n1.2]; decide +kernel
theorem packet2e1c1 : weightedCost packet2.plan packet2.d 1 53288246697 1904=9378742737690520 := by
  change ((rankKerD 400 40:ℚ)-rankKerD 399 39)*(53288246697+1)+1904*(rankKerD 399 39:ℚ)-2*((localMoment 400 40:ℚ)-localMoment 399 39)=_
  rw [local0n0.1,local0n2.1,local0n0.2,local0n2.2]; decide +kernel
theorem packet2e1c2 : weightedCost packet2.plan packet2.d 2 53288246697 1904=11016876645810598 := by
  change ((rankKerD 400 40:ℚ)-rankKerD 398 39)*(53288246697+1)+1904*(rankKerD 398 39:ℚ)-2*((localMoment 400 40:ℚ)-localMoment 398 39)=_
  rw [local0n0.1,local0n3.1,local0n0.2,local0n3.2]; decide +kernel
theorem packet2e1c3 : weightedCost packet2.plan packet2.d 3 53288246697 1904=12650800782717718 := by
  change ((rankKerD 400 40:ℚ)-rankKerD 397 39)*(53288246697+1)+1904*(rankKerD 397 39:ℚ)-2*((localMoment 400 40:ℚ)-localMoment 397 39)=_
  rw [local0n0.1,local0n4.1,local0n0.2,local0n4.2]; decide +kernel
theorem packet2e1T : (packet2.plan.cap:ℚ)-packet2.plan.s*1904=53288246697 := by decide +kernel
theorem packet2e1bound : B6402EndpointBudget.rhs packet2.plan 1904=(69908724832045446937619594869/1407373541376000000) := by
  unfold B6402EndpointBudget.rhs; dsimp only; rw [packet2e1T]
  change (B6402ProfileSecant.vquotLbQ 1185750399 1 400 40 (5242874/1048575)-B6402EndpointBudget.slope packet2.plan*(5242874/1048575))*(53288246697+1)+
    (1904*(varsKerDExact 1048575 1179878379 39:ℚ)-2*((gMoment 1048575 1185750399 40:ℚ)-gMoment 1048575 1179878379 39))/_=_
  rw [quot0L,packet2Slope,cof0.1,src0.2,cof0.2]; decide +kernel
theorem packet2e1_value : target packet2.plan packet2.d 1904=packet2e1r := by
  unfold target; dsimp only
  rw [packet2e1T,packet2e1bound,packet2Slope,packet2e1c0,packet2e1c1,packet2e1c2,packet2e1c3]; decide +kernel
theorem packet2e1_proof : certifies 23 source packet2e1w packet2e1r true=true := (B6402LinearCertificate.fm_certifies_eq _ _ _ _ _).trans (by decide +kernel)
theorem funded2 : Funded 2 := by
  refine ⟨packet2,packet2e0w,packet2e1w,packet2_ok,?_,?_⟩
  · rw [show 5*(((2:ℕ):ℚ))=10 by norm_num]
    exact BinaryRowFive.checked_as _ _ packet2e0_value packet2e0_proof
  · rw [show (1902:ℚ)+(((2:ℕ):ℚ))=1904 by norm_num]
    exact BinaryRowFive.checked_as _ _ packet2e1_value packet2e1_proof
end ProximityPrize.SubmissionBinaryLower.B6407Density

end Merged_Binary6407DensityPacket

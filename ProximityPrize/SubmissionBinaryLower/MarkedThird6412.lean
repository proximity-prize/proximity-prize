import ProximityPrize.SubmissionBinaryLower.GradedShearAffineMoments6407
import ProximityPrize.SubmissionBinaryLower.BetaMarkedProfile6407
import ProximityPrize.SubmissionBinaryLower.BetaMarkedRows6407
import ProximityPrize.SubmissionBinaryLower.BetaMarkedCapture6407
import ProximityPrize.SubmissionBinaryLower.NativeDenominatorProtocol6407
import ProximityPrize.SubmissionBinaryLower.H16TotalEligibility6407
import ProximityPrize.SubmissionBinaryLower.B6410AffineMomentRanges

set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6412ThirdMarked.Long
open B6407GradedShear
open scoped BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 2500000

open B6407HomogeneousShear (cut)
open B6407TotalDegree (diagonalTop)
private theorem sourcePrefix3293 : affineMoments 1048575 3292 8318 3293 = ![5423571,11902930488,0,12481109384989356,30818979348884967303,0,0,0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem sourcePrefix8319 : affineMoments 1048575 3292 8318 8319 = ![21971676,107972955322,0,113217708441256474,652172099831792947729,0,0,0] := by
  apply extendPairReceipt 1048575 3292 8318 3293 2513 0 3292 0 3293 0 0 (by decide) _ _ sourcePrefix3293
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem sourcePrefix11611 : affineMoments 1048575 3292 8318 11611 = ![27390308,158993892226,5948755928,166716975463276696,1159333159464087921650,62154156543130767325,59274893288384,9793141479280] := by
  apply extendPairReceipt 1048575 3292 8318 8319 1646 1 3291 2 3291 2 (-2) (by decide) _ _ sourcePrefix8319
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem source_moments : affineMoments 1048575 3292 8318 11611 = ![27390308,158993892226,5948755928,166716975463276696,1159333159464087921650,62154156543130767325,59274893288384,9793141479280] := sourcePrefix11611

private theorem cofactorPrefix3292 : affineMoments 1048575 3291 8314 3292 = ![5420278,11892089932,0,12469742254401934,30781558754991174079,0,0,0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem cofactorPrefix8314 : affineMoments 1048575 3291 8314 8314 = ![21950191,107806911370,0,113043598947912793,650789947994901773851,0,0,0] := by
  apply extendPairReceipt 1048575 3291 8314 3292 2511 0 3291 0 3292 0 0 (by decide) _ _ cofactorPrefix3292
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix8315 : affineMoments 1048575 3291 8314 8315 = ![21953482,107834272744,0,113072289395241148,651028480373989717321,0,0,0] := by
  rw [show 8315=8314+1 by decide, momentsNext, cofactorPrefix8314]
  decide +kernel

private theorem cofactorPrefix11605 : affineMoments 1048575 3291 8314 11605 = ![27368822,158800743509,5943334005,166514444596395063,1157416015776686444086,62069457060303077455,59194117472945,9781238555375] := by
  apply extendPairReceipt 1048575 3291 8314 8315 1645 1 3291 2 3289 2 (-2) (by decide) _ _ cofactorPrefix8315
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix11606 : affineMoments 1048575 3291 8314 11606 = ![27368823,158800755114,5943337296,166514456765104647,1157416156994561166406,62069497107526318399,59194155665000,9781249386056] := by
  rw [show 11606=11605+1 by decide, momentsNext, cofactorPrefix11605]
  decide +kernel

theorem cofactor_moments : affineMoments 1048575 3291 8314 11606 = ![27368823,158800755114,5943337296,166514456765104647,1157416156994561166406,62069497107526318399,59194155665000,9781249386056] := cofactorPrefix11606

end ProximityPrize.SubmissionBinaryLower.B6412ThirdMarked.Long

namespace ProximityPrize.SubmissionBinaryLower.B6412ThirdMarked.Long

open P64Caps.Weighted B6407IntFarkas
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

abbrev base : ℕ := 2657
abbrev slopeCap : ℕ := 3292
abbrev regularDepth : ℕ := 1247
abbrev finiteDepth : ℕ := 0
abbrev ordinateCap : ℕ := 8318
abbrev priceDegree : ℕ := 21486
abbrev priceWeight : ℕ := 22688161873
abbrev priceGap : ℕ := 69036531
abbrev auxSeed (q : ℕ) := 1190000000*q
abbrev priceSeed (q : ℕ) := 1190131680*q
abbrev priceBudget (q : ℕ) := 4900000000000000000*q

def priceWitness (q : ℕ) : CapWitness :=
  if q=1 then ⟨true,398,9680229936,150,297,432674,4042684895,9680316484,0,0⟩ else ⟨true,398,9680229936,150,297,432674,4042684895,19360632968,0,0⟩

theorem priced_check (q : ℕ) (hq : q=1 ∨ q=2) :
    Binary6407NativeCaps.allowance base priceDegree priceWeight priceGap q (priceSeed q)
      (priceBudget q) (priceWitness q)=true := by
  rcases hq with rfl|rfl <;> decide +kernel

theorem height_budget (q H : ℕ) (height : H≤40*q) :
    auxSeed q+slopeCap*H≤priceSeed q := by
  simp only [auxSeed,slopeCap,priceSeed]
  omega

/-- Spatial weight of the capturing resultant after dividing the regular locator. -/
def sourceWeight (nReg nThree nFinite : ℕ) : ℕ :=
  2*(base*1481546+(regularDepth*nReg+253*nThree)+finiteDepth*nFinite)-1

theorem cleaned_weight {W WF nReg nThree nFinite : ℕ}
    (wf : WF≤5545500) (three : nThree≤22423) (finite : nFinite≤134541)
    (raw : W+2*regularDepth*nReg≤sourceWeight nReg nThree nFinite+slopeCap*(WF-1048574)) :
    W≤priceWeight := by
  have raw' := raw.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left slopeCap (Nat.sub_le_sub_right wf 1048574))
    (sourceWeight nReg nThree nFinite))
  have pos : 1≤2*(base*1481546+(regularDepth*nReg+253*nThree)+finiteDepth*nFinite) := by
    exact (by decide : 1≤2*(base*1481546)).trans
      (Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
  unfold sourceWeight at raw'
  zify [pos] at raw' three finite ⊢
  norm_num [base,regularDepth,finiteDepth,slopeCap,priceWeight] at raw' ⊢
  linarith only [raw',three,finite]

/-- The agreement term cancels with the interpolation root budget after
removing the regular locator. With `finiteDepth = 0`, finite-one misses add zero deficit. -/
theorem cleaned_deficit (W WF nReg nThree nFinite fits fitFinite : ℕ)
    (G lineSum charge : ℤ)
    (raw : W+2*regularDepth*nReg≤sourceWeight nReg nThree nFinite+slopeCap*(WF-1048574))
    (wf : 1048574≤WF) (finite : nFinite≤134541)
    (gap : G<20972) (rootGap : G=(WF:ℤ)-1048574-charge)
    (order : (2*base:ℤ)*fits+2*253*nThree+2*finiteDepth*fitFinite+slopeCap*charge≤lineSum) :
    (W:ℤ)-lineSum+2*base*(fits-1481546)≤priceGap := by
  have sp : 1≤2*(base*1481546+(regularDepth*nReg+253*nThree)+finiteDepth*nFinite) := by
    simp only [base,regularDepth,finiteDepth]
    omega
  unfold sourceWeight at raw
  zify [sp,wf] at raw
  simp only [base,regularDepth,finiteDepth,slopeCap,priceGap] at raw order ⊢
  omega

end ProximityPrize.SubmissionBinaryLower.B6412ThirdMarked.Long

namespace ProximityPrize.SubmissionBinaryLower.B6412ThirdMarked.Long
open B6407BetaMarked (finiteOnes finiteOnes_spec)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6402HardFactor B6407NativeLabelAssembly
open B6407MixedTotal (regular three)
open B6407LabelFibre (exceptional)
open B6407MixedGradedShear (resultantOrder)
open B6401FactorBound (G_val)
open B6407GateOrdinary (fit_counts_sum forced_a3)
open scoped Classical BigOperators
set_option autoImplicit false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

noncomputable def primary {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) (marks : Bool := true) :=
  base+(if i∈regular f then regularDepth else 0)+(if i∈three f then 253 else 0)+
    (if i∈finiteOnes f marks then finiteDepth else 0)

noncomputable def missed {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) (marks : Bool := true) :=
  (if i∈regular f then regularDepth else 0)+(if i∈finiteOnes f marks then finiteDepth else 0)

noncomputable def W {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (marks : Bool := true) : ℕ :=
  sourceWeight (regular f).card (three f).card (finiteOnes f marks).card

private theorem abstract_load {J : Type} [Fintype J] [DecidableEq J]
    (R F B A : Finset J) (all : B⊆A) (many : 1481546≤A.card) :
    sourceWeight R.card B.card F.card <
      ∑ i,if i∈A then 2*(2657+(if i∈R then 1247 else 0)+(if i∈B then 253 else 0)+(if i∈F then 0 else 0))
        else 2*((if i∈R then 1247 else 0)+(if i∈F then 0 else 0)) := by
  have h (i : J) :
      (if i∈A then 2*(2657+(if i∈R then 1247 else 0)+(if i∈B then 253 else 0)+(if i∈F then 0 else 0))
        else 2*((if i∈R then 1247 else 0)+(if i∈F then 0 else 0))) =
      ((if i∈A then 2*2657 else 0)+(if i∈R then 2*1247 else 0)+(if i∈B then 2*253 else 0)+
        (if i∈F then 2*0 else 0)) := by
    by_cases hi : i∈A
    · simp only [ite_eq_left hi]
      split_ifs <;> rfl
    · have nb : i∉B := fun h => hi (all h)
      simp only [ite_eq_right hi,ite_eq_right nb,zero_add,add_zero]
      split_ifs <;> rfl
  simp only [h,Finset.sum_add_distrib,←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
    Finset.sum_const,nsmul_eq_mul,Nat.cast_id,sourceWeight,base,regularDepth,finiteDepth]
  omega

theorem all_three_fits {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az) :
    three f⊆Az := by
  intro i hi
  rw [←d.fitSet]
  exact d.forcedFits i (d.orders ▸ (Finset.mem_filter.mp hi).2)

theorem fit_load {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az) (many : 1481546≤Az.card) :
    W f marks<∑ i,if i∈Az then 2*primary f i marks else 2*missed f i marks :=
  abstract_load (regular f) (finiteOnes f marks) (three f) Az (all_three_fits d)
    many

theorem order_at (k r t b l : ℕ) (hk : k≤3)
    (eq : resultantOrder (2657+r+t+b) k 3292≤l+2*r) :
    (2*2657:ℤ)+2*t+2*b+3292*(2*(k:ℤ)-1)≤l := by
  interval_cases k <;> simp [resultantOrder] at eq <;> omega

open B6407BetaMarked (charge_identity)

theorem order_sum {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} {f : Model u₀ u₁ q}
    {Az : Finset I} (forced : three f⊆Az) (cap : ∀ i,f.k i≤3)
    (L : I→ℕ) (low : ∀ i,resultantOrder (primary f i marks) (f.k i) slopeCap≤
      L i+(if i∈regular f then 2*regularDepth else 0)) :
    (2*base:ℤ)*Az.card+2*253*(three f).card+
      2*finiteDepth*(Az∩finiteOnes f marks).card+slopeCap*(∑ i∈Az,(2*(f.k i:ℤ)-1))≤
      ∑ i∈Az,(L i:ℤ) := by
  classical
  have site (i : I) :
      (2*base:ℤ)+(if i∈three f then (2*253:ℤ) else 0)+
        (if i∈finiteOnes f marks then (2*finiteDepth:ℤ) else 0)+slopeCap*(2*(f.k i:ℤ)-1)≤L i := by
    have h := order_at (f.k i) (if i∈regular f then regularDepth else 0)
      (if i∈three f then 253 else 0) (if i∈finiteOnes f marks then finiteDepth else 0) (L i) (cap i) (by simpa only [primary,base,slopeCap,mul_ite,mul_zero] using low i)
    push_cast at h
    norm_num [base,slopeCap,regularDepth,finiteDepth,mul_ite,mul_zero] at h ⊢
    exact h
  have h := Finset.sum_le_sum (s:=Az) (fun i _ => site i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib] at h
  rw [←Finset.sum_filter,←Finset.sum_filter] at h
  rw [Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr forced,Finset.sum_const,Finset.sum_const,Finset.sum_const,
    ←Finset.mul_sum] at h
  simpa only [nsmul_eq_mul,mul_comm] using h

end ProximityPrize.SubmissionBinaryLower.B6412ThirdMarked.Long

namespace ProximityPrize.SubmissionBinaryLower.B6412ThirdMarked.Long
open B6407BetaMarked (finiteOnes finiteOnes_spec)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6402PrimarySystem B6402SeedCoordinates B6402QuotientSpace B6402MixedDegree
open B6402ExceptionalSystem B6402ExceptionalSupport
open B6407GradedShear B6407HomogeneousShear B6407ScaledShearPullback
open B6407MixedGradedShear
open B6407MixedTotal (regular three)
open B6407LabelFibre (exceptional)
open B6407HybridP64 (linePow)
open P64LineOrder P64Caps.Weighted
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 5500
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

/-- Exact native dimension test at the true stabilized denominator (`finiteDepth = 0`). -/
def SurplusAt {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (d : K[X][X])
    (s J T H : ℕ) (marks : Bool := true) : Prop :=
  (∑ i,Fintype.card (Seeds (primary f i marks) s q T))+
    (regular f).card*Fintype.card (B6402RegularSystem.Tests 3904 s 1247 J (T+s*H))+
    Fintype.card (ExceptionalRows (Fin (finiteOnes f marks).card) s (J+s) T H (fun _ => 0))+
    Fintype.card (GradedSlots wY (W f marks-f.WF) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (seedDegree d)) <
  Fintype.card (GradedSlots wY (W f marks) s q T J d.natDegree (seedDegree d))+
    (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H)))+
    Fintype.card (ExceptionalColumns (Fin (finiteOnes f marks).card) s (J+s) T H (fun _ => 0) (fun _ => 4))

def NativeSurplus {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (d : K[X][X]) (marks : Bool := true) : Prop :=
  SurplusAt f d slopeCap ordinateCap (auxSeed q) (mixed q f.F) marks

private theorem enum {J : Type} [DecidableEq J] (S : Finset J) :
    ∃ reg : Fin S.card→J, (∀ r,reg r∈S) ∧ ∀ i∈S,∃ r,reg r=i := by
  let e : Fin S.card≃↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  refine ⟨fun r => (e r).val,fun r => (e r).property,?_⟩
  intro i hi
  exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩

private theorem regular_site {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} (f : Model u₀ u₁ q)
    (i : I) (hit : i∈regular f) : f.k i=2 ∧
      evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0 ∧ primary f i marks=3904 ∧ missed f i marks=1247 := by
  have h := (Finset.mem_filter.mp hit).2
  have hn : i∉three f := fun m => (by decide : (2:ℕ)≠3)
    (h.1.symm.trans (Finset.mem_filter.mp m).2)
  have hf : i∉finiteOnes f marks := fun m => (by decide : (2:ℕ)≠1)
    (h.1.symm.trans (finiteOnes_spec m).1)
  exact ⟨h.1,h.2,by simp [primary,base,regularDepth,hit,hn,hf],by simp [missed,hit,hf]⟩

private theorem finite_site {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} (f : Model u₀ u₁ q)
    (i : I) (hit : i∈finiteOnes f marks) : f.k i=1 ∧ exceptional f i ∧ missed f i marks=0 := by
  have h := finiteOnes_spec hit
  have hr : i∉regular f := fun m => (by decide : (1:ℕ)≠2)
    (h.1.symm.trans (Finset.mem_filter.mp m).2.1)
  exact ⟨h.1,h.2,by simp [missed,hit,hr]⟩

private theorem tests_const {R : Type} [Fintype R] (m : R→ℕ) (s J T : ℕ)
    (h : ∀ i,m i=3904) :
    (∑ i,Fintype.card (B6402RegularSystem.Tests (m i) s 1247 J T)) =
      Fintype.card R*Fintype.card (B6402RegularSystem.Tests 3904 s 1247 J T) := by
  simp only [h,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Finset.card_univ]

private theorem finite_tail {u₀ u₁ : I→K} {q H : ℕ} {marks : Bool} (f : Model u₀ u₁ q)
    (height : mixed q f.F≤H) (i : I) (hi : i∈finiteOnes f marks) :
    ∃ L : Fibre K,L≠0 ∧ Bounds L 0 4 H ∧
      (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=(X:Fibre K)^1*L := by
  obtain ⟨k,ex,_⟩ := finite_site f i hi
  obtain ⟨L,n,b,e⟩ := exceptional_fibre f height i ex
  rw [k] at b e
  exact ⟨L,n,b,e⟩

theorem model_capture {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} (f : Model u₀ u₁ q)
    (d : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) d)
    (s J T H : ℕ) (hs : 1≤s) (hH : H≤T) (room : 4≤J+s)
    (height : mixed q f.F≤H) (wf : wY-1≤f.WF) (surplus : SurplusAt f d s J T H marks) :
    ∃ (Q : BiPoly (Polynomial K)) (E : Finset K),Q≠0 ∧ Q.natDegree≤J+4*s ∧
      E.card≤(regular f).card*H ∧ (∀ j a,((Q.coeff j).coeff a).natDegree≤T+s*H) ∧
      weightedSupportDegree Q wY+2*regularDepth*(regular f).card≤W f marks+s*(f.WF-(wY-1)) ∧
      (∀ i,resultantOrder (primary f i marks) (f.k i) s≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+
        (if i∈regular f then 2*regularDepth else 0)) ∧
      ∀ z∉E,∀ (P : K[X]) (fits : Finset I),P.natDegree≤wY → evalContact (evalZContact f.F z) P=0 →
        (∀ i,i∈fits ↔ P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) →
        W f marks<(∑ i,if i∈fits then 2*primary f i marks else 2*missed f i marks) →
        BCHKSSubstitutionVanish.triEval Q z P=0 := by
  classical
  obtain ⟨r,rmem,ronto⟩ := enum (regular f)
  obtain ⟨e,emem,eonto⟩ := enum (finiteOnes f marks)
  choose L Ln Lb Lf using fun i => finite_tail f height (e i) (emem i)
  have budget :
      (∑ i,Fintype.card (Seeds (primary f i marks) s q T))+
        (∑ j,Fintype.card (B6402RegularSystem.Tests (primary f (r j) marks) s 1247 J (T+s*H)))+
        Fintype.card (ExceptionalRows (Fin (finiteOnes f marks).card) s (J+s) T H (fun _ => 0))+
        Fintype.card (GradedSlots wY (W f marks-wdeg wY f.F) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (seedDegree d)) <
      Fintype.card (GradedSlots wY (W f marks) s q T J d.natDegree (seedDegree d))+
        (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H)))+
        Fintype.card (ExceptionalColumns (Fin (finiteOnes f marks).card) s (J+s) T H (fun _ => 0) (fun _ => 4)) := by
    rw [tests_const _ s J _ (fun i => (regular_site (marks:=marks) f _ (rmem i)).2.2.1),Fintype.card_fin,f.fw]
    exact surplus
  have cover (i : I) (hi : i∈regular f) : ∃ j, r j=i ∧ (1247:ℕ)=regularDepth := by
    obtain ⟨j,hj⟩ := ronto i hi
    exact ⟨j,hj,rfl⟩
  have mark (i : I) (non : missed f i marks≠0) :
      (∃ j,r j=i ∧ 1247=missed f i marks) ∨ (∃ j,e j=i ∧ 0=missed f i marks) := by
    by_cases hr : i∈regular f
    · obtain ⟨j,hj⟩ := ronto i hr
      exact Or.inl ⟨j,hj,(regular_site (marks:=marks) f i hr).2.2.2.symm⟩
    by_cases hf : i∈finiteOnes f marks
    · obtain ⟨j,hj⟩ := eonto i hf
      exact Or.inr ⟨j,hj,(finite_site f i hf).2.2.symm⟩
    · simp [missed,hr,hf] at non
  have cd := (factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
  obtain ⟨Q,E,qn,qd,loss,seed,wt,ord,van⟩ := interpolate_cleared
    (J:=J) (JB:=J+s) (by decide : 1<wY) hs hH (Or.inr le_rfl)
    BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) regularDepth f.k (fun i => primary f i marks) (fun i => missed f i marks)
    (fun _ => 1247) (fun _ => 0) (fun _ => 1) cover mark f.fc f.F f.eq height f.irreducible f.slope f.invariant
    f.fw.le wf f.quartic f.ord f.degree f.lifted f.exactOrd (B6407HybridP64.linePow_natDegree_le u₀ u₁ q)
    d red.1 red.2.1 cd (fun i => (regular_site (marks:=marks) f _ (rmem i)).1) (fun i => (regular_site (marks:=marks) f _ (rmem i)).2.1)
    L (fun _ => 4) (fun _ => room) Ln (fun _ => by decide) Lb Lf budget
  rw [Fintype.card_fin] at loss
  exact ⟨Q,E,qn,qd,loss,seed,wt,ord,van⟩

end ProximityPrize.SubmissionBinaryLower.B6412ThirdMarked.Long

namespace ProximityPrize.SubmissionBinaryLower.B6412ThirdMarked.Long

open B6407BetaMarked (finiteOnes finiteOnes_spec)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6402HardFactor B6402PrimarySystem B6402MixedDegree
open B6407MixedTotal (regular)
open B6407MixedGradedShear B6407GradedShear
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

noncomputable def marginAtWith {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (tau h J T : ℕ) (marks : Bool := true) : ℤ :=
  let s := slopeCap
  let H := mixed q f.F
  let lhs :=
    (∑ i,Fintype.card (Seeds (primary f i marks) s q T))+
    (regular f).card*Fintype.card (B6402RegularSystem.Tests 3904 s 1247 J (T+s*H))+
    Fintype.card (ExceptionalRows (Fin (finiteOnes f marks).card) s (J+s) T H (fun _ => 0))+
    gradedCount wY (W f marks-f.WF) (s-1) q (T-H) (J-4) tau h
  let rhs := gradedCount wY (W f marks) s q T J tau h+
    (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H)))+
    Fintype.card (ExceptionalColumns (Fin (finiteOnes f marks).card) s (J+s) T H (fun _ => 0) (fun _ => 4))
  (rhs:ℤ)-lhs

theorem surplus_at_iff_positive {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} (f : Model u₀ u₁ q) (d : K[X][X]) (J T : ℕ) :
    SurplusAt f d slopeCap J T (mixed q f.F) marks ↔
      0<marginAtWith f d.natDegree (seedDegree d) J T marks := by
  unfold SurplusAt marginAtWith
  simp only [sub_pos,Int.ofNat_lt,gradedCount_card _ _ _ _ _ _ _ _ (by decide : 1<wY)]

theorem surplus_iff_positive {u₀ u₁ : I→K} {q : ℕ} {marks : Bool}
    (f : Model u₀ u₁ q) (d : K[X][X]) :
    NativeSurplus f d marks ↔
      0<marginAtWith f d.natDegree (seedDegree d) ordinateCap (auxSeed q) marks :=
  surplus_at_iff_positive f d ordinateCap (auxSeed q)

end ProximityPrize.SubmissionBinaryLower.B6412ThirdMarked.Long

namespace ProximityPrize.SubmissionBinaryLower.B6412ThirdMarked.Long

open B6407BetaMarked (finiteOnes finiteOnes_spec)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6402PrimarySystem B6402HardFactor B6402MixedDegree
open B6402LocalMoments B6402FilteredJets B6402ExceptionalSystem
open B6407MixedGradedShear
open B6407MixedTotal (regular three)
open B6407LabelFibre (exceptional)
open B6407GateOrdinary (count)
open B6407TotalDegree (seeds_exact feeRows)
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 2600000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

def primaryCost (q T H m k : ℕ) : ℤ :=
  (rankKerD m 3292 : ℤ)*(T+1)-q*localMoment m 3292-
    ((rankKerD (m-k) 3291:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 3291)

def groupedPrimary (q T H n₀ n₁ n₃ nReg nFin : ℕ) : ℤ :=
  let c := primaryCost q T H 2657 2
  let a := primaryCost q T H 2657 1
  2097152*c+(n₀:ℤ)*(primaryCost q T H 2657 0-c)+n₁*(a-c)+
    n₃*(primaryCost q T H 2910 3-c)+nReg*(primaryCost q T H 3904 2-c)+
    nFin*(primaryCost q T H 2657 1-a)

theorem primary_grouped {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} (f : Model u₀ u₁ q) (T H : ℕ)
    (cap : ∀ i,f.k i≤3) :
    (∑ i,primaryCost q T H (primary f i marks) (f.k i)) =
      groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
        (regular f).card (finiteOnes f marks).card := by
  classical
  let c := primaryCost q T H 2657 2
  let a := primaryCost q T H 2657 1
  have term (i : I) :
      primaryCost q T H (primary f i marks) (f.k i) =
      c+(if f.k i=0 then primaryCost q T H 2657 0-c else 0)+
        (if f.k i=1 then a-c else 0)+(if f.k i=3 then primaryCost q T H 2910 3-c else 0)+
        (if i∈regular f then primaryCost q T H 3904 2-c else 0)+
        (if i∈finiteOnes f marks then primaryCost q T H 2657 1-a else 0) := by
    have hi := cap i
    interval_cases k : f.k i <;>
      simp [primary,regular,three,finiteOnes,k,c,a,base,regularDepth,finiteDepth] <;>
      split_ifs <;> simp_all [Finset.mem_filter,c,a]
  simp only [term,Finset.sum_add_distrib,←Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
    BinaryLargeGap.index_card,count,groupedPrimary]
  rfl

private theorem seed_delta (q T H m k : ℕ) (height : H≤T)
    (p : q*(3292+2*m)≤T+1) (c : q*(3291+2*(m-k))≤T-H+1) :
    (Fintype.card (Seeds m 3292 q T):ℤ)-Fintype.card (Seeds (m-k) 3291 q (T-H))=
      primaryCost q T H m k := by
  have a := seeds_exact m 3292 q T p
  have b := seeds_exact (m-k) 3291 q (T-H) c
  unfold primaryCost
  zify [height] at a b
  omega

theorem primary_rows_exact_at {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (T H : ℕ) (wide : 33500*q≤T)
    (height : H≤40*q) (cap : ∀ i,f.k i≤3) :
    ((∑ i,Fintype.card (Seeds (primary f i marks) 3292 q T):ℕ):ℤ)-
      ((∑ i,Fintype.card (Seeds (primary f i marks-f.k i) 3291 q (T-H)):ℕ):ℤ)=
      groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
        (regular f).card (finiteOnes f marks).card := by
  have room (m k : ℕ) (hm : m≤12000) :
      H≤T ∧ q*(3292+2*m)≤T+1 ∧ q*(3291+2*(m-k))≤T-H+1 := by
    have sub := Nat.sub_le m k
    rcases hq with rfl|rfl <;> omega
  have eq (i : I) : (Fintype.card (Seeds (primary f i marks) 3292 q T):ℤ)-
      Fintype.card (Seeds (primary f i marks-f.k i) 3291 q (T-H))=primaryCost q T H (primary f i marks) (f.k i) := by
    have upper : primary f i marks≤12000 := by unfold primary; split_ifs <;> decide
    obtain ⟨h,p,c⟩ := room (primary f i marks) (f.k i) upper
    exact seed_delta q T H _ _ h p c
  rw [←primary_grouped (marks:=marks) f T H cap]
  simp only [Nat.cast_sum,←Finset.sum_sub_distrib,eq]

theorem primary_rows_exact {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (H : ℕ) (height : H≤40*q) (cap : ∀ i,f.k i≤3) :
    let T := auxSeed q
    ((∑ i,Fintype.card (Seeds (primary f i marks) 3292 q T):ℕ):ℤ)-
      ((∑ i,Fintype.card (Seeds (primary f i marks-f.k i) 3291 q (T-H)):ℕ):ℤ)=
      groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
        (regular f).card (finiteOnes f marks).card :=
  primary_rows_exact_at hq f (auxSeed q) H (Nat.mul_le_mul_right q (by decide)) height cap

theorem tail_debt (n T H : ℕ) (_ht : H≤T) :
    (Fintype.card (ExceptionalRows (Fin n) 3292 11610 T H (fun _ => 0)):ℤ)-
      Fintype.card (ExceptionalColumns (Fin n) 3292 11610 T H (fun _ => 0) (fun _ => 4))≤
      n*(0*((T:ℤ)+1)+0*H) := by
  simp [ExceptionalRows,ExceptionalColumns,Fintype.card_sigma]

end ProximityPrize.SubmissionBinaryLower.B6412ThirdMarked.Long

namespace ProximityPrize.SubmissionBinaryLower.B6412ThirdMarked.Long

open B6407GradedShear B6401ContactKerD B6402LocalMoments
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 2800000

def affineWeight (n₀ n₁ n₃ E f : ℤ) : ℤ := 13103232531-2494*(n₀+n₁+E)-1988*n₃+0*f

def sourcePart (q h : ℕ) (W tau : ℤ) : ℤ :=
  let T : ℤ := 1190000000*q
  (W+1)*((T+1)*27390308-q*158993892226-h*5948755928)-
    (T+1)*166716975463276696+q*1159333159464087921650+h*62154156543130767325-
    tau*((T+1)*5948755928-q*59274893288384-h*9793141479280)

def cofactorPart (q H h : ℕ) (W WF tau : ℤ) : ℤ :=
  let T : ℤ := 1190000000*q
  (W-WF+2)*((T-H+1)*27368823-q*158800755114-h*5943337296)-
    (T-H+1)*166514456765104647+q*1157416156994561166406+h*62069497107526318399-
    tau*((T-H+1)*5943337296-q*59194155665000-h*9781249386056)

def affineDebt (q H : ℕ) (n₀ n₁ n₃ nReg f : ℤ) : ℤ :=
  let T : ℕ := 1190000000*q
  let c := primaryCost q T H 2657 2
  let a := primaryCost q T H 2657 1
  2097152*c+n₀*(primaryCost q T H 2657 0-c)+n₁*(a-c)+
    n₃*(primaryCost q T H 2910 3-c)+nReg*(primaryCost q T H 3904 2-c)+
    f*(primaryCost q T H 2657 1-a)+
    nReg*6296103*((T:ℤ)+3292*H+1)+f*(0*((T:ℤ)+1)+0*H)

def rawMargin (q H h : ℕ) (t n₀ n₁ n₃ E f tau : ℤ) : ℤ :=
  let W := affineWeight n₀ n₁ n₃ E f
  sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau-
    2*affineDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) f

/-- Both spatial rooms and the three height-triangle vertex budgets. -/
def AffinePass (q : ℕ) (t n₀ n₁ n₃ E f tau : ℤ) : Prop :=
  (1048575*(8318+3292)+3292*tau≤affineWeight n₀ n₁ n₃ E f) ∧
  (1048575*(8318+3292-5)+3291*tau≤affineWeight n₀ n₁ n₃ E f-(t+5242874)) ∧
  0<rawMargin q (5*q) 0 t n₀ n₁ n₃ E f tau ∧
  0<rawMargin q (40*q) 0 t n₀ n₁ n₃ E f tau ∧
  0<rawMargin q (40*q) (35*q) t n₀ n₁ n₃ E f tau

theorem raw_margin_positive (q H h : ℕ) (hq : q=1 ∨ q=2)
    (lo : 5*q≤H) (hi : H≤40*q) (seed : h+5*q≤H)
    (t n₀ n₁ n₃ E f tau : ℤ) (positive : AffinePass q t n₀ n₁ n₃ E f tau) :
    0<rawMargin q H h t n₀ n₁ n₃ E f tau := by
  obtain ⟨_,_,p₀,p₁,p₂⟩ := positive
  have eq : 35*(q:ℤ)*rawMargin q H h t n₀ n₁ n₃ E f tau =
      (40*(q:ℤ)-H)*rawMargin q (5*q) 0 t n₀ n₁ n₃ E f tau+
      ((H:ℤ)-5*q-h)*rawMargin q (40*q) 0 t n₀ n₁ n₃ E f tau+
      h*rawMargin q (40*q) (35*q) t n₀ n₁ n₃ E f tau := by
    unfold rawMargin sourcePart cofactorPart affineDebt primaryCost
    push_cast
    ring
  have qp : 0<q := by omega
  have a : 0≤40*(q:ℤ)-H := by omega
  have b : 0≤(H:ℤ)-5*q-h := by omega
  have c : 0≤(h:ℤ) := by omega
  by_contra! bad
  have left := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0≤35*(q:ℤ)) bad
  rcases (show 0<40*(q:ℤ)-H ∨ 0<(H:ℤ)-5*q-h ∨ 0<(h:ℤ) by omega) with e|e|e
  · have ap := mul_pos e p₀
    have bp := mul_nonneg b p₁.le
    have cp := mul_nonneg c p₂.le
    omega
  · have ap := mul_nonneg a p₀.le
    have bp := mul_pos e p₁
    have cp := mul_nonneg c p₂.le
    omega
  · have ap := mul_nonneg a p₀.le
    have bp := mul_nonneg b p₁.le
    have cp := mul_pos e p₂
    omega

end ProximityPrize.SubmissionBinaryLower.B6412ThirdMarked.Long

namespace ProximityPrize.SubmissionBinaryLower.B6412ThirdMarked.Long

open B6407BetaMarked (finiteOnes)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6402HardFactor B6402MixedDegree B6407GradedShear
open B6407MixedTotal (regular three)
open B6407GateOrdinary (count)
open B6407H16Total (exceptionalCount)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 2800000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

def AffinePassFor {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (tau : ℕ) (marks : Bool := true) : Prop :=
  AffinePass q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3)
    (exceptionalCount f) (finiteOnes f marks).card tau

private theorem weight_affine (r n₀ n₁ n₃ E f : ℕ) (part : n₀+n₁+n₃+r+E=2097152) :
    (sourceWeight r n₃ f:ℤ)=affineWeight n₀ n₁ n₃ E f := by
  have nz : 1≤2*(base*1481546+(regularDepth*r+253*n₃)+finiteDepth*f) :=
    (by decide : 1≤2*(base*1481546)).trans
      (Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
  unfold sourceWeight affineWeight
  push_cast [Nat.cast_sub nz]
  norm_num [base,regularDepth,finiteDepth]
  omega

private theorem widths_from_affine (q W WF tau : ℕ) (n₀ n₁ n₃ E f : ℤ)
    (w : (W:ℤ)=affineWeight n₀ n₁ n₃ E f)
    (pass : AffinePass q ((WF:ℤ)-5242874) n₀ n₁ n₃ E f tau) :
    1048575*11610+3292*tau≤W ∧ 1048575*11605+3291*tau≤W-WF := by
  obtain ⟨roomS,roomC,_⟩ := pass
  rw [← w] at roomS roomC
  omega

private theorem seed_room (q H h : ℕ) (hq : q=1 ∨ q=2) (height : H≤40*q) (bound : h+5*q≤H) :
    q*11610+h*3292≤auxSeed q+1 ∧
    q*11605+h*3291≤auxSeed q-H+1 ∧ H≤auxSeed q := by
  rcases hq with rfl|rfl <;> simp only [auxSeed] <;> omega

private theorem source_linear (q h W tau : ℕ) :
    rectangleDimension 1048575 W 3292 q (auxSeed q) 8318 tau h 1=sourcePart q h W tau := by
  rw [rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
  rw [source_moments]
  norm_num [sourcePart,auxSeed]

private theorem cofactor_linear (q H h W WF tau : ℕ) (hWF : WF≤W) (hH : H≤auxSeed q) :
    rectangleDimension 1048575 (W-WF) 3291 q (auxSeed q-H) 8314 tau h 2=
      cofactorPart q H h W WF tau := by
  rw [rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
  rw [cofactor_moments]
  norm_num [cofactorPart,auxSeed,Nat.cast_sub hWF,Nat.cast_sub hH]

private theorem profile_partition {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    (cap : ∀ i,f.k i≤3) :
    count f.k 0+count f.k 1+count f.k 3+(regular f).card+exceptionalCount f=2097152 := by
  classical
  have regs : (regular f).card≤count f.k 2 := by
    unfold regular count
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hu,hok⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hu,hok.1⟩
  have part := B6407GateOrdinary.sum_by_k (Finset.univ : Finset I) f.k cap (fun _ => 1)
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryLargeGap.index_card,mul_one] at part
  change 2097152=count f.k 0+count f.k 1+count f.k 2+count f.k 3 at part
  unfold exceptionalCount
  omega

private theorem total_linear (W WF : ℤ) (q H h : ℕ)
    (t n₀ n₁ n₃ nReg E f tau : ℤ) (part : n₀+n₁+n₃+nReg+E=2097152)
    (ww : W=affineWeight n₀ n₁ n₃ E f) (tw : WF=t+5242874) :
    sourcePart q h W tau-cofactorPart q H h W WF tau-2*affineDebt q H n₀ n₁ n₃ nReg f=
      rawMargin q H h t n₀ n₁ n₃ E f tau := by
  unfold rawMargin
  have rr : nReg=2097152-n₀-n₁-n₃-E := by omega
  rw [ww,tw,rr]

theorem surplus_of_affine {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} (hq : q=1 ∨ q=2) (f : Model u₀ u₁ q)
    (wfLo : 5242874≤f.WF) (height : mixed q f.F≤40*q)
    (cap : ∀ i,f.k i≤3)
    (d : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) d)
    (pass : AffinePassFor f d.natDegree marks) : NativeSurplus f d marks := by
  classical
  let H := mixed q f.F
  let h := seedDegree d
  let T := auxSeed q
  let tau := d.natDegree
  let t : ℤ := (f.WF:ℤ)-5242874
  let n₀ := count f.k 0
  let n₁ := count f.k 1
  let n₃ := count f.k 3
  let nR := (regular f).card
  let nF := (finiteOnes f marks).card
  let nE := exceptionalCount f
  let wt := W f marks
  have part : n₀+n₁+n₃+nR+nE=2097152 := profile_partition cap
  have intPart : (n₀:ℤ)+n₁+n₃+nR+nE=2097152 := by exact_mod_cast part
  have weight : (wt:ℤ)=affineWeight n₀ n₁ n₃ nE nF :=
    weight_affine nR n₀ n₁ n₃ nE nF part
  obtain ⟨sr,cr⟩ := widths_from_affine q wt f.WF tau n₀ n₁ n₃ nE nF weight pass
  have hW : f.WF≤wt := by omega
  have seed := (factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
  have Hhi : H≤40*q := height
  obtain ⟨sT,cT,hT⟩ := seed_room q H h hq Hhi seed
  have src := (rectangle_bounds 1048575 wt 3292 q T 8318 tau h (by decide) (by simpa only [Nat.mul_comm tau] using sr) sT).1
  have cof := (rectangle_bounds 1048575 (wt-f.WF) 3291 q (T-H) 8314 tau h (by decide) (by simpa only [Nat.mul_comm tau] using cr) cT).2
  rw [source_linear] at src
  rw [cofactor_linear _ _ _ _ _ _ hW hT] at cof
  have p := primary_rows_exact (marks:=marks) hq f H Hhi cap
  have ex := tail_debt nF T H hT
  have rr : (Fintype.card (B6402RegularSystem.Tests 3904 3292 1247 8318 (T+3292*H)):ℤ)
      =6296103*((T:ℤ)+3292*H+1) := by
    rw [B6402RegularSystem.card_tests 3904 3292 1247 8318 _ (by decide) (by decide)]
    norm_num [B6402InterpolationPrice.regularCost, Nat.cast_mul, Nat.cast_add]
  have zt : 0≤t := by
    have wl := wfLo
    dsimp [t]
    omega
  have positive := raw_margin_positive q H h hq (by omega) Hhi seed t n₀ n₁ n₃ nE nF tau
    pass
  rw [←total_linear (wt:ℤ) f.WF q H h t n₀ n₁ n₃ nR nE nF tau intPart weight
    (by dsimp [t]; ring)] at positive
  apply (surplus_iff_positive f d).mpr
  unfold marginAtWith
  simp only [slopeCap,ordinateCap,show wY=1048575 from rfl,
    show 3292-1=3291 by decide,show 8318-4=8314 by decide,
    show 8318+3292=11610 by decide,Nat.cast_add,Nat.cast_mul]
  unfold affineDebt at positive
  unfold groupedPrimary at p
  dsimp only [T,H,h,tau,n₀,n₁,n₃,nR,nF,nE,wt,auxSeed] at src cof p ex rr positive ⊢
  rw [rr]
  linarith only [src,cof,p,ex,positive]

end ProximityPrize.SubmissionBinaryLower.B6412ThirdMarked.Long

namespace ProximityPrize.SubmissionBinaryLower.B6412ThirdMarked.Long
open B6401ContactKerD B6402LocalMoments
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500

private theorem localBaseM2 :
    rankKerD 2655 3291=14726258400 ∧ localMoment 2655 3291=45845727123960 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localBaseM1 :
    rankKerD 2656 3291=14738527792 ∧ localMoment 2656 3291=45892689874536 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localBaseC :
    rankKerD 2657 3291=14750803132 ∧ localMoment 2657 3291=45939686109378 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localBaseS :
    rankKerD 2657 3292=14754334285 ∧ localMoment 2657 3292=45957563159966 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localRegM2 :
    rankKerD 3902 3291=34931467607 ∧ localMoment 3902 3291=135271826445993 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localRegS :
    rankKerD 3904 3292=34979837254 ∧ localMoment 3904 3292=135518021625047 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localThirdS :
    rankKerD 2910 3292=18054545980 ∧ localMoment 2910 3292=58968036205910 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localThirdC :
    rankKerD 2907 3291=18008892132 ∧ localMoment 2907 3291=58778160276753 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

/-- Coefficients of the exact finite LP margin at each of the height vertices. -/
def encodedCorner (q : ℕ) (corner : Fin 3) (t n₀ n₁ n₃ E f tau : ℤ) : ℤ :=
  if q=1 then
    ![
      -8079838081166771852606+32568740459769594*t+57935961641518700*n₀+28720746532191104*n₁-29378791699244624*n₃-480312404152608*E+0*f-6448121064481728*tau,
      -8081290072591332624876+32568739501860789*t+57936436137447600*n₀+28721221887393804*n₁-29378060567690394*n₃-479836190092468*E+0*f-6448329081287088*tau,
      -8081902653866091879586+32568531485055429*t+57936909129834880*n₀+28721694879781084*n₁-29377683539275834*n₃-479363197705188*E+0*f-6447912858024248*tau] corner
  else
    ![
      -16159676155544285743662+65137480892170365*t+115871923234351796*n₀+57441493040247284*n₁-58757583373800872*n₃-960624807901356*E+0*f-12896242123544824*tau,
      -16162580138393407288202+65137478976352755*t+115872872226209596*n₀+57442443750652684*n₁-58756121110692412*n₃-959672379781076*E+0*f-12896658157155544*tau,
      -16163805300942925797622+65137062942742035*t+115873818210984156*n₀+57443389735427244*n₁-58755367053863292*n₃-958726395006516*E+0*f-12895825710629864*tau] corner

def cornerScale (q : ℕ) (corner : Fin 3) : ℤ :=
  if q=1 then ![1,1,1] corner else ![1,1,1] corner

attribute [local irreducible] rankKerD localMoment in
theorem raw_margin_eq_corner (q : ℕ) (hq : q=1 ∨ q=2) (corner : Fin 3) (t n₀ n₁ n₃ E f tau : ℤ) :
    rawMargin q (![5*q,40*q,40*q] corner) (![0,0,35*q] corner) t n₀ n₁ n₃ E f tau=
      cornerScale q corner*encodedCorner q corner t n₀ n₁ n₃ E f tau := by
  rcases hq with rfl|rfl <;> fin_cases corner <;>
    norm_num [rawMargin,sourcePart,cofactorPart,affineWeight,affineDebt,primaryCost,
      cornerScale,encodedCorner,localBaseM2.1, localBaseM2.2, localBaseM1.1, localBaseM1.2, localBaseC.1, localBaseC.2, localBaseS.1, localBaseS.2, localRegM2.1, localRegM2.2, localRegS.1, localRegS.2, localThirdS.1, localThirdS.2, localThirdC.1, localThirdC.2] <;> ring

theorem corner_scale_pos (q : ℕ) (hq : q=1 ∨ q=2) (corner : Fin 3) :
    0<cornerScale q corner := by
  rcases hq with rfl|rfl <;> fin_cases corner <;> decide +kernel

/-- Integer failure conditions in the same order as the two room
and three margin tests. -/
theorem affine_failure (q : ℕ) (hq : q=1 ∨ q=2) (t n₀ n₁ n₃ E f tau : ℤ) :
    ¬AffinePass q t n₀ n₁ n₃ E f tau ↔
      affineWeight n₀ n₁ n₃ E f < 12173955750+3292*tau ∨
      affineWeight n₀ n₁ n₃ E f-(t+5242874) < 12168712875+3291*tau ∨
      encodedCorner q 0 t n₀ n₁ n₃ E f tau≤0 ∨
      encodedCorner q 1 t n₀ n₁ n₃ E f tau≤0 ∨
      encodedCorner q 2 t n₀ n₁ n₃ E f tau≤0 := by
  have zero := raw_margin_eq_corner q hq 0 t n₀ n₁ n₃ E f tau
  have one := raw_margin_eq_corner q hq 1 t n₀ n₁ n₃ E f tau
  have two := raw_margin_eq_corner q hq 2 t n₀ n₁ n₃ E f tau
  change rawMargin q (5*q) 0 t n₀ n₁ n₃ E f tau=_ at zero
  change rawMargin q (40*q) 0 t n₀ n₁ n₃ E f tau=_ at one
  change rawMargin q (40*q) (35*q) t n₀ n₁ n₃ E f tau=_ at two
  have hmul : ∀ {a b : ℤ}, 0 < a → (a * b ≤ 0 ↔ b ≤ 0) := fun ha =>
    ⟨fun h => le_of_not_gt fun hb => not_lt_of_ge h (mul_pos ha hb), fun hb => mul_nonpos_of_nonneg_of_nonpos ha.le hb⟩
  simp only [AffinePass,not_and_or,not_le,not_lt,zero,one,two,
    hmul (corner_scale_pos q hq 0),
    hmul (corner_scale_pos q hq 1),
    hmul (corner_scale_pos q hq 2),
    show (1048575:ℤ)*(8318+3292)=12173955750 by decide,
    show (1048575:ℤ)*(8318+3292-5)=12168712875 by decide]

/-- All 6 `(q, corner)` margin failures imply the single conservative integer failure row. -/
theorem conservative_of_encodedCorner (q : ℕ) (hq : q=1 ∨ q=2) (corner : Fin 3)
    {t n₀ n₁ n₃ E f tau : ℤ}
    (hn0 : 0≤n₀) (hn1 : 0≤n₁) (hn3 : 0≤n₃) (hE : 0≤E) (htau : 0≤tau)
    (hfail : encodedCorner q corner t n₀ n₁ n₃ E f tau≤0) :
    -248150662168350+1000000000*t+1778882475*n₀+881850084*n₁-902054894*n₃-14747651*E+0*f-197991362*tau≤0 := by
  have step : ∀ {c : ℤ}, 0 < c →
      c * (-248150662168350+1000000000*t+1778882475*n₀+881850084*n₁-902054894*n₃-14747651*E+0*f-197991362*tau) ≤ 0 →
      -248150662168350+1000000000*t+1778882475*n₀+881850084*n₁-902054894*n₃-14747651*E+0*f-197991362*tau ≤ 0 := fun hc h =>
    le_of_not_gt fun hpos => not_lt_of_ge h (mul_pos hc hpos)
  rcases hq with rfl|rfl <;> fin_cases corner <;>
    (norm_num [encodedCorner] at hfail; first
      | exact step (c := 32568740459769594) (by decide) (by linarith only [hfail, hn0, hn1, hn3, hE, htau])
      | exact step (c := 32568739501860789) (by decide) (by linarith only [hfail, hn0, hn1, hn3, hE, htau])
      | exact step (c := 32568531485055429) (by decide) (by linarith only [hfail, hn0, hn1, hn3, hE, htau])
      | exact step (c := 65137480892170365) (by decide) (by linarith only [hfail, hn0, hn1, hn3, hE, htau])
      | exact step (c := 65137478976352755) (by decide) (by linarith only [hfail, hn0, hn1, hn3, hE, htau])
      | exact step (c := 65137062942742035) (by decide) (by linarith only [hfail, hn0, hn1, hn3, hE, htau]))

/-- In the J0 / PM0..PM3 polytope, both spatial rooms hold automatically, so any
`¬AffinePass` directly yields the single conservative integer failure row. -/
theorem conservative_of_failure_polytope (q : ℕ) (hq : q=1 ∨ q=2)
    {t n₀ n₁ n₃ E f tau : ℤ}
    (ht : 0≤t) (hn0 : 0≤n₀) (hn1 : 0≤n₁) (hn3 : 0≤n₃) (hE : 0≤E) (hf : 0≤f) (htau : 0≤tau) (hf1 : f≤n₁)
    (htan : 6*n₀+3*(n₁-f)≤46760)
    (halp : f+2*E+6*n₃≤134541)
    (hder : 3*t+4*(n₀+n₁)≤1048575)
    (htax : 27*tau≤ -3984642+25*t+42*n₀+16*n₁-16*n₃+16*E+16*f)
    (hfail : ¬AffinePass q t n₀ n₁ n₃ E f tau) :
    -248150662168350+1000000000*t+1778882475*n₀+881850084*n₁-902054894*n₃-14747651*E+0*f-197991362*tau≤0 := by
  rw [affine_failure q hq] at hfail
  rcases hfail with hS | hC | h0 | h1 | h2
  · unfold affineWeight at hS; omega
  · unfold affineWeight at hC; omega
  · exact conservative_of_encodedCorner q hq 0 hn0 hn1 hn3 hE htau h0
  · exact conservative_of_encodedCorner q hq 1 hn0 hn1 hn3 hE htau h1
  · exact conservative_of_encodedCorner q hq 2 hn0 hn1 hn3 hE htau h2

end ProximityPrize.SubmissionBinaryLower.B6412ThirdMarked.Long

import ProximityPrize.SubmissionBinaryLower.GradedShearAffineMoments6407
import ProximityPrize.SubmissionBinaryLower.BetaMarkedProfile6407
import ProximityPrize.SubmissionBinaryLower.BetaMarkedRows6407
import ProximityPrize.SubmissionBinaryLower.BetaMarkedCapture6407
import ProximityPrize.SubmissionBinaryLower.NativeDenominatorProtocol6407
import ProximityPrize.SubmissionBinaryLower.H16TotalEligibility6407
import ProximityPrize.SubmissionBinaryLower.B6410AffineMomentRanges

set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6414ThirdMarkedA.Long
open B6407GradedShear
open scoped BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 2500000

open B6407HomogeneousShear (cut)
open B6407TotalDegree (diagonalTop)
private theorem sourcePrefix896 : affineMoments 1048575 895 11082 896 = ![401856,239774080,0,251420986048960,168829192131876640,0,0,0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem sourcePrefix11082 : affineMoments 1048575 895 11082 11082 = ![9523419,54864256652,0,57529283719363535,425875297224966487460,0,0,0] := by
  apply extendPairReceipt 1048575 895 11082 896 5093 0 895 0 896 0 0 (by decide) _ _ sourcePrefix896
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem sourcePrefix11083 : affineMoments 1048575 895 11082 11083 = ![9524314,54874175042,0,57539683894757720,425990551968684845630,0,0,0] := by
  rw [show 11083=11082+1 by decide, momentsNext, sourcePrefix11082]
  decide +kernel

private theorem sourcePrefix11977 : affineMoments 1048575 895 11082 11977 = ![9924826,59432334915,119685889,62319256144616535,480404750670361350220,1446979028741116760,1379948128713,53589106815] := by
  apply extendPairReceipt 1048575 895 11082 11083 447 1 895 2 893 2 (-2) (by decide) _ _ sourcePrefix11083
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem sourcePrefix11978 : affineMoments 1048575 895 11082 11978 = ![9924827,59432346892,119686784,62319268703398415,480404901086891926980,1446990268850899360,1379958848128,53589907840] := by
  rw [show 11978=11977+1 by decide, momentsNext, sourcePrefix11977]
  decide +kernel

theorem source_moments : affineMoments 1048575 895 11082 11978 = ![9924827,59432346892,119686784,62319268703398415,480404901086891926980,1446990268850899360,1379958848128,53589907840] := sourcePrefix11978

private theorem cofactorPrefix895 : affineMoments 1048575 894 11078 895 = ![400960,238972160,0,250580113185920,168076610919455840,0,0,0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem cofactorPrefix11079 : affineMoments 1048575 894 11078 11079 = ![9510548,54773523268,0,57434142971547308,425054465556329176028,0,0,0] := by
  apply extendPairReceipt 1048575 894 11078 895 5092 0 894 0 895 0 0 (by decide) _ _ cofactorPrefix895
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix11973 : affineMoments 1048575 894 11078 11973 = ![9910166,59319777743,119286271,62201231519497956,479305857771679930383,1441585281153475811,1374804244923,53350934785] := by
  apply extendPairReceipt 1048575 894 11078 11079 447 1 893 2 893 2 (-2) (by decide) _ _ cofactorPrefix11079
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem cofactor_moments : affineMoments 1048575 894 11078 11973 = ![9910166,59319777743,119286271,62201231519497956,479305857771679930383,1441585281153475811,1374804244923,53350934785] := cofactorPrefix11973

end ProximityPrize.SubmissionBinaryLower.B6414ThirdMarkedA.Long

namespace ProximityPrize.SubmissionBinaryLower.B6414ThirdMarkedA.Long

open P64Caps.Weighted B6407IntFarkas
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

abbrev base : ℕ := 3820
abbrev slopeCap : ℕ := 895
abbrev regularDepth : ℕ := 360
abbrev finiteDepth : ℕ := 0
abbrev ordinateCap : ℕ := 11082
abbrev priceDegree : ℕ := 14662
abbrev priceWeight : ℕ := 15404141914
abbrev priceGap : ℕ := 18769044
abbrev auxSeed (q : ℕ) := 4440000000*q
abbrev priceSeed (q : ℕ) := 4440094870*q
abbrev priceBudget (q : ℕ) := 4989999999777701888*q

def priceWitness (q : ℕ) : CapWitness :=
  ⟨true,110,10954030740,90,1010,431801,1121201794,10954089502*q,0,0⟩

theorem priced_check (q : ℕ) (hq : q=1 ∨ q=2) :
    Binary6407NativeCaps.allowance base priceDegree priceWeight priceGap q (priceSeed q)
      (priceBudget q) (priceWitness q)=true := by
  rcases hq with rfl|rfl <;> decide +kernel

theorem height_budget (q H : ℕ) (height : H≤106*q) :
    auxSeed q+slopeCap*H≤priceSeed q := by
  simp only [auxSeed,slopeCap,priceSeed]
  omega

/-- Spatial weight of the capturing resultant after dividing the regular locator. -/
def sourceWeight (nReg nThree nFinite : ℕ) : ℕ :=
  2*(base*1481386+(regularDepth*nReg+1250*nThree)+finiteDepth*nFinite)-1

theorem cleaned_weight {W WF nReg nThree nFinite : ℕ}
    (wf : WF≤5544499) (three : nThree≤25000) (finite : nFinite≤150005)
    (raw : W+2*regularDepth*nReg≤sourceWeight nReg nThree nFinite+slopeCap*(WF-1048574)) :
    W≤priceWeight := by
  have raw' := raw.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left slopeCap (Nat.sub_le_sub_right wf 1048574))
    (sourceWeight nReg nThree nFinite))
  have pos : 1≤2*(base*1481386+(regularDepth*nReg+1250*nThree)+finiteDepth*nFinite) := by
    exact (by decide : 1≤2*(base*1481386)).trans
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
    (wf : 1048574≤WF) (_finite : nFinite≤150005)
    (gap : G<20972) (rootGap : G=(WF:ℤ)-1048574-charge)
    (order : (2*base:ℤ)*fits+2*1250*nThree+2*finiteDepth*fitFinite+slopeCap*charge≤lineSum) :
    (W:ℤ)-lineSum+2*base*(fits-1481386)≤priceGap := by
  have sp : 1≤2*(base*1481386+(regularDepth*nReg+1250*nThree)+finiteDepth*nFinite) := by
    simp only [base,regularDepth,finiteDepth]
    omega
  unfold sourceWeight at raw
  zify [sp,wf] at raw
  simp only [base,finiteDepth,slopeCap,priceGap] at raw order ⊢
  omega

end ProximityPrize.SubmissionBinaryLower.B6414ThirdMarkedA.Long

namespace ProximityPrize.SubmissionBinaryLower.B6414ThirdMarkedA.Long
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
  base+(if i∈regular f then regularDepth else 0)+(if i∈three f then 1250 else 0)+
    (if i∈finiteOnes f marks then finiteDepth else 0)

noncomputable def missed {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) (marks : Bool := true) :=
  (if i∈regular f then regularDepth else 0)+(if i∈finiteOnes f marks then finiteDepth else 0)

noncomputable def W {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (marks : Bool := true) : ℕ :=
  sourceWeight (regular f).card (three f).card (finiteOnes f marks).card

private theorem abstract_load {J : Type} [Fintype J] [DecidableEq J]
    (R F B A : Finset J) (all : B⊆A) (many : 1481386≤A.card) :
    sourceWeight R.card B.card F.card <
      ∑ i,if i∈A then 2*(3820+(if i∈R then 360 else 0)+(if i∈B then 1250 else 0)+(if i∈F then 0 else 0))
        else 2*((if i∈R then 360 else 0)+(if i∈F then 0 else 0)) := by
  have h (i : J) :
      (if i∈A then 2*(3820+(if i∈R then 360 else 0)+(if i∈B then 1250 else 0)+(if i∈F then 0 else 0))
        else 2*((if i∈R then 360 else 0)+(if i∈F then 0 else 0))) =
      ((if i∈A then 2*3820 else 0)+(if i∈R then 2*360 else 0)+(if i∈B then 2*1250 else 0)+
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
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az) (many : 1481386≤Az.card) :
    W f marks<∑ i,if i∈Az then 2*primary f i marks else 2*missed f i marks :=
  abstract_load (regular f) (finiteOnes f marks) (three f) Az (all_three_fits d)
    many

theorem order_at (k r t b l : ℕ) (hk : k≤3)
    (eq : resultantOrder (3820+r+t+b) k 895≤l+2*r) :
    (2*3820:ℤ)+2*t+2*b+895*(2*(k:ℤ)-1)≤l := by
  interval_cases k <;> simp [resultantOrder] at eq <;> omega

open B6407BetaMarked (charge_identity)

theorem order_sum {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} {f : Model u₀ u₁ q}
    {Az : Finset I} (forced : three f⊆Az) (cap : ∀ i,f.k i≤3)
    (L : I→ℕ) (low : ∀ i,resultantOrder (primary f i marks) (f.k i) slopeCap≤
      L i+(if i∈regular f then 2*regularDepth else 0)) :
    (2*base:ℤ)*Az.card+2*1250*(three f).card+
      2*finiteDepth*(Az∩finiteOnes f marks).card+slopeCap*(∑ i∈Az,(2*(f.k i:ℤ)-1))≤
      ∑ i∈Az,(L i:ℤ) := by
  classical
  have site (i : I) :
      (2*base:ℤ)+(if i∈three f then (2*1250:ℤ) else 0)+
        (if i∈finiteOnes f marks then (2*finiteDepth:ℤ) else 0)+slopeCap*(2*(f.k i:ℤ)-1)≤L i := by
    have h := order_at (f.k i) (if i∈regular f then regularDepth else 0)
      (if i∈three f then 1250 else 0) (if i∈finiteOnes f marks then finiteDepth else 0) (L i) (cap i) (by simpa only [primary,base,slopeCap,mul_ite,mul_zero] using low i)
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

end ProximityPrize.SubmissionBinaryLower.B6414ThirdMarkedA.Long

namespace ProximityPrize.SubmissionBinaryLower.B6414ThirdMarkedA.Long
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
    (regular f).card*Fintype.card (B6402RegularSystem.Tests 4180 s 360 J (T+s*H))+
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
      evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0 ∧ primary f i marks=4180 ∧ missed f i marks=360 := by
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
    (h : ∀ i,m i=4180) :
    (∑ i,Fintype.card (B6402RegularSystem.Tests (m i) s 360 J T)) =
      Fintype.card R*Fintype.card (B6402RegularSystem.Tests 4180 s 360 J T) := by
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
        (∑ j,Fintype.card (B6402RegularSystem.Tests (primary f (r j) marks) s 360 J (T+s*H)))+
        Fintype.card (ExceptionalRows (Fin (finiteOnes f marks).card) s (J+s) T H (fun _ => 0))+
        Fintype.card (GradedSlots wY (W f marks-wdeg wY f.F) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (seedDegree d)) <
      Fintype.card (GradedSlots wY (W f marks) s q T J d.natDegree (seedDegree d))+
        (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H)))+
        Fintype.card (ExceptionalColumns (Fin (finiteOnes f marks).card) s (J+s) T H (fun _ => 0) (fun _ => 4)) := by
    rw [tests_const _ s J _ (fun i => (regular_site (marks:=marks) f _ (rmem i)).2.2.1),Fintype.card_fin,f.fw]
    exact surplus
  have cover (i : I) (hi : i∈regular f) : ∃ j, r j=i ∧ (360:ℕ)=regularDepth := by
    obtain ⟨j,hj⟩ := ronto i hi
    exact ⟨j,hj,rfl⟩
  have mark (i : I) (non : missed f i marks≠0) :
      (∃ j,r j=i ∧ 360=missed f i marks) ∨ (∃ j,e j=i ∧ 0=missed f i marks) := by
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
    (fun _ => 360) (fun _ => 0) (fun _ => 1) cover mark f.fc f.F f.eq height f.irreducible f.slope f.invariant
    f.fw.le wf f.quartic f.ord f.degree f.lifted f.exactOrd (B6407HybridP64.linePow_natDegree_le u₀ u₁ q)
    d red.1 red.2.1 cd (fun i => (regular_site (marks:=marks) f _ (rmem i)).1) (fun i => (regular_site (marks:=marks) f _ (rmem i)).2.1)
    L (fun _ => 4) (fun _ => room) Ln (fun _ => by decide) Lb Lf budget
  rw [Fintype.card_fin] at loss
  exact ⟨Q,E,qn,qd,loss,seed,wt,ord,van⟩

end ProximityPrize.SubmissionBinaryLower.B6414ThirdMarkedA.Long

namespace ProximityPrize.SubmissionBinaryLower.B6414ThirdMarkedA.Long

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
    (regular f).card*Fintype.card (B6402RegularSystem.Tests 4180 s 360 J (T+s*H))+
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

end ProximityPrize.SubmissionBinaryLower.B6414ThirdMarkedA.Long

namespace ProximityPrize.SubmissionBinaryLower.B6414ThirdMarkedA.Long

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
  (rankKerD m 895 : ℤ)*(T+1)-q*localMoment m 895-
    ((rankKerD (m-k) 894:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 894)

def groupedPrimary (q T H n₀ n₁ n₃ nReg nFin : ℕ) : ℤ :=
  let c := primaryCost q T H 3820 2
  let a := primaryCost q T H 3820 1
  2097152*c+(n₀:ℤ)*(primaryCost q T H 3820 0-c)+n₁*(a-c)+
    n₃*(primaryCost q T H 5070 3-c)+nReg*(primaryCost q T H 4180 2-c)+
    nFin*(primaryCost q T H 3820 1-a)

theorem primary_grouped {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} (f : Model u₀ u₁ q) (T H : ℕ)
    (cap : ∀ i,f.k i≤3) :
    (∑ i,primaryCost q T H (primary f i marks) (f.k i)) =
      groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
        (regular f).card (finiteOnes f marks).card := by
  classical
  let c := primaryCost q T H 3820 2
  let a := primaryCost q T H 3820 1
  have term (i : I) :
      primaryCost q T H (primary f i marks) (f.k i) =
      c+(if f.k i=0 then primaryCost q T H 3820 0-c else 0)+
        (if f.k i=1 then a-c else 0)+(if f.k i=3 then primaryCost q T H 5070 3-c else 0)+
        (if i∈regular f then primaryCost q T H 4180 2-c else 0)+
        (if i∈finiteOnes f marks then primaryCost q T H 3820 1-a else 0) := by
    have hi := cap i
    interval_cases k : f.k i <;>
      simp [primary,regular,three,finiteOnes,k,c,a,base,regularDepth,finiteDepth] <;>
      split_ifs <;> simp_all [Finset.mem_filter]
  simp only [term,Finset.sum_add_distrib,←Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
    BinaryLargeGap.index_card,count,groupedPrimary]
  rfl

private theorem seed_delta (q T H m k : ℕ) (height : H≤T)
    (p : q*(895+2*m)≤T+1) (c : q*(894+2*(m-k))≤T-H+1) :
    (Fintype.card (Seeds m 895 q T):ℤ)-Fintype.card (Seeds (m-k) 894 q (T-H))=
      primaryCost q T H m k := by
  have a := seeds_exact m 895 q T p
  have b := seeds_exact (m-k) 894 q (T-H) c
  unfold primaryCost
  zify [height] at a b
  omega

theorem primary_rows_exact_at {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (T H : ℕ) (wide : 31000*q≤T)
    (height : H≤106*q) (cap : ∀ i,f.k i≤3) :
    ((∑ i,Fintype.card (Seeds (primary f i marks) 895 q T):ℕ):ℤ)-
      ((∑ i,Fintype.card (Seeds (primary f i marks-f.k i) 894 q (T-H)):ℕ):ℤ)=
      groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
        (regular f).card (finiteOnes f marks).card := by
  have room (m k : ℕ) (hm : m≤12000) :
      H≤T ∧ q*(895+2*m)≤T+1 ∧ q*(894+2*(m-k))≤T-H+1 := by
    have sub := Nat.sub_le m k
    rcases hq with rfl|rfl <;> omega
  have eq (i : I) : (Fintype.card (Seeds (primary f i marks) 895 q T):ℤ)-
      Fintype.card (Seeds (primary f i marks-f.k i) 894 q (T-H))=primaryCost q T H (primary f i marks) (f.k i) := by
    have upper : primary f i marks≤12000 := by unfold primary; split_ifs <;> decide
    obtain ⟨h,p,c⟩ := room (primary f i marks) (f.k i) upper
    exact seed_delta q T H _ _ h p c
  rw [←primary_grouped (marks:=marks) f T H cap]
  simp only [Nat.cast_sum,←Finset.sum_sub_distrib,eq]

theorem primary_rows_exact {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (H : ℕ) (height : H≤106*q) (cap : ∀ i,f.k i≤3) :
    let T := auxSeed q
    ((∑ i,Fintype.card (Seeds (primary f i marks) 895 q T):ℕ):ℤ)-
      ((∑ i,Fintype.card (Seeds (primary f i marks-f.k i) 894 q (T-H)):ℕ):ℤ)=
      groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
        (regular f).card (finiteOnes f marks).card :=
  primary_rows_exact_at hq f (auxSeed q) H (Nat.mul_le_mul_right q (by decide)) height cap

theorem tail_debt (n T H : ℕ) (_ht : H≤T) :
    (Fintype.card (ExceptionalRows (Fin n) 895 11977 T H (fun _ => 0)):ℤ)-
      Fintype.card (ExceptionalColumns (Fin n) 895 11977 T H (fun _ => 0) (fun _ => 4))≤
      n*(0*((T:ℤ)+1)+0*H) := by
  simp [ExceptionalRows,ExceptionalColumns]

end ProximityPrize.SubmissionBinaryLower.B6414ThirdMarkedA.Long

namespace ProximityPrize.SubmissionBinaryLower.B6414ThirdMarkedA.Long

open B6407GradedShear B6401ContactKerD B6402LocalMoments
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 2800000

def affineWeight (n₀ n₁ n₃ E f : ℤ) : ℤ := 12827738479-720*(n₀+n₁+E)+1780*n₃+0*f

def sourcePart (q h : ℕ) (W tau : ℤ) : ℤ :=
  let T : ℤ := 4440000000*q
  (W+1)*((T+1)*9924827-q*59432346892-h*119686784)-
    (T+1)*62319268703398415+q*480404901086891926980+h*1446990268850899360-
    tau*((T+1)*119686784-q*1379958848128-h*53589907840)

def cofactorPart (q H h : ℕ) (W WF tau : ℤ) : ℤ :=
  let T : ℤ := 4440000000*q
  (W-WF+2)*((T-H+1)*9910166-q*59319777743-h*119286271)-
    (T-H+1)*62201231519497956+q*479305857771679930383+h*1441585281153475811-
    tau*((T-H+1)*119286271-q*1374804244923-h*53350934785)

def affineDebt (q H : ℕ) (n₀ n₁ n₃ nReg f : ℤ) : ℤ :=
  let T : ℕ := 4440000000*q
  let c := primaryCost q T H 3820 2
  let a := primaryCost q T H 3820 1
  2097152*c+n₀*(primaryCost q T H 3820 0-c)+n₁*(a-c)+
    n₃*(primaryCost q T H 5070 3-c)+nReg*(primaryCost q T H 4180 2-c)+
    f*(primaryCost q T H 3820 1-a)+
    nReg*1431720*((T:ℤ)+895*H+1)+f*(0*((T:ℤ)+1)+0*H)

def rawMargin (q H h : ℕ) (t n₀ n₁ n₃ E f tau : ℤ) : ℤ :=
  let W := affineWeight n₀ n₁ n₃ E f
  sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau-
    2*affineDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) f

/-- Both spatial rooms and the three height-triangle vertex budgets. -/
def AffinePass (q : ℕ) (t n₀ n₁ n₃ E f tau : ℤ) : Prop :=
  (1048575*(11082+895)+895*tau≤affineWeight n₀ n₁ n₃ E f) ∧
  (1048575*(11082+895-5)+894*tau≤affineWeight n₀ n₁ n₃ E f-(t+5242874)) ∧
  0<rawMargin q (5*q) 0 t n₀ n₁ n₃ E f tau ∧
  0<rawMargin q (106*q) 0 t n₀ n₁ n₃ E f tau ∧
  0<rawMargin q (106*q) (101*q) t n₀ n₁ n₃ E f tau

theorem raw_margin_positive (q H h : ℕ) (hq : q=1 ∨ q=2)
    (_lo : 5*q≤H) (hi : H≤106*q) (seed : h+5*q≤H)
    (t n₀ n₁ n₃ E f tau : ℤ) (positive : AffinePass q t n₀ n₁ n₃ E f tau) :
    0<rawMargin q H h t n₀ n₁ n₃ E f tau := by
  obtain ⟨_,_,p₀,p₁,p₂⟩ := positive
  have eq : 101*(q:ℤ)*rawMargin q H h t n₀ n₁ n₃ E f tau =
      (106*(q:ℤ)-H)*rawMargin q (5*q) 0 t n₀ n₁ n₃ E f tau+
      ((H:ℤ)-5*q-h)*rawMargin q (106*q) 0 t n₀ n₁ n₃ E f tau+
      h*rawMargin q (106*q) (101*q) t n₀ n₁ n₃ E f tau := by
    unfold rawMargin sourcePart cofactorPart affineDebt primaryCost
    push_cast
    ring
  have qp : 0<q := by omega
  have a : 0≤106*(q:ℤ)-H := by omega
  have b : 0≤(H:ℤ)-5*q-h := by omega
  have c : 0≤(h:ℤ) := by omega
  by_contra! bad
  have left := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0≤101*(q:ℤ)) bad
  rcases (show 0<106*(q:ℤ)-H ∨ 0<(H:ℤ)-5*q-h ∨ 0<(h:ℤ) by omega) with e|e|e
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

end ProximityPrize.SubmissionBinaryLower.B6414ThirdMarkedA.Long

namespace ProximityPrize.SubmissionBinaryLower.B6414ThirdMarkedA.Long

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
  have nz : 1≤2*(base*1481386+(regularDepth*r+1250*n₃)+finiteDepth*f) :=
    (by decide : 1≤2*(base*1481386)).trans
      (Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
  unfold sourceWeight affineWeight
  push_cast [Nat.cast_sub nz]
  norm_num [base,regularDepth,finiteDepth]
  omega

private theorem widths_from_affine (q W WF tau : ℕ) (n₀ n₁ n₃ E f : ℤ)
    (w : (W:ℤ)=affineWeight n₀ n₁ n₃ E f)
    (pass : AffinePass q ((WF:ℤ)-5242874) n₀ n₁ n₃ E f tau) :
    1048575*(11082+895)+895*tau≤W ∧ 1048575*(11078+894)+894*tau≤W-WF ∧ WF≤W := by
  obtain ⟨sr,cr,_,_,_⟩ := pass
  rw [←w] at sr cr
  exact ⟨by omega, by omega, by omega⟩

private theorem seed_room (q H h : ℕ) (hq : q=1 ∨ q=2) (height : H≤106*q) (bound : h+5*q≤H) :
    q*(11082+895)+h*895≤auxSeed q+1 ∧ q*(11082+895-5)+h*894≤auxSeed q-H+1 ∧ H≤auxSeed q := by
  rcases hq with rfl|rfl <;> simp only [auxSeed] <;> omega

private theorem source_linear (q h W tau : ℕ) :
    rectangleDimension 1048575 W 895 q (auxSeed q) 11082 tau h 1=sourcePart q h W tau := by
  rw [rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
  rw [source_moments]
  norm_num [sourcePart,auxSeed]

private theorem cofactor_linear (q H h W WF tau : ℕ) (hWF : WF≤W) (hH : H≤auxSeed q) :
    rectangleDimension 1048575 (W-WF) 894 q (auxSeed q-H) 11078 tau h 2=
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
    (wfLo : 5242874≤f.WF) (height : mixed q f.F≤106*q)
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
  obtain ⟨sr,cr,hW⟩ := widths_from_affine q wt f.WF tau n₀ n₁ n₃ nE nF weight pass
  have seed := (factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
  have Hhi : H≤106*q := height
  obtain ⟨sT,cT,hT⟩ := seed_room q H h hq Hhi seed
  have src := (rectangle_bounds 1048575 wt 895 q T 11082 tau h (by decide) (by simpa only [Nat.mul_comm tau] using sr) sT).1
  have cof := (rectangle_bounds 1048575 (wt-f.WF) 894 q (T-H) 11078 tau h (by decide) (by simpa only [Nat.mul_comm tau] using cr) cT).2
  rw [source_linear] at src
  rw [cofactor_linear _ _ _ _ _ _ hW hT] at cof
  have p := primary_rows_exact (marks:=marks) hq f H Hhi cap
  have ex := tail_debt nF T H hT
  have rr : (Fintype.card (B6402RegularSystem.Tests 4180 895 360 11082 (T+895*H)):ℤ)
      =1431720*((T:ℤ)+895*H+1) := by
    rw [B6402RegularSystem.card_tests 4180 895 360 11082 _ (by decide) (by decide)]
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
    show 895-1=894 by decide,show 11082-4=11078 by decide,
    show 11082+895=11977 by decide,Nat.cast_add,Nat.cast_mul]
  unfold affineDebt at positive
  unfold groupedPrimary at p
  dsimp only [T,H,h,tau,n₀,n₁,n₃,nR,nF,nE,wt,auxSeed] at src cof p ex rr positive ⊢
  rw [rr]
  linarith only [src,cof,p,ex,positive]

end ProximityPrize.SubmissionBinaryLower.B6414ThirdMarkedA.Long

namespace ProximityPrize.SubmissionBinaryLower.B6414ThirdMarkedA.Long
open B6401ContactKerD B6402LocalMoments
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500

private theorem localBaseM2 :
    rankKerD 3818 894=11634290464 ∧ localMoment 3818 894=33217286993997 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localBaseM1 :
    rankKerD 3819 894=11640722590 ∧ localMoment 3819 894=33243372699300 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localBaseC :
    rankKerD 3820 894=11647156505 ∧ localMoment 3820 894=33269472068985 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localBaseS :
    rankKerD 3820 895=11658733890 ∧ localMoment 3820 895=33306756550020 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localRegM2 :
    rankKerD 4178 894=14065461004 ∧ localMoment 4178 894=43518724370877 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localRegS :
    rankKerD 4180 895=14093750670 ∧ localMoment 4180 895=43630024088700 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localThirdS :
    rankKerD 5070 895=21109897015 ∧ localMoment 5070 895=77832039378770 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localThirdC :
    rankKerD 5067 894=21062319502 ∧ localMoment 5067 894=77607155415748 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

/-- Coefficients of the exact finite LP margin at each of the height vertices. -/
def encodedCorner (q : ℕ) (corner : Fin 3) (t n₀ n₁ n₃ E f tau : ℤ) : ℤ :=
  if q=1 then
    ![
      -11866071023014987316025+44001077680581593*t+114250378445387176*n₀+57117265495597866*n₁-42693534728424076*n₃+38838465480*E+0*f-1778273162228663*tau,
      -11866020273298219673035+44001076679654827*t+114250405116283254*n₀+57117293466144774*n₁-42692907603538392*n₃+68108301840*E+0*f-1778285210142034*tau,
      -11866056440498704913709+44001064631741456*t+114250434241588614*n₀+57117322591450134*n₁-42692979607765532*n₃+97233607200*E+0*f-1778261073863479*tau] corner
  else
    ![
      -23732142043357478148445+88002155351253020*t+228500756865042270*n₀+114234530978331480*n₁-85387069447232478*n₃+77676930960*E+0*f-3556546324056813*tau,
      -23732040543923942862465+88002153349399488*t+228500810206834426*n₀+114234586919425296*n₁-85385815197461110*n₃+136216603680*E+0*f-3556570419883555*tau,
      -23732112878324913343813+88002129253572746*t+228500868457445146*n₀+114234645170036016*n₁-85385959205915390*n₃+194467214400*E+0*f-3556522147326445*tau] corner
def cornerScale (q : ℕ) (corner : Fin 3) : ℤ :=
  if q=1 then ![1,1,1] corner else ![1,1,1] corner

attribute [local irreducible] rankKerD localMoment in
theorem raw_margin_eq_corner (q : ℕ) (hq : q=1 ∨ q=2) (corner : Fin 3) (t n₀ n₁ n₃ E f tau : ℤ) :
    rawMargin q (![5*q,106*q,106*q] corner) (![0,0,101*q] corner) t n₀ n₁ n₃ E f tau=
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
      affineWeight n₀ n₁ n₃ E f < 12558782775+895*tau ∨
      affineWeight n₀ n₁ n₃ E f-(t+5242874) < 12553539900+894*tau ∨
      encodedCorner q 0 t n₀ n₁ n₃ E f tau≤0 ∨
      encodedCorner q 1 t n₀ n₁ n₃ E f tau≤0 ∨
      encodedCorner q 2 t n₀ n₁ n₃ E f tau≤0 := by
  have zero := raw_margin_eq_corner q hq 0 t n₀ n₁ n₃ E f tau
  have one := raw_margin_eq_corner q hq 1 t n₀ n₁ n₃ E f tau
  have two := raw_margin_eq_corner q hq 2 t n₀ n₁ n₃ E f tau
  change rawMargin q (5*q) 0 t n₀ n₁ n₃ E f tau=_ at zero
  change rawMargin q (106*q) 0 t n₀ n₁ n₃ E f tau=_ at one
  change rawMargin q (106*q) (101*q) t n₀ n₁ n₃ E f tau=_ at two
  have hmul : ∀ {a b : ℤ}, 0 < a → (a * b ≤ 0 ↔ b ≤ 0) := fun ha =>
    ⟨fun h => le_of_not_gt fun hb => not_lt_of_ge h (mul_pos ha hb), fun hb => mul_nonpos_of_nonneg_of_nonpos ha.le hb⟩
  simp only [AffinePass,not_and_or,not_le,not_lt,zero,one,two,
    hmul (corner_scale_pos q hq 0),
    hmul (corner_scale_pos q hq 1),
    hmul (corner_scale_pos q hq 2),
    show (1048575:ℤ)*(11082+895)=12558782775 by decide,
    show (1048575:ℤ)*(11082+895-5)=12553539900 by decide]

/-- All 6 `(q, corner)` margin failures imply the single conservative integer failure row. -/
theorem conservative_of_encodedCorner (q : ℕ) (hq : q=1 ∨ q=2) (corner : Fin 3)
    {t n₀ n₁ n₃ E f tau : ℤ}
    (hn0 : 0≤n₀) (hn1 : 0≤n₁) (hn3 : 0≤n₃) (hE : 0≤E) (htau : 0≤tau)
    (hfail : encodedCorner q corner t n₀ n₁ n₃ E f tau≤0) :
    -269676827216705+1000000000*t+2596535913*n₀+1298087876*n₁-970283843*n₃+882*E+0*f-40414585*tau≤0 := by
  have step : ∀ {c : ℤ}, 0 < c →
      c * (-269676827216705+1000000000*t+2596535913*n₀+1298087876*n₁-970283843*n₃+882*E+0*f-40414585*tau) ≤ 0 →
      -269676827216705+1000000000*t+2596535913*n₀+1298087876*n₁-970283843*n₃+882*E+0*f-40414585*tau ≤ 0 := fun hc h =>
    le_of_not_gt fun hpos => not_lt_of_ge h (mul_pos hc hpos)
  rcases hq with rfl|rfl <;> fin_cases corner
  · norm_num [encodedCorner] at hfail
    exact step (c := 44001077680581593) (by decide) (by linarith only [hfail, hn0, hn1, hn3, hE, htau])
  · norm_num [encodedCorner] at hfail
    exact step (c := 44001076679654827) (by decide) (by linarith only [hfail, hn0, hn1, hn3, hE, htau])
  · norm_num [encodedCorner] at hfail
    exact step (c := 44001064631741456) (by decide) (by linarith only [hfail, hn0, hn1, hn3, hE, htau])
  · norm_num [encodedCorner] at hfail
    exact step (c := 88002155351253020) (by decide) (by linarith only [hfail, hn0, hn1, hn3, hE, htau])
  · norm_num [encodedCorner] at hfail
    exact step (c := 88002153349399488) (by decide) (by linarith only [hfail, hn0, hn1, hn3, hE, htau])
  · norm_num [encodedCorner] at hfail
    exact step (c := 88002129253572746) (by decide) (by linarith only [hfail, hn0, hn1, hn3, hE, htau])

/-- In the J0 / PM0..PM3 polytope, both spatial rooms hold automatically, so any
`¬AffinePass` directly yields the single conservative integer failure row. -/
theorem conservative_of_failure_polytope (q : ℕ) (hq : q=1 ∨ q=2)
    {t n₀ n₁ n₃ E f tau : ℤ}
    (ht : 0≤t) (hn0 : 0≤n₀) (hn1 : 0≤n₁) (hn3 : 0≤n₃) (hE : 0≤E) (hf : 0≤f) (htau : 0≤tau) (hf1 : f≤n₁)
    (htan : 6*n₀+3*(n₁-f)≤52109)
    (halp : f+2*E+6*n₃≤150005)
    (hder : 3*t+4*(n₀+n₁)≤1048575)
    (htax : 27*tau≤ -3984642+25*t+42*n₀+16*n₁-16*n₃+16*E+16*f)
    (hfail : ¬AffinePass q t n₀ n₁ n₃ E f tau) :
    -269676827216705+1000000000*t+2596535913*n₀+1298087876*n₁-970283843*n₃+882*E+0*f-40414585*tau≤0 := by
  rw [affine_failure q hq] at hfail
  rcases hfail with hS | hC | h0 | h1 | h2
  · unfold affineWeight at hS; omega
  · unfold affineWeight at hC; omega
  · exact conservative_of_encodedCorner q hq 0 hn0 hn1 hn3 hE htau h0
  · exact conservative_of_encodedCorner q hq 1 hn0 hn1 hn3 hE htau h1
  · exact conservative_of_encodedCorner q hq 2 hn0 hn1 hn3 hE htau h2

end ProximityPrize.SubmissionBinaryLower.B6414ThirdMarkedA.Long

import ProximityPrize.SubmissionBinaryLower.GradedShearAffineMoments6407
import ProximityPrize.SubmissionBinaryLower.BetaMarkedProfile6407
import ProximityPrize.SubmissionBinaryLower.BetaMarkedRows6407
import ProximityPrize.SubmissionBinaryLower.BetaMarkedCapture6407
import ProximityPrize.SubmissionBinaryLower.NativeDenominatorProtocol6407
import ProximityPrize.SubmissionBinaryLower.H16TotalNativeFailure6407
import ProximityPrize.SubmissionBinaryLower.B6410AffineMomentRanges

set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6411BandCollarShear
open B6407GradedShear
open scoped BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 2500000

open B6407HomogeneousShear (cut)
open B6407TotalDegree (diagonalTop)
private theorem sourcePrefix848 : affineMoments 1048575 847 10404 848 = ![359976,203266448,0,213140014078376,135450478946807948,0,0,0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem sourcePrefix8600 : affineMoments 1048575 847 10404 10404 = ![8458686,45762561942,0,47985474858919224,333501624569783787414,0,0,0] := by
  apply extendPairReceipt 1048575 847 10404 848 4778 0 847 0 848 0 0 (by decide) _ _ sourcePrefix848
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem sourcePrefix8601 : affineMoments 1048575 847 10404 10405 = ![8459533,45771374130,0,47994715098593043,333597760023350200290,0,0,0] := by
  rw [show 10405=10404+1 by decide, momentsNext, sourcePrefix8600]
  decide +kernel

private theorem sourcePrefix9447 : affineMoments 1048575 847 10404 11251 = ![8818237,49604783571,101453025,52014332200641426,376569724071007053048,1151867717945476026,1098507767571,42990495471] := by
  apply extendPairReceipt 1048575 847 10404 10405 423 1 847 2 845 2 (-2) (by decide) _ _ sourcePrefix8601
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem sourcePrefix9448 : affineMoments 1048575 847 10404 11252 = ![8818238,49604794822,101453872,52014343998157904,376569856804864947026,1151877710441932892,1098517297168,42991212880] := by
  rw [show 11252=11251+1 by decide, momentsNext, sourcePrefix9447]
  decide +kernel

theorem source_moments : affineMoments 1048575 847 10404 11252 = ![8818238,49604794822,101453872,52014343998157904,376569856804864947026,1151877710441932892,1098517297168,42991212880] := sourcePrefix9448

private theorem cofactorPrefix847 : affineMoments 1048575 846 10400 847 = ![359128,202548192,0,212386869152304,134812565194424964,0,0,0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem cofactorPrefix8597 : affineMoments 1048575 846 10400 10401 = ![8446589,45682387514,0,47901405967243122,332820145759662757641,0,0,0] := by
  apply extendPairReceipt 1048575 846 10400 847 4777 0 846 0 847 0 0 (by decide) _ _ cofactorPrefix847
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix9443 : affineMoments 1048575 846 10400 11247 = ![8804447,49505205881,101095167,51909917534588094,375655994112370244514,1147328052319778073,1094178400641,42788663841] := by
  apply extendPairReceipt 1048575 846 10400 10401 423 1 845 2 845 2 (-2) (by decide) _ _ cofactorPrefix8597
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem cofactor_moments : affineMoments 1048575 846 10400 11247 = ![8804447,49505205881,101095167,51909917534588094,375655994112370244514,1147328052319778073,1094178400641,42788663841] := cofactorPrefix9443

end ProximityPrize.SubmissionBinaryLower.B6411BandCollarShear

namespace ProximityPrize.SubmissionBinaryLower.B6411BandCollarShear

open P64Caps.Weighted B6407IntFarkas
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

abbrev base : ℕ := 3633
abbrev slopeCap : ℕ := 847
abbrev regularDepth : ℕ := 303
abbrev finiteDepth : ℕ := 80
abbrev ordinateCap : ℕ := 10404
abbrev priceDegree : ℕ := 13792
abbrev priceWeight : ℕ := 14598161095
abbrev priceGap : ℕ := 29218482
abbrev auxSeed (q : ℕ) := 60000000*q
abbrev priceSeed (q : ℕ) := 60089782*q
abbrev priceBudget (q : ℕ) := 113000000000000000*q

def priceWitness (q : ℕ) : CapWitness :=
  if q=1 then ⟨true,170,1334675468,700,736,432235,1728480364,1334731155,0,0⟩ else ⟨true,170,1334675468,700,736,432235,1728480364,2669462310,0,0⟩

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
  2*(base*1481546+regularDepth*(nReg+nThree)+finiteDepth*nFinite)-1

theorem cleaned_weight {W WF nReg nThree nFinite : ℕ}
    (wf : WF≤5517600) (three : nThree≤22423) (finite : nFinite≤67270)
    (raw : W+2*regularDepth*nReg≤sourceWeight nReg nThree nFinite+slopeCap*(WF-1048574)) :
    W≤priceWeight := by
  have raw' := raw.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left slopeCap (Nat.sub_le_sub_right wf 1048574))
    (sourceWeight nReg nThree nFinite))
  have pos : 1≤2*(base*1481546+regularDepth*(nReg+nThree)+finiteDepth*nFinite) := by
    exact (by decide : 1≤2*(base*1481546)).trans
      (Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
  unfold sourceWeight at raw'
  zify [pos] at raw' three finite ⊢
  norm_num [base,regularDepth,finiteDepth,slopeCap,priceWeight] at raw' ⊢
  linarith only [raw',three,finite]

/-- The agreement term cancels with the interpolation root budget after
removing the regular locator. With `finiteDepth = 80`, we budget for exceptional degree-two sites. -/
theorem cleaned_deficit (W WF nReg nThree nFinite fits fitFinite : ℕ)
    (G lineSum charge : ℤ)
    (raw : W+2*regularDepth*nReg≤sourceWeight nReg nThree nFinite+slopeCap*(WF-1048574))
    (wf : 1048574≤WF) (finite : nFinite≤67270)
    (gap : G<21790) (rootGap : G=(WF:ℤ)-1048574-charge)
    (order : (2*base:ℤ)*fits+2*regularDepth*nThree+2*finiteDepth*fitFinite+slopeCap*charge≤lineSum) :
    (W:ℤ)-lineSum+2*base*(fits-1481546)≤priceGap := by
  have sp : 1≤2*(base*1481546+regularDepth*(nReg+nThree)+finiteDepth*nFinite) := by
    simp only [base,regularDepth,finiteDepth]
    omega
  unfold sourceWeight at raw
  zify [sp,wf] at raw
  simp only [base,regularDepth,finiteDepth,slopeCap,priceGap] at raw order ⊢
  omega

end ProximityPrize.SubmissionBinaryLower.B6411BandCollarShear

namespace ProximityPrize.SubmissionBinaryLower.B6411BandCollarShear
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
  base+(if i∈regular f then regularDepth else 0)+(if i∈three f then regularDepth else 0)+
    (if i∈B6407LabelAlphabet.exceptions f then finiteDepth else 0)

noncomputable def missed {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) (marks : Bool := true) :=
  (if i∈regular f then regularDepth else 0)+(if i∈B6407LabelAlphabet.exceptions f then finiteDepth else 0)

noncomputable def W {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (marks : Bool := true) : ℕ :=
  sourceWeight (regular f).card (three f).card (B6407LabelAlphabet.exceptions f).card

private theorem abstract_load {J : Type} [Fintype J] [DecidableEq J]
    (R F B A : Finset J) (all : B⊆A) (many : 1481546≤A.card) :
    sourceWeight R.card B.card F.card <
      ∑ i,if i∈A then 2*(3633+(if i∈R then 303 else 0)+(if i∈B then 303 else 0)+(if i∈F then 80 else 0))
        else 2*((if i∈R then 303 else 0)+(if i∈F then 80 else 0)) := by
  have h (i : J) :
      (if i∈A then 2*(3633+(if i∈R then 303 else 0)+(if i∈B then 303 else 0)+(if i∈F then 80 else 0))
        else 2*((if i∈R then 303 else 0)+(if i∈F then 80 else 0))) =
      ((if i∈A then 2*3633 else 0)+(if i∈R then 2*303 else 0)+(if i∈B then 2*303 else 0)+
        (if i∈F then 2*80 else 0)) := by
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
  abstract_load (regular f) (B6407LabelAlphabet.exceptions f) (three f) Az (all_three_fits d)
    many

theorem order_at (k r t b l : ℕ) (hk : k≤3)
    (eq : resultantOrder (3633+r+t+b) k 847≤l+2*r) :
    (2*3633:ℤ)+2*t+2*b+847*(2*(k:ℤ)-1)≤l := by
  interval_cases k <;> simp [resultantOrder] at eq <;> omega

open B6407BetaMarked (charge_identity)

theorem order_sum {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} {f : Model u₀ u₁ q}
    {Az : Finset I} (forced : three f⊆Az) (cap : ∀ i,f.k i≤3)
    (L : I→ℕ) (low : ∀ i,resultantOrder (primary f i marks) (f.k i) slopeCap≤
      L i+(if i∈regular f then 2*regularDepth else 0)) :
    (2*base:ℤ)*Az.card+2*regularDepth*(three f).card+
      2*finiteDepth*(Az∩B6407LabelAlphabet.exceptions f).card+slopeCap*(∑ i∈Az,(2*(f.k i:ℤ)-1))≤
      ∑ i∈Az,(L i:ℤ) := by
  classical
  have site (i : I) :
      (2*base:ℤ)+(if i∈three f then (2*regularDepth:ℤ) else 0)+
        (if i∈B6407LabelAlphabet.exceptions f then (2*finiteDepth:ℤ) else 0)+slopeCap*(2*(f.k i:ℤ)-1)≤L i := by
    have h := order_at (f.k i) (if i∈regular f then regularDepth else 0)
      (if i∈three f then regularDepth else 0) (if i∈B6407LabelAlphabet.exceptions f then finiteDepth else 0) (L i) (cap i) (by simpa only [primary,base,slopeCap,mul_ite,mul_zero] using low i)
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

end ProximityPrize.SubmissionBinaryLower.B6411BandCollarShear

namespace ProximityPrize.SubmissionBinaryLower.B6411BandCollarShear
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

/-- Exact native dimension test at the true stabilized denominator (`finiteDepth = 80`). -/
def SurplusAt {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (d : K[X][X])
    (s J T H : ℕ) (marks : Bool := true) : Prop :=
  (∑ i,Fintype.card (Seeds (primary f i marks) s q T))+
    (regular f).card*Fintype.card (B6402RegularSystem.Tests 3936 s 303 J (T+s*H))+
    Fintype.card (ExceptionalRows (Fin (B6407LabelAlphabet.exceptions f).card) s (J+s) T H (fun _ => 80))+
    Fintype.card (GradedSlots wY (W f marks-f.WF) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (seedDegree d)) <
  Fintype.card (GradedSlots wY (W f marks) s q T J d.natDegree (seedDegree d))+
    (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H)))+
    Fintype.card (ExceptionalColumns (Fin (B6407LabelAlphabet.exceptions f).card) s (J+s) T H (fun _ => 80) (fun _ => 2))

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
      evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0 ∧ primary f i marks=3936 ∧ missed f i marks=303 := by
  have h := (Finset.mem_filter.mp hit).2
  have hn : i∉three f := fun m => (by decide : (2:ℕ)≠3)
    (h.1.symm.trans (Finset.mem_filter.mp m).2)
  have hf : i∉B6407LabelAlphabet.exceptions f := fun m => h.2 (Finset.mem_filter.mp m).2.2
  exact ⟨h.1,h.2,by simp [primary,base,regularDepth,hit,hn,hf,h.1],by simp [missed,hit,hf]⟩

private theorem finite_site {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} (f : Model u₀ u₁ q)
    (i : I) (hit : i∈B6407LabelAlphabet.exceptions f) : f.k i=2 ∧ exceptional f i ∧ missed f i marks=80 := by
  have h := (Finset.mem_filter.mp hit).2
  have hr : i∉regular f := fun m => (Finset.mem_filter.mp m).2.2 h.2
  exact ⟨h.1,h.2,by simp [missed,hit,hr,finiteDepth]⟩

private theorem tests_const {R : Type} [Fintype R] (m : R→ℕ) (s J T : ℕ)
    (h : ∀ i,m i=3936) :
    (∑ i,Fintype.card (B6402RegularSystem.Tests (m i) s 303 J T)) =
      Fintype.card R*Fintype.card (B6402RegularSystem.Tests 3936 s 303 J T) := by
  simp only [h,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Finset.card_univ]

private theorem finite_tail {u₀ u₁ : I→K} {q H : ℕ} {marks : Bool} (f : Model u₀ u₁ q)
    (height : mixed q f.F≤H) (i : I) (hi : i∈B6407LabelAlphabet.exceptions f) :
    ∃ L : Fibre K,L≠0 ∧ Bounds L 0 2 H ∧
      (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=(X:Fibre K)^3*L := by
  obtain ⟨k,ex,_⟩ := finite_site (marks:=marks) f i hi
  obtain ⟨L,n,b,e⟩ := exceptional_fibre f height i ex
  rw [k] at b e
  exact ⟨L,n,b,e⟩

theorem model_capture {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} (f : Model u₀ u₁ q)
    (d : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) d)
    (s J T H : ℕ) (hs : 1≤s) (hH : H≤T) (room : 2≤J+s)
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
  obtain ⟨e,emem,eonto⟩ := enum (B6407LabelAlphabet.exceptions f)
  choose L Ln Lb Lf using fun i => finite_tail (marks:=marks) f height (e i) (emem i)
  have budget :
      (∑ i,Fintype.card (Seeds (primary f i marks) s q T))+
        (∑ j,Fintype.card (B6402RegularSystem.Tests (primary f (r j) marks) s 303 J (T+s*H)))+
        Fintype.card (ExceptionalRows (Fin (B6407LabelAlphabet.exceptions f).card) s (J+s) T H (fun _ => 80))+
        Fintype.card (GradedSlots wY (W f marks-wdeg wY f.F) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (seedDegree d)) <
      Fintype.card (GradedSlots wY (W f marks) s q T J d.natDegree (seedDegree d))+
        (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H)))+
        Fintype.card (ExceptionalColumns (Fin (B6407LabelAlphabet.exceptions f).card) s (J+s) T H (fun _ => 80) (fun _ => 2)) := by
    rw [tests_const _ s J _ (fun i => (regular_site (marks:=marks) f _ (rmem i)).2.2.1),Fintype.card_fin,f.fw]
    exact surplus
  have cover (i : I) (hi : i∈regular f) : ∃ j, r j=i ∧ (303:ℕ)=regularDepth := by
    obtain ⟨j,hj⟩ := ronto i hi
    exact ⟨j,hj,rfl⟩
  have mark (i : I) (non : missed f i marks≠0) :
      (∃ j,r j=i ∧ 303=missed f i marks) ∨ (∃ j,e j=i ∧ 80=missed f i marks) := by
    by_cases hr : i∈regular f
    · obtain ⟨j,hj⟩ := ronto i hr
      exact Or.inl ⟨j,hj,(regular_site (marks:=marks) f i hr).2.2.2.symm⟩
    by_cases hf : i∈B6407LabelAlphabet.exceptions f
    · obtain ⟨j,hj⟩ := eonto i hf
      exact Or.inr ⟨j,hj,(finite_site (marks:=marks) f i hf).2.2.symm⟩
    · simp [missed,hr,hf] at non
  have cd := (factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
  obtain ⟨Q,E,qn,qd,loss,seed,wt,ord,van⟩ := interpolate_cleared
    (J:=J) (JB:=J+s) (by decide : 1<wY) hs hH (Or.inr le_rfl)
    BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) regularDepth f.k (fun i => primary f i marks) (fun i => missed f i marks)
    (fun _ => 303) (fun _ => 80) (fun _ => 3) cover mark f.fc f.F f.eq height f.irreducible f.slope f.invariant
    f.fw.le wf f.quartic f.ord f.degree f.lifted f.exactOrd (B6407HybridP64.linePow_natDegree_le u₀ u₁ q)
    d red.1 red.2.1 cd (fun i => (regular_site (marks:=marks) f _ (rmem i)).1) (fun i => (regular_site (marks:=marks) f _ (rmem i)).2.1)
    L (fun _ => 2) (fun _ => room) Ln (fun _ => by decide) Lb Lf budget
  rw [Fintype.card_fin] at loss
  exact ⟨Q,E,qn,qd,loss,seed,wt,ord,van⟩

end ProximityPrize.SubmissionBinaryLower.B6411BandCollarShear

namespace ProximityPrize.SubmissionBinaryLower.B6411BandCollarShear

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
    (regular f).card*Fintype.card (B6402RegularSystem.Tests 3936 s 303 J (T+s*H))+
    Fintype.card (ExceptionalRows (Fin (B6407LabelAlphabet.exceptions f).card) s (J+s) T H (fun _ => 80))+
    gradedCount wY (W f marks-f.WF) (s-1) q (T-H) (J-4) tau h
  let rhs := gradedCount wY (W f marks) s q T J tau h+
    (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H)))+
    Fintype.card (ExceptionalColumns (Fin (B6407LabelAlphabet.exceptions f).card) s (J+s) T H (fun _ => 80) (fun _ => 2))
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

end ProximityPrize.SubmissionBinaryLower.B6411BandCollarShear

namespace ProximityPrize.SubmissionBinaryLower.B6411BandCollarShear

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
  (rankKerD m 847 : ℤ)*(T+1)-q*localMoment m 847-
    ((rankKerD (m-k) 846:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 846)

def groupedPrimary (q T H n₀ n₁ n₃ nReg nFin : ℕ) : ℤ :=
  let c := primaryCost q T H 3633 2
  let a := primaryCost q T H 3633 1
  2097152*c+(n₀:ℤ)*(primaryCost q T H 3633 0-c)+n₁*(a-c)+
    n₃*(primaryCost q T H 3936 3-c)+nReg*(primaryCost q T H 3936 2-c)+
    nFin*(primaryCost q T H 3713 2-c)

theorem primary_grouped {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} (f : Model u₀ u₁ q) (T H : ℕ)
    (cap : ∀ i,f.k i≤3) :
    (∑ i,primaryCost q T H (primary f i marks) (f.k i)) =
      groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
        (regular f).card (B6407LabelAlphabet.exceptions f).card := by
  classical
  let c := primaryCost q T H 3633 2
  let a := primaryCost q T H 3633 1
  have term (i : I) :
      primaryCost q T H (primary f i marks) (f.k i) =
      c+(if f.k i=0 then primaryCost q T H 3633 0-c else 0)+
        (if f.k i=1 then a-c else 0)+(if f.k i=3 then primaryCost q T H 3936 3-c else 0)+
        (if i∈regular f then primaryCost q T H 3936 2-c else 0)+
        (if i∈B6407LabelAlphabet.exceptions f then primaryCost q T H 3713 2-c else 0) := by
    have hi := cap i
    interval_cases k : f.k i <;>
      simp [primary,regular,three,B6407LabelAlphabet.exceptions,k,c,a,base,regularDepth,finiteDepth] <;>
      split_ifs <;> simp_all [Finset.mem_filter,c,a]
  simp only [term,Finset.sum_add_distrib,←Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
    BinaryLargeGap.index_card,count,groupedPrimary]
  rfl

private theorem seed_delta (q T H m k : ℕ) (height : H≤T)
    (p : q*(847+2*m)≤T+1) (c : q*(846+2*(m-k))≤T-H+1) :
    (Fintype.card (Seeds m 847 q T):ℤ)-Fintype.card (Seeds (m-k) 846 q (T-H))=
      primaryCost q T H m k := by
  have a := seeds_exact m 847 q T p
  have b := seeds_exact (m-k) 846 q (T-H) c
  unfold primaryCost
  zify [height] at a b
  omega

theorem primary_rows_exact_at {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (T H : ℕ) (wide : 33500*q≤T)
    (height : H≤106*q) (cap : ∀ i,f.k i≤3) :
    ((∑ i,Fintype.card (Seeds (primary f i marks) 847 q T):ℕ):ℤ)-
      ((∑ i,Fintype.card (Seeds (primary f i marks-f.k i) 846 q (T-H)):ℕ):ℤ)=
      groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
        (regular f).card (B6407LabelAlphabet.exceptions f).card := by
  have room (m k : ℕ) (hm : m≤13792) :
      H≤T ∧ q*(847+2*m)≤T+1 ∧ q*(846+2*(m-k))≤T-H+1 := by
    have sub := Nat.sub_le m k
    rcases hq with rfl|rfl <;> omega
  have eq (i : I) : (Fintype.card (Seeds (primary f i marks) 847 q T):ℤ)-
      Fintype.card (Seeds (primary f i marks-f.k i) 846 q (T-H))=primaryCost q T H (primary f i marks) (f.k i) := by
    have upper : primary f i marks≤13792 := by unfold primary; split_ifs <;> decide
    obtain ⟨h,p,c⟩ := room (primary f i marks) (f.k i) upper
    exact seed_delta q T H _ _ h p c
  rw [←primary_grouped (marks:=marks) f T H cap]
  simp only [Nat.cast_sum,←Finset.sum_sub_distrib,eq]

theorem primary_rows_exact {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (H : ℕ) (height : H≤106*q) (cap : ∀ i,f.k i≤3) :
    let T := auxSeed q
    ((∑ i,Fintype.card (Seeds (primary f i marks) 847 q T):ℕ):ℤ)-
      ((∑ i,Fintype.card (Seeds (primary f i marks-f.k i) 846 q (T-H)):ℕ):ℤ)=
      groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
        (regular f).card (B6407LabelAlphabet.exceptions f).card :=
  primary_rows_exact_at hq f (auxSeed q) H (Nat.mul_le_mul_right q (by decide)) height cap

private def tailCoefficient (J i : ℕ) := (847+3*i+1)*(J+848+7*i)

private theorem tail_head : (∑ i∈Finset.range 80,2*(847+3*i+1))=154640 := by decide +kernel
private theorem tail_spectral (J : ℕ) :
    (∑ i∈Finset.range 80,tailCoefficient J i)=77320*J+87842200 := by
  have step (i : ℕ) : tailCoefficient J i = (847+3*i+1)*J+tailCoefficient 0 i := by
    unfold tailCoefficient
    ring
  have scale : (∑ i∈Finset.range 80,(847+3*i+1))=77320 := by decide +kernel
  have base : (∑ i∈Finset.range 80,tailCoefficient 0 i)=87842200 := by decide +kernel
  calc
    _ = ∑ i∈Finset.range 80,((847+3*i+1)*J+tailCoefficient 0 i) :=
      Finset.sum_congr rfl (fun i _ => step i)
    _ = _ := by rw [Finset.sum_add_distrib,←Finset.sum_mul,scale,base]

/-- The only tail rows in this plan are eighty degree-two remainders. -/
theorem tail_debt_at (n J T H : ℕ) (ht : H≤T) :
    (Fintype.card (ExceptionalRows (Fin n) 847 (J+847) T H (fun _ => 80)):ℤ)-
      Fintype.card (ExceptionalColumns (Fin n) 847 (J+847) T H (fun _ => 80) (fun _ => 2))≤
      n*(154640*((T:ℤ)+1)+(77320*(J:ℤ)+87842200)*H) := by
  have rr : Fintype.card (ExceptionalRows (Fin n) 847 (J+847) T H (fun _ => 80)) =
      n*(∑ i : Fin 80,(testBox 847 (J+847) T H i.val).card) := by
    simp only [ExceptionalRows,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  have cc : Fintype.card (ExceptionalColumns (Fin n) 847 (J+847) T H (fun _ => 80) (fun _ => 2)) =
      n*(∑ i : Fin 80,(auxBox 847 (J+847) T H 2 i.val).card) := by
    simp only [ExceptionalColumns,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  rw [rr,cc]
  simp only [Nat.cast_mul,Nat.cast_sum,←mul_sub,←Finset.sum_sub_distrib]
  apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg _)
  have eq (i : Fin 80) :
      (↑(testBox 847 (J+847) T H i.val).card:ℤ)-↑(auxBox 847 (J+847) T H 2 i.val).card≤
      ((2*(847+3*i.val+1):ℕ):ℤ)*((T:ℤ)+1)+tailCoefficient J i.val*H := by
    unfold testBox auxBox tailCoefficient
    rw [card_box,card_box]
    have h : H≤T+i.val*H := ht.trans (Nat.le_add_right ..)
    have w : 2≤J+847+5*i.val := by omega
    push_cast [Nat.cast_sub h,Nat.cast_sub w]
    nlinarith only [show (0:ℤ)≤(i:ℕ)*(H:ℤ) by positivity,show (0:ℤ)≤H by positivity]
  refine (Finset.sum_le_sum (fun i _ => eq i)).trans ?_
  rw [Finset.sum_add_distrib,←Finset.sum_mul,←Finset.sum_mul,←Nat.cast_sum,←Nat.cast_sum]
  rw [Fin.sum_univ_eq_sum_range (fun i => 2*(847+3*i+1)) 80,
      Fin.sum_univ_eq_sum_range (tailCoefficient J) 80,tail_head,tail_spectral]
  push_cast
  exact le_rfl

theorem tail_debt (n T H : ℕ) (_ht : H≤T) :
    (Fintype.card (ExceptionalRows (Fin n) 847 11251 T H (fun _ => 80)):ℤ)-
      Fintype.card (ExceptionalColumns (Fin n) 847 11251 T H (fun _ => 80) (fun _ => 2))≤
      n*(154640*((T:ℤ)+1)+892279480*H) := by
  simpa only [show 10404+847=11251 by decide,show (77320*((10404:ℕ):ℤ)+87842200)=892279480 by decide] using tail_debt_at n 10404 T H _ht

end ProximityPrize.SubmissionBinaryLower.B6411BandCollarShear

namespace ProximityPrize.SubmissionBinaryLower.B6411BandCollarShear

open B6407GradedShear B6401ContactKerD B6402LocalMoments
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 2800000

def affineWeight (n₀ n₁ E f : ℤ) : ℤ := 12035787347-606*(n₀+n₁+E)+160*f

def sourcePart (q h : ℕ) (W tau : ℤ) : ℤ :=
  let T : ℤ := 60000000*q
  (W+1)*((T+1)*8818238-q*49604794822-h*101453872)-
    (T+1)*52014343998157904+q*376569856804864947026+h*1151877710441932892-
    tau*((T+1)*101453872-q*1098517297168-h*42991212880)

def cofactorPart (q H h : ℕ) (W WF tau : ℤ) : ℤ :=
  let T : ℤ := 60000000*q
  (W-WF+2)*((T-H+1)*8804447-q*49505205881-h*101095167)-
    (T-H+1)*51909917534588094+q*375655994112370244514+h*1147328052319778073-
    tau*((T-H+1)*101095167-q*1094178400641-h*42788663841)

def affineDebt (q H : ℕ) (n₀ n₁ n₃ nReg f : ℤ) : ℤ :=
  let T : ℕ := 60000000*q
  let c := primaryCost q T H 3633 2
  let a := primaryCost q T H 3633 1
  2097152*c+n₀*(primaryCost q T H 3633 0-c)+n₁*(a-c)+
    n₃*(primaryCost q T H 3936 3-c)+nReg*(primaryCost q T H 3936 2-c)+
    f*(primaryCost q T H 3713 2-c)+
    nReg*1115646*((T:ℤ)+847*H+1)+f*(154640*((T:ℤ)+1)+892279480*H)

def rawMargin (q H h : ℕ) (t n₀ n₁ n₃ E f tau : ℤ) : ℤ :=
  let W := affineWeight n₀ n₁ E f
  sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau-
    2*affineDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) f

/-- Both spatial rooms and the three height-triangle vertex budgets. -/
def AffinePass (q : ℕ) (t n₀ n₁ n₃ E f tau : ℤ) : Prop :=
  (1048575*(10404+847)+847*tau≤affineWeight n₀ n₁ E f) ∧
  (1048575*(10404+847-5)+846*tau≤affineWeight n₀ n₁ E f-(t+5242874)) ∧
  0<rawMargin q (5*q) 0 t n₀ n₁ n₃ E f tau ∧
  0<rawMargin q (106*q) 0 t n₀ n₁ n₃ E f tau ∧
  0<rawMargin q (106*q) (101*q) t n₀ n₁ n₃ E f tau

theorem raw_margin_positive (q H h : ℕ) (hq : q=1 ∨ q=2)
    (lo : 5*q≤H) (hi : H≤106*q) (seed : h+5*q≤H)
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

end ProximityPrize.SubmissionBinaryLower.B6411BandCollarShear

namespace ProximityPrize.SubmissionBinaryLower.B6411BandCollarShear

open B6407BetaMarked (finiteOnes finiteOnes_spec)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6402HardFactor B6402MixedDegree B6402PrimarySystem
open B6407NativeLabelAssembly B6407GradedShear B6407MixedGradedShear
open B6407HomogeneousShear B6407ScaledShearPullback
open B6407MixedTotal (regular three)
open B6407GateOrdinary (count same_counts)
open B6407H16Total (exceptionalCount)
open B6407BetaMarked (charge_identity)
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

def AffinePassFor {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (tau : ℕ) (marks : Bool := true) : Prop :=
  AffinePass q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3)
    (exceptionalCount f) (B6407LabelAlphabet.exceptions f).card tau

private theorem weight_affine (r n₀ n₁ n₃ E f : ℕ) (part : n₀+n₁+n₃+r+E=2097152) :
    (sourceWeight r n₃ f:ℤ)=affineWeight n₀ n₁ E f := by
  have nz : 1≤2*(base*1481546+regularDepth*(r+n₃)+finiteDepth*f) :=
    (by decide : 1≤2*(base*1481546)).trans
      (Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
  unfold sourceWeight affineWeight
  push_cast [Nat.cast_sub nz]
  norm_num [base,regularDepth,finiteDepth]
  omega

private theorem widths_from_affine (q W WF tau : ℕ) (n₀ n₁ n₃ E f : ℤ)
    (w : (W:ℤ)=affineWeight n₀ n₁ E f)
    (pass : AffinePass q ((WF:ℤ)-5242874) n₀ n₁ n₃ E f tau) :
    1048575*11251+847*tau≤W ∧ 1048575*11246+846*tau≤W-WF := by
  obtain ⟨roomS,roomC,_⟩ := pass
  rw [← w] at roomS roomC
  omega

private theorem seed_room (q H h : ℕ) (hq : q=1 ∨ q=2) (height : H≤106*q) (bound : h+5*q≤H) :
    q*11251+h*847≤auxSeed q+1 ∧
    q*11246+h*846≤auxSeed q-H+1 ∧ H≤auxSeed q := by
  rcases hq with rfl|rfl <;> simp only [auxSeed] <;> omega

private theorem source_linear (q h W tau : ℕ) :
    rectangleDimension 1048575 W 847 q (auxSeed q) 10404 tau h 1=sourcePart q h W tau := by
  rw [rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
  rw [source_moments]
  norm_num [sourcePart,auxSeed]

private theorem cofactor_linear (q H h W WF tau : ℕ) (hWF : WF≤W) (hH : H≤auxSeed q) :
    rectangleDimension 1048575 (W-WF) 846 q (auxSeed q-H) 10400 tau h 2=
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
    (ww : W=affineWeight n₀ n₁ E f) (tw : WF=t+5242874) :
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
  let nF := (B6407LabelAlphabet.exceptions f).card
  let nE := exceptionalCount f
  let wt := W f marks
  have part : n₀+n₁+n₃+nR+nE=2097152 := profile_partition cap
  have intPart : (n₀:ℤ)+n₁+n₃+nR+nE=2097152 := by exact_mod_cast part
  have weight : (wt:ℤ)=affineWeight n₀ n₁ nE nF :=
    weight_affine nR n₀ n₁ n₃ nE nF part
  obtain ⟨sr,cr⟩ := widths_from_affine q wt f.WF tau n₀ n₁ n₃ nE nF weight pass
  have hW : f.WF≤wt := by omega
  have seed := (factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
  have Hhi : H≤106*q := height
  obtain ⟨sT,cT,hT⟩ := seed_room q H h hq Hhi seed
  have src := (rectangle_bounds 1048575 wt 847 q T 10404 tau h (by decide) (by simpa only [Nat.mul_comm tau] using sr) sT).1
  have cof := (rectangle_bounds 1048575 (wt-f.WF) 846 q (T-H) 10400 tau h (by decide) (by simpa only [Nat.mul_comm tau] using cr) cT).2
  rw [source_linear] at src
  rw [cofactor_linear _ _ _ _ _ _ hW hT] at cof
  have p := primary_rows_exact (marks:=marks) hq f H Hhi cap
  have ex := tail_debt nF T H hT
  have rr : (Fintype.card (B6402RegularSystem.Tests 3936 847 303 10404 (T+847*H)):ℤ)
      =1115646*((T:ℤ)+847*H+1) := by
    rw [B6402RegularSystem.card_tests 3936 847 303 10404 _ (by decide) (by decide)]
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
    show 847-1=846 by decide,show 10404-4=10400 by decide,
    show 10404+847=11251 by decide,Nat.cast_add,Nat.cast_mul]
  unfold affineDebt at positive
  unfold groupedPrimary at p
  dsimp only [T,H,h,tau,n₀,n₁,n₃,nR,nF,nE,wt,auxSeed] at src cof p ex rr positive ⊢
  rw [rr]
  linarith only [src,cof,p,ex,positive]

end ProximityPrize.SubmissionBinaryLower.B6411BandCollarShear

namespace ProximityPrize.SubmissionBinaryLower.B6411BandCollarShear
open B6401ContactKerD B6402LocalMoments
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500

private theorem extraRows0 :
    rankKerD 3713 847=10454926327 ∧ localMoment 3713 847=28944390772004 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem extraRows1 :
    rankKerD 3711 846=10432068912 ∧ localMoment 3711 846=28863504634076 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem localRows6998_6199 :
    rankKerD 3631 846=9963463432 ∧ localMoment 3631 846=27038181701036 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem localRows6999_6199 :
    rankKerD 3632 846=9969254127 ∧ localMoment 3632 846=27060508991173 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem localRows7000_6199 :
    rankKerD 3633 846=9975046515 ∧ localMoment 3633 846=27082848579262 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem localRows7000_6200 :
    rankKerD 3633 847=9985529967 ∧ localMoment 3633 847=27114919794564 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem localRows9497_6199 :
    rankKerD 3933 846=11789201865 ∧ localMoment 3933 846=34355367247362 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem localRows9498_6199 :
    rankKerD 3934 846=11795503846 ∧ localMoment 3934 846=34381562416089 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem localRows9500_6200 :
    rankKerD 3936 847=11820633408 ∧ localMoment 3936 847=34474748225388 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

/-- Coefficients of the exact finite LP margin at each of the height vertices. -/
def encodedCorner (q : ℕ) (corner : Fin 3) (t n₀ n₁ n₃ E f tau : ℤ) : ℤ :=
  if q=1 then
    ![-141792817291061842721+528217279576331*t+1389909081496938*n₀+694867247012220*n₁-622298307493786*n₃+28547918054*E+18916996881760*f-21518466938013*tau,
      -141734739454929949022+528216390327184*t+1389928809231442*n₀+694888144809100*n₁-622106154156900*n₃+50615435324*E+18784377983360*f-21528677549880*tau,
      -141764803933030384534+528206179715317*t+1389950764129672*n₀+694910099707330*n₁-622106154156900*n₃+72570333554*E+18778581310560*f-21508220096941*tau] corner
  else
    ![-283585632221419992899+1056434550348215*t+2779818139827710*n₀+1389734482443050*n₁-1244596604614902*n₃+57095836108*E+37833993448000*f-43036933517321*tau,
      -283469476549156205501+1056432771849921*t+2779857595296718*n₀+1389776278036810*n₁-1244212297941130*n₃+101230870648*E+37568755651200*f-43057354741055*tau,
      -283529605505357076525+1056412350626187*t+2779901505093178*n₀+1389820187833270*n₁-1244212297941130*n₃+145140667108*E+37557162305600*f-43016439835177*tau] corner

def cornerScale (_q : ℕ) (_corner : Fin 3) : ℤ := 1

attribute [local irreducible] rankKerD localMoment in
theorem raw_margin_eq_corner (q : ℕ) (hq : q=1 ∨ q=2) (corner : Fin 3) (t n₀ n₁ n₃ E f tau : ℤ) :
    rawMargin q (![5*q,106*q,106*q] corner) (![0,0,101*q] corner) t n₀ n₁ n₃ E f tau=
      cornerScale q corner*encodedCorner q corner t n₀ n₁ n₃ E f tau := by
  rcases hq with rfl|rfl <;> fin_cases corner <;>
    norm_num [rawMargin,sourcePart,cofactorPart,affineWeight,affineDebt,primaryCost,
      cornerScale,encodedCorner,extraRows0.1,extraRows0.2,extraRows1.1,extraRows1.2,
      localRows6998_6199.1, localRows6998_6199.2, localRows6999_6199.1, localRows6999_6199.2,
      localRows7000_6199.1, localRows7000_6199.2, localRows7000_6200.1, localRows7000_6200.2,
      localRows9497_6199.1, localRows9497_6199.2, localRows9498_6199.1, localRows9498_6199.2,
      localRows9500_6200.1, localRows9500_6200.2] <;> ring

theorem corner_scale_pos (q : ℕ) (hq : q=1 ∨ q=2) (corner : Fin 3) :
    0<cornerScale q corner := by
  rcases hq with rfl|rfl <;> fin_cases corner <;> decide +kernel

/-- Integer failure conditions in the same order as the two room
and three margin tests. -/
theorem affine_failure (q : ℕ) (hq : q=1 ∨ q=2) (t n₀ n₁ n₃ E f tau : ℤ) :
    ¬AffinePass q t n₀ n₁ n₃ E f tau ↔
      affineWeight n₀ n₁ E f < 11797517325+847*tau ∨
      affineWeight n₀ n₁ E f-(t+5242874) < 11792274450+846*tau ∨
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
    show (1048575:ℤ)*(10404+847)=11797517325 by decide,
    show (1048575:ℤ)*(10404+847-5)=11792274450 by decide]

end ProximityPrize.SubmissionBinaryLower.B6411BandCollarShear

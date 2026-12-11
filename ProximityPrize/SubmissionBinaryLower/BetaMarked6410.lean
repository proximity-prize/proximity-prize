import ProximityPrize.SubmissionBinaryLower.GradedShearAffineMoments6407
import ProximityPrize.SubmissionBinaryLower.BetaMarkedProfile6407
import ProximityPrize.SubmissionBinaryLower.BetaMarkedRows6407
import ProximityPrize.SubmissionBinaryLower.BetaMarkedCapture6407
import ProximityPrize.SubmissionBinaryLower.NativeDenominatorProtocol6407
import ProximityPrize.SubmissionBinaryLower.H16TotalNativeFailure6407
import ProximityPrize.SubmissionBinaryLower.B6410AffineMomentRanges
import ProximityPrize.SubmissionBinaryLower.H16Total6411Moments

set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6410BetaMarked.Long
open B6407GradedShear
open scoped BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 2500000

open B6407HomogeneousShear (cut)
open B6407TotalDegree (diagonalTop)

private theorem source_momentsPrefix2701 : affineMoments 1048575 2700 9093 2701 = ![3649051,6568291800,0,6887343290039100,13948591998151687275,0,0,0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem source_momentsPrefix9093 : affineMoments 1048575 2700 9093 9093 = ![20910647,108351294212,0,113614431745362000,704892119642581982475,0,0,0] := by
  apply extendPairReceipt 1048575 2700 9093 2701 3196 0 2700 0 2701 0 0 (by decide) _ _ source_momentsPrefix2701
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem source_momentsPrefix9094 : affineMoments 1048575 2700 9093 9094 = ![20913347,108375845312,0,113640175411400850,705126206797873245525,0,0,0] := by
  rw [show 9094=9093+1 by decide, momentsNext, source_momentsPrefix9093]
  decide +kernel

private theorem source_momentsPrefix11794 : affineMoments 1048575 2700 9093 11794 = ![24558347,144802152362,3282322050,151835883765354150,1088382944665671415950,35943161805300813525,34278109292700,4431954892050] := by
  apply extendPairReceipt 1048575 2700 9093 9094 1350 1 2700 2 2698 2 (-2) (by decide) _ _ source_momentsPrefix9094
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem source_moments : affineMoments 1048575 2700 9093 11794 = ![24558347,144802152362,3282322050,151835883765354150,1088382944665671415950,35943161805300813525,34278109292700,4431954892050] := source_momentsPrefix11794

private theorem cofactor_momentsPrefix2700 : affineMoments 1048575 2699 9089 2700 = ![3646350,6560999100,0,6879696350782950,13927945262160082275,0,0,0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem cofactor_momentsPrefix9090 : affineMoments 1048575 2699 9089 9090 = ![20896155,108239976270,0,113497706562515505,703934428002240585195,0,0,0] := by
  apply extendPairReceipt 1048575 2699 9089 2700 3195 0 2699 0 2700 0 0 (by decide) _ _ cofactor_momentsPrefix2700
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactor_momentsPrefix11788 : affineMoments 1048575 2699 9089 11788 = ![24538455,144623518020,3278677050,151648572299309955,1086575423090252359770,35887776406287018525,34225289600400,4425393892950] := by
  apply extendPairReceipt 1048575 2699 9089 9090 1349 1 2698 2 2698 2 (-2) (by decide) _ _ cofactor_momentsPrefix9090
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactor_momentsPrefix11789 : affineMoments 1048575 2699 9089 11789 = ![24538455,144623518020,3278677050,151648572299309955,1086575423090252359770,35887776406287018525,34225289600400,4425393892950] := by
  rw [show 11789=11788+1 by decide, momentsNext, cofactor_momentsPrefix11788]
  decide +kernel

theorem cofactor_moments : affineMoments 1048575 2699 9089 11789 = ![24538455,144623518020,3278677050,151648572299309955,1086575423090252359770,35887776406287018525,34225289600400,4425393892950] := cofactor_momentsPrefix11789

end ProximityPrize.SubmissionBinaryLower.B6410BetaMarked.Long

namespace ProximityPrize.SubmissionBinaryLower.B6410BetaMarked.Long

open P64Caps.Weighted B6407IntFarkas
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

abbrev base : ℕ := 3000
abbrev slopeCap : ℕ := 2700
abbrev regularDepth : ℕ := 1050
abbrev finiteDepth : ℕ := 0
abbrev ordinateCap : ℕ := 9093
abbrev priceDegree : ℕ := 19893
abbrev priceWeight : ℕ := 21051976199
abbrev priceGap : ℕ := 59397299
abbrev auxSeed (q : ℕ) := 1400000000*q
abbrev priceSeed (q : ℕ) := 1400286200*q
abbrev priceBudget (q : ℕ) := 4949999000000000000*q

def priceWitness (q : ℕ) : CapWitness :=
  ⟨true,276,158656513,8492,1462,431991,3487563689,2323644358*q,0,0⟩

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
  2*(base*1482028+regularDepth*(nReg+nThree)+finiteDepth*nFinite)-1

theorem cleaned_weight {W WF nReg nThree nFinite : ℕ}
    (wf : WF≤5540540) (three : nThree≤15000) (finite : nFinite≤90001)
    (raw : W+2*regularDepth*nReg≤sourceWeight nReg nThree nFinite+slopeCap*(WF-1048574)) :
    W≤priceWeight := by
  have raw' := raw.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left slopeCap (Nat.sub_le_sub_right wf 1048574))
    (sourceWeight nReg nThree nFinite))
  have pos : 1≤2*(base*1482028+regularDepth*(nReg+nThree)+finiteDepth*nFinite) := by
    exact (by decide : 1≤2*(base*1482028)).trans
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
    (wf : 1048574≤WF) (_finite : nFinite≤90001)
    (gap : G<22000) (rootGap : G=(WF:ℤ)-1048574-charge)
    (order : (2*base:ℤ)*fits+2*regularDepth*nThree+2*finiteDepth*fitFinite+slopeCap*charge≤lineSum) :
    (W:ℤ)-lineSum+2*base*(fits-1482028)≤priceGap := by
  have sp : 1≤2*(base*1482028+regularDepth*(nReg+nThree)+finiteDepth*nFinite) := by
    exact (by decide : 1≤2*(base*1482028)).trans
      (Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
  unfold sourceWeight at raw
  zify [sp,wf] at raw
  norm_num [base,regularDepth,finiteDepth,slopeCap,priceGap] at raw order ⊢
  linarith only [raw, gap, rootGap, order]

end ProximityPrize.SubmissionBinaryLower.B6410BetaMarked.Long

namespace ProximityPrize.SubmissionBinaryLower.B6410BetaMarked.Long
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
    (if i∈finiteOnes f marks then finiteDepth else 0)

noncomputable def missed {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) (marks : Bool := true) :=
  (if i∈regular f then regularDepth else 0)+(if i∈finiteOnes f marks then finiteDepth else 0)

noncomputable def W {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (marks : Bool := true) : ℕ :=
  sourceWeight (regular f).card (three f).card (finiteOnes f marks).card

private theorem abstract_load {J : Type} [Fintype J] [DecidableEq J]
    (R F B A : Finset J) (all : B⊆A) (many : 1482028≤A.card) :
    sourceWeight R.card B.card F.card <
      ∑ i,if i∈A then 2*(3000+(if i∈R then 1050 else 0)+(if i∈B then 1050 else 0)+(if i∈F then 0 else 0))
        else 2*((if i∈R then 1050 else 0)+(if i∈F then 0 else 0)) := by
  have h (i : J) :
      (if i∈A then 2*(3000+(if i∈R then 1050 else 0)+(if i∈B then 1050 else 0)+(if i∈F then 0 else 0))
        else 2*((if i∈R then 1050 else 0)+(if i∈F then 0 else 0))) =
      ((if i∈A then 2*3000 else 0)+(if i∈R then 2*1050 else 0)+(if i∈B then 2*1050 else 0)+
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
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az) (many : 1482028≤Az.card) :
    W f marks<∑ i,if i∈Az then 2*primary f i marks else 2*missed f i marks :=
  abstract_load (regular f) (finiteOnes f marks) (three f) Az (all_three_fits d)
    many

theorem order_at (k r t b l : ℕ) (hk : k≤3)
    (eq : resultantOrder (3000+r+t+b) k 2700≤l+2*r) :
    (2*3000:ℤ)+2*t+2*b+2700*(2*(k:ℤ)-1)≤l := by
  interval_cases k <;> simp [resultantOrder] at eq <;> omega

open B6407BetaMarked (charge_identity)

theorem order_sum {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} {f : Model u₀ u₁ q}
    {Az : Finset I} (forced : three f⊆Az) (cap : ∀ i,f.k i≤3)
    (L : I→ℕ) (low : ∀ i,resultantOrder (primary f i marks) (f.k i) slopeCap≤
      L i+(if i∈regular f then 2*regularDepth else 0)) :
    (2*base:ℤ)*Az.card+2*regularDepth*(three f).card+
      2*finiteDepth*(Az∩finiteOnes f marks).card+slopeCap*(∑ i∈Az,(2*(f.k i:ℤ)-1))≤
      ∑ i∈Az,(L i:ℤ) := by
  have site (i : I) :
      (2*base:ℤ)+(if i∈three f then (2*regularDepth:ℤ) else 0)+
        (if i∈finiteOnes f marks then (2*finiteDepth:ℤ) else 0)+slopeCap*(2*(f.k i:ℤ)-1)≤L i := by
    have h := order_at (f.k i) (if i∈regular f then regularDepth else 0)
      (if i∈three f then regularDepth else 0) (if i∈finiteOnes f marks then finiteDepth else 0) (L i) (cap i) (by simpa only [primary,base,slopeCap,mul_ite,mul_zero] using low i)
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

end ProximityPrize.SubmissionBinaryLower.B6410BetaMarked.Long

namespace ProximityPrize.SubmissionBinaryLower.B6410BetaMarked.Long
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
    (regular f).card*Fintype.card (B6402RegularSystem.Tests 4050 s 1050 J (T+s*H))+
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
      evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0 ∧ primary f i marks=4050 ∧ missed f i marks=1050 := by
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
    (h : ∀ i,m i=4050) :
    (∑ i,Fintype.card (B6402RegularSystem.Tests (m i) s 1050 J T)) =
      Fintype.card R*Fintype.card (B6402RegularSystem.Tests 4050 s 1050 J T) := by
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
  obtain ⟨r,rmem,ronto⟩ := enum (regular f)
  obtain ⟨e,emem,eonto⟩ := enum (finiteOnes f marks)
  choose L Ln Lb Lf using fun i => finite_tail f height (e i) (emem i)
  have htot (a b : ℕ) (h : a = b) :
      Fintype.card (GradedSlots wY (W f marks-a) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (seedDegree d)) =
      Fintype.card (GradedSlots wY (W f marks-b) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (seedDegree d)) := by
    subst h; rfl
  have budget :
      (∑ i,Fintype.card (Seeds (primary f i marks) s q T))+
        (∑ j,Fintype.card (B6402RegularSystem.Tests (primary f (r j) marks) s 1050 J (T+s*H)))+
        Fintype.card (ExceptionalRows (Fin (finiteOnes f marks).card) s (J+s) T H (fun _ => 0))+
        Fintype.card (GradedSlots wY (W f marks-wdeg wY f.F) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (seedDegree d)) <
      Fintype.card (GradedSlots wY (W f marks) s q T J d.natDegree (seedDegree d))+
        (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H)))+
        Fintype.card (ExceptionalColumns (Fin (finiteOnes f marks).card) s (J+s) T H (fun _ => 0) (fun _ => 4)) := by
    rw [tests_const _ s J _ (fun i => (regular_site (marks:=marks) f _ (rmem i)).2.2.1),Fintype.card_fin,htot _ _ f.fw]
    exact surplus
  have cover (i : I) (hi : i∈regular f) : ∃ j, r j=i ∧ (1050:ℕ)=regularDepth := by
    obtain ⟨j,hj⟩ := ronto i hi
    exact ⟨j,hj,rfl⟩
  have mark (i : I) (non : missed f i marks≠0) :
      (∃ j,r j=i ∧ 1050=missed f i marks) ∨ (∃ j,e j=i ∧ 0=missed f i marks) := by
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
    (fun _ => 1050) (fun _ => 0) (fun _ => 1) cover mark f.fc f.F f.eq height f.irreducible f.slope f.invariant
    f.fw.le wf f.quartic f.ord f.degree f.lifted f.exactOrd (B6407HybridP64.linePow_natDegree_le u₀ u₁ q)
    d red.1 red.2.1 cd (fun i => (regular_site (marks:=marks) f _ (rmem i)).1) (fun i => (regular_site (marks:=marks) f _ (rmem i)).2.1)
    L (fun _ => 4) (fun _ => room) Ln (fun _ => by decide) Lb Lf budget
  rw [Fintype.card_fin] at loss
  exact ⟨Q,E,qn,qd,loss,seed,wt,ord,van⟩

end ProximityPrize.SubmissionBinaryLower.B6410BetaMarked.Long

namespace ProximityPrize.SubmissionBinaryLower.B6410BetaMarked.Long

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
    (regular f).card*Fintype.card (B6402RegularSystem.Tests 4050 s 1050 J (T+s*H))+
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

end ProximityPrize.SubmissionBinaryLower.B6410BetaMarked.Long

namespace ProximityPrize.SubmissionBinaryLower.B6410BetaMarked.Long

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
  (rankKerD m 2700 : ℤ)*(T+1)-q*localMoment m 2700-
    ((rankKerD (m-k) 2699:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 2699)

def groupedPrimary (q T H n₀ n₁ n₃ nReg nFin : ℕ) : ℤ :=
  let c := primaryCost q T H 3000 2
  let a := primaryCost q T H 3000 1
  2097152*c+(n₀:ℤ)*(primaryCost q T H 3000 0-c)+n₁*(a-c)+
    n₃*(primaryCost q T H 4050 3-c)+nReg*(primaryCost q T H 4050 2-c)+
    nFin*(primaryCost q T H 3000 1-a)

theorem primary_grouped {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} (f : Model u₀ u₁ q) (T H : ℕ)
    (cap : ∀ i,f.k i≤3) :
    (∑ i,primaryCost q T H (primary f i marks) (f.k i)) =
      groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
        (regular f).card (finiteOnes f marks).card := by
  let c := primaryCost q T H 3000 2
  let a := primaryCost q T H 3000 1
  have term (i : I) :
      primaryCost q T H (primary f i marks) (f.k i) =
      c+(if f.k i=0 then primaryCost q T H 3000 0-c else 0)+
        (if f.k i=1 then a-c else 0)+(if f.k i=3 then primaryCost q T H 4050 3-c else 0)+
        (if i∈regular f then primaryCost q T H 4050 2-c else 0)+
        (if i∈finiteOnes f marks then primaryCost q T H 3000 1-a else 0) := by
    have hi := cap i
    interval_cases k : f.k i <;>
      simp [primary,regular,three,finiteOnes,k,c,a,base,regularDepth,finiteDepth] <;>
      split_ifs <;> simp_all [Finset.mem_filter]
  simp only [term,Finset.sum_add_distrib,←Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
    BinaryLargeGap.index_card,count,groupedPrimary]
  rfl

private theorem seed_delta (q T H m k : ℕ) (height : H≤T)
    (p : q*(2700+2*m)≤T+1) (c : q*(2699+2*(m-k))≤T-H+1) :
    (Fintype.card (Seeds m 2700 q T):ℤ)-Fintype.card (Seeds (m-k) 2699 q (T-H))=
      primaryCost q T H m k := by
  have a := seeds_exact m 2700 q T p
  have b := seeds_exact (m-k) 2699 q (T-H) c
  unfold primaryCost
  zify [height] at a b
  omega

theorem primary_rows_exact_at {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (T H : ℕ) (wide : 15000*q≤T)
    (height : H≤106*q) (cap : ∀ i,f.k i≤3) :
    ((∑ i,Fintype.card (Seeds (primary f i marks) 2700 q T):ℕ):ℤ)-
      ((∑ i,Fintype.card (Seeds (primary f i marks-f.k i) 2699 q (T-H)):ℕ):ℤ)=
      groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
        (regular f).card (finiteOnes f marks).card := by
  have room (m k : ℕ) (hm : m≤6000) :
      H≤T ∧ q*(2700+2*m)≤T+1 ∧ q*(2699+2*(m-k))≤T-H+1 := by
    have sub := Nat.sub_le m k
    rcases hq with rfl|rfl <;> omega
  have eq (i : I) : (Fintype.card (Seeds (primary f i marks) 2700 q T):ℤ)-
      Fintype.card (Seeds (primary f i marks-f.k i) 2699 q (T-H))=primaryCost q T H (primary f i marks) (f.k i) := by
    have upper : primary f i marks≤6000 := by unfold primary; split_ifs <;> decide
    obtain ⟨h,p,c⟩ := room (primary f i marks) (f.k i) upper
    exact seed_delta q T H _ _ h p c
  rw [←primary_grouped (marks:=marks) f T H cap]
  simp only [Nat.cast_sum,←Finset.sum_sub_distrib,eq]

theorem primary_rows_exact {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (H : ℕ) (height : H≤106*q) (cap : ∀ i,f.k i≤3) :
    let T := auxSeed q
    ((∑ i,Fintype.card (Seeds (primary f i marks) 2700 q T):ℕ):ℤ)-
      ((∑ i,Fintype.card (Seeds (primary f i marks-f.k i) 2699 q (T-H)):ℕ):ℤ)=
      groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
        (regular f).card (finiteOnes f marks).card :=
  primary_rows_exact_at hq f (auxSeed q) H (Nat.mul_le_mul_right q (by decide)) height cap

theorem tail_debt (n T H : ℕ) (_ht : H≤T) :
    (Fintype.card (ExceptionalRows (Fin n) 2700 11793 T H (fun _ => 0)):ℤ)-
      Fintype.card (ExceptionalColumns (Fin n) 2700 11793 T H (fun _ => 0) (fun _ => 4))≤
      n*(0*((T:ℤ)+1)+0*H) := by
  simp [ExceptionalRows,ExceptionalColumns,Fintype.card_sigma]

end ProximityPrize.SubmissionBinaryLower.B6410BetaMarked.Long

namespace ProximityPrize.SubmissionBinaryLower.B6410BetaMarked.Long

open B6407GradedShear B6401ContactKerD B6402LocalMoments
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 2800000

def affineWeight (n₀ n₁ E f : ℤ) : ℤ := 13296187199-2100*(n₀+n₁+E)+0*f

def sourcePart (q h : ℕ) (W tau : ℤ) : ℤ :=
  let T : ℤ := 1400000000*q
  (W+1)*((T+1)*24558347-q*144802152362-h*3282322050)-
    (T+1)*151835883765354150+q*1088382944665671415950+h*35943161805300813525-
    tau*((T+1)*3282322050-q*34278109292700-h*4431954892050)

def cofactorPart (q H h : ℕ) (W WF tau : ℤ) : ℤ :=
  let T : ℤ := 1400000000*q
  (W-WF+2)*((T-H+1)*24538455-q*144623518020-h*3278677050)-
    (T-H+1)*151648572299309955+q*1086575423090252359770+h*35887776406287018525-
    tau*((T-H+1)*3278677050-q*34225289600400-h*4425393892950)

def affineDebt (q H : ℕ) (n₀ n₁ n₃ nReg f : ℤ) : ℤ :=
  let T : ℕ := 1400000000*q
  let c := primaryCost q T H 3000 2
  let a := primaryCost q T H 3000 1
  2097152*c+n₀*(primaryCost q T H 3000 0-c)+n₁*(a-c)+
    n₃*(primaryCost q T H 4050 3-c)+nReg*(primaryCost q T H 4050 2-c)+
    f*(primaryCost q T H 3000 1-a)+
    nReg*4980150*((T:ℤ)+2700*H+1)+f*(0*((T:ℤ)+1)+0*H)

def rawMargin (q H h : ℕ) (t n₀ n₁ n₃ E f tau : ℤ) : ℤ :=
  let W := affineWeight n₀ n₁ E f
  sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau-
    2*affineDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) f

/-- Both spatial rooms and the three height-triangle vertex budgets. -/
def AffinePass (q : ℕ) (t n₀ n₁ n₃ E f tau : ℤ) : Prop :=
  (1048575*(9093+2700)+2700*tau≤affineWeight n₀ n₁ E f) ∧
  (1048575*(9093+2700-5)+2699*tau≤affineWeight n₀ n₁ E f-(t+5242874)) ∧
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
    linarith only [eq, left, ap, bp, cp]
  · have ap := mul_nonneg a p₀.le
    have bp := mul_pos e p₁
    have cp := mul_nonneg c p₂.le
    linarith only [eq, left, ap, bp, cp]
  · have ap := mul_nonneg a p₀.le
    have bp := mul_nonneg b p₁.le
    have cp := mul_pos e p₂
    linarith only [eq, left, ap, bp, cp]

end ProximityPrize.SubmissionBinaryLower.B6410BetaMarked.Long

namespace ProximityPrize.SubmissionBinaryLower.B6410BetaMarked.Long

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
    (exceptionalCount f) (finiteOnes f marks).card tau

private theorem weight_affine (r n₀ n₁ n₃ E f : ℕ) (part : n₀+n₁+n₃+r+E=2097152) :
    (sourceWeight r n₃ f:ℤ)=affineWeight n₀ n₁ E f := by
  have nz : 1≤2*(base*1482028+regularDepth*(r+n₃)+finiteDepth*f) :=
    (by decide : 1≤2*(base*1482028)).trans
      (Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
  have hpart : (n₀:ℤ)+(n₁:ℤ)+(n₃:ℤ)+(r:ℤ)+(E:ℤ)=2097152 := by exact_mod_cast part
  unfold sourceWeight affineWeight
  rw [Nat.cast_sub nz]
  norm_num [base,regularDepth,finiteDepth,Nat.cast_mul,Nat.cast_add]
  linarith only [hpart]

private theorem widths_from_affine (q W WF tau : ℕ) (n₀ n₁ n₃ E f : ℤ)
    (w : (W:ℤ)=affineWeight n₀ n₁ E f)
    (pass : AffinePass q ((WF:ℤ)-5242874) n₀ n₁ n₃ E f tau) :
    1048575*11793+2700*tau≤W ∧ 1048575*11788+2699*tau≤W-WF := by
  obtain ⟨roomS,roomC,_⟩ := pass
  rw [← w] at roomS roomC
  have hS : (1048575:ℤ)*11793+2700*(tau:ℤ)≤(W:ℤ) := by linarith only [roomS]
  have hC : (1048575:ℤ)*11788+2699*(tau:ℤ)≤(W:ℤ)-(WF:ℤ) := by linarith only [roomC]
  have hWF : WF ≤ W := by
    have : (WF:ℤ) ≤ (W:ℤ) := by linarith only [hC]
    exact_mod_cast this
  refine ⟨by exact_mod_cast hS, ?_⟩
  have hC' : ((1048575*11788+2699*tau:ℕ):ℤ) ≤ ((W-WF:ℕ):ℤ) := by
    rw [Nat.cast_sub hWF]; push_cast; linarith only [hC]
  exact_mod_cast hC'

private theorem seed_room (q H h : ℕ) (hq : q=1 ∨ q=2) (height : H≤106*q) (bound : h+5*q≤H) :
    q*11793+h*2700≤auxSeed q+1 ∧
    q*11788+h*2699≤auxSeed q-H+1 ∧ H≤auxSeed q := by
  rcases hq with rfl|rfl <;> simp only [auxSeed] <;> omega

private theorem source_linear (q h W tau : ℕ) :
    rectangleDimension 1048575 W 2700 q (auxSeed q) 9093 tau h 1=sourcePart q h W tau := by
  rw [rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
  rw [source_moments]
  norm_num [sourcePart,auxSeed]

private theorem cofactor_linear (q H h W WF tau : ℕ) (hWF : WF≤W) (hH : H≤auxSeed q) :
    rectangleDimension 1048575 (W-WF) 2699 q (auxSeed q-H) 9089 tau h 2=
      cofactorPart q H h W WF tau := by
  rw [rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
  rw [cofactor_moments]
  norm_num [cofactorPart,auxSeed,Nat.cast_sub hWF,Nat.cast_sub hH]

private theorem profile_partition {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    (cap : ∀ i,f.k i≤3) :
    count f.k 0+count f.k 1+count f.k 3+(regular f).card+exceptionalCount f=2097152 := by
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

private theorem reg_fee_cast (nR T H : ℕ) :
    ((nR * Fintype.card (B6402RegularSystem.Tests 4050 2700 1050 9093 (T + 2700 * H)) : ℕ) : ℤ) =
      (nR : ℤ) * 4980150 * ((T : ℤ) + 2700 * (H : ℤ) + 1) := by
  rw [B6402RegularSystem.card_tests 4050 2700 1050 9093 _ (by decide) (by decide)]
  norm_num [B6402InterpolationPrice.regularCost, Nat.cast_mul, Nat.cast_add]
  ring

theorem surplus_of_affine {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} (hq : q=1 ∨ q=2) (f : Model u₀ u₁ q)
    (wfLo : 5242874≤f.WF) (height : mixed q f.F≤106*q)
    (cap : ∀ i,f.k i≤3)
    (d : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) d)
    (pass : AffinePassFor f d.natDegree marks) : NativeSurplus f d marks := by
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
  have weight : (wt:ℤ)=affineWeight n₀ n₁ nE nF :=
    weight_affine nR n₀ n₁ n₃ nE nF part
  obtain ⟨sr,cr⟩ := widths_from_affine q wt f.WF tau n₀ n₁ n₃ nE nF weight pass
  have hW : f.WF≤wt := by
    have hcr : (1048575:ℤ)*11788+2699*(tau:ℤ)≤(wt:ℤ)-(f.WF:ℤ) := by
      obtain ⟨_, rc, _⟩ := pass; rw [← weight] at rc; linarith only [rc]
    have : (f.WF:ℤ) ≤ (wt:ℤ) := by linarith only [hcr]
    exact_mod_cast this
  have seed := (factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
  have Hhi : H≤106*q := height
  obtain ⟨sT,cT,hT⟩ := seed_room q H h hq Hhi seed
  have src := (rectangle_bounds 1048575 wt 2700 q T 9093 tau h (by decide) (by simpa only [Nat.mul_comm tau] using sr) sT).1
  have cof := (rectangle_bounds 1048575 (wt-f.WF) 2699 q (T-H) 9089 tau h (by decide) (by simpa only [Nat.mul_comm tau] using cr) cT).2
  rw [source_linear] at src
  rw [cofactor_linear _ _ _ _ _ _ hW hT] at cof
  have p := primary_rows_exact (marks:=marks) hq f H Hhi cap
  have ex := tail_debt nF T H hT
  have rr := reg_fee_cast nR T H
  have positive := raw_margin_positive q H h hq (by omega) Hhi seed t n₀ n₁ n₃ nE nF tau
    pass
  rw [←total_linear (wt:ℤ) f.WF q H h t n₀ n₁ n₃ nR nE nF tau intPart weight
    (by dsimp [t]; ring)] at positive
  apply (surplus_iff_positive f d).mpr
  unfold marginAtWith
  simp only [slopeCap,ordinateCap,show wY=1048575 from rfl,
    show 2700-1=2699 by decide,show 9093-4=9089 by decide,
    show 9093+2700=11793 by decide,Nat.cast_add]
  unfold affineDebt at positive
  unfold groupedPrimary at p
  dsimp only [T,H,h,tau,n₀,n₁,n₃,nR,nF,nE,wt,auxSeed] at src cof p ex rr positive ⊢
  rw [rr]
  linarith only [src,cof,p,ex,positive]

end ProximityPrize.SubmissionBinaryLower.B6410BetaMarked.Long

namespace ProximityPrize.SubmissionBinaryLower.B6410BetaMarked.Long
open B6401ContactKerD B6402LocalMoments B6411H16Moments
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500

private theorem localRows2998_2699 :
    rankKerD 2998 2699=16624403099 ∧ localMoment 2998 2699=50714221131477 :=
  closed_rank_local_receipt 2998 2699 16624403099 50714221131477 (by decide) (by decide)

private theorem localRows2999_2699 :
    rankKerD 2999 2699=16636951050 ∧ localMoment 2999 2699=50762767194925 :=
  closed_rank_local_receipt 2999 2699 16636951050 50762767194925 (by decide) (by decide)

private theorem localRows3000_2699 :
    rankKerD 3000 2699=16649504400 ∧ localMoment 3000 2699=50811345641575 :=
  closed_rank_local_receipt 3000 2699 16649504400 50811345641575 (by decide) (by decide)

private theorem localRows3000_2700 :
    rankKerD 3000 2700=16654051050 ∧ localMoment 3000 2700=50832630595475 :=
  closed_rank_local_receipt 3000 2700 16654051050 50832630595475 (by decide) (by decide)

private theorem localRows4047_2699 :
    rankKerD 4047 2699=32754904422 ∧ localMoment 4047 2699=121510765736333 :=
  closed_rank_local_receipt 4047 2699 32754904422 121510765736333 (by decide) (by decide)

private theorem localRows4048_2699 :
    rankKerD 4048 2699=32773115924 ∧ localMoment 4048 2699=121599217180127 :=
  closed_rank_local_receipt 4048 2699 32773115924 121599217180127 (by decide) (by decide)

private theorem localRows4050_2700 :
    rankKerD 4050 2700=32818670325 ∧ localMoment 4050 2700=121823825747625 :=
  closed_rank_local_receipt 4050 2700 32818670325 121823825747625 (by decide) (by decide)

/-- Coefficients of the exact finite LP margin at each of the height vertices. -/
def encodedCorner (q : ℕ) (corner : Fin 3) (t n₀ n₁ n₃ E f tau : ℤ) : ℤ :=
  if q=1 then
    ![
      -4290523857960002922351+17176846139164080*t+35141824690740673*n₀+17567183319400723*n₁-18523737038705048*n₃+100515655975*E+0*f-2551481788668975*tau,
      -8583003889425852383368+34353689799944205*t+70284417918513694*n₀+35135137711610494*n₁-37044754224876692*n₃+974638807100*E+0*f-5103294723720000*tau,
      -8584041047387700718018+34353358653562155*t+70285191023013694*n₀+35135910816110494*n₁-37044754224876692*n₃+1747743307100*E+0*f-5102632062810900*tau] corner
  else
    ![
      -17162095425711035211320+68707384532117865*t+140567298712760090*n₀+70268733252506990*n₁-74094948128357488*n₃+402062623900*E+0*f-10205927151030900*tau,
      -17166007772722728288652+68707379575349955*t+140568835786824786*n₀+70270275398125086*n₁-74089508423290680*n₃+1949277614200*E+0*f-10206589443795000*tau,
      -17168082088646424957952+68706717282585855*t+140570381995824786*n₀+70271821607125086*n₁-74089508423290680*n₃+3495486614200*E+0*f-10205264121976800*tau] corner

def cornerScale (q : ℕ) (corner : Fin 3) : ℤ :=
  if q=1 then ![2,1,1] corner else ![1,1,1] corner

attribute [local irreducible] rankKerD localMoment in
theorem raw_margin_eq_corner (q : ℕ) (hq : q=1 ∨ q=2) (corner : Fin 3) (t n₀ n₁ n₃ E f tau : ℤ) :
    rawMargin q (![5*q,106*q,106*q] corner) (![0,0,101*q] corner) t n₀ n₁ n₃ E f tau=
      cornerScale q corner*encodedCorner q corner t n₀ n₁ n₃ E f tau := by
  rcases hq with rfl|rfl <;> fin_cases corner <;>
    norm_num [rawMargin,sourcePart,cofactorPart,affineWeight,affineDebt,primaryCost,
      cornerScale,encodedCorner,
      localRows2998_2699.1, localRows2998_2699.2, localRows2999_2699.1, localRows2999_2699.2,
      localRows3000_2699.1, localRows3000_2699.2, localRows3000_2700.1, localRows3000_2700.2,
      localRows4047_2699.1, localRows4047_2699.2, localRows4048_2699.1, localRows4048_2699.2,
      localRows4050_2700.1, localRows4050_2700.2] <;> ring

theorem corner_scale_pos (q : ℕ) (hq : q=1 ∨ q=2) (corner : Fin 3) :
    0<cornerScale q corner := by
  rcases hq with rfl|rfl <;> fin_cases corner <;> decide +kernel

/-- Integer failure conditions in the same order as the two room
and three margin tests. -/
theorem affine_failure (q : ℕ) (hq : q=1 ∨ q=2) (t n₀ n₁ n₃ E f tau : ℤ) :
    ¬AffinePass q t n₀ n₁ n₃ E f tau ↔
      affineWeight n₀ n₁ E f < 12365844975+2700*tau ∨
      affineWeight n₀ n₁ E f-(t+5242874) < 12360602100+2699*tau ∨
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
    show (1048575:ℤ)*(9093+2700)=12365844975 by decide,
    show (1048575:ℤ)*(9093+2700-5)=12360602100 by decide]

/-- All 6 `(q, corner)` margin failures imply the single conservative integer failure row
`betamarked_row_1e6` used across `PureRegular`, `J0`, and `PM0..PM3`. -/
theorem conservative_of_encodedCorner (q : ℕ) (hq : q=1 ∨ q=2) (corner : Fin 3)
    {t n₀ n₁ n₃ E f tau : ℤ}
    (hn0 : 0≤n₀) (hn1 : 0≤n₁) (hn3 : 0≤n₃) (hE : 0≤E) (htau : 0≤tau)
    (hfail : encodedCorner q corner t n₀ n₁ n₃ E f tau≤0) :
    -249874870576+1000000*t+2045883*n₀+1022724*n₁-1078414*n₃+5*E-148552*tau≤0 := by
  have step : ∀ {c : ℤ}, 0 < c →
      c * (-249874870576+1000000*t+2045883*n₀+1022724*n₁-1078414*n₃+5*E-148552*tau) ≤ 0 →
      -249874870576+1000000*t+2045883*n₀+1022724*n₁-1078414*n₃+5*E-148552*tau ≤ 0 := fun hc h =>
    le_of_not_gt fun hpos => not_lt_of_ge h (mul_pos hc hpos)
  rcases hq with rfl|rfl <;> fin_cases corner <;> norm_num [encodedCorner] at hfail
  · exact step (c := 17176846139164080) (by decide) (by linarith only [hfail, hn0, hn1, hn3, hE, htau])
  · exact step (c := 34353689799944205) (by decide) (by linarith only [hfail, hn0, hn1, hn3, hE, htau])
  · exact step (c := 34353358653562155) (by decide) (by linarith only [hfail, hn0, hn1, hn3, hE, htau])
  · exact step (c := 68707384532117865) (by decide) (by linarith only [hfail, hn0, hn1, hn3, hE, htau])
  · exact step (c := 68707379575349955) (by decide) (by linarith only [hfail, hn0, hn1, hn3, hE, htau])
  · exact step (c := 68706717282585855) (by decide) (by linarith only [hfail, hn0, hn1, hn3, hE, htau])

/-- In the J0 / PM0..PM3 polytope, both spatial rooms hold automatically, so any
`¬AffinePass` directly yields the single conservative integer failure row. -/
theorem conservative_of_failure_polytope (q : ℕ) (hq : q=1 ∨ q=2)
    {t n₀ n₁ n₃ E f tau : ℤ}
    (_ht : 0≤t) (hn0 : 0≤n₀) (hn1 : 0≤n₁) (hn3 : 0≤n₃) (hE : 0≤E) (_hf : 0≤f) (htau : 0≤tau)
    (htan : 6*n₀+3*(n₁-f)≤31865)
    (halp : f+2*E+6*n₃≤90001)
    (hder : 3*t+4*(n₀+n₁)≤1048575)
    (htax : 27*tau≤ -3974362+25*t+42*n₀+16*n₁-16*n₃+16*E+16*f)
    (hfail : ¬AffinePass q t n₀ n₁ n₃ E f tau) :
    -249874870576+1000000*t+2045883*n₀+1022724*n₁-1078414*n₃+5*E-148552*tau≤0 := by
  rw [affine_failure q hq] at hfail
  rcases hfail with hS | hC | h0 | h1 | h2
  · unfold affineWeight at hS; linarith only [hS, hn0, hn1, hn3, hE, htau, htan, halp, hder, htax]
  · unfold affineWeight at hC; linarith only [hC, hn0, hn1, hn3, hE, htau, htan, halp, hder, htax]
  · exact conservative_of_encodedCorner q hq 0 hn0 hn1 hn3 hE htau h0
  · exact conservative_of_encodedCorner q hq 1 hn0 hn1 hn3 hE htau h1
  · exact conservative_of_encodedCorner q hq 2 hn0 hn1 hn3 hE htau h2

/-- General failure disjunction (no polytope assumptions needed): either one of the two
spatial rooms fails, or the single conservative integer failure row holds. -/
theorem conservative_of_failure_general (q : ℕ) (hq : q=1 ∨ q=2)
    {t n₀ n₁ n₃ E f tau : ℤ}
    (hn0 : 0≤n₀) (hn1 : 0≤n₁) (hn3 : 0≤n₃) (hE : 0≤E) (htau : 0≤tau)
    (hfail : ¬AffinePass q t n₀ n₁ n₃ E f tau) :
    affineWeight n₀ n₁ E f < 12365844975+2700*tau ∨
    affineWeight n₀ n₁ E f-(t+5242874) < 12360602100+2699*tau ∨
    -249874870576+1000000*t+2045883*n₀+1022724*n₁-1078414*n₃+5*E-148552*tau≤0 := by
  rw [affine_failure q hq] at hfail
  rcases hfail with hS | hC | h0 | h1 | h2
  · exact Or.inl hS
  · exact Or.inr (Or.inl hC)
  · exact Or.inr (Or.inr (conservative_of_encodedCorner q hq 0 hn0 hn1 hn3 hE htau h0))
  · exact Or.inr (Or.inr (conservative_of_encodedCorner q hq 1 hn0 hn1 hn3 hE htau h1))
  · exact Or.inr (Or.inr (conservative_of_encodedCorner q hq 2 hn0 hn1 hn3 hE htau h2))

end ProximityPrize.SubmissionBinaryLower.B6410BetaMarked.Long

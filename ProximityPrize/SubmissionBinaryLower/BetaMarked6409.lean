import ProximityPrize.SubmissionBinaryLower.BetaMarkedProfile6407
import ProximityPrize.SubmissionBinaryLower.BetaMarkedRows6407
import ProximityPrize.SubmissionBinaryLower.BetaMarkedMomentReceipts6407
import ProximityPrize.SubmissionBinaryLower.BetaMarkedLocalReceipts6407
import ProximityPrize.SubmissionBinaryLower.BetaMarkedCapture6407
import ProximityPrize.SubmissionBinaryLower.NativeDenominatorProtocol6407
import ProximityPrize.SubmissionBinaryLower.H16TotalNativeFailure6407
import ProximityPrize.SubmissionBinaryLower.HighFactor6409
import ProximityPrize.SubmissionBinaryLower.Band1bComplement6409

set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6409BetaMarked.Long

open P64Caps.Weighted B6407IntFarkas
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

abbrev base : ℕ := 6850
abbrev slopeCap : ℕ := 4850
abbrev regularDepth : ℕ := 1750
abbrev finiteDepth : ℕ := 92
abbrev ordinateCap : ℕ := 20400
abbrev priceDegree : ℕ := 39800
abbrev priceWeight : ℕ := 42160645447
abbrev priceGap : ℕ := 115241997
abbrev auxSeed (q : ℕ) := 400000000*q
abbrev priceSeed (q : ℕ) := 400514100*q
abbrev priceBudget (q : ℕ) := 2699999000000000000*q

def priceWitness (q : ℕ) : CapWitness :=
  ⟨true,660,6745699124,400,218,433395,6718999845,6745859954*q,0,0⟩

theorem priced_check (q : ℕ) (hq : q=1 ∨ q=2) :
    B6409CapSound.allowance base priceDegree priceWeight priceGap q (priceSeed q)
      (priceBudget q) (priceWitness q)=true := by
  rcases hq with rfl|rfl <;> decide +kernel

theorem height_budget (q H : ℕ) (height : H≤106*q) :
    auxSeed q+slopeCap*H≤priceSeed q := by
  simp only [auxSeed,slopeCap,priceSeed]
  omega

/-- Spatial weight of the capturing resultant after dividing the regular locator. -/
def sourceWeight (nReg nThree nFinite : ℕ) : ℕ :=
  2*(base*1482188+regularDepth*(nReg+nThree)+finiteDepth*nFinite)-1

theorem cleaned_weight {W WF nReg nThree nFinite : ℕ}
    (wf : WF≤5540540) (three : nThree≤12258) (finite : nFinite≤73547)
    (raw : W+2*regularDepth*nReg≤sourceWeight nReg nThree nFinite+slopeCap*(WF-1048574)) :
    W≤priceWeight := by
  have raw' := raw.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left slopeCap (Nat.sub_le_sub_right wf 1048574))
    (sourceWeight nReg nThree nFinite))
  have pos : 1≤2*(base*1482188+regularDepth*(nReg+nThree)+finiteDepth*nFinite) := by
    exact (by decide : 1≤2*(base*1482188)).trans
      (Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
  unfold sourceWeight at raw'
  zify [pos] at raw' three finite ⊢
  norm_num [base,regularDepth,finiteDepth,slopeCap,priceWeight] at raw' ⊢
  linarith only [raw',three,finite]

/-- The agreement term cancels with the interpolation root budget after
removing the regular locator. Only finite-one misses add to the deficit. -/
theorem cleaned_deficit (W WF nReg nThree nFinite fits fitFinite : ℕ)
    (G lineSum charge : ℤ)
    (raw : W+2*regularDepth*nReg≤sourceWeight nReg nThree nFinite+slopeCap*(WF-1048574))
    (wf : 1048574≤WF) (finite : nFinite≤73547)
    (gap : G<20972) (rootGap : G=(WF:ℤ)-1048574-charge)
    (order : (2*base:ℤ)*fits+2*regularDepth*nThree+2*finiteDepth*fitFinite+slopeCap*charge≤lineSum) :
    (W:ℤ)-lineSum+2*base*(fits-1482188)≤priceGap := by
  have sp : 1≤2*(base*1482188+regularDepth*(nReg+nThree)+finiteDepth*nFinite) := by
    simp only [base,regularDepth,finiteDepth]
    omega
  unfold sourceWeight at raw
  zify [sp,wf] at raw
  simp only [base,regularDepth,finiteDepth,slopeCap,priceGap] at raw order ⊢
  omega

end ProximityPrize.SubmissionBinaryLower.B6409BetaMarked.Long
namespace ProximityPrize.SubmissionBinaryLower.B6409BetaMarked.Long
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

open B6407BetaMarked (finiteOnes finiteOnes_spec)

noncomputable def primary {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) (marks : Bool := true) :=
  base+(if i∈regular f then regularDepth else 0)+(if i∈three f then regularDepth else 0)+
    (if i∈finiteOnes f marks then finiteDepth else 0)

noncomputable def missed {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) (marks : Bool := true) :=
  (if i∈regular f then regularDepth else 0)+(if i∈finiteOnes f marks then finiteDepth else 0)

noncomputable def W {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (marks : Bool := true) : ℕ :=
  sourceWeight (regular f).card (three f).card (finiteOnes f marks).card

private theorem abstract_load {J : Type} [Fintype J] [DecidableEq J]
    (R F B A : Finset J) (all : B⊆A) (many : 1482188≤A.card) :
    sourceWeight R.card B.card F.card <
      ∑ i,if i∈A then 2*(6850+(if i∈R then 1750 else 0)+(if i∈B then 1750 else 0)+(if i∈F then 92 else 0))
        else 2*((if i∈R then 1750 else 0)+(if i∈F then 92 else 0)) := by
  have h (i : J) :
      (if i∈A then 2*(6850+(if i∈R then 1750 else 0)+(if i∈B then 1750 else 0)+(if i∈F then 92 else 0))
        else 2*((if i∈R then 1750 else 0)+(if i∈F then 92 else 0))) =
      ((if i∈A then 2*6850 else 0)+(if i∈R then 2*1750 else 0)+(if i∈B then 2*1750 else 0)+
        (if i∈F then 2*92 else 0)) := by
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
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az) (many : 1482188≤Az.card) :
    W f marks<∑ i,if i∈Az then 2*primary f i marks else 2*missed f i marks :=
  abstract_load (regular f) (finiteOnes f marks) (three f) Az (all_three_fits d)
    many

theorem order_at (k r t b l : ℕ) (hk : k≤3)
    (eq : resultantOrder (6850+r+t+b) k 4850≤l+2*r) :
    (2*6850:ℤ)+2*t+2*b+4850*(2*(k:ℤ)-1)≤l := by
  interval_cases k <;> simp [resultantOrder] at eq <;> omega

open B6407BetaMarked (charge_identity)

theorem order_sum {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} {f : Model u₀ u₁ q}
    {Az : Finset I} (forced : three f⊆Az) (cap : ∀ i,f.k i≤3)
    (L : I→ℕ) (low : ∀ i,resultantOrder (primary f i marks) (f.k i) slopeCap≤
      L i+(if i∈regular f then 2*regularDepth else 0)) :
    (2*base:ℤ)*Az.card+2*regularDepth*(three f).card+
      2*finiteDepth*(Az∩finiteOnes f marks).card+slopeCap*(∑ i∈Az,(2*(f.k i:ℤ)-1))≤
      ∑ i∈Az,(L i:ℤ) := by
  classical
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

end ProximityPrize.SubmissionBinaryLower.B6409BetaMarked.Long
namespace ProximityPrize.SubmissionBinaryLower.B6409BetaMarked.Long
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

/-- Exact native dimension test at the true stabilized denominator, including
the degree-four finite-one tails and regular order-two misses. -/
def SurplusAt {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (d : K[X][X])
    (s J T H : ℕ) (marks : Bool := true) : Prop :=
  (∑ i,Fintype.card (Seeds (primary f i marks) s q T))+
    (regular f).card*Fintype.card (B6402RegularSystem.Tests 8600 s 1750 J (T+s*H))+
    Fintype.card (ExceptionalRows (Fin (finiteOnes f marks).card) s (J+s) T H (fun _ => 92))+
    Fintype.card (GradedSlots wY (W f marks-f.WF) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (seedDegree d)) <
  Fintype.card (GradedSlots wY (W f marks) s q T J d.natDegree (seedDegree d))+
    (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H)))+
    Fintype.card (ExceptionalColumns (Fin (finiteOnes f marks).card) s (J+s) T H (fun _ => 92) (fun _ => 4))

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
      evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0 ∧ primary f i marks=8600 ∧ missed f i marks=1750 := by
  have h := (Finset.mem_filter.mp hit).2
  have hn : i∉three f := fun m => (by decide : (2:ℕ)≠3)
    (h.1.symm.trans (Finset.mem_filter.mp m).2)
  have hf : i∉finiteOnes f marks := fun m => (by decide : (2:ℕ)≠1)
    (h.1.symm.trans (finiteOnes_spec m).1)
  exact ⟨h.1,h.2,by simp [primary,base,regularDepth,hit,hn,hf],by simp [missed,hit,hf]⟩

private theorem finite_site {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} (f : Model u₀ u₁ q)
    (i : I) (hit : i∈finiteOnes f marks) : f.k i=1 ∧ exceptional f i ∧ missed f i marks=92 := by
  have h := finiteOnes_spec hit
  have hr : i∉regular f := fun m => (by decide : (1:ℕ)≠2)
    (h.1.symm.trans (Finset.mem_filter.mp m).2.1)
  exact ⟨h.1,h.2,by simp [missed,hit,hr]⟩

private theorem tests_const {R : Type} [Fintype R] (m : R→ℕ) (s J T : ℕ)
    (h : ∀ i,m i=8600) :
    (∑ i,Fintype.card (B6402RegularSystem.Tests (m i) s 1750 J T)) =
      Fintype.card R*Fintype.card (B6402RegularSystem.Tests 8600 s 1750 J T) := by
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
        (∑ j,Fintype.card (B6402RegularSystem.Tests (primary f (r j) marks) s 1750 J (T+s*H)))+
        Fintype.card (ExceptionalRows (Fin (finiteOnes f marks).card) s (J+s) T H (fun _ => 92))+
        Fintype.card (GradedSlots wY (W f marks-wdeg wY f.F) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (seedDegree d)) <
      Fintype.card (GradedSlots wY (W f marks) s q T J d.natDegree (seedDegree d))+
        (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H)))+
        Fintype.card (ExceptionalColumns (Fin (finiteOnes f marks).card) s (J+s) T H (fun _ => 92) (fun _ => 4)) := by
    rw [tests_const _ s J _ (fun i => (regular_site (marks:=marks) f _ (rmem i)).2.2.1),Fintype.card_fin,f.fw]
    exact surplus
  have cover (i : I) (hi : i∈regular f) : ∃ j, r j=i ∧ (1750:ℕ)=regularDepth := by
    obtain ⟨j,hj⟩ := ronto i hi
    exact ⟨j,hj,rfl⟩
  have mark (i : I) (non : missed f i marks≠0) :
      (∃ j,r j=i ∧ 1750=missed f i marks) ∨ (∃ j,e j=i ∧ 92=missed f i marks) := by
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
    (fun _ => 1750) (fun _ => 92) (fun _ => 1) cover mark f.fc f.F f.eq height f.irreducible f.slope f.invariant
    f.fw.le wf f.quartic f.ord f.degree f.lifted f.exactOrd (B6407HybridP64.linePow_natDegree_le u₀ u₁ q)
    d red.1 red.2.1 cd (fun i => (regular_site (marks:=marks) f _ (rmem i)).1) (fun i => (regular_site (marks:=marks) f _ (rmem i)).2.1)
    L (fun _ => 4) (fun _ => room) Ln (fun _ => by decide) Lb Lf budget
  rw [Fintype.card_fin] at loss
  exact ⟨Q,E,qn,qd,loss,seed,wt,ord,van⟩

end ProximityPrize.SubmissionBinaryLower.B6409BetaMarked.Long
namespace ProximityPrize.SubmissionBinaryLower.B6409BetaMarked.Long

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

/-- The exact source dimension minus the row and cofactor dimensions, with
truncated widths at the actual spatial and seed degrees of the denominator. -/
noncomputable def marginAtWith {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (tau h J T : ℕ) (marks : Bool := true) : ℤ :=
  let s := slopeCap
  let H := mixed q f.F
  let lhs :=
    (∑ i,Fintype.card (Seeds (primary f i marks) s q T))+
    (regular f).card*Fintype.card (B6402RegularSystem.Tests 8600 s 1750 J (T+s*H))+
    Fintype.card (ExceptionalRows (Fin (finiteOnes f marks).card) s (J+s) T H (fun _ => 92))+
    gradedCount wY (W f marks-f.WF) (s-1) q (T-H) (J-4) tau h
  let rhs := gradedCount wY (W f marks) s q T J tau h+
    (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H)))+
    Fintype.card (ExceptionalColumns (Fin (finiteOnes f marks).card) s (J+s) T H (fun _ => 92) (fun _ => 4))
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

end ProximityPrize.SubmissionBinaryLower.B6409BetaMarked.Long

-- merged module BetaMarkedRows6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6409BetaMarked.Long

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
  (rankKerD m 4850 : ℤ)*(T+1)-q*localMoment m 4850-
    ((rankKerD (m-k) 4849:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 4849)

def groupedPrimary (q T H n₀ n₁ n₃ nReg nFin : ℕ) : ℤ :=
  let c := primaryCost q T H 6850 2
  let a := primaryCost q T H 6850 1
  2097152*c+(n₀:ℤ)*(primaryCost q T H 6850 0-c)+n₁*(a-c)+
    n₃*(primaryCost q T H 8600 3-c)+nReg*(primaryCost q T H 8600 2-c)+
    nFin*(primaryCost q T H 6942 1-a)

theorem primary_grouped {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} (f : Model u₀ u₁ q) (T H : ℕ)
    (cap : ∀ i,f.k i≤3) :
    (∑ i,primaryCost q T H (primary f i marks) (f.k i)) =
      groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
        (regular f).card (finiteOnes f marks).card := by
  classical
  let c := primaryCost q T H 6850 2
  let a := primaryCost q T H 6850 1
  have term (i : I) :
      primaryCost q T H (primary f i marks) (f.k i) =
      c+(if f.k i=0 then primaryCost q T H 6850 0-c else 0)+
        (if f.k i=1 then a-c else 0)+(if f.k i=3 then primaryCost q T H 8600 3-c else 0)+
        (if i∈regular f then primaryCost q T H 8600 2-c else 0)+
        (if i∈finiteOnes f marks then primaryCost q T H 6942 1-a else 0) := by
    have hi := cap i
    interval_cases k : f.k i <;>
      simp [primary,regular,three,finiteOnes,k,c,a,base,regularDepth,finiteDepth] <;>
      split_ifs <;> simp_all [Finset.mem_filter,c,a]
  simp only [term,Finset.sum_add_distrib,←Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
    BinaryLargeGap.index_card,count,groupedPrimary]
  rfl

private theorem seed_delta (q T H m k : ℕ) (height : H≤T)
    (p : q*(4850+2*m)≤T+1) (c : q*(4849+2*(m-k))≤T-H+1) :
    (Fintype.card (Seeds m 4850 q T):ℤ)-Fintype.card (Seeds (m-k) 4849 q (T-H))=
      primaryCost q T H m k := by
  have a := seeds_exact m 4850 q T p
  have b := seeds_exact (m-k) 4849 q (T-H) c
  unfold primaryCost
  zify [height] at a b
  omega

theorem primary_rows_exact_at {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (T H : ℕ) (wide : 27000*q≤T)
    (height : H≤106*q) (cap : ∀ i,f.k i≤3) :
    ((∑ i,Fintype.card (Seeds (primary f i marks) 4850 q T):ℕ):ℤ)-
      ((∑ i,Fintype.card (Seeds (primary f i marks-f.k i) 4849 q (T-H)):ℕ):ℤ)=
      groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
        (regular f).card (finiteOnes f marks).card := by
  have room (m k : ℕ) (hm : m≤10442) :
      H≤T ∧ q*(4850+2*m)≤T+1 ∧ q*(4849+2*(m-k))≤T-H+1 := by
    have sub := Nat.sub_le m k
    rcases hq with rfl|rfl <;> omega
  have eq (i : I) : (Fintype.card (Seeds (primary f i marks) 4850 q T):ℤ)-
      Fintype.card (Seeds (primary f i marks-f.k i) 4849 q (T-H))=primaryCost q T H (primary f i marks) (f.k i) := by
    have upper : primary f i marks≤10442 := by unfold primary; split_ifs <;> decide
    obtain ⟨h,p,c⟩ := room (primary f i marks) (f.k i) upper
    exact seed_delta q T H _ _ h p c
  rw [←primary_grouped (marks:=marks) f T H cap]
  simp only [Nat.cast_sum,←Finset.sum_sub_distrib,eq]

theorem primary_rows_exact {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (H : ℕ) (height : H≤106*q) (cap : ∀ i,f.k i≤3) :
    let T := auxSeed q
    ((∑ i,Fintype.card (Seeds (primary f i marks) 4850 q T):ℕ):ℤ)-
      ((∑ i,Fintype.card (Seeds (primary f i marks-f.k i) 4849 q (T-H)):ℕ):ℤ)=
      groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
        (regular f).card (finiteOnes f marks).card :=
  primary_rows_exact_at hq f (auxSeed q) H (Nat.mul_le_mul_right q (by decide)) height cap

open B6407BetaMarked (tail_debt)

end ProximityPrize.SubmissionBinaryLower.B6409BetaMarked.Long
namespace ProximityPrize.SubmissionBinaryLower.B6409BetaMarked.Long

open B6407GradedShear B6401ContactKerD B6402LocalMoments
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 2800000

def affineWeight (n₀ n₁ E f : ℤ) : ℤ := 27646007599-3500*(n₀+n₁+E)+184*f

def sourcePart (q h : ℕ) (W tau : ℤ) : ℤ :=
  let T : ℤ := 400000000*q
  (W+1)*((T+1)*98955051-q*1249282783875-h*19019903075)-
    (T+1)*1309966455160464450+q*20340247330636932723150+h*455222039228436713450-
    tau*((T+1)*19019903075-q*434134047074325-h*46128024344325)

def cofactorPart (q H h : ℕ) (W WF tau : ℤ) : ℤ :=
  let T : ℤ := 400000000*q
  (W-WF+2)*((T-H+1)*98915252-q*1248533043319-h*19008141825)-
    (T-H+1)*1309180296102917002+q*20324025717805774988894+h*454850854103572782750-
    tau*((T-H+1)*19008141825-q*433780056962125-h*46089996299425)

def affineDebt (q H : ℕ) (n₀ n₁ n₃ nReg f : ℤ) : ℤ :=
  let T : ℕ := 400000000*q
  let c := primaryCost q T H 6850 2
  let a := primaryCost q T H 6850 1
  2097152*c+n₀*(primaryCost q T H 6850 0-c)+n₁*(a-c)+
    n₃*(primaryCost q T H 8600 3-c)+nReg*(primaryCost q T H 8600 2-c)+
    f*(primaryCost q T H 6942 1-a)+
    nReg*17150000*((T:ℤ)+4850*H+1)+f*(1835400*((T:ℤ)+1)+11776072266*H)

def rawMargin (q H h : ℕ) (t n₀ n₁ n₃ E f tau : ℤ) : ℤ :=
  let W := affineWeight n₀ n₁ E f
  sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau-
    2*affineDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) f

/-- Both spatial rooms and the three height-triangle vertex budgets. -/
def AffinePass (q : ℕ) (t n₀ n₁ n₃ E f tau : ℤ) : Prop :=
  (1048575*(20400+4850)+4850*tau≤affineWeight n₀ n₁ E f) ∧
  (1048575*(20400+4850-5)+4849*tau≤affineWeight n₀ n₁ E f-(t+5242874)) ∧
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

end ProximityPrize.SubmissionBinaryLower.B6409BetaMarked.Long
namespace ProximityPrize.SubmissionBinaryLower.B6409BetaMarked.Long

open B6407BetaMarked (finiteOnes finiteOnes_spec)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6402HardFactor B6402MixedDegree B6402PrimarySystem
open B6407NativeLabelAssembly B6407GradedShear B6407MixedGradedShear
open B6407GradedShear B6407HomogeneousShear B6407ScaledShearPullback
open B6407MixedTotal (regular three)
open B6407GateOrdinary (count same_counts)
open B6407H16Total (exceptionalCount)
open B6407BetaMarked (charge_identity)
open B6407BetaMarked (tail_debt)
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
  have nz : 1≤2*(base*1482188+regularDepth*(r+n₃)+finiteDepth*f) :=
    (by decide : 1≤2*(base*1482188)).trans
      (Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
  unfold sourceWeight affineWeight
  push_cast [Nat.cast_sub nz]
  norm_num [base,regularDepth,finiteDepth]
  omega

private theorem widths_from_affine (q W WF tau : ℕ) (n₀ n₁ n₃ E f : ℤ)
    (w : (W:ℤ)=affineWeight n₀ n₁ E f)
    (pass : AffinePass q ((WF:ℤ)-5242874) n₀ n₁ n₃ E f tau) :
    1048575*25250+4850*tau≤W ∧ 1048575*25245+4849*tau≤W-WF := by
  obtain ⟨roomS,roomC,_⟩ := pass
  rw [← w] at roomS roomC
  omega

private theorem seed_room (q H h : ℕ) (hq : q=1 ∨ q=2) (height : H≤106*q) (bound : h+5*q≤H) :
    q*25250+h*4850≤auxSeed q+1 ∧
    q*25245+h*4849≤auxSeed q-H+1 ∧ H≤auxSeed q := by
  rcases hq with rfl|rfl <;> simp only [auxSeed] <;> omega

private theorem source_linear (q h W tau : ℕ) :
    rectangleDimension 1048575 W 4850 q (auxSeed q) 20400 tau h 1=sourcePart q h W tau := by
  rw [rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
  rw [B6407BetaMarked.source_moments]
  norm_num [sourcePart,auxSeed]

private theorem cofactor_linear (q H h W WF tau : ℕ) (hWF : WF≤W) (hH : H≤auxSeed q) :
    rectangleDimension 1048575 (W-WF) 4849 q (auxSeed q-H) 20396 tau h 2=
      cofactorPart q H h W WF tau := by
  rw [rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
  rw [B6407BetaMarked.cofactor_moments]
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

/-- The stored affine tests pay the actual native rectangular ticket,
with true denominator degree and the actual mixed seed height. -/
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
  have weight : (wt:ℤ)=affineWeight n₀ n₁ nE nF :=
    weight_affine nR n₀ n₁ n₃ nE nF part
  obtain ⟨sr,cr⟩ := widths_from_affine q wt f.WF tau n₀ n₁ n₃ nE nF weight pass
  have hW : f.WF≤wt := by omega
  have seed := (factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
  have Hhi : H≤106*q := height
  obtain ⟨sT,cT,hT⟩ := seed_room q H h hq Hhi seed
  have src := (rectangle_bounds 1048575 wt 4850 q T 20400 tau h (by decide) (by simpa only [Nat.mul_comm tau] using sr) sT).1
  have cof := (rectangle_bounds 1048575 (wt-f.WF) 4849 q (T-H) 20396 tau h (by decide) (by simpa only [Nat.mul_comm tau] using cr) cT).2
  rw [source_linear] at src
  rw [cofactor_linear _ _ _ _ _ _ hW hT] at cof
  have p := primary_rows_exact (marks:=marks) hq f H Hhi cap
  have ex := tail_debt nF T H hT
  have rr : (Fintype.card (B6402RegularSystem.Tests 8600 4850 1750 20400 (T+4850*H)):ℤ)
      =17150000*((T:ℤ)+4850*H+1) := by
    rw [B6402RegularSystem.card_tests 8600 4850 1750 20400 _ (by decide) (by decide)]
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
    show 4850-1=4849 by decide,show 20400-4=20396 by decide,
    show 20400+4850=25250 by decide,Nat.cast_add,Nat.cast_mul]
  unfold affineDebt at positive
  unfold groupedPrimary at p
  dsimp only [T,H,h,tau,n₀,n₁,n₃,nR,nF,nE,wt,auxSeed] at src cof p ex rr positive ⊢
  rw [rr]
  -- The primary row equalities, padded tail upper bound, and the two
  -- opposite spatial rounding estimates establish the strict native margin.
  linarith only [src,cof,p,ex,positive]

end ProximityPrize.SubmissionBinaryLower.B6409BetaMarked.Long
namespace ProximityPrize.SubmissionBinaryLower.B6409BetaMarked.Long

open B6407BetaMarked (finiteOnes finiteOnes_spec)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6402MixedDegree B6407NativeLabelAssembly
open B6407MixedTotal (regular three)
open B6407GradedShear B6407HomogeneousShear B6407ScaledShearPullback
open B6407HybridP64 (linePow)
open B6401FactorBound (G_val)
open P64LineOrder P64Caps.Weighted
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

theorem labels_of_surplus {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (height : mixed q f.F≤106*q) (wfLo : 5242874≤f.WF)
    (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den)
    (kcap : ∀ i,f.k i≤3) (hi : f.WF≤5540540) (n3 : (three f).card≤12258)
    (nFinite : (finiteOnes f marks).card≤73547)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (onF : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,1482188≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (forced : ∀ z∈S,three f⊆Az z)
    (bad : ∀ z∈S,B6407HybridP64.BadOn6407 u₀ u₁ (Az z))
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)<20972)
    (surplus : NativeSurplus f den marks) :
    S.card≤2700000000000000000*q := by
  classical
  let H := mixed q f.F
  have ht : H≤106*q := height
  have hT : H≤auxSeed q := ht.trans (Nat.mul_le_mul_right q (by decide))
  have wf : wY-1≤f.WF := (by decide : wY-1≤5242874).trans wfLo
  obtain ⟨Q,E,qn,qd,loss,zcap,weight,order,root⟩ := model_capture f den red
    slopeCap ordinateCap (auxSeed q) H (by decide) hT (by decide) le_rfl wf surplus
  have qw : weightedSupportDegree Q wY≤priceWeight := cleaned_weight hi n3 nFinite weight
  have zc (j a : ℕ) : ((Q.coeff j).coeff a).natDegree≤priceSeed q :=
    (zcap j a).trans (height_budget q H ht)
  have van (z : K) (hz : z∈S) (he : z∉E) : BCHKSSubstitutionVanish.triEval Q z (P z)=0 := by
    have fit (i : I) : i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z := by
      rw [B6407HybridP64.eval_linePow]
      exact agree z hz i
    have load := abstract_load (regular f) (finiteOnes f marks) (three f) (Az z) (forced z hz) (many z hz)
    exact root z he (P z) (Az z) (deg z hz) (onF z hz) fit load
  have deficit (z : K) (hz : z∈S) :
      (weightedSupportDegree Q wY:ℤ)-
        (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ))+
        2*(base:ℤ)*((Az z).card-1482188)≤priceGap := by
    have ch : G_val f.WF f.k (Az z)=(f.WF:ℤ)-1048574-∑ i∈Az z,(2*(f.k i:ℤ)-1) := by
      rw [←B6409Band1b.charge_gap]
      change (f.WF:ℤ)-(1048574:ℕ)-∑ i∈Az z,B6402ResidualGap.charge (f.k i)=_
      push_cast
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      unfold B6402ResidualGap.charge
      rw [min_eq_left (kcap i)]
    exact cleaned_deficit _ f.WF _ _ _ _ _ _ _ _
      weight wf nFinite (gap z hz) ch
      (order_sum (marks:=marks) (forced z hz) kcap
        (fun i => lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) order)
  let good := S\E
  have back {z : K} (hz : z∈good) : z∈S := (Finset.mem_sdiff.mp hz).1
  have family := B6409CapSound.priced_labels u₀ u₁ base priceDegree (priceSeed q) priceWeight priceGap q
    (priceBudget q) (priceWitness q) hq (priced_check q hq) Q qn qw qd zc good P Az
    (fun z hz => deg z (back hz))
    (fun z hz => van z (back hz) (Finset.mem_sdiff.mp hz).2)
    (fun z hz => many z (back hz))
    (fun z hz => agree z (back hz))
    (fun z hz => bad z (back hz)) (fun z hz => deficit z (back hz))
  have goodBound : good.card≤priceBudget q := by exact_mod_cast family
  have count : S.card≤good.card+E.card := Finset.card_le_card_sdiff_add_card
  have reg : (regular f).card≤2097152 :=
    (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
  have exc := loss.trans (Nat.mul_le_mul reg ht)
  unfold priceBudget at goodBound
  omega

theorem labels_or_affine_failure {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (height : mixed q f.F≤106*q) (wfLo : 5242874≤f.WF)
    (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den)
    (kcap : ∀ i,f.k i≤3) (hi : f.WF≤5540540) (n3 : (three f).card≤12258)
    (nFinite : (finiteOnes f marks).card≤73547)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (onF : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,1482188≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (forced : ∀ z∈S,three f⊆Az z)
    (bad : ∀ z∈S,B6407HybridP64.BadOn6407 u₀ u₁ (Az z))
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)<20972)
    : S.card≤2700000000000000000*q ∨ ¬AffinePassFor f den.natDegree marks := by
  by_cases pass : AffinePassFor f den.natDegree marks
  · exact Or.inl (labels_of_surplus hq f height wfLo den red kcap hi n3 nFinite
      S P Az deg onF many agree forced bad gap (surplus_of_affine hq f wfLo height kcap den red pass))
  · exact Or.inr pass

end ProximityPrize.SubmissionBinaryLower.B6409BetaMarked.Long
namespace ProximityPrize.SubmissionBinaryLower.B6409BetaMarked.Short
open B6407GradedShear
open scoped BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 2500000

private theorem moments_add (w s J a b : ℕ) :
    affineMoments w s J (a+b)=affineMoments w s J a+
      ∑ d∈Finset.range b,affineMomentAt w s J (a+d) := by
  unfold affineMoments
  rw [Finset.sum_range_add]

private theorem source_chunk_0 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2349 5013 (0+d)) = ![8256,699008,0,732961964096,69997867571168,0,0,0] := by decide +kernel
private theorem source_sum_128 : affineMoments 1048575 2349 5013 128 = ![8256,699008,0,732961964096,69997867571168,0,0,0] := by
  simpa only [zero_add,affineMoments] using source_chunk_0
private theorem source_chunk_128 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2349 5013 (128+d)) = ![24640,4893312,0,5131002183744,1052951266740192,0,0,0] := by decide +kernel
private theorem source_sum_256 : affineMoments 1048575 2349 5013 256 = ![32896,5592320,0,5863964147840,1122949134311360,0,0,0] := by
  rw [show 256=128+128 from rfl, moments_add, source_sum_128, source_chunk_128]
  decide +kernel
private theorem source_chunk_256 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2349 5013 (256+d)) = ![41024,13281920,0,13927082623040,4566976812316640,0,0,0] := by decide +kernel
private theorem source_sum_384 : affineMoments 1048575 2349 5013 384 = ![73920,18874240,0,19791046770880,5689925946628000,0,0,0] := by
  rw [show 384=256+128 from rfl, moments_add, source_sum_256, source_chunk_256]
  decide +kernel
private theorem source_chunk_384 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2349 5013 (384+d)) = ![57408,25864832,0,27121203281984,12300921948645344,0,0,0] := by decide +kernel
private theorem source_sum_512 : affineMoments 1048575 2349 5013 512 = ![131328,44739072,0,46912250052864,17990847895273344,0,0,0] := by
  rw [show 512=384+128 from rfl, moments_add, source_sum_384, source_chunk_384]
  decide +kernel
private theorem source_chunk_512 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2349 5013 (512+d)) = ![73792,42642048,0,44713364160576,25943634120071136,0,0,0] := by decide +kernel
private theorem source_sum_640 : affineMoments 1048575 2349 5013 640 = ![205120,87381120,0,91625614213440,43934482015344480,0,0,0] := by
  rw [show 640=512+128 from rfl, moments_add, source_sum_512, source_chunk_512]
  decide +kernel
private theorem source_chunk_640 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2349 5013 (640+d)) = ![90176,63613568,0,66703565258816,47183960770938848,0,0,0] := by decide +kernel
private theorem source_sum_768 : affineMoments 1048575 2349 5013 768 = ![295296,150994688,0,158329179472256,91118442786283328,0,0,0] := by
  rw [show 768=640+128 from rfl, moments_add, source_sum_640, source_chunk_640]
  decide +kernel
private theorem source_chunk_768 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2349 5013 (768+d)) = ![106560,88779392,0,93091806576704,77710749345593312,0,0,0] := by decide +kernel
private theorem source_sum_896 : affineMoments 1048575 2349 5013 896 = ![401856,239774080,0,251420986048960,168829192131876640,0,0,0] := by
  rw [show 896=768+128 from rfl, moments_add, source_sum_768, source_chunk_768]
  decide +kernel
private theorem source_chunk_896 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2349 5013 (896+d)) = ![122944,118139520,0,123878088114240,119212847288379360,0,0,0] := by decide +kernel
private theorem source_sum_1024 : affineMoments 1048575 2349 5013 1024 = ![524800,357913600,0,375299074163200,288042039420256000,0,0,0] := by
  rw [show 1024=896+128 from rfl, moments_add, source_sum_896, source_chunk_896]
  decide +kernel
private theorem source_chunk_1024 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2349 5013 (1024+d)) = ![139328,151693952,0,159062409871424,173379102043641824,0,0,0] := by decide +kernel
private theorem source_sum_1152 : affineMoments 1048575 2349 5013 1152 = ![664128,509607552,0,534361484034624,461421141463897824,0,0,0] := by
  rw [show 1152=1024+128 from rfl, moments_add, source_sum_1024, source_chunk_1024]
  decide +kernel
private theorem source_chunk_1152 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2349 5013 (1152+d)) = ![155712,189442688,0,198644771848256,241898361055725536,0,0,0] := by decide +kernel
private theorem source_sum_1280 : affineMoments 1048575 2349 5013 1280 = ![819840,699050240,0,733006255882880,703319502519623360,0,0,0] := by
  rw [show 1280=1152+128 from rfl, moments_add, source_sum_1152, source_chunk_1152]
  decide +kernel
private theorem source_chunk_1280 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2349 5013 (1280+d)) = ![172096,231385728,0,242625174044736,326459471768975328,0,0,0] := by decide +kernel
private theorem source_sum_1408 : affineMoments 1048575 2349 5013 1408 = ![991936,930435968,0,975631429927616,1029778974288598688,0,0,0] := by
  rw [show 1408=1280+128 from rfl, moments_add, source_sum_1280, source_chunk_1280]
  decide +kernel
private theorem source_chunk_1408 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2349 5013 (1408+d)) = ![188480,277523072,0,291003616460864,428751281627736032,0,0,0] := by decide +kernel
private theorem source_sum_1536 : affineMoments 1048575 2349 5013 1536 = ![1180416,1207959040,0,1266635046388480,1458530255916334720,0,0,0] := by
  rw [show 1536=1408+128 from rfl, moments_add, source_sum_1408, source_chunk_1408]
  decide +kernel
private theorem source_chunk_1536 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2349 5013 (1536+d)) = ![204864,327854720,0,343780099096640,550462638076352480,0,0,0] := by decide +kernel
private theorem source_sum_1664 : affineMoments 1048575 2349 5013 1664 = ![1385280,1535813760,0,1610415145485120,2008992893992687200,0,0,0] := by
  rw [show 1664=1536+128 from rfl, moments_add, source_sum_1536, source_chunk_1536]
  decide +kernel
private theorem source_chunk_1664 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2349 5013 (1664+d)) = ![221248,382380672,0,400954621952064,693282388559169504,0,0,0] := by decide +kernel
private theorem source_sum_1792 : affineMoments 1048575 2349 5013 1792 = ![1606528,1918194432,0,2011369767437184,2702275282551856704,0,0,0] := by
  rw [show 1792=1664+128 from rfl, moments_add, source_sum_1664, source_chunk_1664]
  decide +kernel
private theorem source_chunk_1792 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2349 5013 (1792+d)) = ![237632,441100928,0,462527185027136,858899380520531936,0,0,0] := by decide +kernel
private theorem source_sum_1920 : affineMoments 1048575 2349 5013 1920 = ![1844160,2359295360,0,2473896952464320,3561174663072388640,0,0,0] := by
  rw [show 1920=1792+128 from rfl, moments_add, source_sum_1792, source_chunk_1792]
  decide +kernel
private theorem source_chunk_1920 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2349 5013 (1920+d)) = ![254016,504015488,0,528497788321856,1049002461404784608,0,0,0] := by decide +kernel
private theorem source_sum_2048 : affineMoments 1048575 2349 5013 2048 = ![2098176,2863310848,0,3002394740786176,4610177124477173248,0,0,0] := by
  rw [show 2048=1920+128 from rfl, moments_add, source_sum_1920, source_chunk_1920]
  decide +kernel
private theorem source_chunk_2048 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2349 5013 (2048+d)) = ![270400,571124352,0,598866431836224,1265280478656272352,0,0,0] := by decide +kernel
private theorem source_sum_2176 : affineMoments 1048575 2349 5013 2176 = ![2368576,3434435200,0,3601261172622400,5875457603133445600,0,0,0] := by
  rw [show 2176=2048+128 from rfl, moments_add, source_sum_2048, source_chunk_2048]
  decide +kernel
private theorem source_chunk_2176 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2349 5013 (2176+d)) = ![286784,642427520,0,673633115570240,1509422279719340000,0,0,0] := by decide +kernel
private theorem source_sum_2304 : affineMoments 1048575 2349 5013 2304 = ![2655360,4076862720,0,4274894288192640,7384879882852785600,0,0,0] := by
  rw [show 2304=2176+128 from rfl, moments_add, source_sum_2176, source_chunk_2176]
  decide +kernel
private theorem source_chunk_2304 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2349 5013 (2304+d)) = ![299724,709646190,0,744116902901994,1762247806003699035,0,0,0] := by decide +kernel
private theorem source_sum_2432 : affineMoments 1048575 2349 5013 2432 = ![2955084,4786508910,0,5019011191094634,9147127688856484635,0,0,0] := by
  rw [show 2432=2304+128 from rfl, moments_add, source_sum_2304, source_chunk_2304]
  decide +kernel
private theorem source_chunk_2432 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2349 5013 (2432+d)) = ![300736,750486720,0,786941259284736,1964242520018939520,0,0,0] := by decide +kernel
private theorem source_sum_2560 : affineMoments 1048575 2349 5013 2560 = ![3255820,5536995630,0,5805952450379370,11111370208875424155,0,0,0] := by
  rw [show 2560=2432+128 from rfl, moments_add, source_sum_2432, source_chunk_2432]
  decide +kernel
private theorem source_chunk_2560 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2349 5013 (2560+d)) = ![300736,788980928,0,827305323438336,2170866127809318528,0,0,0] := by decide +kernel
private theorem source_sum_2688 : affineMoments 1048575 2349 5013 2688 = ![3556556,6325976558,0,6633257773817706,13282236336684742683,0,0,0] := by
  rw [show 2688=2560+128 from rfl, moments_add, source_sum_2560, source_chunk_2560]
  decide +kernel
private theorem source_chunk_2688 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2349 5013 (2688+d)) = ![300736,827475136,0,867669387591936,2387822936023019136,0,0,0] := by decide +kernel
private theorem source_sum_2816 : affineMoments 1048575 2349 5013 2816 = ![3857292,7153451694,0,7500927161409642,15670059272707761819,0,0,0] := by
  rw [show 2816=2688+128 from rfl, moments_add, source_sum_2688, source_chunk_2688]
  decide +kernel
private theorem source_chunk_2816 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2349 5013 (2816+d)) = ![300736,865969344,0,908033451745536,2615112944660041344,0,0,0] := by decide +kernel
private theorem source_sum_2944 : affineMoments 1048575 2349 5013 2944 = ![4158028,8019421038,0,8408960613155178,18285172217367803163,0,0,0] := by
  rw [show 2944=2816+128 from rfl, moments_add, source_sum_2816, source_chunk_2816]
  decide +kernel
private theorem source_chunk_2944 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2349 5013 (2944+d)) = ![300736,904463552,0,948397515899136,2852736153720385152,0,0,0] := by decide +kernel
private theorem source_sum_3072 : affineMoments 1048575 2349 5013 3072 = ![4458764,8923884590,0,9357358129054314,21137908371088188315,0,0,0] := by
  rw [show 3072=2944+128 from rfl, moments_add, source_sum_2944, source_chunk_2944]
  decide +kernel
private theorem source_chunk_3072 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2349 5013 (3072+d)) = ![300736,942957760,0,988761580052736,3100692563204050560,0,0,0] := by decide +kernel
private theorem source_sum_3200 : affineMoments 1048575 2349 5013 3200 = ![4759500,9866842350,0,10346119709107050,24238600934292238875,0,0,0] := by
  rw [show 3200=3072+128 from rfl, moments_add, source_sum_3072, source_chunk_3072]
  decide +kernel
private theorem source_chunk_3200 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2349 5013 (3200+d)) = ![300736,981451968,0,1029125644206336,3358982173111037568,0,0,0] := by decide +kernel
private theorem source_sum_3328 : affineMoments 1048575 2349 5013 3328 = ![5060236,10848294318,0,11375245353313386,27597583107403276443,0,0,0] := by
  rw [show 3328=3200+128 from rfl, moments_add, source_sum_3200, source_chunk_3200]
  decide +kernel
private theorem source_chunk_3328 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2349 5013 (3328+d)) = ![300736,1019946176,0,1069489708359936,3627604983441346176,0,0,0] := by decide +kernel
private theorem source_sum_3456 : affineMoments 1048575 2349 5013 3456 = ![5360972,11868240494,0,12444735061673322,31225188090844622619,0,0,0] := by
  rw [show 3456=3328+128 from rfl, moments_add, source_sum_3328, source_chunk_3328]
  decide +kernel
private theorem source_chunk_3456 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2349 5013 (3456+d)) = ![300736,1058440384,0,1109853772513536,3906560994194976384,0,0,0] := by decide +kernel
private theorem source_sum_3584 : affineMoments 1048575 2349 5013 3584 = ![5661708,12926680878,0,13554588834186858,35131749085039599003,0,0,0] := by
  rw [show 3584=3456+128 from rfl, moments_add, source_sum_3456, source_chunk_3456]
  decide +kernel
private theorem source_chunk_3584 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2349 5013 (3584+d)) = ![300736,1096934592,0,1150217836667136,4195850205371928192,0,0,0] := by decide +kernel
private theorem source_sum_3712 : affineMoments 1048575 2349 5013 3712 = ![5962444,14023615470,0,14704806670853994,39327599290411527195,0,0,0] := by
  rw [show 3712=3584+128 from rfl, moments_add, source_sum_3584, source_chunk_3584]
  decide +kernel
private theorem source_chunk_3712 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2349 5013 (3712+d)) = ![300736,1135428800,0,1190581900820736,4495472616972201600,0,0,0] := by decide +kernel
private theorem source_sum_3840 : affineMoments 1048575 2349 5013 3840 = ![6263180,15159044270,0,15895388571674730,43823071907383728795,0,0,0] := by
  rw [show 3840=3712+128 from rfl, moments_add, source_sum_3712, source_chunk_3712]
  decide +kernel
private theorem source_chunk_3840 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2349 5013 (3840+d)) = ![300736,1173923008,0,1230945964974336,4805428228995796608,0,0,0] := by decide +kernel
private theorem source_sum_3968 : affineMoments 1048575 2349 5013 3968 = ![6563916,16332967278,0,17126334536649066,48628500136379525403,0,0,0] := by
  rw [show 3968=3840+128 from rfl, moments_add, source_sum_3840, source_chunk_3840]
  decide +kernel
private theorem source_chunk_3968 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2349 5013 (3968+d)) = ![300736,1212417216,0,1271310029127936,5125717041442713216,0,0,0] := by decide +kernel
private theorem source_sum_4096 : affineMoments 1048575 2349 5013 4096 = ![6864652,17545384494,0,18397644565777002,53754217177822238619,0,0,0] := by
  rw [show 4096=3968+128 from rfl, moments_add, source_sum_3968, source_chunk_3968]
  decide +kernel
private theorem source_chunk_4096 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2349 5013 (4096+d)) = ![300736,1250911424,0,1311674093281536,5456339054312951424,0,0,0] := by decide +kernel
private theorem source_sum_4224 : affineMoments 1048575 2349 5013 4224 = ![7165388,18796295918,0,19709318659058538,59210556232135190043,0,0,0] := by
  rw [show 4224=4096+128 from rfl, moments_add, source_sum_4096, source_chunk_4096]
  decide +kernel
private theorem source_chunk_4224 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2349 5013 (4224+d)) = ![300736,1289405632,0,1352038157435136,5797294267606511232,0,0,0] := by decide +kernel
private theorem source_sum_4352 : affineMoments 1048575 2349 5013 4352 = ![7466124,20085701550,0,21061356816493674,65007850499741701275,0,0,0] := by
  rw [show 4352=4224+128 from rfl, moments_add, source_sum_4224, source_chunk_4224]
  decide +kernel
private theorem source_chunk_4352 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2349 5013 (4352+d)) = ![300736,1327899840,0,1392402221588736,6148582681323392640,0,0,0] := by decide +kernel
private theorem source_sum_4480 : affineMoments 1048575 2349 5013 4480 = ![7766860,21413601390,0,22453759038082410,71156433181065093915,0,0,0] := by
  rw [show 4480=4352+128 from rfl, moments_add, source_sum_4352, source_chunk_4352]
  decide +kernel
private theorem source_chunk_4480 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2349 5013 (4480+d)) = ![300736,1366394048,0,1432766285742336,6510204295463595648,0,0,0] := by decide +kernel
private theorem source_sum_4608 : affineMoments 1048575 2349 5013 4608 = ![8067596,22779995438,0,23886525323824746,77666637476528689563,0,0,0] := by
  rw [show 4608=4480+128 from rfl, moments_add, source_sum_4480, source_chunk_4480]
  decide +kernel
private theorem source_chunk_4608 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2349 5013 (4608+d)) = ![300736,1404888256,0,1473130349895936,6882159110027120256,0,0,0] := by decide +kernel
private theorem source_sum_4736 : affineMoments 1048575 2349 5013 4736 = ![8368332,24184883694,0,25359655673720682,84548796586555809819,0,0,0] := by
  rw [show 4736=4608+128 from rfl, moments_add, source_sum_4608, source_chunk_4608]
  decide +kernel
private theorem source_chunk_4736 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2349 5013 (4736+d)) = ![300736,1443382464,0,1513494414049536,7264447125013966464,0,0,0] := by decide +kernel
private theorem source_sum_4864 : affineMoments 1048575 2349 5013 4864 = ![8669068,25628266158,0,26873150087770218,91813243711569776283,0,0,0] := by
  rw [show 4864=4736+128 from rfl, moments_add, source_sum_4736, source_chunk_4736]
  decide +kernel
private theorem source_chunk_4864 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2349 5013 (4864+d)) = ![300736,1481876672,0,1553858478203136,7657068340424134272,0,0,0] := by decide +kernel
private theorem source_sum_4992 : affineMoments 1048575 2349 5013 4992 = ![8969804,27110142830,0,28427008565973354,99470312051993910555,0,0,0] := by
  rw [show 4992=4864+128 from rfl, moments_add, source_sum_4864, source_chunk_4864]
  decide +kernel
private theorem source_chunk_4992 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2349 5013 (4992+d)) = ![295065,1491539516,12921400,1563990695048921,7906320298271118835,68879644908492616,65688825824,913847624] := by decide +kernel
private theorem source_sum_5120 : affineMoments 1048575 2349 5013 5120 = ![9264869,28601682346,12921400,29990999261022275,107376632350265029390,68879644908492616,65688825824,913847624] := by
  rw [show 5120=4992+128 from rfl, moments_add, source_sum_4992, source_chunk_4992]
  decide +kernel
private theorem source_chunk_5120 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2349 5013 (5120+d)) = ![278912,1445565632,47379776,1515783631372096,7856514080858321888,257890736790004640,245944063744,8429246656] := by decide +kernel
private theorem source_sum_5248 : affineMoments 1048575 2349 5013 5248 = ![9543781,30047247978,60301176,31506782892394371,115233146431123351278,326770381698497256,311632889568,9343094280] := by
  rw [show 5248=5120+128 from rfl, moments_add, source_sum_5120, source_chunk_5120]
  decide +kernel
private theorem source_chunk_5248 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2349 5013 (5248+d)) = ![262528,1394242752,78189888,1461967746309952,7764644406895633376,435800094643844000,415611852544,23645944000] := by decide +kernel
private theorem source_sum_5376 : affineMoments 1048575 2349 5013 5376 = ![9806309,31441490730,138491064,32968750638704323,122997790838018984654,762570476342341256,727244742112,32989038280] := by
  rw [show 5376=5248+128 from rfl, moments_add, source_sum_5248, source_chunk_5248]
  decide +kernel
private theorem source_chunk_5376 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2349 5013 (5376+d)) = ![246144,1338725568,104805696,1403753821028160,7635074726582260704,598056821768094624,570352113408,44961159360] := by decide +kernel
private theorem source_sum_5504 : affineMoments 1048575 2349 5013 5504 = ![10052453,32780216298,243296760,34372504459732483,130632865564601245358,1360627298110435880,1297596855520,77950197640] := by
  rw [show 5504=5376+128 from rfl, moments_add, source_sum_5376, source_chunk_5376]
  decide +kernel
private theorem source_chunk_5504 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2349 5013 (5504+d)) = ![229760,1279014080,127227200,1341141855526720,7466116192473859040,742972070718411680,708554233600,70764280000] := by decide +kernel
private theorem source_sum_5632 : affineMoments 1048575 2349 5013 5632 = ![10282213,34059230378,370523960,35713646315259203,138098981757075104398,2103599368828847560,2006151089120,148714477640] := by
  rw [show 5632=5504+128 from rfl, moments_add, source_sum_5504, source_chunk_5504]
  decide +kernel
private theorem source_chunk_5632 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2349 5013 (5632+d)) = ![213376,1215108288,145454400,1274131849805632,7256079957126083552,868856994050450336,828607600384,99444693184] := by decide +kernel
private theorem source_sum_5760 : affineMoments 1048575 2349 5013 5760 = ![10495589,35274338666,515978360,36987778165064835,145355061714201187950,2972456362879297896,2834758689504,248159170824] := by
  rw [show 5760=5632+128 from rfl, moments_add, source_sum_5632, source_chunk_5632]
  decide +kernel
private theorem source_chunk_5760 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2349 5013 (5760+d)) = ![196992,1147008192,159487296,1202723803864896,7003277173094589408,974022744319865760,928901601024,129391786176] := by decide +kernel
private theorem source_sum_5888 : affineMoments 1048575 2349 5013 5888 = ![10692581,36421346858,675465656,38190501968929731,152358338887295777358,3946479107199163656,3763660290528,377550957000] := by
  rw [show 5888=5760+128 from rfl, moments_add, source_sum_5760, source_chunk_5760]
  decide +kernel
private theorem source_chunk_5888 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2349 5013 (5888+d)) = ![180608,1074713792,169325888,1126917717704512,6706018992935031776,1056780474082313120,1007825622784,158994946240] := by decide +kernel
private theorem source_sum_6016 : affineMoments 1048575 2349 5013 6016 = ![10873189,37496060650,844791544,39317419686634243,159064357880230809134,5003259581281476776,4771485913312,536545903240] := by
  rw [show 6016=5888+128 from rfl, moments_add, source_sum_5888, source_chunk_5888]
  decide +kernel
private theorem source_chunk_6016 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2349 5013 (6016+d)) = ![164224,998225088,174970176,1046713591324480,6362616569203065824,1115441335893447584,1063769052928,186643560640] := by decide +kernel
private theorem source_sum_6144 : affineMoments 1048575 2349 5013 6144 = ![11037413,38494285738,1019761720,40364133277958723,165426974449433874958,6118700917174924360,5835254966240,723189463880] := by
  rw [show 6144=6016+128 from rfl, moments_add, source_sum_6016, source_chunk_6016]
  decide +kernel
private theorem source_chunk_6144 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2349 5013 (6144+d)) = ![147840,917542080,176420160,962111424724800,5971381054454346720,1148316482308924320,1095121278720,210727016640] := by decide +kernel
private theorem source_sum_6272 : affineMoments 1048575 2349 5013 6272 = ![11185253,39411827818,1196181880,41326244702683523,171398355503888221678,7267017399483848680,6930376244960,933916480520] := by
  rw [show 6272=6144+128 from rfl, moments_add, source_sum_6144, source_chunk_6144]
  decide +kernel
private theorem source_chunk_6272 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2349 5013 (6272+d)) = ![131456,832664768,173675840,873111217905472,5530623601244529632,1153717065884398496,1100271687424,229634701504] := by decide +kernel
private theorem source_sum_6400 : affineMoments 1048575 2349 5013 6400 = ![11316709,40244492586,1369857720,42199355920588995,176928979105132751310,8420734465368247176,8030647932384,1163551182024] := by
  rw [show 6400=6272+128 from rfl, moments_add, source_sum_6272, source_chunk_6272]
  decide +kernel
private theorem source_chunk_6400 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2349 5013 (6400+d)) = ![115072,743593152,166737216,779712970866496,5038655362129269728,1129954239175525280,1077609666304,241756002496] := by decide +kernel
private theorem source_sum_6528 : affineMoments 1048575 2349 5013 6528 = ![11431781,40988085738,1536594936,42979068891455491,181967634467262021038,9550688704543772456,9108257598688,1405307184520] := by
  rw [show 6528=6400+128 from rfl, moments_add, source_sum_6400, source_chunk_6400]
  decide +kernel
private theorem source_chunk_6528 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2349 5013 (6528+d)) = ![98688,650327232,155604288,681916683607872,4493787489664222176,1075339154737959840,1025524602624,245480306880] := by decide +kernel
private theorem source_sum_6656 : affineMoments 1048575 2349 5013 6656 = ![11530469,41638412970,1692199224,43660985575063363,186461421956926243214,10626027859281732296,10133782201312,1650787491400] := by
  rw [show 6656=6528+128 from rfl, moments_add, source_sum_6528, source_chunk_6528]
  decide +kernel
private theorem source_chunk_6656 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2349 5013 (6656+d)) = ![82304,552867008,140277056,579722356129600,3894331136405042144,988182965127357344,942405883648,239197001920] := by decide +kernel
private theorem source_sum_6784 : affineMoments 1048575 2349 5013 6784 = ![11612773,42191279978,1832476280,44240707931192963,190355753093331285358,11614210824409089640,11076188084960,1889984493320] := by
  rw [show 6784=6656+128 from rfl, moments_add, source_sum_6656, source_chunk_6656]
  decide +kernel
private theorem source_chunk_6784 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2349 5013 (6784+d)) = ![65920,451212480,120755520,473129988431680,3238597454907384800,866796822899372960,826642896640,221295474880] := by decide +kernel
private theorem source_sum_6912 : affineMoments 1048575 2349 5013 6912 = ![11678693,42642492458,1953231800,44713837919624643,193594350548238670158,12481007647308462600,11902830981600,2111279968200] := by
  rw [show 6912=6784+128 from rfl, moments_add, source_sum_6784, source_chunk_6784]
  decide +kernel
private theorem source_chunk_6912 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2349 5013 (6912+d)) = ![49536,345363648,97039680,362139580514112,2524897597726905312,709491880609661856,676625028864,190165113024] := by decide +kernel
private theorem source_sum_7040 : affineMoments 1048575 2349 5013 7040 = ![11728229,42987856106,2050271480,45075977500138755,196119248145965575470,13190499527918124456,12579456010464,2301445081224] := by
  rw [show 7040=6912+128 from rfl, moments_add, source_sum_6912, source_chunk_6912]
  decide +kernel
private theorem source_chunk_7040 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2349 5013 (7040+d)) = ![33152,235320512,69129536,246751132376896,1751542717419258848,514579290813879200,490741667584,144195303616] := by decide +kernel
private theorem source_sum_7168 : affineMoments 1048575 2349 5013 7168 = ![11761381,43223176618,2119401016,45322728632515651,197870790863384834318,13705078818732003656,13070197678048,2445640384840] := by
  rw [show 7168=7040+128 from rfl, moments_add, source_sum_7040, source_chunk_7040]
  decide +kernel
private theorem source_chunk_7168 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2349 5013 (7168+d)) = ![16768,121083072,37025088,126964644020032,916843966540100576,280370206067680160,267382200064,81775433920] := by decide +kernel
private theorem source_sum_7296 : affineMoments 1048575 2349 5013 7296 = ![11778149,43344259690,2156426104,45449693276535683,198787634829924934894,13985449024799683816,13337579878112,2527415818760] := by
  rw [show 7296=7168+128 from rfl, moments_add, source_sum_7168, source_chunk_7168]
  decide +kernel
private theorem source_chunk_7296 : (∑ d∈Finset.range 67,affineMomentAt 1048575 2349 5013 (7296+d)) = ![2244,16421218,5172046,17218873443310,126005432270000789,39687219698687759,37848729688,11921263090] := by decide +kernel
private theorem source_sum_7363 : affineMoments 1048575 2349 5013 7363 = ![11780393,43360680908,2161598150,45466912149978993,198913640262194935683,14025136244498371575,13375428607800,2539337081850] := by
  rw [show 7363=7296+67 from rfl, moments_add, source_sum_7296, source_chunk_7296]
  decide +kernel
private theorem source_moments : affineMoments 1048575 2349 5013 7363 = ![11780393,43360680908,2161598150,45466912149978993,198913640262194935683,14025136244498371575,13375428607800,2539337081850] := source_sum_7363
private theorem cofactor_chunk_0 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2348 5009 (0+d)) = ![8256,699008,0,732961964096,69997867571168,0,0,0] := by decide +kernel
private theorem cofactor_sum_128 : affineMoments 1048575 2348 5009 128 = ![8256,699008,0,732961964096,69997867571168,0,0,0] := by
  simpa only [zero_add,affineMoments] using cofactor_chunk_0
private theorem cofactor_chunk_128 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2348 5009 (128+d)) = ![24640,4893312,0,5131002183744,1052951266740192,0,0,0] := by decide +kernel
private theorem cofactor_sum_256 : affineMoments 1048575 2348 5009 256 = ![32896,5592320,0,5863964147840,1122949134311360,0,0,0] := by
  rw [show 256=128+128 from rfl, moments_add, cofactor_sum_128, cofactor_chunk_128]
  decide +kernel
private theorem cofactor_chunk_256 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2348 5009 (256+d)) = ![41024,13281920,0,13927082623040,4566976812316640,0,0,0] := by decide +kernel
private theorem cofactor_sum_384 : affineMoments 1048575 2348 5009 384 = ![73920,18874240,0,19791046770880,5689925946628000,0,0,0] := by
  rw [show 384=256+128 from rfl, moments_add, cofactor_sum_256, cofactor_chunk_256]
  decide +kernel
private theorem cofactor_chunk_384 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2348 5009 (384+d)) = ![57408,25864832,0,27121203281984,12300921948645344,0,0,0] := by decide +kernel
private theorem cofactor_sum_512 : affineMoments 1048575 2348 5009 512 = ![131328,44739072,0,46912250052864,17990847895273344,0,0,0] := by
  rw [show 512=384+128 from rfl, moments_add, cofactor_sum_384, cofactor_chunk_384]
  decide +kernel
private theorem cofactor_chunk_512 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2348 5009 (512+d)) = ![73792,42642048,0,44713364160576,25943634120071136,0,0,0] := by decide +kernel
private theorem cofactor_sum_640 : affineMoments 1048575 2348 5009 640 = ![205120,87381120,0,91625614213440,43934482015344480,0,0,0] := by
  rw [show 640=512+128 from rfl, moments_add, cofactor_sum_512, cofactor_chunk_512]
  decide +kernel
private theorem cofactor_chunk_640 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2348 5009 (640+d)) = ![90176,63613568,0,66703565258816,47183960770938848,0,0,0] := by decide +kernel
private theorem cofactor_sum_768 : affineMoments 1048575 2348 5009 768 = ![295296,150994688,0,158329179472256,91118442786283328,0,0,0] := by
  rw [show 768=640+128 from rfl, moments_add, cofactor_sum_640, cofactor_chunk_640]
  decide +kernel
private theorem cofactor_chunk_768 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2348 5009 (768+d)) = ![106560,88779392,0,93091806576704,77710749345593312,0,0,0] := by decide +kernel
private theorem cofactor_sum_896 : affineMoments 1048575 2348 5009 896 = ![401856,239774080,0,251420986048960,168829192131876640,0,0,0] := by
  rw [show 896=768+128 from rfl, moments_add, cofactor_sum_768, cofactor_chunk_768]
  decide +kernel
private theorem cofactor_chunk_896 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2348 5009 (896+d)) = ![122944,118139520,0,123878088114240,119212847288379360,0,0,0] := by decide +kernel
private theorem cofactor_sum_1024 : affineMoments 1048575 2348 5009 1024 = ![524800,357913600,0,375299074163200,288042039420256000,0,0,0] := by
  rw [show 1024=896+128 from rfl, moments_add, cofactor_sum_896, cofactor_chunk_896]
  decide +kernel
private theorem cofactor_chunk_1024 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2348 5009 (1024+d)) = ![139328,151693952,0,159062409871424,173379102043641824,0,0,0] := by decide +kernel
private theorem cofactor_sum_1152 : affineMoments 1048575 2348 5009 1152 = ![664128,509607552,0,534361484034624,461421141463897824,0,0,0] := by
  rw [show 1152=1024+128 from rfl, moments_add, cofactor_sum_1024, cofactor_chunk_1024]
  decide +kernel
private theorem cofactor_chunk_1152 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2348 5009 (1152+d)) = ![155712,189442688,0,198644771848256,241898361055725536,0,0,0] := by decide +kernel
private theorem cofactor_sum_1280 : affineMoments 1048575 2348 5009 1280 = ![819840,699050240,0,733006255882880,703319502519623360,0,0,0] := by
  rw [show 1280=1152+128 from rfl, moments_add, cofactor_sum_1152, cofactor_chunk_1152]
  decide +kernel
private theorem cofactor_chunk_1280 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2348 5009 (1280+d)) = ![172096,231385728,0,242625174044736,326459471768975328,0,0,0] := by decide +kernel
private theorem cofactor_sum_1408 : affineMoments 1048575 2348 5009 1408 = ![991936,930435968,0,975631429927616,1029778974288598688,0,0,0] := by
  rw [show 1408=1280+128 from rfl, moments_add, cofactor_sum_1280, cofactor_chunk_1280]
  decide +kernel
private theorem cofactor_chunk_1408 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2348 5009 (1408+d)) = ![188480,277523072,0,291003616460864,428751281627736032,0,0,0] := by decide +kernel
private theorem cofactor_sum_1536 : affineMoments 1048575 2348 5009 1536 = ![1180416,1207959040,0,1266635046388480,1458530255916334720,0,0,0] := by
  rw [show 1536=1408+128 from rfl, moments_add, cofactor_sum_1408, cofactor_chunk_1408]
  decide +kernel
private theorem cofactor_chunk_1536 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2348 5009 (1536+d)) = ![204864,327854720,0,343780099096640,550462638076352480,0,0,0] := by decide +kernel
private theorem cofactor_sum_1664 : affineMoments 1048575 2348 5009 1664 = ![1385280,1535813760,0,1610415145485120,2008992893992687200,0,0,0] := by
  rw [show 1664=1536+128 from rfl, moments_add, cofactor_sum_1536, cofactor_chunk_1536]
  decide +kernel
private theorem cofactor_chunk_1664 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2348 5009 (1664+d)) = ![221248,382380672,0,400954621952064,693282388559169504,0,0,0] := by decide +kernel
private theorem cofactor_sum_1792 : affineMoments 1048575 2348 5009 1792 = ![1606528,1918194432,0,2011369767437184,2702275282551856704,0,0,0] := by
  rw [show 1792=1664+128 from rfl, moments_add, cofactor_sum_1664, cofactor_chunk_1664]
  decide +kernel
private theorem cofactor_chunk_1792 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2348 5009 (1792+d)) = ![237632,441100928,0,462527185027136,858899380520531936,0,0,0] := by decide +kernel
private theorem cofactor_sum_1920 : affineMoments 1048575 2348 5009 1920 = ![1844160,2359295360,0,2473896952464320,3561174663072388640,0,0,0] := by
  rw [show 1920=1792+128 from rfl, moments_add, cofactor_sum_1792, cofactor_chunk_1792]
  decide +kernel
private theorem cofactor_chunk_1920 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2348 5009 (1920+d)) = ![254016,504015488,0,528497788321856,1049002461404784608,0,0,0] := by decide +kernel
private theorem cofactor_sum_2048 : affineMoments 1048575 2348 5009 2048 = ![2098176,2863310848,0,3002394740786176,4610177124477173248,0,0,0] := by
  rw [show 2048=1920+128 from rfl, moments_add, cofactor_sum_1920, cofactor_chunk_1920]
  decide +kernel
private theorem cofactor_chunk_2048 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2348 5009 (2048+d)) = ![270400,571124352,0,598866431836224,1265280478656272352,0,0,0] := by decide +kernel
private theorem cofactor_sum_2176 : affineMoments 1048575 2348 5009 2176 = ![2368576,3434435200,0,3601261172622400,5875457603133445600,0,0,0] := by
  rw [show 2176=2048+128 from rfl, moments_add, cofactor_sum_2048, cofactor_chunk_2048]
  decide +kernel
private theorem cofactor_chunk_2176 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2348 5009 (2176+d)) = ![286784,642427520,0,673633115570240,1509422279719340000,0,0,0] := by decide +kernel
private theorem cofactor_sum_2304 : affineMoments 1048575 2348 5009 2304 = ![2655360,4076862720,0,4274894288192640,7384879882852785600,0,0,0] := by
  rw [show 2304=2176+128 from rfl, moments_add, cofactor_sum_2176, cofactor_chunk_2176]
  decide +kernel
private theorem cofactor_chunk_2304 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2348 5009 (2304+d)) = ![299640,709445430,0,743906391182268,1761744631231697595,0,0,0] := by decide +kernel
private theorem cofactor_sum_2432 : affineMoments 1048575 2348 5009 2432 = ![2955000,4786308150,0,5018800679374908,9146624514084483195,0,0,0] := by
  rw [show 2432=2304+128 from rfl, moments_add, cofactor_sum_2304, cofactor_chunk_2304]
  decide +kernel
private theorem cofactor_chunk_2432 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2348 5009 (2432+d)) = ![300608,750167232,0,786606252455744,1963406159766751488,0,0,0] := by decide +kernel
private theorem cofactor_sum_2560 : affineMoments 1048575 2348 5009 2560 = ![3255608,5536475382,0,5805406931830652,11110030673851234683,0,0,0] := by
  rw [show 2560=2432+128 from rfl, moments_add, cofactor_sum_2432, cofactor_chunk_2432]
  decide +kernel
private theorem cofactor_chunk_2560 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2348 5009 (2560+d)) = ![300608,788645056,0,826953136756544,2169941806749272320,0,0,0] := by decide +kernel
private theorem cofactor_sum_2688 : affineMoments 1048575 2348 5009 2688 = ![3556216,6325120438,0,6632360068587196,13279972480600507003,0,0,0] := by
  rw [show 2688=2560+128 from rfl, moments_add, cofactor_sum_2560, cofactor_chunk_2560]
  decide +kernel
private theorem cofactor_chunk_2688 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2348 5009 (2688+d)) = ![300608,827122880,0,867300021057344,2386806256112797952,0,0,0] := by decide +kernel
private theorem cofactor_sum_2816 : affineMoments 1048575 2348 5009 2816 = ![3856824,7152243318,0,7499660089644540,15666778736713304955,0,0,0] := by
  rw [show 2816=2688+128 from rfl, moments_add, cofactor_sum_2688, cofactor_chunk_2688]
  decide +kernel
private theorem cofactor_chunk_2816 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2348 5009 (2816+d)) = ![300608,865600704,0,907646905358144,2613999507857328384,0,0,0] := by decide +kernel
private theorem cofactor_sum_2944 : affineMoments 1048575 2348 5009 2944 = ![4157432,8017844022,0,8407306995002684,18280778244570633339,0,0,0] := by
  rw [show 2944=2816+128 from rfl, moments_add, cofactor_sum_2816, cofactor_chunk_2816]
  decide +kernel
private theorem cofactor_chunk_2944 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2348 5009 (2944+d)) = ![300608,904078528,0,947993789658944,2851521561982863616,0,0,0] := by decide +kernel
private theorem cofactor_sum_3072 : affineMoments 1048575 2348 5009 3072 = ![4458040,8921922550,0,9355300784661628,21132299806553496955,0,0,0] := by
  rw [show 3072=2944+128 from rfl, moments_add, cofactor_sum_2944, cofactor_chunk_2944]
  decide +kernel
private theorem cofactor_chunk_3072 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2348 5009 (3072+d)) = ![300608,942556352,0,988340673959744,3099372418489403648,0,0,0] := by decide +kernel
private theorem cofactor_sum_3200 : affineMoments 1048575 2348 5009 3200 = ![4758648,9864478902,0,10343641458621372,24231672225042900603,0,0,0] := by
  rw [show 3200=3072+128 from rfl, moments_add, cofactor_sum_3072, cofactor_chunk_3072]
  decide +kernel
private theorem cofactor_chunk_3200 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2348 5009 (3200+d)) = ![300608,981034176,0,1028687558260544,3357552077376948480,0,0,0] := by decide +kernel
private theorem cofactor_sum_3328 : affineMoments 1048575 2348 5009 3328 = ![5059256,10845513078,0,11372329016881916,27589224302419849083,0,0,0] := by
  rw [show 3328=3200+128 from rfl, moments_add, cofactor_sum_3200, cofactor_chunk_3200]
  decide +kernel
private theorem cofactor_chunk_3328 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2348 5009 (3328+d)) = ![300608,1019512000,0,1069034442561344,3626060538645498112,0,0,0] := by decide +kernel
private theorem cofactor_sum_3456 : affineMoments 1048575 2348 5009 3456 = ![5359864,11865025078,0,12441363459443260,31215284841065347195,0,0,0] := by
  rw [show 3456=3328+128 from rfl, moments_add, cofactor_sum_3328, cofactor_chunk_3328]
  decide +kernel
private theorem cofactor_chunk_3456 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2348 5009 (3456+d)) = ![300608,1057989824,0,1109381326862144,3904897802295052544,0,0,0] := by decide +kernel
private theorem cofactor_sum_3584 : affineMoments 1048575 2348 5009 3584 = ![5660472,12923014902,0,13550744786305404,35120182643360399739,0,0,0] := by
  rw [show 3584=3456+128 from rfl, moments_add, cofactor_sum_3456, cofactor_chunk_3456]
  decide +kernel
private theorem cofactor_chunk_3584 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2348 5009 (3584+d)) = ![300608,1096467648,0,1149728211162944,4194063868325611776,0,0,0] := by decide +kernel
private theorem cofactor_sum_3712 : affineMoments 1048575 2348 5009 3712 = ![5961080,14019482550,0,14700472997468348,39314246511686011515,0,0,0] := by
  rw [show 3712=3584+128 from rfl, moments_add, cofactor_sum_3584, cofactor_chunk_3584]
  decide +kernel
private theorem cofactor_chunk_3712 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2348 5009 (3712+d)) = ![300608,1134945472,0,1190075095463744,4493558736737175808,0,0,0] := by decide +kernel
private theorem cofactor_sum_3840 : affineMoments 1048575 2348 5009 3840 = ![6261688,15154428022,0,15890548092932092,43807805248423187323,0,0,0] := by
  rw [show 3840=3712+128 from rfl, moments_add, cofactor_sum_3712, cofactor_chunk_3712]
  decide +kernel
private theorem cofactor_chunk_3840 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2348 5009 (3840+d)) = ![300608,1173423296,0,1230421979764544,4803382407529744640,0,0,0] := by decide +kernel
private theorem cofactor_sum_3968 : affineMoments 1048575 2348 5009 3968 = ![6562296,16327851318,0,17120970072696636,48611187655952931963,0,0,0] := by
  rw [show 3968=3840+128 from rfl, moments_add, cofactor_sum_3840, cofactor_chunk_3840]
  decide +kernel
private theorem cofactor_chunk_3968 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2348 5009 (3968+d)) = ![300608,1211901120,0,1270768864065344,5123534880703318272,0,0,0] := by decide +kernel
private theorem cofactor_sum_4096 : affineMoments 1048575 2348 5009 4096 = ![6862904,17539752438,0,18391738936761980,53734722536656250235,0,0,0] := by
  rw [show 4096=3968+128 from rfl, moments_add, cofactor_sum_3968, cofactor_chunk_3968]
  decide +kernel
private theorem cofactor_chunk_4096 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2348 5009 (4096+d)) = ![300608,1250378944,0,1311115748366144,5454016156257896704,0,0,0] := by decide +kernel
private theorem cofactor_sum_4224 : affineMoments 1048575 2348 5009 4224 = ![7163512,18790131382,0,19702854685128124,59188738692914146939,0,0,0] := by
  rw [show 4224=4096+128 from rfl, moments_add, cofactor_sum_4096, cofactor_chunk_4096]
  decide +kernel
private theorem cofactor_chunk_4224 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2348 5009 (4224+d)) = ![300608,1288856768,0,1351462632666944,5794826234193479936,0,0,0] := by decide +kernel
private theorem cofactor_sum_4352 : affineMoments 1048575 2348 5009 4352 = ![7464120,20078988150,0,21054317317795068,64983564927107626875,0,0,0] := by
  rw [show 4352=4224+128 from rfl, moments_add, cofactor_sum_4224, cofactor_chunk_4224]
  decide +kernel
private theorem cofactor_chunk_4352 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2348 5009 (4352+d)) = ![300608,1327334592,0,1391809516967744,6145965114510067968,0,0,0] := by decide +kernel
private theorem cofactor_sum_4480 : affineMoments 1048575 2348 5009 4480 = ![7764728,21406322742,0,22446126834762812,71129530041617694843,0,0,0] := by
  rw [show 4480=4352+128 from rfl, moments_add, cofactor_sum_4352, cofactor_chunk_4352]
  decide +kernel
private theorem cofactor_chunk_4480 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2348 5009 (4480+d)) = ![300608,1365812416,0,1432156401268544,6507432797207660800,0,0,0] := by decide +kernel
private theorem cofactor_sum_4608 : affineMoments 1048575 2348 5009 4608 = ![8065336,22772135158,0,23878283236031356,77636962838825355643,0,0,0] := by
  rw [show 4608=4480+128 from rfl, moments_add, cofactor_sum_4480, cofactor_chunk_4480]
  decide +kernel
private theorem cofactor_chunk_4608 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2348 5009 (4608+d)) = ![300608,1404290240,0,1472503285569344,6879229282286258432,0,0,0] := by decide +kernel
private theorem cofactor_sum_4736 : affineMoments 1048575 2348 5009 4736 = ![8365944,24176425398,0,25350786521600700,84516192121111614075,0,0,0] := by
  rw [show 4736=4608+128 from rfl, moments_add, cofactor_sum_4608, cofactor_chunk_4608]
  decide +kernel
private theorem cofactor_chunk_4736 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2348 5009 (4736+d)) = ![300608,1442768064,0,1512850169870144,7261354569745860864,0,0,0] := by decide +kernel
private theorem cofactor_sum_4864 : affineMoments 1048575 2348 5009 4864 = ![8666552,25619193462,0,26863636691470844,91777546690857474939,0,0,0] := by
  rw [show 4864=4736+128 from rfl, moments_add, cofactor_sum_4736, cofactor_chunk_4736]
  decide +kernel
private theorem cofactor_chunk_4864 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2348 5009 (4864+d)) = ![300608,1481245888,0,1553197054170944,7653808659586468096,0,0,0] := by decide +kernel
private theorem cofactor_sum_4992 : affineMoments 1048575 2348 5009 4992 = ![8967160,27100439350,0,28416833745641788,99431355350443943035,0,0,0] := by
  rw [show 4992=4864+128 from rfl, moments_add, cofactor_sum_4864, cofactor_chunk_4864]
  decide +kernel
private theorem cofactor_chunk_4992 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2348 5009 (4992+d)) = ![294503,1488694032,13887830,1561006991987559,7891212756806145108,74011624808343255,70583069040,1018928570] := by decide +kernel
private theorem cofactor_sum_5120 : affineMoments 1048575 2348 5009 5120 = ![9261663,28589133382,13887830,29977840737629347,107322568107250088143,74011624808343255,70583069040,1018928570] := by
  rw [show 5120=4992+128 from rfl, moments_add, cofactor_sum_4992, cofactor_chunk_4992]
  decide +kernel
private theorem cofactor_chunk_5120 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2348 5009 (5120+d)) = ![278272,1442248128,48383680,1512304980003968,7838481227431122912,263345582591247200,251146216320,8792363200] := by decide +kernel
private theorem cofactor_sum_5248 : affineMoments 1048575 2348 5009 5248 = ![9539935,30031381510,62271510,31490145717633315,115161049334681211055,337357207399590455,321729285360,9811291770] := by
  rw [show 5248=5120+128 from rfl, moments_add, cofactor_sum_5120, cofactor_chunk_5120]
  decide +kernel
private theorem cofactor_chunk_5248 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2348 5009 (5248+d)) = ![261888,1390843328,79046336,1458403195743360,7745710023910746080,440568416432255840,420159284096,24216187072] := by decide +kernel
private theorem cofactor_sum_5376 : affineMoments 1048575 2348 5009 5376 = ![9801823,31422224838,141317846,32948548913376675,122906759358591957135,777925623831846295,741888569456,34027478842] := by
  rw [show 5376=5248+128 from rfl, moments_add, cofactor_sum_5248, cofactor_chunk_5248]
  decide +kernel
private theorem cofactor_chunk_5376 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2348 5009 (5376+d)) = ![245504,1335244224,105514688,1400103371263104,7615216823844878304,602099037187990368,574207075200,45684003008] := by decide +kernel
private theorem cofactor_sum_5504 : affineMoments 1048575 2348 5009 5504 = ![10047327,32757469062,246832534,34348652284639779,130521976182436835439,1380024661019836663,1316095644656,79711481850] := by
  rw [show 5504=5376+128 from rfl, moments_add, cofactor_sum_5376, cofactor_chunk_5376]
  decide +kernel
private theorem cofactor_chunk_5504 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2348 5009 (5504+d)) = ![229120,1275450816,127788736,1337405506563200,7445312779789174752,746248597414105952,711678976896,71585198272] := by decide +kernel
private theorem cofactor_sum_5632 : affineMoments 1048575 2348 5009 5632 = ![10276447,34032919878,374621270,35686057791202979,137967288962226010191,2126273258433942615,2027774621552,151296680122] := by
  rw [show 5632=5504+128 from rfl, moments_add, cofactor_sum_5504, cofactor_chunk_5504]
  decide +kernel
private theorem cofactor_chunk_5632 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2348 5009 (5632+d)) = ![212736,1211463104,145868480,1270309601643648,7234309044299290592,871328249666257760,830964376448,100309160128] := by decide +kernel
private theorem cofactor_sum_5760 : affineMoments 1048575 2348 5009 5760 = ![10489183,35244382982,520489750,36956367392846627,145201598006525300783,2997601508100200375,2858738998000,251605840250] := by
  rw [show 5760=5632+128 from rfl, moments_add, cofactor_sum_5632, cofactor_chunk_5632]
  decide +kernel
private theorem cofactor_chunk_5760 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2348 5009 (5760+d)) = ![196352,1143281088,159753920,1198815656504448,6980516769930880992,975649146500100960,930452661120,130245275840] := by decide +kernel
private theorem cofactor_sum_5888 : affineMoments 1048575 2348 5009 5888 = ![10685535,36387664070,680243670,38155183049351075,152182114776456181775,3973250654600301335,3789191659120,381851116090] := by
  rw [show 5888=5760+128 from rfl, moments_add, cofactor_sum_5760, cofactor_chunk_5760]
  decide +kernel
private theorem cofactor_chunk_5888 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2348 5009 (5888+d)) = ![179968,1070904768,169445056,1122923671145600,6682247109239601120,1057522440471290720,1008533218176,159782932672] := by decide +kernel
private theorem cofactor_sum_6016 : affineMoments 1048575 2348 5009 6016 = ![10865503,37458568838,849688726,39278106720496675,158864361885695782895,5030773095071592055,4797724877296,541634048762] := by
  rw [show 6016=5888+128 from rfl, moments_add, cofactor_sum_5888, cofactor_chunk_5888]
  decide +kernel
private theorem cofactor_chunk_6016 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2348 5009 (6016+d)) = ![163584,994334144,174941888,1042633645567104,6337811214781106144,1115259284135482208,1063595434880,187311517888] := by decide +kernel
private theorem cofactor_sum_6144 : affineMoments 1048575 2348 5009 6144 = ![11029087,38452902982,1024630614,40320740366063779,165202173100476889039,6146032379207074263,5861320312176,728945566650] := by
  rw [show 6144=6016+128 from rfl, moments_add, cofactor_sum_6016, cofactor_chunk_6016]
  decide +kernel
private theorem cofactor_chunk_6144 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2348 5009 (6144+d)) = ![147200,913569216,176244416,957945579768960,5945520239111051232,1147170830048330592,1094028698496,211220418752] := by decide +kernel
private theorem cofactor_sum_6272 : affineMoments 1048575 2348 5009 6272 = ![11176287,39366472198,1200875030,41278685945832739,171147693339587940271,7293203209255404855,6955349010672,940165985402] := by
  rw [show 6272=6144+128 from rfl, moments_add, cofactor_sum_6144, cofactor_chunk_6144]
  decide +kernel
private theorem cofactor_chunk_6272 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2348 5009 (6272+d)) = ![130816,828609984,173352640,868859473751168,5503685334785091552,1151568230765491040,1098222396288,229899022528] := by decide +kernel
private theorem cofactor_sum_6400 : affineMoments 1048575 2348 5009 6400 = ![11307103,40195082182,1374227670,42147545419583907,176651378674373031823,8444771440020895895,8053571406960,1170065007930] := by
  rw [show 6400=6272+128 from rfl, moments_add, cofactor_sum_6272, cofactor_chunk_6272]
  decide +kernel
private theorem cofactor_chunk_6400 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2348 5009 (6400+d)) = ![114432,739456448,166266560,775375327513728,5010617654358882272,1126762638842618720,1074565915520,241736716480] := by decide +kernel
private theorem cofactor_sum_6528 : affineMoments 1048575 2348 5009 6528 = ![11421535,40934538630,1540494230,42922920747097635,181661996328731914095,9571534078863514615,9128137322480,1411801724410] := by
  rw [show 6528=6400+128 from rfl, moments_add, cofactor_sum_6400, cofactor_chunk_6400]
  decide +kernel
private theorem cofactor_chunk_6528 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2348 5009 (6528+d)) = ![98048,646108608,154986176,677493141056640,4464628350388078560,1071065206835368800,1021448643456,245122887872] := by decide +kernel
private theorem cofactor_sum_6656 : affineMoments 1048575 2348 5009 6656 = ![11519583,41580647238,1695480406,43600413888154275,186126624679119992655,10642599285698883415,10149585965936,1656924612282] := by
  rw [show 6656=6528+128 from rfl, moments_add, cofactor_sum_6528, cofactor_chunk_6528]
  decide +kernel
private theorem cofactor_chunk_6656 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2348 5009 (6656+d)) = ![81664,548566464,139511488,575212914379904,3864028575428335584,982787087299396448,937259967360,238446923968] := by decide +kernel
private theorem cofactor_sum_6784 : affineMoments 1048575 2348 5009 6784 = ![11601247,42129213702,1834991894,44175626802534179,189990653254548328239,11625386372998279863,11086845933296,1895371536250] := by
  rw [show 6784=6656+128 from rfl, moments_add, cofactor_sum_6656, cofactor_chunk_6656]
  decide +kernel
private theorem cofactor_chunk_6784 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2348 5009 (6784+d)) = ![65280,446830016,119842496,468534647483520,3207129482035308512,860239432790356832,820389274496,220098212032] := by decide +kernel
private theorem cofactor_sum_6912 : affineMoments 1048575 2348 5009 6912 = ![11666527,42576043718,1954834390,44644161450017699,193197782736583636751,12485625805788636695,11907235207792,2115469748282] := by
  rw [show 6912=6784+128 from rfl, moments_add, cofactor_sum_6784, cofactor_chunk_6784]
  decide +kernel
private theorem cofactor_chunk_6912 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2348 5009 (6912+d)) = ![48896,340899264,95979200,357458340367488,2492242222764652512,701733395863905120,669225952128,188466139328] := by decide +kernel
private theorem cofactor_sum_7040 : affineMoments 1048575 2348 5009 7040 = ![11715423,42916942982,2050813590,45001619790385187,195690024959348289263,13187359201652541815,12576461159920,2303935887610] := by
  rw [show 7040=6912+128 from rfl, moments_add, cofactor_sum_6912, cofactor_chunk_6912]
  decide +kernel
private theorem cofactor_chunk_7040 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2348 5009 (7040+d)) = ![32512,230774208,67921600,241983993031808,1717677950172022752,505580129075696480,482159387520,141940093120] := by decide +kernel
private theorem cofactor_sum_7168 : affineMoments 1048575 2348 5009 7168 = ![11747935,43147717190,2118735190,45243603783416995,197407702909520312015,13692939330728238295,13058620547440,2445875980730] := by
  rw [show 7168=7040+128 from rfl, moments_add, cofactor_sum_7040, cofactor_chunk_7040]
  decide +kernel
private theorem cofactor_chunk_7168 : (∑ d∈Finset.range 128,affineMomentAt 1048575 2348 5009 (7168+d)) = ![16128,116454848,35669696,122111605476480,881747816813074400,270090784981386080,257578967936,78909460672] := by decide +kernel
private theorem cofactor_sum_7296 : affineMoments 1048575 2348 5009 7296 = ![11764063,43264172038,2154404886,45365715388893475,198289450726333386415,13963030115709624375,13316199515376,2524785441402] := by
  rw [show 7296=7168+128 from rfl, moments_add, cofactor_sum_7168, cofactor_chunk_7168]
  decide +kernel
private theorem cofactor_chunk_7296 : (∑ d∈Finset.range 62,affineMomentAt 1048575 2348 5009 (7296+d)) = ![1922,14061662,4434364,14744702758505,107875053558517895,34018837441166350,32442932324,10231203048] := by decide +kernel
private theorem cofactor_sum_7358 : affineMoments 1048575 2348 5009 7358 = ![11765985,43278233700,2158839250,45380460091651980,198397325779891904310,13997048953150790725,13348642447700,2535016644450] := by
  rw [show 7358=7296+62 from rfl, moments_add, cofactor_sum_7296, cofactor_chunk_7296]
  decide +kernel
private theorem cofactor_moments : affineMoments 1048575 2348 5009 7358 = ![11765985,43278233700,2158839250,45380460091651980,198397325779891904310,13997048953150790725,13348642447700,2535016644450] := cofactor_sum_7358
end ProximityPrize.SubmissionBinaryLower.B6409BetaMarked.Short
namespace ProximityPrize.SubmissionBinaryLower.B6409BetaMarked.Short

open P64Caps.Weighted B6407IntFarkas
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

abbrev base : ℕ := 1564
abbrev slopeCap : ℕ := 2349
abbrev regularDepth : ℕ := 777
abbrev finiteDepth : ℕ := 0
abbrev ordinateCap : ℕ := 5013
abbrev priceDegree : ℕ := 14409
abbrev priceWeight : ℕ := 15212869659
abbrev priceGap : ℕ := 49260878
abbrev auxSeed (q : ℕ) := 400000000*q
abbrev priceSeed (q : ℕ) := 400248994*q
abbrev priceBudget (q : ℕ) := 1159999000000000000*q

def priceWitness (q : ℕ) : CapWitness :=
  ⟨true,285,4868076995,200,413,433200,2888991922,4868135027*q,0,0⟩

theorem priced_check (q : ℕ) (hq : q=1 ∨ q=2) :
    B6409CapSound.allowance base priceDegree priceWeight priceGap q (priceSeed q)
      (priceBudget q) (priceWitness q)=true := by
  rcases hq with rfl|rfl <;> decide +kernel

theorem height_budget (q H : ℕ) (height : H≤106*q) :
    auxSeed q+slopeCap*H≤priceSeed q := by
  simp only [auxSeed,slopeCap,priceSeed]
  omega

/-- Spatial weight of the capturing resultant after dividing the regular locator. -/
def sourceWeight (nReg nThree nFinite : ℕ) : ℕ :=
  2*(base*1482188+regularDepth*(nReg+nThree)+finiteDepth*nFinite)-1

theorem cleaned_weight {W WF nReg nThree nFinite : ℕ}
    (wf : WF≤5540540) (three : nThree≤12258) (finite : nFinite≤73547)
    (raw : W+2*regularDepth*nReg≤sourceWeight nReg nThree nFinite+slopeCap*(WF-1048574)) :
    W≤priceWeight := by
  have raw' := raw.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left slopeCap (Nat.sub_le_sub_right wf 1048574))
    (sourceWeight nReg nThree nFinite))
  have pos : 1≤2*(base*1482188+regularDepth*(nReg+nThree)+finiteDepth*nFinite) := by
    exact (by decide : 1≤2*(base*1482188)).trans
      (Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
  unfold sourceWeight at raw'
  zify [pos] at raw' three finite ⊢
  norm_num [base,regularDepth,finiteDepth,slopeCap,priceWeight] at raw' ⊢
  linarith only [raw',three,finite]

/-- The agreement term cancels with the interpolation root budget after
removing the regular locator. Only finite-one misses add to the deficit. -/
theorem cleaned_deficit (W WF nReg nThree nFinite fits fitFinite : ℕ)
    (G lineSum charge : ℤ)
    (raw : W+2*regularDepth*nReg≤sourceWeight nReg nThree nFinite+slopeCap*(WF-1048574))
    (wf : 1048574≤WF) (finite : nFinite≤73547)
    (gap : G<20972) (rootGap : G=(WF:ℤ)-1048574-charge)
    (order : (2*base:ℤ)*fits+2*regularDepth*nThree+2*finiteDepth*fitFinite+slopeCap*charge≤lineSum) :
    (W:ℤ)-lineSum+2*base*(fits-1482188)≤priceGap := by
  have sp : 1≤2*(base*1482188+regularDepth*(nReg+nThree)+finiteDepth*nFinite) := by
    simp only [base,regularDepth,finiteDepth]
    omega
  unfold sourceWeight at raw
  zify [sp,wf] at raw
  simp only [base,regularDepth,finiteDepth,slopeCap,priceGap] at raw order ⊢
  omega

end ProximityPrize.SubmissionBinaryLower.B6409BetaMarked.Short
namespace ProximityPrize.SubmissionBinaryLower.B6409BetaMarked.Short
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

open B6407BetaMarked (finiteOnes finiteOnes_spec)

noncomputable def primary {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) (marks : Bool := true) :=
  base+(if i∈regular f then regularDepth else 0)+(if i∈three f then regularDepth else 0)+
    (if i∈finiteOnes f marks then finiteDepth else 0)

noncomputable def missed {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) (marks : Bool := true) :=
  (if i∈regular f then regularDepth else 0)+(if i∈finiteOnes f marks then finiteDepth else 0)

noncomputable def W {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (marks : Bool := true) : ℕ :=
  sourceWeight (regular f).card (three f).card (finiteOnes f marks).card

private theorem abstract_load {J : Type} [Fintype J] [DecidableEq J]
    (R F B A : Finset J) (all : B⊆A) (many : 1482188≤A.card) :
    sourceWeight R.card B.card F.card <
      ∑ i,if i∈A then 2*(1564+(if i∈R then 777 else 0)+(if i∈B then 777 else 0)+(if i∈F then 0 else 0))
        else 2*((if i∈R then 777 else 0)+(if i∈F then 0 else 0)) := by
  have h (i : J) :
      (if i∈A then 2*(1564+(if i∈R then 777 else 0)+(if i∈B then 777 else 0)+(if i∈F then 0 else 0))
        else 2*((if i∈R then 777 else 0)+(if i∈F then 0 else 0))) =
      ((if i∈A then 2*1564 else 0)+(if i∈R then 2*777 else 0)+(if i∈B then 2*777 else 0)+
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
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az) (many : 1482188≤Az.card) :
    W f marks<∑ i,if i∈Az then 2*primary f i marks else 2*missed f i marks :=
  abstract_load (regular f) (finiteOnes f marks) (three f) Az (all_three_fits d)
    many

theorem order_at (k r t b l : ℕ) (hk : k≤3)
    (eq : resultantOrder (1564+r+t+b) k 2349≤l+2*r) :
    (2*1564:ℤ)+2*t+2*b+2349*(2*(k:ℤ)-1)≤l := by
  interval_cases k <;> simp [resultantOrder] at eq <;> omega

open B6407BetaMarked (charge_identity)

theorem order_sum {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} {f : Model u₀ u₁ q}
    {Az : Finset I} (forced : three f⊆Az) (cap : ∀ i,f.k i≤3)
    (L : I→ℕ) (low : ∀ i,resultantOrder (primary f i marks) (f.k i) slopeCap≤
      L i+(if i∈regular f then 2*regularDepth else 0)) :
    (2*base:ℤ)*Az.card+2*regularDepth*(three f).card+
      2*finiteDepth*(Az∩finiteOnes f marks).card+slopeCap*(∑ i∈Az,(2*(f.k i:ℤ)-1))≤
      ∑ i∈Az,(L i:ℤ) := by
  classical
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

end ProximityPrize.SubmissionBinaryLower.B6409BetaMarked.Short
namespace ProximityPrize.SubmissionBinaryLower.B6409BetaMarked.Short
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

/-- Exact native dimension test at the true stabilized denominator, including
the degree-four finite-one tails and regular order-two misses. -/
def SurplusAt {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (d : K[X][X])
    (s J T H : ℕ) (marks : Bool := true) : Prop :=
  (∑ i,Fintype.card (Seeds (primary f i marks) s q T))+
    (regular f).card*Fintype.card (B6402RegularSystem.Tests 2341 s 777 J (T+s*H))+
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
      evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0 ∧ primary f i marks=2341 ∧ missed f i marks=777 := by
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
    (h : ∀ i,m i=2341) :
    (∑ i,Fintype.card (B6402RegularSystem.Tests (m i) s 777 J T)) =
      Fintype.card R*Fintype.card (B6402RegularSystem.Tests 2341 s 777 J T) := by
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
        (∑ j,Fintype.card (B6402RegularSystem.Tests (primary f (r j) marks) s 777 J (T+s*H)))+
        Fintype.card (ExceptionalRows (Fin (finiteOnes f marks).card) s (J+s) T H (fun _ => 0))+
        Fintype.card (GradedSlots wY (W f marks-wdeg wY f.F) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (seedDegree d)) <
      Fintype.card (GradedSlots wY (W f marks) s q T J d.natDegree (seedDegree d))+
        (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H)))+
        Fintype.card (ExceptionalColumns (Fin (finiteOnes f marks).card) s (J+s) T H (fun _ => 0) (fun _ => 4)) := by
    rw [tests_const _ s J _ (fun i => (regular_site (marks:=marks) f _ (rmem i)).2.2.1),Fintype.card_fin,f.fw]
    exact surplus
  have cover (i : I) (hi : i∈regular f) : ∃ j, r j=i ∧ (777:ℕ)=regularDepth := by
    obtain ⟨j,hj⟩ := ronto i hi
    exact ⟨j,hj,rfl⟩
  have mark (i : I) (non : missed f i marks≠0) :
      (∃ j,r j=i ∧ 777=missed f i marks) ∨ (∃ j,e j=i ∧ 0=missed f i marks) := by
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
    (fun _ => 777) (fun _ => 0) (fun _ => 1) cover mark f.fc f.F f.eq height f.irreducible f.slope f.invariant
    f.fw.le wf f.quartic f.ord f.degree f.lifted f.exactOrd (B6407HybridP64.linePow_natDegree_le u₀ u₁ q)
    d red.1 red.2.1 cd (fun i => (regular_site (marks:=marks) f _ (rmem i)).1) (fun i => (regular_site (marks:=marks) f _ (rmem i)).2.1)
    L (fun _ => 4) (fun _ => room) Ln (fun _ => by decide) Lb Lf budget
  rw [Fintype.card_fin] at loss
  exact ⟨Q,E,qn,qd,loss,seed,wt,ord,van⟩

end ProximityPrize.SubmissionBinaryLower.B6409BetaMarked.Short
namespace ProximityPrize.SubmissionBinaryLower.B6409BetaMarked.Short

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

/-- The exact source dimension minus the row and cofactor dimensions, with
truncated widths at the actual spatial and seed degrees of the denominator. -/
noncomputable def marginAtWith {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (tau h J T : ℕ) (marks : Bool := true) : ℤ :=
  let s := slopeCap
  let H := mixed q f.F
  let lhs :=
    (∑ i,Fintype.card (Seeds (primary f i marks) s q T))+
    (regular f).card*Fintype.card (B6402RegularSystem.Tests 2341 s 777 J (T+s*H))+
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

end ProximityPrize.SubmissionBinaryLower.B6409BetaMarked.Short


-- merged module BetaMarkedRows6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6409BetaMarked.Short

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
  (rankKerD m 2349 : ℤ)*(T+1)-q*localMoment m 2349-
    ((rankKerD (m-k) 2348:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 2348)

def groupedPrimary (q T H n₀ n₁ n₃ nReg nFin : ℕ) : ℤ :=
  let c := primaryCost q T H 1564 2
  let a := primaryCost q T H 1564 1
  2097152*c+(n₀:ℤ)*(primaryCost q T H 1564 0-c)+n₁*(a-c)+
    n₃*(primaryCost q T H 2341 3-c)+nReg*(primaryCost q T H 2341 2-c)+
    nFin*(primaryCost q T H 1564 1-a)

theorem primary_grouped {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} (f : Model u₀ u₁ q) (T H : ℕ)
    (cap : ∀ i,f.k i≤3) :
    (∑ i,primaryCost q T H (primary f i marks) (f.k i)) =
      groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
        (regular f).card (finiteOnes f marks).card := by
  classical
  let c := primaryCost q T H 1564 2
  let a := primaryCost q T H 1564 1
  have term (i : I) :
      primaryCost q T H (primary f i marks) (f.k i) =
      c+(if f.k i=0 then primaryCost q T H 1564 0-c else 0)+
        (if f.k i=1 then a-c else 0)+(if f.k i=3 then primaryCost q T H 2341 3-c else 0)+
        (if i∈regular f then primaryCost q T H 2341 2-c else 0)+
        (if i∈finiteOnes f marks then primaryCost q T H 1564 1-a else 0) := by
    have hi := cap i
    interval_cases k : f.k i <;>
      simp [primary,regular,three,finiteOnes,k,c,a,base,regularDepth,finiteDepth] <;>
      split_ifs <;> simp_all [Finset.mem_filter,c,a]
  simp only [term,Finset.sum_add_distrib,←Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
    BinaryLargeGap.index_card,count,groupedPrimary]
  rfl

private theorem seed_delta (q T H m k : ℕ) (height : H≤T)
    (p : q*(2349+2*m)≤T+1) (c : q*(2348+2*(m-k))≤T-H+1) :
    (Fintype.card (Seeds m 2349 q T):ℤ)-Fintype.card (Seeds (m-k) 2348 q (T-H))=
      primaryCost q T H m k := by
  have a := seeds_exact m 2349 q T p
  have b := seeds_exact (m-k) 2348 q (T-H) c
  unfold primaryCost
  zify [height] at a b
  omega

theorem primary_rows_exact_at {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (T H : ℕ) (wide : 27000*q≤T)
    (height : H≤106*q) (cap : ∀ i,f.k i≤3) :
    ((∑ i,Fintype.card (Seeds (primary f i marks) 2349 q T):ℕ):ℤ)-
      ((∑ i,Fintype.card (Seeds (primary f i marks-f.k i) 2348 q (T-H)):ℕ):ℤ)=
      groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
        (regular f).card (finiteOnes f marks).card := by
  have room (m k : ℕ) (hm : m≤3118) :
      H≤T ∧ q*(2349+2*m)≤T+1 ∧ q*(2348+2*(m-k))≤T-H+1 := by
    have sub := Nat.sub_le m k
    rcases hq with rfl|rfl <;> omega
  have eq (i : I) : (Fintype.card (Seeds (primary f i marks) 2349 q T):ℤ)-
      Fintype.card (Seeds (primary f i marks-f.k i) 2348 q (T-H))=primaryCost q T H (primary f i marks) (f.k i) := by
    have upper : primary f i marks≤3118 := by unfold primary; split_ifs <;> decide
    obtain ⟨h,p,c⟩ := room (primary f i marks) (f.k i) upper
    exact seed_delta q T H _ _ h p c
  rw [←primary_grouped (marks:=marks) f T H cap]
  simp only [Nat.cast_sum,←Finset.sum_sub_distrib,eq]

theorem primary_rows_exact {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (H : ℕ) (height : H≤106*q) (cap : ∀ i,f.k i≤3) :
    let T := auxSeed q
    ((∑ i,Fintype.card (Seeds (primary f i marks) 2349 q T):ℕ):ℤ)-
      ((∑ i,Fintype.card (Seeds (primary f i marks-f.k i) 2348 q (T-H)):ℕ):ℤ)=
      groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
        (regular f).card (finiteOnes f marks).card :=
  primary_rows_exact_at hq f (auxSeed q) H (Nat.mul_le_mul_right q (by decide)) height cap

theorem tail_debt (n T H : ℕ) (_ht : H≤T) :
    (Fintype.card (ExceptionalRows (Fin n) 2349 7362 T H (fun _ => 0)):ℤ)-
      Fintype.card (ExceptionalColumns (Fin n) 2349 7362 T H (fun _ => 0) (fun _ => 4))≤
      n*(0*((T:ℤ)+1)+0*H) := by
  simp [ExceptionalRows,ExceptionalColumns,Fintype.card_sigma]

end ProximityPrize.SubmissionBinaryLower.B6409BetaMarked.Short
namespace ProximityPrize.SubmissionBinaryLower.B6409BetaMarked.Short

open B6407GradedShear B6401ContactKerD B6402LocalMoments
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 2800000

def affineWeight (n₀ n₁ E f : ℤ) : ℤ := 7895258271-1554*(n₀+n₁+E)+0*f

def sourcePart (q h : ℕ) (W tau : ℤ) : ℤ :=
  let T : ℤ := 400000000*q
  (W+1)*((T+1)*11780393-q*43360680908-h*2161598150)-
    (T+1)*45466912149978993+q*198913640262194935683+h*14025136244498371575-
    tau*((T+1)*2161598150-q*13375428607800-h*2539337081850)

def cofactorPart (q H h : ℕ) (W WF tau : ℤ) : ℤ :=
  let T : ℤ := 400000000*q
  (W-WF+2)*((T-H+1)*11765985-q*43278233700-h*2158839250)-
    (T-H+1)*45380460091651980+q*198397325779891904310+h*13997048953150790725-
    tau*((T-H+1)*2158839250-q*13348642447700-h*2535016644450)

def affineDebt (q H : ℕ) (n₀ n₁ n₃ nReg f : ℤ) : ℤ :=
  let T : ℕ := 400000000*q
  let c := primaryCost q T H 1564 2
  let a := primaryCost q T H 1564 1
  2097152*c+n₀*(primaryCost q T H 1564 0-c)+n₁*(a-c)+
    n₃*(primaryCost q T H 2341 3-c)+nReg*(primaryCost q T H 2341 2-c)+
    f*(primaryCost q T H 1564 1-a)+
    nReg*2686089*((T:ℤ)+2349*H+1)+f*(0*((T:ℤ)+1)+0*H)

def rawMargin (q H h : ℕ) (t n₀ n₁ n₃ E f tau : ℤ) : ℤ :=
  let W := affineWeight n₀ n₁ E f
  sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau-
    2*affineDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) f

/-- Both spatial rooms and the three height-triangle vertex budgets. -/
def AffinePass (q : ℕ) (t n₀ n₁ n₃ E f tau : ℤ) : Prop :=
  (1048575*(5013+2349)+2349*tau≤affineWeight n₀ n₁ E f) ∧
  (1048575*(5013+2349-5)+2348*tau≤affineWeight n₀ n₁ E f-(t+5242874)) ∧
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

end ProximityPrize.SubmissionBinaryLower.B6409BetaMarked.Short
namespace ProximityPrize.SubmissionBinaryLower.B6409BetaMarked.Short

open B6407BetaMarked (finiteOnes finiteOnes_spec)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6402HardFactor B6402MixedDegree B6402PrimarySystem
open B6407NativeLabelAssembly B6407GradedShear B6407MixedGradedShear
open B6407GradedShear B6407HomogeneousShear B6407ScaledShearPullback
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
  have nz : 1≤2*(base*1482188+regularDepth*(r+n₃)+finiteDepth*f) :=
    (by decide : 1≤2*(base*1482188)).trans
      (Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
  unfold sourceWeight affineWeight
  push_cast [Nat.cast_sub nz]
  norm_num [base,regularDepth,finiteDepth]
  omega

private theorem widths_from_affine (q W WF tau : ℕ) (n₀ n₁ n₃ E f : ℤ)
    (w : (W:ℤ)=affineWeight n₀ n₁ E f)
    (pass : AffinePass q ((WF:ℤ)-5242874) n₀ n₁ n₃ E f tau) :
    1048575*7362+2349*tau≤W ∧ 1048575*7357+2348*tau≤W-WF := by
  obtain ⟨roomS,roomC,_⟩ := pass
  rw [← w] at roomS roomC
  omega

private theorem seed_room (q H h : ℕ) (hq : q=1 ∨ q=2) (height : H≤106*q) (bound : h+5*q≤H) :
    q*7362+h*2349≤auxSeed q+1 ∧
    q*7357+h*2348≤auxSeed q-H+1 ∧ H≤auxSeed q := by
  rcases hq with rfl|rfl <;> simp only [auxSeed] <;> omega

private theorem source_linear (q h W tau : ℕ) :
    rectangleDimension 1048575 W 2349 q (auxSeed q) 5013 tau h 1=sourcePart q h W tau := by
  rw [rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
  rw [source_moments]
  norm_num [sourcePart,auxSeed]

private theorem cofactor_linear (q H h W WF tau : ℕ) (hWF : WF≤W) (hH : H≤auxSeed q) :
    rectangleDimension 1048575 (W-WF) 2348 q (auxSeed q-H) 5009 tau h 2=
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

/-- The stored affine tests pay the actual native rectangular ticket,
with true denominator degree and the actual mixed seed height. -/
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
  have weight : (wt:ℤ)=affineWeight n₀ n₁ nE nF :=
    weight_affine nR n₀ n₁ n₃ nE nF part
  obtain ⟨sr,cr⟩ := widths_from_affine q wt f.WF tau n₀ n₁ n₃ nE nF weight pass
  have hW : f.WF≤wt := by omega
  have seed := (factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
  have Hhi : H≤106*q := height
  obtain ⟨sT,cT,hT⟩ := seed_room q H h hq Hhi seed
  have src := (rectangle_bounds 1048575 wt 2349 q T 5013 tau h (by decide) (by simpa only [Nat.mul_comm tau] using sr) sT).1
  have cof := (rectangle_bounds 1048575 (wt-f.WF) 2348 q (T-H) 5009 tau h (by decide) (by simpa only [Nat.mul_comm tau] using cr) cT).2
  rw [source_linear] at src
  rw [cofactor_linear _ _ _ _ _ _ hW hT] at cof
  have p := primary_rows_exact (marks:=marks) hq f H Hhi cap
  have ex := tail_debt nF T H hT
  have rr : (Fintype.card (B6402RegularSystem.Tests 2341 2349 777 5013 (T+2349*H)):ℤ)
      =2686089*((T:ℤ)+2349*H+1) := by
    rw [B6402RegularSystem.card_tests 2341 2349 777 5013 _ (by decide) (by decide)]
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
    show 2349-1=2348 by decide,show 5013-4=5009 by decide,
    show 5013+2349=7362 by decide,Nat.cast_add,Nat.cast_mul]
  unfold affineDebt at positive
  unfold groupedPrimary at p
  dsimp only [T,H,h,tau,n₀,n₁,n₃,nR,nF,nE,wt,auxSeed] at src cof p ex rr positive ⊢
  rw [rr]
  -- The primary row equalities, padded tail upper bound, and the two
  -- opposite spatial rounding estimates establish the strict native margin.
  linarith only [src,cof,p,ex,positive]

end ProximityPrize.SubmissionBinaryLower.B6409BetaMarked.Short
namespace ProximityPrize.SubmissionBinaryLower.B6409BetaMarked.Short

open B6407BetaMarked (finiteOnes finiteOnes_spec)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6402MixedDegree B6407NativeLabelAssembly
open B6407MixedTotal (regular three)
open B6407GradedShear B6407HomogeneousShear B6407ScaledShearPullback
open B6407HybridP64 (linePow)
open B6401FactorBound (G_val)
open P64LineOrder P64Caps.Weighted
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

theorem labels_of_surplus {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (height : mixed q f.F≤106*q) (wfLo : 5242874≤f.WF)
    (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den)
    (kcap : ∀ i,f.k i≤3) (hi : f.WF≤5540540) (n3 : (three f).card≤12258)
    (nFinite : (finiteOnes f marks).card≤73547)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (onF : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,1482188≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (forced : ∀ z∈S,three f⊆Az z)
    (bad : ∀ z∈S,B6407HybridP64.BadOn6407 u₀ u₁ (Az z))
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)<20972)
    (surplus : NativeSurplus f den marks) :
    S.card≤1160000000000000000*q := by
  classical
  let H := mixed q f.F
  have ht : H≤106*q := height
  have hT : H≤auxSeed q := ht.trans (Nat.mul_le_mul_right q (by decide))
  have wf : wY-1≤f.WF := (by decide : wY-1≤5242874).trans wfLo
  obtain ⟨Q,E,qn,qd,loss,zcap,weight,order,root⟩ := model_capture f den red
    slopeCap ordinateCap (auxSeed q) H (by decide) hT (by decide) le_rfl wf surplus
  have qw : weightedSupportDegree Q wY≤priceWeight := cleaned_weight hi n3 nFinite weight
  have zc (j a : ℕ) : ((Q.coeff j).coeff a).natDegree≤priceSeed q :=
    (zcap j a).trans (height_budget q H ht)
  have van (z : K) (hz : z∈S) (he : z∉E) : BCHKSSubstitutionVanish.triEval Q z (P z)=0 := by
    have fit (i : I) : i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z := by
      rw [B6407HybridP64.eval_linePow]
      exact agree z hz i
    have load := abstract_load (regular f) (finiteOnes f marks) (three f) (Az z) (forced z hz) (many z hz)
    exact root z he (P z) (Az z) (deg z hz) (onF z hz) fit load
  have deficit (z : K) (hz : z∈S) :
      (weightedSupportDegree Q wY:ℤ)-
        (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ))+
        2*(base:ℤ)*((Az z).card-1482188)≤priceGap := by
    have ch : G_val f.WF f.k (Az z)=(f.WF:ℤ)-1048574-∑ i∈Az z,(2*(f.k i:ℤ)-1) := by
      rw [←B6409Band1b.charge_gap]
      change (f.WF:ℤ)-(1048574:ℕ)-∑ i∈Az z,B6402ResidualGap.charge (f.k i)=_
      push_cast
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      unfold B6402ResidualGap.charge
      rw [min_eq_left (kcap i)]
    exact cleaned_deficit _ f.WF _ _ _ _ _ _ _ _
      weight wf nFinite (gap z hz) ch
      (order_sum (marks:=marks) (forced z hz) kcap
        (fun i => lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) order)
  let good := S\E
  have back {z : K} (hz : z∈good) : z∈S := (Finset.mem_sdiff.mp hz).1
  have family := B6409CapSound.priced_labels u₀ u₁ base priceDegree (priceSeed q) priceWeight priceGap q
    (priceBudget q) (priceWitness q) hq (priced_check q hq) Q qn qw qd zc good P Az
    (fun z hz => deg z (back hz))
    (fun z hz => van z (back hz) (Finset.mem_sdiff.mp hz).2)
    (fun z hz => many z (back hz))
    (fun z hz => agree z (back hz))
    (fun z hz => bad z (back hz)) (fun z hz => deficit z (back hz))
  have goodBound : good.card≤priceBudget q := by exact_mod_cast family
  have count : S.card≤good.card+E.card := Finset.card_le_card_sdiff_add_card
  have reg : (regular f).card≤2097152 :=
    (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
  have exc := loss.trans (Nat.mul_le_mul reg ht)
  unfold priceBudget at goodBound
  omega

theorem labels_or_affine_failure {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (height : mixed q f.F≤106*q) (wfLo : 5242874≤f.WF)
    (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den)
    (kcap : ∀ i,f.k i≤3) (hi : f.WF≤5540540) (n3 : (three f).card≤12258)
    (nFinite : (finiteOnes f marks).card≤73547)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (onF : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,1482188≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (forced : ∀ z∈S,three f⊆Az z)
    (bad : ∀ z∈S,B6407HybridP64.BadOn6407 u₀ u₁ (Az z))
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)<20972)
    : S.card≤1160000000000000000*q ∨ ¬AffinePassFor f den.natDegree marks := by
  by_cases pass : AffinePassFor f den.natDegree marks
  · exact Or.inl (labels_of_surplus hq f height wfLo den red kcap hi n3 nFinite
      S P Az deg onF many agree forced bad gap (surplus_of_affine hq f wfLo height kcap den red pass))
  · exact Or.inr pass

end ProximityPrize.SubmissionBinaryLower.B6409BetaMarked.Short

namespace ProximityPrize.SubmissionBinaryLower.B6409BetaMarked.Long
open B6401ContactKerD B6402LocalMoments
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500

private theorem localRows6848_4849 :
    rankKerD 6848 4849=165928843824 ∧ localMoment 6848 4849=1061344586499852 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem localRows6849_4849 :
    rankKerD 6849 4849=165983513450 ∧ localMoment 6849 4849=1061799500291125 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem localRows6850_4849 :
    rankKerD 6850 4849=166038192775 ∧ localMoment 6850 4849=1062254546939300 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem localRows6850_4850 :
    rankKerD 6850 4850=166063658450 ∧ localMoment 6850 4850=1062487861835100 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem localRows6941_4849 :
    rankKerD 6941 4849=171054611364 ∧ localMoment 6941 4849=1104222448115865 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem localRows6942_4850 :
    rankKerD 6942 4850=171136471428 ∧ localMoment 6942 4850=1104931866141532 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem localRows8597_4849 :
    rankKerD 8597 4849=276372163272 ∧ localMoment 8597 4849=2077344837328833 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem localRows8598_4849 :
    rankKerD 8598 4849=276443796449 ∧ localMoment 8598 4849=2078061770128852 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem localRows8600_4850 :
    rankKerD 8600 4850=276631109325 ∧ localMoment 8600 4850=2079939217399100 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)


/-- Coefficients of the exact finite LP margin at each of the height vertices. -/
def encodedCorner (q : ℕ) (corner : Fin 3) (t n₀ n₁ n₃ E f tau : ℤ) : ℤ :=
  if q=1 then
    ![
      -9945576595111638110265+39564851871295673*t+87478701660021746*n₀+43736152190752696*n₁-43584275352034546*n₃+1361655692250*E+88661891253208*f-4704241062358175*tau,
      -9954004856225501066959+39564841880855221*t+87482838905381894*n₀+43740300481336494*n₁-43567459027132792*n₃+5520989540500*E+87097003920016*f-4706160884682500*tau,
      -4979710427769340175992+19781461029265448*t+43743498253628447*n₀+21872229041605747*n₁-21783729513566396*n₃+4839295707750*E+43439216425008*f-2351160026073800*tau] corner
  else
    ![
      -9945576582684160243087+39564851821838047*t+87478701550672795*n₀+43736152136083070*n₁-43584275297551369*n₃+1361655692250*E+88661891142164*f-4704241056477550*tau,
      -9954004843798023199781+39564841831397595*t+87482838796032943*n₀+43740300426666868*n₁-43567458972649615*n₃+5520989540500*E+87097003808972*f-4706160878801875*tau,
      -9959420843111202484806+39562922009073270*t+87486996397907943*n₀+43744458028541868*n₁-43567458972649615*n₃+9678591415500*E+86878432738972*f-4702320046266975*tau] corner

def cornerScale (q : ℕ) (corner : Fin 3) : ℤ :=
  if q=1 then ![1,1,2] corner else ![2,2,2] corner

attribute [local irreducible] rankKerD localMoment in
theorem raw_margin_eq_corner (q : ℕ) (hq : q=1 ∨ q=2) (corner : Fin 3) (t n₀ n₁ n₃ E f tau : ℤ) :
    rawMargin q (![5*q,106*q,106*q] corner) (![0,0,101*q] corner) t n₀ n₁ n₃ E f tau=
      cornerScale q corner*encodedCorner q corner t n₀ n₁ n₃ E f tau := by
  rcases hq with rfl|rfl <;> fin_cases corner <;>
    norm_num [rawMargin,sourcePart,cofactorPart,affineWeight,affineDebt,primaryCost,
      cornerScale,encodedCorner,localRows6848_4849.1, localRows6848_4849.2, localRows6849_4849.1, localRows6849_4849.2, localRows6850_4849.1, localRows6850_4849.2, localRows6850_4850.1, localRows6850_4850.2, localRows6941_4849.1, localRows6941_4849.2, localRows6942_4850.1, localRows6942_4850.2, localRows8597_4849.1, localRows8597_4849.2, localRows8598_4849.1, localRows8598_4849.2, localRows8600_4850.1, localRows8600_4850.2] <;> ring

theorem corner_scale_pos (q : ℕ) (hq : q=1 ∨ q=2) (corner : Fin 3) :
    0<cornerScale q corner := by
  rcases hq with rfl|rfl <;> fin_cases corner <;> decide +kernel

/-- Integer failure conditions in the same order as the two room
and three margin tests. -/
theorem affine_failure (q : ℕ) (hq : q=1 ∨ q=2) (t n₀ n₁ n₃ E f tau : ℤ) :
    ¬AffinePass q t n₀ n₁ n₃ E f tau ↔
      affineWeight n₀ n₁ E f < 26476518750+4850*tau ∨
      affineWeight n₀ n₁ E f-(t+5242874) < 26471275875+4849*tau ∨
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
    show (1048575:ℤ)*(20400+4850)=26476518750 by decide,
    show (1048575:ℤ)*(20400+4850-5)=26471275875 by decide]

end ProximityPrize.SubmissionBinaryLower.B6409BetaMarked.Long

namespace ProximityPrize.SubmissionBinaryLower.B6409BetaMarked.Short
open B6401ContactKerD B6402LocalMoments
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500

private theorem localRows1562_2348 :
    rankKerD 1562 2348=3502603808 ∧ localMoment 1562 2348=7094191574987 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem localRows1563_2348 :
    rankKerD 1563 2348=3507495998 ∧ localMoment 1563 2348=7106143501505 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem localRows1564_2348 :
    rankKerD 1564 2348=3512392100 ∧ localMoment 1564 2348=7118109192395 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem localRows1564_2349 :
    rankKerD 1564 2349=3513615930 ∧ localMoment 1564 2349=7122259199925 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem localRows2338_2348 :
    rankKerD 2338 2348=8552862248 ∧ localMoment 2338 2348=21281137239005 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem localRows2339_2348 :
    rankKerD 2339 2348=8561090850 ∧ localMoment 2339 2348=21306826031595 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem localRows2341_2349 :
    rankKerD 2341 2349=8580303430 ∧ localMoment 2341 2349=21368985267870 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)


/-- Coefficients of the exact finite LP margin at each of the height vertices. -/
def encodedCorner (q : ℕ) (corner : Fin 3) (t n₀ n₁ n₃ E f tau : ℤ) : ℤ :=
  if q=1 then
    ![
      -571945116445621312878+2353175337351180*t+3791946342489024*n₀+1833517527764322*n₁-2216947927491608*n₃-123346500740400*E-551772005397525*tau,
      -1145397047053040828565+4706349486337875*t+7584340347574180*n₀+3667483707137380*n₁-4432619648947290*n₃-246243361649684*E-1103762053559300*tau,
      -1145903406181175553765+4706131443573625*t+7584773367964780*n₀+3667916727527980*n₁-4432619648947290*n₃-245810341259084*E-1103325689381900*tau] corner
  else
    ![
      -2287780462923198201004+9412701337638735*t+15167785350996450*n₀+7334070101889846*n₁-8867791698881406*n₃-493386002344662*E-2207088018831200*tau,
      -2290794091246794606622+9412698960909765*t+15168680676188714*n₀+7334967405107318*n₁-8865239286809554*n₃-492486722682430*E-2207524104359700*tau,
      -2291806809503064057022+9412262875381265*t+15169546716969914*n₀+7335833445888518*n₁-8865239286809554*n₃-491620681901230*E-2206651376004900*tau] corner

def cornerScale (q : ℕ) (corner : Fin 3) : ℤ :=
  if q=1 then ![2,1,1] corner else ![1,1,1] corner

attribute [local irreducible] rankKerD localMoment in
theorem raw_margin_eq_corner (q : ℕ) (hq : q=1 ∨ q=2) (corner : Fin 3) (t n₀ n₁ n₃ E f tau : ℤ) :
    rawMargin q (![5*q,106*q,106*q] corner) (![0,0,101*q] corner) t n₀ n₁ n₃ E f tau=
      cornerScale q corner*encodedCorner q corner t n₀ n₁ n₃ E f tau := by
  rcases hq with rfl|rfl <;> fin_cases corner <;>
    norm_num [rawMargin,sourcePart,cofactorPart,affineWeight,affineDebt,primaryCost,
      cornerScale,encodedCorner,localRows1562_2348.1, localRows1562_2348.2, localRows1563_2348.1, localRows1563_2348.2, localRows1564_2348.1, localRows1564_2348.2, localRows1564_2349.1, localRows1564_2349.2, localRows2338_2348.1, localRows2338_2348.2, localRows2339_2348.1, localRows2339_2348.2, localRows2341_2349.1, localRows2341_2349.2] <;> ring

theorem corner_scale_pos (q : ℕ) (hq : q=1 ∨ q=2) (corner : Fin 3) :
    0<cornerScale q corner := by
  rcases hq with rfl|rfl <;> fin_cases corner <;> decide +kernel

/-- Integer failure conditions in the same order as the two room
and three margin tests. -/
theorem affine_failure (q : ℕ) (hq : q=1 ∨ q=2) (t n₀ n₁ n₃ E f tau : ℤ) :
    ¬AffinePass q t n₀ n₁ n₃ E f tau ↔
      affineWeight n₀ n₁ E f < 7719609150+2349*tau ∨
      affineWeight n₀ n₁ E f-(t+5242874) < 7714366275+2348*tau ∨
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
    show (1048575:ℤ)*(5013+2349)=7719609150 by decide,
    show (1048575:ℤ)*(5013+2349-5)=7714366275 by decide]

end ProximityPrize.SubmissionBinaryLower.B6409BetaMarked.Short

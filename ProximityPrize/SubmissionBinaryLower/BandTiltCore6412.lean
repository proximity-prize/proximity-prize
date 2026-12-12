import ProximityPrize.SubmissionBinaryLower.BandFullShear6411
import ProximityPrize.SubmissionBinaryLower.Band1Mid6410
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6412TiltCapture

open P64Caps.Weighted B6407IntFarkas
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

abbrev base : ℕ := 2048
abbrev slopeCap : ℕ := 920
abbrev regularDepth : ℕ := 344
abbrev excDepth : ℕ := 120
abbrev finiteDepth : ℕ := 0
abbrev ordinateCap : ℕ := 6052
abbrev priceDegree : ℕ := 9732
abbrev priceWeight : ℕ := 10212267855
abbrev priceGap : ℕ := 39028551
abbrev auxSeed (q : ℕ) := 56000000*q
abbrev priceSeed (q : ℕ) := 56036800*q
abbrev priceBudget (q : ℕ) := 129000000000000000*q

def priceWitness (q : ℕ) : CapWitness :=
  ⟨true,226,1633933067,400,539,432513,2298175550,1633972023*q,0,0⟩

theorem priced_check (q : ℕ) (hq : q=1 ∨ q=2) :
    Binary6407NativeCaps.allowance base priceDegree priceWeight priceGap q (priceSeed q)
      (priceBudget q) (priceWitness q)=true := by
  rcases hq with rfl|rfl <;> decide +kernel

theorem height_budget (q H : ℕ) (height : H≤40*q) :
    auxSeed q+slopeCap*H≤priceSeed q := by
  simp only [auxSeed,slopeCap,priceSeed]
  omega


def sourceWeight (nReg nThree nExc wf : ℕ) : ℕ :=
  5728*1481627+688*(nReg+nThree)+240*nExc+544*(1048574+20972)-544*wf-1

theorem weight_int6412 (nReg nThree nExc wf : ℕ) (hi : wf≤5528232) :
    (sourceWeight nReg nThree nExc wf:ℤ)=5728*1481627+688*((nReg:ℤ)+nThree)+240*nExc+544*(1048574+20972)-544*wf-1 := by
  unfold sourceWeight
  omega

theorem cleaned_weight {W WF nReg nThree nExc : ℕ}
    (lo : 1048574≤WF) (wf : WF≤5528232) (three : nThree≤21128) (exc : nExc≤63384)
    (raw : W+2*regularDepth*nReg≤sourceWeight nReg nThree nExc WF+slopeCap*(WF-1048574)) :
    W≤priceWeight := by
  have e:=weight_int6412 nReg nThree nExc WF wf
  zify [lo] at raw
  norm_num [regularDepth,excDepth,slopeCap,priceWeight] at raw ⊢
  omega

theorem cleaned_deficit (W WF nReg nThree nExc fits fitExc : ℕ)
    (G lineSum charge : ℤ)
    (raw : W+2*regularDepth*nReg≤sourceWeight nReg nThree nExc WF+slopeCap*(WF-1048574))
    (lo : 1048574≤WF) (hi : WF≤5528232) (many : 1481627≤fits) (exc : nExc≤63384)
    (gap : G<33000) (rootGap : G=(WF:ℤ)-1048574-charge)
    (order : (5728:ℤ)*fits+2*regularDepth*nThree+2*excDepth*fitExc+376*charge≤lineSum) :
    (W:ℤ)-lineSum+2*base*(fits-1481627)≤priceGap := by
  have e:=weight_int6412 nReg nThree nExc WF hi
  zify [lo] at raw
  norm_num [base,regularDepth,excDepth,slopeCap,priceGap] at raw order ⊢
  omega

end ProximityPrize.SubmissionBinaryLower.B6412TiltCapture
namespace ProximityPrize.SubmissionBinaryLower.B6412TiltCapture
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

noncomputable def excTwo {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : Finset I :=
  Finset.univ.filter fun i => f.k i=2 ∧ exceptional f i

theorem excTwo_eq_exceptions {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) :
    excTwo f = B6407LabelAlphabet.exceptions f := by
  ext i
  simp [excTwo, B6407LabelAlphabet.exceptions, exceptional]

theorem excTwo_card_eq {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) :
    (excTwo f).card = B6407H16Total.exceptionalCount f := by
  classical
  let B := Finset.univ.filter (fun i : I => f.k i = 2)
  have eq := Finset.card_filter_add_card_filter_not (s := B) (exceptional f)
  have s : B.filter (fun i => ¬exceptional f i) = regular f := by
    unfold B regular
    rw [Finset.filter_filter]
  have e : B.filter (exceptional f) = excTwo f := by
    unfold B excTwo
    rw [Finset.filter_filter]
  rw [s, e] at eq
  have hB : B.card = B6407GateOrdinary.count f.k 2 := by
    unfold B B6407GateOrdinary.count; congr 1
  unfold B6407H16Total.exceptionalCount
  omega

noncomputable def primary {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) (_marks : Bool := true) :=
  (1504+544*(3-min (f.k i) 3))+(if i∈regular f then regularDepth else 0)+(if i∈three f then regularDepth else 0)+
    (if i∈excTwo f then excDepth else 0)

noncomputable def missed {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) (_marks : Bool := true) :=
  (if i∈regular f then regularDepth else 0)+(if i∈excTwo f then excDepth else 0)

noncomputable def W {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (_marks : Bool := true) : ℕ :=
  sourceWeight (regular f).card (three f).card (excTwo f).card f.WF

theorem all_three_fits {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az) :
    three f⊆Az := by
  intro i hi
  rw [←d.fitSet]
  exact d.forcedFits i (d.orders ▸ (Finset.mem_filter.mp hi).2)


theorem fit_load {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az) (many : 1481627≤Az.card)
    (cap : ∀ i, f.k i≤3) (hi : f.WF≤5528232) (gap : 20972≤G_val f.WF f.k Az) :
    W f marks<∑ i,if i∈Az then 2*primary f i marks else 2*missed f i marks := by
  classical
  have forced := all_three_fits d
  have split (i : I) :
      ((if i ∈ Az then 2*primary f i marks else 2*missed f i marks : ℕ) : ℤ) =
      (if i∈regular f then (688:ℤ) else 0)+(if i∈three f then (688:ℤ) else 0)+
      (if i∈excTwo f then (240:ℤ) else 0)+
      (if i∈Az then 5728-544*(2*(f.k i:ℤ)-1) else 0) := by
    have hk:=cap i
    by_cases hA:i∈Az
    · by_cases hr:i∈regular f <;> by_cases hb:i∈three f <;> by_cases he:i∈excTwo f <;>
        interval_cases hki:f.k i <;> simp [hA,hr,hb,he,primary,missed,hki,regularDepth,excDepth] <;> norm_num
    · have h3:i∉three f:=fun hh=>hA (forced hh)
      by_cases hr:i∈regular f <;> by_cases he:i∈excTwo f <;>
        simp [hA,h3,hr,he,missed,regularDepth,excDepth]
  have sm : ((∑ i,if i∈Az then 2*primary f i marks else 2*missed f i marks :ℕ):ℤ) =
      688*((regular f).card:ℤ)+688*((three f).card:ℤ)+240*((excTwo f).card:ℤ)+
      5728*(Az.card:ℤ)-544*∑ i∈Az,(2*(f.k i:ℤ)-1) := by
    rw [Nat.cast_sum]
    simp only [split,Finset.sum_add_distrib,←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
      Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum]
    ring
  have ch:=B6407BetaMarked.charge_identity d cap
  have ww:=weight_int6412 (regular f).card (three f).card (excTwo f).card f.WF hi
  apply Int.ofNat_lt.mp
  unfold W
  omega

theorem order_at (k r t e l : ℕ) (hk : k≤3)
    (eq : resultantOrder ((1504+544*(3-min k 3))+r+t+e) k 920≤l+2*r) :
    (5728:ℤ)+2*t+2*e+376*(2*(k:ℤ)-1)≤l := by
  interval_cases k <;> simp [resultantOrder] at eq <;> omega

open B6407BetaMarked (charge_identity)

theorem order_sum {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} {f : Model u₀ u₁ q}
    {Az : Finset I} (forced : three f⊆Az) (cap : ∀ i,f.k i≤3)
    (L : I→ℕ) (low : ∀ i,resultantOrder (primary f i marks) (f.k i) slopeCap≤
      L i+(if i∈regular f then 2*regularDepth else 0)) :
    (5728:ℤ)*Az.card+2*regularDepth*(three f).card+
      2*excDepth*(Az∩excTwo f).card+376*(∑ i∈Az,(2*(f.k i:ℤ)-1))≤
      ∑ i∈Az,(L i:ℤ) := by
  classical
  have site (i : I) :
      (5728:ℤ)+(if i∈three f then (2*regularDepth:ℤ) else 0)+
        (if i∈excTwo f then (2*excDepth:ℤ) else 0)+376*(2*(f.k i:ℤ)-1)≤L i := by
    have h := order_at (f.k i) (if i∈regular f then regularDepth else 0)
      (if i∈three f then regularDepth else 0) (if i∈excTwo f then excDepth else 0) (L i) (cap i)
      (by simpa only [primary,base,slopeCap,mul_ite,mul_zero] using low i)
    push_cast at h
    norm_num [base,slopeCap,regularDepth,excDepth,mul_ite,mul_zero] at h ⊢
    exact h
  have h := Finset.sum_le_sum (s:=Az) (fun i _ => site i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib] at h
  rw [←Finset.sum_filter,←Finset.sum_filter] at h
  rw [Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr forced,Finset.sum_const,Finset.sum_const,Finset.sum_const,
    ←Finset.mul_sum] at h
  simpa only [nsmul_eq_mul,mul_comm] using h

end ProximityPrize.SubmissionBinaryLower.B6412TiltCapture

namespace ProximityPrize.SubmissionBinaryLower.B6412TiltCapture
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

/-- Exact native dimension test with order-2 exceptional tail depth `excDepth = 120` (`d_tail = 2`). -/
def SurplusAt {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (d : K[X][X])
    (s J T H : ℕ) (marks : Bool := true) : Prop :=
  (∑ i,Fintype.card (Seeds (primary f i marks) s q T))+
    (regular f).card*Fintype.card (B6402RegularSystem.Tests 2392 s 344 J (T+s*H))+
    Fintype.card (ExceptionalRows (Fin (excTwo f).card) s (J+s) T H (fun _ => 120))+
    Fintype.card (GradedSlots wY (W f marks-f.WF) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (seedDegree d)) <
  Fintype.card (GradedSlots wY (W f marks) s q T J d.natDegree (seedDegree d))+
    (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H)))+
    Fintype.card (ExceptionalColumns (Fin (excTwo f).card) s (J+s) T H (fun _ => 120) (fun _ => 2))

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
      evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0 ∧ primary f i marks=2392 ∧ missed f i marks=344 := by
  have h := (Finset.mem_filter.mp hit).2
  have hn : i∉three f := fun m => (by decide : (2:ℕ)≠3)
    (h.1.symm.trans (Finset.mem_filter.mp m).2)
  have he : i∉excTwo f := fun m => h.2 (Finset.mem_filter.mp m).2.2
  exact ⟨h.1,h.2,by simp [primary,base,regularDepth,excDepth,hit,hn,he,h.1],by simp [missed,regularDepth,hit,he]⟩

private theorem exc_site {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} (f : Model u₀ u₁ q)
    (i : I) (hit : i∈excTwo f) : f.k i=2 ∧ exceptional f i ∧ missed f i marks=120 := by
  have h := (Finset.mem_filter.mp hit).2
  have hr : i∉regular f := fun m => (Finset.mem_filter.mp m).2.2 h.2
  exact ⟨h.1,h.2,by simp [missed,excDepth,hit,hr]⟩

private theorem tests_const {R : Type} [Fintype R] (m : R→ℕ) (s J T : ℕ)
    (h : ∀ i,m i=2392) :
    (∑ i,Fintype.card (B6402RegularSystem.Tests (m i) s 344 J T)) =
      Fintype.card R*Fintype.card (B6402RegularSystem.Tests 2392 s 344 J T) := by
  simp only [h,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Finset.card_univ]

private theorem exc_tail {u₀ u₁ : I→K} {q H : ℕ} (f : Model u₀ u₁ q)
    (height : mixed q f.F≤H) (i : I) (hi : i∈excTwo f) :
    ∃ L : Fibre K,L≠0 ∧ Bounds L 0 2 H ∧
      (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=(X:Fibre K)^3*L := by
  obtain ⟨k,ex,_⟩ := exc_site (marks:=true) f i hi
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
  obtain ⟨e,emem,eonto⟩ := enum (excTwo f)
  choose L Ln Lb Lf using fun i => exc_tail f height (e i) (emem i)
  have budget :
      (∑ i,Fintype.card (Seeds (primary f i marks) s q T))+
        (∑ j,Fintype.card (B6402RegularSystem.Tests (primary f (r j) marks) s 344 J (T+s*H)))+
        Fintype.card (ExceptionalRows (Fin (excTwo f).card) s (J+s) T H (fun _ => 120))+
        Fintype.card (GradedSlots wY (W f marks-wdeg wY f.F) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (seedDegree d)) <
      Fintype.card (GradedSlots wY (W f marks) s q T J d.natDegree (seedDegree d))+
        (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H)))+
        Fintype.card (ExceptionalColumns (Fin (excTwo f).card) s (J+s) T H (fun _ => 120) (fun _ => 2)) := by
    rw [tests_const _ s J _ (fun i => (regular_site (marks:=marks) f _ (rmem i)).2.2.1),Fintype.card_fin,f.fw]
    exact surplus
  have cover (i : I) (hi : i∈regular f) : ∃ j, r j=i ∧ (344:ℕ)=regularDepth := by
    obtain ⟨j,hj⟩ := ronto i hi
    exact ⟨j,hj,rfl⟩
  have mark (i : I) (non : missed f i marks≠0) :
      (∃ j,r j=i ∧ 344=missed f i marks) ∨ (∃ j,e j=i ∧ 120=missed f i marks) := by
    by_cases hr : i∈regular f
    · obtain ⟨j,hj⟩ := ronto i hr
      exact Or.inl ⟨j,hj,(regular_site (marks:=marks) f i hr).2.2.2.symm⟩
    by_cases he : i∈excTwo f
    · obtain ⟨j,hj⟩ := eonto i he
      exact Or.inr ⟨j,hj,(exc_site (marks:=marks) f i he).2.2.symm⟩
    · simp [missed,hr,he] at non
  have cd := (factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
  obtain ⟨Q,E,qn,qd,loss,seed,wt,ord,van⟩ := interpolate_cleared
    (J:=J) (JB:=J+s) (by decide : 1<wY) hs hH (Or.inr le_rfl)
    BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) regularDepth f.k (fun i => primary f i marks) (fun i => missed f i marks)
    (fun _ => 344) (fun _ => 120) (fun _ => 3) cover mark f.fc f.F f.eq height f.irreducible f.slope f.invariant
    f.fw.le wf f.quartic f.ord f.degree f.lifted f.exactOrd (B6407HybridP64.linePow_natDegree_le u₀ u₁ q)
    d red.1 red.2.1 cd (fun i => (regular_site (marks:=marks) f _ (rmem i)).1) (fun i => (regular_site (marks:=marks) f _ (rmem i)).2.1)
    L (fun _ => 2) (fun _ => room) Ln (fun _ => by decide) Lb Lf budget
  rw [Fintype.card_fin] at loss
  exact ⟨Q,E,qn,qd,loss,seed,wt,ord,van⟩

end ProximityPrize.SubmissionBinaryLower.B6412TiltCapture

namespace ProximityPrize.SubmissionBinaryLower.B6412TiltCapture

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
    (regular f).card*Fintype.card (B6402RegularSystem.Tests 2392 s 344 J (T+s*H))+
    Fintype.card (ExceptionalRows (Fin (excTwo f).card) s (J+s) T H (fun _ => 120))+
    gradedCount wY (W f marks-f.WF) (s-1) q (T-H) (J-4) tau h
  let rhs := gradedCount wY (W f marks) s q T J tau h+
    (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H)))+
    Fintype.card (ExceptionalColumns (Fin (excTwo f).card) s (J+s) T H (fun _ => 120) (fun _ => 2))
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

end ProximityPrize.SubmissionBinaryLower.B6412TiltCapture

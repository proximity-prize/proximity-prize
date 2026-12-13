import ProximityPrize.SubmissionBinaryLower.BandFullShear6411
import ProximityPrize.SubmissionBinaryLower.Band1Mid6410
import ProximityPrize.SubmissionBinaryLower.BandTiltMoments6412
import ProximityPrize.SubmissionBinaryLower.NativeLabelPayments6407
set_option Elab.async false

/-! # `64.19` Pure-Tilt Breaker (`B6419PureTiltBreaker`)

Dedicated pure-tilt (`s.P0 = 0`) graded-shear payer at `(base=2048, step=448, s=720, reg=276,
excDepth=120, J=5950, T₁=58M)` with allowance `126.34e15 * q ≤ 129e15 * q` (fitting strictly
inside the existing `130e15 * q` `FamilyPayment` budget). Reuses `BandTiltMoments6412`
(`s = 720, J = 5950`) verbatim with ZERO new moment receipts and leaves `B6412TiltCapture`
(`BandTilt{Core,Moments,Dimension,Payment}6412.lean`) and `BandCaseBreaker6419Wall2Shear.lean`
100% untouched. -/

namespace ProximityPrize.SubmissionBinaryLower.B6419PureTiltBreaker

open P64Caps.Weighted B6407IntFarkas
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 2800000

abbrev base : ℕ := 2048
abbrev slopeCap : ℕ := 720
abbrev regularDepth : ℕ := 276
abbrev excDepth : ℕ := 120
abbrev finiteDepth : ℕ := 0
abbrev ordinateCap : ℕ := 5950
abbrev priceDegree : ℕ := 8830
abbrev priceWeight : ℕ := 9320471343
abbrev priceGap : ℕ := 36915423
abbrev auxSeed (q : ℕ) := 58000000*q
abbrev priceSeed (q : ℕ) := 58028800*q
abbrev priceBudget (q : ℕ) := 129000000000000000*q

def priceWitness (q : ℕ) : CapWitness :=
  ⟨true,214,1491242845,400,566,432245,2176556275,1491278399*q,0,0⟩

theorem priced_check (q : ℕ) (hq : q=1 ∨ q=2) :
    Binary6407NativeCaps.allowance base priceDegree priceWeight priceGap q (priceSeed q)
      (priceBudget q) (priceWitness q)=true := by
  rcases hq with rfl|rfl <;> decide +kernel

theorem height_budget (q H : ℕ) (height : H≤40*q) :
    auxSeed q+slopeCap*H≤priceSeed q := by
  simp only [auxSeed,slopeCap,priceSeed]
  omega

def sourceWeight (nReg nThree nExc wf : ℕ) : ℕ :=
  5440*1481386+552*(nReg+nThree)+240*nExc+448*(1048574+20972)-448*wf-1

theorem weight_int6419 (nReg nThree nExc wf : ℕ) (hi : wf≤5535838) :
    (sourceWeight nReg nThree nExc wf:ℤ)=5440*1481386+552*((nReg:ℤ)+nThree)+240*nExc+448*(1048574+20972)-448*wf-1 := by
  unfold sourceWeight
  omega

theorem cleaned_weight {W WF nReg nThree nExc : ℕ}
    (lo : 1048574≤WF) (wf : WF≤5535838) (three : nThree≤25000) (exc : nExc≤75001)
    (raw : W+2*regularDepth*nReg≤sourceWeight nReg nThree nExc WF+slopeCap*(WF-1048574)) :
    W≤priceWeight := by
  have e:=weight_int6419 nReg nThree nExc WF wf
  zify [lo] at raw
  norm_num [regularDepth,excDepth,slopeCap,priceWeight] at raw ⊢
  omega

theorem cleaned_deficit (W WF nReg nThree nExc fits fitExc : ℕ)
    (G lineSum charge : ℤ)
    (raw : W+2*regularDepth*nReg≤sourceWeight nReg nThree nExc WF+slopeCap*(WF-1048574))
    (lo : 1048574≤WF) (hi : WF≤5535838) (many : 1481386≤fits) (exc : nExc≤75001)
    (gap : G<35000) (rootGap : G=(WF:ℤ)-1048574-charge)
    (order : (5440:ℤ)*fits+2*regularDepth*nThree+2*excDepth*fitExc+272*charge≤lineSum) :
    (W:ℤ)-lineSum+2*base*(fits-1481386)≤priceGap := by
  have e:=weight_int6419 nReg nThree nExc WF hi
  zify [lo] at raw
  norm_num [base,regularDepth,excDepth,slopeCap,priceGap] at raw order ⊢
  omega

end ProximityPrize.SubmissionBinaryLower.B6419PureTiltBreaker

namespace ProximityPrize.SubmissionBinaryLower.B6419PureTiltBreaker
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
  (1600+448*(3-min (f.k i) 3))+(if i∈regular f then regularDepth else 0)+(if i∈three f then regularDepth else 0)+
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
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az) (many : 1481386≤Az.card)
    (cap : ∀ i, f.k i≤3) (hi : f.WF≤5535838) (gap : 20972≤G_val f.WF f.k Az) :
    W f marks<∑ i,if i∈Az then 2*primary f i marks else 2*missed f i marks := by
  classical
  have forced := all_three_fits d
  have split (i : I) :
      ((if i ∈ Az then 2*primary f i marks else 2*missed f i marks : ℕ) : ℤ) =
      (if i∈regular f then (552:ℤ) else 0)+(if i∈three f then (552:ℤ) else 0)+
      (if i∈excTwo f then (240:ℤ) else 0)+
      (if i∈Az then 5440-448*(2*(f.k i:ℤ)-1) else 0) := by
    have hk:=cap i
    by_cases hA:i∈Az
    · by_cases hr:i∈regular f <;> by_cases hb:i∈three f <;> by_cases he:i∈excTwo f <;>
        interval_cases hki:f.k i <;> simp [hA,hr,hb,he,primary,missed,hki,regularDepth,excDepth] <;> norm_num
    · have h3:i∉three f:=fun hh=>hA (forced hh)
      by_cases hr:i∈regular f <;> by_cases he:i∈excTwo f <;>
        simp [hA,h3,hr,he,missed,regularDepth,excDepth]
  have sm : ((∑ i,if i∈Az then 2*primary f i marks else 2*missed f i marks :ℕ):ℤ) =
      552*((regular f).card:ℤ)+552*((three f).card:ℤ)+240*((excTwo f).card:ℤ)+
      5440*(Az.card:ℤ)-448*∑ i∈Az,(2*(f.k i:ℤ)-1) := by
    rw [Nat.cast_sum]
    simp only [split,Finset.sum_add_distrib,←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
      Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum]
    ring
  have ch:=B6407BetaMarked.charge_identity d cap
  have ww:=weight_int6419 (regular f).card (three f).card (excTwo f).card f.WF hi
  apply Int.ofNat_lt.mp
  unfold W
  omega

theorem order_at (k r t e l : ℕ) (hk : k≤3)
    (eq : resultantOrder ((1600+448*(3-min k 3))+r+t+e) k 720≤l+2*r) :
    (5440:ℤ)+2*t+2*e+272*(2*(k:ℤ)-1)≤l := by
  interval_cases k <;> simp [resultantOrder] at eq <;> omega

theorem order_sum {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} {f : Model u₀ u₁ q}
    {Az : Finset I} (forced : three f⊆Az) (cap : ∀ i,f.k i≤3)
    (L : I→ℕ) (low : ∀ i,resultantOrder (primary f i marks) (f.k i) slopeCap≤
      L i+(if i∈regular f then 2*regularDepth else 0)) :
    (5440:ℤ)*Az.card+2*regularDepth*(three f).card+
      2*excDepth*(Az∩excTwo f).card+272*(∑ i∈Az,(2*(f.k i:ℤ)-1))≤
      ∑ i∈Az,(L i:ℤ) := by
  classical
  have site (i : I) :
      (5440:ℤ)+(if i∈three f then (2*regularDepth:ℤ) else 0)+
        (if i∈excTwo f then (2*excDepth:ℤ) else 0)+272*(2*(f.k i:ℤ)-1)≤L i := by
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

end ProximityPrize.SubmissionBinaryLower.B6419PureTiltBreaker

namespace ProximityPrize.SubmissionBinaryLower.B6419PureTiltBreaker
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
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

def SurplusAt {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (d : K[X][X])
    (s J T H : ℕ) (marks : Bool := true) : Prop :=
  (∑ i,Fintype.card (Seeds (primary f i marks) s q T))+
    (regular f).card*Fintype.card (B6402RegularSystem.Tests 2324 s 276 J (T+s*H))+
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
      evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0 ∧ primary f i marks=2324 ∧ missed f i marks=276 := by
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
    (h : ∀ i,m i=2324) :
    (∑ i,Fintype.card (B6402RegularSystem.Tests (m i) s 276 J T)) =
      Fintype.card R*Fintype.card (B6402RegularSystem.Tests 2324 s 276 J T) := by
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
        (∑ j,Fintype.card (B6402RegularSystem.Tests (primary f (r j) marks) s 276 J (T+s*H)))+
        Fintype.card (ExceptionalRows (Fin (excTwo f).card) s (J+s) T H (fun _ => 120))+
        Fintype.card (GradedSlots wY (W f marks-wdeg wY f.F) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (seedDegree d)) <
      Fintype.card (GradedSlots wY (W f marks) s q T J d.natDegree (seedDegree d))+
        (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H)))+
        Fintype.card (ExceptionalColumns (Fin (excTwo f).card) s (J+s) T H (fun _ => 120) (fun _ => 2)) := by
    rw [tests_const _ s J _ (fun i => (regular_site (marks:=marks) f _ (rmem i)).2.2.1),Fintype.card_fin,f.fw]
    exact surplus
  have cover (i : I) (hi : i∈regular f) : ∃ j, r j=i ∧ (276:ℕ)=regularDepth := by
    obtain ⟨j,hj⟩ := ronto i hi
    exact ⟨j,hj,rfl⟩
  have mark (i : I) (non : missed f i marks≠0) :
      (∃ j,r j=i ∧ 276=missed f i marks) ∨ (∃ j,e j=i ∧ 120=missed f i marks) := by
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
    (fun _ => 276) (fun _ => 120) (fun _ => 3) cover mark f.fc f.F f.eq height f.irreducible f.slope f.invariant
    f.fw.le wf f.quartic f.ord f.degree f.lifted f.exactOrd (B6407HybridP64.linePow_natDegree_le u₀ u₁ q)
    d red.1 red.2.1 cd (fun i => (regular_site (marks:=marks) f _ (rmem i)).1) (fun i => (regular_site (marks:=marks) f _ (rmem i)).2.1)
    L (fun _ => 2) (fun _ => room) Ln (fun _ => by decide) Lb Lf budget
  rw [Fintype.card_fin] at loss
  exact ⟨Q,E,qn,qd,loss,seed,wt,ord,van⟩

noncomputable def marginAtWith {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (tau h J T : ℕ) (marks : Bool := true) : ℤ :=
  let s := slopeCap
  let H := mixed q f.F
  let lhs :=
    (∑ i,Fintype.card (Seeds (primary f i marks) s q T))+
    (regular f).card*Fintype.card (B6402RegularSystem.Tests 2324 s 276 J (T+s*H))+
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

end ProximityPrize.SubmissionBinaryLower.B6419PureTiltBreaker

namespace ProximityPrize.SubmissionBinaryLower.B6419PureTiltBreaker

open B6407BetaMarked (finiteOnes finiteOnes_spec)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6402PrimarySystem B6402HardFactor B6402MixedDegree
open B6402LocalMoments B6402FilteredJets B6402ExceptionalSystem B6402ExceptionalSupport
open B6407NativeLabelAssembly B6407GradedShear B6407MixedGradedShear
open B6407HomogeneousShear B6407ScaledShearPullback
open B6407MixedTotal (regular three)
open B6407LabelFibre (exceptional)
open B6407GateOrdinary (count same_counts)
open B6407H16Total (exceptionalCount)
open B6407TotalDegree (seeds_exact feeRows)
open B6407HybridP64 (linePow)
open B6401FactorBound (G_val)
open P64LineOrder P64Caps.Weighted
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 4000000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

def primaryCost (q T H m k : ℕ) : ℤ :=
  (rankKerD m 720 : ℤ)*(T+1)-q*localMoment m 720-
    ((rankKerD (m-k) 719:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 719)

def groupedPrimary (q T H n₀ n₁ n₃ nReg nExc : ℕ) : ℤ :=
  let c := primaryCost q T H 2168 2
  2097152*c+(n₀:ℤ)*(primaryCost q T H 2944 0-c)+n₁*(primaryCost q T H 2496 1-c)+
    n₃*(primaryCost q T H 1876 3-c)+nReg*(primaryCost q T H 2324 2-c)

theorem primary_grouped {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} (f : Model u₀ u₁ q) (T H : ℕ)
    (cap : ∀ i,f.k i≤3) :
    (∑ i,primaryCost q T H (primary f i marks) (f.k i)) =
      groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
        (regular f).card (excTwo f).card := by
  classical
  let c := primaryCost q T H 2168 2
  have term (i : I) :
      primaryCost q T H (primary f i marks) (f.k i) =
      c+(if f.k i=0 then primaryCost q T H 2944 0-c else 0)+
        (if f.k i=1 then primaryCost q T H 2496 1-c else 0)+
        (if f.k i=3 then primaryCost q T H 1876 3-c else 0)+
        (if i∈regular f then primaryCost q T H 2324 2-c else 0) := by
    have hi := cap i
    by_cases he : exceptional f i
    · interval_cases k : f.k i <;>
        simp [primary,regular,three,excTwo,k,c,regularDepth,excDepth] <;>
        split_ifs <;> simp_all [Finset.mem_filter,exceptional,c]
    · interval_cases k : f.k i <;>
        simp [primary,regular,three,excTwo,k,c,regularDepth,excDepth] <;>
        split_ifs <;> simp_all [Finset.mem_filter,exceptional,c]
  simp only [term,Finset.sum_add_distrib,←Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
    BinaryLargeGap.index_card,count,groupedPrimary]
  rfl

private theorem seed_delta (q T H m k : ℕ) (height : H≤T)
    (p : q*(720+2*m)≤T+1) (c : q*(719+2*(m-k))≤T-H+1) :
    (Fintype.card (Seeds m 720 q T):ℤ)-Fintype.card (Seeds (m-k) 719 q (T-H))=
      primaryCost q T H m k := by
  have a := seeds_exact m 720 q T p
  have b := seeds_exact (m-k) 719 q (T-H) c
  unfold primaryCost
  zify [height] at a b
  omega

theorem primary_rows_exact_at {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (T H : ℕ) (wide : 31000*q≤T)
    (height : H≤40*q) (cap : ∀ i,f.k i≤3) :
    ((∑ i,Fintype.card (Seeds (primary f i marks) 720 q T):ℕ):ℤ)-
      ((∑ i,Fintype.card (Seeds (primary f i marks-f.k i) 719 q (T-H)):ℕ):ℤ)=
      groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
        (regular f).card (excTwo f).card := by
  have room (m k : ℕ) (hm : m≤12000) :
      H≤T ∧ q*(720+2*m)≤T+1 ∧ q*(719+2*(m-k))≤T-H+1 := by
    have sub := Nat.sub_le m k
    rcases hq with rfl|rfl <;> omega
  have eq (i : I) : (Fintype.card (Seeds (primary f i marks) 720 q T):ℤ)-
      Fintype.card (Seeds (primary f i marks-f.k i) 719 q (T-H))=primaryCost q T H (primary f i marks) (f.k i) := by
    have upper : primary f i marks≤12000 := by
      have hh:=cap i
      interval_cases hki:f.k i <;> simp only [primary,hki] <;> split_ifs <;> decide
    obtain ⟨h,p,c⟩ := room (primary f i marks) (f.k i) upper
    exact seed_delta q T H _ _ h p c
  rw [←primary_grouped (marks:=marks) f T H cap]
  simp only [Nat.cast_sum,←Finset.sum_sub_distrib,eq]

theorem primary_rows_exact {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (H : ℕ) (height : H≤40*q) (cap : ∀ i,f.k i≤3) :
    let T := auxSeed q
    ((∑ i,Fintype.card (Seeds (primary f i marks) 720 q T):ℕ):ℤ)-
      ((∑ i,Fintype.card (Seeds (primary f i marks-f.k i) 719 q (T-H)):ℕ):ℤ)=
      groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
        (regular f).card (excTwo f).card :=
  primary_rows_exact_at hq f (auxSeed q) H (Nat.mul_le_mul_right q (by decide)) height cap

private theorem tail_col_sum : (∑ i∈Finset.range 120,((720:ℤ)+3*i+1))=107940 := by
  decide +kernel

private theorem tail_spec_sum :
    (∑ i∈Finset.range 120,((720:ℤ)+3*i+1)*(2*(i:ℤ)+6670+5*i+1))=768048540 := by
  decide +kernel

theorem tail_debt (n T H : ℕ) (ht : H≤T) :
    (Fintype.card (ExceptionalRows (Fin n) 720 6670 T H (fun _ => 120)):ℤ)-
      Fintype.card (ExceptionalColumns (Fin n) 720 6670 T H (fun _ => 120) (fun _ => 2))≤
      n*(215880*((T:ℤ)+1)+768048540*H) := by
  have single :
      (∑ i : Fin 120,(((testBox 720 6670 T H i.val).card:ℤ)-(auxBox 720 6670 T H 2 i.val).card))≤
        215880*((T:ℤ)+1)+768048540*H := by
    have hsum : (∑ i∈Finset.range 120,((720:ℤ)+3*i+1)*(2*((T:ℤ)+i*H+1)+(6670+5*(i:ℤ)+1)*H)) =
        215880*((T:ℤ)+1)+768048540*H := by
      have hsplit : (∑ i∈Finset.range 120,((720:ℤ)+3*i+1)*(2*((T:ℤ)+i*H+1)+(6670+5*(i:ℤ)+1)*H)) =
          (2*((T:ℤ)+1))*(∑ i∈Finset.range 120,((720:ℤ)+3*i+1)) +
          (H:ℤ)*(∑ i∈Finset.range 120,((720:ℤ)+3*i+1)*(2*(i:ℤ)+6670+5*i+1)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ←Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _; ring
      rw [hsplit, tail_col_sum, tail_spec_sum]; ring
    rw [←hsum, ←Fin.sum_univ_eq_sum_range]
    apply Finset.sum_le_sum
    intro i _
    unfold testBox auxBox
    rw [card_box, card_box]
    have h1 : H≤T+i.val*H := ht.trans (Nat.le_add_right ..)
    have h2 : 2≤6670+5*i.val := by omega
    push_cast [Nat.cast_sub h1, Nat.cast_sub h2]
    have nn : 0≤((720:ℤ)+3*(i:ℕ)+1)*(2*(H:ℤ)) := by positivity
    nlinarith only [nn]
  have hr : (Fintype.card (ExceptionalRows (Fin n) 720 6670 T H (fun _ => 120)):ℤ) =
      (n:ℤ)*(∑ i : Fin 120,((testBox 720 6670 T H i.val).card:ℤ)) := by
    simp only [ExceptionalRows, Fintype.card_sigma, Fintype.card_coe, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_sum, Nat.cast_id]
  have hc : (Fintype.card (ExceptionalColumns (Fin n) 720 6670 T H (fun _ => 120) (fun _ => 2)):ℤ) =
      (n:ℤ)*(∑ i : Fin 120,((auxBox 720 6670 T H 2 i.val).card:ℤ)) := by
    simp only [ExceptionalColumns, Fintype.card_sigma, Fintype.card_coe, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_sum, Nat.cast_id]
  rw [hr, hc, ←mul_sub, ←Finset.sum_sub_distrib]
  exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)

def affineWeight (t n₀ n₁ E f : ℤ) : ℤ := 7346716799-448*t-552*(n₀+n₁)-312*E+0*f

def sourcePart (q h : ℕ) (W tau : ℤ) : ℤ :=
  let T : ℤ := 58000000*q
  (W+1)*((T+1)*4287696-q*14298395160-h*62337840)-
    (T+1)*14992938162397440+q*63460711824650218680+h*412475242577835540-
    tau*((T+1)*62337840-q*393367452240-h*22457304240)

def cofactorPart (q H h : ℕ) (W WF tau : ℤ) : ℤ :=
  let T : ℤ := 58000000*q
  (W-WF+2)*((T-H+1)*4278867-q*14258255484-h*62078640)-
    (T-H+1)*14950848706951407+q*63236921855718111924+h*410467252006062300-
    tau*((T-H+1)*62078640-q*391452481200-h*22332887760)

def affineDebt (q H : ℕ) (n₀ n₁ n₃ nReg E f : ℤ) : ℤ :=
  let T : ℕ := 58000000*q
  let c := primaryCost q T H 2168 2
  2097152*c+n₀*(primaryCost q T H 2944 0-c)+n₁*(primaryCost q T H 2496 1-c)+
    n₃*(primaryCost q T H 1876 3-c)+nReg*(primaryCost q T H 2324 2-c)+
    nReg*634248*((T:ℤ)+720*H+1)+E*(215880*((T:ℤ)+1)+768048540*H)+0*f

def rawMargin (q H h : ℕ) (t n₀ n₁ n₃ E f tau : ℤ) : ℤ :=
  let W := affineWeight t n₀ n₁ E f
  sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau-
    2*affineDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E f

def AffinePass (q : ℕ) (t n₀ n₁ n₃ E f tau : ℤ) : Prop :=
  (1048575*(5950+720)+720*tau≤affineWeight t n₀ n₁ E f) ∧
  (1048575*(5950+720-5)+719*tau≤affineWeight t n₀ n₁ E f-(t+5242874)) ∧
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

def AffinePassFor {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (tau : ℕ) (marks : Bool := true) : Prop :=
  AffinePass q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3)
    (exceptionalCount f) (finiteOnes f marks).card tau

private theorem weight_affine (r n₀ n₁ n₃ E f wf : ℕ) (hi : wf≤5535838) (part : n₀+n₁+n₃+r+E=2097152) :
    (sourceWeight r n₃ E wf:ℤ)=affineWeight ((wf:ℤ)-5242874) n₀ n₁ E f := by
  rw [weight_int6419 _ _ _ _ hi]
  unfold affineWeight
  omega

private theorem widths_from_affine (q W WF tau : ℕ) (n₀ n₁ n₃ E f : ℤ)
    (w : (W:ℤ)=affineWeight ((WF:ℤ)-5242874) n₀ n₁ E f)
    (pass : AffinePass q ((WF:ℤ)-5242874) n₀ n₁ n₃ E f tau) :
    1048575*6670+720*tau≤W ∧ 1048575*6665+719*tau≤W-WF := by
  obtain ⟨roomS,roomC,_⟩ := pass
  rw [←w] at roomS roomC
  omega

private theorem seed_room (q H h : ℕ) (hq : q=1 ∨ q=2) (height : H≤40*q) (bound : h+5*q≤H) :
    q*6670+h*720≤auxSeed q+1 ∧
    q*6665+h*719≤auxSeed q-H+1 ∧ H≤auxSeed q := by
  rcases hq with rfl|rfl <;> simp only [auxSeed] <;> omega

private theorem source_linear (q h W tau : ℕ) :
    rectangleDimension 1048575 W 720 q (auxSeed q) 5950 tau h 1=sourcePart q h W tau := by
  rw [rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
  rw [B6412TiltCapture.source_moments]
  norm_num [sourcePart,auxSeed]

private theorem cofactor_linear (q H h W WF tau : ℕ) (hWF : WF≤W) (hH : H≤auxSeed q) :
    rectangleDimension 1048575 (W-WF) 719 q (auxSeed q-H) 5946 tau h 2=
      cofactorPart q H h W WF tau := by
  rw [rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
  rw [B6412TiltCapture.cofactor_moments]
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
    (ww : W=affineWeight t n₀ n₁ E f) (tw : WF=t+5242874) :
    sourcePart q h W tau-cofactorPart q H h W WF tau-2*affineDebt q H n₀ n₁ n₃ nReg E f=
      rawMargin q H h t n₀ n₁ n₃ E f tau := by
  unfold rawMargin
  have rr : nReg=2097152-n₀-n₁-n₃-E := by omega
  rw [ww,tw,rr]

theorem surplus_of_affine {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} (hq : q=1 ∨ q=2) (f : Model u₀ u₁ q)
    (wfLo : 5242874≤f.WF) (wfHi : f.WF≤5535838) (height : mixed q f.F≤40*q)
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
  have hexc : (excTwo f).card = nE := excTwo_card_eq f
  have part : n₀+n₁+n₃+nR+nE=2097152 := profile_partition cap
  have intPart : (n₀:ℤ)+n₁+n₃+nR+nE=2097152 := by exact_mod_cast part
  have weight : (wt:ℤ)=affineWeight t n₀ n₁ nE nF := by
    change (sourceWeight nR n₃ (excTwo f).card f.WF : ℤ) = _
    rw [hexc]
    exact weight_affine nR n₀ n₁ n₃ nE nF f.WF wfHi part
  obtain ⟨sr,cr⟩ := widths_from_affine q wt f.WF tau n₀ n₁ n₃ nE nF weight pass
  have hW : f.WF≤wt := by omega
  have seed := (factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
  have Hhi : H≤40*q := height
  obtain ⟨sT,cT,hT⟩ := seed_room q H h hq Hhi seed
  have src := (rectangle_bounds 1048575 wt 720 q T 5950 tau h (by decide) (by simpa only [Nat.mul_comm tau] using sr) sT).1
  have cof := (rectangle_bounds 1048575 (wt-f.WF) 719 q (T-H) 5946 tau h (by decide) (by simpa only [Nat.mul_comm tau] using cr) cT).2
  rw [source_linear] at src
  rw [cofactor_linear _ _ _ _ _ _ hW hT] at cof
  have p := primary_rows_exact (marks:=marks) hq f H Hhi cap
  have ex := tail_debt (excTwo f).card T H hT
  have hexcZ : ((excTwo f).card : ℤ) = (nE : ℤ) := by exact_mod_cast hexc
  rw [hexcZ] at ex
  have rr : (Fintype.card (B6402RegularSystem.Tests 2324 720 276 5950 (T+720*H)):ℤ)
      =634248*((T:ℤ)+720*H+1) := by
    rw [B6402RegularSystem.card_tests 2324 720 276 5950 _ (by decide) (by decide)]
    norm_num [B6402InterpolationPrice.regularCost, Nat.cast_mul, Nat.cast_add]
  have zt : 0≤t := by
    have wl := wfLo
    dsimp [t]
    omega
  have positive := raw_margin_positive q H h hq (by omega) Hhi seed t n₀ n₁ n₃ nE nF tau pass
  rw [←total_linear (wt:ℤ) f.WF q H h t n₀ n₁ n₃ nR nE nF tau intPart weight
    (by dsimp [t]; ring)] at positive
  apply (surplus_iff_positive f d).mpr
  unfold marginAtWith
  simp only [slopeCap,ordinateCap,show wY=1048575 from rfl,
    show 720-1=719 by decide,show 5950-4=5946 by decide,
    show 5950+720=6670 by decide,Nat.cast_add,Nat.cast_mul]
  unfold affineDebt at positive
  unfold groupedPrimary at p
  dsimp only [T,H,h,tau,n₀,n₁,n₃,nR,nF,nE,wt,auxSeed] at src cof p ex rr positive ⊢
  rw [rr]
  linarith only [src,cof,p,ex,positive]

private theorem localRows_1873_719 : rankKerD 1873 719=2102588159 ∧ localMoment 1873 719=3163346328612 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem localRows_1876_720 : rankKerD 1876 720=2112335386 ∧ localMoment 1876 720=3182980831520 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem localRows_2166_719 : rankKerD 2166 719=2878434579 ∧ localMoment 2166 719=4885993612550 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem localRows_2168_720 : rankKerD 2168 720=2887555236 ∧ localMoment 2168 720=4906365797748 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem localRows_2322_719 : rankKerD 2322 719=3341909877 ∧ localMoment 2322 719=6016886433738 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem localRows_2324_720 : rankKerD 2324 720=3352068090 ∧ localMoment 2324 720=6040849119200 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem localRows_2495_719 : rankKerD 2495 719=3896843880 ∧ localMoment 2495 719=7461661768660 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem localRows_2496_720 : rankKerD 2496 720=3904871016 ∧ localMoment 2496 720=7481053919900 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem localRows_2944_719 : rankKerD 2944 719=5538046640 ∧ localMoment 2944 719=12251062853100 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem localRows_2944_720 : rankKerD 2944 720=5544855880 ∧ localMoment 2944 720=12268137618780 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

def encodedCorner (q : ℕ) (corner : Fin 3) (t n₀ n₁ n₃ E f tau : ℤ) : ℤ :=
  if q=1 then
    ![-3441438374785370944+18755668586424*t+179363551899472*n₀+38108660262400*n₁+121255449528140*n₃+9117788556244*E-15031995681360*tau,
      -3422888689048045054+18688426191519*t+179159120714822*n₀+38019113270950*n₁+121374168147600*n₃+9081709300864*E-15034168433760*tau,
      -3430649898739226854+18690317695119*t+179164128458822*n₀+38024121014950*n₁+121374168147600*n₃+9084539764864*E-15029813856960*tau] corner
  else
    ![-6882876690971845802+37511336849373*t+358727100706110*n₀+76217319867758*n₁+242510896965812*n₃+18235576955288*E-30063991103520*tau,
      -6845777319497194022+37376852059563*t+358318238336810*n₀+76038225884858*n₁+242748334204732*n₃+18163418444528*E-30068336608320*tau,
      -6861299738879557622+37380635066763*t+358328253824810*n₀+76048241372858*n₁+242748334204732*n₃+18169079372528*E-30059627454720*tau] corner

def cornerScale (_q : ℕ) (_corner : Fin 3) : ℤ := 1

attribute [local irreducible] rankKerD localMoment in
theorem raw_margin_eq_corner (q : ℕ) (hq : q=1 ∨ q=2) (corner : Fin 3) (t n₀ n₁ n₃ E f tau : ℤ) :
    rawMargin q (![5*q,40*q,40*q] corner) (![0,0,35*q] corner) t n₀ n₁ n₃ E f tau=
      cornerScale q corner*encodedCorner q corner t n₀ n₁ n₃ E f tau := by
  rcases hq with rfl|rfl <;> fin_cases corner <;>
    norm_num [rawMargin,sourcePart,cofactorPart,affineWeight,affineDebt,primaryCost,
      cornerScale,encodedCorner,
      localRows_1873_719.1, localRows_1873_719.2,
      localRows_1876_720.1, localRows_1876_720.2,
      localRows_2166_719.1, localRows_2166_719.2,
      localRows_2168_720.1, localRows_2168_720.2,
      localRows_2322_719.1, localRows_2322_719.2,
      localRows_2324_720.1, localRows_2324_720.2,
      localRows_2495_719.1, localRows_2495_719.2,
      localRows_2496_720.1, localRows_2496_720.2,
      localRows_2944_719.1, localRows_2944_719.2,
      localRows_2944_720.1, localRows_2944_720.2] <;> ring

private theorem reserved_room {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) :
    2097152*(40*q)+priceBudget q ≤ 130000000000000000*q := by
  simp only [priceBudget]
  omega

private theorem card_regular {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) :
    (regular f).card ≤ 2097152 :=
  (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)

theorem payment_of_native_surplus {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (window : ResidualWindow f) (height : mixed q f.F≤40*q)
    (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den)
    (cap : ∀ i, f.k i ≤ 3) (hi : f.WF ≤ 5535838) (n3 : (three f).card ≤ 25000)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S, Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S, 20972 ≤ G_val f.WF f.k (Az z) ∧ G_val f.WF f.k (Az z) < 35000)
    (surplus : NativeSurplus f den marks) :
    FamilyPayment u₀ u₁ q S P Az (130000000000000000*q) := by
  classical
  let H := mixed q f.F
  have ht : H ≤ 40*q := height
  have hT : H ≤ auxSeed q := ht.trans (Nat.mul_le_mul_right q (by decide))
  have wf : wY-1 ≤ f.WF := (by decide : wY-1 ≤ 5242874).trans window.lower
  obtain ⟨Q,E,qn,qd,loss,zcap,weight,order,root⟩ := model_capture f den red
    slopeCap ordinateCap (auxSeed q) H (by decide) hT (by decide) le_rfl wf surplus
  have hexc : (excTwo f).card ≤ 75001 := by
    have hc := window.charge
    unfold B6407LabelAlphabet.charge at hc
    rw [excTwo_eq_exceptions]; omega
  have qw : weightedSupportDegree Q wY ≤ priceWeight := cleaned_weight wf hi n3 hexc weight
  have zc (j a : ℕ) : ((Q.coeff j).coeff a).natDegree ≤ priceSeed q :=
    (zcap j a).trans (height_budget q H ht)
  have van (z : K) (hz : z∈S) (he : z∉E) : BCHKSSubstitutionVanish.triEval Q z (P z)=0 := by
    obtain ⟨d⟩ := native z hz
    have pd : (P z).natDegree ≤ wY := d.message ▸ d.D.hPdeg
    have onF : evalContact (evalZContact f.F z) (P z)=0 := by
      rw [←d.message,←d.contact]
      unfold B6407Table4Common.KerD45Data.F
      exact d.D.hFvan
    have fit (i : I) : i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z := by
      rw [B6407HybridP64.eval_linePow,←d.fitSet,d.fullFits,d.message,d.received]
    have many : 1481386 ≤ (Az z).card := d.fitSet ▸ d.D.hAz_card
    exact root z he (P z) (Az z) pd onF fit (fit_load (marks:=marks) d many cap hi (gap z hz).1)
  have deficit (z : K) (hz : z∈S) :
      (weightedSupportDegree Q wY:ℤ)-
        (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ))+
        2*(base:ℤ)*((Az z).card-(B6407HybridP64.A:ℤ)) ≤ priceGap := by
    obtain ⟨d⟩ := native z hz
    have ch : G_val f.WF f.k (Az z)=(f.WF:ℤ)-1048574-∑ i∈Az z,(2*(f.k i:ℤ)-1) :=
      B6407BetaMarked.charge_identity d cap
    have forced : three f ⊆ Az z := all_three_fits d
    simpa only [B6407HybridP64.A, Nat.cast_ofNat] using cleaned_deficit _ f.WF _ _ _ _ _ _ _ _
      weight wf hi (d.fitSet ▸ d.D.hAz_card) hexc (gap z hz).2 ch
      (order_sum (marks:=marks) forced cap
        (fun i => lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) order)
  have ticket : SliceTicket u₀ u₁ q (S\E) P Az (priceBudget q) :=
    SliceTicket.lineOrder Q base priceDegree (priceSeed q) priceWeight priceGap (priceWitness q)
      (priced_check q hq) qn (qd.trans (by decide)) zc qw
      (fun z hz => van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
      (fun z hz => deficit z (Finset.mem_sdiff.mp hz).1)
  refine ⟨E,1,fun _ => S\E,fun _ => priceBudget q,fun _ => Finset.sdiff_subset,?_,fun _ => ticket,?_⟩
  · intro z hz
    by_cases zz : z∈E
    · exact Finset.mem_union_left _ zz
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
  · rw [Fin.sum_univ_one]
    exact (Nat.add_le_add_right (loss.trans (Nat.mul_le_mul (card_regular f) ht)) _).trans (reserved_room f)

end ProximityPrize.SubmissionBinaryLower.B6419PureTiltBreaker

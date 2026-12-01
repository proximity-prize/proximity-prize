import ProximityPrize.SubmissionBinaryLower.HomogeneousShearDivisibility6407
import ProximityPrize.SubmissionBinaryLower.SmallDenominatorBudget6407
import ProximityPrize.SubmissionBinaryLower.ScaledShearProper6407
import ProximityPrize.SubmissionBinaryLower.ScaledShearTicketBudget6407
import ProximityPrize.SubmissionBinaryLower.HomogeneousContact6407
import ProximityPrize.SubmissionBinaryLower.RectangularScalarBudget6407
import ProximityPrize.SubmissionBinaryLower.AdaptiveScalar6407
set_option Elab.async false

-- merged module AffineScalar6407
section Merged_AffineScalar6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407AffineScalar

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6401FactorBound (G_val cLiftZ evalZContact_cLiftZ cLiftZ_natDegree)
open B6407HybridP64 (A linePow)
open B6407HardScalarResidual (fits)
open B6402MixedDegree B6407RectangularOrdinate B6407RectangularScalarBudget
open B6402PrimarySystem P64LineOrder B6402RegularSystem
open B6407ScaledShearPullback B6407RectangularOrdinateCount
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index


def Covered {u : I→K} (F₀ : ContactPoly K) (f : Model u (fun _=>0) 1) : Prop :=
  f.WF=5510000 ∧ (∀ i,f.k i=2) ∧ ((F₀.coeff 1).coeff 4).natDegree=1 ∧
    ∀ i,((F₀.coeff 1).coeff 4).eval (BinaryIRSProfile.domain i)≠0

private theorem lift_degree {u : I→K} (F₀ : ContactPoly K) (f : Model u (fun _=>0) 1)
    (lift : f.F=cLiftZ F₀) (j : ℕ) : (F₀.coeff j).natDegree=(f.F.coeff j).natDegree := by
  rw [lift,cLiftZ,coeff_map]
  exact (natDegree_map_eq_of_injective (Polynomial.map_injective _ Polynomial.C_injective) _).symm

private theorem lift_regular (F₀ : ContactPoly K) (x : K)
    (a : ((F₀.coeff 1).coeff 4).eval x≠0) : evalXAt ((cLiftZ F₀).coeff 1) x≠0 := by
  intro h
  have eq := congrArg (fun p : Polynomial K[X] => p.coeff 4) h
  have g : (((F₀.coeff 1).coeff 4).map (Polynomial.C : K→+*K[X])).eval (C x)=0 := by
    simpa only [evalXAt,cLiftZ,coeff_map,Polynomial.coe_mapRingHom,Polynomial.coe_evalRingHom,coeff_zero] using eq
  rw [Polynomial.eval_map_apply] at g
  exact a (Polynomial.C_injective (by simpa only [Polynomial.C_0] using g))

private theorem scalar_count_zero {F : Type*} [Field F] [Fintype F]
    (Q : BiPoly (Polynomial F)) (proper : Q≠0) (weight : P64Found.WtLE (F:=F) 0 0 1 0 Q)
    (E : Finset F) (room : E.card<Fintype.card F) (S : Finset (F[X]))
    (capture : ∀ z∉E,∀ P∈S,BCHKSSubstitutionVanish.triEval Q z P=0) :
    S.card≤Q.natDegree := by
  have zcap (j a : ℕ) : ((Q.coeff j).coeff a).natDegree≤0 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n large
    by_contra ne
    have h := weight a j n ne
    simp [show ¬n≤0 by omega] at h
  exact B6402ScalarEquation.count Q proper 0 zcap E (by simpa only [add_zero] using room) S capture

private theorem log_relation (F : ContactPoly K) (lin : F.natDegree≤1)
    (inv : contactDeriv F=0) :
    (F.coeff 0).coeff 5=((F.coeff 1).coeff 4).derivative := by
  have rel := (B6407ScalarSecant.contact_coefficients F lin inv).2
  have hc := congrArg (fun t : BiPoly K => t.coeff 4) rel
  rw [coeff_derivative,coeff_dXPoly] at hc
  have two : (2:K[X])=0 := CharP.cast_eq_zero _ 2
  have four : (4:K[X])=0 := by linear_combination 2*two
  simpa only [show (4:ℕ)+1=5 by decide,Nat.cast_ofNat,four,zero_add,mul_one] using hc

private theorem native_equation {u : I→K} (F₀ : ContactPoly K) (f : Model u (fun _=>0) 1)
    (lift : f.F=cLiftZ F₀) (wt : f.WF=5510000) (two : ∀ i,f.k i=2)
    (site : ∀ i,((F₀.coeff 1).coeff 4).eval (BinaryIRSProfile.domain i)≠0)
    (a : K[X]) (an : a≠0) (small : a.natDegree≤21)
    (rel : a*((F₀.coeff 1).coeff 4).derivative=a.derivative*(F₀.coeff 1).coeff 4) :
    ∃ (Q : BiPoly (Polynomial K)) (E : Finset K), Q≠0 ∧ Q.natDegree≤198 ∧
      P64Found.WtLE (F:=K) 0 0 1 0 Q ∧ E.card<Fintype.card K ∧
      ∀ z∉E,∀ P : K[X],P.natDegree≤wY → A≤(fits u P).card →
        evalContact F₀ P=0 → BCHKSSubstitutionVanish.triEval Q z P=0 := by
  classical
  let y (i : I) := C (u i)
  have ye (i : I) : linePow u (fun _=>0) 1 i=y i := by simp [y,B6407HybridP64.linePow]
  have ord (i : I) : twOrdGE (localized (BinaryIRSProfile.domain i) (y i) f.fc) 2 := by
    rw [←ye i,←two i]
    exact f.ord i
  have exactOrd (i : I) : ∃ k l,k+l=2 ∧ twCoeff (localized (BinaryIRSProfile.domain i) (y i) f.fc) k l≠0 := by
    rw [←ye i,←two i]
    exact f.exactOrd i
  have h0 : mixed 0 f.F=0 := by
    have t : tilt 0 f.F=f.F := by simp [tilt,slopeScale]
    rw [mixed,t,lift]
    exact B6402ScalarLift.constant_height F₀
  have a2 := derivative_twice_zero a
  have sl : F₀.natDegree=1 := by simpa only [lift,cLiftZ_natDegree] using f.slope
  have fd : contactDeriv F₀=0 := by
    have sp : evalZContact f.F 0=F₀ := by rw [lift,evalZContact_cLiftZ]
    rw [←sp,←B6401Main.evalZContact_contactDeriv,f.invariant]
    simp [evalZContact]
  have fdeg := (lift_degree F₀ f lift 0).le.trans (f.degree 0)
  have hdeg := (lift_degree F₀ f lift 1).trans f.quartic
  have log : a*(F₀.coeff 0).coeff 5=a.derivative*(F₀.coeff 1).coeff 4 := by
    rw [log_relation F₀ sl.le fd]
    exact rel
  have wf : wdeg wY F₀=5510000 := by rw [←lift_weight,←lift,f.fw,wt]
  have reg (i : I) : evalXAt ((cLiftZ F₀).coeff 1) (BinaryIRSProfile.domain i)≠0 :=
    lift_regular F₀ _ (site i)
  have heq : cLiftZ F₀=∑ e,cC (f.fc e)*kerDBasisPoly e.1 := lift ▸ f.eq
  have height : mixed 0 (cLiftZ F₀)≤0 := lift ▸ h0.le
  have dd : (W-wdeg wY F₀)/(wY-1)≤96 := by
    rw [wf]
    decide
  obtain ⟨uc,v,out,pri,extra⟩ := interpolate_shear (w:=wY) (W:=W) (WF:=f.WF)
    (s:=32) (m:=32) (b:=10) (J:=70) (D:=96)
    (by decide) (by decide) a an a2 BinaryIRSProfile.domain y
    (fun i => (natDegree_C (u i)).le) f.fc F₀ heq height sl fdeg hdeg log fd
    dd ord exactOrd (by decide) (by decide) (by
      rw [BinaryLargeGap.index_card,wf]
      exact B6407SmallDenominatorBudget.numeric_surplus _ small)
  have irr : Irreducible (cLiftZ F₀) := lift ▸ f.irreducible
  have irrK : Irreducible (liftCRat (cLiftZ F₀)) := lift ▸ f.lifted
  obtain ⟨hp,hq⟩ := proper_and_cap (by decide : 1<wY) a an a2 F₀ irr irrK sl fdeg hdeg log uc out
  have slZ : (cLiftZ F₀).natDegree=1 := by rw [cLiftZ_natDegree,sl]
  obtain ⟨G,E,proper,gz,cap,eps,all⟩ := B6407RectangularRegular.equation_from_solution
    (w:=wY) (W:=W) (WF:=f.WF) (s:=32) (q:=0) (T:=0) (H:=0) (m:=32) (b:=10) (J:=70)
    (by decide) (by decide) (by decide) BinaryIRSProfile.domain y f.fc (cLiftZ F₀)
    heq height irr slZ (lift ▸ f.invariant) (lift ▸ f.quartic) ord reg
    (nativeLM a wY W 32 70 uc) v hp hq pri extra
  let Q : BiPoly (Polynomial K) := resultant (cLiftZ F₀) G 1 32
  have wQ : P64Found.WtLE (F:=K) 0 0 1 0 Q :=
    B6402RegularSystem.resultant_weight (cLiftZ F₀) G 0 0 0 32 height gz
  have room : E.card<Fintype.card K := by
    have e : E.card≤0 := eps.trans (by simp)
    rw [BF64.card_ext3]
    exact e.trans_lt (by decide +kernel)
  refine ⟨Q,E,proper,cap,wQ,room,?_⟩
  intro z hz P pd pa root
  apply all z hz P (fits u P) pd
  · intro i; simp only [fits,Finset.mem_filter,Finset.mem_univ,true_and,y,eval_C]
  · rw [evalZContact_cLiftZ]
    exact root
  · rw [BinaryLargeGap.index_card,show N=2097152 from rfl]
    exact (by decide +kernel : W<2*((32-10)*A+10*2097152)).trans_le
      (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.mul_le_mul_left (32-10) pa) _))

private theorem list_with_denominator {u : I→K} (F₀ : ContactPoly K) (f : Model u (fun _=>0) 1)
    (lift : f.F=cLiftZ F₀) (wt : f.WF=5510000) (two : ∀ i,f.k i=2)
    (site : ∀ i,((F₀.coeff 1).coeff 4).eval (BinaryIRSProfile.domain i)≠0)
    (a : K[X]) (an : a≠0) (small : a.natDegree≤21)
    (rel : a*((F₀.coeff 1).coeff 4).derivative=a.derivative*(F₀.coeff 1).coeff 4)
    (S : Finset (K[X])) (pd : ∀ P∈S,P.natDegree≤wY)
    (pa : ∀ P∈S,A≤(fits u P).card) (root : ∀ P∈S,evalContact F₀ P=0) :
    S.card≤198 := by
  obtain ⟨Q,E,proper,cap,weight,room,all⟩ := native_equation F₀ f lift wt two site a an small rel
  have good (z : K) (hz : z∉E) (P : K[X]) (hP : P∈S) : BCHKSSubstitutionVanish.triEval Q z P=0 :=
    all z hz P (pd P hP) (pa P hP) (root P hP)
  exact (scalar_count_zero (F:=K) Q proper weight E room S good).trans cap


/-- Uniform regular scalar factors with small reduced logarithmic denominator. -/
def SmallDenominator {u : I→K} (F₀ : ContactPoly K) (f : Model u (fun _=>0) 1) : Prop :=
  f.WF=5510000 ∧ (∀ i,f.k i=2) ∧
    (denominator ((F₀.coeff 1).coeff 4)).natDegree≤21 ∧
    ∀ i,((F₀.coeff 1).coeff 4).eval (BinaryIRSProfile.domain i)≠0

theorem list_of_small_denominator {u : I→K} (F₀ : ContactPoly K) (f : Model u (fun _=>0) 1)
    (lift : f.F=cLiftZ F₀) (kind : SmallDenominator F₀ f)
    (S : Finset (K[X])) (pd : ∀ P∈S,P.natDegree≤wY)
    (pa : ∀ P∈S,A≤(fits u P).card) (root : ∀ P∈S,evalContact F₀ P=0) :
    S.card≤198 := by
  obtain ⟨wt,two,small,site⟩ := kind
  let a := (F₀.coeff 1).coeff 4
  have an : a≠0 := by
    intro z
    have h := site (0 : I)
    exact h (by change a.eval _=0; simp [z])
  obtain ⟨dn,rel⟩ := denominator_nonzero_and_relation a an
  exact list_with_denominator F₀ f lift wt two site (denominator a) dn small rel S pd pa root

end ProximityPrize.SubmissionBinaryLower.B6407AffineScalar

end Merged_AffineScalar6407

-- merged module SmallDenominatorProtocol6407
section Merged_SmallDenominatorProtocol6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407SmallDenominatorProtocol

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6401FactorBound (G_val cLiftZ evalZContact_cLiftZ cLiftZ_natDegree)
open B6407HybridP64 (A linePow)
open B6407HardScalarResidual (fits)
open B6402MixedDegree B6407RectangularOrdinate B6407RectangularScalarBudget
open B6402PrimarySystem P64LineOrder B6402RegularSystem
open B6407AffineScalar
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 1200
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index


def RemainingScalar : Prop :=
  ∀ (u : I → K) (F₀ : ContactPoly K) (f : Model u (fun _=>0) 1),
    f.F=cLiftZ F₀ → 5242874≤f.WF → (f.WF:ℚ)/wY<28/5 →
    resultant (F₀.coeff 0) (F₀.coeff 1) 5 4≠0 → B6407UniformProtocol.Outside f → ¬ B6407SpatialStationary.SpatialStationary f →
    B6407ScalarShell.SmallAlphabet F₀ f → ¬B6407RegularMissProtocol.UniformEven F₀ f → ¬B6407UniformUpperScalar.UpperUniform f → ¬B6407AdaptiveScalar.Covered f → ¬B6407RectangularScalar.CappedRegular F₀ f → ¬SmallDenominator F₀ f →
    ∀ (S : Finset (K[X])) (anchor : K[X]),
      S.card=91681 → anchor∈S → (S.filter (B6407ScalarConcentration.distant u anchor)).card≤578 →
      (∀ P∈S,P.natDegree≤wY) → (∀ P∈S,A≤(fits u P).card) → (∀ P∈S,B6407ScalarShell.LowFits u P) →
      (∀ P∈S,evalContact F₀ P=0) → (∀ P∈S,G_val f.WF f.k (fits u P)<20972) →
      (∀ P∈S,2*(f.WF:ℤ)-6*wY+2<B6407Density.density f.k (fits u P)) → False


theorem scalar_reduction (rest : RemainingScalar) : B6407RectangularScalar.RemainingScalar := by
  intro u F₀ f lift lo hi res outside spatial small notEven notUpper notAdaptive notCapped
    S anchor size mem near pd pa shell roots gap dense
  by_cases kind : SmallDenominator F₀ f
  · have bound := list_of_small_denominator F₀ f lift kind S pd pa roots
    omega
  · exact rest u F₀ f lift lo hi res outside spatial small notEven notUpper notAdaptive notCapped
      kind S anchor size mem near pd pa shell roots gap dense

theorem protocol (labels : B6407RectangularLabel.RemainingLabels) (scalar : RemainingScalar) :
    ProtocolClaim 6408 78705151 268435456 :=
  B6407RectangularProtocol.protocol labels (scalar_reduction scalar)

end ProximityPrize.SubmissionBinaryLower.B6407SmallDenominatorProtocol

end Merged_SmallDenominatorProtocol6407

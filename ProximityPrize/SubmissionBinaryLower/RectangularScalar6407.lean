import ProximityPrize.SubmissionBinaryLower.RectangularBudgetBridge6407
import ProximityPrize.SubmissionBinaryLower.RectangularScalarBudget6407
import ProximityPrize.SubmissionBinaryLower.AdaptiveScalar6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407RectangularScalar

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6401FactorBound (G_val cLiftZ evalZContact_cLiftZ cLiftZ_natDegree)
open B6407HybridP64 (A linePow)
open B6407HardScalarResidual (fits)
open B6402MixedDegree B6407RectangularOrdinate B6407RectangularScalarBudget
open B6402PrimarySystem P64LineOrder
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 1200
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index


def CappedRegular {u : I→K} (F₀ : ContactPoly K) (f : Model u (fun _=>0) 1) : Prop :=
  5505300≤f.WF ∧ (∀ i,f.k i=2) ∧ ((F₀.coeff 1).coeff 4).derivative=0 ∧
    ∀ i,((F₀.coeff 1).coeff 4).eval (BinaryIRSProfile.domain i)≠0

private theorem f0_cap {F : Type*} [Field F] [CharP F 2] (Q : ContactPoly F)
    (linear : Q.natDegree≤1) (inv : contactDeriv Q=0) (bound : (Q.coeff 0).natDegree≤5)
    (even : ((Q.coeff 1).coeff 4).derivative=0) : (Q.coeff 0).natDegree≤4 := by
  have rel := (B6407ScalarSecant.contact_coefficients Q linear inv).2
  have hc := congrArg (fun t : BiPoly F => t.coeff 4) rel
  rw [coeff_derivative,coeff_dXPoly,even] at hc
  have two : (2:F[X])=0 := CharP.cast_eq_zero _ 2
  have four : (4:F[X])=0 := by linear_combination 2*two
  have h5 : (Q.coeff 0).coeff 5=0 := by
    simpa only [show (4:ℕ)+1=5 by decide,Nat.cast_ofNat,four,zero_add,mul_one] using hc
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rcases eq_or_ne j 5 with rfl|ne
  · exact h5
  exact coeff_eq_zero_of_natDegree_lt (bound.trans_lt (by omega))

private theorem lift_degree {u : I→K} (F₀ : ContactPoly K) (f : Model u (fun _=>0) 1)
    (lift : f.F=cLiftZ F₀) (j : ℕ) : (F₀.coeff j).natDegree=(f.F.coeff j).natDegree := by
  rw [lift,cLiftZ,coeff_map]
  exact (natDegree_map_eq_of_injective (Polynomial.map_injective _ Polynomial.C_injective) _).symm

private theorem lift_ordinate_four {u : I→K} (F₀ : ContactPoly K) (f : Model u (fun _=>0) 1)
    (lift : f.F=cLiftZ F₀) (even : ((F₀.coeff 1).coeff 4).derivative=0) : ydeg f.F=4 := by
  have sp : evalZContact f.F 0=F₀ := by rw [lift,evalZContact_cLiftZ]
  have lin : F₀.natDegree≤1 := by
    have h := f.slope
    rw [lift,cLiftZ_natDegree] at h
    exact h.le
  have inv : contactDeriv F₀=0 := by
    rw [←sp,←B6401Main.evalZContact_contactDeriv,f.invariant]
    simp [evalZContact]
  have cap := f0_cap F₀ lin inv ((lift_degree F₀ f lift 0).le.trans (f.degree 0)) even
  have all (j : ℕ) : (f.F.coeff j).natDegree≤4 := by
    rcases j with _|(_|j)
    · rw [←lift_degree F₀ f lift]
      exact cap
    · exact f.quartic.le
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [f.slope]; omega),natDegree_zero]
      decide
  apply Nat.le_antisymm ((ydeg_le_iff f.F 4).mpr all)
  have h := (ydeg_le_iff f.F (ydeg f.F)).mp le_rfl 1
  rwa [f.quartic] at h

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

private theorem native_budget {u : I→K} (f : Model u (fun _=>0) 1)
    (lo : 5505300≤f.WF) (h0 : mixed 0 f.F=0) (yd : ydeg f.F=4) :
    B6407RectangularRegular.Surplus («I»:=I) f.F wY W 32 0 0 0 32 10 70 := by
  apply B6407RectangularBudgetBridge.seedfree f.F wY W 32 32 10 70
    (by decide) (by decide) (by decide) h0
  rw [BinaryLargeGap.index_card,show N=2097152 from rfl,f.fw,yd,show wY=1048575 from rfl]
  exact numeric_surplus f.WF lo

private theorem native_equation {u : I→K} (F₀ : ContactPoly K) (f : Model u (fun _=>0) 1)
    (lift : f.F=cLiftZ F₀) (kind : CappedRegular F₀ f) :
    ∃ (Q : BiPoly (Polynomial K)) (E : Finset K), Q≠0 ∧ Q.natDegree≤198 ∧
      P64Found.WtLE (F:=K) 0 0 1 0 Q ∧ E.card<Fintype.card K ∧
      ∀ z∉E,∀ P : K[X],P.natDegree≤wY → A≤(fits u P).card →
        evalContact F₀ P=0 → BCHKSSubstitutionVanish.triEval Q z P=0 := by
  classical
  obtain ⟨lo,two,even,a⟩ := kind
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
  have yd := lift_ordinate_four F₀ f lift even
  have reg (i : I) : evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0 := by
    rw [lift]
    exact lift_regular F₀ _ (a i)
  have bud' := native_budget f lo h0 yd
  obtain ⟨G,E,proper,gz,cap,eps,all⟩ := B6407RectangularRegular.equation («K»:=K) («I»:=I)
    (w:=wY) (W:=W) (WF:=f.WF) (s:=32) (q:=0) (T:=0) (H:=0) (m:=32) (b:=10) (J:=70)
    (by decide) (by decide) (by decide) (by decide) BinaryIRSProfile.domain y
    (fun i => (natDegree_C (u i)).le) f.fc f.F f.eq h0.le f.irreducible f.slope f.invariant f.lifted
    yd.le f.quartic ord exactOrd reg bud'
  let Q : BiPoly (Polynomial K) := resultant f.F G 1 32
  have wQ : P64Found.WtLE (F:=K) 0 0 1 0 Q :=
    B6402RegularSystem.resultant_weight f.F G 0 0 0 32 h0.le gz
  have room : E.card<Fintype.card K := by
    have e : E.card≤0 := eps.trans (by simp)
    rw [BF64.card_ext3]
    exact e.trans_lt (by decide +kernel)
  refine ⟨Q,E,proper,cap,wQ,room,?_⟩
  intro z hz P pd pa root
  apply all z hz P (fits u P) pd
  · intro i; simp only [fits,Finset.mem_filter,Finset.mem_univ,true_and,y,eval_C]
  · rw [lift,evalZContact_cLiftZ]
    exact root
  · rw [BinaryLargeGap.index_card,show N=2097152 from rfl]
    exact (by decide +kernel : W<2*((32-10)*A+10*2097152)).trans_le
      (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.mul_le_mul_left (32-10) pa) _))

/-- The small rectangular ticket prices the all-regular square-leading
uniform scalar profile, including the weight-5,510,000 stress case. -/
theorem list_of_capped_regular {u : I→K} (F₀ : ContactPoly K) (f : Model u (fun _=>0) 1)
    (lift : f.F=cLiftZ F₀) (kind : CappedRegular F₀ f)
    (S : Finset (K[X])) (pd : ∀ P∈S,P.natDegree≤wY)
    (pa : ∀ P∈S,A≤(fits u P).card) (root : ∀ P∈S,evalContact F₀ P=0) :
    S.card≤198 := by
  obtain ⟨Q,E,proper,cap,weight,room,all⟩ := native_equation F₀ f lift kind
  have good (z : K) (hz : z∉E) (P : K[X]) (hP : P∈S) : BCHKSSubstitutionVanish.triEval Q z P=0 :=
    all z hz P (pd P hP) (pa P hP) (root P hP)
  exact (scalar_count_zero (F:=K) Q proper weight E room S good).trans cap

def RemainingScalar : Prop :=
  ∀ (u : I → K) (F₀ : ContactPoly K) (f : Model u (fun _=>0) 1),
    f.F=cLiftZ F₀ → 5242874≤f.WF → (f.WF:ℚ)/wY<28/5 →
    resultant (F₀.coeff 0) (F₀.coeff 1) 5 4≠0 → B6407UniformProtocol.Outside f → ¬ B6407SpatialStationary.SpatialStationary f →
    B6407ScalarShell.SmallAlphabet F₀ f → ¬B6407RegularMissProtocol.UniformEven F₀ f → ¬B6407UniformUpperScalar.UpperUniform f → ¬B6407AdaptiveScalar.Covered f → ¬CappedRegular F₀ f →
    ∀ (S : Finset (K[X])) (anchor : K[X]),
      S.card=91681 → anchor∈S → (S.filter (B6407ScalarConcentration.distant u anchor)).card≤660 →
      (∀ P∈S,P.natDegree≤wY) → (∀ P∈S,A≤(fits u P).card) → (∀ P∈S,B6407ScalarShell.LowFits u P) →
      (∀ P∈S,evalContact F₀ P=0) → (∀ P∈S,G_val f.WF f.k (fits u P)<20972) →
      (∀ P∈S,2*(f.WF:ℤ)-6*wY+2<B6407Density.density f.k (fits u P)) → False

theorem scalar_reduction (rest : RemainingScalar) : B6407AdaptiveScalar.RemainingScalar := by
  intro u F₀ f lift lo hi res outside spatial small notEven notUpper notAdaptive S anchor size mem near pd pa shell roots gap dense
  by_cases kind : CappedRegular F₀ f
  · have k := list_of_capped_regular F₀ f lift kind S pd pa roots
    omega
  · exact rest u F₀ f lift lo hi res outside spatial small notEven notUpper notAdaptive kind
      S anchor size mem near pd pa shell roots gap dense

theorem protocol_outside_rectangular (labels : B6407LabelAlphabet.RemainingLabels)
    (band1b : B6407HardFactorResidual.Band1bLabels)
    (scalar : RemainingScalar) (band1bS : B6407HardScalarResidual.Band1bScalar) : ProtocolClaim 6408 78705137 268435456 :=
  B6407AdaptiveScalar.protocol_of_uncovered_scalar labels band1b (scalar_reduction scalar) band1bS

end ProximityPrize.SubmissionBinaryLower.B6407RectangularScalar

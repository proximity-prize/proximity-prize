import ProximityPrize.SubmissionBinaryLower.UniformUpperBudget6407
import ProximityPrize.SubmissionBinaryLower.RegularMissProtocol6407
import ProximityPrize.SubmissionBinaryLower.HardAuxiliary
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407UniformUpperScalar

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402MixedDegree B6402HardFactor
open B6407HybridP64 (A linePow)
open B6401FactorBound (G_val cLiftZ evalZContact_cLiftZ)
open B6402HardAuxiliary B6402InterpolationPrice B6402DimensionBudget B6402SeedCoordinates
open B6407UniformUpperBudget
open B6407HardScalarResidual (fits)
open scoped BigOperators Classical

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

def UpperUniform {u : I→K} (f : Model u (fun _=>0) 1) : Prop :=
  5513100≤f.WF ∧ ∀ i,f.k i=2

private theorem constant_height {u : I→K} (F₀ : ContactPoly K) (f : Model u (fun _=>0) 1)
    (lift : f.F=cLiftZ F₀) : mixed 0 f.F=0 := by
  have noTilt : tilt 0 f.F=f.F := by simp [tilt,slopeScale]
  rw [mixed,noTilt,lift]
  exact B6402ScalarLift.constant_height F₀

private theorem all_marked {u : I→K} (f : Model u (fun _=>0) 1) (two : ∀ i,f.k i=2) :
    marked f.k=Finset.univ := by simp [marked,two]

theorem partition {F D : Type} [Field F] [CharP F 2] [Fintype D] [DecidableEq D]
    (k : D→ℕ) (x : D↪F) (f : ContactPoly (Polynomial F)) :
    (regular k x f).card+(exceptional k x f).card=(marked k).card := by
  unfold regular exceptional
  have h := Finset.card_filter_add_card_filter_not (s:=marked k)
    (fun i => P64LineOrder.evalXAt (f.coeff 1) (x i)≠0)
  simpa only [not_ne_iff] using h

private theorem zero_eqn_count {F : Type*} [Field F] [Fintype F]
    (Q : BiPoly (Polynomial F)) (proper : Q≠0) (weight : P64Found.WtLE (F:=F) 0 0 1 0 Q)
    (E : Finset F) (room : E.card<Fintype.card F) (S : Finset (F[X]))
    (capture : ∀ z∉E,∀ P∈S,BCHKSSubstitutionVanish.triEval Q z P=0) :
    S.card≤Q.natDegree := by
  have zcap (j a : ℕ) : ((Q.coeff j).coeff a).natDegree≤0 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n large
    by_contra ne
    have h := weight a j n ne
    simpa [show ¬n≤0 by omega] using h
  exact B6402ScalarEquation.count Q proper 0 zcap E (by simpa only [add_zero] using room) S capture

def Paid {u : I→K} (f : Model u (fun _=>0) 1) (weight : ℕ) : Prop :=
    (∑ i,(localSize (mi M B (f.k i)) Slope 0 0-localSize (mi M B (f.k i)-f.k i) (Slope-1) 0 (0-0)))+
      ((regular f.k BinaryIRSProfile.domain f.F).card:ℤ)*(regularCost J Slope M B*(0+Slope*0+1):ℕ)+
      ((exceptional f.k BinaryIRSProfile.domain f.F).card:ℤ)*(exceptionalCost Slope B*(0+1+(J+16*B+2)*0):ℕ) <
      sourceSize wY weight Slope 0 0-sourceSize wY (weight-f.WF) (Slope-1) 0 (0-0)

private theorem pays {u : I→K} (f : Model u (fun _=>0) 1) (upper : UpperUniform f) : Paid f W := by
  unfold Paid
  have ha := all_marked f upper.2
  have sum := partition (F:=K) (D:=I) f.k BinaryIRSProfile.domain f.F
  rw [ha,Finset.card_univ,BinaryLargeGap.index_card] at sum
  have base := budget f.WF (regular f.k BinaryIRSProfile.domain f.F).card
    (exceptional f.k BinaryIRSProfile.domain f.F).card upper.1 sum
  simp only [upper.2,mi,ite_true,Nat.sub_zero,zero_mul,zero_add,add_zero,Nat.mul_one,Finset.sum_const,
    nsmul_eq_mul,Finset.card_univ,BinaryLargeGap.index_card,Nat.cast_ofNat]
  exact base

theorem list_with_budget {u : I→K} (F₀ : ContactPoly K) (f : Model u (fun _=>0) 1)
    (lift : f.F=cLiftZ F₀) (weight : ℕ) (cap : weight/(wY-1)≤J)
    (load : weight<2*((M-B)*A+B*(marked f.k).card)) (pay : Paid f weight)
    (S : Finset (K[X])) (degree : ∀ P∈S,P.natDegree≤wY)
    (many : ∀ P∈S,A≤(fits u P).card) (roots : ∀ P∈S,evalContact F₀ P=0) :
    S.card≤22778 := by
  classical
  let y (i : I) := C (u i)
  have l (i : I) : linePow u (fun _=>0) 1 i=y i := by simp [y,B6407HybridP64.linePow]
  have ord (i : I) : twOrdGE (B6402PrimarySystem.localized (BinaryIRSProfile.domain i) (y i) f.fc) (f.k i) := by
    rw [←l i]
    exact f.ord i
  have exactOrd (i : I) : ∃ a b,a+b=f.k i ∧
      twCoeff (B6402PrimarySystem.localized (BinaryIRSProfile.domain i) (y i) f.fc) a b≠0 := by
    rw [←l i]
    exact f.exactOrd i
  have zeroH := constant_height F₀ f lift
  obtain ⟨v,E,hE,proper,_,_,vanish⟩ := auxiliary
    (w:=wY) (W:=weight) (WF:=f.WF) (s:=Slope) (q:=0) (T:=0) (H:=0) (m:=M) (b:=B) (J:=J)
    (by decide) (by decide) (by decide) cap (by decide) (by decide) (by decide)
    (by simp) (by decide)
    BinaryIRSProfile.domain y (fun i => (natDegree_C (u i)).le) f.k f.fc f.F f.eq f.fw zeroH f.slope f.invariant
    f.irreducible f.lifted f.degree f.quartic ord exactOrd pay
  let G := source 0 0 v
  let Q := resultant f.F G 1 Slope
  have g := source_bounds (by decide : 0<wY) v
  have zg : P64Found.WtLE (F:=K) 0 0 1 0 Q :=
    B6402RegularSystem.resultant_weight f.F G 0 0 0 Slope zeroH.le g.2.2.2
  have room : E.card<Fintype.card K := by
    have no : E.card≤0 := hE.trans (by simp)
    rw [BF64.card_ext3]
    exact no.trans_lt (by decide +kernel)
  have capture (z : K) (hz : z∉E) (P : K[X]) (hP : P∈S) : BCHKSSubstitutionVanish.triEval Q z P=0 := by
    apply vanish z hz P (fits u P) (degree P hP)
    · intro i
      simp only [fits,Finset.mem_filter,Finset.mem_univ,true_and,y,eval_C]
    · rw [lift,evalZContact_cLiftZ]
      exact roots P hP
    · exact load.trans_le
        (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.mul_le_mul_left (M-B) (many P hP)) _))
  have properQ : Q≠0 := by simpa only [Q,G] using proper
  have h : S.card≤Q.natDegree := zero_eqn_count (F:=K) Q properQ zg E room S capture
  have qcap : Q.natDegree≤22778 := B6402RegularLocator.ordinate_cap (w:=wY) (W:=weight) (s:=Slope) (J:=J)
    (by decide) cap f.F G g.2.2.1 (f.degree 0) f.quartic.le
  exact h.trans qcap

/-- Upper part of the uniform scalar shell, including arbitrary quartic
leading and middle coefficients. The auxiliary is itself seed-constant. -/
theorem upper_list {u : I→K} (F₀ : ContactPoly K) (f : Model u (fun _=>0) 1)
    (lift : f.F=cLiftZ F₀) (upper : UpperUniform f)
    (S : Finset (K[X])) (degree : ∀ P∈S,P.natDegree≤wY)
    (many : ∀ P∈S,A≤(fits u P).card) (roots : ∀ P∈S,evalContact F₀ P=0) :
    S.card≤22778 := by
  have card : (marked f.k).card=2097152 := by
    calc
      _ = Fintype.card I := (congrArg Finset.card (all_marked f upper.2)).trans Finset.card_univ
      _ = _ := BinaryLargeGap.index_card
  have load : W<2*((M-B)*A+B*(marked f.k).card) := by rw [card]; decide +kernel
  exact list_with_budget F₀ f lift W (by decide +kernel) load (pays f upper) S degree many roots

def RemainingScalar : Prop :=
  ∀ (u : I → K) (F₀ : ContactPoly K) (f : Model u (fun _=>0) 1),
    f.F=cLiftZ F₀ → 5242874≤f.WF → (f.WF:ℚ)/wY<28/5 →
    resultant (F₀.coeff 0) (F₀.coeff 1) 5 4≠0 → B6407UniformProtocol.Outside f → ¬ B6407SpatialStationary.SpatialStationary f →
    B6407ScalarShell.SmallAlphabet F₀ f → ¬B6407RegularMissProtocol.UniformEven F₀ f → ¬UpperUniform f →
    ∀ (S : Finset (K[X])) (anchor : K[X]),
      S.card=91681 → anchor∈S → (S.filter (B6407ScalarConcentration.distant u anchor)).card≤660 →
      (∀ P∈S,P.natDegree≤wY) → (∀ P∈S,A≤(fits u P).card) → (∀ P∈S,B6407ScalarShell.LowFits u P) →
      (∀ P∈S,evalContact F₀ P=0) → (∀ P∈S,G_val f.WF f.k (fits u P)<20972) →
      (∀ P∈S,2*(f.WF:ℤ)-6*wY+2<B6407Density.density f.k (fits u P)) → False

theorem scalar_reduction (rest : RemainingScalar) : B6407RegularMissProtocol.RemainingScalar := by
  intro u F₀ f lift lo hi res outside spatial small notEven S anchor size mem near degree many shell roots gap dense
  by_cases upper : UpperUniform f
  · have h := upper_list F₀ f lift upper S degree many roots
    omega
  · exact rest u F₀ f lift lo hi res outside spatial small notEven upper S anchor size mem near degree many
      shell roots gap dense

theorem protocol_outside_uniform_tickets (labels : B6407LabelAlphabet.RemainingLabels)
    (band1b : B6407HardFactorResidual.Band1bLabels)
    (scalar : RemainingScalar) (band1bS : B6407HardScalarResidual.Band1bScalar) : ProtocolClaim 6408 78705137 268435456 :=
  B6407RegularMissProtocol.protocol_outside_uniform_even labels band1b (scalar_reduction scalar) band1bS

end ProximityPrize.SubmissionBinaryLower.B6407UniformUpperScalar

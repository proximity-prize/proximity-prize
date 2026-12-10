import ProximityPrize.SubmissionBinaryLower.Binary6407DensityPacket
import ProximityPrize.SubmissionBinaryLower.HardFactorResidual6407
import ProximityPrize.SubmissionBinaryLower.HardScalarResidual6407
import ProximityPrize.SubmissionBinaryLower.ScalarLift
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Density
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6407HybridP64 (A BadOn6407)
open B6401FactorBound (G_val cLiftZ)
open BinaryWeightedMultiplicity

set_option autoImplicit false
set_option maxHeartbeats 1600000

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

def StrictLabels : Prop :=
  ∀ {u₀ u₁ : I → K} {q : ℕ}, q=1 ∨ q=2 → ∀ f : Model u₀ u₁ q,
    5242874≤f.WF → f.WF<5872020 → wYZ q f.F≤1902 → B6402MixedDegree.mixed q f.F<106*q →
    ∀ (S : Finset K) (P : K → K[X]) (Az : K → Finset I),
      (∀ z∈S,(P z).natDegree≤wY) →
      (∀ z∈S,evalContact (evalZContact f.F z) (P z)=0) →
      (∀ z∈S,A≤(Az z).card) →
      (∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i) →
      (∀ z∈S,BadOn6407 u₀ u₁ (Az z)) →
      (∀ z∈S,G_val f.WF f.k (Az z)<20972) →
      (∀ z∈S,2*(f.WF:ℤ)-6*wY+2<density f.k (Az z)) →
      S.card≤q*6000000000000000000

def StrictScalar : Prop :=
  ∀ (u : I → K) (F₀ : ContactPoly K) (f : Model u (fun _=>0) 1),
    f.F=cLiftZ F₀ → 5242874≤f.WF → (f.WF:ℚ)/wY<28/5 →
    resultant (F₀.coeff 0) (F₀.coeff 1) 5 4≠0 →
    ∀ (S : Finset (K[X])), (∀ P∈S,P.natDegree≤wY) →
      (∀ P∈S,A≤(B6407HardScalarResidual.fits u P).card) →
      (∀ P∈S,evalContact F₀ P=0) →
      (∀ P∈S,G_val f.WF f.k (B6407HardScalarResidual.fits u P)<20972) →
      (∀ P∈S,2*(f.WF:ℤ)-6*wY+2<density f.k (B6407HardScalarResidual.fits u P)) →
      S.card≤91680

def StrictScalarOnAt (cap : ℕ) (accept : (I → K) → K[X] → Prop) : Prop :=
  ∀ (u : I → K) (F₀ : ContactPoly K) (f : Model u (fun _=>0) 1),
    f.F=cLiftZ F₀ → 5242874≤f.WF → (f.WF:ℚ)/wY<28/5 →
    resultant (F₀.coeff 0) (F₀.coeff 1) 5 4≠0 →
    ∀ (S : Finset (K[X])), (∀ P∈S,P.natDegree≤wY) →
      (∀ P∈S,A≤(B6407HardScalarResidual.fits u P).card) →
      (∀ P∈S,evalContact F₀ P=0) →
      (∀ P∈S,G_val f.WF f.k (B6407HardScalarResidual.fits u P)<20972) →
      (∀ P∈S,2*(f.WF:ℤ)-6*wY+2<density f.k (B6407HardScalarResidual.fits u P)) →
      (∀ P∈S,accept u P) → S.card≤cap

abbrev StrictScalarOn (accept : (I → K) → K[X] → Prop) : Prop :=
  StrictScalarOnAt 91680 accept

private theorem fund {q : ℕ} (hq : q=1 ∨ q=2) : Funded q := by
  rcases hq with rfl | rfl
  · exact funded1
  · exact funded2

private theorem degree_low {WF : ℕ} (lo : 5242874≤WF) : (5242874:ℚ)/1048575≤(WF:ℚ)/wY := by
  change (5242874:ℚ)/1048575≤(WF:ℚ)/1048575
  exact div_le_div_of_nonneg_right (by exact_mod_cast lo) (by decide)

private theorem degree_high {WF : ℕ} (hi : WF<5872020) : (WF:ℚ)/wY≤28/5 := by
  apply (div_le_iff₀ (by decide : (0:ℚ)<wY)).mpr
  change (WF:ℚ)≤(28:ℚ)/5*1048575
  norm_num
  exact_mod_cast hi.le

theorem labels_reduction (strict : StrictLabels) : B6407HardFactorResidual.RemainingLabels := by
  intro u₀ u₁ q hq f lo hi seed h S P Az deg onF many agree bad gap
  by_cases kind : ∃ z∈S,Mild f.k (Az z) f.WF
  · obtain ⟨z,hz,small⟩ := kind
    obtain ⟨t,R,_,eq⟩ := of_witness f (fund hq) seed (degree_low lo) (degree_high hi) (Az z) small (gap z hz)
    have outcomes a (ha : a∈S) :=
      eq.witnesses a (P a) (Az a) (deg a ha) (many a ha) (fun i hi => (agree a ha i).mp hi) (onF a ha) (gap a ha)
    have hle := B6407CapSound.priced_labels u₀ u₁ (t.plan.m-t.d) t.B t.plan.cap t.WP t.D q (slotBudget q)
      t.witness hq eq.allowance R eq.proper eq.weight eq.degree eq.height
      S P Az deg (fun a ha => (outcomes a ha).1) many agree bad (fun a ha => (outcomes a ha).2)
    exact (Nat.cast_le.mp hle).trans (Nat.mul_le_mul_left q (by decide))
  · exact strict hq f lo hi seed h S P Az deg onF many agree bad gap
      (fun z hz => lt_of_not_ge (fun small => kind ⟨z,hz,small⟩))

private theorem scalar_height {u : I → K} (f : Model u (fun _=>0) 1) (F₀ : ContactPoly K)
    (lift : f.F=cLiftZ F₀) : wYZ 1 f.F≤1902 := by
  have zero : wYZ 0 f.F=0 := by rw [lift]; exact B6402ScalarLift.constant_height F₀
  have coeff : ∀ k j i,(((f.F.coeff k).coeff j).coeff i).natDegree≤0 := natDegree_Z_le_of_wYZ zero.le
  rw [wYZ_le_iff]
  intro k j i hn
  have hne : (f.F.coeff k).coeff j≠0 := by intro hb; simp [hb] at hn
  have yd := (le_natDegree_of_ne_zero hne).trans (f.degree k)
  have v := coeff k j i
  omega

theorem scalar_reductionOn_at {accept : (I → K) → K[X] → Prop} {cap : ℕ}
    (floor : 91680≤cap) (strict : StrictScalarOnAt cap accept) :
    B6407HardScalarResidual.RemainingScalarOnAt cap accept := by
  intro u F₀ f lift lo hi res S deg many onF gap admit
  let Az := B6407HardScalarResidual.fits u
  by_cases kind : ∃ P∈S,Mild f.k (Az P) f.WF
  · obtain ⟨P,hP,small⟩ := kind
    obtain ⟨t,R,ok,eq⟩ := of_witness f funded1 (scalar_height f F₀ lift) (degree_low lo) hi.le (Az P) small (gap P hP)
    have fieldSize : Fintype.card K=2^192 := BF64.card_ext3
    have room : (∅ : Finset K).card+t.plan.cap<Fintype.card K := by
      rw [fieldSize,Finset.card_empty,zero_add]
      exact ok.fieldRoom
    have card := B6402ScalarEquation.count R eq.proper _ eq.height ∅ room S (fun z _ Q hQ =>
      (eq.witnesses z Q (Az Q) (deg Q hQ) (many Q hQ)
        (fun i hi => by simpa using (Finset.mem_filter.mp hi).2)
        (by rw [lift,B6401FactorBound.evalZContact_cLiftZ]; exact onF Q hQ) (gap Q hQ)).1)
    exact card.trans (eq.degree.trans (ok.degree.trans ((by decide : _≤91680).trans floor)))
  · exact strict u F₀ f lift lo hi res S deg many onF gap
      (fun P hP => lt_of_not_ge (fun small => kind ⟨P,hP,small⟩)) admit

theorem scalar_reductionOn {accept : (I → K) → K[X] → Prop} (strict : StrictScalarOn accept) :
    B6407HardScalarResidual.RemainingScalarOn accept :=
  scalar_reductionOn_at le_rfl strict

theorem scalar_reduction (strict : StrictScalar) : B6407HardScalarResidual.RemainingScalar := by
  have strictOn : StrictScalarOn (fun _ _ => True) := by
    intro u F₀ f lift lo hi res S deg many roots gap dense _
    exact strict u F₀ f lift lo hi res S deg many roots gap dense
  intro u F₀ f lift lo hi res S deg many roots gap
  exact scalar_reductionOn strictOn u F₀ f lift lo hi res S deg many roots gap (fun _ _ => trivial)


end ProximityPrize.SubmissionBinaryLower.B6407Density

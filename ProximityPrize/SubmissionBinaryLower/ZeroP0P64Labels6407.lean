import ProximityPrize.SubmissionBinaryLower.ZeroP0P64Numbers06407
import ProximityPrize.SubmissionBinaryLower.ZeroP0P64Numbers16407
import ProximityPrize.SubmissionBinaryLower.ShearedP64Capture6407
import ProximityPrize.SubmissionBinaryLower.MixedP64Labels6407
import ProximityPrize.SubmissionBinaryLower.B6407CapSound
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroP0P64

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401ResLineOrd B6401QuotInterp B6402HardFactor B6402MixedDegree
open B6407GradedShear P64LineOrder B6402PrimarySystem
open B6402RegularSystem B6407IntFarkas P64Caps.Weighted B6402SeedCoordinates
open B6407HybridP64 (A BadOn6407 linePow)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 5500
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

abbrev auxSeed (q : ℕ) : ℕ := 1500000000*q
abbrev finalSeed (q : ℕ) : ℕ := 1500351072*q

abbrev priceWeight : ℕ := 39638229231
abbrev priceGap : ℕ := 53581536
abbrev priceDegree : ℕ := 37803
abbrev cap (q : ℕ) : ℕ := q*6000000000000000000-2097152*(106*q)

private def witness (q : ℕ) : CapWitness :=
  { useP64:=true,h0:=249,q_aux:=17179869184,slack:=148,P0:=463,
    M0:=433311,Cd:=3139196799,Ch:=17180020391*q,c1Bkt:=0,c0Bkt:=0 }

theorem priced_check (q : ℕ) (hq : q=1 ∨ q=2) :
    Binary6407NativeCaps.allowance 8384 priceDegree priceWeight priceGap q (finalSeed q) (cap q)
      (witness q)=true := by
  rcases hq with rfl|rfl <;> decide +kernel

/-- The two dimension endpoints cover whole bands of generic factors. This
predicate takes the reduced degree directly. -/
def Covered {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : Prop :=
  (∀ i,f.k i=2) ∧
    (∀ i,evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0) ∧
    ∃ d : K[X][X],IsReduced ((f.F.coeff 1).coeff 4) d ∧
      ((5504993≤f.WF ∧ f.WF≤5505550 ∧ d.natDegree≤108662) ∨
       (5505551≤f.WF ∧ f.WF≤5511799 ∧ d.natDegree≤116577))

theorem labels_of_covered {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2) (f : Model u₀ u₁ q)
    (ht : mixed q f.F<106*q) (kind : Covered f)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (pd : ∀ z∈S,(P z).natDegree≤wY)
    (van : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (pa : ∀ z∈S,A≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z)) : S.card≤q*6000000000000000000 := by
  classical
  obtain ⟨two,reg,d,red,band⟩ := kind
  have upper : f.WF≤5511799 := by rcases band with h|h <;> omega
  have part := factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red
  have floor : 5*q+seedDegree d≤mixed q f.F := by have p := part.2.2; omega
  have ceil : seedDegree d≤101*q := by omega
  have w : wY=1048575 := rfl
  have room : mixed q f.F≤auxSeed q := by unfold auxSeed; omega
  have budget : GradedSurplus I d f.F wY 29536871295 3312 q (auxSeed q) (mixed q f.F) 9500 1116 24555 := by
    rcases band with cut|cut
    · apply surplus_of_endpoint d f.F wY 29536871295 5504993 3312 q (auxSeed q) 9500 1116 24555 108662
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (f.fw.symm ▸ cut.1) cut.2.2 (by decide) room floor
        (by unfold auxSeed; omega) (by unfold auxSeed; omega)
        (by unfold auxSeed; omega) (by unfold auxSeed; omega)
      rw [BinaryLargeGap.index_card,show N=2097152 from rfl,w]
      exact B6407ZeroP0P64Numbers.endpoint0 q (mixed q f.F) (seedDegree d) hq ht.le floor
    · apply surplus_of_endpoint d f.F wY 29536871295 5505551 3312 q (auxSeed q) 9500 1116 24555 116577
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (f.fw.symm ▸ cut.1) cut.2.2 (by decide) room floor
        (by unfold auxSeed; omega) (by unfold auxSeed; omega)
        (by unfold auxSeed; omega) (by unfold auxSeed; omega)
      rw [BinaryLargeGap.index_card,show N=2097152 from rfl,w]
      exact B6407ZeroP0P64Numbers.endpoint1 q (mixed q f.F) (seedDegree d) hq ht.le floor
  let y := linePow u₀ u₁ q
  have hy := B6407HybridP64.linePow_natDegree_le u₀ u₁ q
  have ord (i : I) : twOrdGE (localized (BinaryIRSProfile.domain i) (y i) f.fc) 2 := by
    rw [←two i]
    exact f.ord i
  have exactOrd (i : I) : ∃ p r,p+r=2 ∧ twCoeff (localized (BinaryIRSProfile.domain i) (y i) f.fc) p r≠0 := by
    rw [←two i]
    exact f.exactOrd i
  obtain ⟨u,v,proper,sourceCap,primary,tests⟩ :=
    interpolate_graded (w:=wY) (W:=29536871295) (WF:=f.WF) (s:=3312) (q:=q)
      (T:=auxSeed q) (H:=mixed q f.F) (m:=9500) (b:=1116) (J:=24555) (by decide) (by decide)
      room BinaryIRSProfile.domain y hy f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
      f.lifted ord exactOrd d red.1 red.2.1 part.1 budget
  have oCap := native_resultant_cap (shearRatio d) f.F (source q (auxSeed q) u) 3312 24555
    f.slope (source_bounds (by decide : 0<wY) u).2.1 part.1.le sourceCap
  obtain ⟨Q,E,qn,qdeg,qw,qs,olow,esize,capture⟩ :=
    B6407ShearedP64.cleared_from_solution (w:=wY) (W:=29536871295) (WF:=f.WF) (s:=3312) (q:=q)
      (T:=auxSeed q) (H:=mixed q f.F) (m:=9500) (b:=1116) (J:=24555)
      (by decide) (by decide) (by decide) BinaryIRSProfile.domain y f.fc f.F f.eq le_rfl f.fw.le
      (by omega) f.irreducible f.slope f.invariant f.quartic ord reg u v proper oCap primary tests
  rw [BinaryLargeGap.index_card,show N=2097152 from rfl] at qw esize
  have whi : weightedSupportDegree Q wY≤priceWeight := by unfold priceWeight; omega
  have sd j a : ((Q.coeff j).coeff a).natDegree≤finalSeed q := (qs j a).trans (by
    unfold auxSeed finalSeed
    omega)
  let clean := S\E
  have memS {z : K} (h : z∈clean) : z∈S := (Finset.mem_sdiff.mp h).1
  have roots (z : K) (hz : z∈clean) : BCHKSSubstitutionVanish.triEval Q z (P z)=0 := by
    apply capture z (Finset.mem_sdiff.mp hz).2 (P z) (Az z) (pd z (memS hz))
      (fun i => by simpa only [y,B6407HybridP64.eval_linePow] using agree z (memS hz) i)
      (van z (memS hz))
    rw [BinaryLargeGap.index_card,show N=2097152 from rfl]
    exact (by decide +kernel : 29536871295<2*((9500-1116)*A+1116*2097152)).trans_le
      (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.mul_le_mul_left (9500-1116) (pa z (memS hz))) _))
  have gap (z : K) (hz : z∈clean) :
      (weightedSupportDegree Q wY:ℤ)-
        (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ))+
        (2*8384:ℤ)*((Az z).card-(A:ℤ))≤(priceGap:ℤ) := by
    have sb (i : I) : (26704:ℤ)≤lineOrd Q (BinaryIRSProfile.domain i) (y i) := by
      exact_mod_cast olow i
    have ss := Finset.sum_le_sum (fun i (_ : i∈Az z) => sb i)
    simp only [Finset.sum_const,nsmul_eq_mul] at ss
    have ww : (weightedSupportDegree Q wY:ℤ)≤(priceWeight:ℤ) := by exact_mod_cast whi
    have nn : (A:ℤ)≤(Az z).card := by exact_mod_cast pa z (memS hz)
    change (weightedSupportDegree Q wY:ℤ)-(∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (y i):ℤ))+_≤_
    norm_num [priceGap,priceWeight,A] at ww nn ⊢
    linarith only [ss,ww,nn]
  have price := B6407CapSound.priced_labels u₀ u₁ 8384 priceDegree (finalSeed q)
    priceWeight priceGap q (cap q) (witness q) hq (priced_check q hq) Q qn whi qdeg sd
    clean P Az (fun z hz => pd z (memS hz)) roots (fun z hz => pa z (memS hz))
    (fun z hz => agree z (memS hz)) (fun z hz => bad z (memS hz)) gap
  have size := (Nat.cast_le (α:=ℚ)).mp price
  have cover := (Finset.card_le_card (show S⊆clean∪E from by
    intro z hz
    by_cases h : z∈E
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz,h⟩))).trans (Finset.card_union_le _ _)
  have limit : 2097152*(106*q)≤q*6000000000000000000 := by omega
  have ecap := esize.trans (Nat.mul_le_mul_left 2097152 ht.le)
  exact (cover.trans (Nat.add_le_add size ecap)).trans (Nat.sub_add_cancel limit).le

def RemainingLabels : Prop :=
  ∀ {u₀ u₁ : I→K} {q : ℕ}, q=1 ∨ q=2 → ∀ f : Model u₀ u₁ q,
    5242874≤f.WF → f.WF<5872020 → wYZ q f.F≤1755 → mixed q f.F<106*q →
    B6407UniformProtocol.Outside f → B6407StationaryQuartic.Stationary f → ¬ B6407SpatialStationary.SpatialStationary f → B6407LabelAlphabet.charge f<30000 → ¬B6407RectangularLabel.CappedRegular f → ¬B6407TotalDegreeMixedLabel.Covered f → ¬B6407GradedShear.WideCovered f → ¬B6407ZeroMiddle.FullCovered f → ¬B6407QuarticPencil.Covered f → ¬B6407ShearEdge.Covered f → ¬B6407TangentInterpolation.Covered f → ¬B6407ShearHeight.Covered f → ¬B6407ShearedP64.Covered f → ¬B6407MixedP64.Covered f → ¬Covered f →
    ∀ (S : Finset K) (P : K → K[X]) (Az : K → Finset I),
      (∀ z∈S,(P z).natDegree≤wY) →
      (∀ z∈S,evalContact (evalZContact f.F z) (P z)=0) →
      (∀ z∈S,A≤(Az z).card) →
      (∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i) →
      (∀ z∈S,BadOn6407 u₀ u₁ (Az z)) →
      (∀ z∈S,B6401FactorBound.G_val f.WF f.k (Az z)<20972) →
      (∀ z∈S,2*(f.WF:ℤ)-6*wY+2<B6407Density.density f.k (Az z)) →
      S.card≤q*6000000000000000000

theorem labels_reduction (rest : RemainingLabels) : B6407MixedP64.RemainingLabels := by
  intro u₀ u₁ q hq f lo hi seed ht outside stationary spatial charge notSquare notHigh notWide notZero
    notPencil notEdge notTangent notHeight notShear notMixed S P Az deg van many agree bad gap dense
  by_cases cut : Covered f
  · exact labels_of_covered hq f ht cut S P Az deg van many agree bad
  · exact rest hq f lo hi seed ht outside stationary spatial charge notSquare notHigh notWide notZero
      notPencil notEdge notTangent notHeight notShear notMixed cut S P Az deg van many agree bad gap dense

theorem protocol (labels : RemainingLabels) : ProtocolClaim 6408 78705151 268435456 :=
  B6407MixedP64.protocol (labels_reduction labels)

end ProximityPrize.SubmissionBinaryLower.B6407ZeroP0P64

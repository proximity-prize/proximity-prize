import ProximityPrize.SubmissionBinaryLower.ExteriorJetCap1_6430
import ProximityPrize.SubmissionBinaryLower.BetaDirectPayers6430
import ProximityPrize.SubmissionBinaryLower.NativeJetProtocol6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY Ndom)
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6402MixedDegree
open B6401FactorBound (G_val)
open B6407Table4Common B6407NativePlace B6407ScaledShearPullback B6407SmallGateOrdinary
open B6407GradedShear B6407HomogeneousShear
open B6407MixedTotal (three regular)
open B6407GateOrdinary (count same_counts)
open B6407H16Total (exceptionalCount)
open B6407TerminalResultant (planeMap planeValue)
open B6430ExteriorJetCap1
open BetaKernel.NativeTypes
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]

abbrev coreBudget6430 (q : ℕ) :=
  5000000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q

variable {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
variable {S : Finset K} {P : K→K[X]} {Az : K→Finset I} {z : K}

theorem window_charge6430 (window : ResidualWindow f) :
    exceptionalCount f + 3 * (three f).card ≤ 161894 := by
  let B := Finset.univ.filter (fun i : I => f.k i = 2)
  have eq := Finset.card_filter_add_card_filter_not (s := B) (B6407LabelFibre.exceptional f)
  have e : B.filter (B6407LabelFibre.exceptional f) = B6407LabelAlphabet.exceptions f := by
    unfold B B6407LabelAlphabet.exceptions
    rw [Finset.filter_filter]
  have r : B.filter (fun i => ¬ B6407LabelFibre.exceptional f i) = regular f := by
    unfold B regular
    rw [Finset.filter_filter]
  rw [e,r] at eq
  have he : exceptionalCount f = B.card - (regular f).card := rfl
  have h := window.charge
  change (B6407LabelAlphabet.exceptions f).card + 3 * (three f).card < 161895 at h
  omega

theorem payment_of_zero_middle6430 (hq : q=1 ∨ q=2) (window : ResidualWindow f)
    (geom : Geometry f) (derivativeGate : B6407SmallGateOrdinary.DerivativeGate f)
    (plane : f.WF - 5242874 + 2*(count f.k 0 + count f.k 1) ≤ 456999)
    (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)<60001)
    (hz : z∈S) (d : NativeAt f z (P z) (Az z)) (low : LowRepresentative d)
    (s : KerD45Syzygy d.D) (mid : d.D.gj 1=0) (clean : MiddleStable f z)
    (R T : E) (normal : (d.D.f1.map planeMap).eval (planeValue s)/planeMap (d.D.gj 2) =
        (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den)
    (stable : (denominator (d.D.gj 2)).natDegree=den.natDegree) :
    FamilyPayment u₀ u₁ q S P Az (coreBudget6430 q) := by
  by_cases large : 1000000 < S.card
  · have ev := window_charge6430 window
    have agreement (t : K) (ht : t ∈ S) : B6430StrongFourthGates.A6430 ≤ (Az t).card := by
      obtain ⟨u⟩ := native t ht
      rw [←u.fitSet]
      exact u.D.hAz_card
    obtain ⟨Q,F,qn,qd,exc,seed,wt,van,deficit⟩ :=
      native_jetcap1_certificate_6430 hq f window.lower
        window.weightCap (by have := window.height; omega)
        (by omega) derivativeGate (by omega) (by omega) geom S P Az native agreement gap hz d low s mid clean
        R T normal den red stable large
    have ticket : SliceTicket u₀ u₁ q (S \ F) P Az (4600000000000000000*q) :=
      SliceTicket.lineOrder Q 2363 15686 (449227576*q) 16811000000 174816000 (jetcap1Witness q)
        (by rcases hq with rfl | rfl <;> decide +kernel) qn qd seed wt
        (fun z hz => van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
        (fun z hz => deficit z (Finset.mem_sdiff.mp hz).1)
    refine ⟨F,1,fun _ => S \ F,fun _ => 4600000000000000000*q,fun _ => Finset.sdiff_subset,?_,fun _ => ticket,?_⟩
    · intro v hv
      by_cases he : v ∈ F
      · exact Finset.mem_union_left _ he
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hv,he⟩⟩)
    · rw [Fin.sum_univ_one]
      unfold coreBudget6430 escapeReserve denominatorReserve
      omega
  · refine ⟨S,0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,Finset.subset_union_left,fun i => Fin.elim0 i,?_⟩
    simp only [Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    unfold coreBudget6430 escapeReserve denominatorReserve
    omega

theorem payment_of_flat_beta6430 (hq : q=1 ∨ q=2) (window : ResidualWindow f)
    (derivativeGate : B6407SmallGateOrdinary.DerivativeGate f)
    (plane : f.WF - 5242874 + 2*(count f.k 0 + count f.k 1) ≤ 456999)
    (middle38 : 1000*(f.WF-5242874)+1360*(count f.k 0+count f.k 1) ≤ 301930000+1051*count f.k 3)
    (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)<60001)
    (d : NativeAt f z (P z) (Az z)) (low : LowRepresentative d)
    (s : KerD45Syzygy d.D) (p0 : s.P0 = 0)
    {p Q r : K[X]} (data : NativeFlatBetaData s p Q r) (G : PlaceInputs d.D p Q r)
    (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den)
    (stable : (denominator (d.D.gj 2)).natDegree=den.natDegree) :
    FamilyPayment u₀ u₁ q S P Az (coreBudget6430 q) := by
  have ev := window_charge6430 window
  have cap (i : I) : f.k i ≤ 3 := d.orders ▸ low.orderCap i
  have counts := same_counts d cap
  have width : d.D.W_F + 1 - 5*wY + 2*(d.D.n0+d.D.n1) < 457000 := by
    rw [d.weight,counts.1,counts.2.1]
    norm_num [wY]
    omega
  exact BetaDirect6430.beta_direct_close_6430 hq f window.lower window.weightCap
    (window.height.le.trans (Nat.mul_le_mul_right _ (by decide))) cap plane middle38 ev derivativeGate (by omega)
    (by omega) (by omega) den red S P Az native gap d s p0
    (native_M21_nonzero_of_middle s G.middle width) data G stable

end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly

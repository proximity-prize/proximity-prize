import ProximityPrize.SubmissionBinaryLower.GradedTail6410
import ProximityPrize.SubmissionBinaryLower.NativeDenominatorProtocol6407
import ProximityPrize.SubmissionBinaryLower.LowTangentJets6407
import ProximityPrize.SubmissionBinaryLower.SmallGateKerD6410
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY Ndom)
open B6407TerminalResultant (planeMap planeValue)
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6407Table4Common
open B6407HybridP64 (A BadOn6407)
open B6401FactorBound (G_val)
open B6407GradedShear B6407HomogeneousShear B6407ScaledShearPullback
open B6407LowTangent
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5700
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

/-- The remaining pricing statement after the representative is selected from
seeds with stable native reduced denominator degree. -/
def JetStabilizedPricing : Prop :=
  ∀ {u₀ u₁ : I→K} {q : ℕ}, q=1 ∨ q=2 → ∀ f : Model u₀ u₁ q, B6410GroupedAlphabet.twiceCharge f ≤ 134541 →
    ResidualWindow f → B6407SmallGateOrdinary.Geometry f → B6407SmallGateOrdinary.DerivativeGate f →
    (f.WF - 5242874 + 2*(B6407GateOrdinary.count f.k 0 + B6407GateOrdinary.count f.k 1) < 419440) →
    ∀ (S : Finset K) (P : K→K[X]) (Az : K→Finset I),
      (∀ z∈S,Nonempty (NativeAt f z (P z) (Az z))) →
      (∀ z∈S,G_val f.WF f.k (Az z)<20972) →
      (∀ z∈S,2*(f.WF:ℤ)-6*wY+2<B6407Density.density f.k (Az z)) →
      ∀ z∈S,∀ d : NativeAt f z (P z) (Az z),LowRepresentative d →
        ∀ s : KerD45Syzygy d.D, ∀ R T : FractionRing K[X],
          (d.D.f1.map planeMap).eval (planeValue s) / planeMap (d.D.gj 2) =
            (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4 →
          (d.D.gj 1≠0 → ∃ p qWr r : K[X],qWr≠0 ∧
            p^2=(d.D.gj 2*d.D.gj 0).derivative ∧ qWr^2=(d.D.gj 2*d.D.gj 1).derivative ∧
            r^2=(d.D.gj 1*d.D.gj 0).derivative) →
          ∀ den : K[X][X], IsReduced ((f.F.coeff 1).coeff 4) den →
          (∀ z∈S,∀ d : NativeAt f z (P z) (Az z),
            (denominator (d.D.gj 2)).natDegree=den.natDegree) →
          LowerJetsStable f z → MiddleStable f z →
          FamilyPayment u₀ u₁ q S P Az (5000000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q)

private theorem widen {u₀ u₁ : I→K} {q : ℕ} {S E : Finset K}
    {P : K→K[X]} {Az : K→Finset I} {cap total : ℕ}
    (p : FamilyPayment u₀ u₁ q (S\E) P Az cap)
    (r : E.card+cap≤total) : FamilyPayment u₀ u₁ q S P Az total := by
  classical
  obtain ⟨E',n,parts,cost,sub,cov,price,num⟩ := p
  refine ⟨E∪E',n,parts,cost,fun i => (sub i).trans Finset.sdiff_subset,?_,price,?_⟩
  · intro z hz
    by_cases he : z∈E
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ he)
    · rcases Finset.mem_union.mp (cov (Finset.mem_sdiff.mpr ⟨hz,he⟩)) with h|h
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
      · exact Finset.mem_union_right _ h
  · have h := Finset.card_union_le E E'
    omega

private theorem small_payment {u₀ u₁ : I→K} {q : ℕ} {S : Finset K}
    {P : K→K[X]} {Az : K→Finset I} {cap : ℕ} (h : S.card≤cap) :
    FamilyPayment u₀ u₁ q S P Az cap := by
  exact ⟨S,0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,Finset.subset_union_left,
    fun i => Fin.elim0 i,by simpa only [Finset.univ_eq_empty,Finset.sum_empty,add_zero] using h⟩

def NativeRepresentativePricing6410 : Prop :=
  ∀ {u₀ u₁ : I→K} {q : ℕ}, q=1 ∨ q=2 → ∀ f : Model u₀ u₁ q, B6410GroupedAlphabet.twiceCharge f ≤ 134541 → ResidualWindow f →
    ∀ (S : Finset K) (P : K→K[X]) (Az : K→Finset I),
      (∀ z∈S,Nonempty (NativeAt f z (P z) (Az z))) →
      (∀ z∈S,BadOn6407 u₀ u₁ (Az z)) →
      (∀ z∈S,G_val f.WF f.k (Az z)<20972) →
      (∀ z∈S,2*(f.WF:ℤ)-6*wY+2<B6407Density.density f.k (Az z)) →
      ∀ z∈S,∀ d : NativeAt f z (P z) (Az z),LowRepresentative d →
        FamilyPayment u₀ u₁ q S P Az (5000000000000000000*q-500000000*q)

def RemainingLabels6410 : Prop :=
  ∀ {u₀ u₁ : I→K} {q : ℕ}, q=1 ∨ q=2 → ∀ f : Model u₀ u₁ q, B6410GroupedAlphabet.twiceCharge f ≤ 134541 →
    5242874≤f.WF → f.WF≤5545500 → wYZ q f.F≤1902 → B6402MixedDegree.mixed q f.F<40*q →
    B6407UniformProtocol.Outside f → B6407StationaryQuartic.Stationary f →
    ¬ B6407SpatialStationary.SpatialStationary f → B6407LabelAlphabet.charge f<67271 →
    ∀ (S : Finset K) (P : K → K[X]) (Az : K → Finset I),
      (∀ z∈S,(P z).natDegree≤wY) →
      (∀ z∈S,evalContact (evalZContact f.F z) (P z)=0) →
      (∀ z∈S,A≤(Az z).card) →
      (∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i) →
      (∀ z∈S,BadOn6407 u₀ u₁ (Az z)) →
      (∀ z∈S,G_val f.WF f.k (Az z)<20972) →
      (∀ z∈S,2*(f.WF:ℤ)-6*wY+2<B6407Density.density f.k (Az z)) →
      S.card≤5000000000000000000*q

theorem pricing_of_jet_stabilized_6410 (core : JetStabilizedPricing) :
    NativeRepresentativePricing6410 := by
  classical
  intro u₀ u₁ q hq f small window S P Az native bad gap dense seed hz rep low
  rcases B6410SmallGate.strong_gates_or_payment_6410 hq f window S P Az native gap seed rep low with paid|⟨geometry,derivativeGate,plane6410⟩
  · exact paid
  let D (z : K) (hz : z∈S) := Classical.choice (native z hz)
  have pd (z : K) (hz : z∈S) : (P z).natDegree≤wY := by
    rw [←(D z hz).message]
    exact (D z hz).D.hPdeg
  have agree (z : K) (hz : z∈S) (i : I) (hi : i∈Az z) :
      (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i := by
    rw [←(D z hz).message,←(D z hz).received i]
    apply ((D z hz).fullFits i).mp
    rwa [(D z hz).fitSet]
  obtain ⟨EE,escapeLoss,avoids⟩ := remove_escapes_of_low_gap hq f window.seed window.upper S P Az D geometry.determinant gap pd agree bad
  have WFhi : f.WF≤5545500 := rep.weight ▸ low.degreeHi
  have hht106 : B6402MixedDegree.mixed q f.F < 106 * q := window.height.trans_le (by omega)
  obtain ⟨den,ED,red,denLoss,stays⟩ := stable_denominator_small f WFhi hht106
  obtain ⟨EJ,jetLoss,cleanJet⟩ := stable_lower_jets f hht106.le
  obtain ⟨EM,midLoss,cleanMid⟩ := stable_middle f hht106.le
  let E := EE∪(ED∪(EJ∪EM))
  have loss : E.card≤escapeReserve q+denominatorReserve q := by
    have card := (Finset.card_union_le EE (ED∪(EJ∪EM))).trans
      (Nat.add_le_add_left ((Finset.card_union_le ED (EJ∪EM)).trans
        (Nat.add_le_add_left (Finset.card_union_le EJ EM) ED.card)) EE.card)
    change E.card≤_ at card
    unfold escapeReserve denominatorReserve at *
    omega
  let U := S\E
  have back (z : K) (h : z∈U) : z∈S := (Finset.mem_sdiff.mp h).1
  have room : escapeReserve q+denominatorReserve q≤5000000000000000000*q-500000000*q := by
    unfold escapeReserve denominatorReserve
    omega
  apply widen (E:=E) (cap:=5000000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q)
  · by_cases existsLow : ∃ z∈U,(Az z).card<1483000
    · obtain ⟨z,h,sz⟩ := existsLow
      have zS := back z h
      let r := D z zS
      have rLow := make_low_representative window r sz (gap z zS) (dense z zS)
      have dt : 3*r.D.W_F-8*wY+1<2*(∑ i : I,KerD45Data.detOrd (r.D.k i)) := by
        rw [r.weight,r.orders]
        exact geometry.determinant
      have ft : 2*r.D.W_F-6*wY+2<∑ i∈r.D.Az,2*r.D.k i :=
        fit_load_of_low_gap r.D (r.weight.symm ▸ window.upper)
          (by rw [r.weight,r.orders,r.fitSet]; exact gap z zS)
      obtain ⟨s⟩ := (native_plane_or_escape r.D dt ft).resolve_left
        (avoids z zS (fun he => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ he)))
      have cap (i : I) : f.k i≤3 := r.orders ▸ rLow.orderCap i
      have cs := B6407GateOrdinary.same_counts r cap
      have ft₄ : 7*r.D.W_F+2097152+8<8*(r.D.n2+r.D.n3)+23*wY + min (8*r.D.n3) (r.D.W_F-5242874) := by
        rw [r.weight,cs.2.2.1,cs.2.2.2]
        exact geometry.fourth
      obtain ⟨R,T,normal⟩ := B6407NativePlace.native_fourth_normal_form_of_profile s ft₄
      have affineLoad : r.D.W_F+1-5*wY+2*(r.D.n0+r.D.n1)<433774 := by
        rw [r.weight,cs.1,cs.2.1]
        have pl := geometry.plane
        norm_num [wY]
        omega
      exact core hq f small window geometry derivativeGate plane6410 U P Az (fun z hz => native z (back z hz))
        (fun z hz => gap z (back z hz))
        (fun z hz => dense z (back z hz)) z h r rLow s R T normal
        (fun bn => B6407NativePlace.native_wronskian_square_roots bn affineLoad)
        den red (fun z hz d => stays z
          (fun he => (Finset.mem_sdiff.mp hz).2 (Finset.mem_union_right _ (Finset.mem_union_left _ he))) (P z) (Az z) d)
        (cleanJet z (fun he => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ he)))))
        (cleanMid z (fun he => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ he)))))
    · have all (z : K) (hz : z∈U) : B6407NativeHighFitLabels.threshold≤(Az z).card :=
        Nat.le_of_not_gt (fun lt => existsLow ⟨z,hz,lt⟩)
      have c := B6407NativeHighFitLabels.card_le hq U P Az (fun z hz => pd z (back z hz)) all
        (fun z hz => agree z (back z hz)) (fun z hz => bad z (back z hz))
      apply small_payment
      change U.card≤5000000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q
      unfold escapeReserve denominatorReserve
      omega
  · unfold escapeReserve denominatorReserve at *
    omega

theorem labels_6410_of_jet_stabilized (core : JetStabilizedPricing) :
    RemainingLabels6410 := by
  classical
  have pricing : NativeRepresentativePricing6410 := pricing_of_jet_stabilized_6410 core
  intro u₀ u₁ q hq f small lo hi seed ht outside stationary spatial charge S P Az deg van many agree bad gap dense
  let window : ResidualWindow f :=
    ⟨lo,by omega,hi,seed,ht,outside,stationary,spatial,charge⟩
  obtain ⟨E,ec,supply⟩ := retained_supply hq f lo (by omega) seed (ht.le.trans (by omega)) S P Az deg van many agree
  let clean := S\E
  have back (z : K) (hz : z∈clean) : z∈S := (Finset.mem_sdiff.mp hz).1
  have coverage : S.card≤clean.card+E.card := Finset.card_le_card_sdiff_add_card
  have pay : clean.card≤5000000000000000000*q-500000000*q := by
    by_cases low : ∃ z∈clean,(Az z).card<1483000
    · obtain ⟨z,hz,fit⟩ := low
      obtain ⟨d⟩ := supply z hz
      have zS := back z hz
      have d' := make_low_representative window d fit (gap z zS) (dense z zS)
      exact card_le_of_family_payment hq (pricing hq f small window clean P Az supply
        (fun w hw => bad w (back w hw)) (fun w hw => gap w (back w hw))
        (fun w hw => dense w (back w hw)) z hz d d')
        (fun z hz => deg z (back z hz)) (fun z hz => many z (back z hz))
        (fun z hz => agree z (back z hz)) (fun z hz => bad z (back z hz))
    · have high (z : K) (hz : z∈clean) : B6407NativeHighFitLabels.threshold≤(Az z).card :=
        Nat.le_of_not_gt (fun e => low ⟨z,hz,e⟩)
      have b := B6407NativeHighFitLabels.card_le hq clean P Az
        (fun z hz => deg z (back z hz)) high
        (fun z hz i hi => (agree z (back z hz) i).mp hi) (fun z hz => bad z (back z hz))
      omega
  omega

theorem protocol_of_jet_stabilized (core : JetStabilizedPricing) :
    B6407LabelAlphabet.RemainingLabels := by
  intro u₀ u₁ q hq f lo hi seed ht outside stationary spatial charge S P Az deg van many agree bad gap dense
  rcases B6410GroupedAlphabet.labels_or_small hq f (by omega) S P Az deg van many agree bad with large | small
  · omega
  have h := labels_6410_of_jet_stabilized core hq f small lo hi seed ht outside stationary spatial (by omega) S P Az deg van many agree bad gap dense
  omega

end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly

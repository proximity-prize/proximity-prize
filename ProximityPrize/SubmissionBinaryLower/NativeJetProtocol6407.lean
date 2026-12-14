import ProximityPrize.SubmissionBinaryLower.DegreeOne40
import ProximityPrize.SubmissionBinaryLower.NativeDenominatorProtocol6407
import ProximityPrize.SubmissionBinaryLower.LowTangentJets6407
import ProximityPrize.SubmissionBinaryLower.GatePayments6430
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
  ∀ {u₀ u₁ : I→K} {q : ℕ}, q=1 ∨ q=2 → ∀ f : Model u₀ u₁ q,
    ResidualWindow f → B6407SmallGateOrdinary.Geometry f → B6407SmallGateOrdinary.DerivativeGate f →
    (f.WF - 5242874 + 2*(B6407GateOrdinary.count f.k 0 + B6407GateOrdinary.count f.k 1) ≤ 456999) →
    ∀ (S : Finset K) (P : K→K[X]) (Az : K→Finset I),
      (∀ z∈S,Nonempty (NativeAt f z (P z) (Az z))) →
      (∀ z∈S,G_val f.WF f.k (Az z)<60001) →
      (321000 ≤ f.WF - 5242874 + 4 * B6407GateOrdinary.count f.k 0 + 2 * B6407GateOrdinary.count f.k 1 →
        ∀ z∈S,G_val f.WF f.k (Az z)<55001) →
    (420000 ≤ f.WF - 5242874 + 4 * B6407GateOrdinary.count f.k 0 + 2 * B6407GateOrdinary.count f.k 1 →
        ∀ z∈S,G_val f.WF f.k (Az z)<49001) →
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
          CubicJetsStable f z → MiddleStable f z →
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


theorem dense_after_gates_6430 {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    (gap : G_val f.WF f.k Az < 60001) :
    2*(f.WF:ℤ)-6*wY+2<B6407Density.density f.k Az := by
  have cap (i : I) : f.k i ≤ 3 :=
    BinaryOrderCap.order_le_three (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
  have counts := B6407GateOrdinary.same_counts d cap
  have a3 := B6407GateOrdinary.forced_a3 d cap
  unfold B6407SmallGateOrdinary.DerivativeGate at deriv
  rw [←d.weight,←counts.1,←counts.2.1] at deriv
  rw [←d.fitSet,←d.weight,←d.orders,gap_native] at gap
  rw [←d.fitSet,←d.weight,←d.orders]
  have de : B6407Density.density d.D.k d.D.Az =
      (d.D.a1:ℤ)+2*d.D.a2+4*d.D.a3+d.D.n2+2*d.D.n3 := by
    have one (i : I) : min (d.D.k i) 3 = 1 ↔ d.D.k i = 1 := by omega
    have two (i : I) : min (d.D.k i) 3 = 2 ↔ d.D.k i = 2 := by omega
    have three (i : I) : min (d.D.k i) 3 = 3 ↔ 3 ≤ d.D.k i := by omega
    unfold B6407Density.density BinaryLargeGap.fittedCount B6402OrderProfile.count
      KerD45Data.a1 KerD45Data.a2 KerD45Data.a3 KerD45Data.n2 KerD45Data.n3
    simp only [one,two,three]
  rw [de]
  have ns := d.D.n_sum_eq_N
  have az := d.D.a_sum_eq_card
  have many := d.D.hAz_card
  change 1479542 ≤ d.D.Az.card at many
  change d.D.n0 + d.D.n1 + d.D.n2 + d.D.n3 = 2097152 at ns
  push_cast at gap
  norm_num [wY]
  omega

theorem native_small_payment_6430 (core : JetStabilizedPricing)
    {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2) (f : Model u₀ u₁ q)
    (lower : 5242874 ≤ f.WF) (upper : f.WF < 5872020)
    (seed : wYZ q f.F ≤ 1902) (height : B6402MixedDegree.mixed q f.F < 41*q)
    (charge : B6407LabelAlphabet.charge f < 161895)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)<60001)
    (gap55 : 321000 ≤ f.WF - 5242874 + 4 * B6407GateOrdinary.count f.k 0 + 2 * B6407GateOrdinary.count f.k 1 →
      ∀ z∈S,G_val f.WF f.k (Az z)<55001)
    (gap49 : 420000 ≤ f.WF - 5242874 + 4 * B6407GateOrdinary.count f.k 0 + 2 * B6407GateOrdinary.count f.k 1 →
      ∀ z∈S,G_val f.WF f.k (Az z)<49001) :
    FamilyPayment u₀ u₁ q S P Az (5000000000000000000*q-500000000*q) := by
  classical
  rcases gates_or_payment_6430 hq f lower upper seed height charge S P Az native gap with paid|⟨window,geometry,derivativeGate,plane⟩
  · exact paid
  have dense (z : K) (hz : z∈S) := dense_after_gates_6430 (Classical.choice (native z hz)) derivativeGate (gap z hz)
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
  have WFhi : f.WF≤5600000 := window.weightCap
  have hht106 : B6402MixedDegree.mixed q f.F < 106 * q := window.height.trans_le (by omega)
  obtain ⟨den,ED,red,denLoss,stays⟩ := stable_denominator_small f WFhi hht106
  obtain ⟨EJ,jetLoss,cleanJet⟩ := stable_cubic_jets f hht106.le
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
      have ft₄ : 7*r.D.W_F+2097152+8<8*(r.D.n2+2*r.D.n3)+23*wY := by
        rw [r.weight,cs.2.2.1,cs.2.2.2]
        exact geometry.fourth
      obtain ⟨R,T,normal⟩ := B6407NativePlace.native_fourth_normal_form_of_profile s ft₄
      have affineLoad : r.D.W_F+1-5*wY+2*(r.D.n0+r.D.n1)<457000 := by
        rw [r.weight,cs.1,cs.2.1]
        have pl := geometry.plane
        norm_num [wY]
        omega
      exact core hq f window geometry derivativeGate plane U P Az (fun z hz => native z (back z hz))
        (fun z hz => gap z (back z hz))
        (fun wide z hz => gap55 wide z (back z hz))
        (fun wide z hz => gap49 wide z (back z hz))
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

end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly

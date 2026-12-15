import ProximityPrize.SubmissionBinaryLower.FourthAb47
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionInfinity6434
import ProximityPrize.SubmissionBinaryLower.GroupOfZeroMiddleHybridProfile6407
import ProximityPrize.SubmissionBinaryLower.GroupOfGradedShearDecompose6407
import ProximityPrize.SubmissionBinaryLower.GatePayments6430
import ProximityPrize.SubmissionBinaryLower.GroupOfShallow45
import ProximityPrize.SubmissionBinaryLower.GroupOfLarge0X42Profiles6430
import ProximityPrize.SubmissionBinaryLower.EvenPayer47
import ProximityPrize.SubmissionBinaryLower.GroupOfCrossCompanionPayer6432
import ProximityPrize.SubmissionBinaryLower.GroupOfExteriorGraphCapture6411
import ProximityPrize.SubmissionBinaryLower.CrossObjective6430
import ProximityPrize.SubmissionBinaryLower.GroupOfHomogeneousShearFast6407

-- Source unit NativeJetProtocol6407.lean
section UnitOfNativeJetProtocol6407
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
def Tame47 (D:KerD45Data) : Prop :=
  1000000*((D.W_F:ℤ)-5242874)+2417031*(D.n0:ℤ)+1208394*(D.n1:ℤ)-
    1109437*(D.n3:ℤ)-74473*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+
      23848*(B6407H16Total.nativeExceptional D:ℤ) < 277548000000

def GTame47 {D:KerD45Data} (s:KerD45Syzygy D) : Prop := B6407NativePlace.GInput47 s ∧ Tame47 D

def JetLabel47 : Prop :=
  ∀ {u₀ u₁ : I→K} {q : ℕ}, q=1 ∨ q=2 → ∀ f : Model u₀ u₁ q,
    ResidualWindow f → B6407SmallGateOrdinary.Geometry f → B6407SmallGateOrdinary.DerivativeGate f →
    (f.WF - 5242874 + 2*(B6407GateOrdinary.count f.k 0 + B6407GateOrdinary.count f.k 1) ≤ 468999) →
    ∀ (S : Finset K) (P : K→K[X]) (Az : K→Finset I),
      (∀ z∈S,Nonempty (NativeAt f z (P z) (Az z))) →
      (∀ z∈S,G_val f.WF f.k (Az z)<62001) →
    (432000 ≤ f.WF - 5242874 + 4 * B6407GateOrdinary.count f.k 0 + 2 * B6407GateOrdinary.count f.k 1 →
        ∀ z∈S,G_val f.WF f.k (Az z)<26501) →
      (∀ z∈S,2*(f.WF:ℤ)-6*wY+2< B6407Density.density f.k (Az z)) →
      ∀ z∈S,∀ d : NativeAt f z (P z) (Az z),LowRepresentative d →
        ∀ s : KerD45Syzygy d.D,
          (d.D.gj 1≠0 → ∃ p qWr r : K[X],qWr≠0 ∧
            p^2=(d.D.gj 2*d.D.gj 0).derivative ∧ qWr^2=(d.D.gj 2*d.D.gj 1).derivative ∧
            r^2=(d.D.gj 1*d.D.gj 0).derivative) →
          ∀ den : K[X][X], IsReduced ((f.F.coeff 1).coeff 4) den →
          (∀ z∈S,∀ d : NativeAt f z (P z) (Az z),
            (denominator (d.D.gj 2)).natDegree=den.natDegree) →
          CubicJetsStable f z → MiddleStable f z →
          FamilyPayment u₀ u₁ q S P Az (5640000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q) ∨
            GTame47 s ∨ B6407NativePlace.AbInput47 s

open B6407NativePlace in
def Labels47 {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (P : K→K[X]) (Az : K→Finset I)
    (test : ∀ {D : KerD45Data}, KerD45Syzygy D → Prop) (z : K) : Prop :=
  ∃ d : NativeAt f z (P z) (Az z), ∃ s : KerD45Syzygy d.D, test s

open B6407NativePlace in
def Close47 : Prop :=
  ∀ {u₀ u₁ : I→K} {q : ℕ}, q=1 ∨ q=2 → ∀ f : Model u₀ u₁ q, ResidualWindow f →
    ∀ (S : Finset K) (P : K→K[X]) (Az : K→Finset I),
      (∀ z∈S,Nonempty (NativeAt f z (P z) (Az z))) →
      (∀ z∈S,G_val f.WF f.k (Az z)<62001) →
    ∀ W : Finset K, W ⊆ S → 10000000000000000 ≤ W.card →
    ∀ cap:ℕ, (((∀ z∈W, Labels47 f P Az (@GTame47) z) ∧ cap=3980000000000000000) ∨
      ((∀ z∈W, Labels47 f P Az (@AbInput47) z) ∧ cap=890000000000000000)) →
    FamilyPayment u₀ u₁ q W P Az (cap*q)

def JetStabilizedPricing : Prop := JetLabel47 ∧ Close47

private theorem widen {u₀ u₁ : I→K} {q : ℕ} {S E : Finset K}
    {P : K→K[X]} {Az : K→Finset I} {cap total : ℕ}
    (p : FamilyPayment u₀ u₁ q (S\E) P Az cap)
    (r : E.card+cap≤ total) : FamilyPayment u₀ u₁ q S P Az total := by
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

theorem small_payment47 {u₀ u₁ : I→K} {q : ℕ} {S : Finset K}
    {P : K→K[X]} {Az : K→Finset I} {cap : ℕ} (h : S.card≤ cap) :
    FamilyPayment u₀ u₁ q S P Az cap := by
  exact ⟨S,0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,Finset.subset_union_left,
    fun i => Fin.elim0 i,by simpa only [Finset.univ_eq_empty,Finset.sum_empty,add_zero] using h⟩


theorem combine47 {u₀ u₁ : I→K} {q : ℕ} {S V : Finset K}
    {P : K→K[X]} {Az : K→Finset I} {b c : ℕ}
    (sub : V ⊆ S)
    (a : FamilyPayment u₀ u₁ q V P Az b) (d : FamilyPayment u₀ u₁ q (S \ V) P Az c) :
    FamilyPayment u₀ u₁ q S P Az (b+c) := by
  classical
  obtain ⟨E,m,H,f,u,v,t,x⟩ := a
  obtain ⟨F,n,J,g,U,Vv,T,Xb⟩ := d
  refine ⟨E∪F,m+n,Fin.append H J,Fin.append f g,?_,?_,?_,?_⟩
  · intro i
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · rw [Fin.append_left]
      exact (u k).trans sub
    · rw [Fin.append_right]
      exact (U k).trans Finset.sdiff_subset
  · intro z hz
    by_cases h : z∈V
    · rcases Finset.mem_union.mp (v h) with e|e
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ e)
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp e
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨Fin.castAdd n i,Finset.mem_univ _,by rw [Fin.append_left]; exact hi⟩)
    · rcases Finset.mem_union.mp (Vv (Finset.mem_sdiff.mpr ⟨hz,h⟩)) with e|e
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ e)
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp e
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨Fin.natAdd m i,Finset.mem_univ _,by rw [Fin.append_right]; exact hi⟩)
  · intro i
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · rw [Fin.append_left,Fin.append_left]
      exact t k
    · rw [Fin.append_right,Fin.append_right]
      exact T k
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right]
    have h := Finset.card_union_le E F
    omega

open B6407NativePlace in
theorem mergeJet47 (core : JetStabilizedPricing)
    {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2) (f : Model u₀ u₁ q) (window : ResidualWindow f)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)<62001)
    (W : Finset K) (sub : W ⊆ S)
    (few : (S \ W).card≤ q*640000000000000000)
    (each : ∀ z∈W,
      FamilyPayment u₀ u₁ q S P Az (5640000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q) ∨
      Labels47 f P Az (@GTame47) z ∨ Labels47 f P Az (@AbInput47) z) :
    FamilyPayment u₀ u₁ q S P Az (5640000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q) := by
  classical
  by_contra notpaid
  let V := W.filter (Labels47 f P Az (@GTame47))
  have sw : V ⊆ W := Finset.filter_subset _ _
  have val (J : Finset K) (inc : J ⊆ W) (cap:ℕ)
      (cases : ((∀z∈J, Labels47 f P Az (@GTame47) z) ∧ cap=3980000000000000000) ∨
       ((∀z∈J, Labels47 f P Az (@AbInput47) z) ∧ cap=890000000000000000)) :
      FamilyPayment u₀ u₁ q J P Az (cap*q) := by
    by_cases large : 10000000000000000≤ J.card
    · exact core.2 hq f window S P Az native gap J (inc.trans sub) large cap cases
    apply small_payment47
    rcases cases with ⟨_,rfl⟩|⟨_,rfl⟩ <;> omega
  have b := val V sw 3980000000000000000 (.inl ⟨fun _ hz => (Finset.mem_filter.mp hz).2,rfl⟩)
  have size := Finset.card_sdiff_add_card_eq_card sw
  have av : ∀ z∈W \ V, Labels47 f P Az (@AbInput47) z := by
    intro z hz
    obtain ⟨inc,exc⟩ := Finset.mem_sdiff.mp hz
    exact ((each z inc).resolve_left notpaid).resolve_left
      (fun p => exc (Finset.mem_filter.mpr ⟨inc,p⟩))
  have c := val (W \ V) Finset.sdiff_subset 890000000000000000 (.inr ⟨av,rfl⟩)
  apply notpaid
  apply widen (E := S \ W) (cap:=3980000000000000000*q+890000000000000000*q)
  · rw [Finset.sdiff_sdiff_eq_self sub]
    exact combine47 sw b c
  · unfold escapeReserve denominatorReserve
    omega

open B6407NativePlace in
theorem labelOr47 {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {P : K→K[X]} {Az : K→Finset I} {z : K} (d : NativeAt f z (P z) (Az z))
    (s : KerD45Syzygy d.D) {p : Prop} (hyp : p ∨ GTame47 s ∨ AbInput47 s) :
    p ∨ Labels47 f P Az (@GTame47) z ∨ Labels47 f P Az (@AbInput47) z := by
  rcases hyp with h|h|h
  · exact .inl h
  · exact .inr (.inl ⟨d,s,h⟩)
  · exact .inr (.inr ⟨d,s,h⟩)


theorem dense_after_gates_6430 {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    (gap : G_val f.WF f.k Az < 62001) :
    2*(f.WF:ℤ)-6*wY+2< B6407Density.density f.k Az := by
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
  change 1479141 ≤ d.D.Az.card at many
  change d.D.n0 + d.D.n1 + d.D.n2 + d.D.n3 = 2097152 at ns
  push_cast at gap
  norm_num [wY]
  omega

theorem native_small_payment_6430 (core : JetStabilizedPricing)
    {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2) (f : Model u₀ u₁ q)
    (lower : 5242874 ≤ f.WF) (upper : f.WF < 5872020)
    (seed : wYZ q f.F ≤ 1902) (height : B6402MixedDegree.mixed q f.F ≤ 41 * q)
    (charge : B6407LabelAlphabet.charge f < 179967)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (gap44 : ∀ z∈S,G_val f.WF f.k (Az z)<(if f.WF < 5532875 then 62001 else 64001))
    (gap49 : 432000 ≤ f.WF - 5242874 + 4 * B6407GateOrdinary.count f.k 0 + 2 * B6407GateOrdinary.count f.k 1 →
      ∀ z∈S,G_val f.WF f.k (Az z)<26501) :
    FamilyPayment u₀ u₁ q S P Az (5640000000000000000*q-500000000*q) := by
  classical
  rcases gates_or_payment_6430 hq f lower upper seed height charge S P Az native gap44 with paid|⟨gap,window,geometry,derivativeGate,plane⟩
  · exact paid
  have dense (z : K) (hz : z∈S) := dense_after_gates_6430 (Classical.choice (native z hz)) derivativeGate (gap z hz)
  let D (z : K) (hz : z∈S) := Classical.choice (native z hz)
  have pd (z : K) (hz : z∈S) : (P z).natDegree≤ wY := by
    rw [←(D z hz).message]
    exact (D z hz).D.hPdeg
  have agree (z : K) (hz : z∈S) (i : I) (hi : i∈Az z) :
      (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i := by
    rw [←(D z hz).message,←(D z hz).received i]
    apply ((D z hz).fullFits i).mp
    rwa [(D z hz).fitSet]
  obtain ⟨EE,escapeLoss,avoids⟩ := remove_escapes_of_low_gap hq f window.seed window.upper S P Az D geometry.determinant gap pd agree bad
  have WFhi : f.WF≤5607000 := window.weightCap
  have hht106 : B6402MixedDegree.mixed q f.F < 106 * q := window.height.trans_lt (by omega)
  obtain ⟨den,ED,red,denLoss,stays⟩ := stable_denominator_small f WFhi hht106
  obtain ⟨EJ,jetLoss,cleanJet⟩ := stable_cubic_jets f hht106.le
  obtain ⟨EM,midLoss,cleanMid⟩ := stable_middle f hht106.le
  let E := EE∪(ED∪(EJ∪EM))
  have loss : E.card≤ escapeReserve q+denominatorReserve q := by
    have card := (Finset.card_union_le EE (ED∪(EJ∪EM))).trans
      (Nat.add_le_add_left ((Finset.card_union_le ED (EJ∪EM)).trans
        (Nat.add_le_add_left (Finset.card_union_le EJ EM) ED.card)) EE.card)
    change E.card≤_ at card
    unfold escapeReserve denominatorReserve at *
    omega
  let U := S\E
  have back (z : K) (h : z∈U) : z∈S := (Finset.mem_sdiff.mp h).1
  have room : escapeReserve q+denominatorReserve q≤5640000000000000000*q-500000000*q := by
    unfold escapeReserve denominatorReserve
    omega
  apply widen (E:=E) (cap:=5640000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q)
  · let W := U.filter fun z => (Az z).card < 1483000
    have sw : W ⊆ U := Finset.filter_subset _ _
    apply mergeJet47 core hq f window U P Az (fun z hz => native z (back z hz))
      (fun z hz => gap z (back z hz)) W sw
    · have all (z : K) (hz : z∈ U \ W) : B6407NativeHighFitLabels.threshold≤(Az z).card := by
        obtain ⟨inc,exc⟩ := Finset.mem_sdiff.mp hz
        exact Nat.le_of_not_gt (fun lt => exc (Finset.mem_filter.mpr ⟨inc,lt⟩))
      have c := B6407NativeHighFitLabels.card_le hq (U \ W) P Az
        (fun z hz => pd z (back z (Finset.mem_sdiff.mp hz).1)) all
        (fun z hz => agree z (back z (Finset.mem_sdiff.mp hz).1))
        (fun z hz => bad z (back z (Finset.mem_sdiff.mp hz).1))
      exact c
    · intro z hzW
      obtain ⟨h,sz⟩ := Finset.mem_filter.mp hzW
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
      have affineLoad : r.D.W_F+1-5*wY+2*(r.D.n0+r.D.n1)<469000 := by
        rw [r.weight,cs.1,cs.2.1]
        have pl := geometry.plane
        norm_num [wY]
        omega
      apply labelOr47 r s
      exact core.1 hq f window geometry derivativeGate plane U P Az (fun z hz => native z (back z hz))
        (fun z hz => gap z (back z hz))
        (fun wide z hz => gap49 wide z (back z hz))
        (fun z hz => dense z (back z hz)) z h r rLow s
        (fun bn => B6407NativePlace.native_wronskian_square_roots bn affineLoad)
        den red (fun z hz d => stays z
          (fun he => (Finset.mem_sdiff.mp hz).2 (Finset.mem_union_right _ (Finset.mem_union_left _ he))) (P z) (Az z) d)
        (cleanJet z (fun he => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ he)))))
        (cleanMid z (fun he => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ he)))))
  · unfold escapeReserve denominatorReserve at *
    omega

end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
end UnitOfNativeJetProtocol6407

-- Source unit NativePayerBridge6430.lean
section UnitOfNativePayerBridge6430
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
open BetaKernel.NativeTypes
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]

variable {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
variable {S : Finset K} {P : K→K[X]} {Az : K→Finset I} {z : K}

theorem payment_of_flat_beta6430 (hq : q=1 ∨ q=2) (window : ResidualWindow f)
    (derivativeGate : B6407SmallGateOrdinary.DerivativeGate f)
    (plane : f.WF - 5242874 + 2*(count f.k 0 + count f.k 1) ≤ 467199)
    (middle38 : 1000*(f.WF-5242874)+1360*(count f.k 0+count f.k 1) ≤ 306700000+1051*count f.k 3)
    (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)<62001)
    (d : NativeAt f z (P z) (Az z)) (low : LowRepresentative d)
    (s : KerD45Syzygy d.D) (p0 : s.P0 = 0)
    {p Q r : K[X]} (data : NativeFlatBetaData s p Q r) (G : PlaceInputs d.D p Q r)
    (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den)
    (stable : (denominator (d.D.gj 2)).natDegree=den.natDegree) :
    FamilyPayment u₀ u₁ q S P Az (coreBudget6430 q) := by
  have ev := window_charge6430 window
  have cap (i : I) : f.k i ≤ 3 := d.orders ▸ low.orderCap i
  have counts := same_counts d cap
  have width : d.D.W_F + 1 - 5*wY + 2*(d.D.n0+d.D.n1) < 469000 := by
    rw [d.weight,counts.1,counts.2.1]
    norm_num [wY]
    omega
  exact BetaDirect6430.beta_direct_close_6430 hq f window.lower window.weightCap
    (window.height.trans (Nat.mul_le_mul_right _ (by decide))) cap plane middle38 (by omega) derivativeGate (by omega)
    (by omega) (by omega) den red S P Az native gap d s p0
    (native_M21_nonzero_of_middle s G.middle width) data G stable

end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
end UnitOfNativePayerBridge6430

-- Source unit CrossPayment6430.lean
section UnitOfCrossPayment6430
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
open BetaKernel.NativeTypes
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]


variable {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
variable {S : Finset K} {P : K→K[X]} {Az : K→Finset I} {z : K}

theorem payment_of_cross6430 (hq : q=1 ∨ q=2) (window : ResidualWindow f)
    (gate : DerivativeGate f)
    (plane : f.WF - 5242874 + 2*(count f.k 0 + count f.k 1) ≤ 467199)
    (middle38 : 1000*(f.WF-5242874)+1360*(count f.k 0+count f.k 1) ≤ 306700000+1051*count f.k 3)
    (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)<62001)
    (d : NativeAt f z (P z) (Az z)) (low : LowRepresentative d)
    (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den)
    (stable : (denominator (d.D.gj 2)).natDegree=den.natDegree)
    (clean : B6407LowTangent.CubicJetsStable f z)
    (row : CrossObjective6430 d.D) :
    FamilyPayment u₀ u₁ q S P Az (coreBudget6430 q) := by
  have ev := window_charge6430 window
  have cap (i : I) : f.k i ≤ 3 := d.orders ▸ low.orderCap i
  have counts := same_counts d cap
  have w := (factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
  rw [f.fw] at w
  change den.natDegree + 4 * 1048575 + (1048575 - 1) ≤ f.WF at w
  have upper := window.weightCap
  have threeCount : (three f).card = count f.k 3 := rfl
  unfold DerivativeGate at gate
  unfold CrossObjective6430 at row
  rw [d.weight,counts.1,counts.2.1,counts.2.2.2,stable,← B6407H16Total.exceptional_eq_native d] at row
  rcases row with row | row | row | row | row | row | row | row | row
  · have pass := B6430CrossDirectShear.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      (by omega) (by omega) (by omega) (by omega) (by omega) row
    obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩ :=
      B6430CrossDirectShear.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
    refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
    unfold coreBudget6430 escapeReserve denominatorReserve
    omega
  · have pass := B6432CrossCompanionShear.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      (by omega) (by omega) (by omega) (by omega) (by omega) row
    obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩ :=
      B6432CrossCompanionShear.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
    refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
    unfold coreBudget6430 escapeReserve denominatorReserve
    omega
  · have pass := B6438LowerCrossShear.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      (by omega) (by omega) (by omega) (by omega) (by omega) row
    obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩ :=
      B6438LowerCrossShear.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
    refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
    unfold coreBudget6430 escapeReserve denominatorReserve
    omega
  · have pass := B6440Quotient.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      (by omega) (by omega) (by omega) (by omega) (by omega) row
    obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩ :=
      B6440Quotient.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
    refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
    unfold coreBudget6430 escapeReserve denominatorReserve
    omega
  · have pass := B6439Fourth3.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      (by omega) (by omega) (by omega) (by omega) (by omega) row
    obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩ :=
      B6439Fourth3.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
    refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
    unfold coreBudget6430 escapeReserve denominatorReserve
    omega
  · have pass := B6439Fourth4.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      (by omega) (by omega) (by omega) (by omega) (by omega) row
    obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩ :=
      B6439Fourth4.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
    refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
    unfold coreBudget6430 escapeReserve denominatorReserve
    omega
  · have pass := B6440Product.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      (by omega) (by omega) (by omega) (by omega) (by omega) row
    obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩ :=
      B6440Product.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
    refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
    unfold coreBudget6430 escapeReserve denominatorReserve
    omega
  · have pass := B6443XX.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      (by omega) (by omega) (by omega) (by omega) (by omega) row
    obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩ :=
      B6443XX.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
    refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
    unfold coreBudget6430 escapeReserve denominatorReserve
    omega

  · have pass := B6447Even.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      (by omega) (by omega) (by omega) (by omega) (by omega) row
    obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩ :=
      B6447Even.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
    refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
    unfold coreBudget6430 escapeReserve denominatorReserve
    omega

end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
end UnitOfCrossPayment6430

-- Source unit SquarePayment6430.lean
section UnitOfSquarePayment6430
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
open BetaKernel.NativeTypes
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

open BetaDirect6430.UnifiedPayer42

private theorem square_pass (q : ℕ) (hq : q = 1 ∨ q = 2)
    {t n₀ n₁ n₃ E f tau : ℤ}
    (ht0 : 0 ≤ t) (hthi : t ≤ 364126)
    (hn0 : 0 ≤ n₀) (hn1 : 0 ≤ n₁) (hn3 : 0 ≤ n₃) (hE : 0 ≤ E) (htau0 : 0 ≤ tau)
    (h01 : t + 2*(n₀ + n₁) ≤ 467199) (hEn3 : E + 3*n₃ ≤ 179966) (mid : 1000*t+1360*(n₀+n₁)≤306700000+1051*n₃) (htau_le : tau ≤ t)
    (hf : 0≤ f) (hineq : 261244000000 < 1000000*t+1915500*n₀+956700*n₁-964400*n₃-175100*tau) :
    AffinePass q t n₀ n₁ n₃ E f tau := by
  by_contra hfail
  rw [affine_failure q hq] at hfail
  rcases hfail with hS | hC | h0 | h1 | h2
  · unfold affineWeight at hS; linarith
  · unfold affineWeight at hC; linarith
  · have hc := conservative_of_encodedCorner q hq 0 hn0 hn1 hn3 hE htau0 hf h0
    linarith only [hc, hineq, hn0, hn1, hn3, hE, hEn3, htau0, hf]
  · have hc := conservative_of_encodedCorner q hq 1 hn0 hn1 hn3 hE htau0 hf h1
    linarith only [hc, hineq, hn0, hn1, hn3, hE, hEn3, htau0, hf]
  · have hc := conservative_of_encodedCorner q hq 2 hn0 hn1 hn3 hE htau0 hf h2
    linarith only [hc, hineq, hn0, hn1, hn3, hE, hEn3, htau0, hf]



variable {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
variable {S : Finset K} {P : K→K[X]} {Az : K→Finset I} {z : K}

theorem payment_of_square_beta6430 (hq : q=1 ∨ q=2) (window : ResidualWindow f)
    (plane : f.WF - 5242874 + 2*(count f.k 0 + count f.k 1) ≤ 467199)
    (mid : 1000*(f.WF-5242874)+1360*(count f.k 0+count f.k 1) ≤ 306700000+1051*count f.k 3)
    (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)<62001)
    (d : NativeAt f z (P z) (Az z)) (low : LowRepresentative d)
    (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den)
    (stable : (denominator (d.D.gj 2)).natDegree=den.natDegree)
    (row : Square6430.BetaObjective d.D) :
    FamilyPayment u₀ u₁ q S P Az (coreBudget6430 q) := by
  have ev := window_charge6430 window
  have cap (i : I) : f.k i ≤ 3 := d.orders ▸ low.orderCap i
  have counts := same_counts d cap
  have w := (factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
  rw [f.fw] at w
  change den.natDegree + 4 * 1048575 + (1048575 - 1) ≤ f.WF at w
  have upper := window.weightCap
  unfold Square6430.BetaObjective at row
  rw [d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at row
  have height := window.height
  have ht := window.lower
  have eq : (three f).card = count f.k 3 := rfl
  have hpass : AffinePassFor f den.natDegree false :=
    square_pass q hq (by omega) (by omega) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      (by omega) (by omega) (by omega) (by omega) (Int.natCast_nonneg _) row
  exact payment_6430_of_surplus hq f window.lower window.weightCap height den red cap (by omega) (by omega)
    S P Az native gap (surplus_of_affine hq f window.lower height cap den red hpass)

end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
end UnitOfSquarePayment6430

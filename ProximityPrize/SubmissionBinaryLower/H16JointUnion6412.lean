import ProximityPrize.SubmissionBinaryLower.H16JointFamily6412
import ProximityPrize.SubmissionBinaryLower.H16JointScalarTransfer6412
import ProximityPrize.SubmissionBinaryLower.NativeLabelPayments6407
import ProximityPrize.SubmissionBinaryLower.H16JointFailure6412
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6412JointH16Union
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6407HybridP64 (A BadOn6407)
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6402MixedDegree B6407MixedTotal
open B6401FactorBound (G_val cLiftZ)
open B6407NativeLabelAssembly B6407HardScalarResidual
open B6412JointH16Total
open scoped Classical
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500

theorem labels_or_failed {u₀ u₁ : I → K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (lo : 5242874≤f.WF) (hi : f.WF≤5540540)
    (seed : wYZ q f.F≤1902) (ht : mixed q f.F≤106*q)
    (kcap : ∀ i, f.k i≤3) (n3 : (three f).card≤15940)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (van : ∀ z∈S, evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S, A≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S, BadOn6407 u₀ u₁ (Az z))
    (high : (S.filter (fun z => 27000≤G_val f.WF f.k (Az z))).card≤199999000000000000*q) :
    S.card≤5499900000000000000*q ∨ Failed f := by
  classical
  let U := S.filter (fun z => G_val f.WF f.k (Az z)<27000)
  let V := S.filter (fun z => 27000≤G_val f.WF f.k (Az z))
  have sub : U⊆S := Finset.filter_subset _ _
  obtain ⟨E,ec,native⟩ := retained_supply hq f lo (by omega) seed ht U P Az
    (fun z h => deg z (sub h)) (fun z h => van z (sub h))
    (fun z h => many z (sub h)) (fun z h => agree z (sub h))
  have subU : U\E⊆U := Finset.sdiff_subset
  have subS : U\E⊆S := fun _ h => sub (subU h)
  have gap z (hz : z∈U\E) : G_val f.WF f.k (Az z)<27000 := (Finset.mem_filter.mp (subU hz)).2
  rcases joint_family_or_failed hq f ht kcap hi n3 (U\E) P Az native gap with paid|failed
  · left
    have c := card_le_of_family_payment hq paid (fun z h => deg z (subS h))
      (fun z h => many z (subS h)) (fun z h => agree z (subS h)) (fun z h => bad z (subS h))
    have cu := Finset.card_le_card_sdiff_add_card (s:=U) (t:=E)
    have hv : V.card≤199999000000000000*q := high
    have cover : S⊆U∪V := by
      intro z hz
      by_cases g : G_val f.WF f.k (Az z)<27000
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz,g⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz,by omega⟩)
    have cs := (Finset.card_le_card cover).trans (Finset.card_union_le U V)
    omega
  · exact Or.inr failed

theorem scalar_or_failed {u : I→K} {F₀ : ContactPoly K}
    (f : Model u (fun _=>0) 1) (lift : f.F=cLiftZ F₀)
    (lo : 5242874≤f.WF) (hi : f.WF≤5540540) (seed : wYZ 1 f.F≤1902) (ht : mixed 1 f.F≤106*1)
    (kcap : ∀ i, f.k i≤3) (n3 : (three f).card≤15940)
    (S : Finset (K[X])) (deg : ∀ P∈S,P.natDegree≤wY)
    (onF : ∀ P∈S,evalContact F₀ P=0) (many : ∀ P∈S,A≤(fits u P).card)
    (high : (S.filter (fun P => 27000≤G_val f.WF f.k (fits u P))).card≤200000000000) :
    S.card≤6000000000000 ∨ Failed f := by
  classical
  by_cases failed : Failed f
  · exact Or.inr failed
  left
  let U := S.filter (fun P => G_val f.WF f.k (fits u P)<27000)
  let V := S.filter (fun P => 27000≤G_val f.WF f.k (fits u P))
  have sub : U⊆S := Finset.filter_subset _ _
  have bound := B6412JointBandScalar.scalar_of_native_payment f lift lo (by omega) seed ht U
    (fun p h => deg p (sub h)) (fun p h => onF p (sub h)) (fun p h => many p (sub h))
  have cu : U.card≤5053997040271 := by
    apply bound
    intro L P inside native
    rcases joint_family_or_failed (Or.inl rfl) f ht kcap hi n3 L P (fun z => fits u (P z)) native
      (fun z h => (Finset.mem_filter.mp (inside z h)).2) with paid|no
    · exact paid
    · exact (failed no).elim
  have cv : V.card≤200000000000 := high
  have cover : S⊆U∪V := by
    intro z hz
    by_cases g : G_val f.WF f.k (fits u z)<27000
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz,g⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz,by omega⟩)
  have cs := (Finset.card_le_card cover).trans (Finset.card_union_le U V)
  omega
#print axioms labels_or_failed
#print axioms scalar_or_failed
end ProximityPrize.SubmissionBinaryLower.B6412JointH16Union

import ProximityPrize.SubmissionLower.Band78A2_RootIntro

namespace Band78A2

set_option autoImplicit true
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace C18
noncomputable section

open Finset Polynomial
open _root_.Lower6960 _root_.Research6969 Research6966
open Koala6978.Band78A2.WideData (contentLimit)
open Koala6978.Band78A2.Wide (SurfacePass)
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)
open K1 (I K p)
open K1_14 (L Shape Jet Seeds FX jetAt seedHasse atX graphEval)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL)
open K1_14_2 (Ambient toJet)
open K1_14_3 (Surface Parent)
open Far6969RescueGeometry (Model Family word OnSurface)
open P1_7_4 (massQ massQ_mono)
open Research6970.Height2313.Lower6960.Prefix6969Rates (curveMarks mem_curveMarks)
open scoped Classical BigOperators
open Koala6978.Band78A2.WideShrink
open C10
open C15

def RootCert (prof : Profile) (rc : Fin 4 → ℕ) (newLoss : ℕ) : Prop :=
  ∀ {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt}
    (iC : InitialC R) (P : CutPartsE iC.ini),
    M.overhead.toNat ≤ Band.near.last →
    P.books.lossMarks.card + chargeE rc iC.ini.final ≤ newLoss

theorem RootCert.ofSingle {prof : Profile} {rc : Fin 4 → ℕ} {newLoss : ℕ}
    (t : Tier) (i1 : Fin 25) (is : List (Fin 25))
    (tv : TierValidE prof t i1 is) (cell : RootPointwise prof t rc i1 newLoss) :
    RootCert prof rc newLoss :=
  fun iC P hi => loss_count_root iC P t rc tv hi cell

theorem main_prefix_cert {prof : Profile} {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows prof F Crt)
    (hi : M.overhead.toNat ≤ Band.near.last) (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {rc : Fin 4 → ℕ} {newLoss newPrefix : ℕ} (cell : RootCert prof rc newLoss)
    (fee : totalFee prof newLoss ≤ newPrefix) :
    ∃ (ini : Initial R) (C : CutBooks ini) (S : Finset Surface),
      C.paid.card + chargeE rc ini.final ≤ newPrefix ∧
      (∀ k, massQ ini.final k ≤ prof.history 24 k) ∧
      (∀ q ∈ S, Parent q ∧ SurfacePass Crt (word M) q) ∧
      (∀ q ∈ S, ∃ J ∈ ini.final, q.asIdeal = J.comap K1_14_2.toJet) ∧
      ∀ γ ∈ R.marks, γ ∈ C.paid ∨ ∃ q ∈ S, OnSurface F q γ := by
  obtain ⟨iC⟩ := initial_split R
  let ini := iC.ini
  obtain ⟨P⟩ := cutPartsE ini noPole residues
  let C := P.books
  obtain ⟨S, geom, origin, surface⟩ := ini.terminal_surfaces_with_origins
  have hpaid : C.paid.card + chargeE rc ini.final ≤ newPrefix := by
    have combined := card_union_le
      ((C.lossMarks ∪ C.pointMarks) ∪ (ini.seedMarks ∪ ini.ordinateMarks))
      (R.fixedMarks ∪ ini.contentMarks)
    have left := card_union_le (C.lossMarks ∪ C.pointMarks) (ini.seedMarks ∪ ini.ordinateMarks)
    have cuts := card_union_le C.lossMarks C.pointMarks
    have low := card_union_le ini.seedMarks ini.ordinateMarks
    have fixed := card_union_le R.fixedMarks ini.contentMarks
    have loss := cell iC P hi
    have points := card_round C.point_bill
    have seeds : ini.seedMarks.card ≤ prof.initialSeedLimit := ini.seed_count
    have ordinates : ini.ordinateMarks.card ≤ prof.initialCap 0 := ini.ordinary_count
    have content : ini.contentMarks.card ≤ contentLimit := ini.content_count
    have fixedCard := R.fixed_count hi
    unfold totalFee at fee
    unfold CutBooks.paid at *
    linarith only [combined, left, cuts, low, fixed, loss, points, seeds, ordinates, content, fixedCard, fee]
  refine ⟨ini, C, S, hpaid, ?_, geom, origin, ?_⟩
  · intro k
    exact (massQ_mono (filter_subset _ _) k).trans (ini.cap_kept (by decide) k)
  · intro γ hγ
    rcases ini.covers γ hγ with fixed | content | seed | ord | rank | ⟨J, mem, on⟩
    · exact Or.inl (mem_union_right _ (mem_union_left _ fixed))
    · exact Or.inl (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hγ, content⟩)))
    · exact Or.inl (mem_union_left _ (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hγ, seed⟩))))
    · exact Or.inl (mem_union_left _ (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hγ, ord⟩))))
    · exact Or.inl (mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_union_left _ (mem_filter.mpr ⟨hγ, rank⟩)))))
    · rcases ini.retained_or_lost mem with final | ⟨i, hi', lost⟩
      · exact Or.inr (surface γ hγ ⟨J, final, on⟩)
      · rcases C.covers i hi' γ hγ ⟨J, lost, on⟩ with point | ⟨Q, hQ, hmark⟩
        · have mark : γ ∈ C.pointMarks := mem_biUnion.mpr ⟨i, mem_range.mpr hi', point⟩
          exact Or.inl (mem_union_left _ (mem_union_left _ (mem_union_right _ mark)))
        · have mark : γ ∈ (range 25).biUnion (fun i => curveMarks R.family (C.cover i)) :=
            mem_biUnion.mpr ⟨i, mem_range.mpr hi', mem_curveMarks (F := R.family) hγ hQ hmark⟩
          exact Or.inl (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ mark))))

end
end C18
end Band78A2

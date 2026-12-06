import ProximityPrize.SubmissionLower.Band73_NormalMerge
import ProximityPrize.SubmissionLower.Band73_ClassIntro

set_option autoImplicit true
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

/-! `Band73_Packet` — `NormalMerge.packet_of_profile_and_piece` with the class-split prefix (research/c14/tail/gen_tail.py). -/

namespace Koala6972.Band2283.Packet
noncomputable section
open Finset Polynomial
open _root_.Lower6960 _root_.Research6969 Research6966
open Koala6972.Band2283.WideShrink (Profile Rows)
open Koala6972.Band2283.NormalMerge (NormalPiece)
open K1 (I K p)
open K1_14 (L Shape Jet jetAt)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL)
open K1_14_2 (Ambient toJet)
open K1_14_2_2 (RowCaps Active mass sum_union_le sectionDegree)
open K1_14_3 (Surface Parent)
open Far6969RescueGeometry (Model Family word OnSurface)
open scoped Classical BigOperators

theorem packet_split {prof : Profile} {u del} {M : Model u del} {Γ : Finset K}
    {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (R : Rows prof F Crt) (hi : M.overhead.toNat ≤ 2371)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {newLoss newPrefix : ℕ} (cell : C10.ClassPointwise prof newLoss)
    (fee : C10.totalFee prof newLoss ≤ newPrefix)
    {feeP eP vP : ℕ}
    (P : NormalPiece F Crt
      (Γ.filter (fun γ => ∃ k : Fin 5,
        jetAt (R.slot k).out.exception (M.label γ) (F.scalar γ) = 0)) feeP eP vP) :
    Nonempty (Koala6972.Band2283.Packet391k.Packet F Crt
      (newPrefix + feeP + prof.retainedCredit 0 * eP +
        (prof.retainedCredit 1 + prof.retainedCredit 2) * vP)
      (prof.retainedCredit 0) (prof.retainedCredit 1 + prof.retainedCredit 2)
      (prof.degCap + eP) (prof.widCap + vP)) := by
  obtain ⟨J, C, A, count, ms, mg, mo, covered⟩ := C10.main_prefix_split R (hi.trans (by decide)) noPole residues cell fee
  let allSurf := A ∪ P.surfaces
  let allSrc := J.final ∪ P.src
  have hgeo : ∀ q ∈ allSurf, Parent q := fun q hq =>
    (mem_union.mp hq).elim (fun h => (mg q h).1) (P.geo q)
  have hterm : ∀ q ∈ allSurf, Koala6972.Band2283.Wide.SurfacePass Crt (word M) q := fun q hq =>
    (mem_union.mp hq).elim (fun h => (mg q h).2) (P.terminal q)
  have hact : ∀ I ∈ allSrc, Active I := fun I hI =>
    (mem_union.mp hI).elim (fun h => (J.kept_geom (mem_filter.mp h).1).1) (P.active I)
  have horg : ∀ q ∈ allSurf, ∃ I ∈ allSrc, q.asIdeal = I.comap toJet := fun q hq =>
    (mem_union.mp hq).elim
      (fun h => let ⟨I, hI, ho⟩ := mo q h; ⟨I, mem_union_left _ hI, ho⟩)
      (fun h => let ⟨I, hI, ho⟩ := P.origin q h; ⟨I, mem_union_right _ hI, ho⟩)
  obtain ⟨f, project⟩ := JointProjection.exists_product allSurf hgeo
  have measures := JointProjection.measures project allSrc hact horg
  have mdMain : mass J.final 0 ≤ prof.degCap := by
    have hq : (mass J.final 0 : ℚ) < ((prof.degCap + 1 : ℕ) : ℚ) := by
      have := (ms 0).trans_lt R.valid.deg_bound; push_cast; exact this
    have hn : mass J.final 0 < prof.degCap + 1 := by exact_mod_cast hq
    omega
  have mvMain : mass J.final 1 ≤ prof.widCap := by
    have hq : (mass J.final 1 : ℚ) < ((prof.widCap + 1 : ℕ) : ℚ) := by
      have := (ms 1).trans_lt R.valid.wid_bound; push_cast; exact this
    have hn : mass J.final 1 < prof.widCap + 1 := by exact_mod_cast hq
    omega
  have hm0_union : mass allSrc 0 ≤ mass J.final 0 + mass P.src 0 :=
    sum_union_le (fun I => sectionDegree I 0) J.final P.src
  have hm1_union : mass allSrc 1 ≤ mass J.final 1 + mass P.src 1 :=
    sum_union_le (fun I => sectionDegree I 1) J.final P.src
  have hmixMain : mass J.final 1 ≤ mass J.final 2 :=
    _root_.Research6969.MixedSectionCredit.mass_le _
      (fun I hI => (J.kept_geom (mem_filter.mp hI).1).1)
  have hretMain : prof.retainedCredit 0 * mass J.final 0 +
      (prof.retainedCredit 1 + prof.retainedCredit 2) * mass J.final 1 ≤
        prof.retainedCharge J.final := by
    unfold Profile.retainedCharge
    simp only [Fin.sum_univ_four]
    have h2 := Nat.mul_le_mul_left (prof.retainedCredit 2) hmixMain
    have hadd : (prof.retainedCredit 1 + prof.retainedCredit 2) * mass J.final 1 =
        prof.retainedCredit 1 * mass J.final 1 + prof.retainedCredit 2 * mass J.final 1 :=
      Nat.add_mul ..
    omega
  have hdeg_f : f.natDegree ≤ mass J.final 0 + mass P.src 0 := measures.1.trans hm0_union
  have hwid_f : K1_14_4.seedDegree f ≤ mass J.final 1 + mass P.src 1 := measures.2.trans hm1_union
  have hord_le : prof.retainedCredit 0 * f.natDegree ≤
      prof.retainedCredit 0 * mass J.final 0 + prof.retainedCredit 0 * eP := by
    have h1 := Nat.mul_le_mul_left (prof.retainedCredit 0) (hdeg_f.trans (Nat.add_le_add_left P.mass0 _))
    rw [Nat.mul_add] at h1; exact h1
  have hseed_le : (prof.retainedCredit 1 + prof.retainedCredit 2) * K1_14_4.seedDegree f ≤
      (prof.retainedCredit 1 + prof.retainedCredit 2) * mass J.final 1 +
      (prof.retainedCredit 1 + prof.retainedCredit 2) * vP := by
    have h1 := Nat.mul_le_mul_left (prof.retainedCredit 1 + prof.retainedCredit 2)
      (hwid_f.trans (Nat.add_le_add_left P.mass1 _))
    rw [Nat.mul_add] at h1; exact h1
  have hpaid_union := card_union_le C.paid P.paid
  have hPpaid := P.paid_le
  have hPm0 := P.mass0
  have hPm1 := P.mass1
  refine ⟨⟨C.paid ∪ P.paid, allSurf, f, project, hgeo, hterm,
    hdeg_f.trans (Nat.add_le_add mdMain hPm0),
    hwid_f.trans (Nat.add_le_add mvMain hPm1),
    by omega,
    ?_⟩⟩
  intro γ mem
  by_cases hall : ∀ k : Fin 5, jetAt (R.slot k).out.exception (M.label γ) (F.scalar γ) ≠ 0
  · rcases covered γ (mem_filter.mpr ⟨mem, hall⟩) with paid | ⟨q, hq, hon⟩
    · exact Or.inl (mem_union_left _ paid)
    · exact Or.inr ⟨q, mem_union_left _ hq, hon⟩
  · push Not at hall
    rcases P.cover γ (mem_filter.mpr ⟨mem, hall⟩) with paid | ⟨q, hq, hon⟩
    · exact Or.inl (mem_union_right _ paid)
    · exact Or.inr ⟨q, mem_union_right _ hq, hon⟩


end
end Koala6972.Band2283.Packet

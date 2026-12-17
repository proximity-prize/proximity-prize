import ProximityPrize.SubmissionLower.Pay135c
import ProximityPrize.SubmissionLower.Band78A1_RescueSpecs
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala6978.Band78A1.RescueSpecs
noncomputable section

open Finset Polynomial
open K1 (I K p)
open K1_14 (L Shape Jet jetAt)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL poleProduct)
open K1_14_2 (Ambient toJet)
open K1_14_2_2 (Active mass)
open K1_14_3 (Surface Parent)
open _root_.Lower6960 _root_.Research6969 Research6966
open Far6969RescueGeometry (Model Family word OnSurface)
open Koala6978.Band78.PacketS2 (Packet reprice)
open Koala6978.Band78.RescueCore (NormalPiece)
open Koala6978.Band78.NormalMergeS2 (merge_packet_s2)
open Koala6978.Band78.CaseI2Core (BookS2 fitsBookS2 fitsAnyBookS2)
open Koala6978.Band78A1.WideData (terminalShape)
open Koala6978.Band78A1.WideShrink (Profile Rows)
open _root_.Band78A1
open scoped Classical


open Layer89.Bonus135
open Koala6978.Band78A1.WideShrink (Initial)
open Koala6978.ShaveS2Core (axisLength AxisQuotient)
open K1_14_2 (SeedField)

theorem final_axis135 {prof : Profile} {u' del} {M : Model u' del} {Γ : Finset K}
    {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    {R : Rows prof F Crt} (ini : Initial R)
    {G:Jet} (wit : Witness Crt (word M) G)
    (ax:Fin 2) :
    (∀ J ∈ ini.final.filter (fun I=>toJet G∉I), Module.Finite SeedField (AxisQuotient ax J)) ∧
    ∑ J ∈ ini.final.filter (fun I=>toJet G∉I), axisLength ax J ≤ 2150 :=by
  let a:=R.axis ax
  refine ⟨fun J h=>(ini.final_axis_bound ax).1 J (mem_filter.mp h).1,?_⟩
  have ex (I) (h:I∈ini.final):=
    ((mem_filter.mp (mem_filter.mp h).1).2 24 (by decide) (by decide)).2.1 rfl ax
  refine bound135 (P:=a.full.free (.inr ax)) wit R.lo89 R.hi89
    (fun I h=>(mem_filter.mp h).2) ?_ (a.full.free_ne (.inr ax)) ?_ ?_ ?_
    (fun I h=>(ex I (mem_filter.mp h).1).1)
  · exact Layer89.makeStage (fun I h=>⟨(ini.kept_geom (mem_filter.mp (mem_filter.mp h).1).1).1,
          (ini.kept_geom (mem_filter.mp (mem_filter.mp h).1).1).2.1⟩)
        (by decide : (1565:ℕ) ≤ 7121) (a.full.free_ne (.inr ax))
        (a.full.free_caps (.inr ax)) (by decide : (4574:ℕ) < K1.p) (R.fixedAux ax)
        (fun I h=>(ini.kept_geom (mem_filter.mp (mem_filter.mp h).1).1).2.2.2.2 ax)
        (fun I h=>(ex I (mem_filter.mp h).1).2.2.2.2.1)
  · intro I h r rp rs Q mq
    exact (ex I (mem_filter.mp h).1).2.2.2.2.2 r rp rs Q
      (K1_14_1.evaluated_mono Crt (word M) (s:=Layer89.Bonus135.u.shape)
        (s':=Layer89.axisBank.shape) rfl rfl rfl (by decide) le_rfl mq)
  · apply a.free_ax.trans
    change (if ax = ax then 19634 else 316276) ≤ 19634
    simp
  · exact ((K1_14_2_2_2_1.rowCaps_iff ..).mp (a.full.free_caps (.inr ax))).2.1
theorem bonus_packet135 {prof : Profile} {u del} {M : Model u del} {Γ : Finset K}
    {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (R : Rows prof F Crt) (lo : 2401 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2703)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {rc : Fin 4 → ℕ} {newLoss newPrefix : ℕ} (cell : Early80.Cert prof rc newLoss)
    (fee : C10.totalFee prof newLoss ≤ newPrefix)
    {G:Jet} (wit : Witness Crt (word M) G)
    {feeP eP vP : ℕ}
    (P : NormalPiece F Crt terminalShape
      (Γ.filter (fun γ => jetAt G (M.label γ) (F.scalar γ) = 0 ∨ ∃ k : Fin 5,
        jetAt (R.slot k).out.exception (M.label γ) (F.scalar γ) = 0)) feeP eP vP) :
    Nonempty (Packet F Crt terminalShape
      (newPrefix + feeP + rc 0 * eP + (rc 1 + rc 2) * vP)
      (rc 0) (rc 1 + rc 2) (prof.degCap + eP) (4300 + vP) (4300 / 2 + vP)) := by
  obtain ⟨ini, C, S, hbill, hmass, hgt, horg, hcov⟩ :=
    Early80.main R lo (hi.trans (by decide)) noPole residues cell fee
  have hact : ∀ J ∈ ini.final, Active J := fun J hJ => (ini.kept_geom (mem_filter.mp hJ).1).1
  have hmix : mass ini.final 1 ≤ mass ini.final 2 :=
    _root_.Research6969.MixedSectionCredit.mass_le _ hact
  have hret : rc 0 * mass ini.final 0 + (rc 1 + rc 2) * mass ini.final 1 ≤ C18.chargeE rc ini.final := by
    unfold C18.chargeE
    simp only [Fin.sum_univ_four]
    have h2 := Nat.mul_le_mul_left (rc 2) hmix
    have hadd : (rc 1 + rc 2) * mass ini.final 1 = rc 1 * mass ini.final 1 + rc 2 * mass ini.final 1 := Nat.add_mul ..
    omega
  have hm0 : mass ini.final 0 ≤ prof.degCap := by
    have hq : (mass ini.final 0 : ℚ) < ((prof.degCap + 1 : ℕ) : ℚ) := by
      have := (hmass 0).trans_lt R.valid.deg_bound; push_cast; exact this
    have hn : mass ini.final 0 < prof.degCap + 1 := by exact_mod_cast hq
    omega

  let S' := S.filter fun q=>G∉q.asIdeal
  let T := ini.final.filter fun I=>toJet G∉I
  have sub : T⊆ini.final:=filter_subset _ _
  refine merge_packet_s2 F Crt C S' T ?_ (fun _ h=>hact _ (sub h))
    ((K1_14_2_2.mass_mono sub 0).trans hm0) (final_axis135 ini wit)
    (fun q hq=>(hgt q (mem_filter.mp hq).1).1)
    (fun q hq=>(hgt q (mem_filter.mp hq).1).2) ?_ ?_ P
  · have l:=Nat.mul_le_mul_left (rc 0) (K1_14_2_2.mass_mono sub 0)
    have r:=Nat.mul_le_mul_left (rc 1+rc 2) (K1_14_2_2.mass_mono sub 1)
    omega
  · intro q hq
    obtain ⟨J,hJ,eq⟩:=horg q (mem_filter.mp hq).1
    refine ⟨J,mem_filter.mpr ⟨hJ,?_⟩,eq⟩
    intro g; apply (mem_filter.mp hq).2
    rw [eq]; exact g
  · intro z hz hnotT
    have hrm:z∈R.marks:=by
      rw [Rows.marks,mem_filter]
      refine ⟨hz,fun k hk=>hnotT (mem_filter.mpr ⟨hz,Or.inr ⟨k,hk⟩⟩)⟩
    rcases hcov z hrm with p|⟨q,hq,on⟩
    · exact Or.inl p
    · exact Or.inr ⟨q,mem_filter.mpr ⟨hq,fun hg=>hnotT (mem_filter.mpr ⟨hz,Or.inl (on G hg)⟩)⟩,on⟩

end
end Koala6978.Band78A1.RescueSpecs

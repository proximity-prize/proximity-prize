import ProximityPrize.SubmissionLower.Band2316_RescueTables
import ProximityPrize.SubmissionLower.Band2316_WideProfilesA
import ProximityPrize.SubmissionLower.Band2316_WideProfilesB

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 2000000

namespace Koala6972.Band2316.ProfBridge

open Koala6972.Band2316.WideShrink (Profile Rows)
open Koala6972.Band2316.WideProfiles
open Koala6972.Band2316.RescueTables (ProfId profParams)
open Koala6972.Band2316.RescueSpecs (fitsAnyBook count_of_fitsAnyBook)

noncomputable def profOf : ProfId → Profile
  | .p0_raw => WideProfiles.p0_raw
  | .p1_killH0 => WideProfiles.p1_killH0
  | .p2_killH1 => WideProfiles.p2_killH1
  | .p_kH0_t1 => WideProfiles.p_kH0_t1
  | .p_h0H => WideProfiles.p_h0H
  | .p_h1H => WideProfiles.p_h1H
  | .p_h4H => WideProfiles.p_h4H
  | .p_h01H => WideProfiles.p_h01H
  | .p_h04H => WideProfiles.p_h04H
  | .p_h14H => WideProfiles.p_h14H
  | .p_h014H => WideProfiles.p_h014H
  | .p_kH0_h4H => WideProfiles.p_kH0_h4H
  | .p_kH0_h14H => WideProfiles.p_kH0_h14H
  | .p_kH1_h4H => WideProfiles.p_kH1_h4H
  | .p_kH1_h24H => WideProfiles.p_kH1_h24H
  | .p_all5_a2s1 => WideProfiles.p_all5_a2s1
  | .p_all5_a2s25 => WideProfiles.p_all5_a2s25
  | .p_all5_a3s1 => WideProfiles.p_all5_a3s1
  | .p_all5_a3s9 => WideProfiles.p_all5_a3s9
  | .p_all5_a3s15 => WideProfiles.p_all5_a3s15

theorem profValid (pid : ProfId) : (profOf pid).Valid := by
  cases pid
  · exact WideProfiles.p0_raw_valid
  · exact WideProfiles.p1_killH0_valid
  · exact WideProfiles.p2_killH1_valid
  · exact WideProfiles.p_kH0_t1_valid
  · exact WideProfiles.p_h0H_valid
  · exact WideProfiles.p_h1H_valid
  · exact WideProfiles.p_h4H_valid
  · exact WideProfiles.p_h01H_valid
  · exact WideProfiles.p_h04H_valid
  · exact WideProfiles.p_h14H_valid
  · exact WideProfiles.p_h014H_valid
  · exact WideProfiles.p_kH0_h4H_valid
  · exact WideProfiles.p_kH0_h14H_valid
  · exact WideProfiles.p_kH1_h4H_valid
  · exact WideProfiles.p_kH1_h24H_valid
  · exact WideProfiles.p_all5_a2s1_valid
  · exact WideProfiles.p_all5_a2s25_valid
  · exact WideProfiles.p_all5_a3s1_valid
  · exact WideProfiles.p_all5_a3s9_valid
  · exact WideProfiles.p_all5_a3s15_valid

theorem profParams_eq (pid : ProfId) :
    profParams pid = ((profOf pid).prefixCap, (profOf pid).degCap, (profOf pid).widCap,
      (profOf pid).retainedCredit 0, (profOf pid).retainedCredit 1 + (profOf pid).retainedCredit 2) := by
  cases pid
  · simp [profParams, profOf, WideProfiles.p0_raw]
  · simp [profParams, profOf, WideProfiles.p1_killH0]
  · simp [profParams, profOf, WideProfiles.p2_killH1]
  · simp [profParams, profOf, WideProfiles.p_kH0_t1]
  · simp [profParams, profOf, WideProfiles.p_h0H]
  · simp [profParams, profOf, WideProfiles.p_h1H]
  · simp [profParams, profOf, WideProfiles.p_h4H]
  · simp [profParams, profOf, WideProfiles.p_h01H]
  · simp [profParams, profOf, WideProfiles.p_h04H]
  · simp [profParams, profOf, WideProfiles.p_h14H]
  · simp [profParams, profOf, WideProfiles.p_h014H]
  · simp [profParams, profOf, WideProfiles.p_kH0_h4H]
  · simp [profParams, profOf, WideProfiles.p_kH0_h14H]
  · simp [profParams, profOf, WideProfiles.p_kH1_h4H]
  · simp [profParams, profOf, WideProfiles.p_kH1_h24H]
  · simp [profParams, profOf, WideProfiles.p_all5_a2s1]
  · simp [profParams, profOf, WideProfiles.p_all5_a2s25]
  · simp [profParams, profOf, WideProfiles.p_all5_a3s1]
  · simp [profParams, profOf, WideProfiles.p_all5_a3s9]
  · simp [profParams, profOf, WideProfiles.p_all5_a3s15]

section CountPid
noncomputable section

open Finset Polynomial
open _root_.Lower6960 _root_.Research6969 Research6966
open K1 (I K p)
open K1_14 (L Jet jetAt)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL poleProduct)
open Far6969RescueGeometry (Model Family)
open Koala6972.Band2316.NormalMerge (NormalPiece)
open scoped Classical

theorem count_of_fitsAnyBook_pid {pid : ProfId} {u del} {M : Model u del} {Γ : Finset K}
    {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (R : Rows (profOf pid) F Crt)
    (lo : 2316 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2350)
    (noPoleBlock : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (noPoleProd : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {feeP eP vP : ℕ}
    (P : NormalPiece F Crt
      (Γ.filter (fun γ => ∃ k : Fin 5,
        jetAt (R.slot k).out.exception (M.label γ) (F.scalar γ) = 0)) feeP eP vP)
    (hok : let (pc, dc, wc, oC, sC) := profParams pid
      fitsAnyBook pc dc wc oC sC feeP eP vP = true) :
    Γ.card ≤ 274811037796760386 := by
  rw [profParams_eq pid] at hok
  dsimp only at hok
  exact count_of_fitsAnyBook R lo hi noPoleBlock noPoleProd residues P hok

end
end CountPid

end Koala6972.Band2316.ProfBridge

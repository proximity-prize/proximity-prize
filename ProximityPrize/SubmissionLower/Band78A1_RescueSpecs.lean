import ProximityPrize.SubmissionLower.Band78_NormalMergeS2
import ProximityPrize.SubmissionLower.Band78_CaseI2Core
import ProximityPrize.SubmissionLower.Pay80

set_option Elab.async false
set_option autoImplicit true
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

def booksS2 : List BookS2 := [
  ⟨129952432829703687,900,11161,7520,5000000000000,1490000000000⟩,
  ⟨139715924380038141,900,10641,7000,5000000000000,1490000000000⟩,
  ⟨126682697504610577,900,11321,7680,5000000000000,1490000000000⟩,
  ⟨134538088950018832,900,10921,7280,5000000000000,1490000000000⟩,
  ⟨142937763266636931,900,9991,6350,5000000000000,1490000000000⟩,
  ⟨132872542306137652,900,11041,7400,5000000000000,1490000000000⟩,
  ⟨140932120000000000,900,10521,6880,5000000000000,1490000000000⟩,
  ⟨128084287806339956,900,11241,7600,5000000000000,1490000000000⟩,
  ⟨124250635790453910,900,11441,7800,5000000000000,1490000000000⟩,
  ⟨137681793927740259,900,10761,7120,5000000000000,1490000000000⟩,
  ⟨144883958374686107,900,9591,5950,5000000000000,1490000000000⟩,
  ⟨126011767994674607,900,11361,7720,5000000000000,1490000000000⟩,
  ⟨141502389807581343,900,10291,6650,5000000000000,1490000000000⟩,
  ⟨127545480159988209,900,11281,7640,5000000000000,1490000000000⟩,
  ⟨146371050846756703,900,9091,5450,5000000000000,1490000000000⟩,
  ⟨130467941158605733,900,11121,7480,5000000000000,1490000000000⟩,
  ⟨135871256075551404,900,10841,7200,5000000000000,1490000000000⟩,
  ⟨124917441919969654,900,11401,7760,5000000000000,1490000000000⟩,
  ⟨122852003504317221,900,11521,7880,5000000000000,1490000000000⟩,
  ⟨128890116317606383,900,11201,7560,5000000000000,1490000000000⟩,
  ⟨133530572590859757,900,10961,7320,5000000000000,1490000000000⟩,
  ⟨148523786290177472,900,8491,4850,5000000000000,1490000000000⟩,
  ⟨138807903301170117,900,10701,7060,5000000000000,1490000000000⟩,
  ⟨131424473240237324,900,11081,7440,5000000000000,1490000000000⟩,
  ⟨124126155723818374,900,11481,7840,5000000000000,1490000000000⟩,
  ⟨135094978200441761,900,10881,7240,5000000000000,1490000000000⟩,
  ⟨153907942217105177,900,7291,3650,5000000000000,1490000000000⟩,
  ⟨132896265651759732,900,11021,7380,5000000000000,1490000000000⟩,
  ⟨136742299336280603,900,10801,7160,5000000000000,1490000000000⟩,
  ⟨140229629027296670,900,10591,6950,5000000000000,1490000000000⟩,
  ⟨132919988997381812,900,11001,7360,5000000000000,1490000000000⟩,
  ⟨151047809137860636,900,7891,4250,5000000000000,1490000000000⟩,
  ⟨135847532729929324,900,10861,7220,5000000000000,1490000000000⟩,
  ⟨138841086983359157,900,10681,7040,5000000000000,1490000000000⟩,
  ⟨158419635136352333,900,4964,2482,5000000000000,1490000000000⟩,
  ⟨128862913558470543,900,11211,7570,5000000000000,1490000000000⟩,
  ⟨138307509427938939,900,10721,7080,5000000000000,1490000000000⟩,
  ⟨122184687482974471,900,11561,7920,5000000000000,1490000000000⟩,
  ⟨118079666385718808,900,11761,8120,5000000000000,1490000000000⟩,
  ⟨119849161838470372,900,11681,8040,5000000000000,1490000000000⟩,
  ⟨155540107766423393,900,6100,3050,5000000000000,1490000000000⟩,
  ⟨121390000000000000,900,11601,7961,5000000000000,1490000000000⟩]

theorem packet_split_s2 {prof : Profile} {u del} {M : Model u del} {Γ : Finset K}
    {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (R : Rows prof F Crt) (hi : M.overhead.toNat ≤ 2539)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {rc : Fin 4 → ℕ} {newLoss newPrefix : ℕ} (cell : Early80.Cert prof rc newLoss)
    (fee : C10.totalFee prof newLoss ≤ newPrefix)
    {feeP eP vP : ℕ}
    (P : NormalPiece F Crt terminalShape
      (Γ.filter (fun γ => ∃ k : Fin 5,
        jetAt (R.slot k).out.exception (M.label γ) (F.scalar γ) = 0)) feeP eP vP) :
    Nonempty (Packet F Crt terminalShape
      (newPrefix + feeP + rc 0 * eP + (rc 1 + rc 2) * vP)
      (rc 0) (rc 1 + rc 2) (prof.degCap + eP) (prof.widCap + vP) (prof.widCap / 2 + vP)) := by
  obtain ⟨ini, C, S, hbill, hmass, hgt, horg, hcov⟩ :=
    Early80.main R (hi.trans (by decide)) noPole residues cell fee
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
  have hm1 : mass ini.final 1 ≤ prof.widCap := by
    have hq : (mass ini.final 1 : ℚ) < ((prof.widCap + 1 : ℕ) : ℚ) := by
      have := (hmass 1).trans_lt R.valid.wid_bound; push_cast; exact this
    have hn : mass ini.final 1 < prof.widCap + 1 := by exact_mod_cast hq
    omega
  refine merge_packet_s2 F Crt C S ini.final (by omega) hact hm0 hm1
    (fun ax => ini.final_axis_bound ax) (fun q hq => (hgt q hq).1) (fun q hq => (hgt q hq).2) horg ?_ P
  intro z hz hnotT
  have hrm : z ∈ R.marks := by
    rw [Rows.marks, mem_filter]
    refine ⟨hz, fun k hk => hnotT (mem_filter.mpr ⟨hz, ⟨k, hk⟩⟩)⟩
  exact hcov z hrm

end
end Koala6978.Band78A1.RescueSpecs

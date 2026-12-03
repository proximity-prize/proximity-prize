import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeNormalCatalogue
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeNormalPower0_1117b00e7fe1677d
import ProximityPrize.SubmissionLower.CP_Batch_MidJoinStockRows0_c77cf7ce9225d969
import ProximityPrize.SubmissionLower.Z6969PoleFast
set_option Elab.async false

-- merge9 module CP_EarlyJoinBridgeNormalReduce
section Merged_CP_EarlyJoinBridgeNormalReduce

set_option Elab.async false

section Z6969Source0829
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeNormalPacket.NormalCatalogue
noncomputable section

open Finset Polynomial
open K1_14 (Jet)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL)
open K1_14_2 (UsesSeed)
open K1_14 (Equation)
open K1_14_3 (ProjectedProduct SeedField)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Lower6960 Research6966
open Mid6971RescueGeometry (Model Family word)
open scoped Classical
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

theorem small_bill (i : Fin 18) :
    ∀ j k : Fin 22, j.val+k.val ≤21 →
      JointLedger.Pass (mainBook i) (rescueBook i)
        (Checkpoint.MidJoinStockWords.Rates.seedWeight 133503 (seed i)) (Checkpoint.MidJoinStockWords.Rates.ordWeight 133503 1) 274779277239088019 j.val k.val := by
  fin_cases i
  · intro j k sum
    have jfit : j.val < 22 := j.isLt.trans_le (by decide)
    have kfit : k.val < 22 := k.isLt.trans_le (by decide)
    exact EarlyJoinBridgeExtendedBills.bill1 ⟨j.val,jfit⟩ ⟨k.val,kfit⟩ (sum.trans (by decide))
  · intro j k sum
    have jfit : j.val < 23 := j.isLt.trans_le (by decide)
    have kfit : k.val < 23 := k.isLt.trans_le (by decide)
    exact EarlyJoinBridgeExtendedBills.bill2 ⟨j.val,jfit⟩ ⟨k.val,kfit⟩ (sum.trans (by decide))
  · intro j k sum
    have jfit : j.val < 24 := j.isLt.trans_le (by decide)
    have kfit : k.val < 24 := k.isLt.trans_le (by decide)
    exact EarlyJoinBridgeExtendedBills.bill3 ⟨j.val,jfit⟩ ⟨k.val,kfit⟩ (sum.trans (by decide))
  · intro j k sum
    have jfit : j.val < 24 := j.isLt.trans_le (by decide)
    have kfit : k.val < 24 := k.isLt.trans_le (by decide)
    exact EarlyJoinBridgeExtendedBills.bill4 ⟨j.val,jfit⟩ ⟨k.val,kfit⟩ (sum.trans (by decide))
  · intro j k sum
    have jfit : j.val < 25 := j.isLt.trans_le (by decide)
    have kfit : k.val < 25 := k.isLt.trans_le (by decide)
    exact EarlyJoinBridgeExtendedBills.bill5 ⟨j.val,jfit⟩ ⟨k.val,kfit⟩ (sum.trans (by decide))
  · intro j k sum
    have jfit : j.val < 26 := j.isLt.trans_le (by decide)
    have kfit : k.val < 26 := k.isLt.trans_le (by decide)
    exact EarlyJoinBridgeExtendedBills.bill6 ⟨j.val,jfit⟩ ⟨k.val,kfit⟩ (sum.trans (by decide))
  · intro j k sum
    have jfit : j.val < 26 := j.isLt.trans_le (by decide)
    have kfit : k.val < 26 := k.isLt.trans_le (by decide)
    exact EarlyJoinBridgeExtendedBills.bill7 ⟨j.val,jfit⟩ ⟨k.val,kfit⟩ (sum.trans (by decide))
  · intro j k sum
    have jfit : j.val < 27 := j.isLt.trans_le (by decide)
    have kfit : k.val < 27 := k.isLt.trans_le (by decide)
    exact EarlyJoinBridgeExtendedBills.bill8 ⟨j.val,jfit⟩ ⟨k.val,kfit⟩ (sum.trans (by decide))
  · intro j k sum
    have jfit : j.val < 28 := j.isLt.trans_le (by decide)
    have kfit : k.val < 28 := k.isLt.trans_le (by decide)
    exact EarlyJoinBridgeExtendedBills.bill9 ⟨j.val,jfit⟩ ⟨k.val,kfit⟩ (sum.trans (by decide))
  · intro j k sum
    have jfit : j.val < 28 := j.isLt.trans_le (by decide)
    have kfit : k.val < 28 := k.isLt.trans_le (by decide)
    exact EarlyJoinBridgeExtendedBills.bill10 ⟨j.val,jfit⟩ ⟨k.val,kfit⟩ (sum.trans (by decide))
  · intro j k sum
    have jfit : j.val < 29 := j.isLt.trans_le (by decide)
    have kfit : k.val < 29 := k.isLt.trans_le (by decide)
    exact EarlyJoinBridgeExtendedBills.bill11 ⟨j.val,jfit⟩ ⟨k.val,kfit⟩ (sum.trans (by decide))
  · intro j k sum
    have jfit : j.val < 29 := j.isLt.trans_le (by decide)
    have kfit : k.val < 29 := k.isLt.trans_le (by decide)
    exact EarlyJoinBridgeExtendedBills.bill12 ⟨j.val,jfit⟩ ⟨k.val,kfit⟩ (sum.trans (by decide))
  · intro j k sum
    have jfit : j.val < 30 := j.isLt.trans_le (by decide)
    have kfit : k.val < 30 := k.isLt.trans_le (by decide)
    exact EarlyJoinBridgeExtendedBills.bill13 ⟨j.val,jfit⟩ ⟨k.val,kfit⟩ (sum.trans (by decide))
  · intro j k sum
    have jfit : j.val < 31 := j.isLt.trans_le (by decide)
    have kfit : k.val < 31 := k.isLt.trans_le (by decide)
    exact EarlyJoinBridgeExtendedBills.bill14 ⟨j.val,jfit⟩ ⟨k.val,kfit⟩ (sum.trans (by decide))
  · intro j k sum
    have jfit : j.val < 31 := j.isLt.trans_le (by decide)
    have kfit : k.val < 31 := k.isLt.trans_le (by decide)
    exact EarlyJoinBridgeExtendedBills.bill15 ⟨j.val,jfit⟩ ⟨k.val,kfit⟩ (sum.trans (by decide))
  · intro j k sum
    have jfit : j.val < 32 := j.isLt.trans_le (by decide)
    have kfit : k.val < 32 := k.isLt.trans_le (by decide)
    exact EarlyJoinBridgeExtendedBills.bill16 ⟨j.val,jfit⟩ ⟨k.val,kfit⟩ (sum.trans (by decide))
  · intro j k sum
    have jfit : j.val < 32 := j.isLt.trans_le (by decide)
    have kfit : k.val < 32 := k.isLt.trans_le (by decide)
    exact EarlyJoinBridgeExtendedBills.bill17 ⟨j.val,jfit⟩ ⟨k.val,kfit⟩ (sum.trans (by decide))
  · intro j k sum
    have jfit : j.val < 33 := j.isLt.trans_le (by decide)
    have kfit : k.val < 33 := k.isLt.trans_le (by decide)
    exact EarlyJoinBridgeExtendedBills.bill18 ⟨j.val,jfit⟩ ⟨k.val,kfit⟩ (sum.trans (by decide))

theorem reduce {u del} {M : Model u del} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {G : Jet}
    (i : Fin 18) (P : Pair F Crt G (mainBook i) (rescueBook i))
    (lo : 2412 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2432)
    (prime : Prime G) (slope : G.natDegree = 1) (degree : 2 ≤ jetDegree G)
    (caps : RowCaps G (EarlyJoinBridgeRescue.graphShape 2 (seed i))) :
    Γ.card≤274779277239088019 ∨ ∃ (f : Equation) (H : Pade.Row SeedField),
      ProjectedProduct (P.main∪P.rescue) f ∧ 22≤f.natDegree ∧ H.primitive ∧
      H.graphDegree≤Checkpoint.EarlyJoinBridgeSpread.maxGraph (Checkpoint.EarlyJoinBridgeSpread.band f.natDegree) ∧
      Pade.Controls (H.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets (P.main∪P.rescue))
        (Checkpoint.EarlyJoinBridgeSpread.content (Checkpoint.EarlyJoinBridgeSpread.band f.natDegree)) := by
  have equal : jetDegree G = 2 := Nat.le_antisymm
    ((K1_14_2_2_2_1.jetDegree_le G 2).mpr fun j k hn => (caps j k hn).1) degree
  have width (j k : ℕ) : ((G.coeff j).coeff k).totalDegree ≤ seed i := by
    by_cases zero : (G.coeff j).coeff k = 0
    · simp [zero]
    · exact (caps j k zero).2.2
  have phys : 131071+M.overhead ≤ (133503 : ℤ) := by omega
  have msmall : 41*(mainBook i).seedMass < K1.p := by fin_cases i <;> decide +kernel
  have rsmall : 41*(rescueBook i).seedMass < K1.p := by fin_cases i <;> decide +kernel
  have table : ∀ j k : Fin 22, j.val+k.val ≤ 21 →
      JointLedger.Pass (mainBook i) (rescueBook i) (Checkpoint.MidJoinStockWords.Rates.seedWeight 133503 (seed i))
      (Checkpoint.MidJoinStockWords.Rates.ordWeight 133503 (jetDegree G-1)) 274779277239088019 j.val k.val := by
    simpa only [equal, show 2-1=1 by decide] using small_bill i
  exact P.reduce lo (hi.trans (by decide)) prime slope degree (Nat.succ_pos i.val) width
    (by decide : 0<133503) phys (by decide) (by decide) msmall rsmall table



end
end Research6969.EarlyJoinBridgeNormalPacket.NormalCatalogue
end Z6969Source0829

end Merged_CP_EarlyJoinBridgeNormalReduce

-- merge9 module CP_Batch_EarlyJoinBridgeOrdSources4_dab6cad9bcf81f3a
section Merged_CP_Batch_EarlyJoinBridgeOrdSources4_dab6cad9bcf81f3a

/- Transported from Checkpoint.EarlyJoinBridgeOrdSources4. -/
section PackedOriginalSource



set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Checkpoint.EarlyJoinBridgeOrdSources
open Research6966
open Research6969.SpreadCatalogue (shape)
open MidJoinStockWindow

private def req_row96 : Request :=
  ⟨⟨⟨2800,3896,854,112233⟩,665461916958720,6387110095257⟩,325,4,1,514555,2049⟩

private theorem fits_row96 : TerminalWitness.Fits req_row96 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row96.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row96.shape.m-2*req_row96.shape.J) req_row96.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row96.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row96.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row96 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row96, fits_row96, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row97 : Request :=
  ⟨⟨⟨1000,1391,305,54645⟩,30406634373120,104212783664⟩,115,4,1,514555,4097⟩

private theorem fits_row97 : TerminalWitness.Fits req_row97 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row97.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row97.shape.m-2*req_row97.shape.J) req_row97.shape.J = 6*30406634373120 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row97.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row97.shape = 30406634373120
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row97 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row97, fits_row97, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row98 : Request :=
  ⟨⟨⟨2000,2782,610,175105⟩,242679148707840,1662397981334⟩,250,4,1,514555,8193⟩

private theorem fits_row98 : TerminalWitness.Fits req_row98 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row98.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row98.shape.m-2*req_row98.shape.J) req_row98.shape.J = 6*242679148707840 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row98.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row98.shape = 242679148707840
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row98 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row98, fits_row98, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row99 : Request :=
  ⟨⟨⟨1200,1669,378,121332⟩,53798525730816,221264762670⟩,150,4,1,514555,16385⟩

private theorem fits_row99 : TerminalWitness.Fits req_row99 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row99.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row99.shape.m-2*req_row99.shape.J) req_row99.shape.J = 6*53798525730816 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row99.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row99.shape = 53798525730816
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row99 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row99, fits_row99, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row100 : Request :=
  ⟨⟨⟨1200,1669,366,119707⟩,52501327642624,215795999824⟩,150,4,1,514555,32769⟩

private theorem fits_row100 : TerminalWitness.Fits req_row100 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row100.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row100.shape.m-2*req_row100.shape.J) req_row100.shape.J = 6*52501327642624 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row100.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row100.shape = 52501327642624
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row100 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row100, fits_row100, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row101 : Request :=
  ⟨⟨⟨2300,3208,702,64247⟩,369170633195520,2933547980091⟩,45,5,1,643194,1⟩

private theorem fits_row101 : TerminalWitness.Fits req_row101 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row101.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row101.shape.m-2*req_row101.shape.J) req_row101.shape.J = 6*369170633195520 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row101.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row101.shape = 369170633195520
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row101 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row101, fits_row101, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row102 : Request :=
  ⟨⟨⟨2800,3905,854,81311⟩,665461916958720,6434729640882⟩,63,5,1,643194,3⟩

private theorem fits_row102 : TerminalWitness.Fits req_row102 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row102.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row102.shape.m-2*req_row102.shape.J) req_row102.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row102.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row102.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row102 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row102, fits_row102, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row103 : Request :=
  ⟨⟨⟨2300,3208,702,57109⟩,369170633195520,2933547980091⟩,45,5,1,643194,6⟩

private theorem fits_row103 : TerminalWitness.Fits req_row103 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row103.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row103.shape.m-2*req_row103.shape.J) req_row103.shape.J = 6*369170633195520 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row103.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row103.shape = 369170633195520
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row103 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row103, fits_row103, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row104 : Request :=
  ⟨⟨⟨2600,3626,793,72277⟩,532875289296896,4784491173220⟩,63,5,1,643194,10⟩

private theorem fits_row104 : TerminalWitness.Fits req_row104 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row104.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row104.shape.m-2*req_row104.shape.J) req_row104.shape.J = 6*532875289296896 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row104.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row104.shape = 532875289296896
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row104 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row104, fits_row104, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row105 : Request :=
  ⟨⟨⟨2800,3905,854,57109⟩,665461916958720,6434729640882⟩,63,5,1,643194,15⟩

private theorem fits_row105 : TerminalWitness.Fits req_row105 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row105.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row105.shape.m-2*req_row105.shape.J) req_row105.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row105.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row105.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row105 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row105, fits_row105, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row106 : Request :=
  ⟨⟨⟨2800,3905,854,45124⟩,665461916958720,6434729640882⟩,63,5,1,643194,21⟩

private theorem fits_row106 : TerminalWitness.Fits req_row106 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row106.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row106.shape.m-2*req_row106.shape.J) req_row106.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row106.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row106.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row106 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row106, fits_row106, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row107 : Request :=
  ⟨⟨⟨2600,3626,819,35655⟩,546063062138880,4905972788959⟩,63,5,1,643194,27⟩

private theorem fits_row107 : TerminalWitness.Fits req_row107 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row107.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row107.shape.m-2*req_row107.shape.J) req_row107.shape.J = 6*546063062138880 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row107.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row107.shape = 546063062138880
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row107 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row107, fits_row107, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row108 : Request :=
  ⟨⟨⟨2800,3905,882,35655⟩,681932636815360,6598128215989⟩,85,5,1,643194,36⟩

private theorem fits_row108 : TerminalWitness.Fits req_row108 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row108.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row108.shape.m-2*req_row108.shape.J) req_row108.shape.J = 6*681932636815360 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row108.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row108.shape = 681932636815360
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row108 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row108, fits_row108, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row109 : Request :=
  ⟨⟨⟨2300,3207,724,28173⟩,377903408742400,3001726552718⟩,85,5,1,643194,48⟩

private theorem fits_row109 : TerminalWitness.Fits req_row109 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row109.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row109.shape.m-2*req_row109.shape.J) req_row109.shape.J = 6*377903408742400 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row109.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row109.shape = 377903408742400
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row109 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row109, fits_row109, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row110 : Request :=
  ⟨⟨⟨2600,3624,819,28173⟩,546063062138880,4897259437389⟩,115,5,1,643194,65⟩

private theorem fits_row110 : TerminalWitness.Fits req_row110 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row110.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row110.shape.m-2*req_row110.shape.J) req_row110.shape.J = 6*546063062138880 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row110.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row110.shape = 546063062138880
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row110 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row110, fits_row110, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row111 : Request :=
  ⟨⟨⟨2600,3623,793,35655⟩,532875289296896,4771760428124⟩,150,5,1,643194,97⟩

private theorem fits_row111 : TerminalWitness.Fits req_row111 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row111.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row111.shape.m-2*req_row111.shape.J) req_row111.shape.J = 6*532875289296896 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row111.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row111.shape = 532875289296896
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row111 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row111, fits_row111, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row112 : Request :=
  ⟨⟨⟨2800,3901,834,40072⟩,653560508579840,6296101689637⟩,195,5,1,643194,161⟩

private theorem fits_row112 : TerminalWitness.Fits req_row112 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row112.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row112.shape.m-2*req_row112.shape.J) req_row112.shape.J = 6*653560508579840 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row112.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row112.shape = 653560508579840
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row112 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row112, fits_row112, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row113 : Request :=
  ⟨⟨⟨3000,4178,894,57109⟩,804053213511680,8288484232853⟩,250,5,1,643194,257⟩

private theorem fits_row113 : TerminalWitness.Fits req_row113 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row113.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row113.shape.m-2*req_row113.shape.J) req_row113.shape.J = 6*804053213511680 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row113.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row113.shape = 804053213511680
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row113 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row113, fits_row113, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row114 : Request :=
  ⟨⟨⟨2000,2784,610,50419⟩,242679148707840,1666247886835⟩,195,5,1,643194,513⟩

private theorem fits_row114 : TerminalWitness.Fits req_row114 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row114.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row114.shape.m-2*req_row114.shape.J) req_row114.shape.J = 6*242679148707840 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row114.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row114.shape = 242679148707840
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row114 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row114, fits_row114, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row115 : Request :=
  ⟨⟨⟨2600,3620,775,63811⟩,523640687820800,4674619806217⟩,250,5,1,643194,513⟩

private theorem fits_row115 : TerminalWitness.Fits req_row115 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row115.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row115.shape.m-2*req_row115.shape.J) req_row115.shape.J = 6*523640687820800 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row115.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row115.shape = 523640687820800
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row115 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row115, fits_row115, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row116 : Request :=
  ⟨⟨⟨3000,4175,894,113694⟩,804053213511680,8269353083383⟩,325,5,1,643194,1025⟩

private theorem fits_row116 : TerminalWitness.Fits req_row116 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row116.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row116.shape.m-2*req_row116.shape.J) req_row116.shape.J = 6*804053213511680 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row116.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row116.shape = 804053213511680
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row116 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row116, fits_row116, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row117 : Request :=
  ⟨⟨⟨2800,3896,812,157727⟩,640331821875200,6140432144913⟩,325,5,1,643194,4097⟩

private theorem fits_row117 : TerminalWitness.Fits req_row117 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row117.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row117.shape.m-2*req_row117.shape.J) req_row117.shape.J = 6*640331821875200 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row117.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row117.shape = 640331821875200
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row117 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row117, fits_row117, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row118 : Request :=
  ⟨⟨⟨2000,2782,610,175105⟩,242679148707840,1662397981334⟩,250,5,1,643194,8193⟩

private theorem fits_row118 : TerminalWitness.Fits req_row118 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row118.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row118.shape.m-2*req_row118.shape.J) req_row118.shape.J = 6*242679148707840 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row118.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row118.shape = 242679148707840
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row118 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row118, fits_row118, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row119 : Request :=
  ⟨⟨⟨2000,2782,596,194349⟩,238428431581184,1632591172707⟩,250,5,1,643194,16385⟩

private theorem fits_row119 : TerminalWitness.Fits req_row119 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row119.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row119.shape.m-2*req_row119.shape.J) req_row119.shape.J = 6*238428431581184 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row119.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row119.shape = 238428431581184
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row119 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row119, fits_row119, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

end Checkpoint.EarlyJoinBridgeOrdSources

end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinBridgeOrdSources5. -/
section PackedOriginalSource



set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Checkpoint.EarlyJoinBridgeOrdSources
open Research6966
open Research6969.SpreadCatalogue (shape)
open MidJoinStockWindow

private def req_row120 : Request :=
  ⟨⟨⟨1200,1669,366,119707⟩,52501327642624,215795999824⟩,150,5,1,643194,32769⟩

private theorem fits_row120 : TerminalWitness.Fits req_row120 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row120.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row120.shape.m-2*req_row120.shape.J) req_row120.shape.J = 6*52501327642624 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row120.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row120.shape = 52501327642624
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row120 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row120, fits_row120, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row121 : Request :=
  ⟨⟨⟨2800,3905,854,72277⟩,665461916958720,6434729640882⟩,85,6,1,771833,1⟩

private theorem fits_row121 : TerminalWitness.Fits req_row121 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row121.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row121.shape.m-2*req_row121.shape.J) req_row121.shape.J = 6*665461916958720 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row121.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row121.shape = 665461916958720
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row121 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row121, fits_row121, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row122 : Request :=
  ⟨⟨⟨2300,3207,724,50764⟩,377903408742400,3001726552718⟩,63,6,1,771833,3⟩

private theorem fits_row122 : TerminalWitness.Fits req_row122 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row122.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row122.shape.m-2*req_row122.shape.J) req_row122.shape.J = 6*377903408742400 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row122.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row122.shape = 377903408742400
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row122 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row122, fits_row122, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row123 : Request :=
  ⟨⟨⟨2800,3905,882,64247⟩,681932636815360,6598128215989⟩,85,6,1,771833,6⟩

private theorem fits_row123 : TerminalWitness.Fits req_row123 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row123.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row123.shape.m-2*req_row123.shape.J) req_row123.shape.J = 6*681932636815360 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row123.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row123.shape = 681932636815360
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row123 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row123, fits_row123, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row124 : Request :=
  ⟨⟨⟨2300,3207,702,45124⟩,369170633195520,2930605494152⟩,63,6,1,771833,10⟩

private theorem fits_row124 : TerminalWitness.Fits req_row124 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row124.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row124.shape.m-2*req_row124.shape.J) req_row124.shape.J = 6*369170633195520 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row124.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row124.shape = 369170633195520
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row124 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row124, fits_row124, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row125 : Request :=
  ⟨⟨⟨2300,3207,702,40111⟩,369170633195520,2930605494152⟩,63,6,1,771833,15⟩

private theorem fits_row125 : TerminalWitness.Fits req_row125 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row125.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row125.shape.m-2*req_row125.shape.J) req_row125.shape.J = 6*369170633195520 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row125.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row125.shape = 369170633195520
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row125 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row125, fits_row125, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row126 : Request :=
  ⟨⟨⟨2800,3905,882,45124⟩,681932636815360,6598128215989⟩,85,6,1,771833,21⟩

private theorem fits_row126 : TerminalWitness.Fits req_row126 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row126.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row126.shape.m-2*req_row126.shape.J) req_row126.shape.J = 6*681932636815360 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row126.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row126.shape = 681932636815360
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row126 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row126, fits_row126, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row127 : Request :=
  ⟨⟨⟨2600,3625,819,40111⟩,546063062138880,4901614794409⟩,85,6,1,771833,27⟩

private theorem fits_row127 : TerminalWitness.Fits req_row127 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row127.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row127.shape.m-2*req_row127.shape.J) req_row127.shape.J = 6*546063062138880 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row127.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row127.shape = 546063062138880
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row127 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row127, fits_row127, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row128 : Request :=
  ⟨⟨⟨2300,3207,702,35655⟩,369170633195520,2930605494152⟩,85,6,1,771833,36⟩

private theorem fits_row128 : TerminalWitness.Fits req_row128 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row128.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row128.shape.m-2*req_row128.shape.J) req_row128.shape.J = 6*369170633195520 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row128.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row128.shape = 369170633195520
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row128 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row128, fits_row128, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row129 : Request :=
  ⟨⟨⟨2800,3903,882,35655⟩,681932636815360,6587245977411⟩,115,6,1,771833,48⟩

private theorem fits_row129 : TerminalWitness.Fits req_row129 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row129.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row129.shape.m-2*req_row129.shape.J) req_row129.shape.J = 6*681932636815360 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row129.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row129.shape = 681932636815360
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row129 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row129, fits_row129, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row130 : Request :=
  ⟨⟨⟨2300,3206,724,31694⟩,377903408742400,2998712046218⟩,115,6,1,771833,65⟩

private theorem fits_row130 : TerminalWitness.Fits req_row130 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row130.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row130.shape.m-2*req_row130.shape.J) req_row130.shape.J = 6*377903408742400 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row130.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row130.shape = 377903408742400
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row130 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row130, fits_row130, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row131 : Request :=
  ⟨⟨⟨2600,3623,793,31694⟩,532875289296896,4771760428124⟩,150,6,1,771833,97⟩

private theorem fits_row131 : TerminalWitness.Fits req_row131 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row131.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row131.shape.m-2*req_row131.shape.J) req_row131.shape.J = 6*532875289296896 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row131.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row131.shape = 532875289296896
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row131 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row131, fits_row131, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row132 : Request :=
  ⟨⟨⟨2600,3621,793,45081⟩,532875289296896,4763286079225⟩,195,6,1,771833,161⟩

private theorem fits_row132 : TerminalWitness.Fits req_row132 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row132.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row132.shape.m-2*req_row132.shape.J) req_row132.shape.J = 6*532875289296896 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row132.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row132.shape = 532875289296896
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row132 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row132, fits_row132, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row133 : Request :=
  ⟨⟨⟨3000,4178,894,57109⟩,804053213511680,8288484232853⟩,250,6,1,771833,257⟩

private theorem fits_row133 : TerminalWitness.Fits req_row133 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row133.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row133.shape.m-2*req_row133.shape.J) req_row133.shape.J = 6*804053213511680 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row133.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row133.shape = 804053213511680
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row133 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row133, fits_row133, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row134 : Request :=
  ⟨⟨⟨2600,3620,775,63811⟩,523640687820800,4674619806217⟩,250,6,1,771833,513⟩

private theorem fits_row134 : TerminalWitness.Fits req_row134 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row134.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row134.shape.m-2*req_row134.shape.J) req_row134.shape.J = 6*523640687820800 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row134.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row134.shape = 523640687820800
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row134 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row134, fits_row134, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

private def req_row135 : Request :=
  ⟨⟨⟨3000,4175,894,113694⟩,804053213511680,8269353083383⟩,325,6,1,771833,1025⟩

private theorem fits_row135 : TerminalWitness.Fits req_row135 2412 2432 shape := by
  refine ⟨⟨?_,?_,by decide⟩,?_,by decide,rfl,by decide,by decide,by decide,?_⟩
  · have rank := P1_7_1_2.six_nodeRows req_row135.shape (by decide) (by decide)
    have nodes : 262144*P1_7_1_2.sixPerNode
        (req_row135.shape.m-2*req_row135.shape.J) req_row135.shape.J = 6*804053213511680 := by decide +kernel
    change 6*P1_7_1.nodeRows req_row135.shape = _ at rank
    rw [nodes] at rank
    change P1_7_1.nodeRows req_row135.shape = 804053213511680
    omega
  · exact ZPoleFast.certified_of_fast _ _ _ (by decide) (by decide +kernel)
  · unfold TerminalBanks.inside; decide
  · unfold Lower6960.HelperSource.WidthGuard; decide

def row135 : MidJoinStockBounds.Source 2412 2432 :=
  ⟨req_row135, fits_row135, [2432], by
    exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),rfl⟩⟩

end Checkpoint.EarlyJoinBridgeOrdSources

end PackedOriginalSource

end Merged_CP_Batch_EarlyJoinBridgeOrdSources4_dab6cad9bcf81f3a

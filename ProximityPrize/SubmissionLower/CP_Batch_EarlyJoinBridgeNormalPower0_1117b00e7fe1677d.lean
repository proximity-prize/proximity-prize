import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeOrdinary
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBooks_b634d5ddd86726d9
import ProximityPrize.SubmissionLower.CP_MidJoinStockFast
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgePower
set_option Elab.async false

-- merge9 module CP_Batch_EarlyJoinBridgeOrdComplete_013544e35d96f735
section Merged_CP_Batch_EarlyJoinBridgeOrdComplete_013544e35d96f735

/- Transported from Checkpoint.EarlyJoinBridgeOrdComplete. -/
section PackedOriginalSource


set_option Elab.async false

section Z6969Source0911
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeOrdBooks
open JointLedger
abbrev near:Book:=⟨234329630343844473,6143,133994566145700,1590006772040⟩
abbrev nearQuadratic19:Book:=⟨232231329041613106,4851,124136401111740,1817642895608⟩
abbrev nearCubic41:Book:=⟨231638316877706572,4150,120708380414700,1818807159480⟩
abbrev nearQuintic26:Book:=⟨230436437601836839,4321,121629787325460,1818493958952⟩
end Research6969.EarlyJoinBridgeOrdBooks
end Z6969Source0911
section Z6969Source0874
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeOrdinaryComplete
noncomputable section
open K1 (K I p)
open K1_14 (L)
open K1_14_1 (PoleData CRTLift poleProduct MarkResidues)
open K1_14_3 (SeedField)
open Lower6960
open Mid6971RescueGeometry (Model Family)
open Research6966
open Finset Polynomial
open JointLedger (Book)
open EarlyJoinBridgeOrdinaryRoute
open scoped Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 13000

def upper (cap:ℕ) (b:Fin 8):ℕ:=![22,24,27,32,40,49,63,cap] b

theorem upper_band {e cap:ℕ} (room:e≤cap):e≤upper cap (Checkpoint.EarlyJoinBridgeSpread.band e):=by
  unfold Checkpoint.EarlyJoinBridgeSpread.band
  split_ifs <;>dsimp [upper] <;>omega

def Catalogue (first last:ℕ) (m:Book) (g:ℕ):Prop:=
  ∀(b:Fin 8) (a:ℕ),0<a→a≤Checkpoint.EarlyJoinBridgeSpread.maxGraph b→
    Tail first last m g (Checkpoint.EarlyJoinBridgeSpread.grade b) (upper g b) (Checkpoint.EarlyJoinBridgeSpread.content b) a 0

theorem count {first last:ℕ} {m:Book} {g:ℕ} (valid:Catalogue first last m g)
    (small:EarlyJoinBridgeOrdinaryPackets.prices m 21=true) (char:41*m.seedMass<p) (firstFit:2412≤first) (lastFit:last≤2432)
    {u del} {M:Model u del} {Γ} (F:Family M Γ) {D:PoleData M.overhead.toNat} (Crt:CRTLift D)
    (P:EarlyJoinBridgePrefix.Packet F Crt m.fee m.ordinateCredit m.seedCredit g m.seedMass)
    (lo:first≤M.overhead.toNat) (hi:M.overhead.toNat≤last)
    (noPole:∀i:I,(poleProduct D).eval (algebraMap K L (K1.node i))≠0)
    (res:∀z∈Γ,MarkResidues D (M.label z) (F.scalar z)) : Γ.card≤EarlyJoinBridgeOrdinaryCell.target := by
  rcases EarlyJoinBridgeOrdinaryPackets.reduce F Crt (firstFit.trans lo) (hi.trans lastFit) m g P char small with done|⟨project,large,G,gp,cap,ctrl⟩
  · exact done
  let b:=Checkpoint.EarlyJoinBridgeSpread.band P.projected.natDegree
  obtain ⟨N⟩:=PadeNativeQuotient.exists_native gp
  obtain ⟨physical⟩:=HelperPhysicalModel.exists_model Crt (NativeWitnessBank.irreducible N gp)
    (by rw [NativeGraphMarks.slope_degree N gp];decide)
  have nonempty:P.parents.Nonempty:=by
    by_contra empty
    have dvd:=NativeOrdinateMass.divides_of_member (D:=1) project (fun q h=>False.elim (empty ⟨q,h⟩))
    have zero:=natDegree_le_of_dvd dvd (one_ne_zero:(1:K1_14.Equation)≠0)
    simp only [natDegree_one] at zero;omega
  let x:Context first last m g:=⟨u,del,M,Γ,F,D,Crt,P,project,nonempty,G,N,gp,physical,
    Checkpoint.EarlyJoinBridgeSpread.content b,ctrl,firstFit,lastFit,lo,hi,noPole,res⟩
  have positive:0<G.graphDegree:=by
    unfold Pade.Row.graphDegree
    exact (Nat.zero_lt_succ _).trans_le (le_max_left ..)
  exact valid b G.graphDegree positive cap x ⟨Checkpoint.EarlyJoinBridgeSpread.lower_bound large,upper_band P.degree_cap,
    rfl,rfl,Nat.zero_le _,by simp⟩

end
end Research6969.EarlyJoinBridgeOrdinaryComplete
end Z6969Source0874

end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinBridgeFeeFast. -/
section PackedOriginalSource


set_option Elab.async false

set_option autoImplicit false

namespace Lower6960.EarlyJoinBridgePrefix

open Research6969
open EarlyJoinBridgeMain (Band)
open EarlyJoinBridgeRescue (EarlyPrice)

/-- Evaluate the same exit invoice with integer ceiling weights. -/
theorem extra_fast (x : Exit) (band : Band) (rp : EarlyPrice)
    (gap : 131071+band.last<179720) :
    x.extra band rp =
      if x.marked then
        (JointLedger.coefficient x.rDegree-rp.credit 1)*x.rWidth+2*x.rDegree^2
      else
        (EarlyJoinBridgeHeightRates.side (131071+band.last) rp.seed^2-rp.credit 0)*x.rDegree+
        (2*EarlyJoinBridgeHeightRates.side (131071+band.last) rp.seed*
          EarlyJoinBridgeHeightRates.ordinate (131071+band.last) (rp.degree-1)-rp.credit 1)*x.rWidth := by
  unfold Exit.extra
  dsimp only
  rw [EarlyJoinBridgeHeightRates.side_eq,EarlyJoinBridgeHeightRates.ordinate_eq _ _ gap]

end Lower6960.EarlyJoinBridgePrefix

end PackedOriginalSource

end Merged_CP_Batch_EarlyJoinBridgeOrdComplete_013544e35d96f735

-- merge9 module CP_Batch_EarlyJoinBridgeExtendedBills0_a8b2648a21bf7791
section Merged_CP_Batch_EarlyJoinBridgeExtendedBills0_a8b2648a21bf7791

/- Transported from Checkpoint.EarlyJoinBridgeExtendedBills0. -/
section PackedOriginalSource



set_option Elab.async false

namespace Research6969.EarlyJoinBridgeExtendedBills
open JointLedger
open Checkpoint.MidJoinStockWords.Rates
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem speedCardI_bnp0 : Fintype.card K1.I = 2^18 := Fintype.card_fin _
theorem speedSeedWeight_bnp0 (d U : ℕ) : seedWeight d U =
    ⌈Research6969.MarkedAdaptive.price (2^18) d 179720 * (U:ℚ)⌉₊ + 4 := by
  unfold seedWeight; rw [speedCardI_bnp0]
theorem speedOrdWeight_bnp0 (d r : ℕ) : ordWeight d r =
    ⌈Research6969.MarkedAdaptive.price (2^18) d 179720 * (r:ℚ) + ((2^18-d:ℕ):ℚ)/(179720-d:ℕ)⌉₊ + 4 := by
  unfold ordWeight; rw [speedCardI_bnp0]
theorem bill1 : ∀ i j : Fin 22, i.val+j.val≤21 →
    Pass EarlyJoinBridgeBooks.primary1 EarlyJoinBridgeBooks.rescue1 (seedWeight 133503 1)
      (ordWeight 133503 1) 274779277239088019 i.val j.val := by
  rw [show seedWeight 133503 1 = 389466 by (rw [speedSeedWeight_bnp0]; decide +kernel), show ordWeight 133503 1 = 389469 by (rw [speedOrdWeight_bnp0]; decide +kernel)]
  exact GradeTable.checked (n:=21) (by decide +kernel)

theorem bill2 : ∀ i j : Fin 23, i.val+j.val≤22 →
    Pass EarlyJoinBridgeBooks.primary2 EarlyJoinBridgeBooks.rescue2 (seedWeight 133503 2)
      (ordWeight 133503 1) 274779277239088019 i.val j.val := by
  rw [show seedWeight 133503 2 = 778928 by (rw [speedSeedWeight_bnp0]; decide +kernel), show ordWeight 133503 1 = 389469 by (rw [speedOrdWeight_bnp0]; decide +kernel)]
  exact GradeTable.checked (n:=22) (by decide +kernel)

theorem bill3 : ∀ i j : Fin 24, i.val+j.val≤23 →
    Pass EarlyJoinBridgeBooks.primary3 EarlyJoinBridgeBooks.rescue3 (seedWeight 133503 3)
      (ordWeight 133503 1) 274779277239088019 i.val j.val := by
  rw [show seedWeight 133503 3 = 1168389 by (rw [speedSeedWeight_bnp0]; decide +kernel), show ordWeight 133503 1 = 389469 by (rw [speedOrdWeight_bnp0]; decide +kernel)]
  exact GradeTable.checked (n:=23) (by decide +kernel)

end Research6969.EarlyJoinBridgeExtendedBills
end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinBridgeExtendedBills1. -/
section PackedOriginalSource



set_option Elab.async false

namespace Research6969.EarlyJoinBridgeExtendedBills
open JointLedger
open Checkpoint.MidJoinStockWords.Rates
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem bill4 : ∀ i j : Fin 24, i.val+j.val≤23 →
    Pass EarlyJoinBridgeBooks.primary4 EarlyJoinBridgeBooks.rescue4 (seedWeight 133503 4)
      (ordWeight 133503 1) 274779277239088019 i.val j.val := by
  rw [show seedWeight 133503 4 = 1557851 by (rw [speedSeedWeight_bnp0]; decide +kernel), show ordWeight 133503 1 = 389469 by (rw [speedOrdWeight_bnp0]; decide +kernel)]
  exact GradeTable.checked (n:=23) (by decide +kernel)

theorem bill5 : ∀ i j : Fin 25, i.val+j.val≤24 →
    Pass EarlyJoinBridgeBooks.primary5 EarlyJoinBridgeBooks.rescue5 (seedWeight 133503 5)
      (ordWeight 133503 1) 274779277239088019 i.val j.val := by
  rw [show seedWeight 133503 5 = 1947312 by (rw [speedSeedWeight_bnp0]; decide +kernel), show ordWeight 133503 1 = 389469 by (rw [speedOrdWeight_bnp0]; decide +kernel)]
  exact GradeTable.checked (n:=24) (by decide +kernel)

theorem bill6 : ∀ i j : Fin 26, i.val+j.val≤25 →
    Pass EarlyJoinBridgeBooks.primary6 EarlyJoinBridgeBooks.rescue6 (seedWeight 133503 6)
      (ordWeight 133503 1) 274779277239088019 i.val j.val := by
  rw [show seedWeight 133503 6 = 2336774 by (rw [speedSeedWeight_bnp0]; decide +kernel), show ordWeight 133503 1 = 389469 by (rw [speedOrdWeight_bnp0]; decide +kernel)]
  exact GradeTable.checked (n:=25) (by decide +kernel)

end Research6969.EarlyJoinBridgeExtendedBills
end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinBridgeExtendedBills2. -/
section PackedOriginalSource



set_option Elab.async false

namespace Research6969.EarlyJoinBridgeExtendedBills
open JointLedger
open Checkpoint.MidJoinStockWords.Rates
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem bill7 : ∀ i j : Fin 26, i.val+j.val≤25 →
    Pass EarlyJoinBridgeBooks.primary7 EarlyJoinBridgeBooks.rescue7 (seedWeight 133503 7)
      (ordWeight 133503 1) 274779277239088019 i.val j.val := by
  rw [show seedWeight 133503 7 = 2726235 by (rw [speedSeedWeight_bnp0]; decide +kernel), show ordWeight 133503 1 = 389469 by (rw [speedOrdWeight_bnp0]; decide +kernel)]
  exact GradeTable.checked (n:=25) (by decide +kernel)

theorem bill8 : ∀ i j : Fin 27, i.val+j.val≤26 →
    Pass EarlyJoinBridgeBooks.primary8 EarlyJoinBridgeBooks.rescue8 (seedWeight 133503 8)
      (ordWeight 133503 1) 274779277239088019 i.val j.val := by
  rw [show seedWeight 133503 8 = 3115697 by (rw [speedSeedWeight_bnp0]; decide +kernel), show ordWeight 133503 1 = 389469 by (rw [speedOrdWeight_bnp0]; decide +kernel)]
  exact GradeTable.checked (n:=26) (by decide +kernel)

theorem bill9 : ∀ i j : Fin 28, i.val+j.val≤27 →
    Pass EarlyJoinBridgeBooks.primary9 EarlyJoinBridgeBooks.rescue9 (seedWeight 133503 9)
      (ordWeight 133503 1) 274779277239088019 i.val j.val := by
  rw [show seedWeight 133503 9 = 3505158 by (rw [speedSeedWeight_bnp0]; decide +kernel), show ordWeight 133503 1 = 389469 by (rw [speedOrdWeight_bnp0]; decide +kernel)]
  exact GradeTable.checked (n:=27) (by decide +kernel)

end Research6969.EarlyJoinBridgeExtendedBills
end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinBridgeExtendedBills3. -/
section PackedOriginalSource



set_option Elab.async false

namespace Research6969.EarlyJoinBridgeExtendedBills
open JointLedger
open Checkpoint.MidJoinStockWords.Rates
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem bill10 : ∀ i j : Fin 28, i.val+j.val≤27 →
    Pass EarlyJoinBridgeBooks.primary10 EarlyJoinBridgeBooks.rescue10 (seedWeight 133503 10)
      (ordWeight 133503 1) 274779277239088019 i.val j.val := by
  rw [show seedWeight 133503 10 = 3894620 by (rw [speedSeedWeight_bnp0]; decide +kernel), show ordWeight 133503 1 = 389469 by (rw [speedOrdWeight_bnp0]; decide +kernel)]
  exact GradeTable.checked (n:=27) (by decide +kernel)

theorem bill11 : ∀ i j : Fin 29, i.val+j.val≤28 →
    Pass EarlyJoinBridgeBooks.primary11 EarlyJoinBridgeBooks.rescue11 (seedWeight 133503 11)
      (ordWeight 133503 1) 274779277239088019 i.val j.val := by
  rw [show seedWeight 133503 11 = 4284081 by (rw [speedSeedWeight_bnp0]; decide +kernel), show ordWeight 133503 1 = 389469 by (rw [speedOrdWeight_bnp0]; decide +kernel)]
  exact GradeTable.checked (n:=28) (by decide +kernel)

theorem bill12 : ∀ i j : Fin 29, i.val+j.val≤28 →
    Pass EarlyJoinBridgeBooks.primary12 EarlyJoinBridgeBooks.rescue12 (seedWeight 133503 12)
      (ordWeight 133503 1) 274779277239088019 i.val j.val := by
  rw [show seedWeight 133503 12 = 4673543 by (rw [speedSeedWeight_bnp0]; decide +kernel), show ordWeight 133503 1 = 389469 by (rw [speedOrdWeight_bnp0]; decide +kernel)]
  exact GradeTable.checked (n:=28) (by decide +kernel)

end Research6969.EarlyJoinBridgeExtendedBills
end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinBridgeExtendedBills4. -/
section PackedOriginalSource



set_option Elab.async false

namespace Research6969.EarlyJoinBridgeExtendedBills
open JointLedger
open Checkpoint.MidJoinStockWords.Rates
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem bill13 : ∀ i j : Fin 30, i.val+j.val≤29 →
    Pass EarlyJoinBridgeBooks.primary13 EarlyJoinBridgeBooks.rescue13 (seedWeight 133503 13)
      (ordWeight 133503 1) 274779277239088019 i.val j.val := by
  rw [show seedWeight 133503 13 = 5063004 by (rw [speedSeedWeight_bnp0]; decide +kernel), show ordWeight 133503 1 = 389469 by (rw [speedOrdWeight_bnp0]; decide +kernel)]
  exact GradeTable.checked (n:=29) (by decide +kernel)

theorem bill14 : ∀ i j : Fin 31, i.val+j.val≤30 →
    Pass EarlyJoinBridgeBooks.primary14 EarlyJoinBridgeBooks.rescue14 (seedWeight 133503 14)
      (ordWeight 133503 1) 274779277239088019 i.val j.val := by
  rw [show seedWeight 133503 14 = 5452466 by (rw [speedSeedWeight_bnp0]; decide +kernel), show ordWeight 133503 1 = 389469 by (rw [speedOrdWeight_bnp0]; decide +kernel)]
  exact GradeTable.checked (n:=30) (by decide +kernel)

theorem bill15 : ∀ i j : Fin 31, i.val+j.val≤30 →
    Pass EarlyJoinBridgeBooks.primary15 EarlyJoinBridgeBooks.rescue15 (seedWeight 133503 15)
      (ordWeight 133503 1) 274779277239088019 i.val j.val := by
  rw [show seedWeight 133503 15 = 5841927 by (rw [speedSeedWeight_bnp0]; decide +kernel), show ordWeight 133503 1 = 389469 by (rw [speedOrdWeight_bnp0]; decide +kernel)]
  exact GradeTable.checked (n:=30) (by decide +kernel)

end Research6969.EarlyJoinBridgeExtendedBills
end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinBridgeExtendedBills5. -/
section PackedOriginalSource



set_option Elab.async false

namespace Research6969.EarlyJoinBridgeExtendedBills
open JointLedger
open Checkpoint.MidJoinStockWords.Rates
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem bill16 : ∀ i j : Fin 32, i.val+j.val≤31 →
    Pass EarlyJoinBridgeBooks.primary16 EarlyJoinBridgeBooks.rescue16 (seedWeight 133503 16)
      (ordWeight 133503 1) 274779277239088019 i.val j.val := by
  rw [show seedWeight 133503 16 = 6231389 by (rw [speedSeedWeight_bnp0]; decide +kernel), show ordWeight 133503 1 = 389469 by (rw [speedOrdWeight_bnp0]; decide +kernel)]
  exact GradeTable.checked (n:=31) (by decide +kernel)

theorem bill17 : ∀ i j : Fin 32, i.val+j.val≤31 →
    Pass EarlyJoinBridgeBooks.primary17 EarlyJoinBridgeBooks.rescue17 (seedWeight 133503 17)
      (ordWeight 133503 1) 274779277239088019 i.val j.val := by
  rw [show seedWeight 133503 17 = 6620850 by (rw [speedSeedWeight_bnp0]; decide +kernel), show ordWeight 133503 1 = 389469 by (rw [speedOrdWeight_bnp0]; decide +kernel)]
  exact GradeTable.checked (n:=31) (by decide +kernel)

theorem bill18 : ∀ i j : Fin 33, i.val+j.val≤32 →
    Pass EarlyJoinBridgeBooks.primary18 EarlyJoinBridgeBooks.rescue18 (seedWeight 133503 18)
      (ordWeight 133503 1) 274779277239088019 i.val j.val := by
  rw [show seedWeight 133503 18 = 7010312 by (rw [speedSeedWeight_bnp0]; decide +kernel), show ordWeight 133503 1 = 389469 by (rw [speedOrdWeight_bnp0]; decide +kernel)]
  exact GradeTable.checked (n:=32) (by decide +kernel)

end Research6969.EarlyJoinBridgeExtendedBills
end PackedOriginalSource

end Merged_CP_Batch_EarlyJoinBridgeExtendedBills0_a8b2648a21bf7791

-- merge9 module CP_Batch_EarlyJoinBridgeNormalPower0_1117b00e7fe1677d
section Merged_CP_Batch_EarlyJoinBridgeNormalPower0_1117b00e7fe1677d

/- Transported from Checkpoint.EarlyJoinBridgeNormalPower0. -/
section PackedOriginalSource


set_option Elab.async false

namespace Research6969.EarlyJoinBridgePowerReceipts
open Checkpoint.MidJoinStockWindow
open Checkpoint.EarlyJoinBridgePower.PowerExclusion Checkpoint.EarlyJoinBridgePower.PowerSheets
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem power0 : Cover (Positive (entry 22 2 7 1025 257277)) 2432 2412 [2432] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power1 : Cover (Positive (entry 22 3 6 1025 385916)) 2432 2412 [2432] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power2 : Cover (Positive (entry 22 3 6 2049 385916)) 2432 2412 [2432] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power3 : Cover (Positive (entry 22 3 6 4097 385916)) 2432 2412 [2432] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power4 : Cover (Positive (entry 22 4 5 1025 514555)) 2432 2412 [2432] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power5 : Cover (Positive (entry 22 4 5 2049 514555)) 2432 2412 [2432] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power6 : Cover (Positive (entry 22 4 5 4097 514555)) 2432 2412 [2432] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power7 : Cover (Positive (entry 22 4 5 8193 514555)) 2432 2412 [2432] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power8 : Cover (Positive (entry 22 4 5 32769 514555)) 2432 2412 [2432] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power9 : Cover (Positive (entry 22 5 4 1537 643194)) 2432 2412 [2432] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power10 : Cover (Positive (entry 22 5 4 2049 643194)) 2432 2412 [2432] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power11 : Cover (Positive (entry 22 5 4 4097 643194)) 2432 2412 [2432] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power12 : Cover (Positive (entry 22 5 4 8193 643194)) 2432 2412 [2432] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power13 : Cover (Positive (entry 22 5 4 32769 643194)) 2432 2412 [2432] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power14 : Cover (Positive (entry 22 6 3 1537 771833)) 2432 2412 [2432] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power15 : Cover (Positive (entry 22 6 3 2049 771833)) 2432 2412 [2432] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩
end Research6969.EarlyJoinBridgePowerReceipts

end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinBridgeNormalPower1. -/
section PackedOriginalSource


set_option Elab.async false

namespace Research6969.EarlyJoinBridgePowerReceipts
open Checkpoint.MidJoinStockWindow
open Checkpoint.EarlyJoinBridgePower.PowerExclusion Checkpoint.EarlyJoinBridgePower.PowerSheets
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem power16 : Cover (Positive (entry 22 6 3 4097 771833)) 2432 2412 [2432] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power17 : Cover (Positive (entry 22 6 3 8193 771833)) 2432 2412 [2432] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power18 : Cover (Positive (entry 22 6 3 32769 771833)) 2432 2412 [2432] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power19 : Cover (Positive (entry 23 3 6 1025 385916)) 2432 2412 [2432] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power20 : Cover (Positive (entry 23 3 6 2049 385916)) 2432 2412 [2432] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power21 : Cover (Positive (entry 23 4 5 1025 514555)) 2432 2412 [2432] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power22 : Cover (Positive (entry 23 4 5 2049 514555)) 2432 2412 [2432] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power23 : Cover (Positive (entry 23 4 5 4097 514555)) 2432 2412 [2432] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power24 : Cover (Positive (entry 23 4 5 8193 514555)) 2432 2412 [2432] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power25 : Cover (Positive (entry 23 4 5 32769 514555)) 2432 2412 [2432] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power26 : Cover (Positive (entry 23 5 4 1025 643194)) 2432 2412 [2432] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power27 : Cover (Positive (entry 23 5 4 2049 643194)) 2432 2412 [2432] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power28 : Cover (Positive (entry 23 5 4 4097 643194)) 2432 2412 [2432] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power29 : Cover (Positive (entry 23 5 4 8193 643194)) 2432 2412 [2432] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power30 : Cover (Positive (entry 23 5 4 32769 643194)) 2432 2412 [2432] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power31 : Cover (Positive (entry 23 6 3 1025 771833)) 2432 2412 [2432] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩
end Research6969.EarlyJoinBridgePowerReceipts

end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinBridgeNormalPower2. -/
section PackedOriginalSource


set_option Elab.async false

namespace Research6969.EarlyJoinBridgePowerReceipts
open Checkpoint.MidJoinStockWindow
open Checkpoint.EarlyJoinBridgePower.PowerExclusion Checkpoint.EarlyJoinBridgePower.PowerSheets
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem power32 : Cover (Positive (entry 23 6 3 2049 771833)) 2432 2412 [2432] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power33 : Cover (Positive (entry 23 6 3 4097 771833)) 2432 2412 [2432] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power34 : Cover (Positive (entry 23 6 3 8193 771833)) 2432 2412 [2432] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power35 : Cover (Positive (entry 23 6 3 32769 771833)) 2432 2412 [2432] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power36 : Cover (Positive (entry 25 3 6 513 385916)) 2432 2412 [2432] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power37 : Cover (Positive (entry 25 4 5 513 514555)) 2432 2412 [2432] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power38 : Cover (Positive (entry 25 4 5 1025 514555)) 2432 2412 [2432] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power39 : Cover (Positive (entry 25 5 4 513 643194)) 2432 2412 [2432] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power40 : Cover (Positive (entry 25 5 4 1025 643194)) 2432 2412 [2432] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power41 : Cover (Positive (entry 25 5 4 2049 643194)) 2432 2412 [2432] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power43 : Cover (Positive (entry 28 4 5 513 514555)) 2432 2412 [2432] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power45 : Cover (Positive (entry 33 4 5 129 514555)) 2432 2412 [2432] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power46 : Cover (Positive (entry 50 3 7 40 385916)) 2432 2412 [2432] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power47 : Cover (Positive (entry 50 3 7 41 385916)) 2432 2412 [2432] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power48 : Cover (Positive (entry 50 3 7 49 385916)) 2432 2412 [2432] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power49 : Cover (Positive (entry 50 3 7 65 385916)) 2432 2412 [2432] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩
end Research6969.EarlyJoinBridgePowerReceipts

end PackedOriginalSource

end Merged_CP_Batch_EarlyJoinBridgeNormalPower0_1117b00e7fe1677d

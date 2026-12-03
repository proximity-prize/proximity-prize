import ProximityPrize.SubmissionLower.CP_EarlyJoinPairInvoices
import ProximityPrize.SubmissionLower.CP_EarlyJoinMeasures
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBooks_b634d5ddd86726d9
import ProximityPrize.SubmissionLower.CP_MidJoinStockFast
import ProximityPrize.SubmissionLower.CP_EarlyJoinPower
set_option Elab.async false

-- merge9 module CP_EarlyJoinStockPairs
section Merged_CP_EarlyJoinStockPairs

set_option Elab.async false

namespace Checkpoint.EarlyJoinStockAxis

def Run (P : ℕ → Prop) : ℕ → ℕ → Prop
  | _, 0 => True
  | lo, n+1 => P lo ∧ Run P (lo+1) n

theorem atIndex {P : ℕ → Prop} {lo n a : ℕ}
    (run : Run P lo n) (left : lo ≤ a) (right : a < lo+n) : P a := by
  induction n generalizing lo with
  | zero =>
    exact False.elim (Nat.not_lt_of_ge left (by simpa only [Nat.add_zero] using right))
  | succ n ih =>
    change P lo ∧ Run P (lo+1) n at run
    by_cases atStart : a = lo
    · subst a
      exact run.1
    · have next : lo+1 ≤ a := Nat.succ_le_of_lt (lt_of_le_of_ne left (Ne.symm atStart))
      have nextBound : a < lo+1+n := by
        simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using right
      exact ih run.2 next nextBound

end Checkpoint.EarlyJoinStockAxis
namespace Research6969.EarlyJoinPairRoute

open EarlyJoinOrdinaryRoute (Region)

abbrev AxisRun (i : Fin 18) (r : Region) (wt : ℕ) (wh : Option ℕ) :=
  Checkpoint.EarlyJoinStockAxis.Run (fun a => Done i ⟨r,a,some a,wt,wh⟩)

theorem axesOfRun {i : Fin 18} {r : Region} {wt : ℕ} {wh : Option ℕ}
    (lo n : ℕ) (run : AxisRun i r wt wh lo (n+1)) :
    Done i ⟨r,lo,some (lo+n),wt,wh⟩ := by
  intro s h
  let a := Research6966.PadeNativeQuotient.axis s.native.poly 1
  have ha : a ≤ lo+n := h.ah _ rfl
  exact Checkpoint.EarlyJoinStockAxis.atIndex run h.al (show a < lo+(n+1) by omega) s
    ⟨h.root,le_rfl,fun _ eq => (Option.some.inj eq).le,h.wl,h.wh⟩

end Research6969.EarlyJoinPairRoute

namespace Research6969.EarlyJoinStockPairs

open EarlyJoinPairRoute

theorem fromCheck {i : Fin 18} {row : EarlyJoinPairCell.Row} {decision : EarlyJoinPairPrices.Decision}
    (paid : EarlyJoinPairPrices.valid row i decision) (endWeight : Option ℕ)
    (validEnd : EarlyJoinPairProof.node decision = true → endWeight = some decision.cutoff) :
    Done i (of_row row endWeight) :=
  EarlyJoinPairLeaves.paired row decision paid endWeight validEnd

abbrev surfaceWhole : EarlyJoinPairPrices.Decision := ⟨.surface,.whole,.impossible,0⟩
abbrev markedWhole : EarlyJoinPairPrices.Decision := ⟨.marked,.whole,.impossible,0⟩
abbrev markedAxisWhole : EarlyJoinPairPrices.Decision := ⟨.markedAxis,.whole,.impossible,0⟩
abbrev separateWhole : EarlyJoinPairPrices.Decision := ⟨.separate,.whole,.impossible,0⟩
abbrev surfaceIntersection : EarlyJoinPairPrices.Decision := ⟨.surface,.intersection,.impossible,0⟩
abbrev markedIntersection : EarlyJoinPairPrices.Decision := ⟨.marked,.intersection,.impossible,0⟩
abbrev markedAxisIntersection : EarlyJoinPairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
abbrev separateIntersection : EarlyJoinPairPrices.Decision := ⟨.separate,.intersection,.impossible,0⟩

structure Receipt where
  row : EarlyJoinPairCell.Row
  seed : Fin 18
  choice : EarlyJoinPairPrices.Decision

def checked (data : List Receipt) : Bool :=
  data.all fun e => decide (EarlyJoinPairPrices.valid e.row e.seed e.choice)

abbrev ValidAt (data : List Receipt) (i : Fin data.length) : Prop :=
  EarlyJoinPairPrices.valid (data.get i).row (data.get i).seed (data.get i).choice

theorem atChecked {data : List Receipt} (paid : checked data = true) (i : Fin data.length) :
    ValidAt data i := by
  unfold checked at paid
  exact of_decide_eq_true (List.all_eq_true.mp paid _ (List.get_mem data i))

end Research6969.EarlyJoinStockPairs
namespace Research6969.EarlyJoinStockPairs

def Receipt.endWeight (r : Receipt) : Option ℕ :=
  if EarlyJoinPairProof.node r.choice then some r.choice.cutoff else none

abbrev Receipt.Done (r : Receipt) : Prop :=
  EarlyJoinPairRoute.Done r.seed (EarlyJoinPairRoute.of_row r.row r.endWeight)

theorem doneAt {rows : List Receipt} (paid : checked rows = true) (i : Fin rows.length) :
    (rows.get i).Done :=
  fromCheck (atChecked paid i) _ (fun yes => if_pos yes)

end Research6969.EarlyJoinStockPairs

end Merged_CP_EarlyJoinStockPairs

-- merge9 module CP_Batch_EarlyJoinOrdComplete_3b2b7574c431ba24
section Merged_CP_Batch_EarlyJoinOrdComplete_3b2b7574c431ba24

/- Transported from Checkpoint.EarlyJoinOrdComplete. -/
section PackedOriginalSource


set_option Elab.async false

section Z6969Source0911
set_option autoImplicit true
namespace Research6969.EarlyJoinOrdBooks
open JointLedger
abbrev near:Book:=⟨234329630343844473,6143,133994566145700,1590006772040⟩
abbrev nearQuadratic19:Book:=⟨232201558310417675,4851,124136401111740,1817642895608⟩
abbrev nearCubic41:Book:=⟨231602982207139770,4150,120708380414700,1818807159480⟩
abbrev nearQuintic26:Book:=⟨230402722902653278,4321,121629787325460,1818493958952⟩
end Research6969.EarlyJoinOrdBooks
end Z6969Source0911
section Z6969Source0874
set_option autoImplicit true
namespace Research6969.EarlyJoinOrdinaryComplete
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
open EarlyJoinOrdinaryRoute
open scoped Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 13000

def upper (cap:ℕ) (b:Fin 8):ℕ:=![22,24,27,32,40,49,63,cap] b

theorem upper_band {e cap:ℕ} (room:e≤cap):e≤upper cap (Checkpoint.EarlyJoinSpread.band e):=by
  unfold Checkpoint.EarlyJoinSpread.band
  split_ifs <;>dsimp [upper] <;>omega

def Catalogue (first last:ℕ) (m:Book) (g:ℕ):Prop:=
  ∀(b:Fin 8) (a:ℕ),0<a→a≤Checkpoint.EarlyJoinSpread.maxGraph b→
    Tail first last m g (Checkpoint.EarlyJoinSpread.grade b) (upper g b) (Checkpoint.EarlyJoinSpread.content b) a 0

theorem count {first last:ℕ} {m:Book} {g:ℕ} (valid:Catalogue first last m g)
    (small:EarlyJoinOrdinaryPackets.prices m 21=true) (char:41*m.seedMass<p) (firstFit:2334≤first) (lastFit:last≤2411)
    {u del} {M:Model u del} {Γ} (F:Family M Γ) {D:PoleData M.overhead.toNat} (Crt:CRTLift D)
    (P:EarlyJoinPrefix.Packet F Crt m.fee m.ordinateCredit m.seedCredit g m.seedMass)
    (lo:first≤M.overhead.toNat) (hi:M.overhead.toNat≤last)
    (noPole:∀i:I,(poleProduct D).eval (algebraMap K L (K1.node i))≠0)
    (res:∀z∈Γ,MarkResidues D (M.label z) (F.scalar z)) : Γ.card≤EarlyJoinOrdinaryCell.target := by
  rcases EarlyJoinOrdinaryPackets.reduce F Crt (firstFit.trans lo) (hi.trans lastFit) m g P char small with done|⟨project,large,G,gp,cap,ctrl⟩
  · exact done
  let b:=Checkpoint.EarlyJoinSpread.band P.projected.natDegree
  obtain ⟨N⟩:=PadeNativeQuotient.exists_native gp
  obtain ⟨physical⟩:=HelperPhysicalModel.exists_model Crt (NativeWitnessBank.irreducible N gp)
    (by rw [NativeGraphMarks.slope_degree N gp];decide)
  have nonempty:P.parents.Nonempty:=by
    by_contra empty
    have dvd:=NativeOrdinateMass.divides_of_member (D:=1) project (fun q h=>False.elim (empty ⟨q,h⟩))
    have zero:=natDegree_le_of_dvd dvd (one_ne_zero:(1:K1_14.Equation)≠0)
    simp only [natDegree_one] at zero;omega
  let x:Context first last m g:=⟨u,del,M,Γ,F,D,Crt,P,project,nonempty,G,N,gp,physical,
    Checkpoint.EarlyJoinSpread.content b,ctrl,firstFit,lastFit,lo,hi,noPole,res⟩
  have positive:0<G.graphDegree:=by
    unfold Pade.Row.graphDegree
    exact (Nat.zero_lt_succ _).trans_le (le_max_left ..)
  exact valid b G.graphDegree positive cap x ⟨Checkpoint.EarlyJoinSpread.lower_bound large,upper_band P.degree_cap,
    rfl,rfl,Nat.zero_le _,by simp⟩

end
end Research6969.EarlyJoinOrdinaryComplete
end Z6969Source0874

end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinFeeFast. -/
section PackedOriginalSource


set_option Elab.async false

set_option autoImplicit false

namespace Lower6960.EarlyJoinPrefix

open Research6969
open EarlyJoinMain (Band)
open EarlyJoinRescue (EarlyPrice)

/-- Evaluate the same exit invoice with integer ceiling weights. -/
theorem extra_fast (x : Exit) (band : Band) (rp : EarlyPrice)
    (gap : 131071+band.last<179720) :
    x.extra band rp =
      if x.marked then
        (JointLedger.coefficient x.rDegree-rp.credit 1)*x.rWidth+2*x.rDegree^2
      else
        (EarlyJoinHeightRates.side (131071+band.last) rp.seed^2-rp.credit 0)*x.rDegree+
        (2*EarlyJoinHeightRates.side (131071+band.last) rp.seed*
          EarlyJoinHeightRates.ordinate (131071+band.last) (rp.degree-1)-rp.credit 1)*x.rWidth := by
  unfold Exit.extra
  dsimp only
  rw [EarlyJoinHeightRates.side_eq,EarlyJoinHeightRates.ordinate_eq _ _ gap]

end Lower6960.EarlyJoinPrefix

end PackedOriginalSource

end Merged_CP_Batch_EarlyJoinOrdComplete_3b2b7574c431ba24

-- merge9 module CP_Batch_EarlyJoinExtendedBills0_ef37eaa8fde56f14
section Merged_CP_Batch_EarlyJoinExtendedBills0_ef37eaa8fde56f14

/- Transported from Checkpoint.EarlyJoinExtendedBills0. -/
section PackedOriginalSource



set_option Elab.async false

namespace Research6969.EarlyJoinExtendedBills
open JointLedger
open Checkpoint.MidJoinStockWords.Rates
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem speedCardI_np0 : Fintype.card K1.I = 2^18 := Fintype.card_fin _
theorem speedSeedWeight_np0 (d U : ℕ) : seedWeight d U =
    ⌈Research6969.MarkedAdaptive.price (2^18) d 179720 * (U:ℚ)⌉₊ + 4 := by
  unfold seedWeight; rw [speedCardI_np0]
theorem speedOrdWeight_np0 (d r : ℕ) : ordWeight d r =
    ⌈Research6969.MarkedAdaptive.price (2^18) d 179720 * (r:ℚ) + ((2^18-d:ℕ):ℚ)/(179720-d:ℕ)⌉₊ + 4 := by
  unfold ordWeight; rw [speedCardI_np0]
theorem bill1 : ∀ i j : Fin 22, i.val+j.val≤21 →
    Pass EarlyJoinBooks.primary1 EarlyJoinBooks.rescue1 (seedWeight 133482 1)
      (ordWeight 133482 1) 274779277239088019 i.val j.val := by
  rw [show seedWeight 133482 1 = 389405 by (rw [speedSeedWeight_np0]; decide +kernel), show ordWeight 133482 1 = 389408 by (rw [speedOrdWeight_np0]; decide +kernel)]
  exact GradeTable.checked (n:=21) (by decide +kernel)

theorem bill2 : ∀ i j : Fin 23, i.val+j.val≤22 →
    Pass EarlyJoinBooks.primary2 EarlyJoinBooks.rescue2 (seedWeight 133482 2)
      (ordWeight 133482 1) 274779277239088019 i.val j.val := by
  rw [show seedWeight 133482 2 = 778805 by (rw [speedSeedWeight_np0]; decide +kernel), show ordWeight 133482 1 = 389408 by (rw [speedOrdWeight_np0]; decide +kernel)]
  exact GradeTable.checked (n:=22) (by decide +kernel)

theorem bill3 : ∀ i j : Fin 24, i.val+j.val≤23 →
    Pass EarlyJoinBooks.primary3 EarlyJoinBooks.rescue3 (seedWeight 133482 3)
      (ordWeight 133482 1) 274779277239088019 i.val j.val := by
  rw [show seedWeight 133482 3 = 1168205 by (rw [speedSeedWeight_np0]; decide +kernel), show ordWeight 133482 1 = 389408 by (rw [speedOrdWeight_np0]; decide +kernel)]
  exact GradeTable.checked (n:=23) (by decide +kernel)

end Research6969.EarlyJoinExtendedBills
end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinExtendedBills1. -/
section PackedOriginalSource



set_option Elab.async false

namespace Research6969.EarlyJoinExtendedBills
open JointLedger
open Checkpoint.MidJoinStockWords.Rates
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem bill4 : ∀ i j : Fin 24, i.val+j.val≤23 →
    Pass EarlyJoinBooks.primary4 EarlyJoinBooks.rescue4 (seedWeight 133482 4)
      (ordWeight 133482 1) 274779277239088019 i.val j.val := by
  rw [show seedWeight 133482 4 = 1557605 by (rw [speedSeedWeight_np0]; decide +kernel), show ordWeight 133482 1 = 389408 by (rw [speedOrdWeight_np0]; decide +kernel)]
  exact GradeTable.checked (n:=23) (by decide +kernel)

theorem bill5 : ∀ i j : Fin 25, i.val+j.val≤24 →
    Pass EarlyJoinBooks.primary5 EarlyJoinBooks.rescue5 (seedWeight 133482 5)
      (ordWeight 133482 1) 274779277239088019 i.val j.val := by
  rw [show seedWeight 133482 5 = 1947006 by (rw [speedSeedWeight_np0]; decide +kernel), show ordWeight 133482 1 = 389408 by (rw [speedOrdWeight_np0]; decide +kernel)]
  exact GradeTable.checked (n:=24) (by decide +kernel)

theorem bill6 : ∀ i j : Fin 26, i.val+j.val≤25 →
    Pass EarlyJoinBooks.primary6 EarlyJoinBooks.rescue6 (seedWeight 133482 6)
      (ordWeight 133482 1) 274779277239088019 i.val j.val := by
  rw [show seedWeight 133482 6 = 2336406 by (rw [speedSeedWeight_np0]; decide +kernel), show ordWeight 133482 1 = 389408 by (rw [speedOrdWeight_np0]; decide +kernel)]
  exact GradeTable.checked (n:=25) (by decide +kernel)

end Research6969.EarlyJoinExtendedBills
end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinExtendedBills2. -/
section PackedOriginalSource



set_option Elab.async false

namespace Research6969.EarlyJoinExtendedBills
open JointLedger
open Checkpoint.MidJoinStockWords.Rates
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem bill7 : ∀ i j : Fin 26, i.val+j.val≤25 →
    Pass EarlyJoinBooks.primary7 EarlyJoinBooks.rescue7 (seedWeight 133482 7)
      (ordWeight 133482 1) 274779277239088019 i.val j.val := by
  rw [show seedWeight 133482 7 = 2725806 by (rw [speedSeedWeight_np0]; decide +kernel), show ordWeight 133482 1 = 389408 by (rw [speedOrdWeight_np0]; decide +kernel)]
  exact GradeTable.checked (n:=25) (by decide +kernel)

theorem bill8 : ∀ i j : Fin 27, i.val+j.val≤26 →
    Pass EarlyJoinBooks.primary8 EarlyJoinBooks.rescue8 (seedWeight 133482 8)
      (ordWeight 133482 1) 274779277239088019 i.val j.val := by
  rw [show seedWeight 133482 8 = 3115206 by (rw [speedSeedWeight_np0]; decide +kernel), show ordWeight 133482 1 = 389408 by (rw [speedOrdWeight_np0]; decide +kernel)]
  exact GradeTable.checked (n:=26) (by decide +kernel)

theorem bill9 : ∀ i j : Fin 28, i.val+j.val≤27 →
    Pass EarlyJoinBooks.primary9 EarlyJoinBooks.rescue9 (seedWeight 133482 9)
      (ordWeight 133482 1) 274779277239088019 i.val j.val := by
  rw [show seedWeight 133482 9 = 3504607 by (rw [speedSeedWeight_np0]; decide +kernel), show ordWeight 133482 1 = 389408 by (rw [speedOrdWeight_np0]; decide +kernel)]
  exact GradeTable.checked (n:=27) (by decide +kernel)

end Research6969.EarlyJoinExtendedBills
end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinExtendedBills3. -/
section PackedOriginalSource



set_option Elab.async false

namespace Research6969.EarlyJoinExtendedBills
open JointLedger
open Checkpoint.MidJoinStockWords.Rates
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem bill10 : ∀ i j : Fin 28, i.val+j.val≤27 →
    Pass EarlyJoinBooks.primary10 EarlyJoinBooks.rescue10 (seedWeight 133482 10)
      (ordWeight 133482 1) 274779277239088019 i.val j.val := by
  rw [show seedWeight 133482 10 = 3894007 by (rw [speedSeedWeight_np0]; decide +kernel), show ordWeight 133482 1 = 389408 by (rw [speedOrdWeight_np0]; decide +kernel)]
  exact GradeTable.checked (n:=27) (by decide +kernel)

theorem bill11 : ∀ i j : Fin 29, i.val+j.val≤28 →
    Pass EarlyJoinBooks.primary11 EarlyJoinBooks.rescue11 (seedWeight 133482 11)
      (ordWeight 133482 1) 274779277239088019 i.val j.val := by
  rw [show seedWeight 133482 11 = 4283407 by (rw [speedSeedWeight_np0]; decide +kernel), show ordWeight 133482 1 = 389408 by (rw [speedOrdWeight_np0]; decide +kernel)]
  exact GradeTable.checked (n:=28) (by decide +kernel)

theorem bill12 : ∀ i j : Fin 29, i.val+j.val≤28 →
    Pass EarlyJoinBooks.primary12 EarlyJoinBooks.rescue12 (seedWeight 133482 12)
      (ordWeight 133482 1) 274779277239088019 i.val j.val := by
  rw [show seedWeight 133482 12 = 4672807 by (rw [speedSeedWeight_np0]; decide +kernel), show ordWeight 133482 1 = 389408 by (rw [speedOrdWeight_np0]; decide +kernel)]
  exact GradeTable.checked (n:=28) (by decide +kernel)

end Research6969.EarlyJoinExtendedBills
end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinExtendedBills4. -/
section PackedOriginalSource



set_option Elab.async false

namespace Research6969.EarlyJoinExtendedBills
open JointLedger
open Checkpoint.MidJoinStockWords.Rates
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem bill13 : ∀ i j : Fin 30, i.val+j.val≤29 →
    Pass EarlyJoinBooks.primary13 EarlyJoinBooks.rescue13 (seedWeight 133482 13)
      (ordWeight 133482 1) 274779277239088019 i.val j.val := by
  rw [show seedWeight 133482 13 = 5062208 by (rw [speedSeedWeight_np0]; decide +kernel), show ordWeight 133482 1 = 389408 by (rw [speedOrdWeight_np0]; decide +kernel)]
  exact GradeTable.checked (n:=29) (by decide +kernel)

theorem bill14 : ∀ i j : Fin 31, i.val+j.val≤30 →
    Pass EarlyJoinBooks.primary14 EarlyJoinBooks.rescue14 (seedWeight 133482 14)
      (ordWeight 133482 1) 274779277239088019 i.val j.val := by
  rw [show seedWeight 133482 14 = 5451608 by (rw [speedSeedWeight_np0]; decide +kernel), show ordWeight 133482 1 = 389408 by (rw [speedOrdWeight_np0]; decide +kernel)]
  exact GradeTable.checked (n:=30) (by decide +kernel)

theorem bill15 : ∀ i j : Fin 31, i.val+j.val≤30 →
    Pass EarlyJoinBooks.primary15 EarlyJoinBooks.rescue15 (seedWeight 133482 15)
      (ordWeight 133482 1) 274779277239088019 i.val j.val := by
  rw [show seedWeight 133482 15 = 5841008 by (rw [speedSeedWeight_np0]; decide +kernel), show ordWeight 133482 1 = 389408 by (rw [speedOrdWeight_np0]; decide +kernel)]
  exact GradeTable.checked (n:=30) (by decide +kernel)

end Research6969.EarlyJoinExtendedBills
end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinExtendedBills5. -/
section PackedOriginalSource



set_option Elab.async false

namespace Research6969.EarlyJoinExtendedBills
open JointLedger
open Checkpoint.MidJoinStockWords.Rates
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem bill16 : ∀ i j : Fin 32, i.val+j.val≤31 →
    Pass EarlyJoinBooks.primary16 EarlyJoinBooks.rescue16 (seedWeight 133482 16)
      (ordWeight 133482 1) 274779277239088019 i.val j.val := by
  rw [show seedWeight 133482 16 = 6230408 by (rw [speedSeedWeight_np0]; decide +kernel), show ordWeight 133482 1 = 389408 by (rw [speedOrdWeight_np0]; decide +kernel)]
  exact GradeTable.checked (n:=31) (by decide +kernel)

theorem bill17 : ∀ i j : Fin 32, i.val+j.val≤31 →
    Pass EarlyJoinBooks.primary17 EarlyJoinBooks.rescue17 (seedWeight 133482 17)
      (ordWeight 133482 1) 274779277239088019 i.val j.val := by
  rw [show seedWeight 133482 17 = 6619809 by (rw [speedSeedWeight_np0]; decide +kernel), show ordWeight 133482 1 = 389408 by (rw [speedOrdWeight_np0]; decide +kernel)]
  exact GradeTable.checked (n:=31) (by decide +kernel)

theorem bill18 : ∀ i j : Fin 33, i.val+j.val≤32 →
    Pass EarlyJoinBooks.primary18 EarlyJoinBooks.rescue18 (seedWeight 133482 18)
      (ordWeight 133482 1) 274779277239088019 i.val j.val := by
  rw [show seedWeight 133482 18 = 7009209 by (rw [speedSeedWeight_np0]; decide +kernel), show ordWeight 133482 1 = 389408 by (rw [speedOrdWeight_np0]; decide +kernel)]
  exact GradeTable.checked (n:=32) (by decide +kernel)

end Research6969.EarlyJoinExtendedBills
end PackedOriginalSource

end Merged_CP_Batch_EarlyJoinExtendedBills0_ef37eaa8fde56f14

-- merge9 module CP_Batch_EarlyJoinNormalPower0_6406370027b2826d
section Merged_CP_Batch_EarlyJoinNormalPower0_6406370027b2826d

/- Transported from Checkpoint.EarlyJoinNormalPower0. -/
section PackedOriginalSource


set_option Elab.async false

namespace Research6969.EarlyJoinPowerReceipts
open Checkpoint.MidJoinStockWindow
open Checkpoint.EarlyJoinPower.PowerExclusion Checkpoint.EarlyJoinPower.PowerSheets
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem power0 : Cover (Positive (entry 22 2 7 1025 257319)) 2411 2334 [2411] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power1 : Cover (Positive (entry 22 3 6 1025 385979)) 2411 2334 [2411] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power2 : Cover (Positive (entry 22 3 6 2049 385979)) 2411 2334 [2411] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power3 : Cover (Positive (entry 22 3 6 4097 385979)) 2411 2334 [2411] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power4 : Cover (Positive (entry 22 4 5 1025 514639)) 2411 2334 [2411] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power5 : Cover (Positive (entry 22 4 5 2049 514639)) 2411 2334 [2411] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power6 : Cover (Positive (entry 22 4 5 4097 514639)) 2411 2334 [2411] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power7 : Cover (Positive (entry 22 4 5 8193 514639)) 2411 2334 [2411] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power8 : Cover (Positive (entry 22 4 5 32769 514639)) 2411 2334 [2411] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power9 : Cover (Positive (entry 22 5 4 1537 643299)) 2411 2334 [2411] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power10 : Cover (Positive (entry 22 5 4 2049 643299)) 2411 2334 [2411] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power11 : Cover (Positive (entry 22 5 4 4097 643299)) 2411 2334 [2411] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power12 : Cover (Positive (entry 22 5 4 8193 643299)) 2411 2334 [2411] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power13 : Cover (Positive (entry 22 5 4 32769 643299)) 2411 2334 [2411] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power14 : Cover (Positive (entry 22 6 3 1537 771959)) 2411 2334 [2411] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power15 : Cover (Positive (entry 22 6 3 2049 771959)) 2411 2334 [2411] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

end Research6969.EarlyJoinPowerReceipts
end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinNormalPower1. -/
section PackedOriginalSource


set_option Elab.async false

namespace Research6969.EarlyJoinPowerReceipts
open Checkpoint.MidJoinStockWindow
open Checkpoint.EarlyJoinPower.PowerExclusion Checkpoint.EarlyJoinPower.PowerSheets
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem power16 : Cover (Positive (entry 22 6 3 4097 771959)) 2411 2334 [2411] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power17 : Cover (Positive (entry 22 6 3 8193 771959)) 2411 2334 [2411] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power18 : Cover (Positive (entry 22 6 3 32769 771959)) 2411 2334 [2411] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power19 : Cover (Positive (entry 23 3 6 1025 385979)) 2411 2334 [2411] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power20 : Cover (Positive (entry 23 3 6 2049 385979)) 2411 2334 [2411] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power21 : Cover (Positive (entry 23 4 5 1025 514639)) 2411 2334 [2411] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power22 : Cover (Positive (entry 23 4 5 2049 514639)) 2411 2334 [2411] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power23 : Cover (Positive (entry 23 4 5 4097 514639)) 2411 2334 [2411] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power24 : Cover (Positive (entry 23 4 5 8193 514639)) 2411 2334 [2411] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power25 : Cover (Positive (entry 23 4 5 32769 514639)) 2411 2334 [2411] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power26 : Cover (Positive (entry 23 5 4 1025 643299)) 2411 2334 [2411] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power27 : Cover (Positive (entry 23 5 4 2049 643299)) 2411 2334 [2411] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power28 : Cover (Positive (entry 23 5 4 4097 643299)) 2411 2334 [2411] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power29 : Cover (Positive (entry 23 5 4 8193 643299)) 2411 2334 [2411] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power30 : Cover (Positive (entry 23 5 4 32769 643299)) 2411 2334 [2411] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power31 : Cover (Positive (entry 23 6 3 1025 771959)) 2411 2334 [2411] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

end Research6969.EarlyJoinPowerReceipts
end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinNormalPower2. -/
section PackedOriginalSource


set_option Elab.async false

namespace Research6969.EarlyJoinPowerReceipts
open Checkpoint.MidJoinStockWindow
open Checkpoint.EarlyJoinPower.PowerExclusion Checkpoint.EarlyJoinPower.PowerSheets
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem power32 : Cover (Positive (entry 23 6 3 2049 771959)) 2411 2334 [2411] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power33 : Cover (Positive (entry 23 6 3 4097 771959)) 2411 2334 [2411] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power34 : Cover (Positive (entry 23 6 3 8193 771959)) 2411 2334 [2411] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power35 : Cover (Positive (entry 23 6 3 32769 771959)) 2411 2334 [2411] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power36 : Cover (Positive (entry 25 3 6 513 385979)) 2411 2334 [2411] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power37 : Cover (Positive (entry 25 4 5 513 514639)) 2411 2334 [2411] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power38 : Cover (Positive (entry 25 4 5 1025 514639)) 2411 2334 [2411] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power39 : Cover (Positive (entry 25 5 4 513 643299)) 2411 2334 [2411] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power40 : Cover (Positive (entry 25 5 4 1025 643299)) 2411 2334 [2411] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power41 : Cover (Positive (entry 25 5 4 2049 643299)) 2411 2334 [2411] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power43 : Cover (Positive (entry 28 4 5 513 514639)) 2411 2334 [2411] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power45 : Cover (Positive (entry 33 4 5 129 514639)) 2411 2334 [2411] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power46 : Cover (Positive (entry 50 3 7 40 385979)) 2411 2334 [2411] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power47 : Cover (Positive (entry 50 3 7 41 385979)) 2411 2334 [2411] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power48 : Cover (Positive (entry 50 3 7 49 385979)) 2411 2334 [2411] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

theorem power49 : Cover (Positive (entry 50 3 7 65 385979)) 2411 2334 [2411] :=
  ⟨by decide,by decide,by decide +kernel,rfl⟩

end Research6969.EarlyJoinPowerReceipts
end PackedOriginalSource

end Merged_CP_Batch_EarlyJoinNormalPower0_6406370027b2826d

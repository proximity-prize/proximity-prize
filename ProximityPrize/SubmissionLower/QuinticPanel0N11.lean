import ProximityPrize.SubmissionLower.QuinticKinetics
import ProximityPrize.SubmissionLower.QuinticPanel3N2
import ProximityPrize.SubmissionLower.QuinticPanel0N5
import ProximityPrize.SubmissionLower.QuinticPanel0N15
import ProximityPrize.SubmissionLower.QuinticPanel1N0
import ProximityPrize.SubmissionLower.RevisedCeiling
import ProximityPrize.SubmissionLower.QuinticPanel3N1
import ProximityPrize.SubmissionLower.QuinticCut2N1
import ProximityPrize.SubmissionLower.QuinticPanel0N4

set_option linter.all false
set_option Elab.async false



section UnitQuinticSequence
set_option autoImplicit false
set_option maxHeartbeats 34000000
set_option maxRecDepth 26000
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Certificate.Data
def record0 (_ : Bin) : Docket := record4_0
def record1 (i : Bin) : Docket :=
  if i.lo = 2500 then record1_1 else
  if i.lo = 3700 then record1_2 else
  if i.lo = 4500 then record1_3 else
  if i.lo = 5000 then record1_4 else
  if i.lo = 5400 then record1_5 else
  if i.lo = 5700 then record1_6 else
  if i.lo = 6000 then record1_7 else
  if i.lo = 6300 then record1_8 else
  if i.lo = 6600 then record1_9 else
  if i.lo = 6900 then record1_10 else
  if i.lo = 7200 then record1_11 else
  if i.lo = 7500 then record1_12 else
  record1_0
def record2 (i : Bin) : Docket :=
  if i.lo = 2500 then record2_1 else
  if i.lo = 3700 then record2_2 else
  if i.lo = 4500 then record2_3 else
  if i.lo = 5000 then record2_4 else
  if i.lo = 5400 then record2_5 else
  if i.lo = 5700 then record2_6 else
  if i.lo = 6000 then record2_7 else
  if i.lo = 6300 then record2_8 else
  if i.lo = 6600 then record2_9 else
  if i.lo = 6900 then record2_10 else
  record2_0
def record3 (i : Bin) : Docket :=
  if i.lo = 2500 then record3_1 else
  if i.lo = 3700 then record3_2 else
  if i.lo = 4500 then record3_3 else
  if i.lo = 5000 then record3_4 else
  if i.lo = 5400 then record3_5 else
  if i.lo = 5700 then record3_6 else
  if i.lo = 6000 then record3_7 else
  if i.lo = 6300 then record3_8 else
  if i.lo = 6600 then record3_9 else
  if i.lo = 6900 then record3_10 else
  if i.lo = 7200 then record3_11 else
  if i.lo = 7500 then record3_12 else
  record3_0
def record4 (_ : Bin) : Docket := record4_0
def book72 (k : ℕ) := match k with
  | 0 => record0
  | 1 => record1
  | 2 => record2
  | 3 => record3
  | _ => record4
theorem ordered0 : ∀ i ∈ Settlement.lane 0, (book72 0 i).ok 0 11912438 i Interval.bill0 = true :=
  by simp [Settlement.lane]
theorem ordered1 : ∀ i ∈ Settlement.lane 1, (book72 1 i).ok 1 12176043 i Interval.bill1 = true :=
  Docket.push (k:=1) (M:=12176043) (D:=Interval.bill1) (y:=book72 1) (i:=b1_0) aligned1_0 <|
  Docket.push (k:=1) (M:=12176043) (D:=Interval.bill1) (y:=book72 1) (i:=b1_1) aligned1_1 <|
  Docket.push (k:=1) (M:=12176043) (D:=Interval.bill1) (y:=book72 1) (i:=b1_2) aligned1_2 <|
  Docket.push (k:=1) (M:=12176043) (D:=Interval.bill1) (y:=book72 1) (i:=b1_3) aligned1_3 <|
  Docket.push (k:=1) (M:=12176043) (D:=Interval.bill1) (y:=book72 1) (i:=b1_4) aligned1_4 <|
  Docket.push (k:=1) (M:=12176043) (D:=Interval.bill1) (y:=book72 1) (i:=b1_5) aligned1_5 <|
  Docket.push (k:=1) (M:=12176043) (D:=Interval.bill1) (y:=book72 1) (i:=b1_6) aligned1_6 <|
  Docket.push (k:=1) (M:=12176043) (D:=Interval.bill1) (y:=book72 1) (i:=b1_7) aligned1_7 <|
  Docket.push (k:=1) (M:=12176043) (D:=Interval.bill1) (y:=book72 1) (i:=b1_8) aligned1_8 <|
  Docket.push (k:=1) (M:=12176043) (D:=Interval.bill1) (y:=book72 1) (i:=b1_9) aligned1_9 <|
  Docket.push (k:=1) (M:=12176043) (D:=Interval.bill1) (y:=book72 1) (i:=b1_10) aligned1_10 <|
  Docket.push (k:=1) (M:=12176043) (D:=Interval.bill1) (y:=book72 1) (i:=b1_11) aligned1_11 <|
  Docket.push (k:=1) (M:=12176043) (D:=Interval.bill1) (y:=book72 1) (i:=b1_12) aligned1_12 <|
  (by simp)
theorem ordered2 : ∀ i ∈ Settlement.lane 2, (book72 2 i).ok 2 12559854 i Interval.bill2 = true :=
  Docket.push (k:=2) (M:=12559854) (D:=Interval.bill2) (y:=book72 2) (i:=b2_0) aligned2_0 <|
  Docket.push (k:=2) (M:=12559854) (D:=Interval.bill2) (y:=book72 2) (i:=b2_1) aligned2_1 <|
  Docket.push (k:=2) (M:=12559854) (D:=Interval.bill2) (y:=book72 2) (i:=b2_2) aligned2_2 <|
  Docket.push (k:=2) (M:=12559854) (D:=Interval.bill2) (y:=book72 2) (i:=b2_3) aligned2_3 <|
  Docket.push (k:=2) (M:=12559854) (D:=Interval.bill2) (y:=book72 2) (i:=b2_4) aligned2_4 <|
  Docket.push (k:=2) (M:=12559854) (D:=Interval.bill2) (y:=book72 2) (i:=b2_5) aligned2_5 <|
  Docket.push (k:=2) (M:=12559854) (D:=Interval.bill2) (y:=book72 2) (i:=b2_6) aligned2_6 <|
  Docket.push (k:=2) (M:=12559854) (D:=Interval.bill2) (y:=book72 2) (i:=b2_7) aligned2_7 <|
  Docket.push (k:=2) (M:=12559854) (D:=Interval.bill2) (y:=book72 2) (i:=b2_8) aligned2_8 <|
  Docket.push (k:=2) (M:=12559854) (D:=Interval.bill2) (y:=book72 2) (i:=b2_9) aligned2_9 <|
  Docket.push (k:=2) (M:=12559854) (D:=Interval.bill2) (y:=book72 2) (i:=b2_10) aligned2_10 <|
  (by simp)
theorem ordered3 : ∀ i ∈ Settlement.lane 3, (book72 3 i).ok 3 12087628 i Interval.bill3 = true :=
  Docket.push (k:=3) (M:=12087628) (D:=Interval.bill3) (y:=book72 3) (i:=b3_0) aligned3_0 <|
  Docket.push (k:=3) (M:=12087628) (D:=Interval.bill3) (y:=book72 3) (i:=b3_1) aligned3_1 <|
  Docket.push (k:=3) (M:=12087628) (D:=Interval.bill3) (y:=book72 3) (i:=b3_2) aligned3_2 <|
  Docket.push (k:=3) (M:=12087628) (D:=Interval.bill3) (y:=book72 3) (i:=b3_3) aligned3_3 <|
  Docket.push (k:=3) (M:=12087628) (D:=Interval.bill3) (y:=book72 3) (i:=b3_4) aligned3_4 <|
  Docket.push (k:=3) (M:=12087628) (D:=Interval.bill3) (y:=book72 3) (i:=b3_5) aligned3_5 <|
  Docket.push (k:=3) (M:=12087628) (D:=Interval.bill3) (y:=book72 3) (i:=b3_6) aligned3_6 <|
  Docket.push (k:=3) (M:=12087628) (D:=Interval.bill3) (y:=book72 3) (i:=b3_7) aligned3_7 <|
  Docket.push (k:=3) (M:=12087628) (D:=Interval.bill3) (y:=book72 3) (i:=b3_8) aligned3_8 <|
  Docket.push (k:=3) (M:=12087628) (D:=Interval.bill3) (y:=book72 3) (i:=b3_9) aligned3_9 <|
  Docket.push (k:=3) (M:=12087628) (D:=Interval.bill3) (y:=book72 3) (i:=b3_10) aligned3_10 <|
  Docket.push (k:=3) (M:=12087628) (D:=Interval.bill3) (y:=book72 3) (i:=b3_11) aligned3_11 <|
  Docket.push (k:=3) (M:=12087628) (D:=Interval.bill3) (y:=book72 3) (i:=b3_12) aligned3_12 <|
  (by simp)
theorem ordered4 : ∀ i ∈ Settlement.lane 4, (book72 4 i).ok 4 13747660 i Interval.bill4 = true :=
  Docket.push (k:=4) (M:=13747660) (D:=Interval.bill4) (y:=book72 4) (i:=b4_0) aligned4_0 <|
  (by simp [lane4])
end Iris71.Certificate.Corridor.Auction
end UnitQuinticSequence

section UnitQuinticBooklet
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 36000
namespace Iris71.Certificate.Corridor.Auction
theorem schedule0 : WindowRows.Scheduled 0 11912438 Interval.bill0 (Settlement.lane 0) :=
  WindowRows.empty

theorem schedule1 : WindowRows.Scheduled 1 12176043 Interval.bill1 (Settlement.lane 1) :=
  WindowRows.cons spot1_0 <|
  WindowRows.cons spot1_1 <|
  WindowRows.cons spot1_2 <|
  WindowRows.cons spot1_3 <|
  WindowRows.cons spot1_4 <|
  WindowRows.cons spot1_5 <|
  WindowRows.cons spot1_6 <|
  WindowRows.cons spot1_7 <|
  WindowRows.cons spot1_8 <|
  WindowRows.cons spot1_9 <|
  WindowRows.cons spot1_10 <|
  WindowRows.cons spot1_11 <|
  WindowRows.cons spot1_12 <|
  WindowRows.empty

theorem schedule2 : WindowRows.Scheduled 2 12559854 Interval.bill2 (Settlement.lane 2) :=
  WindowRows.cons spot2_0 <|
  WindowRows.cons spot2_1 <|
  WindowRows.cons spot2_2 <|
  WindowRows.cons spot2_3 <|
  WindowRows.cons spot2_4 <|
  WindowRows.cons spot2_5 <|
  WindowRows.cons spot2_6 <|
  WindowRows.cons spot2_7 <|
  WindowRows.cons spot2_8 <|
  WindowRows.cons spot2_9 <|
  WindowRows.cons spot2_10 <|
  WindowRows.empty

theorem schedule3 : WindowRows.Scheduled 3 12087628 Interval.bill3 (Settlement.lane 3) :=
  WindowRows.cons spot3_0 <|
  WindowRows.cons spot3_1 <|
  WindowRows.cons spot3_2 <|
  WindowRows.cons spot3_3 <|
  WindowRows.cons spot3_4 <|
  WindowRows.cons spot3_5 <|
  WindowRows.cons spot3_6 <|
  WindowRows.cons spot3_7 <|
  WindowRows.cons spot3_8 <|
  WindowRows.cons spot3_9 <|
  WindowRows.cons spot3_10 <|
  WindowRows.cons spot3_11 <|
  WindowRows.cons spot3_12 <|
  WindowRows.empty

theorem schedule4 : WindowRows.Scheduled 4 13747660 Interval.bill4 (Settlement.lane 4) :=
  WindowRows.cons spot4_0 <|
  WindowRows.empty
end Iris71.Certificate.Corridor.Auction
end UnitQuinticBooklet

import ProximityPrize.SubmissionLower.QuinticCut1N0
import ProximityPrize.SubmissionLower.QuinticCut1N1
import ProximityPrize.SubmissionLower.QuinticCut1N2
import ProximityPrize.SubmissionLower.QuinticCut2N0
import ProximityPrize.SubmissionLower.QuinticCut2N1
import ProximityPrize.SubmissionLower.QuinticCut3N0
import ProximityPrize.SubmissionLower.QuinticCut3N1
import ProximityPrize.SubmissionLower.QuinticCut3N2
import ProximityPrize.SubmissionLower.QuinticCut4N0
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 34000000
set_option maxRecDepth 26000
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Certificate.Data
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
  | 0 => record1
  | 1 => record1
  | 2 => record2
  | 3 => record3
  | _ => record4
theorem ordered0 : ∀ i ∈ Settlement.lane 0, (book72 0 i).ok 0 11912438 i Interval.bill0 = true :=
  fun _ h => by simp [Settlement.lane] at h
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
theorem ordered3 : ∀ i ∈ Settlement.lane 3, (book72 3 i).ok 3 12096628 i Interval.bill3 = true :=
  Docket.push (k:=3) (M:=12096628) (D:=Interval.bill3) (y:=book72 3) (i:=b3_0) aligned3_0 <|
  Docket.push (k:=3) (M:=12096628) (D:=Interval.bill3) (y:=book72 3) (i:=b3_1) aligned3_1 <|
  Docket.push (k:=3) (M:=12096628) (D:=Interval.bill3) (y:=book72 3) (i:=b3_2) aligned3_2 <|
  Docket.push (k:=3) (M:=12096628) (D:=Interval.bill3) (y:=book72 3) (i:=b3_3) aligned3_3 <|
  Docket.push (k:=3) (M:=12096628) (D:=Interval.bill3) (y:=book72 3) (i:=b3_4) aligned3_4 <|
  Docket.push (k:=3) (M:=12096628) (D:=Interval.bill3) (y:=book72 3) (i:=b3_5) aligned3_5 <|
  Docket.push (k:=3) (M:=12096628) (D:=Interval.bill3) (y:=book72 3) (i:=b3_6) aligned3_6 <|
  Docket.push (k:=3) (M:=12096628) (D:=Interval.bill3) (y:=book72 3) (i:=b3_7) aligned3_7 <|
  Docket.push (k:=3) (M:=12096628) (D:=Interval.bill3) (y:=book72 3) (i:=b3_8) aligned3_8 <|
  Docket.push (k:=3) (M:=12096628) (D:=Interval.bill3) (y:=book72 3) (i:=b3_9) aligned3_9 <|
  Docket.push (k:=3) (M:=12096628) (D:=Interval.bill3) (y:=book72 3) (i:=b3_10) aligned3_10 <|
  Docket.push (k:=3) (M:=12096628) (D:=Interval.bill3) (y:=book72 3) (i:=b3_11) aligned3_11 <|
  Docket.push (k:=3) (M:=12096628) (D:=Interval.bill3) (y:=book72 3) (i:=b3_12) aligned3_12 <|
  (by simp)
theorem ordered4 : ∀ i ∈ Settlement.lane 4, (book72 4 i).ok 4 13706000 i Interval.bill4 = true :=
  Docket.push (k:=4) (M:=13706000) (D:=Interval.bill4) (y:=book72 4) (i:=b4_0) aligned4_0 <|
  (by simp [lane4])
end Iris71.Certificate.Corridor.Auction

import ProximityPrize.SubmissionLower.QuinticCut0N0
import ProximityPrize.SubmissionLower.QuinticCut0N1
import ProximityPrize.SubmissionLower.QuinticCut0N10
import ProximityPrize.SubmissionLower.QuinticCut0N2
import ProximityPrize.SubmissionLower.QuinticCut0N3
import ProximityPrize.SubmissionLower.QuinticCut0N4
import ProximityPrize.SubmissionLower.QuinticCut0N5
import ProximityPrize.SubmissionLower.QuinticCut0N6
import ProximityPrize.SubmissionLower.QuinticCut0N7
import ProximityPrize.SubmissionLower.QuinticCut0N8
import ProximityPrize.SubmissionLower.QuinticCut0N9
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
def record0 (i : Bin) : Docket :=
  if i.lo = 1900 then record0_1 else
  if i.lo = 3000 then record0_2 else
  if i.lo = 3900 then record0_3 else
  if i.lo = 4500 then record0_4 else
  if i.lo = 4830 then record0_5 else
  if i.lo = 5080 then record0_6 else
  if i.lo = 5250 then record0_7 else
  if i.lo = 5380 then record0_8 else
  if i.lo = 5480 then record0_9 else
  if i.lo = 5570 then record0_10 else
  if i.lo = 5650 then record0_11 else
  if i.lo = 5720 then record0_12 else
  if i.lo = 5780 then record0_13 else
  if i.lo = 5830 then record0_14 else
  if i.lo = 5870 then record0_15 else
  if i.lo = 5910 then record0_16 else
  if i.lo = 5940 then record0_17 else
  if i.lo = 5970 then record0_18 else
  if i.lo = 5987 then record0_19 else
  if i.lo = 6004 then record0_20 else
  if i.lo = 6021 then record0_21 else
  if i.lo = 6038 then record0_22 else
  if i.lo = 6055 then record0_23 else
  if i.lo = 6072 then record0_24 else
  if i.lo = 6089 then record0_25 else
  if i.lo = 6106 then record0_26 else
  if i.lo = 6123 then record0_27 else
  if i.lo = 6140 then record0_28 else
  if i.lo = 6160 then record0_29 else
  if i.lo = 6190 then record0_30 else
  if i.lo = 6220 then record0_31 else
  if i.lo = 6250 then record0_32 else
  if i.lo = 6280 then record0_33 else
  if i.lo = 6300 then record0_34 else
  if i.lo = 6320 then record0_35 else
  if i.lo = 6340 then record0_36 else
  if i.lo = 6360 then record0_37 else
  if i.lo = 6380 then record0_38 else
  if i.lo = 6400 then record0_39 else
  if i.lo = 6420 then record0_40 else
  if i.lo = 6440 then record0_41 else
  if i.lo = 6460 then record0_42 else
  if i.lo = 6480 then record0_43 else
  if i.lo = 6500 then record0_44 else
  if i.lo = 6520 then record0_45 else
  if i.lo = 6545 then record0_46 else
  if i.lo = 6570 then record0_47 else
  if i.lo = 6600 then record0_48 else
  if i.lo = 6630 then record0_49 else
  if i.lo = 6660 then record0_50 else
  if i.lo = 6700 then record0_51 else
  if i.lo = 6760 then record0_52 else
  if i.lo = 6820 then record0_53 else
  if i.lo = 6880 then record0_54 else
  if i.lo = 6920 then record0_55 else
  if i.lo = 6960 then record0_56 else
  if i.lo = 7000 then record0_57 else
  if i.lo = 7100 then record0_58 else
  if i.lo = 7250 then record0_59 else
  if i.lo = 7500 then record0_60 else
  if i.lo = 7800 then record0_61 else
  record0_0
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
def record4 (i : Bin) : Docket :=
  if i.lo = 2000 then record4_1 else
  if i.lo = 3500 then record4_2 else
  if i.lo = 4400 then record4_3 else
  if i.lo = 4850 then record4_4 else
  record4_0
def book72 (k : ℕ) := match k with
  | 0 => record0
  | 1 => record1
  | 2 => record2
  | 3 => record3
  | _ => record4
theorem ordered0 : ∀ i ∈ Settlement.lane 0, (book72 0 i).ok 0 11912438 i Interval.bill0 = true :=
  Docket.push (k:=0) (M:=11912438) (D:=Interval.bill0) (y:=book72 0) (i:=b0_0) aligned0_0 <|
  Docket.push (k:=0) (M:=11912438) (D:=Interval.bill0) (y:=book72 0) (i:=b0_1) aligned0_1 <|
  Docket.push (k:=0) (M:=11912438) (D:=Interval.bill0) (y:=book72 0) (i:=b0_2) aligned0_2 <|
  Docket.push (k:=0) (M:=11912438) (D:=Interval.bill0) (y:=book72 0) (i:=b0_3) aligned0_3 <|
  Docket.push (k:=0) (M:=11912438) (D:=Interval.bill0) (y:=book72 0) (i:=b0_4) aligned0_4 <|
  Docket.push (k:=0) (M:=11912438) (D:=Interval.bill0) (y:=book72 0) (i:=b0_5) aligned0_5 <|
  Docket.push (k:=0) (M:=11912438) (D:=Interval.bill0) (y:=book72 0) (i:=b0_6) aligned0_6 <|
  Docket.push (k:=0) (M:=11912438) (D:=Interval.bill0) (y:=book72 0) (i:=b0_7) aligned0_7 <|
  Docket.push (k:=0) (M:=11912438) (D:=Interval.bill0) (y:=book72 0) (i:=b0_8) aligned0_8 <|
  Docket.push (k:=0) (M:=11912438) (D:=Interval.bill0) (y:=book72 0) (i:=b0_9) aligned0_9 <|
  Docket.push (k:=0) (M:=11912438) (D:=Interval.bill0) (y:=book72 0) (i:=b0_10) aligned0_10 <|
  Docket.push (k:=0) (M:=11912438) (D:=Interval.bill0) (y:=book72 0) (i:=b0_11) aligned0_11 <|
  Docket.push (k:=0) (M:=11912438) (D:=Interval.bill0) (y:=book72 0) (i:=b0_12) aligned0_12 <|
  Docket.push (k:=0) (M:=11912438) (D:=Interval.bill0) (y:=book72 0) (i:=b0_13) aligned0_13 <|
  Docket.push (k:=0) (M:=11912438) (D:=Interval.bill0) (y:=book72 0) (i:=b0_14) aligned0_14 <|
  Docket.push (k:=0) (M:=11912438) (D:=Interval.bill0) (y:=book72 0) (i:=b0_15) aligned0_15 <|
  Docket.push (k:=0) (M:=11912438) (D:=Interval.bill0) (y:=book72 0) (i:=b0_16) aligned0_16 <|
  Docket.push (k:=0) (M:=11912438) (D:=Interval.bill0) (y:=book72 0) (i:=b0_17) aligned0_17 <|
  Docket.push (k:=0) (M:=11912438) (D:=Interval.bill0) (y:=book72 0) (i:=b0_18) aligned0_18 <|
  Docket.push (k:=0) (M:=11912438) (D:=Interval.bill0) (y:=book72 0) (i:=b0_19) aligned0_19 <|
  Docket.push (k:=0) (M:=11912438) (D:=Interval.bill0) (y:=book72 0) (i:=b0_20) aligned0_20 <|
  Docket.push (k:=0) (M:=11912438) (D:=Interval.bill0) (y:=book72 0) (i:=b0_21) aligned0_21 <|
  Docket.push (k:=0) (M:=11912438) (D:=Interval.bill0) (y:=book72 0) (i:=b0_22) aligned0_22 <|
  Docket.push (k:=0) (M:=11912438) (D:=Interval.bill0) (y:=book72 0) (i:=b0_23) aligned0_23 <|
  Docket.push (k:=0) (M:=11912438) (D:=Interval.bill0) (y:=book72 0) (i:=b0_24) aligned0_24 <|
  Docket.push (k:=0) (M:=11912438) (D:=Interval.bill0) (y:=book72 0) (i:=b0_25) aligned0_25 <|
  Docket.push (k:=0) (M:=11912438) (D:=Interval.bill0) (y:=book72 0) (i:=b0_26) aligned0_26 <|
  Docket.push (k:=0) (M:=11912438) (D:=Interval.bill0) (y:=book72 0) (i:=b0_27) aligned0_27 <|
  Docket.push (k:=0) (M:=11912438) (D:=Interval.bill0) (y:=book72 0) (i:=b0_28) aligned0_28 <|
  Docket.push (k:=0) (M:=11912438) (D:=Interval.bill0) (y:=book72 0) (i:=b0_29) aligned0_29 <|
  Docket.push (k:=0) (M:=11912438) (D:=Interval.bill0) (y:=book72 0) (i:=b0_30) aligned0_30 <|
  Docket.push (k:=0) (M:=11912438) (D:=Interval.bill0) (y:=book72 0) (i:=b0_31) aligned0_31 <|
  Docket.push (k:=0) (M:=11912438) (D:=Interval.bill0) (y:=book72 0) (i:=b0_32) aligned0_32 <|
  Docket.push (k:=0) (M:=11912438) (D:=Interval.bill0) (y:=book72 0) (i:=b0_33) aligned0_33 <|
  Docket.push (k:=0) (M:=11912438) (D:=Interval.bill0) (y:=book72 0) (i:=b0_34) aligned0_34 <|
  Docket.push (k:=0) (M:=11912438) (D:=Interval.bill0) (y:=book72 0) (i:=b0_35) aligned0_35 <|
  Docket.push (k:=0) (M:=11912438) (D:=Interval.bill0) (y:=book72 0) (i:=b0_36) aligned0_36 <|
  Docket.push (k:=0) (M:=11912438) (D:=Interval.bill0) (y:=book72 0) (i:=b0_37) aligned0_37 <|
  Docket.push (k:=0) (M:=11912438) (D:=Interval.bill0) (y:=book72 0) (i:=b0_38) aligned0_38 <|
  Docket.push (k:=0) (M:=11912438) (D:=Interval.bill0) (y:=book72 0) (i:=b0_39) aligned0_39 <|
  Docket.push (k:=0) (M:=11912438) (D:=Interval.bill0) (y:=book72 0) (i:=b0_40) aligned0_40 <|
  Docket.push (k:=0) (M:=11912438) (D:=Interval.bill0) (y:=book72 0) (i:=b0_41) aligned0_41 <|
  Docket.push (k:=0) (M:=11912438) (D:=Interval.bill0) (y:=book72 0) (i:=b0_42) aligned0_42 <|
  Docket.push (k:=0) (M:=11912438) (D:=Interval.bill0) (y:=book72 0) (i:=b0_43) aligned0_43 <|
  Docket.push (k:=0) (M:=11912438) (D:=Interval.bill0) (y:=book72 0) (i:=b0_44) aligned0_44 <|
  Docket.push (k:=0) (M:=11912438) (D:=Interval.bill0) (y:=book72 0) (i:=b0_45) aligned0_45 <|
  Docket.push (k:=0) (M:=11912438) (D:=Interval.bill0) (y:=book72 0) (i:=b0_46) aligned0_46 <|
  Docket.push (k:=0) (M:=11912438) (D:=Interval.bill0) (y:=book72 0) (i:=b0_47) aligned0_47 <|
  Docket.push (k:=0) (M:=11912438) (D:=Interval.bill0) (y:=book72 0) (i:=b0_48) aligned0_48 <|
  Docket.push (k:=0) (M:=11912438) (D:=Interval.bill0) (y:=book72 0) (i:=b0_49) aligned0_49 <|
  Docket.push (k:=0) (M:=11912438) (D:=Interval.bill0) (y:=book72 0) (i:=b0_50) aligned0_50 <|
  Docket.push (k:=0) (M:=11912438) (D:=Interval.bill0) (y:=book72 0) (i:=b0_51) aligned0_51 <|
  Docket.push (k:=0) (M:=11912438) (D:=Interval.bill0) (y:=book72 0) (i:=b0_52) aligned0_52 <|
  Docket.push (k:=0) (M:=11912438) (D:=Interval.bill0) (y:=book72 0) (i:=b0_53) aligned0_53 <|
  Docket.push (k:=0) (M:=11912438) (D:=Interval.bill0) (y:=book72 0) (i:=b0_54) aligned0_54 <|
  Docket.push (k:=0) (M:=11912438) (D:=Interval.bill0) (y:=book72 0) (i:=b0_55) aligned0_55 <|
  Docket.push (k:=0) (M:=11912438) (D:=Interval.bill0) (y:=book72 0) (i:=b0_56) aligned0_56 <|
  Docket.push (k:=0) (M:=11912438) (D:=Interval.bill0) (y:=book72 0) (i:=b0_57) aligned0_57 <|
  Docket.push (k:=0) (M:=11912438) (D:=Interval.bill0) (y:=book72 0) (i:=b0_58) aligned0_58 <|
  Docket.push (k:=0) (M:=11912438) (D:=Interval.bill0) (y:=book72 0) (i:=b0_59) aligned0_59 <|
  Docket.push (k:=0) (M:=11912438) (D:=Interval.bill0) (y:=book72 0) (i:=b0_60) aligned0_60 <|
  Docket.push (k:=0) (M:=11912438) (D:=Interval.bill0) (y:=book72 0) (i:=b0_61) aligned0_61 <|
  (by simp)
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
theorem ordered4 : ∀ i ∈ Settlement.lane 4, (book72 4 i).ok 4 13895017 i Interval.bill4 = true :=
  Docket.push (k:=4) (M:=13895017) (D:=Interval.bill4) (y:=book72 4) (i:=b4_0) aligned4_0 <|
  Docket.push (k:=4) (M:=13895017) (D:=Interval.bill4) (y:=book72 4) (i:=b4_1) aligned4_1 <|
  Docket.push (k:=4) (M:=13895017) (D:=Interval.bill4) (y:=book72 4) (i:=b4_2) aligned4_2 <|
  Docket.push (k:=4) (M:=13895017) (D:=Interval.bill4) (y:=book72 4) (i:=b4_3) aligned4_3 <|
  Docket.push (k:=4) (M:=13895017) (D:=Interval.bill4) (y:=book72 4) (i:=b4_4) aligned4_4 <|
  (by simp)
end Iris71.Certificate.Corridor.Auction

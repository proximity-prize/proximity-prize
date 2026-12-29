import ProximityPrize.SubmissionLower.QuinticPanel1N0
import ProximityPrize.SubmissionLower.QuinticPanel1N1
import ProximityPrize.SubmissionLower.QuinticPanel1N2
import ProximityPrize.SubmissionLower.QuinticPanel1N3
import ProximityPrize.SubmissionLower.QuinticPanel1N4
import ProximityPrize.SubmissionLower.QuinticPanel2N0
import ProximityPrize.SubmissionLower.QuinticPanel2N1
import ProximityPrize.SubmissionLower.QuinticPanel2N2
import ProximityPrize.SubmissionLower.QuinticPanel2N3
import ProximityPrize.SubmissionLower.QuinticPanel3N0
import ProximityPrize.SubmissionLower.QuinticPanel3N1
import ProximityPrize.SubmissionLower.QuinticPanel3N2
import ProximityPrize.SubmissionLower.QuinticPanel3N3
import ProximityPrize.SubmissionLower.QuinticPanel3N4
import ProximityPrize.SubmissionLower.QuinticPanel4N0
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 36000
namespace Iris71.Certificate.Corridor.Auction
theorem schedule0 : WindowRows.Scheduled 0 11912438 Interval.bill0 (Settlement.lane 0) :=
  fun _ h => by simp [Settlement.lane] at h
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

theorem schedule4 : WindowRows.Scheduled 4 13706000 Interval.bill4 (Settlement.lane 4) :=
  WindowRows.cons spot4_0 <|
  WindowRows.empty
end Iris71.Certificate.Corridor.Auction

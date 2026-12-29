import ProximityPrize.SubmissionLower.P16BeckPart0
import ProximityPrize.SubmissionLower.P16BeckPart1
import ProximityPrize.SubmissionLower.P16BeckPart2
import ProximityPrize.SubmissionLower.P16BeckPart3
import ProximityPrize.SubmissionLower.P16FirthPart0
import ProximityPrize.SubmissionLower.P16FirthPart1
import ProximityPrize.SubmissionLower.P16FirthPart2
import ProximityPrize.SubmissionLower.P16FirthPart3
import ProximityPrize.SubmissionLower.P16FirthPart4
import ProximityPrize.SubmissionLower.P16GlenPart0
import ProximityPrize.SubmissionLower.P16RillLane
import ProximityPrize.SubmissionLower.P16RiverPart0
import ProximityPrize.SubmissionLower.P16RiverPart1
import ProximityPrize.SubmissionLower.P16RiverPart10
import ProximityPrize.SubmissionLower.P16RiverPart11
import ProximityPrize.SubmissionLower.P16RiverPart12
import ProximityPrize.SubmissionLower.P16RiverPart13
import ProximityPrize.SubmissionLower.P16RiverPart14
import ProximityPrize.SubmissionLower.P16RiverPart15
import ProximityPrize.SubmissionLower.P16RiverPart2
import ProximityPrize.SubmissionLower.P16RiverPart3
import ProximityPrize.SubmissionLower.P16RiverPart4
import ProximityPrize.SubmissionLower.P16RiverPart5
import ProximityPrize.SubmissionLower.P16RiverPart6
import ProximityPrize.SubmissionLower.P16RiverPart7
import ProximityPrize.SubmissionLower.P16RiverPart8
import ProximityPrize.SubmissionLower.P16RiverPart9

set_option linter.all false
set_option Elab.async false

set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace Pine71.Swell
open Bevel
theorem lane5_16 : RillPlan 16 5 := by
  intro r hr hu
  exact (RillLane.plain card_River5_16_0 edge_River5_16_0)

theorem lane5_17 : RillPlan 17 5 := by
  intro r hr hu
  exact (RillLane.plain card_River5_17_0 edge_River5_17_0)

theorem lane5_18 : RillPlan 18 5 := by
  intro r hr hu
  exact (RillLane.plain card_River5_18_0 edge_River5_18_0)

theorem lane5_19 : RillPlan 19 5 := by
  intro r hr hu
  exact (RillLane.plain card_River5_19_0 edge_River5_19_0)

theorem lane6_19 : RillPlan 19 6 := by
  intro r hr hu
  exact (RillLane.plain card_River6_19_0 edge_River6_19_0)

theorem lane6_20 : RillPlan 20 6 := by
  intro r hr hu
  exact (RillLane.plain card_River6_20_0 edge_River6_20_0)

theorem lane6_21 : RillPlan 21 6 := by
  intro r hr hu
  exact (RillLane.plain card_River6_21_0 edge_River6_21_0)

theorem lane6_22 : RillPlan 22 6 := by
  intro r hr hu
  exact (RillLane.plain card_River6_22_0 edge_River6_22_0)

theorem lane7_3 : RillPlan 3 7 := by
  intro r hr hu
  exact (RillLane.plain card_Beck7_3_0 edge_Beck7_3_0)

theorem lane7_4 : RillPlan 4 7 := by
  intro r hr hu
  exact (RillLane.join (RillLane.join (RillLane.join (RillLane.plain card_Firth7_4_0 edge_Firth7_4_0) (RillLane.plain card_Firth7_4_1 edge_Firth7_4_1)) (RillLane.join (RillLane.plain card_Firth7_4_2 edge_Firth7_4_2) (RillLane.plain card_Firth7_4_3 edge_Firth7_4_3))) (RillLane.join (RillLane.join (RillLane.plain card_Firth7_4_4 edge_Firth7_4_4) (RillLane.plain card_Firth7_4_5 edge_Firth7_4_5)) (RillLane.join (RillLane.plain card_Firth7_4_6 edge_Firth7_4_6) (RillLane.join (RillLane.plain card_Firth7_4_7 edge_Firth7_4_7) (RillLane.plain card_Firth7_4_8 edge_Firth7_4_8)))))

theorem lane7_5 : RillPlan 5 7 := by
  intro r hr hu
  exact (RillLane.join (RillLane.join (RillLane.plain card_Firth7_5_0 edge_Firth7_5_0) (RillLane.plain card_Firth7_5_1 edge_Firth7_5_1)) (RillLane.join (RillLane.plain card_Firth7_5_2 edge_Firth7_5_2) (RillLane.join (RillLane.plain card_Firth7_5_3 edge_Firth7_5_3) (RillLane.plain card_Firth7_5_4 edge_Firth7_5_4))))

theorem lane7_21 : RillPlan 21 7 := by
  intro r hr hu
  exact (RillLane.plain card_River7_21_0 edge_River7_21_0)

theorem lane7_22 : RillPlan 22 7 := by
  intro r hr hu
  exact (RillLane.plain card_River7_22_0 edge_River7_22_0)

theorem lane7_23 : RillPlan 23 7 := by
  intro r hr hu
  exact (RillLane.plain card_River7_23_0 edge_River7_23_0)

theorem lane7_24 : RillPlan 24 7 := by
  intro r hr hu
  exact (RillLane.plain card_River7_24_0 edge_River7_24_0)

theorem lane7_25 : RillPlan 25 7 := by
  intro r hr hu
  exact (RillLane.plain card_River7_25_0 edge_River7_25_0)

theorem lane8_3 : RillPlan 3 8 := by
  intro r hr hu
  exact (RillLane.plain card_River8_3_0 edge_River8_3_0)

theorem lane8_4 : RillPlan 4 8 := by
  intro r hr hu
  exact (RillLane.plain card_River8_4_0 edge_River8_4_0)

theorem lane8_5 : RillPlan 5 8 := by
  intro r hr hu
  exact (RillLane.plain card_River8_5_0 edge_River8_5_0)

theorem lane8_6 : RillPlan 6 8 := by
  intro r hr hu
  exact (RillLane.plain card_River8_6_0 edge_River8_6_0)

theorem lane8_7 : RillPlan 7 8 := by
  intro r hr hu
  exact (RillLane.join (RillLane.join (RillLane.join (RillLane.plain card_Firth8_7_0 edge_Firth8_7_0) (RillLane.plain card_Firth8_7_1 edge_Firth8_7_1)) (RillLane.join (RillLane.plain card_Firth8_7_2 edge_Firth8_7_2) (RillLane.plain card_Firth8_7_3 edge_Firth8_7_3))) (RillLane.join (RillLane.join (RillLane.plain card_Firth8_7_4 edge_Firth8_7_4) (RillLane.plain card_Firth8_7_5 edge_Firth8_7_5)) (RillLane.join (RillLane.plain card_Firth8_7_6 edge_Firth8_7_6) (RillLane.join (RillLane.plain card_Firth8_7_7 edge_Firth8_7_7) (RillLane.plain card_Firth8_7_8 edge_Firth8_7_8)))))

theorem lane8_8 : RillPlan 8 8 := by
  intro r hr hu
  exact (RillLane.join (RillLane.join (RillLane.join (RillLane.plain card_Firth8_8_0 edge_Firth8_8_0) (RillLane.plain card_Firth8_8_1 edge_Firth8_8_1)) (RillLane.join (RillLane.plain card_Firth8_8_2 edge_Firth8_8_2) (RillLane.plain card_Firth8_8_3 edge_Firth8_8_3))) (RillLane.join (RillLane.join (RillLane.plain card_Firth8_8_4 edge_Firth8_8_4) (RillLane.plain card_Firth8_8_5 edge_Firth8_8_5)) (RillLane.join (RillLane.plain card_Firth8_8_6 edge_Firth8_8_6) (RillLane.join (RillLane.plain card_Firth8_8_7 edge_Firth8_8_7) (RillLane.plain card_Firth8_8_8 edge_Firth8_8_8)))))

theorem lane8_9 : RillPlan 9 8 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_Beck8_9_0 edge_Beck8_9_0) (RillLane.plain card_Beck8_9_1 edge_Beck8_9_1))

theorem lane8_10 : RillPlan 10 8 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_Firth8_10_0 edge_Firth8_10_0) (RillLane.join (RillLane.plain card_Firth8_10_1 edge_Firth8_10_1) (RillLane.plain card_Firth8_10_2 edge_Firth8_10_2)))

theorem lane8_11 : RillPlan 11 8 := by
  intro r hr hu
  exact (RillLane.join (RillLane.join (RillLane.plain card_Firth8_11_0 edge_Firth8_11_0) (RillLane.plain card_Firth8_11_1 edge_Firth8_11_1)) (RillLane.join (RillLane.plain card_Firth8_11_2 edge_Firth8_11_2) (RillLane.join (RillLane.plain card_Firth8_11_3 edge_Firth8_11_3) (RillLane.plain card_Firth8_11_4 edge_Firth8_11_4))))

theorem lane8_21 : RillPlan 21 8 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_Beck8_21_0 edge_Beck8_21_0) (RillLane.join (RillLane.plain card_Beck8_21_1 edge_Beck8_21_1) (RillLane.plain card_Beck8_21_2 edge_Beck8_21_2)))

theorem lane8_22 : RillPlan 22 8 := by
  intro r hr hu
  exact (RillLane.join (RillLane.join (RillLane.plain card_Beck8_22_0 edge_Beck8_22_0) (RillLane.plain card_Beck8_22_1 edge_Beck8_22_1)) (RillLane.join (RillLane.plain card_Beck8_22_2 edge_Beck8_22_2) (RillLane.plain card_Beck8_22_3 edge_Beck8_22_3)))

theorem lane8_23 : RillPlan 23 8 := by
  intro r hr hu
  exact (RillLane.plain card_River8_23_0 edge_River8_23_0)

theorem lane8_24 : RillPlan 24 8 := by
  intro r hr hu
  exact (RillLane.plain card_River8_24_0 edge_River8_24_0)

theorem lane8_25 : RillPlan 25 8 := by
  intro r hr hu
  exact (RillLane.plain card_River8_25_0 edge_River8_25_0)

theorem lane8_26 : RillPlan 26 8 := by
  intro r hr hu
  exact (RillLane.plain card_River8_26_0 edge_River8_26_0)

theorem lane8_27 : RillPlan 27 8 := by
  intro r hr hu
  exact (RillLane.plain card_River8_27_0 edge_River8_27_0)

theorem lane9_3 : RillPlan 3 9 := by
  intro r hr hu
  exact (RillLane.plain card_River9_3_0 edge_River9_3_0)

theorem lane9_4 : RillPlan 4 9 := by
  intro r hr hu
  exact (RillLane.plain card_River9_4_0 edge_River9_4_0)

theorem lane9_5 : RillPlan 5 9 := by
  intro r hr hu
  exact (RillLane.plain card_River9_5_0 edge_River9_5_0)

theorem lane9_6 : RillPlan 6 9 := by
  intro r hr hu
  exact (RillLane.plain card_River9_6_0 edge_River9_6_0)

theorem lane9_7 : RillPlan 7 9 := by
  intro r hr hu
  exact (RillLane.plain card_River9_7_0 edge_River9_7_0)

theorem lane9_8 : RillPlan 8 9 := by
  intro r hr hu
  exact (RillLane.plain card_River9_8_0 edge_River9_8_0)

theorem lane9_9 : RillPlan 9 9 := by
  intro r hr hu
  exact (RillLane.plain card_River9_9_0 edge_River9_9_0)

theorem lane9_10 : RillPlan 10 9 := by
  intro r hr hu
  exact (RillLane.plain card_River9_10_0 edge_River9_10_0)

theorem lane9_11 : RillPlan 11 9 := by
  intro r hr hu
  exact (RillLane.plain card_Beck9_11_0 edge_Beck9_11_0)

theorem lane9_12 : RillPlan 12 9 := by
  intro r hr hu
  exact (RillLane.plain card_River9_12_0 edge_River9_12_0)

theorem lane9_13 : RillPlan 13 9 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_River9_13_0 edge_River9_13_0) (RillLane.plain card_River9_13_1 edge_River9_13_1))

theorem lane9_14 : RillPlan 14 9 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_River9_14_0 edge_River9_14_0) (RillLane.plain card_River9_14_1 edge_River9_14_1))

theorem lane9_15 : RillPlan 15 9 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_Beck9_15_0 edge_Beck9_15_0) (RillLane.join (RillLane.plain card_Beck9_15_1 edge_Beck9_15_1) (RillLane.plain card_Beck9_15_2 edge_Beck9_15_2)))

theorem lane9_16 : RillPlan 16 9 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_Beck9_16_0 edge_Beck9_16_0) (RillLane.join (RillLane.plain card_Beck9_16_1 edge_Beck9_16_1) (RillLane.plain card_Beck9_16_2 edge_Beck9_16_2)))

theorem lane9_22 : RillPlan 22 9 := by
  intro r hr hu
  exact (RillLane.join (RillLane.join (RillLane.plain card_Glen9_22_0 edge_Glen9_22_0) (RillLane.plain card_Glen9_22_1 edge_Glen9_22_1)) (RillLane.join (RillLane.plain card_Glen9_22_2 edge_Glen9_22_2) (RillLane.plain card_Glen9_22_3 edge_Glen9_22_3)))

theorem lane9_23 : RillPlan 23 9 := by
  intro r hr hu
  exact (RillLane.join (RillLane.join (RillLane.plain card_Glen9_23_0 edge_Glen9_23_0) (RillLane.plain card_Glen9_23_1 edge_Glen9_23_1)) (RillLane.join (RillLane.plain card_Glen9_23_2 edge_Glen9_23_2) (RillLane.plain card_Glen9_23_3 edge_Glen9_23_3)))

theorem lane9_24 : RillPlan 24 9 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_River9_24_0 edge_River9_24_0) (RillLane.plain card_River9_24_1 edge_River9_24_1))

theorem lane9_25 : RillPlan 25 9 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_River9_25_0 edge_River9_25_0) (RillLane.plain card_River9_25_1 edge_River9_25_1))

theorem lane9_26 : RillPlan 26 9 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_River9_26_0 edge_River9_26_0) (RillLane.plain card_River9_26_1 edge_River9_26_1))

theorem lane9_27 : RillPlan 27 9 := by
  intro r hr hu
  exact (RillLane.plain card_River9_27_0 edge_River9_27_0)

theorem lane9_28 : RillPlan 28 9 := by
  intro r hr hu
  exact (RillLane.plain card_River9_28_0 edge_River9_28_0)

theorem lane9_29 : RillPlan 29 9 := by
  intro r hr hu
  exact (RillLane.plain card_River9_29_0 edge_River9_29_0)

theorem lane10_4 : RillPlan 4 10 := by
  intro r hr hu
  exact (RillLane.plain card_River10_4_0 edge_River10_4_0)

theorem lane10_5 : RillPlan 5 10 := by
  intro r hr hu
  exact (RillLane.plain card_River10_5_0 edge_River10_5_0)

theorem lane10_6 : RillPlan 6 10 := by
  intro r hr hu
  exact (RillLane.plain card_River10_6_0 edge_River10_6_0)

theorem lane10_7 : RillPlan 7 10 := by
  intro r hr hu
  exact (RillLane.plain card_River10_7_0 edge_River10_7_0)

theorem lane10_8 : RillPlan 8 10 := by
  intro r hr hu
  exact (RillLane.plain card_River10_8_0 edge_River10_8_0)

theorem lane10_9 : RillPlan 9 10 := by
  intro r hr hu
  exact (RillLane.plain card_River10_9_0 edge_River10_9_0)

theorem lane10_10 : RillPlan 10 10 := by
  intro r hr hu
  exact (RillLane.plain card_River10_10_0 edge_River10_10_0)

theorem lane10_11 : RillPlan 11 10 := by
  intro r hr hu
  exact (RillLane.plain card_River10_11_0 edge_River10_11_0)

theorem lane10_12 : RillPlan 12 10 := by
  intro r hr hu
  exact (RillLane.plain card_River10_12_0 edge_River10_12_0)

theorem lane10_13 : RillPlan 13 10 := by
  intro r hr hu
  exact (RillLane.plain card_River10_13_0 edge_River10_13_0)

theorem lane10_14 : RillPlan 14 10 := by
  intro r hr hu
  exact (RillLane.plain card_River10_14_0 edge_River10_14_0)

theorem lane10_15 : RillPlan 15 10 := by
  intro r hr hu
  exact (RillLane.plain card_River10_15_0 edge_River10_15_0)

theorem lane10_16 : RillPlan 16 10 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_River10_16_0 edge_River10_16_0) (RillLane.plain card_River10_16_1 edge_River10_16_1))

theorem lane10_17 : RillPlan 17 10 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_River10_17_0 edge_River10_17_0) (RillLane.plain card_River10_17_1 edge_River10_17_1))

theorem lane10_18 : RillPlan 18 10 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_River10_18_0 edge_River10_18_0) (RillLane.plain card_River10_18_1 edge_River10_18_1))

theorem lane10_19 : RillPlan 19 10 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_River10_19_0 edge_River10_19_0) (RillLane.plain card_River10_19_1 edge_River10_19_1))

theorem lane10_20 : RillPlan 20 10 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_River10_20_0 edge_River10_20_0) (RillLane.plain card_River10_20_1 edge_River10_20_1))

theorem lane10_21 : RillPlan 21 10 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_River10_21_0 edge_River10_21_0) (RillLane.plain card_River10_21_1 edge_River10_21_1))

theorem lane10_22 : RillPlan 22 10 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_River10_22_0 edge_River10_22_0) (RillLane.plain card_River10_22_1 edge_River10_22_1))

theorem lane10_23 : RillPlan 23 10 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_River10_23_0 edge_River10_23_0) (RillLane.plain card_River10_23_1 edge_River10_23_1))

theorem lane10_24 : RillPlan 24 10 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_Beck10_24_0 edge_Beck10_24_0) (RillLane.join (RillLane.plain card_Beck10_24_1 edge_Beck10_24_1) (RillLane.plain card_Beck10_24_2 edge_Beck10_24_2)))

theorem lane10_25 : RillPlan 25 10 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_River10_25_0 edge_River10_25_0) (RillLane.plain card_River10_25_1 edge_River10_25_1))

theorem lane10_26 : RillPlan 26 10 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_River10_26_0 edge_River10_26_0) (RillLane.plain card_River10_26_1 edge_River10_26_1))

theorem lane10_27 : RillPlan 27 10 := by
  intro r hr hu
  exact (RillLane.plain card_River10_27_0 edge_River10_27_0)

theorem lane10_28 : RillPlan 28 10 := by
  intro r hr hu
  exact (RillLane.plain card_River10_28_0 edge_River10_28_0)

theorem lane10_29 : RillPlan 29 10 := by
  intro r hr hu
  exact (RillLane.plain card_River10_29_0 edge_River10_29_0)

theorem lane10_30 : RillPlan 30 10 := by
  intro r hr hu
  exact (RillLane.plain card_River10_30_0 edge_River10_30_0)

theorem lane11_4 : RillPlan 4 11 := by
  intro r hr hu
  exact (RillLane.plain card_River11_4_0 edge_River11_4_0)

theorem lane11_5 : RillPlan 5 11 := by
  intro r hr hu
  exact (RillLane.plain card_River11_5_0 edge_River11_5_0)

theorem lane11_6 : RillPlan 6 11 := by
  intro r hr hu
  exact (RillLane.plain card_River11_6_0 edge_River11_6_0)

theorem lane11_7 : RillPlan 7 11 := by
  intro r hr hu
  exact (RillLane.plain card_River11_7_0 edge_River11_7_0)

theorem lane11_8 : RillPlan 8 11 := by
  intro r hr hu
  exact (RillLane.plain card_River11_8_0 edge_River11_8_0)

theorem lane11_9 : RillPlan 9 11 := by
  intro r hr hu
  exact (RillLane.plain card_River11_9_0 edge_River11_9_0)

theorem lane11_10 : RillPlan 10 11 := by
  intro r hr hu
  exact (RillLane.plain card_River11_10_0 edge_River11_10_0)

theorem lane11_11 : RillPlan 11 11 := by
  intro r hr hu
  exact (RillLane.plain card_River11_11_0 edge_River11_11_0)

theorem lane11_12 : RillPlan 12 11 := by
  intro r hr hu
  exact (RillLane.plain card_River11_12_0 edge_River11_12_0)

theorem lane11_13 : RillPlan 13 11 := by
  intro r hr hu
  exact (RillLane.plain card_River11_13_0 edge_River11_13_0)

theorem lane11_14 : RillPlan 14 11 := by
  intro r hr hu
  exact (RillLane.plain card_River11_14_0 edge_River11_14_0)

theorem lane11_15 : RillPlan 15 11 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_River11_15_0 edge_River11_15_0) (RillLane.plain card_River11_15_1 edge_River11_15_1))

theorem lane11_16 : RillPlan 16 11 := by
  intro r hr hu
  exact (RillLane.plain card_River11_16_0 edge_River11_16_0)

theorem lane11_17 : RillPlan 17 11 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_River11_17_0 edge_River11_17_0) (RillLane.plain card_River11_17_1 edge_River11_17_1))

theorem lane11_18 : RillPlan 18 11 := by
  intro r hr hu
  exact (RillLane.plain card_River11_18_0 edge_River11_18_0)

theorem lane11_19 : RillPlan 19 11 := by
  intro r hr hu
  exact (RillLane.plain card_Beck11_19_0 edge_Beck11_19_0)

theorem lane11_20 : RillPlan 20 11 := by
  intro r hr hu
  exact (RillLane.plain card_Beck11_20_0 edge_Beck11_20_0)

theorem lane11_21 : RillPlan 21 11 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_River11_21_0 edge_River11_21_0) (RillLane.plain card_River11_21_1 edge_River11_21_1))

theorem lane11_22 : RillPlan 22 11 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_River11_22_0 edge_River11_22_0) (RillLane.plain card_River11_22_1 edge_River11_22_1))

theorem lane11_23 : RillPlan 23 11 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_River11_23_0 edge_River11_23_0) (RillLane.plain card_River11_23_1 edge_River11_23_1))

theorem lane11_24 : RillPlan 24 11 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_River11_24_0 edge_River11_24_0) (RillLane.plain card_River11_24_1 edge_River11_24_1))

theorem lane11_25 : RillPlan 25 11 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_River11_25_0 edge_River11_25_0) (RillLane.plain card_River11_25_1 edge_River11_25_1))

theorem lane11_26 : RillPlan 26 11 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_River11_26_0 edge_River11_26_0) (RillLane.plain card_River11_26_1 edge_River11_26_1))

theorem lane11_27 : RillPlan 27 11 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_River11_27_0 edge_River11_27_0) (RillLane.plain card_River11_27_1 edge_River11_27_1))

theorem lane11_28 : RillPlan 28 11 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_River11_28_0 edge_River11_28_0) (RillLane.plain card_River11_28_1 edge_River11_28_1))

theorem lane11_29 : RillPlan 29 11 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_River11_29_0 edge_River11_29_0) (RillLane.plain card_River11_29_1 edge_River11_29_1))

theorem lane11_30 : RillPlan 30 11 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_River11_30_0 edge_River11_30_0) (RillLane.plain card_River11_30_1 edge_River11_30_1))

theorem lane12_4 : RillPlan 4 12 := by
  intro r hr hu
  exact (RillLane.plain card_River12_4_0 edge_River12_4_0)

theorem lane12_5 : RillPlan 5 12 := by
  intro r hr hu
  exact (RillLane.plain card_River12_5_0 edge_River12_5_0)

theorem lane12_6 : RillPlan 6 12 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_River12_6_0 edge_River12_6_0) (RillLane.plain card_River12_6_1 edge_River12_6_1))

theorem lane12_7 : RillPlan 7 12 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_River12_7_0 edge_River12_7_0) (RillLane.plain card_River12_7_1 edge_River12_7_1))

theorem lane12_8 : RillPlan 8 12 := by
  intro r hr hu
  exact (RillLane.plain card_River12_8_0 edge_River12_8_0)

theorem lane12_9 : RillPlan 9 12 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_River12_9_0 edge_River12_9_0) (RillLane.plain card_River12_9_1 edge_River12_9_1))

theorem lane12_10 : RillPlan 10 12 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_River12_10_0 edge_River12_10_0) (RillLane.plain card_River12_10_1 edge_River12_10_1))

theorem lane12_11 : RillPlan 11 12 := by
  intro r hr hu
  exact (RillLane.plain card_River12_11_0 edge_River12_11_0)

theorem lane12_12 : RillPlan 12 12 := by
  intro r hr hu
  exact (RillLane.plain card_River12_12_0 edge_River12_12_0)

theorem lane12_13 : RillPlan 13 12 := by
  intro r hr hu
  exact (RillLane.plain card_River12_13_0 edge_River12_13_0)

theorem lane12_14 : RillPlan 14 12 := by
  intro r hr hu
  exact (RillLane.plain card_River12_14_0 edge_River12_14_0)

theorem lane12_15 : RillPlan 15 12 := by
  intro r hr hu
  exact (RillLane.plain card_Beck12_15_0 edge_Beck12_15_0)

theorem lane12_16 : RillPlan 16 12 := by
  intro r hr hu
  exact (RillLane.plain card_Glen12_16_0 edge_Glen12_16_0)

theorem lane12_17 : RillPlan 17 12 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_River12_17_0 edge_River12_17_0) (RillLane.plain card_River12_17_1 edge_River12_17_1))

theorem lane12_18 : RillPlan 18 12 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_River12_18_0 edge_River12_18_0) (RillLane.plain card_River12_18_1 edge_River12_18_1))

theorem lane12_19 : RillPlan 19 12 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_River12_19_0 edge_River12_19_0) (RillLane.plain card_River12_19_1 edge_River12_19_1))

theorem lane12_20 : RillPlan 20 12 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_River12_20_0 edge_River12_20_0) (RillLane.plain card_River12_20_1 edge_River12_20_1))

theorem lane12_21 : RillPlan 21 12 := by
  intro r hr hu
  exact (RillLane.plain card_Glen12_21_0 edge_Glen12_21_0)

theorem lane12_22 : RillPlan 22 12 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_Beck12_22_0 edge_Beck12_22_0) (RillLane.plain card_Beck12_22_1 edge_Beck12_22_1))

theorem lane12_23 : RillPlan 23 12 := by
  intro r hr hu
  exact (RillLane.join (RillLane.join (RillLane.plain card_Beck12_23_0 edge_Beck12_23_0) (RillLane.plain card_Beck12_23_1 edge_Beck12_23_1)) (RillLane.join (RillLane.plain card_Beck12_23_2 edge_Beck12_23_2) (RillLane.plain card_Beck12_23_3 edge_Beck12_23_3)))

theorem lane12_24 : RillPlan 24 12 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_Beck12_24_0 edge_Beck12_24_0) (RillLane.join (RillLane.plain card_Beck12_24_1 edge_Beck12_24_1) (RillLane.plain card_Beck12_24_2 edge_Beck12_24_2)))

theorem lane12_25 : RillPlan 25 12 := by
  intro r hr hu
  exact (RillLane.join (RillLane.join (RillLane.join (RillLane.plain card_Firth12_25_0 edge_Firth12_25_0) (RillLane.plain card_Firth12_25_1 edge_Firth12_25_1)) (RillLane.join (RillLane.plain card_Firth12_25_2 edge_Firth12_25_2) (RillLane.join (RillLane.plain card_Firth12_25_3 edge_Firth12_25_3) (RillLane.plain card_Firth12_25_4 edge_Firth12_25_4)))) (RillLane.join (RillLane.join (RillLane.plain card_Firth12_25_5 edge_Firth12_25_5) (RillLane.join (RillLane.plain card_Firth12_25_6 edge_Firth12_25_6) (RillLane.plain card_Firth12_25_7 edge_Firth12_25_7))) (RillLane.join (RillLane.plain card_Firth12_25_8 edge_Firth12_25_8) (RillLane.join (RillLane.plain card_Firth12_25_9 edge_Firth12_25_9) (RillLane.plain card_Firth12_25_10 edge_Firth12_25_10)))))

end Pine71.Swell

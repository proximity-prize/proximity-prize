import ProximityPrize.SubmissionLower.MiddleWindow7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleWindow7000

open Koala7000.Protocol
open Koala7000.MiddleBanks (WindowCert MiddleBanksData middle_banks_7000 win win0 win1 win2 win3 win4 win5 win6 win7 win8 win9)
open Koala7000.Bezout3Cap
open Koala7000.StaticDiff (IsZFree zCoeff T7000 b7000 hasCap3_mono)
open Koala7000.StaticSurface
open Koala7000.FloorBeforeFrob
open Koala7000.Cascade26A
open Koala7000.IsolatedJet22J
open Koala7000.Closing
open Koala6971.Order2 (Source2 evalAt2 sourceHasse2)

noncomputable section


private theorem bill1_0 : Slices.Region win1 (0, 0, 0) (181, 14, 26) := Slices.leaf false (by decide +kernel)
private theorem bill1_1 : Slices.Region win1 (0, 15, 0) (98, 28, 26) := Slices.leaf false (by decide +kernel)
private theorem bill1_2 : Slices.Region win1 (99, 15, 0) (181, 28, 26) := Slices.leaf false (by decide +kernel)
private theorem bill1_3 : Slices.Region win1 (0, 29, 0) (105, 57, 13) := Slices.leaf false (by decide +kernel)
private theorem bill1_4 : Slices.Region win1 (0, 29, 14) (67, 57, 26) := Slices.leaf false (by decide +kernel)
private theorem bill1_5 : Slices.Region win1 (68, 29, 14) (105, 57, 26) := Slices.leaf false (by decide +kernel)
private theorem bill1_6 : Slices.Region win1 (106, 29, 0) (181, 57, 6) := Slices.leaf false (by decide +kernel)
private theorem bill1_7 : Slices.Region win1 (106, 29, 7) (181, 43, 13) := Slices.leaf false (by decide +kernel)
private theorem bill1_8 : Slices.Region win1 (106, 44, 7) (143, 57, 13) := Slices.leaf false (by decide +kernel)
private theorem bill1_9 : Slices.Region win1 (144, 44, 7) (181, 57, 13) := Slices.leaf true (by decide +kernel)
private theorem bill1_10 : Slices.Region win1 (106, 29, 14) (143, 36, 26) := Slices.leaf false (by decide +kernel)
private theorem bill1_11 : Slices.Region win1 (106, 37, 14) (124, 43, 26) := Slices.leaf false (by decide +kernel)
private theorem bill1_12 : Slices.Region win1 (125, 37, 14) (143, 43, 20) := Slices.leaf false (by decide +kernel)
private theorem bill1_13 : Slices.Region win1 (125, 37, 21) (143, 43, 26) := Slices.leaf true (by decide +kernel)
private theorem bill1_14 : Slices.Region win1 (144, 29, 14) (162, 36, 20) := Slices.leaf false (by decide +kernel)
private theorem bill1_15 : Slices.Region win1 (144, 37, 14) (162, 43, 17) := Slices.leaf false (by decide +kernel)
private theorem bill1_16 : Slices.Region win1 (144, 37, 18) (162, 43, 20) := Slices.leaf true (by decide +kernel)
private theorem bill1_17 : Slices.Region win1 (144, 29, 21) (162, 36, 26) := Slices.leaf false (by decide +kernel)
private theorem bill1_18 : Slices.Region win1 (144, 37, 21) (162, 43, 26) := Slices.leaf true (by decide +kernel)
private theorem bill1_19 : Slices.Region win1 (163, 29, 14) (181, 43, 26) := Slices.leaf true (by decide +kernel)
private theorem bill1_20 : Slices.Region win1 (106, 44, 14) (124, 50, 20) := Slices.leaf false (by decide +kernel)
private theorem bill1_21 : Slices.Region win1 (125, 44, 14) (143, 50, 17) := Slices.leaf false (by decide +kernel)
private theorem bill1_22 : Slices.Region win1 (125, 44, 18) (143, 50, 20) := Slices.leaf true (by decide +kernel)
private theorem bill1_23 : Slices.Region win1 (106, 44, 21) (124, 50, 26) := Slices.leaf true (by decide +kernel)
private theorem bill1_24 : Slices.Region win1 (125, 44, 21) (143, 50, 26) := Slices.leaf true (by decide +kernel)
private theorem bill1_25 : Slices.Region win1 (106, 51, 14) (124, 57, 26) := Slices.leaf true (by decide +kernel)
private theorem bill1_26 : Slices.Region win1 (125, 51, 14) (143, 57, 26) := Slices.leaf true (by decide +kernel)
private theorem bill1_27 : Slices.Region win1 (144, 44, 14) (162, 50, 20) := Slices.leaf true (by decide +kernel)
private theorem bill1_28 : Slices.Region win1 (163, 44, 14) (181, 50, 20) := Slices.leaf true (by decide +kernel)
private theorem bill1_29 : Slices.Region win1 (144, 44, 21) (181, 50, 26) := Slices.leaf true (by decide +kernel)
private theorem bill1_30 : Slices.Region win1 (144, 51, 14) (181, 57, 26) := Slices.leaf true (by decide +kernel)
private theorem part1_31 : Slices.Region win1 (106, 29, 0) (181, 57, 26) :=
  (Slices.U 13 (Slices.U 6 bill1_6 (Slices.T 43 bill1_7 (Slices.D 143 bill1_8 bill1_9))) (Slices.T 43 (Slices.D 143 (Slices.T 36 bill1_10 (Slices.D 124 bill1_11 (Slices.U 20 bill1_12 bill1_13))) (Slices.D 162 (Slices.U 20 (Slices.T 36 bill1_14 (Slices.U 17 bill1_15 bill1_16)) (Slices.T 36 bill1_17 bill1_18)) bill1_19)) (Slices.D 143 (Slices.T 50 (Slices.U 20 (Slices.D 124 bill1_20 (Slices.U 17 bill1_21 bill1_22)) (Slices.D 124 bill1_23 bill1_24)) (Slices.D 124 bill1_25 bill1_26)) (Slices.T 50 (Slices.U 20 (Slices.D 162 bill1_27 bill1_28) bill1_29) bill1_30))))

theorem cover_win1 (S H : Cap3) (hs : Chamber3 S) (hm : Chamber3 H)
    (hc : leCap3 (addCap3 S H) (181, 57, 26)) : CoverAt win1 S H :=
  Slices.useRegion (W := win1) (Slices.T 28 (Slices.T 14 bill1_0 (Slices.D 98 bill1_1 bill1_2)) (Slices.D 105 (Slices.U 13 bill1_3 (Slices.D 67 bill1_4 bill1_5)) part1_31)) S H hs hm hc

end

end Koala7000.MiddleWindow7000

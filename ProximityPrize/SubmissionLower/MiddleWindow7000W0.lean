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


private theorem bill0_0 : Slices.Region win0 (0, 0, 0) (179, 14, 26) := Slices.leaf false (by decide +kernel)
private theorem bill0_1 : Slices.Region win0 (0, 15, 0) (97, 28, 26) := Slices.leaf false (by decide +kernel)
private theorem bill0_2 : Slices.Region win0 (98, 15, 0) (179, 28, 13) := Slices.leaf false (by decide +kernel)
private theorem bill0_3 : Slices.Region win0 (98, 15, 14) (179, 28, 26) := Slices.leaf false (by decide +kernel)
private theorem bill0_4 : Slices.Region win0 (0, 29, 0) (179, 57, 6) := Slices.leaf false (by decide +kernel)
private theorem bill0_5 : Slices.Region win0 (0, 29, 7) (104, 57, 13) := Slices.leaf false (by decide +kernel)
private theorem bill0_6 : Slices.Region win0 (105, 29, 7) (142, 43, 13) := Slices.leaf false (by decide +kernel)
private theorem bill0_7 : Slices.Region win0 (143, 29, 7) (161, 43, 13) := Slices.leaf false (by decide +kernel)
private theorem bill0_8 : Slices.Region win0 (162, 29, 7) (179, 43, 13) := Slices.leaf true (by decide +kernel)
private theorem bill0_9 : Slices.Region win0 (105, 44, 7) (142, 50, 13) := Slices.leaf false (by decide +kernel)
private theorem bill0_10 : Slices.Region win0 (105, 51, 7) (142, 57, 13) := Slices.leaf true (by decide +kernel)
private theorem bill0_11 : Slices.Region win0 (143, 44, 7) (179, 57, 13) := Slices.leaf true (by decide +kernel)
private theorem bill0_12 : Slices.Region win0 (0, 29, 14) (66, 57, 26) := Slices.leaf false (by decide +kernel)
private theorem bill0_13 : Slices.Region win0 (67, 29, 14) (85, 57, 26) := Slices.leaf false (by decide +kernel)
private theorem bill0_14 : Slices.Region win0 (86, 29, 14) (104, 43, 26) := Slices.leaf false (by decide +kernel)
private theorem bill0_15 : Slices.Region win0 (86, 44, 14) (104, 50, 26) := Slices.leaf false (by decide +kernel)
private theorem bill0_16 : Slices.Region win0 (86, 51, 14) (104, 57, 26) := Slices.leaf true (by decide +kernel)
private theorem bill0_17 : Slices.Region win0 (105, 29, 14) (123, 36, 26) := Slices.leaf false (by decide +kernel)
private theorem bill0_18 : Slices.Region win0 (124, 29, 14) (142, 36, 20) := Slices.leaf false (by decide +kernel)
private theorem bill0_19 : Slices.Region win0 (124, 29, 21) (142, 36, 26) := Slices.leaf true (by decide +kernel)
private theorem bill0_20 : Slices.Region win0 (105, 37, 14) (123, 43, 20) := Slices.leaf false (by decide +kernel)
private theorem bill0_21 : Slices.Region win0 (124, 37, 14) (142, 43, 20) := Slices.leaf true (by decide +kernel)
private theorem bill0_22 : Slices.Region win0 (105, 37, 21) (142, 43, 26) := Slices.leaf true (by decide +kernel)
private theorem bill0_23 : Slices.Region win0 (105, 44, 14) (123, 50, 17) := Slices.leaf false (by decide +kernel)
private theorem bill0_24 : Slices.Region win0 (105, 44, 18) (123, 50, 20) := Slices.leaf true (by decide +kernel)
private theorem bill0_25 : Slices.Region win0 (124, 44, 14) (142, 50, 20) := Slices.leaf true (by decide +kernel)
private theorem bill0_26 : Slices.Region win0 (105, 44, 21) (142, 50, 26) := Slices.leaf true (by decide +kernel)
private theorem bill0_27 : Slices.Region win0 (105, 51, 14) (142, 57, 26) := Slices.leaf true (by decide +kernel)
private theorem bill0_28 : Slices.Region win0 (143, 29, 14) (161, 36, 20) := Slices.leaf true (by decide +kernel)
private theorem bill0_29 : Slices.Region win0 (143, 29, 21) (161, 36, 26) := Slices.leaf true (by decide +kernel)
private theorem bill0_30 : Slices.Region win0 (143, 37, 14) (161, 43, 26) := Slices.leaf true (by decide +kernel)
private theorem bill0_31 : Slices.Region win0 (162, 29, 14) (179, 43, 26) := Slices.leaf true (by decide +kernel)
private theorem bill0_32 : Slices.Region win0 (143, 44, 14) (179, 50, 26) := Slices.leaf true (by decide +kernel)
private theorem bill0_33 : Slices.Region win0 (143, 51, 14) (179, 57, 26) := Slices.leaf true (by decide +kernel)
private theorem part0_34 : Slices.Region win0 (0, 29, 14) (179, 57, 26) :=
  (Slices.D 104 (Slices.D 66 bill0_12 (Slices.D 85 bill0_13 (Slices.T 43 bill0_14 (Slices.T 50 bill0_15 bill0_16)))) (Slices.D 142 (Slices.T 43 (Slices.T 36 (Slices.D 123 bill0_17 (Slices.U 20 bill0_18 bill0_19)) (Slices.U 20 (Slices.D 123 bill0_20 bill0_21) bill0_22)) (Slices.T 50 (Slices.U 20 (Slices.D 123 (Slices.U 17 bill0_23 bill0_24) bill0_25) bill0_26) bill0_27)) (Slices.T 43 (Slices.D 161 (Slices.T 36 (Slices.U 20 bill0_28 bill0_29) bill0_30) bill0_31) (Slices.T 50 bill0_32 bill0_33))))

theorem cover_win0 (S H : Cap3) (hs : Chamber3 S) (hm : Chamber3 H)
    (hc : leCap3 (addCap3 S H) (179, 57, 26)) : CoverAt win0 S H :=
  Slices.useRegion (W := win0) (Slices.T 28 (Slices.T 14 bill0_0 (Slices.D 97 bill0_1 (Slices.U 13 bill0_2 bill0_3))) (Slices.U 13 (Slices.U 6 bill0_4 (Slices.D 104 bill0_5 (Slices.T 43 (Slices.D 142 bill0_6 (Slices.D 161 bill0_7 bill0_8)) (Slices.D 142 (Slices.T 50 bill0_9 bill0_10) bill0_11)))) part0_34)) S H hs hm hc

end

end Koala7000.MiddleWindow7000

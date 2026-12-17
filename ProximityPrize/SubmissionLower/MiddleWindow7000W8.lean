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


private theorem bill8_0 : Slices.Region win8 (0, 0, 0) (148, 11, 20) := Slices.leaf false (by decide +kernel)
private theorem bill8_1 : Slices.Region win8 (0, 12, 0) (80, 23, 20) := Slices.leaf false (by decide +kernel)
private theorem bill8_2 : Slices.Region win8 (81, 12, 0) (148, 23, 10) := Slices.leaf false (by decide +kernel)
private theorem bill8_3 : Slices.Region win8 (81, 12, 11) (148, 23, 20) := Slices.leaf false (by decide +kernel)
private theorem bill8_4 : Slices.Region win8 (0, 24, 0) (86, 47, 10) := Slices.leaf false (by decide +kernel)
private theorem bill8_5 : Slices.Region win8 (0, 24, 11) (55, 47, 20) := Slices.leaf false (by decide +kernel)
private theorem bill8_6 : Slices.Region win8 (56, 24, 11) (86, 47, 20) := Slices.leaf false (by decide +kernel)
private theorem bill8_7 : Slices.Region win8 (87, 24, 0) (148, 47, 5) := Slices.leaf false (by decide +kernel)
private theorem bill8_8 : Slices.Region win8 (87, 24, 6) (148, 35, 10) := Slices.leaf false (by decide +kernel)
private theorem bill8_9 : Slices.Region win8 (87, 36, 6) (117, 47, 10) := Slices.leaf false (by decide +kernel)
private theorem bill8_10 : Slices.Region win8 (118, 36, 6) (133, 41, 10) := Slices.leaf false (by decide +kernel)
private theorem bill8_11 : Slices.Region win8 (134, 36, 6) (148, 41, 10) := Slices.leaf true (by decide +kernel)
private theorem bill8_12 : Slices.Region win8 (118, 42, 6) (148, 47, 10) := Slices.leaf true (by decide +kernel)
private theorem bill8_13 : Slices.Region win8 (87, 24, 11) (117, 29, 20) := Slices.leaf false (by decide +kernel)
private theorem bill8_14 : Slices.Region win8 (87, 30, 11) (117, 35, 15) := Slices.leaf false (by decide +kernel)
private theorem bill8_15 : Slices.Region win8 (87, 30, 16) (102, 35, 20) := Slices.leaf false (by decide +kernel)
private theorem bill8_16 : Slices.Region win8 (103, 30, 16) (117, 32, 20) := Slices.leaf false (by decide +kernel)
private theorem bill8_17 : Slices.Region win8 (103, 33, 16) (117, 35, 18) := Slices.leaf false (by decide +kernel)
private theorem bill8_18 : Slices.Region win8 (103, 33, 19) (117, 35, 20) := Slices.leaf true (by decide +kernel)
private theorem bill8_19 : Slices.Region win8 (118, 24, 11) (133, 29, 20) := Slices.leaf false (by decide +kernel)
private theorem bill8_20 : Slices.Region win8 (118, 30, 11) (133, 35, 13) := Slices.leaf false (by decide +kernel)
private theorem bill8_21 : Slices.Region win8 (118, 30, 14) (133, 32, 15) := Slices.leaf false (by decide +kernel)
private theorem bill8_22 : Slices.Region win8 (118, 33, 14) (133, 35, 15) := Slices.leaf true (by decide +kernel)
private theorem bill8_23 : Slices.Region win8 (118, 30, 16) (125, 32, 18) := Slices.leaf false (by decide +kernel)
private theorem bill8_24 : Slices.Region win8 (126, 30, 16) (133, 32, 18) := Slices.leaf true (by decide +kernel)
private theorem bill8_25 : Slices.Region win8 (118, 30, 19) (133, 32, 20) := Slices.leaf true (by decide +kernel)
private theorem bill8_26 : Slices.Region win8 (118, 33, 16) (133, 35, 20) := Slices.leaf true (by decide +kernel)
private theorem bill8_27 : Slices.Region win8 (134, 24, 11) (141, 35, 15) := Slices.leaf true (by decide +kernel)
private theorem bill8_28 : Slices.Region win8 (134, 24, 16) (141, 35, 20) := Slices.leaf true (by decide +kernel)
private theorem bill8_29 : Slices.Region win8 (142, 24, 11) (148, 35, 20) := Slices.leaf true (by decide +kernel)
private theorem bill8_30 : Slices.Region win8 (87, 36, 11) (102, 47, 15) := Slices.leaf false (by decide +kernel)
private theorem bill8_31 : Slices.Region win8 (103, 36, 11) (117, 41, 13) := Slices.leaf false (by decide +kernel)
private theorem bill8_32 : Slices.Region win8 (103, 36, 14) (110, 41, 15) := Slices.leaf false (by decide +kernel)
private theorem bill8_33 : Slices.Region win8 (111, 36, 14) (117, 41, 15) := Slices.leaf true (by decide +kernel)
private theorem bill8_34 : Slices.Region win8 (103, 42, 11) (117, 47, 15) := Slices.leaf true (by decide +kernel)
private theorem bill8_35 : Slices.Region win8 (87, 36, 16) (94, 41, 20) := Slices.leaf false (by decide +kernel)
private theorem bill8_36 : Slices.Region win8 (95, 36, 16) (102, 41, 18) := Slices.leaf false (by decide +kernel)
private theorem bill8_37 : Slices.Region win8 (95, 36, 19) (102, 41, 20) := Slices.leaf true (by decide +kernel)
private theorem bill8_38 : Slices.Region win8 (87, 42, 16) (94, 44, 18) := Slices.leaf false (by decide +kernel)
private theorem bill8_39 : Slices.Region win8 (87, 42, 19) (94, 44, 20) := Slices.leaf true (by decide +kernel)
private theorem bill8_40 : Slices.Region win8 (95, 42, 16) (102, 44, 20) := Slices.leaf true (by decide +kernel)
private theorem bill8_41 : Slices.Region win8 (87, 45, 16) (102, 47, 20) := Slices.leaf true (by decide +kernel)
private theorem bill8_42 : Slices.Region win8 (103, 36, 16) (110, 38, 17) := Slices.leaf false (by decide +kernel)
private theorem bill8_43 : Slices.Region win8 (103, 36, 18) (110, 38, 18) := Slices.leaf true (by decide +kernel)
private theorem bill8_44 : Slices.Region win8 (103, 39, 16) (110, 41, 18) := Slices.leaf true (by decide +kernel)
private theorem bill8_45 : Slices.Region win8 (111, 36, 16) (117, 41, 18) := Slices.leaf true (by decide +kernel)
private theorem bill8_46 : Slices.Region win8 (103, 36, 19) (117, 41, 20) := Slices.leaf true (by decide +kernel)
private theorem bill8_47 : Slices.Region win8 (103, 42, 16) (117, 47, 20) := Slices.leaf true (by decide +kernel)
private theorem bill8_48 : Slices.Region win8 (118, 36, 11) (125, 38, 13) := Slices.leaf false (by decide +kernel)
private theorem bill8_49 : Slices.Region win8 (126, 36, 11) (133, 38, 13) := Slices.leaf true (by decide +kernel)
private theorem bill8_50 : Slices.Region win8 (118, 39, 11) (133, 41, 13) := Slices.leaf true (by decide +kernel)
private theorem bill8_51 : Slices.Region win8 (118, 36, 14) (133, 41, 15) := Slices.leaf true (by decide +kernel)
private theorem bill8_52 : Slices.Region win8 (134, 36, 11) (148, 41, 15) := Slices.leaf true (by decide +kernel)
private theorem bill8_53 : Slices.Region win8 (118, 36, 16) (133, 41, 20) := Slices.leaf true (by decide +kernel)
private theorem bill8_54 : Slices.Region win8 (134, 36, 16) (148, 41, 20) := Slices.leaf true (by decide +kernel)
private theorem bill8_55 : Slices.Region win8 (118, 42, 11) (148, 47, 20) := Slices.leaf true (by decide +kernel)
private theorem part8_56 : Slices.Region win8 (87, 36, 11) (148, 47, 20) :=
  (Slices.D 117 (Slices.U 15 (Slices.D 102 bill8_30 (Slices.T 41 (Slices.U 13 bill8_31 (Slices.D 110 bill8_32 bill8_33)) bill8_34)) (Slices.D 102 (Slices.T 41 (Slices.D 94 bill8_35 (Slices.U 18 bill8_36 bill8_37)) (Slices.T 44 (Slices.D 94 (Slices.U 18 bill8_38 bill8_39) bill8_40) bill8_41)) (Slices.T 41 (Slices.U 18 (Slices.D 110 (Slices.T 38 (Slices.U 17 bill8_42 bill8_43) bill8_44) bill8_45) bill8_46) bill8_47))) (Slices.T 41 (Slices.U 15 (Slices.D 133 (Slices.U 13 (Slices.T 38 (Slices.D 125 bill8_48 bill8_49) bill8_50) bill8_51) bill8_52) (Slices.D 133 bill8_53 bill8_54)) bill8_55))
private theorem part8_57 : Slices.Region win8 (87, 24, 0) (148, 47, 20) :=
  (Slices.U 10 (Slices.U 5 bill8_7 (Slices.T 35 bill8_8 (Slices.D 117 bill8_9 (Slices.T 41 (Slices.D 133 bill8_10 bill8_11) bill8_12)))) (Slices.T 35 (Slices.D 117 (Slices.T 29 bill8_13 (Slices.U 15 bill8_14 (Slices.D 102 bill8_15 (Slices.T 32 bill8_16 (Slices.U 18 bill8_17 bill8_18))))) (Slices.D 133 (Slices.T 29 bill8_19 (Slices.U 15 (Slices.U 13 bill8_20 (Slices.T 32 bill8_21 bill8_22)) (Slices.T 32 (Slices.U 18 (Slices.D 125 bill8_23 bill8_24) bill8_25) bill8_26))) (Slices.D 141 (Slices.U 15 bill8_27 bill8_28) bill8_29))) part8_56))

theorem cover_win8 (S H : Cap3) (hs : Chamber3 S) (hm : Chamber3 H)
    (hc : leCap3 (addCap3 S H) (148, 47, 20)) : CoverAt win8 S H :=
  Slices.useRegion (W := win8) (Slices.T 23 (Slices.T 11 bill8_0 (Slices.D 80 bill8_1 (Slices.U 10 bill8_2 bill8_3))) (Slices.D 86 (Slices.U 10 bill8_4 (Slices.D 55 bill8_5 bill8_6)) part8_57)) S H hs hm hc

end

end Koala7000.MiddleWindow7000

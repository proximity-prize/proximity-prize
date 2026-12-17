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


private theorem bill5_0 : Slices.Region win5 (0, 0, 0) (87, 27, 25) := Slices.leaf false (by decide +kernel)
private theorem bill5_1 : Slices.Region win5 (88, 0, 0) (174, 13, 25) := Slices.leaf false (by decide +kernel)
private theorem bill5_2 : Slices.Region win5 (88, 14, 0) (174, 27, 25) := Slices.leaf false (by decide +kernel)
private theorem bill5_3 : Slices.Region win5 (0, 28, 0) (101, 55, 12) := Slices.leaf false (by decide +kernel)
private theorem bill5_4 : Slices.Region win5 (0, 28, 13) (64, 55, 25) := Slices.leaf false (by decide +kernel)
private theorem bill5_5 : Slices.Region win5 (65, 28, 13) (101, 55, 25) := Slices.leaf false (by decide +kernel)
private theorem bill5_6 : Slices.Region win5 (102, 28, 0) (174, 55, 6) := Slices.leaf false (by decide +kernel)
private theorem bill5_7 : Slices.Region win5 (102, 28, 7) (174, 41, 12) := Slices.leaf false (by decide +kernel)
private theorem bill5_8 : Slices.Region win5 (102, 42, 7) (138, 55, 12) := Slices.leaf false (by decide +kernel)
private theorem bill5_9 : Slices.Region win5 (139, 42, 7) (174, 48, 12) := Slices.leaf false (by decide +kernel)
private theorem bill5_10 : Slices.Region win5 (139, 49, 7) (174, 55, 12) := Slices.leaf true (by decide +kernel)
private theorem bill5_11 : Slices.Region win5 (102, 28, 13) (138, 41, 25) := Slices.leaf false (by decide +kernel)
private theorem bill5_12 : Slices.Region win5 (139, 28, 13) (174, 31, 25) := Slices.leaf false (by decide +kernel)
private theorem bill5_13 : Slices.Region win5 (139, 32, 13) (174, 34, 19) := Slices.leaf false (by decide +kernel)
private theorem bill5_14 : Slices.Region win5 (139, 32, 20) (156, 34, 25) := Slices.leaf false (by decide +kernel)
private theorem bill5_15 : Slices.Region win5 (157, 32, 20) (174, 34, 25) := Slices.leaf true (by decide +kernel)
private theorem bill5_16 : Slices.Region win5 (139, 35, 13) (156, 41, 19) := Slices.leaf false (by decide +kernel)
private theorem bill5_17 : Slices.Region win5 (157, 35, 13) (165, 41, 16) := Slices.leaf false (by decide +kernel)
private theorem bill5_18 : Slices.Region win5 (157, 35, 17) (165, 41, 19) := Slices.leaf true (by decide +kernel)
private theorem bill5_19 : Slices.Region win5 (166, 35, 13) (174, 41, 19) := Slices.leaf true (by decide +kernel)
private theorem bill5_20 : Slices.Region win5 (139, 35, 20) (156, 38, 22) := Slices.leaf false (by decide +kernel)
private theorem bill5_21 : Slices.Region win5 (139, 35, 23) (147, 38, 25) := Slices.leaf false (by decide +kernel)
private theorem bill5_22 : Slices.Region win5 (148, 35, 23) (156, 38, 25) := Slices.leaf true (by decide +kernel)
private theorem bill5_23 : Slices.Region win5 (139, 39, 20) (147, 41, 22) := Slices.leaf false (by decide +kernel)
private theorem bill5_24 : Slices.Region win5 (148, 39, 20) (156, 41, 22) := Slices.leaf true (by decide +kernel)
private theorem bill5_25 : Slices.Region win5 (139, 39, 23) (156, 41, 25) := Slices.leaf true (by decide +kernel)
private theorem bill5_26 : Slices.Region win5 (157, 35, 20) (174, 41, 25) := Slices.leaf true (by decide +kernel)
private theorem bill5_27 : Slices.Region win5 (102, 42, 13) (120, 55, 19) := Slices.leaf false (by decide +kernel)
private theorem bill5_28 : Slices.Region win5 (121, 42, 13) (138, 48, 19) := Slices.leaf false (by decide +kernel)
private theorem bill5_29 : Slices.Region win5 (121, 49, 13) (138, 52, 19) := Slices.leaf true (by decide +kernel)
private theorem bill5_30 : Slices.Region win5 (121, 53, 13) (138, 55, 19) := Slices.leaf true (by decide +kernel)
private theorem bill5_31 : Slices.Region win5 (102, 42, 20) (120, 48, 25) := Slices.leaf false (by decide +kernel)
private theorem bill5_32 : Slices.Region win5 (102, 49, 20) (111, 52, 25) := Slices.leaf false (by decide +kernel)
private theorem bill5_33 : Slices.Region win5 (112, 49, 20) (120, 52, 22) := Slices.leaf false (by decide +kernel)
private theorem bill5_34 : Slices.Region win5 (112, 49, 23) (120, 52, 25) := Slices.leaf true (by decide +kernel)
private theorem bill5_35 : Slices.Region win5 (102, 53, 20) (120, 55, 25) := Slices.leaf true (by decide +kernel)
private theorem bill5_36 : Slices.Region win5 (121, 42, 20) (129, 45, 22) := Slices.leaf false (by decide +kernel)
private theorem bill5_37 : Slices.Region win5 (130, 42, 20) (138, 43, 22) := Slices.leaf false (by decide +kernel)
private theorem bill5_38 : Slices.Region win5 (130, 44, 20) (138, 45, 22) := Slices.leaf true (by decide +kernel)
private theorem bill5_39 : Slices.Region win5 (121, 46, 20) (129, 48, 21) := Slices.leaf false (by decide +kernel)
private theorem bill5_40 : Slices.Region win5 (121, 46, 22) (129, 48, 22) := Slices.leaf true (by decide +kernel)
private theorem bill5_41 : Slices.Region win5 (130, 46, 20) (138, 48, 22) := Slices.leaf true (by decide +kernel)
private theorem bill5_42 : Slices.Region win5 (121, 42, 23) (129, 45, 25) := Slices.leaf true (by decide +kernel)
private theorem bill5_43 : Slices.Region win5 (121, 46, 23) (129, 48, 25) := Slices.leaf true (by decide +kernel)
private theorem bill5_44 : Slices.Region win5 (130, 42, 23) (138, 48, 25) := Slices.leaf true (by decide +kernel)
private theorem bill5_45 : Slices.Region win5 (121, 49, 20) (129, 52, 22) := Slices.leaf true (by decide +kernel)
private theorem bill5_46 : Slices.Region win5 (130, 49, 20) (138, 52, 22) := Slices.leaf true (by decide +kernel)
private theorem bill5_47 : Slices.Region win5 (121, 49, 23) (138, 52, 25) := Slices.leaf true (by decide +kernel)
private theorem bill5_48 : Slices.Region win5 (121, 53, 20) (138, 55, 25) := Slices.leaf true (by decide +kernel)
private theorem part5_49 : Slices.Region win5 (102, 42, 13) (138, 55, 25) :=
  (Slices.U 19 (Slices.D 120 bill5_27 (Slices.T 48 bill5_28 (Slices.T 52 bill5_29 bill5_30))) (Slices.D 120 (Slices.T 48 bill5_31 (Slices.T 52 (Slices.D 111 bill5_32 (Slices.U 22 bill5_33 bill5_34)) bill5_35)) (Slices.T 48 (Slices.U 22 (Slices.T 45 (Slices.D 129 bill5_36 (Slices.T 43 bill5_37 bill5_38)) (Slices.D 129 (Slices.U 21 bill5_39 bill5_40) bill5_41)) (Slices.D 129 (Slices.T 45 bill5_42 bill5_43) bill5_44)) (Slices.T 52 (Slices.U 22 (Slices.D 129 bill5_45 bill5_46) bill5_47) bill5_48))))
private theorem bill5_50 : Slices.Region win5 (139, 42, 13) (156, 45, 16) := Slices.leaf false (by decide +kernel)
private theorem bill5_51 : Slices.Region win5 (139, 42, 17) (147, 45, 18) := Slices.leaf false (by decide +kernel)
private theorem bill5_52 : Slices.Region win5 (139, 42, 19) (147, 45, 19) := Slices.leaf true (by decide +kernel)
private theorem bill5_53 : Slices.Region win5 (148, 42, 17) (156, 45, 19) := Slices.leaf true (by decide +kernel)
private theorem bill5_54 : Slices.Region win5 (157, 42, 13) (165, 45, 14) := Slices.leaf false (by decide +kernel)
private theorem bill5_55 : Slices.Region win5 (157, 42, 15) (165, 45, 16) := Slices.leaf true (by decide +kernel)
private theorem bill5_56 : Slices.Region win5 (157, 42, 17) (165, 45, 19) := Slices.leaf true (by decide +kernel)
private theorem bill5_57 : Slices.Region win5 (166, 42, 13) (174, 45, 19) := Slices.leaf true (by decide +kernel)
private theorem bill5_58 : Slices.Region win5 (139, 46, 13) (147, 48, 19) := Slices.leaf true (by decide +kernel)
private theorem bill5_59 : Slices.Region win5 (148, 46, 13) (156, 48, 19) := Slices.leaf true (by decide +kernel)
private theorem bill5_60 : Slices.Region win5 (157, 46, 13) (174, 48, 19) := Slices.leaf true (by decide +kernel)
private theorem bill5_61 : Slices.Region win5 (139, 42, 20) (156, 45, 22) := Slices.leaf true (by decide +kernel)
private theorem bill5_62 : Slices.Region win5 (139, 46, 20) (156, 48, 22) := Slices.leaf true (by decide +kernel)
private theorem bill5_63 : Slices.Region win5 (139, 42, 23) (156, 48, 25) := Slices.leaf true (by decide +kernel)
private theorem bill5_64 : Slices.Region win5 (157, 42, 20) (174, 48, 25) := Slices.leaf true (by decide +kernel)
private theorem bill5_65 : Slices.Region win5 (139, 49, 13) (156, 52, 25) := Slices.leaf true (by decide +kernel)
private theorem bill5_66 : Slices.Region win5 (139, 53, 13) (156, 55, 25) := Slices.leaf true (by decide +kernel)
private theorem bill5_67 : Slices.Region win5 (157, 49, 13) (174, 55, 25) := Slices.leaf true (by decide +kernel)
private theorem part5_68 : Slices.Region win5 (102, 28, 13) (174, 55, 25) :=
  (Slices.T 41 (Slices.D 138 bill5_11 (Slices.T 34 (Slices.T 31 bill5_12 (Slices.U 19 bill5_13 (Slices.D 156 bill5_14 bill5_15))) (Slices.U 19 (Slices.D 156 bill5_16 (Slices.D 165 (Slices.U 16 bill5_17 bill5_18) bill5_19)) (Slices.D 156 (Slices.T 38 (Slices.U 22 bill5_20 (Slices.D 147 bill5_21 bill5_22)) (Slices.U 22 (Slices.D 147 bill5_23 bill5_24) bill5_25)) bill5_26)))) (Slices.D 138 part5_49 (Slices.T 48 (Slices.U 19 (Slices.T 45 (Slices.D 156 (Slices.U 16 bill5_50 (Slices.D 147 (Slices.U 18 bill5_51 bill5_52) bill5_53)) (Slices.D 165 (Slices.U 16 (Slices.U 14 bill5_54 bill5_55) bill5_56) bill5_57)) (Slices.D 156 (Slices.D 147 bill5_58 bill5_59) bill5_60)) (Slices.D 156 (Slices.U 22 (Slices.T 45 bill5_61 bill5_62) bill5_63) bill5_64)) (Slices.D 156 (Slices.T 52 bill5_65 bill5_66) bill5_67))))

theorem cover_win5 (S H : Cap3) (hs : Chamber3 S) (hm : Chamber3 H)
    (hc : leCap3 (addCap3 S H) (174, 55, 25)) : CoverAt win5 S H :=
  Slices.useRegion (W := win5) (Slices.T 27 (Slices.D 87 bill5_0 (Slices.T 13 bill5_1 bill5_2)) (Slices.D 101 (Slices.U 12 bill5_3 (Slices.D 64 bill5_4 bill5_5)) (Slices.U 12 (Slices.U 6 bill5_6 (Slices.T 41 bill5_7 (Slices.D 138 bill5_8 (Slices.T 48 bill5_9 bill5_10)))) part5_68))) S H hs hm hc

end

end Koala7000.MiddleWindow7000

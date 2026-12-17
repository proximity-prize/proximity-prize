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


private theorem bill4_0 : Slices.Region win4 (0, 0, 0) (173, 13, 24) := Slices.leaf false (by decide +kernel)
private theorem bill4_1 : Slices.Region win4 (0, 14, 0) (93, 27, 24) := Slices.leaf false (by decide +kernel)
private theorem bill4_2 : Slices.Region win4 (94, 14, 0) (173, 27, 12) := Slices.leaf false (by decide +kernel)
private theorem bill4_3 : Slices.Region win4 (94, 14, 13) (173, 27, 24) := Slices.leaf false (by decide +kernel)
private theorem bill4_4 : Slices.Region win4 (0, 28, 0) (64, 55, 24) := Slices.leaf false (by decide +kernel)
private theorem bill4_5 : Slices.Region win4 (65, 28, 0) (100, 55, 12) := Slices.leaf false (by decide +kernel)
private theorem bill4_6 : Slices.Region win4 (65, 28, 13) (100, 55, 24) := Slices.leaf false (by decide +kernel)
private theorem bill4_7 : Slices.Region win4 (101, 28, 0) (173, 55, 6) := Slices.leaf false (by decide +kernel)
private theorem bill4_8 : Slices.Region win4 (101, 28, 7) (173, 41, 12) := Slices.leaf false (by decide +kernel)
private theorem bill4_9 : Slices.Region win4 (101, 42, 7) (137, 55, 12) := Slices.leaf false (by decide +kernel)
private theorem bill4_10 : Slices.Region win4 (138, 42, 7) (173, 45, 12) := Slices.leaf false (by decide +kernel)
private theorem bill4_11 : Slices.Region win4 (138, 46, 7) (173, 48, 12) := Slices.leaf true (by decide +kernel)
private theorem bill4_12 : Slices.Region win4 (138, 49, 7) (173, 55, 12) := Slices.leaf true (by decide +kernel)
private theorem bill4_13 : Slices.Region win4 (101, 28, 13) (137, 34, 24) := Slices.leaf false (by decide +kernel)
private theorem bill4_14 : Slices.Region win4 (101, 35, 13) (137, 41, 18) := Slices.leaf false (by decide +kernel)
private theorem bill4_15 : Slices.Region win4 (101, 35, 19) (119, 41, 24) := Slices.leaf false (by decide +kernel)
private theorem bill4_16 : Slices.Region win4 (120, 35, 19) (128, 38, 24) := Slices.leaf false (by decide +kernel)
private theorem bill4_17 : Slices.Region win4 (129, 35, 19) (137, 38, 21) := Slices.leaf false (by decide +kernel)
private theorem bill4_18 : Slices.Region win4 (129, 35, 22) (137, 38, 24) := Slices.leaf true (by decide +kernel)
private theorem bill4_19 : Slices.Region win4 (120, 39, 19) (128, 41, 21) := Slices.leaf false (by decide +kernel)
private theorem bill4_20 : Slices.Region win4 (129, 39, 19) (137, 41, 21) := Slices.leaf true (by decide +kernel)
private theorem bill4_21 : Slices.Region win4 (120, 39, 22) (137, 41, 24) := Slices.leaf true (by decide +kernel)
private theorem bill4_22 : Slices.Region win4 (138, 28, 13) (155, 34, 18) := Slices.leaf false (by decide +kernel)
private theorem bill4_23 : Slices.Region win4 (138, 28, 19) (155, 31, 24) := Slices.leaf false (by decide +kernel)
private theorem bill4_24 : Slices.Region win4 (138, 32, 19) (155, 34, 21) := Slices.leaf false (by decide +kernel)
private theorem bill4_25 : Slices.Region win4 (138, 32, 22) (155, 34, 24) := Slices.leaf true (by decide +kernel)
private theorem bill4_26 : Slices.Region win4 (138, 35, 13) (155, 41, 15) := Slices.leaf false (by decide +kernel)
private theorem bill4_27 : Slices.Region win4 (138, 35, 16) (155, 38, 18) := Slices.leaf false (by decide +kernel)
private theorem bill4_28 : Slices.Region win4 (138, 39, 16) (155, 41, 18) := Slices.leaf true (by decide +kernel)
private theorem bill4_29 : Slices.Region win4 (138, 35, 19) (155, 38, 21) := Slices.leaf true (by decide +kernel)
private theorem bill4_30 : Slices.Region win4 (138, 35, 22) (155, 38, 24) := Slices.leaf true (by decide +kernel)
private theorem bill4_31 : Slices.Region win4 (138, 39, 19) (155, 41, 24) := Slices.leaf true (by decide +kernel)
private theorem bill4_32 : Slices.Region win4 (156, 28, 13) (164, 41, 18) := Slices.leaf true (by decide +kernel)
private theorem bill4_33 : Slices.Region win4 (156, 28, 19) (164, 41, 24) := Slices.leaf true (by decide +kernel)
private theorem bill4_34 : Slices.Region win4 (165, 28, 13) (173, 41, 24) := Slices.leaf true (by decide +kernel)
private theorem part4_35 : Slices.Region win4 (101, 28, 13) (173, 41, 24) :=
  (Slices.D 137 (Slices.T 34 bill4_13 (Slices.U 18 bill4_14 (Slices.D 119 bill4_15 (Slices.T 38 (Slices.D 128 bill4_16 (Slices.U 21 bill4_17 bill4_18)) (Slices.U 21 (Slices.D 128 bill4_19 bill4_20) bill4_21))))) (Slices.D 155 (Slices.T 34 (Slices.U 18 bill4_22 (Slices.T 31 bill4_23 (Slices.U 21 bill4_24 bill4_25))) (Slices.U 18 (Slices.U 15 bill4_26 (Slices.T 38 bill4_27 bill4_28)) (Slices.T 38 (Slices.U 21 bill4_29 bill4_30) bill4_31))) (Slices.D 164 (Slices.U 18 bill4_32 bill4_33) bill4_34)))
private theorem bill4_36 : Slices.Region win4 (101, 42, 13) (119, 55, 15) := Slices.leaf false (by decide +kernel)
private theorem bill4_37 : Slices.Region win4 (101, 42, 16) (119, 48, 18) := Slices.leaf false (by decide +kernel)
private theorem bill4_38 : Slices.Region win4 (101, 49, 16) (119, 52, 18) := Slices.leaf false (by decide +kernel)
private theorem bill4_39 : Slices.Region win4 (101, 53, 16) (119, 55, 18) := Slices.leaf true (by decide +kernel)
private theorem bill4_40 : Slices.Region win4 (120, 42, 13) (137, 48, 15) := Slices.leaf false (by decide +kernel)
private theorem bill4_41 : Slices.Region win4 (120, 42, 16) (128, 45, 18) := Slices.leaf false (by decide +kernel)
private theorem bill4_42 : Slices.Region win4 (129, 42, 16) (137, 45, 18) := Slices.leaf true (by decide +kernel)
private theorem bill4_43 : Slices.Region win4 (120, 46, 16) (128, 48, 18) := Slices.leaf true (by decide +kernel)
private theorem bill4_44 : Slices.Region win4 (129, 46, 16) (137, 48, 18) := Slices.leaf true (by decide +kernel)
private theorem bill4_45 : Slices.Region win4 (120, 49, 13) (137, 55, 18) := Slices.leaf true (by decide +kernel)
private theorem bill4_46 : Slices.Region win4 (101, 42, 19) (110, 48, 24) := Slices.leaf false (by decide +kernel)
private theorem bill4_47 : Slices.Region win4 (111, 42, 19) (119, 45, 21) := Slices.leaf false (by decide +kernel)
private theorem bill4_48 : Slices.Region win4 (111, 46, 19) (119, 48, 21) := Slices.leaf true (by decide +kernel)
private theorem bill4_49 : Slices.Region win4 (111, 42, 22) (119, 48, 24) := Slices.leaf true (by decide +kernel)
private theorem bill4_50 : Slices.Region win4 (101, 49, 19) (110, 52, 21) := Slices.leaf false (by decide +kernel)
private theorem bill4_51 : Slices.Region win4 (101, 49, 22) (110, 52, 24) := Slices.leaf true (by decide +kernel)
private theorem bill4_52 : Slices.Region win4 (111, 49, 19) (119, 52, 24) := Slices.leaf true (by decide +kernel)
private theorem bill4_53 : Slices.Region win4 (101, 53, 19) (119, 55, 24) := Slices.leaf true (by decide +kernel)
private theorem bill4_54 : Slices.Region win4 (120, 42, 19) (128, 48, 21) := Slices.leaf true (by decide +kernel)
private theorem bill4_55 : Slices.Region win4 (129, 42, 19) (137, 48, 21) := Slices.leaf true (by decide +kernel)
private theorem bill4_56 : Slices.Region win4 (120, 42, 22) (137, 48, 24) := Slices.leaf true (by decide +kernel)
private theorem bill4_57 : Slices.Region win4 (120, 49, 19) (137, 55, 24) := Slices.leaf true (by decide +kernel)
private theorem part4_58 : Slices.Region win4 (101, 42, 13) (137, 55, 24) :=
  (Slices.U 18 (Slices.D 119 (Slices.U 15 bill4_36 (Slices.T 48 bill4_37 (Slices.T 52 bill4_38 bill4_39))) (Slices.T 48 (Slices.U 15 bill4_40 (Slices.T 45 (Slices.D 128 bill4_41 bill4_42) (Slices.D 128 bill4_43 bill4_44))) bill4_45)) (Slices.D 119 (Slices.T 48 (Slices.D 110 bill4_46 (Slices.U 21 (Slices.T 45 bill4_47 bill4_48) bill4_49)) (Slices.T 52 (Slices.D 110 (Slices.U 21 bill4_50 bill4_51) bill4_52) bill4_53)) (Slices.T 48 (Slices.U 21 (Slices.D 128 bill4_54 bill4_55) bill4_56) bill4_57)))
private theorem bill4_59 : Slices.Region win4 (138, 42, 13) (146, 45, 15) := Slices.leaf false (by decide +kernel)
private theorem bill4_60 : Slices.Region win4 (147, 42, 13) (155, 45, 15) := Slices.leaf true (by decide +kernel)
private theorem bill4_61 : Slices.Region win4 (138, 46, 13) (155, 48, 15) := Slices.leaf true (by decide +kernel)
private theorem bill4_62 : Slices.Region win4 (138, 42, 16) (155, 48, 18) := Slices.leaf true (by decide +kernel)
private theorem bill4_63 : Slices.Region win4 (156, 42, 13) (173, 48, 18) := Slices.leaf true (by decide +kernel)
private theorem bill4_64 : Slices.Region win4 (138, 42, 19) (155, 48, 24) := Slices.leaf true (by decide +kernel)
private theorem bill4_65 : Slices.Region win4 (156, 42, 19) (173, 48, 24) := Slices.leaf true (by decide +kernel)
private theorem bill4_66 : Slices.Region win4 (138, 49, 13) (155, 55, 24) := Slices.leaf true (by decide +kernel)
private theorem bill4_67 : Slices.Region win4 (156, 49, 13) (173, 55, 24) := Slices.leaf true (by decide +kernel)
private theorem part4_68 : Slices.Region win4 (0, 0, 0) (173, 55, 24) :=
  (Slices.T 27 (Slices.T 13 bill4_0 (Slices.D 93 bill4_1 (Slices.U 12 bill4_2 bill4_3))) (Slices.D 100 (Slices.D 64 bill4_4 (Slices.U 12 bill4_5 bill4_6)) (Slices.U 12 (Slices.U 6 bill4_7 (Slices.T 41 bill4_8 (Slices.D 137 bill4_9 (Slices.T 48 (Slices.T 45 bill4_10 bill4_11) bill4_12)))) (Slices.T 41 part4_35 (Slices.D 137 part4_58 (Slices.T 48 (Slices.U 18 (Slices.D 155 (Slices.U 15 (Slices.T 45 (Slices.D 146 bill4_59 bill4_60) bill4_61) bill4_62) bill4_63) (Slices.D 155 bill4_64 bill4_65)) (Slices.D 155 bill4_66 bill4_67)))))))

theorem cover_win4 (S H : Cap3) (hs : Chamber3 S) (hm : Chamber3 H)
    (hc : leCap3 (addCap3 S H) (173, 55, 24)) : CoverAt win4 S H :=
  Slices.useRegion (W := win4) part4_68 S H hs hm hc

end

end Koala7000.MiddleWindow7000

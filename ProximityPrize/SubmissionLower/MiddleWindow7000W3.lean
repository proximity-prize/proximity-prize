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


private theorem bill3_0 : Slices.Region win3 (0, 0, 0) (166, 13, 24) := Slices.leaf false (by decide +kernel)
private theorem bill3_1 : Slices.Region win3 (0, 14, 0) (90, 26, 24) := Slices.leaf false (by decide +kernel)
private theorem bill3_2 : Slices.Region win3 (91, 14, 0) (166, 26, 24) := Slices.leaf false (by decide +kernel)
private theorem bill3_3 : Slices.Region win3 (0, 27, 0) (96, 52, 12) := Slices.leaf false (by decide +kernel)
private theorem bill3_4 : Slices.Region win3 (0, 27, 13) (61, 52, 24) := Slices.leaf false (by decide +kernel)
private theorem bill3_5 : Slices.Region win3 (62, 27, 13) (79, 52, 24) := Slices.leaf false (by decide +kernel)
private theorem bill3_6 : Slices.Region win3 (80, 27, 13) (96, 39, 24) := Slices.leaf false (by decide +kernel)
private theorem bill3_7 : Slices.Region win3 (80, 40, 13) (96, 46, 24) := Slices.leaf false (by decide +kernel)
private theorem bill3_8 : Slices.Region win3 (80, 47, 13) (96, 52, 24) := Slices.leaf true (by decide +kernel)
private theorem bill3_9 : Slices.Region win3 (97, 27, 0) (166, 52, 6) := Slices.leaf false (by decide +kernel)
private theorem bill3_10 : Slices.Region win3 (97, 27, 7) (166, 39, 12) := Slices.leaf false (by decide +kernel)
private theorem bill3_11 : Slices.Region win3 (97, 40, 7) (131, 52, 12) := Slices.leaf false (by decide +kernel)
private theorem bill3_12 : Slices.Region win3 (132, 40, 7) (166, 52, 12) := Slices.leaf true (by decide +kernel)
private theorem bill3_13 : Slices.Region win3 (97, 27, 13) (131, 33, 24) := Slices.leaf false (by decide +kernel)
private theorem bill3_14 : Slices.Region win3 (97, 34, 13) (114, 39, 24) := Slices.leaf false (by decide +kernel)
private theorem bill3_15 : Slices.Region win3 (115, 34, 13) (131, 39, 18) := Slices.leaf false (by decide +kernel)
private theorem bill3_16 : Slices.Region win3 (115, 34, 19) (131, 39, 24) := Slices.leaf true (by decide +kernel)
private theorem bill3_17 : Slices.Region win3 (132, 27, 13) (149, 33, 18) := Slices.leaf false (by decide +kernel)
private theorem bill3_18 : Slices.Region win3 (132, 34, 13) (149, 39, 15) := Slices.leaf true (by decide +kernel)
private theorem bill3_19 : Slices.Region win3 (132, 34, 16) (149, 39, 18) := Slices.leaf true (by decide +kernel)
private theorem bill3_20 : Slices.Region win3 (132, 27, 19) (149, 33, 24) := Slices.leaf true (by decide +kernel)
private theorem bill3_21 : Slices.Region win3 (132, 34, 19) (149, 39, 24) := Slices.leaf true (by decide +kernel)
private theorem bill3_22 : Slices.Region win3 (150, 27, 13) (166, 39, 24) := Slices.leaf true (by decide +kernel)
private theorem bill3_23 : Slices.Region win3 (97, 40, 13) (114, 43, 18) := Slices.leaf false (by decide +kernel)
private theorem bill3_24 : Slices.Region win3 (115, 40, 13) (131, 43, 15) := Slices.leaf false (by decide +kernel)
private theorem bill3_25 : Slices.Region win3 (115, 40, 16) (131, 43, 18) := Slices.leaf true (by decide +kernel)
private theorem bill3_26 : Slices.Region win3 (97, 44, 13) (114, 46, 18) := Slices.leaf false (by decide +kernel)
private theorem bill3_27 : Slices.Region win3 (115, 44, 13) (131, 46, 18) := Slices.leaf true (by decide +kernel)
private theorem bill3_28 : Slices.Region win3 (97, 40, 19) (105, 46, 24) := Slices.leaf true (by decide +kernel)
private theorem bill3_29 : Slices.Region win3 (106, 40, 19) (114, 46, 24) := Slices.leaf true (by decide +kernel)
private theorem bill3_30 : Slices.Region win3 (115, 40, 19) (131, 46, 24) := Slices.leaf true (by decide +kernel)
private theorem bill3_31 : Slices.Region win3 (97, 47, 13) (131, 52, 24) := Slices.leaf true (by decide +kernel)
private theorem bill3_32 : Slices.Region win3 (132, 40, 13) (166, 46, 18) := Slices.leaf true (by decide +kernel)
private theorem bill3_33 : Slices.Region win3 (132, 40, 19) (166, 46, 24) := Slices.leaf true (by decide +kernel)
private theorem bill3_34 : Slices.Region win3 (132, 47, 13) (166, 52, 24) := Slices.leaf true (by decide +kernel)
private theorem part3_35 : Slices.Region win3 (97, 27, 13) (166, 52, 24) :=
  (Slices.T 39 (Slices.D 131 (Slices.T 33 bill3_13 (Slices.D 114 bill3_14 (Slices.U 18 bill3_15 bill3_16))) (Slices.D 149 (Slices.U 18 (Slices.T 33 bill3_17 (Slices.U 15 bill3_18 bill3_19)) (Slices.T 33 bill3_20 bill3_21)) bill3_22)) (Slices.D 131 (Slices.T 46 (Slices.U 18 (Slices.T 43 (Slices.D 114 bill3_23 (Slices.U 15 bill3_24 bill3_25)) (Slices.D 114 bill3_26 bill3_27)) (Slices.D 114 (Slices.D 105 bill3_28 bill3_29) bill3_30)) bill3_31) (Slices.T 46 (Slices.U 18 bill3_32 bill3_33) bill3_34)))

theorem cover_win3 (S H : Cap3) (hs : Chamber3 S) (hm : Chamber3 H)
    (hc : leCap3 (addCap3 S H) (166, 52, 24)) : CoverAt win3 S H :=
  Slices.useRegion (W := win3) (Slices.T 26 (Slices.T 13 bill3_0 (Slices.D 90 bill3_1 bill3_2)) (Slices.D 96 (Slices.U 12 bill3_3 (Slices.D 61 bill3_4 (Slices.D 79 bill3_5 (Slices.T 39 bill3_6 (Slices.T 46 bill3_7 bill3_8))))) (Slices.U 12 (Slices.U 6 bill3_9 (Slices.T 39 bill3_10 (Slices.D 131 bill3_11 bill3_12))) part3_35))) S H hs hm hc

end

end Koala7000.MiddleWindow7000

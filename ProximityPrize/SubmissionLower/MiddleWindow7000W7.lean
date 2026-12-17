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


private theorem bill7_0 : Slices.Region win7 (0, 0, 0) (148, 11, 20) := Slices.leaf false (by decide +kernel)
private theorem bill7_1 : Slices.Region win7 (0, 12, 0) (148, 23, 20) := Slices.leaf false (by decide +kernel)
private theorem bill7_2 : Slices.Region win7 (0, 24, 0) (148, 35, 10) := Slices.leaf false (by decide +kernel)
private theorem bill7_3 : Slices.Region win7 (0, 36, 0) (148, 46, 10) := Slices.leaf false (by decide +kernel)
private theorem bill7_4 : Slices.Region win7 (0, 24, 11) (86, 46, 20) := Slices.leaf false (by decide +kernel)
private theorem bill7_5 : Slices.Region win7 (87, 24, 11) (117, 35, 20) := Slices.leaf false (by decide +kernel)
private theorem bill7_6 : Slices.Region win7 (118, 24, 11) (133, 29, 20) := Slices.leaf false (by decide +kernel)
private theorem bill7_7 : Slices.Region win7 (118, 30, 11) (133, 35, 15) := Slices.leaf false (by decide +kernel)
private theorem bill7_8 : Slices.Region win7 (118, 30, 16) (133, 35, 20) := Slices.leaf true (by decide +kernel)
private theorem bill7_9 : Slices.Region win7 (134, 24, 11) (148, 35, 20) := Slices.leaf true (by decide +kernel)
private theorem bill7_10 : Slices.Region win7 (87, 36, 11) (117, 46, 15) := Slices.leaf false (by decide +kernel)
private theorem bill7_11 : Slices.Region win7 (87, 36, 16) (102, 46, 20) := Slices.leaf false (by decide +kernel)
private theorem bill7_12 : Slices.Region win7 (103, 36, 16) (117, 46, 20) := Slices.leaf true (by decide +kernel)
private theorem bill7_13 : Slices.Region win7 (118, 36, 11) (125, 46, 15) := Slices.leaf true (by decide +kernel)
private theorem bill7_14 : Slices.Region win7 (126, 36, 11) (133, 46, 15) := Slices.leaf true (by decide +kernel)
private theorem bill7_15 : Slices.Region win7 (134, 36, 11) (148, 46, 15) := Slices.leaf true (by decide +kernel)
private theorem bill7_16 : Slices.Region win7 (118, 36, 16) (148, 46, 20) := Slices.leaf true (by decide +kernel)

theorem cover_win7 (S H : Cap3) (hs : Chamber3 S) (hm : Chamber3 H)
    (hc : leCap3 (addCap3 S H) (148, 46, 20)) : CoverAt win7 S H :=
  Slices.useRegion (W := win7) (Slices.T 23 (Slices.T 11 bill7_0 bill7_1) (Slices.U 10 (Slices.T 35 bill7_2 bill7_3) (Slices.D 86 bill7_4 (Slices.T 35 (Slices.D 117 bill7_5 (Slices.D 133 (Slices.T 29 bill7_6 (Slices.U 15 bill7_7 bill7_8)) bill7_9)) (Slices.D 117 (Slices.U 15 bill7_10 (Slices.D 102 bill7_11 bill7_12)) (Slices.U 15 (Slices.D 133 (Slices.D 125 bill7_13 bill7_14) bill7_15) bill7_16)))))) S H hs hm hc

end

end Koala7000.MiddleWindow7000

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


private theorem bill6_0 : Slices.Region win6 (0, 0, 0) (147, 11, 20) := Slices.leaf false (by decide +kernel)
private theorem bill6_1 : Slices.Region win6 (0, 12, 0) (147, 23, 20) := Slices.leaf false (by decide +kernel)
private theorem bill6_2 : Slices.Region win6 (0, 24, 0) (85, 46, 20) := Slices.leaf false (by decide +kernel)
private theorem bill6_3 : Slices.Region win6 (86, 24, 0) (147, 46, 10) := Slices.leaf false (by decide +kernel)
private theorem bill6_4 : Slices.Region win6 (86, 24, 11) (116, 35, 20) := Slices.leaf false (by decide +kernel)
private theorem bill6_5 : Slices.Region win6 (117, 24, 11) (132, 35, 20) := Slices.leaf false (by decide +kernel)
private theorem bill6_6 : Slices.Region win6 (133, 24, 11) (147, 35, 20) := Slices.leaf true (by decide +kernel)
private theorem bill6_7 : Slices.Region win6 (86, 36, 11) (116, 46, 15) := Slices.leaf false (by decide +kernel)
private theorem bill6_8 : Slices.Region win6 (86, 36, 16) (101, 46, 20) := Slices.leaf false (by decide +kernel)
private theorem bill6_9 : Slices.Region win6 (102, 36, 16) (116, 46, 20) := Slices.leaf true (by decide +kernel)
private theorem bill6_10 : Slices.Region win6 (117, 36, 11) (147, 46, 15) := Slices.leaf true (by decide +kernel)
private theorem bill6_11 : Slices.Region win6 (117, 36, 16) (147, 46, 20) := Slices.leaf true (by decide +kernel)

theorem cover_win6 (S H : Cap3) (hs : Chamber3 S) (hm : Chamber3 H)
    (hc : leCap3 (addCap3 S H) (147, 46, 20)) : CoverAt win6 S H :=
  Slices.useRegion (W := win6) (Slices.T 23 (Slices.T 11 bill6_0 bill6_1) (Slices.D 85 bill6_2 (Slices.U 10 bill6_3 (Slices.T 35 (Slices.D 116 bill6_4 (Slices.D 132 bill6_5 bill6_6)) (Slices.D 116 (Slices.U 15 bill6_7 (Slices.D 101 bill6_8 bill6_9)) (Slices.U 15 bill6_10 bill6_11)))))) S H hs hm hc

end

end Koala7000.MiddleWindow7000

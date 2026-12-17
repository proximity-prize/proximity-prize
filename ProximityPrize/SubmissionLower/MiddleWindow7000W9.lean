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


private theorem bill9_0 : Slices.Region win9 (0, 0, 0) (147, 23, 21) := Slices.leaf false (by decide +kernel)
private theorem bill9_1 : Slices.Region win9 (0, 24, 0) (147, 46, 10) := Slices.leaf false (by decide +kernel)
private theorem bill9_2 : Slices.Region win9 (0, 24, 11) (85, 46, 21) := Slices.leaf false (by decide +kernel)
private theorem bill9_3 : Slices.Region win9 (86, 24, 11) (147, 35, 21) := Slices.leaf false (by decide +kernel)
private theorem bill9_4 : Slices.Region win9 (86, 36, 11) (116, 46, 16) := Slices.leaf false (by decide +kernel)
private theorem bill9_5 : Slices.Region win9 (86, 36, 17) (101, 46, 21) := Slices.leaf false (by decide +kernel)
private theorem bill9_6 : Slices.Region win9 (102, 36, 17) (116, 46, 19) := Slices.leaf false (by decide +kernel)
private theorem bill9_7 : Slices.Region win9 (102, 36, 20) (116, 46, 21) := Slices.leaf true (by decide +kernel)
private theorem bill9_8 : Slices.Region win9 (117, 36, 11) (147, 46, 13) := Slices.leaf false (by decide +kernel)
private theorem bill9_9 : Slices.Region win9 (117, 36, 14) (132, 46, 16) := Slices.leaf false (by decide +kernel)
private theorem bill9_10 : Slices.Region win9 (133, 36, 14) (147, 46, 16) := Slices.leaf true (by decide +kernel)
private theorem bill9_11 : Slices.Region win9 (117, 36, 17) (147, 46, 21) := Slices.leaf true (by decide +kernel)

theorem cover_win9 (S H : Cap3) (hs : Chamber3 S) (hm : Chamber3 H)
    (hc : leCap3 (addCap3 S H) (147, 46, 21)) : CoverAt win9 S H :=
  Slices.useRegion (W := win9) (Slices.T 23 bill9_0 (Slices.U 10 bill9_1 (Slices.D 85 bill9_2 (Slices.T 35 bill9_3 (Slices.D 116 (Slices.U 16 bill9_4 (Slices.D 101 bill9_5 (Slices.U 19 bill9_6 bill9_7))) (Slices.U 16 (Slices.U 13 bill9_8 (Slices.D 132 bill9_9 bill9_10)) bill9_11)))))) S H hs hm hc

end

end Koala7000.MiddleWindow7000

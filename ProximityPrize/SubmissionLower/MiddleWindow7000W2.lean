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


private theorem bill2_0 : Slices.Region win2 (0, 0, 0) (186, 15, 27) := Slices.leaf false (by decide +kernel)
private theorem bill2_1 : Slices.Region win2 (0, 16, 0) (186, 30, 27) := Slices.leaf false (by decide +kernel)
private theorem bill2_2 : Slices.Region win2 (0, 31, 0) (108, 60, 13) := Slices.leaf false (by decide +kernel)
private theorem bill2_3 : Slices.Region win2 (0, 31, 14) (108, 60, 27) := Slices.leaf false (by decide +kernel)
private theorem bill2_4 : Slices.Region win2 (109, 31, 0) (186, 60, 6) := Slices.leaf false (by decide +kernel)
private theorem bill2_5 : Slices.Region win2 (109, 31, 7) (186, 45, 13) := Slices.leaf false (by decide +kernel)
private theorem bill2_6 : Slices.Region win2 (109, 46, 7) (186, 53, 13) := Slices.leaf false (by decide +kernel)
private theorem bill2_7 : Slices.Region win2 (109, 54, 7) (186, 60, 13) := Slices.leaf true (by decide +kernel)
private theorem bill2_8 : Slices.Region win2 (109, 31, 14) (147, 45, 27) := Slices.leaf false (by decide +kernel)
private theorem bill2_9 : Slices.Region win2 (148, 31, 14) (167, 38, 27) := Slices.leaf false (by decide +kernel)
private theorem bill2_10 : Slices.Region win2 (148, 39, 14) (167, 45, 20) := Slices.leaf false (by decide +kernel)
private theorem bill2_11 : Slices.Region win2 (148, 39, 21) (167, 45, 27) := Slices.leaf true (by decide +kernel)
private theorem bill2_12 : Slices.Region win2 (168, 31, 14) (177, 45, 20) := Slices.leaf true (by decide +kernel)
private theorem bill2_13 : Slices.Region win2 (168, 31, 21) (177, 45, 27) := Slices.leaf true (by decide +kernel)
private theorem bill2_14 : Slices.Region win2 (178, 31, 14) (186, 45, 27) := Slices.leaf true (by decide +kernel)
private theorem bill2_15 : Slices.Region win2 (109, 46, 14) (147, 53, 20) := Slices.leaf false (by decide +kernel)
private theorem bill2_16 : Slices.Region win2 (109, 46, 21) (128, 53, 27) := Slices.leaf false (by decide +kernel)
private theorem bill2_17 : Slices.Region win2 (129, 46, 21) (147, 53, 24) := Slices.leaf true (by decide +kernel)
private theorem bill2_18 : Slices.Region win2 (129, 46, 25) (147, 53, 27) := Slices.leaf true (by decide +kernel)
private theorem bill2_19 : Slices.Region win2 (148, 46, 14) (167, 49, 17) := Slices.leaf false (by decide +kernel)
private theorem bill2_20 : Slices.Region win2 (148, 46, 18) (167, 49, 20) := Slices.leaf true (by decide +kernel)
private theorem bill2_21 : Slices.Region win2 (148, 50, 14) (167, 53, 20) := Slices.leaf true (by decide +kernel)
private theorem bill2_22 : Slices.Region win2 (168, 46, 14) (186, 53, 20) := Slices.leaf true (by decide +kernel)
private theorem bill2_23 : Slices.Region win2 (148, 46, 21) (167, 53, 27) := Slices.leaf true (by decide +kernel)
private theorem bill2_24 : Slices.Region win2 (168, 46, 21) (186, 53, 27) := Slices.leaf true (by decide +kernel)
private theorem bill2_25 : Slices.Region win2 (109, 54, 14) (128, 60, 27) := Slices.leaf true (by decide +kernel)
private theorem bill2_26 : Slices.Region win2 (129, 54, 14) (147, 60, 27) := Slices.leaf true (by decide +kernel)
private theorem bill2_27 : Slices.Region win2 (148, 54, 14) (186, 60, 27) := Slices.leaf true (by decide +kernel)
private theorem part2_28 : Slices.Region win2 (109, 31, 0) (186, 60, 27) :=
  (Slices.U 13 (Slices.U 6 bill2_4 (Slices.T 45 bill2_5 (Slices.T 53 bill2_6 bill2_7))) (Slices.T 45 (Slices.D 147 bill2_8 (Slices.D 167 (Slices.T 38 bill2_9 (Slices.U 20 bill2_10 bill2_11)) (Slices.D 177 (Slices.U 20 bill2_12 bill2_13) bill2_14))) (Slices.T 53 (Slices.D 147 (Slices.U 20 bill2_15 (Slices.D 128 bill2_16 (Slices.U 24 bill2_17 bill2_18))) (Slices.U 20 (Slices.D 167 (Slices.T 49 (Slices.U 17 bill2_19 bill2_20) bill2_21) bill2_22) (Slices.D 167 bill2_23 bill2_24))) (Slices.D 147 (Slices.D 128 bill2_25 bill2_26) bill2_27))))

theorem cover_win2 (S H : Cap3) (hs : Chamber3 S) (hm : Chamber3 H)
    (hc : leCap3 (addCap3 S H) (186, 60, 27)) : CoverAt win2 S H :=
  Slices.useRegion (W := win2) (Slices.T 30 (Slices.T 15 bill2_0 bill2_1) (Slices.D 108 (Slices.U 13 bill2_2 bill2_3) part2_28)) S H hs hm hc

end

end Koala7000.MiddleWindow7000

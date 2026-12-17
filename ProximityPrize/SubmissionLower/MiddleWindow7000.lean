import ProximityPrize.SubmissionLower.Cascade26A
import ProximityPrize.SubmissionLower.MasterBridge7000

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 24000

/-!
# Middle Window Assembly (`[1641, 3300]`) for KoalaBear `70.03` Bits

Instantiates `MiddleBanks7000.middle_banks_7000` across the six middle windows
`win0`..`win5` covering every overhead `1641 ≤ M.overhead ≤ 3300`, strips static
content from the two-pole donors `(H0, H1)` via `FloorBeforeFrob7000.stripStaticContent5`,
covers the static and moving caps of the second donor by finite inequalities, and
exports `middle_window_3215 : IsolatedJet22JSpec → MiddleWindow3215`.
-/

namespace Koala7000.MiddleWindow7000

open Koala7000.Protocol
open Koala7000.MiddleBanks (WindowCert MiddleBanksData middle_banks_7000 win win0 win1 win2 win3 win4 win5)
open Koala7000.Bezout3Cap
open Koala7000.StaticDiff (IsZFree zCoeff T7000 b7000 hasCap3_mono)
open Koala7000.StaticSurface
open Koala7000.FloorBeforeFrob
open Koala7000.Cascade26A
open Koala7000.IsolatedJet22J
open Koala7000.Closing
open Koala6971.Order2 (Source2 evalAt2 sourceHasse2)

noncomputable section

abbrev K := K1.K
abbrev L := K1_14.L

/-- Pure-`Nat` verifier for one certificate box: checks static-weight bounds `< p7000`,
all 10-stage ladder guards (`ladderGuardsBool`), and `ladderBoundNat ≤ midBudget7000`. -/
def boxCertOK (W : WindowCert) (C0 C1 C0_stat C1_stat : Cap3)
    (B0 g0 B1 g1 : ℕ) (selfCascade : Bool) : Bool :=
  decide (W.h0.S * T7000 + 2 * W.hi * (W.h0.D + W.h0.w) ≤ p7000) &&
  decide (W.h1.S * T7000 + 2 * W.hi * (W.h1.D + W.h1.w) ≤ p7000) &&
  ladderGuardsBool W.hi W.ones C0 C1 C0_stat C1_stat B0 g0 B1 g1 &&
  decide (ladderBoundNat (b7000 + W.hi) W.ones C0 C1 C0_stat C1_stat B0 g0 B1 g1 selfCascade ≤ midBudget7000)


/-- Static and moving caps for the second donor, with both admissible applications of
the ladder. The first child uses the two different donors. The second reuses the
second donor and accounts for its static contribution only once. -/
private def CoverAt (W : WindowCert) (S H : Cap3) : Prop :=
  ∃ s m : Cap3, leCap3 S s ∧ leCap3 H m ∧
    (boxCertOK W (W.h0.D, W.h0.t, W.h0.u) m (W.h0.D, W.h0.t, W.h0.u) s
       W.h0.A W.h0.g W.h1.A W.h1.g false = true ∨
     boxCertOK W m m s s W.h1.A W.h1.g W.h1.A W.h1.g true = true)

private theorem box_0_0 : boxCertOK win0 (69, 21, 9) (139, 44, 18) (69, 21, 9) (118, 35, 18) 73 1 143 15 false = true := by decide +kernel
private theorem box_0_1 : boxCertOK win0 (69, 21, 9) (103, 8, 8) (69, 21, 9) (76, 38, 18) 73 1 143 15 false = true := by decide +kernel
private theorem box_0_2 : boxCertOK win0 (62, 8, 8) (62, 8, 8) (118, 38, 18) (118, 38, 18) 143 15 143 15 true = true := by decide +kernel
private theorem box_0_3 : boxCertOK win0 (100, 5, 5) (100, 5, 5) (118, 44, 18) (118, 44, 18) 143 15 143 15 true = true := by decide +kernel
private theorem box_0_4 : boxCertOK win0 (20, 20, 18) (20, 20, 18) (139, 44, 8) (139, 44, 8) 143 15 143 15 true = true := by decide +kernel
private theorem box_0_5 : boxCertOK win0 (20, 20, 9) (20, 20, 9) (139, 44, 18) (139, 44, 18) 143 15 143 15 true = true := by decide +kernel

private theorem cover_win0 (S H : Cap3) (hs : Chamber3 S) (hm : Chamber3 H)
    (hc : leCap3 (addCap3 S H) (139, 44, 18)) : CoverAt win0 S H := by
  obtain ⟨hsu, hst⟩ := hs
  obtain ⟨hmu, hmt⟩ := hm
  obtain ⟨hd, ht, hu⟩ : S.1 + H.1 ≤ 139 ∧ S.2.1 + H.2.1 ≤ 44 ∧ S.2.2 + H.2.2 ≤ 18 := hc
  by_cases hsplit0 : S.1 ≤ 118
  · by_cases hsplit0 : S.2.1 ≤ 38
    · by_cases hsplit0 : S.2.1 ≤ 35
      · exact ⟨(118, 35, 18), (139, 44, 18),
          ⟨by change S.1 ≤ 118; omega, by change S.2.1 ≤ 35; omega, by change S.2.2 ≤ 18; omega⟩,
          ⟨by change H.1 ≤ 139; omega, by change H.2.1 ≤ 44; omega, by change H.2.2 ≤ 18; omega⟩, Or.inl box_0_0⟩
      · by_cases hsplit1 : S.1 ≤ 76
        · exact ⟨(76, 38, 18), (103, 8, 8),
            ⟨by change S.1 ≤ 76; omega, by change S.2.1 ≤ 38; omega, by change S.2.2 ≤ 18; omega⟩,
            ⟨by change H.1 ≤ 103; omega, by change H.2.1 ≤ 8; omega, by change H.2.2 ≤ 8; omega⟩, Or.inl box_0_1⟩
        · exact ⟨(118, 38, 18), (62, 8, 8),
            ⟨by change S.1 ≤ 118; omega, by change S.2.1 ≤ 38; omega, by change S.2.2 ≤ 18; omega⟩,
            ⟨by change H.1 ≤ 62; omega, by change H.2.1 ≤ 8; omega, by change H.2.2 ≤ 8; omega⟩, Or.inr box_0_2⟩
    · exact ⟨(118, 44, 18), (100, 5, 5),
        ⟨by change S.1 ≤ 118; omega, by change S.2.1 ≤ 44; omega, by change S.2.2 ≤ 18; omega⟩,
        ⟨by change H.1 ≤ 100; omega, by change H.2.1 ≤ 5; omega, by change H.2.2 ≤ 5; omega⟩, Or.inr box_0_3⟩
  · by_cases hsplit4 : S.2.2 ≤ 8
    · exact ⟨(139, 44, 8), (20, 20, 18),
        ⟨by change S.1 ≤ 139; omega, by change S.2.1 ≤ 44; omega, by change S.2.2 ≤ 8; omega⟩,
        ⟨by change H.1 ≤ 20; omega, by change H.2.1 ≤ 20; omega, by change H.2.2 ≤ 18; omega⟩, Or.inr box_0_4⟩
    · exact ⟨(139, 44, 18), (20, 20, 9),
        ⟨by change S.1 ≤ 139; omega, by change S.2.1 ≤ 44; omega, by change S.2.2 ≤ 18; omega⟩,
        ⟨by change H.1 ≤ 20; omega, by change H.2.1 ≤ 20; omega, by change H.2.2 ≤ 9; omega⟩, Or.inr box_0_5⟩

private theorem box_1_0 : boxCertOK win1 (63, 19, 8) (143, 45, 20) (63, 19, 8) (126, 33, 20) 68 1 134 14 false = true := by decide +kernel
private theorem box_1_1 : boxCertOK win1 (63, 19, 8) (109, 11, 11) (63, 19, 8) (89, 45, 20) 68 1 134 14 false = true := by decide +kernel
private theorem box_1_2 : boxCertOK win1 (53, 11, 11) (53, 11, 11) (126, 45, 20) (126, 45, 20) 134 14 134 14 true = true := by decide +kernel
private theorem box_1_3 : boxCertOK win1 (16, 16, 16) (16, 16, 16) (143, 45, 20) (143, 45, 20) 134 14 134 14 true = true := by decide +kernel

private theorem cover_win1 (S H : Cap3) (hs : Chamber3 S) (hm : Chamber3 H)
    (hc : leCap3 (addCap3 S H) (143, 45, 20)) : CoverAt win1 S H := by
  obtain ⟨hsu, hst⟩ := hs
  obtain ⟨hmu, hmt⟩ := hm
  obtain ⟨hd, ht, hu⟩ : S.1 + H.1 ≤ 143 ∧ S.2.1 + H.2.1 ≤ 45 ∧ S.2.2 + H.2.2 ≤ 20 := hc
  by_cases hsplit0 : S.1 ≤ 126
  · by_cases hsplit0 : S.2.1 ≤ 33
    · exact ⟨(126, 33, 20), (143, 45, 20),
        ⟨by change S.1 ≤ 126; omega, by change S.2.1 ≤ 33; omega, by change S.2.2 ≤ 20; omega⟩,
        ⟨by change H.1 ≤ 143; omega, by change H.2.1 ≤ 45; omega, by change H.2.2 ≤ 20; omega⟩, Or.inl box_1_0⟩
    · by_cases hsplit1 : S.1 ≤ 89
      · exact ⟨(89, 45, 20), (109, 11, 11),
          ⟨by change S.1 ≤ 89; omega, by change S.2.1 ≤ 45; omega, by change S.2.2 ≤ 20; omega⟩,
          ⟨by change H.1 ≤ 109; omega, by change H.2.1 ≤ 11; omega, by change H.2.2 ≤ 11; omega⟩, Or.inl box_1_1⟩
      · exact ⟨(126, 45, 20), (53, 11, 11),
          ⟨by change S.1 ≤ 126; omega, by change S.2.1 ≤ 45; omega, by change S.2.2 ≤ 20; omega⟩,
          ⟨by change H.1 ≤ 53; omega, by change H.2.1 ≤ 11; omega, by change H.2.2 ≤ 11; omega⟩, Or.inr box_1_2⟩
  · exact ⟨(143, 45, 20), (16, 16, 16),
      ⟨by change S.1 ≤ 143; omega, by change S.2.1 ≤ 45; omega, by change S.2.2 ≤ 20; omega⟩,
      ⟨by change H.1 ≤ 16; omega, by change H.2.1 ≤ 16; omega, by change H.2.2 ≤ 16; omega⟩, Or.inr box_1_3⟩

private theorem box_2_0 : boxCertOK win2 (53, 16, 6) (148, 46, 20) (53, 16, 6) (148, 33, 9) 74 1 143 15 false = true := by decide +kernel
private theorem box_2_1 : boxCertOK win2 (53, 16, 6) (138, 36, 10) (53, 16, 6) (148, 33, 20) 74 1 143 15 false = true := by decide +kernel
private theorem box_2_2 : boxCertOK win2 (53, 16, 6) (114, 12, 12) (53, 16, 6) (117, 46, 20) 74 1 143 15 false = true := by decide +kernel
private theorem box_2_3 : boxCertOK win2 (30, 12, 12) (30, 12, 12) (124, 46, 20) (124, 46, 20) 143 15 143 15 true = true := by decide +kernel
private theorem box_2_4 : boxCertOK win2 (23, 12, 12) (23, 12, 12) (136, 46, 20) (136, 46, 20) 143 15 143 15 true = true := by decide +kernel
private theorem box_2_5 : boxCertOK win2 (11, 11, 11) (11, 11, 11) (148, 46, 20) (148, 46, 20) 143 15 143 15 true = true := by decide +kernel

private theorem cover_win2 (S H : Cap3) (hs : Chamber3 S) (hm : Chamber3 H)
    (hc : leCap3 (addCap3 S H) (148, 46, 20)) : CoverAt win2 S H := by
  obtain ⟨hsu, hst⟩ := hs
  obtain ⟨hmu, hmt⟩ := hm
  obtain ⟨hd, ht, hu⟩ : S.1 + H.1 ≤ 148 ∧ S.2.1 + H.2.1 ≤ 46 ∧ S.2.2 + H.2.2 ≤ 20 := hc
  by_cases hsplit0 : S.2.1 ≤ 33
  · by_cases hsplit0 : S.2.2 ≤ 9
    · exact ⟨(148, 33, 9), (148, 46, 20),
        ⟨by change S.1 ≤ 148; omega, by change S.2.1 ≤ 33; omega, by change S.2.2 ≤ 9; omega⟩,
        ⟨by change H.1 ≤ 148; omega, by change H.2.1 ≤ 46; omega, by change H.2.2 ≤ 20; omega⟩, Or.inl box_2_0⟩
    · exact ⟨(148, 33, 20), (138, 36, 10),
        ⟨by change S.1 ≤ 148; omega, by change S.2.1 ≤ 33; omega, by change S.2.2 ≤ 20; omega⟩,
        ⟨by change H.1 ≤ 138; omega, by change H.2.1 ≤ 36; omega, by change H.2.2 ≤ 10; omega⟩, Or.inl box_2_1⟩
  · by_cases hsplit2 : S.1 ≤ 124
    · by_cases hsplit2 : S.1 ≤ 117
      · exact ⟨(117, 46, 20), (114, 12, 12),
          ⟨by change S.1 ≤ 117; omega, by change S.2.1 ≤ 46; omega, by change S.2.2 ≤ 20; omega⟩,
          ⟨by change H.1 ≤ 114; omega, by change H.2.1 ≤ 12; omega, by change H.2.2 ≤ 12; omega⟩, Or.inl box_2_2⟩
      · exact ⟨(124, 46, 20), (30, 12, 12),
          ⟨by change S.1 ≤ 124; omega, by change S.2.1 ≤ 46; omega, by change S.2.2 ≤ 20; omega⟩,
          ⟨by change H.1 ≤ 30; omega, by change H.2.1 ≤ 12; omega, by change H.2.2 ≤ 12; omega⟩, Or.inr box_2_3⟩
    · by_cases hsplit4 : S.1 ≤ 136
      · exact ⟨(136, 46, 20), (23, 12, 12),
          ⟨by change S.1 ≤ 136; omega, by change S.2.1 ≤ 46; omega, by change S.2.2 ≤ 20; omega⟩,
          ⟨by change H.1 ≤ 23; omega, by change H.2.1 ≤ 12; omega, by change H.2.2 ≤ 12; omega⟩, Or.inr box_2_4⟩
      · exact ⟨(148, 46, 20), (11, 11, 11),
          ⟨by change S.1 ≤ 148; omega, by change S.2.1 ≤ 46; omega, by change S.2.2 ≤ 20; omega⟩,
          ⟨by change H.1 ≤ 11; omega, by change H.2.1 ≤ 11; omega, by change H.2.2 ≤ 11; omega⟩, Or.inr box_2_5⟩

private theorem box_3_0 : boxCertOK win3 (49, 15, 6) (128, 40, 17) (49, 15, 6) (128, 12, 4) 69 1 129 12 false = true := by decide +kernel
private theorem box_3_1 : boxCertOK win3 (49, 15, 6) (123, 35, 12) (49, 15, 6) (128, 12, 9) 69 1 129 12 false = true := by decide +kernel
private theorem box_3_2 : boxCertOK win3 (49, 15, 6) (115, 27, 17) (49, 15, 6) (70, 20, 9) 69 1 129 12 false = true := by decide +kernel
private theorem box_3_3 : boxCertOK win3 (49, 15, 6) (57, 27, 17) (49, 15, 6) (128, 20, 9) 69 1 129 12 false = true := by decide +kernel
private theorem box_3_4 : boxCertOK win3 (49, 15, 6) (107, 19, 17) (49, 15, 6) (128, 29, 5) 69 1 129 12 false = true := by decide +kernel
private theorem box_3_5 : boxCertOK win3 (49, 15, 6) (107, 19, 11) (49, 15, 6) (65, 29, 9) 69 1 129 12 false = true := by decide +kernel
private theorem box_3_6 : boxCertOK win3 (49, 15, 6) (62, 19, 11) (49, 15, 6) (110, 29, 9) 69 1 129 12 false = true := by decide +kernel
private theorem box_3_7 : boxCertOK win3 (17, 17, 11) (17, 17, 11) (128, 29, 9) (128, 29, 9) 129 12 129 12 true = true := by decide +kernel
private theorem box_3_8 : boxCertOK win3 (49, 15, 6) (118, 30, 7) (49, 15, 6) (68, 29, 17) 69 1 129 12 false = true := by decide +kernel
private theorem box_3_9 : boxCertOK win3 (49, 15, 6) (59, 30, 7) (49, 15, 6) (107, 21, 17) 69 1 129 12 false = true := by decide +kernel
private theorem box_3_10 : boxCertOK win3 (49, 15, 6) (59, 18, 7) (49, 15, 6) (78, 29, 17) 69 1 129 12 false = true := by decide +kernel
private theorem box_3_11 : boxCertOK win3 (49, 15, 6) (49, 18, 7) (49, 15, 6) (97, 29, 11) 69 1 129 12 false = true := by decide +kernel
private theorem box_3_12 : boxCertOK win3 (49, 15, 6) (49, 18, 5) (49, 15, 6) (91, 26, 15) 69 1 129 12 false = true := by decide +kernel
private theorem box_3_13 : boxCertOK win3 (49, 13, 5) (49, 13, 5) (91, 27, 15) (91, 27, 15) 129 12 129 12 true = true := by decide +kernel
private theorem box_3_14 : boxCertOK win3 (36, 18, 5) (36, 18, 5) (97, 27, 15) (97, 27, 15) 129 12 129 12 true = true := by decide +kernel
private theorem box_3_15 : boxCertOK win3 (49, 12, 5) (49, 12, 5) (97, 29, 15) (97, 29, 15) 129 12 129 12 true = true := by decide +kernel
private theorem box_3_16 : boxCertOK win3 (30, 18, 7) (30, 18, 7) (98, 25, 15) (98, 25, 15) 129 12 129 12 true = true := by decide +kernel
private theorem box_3_17 : boxCertOK win3 (30, 14, 7) (30, 14, 7) (98, 29, 15) (98, 29, 15) 129 12 129 12 true = true := by decide +kernel
private theorem box_3_18 : boxCertOK win3 (49, 18, 1) (49, 18, 1) (88, 29, 17) (88, 29, 17) 129 12 129 12 true = true := by decide +kernel
private theorem box_3_19 : boxCertOK win3 (39, 18, 1) (39, 18, 1) (98, 29, 17) (98, 29, 17) 129 12 129 12 true = true := by decide +kernel
private theorem box_3_20 : boxCertOK win3 (29, 18, 7) (29, 18, 7) (107, 24, 17) (107, 24, 17) 129 12 129 12 true = true := by decide +kernel
private theorem box_3_21 : boxCertOK win3 (29, 15, 7) (29, 15, 7) (107, 29, 17) (107, 29, 17) 129 12 129 12 true = true := by decide +kernel
private theorem box_3_22 : boxCertOK win3 (20, 20, 7) (20, 20, 7) (108, 29, 17) (108, 29, 17) 129 12 129 12 true = true := by decide +kernel
private theorem box_3_23 : boxCertOK win3 (19, 19, 7) (19, 19, 7) (128, 29, 17) (128, 29, 17) 129 12 129 12 true = true := by decide +kernel
private theorem box_3_24 : boxCertOK win3 (49, 15, 6) (98, 10, 10) (49, 15, 6) (64, 38, 17) 69 1 129 12 false = true := by decide +kernel
private theorem box_3_25 : boxCertOK win3 (49, 15, 6) (63, 10, 10) (49, 15, 6) (89, 34, 10) 69 1 129 12 false = true := by decide +kernel
private theorem box_3_26 : boxCertOK win3 (49, 15, 6) (63, 10, 6) (49, 15, 6) (76, 34, 13) 69 1 129 12 false = true := by decide +kernel
private theorem box_3_27 : boxCertOK win3 (51, 10, 6) (51, 10, 6) (89, 34, 13) (89, 34, 13) 129 12 129 12 true = true := by decide +kernel
private theorem box_3_28 : boxCertOK win3 (38, 10, 10) (38, 10, 10) (90, 34, 7) (90, 34, 7) 129 12 129 12 true = true := by decide +kernel
private theorem box_3_29 : boxCertOK win3 (38, 10, 9) (38, 10, 9) (90, 34, 13) (90, 34, 13) 129 12 129 12 true = true := by decide +kernel
private theorem box_3_30 : boxCertOK win3 (63, 10, 3) (63, 10, 3) (77, 34, 14) (77, 34, 14) 129 12 129 12 true = true := by decide +kernel
private theorem box_3_31 : boxCertOK win3 (50, 10, 3) (50, 10, 3) (90, 34, 14) (90, 34, 14) 129 12 129 12 true = true := by decide +kernel
private theorem box_3_32 : boxCertOK win3 (63, 5, 5) (63, 5, 5) (90, 38, 14) (90, 38, 14) 129 12 129 12 true = true := by decide +kernel
private theorem box_3_33 : boxCertOK win3 (63, 10, 2) (63, 10, 2) (77, 38, 17) (77, 38, 17) 129 12 129 12 true = true := by decide +kernel
private theorem box_3_34 : boxCertOK win3 (50, 10, 2) (50, 10, 2) (90, 38, 17) (90, 38, 17) 129 12 129 12 true = true := by decide +kernel
private theorem box_3_35 : boxCertOK win3 (89, 1, 1) (89, 1, 1) (64, 39, 17) (64, 39, 17) 129 12 129 12 true = true := by decide +kernel
private theorem box_3_36 : boxCertOK win3 (63, 1, 1) (63, 1, 1) (90, 39, 17) (90, 39, 17) 129 12 129 12 true = true := by decide +kernel
private theorem box_3_37 : boxCertOK win3 (88, 0, 0) (88, 0, 0) (90, 40, 17) (90, 40, 17) 129 12 129 12 true = true := by decide +kernel
private theorem box_3_38 : boxCertOK win3 (37, 10, 10) (37, 10, 10) (97, 40, 8) (97, 40, 8) 129 12 129 12 true = true := by decide +kernel
private theorem box_3_39 : boxCertOK win3 (37, 10, 8) (37, 10, 8) (97, 40, 17) (97, 40, 17) 129 12 129 12 true = true := by decide +kernel
private theorem box_3_40 : boxCertOK win3 (30, 10, 10) (30, 10, 10) (128, 40, 9) (128, 40, 9) 129 12 129 12 true = true := by decide +kernel
private theorem box_3_41 : boxCertOK win3 (30, 10, 7) (30, 10, 7) (128, 40, 17) (128, 40, 17) 129 12 129 12 true = true := by decide +kernel

private theorem cover_win3 (S H : Cap3) (hs : Chamber3 S) (hm : Chamber3 H)
    (hc : leCap3 (addCap3 S H) (128, 40, 17)) : CoverAt win3 S H := by
  obtain ⟨hsu, hst⟩ := hs
  obtain ⟨hmu, hmt⟩ := hm
  obtain ⟨hd, ht, hu⟩ : S.1 + H.1 ≤ 128 ∧ S.2.1 + H.2.1 ≤ 40 ∧ S.2.2 + H.2.2 ≤ 17 := hc
  by_cases hsplit0 : S.2.1 ≤ 29
  · by_cases hsplit0 : S.2.2 ≤ 9
    · by_cases hsplit0 : S.2.1 ≤ 20
      · by_cases hsplit0 : S.2.1 ≤ 12
        · by_cases hsplit0 : S.2.2 ≤ 4
          · exact ⟨(128, 12, 4), (128, 40, 17),
              ⟨by change S.1 ≤ 128; omega, by change S.2.1 ≤ 12; omega, by change S.2.2 ≤ 4; omega⟩,
              ⟨by change H.1 ≤ 128; omega, by change H.2.1 ≤ 40; omega, by change H.2.2 ≤ 17; omega⟩, Or.inl box_3_0⟩
          · exact ⟨(128, 12, 9), (123, 35, 12),
              ⟨by change S.1 ≤ 128; omega, by change S.2.1 ≤ 12; omega, by change S.2.2 ≤ 9; omega⟩,
              ⟨by change H.1 ≤ 123; omega, by change H.2.1 ≤ 35; omega, by change H.2.2 ≤ 12; omega⟩, Or.inl box_3_1⟩
        · by_cases hsplit2 : S.1 ≤ 70
          · exact ⟨(70, 20, 9), (115, 27, 17),
              ⟨by change S.1 ≤ 70; omega, by change S.2.1 ≤ 20; omega, by change S.2.2 ≤ 9; omega⟩,
              ⟨by change H.1 ≤ 115; omega, by change H.2.1 ≤ 27; omega, by change H.2.2 ≤ 17; omega⟩, Or.inl box_3_2⟩
          · exact ⟨(128, 20, 9), (57, 27, 17),
              ⟨by change S.1 ≤ 128; omega, by change S.2.1 ≤ 20; omega, by change S.2.2 ≤ 9; omega⟩,
              ⟨by change H.1 ≤ 57; omega, by change H.2.1 ≤ 27; omega, by change H.2.2 ≤ 17; omega⟩, Or.inl box_3_3⟩
      · by_cases hsplit4 : S.2.2 ≤ 5
        · exact ⟨(128, 29, 5), (107, 19, 17),
            ⟨by change S.1 ≤ 128; omega, by change S.2.1 ≤ 29; omega, by change S.2.2 ≤ 5; omega⟩,
            ⟨by change H.1 ≤ 107; omega, by change H.2.1 ≤ 19; omega, by change H.2.2 ≤ 17; omega⟩, Or.inl box_3_4⟩
        · by_cases hsplit5 : S.1 ≤ 110
          · by_cases hsplit5 : S.1 ≤ 65
            · exact ⟨(65, 29, 9), (107, 19, 11),
                ⟨by change S.1 ≤ 65; omega, by change S.2.1 ≤ 29; omega, by change S.2.2 ≤ 9; omega⟩,
                ⟨by change H.1 ≤ 107; omega, by change H.2.1 ≤ 19; omega, by change H.2.2 ≤ 11; omega⟩, Or.inl box_3_5⟩
            · exact ⟨(110, 29, 9), (62, 19, 11),
                ⟨by change S.1 ≤ 110; omega, by change S.2.1 ≤ 29; omega, by change S.2.2 ≤ 9; omega⟩,
                ⟨by change H.1 ≤ 62; omega, by change H.2.1 ≤ 19; omega, by change H.2.2 ≤ 11; omega⟩, Or.inl box_3_6⟩
          · exact ⟨(128, 29, 9), (17, 17, 11),
              ⟨by change S.1 ≤ 128; omega, by change S.2.1 ≤ 29; omega, by change S.2.2 ≤ 9; omega⟩,
              ⟨by change H.1 ≤ 17; omega, by change H.2.1 ≤ 17; omega, by change H.2.2 ≤ 11; omega⟩, Or.inr box_3_7⟩
    · by_cases hsplit8 : S.1 ≤ 108
      · by_cases hsplit8 : S.1 ≤ 68
        · exact ⟨(68, 29, 17), (118, 30, 7),
            ⟨by change S.1 ≤ 68; omega, by change S.2.1 ≤ 29; omega, by change S.2.2 ≤ 17; omega⟩,
            ⟨by change H.1 ≤ 118; omega, by change H.2.1 ≤ 30; omega, by change H.2.2 ≤ 7; omega⟩, Or.inl box_3_8⟩
        · by_cases hsplit9 : S.1 ≤ 107
          · by_cases hsplit9 : S.2.1 ≤ 21
            · exact ⟨(107, 21, 17), (59, 30, 7),
                ⟨by change S.1 ≤ 107; omega, by change S.2.1 ≤ 21; omega, by change S.2.2 ≤ 17; omega⟩,
                ⟨by change H.1 ≤ 59; omega, by change H.2.1 ≤ 30; omega, by change H.2.2 ≤ 7; omega⟩, Or.inl box_3_9⟩
            · by_cases hsplit10 : S.1 ≤ 98
              · by_cases hsplit10 : S.1 ≤ 78
                · exact ⟨(78, 29, 17), (59, 18, 7),
                    ⟨by change S.1 ≤ 78; omega, by change S.2.1 ≤ 29; omega, by change S.2.2 ≤ 17; omega⟩,
                    ⟨by change H.1 ≤ 59; omega, by change H.2.1 ≤ 18; omega, by change H.2.2 ≤ 7; omega⟩, Or.inl box_3_10⟩
                · by_cases hsplit11 : S.2.2 ≤ 15
                  · by_cases hsplit11 : S.1 ≤ 97
                    · by_cases hsplit11 : S.2.2 ≤ 11
                      · exact ⟨(97, 29, 11), (49, 18, 7),
                          ⟨by change S.1 ≤ 97; omega, by change S.2.1 ≤ 29; omega, by change S.2.2 ≤ 11; omega⟩,
                          ⟨by change H.1 ≤ 49; omega, by change H.2.1 ≤ 18; omega, by change H.2.2 ≤ 7; omega⟩, Or.inl box_3_11⟩
                      · by_cases hsplit12 : S.2.1 ≤ 27
                        · by_cases hsplit12 : S.1 ≤ 91
                          · by_cases hsplit12 : S.2.1 ≤ 26
                            · exact ⟨(91, 26, 15), (49, 18, 5),
                                ⟨by change S.1 ≤ 91; omega, by change S.2.1 ≤ 26; omega, by change S.2.2 ≤ 15; omega⟩,
                                ⟨by change H.1 ≤ 49; omega, by change H.2.1 ≤ 18; omega, by change H.2.2 ≤ 5; omega⟩, Or.inl box_3_12⟩
                            · exact ⟨(91, 27, 15), (49, 13, 5),
                                ⟨by change S.1 ≤ 91; omega, by change S.2.1 ≤ 27; omega, by change S.2.2 ≤ 15; omega⟩,
                                ⟨by change H.1 ≤ 49; omega, by change H.2.1 ≤ 13; omega, by change H.2.2 ≤ 5; omega⟩, Or.inr box_3_13⟩
                          · exact ⟨(97, 27, 15), (36, 18, 5),
                              ⟨by change S.1 ≤ 97; omega, by change S.2.1 ≤ 27; omega, by change S.2.2 ≤ 15; omega⟩,
                              ⟨by change H.1 ≤ 36; omega, by change H.2.1 ≤ 18; omega, by change H.2.2 ≤ 5; omega⟩, Or.inr box_3_14⟩
                        · exact ⟨(97, 29, 15), (49, 12, 5),
                            ⟨by change S.1 ≤ 97; omega, by change S.2.1 ≤ 29; omega, by change S.2.2 ≤ 15; omega⟩,
                            ⟨by change H.1 ≤ 49; omega, by change H.2.1 ≤ 12; omega, by change H.2.2 ≤ 5; omega⟩, Or.inr box_3_15⟩
                    · by_cases hsplit16 : S.2.1 ≤ 25
                      · exact ⟨(98, 25, 15), (30, 18, 7),
                          ⟨by change S.1 ≤ 98; omega, by change S.2.1 ≤ 25; omega, by change S.2.2 ≤ 15; omega⟩,
                          ⟨by change H.1 ≤ 30; omega, by change H.2.1 ≤ 18; omega, by change H.2.2 ≤ 7; omega⟩, Or.inr box_3_16⟩
                      · exact ⟨(98, 29, 15), (30, 14, 7),
                          ⟨by change S.1 ≤ 98; omega, by change S.2.1 ≤ 29; omega, by change S.2.2 ≤ 15; omega⟩,
                          ⟨by change H.1 ≤ 30; omega, by change H.2.1 ≤ 14; omega, by change H.2.2 ≤ 7; omega⟩, Or.inr box_3_17⟩
                  · by_cases hsplit18 : S.1 ≤ 88
                    · exact ⟨(88, 29, 17), (49, 18, 1),
                        ⟨by change S.1 ≤ 88; omega, by change S.2.1 ≤ 29; omega, by change S.2.2 ≤ 17; omega⟩,
                        ⟨by change H.1 ≤ 49; omega, by change H.2.1 ≤ 18; omega, by change H.2.2 ≤ 1; omega⟩, Or.inr box_3_18⟩
                    · exact ⟨(98, 29, 17), (39, 18, 1),
                        ⟨by change S.1 ≤ 98; omega, by change S.2.1 ≤ 29; omega, by change S.2.2 ≤ 17; omega⟩,
                        ⟨by change H.1 ≤ 39; omega, by change H.2.1 ≤ 18; omega, by change H.2.2 ≤ 1; omega⟩, Or.inr box_3_19⟩
              · by_cases hsplit20 : S.2.1 ≤ 24
                · exact ⟨(107, 24, 17), (29, 18, 7),
                    ⟨by change S.1 ≤ 107; omega, by change S.2.1 ≤ 24; omega, by change S.2.2 ≤ 17; omega⟩,
                    ⟨by change H.1 ≤ 29; omega, by change H.2.1 ≤ 18; omega, by change H.2.2 ≤ 7; omega⟩, Or.inr box_3_20⟩
                · exact ⟨(107, 29, 17), (29, 15, 7),
                    ⟨by change S.1 ≤ 107; omega, by change S.2.1 ≤ 29; omega, by change S.2.2 ≤ 17; omega⟩,
                    ⟨by change H.1 ≤ 29; omega, by change H.2.1 ≤ 15; omega, by change H.2.2 ≤ 7; omega⟩, Or.inr box_3_21⟩
          · exact ⟨(108, 29, 17), (20, 20, 7),
              ⟨by change S.1 ≤ 108; omega, by change S.2.1 ≤ 29; omega, by change S.2.2 ≤ 17; omega⟩,
              ⟨by change H.1 ≤ 20; omega, by change H.2.1 ≤ 20; omega, by change H.2.2 ≤ 7; omega⟩, Or.inr box_3_22⟩
      · exact ⟨(128, 29, 17), (19, 19, 7),
          ⟨by change S.1 ≤ 128; omega, by change S.2.1 ≤ 29; omega, by change S.2.2 ≤ 17; omega⟩,
          ⟨by change H.1 ≤ 19; omega, by change H.2.1 ≤ 19; omega, by change H.2.2 ≤ 7; omega⟩, Or.inr box_3_23⟩
  · by_cases hsplit24 : S.1 ≤ 97
    · by_cases hsplit24 : S.1 ≤ 90
      · by_cases hsplit24 : S.2.1 ≤ 39
        · by_cases hsplit24 : S.2.1 ≤ 38
          · by_cases hsplit24 : S.1 ≤ 64
            · exact ⟨(64, 38, 17), (98, 10, 10),
                ⟨by change S.1 ≤ 64; omega, by change S.2.1 ≤ 38; omega, by change S.2.2 ≤ 17; omega⟩,
                ⟨by change H.1 ≤ 98; omega, by change H.2.1 ≤ 10; omega, by change H.2.2 ≤ 10; omega⟩, Or.inl box_3_24⟩
            · by_cases hsplit25 : S.2.2 ≤ 14
              · by_cases hsplit25 : S.2.1 ≤ 34
                · by_cases hsplit25 : S.2.2 ≤ 13
                  · by_cases hsplit25 : S.1 ≤ 89
                    · by_cases hsplit25 : S.2.2 ≤ 10
                      · exact ⟨(89, 34, 10), (63, 10, 10),
                          ⟨by change S.1 ≤ 89; omega, by change S.2.1 ≤ 34; omega, by change S.2.2 ≤ 10; omega⟩,
                          ⟨by change H.1 ≤ 63; omega, by change H.2.1 ≤ 10; omega, by change H.2.2 ≤ 10; omega⟩, Or.inl box_3_25⟩
                      · by_cases hsplit26 : S.1 ≤ 76
                        · exact ⟨(76, 34, 13), (63, 10, 6),
                            ⟨by change S.1 ≤ 76; omega, by change S.2.1 ≤ 34; omega, by change S.2.2 ≤ 13; omega⟩,
                            ⟨by change H.1 ≤ 63; omega, by change H.2.1 ≤ 10; omega, by change H.2.2 ≤ 6; omega⟩, Or.inl box_3_26⟩
                        · exact ⟨(89, 34, 13), (51, 10, 6),
                            ⟨by change S.1 ≤ 89; omega, by change S.2.1 ≤ 34; omega, by change S.2.2 ≤ 13; omega⟩,
                            ⟨by change H.1 ≤ 51; omega, by change H.2.1 ≤ 10; omega, by change H.2.2 ≤ 6; omega⟩, Or.inr box_3_27⟩
                    · by_cases hsplit28 : S.2.2 ≤ 7
                      · exact ⟨(90, 34, 7), (38, 10, 10),
                          ⟨by change S.1 ≤ 90; omega, by change S.2.1 ≤ 34; omega, by change S.2.2 ≤ 7; omega⟩,
                          ⟨by change H.1 ≤ 38; omega, by change H.2.1 ≤ 10; omega, by change H.2.2 ≤ 10; omega⟩, Or.inr box_3_28⟩
                      · exact ⟨(90, 34, 13), (38, 10, 9),
                          ⟨by change S.1 ≤ 90; omega, by change S.2.1 ≤ 34; omega, by change S.2.2 ≤ 13; omega⟩,
                          ⟨by change H.1 ≤ 38; omega, by change H.2.1 ≤ 10; omega, by change H.2.2 ≤ 9; omega⟩, Or.inr box_3_29⟩
                  · by_cases hsplit30 : S.1 ≤ 77
                    · exact ⟨(77, 34, 14), (63, 10, 3),
                        ⟨by change S.1 ≤ 77; omega, by change S.2.1 ≤ 34; omega, by change S.2.2 ≤ 14; omega⟩,
                        ⟨by change H.1 ≤ 63; omega, by change H.2.1 ≤ 10; omega, by change H.2.2 ≤ 3; omega⟩, Or.inr box_3_30⟩
                    · exact ⟨(90, 34, 14), (50, 10, 3),
                        ⟨by change S.1 ≤ 90; omega, by change S.2.1 ≤ 34; omega, by change S.2.2 ≤ 14; omega⟩,
                        ⟨by change H.1 ≤ 50; omega, by change H.2.1 ≤ 10; omega, by change H.2.2 ≤ 3; omega⟩, Or.inr box_3_31⟩
                · exact ⟨(90, 38, 14), (63, 5, 5),
                    ⟨by change S.1 ≤ 90; omega, by change S.2.1 ≤ 38; omega, by change S.2.2 ≤ 14; omega⟩,
                    ⟨by change H.1 ≤ 63; omega, by change H.2.1 ≤ 5; omega, by change H.2.2 ≤ 5; omega⟩, Or.inr box_3_32⟩
              · by_cases hsplit33 : S.1 ≤ 77
                · exact ⟨(77, 38, 17), (63, 10, 2),
                    ⟨by change S.1 ≤ 77; omega, by change S.2.1 ≤ 38; omega, by change S.2.2 ≤ 17; omega⟩,
                    ⟨by change H.1 ≤ 63; omega, by change H.2.1 ≤ 10; omega, by change H.2.2 ≤ 2; omega⟩, Or.inr box_3_33⟩
                · exact ⟨(90, 38, 17), (50, 10, 2),
                    ⟨by change S.1 ≤ 90; omega, by change S.2.1 ≤ 38; omega, by change S.2.2 ≤ 17; omega⟩,
                    ⟨by change H.1 ≤ 50; omega, by change H.2.1 ≤ 10; omega, by change H.2.2 ≤ 2; omega⟩, Or.inr box_3_34⟩
          · by_cases hsplit35 : S.1 ≤ 64
            · exact ⟨(64, 39, 17), (89, 1, 1),
                ⟨by change S.1 ≤ 64; omega, by change S.2.1 ≤ 39; omega, by change S.2.2 ≤ 17; omega⟩,
                ⟨by change H.1 ≤ 89; omega, by change H.2.1 ≤ 1; omega, by change H.2.2 ≤ 1; omega⟩, Or.inr box_3_35⟩
            · exact ⟨(90, 39, 17), (63, 1, 1),
                ⟨by change S.1 ≤ 90; omega, by change S.2.1 ≤ 39; omega, by change S.2.2 ≤ 17; omega⟩,
                ⟨by change H.1 ≤ 63; omega, by change H.2.1 ≤ 1; omega, by change H.2.2 ≤ 1; omega⟩, Or.inr box_3_36⟩
        · exact ⟨(90, 40, 17), (88, 0, 0),
            ⟨by change S.1 ≤ 90; omega, by change S.2.1 ≤ 40; omega, by change S.2.2 ≤ 17; omega⟩,
            ⟨by change H.1 ≤ 88; omega, by change H.2.1 ≤ 0; omega, by change H.2.2 ≤ 0; omega⟩, Or.inr box_3_37⟩
      · by_cases hsplit38 : S.2.2 ≤ 8
        · exact ⟨(97, 40, 8), (37, 10, 10),
            ⟨by change S.1 ≤ 97; omega, by change S.2.1 ≤ 40; omega, by change S.2.2 ≤ 8; omega⟩,
            ⟨by change H.1 ≤ 37; omega, by change H.2.1 ≤ 10; omega, by change H.2.2 ≤ 10; omega⟩, Or.inr box_3_38⟩
        · exact ⟨(97, 40, 17), (37, 10, 8),
            ⟨by change S.1 ≤ 97; omega, by change S.2.1 ≤ 40; omega, by change S.2.2 ≤ 17; omega⟩,
            ⟨by change H.1 ≤ 37; omega, by change H.2.1 ≤ 10; omega, by change H.2.2 ≤ 8; omega⟩, Or.inr box_3_39⟩
    · by_cases hsplit40 : S.2.2 ≤ 9
      · exact ⟨(128, 40, 9), (30, 10, 10),
          ⟨by change S.1 ≤ 128; omega, by change S.2.1 ≤ 40; omega, by change S.2.2 ≤ 9; omega⟩,
          ⟨by change H.1 ≤ 30; omega, by change H.2.1 ≤ 10; omega, by change H.2.2 ≤ 10; omega⟩, Or.inr box_3_40⟩
      · exact ⟨(128, 40, 17), (30, 10, 7),
          ⟨by change S.1 ≤ 128; omega, by change S.2.1 ≤ 40; omega, by change S.2.2 ≤ 17; omega⟩,
          ⟨by change H.1 ≤ 30; omega, by change H.2.1 ≤ 10; omega, by change H.2.2 ≤ 7; omega⟩, Or.inr box_3_41⟩

private theorem box_4_0 : boxCertOK win4 (46, 14, 6) (128, 40, 17) (46, 14, 6) (98, 16, 4) 69 1 129 12 false = true := by decide +kernel
private theorem box_4_1 : boxCertOK win4 (46, 14, 6) (123, 35, 12) (46, 14, 6) (98, 16, 9) 69 1 129 12 false = true := by decide +kernel
private theorem box_4_2 : boxCertOK win4 (46, 14, 6) (111, 23, 17) (46, 14, 6) (57, 30, 9) 69 1 129 12 false = true := by decide +kernel
private theorem box_4_3 : boxCertOK win4 (46, 14, 6) (70, 23, 17) (46, 14, 6) (98, 30, 9) 69 1 129 12 false = true := by decide +kernel
private theorem box_4_4 : boxCertOK win4 (46, 14, 6) (118, 30, 7) (46, 14, 6) (64, 30, 17) 69 1 129 12 false = true := by decide +kernel
private theorem box_4_5 : boxCertOK win4 (46, 14, 6) (63, 30, 7) (46, 14, 6) (98, 23, 17) 69 1 129 12 false = true := by decide +kernel
private theorem box_4_6 : boxCertOK win4 (46, 14, 6) (63, 16, 7) (46, 14, 6) (79, 30, 17) 69 1 129 12 false = true := by decide +kernel
private theorem box_4_7 : boxCertOK win4 (46, 14, 6) (48, 16, 7) (46, 14, 6) (98, 30, 11) 69 1 129 12 false = true := by decide +kernel
private theorem box_4_8 : boxCertOK win4 (46, 14, 6) (48, 16, 5) (46, 14, 6) (90, 28, 14) 69 1 129 12 false = true := by decide +kernel
private theorem box_4_9 : boxCertOK win4 (46, 14, 6) (48, 16, 2) (46, 14, 6) (84, 28, 15) 69 1 129 12 false = true := by decide +kernel
private theorem box_4_10 : boxCertOK win4 (43, 16, 2) (43, 16, 2) (90, 28, 15) (90, 28, 15) 129 12 129 12 true = true := by decide +kernel
private theorem box_4_11 : boxCertOK win4 (37, 16, 5) (37, 16, 5) (91, 28, 13) (91, 28, 13) 129 12 129 12 true = true := by decide +kernel
private theorem box_4_12 : boxCertOK win4 (37, 16, 3) (37, 16, 3) (91, 28, 15) (91, 28, 15) 129 12 129 12 true = true := by decide +kernel
private theorem box_4_13 : boxCertOK win4 (48, 11, 5) (48, 11, 5) (85, 30, 15) (85, 30, 15) 129 12 129 12 true = true := by decide +kernel
private theorem box_4_14 : boxCertOK win4 (42, 11, 5) (42, 11, 5) (91, 30, 15) (91, 30, 15) 129 12 129 12 true = true := by decide +kernel
private theorem box_4_15 : boxCertOK win4 (36, 16, 5) (36, 16, 5) (98, 30, 13) (98, 30, 13) 129 12 129 12 true = true := by decide +kernel
private theorem box_4_16 : boxCertOK win4 (36, 16, 3) (36, 16, 3) (98, 30, 15) (98, 30, 15) 129 12 129 12 true = true := by decide +kernel
private theorem box_4_17 : boxCertOK win4 (48, 16, 1) (48, 16, 1) (98, 30, 16) (98, 30, 16) 129 12 129 12 true = true := by decide +kernel
private theorem box_4_18 : boxCertOK win4 (48, 16, 0) (48, 16, 0) (98, 30, 17) (98, 30, 17) 129 12 129 12 true = true := by decide +kernel
private theorem box_4_19 : boxCertOK win4 (46, 14, 6) (29, 29, 17) (46, 14, 6) (115, 30, 6) 69 1 129 12 false = true := by decide +kernel
private theorem box_4_20 : boxCertOK win4 (46, 14, 6) (29, 29, 10) (46, 14, 6) (111, 22, 15) 69 1 129 12 false = true := by decide +kernel
private theorem box_4_21 : boxCertOK win4 (46, 14, 6) (29, 17, 10) (46, 14, 6) (111, 28, 10) 69 1 129 12 false = true := by decide +kernel
private theorem box_4_22 : boxCertOK win4 (29, 17, 6) (29, 17, 6) (111, 28, 11) (111, 28, 11) 129 12 129 12 true = true := by decide +kernel
private theorem box_4_23 : boxCertOK win4 (29, 17, 5) (29, 17, 5) (111, 28, 15) (111, 28, 15) 129 12 129 12 true = true := by decide +kernel
private theorem box_4_24 : boxCertOK win4 (16, 16, 10) (16, 16, 10) (115, 28, 10) (115, 28, 10) 129 12 129 12 true = true := by decide +kernel
private theorem box_4_25 : boxCertOK win4 (16, 16, 6) (16, 16, 6) (115, 28, 15) (115, 28, 15) 129 12 129 12 true = true := by decide +kernel
private theorem box_4_26 : boxCertOK win4 (29, 24, 1) (29, 24, 1) (115, 21, 17) (115, 21, 17) 129 12 129 12 true = true := by decide +kernel
private theorem box_4_27 : boxCertOK win4 (29, 18, 1) (29, 18, 1) (115, 28, 17) (115, 28, 17) 129 12 129 12 true = true := by decide +kernel
private theorem box_4_28 : boxCertOK win4 (29, 11, 10) (29, 11, 10) (115, 30, 11) (115, 30, 11) 129 12 129 12 true = true := by decide +kernel
private theorem box_4_29 : boxCertOK win4 (29, 11, 5) (29, 11, 5) (115, 30, 17) (115, 30, 17) 129 12 129 12 true = true := by decide +kernel
private theorem box_4_30 : boxCertOK win4 (12, 12, 12) (12, 12, 12) (128, 30, 17) (128, 30, 17) 129 12 129 12 true = true := by decide +kernel
private theorem box_4_31 : boxCertOK win4 (46, 14, 6) (97, 9, 9) (46, 14, 6) (63, 40, 17) 69 1 129 12 false = true := by decide +kernel
private theorem box_4_32 : boxCertOK win4 (46, 14, 6) (64, 9, 9) (46, 14, 6) (88, 35, 11) 69 1 129 12 false = true := by decide +kernel
private theorem box_4_33 : boxCertOK win4 (46, 14, 6) (64, 9, 5) (46, 14, 6) (74, 35, 15) 69 1 129 12 false = true := by decide +kernel
private theorem box_4_34 : boxCertOK win4 (53, 9, 5) (53, 9, 5) (76, 35, 15) (76, 35, 15) 129 12 129 12 true = true := by decide +kernel
private theorem box_4_35 : boxCertOK win4 (51, 9, 5) (51, 9, 5) (88, 35, 15) (88, 35, 15) 129 12 129 12 true = true := by decide +kernel
private theorem box_4_36 : boxCertOK win4 (39, 9, 9) (39, 9, 9) (89, 35, 8) (89, 35, 8) 129 12 129 12 true = true := by decide +kernel
private theorem box_4_37 : boxCertOK win4 (39, 9, 8) (39, 9, 8) (89, 35, 15) (89, 35, 15) 129 12 129 12 true = true := by decide +kernel
private theorem box_4_38 : boxCertOK win4 (64, 9, 1) (64, 9, 1) (76, 35, 17) (76, 35, 17) 129 12 129 12 true = true := by decide +kernel
private theorem box_4_39 : boxCertOK win4 (51, 9, 1) (51, 9, 1) (89, 35, 17) (89, 35, 17) 129 12 129 12 true = true := by decide +kernel
private theorem box_4_40 : boxCertOK win4 (64, 4, 4) (64, 4, 4) (76, 40, 17) (76, 40, 17) 129 12 129 12 true = true := by decide +kernel
private theorem box_4_41 : boxCertOK win4 (51, 4, 4) (51, 4, 4) (89, 40, 17) (89, 40, 17) 129 12 129 12 true = true := by decide +kernel
private theorem box_4_42 : boxCertOK win4 (38, 9, 9) (38, 9, 9) (96, 40, 9) (96, 40, 9) 129 12 129 12 true = true := by decide +kernel
private theorem box_4_43 : boxCertOK win4 (38, 9, 7) (38, 9, 7) (96, 40, 17) (96, 40, 17) 129 12 129 12 true = true := by decide +kernel
private theorem box_4_44 : boxCertOK win4 (31, 9, 9) (31, 9, 9) (128, 40, 10) (128, 40, 10) 129 12 129 12 true = true := by decide +kernel
private theorem box_4_45 : boxCertOK win4 (31, 9, 6) (31, 9, 6) (128, 40, 17) (128, 40, 17) 129 12 129 12 true = true := by decide +kernel

private theorem cover_win4 (S H : Cap3) (hs : Chamber3 S) (hm : Chamber3 H)
    (hc : leCap3 (addCap3 S H) (128, 40, 17)) : CoverAt win4 S H := by
  obtain ⟨hsu, hst⟩ := hs
  obtain ⟨hmu, hmt⟩ := hm
  obtain ⟨hd, ht, hu⟩ : S.1 + H.1 ≤ 128 ∧ S.2.1 + H.2.1 ≤ 40 ∧ S.2.2 + H.2.2 ≤ 17 := hc
  by_cases hsplit0 : S.2.1 ≤ 30
  · by_cases hsplit0 : S.1 ≤ 98
    · by_cases hsplit0 : S.2.2 ≤ 9
      · by_cases hsplit0 : S.2.1 ≤ 16
        · by_cases hsplit0 : S.2.2 ≤ 4
          · exact ⟨(98, 16, 4), (128, 40, 17),
              ⟨by change S.1 ≤ 98; omega, by change S.2.1 ≤ 16; omega, by change S.2.2 ≤ 4; omega⟩,
              ⟨by change H.1 ≤ 128; omega, by change H.2.1 ≤ 40; omega, by change H.2.2 ≤ 17; omega⟩, Or.inl box_4_0⟩
          · exact ⟨(98, 16, 9), (123, 35, 12),
              ⟨by change S.1 ≤ 98; omega, by change S.2.1 ≤ 16; omega, by change S.2.2 ≤ 9; omega⟩,
              ⟨by change H.1 ≤ 123; omega, by change H.2.1 ≤ 35; omega, by change H.2.2 ≤ 12; omega⟩, Or.inl box_4_1⟩
        · by_cases hsplit2 : S.1 ≤ 57
          · exact ⟨(57, 30, 9), (111, 23, 17),
              ⟨by change S.1 ≤ 57; omega, by change S.2.1 ≤ 30; omega, by change S.2.2 ≤ 9; omega⟩,
              ⟨by change H.1 ≤ 111; omega, by change H.2.1 ≤ 23; omega, by change H.2.2 ≤ 17; omega⟩, Or.inl box_4_2⟩
          · exact ⟨(98, 30, 9), (70, 23, 17),
              ⟨by change S.1 ≤ 98; omega, by change S.2.1 ≤ 30; omega, by change S.2.2 ≤ 9; omega⟩,
              ⟨by change H.1 ≤ 70; omega, by change H.2.1 ≤ 23; omega, by change H.2.2 ≤ 17; omega⟩, Or.inl box_4_3⟩
      · by_cases hsplit4 : S.1 ≤ 64
        · exact ⟨(64, 30, 17), (118, 30, 7),
            ⟨by change S.1 ≤ 64; omega, by change S.2.1 ≤ 30; omega, by change S.2.2 ≤ 17; omega⟩,
            ⟨by change H.1 ≤ 118; omega, by change H.2.1 ≤ 30; omega, by change H.2.2 ≤ 7; omega⟩, Or.inl box_4_4⟩
        · by_cases hsplit5 : S.2.1 ≤ 23
          · exact ⟨(98, 23, 17), (63, 30, 7),
              ⟨by change S.1 ≤ 98; omega, by change S.2.1 ≤ 23; omega, by change S.2.2 ≤ 17; omega⟩,
              ⟨by change H.1 ≤ 63; omega, by change H.2.1 ≤ 30; omega, by change H.2.2 ≤ 7; omega⟩, Or.inl box_4_5⟩
          · by_cases hsplit6 : S.1 ≤ 79
            · exact ⟨(79, 30, 17), (63, 16, 7),
                ⟨by change S.1 ≤ 79; omega, by change S.2.1 ≤ 30; omega, by change S.2.2 ≤ 17; omega⟩,
                ⟨by change H.1 ≤ 63; omega, by change H.2.1 ≤ 16; omega, by change H.2.2 ≤ 7; omega⟩, Or.inl box_4_6⟩
            · by_cases hsplit7 : S.2.2 ≤ 15
              · by_cases hsplit7 : S.2.2 ≤ 11
                · exact ⟨(98, 30, 11), (48, 16, 7),
                    ⟨by change S.1 ≤ 98; omega, by change S.2.1 ≤ 30; omega, by change S.2.2 ≤ 11; omega⟩,
                    ⟨by change H.1 ≤ 48; omega, by change H.2.1 ≤ 16; omega, by change H.2.2 ≤ 7; omega⟩, Or.inl box_4_7⟩
                · by_cases hsplit8 : S.1 ≤ 91
                  · by_cases hsplit8 : S.2.1 ≤ 28
                    · by_cases hsplit8 : S.1 ≤ 90
                      · by_cases hsplit8 : S.2.2 ≤ 14
                        · exact ⟨(90, 28, 14), (48, 16, 5),
                            ⟨by change S.1 ≤ 90; omega, by change S.2.1 ≤ 28; omega, by change S.2.2 ≤ 14; omega⟩,
                            ⟨by change H.1 ≤ 48; omega, by change H.2.1 ≤ 16; omega, by change H.2.2 ≤ 5; omega⟩, Or.inl box_4_8⟩
                        · by_cases hsplit9 : S.1 ≤ 84
                          · exact ⟨(84, 28, 15), (48, 16, 2),
                              ⟨by change S.1 ≤ 84; omega, by change S.2.1 ≤ 28; omega, by change S.2.2 ≤ 15; omega⟩,
                              ⟨by change H.1 ≤ 48; omega, by change H.2.1 ≤ 16; omega, by change H.2.2 ≤ 2; omega⟩, Or.inl box_4_9⟩
                          · exact ⟨(90, 28, 15), (43, 16, 2),
                              ⟨by change S.1 ≤ 90; omega, by change S.2.1 ≤ 28; omega, by change S.2.2 ≤ 15; omega⟩,
                              ⟨by change H.1 ≤ 43; omega, by change H.2.1 ≤ 16; omega, by change H.2.2 ≤ 2; omega⟩, Or.inr box_4_10⟩
                      · by_cases hsplit11 : S.2.2 ≤ 13
                        · exact ⟨(91, 28, 13), (37, 16, 5),
                            ⟨by change S.1 ≤ 91; omega, by change S.2.1 ≤ 28; omega, by change S.2.2 ≤ 13; omega⟩,
                            ⟨by change H.1 ≤ 37; omega, by change H.2.1 ≤ 16; omega, by change H.2.2 ≤ 5; omega⟩, Or.inr box_4_11⟩
                        · exact ⟨(91, 28, 15), (37, 16, 3),
                            ⟨by change S.1 ≤ 91; omega, by change S.2.1 ≤ 28; omega, by change S.2.2 ≤ 15; omega⟩,
                            ⟨by change H.1 ≤ 37; omega, by change H.2.1 ≤ 16; omega, by change H.2.2 ≤ 3; omega⟩, Or.inr box_4_12⟩
                    · by_cases hsplit13 : S.1 ≤ 85
                      · exact ⟨(85, 30, 15), (48, 11, 5),
                          ⟨by change S.1 ≤ 85; omega, by change S.2.1 ≤ 30; omega, by change S.2.2 ≤ 15; omega⟩,
                          ⟨by change H.1 ≤ 48; omega, by change H.2.1 ≤ 11; omega, by change H.2.2 ≤ 5; omega⟩, Or.inr box_4_13⟩
                      · exact ⟨(91, 30, 15), (42, 11, 5),
                          ⟨by change S.1 ≤ 91; omega, by change S.2.1 ≤ 30; omega, by change S.2.2 ≤ 15; omega⟩,
                          ⟨by change H.1 ≤ 42; omega, by change H.2.1 ≤ 11; omega, by change H.2.2 ≤ 5; omega⟩, Or.inr box_4_14⟩
                  · by_cases hsplit15 : S.2.2 ≤ 13
                    · exact ⟨(98, 30, 13), (36, 16, 5),
                        ⟨by change S.1 ≤ 98; omega, by change S.2.1 ≤ 30; omega, by change S.2.2 ≤ 13; omega⟩,
                        ⟨by change H.1 ≤ 36; omega, by change H.2.1 ≤ 16; omega, by change H.2.2 ≤ 5; omega⟩, Or.inr box_4_15⟩
                    · exact ⟨(98, 30, 15), (36, 16, 3),
                        ⟨by change S.1 ≤ 98; omega, by change S.2.1 ≤ 30; omega, by change S.2.2 ≤ 15; omega⟩,
                        ⟨by change H.1 ≤ 36; omega, by change H.2.1 ≤ 16; omega, by change H.2.2 ≤ 3; omega⟩, Or.inr box_4_16⟩
              · by_cases hsplit17 : S.2.2 ≤ 16
                · exact ⟨(98, 30, 16), (48, 16, 1),
                    ⟨by change S.1 ≤ 98; omega, by change S.2.1 ≤ 30; omega, by change S.2.2 ≤ 16; omega⟩,
                    ⟨by change H.1 ≤ 48; omega, by change H.2.1 ≤ 16; omega, by change H.2.2 ≤ 1; omega⟩, Or.inr box_4_17⟩
                · exact ⟨(98, 30, 17), (48, 16, 0),
                    ⟨by change S.1 ≤ 98; omega, by change S.2.1 ≤ 30; omega, by change S.2.2 ≤ 17; omega⟩,
                    ⟨by change H.1 ≤ 48; omega, by change H.2.1 ≤ 16; omega, by change H.2.2 ≤ 0; omega⟩, Or.inr box_4_18⟩
    · by_cases hsplit19 : S.1 ≤ 115
      · by_cases hsplit19 : S.2.2 ≤ 6
        · exact ⟨(115, 30, 6), (29, 29, 17),
            ⟨by change S.1 ≤ 115; omega, by change S.2.1 ≤ 30; omega, by change S.2.2 ≤ 6; omega⟩,
            ⟨by change H.1 ≤ 29; omega, by change H.2.1 ≤ 29; omega, by change H.2.2 ≤ 17; omega⟩, Or.inl box_4_19⟩
        · by_cases hsplit20 : S.2.1 ≤ 28
          · by_cases hsplit20 : S.2.2 ≤ 15
            · by_cases hsplit20 : S.1 ≤ 111
              · by_cases hsplit20 : S.2.1 ≤ 22
                · exact ⟨(111, 22, 15), (29, 29, 10),
                    ⟨by change S.1 ≤ 111; omega, by change S.2.1 ≤ 22; omega, by change S.2.2 ≤ 15; omega⟩,
                    ⟨by change H.1 ≤ 29; omega, by change H.2.1 ≤ 29; omega, by change H.2.2 ≤ 10; omega⟩, Or.inl box_4_20⟩
                · by_cases hsplit21 : S.2.2 ≤ 11
                  · by_cases hsplit21 : S.2.2 ≤ 10
                    · exact ⟨(111, 28, 10), (29, 17, 10),
                        ⟨by change S.1 ≤ 111; omega, by change S.2.1 ≤ 28; omega, by change S.2.2 ≤ 10; omega⟩,
                        ⟨by change H.1 ≤ 29; omega, by change H.2.1 ≤ 17; omega, by change H.2.2 ≤ 10; omega⟩, Or.inl box_4_21⟩
                    · exact ⟨(111, 28, 11), (29, 17, 6),
                        ⟨by change S.1 ≤ 111; omega, by change S.2.1 ≤ 28; omega, by change S.2.2 ≤ 11; omega⟩,
                        ⟨by change H.1 ≤ 29; omega, by change H.2.1 ≤ 17; omega, by change H.2.2 ≤ 6; omega⟩, Or.inr box_4_22⟩
                  · exact ⟨(111, 28, 15), (29, 17, 5),
                      ⟨by change S.1 ≤ 111; omega, by change S.2.1 ≤ 28; omega, by change S.2.2 ≤ 15; omega⟩,
                      ⟨by change H.1 ≤ 29; omega, by change H.2.1 ≤ 17; omega, by change H.2.2 ≤ 5; omega⟩, Or.inr box_4_23⟩
              · by_cases hsplit24 : S.2.2 ≤ 10
                · exact ⟨(115, 28, 10), (16, 16, 10),
                    ⟨by change S.1 ≤ 115; omega, by change S.2.1 ≤ 28; omega, by change S.2.2 ≤ 10; omega⟩,
                    ⟨by change H.1 ≤ 16; omega, by change H.2.1 ≤ 16; omega, by change H.2.2 ≤ 10; omega⟩, Or.inr box_4_24⟩
                · exact ⟨(115, 28, 15), (16, 16, 6),
                    ⟨by change S.1 ≤ 115; omega, by change S.2.1 ≤ 28; omega, by change S.2.2 ≤ 15; omega⟩,
                    ⟨by change H.1 ≤ 16; omega, by change H.2.1 ≤ 16; omega, by change H.2.2 ≤ 6; omega⟩, Or.inr box_4_25⟩
            · by_cases hsplit26 : S.2.1 ≤ 21
              · exact ⟨(115, 21, 17), (29, 24, 1),
                  ⟨by change S.1 ≤ 115; omega, by change S.2.1 ≤ 21; omega, by change S.2.2 ≤ 17; omega⟩,
                  ⟨by change H.1 ≤ 29; omega, by change H.2.1 ≤ 24; omega, by change H.2.2 ≤ 1; omega⟩, Or.inr box_4_26⟩
              · exact ⟨(115, 28, 17), (29, 18, 1),
                  ⟨by change S.1 ≤ 115; omega, by change S.2.1 ≤ 28; omega, by change S.2.2 ≤ 17; omega⟩,
                  ⟨by change H.1 ≤ 29; omega, by change H.2.1 ≤ 18; omega, by change H.2.2 ≤ 1; omega⟩, Or.inr box_4_27⟩
          · by_cases hsplit28 : S.2.2 ≤ 11
            · exact ⟨(115, 30, 11), (29, 11, 10),
                ⟨by change S.1 ≤ 115; omega, by change S.2.1 ≤ 30; omega, by change S.2.2 ≤ 11; omega⟩,
                ⟨by change H.1 ≤ 29; omega, by change H.2.1 ≤ 11; omega, by change H.2.2 ≤ 10; omega⟩, Or.inr box_4_28⟩
            · exact ⟨(115, 30, 17), (29, 11, 5),
                ⟨by change S.1 ≤ 115; omega, by change S.2.1 ≤ 30; omega, by change S.2.2 ≤ 17; omega⟩,
                ⟨by change H.1 ≤ 29; omega, by change H.2.1 ≤ 11; omega, by change H.2.2 ≤ 5; omega⟩, Or.inr box_4_29⟩
      · exact ⟨(128, 30, 17), (12, 12, 12),
          ⟨by change S.1 ≤ 128; omega, by change S.2.1 ≤ 30; omega, by change S.2.2 ≤ 17; omega⟩,
          ⟨by change H.1 ≤ 12; omega, by change H.2.1 ≤ 12; omega, by change H.2.2 ≤ 12; omega⟩, Or.inr box_4_30⟩
  · by_cases hsplit31 : S.1 ≤ 96
    · by_cases hsplit31 : S.1 ≤ 89
      · by_cases hsplit31 : S.1 ≤ 63
        · exact ⟨(63, 40, 17), (97, 9, 9),
            ⟨by change S.1 ≤ 63; omega, by change S.2.1 ≤ 40; omega, by change S.2.2 ≤ 17; omega⟩,
            ⟨by change H.1 ≤ 97; omega, by change H.2.1 ≤ 9; omega, by change H.2.2 ≤ 9; omega⟩, Or.inl box_4_31⟩
        · by_cases hsplit32 : S.2.1 ≤ 35
          · by_cases hsplit32 : S.2.2 ≤ 15
            · by_cases hsplit32 : S.1 ≤ 88
              · by_cases hsplit32 : S.2.2 ≤ 11
                · exact ⟨(88, 35, 11), (64, 9, 9),
                    ⟨by change S.1 ≤ 88; omega, by change S.2.1 ≤ 35; omega, by change S.2.2 ≤ 11; omega⟩,
                    ⟨by change H.1 ≤ 64; omega, by change H.2.1 ≤ 9; omega, by change H.2.2 ≤ 9; omega⟩, Or.inl box_4_32⟩
                · by_cases hsplit33 : S.1 ≤ 76
                  · by_cases hsplit33 : S.1 ≤ 74
                    · exact ⟨(74, 35, 15), (64, 9, 5),
                        ⟨by change S.1 ≤ 74; omega, by change S.2.1 ≤ 35; omega, by change S.2.2 ≤ 15; omega⟩,
                        ⟨by change H.1 ≤ 64; omega, by change H.2.1 ≤ 9; omega, by change H.2.2 ≤ 5; omega⟩, Or.inl box_4_33⟩
                    · exact ⟨(76, 35, 15), (53, 9, 5),
                        ⟨by change S.1 ≤ 76; omega, by change S.2.1 ≤ 35; omega, by change S.2.2 ≤ 15; omega⟩,
                        ⟨by change H.1 ≤ 53; omega, by change H.2.1 ≤ 9; omega, by change H.2.2 ≤ 5; omega⟩, Or.inr box_4_34⟩
                  · exact ⟨(88, 35, 15), (51, 9, 5),
                      ⟨by change S.1 ≤ 88; omega, by change S.2.1 ≤ 35; omega, by change S.2.2 ≤ 15; omega⟩,
                      ⟨by change H.1 ≤ 51; omega, by change H.2.1 ≤ 9; omega, by change H.2.2 ≤ 5; omega⟩, Or.inr box_4_35⟩
              · by_cases hsplit36 : S.2.2 ≤ 8
                · exact ⟨(89, 35, 8), (39, 9, 9),
                    ⟨by change S.1 ≤ 89; omega, by change S.2.1 ≤ 35; omega, by change S.2.2 ≤ 8; omega⟩,
                    ⟨by change H.1 ≤ 39; omega, by change H.2.1 ≤ 9; omega, by change H.2.2 ≤ 9; omega⟩, Or.inr box_4_36⟩
                · exact ⟨(89, 35, 15), (39, 9, 8),
                    ⟨by change S.1 ≤ 89; omega, by change S.2.1 ≤ 35; omega, by change S.2.2 ≤ 15; omega⟩,
                    ⟨by change H.1 ≤ 39; omega, by change H.2.1 ≤ 9; omega, by change H.2.2 ≤ 8; omega⟩, Or.inr box_4_37⟩
            · by_cases hsplit38 : S.1 ≤ 76
              · exact ⟨(76, 35, 17), (64, 9, 1),
                  ⟨by change S.1 ≤ 76; omega, by change S.2.1 ≤ 35; omega, by change S.2.2 ≤ 17; omega⟩,
                  ⟨by change H.1 ≤ 64; omega, by change H.2.1 ≤ 9; omega, by change H.2.2 ≤ 1; omega⟩, Or.inr box_4_38⟩
              · exact ⟨(89, 35, 17), (51, 9, 1),
                  ⟨by change S.1 ≤ 89; omega, by change S.2.1 ≤ 35; omega, by change S.2.2 ≤ 17; omega⟩,
                  ⟨by change H.1 ≤ 51; omega, by change H.2.1 ≤ 9; omega, by change H.2.2 ≤ 1; omega⟩, Or.inr box_4_39⟩
          · by_cases hsplit40 : S.1 ≤ 76
            · exact ⟨(76, 40, 17), (64, 4, 4),
                ⟨by change S.1 ≤ 76; omega, by change S.2.1 ≤ 40; omega, by change S.2.2 ≤ 17; omega⟩,
                ⟨by change H.1 ≤ 64; omega, by change H.2.1 ≤ 4; omega, by change H.2.2 ≤ 4; omega⟩, Or.inr box_4_40⟩
            · exact ⟨(89, 40, 17), (51, 4, 4),
                ⟨by change S.1 ≤ 89; omega, by change S.2.1 ≤ 40; omega, by change S.2.2 ≤ 17; omega⟩,
                ⟨by change H.1 ≤ 51; omega, by change H.2.1 ≤ 4; omega, by change H.2.2 ≤ 4; omega⟩, Or.inr box_4_41⟩
      · by_cases hsplit42 : S.2.2 ≤ 9
        · exact ⟨(96, 40, 9), (38, 9, 9),
            ⟨by change S.1 ≤ 96; omega, by change S.2.1 ≤ 40; omega, by change S.2.2 ≤ 9; omega⟩,
            ⟨by change H.1 ≤ 38; omega, by change H.2.1 ≤ 9; omega, by change H.2.2 ≤ 9; omega⟩, Or.inr box_4_42⟩
        · exact ⟨(96, 40, 17), (38, 9, 7),
            ⟨by change S.1 ≤ 96; omega, by change S.2.1 ≤ 40; omega, by change S.2.2 ≤ 17; omega⟩,
            ⟨by change H.1 ≤ 38; omega, by change H.2.1 ≤ 9; omega, by change H.2.2 ≤ 7; omega⟩, Or.inr box_4_43⟩
    · by_cases hsplit44 : S.2.2 ≤ 10
      · exact ⟨(128, 40, 10), (31, 9, 9),
          ⟨by change S.1 ≤ 128; omega, by change S.2.1 ≤ 40; omega, by change S.2.2 ≤ 10; omega⟩,
          ⟨by change H.1 ≤ 31; omega, by change H.2.1 ≤ 9; omega, by change H.2.2 ≤ 9; omega⟩, Or.inr box_4_44⟩
      · exact ⟨(128, 40, 17), (31, 9, 6),
          ⟨by change S.1 ≤ 128; omega, by change S.2.1 ≤ 40; omega, by change S.2.2 ≤ 17; omega⟩,
          ⟨by change H.1 ≤ 31; omega, by change H.2.1 ≤ 9; omega, by change H.2.2 ≤ 6; omega⟩, Or.inr box_4_45⟩

private theorem box_5_0 : boxCertOK win5 (45, 13, 5) (129, 41, 17) (45, 13, 5) (64, 10, 9) 72 1 129 12 false = true := by decide +kernel
private theorem box_5_1 : boxCertOK win5 (45, 13, 5) (64, 41, 17) (45, 13, 5) (129, 10, 9) 72 1 129 12 false = true := by decide +kernel
private theorem box_5_2 : boxCertOK win5 (45, 13, 5) (118, 30, 17) (45, 13, 5) (129, 17, 4) 72 1 129 12 false = true := by decide +kernel
private theorem box_5_3 : boxCertOK win5 (45, 13, 5) (118, 30, 12) (45, 13, 5) (129, 17, 9) 72 1 129 12 false = true := by decide +kernel
private theorem box_5_4 : boxCertOK win5 (45, 13, 5) (111, 23, 17) (45, 13, 5) (73, 29, 6) 72 1 129 12 false = true := by decide +kernel
private theorem box_5_5 : boxCertOK win5 (45, 13, 5) (55, 23, 17) (45, 13, 5) (129, 29, 6) 72 1 129 12 false = true := by decide +kernel
private theorem box_5_6 : boxCertOK win5 (45, 13, 5) (111, 23, 10) (45, 13, 5) (110, 29, 9) 72 1 129 12 false = true := by decide +kernel
private theorem box_5_7 : boxCertOK win5 (45, 13, 5) (18, 18, 10) (45, 13, 5) (119, 29, 9) 72 1 129 12 false = true := by decide +kernel
private theorem box_5_8 : boxCertOK win5 (9, 9, 9) (9, 9, 9) (129, 29, 9) (129, 29, 9) 129 12 129 12 true = true := by decide +kernel
private theorem box_5_9 : boxCertOK win5 (45, 13, 5) (119, 31, 7) (45, 13, 5) (65, 29, 17) 72 1 129 12 false = true := by decide +kernel
private theorem box_5_10 : boxCertOK win5 (45, 13, 5) (63, 31, 7) (45, 13, 5) (102, 23, 17) 72 1 129 12 false = true := by decide +kernel
private theorem box_5_11 : boxCertOK win5 (45, 13, 5) (63, 17, 7) (45, 13, 5) (88, 29, 17) 72 1 129 12 false = true := by decide +kernel
private theorem box_5_12 : boxCertOK win5 (45, 13, 5) (40, 17, 7) (45, 13, 5) (102, 29, 12) 72 1 129 12 false = true := by decide +kernel
private theorem box_5_13 : boxCertOK win5 (45, 13, 5) (40, 17, 4) (45, 13, 5) (102, 26, 14) 72 1 129 12 false = true := by decide +kernel
private theorem box_5_14 : boxCertOK win5 (40, 14, 4) (40, 14, 4) (102, 29, 14) (102, 29, 14) 129 12 129 12 true = true := by decide +kernel
private theorem box_5_15 : boxCertOK win5 (40, 17, 2) (40, 17, 2) (95, 29, 15) (95, 29, 15) 129 12 129 12 true = true := by decide +kernel
private theorem box_5_16 : boxCertOK win5 (33, 17, 2) (33, 17, 2) (102, 29, 15) (102, 29, 15) 129 12 129 12 true = true := by decide +kernel
private theorem box_5_17 : boxCertOK win5 (40, 17, 1) (40, 17, 1) (102, 29, 17) (102, 29, 17) 129 12 129 12 true = true := by decide +kernel
private theorem box_5_18 : boxCertOK win5 (45, 13, 5) (26, 26, 7) (45, 13, 5) (110, 24, 16) 72 1 129 12 false = true := by decide +kernel
private theorem box_5_19 : boxCertOK win5 (45, 13, 5) (26, 16, 7) (45, 13, 5) (110, 25, 12) 72 1 129 12 false = true := by decide +kernel
private theorem box_5_20 : boxCertOK win5 (26, 16, 4) (26, 16, 4) (110, 25, 16) (110, 25, 16) 129 12 129 12 true = true := by decide +kernel
private theorem box_5_21 : boxCertOK win5 (18, 18, 7) (18, 18, 7) (111, 25, 16) (111, 25, 16) 129 12 129 12 true = true := by decide +kernel
private theorem box_5_22 : boxCertOK win5 (26, 24, 0) (26, 24, 0) (111, 25, 17) (111, 25, 17) 129 12 129 12 true = true := by decide +kernel
private theorem box_5_23 : boxCertOK win5 (26, 15, 7) (26, 15, 7) (111, 26, 17) (111, 26, 17) 129 12 129 12 true = true := by decide +kernel
private theorem box_5_24 : boxCertOK win5 (26, 14, 7) (26, 14, 7) (111, 29, 17) (111, 29, 17) 129 12 129 12 true = true := by decide +kernel
private theorem box_5_25 : boxCertOK win5 (17, 17, 7) (17, 17, 7) (120, 29, 17) (120, 29, 17) 129 12 129 12 true = true := by decide +kernel
private theorem box_5_26 : boxCertOK win5 (8, 8, 7) (8, 8, 7) (129, 29, 17) (129, 29, 17) 129 12 129 12 true = true := by decide +kernel
private theorem box_5_27 : boxCertOK win5 (45, 13, 5) (99, 11, 11) (45, 13, 5) (64, 41, 17) 72 1 129 12 false = true := by decide +kernel
private theorem box_5_28 : boxCertOK win5 (45, 13, 5) (64, 11, 11) (45, 13, 5) (109, 37, 8) 72 1 129 12 false = true := by decide +kernel
private theorem box_5_29 : boxCertOK win5 (45, 13, 5) (64, 11, 8) (45, 13, 5) (74, 36, 17) 72 1 129 12 false = true := by decide +kernel
private theorem box_5_30 : boxCertOK win5 (45, 13, 5) (54, 11, 8) (45, 13, 5) (95, 35, 11) 72 1 129 12 false = true := by decide +kernel
private theorem box_5_31 : boxCertOK win5 (45, 13, 5) (54, 11, 5) (45, 13, 5) (84, 34, 14) 72 1 129 12 false = true := by decide +kernel
private theorem box_5_32 : boxCertOK win5 (54, 6, 5) (54, 6, 5) (84, 35, 14) (84, 35, 14) 129 12 129 12 true = true := by decide +kernel
private theorem box_5_33 : boxCertOK win5 (44, 11, 5) (44, 11, 5) (86, 35, 14) (86, 35, 14) 129 12 129 12 true = true := by decide +kernel
private theorem box_5_34 : boxCertOK win5 (42, 11, 5) (42, 11, 5) (95, 35, 14) (95, 35, 14) 129 12 129 12 true = true := by decide +kernel
private theorem box_5_35 : boxCertOK win5 (54, 5, 5) (54, 5, 5) (95, 36, 14) (95, 36, 14) 129 12 129 12 true = true := by decide +kernel
private theorem box_5_36 : boxCertOK win5 (54, 11, 2) (54, 11, 2) (83, 36, 15) (83, 36, 15) 129 12 129 12 true = true := by decide +kernel
private theorem box_5_37 : boxCertOK win5 (45, 11, 2) (45, 11, 2) (95, 36, 15) (95, 36, 15) 129 12 129 12 true = true := by decide +kernel
private theorem box_5_38 : boxCertOK win5 (54, 11, 1) (54, 11, 1) (95, 36, 16) (95, 36, 16) 129 12 129 12 true = true := by decide +kernel
private theorem box_5_39 : boxCertOK win5 (54, 11, 0) (54, 11, 0) (95, 36, 17) (95, 36, 17) 129 12 129 12 true = true := by decide +kernel
private theorem box_5_40 : boxCertOK win5 (64, 4, 4) (64, 4, 4) (76, 37, 17) (76, 37, 17) 129 12 129 12 true = true := by decide +kernel
private theorem box_5_41 : boxCertOK win5 (52, 4, 4) (52, 4, 4) (95, 37, 17) (95, 37, 17) 129 12 129 12 true = true := by decide +kernel
private theorem box_5_42 : boxCertOK win5 (33, 11, 8) (33, 11, 8) (97, 37, 11) (97, 37, 11) 129 12 129 12 true = true := by decide +kernel
private theorem box_5_43 : boxCertOK win5 (33, 11, 5) (33, 11, 5) (97, 37, 17) (97, 37, 17) 129 12 129 12 true = true := by decide +kernel
private theorem box_5_44 : boxCertOK win5 (31, 11, 8) (31, 11, 8) (109, 37, 11) (109, 37, 11) 129 12 129 12 true = true := by decide +kernel
private theorem box_5_45 : boxCertOK win5 (31, 11, 5) (31, 11, 5) (109, 37, 17) (109, 37, 17) 129 12 129 12 true = true := by decide +kernel
private theorem box_5_46 : boxCertOK win5 (64, 3, 3) (64, 3, 3) (86, 41, 17) (86, 41, 17) 129 12 129 12 true = true := by decide +kernel
private theorem box_5_47 : boxCertOK win5 (42, 3, 3) (42, 3, 3) (109, 41, 17) (109, 41, 17) 129 12 129 12 true = true := by decide +kernel
private theorem box_5_48 : boxCertOK win5 (19, 11, 11) (19, 11, 11) (119, 41, 9) (119, 41, 9) 129 12 129 12 true = true := by decide +kernel
private theorem box_5_49 : boxCertOK win5 (9, 9, 9) (9, 9, 9) (129, 41, 9) (129, 41, 9) 129 12 129 12 true = true := by decide +kernel
private theorem box_5_50 : boxCertOK win5 (19, 11, 7) (19, 11, 7) (129, 41, 17) (129, 41, 17) 129 12 129 12 true = true := by decide +kernel

private theorem cover_win5 (S H : Cap3) (hs : Chamber3 S) (hm : Chamber3 H)
    (hc : leCap3 (addCap3 S H) (129, 41, 17)) : CoverAt win5 S H := by
  obtain ⟨hsu, hst⟩ := hs
  obtain ⟨hmu, hmt⟩ := hm
  obtain ⟨hd, ht, hu⟩ : S.1 + H.1 ≤ 129 ∧ S.2.1 + H.2.1 ≤ 41 ∧ S.2.2 + H.2.2 ≤ 17 := hc
  by_cases hsplit0 : S.2.1 ≤ 29
  · by_cases hsplit0 : S.2.2 ≤ 9
    · by_cases hsplit0 : S.2.1 ≤ 17
      · by_cases hsplit0 : S.2.1 ≤ 10
        · by_cases hsplit0 : S.1 ≤ 64
          · exact ⟨(64, 10, 9), (129, 41, 17),
              ⟨by change S.1 ≤ 64; omega, by change S.2.1 ≤ 10; omega, by change S.2.2 ≤ 9; omega⟩,
              ⟨by change H.1 ≤ 129; omega, by change H.2.1 ≤ 41; omega, by change H.2.2 ≤ 17; omega⟩, Or.inl box_5_0⟩
          · exact ⟨(129, 10, 9), (64, 41, 17),
              ⟨by change S.1 ≤ 129; omega, by change S.2.1 ≤ 10; omega, by change S.2.2 ≤ 9; omega⟩,
              ⟨by change H.1 ≤ 64; omega, by change H.2.1 ≤ 41; omega, by change H.2.2 ≤ 17; omega⟩, Or.inl box_5_1⟩
        · by_cases hsplit2 : S.2.2 ≤ 4
          · exact ⟨(129, 17, 4), (118, 30, 17),
              ⟨by change S.1 ≤ 129; omega, by change S.2.1 ≤ 17; omega, by change S.2.2 ≤ 4; omega⟩,
              ⟨by change H.1 ≤ 118; omega, by change H.2.1 ≤ 30; omega, by change H.2.2 ≤ 17; omega⟩, Or.inl box_5_2⟩
          · exact ⟨(129, 17, 9), (118, 30, 12),
              ⟨by change S.1 ≤ 129; omega, by change S.2.1 ≤ 17; omega, by change S.2.2 ≤ 9; omega⟩,
              ⟨by change H.1 ≤ 118; omega, by change H.2.1 ≤ 30; omega, by change H.2.2 ≤ 12; omega⟩, Or.inl box_5_3⟩
      · by_cases hsplit4 : S.2.2 ≤ 6
        · by_cases hsplit4 : S.1 ≤ 73
          · exact ⟨(73, 29, 6), (111, 23, 17),
              ⟨by change S.1 ≤ 73; omega, by change S.2.1 ≤ 29; omega, by change S.2.2 ≤ 6; omega⟩,
              ⟨by change H.1 ≤ 111; omega, by change H.2.1 ≤ 23; omega, by change H.2.2 ≤ 17; omega⟩, Or.inl box_5_4⟩
          · exact ⟨(129, 29, 6), (55, 23, 17),
              ⟨by change S.1 ≤ 129; omega, by change S.2.1 ≤ 29; omega, by change S.2.2 ≤ 6; omega⟩,
              ⟨by change H.1 ≤ 55; omega, by change H.2.1 ≤ 23; omega, by change H.2.2 ≤ 17; omega⟩, Or.inl box_5_5⟩
        · by_cases hsplit6 : S.1 ≤ 110
          · exact ⟨(110, 29, 9), (111, 23, 10),
              ⟨by change S.1 ≤ 110; omega, by change S.2.1 ≤ 29; omega, by change S.2.2 ≤ 9; omega⟩,
              ⟨by change H.1 ≤ 111; omega, by change H.2.1 ≤ 23; omega, by change H.2.2 ≤ 10; omega⟩, Or.inl box_5_6⟩
          · by_cases hsplit7 : S.1 ≤ 119
            · exact ⟨(119, 29, 9), (18, 18, 10),
                ⟨by change S.1 ≤ 119; omega, by change S.2.1 ≤ 29; omega, by change S.2.2 ≤ 9; omega⟩,
                ⟨by change H.1 ≤ 18; omega, by change H.2.1 ≤ 18; omega, by change H.2.2 ≤ 10; omega⟩, Or.inl box_5_7⟩
            · exact ⟨(129, 29, 9), (9, 9, 9),
                ⟨by change S.1 ≤ 129; omega, by change S.2.1 ≤ 29; omega, by change S.2.2 ≤ 9; omega⟩,
                ⟨by change H.1 ≤ 9; omega, by change H.2.1 ≤ 9; omega, by change H.2.2 ≤ 9; omega⟩, Or.inr box_5_8⟩
    · by_cases hsplit9 : S.1 ≤ 102
      · by_cases hsplit9 : S.1 ≤ 65
        · exact ⟨(65, 29, 17), (119, 31, 7),
            ⟨by change S.1 ≤ 65; omega, by change S.2.1 ≤ 29; omega, by change S.2.2 ≤ 17; omega⟩,
            ⟨by change H.1 ≤ 119; omega, by change H.2.1 ≤ 31; omega, by change H.2.2 ≤ 7; omega⟩, Or.inl box_5_9⟩
        · by_cases hsplit10 : S.2.1 ≤ 23
          · exact ⟨(102, 23, 17), (63, 31, 7),
              ⟨by change S.1 ≤ 102; omega, by change S.2.1 ≤ 23; omega, by change S.2.2 ≤ 17; omega⟩,
              ⟨by change H.1 ≤ 63; omega, by change H.2.1 ≤ 31; omega, by change H.2.2 ≤ 7; omega⟩, Or.inl box_5_10⟩
          · by_cases hsplit11 : S.1 ≤ 88
            · exact ⟨(88, 29, 17), (63, 17, 7),
                ⟨by change S.1 ≤ 88; omega, by change S.2.1 ≤ 29; omega, by change S.2.2 ≤ 17; omega⟩,
                ⟨by change H.1 ≤ 63; omega, by change H.2.1 ≤ 17; omega, by change H.2.2 ≤ 7; omega⟩, Or.inl box_5_11⟩
            · by_cases hsplit12 : S.2.2 ≤ 15
              · by_cases hsplit12 : S.2.2 ≤ 14
                · by_cases hsplit12 : S.2.2 ≤ 12
                  · exact ⟨(102, 29, 12), (40, 17, 7),
                      ⟨by change S.1 ≤ 102; omega, by change S.2.1 ≤ 29; omega, by change S.2.2 ≤ 12; omega⟩,
                      ⟨by change H.1 ≤ 40; omega, by change H.2.1 ≤ 17; omega, by change H.2.2 ≤ 7; omega⟩, Or.inl box_5_12⟩
                  · by_cases hsplit13 : S.2.1 ≤ 26
                    · exact ⟨(102, 26, 14), (40, 17, 4),
                        ⟨by change S.1 ≤ 102; omega, by change S.2.1 ≤ 26; omega, by change S.2.2 ≤ 14; omega⟩,
                        ⟨by change H.1 ≤ 40; omega, by change H.2.1 ≤ 17; omega, by change H.2.2 ≤ 4; omega⟩, Or.inl box_5_13⟩
                    · exact ⟨(102, 29, 14), (40, 14, 4),
                        ⟨by change S.1 ≤ 102; omega, by change S.2.1 ≤ 29; omega, by change S.2.2 ≤ 14; omega⟩,
                        ⟨by change H.1 ≤ 40; omega, by change H.2.1 ≤ 14; omega, by change H.2.2 ≤ 4; omega⟩, Or.inr box_5_14⟩
                · by_cases hsplit15 : S.1 ≤ 95
                  · exact ⟨(95, 29, 15), (40, 17, 2),
                      ⟨by change S.1 ≤ 95; omega, by change S.2.1 ≤ 29; omega, by change S.2.2 ≤ 15; omega⟩,
                      ⟨by change H.1 ≤ 40; omega, by change H.2.1 ≤ 17; omega, by change H.2.2 ≤ 2; omega⟩, Or.inr box_5_15⟩
                  · exact ⟨(102, 29, 15), (33, 17, 2),
                      ⟨by change S.1 ≤ 102; omega, by change S.2.1 ≤ 29; omega, by change S.2.2 ≤ 15; omega⟩,
                      ⟨by change H.1 ≤ 33; omega, by change H.2.1 ≤ 17; omega, by change H.2.2 ≤ 2; omega⟩, Or.inr box_5_16⟩
              · exact ⟨(102, 29, 17), (40, 17, 1),
                  ⟨by change S.1 ≤ 102; omega, by change S.2.1 ≤ 29; omega, by change S.2.2 ≤ 17; omega⟩,
                  ⟨by change H.1 ≤ 40; omega, by change H.2.1 ≤ 17; omega, by change H.2.2 ≤ 1; omega⟩, Or.inr box_5_17⟩
      · by_cases hsplit18 : S.1 ≤ 111
        · by_cases hsplit18 : S.2.1 ≤ 26
          · by_cases hsplit18 : S.2.1 ≤ 25
            · by_cases hsplit18 : S.2.2 ≤ 16
              · by_cases hsplit18 : S.1 ≤ 110
                · by_cases hsplit18 : S.2.1 ≤ 24
                  · exact ⟨(110, 24, 16), (26, 26, 7),
                      ⟨by change S.1 ≤ 110; omega, by change S.2.1 ≤ 24; omega, by change S.2.2 ≤ 16; omega⟩,
                      ⟨by change H.1 ≤ 26; omega, by change H.2.1 ≤ 26; omega, by change H.2.2 ≤ 7; omega⟩, Or.inl box_5_18⟩
                  · by_cases hsplit19 : S.2.2 ≤ 12
                    · exact ⟨(110, 25, 12), (26, 16, 7),
                        ⟨by change S.1 ≤ 110; omega, by change S.2.1 ≤ 25; omega, by change S.2.2 ≤ 12; omega⟩,
                        ⟨by change H.1 ≤ 26; omega, by change H.2.1 ≤ 16; omega, by change H.2.2 ≤ 7; omega⟩, Or.inl box_5_19⟩
                    · exact ⟨(110, 25, 16), (26, 16, 4),
                        ⟨by change S.1 ≤ 110; omega, by change S.2.1 ≤ 25; omega, by change S.2.2 ≤ 16; omega⟩,
                        ⟨by change H.1 ≤ 26; omega, by change H.2.1 ≤ 16; omega, by change H.2.2 ≤ 4; omega⟩, Or.inr box_5_20⟩
                · exact ⟨(111, 25, 16), (18, 18, 7),
                    ⟨by change S.1 ≤ 111; omega, by change S.2.1 ≤ 25; omega, by change S.2.2 ≤ 16; omega⟩,
                    ⟨by change H.1 ≤ 18; omega, by change H.2.1 ≤ 18; omega, by change H.2.2 ≤ 7; omega⟩, Or.inr box_5_21⟩
              · exact ⟨(111, 25, 17), (26, 24, 0),
                  ⟨by change S.1 ≤ 111; omega, by change S.2.1 ≤ 25; omega, by change S.2.2 ≤ 17; omega⟩,
                  ⟨by change H.1 ≤ 26; omega, by change H.2.1 ≤ 24; omega, by change H.2.2 ≤ 0; omega⟩, Or.inr box_5_22⟩
            · exact ⟨(111, 26, 17), (26, 15, 7),
                ⟨by change S.1 ≤ 111; omega, by change S.2.1 ≤ 26; omega, by change S.2.2 ≤ 17; omega⟩,
                ⟨by change H.1 ≤ 26; omega, by change H.2.1 ≤ 15; omega, by change H.2.2 ≤ 7; omega⟩, Or.inr box_5_23⟩
          · exact ⟨(111, 29, 17), (26, 14, 7),
              ⟨by change S.1 ≤ 111; omega, by change S.2.1 ≤ 29; omega, by change S.2.2 ≤ 17; omega⟩,
              ⟨by change H.1 ≤ 26; omega, by change H.2.1 ≤ 14; omega, by change H.2.2 ≤ 7; omega⟩, Or.inr box_5_24⟩
        · by_cases hsplit25 : S.1 ≤ 120
          · exact ⟨(120, 29, 17), (17, 17, 7),
              ⟨by change S.1 ≤ 120; omega, by change S.2.1 ≤ 29; omega, by change S.2.2 ≤ 17; omega⟩,
              ⟨by change H.1 ≤ 17; omega, by change H.2.1 ≤ 17; omega, by change H.2.2 ≤ 7; omega⟩, Or.inr box_5_25⟩
          · exact ⟨(129, 29, 17), (8, 8, 7),
              ⟨by change S.1 ≤ 129; omega, by change S.2.1 ≤ 29; omega, by change S.2.2 ≤ 17; omega⟩,
              ⟨by change H.1 ≤ 8; omega, by change H.2.1 ≤ 8; omega, by change H.2.2 ≤ 7; omega⟩, Or.inr box_5_26⟩
  · by_cases hsplit27 : S.1 ≤ 109
    · by_cases hsplit27 : S.1 ≤ 64
      · exact ⟨(64, 41, 17), (99, 11, 11),
          ⟨by change S.1 ≤ 64; omega, by change S.2.1 ≤ 41; omega, by change S.2.2 ≤ 17; omega⟩,
          ⟨by change H.1 ≤ 99; omega, by change H.2.1 ≤ 11; omega, by change H.2.2 ≤ 11; omega⟩, Or.inl box_5_27⟩
      · by_cases hsplit28 : S.2.1 ≤ 37
        · by_cases hsplit28 : S.2.2 ≤ 8
          · exact ⟨(109, 37, 8), (64, 11, 11),
              ⟨by change S.1 ≤ 109; omega, by change S.2.1 ≤ 37; omega, by change S.2.2 ≤ 8; omega⟩,
              ⟨by change H.1 ≤ 64; omega, by change H.2.1 ≤ 11; omega, by change H.2.2 ≤ 11; omega⟩, Or.inl box_5_28⟩
          · by_cases hsplit29 : S.1 ≤ 97
            · by_cases hsplit29 : S.1 ≤ 95
              · by_cases hsplit29 : S.2.1 ≤ 36
                · by_cases hsplit29 : S.1 ≤ 74
                  · exact ⟨(74, 36, 17), (64, 11, 8),
                      ⟨by change S.1 ≤ 74; omega, by change S.2.1 ≤ 36; omega, by change S.2.2 ≤ 17; omega⟩,
                      ⟨by change H.1 ≤ 64; omega, by change H.2.1 ≤ 11; omega, by change H.2.2 ≤ 8; omega⟩, Or.inl box_5_29⟩
                  · by_cases hsplit30 : S.2.2 ≤ 15
                    · by_cases hsplit30 : S.2.2 ≤ 14
                      · by_cases hsplit30 : S.2.1 ≤ 35
                        · by_cases hsplit30 : S.2.2 ≤ 11
                          · exact ⟨(95, 35, 11), (54, 11, 8),
                              ⟨by change S.1 ≤ 95; omega, by change S.2.1 ≤ 35; omega, by change S.2.2 ≤ 11; omega⟩,
                              ⟨by change H.1 ≤ 54; omega, by change H.2.1 ≤ 11; omega, by change H.2.2 ≤ 8; omega⟩, Or.inl box_5_30⟩
                          · by_cases hsplit31 : S.1 ≤ 86
                            · by_cases hsplit31 : S.1 ≤ 84
                              · by_cases hsplit31 : S.2.1 ≤ 34
                                · exact ⟨(84, 34, 14), (54, 11, 5),
                                    ⟨by change S.1 ≤ 84; omega, by change S.2.1 ≤ 34; omega, by change S.2.2 ≤ 14; omega⟩,
                                    ⟨by change H.1 ≤ 54; omega, by change H.2.1 ≤ 11; omega, by change H.2.2 ≤ 5; omega⟩, Or.inl box_5_31⟩
                                · exact ⟨(84, 35, 14), (54, 6, 5),
                                    ⟨by change S.1 ≤ 84; omega, by change S.2.1 ≤ 35; omega, by change S.2.2 ≤ 14; omega⟩,
                                    ⟨by change H.1 ≤ 54; omega, by change H.2.1 ≤ 6; omega, by change H.2.2 ≤ 5; omega⟩, Or.inr box_5_32⟩
                              · exact ⟨(86, 35, 14), (44, 11, 5),
                                  ⟨by change S.1 ≤ 86; omega, by change S.2.1 ≤ 35; omega, by change S.2.2 ≤ 14; omega⟩,
                                  ⟨by change H.1 ≤ 44; omega, by change H.2.1 ≤ 11; omega, by change H.2.2 ≤ 5; omega⟩, Or.inr box_5_33⟩
                            · exact ⟨(95, 35, 14), (42, 11, 5),
                                ⟨by change S.1 ≤ 95; omega, by change S.2.1 ≤ 35; omega, by change S.2.2 ≤ 14; omega⟩,
                                ⟨by change H.1 ≤ 42; omega, by change H.2.1 ≤ 11; omega, by change H.2.2 ≤ 5; omega⟩, Or.inr box_5_34⟩
                        · exact ⟨(95, 36, 14), (54, 5, 5),
                            ⟨by change S.1 ≤ 95; omega, by change S.2.1 ≤ 36; omega, by change S.2.2 ≤ 14; omega⟩,
                            ⟨by change H.1 ≤ 54; omega, by change H.2.1 ≤ 5; omega, by change H.2.2 ≤ 5; omega⟩, Or.inr box_5_35⟩
                      · by_cases hsplit36 : S.1 ≤ 83
                        · exact ⟨(83, 36, 15), (54, 11, 2),
                            ⟨by change S.1 ≤ 83; omega, by change S.2.1 ≤ 36; omega, by change S.2.2 ≤ 15; omega⟩,
                            ⟨by change H.1 ≤ 54; omega, by change H.2.1 ≤ 11; omega, by change H.2.2 ≤ 2; omega⟩, Or.inr box_5_36⟩
                        · exact ⟨(95, 36, 15), (45, 11, 2),
                            ⟨by change S.1 ≤ 95; omega, by change S.2.1 ≤ 36; omega, by change S.2.2 ≤ 15; omega⟩,
                            ⟨by change H.1 ≤ 45; omega, by change H.2.1 ≤ 11; omega, by change H.2.2 ≤ 2; omega⟩, Or.inr box_5_37⟩
                    · by_cases hsplit38 : S.2.2 ≤ 16
                      · exact ⟨(95, 36, 16), (54, 11, 1),
                          ⟨by change S.1 ≤ 95; omega, by change S.2.1 ≤ 36; omega, by change S.2.2 ≤ 16; omega⟩,
                          ⟨by change H.1 ≤ 54; omega, by change H.2.1 ≤ 11; omega, by change H.2.2 ≤ 1; omega⟩, Or.inr box_5_38⟩
                      · exact ⟨(95, 36, 17), (54, 11, 0),
                          ⟨by change S.1 ≤ 95; omega, by change S.2.1 ≤ 36; omega, by change S.2.2 ≤ 17; omega⟩,
                          ⟨by change H.1 ≤ 54; omega, by change H.2.1 ≤ 11; omega, by change H.2.2 ≤ 0; omega⟩, Or.inr box_5_39⟩
                · by_cases hsplit40 : S.1 ≤ 76
                  · exact ⟨(76, 37, 17), (64, 4, 4),
                      ⟨by change S.1 ≤ 76; omega, by change S.2.1 ≤ 37; omega, by change S.2.2 ≤ 17; omega⟩,
                      ⟨by change H.1 ≤ 64; omega, by change H.2.1 ≤ 4; omega, by change H.2.2 ≤ 4; omega⟩, Or.inr box_5_40⟩
                  · exact ⟨(95, 37, 17), (52, 4, 4),
                      ⟨by change S.1 ≤ 95; omega, by change S.2.1 ≤ 37; omega, by change S.2.2 ≤ 17; omega⟩,
                      ⟨by change H.1 ≤ 52; omega, by change H.2.1 ≤ 4; omega, by change H.2.2 ≤ 4; omega⟩, Or.inr box_5_41⟩
              · by_cases hsplit42 : S.2.2 ≤ 11
                · exact ⟨(97, 37, 11), (33, 11, 8),
                    ⟨by change S.1 ≤ 97; omega, by change S.2.1 ≤ 37; omega, by change S.2.2 ≤ 11; omega⟩,
                    ⟨by change H.1 ≤ 33; omega, by change H.2.1 ≤ 11; omega, by change H.2.2 ≤ 8; omega⟩, Or.inr box_5_42⟩
                · exact ⟨(97, 37, 17), (33, 11, 5),
                    ⟨by change S.1 ≤ 97; omega, by change S.2.1 ≤ 37; omega, by change S.2.2 ≤ 17; omega⟩,
                    ⟨by change H.1 ≤ 33; omega, by change H.2.1 ≤ 11; omega, by change H.2.2 ≤ 5; omega⟩, Or.inr box_5_43⟩
            · by_cases hsplit44 : S.2.2 ≤ 11
              · exact ⟨(109, 37, 11), (31, 11, 8),
                  ⟨by change S.1 ≤ 109; omega, by change S.2.1 ≤ 37; omega, by change S.2.2 ≤ 11; omega⟩,
                  ⟨by change H.1 ≤ 31; omega, by change H.2.1 ≤ 11; omega, by change H.2.2 ≤ 8; omega⟩, Or.inr box_5_44⟩
              · exact ⟨(109, 37, 17), (31, 11, 5),
                  ⟨by change S.1 ≤ 109; omega, by change S.2.1 ≤ 37; omega, by change S.2.2 ≤ 17; omega⟩,
                  ⟨by change H.1 ≤ 31; omega, by change H.2.1 ≤ 11; omega, by change H.2.2 ≤ 5; omega⟩, Or.inr box_5_45⟩
        · by_cases hsplit46 : S.1 ≤ 86
          · exact ⟨(86, 41, 17), (64, 3, 3),
              ⟨by change S.1 ≤ 86; omega, by change S.2.1 ≤ 41; omega, by change S.2.2 ≤ 17; omega⟩,
              ⟨by change H.1 ≤ 64; omega, by change H.2.1 ≤ 3; omega, by change H.2.2 ≤ 3; omega⟩, Or.inr box_5_46⟩
          · exact ⟨(109, 41, 17), (42, 3, 3),
              ⟨by change S.1 ≤ 109; omega, by change S.2.1 ≤ 41; omega, by change S.2.2 ≤ 17; omega⟩,
              ⟨by change H.1 ≤ 42; omega, by change H.2.1 ≤ 3; omega, by change H.2.2 ≤ 3; omega⟩, Or.inr box_5_47⟩
    · by_cases hsplit48 : S.2.2 ≤ 9
      · by_cases hsplit48 : S.1 ≤ 119
        · exact ⟨(119, 41, 9), (19, 11, 11),
            ⟨by change S.1 ≤ 119; omega, by change S.2.1 ≤ 41; omega, by change S.2.2 ≤ 9; omega⟩,
            ⟨by change H.1 ≤ 19; omega, by change H.2.1 ≤ 11; omega, by change H.2.2 ≤ 11; omega⟩, Or.inr box_5_48⟩
        · exact ⟨(129, 41, 9), (9, 9, 9),
            ⟨by change S.1 ≤ 129; omega, by change S.2.1 ≤ 41; omega, by change S.2.2 ≤ 9; omega⟩,
            ⟨by change H.1 ≤ 9; omega, by change H.2.1 ≤ 9; omega, by change H.2.2 ≤ 9; omega⟩, Or.inr box_5_49⟩
      · exact ⟨(129, 41, 17), (19, 11, 7),
          ⟨by change S.1 ≤ 129; omega, by change S.2.1 ≤ 41; omega, by change S.2.2 ≤ 17; omega⟩,
          ⟨by change H.1 ≤ 19; omega, by change H.2.1 ≤ 11; omega, by change H.2.2 ≤ 7; omega⟩, Or.inr box_5_50⟩

private theorem cover_window (i : Fin 6) (S H : Cap3) (hs : Chamber3 S) (hm : Chamber3 H)
    (hc : leCap3 (addCap3 S H) ((win i).h1.D, (win i).h1.t, (win i).h1.u)) :
    CoverAt (win i) S H := by
  fin_cases i
  · exact cover_win0 S H hs hm hc
  · exact cover_win1 S H hs hm hc
  · exact cover_win2 S H hs hm hc
  · exact cover_win3 S H hs hm hc
  · exact cover_win4 S H hs hm hc
  · exact cover_win5 S H hs hm hc

private lemma leClass3_mk {c1 : Cap3} {a1 d2 t2 u2 a2 : ℕ}
    (hd : c1.1 ≤ d2) (ht : c1.2.1 ≤ t2) (hu : c1.2.2 ≤ u2) (ha : a1 ≤ a2) :
    leClass3 (c1, a1) ((d2, t2, u2), a2) :=
  ⟨⟨hd, ht, hu⟩, ha⟩

private lemma trueWeightLT_mono {R : Poly4} {k M1 M2 : ℕ}
    (h1 : TrueWeightLT R k M1) (hle : M1 ≤ M2) : TrueWeightLT R k M2 := by
  rcases h1 with ⟨R0, c, hc, hR, hwt⟩
  exact ⟨R0, c, hc, hR, fun m hm => lt_of_lt_of_le (hwt m hm) hle⟩

private lemma hasseDeriv_C_mul_poly5 (r : ℕ) (S : Poly4) (H : Poly5) :
    Polynomial.hasseDeriv r (Polynomial.C S * H) = Polynomial.C S * Polynomial.hasseDeriv r H := by
  rw [← Polynomial.smul_eq_C_mul, ← Polynomial.smul_eq_C_mul, map_smul]

private lemma specFrob_C_mul (S : Poly4) (H : Poly5) :
    specFrob (Polynomial.C S * H) = S * specFrob H := by
  rw [map_mul]
  congr 1
  simp [specFrob]

/-- Off the zero locus of the stripped static content `S_stat`, mixed Hasse vanishing of `H`
transfers verbatim to the static-free quotient `H'`. -/
private lemma stripped_hasse_vanishing {u del} (M : P1.ModelAt 34397 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) {H : Source2} {S_stat : Poly4} {H' : Poly5} {g : ℕ}
    (hSZ : IsZFree S_stat) (hfac : sourceToPoly5 H = Polynomial.C S_stat * H')
    (hzero : ∀ γ ∈ Γ, ∀ r0 ≤ g, ∀ r1 ≤ g,
      evalAt2 (sourceHasse2 1 r1 (sourceHasse2 0 r0 H)) (M.label γ) (F.scalar γ) = 0) :
    ∀ γ ∈ Γ, MvPolynomial.eval (jetPoint M F γ) S_stat ≠ 0 →
      ∀ r0 ≤ g, ∀ r1 ≤ g,
        MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r1 (hasseZ5 r0 H'))) = 0 := by
  intro γ hγ hS_nz r0 hr0 r1 hr1
  have hprod0 : MvPolynomial.eval (jetPoint M F γ) S_stat *
      MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r1 (hasseZ5 r0 H'))) = 0 := by
    rw [← map_mul, ← specFrob_C_mul, ← hasseDeriv_C_mul_poly5, ← hasseZ5_C_mul_of_isZFree r0 hSZ,
      ← hfac, ← sourceToPoly5_hasseZ, ← sourceToPoly5_hasseV]
    change MvPolynomial.aeval (jetPoint M F γ)
      (specFrob (sourceToPoly5 (sourceHasse2 1 r1 (sourceHasse2 0 r0 H)))) = 0
    rw [aeval_jetPoint_specFrob, hzero γ hγ r0 hr0 r1 hr1, map_zero]
  exact (mul_eq_zero.mp hprod0).resolve_left hS_nz

private lemma apply_box_cert {u del} (M : P1.ModelAt 34397 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (hlo : 1641 ≤ M.overhead) (hhi : M.overhead ≤ 3300)
    (h22J : IsolatedJet22JSpec) (banks : MiddleBanksData M F)
    {C0 C1 C0_stat C1_stat : Cap3} {B0 g0 B1 g1 : ℕ} {selfCascade : Bool}
    {S0_stat S1_stat : Poly4} {H0' H1' : Poly5}
    (hcert : boxCertOK (win banks.wIdx) C0 C1 C0_stat C1_stat B0 g0 B1 g1 selfCascade = true)
    (hS0_ne : S0_stat ≠ 0) (hS0_Z : IsZFree S0_stat) (hS0_cap : HasCap3 (C0_stat, 0) S0_stat)
    (hS0_wt : TrueWeightLT S0_stat (b7000 + M.overhead.toNat) p7000)
    (hS1_ne : S1_stat ≠ 0) (hS1_Z : IsZFree S1_stat) (hS1_cap : HasCap3 (C1_stat, 0) S1_stat)
    (hS1_wt : TrueWeightLT S1_stat (b7000 + M.overhead.toNat) p7000)
    (hH0'_ne : H0' ≠ 0) (hH1'_ne : H1' ≠ 0)
    (hH0'_prim : ∀ p : Poly3, Irreducible p → ¬ ∀ j i, emb34 p ∣ zCoeff i (H0'.coeff j))
    (hH1'_prim : ∀ p : Poly3, Irreducible p → ¬ ∀ j i, emb34 p ∣ zCoeff i (H1'.coeff j))
    (hH0'_deg : H0'.natDegree ≤ B0) (hH0'_cap : ∀ j, HasCap3 (C0, B0) (H0'.coeff j))
    (hH1'_deg : H1'.natDegree ≤ B1) (hH1'_cap : ∀ j, HasCap3 (C1, B1) (H1'.coeff j))
    (hH0_van : ∀ γ ∈ Γ, MvPolynomial.eval (jetPoint M F γ) S0_stat ≠ 0 →
      ∀ r0 ≤ g0, ∀ r1 ≤ g0, MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r1 (hasseZ5 r0 H0'))) = 0)
    (hH1_van : ∀ γ ∈ Γ, MvPolynomial.eval (jetPoint M F γ) S1_stat ≠ 0 →
      ∀ r0 ≤ g1, ∀ r1 ≤ g1, MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r1 (hasseZ5 r0 H1'))) = 0)
    (hself : selfCascade = true → S0_stat = S1_stat) :
    Γ.card ≤ midBudget7000 := by
  unfold boxCertOK at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
  rcases hcert with ⟨⟨⟨_, _⟩, hguards⟩, hbud⟩
  exact (cascade_ladder_bound M F hlo hhi h22J banks
    hS0_ne hS0_Z hS0_cap hS0_wt hS1_ne hS1_Z hS1_cap hS1_wt
    hH0'_ne hH1'_ne hH0'_prim hH1'_prim hH0'_deg hH0'_cap hH1'_deg hH1'_cap
    hH0_van hH1_van hself hguards).trans hbud

/-- **Middle-Band Closure Theorem (`middle_window_3215`):**
Assuming `IsolatedJet22JSpec`, every anchored KoalaBear `70.03`-bit family with pole
overhead `1641 ≤ M.overhead ≤ 3300` has cardinality at most `midBudget7000`. -/
theorem middle_window_3215 (h22J : IsolatedJet22JSpec) : MiddleWindow3215 := by
  intro u D M Γ hFam hlo hhi
  obtain ⟨banks⟩ := middle_banks_7000 M hFam hlo hhi
  set W := win banks.wIdx
  have hk2 : 2 ≤ b7000 + M.overhead.toNat := by unfold b7000; omega
  obtain ⟨S0_stat, H0', hS0_ne, hS0_Z, hH0'_ne, hfac0, hH0'_prim, hcap0_le, hH0'_deg, hH0'_cap0, hS0_wt0⟩ :=
    stripStaticContent5 hk2 banks.H0_ne banks.H0_amb
  obtain ⟨S1_stat, H1', hS1_ne, hS1_Z, hH1'_ne, hfac1, hH1'_prim, hcap1_le, hH1'_deg, hH1'_cap0, hS1_wt0⟩ :=
    stripStaticContent5 hk2 banks.H1_ne banks.H1_amb
  have hH0_van := stripped_hasse_vanishing M hFam hS0_Z hfac0 banks.H0_zero
  have hH1_van := stripped_hasse_vanishing M hFam hS1_Z hfac1 banks.H1_zero
  have hW_eq : win banks.wIdx = W := rfl
  rw [hW_eq] at hcap0_le hcap1_le hH0'_deg hH0'_cap0 hH1'_deg hH1'_cap0 hS0_wt0 hS1_wt0 hH0_van hH1_van
  have hS0_le : leCap3 (exactCap3 S0_stat) (W.h0.D, W.h0.t, W.h0.u) :=
    ⟨by have := hcap0_le.1; dsimp [addCap3] at this ⊢; omega,
     by have := hcap0_le.2.1; dsimp [addCap3] at this ⊢; omega,
     by have := hcap0_le.2.2; dsimp [addCap3] at this ⊢; omega⟩
  have hH0'_le : leCap3 (cap3OfPoly5 H0') (W.h0.D, W.h0.t, W.h0.u) :=
    ⟨by have := hcap0_le.1; dsimp [addCap3] at this ⊢; omega,
     by have := hcap0_le.2.1; dsimp [addCap3] at this ⊢; omega,
     by have := hcap0_le.2.2; dsimp [addCap3] at this ⊢; omega⟩
  have hS0_cap_full : HasCap3 ((W.h0.D, W.h0.t, W.h0.u), 0) S0_stat :=
    hasCap3_mono (hasCap3_exactCap3 hS0_Z) ⟨hS0_le, le_rfl⟩
  have hH0'_cap_full : ∀ j, HasCap3 ((W.h0.D, W.h0.t, W.h0.u), W.h0.A) (H0'.coeff j) :=
    fun j => hasCap3_mono (hH0'_cap0 j) ⟨hH0'_le, le_rfl⟩
  -- Helper to lift `boxCertOK` weight checks to `TrueWeightLT _ _ p7000`:
  have hwt_of_cert : ∀ {C0 C1 C0_stat C1_stat : Cap3} {B0 g0 B1 g1 : ℕ} {selfCascade : Bool},
      boxCertOK W C0 C1 C0_stat C1_stat B0 g0 B1 g1 selfCascade = true →
      TrueWeightLT S0_stat (b7000 + M.overhead.toNat) p7000 ∧
      TrueWeightLT S1_stat (b7000 + M.overhead.toNat) p7000 := fun hcert => by
    unfold boxCertOK at hcert
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
    rcases hcert with ⟨⟨⟨hw0, hw1⟩, _⟩, _⟩
    have hm0 : W.h0.S * T7000 + 2 * M.overhead.toNat * (W.h0.D + W.h0.w) ≤ p7000 :=
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 banks.hhi)) _).trans hw0
    have hm1 : W.h1.S * T7000 + 2 * M.overhead.toNat * (W.h1.D + W.h1.w) ≤ p7000 :=
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 banks.hhi)) _).trans hw1
    exact ⟨trueWeightLT_mono hS0_wt0 hm0, trueWeightLT_mono hS1_wt0 hm1⟩
  obtain ⟨s, m, hs, hm, hbox⟩ :=
    cover_window banks.wIdx (exactCap3 S1_stat) (cap3OfPoly5 H1')
      (chamber3_exactCap3 S1_stat) (chamber3_cap3OfPoly5 H1') hcap1_le
  have hS1_cap : HasCap3 (s, 0) S1_stat :=
    hasCap3_mono (hasCap3_exactCap3 hS1_Z) ⟨hs, le_rfl⟩
  have hH1_cap : ∀ j, HasCap3 (m, W.h1.A) (H1'.coeff j) :=
    fun j => hasCap3_mono (hH1'_cap0 j) ⟨hm, le_rfl⟩
  rcases hbox with hbox | hbox
  · have ⟨hw0, hw1⟩ := hwt_of_cert hbox
    exact apply_box_cert M hFam hlo hhi h22J banks hbox
      hS0_ne hS0_Z hS0_cap_full hw0
      hS1_ne hS1_Z hS1_cap hw1
      hH0'_ne hH1'_ne hH0'_prim hH1'_prim hH0'_deg hH0'_cap_full
      hH1'_deg hH1_cap hH0_van hH1_van (fun h => by cases h)
  · have hw1 := (hwt_of_cert hbox).2
    exact apply_box_cert M hFam hlo hhi h22J banks hbox
      hS1_ne hS1_Z hS1_cap hw1
      hS1_ne hS1_Z hS1_cap hw1
      hH1'_ne hH1'_ne hH1'_prim hH1'_prim hH1'_deg hH1_cap
      hH1'_deg hH1_cap hH1_van hH1_van (fun _ => rfl)

end

end Koala7000.MiddleWindow7000

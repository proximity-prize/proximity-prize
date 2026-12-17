import ProximityPrize.SubmissionLower.OrdExtra86
import ProximityPrize.SubmissionLower.CatalogueBase86

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Koala6978.Mid80.Books
noncomputable section

open Finset Polynomial
open K1 (K I p)
open K1_14 (L Shape)
open K1_14_1 (PoleData CRTLift poleProduct MarkResidues)
open _root_.Lower6960 _root_.Research6969 Research6966
open Far6969RescueGeometry (Model Family)
open JointLedger (Book)
open Koala6978.Band78.PacketS2 (Packet)
open Koala6978.Band78.OrdinaryBoundsS2 (Source)
open Koala6978.Band78.OrdinaryCellS2 (Row)
open Koala6978.Band78.OrdinaryRouteS2 (Context Done Tail plain power_rect_bank join)
open Koala6978.Band78.OrdinaryCompleteS2 (pricesS2 count_small_s2)

open Koala6978.Mid80.OrdSources
open Koala6978.Mid80
open scoped Classical

def book_6 : Book := ⟨177193099112295409, 5777, 5000000000000, 1490000000000⟩
abbrev mWidY_6 : ℕ := 3686
abbrev mDeg_6 : ℕ := 900

namespace Book_6
local notation "CertifiedRow" => Done env 2401 2703 target book_6 mWidY_6 mDeg_6
private abbrev T := Tail env 2401 2703 target book_6 mWidY_6 mDeg_6
private theorem PL (b : Row env 2401 2703)
    (ok : b.check target book_6 mWidY_6 mDeg_6 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2703 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    CertifiedRow (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2703 2401 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2703 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2401) ≤ bk.shape.m * 179497 := by decide) (h7 : bk.shape.J < 131071 - 2703 := by decide)
    (h8 : bk.shape.m * 179497 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179497 := by decide) :
    CertifiedRow r :=
  power_rect_bank (env := env) (first := 2401) (last := 2703) (target := target) (m := book_6) (mWidY := mWidY_6) (g := mDeg_6) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 80 := by decide)
    (h5 : order2Check book_6 mWidY_6 mDeg_6 e0 c a s1 = true := by decide +kernel) :
    CertifiedRow ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_6) (mWidY := mWidY_6) (g := mDeg_6) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128368 - 1) loS shS)) 2703 2401 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128368 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2703 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2401) ≤ bk.shape.m * 179497 := by decide) (h7 : bk.shape.J < 131071 - 2703 := by decide)
    (h8 : bk.shape.m * 179497 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179497 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128368 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b31_1 : CertifiedRow ⟨31, 32, 2, 1, 0, some 61⟩ := (PL ⟨31,32,2,1,0,some 61,128367,[],.affine⟩)
private theorem b31_2 : CertifiedRow ⟨31, 32, 3, 2, 0, some 61⟩ := (O2 31 32 3 2 0 61)
private theorem b31_3 : CertifiedRow ⟨31, 32, 4, 3, 0, some 58⟩ := (O2 31 32 4 3 0 58)
private theorem b31_4 : CertifiedRow ⟨31, 32, 5, 4, 0, some 56⟩ := (O2 31 32 5 4 0 56)
private theorem b31_5 : CertifiedRow ⟨31, 32, 6, 5, 0, some 52⟩ := (O2 31 32 6 5 0 52)
private theorem b31_6 : CertifiedRow ⟨31, 32, 7, 6, 0, some 35⟩ := (O2 31 32 7 6 0 35)
private theorem b33_1 : CertifiedRow ⟨33, 35, 5, 1, 0, some 61⟩ := (PL ⟨33,35,5,1,0,some 61,128367,[],.affine⟩)
private theorem b33_2 : CertifiedRow ⟨33, 35, 6, 2, 0, some 61⟩ := (O2 33 35 6 2 0 61)
private theorem b33_3 : CertifiedRow ⟨33, 35, 7, 3, 0, some 58⟩ := (O2 33 35 7 3 0 58)
private theorem b33_4 : CertifiedRow ⟨33, 35, 8, 4, 0, some 56⟩ := (O2 33 35 8 4 0 56)
private theorem b33_5 : CertifiedRow ⟨33, 35, 9, 5, 0, some 52⟩ := (O2 33 35 9 5 0 52)
private theorem b33_6 : CertifiedRow ⟨33, 35, 10, 6, 0, some 35⟩ := (O2 33 35 10 6 0 35)
private theorem b36_1 : CertifiedRow ⟨36, 38, 8, 1, 0, some 61⟩ := (PL ⟨36,38,8,1,0,some 61,128367,[],.affine⟩)
private theorem b36_2 : CertifiedRow ⟨36, 38, 9, 2, 0, some 61⟩ := (O2 36 38 9 2 0 61)
private theorem b36_3 : CertifiedRow ⟨36, 38, 10, 3, 0, some 58⟩ := (O2 36 38 10 3 0 58)
private theorem b36_4 : CertifiedRow ⟨36, 38, 11, 4, 0, some 56⟩ := (O2 36 38 11 4 0 56)
private theorem b36_5 : CertifiedRow ⟨36, 38, 12, 5, 0, some 52⟩ := (O2 36 38 12 5 0 52)
private theorem b36_6 : CertifiedRow ⟨36, 38, 13, 6, 0, some 35⟩ := (O2 36 38 13 6 0 35)
private theorem b39_1 : CertifiedRow ⟨39, 40, 10, 1, 0, some 61⟩ := (PL ⟨39,40,10,1,0,some 61,128367,[],.affine⟩)
private theorem b39_2 : CertifiedRow ⟨39, 40, 11, 2, 0, some 61⟩ := (O2 39 40 11 2 0 61)
private theorem b39_3 : CertifiedRow ⟨39, 40, 12, 3, 0, some 58⟩ := (O2 39 40 12 3 0 58)
private theorem b39_4 : CertifiedRow ⟨39, 40, 13, 4, 0, some 56⟩ := (O2 39 40 13 4 0 56)
private theorem b39_5 : CertifiedRow ⟨39, 40, 14, 5, 0, some 52⟩ := (O2 39 40 14 5 0 52)
private theorem b39_6 : CertifiedRow ⟨39, 40, 15, 6, 0, some 35⟩ := (O2 39 40 15 6 0 35)
private theorem b41_1 : CertifiedRow ⟨41, 42, 12, 1, 0, some 61⟩ := (PL ⟨41,42,12,1,0,some 61,128367,[],.affine⟩)
private theorem b41_2 : CertifiedRow ⟨41, 42, 13, 2, 0, some 61⟩ := (O2 41 42 13 2 0 61)
private theorem b41_3 : CertifiedRow ⟨41, 42, 14, 3, 0, some 58⟩ := (O2 41 42 14 3 0 58)
private theorem b41_4 : CertifiedRow ⟨41, 42, 15, 4, 0, some 56⟩ := (O2 41 42 15 4 0 56)
private theorem b41_5 : CertifiedRow ⟨41, 42, 16, 5, 0, some 52⟩ := (O2 41 42 16 5 0 52)
private theorem b41_6 : CertifiedRow ⟨41, 42, 17, 6, 0, some 35⟩ := (O2 41 42 17 6 0 35)
private theorem b43_1 : CertifiedRow ⟨43, 44, 14, 1, 0, some 61⟩ := (PL ⟨43,44,14,1,0,some 61,128367,[],.affine⟩)
private theorem b43_2 : CertifiedRow ⟨43, 44, 15, 2, 0, some 61⟩ := (O2 43 44 15 2 0 61)
private theorem b43_3 : CertifiedRow ⟨43, 44, 16, 3, 0, some 58⟩ := (O2 43 44 16 3 0 58)
private theorem b43_4 : CertifiedRow ⟨43, 44, 17, 4, 0, some 56⟩ := (O2 43 44 17 4 0 56)
private theorem b43_5 : CertifiedRow ⟨43, 44, 18, 5, 0, some 52⟩ := (O2 43 44 18 5 0 52)
private theorem b43_6 : CertifiedRow ⟨43, 44, 19, 6, 0, some 35⟩ := (O2 43 44 19 6 0 35)
private theorem b45_1 : CertifiedRow ⟨45, 46, 16, 1, 0, some 61⟩ := (PL ⟨45,46,16,1,0,some 61,128367,[],.affine⟩)
private theorem b45_2 : CertifiedRow ⟨45, 46, 17, 2, 0, some 61⟩ := (O2 45 46 17 2 0 61)
private theorem b45_3 : CertifiedRow ⟨45, 46, 18, 3, 0, some 58⟩ := (O2 45 46 18 3 0 58)
private theorem b45_4 : CertifiedRow ⟨45, 46, 19, 4, 0, some 56⟩ := (O2 45 46 19 4 0 56)
private theorem b45_5 : CertifiedRow ⟨45, 46, 20, 5, 0, some 52⟩ := (O2 45 46 20 5 0 52)
private theorem b45_6 : CertifiedRow ⟨45, 46, 21, 6, 0, some 35⟩ := (O2 45 46 21 6 0 35)
private theorem b47_1 : CertifiedRow ⟨47, 47, 17, 1, 0, some 61⟩ := (PL ⟨47,47,17,1,0,some 61,128367,[],.affine⟩)
private theorem b47_2 : CertifiedRow ⟨47, 47, 18, 2, 0, some 61⟩ := (O2 47 47 18 2 0 61)
private theorem b47_3 : CertifiedRow ⟨47, 47, 19, 3, 0, some 58⟩ := (O2 47 47 19 3 0 58)
private theorem b47_4 : CertifiedRow ⟨47, 47, 20, 4, 0, some 56⟩ := (O2 47 47 20 4 0 56)
private theorem b47_5 : CertifiedRow ⟨47, 47, 21, 5, 0, some 52⟩ := (O2 47 47 21 5 0 52)
private theorem b47_6 : CertifiedRow ⟨47, 47, 22, 6, 0, some 35⟩ := (O2 47 47 22 6 0 35)
private theorem b48_1 : CertifiedRow ⟨48, 49, 19, 1, 0, some 61⟩ := (PL ⟨48,49,19,1,0,some 61,128367,[],.affine⟩)
private theorem b48_2 : CertifiedRow ⟨48, 49, 20, 2, 0, some 61⟩ := (O2 48 49 20 2 0 61)
private theorem b48_3 : CertifiedRow ⟨48, 49, 21, 3, 0, some 58⟩ := (O2 48 49 21 3 0 58)
private theorem b48_4 : CertifiedRow ⟨48, 49, 22, 4, 0, some 56⟩ := (O2 48 49 22 4 0 56)
private theorem b48_5 : CertifiedRow ⟨48, 49, 13, 5, 0, some 52⟩ := (O2 48 49 13 5 0 52)
private theorem b48_6 : CertifiedRow ⟨48, 49, 10, 6, 0, some 35⟩ := (O2 48 49 10 6 0 35)
private theorem b50_1 : CertifiedRow ⟨50, 51, 21, 1, 0, some 61⟩ := (PL ⟨50,51,21,1,0,some 61,128367,[],.affine⟩)
private theorem b50_2 : CertifiedRow ⟨50, 51, 22, 2, 0, some 61⟩ := (O2 50 51 22 2 0 61)
private theorem b50_3 : CertifiedRow ⟨50, 51, 23, 3, 0, some 58⟩ := (O2 50 51 23 3 0 58)
private theorem b50_4 : CertifiedRow ⟨50, 51, 15, 4, 0, some 56⟩ := (O2 50 51 15 4 0 56)
private theorem b50_5 : CertifiedRow ⟨50, 51, 12, 5, 0, some 52⟩ := (O2 50 51 12 5 0 52)
private theorem b50_6 : CertifiedRow ⟨50, 51, 10, 6, 0, some 35⟩ := (O2 50 51 10 6 0 35)
private theorem b52_1 : CertifiedRow ⟨52, 52, 22, 1, 0, some 61⟩ := (PL ⟨52,52,22,1,0,some 61,128367,[],.affine⟩)
private theorem b52_2 : CertifiedRow ⟨52, 52, 23, 2, 0, some 61⟩ := (O2 52 52 23 2 0 61)
private theorem b52_3 : CertifiedRow ⟨52, 52, 19, 3, 0, some 58⟩ := (O2 52 52 19 3 0 58)
private theorem b52_4 : CertifiedRow ⟨52, 52, 14, 4, 0, some 56⟩ := (O2 52 52 14 4 0 56)
private theorem b52_5 : CertifiedRow ⟨52, 52, 11, 5, 0, some 52⟩ := (O2 52 52 11 5 0 52)
private theorem b52_6 : CertifiedRow ⟨52, 52, 9, 6, 0, some 35⟩ := (O2 52 52 9 6 0 35)
private theorem b53_1 : CertifiedRow ⟨53, 53, 23, 1, 0, some 61⟩ := (PL ⟨53,53,23,1,0,some 61,128367,[],.affine⟩)
private theorem b53_2 : CertifiedRow ⟨53, 53, 24, 2, 0, some 61⟩ := (O2 53 53 24 2 0 61)
private theorem b53_3 : CertifiedRow ⟨53, 53, 18, 3, 0, some 58⟩ := (O2 53 53 18 3 0 58)
private theorem b53_4 : CertifiedRow ⟨53, 53, 13, 4, 0, some 56⟩ := (O2 53 53 13 4 0 56)
private theorem b53_5 : CertifiedRow ⟨53, 53, 11, 5, 0, some 52⟩ := (O2 53 53 11 5 0 52)
private theorem b53_6 : CertifiedRow ⟨53, 53, 9, 6, 0, some 35⟩ := (O2 53 53 9 6 0 35)
private theorem b54_1 : CertifiedRow ⟨54, 54, 24, 1, 0, some 61⟩ := (PL ⟨54,54,24,1,0,some 61,128367,[],.affine⟩)
private theorem b54_2 : CertifiedRow ⟨54, 54, 25, 2, 0, some 61⟩ := (O2 54 54 25 2 0 61)
private theorem b54_3 : CertifiedRow ⟨54, 54, 17, 3, 0, some 58⟩ := (O2 54 54 17 3 0 58)
private theorem b54_4 : CertifiedRow ⟨54, 54, 13, 4, 0, some 56⟩ := (O2 54 54 13 4 0 56)
private theorem b54_5 : CertifiedRow ⟨54, 54, 10, 5, 0, some 52⟩ := (O2 54 54 10 5 0 52)
private theorem b54_6 : CertifiedRow ⟨54, 54, 9, 6, 0, some 35⟩ := (O2 54 54 9 6 0 35)
private theorem b55_1 : CertifiedRow ⟨55, 55, 25, 1, 0, some 61⟩ := (PL ⟨55,55,25,1,0,some 61,128367,[],.affine⟩)
private theorem b55_2 : CertifiedRow ⟨55, 55, 26, 2, 0, some 61⟩ := (O2 55 55 26 2 0 61)
private theorem b55_3 : CertifiedRow ⟨55, 55, 16, 3, 0, some 58⟩ := (O2 55 55 16 3 0 58)
private theorem b55_4 : CertifiedRow ⟨55, 55, 13, 4, 0, some 56⟩ := (O2 55 55 13 4 0 56)
private theorem b55_5 : CertifiedRow ⟨55, 55, 10, 5, 0, some 52⟩ := (O2 55 55 10 5 0 52)
private theorem b55_6 : CertifiedRow ⟨55, 55, 8, 6, 0, some 35⟩ := (O2 55 55 8 6 0 35)
private theorem b56_1 : CertifiedRow ⟨56, 56, 26, 1, 0, some 61⟩ := (PL ⟨56,56,26,1,0,some 61,128367,[],.affine⟩)
private theorem b56_2 : CertifiedRow ⟨56, 56, 23, 2, 0, some 61⟩ := (O2 56 56 23 2 0 61)
private theorem b56_3 : CertifiedRow ⟨56, 56, 16, 3, 0, some 58⟩ := (O2 56 56 16 3 0 58)
private theorem b56_4 : CertifiedRow ⟨56, 56, 12, 4, 0, some 56⟩ := (O2 56 56 12 4 0 56)
private theorem b56_5 : CertifiedRow ⟨56, 56, 10, 5, 0, some 52⟩ := (O2 56 56 10 5 0 52)
private theorem b56_6 : CertifiedRow ⟨56, 56, 8, 6, 0, some 35⟩ := (O2 56 56 8 6 0 35)
private theorem b57_1 : CertifiedRow ⟨57, 57, 27, 1, 0, some 61⟩ := (PL ⟨57,57,27,1,0,some 61,128367,[],.affine⟩)
private theorem b57_2 : CertifiedRow ⟨57, 57, 21, 2, 0, some 61⟩ := (O2 57 57 21 2 0 61)
private theorem b57_3 : CertifiedRow ⟨57, 57, 15, 3, 0, some 58⟩ := (O2 57 57 15 3 0 58)
private theorem b57_4 : CertifiedRow ⟨57, 57, 12, 4, 0, some 56⟩ := (O2 57 57 12 4 0 56)
private theorem b57_5 : CertifiedRow ⟨57, 57, 10, 5, 0, some 52⟩ := (O2 57 57 10 5 0 52)
private theorem b57_6 : CertifiedRow ⟨57, 57, 8, 6, 0, some 35⟩ := (O2 57 57 8 6 0 35)
private theorem b58_1 : CertifiedRow ⟨58, 58, 28, 1, 0, some 61⟩ := (PL ⟨58,58,28,1,0,some 61,128367,[],.affine⟩)
private theorem b58_2 : CertifiedRow ⟨58, 58, 20, 2, 0, some 61⟩ := (O2 58 58 20 2 0 61)
private theorem b58_3 : CertifiedRow ⟨58, 58, 15, 3, 0, some 58⟩ := (O2 58 58 15 3 0 58)
private theorem b58_4 : CertifiedRow ⟨58, 58, 12, 4, 0, some 56⟩ := (O2 58 58 12 4 0 56)
private theorem b58_5 : CertifiedRow ⟨58, 58, 10, 5, 0, some 52⟩ := (O2 58 58 10 5 0 52)
private theorem b58_6 : CertifiedRow ⟨58, 58, 8, 6, 0, some 35⟩ := (O2 58 58 8 6 0 35)
private theorem b59_1 : CertifiedRow ⟨59, 59, 29, 1, 0, some 61⟩ := (PL ⟨59,59,29,1,0,some 61,128367,[],.affine⟩)
private theorem b59_2 : CertifiedRow ⟨59, 59, 19, 2, 0, some 61⟩ := (O2 59 59 19 2 0 61)
private theorem b59_3 : CertifiedRow ⟨59, 59, 15, 3, 0, some 58⟩ := (O2 59 59 15 3 0 58)
private theorem b59_4 : CertifiedRow ⟨59, 59, 12, 4, 0, some 56⟩ := (O2 59 59 12 4 0 56)
private theorem b59_5 : CertifiedRow ⟨59, 59, 9, 5, 0, some 52⟩ := (O2 59 59 9 5 0 52)
private theorem b59_6 : CertifiedRow ⟨59, 59, 8, 6, 0, some 35⟩ := (O2 59 59 8 6 0 35)
private theorem b60_1 : CertifiedRow ⟨60, 60, 30, 1, 0, some 61⟩ := (PL ⟨60,60,30,1,0,some 61,128367,[],.affine⟩)
private theorem b60_2 : CertifiedRow ⟨60, 60, 19, 2, 0, some 61⟩ := (O2 60 60 19 2 0 61)
private theorem b60_3 : CertifiedRow ⟨60, 60, 14, 3, 0, some 58⟩ := (O2 60 60 14 3 0 58)
private theorem b60_4 : CertifiedRow ⟨60, 60, 11, 4, 0, some 56⟩ := (O2 60 60 11 4 0 56)
private theorem b60_5 : CertifiedRow ⟨60, 60, 9, 5, 0, some 52⟩ := (O2 60 60 9 5 0 52)
private theorem b60_6 : CertifiedRow ⟨60, 60, 8, 6, 0, some 35⟩ := (O2 60 60 8 6 0 35)
private theorem b61_1 : CertifiedRow ⟨61, 61, 28, 1, 0, some 61⟩ := (PL ⟨61,61,28,1,0,some 61,128367,[],.affine⟩)
private theorem b61_2 : CertifiedRow ⟨61, 61, 18, 2, 0, some 61⟩ := (O2 61 61 18 2 0 61)
private theorem b61_3 : CertifiedRow ⟨61, 61, 14, 3, 0, some 58⟩ := (O2 61 61 14 3 0 58)
private theorem b61_4 : CertifiedRow ⟨61, 61, 11, 4, 0, some 56⟩ := (O2 61 61 11 4 0 56)
private theorem b61_5 : CertifiedRow ⟨61, 61, 9, 5, 0, some 52⟩ := (O2 61 61 9 5 0 52)
private theorem b61_6 : CertifiedRow ⟨61, 61, 8, 6, 0, some 35⟩ := (O2 61 61 8 6 0 35)
private theorem b62_1 : T 62 62 26 1 0 := (join (PL ⟨62,62,26,1,0,some 95,128367,[],.affine⟩) (L0 (e0:=62) (e1:=62) (c:=26) (a:=1) (s0:=96) Leaves.lbank_62_1_25_96 Leaves.lbank_62_1_25_96_ok 472522 18478 Leaves.lf_62_1_25_96))
private theorem b62_2 : T 62 62 18 2 0 := (join (O2 62 62 18 2 0 80) (join (PL ⟨62,62,18,2,81,some 89,256735,[],.surface⟩) (L0 (e0:=62) (e1:=62) (c:=18) (a:=2) (s0:=90) Leaves.lbank_62_2_16_90 Leaves.lbank_62_2_16_90_ok 475358 15642 Leaves.lf_62_2_16_90)))
private theorem b62_3 : T 62 62 14 3 0 := (join (O2 62 62 14 3 0 75) (join (PL ⟨62,62,14,3,76,some 95,385103,[],.marked⟩) (L0 (e0:=62) (e1:=62) (c:=14) (a:=3) (s0:=96) Leaves.lbank_62_3_11_96 Leaves.lbank_62_3_11_96_ok 474553 16447 Leaves.lf_62_3_11_96)))
private theorem b62_4 : T 62 62 11 4 0 := (join (O2 62 62 11 4 0 64) (join (PL ⟨62,62,11,4,65,some 95,513471,[],.marked⟩) (L0 (e0:=62) (e1:=62) (c:=11) (a:=4) (s0:=96) Leaves.lbank_62_4_7_96 Leaves.lbank_62_4_7_96_ok 474726 16274 Leaves.lf_62_4_7_96)))
private theorem b62_5 : T 62 62 9 5 0 := (join (O2 62 62 9 5 0 56) (join (PL ⟨62,62,9,5,57,some 59,641839,[],.surface⟩) (join (PL ⟨62,62,9,5,60,some 95,641839,[],.marked⟩) (L0 (e0:=62) (e1:=62) (c:=9) (a:=5) (s0:=96) Leaves.lbank_62_5_4_96 Leaves.lbank_62_5_4_96_ok 474287 16713 Leaves.lf_62_5_4_96))))
private theorem b62_6 : T 62 62 7 6 0 := (join (O2 62 62 7 6 0 50) (join (PL ⟨62,62,7,6,51,some 101,770207,[],.marked⟩) (L0 (e0:=62) (e1:=62) (c:=7) (a:=6) (s0:=102) Leaves.lbank_62_6_1_102 Leaves.lbank_62_6_1_102_ok 471292 19708 Leaves.lf_62_6_1_102)))
private theorem b63_1 : T 63 63 25 1 0 := (join (PL ⟨63,63,25,1,0,some 89,128367,[],.affine⟩) (L0 (e0:=63) (e1:=63) (c:=25) (a:=1) (s0:=90) Leaves.lbank_63_1_24_90 Leaves.lbank_63_1_24_90_ok 474171 16829 Leaves.lf_63_1_24_90))
private theorem b63_2 : T 63 63 18 2 0 := (join (O2 63 63 18 2 0 80) (join (PL ⟨63,63,18,2,81,some 89,256735,[],.surface⟩) (L0 (e0:=63) (e1:=63) (c:=18) (a:=2) (s0:=90) Leaves.lbank_63_2_16_90 Leaves.lbank_63_2_16_90_ok 475345 15655 Leaves.lf_63_2_16_90)))
private theorem b63_3 : T 63 63 14 3 0 := (join (O2 63 63 14 3 0 75) (join (PL ⟨63,63,14,3,76,some 89,385103,[],.marked⟩) (L0 (e0:=63) (e1:=63) (c:=14) (a:=3) (s0:=90) Leaves.lbank_63_3_11_90 Leaves.lbank_63_3_11_90_ok 475737 15263 Leaves.lf_63_3_11_90)))
private theorem b63_4 : T 63 63 11 4 0 := (join (O2 63 63 11 4 0 64) (join (PL ⟨63,63,11,4,65,some 95,513471,[],.marked⟩) (L0 (e0:=63) (e1:=63) (c:=11) (a:=4) (s0:=96) Leaves.lbank_63_4_7_96 Leaves.lbank_63_4_7_96_ok 474866 16134 Leaves.lf_63_4_7_96)))
private theorem b63_5 : T 63 63 9 5 0 := (join (O2 63 63 9 5 0 56) (join (PL ⟨63,63,9,5,57,some 59,641839,[],.surface⟩) (join (PL ⟨63,63,9,5,60,some 95,641839,[],.marked⟩) (L0 (e0:=63) (e1:=63) (c:=9) (a:=5) (s0:=96) Leaves.lbank_63_5_4_96 Leaves.lbank_63_5_4_96_ok 474358 16642 Leaves.lf_63_5_4_96))))
private theorem b63_6 : T 63 63 7 6 0 := (join (O2 63 63 7 6 0 50) (join (PL ⟨63,63,7,6,51,some 95,770207,[],.marked⟩) (L0 (e0:=63) (e1:=63) (c:=7) (a:=6) (s0:=96) Leaves.lbank_63_6_1_96 Leaves.lbank_63_6_1_96_ok 471248 19752 Leaves.lf_63_6_1_96)))
private theorem b64_1 : T 64 69 24 1 0 := (join (PL ⟨64,69,24,1,0,some 89,128367,[],.affine⟩) (L0 (e0:=64) (e1:=69) (c:=24) (a:=1) (s0:=90) Leaves.lbank_64_1_23_90 Leaves.lbank_64_1_23_90_ok 474599 16401 Leaves.lf_64_1_23_90))
private theorem b64_2 : T 64 69 17 2 0 := (join (O2 64 69 17 2 0 80) (join (PL ⟨64,69,17,2,81,some 89,256735,[],.surface⟩) (L0 (e0:=64) (e1:=69) (c:=17) (a:=2) (s0:=90) Leaves.lbank_64_2_15_90 Leaves.lbank_64_2_15_90_ok 475639 15361 Leaves.lf_64_2_15_90)))
private theorem b64_3 : T 64 69 13 3 0 := (join (O2 64 69 13 3 0 75) (join (PL ⟨64,69,13,3,76,some 89,385103,[],.surface⟩) (L0 (e0:=64) (e1:=69) (c:=13) (a:=3) (s0:=90) Leaves.lbank_64_3_10_90 Leaves.lbank_64_3_10_90_ok 475956 15044 Leaves.lf_64_3_10_90)))
private theorem b64_4 : T 64 69 11 4 0 := (join (O2 64 69 11 4 0 64) (join (PL ⟨64,69,11,4,65,some 75,513471,[],.surface⟩) (join (PL ⟨64,69,11,4,76,some 89,513471,[],.surface⟩) (L0 (e0:=64) (e1:=69) (c:=11) (a:=4) (s0:=90) Leaves.lbank_64_4_7_90 Leaves.lbank_64_4_7_90_ok 476002 14998 Leaves.lf_64_4_7_90))))
private theorem b64_5 : T 64 69 9 5 0 := (join (O2 64 69 9 5 0 56) (join (PL ⟨64,69,9,5,57,some 58,641839,[],.surface⟩) (join (PL ⟨64,69,9,5,59,some 61,641839,[],.surface⟩) (join (PL ⟨64,69,9,5,62,some 67,641839,[],.surface⟩) (join (PL ⟨64,69,9,5,68,some 72,641839,[],.surface⟩) (join (PL ⟨64,69,9,5,73,some 79,641839,[],.surface⟩) (join (PL ⟨64,69,9,5,80,some 89,641839,[],.surface⟩) (join (PL ⟨64,69,9,5,90,some 95,641839,[],.surface⟩) (L0 (e0:=64) (e1:=69) (c:=9) (a:=5) (s0:=96) Leaves.lbank_64_5_4_96 Leaves.lbank_64_5_4_96_ok 474389 16611 Leaves.lf_64_5_4_96)))))))))
private theorem b64_6 : T 64 69 7 6 0 := (join (O2 64 69 7 6 0 50) (join (PL ⟨64,69,7,6,51,some 55,770207,[],.surface⟩) (join (PL ⟨64,69,7,6,56,some 59,770207,[],.surface⟩) (join (PL ⟨64,69,7,6,60,some 64,770207,[],.surface⟩) (join (PL ⟨64,69,7,6,65,some 70,770207,[],.surface⟩) (join (PL ⟨64,69,7,6,71,some 73,770207,[],.surface⟩) (join (PL ⟨64,69,7,6,74,some 81,770207,[],.surface⟩) (join (PL ⟨64,69,7,6,82,some 85,770207,[],.surface⟩) (join (PL ⟨64,69,7,6,86,some 95,770207,[],.surface⟩) (L0 (e0:=64) (e1:=69) (c:=7) (a:=6) (s0:=96) Leaves.lbank_64_6_1_96 Leaves.lbank_64_6_1_96_ok 471302 19698 Leaves.lf_64_6_1_96))))))))))
private theorem b70_1 : T 70 74 21 1 0 := (join (PL ⟨70,74,21,1,0,some 77,128367,[],.affine⟩) (L0 (e0:=70) (e1:=74) (c:=21) (a:=1) (s0:=78) Leaves.lbank_70_1_20_78 Leaves.lbank_70_1_20_78_ok 478185 12815 Leaves.lf_70_1_20_78))
private theorem b70_2 : T 70 74 16 2 0 := (join (O2 70 74 16 2 0 80) (join (PL ⟨70,74,16,2,81,some 83,256735,[],.surface⟩) (L0 (e0:=70) (e1:=74) (c:=16) (a:=2) (s0:=84) Leaves.lbank_70_2_14_84 Leaves.lbank_70_2_14_84_ok 477553 13447 Leaves.lf_70_2_14_84)))
private theorem b70_3 : T 70 74 13 3 0 := (join (O2 70 74 13 3 0 75) (join (PL ⟨70,74,13,3,76,some 83,385103,[],.surface⟩) (L0 (e0:=70) (e1:=74) (c:=13) (a:=3) (s0:=84) Leaves.lbank_70_3_10_84 Leaves.lbank_70_3_10_84_ok 477616 13384 Leaves.lf_70_3_10_84)))
private theorem b70_4 : T 70 74 10 4 0 := (join (O2 70 74 10 4 0 64) (join (PL ⟨70,74,10,4,65,some 73,513471,[],.surface⟩) (join (PL ⟨70,74,10,4,74,some 83,513471,[],.surface⟩) (L0 (e0:=70) (e1:=74) (c:=10) (a:=4) (s0:=84) Leaves.lbank_70_4_6_84 Leaves.lbank_70_4_6_84_ok 477007 13993 Leaves.lf_70_4_6_84))))
private theorem b70_5 : T 70 74 8 5 0 := (join (O2 70 74 8 5 0 56) (join (PL ⟨70,74,8,5,57,some 58,641839,[],.surface⟩) (join (PL ⟨70,74,8,5,59,some 60,641839,[],.surface⟩) (join (PL ⟨70,74,8,5,61,some 62,641839,[],.surface⟩) (join (PL ⟨70,74,8,5,63,some 66,641839,[],.surface⟩) (join (PL ⟨70,74,8,5,67,some 71,641839,[],.surface⟩) (join (PL ⟨70,74,8,5,72,some 77,641839,[],.surface⟩) (join (PL ⟨70,74,8,5,78,some 83,641839,[],.surface⟩) (L0 (e0:=70) (e1:=74) (c:=8) (a:=5) (s0:=84) Leaves.lbank_70_5_3_84 Leaves.lbank_70_5_3_84_ok 475208 15792 Leaves.lf_70_5_3_84)))))))))
private theorem b70_6 : T 70 74 7 6 0 := (join (O2 70 74 7 6 0 50) (join (PL ⟨70,74,7,6,51,some 54,770207,[],.surface⟩) (join (PL ⟨70,74,7,6,55,some 62,770207,[],.surface⟩) (join (PL ⟨70,74,7,6,63,some 68,770207,[],.surface⟩) (join (PL ⟨70,74,7,6,69,some 77,770207,[],.surface⟩) (join (PL ⟨70,74,7,6,78,some 83,770207,[],.surface⟩) (L0 (e0:=70) (e1:=74) (c:=7) (a:=6) (s0:=84) Leaves.lbank_70_6_1_84 Leaves.lbank_70_6_1_84_ok 472392 18608 Leaves.lf_70_6_1_84)))))))
private theorem b75_1 : T 75 79 20 1 0 := (join (PL ⟨75,79,20,1,0,some 77,128367,[],.affine⟩) (L0 (e0:=75) (e1:=79) (c:=20) (a:=1) (s0:=78) Leaves.lbank_75_1_19_78 Leaves.lbank_75_1_19_78_ok 478881 12119 Leaves.lf_75_1_19_78))
private theorem b75_2 : T 75 79 15 2 0 := (join (O2 75 79 15 2 0 77) (L0 (e0:=75) (e1:=79) (c:=15) (a:=2) (s0:=78) Leaves.lbank_75_2_13_78 Leaves.lbank_75_2_13_78_ok 479075 11925 Leaves.lf_75_2_13_78))
private theorem b75_3 : T 75 79 12 3 0 := (join (O2 75 79 12 3 0 76) (join (PL ⟨75,79,12,3,77,some 77,385103,[],.surface⟩) (L0 (e0:=75) (e1:=79) (c:=12) (a:=3) (s0:=78) Leaves.lbank_75_3_9_78 Leaves.lbank_75_3_9_78_ok 478537 12463 Leaves.lf_75_3_9_78)))
private theorem b75_4 : T 75 79 10 4 0 := (join (O2 75 79 10 4 0 64) (join (PL ⟨75,79,10,4,65,some 83,513471,[],.surface⟩) (L0 (e0:=75) (e1:=79) (c:=10) (a:=4) (s0:=84) Leaves.lbank_75_4_6_84 Leaves.lbank_75_4_6_84_ok 477085 13915 Leaves.lf_75_4_6_84)))
private theorem b75_5 : T 75 79 8 5 0 := (join (O2 75 79 8 5 0 56) (join (PL ⟨75,79,8,5,57,some 62,641839,[],.surface⟩) (join (PL ⟨75,79,8,5,63,some 65,641839,[],.surface⟩) (join (PL ⟨75,79,8,5,66,some 79,641839,[],.surface⟩) (join (PL ⟨75,79,8,5,80,some 83,641839,[],.surface⟩) (L0 (e0:=75) (e1:=79) (c:=8) (a:=5) (s0:=84) Leaves.lbank_75_5_3_84 Leaves.lbank_75_5_3_84_ok 475467 15533 Leaves.lf_75_5_3_84))))))
private theorem b75_6 : T 75 79 6 6 0 := (join (O2 75 79 6 6 0 50) (join (PL ⟨75,79,6,6,51,some 54,770207,[],.surface⟩) (join (PL ⟨75,79,6,6,55,some 61,770207,[],.surface⟩) (join (PL ⟨75,79,6,6,62,some 66,770207,[],.surface⟩) (join (PL ⟨75,79,6,6,67,some 76,770207,[],.surface⟩) (join (PL ⟨75,79,6,6,77,some 77,770207,[],.surface⟩) (L0 (e0:=75) (e1:=79) (c:=6) (a:=6) (s0:=78) Leaves.lbank_75_6_0_78 Leaves.lbank_75_6_0_78_ok 471948 19052 Leaves.lf_75_6_0_78)))))))
private theorem b80_1 : T 80 900 19 1 0 := (join (PL ⟨80,900,19,1,0,some 71,128367,[],.affine⟩) (L0 (e0:=80) (e1:=900) (c:=19) (a:=1) (s0:=72) Leaves.lbank_80_1_18_72 Leaves.lbank_80_1_18_72_ok 480373 10627 Leaves.lf_80_1_18_72))
private theorem b80_2 : T 80 900 15 2 0 := (join (O2 80 900 15 2 0 77) (L0 (e0:=80) (e1:=900) (c:=15) (a:=2) (s0:=78) Leaves.lbank_80_2_13_78 Leaves.lbank_80_2_13_78_ok 479457 11543 Leaves.lf_80_2_13_78))
private theorem b80_3 : T 80 900 12 3 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=90) (join (O2 80 89 12 3 0 76) (join (PL ⟨80,89,12,3,77,some 77,385103,[],.surface⟩) (L0 (e0:=80) (e1:=89) (c:=12) (a:=3) (s0:=78) Leaves.lbank_80_3_9_78 Leaves.lbank_80_3_9_78_ok 478631 12369 Leaves.lf_80_3_9_78))) (join (O2 90 900 12 3 0 71) (L0 (e0:=90) (e1:=900) (c:=12) (a:=3) (s0:=72) Leaves.lbank_90_3_9_72 Leaves.lbank_90_3_9_72_ok 479044 11956 Leaves.lf_90_3_9_72)))
private theorem b80_4 : T 80 900 9 4 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=90) (join (O2 80 89 9 4 0 64) (join (PL ⟨80,89,9,4,65,some 77,513471,[],.surface⟩) (L0 (e0:=80) (e1:=89) (c:=9) (a:=4) (s0:=78) Leaves.lbank_80_4_5_78 Leaves.lbank_80_4_5_78_ok 477511 13489 Leaves.lf_80_4_5_78))) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=105) (join (O2 90 104 9 4 0 64) (join (PL ⟨90,104,9,4,65,some 71,513471,[],.surface⟩) (L0 (e0:=90) (e1:=104) (c:=9) (a:=4) (s0:=72) Leaves.lbank_90_4_5_72 Leaves.lbank_90_4_5_72_ok 478046 12954 Leaves.lf_90_4_5_72))) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=125) (join (O2 105 124 9 4 0 64) (join (PL ⟨105,124,9,4,65,some 65,513471,[],.surface⟩) (L0 (e0:=105) (e1:=124) (c:=9) (a:=4) (s0:=66) Leaves.lbank_105_4_5_66 Leaves.lbank_105_4_5_66_ok 478550 12450 Leaves.lf_105_4_5_66))) (join (O2 125 900 9 4 0 59) (L0 (e0:=125) (e1:=900) (c:=9) (a:=4) (s0:=60) Leaves.lbank_125_4_5_60 Leaves.lbank_125_4_5_60_ok 479107 11893 Leaves.lf_125_4_5_60)))))
private theorem b80_5 : T 80 900 8 5 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=90) (join (O2 80 89 8 5 0 56) (join (PL ⟨80,89,8,5,57,some 60,641839,[],.surface⟩) (join (PL ⟨80,89,8,5,61,some 68,641839,[],.surface⟩) (join (PL ⟨80,89,8,5,69,some 76,641839,[],.surface⟩) (join (PL ⟨80,89,8,5,77,some 77,641839,[],.excluded⟩) (L0 (e0:=80) (e1:=89) (c:=8) (a:=5) (s0:=78) Leaves.lbank_80_5_3_78 Leaves.lbank_80_5_3_78_ok 475868 15132 Leaves.lf_80_5_3_78)))))) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=100) (join (O2 90 99 8 5 0 56) (join (PL ⟨90,99,8,5,57,some 62,641839,[],.surface⟩) (join (PL ⟨90,99,8,5,63,some 65,641839,[],.surface⟩) (join (PL ⟨90,99,8,5,66,some 71,641839,[],.surface⟩) (L0 (e0:=90) (e1:=99) (c:=8) (a:=5) (s0:=72) Leaves.lbank_90_5_3_72 Leaves.lbank_90_5_3_72_ok 476463 14537 Leaves.lf_90_5_3_72))))) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=120) (join (O2 100 119 8 5 0 56) (join (PL ⟨100,119,8,5,57,some 65,641839,[],.surface⟩) (L0 (e0:=100) (e1:=119) (c:=8) (a:=5) (s0:=66) Leaves.lbank_100_5_3_66 Leaves.lbank_100_5_3_66_ok 476813 14187 Leaves.lf_100_5_3_66))) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=154) (join (O2 120 153 8 5 0 56) (join (PL ⟨120,153,8,5,57,some 59,641839,[],.surface⟩) (L0 (e0:=120) (e1:=153) (c:=8) (a:=5) (s0:=60) Leaves.lbank_120_5_3_60 Leaves.lbank_120_5_3_60_ok 477332 13668 Leaves.lf_120_5_3_60))) (join (O2 154 900 8 5 0 53) (L0 (e0:=154) (e1:=900) (c:=8) (a:=5) (s0:=54) Leaves.lbank_154_5_3_54 Leaves.lbank_154_5_3_54_ok 477684 13316 Leaves.lf_154_5_3_54))))))
private theorem b80_6 : T 80 900 6 6 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=90) (join (O2 80 89 6 6 0 50) (join (PL ⟨80,89,6,6,51,some 59,770207,[],.surface⟩) (join (PL ⟨80,89,6,6,60,some 70,770207,[],.surface⟩) (join (PL ⟨80,89,6,6,71,some 71,770207,[],.surface⟩) (L0 (e0:=80) (e1:=89) (c:=6) (a:=6) (s0:=72) Leaves.lbank_80_6_0_72 Leaves.lbank_80_6_0_72_ok 471922 19078 Leaves.lf_80_6_0_72))))) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=100) (join (O2 90 99 6 6 0 50) (join (PL ⟨90,99,6,6,51,some 57,770207,[],.surface⟩) (join (PL ⟨90,99,6,6,58,some 59,770207,[],.surface⟩) (L0 (e0:=90) (e1:=99) (c:=6) (a:=6) (s0:=60) Leaves.lbank_90_6_0_60 Leaves.lbank_90_6_0_60_ok 439510 51490 Leaves.lf_90_6_0_60)))) (join (O2 100 900 6 6 0 47) (L0 (e0:=100) (e1:=900) (c:=6) (a:=6) (s0:=48) Leaves.lbank_100_6_0_48 Leaves.lbank_100_6_0_48_ok 432304 58696 Leaves.lf_100_6_0_48))))
theorem catalogue : Catalogue book_6 mWidY_6 mDeg_6 where
  p31_1 := b31_1
  p31_2 := b31_2
  p31_3 := b31_3
  p31_4 := b31_4
  p31_5 := b31_5
  p31_6 := b31_6
  p33_1 := b33_1
  p33_2 := b33_2
  p33_3 := b33_3
  p33_4 := b33_4
  p33_5 := b33_5
  p33_6 := b33_6
  p36_1 := b36_1
  p36_2 := b36_2
  p36_3 := b36_3
  p36_4 := b36_4
  p36_5 := b36_5
  p36_6 := b36_6
  p39_1 := b39_1
  p39_2 := b39_2
  p39_3 := b39_3
  p39_4 := b39_4
  p39_5 := b39_5
  p39_6 := b39_6
  p41_1 := b41_1
  p41_2 := b41_2
  p41_3 := b41_3
  p41_4 := b41_4
  p41_5 := b41_5
  p41_6 := b41_6
  p43_1 := b43_1
  p43_2 := b43_2
  p43_3 := b43_3
  p43_4 := b43_4
  p43_5 := b43_5
  p43_6 := b43_6
  p45_1 := b45_1
  p45_2 := b45_2
  p45_3 := b45_3
  p45_4 := b45_4
  p45_5 := b45_5
  p45_6 := b45_6
  p47_1 := b47_1
  p47_2 := b47_2
  p47_3 := b47_3
  p47_4 := b47_4
  p47_5 := b47_5
  p47_6 := b47_6
  p48_1 := b48_1
  p48_2 := b48_2
  p48_3 := b48_3
  p48_4 := b48_4
  p48_5 := b48_5
  p48_6 := b48_6
  p50_1 := b50_1
  p50_2 := b50_2
  p50_3 := b50_3
  p50_4 := b50_4
  p50_5 := b50_5
  p50_6 := b50_6
  p52_1 := b52_1
  p52_2 := b52_2
  p52_3 := b52_3
  p52_4 := b52_4
  p52_5 := b52_5
  p52_6 := b52_6
  p53_1 := b53_1
  p53_2 := b53_2
  p53_3 := b53_3
  p53_4 := b53_4
  p53_5 := b53_5
  p53_6 := b53_6
  p54_1 := b54_1
  p54_2 := b54_2
  p54_3 := b54_3
  p54_4 := b54_4
  p54_5 := b54_5
  p54_6 := b54_6
  p55_1 := b55_1
  p55_2 := b55_2
  p55_3 := b55_3
  p55_4 := b55_4
  p55_5 := b55_5
  p55_6 := b55_6
  p56_1 := b56_1
  p56_2 := b56_2
  p56_3 := b56_3
  p56_4 := b56_4
  p56_5 := b56_5
  p56_6 := b56_6
  p57_1 := b57_1
  p57_2 := b57_2
  p57_3 := b57_3
  p57_4 := b57_4
  p57_5 := b57_5
  p57_6 := b57_6
  p58_1 := b58_1
  p58_2 := b58_2
  p58_3 := b58_3
  p58_4 := b58_4
  p58_5 := b58_5
  p58_6 := b58_6
  p59_1 := b59_1
  p59_2 := b59_2
  p59_3 := b59_3
  p59_4 := b59_4
  p59_5 := b59_5
  p59_6 := b59_6
  p60_1 := b60_1
  p60_2 := b60_2
  p60_3 := b60_3
  p60_4 := b60_4
  p60_5 := b60_5
  p60_6 := b60_6
  p61_1 := b61_1
  p61_2 := b61_2
  p61_3 := b61_3
  p61_4 := b61_4
  p61_5 := b61_5
  p61_6 := b61_6
  p62_1 := b62_1
  p62_2 := b62_2
  p62_3 := b62_3
  p62_4 := b62_4
  p62_5 := b62_5
  p62_6 := b62_6
  p63_1 := b63_1
  p63_2 := b63_2
  p63_3 := b63_3
  p63_4 := b63_4
  p63_5 := b63_5
  p63_6 := b63_6
  p64_1 := b64_1
  p64_2 := b64_2
  p64_3 := b64_3
  p64_4 := b64_4
  p64_5 := b64_5
  p64_6 := b64_6
  p70_1 := b70_1
  p70_2 := b70_2
  p70_3 := b70_3
  p70_4 := b70_4
  p70_5 := b70_5
  p70_6 := b70_6
  p75_1 := b75_1
  p75_2 := b75_2
  p75_3 := b75_3
  p75_4 := b75_4
  p75_5 := b75_5
  p75_6 := b75_6
  p80_1 := b80_1
  p80_2 := b80_2
  p80_3 := b80_3
  p80_4 := b80_4
  p80_5 := b80_5
  p80_6 := b80_6
end Book_6
end
end Koala6978.Mid80.Books
set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Koala6978.Mid80.Books
noncomputable section

open Finset Polynomial
open K1 (K I p)
open K1_14 (L Shape)
open K1_14_1 (PoleData CRTLift poleProduct MarkResidues)
open _root_.Lower6960 _root_.Research6969 Research6966
open Far6969RescueGeometry (Model Family)
open JointLedger (Book)
open Koala6978.Band78.PacketS2 (Packet)
open Koala6978.Band78.OrdinaryBoundsS2 (Source)
open Koala6978.Band78.OrdinaryCellS2 (Row)
open Koala6978.Band78.OrdinaryRouteS2 (Context Done Tail plain power_rect_bank join)
open Koala6978.Band78.OrdinaryCompleteS2 (pricesS2 count_small_s2)

open Koala6978.Mid80.OrdSources
open Koala6978.Mid80
open scoped Classical

def book_48 : Book := ⟨161312690755206750, 9061, 5000000000000, 1490000000000⟩
abbrev mWidY_48 : ℕ := 7179
abbrev mDeg_48 : ℕ := 900

namespace Book_48
local notation "CertifiedRow" => Done env 2401 2703 target book_48 mWidY_48 mDeg_48
private abbrev T := Tail env 2401 2703 target book_48 mWidY_48 mDeg_48
private theorem PL (b : Row env 2401 2703)
    (ok : b.check target book_48 mWidY_48 mDeg_48 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2703 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    CertifiedRow (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2703 2401 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2703 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2401) ≤ bk.shape.m * 179497 := by decide) (h7 : bk.shape.J < 131071 - 2703 := by decide)
    (h8 : bk.shape.m * 179497 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179497 := by decide) :
    CertifiedRow r :=
  power_rect_bank (env := env) (first := 2401) (last := 2703) (target := target) (m := book_48) (mWidY := mWidY_48) (g := mDeg_48) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 80 := by decide)
    (h5 : order2Check book_48 mWidY_48 mDeg_48 e0 c a s1 = true := by decide +kernel) :
    CertifiedRow ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_48) (mWidY := mWidY_48) (g := mDeg_48) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128368 - 1) loS shS)) 2703 2401 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128368 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2703 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2401) ≤ bk.shape.m * 179497 := by decide) (h7 : bk.shape.J < 131071 - 2703 := by decide)
    (h8 : bk.shape.m * 179497 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179497 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128368 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b31_1 : CertifiedRow ⟨31, 32, 2, 1, 0, some 61⟩ := (PL ⟨31,32,2,1,0,some 61,128367,[],.affine⟩)
private theorem b31_2 : CertifiedRow ⟨31, 32, 3, 2, 0, some 61⟩ := (O2 31 32 3 2 0 61)
private theorem b31_3 : CertifiedRow ⟨31, 32, 4, 3, 0, some 58⟩ := (O2 31 32 4 3 0 58)
private theorem b31_4 : CertifiedRow ⟨31, 32, 5, 4, 0, some 56⟩ := (O2 31 32 5 4 0 56)
private theorem b31_5 : CertifiedRow ⟨31, 32, 6, 5, 0, some 52⟩ := (O2 31 32 6 5 0 52)
private theorem b31_6 : CertifiedRow ⟨31, 32, 7, 6, 0, some 35⟩ := (O2 31 32 7 6 0 35)
private theorem b33_1 : CertifiedRow ⟨33, 35, 5, 1, 0, some 61⟩ := (PL ⟨33,35,5,1,0,some 61,128367,[],.affine⟩)
private theorem b33_2 : CertifiedRow ⟨33, 35, 6, 2, 0, some 61⟩ := (O2 33 35 6 2 0 61)
private theorem b33_3 : CertifiedRow ⟨33, 35, 7, 3, 0, some 58⟩ := (O2 33 35 7 3 0 58)
private theorem b33_4 : CertifiedRow ⟨33, 35, 8, 4, 0, some 56⟩ := (O2 33 35 8 4 0 56)
private theorem b33_5 : CertifiedRow ⟨33, 35, 9, 5, 0, some 52⟩ := (O2 33 35 9 5 0 52)
private theorem b33_6 : CertifiedRow ⟨33, 35, 10, 6, 0, some 35⟩ := (O2 33 35 10 6 0 35)
private theorem b36_1 : CertifiedRow ⟨36, 38, 8, 1, 0, some 61⟩ := (PL ⟨36,38,8,1,0,some 61,128367,[],.affine⟩)
private theorem b36_2 : CertifiedRow ⟨36, 38, 9, 2, 0, some 61⟩ := (O2 36 38 9 2 0 61)
private theorem b36_3 : CertifiedRow ⟨36, 38, 10, 3, 0, some 58⟩ := (O2 36 38 10 3 0 58)
private theorem b36_4 : CertifiedRow ⟨36, 38, 11, 4, 0, some 56⟩ := (O2 36 38 11 4 0 56)
private theorem b36_5 : CertifiedRow ⟨36, 38, 12, 5, 0, some 52⟩ := (O2 36 38 12 5 0 52)
private theorem b36_6 : CertifiedRow ⟨36, 38, 13, 6, 0, some 35⟩ := (O2 36 38 13 6 0 35)
private theorem b39_1 : CertifiedRow ⟨39, 40, 10, 1, 0, some 61⟩ := (PL ⟨39,40,10,1,0,some 61,128367,[],.affine⟩)
private theorem b39_2 : CertifiedRow ⟨39, 40, 11, 2, 0, some 61⟩ := (O2 39 40 11 2 0 61)
private theorem b39_3 : CertifiedRow ⟨39, 40, 12, 3, 0, some 58⟩ := (O2 39 40 12 3 0 58)
private theorem b39_4 : CertifiedRow ⟨39, 40, 13, 4, 0, some 56⟩ := (O2 39 40 13 4 0 56)
private theorem b39_5 : CertifiedRow ⟨39, 40, 14, 5, 0, some 52⟩ := (O2 39 40 14 5 0 52)
private theorem b39_6 : CertifiedRow ⟨39, 40, 15, 6, 0, some 35⟩ := (O2 39 40 15 6 0 35)
private theorem b41_1 : CertifiedRow ⟨41, 42, 12, 1, 0, some 61⟩ := (PL ⟨41,42,12,1,0,some 61,128367,[],.affine⟩)
private theorem b41_2 : CertifiedRow ⟨41, 42, 13, 2, 0, some 61⟩ := (O2 41 42 13 2 0 61)
private theorem b41_3 : CertifiedRow ⟨41, 42, 14, 3, 0, some 58⟩ := (O2 41 42 14 3 0 58)
private theorem b41_4 : CertifiedRow ⟨41, 42, 15, 4, 0, some 56⟩ := (O2 41 42 15 4 0 56)
private theorem b41_5 : CertifiedRow ⟨41, 42, 16, 5, 0, some 52⟩ := (O2 41 42 16 5 0 52)
private theorem b41_6 : CertifiedRow ⟨41, 42, 17, 6, 0, some 35⟩ := (O2 41 42 17 6 0 35)
private theorem b43_1 : CertifiedRow ⟨43, 44, 14, 1, 0, some 61⟩ := (PL ⟨43,44,14,1,0,some 61,128367,[],.affine⟩)
private theorem b43_2 : CertifiedRow ⟨43, 44, 15, 2, 0, some 61⟩ := (O2 43 44 15 2 0 61)
private theorem b43_3 : CertifiedRow ⟨43, 44, 16, 3, 0, some 58⟩ := (O2 43 44 16 3 0 58)
private theorem b43_4 : CertifiedRow ⟨43, 44, 17, 4, 0, some 56⟩ := (O2 43 44 17 4 0 56)
private theorem b43_5 : CertifiedRow ⟨43, 44, 18, 5, 0, some 52⟩ := (O2 43 44 18 5 0 52)
private theorem b43_6 : CertifiedRow ⟨43, 44, 19, 6, 0, some 35⟩ := (O2 43 44 19 6 0 35)
private theorem b45_1 : CertifiedRow ⟨45, 46, 16, 1, 0, some 61⟩ := (PL ⟨45,46,16,1,0,some 61,128367,[],.affine⟩)
private theorem b45_2 : CertifiedRow ⟨45, 46, 17, 2, 0, some 61⟩ := (O2 45 46 17 2 0 61)
private theorem b45_3 : CertifiedRow ⟨45, 46, 18, 3, 0, some 58⟩ := (O2 45 46 18 3 0 58)
private theorem b45_4 : CertifiedRow ⟨45, 46, 19, 4, 0, some 56⟩ := (O2 45 46 19 4 0 56)
private theorem b45_5 : CertifiedRow ⟨45, 46, 20, 5, 0, some 52⟩ := (O2 45 46 20 5 0 52)
private theorem b45_6 : CertifiedRow ⟨45, 46, 21, 6, 0, some 35⟩ := (O2 45 46 21 6 0 35)
private theorem b47_1 : CertifiedRow ⟨47, 47, 17, 1, 0, some 61⟩ := (PL ⟨47,47,17,1,0,some 61,128367,[],.affine⟩)
private theorem b47_2 : CertifiedRow ⟨47, 47, 18, 2, 0, some 61⟩ := (O2 47 47 18 2 0 61)
private theorem b47_3 : CertifiedRow ⟨47, 47, 19, 3, 0, some 58⟩ := (O2 47 47 19 3 0 58)
private theorem b47_4 : CertifiedRow ⟨47, 47, 20, 4, 0, some 56⟩ := (O2 47 47 20 4 0 56)
private theorem b47_5 : CertifiedRow ⟨47, 47, 21, 5, 0, some 52⟩ := (O2 47 47 21 5 0 52)
private theorem b47_6 : CertifiedRow ⟨47, 47, 22, 6, 0, some 35⟩ := (O2 47 47 22 6 0 35)
private theorem b48_1 : CertifiedRow ⟨48, 49, 19, 1, 0, some 61⟩ := (PL ⟨48,49,19,1,0,some 61,128367,[],.affine⟩)
private theorem b48_2 : CertifiedRow ⟨48, 49, 20, 2, 0, some 61⟩ := (O2 48 49 20 2 0 61)
private theorem b48_3 : CertifiedRow ⟨48, 49, 21, 3, 0, some 58⟩ := (O2 48 49 21 3 0 58)
private theorem b48_4 : CertifiedRow ⟨48, 49, 22, 4, 0, some 56⟩ := (O2 48 49 22 4 0 56)
private theorem b48_5 : CertifiedRow ⟨48, 49, 13, 5, 0, some 52⟩ := (O2 48 49 13 5 0 52)
private theorem b48_6 : CertifiedRow ⟨48, 49, 10, 6, 0, some 35⟩ := (O2 48 49 10 6 0 35)
private theorem b50_1 : CertifiedRow ⟨50, 51, 21, 1, 0, some 61⟩ := (PL ⟨50,51,21,1,0,some 61,128367,[],.affine⟩)
private theorem b50_2 : CertifiedRow ⟨50, 51, 22, 2, 0, some 61⟩ := (O2 50 51 22 2 0 61)
private theorem b50_3 : CertifiedRow ⟨50, 51, 23, 3, 0, some 58⟩ := (O2 50 51 23 3 0 58)
private theorem b50_4 : CertifiedRow ⟨50, 51, 15, 4, 0, some 56⟩ := (O2 50 51 15 4 0 56)
private theorem b50_5 : CertifiedRow ⟨50, 51, 12, 5, 0, some 52⟩ := (O2 50 51 12 5 0 52)
private theorem b50_6 : CertifiedRow ⟨50, 51, 10, 6, 0, some 35⟩ := (O2 50 51 10 6 0 35)
private theorem b52_1 : CertifiedRow ⟨52, 52, 22, 1, 0, some 61⟩ := (PL ⟨52,52,22,1,0,some 61,128367,[],.affine⟩)
private theorem b52_2 : CertifiedRow ⟨52, 52, 23, 2, 0, some 61⟩ := (O2 52 52 23 2 0 61)
private theorem b52_3 : CertifiedRow ⟨52, 52, 19, 3, 0, some 58⟩ := (O2 52 52 19 3 0 58)
private theorem b52_4 : CertifiedRow ⟨52, 52, 14, 4, 0, some 56⟩ := (O2 52 52 14 4 0 56)
private theorem b52_5 : CertifiedRow ⟨52, 52, 11, 5, 0, some 52⟩ := (O2 52 52 11 5 0 52)
private theorem b52_6 : CertifiedRow ⟨52, 52, 9, 6, 0, some 35⟩ := (O2 52 52 9 6 0 35)
private theorem b53_1 : CertifiedRow ⟨53, 53, 23, 1, 0, some 61⟩ := (PL ⟨53,53,23,1,0,some 61,128367,[],.affine⟩)
private theorem b53_2 : CertifiedRow ⟨53, 53, 24, 2, 0, some 61⟩ := (O2 53 53 24 2 0 61)
private theorem b53_3 : CertifiedRow ⟨53, 53, 18, 3, 0, some 58⟩ := (O2 53 53 18 3 0 58)
private theorem b53_4 : CertifiedRow ⟨53, 53, 13, 4, 0, some 56⟩ := (O2 53 53 13 4 0 56)
private theorem b53_5 : CertifiedRow ⟨53, 53, 11, 5, 0, some 52⟩ := (O2 53 53 11 5 0 52)
private theorem b53_6 : CertifiedRow ⟨53, 53, 9, 6, 0, some 35⟩ := (O2 53 53 9 6 0 35)
private theorem b54_1 : CertifiedRow ⟨54, 54, 24, 1, 0, some 61⟩ := (PL ⟨54,54,24,1,0,some 61,128367,[],.affine⟩)
private theorem b54_2 : CertifiedRow ⟨54, 54, 25, 2, 0, some 61⟩ := (O2 54 54 25 2 0 61)
private theorem b54_3 : CertifiedRow ⟨54, 54, 17, 3, 0, some 58⟩ := (O2 54 54 17 3 0 58)
private theorem b54_4 : CertifiedRow ⟨54, 54, 13, 4, 0, some 56⟩ := (O2 54 54 13 4 0 56)
private theorem b54_5 : CertifiedRow ⟨54, 54, 10, 5, 0, some 52⟩ := (O2 54 54 10 5 0 52)
private theorem b54_6 : CertifiedRow ⟨54, 54, 9, 6, 0, some 35⟩ := (O2 54 54 9 6 0 35)
private theorem b55_1 : CertifiedRow ⟨55, 55, 25, 1, 0, some 61⟩ := (PL ⟨55,55,25,1,0,some 61,128367,[],.affine⟩)
private theorem b55_2 : CertifiedRow ⟨55, 55, 26, 2, 0, some 61⟩ := (O2 55 55 26 2 0 61)
private theorem b55_3 : CertifiedRow ⟨55, 55, 16, 3, 0, some 58⟩ := (O2 55 55 16 3 0 58)
private theorem b55_4 : CertifiedRow ⟨55, 55, 13, 4, 0, some 56⟩ := (O2 55 55 13 4 0 56)
private theorem b55_5 : CertifiedRow ⟨55, 55, 10, 5, 0, some 52⟩ := (O2 55 55 10 5 0 52)
private theorem b55_6 : CertifiedRow ⟨55, 55, 8, 6, 0, some 35⟩ := (O2 55 55 8 6 0 35)
private theorem b56_1 : CertifiedRow ⟨56, 56, 26, 1, 0, some 61⟩ := (PL ⟨56,56,26,1,0,some 61,128367,[],.affine⟩)
private theorem b56_2 : CertifiedRow ⟨56, 56, 23, 2, 0, some 61⟩ := (O2 56 56 23 2 0 61)
private theorem b56_3 : CertifiedRow ⟨56, 56, 16, 3, 0, some 58⟩ := (O2 56 56 16 3 0 58)
private theorem b56_4 : CertifiedRow ⟨56, 56, 12, 4, 0, some 56⟩ := (O2 56 56 12 4 0 56)
private theorem b56_5 : CertifiedRow ⟨56, 56, 10, 5, 0, some 52⟩ := (O2 56 56 10 5 0 52)
private theorem b56_6 : CertifiedRow ⟨56, 56, 8, 6, 0, some 35⟩ := (O2 56 56 8 6 0 35)
private theorem b57_1 : CertifiedRow ⟨57, 57, 27, 1, 0, some 61⟩ := (PL ⟨57,57,27,1,0,some 61,128367,[],.affine⟩)
private theorem b57_2 : CertifiedRow ⟨57, 57, 21, 2, 0, some 61⟩ := (O2 57 57 21 2 0 61)
private theorem b57_3 : CertifiedRow ⟨57, 57, 15, 3, 0, some 58⟩ := (O2 57 57 15 3 0 58)
private theorem b57_4 : CertifiedRow ⟨57, 57, 12, 4, 0, some 56⟩ := (O2 57 57 12 4 0 56)
private theorem b57_5 : CertifiedRow ⟨57, 57, 10, 5, 0, some 52⟩ := (O2 57 57 10 5 0 52)
private theorem b57_6 : CertifiedRow ⟨57, 57, 8, 6, 0, some 35⟩ := (O2 57 57 8 6 0 35)
private theorem b58_1 : CertifiedRow ⟨58, 58, 28, 1, 0, some 61⟩ := (PL ⟨58,58,28,1,0,some 61,128367,[],.affine⟩)
private theorem b58_2 : CertifiedRow ⟨58, 58, 20, 2, 0, some 61⟩ := (O2 58 58 20 2 0 61)
private theorem b58_3 : CertifiedRow ⟨58, 58, 15, 3, 0, some 58⟩ := (O2 58 58 15 3 0 58)
private theorem b58_4 : CertifiedRow ⟨58, 58, 12, 4, 0, some 56⟩ := (O2 58 58 12 4 0 56)
private theorem b58_5 : CertifiedRow ⟨58, 58, 10, 5, 0, some 52⟩ := (O2 58 58 10 5 0 52)
private theorem b58_6 : CertifiedRow ⟨58, 58, 8, 6, 0, some 35⟩ := (O2 58 58 8 6 0 35)
private theorem b59_1 : CertifiedRow ⟨59, 59, 29, 1, 0, some 61⟩ := (PL ⟨59,59,29,1,0,some 61,128367,[],.affine⟩)
private theorem b59_2 : CertifiedRow ⟨59, 59, 19, 2, 0, some 61⟩ := (O2 59 59 19 2 0 61)
private theorem b59_3 : CertifiedRow ⟨59, 59, 15, 3, 0, some 58⟩ := (O2 59 59 15 3 0 58)
private theorem b59_4 : CertifiedRow ⟨59, 59, 12, 4, 0, some 56⟩ := (O2 59 59 12 4 0 56)
private theorem b59_5 : CertifiedRow ⟨59, 59, 9, 5, 0, some 52⟩ := (O2 59 59 9 5 0 52)
private theorem b59_6 : CertifiedRow ⟨59, 59, 8, 6, 0, some 35⟩ := (O2 59 59 8 6 0 35)
private theorem b60_1 : CertifiedRow ⟨60, 60, 30, 1, 0, some 61⟩ := (PL ⟨60,60,30,1,0,some 61,128367,[],.affine⟩)
private theorem b60_2 : CertifiedRow ⟨60, 60, 19, 2, 0, some 61⟩ := (O2 60 60 19 2 0 61)
private theorem b60_3 : CertifiedRow ⟨60, 60, 14, 3, 0, some 58⟩ := (O2 60 60 14 3 0 58)
private theorem b60_4 : CertifiedRow ⟨60, 60, 11, 4, 0, some 56⟩ := (O2 60 60 11 4 0 56)
private theorem b60_5 : CertifiedRow ⟨60, 60, 9, 5, 0, some 52⟩ := (O2 60 60 9 5 0 52)
private theorem b60_6 : CertifiedRow ⟨60, 60, 8, 6, 0, some 35⟩ := (O2 60 60 8 6 0 35)
private theorem b61_1 : CertifiedRow ⟨61, 61, 28, 1, 0, some 61⟩ := (PL ⟨61,61,28,1,0,some 61,128367,[],.affine⟩)
private theorem b61_2 : CertifiedRow ⟨61, 61, 18, 2, 0, some 61⟩ := (O2 61 61 18 2 0 61)
private theorem b61_3 : CertifiedRow ⟨61, 61, 14, 3, 0, some 58⟩ := (O2 61 61 14 3 0 58)
private theorem b61_4 : CertifiedRow ⟨61, 61, 11, 4, 0, some 56⟩ := (O2 61 61 11 4 0 56)
private theorem b61_5 : CertifiedRow ⟨61, 61, 9, 5, 0, some 52⟩ := (O2 61 61 9 5 0 52)
private theorem b61_6 : CertifiedRow ⟨61, 61, 8, 6, 0, some 35⟩ := (O2 61 61 8 6 0 35)
private theorem b62_1 : T 62 62 26 1 0 := (join (PL ⟨62,62,26,1,0,some 95,128367,[],.affine⟩) (L0 (e0:=62) (e1:=62) (c:=26) (a:=1) (s0:=96) Leaves.lbank_62_1_25_96 Leaves.lbank_62_1_25_96_ok 472522 18478 Leaves.lf_62_1_25_96))
private theorem b62_2 : T 62 62 18 2 0 := (join (O2 62 62 18 2 0 80) (join (PL ⟨62,62,18,2,81,some 89,256735,[],.surface⟩) (L0 (e0:=62) (e1:=62) (c:=18) (a:=2) (s0:=90) Leaves.lbank_62_2_16_90 Leaves.lbank_62_2_16_90_ok 475358 15642 Leaves.lf_62_2_16_90)))
private theorem b62_3 : T 62 62 14 3 0 := (join (O2 62 62 14 3 0 80) (join (PL ⟨62,62,14,3,81,some 95,385103,[],.marked⟩) (L0 (e0:=62) (e1:=62) (c:=14) (a:=3) (s0:=96) Leaves.lbank_62_3_11_96 Leaves.lbank_62_3_11_96_ok 474553 16447 Leaves.lf_62_3_11_96)))
private theorem b62_4 : T 62 62 11 4 0 := (join (O2 62 62 11 4 0 70) (join (PL ⟨62,62,11,4,71,some 95,513471,[],.marked⟩) (L0 (e0:=62) (e1:=62) (c:=11) (a:=4) (s0:=96) Leaves.lbank_62_4_7_96 Leaves.lbank_62_4_7_96_ok 474726 16274 Leaves.lf_62_4_7_96)))
private theorem b62_5 : T 62 62 9 5 0 := (join (O2 62 62 9 5 0 61) (join (PL ⟨62,62,9,5,62,some 95,641839,[],.marked⟩) (L0 (e0:=62) (e1:=62) (c:=9) (a:=5) (s0:=96) Leaves.lbank_62_5_4_96 Leaves.lbank_62_5_4_96_ok 474287 16713 Leaves.lf_62_5_4_96)))
private theorem b62_6 : T 62 62 7 6 0 := (join (O2 62 62 7 6 0 55) (join (PL ⟨62,62,7,6,56,some 101,770207,[],.marked⟩) (L0 (e0:=62) (e1:=62) (c:=7) (a:=6) (s0:=102) Leaves.lbank_62_6_1_102 Leaves.lbank_62_6_1_102_ok 471292 19708 Leaves.lf_62_6_1_102)))
private theorem b63_1 : T 63 63 25 1 0 := (join (PL ⟨63,63,25,1,0,some 89,128367,[],.affine⟩) (L0 (e0:=63) (e1:=63) (c:=25) (a:=1) (s0:=90) Leaves.lbank_63_1_24_90 Leaves.lbank_63_1_24_90_ok 474171 16829 Leaves.lf_63_1_24_90))
private theorem b63_2 : T 63 63 18 2 0 := (join (O2 63 63 18 2 0 80) (join (PL ⟨63,63,18,2,81,some 89,256735,[],.surface⟩) (L0 (e0:=63) (e1:=63) (c:=18) (a:=2) (s0:=90) Leaves.lbank_63_2_16_90 Leaves.lbank_63_2_16_90_ok 475345 15655 Leaves.lf_63_2_16_90)))
private theorem b63_3 : T 63 63 14 3 0 := (join (O2 63 63 14 3 0 80) (join (PL ⟨63,63,14,3,81,some 89,385103,[],.marked⟩) (L0 (e0:=63) (e1:=63) (c:=14) (a:=3) (s0:=90) Leaves.lbank_63_3_11_90 Leaves.lbank_63_3_11_90_ok 475737 15263 Leaves.lf_63_3_11_90)))
private theorem b63_4 : T 63 63 11 4 0 := (join (O2 63 63 11 4 0 70) (join (PL ⟨63,63,11,4,71,some 95,513471,[],.marked⟩) (L0 (e0:=63) (e1:=63) (c:=11) (a:=4) (s0:=96) Leaves.lbank_63_4_7_96 Leaves.lbank_63_4_7_96_ok 474866 16134 Leaves.lf_63_4_7_96)))
private theorem b63_5 : T 63 63 9 5 0 := (join (O2 63 63 9 5 0 61) (join (PL ⟨63,63,9,5,62,some 95,641839,[],.marked⟩) (L0 (e0:=63) (e1:=63) (c:=9) (a:=5) (s0:=96) Leaves.lbank_63_5_4_96 Leaves.lbank_63_5_4_96_ok 474358 16642 Leaves.lf_63_5_4_96)))
private theorem b63_6 : T 63 63 7 6 0 := (join (O2 63 63 7 6 0 55) (join (PL ⟨63,63,7,6,56,some 95,770207,[],.marked⟩) (L0 (e0:=63) (e1:=63) (c:=7) (a:=6) (s0:=96) Leaves.lbank_63_6_1_96 Leaves.lbank_63_6_1_96_ok 471248 19752 Leaves.lf_63_6_1_96)))
private theorem b64_1 : T 64 69 24 1 0 := (join (PL ⟨64,69,24,1,0,some 89,128367,[],.affine⟩) (L0 (e0:=64) (e1:=69) (c:=24) (a:=1) (s0:=90) Leaves.lbank_64_1_23_90 Leaves.lbank_64_1_23_90_ok 474599 16401 Leaves.lf_64_1_23_90))
private theorem b64_2 : T 64 69 17 2 0 := (join (O2 64 69 17 2 0 80) (join (PL ⟨64,69,17,2,81,some 89,256735,[],.surface⟩) (L0 (e0:=64) (e1:=69) (c:=17) (a:=2) (s0:=90) Leaves.lbank_64_2_15_90 Leaves.lbank_64_2_15_90_ok 475639 15361 Leaves.lf_64_2_15_90)))
private theorem b64_3 : T 64 69 13 3 0 := (join (O2 64 69 13 3 0 80) (join (PL ⟨64,69,13,3,81,some 89,385103,[],.surface⟩) (L0 (e0:=64) (e1:=69) (c:=13) (a:=3) (s0:=90) Leaves.lbank_64_3_10_90 Leaves.lbank_64_3_10_90_ok 475956 15044 Leaves.lf_64_3_10_90)))
private theorem b64_4 : T 64 69 11 4 0 := (join (O2 64 69 11 4 0 70) (join (PL ⟨64,69,11,4,71,some 89,513471,[],.surface⟩) (L0 (e0:=64) (e1:=69) (c:=11) (a:=4) (s0:=90) Leaves.lbank_64_4_7_90 Leaves.lbank_64_4_7_90_ok 476002 14998 Leaves.lf_64_4_7_90)))
private theorem b64_5 : T 64 69 9 5 0 := (join (O2 64 69 9 5 0 61) (join (PL ⟨64,69,9,5,62,some 75,641839,[],.surface⟩) (join (PL ⟨64,69,9,5,76,some 95,641839,[],.surface⟩) (L0 (e0:=64) (e1:=69) (c:=9) (a:=5) (s0:=96) Leaves.lbank_64_5_4_96 Leaves.lbank_64_5_4_96_ok 474389 16611 Leaves.lf_64_5_4_96))))
private theorem b64_6 : T 64 69 7 6 0 := (join (O2 64 69 7 6 0 55) (join (PL ⟨64,69,7,6,56,some 67,770207,[],.surface⟩) (join (PL ⟨64,69,7,6,68,some 81,770207,[],.surface⟩) (join (PL ⟨64,69,7,6,82,some 94,770207,[],.surface⟩) (join (PL ⟨64,69,7,6,95,some 95,770207,[],.excluded⟩) (L0 (e0:=64) (e1:=69) (c:=7) (a:=6) (s0:=96) Leaves.lbank_64_6_1_96 Leaves.lbank_64_6_1_96_ok 471302 19698 Leaves.lf_64_6_1_96))))))
private theorem b70_1 : T 70 74 21 1 0 := (join (PL ⟨70,74,21,1,0,some 77,128367,[],.affine⟩) (L0 (e0:=70) (e1:=74) (c:=21) (a:=1) (s0:=78) Leaves.lbank_70_1_20_78 Leaves.lbank_70_1_20_78_ok 478185 12815 Leaves.lf_70_1_20_78))
private theorem b70_2 : T 70 74 16 2 0 := (join (O2 70 74 16 2 0 80) (join (PL ⟨70,74,16,2,81,some 83,256735,[],.surface⟩) (L0 (e0:=70) (e1:=74) (c:=16) (a:=2) (s0:=84) Leaves.lbank_70_2_14_84 Leaves.lbank_70_2_14_84_ok 477553 13447 Leaves.lf_70_2_14_84)))
private theorem b70_3 : T 70 74 13 3 0 := (join (O2 70 74 13 3 0 80) (join (PL ⟨70,74,13,3,81,some 83,385103,[],.surface⟩) (L0 (e0:=70) (e1:=74) (c:=13) (a:=3) (s0:=84) Leaves.lbank_70_3_10_84 Leaves.lbank_70_3_10_84_ok 477616 13384 Leaves.lf_70_3_10_84)))
private theorem b70_4 : T 70 74 10 4 0 := (join (O2 70 74 10 4 0 70) (join (PL ⟨70,74,10,4,71,some 83,513471,[],.surface⟩) (L0 (e0:=70) (e1:=74) (c:=10) (a:=4) (s0:=84) Leaves.lbank_70_4_6_84 Leaves.lbank_70_4_6_84_ok 477007 13993 Leaves.lf_70_4_6_84)))
private theorem b70_5 : T 70 74 8 5 0 := (join (O2 70 74 8 5 0 61) (join (PL ⟨70,74,8,5,62,some 73,641839,[],.surface⟩) (join (PL ⟨70,74,8,5,74,some 83,641839,[],.surface⟩) (L0 (e0:=70) (e1:=74) (c:=8) (a:=5) (s0:=84) Leaves.lbank_70_5_3_84 Leaves.lbank_70_5_3_84_ok 475208 15792 Leaves.lf_70_5_3_84))))
private theorem b70_6 : T 70 74 7 6 0 := (join (O2 70 74 7 6 0 55) (join (PL ⟨70,74,7,6,56,some 69,770207,[],.surface⟩) (join (PL ⟨70,74,7,6,70,some 83,770207,[],.surface⟩) (L0 (e0:=70) (e1:=74) (c:=7) (a:=6) (s0:=84) Leaves.lbank_70_6_1_84 Leaves.lbank_70_6_1_84_ok 472392 18608 Leaves.lf_70_6_1_84))))
private theorem b75_1 : T 75 79 20 1 0 := (join (PL ⟨75,79,20,1,0,some 77,128367,[],.affine⟩) (L0 (e0:=75) (e1:=79) (c:=20) (a:=1) (s0:=78) Leaves.lbank_75_1_19_78 Leaves.lbank_75_1_19_78_ok 478881 12119 Leaves.lf_75_1_19_78))
private theorem b75_2 : T 75 79 15 2 0 := (join (O2 75 79 15 2 0 77) (L0 (e0:=75) (e1:=79) (c:=15) (a:=2) (s0:=78) Leaves.lbank_75_2_13_78 Leaves.lbank_75_2_13_78_ok 479075 11925 Leaves.lf_75_2_13_78))
private theorem b75_3 : T 75 79 12 3 0 := (join (O2 75 79 12 3 0 77) (L0 (e0:=75) (e1:=79) (c:=12) (a:=3) (s0:=78) Leaves.lbank_75_3_9_78 Leaves.lbank_75_3_9_78_ok 478537 12463 Leaves.lf_75_3_9_78))
private theorem b75_4 : T 75 79 10 4 0 := (join (O2 75 79 10 4 0 70) (join (PL ⟨75,79,10,4,71,some 83,513471,[],.surface⟩) (L0 (e0:=75) (e1:=79) (c:=10) (a:=4) (s0:=84) Leaves.lbank_75_4_6_84 Leaves.lbank_75_4_6_84_ok 477085 13915 Leaves.lf_75_4_6_84)))
private theorem b75_5 : T 75 79 8 5 0 := (join (O2 75 79 8 5 0 61) (join (PL ⟨75,79,8,5,62,some 72,641839,[],.surface⟩) (join (PL ⟨75,79,8,5,73,some 83,641839,[],.surface⟩) (L0 (e0:=75) (e1:=79) (c:=8) (a:=5) (s0:=84) Leaves.lbank_75_5_3_84 Leaves.lbank_75_5_3_84_ok 475467 15533 Leaves.lf_75_5_3_84))))
private theorem b75_6 : T 75 79 6 6 0 := (join (O2 75 79 6 6 0 55) (join (PL ⟨75,79,6,6,56,some 68,770207,[],.surface⟩) (join (PL ⟨75,79,6,6,69,some 77,770207,[],.surface⟩) (L0 (e0:=75) (e1:=79) (c:=6) (a:=6) (s0:=78) Leaves.lbank_75_6_0_78 Leaves.lbank_75_6_0_78_ok 471948 19052 Leaves.lf_75_6_0_78))))
private theorem b80_1 : T 80 900 19 1 0 := (join (PL ⟨80,900,19,1,0,some 71,128367,[],.affine⟩) (L0 (e0:=80) (e1:=900) (c:=19) (a:=1) (s0:=72) Leaves.lbank_80_1_18_72 Leaves.lbank_80_1_18_72_ok 480373 10627 Leaves.lf_80_1_18_72))
private theorem b80_2 : T 80 900 15 2 0 := (join (O2 80 900 15 2 0 77) (L0 (e0:=80) (e1:=900) (c:=15) (a:=2) (s0:=78) Leaves.lbank_80_2_13_78 Leaves.lbank_80_2_13_78_ok 479457 11543 Leaves.lf_80_2_13_78))
private theorem b80_3 : T 80 900 12 3 0 := (join (O2 80 900 12 3 0 77) (L0 (e0:=80) (e1:=900) (c:=12) (a:=3) (s0:=78) Leaves.lbank_80_3_9_78 Leaves.lbank_80_3_9_78_ok 478631 12369 Leaves.lf_80_3_9_78))
private theorem b80_4 : T 80 900 9 4 0 := (join (O2 80 900 9 4 0 70) (join (PL ⟨80,900,9,4,71,some 75,513471,[os_4_4310, os_4_1962],.surface⟩) (join (PL ⟨80,900,9,4,76,some 77,513471,[os_4_5374, os_4_1117],.surface⟩) (L0 (e0:=80) (e1:=900) (c:=9) (a:=4) (s0:=78) Leaves.lbank_80_4_5_78 Leaves.lbank_80_4_5_78_ok 477511 13489 Leaves.lf_80_4_5_78))))
private theorem b80_5 : T 80 900 8 5 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=120) (join (O2 80 119 8 5 0 61) (join (PL ⟨80,119,8,5,62,some 68,641839,[],.surface⟩) (join (PL ⟨80,119,8,5,69,some 74,641839,[],.surface⟩) (join (PL ⟨80,119,8,5,75,some 77,641839,[],.excluded⟩) (L0 (e0:=80) (e1:=119) (c:=8) (a:=5) (s0:=78) Leaves.lbank_80_5_3_78 Leaves.lbank_80_5_3_78_ok 475868 15132 Leaves.lf_80_5_3_78))))) (join (O2 120 900 8 5 0 59) (L0 (e0:=120) (e1:=900) (c:=8) (a:=5) (s0:=60) Leaves.lbank_120_5_3_60 Leaves.lbank_120_5_3_60_ok 477332 13668 Leaves.lf_120_5_3_60)))
private theorem b80_6 : T 80 900 6 6 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=100) (join (O2 80 99 6 6 0 55) (join (PL ⟨80,99,6,6,56,some 66,770207,[],.surface⟩) (join (PL ⟨80,99,6,6,67,some 71,770207,[],.surface⟩) (L0 (e0:=80) (e1:=99) (c:=6) (a:=6) (s0:=72) Leaves.lbank_80_6_0_72 Leaves.lbank_80_6_0_72_ok 471922 19078 Leaves.lf_80_6_0_72)))) (join (O2 100 900 6 6 0 47) (L0 (e0:=100) (e1:=900) (c:=6) (a:=6) (s0:=48) Leaves.lbank_100_6_0_48 Leaves.lbank_100_6_0_48_ok 432304 58696 Leaves.lf_100_6_0_48)))
theorem catalogue : Catalogue book_48 mWidY_48 mDeg_48 where
  p31_1 := b31_1
  p31_2 := b31_2
  p31_3 := b31_3
  p31_4 := b31_4
  p31_5 := b31_5
  p31_6 := b31_6
  p33_1 := b33_1
  p33_2 := b33_2
  p33_3 := b33_3
  p33_4 := b33_4
  p33_5 := b33_5
  p33_6 := b33_6
  p36_1 := b36_1
  p36_2 := b36_2
  p36_3 := b36_3
  p36_4 := b36_4
  p36_5 := b36_5
  p36_6 := b36_6
  p39_1 := b39_1
  p39_2 := b39_2
  p39_3 := b39_3
  p39_4 := b39_4
  p39_5 := b39_5
  p39_6 := b39_6
  p41_1 := b41_1
  p41_2 := b41_2
  p41_3 := b41_3
  p41_4 := b41_4
  p41_5 := b41_5
  p41_6 := b41_6
  p43_1 := b43_1
  p43_2 := b43_2
  p43_3 := b43_3
  p43_4 := b43_4
  p43_5 := b43_5
  p43_6 := b43_6
  p45_1 := b45_1
  p45_2 := b45_2
  p45_3 := b45_3
  p45_4 := b45_4
  p45_5 := b45_5
  p45_6 := b45_6
  p47_1 := b47_1
  p47_2 := b47_2
  p47_3 := b47_3
  p47_4 := b47_4
  p47_5 := b47_5
  p47_6 := b47_6
  p48_1 := b48_1
  p48_2 := b48_2
  p48_3 := b48_3
  p48_4 := b48_4
  p48_5 := b48_5
  p48_6 := b48_6
  p50_1 := b50_1
  p50_2 := b50_2
  p50_3 := b50_3
  p50_4 := b50_4
  p50_5 := b50_5
  p50_6 := b50_6
  p52_1 := b52_1
  p52_2 := b52_2
  p52_3 := b52_3
  p52_4 := b52_4
  p52_5 := b52_5
  p52_6 := b52_6
  p53_1 := b53_1
  p53_2 := b53_2
  p53_3 := b53_3
  p53_4 := b53_4
  p53_5 := b53_5
  p53_6 := b53_6
  p54_1 := b54_1
  p54_2 := b54_2
  p54_3 := b54_3
  p54_4 := b54_4
  p54_5 := b54_5
  p54_6 := b54_6
  p55_1 := b55_1
  p55_2 := b55_2
  p55_3 := b55_3
  p55_4 := b55_4
  p55_5 := b55_5
  p55_6 := b55_6
  p56_1 := b56_1
  p56_2 := b56_2
  p56_3 := b56_3
  p56_4 := b56_4
  p56_5 := b56_5
  p56_6 := b56_6
  p57_1 := b57_1
  p57_2 := b57_2
  p57_3 := b57_3
  p57_4 := b57_4
  p57_5 := b57_5
  p57_6 := b57_6
  p58_1 := b58_1
  p58_2 := b58_2
  p58_3 := b58_3
  p58_4 := b58_4
  p58_5 := b58_5
  p58_6 := b58_6
  p59_1 := b59_1
  p59_2 := b59_2
  p59_3 := b59_3
  p59_4 := b59_4
  p59_5 := b59_5
  p59_6 := b59_6
  p60_1 := b60_1
  p60_2 := b60_2
  p60_3 := b60_3
  p60_4 := b60_4
  p60_5 := b60_5
  p60_6 := b60_6
  p61_1 := b61_1
  p61_2 := b61_2
  p61_3 := b61_3
  p61_4 := b61_4
  p61_5 := b61_5
  p61_6 := b61_6
  p62_1 := b62_1
  p62_2 := b62_2
  p62_3 := b62_3
  p62_4 := b62_4
  p62_5 := b62_5
  p62_6 := b62_6
  p63_1 := b63_1
  p63_2 := b63_2
  p63_3 := b63_3
  p63_4 := b63_4
  p63_5 := b63_5
  p63_6 := b63_6
  p64_1 := b64_1
  p64_2 := b64_2
  p64_3 := b64_3
  p64_4 := b64_4
  p64_5 := b64_5
  p64_6 := b64_6
  p70_1 := b70_1
  p70_2 := b70_2
  p70_3 := b70_3
  p70_4 := b70_4
  p70_5 := b70_5
  p70_6 := b70_6
  p75_1 := b75_1
  p75_2 := b75_2
  p75_3 := b75_3
  p75_4 := b75_4
  p75_5 := b75_5
  p75_6 := b75_6
  p80_1 := b80_1
  p80_2 := b80_2
  p80_3 := b80_3
  p80_4 := b80_4
  p80_5 := b80_5
  p80_6 := b80_6
end Book_48
end
end Koala6978.Mid80.Books


set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Koala6978.Mid80.Books
noncomputable section

open Finset Polynomial
open K1 (K I p)
open K1_14 (L Shape)
open K1_14_1 (PoleData CRTLift poleProduct MarkResidues)
open _root_.Lower6960 _root_.Research6969 Research6966
open Far6969RescueGeometry (Model Family)
open JointLedger (Book)
open Koala6978.Band78.PacketS2 (Packet)
open Koala6978.Band78.OrdinaryBoundsS2 (Source)
open Koala6978.Band78.OrdinaryCellS2 (Row)
open Koala6978.Band78.OrdinaryRouteS2 (Context Done Tail plain power_rect_bank join)
open Koala6978.Band78.OrdinaryCompleteS2 (pricesS2 count_small_s2)

open Koala6978.Mid80.OrdSources
open Koala6978.Mid80
open scoped Classical

def book_16 : Book := ⟨172819170467196493, 6910, 5000000000000, 1490000000000⟩
abbrev mWidY_16 : ℕ := 4983
abbrev mDeg_16 : ℕ := 900

namespace Book_16
local notation "CertifiedRow" => Done env 2401 2703 target book_16 mWidY_16 mDeg_16
private abbrev T := Tail env 2401 2703 target book_16 mWidY_16 mDeg_16
private theorem PL (b : Row env 2401 2703)
    (ok : b.check target book_16 mWidY_16 mDeg_16 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2703 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    CertifiedRow (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2703 2401 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2703 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2401) ≤ bk.shape.m * 179497 := by decide) (h7 : bk.shape.J < 131071 - 2703 := by decide)
    (h8 : bk.shape.m * 179497 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179497 := by decide) :
    CertifiedRow r :=
  power_rect_bank (env := env) (first := 2401) (last := 2703) (target := target) (m := book_16) (mWidY := mWidY_16) (g := mDeg_16) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 80 := by decide)
    (h5 : order2Check book_16 mWidY_16 mDeg_16 e0 c a s1 = true := by decide +kernel) :
    CertifiedRow ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_16) (mWidY := mWidY_16) (g := mDeg_16) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128368 - 1) loS shS)) 2703 2401 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128368 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2703 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2401) ≤ bk.shape.m * 179497 := by decide) (h7 : bk.shape.J < 131071 - 2703 := by decide)
    (h8 : bk.shape.m * 179497 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179497 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128368 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b31_1 : CertifiedRow ⟨31, 32, 2, 1, 0, some 61⟩ := (PL ⟨31,32,2,1,0,some 61,128367,[],.affine⟩)
private theorem b31_2 : CertifiedRow ⟨31, 32, 3, 2, 0, some 61⟩ := (O2 31 32 3 2 0 61)
private theorem b31_3 : CertifiedRow ⟨31, 32, 4, 3, 0, some 58⟩ := (O2 31 32 4 3 0 58)
private theorem b31_4 : CertifiedRow ⟨31, 32, 5, 4, 0, some 56⟩ := (O2 31 32 5 4 0 56)
private theorem b31_5 : CertifiedRow ⟨31, 32, 6, 5, 0, some 52⟩ := (O2 31 32 6 5 0 52)
private theorem b31_6 : CertifiedRow ⟨31, 32, 7, 6, 0, some 35⟩ := (O2 31 32 7 6 0 35)
private theorem b33_1 : CertifiedRow ⟨33, 35, 5, 1, 0, some 61⟩ := (PL ⟨33,35,5,1,0,some 61,128367,[],.affine⟩)
private theorem b33_2 : CertifiedRow ⟨33, 35, 6, 2, 0, some 61⟩ := (O2 33 35 6 2 0 61)
private theorem b33_3 : CertifiedRow ⟨33, 35, 7, 3, 0, some 58⟩ := (O2 33 35 7 3 0 58)
private theorem b33_4 : CertifiedRow ⟨33, 35, 8, 4, 0, some 56⟩ := (O2 33 35 8 4 0 56)
private theorem b33_5 : CertifiedRow ⟨33, 35, 9, 5, 0, some 52⟩ := (O2 33 35 9 5 0 52)
private theorem b33_6 : CertifiedRow ⟨33, 35, 10, 6, 0, some 35⟩ := (O2 33 35 10 6 0 35)
private theorem b36_1 : CertifiedRow ⟨36, 38, 8, 1, 0, some 61⟩ := (PL ⟨36,38,8,1,0,some 61,128367,[],.affine⟩)
private theorem b36_2 : CertifiedRow ⟨36, 38, 9, 2, 0, some 61⟩ := (O2 36 38 9 2 0 61)
private theorem b36_3 : CertifiedRow ⟨36, 38, 10, 3, 0, some 58⟩ := (O2 36 38 10 3 0 58)
private theorem b36_4 : CertifiedRow ⟨36, 38, 11, 4, 0, some 56⟩ := (O2 36 38 11 4 0 56)
private theorem b36_5 : CertifiedRow ⟨36, 38, 12, 5, 0, some 52⟩ := (O2 36 38 12 5 0 52)
private theorem b36_6 : CertifiedRow ⟨36, 38, 13, 6, 0, some 35⟩ := (O2 36 38 13 6 0 35)
private theorem b39_1 : CertifiedRow ⟨39, 40, 10, 1, 0, some 61⟩ := (PL ⟨39,40,10,1,0,some 61,128367,[],.affine⟩)
private theorem b39_2 : CertifiedRow ⟨39, 40, 11, 2, 0, some 61⟩ := (O2 39 40 11 2 0 61)
private theorem b39_3 : CertifiedRow ⟨39, 40, 12, 3, 0, some 58⟩ := (O2 39 40 12 3 0 58)
private theorem b39_4 : CertifiedRow ⟨39, 40, 13, 4, 0, some 56⟩ := (O2 39 40 13 4 0 56)
private theorem b39_5 : CertifiedRow ⟨39, 40, 14, 5, 0, some 52⟩ := (O2 39 40 14 5 0 52)
private theorem b39_6 : CertifiedRow ⟨39, 40, 15, 6, 0, some 35⟩ := (O2 39 40 15 6 0 35)
private theorem b41_1 : CertifiedRow ⟨41, 42, 12, 1, 0, some 61⟩ := (PL ⟨41,42,12,1,0,some 61,128367,[],.affine⟩)
private theorem b41_2 : CertifiedRow ⟨41, 42, 13, 2, 0, some 61⟩ := (O2 41 42 13 2 0 61)
private theorem b41_3 : CertifiedRow ⟨41, 42, 14, 3, 0, some 58⟩ := (O2 41 42 14 3 0 58)
private theorem b41_4 : CertifiedRow ⟨41, 42, 15, 4, 0, some 56⟩ := (O2 41 42 15 4 0 56)
private theorem b41_5 : CertifiedRow ⟨41, 42, 16, 5, 0, some 52⟩ := (O2 41 42 16 5 0 52)
private theorem b41_6 : CertifiedRow ⟨41, 42, 17, 6, 0, some 35⟩ := (O2 41 42 17 6 0 35)
private theorem b43_1 : CertifiedRow ⟨43, 44, 14, 1, 0, some 61⟩ := (PL ⟨43,44,14,1,0,some 61,128367,[],.affine⟩)
private theorem b43_2 : CertifiedRow ⟨43, 44, 15, 2, 0, some 61⟩ := (O2 43 44 15 2 0 61)
private theorem b43_3 : CertifiedRow ⟨43, 44, 16, 3, 0, some 58⟩ := (O2 43 44 16 3 0 58)
private theorem b43_4 : CertifiedRow ⟨43, 44, 17, 4, 0, some 56⟩ := (O2 43 44 17 4 0 56)
private theorem b43_5 : CertifiedRow ⟨43, 44, 18, 5, 0, some 52⟩ := (O2 43 44 18 5 0 52)
private theorem b43_6 : CertifiedRow ⟨43, 44, 19, 6, 0, some 35⟩ := (O2 43 44 19 6 0 35)
private theorem b45_1 : CertifiedRow ⟨45, 46, 16, 1, 0, some 61⟩ := (PL ⟨45,46,16,1,0,some 61,128367,[],.affine⟩)
private theorem b45_2 : CertifiedRow ⟨45, 46, 17, 2, 0, some 61⟩ := (O2 45 46 17 2 0 61)
private theorem b45_3 : CertifiedRow ⟨45, 46, 18, 3, 0, some 58⟩ := (O2 45 46 18 3 0 58)
private theorem b45_4 : CertifiedRow ⟨45, 46, 19, 4, 0, some 56⟩ := (O2 45 46 19 4 0 56)
private theorem b45_5 : CertifiedRow ⟨45, 46, 20, 5, 0, some 52⟩ := (O2 45 46 20 5 0 52)
private theorem b45_6 : CertifiedRow ⟨45, 46, 21, 6, 0, some 35⟩ := (O2 45 46 21 6 0 35)
private theorem b47_1 : CertifiedRow ⟨47, 47, 17, 1, 0, some 61⟩ := (PL ⟨47,47,17,1,0,some 61,128367,[],.affine⟩)
private theorem b47_2 : CertifiedRow ⟨47, 47, 18, 2, 0, some 61⟩ := (O2 47 47 18 2 0 61)
private theorem b47_3 : CertifiedRow ⟨47, 47, 19, 3, 0, some 58⟩ := (O2 47 47 19 3 0 58)
private theorem b47_4 : CertifiedRow ⟨47, 47, 20, 4, 0, some 56⟩ := (O2 47 47 20 4 0 56)
private theorem b47_5 : CertifiedRow ⟨47, 47, 21, 5, 0, some 52⟩ := (O2 47 47 21 5 0 52)
private theorem b47_6 : CertifiedRow ⟨47, 47, 22, 6, 0, some 35⟩ := (O2 47 47 22 6 0 35)
private theorem b48_1 : CertifiedRow ⟨48, 49, 19, 1, 0, some 61⟩ := (PL ⟨48,49,19,1,0,some 61,128367,[],.affine⟩)
private theorem b48_2 : CertifiedRow ⟨48, 49, 20, 2, 0, some 61⟩ := (O2 48 49 20 2 0 61)
private theorem b48_3 : CertifiedRow ⟨48, 49, 21, 3, 0, some 58⟩ := (O2 48 49 21 3 0 58)
private theorem b48_4 : CertifiedRow ⟨48, 49, 22, 4, 0, some 56⟩ := (O2 48 49 22 4 0 56)
private theorem b48_5 : CertifiedRow ⟨48, 49, 13, 5, 0, some 52⟩ := (O2 48 49 13 5 0 52)
private theorem b48_6 : CertifiedRow ⟨48, 49, 10, 6, 0, some 35⟩ := (O2 48 49 10 6 0 35)
private theorem b50_1 : CertifiedRow ⟨50, 51, 21, 1, 0, some 61⟩ := (PL ⟨50,51,21,1,0,some 61,128367,[],.affine⟩)
private theorem b50_2 : CertifiedRow ⟨50, 51, 22, 2, 0, some 61⟩ := (O2 50 51 22 2 0 61)
private theorem b50_3 : CertifiedRow ⟨50, 51, 23, 3, 0, some 58⟩ := (O2 50 51 23 3 0 58)
private theorem b50_4 : CertifiedRow ⟨50, 51, 15, 4, 0, some 56⟩ := (O2 50 51 15 4 0 56)
private theorem b50_5 : CertifiedRow ⟨50, 51, 12, 5, 0, some 52⟩ := (O2 50 51 12 5 0 52)
private theorem b50_6 : CertifiedRow ⟨50, 51, 10, 6, 0, some 35⟩ := (O2 50 51 10 6 0 35)
private theorem b52_1 : CertifiedRow ⟨52, 52, 22, 1, 0, some 61⟩ := (PL ⟨52,52,22,1,0,some 61,128367,[],.affine⟩)
private theorem b52_2 : CertifiedRow ⟨52, 52, 23, 2, 0, some 61⟩ := (O2 52 52 23 2 0 61)
private theorem b52_3 : CertifiedRow ⟨52, 52, 19, 3, 0, some 58⟩ := (O2 52 52 19 3 0 58)
private theorem b52_4 : CertifiedRow ⟨52, 52, 14, 4, 0, some 56⟩ := (O2 52 52 14 4 0 56)
private theorem b52_5 : CertifiedRow ⟨52, 52, 11, 5, 0, some 52⟩ := (O2 52 52 11 5 0 52)
private theorem b52_6 : CertifiedRow ⟨52, 52, 9, 6, 0, some 35⟩ := (O2 52 52 9 6 0 35)
private theorem b53_1 : CertifiedRow ⟨53, 53, 23, 1, 0, some 61⟩ := (PL ⟨53,53,23,1,0,some 61,128367,[],.affine⟩)
private theorem b53_2 : CertifiedRow ⟨53, 53, 24, 2, 0, some 61⟩ := (O2 53 53 24 2 0 61)
private theorem b53_3 : CertifiedRow ⟨53, 53, 18, 3, 0, some 58⟩ := (O2 53 53 18 3 0 58)
private theorem b53_4 : CertifiedRow ⟨53, 53, 13, 4, 0, some 56⟩ := (O2 53 53 13 4 0 56)
private theorem b53_5 : CertifiedRow ⟨53, 53, 11, 5, 0, some 52⟩ := (O2 53 53 11 5 0 52)
private theorem b53_6 : CertifiedRow ⟨53, 53, 9, 6, 0, some 35⟩ := (O2 53 53 9 6 0 35)
private theorem b54_1 : CertifiedRow ⟨54, 54, 24, 1, 0, some 61⟩ := (PL ⟨54,54,24,1,0,some 61,128367,[],.affine⟩)
private theorem b54_2 : CertifiedRow ⟨54, 54, 25, 2, 0, some 61⟩ := (O2 54 54 25 2 0 61)
private theorem b54_3 : CertifiedRow ⟨54, 54, 17, 3, 0, some 58⟩ := (O2 54 54 17 3 0 58)
private theorem b54_4 : CertifiedRow ⟨54, 54, 13, 4, 0, some 56⟩ := (O2 54 54 13 4 0 56)
private theorem b54_5 : CertifiedRow ⟨54, 54, 10, 5, 0, some 52⟩ := (O2 54 54 10 5 0 52)
private theorem b54_6 : CertifiedRow ⟨54, 54, 9, 6, 0, some 35⟩ := (O2 54 54 9 6 0 35)
private theorem b55_1 : CertifiedRow ⟨55, 55, 25, 1, 0, some 61⟩ := (PL ⟨55,55,25,1,0,some 61,128367,[],.affine⟩)
private theorem b55_2 : CertifiedRow ⟨55, 55, 26, 2, 0, some 61⟩ := (O2 55 55 26 2 0 61)
private theorem b55_3 : CertifiedRow ⟨55, 55, 16, 3, 0, some 58⟩ := (O2 55 55 16 3 0 58)
private theorem b55_4 : CertifiedRow ⟨55, 55, 13, 4, 0, some 56⟩ := (O2 55 55 13 4 0 56)
private theorem b55_5 : CertifiedRow ⟨55, 55, 10, 5, 0, some 52⟩ := (O2 55 55 10 5 0 52)
private theorem b55_6 : CertifiedRow ⟨55, 55, 8, 6, 0, some 35⟩ := (O2 55 55 8 6 0 35)
private theorem b56_1 : CertifiedRow ⟨56, 56, 26, 1, 0, some 61⟩ := (PL ⟨56,56,26,1,0,some 61,128367,[],.affine⟩)
private theorem b56_2 : CertifiedRow ⟨56, 56, 23, 2, 0, some 61⟩ := (O2 56 56 23 2 0 61)
private theorem b56_3 : CertifiedRow ⟨56, 56, 16, 3, 0, some 58⟩ := (O2 56 56 16 3 0 58)
private theorem b56_4 : CertifiedRow ⟨56, 56, 12, 4, 0, some 56⟩ := (O2 56 56 12 4 0 56)
private theorem b56_5 : CertifiedRow ⟨56, 56, 10, 5, 0, some 52⟩ := (O2 56 56 10 5 0 52)
private theorem b56_6 : CertifiedRow ⟨56, 56, 8, 6, 0, some 35⟩ := (O2 56 56 8 6 0 35)
private theorem b57_1 : CertifiedRow ⟨57, 57, 27, 1, 0, some 61⟩ := (PL ⟨57,57,27,1,0,some 61,128367,[],.affine⟩)
private theorem b57_2 : CertifiedRow ⟨57, 57, 21, 2, 0, some 61⟩ := (O2 57 57 21 2 0 61)
private theorem b57_3 : CertifiedRow ⟨57, 57, 15, 3, 0, some 58⟩ := (O2 57 57 15 3 0 58)
private theorem b57_4 : CertifiedRow ⟨57, 57, 12, 4, 0, some 56⟩ := (O2 57 57 12 4 0 56)
private theorem b57_5 : CertifiedRow ⟨57, 57, 10, 5, 0, some 52⟩ := (O2 57 57 10 5 0 52)
private theorem b57_6 : CertifiedRow ⟨57, 57, 8, 6, 0, some 35⟩ := (O2 57 57 8 6 0 35)
private theorem b58_1 : CertifiedRow ⟨58, 58, 28, 1, 0, some 61⟩ := (PL ⟨58,58,28,1,0,some 61,128367,[],.affine⟩)
private theorem b58_2 : CertifiedRow ⟨58, 58, 20, 2, 0, some 61⟩ := (O2 58 58 20 2 0 61)
private theorem b58_3 : CertifiedRow ⟨58, 58, 15, 3, 0, some 58⟩ := (O2 58 58 15 3 0 58)
private theorem b58_4 : CertifiedRow ⟨58, 58, 12, 4, 0, some 56⟩ := (O2 58 58 12 4 0 56)
private theorem b58_5 : CertifiedRow ⟨58, 58, 10, 5, 0, some 52⟩ := (O2 58 58 10 5 0 52)
private theorem b58_6 : CertifiedRow ⟨58, 58, 8, 6, 0, some 35⟩ := (O2 58 58 8 6 0 35)
private theorem b59_1 : CertifiedRow ⟨59, 59, 29, 1, 0, some 61⟩ := (PL ⟨59,59,29,1,0,some 61,128367,[],.affine⟩)
private theorem b59_2 : CertifiedRow ⟨59, 59, 19, 2, 0, some 61⟩ := (O2 59 59 19 2 0 61)
private theorem b59_3 : CertifiedRow ⟨59, 59, 15, 3, 0, some 58⟩ := (O2 59 59 15 3 0 58)
private theorem b59_4 : CertifiedRow ⟨59, 59, 12, 4, 0, some 56⟩ := (O2 59 59 12 4 0 56)
private theorem b59_5 : CertifiedRow ⟨59, 59, 9, 5, 0, some 52⟩ := (O2 59 59 9 5 0 52)
private theorem b59_6 : CertifiedRow ⟨59, 59, 8, 6, 0, some 35⟩ := (O2 59 59 8 6 0 35)
private theorem b60_1 : CertifiedRow ⟨60, 60, 30, 1, 0, some 61⟩ := (PL ⟨60,60,30,1,0,some 61,128367,[],.affine⟩)
private theorem b60_2 : CertifiedRow ⟨60, 60, 19, 2, 0, some 61⟩ := (O2 60 60 19 2 0 61)
private theorem b60_3 : CertifiedRow ⟨60, 60, 14, 3, 0, some 58⟩ := (O2 60 60 14 3 0 58)
private theorem b60_4 : CertifiedRow ⟨60, 60, 11, 4, 0, some 56⟩ := (O2 60 60 11 4 0 56)
private theorem b60_5 : CertifiedRow ⟨60, 60, 9, 5, 0, some 52⟩ := (O2 60 60 9 5 0 52)
private theorem b60_6 : CertifiedRow ⟨60, 60, 8, 6, 0, some 35⟩ := (O2 60 60 8 6 0 35)
private theorem b61_1 : CertifiedRow ⟨61, 61, 28, 1, 0, some 61⟩ := (PL ⟨61,61,28,1,0,some 61,128367,[],.affine⟩)
private theorem b61_2 : CertifiedRow ⟨61, 61, 18, 2, 0, some 61⟩ := (O2 61 61 18 2 0 61)
private theorem b61_3 : CertifiedRow ⟨61, 61, 14, 3, 0, some 58⟩ := (O2 61 61 14 3 0 58)
private theorem b61_4 : CertifiedRow ⟨61, 61, 11, 4, 0, some 56⟩ := (O2 61 61 11 4 0 56)
private theorem b61_5 : CertifiedRow ⟨61, 61, 9, 5, 0, some 52⟩ := (O2 61 61 9 5 0 52)
private theorem b61_6 : CertifiedRow ⟨61, 61, 8, 6, 0, some 35⟩ := (O2 61 61 8 6 0 35)
private theorem b62_1 : T 62 62 26 1 0 := (join (PL ⟨62,62,26,1,0,some 95,128367,[],.affine⟩) (L0 (e0:=62) (e1:=62) (c:=26) (a:=1) (s0:=96) Leaves.lbank_62_1_25_96 Leaves.lbank_62_1_25_96_ok 472522 18478 Leaves.lf_62_1_25_96))
private theorem b62_2 : T 62 62 18 2 0 := (join (O2 62 62 18 2 0 80) (join (PL ⟨62,62,18,2,81,some 89,256735,[],.surface⟩) (L0 (e0:=62) (e1:=62) (c:=18) (a:=2) (s0:=90) Leaves.lbank_62_2_16_90 Leaves.lbank_62_2_16_90_ok 475358 15642 Leaves.lf_62_2_16_90)))
private theorem b62_3 : T 62 62 14 3 0 := (join (O2 62 62 14 3 0 76) (join (PL ⟨62,62,14,3,77,some 95,385103,[],.marked⟩) (L0 (e0:=62) (e1:=62) (c:=14) (a:=3) (s0:=96) Leaves.lbank_62_3_11_96 Leaves.lbank_62_3_11_96_ok 474553 16447 Leaves.lf_62_3_11_96)))
private theorem b62_4 : T 62 62 11 4 0 := (join (O2 62 62 11 4 0 66) (join (PL ⟨62,62,11,4,67,some 95,513471,[],.marked⟩) (L0 (e0:=62) (e1:=62) (c:=11) (a:=4) (s0:=96) Leaves.lbank_62_4_7_96 Leaves.lbank_62_4_7_96_ok 474726 16274 Leaves.lf_62_4_7_96)))
private theorem b62_5 : T 62 62 9 5 0 := (join (O2 62 62 9 5 0 58) (join (PL ⟨62,62,9,5,59,some 95,641839,[],.marked⟩) (L0 (e0:=62) (e1:=62) (c:=9) (a:=5) (s0:=96) Leaves.lbank_62_5_4_96 Leaves.lbank_62_5_4_96_ok 474287 16713 Leaves.lf_62_5_4_96)))
private theorem b62_6 : T 62 62 7 6 0 := (join (O2 62 62 7 6 0 51) (join (PL ⟨62,62,7,6,52,some 101,770207,[],.marked⟩) (L0 (e0:=62) (e1:=62) (c:=7) (a:=6) (s0:=102) Leaves.lbank_62_6_1_102 Leaves.lbank_62_6_1_102_ok 471292 19708 Leaves.lf_62_6_1_102)))
private theorem b63_1 : T 63 63 25 1 0 := (join (PL ⟨63,63,25,1,0,some 89,128367,[],.affine⟩) (L0 (e0:=63) (e1:=63) (c:=25) (a:=1) (s0:=90) Leaves.lbank_63_1_24_90 Leaves.lbank_63_1_24_90_ok 474171 16829 Leaves.lf_63_1_24_90))
private theorem b63_2 : T 63 63 18 2 0 := (join (O2 63 63 18 2 0 80) (join (PL ⟨63,63,18,2,81,some 89,256735,[],.surface⟩) (L0 (e0:=63) (e1:=63) (c:=18) (a:=2) (s0:=90) Leaves.lbank_63_2_16_90 Leaves.lbank_63_2_16_90_ok 475345 15655 Leaves.lf_63_2_16_90)))
private theorem b63_3 : T 63 63 14 3 0 := (join (O2 63 63 14 3 0 76) (join (PL ⟨63,63,14,3,77,some 89,385103,[],.marked⟩) (L0 (e0:=63) (e1:=63) (c:=14) (a:=3) (s0:=90) Leaves.lbank_63_3_11_90 Leaves.lbank_63_3_11_90_ok 475737 15263 Leaves.lf_63_3_11_90)))
private theorem b63_4 : T 63 63 11 4 0 := (join (O2 63 63 11 4 0 66) (join (PL ⟨63,63,11,4,67,some 95,513471,[],.marked⟩) (L0 (e0:=63) (e1:=63) (c:=11) (a:=4) (s0:=96) Leaves.lbank_63_4_7_96 Leaves.lbank_63_4_7_96_ok 474866 16134 Leaves.lf_63_4_7_96)))
private theorem b63_5 : T 63 63 9 5 0 := (join (O2 63 63 9 5 0 58) (join (PL ⟨63,63,9,5,59,some 95,641839,[],.marked⟩) (L0 (e0:=63) (e1:=63) (c:=9) (a:=5) (s0:=96) Leaves.lbank_63_5_4_96 Leaves.lbank_63_5_4_96_ok 474358 16642 Leaves.lf_63_5_4_96)))
private theorem b63_6 : T 63 63 7 6 0 := (join (O2 63 63 7 6 0 51) (join (PL ⟨63,63,7,6,52,some 95,770207,[],.marked⟩) (L0 (e0:=63) (e1:=63) (c:=7) (a:=6) (s0:=96) Leaves.lbank_63_6_1_96 Leaves.lbank_63_6_1_96_ok 471248 19752 Leaves.lf_63_6_1_96)))
private theorem b64_1 : T 64 69 24 1 0 := (join (PL ⟨64,69,24,1,0,some 89,128367,[],.affine⟩) (L0 (e0:=64) (e1:=69) (c:=24) (a:=1) (s0:=90) Leaves.lbank_64_1_23_90 Leaves.lbank_64_1_23_90_ok 474599 16401 Leaves.lf_64_1_23_90))
private theorem b64_2 : T 64 69 17 2 0 := (join (O2 64 69 17 2 0 80) (join (PL ⟨64,69,17,2,81,some 89,256735,[],.surface⟩) (L0 (e0:=64) (e1:=69) (c:=17) (a:=2) (s0:=90) Leaves.lbank_64_2_15_90 Leaves.lbank_64_2_15_90_ok 475639 15361 Leaves.lf_64_2_15_90)))
private theorem b64_3 : T 64 69 13 3 0 := (join (O2 64 69 13 3 0 77) (join (PL ⟨64,69,13,3,78,some 89,385103,[],.surface⟩) (L0 (e0:=64) (e1:=69) (c:=13) (a:=3) (s0:=90) Leaves.lbank_64_3_10_90 Leaves.lbank_64_3_10_90_ok 475956 15044 Leaves.lf_64_3_10_90)))
private theorem b64_4 : T 64 69 11 4 0 := (join (O2 64 69 11 4 0 66) (join (PL ⟨64,69,11,4,67,some 77,513471,[],.surface⟩) (join (PL ⟨64,69,11,4,78,some 89,513471,[],.surface⟩) (L0 (e0:=64) (e1:=69) (c:=11) (a:=4) (s0:=90) Leaves.lbank_64_4_7_90 Leaves.lbank_64_4_7_90_ok 476002 14998 Leaves.lf_64_4_7_90))))
private theorem b64_5 : T 64 69 9 5 0 := (join (O2 64 69 9 5 0 58) (join (PL ⟨64,69,9,5,59,some 63,641839,[],.surface⟩) (join (PL ⟨64,69,9,5,64,some 69,641839,[],.surface⟩) (join (PL ⟨64,69,9,5,70,some 81,641839,[],.surface⟩) (join (PL ⟨64,69,9,5,82,some 91,641839,[],.surface⟩) (join (PL ⟨64,69,9,5,92,some 95,641839,[],.surface⟩) (L0 (e0:=64) (e1:=69) (c:=9) (a:=5) (s0:=96) Leaves.lbank_64_5_4_96 Leaves.lbank_64_5_4_96_ok 474389 16611 Leaves.lf_64_5_4_96)))))))
private theorem b64_6 : T 64 69 7 6 0 := (join (O2 64 69 7 6 0 51) (join (PL ⟨64,69,7,6,52,some 57,770207,[],.surface⟩) (join (PL ⟨64,69,7,6,58,some 61,770207,[],.surface⟩) (join (PL ⟨64,69,7,6,62,some 66,770207,[],.surface⟩) (join (PL ⟨64,69,7,6,67,some 72,770207,[],.surface⟩) (join (PL ⟨64,69,7,6,73,some 84,770207,[],.surface⟩) (join (PL ⟨64,69,7,6,85,some 95,770207,[],.surface⟩) (L0 (e0:=64) (e1:=69) (c:=7) (a:=6) (s0:=96) Leaves.lbank_64_6_1_96 Leaves.lbank_64_6_1_96_ok 471302 19698 Leaves.lf_64_6_1_96))))))))
private theorem b70_1 : T 70 74 21 1 0 := (join (PL ⟨70,74,21,1,0,some 77,128367,[],.affine⟩) (L0 (e0:=70) (e1:=74) (c:=21) (a:=1) (s0:=78) Leaves.lbank_70_1_20_78 Leaves.lbank_70_1_20_78_ok 478185 12815 Leaves.lf_70_1_20_78))
private theorem b70_2 : T 70 74 16 2 0 := (join (O2 70 74 16 2 0 80) (join (PL ⟨70,74,16,2,81,some 83,256735,[],.surface⟩) (L0 (e0:=70) (e1:=74) (c:=16) (a:=2) (s0:=84) Leaves.lbank_70_2_14_84 Leaves.lbank_70_2_14_84_ok 477553 13447 Leaves.lf_70_2_14_84)))
private theorem b70_3 : T 70 74 13 3 0 := (join (O2 70 74 13 3 0 77) (join (PL ⟨70,74,13,3,78,some 83,385103,[],.surface⟩) (L0 (e0:=70) (e1:=74) (c:=13) (a:=3) (s0:=84) Leaves.lbank_70_3_10_84 Leaves.lbank_70_3_10_84_ok 477616 13384 Leaves.lf_70_3_10_84)))
private theorem b70_4 : T 70 74 10 4 0 := (join (O2 70 74 10 4 0 66) (join (PL ⟨70,74,10,4,67,some 75,513471,[],.surface⟩) (join (PL ⟨70,74,10,4,76,some 83,513471,[],.surface⟩) (L0 (e0:=70) (e1:=74) (c:=10) (a:=4) (s0:=84) Leaves.lbank_70_4_6_84 Leaves.lbank_70_4_6_84_ok 477007 13993 Leaves.lf_70_4_6_84))))
private theorem b70_5 : T 70 74 8 5 0 := (join (O2 70 74 8 5 0 58) (join (PL ⟨70,74,8,5,59,some 62,641839,[],.surface⟩) (join (PL ⟨70,74,8,5,63,some 68,641839,[],.surface⟩) (join (PL ⟨70,74,8,5,69,some 73,641839,[],.surface⟩) (join (PL ⟨70,74,8,5,74,some 80,641839,[],.surface⟩) (join (PL ⟨70,74,8,5,81,some 83,641839,[],.surface⟩) (L0 (e0:=70) (e1:=74) (c:=8) (a:=5) (s0:=84) Leaves.lbank_70_5_3_84 Leaves.lbank_70_5_3_84_ok 475208 15792 Leaves.lf_70_5_3_84)))))))
private theorem b70_6 : T 70 74 7 6 0 := (join (O2 70 74 7 6 0 51) (join (PL ⟨70,74,7,6,52,some 56,770207,[],.surface⟩) (join (PL ⟨70,74,7,6,57,some 64,770207,[],.surface⟩) (join (PL ⟨70,74,7,6,65,some 71,770207,[],.surface⟩) (join (PL ⟨70,74,7,6,72,some 80,770207,[],.surface⟩) (join (PL ⟨70,74,7,6,81,some 83,770207,[],.surface⟩) (L0 (e0:=70) (e1:=74) (c:=7) (a:=6) (s0:=84) Leaves.lbank_70_6_1_84 Leaves.lbank_70_6_1_84_ok 472392 18608 Leaves.lf_70_6_1_84)))))))
private theorem b75_1 : T 75 79 20 1 0 := (join (PL ⟨75,79,20,1,0,some 77,128367,[],.affine⟩) (L0 (e0:=75) (e1:=79) (c:=20) (a:=1) (s0:=78) Leaves.lbank_75_1_19_78 Leaves.lbank_75_1_19_78_ok 478881 12119 Leaves.lf_75_1_19_78))
private theorem b75_2 : T 75 79 15 2 0 := (join (O2 75 79 15 2 0 77) (L0 (e0:=75) (e1:=79) (c:=15) (a:=2) (s0:=78) Leaves.lbank_75_2_13_78 Leaves.lbank_75_2_13_78_ok 479075 11925 Leaves.lf_75_2_13_78))
private theorem b75_3 : T 75 79 12 3 0 := (join (O2 75 79 12 3 0 77) (L0 (e0:=75) (e1:=79) (c:=12) (a:=3) (s0:=78) Leaves.lbank_75_3_9_78 Leaves.lbank_75_3_9_78_ok 478537 12463 Leaves.lf_75_3_9_78))
private theorem b75_4 : T 75 79 10 4 0 := (join (O2 75 79 10 4 0 66) (join (PL ⟨75,79,10,4,67,some 83,513471,[],.surface⟩) (L0 (e0:=75) (e1:=79) (c:=10) (a:=4) (s0:=84) Leaves.lbank_75_4_6_84 Leaves.lbank_75_4_6_84_ok 477085 13915 Leaves.lf_75_4_6_84)))
private theorem b75_5 : T 75 79 8 5 0 := (join (O2 75 79 8 5 0 58) (join (PL ⟨75,79,8,5,59,some 64,641839,[],.surface⟩) (join (PL ⟨75,79,8,5,65,some 81,641839,[],.surface⟩) (join (PL ⟨75,79,8,5,82,some 83,641839,[],.surface⟩) (L0 (e0:=75) (e1:=79) (c:=8) (a:=5) (s0:=84) Leaves.lbank_75_5_3_84 Leaves.lbank_75_5_3_84_ok 475467 15533 Leaves.lf_75_5_3_84)))))
private theorem b75_6 : T 75 79 6 6 0 := (join (O2 75 79 6 6 0 51) (join (PL ⟨75,79,6,6,52,some 56,770207,[],.surface⟩) (join (PL ⟨75,79,6,6,57,some 63,770207,[],.surface⟩) (join (PL ⟨75,79,6,6,64,some 69,770207,[],.surface⟩) (join (PL ⟨75,79,6,6,70,some 77,770207,[],.surface⟩) (L0 (e0:=75) (e1:=79) (c:=6) (a:=6) (s0:=78) Leaves.lbank_75_6_0_78 Leaves.lbank_75_6_0_78_ok 471948 19052 Leaves.lf_75_6_0_78))))))
private theorem b80_1 : T 80 900 19 1 0 := (join (PL ⟨80,900,19,1,0,some 71,128367,[],.affine⟩) (L0 (e0:=80) (e1:=900) (c:=19) (a:=1) (s0:=72) Leaves.lbank_80_1_18_72 Leaves.lbank_80_1_18_72_ok 480373 10627 Leaves.lf_80_1_18_72))
private theorem b80_2 : T 80 900 15 2 0 := (join (O2 80 900 15 2 0 77) (L0 (e0:=80) (e1:=900) (c:=15) (a:=2) (s0:=78) Leaves.lbank_80_2_13_78 Leaves.lbank_80_2_13_78_ok 479457 11543 Leaves.lf_80_2_13_78))
private theorem b80_3 : T 80 900 12 3 0 := (join (O2 80 900 12 3 0 77) (L0 (e0:=80) (e1:=900) (c:=12) (a:=3) (s0:=78) Leaves.lbank_80_3_9_78 Leaves.lbank_80_3_9_78_ok 478631 12369 Leaves.lf_80_3_9_78))
private theorem b80_4 : T 80 900 9 4 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=105) (join (O2 80 104 9 4 0 66) (join (PL ⟨80,104,9,4,67,some 76,513471,[],.surface⟩) (join (PL ⟨80,104,9,4,77,some 77,513471,[],.surface⟩) (L0 (e0:=80) (e1:=104) (c:=9) (a:=4) (s0:=78) Leaves.lbank_80_4_5_78 Leaves.lbank_80_4_5_78_ok 477511 13489 Leaves.lf_80_4_5_78)))) (join (O2 105 900 9 4 0 65) (L0 (e0:=105) (e1:=900) (c:=9) (a:=4) (s0:=66) Leaves.lbank_105_4_5_66 Leaves.lbank_105_4_5_66_ok 478550 12450 Leaves.lf_105_4_5_66)))
private theorem b80_5 : T 80 900 8 5 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=90) (join (O2 80 89 8 5 0 58) (join (PL ⟨80,89,8,5,59,some 70,641839,[],.surface⟩) (join (PL ⟨80,89,8,5,71,some 77,641839,[],.surface⟩) (L0 (e0:=80) (e1:=89) (c:=8) (a:=5) (s0:=78) Leaves.lbank_80_5_3_78 Leaves.lbank_80_5_3_78_ok 475868 15132 Leaves.lf_80_5_3_78)))) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=115) (join (O2 90 114 8 5 0 58) (join (PL ⟨90,114,8,5,59,some 64,641839,[],.surface⟩) (join (PL ⟨90,114,8,5,65,some 71,641839,[],.surface⟩) (L0 (e0:=90) (e1:=114) (c:=8) (a:=5) (s0:=72) Leaves.lbank_90_5_3_72 Leaves.lbank_90_5_3_72_ok 476463 14537 Leaves.lf_90_5_3_72)))) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=154) (join (O2 115 153 8 5 0 58) (join (PL ⟨115,153,8,5,59,some 59,641839,[],.surface⟩) (L0 (e0:=115) (e1:=153) (c:=8) (a:=5) (s0:=60) Leaves.lbank_115_5_3_60 Leaves.lbank_115_5_3_60_ok 477559 13441 Leaves.lf_115_5_3_60))) (join (O2 154 900 8 5 0 53) (L0 (e0:=154) (e1:=900) (c:=8) (a:=5) (s0:=54) Leaves.lbank_154_5_3_54 Leaves.lbank_154_5_3_54_ok 477684 13316 Leaves.lf_154_5_3_54)))))
private theorem b80_6 : T 80 900 6 6 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=100) (join (O2 80 99 6 6 0 51) (join (PL ⟨80,99,6,6,52,some 61,770207,[],.surface⟩) (join (PL ⟨80,99,6,6,62,some 69,770207,[],.surface⟩) (join (PL ⟨80,99,6,6,70,some 71,770207,[],.surface⟩) (L0 (e0:=80) (e1:=99) (c:=6) (a:=6) (s0:=72) Leaves.lbank_80_6_0_72 Leaves.lbank_80_6_0_72_ok 471922 19078 Leaves.lf_80_6_0_72))))) (join (O2 100 900 6 6 0 47) (L0 (e0:=100) (e1:=900) (c:=6) (a:=6) (s0:=48) Leaves.lbank_100_6_0_48 Leaves.lbank_100_6_0_48_ok 432304 58696 Leaves.lf_100_6_0_48)))
theorem catalogue : Catalogue book_16 mWidY_16 mDeg_16 where
  p31_1 := b31_1
  p31_2 := b31_2
  p31_3 := b31_3
  p31_4 := b31_4
  p31_5 := b31_5
  p31_6 := b31_6
  p33_1 := b33_1
  p33_2 := b33_2
  p33_3 := b33_3
  p33_4 := b33_4
  p33_5 := b33_5
  p33_6 := b33_6
  p36_1 := b36_1
  p36_2 := b36_2
  p36_3 := b36_3
  p36_4 := b36_4
  p36_5 := b36_5
  p36_6 := b36_6
  p39_1 := b39_1
  p39_2 := b39_2
  p39_3 := b39_3
  p39_4 := b39_4
  p39_5 := b39_5
  p39_6 := b39_6
  p41_1 := b41_1
  p41_2 := b41_2
  p41_3 := b41_3
  p41_4 := b41_4
  p41_5 := b41_5
  p41_6 := b41_6
  p43_1 := b43_1
  p43_2 := b43_2
  p43_3 := b43_3
  p43_4 := b43_4
  p43_5 := b43_5
  p43_6 := b43_6
  p45_1 := b45_1
  p45_2 := b45_2
  p45_3 := b45_3
  p45_4 := b45_4
  p45_5 := b45_5
  p45_6 := b45_6
  p47_1 := b47_1
  p47_2 := b47_2
  p47_3 := b47_3
  p47_4 := b47_4
  p47_5 := b47_5
  p47_6 := b47_6
  p48_1 := b48_1
  p48_2 := b48_2
  p48_3 := b48_3
  p48_4 := b48_4
  p48_5 := b48_5
  p48_6 := b48_6
  p50_1 := b50_1
  p50_2 := b50_2
  p50_3 := b50_3
  p50_4 := b50_4
  p50_5 := b50_5
  p50_6 := b50_6
  p52_1 := b52_1
  p52_2 := b52_2
  p52_3 := b52_3
  p52_4 := b52_4
  p52_5 := b52_5
  p52_6 := b52_6
  p53_1 := b53_1
  p53_2 := b53_2
  p53_3 := b53_3
  p53_4 := b53_4
  p53_5 := b53_5
  p53_6 := b53_6
  p54_1 := b54_1
  p54_2 := b54_2
  p54_3 := b54_3
  p54_4 := b54_4
  p54_5 := b54_5
  p54_6 := b54_6
  p55_1 := b55_1
  p55_2 := b55_2
  p55_3 := b55_3
  p55_4 := b55_4
  p55_5 := b55_5
  p55_6 := b55_6
  p56_1 := b56_1
  p56_2 := b56_2
  p56_3 := b56_3
  p56_4 := b56_4
  p56_5 := b56_5
  p56_6 := b56_6
  p57_1 := b57_1
  p57_2 := b57_2
  p57_3 := b57_3
  p57_4 := b57_4
  p57_5 := b57_5
  p57_6 := b57_6
  p58_1 := b58_1
  p58_2 := b58_2
  p58_3 := b58_3
  p58_4 := b58_4
  p58_5 := b58_5
  p58_6 := b58_6
  p59_1 := b59_1
  p59_2 := b59_2
  p59_3 := b59_3
  p59_4 := b59_4
  p59_5 := b59_5
  p59_6 := b59_6
  p60_1 := b60_1
  p60_2 := b60_2
  p60_3 := b60_3
  p60_4 := b60_4
  p60_5 := b60_5
  p60_6 := b60_6
  p61_1 := b61_1
  p61_2 := b61_2
  p61_3 := b61_3
  p61_4 := b61_4
  p61_5 := b61_5
  p61_6 := b61_6
  p62_1 := b62_1
  p62_2 := b62_2
  p62_3 := b62_3
  p62_4 := b62_4
  p62_5 := b62_5
  p62_6 := b62_6
  p63_1 := b63_1
  p63_2 := b63_2
  p63_3 := b63_3
  p63_4 := b63_4
  p63_5 := b63_5
  p63_6 := b63_6
  p64_1 := b64_1
  p64_2 := b64_2
  p64_3 := b64_3
  p64_4 := b64_4
  p64_5 := b64_5
  p64_6 := b64_6
  p70_1 := b70_1
  p70_2 := b70_2
  p70_3 := b70_3
  p70_4 := b70_4
  p70_5 := b70_5
  p70_6 := b70_6
  p75_1 := b75_1
  p75_2 := b75_2
  p75_3 := b75_3
  p75_4 := b75_4
  p75_5 := b75_5
  p75_6 := b75_6
  p80_1 := b80_1
  p80_2 := b80_2
  p80_3 := b80_3
  p80_4 := b80_4
  p80_5 := b80_5
  p80_6 := b80_6
end Book_16
end
end Koala6978.Mid80.Books
set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Koala6978.Mid80.Books
noncomputable section

open Finset Polynomial
open K1 (K I p)
open K1_14 (L Shape)
open K1_14_1 (PoleData CRTLift poleProduct MarkResidues)
open _root_.Lower6960 _root_.Research6969 Research6966
open Far6969RescueGeometry (Model Family)
open JointLedger (Book)
open Koala6978.Band78.PacketS2 (Packet)
open Koala6978.Band78.OrdinaryBoundsS2 (Source)
open Koala6978.Band78.OrdinaryCellS2 (Row)
open Koala6978.Band78.OrdinaryRouteS2 (Context Done Tail plain power_rect_bank join)
open Koala6978.Band78.OrdinaryCompleteS2 (pricesS2 count_small_s2)

open Koala6978.Mid80.OrdSources
open Koala6978.Mid80
open scoped Classical

def book_58 : Book := ⟨153267964780364813, 12011, 5000000000000, 1490000000000⟩
abbrev mWidY_58 : ℕ := 7708
abbrev mDeg_58 : ℕ := 900

namespace Book_58
local notation "CertifiedRow" => Done env 2401 2703 target book_58 mWidY_58 mDeg_58
private abbrev T := Tail env 2401 2703 target book_58 mWidY_58 mDeg_58
private theorem PL (b : Row env 2401 2703)
    (ok : b.check target book_58 mWidY_58 mDeg_58 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2703 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    CertifiedRow (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2703 2401 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2703 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2401) ≤ bk.shape.m * 179497 := by decide) (h7 : bk.shape.J < 131071 - 2703 := by decide)
    (h8 : bk.shape.m * 179497 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179497 := by decide) :
    CertifiedRow r :=
  power_rect_bank (env := env) (first := 2401) (last := 2703) (target := target) (m := book_58) (mWidY := mWidY_58) (g := mDeg_58) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 80 := by decide)
    (h5 : order2Check book_58 mWidY_58 mDeg_58 e0 c a s1 = true := by decide +kernel) :
    CertifiedRow ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_58) (mWidY := mWidY_58) (g := mDeg_58) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128368 - 1) loS shS)) 2703 2401 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128368 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2703 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2401) ≤ bk.shape.m * 179497 := by decide) (h7 : bk.shape.J < 131071 - 2703 := by decide)
    (h8 : bk.shape.m * 179497 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179497 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128368 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b31_1 : CertifiedRow ⟨31, 32, 2, 1, 0, some 61⟩ := (PL ⟨31,32,2,1,0,some 61,128367,[],.affine⟩)
private theorem b31_2 : CertifiedRow ⟨31, 32, 3, 2, 0, some 61⟩ := (O2 31 32 3 2 0 61)
private theorem b31_3 : CertifiedRow ⟨31, 32, 4, 3, 0, some 58⟩ := (O2 31 32 4 3 0 58)
private theorem b31_4 : CertifiedRow ⟨31, 32, 5, 4, 0, some 56⟩ := (O2 31 32 5 4 0 56)
private theorem b31_5 : CertifiedRow ⟨31, 32, 6, 5, 0, some 52⟩ := (O2 31 32 6 5 0 52)
private theorem b31_6 : CertifiedRow ⟨31, 32, 7, 6, 0, some 35⟩ := (O2 31 32 7 6 0 35)
private theorem b33_1 : CertifiedRow ⟨33, 35, 5, 1, 0, some 61⟩ := (PL ⟨33,35,5,1,0,some 61,128367,[],.affine⟩)
private theorem b33_2 : CertifiedRow ⟨33, 35, 6, 2, 0, some 61⟩ := (O2 33 35 6 2 0 61)
private theorem b33_3 : CertifiedRow ⟨33, 35, 7, 3, 0, some 58⟩ := (O2 33 35 7 3 0 58)
private theorem b33_4 : CertifiedRow ⟨33, 35, 8, 4, 0, some 56⟩ := (O2 33 35 8 4 0 56)
private theorem b33_5 : CertifiedRow ⟨33, 35, 9, 5, 0, some 52⟩ := (O2 33 35 9 5 0 52)
private theorem b33_6 : CertifiedRow ⟨33, 35, 10, 6, 0, some 35⟩ := (O2 33 35 10 6 0 35)
private theorem b36_1 : CertifiedRow ⟨36, 38, 8, 1, 0, some 61⟩ := (PL ⟨36,38,8,1,0,some 61,128367,[],.affine⟩)
private theorem b36_2 : CertifiedRow ⟨36, 38, 9, 2, 0, some 61⟩ := (O2 36 38 9 2 0 61)
private theorem b36_3 : CertifiedRow ⟨36, 38, 10, 3, 0, some 58⟩ := (O2 36 38 10 3 0 58)
private theorem b36_4 : CertifiedRow ⟨36, 38, 11, 4, 0, some 56⟩ := (O2 36 38 11 4 0 56)
private theorem b36_5 : CertifiedRow ⟨36, 38, 12, 5, 0, some 52⟩ := (O2 36 38 12 5 0 52)
private theorem b36_6 : CertifiedRow ⟨36, 38, 13, 6, 0, some 35⟩ := (O2 36 38 13 6 0 35)
private theorem b39_1 : CertifiedRow ⟨39, 40, 10, 1, 0, some 61⟩ := (PL ⟨39,40,10,1,0,some 61,128367,[],.affine⟩)
private theorem b39_2 : CertifiedRow ⟨39, 40, 11, 2, 0, some 61⟩ := (O2 39 40 11 2 0 61)
private theorem b39_3 : CertifiedRow ⟨39, 40, 12, 3, 0, some 58⟩ := (O2 39 40 12 3 0 58)
private theorem b39_4 : CertifiedRow ⟨39, 40, 13, 4, 0, some 56⟩ := (O2 39 40 13 4 0 56)
private theorem b39_5 : CertifiedRow ⟨39, 40, 14, 5, 0, some 52⟩ := (O2 39 40 14 5 0 52)
private theorem b39_6 : CertifiedRow ⟨39, 40, 15, 6, 0, some 35⟩ := (O2 39 40 15 6 0 35)
private theorem b41_1 : CertifiedRow ⟨41, 42, 12, 1, 0, some 61⟩ := (PL ⟨41,42,12,1,0,some 61,128367,[],.affine⟩)
private theorem b41_2 : CertifiedRow ⟨41, 42, 13, 2, 0, some 61⟩ := (O2 41 42 13 2 0 61)
private theorem b41_3 : CertifiedRow ⟨41, 42, 14, 3, 0, some 58⟩ := (O2 41 42 14 3 0 58)
private theorem b41_4 : CertifiedRow ⟨41, 42, 15, 4, 0, some 56⟩ := (O2 41 42 15 4 0 56)
private theorem b41_5 : CertifiedRow ⟨41, 42, 16, 5, 0, some 52⟩ := (O2 41 42 16 5 0 52)
private theorem b41_6 : CertifiedRow ⟨41, 42, 17, 6, 0, some 35⟩ := (O2 41 42 17 6 0 35)
private theorem b43_1 : CertifiedRow ⟨43, 44, 14, 1, 0, some 61⟩ := (PL ⟨43,44,14,1,0,some 61,128367,[],.affine⟩)
private theorem b43_2 : CertifiedRow ⟨43, 44, 15, 2, 0, some 61⟩ := (O2 43 44 15 2 0 61)
private theorem b43_3 : CertifiedRow ⟨43, 44, 16, 3, 0, some 58⟩ := (O2 43 44 16 3 0 58)
private theorem b43_4 : CertifiedRow ⟨43, 44, 17, 4, 0, some 56⟩ := (O2 43 44 17 4 0 56)
private theorem b43_5 : CertifiedRow ⟨43, 44, 18, 5, 0, some 52⟩ := (O2 43 44 18 5 0 52)
private theorem b43_6 : CertifiedRow ⟨43, 44, 19, 6, 0, some 35⟩ := (O2 43 44 19 6 0 35)
private theorem b45_1 : CertifiedRow ⟨45, 46, 16, 1, 0, some 61⟩ := (PL ⟨45,46,16,1,0,some 61,128367,[],.affine⟩)
private theorem b45_2 : CertifiedRow ⟨45, 46, 17, 2, 0, some 61⟩ := (O2 45 46 17 2 0 61)
private theorem b45_3 : CertifiedRow ⟨45, 46, 18, 3, 0, some 58⟩ := (O2 45 46 18 3 0 58)
private theorem b45_4 : CertifiedRow ⟨45, 46, 19, 4, 0, some 56⟩ := (O2 45 46 19 4 0 56)
private theorem b45_5 : CertifiedRow ⟨45, 46, 20, 5, 0, some 52⟩ := (O2 45 46 20 5 0 52)
private theorem b45_6 : CertifiedRow ⟨45, 46, 21, 6, 0, some 35⟩ := (O2 45 46 21 6 0 35)
private theorem b47_1 : CertifiedRow ⟨47, 47, 17, 1, 0, some 61⟩ := (PL ⟨47,47,17,1,0,some 61,128367,[],.affine⟩)
private theorem b47_2 : CertifiedRow ⟨47, 47, 18, 2, 0, some 61⟩ := (O2 47 47 18 2 0 61)
private theorem b47_3 : CertifiedRow ⟨47, 47, 19, 3, 0, some 58⟩ := (O2 47 47 19 3 0 58)
private theorem b47_4 : CertifiedRow ⟨47, 47, 20, 4, 0, some 56⟩ := (O2 47 47 20 4 0 56)
private theorem b47_5 : CertifiedRow ⟨47, 47, 21, 5, 0, some 52⟩ := (O2 47 47 21 5 0 52)
private theorem b47_6 : CertifiedRow ⟨47, 47, 22, 6, 0, some 35⟩ := (O2 47 47 22 6 0 35)
private theorem b48_1 : CertifiedRow ⟨48, 49, 19, 1, 0, some 61⟩ := (PL ⟨48,49,19,1,0,some 61,128367,[],.affine⟩)
private theorem b48_2 : CertifiedRow ⟨48, 49, 20, 2, 0, some 61⟩ := (O2 48 49 20 2 0 61)
private theorem b48_3 : CertifiedRow ⟨48, 49, 21, 3, 0, some 58⟩ := (O2 48 49 21 3 0 58)
private theorem b48_4 : CertifiedRow ⟨48, 49, 22, 4, 0, some 56⟩ := (O2 48 49 22 4 0 56)
private theorem b48_5 : CertifiedRow ⟨48, 49, 13, 5, 0, some 52⟩ := (O2 48 49 13 5 0 52)
private theorem b48_6 : CertifiedRow ⟨48, 49, 10, 6, 0, some 35⟩ := (O2 48 49 10 6 0 35)
private theorem b50_1 : CertifiedRow ⟨50, 51, 21, 1, 0, some 61⟩ := (PL ⟨50,51,21,1,0,some 61,128367,[],.affine⟩)
private theorem b50_2 : CertifiedRow ⟨50, 51, 22, 2, 0, some 61⟩ := (O2 50 51 22 2 0 61)
private theorem b50_3 : CertifiedRow ⟨50, 51, 23, 3, 0, some 58⟩ := (O2 50 51 23 3 0 58)
private theorem b50_4 : CertifiedRow ⟨50, 51, 15, 4, 0, some 56⟩ := (O2 50 51 15 4 0 56)
private theorem b50_5 : CertifiedRow ⟨50, 51, 12, 5, 0, some 52⟩ := (O2 50 51 12 5 0 52)
private theorem b50_6 : CertifiedRow ⟨50, 51, 10, 6, 0, some 35⟩ := (O2 50 51 10 6 0 35)
private theorem b52_1 : CertifiedRow ⟨52, 52, 22, 1, 0, some 61⟩ := (PL ⟨52,52,22,1,0,some 61,128367,[],.affine⟩)
private theorem b52_2 : CertifiedRow ⟨52, 52, 23, 2, 0, some 61⟩ := (O2 52 52 23 2 0 61)
private theorem b52_3 : CertifiedRow ⟨52, 52, 19, 3, 0, some 58⟩ := (O2 52 52 19 3 0 58)
private theorem b52_4 : CertifiedRow ⟨52, 52, 14, 4, 0, some 56⟩ := (O2 52 52 14 4 0 56)
private theorem b52_5 : CertifiedRow ⟨52, 52, 11, 5, 0, some 52⟩ := (O2 52 52 11 5 0 52)
private theorem b52_6 : CertifiedRow ⟨52, 52, 9, 6, 0, some 35⟩ := (O2 52 52 9 6 0 35)
private theorem b53_1 : CertifiedRow ⟨53, 53, 23, 1, 0, some 61⟩ := (PL ⟨53,53,23,1,0,some 61,128367,[],.affine⟩)
private theorem b53_2 : CertifiedRow ⟨53, 53, 24, 2, 0, some 61⟩ := (O2 53 53 24 2 0 61)
private theorem b53_3 : CertifiedRow ⟨53, 53, 18, 3, 0, some 58⟩ := (O2 53 53 18 3 0 58)
private theorem b53_4 : CertifiedRow ⟨53, 53, 13, 4, 0, some 56⟩ := (O2 53 53 13 4 0 56)
private theorem b53_5 : CertifiedRow ⟨53, 53, 11, 5, 0, some 52⟩ := (O2 53 53 11 5 0 52)
private theorem b53_6 : CertifiedRow ⟨53, 53, 9, 6, 0, some 35⟩ := (O2 53 53 9 6 0 35)
private theorem b54_1 : CertifiedRow ⟨54, 54, 24, 1, 0, some 61⟩ := (PL ⟨54,54,24,1,0,some 61,128367,[],.affine⟩)
private theorem b54_2 : CertifiedRow ⟨54, 54, 25, 2, 0, some 61⟩ := (O2 54 54 25 2 0 61)
private theorem b54_3 : CertifiedRow ⟨54, 54, 17, 3, 0, some 58⟩ := (O2 54 54 17 3 0 58)
private theorem b54_4 : CertifiedRow ⟨54, 54, 13, 4, 0, some 56⟩ := (O2 54 54 13 4 0 56)
private theorem b54_5 : CertifiedRow ⟨54, 54, 10, 5, 0, some 52⟩ := (O2 54 54 10 5 0 52)
private theorem b54_6 : CertifiedRow ⟨54, 54, 9, 6, 0, some 35⟩ := (O2 54 54 9 6 0 35)
private theorem b55_1 : CertifiedRow ⟨55, 55, 25, 1, 0, some 61⟩ := (PL ⟨55,55,25,1,0,some 61,128367,[],.affine⟩)
private theorem b55_2 : CertifiedRow ⟨55, 55, 26, 2, 0, some 61⟩ := (O2 55 55 26 2 0 61)
private theorem b55_3 : CertifiedRow ⟨55, 55, 16, 3, 0, some 58⟩ := (O2 55 55 16 3 0 58)
private theorem b55_4 : CertifiedRow ⟨55, 55, 13, 4, 0, some 56⟩ := (O2 55 55 13 4 0 56)
private theorem b55_5 : CertifiedRow ⟨55, 55, 10, 5, 0, some 52⟩ := (O2 55 55 10 5 0 52)
private theorem b55_6 : CertifiedRow ⟨55, 55, 8, 6, 0, some 35⟩ := (O2 55 55 8 6 0 35)
private theorem b56_1 : CertifiedRow ⟨56, 56, 26, 1, 0, some 61⟩ := (PL ⟨56,56,26,1,0,some 61,128367,[],.affine⟩)
private theorem b56_2 : CertifiedRow ⟨56, 56, 23, 2, 0, some 61⟩ := (O2 56 56 23 2 0 61)
private theorem b56_3 : CertifiedRow ⟨56, 56, 16, 3, 0, some 58⟩ := (O2 56 56 16 3 0 58)
private theorem b56_4 : CertifiedRow ⟨56, 56, 12, 4, 0, some 56⟩ := (O2 56 56 12 4 0 56)
private theorem b56_5 : CertifiedRow ⟨56, 56, 10, 5, 0, some 52⟩ := (O2 56 56 10 5 0 52)
private theorem b56_6 : CertifiedRow ⟨56, 56, 8, 6, 0, some 35⟩ := (O2 56 56 8 6 0 35)
private theorem b57_1 : CertifiedRow ⟨57, 57, 27, 1, 0, some 61⟩ := (PL ⟨57,57,27,1,0,some 61,128367,[],.affine⟩)
private theorem b57_2 : CertifiedRow ⟨57, 57, 21, 2, 0, some 61⟩ := (O2 57 57 21 2 0 61)
private theorem b57_3 : CertifiedRow ⟨57, 57, 15, 3, 0, some 58⟩ := (O2 57 57 15 3 0 58)
private theorem b57_4 : CertifiedRow ⟨57, 57, 12, 4, 0, some 56⟩ := (O2 57 57 12 4 0 56)
private theorem b57_5 : CertifiedRow ⟨57, 57, 10, 5, 0, some 52⟩ := (O2 57 57 10 5 0 52)
private theorem b57_6 : CertifiedRow ⟨57, 57, 8, 6, 0, some 35⟩ := (O2 57 57 8 6 0 35)
private theorem b58_1 : CertifiedRow ⟨58, 58, 28, 1, 0, some 61⟩ := (PL ⟨58,58,28,1,0,some 61,128367,[],.affine⟩)
private theorem b58_2 : CertifiedRow ⟨58, 58, 20, 2, 0, some 61⟩ := (O2 58 58 20 2 0 61)
private theorem b58_3 : CertifiedRow ⟨58, 58, 15, 3, 0, some 58⟩ := (O2 58 58 15 3 0 58)
private theorem b58_4 : CertifiedRow ⟨58, 58, 12, 4, 0, some 56⟩ := (O2 58 58 12 4 0 56)
private theorem b58_5 : CertifiedRow ⟨58, 58, 10, 5, 0, some 52⟩ := (O2 58 58 10 5 0 52)
private theorem b58_6 : CertifiedRow ⟨58, 58, 8, 6, 0, some 35⟩ := (O2 58 58 8 6 0 35)
private theorem b59_1 : CertifiedRow ⟨59, 59, 29, 1, 0, some 61⟩ := (PL ⟨59,59,29,1,0,some 61,128367,[],.affine⟩)
private theorem b59_2 : CertifiedRow ⟨59, 59, 19, 2, 0, some 61⟩ := (O2 59 59 19 2 0 61)
private theorem b59_3 : CertifiedRow ⟨59, 59, 15, 3, 0, some 58⟩ := (O2 59 59 15 3 0 58)
private theorem b59_4 : CertifiedRow ⟨59, 59, 12, 4, 0, some 56⟩ := (O2 59 59 12 4 0 56)
private theorem b59_5 : CertifiedRow ⟨59, 59, 9, 5, 0, some 52⟩ := (O2 59 59 9 5 0 52)
private theorem b59_6 : CertifiedRow ⟨59, 59, 8, 6, 0, some 35⟩ := (O2 59 59 8 6 0 35)
private theorem b60_1 : CertifiedRow ⟨60, 60, 30, 1, 0, some 61⟩ := (PL ⟨60,60,30,1,0,some 61,128367,[],.affine⟩)
private theorem b60_2 : CertifiedRow ⟨60, 60, 19, 2, 0, some 61⟩ := (O2 60 60 19 2 0 61)
private theorem b60_3 : CertifiedRow ⟨60, 60, 14, 3, 0, some 58⟩ := (O2 60 60 14 3 0 58)
private theorem b60_4 : CertifiedRow ⟨60, 60, 11, 4, 0, some 56⟩ := (O2 60 60 11 4 0 56)
private theorem b60_5 : CertifiedRow ⟨60, 60, 9, 5, 0, some 52⟩ := (O2 60 60 9 5 0 52)
private theorem b60_6 : CertifiedRow ⟨60, 60, 8, 6, 0, some 35⟩ := (O2 60 60 8 6 0 35)
private theorem b61_1 : CertifiedRow ⟨61, 61, 28, 1, 0, some 61⟩ := (PL ⟨61,61,28,1,0,some 61,128367,[],.affine⟩)
private theorem b61_2 : CertifiedRow ⟨61, 61, 18, 2, 0, some 61⟩ := (O2 61 61 18 2 0 61)
private theorem b61_3 : CertifiedRow ⟨61, 61, 14, 3, 0, some 58⟩ := (O2 61 61 14 3 0 58)
private theorem b61_4 : CertifiedRow ⟨61, 61, 11, 4, 0, some 56⟩ := (O2 61 61 11 4 0 56)
private theorem b61_5 : CertifiedRow ⟨61, 61, 9, 5, 0, some 52⟩ := (O2 61 61 9 5 0 52)
private theorem b61_6 : CertifiedRow ⟨61, 61, 8, 6, 0, some 35⟩ := (O2 61 61 8 6 0 35)
private theorem b62_1 : T 62 62 26 1 0 := (join (PL ⟨62,62,26,1,0,some 95,128367,[],.affine⟩) (L0 (e0:=62) (e1:=62) (c:=26) (a:=1) (s0:=96) Leaves.lbank_62_1_25_96 Leaves.lbank_62_1_25_96_ok 472522 18478 Leaves.lf_62_1_25_96))
private theorem b62_2 : T 62 62 18 2 0 := (join (O2 62 62 18 2 0 80) (join (PL ⟨62,62,18,2,81,some 89,256735,[],.surface⟩) (L0 (e0:=62) (e1:=62) (c:=18) (a:=2) (s0:=90) Leaves.lbank_62_2_16_90 Leaves.lbank_62_2_16_90_ok 475358 15642 Leaves.lf_62_2_16_90)))
private theorem b62_3 : T 62 62 14 3 0 := (join (O2 62 62 14 3 0 80) (join (PL ⟨62,62,14,3,81,some 95,385103,[],.marked⟩) (L0 (e0:=62) (e1:=62) (c:=14) (a:=3) (s0:=96) Leaves.lbank_62_3_11_96 Leaves.lbank_62_3_11_96_ok 474553 16447 Leaves.lf_62_3_11_96)))
private theorem b62_4 : T 62 62 11 4 0 := (join (O2 62 62 11 4 0 73) (join (PL ⟨62,62,11,4,74,some 95,513471,[],.marked⟩) (L0 (e0:=62) (e1:=62) (c:=11) (a:=4) (s0:=96) Leaves.lbank_62_4_7_96 Leaves.lbank_62_4_7_96_ok 474726 16274 Leaves.lf_62_4_7_96)))
private theorem b62_5 : T 62 62 9 5 0 := (join (O2 62 62 9 5 0 64) (join (PL ⟨62,62,9,5,65,some 95,641839,[],.marked⟩) (L0 (e0:=62) (e1:=62) (c:=9) (a:=5) (s0:=96) Leaves.lbank_62_5_4_96 Leaves.lbank_62_5_4_96_ok 474287 16713 Leaves.lf_62_5_4_96)))
private theorem b62_6 : T 62 62 7 6 0 := (join (O2 62 62 7 6 0 57) (join (PL ⟨62,62,7,6,58,some 101,770207,[],.marked⟩) (L0 (e0:=62) (e1:=62) (c:=7) (a:=6) (s0:=102) Leaves.lbank_62_6_1_102 Leaves.lbank_62_6_1_102_ok 471292 19708 Leaves.lf_62_6_1_102)))
private theorem b63_1 : T 63 63 25 1 0 := (join (PL ⟨63,63,25,1,0,some 89,128367,[],.affine⟩) (L0 (e0:=63) (e1:=63) (c:=25) (a:=1) (s0:=90) Leaves.lbank_63_1_24_90 Leaves.lbank_63_1_24_90_ok 474171 16829 Leaves.lf_63_1_24_90))
private theorem b63_2 : T 63 63 18 2 0 := (join (O2 63 63 18 2 0 80) (join (PL ⟨63,63,18,2,81,some 89,256735,[],.surface⟩) (L0 (e0:=63) (e1:=63) (c:=18) (a:=2) (s0:=90) Leaves.lbank_63_2_16_90 Leaves.lbank_63_2_16_90_ok 475345 15655 Leaves.lf_63_2_16_90)))
private theorem b63_3 : T 63 63 14 3 0 := (join (O2 63 63 14 3 0 80) (join (PL ⟨63,63,14,3,81,some 89,385103,[],.marked⟩) (L0 (e0:=63) (e1:=63) (c:=14) (a:=3) (s0:=90) Leaves.lbank_63_3_11_90 Leaves.lbank_63_3_11_90_ok 475737 15263 Leaves.lf_63_3_11_90)))
private theorem b63_4 : T 63 63 11 4 0 := (join (O2 63 63 11 4 0 73) (join (PL ⟨63,63,11,4,74,some 95,513471,[],.marked⟩) (L0 (e0:=63) (e1:=63) (c:=11) (a:=4) (s0:=96) Leaves.lbank_63_4_7_96 Leaves.lbank_63_4_7_96_ok 474866 16134 Leaves.lf_63_4_7_96)))
private theorem b63_5 : T 63 63 9 5 0 := (join (O2 63 63 9 5 0 64) (join (PL ⟨63,63,9,5,65,some 95,641839,[],.marked⟩) (L0 (e0:=63) (e1:=63) (c:=9) (a:=5) (s0:=96) Leaves.lbank_63_5_4_96 Leaves.lbank_63_5_4_96_ok 474358 16642 Leaves.lf_63_5_4_96)))
private theorem b63_6 : T 63 63 7 6 0 := (join (O2 63 63 7 6 0 57) (join (PL ⟨63,63,7,6,58,some 95,770207,[],.marked⟩) (L0 (e0:=63) (e1:=63) (c:=7) (a:=6) (s0:=96) Leaves.lbank_63_6_1_96 Leaves.lbank_63_6_1_96_ok 471248 19752 Leaves.lf_63_6_1_96)))
private theorem b64_1 : T 64 69 24 1 0 := (join (PL ⟨64,69,24,1,0,some 89,128367,[],.affine⟩) (L0 (e0:=64) (e1:=69) (c:=24) (a:=1) (s0:=90) Leaves.lbank_64_1_23_90 Leaves.lbank_64_1_23_90_ok 474599 16401 Leaves.lf_64_1_23_90))
private theorem b64_2 : T 64 69 17 2 0 := (join (O2 64 69 17 2 0 80) (join (PL ⟨64,69,17,2,81,some 89,256735,[],.surface⟩) (L0 (e0:=64) (e1:=69) (c:=17) (a:=2) (s0:=90) Leaves.lbank_64_2_15_90 Leaves.lbank_64_2_15_90_ok 475639 15361 Leaves.lf_64_2_15_90)))
private theorem b64_3 : T 64 69 13 3 0 := (join (O2 64 69 13 3 0 80) (join (PL ⟨64,69,13,3,81,some 89,385103,[],.surface⟩) (L0 (e0:=64) (e1:=69) (c:=13) (a:=3) (s0:=90) Leaves.lbank_64_3_10_90 Leaves.lbank_64_3_10_90_ok 475956 15044 Leaves.lf_64_3_10_90)))
private theorem b64_4 : T 64 69 11 4 0 := (join (O2 64 69 11 4 0 73) (join (PL ⟨64,69,11,4,74,some 89,513471,[],.surface⟩) (L0 (e0:=64) (e1:=69) (c:=11) (a:=4) (s0:=90) Leaves.lbank_64_4_7_90 Leaves.lbank_64_4_7_90_ok 476002 14998 Leaves.lf_64_4_7_90)))
private theorem b64_5 : T 64 69 9 5 0 := (join (O2 64 69 9 5 0 64) (join (PL ⟨64,69,9,5,65,some 84,641839,[],.surface⟩) (join (PL ⟨64,69,9,5,85,some 95,641839,[],.surface⟩) (L0 (e0:=64) (e1:=69) (c:=9) (a:=5) (s0:=96) Leaves.lbank_64_5_4_96 Leaves.lbank_64_5_4_96_ok 474389 16611 Leaves.lf_64_5_4_96))))
private theorem b64_6 : T 64 69 7 6 0 := (join (O2 64 69 7 6 0 57) (join (PL ⟨64,69,7,6,58,some 70,770207,[],.surface⟩) (join (PL ⟨64,69,7,6,71,some 84,770207,[],.surface⟩) (join (PL ⟨64,69,7,6,85,some 95,770207,[],.surface⟩) (L0 (e0:=64) (e1:=69) (c:=7) (a:=6) (s0:=96) Leaves.lbank_64_6_1_96 Leaves.lbank_64_6_1_96_ok 471302 19698 Leaves.lf_64_6_1_96)))))
private theorem b70_1 : T 70 74 21 1 0 := (join (PL ⟨70,74,21,1,0,some 77,128367,[],.affine⟩) (L0 (e0:=70) (e1:=74) (c:=21) (a:=1) (s0:=78) Leaves.lbank_70_1_20_78 Leaves.lbank_70_1_20_78_ok 478185 12815 Leaves.lf_70_1_20_78))
private theorem b70_2 : T 70 74 16 2 0 := (join (O2 70 74 16 2 0 80) (join (PL ⟨70,74,16,2,81,some 83,256735,[],.surface⟩) (L0 (e0:=70) (e1:=74) (c:=16) (a:=2) (s0:=84) Leaves.lbank_70_2_14_84 Leaves.lbank_70_2_14_84_ok 477553 13447 Leaves.lf_70_2_14_84)))
private theorem b70_3 : T 70 74 13 3 0 := (join (O2 70 74 13 3 0 80) (join (PL ⟨70,74,13,3,81,some 83,385103,[],.surface⟩) (L0 (e0:=70) (e1:=74) (c:=13) (a:=3) (s0:=84) Leaves.lbank_70_3_10_84 Leaves.lbank_70_3_10_84_ok 477616 13384 Leaves.lf_70_3_10_84)))
private theorem b70_4 : T 70 74 10 4 0 := (join (O2 70 74 10 4 0 73) (join (PL ⟨70,74,10,4,74,some 83,513471,[],.surface⟩) (L0 (e0:=70) (e1:=74) (c:=10) (a:=4) (s0:=84) Leaves.lbank_70_4_6_84 Leaves.lbank_70_4_6_84_ok 477007 13993 Leaves.lf_70_4_6_84)))
private theorem b70_5 : T 70 74 8 5 0 := (join (O2 70 74 8 5 0 64) (join (PL ⟨70,74,8,5,65,some 82,641839,[],.surface⟩) (join (PL ⟨70,74,8,5,83,some 83,641839,[],.surface⟩) (L0 (e0:=70) (e1:=74) (c:=8) (a:=5) (s0:=84) Leaves.lbank_70_5_3_84 Leaves.lbank_70_5_3_84_ok 475208 15792 Leaves.lf_70_5_3_84))))
private theorem b70_6 : T 70 74 7 6 0 := (join (O2 70 74 7 6 0 57) (join (PL ⟨70,74,7,6,58,some 73,770207,[],.surface⟩) (join (PL ⟨70,74,7,6,74,some 83,770207,[],.surface⟩) (L0 (e0:=70) (e1:=74) (c:=7) (a:=6) (s0:=84) Leaves.lbank_70_6_1_84 Leaves.lbank_70_6_1_84_ok 472392 18608 Leaves.lf_70_6_1_84))))
private theorem b75_1 : T 75 79 20 1 0 := (join (PL ⟨75,79,20,1,0,some 77,128367,[],.affine⟩) (L0 (e0:=75) (e1:=79) (c:=20) (a:=1) (s0:=78) Leaves.lbank_75_1_19_78 Leaves.lbank_75_1_19_78_ok 478881 12119 Leaves.lf_75_1_19_78))
private theorem b75_2 : T 75 79 15 2 0 := (join (O2 75 79 15 2 0 77) (L0 (e0:=75) (e1:=79) (c:=15) (a:=2) (s0:=78) Leaves.lbank_75_2_13_78 Leaves.lbank_75_2_13_78_ok 479075 11925 Leaves.lf_75_2_13_78))
private theorem b75_3 : T 75 79 12 3 0 := (join (O2 75 79 12 3 0 77) (L0 (e0:=75) (e1:=79) (c:=12) (a:=3) (s0:=78) Leaves.lbank_75_3_9_78 Leaves.lbank_75_3_9_78_ok 478537 12463 Leaves.lf_75_3_9_78))
private theorem b75_4 : T 75 79 10 4 0 := (join (O2 75 79 10 4 0 73) (join (PL ⟨75,79,10,4,74,some 83,513471,[],.surface⟩) (L0 (e0:=75) (e1:=79) (c:=10) (a:=4) (s0:=84) Leaves.lbank_75_4_6_84 Leaves.lbank_75_4_6_84_ok 477085 13915 Leaves.lf_75_4_6_84)))
private theorem b75_5 : T 75 79 8 5 0 := (join (O2 75 79 8 5 0 64) (join (PL ⟨75,79,8,5,65,some 83,641839,[],.surface⟩) (L0 (e0:=75) (e1:=79) (c:=8) (a:=5) (s0:=84) Leaves.lbank_75_5_3_84 Leaves.lbank_75_5_3_84_ok 475467 15533 Leaves.lf_75_5_3_84)))
private theorem b75_6 : T 75 79 6 6 0 := (join (O2 75 79 6 6 0 57) (join (PL ⟨75,79,6,6,58,some 72,770207,[],.surface⟩) (join (PL ⟨75,79,6,6,73,some 77,770207,[],.surface⟩) (L0 (e0:=75) (e1:=79) (c:=6) (a:=6) (s0:=78) Leaves.lbank_75_6_0_78 Leaves.lbank_75_6_0_78_ok 471948 19052 Leaves.lf_75_6_0_78))))
private theorem b80_1 : T 80 900 19 1 0 := (join (PL ⟨80,900,19,1,0,some 71,128367,[],.affine⟩) (L0 (e0:=80) (e1:=900) (c:=19) (a:=1) (s0:=72) Leaves.lbank_80_1_18_72 Leaves.lbank_80_1_18_72_ok 480373 10627 Leaves.lf_80_1_18_72))
private theorem b80_2 : T 80 900 15 2 0 := (join (O2 80 900 15 2 0 77) (L0 (e0:=80) (e1:=900) (c:=15) (a:=2) (s0:=78) Leaves.lbank_80_2_13_78 Leaves.lbank_80_2_13_78_ok 479457 11543 Leaves.lf_80_2_13_78))
private theorem b80_3 : T 80 900 12 3 0 := (join (O2 80 900 12 3 0 77) (L0 (e0:=80) (e1:=900) (c:=12) (a:=3) (s0:=78) Leaves.lbank_80_3_9_78 Leaves.lbank_80_3_9_78_ok 478631 12369 Leaves.lf_80_3_9_78))
private theorem b80_4 : T 80 900 9 4 0 := (join (O2 80 900 9 4 0 73) (join (PL ⟨80,900,9,4,74,some 77,513471,[os_4_4310, os_4_1117],.surface⟩) (L0 (e0:=80) (e1:=900) (c:=9) (a:=4) (s0:=78) Leaves.lbank_80_4_5_78 Leaves.lbank_80_4_5_78_ok 477511 13489 Leaves.lf_80_4_5_78)))
private theorem b80_5 : T 80 900 8 5 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=120) (join (O2 80 119 8 5 0 64) (join (PL ⟨80,119,8,5,65,some 77,641839,[],.surface⟩) (L0 (e0:=80) (e1:=119) (c:=8) (a:=5) (s0:=78) Leaves.lbank_80_5_3_78 Leaves.lbank_80_5_3_78_ok 475868 15132 Leaves.lf_80_5_3_78))) (join (O2 120 900 8 5 0 59) (L0 (e0:=120) (e1:=900) (c:=8) (a:=5) (s0:=60) Leaves.lbank_120_5_3_60 Leaves.lbank_120_5_3_60_ok 477332 13668 Leaves.lf_120_5_3_60)))
private theorem b80_6 : T 80 900 6 6 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=100) (join (O2 80 99 6 6 0 57) (join (PL ⟨80,99,6,6,58,some 69,770207,[],.surface⟩) (join (PL ⟨80,99,6,6,70,some 71,770207,[],.surface⟩) (L0 (e0:=80) (e1:=99) (c:=6) (a:=6) (s0:=72) Leaves.lbank_80_6_0_72 Leaves.lbank_80_6_0_72_ok 471922 19078 Leaves.lf_80_6_0_72)))) (join (O2 100 900 6 6 0 47) (L0 (e0:=100) (e1:=900) (c:=6) (a:=6) (s0:=48) Leaves.lbank_100_6_0_48 Leaves.lbank_100_6_0_48_ok 432304 58696 Leaves.lf_100_6_0_48)))
theorem catalogue : Catalogue book_58 mWidY_58 mDeg_58 where
  p31_1 := b31_1
  p31_2 := b31_2
  p31_3 := b31_3
  p31_4 := b31_4
  p31_5 := b31_5
  p31_6 := b31_6
  p33_1 := b33_1
  p33_2 := b33_2
  p33_3 := b33_3
  p33_4 := b33_4
  p33_5 := b33_5
  p33_6 := b33_6
  p36_1 := b36_1
  p36_2 := b36_2
  p36_3 := b36_3
  p36_4 := b36_4
  p36_5 := b36_5
  p36_6 := b36_6
  p39_1 := b39_1
  p39_2 := b39_2
  p39_3 := b39_3
  p39_4 := b39_4
  p39_5 := b39_5
  p39_6 := b39_6
  p41_1 := b41_1
  p41_2 := b41_2
  p41_3 := b41_3
  p41_4 := b41_4
  p41_5 := b41_5
  p41_6 := b41_6
  p43_1 := b43_1
  p43_2 := b43_2
  p43_3 := b43_3
  p43_4 := b43_4
  p43_5 := b43_5
  p43_6 := b43_6
  p45_1 := b45_1
  p45_2 := b45_2
  p45_3 := b45_3
  p45_4 := b45_4
  p45_5 := b45_5
  p45_6 := b45_6
  p47_1 := b47_1
  p47_2 := b47_2
  p47_3 := b47_3
  p47_4 := b47_4
  p47_5 := b47_5
  p47_6 := b47_6
  p48_1 := b48_1
  p48_2 := b48_2
  p48_3 := b48_3
  p48_4 := b48_4
  p48_5 := b48_5
  p48_6 := b48_6
  p50_1 := b50_1
  p50_2 := b50_2
  p50_3 := b50_3
  p50_4 := b50_4
  p50_5 := b50_5
  p50_6 := b50_6
  p52_1 := b52_1
  p52_2 := b52_2
  p52_3 := b52_3
  p52_4 := b52_4
  p52_5 := b52_5
  p52_6 := b52_6
  p53_1 := b53_1
  p53_2 := b53_2
  p53_3 := b53_3
  p53_4 := b53_4
  p53_5 := b53_5
  p53_6 := b53_6
  p54_1 := b54_1
  p54_2 := b54_2
  p54_3 := b54_3
  p54_4 := b54_4
  p54_5 := b54_5
  p54_6 := b54_6
  p55_1 := b55_1
  p55_2 := b55_2
  p55_3 := b55_3
  p55_4 := b55_4
  p55_5 := b55_5
  p55_6 := b55_6
  p56_1 := b56_1
  p56_2 := b56_2
  p56_3 := b56_3
  p56_4 := b56_4
  p56_5 := b56_5
  p56_6 := b56_6
  p57_1 := b57_1
  p57_2 := b57_2
  p57_3 := b57_3
  p57_4 := b57_4
  p57_5 := b57_5
  p57_6 := b57_6
  p58_1 := b58_1
  p58_2 := b58_2
  p58_3 := b58_3
  p58_4 := b58_4
  p58_5 := b58_5
  p58_6 := b58_6
  p59_1 := b59_1
  p59_2 := b59_2
  p59_3 := b59_3
  p59_4 := b59_4
  p59_5 := b59_5
  p59_6 := b59_6
  p60_1 := b60_1
  p60_2 := b60_2
  p60_3 := b60_3
  p60_4 := b60_4
  p60_5 := b60_5
  p60_6 := b60_6
  p61_1 := b61_1
  p61_2 := b61_2
  p61_3 := b61_3
  p61_4 := b61_4
  p61_5 := b61_5
  p61_6 := b61_6
  p62_1 := b62_1
  p62_2 := b62_2
  p62_3 := b62_3
  p62_4 := b62_4
  p62_5 := b62_5
  p62_6 := b62_6
  p63_1 := b63_1
  p63_2 := b63_2
  p63_3 := b63_3
  p63_4 := b63_4
  p63_5 := b63_5
  p63_6 := b63_6
  p64_1 := b64_1
  p64_2 := b64_2
  p64_3 := b64_3
  p64_4 := b64_4
  p64_5 := b64_5
  p64_6 := b64_6
  p70_1 := b70_1
  p70_2 := b70_2
  p70_3 := b70_3
  p70_4 := b70_4
  p70_5 := b70_5
  p70_6 := b70_6
  p75_1 := b75_1
  p75_2 := b75_2
  p75_3 := b75_3
  p75_4 := b75_4
  p75_5 := b75_5
  p75_6 := b75_6
  p80_1 := b80_1
  p80_2 := b80_2
  p80_3 := b80_3
  p80_4 := b80_4
  p80_5 := b80_5
  p80_6 := b80_6
end Book_58
end
end Koala6978.Mid80.Books


set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Koala6978.Mid80.Books
noncomputable section

open Finset Polynomial
open K1 (K I p)
open K1_14 (L Shape)
open K1_14_1 (PoleData CRTLift poleProduct MarkResidues)
open _root_.Lower6960 _root_.Research6969 Research6966
open Far6969RescueGeometry (Model Family)
open JointLedger (Book)
open Koala6978.Band78.PacketS2 (Packet)
open Koala6978.Band78.OrdinaryBoundsS2 (Source)
open Koala6978.Band78.OrdinaryCellS2 (Row)
open Koala6978.Band78.OrdinaryRouteS2 (Context Done Tail plain power_rect_bank join)
open Koala6978.Band78.OrdinaryCompleteS2 (pricesS2 count_small_s2)

open Koala6978.Mid80.OrdSources
open Koala6978.Mid80
open scoped Classical

def book_30 : Book := ⟨169239550079746863, 10383, 5000000000000, 1490000000000⟩
abbrev mWidY_30 : ℕ := 6090
abbrev mDeg_30 : ℕ := 900

namespace Book_30
local notation "CertifiedRow" => Done env 2401 2703 target book_30 mWidY_30 mDeg_30
private abbrev T := Tail env 2401 2703 target book_30 mWidY_30 mDeg_30
private theorem PL (b : Row env 2401 2703)
    (ok : b.check target book_30 mWidY_30 mDeg_30 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2703 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    CertifiedRow (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2703 2401 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2703 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2401) ≤ bk.shape.m * 179497 := by decide) (h7 : bk.shape.J < 131071 - 2703 := by decide)
    (h8 : bk.shape.m * 179497 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179497 := by decide) :
    CertifiedRow r :=
  power_rect_bank (env := env) (first := 2401) (last := 2703) (target := target) (m := book_30) (mWidY := mWidY_30) (g := mDeg_30) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 80 := by decide)
    (h5 : order2Check book_30 mWidY_30 mDeg_30 e0 c a s1 = true := by decide +kernel) :
    CertifiedRow ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_30) (mWidY := mWidY_30) (g := mDeg_30) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128368 - 1) loS shS)) 2703 2401 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128368 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2703 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2401) ≤ bk.shape.m * 179497 := by decide) (h7 : bk.shape.J < 131071 - 2703 := by decide)
    (h8 : bk.shape.m * 179497 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179497 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128368 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b31_1 : CertifiedRow ⟨31, 32, 2, 1, 0, some 61⟩ := (PL ⟨31,32,2,1,0,some 61,128367,[],.affine⟩)
private theorem b31_2 : CertifiedRow ⟨31, 32, 3, 2, 0, some 61⟩ := (O2 31 32 3 2 0 61)
private theorem b31_3 : CertifiedRow ⟨31, 32, 4, 3, 0, some 58⟩ := (O2 31 32 4 3 0 58)
private theorem b31_4 : CertifiedRow ⟨31, 32, 5, 4, 0, some 56⟩ := (O2 31 32 5 4 0 56)
private theorem b31_5 : CertifiedRow ⟨31, 32, 6, 5, 0, some 52⟩ := (O2 31 32 6 5 0 52)
private theorem b31_6 : CertifiedRow ⟨31, 32, 7, 6, 0, some 35⟩ := (O2 31 32 7 6 0 35)
private theorem b33_1 : CertifiedRow ⟨33, 35, 5, 1, 0, some 61⟩ := (PL ⟨33,35,5,1,0,some 61,128367,[],.affine⟩)
private theorem b33_2 : CertifiedRow ⟨33, 35, 6, 2, 0, some 61⟩ := (O2 33 35 6 2 0 61)
private theorem b33_3 : CertifiedRow ⟨33, 35, 7, 3, 0, some 58⟩ := (O2 33 35 7 3 0 58)
private theorem b33_4 : CertifiedRow ⟨33, 35, 8, 4, 0, some 56⟩ := (O2 33 35 8 4 0 56)
private theorem b33_5 : CertifiedRow ⟨33, 35, 9, 5, 0, some 52⟩ := (O2 33 35 9 5 0 52)
private theorem b33_6 : CertifiedRow ⟨33, 35, 10, 6, 0, some 35⟩ := (O2 33 35 10 6 0 35)
private theorem b36_1 : CertifiedRow ⟨36, 38, 8, 1, 0, some 61⟩ := (PL ⟨36,38,8,1,0,some 61,128367,[],.affine⟩)
private theorem b36_2 : CertifiedRow ⟨36, 38, 9, 2, 0, some 61⟩ := (O2 36 38 9 2 0 61)
private theorem b36_3 : CertifiedRow ⟨36, 38, 10, 3, 0, some 58⟩ := (O2 36 38 10 3 0 58)
private theorem b36_4 : CertifiedRow ⟨36, 38, 11, 4, 0, some 56⟩ := (O2 36 38 11 4 0 56)
private theorem b36_5 : CertifiedRow ⟨36, 38, 12, 5, 0, some 52⟩ := (O2 36 38 12 5 0 52)
private theorem b36_6 : CertifiedRow ⟨36, 38, 13, 6, 0, some 35⟩ := (O2 36 38 13 6 0 35)
private theorem b39_1 : CertifiedRow ⟨39, 40, 10, 1, 0, some 61⟩ := (PL ⟨39,40,10,1,0,some 61,128367,[],.affine⟩)
private theorem b39_2 : CertifiedRow ⟨39, 40, 11, 2, 0, some 61⟩ := (O2 39 40 11 2 0 61)
private theorem b39_3 : CertifiedRow ⟨39, 40, 12, 3, 0, some 58⟩ := (O2 39 40 12 3 0 58)
private theorem b39_4 : CertifiedRow ⟨39, 40, 13, 4, 0, some 56⟩ := (O2 39 40 13 4 0 56)
private theorem b39_5 : CertifiedRow ⟨39, 40, 14, 5, 0, some 52⟩ := (O2 39 40 14 5 0 52)
private theorem b39_6 : CertifiedRow ⟨39, 40, 15, 6, 0, some 35⟩ := (O2 39 40 15 6 0 35)
private theorem b41_1 : CertifiedRow ⟨41, 42, 12, 1, 0, some 61⟩ := (PL ⟨41,42,12,1,0,some 61,128367,[],.affine⟩)
private theorem b41_2 : CertifiedRow ⟨41, 42, 13, 2, 0, some 61⟩ := (O2 41 42 13 2 0 61)
private theorem b41_3 : CertifiedRow ⟨41, 42, 14, 3, 0, some 58⟩ := (O2 41 42 14 3 0 58)
private theorem b41_4 : CertifiedRow ⟨41, 42, 15, 4, 0, some 56⟩ := (O2 41 42 15 4 0 56)
private theorem b41_5 : CertifiedRow ⟨41, 42, 16, 5, 0, some 52⟩ := (O2 41 42 16 5 0 52)
private theorem b41_6 : CertifiedRow ⟨41, 42, 17, 6, 0, some 35⟩ := (O2 41 42 17 6 0 35)
private theorem b43_1 : CertifiedRow ⟨43, 44, 14, 1, 0, some 61⟩ := (PL ⟨43,44,14,1,0,some 61,128367,[],.affine⟩)
private theorem b43_2 : CertifiedRow ⟨43, 44, 15, 2, 0, some 61⟩ := (O2 43 44 15 2 0 61)
private theorem b43_3 : CertifiedRow ⟨43, 44, 16, 3, 0, some 58⟩ := (O2 43 44 16 3 0 58)
private theorem b43_4 : CertifiedRow ⟨43, 44, 17, 4, 0, some 56⟩ := (O2 43 44 17 4 0 56)
private theorem b43_5 : CertifiedRow ⟨43, 44, 18, 5, 0, some 52⟩ := (O2 43 44 18 5 0 52)
private theorem b43_6 : CertifiedRow ⟨43, 44, 19, 6, 0, some 35⟩ := (O2 43 44 19 6 0 35)
private theorem b45_1 : CertifiedRow ⟨45, 46, 16, 1, 0, some 61⟩ := (PL ⟨45,46,16,1,0,some 61,128367,[],.affine⟩)
private theorem b45_2 : CertifiedRow ⟨45, 46, 17, 2, 0, some 61⟩ := (O2 45 46 17 2 0 61)
private theorem b45_3 : CertifiedRow ⟨45, 46, 18, 3, 0, some 58⟩ := (O2 45 46 18 3 0 58)
private theorem b45_4 : CertifiedRow ⟨45, 46, 19, 4, 0, some 56⟩ := (O2 45 46 19 4 0 56)
private theorem b45_5 : CertifiedRow ⟨45, 46, 20, 5, 0, some 52⟩ := (O2 45 46 20 5 0 52)
private theorem b45_6 : CertifiedRow ⟨45, 46, 21, 6, 0, some 35⟩ := (O2 45 46 21 6 0 35)
private theorem b47_1 : CertifiedRow ⟨47, 47, 17, 1, 0, some 61⟩ := (PL ⟨47,47,17,1,0,some 61,128367,[],.affine⟩)
private theorem b47_2 : CertifiedRow ⟨47, 47, 18, 2, 0, some 61⟩ := (O2 47 47 18 2 0 61)
private theorem b47_3 : CertifiedRow ⟨47, 47, 19, 3, 0, some 58⟩ := (O2 47 47 19 3 0 58)
private theorem b47_4 : CertifiedRow ⟨47, 47, 20, 4, 0, some 56⟩ := (O2 47 47 20 4 0 56)
private theorem b47_5 : CertifiedRow ⟨47, 47, 21, 5, 0, some 52⟩ := (O2 47 47 21 5 0 52)
private theorem b47_6 : CertifiedRow ⟨47, 47, 22, 6, 0, some 35⟩ := (O2 47 47 22 6 0 35)
private theorem b48_1 : CertifiedRow ⟨48, 49, 19, 1, 0, some 61⟩ := (PL ⟨48,49,19,1,0,some 61,128367,[],.affine⟩)
private theorem b48_2 : CertifiedRow ⟨48, 49, 20, 2, 0, some 61⟩ := (O2 48 49 20 2 0 61)
private theorem b48_3 : CertifiedRow ⟨48, 49, 21, 3, 0, some 58⟩ := (O2 48 49 21 3 0 58)
private theorem b48_4 : CertifiedRow ⟨48, 49, 22, 4, 0, some 56⟩ := (O2 48 49 22 4 0 56)
private theorem b48_5 : CertifiedRow ⟨48, 49, 13, 5, 0, some 52⟩ := (O2 48 49 13 5 0 52)
private theorem b48_6 : CertifiedRow ⟨48, 49, 10, 6, 0, some 35⟩ := (O2 48 49 10 6 0 35)
private theorem b50_1 : CertifiedRow ⟨50, 51, 21, 1, 0, some 61⟩ := (PL ⟨50,51,21,1,0,some 61,128367,[],.affine⟩)
private theorem b50_2 : CertifiedRow ⟨50, 51, 22, 2, 0, some 61⟩ := (O2 50 51 22 2 0 61)
private theorem b50_3 : CertifiedRow ⟨50, 51, 23, 3, 0, some 58⟩ := (O2 50 51 23 3 0 58)
private theorem b50_4 : CertifiedRow ⟨50, 51, 15, 4, 0, some 56⟩ := (O2 50 51 15 4 0 56)
private theorem b50_5 : CertifiedRow ⟨50, 51, 12, 5, 0, some 52⟩ := (O2 50 51 12 5 0 52)
private theorem b50_6 : CertifiedRow ⟨50, 51, 10, 6, 0, some 35⟩ := (O2 50 51 10 6 0 35)
private theorem b52_1 : CertifiedRow ⟨52, 52, 22, 1, 0, some 61⟩ := (PL ⟨52,52,22,1,0,some 61,128367,[],.affine⟩)
private theorem b52_2 : CertifiedRow ⟨52, 52, 23, 2, 0, some 61⟩ := (O2 52 52 23 2 0 61)
private theorem b52_3 : CertifiedRow ⟨52, 52, 19, 3, 0, some 58⟩ := (O2 52 52 19 3 0 58)
private theorem b52_4 : CertifiedRow ⟨52, 52, 14, 4, 0, some 56⟩ := (O2 52 52 14 4 0 56)
private theorem b52_5 : CertifiedRow ⟨52, 52, 11, 5, 0, some 52⟩ := (O2 52 52 11 5 0 52)
private theorem b52_6 : CertifiedRow ⟨52, 52, 9, 6, 0, some 35⟩ := (O2 52 52 9 6 0 35)
private theorem b53_1 : CertifiedRow ⟨53, 53, 23, 1, 0, some 61⟩ := (PL ⟨53,53,23,1,0,some 61,128367,[],.affine⟩)
private theorem b53_2 : CertifiedRow ⟨53, 53, 24, 2, 0, some 61⟩ := (O2 53 53 24 2 0 61)
private theorem b53_3 : CertifiedRow ⟨53, 53, 18, 3, 0, some 58⟩ := (O2 53 53 18 3 0 58)
private theorem b53_4 : CertifiedRow ⟨53, 53, 13, 4, 0, some 56⟩ := (O2 53 53 13 4 0 56)
private theorem b53_5 : CertifiedRow ⟨53, 53, 11, 5, 0, some 52⟩ := (O2 53 53 11 5 0 52)
private theorem b53_6 : CertifiedRow ⟨53, 53, 9, 6, 0, some 35⟩ := (O2 53 53 9 6 0 35)
private theorem b54_1 : CertifiedRow ⟨54, 54, 24, 1, 0, some 61⟩ := (PL ⟨54,54,24,1,0,some 61,128367,[],.affine⟩)
private theorem b54_2 : CertifiedRow ⟨54, 54, 25, 2, 0, some 61⟩ := (O2 54 54 25 2 0 61)
private theorem b54_3 : CertifiedRow ⟨54, 54, 17, 3, 0, some 58⟩ := (O2 54 54 17 3 0 58)
private theorem b54_4 : CertifiedRow ⟨54, 54, 13, 4, 0, some 56⟩ := (O2 54 54 13 4 0 56)
private theorem b54_5 : CertifiedRow ⟨54, 54, 10, 5, 0, some 52⟩ := (O2 54 54 10 5 0 52)
private theorem b54_6 : CertifiedRow ⟨54, 54, 9, 6, 0, some 35⟩ := (O2 54 54 9 6 0 35)
private theorem b55_1 : CertifiedRow ⟨55, 55, 25, 1, 0, some 61⟩ := (PL ⟨55,55,25,1,0,some 61,128367,[],.affine⟩)
private theorem b55_2 : CertifiedRow ⟨55, 55, 26, 2, 0, some 61⟩ := (O2 55 55 26 2 0 61)
private theorem b55_3 : CertifiedRow ⟨55, 55, 16, 3, 0, some 58⟩ := (O2 55 55 16 3 0 58)
private theorem b55_4 : CertifiedRow ⟨55, 55, 13, 4, 0, some 56⟩ := (O2 55 55 13 4 0 56)
private theorem b55_5 : CertifiedRow ⟨55, 55, 10, 5, 0, some 52⟩ := (O2 55 55 10 5 0 52)
private theorem b55_6 : CertifiedRow ⟨55, 55, 8, 6, 0, some 35⟩ := (O2 55 55 8 6 0 35)
private theorem b56_1 : CertifiedRow ⟨56, 56, 26, 1, 0, some 61⟩ := (PL ⟨56,56,26,1,0,some 61,128367,[],.affine⟩)
private theorem b56_2 : CertifiedRow ⟨56, 56, 23, 2, 0, some 61⟩ := (O2 56 56 23 2 0 61)
private theorem b56_3 : CertifiedRow ⟨56, 56, 16, 3, 0, some 58⟩ := (O2 56 56 16 3 0 58)
private theorem b56_4 : CertifiedRow ⟨56, 56, 12, 4, 0, some 56⟩ := (O2 56 56 12 4 0 56)
private theorem b56_5 : CertifiedRow ⟨56, 56, 10, 5, 0, some 52⟩ := (O2 56 56 10 5 0 52)
private theorem b56_6 : CertifiedRow ⟨56, 56, 8, 6, 0, some 35⟩ := (O2 56 56 8 6 0 35)
private theorem b57_1 : CertifiedRow ⟨57, 57, 27, 1, 0, some 61⟩ := (PL ⟨57,57,27,1,0,some 61,128367,[],.affine⟩)
private theorem b57_2 : CertifiedRow ⟨57, 57, 21, 2, 0, some 61⟩ := (O2 57 57 21 2 0 61)
private theorem b57_3 : CertifiedRow ⟨57, 57, 15, 3, 0, some 58⟩ := (O2 57 57 15 3 0 58)
private theorem b57_4 : CertifiedRow ⟨57, 57, 12, 4, 0, some 56⟩ := (O2 57 57 12 4 0 56)
private theorem b57_5 : CertifiedRow ⟨57, 57, 10, 5, 0, some 52⟩ := (O2 57 57 10 5 0 52)
private theorem b57_6 : CertifiedRow ⟨57, 57, 8, 6, 0, some 35⟩ := (O2 57 57 8 6 0 35)
private theorem b58_1 : CertifiedRow ⟨58, 58, 28, 1, 0, some 61⟩ := (PL ⟨58,58,28,1,0,some 61,128367,[],.affine⟩)
private theorem b58_2 : CertifiedRow ⟨58, 58, 20, 2, 0, some 61⟩ := (O2 58 58 20 2 0 61)
private theorem b58_3 : CertifiedRow ⟨58, 58, 15, 3, 0, some 58⟩ := (O2 58 58 15 3 0 58)
private theorem b58_4 : CertifiedRow ⟨58, 58, 12, 4, 0, some 56⟩ := (O2 58 58 12 4 0 56)
private theorem b58_5 : CertifiedRow ⟨58, 58, 10, 5, 0, some 52⟩ := (O2 58 58 10 5 0 52)
private theorem b58_6 : CertifiedRow ⟨58, 58, 8, 6, 0, some 35⟩ := (O2 58 58 8 6 0 35)
private theorem b59_1 : CertifiedRow ⟨59, 59, 29, 1, 0, some 61⟩ := (PL ⟨59,59,29,1,0,some 61,128367,[],.affine⟩)
private theorem b59_2 : CertifiedRow ⟨59, 59, 19, 2, 0, some 61⟩ := (O2 59 59 19 2 0 61)
private theorem b59_3 : CertifiedRow ⟨59, 59, 15, 3, 0, some 58⟩ := (O2 59 59 15 3 0 58)
private theorem b59_4 : CertifiedRow ⟨59, 59, 12, 4, 0, some 56⟩ := (O2 59 59 12 4 0 56)
private theorem b59_5 : CertifiedRow ⟨59, 59, 9, 5, 0, some 52⟩ := (O2 59 59 9 5 0 52)
private theorem b59_6 : CertifiedRow ⟨59, 59, 8, 6, 0, some 35⟩ := (O2 59 59 8 6 0 35)
private theorem b60_1 : CertifiedRow ⟨60, 60, 30, 1, 0, some 61⟩ := (PL ⟨60,60,30,1,0,some 61,128367,[],.affine⟩)
private theorem b60_2 : CertifiedRow ⟨60, 60, 19, 2, 0, some 61⟩ := (O2 60 60 19 2 0 61)
private theorem b60_3 : CertifiedRow ⟨60, 60, 14, 3, 0, some 58⟩ := (O2 60 60 14 3 0 58)
private theorem b60_4 : CertifiedRow ⟨60, 60, 11, 4, 0, some 56⟩ := (O2 60 60 11 4 0 56)
private theorem b60_5 : CertifiedRow ⟨60, 60, 9, 5, 0, some 52⟩ := (O2 60 60 9 5 0 52)
private theorem b60_6 : CertifiedRow ⟨60, 60, 8, 6, 0, some 35⟩ := (O2 60 60 8 6 0 35)
private theorem b61_1 : CertifiedRow ⟨61, 61, 28, 1, 0, some 61⟩ := (PL ⟨61,61,28,1,0,some 61,128367,[],.affine⟩)
private theorem b61_2 : CertifiedRow ⟨61, 61, 18, 2, 0, some 61⟩ := (O2 61 61 18 2 0 61)
private theorem b61_3 : CertifiedRow ⟨61, 61, 14, 3, 0, some 58⟩ := (O2 61 61 14 3 0 58)
private theorem b61_4 : CertifiedRow ⟨61, 61, 11, 4, 0, some 56⟩ := (O2 61 61 11 4 0 56)
private theorem b61_5 : CertifiedRow ⟨61, 61, 9, 5, 0, some 52⟩ := (O2 61 61 9 5 0 52)
private theorem b61_6 : CertifiedRow ⟨61, 61, 8, 6, 0, some 35⟩ := (O2 61 61 8 6 0 35)
private theorem b62_1 : T 62 62 26 1 0 := (join (PL ⟨62,62,26,1,0,some 95,128367,[],.affine⟩) (L0 (e0:=62) (e1:=62) (c:=26) (a:=1) (s0:=96) Leaves.lbank_62_1_25_96 Leaves.lbank_62_1_25_96_ok 472522 18478 Leaves.lf_62_1_25_96))
private theorem b62_2 : T 62 62 18 2 0 := (join (O2 62 62 18 2 0 80) (join (PL ⟨62,62,18,2,81,some 89,256735,[],.surface⟩) (L0 (e0:=62) (e1:=62) (c:=18) (a:=2) (s0:=90) Leaves.lbank_62_2_16_90 Leaves.lbank_62_2_16_90_ok 475358 15642 Leaves.lf_62_2_16_90)))
private theorem b62_3 : T 62 62 14 3 0 := (join (O2 62 62 14 3 0 77) (join (PL ⟨62,62,14,3,78,some 95,385103,[],.marked⟩) (L0 (e0:=62) (e1:=62) (c:=14) (a:=3) (s0:=96) Leaves.lbank_62_3_11_96 Leaves.lbank_62_3_11_96_ok 474553 16447 Leaves.lf_62_3_11_96)))
private theorem b62_4 : T 62 62 11 4 0 := (join (O2 62 62 11 4 0 67) (join (PL ⟨62,62,11,4,68,some 95,513471,[],.marked⟩) (L0 (e0:=62) (e1:=62) (c:=11) (a:=4) (s0:=96) Leaves.lbank_62_4_7_96 Leaves.lbank_62_4_7_96_ok 474726 16274 Leaves.lf_62_4_7_96)))
private theorem b62_5 : T 62 62 9 5 0 := (join (O2 62 62 9 5 0 59) (join (PL ⟨62,62,9,5,60,some 95,641839,[],.marked⟩) (L0 (e0:=62) (e1:=62) (c:=9) (a:=5) (s0:=96) Leaves.lbank_62_5_4_96 Leaves.lbank_62_5_4_96_ok 474287 16713 Leaves.lf_62_5_4_96)))
private theorem b62_6 : T 62 62 7 6 0 := (join (O2 62 62 7 6 0 53) (join (PL ⟨62,62,7,6,54,some 101,770207,[],.marked⟩) (L0 (e0:=62) (e1:=62) (c:=7) (a:=6) (s0:=102) Leaves.lbank_62_6_1_102 Leaves.lbank_62_6_1_102_ok 471292 19708 Leaves.lf_62_6_1_102)))
private theorem b63_1 : T 63 63 25 1 0 := (join (PL ⟨63,63,25,1,0,some 89,128367,[],.affine⟩) (L0 (e0:=63) (e1:=63) (c:=25) (a:=1) (s0:=90) Leaves.lbank_63_1_24_90 Leaves.lbank_63_1_24_90_ok 474171 16829 Leaves.lf_63_1_24_90))
private theorem b63_2 : T 63 63 18 2 0 := (join (O2 63 63 18 2 0 80) (join (PL ⟨63,63,18,2,81,some 89,256735,[],.surface⟩) (L0 (e0:=63) (e1:=63) (c:=18) (a:=2) (s0:=90) Leaves.lbank_63_2_16_90 Leaves.lbank_63_2_16_90_ok 475345 15655 Leaves.lf_63_2_16_90)))
private theorem b63_3 : T 63 63 14 3 0 := (join (O2 63 63 14 3 0 77) (join (PL ⟨63,63,14,3,78,some 89,385103,[],.marked⟩) (L0 (e0:=63) (e1:=63) (c:=14) (a:=3) (s0:=90) Leaves.lbank_63_3_11_90 Leaves.lbank_63_3_11_90_ok 475737 15263 Leaves.lf_63_3_11_90)))
private theorem b63_4 : T 63 63 11 4 0 := (join (O2 63 63 11 4 0 67) (join (PL ⟨63,63,11,4,68,some 95,513471,[],.marked⟩) (L0 (e0:=63) (e1:=63) (c:=11) (a:=4) (s0:=96) Leaves.lbank_63_4_7_96 Leaves.lbank_63_4_7_96_ok 474866 16134 Leaves.lf_63_4_7_96)))
private theorem b63_5 : T 63 63 9 5 0 := (join (O2 63 63 9 5 0 59) (join (PL ⟨63,63,9,5,60,some 95,641839,[],.marked⟩) (L0 (e0:=63) (e1:=63) (c:=9) (a:=5) (s0:=96) Leaves.lbank_63_5_4_96 Leaves.lbank_63_5_4_96_ok 474358 16642 Leaves.lf_63_5_4_96)))
private theorem b63_6 : T 63 63 7 6 0 := (join (O2 63 63 7 6 0 53) (join (PL ⟨63,63,7,6,54,some 95,770207,[],.marked⟩) (L0 (e0:=63) (e1:=63) (c:=7) (a:=6) (s0:=96) Leaves.lbank_63_6_1_96 Leaves.lbank_63_6_1_96_ok 471248 19752 Leaves.lf_63_6_1_96)))
private theorem b64_1 : T 64 69 24 1 0 := (join (PL ⟨64,69,24,1,0,some 89,128367,[],.affine⟩) (L0 (e0:=64) (e1:=69) (c:=24) (a:=1) (s0:=90) Leaves.lbank_64_1_23_90 Leaves.lbank_64_1_23_90_ok 474599 16401 Leaves.lf_64_1_23_90))
private theorem b64_2 : T 64 69 17 2 0 := (join (O2 64 69 17 2 0 80) (join (PL ⟨64,69,17,2,81,some 89,256735,[],.surface⟩) (L0 (e0:=64) (e1:=69) (c:=17) (a:=2) (s0:=90) Leaves.lbank_64_2_15_90 Leaves.lbank_64_2_15_90_ok 475639 15361 Leaves.lf_64_2_15_90)))
private theorem b64_3 : T 64 69 13 3 0 := (join (O2 64 69 13 3 0 78) (join (PL ⟨64,69,13,3,79,some 89,385103,[],.surface⟩) (L0 (e0:=64) (e1:=69) (c:=13) (a:=3) (s0:=90) Leaves.lbank_64_3_10_90 Leaves.lbank_64_3_10_90_ok 475956 15044 Leaves.lf_64_3_10_90)))
private theorem b64_4 : T 64 69 11 4 0 := (join (O2 64 69 11 4 0 67) (join (PL ⟨64,69,11,4,68,some 79,513471,[],.surface⟩) (join (PL ⟨64,69,11,4,80,some 89,513471,[],.surface⟩) (L0 (e0:=64) (e1:=69) (c:=11) (a:=4) (s0:=90) Leaves.lbank_64_4_7_90 Leaves.lbank_64_4_7_90_ok 476002 14998 Leaves.lf_64_4_7_90))))
private theorem b64_5 : T 64 69 9 5 0 := (join (O2 64 69 9 5 0 59) (join (PL ⟨64,69,9,5,60,some 67,641839,[],.surface⟩) (join (PL ⟨64,69,9,5,68,some 76,641839,[],.surface⟩) (join (PL ⟨64,69,9,5,77,some 93,641839,[],.surface⟩) (join (PL ⟨64,69,9,5,94,some 95,641839,[],.surface⟩) (L0 (e0:=64) (e1:=69) (c:=9) (a:=5) (s0:=96) Leaves.lbank_64_5_4_96 Leaves.lbank_64_5_4_96_ok 474389 16611 Leaves.lf_64_5_4_96))))))
private theorem b64_6 : T 64 69 7 6 0 := (join (O2 64 69 7 6 0 53) (join (PL ⟨64,69,7,6,54,some 63,770207,[],.surface⟩) (join (PL ⟨64,69,7,6,64,some 74,770207,[],.surface⟩) (join (PL ⟨64,69,7,6,75,some 85,770207,[],.surface⟩) (join (PL ⟨64,69,7,6,86,some 95,770207,[],.surface⟩) (L0 (e0:=64) (e1:=69) (c:=7) (a:=6) (s0:=96) Leaves.lbank_64_6_1_96 Leaves.lbank_64_6_1_96_ok 471302 19698 Leaves.lf_64_6_1_96))))))
private theorem b70_1 : T 70 74 21 1 0 := (join (PL ⟨70,74,21,1,0,some 77,128367,[],.affine⟩) (L0 (e0:=70) (e1:=74) (c:=21) (a:=1) (s0:=78) Leaves.lbank_70_1_20_78 Leaves.lbank_70_1_20_78_ok 478185 12815 Leaves.lf_70_1_20_78))
private theorem b70_2 : T 70 74 16 2 0 := (join (O2 70 74 16 2 0 80) (join (PL ⟨70,74,16,2,81,some 83,256735,[],.surface⟩) (L0 (e0:=70) (e1:=74) (c:=16) (a:=2) (s0:=84) Leaves.lbank_70_2_14_84 Leaves.lbank_70_2_14_84_ok 477553 13447 Leaves.lf_70_2_14_84)))
private theorem b70_3 : T 70 74 13 3 0 := (join (O2 70 74 13 3 0 78) (join (PL ⟨70,74,13,3,79,some 83,385103,[],.surface⟩) (L0 (e0:=70) (e1:=74) (c:=13) (a:=3) (s0:=84) Leaves.lbank_70_3_10_84 Leaves.lbank_70_3_10_84_ok 477616 13384 Leaves.lf_70_3_10_84)))
private theorem b70_4 : T 70 74 10 4 0 := (join (O2 70 74 10 4 0 67) (join (PL ⟨70,74,10,4,68,some 77,513471,[],.surface⟩) (join (PL ⟨70,74,10,4,78,some 83,513471,[],.surface⟩) (L0 (e0:=70) (e1:=74) (c:=10) (a:=4) (s0:=84) Leaves.lbank_70_4_6_84 Leaves.lbank_70_4_6_84_ok 477007 13993 Leaves.lf_70_4_6_84))))
private theorem b70_5 : T 70 74 8 5 0 := (join (O2 70 74 8 5 0 59) (join (PL ⟨70,74,8,5,60,some 66,641839,[],.surface⟩) (join (PL ⟨70,74,8,5,67,some 74,641839,[],.surface⟩) (join (PL ⟨70,74,8,5,75,some 81,641839,[],.surface⟩) (join (PL ⟨70,74,8,5,82,some 83,641839,[],.surface⟩) (L0 (e0:=70) (e1:=74) (c:=8) (a:=5) (s0:=84) Leaves.lbank_70_5_3_84 Leaves.lbank_70_5_3_84_ok 475208 15792 Leaves.lf_70_5_3_84))))))
private theorem b70_6 : T 70 74 7 6 0 := (join (O2 70 74 7 6 0 53) (join (PL ⟨70,74,7,6,54,some 62,770207,[],.surface⟩) (join (PL ⟨70,74,7,6,63,some 72,770207,[],.surface⟩) (join (PL ⟨70,74,7,6,73,some 83,770207,[],.surface⟩) (L0 (e0:=70) (e1:=74) (c:=7) (a:=6) (s0:=84) Leaves.lbank_70_6_1_84 Leaves.lbank_70_6_1_84_ok 472392 18608 Leaves.lf_70_6_1_84)))))
private theorem b75_1 : T 75 79 20 1 0 := (join (PL ⟨75,79,20,1,0,some 77,128367,[],.affine⟩) (L0 (e0:=75) (e1:=79) (c:=20) (a:=1) (s0:=78) Leaves.lbank_75_1_19_78 Leaves.lbank_75_1_19_78_ok 478881 12119 Leaves.lf_75_1_19_78))
private theorem b75_2 : T 75 79 15 2 0 := (join (O2 75 79 15 2 0 77) (L0 (e0:=75) (e1:=79) (c:=15) (a:=2) (s0:=78) Leaves.lbank_75_2_13_78 Leaves.lbank_75_2_13_78_ok 479075 11925 Leaves.lf_75_2_13_78))
private theorem b75_3 : T 75 79 12 3 0 := (join (O2 75 79 12 3 0 77) (L0 (e0:=75) (e1:=79) (c:=12) (a:=3) (s0:=78) Leaves.lbank_75_3_9_78 Leaves.lbank_75_3_9_78_ok 478537 12463 Leaves.lf_75_3_9_78))
private theorem b75_4 : T 75 79 10 4 0 := (join (O2 75 79 10 4 0 67) (join (PL ⟨75,79,10,4,68,some 83,513471,[],.surface⟩) (L0 (e0:=75) (e1:=79) (c:=10) (a:=4) (s0:=84) Leaves.lbank_75_4_6_84 Leaves.lbank_75_4_6_84_ok 477085 13915 Leaves.lf_75_4_6_84)))
private theorem b75_5 : T 75 79 8 5 0 := (join (O2 75 79 8 5 0 59) (join (PL ⟨75,79,8,5,60,some 66,641839,[],.surface⟩) (join (PL ⟨75,79,8,5,67,some 83,641839,[],.surface⟩) (L0 (e0:=75) (e1:=79) (c:=8) (a:=5) (s0:=84) Leaves.lbank_75_5_3_84 Leaves.lbank_75_5_3_84_ok 475467 15533 Leaves.lf_75_5_3_84))))
private theorem b75_6 : T 75 79 6 6 0 := (join (O2 75 79 6 6 0 53) (join (PL ⟨75,79,6,6,54,some 61,770207,[],.surface⟩) (join (PL ⟨75,79,6,6,62,some 70,770207,[],.surface⟩) (join (PL ⟨75,79,6,6,71,some 77,770207,[],.surface⟩) (L0 (e0:=75) (e1:=79) (c:=6) (a:=6) (s0:=78) Leaves.lbank_75_6_0_78 Leaves.lbank_75_6_0_78_ok 471948 19052 Leaves.lf_75_6_0_78)))))
private theorem b80_1 : T 80 900 19 1 0 := (join (PL ⟨80,900,19,1,0,some 71,128367,[],.affine⟩) (L0 (e0:=80) (e1:=900) (c:=19) (a:=1) (s0:=72) Leaves.lbank_80_1_18_72 Leaves.lbank_80_1_18_72_ok 480373 10627 Leaves.lf_80_1_18_72))
private theorem b80_2 : T 80 900 15 2 0 := (join (O2 80 900 15 2 0 77) (L0 (e0:=80) (e1:=900) (c:=15) (a:=2) (s0:=78) Leaves.lbank_80_2_13_78 Leaves.lbank_80_2_13_78_ok 479457 11543 Leaves.lf_80_2_13_78))
private theorem b80_3 : T 80 900 12 3 0 := (join (O2 80 900 12 3 0 77) (L0 (e0:=80) (e1:=900) (c:=12) (a:=3) (s0:=78) Leaves.lbank_80_3_9_78 Leaves.lbank_80_3_9_78_ok 478631 12369 Leaves.lf_80_3_9_78))
private theorem b80_4 : T 80 900 9 4 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=105) (join (O2 80 104 9 4 0 67) (join (PL ⟨80,104,9,4,68,some 77,513471,[],.surface⟩) (L0 (e0:=80) (e1:=104) (c:=9) (a:=4) (s0:=78) Leaves.lbank_80_4_5_78 Leaves.lbank_80_4_5_78_ok 477511 13489 Leaves.lf_80_4_5_78))) (join (O2 105 900 9 4 0 65) (L0 (e0:=105) (e1:=900) (c:=9) (a:=4) (s0:=66) Leaves.lbank_105_4_5_66 Leaves.lbank_105_4_5_66_ok 478550 12450 Leaves.lf_105_4_5_66)))
private theorem b80_5 : T 80 900 8 5 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=90) (join (O2 80 89 8 5 0 59) (join (PL ⟨80,89,8,5,60,some 71,641839,[],.surface⟩) (join (PL ⟨80,89,8,5,72,some 77,641839,[],.surface⟩) (L0 (e0:=80) (e1:=89) (c:=8) (a:=5) (s0:=78) Leaves.lbank_80_5_3_78 Leaves.lbank_80_5_3_78_ok 475868 15132 Leaves.lf_80_5_3_78)))) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=120) (join (O2 90 119 8 5 0 59) (join (PL ⟨90,119,8,5,60,some 65,641839,[],.surface⟩) (join (PL ⟨90,119,8,5,66,some 71,641839,[],.surface⟩) (L0 (e0:=90) (e1:=119) (c:=8) (a:=5) (s0:=72) Leaves.lbank_90_5_3_72 Leaves.lbank_90_5_3_72_ok 476463 14537 Leaves.lf_90_5_3_72)))) (join (O2 120 900 8 5 0 59) (L0 (e0:=120) (e1:=900) (c:=8) (a:=5) (s0:=60) Leaves.lbank_120_5_3_60 Leaves.lbank_120_5_3_60_ok 477332 13668 Leaves.lf_120_5_3_60))))
private theorem b80_6 : T 80 900 6 6 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=100) (join (O2 80 99 6 6 0 53) (join (PL ⟨80,99,6,6,54,some 63,770207,[],.surface⟩) (join (PL ⟨80,99,6,6,64,some 71,770207,[],.surface⟩) (L0 (e0:=80) (e1:=99) (c:=6) (a:=6) (s0:=72) Leaves.lbank_80_6_0_72 Leaves.lbank_80_6_0_72_ok 471922 19078 Leaves.lf_80_6_0_72)))) (join (O2 100 900 6 6 0 47) (L0 (e0:=100) (e1:=900) (c:=6) (a:=6) (s0:=48) Leaves.lbank_100_6_0_48 Leaves.lbank_100_6_0_48_ok 432304 58696 Leaves.lf_100_6_0_48)))
theorem catalogue : Catalogue book_30 mWidY_30 mDeg_30 where
  p31_1 := b31_1
  p31_2 := b31_2
  p31_3 := b31_3
  p31_4 := b31_4
  p31_5 := b31_5
  p31_6 := b31_6
  p33_1 := b33_1
  p33_2 := b33_2
  p33_3 := b33_3
  p33_4 := b33_4
  p33_5 := b33_5
  p33_6 := b33_6
  p36_1 := b36_1
  p36_2 := b36_2
  p36_3 := b36_3
  p36_4 := b36_4
  p36_5 := b36_5
  p36_6 := b36_6
  p39_1 := b39_1
  p39_2 := b39_2
  p39_3 := b39_3
  p39_4 := b39_4
  p39_5 := b39_5
  p39_6 := b39_6
  p41_1 := b41_1
  p41_2 := b41_2
  p41_3 := b41_3
  p41_4 := b41_4
  p41_5 := b41_5
  p41_6 := b41_6
  p43_1 := b43_1
  p43_2 := b43_2
  p43_3 := b43_3
  p43_4 := b43_4
  p43_5 := b43_5
  p43_6 := b43_6
  p45_1 := b45_1
  p45_2 := b45_2
  p45_3 := b45_3
  p45_4 := b45_4
  p45_5 := b45_5
  p45_6 := b45_6
  p47_1 := b47_1
  p47_2 := b47_2
  p47_3 := b47_3
  p47_4 := b47_4
  p47_5 := b47_5
  p47_6 := b47_6
  p48_1 := b48_1
  p48_2 := b48_2
  p48_3 := b48_3
  p48_4 := b48_4
  p48_5 := b48_5
  p48_6 := b48_6
  p50_1 := b50_1
  p50_2 := b50_2
  p50_3 := b50_3
  p50_4 := b50_4
  p50_5 := b50_5
  p50_6 := b50_6
  p52_1 := b52_1
  p52_2 := b52_2
  p52_3 := b52_3
  p52_4 := b52_4
  p52_5 := b52_5
  p52_6 := b52_6
  p53_1 := b53_1
  p53_2 := b53_2
  p53_3 := b53_3
  p53_4 := b53_4
  p53_5 := b53_5
  p53_6 := b53_6
  p54_1 := b54_1
  p54_2 := b54_2
  p54_3 := b54_3
  p54_4 := b54_4
  p54_5 := b54_5
  p54_6 := b54_6
  p55_1 := b55_1
  p55_2 := b55_2
  p55_3 := b55_3
  p55_4 := b55_4
  p55_5 := b55_5
  p55_6 := b55_6
  p56_1 := b56_1
  p56_2 := b56_2
  p56_3 := b56_3
  p56_4 := b56_4
  p56_5 := b56_5
  p56_6 := b56_6
  p57_1 := b57_1
  p57_2 := b57_2
  p57_3 := b57_3
  p57_4 := b57_4
  p57_5 := b57_5
  p57_6 := b57_6
  p58_1 := b58_1
  p58_2 := b58_2
  p58_3 := b58_3
  p58_4 := b58_4
  p58_5 := b58_5
  p58_6 := b58_6
  p59_1 := b59_1
  p59_2 := b59_2
  p59_3 := b59_3
  p59_4 := b59_4
  p59_5 := b59_5
  p59_6 := b59_6
  p60_1 := b60_1
  p60_2 := b60_2
  p60_3 := b60_3
  p60_4 := b60_4
  p60_5 := b60_5
  p60_6 := b60_6
  p61_1 := b61_1
  p61_2 := b61_2
  p61_3 := b61_3
  p61_4 := b61_4
  p61_5 := b61_5
  p61_6 := b61_6
  p62_1 := b62_1
  p62_2 := b62_2
  p62_3 := b62_3
  p62_4 := b62_4
  p62_5 := b62_5
  p62_6 := b62_6
  p63_1 := b63_1
  p63_2 := b63_2
  p63_3 := b63_3
  p63_4 := b63_4
  p63_5 := b63_5
  p63_6 := b63_6
  p64_1 := b64_1
  p64_2 := b64_2
  p64_3 := b64_3
  p64_4 := b64_4
  p64_5 := b64_5
  p64_6 := b64_6
  p70_1 := b70_1
  p70_2 := b70_2
  p70_3 := b70_3
  p70_4 := b70_4
  p70_5 := b70_5
  p70_6 := b70_6
  p75_1 := b75_1
  p75_2 := b75_2
  p75_3 := b75_3
  p75_4 := b75_4
  p75_5 := b75_5
  p75_6 := b75_6
  p80_1 := b80_1
  p80_2 := b80_2
  p80_3 := b80_3
  p80_4 := b80_4
  p80_5 := b80_5
  p80_6 := b80_6
end Book_30
end
end Koala6978.Mid80.Books
set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Koala6978.Mid80.Books
noncomputable section

open Finset Polynomial
open K1 (K I p)
open K1_14 (L Shape)
open K1_14_1 (PoleData CRTLift poleProduct MarkResidues)
open _root_.Lower6960 _root_.Research6969 Research6966
open Far6969RescueGeometry (Model Family)
open JointLedger (Book)
open Koala6978.Band78.PacketS2 (Packet)
open Koala6978.Band78.OrdinaryBoundsS2 (Source)
open Koala6978.Band78.OrdinaryCellS2 (Row)
open Koala6978.Band78.OrdinaryRouteS2 (Context Done Tail plain power_rect_bank join)
open Koala6978.Band78.OrdinaryCompleteS2 (pricesS2 count_small_s2)

open Koala6978.Mid80.OrdSources
open Koala6978.Mid80
open scoped Classical

def book_72 : Book := ⟨138422552165821215, 12956, 5000000000000, 1490000000000⟩
abbrev mWidY_72 : ℕ := 8648
abbrev mDeg_72 : ℕ := 900

namespace Book_72
local notation "CertifiedRow" => Done env 2401 2703 target book_72 mWidY_72 mDeg_72
private abbrev T := Tail env 2401 2703 target book_72 mWidY_72 mDeg_72
private theorem PL (b : Row env 2401 2703)
    (ok : b.check target book_72 mWidY_72 mDeg_72 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2703 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    CertifiedRow (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2703 2401 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2703 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2401) ≤ bk.shape.m * 179497 := by decide) (h7 : bk.shape.J < 131071 - 2703 := by decide)
    (h8 : bk.shape.m * 179497 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179497 := by decide) :
    CertifiedRow r :=
  power_rect_bank (env := env) (first := 2401) (last := 2703) (target := target) (m := book_72) (mWidY := mWidY_72) (g := mDeg_72) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 80 := by decide)
    (h5 : order2Check book_72 mWidY_72 mDeg_72 e0 c a s1 = true := by decide +kernel) :
    CertifiedRow ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_72) (mWidY := mWidY_72) (g := mDeg_72) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128368 - 1) loS shS)) 2703 2401 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128368 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2703 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2401) ≤ bk.shape.m * 179497 := by decide) (h7 : bk.shape.J < 131071 - 2703 := by decide)
    (h8 : bk.shape.m * 179497 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179497 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128368 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b31_1 : CertifiedRow ⟨31, 32, 2, 1, 0, some 61⟩ := (PL ⟨31,32,2,1,0,some 61,128367,[],.affine⟩)
private theorem b31_2 : CertifiedRow ⟨31, 32, 3, 2, 0, some 61⟩ := (O2 31 32 3 2 0 61)
private theorem b31_3 : CertifiedRow ⟨31, 32, 4, 3, 0, some 58⟩ := (O2 31 32 4 3 0 58)
private theorem b31_4 : CertifiedRow ⟨31, 32, 5, 4, 0, some 56⟩ := (O2 31 32 5 4 0 56)
private theorem b31_5 : CertifiedRow ⟨31, 32, 6, 5, 0, some 52⟩ := (O2 31 32 6 5 0 52)
private theorem b31_6 : CertifiedRow ⟨31, 32, 7, 6, 0, some 35⟩ := (O2 31 32 7 6 0 35)
private theorem b33_1 : CertifiedRow ⟨33, 35, 5, 1, 0, some 61⟩ := (PL ⟨33,35,5,1,0,some 61,128367,[],.affine⟩)
private theorem b33_2 : CertifiedRow ⟨33, 35, 6, 2, 0, some 61⟩ := (O2 33 35 6 2 0 61)
private theorem b33_3 : CertifiedRow ⟨33, 35, 7, 3, 0, some 58⟩ := (O2 33 35 7 3 0 58)
private theorem b33_4 : CertifiedRow ⟨33, 35, 8, 4, 0, some 56⟩ := (O2 33 35 8 4 0 56)
private theorem b33_5 : CertifiedRow ⟨33, 35, 9, 5, 0, some 52⟩ := (O2 33 35 9 5 0 52)
private theorem b33_6 : CertifiedRow ⟨33, 35, 10, 6, 0, some 35⟩ := (O2 33 35 10 6 0 35)
private theorem b36_1 : CertifiedRow ⟨36, 38, 8, 1, 0, some 61⟩ := (PL ⟨36,38,8,1,0,some 61,128367,[],.affine⟩)
private theorem b36_2 : CertifiedRow ⟨36, 38, 9, 2, 0, some 61⟩ := (O2 36 38 9 2 0 61)
private theorem b36_3 : CertifiedRow ⟨36, 38, 10, 3, 0, some 58⟩ := (O2 36 38 10 3 0 58)
private theorem b36_4 : CertifiedRow ⟨36, 38, 11, 4, 0, some 56⟩ := (O2 36 38 11 4 0 56)
private theorem b36_5 : CertifiedRow ⟨36, 38, 12, 5, 0, some 52⟩ := (O2 36 38 12 5 0 52)
private theorem b36_6 : CertifiedRow ⟨36, 38, 13, 6, 0, some 35⟩ := (O2 36 38 13 6 0 35)
private theorem b39_1 : CertifiedRow ⟨39, 40, 10, 1, 0, some 61⟩ := (PL ⟨39,40,10,1,0,some 61,128367,[],.affine⟩)
private theorem b39_2 : CertifiedRow ⟨39, 40, 11, 2, 0, some 61⟩ := (O2 39 40 11 2 0 61)
private theorem b39_3 : CertifiedRow ⟨39, 40, 12, 3, 0, some 58⟩ := (O2 39 40 12 3 0 58)
private theorem b39_4 : CertifiedRow ⟨39, 40, 13, 4, 0, some 56⟩ := (O2 39 40 13 4 0 56)
private theorem b39_5 : CertifiedRow ⟨39, 40, 14, 5, 0, some 52⟩ := (O2 39 40 14 5 0 52)
private theorem b39_6 : CertifiedRow ⟨39, 40, 15, 6, 0, some 35⟩ := (O2 39 40 15 6 0 35)
private theorem b41_1 : CertifiedRow ⟨41, 42, 12, 1, 0, some 61⟩ := (PL ⟨41,42,12,1,0,some 61,128367,[],.affine⟩)
private theorem b41_2 : CertifiedRow ⟨41, 42, 13, 2, 0, some 61⟩ := (O2 41 42 13 2 0 61)
private theorem b41_3 : CertifiedRow ⟨41, 42, 14, 3, 0, some 58⟩ := (O2 41 42 14 3 0 58)
private theorem b41_4 : CertifiedRow ⟨41, 42, 15, 4, 0, some 56⟩ := (O2 41 42 15 4 0 56)
private theorem b41_5 : CertifiedRow ⟨41, 42, 16, 5, 0, some 52⟩ := (O2 41 42 16 5 0 52)
private theorem b41_6 : CertifiedRow ⟨41, 42, 17, 6, 0, some 35⟩ := (O2 41 42 17 6 0 35)
private theorem b43_1 : CertifiedRow ⟨43, 44, 14, 1, 0, some 61⟩ := (PL ⟨43,44,14,1,0,some 61,128367,[],.affine⟩)
private theorem b43_2 : CertifiedRow ⟨43, 44, 15, 2, 0, some 61⟩ := (O2 43 44 15 2 0 61)
private theorem b43_3 : CertifiedRow ⟨43, 44, 16, 3, 0, some 58⟩ := (O2 43 44 16 3 0 58)
private theorem b43_4 : CertifiedRow ⟨43, 44, 17, 4, 0, some 56⟩ := (O2 43 44 17 4 0 56)
private theorem b43_5 : CertifiedRow ⟨43, 44, 18, 5, 0, some 52⟩ := (O2 43 44 18 5 0 52)
private theorem b43_6 : CertifiedRow ⟨43, 44, 19, 6, 0, some 35⟩ := (O2 43 44 19 6 0 35)
private theorem b45_1 : CertifiedRow ⟨45, 46, 16, 1, 0, some 61⟩ := (PL ⟨45,46,16,1,0,some 61,128367,[],.affine⟩)
private theorem b45_2 : CertifiedRow ⟨45, 46, 17, 2, 0, some 61⟩ := (O2 45 46 17 2 0 61)
private theorem b45_3 : CertifiedRow ⟨45, 46, 18, 3, 0, some 58⟩ := (O2 45 46 18 3 0 58)
private theorem b45_4 : CertifiedRow ⟨45, 46, 19, 4, 0, some 56⟩ := (O2 45 46 19 4 0 56)
private theorem b45_5 : CertifiedRow ⟨45, 46, 20, 5, 0, some 52⟩ := (O2 45 46 20 5 0 52)
private theorem b45_6 : CertifiedRow ⟨45, 46, 21, 6, 0, some 35⟩ := (O2 45 46 21 6 0 35)
private theorem b47_1 : CertifiedRow ⟨47, 47, 17, 1, 0, some 61⟩ := (PL ⟨47,47,17,1,0,some 61,128367,[],.affine⟩)
private theorem b47_2 : CertifiedRow ⟨47, 47, 18, 2, 0, some 61⟩ := (O2 47 47 18 2 0 61)
private theorem b47_3 : CertifiedRow ⟨47, 47, 19, 3, 0, some 58⟩ := (O2 47 47 19 3 0 58)
private theorem b47_4 : CertifiedRow ⟨47, 47, 20, 4, 0, some 56⟩ := (O2 47 47 20 4 0 56)
private theorem b47_5 : CertifiedRow ⟨47, 47, 21, 5, 0, some 52⟩ := (O2 47 47 21 5 0 52)
private theorem b47_6 : CertifiedRow ⟨47, 47, 22, 6, 0, some 35⟩ := (O2 47 47 22 6 0 35)
private theorem b48_1 : CertifiedRow ⟨48, 49, 19, 1, 0, some 61⟩ := (PL ⟨48,49,19,1,0,some 61,128367,[],.affine⟩)
private theorem b48_2 : CertifiedRow ⟨48, 49, 20, 2, 0, some 61⟩ := (O2 48 49 20 2 0 61)
private theorem b48_3 : CertifiedRow ⟨48, 49, 21, 3, 0, some 58⟩ := (O2 48 49 21 3 0 58)
private theorem b48_4 : CertifiedRow ⟨48, 49, 22, 4, 0, some 56⟩ := (O2 48 49 22 4 0 56)
private theorem b48_5 : CertifiedRow ⟨48, 49, 13, 5, 0, some 52⟩ := (O2 48 49 13 5 0 52)
private theorem b48_6 : CertifiedRow ⟨48, 49, 10, 6, 0, some 35⟩ := (O2 48 49 10 6 0 35)
private theorem b50_1 : CertifiedRow ⟨50, 51, 21, 1, 0, some 61⟩ := (PL ⟨50,51,21,1,0,some 61,128367,[],.affine⟩)
private theorem b50_2 : CertifiedRow ⟨50, 51, 22, 2, 0, some 61⟩ := (O2 50 51 22 2 0 61)
private theorem b50_3 : CertifiedRow ⟨50, 51, 23, 3, 0, some 58⟩ := (O2 50 51 23 3 0 58)
private theorem b50_4 : CertifiedRow ⟨50, 51, 15, 4, 0, some 56⟩ := (O2 50 51 15 4 0 56)
private theorem b50_5 : CertifiedRow ⟨50, 51, 12, 5, 0, some 52⟩ := (O2 50 51 12 5 0 52)
private theorem b50_6 : CertifiedRow ⟨50, 51, 10, 6, 0, some 35⟩ := (O2 50 51 10 6 0 35)
private theorem b52_1 : CertifiedRow ⟨52, 52, 22, 1, 0, some 61⟩ := (PL ⟨52,52,22,1,0,some 61,128367,[],.affine⟩)
private theorem b52_2 : CertifiedRow ⟨52, 52, 23, 2, 0, some 61⟩ := (O2 52 52 23 2 0 61)
private theorem b52_3 : CertifiedRow ⟨52, 52, 19, 3, 0, some 58⟩ := (O2 52 52 19 3 0 58)
private theorem b52_4 : CertifiedRow ⟨52, 52, 14, 4, 0, some 56⟩ := (O2 52 52 14 4 0 56)
private theorem b52_5 : CertifiedRow ⟨52, 52, 11, 5, 0, some 52⟩ := (O2 52 52 11 5 0 52)
private theorem b52_6 : CertifiedRow ⟨52, 52, 9, 6, 0, some 35⟩ := (O2 52 52 9 6 0 35)
private theorem b53_1 : CertifiedRow ⟨53, 53, 23, 1, 0, some 61⟩ := (PL ⟨53,53,23,1,0,some 61,128367,[],.affine⟩)
private theorem b53_2 : CertifiedRow ⟨53, 53, 24, 2, 0, some 61⟩ := (O2 53 53 24 2 0 61)
private theorem b53_3 : CertifiedRow ⟨53, 53, 18, 3, 0, some 58⟩ := (O2 53 53 18 3 0 58)
private theorem b53_4 : CertifiedRow ⟨53, 53, 13, 4, 0, some 56⟩ := (O2 53 53 13 4 0 56)
private theorem b53_5 : CertifiedRow ⟨53, 53, 11, 5, 0, some 52⟩ := (O2 53 53 11 5 0 52)
private theorem b53_6 : CertifiedRow ⟨53, 53, 9, 6, 0, some 35⟩ := (O2 53 53 9 6 0 35)
private theorem b54_1 : CertifiedRow ⟨54, 54, 24, 1, 0, some 61⟩ := (PL ⟨54,54,24,1,0,some 61,128367,[],.affine⟩)
private theorem b54_2 : CertifiedRow ⟨54, 54, 25, 2, 0, some 61⟩ := (O2 54 54 25 2 0 61)
private theorem b54_3 : CertifiedRow ⟨54, 54, 17, 3, 0, some 58⟩ := (O2 54 54 17 3 0 58)
private theorem b54_4 : CertifiedRow ⟨54, 54, 13, 4, 0, some 56⟩ := (O2 54 54 13 4 0 56)
private theorem b54_5 : CertifiedRow ⟨54, 54, 10, 5, 0, some 52⟩ := (O2 54 54 10 5 0 52)
private theorem b54_6 : CertifiedRow ⟨54, 54, 9, 6, 0, some 35⟩ := (O2 54 54 9 6 0 35)
private theorem b55_1 : CertifiedRow ⟨55, 55, 25, 1, 0, some 61⟩ := (PL ⟨55,55,25,1,0,some 61,128367,[],.affine⟩)
private theorem b55_2 : CertifiedRow ⟨55, 55, 26, 2, 0, some 61⟩ := (O2 55 55 26 2 0 61)
private theorem b55_3 : CertifiedRow ⟨55, 55, 16, 3, 0, some 58⟩ := (O2 55 55 16 3 0 58)
private theorem b55_4 : CertifiedRow ⟨55, 55, 13, 4, 0, some 56⟩ := (O2 55 55 13 4 0 56)
private theorem b55_5 : CertifiedRow ⟨55, 55, 10, 5, 0, some 52⟩ := (O2 55 55 10 5 0 52)
private theorem b55_6 : CertifiedRow ⟨55, 55, 8, 6, 0, some 35⟩ := (O2 55 55 8 6 0 35)
private theorem b56_1 : CertifiedRow ⟨56, 56, 26, 1, 0, some 61⟩ := (PL ⟨56,56,26,1,0,some 61,128367,[],.affine⟩)
private theorem b56_2 : CertifiedRow ⟨56, 56, 23, 2, 0, some 61⟩ := (O2 56 56 23 2 0 61)
private theorem b56_3 : CertifiedRow ⟨56, 56, 16, 3, 0, some 58⟩ := (O2 56 56 16 3 0 58)
private theorem b56_4 : CertifiedRow ⟨56, 56, 12, 4, 0, some 56⟩ := (O2 56 56 12 4 0 56)
private theorem b56_5 : CertifiedRow ⟨56, 56, 10, 5, 0, some 52⟩ := (O2 56 56 10 5 0 52)
private theorem b56_6 : CertifiedRow ⟨56, 56, 8, 6, 0, some 35⟩ := (O2 56 56 8 6 0 35)
private theorem b57_1 : CertifiedRow ⟨57, 57, 27, 1, 0, some 61⟩ := (PL ⟨57,57,27,1,0,some 61,128367,[],.affine⟩)
private theorem b57_2 : CertifiedRow ⟨57, 57, 21, 2, 0, some 61⟩ := (O2 57 57 21 2 0 61)
private theorem b57_3 : CertifiedRow ⟨57, 57, 15, 3, 0, some 58⟩ := (O2 57 57 15 3 0 58)
private theorem b57_4 : CertifiedRow ⟨57, 57, 12, 4, 0, some 56⟩ := (O2 57 57 12 4 0 56)
private theorem b57_5 : CertifiedRow ⟨57, 57, 10, 5, 0, some 52⟩ := (O2 57 57 10 5 0 52)
private theorem b57_6 : CertifiedRow ⟨57, 57, 8, 6, 0, some 35⟩ := (O2 57 57 8 6 0 35)
private theorem b58_1 : CertifiedRow ⟨58, 58, 28, 1, 0, some 61⟩ := (PL ⟨58,58,28,1,0,some 61,128367,[],.affine⟩)
private theorem b58_2 : CertifiedRow ⟨58, 58, 20, 2, 0, some 61⟩ := (O2 58 58 20 2 0 61)
private theorem b58_3 : CertifiedRow ⟨58, 58, 15, 3, 0, some 58⟩ := (O2 58 58 15 3 0 58)
private theorem b58_4 : CertifiedRow ⟨58, 58, 12, 4, 0, some 56⟩ := (O2 58 58 12 4 0 56)
private theorem b58_5 : CertifiedRow ⟨58, 58, 10, 5, 0, some 52⟩ := (O2 58 58 10 5 0 52)
private theorem b58_6 : CertifiedRow ⟨58, 58, 8, 6, 0, some 35⟩ := (O2 58 58 8 6 0 35)
private theorem b59_1 : CertifiedRow ⟨59, 59, 29, 1, 0, some 61⟩ := (PL ⟨59,59,29,1,0,some 61,128367,[],.affine⟩)
private theorem b59_2 : CertifiedRow ⟨59, 59, 19, 2, 0, some 61⟩ := (O2 59 59 19 2 0 61)
private theorem b59_3 : CertifiedRow ⟨59, 59, 15, 3, 0, some 58⟩ := (O2 59 59 15 3 0 58)
private theorem b59_4 : CertifiedRow ⟨59, 59, 12, 4, 0, some 56⟩ := (O2 59 59 12 4 0 56)
private theorem b59_5 : CertifiedRow ⟨59, 59, 9, 5, 0, some 52⟩ := (O2 59 59 9 5 0 52)
private theorem b59_6 : CertifiedRow ⟨59, 59, 8, 6, 0, some 35⟩ := (O2 59 59 8 6 0 35)
private theorem b60_1 : CertifiedRow ⟨60, 60, 30, 1, 0, some 61⟩ := (PL ⟨60,60,30,1,0,some 61,128367,[],.affine⟩)
private theorem b60_2 : CertifiedRow ⟨60, 60, 19, 2, 0, some 61⟩ := (O2 60 60 19 2 0 61)
private theorem b60_3 : CertifiedRow ⟨60, 60, 14, 3, 0, some 58⟩ := (O2 60 60 14 3 0 58)
private theorem b60_4 : CertifiedRow ⟨60, 60, 11, 4, 0, some 56⟩ := (O2 60 60 11 4 0 56)
private theorem b60_5 : CertifiedRow ⟨60, 60, 9, 5, 0, some 52⟩ := (O2 60 60 9 5 0 52)
private theorem b60_6 : CertifiedRow ⟨60, 60, 8, 6, 0, some 35⟩ := (O2 60 60 8 6 0 35)
private theorem b61_1 : CertifiedRow ⟨61, 61, 28, 1, 0, some 61⟩ := (PL ⟨61,61,28,1,0,some 61,128367,[],.affine⟩)
private theorem b61_2 : CertifiedRow ⟨61, 61, 18, 2, 0, some 61⟩ := (O2 61 61 18 2 0 61)
private theorem b61_3 : CertifiedRow ⟨61, 61, 14, 3, 0, some 58⟩ := (O2 61 61 14 3 0 58)
private theorem b61_4 : CertifiedRow ⟨61, 61, 11, 4, 0, some 56⟩ := (O2 61 61 11 4 0 56)
private theorem b61_5 : CertifiedRow ⟨61, 61, 9, 5, 0, some 52⟩ := (O2 61 61 9 5 0 52)
private theorem b61_6 : CertifiedRow ⟨61, 61, 8, 6, 0, some 35⟩ := (O2 61 61 8 6 0 35)
private theorem b62_1 : T 62 62 26 1 0 := (join (PL ⟨62,62,26,1,0,some 95,128367,[],.affine⟩) (L0 (e0:=62) (e1:=62) (c:=26) (a:=1) (s0:=96) Leaves.lbank_62_1_25_96 Leaves.lbank_62_1_25_96_ok 472522 18478 Leaves.lf_62_1_25_96))
private theorem b62_2 : T 62 62 18 2 0 := (join (O2 62 62 18 2 0 80) (join (PL ⟨62,62,18,2,81,some 89,256735,[],.surface⟩) (L0 (e0:=62) (e1:=62) (c:=18) (a:=2) (s0:=90) Leaves.lbank_62_2_16_90 Leaves.lbank_62_2_16_90_ok 475358 15642 Leaves.lf_62_2_16_90)))
private theorem b62_3 : T 62 62 14 3 0 := (join (O2 62 62 14 3 0 80) (join (PL ⟨62,62,14,3,81,some 95,385103,[],.marked⟩) (L0 (e0:=62) (e1:=62) (c:=14) (a:=3) (s0:=96) Leaves.lbank_62_3_11_96 Leaves.lbank_62_3_11_96_ok 474553 16447 Leaves.lf_62_3_11_96)))
private theorem b62_4 : T 62 62 11 4 0 := (join (O2 62 62 11 4 0 78) (join (PL ⟨62,62,11,4,79,some 95,513471,[],.marked⟩) (L0 (e0:=62) (e1:=62) (c:=11) (a:=4) (s0:=96) Leaves.lbank_62_4_7_96 Leaves.lbank_62_4_7_96_ok 474726 16274 Leaves.lf_62_4_7_96)))
private theorem b62_5 : T 62 62 9 5 0 := (join (O2 62 62 9 5 0 68) (join (PL ⟨62,62,9,5,69,some 95,641839,[],.marked⟩) (L0 (e0:=62) (e1:=62) (c:=9) (a:=5) (s0:=96) Leaves.lbank_62_5_4_96 Leaves.lbank_62_5_4_96_ok 474287 16713 Leaves.lf_62_5_4_96)))
private theorem b62_6 : T 62 62 7 6 0 := (join (O2 62 62 7 6 0 61) (join (PL ⟨62,62,7,6,62,some 101,770207,[],.marked⟩) (L0 (e0:=62) (e1:=62) (c:=7) (a:=6) (s0:=102) Leaves.lbank_62_6_1_102 Leaves.lbank_62_6_1_102_ok 471292 19708 Leaves.lf_62_6_1_102)))
private theorem b63_1 : T 63 63 25 1 0 := (join (PL ⟨63,63,25,1,0,some 89,128367,[],.affine⟩) (L0 (e0:=63) (e1:=63) (c:=25) (a:=1) (s0:=90) Leaves.lbank_63_1_24_90 Leaves.lbank_63_1_24_90_ok 474171 16829 Leaves.lf_63_1_24_90))
private theorem b63_2 : T 63 63 18 2 0 := (join (O2 63 63 18 2 0 80) (join (PL ⟨63,63,18,2,81,some 89,256735,[],.surface⟩) (L0 (e0:=63) (e1:=63) (c:=18) (a:=2) (s0:=90) Leaves.lbank_63_2_16_90 Leaves.lbank_63_2_16_90_ok 475345 15655 Leaves.lf_63_2_16_90)))
private theorem b63_3 : T 63 63 14 3 0 := (join (O2 63 63 14 3 0 80) (join (PL ⟨63,63,14,3,81,some 89,385103,[],.marked⟩) (L0 (e0:=63) (e1:=63) (c:=14) (a:=3) (s0:=90) Leaves.lbank_63_3_11_90 Leaves.lbank_63_3_11_90_ok 475737 15263 Leaves.lf_63_3_11_90)))
private theorem b63_4 : T 63 63 11 4 0 := (join (O2 63 63 11 4 0 78) (join (PL ⟨63,63,11,4,79,some 95,513471,[],.marked⟩) (L0 (e0:=63) (e1:=63) (c:=11) (a:=4) (s0:=96) Leaves.lbank_63_4_7_96 Leaves.lbank_63_4_7_96_ok 474866 16134 Leaves.lf_63_4_7_96)))
private theorem b63_5 : T 63 63 9 5 0 := (join (O2 63 63 9 5 0 68) (join (PL ⟨63,63,9,5,69,some 95,641839,[],.marked⟩) (L0 (e0:=63) (e1:=63) (c:=9) (a:=5) (s0:=96) Leaves.lbank_63_5_4_96 Leaves.lbank_63_5_4_96_ok 474358 16642 Leaves.lf_63_5_4_96)))
private theorem b63_6 : T 63 63 7 6 0 := (join (O2 63 63 7 6 0 61) (join (PL ⟨63,63,7,6,62,some 95,770207,[],.marked⟩) (L0 (e0:=63) (e1:=63) (c:=7) (a:=6) (s0:=96) Leaves.lbank_63_6_1_96 Leaves.lbank_63_6_1_96_ok 471248 19752 Leaves.lf_63_6_1_96)))
private theorem b64_1 : T 64 69 24 1 0 := (join (PL ⟨64,69,24,1,0,some 89,128367,[],.affine⟩) (L0 (e0:=64) (e1:=69) (c:=24) (a:=1) (s0:=90) Leaves.lbank_64_1_23_90 Leaves.lbank_64_1_23_90_ok 474599 16401 Leaves.lf_64_1_23_90))
private theorem b64_2 : T 64 69 17 2 0 := (join (O2 64 69 17 2 0 80) (join (PL ⟨64,69,17,2,81,some 89,256735,[],.surface⟩) (L0 (e0:=64) (e1:=69) (c:=17) (a:=2) (s0:=90) Leaves.lbank_64_2_15_90 Leaves.lbank_64_2_15_90_ok 475639 15361 Leaves.lf_64_2_15_90)))
private theorem b64_3 : T 64 69 13 3 0 := (join (O2 64 69 13 3 0 80) (join (PL ⟨64,69,13,3,81,some 89,385103,[],.surface⟩) (L0 (e0:=64) (e1:=69) (c:=13) (a:=3) (s0:=90) Leaves.lbank_64_3_10_90 Leaves.lbank_64_3_10_90_ok 475956 15044 Leaves.lf_64_3_10_90)))
private theorem b64_4 : T 64 69 11 4 0 := (join (O2 64 69 11 4 0 78) (join (PL ⟨64,69,11,4,79,some 89,513471,[],.surface⟩) (L0 (e0:=64) (e1:=69) (c:=11) (a:=4) (s0:=90) Leaves.lbank_64_4_7_90 Leaves.lbank_64_4_7_90_ok 476002 14998 Leaves.lf_64_4_7_90)))
private theorem b64_5 : T 64 69 9 5 0 := (join (O2 64 69 9 5 0 68) (join (PL ⟨64,69,9,5,69,some 91,641839,[],.surface⟩) (join (PL ⟨64,69,9,5,92,some 95,641839,[],.surface⟩) (L0 (e0:=64) (e1:=69) (c:=9) (a:=5) (s0:=96) Leaves.lbank_64_5_4_96 Leaves.lbank_64_5_4_96_ok 474389 16611 Leaves.lf_64_5_4_96))))
private theorem b64_6 : T 64 69 7 6 0 := (join (O2 64 69 7 6 0 61) (join (PL ⟨64,69,7,6,62,some 82,770207,[],.surface⟩) (join (PL ⟨64,69,7,6,83,some 95,770207,[],.surface⟩) (L0 (e0:=64) (e1:=69) (c:=7) (a:=6) (s0:=96) Leaves.lbank_64_6_1_96 Leaves.lbank_64_6_1_96_ok 471302 19698 Leaves.lf_64_6_1_96))))
private theorem b70_1 : T 70 74 21 1 0 := (join (PL ⟨70,74,21,1,0,some 77,128367,[],.affine⟩) (L0 (e0:=70) (e1:=74) (c:=21) (a:=1) (s0:=78) Leaves.lbank_70_1_20_78 Leaves.lbank_70_1_20_78_ok 478185 12815 Leaves.lf_70_1_20_78))
private theorem b70_2 : T 70 74 16 2 0 := (join (O2 70 74 16 2 0 80) (join (PL ⟨70,74,16,2,81,some 83,256735,[],.surface⟩) (L0 (e0:=70) (e1:=74) (c:=16) (a:=2) (s0:=84) Leaves.lbank_70_2_14_84 Leaves.lbank_70_2_14_84_ok 477553 13447 Leaves.lf_70_2_14_84)))
private theorem b70_3 : T 70 74 13 3 0 := (join (O2 70 74 13 3 0 80) (join (PL ⟨70,74,13,3,81,some 83,385103,[],.surface⟩) (L0 (e0:=70) (e1:=74) (c:=13) (a:=3) (s0:=84) Leaves.lbank_70_3_10_84 Leaves.lbank_70_3_10_84_ok 477616 13384 Leaves.lf_70_3_10_84)))
private theorem b70_4 : T 70 74 10 4 0 := (join (O2 70 74 10 4 0 78) (join (PL ⟨70,74,10,4,79,some 83,513471,[],.surface⟩) (L0 (e0:=70) (e1:=74) (c:=10) (a:=4) (s0:=84) Leaves.lbank_70_4_6_84 Leaves.lbank_70_4_6_84_ok 477007 13993 Leaves.lf_70_4_6_84)))
private theorem b70_5 : T 70 74 8 5 0 := (join (O2 70 74 8 5 0 68) (join (PL ⟨70,74,8,5,69,some 83,641839,[],.surface⟩) (L0 (e0:=70) (e1:=74) (c:=8) (a:=5) (s0:=84) Leaves.lbank_70_5_3_84 Leaves.lbank_70_5_3_84_ok 475208 15792 Leaves.lf_70_5_3_84)))
private theorem b70_6 : T 70 74 7 6 0 := (join (O2 70 74 7 6 0 61) (join (PL ⟨70,74,7,6,62,some 83,770207,[],.surface⟩) (L0 (e0:=70) (e1:=74) (c:=7) (a:=6) (s0:=84) Leaves.lbank_70_6_1_84 Leaves.lbank_70_6_1_84_ok 472392 18608 Leaves.lf_70_6_1_84)))
private theorem b75_1 : T 75 79 20 1 0 := (join (PL ⟨75,79,20,1,0,some 77,128367,[],.affine⟩) (L0 (e0:=75) (e1:=79) (c:=20) (a:=1) (s0:=78) Leaves.lbank_75_1_19_78 Leaves.lbank_75_1_19_78_ok 478881 12119 Leaves.lf_75_1_19_78))
private theorem b75_2 : T 75 79 15 2 0 := (join (O2 75 79 15 2 0 77) (L0 (e0:=75) (e1:=79) (c:=15) (a:=2) (s0:=78) Leaves.lbank_75_2_13_78 Leaves.lbank_75_2_13_78_ok 479075 11925 Leaves.lf_75_2_13_78))
private theorem b75_3 : T 75 79 12 3 0 := (join (O2 75 79 12 3 0 77) (L0 (e0:=75) (e1:=79) (c:=12) (a:=3) (s0:=78) Leaves.lbank_75_3_9_78 Leaves.lbank_75_3_9_78_ok 478537 12463 Leaves.lf_75_3_9_78))
private theorem b75_4 : T 75 79 10 4 0 := (join (O2 75 79 10 4 0 78) (join (PL ⟨75,79,10,4,79,some 83,513471,[],.surface⟩) (L0 (e0:=75) (e1:=79) (c:=10) (a:=4) (s0:=84) Leaves.lbank_75_4_6_84 Leaves.lbank_75_4_6_84_ok 477085 13915 Leaves.lf_75_4_6_84)))
private theorem b75_5 : T 75 79 8 5 0 := (join (O2 75 79 8 5 0 68) (join (PL ⟨75,79,8,5,69,some 83,641839,[],.surface⟩) (L0 (e0:=75) (e1:=79) (c:=8) (a:=5) (s0:=84) Leaves.lbank_75_5_3_84 Leaves.lbank_75_5_3_84_ok 475467 15533 Leaves.lf_75_5_3_84)))
private theorem b75_6 : T 75 79 6 6 0 := (join (O2 75 79 6 6 0 61) (join (PL ⟨75,79,6,6,62,some 77,770207,[],.surface⟩) (L0 (e0:=75) (e1:=79) (c:=6) (a:=6) (s0:=78) Leaves.lbank_75_6_0_78 Leaves.lbank_75_6_0_78_ok 471948 19052 Leaves.lf_75_6_0_78)))
private theorem b80_1 : T 80 900 19 1 0 := (join (PL ⟨80,900,19,1,0,some 71,128367,[],.affine⟩) (L0 (e0:=80) (e1:=900) (c:=19) (a:=1) (s0:=72) Leaves.lbank_80_1_18_72 Leaves.lbank_80_1_18_72_ok 480373 10627 Leaves.lf_80_1_18_72))
private theorem b80_2 : T 80 900 15 2 0 := (join (O2 80 900 15 2 0 77) (L0 (e0:=80) (e1:=900) (c:=15) (a:=2) (s0:=78) Leaves.lbank_80_2_13_78 Leaves.lbank_80_2_13_78_ok 479457 11543 Leaves.lf_80_2_13_78))
private theorem b80_3 : T 80 900 12 3 0 := (join (O2 80 900 12 3 0 77) (L0 (e0:=80) (e1:=900) (c:=12) (a:=3) (s0:=78) Leaves.lbank_80_3_9_78 Leaves.lbank_80_3_9_78_ok 478631 12369 Leaves.lf_80_3_9_78))
private theorem b80_4 : T 80 900 9 4 0 := (join (O2 80 900 9 4 0 77) (L0 (e0:=80) (e1:=900) (c:=9) (a:=4) (s0:=78) Leaves.lbank_80_4_5_78 Leaves.lbank_80_4_5_78_ok 477511 13489 Leaves.lf_80_4_5_78))
private theorem b80_5 : T 80 900 8 5 0 := (join (O2 80 900 8 5 0 68) (join (PL ⟨80,900,8,5,69,some 75,641839,[os_5_1062, os_5_5933],.surface⟩) (join (PL ⟨80,900,8,5,76,some 77,641839,[],.excluded⟩) (L0 (e0:=80) (e1:=900) (c:=8) (a:=5) (s0:=78) Leaves.lbank_80_5_3_78 Leaves.lbank_80_5_3_78_ok 475868 15132 Leaves.lf_80_5_3_78))))
private theorem b80_6 : T 80 900 6 6 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=90) (join (O2 80 89 6 6 0 61) (join (PL ⟨80,89,6,6,62,some 71,770207,[],.surface⟩) (L0 (e0:=80) (e1:=89) (c:=6) (a:=6) (s0:=72) Leaves.lbank_80_6_0_72 Leaves.lbank_80_6_0_72_ok 471922 19078 Leaves.lf_80_6_0_72))) (join (O2 90 900 6 6 0 59) (L0 (e0:=90) (e1:=900) (c:=6) (a:=6) (s0:=60) Leaves.lbank_90_6_0_60 Leaves.lbank_90_6_0_60_ok 439510 51490 Leaves.lf_90_6_0_60)))
theorem catalogue : Catalogue book_72 mWidY_72 mDeg_72 where
  p31_1 := b31_1
  p31_2 := b31_2
  p31_3 := b31_3
  p31_4 := b31_4
  p31_5 := b31_5
  p31_6 := b31_6
  p33_1 := b33_1
  p33_2 := b33_2
  p33_3 := b33_3
  p33_4 := b33_4
  p33_5 := b33_5
  p33_6 := b33_6
  p36_1 := b36_1
  p36_2 := b36_2
  p36_3 := b36_3
  p36_4 := b36_4
  p36_5 := b36_5
  p36_6 := b36_6
  p39_1 := b39_1
  p39_2 := b39_2
  p39_3 := b39_3
  p39_4 := b39_4
  p39_5 := b39_5
  p39_6 := b39_6
  p41_1 := b41_1
  p41_2 := b41_2
  p41_3 := b41_3
  p41_4 := b41_4
  p41_5 := b41_5
  p41_6 := b41_6
  p43_1 := b43_1
  p43_2 := b43_2
  p43_3 := b43_3
  p43_4 := b43_4
  p43_5 := b43_5
  p43_6 := b43_6
  p45_1 := b45_1
  p45_2 := b45_2
  p45_3 := b45_3
  p45_4 := b45_4
  p45_5 := b45_5
  p45_6 := b45_6
  p47_1 := b47_1
  p47_2 := b47_2
  p47_3 := b47_3
  p47_4 := b47_4
  p47_5 := b47_5
  p47_6 := b47_6
  p48_1 := b48_1
  p48_2 := b48_2
  p48_3 := b48_3
  p48_4 := b48_4
  p48_5 := b48_5
  p48_6 := b48_6
  p50_1 := b50_1
  p50_2 := b50_2
  p50_3 := b50_3
  p50_4 := b50_4
  p50_5 := b50_5
  p50_6 := b50_6
  p52_1 := b52_1
  p52_2 := b52_2
  p52_3 := b52_3
  p52_4 := b52_4
  p52_5 := b52_5
  p52_6 := b52_6
  p53_1 := b53_1
  p53_2 := b53_2
  p53_3 := b53_3
  p53_4 := b53_4
  p53_5 := b53_5
  p53_6 := b53_6
  p54_1 := b54_1
  p54_2 := b54_2
  p54_3 := b54_3
  p54_4 := b54_4
  p54_5 := b54_5
  p54_6 := b54_6
  p55_1 := b55_1
  p55_2 := b55_2
  p55_3 := b55_3
  p55_4 := b55_4
  p55_5 := b55_5
  p55_6 := b55_6
  p56_1 := b56_1
  p56_2 := b56_2
  p56_3 := b56_3
  p56_4 := b56_4
  p56_5 := b56_5
  p56_6 := b56_6
  p57_1 := b57_1
  p57_2 := b57_2
  p57_3 := b57_3
  p57_4 := b57_4
  p57_5 := b57_5
  p57_6 := b57_6
  p58_1 := b58_1
  p58_2 := b58_2
  p58_3 := b58_3
  p58_4 := b58_4
  p58_5 := b58_5
  p58_6 := b58_6
  p59_1 := b59_1
  p59_2 := b59_2
  p59_3 := b59_3
  p59_4 := b59_4
  p59_5 := b59_5
  p59_6 := b59_6
  p60_1 := b60_1
  p60_2 := b60_2
  p60_3 := b60_3
  p60_4 := b60_4
  p60_5 := b60_5
  p60_6 := b60_6
  p61_1 := b61_1
  p61_2 := b61_2
  p61_3 := b61_3
  p61_4 := b61_4
  p61_5 := b61_5
  p61_6 := b61_6
  p62_1 := b62_1
  p62_2 := b62_2
  p62_3 := b62_3
  p62_4 := b62_4
  p62_5 := b62_5
  p62_6 := b62_6
  p63_1 := b63_1
  p63_2 := b63_2
  p63_3 := b63_3
  p63_4 := b63_4
  p63_5 := b63_5
  p63_6 := b63_6
  p64_1 := b64_1
  p64_2 := b64_2
  p64_3 := b64_3
  p64_4 := b64_4
  p64_5 := b64_5
  p64_6 := b64_6
  p70_1 := b70_1
  p70_2 := b70_2
  p70_3 := b70_3
  p70_4 := b70_4
  p70_5 := b70_5
  p70_6 := b70_6
  p75_1 := b75_1
  p75_2 := b75_2
  p75_3 := b75_3
  p75_4 := b75_4
  p75_5 := b75_5
  p75_6 := b75_6
  p80_1 := b80_1
  p80_2 := b80_2
  p80_3 := b80_3
  p80_4 := b80_4
  p80_5 := b80_5
  p80_6 := b80_6
end Book_72
end
end Koala6978.Mid80.Books


set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Koala6978.Mid80.Books
noncomputable section

open Finset Polynomial
open K1 (K I p)
open K1_14 (L Shape)
open K1_14_1 (PoleData CRTLift poleProduct MarkResidues)
open _root_.Lower6960 _root_.Research6969 Research6966
open Far6969RescueGeometry (Model Family)
open JointLedger (Book)
open Koala6978.Band78.PacketS2 (Packet)
open Koala6978.Band78.OrdinaryBoundsS2 (Source)
open Koala6978.Band78.OrdinaryCellS2 (Row)
open Koala6978.Band78.OrdinaryRouteS2 (Context Done Tail plain power_rect_bank join)
open Koala6978.Band78.OrdinaryCompleteS2 (pricesS2 count_small_s2)

open Koala6978.Mid80.OrdSources
open Koala6978.Mid80
open scoped Classical

def book_40 : Book := ⟨165799761777435957, 8482, 5000000000000, 1490000000000⟩
abbrev mWidY_40 : ℕ := 6774
abbrev mDeg_40 : ℕ := 900

namespace Book_40
local notation "CertifiedRow" => Done env 2401 2703 target book_40 mWidY_40 mDeg_40
private abbrev T := Tail env 2401 2703 target book_40 mWidY_40 mDeg_40
private theorem PL (b : Row env 2401 2703)
    (ok : b.check target book_40 mWidY_40 mDeg_40 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2703 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    CertifiedRow (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2703 2401 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2703 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2401) ≤ bk.shape.m * 179497 := by decide) (h7 : bk.shape.J < 131071 - 2703 := by decide)
    (h8 : bk.shape.m * 179497 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179497 := by decide) :
    CertifiedRow r :=
  power_rect_bank (env := env) (first := 2401) (last := 2703) (target := target) (m := book_40) (mWidY := mWidY_40) (g := mDeg_40) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 80 := by decide)
    (h5 : order2Check book_40 mWidY_40 mDeg_40 e0 c a s1 = true := by decide +kernel) :
    CertifiedRow ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_40) (mWidY := mWidY_40) (g := mDeg_40) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128368 - 1) loS shS)) 2703 2401 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128368 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2703 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2401) ≤ bk.shape.m * 179497 := by decide) (h7 : bk.shape.J < 131071 - 2703 := by decide)
    (h8 : bk.shape.m * 179497 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179497 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128368 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b31_1 : CertifiedRow ⟨31, 32, 2, 1, 0, some 61⟩ := (PL ⟨31,32,2,1,0,some 61,128367,[],.affine⟩)
private theorem b31_2 : CertifiedRow ⟨31, 32, 3, 2, 0, some 61⟩ := (O2 31 32 3 2 0 61)
private theorem b31_3 : CertifiedRow ⟨31, 32, 4, 3, 0, some 58⟩ := (O2 31 32 4 3 0 58)
private theorem b31_4 : CertifiedRow ⟨31, 32, 5, 4, 0, some 56⟩ := (O2 31 32 5 4 0 56)
private theorem b31_5 : CertifiedRow ⟨31, 32, 6, 5, 0, some 52⟩ := (O2 31 32 6 5 0 52)
private theorem b31_6 : CertifiedRow ⟨31, 32, 7, 6, 0, some 35⟩ := (O2 31 32 7 6 0 35)
private theorem b33_1 : CertifiedRow ⟨33, 35, 5, 1, 0, some 61⟩ := (PL ⟨33,35,5,1,0,some 61,128367,[],.affine⟩)
private theorem b33_2 : CertifiedRow ⟨33, 35, 6, 2, 0, some 61⟩ := (O2 33 35 6 2 0 61)
private theorem b33_3 : CertifiedRow ⟨33, 35, 7, 3, 0, some 58⟩ := (O2 33 35 7 3 0 58)
private theorem b33_4 : CertifiedRow ⟨33, 35, 8, 4, 0, some 56⟩ := (O2 33 35 8 4 0 56)
private theorem b33_5 : CertifiedRow ⟨33, 35, 9, 5, 0, some 52⟩ := (O2 33 35 9 5 0 52)
private theorem b33_6 : CertifiedRow ⟨33, 35, 10, 6, 0, some 35⟩ := (O2 33 35 10 6 0 35)
private theorem b36_1 : CertifiedRow ⟨36, 38, 8, 1, 0, some 61⟩ := (PL ⟨36,38,8,1,0,some 61,128367,[],.affine⟩)
private theorem b36_2 : CertifiedRow ⟨36, 38, 9, 2, 0, some 61⟩ := (O2 36 38 9 2 0 61)
private theorem b36_3 : CertifiedRow ⟨36, 38, 10, 3, 0, some 58⟩ := (O2 36 38 10 3 0 58)
private theorem b36_4 : CertifiedRow ⟨36, 38, 11, 4, 0, some 56⟩ := (O2 36 38 11 4 0 56)
private theorem b36_5 : CertifiedRow ⟨36, 38, 12, 5, 0, some 52⟩ := (O2 36 38 12 5 0 52)
private theorem b36_6 : CertifiedRow ⟨36, 38, 13, 6, 0, some 35⟩ := (O2 36 38 13 6 0 35)
private theorem b39_1 : CertifiedRow ⟨39, 40, 10, 1, 0, some 61⟩ := (PL ⟨39,40,10,1,0,some 61,128367,[],.affine⟩)
private theorem b39_2 : CertifiedRow ⟨39, 40, 11, 2, 0, some 61⟩ := (O2 39 40 11 2 0 61)
private theorem b39_3 : CertifiedRow ⟨39, 40, 12, 3, 0, some 58⟩ := (O2 39 40 12 3 0 58)
private theorem b39_4 : CertifiedRow ⟨39, 40, 13, 4, 0, some 56⟩ := (O2 39 40 13 4 0 56)
private theorem b39_5 : CertifiedRow ⟨39, 40, 14, 5, 0, some 52⟩ := (O2 39 40 14 5 0 52)
private theorem b39_6 : CertifiedRow ⟨39, 40, 15, 6, 0, some 35⟩ := (O2 39 40 15 6 0 35)
private theorem b41_1 : CertifiedRow ⟨41, 42, 12, 1, 0, some 61⟩ := (PL ⟨41,42,12,1,0,some 61,128367,[],.affine⟩)
private theorem b41_2 : CertifiedRow ⟨41, 42, 13, 2, 0, some 61⟩ := (O2 41 42 13 2 0 61)
private theorem b41_3 : CertifiedRow ⟨41, 42, 14, 3, 0, some 58⟩ := (O2 41 42 14 3 0 58)
private theorem b41_4 : CertifiedRow ⟨41, 42, 15, 4, 0, some 56⟩ := (O2 41 42 15 4 0 56)
private theorem b41_5 : CertifiedRow ⟨41, 42, 16, 5, 0, some 52⟩ := (O2 41 42 16 5 0 52)
private theorem b41_6 : CertifiedRow ⟨41, 42, 17, 6, 0, some 35⟩ := (O2 41 42 17 6 0 35)
private theorem b43_1 : CertifiedRow ⟨43, 44, 14, 1, 0, some 61⟩ := (PL ⟨43,44,14,1,0,some 61,128367,[],.affine⟩)
private theorem b43_2 : CertifiedRow ⟨43, 44, 15, 2, 0, some 61⟩ := (O2 43 44 15 2 0 61)
private theorem b43_3 : CertifiedRow ⟨43, 44, 16, 3, 0, some 58⟩ := (O2 43 44 16 3 0 58)
private theorem b43_4 : CertifiedRow ⟨43, 44, 17, 4, 0, some 56⟩ := (O2 43 44 17 4 0 56)
private theorem b43_5 : CertifiedRow ⟨43, 44, 18, 5, 0, some 52⟩ := (O2 43 44 18 5 0 52)
private theorem b43_6 : CertifiedRow ⟨43, 44, 19, 6, 0, some 35⟩ := (O2 43 44 19 6 0 35)
private theorem b45_1 : CertifiedRow ⟨45, 46, 16, 1, 0, some 61⟩ := (PL ⟨45,46,16,1,0,some 61,128367,[],.affine⟩)
private theorem b45_2 : CertifiedRow ⟨45, 46, 17, 2, 0, some 61⟩ := (O2 45 46 17 2 0 61)
private theorem b45_3 : CertifiedRow ⟨45, 46, 18, 3, 0, some 58⟩ := (O2 45 46 18 3 0 58)
private theorem b45_4 : CertifiedRow ⟨45, 46, 19, 4, 0, some 56⟩ := (O2 45 46 19 4 0 56)
private theorem b45_5 : CertifiedRow ⟨45, 46, 20, 5, 0, some 52⟩ := (O2 45 46 20 5 0 52)
private theorem b45_6 : CertifiedRow ⟨45, 46, 21, 6, 0, some 35⟩ := (O2 45 46 21 6 0 35)
private theorem b47_1 : CertifiedRow ⟨47, 47, 17, 1, 0, some 61⟩ := (PL ⟨47,47,17,1,0,some 61,128367,[],.affine⟩)
private theorem b47_2 : CertifiedRow ⟨47, 47, 18, 2, 0, some 61⟩ := (O2 47 47 18 2 0 61)
private theorem b47_3 : CertifiedRow ⟨47, 47, 19, 3, 0, some 58⟩ := (O2 47 47 19 3 0 58)
private theorem b47_4 : CertifiedRow ⟨47, 47, 20, 4, 0, some 56⟩ := (O2 47 47 20 4 0 56)
private theorem b47_5 : CertifiedRow ⟨47, 47, 21, 5, 0, some 52⟩ := (O2 47 47 21 5 0 52)
private theorem b47_6 : CertifiedRow ⟨47, 47, 22, 6, 0, some 35⟩ := (O2 47 47 22 6 0 35)
private theorem b48_1 : CertifiedRow ⟨48, 49, 19, 1, 0, some 61⟩ := (PL ⟨48,49,19,1,0,some 61,128367,[],.affine⟩)
private theorem b48_2 : CertifiedRow ⟨48, 49, 20, 2, 0, some 61⟩ := (O2 48 49 20 2 0 61)
private theorem b48_3 : CertifiedRow ⟨48, 49, 21, 3, 0, some 58⟩ := (O2 48 49 21 3 0 58)
private theorem b48_4 : CertifiedRow ⟨48, 49, 22, 4, 0, some 56⟩ := (O2 48 49 22 4 0 56)
private theorem b48_5 : CertifiedRow ⟨48, 49, 13, 5, 0, some 52⟩ := (O2 48 49 13 5 0 52)
private theorem b48_6 : CertifiedRow ⟨48, 49, 10, 6, 0, some 35⟩ := (O2 48 49 10 6 0 35)
private theorem b50_1 : CertifiedRow ⟨50, 51, 21, 1, 0, some 61⟩ := (PL ⟨50,51,21,1,0,some 61,128367,[],.affine⟩)
private theorem b50_2 : CertifiedRow ⟨50, 51, 22, 2, 0, some 61⟩ := (O2 50 51 22 2 0 61)
private theorem b50_3 : CertifiedRow ⟨50, 51, 23, 3, 0, some 58⟩ := (O2 50 51 23 3 0 58)
private theorem b50_4 : CertifiedRow ⟨50, 51, 15, 4, 0, some 56⟩ := (O2 50 51 15 4 0 56)
private theorem b50_5 : CertifiedRow ⟨50, 51, 12, 5, 0, some 52⟩ := (O2 50 51 12 5 0 52)
private theorem b50_6 : CertifiedRow ⟨50, 51, 10, 6, 0, some 35⟩ := (O2 50 51 10 6 0 35)
private theorem b52_1 : CertifiedRow ⟨52, 52, 22, 1, 0, some 61⟩ := (PL ⟨52,52,22,1,0,some 61,128367,[],.affine⟩)
private theorem b52_2 : CertifiedRow ⟨52, 52, 23, 2, 0, some 61⟩ := (O2 52 52 23 2 0 61)
private theorem b52_3 : CertifiedRow ⟨52, 52, 19, 3, 0, some 58⟩ := (O2 52 52 19 3 0 58)
private theorem b52_4 : CertifiedRow ⟨52, 52, 14, 4, 0, some 56⟩ := (O2 52 52 14 4 0 56)
private theorem b52_5 : CertifiedRow ⟨52, 52, 11, 5, 0, some 52⟩ := (O2 52 52 11 5 0 52)
private theorem b52_6 : CertifiedRow ⟨52, 52, 9, 6, 0, some 35⟩ := (O2 52 52 9 6 0 35)
private theorem b53_1 : CertifiedRow ⟨53, 53, 23, 1, 0, some 61⟩ := (PL ⟨53,53,23,1,0,some 61,128367,[],.affine⟩)
private theorem b53_2 : CertifiedRow ⟨53, 53, 24, 2, 0, some 61⟩ := (O2 53 53 24 2 0 61)
private theorem b53_3 : CertifiedRow ⟨53, 53, 18, 3, 0, some 58⟩ := (O2 53 53 18 3 0 58)
private theorem b53_4 : CertifiedRow ⟨53, 53, 13, 4, 0, some 56⟩ := (O2 53 53 13 4 0 56)
private theorem b53_5 : CertifiedRow ⟨53, 53, 11, 5, 0, some 52⟩ := (O2 53 53 11 5 0 52)
private theorem b53_6 : CertifiedRow ⟨53, 53, 9, 6, 0, some 35⟩ := (O2 53 53 9 6 0 35)
private theorem b54_1 : CertifiedRow ⟨54, 54, 24, 1, 0, some 61⟩ := (PL ⟨54,54,24,1,0,some 61,128367,[],.affine⟩)
private theorem b54_2 : CertifiedRow ⟨54, 54, 25, 2, 0, some 61⟩ := (O2 54 54 25 2 0 61)
private theorem b54_3 : CertifiedRow ⟨54, 54, 17, 3, 0, some 58⟩ := (O2 54 54 17 3 0 58)
private theorem b54_4 : CertifiedRow ⟨54, 54, 13, 4, 0, some 56⟩ := (O2 54 54 13 4 0 56)
private theorem b54_5 : CertifiedRow ⟨54, 54, 10, 5, 0, some 52⟩ := (O2 54 54 10 5 0 52)
private theorem b54_6 : CertifiedRow ⟨54, 54, 9, 6, 0, some 35⟩ := (O2 54 54 9 6 0 35)
private theorem b55_1 : CertifiedRow ⟨55, 55, 25, 1, 0, some 61⟩ := (PL ⟨55,55,25,1,0,some 61,128367,[],.affine⟩)
private theorem b55_2 : CertifiedRow ⟨55, 55, 26, 2, 0, some 61⟩ := (O2 55 55 26 2 0 61)
private theorem b55_3 : CertifiedRow ⟨55, 55, 16, 3, 0, some 58⟩ := (O2 55 55 16 3 0 58)
private theorem b55_4 : CertifiedRow ⟨55, 55, 13, 4, 0, some 56⟩ := (O2 55 55 13 4 0 56)
private theorem b55_5 : CertifiedRow ⟨55, 55, 10, 5, 0, some 52⟩ := (O2 55 55 10 5 0 52)
private theorem b55_6 : CertifiedRow ⟨55, 55, 8, 6, 0, some 35⟩ := (O2 55 55 8 6 0 35)
private theorem b56_1 : CertifiedRow ⟨56, 56, 26, 1, 0, some 61⟩ := (PL ⟨56,56,26,1,0,some 61,128367,[],.affine⟩)
private theorem b56_2 : CertifiedRow ⟨56, 56, 23, 2, 0, some 61⟩ := (O2 56 56 23 2 0 61)
private theorem b56_3 : CertifiedRow ⟨56, 56, 16, 3, 0, some 58⟩ := (O2 56 56 16 3 0 58)
private theorem b56_4 : CertifiedRow ⟨56, 56, 12, 4, 0, some 56⟩ := (O2 56 56 12 4 0 56)
private theorem b56_5 : CertifiedRow ⟨56, 56, 10, 5, 0, some 52⟩ := (O2 56 56 10 5 0 52)
private theorem b56_6 : CertifiedRow ⟨56, 56, 8, 6, 0, some 35⟩ := (O2 56 56 8 6 0 35)
private theorem b57_1 : CertifiedRow ⟨57, 57, 27, 1, 0, some 61⟩ := (PL ⟨57,57,27,1,0,some 61,128367,[],.affine⟩)
private theorem b57_2 : CertifiedRow ⟨57, 57, 21, 2, 0, some 61⟩ := (O2 57 57 21 2 0 61)
private theorem b57_3 : CertifiedRow ⟨57, 57, 15, 3, 0, some 58⟩ := (O2 57 57 15 3 0 58)
private theorem b57_4 : CertifiedRow ⟨57, 57, 12, 4, 0, some 56⟩ := (O2 57 57 12 4 0 56)
private theorem b57_5 : CertifiedRow ⟨57, 57, 10, 5, 0, some 52⟩ := (O2 57 57 10 5 0 52)
private theorem b57_6 : CertifiedRow ⟨57, 57, 8, 6, 0, some 35⟩ := (O2 57 57 8 6 0 35)
private theorem b58_1 : CertifiedRow ⟨58, 58, 28, 1, 0, some 61⟩ := (PL ⟨58,58,28,1,0,some 61,128367,[],.affine⟩)
private theorem b58_2 : CertifiedRow ⟨58, 58, 20, 2, 0, some 61⟩ := (O2 58 58 20 2 0 61)
private theorem b58_3 : CertifiedRow ⟨58, 58, 15, 3, 0, some 58⟩ := (O2 58 58 15 3 0 58)
private theorem b58_4 : CertifiedRow ⟨58, 58, 12, 4, 0, some 56⟩ := (O2 58 58 12 4 0 56)
private theorem b58_5 : CertifiedRow ⟨58, 58, 10, 5, 0, some 52⟩ := (O2 58 58 10 5 0 52)
private theorem b58_6 : CertifiedRow ⟨58, 58, 8, 6, 0, some 35⟩ := (O2 58 58 8 6 0 35)
private theorem b59_1 : CertifiedRow ⟨59, 59, 29, 1, 0, some 61⟩ := (PL ⟨59,59,29,1,0,some 61,128367,[],.affine⟩)
private theorem b59_2 : CertifiedRow ⟨59, 59, 19, 2, 0, some 61⟩ := (O2 59 59 19 2 0 61)
private theorem b59_3 : CertifiedRow ⟨59, 59, 15, 3, 0, some 58⟩ := (O2 59 59 15 3 0 58)
private theorem b59_4 : CertifiedRow ⟨59, 59, 12, 4, 0, some 56⟩ := (O2 59 59 12 4 0 56)
private theorem b59_5 : CertifiedRow ⟨59, 59, 9, 5, 0, some 52⟩ := (O2 59 59 9 5 0 52)
private theorem b59_6 : CertifiedRow ⟨59, 59, 8, 6, 0, some 35⟩ := (O2 59 59 8 6 0 35)
private theorem b60_1 : CertifiedRow ⟨60, 60, 30, 1, 0, some 61⟩ := (PL ⟨60,60,30,1,0,some 61,128367,[],.affine⟩)
private theorem b60_2 : CertifiedRow ⟨60, 60, 19, 2, 0, some 61⟩ := (O2 60 60 19 2 0 61)
private theorem b60_3 : CertifiedRow ⟨60, 60, 14, 3, 0, some 58⟩ := (O2 60 60 14 3 0 58)
private theorem b60_4 : CertifiedRow ⟨60, 60, 11, 4, 0, some 56⟩ := (O2 60 60 11 4 0 56)
private theorem b60_5 : CertifiedRow ⟨60, 60, 9, 5, 0, some 52⟩ := (O2 60 60 9 5 0 52)
private theorem b60_6 : CertifiedRow ⟨60, 60, 8, 6, 0, some 35⟩ := (O2 60 60 8 6 0 35)
private theorem b61_1 : CertifiedRow ⟨61, 61, 28, 1, 0, some 61⟩ := (PL ⟨61,61,28,1,0,some 61,128367,[],.affine⟩)
private theorem b61_2 : CertifiedRow ⟨61, 61, 18, 2, 0, some 61⟩ := (O2 61 61 18 2 0 61)
private theorem b61_3 : CertifiedRow ⟨61, 61, 14, 3, 0, some 58⟩ := (O2 61 61 14 3 0 58)
private theorem b61_4 : CertifiedRow ⟨61, 61, 11, 4, 0, some 56⟩ := (O2 61 61 11 4 0 56)
private theorem b61_5 : CertifiedRow ⟨61, 61, 9, 5, 0, some 52⟩ := (O2 61 61 9 5 0 52)
private theorem b61_6 : CertifiedRow ⟨61, 61, 8, 6, 0, some 35⟩ := (O2 61 61 8 6 0 35)
private theorem b62_1 : T 62 62 26 1 0 := (join (PL ⟨62,62,26,1,0,some 95,128367,[],.affine⟩) (L0 (e0:=62) (e1:=62) (c:=26) (a:=1) (s0:=96) Leaves.lbank_62_1_25_96 Leaves.lbank_62_1_25_96_ok 472522 18478 Leaves.lf_62_1_25_96))
private theorem b62_2 : T 62 62 18 2 0 := (join (O2 62 62 18 2 0 80) (join (PL ⟨62,62,18,2,81,some 89,256735,[],.surface⟩) (L0 (e0:=62) (e1:=62) (c:=18) (a:=2) (s0:=90) Leaves.lbank_62_2_16_90 Leaves.lbank_62_2_16_90_ok 475358 15642 Leaves.lf_62_2_16_90)))
private theorem b62_3 : T 62 62 14 3 0 := (join (O2 62 62 14 3 0 79) (join (PL ⟨62,62,14,3,80,some 95,385103,[],.marked⟩) (L0 (e0:=62) (e1:=62) (c:=14) (a:=3) (s0:=96) Leaves.lbank_62_3_11_96 Leaves.lbank_62_3_11_96_ok 474553 16447 Leaves.lf_62_3_11_96)))
private theorem b62_4 : T 62 62 11 4 0 := (join (O2 62 62 11 4 0 68) (join (PL ⟨62,62,11,4,69,some 95,513471,[],.marked⟩) (L0 (e0:=62) (e1:=62) (c:=11) (a:=4) (s0:=96) Leaves.lbank_62_4_7_96 Leaves.lbank_62_4_7_96_ok 474726 16274 Leaves.lf_62_4_7_96)))
private theorem b62_5 : T 62 62 9 5 0 := (join (O2 62 62 9 5 0 60) (join (PL ⟨62,62,9,5,61,some 95,641839,[],.marked⟩) (L0 (e0:=62) (e1:=62) (c:=9) (a:=5) (s0:=96) Leaves.lbank_62_5_4_96 Leaves.lbank_62_5_4_96_ok 474287 16713 Leaves.lf_62_5_4_96)))
private theorem b62_6 : T 62 62 7 6 0 := (join (O2 62 62 7 6 0 54) (join (PL ⟨62,62,7,6,55,some 101,770207,[],.marked⟩) (L0 (e0:=62) (e1:=62) (c:=7) (a:=6) (s0:=102) Leaves.lbank_62_6_1_102 Leaves.lbank_62_6_1_102_ok 471292 19708 Leaves.lf_62_6_1_102)))
private theorem b63_1 : T 63 63 25 1 0 := (join (PL ⟨63,63,25,1,0,some 89,128367,[],.affine⟩) (L0 (e0:=63) (e1:=63) (c:=25) (a:=1) (s0:=90) Leaves.lbank_63_1_24_90 Leaves.lbank_63_1_24_90_ok 474171 16829 Leaves.lf_63_1_24_90))
private theorem b63_2 : T 63 63 18 2 0 := (join (O2 63 63 18 2 0 80) (join (PL ⟨63,63,18,2,81,some 89,256735,[],.surface⟩) (L0 (e0:=63) (e1:=63) (c:=18) (a:=2) (s0:=90) Leaves.lbank_63_2_16_90 Leaves.lbank_63_2_16_90_ok 475345 15655 Leaves.lf_63_2_16_90)))
private theorem b63_3 : T 63 63 14 3 0 := (join (O2 63 63 14 3 0 79) (join (PL ⟨63,63,14,3,80,some 89,385103,[],.marked⟩) (L0 (e0:=63) (e1:=63) (c:=14) (a:=3) (s0:=90) Leaves.lbank_63_3_11_90 Leaves.lbank_63_3_11_90_ok 475737 15263 Leaves.lf_63_3_11_90)))
private theorem b63_4 : T 63 63 11 4 0 := (join (O2 63 63 11 4 0 68) (join (PL ⟨63,63,11,4,69,some 95,513471,[],.marked⟩) (L0 (e0:=63) (e1:=63) (c:=11) (a:=4) (s0:=96) Leaves.lbank_63_4_7_96 Leaves.lbank_63_4_7_96_ok 474866 16134 Leaves.lf_63_4_7_96)))
private theorem b63_5 : T 63 63 9 5 0 := (join (O2 63 63 9 5 0 60) (join (PL ⟨63,63,9,5,61,some 95,641839,[],.marked⟩) (L0 (e0:=63) (e1:=63) (c:=9) (a:=5) (s0:=96) Leaves.lbank_63_5_4_96 Leaves.lbank_63_5_4_96_ok 474358 16642 Leaves.lf_63_5_4_96)))
private theorem b63_6 : T 63 63 7 6 0 := (join (O2 63 63 7 6 0 54) (join (PL ⟨63,63,7,6,55,some 95,770207,[],.marked⟩) (L0 (e0:=63) (e1:=63) (c:=7) (a:=6) (s0:=96) Leaves.lbank_63_6_1_96 Leaves.lbank_63_6_1_96_ok 471248 19752 Leaves.lf_63_6_1_96)))
private theorem b64_1 : T 64 69 24 1 0 := (join (PL ⟨64,69,24,1,0,some 89,128367,[],.affine⟩) (L0 (e0:=64) (e1:=69) (c:=24) (a:=1) (s0:=90) Leaves.lbank_64_1_23_90 Leaves.lbank_64_1_23_90_ok 474599 16401 Leaves.lf_64_1_23_90))
private theorem b64_2 : T 64 69 17 2 0 := (join (O2 64 69 17 2 0 80) (join (PL ⟨64,69,17,2,81,some 89,256735,[],.surface⟩) (L0 (e0:=64) (e1:=69) (c:=17) (a:=2) (s0:=90) Leaves.lbank_64_2_15_90 Leaves.lbank_64_2_15_90_ok 475639 15361 Leaves.lf_64_2_15_90)))
private theorem b64_3 : T 64 69 13 3 0 := (join (O2 64 69 13 3 0 80) (join (PL ⟨64,69,13,3,81,some 89,385103,[],.surface⟩) (L0 (e0:=64) (e1:=69) (c:=13) (a:=3) (s0:=90) Leaves.lbank_64_3_10_90 Leaves.lbank_64_3_10_90_ok 475956 15044 Leaves.lf_64_3_10_90)))
private theorem b64_4 : T 64 69 11 4 0 := (join (O2 64 69 11 4 0 68) (join (PL ⟨64,69,11,4,69,some 80,513471,[],.surface⟩) (join (PL ⟨64,69,11,4,81,some 89,513471,[],.surface⟩) (L0 (e0:=64) (e1:=69) (c:=11) (a:=4) (s0:=90) Leaves.lbank_64_4_7_90 Leaves.lbank_64_4_7_90_ok 476002 14998 Leaves.lf_64_4_7_90))))
private theorem b64_5 : T 64 69 9 5 0 := (join (O2 64 69 9 5 0 60) (join (PL ⟨64,69,9,5,61,some 68,641839,[],.surface⟩) (join (PL ⟨64,69,9,5,69,some 78,641839,[],.surface⟩) (join (PL ⟨64,69,9,5,79,some 95,641839,[],.surface⟩) (L0 (e0:=64) (e1:=69) (c:=9) (a:=5) (s0:=96) Leaves.lbank_64_5_4_96 Leaves.lbank_64_5_4_96_ok 474389 16611 Leaves.lf_64_5_4_96)))))
private theorem b64_6 : T 64 69 7 6 0 := (join (O2 64 69 7 6 0 54) (join (PL ⟨64,69,7,6,55,some 65,770207,[],.surface⟩) (join (PL ⟨64,69,7,6,66,some 76,770207,[],.surface⟩) (join (PL ⟨64,69,7,6,77,some 91,770207,[],.surface⟩) (join (PL ⟨64,69,7,6,92,some 95,770207,[],.surface⟩) (L0 (e0:=64) (e1:=69) (c:=7) (a:=6) (s0:=96) Leaves.lbank_64_6_1_96 Leaves.lbank_64_6_1_96_ok 471302 19698 Leaves.lf_64_6_1_96))))))
private theorem b70_1 : T 70 74 21 1 0 := (join (PL ⟨70,74,21,1,0,some 77,128367,[],.affine⟩) (L0 (e0:=70) (e1:=74) (c:=21) (a:=1) (s0:=78) Leaves.lbank_70_1_20_78 Leaves.lbank_70_1_20_78_ok 478185 12815 Leaves.lf_70_1_20_78))
private theorem b70_2 : T 70 74 16 2 0 := (join (O2 70 74 16 2 0 80) (join (PL ⟨70,74,16,2,81,some 83,256735,[],.surface⟩) (L0 (e0:=70) (e1:=74) (c:=16) (a:=2) (s0:=84) Leaves.lbank_70_2_14_84 Leaves.lbank_70_2_14_84_ok 477553 13447 Leaves.lf_70_2_14_84)))
private theorem b70_3 : T 70 74 13 3 0 := (join (O2 70 74 13 3 0 80) (join (PL ⟨70,74,13,3,81,some 83,385103,[],.surface⟩) (L0 (e0:=70) (e1:=74) (c:=13) (a:=3) (s0:=84) Leaves.lbank_70_3_10_84 Leaves.lbank_70_3_10_84_ok 477616 13384 Leaves.lf_70_3_10_84)))
private theorem b70_4 : T 70 74 10 4 0 := (join (O2 70 74 10 4 0 68) (join (PL ⟨70,74,10,4,69,some 79,513471,[],.surface⟩) (join (PL ⟨70,74,10,4,80,some 83,513471,[],.surface⟩) (L0 (e0:=70) (e1:=74) (c:=10) (a:=4) (s0:=84) Leaves.lbank_70_4_6_84 Leaves.lbank_70_4_6_84_ok 477007 13993 Leaves.lf_70_4_6_84))))
private theorem b70_5 : T 70 74 8 5 0 := (join (O2 70 74 8 5 0 60) (join (PL ⟨70,74,8,5,61,some 67,641839,[],.surface⟩) (join (PL ⟨70,74,8,5,68,some 76,641839,[],.surface⟩) (join (PL ⟨70,74,8,5,77,some 83,641839,[],.surface⟩) (L0 (e0:=70) (e1:=74) (c:=8) (a:=5) (s0:=84) Leaves.lbank_70_5_3_84 Leaves.lbank_70_5_3_84_ok 475208 15792 Leaves.lf_70_5_3_84)))))
private theorem b70_6 : T 70 74 7 6 0 := (join (O2 70 74 7 6 0 54) (join (PL ⟨70,74,7,6,55,some 67,770207,[],.surface⟩) (join (PL ⟨70,74,7,6,68,some 83,770207,[],.surface⟩) (L0 (e0:=70) (e1:=74) (c:=7) (a:=6) (s0:=84) Leaves.lbank_70_6_1_84 Leaves.lbank_70_6_1_84_ok 472392 18608 Leaves.lf_70_6_1_84))))
private theorem b75_1 : T 75 79 20 1 0 := (join (PL ⟨75,79,20,1,0,some 77,128367,[],.affine⟩) (L0 (e0:=75) (e1:=79) (c:=20) (a:=1) (s0:=78) Leaves.lbank_75_1_19_78 Leaves.lbank_75_1_19_78_ok 478881 12119 Leaves.lf_75_1_19_78))
private theorem b75_2 : T 75 79 15 2 0 := (join (O2 75 79 15 2 0 77) (L0 (e0:=75) (e1:=79) (c:=15) (a:=2) (s0:=78) Leaves.lbank_75_2_13_78 Leaves.lbank_75_2_13_78_ok 479075 11925 Leaves.lf_75_2_13_78))
private theorem b75_3 : T 75 79 12 3 0 := (join (O2 75 79 12 3 0 77) (L0 (e0:=75) (e1:=79) (c:=12) (a:=3) (s0:=78) Leaves.lbank_75_3_9_78 Leaves.lbank_75_3_9_78_ok 478537 12463 Leaves.lf_75_3_9_78))
private theorem b75_4 : T 75 79 10 4 0 := (join (O2 75 79 10 4 0 68) (join (PL ⟨75,79,10,4,69,some 83,513471,[],.surface⟩) (L0 (e0:=75) (e1:=79) (c:=10) (a:=4) (s0:=84) Leaves.lbank_75_4_6_84 Leaves.lbank_75_4_6_84_ok 477085 13915 Leaves.lf_75_4_6_84)))
private theorem b75_5 : T 75 79 8 5 0 := (join (O2 75 79 8 5 0 60) (join (PL ⟨75,79,8,5,61,some 67,641839,[],.surface⟩) (join (PL ⟨75,79,8,5,68,some 83,641839,[],.surface⟩) (L0 (e0:=75) (e1:=79) (c:=8) (a:=5) (s0:=84) Leaves.lbank_75_5_3_84 Leaves.lbank_75_5_3_84_ok 475467 15533 Leaves.lf_75_5_3_84))))
private theorem b75_6 : T 75 79 6 6 0 := (join (O2 75 79 6 6 0 54) (join (PL ⟨75,79,6,6,55,some 66,770207,[],.surface⟩) (join (PL ⟨75,79,6,6,67,some 77,770207,[],.surface⟩) (L0 (e0:=75) (e1:=79) (c:=6) (a:=6) (s0:=78) Leaves.lbank_75_6_0_78 Leaves.lbank_75_6_0_78_ok 471948 19052 Leaves.lf_75_6_0_78))))
private theorem b80_1 : T 80 900 19 1 0 := (join (PL ⟨80,900,19,1,0,some 71,128367,[],.affine⟩) (L0 (e0:=80) (e1:=900) (c:=19) (a:=1) (s0:=72) Leaves.lbank_80_1_18_72 Leaves.lbank_80_1_18_72_ok 480373 10627 Leaves.lf_80_1_18_72))
private theorem b80_2 : T 80 900 15 2 0 := (join (O2 80 900 15 2 0 77) (L0 (e0:=80) (e1:=900) (c:=15) (a:=2) (s0:=78) Leaves.lbank_80_2_13_78 Leaves.lbank_80_2_13_78_ok 479457 11543 Leaves.lf_80_2_13_78))
private theorem b80_3 : T 80 900 12 3 0 := (join (O2 80 900 12 3 0 77) (L0 (e0:=80) (e1:=900) (c:=12) (a:=3) (s0:=78) Leaves.lbank_80_3_9_78 Leaves.lbank_80_3_9_78_ok 478631 12369 Leaves.lf_80_3_9_78))
private theorem b80_4 : T 80 900 9 4 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=105) (join (O2 80 104 9 4 0 68) (join (PL ⟨80,104,9,4,69,some 77,513471,[],.surface⟩) (L0 (e0:=80) (e1:=104) (c:=9) (a:=4) (s0:=78) Leaves.lbank_80_4_5_78 Leaves.lbank_80_4_5_78_ok 477511 13489 Leaves.lf_80_4_5_78))) (join (O2 105 900 9 4 0 65) (L0 (e0:=105) (e1:=900) (c:=9) (a:=4) (s0:=66) Leaves.lbank_105_4_5_66 Leaves.lbank_105_4_5_66_ok 478550 12450 Leaves.lf_105_4_5_66)))
private theorem b80_5 : T 80 900 8 5 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=115) (join (O2 80 114 8 5 0 60) (join (PL ⟨80,114,8,5,61,some 67,641839,[],.surface⟩) (join (PL ⟨80,114,8,5,68,some 74,641839,[],.surface⟩) (join (PL ⟨80,114,8,5,75,some 77,641839,[],.excluded⟩) (L0 (e0:=80) (e1:=114) (c:=8) (a:=5) (s0:=78) Leaves.lbank_80_5_3_78 Leaves.lbank_80_5_3_78_ok 475868 15132 Leaves.lf_80_5_3_78))))) (join (O2 115 900 8 5 0 59) (L0 (e0:=115) (e1:=900) (c:=8) (a:=5) (s0:=60) Leaves.lbank_115_5_3_60 Leaves.lbank_115_5_3_60_ok 477559 13441 Leaves.lf_115_5_3_60)))
private theorem b80_6 : T 80 900 6 6 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=100) (join (O2 80 99 6 6 0 54) (join (PL ⟨80,99,6,6,55,some 64,770207,[],.surface⟩) (join (PL ⟨80,99,6,6,65,some 71,770207,[],.surface⟩) (L0 (e0:=80) (e1:=99) (c:=6) (a:=6) (s0:=72) Leaves.lbank_80_6_0_72 Leaves.lbank_80_6_0_72_ok 471922 19078 Leaves.lf_80_6_0_72)))) (join (O2 100 900 6 6 0 47) (L0 (e0:=100) (e1:=900) (c:=6) (a:=6) (s0:=48) Leaves.lbank_100_6_0_48 Leaves.lbank_100_6_0_48_ok 432304 58696 Leaves.lf_100_6_0_48)))
theorem catalogue : Catalogue book_40 mWidY_40 mDeg_40 where
  p31_1 := b31_1
  p31_2 := b31_2
  p31_3 := b31_3
  p31_4 := b31_4
  p31_5 := b31_5
  p31_6 := b31_6
  p33_1 := b33_1
  p33_2 := b33_2
  p33_3 := b33_3
  p33_4 := b33_4
  p33_5 := b33_5
  p33_6 := b33_6
  p36_1 := b36_1
  p36_2 := b36_2
  p36_3 := b36_3
  p36_4 := b36_4
  p36_5 := b36_5
  p36_6 := b36_6
  p39_1 := b39_1
  p39_2 := b39_2
  p39_3 := b39_3
  p39_4 := b39_4
  p39_5 := b39_5
  p39_6 := b39_6
  p41_1 := b41_1
  p41_2 := b41_2
  p41_3 := b41_3
  p41_4 := b41_4
  p41_5 := b41_5
  p41_6 := b41_6
  p43_1 := b43_1
  p43_2 := b43_2
  p43_3 := b43_3
  p43_4 := b43_4
  p43_5 := b43_5
  p43_6 := b43_6
  p45_1 := b45_1
  p45_2 := b45_2
  p45_3 := b45_3
  p45_4 := b45_4
  p45_5 := b45_5
  p45_6 := b45_6
  p47_1 := b47_1
  p47_2 := b47_2
  p47_3 := b47_3
  p47_4 := b47_4
  p47_5 := b47_5
  p47_6 := b47_6
  p48_1 := b48_1
  p48_2 := b48_2
  p48_3 := b48_3
  p48_4 := b48_4
  p48_5 := b48_5
  p48_6 := b48_6
  p50_1 := b50_1
  p50_2 := b50_2
  p50_3 := b50_3
  p50_4 := b50_4
  p50_5 := b50_5
  p50_6 := b50_6
  p52_1 := b52_1
  p52_2 := b52_2
  p52_3 := b52_3
  p52_4 := b52_4
  p52_5 := b52_5
  p52_6 := b52_6
  p53_1 := b53_1
  p53_2 := b53_2
  p53_3 := b53_3
  p53_4 := b53_4
  p53_5 := b53_5
  p53_6 := b53_6
  p54_1 := b54_1
  p54_2 := b54_2
  p54_3 := b54_3
  p54_4 := b54_4
  p54_5 := b54_5
  p54_6 := b54_6
  p55_1 := b55_1
  p55_2 := b55_2
  p55_3 := b55_3
  p55_4 := b55_4
  p55_5 := b55_5
  p55_6 := b55_6
  p56_1 := b56_1
  p56_2 := b56_2
  p56_3 := b56_3
  p56_4 := b56_4
  p56_5 := b56_5
  p56_6 := b56_6
  p57_1 := b57_1
  p57_2 := b57_2
  p57_3 := b57_3
  p57_4 := b57_4
  p57_5 := b57_5
  p57_6 := b57_6
  p58_1 := b58_1
  p58_2 := b58_2
  p58_3 := b58_3
  p58_4 := b58_4
  p58_5 := b58_5
  p58_6 := b58_6
  p59_1 := b59_1
  p59_2 := b59_2
  p59_3 := b59_3
  p59_4 := b59_4
  p59_5 := b59_5
  p59_6 := b59_6
  p60_1 := b60_1
  p60_2 := b60_2
  p60_3 := b60_3
  p60_4 := b60_4
  p60_5 := b60_5
  p60_6 := b60_6
  p61_1 := b61_1
  p61_2 := b61_2
  p61_3 := b61_3
  p61_4 := b61_4
  p61_5 := b61_5
  p61_6 := b61_6
  p62_1 := b62_1
  p62_2 := b62_2
  p62_3 := b62_3
  p62_4 := b62_4
  p62_5 := b62_5
  p62_6 := b62_6
  p63_1 := b63_1
  p63_2 := b63_2
  p63_3 := b63_3
  p63_4 := b63_4
  p63_5 := b63_5
  p63_6 := b63_6
  p64_1 := b64_1
  p64_2 := b64_2
  p64_3 := b64_3
  p64_4 := b64_4
  p64_5 := b64_5
  p64_6 := b64_6
  p70_1 := b70_1
  p70_2 := b70_2
  p70_3 := b70_3
  p70_4 := b70_4
  p70_5 := b70_5
  p70_6 := b70_6
  p75_1 := b75_1
  p75_2 := b75_2
  p75_3 := b75_3
  p75_4 := b75_4
  p75_5 := b75_5
  p75_6 := b75_6
  p80_1 := b80_1
  p80_2 := b80_2
  p80_3 := b80_3
  p80_4 := b80_4
  p80_5 := b80_5
  p80_6 := b80_6
end Book_40
end
end Koala6978.Mid80.Books
set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Koala6978.Mid80.Books
noncomputable section

open Finset Polynomial
open K1 (K I p)
open K1_14 (L Shape)
open K1_14_1 (PoleData CRTLift poleProduct MarkResidues)
open _root_.Lower6960 _root_.Research6969 Research6966
open Far6969RescueGeometry (Model Family)
open JointLedger (Book)
open Koala6978.Band78.PacketS2 (Packet)
open Koala6978.Band78.OrdinaryBoundsS2 (Source)
open Koala6978.Band78.OrdinaryCellS2 (Row)
open Koala6978.Band78.OrdinaryRouteS2 (Context Done Tail plain power_rect_bank join)
open Koala6978.Band78.OrdinaryCompleteS2 (pricesS2 count_small_s2)

open Koala6978.Mid80.OrdSources
open Koala6978.Mid80
open scoped Classical

def book_82 : Book := ⟨118690683762618854, 14223, 5000000000000, 1490000000000⟩
abbrev mWidY_82 : ℕ := 9915
abbrev mDeg_82 : ℕ := 900

namespace Book_82
local notation "CertifiedRow" => Done env 2401 2703 target book_82 mWidY_82 mDeg_82
private abbrev T := Tail env 2401 2703 target book_82 mWidY_82 mDeg_82
private theorem PL (b : Row env 2401 2703)
    (ok : b.check target book_82 mWidY_82 mDeg_82 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2703 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    CertifiedRow (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2703 2401 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2703 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2401) ≤ bk.shape.m * 179497 := by decide) (h7 : bk.shape.J < 131071 - 2703 := by decide)
    (h8 : bk.shape.m * 179497 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179497 := by decide) :
    CertifiedRow r :=
  power_rect_bank (env := env) (first := 2401) (last := 2703) (target := target) (m := book_82) (mWidY := mWidY_82) (g := mDeg_82) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 80 := by decide)
    (h5 : order2Check book_82 mWidY_82 mDeg_82 e0 c a s1 = true := by decide +kernel) :
    CertifiedRow ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_82) (mWidY := mWidY_82) (g := mDeg_82) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128368 - 1) loS shS)) 2703 2401 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128368 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2703 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2401) ≤ bk.shape.m * 179497 := by decide) (h7 : bk.shape.J < 131071 - 2703 := by decide)
    (h8 : bk.shape.m * 179497 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179497 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128368 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b31_1 : CertifiedRow ⟨31, 32, 2, 1, 0, some 61⟩ := (PL ⟨31,32,2,1,0,some 61,128367,[],.affine⟩)
private theorem b31_2 : CertifiedRow ⟨31, 32, 3, 2, 0, some 61⟩ := (O2 31 32 3 2 0 61)
private theorem b31_3 : CertifiedRow ⟨31, 32, 4, 3, 0, some 58⟩ := (O2 31 32 4 3 0 58)
private theorem b31_4 : CertifiedRow ⟨31, 32, 5, 4, 0, some 56⟩ := (O2 31 32 5 4 0 56)
private theorem b31_5 : CertifiedRow ⟨31, 32, 6, 5, 0, some 52⟩ := (O2 31 32 6 5 0 52)
private theorem b31_6 : CertifiedRow ⟨31, 32, 7, 6, 0, some 35⟩ := (O2 31 32 7 6 0 35)
private theorem b33_1 : CertifiedRow ⟨33, 35, 5, 1, 0, some 61⟩ := (PL ⟨33,35,5,1,0,some 61,128367,[],.affine⟩)
private theorem b33_2 : CertifiedRow ⟨33, 35, 6, 2, 0, some 61⟩ := (O2 33 35 6 2 0 61)
private theorem b33_3 : CertifiedRow ⟨33, 35, 7, 3, 0, some 58⟩ := (O2 33 35 7 3 0 58)
private theorem b33_4 : CertifiedRow ⟨33, 35, 8, 4, 0, some 56⟩ := (O2 33 35 8 4 0 56)
private theorem b33_5 : CertifiedRow ⟨33, 35, 9, 5, 0, some 52⟩ := (O2 33 35 9 5 0 52)
private theorem b33_6 : CertifiedRow ⟨33, 35, 10, 6, 0, some 35⟩ := (O2 33 35 10 6 0 35)
private theorem b36_1 : CertifiedRow ⟨36, 38, 8, 1, 0, some 61⟩ := (PL ⟨36,38,8,1,0,some 61,128367,[],.affine⟩)
private theorem b36_2 : CertifiedRow ⟨36, 38, 9, 2, 0, some 61⟩ := (O2 36 38 9 2 0 61)
private theorem b36_3 : CertifiedRow ⟨36, 38, 10, 3, 0, some 58⟩ := (O2 36 38 10 3 0 58)
private theorem b36_4 : CertifiedRow ⟨36, 38, 11, 4, 0, some 56⟩ := (O2 36 38 11 4 0 56)
private theorem b36_5 : CertifiedRow ⟨36, 38, 12, 5, 0, some 52⟩ := (O2 36 38 12 5 0 52)
private theorem b36_6 : CertifiedRow ⟨36, 38, 13, 6, 0, some 35⟩ := (O2 36 38 13 6 0 35)
private theorem b39_1 : CertifiedRow ⟨39, 40, 10, 1, 0, some 61⟩ := (PL ⟨39,40,10,1,0,some 61,128367,[],.affine⟩)
private theorem b39_2 : CertifiedRow ⟨39, 40, 11, 2, 0, some 61⟩ := (O2 39 40 11 2 0 61)
private theorem b39_3 : CertifiedRow ⟨39, 40, 12, 3, 0, some 58⟩ := (O2 39 40 12 3 0 58)
private theorem b39_4 : CertifiedRow ⟨39, 40, 13, 4, 0, some 56⟩ := (O2 39 40 13 4 0 56)
private theorem b39_5 : CertifiedRow ⟨39, 40, 14, 5, 0, some 52⟩ := (O2 39 40 14 5 0 52)
private theorem b39_6 : CertifiedRow ⟨39, 40, 15, 6, 0, some 35⟩ := (O2 39 40 15 6 0 35)
private theorem b41_1 : CertifiedRow ⟨41, 42, 12, 1, 0, some 61⟩ := (PL ⟨41,42,12,1,0,some 61,128367,[],.affine⟩)
private theorem b41_2 : CertifiedRow ⟨41, 42, 13, 2, 0, some 61⟩ := (O2 41 42 13 2 0 61)
private theorem b41_3 : CertifiedRow ⟨41, 42, 14, 3, 0, some 58⟩ := (O2 41 42 14 3 0 58)
private theorem b41_4 : CertifiedRow ⟨41, 42, 15, 4, 0, some 56⟩ := (O2 41 42 15 4 0 56)
private theorem b41_5 : CertifiedRow ⟨41, 42, 16, 5, 0, some 52⟩ := (O2 41 42 16 5 0 52)
private theorem b41_6 : CertifiedRow ⟨41, 42, 17, 6, 0, some 35⟩ := (O2 41 42 17 6 0 35)
private theorem b43_1 : CertifiedRow ⟨43, 44, 14, 1, 0, some 61⟩ := (PL ⟨43,44,14,1,0,some 61,128367,[],.affine⟩)
private theorem b43_2 : CertifiedRow ⟨43, 44, 15, 2, 0, some 61⟩ := (O2 43 44 15 2 0 61)
private theorem b43_3 : CertifiedRow ⟨43, 44, 16, 3, 0, some 58⟩ := (O2 43 44 16 3 0 58)
private theorem b43_4 : CertifiedRow ⟨43, 44, 17, 4, 0, some 56⟩ := (O2 43 44 17 4 0 56)
private theorem b43_5 : CertifiedRow ⟨43, 44, 18, 5, 0, some 52⟩ := (O2 43 44 18 5 0 52)
private theorem b43_6 : CertifiedRow ⟨43, 44, 19, 6, 0, some 35⟩ := (O2 43 44 19 6 0 35)
private theorem b45_1 : CertifiedRow ⟨45, 46, 16, 1, 0, some 61⟩ := (PL ⟨45,46,16,1,0,some 61,128367,[],.affine⟩)
private theorem b45_2 : CertifiedRow ⟨45, 46, 17, 2, 0, some 61⟩ := (O2 45 46 17 2 0 61)
private theorem b45_3 : CertifiedRow ⟨45, 46, 18, 3, 0, some 58⟩ := (O2 45 46 18 3 0 58)
private theorem b45_4 : CertifiedRow ⟨45, 46, 19, 4, 0, some 56⟩ := (O2 45 46 19 4 0 56)
private theorem b45_5 : CertifiedRow ⟨45, 46, 20, 5, 0, some 52⟩ := (O2 45 46 20 5 0 52)
private theorem b45_6 : CertifiedRow ⟨45, 46, 21, 6, 0, some 35⟩ := (O2 45 46 21 6 0 35)
private theorem b47_1 : CertifiedRow ⟨47, 47, 17, 1, 0, some 61⟩ := (PL ⟨47,47,17,1,0,some 61,128367,[],.affine⟩)
private theorem b47_2 : CertifiedRow ⟨47, 47, 18, 2, 0, some 61⟩ := (O2 47 47 18 2 0 61)
private theorem b47_3 : CertifiedRow ⟨47, 47, 19, 3, 0, some 58⟩ := (O2 47 47 19 3 0 58)
private theorem b47_4 : CertifiedRow ⟨47, 47, 20, 4, 0, some 56⟩ := (O2 47 47 20 4 0 56)
private theorem b47_5 : CertifiedRow ⟨47, 47, 21, 5, 0, some 52⟩ := (O2 47 47 21 5 0 52)
private theorem b47_6 : CertifiedRow ⟨47, 47, 22, 6, 0, some 35⟩ := (O2 47 47 22 6 0 35)
private theorem b48_1 : CertifiedRow ⟨48, 49, 19, 1, 0, some 61⟩ := (PL ⟨48,49,19,1,0,some 61,128367,[],.affine⟩)
private theorem b48_2 : CertifiedRow ⟨48, 49, 20, 2, 0, some 61⟩ := (O2 48 49 20 2 0 61)
private theorem b48_3 : CertifiedRow ⟨48, 49, 21, 3, 0, some 58⟩ := (O2 48 49 21 3 0 58)
private theorem b48_4 : CertifiedRow ⟨48, 49, 22, 4, 0, some 56⟩ := (O2 48 49 22 4 0 56)
private theorem b48_5 : CertifiedRow ⟨48, 49, 13, 5, 0, some 52⟩ := (O2 48 49 13 5 0 52)
private theorem b48_6 : CertifiedRow ⟨48, 49, 10, 6, 0, some 35⟩ := (O2 48 49 10 6 0 35)
private theorem b50_1 : CertifiedRow ⟨50, 51, 21, 1, 0, some 61⟩ := (PL ⟨50,51,21,1,0,some 61,128367,[],.affine⟩)
private theorem b50_2 : CertifiedRow ⟨50, 51, 22, 2, 0, some 61⟩ := (O2 50 51 22 2 0 61)
private theorem b50_3 : CertifiedRow ⟨50, 51, 23, 3, 0, some 58⟩ := (O2 50 51 23 3 0 58)
private theorem b50_4 : CertifiedRow ⟨50, 51, 15, 4, 0, some 56⟩ := (O2 50 51 15 4 0 56)
private theorem b50_5 : CertifiedRow ⟨50, 51, 12, 5, 0, some 52⟩ := (O2 50 51 12 5 0 52)
private theorem b50_6 : CertifiedRow ⟨50, 51, 10, 6, 0, some 35⟩ := (O2 50 51 10 6 0 35)
private theorem b52_1 : CertifiedRow ⟨52, 52, 22, 1, 0, some 61⟩ := (PL ⟨52,52,22,1,0,some 61,128367,[],.affine⟩)
private theorem b52_2 : CertifiedRow ⟨52, 52, 23, 2, 0, some 61⟩ := (O2 52 52 23 2 0 61)
private theorem b52_3 : CertifiedRow ⟨52, 52, 19, 3, 0, some 58⟩ := (O2 52 52 19 3 0 58)
private theorem b52_4 : CertifiedRow ⟨52, 52, 14, 4, 0, some 56⟩ := (O2 52 52 14 4 0 56)
private theorem b52_5 : CertifiedRow ⟨52, 52, 11, 5, 0, some 52⟩ := (O2 52 52 11 5 0 52)
private theorem b52_6 : CertifiedRow ⟨52, 52, 9, 6, 0, some 35⟩ := (O2 52 52 9 6 0 35)
private theorem b53_1 : CertifiedRow ⟨53, 53, 23, 1, 0, some 61⟩ := (PL ⟨53,53,23,1,0,some 61,128367,[],.affine⟩)
private theorem b53_2 : CertifiedRow ⟨53, 53, 24, 2, 0, some 61⟩ := (O2 53 53 24 2 0 61)
private theorem b53_3 : CertifiedRow ⟨53, 53, 18, 3, 0, some 58⟩ := (O2 53 53 18 3 0 58)
private theorem b53_4 : CertifiedRow ⟨53, 53, 13, 4, 0, some 56⟩ := (O2 53 53 13 4 0 56)
private theorem b53_5 : CertifiedRow ⟨53, 53, 11, 5, 0, some 52⟩ := (O2 53 53 11 5 0 52)
private theorem b53_6 : CertifiedRow ⟨53, 53, 9, 6, 0, some 35⟩ := (O2 53 53 9 6 0 35)
private theorem b54_1 : CertifiedRow ⟨54, 54, 24, 1, 0, some 61⟩ := (PL ⟨54,54,24,1,0,some 61,128367,[],.affine⟩)
private theorem b54_2 : CertifiedRow ⟨54, 54, 25, 2, 0, some 61⟩ := (O2 54 54 25 2 0 61)
private theorem b54_3 : CertifiedRow ⟨54, 54, 17, 3, 0, some 58⟩ := (O2 54 54 17 3 0 58)
private theorem b54_4 : CertifiedRow ⟨54, 54, 13, 4, 0, some 56⟩ := (O2 54 54 13 4 0 56)
private theorem b54_5 : CertifiedRow ⟨54, 54, 10, 5, 0, some 52⟩ := (O2 54 54 10 5 0 52)
private theorem b54_6 : CertifiedRow ⟨54, 54, 9, 6, 0, some 35⟩ := (O2 54 54 9 6 0 35)
private theorem b55_1 : CertifiedRow ⟨55, 55, 25, 1, 0, some 61⟩ := (PL ⟨55,55,25,1,0,some 61,128367,[],.affine⟩)
private theorem b55_2 : CertifiedRow ⟨55, 55, 26, 2, 0, some 61⟩ := (O2 55 55 26 2 0 61)
private theorem b55_3 : CertifiedRow ⟨55, 55, 16, 3, 0, some 58⟩ := (O2 55 55 16 3 0 58)
private theorem b55_4 : CertifiedRow ⟨55, 55, 13, 4, 0, some 56⟩ := (O2 55 55 13 4 0 56)
private theorem b55_5 : CertifiedRow ⟨55, 55, 10, 5, 0, some 52⟩ := (O2 55 55 10 5 0 52)
private theorem b55_6 : CertifiedRow ⟨55, 55, 8, 6, 0, some 35⟩ := (O2 55 55 8 6 0 35)
private theorem b56_1 : CertifiedRow ⟨56, 56, 26, 1, 0, some 61⟩ := (PL ⟨56,56,26,1,0,some 61,128367,[],.affine⟩)
private theorem b56_2 : CertifiedRow ⟨56, 56, 23, 2, 0, some 61⟩ := (O2 56 56 23 2 0 61)
private theorem b56_3 : CertifiedRow ⟨56, 56, 16, 3, 0, some 58⟩ := (O2 56 56 16 3 0 58)
private theorem b56_4 : CertifiedRow ⟨56, 56, 12, 4, 0, some 56⟩ := (O2 56 56 12 4 0 56)
private theorem b56_5 : CertifiedRow ⟨56, 56, 10, 5, 0, some 52⟩ := (O2 56 56 10 5 0 52)
private theorem b56_6 : CertifiedRow ⟨56, 56, 8, 6, 0, some 35⟩ := (O2 56 56 8 6 0 35)
private theorem b57_1 : CertifiedRow ⟨57, 57, 27, 1, 0, some 61⟩ := (PL ⟨57,57,27,1,0,some 61,128367,[],.affine⟩)
private theorem b57_2 : CertifiedRow ⟨57, 57, 21, 2, 0, some 61⟩ := (O2 57 57 21 2 0 61)
private theorem b57_3 : CertifiedRow ⟨57, 57, 15, 3, 0, some 58⟩ := (O2 57 57 15 3 0 58)
private theorem b57_4 : CertifiedRow ⟨57, 57, 12, 4, 0, some 56⟩ := (O2 57 57 12 4 0 56)
private theorem b57_5 : CertifiedRow ⟨57, 57, 10, 5, 0, some 52⟩ := (O2 57 57 10 5 0 52)
private theorem b57_6 : CertifiedRow ⟨57, 57, 8, 6, 0, some 35⟩ := (O2 57 57 8 6 0 35)
private theorem b58_1 : CertifiedRow ⟨58, 58, 28, 1, 0, some 61⟩ := (PL ⟨58,58,28,1,0,some 61,128367,[],.affine⟩)
private theorem b58_2 : CertifiedRow ⟨58, 58, 20, 2, 0, some 61⟩ := (O2 58 58 20 2 0 61)
private theorem b58_3 : CertifiedRow ⟨58, 58, 15, 3, 0, some 58⟩ := (O2 58 58 15 3 0 58)
private theorem b58_4 : CertifiedRow ⟨58, 58, 12, 4, 0, some 56⟩ := (O2 58 58 12 4 0 56)
private theorem b58_5 : CertifiedRow ⟨58, 58, 10, 5, 0, some 52⟩ := (O2 58 58 10 5 0 52)
private theorem b58_6 : CertifiedRow ⟨58, 58, 8, 6, 0, some 35⟩ := (O2 58 58 8 6 0 35)
private theorem b59_1 : CertifiedRow ⟨59, 59, 29, 1, 0, some 61⟩ := (PL ⟨59,59,29,1,0,some 61,128367,[],.affine⟩)
private theorem b59_2 : CertifiedRow ⟨59, 59, 19, 2, 0, some 61⟩ := (O2 59 59 19 2 0 61)
private theorem b59_3 : CertifiedRow ⟨59, 59, 15, 3, 0, some 58⟩ := (O2 59 59 15 3 0 58)
private theorem b59_4 : CertifiedRow ⟨59, 59, 12, 4, 0, some 56⟩ := (O2 59 59 12 4 0 56)
private theorem b59_5 : CertifiedRow ⟨59, 59, 9, 5, 0, some 52⟩ := (O2 59 59 9 5 0 52)
private theorem b59_6 : CertifiedRow ⟨59, 59, 8, 6, 0, some 35⟩ := (O2 59 59 8 6 0 35)
private theorem b60_1 : CertifiedRow ⟨60, 60, 30, 1, 0, some 61⟩ := (PL ⟨60,60,30,1,0,some 61,128367,[],.affine⟩)
private theorem b60_2 : CertifiedRow ⟨60, 60, 19, 2, 0, some 61⟩ := (O2 60 60 19 2 0 61)
private theorem b60_3 : CertifiedRow ⟨60, 60, 14, 3, 0, some 58⟩ := (O2 60 60 14 3 0 58)
private theorem b60_4 : CertifiedRow ⟨60, 60, 11, 4, 0, some 56⟩ := (O2 60 60 11 4 0 56)
private theorem b60_5 : CertifiedRow ⟨60, 60, 9, 5, 0, some 52⟩ := (O2 60 60 9 5 0 52)
private theorem b60_6 : CertifiedRow ⟨60, 60, 8, 6, 0, some 35⟩ := (O2 60 60 8 6 0 35)
private theorem b61_1 : CertifiedRow ⟨61, 61, 28, 1, 0, some 61⟩ := (PL ⟨61,61,28,1,0,some 61,128367,[],.affine⟩)
private theorem b61_2 : CertifiedRow ⟨61, 61, 18, 2, 0, some 61⟩ := (O2 61 61 18 2 0 61)
private theorem b61_3 : CertifiedRow ⟨61, 61, 14, 3, 0, some 58⟩ := (O2 61 61 14 3 0 58)
private theorem b61_4 : CertifiedRow ⟨61, 61, 11, 4, 0, some 56⟩ := (O2 61 61 11 4 0 56)
private theorem b61_5 : CertifiedRow ⟨61, 61, 9, 5, 0, some 52⟩ := (O2 61 61 9 5 0 52)
private theorem b61_6 : CertifiedRow ⟨61, 61, 8, 6, 0, some 35⟩ := (O2 61 61 8 6 0 35)
private theorem b62_1 : T 62 62 26 1 0 := (join (PL ⟨62,62,26,1,0,some 95,128367,[],.affine⟩) (L0 (e0:=62) (e1:=62) (c:=26) (a:=1) (s0:=96) Leaves.lbank_62_1_25_96 Leaves.lbank_62_1_25_96_ok 472522 18478 Leaves.lf_62_1_25_96))
private theorem b62_2 : T 62 62 18 2 0 := (join (O2 62 62 18 2 0 80) (join (PL ⟨62,62,18,2,81,some 89,256735,[],.surface⟩) (L0 (e0:=62) (e1:=62) (c:=18) (a:=2) (s0:=90) Leaves.lbank_62_2_16_90 Leaves.lbank_62_2_16_90_ok 475358 15642 Leaves.lf_62_2_16_90)))
private theorem b62_3 : T 62 62 14 3 0 := (join (O2 62 62 14 3 0 80) (join (PL ⟨62,62,14,3,81,some 95,385103,[],.marked⟩) (L0 (e0:=62) (e1:=62) (c:=14) (a:=3) (s0:=96) Leaves.lbank_62_3_11_96 Leaves.lbank_62_3_11_96_ok 474553 16447 Leaves.lf_62_3_11_96)))
private theorem b62_4 : T 62 62 11 4 0 := (join (O2 62 62 11 4 0 80) (join (PL ⟨62,62,11,4,81,some 95,513471,[],.marked⟩) (L0 (e0:=62) (e1:=62) (c:=11) (a:=4) (s0:=96) Leaves.lbank_62_4_7_96 Leaves.lbank_62_4_7_96_ok 474726 16274 Leaves.lf_62_4_7_96)))
private theorem b62_5 : T 62 62 9 5 0 := (join (O2 62 62 9 5 0 74) (join (PL ⟨62,62,9,5,75,some 95,641839,[],.marked⟩) (L0 (e0:=62) (e1:=62) (c:=9) (a:=5) (s0:=96) Leaves.lbank_62_5_4_96 Leaves.lbank_62_5_4_96_ok 474287 16713 Leaves.lf_62_5_4_96)))
private theorem b62_6 : T 62 62 7 6 0 := (join (O2 62 62 7 6 0 66) (join (PL ⟨62,62,7,6,67,some 101,770207,[],.marked⟩) (L0 (e0:=62) (e1:=62) (c:=7) (a:=6) (s0:=102) Leaves.lbank_62_6_1_102 Leaves.lbank_62_6_1_102_ok 471292 19708 Leaves.lf_62_6_1_102)))
private theorem b63_1 : T 63 63 25 1 0 := (join (PL ⟨63,63,25,1,0,some 89,128367,[],.affine⟩) (L0 (e0:=63) (e1:=63) (c:=25) (a:=1) (s0:=90) Leaves.lbank_63_1_24_90 Leaves.lbank_63_1_24_90_ok 474171 16829 Leaves.lf_63_1_24_90))
private theorem b63_2 : T 63 63 18 2 0 := (join (O2 63 63 18 2 0 80) (join (PL ⟨63,63,18,2,81,some 89,256735,[],.surface⟩) (L0 (e0:=63) (e1:=63) (c:=18) (a:=2) (s0:=90) Leaves.lbank_63_2_16_90 Leaves.lbank_63_2_16_90_ok 475345 15655 Leaves.lf_63_2_16_90)))
private theorem b63_3 : T 63 63 14 3 0 := (join (O2 63 63 14 3 0 80) (join (PL ⟨63,63,14,3,81,some 89,385103,[],.marked⟩) (L0 (e0:=63) (e1:=63) (c:=14) (a:=3) (s0:=90) Leaves.lbank_63_3_11_90 Leaves.lbank_63_3_11_90_ok 475737 15263 Leaves.lf_63_3_11_90)))
private theorem b63_4 : T 63 63 11 4 0 := (join (O2 63 63 11 4 0 80) (join (PL ⟨63,63,11,4,81,some 95,513471,[],.marked⟩) (L0 (e0:=63) (e1:=63) (c:=11) (a:=4) (s0:=96) Leaves.lbank_63_4_7_96 Leaves.lbank_63_4_7_96_ok 474866 16134 Leaves.lf_63_4_7_96)))
private theorem b63_5 : T 63 63 9 5 0 := (join (O2 63 63 9 5 0 74) (join (PL ⟨63,63,9,5,75,some 95,641839,[],.marked⟩) (L0 (e0:=63) (e1:=63) (c:=9) (a:=5) (s0:=96) Leaves.lbank_63_5_4_96 Leaves.lbank_63_5_4_96_ok 474358 16642 Leaves.lf_63_5_4_96)))
private theorem b63_6 : T 63 63 7 6 0 := (join (O2 63 63 7 6 0 66) (join (PL ⟨63,63,7,6,67,some 95,770207,[],.marked⟩) (L0 (e0:=63) (e1:=63) (c:=7) (a:=6) (s0:=96) Leaves.lbank_63_6_1_96 Leaves.lbank_63_6_1_96_ok 471248 19752 Leaves.lf_63_6_1_96)))
private theorem b64_1 : T 64 69 24 1 0 := (join (PL ⟨64,69,24,1,0,some 89,128367,[],.affine⟩) (L0 (e0:=64) (e1:=69) (c:=24) (a:=1) (s0:=90) Leaves.lbank_64_1_23_90 Leaves.lbank_64_1_23_90_ok 474599 16401 Leaves.lf_64_1_23_90))
private theorem b64_2 : T 64 69 17 2 0 := (join (O2 64 69 17 2 0 80) (join (PL ⟨64,69,17,2,81,some 89,256735,[],.surface⟩) (L0 (e0:=64) (e1:=69) (c:=17) (a:=2) (s0:=90) Leaves.lbank_64_2_15_90 Leaves.lbank_64_2_15_90_ok 475639 15361 Leaves.lf_64_2_15_90)))
private theorem b64_3 : T 64 69 13 3 0 := (join (O2 64 69 13 3 0 80) (join (PL ⟨64,69,13,3,81,some 89,385103,[],.surface⟩) (L0 (e0:=64) (e1:=69) (c:=13) (a:=3) (s0:=90) Leaves.lbank_64_3_10_90 Leaves.lbank_64_3_10_90_ok 475956 15044 Leaves.lf_64_3_10_90)))
private theorem b64_4 : T 64 69 11 4 0 := (join (O2 64 69 11 4 0 80) (join (PL ⟨64,69,11,4,81,some 89,513471,[],.surface⟩) (L0 (e0:=64) (e1:=69) (c:=11) (a:=4) (s0:=90) Leaves.lbank_64_4_7_90 Leaves.lbank_64_4_7_90_ok 476002 14998 Leaves.lf_64_4_7_90)))
private theorem b64_5 : T 64 69 9 5 0 := (join (O2 64 69 9 5 0 74) (join (PL ⟨64,69,9,5,75,some 95,641839,[],.surface⟩) (L0 (e0:=64) (e1:=69) (c:=9) (a:=5) (s0:=96) Leaves.lbank_64_5_4_96 Leaves.lbank_64_5_4_96_ok 474389 16611 Leaves.lf_64_5_4_96)))
private theorem b64_6 : T 64 69 7 6 0 := (join (O2 64 69 7 6 0 66) (join (PL ⟨64,69,7,6,67,some 95,770207,[],.surface⟩) (L0 (e0:=64) (e1:=69) (c:=7) (a:=6) (s0:=96) Leaves.lbank_64_6_1_96 Leaves.lbank_64_6_1_96_ok 471302 19698 Leaves.lf_64_6_1_96)))
private theorem b70_1 : T 70 74 21 1 0 := (join (PL ⟨70,74,21,1,0,some 77,128367,[],.affine⟩) (L0 (e0:=70) (e1:=74) (c:=21) (a:=1) (s0:=78) Leaves.lbank_70_1_20_78 Leaves.lbank_70_1_20_78_ok 478185 12815 Leaves.lf_70_1_20_78))
private theorem b70_2 : T 70 74 16 2 0 := (join (O2 70 74 16 2 0 80) (join (PL ⟨70,74,16,2,81,some 83,256735,[],.surface⟩) (L0 (e0:=70) (e1:=74) (c:=16) (a:=2) (s0:=84) Leaves.lbank_70_2_14_84 Leaves.lbank_70_2_14_84_ok 477553 13447 Leaves.lf_70_2_14_84)))
private theorem b70_3 : T 70 74 13 3 0 := (join (O2 70 74 13 3 0 80) (join (PL ⟨70,74,13,3,81,some 83,385103,[],.surface⟩) (L0 (e0:=70) (e1:=74) (c:=13) (a:=3) (s0:=84) Leaves.lbank_70_3_10_84 Leaves.lbank_70_3_10_84_ok 477616 13384 Leaves.lf_70_3_10_84)))
private theorem b70_4 : T 70 74 10 4 0 := (join (O2 70 74 10 4 0 80) (join (PL ⟨70,74,10,4,81,some 83,513471,[],.surface⟩) (L0 (e0:=70) (e1:=74) (c:=10) (a:=4) (s0:=84) Leaves.lbank_70_4_6_84 Leaves.lbank_70_4_6_84_ok 477007 13993 Leaves.lf_70_4_6_84)))
private theorem b70_5 : T 70 74 8 5 0 := (join (O2 70 74 8 5 0 74) (join (PL ⟨70,74,8,5,75,some 83,641839,[],.surface⟩) (L0 (e0:=70) (e1:=74) (c:=8) (a:=5) (s0:=84) Leaves.lbank_70_5_3_84 Leaves.lbank_70_5_3_84_ok 475208 15792 Leaves.lf_70_5_3_84)))
private theorem b70_6 : T 70 74 7 6 0 := (join (O2 70 74 7 6 0 66) (join (PL ⟨70,74,7,6,67,some 83,770207,[],.surface⟩) (L0 (e0:=70) (e1:=74) (c:=7) (a:=6) (s0:=84) Leaves.lbank_70_6_1_84 Leaves.lbank_70_6_1_84_ok 472392 18608 Leaves.lf_70_6_1_84)))
private theorem b75_1 : T 75 79 20 1 0 := (join (PL ⟨75,79,20,1,0,some 77,128367,[],.affine⟩) (L0 (e0:=75) (e1:=79) (c:=20) (a:=1) (s0:=78) Leaves.lbank_75_1_19_78 Leaves.lbank_75_1_19_78_ok 478881 12119 Leaves.lf_75_1_19_78))
private theorem b75_2 : T 75 79 15 2 0 := (join (O2 75 79 15 2 0 77) (L0 (e0:=75) (e1:=79) (c:=15) (a:=2) (s0:=78) Leaves.lbank_75_2_13_78 Leaves.lbank_75_2_13_78_ok 479075 11925 Leaves.lf_75_2_13_78))
private theorem b75_3 : T 75 79 12 3 0 := (join (O2 75 79 12 3 0 77) (L0 (e0:=75) (e1:=79) (c:=12) (a:=3) (s0:=78) Leaves.lbank_75_3_9_78 Leaves.lbank_75_3_9_78_ok 478537 12463 Leaves.lf_75_3_9_78))
private theorem b75_4 : T 75 79 10 4 0 := (join (O2 75 79 10 4 0 80) (join (PL ⟨75,79,10,4,81,some 83,513471,[],.surface⟩) (L0 (e0:=75) (e1:=79) (c:=10) (a:=4) (s0:=84) Leaves.lbank_75_4_6_84 Leaves.lbank_75_4_6_84_ok 477085 13915 Leaves.lf_75_4_6_84)))
private theorem b75_5 : T 75 79 8 5 0 := (join (O2 75 79 8 5 0 74) (join (PL ⟨75,79,8,5,75,some 83,641839,[],.surface⟩) (L0 (e0:=75) (e1:=79) (c:=8) (a:=5) (s0:=84) Leaves.lbank_75_5_3_84 Leaves.lbank_75_5_3_84_ok 475467 15533 Leaves.lf_75_5_3_84)))
private theorem b75_6 : T 75 79 6 6 0 := (join (O2 75 79 6 6 0 66) (join (PL ⟨75,79,6,6,67,some 77,770207,[],.surface⟩) (L0 (e0:=75) (e1:=79) (c:=6) (a:=6) (s0:=78) Leaves.lbank_75_6_0_78 Leaves.lbank_75_6_0_78_ok 471948 19052 Leaves.lf_75_6_0_78)))
private theorem b80_1 : T 80 900 19 1 0 := (join (PL ⟨80,900,19,1,0,some 71,128367,[],.affine⟩) (L0 (e0:=80) (e1:=900) (c:=19) (a:=1) (s0:=72) Leaves.lbank_80_1_18_72 Leaves.lbank_80_1_18_72_ok 480373 10627 Leaves.lf_80_1_18_72))
private theorem b80_2 : T 80 900 15 2 0 := (join (O2 80 900 15 2 0 77) (L0 (e0:=80) (e1:=900) (c:=15) (a:=2) (s0:=78) Leaves.lbank_80_2_13_78 Leaves.lbank_80_2_13_78_ok 479457 11543 Leaves.lf_80_2_13_78))
private theorem b80_3 : T 80 900 12 3 0 := (join (O2 80 900 12 3 0 77) (L0 (e0:=80) (e1:=900) (c:=12) (a:=3) (s0:=78) Leaves.lbank_80_3_9_78 Leaves.lbank_80_3_9_78_ok 478631 12369 Leaves.lf_80_3_9_78))
private theorem b80_4 : T 80 900 9 4 0 := (join (O2 80 900 9 4 0 77) (L0 (e0:=80) (e1:=900) (c:=9) (a:=4) (s0:=78) Leaves.lbank_80_4_5_78 Leaves.lbank_80_4_5_78_ok 477511 13489 Leaves.lf_80_4_5_78))
private theorem b80_5 : T 80 900 8 5 0 := (join (O2 80 900 8 5 0 74) (join (PL ⟨80,900,8,5,75,some 77,641839,[],.excluded⟩) (L0 (e0:=80) (e1:=900) (c:=8) (a:=5) (s0:=78) Leaves.lbank_80_5_3_78 Leaves.lbank_80_5_3_78_ok 475868 15132 Leaves.lf_80_5_3_78)))
private theorem b80_6 : T 80 900 6 6 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=90) (join (O2 80 89 6 6 0 66) (join (PL ⟨80,89,6,6,67,some 71,770207,[],.surface⟩) (L0 (e0:=80) (e1:=89) (c:=6) (a:=6) (s0:=72) Leaves.lbank_80_6_0_72 Leaves.lbank_80_6_0_72_ok 471922 19078 Leaves.lf_80_6_0_72))) (join (O2 90 900 6 6 0 59) (L0 (e0:=90) (e1:=900) (c:=6) (a:=6) (s0:=60) Leaves.lbank_90_6_0_60 Leaves.lbank_90_6_0_60_ok 439510 51490 Leaves.lf_90_6_0_60)))
theorem catalogue : Catalogue book_82 mWidY_82 mDeg_82 where
  p31_1 := b31_1
  p31_2 := b31_2
  p31_3 := b31_3
  p31_4 := b31_4
  p31_5 := b31_5
  p31_6 := b31_6
  p33_1 := b33_1
  p33_2 := b33_2
  p33_3 := b33_3
  p33_4 := b33_4
  p33_5 := b33_5
  p33_6 := b33_6
  p36_1 := b36_1
  p36_2 := b36_2
  p36_3 := b36_3
  p36_4 := b36_4
  p36_5 := b36_5
  p36_6 := b36_6
  p39_1 := b39_1
  p39_2 := b39_2
  p39_3 := b39_3
  p39_4 := b39_4
  p39_5 := b39_5
  p39_6 := b39_6
  p41_1 := b41_1
  p41_2 := b41_2
  p41_3 := b41_3
  p41_4 := b41_4
  p41_5 := b41_5
  p41_6 := b41_6
  p43_1 := b43_1
  p43_2 := b43_2
  p43_3 := b43_3
  p43_4 := b43_4
  p43_5 := b43_5
  p43_6 := b43_6
  p45_1 := b45_1
  p45_2 := b45_2
  p45_3 := b45_3
  p45_4 := b45_4
  p45_5 := b45_5
  p45_6 := b45_6
  p47_1 := b47_1
  p47_2 := b47_2
  p47_3 := b47_3
  p47_4 := b47_4
  p47_5 := b47_5
  p47_6 := b47_6
  p48_1 := b48_1
  p48_2 := b48_2
  p48_3 := b48_3
  p48_4 := b48_4
  p48_5 := b48_5
  p48_6 := b48_6
  p50_1 := b50_1
  p50_2 := b50_2
  p50_3 := b50_3
  p50_4 := b50_4
  p50_5 := b50_5
  p50_6 := b50_6
  p52_1 := b52_1
  p52_2 := b52_2
  p52_3 := b52_3
  p52_4 := b52_4
  p52_5 := b52_5
  p52_6 := b52_6
  p53_1 := b53_1
  p53_2 := b53_2
  p53_3 := b53_3
  p53_4 := b53_4
  p53_5 := b53_5
  p53_6 := b53_6
  p54_1 := b54_1
  p54_2 := b54_2
  p54_3 := b54_3
  p54_4 := b54_4
  p54_5 := b54_5
  p54_6 := b54_6
  p55_1 := b55_1
  p55_2 := b55_2
  p55_3 := b55_3
  p55_4 := b55_4
  p55_5 := b55_5
  p55_6 := b55_6
  p56_1 := b56_1
  p56_2 := b56_2
  p56_3 := b56_3
  p56_4 := b56_4
  p56_5 := b56_5
  p56_6 := b56_6
  p57_1 := b57_1
  p57_2 := b57_2
  p57_3 := b57_3
  p57_4 := b57_4
  p57_5 := b57_5
  p57_6 := b57_6
  p58_1 := b58_1
  p58_2 := b58_2
  p58_3 := b58_3
  p58_4 := b58_4
  p58_5 := b58_5
  p58_6 := b58_6
  p59_1 := b59_1
  p59_2 := b59_2
  p59_3 := b59_3
  p59_4 := b59_4
  p59_5 := b59_5
  p59_6 := b59_6
  p60_1 := b60_1
  p60_2 := b60_2
  p60_3 := b60_3
  p60_4 := b60_4
  p60_5 := b60_5
  p60_6 := b60_6
  p61_1 := b61_1
  p61_2 := b61_2
  p61_3 := b61_3
  p61_4 := b61_4
  p61_5 := b61_5
  p61_6 := b61_6
  p62_1 := b62_1
  p62_2 := b62_2
  p62_3 := b62_3
  p62_4 := b62_4
  p62_5 := b62_5
  p62_6 := b62_6
  p63_1 := b63_1
  p63_2 := b63_2
  p63_3 := b63_3
  p63_4 := b63_4
  p63_5 := b63_5
  p63_6 := b63_6
  p64_1 := b64_1
  p64_2 := b64_2
  p64_3 := b64_3
  p64_4 := b64_4
  p64_5 := b64_5
  p64_6 := b64_6
  p70_1 := b70_1
  p70_2 := b70_2
  p70_3 := b70_3
  p70_4 := b70_4
  p70_5 := b70_5
  p70_6 := b70_6
  p75_1 := b75_1
  p75_2 := b75_2
  p75_3 := b75_3
  p75_4 := b75_4
  p75_5 := b75_5
  p75_6 := b75_6
  p80_1 := b80_1
  p80_2 := b80_2
  p80_3 := b80_3
  p80_4 := b80_4
  p80_5 := b80_5
  p80_6 := b80_6
end Book_82
end
end Koala6978.Mid80.Books

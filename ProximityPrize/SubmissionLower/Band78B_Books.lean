import ProximityPrize.SubmissionLower.Band78B_SpreadWide
import ProximityPrize.SubmissionLower.Band78B_OrdSources
import ProximityPrize.SubmissionLower.Band78B_Leaves

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Koala6978.Band78B.Books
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
open Koala6978.Band78B.Classification (grade content maxGraph band band_top lower_bound graph_above)
open Koala6978.Band78B.OrdSources
open Koala6978.Band78B
open scoped Classical

def upperN (cap : ℕ) : ℕ → ℕ
  | 0 => 32
  | 1 => 33
  | 2 => 34
  | 3 => 35
  | 4 => 36
  | 5 => 37
  | 6 => 38
  | 7 => 39
  | 8 => 40
  | 9 => 41
  | 10 => 42
  | 11 => 43
  | 12 => 45
  | 13 => 47
  | 14 => 49
  | 15 => 51
  | 16 => 53
  | 17 => 55
  | 18 => 57
  | 19 => 59
  | _ => cap
def upper (cap : ℕ) (b : Fin 21) : ℕ := upperN cap b.val

theorem upper_band {e cap : ℕ} (room : e ≤ cap) : e ≤ upper cap (band e) := by
  rcases Nat.lt_or_ge e 32 with h0 | h0
  · exact (Nat.le_of_lt_succ (Nat.lt_succ_of_lt h0)).trans (by unfold band; rw [ite_eq_left (by omega)]; show 32 ≤ 32; decide)
  rcases Nat.lt_or_ge e 60 with hl | hl
  · interval_cases e
    · show 32 ≤ 32; decide
    · show 33 ≤ 33; decide
    · show 34 ≤ 34; decide
    · show 35 ≤ 35; decide
    · show 36 ≤ 36; decide
    · show 37 ≤ 37; decide
    · show 38 ≤ 38; decide
    · show 39 ≤ 39; decide
    · show 40 ≤ 40; decide
    · show 41 ≤ 41; decide
    · show 42 ≤ 42; decide
    · show 43 ≤ 43; decide
    · show 44 ≤ 45; decide
    · show 45 ≤ 45; decide
    · show 46 ≤ 47; decide
    · show 47 ≤ 47; decide
    · show 48 ≤ 49; decide
    · show 49 ≤ 49; decide
    · show 50 ≤ 51; decide
    · show 51 ≤ 51; decide
    · show 52 ≤ 53; decide
    · show 53 ≤ 53; decide
    · show 54 ≤ 55; decide
    · show 55 ≤ 55; decide
    · show 56 ≤ 57; decide
    · show 57 ≤ 57; decide
    · show 58 ≤ 59; decide
    · show 59 ≤ 59; decide
  · rw [band_top hl]; exact room

def Catalogue (m : Book) (mWidY g : ℕ) : Prop :=
  ∀ (b : Fin 21) (a : ℕ), 0 < a → a ≤ maxGraph b →
    Tail env 2388 2406 target m mWidY g (grade b) (upper g b) (content b) a 0

theorem count_catalogue {m : Book} {mWidY g : ℕ} (valid : Catalogue m mWidY g)
    (small : pricesS2 target m mWidY 31 = true) (char : 61 * m.seedMass < p)
    {u del} {M : Model u del} {Γ} (F : Family M Γ) {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env m.fee m.ordinateCredit m.seedCredit g m.seedMass mWidY)
    (loH : 2388 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2406)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) : Γ.card ≤ target := by
  have hi2733 : M.overhead.toNat ≤ 2798 := hiH.trans (by decide)
  by_cases tiny : P.projected.natDegree ≤ 31
  · exact count_small_s2 small (by decide) char F Crt P hi2733 tiny
  have large : 32 ≤ P.projected.natDegree := by omega
  have project : K1_14_3.ProjectedProduct P.parents P.projected := by
    rcases P.project with actual | ⟨_, zero⟩
    · exact actual
    · rw [zero, natDegree_one] at large; omega
  have nonempty : P.parents.Nonempty := by
    by_contra empty
    have dvd := NativeOrdinateMass.divides_of_member (D := 1) project (fun q h => False.elim (empty ⟨q, h⟩))
    have zero := natDegree_le_of_dvd dvd (one_ne_zero : (1 : K1_14.Equation) ≠ 0)
    simp only [natDegree_one] at zero; omega
  obtain ⟨G, gp, cap, ctrl⟩ :=
    graph_above Crt (Far6969RescueGeometry.word M) loH hiH P.parents nonempty P.geo P.terminal project large
  obtain ⟨N⟩ := PadeNativeQuotient.exists_native gp
  obtain ⟨physical⟩ := HelperPhysicalModel.exists_model Crt (NativeWitnessBank.irreducible N gp)
    (by rw [NativeGraphMarks.slope_degree N gp]; decide)
  let b := band P.projected.natDegree
  let x : Context env 2388 2406 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
    content b, ctrl, by decide, by decide, loH, hiH, noPole, res⟩
  have positive : 0 < G.graphDegree := by
    unfold Pade.Row.graphDegree; exact (Nat.zero_lt_succ _).trans_le (le_max_left ..)
  exact valid b G.graphDegree positive cap x ⟨lower_bound large, upper_band P.degree_cap,
    rfl, rfl, Nat.zero_le _, by simp⟩


private abbrev lb0 := Leaves.lbank_2739_3813_828_259000
private abbrev lb0_ok := Leaves.lbank_2739_3813_828_259000_ok
private abbrev lb1 := Leaves.lbank_2978_4145_900_259000
private abbrev lb1_ok := Leaves.lbank_2978_4145_900_259000_ok
private abbrev lb2 := Leaves.lbank_2501_3481_756_259000
private abbrev lb2_ok := Leaves.lbank_2501_3481_756_259000_ok
private abbrev lb3 := Leaves.lbank_2263_3150_684_259000
private abbrev lb3_ok := Leaves.lbank_2263_3150_684_259000_ok
private abbrev lb4 := Leaves.lbank_2268_3150_684_259000
private abbrev lb4_ok := Leaves.lbank_2268_3150_684_259000_ok

def book_0 : Book := ⟨169608418113697077, 6200, 32000000000000, 1450000000000⟩
abbrev mWidY_0 : ℕ := 3100
abbrev mDeg_0 : ℕ := 950

namespace Book_0
private abbrev T := Tail env 2388 2406 target book_0 mWidY_0 mDeg_0
private theorem PL (b : Row env 2388 2406)
    (ok : b.check target book_0 mWidY_0 mDeg_0 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2388 2406 target book_0 mWidY_0 mDeg_0 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2406 2388 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2388) ≤ bk.shape.m * 179623 := by decide) (h7 : bk.shape.J < 131071 - 2406 := by decide)
    (h8 : bk.shape.m * 179623 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179623 := by decide) :
    Done env 2388 2406 target book_0 mWidY_0 mDeg_0 r :=
  power_rect_bank (env := env) (first := 2388) (last := 2406) (target := target) (m := book_0) (mWidY := mWidY_0) (g := mDeg_0) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_0 mWidY_0 mDeg_0 e0 c a s1 = true := by decide +kernel) :
    Done env 2388 2406 target book_0 mWidY_0 mDeg_0 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_0) (mWidY := mWidY_0) (g := mDeg_0) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem JM {e0 e1 c a s0 : ℕ} (s1 : ℕ) (sr : Source env 2388 2406) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.marked⟩ : Row env 2388 2406).check target book_0 mWidY_0 mDeg_0 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.marked⟩ ok wt trivial) tl
private theorem JS {e0 e1 c a s0 : ℕ} (s1 : ℕ) (sr : Source env 2388 2406) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.surface⟩ : Row env 2388 2406).check target book_0 mWidY_0 mDeg_0 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.surface⟩ ok wt trivial) tl
private theorem JA {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.ambient⟩ : Row env 2388 2406).check target book_0 mWidY_0 mDeg_0 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.ambient⟩ ok wt trivial) tl
private theorem JAF {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.affine⟩ : Row env 2388 2406).check target book_0 mWidY_0 mDeg_0 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.affine⟩ ok wt trivial) tl
private theorem JO {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_0 mWidY_0 mDeg_0 e0 c a s1 = true := by decide +kernel) : T e0 e1 c a s0 :=
  join (O2 e0 e1 c a s0 s1 h1 h2 h3 h4 h5) tl
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128665 - 1) loS shS)) 2406 2388 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2388) ≤ bk.shape.m * 179623 := by decide) (h7 : bk.shape.J < 131071 - 2406 := by decide)
    (h8 : bk.shape.m * 179623 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179623 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128665 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b0_1 : T 32 32 14 1 0 := JAF 140 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_32_14_1)
private theorem b0_2 : T 32 32 14 2 0 := PL ⟨32,32,14,2,0,none,257329,[],.marked⟩
private theorem b0_3 : T 32 32 14 3 0 := PL ⟨32,32,14,3,0,none,385994,[],.marked⟩
private theorem b0_4 : T 32 32 14 4 0 := PL ⟨32,32,14,4,0,none,514659,[],.marked⟩
private theorem b0_5 : T 32 32 14 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 45 src_5_32 (JM 139 src_5_114 (JM 402 src_5_148 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_32_14_5))))))
private theorem b0_6 : T 32 32 14 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 582 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_32_14_6))))))))))
private theorem b0_7 : T 32 32 14 7 0 := JA 0 (JM 11 src_7_9 (JM 27 src_7_24 (JM 49 src_7_80 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 982 src_7_288 (L0 lb1 lb1_ok 184000 75000 Leaves.lf_32_14_7))))))))))
private theorem b1_1 : T 33 33 15 1 0 := JAF 140 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_33_15_1)
private theorem b1_2 : T 33 33 15 2 0 := JO 38 (JM 39 src_2_24 (JM 41 src_2_25 (JM 49 src_2_27 (JM 178 src_2_39 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_33_15_2)))))
private theorem b1_3 : T 33 33 15 3 0 := PL ⟨33,33,15,3,0,none,385994,[],.marked⟩
private theorem b1_4 : T 33 33 15 4 0 := JO 23 (JM 27 src_4_21 (JM 49 src_4_29 (JM 284 src_4_86 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_33_15_4))))
private theorem b1_5 : T 33 33 15 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 45 src_5_32 (JM 139 src_5_114 (JM 394 src_5_148 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_33_15_5))))))
private theorem b1_6 : T 33 33 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 564 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_33_15_6))))))))))
private theorem b1_7 : T 33 33 15 7 0 := JA 0 (JS 11 src_7_9 (JM 15 src_7_24 (JM 27 src_7_37 (JM 49 src_7_80 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 938 src_7_288 (L0 lb1 lb1_ok 184000 75000 Leaves.lf_33_15_7)))))))))))
private theorem b2_1 : T 34 34 15 1 0 := JAF 126 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_34_15_1)
private theorem b2_2 : T 34 34 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 154 src_2_50 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_34_15_2))))))
private theorem b2_3 : T 34 34 15 3 0 := PL ⟨34,34,15,3,0,none,385994,[],.marked⟩
private theorem b2_4 : T 34 34 15 4 0 := JO 23 (JM 27 src_4_21 (JM 45 src_4_29 (JM 230 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_34_15_4))))
private theorem b2_5 : T 34 34 15 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 37 src_5_35 (JM 108 src_5_95 (JM 306 src_5_141 (L0 lb0 lb0_ok 231000 28000 Leaves.lf_34_15_5))))))
private theorem b2_6 : T 34 34 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 404 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_34_15_6))))))))))
private theorem b2_7 : T 34 34 15 7 0 := JA 0 (JS 11 src_7_9 (JM 15 src_7_24 (JM 23 src_7_37 (JM 33 src_7_66 (JM 49 src_7_137 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 596 src_7_286 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_34_15_7))))))))))))
private theorem b3_1 : T 35 35 15 1 0 := JAF 114 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_35_15_1)
private theorem b3_2 : T 35 35 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 136 src_2_50 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_35_15_2))))))
private theorem b3_3 : T 35 35 15 3 0 := PL ⟨35,35,15,3,0,none,385994,[],.marked⟩
private theorem b3_4 : T 35 35 15 4 0 := JO 23 (JM 27 src_4_21 (JM 41 src_4_29 (JM 194 src_4_78 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_4))))
private theorem b3_5 : T 35 35 15 5 0 := JO 19 (JM 23 src_5_27 (JM 30 src_5_35 (JM 74 src_5_51 (JM 244 src_5_130 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_5)))))
private theorem b3_6 : T 35 35 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 316 src_6_234 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_35_15_6)))))))))
private theorem b3_7 : T 35 35 15 7 0 := JA 0 (JS 11 src_7_9 (JM 15 src_7_24 (JM 19 src_7_37 (JM 23 src_7_52 (JM 30 src_7_66 (JM 39 src_7_106 (JM 49 src_7_185 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 414 src_7_286 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_35_15_7))))))))))))))
private theorem b4_1 : T 36 36 15 1 0 := JAF 106 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_36_15_1)
private theorem b4_2 : T 36 36 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 124 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_36_15_2)))))))
private theorem b4_3 : T 36 36 15 3 0 := PL ⟨36,36,15,3,0,none,385994,[],.marked⟩
private theorem b4_4 : T 36 36 15 4 0 := JO 23 (JM 27 src_4_21 (JM 37 src_4_29 (JM 170 src_4_70 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_36_15_4))))
private theorem b4_5 : T 36 36 15 5 0 := JO 19 (JM 23 src_5_27 (JM 32 src_5_35 (JM 74 src_5_65 (JM 202 src_5_130 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_36_15_5)))))
private theorem b4_6 : T 36 36 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 27 src_6_37 (JM 41 src_6_55 (JM 74 src_6_159 (JM 139 src_6_196 (JM 256 src_6_220 (L0 lb0 lb0_ok 231000 28000 Leaves.lf_36_15_6)))))))))
private theorem b5_1 : T 37 37 15 1 0 := JAF 98 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_37_15_1)
private theorem b5_2 : T 37 37 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 112 src_2_50 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_37_15_2)))))))
private theorem b5_3 : T 37 37 15 3 0 := JO 33 (JM 34 src_3_14 (JM 39 src_3_18 (JM 132 src_3_30 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_37_15_3))))
private theorem b5_4 : T 37 37 15 4 0 := JO 27 (JM 29 src_4_29 (JM 45 src_4_34 (JM 152 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_4))))
private theorem b5_5 : T 37 37 15 5 0 := JO 19 (JM 23 src_5_27 (JM 29 src_5_35 (JM 62 src_5_47 (JM 174 src_5_128 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_5)))))
private theorem b5_6 : T 37 37 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 139 src_6_196 (JM 210 src_6_220 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_6))))))))))
private theorem b6_1 : T 38 38 15 1 0 := JAF 92 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_38_15_1)
private theorem b6_2 : T 38 38 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 104 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_38_15_2)))))))
private theorem b6_3 : T 38 38 15 3 0 := JO 34 (JM 35 src_3_18 (JM 41 src_3_19 (JM 120 src_3_31 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_38_15_3))))
private theorem b6_4 : T 38 38 15 4 0 := JO 27 (JM 29 src_4_29 (JM 41 src_4_34 (JM 138 src_4_78 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_4))))
private theorem b6_5 : T 38 38 15 5 0 := JO 19 (JM 23 src_5_27 (JM 29 src_5_35 (JM 62 src_5_47 (JM 154 src_5_128 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_5)))))
private theorem b6_6 : T 38 38 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 139 src_6_196 (JM 178 src_6_220 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_6))))))))))
private theorem b7_1 : T 39 39 15 1 0 := JAF 88 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_39_15_1)
private theorem b7_2 : T 39 39 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 98 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_39_15_2)))))))
private theorem b7_3 : T 39 39 15 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 45 src_3_30 (JM 110 src_3_38 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_39_15_3)))))
private theorem b7_4 : T 39 39 15 4 0 := JO 29 (JM 30 src_4_34 (JM 32 src_4_38 (JM 45 src_4_50 (JM 126 src_4_84 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_39_15_4)))))
private theorem b7_5 : T 39 39 15 5 0 := JO 19 (JM 23 src_5_27 (JM 27 src_5_35 (JM 49 src_5_41 (JM 138 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_39_15_5)))))
private theorem b7_6 : T 39 39 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 108 src_6_196 (JM 154 src_6_211 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_39_15_6))))))))))
private theorem b8_1 : T 40 40 15 1 0 := JAF 84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_1)
private theorem b8_2 : T 40 40 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 92 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_2))))))
private theorem b8_3 : T 40 40 15 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 45 src_3_30 (JM 102 src_3_38 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_3)))))
private theorem b8_4 : T 40 40 15 4 0 := JO 30 (JM 31 src_4_38 (JM 32 src_4_44 (JM 41 src_4_50 (JM 114 src_4_78 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_40_15_4)))))
private theorem b8_5 : T 40 40 15 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 45 src_5_41 (JM 124 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_40_15_5)))))
private theorem b8_6 : T 40 40 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JS 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 136 src_6_196 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_40_15_6)))))))))
private theorem b9_1 : T 41 41 16 1 0 := JAF 84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_1)
private theorem b9_2 : T 41 41 16 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 92 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_2)))))))
private theorem b9_3 : T 41 41 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 49 src_3_30 (JM 102 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_3)))))
private theorem b9_4 : T 41 41 16 4 0 := JO 30 (JS 31 src_4_38 (JM 33 src_4_44 (JM 45 src_4_53 (JM 114 src_4_84 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_41_16_4)))))
private theorem b9_5 : T 41 41 16 5 0 := JO 19 (JS 23 src_5_27 (JM 29 src_5_35 (JM 49 src_5_47 (JM 124 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_41_16_5)))))
private theorem b9_6 : T 41 41 16 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JS 19 src_6_27 (JM 23 src_6_37 (JM 30 src_6_46 (JM 45 src_6_74 (JM 74 src_6_174 (JM 134 src_6_196 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_41_16_6)))))))))
private theorem b10_1 : T 42 42 16 1 0 := JAF 80 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_42_16_1)
private theorem b10_2 : T 42 42 16 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 86 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_42_16_2)))))))
private theorem b10_3 : T 42 42 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JM 49 src_3_31 (JM 94 src_3_40 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_42_16_3))))))
private theorem b10_4 : T 42 42 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JM 34 src_4_51 (JM 45 src_4_60 (JM 104 src_4_84 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_42_16_4))))))
private theorem b10_5 : T 42 42 16 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 29 src_5_41 (JM 49 src_5_47 (JM 114 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_42_16_5))))))
private theorem b11_1 : T 43 43 16 1 0 := JAF 78 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_1)
private theorem b11_2 : T 43 43 16 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 82 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_2)))))))
private theorem b11_3 : T 43 43 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JM 49 src_3_31 (JM 90 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_3))))))
private theorem b11_4 : T 43 43 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JM 45 src_4_60 (JM 98 src_4_84 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_43_16_4)))))))
private theorem b11_5 : T 43 43 16 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 29 src_5_41 (JM 45 src_5_47 (JM 106 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_43_16_5))))))
private theorem b12_1 : T 44 45 16 1 0 := JAF 76 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_1)
private theorem b12_2 : T 44 45 16 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 78 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_2))))))
private theorem b12_3 : T 44 45 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JM 49 src_3_38 (JM 84 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_3)))))))
private theorem b12_4 : T 44 45 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 35 src_4_54 (JM 45 src_4_63 (JM 92 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_4)))))))
private theorem b12_5 : T 44 45 16 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JM 30 src_5_41 (JM 45 src_5_51 (JM 98 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_44_16_5))))))
private theorem b13_1 : T 46 47 17 1 0 := JAF 72 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_1)
private theorem b13_2 : T 46 47 17 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 76 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_2)))))))
private theorem b13_3 : T 46 47 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 80 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_3)))))))
private theorem b13_4 : T 46 47 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JM 45 src_4_69 (JM 86 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_4))))))))
private theorem b13_5 : T 46 47 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 30 src_5_41 (JM 34 src_5_51 (JM 49 src_5_77 (JM 92 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_46_17_5)))))))
private theorem b14_1 : T 48 49 17 1 0 := JAF 68 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_48_17_1)
private theorem b14_2 : T 48 49 17 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 70 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_2))))))
private theorem b14_3 : T 48 49 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 74 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_3))))))))
private theorem b14_4 : T 48 49 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JS 39 src_4_69 (JM 45 src_4_76 (JM 78 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_4)))))))))
private theorem b14_5 : T 48 49 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JM 33 src_5_65 (JM 37 src_5_70 (JM 49 src_5_97 (JM 80 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_48_17_5))))))))))
private theorem b15_1 : T 50 51 17 1 0 := JAF 64 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_50_17_1)
private theorem b15_2 : T 50 51 17 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (join (PL ⟨50,51,17,2,63,some 66,257329,[src_2_47,src_2_50],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_2))))))
private theorem b15_3 : T 50 51 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 68 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_3))))))))
private theorem b15_4 : T 50 51 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JS 39 src_4_69 (JM 45 src_4_76 (JM 70 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_4)))))))))
private theorem b15_5 : T 50 51 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JM 35 src_5_80 (JM 36 src_5_85 (JM 39 src_5_92 (JM 49 src_5_103 (JM 72 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_50_17_5)))))))))))))
private theorem b16_1 : T 52 53 18 1 0 := JAF 62 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_52_18_1)
private theorem b16_2 : T 52 53 18 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (join (PL ⟨52,53,18,2,63,some 66,257329,[src_2_47,src_2_50],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_2))))))
private theorem b16_3 : T 52 53 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 66 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_3))))))))
private theorem b16_4 : T 52 53 18 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JM 49 src_4_84 (JM 68 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_4))))))))))
private theorem b16_5 : T 52 53 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JM 37 src_5_92 (JM 39 src_5_97 (JM 41 src_5_103 (JM 49 src_5_107 (JM 68 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_52_18_5)))))))))))))))
private theorem b17_1 : T 54 55 18 1 0 := JAF 60 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_54_18_1)
private theorem b17_2 : T 54 55 18 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_2)))))
private theorem b17_3 : T 54 55 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_3)))))))
private theorem b17_4 : T 54 55 18 4 0 := JO 31 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JM 49 src_4_84 (JM 64 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_4)))))))))
private theorem b17_5 : T 54 55 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JS 37 src_5_92 (JM 39 src_5_97 (JM 45 src_5_103 (JM 62 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_54_18_5))))))))))))))
private theorem b18_1 : T 56 57 18 1 0 := JAF 58 (L0 lb0 lb0_ok 251000 8000 Leaves.lf_56_18_1)
private theorem b18_2 : T 56 57 18 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 60 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_2)))))
private theorem b18_3 : T 56 57 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JS 60 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_3)))))))
private theorem b18_4 : T 56 57 18 4 0 := JO 31 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JS 49 src_4_84 (JM 60 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_4)))))))))
private theorem b18_5 : T 56 57 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JS 37 src_5_92 (JS 39 src_5_97 (JM 41 src_5_103 (JM 45 src_5_107 (JM 54 src_5_114 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_56_18_5)))))))))))))))
private theorem b19_1 : T 58 59 19 1 0 := JAF 56 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_58_19_1)
private theorem b19_2 : T 58 59 19 2 0 := JO 39 (JS 41 src_2_25 (JS 42 src_2_27 (JS 45 src_2_34 (JS 49 src_2_36 (JS 58 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_2))))))
private theorem b19_3 : T 58 59 19 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JS 58 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_3)))))))
private theorem b19_4 : T 58 59 19 4 0 := JO 31 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JS 49 src_4_84 (JM 58 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_4)))))))))
private theorem b20_1 : T 60 950 19 1 0 := JAF 54 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_60_19_1)
private theorem b20_2 : T 60 950 19 2 0 := JO 42 (join (PL ⟨60,950,19,2,43,some 45,257329,[src_2_29,src_2_34],.surface⟩) (join (PL ⟨60,950,19,2,46,some 49,257329,[src_2_29,src_2_36],.surface⟩) (join (PL ⟨60,950,19,2,50,some 50,257329,[src_2_29,src_2_41],.surface⟩) (join (PL ⟨60,950,19,2,51,some 56,257329,[src_2_42,src_2_39],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_2)))))
private theorem b20_3 : T 60 950 19 3 0 := JO 39 (join (PL ⟨60,950,19,3,40,some 42,385994,[src_3_25,src_3_30],.surface⟩) (join (PL ⟨60,950,19,3,43,some 45,385994,[src_3_33,src_3_31],.surface⟩) (join (PL ⟨60,950,19,3,46,some 50,385994,[src_3_33,src_3_38],.surface⟩) (join (PL ⟨60,950,19,3,51,some 56,385994,[src_3_44,src_3_40],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_3)))))
private theorem b20_4 : T 60 950 19 4 0 := JO 32 (join (PL ⟨60,950,19,4,33,some 33,514659,[src_4_46,src_4_51],.surface⟩) (join (PL ⟨60,950,19,4,34,some 34,514659,[src_4_46,src_4_54],.surface⟩) (join (PL ⟨60,950,19,4,35,some 36,514659,[src_4_55,src_4_60],.surface⟩) (join (PL ⟨60,950,19,4,37,some 39,514659,[src_4_64,src_4_69],.surface⟩) (join (PL ⟨60,950,19,4,40,some 42,514659,[src_4_72,src_4_76],.surface⟩) (join (PL ⟨60,950,19,4,43,some 45,514659,[src_4_80,src_4_78],.surface⟩) (join (PL ⟨60,950,19,4,46,some 49,514659,[src_4_80,src_4_84],.surface⟩) (join (PL ⟨60,950,19,4,50,some 50,514659,[src_4_80,src_4_86],.surface⟩) (join (PL ⟨60,950,19,4,51,some 54,514659,[src_4_89,src_4_86],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_4))))))))))
theorem catalogue : Catalogue book_0 mWidY_0 mDeg_0 := by
  intro b a hpos hmax
  fin_cases b
  · change a ≤ 7 at hmax; interval_cases a
    · exact b0_1
    · exact b0_2
    · exact b0_3
    · exact b0_4
    · exact b0_5
    · exact b0_6
    · exact b0_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b1_1
    · exact b1_2
    · exact b1_3
    · exact b1_4
    · exact b1_5
    · exact b1_6
    · exact b1_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b2_1
    · exact b2_2
    · exact b2_3
    · exact b2_4
    · exact b2_5
    · exact b2_6
    · exact b2_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b3_1
    · exact b3_2
    · exact b3_3
    · exact b3_4
    · exact b3_5
    · exact b3_6
    · exact b3_7
  · change a ≤ 6 at hmax; interval_cases a
    · exact b4_1
    · exact b4_2
    · exact b4_3
    · exact b4_4
    · exact b4_5
    · exact b4_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b5_1
    · exact b5_2
    · exact b5_3
    · exact b5_4
    · exact b5_5
    · exact b5_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b6_1
    · exact b6_2
    · exact b6_3
    · exact b6_4
    · exact b6_5
    · exact b6_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b7_1
    · exact b7_2
    · exact b7_3
    · exact b7_4
    · exact b7_5
    · exact b7_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b8_1
    · exact b8_2
    · exact b8_3
    · exact b8_4
    · exact b8_5
    · exact b8_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b9_1
    · exact b9_2
    · exact b9_3
    · exact b9_4
    · exact b9_5
    · exact b9_6
  · change a ≤ 5 at hmax; interval_cases a
    · exact b10_1
    · exact b10_2
    · exact b10_3
    · exact b10_4
    · exact b10_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b11_1
    · exact b11_2
    · exact b11_3
    · exact b11_4
    · exact b11_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b12_1
    · exact b12_2
    · exact b12_3
    · exact b12_4
    · exact b12_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b13_1
    · exact b13_2
    · exact b13_3
    · exact b13_4
    · exact b13_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b14_1
    · exact b14_2
    · exact b14_3
    · exact b14_4
    · exact b14_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b15_1
    · exact b15_2
    · exact b15_3
    · exact b15_4
    · exact b15_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b16_1
    · exact b16_2
    · exact b16_3
    · exact b16_4
    · exact b16_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b17_1
    · exact b17_2
    · exact b17_3
    · exact b17_4
    · exact b17_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b18_1
    · exact b18_2
    · exact b18_3
    · exact b18_4
    · exact b18_5
  · change a ≤ 4 at hmax; interval_cases a
    · exact b19_1
    · exact b19_2
    · exact b19_3
    · exact b19_4
  · change a ≤ 4 at hmax; interval_cases a
    · exact b20_1
    · exact b20_2
    · exact b20_3
    · exact b20_4
end Book_0

private theorem small_0 : pricesS2 target book_0 mWidY_0 31 = true := by decide +kernel

theorem count_0 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_0.fee book_0.ordinateCredit book_0.seedCredit mDeg_0 book_0.seedMass mWidY_0)
    (loH : 2388 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2406)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274794853391355137 :=
  count_catalogue Book_0.catalogue small_0 (by decide) F Crt P loH hiH noPole res

def book_1 : Book := ⟨158241729800128560, 13400, 32174906442000, 1330200858510⟩
abbrev mWidY_1 : ℕ := 6700
abbrev mDeg_1 : ℕ := 950

namespace Book_1
private abbrev T := Tail env 2388 2406 target book_1 mWidY_1 mDeg_1
private theorem PL (b : Row env 2388 2406)
    (ok : b.check target book_1 mWidY_1 mDeg_1 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2388 2406 target book_1 mWidY_1 mDeg_1 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2406 2388 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2388) ≤ bk.shape.m * 179623 := by decide) (h7 : bk.shape.J < 131071 - 2406 := by decide)
    (h8 : bk.shape.m * 179623 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179623 := by decide) :
    Done env 2388 2406 target book_1 mWidY_1 mDeg_1 r :=
  power_rect_bank (env := env) (first := 2388) (last := 2406) (target := target) (m := book_1) (mWidY := mWidY_1) (g := mDeg_1) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_1 mWidY_1 mDeg_1 e0 c a s1 = true := by decide +kernel) :
    Done env 2388 2406 target book_1 mWidY_1 mDeg_1 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_1) (mWidY := mWidY_1) (g := mDeg_1) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem JM {e0 e1 c a s0 : ℕ} (s1 : ℕ) (sr : Source env 2388 2406) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.marked⟩ : Row env 2388 2406).check target book_1 mWidY_1 mDeg_1 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.marked⟩ ok wt trivial) tl
private theorem JS {e0 e1 c a s0 : ℕ} (s1 : ℕ) (sr : Source env 2388 2406) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.surface⟩ : Row env 2388 2406).check target book_1 mWidY_1 mDeg_1 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.surface⟩ ok wt trivial) tl
private theorem JA {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.ambient⟩ : Row env 2388 2406).check target book_1 mWidY_1 mDeg_1 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.ambient⟩ ok wt trivial) tl
private theorem JAF {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.affine⟩ : Row env 2388 2406).check target book_1 mWidY_1 mDeg_1 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.affine⟩ ok wt trivial) tl
private theorem JO {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_1 mWidY_1 mDeg_1 e0 c a s1 = true := by decide +kernel) : T e0 e1 c a s0 :=
  join (O2 e0 e1 c a s0 s1 h1 h2 h3 h4 h5) tl
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128665 - 1) loS shS)) 2406 2388 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2388) ≤ bk.shape.m * 179623 := by decide) (h7 : bk.shape.J < 131071 - 2406 := by decide)
    (h8 : bk.shape.m * 179623 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179623 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128665 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b0_1 : T 32 32 14 1 0 := JAF 140 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_32_14_1)
private theorem b0_2 : T 32 32 14 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 178 src_2_50 (L0 lb4 lb4_ok 244000 15000 Leaves.lf_32_14_2)))))
private theorem b0_3 : T 32 32 14 3 0 := JO 34 (JM 35 src_3_18 (JM 49 src_3_19 (JM 220 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_32_14_3))))
private theorem b0_4 : T 32 32 14 4 0 := JO 27 (JM 30 src_4_29 (JM 62 src_4_38 (JM 290 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_32_14_4))))
private theorem b0_5 : T 32 32 14 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 45 src_5_32 (JM 139 src_5_114 (JM 402 src_5_148 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_32_14_5))))))
private theorem b0_6 : T 32 32 14 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 582 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_32_14_6))))))))))
private theorem b0_7 : T 32 32 14 7 0 := JA 0 (JM 11 src_7_9 (JM 27 src_7_24 (JM 49 src_7_80 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 982 src_7_288 (L0 lb1 lb1_ok 184000 75000 Leaves.lf_32_14_7))))))))))
private theorem b1_1 : T 33 33 15 1 0 := JAF 140 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_33_15_1)
private theorem b1_2 : T 33 33 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 178 src_2_50 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_33_15_2)))))
private theorem b1_3 : T 33 33 15 3 0 := JO 35 (JM 36 src_3_19 (JM 49 src_3_23 (JM 218 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_33_15_3))))
private theorem b1_4 : T 33 33 15 4 0 := JO 27 (JM 31 src_4_29 (JM 62 src_4_44 (JM 284 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_33_15_4))))
private theorem b1_5 : T 33 33 15 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 45 src_5_32 (JM 139 src_5_114 (JM 394 src_5_148 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_33_15_5))))))
private theorem b1_6 : T 33 33 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 564 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_33_15_6))))))))))
private theorem b1_7 : T 33 33 15 7 0 := JA 0 (JS 11 src_7_9 (JM 15 src_7_24 (JM 27 src_7_37 (JM 49 src_7_80 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 938 src_7_288 (L0 lb1 lb1_ok 184000 75000 Leaves.lf_33_15_7)))))))))))
private theorem b2_1 : T 34 34 15 1 0 := JAF 126 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_34_15_1)
private theorem b2_2 : T 34 34 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 154 src_2_50 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_34_15_2)))))
private theorem b2_3 : T 34 34 15 3 0 := JO 35 (JM 36 src_3_19 (JM 49 src_3_23 (JM 188 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_34_15_3))))
private theorem b2_4 : T 34 34 15 4 0 := JO 27 (JM 29 src_4_29 (JM 31 src_4_34 (JM 62 src_4_44 (JM 230 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_34_15_4)))))
private theorem b2_5 : T 34 34 15 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 37 src_5_35 (JM 108 src_5_95 (JM 306 src_5_141 (L0 lb0 lb0_ok 231000 28000 Leaves.lf_34_15_5))))))
private theorem b2_6 : T 34 34 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 404 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_34_15_6))))))))))
private theorem b2_7 : T 34 34 15 7 0 := JA 0 (JS 11 src_7_9 (JM 15 src_7_24 (JM 23 src_7_37 (JM 33 src_7_66 (JM 49 src_7_137 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 596 src_7_286 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_34_15_7))))))))))))
private theorem b3_1 : T 35 35 15 1 0 := JAF 114 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_35_15_1)
private theorem b3_2 : T 35 35 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 136 src_2_50 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_35_15_2)))))
private theorem b3_3 : T 35 35 15 3 0 := JO 35 (JM 36 src_3_19 (JM 37 src_3_23 (JM 49 src_3_24 (JM 168 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_3)))))
private theorem b3_4 : T 35 35 15 4 0 := JO 27 (JM 29 src_4_29 (JM 30 src_4_34 (JM 49 src_4_38 (JM 194 src_4_86 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_4)))))
private theorem b3_5 : T 35 35 15 5 0 := JO 19 (JM 23 src_5_27 (JM 30 src_5_35 (JM 74 src_5_51 (JM 244 src_5_130 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_5)))))
private theorem b3_6 : T 35 35 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 316 src_6_234 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_35_15_6)))))))))
private theorem b3_7 : T 35 35 15 7 0 := JA 0 (JS 11 src_7_9 (JM 15 src_7_24 (JM 19 src_7_37 (JM 23 src_7_52 (JM 30 src_7_66 (JM 39 src_7_106 (JM 49 src_7_185 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 414 src_7_286 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_35_15_7))))))))))))))
private theorem b4_1 : T 36 36 15 1 0 := JAF 106 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_36_15_1)
private theorem b4_2 : T 36 36 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 124 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_36_15_2)))))
private theorem b4_3 : T 36 36 15 3 0 := JO 36 (JM 37 src_3_23 (JM 49 src_3_24 (JM 148 src_3_40 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_36_15_3))))
private theorem b4_4 : T 36 36 15 4 0 := JO 29 (JM 30 src_4_34 (JM 45 src_4_38 (JM 170 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_36_15_4))))
private theorem b4_5 : T 36 36 15 5 0 := JO 19 (JM 23 src_5_27 (JM 32 src_5_35 (JM 74 src_5_65 (JM 202 src_5_130 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_36_15_5)))))
private theorem b4_6 : T 36 36 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 27 src_6_37 (JM 41 src_6_55 (JM 74 src_6_159 (JM 139 src_6_196 (JM 256 src_6_220 (L0 lb0 lb0_ok 231000 28000 Leaves.lf_36_15_6)))))))))
private theorem b5_1 : T 37 37 15 1 0 := JAF 98 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_37_15_1)
private theorem b5_2 : T 37 37 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 112 src_2_50 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_37_15_2))))))
private theorem b5_3 : T 37 37 15 3 0 := JO 36 (JM 37 src_3_23 (JM 45 src_3_24 (JM 132 src_3_38 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_37_15_3))))
private theorem b5_4 : T 37 37 15 4 0 := JO 29 (JM 31 src_4_34 (JM 45 src_4_44 (JM 152 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_4))))
private theorem b5_5 : T 37 37 15 5 0 := JO 19 (JM 23 src_5_27 (JM 29 src_5_35 (JM 62 src_5_47 (JM 174 src_5_128 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_5)))))
private theorem b5_6 : T 37 37 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 139 src_6_196 (JM 210 src_6_220 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_6))))))))))
private theorem b6_1 : T 38 38 15 1 0 := JAF 92 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_38_15_1)
private theorem b6_2 : T 38 38 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 104 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_38_15_2))))))
private theorem b6_3 : T 38 38 15 3 0 := JO 36 (JS 37 src_3_23 (JM 39 src_3_24 (JM 45 src_3_30 (JM 120 src_3_38 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_38_15_3)))))
private theorem b6_4 : T 38 38 15 4 0 := JO 29 (JM 30 src_4_34 (JM 32 src_4_38 (JM 45 src_4_50 (JM 138 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_4)))))
private theorem b6_5 : T 38 38 15 5 0 := JO 19 (JM 23 src_5_27 (JM 29 src_5_35 (JM 62 src_5_47 (JM 154 src_5_128 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_5)))))
private theorem b6_6 : T 38 38 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 139 src_6_196 (JM 178 src_6_220 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_6))))))))))
private theorem b7_1 : T 39 39 15 1 0 := JAF 88 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_39_15_1)
private theorem b7_2 : T 39 39 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 98 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_39_15_2))))))
private theorem b7_3 : T 39 39 15 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 45 src_3_30 (JM 110 src_3_38 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_39_15_3)))))
private theorem b7_4 : T 39 39 15 4 0 := JO 30 (JM 32 src_4_38 (JM 45 src_4_50 (JM 126 src_4_84 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_39_15_4))))
private theorem b7_5 : T 39 39 15 5 0 := JO 19 (JM 23 src_5_27 (JM 27 src_5_35 (JM 49 src_5_41 (JM 138 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_39_15_5)))))
private theorem b7_6 : T 39 39 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 108 src_6_196 (JM 154 src_6_211 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_39_15_6))))))))))
private theorem b8_1 : T 40 40 15 1 0 := JAF 84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_1)
private theorem b8_2 : T 40 40 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 92 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_2))))))
private theorem b8_3 : T 40 40 15 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 45 src_3_30 (JM 102 src_3_38 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_3)))))
private theorem b8_4 : T 40 40 15 4 0 := JO 30 (JM 31 src_4_38 (JM 32 src_4_44 (JM 41 src_4_50 (JM 114 src_4_78 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_40_15_4)))))
private theorem b8_5 : T 40 40 15 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 45 src_5_41 (JM 124 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_40_15_5)))))
private theorem b8_6 : T 40 40 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 136 src_6_196 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_40_15_6)))))))))
private theorem b9_1 : T 41 41 16 1 0 := JAF 84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_1)
private theorem b9_2 : T 41 41 16 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 92 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_2))))))
private theorem b9_3 : T 41 41 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 49 src_3_30 (JM 102 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_3)))))
private theorem b9_4 : T 41 41 16 4 0 := JO 30 (JS 31 src_4_38 (JM 33 src_4_44 (JM 45 src_4_53 (JM 114 src_4_84 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_41_16_4)))))
private theorem b9_5 : T 41 41 16 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 49 src_5_41 (JM 124 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_41_16_5)))))
private theorem b9_6 : T 41 41 16 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JS 19 src_6_27 (JM 23 src_6_37 (JM 30 src_6_46 (JM 45 src_6_74 (JM 74 src_6_174 (JM 134 src_6_196 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_41_16_6)))))))))
private theorem b10_1 : T 42 42 16 1 0 := JAF 80 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_42_16_1)
private theorem b10_2 : T 42 42 16 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 86 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_42_16_2)))))
private theorem b10_3 : T 42 42 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JM 49 src_3_31 (JM 94 src_3_40 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_42_16_3))))))
private theorem b10_4 : T 42 42 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JM 34 src_4_51 (JM 45 src_4_60 (JM 104 src_4_84 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_42_16_4))))))
private theorem b10_5 : T 42 42 16 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 29 src_5_41 (JM 49 src_5_47 (JM 114 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_42_16_5))))))
private theorem b11_1 : T 43 43 16 1 0 := JAF 78 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_1)
private theorem b11_2 : T 43 43 16 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 82 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_2)))))
private theorem b11_3 : T 43 43 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JM 49 src_3_31 (JM 90 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_3))))))
private theorem b11_4 : T 43 43 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JM 34 src_4_54 (JM 45 src_4_60 (JM 98 src_4_84 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_43_16_4)))))))
private theorem b11_5 : T 43 43 16 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 29 src_5_41 (JM 45 src_5_47 (JM 106 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_43_16_5))))))
private theorem b12_1 : T 44 45 16 1 0 := JAF 76 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_1)
private theorem b12_2 : T 44 45 16 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 78 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_2)))))
private theorem b12_3 : T 44 45 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JM 49 src_3_38 (JM 84 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_3)))))))
private theorem b12_4 : T 44 45 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 35 src_4_54 (JM 45 src_4_63 (JM 92 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_4)))))))
private theorem b12_5 : T 44 45 16 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JM 30 src_5_41 (JM 45 src_5_51 (JM 98 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_44_16_5))))))
private theorem b13_1 : T 46 47 17 1 0 := JAF 72 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_1)
private theorem b13_2 : T 46 47 17 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 76 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_2)))))
private theorem b13_3 : T 46 47 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 80 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_3)))))))
private theorem b13_4 : T 46 47 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JM 45 src_4_69 (JM 86 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_4))))))))
private theorem b13_5 : T 46 47 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JM 34 src_5_47 (JM 49 src_5_77 (JM 92 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_46_17_5)))))))
private theorem b14_1 : T 48 49 17 1 0 := JAF 68 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_48_17_1)
private theorem b14_2 : T 48 49 17 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 70 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_2)))))
private theorem b14_3 : T 48 49 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 74 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_3))))))))
private theorem b14_4 : T 48 49 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JS 39 src_4_69 (JM 45 src_4_76 (JM 78 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_4)))))))))
private theorem b14_5 : T 48 49 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 30 src_5_41 (JS 32 src_5_51 (JM 33 src_5_65 (JM 37 src_5_70 (JM 49 src_5_97 (JM 80 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_48_17_5)))))))))
private theorem b15_1 : T 50 51 17 1 0 := JAF 64 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_50_17_1)
private theorem b15_2 : T 50 51 17 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (join (PL ⟨50,51,17,2,63,some 66,257329,[src_2_47,src_2_50],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_2)))))
private theorem b15_3 : T 50 51 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 68 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_3))))))))
private theorem b15_4 : T 50 51 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JS 39 src_4_69 (JM 45 src_4_76 (JM 70 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_4)))))))))
private theorem b15_5 : T 50 51 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JM 35 src_5_80 (JM 36 src_5_85 (JM 39 src_5_92 (JM 49 src_5_103 (JM 72 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_50_17_5)))))))))))))
private theorem b16_1 : T 52 53 18 1 0 := JAF 62 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_52_18_1)
private theorem b16_2 : T 52 53 18 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (join (PL ⟨52,53,18,2,63,some 66,257329,[src_2_47,src_2_50],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_2)))))
private theorem b16_3 : T 52 53 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 66 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_3))))))))
private theorem b16_4 : T 52 53 18 4 0 := JO 31 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JM 49 src_4_84 (JM 68 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_4)))))))))
private theorem b16_5 : T 52 53 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JM 37 src_5_92 (JM 39 src_5_97 (JM 41 src_5_103 (JM 49 src_5_107 (JM 68 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_52_18_5)))))))))))))))
private theorem b17_1 : T 54 55 18 1 0 := JAF 60 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_54_18_1)
private theorem b17_2 : T 54 55 18 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_2))))
private theorem b17_3 : T 54 55 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_3)))))))
private theorem b17_4 : T 54 55 18 4 0 := JO 31 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JM 49 src_4_84 (JM 64 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_4)))))))))
private theorem b17_5 : T 54 55 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JS 37 src_5_92 (JM 39 src_5_97 (JM 45 src_5_103 (JM 62 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_54_18_5))))))))))))))
private theorem b18_1 : T 56 57 18 1 0 := JAF 58 (L0 lb0 lb0_ok 251000 8000 Leaves.lf_56_18_1)
private theorem b18_2 : T 56 57 18 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 60 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_2))))
private theorem b18_3 : T 56 57 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JS 60 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_3)))))))
private theorem b18_4 : T 56 57 18 4 0 := JO 31 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JS 49 src_4_84 (JM 60 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_4)))))))))
private theorem b18_5 : T 56 57 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JS 37 src_5_92 (JS 39 src_5_97 (JM 41 src_5_103 (JM 45 src_5_107 (JM 54 src_5_114 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_56_18_5)))))))))))))))
private theorem b19_1 : T 58 59 19 1 0 := JAF 56 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_58_19_1)
private theorem b19_2 : T 58 59 19 2 0 := JO 41 (JS 42 src_2_27 (JS 45 src_2_34 (JS 49 src_2_36 (JS 58 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_2)))))
private theorem b19_3 : T 58 59 19 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JS 58 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_3)))))))
private theorem b19_4 : T 58 59 19 4 0 := JO 31 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JS 49 src_4_84 (JM 58 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_4)))))))))
private theorem b20_1 : T 60 950 19 1 0 := JAF 54 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_60_19_1)
private theorem b20_2 : T 60 950 19 2 0 := JO 42 (join (PL ⟨60,950,19,2,43,some 45,257329,[src_2_29,src_2_34],.surface⟩) (join (PL ⟨60,950,19,2,46,some 50,257329,[src_2_29,src_2_36],.surface⟩) (join (PL ⟨60,950,19,2,51,some 56,257329,[src_2_42,src_2_39],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_2))))
private theorem b20_3 : T 60 950 19 3 0 := JO 39 (join (PL ⟨60,950,19,3,40,some 42,385994,[src_3_25,src_3_30],.surface⟩) (join (PL ⟨60,950,19,3,43,some 45,385994,[src_3_33,src_3_31],.surface⟩) (join (PL ⟨60,950,19,3,46,some 50,385994,[src_3_33,src_3_38],.surface⟩) (join (PL ⟨60,950,19,3,51,some 56,385994,[src_3_44,src_3_40],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_3)))))
private theorem b20_4 : T 60 950 19 4 0 := JO 32 (join (PL ⟨60,950,19,4,33,some 33,514659,[src_4_46,src_4_51],.surface⟩) (join (PL ⟨60,950,19,4,34,some 34,514659,[src_4_46,src_4_54],.surface⟩) (join (PL ⟨60,950,19,4,35,some 36,514659,[src_4_55,src_4_60],.surface⟩) (join (PL ⟨60,950,19,4,37,some 39,514659,[src_4_64,src_4_69],.surface⟩) (join (PL ⟨60,950,19,4,40,some 42,514659,[src_4_72,src_4_76],.surface⟩) (join (PL ⟨60,950,19,4,43,some 45,514659,[src_4_80,src_4_78],.surface⟩) (join (PL ⟨60,950,19,4,46,some 49,514659,[src_4_80,src_4_84],.surface⟩) (join (PL ⟨60,950,19,4,50,some 50,514659,[src_4_80,src_4_86],.surface⟩) (join (PL ⟨60,950,19,4,51,some 54,514659,[src_4_89,src_4_86],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_4))))))))))
theorem catalogue : Catalogue book_1 mWidY_1 mDeg_1 := by
  intro b a hpos hmax
  fin_cases b
  · change a ≤ 7 at hmax; interval_cases a
    · exact b0_1
    · exact b0_2
    · exact b0_3
    · exact b0_4
    · exact b0_5
    · exact b0_6
    · exact b0_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b1_1
    · exact b1_2
    · exact b1_3
    · exact b1_4
    · exact b1_5
    · exact b1_6
    · exact b1_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b2_1
    · exact b2_2
    · exact b2_3
    · exact b2_4
    · exact b2_5
    · exact b2_6
    · exact b2_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b3_1
    · exact b3_2
    · exact b3_3
    · exact b3_4
    · exact b3_5
    · exact b3_6
    · exact b3_7
  · change a ≤ 6 at hmax; interval_cases a
    · exact b4_1
    · exact b4_2
    · exact b4_3
    · exact b4_4
    · exact b4_5
    · exact b4_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b5_1
    · exact b5_2
    · exact b5_3
    · exact b5_4
    · exact b5_5
    · exact b5_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b6_1
    · exact b6_2
    · exact b6_3
    · exact b6_4
    · exact b6_5
    · exact b6_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b7_1
    · exact b7_2
    · exact b7_3
    · exact b7_4
    · exact b7_5
    · exact b7_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b8_1
    · exact b8_2
    · exact b8_3
    · exact b8_4
    · exact b8_5
    · exact b8_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b9_1
    · exact b9_2
    · exact b9_3
    · exact b9_4
    · exact b9_5
    · exact b9_6
  · change a ≤ 5 at hmax; interval_cases a
    · exact b10_1
    · exact b10_2
    · exact b10_3
    · exact b10_4
    · exact b10_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b11_1
    · exact b11_2
    · exact b11_3
    · exact b11_4
    · exact b11_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b12_1
    · exact b12_2
    · exact b12_3
    · exact b12_4
    · exact b12_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b13_1
    · exact b13_2
    · exact b13_3
    · exact b13_4
    · exact b13_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b14_1
    · exact b14_2
    · exact b14_3
    · exact b14_4
    · exact b14_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b15_1
    · exact b15_2
    · exact b15_3
    · exact b15_4
    · exact b15_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b16_1
    · exact b16_2
    · exact b16_3
    · exact b16_4
    · exact b16_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b17_1
    · exact b17_2
    · exact b17_3
    · exact b17_4
    · exact b17_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b18_1
    · exact b18_2
    · exact b18_3
    · exact b18_4
    · exact b18_5
  · change a ≤ 4 at hmax; interval_cases a
    · exact b19_1
    · exact b19_2
    · exact b19_3
    · exact b19_4
  · change a ≤ 4 at hmax; interval_cases a
    · exact b20_1
    · exact b20_2
    · exact b20_3
    · exact b20_4
end Book_1

private theorem small_1 : pricesS2 target book_1 mWidY_1 31 = true := by decide +kernel

theorem count_1 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_1.fee book_1.ordinateCredit book_1.seedCredit mDeg_1 book_1.seedMass mWidY_1)
    (loH : 2388 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2406)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274794853391355137 :=
  count_catalogue Book_1.catalogue small_1 (by decide) F Crt P loH hiH noPole res

def book_2 : Book := ⟨155029883110877407, 10800, 32000000000000, 1450000000000⟩
abbrev mWidY_2 : ℕ := 7200
abbrev mDeg_2 : ℕ := 950

namespace Book_2
private abbrev T := Tail env 2388 2406 target book_2 mWidY_2 mDeg_2
private theorem PL (b : Row env 2388 2406)
    (ok : b.check target book_2 mWidY_2 mDeg_2 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2388 2406 target book_2 mWidY_2 mDeg_2 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2406 2388 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2388) ≤ bk.shape.m * 179623 := by decide) (h7 : bk.shape.J < 131071 - 2406 := by decide)
    (h8 : bk.shape.m * 179623 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179623 := by decide) :
    Done env 2388 2406 target book_2 mWidY_2 mDeg_2 r :=
  power_rect_bank (env := env) (first := 2388) (last := 2406) (target := target) (m := book_2) (mWidY := mWidY_2) (g := mDeg_2) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_2 mWidY_2 mDeg_2 e0 c a s1 = true := by decide +kernel) :
    Done env 2388 2406 target book_2 mWidY_2 mDeg_2 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_2) (mWidY := mWidY_2) (g := mDeg_2) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem JM {e0 e1 c a s0 : ℕ} (s1 : ℕ) (sr : Source env 2388 2406) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.marked⟩ : Row env 2388 2406).check target book_2 mWidY_2 mDeg_2 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.marked⟩ ok wt trivial) tl
private theorem JS {e0 e1 c a s0 : ℕ} (s1 : ℕ) (sr : Source env 2388 2406) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.surface⟩ : Row env 2388 2406).check target book_2 mWidY_2 mDeg_2 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.surface⟩ ok wt trivial) tl
private theorem JA {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.ambient⟩ : Row env 2388 2406).check target book_2 mWidY_2 mDeg_2 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.ambient⟩ ok wt trivial) tl
private theorem JAF {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.affine⟩ : Row env 2388 2406).check target book_2 mWidY_2 mDeg_2 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.affine⟩ ok wt trivial) tl
private theorem JO {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_2 mWidY_2 mDeg_2 e0 c a s1 = true := by decide +kernel) : T e0 e1 c a s0 :=
  join (O2 e0 e1 c a s0 s1 h1 h2 h3 h4 h5) tl
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128665 - 1) loS shS)) 2406 2388 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2388) ≤ bk.shape.m * 179623 := by decide) (h7 : bk.shape.J < 131071 - 2406 := by decide)
    (h8 : bk.shape.m * 179623 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179623 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128665 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b0_1 : T 32 32 14 1 0 := JAF 140 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_32_14_1)
private theorem b0_2 : T 32 32 14 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 178 src_2_50 (L0 lb4 lb4_ok 244000 15000 Leaves.lf_32_14_2))))))
private theorem b0_3 : T 32 32 14 3 0 := JO 34 (JM 35 src_3_18 (JM 49 src_3_19 (JM 220 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_32_14_3))))
private theorem b0_4 : T 32 32 14 4 0 := JO 27 (JM 30 src_4_29 (JM 62 src_4_38 (JM 290 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_32_14_4))))
private theorem b0_5 : T 32 32 14 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 45 src_5_32 (JM 139 src_5_114 (JM 402 src_5_148 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_32_14_5))))))
private theorem b0_6 : T 32 32 14 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 582 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_32_14_6))))))))))
private theorem b0_7 : T 32 32 14 7 0 := JA 0 (JM 11 src_7_9 (JM 27 src_7_24 (JM 49 src_7_80 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 982 src_7_288 (L0 lb1 lb1_ok 184000 75000 Leaves.lf_32_14_7))))))))))
private theorem b1_1 : T 33 33 15 1 0 := JAF 140 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_33_15_1)
private theorem b1_2 : T 33 33 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 178 src_2_50 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_33_15_2))))))
private theorem b1_3 : T 33 33 15 3 0 := JO 35 (JM 36 src_3_19 (JM 49 src_3_23 (JM 218 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_33_15_3))))
private theorem b1_4 : T 33 33 15 4 0 := JO 27 (JM 31 src_4_29 (JM 62 src_4_44 (JM 284 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_33_15_4))))
private theorem b1_5 : T 33 33 15 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 45 src_5_32 (JM 139 src_5_114 (JM 394 src_5_148 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_33_15_5))))))
private theorem b1_6 : T 33 33 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 564 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_33_15_6))))))))))
private theorem b1_7 : T 33 33 15 7 0 := JA 0 (JS 11 src_7_9 (JM 15 src_7_24 (JM 27 src_7_37 (JM 49 src_7_80 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 938 src_7_288 (L0 lb1 lb1_ok 184000 75000 Leaves.lf_33_15_7)))))))))))
private theorem b2_1 : T 34 34 15 1 0 := JAF 126 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_34_15_1)
private theorem b2_2 : T 34 34 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 154 src_2_50 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_34_15_2))))))
private theorem b2_3 : T 34 34 15 3 0 := JO 35 (JM 36 src_3_19 (JM 49 src_3_23 (JM 188 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_34_15_3))))
private theorem b2_4 : T 34 34 15 4 0 := JO 27 (JM 29 src_4_29 (JM 31 src_4_34 (JM 62 src_4_44 (JM 230 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_34_15_4)))))
private theorem b2_5 : T 34 34 15 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 37 src_5_35 (JM 108 src_5_95 (JM 306 src_5_141 (L0 lb0 lb0_ok 231000 28000 Leaves.lf_34_15_5))))))
private theorem b2_6 : T 34 34 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 404 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_34_15_6))))))))))
private theorem b2_7 : T 34 34 15 7 0 := JA 0 (JS 11 src_7_9 (JM 15 src_7_24 (JM 23 src_7_37 (JM 33 src_7_66 (JM 49 src_7_137 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 596 src_7_286 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_34_15_7))))))))))))
private theorem b3_1 : T 35 35 15 1 0 := JAF 114 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_35_15_1)
private theorem b3_2 : T 35 35 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 136 src_2_50 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_35_15_2))))))
private theorem b3_3 : T 35 35 15 3 0 := JO 35 (JM 36 src_3_19 (JM 37 src_3_23 (JM 49 src_3_24 (JM 168 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_3)))))
private theorem b3_4 : T 35 35 15 4 0 := JO 27 (JM 29 src_4_29 (JM 30 src_4_34 (JM 49 src_4_38 (JM 194 src_4_86 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_4)))))
private theorem b3_5 : T 35 35 15 5 0 := JO 19 (JM 23 src_5_27 (JM 30 src_5_35 (JM 74 src_5_51 (JM 244 src_5_130 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_5)))))
private theorem b3_6 : T 35 35 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 316 src_6_234 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_35_15_6)))))))))
private theorem b3_7 : T 35 35 15 7 0 := JA 0 (JS 11 src_7_9 (JM 15 src_7_24 (JM 19 src_7_37 (JM 23 src_7_52 (JM 30 src_7_66 (JM 39 src_7_106 (JM 49 src_7_185 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 414 src_7_286 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_35_15_7))))))))))))))
private theorem b4_1 : T 36 36 15 1 0 := JAF 106 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_36_15_1)
private theorem b4_2 : T 36 36 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 124 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_36_15_2))))))
private theorem b4_3 : T 36 36 15 3 0 := JO 36 (JM 37 src_3_23 (JM 49 src_3_24 (JM 148 src_3_40 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_36_15_3))))
private theorem b4_4 : T 36 36 15 4 0 := JO 29 (JM 30 src_4_34 (JM 45 src_4_38 (JM 170 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_36_15_4))))
private theorem b4_5 : T 36 36 15 5 0 := JO 19 (JM 23 src_5_27 (JM 32 src_5_35 (JM 74 src_5_65 (JM 202 src_5_130 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_36_15_5)))))
private theorem b4_6 : T 36 36 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 27 src_6_37 (JM 41 src_6_55 (JM 74 src_6_159 (JM 139 src_6_196 (JM 256 src_6_220 (L0 lb0 lb0_ok 231000 28000 Leaves.lf_36_15_6)))))))))
private theorem b5_1 : T 37 37 15 1 0 := JAF 98 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_37_15_1)
private theorem b5_2 : T 37 37 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 112 src_2_50 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_37_15_2))))))
private theorem b5_3 : T 37 37 15 3 0 := JO 36 (JS 37 src_3_23 (JM 45 src_3_24 (JM 132 src_3_38 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_37_15_3))))
private theorem b5_4 : T 37 37 15 4 0 := JO 29 (JM 31 src_4_34 (JM 45 src_4_44 (JM 152 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_4))))
private theorem b5_5 : T 37 37 15 5 0 := JO 19 (JM 23 src_5_27 (JM 29 src_5_35 (JM 62 src_5_47 (JM 174 src_5_128 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_5)))))
private theorem b5_6 : T 37 37 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 139 src_6_196 (JM 210 src_6_220 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_6))))))))))
private theorem b6_1 : T 38 38 15 1 0 := JAF 92 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_38_15_1)
private theorem b6_2 : T 38 38 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 104 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_38_15_2))))))
private theorem b6_3 : T 38 38 15 3 0 := JO 36 (JS 37 src_3_23 (JM 39 src_3_24 (JM 45 src_3_30 (JM 120 src_3_38 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_38_15_3)))))
private theorem b6_4 : T 38 38 15 4 0 := JO 29 (JM 30 src_4_34 (JM 32 src_4_38 (JM 45 src_4_50 (JM 138 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_4)))))
private theorem b6_5 : T 38 38 15 5 0 := JO 19 (JM 23 src_5_27 (JM 29 src_5_35 (JM 62 src_5_47 (JM 154 src_5_128 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_5)))))
private theorem b6_6 : T 38 38 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 139 src_6_196 (JM 178 src_6_220 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_6))))))))))
private theorem b7_1 : T 39 39 15 1 0 := JAF 88 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_39_15_1)
private theorem b7_2 : T 39 39 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 98 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_39_15_2))))))
private theorem b7_3 : T 39 39 15 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 45 src_3_30 (JM 110 src_3_38 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_39_15_3)))))
private theorem b7_4 : T 39 39 15 4 0 := JO 30 (JM 32 src_4_38 (JM 45 src_4_50 (JM 126 src_4_84 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_39_15_4))))
private theorem b7_5 : T 39 39 15 5 0 := JO 19 (JM 23 src_5_27 (JM 27 src_5_35 (JM 49 src_5_41 (JM 138 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_39_15_5)))))
private theorem b7_6 : T 39 39 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 108 src_6_196 (JM 154 src_6_211 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_39_15_6))))))))))
private theorem b8_1 : T 40 40 15 1 0 := JAF 84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_1)
private theorem b8_2 : T 40 40 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 92 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_2))))))
private theorem b8_3 : T 40 40 15 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 45 src_3_30 (JM 102 src_3_38 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_3)))))
private theorem b8_4 : T 40 40 15 4 0 := JO 30 (JM 31 src_4_38 (JM 32 src_4_44 (JM 41 src_4_50 (JM 114 src_4_78 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_40_15_4)))))
private theorem b8_5 : T 40 40 15 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 45 src_5_41 (JM 124 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_40_15_5)))))
private theorem b8_6 : T 40 40 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JS 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 136 src_6_196 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_40_15_6)))))))))
private theorem b9_1 : T 41 41 16 1 0 := JAF 84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_1)
private theorem b9_2 : T 41 41 16 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 92 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_2))))))
private theorem b9_3 : T 41 41 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 49 src_3_30 (JM 102 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_3)))))
private theorem b9_4 : T 41 41 16 4 0 := JO 30 (JS 31 src_4_38 (JM 33 src_4_44 (JM 45 src_4_53 (JM 114 src_4_84 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_41_16_4)))))
private theorem b9_5 : T 41 41 16 5 0 := JO 19 (JS 23 src_5_27 (JM 29 src_5_35 (JM 49 src_5_47 (JM 124 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_41_16_5)))))
private theorem b9_6 : T 41 41 16 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JS 19 src_6_27 (JM 23 src_6_37 (JM 30 src_6_46 (JM 45 src_6_74 (JM 74 src_6_174 (JM 134 src_6_196 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_41_16_6)))))))))
private theorem b10_1 : T 42 42 16 1 0 := JAF 80 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_42_16_1)
private theorem b10_2 : T 42 42 16 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 86 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_42_16_2))))))
private theorem b10_3 : T 42 42 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JM 49 src_3_31 (JM 94 src_3_40 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_42_16_3))))))
private theorem b10_4 : T 42 42 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JM 34 src_4_51 (JM 45 src_4_60 (JM 104 src_4_84 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_42_16_4))))))
private theorem b10_5 : T 42 42 16 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 29 src_5_41 (JM 49 src_5_47 (JM 114 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_42_16_5))))))
private theorem b11_1 : T 43 43 16 1 0 := JAF 78 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_1)
private theorem b11_2 : T 43 43 16 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 82 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_2))))))
private theorem b11_3 : T 43 43 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JM 49 src_3_31 (JM 90 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_3))))))
private theorem b11_4 : T 43 43 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JM 45 src_4_60 (JM 98 src_4_84 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_43_16_4)))))))
private theorem b11_5 : T 43 43 16 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 29 src_5_41 (JM 45 src_5_47 (JM 106 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_43_16_5))))))
private theorem b12_1 : T 44 45 16 1 0 := JAF 76 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_1)
private theorem b12_2 : T 44 45 16 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 78 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_2))))))
private theorem b12_3 : T 44 45 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JM 49 src_3_38 (JM 84 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_3)))))))
private theorem b12_4 : T 44 45 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 35 src_4_54 (JM 45 src_4_63 (JM 92 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_4)))))))
private theorem b12_5 : T 44 45 16 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JM 30 src_5_41 (JM 45 src_5_51 (JM 98 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_44_16_5))))))
private theorem b13_1 : T 46 47 17 1 0 := JAF 72 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_1)
private theorem b13_2 : T 46 47 17 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 76 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_2))))))
private theorem b13_3 : T 46 47 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 80 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_3)))))))
private theorem b13_4 : T 46 47 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JM 45 src_4_69 (JM 86 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_4))))))))
private theorem b13_5 : T 46 47 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 30 src_5_41 (JM 34 src_5_51 (JM 49 src_5_77 (JM 92 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_46_17_5)))))))
private theorem b14_1 : T 48 49 17 1 0 := JAF 68 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_48_17_1)
private theorem b14_2 : T 48 49 17 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 70 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_2))))))
private theorem b14_3 : T 48 49 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 74 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_3))))))))
private theorem b14_4 : T 48 49 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JS 39 src_4_69 (JM 45 src_4_76 (JM 78 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_4)))))))))
private theorem b14_5 : T 48 49 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JM 33 src_5_65 (JM 37 src_5_70 (JM 49 src_5_97 (JM 80 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_48_17_5))))))))))
private theorem b15_1 : T 50 51 17 1 0 := JAF 64 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_50_17_1)
private theorem b15_2 : T 50 51 17 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (join (PL ⟨50,51,17,2,63,some 66,257329,[src_2_47,src_2_50],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_2))))))
private theorem b15_3 : T 50 51 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 68 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_3))))))))
private theorem b15_4 : T 50 51 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JS 39 src_4_69 (JM 45 src_4_76 (JM 70 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_4)))))))))
private theorem b15_5 : T 50 51 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JM 35 src_5_80 (JM 36 src_5_85 (JM 39 src_5_92 (JM 49 src_5_103 (JM 72 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_50_17_5)))))))))))))
private theorem b16_1 : T 52 53 18 1 0 := JAF 62 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_52_18_1)
private theorem b16_2 : T 52 53 18 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (join (PL ⟨52,53,18,2,63,some 66,257329,[src_2_47,src_2_50],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_2))))))
private theorem b16_3 : T 52 53 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 66 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_3))))))))
private theorem b16_4 : T 52 53 18 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JM 49 src_4_84 (JM 68 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_4))))))))))
private theorem b16_5 : T 52 53 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JM 37 src_5_92 (JM 39 src_5_97 (JM 41 src_5_103 (JM 49 src_5_107 (JM 68 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_52_18_5)))))))))))))))
private theorem b17_1 : T 54 55 18 1 0 := JAF 60 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_54_18_1)
private theorem b17_2 : T 54 55 18 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_2)))))
private theorem b17_3 : T 54 55 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_3)))))))
private theorem b17_4 : T 54 55 18 4 0 := JO 31 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JM 49 src_4_84 (JM 64 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_4)))))))))
private theorem b17_5 : T 54 55 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JS 37 src_5_92 (JM 39 src_5_97 (JM 45 src_5_103 (JM 62 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_54_18_5))))))))))))))
private theorem b18_1 : T 56 57 18 1 0 := JAF 58 (L0 lb0 lb0_ok 251000 8000 Leaves.lf_56_18_1)
private theorem b18_2 : T 56 57 18 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 60 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_2))))
private theorem b18_3 : T 56 57 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JS 60 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_3)))))))
private theorem b18_4 : T 56 57 18 4 0 := JO 31 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JS 49 src_4_84 (JM 60 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_4)))))))))
private theorem b18_5 : T 56 57 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JS 37 src_5_92 (JS 39 src_5_97 (JM 41 src_5_103 (JM 45 src_5_107 (JM 54 src_5_114 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_56_18_5)))))))))))))))
private theorem b19_1 : T 58 59 19 1 0 := JAF 56 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_58_19_1)
private theorem b19_2 : T 58 59 19 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 58 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_2))))
private theorem b19_3 : T 58 59 19 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JS 58 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_3)))))))
private theorem b19_4 : T 58 59 19 4 0 := JO 31 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JS 49 src_4_84 (JM 58 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_4)))))))))
private theorem b20_1 : T 60 950 19 1 0 := JAF 54 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_60_19_1)
private theorem b20_2 : T 60 950 19 2 0 := JO 42 (join (PL ⟨60,950,19,2,43,some 45,257329,[src_2_29,src_2_34],.surface⟩) (join (PL ⟨60,950,19,2,46,some 50,257329,[src_2_29,src_2_36],.surface⟩) (join (PL ⟨60,950,19,2,51,some 56,257329,[src_2_42,src_2_39],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_2))))
private theorem b20_3 : T 60 950 19 3 0 := JO 39 (join (PL ⟨60,950,19,3,40,some 42,385994,[src_3_25,src_3_30],.surface⟩) (join (PL ⟨60,950,19,3,43,some 45,385994,[src_3_33,src_3_31],.surface⟩) (join (PL ⟨60,950,19,3,46,some 50,385994,[src_3_33,src_3_38],.surface⟩) (join (PL ⟨60,950,19,3,51,some 56,385994,[src_3_44,src_3_40],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_3)))))
private theorem b20_4 : T 60 950 19 4 0 := JO 32 (join (PL ⟨60,950,19,4,33,some 33,514659,[src_4_46,src_4_51],.surface⟩) (join (PL ⟨60,950,19,4,34,some 34,514659,[src_4_46,src_4_54],.surface⟩) (join (PL ⟨60,950,19,4,35,some 36,514659,[src_4_55,src_4_60],.surface⟩) (join (PL ⟨60,950,19,4,37,some 39,514659,[src_4_64,src_4_69],.surface⟩) (join (PL ⟨60,950,19,4,40,some 42,514659,[src_4_72,src_4_76],.surface⟩) (join (PL ⟨60,950,19,4,43,some 45,514659,[src_4_80,src_4_78],.surface⟩) (join (PL ⟨60,950,19,4,46,some 49,514659,[src_4_80,src_4_84],.surface⟩) (join (PL ⟨60,950,19,4,50,some 50,514659,[src_4_80,src_4_86],.surface⟩) (join (PL ⟨60,950,19,4,51,some 54,514659,[src_4_89,src_4_86],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_4))))))))))
theorem catalogue : Catalogue book_2 mWidY_2 mDeg_2 := by
  intro b a hpos hmax
  fin_cases b
  · change a ≤ 7 at hmax; interval_cases a
    · exact b0_1
    · exact b0_2
    · exact b0_3
    · exact b0_4
    · exact b0_5
    · exact b0_6
    · exact b0_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b1_1
    · exact b1_2
    · exact b1_3
    · exact b1_4
    · exact b1_5
    · exact b1_6
    · exact b1_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b2_1
    · exact b2_2
    · exact b2_3
    · exact b2_4
    · exact b2_5
    · exact b2_6
    · exact b2_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b3_1
    · exact b3_2
    · exact b3_3
    · exact b3_4
    · exact b3_5
    · exact b3_6
    · exact b3_7
  · change a ≤ 6 at hmax; interval_cases a
    · exact b4_1
    · exact b4_2
    · exact b4_3
    · exact b4_4
    · exact b4_5
    · exact b4_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b5_1
    · exact b5_2
    · exact b5_3
    · exact b5_4
    · exact b5_5
    · exact b5_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b6_1
    · exact b6_2
    · exact b6_3
    · exact b6_4
    · exact b6_5
    · exact b6_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b7_1
    · exact b7_2
    · exact b7_3
    · exact b7_4
    · exact b7_5
    · exact b7_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b8_1
    · exact b8_2
    · exact b8_3
    · exact b8_4
    · exact b8_5
    · exact b8_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b9_1
    · exact b9_2
    · exact b9_3
    · exact b9_4
    · exact b9_5
    · exact b9_6
  · change a ≤ 5 at hmax; interval_cases a
    · exact b10_1
    · exact b10_2
    · exact b10_3
    · exact b10_4
    · exact b10_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b11_1
    · exact b11_2
    · exact b11_3
    · exact b11_4
    · exact b11_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b12_1
    · exact b12_2
    · exact b12_3
    · exact b12_4
    · exact b12_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b13_1
    · exact b13_2
    · exact b13_3
    · exact b13_4
    · exact b13_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b14_1
    · exact b14_2
    · exact b14_3
    · exact b14_4
    · exact b14_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b15_1
    · exact b15_2
    · exact b15_3
    · exact b15_4
    · exact b15_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b16_1
    · exact b16_2
    · exact b16_3
    · exact b16_4
    · exact b16_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b17_1
    · exact b17_2
    · exact b17_3
    · exact b17_4
    · exact b17_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b18_1
    · exact b18_2
    · exact b18_3
    · exact b18_4
    · exact b18_5
  · change a ≤ 4 at hmax; interval_cases a
    · exact b19_1
    · exact b19_2
    · exact b19_3
    · exact b19_4
  · change a ≤ 4 at hmax; interval_cases a
    · exact b20_1
    · exact b20_2
    · exact b20_3
    · exact b20_4
end Book_2

private theorem small_2 : pricesS2 target book_2 mWidY_2 31 = true := by decide +kernel

theorem count_2 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_2.fee book_2.ordinateCredit book_2.seedCredit mDeg_2 book_2.seedMass mWidY_2)
    (loH : 2388 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2406)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274794853391355137 :=
  count_catalogue Book_2.catalogue small_2 (by decide) F Crt P loH hiH noPole res

def book_3 : Book := ⟨147309224920796207, 15200, 35615435506000, 1302103146430⟩
abbrev mWidY_3 : ℕ := 7600
abbrev mDeg_3 : ℕ := 950

namespace Book_3
private abbrev T := Tail env 2388 2406 target book_3 mWidY_3 mDeg_3
private theorem PL (b : Row env 2388 2406)
    (ok : b.check target book_3 mWidY_3 mDeg_3 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2388 2406 target book_3 mWidY_3 mDeg_3 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2406 2388 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2388) ≤ bk.shape.m * 179623 := by decide) (h7 : bk.shape.J < 131071 - 2406 := by decide)
    (h8 : bk.shape.m * 179623 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179623 := by decide) :
    Done env 2388 2406 target book_3 mWidY_3 mDeg_3 r :=
  power_rect_bank (env := env) (first := 2388) (last := 2406) (target := target) (m := book_3) (mWidY := mWidY_3) (g := mDeg_3) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_3 mWidY_3 mDeg_3 e0 c a s1 = true := by decide +kernel) :
    Done env 2388 2406 target book_3 mWidY_3 mDeg_3 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_3) (mWidY := mWidY_3) (g := mDeg_3) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem JM {e0 e1 c a s0 : ℕ} (s1 : ℕ) (sr : Source env 2388 2406) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.marked⟩ : Row env 2388 2406).check target book_3 mWidY_3 mDeg_3 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.marked⟩ ok wt trivial) tl
private theorem JS {e0 e1 c a s0 : ℕ} (s1 : ℕ) (sr : Source env 2388 2406) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.surface⟩ : Row env 2388 2406).check target book_3 mWidY_3 mDeg_3 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.surface⟩ ok wt trivial) tl
private theorem JA {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.ambient⟩ : Row env 2388 2406).check target book_3 mWidY_3 mDeg_3 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.ambient⟩ ok wt trivial) tl
private theorem JAF {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.affine⟩ : Row env 2388 2406).check target book_3 mWidY_3 mDeg_3 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.affine⟩ ok wt trivial) tl
private theorem JO {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_3 mWidY_3 mDeg_3 e0 c a s1 = true := by decide +kernel) : T e0 e1 c a s0 :=
  join (O2 e0 e1 c a s0 s1 h1 h2 h3 h4 h5) tl
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128665 - 1) loS shS)) 2406 2388 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2388) ≤ bk.shape.m * 179623 := by decide) (h7 : bk.shape.J < 131071 - 2406 := by decide)
    (h8 : bk.shape.m * 179623 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179623 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128665 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b0_1 : T 32 32 14 1 0 := JAF 140 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_32_14_1)
private theorem b0_2 : T 32 32 14 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 178 src_2_50 (L0 lb4 lb4_ok 244000 15000 Leaves.lf_32_14_2)))))
private theorem b0_3 : T 32 32 14 3 0 := JO 34 (JM 35 src_3_18 (JM 49 src_3_19 (JM 220 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_32_14_3))))
private theorem b0_4 : T 32 32 14 4 0 := JO 27 (JM 30 src_4_29 (JM 62 src_4_38 (JM 290 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_32_14_4))))
private theorem b0_5 : T 32 32 14 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 45 src_5_32 (JM 139 src_5_114 (JM 402 src_5_148 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_32_14_5))))))
private theorem b0_6 : T 32 32 14 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 582 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_32_14_6))))))))))
private theorem b0_7 : T 32 32 14 7 0 := JA 0 (JM 11 src_7_9 (JM 27 src_7_24 (JM 49 src_7_80 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 982 src_7_288 (L0 lb1 lb1_ok 184000 75000 Leaves.lf_32_14_7))))))))))
private theorem b1_1 : T 33 33 15 1 0 := JAF 140 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_33_15_1)
private theorem b1_2 : T 33 33 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 178 src_2_50 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_33_15_2)))))
private theorem b1_3 : T 33 33 15 3 0 := JO 35 (JM 36 src_3_19 (JM 49 src_3_23 (JM 218 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_33_15_3))))
private theorem b1_4 : T 33 33 15 4 0 := JO 27 (JM 31 src_4_29 (JM 62 src_4_44 (JM 284 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_33_15_4))))
private theorem b1_5 : T 33 33 15 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 45 src_5_32 (JM 139 src_5_114 (JM 394 src_5_148 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_33_15_5))))))
private theorem b1_6 : T 33 33 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 564 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_33_15_6))))))))))
private theorem b1_7 : T 33 33 15 7 0 := JA 0 (JS 11 src_7_9 (JM 27 src_7_24 (JM 49 src_7_80 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 938 src_7_288 (L0 lb1 lb1_ok 184000 75000 Leaves.lf_33_15_7))))))))))
private theorem b2_1 : T 34 34 15 1 0 := JAF 126 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_34_15_1)
private theorem b2_2 : T 34 34 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 154 src_2_50 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_34_15_2)))))
private theorem b2_3 : T 34 34 15 3 0 := JO 35 (JM 36 src_3_19 (JM 49 src_3_23 (JM 188 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_34_15_3))))
private theorem b2_4 : T 34 34 15 4 0 := JO 27 (JM 29 src_4_29 (JM 31 src_4_34 (JM 62 src_4_44 (JM 230 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_34_15_4)))))
private theorem b2_5 : T 34 34 15 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 37 src_5_35 (JM 108 src_5_95 (JM 306 src_5_141 (L0 lb0 lb0_ok 231000 28000 Leaves.lf_34_15_5))))))
private theorem b2_6 : T 34 34 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 404 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_34_15_6))))))))))
private theorem b2_7 : T 34 34 15 7 0 := JA 0 (JS 11 src_7_9 (JM 15 src_7_24 (JM 23 src_7_37 (JM 33 src_7_66 (JM 49 src_7_137 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 596 src_7_286 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_34_15_7))))))))))))
private theorem b3_1 : T 35 35 15 1 0 := JAF 114 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_35_15_1)
private theorem b3_2 : T 35 35 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 136 src_2_50 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_35_15_2)))))
private theorem b3_3 : T 35 35 15 3 0 := JO 35 (JM 36 src_3_19 (JM 37 src_3_23 (JM 49 src_3_24 (JM 168 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_3)))))
private theorem b3_4 : T 35 35 15 4 0 := JO 27 (JM 29 src_4_29 (JM 30 src_4_34 (JM 49 src_4_38 (JM 194 src_4_86 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_4)))))
private theorem b3_5 : T 35 35 15 5 0 := JO 19 (JM 23 src_5_27 (JM 30 src_5_35 (JM 74 src_5_51 (JM 244 src_5_130 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_5)))))
private theorem b3_6 : T 35 35 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 316 src_6_234 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_35_15_6)))))))))
private theorem b3_7 : T 35 35 15 7 0 := JA 0 (JS 11 src_7_9 (JM 15 src_7_24 (JM 19 src_7_37 (JM 23 src_7_52 (JM 30 src_7_66 (JM 39 src_7_106 (JM 49 src_7_185 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 414 src_7_286 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_35_15_7))))))))))))))
private theorem b4_1 : T 36 36 15 1 0 := JAF 106 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_36_15_1)
private theorem b4_2 : T 36 36 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 124 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_36_15_2)))))
private theorem b4_3 : T 36 36 15 3 0 := JO 36 (JM 37 src_3_23 (JM 49 src_3_24 (JM 148 src_3_40 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_36_15_3))))
private theorem b4_4 : T 36 36 15 4 0 := JO 29 (JM 30 src_4_34 (JM 45 src_4_38 (JM 170 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_36_15_4))))
private theorem b4_5 : T 36 36 15 5 0 := JO 19 (JM 23 src_5_27 (JM 32 src_5_35 (JM 74 src_5_65 (JM 202 src_5_130 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_36_15_5)))))
private theorem b4_6 : T 36 36 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 27 src_6_37 (JM 41 src_6_55 (JM 74 src_6_159 (JM 139 src_6_196 (JM 256 src_6_220 (L0 lb0 lb0_ok 231000 28000 Leaves.lf_36_15_6)))))))))
private theorem b5_1 : T 37 37 15 1 0 := JAF 98 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_37_15_1)
private theorem b5_2 : T 37 37 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 112 src_2_50 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_37_15_2))))))
private theorem b5_3 : T 37 37 15 3 0 := JO 36 (JM 37 src_3_23 (JM 45 src_3_24 (JM 132 src_3_38 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_37_15_3))))
private theorem b5_4 : T 37 37 15 4 0 := JO 29 (JM 31 src_4_34 (JM 45 src_4_44 (JM 152 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_4))))
private theorem b5_5 : T 37 37 15 5 0 := JO 19 (JM 23 src_5_27 (JM 29 src_5_35 (JM 62 src_5_47 (JM 174 src_5_128 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_5)))))
private theorem b5_6 : T 37 37 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 139 src_6_196 (JM 210 src_6_220 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_6))))))))))
private theorem b6_1 : T 38 38 15 1 0 := JAF 92 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_38_15_1)
private theorem b6_2 : T 38 38 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 104 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_38_15_2))))))
private theorem b6_3 : T 38 38 15 3 0 := JO 36 (JS 37 src_3_23 (JM 39 src_3_24 (JM 45 src_3_30 (JM 120 src_3_38 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_38_15_3)))))
private theorem b6_4 : T 38 38 15 4 0 := JO 29 (JM 30 src_4_34 (JM 32 src_4_38 (JM 45 src_4_50 (JM 138 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_4)))))
private theorem b6_5 : T 38 38 15 5 0 := JO 19 (JM 23 src_5_27 (JM 29 src_5_35 (JM 62 src_5_47 (JM 154 src_5_128 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_5)))))
private theorem b6_6 : T 38 38 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 139 src_6_196 (JM 178 src_6_220 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_6))))))))))
private theorem b7_1 : T 39 39 15 1 0 := JAF 88 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_39_15_1)
private theorem b7_2 : T 39 39 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 98 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_39_15_2))))))
private theorem b7_3 : T 39 39 15 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 45 src_3_30 (JM 110 src_3_38 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_39_15_3)))))
private theorem b7_4 : T 39 39 15 4 0 := JO 30 (JM 32 src_4_38 (JM 45 src_4_50 (JM 126 src_4_84 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_39_15_4))))
private theorem b7_5 : T 39 39 15 5 0 := JO 19 (JM 23 src_5_27 (JM 27 src_5_35 (JM 49 src_5_41 (JM 138 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_39_15_5)))))
private theorem b7_6 : T 39 39 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 108 src_6_196 (JM 154 src_6_211 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_39_15_6))))))))))
private theorem b8_1 : T 40 40 15 1 0 := JAF 84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_1)
private theorem b8_2 : T 40 40 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 92 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_2))))))
private theorem b8_3 : T 40 40 15 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 45 src_3_30 (JM 102 src_3_38 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_3)))))
private theorem b8_4 : T 40 40 15 4 0 := JO 30 (JM 31 src_4_38 (JM 32 src_4_44 (JM 41 src_4_50 (JM 114 src_4_78 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_40_15_4)))))
private theorem b8_5 : T 40 40 15 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 45 src_5_41 (JM 124 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_40_15_5)))))
private theorem b8_6 : T 40 40 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 136 src_6_196 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_40_15_6)))))))))
private theorem b9_1 : T 41 41 16 1 0 := JAF 84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_1)
private theorem b9_2 : T 41 41 16 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 92 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_2))))))
private theorem b9_3 : T 41 41 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 49 src_3_30 (JM 102 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_3)))))
private theorem b9_4 : T 41 41 16 4 0 := JO 30 (JS 31 src_4_38 (JM 33 src_4_44 (JM 45 src_4_53 (JM 114 src_4_84 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_41_16_4)))))
private theorem b9_5 : T 41 41 16 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 49 src_5_41 (JM 124 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_41_16_5)))))
private theorem b9_6 : T 41 41 16 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JS 19 src_6_27 (JM 23 src_6_37 (JM 30 src_6_46 (JM 45 src_6_74 (JM 74 src_6_174 (JM 134 src_6_196 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_41_16_6)))))))))
private theorem b10_1 : T 42 42 16 1 0 := JAF 80 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_42_16_1)
private theorem b10_2 : T 42 42 16 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 86 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_42_16_2)))))
private theorem b10_3 : T 42 42 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JM 49 src_3_31 (JM 94 src_3_40 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_42_16_3))))))
private theorem b10_4 : T 42 42 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JM 33 src_4_51 (JM 41 src_4_54 (JM 104 src_4_78 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_42_16_4))))))
private theorem b10_5 : T 42 42 16 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 29 src_5_41 (JM 49 src_5_47 (JM 114 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_42_16_5))))))
private theorem b11_1 : T 43 43 16 1 0 := JAF 78 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_1)
private theorem b11_2 : T 43 43 16 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 82 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_2)))))
private theorem b11_3 : T 43 43 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JM 49 src_3_31 (JM 90 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_3))))))
private theorem b11_4 : T 43 43 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JM 34 src_4_54 (JM 45 src_4_60 (JM 98 src_4_84 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_43_16_4)))))))
private theorem b11_5 : T 43 43 16 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 29 src_5_41 (JM 45 src_5_47 (JM 106 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_43_16_5))))))
private theorem b12_1 : T 44 45 16 1 0 := JAF 76 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_1)
private theorem b12_2 : T 44 45 16 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 78 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_2)))))
private theorem b12_3 : T 44 45 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JM 49 src_3_38 (JM 84 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_3)))))))
private theorem b12_4 : T 44 45 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 35 src_4_54 (JM 45 src_4_63 (JM 92 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_4)))))))
private theorem b12_5 : T 44 45 16 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JM 30 src_5_41 (JM 45 src_5_51 (JM 98 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_44_16_5))))))
private theorem b13_1 : T 46 47 17 1 0 := JAF 72 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_1)
private theorem b13_2 : T 46 47 17 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 76 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_2)))))
private theorem b13_3 : T 46 47 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 80 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_3)))))))
private theorem b13_4 : T 46 47 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JM 45 src_4_69 (JM 86 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_4))))))))
private theorem b13_5 : T 46 47 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JM 34 src_5_47 (JM 49 src_5_77 (JM 92 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_46_17_5)))))))
private theorem b14_1 : T 48 49 17 1 0 := JAF 68 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_48_17_1)
private theorem b14_2 : T 48 49 17 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 70 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_2)))))
private theorem b14_3 : T 48 49 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 74 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_3))))))))
private theorem b14_4 : T 48 49 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JS 39 src_4_69 (JM 45 src_4_76 (JM 78 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_4)))))))))
private theorem b14_5 : T 48 49 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 30 src_5_41 (JS 32 src_5_51 (JM 33 src_5_65 (JM 37 src_5_70 (JM 49 src_5_97 (JM 80 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_48_17_5)))))))))
private theorem b15_1 : T 50 51 17 1 0 := JAF 64 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_50_17_1)
private theorem b15_2 : T 50 51 17 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (join (PL ⟨50,51,17,2,63,some 66,257329,[src_2_47,src_2_50],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_2)))))
private theorem b15_3 : T 50 51 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 68 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_3))))))))
private theorem b15_4 : T 50 51 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JS 39 src_4_69 (JM 45 src_4_76 (JM 70 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_4)))))))))
private theorem b15_5 : T 50 51 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JM 35 src_5_80 (JM 36 src_5_85 (JM 39 src_5_92 (JM 49 src_5_103 (JM 72 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_50_17_5)))))))))))))
private theorem b16_1 : T 52 53 18 1 0 := JAF 62 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_52_18_1)
private theorem b16_2 : T 52 53 18 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (join (PL ⟨52,53,18,2,63,some 66,257329,[src_2_47,src_2_50],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_2)))))
private theorem b16_3 : T 52 53 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 66 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_3))))))))
private theorem b16_4 : T 52 53 18 4 0 := JO 31 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JM 49 src_4_84 (JM 68 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_4)))))))))
private theorem b16_5 : T 52 53 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JM 37 src_5_92 (JM 39 src_5_97 (JM 41 src_5_103 (JM 49 src_5_107 (JM 68 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_52_18_5)))))))))))))))
private theorem b17_1 : T 54 55 18 1 0 := JAF 60 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_54_18_1)
private theorem b17_2 : T 54 55 18 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_2))))
private theorem b17_3 : T 54 55 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_3)))))))
private theorem b17_4 : T 54 55 18 4 0 := JO 31 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JM 49 src_4_84 (JM 64 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_4)))))))))
private theorem b17_5 : T 54 55 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JS 37 src_5_92 (JM 39 src_5_97 (JM 45 src_5_103 (JM 62 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_54_18_5))))))))))))))
private theorem b18_1 : T 56 57 18 1 0 := JAF 58 (L0 lb0 lb0_ok 251000 8000 Leaves.lf_56_18_1)
private theorem b18_2 : T 56 57 18 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 60 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_2))))
private theorem b18_3 : T 56 57 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JS 60 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_3)))))))
private theorem b18_4 : T 56 57 18 4 0 := JO 31 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JS 49 src_4_84 (JM 60 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_4)))))))))
private theorem b18_5 : T 56 57 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JS 37 src_5_92 (JS 39 src_5_97 (JM 41 src_5_103 (JM 45 src_5_107 (JM 54 src_5_114 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_56_18_5)))))))))))))))
private theorem b19_1 : T 58 59 19 1 0 := JAF 56 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_58_19_1)
private theorem b19_2 : T 58 59 19 2 0 := JO 41 (JS 42 src_2_27 (JS 45 src_2_34 (JS 49 src_2_36 (JS 58 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_2)))))
private theorem b19_3 : T 58 59 19 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JS 58 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_3)))))))
private theorem b19_4 : T 58 59 19 4 0 := JO 31 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JS 49 src_4_84 (JM 58 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_4)))))))))
private theorem b20_1 : T 60 950 19 1 0 := JAF 54 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_60_19_1)
private theorem b20_2 : T 60 950 19 2 0 := JO 42 (join (PL ⟨60,950,19,2,43,some 45,257329,[src_2_29,src_2_34],.surface⟩) (join (PL ⟨60,950,19,2,46,some 50,257329,[src_2_29,src_2_36],.surface⟩) (join (PL ⟨60,950,19,2,51,some 56,257329,[src_2_42,src_2_39],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_2))))
private theorem b20_3 : T 60 950 19 3 0 := JO 39 (join (PL ⟨60,950,19,3,40,some 42,385994,[src_3_25,src_3_30],.surface⟩) (join (PL ⟨60,950,19,3,43,some 45,385994,[src_3_33,src_3_31],.surface⟩) (join (PL ⟨60,950,19,3,46,some 50,385994,[src_3_33,src_3_38],.surface⟩) (join (PL ⟨60,950,19,3,51,some 56,385994,[src_3_44,src_3_40],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_3)))))
private theorem b20_4 : T 60 950 19 4 0 := JO 32 (join (PL ⟨60,950,19,4,33,some 33,514659,[src_4_46,src_4_51],.surface⟩) (join (PL ⟨60,950,19,4,34,some 34,514659,[src_4_46,src_4_54],.surface⟩) (join (PL ⟨60,950,19,4,35,some 36,514659,[src_4_55,src_4_60],.surface⟩) (join (PL ⟨60,950,19,4,37,some 39,514659,[src_4_64,src_4_69],.surface⟩) (join (PL ⟨60,950,19,4,40,some 42,514659,[src_4_72,src_4_76],.surface⟩) (join (PL ⟨60,950,19,4,43,some 45,514659,[src_4_80,src_4_78],.surface⟩) (join (PL ⟨60,950,19,4,46,some 49,514659,[src_4_80,src_4_84],.surface⟩) (join (PL ⟨60,950,19,4,50,some 50,514659,[src_4_80,src_4_86],.surface⟩) (join (PL ⟨60,950,19,4,51,some 54,514659,[src_4_89,src_4_86],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_4))))))))))
theorem catalogue : Catalogue book_3 mWidY_3 mDeg_3 := by
  intro b a hpos hmax
  fin_cases b
  · change a ≤ 7 at hmax; interval_cases a
    · exact b0_1
    · exact b0_2
    · exact b0_3
    · exact b0_4
    · exact b0_5
    · exact b0_6
    · exact b0_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b1_1
    · exact b1_2
    · exact b1_3
    · exact b1_4
    · exact b1_5
    · exact b1_6
    · exact b1_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b2_1
    · exact b2_2
    · exact b2_3
    · exact b2_4
    · exact b2_5
    · exact b2_6
    · exact b2_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b3_1
    · exact b3_2
    · exact b3_3
    · exact b3_4
    · exact b3_5
    · exact b3_6
    · exact b3_7
  · change a ≤ 6 at hmax; interval_cases a
    · exact b4_1
    · exact b4_2
    · exact b4_3
    · exact b4_4
    · exact b4_5
    · exact b4_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b5_1
    · exact b5_2
    · exact b5_3
    · exact b5_4
    · exact b5_5
    · exact b5_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b6_1
    · exact b6_2
    · exact b6_3
    · exact b6_4
    · exact b6_5
    · exact b6_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b7_1
    · exact b7_2
    · exact b7_3
    · exact b7_4
    · exact b7_5
    · exact b7_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b8_1
    · exact b8_2
    · exact b8_3
    · exact b8_4
    · exact b8_5
    · exact b8_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b9_1
    · exact b9_2
    · exact b9_3
    · exact b9_4
    · exact b9_5
    · exact b9_6
  · change a ≤ 5 at hmax; interval_cases a
    · exact b10_1
    · exact b10_2
    · exact b10_3
    · exact b10_4
    · exact b10_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b11_1
    · exact b11_2
    · exact b11_3
    · exact b11_4
    · exact b11_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b12_1
    · exact b12_2
    · exact b12_3
    · exact b12_4
    · exact b12_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b13_1
    · exact b13_2
    · exact b13_3
    · exact b13_4
    · exact b13_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b14_1
    · exact b14_2
    · exact b14_3
    · exact b14_4
    · exact b14_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b15_1
    · exact b15_2
    · exact b15_3
    · exact b15_4
    · exact b15_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b16_1
    · exact b16_2
    · exact b16_3
    · exact b16_4
    · exact b16_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b17_1
    · exact b17_2
    · exact b17_3
    · exact b17_4
    · exact b17_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b18_1
    · exact b18_2
    · exact b18_3
    · exact b18_4
    · exact b18_5
  · change a ≤ 4 at hmax; interval_cases a
    · exact b19_1
    · exact b19_2
    · exact b19_3
    · exact b19_4
  · change a ≤ 4 at hmax; interval_cases a
    · exact b20_1
    · exact b20_2
    · exact b20_3
    · exact b20_4
end Book_3

private theorem small_3 : pricesS2 target book_3 mWidY_3 31 = true := by decide +kernel

theorem count_3 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_3.fee book_3.ordinateCredit book_3.seedCredit mDeg_3 book_3.seedMass mWidY_3)
    (loH : 2388 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2406)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274794853391355137 :=
  count_catalogue Book_3.catalogue small_3 (by decide) F Crt P loH hiH noPole res

def book_4 : Book := ⟨145927317768985599, 9960, 32170465193000, 1329915364265⟩
abbrev mWidY_4 : ℕ := 7688
abbrev mDeg_4 : ℕ := 602

namespace Book_4
private abbrev T := Tail env 2388 2406 target book_4 mWidY_4 mDeg_4
private theorem PL (b : Row env 2388 2406)
    (ok : b.check target book_4 mWidY_4 mDeg_4 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2388 2406 target book_4 mWidY_4 mDeg_4 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2406 2388 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2388) ≤ bk.shape.m * 179623 := by decide) (h7 : bk.shape.J < 131071 - 2406 := by decide)
    (h8 : bk.shape.m * 179623 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179623 := by decide) :
    Done env 2388 2406 target book_4 mWidY_4 mDeg_4 r :=
  power_rect_bank (env := env) (first := 2388) (last := 2406) (target := target) (m := book_4) (mWidY := mWidY_4) (g := mDeg_4) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_4 mWidY_4 mDeg_4 e0 c a s1 = true := by decide +kernel) :
    Done env 2388 2406 target book_4 mWidY_4 mDeg_4 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_4) (mWidY := mWidY_4) (g := mDeg_4) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem JM {e0 e1 c a s0 : ℕ} (s1 : ℕ) (sr : Source env 2388 2406) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.marked⟩ : Row env 2388 2406).check target book_4 mWidY_4 mDeg_4 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.marked⟩ ok wt trivial) tl
private theorem JS {e0 e1 c a s0 : ℕ} (s1 : ℕ) (sr : Source env 2388 2406) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.surface⟩ : Row env 2388 2406).check target book_4 mWidY_4 mDeg_4 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.surface⟩ ok wt trivial) tl
private theorem JA {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.ambient⟩ : Row env 2388 2406).check target book_4 mWidY_4 mDeg_4 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.ambient⟩ ok wt trivial) tl
private theorem JAF {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.affine⟩ : Row env 2388 2406).check target book_4 mWidY_4 mDeg_4 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.affine⟩ ok wt trivial) tl
private theorem JO {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_4 mWidY_4 mDeg_4 e0 c a s1 = true := by decide +kernel) : T e0 e1 c a s0 :=
  join (O2 e0 e1 c a s0 s1 h1 h2 h3 h4 h5) tl
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128665 - 1) loS shS)) 2406 2388 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2388) ≤ bk.shape.m * 179623 := by decide) (h7 : bk.shape.J < 131071 - 2406 := by decide)
    (h8 : bk.shape.m * 179623 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179623 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128665 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b0_1 : T 32 32 14 1 0 := JAF 140 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_32_14_1)
private theorem b0_2 : T 32 32 14 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 178 src_2_50 (L0 lb4 lb4_ok 244000 15000 Leaves.lf_32_14_2))))))
private theorem b0_3 : T 32 32 14 3 0 := JO 34 (JM 35 src_3_18 (JM 49 src_3_19 (JM 220 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_32_14_3))))
private theorem b0_4 : T 32 32 14 4 0 := JO 27 (JM 30 src_4_29 (JM 62 src_4_38 (JM 290 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_32_14_4))))
private theorem b0_5 : T 32 32 14 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 45 src_5_32 (JM 139 src_5_114 (JM 402 src_5_148 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_32_14_5))))))
private theorem b0_6 : T 32 32 14 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 582 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_32_14_6))))))))))
private theorem b0_7 : T 32 32 14 7 0 := JA 0 (JM 11 src_7_9 (JM 27 src_7_24 (JM 49 src_7_80 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 982 src_7_288 (L0 lb1 lb1_ok 184000 75000 Leaves.lf_32_14_7))))))))))
private theorem b1_1 : T 33 33 15 1 0 := JAF 140 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_33_15_1)
private theorem b1_2 : T 33 33 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 178 src_2_50 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_33_15_2))))))
private theorem b1_3 : T 33 33 15 3 0 := JO 35 (JM 36 src_3_19 (JM 49 src_3_23 (JM 218 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_33_15_3))))
private theorem b1_4 : T 33 33 15 4 0 := JO 27 (JM 31 src_4_29 (JM 62 src_4_44 (JM 284 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_33_15_4))))
private theorem b1_5 : T 33 33 15 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 45 src_5_32 (JM 139 src_5_114 (JM 394 src_5_148 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_33_15_5))))))
private theorem b1_6 : T 33 33 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 564 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_33_15_6))))))))))
private theorem b1_7 : T 33 33 15 7 0 := JA 0 (JS 11 src_7_9 (JM 15 src_7_24 (JM 27 src_7_37 (JM 49 src_7_80 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 938 src_7_288 (L0 lb1 lb1_ok 184000 75000 Leaves.lf_33_15_7)))))))))))
private theorem b2_1 : T 34 34 15 1 0 := JAF 126 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_34_15_1)
private theorem b2_2 : T 34 34 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 154 src_2_50 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_34_15_2))))))
private theorem b2_3 : T 34 34 15 3 0 := JO 35 (JM 36 src_3_19 (JM 49 src_3_23 (JM 188 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_34_15_3))))
private theorem b2_4 : T 34 34 15 4 0 := JO 27 (JM 29 src_4_29 (JM 31 src_4_34 (JM 62 src_4_44 (JM 230 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_34_15_4)))))
private theorem b2_5 : T 34 34 15 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 37 src_5_35 (JM 108 src_5_95 (JM 306 src_5_141 (L0 lb0 lb0_ok 231000 28000 Leaves.lf_34_15_5))))))
private theorem b2_6 : T 34 34 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 404 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_34_15_6))))))))))
private theorem b2_7 : T 34 34 15 7 0 := JA 0 (JS 11 src_7_9 (JM 15 src_7_24 (JM 23 src_7_37 (JM 33 src_7_66 (JM 49 src_7_137 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 596 src_7_286 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_34_15_7))))))))))))
private theorem b3_1 : T 35 35 15 1 0 := JAF 114 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_35_15_1)
private theorem b3_2 : T 35 35 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 136 src_2_50 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_35_15_2))))))
private theorem b3_3 : T 35 35 15 3 0 := JO 35 (JM 36 src_3_19 (JM 37 src_3_23 (JM 49 src_3_24 (JM 168 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_3)))))
private theorem b3_4 : T 35 35 15 4 0 := JO 27 (JM 29 src_4_29 (JM 30 src_4_34 (JM 49 src_4_38 (JM 194 src_4_86 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_4)))))
private theorem b3_5 : T 35 35 15 5 0 := JO 19 (JM 23 src_5_27 (JM 30 src_5_35 (JM 74 src_5_51 (JM 244 src_5_130 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_5)))))
private theorem b3_6 : T 35 35 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 316 src_6_234 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_35_15_6)))))))))
private theorem b3_7 : T 35 35 15 7 0 := JA 0 (JS 11 src_7_9 (JM 15 src_7_24 (JM 19 src_7_37 (JM 23 src_7_52 (JM 30 src_7_66 (JM 39 src_7_106 (JM 49 src_7_185 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 414 src_7_286 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_35_15_7))))))))))))))
private theorem b4_1 : T 36 36 15 1 0 := JAF 106 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_36_15_1)
private theorem b4_2 : T 36 36 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 124 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_36_15_2)))))))
private theorem b4_3 : T 36 36 15 3 0 := JO 36 (JM 37 src_3_23 (JM 49 src_3_24 (JM 148 src_3_40 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_36_15_3))))
private theorem b4_4 : T 36 36 15 4 0 := JO 29 (JM 30 src_4_34 (JM 45 src_4_38 (JM 170 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_36_15_4))))
private theorem b4_5 : T 36 36 15 5 0 := JO 19 (JM 23 src_5_27 (JM 32 src_5_35 (JM 74 src_5_65 (JM 202 src_5_130 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_36_15_5)))))
private theorem b4_6 : T 36 36 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 27 src_6_37 (JM 41 src_6_55 (JM 74 src_6_159 (JM 139 src_6_196 (JM 256 src_6_220 (L0 lb0 lb0_ok 231000 28000 Leaves.lf_36_15_6)))))))))
private theorem b5_1 : T 37 37 15 1 0 := JAF 98 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_37_15_1)
private theorem b5_2 : T 37 37 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 112 src_2_50 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_37_15_2)))))))
private theorem b5_3 : T 37 37 15 3 0 := JO 36 (JS 37 src_3_23 (JM 45 src_3_24 (JM 132 src_3_38 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_37_15_3))))
private theorem b5_4 : T 37 37 15 4 0 := JO 29 (JM 31 src_4_34 (JM 45 src_4_44 (JM 152 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_4))))
private theorem b5_5 : T 37 37 15 5 0 := JO 19 (JM 23 src_5_27 (JM 29 src_5_35 (JM 62 src_5_47 (JM 174 src_5_128 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_5)))))
private theorem b5_6 : T 37 37 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 139 src_6_196 (JM 210 src_6_220 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_6))))))))))
private theorem b6_1 : T 38 38 15 1 0 := JAF 92 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_38_15_1)
private theorem b6_2 : T 38 38 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 104 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_38_15_2)))))))
private theorem b6_3 : T 38 38 15 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 45 src_3_30 (JM 120 src_3_38 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_38_15_3)))))
private theorem b6_4 : T 38 38 15 4 0 := JO 29 (JM 30 src_4_34 (JM 32 src_4_38 (JM 45 src_4_50 (JM 138 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_4)))))
private theorem b6_5 : T 38 38 15 5 0 := JO 19 (JM 23 src_5_27 (JM 29 src_5_35 (JM 62 src_5_47 (JM 154 src_5_128 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_5)))))
private theorem b6_6 : T 38 38 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 139 src_6_196 (JM 178 src_6_220 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_6))))))))))
private theorem b7_1 : T 39 39 15 1 0 := JAF 88 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_39_15_1)
private theorem b7_2 : T 39 39 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 98 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_39_15_2)))))))
private theorem b7_3 : T 39 39 15 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 45 src_3_30 (JM 110 src_3_38 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_39_15_3)))))
private theorem b7_4 : T 39 39 15 4 0 := JO 30 (JM 32 src_4_38 (JM 45 src_4_50 (JM 126 src_4_84 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_39_15_4))))
private theorem b7_5 : T 39 39 15 5 0 := JO 19 (JM 23 src_5_27 (JM 27 src_5_35 (JM 49 src_5_41 (JM 138 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_39_15_5)))))
private theorem b7_6 : T 39 39 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 108 src_6_196 (JM 154 src_6_211 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_39_15_6))))))))))
private theorem b8_1 : T 40 40 15 1 0 := JAF 84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_1)
private theorem b8_2 : T 40 40 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 92 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_2)))))))
private theorem b8_3 : T 40 40 15 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 45 src_3_30 (JM 102 src_3_38 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_3)))))
private theorem b8_4 : T 40 40 15 4 0 := JO 30 (JM 31 src_4_38 (JM 32 src_4_44 (JM 41 src_4_50 (JM 114 src_4_78 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_40_15_4)))))
private theorem b8_5 : T 40 40 15 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 45 src_5_41 (JM 124 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_40_15_5)))))
private theorem b8_6 : T 40 40 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 136 src_6_196 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_40_15_6)))))))))
private theorem b9_1 : T 41 41 16 1 0 := JAF 84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_1)
private theorem b9_2 : T 41 41 16 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 92 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_2)))))))
private theorem b9_3 : T 41 41 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 49 src_3_30 (JM 102 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_3)))))
private theorem b9_4 : T 41 41 16 4 0 := JO 30 (JS 31 src_4_38 (JM 33 src_4_44 (JM 45 src_4_53 (JM 114 src_4_84 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_41_16_4)))))
private theorem b9_5 : T 41 41 16 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 49 src_5_41 (JM 124 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_41_16_5)))))
private theorem b9_6 : T 41 41 16 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JS 19 src_6_27 (JM 23 src_6_37 (JM 30 src_6_46 (JM 45 src_6_74 (JM 74 src_6_174 (JM 134 src_6_196 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_41_16_6)))))))))
private theorem b10_1 : T 42 42 16 1 0 := JAF 80 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_42_16_1)
private theorem b10_2 : T 42 42 16 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 86 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_42_16_2)))))))
private theorem b10_3 : T 42 42 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JM 49 src_3_31 (JM 94 src_3_40 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_42_16_3))))))
private theorem b10_4 : T 42 42 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JM 34 src_4_51 (JM 45 src_4_60 (JM 104 src_4_84 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_42_16_4))))))
private theorem b10_5 : T 42 42 16 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 29 src_5_41 (JM 49 src_5_47 (JM 114 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_42_16_5))))))
private theorem b11_1 : T 43 43 16 1 0 := JAF 78 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_1)
private theorem b11_2 : T 43 43 16 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 82 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_2)))))))
private theorem b11_3 : T 43 43 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JM 49 src_3_31 (JM 90 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_3))))))
private theorem b11_4 : T 43 43 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JM 45 src_4_60 (JM 98 src_4_84 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_43_16_4)))))))
private theorem b11_5 : T 43 43 16 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 29 src_5_41 (JM 45 src_5_47 (JM 106 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_43_16_5))))))
private theorem b12_1 : T 44 45 16 1 0 := JAF 76 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_1)
private theorem b12_2 : T 44 45 16 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 78 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_2)))))))
private theorem b12_3 : T 44 45 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JM 49 src_3_38 (JM 84 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_3)))))))
private theorem b12_4 : T 44 45 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JM 45 src_4_69 (JM 92 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_4))))))))
private theorem b12_5 : T 44 45 16 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JM 30 src_5_41 (JM 45 src_5_51 (JM 98 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_44_16_5))))))
private theorem b13_1 : T 46 47 17 1 0 := JAF 72 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_1)
private theorem b13_2 : T 46 47 17 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 76 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_2)))))))
private theorem b13_3 : T 46 47 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 80 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_3)))))))
private theorem b13_4 : T 46 47 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JM 45 src_4_71 (JM 86 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_4))))))))
private theorem b13_5 : T 46 47 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JM 34 src_5_47 (JM 49 src_5_77 (JM 92 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_46_17_5)))))))
private theorem b14_1 : T 48 49 17 1 0 := JAF 68 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_48_17_1)
private theorem b14_2 : T 48 49 17 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 70 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_2)))))))
private theorem b14_3 : T 48 49 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 74 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_3))))))))
private theorem b14_4 : T 48 49 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JS 39 src_4_69 (JM 45 src_4_76 (JM 78 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_4)))))))))
private theorem b14_5 : T 48 49 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 30 src_5_41 (JS 32 src_5_51 (JM 33 src_5_65 (JM 37 src_5_70 (JM 49 src_5_97 (JM 80 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_48_17_5)))))))))
private theorem b15_1 : T 50 51 17 1 0 := JAF 64 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_50_17_1)
private theorem b15_2 : T 50 51 17 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (join (PL ⟨50,51,17,2,63,some 66,257329,[src_2_47,src_2_50],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_2)))))))
private theorem b15_3 : T 50 51 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 68 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_3))))))))
private theorem b15_4 : T 50 51 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JS 39 src_4_69 (JM 45 src_4_76 (JM 70 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_4)))))))))
private theorem b15_5 : T 50 51 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JM 35 src_5_80 (JM 36 src_5_85 (JM 39 src_5_92 (JM 49 src_5_103 (JM 72 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_50_17_5)))))))))))))
private theorem b16_1 : T 52 53 18 1 0 := JAF 62 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_52_18_1)
private theorem b16_2 : T 52 53 18 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (join (PL ⟨52,53,18,2,63,some 66,257329,[src_2_47,src_2_50],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_2)))))))
private theorem b16_3 : T 52 53 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 66 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_3))))))))
private theorem b16_4 : T 52 53 18 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JM 49 src_4_84 (JM 68 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_4))))))))))
private theorem b16_5 : T 52 53 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JM 37 src_5_92 (JM 39 src_5_97 (JM 41 src_5_103 (JM 49 src_5_107 (JM 68 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_52_18_5)))))))))))))))
private theorem b17_1 : T 54 55 18 1 0 := JAF 60 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_54_18_1)
private theorem b17_2 : T 54 55 18 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_2))))))
private theorem b17_3 : T 54 55 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_3)))))))
private theorem b17_4 : T 54 55 18 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JM 49 src_4_84 (JM 64 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_4))))))))))
private theorem b17_5 : T 54 55 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JS 37 src_5_92 (JM 39 src_5_97 (JM 45 src_5_103 (JM 62 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_54_18_5))))))))))))))
private theorem b18_1 : T 56 57 18 1 0 := JAF 58 (L0 lb0 lb0_ok 251000 8000 Leaves.lf_56_18_1)
private theorem b18_2 : T 56 57 18 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 60 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_2))))))
private theorem b18_3 : T 56 57 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JS 60 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_3)))))))
private theorem b18_4 : T 56 57 18 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 35 src_4_54 (JS 37 src_4_63 (JS 41 src_4_71 (JS 45 src_4_78 (JS 49 src_4_84 (JM 60 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_4))))))))))
private theorem b18_5 : T 56 57 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JS 37 src_5_92 (JS 39 src_5_97 (JM 41 src_5_103 (JM 45 src_5_107 (JM 54 src_5_114 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_56_18_5)))))))))))))))
private theorem b19_1 : T 58 59 19 1 0 := JAF 56 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_58_19_1)
private theorem b19_2 : T 58 59 19 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 42 src_2_27 (JS 45 src_2_34 (JS 49 src_2_36 (JS 58 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_2)))))))
private theorem b19_3 : T 58 59 19 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JS 58 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_3)))))))
private theorem b19_4 : T 58 59 19 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 35 src_4_60 (JS 37 src_4_63 (JS 41 src_4_71 (JS 45 src_4_78 (JS 49 src_4_84 (JM 58 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_4)))))))))))
private theorem b20_1 : T 60 602 19 1 0 := JAF 54 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_60_19_1)
private theorem b20_2 : T 60 602 19 2 0 := JO 42 (join (PL ⟨60,602,19,2,43,some 45,257329,[src_2_29,src_2_34],.surface⟩) (join (PL ⟨60,602,19,2,46,some 49,257329,[src_2_29,src_2_36],.surface⟩) (join (PL ⟨60,602,19,2,50,some 50,257329,[src_2_29,src_2_41],.surface⟩) (join (PL ⟨60,602,19,2,51,some 56,257329,[src_2_42,src_2_39],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_2)))))
private theorem b20_3 : T 60 602 19 3 0 := JO 38 (join (PL ⟨60,602,19,3,39,some 39,385994,[src_3_25,src_3_24],.surface⟩) (join (PL ⟨60,602,19,3,40,some 42,385994,[src_3_25,src_3_30],.surface⟩) (join (PL ⟨60,602,19,3,43,some 45,385994,[src_3_33,src_3_31],.surface⟩) (join (PL ⟨60,602,19,3,46,some 50,385994,[src_3_33,src_3_38],.surface⟩) (join (PL ⟨60,602,19,3,51,some 56,385994,[src_3_44,src_3_40],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_3))))))
private theorem b20_4 : T 60 602 19 4 0 := JO 33 (join (PL ⟨60,602,19,4,34,some 34,514659,[src_4_46,src_4_54],.surface⟩) (join (PL ⟨60,602,19,4,35,some 36,514659,[src_4_55,src_4_60],.surface⟩) (join (PL ⟨60,602,19,4,37,some 39,514659,[src_4_64,src_4_69],.surface⟩) (join (PL ⟨60,602,19,4,40,some 42,514659,[src_4_72,src_4_76],.surface⟩) (join (PL ⟨60,602,19,4,43,some 45,514659,[src_4_80,src_4_78],.surface⟩) (join (PL ⟨60,602,19,4,46,some 49,514659,[src_4_80,src_4_84],.surface⟩) (join (PL ⟨60,602,19,4,50,some 50,514659,[src_4_80,src_4_86],.surface⟩) (join (PL ⟨60,602,19,4,51,some 54,514659,[src_4_89,src_4_86],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_4)))))))))
theorem catalogue : Catalogue book_4 mWidY_4 mDeg_4 := by
  intro b a hpos hmax
  fin_cases b
  · change a ≤ 7 at hmax; interval_cases a
    · exact b0_1
    · exact b0_2
    · exact b0_3
    · exact b0_4
    · exact b0_5
    · exact b0_6
    · exact b0_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b1_1
    · exact b1_2
    · exact b1_3
    · exact b1_4
    · exact b1_5
    · exact b1_6
    · exact b1_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b2_1
    · exact b2_2
    · exact b2_3
    · exact b2_4
    · exact b2_5
    · exact b2_6
    · exact b2_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b3_1
    · exact b3_2
    · exact b3_3
    · exact b3_4
    · exact b3_5
    · exact b3_6
    · exact b3_7
  · change a ≤ 6 at hmax; interval_cases a
    · exact b4_1
    · exact b4_2
    · exact b4_3
    · exact b4_4
    · exact b4_5
    · exact b4_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b5_1
    · exact b5_2
    · exact b5_3
    · exact b5_4
    · exact b5_5
    · exact b5_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b6_1
    · exact b6_2
    · exact b6_3
    · exact b6_4
    · exact b6_5
    · exact b6_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b7_1
    · exact b7_2
    · exact b7_3
    · exact b7_4
    · exact b7_5
    · exact b7_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b8_1
    · exact b8_2
    · exact b8_3
    · exact b8_4
    · exact b8_5
    · exact b8_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b9_1
    · exact b9_2
    · exact b9_3
    · exact b9_4
    · exact b9_5
    · exact b9_6
  · change a ≤ 5 at hmax; interval_cases a
    · exact b10_1
    · exact b10_2
    · exact b10_3
    · exact b10_4
    · exact b10_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b11_1
    · exact b11_2
    · exact b11_3
    · exact b11_4
    · exact b11_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b12_1
    · exact b12_2
    · exact b12_3
    · exact b12_4
    · exact b12_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b13_1
    · exact b13_2
    · exact b13_3
    · exact b13_4
    · exact b13_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b14_1
    · exact b14_2
    · exact b14_3
    · exact b14_4
    · exact b14_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b15_1
    · exact b15_2
    · exact b15_3
    · exact b15_4
    · exact b15_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b16_1
    · exact b16_2
    · exact b16_3
    · exact b16_4
    · exact b16_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b17_1
    · exact b17_2
    · exact b17_3
    · exact b17_4
    · exact b17_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b18_1
    · exact b18_2
    · exact b18_3
    · exact b18_4
    · exact b18_5
  · change a ≤ 4 at hmax; interval_cases a
    · exact b19_1
    · exact b19_2
    · exact b19_3
    · exact b19_4
  · change a ≤ 4 at hmax; interval_cases a
    · exact b20_1
    · exact b20_2
    · exact b20_3
    · exact b20_4
end Book_4

private theorem small_4 : pricesS2 target book_4 mWidY_4 31 = true := by decide +kernel

theorem count_4 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_4.fee book_4.ordinateCredit book_4.seedCredit mDeg_4 book_4.seedMass mWidY_4)
    (loH : 2388 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2406)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274794853391355137 :=
  count_catalogue Book_4.catalogue small_4 (by decide) F Crt P loH hiH noPole res

def book_5 : Book := ⟨141197589672380759, 10240, 32170465193000, 1329915364265⟩
abbrev mWidY_5 : ℕ := 7968
abbrev mDeg_5 : ℕ := 595

namespace Book_5
private abbrev T := Tail env 2388 2406 target book_5 mWidY_5 mDeg_5
private theorem PL (b : Row env 2388 2406)
    (ok : b.check target book_5 mWidY_5 mDeg_5 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2388 2406 target book_5 mWidY_5 mDeg_5 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2406 2388 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2388) ≤ bk.shape.m * 179623 := by decide) (h7 : bk.shape.J < 131071 - 2406 := by decide)
    (h8 : bk.shape.m * 179623 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179623 := by decide) :
    Done env 2388 2406 target book_5 mWidY_5 mDeg_5 r :=
  power_rect_bank (env := env) (first := 2388) (last := 2406) (target := target) (m := book_5) (mWidY := mWidY_5) (g := mDeg_5) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_5 mWidY_5 mDeg_5 e0 c a s1 = true := by decide +kernel) :
    Done env 2388 2406 target book_5 mWidY_5 mDeg_5 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_5) (mWidY := mWidY_5) (g := mDeg_5) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem JM {e0 e1 c a s0 : ℕ} (s1 : ℕ) (sr : Source env 2388 2406) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.marked⟩ : Row env 2388 2406).check target book_5 mWidY_5 mDeg_5 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.marked⟩ ok wt trivial) tl
private theorem JS {e0 e1 c a s0 : ℕ} (s1 : ℕ) (sr : Source env 2388 2406) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.surface⟩ : Row env 2388 2406).check target book_5 mWidY_5 mDeg_5 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.surface⟩ ok wt trivial) tl
private theorem JA {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.ambient⟩ : Row env 2388 2406).check target book_5 mWidY_5 mDeg_5 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.ambient⟩ ok wt trivial) tl
private theorem JAF {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.affine⟩ : Row env 2388 2406).check target book_5 mWidY_5 mDeg_5 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.affine⟩ ok wt trivial) tl
private theorem JO {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_5 mWidY_5 mDeg_5 e0 c a s1 = true := by decide +kernel) : T e0 e1 c a s0 :=
  join (O2 e0 e1 c a s0 s1 h1 h2 h3 h4 h5) tl
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128665 - 1) loS shS)) 2406 2388 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2388) ≤ bk.shape.m * 179623 := by decide) (h7 : bk.shape.J < 131071 - 2406 := by decide)
    (h8 : bk.shape.m * 179623 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179623 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128665 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b0_1 : T 32 32 14 1 0 := JAF 140 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_32_14_1)
private theorem b0_2 : T 32 32 14 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 178 src_2_50 (L0 lb4 lb4_ok 244000 15000 Leaves.lf_32_14_2))))))
private theorem b0_3 : T 32 32 14 3 0 := JO 34 (JM 35 src_3_18 (JM 49 src_3_19 (JM 220 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_32_14_3))))
private theorem b0_4 : T 32 32 14 4 0 := JO 27 (JM 30 src_4_29 (JM 62 src_4_38 (JM 290 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_32_14_4))))
private theorem b0_5 : T 32 32 14 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 45 src_5_32 (JM 139 src_5_114 (JM 402 src_5_148 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_32_14_5))))))
private theorem b0_6 : T 32 32 14 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 582 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_32_14_6))))))))))
private theorem b0_7 : T 32 32 14 7 0 := JA 0 (JM 11 src_7_9 (JM 27 src_7_24 (JM 49 src_7_80 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 982 src_7_288 (L0 lb1 lb1_ok 184000 75000 Leaves.lf_32_14_7))))))))))
private theorem b1_1 : T 33 33 15 1 0 := JAF 140 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_33_15_1)
private theorem b1_2 : T 33 33 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 178 src_2_50 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_33_15_2))))))
private theorem b1_3 : T 33 33 15 3 0 := JO 35 (JM 36 src_3_19 (JM 49 src_3_23 (JM 218 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_33_15_3))))
private theorem b1_4 : T 33 33 15 4 0 := JO 27 (JM 31 src_4_29 (JM 62 src_4_44 (JM 284 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_33_15_4))))
private theorem b1_5 : T 33 33 15 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 45 src_5_32 (JM 139 src_5_114 (JM 394 src_5_148 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_33_15_5))))))
private theorem b1_6 : T 33 33 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 564 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_33_15_6))))))))))
private theorem b1_7 : T 33 33 15 7 0 := JA 0 (JS 11 src_7_9 (JM 15 src_7_24 (JM 27 src_7_37 (JM 49 src_7_80 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 938 src_7_288 (L0 lb1 lb1_ok 184000 75000 Leaves.lf_33_15_7)))))))))))
private theorem b2_1 : T 34 34 15 1 0 := JAF 126 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_34_15_1)
private theorem b2_2 : T 34 34 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 154 src_2_50 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_34_15_2))))))
private theorem b2_3 : T 34 34 15 3 0 := JO 35 (JM 36 src_3_19 (JM 49 src_3_23 (JM 188 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_34_15_3))))
private theorem b2_4 : T 34 34 15 4 0 := JO 27 (JM 29 src_4_29 (JM 31 src_4_34 (JM 62 src_4_44 (JM 230 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_34_15_4)))))
private theorem b2_5 : T 34 34 15 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 37 src_5_35 (JM 108 src_5_95 (JM 306 src_5_141 (L0 lb0 lb0_ok 231000 28000 Leaves.lf_34_15_5))))))
private theorem b2_6 : T 34 34 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 404 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_34_15_6))))))))))
private theorem b2_7 : T 34 34 15 7 0 := JA 0 (JS 11 src_7_9 (JM 15 src_7_24 (JM 23 src_7_37 (JM 33 src_7_66 (JM 49 src_7_137 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 596 src_7_286 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_34_15_7))))))))))))
private theorem b3_1 : T 35 35 15 1 0 := JAF 114 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_35_15_1)
private theorem b3_2 : T 35 35 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 136 src_2_50 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_35_15_2))))))
private theorem b3_3 : T 35 35 15 3 0 := JO 35 (JM 36 src_3_19 (JM 37 src_3_23 (JM 49 src_3_24 (JM 168 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_3)))))
private theorem b3_4 : T 35 35 15 4 0 := JO 27 (JM 29 src_4_29 (JM 30 src_4_34 (JM 49 src_4_38 (JM 194 src_4_86 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_4)))))
private theorem b3_5 : T 35 35 15 5 0 := JO 19 (JM 23 src_5_27 (JM 30 src_5_35 (JM 74 src_5_51 (JM 244 src_5_130 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_5)))))
private theorem b3_6 : T 35 35 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 316 src_6_234 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_35_15_6)))))))))
private theorem b3_7 : T 35 35 15 7 0 := JA 0 (JS 11 src_7_9 (JM 15 src_7_24 (JM 19 src_7_37 (JM 23 src_7_52 (JM 30 src_7_66 (JM 39 src_7_106 (JM 49 src_7_185 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 414 src_7_286 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_35_15_7))))))))))))))
private theorem b4_1 : T 36 36 15 1 0 := JAF 106 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_36_15_1)
private theorem b4_2 : T 36 36 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 124 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_36_15_2)))))))
private theorem b4_3 : T 36 36 15 3 0 := JO 36 (JM 37 src_3_23 (JM 49 src_3_24 (JM 148 src_3_40 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_36_15_3))))
private theorem b4_4 : T 36 36 15 4 0 := JO 29 (JM 30 src_4_34 (JM 45 src_4_38 (JM 170 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_36_15_4))))
private theorem b4_5 : T 36 36 15 5 0 := JO 19 (JM 23 src_5_27 (JM 32 src_5_35 (JM 74 src_5_65 (JM 202 src_5_130 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_36_15_5)))))
private theorem b4_6 : T 36 36 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 27 src_6_37 (JM 41 src_6_55 (JM 74 src_6_159 (JM 139 src_6_196 (JM 256 src_6_220 (L0 lb0 lb0_ok 231000 28000 Leaves.lf_36_15_6)))))))))
private theorem b5_1 : T 37 37 15 1 0 := JAF 98 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_37_15_1)
private theorem b5_2 : T 37 37 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 112 src_2_50 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_37_15_2)))))))
private theorem b5_3 : T 37 37 15 3 0 := JO 36 (JS 37 src_3_23 (JM 45 src_3_24 (JM 132 src_3_38 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_37_15_3))))
private theorem b5_4 : T 37 37 15 4 0 := JO 29 (JM 31 src_4_34 (JM 45 src_4_44 (JM 152 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_4))))
private theorem b5_5 : T 37 37 15 5 0 := JO 19 (JM 23 src_5_27 (JM 29 src_5_35 (JM 62 src_5_47 (JM 174 src_5_128 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_5)))))
private theorem b5_6 : T 37 37 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 139 src_6_196 (JM 210 src_6_220 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_6))))))))))
private theorem b6_1 : T 38 38 15 1 0 := JAF 92 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_38_15_1)
private theorem b6_2 : T 38 38 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 104 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_38_15_2)))))))
private theorem b6_3 : T 38 38 15 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 45 src_3_30 (JM 120 src_3_38 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_38_15_3)))))
private theorem b6_4 : T 38 38 15 4 0 := JO 29 (JM 30 src_4_34 (JM 32 src_4_38 (JM 45 src_4_50 (JM 138 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_4)))))
private theorem b6_5 : T 38 38 15 5 0 := JO 19 (JM 23 src_5_27 (JM 29 src_5_35 (JM 62 src_5_47 (JM 154 src_5_128 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_5)))))
private theorem b6_6 : T 38 38 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 139 src_6_196 (JM 178 src_6_220 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_6))))))))))
private theorem b7_1 : T 39 39 15 1 0 := JAF 88 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_39_15_1)
private theorem b7_2 : T 39 39 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 98 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_39_15_2)))))))
private theorem b7_3 : T 39 39 15 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 45 src_3_30 (JM 110 src_3_38 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_39_15_3)))))
private theorem b7_4 : T 39 39 15 4 0 := JO 30 (JM 32 src_4_38 (JM 45 src_4_50 (JM 126 src_4_84 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_39_15_4))))
private theorem b7_5 : T 39 39 15 5 0 := JO 19 (JM 23 src_5_27 (JM 27 src_5_35 (JM 49 src_5_41 (JM 138 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_39_15_5)))))
private theorem b7_6 : T 39 39 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 108 src_6_196 (JM 154 src_6_211 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_39_15_6))))))))))
private theorem b8_1 : T 40 40 15 1 0 := JAF 84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_1)
private theorem b8_2 : T 40 40 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 92 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_2)))))))
private theorem b8_3 : T 40 40 15 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 45 src_3_30 (JM 102 src_3_38 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_3)))))
private theorem b8_4 : T 40 40 15 4 0 := JO 30 (JM 31 src_4_38 (JM 32 src_4_44 (JM 41 src_4_50 (JM 114 src_4_78 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_40_15_4)))))
private theorem b8_5 : T 40 40 15 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 45 src_5_41 (JM 124 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_40_15_5)))))
private theorem b8_6 : T 40 40 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 136 src_6_196 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_40_15_6)))))))))
private theorem b9_1 : T 41 41 16 1 0 := JAF 84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_1)
private theorem b9_2 : T 41 41 16 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 92 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_2)))))))
private theorem b9_3 : T 41 41 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 49 src_3_30 (JM 102 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_3)))))
private theorem b9_4 : T 41 41 16 4 0 := JO 30 (JS 31 src_4_38 (JM 33 src_4_44 (JM 45 src_4_53 (JM 114 src_4_84 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_41_16_4)))))
private theorem b9_5 : T 41 41 16 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 49 src_5_41 (JM 124 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_41_16_5)))))
private theorem b9_6 : T 41 41 16 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JS 19 src_6_27 (JM 23 src_6_37 (JM 30 src_6_46 (JM 45 src_6_74 (JM 74 src_6_174 (JM 134 src_6_196 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_41_16_6)))))))))
private theorem b10_1 : T 42 42 16 1 0 := JAF 80 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_42_16_1)
private theorem b10_2 : T 42 42 16 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 86 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_42_16_2)))))))
private theorem b10_3 : T 42 42 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JM 49 src_3_31 (JM 94 src_3_40 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_42_16_3))))))
private theorem b10_4 : T 42 42 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JM 34 src_4_51 (JM 45 src_4_60 (JM 104 src_4_84 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_42_16_4))))))
private theorem b10_5 : T 42 42 16 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 29 src_5_41 (JM 49 src_5_47 (JM 114 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_42_16_5))))))
private theorem b11_1 : T 43 43 16 1 0 := JAF 78 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_1)
private theorem b11_2 : T 43 43 16 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 82 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_2)))))))
private theorem b11_3 : T 43 43 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JM 49 src_3_31 (JM 90 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_3))))))
private theorem b11_4 : T 43 43 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JM 45 src_4_60 (JM 98 src_4_84 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_43_16_4)))))))
private theorem b11_5 : T 43 43 16 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 29 src_5_41 (JM 45 src_5_47 (JM 106 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_43_16_5))))))
private theorem b12_1 : T 44 45 16 1 0 := JAF 76 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_1)
private theorem b12_2 : T 44 45 16 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 78 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_2)))))))
private theorem b12_3 : T 44 45 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JM 49 src_3_38 (JM 84 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_3)))))))
private theorem b12_4 : T 44 45 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JM 45 src_4_69 (JM 92 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_4))))))))
private theorem b12_5 : T 44 45 16 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JM 30 src_5_41 (JM 45 src_5_51 (JM 98 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_44_16_5))))))
private theorem b13_1 : T 46 47 17 1 0 := JAF 72 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_1)
private theorem b13_2 : T 46 47 17 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 76 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_2)))))))
private theorem b13_3 : T 46 47 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 80 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_3)))))))
private theorem b13_4 : T 46 47 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JM 45 src_4_71 (JM 86 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_4))))))))
private theorem b13_5 : T 46 47 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JM 34 src_5_47 (JM 49 src_5_77 (JM 92 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_46_17_5)))))))
private theorem b14_1 : T 48 49 17 1 0 := JAF 68 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_48_17_1)
private theorem b14_2 : T 48 49 17 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 70 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_2)))))))
private theorem b14_3 : T 48 49 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 74 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_3))))))))
private theorem b14_4 : T 48 49 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JS 39 src_4_69 (JM 45 src_4_76 (JM 78 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_4)))))))))
private theorem b14_5 : T 48 49 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 30 src_5_41 (JS 32 src_5_51 (JM 33 src_5_65 (JM 37 src_5_70 (JM 49 src_5_97 (JM 80 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_48_17_5)))))))))
private theorem b15_1 : T 50 51 17 1 0 := JAF 64 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_50_17_1)
private theorem b15_2 : T 50 51 17 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (join (PL ⟨50,51,17,2,63,some 66,257329,[src_2_47,src_2_50],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_2)))))))
private theorem b15_3 : T 50 51 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 68 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_3))))))))
private theorem b15_4 : T 50 51 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JS 39 src_4_69 (JM 45 src_4_76 (JM 70 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_4)))))))))
private theorem b15_5 : T 50 51 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JM 35 src_5_80 (JM 36 src_5_85 (JM 39 src_5_92 (JM 49 src_5_103 (JM 72 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_50_17_5)))))))))))))
private theorem b16_1 : T 52 53 18 1 0 := JAF 62 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_52_18_1)
private theorem b16_2 : T 52 53 18 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (join (PL ⟨52,53,18,2,63,some 66,257329,[src_2_47,src_2_50],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_2)))))))
private theorem b16_3 : T 52 53 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 66 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_3))))))))
private theorem b16_4 : T 52 53 18 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JM 49 src_4_84 (JM 68 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_4))))))))))
private theorem b16_5 : T 52 53 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JM 37 src_5_92 (JM 39 src_5_97 (JM 41 src_5_103 (JM 49 src_5_107 (JM 68 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_52_18_5)))))))))))))))
private theorem b17_1 : T 54 55 18 1 0 := JAF 60 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_54_18_1)
private theorem b17_2 : T 54 55 18 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_2))))))
private theorem b17_3 : T 54 55 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_3)))))))
private theorem b17_4 : T 54 55 18 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JM 49 src_4_84 (JM 64 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_4))))))))))
private theorem b17_5 : T 54 55 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JS 37 src_5_92 (JM 39 src_5_97 (JM 45 src_5_103 (JM 62 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_54_18_5))))))))))))))
private theorem b18_1 : T 56 57 18 1 0 := JAF 58 (L0 lb0 lb0_ok 251000 8000 Leaves.lf_56_18_1)
private theorem b18_2 : T 56 57 18 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 60 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_2))))))
private theorem b18_3 : T 56 57 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JS 60 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_3)))))))
private theorem b18_4 : T 56 57 18 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 35 src_4_54 (JS 37 src_4_63 (JS 41 src_4_71 (JS 45 src_4_78 (JS 49 src_4_84 (JM 60 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_4))))))))))
private theorem b18_5 : T 56 57 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JS 37 src_5_92 (JS 39 src_5_97 (JM 41 src_5_103 (JM 45 src_5_107 (JM 54 src_5_114 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_56_18_5)))))))))))))))
private theorem b19_1 : T 58 59 19 1 0 := JAF 56 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_58_19_1)
private theorem b19_2 : T 58 59 19 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 42 src_2_27 (JS 45 src_2_34 (JS 49 src_2_36 (JS 58 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_2)))))))
private theorem b19_3 : T 58 59 19 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JS 58 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_3)))))))
private theorem b19_4 : T 58 59 19 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 35 src_4_60 (JS 37 src_4_63 (JS 41 src_4_71 (JS 45 src_4_78 (JS 49 src_4_84 (JM 58 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_4)))))))))))
private theorem b20_1 : T 60 595 19 1 0 := JAF 54 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_60_19_1)
private theorem b20_2 : T 60 595 19 2 0 := JO 42 (join (PL ⟨60,595,19,2,43,some 45,257329,[src_2_29,src_2_34],.surface⟩) (join (PL ⟨60,595,19,2,46,some 49,257329,[src_2_29,src_2_36],.surface⟩) (join (PL ⟨60,595,19,2,50,some 50,257329,[src_2_29,src_2_41],.surface⟩) (join (PL ⟨60,595,19,2,51,some 56,257329,[src_2_42,src_2_39],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_2)))))
private theorem b20_3 : T 60 595 19 3 0 := JO 38 (join (PL ⟨60,595,19,3,39,some 39,385994,[src_3_25,src_3_24],.surface⟩) (join (PL ⟨60,595,19,3,40,some 42,385994,[src_3_25,src_3_30],.surface⟩) (join (PL ⟨60,595,19,3,43,some 45,385994,[src_3_33,src_3_31],.surface⟩) (join (PL ⟨60,595,19,3,46,some 50,385994,[src_3_33,src_3_38],.surface⟩) (join (PL ⟨60,595,19,3,51,some 56,385994,[src_3_44,src_3_40],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_3))))))
private theorem b20_4 : T 60 595 19 4 0 := JO 33 (join (PL ⟨60,595,19,4,34,some 34,514659,[src_4_46,src_4_54],.surface⟩) (join (PL ⟨60,595,19,4,35,some 36,514659,[src_4_55,src_4_60],.surface⟩) (join (PL ⟨60,595,19,4,37,some 39,514659,[src_4_64,src_4_69],.surface⟩) (join (PL ⟨60,595,19,4,40,some 42,514659,[src_4_72,src_4_76],.surface⟩) (join (PL ⟨60,595,19,4,43,some 45,514659,[src_4_80,src_4_78],.surface⟩) (join (PL ⟨60,595,19,4,46,some 49,514659,[src_4_80,src_4_84],.surface⟩) (join (PL ⟨60,595,19,4,50,some 50,514659,[src_4_80,src_4_86],.surface⟩) (join (PL ⟨60,595,19,4,51,some 54,514659,[src_4_89,src_4_86],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_4)))))))))
theorem catalogue : Catalogue book_5 mWidY_5 mDeg_5 := by
  intro b a hpos hmax
  fin_cases b
  · change a ≤ 7 at hmax; interval_cases a
    · exact b0_1
    · exact b0_2
    · exact b0_3
    · exact b0_4
    · exact b0_5
    · exact b0_6
    · exact b0_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b1_1
    · exact b1_2
    · exact b1_3
    · exact b1_4
    · exact b1_5
    · exact b1_6
    · exact b1_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b2_1
    · exact b2_2
    · exact b2_3
    · exact b2_4
    · exact b2_5
    · exact b2_6
    · exact b2_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b3_1
    · exact b3_2
    · exact b3_3
    · exact b3_4
    · exact b3_5
    · exact b3_6
    · exact b3_7
  · change a ≤ 6 at hmax; interval_cases a
    · exact b4_1
    · exact b4_2
    · exact b4_3
    · exact b4_4
    · exact b4_5
    · exact b4_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b5_1
    · exact b5_2
    · exact b5_3
    · exact b5_4
    · exact b5_5
    · exact b5_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b6_1
    · exact b6_2
    · exact b6_3
    · exact b6_4
    · exact b6_5
    · exact b6_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b7_1
    · exact b7_2
    · exact b7_3
    · exact b7_4
    · exact b7_5
    · exact b7_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b8_1
    · exact b8_2
    · exact b8_3
    · exact b8_4
    · exact b8_5
    · exact b8_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b9_1
    · exact b9_2
    · exact b9_3
    · exact b9_4
    · exact b9_5
    · exact b9_6
  · change a ≤ 5 at hmax; interval_cases a
    · exact b10_1
    · exact b10_2
    · exact b10_3
    · exact b10_4
    · exact b10_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b11_1
    · exact b11_2
    · exact b11_3
    · exact b11_4
    · exact b11_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b12_1
    · exact b12_2
    · exact b12_3
    · exact b12_4
    · exact b12_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b13_1
    · exact b13_2
    · exact b13_3
    · exact b13_4
    · exact b13_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b14_1
    · exact b14_2
    · exact b14_3
    · exact b14_4
    · exact b14_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b15_1
    · exact b15_2
    · exact b15_3
    · exact b15_4
    · exact b15_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b16_1
    · exact b16_2
    · exact b16_3
    · exact b16_4
    · exact b16_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b17_1
    · exact b17_2
    · exact b17_3
    · exact b17_4
    · exact b17_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b18_1
    · exact b18_2
    · exact b18_3
    · exact b18_4
    · exact b18_5
  · change a ≤ 4 at hmax; interval_cases a
    · exact b19_1
    · exact b19_2
    · exact b19_3
    · exact b19_4
  · change a ≤ 4 at hmax; interval_cases a
    · exact b20_1
    · exact b20_2
    · exact b20_3
    · exact b20_4
end Book_5

private theorem small_5 : pricesS2 target book_5 mWidY_5 31 = true := by decide +kernel

theorem count_5 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_5.fee book_5.ordinateCredit book_5.seedCredit mDeg_5 book_5.seedMass mWidY_5)
    (loH : 2388 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2406)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274794853391355137 :=
  count_catalogue Book_5.catalogue small_5 (by decide) F Crt P loH hiH noPole res

def book_6 : Book := ⟨137819212460520159, 10440, 32170465193000, 1329915364265⟩
abbrev mWidY_6 : ℕ := 8168
abbrev mDeg_6 : ℕ := 546

namespace Book_6
private abbrev T := Tail env 2388 2406 target book_6 mWidY_6 mDeg_6
private theorem PL (b : Row env 2388 2406)
    (ok : b.check target book_6 mWidY_6 mDeg_6 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2388 2406 target book_6 mWidY_6 mDeg_6 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2406 2388 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2388) ≤ bk.shape.m * 179623 := by decide) (h7 : bk.shape.J < 131071 - 2406 := by decide)
    (h8 : bk.shape.m * 179623 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179623 := by decide) :
    Done env 2388 2406 target book_6 mWidY_6 mDeg_6 r :=
  power_rect_bank (env := env) (first := 2388) (last := 2406) (target := target) (m := book_6) (mWidY := mWidY_6) (g := mDeg_6) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_6 mWidY_6 mDeg_6 e0 c a s1 = true := by decide +kernel) :
    Done env 2388 2406 target book_6 mWidY_6 mDeg_6 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_6) (mWidY := mWidY_6) (g := mDeg_6) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem JM {e0 e1 c a s0 : ℕ} (s1 : ℕ) (sr : Source env 2388 2406) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.marked⟩ : Row env 2388 2406).check target book_6 mWidY_6 mDeg_6 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.marked⟩ ok wt trivial) tl
private theorem JS {e0 e1 c a s0 : ℕ} (s1 : ℕ) (sr : Source env 2388 2406) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.surface⟩ : Row env 2388 2406).check target book_6 mWidY_6 mDeg_6 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.surface⟩ ok wt trivial) tl
private theorem JA {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.ambient⟩ : Row env 2388 2406).check target book_6 mWidY_6 mDeg_6 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.ambient⟩ ok wt trivial) tl
private theorem JAF {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.affine⟩ : Row env 2388 2406).check target book_6 mWidY_6 mDeg_6 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.affine⟩ ok wt trivial) tl
private theorem JO {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_6 mWidY_6 mDeg_6 e0 c a s1 = true := by decide +kernel) : T e0 e1 c a s0 :=
  join (O2 e0 e1 c a s0 s1 h1 h2 h3 h4 h5) tl
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128665 - 1) loS shS)) 2406 2388 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2388) ≤ bk.shape.m * 179623 := by decide) (h7 : bk.shape.J < 131071 - 2406 := by decide)
    (h8 : bk.shape.m * 179623 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179623 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128665 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b0_1 : T 32 32 14 1 0 := JAF 140 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_32_14_1)
private theorem b0_2 : T 32 32 14 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 178 src_2_50 (L0 lb4 lb4_ok 244000 15000 Leaves.lf_32_14_2))))))
private theorem b0_3 : T 32 32 14 3 0 := JO 34 (JM 35 src_3_18 (JM 49 src_3_19 (JM 220 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_32_14_3))))
private theorem b0_4 : T 32 32 14 4 0 := JO 27 (JM 30 src_4_29 (JM 62 src_4_38 (JM 290 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_32_14_4))))
private theorem b0_5 : T 32 32 14 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 45 src_5_32 (JM 139 src_5_114 (JM 402 src_5_148 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_32_14_5))))))
private theorem b0_6 : T 32 32 14 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 582 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_32_14_6))))))))))
private theorem b0_7 : T 32 32 14 7 0 := JA 0 (JM 11 src_7_9 (JM 27 src_7_24 (JM 49 src_7_80 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 982 src_7_288 (L0 lb1 lb1_ok 184000 75000 Leaves.lf_32_14_7))))))))))
private theorem b1_1 : T 33 33 15 1 0 := JAF 140 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_33_15_1)
private theorem b1_2 : T 33 33 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 178 src_2_50 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_33_15_2))))))
private theorem b1_3 : T 33 33 15 3 0 := JO 35 (JM 36 src_3_19 (JM 49 src_3_23 (JM 218 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_33_15_3))))
private theorem b1_4 : T 33 33 15 4 0 := JO 27 (JM 31 src_4_29 (JM 62 src_4_44 (JM 284 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_33_15_4))))
private theorem b1_5 : T 33 33 15 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 45 src_5_32 (JM 139 src_5_114 (JM 394 src_5_148 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_33_15_5))))))
private theorem b1_6 : T 33 33 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 564 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_33_15_6))))))))))
private theorem b1_7 : T 33 33 15 7 0 := JA 0 (JS 11 src_7_9 (JM 15 src_7_24 (JM 27 src_7_37 (JM 49 src_7_80 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 938 src_7_288 (L0 lb1 lb1_ok 184000 75000 Leaves.lf_33_15_7)))))))))))
private theorem b2_1 : T 34 34 15 1 0 := JAF 126 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_34_15_1)
private theorem b2_2 : T 34 34 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 154 src_2_50 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_34_15_2))))))
private theorem b2_3 : T 34 34 15 3 0 := JO 35 (JM 36 src_3_19 (JM 49 src_3_23 (JM 188 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_34_15_3))))
private theorem b2_4 : T 34 34 15 4 0 := JO 27 (JM 29 src_4_29 (JM 31 src_4_34 (JM 62 src_4_44 (JM 230 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_34_15_4)))))
private theorem b2_5 : T 34 34 15 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 37 src_5_35 (JM 108 src_5_95 (JM 306 src_5_141 (L0 lb0 lb0_ok 231000 28000 Leaves.lf_34_15_5))))))
private theorem b2_6 : T 34 34 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 404 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_34_15_6))))))))))
private theorem b2_7 : T 34 34 15 7 0 := JA 0 (JS 11 src_7_9 (JM 15 src_7_24 (JM 23 src_7_37 (JM 33 src_7_66 (JM 49 src_7_137 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 596 src_7_286 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_34_15_7))))))))))))
private theorem b3_1 : T 35 35 15 1 0 := JAF 114 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_35_15_1)
private theorem b3_2 : T 35 35 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 136 src_2_50 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_35_15_2))))))
private theorem b3_3 : T 35 35 15 3 0 := JO 35 (JM 36 src_3_19 (JM 37 src_3_23 (JM 49 src_3_24 (JM 168 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_3)))))
private theorem b3_4 : T 35 35 15 4 0 := JO 27 (JM 29 src_4_29 (JM 30 src_4_34 (JM 49 src_4_38 (JM 194 src_4_86 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_4)))))
private theorem b3_5 : T 35 35 15 5 0 := JO 19 (JM 23 src_5_27 (JM 30 src_5_35 (JM 74 src_5_51 (JM 244 src_5_130 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_5)))))
private theorem b3_6 : T 35 35 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 316 src_6_234 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_35_15_6)))))))))
private theorem b3_7 : T 35 35 15 7 0 := JA 0 (JS 11 src_7_9 (JM 15 src_7_24 (JM 19 src_7_37 (JM 23 src_7_52 (JM 30 src_7_66 (JM 39 src_7_106 (JM 49 src_7_185 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 414 src_7_286 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_35_15_7))))))))))))))
private theorem b4_1 : T 36 36 15 1 0 := JAF 106 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_36_15_1)
private theorem b4_2 : T 36 36 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 124 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_36_15_2)))))))
private theorem b4_3 : T 36 36 15 3 0 := JO 36 (JM 37 src_3_23 (JM 49 src_3_24 (JM 148 src_3_40 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_36_15_3))))
private theorem b4_4 : T 36 36 15 4 0 := JO 29 (JM 30 src_4_34 (JM 45 src_4_38 (JM 170 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_36_15_4))))
private theorem b4_5 : T 36 36 15 5 0 := JO 19 (JM 23 src_5_27 (JM 32 src_5_35 (JM 74 src_5_65 (JM 202 src_5_130 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_36_15_5)))))
private theorem b4_6 : T 36 36 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 27 src_6_37 (JM 41 src_6_55 (JM 74 src_6_159 (JM 139 src_6_196 (JM 256 src_6_220 (L0 lb0 lb0_ok 231000 28000 Leaves.lf_36_15_6)))))))))
private theorem b5_1 : T 37 37 15 1 0 := JAF 98 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_37_15_1)
private theorem b5_2 : T 37 37 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 112 src_2_50 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_37_15_2)))))))
private theorem b5_3 : T 37 37 15 3 0 := JO 36 (JS 37 src_3_23 (JM 45 src_3_24 (JM 132 src_3_38 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_37_15_3))))
private theorem b5_4 : T 37 37 15 4 0 := JO 29 (JM 31 src_4_34 (JM 45 src_4_44 (JM 152 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_4))))
private theorem b5_5 : T 37 37 15 5 0 := JO 19 (JM 23 src_5_27 (JM 29 src_5_35 (JM 62 src_5_47 (JM 174 src_5_128 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_5)))))
private theorem b5_6 : T 37 37 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 139 src_6_196 (JM 210 src_6_220 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_6))))))))))
private theorem b6_1 : T 38 38 15 1 0 := JAF 92 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_38_15_1)
private theorem b6_2 : T 38 38 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 104 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_38_15_2)))))))
private theorem b6_3 : T 38 38 15 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 45 src_3_30 (JM 120 src_3_38 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_38_15_3)))))
private theorem b6_4 : T 38 38 15 4 0 := JO 29 (JM 30 src_4_34 (JM 32 src_4_38 (JM 45 src_4_50 (JM 138 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_4)))))
private theorem b6_5 : T 38 38 15 5 0 := JO 19 (JM 23 src_5_27 (JM 29 src_5_35 (JM 62 src_5_47 (JM 154 src_5_128 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_5)))))
private theorem b6_6 : T 38 38 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 139 src_6_196 (JM 178 src_6_220 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_6))))))))))
private theorem b7_1 : T 39 39 15 1 0 := JAF 88 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_39_15_1)
private theorem b7_2 : T 39 39 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 98 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_39_15_2)))))))
private theorem b7_3 : T 39 39 15 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 45 src_3_30 (JM 110 src_3_38 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_39_15_3)))))
private theorem b7_4 : T 39 39 15 4 0 := JO 30 (JM 32 src_4_38 (JM 45 src_4_50 (JM 126 src_4_84 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_39_15_4))))
private theorem b7_5 : T 39 39 15 5 0 := JO 19 (JM 23 src_5_27 (JM 27 src_5_35 (JM 49 src_5_41 (JM 138 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_39_15_5)))))
private theorem b7_6 : T 39 39 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 108 src_6_196 (JM 154 src_6_211 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_39_15_6))))))))))
private theorem b8_1 : T 40 40 15 1 0 := JAF 84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_1)
private theorem b8_2 : T 40 40 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 92 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_2)))))))
private theorem b8_3 : T 40 40 15 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 45 src_3_30 (JM 102 src_3_38 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_3)))))
private theorem b8_4 : T 40 40 15 4 0 := JO 30 (JM 31 src_4_38 (JM 32 src_4_44 (JM 41 src_4_50 (JM 114 src_4_78 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_40_15_4)))))
private theorem b8_5 : T 40 40 15 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 45 src_5_41 (JM 124 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_40_15_5)))))
private theorem b8_6 : T 40 40 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 136 src_6_196 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_40_15_6)))))))))
private theorem b9_1 : T 41 41 16 1 0 := JAF 84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_1)
private theorem b9_2 : T 41 41 16 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 92 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_2)))))))
private theorem b9_3 : T 41 41 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 49 src_3_30 (JM 102 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_3)))))
private theorem b9_4 : T 41 41 16 4 0 := JO 30 (JS 31 src_4_38 (JM 33 src_4_44 (JM 45 src_4_53 (JM 114 src_4_84 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_41_16_4)))))
private theorem b9_5 : T 41 41 16 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 49 src_5_41 (JM 124 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_41_16_5)))))
private theorem b9_6 : T 41 41 16 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JS 19 src_6_27 (JM 23 src_6_37 (JM 30 src_6_46 (JM 45 src_6_74 (JM 74 src_6_174 (JM 134 src_6_196 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_41_16_6)))))))))
private theorem b10_1 : T 42 42 16 1 0 := JAF 80 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_42_16_1)
private theorem b10_2 : T 42 42 16 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 86 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_42_16_2)))))))
private theorem b10_3 : T 42 42 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JM 49 src_3_31 (JM 94 src_3_40 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_42_16_3))))))
private theorem b10_4 : T 42 42 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JM 34 src_4_51 (JM 45 src_4_60 (JM 104 src_4_84 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_42_16_4))))))
private theorem b10_5 : T 42 42 16 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 29 src_5_41 (JM 49 src_5_47 (JM 114 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_42_16_5))))))
private theorem b11_1 : T 43 43 16 1 0 := JAF 78 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_1)
private theorem b11_2 : T 43 43 16 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 82 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_2)))))))
private theorem b11_3 : T 43 43 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JM 49 src_3_31 (JM 90 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_3))))))
private theorem b11_4 : T 43 43 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JM 45 src_4_60 (JM 98 src_4_84 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_43_16_4)))))))
private theorem b11_5 : T 43 43 16 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 29 src_5_41 (JM 45 src_5_47 (JM 106 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_43_16_5))))))
private theorem b12_1 : T 44 45 16 1 0 := JAF 76 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_1)
private theorem b12_2 : T 44 45 16 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 78 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_2)))))))
private theorem b12_3 : T 44 45 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JM 49 src_3_38 (JM 84 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_3)))))))
private theorem b12_4 : T 44 45 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JM 45 src_4_69 (JM 92 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_4))))))))
private theorem b12_5 : T 44 45 16 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JM 30 src_5_41 (JM 45 src_5_51 (JM 98 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_44_16_5))))))
private theorem b13_1 : T 46 47 17 1 0 := JAF 72 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_1)
private theorem b13_2 : T 46 47 17 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 76 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_2)))))))
private theorem b13_3 : T 46 47 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 80 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_3)))))))
private theorem b13_4 : T 46 47 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JM 45 src_4_71 (JM 86 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_4))))))))
private theorem b13_5 : T 46 47 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JM 34 src_5_47 (JM 49 src_5_77 (JM 92 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_46_17_5)))))))
private theorem b14_1 : T 48 49 17 1 0 := JAF 68 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_48_17_1)
private theorem b14_2 : T 48 49 17 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 70 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_2)))))))
private theorem b14_3 : T 48 49 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 74 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_3))))))))
private theorem b14_4 : T 48 49 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JS 39 src_4_69 (JM 45 src_4_76 (JM 78 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_4)))))))))
private theorem b14_5 : T 48 49 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 30 src_5_41 (JS 32 src_5_51 (JM 33 src_5_65 (JM 37 src_5_70 (JM 49 src_5_97 (JM 80 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_48_17_5)))))))))
private theorem b15_1 : T 50 51 17 1 0 := JAF 64 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_50_17_1)
private theorem b15_2 : T 50 51 17 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (join (PL ⟨50,51,17,2,63,some 66,257329,[src_2_47,src_2_50],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_2)))))))
private theorem b15_3 : T 50 51 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 68 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_3))))))))
private theorem b15_4 : T 50 51 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JS 39 src_4_69 (JM 45 src_4_76 (JM 70 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_4)))))))))
private theorem b15_5 : T 50 51 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JM 35 src_5_80 (JM 36 src_5_85 (JM 39 src_5_92 (JM 49 src_5_103 (JM 72 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_50_17_5)))))))))))))
private theorem b16_1 : T 52 53 18 1 0 := JAF 62 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_52_18_1)
private theorem b16_2 : T 52 53 18 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (join (PL ⟨52,53,18,2,63,some 66,257329,[src_2_47,src_2_50],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_2)))))))
private theorem b16_3 : T 52 53 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 66 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_3))))))))
private theorem b16_4 : T 52 53 18 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JM 49 src_4_84 (JM 68 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_4))))))))))
private theorem b16_5 : T 52 53 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JM 37 src_5_92 (JM 39 src_5_97 (JM 41 src_5_103 (JM 49 src_5_107 (JM 68 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_52_18_5)))))))))))))))
private theorem b17_1 : T 54 55 18 1 0 := JAF 60 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_54_18_1)
private theorem b17_2 : T 54 55 18 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_2))))))
private theorem b17_3 : T 54 55 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_3)))))))
private theorem b17_4 : T 54 55 18 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JM 49 src_4_84 (JM 64 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_4))))))))))
private theorem b17_5 : T 54 55 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JS 37 src_5_92 (JM 39 src_5_97 (JM 45 src_5_103 (JM 62 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_54_18_5))))))))))))))
private theorem b18_1 : T 56 57 18 1 0 := JAF 58 (L0 lb0 lb0_ok 251000 8000 Leaves.lf_56_18_1)
private theorem b18_2 : T 56 57 18 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 60 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_2))))))
private theorem b18_3 : T 56 57 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JS 60 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_3)))))))
private theorem b18_4 : T 56 57 18 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 35 src_4_54 (JS 37 src_4_63 (JS 41 src_4_71 (JS 45 src_4_78 (JS 49 src_4_84 (JM 60 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_4))))))))))
private theorem b18_5 : T 56 57 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JS 37 src_5_92 (JS 39 src_5_97 (JM 41 src_5_103 (JM 45 src_5_107 (JM 54 src_5_114 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_56_18_5)))))))))))))))
private theorem b19_1 : T 58 59 19 1 0 := JAF 56 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_58_19_1)
private theorem b19_2 : T 58 59 19 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 42 src_2_27 (JS 45 src_2_34 (JS 49 src_2_36 (JS 58 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_2)))))))
private theorem b19_3 : T 58 59 19 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JS 58 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_3)))))))
private theorem b19_4 : T 58 59 19 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 35 src_4_60 (JS 37 src_4_63 (JS 41 src_4_71 (JS 45 src_4_78 (JS 49 src_4_84 (JM 58 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_4)))))))))))
private theorem b20_1 : T 60 546 19 1 0 := JAF 54 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_60_19_1)
private theorem b20_2 : T 60 546 19 2 0 := JO 42 (join (PL ⟨60,546,19,2,43,some 45,257329,[src_2_29,src_2_34],.surface⟩) (join (PL ⟨60,546,19,2,46,some 49,257329,[src_2_29,src_2_36],.surface⟩) (join (PL ⟨60,546,19,2,50,some 50,257329,[src_2_29,src_2_41],.surface⟩) (join (PL ⟨60,546,19,2,51,some 56,257329,[src_2_42,src_2_39],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_2)))))
private theorem b20_3 : T 60 546 19 3 0 := JO 38 (join (PL ⟨60,546,19,3,39,some 39,385994,[src_3_25,src_3_24],.surface⟩) (join (PL ⟨60,546,19,3,40,some 42,385994,[src_3_25,src_3_30],.surface⟩) (join (PL ⟨60,546,19,3,43,some 45,385994,[src_3_33,src_3_31],.surface⟩) (join (PL ⟨60,546,19,3,46,some 50,385994,[src_3_33,src_3_38],.surface⟩) (join (PL ⟨60,546,19,3,51,some 56,385994,[src_3_44,src_3_40],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_3))))))
private theorem b20_4 : T 60 546 19 4 0 := JO 33 (join (PL ⟨60,546,19,4,34,some 34,514659,[src_4_46,src_4_54],.surface⟩) (join (PL ⟨60,546,19,4,35,some 36,514659,[src_4_55,src_4_60],.surface⟩) (join (PL ⟨60,546,19,4,37,some 39,514659,[src_4_64,src_4_69],.surface⟩) (join (PL ⟨60,546,19,4,40,some 42,514659,[src_4_72,src_4_76],.surface⟩) (join (PL ⟨60,546,19,4,43,some 45,514659,[src_4_80,src_4_78],.surface⟩) (join (PL ⟨60,546,19,4,46,some 49,514659,[src_4_80,src_4_84],.surface⟩) (join (PL ⟨60,546,19,4,50,some 50,514659,[src_4_80,src_4_86],.surface⟩) (join (PL ⟨60,546,19,4,51,some 54,514659,[src_4_89,src_4_86],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_4)))))))))
theorem catalogue : Catalogue book_6 mWidY_6 mDeg_6 := by
  intro b a hpos hmax
  fin_cases b
  · change a ≤ 7 at hmax; interval_cases a
    · exact b0_1
    · exact b0_2
    · exact b0_3
    · exact b0_4
    · exact b0_5
    · exact b0_6
    · exact b0_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b1_1
    · exact b1_2
    · exact b1_3
    · exact b1_4
    · exact b1_5
    · exact b1_6
    · exact b1_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b2_1
    · exact b2_2
    · exact b2_3
    · exact b2_4
    · exact b2_5
    · exact b2_6
    · exact b2_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b3_1
    · exact b3_2
    · exact b3_3
    · exact b3_4
    · exact b3_5
    · exact b3_6
    · exact b3_7
  · change a ≤ 6 at hmax; interval_cases a
    · exact b4_1
    · exact b4_2
    · exact b4_3
    · exact b4_4
    · exact b4_5
    · exact b4_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b5_1
    · exact b5_2
    · exact b5_3
    · exact b5_4
    · exact b5_5
    · exact b5_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b6_1
    · exact b6_2
    · exact b6_3
    · exact b6_4
    · exact b6_5
    · exact b6_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b7_1
    · exact b7_2
    · exact b7_3
    · exact b7_4
    · exact b7_5
    · exact b7_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b8_1
    · exact b8_2
    · exact b8_3
    · exact b8_4
    · exact b8_5
    · exact b8_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b9_1
    · exact b9_2
    · exact b9_3
    · exact b9_4
    · exact b9_5
    · exact b9_6
  · change a ≤ 5 at hmax; interval_cases a
    · exact b10_1
    · exact b10_2
    · exact b10_3
    · exact b10_4
    · exact b10_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b11_1
    · exact b11_2
    · exact b11_3
    · exact b11_4
    · exact b11_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b12_1
    · exact b12_2
    · exact b12_3
    · exact b12_4
    · exact b12_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b13_1
    · exact b13_2
    · exact b13_3
    · exact b13_4
    · exact b13_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b14_1
    · exact b14_2
    · exact b14_3
    · exact b14_4
    · exact b14_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b15_1
    · exact b15_2
    · exact b15_3
    · exact b15_4
    · exact b15_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b16_1
    · exact b16_2
    · exact b16_3
    · exact b16_4
    · exact b16_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b17_1
    · exact b17_2
    · exact b17_3
    · exact b17_4
    · exact b17_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b18_1
    · exact b18_2
    · exact b18_3
    · exact b18_4
    · exact b18_5
  · change a ≤ 4 at hmax; interval_cases a
    · exact b19_1
    · exact b19_2
    · exact b19_3
    · exact b19_4
  · change a ≤ 4 at hmax; interval_cases a
    · exact b20_1
    · exact b20_2
    · exact b20_3
    · exact b20_4
end Book_6

private theorem small_6 : pricesS2 target book_6 mWidY_6 31 = true := by decide +kernel

theorem count_6 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_6.fee book_6.ordinateCredit book_6.seedCredit mDeg_6 book_6.seedMass mWidY_6)
    (loH : 2388 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2406)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274794853391355137 :=
  count_catalogue Book_6.catalogue small_6 (by decide) F Crt P loH hiH noPole res

def book_7 : Book := ⟨144493864279088149, 10085, 32174906442000, 1330200858510⟩
abbrev mWidY_7 : ℕ := 7773
abbrev mDeg_7 : ℕ := 642

namespace Book_7
private abbrev T := Tail env 2388 2406 target book_7 mWidY_7 mDeg_7
private theorem PL (b : Row env 2388 2406)
    (ok : b.check target book_7 mWidY_7 mDeg_7 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2388 2406 target book_7 mWidY_7 mDeg_7 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2406 2388 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2388) ≤ bk.shape.m * 179623 := by decide) (h7 : bk.shape.J < 131071 - 2406 := by decide)
    (h8 : bk.shape.m * 179623 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179623 := by decide) :
    Done env 2388 2406 target book_7 mWidY_7 mDeg_7 r :=
  power_rect_bank (env := env) (first := 2388) (last := 2406) (target := target) (m := book_7) (mWidY := mWidY_7) (g := mDeg_7) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_7 mWidY_7 mDeg_7 e0 c a s1 = true := by decide +kernel) :
    Done env 2388 2406 target book_7 mWidY_7 mDeg_7 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_7) (mWidY := mWidY_7) (g := mDeg_7) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem JM {e0 e1 c a s0 : ℕ} (s1 : ℕ) (sr : Source env 2388 2406) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.marked⟩ : Row env 2388 2406).check target book_7 mWidY_7 mDeg_7 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.marked⟩ ok wt trivial) tl
private theorem JS {e0 e1 c a s0 : ℕ} (s1 : ℕ) (sr : Source env 2388 2406) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.surface⟩ : Row env 2388 2406).check target book_7 mWidY_7 mDeg_7 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.surface⟩ ok wt trivial) tl
private theorem JA {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.ambient⟩ : Row env 2388 2406).check target book_7 mWidY_7 mDeg_7 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.ambient⟩ ok wt trivial) tl
private theorem JAF {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.affine⟩ : Row env 2388 2406).check target book_7 mWidY_7 mDeg_7 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.affine⟩ ok wt trivial) tl
private theorem JO {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_7 mWidY_7 mDeg_7 e0 c a s1 = true := by decide +kernel) : T e0 e1 c a s0 :=
  join (O2 e0 e1 c a s0 s1 h1 h2 h3 h4 h5) tl
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128665 - 1) loS shS)) 2406 2388 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2388) ≤ bk.shape.m * 179623 := by decide) (h7 : bk.shape.J < 131071 - 2406 := by decide)
    (h8 : bk.shape.m * 179623 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179623 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128665 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b0_1 : T 32 32 14 1 0 := JAF 140 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_32_14_1)
private theorem b0_2 : T 32 32 14 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 178 src_2_50 (L0 lb4 lb4_ok 244000 15000 Leaves.lf_32_14_2))))))
private theorem b0_3 : T 32 32 14 3 0 := JO 34 (JM 35 src_3_18 (JM 49 src_3_19 (JM 220 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_32_14_3))))
private theorem b0_4 : T 32 32 14 4 0 := JO 27 (JM 30 src_4_29 (JM 62 src_4_38 (JM 290 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_32_14_4))))
private theorem b0_5 : T 32 32 14 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 45 src_5_32 (JM 139 src_5_114 (JM 402 src_5_148 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_32_14_5))))))
private theorem b0_6 : T 32 32 14 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 582 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_32_14_6))))))))))
private theorem b0_7 : T 32 32 14 7 0 := JA 0 (JM 11 src_7_9 (JM 27 src_7_24 (JM 49 src_7_80 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 982 src_7_288 (L0 lb1 lb1_ok 184000 75000 Leaves.lf_32_14_7))))))))))
private theorem b1_1 : T 33 33 15 1 0 := JAF 140 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_33_15_1)
private theorem b1_2 : T 33 33 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 178 src_2_50 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_33_15_2))))))
private theorem b1_3 : T 33 33 15 3 0 := JO 35 (JM 36 src_3_19 (JM 49 src_3_23 (JM 218 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_33_15_3))))
private theorem b1_4 : T 33 33 15 4 0 := JO 27 (JM 31 src_4_29 (JM 62 src_4_44 (JM 284 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_33_15_4))))
private theorem b1_5 : T 33 33 15 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 45 src_5_32 (JM 139 src_5_114 (JM 394 src_5_148 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_33_15_5))))))
private theorem b1_6 : T 33 33 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 564 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_33_15_6))))))))))
private theorem b1_7 : T 33 33 15 7 0 := JA 0 (JS 11 src_7_9 (JM 15 src_7_24 (JM 27 src_7_37 (JM 49 src_7_80 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 938 src_7_288 (L0 lb1 lb1_ok 184000 75000 Leaves.lf_33_15_7)))))))))))
private theorem b2_1 : T 34 34 15 1 0 := JAF 126 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_34_15_1)
private theorem b2_2 : T 34 34 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 154 src_2_50 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_34_15_2))))))
private theorem b2_3 : T 34 34 15 3 0 := JO 35 (JM 36 src_3_19 (JM 49 src_3_23 (JM 188 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_34_15_3))))
private theorem b2_4 : T 34 34 15 4 0 := JO 27 (JM 29 src_4_29 (JM 31 src_4_34 (JM 62 src_4_44 (JM 230 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_34_15_4)))))
private theorem b2_5 : T 34 34 15 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 37 src_5_35 (JM 108 src_5_95 (JM 306 src_5_141 (L0 lb0 lb0_ok 231000 28000 Leaves.lf_34_15_5))))))
private theorem b2_6 : T 34 34 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 404 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_34_15_6))))))))))
private theorem b2_7 : T 34 34 15 7 0 := JA 0 (JS 11 src_7_9 (JM 15 src_7_24 (JM 23 src_7_37 (JM 33 src_7_66 (JM 49 src_7_137 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 596 src_7_286 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_34_15_7))))))))))))
private theorem b3_1 : T 35 35 15 1 0 := JAF 114 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_35_15_1)
private theorem b3_2 : T 35 35 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 136 src_2_50 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_35_15_2))))))
private theorem b3_3 : T 35 35 15 3 0 := JO 35 (JM 36 src_3_19 (JM 37 src_3_23 (JM 49 src_3_24 (JM 168 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_3)))))
private theorem b3_4 : T 35 35 15 4 0 := JO 27 (JM 29 src_4_29 (JM 30 src_4_34 (JM 49 src_4_38 (JM 194 src_4_86 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_4)))))
private theorem b3_5 : T 35 35 15 5 0 := JO 19 (JM 23 src_5_27 (JM 30 src_5_35 (JM 74 src_5_51 (JM 244 src_5_130 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_5)))))
private theorem b3_6 : T 35 35 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 316 src_6_234 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_35_15_6)))))))))
private theorem b3_7 : T 35 35 15 7 0 := JA 0 (JS 11 src_7_9 (JM 15 src_7_24 (JM 19 src_7_37 (JM 23 src_7_52 (JM 30 src_7_66 (JM 39 src_7_106 (JM 49 src_7_185 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 414 src_7_286 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_35_15_7))))))))))))))
private theorem b4_1 : T 36 36 15 1 0 := JAF 106 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_36_15_1)
private theorem b4_2 : T 36 36 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 124 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_36_15_2)))))))
private theorem b4_3 : T 36 36 15 3 0 := JO 36 (JM 37 src_3_23 (JM 49 src_3_24 (JM 148 src_3_40 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_36_15_3))))
private theorem b4_4 : T 36 36 15 4 0 := JO 29 (JM 30 src_4_34 (JM 45 src_4_38 (JM 170 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_36_15_4))))
private theorem b4_5 : T 36 36 15 5 0 := JO 19 (JM 23 src_5_27 (JM 32 src_5_35 (JM 74 src_5_65 (JM 202 src_5_130 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_36_15_5)))))
private theorem b4_6 : T 36 36 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 27 src_6_37 (JM 41 src_6_55 (JM 74 src_6_159 (JM 139 src_6_196 (JM 256 src_6_220 (L0 lb0 lb0_ok 231000 28000 Leaves.lf_36_15_6)))))))))
private theorem b5_1 : T 37 37 15 1 0 := JAF 98 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_37_15_1)
private theorem b5_2 : T 37 37 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 112 src_2_50 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_37_15_2)))))))
private theorem b5_3 : T 37 37 15 3 0 := JO 36 (JS 37 src_3_23 (JM 45 src_3_24 (JM 132 src_3_38 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_37_15_3))))
private theorem b5_4 : T 37 37 15 4 0 := JO 29 (JM 31 src_4_34 (JM 45 src_4_44 (JM 152 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_4))))
private theorem b5_5 : T 37 37 15 5 0 := JO 19 (JM 23 src_5_27 (JM 29 src_5_35 (JM 62 src_5_47 (JM 174 src_5_128 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_5)))))
private theorem b5_6 : T 37 37 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 139 src_6_196 (JM 210 src_6_220 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_6))))))))))
private theorem b6_1 : T 38 38 15 1 0 := JAF 92 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_38_15_1)
private theorem b6_2 : T 38 38 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 104 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_38_15_2)))))))
private theorem b6_3 : T 38 38 15 3 0 := JO 36 (JS 37 src_3_23 (JM 39 src_3_24 (JM 45 src_3_30 (JM 120 src_3_38 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_38_15_3)))))
private theorem b6_4 : T 38 38 15 4 0 := JO 29 (JM 30 src_4_34 (JM 32 src_4_38 (JM 45 src_4_50 (JM 138 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_4)))))
private theorem b6_5 : T 38 38 15 5 0 := JO 19 (JM 23 src_5_27 (JM 29 src_5_35 (JM 62 src_5_47 (JM 154 src_5_128 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_5)))))
private theorem b6_6 : T 38 38 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 139 src_6_196 (JM 178 src_6_220 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_6))))))))))
private theorem b7_1 : T 39 39 15 1 0 := JAF 88 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_39_15_1)
private theorem b7_2 : T 39 39 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 98 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_39_15_2)))))))
private theorem b7_3 : T 39 39 15 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 45 src_3_30 (JM 110 src_3_38 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_39_15_3)))))
private theorem b7_4 : T 39 39 15 4 0 := JO 30 (JM 32 src_4_38 (JM 45 src_4_50 (JM 126 src_4_84 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_39_15_4))))
private theorem b7_5 : T 39 39 15 5 0 := JO 19 (JM 23 src_5_27 (JM 27 src_5_35 (JM 49 src_5_41 (JM 138 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_39_15_5)))))
private theorem b7_6 : T 39 39 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 108 src_6_196 (JM 154 src_6_211 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_39_15_6))))))))))
private theorem b8_1 : T 40 40 15 1 0 := JAF 84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_1)
private theorem b8_2 : T 40 40 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 92 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_2)))))))
private theorem b8_3 : T 40 40 15 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 45 src_3_30 (JM 102 src_3_38 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_3)))))
private theorem b8_4 : T 40 40 15 4 0 := JO 30 (JM 31 src_4_38 (JM 32 src_4_44 (JM 41 src_4_50 (JM 114 src_4_78 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_40_15_4)))))
private theorem b8_5 : T 40 40 15 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 45 src_5_41 (JM 124 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_40_15_5)))))
private theorem b8_6 : T 40 40 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 136 src_6_196 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_40_15_6)))))))))
private theorem b9_1 : T 41 41 16 1 0 := JAF 84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_1)
private theorem b9_2 : T 41 41 16 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 92 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_2)))))))
private theorem b9_3 : T 41 41 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 49 src_3_30 (JM 102 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_3)))))
private theorem b9_4 : T 41 41 16 4 0 := JO 30 (JS 31 src_4_38 (JM 33 src_4_44 (JM 45 src_4_53 (JM 114 src_4_84 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_41_16_4)))))
private theorem b9_5 : T 41 41 16 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 49 src_5_41 (JM 124 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_41_16_5)))))
private theorem b9_6 : T 41 41 16 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JS 19 src_6_27 (JM 23 src_6_37 (JM 30 src_6_46 (JM 45 src_6_74 (JM 74 src_6_174 (JM 134 src_6_196 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_41_16_6)))))))))
private theorem b10_1 : T 42 42 16 1 0 := JAF 80 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_42_16_1)
private theorem b10_2 : T 42 42 16 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 86 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_42_16_2)))))))
private theorem b10_3 : T 42 42 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JM 49 src_3_31 (JM 94 src_3_40 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_42_16_3))))))
private theorem b10_4 : T 42 42 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JM 34 src_4_51 (JM 45 src_4_60 (JM 104 src_4_84 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_42_16_4))))))
private theorem b10_5 : T 42 42 16 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 29 src_5_41 (JM 49 src_5_47 (JM 114 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_42_16_5))))))
private theorem b11_1 : T 43 43 16 1 0 := JAF 78 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_1)
private theorem b11_2 : T 43 43 16 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 82 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_2)))))))
private theorem b11_3 : T 43 43 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JM 49 src_3_31 (JM 90 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_3))))))
private theorem b11_4 : T 43 43 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JM 45 src_4_60 (JM 98 src_4_84 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_43_16_4)))))))
private theorem b11_5 : T 43 43 16 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 29 src_5_41 (JM 45 src_5_47 (JM 106 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_43_16_5))))))
private theorem b12_1 : T 44 45 16 1 0 := JAF 76 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_1)
private theorem b12_2 : T 44 45 16 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 78 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_2)))))))
private theorem b12_3 : T 44 45 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JM 49 src_3_38 (JM 84 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_3)))))))
private theorem b12_4 : T 44 45 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JM 45 src_4_69 (JM 92 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_4))))))))
private theorem b12_5 : T 44 45 16 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JM 30 src_5_41 (JM 45 src_5_51 (JM 98 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_44_16_5))))))
private theorem b13_1 : T 46 47 17 1 0 := JAF 72 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_1)
private theorem b13_2 : T 46 47 17 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 76 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_2)))))))
private theorem b13_3 : T 46 47 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 80 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_3)))))))
private theorem b13_4 : T 46 47 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JM 45 src_4_69 (JM 86 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_4))))))))
private theorem b13_5 : T 46 47 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JM 34 src_5_47 (JM 49 src_5_77 (JM 92 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_46_17_5)))))))
private theorem b14_1 : T 48 49 17 1 0 := JAF 68 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_48_17_1)
private theorem b14_2 : T 48 49 17 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 70 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_2)))))))
private theorem b14_3 : T 48 49 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 74 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_3))))))))
private theorem b14_4 : T 48 49 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JS 39 src_4_69 (JM 45 src_4_76 (JM 78 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_4)))))))))
private theorem b14_5 : T 48 49 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 30 src_5_41 (JS 32 src_5_51 (JM 33 src_5_65 (JM 37 src_5_70 (JM 49 src_5_97 (JM 80 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_48_17_5)))))))))
private theorem b15_1 : T 50 51 17 1 0 := JAF 64 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_50_17_1)
private theorem b15_2 : T 50 51 17 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (join (PL ⟨50,51,17,2,63,some 66,257329,[src_2_47,src_2_50],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_2)))))))
private theorem b15_3 : T 50 51 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 68 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_3))))))))
private theorem b15_4 : T 50 51 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JS 39 src_4_69 (JM 45 src_4_76 (JM 70 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_4)))))))))
private theorem b15_5 : T 50 51 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JM 35 src_5_80 (JM 36 src_5_85 (JM 39 src_5_92 (JM 49 src_5_103 (JM 72 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_50_17_5)))))))))))))
private theorem b16_1 : T 52 53 18 1 0 := JAF 62 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_52_18_1)
private theorem b16_2 : T 52 53 18 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (join (PL ⟨52,53,18,2,63,some 66,257329,[src_2_47,src_2_50],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_2)))))))
private theorem b16_3 : T 52 53 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 66 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_3))))))))
private theorem b16_4 : T 52 53 18 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JM 49 src_4_84 (JM 68 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_4))))))))))
private theorem b16_5 : T 52 53 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JM 37 src_5_92 (JM 39 src_5_97 (JM 41 src_5_103 (JM 49 src_5_107 (JM 68 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_52_18_5)))))))))))))))
private theorem b17_1 : T 54 55 18 1 0 := JAF 60 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_54_18_1)
private theorem b17_2 : T 54 55 18 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_2))))))
private theorem b17_3 : T 54 55 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_3)))))))
private theorem b17_4 : T 54 55 18 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JM 49 src_4_84 (JM 64 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_4))))))))))
private theorem b17_5 : T 54 55 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JS 37 src_5_92 (JM 39 src_5_97 (JM 45 src_5_103 (JM 62 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_54_18_5))))))))))))))
private theorem b18_1 : T 56 57 18 1 0 := JAF 58 (L0 lb0 lb0_ok 251000 8000 Leaves.lf_56_18_1)
private theorem b18_2 : T 56 57 18 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 60 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_2))))))
private theorem b18_3 : T 56 57 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JS 60 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_3)))))))
private theorem b18_4 : T 56 57 18 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 35 src_4_54 (JS 37 src_4_63 (JS 41 src_4_71 (JS 45 src_4_78 (JS 49 src_4_84 (JM 60 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_4))))))))))
private theorem b18_5 : T 56 57 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JS 37 src_5_92 (JS 39 src_5_97 (JM 41 src_5_103 (JM 45 src_5_107 (JM 54 src_5_114 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_56_18_5)))))))))))))))
private theorem b19_1 : T 58 59 19 1 0 := JAF 56 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_58_19_1)
private theorem b19_2 : T 58 59 19 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 42 src_2_27 (JS 45 src_2_34 (JS 49 src_2_36 (JS 58 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_2)))))))
private theorem b19_3 : T 58 59 19 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JS 58 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_3)))))))
private theorem b19_4 : T 58 59 19 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 35 src_4_60 (JS 37 src_4_63 (JS 41 src_4_71 (JS 45 src_4_78 (JS 49 src_4_84 (JM 58 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_4)))))))))))
private theorem b20_1 : T 60 642 19 1 0 := JAF 54 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_60_19_1)
private theorem b20_2 : T 60 642 19 2 0 := JO 42 (join (PL ⟨60,642,19,2,43,some 45,257329,[src_2_29,src_2_34],.surface⟩) (join (PL ⟨60,642,19,2,46,some 49,257329,[src_2_29,src_2_36],.surface⟩) (join (PL ⟨60,642,19,2,50,some 50,257329,[src_2_29,src_2_41],.surface⟩) (join (PL ⟨60,642,19,2,51,some 56,257329,[src_2_42,src_2_39],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_2)))))
private theorem b20_3 : T 60 642 19 3 0 := JO 38 (join (PL ⟨60,642,19,3,39,some 39,385994,[src_3_25,src_3_24],.surface⟩) (join (PL ⟨60,642,19,3,40,some 42,385994,[src_3_25,src_3_30],.surface⟩) (join (PL ⟨60,642,19,3,43,some 45,385994,[src_3_33,src_3_31],.surface⟩) (join (PL ⟨60,642,19,3,46,some 50,385994,[src_3_33,src_3_38],.surface⟩) (join (PL ⟨60,642,19,3,51,some 56,385994,[src_3_44,src_3_40],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_3))))))
private theorem b20_4 : T 60 642 19 4 0 := JO 33 (join (PL ⟨60,642,19,4,34,some 34,514659,[src_4_46,src_4_54],.surface⟩) (join (PL ⟨60,642,19,4,35,some 36,514659,[src_4_55,src_4_60],.surface⟩) (join (PL ⟨60,642,19,4,37,some 39,514659,[src_4_64,src_4_69],.surface⟩) (join (PL ⟨60,642,19,4,40,some 42,514659,[src_4_72,src_4_76],.surface⟩) (join (PL ⟨60,642,19,4,43,some 45,514659,[src_4_80,src_4_78],.surface⟩) (join (PL ⟨60,642,19,4,46,some 49,514659,[src_4_80,src_4_84],.surface⟩) (join (PL ⟨60,642,19,4,50,some 50,514659,[src_4_80,src_4_86],.surface⟩) (join (PL ⟨60,642,19,4,51,some 54,514659,[src_4_89,src_4_86],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_4)))))))))
theorem catalogue : Catalogue book_7 mWidY_7 mDeg_7 := by
  intro b a hpos hmax
  fin_cases b
  · change a ≤ 7 at hmax; interval_cases a
    · exact b0_1
    · exact b0_2
    · exact b0_3
    · exact b0_4
    · exact b0_5
    · exact b0_6
    · exact b0_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b1_1
    · exact b1_2
    · exact b1_3
    · exact b1_4
    · exact b1_5
    · exact b1_6
    · exact b1_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b2_1
    · exact b2_2
    · exact b2_3
    · exact b2_4
    · exact b2_5
    · exact b2_6
    · exact b2_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b3_1
    · exact b3_2
    · exact b3_3
    · exact b3_4
    · exact b3_5
    · exact b3_6
    · exact b3_7
  · change a ≤ 6 at hmax; interval_cases a
    · exact b4_1
    · exact b4_2
    · exact b4_3
    · exact b4_4
    · exact b4_5
    · exact b4_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b5_1
    · exact b5_2
    · exact b5_3
    · exact b5_4
    · exact b5_5
    · exact b5_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b6_1
    · exact b6_2
    · exact b6_3
    · exact b6_4
    · exact b6_5
    · exact b6_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b7_1
    · exact b7_2
    · exact b7_3
    · exact b7_4
    · exact b7_5
    · exact b7_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b8_1
    · exact b8_2
    · exact b8_3
    · exact b8_4
    · exact b8_5
    · exact b8_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b9_1
    · exact b9_2
    · exact b9_3
    · exact b9_4
    · exact b9_5
    · exact b9_6
  · change a ≤ 5 at hmax; interval_cases a
    · exact b10_1
    · exact b10_2
    · exact b10_3
    · exact b10_4
    · exact b10_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b11_1
    · exact b11_2
    · exact b11_3
    · exact b11_4
    · exact b11_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b12_1
    · exact b12_2
    · exact b12_3
    · exact b12_4
    · exact b12_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b13_1
    · exact b13_2
    · exact b13_3
    · exact b13_4
    · exact b13_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b14_1
    · exact b14_2
    · exact b14_3
    · exact b14_4
    · exact b14_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b15_1
    · exact b15_2
    · exact b15_3
    · exact b15_4
    · exact b15_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b16_1
    · exact b16_2
    · exact b16_3
    · exact b16_4
    · exact b16_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b17_1
    · exact b17_2
    · exact b17_3
    · exact b17_4
    · exact b17_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b18_1
    · exact b18_2
    · exact b18_3
    · exact b18_4
    · exact b18_5
  · change a ≤ 4 at hmax; interval_cases a
    · exact b19_1
    · exact b19_2
    · exact b19_3
    · exact b19_4
  · change a ≤ 4 at hmax; interval_cases a
    · exact b20_1
    · exact b20_2
    · exact b20_3
    · exact b20_4
end Book_7

private theorem small_7 : pricesS2 target book_7 mWidY_7 31 = true := by decide +kernel

theorem count_7 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_7.fee book_7.ordinateCredit book_7.seedCredit mDeg_7 book_7.seedMass mWidY_7)
    (loH : 2388 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2406)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274794853391355137 :=
  count_catalogue Book_7.catalogue small_7 (by decide) F Crt P loH hiH noPole res

def book_8 : Book := ⟨151402528910196871, 9676, 32174906442000, 1330200858510⟩
abbrev mWidY_8 : ℕ := 7364
abbrev mDeg_8 : ℕ := 532

namespace Book_8
private abbrev T := Tail env 2388 2406 target book_8 mWidY_8 mDeg_8
private theorem PL (b : Row env 2388 2406)
    (ok : b.check target book_8 mWidY_8 mDeg_8 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2388 2406 target book_8 mWidY_8 mDeg_8 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2406 2388 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2388) ≤ bk.shape.m * 179623 := by decide) (h7 : bk.shape.J < 131071 - 2406 := by decide)
    (h8 : bk.shape.m * 179623 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179623 := by decide) :
    Done env 2388 2406 target book_8 mWidY_8 mDeg_8 r :=
  power_rect_bank (env := env) (first := 2388) (last := 2406) (target := target) (m := book_8) (mWidY := mWidY_8) (g := mDeg_8) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_8 mWidY_8 mDeg_8 e0 c a s1 = true := by decide +kernel) :
    Done env 2388 2406 target book_8 mWidY_8 mDeg_8 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_8) (mWidY := mWidY_8) (g := mDeg_8) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem JM {e0 e1 c a s0 : ℕ} (s1 : ℕ) (sr : Source env 2388 2406) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.marked⟩ : Row env 2388 2406).check target book_8 mWidY_8 mDeg_8 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.marked⟩ ok wt trivial) tl
private theorem JS {e0 e1 c a s0 : ℕ} (s1 : ℕ) (sr : Source env 2388 2406) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.surface⟩ : Row env 2388 2406).check target book_8 mWidY_8 mDeg_8 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.surface⟩ ok wt trivial) tl
private theorem JA {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.ambient⟩ : Row env 2388 2406).check target book_8 mWidY_8 mDeg_8 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.ambient⟩ ok wt trivial) tl
private theorem JAF {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.affine⟩ : Row env 2388 2406).check target book_8 mWidY_8 mDeg_8 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.affine⟩ ok wt trivial) tl
private theorem JO {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_8 mWidY_8 mDeg_8 e0 c a s1 = true := by decide +kernel) : T e0 e1 c a s0 :=
  join (O2 e0 e1 c a s0 s1 h1 h2 h3 h4 h5) tl
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128665 - 1) loS shS)) 2406 2388 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2388) ≤ bk.shape.m * 179623 := by decide) (h7 : bk.shape.J < 131071 - 2406 := by decide)
    (h8 : bk.shape.m * 179623 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179623 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128665 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b0_1 : T 32 32 14 1 0 := JAF 140 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_32_14_1)
private theorem b0_2 : T 32 32 14 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 178 src_2_50 (L0 lb4 lb4_ok 244000 15000 Leaves.lf_32_14_2))))))
private theorem b0_3 : T 32 32 14 3 0 := JO 34 (JM 35 src_3_18 (JM 49 src_3_19 (JM 220 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_32_14_3))))
private theorem b0_4 : T 32 32 14 4 0 := JO 27 (JM 30 src_4_29 (JM 62 src_4_38 (JM 290 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_32_14_4))))
private theorem b0_5 : T 32 32 14 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 45 src_5_32 (JM 139 src_5_114 (JM 402 src_5_148 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_32_14_5))))))
private theorem b0_6 : T 32 32 14 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 582 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_32_14_6))))))))))
private theorem b0_7 : T 32 32 14 7 0 := JA 0 (JM 11 src_7_9 (JM 27 src_7_24 (JM 49 src_7_80 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 982 src_7_288 (L0 lb1 lb1_ok 184000 75000 Leaves.lf_32_14_7))))))))))
private theorem b1_1 : T 33 33 15 1 0 := JAF 140 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_33_15_1)
private theorem b1_2 : T 33 33 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 178 src_2_50 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_33_15_2))))))
private theorem b1_3 : T 33 33 15 3 0 := JO 35 (JM 36 src_3_19 (JM 49 src_3_23 (JM 218 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_33_15_3))))
private theorem b1_4 : T 33 33 15 4 0 := JO 27 (JM 31 src_4_29 (JM 62 src_4_44 (JM 284 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_33_15_4))))
private theorem b1_5 : T 33 33 15 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 45 src_5_32 (JM 139 src_5_114 (JM 394 src_5_148 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_33_15_5))))))
private theorem b1_6 : T 33 33 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 564 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_33_15_6))))))))))
private theorem b1_7 : T 33 33 15 7 0 := JA 0 (JS 11 src_7_9 (JM 15 src_7_24 (JM 27 src_7_37 (JM 49 src_7_80 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 938 src_7_288 (L0 lb1 lb1_ok 184000 75000 Leaves.lf_33_15_7)))))))))))
private theorem b2_1 : T 34 34 15 1 0 := JAF 126 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_34_15_1)
private theorem b2_2 : T 34 34 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 154 src_2_50 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_34_15_2))))))
private theorem b2_3 : T 34 34 15 3 0 := JO 35 (JM 36 src_3_19 (JM 49 src_3_23 (JM 188 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_34_15_3))))
private theorem b2_4 : T 34 34 15 4 0 := JO 27 (JM 29 src_4_29 (JM 31 src_4_34 (JM 62 src_4_44 (JM 230 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_34_15_4)))))
private theorem b2_5 : T 34 34 15 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 37 src_5_35 (JM 108 src_5_95 (JM 306 src_5_141 (L0 lb0 lb0_ok 231000 28000 Leaves.lf_34_15_5))))))
private theorem b2_6 : T 34 34 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 404 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_34_15_6))))))))))
private theorem b2_7 : T 34 34 15 7 0 := JA 0 (JS 11 src_7_9 (JM 15 src_7_24 (JM 23 src_7_37 (JM 33 src_7_66 (JM 49 src_7_137 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 596 src_7_286 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_34_15_7))))))))))))
private theorem b3_1 : T 35 35 15 1 0 := JAF 114 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_35_15_1)
private theorem b3_2 : T 35 35 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 136 src_2_50 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_35_15_2))))))
private theorem b3_3 : T 35 35 15 3 0 := JO 35 (JM 36 src_3_19 (JM 37 src_3_23 (JM 49 src_3_24 (JM 168 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_3)))))
private theorem b3_4 : T 35 35 15 4 0 := JO 27 (JM 29 src_4_29 (JM 30 src_4_34 (JM 49 src_4_38 (JM 194 src_4_86 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_4)))))
private theorem b3_5 : T 35 35 15 5 0 := JO 19 (JM 23 src_5_27 (JM 30 src_5_35 (JM 74 src_5_51 (JM 244 src_5_130 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_5)))))
private theorem b3_6 : T 35 35 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 316 src_6_234 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_35_15_6)))))))))
private theorem b3_7 : T 35 35 15 7 0 := JA 0 (JS 11 src_7_9 (JM 15 src_7_24 (JM 19 src_7_37 (JM 23 src_7_52 (JM 30 src_7_66 (JM 39 src_7_106 (JM 49 src_7_185 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 414 src_7_286 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_35_15_7))))))))))))))
private theorem b4_1 : T 36 36 15 1 0 := JAF 106 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_36_15_1)
private theorem b4_2 : T 36 36 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 124 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_36_15_2)))))))
private theorem b4_3 : T 36 36 15 3 0 := JO 36 (JM 37 src_3_23 (JM 49 src_3_24 (JM 148 src_3_40 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_36_15_3))))
private theorem b4_4 : T 36 36 15 4 0 := JO 29 (JM 30 src_4_34 (JM 45 src_4_38 (JM 170 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_36_15_4))))
private theorem b4_5 : T 36 36 15 5 0 := JO 19 (JM 23 src_5_27 (JM 32 src_5_35 (JM 74 src_5_65 (JM 202 src_5_130 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_36_15_5)))))
private theorem b4_6 : T 36 36 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 27 src_6_37 (JM 41 src_6_55 (JM 74 src_6_159 (JM 139 src_6_196 (JM 256 src_6_220 (L0 lb0 lb0_ok 231000 28000 Leaves.lf_36_15_6)))))))))
private theorem b5_1 : T 37 37 15 1 0 := JAF 98 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_37_15_1)
private theorem b5_2 : T 37 37 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 112 src_2_50 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_37_15_2)))))))
private theorem b5_3 : T 37 37 15 3 0 := JO 36 (JS 37 src_3_23 (JM 45 src_3_24 (JM 132 src_3_38 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_37_15_3))))
private theorem b5_4 : T 37 37 15 4 0 := JO 29 (JM 31 src_4_34 (JM 45 src_4_44 (JM 152 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_4))))
private theorem b5_5 : T 37 37 15 5 0 := JO 19 (JM 23 src_5_27 (JM 29 src_5_35 (JM 62 src_5_47 (JM 174 src_5_128 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_5)))))
private theorem b5_6 : T 37 37 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 139 src_6_196 (JM 210 src_6_220 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_6))))))))))
private theorem b6_1 : T 38 38 15 1 0 := JAF 92 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_38_15_1)
private theorem b6_2 : T 38 38 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 104 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_38_15_2)))))))
private theorem b6_3 : T 38 38 15 3 0 := JO 36 (JS 37 src_3_23 (JM 39 src_3_24 (JM 45 src_3_30 (JM 120 src_3_38 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_38_15_3)))))
private theorem b6_4 : T 38 38 15 4 0 := JO 29 (JM 30 src_4_34 (JM 32 src_4_38 (JM 45 src_4_50 (JM 138 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_4)))))
private theorem b6_5 : T 38 38 15 5 0 := JO 19 (JM 23 src_5_27 (JM 29 src_5_35 (JM 62 src_5_47 (JM 154 src_5_128 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_5)))))
private theorem b6_6 : T 38 38 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 139 src_6_196 (JM 178 src_6_220 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_6))))))))))
private theorem b7_1 : T 39 39 15 1 0 := JAF 88 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_39_15_1)
private theorem b7_2 : T 39 39 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 98 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_39_15_2)))))))
private theorem b7_3 : T 39 39 15 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 45 src_3_30 (JM 110 src_3_38 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_39_15_3)))))
private theorem b7_4 : T 39 39 15 4 0 := JO 30 (JM 32 src_4_38 (JM 45 src_4_50 (JM 126 src_4_84 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_39_15_4))))
private theorem b7_5 : T 39 39 15 5 0 := JO 19 (JM 23 src_5_27 (JM 27 src_5_35 (JM 49 src_5_41 (JM 138 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_39_15_5)))))
private theorem b7_6 : T 39 39 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 108 src_6_196 (JM 154 src_6_211 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_39_15_6))))))))))
private theorem b8_1 : T 40 40 15 1 0 := JAF 84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_1)
private theorem b8_2 : T 40 40 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 92 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_2)))))))
private theorem b8_3 : T 40 40 15 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 45 src_3_30 (JM 102 src_3_38 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_3)))))
private theorem b8_4 : T 40 40 15 4 0 := JO 30 (JM 31 src_4_38 (JM 32 src_4_44 (JM 41 src_4_50 (JM 114 src_4_78 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_40_15_4)))))
private theorem b8_5 : T 40 40 15 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 45 src_5_41 (JM 124 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_40_15_5)))))
private theorem b8_6 : T 40 40 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 136 src_6_196 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_40_15_6)))))))))
private theorem b9_1 : T 41 41 16 1 0 := JAF 84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_1)
private theorem b9_2 : T 41 41 16 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 92 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_2)))))))
private theorem b9_3 : T 41 41 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 49 src_3_30 (JM 102 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_3)))))
private theorem b9_4 : T 41 41 16 4 0 := JO 30 (JS 31 src_4_38 (JM 33 src_4_44 (JM 45 src_4_53 (JM 114 src_4_84 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_41_16_4)))))
private theorem b9_5 : T 41 41 16 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 49 src_5_41 (JM 124 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_41_16_5)))))
private theorem b9_6 : T 41 41 16 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JS 19 src_6_27 (JM 23 src_6_37 (JM 30 src_6_46 (JM 45 src_6_74 (JM 74 src_6_174 (JM 134 src_6_196 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_41_16_6)))))))))
private theorem b10_1 : T 42 42 16 1 0 := JAF 80 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_42_16_1)
private theorem b10_2 : T 42 42 16 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 86 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_42_16_2)))))))
private theorem b10_3 : T 42 42 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JM 49 src_3_31 (JM 94 src_3_40 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_42_16_3))))))
private theorem b10_4 : T 42 42 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JM 34 src_4_51 (JM 45 src_4_60 (JM 104 src_4_84 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_42_16_4))))))
private theorem b10_5 : T 42 42 16 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 29 src_5_41 (JM 49 src_5_47 (JM 114 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_42_16_5))))))
private theorem b11_1 : T 43 43 16 1 0 := JAF 78 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_1)
private theorem b11_2 : T 43 43 16 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 82 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_2)))))))
private theorem b11_3 : T 43 43 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JM 49 src_3_31 (JM 90 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_3))))))
private theorem b11_4 : T 43 43 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JM 45 src_4_60 (JM 98 src_4_84 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_43_16_4)))))))
private theorem b11_5 : T 43 43 16 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 29 src_5_41 (JM 45 src_5_47 (JM 106 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_43_16_5))))))
private theorem b12_1 : T 44 45 16 1 0 := JAF 76 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_1)
private theorem b12_2 : T 44 45 16 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 78 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_2)))))))
private theorem b12_3 : T 44 45 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JM 49 src_3_38 (JM 84 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_3)))))))
private theorem b12_4 : T 44 45 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JM 45 src_4_69 (JM 92 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_4))))))))
private theorem b12_5 : T 44 45 16 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JM 30 src_5_41 (JM 45 src_5_51 (JM 98 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_44_16_5))))))
private theorem b13_1 : T 46 47 17 1 0 := JAF 72 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_1)
private theorem b13_2 : T 46 47 17 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 76 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_2)))))))
private theorem b13_3 : T 46 47 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 80 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_3)))))))
private theorem b13_4 : T 46 47 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JM 45 src_4_69 (JM 86 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_4))))))))
private theorem b13_5 : T 46 47 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JM 34 src_5_47 (JM 49 src_5_77 (JM 92 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_46_17_5)))))))
private theorem b14_1 : T 48 49 17 1 0 := JAF 68 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_48_17_1)
private theorem b14_2 : T 48 49 17 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 70 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_2)))))))
private theorem b14_3 : T 48 49 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 74 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_3))))))))
private theorem b14_4 : T 48 49 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JS 39 src_4_69 (JM 45 src_4_76 (JM 78 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_4)))))))))
private theorem b14_5 : T 48 49 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 30 src_5_41 (JS 32 src_5_51 (JM 33 src_5_65 (JM 37 src_5_70 (JM 49 src_5_97 (JM 80 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_48_17_5)))))))))
private theorem b15_1 : T 50 51 17 1 0 := JAF 64 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_50_17_1)
private theorem b15_2 : T 50 51 17 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (join (PL ⟨50,51,17,2,63,some 66,257329,[src_2_47,src_2_50],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_2)))))))
private theorem b15_3 : T 50 51 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 68 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_3))))))))
private theorem b15_4 : T 50 51 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JS 39 src_4_69 (JM 45 src_4_76 (JM 70 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_4)))))))))
private theorem b15_5 : T 50 51 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JM 35 src_5_80 (JM 36 src_5_85 (JM 39 src_5_92 (JM 49 src_5_103 (JM 72 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_50_17_5)))))))))))))
private theorem b16_1 : T 52 53 18 1 0 := JAF 62 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_52_18_1)
private theorem b16_2 : T 52 53 18 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (join (PL ⟨52,53,18,2,63,some 66,257329,[src_2_47,src_2_50],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_2)))))))
private theorem b16_3 : T 52 53 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 66 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_3))))))))
private theorem b16_4 : T 52 53 18 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JM 49 src_4_84 (JM 68 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_4))))))))))
private theorem b16_5 : T 52 53 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JM 37 src_5_92 (JM 39 src_5_97 (JM 41 src_5_103 (JM 49 src_5_107 (JM 68 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_52_18_5)))))))))))))))
private theorem b17_1 : T 54 55 18 1 0 := JAF 60 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_54_18_1)
private theorem b17_2 : T 54 55 18 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_2))))))
private theorem b17_3 : T 54 55 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_3)))))))
private theorem b17_4 : T 54 55 18 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JM 49 src_4_84 (JM 64 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_4))))))))))
private theorem b17_5 : T 54 55 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JS 37 src_5_92 (JM 39 src_5_97 (JM 45 src_5_103 (JM 62 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_54_18_5))))))))))))))
private theorem b18_1 : T 56 57 18 1 0 := JAF 58 (L0 lb0 lb0_ok 251000 8000 Leaves.lf_56_18_1)
private theorem b18_2 : T 56 57 18 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 60 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_2))))))
private theorem b18_3 : T 56 57 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JS 60 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_3)))))))
private theorem b18_4 : T 56 57 18 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 35 src_4_54 (JS 37 src_4_63 (JS 41 src_4_71 (JS 45 src_4_78 (JS 49 src_4_84 (JM 60 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_4))))))))))
private theorem b18_5 : T 56 57 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JS 37 src_5_92 (JS 39 src_5_97 (JM 41 src_5_103 (JM 45 src_5_107 (JM 54 src_5_114 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_56_18_5)))))))))))))))
private theorem b19_1 : T 58 59 19 1 0 := JAF 56 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_58_19_1)
private theorem b19_2 : T 58 59 19 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 42 src_2_27 (JS 45 src_2_34 (JS 49 src_2_36 (JS 58 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_2)))))))
private theorem b19_3 : T 58 59 19 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JS 58 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_3)))))))
private theorem b19_4 : T 58 59 19 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 35 src_4_60 (JS 37 src_4_63 (JS 41 src_4_71 (JS 45 src_4_78 (JS 49 src_4_84 (JM 58 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_4)))))))))))
private theorem b20_1 : T 60 532 19 1 0 := JAF 54 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_60_19_1)
private theorem b20_2 : T 60 532 19 2 0 := JO 42 (join (PL ⟨60,532,19,2,43,some 45,257329,[src_2_29,src_2_34],.surface⟩) (join (PL ⟨60,532,19,2,46,some 49,257329,[src_2_29,src_2_36],.surface⟩) (join (PL ⟨60,532,19,2,50,some 50,257329,[src_2_29,src_2_41],.surface⟩) (join (PL ⟨60,532,19,2,51,some 56,257329,[src_2_42,src_2_39],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_2)))))
private theorem b20_3 : T 60 532 19 3 0 := JO 38 (join (PL ⟨60,532,19,3,39,some 39,385994,[src_3_25,src_3_24],.surface⟩) (join (PL ⟨60,532,19,3,40,some 42,385994,[src_3_25,src_3_30],.surface⟩) (join (PL ⟨60,532,19,3,43,some 45,385994,[src_3_33,src_3_31],.surface⟩) (join (PL ⟨60,532,19,3,46,some 50,385994,[src_3_33,src_3_38],.surface⟩) (join (PL ⟨60,532,19,3,51,some 56,385994,[src_3_44,src_3_40],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_3))))))
private theorem b20_4 : T 60 532 19 4 0 := JO 33 (join (PL ⟨60,532,19,4,34,some 34,514659,[src_4_46,src_4_54],.surface⟩) (join (PL ⟨60,532,19,4,35,some 36,514659,[src_4_55,src_4_60],.surface⟩) (join (PL ⟨60,532,19,4,37,some 39,514659,[src_4_64,src_4_69],.surface⟩) (join (PL ⟨60,532,19,4,40,some 42,514659,[src_4_72,src_4_76],.surface⟩) (join (PL ⟨60,532,19,4,43,some 45,514659,[src_4_80,src_4_78],.surface⟩) (join (PL ⟨60,532,19,4,46,some 49,514659,[src_4_80,src_4_84],.surface⟩) (join (PL ⟨60,532,19,4,50,some 50,514659,[src_4_80,src_4_86],.surface⟩) (join (PL ⟨60,532,19,4,51,some 54,514659,[src_4_89,src_4_86],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_4)))))))))
theorem catalogue : Catalogue book_8 mWidY_8 mDeg_8 := by
  intro b a hpos hmax
  fin_cases b
  · change a ≤ 7 at hmax; interval_cases a
    · exact b0_1
    · exact b0_2
    · exact b0_3
    · exact b0_4
    · exact b0_5
    · exact b0_6
    · exact b0_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b1_1
    · exact b1_2
    · exact b1_3
    · exact b1_4
    · exact b1_5
    · exact b1_6
    · exact b1_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b2_1
    · exact b2_2
    · exact b2_3
    · exact b2_4
    · exact b2_5
    · exact b2_6
    · exact b2_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b3_1
    · exact b3_2
    · exact b3_3
    · exact b3_4
    · exact b3_5
    · exact b3_6
    · exact b3_7
  · change a ≤ 6 at hmax; interval_cases a
    · exact b4_1
    · exact b4_2
    · exact b4_3
    · exact b4_4
    · exact b4_5
    · exact b4_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b5_1
    · exact b5_2
    · exact b5_3
    · exact b5_4
    · exact b5_5
    · exact b5_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b6_1
    · exact b6_2
    · exact b6_3
    · exact b6_4
    · exact b6_5
    · exact b6_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b7_1
    · exact b7_2
    · exact b7_3
    · exact b7_4
    · exact b7_5
    · exact b7_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b8_1
    · exact b8_2
    · exact b8_3
    · exact b8_4
    · exact b8_5
    · exact b8_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b9_1
    · exact b9_2
    · exact b9_3
    · exact b9_4
    · exact b9_5
    · exact b9_6
  · change a ≤ 5 at hmax; interval_cases a
    · exact b10_1
    · exact b10_2
    · exact b10_3
    · exact b10_4
    · exact b10_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b11_1
    · exact b11_2
    · exact b11_3
    · exact b11_4
    · exact b11_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b12_1
    · exact b12_2
    · exact b12_3
    · exact b12_4
    · exact b12_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b13_1
    · exact b13_2
    · exact b13_3
    · exact b13_4
    · exact b13_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b14_1
    · exact b14_2
    · exact b14_3
    · exact b14_4
    · exact b14_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b15_1
    · exact b15_2
    · exact b15_3
    · exact b15_4
    · exact b15_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b16_1
    · exact b16_2
    · exact b16_3
    · exact b16_4
    · exact b16_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b17_1
    · exact b17_2
    · exact b17_3
    · exact b17_4
    · exact b17_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b18_1
    · exact b18_2
    · exact b18_3
    · exact b18_4
    · exact b18_5
  · change a ≤ 4 at hmax; interval_cases a
    · exact b19_1
    · exact b19_2
    · exact b19_3
    · exact b19_4
  · change a ≤ 4 at hmax; interval_cases a
    · exact b20_1
    · exact b20_2
    · exact b20_3
    · exact b20_4
end Book_8

private theorem small_8 : pricesS2 target book_8 mWidY_8 31 = true := by decide +kernel

theorem count_8 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_8.fee book_8.ordinateCredit book_8.seedCredit mDeg_8 book_8.seedMass mWidY_8)
    (loH : 2388 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2406)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274794853391355137 :=
  count_catalogue Book_8.catalogue small_8 (by decide) F Crt P loH hiH noPole res

def book_9 : Book := ⟨138581804081659929, 10395, 32174906442000, 1330200858510⟩
abbrev mWidY_9 : ℕ := 8123
abbrev mDeg_9 : ℕ := 546

namespace Book_9
private abbrev T := Tail env 2388 2406 target book_9 mWidY_9 mDeg_9
private theorem PL (b : Row env 2388 2406)
    (ok : b.check target book_9 mWidY_9 mDeg_9 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2388 2406 target book_9 mWidY_9 mDeg_9 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2406 2388 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2388) ≤ bk.shape.m * 179623 := by decide) (h7 : bk.shape.J < 131071 - 2406 := by decide)
    (h8 : bk.shape.m * 179623 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179623 := by decide) :
    Done env 2388 2406 target book_9 mWidY_9 mDeg_9 r :=
  power_rect_bank (env := env) (first := 2388) (last := 2406) (target := target) (m := book_9) (mWidY := mWidY_9) (g := mDeg_9) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_9 mWidY_9 mDeg_9 e0 c a s1 = true := by decide +kernel) :
    Done env 2388 2406 target book_9 mWidY_9 mDeg_9 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_9) (mWidY := mWidY_9) (g := mDeg_9) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem JM {e0 e1 c a s0 : ℕ} (s1 : ℕ) (sr : Source env 2388 2406) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.marked⟩ : Row env 2388 2406).check target book_9 mWidY_9 mDeg_9 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.marked⟩ ok wt trivial) tl
private theorem JS {e0 e1 c a s0 : ℕ} (s1 : ℕ) (sr : Source env 2388 2406) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.surface⟩ : Row env 2388 2406).check target book_9 mWidY_9 mDeg_9 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.surface⟩ ok wt trivial) tl
private theorem JA {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.ambient⟩ : Row env 2388 2406).check target book_9 mWidY_9 mDeg_9 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.ambient⟩ ok wt trivial) tl
private theorem JAF {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.affine⟩ : Row env 2388 2406).check target book_9 mWidY_9 mDeg_9 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.affine⟩ ok wt trivial) tl
private theorem JO {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_9 mWidY_9 mDeg_9 e0 c a s1 = true := by decide +kernel) : T e0 e1 c a s0 :=
  join (O2 e0 e1 c a s0 s1 h1 h2 h3 h4 h5) tl
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128665 - 1) loS shS)) 2406 2388 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2388) ≤ bk.shape.m * 179623 := by decide) (h7 : bk.shape.J < 131071 - 2406 := by decide)
    (h8 : bk.shape.m * 179623 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179623 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128665 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b0_1 : T 32 32 14 1 0 := JAF 140 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_32_14_1)
private theorem b0_2 : T 32 32 14 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 178 src_2_50 (L0 lb4 lb4_ok 244000 15000 Leaves.lf_32_14_2))))))
private theorem b0_3 : T 32 32 14 3 0 := JO 34 (JM 35 src_3_18 (JM 49 src_3_19 (JM 220 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_32_14_3))))
private theorem b0_4 : T 32 32 14 4 0 := JO 27 (JM 30 src_4_29 (JM 62 src_4_38 (JM 290 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_32_14_4))))
private theorem b0_5 : T 32 32 14 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 45 src_5_32 (JM 139 src_5_114 (JM 402 src_5_148 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_32_14_5))))))
private theorem b0_6 : T 32 32 14 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 582 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_32_14_6))))))))))
private theorem b0_7 : T 32 32 14 7 0 := JA 0 (JM 11 src_7_9 (JM 27 src_7_24 (JM 49 src_7_80 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 982 src_7_288 (L0 lb1 lb1_ok 184000 75000 Leaves.lf_32_14_7))))))))))
private theorem b1_1 : T 33 33 15 1 0 := JAF 140 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_33_15_1)
private theorem b1_2 : T 33 33 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 178 src_2_50 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_33_15_2))))))
private theorem b1_3 : T 33 33 15 3 0 := JO 35 (JM 36 src_3_19 (JM 49 src_3_23 (JM 218 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_33_15_3))))
private theorem b1_4 : T 33 33 15 4 0 := JO 27 (JM 31 src_4_29 (JM 62 src_4_44 (JM 284 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_33_15_4))))
private theorem b1_5 : T 33 33 15 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 45 src_5_32 (JM 139 src_5_114 (JM 394 src_5_148 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_33_15_5))))))
private theorem b1_6 : T 33 33 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 564 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_33_15_6))))))))))
private theorem b1_7 : T 33 33 15 7 0 := JA 0 (JS 11 src_7_9 (JM 15 src_7_24 (JM 27 src_7_37 (JM 49 src_7_80 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 938 src_7_288 (L0 lb1 lb1_ok 184000 75000 Leaves.lf_33_15_7)))))))))))
private theorem b2_1 : T 34 34 15 1 0 := JAF 126 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_34_15_1)
private theorem b2_2 : T 34 34 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 154 src_2_50 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_34_15_2))))))
private theorem b2_3 : T 34 34 15 3 0 := JO 35 (JM 36 src_3_19 (JM 49 src_3_23 (JM 188 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_34_15_3))))
private theorem b2_4 : T 34 34 15 4 0 := JO 27 (JM 29 src_4_29 (JM 31 src_4_34 (JM 62 src_4_44 (JM 230 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_34_15_4)))))
private theorem b2_5 : T 34 34 15 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 37 src_5_35 (JM 108 src_5_95 (JM 306 src_5_141 (L0 lb0 lb0_ok 231000 28000 Leaves.lf_34_15_5))))))
private theorem b2_6 : T 34 34 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 404 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_34_15_6))))))))))
private theorem b2_7 : T 34 34 15 7 0 := JA 0 (JS 11 src_7_9 (JM 15 src_7_24 (JM 23 src_7_37 (JM 33 src_7_66 (JM 49 src_7_137 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 596 src_7_286 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_34_15_7))))))))))))
private theorem b3_1 : T 35 35 15 1 0 := JAF 114 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_35_15_1)
private theorem b3_2 : T 35 35 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 136 src_2_50 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_35_15_2))))))
private theorem b3_3 : T 35 35 15 3 0 := JO 35 (JM 36 src_3_19 (JM 37 src_3_23 (JM 49 src_3_24 (JM 168 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_3)))))
private theorem b3_4 : T 35 35 15 4 0 := JO 27 (JM 29 src_4_29 (JM 30 src_4_34 (JM 49 src_4_38 (JM 194 src_4_86 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_4)))))
private theorem b3_5 : T 35 35 15 5 0 := JO 19 (JM 23 src_5_27 (JM 30 src_5_35 (JM 74 src_5_51 (JM 244 src_5_130 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_5)))))
private theorem b3_6 : T 35 35 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 316 src_6_234 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_35_15_6)))))))))
private theorem b3_7 : T 35 35 15 7 0 := JA 0 (JS 11 src_7_9 (JM 15 src_7_24 (JM 19 src_7_37 (JM 23 src_7_52 (JM 30 src_7_66 (JM 39 src_7_106 (JM 49 src_7_185 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 414 src_7_286 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_35_15_7))))))))))))))
private theorem b4_1 : T 36 36 15 1 0 := JAF 106 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_36_15_1)
private theorem b4_2 : T 36 36 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 124 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_36_15_2)))))))
private theorem b4_3 : T 36 36 15 3 0 := JO 36 (JM 37 src_3_23 (JM 49 src_3_24 (JM 148 src_3_40 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_36_15_3))))
private theorem b4_4 : T 36 36 15 4 0 := JO 29 (JM 30 src_4_34 (JM 45 src_4_38 (JM 170 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_36_15_4))))
private theorem b4_5 : T 36 36 15 5 0 := JO 19 (JM 23 src_5_27 (JM 32 src_5_35 (JM 74 src_5_65 (JM 202 src_5_130 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_36_15_5)))))
private theorem b4_6 : T 36 36 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 27 src_6_37 (JM 41 src_6_55 (JM 74 src_6_159 (JM 139 src_6_196 (JM 256 src_6_220 (L0 lb0 lb0_ok 231000 28000 Leaves.lf_36_15_6)))))))))
private theorem b5_1 : T 37 37 15 1 0 := JAF 98 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_37_15_1)
private theorem b5_2 : T 37 37 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 112 src_2_50 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_37_15_2)))))))
private theorem b5_3 : T 37 37 15 3 0 := JO 36 (JS 37 src_3_23 (JM 45 src_3_24 (JM 132 src_3_38 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_37_15_3))))
private theorem b5_4 : T 37 37 15 4 0 := JO 29 (JM 31 src_4_34 (JM 45 src_4_44 (JM 152 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_4))))
private theorem b5_5 : T 37 37 15 5 0 := JO 19 (JM 23 src_5_27 (JM 29 src_5_35 (JM 62 src_5_47 (JM 174 src_5_128 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_5)))))
private theorem b5_6 : T 37 37 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 139 src_6_196 (JM 210 src_6_220 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_6))))))))))
private theorem b6_1 : T 38 38 15 1 0 := JAF 92 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_38_15_1)
private theorem b6_2 : T 38 38 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 104 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_38_15_2)))))))
private theorem b6_3 : T 38 38 15 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 45 src_3_30 (JM 120 src_3_38 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_38_15_3)))))
private theorem b6_4 : T 38 38 15 4 0 := JO 29 (JM 30 src_4_34 (JM 32 src_4_38 (JM 45 src_4_50 (JM 138 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_4)))))
private theorem b6_5 : T 38 38 15 5 0 := JO 19 (JM 23 src_5_27 (JM 29 src_5_35 (JM 62 src_5_47 (JM 154 src_5_128 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_5)))))
private theorem b6_6 : T 38 38 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 139 src_6_196 (JM 178 src_6_220 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_6))))))))))
private theorem b7_1 : T 39 39 15 1 0 := JAF 88 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_39_15_1)
private theorem b7_2 : T 39 39 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 98 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_39_15_2)))))))
private theorem b7_3 : T 39 39 15 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 45 src_3_30 (JM 110 src_3_38 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_39_15_3)))))
private theorem b7_4 : T 39 39 15 4 0 := JO 30 (JM 32 src_4_38 (JM 45 src_4_50 (JM 126 src_4_84 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_39_15_4))))
private theorem b7_5 : T 39 39 15 5 0 := JO 19 (JM 23 src_5_27 (JM 27 src_5_35 (JM 49 src_5_41 (JM 138 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_39_15_5)))))
private theorem b7_6 : T 39 39 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 108 src_6_196 (JM 154 src_6_211 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_39_15_6))))))))))
private theorem b8_1 : T 40 40 15 1 0 := JAF 84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_1)
private theorem b8_2 : T 40 40 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 92 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_2)))))))
private theorem b8_3 : T 40 40 15 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 45 src_3_30 (JM 102 src_3_38 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_3)))))
private theorem b8_4 : T 40 40 15 4 0 := JO 30 (JM 31 src_4_38 (JM 32 src_4_44 (JM 41 src_4_50 (JM 114 src_4_78 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_40_15_4)))))
private theorem b8_5 : T 40 40 15 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 45 src_5_41 (JM 124 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_40_15_5)))))
private theorem b8_6 : T 40 40 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 136 src_6_196 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_40_15_6)))))))))
private theorem b9_1 : T 41 41 16 1 0 := JAF 84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_1)
private theorem b9_2 : T 41 41 16 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 92 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_2)))))))
private theorem b9_3 : T 41 41 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 49 src_3_30 (JM 102 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_3)))))
private theorem b9_4 : T 41 41 16 4 0 := JO 30 (JS 31 src_4_38 (JM 33 src_4_44 (JM 45 src_4_53 (JM 114 src_4_84 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_41_16_4)))))
private theorem b9_5 : T 41 41 16 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 49 src_5_41 (JM 124 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_41_16_5)))))
private theorem b9_6 : T 41 41 16 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JS 19 src_6_27 (JM 23 src_6_37 (JM 30 src_6_46 (JM 45 src_6_74 (JM 74 src_6_174 (JM 134 src_6_196 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_41_16_6)))))))))
private theorem b10_1 : T 42 42 16 1 0 := JAF 80 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_42_16_1)
private theorem b10_2 : T 42 42 16 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 86 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_42_16_2)))))))
private theorem b10_3 : T 42 42 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JM 49 src_3_31 (JM 94 src_3_40 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_42_16_3))))))
private theorem b10_4 : T 42 42 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JM 34 src_4_51 (JM 45 src_4_60 (JM 104 src_4_84 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_42_16_4))))))
private theorem b10_5 : T 42 42 16 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 29 src_5_41 (JM 49 src_5_47 (JM 114 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_42_16_5))))))
private theorem b11_1 : T 43 43 16 1 0 := JAF 78 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_1)
private theorem b11_2 : T 43 43 16 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 82 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_2)))))))
private theorem b11_3 : T 43 43 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JM 49 src_3_31 (JM 90 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_3))))))
private theorem b11_4 : T 43 43 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JM 45 src_4_60 (JM 98 src_4_84 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_43_16_4)))))))
private theorem b11_5 : T 43 43 16 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 29 src_5_41 (JM 45 src_5_47 (JM 106 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_43_16_5))))))
private theorem b12_1 : T 44 45 16 1 0 := JAF 76 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_1)
private theorem b12_2 : T 44 45 16 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 78 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_2)))))))
private theorem b12_3 : T 44 45 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JM 49 src_3_38 (JM 84 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_3)))))))
private theorem b12_4 : T 44 45 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JM 45 src_4_69 (JM 92 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_4))))))))
private theorem b12_5 : T 44 45 16 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JM 30 src_5_41 (JM 45 src_5_51 (JM 98 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_44_16_5))))))
private theorem b13_1 : T 46 47 17 1 0 := JAF 72 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_1)
private theorem b13_2 : T 46 47 17 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 76 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_2)))))))
private theorem b13_3 : T 46 47 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 80 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_3)))))))
private theorem b13_4 : T 46 47 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JM 45 src_4_71 (JM 86 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_4))))))))
private theorem b13_5 : T 46 47 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JM 34 src_5_47 (JM 49 src_5_77 (JM 92 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_46_17_5)))))))
private theorem b14_1 : T 48 49 17 1 0 := JAF 68 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_48_17_1)
private theorem b14_2 : T 48 49 17 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 70 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_2)))))))
private theorem b14_3 : T 48 49 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 74 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_3))))))))
private theorem b14_4 : T 48 49 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JS 39 src_4_69 (JM 45 src_4_76 (JM 78 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_4)))))))))
private theorem b14_5 : T 48 49 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 30 src_5_41 (JS 32 src_5_51 (JM 33 src_5_65 (JM 37 src_5_70 (JM 49 src_5_97 (JM 80 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_48_17_5)))))))))
private theorem b15_1 : T 50 51 17 1 0 := JAF 64 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_50_17_1)
private theorem b15_2 : T 50 51 17 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (join (PL ⟨50,51,17,2,63,some 66,257329,[src_2_47,src_2_50],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_2)))))))
private theorem b15_3 : T 50 51 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 68 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_3))))))))
private theorem b15_4 : T 50 51 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JS 39 src_4_69 (JM 45 src_4_76 (JM 70 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_4)))))))))
private theorem b15_5 : T 50 51 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JM 35 src_5_80 (JM 36 src_5_85 (JM 39 src_5_92 (JM 49 src_5_103 (JM 72 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_50_17_5)))))))))))))
private theorem b16_1 : T 52 53 18 1 0 := JAF 62 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_52_18_1)
private theorem b16_2 : T 52 53 18 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (join (PL ⟨52,53,18,2,63,some 66,257329,[src_2_47,src_2_50],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_2)))))))
private theorem b16_3 : T 52 53 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 66 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_3))))))))
private theorem b16_4 : T 52 53 18 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JM 49 src_4_84 (JM 68 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_4))))))))))
private theorem b16_5 : T 52 53 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JM 37 src_5_92 (JM 39 src_5_97 (JM 41 src_5_103 (JM 49 src_5_107 (JM 68 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_52_18_5)))))))))))))))
private theorem b17_1 : T 54 55 18 1 0 := JAF 60 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_54_18_1)
private theorem b17_2 : T 54 55 18 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_2))))))
private theorem b17_3 : T 54 55 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_3)))))))
private theorem b17_4 : T 54 55 18 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JM 49 src_4_84 (JM 64 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_4))))))))))
private theorem b17_5 : T 54 55 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JS 37 src_5_92 (JM 39 src_5_97 (JM 45 src_5_103 (JM 62 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_54_18_5))))))))))))))
private theorem b18_1 : T 56 57 18 1 0 := JAF 58 (L0 lb0 lb0_ok 251000 8000 Leaves.lf_56_18_1)
private theorem b18_2 : T 56 57 18 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 60 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_2))))))
private theorem b18_3 : T 56 57 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JS 60 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_3)))))))
private theorem b18_4 : T 56 57 18 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 35 src_4_54 (JS 37 src_4_63 (JS 41 src_4_71 (JS 45 src_4_78 (JS 49 src_4_84 (JM 60 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_4))))))))))
private theorem b18_5 : T 56 57 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JS 37 src_5_92 (JS 39 src_5_97 (JM 41 src_5_103 (JM 45 src_5_107 (JM 54 src_5_114 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_56_18_5)))))))))))))))
private theorem b19_1 : T 58 59 19 1 0 := JAF 56 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_58_19_1)
private theorem b19_2 : T 58 59 19 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 42 src_2_27 (JS 45 src_2_34 (JS 49 src_2_36 (JS 58 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_2)))))))
private theorem b19_3 : T 58 59 19 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JS 58 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_3)))))))
private theorem b19_4 : T 58 59 19 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 35 src_4_60 (JS 37 src_4_63 (JS 41 src_4_71 (JS 45 src_4_78 (JS 49 src_4_84 (JM 58 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_4)))))))))))
private theorem b20_1 : T 60 546 19 1 0 := JAF 54 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_60_19_1)
private theorem b20_2 : T 60 546 19 2 0 := JO 42 (join (PL ⟨60,546,19,2,43,some 45,257329,[src_2_29,src_2_34],.surface⟩) (join (PL ⟨60,546,19,2,46,some 49,257329,[src_2_29,src_2_36],.surface⟩) (join (PL ⟨60,546,19,2,50,some 50,257329,[src_2_29,src_2_41],.surface⟩) (join (PL ⟨60,546,19,2,51,some 56,257329,[src_2_42,src_2_39],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_2)))))
private theorem b20_3 : T 60 546 19 3 0 := JO 38 (join (PL ⟨60,546,19,3,39,some 39,385994,[src_3_25,src_3_24],.surface⟩) (join (PL ⟨60,546,19,3,40,some 42,385994,[src_3_25,src_3_30],.surface⟩) (join (PL ⟨60,546,19,3,43,some 45,385994,[src_3_33,src_3_31],.surface⟩) (join (PL ⟨60,546,19,3,46,some 50,385994,[src_3_33,src_3_38],.surface⟩) (join (PL ⟨60,546,19,3,51,some 56,385994,[src_3_44,src_3_40],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_3))))))
private theorem b20_4 : T 60 546 19 4 0 := JO 33 (join (PL ⟨60,546,19,4,34,some 34,514659,[src_4_46,src_4_54],.surface⟩) (join (PL ⟨60,546,19,4,35,some 36,514659,[src_4_55,src_4_60],.surface⟩) (join (PL ⟨60,546,19,4,37,some 39,514659,[src_4_64,src_4_69],.surface⟩) (join (PL ⟨60,546,19,4,40,some 42,514659,[src_4_72,src_4_76],.surface⟩) (join (PL ⟨60,546,19,4,43,some 45,514659,[src_4_80,src_4_78],.surface⟩) (join (PL ⟨60,546,19,4,46,some 49,514659,[src_4_80,src_4_84],.surface⟩) (join (PL ⟨60,546,19,4,50,some 50,514659,[src_4_80,src_4_86],.surface⟩) (join (PL ⟨60,546,19,4,51,some 54,514659,[src_4_89,src_4_86],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_4)))))))))
theorem catalogue : Catalogue book_9 mWidY_9 mDeg_9 := by
  intro b a hpos hmax
  fin_cases b
  · change a ≤ 7 at hmax; interval_cases a
    · exact b0_1
    · exact b0_2
    · exact b0_3
    · exact b0_4
    · exact b0_5
    · exact b0_6
    · exact b0_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b1_1
    · exact b1_2
    · exact b1_3
    · exact b1_4
    · exact b1_5
    · exact b1_6
    · exact b1_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b2_1
    · exact b2_2
    · exact b2_3
    · exact b2_4
    · exact b2_5
    · exact b2_6
    · exact b2_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b3_1
    · exact b3_2
    · exact b3_3
    · exact b3_4
    · exact b3_5
    · exact b3_6
    · exact b3_7
  · change a ≤ 6 at hmax; interval_cases a
    · exact b4_1
    · exact b4_2
    · exact b4_3
    · exact b4_4
    · exact b4_5
    · exact b4_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b5_1
    · exact b5_2
    · exact b5_3
    · exact b5_4
    · exact b5_5
    · exact b5_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b6_1
    · exact b6_2
    · exact b6_3
    · exact b6_4
    · exact b6_5
    · exact b6_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b7_1
    · exact b7_2
    · exact b7_3
    · exact b7_4
    · exact b7_5
    · exact b7_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b8_1
    · exact b8_2
    · exact b8_3
    · exact b8_4
    · exact b8_5
    · exact b8_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b9_1
    · exact b9_2
    · exact b9_3
    · exact b9_4
    · exact b9_5
    · exact b9_6
  · change a ≤ 5 at hmax; interval_cases a
    · exact b10_1
    · exact b10_2
    · exact b10_3
    · exact b10_4
    · exact b10_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b11_1
    · exact b11_2
    · exact b11_3
    · exact b11_4
    · exact b11_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b12_1
    · exact b12_2
    · exact b12_3
    · exact b12_4
    · exact b12_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b13_1
    · exact b13_2
    · exact b13_3
    · exact b13_4
    · exact b13_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b14_1
    · exact b14_2
    · exact b14_3
    · exact b14_4
    · exact b14_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b15_1
    · exact b15_2
    · exact b15_3
    · exact b15_4
    · exact b15_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b16_1
    · exact b16_2
    · exact b16_3
    · exact b16_4
    · exact b16_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b17_1
    · exact b17_2
    · exact b17_3
    · exact b17_4
    · exact b17_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b18_1
    · exact b18_2
    · exact b18_3
    · exact b18_4
    · exact b18_5
  · change a ≤ 4 at hmax; interval_cases a
    · exact b19_1
    · exact b19_2
    · exact b19_3
    · exact b19_4
  · change a ≤ 4 at hmax; interval_cases a
    · exact b20_1
    · exact b20_2
    · exact b20_3
    · exact b20_4
end Book_9

private theorem small_9 : pricesS2 target book_9 mWidY_9 31 = true := by decide +kernel

theorem count_9 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_9.fee book_9.ordinateCredit book_9.seedCredit mDeg_9 book_9.seedMass mWidY_9)
    (loH : 2388 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2406)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274794853391355137 :=
  count_catalogue Book_9.catalogue small_9 (by decide) F Crt P loH hiH noPole res

def book_10 : Book := ⟨138716936885838313, 10427, 32174906442000, 1330200858510⟩
abbrev mWidY_10 : ℕ := 8115
abbrev mDeg_10 : ℕ := 594

namespace Book_10
private abbrev T := Tail env 2388 2406 target book_10 mWidY_10 mDeg_10
private theorem PL (b : Row env 2388 2406)
    (ok : b.check target book_10 mWidY_10 mDeg_10 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2388 2406 target book_10 mWidY_10 mDeg_10 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2406 2388 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2388) ≤ bk.shape.m * 179623 := by decide) (h7 : bk.shape.J < 131071 - 2406 := by decide)
    (h8 : bk.shape.m * 179623 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179623 := by decide) :
    Done env 2388 2406 target book_10 mWidY_10 mDeg_10 r :=
  power_rect_bank (env := env) (first := 2388) (last := 2406) (target := target) (m := book_10) (mWidY := mWidY_10) (g := mDeg_10) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_10 mWidY_10 mDeg_10 e0 c a s1 = true := by decide +kernel) :
    Done env 2388 2406 target book_10 mWidY_10 mDeg_10 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_10) (mWidY := mWidY_10) (g := mDeg_10) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem JM {e0 e1 c a s0 : ℕ} (s1 : ℕ) (sr : Source env 2388 2406) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.marked⟩ : Row env 2388 2406).check target book_10 mWidY_10 mDeg_10 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.marked⟩ ok wt trivial) tl
private theorem JS {e0 e1 c a s0 : ℕ} (s1 : ℕ) (sr : Source env 2388 2406) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.surface⟩ : Row env 2388 2406).check target book_10 mWidY_10 mDeg_10 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.surface⟩ ok wt trivial) tl
private theorem JA {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.ambient⟩ : Row env 2388 2406).check target book_10 mWidY_10 mDeg_10 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.ambient⟩ ok wt trivial) tl
private theorem JAF {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.affine⟩ : Row env 2388 2406).check target book_10 mWidY_10 mDeg_10 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.affine⟩ ok wt trivial) tl
private theorem JO {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_10 mWidY_10 mDeg_10 e0 c a s1 = true := by decide +kernel) : T e0 e1 c a s0 :=
  join (O2 e0 e1 c a s0 s1 h1 h2 h3 h4 h5) tl
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128665 - 1) loS shS)) 2406 2388 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2388) ≤ bk.shape.m * 179623 := by decide) (h7 : bk.shape.J < 131071 - 2406 := by decide)
    (h8 : bk.shape.m * 179623 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179623 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128665 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b0_1 : T 32 32 14 1 0 := JAF 140 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_32_14_1)
private theorem b0_2 : T 32 32 14 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 178 src_2_50 (L0 lb4 lb4_ok 244000 15000 Leaves.lf_32_14_2))))))
private theorem b0_3 : T 32 32 14 3 0 := JO 34 (JM 35 src_3_18 (JM 49 src_3_19 (JM 220 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_32_14_3))))
private theorem b0_4 : T 32 32 14 4 0 := JO 27 (JM 30 src_4_29 (JM 62 src_4_38 (JM 290 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_32_14_4))))
private theorem b0_5 : T 32 32 14 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 45 src_5_32 (JM 139 src_5_114 (JM 402 src_5_148 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_32_14_5))))))
private theorem b0_6 : T 32 32 14 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 582 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_32_14_6))))))))))
private theorem b0_7 : T 32 32 14 7 0 := JA 0 (JM 11 src_7_9 (JM 27 src_7_24 (JM 49 src_7_80 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 982 src_7_288 (L0 lb1 lb1_ok 184000 75000 Leaves.lf_32_14_7))))))))))
private theorem b1_1 : T 33 33 15 1 0 := JAF 140 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_33_15_1)
private theorem b1_2 : T 33 33 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 178 src_2_50 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_33_15_2))))))
private theorem b1_3 : T 33 33 15 3 0 := JO 35 (JM 36 src_3_19 (JM 49 src_3_23 (JM 218 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_33_15_3))))
private theorem b1_4 : T 33 33 15 4 0 := JO 27 (JM 31 src_4_29 (JM 62 src_4_44 (JM 284 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_33_15_4))))
private theorem b1_5 : T 33 33 15 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 45 src_5_32 (JM 139 src_5_114 (JM 394 src_5_148 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_33_15_5))))))
private theorem b1_6 : T 33 33 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 564 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_33_15_6))))))))))
private theorem b1_7 : T 33 33 15 7 0 := JA 0 (JS 11 src_7_9 (JM 15 src_7_24 (JM 27 src_7_37 (JM 49 src_7_80 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 938 src_7_288 (L0 lb1 lb1_ok 184000 75000 Leaves.lf_33_15_7)))))))))))
private theorem b2_1 : T 34 34 15 1 0 := JAF 126 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_34_15_1)
private theorem b2_2 : T 34 34 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 154 src_2_50 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_34_15_2))))))
private theorem b2_3 : T 34 34 15 3 0 := JO 35 (JM 36 src_3_19 (JM 49 src_3_23 (JM 188 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_34_15_3))))
private theorem b2_4 : T 34 34 15 4 0 := JO 27 (JM 29 src_4_29 (JM 31 src_4_34 (JM 62 src_4_44 (JM 230 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_34_15_4)))))
private theorem b2_5 : T 34 34 15 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 37 src_5_35 (JM 108 src_5_95 (JM 306 src_5_141 (L0 lb0 lb0_ok 231000 28000 Leaves.lf_34_15_5))))))
private theorem b2_6 : T 34 34 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 404 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_34_15_6))))))))))
private theorem b2_7 : T 34 34 15 7 0 := JA 0 (JS 11 src_7_9 (JM 15 src_7_24 (JM 23 src_7_37 (JM 33 src_7_66 (JM 49 src_7_137 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 596 src_7_286 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_34_15_7))))))))))))
private theorem b3_1 : T 35 35 15 1 0 := JAF 114 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_35_15_1)
private theorem b3_2 : T 35 35 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 136 src_2_50 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_35_15_2))))))
private theorem b3_3 : T 35 35 15 3 0 := JO 35 (JM 36 src_3_19 (JM 37 src_3_23 (JM 49 src_3_24 (JM 168 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_3)))))
private theorem b3_4 : T 35 35 15 4 0 := JO 27 (JM 29 src_4_29 (JM 30 src_4_34 (JM 49 src_4_38 (JM 194 src_4_86 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_4)))))
private theorem b3_5 : T 35 35 15 5 0 := JO 19 (JM 23 src_5_27 (JM 30 src_5_35 (JM 74 src_5_51 (JM 244 src_5_130 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_5)))))
private theorem b3_6 : T 35 35 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 316 src_6_234 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_35_15_6)))))))))
private theorem b3_7 : T 35 35 15 7 0 := JA 0 (JS 11 src_7_9 (JM 15 src_7_24 (JM 19 src_7_37 (JM 23 src_7_52 (JM 30 src_7_66 (JM 39 src_7_106 (JM 49 src_7_185 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 414 src_7_286 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_35_15_7))))))))))))))
private theorem b4_1 : T 36 36 15 1 0 := JAF 106 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_36_15_1)
private theorem b4_2 : T 36 36 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 124 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_36_15_2)))))))
private theorem b4_3 : T 36 36 15 3 0 := JO 36 (JM 37 src_3_23 (JM 49 src_3_24 (JM 148 src_3_40 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_36_15_3))))
private theorem b4_4 : T 36 36 15 4 0 := JO 29 (JM 30 src_4_34 (JM 45 src_4_38 (JM 170 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_36_15_4))))
private theorem b4_5 : T 36 36 15 5 0 := JO 19 (JM 23 src_5_27 (JM 32 src_5_35 (JM 74 src_5_65 (JM 202 src_5_130 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_36_15_5)))))
private theorem b4_6 : T 36 36 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 27 src_6_37 (JM 41 src_6_55 (JM 74 src_6_159 (JM 139 src_6_196 (JM 256 src_6_220 (L0 lb0 lb0_ok 231000 28000 Leaves.lf_36_15_6)))))))))
private theorem b5_1 : T 37 37 15 1 0 := JAF 98 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_37_15_1)
private theorem b5_2 : T 37 37 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 112 src_2_50 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_37_15_2)))))))
private theorem b5_3 : T 37 37 15 3 0 := JO 36 (JS 37 src_3_23 (JM 45 src_3_24 (JM 132 src_3_38 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_37_15_3))))
private theorem b5_4 : T 37 37 15 4 0 := JO 29 (JM 31 src_4_34 (JM 45 src_4_44 (JM 152 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_4))))
private theorem b5_5 : T 37 37 15 5 0 := JO 19 (JM 23 src_5_27 (JM 29 src_5_35 (JM 62 src_5_47 (JM 174 src_5_128 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_5)))))
private theorem b5_6 : T 37 37 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 139 src_6_196 (JM 210 src_6_220 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_6))))))))))
private theorem b6_1 : T 38 38 15 1 0 := JAF 92 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_38_15_1)
private theorem b6_2 : T 38 38 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 104 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_38_15_2)))))))
private theorem b6_3 : T 38 38 15 3 0 := JO 36 (JS 37 src_3_23 (JM 39 src_3_24 (JM 45 src_3_30 (JM 120 src_3_38 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_38_15_3)))))
private theorem b6_4 : T 38 38 15 4 0 := JO 29 (JM 30 src_4_34 (JM 32 src_4_38 (JM 45 src_4_50 (JM 138 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_4)))))
private theorem b6_5 : T 38 38 15 5 0 := JO 19 (JM 23 src_5_27 (JM 29 src_5_35 (JM 62 src_5_47 (JM 154 src_5_128 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_5)))))
private theorem b6_6 : T 38 38 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 139 src_6_196 (JM 178 src_6_220 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_6))))))))))
private theorem b7_1 : T 39 39 15 1 0 := JAF 88 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_39_15_1)
private theorem b7_2 : T 39 39 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 98 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_39_15_2)))))))
private theorem b7_3 : T 39 39 15 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 45 src_3_30 (JM 110 src_3_38 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_39_15_3)))))
private theorem b7_4 : T 39 39 15 4 0 := JO 30 (JM 32 src_4_38 (JM 45 src_4_50 (JM 126 src_4_84 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_39_15_4))))
private theorem b7_5 : T 39 39 15 5 0 := JO 19 (JM 23 src_5_27 (JM 27 src_5_35 (JM 49 src_5_41 (JM 138 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_39_15_5)))))
private theorem b7_6 : T 39 39 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 108 src_6_196 (JM 154 src_6_211 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_39_15_6))))))))))
private theorem b8_1 : T 40 40 15 1 0 := JAF 84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_1)
private theorem b8_2 : T 40 40 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 92 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_2)))))))
private theorem b8_3 : T 40 40 15 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 45 src_3_30 (JM 102 src_3_38 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_3)))))
private theorem b8_4 : T 40 40 15 4 0 := JO 30 (JM 31 src_4_38 (JM 32 src_4_44 (JM 41 src_4_50 (JM 114 src_4_78 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_40_15_4)))))
private theorem b8_5 : T 40 40 15 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 45 src_5_41 (JM 124 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_40_15_5)))))
private theorem b8_6 : T 40 40 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 136 src_6_196 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_40_15_6)))))))))
private theorem b9_1 : T 41 41 16 1 0 := JAF 84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_1)
private theorem b9_2 : T 41 41 16 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 92 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_2)))))))
private theorem b9_3 : T 41 41 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 49 src_3_30 (JM 102 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_3)))))
private theorem b9_4 : T 41 41 16 4 0 := JO 30 (JS 31 src_4_38 (JM 33 src_4_44 (JM 45 src_4_53 (JM 114 src_4_84 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_41_16_4)))))
private theorem b9_5 : T 41 41 16 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 49 src_5_41 (JM 124 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_41_16_5)))))
private theorem b9_6 : T 41 41 16 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JS 19 src_6_27 (JM 23 src_6_37 (JM 30 src_6_46 (JM 45 src_6_74 (JM 74 src_6_174 (JM 134 src_6_196 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_41_16_6)))))))))
private theorem b10_1 : T 42 42 16 1 0 := JAF 80 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_42_16_1)
private theorem b10_2 : T 42 42 16 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 86 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_42_16_2)))))))
private theorem b10_3 : T 42 42 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JM 49 src_3_31 (JM 94 src_3_40 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_42_16_3))))))
private theorem b10_4 : T 42 42 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JM 34 src_4_51 (JM 45 src_4_60 (JM 104 src_4_84 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_42_16_4))))))
private theorem b10_5 : T 42 42 16 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 29 src_5_41 (JM 49 src_5_47 (JM 114 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_42_16_5))))))
private theorem b11_1 : T 43 43 16 1 0 := JAF 78 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_1)
private theorem b11_2 : T 43 43 16 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 82 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_2)))))))
private theorem b11_3 : T 43 43 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JM 49 src_3_31 (JM 90 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_3))))))
private theorem b11_4 : T 43 43 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JM 45 src_4_60 (JM 98 src_4_84 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_43_16_4)))))))
private theorem b11_5 : T 43 43 16 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 29 src_5_41 (JM 45 src_5_47 (JM 106 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_43_16_5))))))
private theorem b12_1 : T 44 45 16 1 0 := JAF 76 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_1)
private theorem b12_2 : T 44 45 16 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 78 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_2)))))))
private theorem b12_3 : T 44 45 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JM 49 src_3_38 (JM 84 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_3)))))))
private theorem b12_4 : T 44 45 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JM 45 src_4_69 (JM 92 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_4))))))))
private theorem b12_5 : T 44 45 16 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JM 30 src_5_41 (JM 45 src_5_51 (JM 98 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_44_16_5))))))
private theorem b13_1 : T 46 47 17 1 0 := JAF 72 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_1)
private theorem b13_2 : T 46 47 17 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 76 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_2)))))))
private theorem b13_3 : T 46 47 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 80 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_3)))))))
private theorem b13_4 : T 46 47 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JM 45 src_4_69 (JM 86 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_4))))))))
private theorem b13_5 : T 46 47 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JM 34 src_5_47 (JM 49 src_5_77 (JM 92 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_46_17_5)))))))
private theorem b14_1 : T 48 49 17 1 0 := JAF 68 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_48_17_1)
private theorem b14_2 : T 48 49 17 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 70 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_2)))))))
private theorem b14_3 : T 48 49 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 74 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_3))))))))
private theorem b14_4 : T 48 49 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JS 39 src_4_69 (JM 45 src_4_76 (JM 78 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_4)))))))))
private theorem b14_5 : T 48 49 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 30 src_5_41 (JS 32 src_5_51 (JM 33 src_5_65 (JM 37 src_5_70 (JM 49 src_5_97 (JM 80 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_48_17_5)))))))))
private theorem b15_1 : T 50 51 17 1 0 := JAF 64 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_50_17_1)
private theorem b15_2 : T 50 51 17 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (join (PL ⟨50,51,17,2,63,some 66,257329,[src_2_47,src_2_50],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_2)))))))
private theorem b15_3 : T 50 51 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 68 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_3))))))))
private theorem b15_4 : T 50 51 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JS 39 src_4_69 (JM 45 src_4_76 (JM 70 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_4)))))))))
private theorem b15_5 : T 50 51 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JM 35 src_5_80 (JM 36 src_5_85 (JM 39 src_5_92 (JM 49 src_5_103 (JM 72 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_50_17_5)))))))))))))
private theorem b16_1 : T 52 53 18 1 0 := JAF 62 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_52_18_1)
private theorem b16_2 : T 52 53 18 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (join (PL ⟨52,53,18,2,63,some 66,257329,[src_2_47,src_2_50],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_2)))))))
private theorem b16_3 : T 52 53 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 66 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_3))))))))
private theorem b16_4 : T 52 53 18 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JM 49 src_4_84 (JM 68 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_4))))))))))
private theorem b16_5 : T 52 53 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JM 37 src_5_92 (JM 39 src_5_97 (JM 41 src_5_103 (JM 49 src_5_107 (JM 68 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_52_18_5)))))))))))))))
private theorem b17_1 : T 54 55 18 1 0 := JAF 60 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_54_18_1)
private theorem b17_2 : T 54 55 18 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_2))))))
private theorem b17_3 : T 54 55 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_3)))))))
private theorem b17_4 : T 54 55 18 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JM 49 src_4_84 (JM 64 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_4))))))))))
private theorem b17_5 : T 54 55 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JS 37 src_5_92 (JM 39 src_5_97 (JM 45 src_5_103 (JM 62 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_54_18_5))))))))))))))
private theorem b18_1 : T 56 57 18 1 0 := JAF 58 (L0 lb0 lb0_ok 251000 8000 Leaves.lf_56_18_1)
private theorem b18_2 : T 56 57 18 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 60 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_2))))))
private theorem b18_3 : T 56 57 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JS 60 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_3)))))))
private theorem b18_4 : T 56 57 18 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 35 src_4_54 (JS 37 src_4_63 (JS 41 src_4_71 (JS 45 src_4_78 (JS 49 src_4_84 (JM 60 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_4))))))))))
private theorem b18_5 : T 56 57 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JS 37 src_5_92 (JS 39 src_5_97 (JM 41 src_5_103 (JM 45 src_5_107 (JM 54 src_5_114 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_56_18_5)))))))))))))))
private theorem b19_1 : T 58 59 19 1 0 := JAF 56 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_58_19_1)
private theorem b19_2 : T 58 59 19 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 42 src_2_27 (JS 45 src_2_34 (JS 49 src_2_36 (JS 58 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_2)))))))
private theorem b19_3 : T 58 59 19 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JS 58 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_3)))))))
private theorem b19_4 : T 58 59 19 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 35 src_4_60 (JS 37 src_4_63 (JS 41 src_4_71 (JS 45 src_4_78 (JS 49 src_4_84 (JM 58 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_4)))))))))))
private theorem b20_1 : T 60 594 19 1 0 := JAF 54 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_60_19_1)
private theorem b20_2 : T 60 594 19 2 0 := JO 42 (join (PL ⟨60,594,19,2,43,some 45,257329,[src_2_29,src_2_34],.surface⟩) (join (PL ⟨60,594,19,2,46,some 49,257329,[src_2_29,src_2_36],.surface⟩) (join (PL ⟨60,594,19,2,50,some 50,257329,[src_2_29,src_2_41],.surface⟩) (join (PL ⟨60,594,19,2,51,some 56,257329,[src_2_42,src_2_39],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_2)))))
private theorem b20_3 : T 60 594 19 3 0 := JO 38 (join (PL ⟨60,594,19,3,39,some 39,385994,[src_3_25,src_3_24],.surface⟩) (join (PL ⟨60,594,19,3,40,some 42,385994,[src_3_25,src_3_30],.surface⟩) (join (PL ⟨60,594,19,3,43,some 45,385994,[src_3_33,src_3_31],.surface⟩) (join (PL ⟨60,594,19,3,46,some 50,385994,[src_3_33,src_3_38],.surface⟩) (join (PL ⟨60,594,19,3,51,some 56,385994,[src_3_44,src_3_40],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_3))))))
private theorem b20_4 : T 60 594 19 4 0 := JO 33 (join (PL ⟨60,594,19,4,34,some 34,514659,[src_4_46,src_4_54],.surface⟩) (join (PL ⟨60,594,19,4,35,some 36,514659,[src_4_55,src_4_60],.surface⟩) (join (PL ⟨60,594,19,4,37,some 39,514659,[src_4_64,src_4_69],.surface⟩) (join (PL ⟨60,594,19,4,40,some 42,514659,[src_4_72,src_4_76],.surface⟩) (join (PL ⟨60,594,19,4,43,some 45,514659,[src_4_80,src_4_78],.surface⟩) (join (PL ⟨60,594,19,4,46,some 49,514659,[src_4_80,src_4_84],.surface⟩) (join (PL ⟨60,594,19,4,50,some 50,514659,[src_4_80,src_4_86],.surface⟩) (join (PL ⟨60,594,19,4,51,some 54,514659,[src_4_89,src_4_86],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_4)))))))))
theorem catalogue : Catalogue book_10 mWidY_10 mDeg_10 := by
  intro b a hpos hmax
  fin_cases b
  · change a ≤ 7 at hmax; interval_cases a
    · exact b0_1
    · exact b0_2
    · exact b0_3
    · exact b0_4
    · exact b0_5
    · exact b0_6
    · exact b0_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b1_1
    · exact b1_2
    · exact b1_3
    · exact b1_4
    · exact b1_5
    · exact b1_6
    · exact b1_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b2_1
    · exact b2_2
    · exact b2_3
    · exact b2_4
    · exact b2_5
    · exact b2_6
    · exact b2_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b3_1
    · exact b3_2
    · exact b3_3
    · exact b3_4
    · exact b3_5
    · exact b3_6
    · exact b3_7
  · change a ≤ 6 at hmax; interval_cases a
    · exact b4_1
    · exact b4_2
    · exact b4_3
    · exact b4_4
    · exact b4_5
    · exact b4_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b5_1
    · exact b5_2
    · exact b5_3
    · exact b5_4
    · exact b5_5
    · exact b5_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b6_1
    · exact b6_2
    · exact b6_3
    · exact b6_4
    · exact b6_5
    · exact b6_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b7_1
    · exact b7_2
    · exact b7_3
    · exact b7_4
    · exact b7_5
    · exact b7_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b8_1
    · exact b8_2
    · exact b8_3
    · exact b8_4
    · exact b8_5
    · exact b8_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b9_1
    · exact b9_2
    · exact b9_3
    · exact b9_4
    · exact b9_5
    · exact b9_6
  · change a ≤ 5 at hmax; interval_cases a
    · exact b10_1
    · exact b10_2
    · exact b10_3
    · exact b10_4
    · exact b10_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b11_1
    · exact b11_2
    · exact b11_3
    · exact b11_4
    · exact b11_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b12_1
    · exact b12_2
    · exact b12_3
    · exact b12_4
    · exact b12_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b13_1
    · exact b13_2
    · exact b13_3
    · exact b13_4
    · exact b13_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b14_1
    · exact b14_2
    · exact b14_3
    · exact b14_4
    · exact b14_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b15_1
    · exact b15_2
    · exact b15_3
    · exact b15_4
    · exact b15_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b16_1
    · exact b16_2
    · exact b16_3
    · exact b16_4
    · exact b16_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b17_1
    · exact b17_2
    · exact b17_3
    · exact b17_4
    · exact b17_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b18_1
    · exact b18_2
    · exact b18_3
    · exact b18_4
    · exact b18_5
  · change a ≤ 4 at hmax; interval_cases a
    · exact b19_1
    · exact b19_2
    · exact b19_3
    · exact b19_4
  · change a ≤ 4 at hmax; interval_cases a
    · exact b20_1
    · exact b20_2
    · exact b20_3
    · exact b20_4
end Book_10

private theorem small_10 : pricesS2 target book_10 mWidY_10 31 = true := by decide +kernel

theorem count_10 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_10.fee book_10.ordinateCredit book_10.seedCredit mDeg_10 book_10.seedMass mWidY_10)
    (loH : 2388 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2406)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274794853391355137 :=
  count_catalogue Book_10.catalogue small_10 (by decide) F Crt P loH hiH noPole res

def book_11 : Book := ⟨155046654912292423, 10800, 32000000000000, 1450000000000⟩
abbrev mWidY_11 : ℕ := 7199
abbrev mDeg_11 : ℕ := 950

namespace Book_11
private abbrev T := Tail env 2388 2406 target book_11 mWidY_11 mDeg_11
private theorem PL (b : Row env 2388 2406)
    (ok : b.check target book_11 mWidY_11 mDeg_11 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2388 2406 target book_11 mWidY_11 mDeg_11 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2406 2388 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2388) ≤ bk.shape.m * 179623 := by decide) (h7 : bk.shape.J < 131071 - 2406 := by decide)
    (h8 : bk.shape.m * 179623 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179623 := by decide) :
    Done env 2388 2406 target book_11 mWidY_11 mDeg_11 r :=
  power_rect_bank (env := env) (first := 2388) (last := 2406) (target := target) (m := book_11) (mWidY := mWidY_11) (g := mDeg_11) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_11 mWidY_11 mDeg_11 e0 c a s1 = true := by decide +kernel) :
    Done env 2388 2406 target book_11 mWidY_11 mDeg_11 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_11) (mWidY := mWidY_11) (g := mDeg_11) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem JM {e0 e1 c a s0 : ℕ} (s1 : ℕ) (sr : Source env 2388 2406) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.marked⟩ : Row env 2388 2406).check target book_11 mWidY_11 mDeg_11 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.marked⟩ ok wt trivial) tl
private theorem JS {e0 e1 c a s0 : ℕ} (s1 : ℕ) (sr : Source env 2388 2406) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.surface⟩ : Row env 2388 2406).check target book_11 mWidY_11 mDeg_11 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.surface⟩ ok wt trivial) tl
private theorem JA {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.ambient⟩ : Row env 2388 2406).check target book_11 mWidY_11 mDeg_11 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.ambient⟩ ok wt trivial) tl
private theorem JAF {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.affine⟩ : Row env 2388 2406).check target book_11 mWidY_11 mDeg_11 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.affine⟩ ok wt trivial) tl
private theorem JO {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_11 mWidY_11 mDeg_11 e0 c a s1 = true := by decide +kernel) : T e0 e1 c a s0 :=
  join (O2 e0 e1 c a s0 s1 h1 h2 h3 h4 h5) tl
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128665 - 1) loS shS)) 2406 2388 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2388) ≤ bk.shape.m * 179623 := by decide) (h7 : bk.shape.J < 131071 - 2406 := by decide)
    (h8 : bk.shape.m * 179623 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179623 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128665 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b0_1 : T 32 32 14 1 0 := JAF 140 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_32_14_1)
private theorem b0_2 : T 32 32 14 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 178 src_2_50 (L0 lb4 lb4_ok 244000 15000 Leaves.lf_32_14_2))))))
private theorem b0_3 : T 32 32 14 3 0 := JO 34 (JM 35 src_3_18 (JM 49 src_3_19 (JM 220 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_32_14_3))))
private theorem b0_4 : T 32 32 14 4 0 := JO 27 (JM 30 src_4_29 (JM 62 src_4_38 (JM 290 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_32_14_4))))
private theorem b0_5 : T 32 32 14 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 45 src_5_32 (JM 139 src_5_114 (JM 402 src_5_148 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_32_14_5))))))
private theorem b0_6 : T 32 32 14 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 582 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_32_14_6))))))))))
private theorem b0_7 : T 32 32 14 7 0 := JA 0 (JM 11 src_7_9 (JM 27 src_7_24 (JM 49 src_7_80 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 982 src_7_288 (L0 lb1 lb1_ok 184000 75000 Leaves.lf_32_14_7))))))))))
private theorem b1_1 : T 33 33 15 1 0 := JAF 140 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_33_15_1)
private theorem b1_2 : T 33 33 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 178 src_2_50 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_33_15_2))))))
private theorem b1_3 : T 33 33 15 3 0 := JO 35 (JM 36 src_3_19 (JM 49 src_3_23 (JM 218 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_33_15_3))))
private theorem b1_4 : T 33 33 15 4 0 := JO 27 (JM 31 src_4_29 (JM 62 src_4_44 (JM 284 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_33_15_4))))
private theorem b1_5 : T 33 33 15 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 45 src_5_32 (JM 139 src_5_114 (JM 394 src_5_148 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_33_15_5))))))
private theorem b1_6 : T 33 33 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 564 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_33_15_6))))))))))
private theorem b1_7 : T 33 33 15 7 0 := JA 0 (JS 11 src_7_9 (JM 15 src_7_24 (JM 27 src_7_37 (JM 49 src_7_80 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 938 src_7_288 (L0 lb1 lb1_ok 184000 75000 Leaves.lf_33_15_7)))))))))))
private theorem b2_1 : T 34 34 15 1 0 := JAF 126 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_34_15_1)
private theorem b2_2 : T 34 34 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 154 src_2_50 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_34_15_2))))))
private theorem b2_3 : T 34 34 15 3 0 := JO 35 (JM 36 src_3_19 (JM 49 src_3_23 (JM 188 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_34_15_3))))
private theorem b2_4 : T 34 34 15 4 0 := JO 27 (JM 29 src_4_29 (JM 31 src_4_34 (JM 62 src_4_44 (JM 230 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_34_15_4)))))
private theorem b2_5 : T 34 34 15 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 37 src_5_35 (JM 108 src_5_95 (JM 306 src_5_141 (L0 lb0 lb0_ok 231000 28000 Leaves.lf_34_15_5))))))
private theorem b2_6 : T 34 34 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 404 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_34_15_6))))))))))
private theorem b2_7 : T 34 34 15 7 0 := JA 0 (JS 11 src_7_9 (JM 15 src_7_24 (JM 23 src_7_37 (JM 33 src_7_66 (JM 49 src_7_137 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 596 src_7_286 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_34_15_7))))))))))))
private theorem b3_1 : T 35 35 15 1 0 := JAF 114 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_35_15_1)
private theorem b3_2 : T 35 35 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 136 src_2_50 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_35_15_2))))))
private theorem b3_3 : T 35 35 15 3 0 := JO 35 (JM 36 src_3_19 (JM 37 src_3_23 (JM 49 src_3_24 (JM 168 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_3)))))
private theorem b3_4 : T 35 35 15 4 0 := JO 27 (JM 29 src_4_29 (JM 30 src_4_34 (JM 49 src_4_38 (JM 194 src_4_86 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_4)))))
private theorem b3_5 : T 35 35 15 5 0 := JO 19 (JM 23 src_5_27 (JM 30 src_5_35 (JM 74 src_5_51 (JM 244 src_5_130 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_5)))))
private theorem b3_6 : T 35 35 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 316 src_6_234 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_35_15_6)))))))))
private theorem b3_7 : T 35 35 15 7 0 := JA 0 (JS 11 src_7_9 (JM 15 src_7_24 (JM 19 src_7_37 (JM 23 src_7_52 (JM 30 src_7_66 (JM 39 src_7_106 (JM 49 src_7_185 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 414 src_7_286 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_35_15_7))))))))))))))
private theorem b4_1 : T 36 36 15 1 0 := JAF 106 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_36_15_1)
private theorem b4_2 : T 36 36 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 124 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_36_15_2))))))
private theorem b4_3 : T 36 36 15 3 0 := JO 36 (JM 37 src_3_23 (JM 49 src_3_24 (JM 148 src_3_40 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_36_15_3))))
private theorem b4_4 : T 36 36 15 4 0 := JO 29 (JM 30 src_4_34 (JM 45 src_4_38 (JM 170 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_36_15_4))))
private theorem b4_5 : T 36 36 15 5 0 := JO 19 (JM 23 src_5_27 (JM 32 src_5_35 (JM 74 src_5_65 (JM 202 src_5_130 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_36_15_5)))))
private theorem b4_6 : T 36 36 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 27 src_6_37 (JM 41 src_6_55 (JM 74 src_6_159 (JM 139 src_6_196 (JM 256 src_6_220 (L0 lb0 lb0_ok 231000 28000 Leaves.lf_36_15_6)))))))))
private theorem b5_1 : T 37 37 15 1 0 := JAF 98 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_37_15_1)
private theorem b5_2 : T 37 37 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 112 src_2_50 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_37_15_2))))))
private theorem b5_3 : T 37 37 15 3 0 := JO 36 (JS 37 src_3_23 (JM 45 src_3_24 (JM 132 src_3_38 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_37_15_3))))
private theorem b5_4 : T 37 37 15 4 0 := JO 29 (JM 31 src_4_34 (JM 45 src_4_44 (JM 152 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_4))))
private theorem b5_5 : T 37 37 15 5 0 := JO 19 (JM 23 src_5_27 (JM 29 src_5_35 (JM 62 src_5_47 (JM 174 src_5_128 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_5)))))
private theorem b5_6 : T 37 37 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 139 src_6_196 (JM 210 src_6_220 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_6))))))))))
private theorem b6_1 : T 38 38 15 1 0 := JAF 92 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_38_15_1)
private theorem b6_2 : T 38 38 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 104 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_38_15_2))))))
private theorem b6_3 : T 38 38 15 3 0 := JO 36 (JS 37 src_3_23 (JM 39 src_3_24 (JM 45 src_3_30 (JM 120 src_3_38 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_38_15_3)))))
private theorem b6_4 : T 38 38 15 4 0 := JO 29 (JM 30 src_4_34 (JM 32 src_4_38 (JM 45 src_4_50 (JM 138 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_4)))))
private theorem b6_5 : T 38 38 15 5 0 := JO 19 (JM 23 src_5_27 (JM 29 src_5_35 (JM 62 src_5_47 (JM 154 src_5_128 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_5)))))
private theorem b6_6 : T 38 38 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 139 src_6_196 (JM 178 src_6_220 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_6))))))))))
private theorem b7_1 : T 39 39 15 1 0 := JAF 88 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_39_15_1)
private theorem b7_2 : T 39 39 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 98 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_39_15_2))))))
private theorem b7_3 : T 39 39 15 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 45 src_3_30 (JM 110 src_3_38 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_39_15_3)))))
private theorem b7_4 : T 39 39 15 4 0 := JO 30 (JM 32 src_4_38 (JM 45 src_4_50 (JM 126 src_4_84 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_39_15_4))))
private theorem b7_5 : T 39 39 15 5 0 := JO 19 (JM 23 src_5_27 (JM 27 src_5_35 (JM 49 src_5_41 (JM 138 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_39_15_5)))))
private theorem b7_6 : T 39 39 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 108 src_6_196 (JM 154 src_6_211 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_39_15_6))))))))))
private theorem b8_1 : T 40 40 15 1 0 := JAF 84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_1)
private theorem b8_2 : T 40 40 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 92 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_2))))))
private theorem b8_3 : T 40 40 15 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 45 src_3_30 (JM 102 src_3_38 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_3)))))
private theorem b8_4 : T 40 40 15 4 0 := JO 30 (JM 31 src_4_38 (JM 32 src_4_44 (JM 41 src_4_50 (JM 114 src_4_78 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_40_15_4)))))
private theorem b8_5 : T 40 40 15 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 45 src_5_41 (JM 124 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_40_15_5)))))
private theorem b8_6 : T 40 40 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JS 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 136 src_6_196 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_40_15_6)))))))))
private theorem b9_1 : T 41 41 16 1 0 := JAF 84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_1)
private theorem b9_2 : T 41 41 16 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 92 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_2))))))
private theorem b9_3 : T 41 41 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 49 src_3_30 (JM 102 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_3)))))
private theorem b9_4 : T 41 41 16 4 0 := JO 30 (JS 31 src_4_38 (JM 33 src_4_44 (JM 45 src_4_53 (JM 114 src_4_84 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_41_16_4)))))
private theorem b9_5 : T 41 41 16 5 0 := JO 19 (JS 23 src_5_27 (JM 29 src_5_35 (JM 49 src_5_47 (JM 124 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_41_16_5)))))
private theorem b9_6 : T 41 41 16 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JS 19 src_6_27 (JM 23 src_6_37 (JM 30 src_6_46 (JM 45 src_6_74 (JM 74 src_6_174 (JM 134 src_6_196 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_41_16_6)))))))))
private theorem b10_1 : T 42 42 16 1 0 := JAF 80 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_42_16_1)
private theorem b10_2 : T 42 42 16 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 86 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_42_16_2))))))
private theorem b10_3 : T 42 42 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JM 49 src_3_31 (JM 94 src_3_40 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_42_16_3))))))
private theorem b10_4 : T 42 42 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JM 34 src_4_51 (JM 45 src_4_60 (JM 104 src_4_84 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_42_16_4))))))
private theorem b10_5 : T 42 42 16 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 29 src_5_41 (JM 49 src_5_47 (JM 114 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_42_16_5))))))
private theorem b11_1 : T 43 43 16 1 0 := JAF 78 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_1)
private theorem b11_2 : T 43 43 16 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 82 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_2))))))
private theorem b11_3 : T 43 43 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JM 49 src_3_31 (JM 90 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_3))))))
private theorem b11_4 : T 43 43 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JM 45 src_4_60 (JM 98 src_4_84 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_43_16_4)))))))
private theorem b11_5 : T 43 43 16 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 29 src_5_41 (JM 45 src_5_47 (JM 106 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_43_16_5))))))
private theorem b12_1 : T 44 45 16 1 0 := JAF 76 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_1)
private theorem b12_2 : T 44 45 16 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 78 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_2))))))
private theorem b12_3 : T 44 45 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JM 49 src_3_38 (JM 84 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_3)))))))
private theorem b12_4 : T 44 45 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 35 src_4_54 (JM 45 src_4_63 (JM 92 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_4)))))))
private theorem b12_5 : T 44 45 16 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JM 30 src_5_41 (JM 45 src_5_51 (JM 98 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_44_16_5))))))
private theorem b13_1 : T 46 47 17 1 0 := JAF 72 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_1)
private theorem b13_2 : T 46 47 17 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 76 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_2))))))
private theorem b13_3 : T 46 47 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 80 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_3)))))))
private theorem b13_4 : T 46 47 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JM 45 src_4_69 (JM 86 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_4))))))))
private theorem b13_5 : T 46 47 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 30 src_5_41 (JM 34 src_5_51 (JM 49 src_5_77 (JM 92 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_46_17_5)))))))
private theorem b14_1 : T 48 49 17 1 0 := JAF 68 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_48_17_1)
private theorem b14_2 : T 48 49 17 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 70 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_2))))))
private theorem b14_3 : T 48 49 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 74 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_3))))))))
private theorem b14_4 : T 48 49 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JS 39 src_4_69 (JM 45 src_4_76 (JM 78 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_4)))))))))
private theorem b14_5 : T 48 49 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JM 33 src_5_65 (JM 37 src_5_70 (JM 49 src_5_97 (JM 80 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_48_17_5))))))))))
private theorem b15_1 : T 50 51 17 1 0 := JAF 64 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_50_17_1)
private theorem b15_2 : T 50 51 17 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (join (PL ⟨50,51,17,2,63,some 66,257329,[src_2_47,src_2_50],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_2))))))
private theorem b15_3 : T 50 51 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 68 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_3))))))))
private theorem b15_4 : T 50 51 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JS 39 src_4_69 (JM 45 src_4_76 (JM 70 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_4)))))))))
private theorem b15_5 : T 50 51 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JM 35 src_5_80 (JM 36 src_5_85 (JM 39 src_5_92 (JM 49 src_5_103 (JM 72 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_50_17_5)))))))))))))
private theorem b16_1 : T 52 53 18 1 0 := JAF 62 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_52_18_1)
private theorem b16_2 : T 52 53 18 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (join (PL ⟨52,53,18,2,63,some 66,257329,[src_2_47,src_2_50],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_2))))))
private theorem b16_3 : T 52 53 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 66 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_3))))))))
private theorem b16_4 : T 52 53 18 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JM 49 src_4_84 (JM 68 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_4))))))))))
private theorem b16_5 : T 52 53 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JM 37 src_5_92 (JM 39 src_5_97 (JM 41 src_5_103 (JM 49 src_5_107 (JM 68 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_52_18_5)))))))))))))))
private theorem b17_1 : T 54 55 18 1 0 := JAF 60 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_54_18_1)
private theorem b17_2 : T 54 55 18 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_2)))))
private theorem b17_3 : T 54 55 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_3)))))))
private theorem b17_4 : T 54 55 18 4 0 := JO 31 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JM 49 src_4_84 (JM 64 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_4)))))))))
private theorem b17_5 : T 54 55 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JS 37 src_5_92 (JM 39 src_5_97 (JM 45 src_5_103 (JM 62 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_54_18_5))))))))))))))
private theorem b18_1 : T 56 57 18 1 0 := JAF 58 (L0 lb0 lb0_ok 251000 8000 Leaves.lf_56_18_1)
private theorem b18_2 : T 56 57 18 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 60 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_2))))
private theorem b18_3 : T 56 57 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JS 60 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_3)))))))
private theorem b18_4 : T 56 57 18 4 0 := JO 31 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JS 49 src_4_84 (JM 60 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_4)))))))))
private theorem b18_5 : T 56 57 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JS 37 src_5_92 (JS 39 src_5_97 (JM 41 src_5_103 (JM 45 src_5_107 (JM 54 src_5_114 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_56_18_5)))))))))))))))
private theorem b19_1 : T 58 59 19 1 0 := JAF 56 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_58_19_1)
private theorem b19_2 : T 58 59 19 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 58 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_2))))
private theorem b19_3 : T 58 59 19 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JS 58 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_3)))))))
private theorem b19_4 : T 58 59 19 4 0 := JO 31 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JS 49 src_4_84 (JM 58 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_4)))))))))
private theorem b20_1 : T 60 950 19 1 0 := JAF 54 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_60_19_1)
private theorem b20_2 : T 60 950 19 2 0 := JO 42 (join (PL ⟨60,950,19,2,43,some 45,257329,[src_2_29,src_2_34],.surface⟩) (join (PL ⟨60,950,19,2,46,some 50,257329,[src_2_29,src_2_36],.surface⟩) (join (PL ⟨60,950,19,2,51,some 56,257329,[src_2_42,src_2_39],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_2))))
private theorem b20_3 : T 60 950 19 3 0 := JO 39 (join (PL ⟨60,950,19,3,40,some 42,385994,[src_3_25,src_3_30],.surface⟩) (join (PL ⟨60,950,19,3,43,some 45,385994,[src_3_33,src_3_31],.surface⟩) (join (PL ⟨60,950,19,3,46,some 50,385994,[src_3_33,src_3_38],.surface⟩) (join (PL ⟨60,950,19,3,51,some 56,385994,[src_3_44,src_3_40],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_3)))))
private theorem b20_4 : T 60 950 19 4 0 := JO 32 (join (PL ⟨60,950,19,4,33,some 33,514659,[src_4_46,src_4_51],.surface⟩) (join (PL ⟨60,950,19,4,34,some 34,514659,[src_4_46,src_4_54],.surface⟩) (join (PL ⟨60,950,19,4,35,some 36,514659,[src_4_55,src_4_60],.surface⟩) (join (PL ⟨60,950,19,4,37,some 39,514659,[src_4_64,src_4_69],.surface⟩) (join (PL ⟨60,950,19,4,40,some 42,514659,[src_4_72,src_4_76],.surface⟩) (join (PL ⟨60,950,19,4,43,some 45,514659,[src_4_80,src_4_78],.surface⟩) (join (PL ⟨60,950,19,4,46,some 49,514659,[src_4_80,src_4_84],.surface⟩) (join (PL ⟨60,950,19,4,50,some 50,514659,[src_4_80,src_4_86],.surface⟩) (join (PL ⟨60,950,19,4,51,some 54,514659,[src_4_89,src_4_86],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_4))))))))))
theorem catalogue : Catalogue book_11 mWidY_11 mDeg_11 := by
  intro b a hpos hmax
  fin_cases b
  · change a ≤ 7 at hmax; interval_cases a
    · exact b0_1
    · exact b0_2
    · exact b0_3
    · exact b0_4
    · exact b0_5
    · exact b0_6
    · exact b0_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b1_1
    · exact b1_2
    · exact b1_3
    · exact b1_4
    · exact b1_5
    · exact b1_6
    · exact b1_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b2_1
    · exact b2_2
    · exact b2_3
    · exact b2_4
    · exact b2_5
    · exact b2_6
    · exact b2_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b3_1
    · exact b3_2
    · exact b3_3
    · exact b3_4
    · exact b3_5
    · exact b3_6
    · exact b3_7
  · change a ≤ 6 at hmax; interval_cases a
    · exact b4_1
    · exact b4_2
    · exact b4_3
    · exact b4_4
    · exact b4_5
    · exact b4_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b5_1
    · exact b5_2
    · exact b5_3
    · exact b5_4
    · exact b5_5
    · exact b5_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b6_1
    · exact b6_2
    · exact b6_3
    · exact b6_4
    · exact b6_5
    · exact b6_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b7_1
    · exact b7_2
    · exact b7_3
    · exact b7_4
    · exact b7_5
    · exact b7_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b8_1
    · exact b8_2
    · exact b8_3
    · exact b8_4
    · exact b8_5
    · exact b8_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b9_1
    · exact b9_2
    · exact b9_3
    · exact b9_4
    · exact b9_5
    · exact b9_6
  · change a ≤ 5 at hmax; interval_cases a
    · exact b10_1
    · exact b10_2
    · exact b10_3
    · exact b10_4
    · exact b10_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b11_1
    · exact b11_2
    · exact b11_3
    · exact b11_4
    · exact b11_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b12_1
    · exact b12_2
    · exact b12_3
    · exact b12_4
    · exact b12_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b13_1
    · exact b13_2
    · exact b13_3
    · exact b13_4
    · exact b13_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b14_1
    · exact b14_2
    · exact b14_3
    · exact b14_4
    · exact b14_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b15_1
    · exact b15_2
    · exact b15_3
    · exact b15_4
    · exact b15_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b16_1
    · exact b16_2
    · exact b16_3
    · exact b16_4
    · exact b16_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b17_1
    · exact b17_2
    · exact b17_3
    · exact b17_4
    · exact b17_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b18_1
    · exact b18_2
    · exact b18_3
    · exact b18_4
    · exact b18_5
  · change a ≤ 4 at hmax; interval_cases a
    · exact b19_1
    · exact b19_2
    · exact b19_3
    · exact b19_4
  · change a ≤ 4 at hmax; interval_cases a
    · exact b20_1
    · exact b20_2
    · exact b20_3
    · exact b20_4
end Book_11

private theorem small_11 : pricesS2 target book_11 mWidY_11 31 = true := by decide +kernel

theorem count_11 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_11.fee book_11.ordinateCredit book_11.seedCredit mDeg_11 book_11.seedMass mWidY_11)
    (loH : 2388 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2406)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274794853391355137 :=
  count_catalogue Book_11.catalogue small_11 (by decide) F Crt P loH hiH noPole res

def book_12 : Book := ⟨147326144619081897, 15198, 35615435506000, 1302103146430⟩
abbrev mWidY_12 : ℕ := 7599
abbrev mDeg_12 : ℕ := 950

namespace Book_12
private abbrev T := Tail env 2388 2406 target book_12 mWidY_12 mDeg_12
private theorem PL (b : Row env 2388 2406)
    (ok : b.check target book_12 mWidY_12 mDeg_12 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2388 2406 target book_12 mWidY_12 mDeg_12 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2406 2388 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2388) ≤ bk.shape.m * 179623 := by decide) (h7 : bk.shape.J < 131071 - 2406 := by decide)
    (h8 : bk.shape.m * 179623 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179623 := by decide) :
    Done env 2388 2406 target book_12 mWidY_12 mDeg_12 r :=
  power_rect_bank (env := env) (first := 2388) (last := 2406) (target := target) (m := book_12) (mWidY := mWidY_12) (g := mDeg_12) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_12 mWidY_12 mDeg_12 e0 c a s1 = true := by decide +kernel) :
    Done env 2388 2406 target book_12 mWidY_12 mDeg_12 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_12) (mWidY := mWidY_12) (g := mDeg_12) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem JM {e0 e1 c a s0 : ℕ} (s1 : ℕ) (sr : Source env 2388 2406) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.marked⟩ : Row env 2388 2406).check target book_12 mWidY_12 mDeg_12 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.marked⟩ ok wt trivial) tl
private theorem JS {e0 e1 c a s0 : ℕ} (s1 : ℕ) (sr : Source env 2388 2406) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.surface⟩ : Row env 2388 2406).check target book_12 mWidY_12 mDeg_12 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.surface⟩ ok wt trivial) tl
private theorem JA {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.ambient⟩ : Row env 2388 2406).check target book_12 mWidY_12 mDeg_12 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.ambient⟩ ok wt trivial) tl
private theorem JAF {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.affine⟩ : Row env 2388 2406).check target book_12 mWidY_12 mDeg_12 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.affine⟩ ok wt trivial) tl
private theorem JO {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_12 mWidY_12 mDeg_12 e0 c a s1 = true := by decide +kernel) : T e0 e1 c a s0 :=
  join (O2 e0 e1 c a s0 s1 h1 h2 h3 h4 h5) tl
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128665 - 1) loS shS)) 2406 2388 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2388) ≤ bk.shape.m * 179623 := by decide) (h7 : bk.shape.J < 131071 - 2406 := by decide)
    (h8 : bk.shape.m * 179623 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179623 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128665 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b0_1 : T 32 32 14 1 0 := JAF 140 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_32_14_1)
private theorem b0_2 : T 32 32 14 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 178 src_2_50 (L0 lb4 lb4_ok 244000 15000 Leaves.lf_32_14_2)))))
private theorem b0_3 : T 32 32 14 3 0 := JO 34 (JM 35 src_3_18 (JM 49 src_3_19 (JM 220 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_32_14_3))))
private theorem b0_4 : T 32 32 14 4 0 := JO 27 (JM 30 src_4_29 (JM 62 src_4_38 (JM 290 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_32_14_4))))
private theorem b0_5 : T 32 32 14 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 45 src_5_32 (JM 139 src_5_114 (JM 402 src_5_148 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_32_14_5))))))
private theorem b0_6 : T 32 32 14 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 582 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_32_14_6))))))))))
private theorem b0_7 : T 32 32 14 7 0 := JA 0 (JM 11 src_7_9 (JM 27 src_7_24 (JM 49 src_7_80 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 982 src_7_288 (L0 lb1 lb1_ok 184000 75000 Leaves.lf_32_14_7))))))))))
private theorem b1_1 : T 33 33 15 1 0 := JAF 140 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_33_15_1)
private theorem b1_2 : T 33 33 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 178 src_2_50 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_33_15_2)))))
private theorem b1_3 : T 33 33 15 3 0 := JO 35 (JM 36 src_3_19 (JM 49 src_3_23 (JM 218 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_33_15_3))))
private theorem b1_4 : T 33 33 15 4 0 := JO 27 (JM 31 src_4_29 (JM 62 src_4_44 (JM 284 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_33_15_4))))
private theorem b1_5 : T 33 33 15 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 45 src_5_32 (JM 139 src_5_114 (JM 394 src_5_148 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_33_15_5))))))
private theorem b1_6 : T 33 33 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 564 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_33_15_6))))))))))
private theorem b1_7 : T 33 33 15 7 0 := JA 0 (JS 11 src_7_9 (JM 27 src_7_24 (JM 49 src_7_80 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 938 src_7_288 (L0 lb1 lb1_ok 184000 75000 Leaves.lf_33_15_7))))))))))
private theorem b2_1 : T 34 34 15 1 0 := JAF 126 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_34_15_1)
private theorem b2_2 : T 34 34 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 154 src_2_50 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_34_15_2)))))
private theorem b2_3 : T 34 34 15 3 0 := JO 35 (JM 36 src_3_19 (JM 49 src_3_23 (JM 188 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_34_15_3))))
private theorem b2_4 : T 34 34 15 4 0 := JO 27 (JM 29 src_4_29 (JM 31 src_4_34 (JM 62 src_4_44 (JM 230 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_34_15_4)))))
private theorem b2_5 : T 34 34 15 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 37 src_5_35 (JM 108 src_5_95 (JM 306 src_5_141 (L0 lb0 lb0_ok 231000 28000 Leaves.lf_34_15_5))))))
private theorem b2_6 : T 34 34 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 404 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_34_15_6))))))))))
private theorem b2_7 : T 34 34 15 7 0 := JA 0 (JS 11 src_7_9 (JM 15 src_7_24 (JM 23 src_7_37 (JM 33 src_7_66 (JM 49 src_7_137 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 596 src_7_286 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_34_15_7))))))))))))
private theorem b3_1 : T 35 35 15 1 0 := JAF 114 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_35_15_1)
private theorem b3_2 : T 35 35 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 136 src_2_50 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_35_15_2)))))
private theorem b3_3 : T 35 35 15 3 0 := JO 35 (JM 36 src_3_19 (JM 37 src_3_23 (JM 49 src_3_24 (JM 168 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_3)))))
private theorem b3_4 : T 35 35 15 4 0 := JO 27 (JM 29 src_4_29 (JM 30 src_4_34 (JM 49 src_4_38 (JM 194 src_4_86 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_4)))))
private theorem b3_5 : T 35 35 15 5 0 := JO 19 (JM 23 src_5_27 (JM 30 src_5_35 (JM 74 src_5_51 (JM 244 src_5_130 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_5)))))
private theorem b3_6 : T 35 35 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 316 src_6_234 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_35_15_6)))))))))
private theorem b3_7 : T 35 35 15 7 0 := JA 0 (JS 11 src_7_9 (JM 15 src_7_24 (JM 19 src_7_37 (JM 23 src_7_52 (JM 30 src_7_66 (JM 39 src_7_106 (JM 49 src_7_185 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 414 src_7_286 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_35_15_7))))))))))))))
private theorem b4_1 : T 36 36 15 1 0 := JAF 106 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_36_15_1)
private theorem b4_2 : T 36 36 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 124 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_36_15_2)))))
private theorem b4_3 : T 36 36 15 3 0 := JO 36 (JM 37 src_3_23 (JM 49 src_3_24 (JM 148 src_3_40 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_36_15_3))))
private theorem b4_4 : T 36 36 15 4 0 := JO 29 (JM 30 src_4_34 (JM 45 src_4_38 (JM 170 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_36_15_4))))
private theorem b4_5 : T 36 36 15 5 0 := JO 19 (JM 23 src_5_27 (JM 32 src_5_35 (JM 74 src_5_65 (JM 202 src_5_130 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_36_15_5)))))
private theorem b4_6 : T 36 36 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 27 src_6_37 (JM 41 src_6_55 (JM 74 src_6_159 (JM 139 src_6_196 (JM 256 src_6_220 (L0 lb0 lb0_ok 231000 28000 Leaves.lf_36_15_6)))))))))
private theorem b5_1 : T 37 37 15 1 0 := JAF 98 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_37_15_1)
private theorem b5_2 : T 37 37 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 112 src_2_50 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_37_15_2))))))
private theorem b5_3 : T 37 37 15 3 0 := JO 36 (JM 37 src_3_23 (JM 45 src_3_24 (JM 132 src_3_38 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_37_15_3))))
private theorem b5_4 : T 37 37 15 4 0 := JO 29 (JM 31 src_4_34 (JM 45 src_4_44 (JM 152 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_4))))
private theorem b5_5 : T 37 37 15 5 0 := JO 19 (JM 23 src_5_27 (JM 29 src_5_35 (JM 62 src_5_47 (JM 174 src_5_128 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_5)))))
private theorem b5_6 : T 37 37 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 139 src_6_196 (JM 210 src_6_220 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_6))))))))))
private theorem b6_1 : T 38 38 15 1 0 := JAF 92 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_38_15_1)
private theorem b6_2 : T 38 38 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 104 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_38_15_2))))))
private theorem b6_3 : T 38 38 15 3 0 := JO 36 (JS 37 src_3_23 (JM 39 src_3_24 (JM 45 src_3_30 (JM 120 src_3_38 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_38_15_3)))))
private theorem b6_4 : T 38 38 15 4 0 := JO 29 (JM 30 src_4_34 (JM 32 src_4_38 (JM 45 src_4_50 (JM 138 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_4)))))
private theorem b6_5 : T 38 38 15 5 0 := JO 19 (JM 23 src_5_27 (JM 29 src_5_35 (JM 62 src_5_47 (JM 154 src_5_128 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_5)))))
private theorem b6_6 : T 38 38 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 139 src_6_196 (JM 178 src_6_220 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_6))))))))))
private theorem b7_1 : T 39 39 15 1 0 := JAF 88 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_39_15_1)
private theorem b7_2 : T 39 39 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 98 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_39_15_2))))))
private theorem b7_3 : T 39 39 15 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 45 src_3_30 (JM 110 src_3_38 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_39_15_3)))))
private theorem b7_4 : T 39 39 15 4 0 := JO 30 (JM 32 src_4_38 (JM 45 src_4_50 (JM 126 src_4_84 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_39_15_4))))
private theorem b7_5 : T 39 39 15 5 0 := JO 19 (JM 23 src_5_27 (JM 27 src_5_35 (JM 49 src_5_41 (JM 138 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_39_15_5)))))
private theorem b7_6 : T 39 39 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 108 src_6_196 (JM 154 src_6_211 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_39_15_6))))))))))
private theorem b8_1 : T 40 40 15 1 0 := JAF 84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_1)
private theorem b8_2 : T 40 40 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 92 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_2))))))
private theorem b8_3 : T 40 40 15 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 45 src_3_30 (JM 102 src_3_38 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_3)))))
private theorem b8_4 : T 40 40 15 4 0 := JO 30 (JM 31 src_4_38 (JM 32 src_4_44 (JM 41 src_4_50 (JM 114 src_4_78 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_40_15_4)))))
private theorem b8_5 : T 40 40 15 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 45 src_5_41 (JM 124 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_40_15_5)))))
private theorem b8_6 : T 40 40 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 136 src_6_196 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_40_15_6)))))))))
private theorem b9_1 : T 41 41 16 1 0 := JAF 84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_1)
private theorem b9_2 : T 41 41 16 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 92 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_2))))))
private theorem b9_3 : T 41 41 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 49 src_3_30 (JM 102 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_3)))))
private theorem b9_4 : T 41 41 16 4 0 := JO 30 (JS 31 src_4_38 (JM 33 src_4_44 (JM 45 src_4_53 (JM 114 src_4_84 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_41_16_4)))))
private theorem b9_5 : T 41 41 16 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 49 src_5_41 (JM 124 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_41_16_5)))))
private theorem b9_6 : T 41 41 16 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JS 19 src_6_27 (JM 23 src_6_37 (JM 30 src_6_46 (JM 45 src_6_74 (JM 74 src_6_174 (JM 134 src_6_196 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_41_16_6)))))))))
private theorem b10_1 : T 42 42 16 1 0 := JAF 80 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_42_16_1)
private theorem b10_2 : T 42 42 16 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 86 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_42_16_2)))))
private theorem b10_3 : T 42 42 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JM 49 src_3_31 (JM 94 src_3_40 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_42_16_3))))))
private theorem b10_4 : T 42 42 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JM 33 src_4_51 (JM 41 src_4_54 (JM 104 src_4_78 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_42_16_4))))))
private theorem b10_5 : T 42 42 16 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 29 src_5_41 (JM 49 src_5_47 (JM 114 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_42_16_5))))))
private theorem b11_1 : T 43 43 16 1 0 := JAF 78 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_1)
private theorem b11_2 : T 43 43 16 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 82 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_2)))))
private theorem b11_3 : T 43 43 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JM 49 src_3_31 (JM 90 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_3))))))
private theorem b11_4 : T 43 43 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JM 34 src_4_54 (JM 45 src_4_60 (JM 98 src_4_84 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_43_16_4)))))))
private theorem b11_5 : T 43 43 16 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 29 src_5_41 (JM 45 src_5_47 (JM 106 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_43_16_5))))))
private theorem b12_1 : T 44 45 16 1 0 := JAF 76 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_1)
private theorem b12_2 : T 44 45 16 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 78 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_2)))))
private theorem b12_3 : T 44 45 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JM 49 src_3_38 (JM 84 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_3)))))))
private theorem b12_4 : T 44 45 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 35 src_4_54 (JM 45 src_4_63 (JM 92 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_4)))))))
private theorem b12_5 : T 44 45 16 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JM 30 src_5_41 (JM 45 src_5_51 (JM 98 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_44_16_5))))))
private theorem b13_1 : T 46 47 17 1 0 := JAF 72 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_1)
private theorem b13_2 : T 46 47 17 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 76 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_2)))))
private theorem b13_3 : T 46 47 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 80 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_3)))))))
private theorem b13_4 : T 46 47 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JM 45 src_4_69 (JM 86 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_4))))))))
private theorem b13_5 : T 46 47 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JM 34 src_5_47 (JM 49 src_5_77 (JM 92 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_46_17_5)))))))
private theorem b14_1 : T 48 49 17 1 0 := JAF 68 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_48_17_1)
private theorem b14_2 : T 48 49 17 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 70 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_2)))))
private theorem b14_3 : T 48 49 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 74 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_3))))))))
private theorem b14_4 : T 48 49 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JS 39 src_4_69 (JM 45 src_4_76 (JM 78 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_4)))))))))
private theorem b14_5 : T 48 49 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 30 src_5_41 (JS 32 src_5_51 (JM 33 src_5_65 (JM 37 src_5_70 (JM 49 src_5_97 (JM 80 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_48_17_5)))))))))
private theorem b15_1 : T 50 51 17 1 0 := JAF 64 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_50_17_1)
private theorem b15_2 : T 50 51 17 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (join (PL ⟨50,51,17,2,63,some 66,257329,[src_2_47,src_2_50],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_2)))))
private theorem b15_3 : T 50 51 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 68 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_3))))))))
private theorem b15_4 : T 50 51 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JS 39 src_4_69 (JM 45 src_4_76 (JM 70 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_4)))))))))
private theorem b15_5 : T 50 51 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JM 35 src_5_80 (JM 36 src_5_85 (JM 39 src_5_92 (JM 49 src_5_103 (JM 72 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_50_17_5)))))))))))))
private theorem b16_1 : T 52 53 18 1 0 := JAF 62 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_52_18_1)
private theorem b16_2 : T 52 53 18 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (join (PL ⟨52,53,18,2,63,some 66,257329,[src_2_47,src_2_50],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_2)))))
private theorem b16_3 : T 52 53 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 66 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_3))))))))
private theorem b16_4 : T 52 53 18 4 0 := JO 31 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JM 49 src_4_84 (JM 68 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_4)))))))))
private theorem b16_5 : T 52 53 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JM 37 src_5_92 (JM 39 src_5_97 (JM 41 src_5_103 (JM 49 src_5_107 (JM 68 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_52_18_5)))))))))))))))
private theorem b17_1 : T 54 55 18 1 0 := JAF 60 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_54_18_1)
private theorem b17_2 : T 54 55 18 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_2))))
private theorem b17_3 : T 54 55 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_3)))))))
private theorem b17_4 : T 54 55 18 4 0 := JO 31 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JM 49 src_4_84 (JM 64 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_4)))))))))
private theorem b17_5 : T 54 55 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JS 37 src_5_92 (JM 39 src_5_97 (JM 45 src_5_103 (JM 62 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_54_18_5))))))))))))))
private theorem b18_1 : T 56 57 18 1 0 := JAF 58 (L0 lb0 lb0_ok 251000 8000 Leaves.lf_56_18_1)
private theorem b18_2 : T 56 57 18 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 60 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_2))))
private theorem b18_3 : T 56 57 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JS 60 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_3)))))))
private theorem b18_4 : T 56 57 18 4 0 := JO 31 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JS 49 src_4_84 (JM 60 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_4)))))))))
private theorem b18_5 : T 56 57 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JS 37 src_5_92 (JS 39 src_5_97 (JM 41 src_5_103 (JM 45 src_5_107 (JM 54 src_5_114 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_56_18_5)))))))))))))))
private theorem b19_1 : T 58 59 19 1 0 := JAF 56 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_58_19_1)
private theorem b19_2 : T 58 59 19 2 0 := JO 41 (JS 42 src_2_27 (JS 45 src_2_34 (JS 49 src_2_36 (JS 58 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_2)))))
private theorem b19_3 : T 58 59 19 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JS 58 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_3)))))))
private theorem b19_4 : T 58 59 19 4 0 := JO 31 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JS 49 src_4_84 (JM 58 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_4)))))))))
private theorem b20_1 : T 60 950 19 1 0 := JAF 54 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_60_19_1)
private theorem b20_2 : T 60 950 19 2 0 := JO 42 (join (PL ⟨60,950,19,2,43,some 45,257329,[src_2_29,src_2_34],.surface⟩) (join (PL ⟨60,950,19,2,46,some 50,257329,[src_2_29,src_2_36],.surface⟩) (join (PL ⟨60,950,19,2,51,some 56,257329,[src_2_42,src_2_39],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_2))))
private theorem b20_3 : T 60 950 19 3 0 := JO 39 (join (PL ⟨60,950,19,3,40,some 42,385994,[src_3_25,src_3_30],.surface⟩) (join (PL ⟨60,950,19,3,43,some 45,385994,[src_3_33,src_3_31],.surface⟩) (join (PL ⟨60,950,19,3,46,some 50,385994,[src_3_33,src_3_38],.surface⟩) (join (PL ⟨60,950,19,3,51,some 56,385994,[src_3_44,src_3_40],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_3)))))
private theorem b20_4 : T 60 950 19 4 0 := JO 32 (join (PL ⟨60,950,19,4,33,some 33,514659,[src_4_46,src_4_51],.surface⟩) (join (PL ⟨60,950,19,4,34,some 34,514659,[src_4_46,src_4_54],.surface⟩) (join (PL ⟨60,950,19,4,35,some 36,514659,[src_4_55,src_4_60],.surface⟩) (join (PL ⟨60,950,19,4,37,some 39,514659,[src_4_64,src_4_69],.surface⟩) (join (PL ⟨60,950,19,4,40,some 42,514659,[src_4_72,src_4_76],.surface⟩) (join (PL ⟨60,950,19,4,43,some 45,514659,[src_4_80,src_4_78],.surface⟩) (join (PL ⟨60,950,19,4,46,some 49,514659,[src_4_80,src_4_84],.surface⟩) (join (PL ⟨60,950,19,4,50,some 50,514659,[src_4_80,src_4_86],.surface⟩) (join (PL ⟨60,950,19,4,51,some 54,514659,[src_4_89,src_4_86],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_4))))))))))
theorem catalogue : Catalogue book_12 mWidY_12 mDeg_12 := by
  intro b a hpos hmax
  fin_cases b
  · change a ≤ 7 at hmax; interval_cases a
    · exact b0_1
    · exact b0_2
    · exact b0_3
    · exact b0_4
    · exact b0_5
    · exact b0_6
    · exact b0_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b1_1
    · exact b1_2
    · exact b1_3
    · exact b1_4
    · exact b1_5
    · exact b1_6
    · exact b1_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b2_1
    · exact b2_2
    · exact b2_3
    · exact b2_4
    · exact b2_5
    · exact b2_6
    · exact b2_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b3_1
    · exact b3_2
    · exact b3_3
    · exact b3_4
    · exact b3_5
    · exact b3_6
    · exact b3_7
  · change a ≤ 6 at hmax; interval_cases a
    · exact b4_1
    · exact b4_2
    · exact b4_3
    · exact b4_4
    · exact b4_5
    · exact b4_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b5_1
    · exact b5_2
    · exact b5_3
    · exact b5_4
    · exact b5_5
    · exact b5_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b6_1
    · exact b6_2
    · exact b6_3
    · exact b6_4
    · exact b6_5
    · exact b6_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b7_1
    · exact b7_2
    · exact b7_3
    · exact b7_4
    · exact b7_5
    · exact b7_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b8_1
    · exact b8_2
    · exact b8_3
    · exact b8_4
    · exact b8_5
    · exact b8_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b9_1
    · exact b9_2
    · exact b9_3
    · exact b9_4
    · exact b9_5
    · exact b9_6
  · change a ≤ 5 at hmax; interval_cases a
    · exact b10_1
    · exact b10_2
    · exact b10_3
    · exact b10_4
    · exact b10_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b11_1
    · exact b11_2
    · exact b11_3
    · exact b11_4
    · exact b11_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b12_1
    · exact b12_2
    · exact b12_3
    · exact b12_4
    · exact b12_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b13_1
    · exact b13_2
    · exact b13_3
    · exact b13_4
    · exact b13_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b14_1
    · exact b14_2
    · exact b14_3
    · exact b14_4
    · exact b14_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b15_1
    · exact b15_2
    · exact b15_3
    · exact b15_4
    · exact b15_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b16_1
    · exact b16_2
    · exact b16_3
    · exact b16_4
    · exact b16_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b17_1
    · exact b17_2
    · exact b17_3
    · exact b17_4
    · exact b17_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b18_1
    · exact b18_2
    · exact b18_3
    · exact b18_4
    · exact b18_5
  · change a ≤ 4 at hmax; interval_cases a
    · exact b19_1
    · exact b19_2
    · exact b19_3
    · exact b19_4
  · change a ≤ 4 at hmax; interval_cases a
    · exact b20_1
    · exact b20_2
    · exact b20_3
    · exact b20_4
end Book_12

private theorem small_12 : pricesS2 target book_12 mWidY_12 31 = true := by decide +kernel

theorem count_12 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_12.fee book_12.ordinateCredit book_12.seedCredit mDeg_12 book_12.seedMass mWidY_12)
    (loH : 2388 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2406)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274794853391355137 :=
  count_catalogue Book_12.catalogue small_12 (by decide) F Crt P loH hiH noPole res

def book_13 : Book := ⟨145944209655036350, 9960, 32170465193000, 1329915364265⟩
abbrev mWidY_13 : ℕ := 7687
abbrev mDeg_13 : ℕ := 602

namespace Book_13
private abbrev T := Tail env 2388 2406 target book_13 mWidY_13 mDeg_13
private theorem PL (b : Row env 2388 2406)
    (ok : b.check target book_13 mWidY_13 mDeg_13 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2388 2406 target book_13 mWidY_13 mDeg_13 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2406 2388 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2388) ≤ bk.shape.m * 179623 := by decide) (h7 : bk.shape.J < 131071 - 2406 := by decide)
    (h8 : bk.shape.m * 179623 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179623 := by decide) :
    Done env 2388 2406 target book_13 mWidY_13 mDeg_13 r :=
  power_rect_bank (env := env) (first := 2388) (last := 2406) (target := target) (m := book_13) (mWidY := mWidY_13) (g := mDeg_13) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_13 mWidY_13 mDeg_13 e0 c a s1 = true := by decide +kernel) :
    Done env 2388 2406 target book_13 mWidY_13 mDeg_13 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_13) (mWidY := mWidY_13) (g := mDeg_13) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem JM {e0 e1 c a s0 : ℕ} (s1 : ℕ) (sr : Source env 2388 2406) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.marked⟩ : Row env 2388 2406).check target book_13 mWidY_13 mDeg_13 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.marked⟩ ok wt trivial) tl
private theorem JS {e0 e1 c a s0 : ℕ} (s1 : ℕ) (sr : Source env 2388 2406) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.surface⟩ : Row env 2388 2406).check target book_13 mWidY_13 mDeg_13 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.surface⟩ ok wt trivial) tl
private theorem JA {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.ambient⟩ : Row env 2388 2406).check target book_13 mWidY_13 mDeg_13 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.ambient⟩ ok wt trivial) tl
private theorem JAF {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.affine⟩ : Row env 2388 2406).check target book_13 mWidY_13 mDeg_13 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.affine⟩ ok wt trivial) tl
private theorem JO {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_13 mWidY_13 mDeg_13 e0 c a s1 = true := by decide +kernel) : T e0 e1 c a s0 :=
  join (O2 e0 e1 c a s0 s1 h1 h2 h3 h4 h5) tl
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128665 - 1) loS shS)) 2406 2388 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2388) ≤ bk.shape.m * 179623 := by decide) (h7 : bk.shape.J < 131071 - 2406 := by decide)
    (h8 : bk.shape.m * 179623 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179623 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128665 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b0_1 : T 32 32 14 1 0 := JAF 140 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_32_14_1)
private theorem b0_2 : T 32 32 14 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 178 src_2_50 (L0 lb4 lb4_ok 244000 15000 Leaves.lf_32_14_2))))))
private theorem b0_3 : T 32 32 14 3 0 := JO 34 (JM 35 src_3_18 (JM 49 src_3_19 (JM 220 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_32_14_3))))
private theorem b0_4 : T 32 32 14 4 0 := JO 27 (JM 30 src_4_29 (JM 62 src_4_38 (JM 290 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_32_14_4))))
private theorem b0_5 : T 32 32 14 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 45 src_5_32 (JM 139 src_5_114 (JM 402 src_5_148 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_32_14_5))))))
private theorem b0_6 : T 32 32 14 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 582 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_32_14_6))))))))))
private theorem b0_7 : T 32 32 14 7 0 := JA 0 (JM 11 src_7_9 (JM 27 src_7_24 (JM 49 src_7_80 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 982 src_7_288 (L0 lb1 lb1_ok 184000 75000 Leaves.lf_32_14_7))))))))))
private theorem b1_1 : T 33 33 15 1 0 := JAF 140 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_33_15_1)
private theorem b1_2 : T 33 33 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 178 src_2_50 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_33_15_2))))))
private theorem b1_3 : T 33 33 15 3 0 := JO 35 (JM 36 src_3_19 (JM 49 src_3_23 (JM 218 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_33_15_3))))
private theorem b1_4 : T 33 33 15 4 0 := JO 27 (JM 31 src_4_29 (JM 62 src_4_44 (JM 284 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_33_15_4))))
private theorem b1_5 : T 33 33 15 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 45 src_5_32 (JM 139 src_5_114 (JM 394 src_5_148 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_33_15_5))))))
private theorem b1_6 : T 33 33 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 564 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_33_15_6))))))))))
private theorem b1_7 : T 33 33 15 7 0 := JA 0 (JS 11 src_7_9 (JM 15 src_7_24 (JM 27 src_7_37 (JM 49 src_7_80 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 938 src_7_288 (L0 lb1 lb1_ok 184000 75000 Leaves.lf_33_15_7)))))))))))
private theorem b2_1 : T 34 34 15 1 0 := JAF 126 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_34_15_1)
private theorem b2_2 : T 34 34 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 154 src_2_50 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_34_15_2))))))
private theorem b2_3 : T 34 34 15 3 0 := JO 35 (JM 36 src_3_19 (JM 49 src_3_23 (JM 188 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_34_15_3))))
private theorem b2_4 : T 34 34 15 4 0 := JO 27 (JM 29 src_4_29 (JM 31 src_4_34 (JM 62 src_4_44 (JM 230 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_34_15_4)))))
private theorem b2_5 : T 34 34 15 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 37 src_5_35 (JM 108 src_5_95 (JM 306 src_5_141 (L0 lb0 lb0_ok 231000 28000 Leaves.lf_34_15_5))))))
private theorem b2_6 : T 34 34 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 404 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_34_15_6))))))))))
private theorem b2_7 : T 34 34 15 7 0 := JA 0 (JS 11 src_7_9 (JM 15 src_7_24 (JM 23 src_7_37 (JM 33 src_7_66 (JM 49 src_7_137 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 596 src_7_286 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_34_15_7))))))))))))
private theorem b3_1 : T 35 35 15 1 0 := JAF 114 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_35_15_1)
private theorem b3_2 : T 35 35 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 136 src_2_50 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_35_15_2))))))
private theorem b3_3 : T 35 35 15 3 0 := JO 35 (JM 36 src_3_19 (JM 37 src_3_23 (JM 49 src_3_24 (JM 168 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_3)))))
private theorem b3_4 : T 35 35 15 4 0 := JO 27 (JM 29 src_4_29 (JM 30 src_4_34 (JM 49 src_4_38 (JM 194 src_4_86 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_4)))))
private theorem b3_5 : T 35 35 15 5 0 := JO 19 (JM 23 src_5_27 (JM 30 src_5_35 (JM 74 src_5_51 (JM 244 src_5_130 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_5)))))
private theorem b3_6 : T 35 35 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 316 src_6_234 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_35_15_6)))))))))
private theorem b3_7 : T 35 35 15 7 0 := JA 0 (JS 11 src_7_9 (JM 15 src_7_24 (JM 19 src_7_37 (JM 23 src_7_52 (JM 30 src_7_66 (JM 39 src_7_106 (JM 49 src_7_185 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 414 src_7_286 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_35_15_7))))))))))))))
private theorem b4_1 : T 36 36 15 1 0 := JAF 106 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_36_15_1)
private theorem b4_2 : T 36 36 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 124 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_36_15_2)))))))
private theorem b4_3 : T 36 36 15 3 0 := JO 36 (JM 37 src_3_23 (JM 49 src_3_24 (JM 148 src_3_40 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_36_15_3))))
private theorem b4_4 : T 36 36 15 4 0 := JO 29 (JM 30 src_4_34 (JM 45 src_4_38 (JM 170 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_36_15_4))))
private theorem b4_5 : T 36 36 15 5 0 := JO 19 (JM 23 src_5_27 (JM 32 src_5_35 (JM 74 src_5_65 (JM 202 src_5_130 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_36_15_5)))))
private theorem b4_6 : T 36 36 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 27 src_6_37 (JM 41 src_6_55 (JM 74 src_6_159 (JM 139 src_6_196 (JM 256 src_6_220 (L0 lb0 lb0_ok 231000 28000 Leaves.lf_36_15_6)))))))))
private theorem b5_1 : T 37 37 15 1 0 := JAF 98 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_37_15_1)
private theorem b5_2 : T 37 37 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 112 src_2_50 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_37_15_2)))))))
private theorem b5_3 : T 37 37 15 3 0 := JO 36 (JS 37 src_3_23 (JM 45 src_3_24 (JM 132 src_3_38 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_37_15_3))))
private theorem b5_4 : T 37 37 15 4 0 := JO 29 (JM 31 src_4_34 (JM 45 src_4_44 (JM 152 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_4))))
private theorem b5_5 : T 37 37 15 5 0 := JO 19 (JM 23 src_5_27 (JM 29 src_5_35 (JM 62 src_5_47 (JM 174 src_5_128 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_5)))))
private theorem b5_6 : T 37 37 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 139 src_6_196 (JM 210 src_6_220 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_6))))))))))
private theorem b6_1 : T 38 38 15 1 0 := JAF 92 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_38_15_1)
private theorem b6_2 : T 38 38 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 104 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_38_15_2)))))))
private theorem b6_3 : T 38 38 15 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 45 src_3_30 (JM 120 src_3_38 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_38_15_3)))))
private theorem b6_4 : T 38 38 15 4 0 := JO 29 (JM 30 src_4_34 (JM 32 src_4_38 (JM 45 src_4_50 (JM 138 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_4)))))
private theorem b6_5 : T 38 38 15 5 0 := JO 19 (JM 23 src_5_27 (JM 29 src_5_35 (JM 62 src_5_47 (JM 154 src_5_128 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_5)))))
private theorem b6_6 : T 38 38 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 139 src_6_196 (JM 178 src_6_220 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_6))))))))))
private theorem b7_1 : T 39 39 15 1 0 := JAF 88 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_39_15_1)
private theorem b7_2 : T 39 39 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 98 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_39_15_2)))))))
private theorem b7_3 : T 39 39 15 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 45 src_3_30 (JM 110 src_3_38 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_39_15_3)))))
private theorem b7_4 : T 39 39 15 4 0 := JO 30 (JM 32 src_4_38 (JM 45 src_4_50 (JM 126 src_4_84 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_39_15_4))))
private theorem b7_5 : T 39 39 15 5 0 := JO 19 (JM 23 src_5_27 (JM 27 src_5_35 (JM 49 src_5_41 (JM 138 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_39_15_5)))))
private theorem b7_6 : T 39 39 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 108 src_6_196 (JM 154 src_6_211 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_39_15_6))))))))))
private theorem b8_1 : T 40 40 15 1 0 := JAF 84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_1)
private theorem b8_2 : T 40 40 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 92 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_2)))))))
private theorem b8_3 : T 40 40 15 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 45 src_3_30 (JM 102 src_3_38 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_3)))))
private theorem b8_4 : T 40 40 15 4 0 := JO 30 (JM 31 src_4_38 (JM 32 src_4_44 (JM 41 src_4_50 (JM 114 src_4_78 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_40_15_4)))))
private theorem b8_5 : T 40 40 15 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 45 src_5_41 (JM 124 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_40_15_5)))))
private theorem b8_6 : T 40 40 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 136 src_6_196 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_40_15_6)))))))))
private theorem b9_1 : T 41 41 16 1 0 := JAF 84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_1)
private theorem b9_2 : T 41 41 16 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 92 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_2)))))))
private theorem b9_3 : T 41 41 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 49 src_3_30 (JM 102 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_3)))))
private theorem b9_4 : T 41 41 16 4 0 := JO 30 (JS 31 src_4_38 (JM 33 src_4_44 (JM 45 src_4_53 (JM 114 src_4_84 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_41_16_4)))))
private theorem b9_5 : T 41 41 16 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 49 src_5_41 (JM 124 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_41_16_5)))))
private theorem b9_6 : T 41 41 16 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JS 19 src_6_27 (JM 23 src_6_37 (JM 30 src_6_46 (JM 45 src_6_74 (JM 74 src_6_174 (JM 134 src_6_196 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_41_16_6)))))))))
private theorem b10_1 : T 42 42 16 1 0 := JAF 80 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_42_16_1)
private theorem b10_2 : T 42 42 16 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 86 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_42_16_2)))))))
private theorem b10_3 : T 42 42 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JM 49 src_3_31 (JM 94 src_3_40 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_42_16_3))))))
private theorem b10_4 : T 42 42 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JM 34 src_4_51 (JM 45 src_4_60 (JM 104 src_4_84 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_42_16_4))))))
private theorem b10_5 : T 42 42 16 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 29 src_5_41 (JM 49 src_5_47 (JM 114 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_42_16_5))))))
private theorem b11_1 : T 43 43 16 1 0 := JAF 78 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_1)
private theorem b11_2 : T 43 43 16 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 82 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_2)))))))
private theorem b11_3 : T 43 43 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JM 49 src_3_31 (JM 90 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_3))))))
private theorem b11_4 : T 43 43 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JM 45 src_4_60 (JM 98 src_4_84 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_43_16_4)))))))
private theorem b11_5 : T 43 43 16 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 29 src_5_41 (JM 45 src_5_47 (JM 106 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_43_16_5))))))
private theorem b12_1 : T 44 45 16 1 0 := JAF 76 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_1)
private theorem b12_2 : T 44 45 16 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 78 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_2)))))))
private theorem b12_3 : T 44 45 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JM 49 src_3_38 (JM 84 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_3)))))))
private theorem b12_4 : T 44 45 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JM 45 src_4_69 (JM 92 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_4))))))))
private theorem b12_5 : T 44 45 16 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JM 30 src_5_41 (JM 45 src_5_51 (JM 98 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_44_16_5))))))
private theorem b13_1 : T 46 47 17 1 0 := JAF 72 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_1)
private theorem b13_2 : T 46 47 17 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 76 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_2)))))))
private theorem b13_3 : T 46 47 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 80 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_3)))))))
private theorem b13_4 : T 46 47 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JM 45 src_4_71 (JM 86 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_4))))))))
private theorem b13_5 : T 46 47 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JM 34 src_5_47 (JM 49 src_5_77 (JM 92 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_46_17_5)))))))
private theorem b14_1 : T 48 49 17 1 0 := JAF 68 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_48_17_1)
private theorem b14_2 : T 48 49 17 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 70 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_2)))))))
private theorem b14_3 : T 48 49 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 74 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_3))))))))
private theorem b14_4 : T 48 49 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JS 39 src_4_69 (JM 45 src_4_76 (JM 78 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_4)))))))))
private theorem b14_5 : T 48 49 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 30 src_5_41 (JS 32 src_5_51 (JM 33 src_5_65 (JM 37 src_5_70 (JM 49 src_5_97 (JM 80 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_48_17_5)))))))))
private theorem b15_1 : T 50 51 17 1 0 := JAF 64 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_50_17_1)
private theorem b15_2 : T 50 51 17 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (join (PL ⟨50,51,17,2,63,some 66,257329,[src_2_47,src_2_50],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_2)))))))
private theorem b15_3 : T 50 51 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 68 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_3))))))))
private theorem b15_4 : T 50 51 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JS 39 src_4_69 (JM 45 src_4_76 (JM 70 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_4)))))))))
private theorem b15_5 : T 50 51 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JM 35 src_5_80 (JM 36 src_5_85 (JM 39 src_5_92 (JM 49 src_5_103 (JM 72 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_50_17_5)))))))))))))
private theorem b16_1 : T 52 53 18 1 0 := JAF 62 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_52_18_1)
private theorem b16_2 : T 52 53 18 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (join (PL ⟨52,53,18,2,63,some 66,257329,[src_2_47,src_2_50],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_2)))))))
private theorem b16_3 : T 52 53 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 66 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_3))))))))
private theorem b16_4 : T 52 53 18 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JM 49 src_4_84 (JM 68 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_4))))))))))
private theorem b16_5 : T 52 53 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JM 37 src_5_92 (JM 39 src_5_97 (JM 41 src_5_103 (JM 49 src_5_107 (JM 68 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_52_18_5)))))))))))))))
private theorem b17_1 : T 54 55 18 1 0 := JAF 60 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_54_18_1)
private theorem b17_2 : T 54 55 18 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_2))))))
private theorem b17_3 : T 54 55 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_3)))))))
private theorem b17_4 : T 54 55 18 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JM 49 src_4_84 (JM 64 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_4))))))))))
private theorem b17_5 : T 54 55 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JS 37 src_5_92 (JM 39 src_5_97 (JM 45 src_5_103 (JM 62 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_54_18_5))))))))))))))
private theorem b18_1 : T 56 57 18 1 0 := JAF 58 (L0 lb0 lb0_ok 251000 8000 Leaves.lf_56_18_1)
private theorem b18_2 : T 56 57 18 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 60 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_2))))))
private theorem b18_3 : T 56 57 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JS 60 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_3)))))))
private theorem b18_4 : T 56 57 18 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 35 src_4_54 (JS 37 src_4_63 (JS 41 src_4_71 (JS 45 src_4_78 (JS 49 src_4_84 (JM 60 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_4))))))))))
private theorem b18_5 : T 56 57 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JS 37 src_5_92 (JS 39 src_5_97 (JM 41 src_5_103 (JM 45 src_5_107 (JM 54 src_5_114 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_56_18_5)))))))))))))))
private theorem b19_1 : T 58 59 19 1 0 := JAF 56 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_58_19_1)
private theorem b19_2 : T 58 59 19 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 42 src_2_27 (JS 45 src_2_34 (JS 49 src_2_36 (JS 58 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_2)))))))
private theorem b19_3 : T 58 59 19 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JS 58 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_3)))))))
private theorem b19_4 : T 58 59 19 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 35 src_4_60 (JS 37 src_4_63 (JS 41 src_4_71 (JS 45 src_4_78 (JS 49 src_4_84 (JM 58 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_4)))))))))))
private theorem b20_1 : T 60 602 19 1 0 := JAF 54 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_60_19_1)
private theorem b20_2 : T 60 602 19 2 0 := JO 42 (join (PL ⟨60,602,19,2,43,some 45,257329,[src_2_29,src_2_34],.surface⟩) (join (PL ⟨60,602,19,2,46,some 49,257329,[src_2_29,src_2_36],.surface⟩) (join (PL ⟨60,602,19,2,50,some 50,257329,[src_2_29,src_2_41],.surface⟩) (join (PL ⟨60,602,19,2,51,some 56,257329,[src_2_42,src_2_39],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_2)))))
private theorem b20_3 : T 60 602 19 3 0 := JO 38 (join (PL ⟨60,602,19,3,39,some 39,385994,[src_3_25,src_3_24],.surface⟩) (join (PL ⟨60,602,19,3,40,some 42,385994,[src_3_25,src_3_30],.surface⟩) (join (PL ⟨60,602,19,3,43,some 45,385994,[src_3_33,src_3_31],.surface⟩) (join (PL ⟨60,602,19,3,46,some 50,385994,[src_3_33,src_3_38],.surface⟩) (join (PL ⟨60,602,19,3,51,some 56,385994,[src_3_44,src_3_40],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_3))))))
private theorem b20_4 : T 60 602 19 4 0 := JO 33 (join (PL ⟨60,602,19,4,34,some 34,514659,[src_4_46,src_4_54],.surface⟩) (join (PL ⟨60,602,19,4,35,some 36,514659,[src_4_55,src_4_60],.surface⟩) (join (PL ⟨60,602,19,4,37,some 39,514659,[src_4_64,src_4_69],.surface⟩) (join (PL ⟨60,602,19,4,40,some 42,514659,[src_4_72,src_4_76],.surface⟩) (join (PL ⟨60,602,19,4,43,some 45,514659,[src_4_80,src_4_78],.surface⟩) (join (PL ⟨60,602,19,4,46,some 49,514659,[src_4_80,src_4_84],.surface⟩) (join (PL ⟨60,602,19,4,50,some 50,514659,[src_4_80,src_4_86],.surface⟩) (join (PL ⟨60,602,19,4,51,some 54,514659,[src_4_89,src_4_86],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_4)))))))))
theorem catalogue : Catalogue book_13 mWidY_13 mDeg_13 := by
  intro b a hpos hmax
  fin_cases b
  · change a ≤ 7 at hmax; interval_cases a
    · exact b0_1
    · exact b0_2
    · exact b0_3
    · exact b0_4
    · exact b0_5
    · exact b0_6
    · exact b0_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b1_1
    · exact b1_2
    · exact b1_3
    · exact b1_4
    · exact b1_5
    · exact b1_6
    · exact b1_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b2_1
    · exact b2_2
    · exact b2_3
    · exact b2_4
    · exact b2_5
    · exact b2_6
    · exact b2_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b3_1
    · exact b3_2
    · exact b3_3
    · exact b3_4
    · exact b3_5
    · exact b3_6
    · exact b3_7
  · change a ≤ 6 at hmax; interval_cases a
    · exact b4_1
    · exact b4_2
    · exact b4_3
    · exact b4_4
    · exact b4_5
    · exact b4_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b5_1
    · exact b5_2
    · exact b5_3
    · exact b5_4
    · exact b5_5
    · exact b5_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b6_1
    · exact b6_2
    · exact b6_3
    · exact b6_4
    · exact b6_5
    · exact b6_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b7_1
    · exact b7_2
    · exact b7_3
    · exact b7_4
    · exact b7_5
    · exact b7_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b8_1
    · exact b8_2
    · exact b8_3
    · exact b8_4
    · exact b8_5
    · exact b8_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b9_1
    · exact b9_2
    · exact b9_3
    · exact b9_4
    · exact b9_5
    · exact b9_6
  · change a ≤ 5 at hmax; interval_cases a
    · exact b10_1
    · exact b10_2
    · exact b10_3
    · exact b10_4
    · exact b10_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b11_1
    · exact b11_2
    · exact b11_3
    · exact b11_4
    · exact b11_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b12_1
    · exact b12_2
    · exact b12_3
    · exact b12_4
    · exact b12_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b13_1
    · exact b13_2
    · exact b13_3
    · exact b13_4
    · exact b13_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b14_1
    · exact b14_2
    · exact b14_3
    · exact b14_4
    · exact b14_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b15_1
    · exact b15_2
    · exact b15_3
    · exact b15_4
    · exact b15_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b16_1
    · exact b16_2
    · exact b16_3
    · exact b16_4
    · exact b16_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b17_1
    · exact b17_2
    · exact b17_3
    · exact b17_4
    · exact b17_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b18_1
    · exact b18_2
    · exact b18_3
    · exact b18_4
    · exact b18_5
  · change a ≤ 4 at hmax; interval_cases a
    · exact b19_1
    · exact b19_2
    · exact b19_3
    · exact b19_4
  · change a ≤ 4 at hmax; interval_cases a
    · exact b20_1
    · exact b20_2
    · exact b20_3
    · exact b20_4
end Book_13

private theorem small_13 : pricesS2 target book_13 mWidY_13 31 = true := by decide +kernel

theorem count_13 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_13.fee book_13.ordinateCredit book_13.seedCredit mDeg_13 book_13.seedMass mWidY_13)
    (loH : 2388 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2406)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274794853391355137 :=
  count_catalogue Book_13.catalogue small_13 (by decide) F Crt P loH hiH noPole res

def book_14 : Book := ⟨155046654912292423, 10800, 32000000000000, 1450000000000⟩
abbrev mWidY_14 : ℕ := 7199
abbrev mDeg_14 : ℕ := 950

namespace Book_14
private abbrev T := Tail env 2388 2406 target book_14 mWidY_14 mDeg_14
private theorem PL (b : Row env 2388 2406)
    (ok : b.check target book_14 mWidY_14 mDeg_14 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2388 2406 target book_14 mWidY_14 mDeg_14 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2406 2388 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2388) ≤ bk.shape.m * 179623 := by decide) (h7 : bk.shape.J < 131071 - 2406 := by decide)
    (h8 : bk.shape.m * 179623 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179623 := by decide) :
    Done env 2388 2406 target book_14 mWidY_14 mDeg_14 r :=
  power_rect_bank (env := env) (first := 2388) (last := 2406) (target := target) (m := book_14) (mWidY := mWidY_14) (g := mDeg_14) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_14 mWidY_14 mDeg_14 e0 c a s1 = true := by decide +kernel) :
    Done env 2388 2406 target book_14 mWidY_14 mDeg_14 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_14) (mWidY := mWidY_14) (g := mDeg_14) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem JM {e0 e1 c a s0 : ℕ} (s1 : ℕ) (sr : Source env 2388 2406) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.marked⟩ : Row env 2388 2406).check target book_14 mWidY_14 mDeg_14 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.marked⟩ ok wt trivial) tl
private theorem JS {e0 e1 c a s0 : ℕ} (s1 : ℕ) (sr : Source env 2388 2406) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.surface⟩ : Row env 2388 2406).check target book_14 mWidY_14 mDeg_14 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.surface⟩ ok wt trivial) tl
private theorem JA {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.ambient⟩ : Row env 2388 2406).check target book_14 mWidY_14 mDeg_14 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.ambient⟩ ok wt trivial) tl
private theorem JAF {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.affine⟩ : Row env 2388 2406).check target book_14 mWidY_14 mDeg_14 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.affine⟩ ok wt trivial) tl
private theorem JO {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_14 mWidY_14 mDeg_14 e0 c a s1 = true := by decide +kernel) : T e0 e1 c a s0 :=
  join (O2 e0 e1 c a s0 s1 h1 h2 h3 h4 h5) tl
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128665 - 1) loS shS)) 2406 2388 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2388) ≤ bk.shape.m * 179623 := by decide) (h7 : bk.shape.J < 131071 - 2406 := by decide)
    (h8 : bk.shape.m * 179623 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179623 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128665 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b0_1 : T 32 32 14 1 0 := JAF 140 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_32_14_1)
private theorem b0_2 : T 32 32 14 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 178 src_2_50 (L0 lb4 lb4_ok 244000 15000 Leaves.lf_32_14_2))))))
private theorem b0_3 : T 32 32 14 3 0 := JO 34 (JM 35 src_3_18 (JM 49 src_3_19 (JM 220 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_32_14_3))))
private theorem b0_4 : T 32 32 14 4 0 := JO 27 (JM 30 src_4_29 (JM 62 src_4_38 (JM 290 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_32_14_4))))
private theorem b0_5 : T 32 32 14 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 45 src_5_32 (JM 139 src_5_114 (JM 402 src_5_148 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_32_14_5))))))
private theorem b0_6 : T 32 32 14 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 582 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_32_14_6))))))))))
private theorem b0_7 : T 32 32 14 7 0 := JA 0 (JM 11 src_7_9 (JM 27 src_7_24 (JM 49 src_7_80 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 982 src_7_288 (L0 lb1 lb1_ok 184000 75000 Leaves.lf_32_14_7))))))))))
private theorem b1_1 : T 33 33 15 1 0 := JAF 140 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_33_15_1)
private theorem b1_2 : T 33 33 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 178 src_2_50 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_33_15_2))))))
private theorem b1_3 : T 33 33 15 3 0 := JO 35 (JM 36 src_3_19 (JM 49 src_3_23 (JM 218 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_33_15_3))))
private theorem b1_4 : T 33 33 15 4 0 := JO 27 (JM 31 src_4_29 (JM 62 src_4_44 (JM 284 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_33_15_4))))
private theorem b1_5 : T 33 33 15 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 45 src_5_32 (JM 139 src_5_114 (JM 394 src_5_148 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_33_15_5))))))
private theorem b1_6 : T 33 33 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 564 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_33_15_6))))))))))
private theorem b1_7 : T 33 33 15 7 0 := JA 0 (JS 11 src_7_9 (JM 15 src_7_24 (JM 27 src_7_37 (JM 49 src_7_80 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 938 src_7_288 (L0 lb1 lb1_ok 184000 75000 Leaves.lf_33_15_7)))))))))))
private theorem b2_1 : T 34 34 15 1 0 := JAF 126 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_34_15_1)
private theorem b2_2 : T 34 34 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 154 src_2_50 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_34_15_2))))))
private theorem b2_3 : T 34 34 15 3 0 := JO 35 (JM 36 src_3_19 (JM 49 src_3_23 (JM 188 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_34_15_3))))
private theorem b2_4 : T 34 34 15 4 0 := JO 27 (JM 29 src_4_29 (JM 31 src_4_34 (JM 62 src_4_44 (JM 230 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_34_15_4)))))
private theorem b2_5 : T 34 34 15 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 37 src_5_35 (JM 108 src_5_95 (JM 306 src_5_141 (L0 lb0 lb0_ok 231000 28000 Leaves.lf_34_15_5))))))
private theorem b2_6 : T 34 34 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 404 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_34_15_6))))))))))
private theorem b2_7 : T 34 34 15 7 0 := JA 0 (JS 11 src_7_9 (JM 15 src_7_24 (JM 23 src_7_37 (JM 33 src_7_66 (JM 49 src_7_137 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 596 src_7_286 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_34_15_7))))))))))))
private theorem b3_1 : T 35 35 15 1 0 := JAF 114 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_35_15_1)
private theorem b3_2 : T 35 35 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 136 src_2_50 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_35_15_2))))))
private theorem b3_3 : T 35 35 15 3 0 := JO 35 (JM 36 src_3_19 (JM 37 src_3_23 (JM 49 src_3_24 (JM 168 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_3)))))
private theorem b3_4 : T 35 35 15 4 0 := JO 27 (JM 29 src_4_29 (JM 30 src_4_34 (JM 49 src_4_38 (JM 194 src_4_86 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_4)))))
private theorem b3_5 : T 35 35 15 5 0 := JO 19 (JM 23 src_5_27 (JM 30 src_5_35 (JM 74 src_5_51 (JM 244 src_5_130 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_5)))))
private theorem b3_6 : T 35 35 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 316 src_6_234 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_35_15_6)))))))))
private theorem b3_7 : T 35 35 15 7 0 := JA 0 (JS 11 src_7_9 (JM 15 src_7_24 (JM 19 src_7_37 (JM 23 src_7_52 (JM 30 src_7_66 (JM 39 src_7_106 (JM 49 src_7_185 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 414 src_7_286 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_35_15_7))))))))))))))
private theorem b4_1 : T 36 36 15 1 0 := JAF 106 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_36_15_1)
private theorem b4_2 : T 36 36 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 124 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_36_15_2))))))
private theorem b4_3 : T 36 36 15 3 0 := JO 36 (JM 37 src_3_23 (JM 49 src_3_24 (JM 148 src_3_40 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_36_15_3))))
private theorem b4_4 : T 36 36 15 4 0 := JO 29 (JM 30 src_4_34 (JM 45 src_4_38 (JM 170 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_36_15_4))))
private theorem b4_5 : T 36 36 15 5 0 := JO 19 (JM 23 src_5_27 (JM 32 src_5_35 (JM 74 src_5_65 (JM 202 src_5_130 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_36_15_5)))))
private theorem b4_6 : T 36 36 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 27 src_6_37 (JM 41 src_6_55 (JM 74 src_6_159 (JM 139 src_6_196 (JM 256 src_6_220 (L0 lb0 lb0_ok 231000 28000 Leaves.lf_36_15_6)))))))))
private theorem b5_1 : T 37 37 15 1 0 := JAF 98 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_37_15_1)
private theorem b5_2 : T 37 37 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 112 src_2_50 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_37_15_2))))))
private theorem b5_3 : T 37 37 15 3 0 := JO 36 (JS 37 src_3_23 (JM 45 src_3_24 (JM 132 src_3_38 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_37_15_3))))
private theorem b5_4 : T 37 37 15 4 0 := JO 29 (JM 31 src_4_34 (JM 45 src_4_44 (JM 152 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_4))))
private theorem b5_5 : T 37 37 15 5 0 := JO 19 (JM 23 src_5_27 (JM 29 src_5_35 (JM 62 src_5_47 (JM 174 src_5_128 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_5)))))
private theorem b5_6 : T 37 37 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 139 src_6_196 (JM 210 src_6_220 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_6))))))))))
private theorem b6_1 : T 38 38 15 1 0 := JAF 92 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_38_15_1)
private theorem b6_2 : T 38 38 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 104 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_38_15_2))))))
private theorem b6_3 : T 38 38 15 3 0 := JO 36 (JS 37 src_3_23 (JM 39 src_3_24 (JM 45 src_3_30 (JM 120 src_3_38 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_38_15_3)))))
private theorem b6_4 : T 38 38 15 4 0 := JO 29 (JM 30 src_4_34 (JM 32 src_4_38 (JM 45 src_4_50 (JM 138 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_4)))))
private theorem b6_5 : T 38 38 15 5 0 := JO 19 (JM 23 src_5_27 (JM 29 src_5_35 (JM 62 src_5_47 (JM 154 src_5_128 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_5)))))
private theorem b6_6 : T 38 38 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 139 src_6_196 (JM 178 src_6_220 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_6))))))))))
private theorem b7_1 : T 39 39 15 1 0 := JAF 88 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_39_15_1)
private theorem b7_2 : T 39 39 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 98 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_39_15_2))))))
private theorem b7_3 : T 39 39 15 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 45 src_3_30 (JM 110 src_3_38 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_39_15_3)))))
private theorem b7_4 : T 39 39 15 4 0 := JO 30 (JM 32 src_4_38 (JM 45 src_4_50 (JM 126 src_4_84 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_39_15_4))))
private theorem b7_5 : T 39 39 15 5 0 := JO 19 (JM 23 src_5_27 (JM 27 src_5_35 (JM 49 src_5_41 (JM 138 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_39_15_5)))))
private theorem b7_6 : T 39 39 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 108 src_6_196 (JM 154 src_6_211 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_39_15_6))))))))))
private theorem b8_1 : T 40 40 15 1 0 := JAF 84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_1)
private theorem b8_2 : T 40 40 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 92 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_2))))))
private theorem b8_3 : T 40 40 15 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 45 src_3_30 (JM 102 src_3_38 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_3)))))
private theorem b8_4 : T 40 40 15 4 0 := JO 30 (JM 31 src_4_38 (JM 32 src_4_44 (JM 41 src_4_50 (JM 114 src_4_78 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_40_15_4)))))
private theorem b8_5 : T 40 40 15 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 45 src_5_41 (JM 124 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_40_15_5)))))
private theorem b8_6 : T 40 40 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JS 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 136 src_6_196 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_40_15_6)))))))))
private theorem b9_1 : T 41 41 16 1 0 := JAF 84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_1)
private theorem b9_2 : T 41 41 16 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 92 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_2))))))
private theorem b9_3 : T 41 41 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 49 src_3_30 (JM 102 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_3)))))
private theorem b9_4 : T 41 41 16 4 0 := JO 30 (JS 31 src_4_38 (JM 33 src_4_44 (JM 45 src_4_53 (JM 114 src_4_84 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_41_16_4)))))
private theorem b9_5 : T 41 41 16 5 0 := JO 19 (JS 23 src_5_27 (JM 29 src_5_35 (JM 49 src_5_47 (JM 124 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_41_16_5)))))
private theorem b9_6 : T 41 41 16 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JS 19 src_6_27 (JM 23 src_6_37 (JM 30 src_6_46 (JM 45 src_6_74 (JM 74 src_6_174 (JM 134 src_6_196 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_41_16_6)))))))))
private theorem b10_1 : T 42 42 16 1 0 := JAF 80 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_42_16_1)
private theorem b10_2 : T 42 42 16 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 86 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_42_16_2))))))
private theorem b10_3 : T 42 42 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JM 49 src_3_31 (JM 94 src_3_40 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_42_16_3))))))
private theorem b10_4 : T 42 42 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JM 34 src_4_51 (JM 45 src_4_60 (JM 104 src_4_84 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_42_16_4))))))
private theorem b10_5 : T 42 42 16 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 29 src_5_41 (JM 49 src_5_47 (JM 114 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_42_16_5))))))
private theorem b11_1 : T 43 43 16 1 0 := JAF 78 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_1)
private theorem b11_2 : T 43 43 16 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 82 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_2))))))
private theorem b11_3 : T 43 43 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JM 49 src_3_31 (JM 90 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_3))))))
private theorem b11_4 : T 43 43 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JM 45 src_4_60 (JM 98 src_4_84 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_43_16_4)))))))
private theorem b11_5 : T 43 43 16 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 29 src_5_41 (JM 45 src_5_47 (JM 106 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_43_16_5))))))
private theorem b12_1 : T 44 45 16 1 0 := JAF 76 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_1)
private theorem b12_2 : T 44 45 16 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 78 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_2))))))
private theorem b12_3 : T 44 45 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JM 49 src_3_38 (JM 84 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_3)))))))
private theorem b12_4 : T 44 45 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 35 src_4_54 (JM 45 src_4_63 (JM 92 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_4)))))))
private theorem b12_5 : T 44 45 16 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JM 30 src_5_41 (JM 45 src_5_51 (JM 98 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_44_16_5))))))
private theorem b13_1 : T 46 47 17 1 0 := JAF 72 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_1)
private theorem b13_2 : T 46 47 17 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 76 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_2))))))
private theorem b13_3 : T 46 47 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 80 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_3)))))))
private theorem b13_4 : T 46 47 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JM 45 src_4_69 (JM 86 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_4))))))))
private theorem b13_5 : T 46 47 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 30 src_5_41 (JM 34 src_5_51 (JM 49 src_5_77 (JM 92 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_46_17_5)))))))
private theorem b14_1 : T 48 49 17 1 0 := JAF 68 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_48_17_1)
private theorem b14_2 : T 48 49 17 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 70 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_2))))))
private theorem b14_3 : T 48 49 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 74 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_3))))))))
private theorem b14_4 : T 48 49 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JS 39 src_4_69 (JM 45 src_4_76 (JM 78 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_4)))))))))
private theorem b14_5 : T 48 49 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JM 33 src_5_65 (JM 37 src_5_70 (JM 49 src_5_97 (JM 80 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_48_17_5))))))))))
private theorem b15_1 : T 50 51 17 1 0 := JAF 64 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_50_17_1)
private theorem b15_2 : T 50 51 17 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (join (PL ⟨50,51,17,2,63,some 66,257329,[src_2_47,src_2_50],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_2))))))
private theorem b15_3 : T 50 51 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 68 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_3))))))))
private theorem b15_4 : T 50 51 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JS 39 src_4_69 (JM 45 src_4_76 (JM 70 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_4)))))))))
private theorem b15_5 : T 50 51 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JM 35 src_5_80 (JM 36 src_5_85 (JM 39 src_5_92 (JM 49 src_5_103 (JM 72 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_50_17_5)))))))))))))
private theorem b16_1 : T 52 53 18 1 0 := JAF 62 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_52_18_1)
private theorem b16_2 : T 52 53 18 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (join (PL ⟨52,53,18,2,63,some 66,257329,[src_2_47,src_2_50],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_2))))))
private theorem b16_3 : T 52 53 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 66 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_3))))))))
private theorem b16_4 : T 52 53 18 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JM 49 src_4_84 (JM 68 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_4))))))))))
private theorem b16_5 : T 52 53 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JM 37 src_5_92 (JM 39 src_5_97 (JM 41 src_5_103 (JM 49 src_5_107 (JM 68 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_52_18_5)))))))))))))))
private theorem b17_1 : T 54 55 18 1 0 := JAF 60 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_54_18_1)
private theorem b17_2 : T 54 55 18 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_2)))))
private theorem b17_3 : T 54 55 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_3)))))))
private theorem b17_4 : T 54 55 18 4 0 := JO 31 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JM 49 src_4_84 (JM 64 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_4)))))))))
private theorem b17_5 : T 54 55 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JS 37 src_5_92 (JM 39 src_5_97 (JM 45 src_5_103 (JM 62 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_54_18_5))))))))))))))
private theorem b18_1 : T 56 57 18 1 0 := JAF 58 (L0 lb0 lb0_ok 251000 8000 Leaves.lf_56_18_1)
private theorem b18_2 : T 56 57 18 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 60 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_2))))
private theorem b18_3 : T 56 57 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JS 60 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_3)))))))
private theorem b18_4 : T 56 57 18 4 0 := JO 31 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JS 49 src_4_84 (JM 60 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_4)))))))))
private theorem b18_5 : T 56 57 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JS 37 src_5_92 (JS 39 src_5_97 (JM 41 src_5_103 (JM 45 src_5_107 (JM 54 src_5_114 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_56_18_5)))))))))))))))
private theorem b19_1 : T 58 59 19 1 0 := JAF 56 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_58_19_1)
private theorem b19_2 : T 58 59 19 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 58 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_2))))
private theorem b19_3 : T 58 59 19 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JS 58 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_3)))))))
private theorem b19_4 : T 58 59 19 4 0 := JO 31 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JS 49 src_4_84 (JM 58 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_4)))))))))
private theorem b20_1 : T 60 950 19 1 0 := JAF 54 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_60_19_1)
private theorem b20_2 : T 60 950 19 2 0 := JO 42 (join (PL ⟨60,950,19,2,43,some 45,257329,[src_2_29,src_2_34],.surface⟩) (join (PL ⟨60,950,19,2,46,some 50,257329,[src_2_29,src_2_36],.surface⟩) (join (PL ⟨60,950,19,2,51,some 56,257329,[src_2_42,src_2_39],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_2))))
private theorem b20_3 : T 60 950 19 3 0 := JO 39 (join (PL ⟨60,950,19,3,40,some 42,385994,[src_3_25,src_3_30],.surface⟩) (join (PL ⟨60,950,19,3,43,some 45,385994,[src_3_33,src_3_31],.surface⟩) (join (PL ⟨60,950,19,3,46,some 50,385994,[src_3_33,src_3_38],.surface⟩) (join (PL ⟨60,950,19,3,51,some 56,385994,[src_3_44,src_3_40],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_3)))))
private theorem b20_4 : T 60 950 19 4 0 := JO 32 (join (PL ⟨60,950,19,4,33,some 33,514659,[src_4_46,src_4_51],.surface⟩) (join (PL ⟨60,950,19,4,34,some 34,514659,[src_4_46,src_4_54],.surface⟩) (join (PL ⟨60,950,19,4,35,some 36,514659,[src_4_55,src_4_60],.surface⟩) (join (PL ⟨60,950,19,4,37,some 39,514659,[src_4_64,src_4_69],.surface⟩) (join (PL ⟨60,950,19,4,40,some 42,514659,[src_4_72,src_4_76],.surface⟩) (join (PL ⟨60,950,19,4,43,some 45,514659,[src_4_80,src_4_78],.surface⟩) (join (PL ⟨60,950,19,4,46,some 49,514659,[src_4_80,src_4_84],.surface⟩) (join (PL ⟨60,950,19,4,50,some 50,514659,[src_4_80,src_4_86],.surface⟩) (join (PL ⟨60,950,19,4,51,some 54,514659,[src_4_89,src_4_86],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_4))))))))))
theorem catalogue : Catalogue book_14 mWidY_14 mDeg_14 := by
  intro b a hpos hmax
  fin_cases b
  · change a ≤ 7 at hmax; interval_cases a
    · exact b0_1
    · exact b0_2
    · exact b0_3
    · exact b0_4
    · exact b0_5
    · exact b0_6
    · exact b0_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b1_1
    · exact b1_2
    · exact b1_3
    · exact b1_4
    · exact b1_5
    · exact b1_6
    · exact b1_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b2_1
    · exact b2_2
    · exact b2_3
    · exact b2_4
    · exact b2_5
    · exact b2_6
    · exact b2_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b3_1
    · exact b3_2
    · exact b3_3
    · exact b3_4
    · exact b3_5
    · exact b3_6
    · exact b3_7
  · change a ≤ 6 at hmax; interval_cases a
    · exact b4_1
    · exact b4_2
    · exact b4_3
    · exact b4_4
    · exact b4_5
    · exact b4_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b5_1
    · exact b5_2
    · exact b5_3
    · exact b5_4
    · exact b5_5
    · exact b5_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b6_1
    · exact b6_2
    · exact b6_3
    · exact b6_4
    · exact b6_5
    · exact b6_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b7_1
    · exact b7_2
    · exact b7_3
    · exact b7_4
    · exact b7_5
    · exact b7_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b8_1
    · exact b8_2
    · exact b8_3
    · exact b8_4
    · exact b8_5
    · exact b8_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b9_1
    · exact b9_2
    · exact b9_3
    · exact b9_4
    · exact b9_5
    · exact b9_6
  · change a ≤ 5 at hmax; interval_cases a
    · exact b10_1
    · exact b10_2
    · exact b10_3
    · exact b10_4
    · exact b10_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b11_1
    · exact b11_2
    · exact b11_3
    · exact b11_4
    · exact b11_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b12_1
    · exact b12_2
    · exact b12_3
    · exact b12_4
    · exact b12_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b13_1
    · exact b13_2
    · exact b13_3
    · exact b13_4
    · exact b13_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b14_1
    · exact b14_2
    · exact b14_3
    · exact b14_4
    · exact b14_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b15_1
    · exact b15_2
    · exact b15_3
    · exact b15_4
    · exact b15_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b16_1
    · exact b16_2
    · exact b16_3
    · exact b16_4
    · exact b16_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b17_1
    · exact b17_2
    · exact b17_3
    · exact b17_4
    · exact b17_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b18_1
    · exact b18_2
    · exact b18_3
    · exact b18_4
    · exact b18_5
  · change a ≤ 4 at hmax; interval_cases a
    · exact b19_1
    · exact b19_2
    · exact b19_3
    · exact b19_4
  · change a ≤ 4 at hmax; interval_cases a
    · exact b20_1
    · exact b20_2
    · exact b20_3
    · exact b20_4
end Book_14

private theorem small_14 : pricesS2 target book_14 mWidY_14 31 = true := by decide +kernel

theorem count_14 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_14.fee book_14.ordinateCredit book_14.seedCredit mDeg_14 book_14.seedMass mWidY_14)
    (loH : 2388 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2406)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274794853391355137 :=
  count_catalogue Book_14.catalogue small_14 (by decide) F Crt P loH hiH noPole res

def book_15 : Book := ⟨147354824920796207, 15200, 35615435506000, 1308103146430⟩
abbrev mWidY_15 : ℕ := 7600
abbrev mDeg_15 : ℕ := 950

namespace Book_15
private abbrev T := Tail env 2388 2406 target book_15 mWidY_15 mDeg_15
private theorem PL (b : Row env 2388 2406)
    (ok : b.check target book_15 mWidY_15 mDeg_15 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2388 2406 target book_15 mWidY_15 mDeg_15 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2406 2388 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2388) ≤ bk.shape.m * 179623 := by decide) (h7 : bk.shape.J < 131071 - 2406 := by decide)
    (h8 : bk.shape.m * 179623 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179623 := by decide) :
    Done env 2388 2406 target book_15 mWidY_15 mDeg_15 r :=
  power_rect_bank (env := env) (first := 2388) (last := 2406) (target := target) (m := book_15) (mWidY := mWidY_15) (g := mDeg_15) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_15 mWidY_15 mDeg_15 e0 c a s1 = true := by decide +kernel) :
    Done env 2388 2406 target book_15 mWidY_15 mDeg_15 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_15) (mWidY := mWidY_15) (g := mDeg_15) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem JM {e0 e1 c a s0 : ℕ} (s1 : ℕ) (sr : Source env 2388 2406) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.marked⟩ : Row env 2388 2406).check target book_15 mWidY_15 mDeg_15 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.marked⟩ ok wt trivial) tl
private theorem JS {e0 e1 c a s0 : ℕ} (s1 : ℕ) (sr : Source env 2388 2406) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.surface⟩ : Row env 2388 2406).check target book_15 mWidY_15 mDeg_15 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.surface⟩ ok wt trivial) tl
private theorem JA {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.ambient⟩ : Row env 2388 2406).check target book_15 mWidY_15 mDeg_15 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.ambient⟩ ok wt trivial) tl
private theorem JAF {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.affine⟩ : Row env 2388 2406).check target book_15 mWidY_15 mDeg_15 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.affine⟩ ok wt trivial) tl
private theorem JO {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_15 mWidY_15 mDeg_15 e0 c a s1 = true := by decide +kernel) : T e0 e1 c a s0 :=
  join (O2 e0 e1 c a s0 s1 h1 h2 h3 h4 h5) tl
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128665 - 1) loS shS)) 2406 2388 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2388) ≤ bk.shape.m * 179623 := by decide) (h7 : bk.shape.J < 131071 - 2406 := by decide)
    (h8 : bk.shape.m * 179623 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179623 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128665 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b0_1 : T 32 32 14 1 0 := JAF 140 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_32_14_1)
private theorem b0_2 : T 32 32 14 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 178 src_2_50 (L0 lb4 lb4_ok 244000 15000 Leaves.lf_32_14_2)))))
private theorem b0_3 : T 32 32 14 3 0 := JO 34 (JM 35 src_3_18 (JM 49 src_3_19 (JM 220 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_32_14_3))))
private theorem b0_4 : T 32 32 14 4 0 := JO 27 (JM 30 src_4_29 (JM 62 src_4_38 (JM 290 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_32_14_4))))
private theorem b0_5 : T 32 32 14 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 45 src_5_32 (JM 139 src_5_114 (JM 402 src_5_148 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_32_14_5))))))
private theorem b0_6 : T 32 32 14 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 582 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_32_14_6))))))))))
private theorem b0_7 : T 32 32 14 7 0 := JA 0 (JM 11 src_7_9 (JM 27 src_7_24 (JM 49 src_7_80 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 982 src_7_288 (L0 lb1 lb1_ok 184000 75000 Leaves.lf_32_14_7))))))))))
private theorem b1_1 : T 33 33 15 1 0 := JAF 140 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_33_15_1)
private theorem b1_2 : T 33 33 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 178 src_2_50 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_33_15_2)))))
private theorem b1_3 : T 33 33 15 3 0 := JO 35 (JM 36 src_3_19 (JM 49 src_3_23 (JM 218 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_33_15_3))))
private theorem b1_4 : T 33 33 15 4 0 := JO 27 (JM 31 src_4_29 (JM 62 src_4_44 (JM 284 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_33_15_4))))
private theorem b1_5 : T 33 33 15 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 45 src_5_32 (JM 139 src_5_114 (JM 394 src_5_148 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_33_15_5))))))
private theorem b1_6 : T 33 33 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 564 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_33_15_6))))))))))
private theorem b1_7 : T 33 33 15 7 0 := JA 0 (JS 11 src_7_9 (JM 27 src_7_24 (JM 49 src_7_80 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 938 src_7_288 (L0 lb1 lb1_ok 184000 75000 Leaves.lf_33_15_7))))))))))
private theorem b2_1 : T 34 34 15 1 0 := JAF 126 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_34_15_1)
private theorem b2_2 : T 34 34 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 154 src_2_50 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_34_15_2)))))
private theorem b2_3 : T 34 34 15 3 0 := JO 35 (JM 36 src_3_19 (JM 49 src_3_23 (JM 188 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_34_15_3))))
private theorem b2_4 : T 34 34 15 4 0 := JO 27 (JM 29 src_4_29 (JM 31 src_4_34 (JM 62 src_4_44 (JM 230 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_34_15_4)))))
private theorem b2_5 : T 34 34 15 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 37 src_5_35 (JM 108 src_5_95 (JM 306 src_5_141 (L0 lb0 lb0_ok 231000 28000 Leaves.lf_34_15_5))))))
private theorem b2_6 : T 34 34 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 404 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_34_15_6))))))))))
private theorem b2_7 : T 34 34 15 7 0 := JA 0 (JS 11 src_7_9 (JM 15 src_7_24 (JM 23 src_7_37 (JM 33 src_7_66 (JM 49 src_7_137 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 596 src_7_286 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_34_15_7))))))))))))
private theorem b3_1 : T 35 35 15 1 0 := JAF 114 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_35_15_1)
private theorem b3_2 : T 35 35 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 136 src_2_50 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_35_15_2)))))
private theorem b3_3 : T 35 35 15 3 0 := JO 35 (JM 36 src_3_19 (JM 37 src_3_23 (JM 49 src_3_24 (JM 168 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_3)))))
private theorem b3_4 : T 35 35 15 4 0 := JO 27 (JM 29 src_4_29 (JM 30 src_4_34 (JM 49 src_4_38 (JM 194 src_4_86 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_4)))))
private theorem b3_5 : T 35 35 15 5 0 := JO 19 (JM 23 src_5_27 (JM 30 src_5_35 (JM 74 src_5_51 (JM 244 src_5_130 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_5)))))
private theorem b3_6 : T 35 35 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 316 src_6_234 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_35_15_6)))))))))
private theorem b3_7 : T 35 35 15 7 0 := JA 0 (JS 11 src_7_9 (JM 15 src_7_24 (JM 19 src_7_37 (JM 23 src_7_52 (JM 30 src_7_66 (JM 39 src_7_106 (JM 49 src_7_185 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 414 src_7_286 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_35_15_7))))))))))))))
private theorem b4_1 : T 36 36 15 1 0 := JAF 106 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_36_15_1)
private theorem b4_2 : T 36 36 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 124 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_36_15_2)))))
private theorem b4_3 : T 36 36 15 3 0 := JO 36 (JM 37 src_3_23 (JM 49 src_3_24 (JM 148 src_3_40 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_36_15_3))))
private theorem b4_4 : T 36 36 15 4 0 := JO 29 (JM 30 src_4_34 (JM 45 src_4_38 (JM 170 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_36_15_4))))
private theorem b4_5 : T 36 36 15 5 0 := JO 19 (JM 23 src_5_27 (JM 32 src_5_35 (JM 74 src_5_65 (JM 202 src_5_130 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_36_15_5)))))
private theorem b4_6 : T 36 36 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 27 src_6_37 (JM 41 src_6_55 (JM 74 src_6_159 (JM 139 src_6_196 (JM 256 src_6_220 (L0 lb0 lb0_ok 231000 28000 Leaves.lf_36_15_6)))))))))
private theorem b5_1 : T 37 37 15 1 0 := JAF 98 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_37_15_1)
private theorem b5_2 : T 37 37 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 112 src_2_50 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_37_15_2))))))
private theorem b5_3 : T 37 37 15 3 0 := JO 36 (JM 37 src_3_23 (JM 45 src_3_24 (JM 132 src_3_38 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_37_15_3))))
private theorem b5_4 : T 37 37 15 4 0 := JO 29 (JM 31 src_4_34 (JM 45 src_4_44 (JM 152 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_4))))
private theorem b5_5 : T 37 37 15 5 0 := JO 19 (JM 23 src_5_27 (JM 29 src_5_35 (JM 62 src_5_47 (JM 174 src_5_128 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_5)))))
private theorem b5_6 : T 37 37 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 139 src_6_196 (JM 210 src_6_220 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_6))))))))))
private theorem b6_1 : T 38 38 15 1 0 := JAF 92 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_38_15_1)
private theorem b6_2 : T 38 38 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 104 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_38_15_2))))))
private theorem b6_3 : T 38 38 15 3 0 := JO 36 (JS 37 src_3_23 (JM 39 src_3_24 (JM 45 src_3_30 (JM 120 src_3_38 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_38_15_3)))))
private theorem b6_4 : T 38 38 15 4 0 := JO 29 (JM 30 src_4_34 (JM 32 src_4_38 (JM 45 src_4_50 (JM 138 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_4)))))
private theorem b6_5 : T 38 38 15 5 0 := JO 19 (JM 23 src_5_27 (JM 29 src_5_35 (JM 62 src_5_47 (JM 154 src_5_128 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_5)))))
private theorem b6_6 : T 38 38 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 139 src_6_196 (JM 178 src_6_220 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_6))))))))))
private theorem b7_1 : T 39 39 15 1 0 := JAF 88 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_39_15_1)
private theorem b7_2 : T 39 39 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 98 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_39_15_2))))))
private theorem b7_3 : T 39 39 15 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 45 src_3_30 (JM 110 src_3_38 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_39_15_3)))))
private theorem b7_4 : T 39 39 15 4 0 := JO 30 (JM 32 src_4_38 (JM 45 src_4_50 (JM 126 src_4_84 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_39_15_4))))
private theorem b7_5 : T 39 39 15 5 0 := JO 19 (JM 23 src_5_27 (JM 27 src_5_35 (JM 49 src_5_41 (JM 138 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_39_15_5)))))
private theorem b7_6 : T 39 39 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 108 src_6_196 (JM 154 src_6_211 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_39_15_6))))))))))
private theorem b8_1 : T 40 40 15 1 0 := JAF 84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_1)
private theorem b8_2 : T 40 40 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 92 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_2))))))
private theorem b8_3 : T 40 40 15 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 45 src_3_30 (JM 102 src_3_38 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_3)))))
private theorem b8_4 : T 40 40 15 4 0 := JO 30 (JM 31 src_4_38 (JM 32 src_4_44 (JM 41 src_4_50 (JM 114 src_4_78 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_40_15_4)))))
private theorem b8_5 : T 40 40 15 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 45 src_5_41 (JM 124 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_40_15_5)))))
private theorem b8_6 : T 40 40 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 136 src_6_196 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_40_15_6)))))))))
private theorem b9_1 : T 41 41 16 1 0 := JAF 84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_1)
private theorem b9_2 : T 41 41 16 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 92 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_2))))))
private theorem b9_3 : T 41 41 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 49 src_3_30 (JM 102 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_3)))))
private theorem b9_4 : T 41 41 16 4 0 := JO 30 (JS 31 src_4_38 (JM 33 src_4_44 (JM 45 src_4_53 (JM 114 src_4_84 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_41_16_4)))))
private theorem b9_5 : T 41 41 16 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 49 src_5_41 (JM 124 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_41_16_5)))))
private theorem b9_6 : T 41 41 16 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JS 19 src_6_27 (JM 23 src_6_37 (JM 30 src_6_46 (JM 45 src_6_74 (JM 74 src_6_174 (JM 134 src_6_196 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_41_16_6)))))))))
private theorem b10_1 : T 42 42 16 1 0 := JAF 80 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_42_16_1)
private theorem b10_2 : T 42 42 16 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 86 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_42_16_2)))))
private theorem b10_3 : T 42 42 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JM 49 src_3_31 (JM 94 src_3_40 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_42_16_3))))))
private theorem b10_4 : T 42 42 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JM 33 src_4_51 (JM 41 src_4_54 (JM 104 src_4_78 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_42_16_4))))))
private theorem b10_5 : T 42 42 16 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 29 src_5_41 (JM 49 src_5_47 (JM 114 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_42_16_5))))))
private theorem b11_1 : T 43 43 16 1 0 := JAF 78 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_1)
private theorem b11_2 : T 43 43 16 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 82 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_2)))))
private theorem b11_3 : T 43 43 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JM 49 src_3_31 (JM 90 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_3))))))
private theorem b11_4 : T 43 43 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JM 34 src_4_54 (JM 45 src_4_60 (JM 98 src_4_84 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_43_16_4)))))))
private theorem b11_5 : T 43 43 16 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 29 src_5_41 (JM 45 src_5_47 (JM 106 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_43_16_5))))))
private theorem b12_1 : T 44 45 16 1 0 := JAF 76 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_1)
private theorem b12_2 : T 44 45 16 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 78 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_2)))))
private theorem b12_3 : T 44 45 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JM 49 src_3_38 (JM 84 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_3)))))))
private theorem b12_4 : T 44 45 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 35 src_4_54 (JM 45 src_4_63 (JM 92 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_4)))))))
private theorem b12_5 : T 44 45 16 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JM 30 src_5_41 (JM 45 src_5_51 (JM 98 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_44_16_5))))))
private theorem b13_1 : T 46 47 17 1 0 := JAF 72 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_1)
private theorem b13_2 : T 46 47 17 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 76 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_2)))))
private theorem b13_3 : T 46 47 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 80 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_3)))))))
private theorem b13_4 : T 46 47 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JM 45 src_4_69 (JM 86 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_4))))))))
private theorem b13_5 : T 46 47 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JM 34 src_5_47 (JM 49 src_5_77 (JM 92 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_46_17_5)))))))
private theorem b14_1 : T 48 49 17 1 0 := JAF 68 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_48_17_1)
private theorem b14_2 : T 48 49 17 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 70 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_2)))))
private theorem b14_3 : T 48 49 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 74 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_3))))))))
private theorem b14_4 : T 48 49 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JS 39 src_4_69 (JM 45 src_4_76 (JM 78 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_4)))))))))
private theorem b14_5 : T 48 49 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 30 src_5_41 (JS 32 src_5_51 (JM 33 src_5_65 (JM 37 src_5_70 (JM 49 src_5_97 (JM 80 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_48_17_5)))))))))
private theorem b15_1 : T 50 51 17 1 0 := JAF 64 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_50_17_1)
private theorem b15_2 : T 50 51 17 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (join (PL ⟨50,51,17,2,63,some 66,257329,[src_2_47,src_2_50],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_2)))))
private theorem b15_3 : T 50 51 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 68 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_3))))))))
private theorem b15_4 : T 50 51 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JS 39 src_4_69 (JM 45 src_4_76 (JM 70 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_4)))))))))
private theorem b15_5 : T 50 51 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JM 35 src_5_80 (JM 36 src_5_85 (JM 39 src_5_92 (JM 49 src_5_103 (JM 72 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_50_17_5)))))))))))))
private theorem b16_1 : T 52 53 18 1 0 := JAF 62 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_52_18_1)
private theorem b16_2 : T 52 53 18 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (join (PL ⟨52,53,18,2,63,some 66,257329,[src_2_47,src_2_50],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_2)))))
private theorem b16_3 : T 52 53 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 66 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_3))))))))
private theorem b16_4 : T 52 53 18 4 0 := JO 31 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JM 49 src_4_84 (JM 68 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_4)))))))))
private theorem b16_5 : T 52 53 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JM 37 src_5_92 (JM 39 src_5_97 (JM 41 src_5_103 (JM 49 src_5_107 (JM 68 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_52_18_5)))))))))))))))
private theorem b17_1 : T 54 55 18 1 0 := JAF 60 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_54_18_1)
private theorem b17_2 : T 54 55 18 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_2))))
private theorem b17_3 : T 54 55 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_3)))))))
private theorem b17_4 : T 54 55 18 4 0 := JO 31 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JM 49 src_4_84 (JM 64 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_4)))))))))
private theorem b17_5 : T 54 55 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JS 37 src_5_92 (JM 39 src_5_97 (JM 45 src_5_103 (JM 62 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_54_18_5))))))))))))))
private theorem b18_1 : T 56 57 18 1 0 := JAF 58 (L0 lb0 lb0_ok 251000 8000 Leaves.lf_56_18_1)
private theorem b18_2 : T 56 57 18 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 60 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_2))))
private theorem b18_3 : T 56 57 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JS 60 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_3)))))))
private theorem b18_4 : T 56 57 18 4 0 := JO 31 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JS 49 src_4_84 (JM 60 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_4)))))))))
private theorem b18_5 : T 56 57 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JS 37 src_5_92 (JS 39 src_5_97 (JM 41 src_5_103 (JM 45 src_5_107 (JM 54 src_5_114 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_56_18_5)))))))))))))))
private theorem b19_1 : T 58 59 19 1 0 := JAF 56 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_58_19_1)
private theorem b19_2 : T 58 59 19 2 0 := JO 41 (JS 42 src_2_27 (JS 45 src_2_34 (JS 49 src_2_36 (JS 58 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_2)))))
private theorem b19_3 : T 58 59 19 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JS 58 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_3)))))))
private theorem b19_4 : T 58 59 19 4 0 := JO 31 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JS 49 src_4_84 (JM 58 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_4)))))))))
private theorem b20_1 : T 60 950 19 1 0 := JAF 54 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_60_19_1)
private theorem b20_2 : T 60 950 19 2 0 := JO 42 (join (PL ⟨60,950,19,2,43,some 45,257329,[src_2_29,src_2_34],.surface⟩) (join (PL ⟨60,950,19,2,46,some 50,257329,[src_2_29,src_2_36],.surface⟩) (join (PL ⟨60,950,19,2,51,some 56,257329,[src_2_42,src_2_39],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_2))))
private theorem b20_3 : T 60 950 19 3 0 := JO 39 (join (PL ⟨60,950,19,3,40,some 42,385994,[src_3_25,src_3_30],.surface⟩) (join (PL ⟨60,950,19,3,43,some 45,385994,[src_3_33,src_3_31],.surface⟩) (join (PL ⟨60,950,19,3,46,some 50,385994,[src_3_33,src_3_38],.surface⟩) (join (PL ⟨60,950,19,3,51,some 56,385994,[src_3_44,src_3_40],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_3)))))
private theorem b20_4 : T 60 950 19 4 0 := JO 32 (join (PL ⟨60,950,19,4,33,some 33,514659,[src_4_46,src_4_51],.surface⟩) (join (PL ⟨60,950,19,4,34,some 34,514659,[src_4_46,src_4_54],.surface⟩) (join (PL ⟨60,950,19,4,35,some 36,514659,[src_4_55,src_4_60],.surface⟩) (join (PL ⟨60,950,19,4,37,some 39,514659,[src_4_64,src_4_69],.surface⟩) (join (PL ⟨60,950,19,4,40,some 42,514659,[src_4_72,src_4_76],.surface⟩) (join (PL ⟨60,950,19,4,43,some 45,514659,[src_4_80,src_4_78],.surface⟩) (join (PL ⟨60,950,19,4,46,some 49,514659,[src_4_80,src_4_84],.surface⟩) (join (PL ⟨60,950,19,4,50,some 50,514659,[src_4_80,src_4_86],.surface⟩) (join (PL ⟨60,950,19,4,51,some 54,514659,[src_4_89,src_4_86],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_4))))))))))
theorem catalogue : Catalogue book_15 mWidY_15 mDeg_15 := by
  intro b a hpos hmax
  fin_cases b
  · change a ≤ 7 at hmax; interval_cases a
    · exact b0_1
    · exact b0_2
    · exact b0_3
    · exact b0_4
    · exact b0_5
    · exact b0_6
    · exact b0_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b1_1
    · exact b1_2
    · exact b1_3
    · exact b1_4
    · exact b1_5
    · exact b1_6
    · exact b1_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b2_1
    · exact b2_2
    · exact b2_3
    · exact b2_4
    · exact b2_5
    · exact b2_6
    · exact b2_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b3_1
    · exact b3_2
    · exact b3_3
    · exact b3_4
    · exact b3_5
    · exact b3_6
    · exact b3_7
  · change a ≤ 6 at hmax; interval_cases a
    · exact b4_1
    · exact b4_2
    · exact b4_3
    · exact b4_4
    · exact b4_5
    · exact b4_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b5_1
    · exact b5_2
    · exact b5_3
    · exact b5_4
    · exact b5_5
    · exact b5_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b6_1
    · exact b6_2
    · exact b6_3
    · exact b6_4
    · exact b6_5
    · exact b6_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b7_1
    · exact b7_2
    · exact b7_3
    · exact b7_4
    · exact b7_5
    · exact b7_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b8_1
    · exact b8_2
    · exact b8_3
    · exact b8_4
    · exact b8_5
    · exact b8_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b9_1
    · exact b9_2
    · exact b9_3
    · exact b9_4
    · exact b9_5
    · exact b9_6
  · change a ≤ 5 at hmax; interval_cases a
    · exact b10_1
    · exact b10_2
    · exact b10_3
    · exact b10_4
    · exact b10_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b11_1
    · exact b11_2
    · exact b11_3
    · exact b11_4
    · exact b11_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b12_1
    · exact b12_2
    · exact b12_3
    · exact b12_4
    · exact b12_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b13_1
    · exact b13_2
    · exact b13_3
    · exact b13_4
    · exact b13_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b14_1
    · exact b14_2
    · exact b14_3
    · exact b14_4
    · exact b14_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b15_1
    · exact b15_2
    · exact b15_3
    · exact b15_4
    · exact b15_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b16_1
    · exact b16_2
    · exact b16_3
    · exact b16_4
    · exact b16_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b17_1
    · exact b17_2
    · exact b17_3
    · exact b17_4
    · exact b17_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b18_1
    · exact b18_2
    · exact b18_3
    · exact b18_4
    · exact b18_5
  · change a ≤ 4 at hmax; interval_cases a
    · exact b19_1
    · exact b19_2
    · exact b19_3
    · exact b19_4
  · change a ≤ 4 at hmax; interval_cases a
    · exact b20_1
    · exact b20_2
    · exact b20_3
    · exact b20_4
end Book_15

private theorem small_15 : pricesS2 target book_15 mWidY_15 31 = true := by decide +kernel

theorem count_15 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_15.fee book_15.ordinateCredit book_15.seedCredit mDeg_15 book_15.seedMass mWidY_15)
    (loH : 2388 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2406)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274794853391355137 :=
  count_catalogue Book_15.catalogue small_15 (by decide) F Crt P loH hiH noPole res

def book_16 : Book := ⟨144510755879644655, 10085, 32174906442000, 1330200858510⟩
abbrev mWidY_16 : ℕ := 7772
abbrev mDeg_16 : ℕ := 642

namespace Book_16
private abbrev T := Tail env 2388 2406 target book_16 mWidY_16 mDeg_16
private theorem PL (b : Row env 2388 2406)
    (ok : b.check target book_16 mWidY_16 mDeg_16 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2388 2406 target book_16 mWidY_16 mDeg_16 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2406 2388 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2388) ≤ bk.shape.m * 179623 := by decide) (h7 : bk.shape.J < 131071 - 2406 := by decide)
    (h8 : bk.shape.m * 179623 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179623 := by decide) :
    Done env 2388 2406 target book_16 mWidY_16 mDeg_16 r :=
  power_rect_bank (env := env) (first := 2388) (last := 2406) (target := target) (m := book_16) (mWidY := mWidY_16) (g := mDeg_16) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_16 mWidY_16 mDeg_16 e0 c a s1 = true := by decide +kernel) :
    Done env 2388 2406 target book_16 mWidY_16 mDeg_16 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_16) (mWidY := mWidY_16) (g := mDeg_16) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem JM {e0 e1 c a s0 : ℕ} (s1 : ℕ) (sr : Source env 2388 2406) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.marked⟩ : Row env 2388 2406).check target book_16 mWidY_16 mDeg_16 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.marked⟩ ok wt trivial) tl
private theorem JS {e0 e1 c a s0 : ℕ} (s1 : ℕ) (sr : Source env 2388 2406) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.surface⟩ : Row env 2388 2406).check target book_16 mWidY_16 mDeg_16 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.surface⟩ ok wt trivial) tl
private theorem JA {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.ambient⟩ : Row env 2388 2406).check target book_16 mWidY_16 mDeg_16 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.ambient⟩ ok wt trivial) tl
private theorem JAF {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.affine⟩ : Row env 2388 2406).check target book_16 mWidY_16 mDeg_16 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.affine⟩ ok wt trivial) tl
private theorem JO {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_16 mWidY_16 mDeg_16 e0 c a s1 = true := by decide +kernel) : T e0 e1 c a s0 :=
  join (O2 e0 e1 c a s0 s1 h1 h2 h3 h4 h5) tl
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128665 - 1) loS shS)) 2406 2388 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2388) ≤ bk.shape.m * 179623 := by decide) (h7 : bk.shape.J < 131071 - 2406 := by decide)
    (h8 : bk.shape.m * 179623 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179623 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128665 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b0_1 : T 32 32 14 1 0 := JAF 140 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_32_14_1)
private theorem b0_2 : T 32 32 14 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 178 src_2_50 (L0 lb4 lb4_ok 244000 15000 Leaves.lf_32_14_2))))))
private theorem b0_3 : T 32 32 14 3 0 := JO 34 (JM 35 src_3_18 (JM 49 src_3_19 (JM 220 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_32_14_3))))
private theorem b0_4 : T 32 32 14 4 0 := JO 27 (JM 30 src_4_29 (JM 62 src_4_38 (JM 290 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_32_14_4))))
private theorem b0_5 : T 32 32 14 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 45 src_5_32 (JM 139 src_5_114 (JM 402 src_5_148 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_32_14_5))))))
private theorem b0_6 : T 32 32 14 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 582 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_32_14_6))))))))))
private theorem b0_7 : T 32 32 14 7 0 := JA 0 (JM 11 src_7_9 (JM 27 src_7_24 (JM 49 src_7_80 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 982 src_7_288 (L0 lb1 lb1_ok 184000 75000 Leaves.lf_32_14_7))))))))))
private theorem b1_1 : T 33 33 15 1 0 := JAF 140 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_33_15_1)
private theorem b1_2 : T 33 33 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 178 src_2_50 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_33_15_2))))))
private theorem b1_3 : T 33 33 15 3 0 := JO 35 (JM 36 src_3_19 (JM 49 src_3_23 (JM 218 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_33_15_3))))
private theorem b1_4 : T 33 33 15 4 0 := JO 27 (JM 31 src_4_29 (JM 62 src_4_44 (JM 284 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_33_15_4))))
private theorem b1_5 : T 33 33 15 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 45 src_5_32 (JM 139 src_5_114 (JM 394 src_5_148 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_33_15_5))))))
private theorem b1_6 : T 33 33 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 564 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_33_15_6))))))))))
private theorem b1_7 : T 33 33 15 7 0 := JA 0 (JS 11 src_7_9 (JM 15 src_7_24 (JM 27 src_7_37 (JM 49 src_7_80 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 938 src_7_288 (L0 lb1 lb1_ok 184000 75000 Leaves.lf_33_15_7)))))))))))
private theorem b2_1 : T 34 34 15 1 0 := JAF 126 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_34_15_1)
private theorem b2_2 : T 34 34 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 154 src_2_50 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_34_15_2))))))
private theorem b2_3 : T 34 34 15 3 0 := JO 35 (JM 36 src_3_19 (JM 49 src_3_23 (JM 188 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_34_15_3))))
private theorem b2_4 : T 34 34 15 4 0 := JO 27 (JM 29 src_4_29 (JM 31 src_4_34 (JM 62 src_4_44 (JM 230 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_34_15_4)))))
private theorem b2_5 : T 34 34 15 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 37 src_5_35 (JM 108 src_5_95 (JM 306 src_5_141 (L0 lb0 lb0_ok 231000 28000 Leaves.lf_34_15_5))))))
private theorem b2_6 : T 34 34 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 404 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_34_15_6))))))))))
private theorem b2_7 : T 34 34 15 7 0 := JA 0 (JS 11 src_7_9 (JM 15 src_7_24 (JM 23 src_7_37 (JM 33 src_7_66 (JM 49 src_7_137 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 596 src_7_286 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_34_15_7))))))))))))
private theorem b3_1 : T 35 35 15 1 0 := JAF 114 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_35_15_1)
private theorem b3_2 : T 35 35 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 136 src_2_50 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_35_15_2))))))
private theorem b3_3 : T 35 35 15 3 0 := JO 35 (JM 36 src_3_19 (JM 37 src_3_23 (JM 49 src_3_24 (JM 168 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_3)))))
private theorem b3_4 : T 35 35 15 4 0 := JO 27 (JM 29 src_4_29 (JM 30 src_4_34 (JM 49 src_4_38 (JM 194 src_4_86 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_4)))))
private theorem b3_5 : T 35 35 15 5 0 := JO 19 (JM 23 src_5_27 (JM 30 src_5_35 (JM 74 src_5_51 (JM 244 src_5_130 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_5)))))
private theorem b3_6 : T 35 35 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 316 src_6_234 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_35_15_6)))))))))
private theorem b3_7 : T 35 35 15 7 0 := JA 0 (JS 11 src_7_9 (JM 15 src_7_24 (JM 19 src_7_37 (JM 23 src_7_52 (JM 30 src_7_66 (JM 39 src_7_106 (JM 49 src_7_185 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 414 src_7_286 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_35_15_7))))))))))))))
private theorem b4_1 : T 36 36 15 1 0 := JAF 106 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_36_15_1)
private theorem b4_2 : T 36 36 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 124 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_36_15_2)))))))
private theorem b4_3 : T 36 36 15 3 0 := JO 36 (JM 37 src_3_23 (JM 49 src_3_24 (JM 148 src_3_40 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_36_15_3))))
private theorem b4_4 : T 36 36 15 4 0 := JO 29 (JM 30 src_4_34 (JM 45 src_4_38 (JM 170 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_36_15_4))))
private theorem b4_5 : T 36 36 15 5 0 := JO 19 (JM 23 src_5_27 (JM 32 src_5_35 (JM 74 src_5_65 (JM 202 src_5_130 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_36_15_5)))))
private theorem b4_6 : T 36 36 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 27 src_6_37 (JM 41 src_6_55 (JM 74 src_6_159 (JM 139 src_6_196 (JM 256 src_6_220 (L0 lb0 lb0_ok 231000 28000 Leaves.lf_36_15_6)))))))))
private theorem b5_1 : T 37 37 15 1 0 := JAF 98 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_37_15_1)
private theorem b5_2 : T 37 37 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 112 src_2_50 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_37_15_2)))))))
private theorem b5_3 : T 37 37 15 3 0 := JO 36 (JS 37 src_3_23 (JM 45 src_3_24 (JM 132 src_3_38 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_37_15_3))))
private theorem b5_4 : T 37 37 15 4 0 := JO 29 (JM 31 src_4_34 (JM 45 src_4_44 (JM 152 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_4))))
private theorem b5_5 : T 37 37 15 5 0 := JO 19 (JM 23 src_5_27 (JM 29 src_5_35 (JM 62 src_5_47 (JM 174 src_5_128 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_5)))))
private theorem b5_6 : T 37 37 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 139 src_6_196 (JM 210 src_6_220 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_6))))))))))
private theorem b6_1 : T 38 38 15 1 0 := JAF 92 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_38_15_1)
private theorem b6_2 : T 38 38 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 104 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_38_15_2)))))))
private theorem b6_3 : T 38 38 15 3 0 := JO 36 (JS 37 src_3_23 (JM 39 src_3_24 (JM 45 src_3_30 (JM 120 src_3_38 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_38_15_3)))))
private theorem b6_4 : T 38 38 15 4 0 := JO 29 (JM 30 src_4_34 (JM 32 src_4_38 (JM 45 src_4_50 (JM 138 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_4)))))
private theorem b6_5 : T 38 38 15 5 0 := JO 19 (JM 23 src_5_27 (JM 29 src_5_35 (JM 62 src_5_47 (JM 154 src_5_128 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_5)))))
private theorem b6_6 : T 38 38 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 139 src_6_196 (JM 178 src_6_220 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_6))))))))))
private theorem b7_1 : T 39 39 15 1 0 := JAF 88 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_39_15_1)
private theorem b7_2 : T 39 39 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 98 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_39_15_2)))))))
private theorem b7_3 : T 39 39 15 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 45 src_3_30 (JM 110 src_3_38 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_39_15_3)))))
private theorem b7_4 : T 39 39 15 4 0 := JO 30 (JM 32 src_4_38 (JM 45 src_4_50 (JM 126 src_4_84 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_39_15_4))))
private theorem b7_5 : T 39 39 15 5 0 := JO 19 (JM 23 src_5_27 (JM 27 src_5_35 (JM 49 src_5_41 (JM 138 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_39_15_5)))))
private theorem b7_6 : T 39 39 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 108 src_6_196 (JM 154 src_6_211 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_39_15_6))))))))))
private theorem b8_1 : T 40 40 15 1 0 := JAF 84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_1)
private theorem b8_2 : T 40 40 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 92 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_2)))))))
private theorem b8_3 : T 40 40 15 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 45 src_3_30 (JM 102 src_3_38 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_3)))))
private theorem b8_4 : T 40 40 15 4 0 := JO 30 (JM 31 src_4_38 (JM 32 src_4_44 (JM 41 src_4_50 (JM 114 src_4_78 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_40_15_4)))))
private theorem b8_5 : T 40 40 15 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 45 src_5_41 (JM 124 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_40_15_5)))))
private theorem b8_6 : T 40 40 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 136 src_6_196 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_40_15_6)))))))))
private theorem b9_1 : T 41 41 16 1 0 := JAF 84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_1)
private theorem b9_2 : T 41 41 16 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 92 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_2)))))))
private theorem b9_3 : T 41 41 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 49 src_3_30 (JM 102 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_3)))))
private theorem b9_4 : T 41 41 16 4 0 := JO 30 (JS 31 src_4_38 (JM 33 src_4_44 (JM 45 src_4_53 (JM 114 src_4_84 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_41_16_4)))))
private theorem b9_5 : T 41 41 16 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 49 src_5_41 (JM 124 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_41_16_5)))))
private theorem b9_6 : T 41 41 16 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JS 19 src_6_27 (JM 23 src_6_37 (JM 30 src_6_46 (JM 45 src_6_74 (JM 74 src_6_174 (JM 134 src_6_196 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_41_16_6)))))))))
private theorem b10_1 : T 42 42 16 1 0 := JAF 80 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_42_16_1)
private theorem b10_2 : T 42 42 16 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 86 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_42_16_2)))))))
private theorem b10_3 : T 42 42 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JM 49 src_3_31 (JM 94 src_3_40 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_42_16_3))))))
private theorem b10_4 : T 42 42 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JM 34 src_4_51 (JM 45 src_4_60 (JM 104 src_4_84 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_42_16_4))))))
private theorem b10_5 : T 42 42 16 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 29 src_5_41 (JM 49 src_5_47 (JM 114 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_42_16_5))))))
private theorem b11_1 : T 43 43 16 1 0 := JAF 78 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_1)
private theorem b11_2 : T 43 43 16 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 82 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_2)))))))
private theorem b11_3 : T 43 43 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JM 49 src_3_31 (JM 90 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_3))))))
private theorem b11_4 : T 43 43 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JM 45 src_4_60 (JM 98 src_4_84 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_43_16_4)))))))
private theorem b11_5 : T 43 43 16 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 29 src_5_41 (JM 45 src_5_47 (JM 106 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_43_16_5))))))
private theorem b12_1 : T 44 45 16 1 0 := JAF 76 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_1)
private theorem b12_2 : T 44 45 16 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 78 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_2)))))))
private theorem b12_3 : T 44 45 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JM 49 src_3_38 (JM 84 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_3)))))))
private theorem b12_4 : T 44 45 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JM 45 src_4_69 (JM 92 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_4))))))))
private theorem b12_5 : T 44 45 16 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JM 30 src_5_41 (JM 45 src_5_51 (JM 98 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_44_16_5))))))
private theorem b13_1 : T 46 47 17 1 0 := JAF 72 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_1)
private theorem b13_2 : T 46 47 17 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 76 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_2)))))))
private theorem b13_3 : T 46 47 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 80 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_3)))))))
private theorem b13_4 : T 46 47 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JM 45 src_4_69 (JM 86 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_4))))))))
private theorem b13_5 : T 46 47 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JM 34 src_5_47 (JM 49 src_5_77 (JM 92 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_46_17_5)))))))
private theorem b14_1 : T 48 49 17 1 0 := JAF 68 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_48_17_1)
private theorem b14_2 : T 48 49 17 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 70 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_2)))))))
private theorem b14_3 : T 48 49 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 74 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_3))))))))
private theorem b14_4 : T 48 49 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JS 39 src_4_69 (JM 45 src_4_76 (JM 78 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_4)))))))))
private theorem b14_5 : T 48 49 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 30 src_5_41 (JS 32 src_5_51 (JM 33 src_5_65 (JM 37 src_5_70 (JM 49 src_5_97 (JM 80 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_48_17_5)))))))))
private theorem b15_1 : T 50 51 17 1 0 := JAF 64 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_50_17_1)
private theorem b15_2 : T 50 51 17 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (join (PL ⟨50,51,17,2,63,some 66,257329,[src_2_47,src_2_50],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_2)))))))
private theorem b15_3 : T 50 51 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 68 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_3))))))))
private theorem b15_4 : T 50 51 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JS 39 src_4_69 (JM 45 src_4_76 (JM 70 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_4)))))))))
private theorem b15_5 : T 50 51 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JM 35 src_5_80 (JM 36 src_5_85 (JM 39 src_5_92 (JM 49 src_5_103 (JM 72 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_50_17_5)))))))))))))
private theorem b16_1 : T 52 53 18 1 0 := JAF 62 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_52_18_1)
private theorem b16_2 : T 52 53 18 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (join (PL ⟨52,53,18,2,63,some 66,257329,[src_2_47,src_2_50],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_2)))))))
private theorem b16_3 : T 52 53 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 66 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_3))))))))
private theorem b16_4 : T 52 53 18 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JM 49 src_4_84 (JM 68 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_4))))))))))
private theorem b16_5 : T 52 53 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JM 37 src_5_92 (JM 39 src_5_97 (JM 41 src_5_103 (JM 49 src_5_107 (JM 68 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_52_18_5)))))))))))))))
private theorem b17_1 : T 54 55 18 1 0 := JAF 60 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_54_18_1)
private theorem b17_2 : T 54 55 18 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_2))))))
private theorem b17_3 : T 54 55 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_3)))))))
private theorem b17_4 : T 54 55 18 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JM 49 src_4_84 (JM 64 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_4))))))))))
private theorem b17_5 : T 54 55 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JS 37 src_5_92 (JM 39 src_5_97 (JM 45 src_5_103 (JM 62 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_54_18_5))))))))))))))
private theorem b18_1 : T 56 57 18 1 0 := JAF 58 (L0 lb0 lb0_ok 251000 8000 Leaves.lf_56_18_1)
private theorem b18_2 : T 56 57 18 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 60 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_2))))))
private theorem b18_3 : T 56 57 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JS 60 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_3)))))))
private theorem b18_4 : T 56 57 18 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 35 src_4_54 (JS 37 src_4_63 (JS 41 src_4_71 (JS 45 src_4_78 (JS 49 src_4_84 (JM 60 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_4))))))))))
private theorem b18_5 : T 56 57 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JS 37 src_5_92 (JS 39 src_5_97 (JM 41 src_5_103 (JM 45 src_5_107 (JM 54 src_5_114 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_56_18_5)))))))))))))))
private theorem b19_1 : T 58 59 19 1 0 := JAF 56 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_58_19_1)
private theorem b19_2 : T 58 59 19 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 42 src_2_27 (JS 45 src_2_34 (JS 49 src_2_36 (JS 58 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_2)))))))
private theorem b19_3 : T 58 59 19 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JS 58 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_3)))))))
private theorem b19_4 : T 58 59 19 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 35 src_4_60 (JS 37 src_4_63 (JS 41 src_4_71 (JS 45 src_4_78 (JS 49 src_4_84 (JM 58 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_4)))))))))))
private theorem b20_1 : T 60 642 19 1 0 := JAF 54 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_60_19_1)
private theorem b20_2 : T 60 642 19 2 0 := JO 42 (join (PL ⟨60,642,19,2,43,some 45,257329,[src_2_29,src_2_34],.surface⟩) (join (PL ⟨60,642,19,2,46,some 49,257329,[src_2_29,src_2_36],.surface⟩) (join (PL ⟨60,642,19,2,50,some 50,257329,[src_2_29,src_2_41],.surface⟩) (join (PL ⟨60,642,19,2,51,some 56,257329,[src_2_42,src_2_39],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_2)))))
private theorem b20_3 : T 60 642 19 3 0 := JO 38 (join (PL ⟨60,642,19,3,39,some 39,385994,[src_3_25,src_3_24],.surface⟩) (join (PL ⟨60,642,19,3,40,some 42,385994,[src_3_25,src_3_30],.surface⟩) (join (PL ⟨60,642,19,3,43,some 45,385994,[src_3_33,src_3_31],.surface⟩) (join (PL ⟨60,642,19,3,46,some 50,385994,[src_3_33,src_3_38],.surface⟩) (join (PL ⟨60,642,19,3,51,some 56,385994,[src_3_44,src_3_40],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_3))))))
private theorem b20_4 : T 60 642 19 4 0 := JO 33 (join (PL ⟨60,642,19,4,34,some 34,514659,[src_4_46,src_4_54],.surface⟩) (join (PL ⟨60,642,19,4,35,some 36,514659,[src_4_55,src_4_60],.surface⟩) (join (PL ⟨60,642,19,4,37,some 39,514659,[src_4_64,src_4_69],.surface⟩) (join (PL ⟨60,642,19,4,40,some 42,514659,[src_4_72,src_4_76],.surface⟩) (join (PL ⟨60,642,19,4,43,some 45,514659,[src_4_80,src_4_78],.surface⟩) (join (PL ⟨60,642,19,4,46,some 49,514659,[src_4_80,src_4_84],.surface⟩) (join (PL ⟨60,642,19,4,50,some 50,514659,[src_4_80,src_4_86],.surface⟩) (join (PL ⟨60,642,19,4,51,some 54,514659,[src_4_89,src_4_86],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_4)))))))))
theorem catalogue : Catalogue book_16 mWidY_16 mDeg_16 := by
  intro b a hpos hmax
  fin_cases b
  · change a ≤ 7 at hmax; interval_cases a
    · exact b0_1
    · exact b0_2
    · exact b0_3
    · exact b0_4
    · exact b0_5
    · exact b0_6
    · exact b0_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b1_1
    · exact b1_2
    · exact b1_3
    · exact b1_4
    · exact b1_5
    · exact b1_6
    · exact b1_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b2_1
    · exact b2_2
    · exact b2_3
    · exact b2_4
    · exact b2_5
    · exact b2_6
    · exact b2_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b3_1
    · exact b3_2
    · exact b3_3
    · exact b3_4
    · exact b3_5
    · exact b3_6
    · exact b3_7
  · change a ≤ 6 at hmax; interval_cases a
    · exact b4_1
    · exact b4_2
    · exact b4_3
    · exact b4_4
    · exact b4_5
    · exact b4_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b5_1
    · exact b5_2
    · exact b5_3
    · exact b5_4
    · exact b5_5
    · exact b5_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b6_1
    · exact b6_2
    · exact b6_3
    · exact b6_4
    · exact b6_5
    · exact b6_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b7_1
    · exact b7_2
    · exact b7_3
    · exact b7_4
    · exact b7_5
    · exact b7_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b8_1
    · exact b8_2
    · exact b8_3
    · exact b8_4
    · exact b8_5
    · exact b8_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b9_1
    · exact b9_2
    · exact b9_3
    · exact b9_4
    · exact b9_5
    · exact b9_6
  · change a ≤ 5 at hmax; interval_cases a
    · exact b10_1
    · exact b10_2
    · exact b10_3
    · exact b10_4
    · exact b10_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b11_1
    · exact b11_2
    · exact b11_3
    · exact b11_4
    · exact b11_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b12_1
    · exact b12_2
    · exact b12_3
    · exact b12_4
    · exact b12_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b13_1
    · exact b13_2
    · exact b13_3
    · exact b13_4
    · exact b13_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b14_1
    · exact b14_2
    · exact b14_3
    · exact b14_4
    · exact b14_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b15_1
    · exact b15_2
    · exact b15_3
    · exact b15_4
    · exact b15_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b16_1
    · exact b16_2
    · exact b16_3
    · exact b16_4
    · exact b16_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b17_1
    · exact b17_2
    · exact b17_3
    · exact b17_4
    · exact b17_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b18_1
    · exact b18_2
    · exact b18_3
    · exact b18_4
    · exact b18_5
  · change a ≤ 4 at hmax; interval_cases a
    · exact b19_1
    · exact b19_2
    · exact b19_3
    · exact b19_4
  · change a ≤ 4 at hmax; interval_cases a
    · exact b20_1
    · exact b20_2
    · exact b20_3
    · exact b20_4
end Book_16

private theorem small_16 : pricesS2 target book_16 mWidY_16 31 = true := by decide +kernel

theorem count_16 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_16.fee book_16.ordinateCredit book_16.seedCredit mDeg_16 book_16.seedMass mWidY_16)
    (loH : 2388 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2406)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274794853391355137 :=
  count_catalogue Book_16.catalogue small_16 (by decide) F Crt P loH hiH noPole res

def book_17 : Book := ⟨158883978213331950, 8953, 33072586456000, 1308103146430⟩
abbrev mWidY_17 : ℕ := 6489
abbrev mDeg_17 : ℕ := 950

namespace Book_17
private abbrev T := Tail env 2388 2406 target book_17 mWidY_17 mDeg_17
private theorem PL (b : Row env 2388 2406)
    (ok : b.check target book_17 mWidY_17 mDeg_17 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2388 2406 target book_17 mWidY_17 mDeg_17 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2406 2388 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2388) ≤ bk.shape.m * 179623 := by decide) (h7 : bk.shape.J < 131071 - 2406 := by decide)
    (h8 : bk.shape.m * 179623 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179623 := by decide) :
    Done env 2388 2406 target book_17 mWidY_17 mDeg_17 r :=
  power_rect_bank (env := env) (first := 2388) (last := 2406) (target := target) (m := book_17) (mWidY := mWidY_17) (g := mDeg_17) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_17 mWidY_17 mDeg_17 e0 c a s1 = true := by decide +kernel) :
    Done env 2388 2406 target book_17 mWidY_17 mDeg_17 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_17) (mWidY := mWidY_17) (g := mDeg_17) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem JM {e0 e1 c a s0 : ℕ} (s1 : ℕ) (sr : Source env 2388 2406) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.marked⟩ : Row env 2388 2406).check target book_17 mWidY_17 mDeg_17 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.marked⟩ ok wt trivial) tl
private theorem JS {e0 e1 c a s0 : ℕ} (s1 : ℕ) (sr : Source env 2388 2406) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.surface⟩ : Row env 2388 2406).check target book_17 mWidY_17 mDeg_17 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.surface⟩ ok wt trivial) tl
private theorem JA {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.ambient⟩ : Row env 2388 2406).check target book_17 mWidY_17 mDeg_17 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.ambient⟩ ok wt trivial) tl
private theorem JAF {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.affine⟩ : Row env 2388 2406).check target book_17 mWidY_17 mDeg_17 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.affine⟩ ok wt trivial) tl
private theorem JO {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_17 mWidY_17 mDeg_17 e0 c a s1 = true := by decide +kernel) : T e0 e1 c a s0 :=
  join (O2 e0 e1 c a s0 s1 h1 h2 h3 h4 h5) tl
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128665 - 1) loS shS)) 2406 2388 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2388) ≤ bk.shape.m * 179623 := by decide) (h7 : bk.shape.J < 131071 - 2406 := by decide)
    (h8 : bk.shape.m * 179623 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179623 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128665 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b0_1 : T 32 32 14 1 0 := JAF 140 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_32_14_1)
private theorem b0_2 : T 32 32 14 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 178 src_2_50 (L0 lb4 lb4_ok 244000 15000 Leaves.lf_32_14_2)))))
private theorem b0_3 : T 32 32 14 3 0 := JO 34 (JM 35 src_3_18 (JM 49 src_3_19 (JM 220 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_32_14_3))))
private theorem b0_4 : T 32 32 14 4 0 := JO 27 (JM 30 src_4_29 (JM 62 src_4_38 (JM 290 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_32_14_4))))
private theorem b0_5 : T 32 32 14 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 45 src_5_32 (JM 139 src_5_114 (JM 402 src_5_148 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_32_14_5))))))
private theorem b0_6 : T 32 32 14 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 582 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_32_14_6))))))))))
private theorem b0_7 : T 32 32 14 7 0 := JA 0 (JM 11 src_7_9 (JM 27 src_7_24 (JM 49 src_7_80 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 982 src_7_288 (L0 lb1 lb1_ok 184000 75000 Leaves.lf_32_14_7))))))))))
private theorem b1_1 : T 33 33 15 1 0 := JAF 140 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_33_15_1)
private theorem b1_2 : T 33 33 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 178 src_2_50 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_33_15_2)))))
private theorem b1_3 : T 33 33 15 3 0 := JO 35 (JM 36 src_3_19 (JM 49 src_3_23 (JM 218 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_33_15_3))))
private theorem b1_4 : T 33 33 15 4 0 := JO 27 (JM 31 src_4_29 (JM 62 src_4_44 (JM 284 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_33_15_4))))
private theorem b1_5 : T 33 33 15 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 45 src_5_32 (JM 139 src_5_114 (JM 394 src_5_148 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_33_15_5))))))
private theorem b1_6 : T 33 33 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 564 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_33_15_6))))))))))
private theorem b1_7 : T 33 33 15 7 0 := JA 0 (JS 11 src_7_9 (JM 27 src_7_24 (JM 49 src_7_80 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 938 src_7_288 (L0 lb1 lb1_ok 184000 75000 Leaves.lf_33_15_7))))))))))
private theorem b2_1 : T 34 34 15 1 0 := JAF 126 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_34_15_1)
private theorem b2_2 : T 34 34 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 154 src_2_50 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_34_15_2)))))
private theorem b2_3 : T 34 34 15 3 0 := JO 35 (JM 36 src_3_19 (JM 49 src_3_23 (JM 188 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_34_15_3))))
private theorem b2_4 : T 34 34 15 4 0 := JO 27 (JM 29 src_4_29 (JM 31 src_4_34 (JM 62 src_4_44 (JM 230 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_34_15_4)))))
private theorem b2_5 : T 34 34 15 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 37 src_5_35 (JM 108 src_5_95 (JM 306 src_5_141 (L0 lb0 lb0_ok 231000 28000 Leaves.lf_34_15_5))))))
private theorem b2_6 : T 34 34 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 404 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_34_15_6))))))))))
private theorem b2_7 : T 34 34 15 7 0 := JA 0 (JS 11 src_7_9 (JM 15 src_7_24 (JM 23 src_7_37 (JM 33 src_7_66 (JM 49 src_7_137 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 596 src_7_286 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_34_15_7))))))))))))
private theorem b3_1 : T 35 35 15 1 0 := JAF 114 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_35_15_1)
private theorem b3_2 : T 35 35 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 136 src_2_50 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_35_15_2)))))
private theorem b3_3 : T 35 35 15 3 0 := JO 35 (JM 36 src_3_19 (JM 37 src_3_23 (JM 49 src_3_24 (JM 168 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_3)))))
private theorem b3_4 : T 35 35 15 4 0 := JO 27 (JM 29 src_4_29 (JM 30 src_4_34 (JM 49 src_4_38 (JM 194 src_4_86 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_4)))))
private theorem b3_5 : T 35 35 15 5 0 := JO 19 (JM 23 src_5_27 (JM 30 src_5_35 (JM 74 src_5_51 (JM 244 src_5_130 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_5)))))
private theorem b3_6 : T 35 35 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 316 src_6_234 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_35_15_6)))))))))
private theorem b3_7 : T 35 35 15 7 0 := JA 0 (JS 11 src_7_9 (JM 15 src_7_24 (JM 19 src_7_37 (JM 23 src_7_52 (JM 30 src_7_66 (JM 39 src_7_106 (JM 49 src_7_185 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 414 src_7_286 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_35_15_7))))))))))))))
private theorem b4_1 : T 36 36 15 1 0 := JAF 106 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_36_15_1)
private theorem b4_2 : T 36 36 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 124 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_36_15_2)))))
private theorem b4_3 : T 36 36 15 3 0 := JO 36 (JM 37 src_3_23 (JM 49 src_3_24 (JM 148 src_3_40 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_36_15_3))))
private theorem b4_4 : T 36 36 15 4 0 := JO 29 (JM 30 src_4_34 (JM 45 src_4_38 (JM 170 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_36_15_4))))
private theorem b4_5 : T 36 36 15 5 0 := JO 19 (JM 23 src_5_27 (JM 32 src_5_35 (JM 74 src_5_65 (JM 202 src_5_130 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_36_15_5)))))
private theorem b4_6 : T 36 36 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 27 src_6_37 (JM 41 src_6_55 (JM 74 src_6_159 (JM 139 src_6_196 (JM 256 src_6_220 (L0 lb0 lb0_ok 231000 28000 Leaves.lf_36_15_6)))))))))
private theorem b5_1 : T 37 37 15 1 0 := JAF 98 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_37_15_1)
private theorem b5_2 : T 37 37 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 112 src_2_50 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_37_15_2))))))
private theorem b5_3 : T 37 37 15 3 0 := JO 36 (JM 37 src_3_23 (JM 45 src_3_24 (JM 132 src_3_38 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_37_15_3))))
private theorem b5_4 : T 37 37 15 4 0 := JO 29 (JM 31 src_4_34 (JM 45 src_4_44 (JM 152 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_4))))
private theorem b5_5 : T 37 37 15 5 0 := JO 19 (JM 23 src_5_27 (JM 29 src_5_35 (JM 62 src_5_47 (JM 174 src_5_128 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_5)))))
private theorem b5_6 : T 37 37 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 139 src_6_196 (JM 210 src_6_220 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_6))))))))))
private theorem b6_1 : T 38 38 15 1 0 := JAF 92 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_38_15_1)
private theorem b6_2 : T 38 38 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 104 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_38_15_2))))))
private theorem b6_3 : T 38 38 15 3 0 := JO 36 (JS 37 src_3_23 (JM 39 src_3_24 (JM 45 src_3_30 (JM 120 src_3_38 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_38_15_3)))))
private theorem b6_4 : T 38 38 15 4 0 := JO 29 (JM 30 src_4_34 (JM 32 src_4_38 (JM 45 src_4_50 (JM 138 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_4)))))
private theorem b6_5 : T 38 38 15 5 0 := JO 19 (JM 23 src_5_27 (JM 29 src_5_35 (JM 62 src_5_47 (JM 154 src_5_128 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_5)))))
private theorem b6_6 : T 38 38 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 139 src_6_196 (JM 178 src_6_220 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_6))))))))))
private theorem b7_1 : T 39 39 15 1 0 := JAF 88 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_39_15_1)
private theorem b7_2 : T 39 39 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 98 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_39_15_2))))))
private theorem b7_3 : T 39 39 15 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 45 src_3_30 (JM 110 src_3_38 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_39_15_3)))))
private theorem b7_4 : T 39 39 15 4 0 := JO 30 (JM 32 src_4_38 (JM 45 src_4_50 (JM 126 src_4_84 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_39_15_4))))
private theorem b7_5 : T 39 39 15 5 0 := JO 19 (JM 23 src_5_27 (JM 27 src_5_35 (JM 49 src_5_41 (JM 138 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_39_15_5)))))
private theorem b7_6 : T 39 39 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 108 src_6_196 (JM 154 src_6_211 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_39_15_6))))))))))
private theorem b8_1 : T 40 40 15 1 0 := JAF 84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_1)
private theorem b8_2 : T 40 40 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 92 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_2))))))
private theorem b8_3 : T 40 40 15 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 45 src_3_30 (JM 102 src_3_38 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_3)))))
private theorem b8_4 : T 40 40 15 4 0 := JO 30 (JM 31 src_4_38 (JM 32 src_4_44 (JM 41 src_4_50 (JM 114 src_4_78 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_40_15_4)))))
private theorem b8_5 : T 40 40 15 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 45 src_5_41 (JM 124 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_40_15_5)))))
private theorem b8_6 : T 40 40 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 136 src_6_196 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_40_15_6)))))))))
private theorem b9_1 : T 41 41 16 1 0 := JAF 84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_1)
private theorem b9_2 : T 41 41 16 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 92 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_2))))))
private theorem b9_3 : T 41 41 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 49 src_3_30 (JM 102 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_3)))))
private theorem b9_4 : T 41 41 16 4 0 := JO 30 (JS 31 src_4_38 (JM 33 src_4_44 (JM 45 src_4_53 (JM 114 src_4_84 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_41_16_4)))))
private theorem b9_5 : T 41 41 16 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 49 src_5_41 (JM 124 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_41_16_5)))))
private theorem b9_6 : T 41 41 16 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JS 19 src_6_27 (JM 23 src_6_37 (JM 30 src_6_46 (JM 45 src_6_74 (JM 74 src_6_174 (JM 134 src_6_196 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_41_16_6)))))))))
private theorem b10_1 : T 42 42 16 1 0 := JAF 80 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_42_16_1)
private theorem b10_2 : T 42 42 16 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 86 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_42_16_2)))))
private theorem b10_3 : T 42 42 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JM 49 src_3_31 (JM 94 src_3_40 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_42_16_3))))))
private theorem b10_4 : T 42 42 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JM 33 src_4_51 (JM 41 src_4_54 (JM 104 src_4_78 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_42_16_4))))))
private theorem b10_5 : T 42 42 16 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 29 src_5_41 (JM 49 src_5_47 (JM 114 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_42_16_5))))))
private theorem b11_1 : T 43 43 16 1 0 := JAF 78 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_1)
private theorem b11_2 : T 43 43 16 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 82 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_2)))))
private theorem b11_3 : T 43 43 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JM 49 src_3_31 (JM 90 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_3))))))
private theorem b11_4 : T 43 43 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JM 34 src_4_54 (JM 45 src_4_60 (JM 98 src_4_84 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_43_16_4)))))))
private theorem b11_5 : T 43 43 16 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 29 src_5_41 (JM 45 src_5_47 (JM 106 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_43_16_5))))))
private theorem b12_1 : T 44 45 16 1 0 := JAF 76 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_1)
private theorem b12_2 : T 44 45 16 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 78 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_2)))))
private theorem b12_3 : T 44 45 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JM 49 src_3_38 (JM 84 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_3)))))))
private theorem b12_4 : T 44 45 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 35 src_4_54 (JM 45 src_4_63 (JM 92 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_4)))))))
private theorem b12_5 : T 44 45 16 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JM 30 src_5_41 (JM 45 src_5_51 (JM 98 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_44_16_5))))))
private theorem b13_1 : T 46 47 17 1 0 := JAF 72 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_1)
private theorem b13_2 : T 46 47 17 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 76 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_2)))))
private theorem b13_3 : T 46 47 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 80 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_3)))))))
private theorem b13_4 : T 46 47 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JM 45 src_4_69 (JM 86 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_4))))))))
private theorem b13_5 : T 46 47 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JM 34 src_5_47 (JM 49 src_5_77 (JM 92 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_46_17_5)))))))
private theorem b14_1 : T 48 49 17 1 0 := JAF 68 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_48_17_1)
private theorem b14_2 : T 48 49 17 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 70 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_2)))))
private theorem b14_3 : T 48 49 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 74 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_3))))))))
private theorem b14_4 : T 48 49 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JS 39 src_4_69 (JM 45 src_4_76 (JM 78 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_4)))))))))
private theorem b14_5 : T 48 49 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 30 src_5_41 (JS 32 src_5_51 (JM 33 src_5_65 (JM 37 src_5_70 (JM 49 src_5_97 (JM 80 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_48_17_5)))))))))
private theorem b15_1 : T 50 51 17 1 0 := JAF 64 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_50_17_1)
private theorem b15_2 : T 50 51 17 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (join (PL ⟨50,51,17,2,63,some 66,257329,[src_2_47,src_2_50],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_2)))))
private theorem b15_3 : T 50 51 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 68 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_3))))))))
private theorem b15_4 : T 50 51 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JS 39 src_4_69 (JM 45 src_4_76 (JM 70 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_4)))))))))
private theorem b15_5 : T 50 51 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JM 35 src_5_80 (JM 36 src_5_85 (JM 39 src_5_92 (JM 49 src_5_103 (JM 72 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_50_17_5)))))))))))))
private theorem b16_1 : T 52 53 18 1 0 := JAF 62 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_52_18_1)
private theorem b16_2 : T 52 53 18 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (join (PL ⟨52,53,18,2,63,some 66,257329,[src_2_47,src_2_50],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_2)))))
private theorem b16_3 : T 52 53 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 66 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_3))))))))
private theorem b16_4 : T 52 53 18 4 0 := JO 31 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JM 49 src_4_84 (JM 68 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_4)))))))))
private theorem b16_5 : T 52 53 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JM 37 src_5_92 (JM 39 src_5_97 (JM 41 src_5_103 (JM 49 src_5_107 (JM 68 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_52_18_5)))))))))))))))
private theorem b17_1 : T 54 55 18 1 0 := JAF 60 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_54_18_1)
private theorem b17_2 : T 54 55 18 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_2))))
private theorem b17_3 : T 54 55 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_3)))))))
private theorem b17_4 : T 54 55 18 4 0 := JO 31 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JM 49 src_4_84 (JM 64 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_4)))))))))
private theorem b17_5 : T 54 55 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JS 37 src_5_92 (JM 39 src_5_97 (JM 45 src_5_103 (JM 62 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_54_18_5))))))))))))))
private theorem b18_1 : T 56 57 18 1 0 := JAF 58 (L0 lb0 lb0_ok 251000 8000 Leaves.lf_56_18_1)
private theorem b18_2 : T 56 57 18 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 60 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_2))))
private theorem b18_3 : T 56 57 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JS 60 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_3)))))))
private theorem b18_4 : T 56 57 18 4 0 := JO 31 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JS 49 src_4_84 (JM 60 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_4)))))))))
private theorem b18_5 : T 56 57 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JS 37 src_5_92 (JS 39 src_5_97 (JM 41 src_5_103 (JM 45 src_5_107 (JM 54 src_5_114 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_56_18_5)))))))))))))))
private theorem b19_1 : T 58 59 19 1 0 := JAF 56 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_58_19_1)
private theorem b19_2 : T 58 59 19 2 0 := JO 41 (JS 42 src_2_27 (JS 45 src_2_34 (JS 49 src_2_36 (JS 58 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_2)))))
private theorem b19_3 : T 58 59 19 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JS 58 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_3)))))))
private theorem b19_4 : T 58 59 19 4 0 := JO 31 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JS 49 src_4_84 (JM 58 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_4)))))))))
private theorem b20_1 : T 60 950 19 1 0 := JAF 54 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_60_19_1)
private theorem b20_2 : T 60 950 19 2 0 := JO 42 (join (PL ⟨60,950,19,2,43,some 45,257329,[src_2_29,src_2_34],.surface⟩) (join (PL ⟨60,950,19,2,46,some 50,257329,[src_2_29,src_2_36],.surface⟩) (join (PL ⟨60,950,19,2,51,some 56,257329,[src_2_42,src_2_39],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_2))))
private theorem b20_3 : T 60 950 19 3 0 := JO 39 (join (PL ⟨60,950,19,3,40,some 42,385994,[src_3_25,src_3_30],.surface⟩) (join (PL ⟨60,950,19,3,43,some 45,385994,[src_3_33,src_3_31],.surface⟩) (join (PL ⟨60,950,19,3,46,some 50,385994,[src_3_33,src_3_38],.surface⟩) (join (PL ⟨60,950,19,3,51,some 56,385994,[src_3_44,src_3_40],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_3)))))
private theorem b20_4 : T 60 950 19 4 0 := JO 32 (join (PL ⟨60,950,19,4,33,some 33,514659,[src_4_46,src_4_51],.surface⟩) (join (PL ⟨60,950,19,4,34,some 34,514659,[src_4_46,src_4_54],.surface⟩) (join (PL ⟨60,950,19,4,35,some 36,514659,[src_4_55,src_4_60],.surface⟩) (join (PL ⟨60,950,19,4,37,some 39,514659,[src_4_64,src_4_69],.surface⟩) (join (PL ⟨60,950,19,4,40,some 42,514659,[src_4_72,src_4_76],.surface⟩) (join (PL ⟨60,950,19,4,43,some 45,514659,[src_4_80,src_4_78],.surface⟩) (join (PL ⟨60,950,19,4,46,some 49,514659,[src_4_80,src_4_84],.surface⟩) (join (PL ⟨60,950,19,4,50,some 50,514659,[src_4_80,src_4_86],.surface⟩) (join (PL ⟨60,950,19,4,51,some 54,514659,[src_4_89,src_4_86],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_4))))))))))
theorem catalogue : Catalogue book_17 mWidY_17 mDeg_17 := by
  intro b a hpos hmax
  fin_cases b
  · change a ≤ 7 at hmax; interval_cases a
    · exact b0_1
    · exact b0_2
    · exact b0_3
    · exact b0_4
    · exact b0_5
    · exact b0_6
    · exact b0_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b1_1
    · exact b1_2
    · exact b1_3
    · exact b1_4
    · exact b1_5
    · exact b1_6
    · exact b1_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b2_1
    · exact b2_2
    · exact b2_3
    · exact b2_4
    · exact b2_5
    · exact b2_6
    · exact b2_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b3_1
    · exact b3_2
    · exact b3_3
    · exact b3_4
    · exact b3_5
    · exact b3_6
    · exact b3_7
  · change a ≤ 6 at hmax; interval_cases a
    · exact b4_1
    · exact b4_2
    · exact b4_3
    · exact b4_4
    · exact b4_5
    · exact b4_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b5_1
    · exact b5_2
    · exact b5_3
    · exact b5_4
    · exact b5_5
    · exact b5_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b6_1
    · exact b6_2
    · exact b6_3
    · exact b6_4
    · exact b6_5
    · exact b6_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b7_1
    · exact b7_2
    · exact b7_3
    · exact b7_4
    · exact b7_5
    · exact b7_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b8_1
    · exact b8_2
    · exact b8_3
    · exact b8_4
    · exact b8_5
    · exact b8_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b9_1
    · exact b9_2
    · exact b9_3
    · exact b9_4
    · exact b9_5
    · exact b9_6
  · change a ≤ 5 at hmax; interval_cases a
    · exact b10_1
    · exact b10_2
    · exact b10_3
    · exact b10_4
    · exact b10_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b11_1
    · exact b11_2
    · exact b11_3
    · exact b11_4
    · exact b11_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b12_1
    · exact b12_2
    · exact b12_3
    · exact b12_4
    · exact b12_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b13_1
    · exact b13_2
    · exact b13_3
    · exact b13_4
    · exact b13_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b14_1
    · exact b14_2
    · exact b14_3
    · exact b14_4
    · exact b14_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b15_1
    · exact b15_2
    · exact b15_3
    · exact b15_4
    · exact b15_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b16_1
    · exact b16_2
    · exact b16_3
    · exact b16_4
    · exact b16_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b17_1
    · exact b17_2
    · exact b17_3
    · exact b17_4
    · exact b17_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b18_1
    · exact b18_2
    · exact b18_3
    · exact b18_4
    · exact b18_5
  · change a ≤ 4 at hmax; interval_cases a
    · exact b19_1
    · exact b19_2
    · exact b19_3
    · exact b19_4
  · change a ≤ 4 at hmax; interval_cases a
    · exact b20_1
    · exact b20_2
    · exact b20_3
    · exact b20_4
end Book_17

private theorem small_17 : pricesS2 target book_17 mWidY_17 31 = true := by decide +kernel

theorem count_17 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_17.fee book_17.ordinateCredit book_17.seedCredit mDeg_17 book_17.seedMass mWidY_17)
    (loH : 2388 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2406)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274794853391355137 :=
  count_catalogue Book_17.catalogue small_17 (by decide) F Crt P loH hiH noPole res

def book_18 : Book := ⟨169260243701265823, 5295, 32174906442000, 1308103146430⟩
abbrev mWidY_18 : ℕ := 3023
abbrev mDeg_18 : ℕ := 950

namespace Book_18
private abbrev T := Tail env 2388 2406 target book_18 mWidY_18 mDeg_18
private theorem PL (b : Row env 2388 2406)
    (ok : b.check target book_18 mWidY_18 mDeg_18 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2388 2406 target book_18 mWidY_18 mDeg_18 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2406 2388 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2388) ≤ bk.shape.m * 179623 := by decide) (h7 : bk.shape.J < 131071 - 2406 := by decide)
    (h8 : bk.shape.m * 179623 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179623 := by decide) :
    Done env 2388 2406 target book_18 mWidY_18 mDeg_18 r :=
  power_rect_bank (env := env) (first := 2388) (last := 2406) (target := target) (m := book_18) (mWidY := mWidY_18) (g := mDeg_18) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_18 mWidY_18 mDeg_18 e0 c a s1 = true := by decide +kernel) :
    Done env 2388 2406 target book_18 mWidY_18 mDeg_18 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_18) (mWidY := mWidY_18) (g := mDeg_18) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem JM {e0 e1 c a s0 : ℕ} (s1 : ℕ) (sr : Source env 2388 2406) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.marked⟩ : Row env 2388 2406).check target book_18 mWidY_18 mDeg_18 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.marked⟩ ok wt trivial) tl
private theorem JS {e0 e1 c a s0 : ℕ} (s1 : ℕ) (sr : Source env 2388 2406) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.surface⟩ : Row env 2388 2406).check target book_18 mWidY_18 mDeg_18 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.surface⟩ ok wt trivial) tl
private theorem JA {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.ambient⟩ : Row env 2388 2406).check target book_18 mWidY_18 mDeg_18 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.ambient⟩ ok wt trivial) tl
private theorem JAF {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.affine⟩ : Row env 2388 2406).check target book_18 mWidY_18 mDeg_18 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.affine⟩ ok wt trivial) tl
private theorem JO {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_18 mWidY_18 mDeg_18 e0 c a s1 = true := by decide +kernel) : T e0 e1 c a s0 :=
  join (O2 e0 e1 c a s0 s1 h1 h2 h3 h4 h5) tl
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128665 - 1) loS shS)) 2406 2388 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2388) ≤ bk.shape.m * 179623 := by decide) (h7 : bk.shape.J < 131071 - 2406 := by decide)
    (h8 : bk.shape.m * 179623 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179623 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128665 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b0_1 : T 32 32 14 1 0 := JAF 140 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_32_14_1)
private theorem b0_2 : T 32 32 14 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 178 src_2_50 (L0 lb4 lb4_ok 244000 15000 Leaves.lf_32_14_2)))))
private theorem b0_3 : T 32 32 14 3 0 := JO 34 (JM 35 src_3_18 (JM 49 src_3_19 (JM 220 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_32_14_3))))
private theorem b0_4 : T 32 32 14 4 0 := JO 27 (JM 30 src_4_29 (JM 62 src_4_38 (JM 290 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_32_14_4))))
private theorem b0_5 : T 32 32 14 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 45 src_5_32 (JM 139 src_5_114 (JM 402 src_5_148 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_32_14_5))))))
private theorem b0_6 : T 32 32 14 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 582 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_32_14_6))))))))))
private theorem b0_7 : T 32 32 14 7 0 := JA 0 (JM 11 src_7_9 (JM 27 src_7_24 (JM 49 src_7_80 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 982 src_7_288 (L0 lb1 lb1_ok 184000 75000 Leaves.lf_32_14_7))))))))))
private theorem b1_1 : T 33 33 15 1 0 := JAF 140 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_33_15_1)
private theorem b1_2 : T 33 33 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 178 src_2_50 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_33_15_2)))))
private theorem b1_3 : T 33 33 15 3 0 := JO 35 (JM 36 src_3_19 (JM 49 src_3_23 (JM 218 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_33_15_3))))
private theorem b1_4 : T 33 33 15 4 0 := JO 27 (JM 31 src_4_29 (JM 62 src_4_44 (JM 284 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_33_15_4))))
private theorem b1_5 : T 33 33 15 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 45 src_5_32 (JM 139 src_5_114 (JM 394 src_5_148 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_33_15_5))))))
private theorem b1_6 : T 33 33 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 564 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_33_15_6))))))))))
private theorem b1_7 : T 33 33 15 7 0 := JA 0 (JS 11 src_7_9 (JM 27 src_7_24 (JM 49 src_7_80 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 938 src_7_288 (L0 lb1 lb1_ok 184000 75000 Leaves.lf_33_15_7))))))))))
private theorem b2_1 : T 34 34 15 1 0 := JAF 126 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_34_15_1)
private theorem b2_2 : T 34 34 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 154 src_2_50 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_34_15_2)))))
private theorem b2_3 : T 34 34 15 3 0 := JO 35 (JM 36 src_3_19 (JM 49 src_3_23 (JM 188 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_34_15_3))))
private theorem b2_4 : T 34 34 15 4 0 := JO 27 (JM 29 src_4_29 (JM 31 src_4_34 (JM 62 src_4_44 (JM 230 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_34_15_4)))))
private theorem b2_5 : T 34 34 15 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 37 src_5_35 (JM 108 src_5_95 (JM 306 src_5_141 (L0 lb0 lb0_ok 231000 28000 Leaves.lf_34_15_5))))))
private theorem b2_6 : T 34 34 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 404 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_34_15_6))))))))))
private theorem b2_7 : T 34 34 15 7 0 := JA 0 (JS 11 src_7_9 (JM 15 src_7_24 (JM 23 src_7_37 (JM 33 src_7_66 (JM 49 src_7_137 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 596 src_7_286 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_34_15_7))))))))))))
private theorem b3_1 : T 35 35 15 1 0 := JAF 114 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_35_15_1)
private theorem b3_2 : T 35 35 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 136 src_2_50 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_35_15_2)))))
private theorem b3_3 : T 35 35 15 3 0 := JO 35 (JM 36 src_3_19 (JM 37 src_3_23 (JM 49 src_3_24 (JM 168 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_3)))))
private theorem b3_4 : T 35 35 15 4 0 := JO 27 (JM 29 src_4_29 (JM 30 src_4_34 (JM 49 src_4_38 (JM 194 src_4_86 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_4)))))
private theorem b3_5 : T 35 35 15 5 0 := JO 19 (JM 23 src_5_27 (JM 30 src_5_35 (JM 74 src_5_51 (JM 244 src_5_130 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_5)))))
private theorem b3_6 : T 35 35 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 316 src_6_234 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_35_15_6)))))))))
private theorem b3_7 : T 35 35 15 7 0 := JA 0 (JS 11 src_7_9 (JM 15 src_7_24 (JM 19 src_7_37 (JM 23 src_7_52 (JM 30 src_7_66 (JM 39 src_7_106 (JM 49 src_7_185 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 414 src_7_286 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_35_15_7))))))))))))))
private theorem b4_1 : T 36 36 15 1 0 := JAF 106 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_36_15_1)
private theorem b4_2 : T 36 36 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 124 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_36_15_2)))))
private theorem b4_3 : T 36 36 15 3 0 := JO 36 (JM 37 src_3_23 (JM 49 src_3_24 (JM 148 src_3_40 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_36_15_3))))
private theorem b4_4 : T 36 36 15 4 0 := JO 29 (JM 30 src_4_34 (JM 45 src_4_38 (JM 170 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_36_15_4))))
private theorem b4_5 : T 36 36 15 5 0 := JO 19 (JM 23 src_5_27 (JM 32 src_5_35 (JM 74 src_5_65 (JM 202 src_5_130 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_36_15_5)))))
private theorem b4_6 : T 36 36 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 27 src_6_37 (JM 41 src_6_55 (JM 74 src_6_159 (JM 139 src_6_196 (JM 256 src_6_220 (L0 lb0 lb0_ok 231000 28000 Leaves.lf_36_15_6)))))))))
private theorem b5_1 : T 37 37 15 1 0 := JAF 98 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_37_15_1)
private theorem b5_2 : T 37 37 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 112 src_2_50 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_37_15_2))))))
private theorem b5_3 : T 37 37 15 3 0 := JO 36 (JM 37 src_3_23 (JM 45 src_3_24 (JM 132 src_3_38 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_37_15_3))))
private theorem b5_4 : T 37 37 15 4 0 := JO 29 (JM 31 src_4_34 (JM 45 src_4_44 (JM 152 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_4))))
private theorem b5_5 : T 37 37 15 5 0 := JO 19 (JM 23 src_5_27 (JM 29 src_5_35 (JM 62 src_5_47 (JM 174 src_5_128 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_5)))))
private theorem b5_6 : T 37 37 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 139 src_6_196 (JM 210 src_6_220 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_6))))))))))
private theorem b6_1 : T 38 38 15 1 0 := JAF 92 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_38_15_1)
private theorem b6_2 : T 38 38 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 104 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_38_15_2))))))
private theorem b6_3 : T 38 38 15 3 0 := JO 36 (JS 37 src_3_23 (JM 39 src_3_24 (JM 45 src_3_30 (JM 120 src_3_38 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_38_15_3)))))
private theorem b6_4 : T 38 38 15 4 0 := JO 29 (JM 30 src_4_34 (JM 32 src_4_38 (JM 45 src_4_50 (JM 138 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_4)))))
private theorem b6_5 : T 38 38 15 5 0 := JO 19 (JM 23 src_5_27 (JM 29 src_5_35 (JM 62 src_5_47 (JM 154 src_5_128 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_5)))))
private theorem b6_6 : T 38 38 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 139 src_6_196 (JM 178 src_6_220 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_6))))))))))
private theorem b7_1 : T 39 39 15 1 0 := JAF 88 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_39_15_1)
private theorem b7_2 : T 39 39 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 98 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_39_15_2))))))
private theorem b7_3 : T 39 39 15 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 45 src_3_30 (JM 110 src_3_38 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_39_15_3)))))
private theorem b7_4 : T 39 39 15 4 0 := JO 30 (JM 32 src_4_38 (JM 45 src_4_50 (JM 126 src_4_84 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_39_15_4))))
private theorem b7_5 : T 39 39 15 5 0 := JO 19 (JM 23 src_5_27 (JM 27 src_5_35 (JM 49 src_5_41 (JM 138 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_39_15_5)))))
private theorem b7_6 : T 39 39 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 108 src_6_196 (JM 154 src_6_211 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_39_15_6))))))))))
private theorem b8_1 : T 40 40 15 1 0 := JAF 84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_1)
private theorem b8_2 : T 40 40 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 92 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_2))))))
private theorem b8_3 : T 40 40 15 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 45 src_3_30 (JM 102 src_3_38 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_3)))))
private theorem b8_4 : T 40 40 15 4 0 := JO 30 (JM 31 src_4_38 (JM 32 src_4_44 (JM 41 src_4_50 (JM 114 src_4_78 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_40_15_4)))))
private theorem b8_5 : T 40 40 15 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 45 src_5_41 (JM 124 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_40_15_5)))))
private theorem b8_6 : T 40 40 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 136 src_6_196 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_40_15_6)))))))))
private theorem b9_1 : T 41 41 16 1 0 := JAF 84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_1)
private theorem b9_2 : T 41 41 16 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 92 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_2))))))
private theorem b9_3 : T 41 41 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 49 src_3_30 (JM 102 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_3)))))
private theorem b9_4 : T 41 41 16 4 0 := JO 30 (JS 31 src_4_38 (JM 33 src_4_44 (JM 45 src_4_53 (JM 114 src_4_84 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_41_16_4)))))
private theorem b9_5 : T 41 41 16 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 49 src_5_41 (JM 124 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_41_16_5)))))
private theorem b9_6 : T 41 41 16 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JS 19 src_6_27 (JM 23 src_6_37 (JM 30 src_6_46 (JM 45 src_6_74 (JM 74 src_6_174 (JM 134 src_6_196 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_41_16_6)))))))))
private theorem b10_1 : T 42 42 16 1 0 := JAF 80 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_42_16_1)
private theorem b10_2 : T 42 42 16 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 86 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_42_16_2)))))
private theorem b10_3 : T 42 42 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JM 49 src_3_31 (JM 94 src_3_40 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_42_16_3))))))
private theorem b10_4 : T 42 42 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JM 33 src_4_51 (JM 41 src_4_54 (JM 104 src_4_78 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_42_16_4))))))
private theorem b10_5 : T 42 42 16 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 29 src_5_41 (JM 49 src_5_47 (JM 114 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_42_16_5))))))
private theorem b11_1 : T 43 43 16 1 0 := JAF 78 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_1)
private theorem b11_2 : T 43 43 16 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 82 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_2)))))
private theorem b11_3 : T 43 43 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JM 49 src_3_31 (JM 90 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_3))))))
private theorem b11_4 : T 43 43 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JM 34 src_4_54 (JM 45 src_4_60 (JM 98 src_4_84 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_43_16_4)))))))
private theorem b11_5 : T 43 43 16 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 29 src_5_41 (JM 45 src_5_47 (JM 106 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_43_16_5))))))
private theorem b12_1 : T 44 45 16 1 0 := JAF 76 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_1)
private theorem b12_2 : T 44 45 16 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 78 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_2)))))
private theorem b12_3 : T 44 45 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JM 49 src_3_38 (JM 84 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_3)))))))
private theorem b12_4 : T 44 45 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 35 src_4_54 (JM 45 src_4_63 (JM 92 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_4)))))))
private theorem b12_5 : T 44 45 16 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JM 30 src_5_41 (JM 45 src_5_51 (JM 98 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_44_16_5))))))
private theorem b13_1 : T 46 47 17 1 0 := JAF 72 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_1)
private theorem b13_2 : T 46 47 17 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 76 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_2)))))
private theorem b13_3 : T 46 47 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 80 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_3)))))))
private theorem b13_4 : T 46 47 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JM 45 src_4_69 (JM 86 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_4))))))))
private theorem b13_5 : T 46 47 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JM 34 src_5_47 (JM 49 src_5_77 (JM 92 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_46_17_5)))))))
private theorem b14_1 : T 48 49 17 1 0 := JAF 68 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_48_17_1)
private theorem b14_2 : T 48 49 17 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 70 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_2)))))
private theorem b14_3 : T 48 49 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 74 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_3))))))))
private theorem b14_4 : T 48 49 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JS 39 src_4_69 (JM 45 src_4_76 (JM 78 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_4)))))))))
private theorem b14_5 : T 48 49 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 30 src_5_41 (JS 32 src_5_51 (JM 33 src_5_65 (JM 37 src_5_70 (JM 49 src_5_97 (JM 80 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_48_17_5)))))))))
private theorem b15_1 : T 50 51 17 1 0 := JAF 64 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_50_17_1)
private theorem b15_2 : T 50 51 17 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (join (PL ⟨50,51,17,2,63,some 66,257329,[src_2_47,src_2_50],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_2)))))
private theorem b15_3 : T 50 51 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 68 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_3))))))))
private theorem b15_4 : T 50 51 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JS 39 src_4_69 (JM 45 src_4_76 (JM 70 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_4)))))))))
private theorem b15_5 : T 50 51 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JM 35 src_5_80 (JM 36 src_5_85 (JM 39 src_5_92 (JM 49 src_5_103 (JM 72 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_50_17_5)))))))))))))
private theorem b16_1 : T 52 53 18 1 0 := JAF 62 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_52_18_1)
private theorem b16_2 : T 52 53 18 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (join (PL ⟨52,53,18,2,63,some 66,257329,[src_2_47,src_2_50],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_2)))))
private theorem b16_3 : T 52 53 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 66 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_3))))))))
private theorem b16_4 : T 52 53 18 4 0 := JO 31 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JM 49 src_4_84 (JM 68 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_4)))))))))
private theorem b16_5 : T 52 53 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JM 37 src_5_92 (JM 39 src_5_97 (JM 41 src_5_103 (JM 49 src_5_107 (JM 68 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_52_18_5)))))))))))))))
private theorem b17_1 : T 54 55 18 1 0 := JAF 60 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_54_18_1)
private theorem b17_2 : T 54 55 18 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_2))))
private theorem b17_3 : T 54 55 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_3)))))))
private theorem b17_4 : T 54 55 18 4 0 := JO 31 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JM 49 src_4_84 (JM 64 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_4)))))))))
private theorem b17_5 : T 54 55 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JS 37 src_5_92 (JM 39 src_5_97 (JM 45 src_5_103 (JM 62 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_54_18_5))))))))))))))
private theorem b18_1 : T 56 57 18 1 0 := JAF 58 (L0 lb0 lb0_ok 251000 8000 Leaves.lf_56_18_1)
private theorem b18_2 : T 56 57 18 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 60 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_2))))
private theorem b18_3 : T 56 57 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JS 60 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_3)))))))
private theorem b18_4 : T 56 57 18 4 0 := JO 31 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JS 49 src_4_84 (JM 60 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_4)))))))))
private theorem b18_5 : T 56 57 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JS 37 src_5_92 (JS 39 src_5_97 (JM 41 src_5_103 (JM 45 src_5_107 (JM 54 src_5_114 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_56_18_5)))))))))))))))
private theorem b19_1 : T 58 59 19 1 0 := JAF 56 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_58_19_1)
private theorem b19_2 : T 58 59 19 2 0 := JO 41 (JS 42 src_2_27 (JS 45 src_2_34 (JS 49 src_2_36 (JS 58 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_2)))))
private theorem b19_3 : T 58 59 19 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JS 58 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_3)))))))
private theorem b19_4 : T 58 59 19 4 0 := JO 31 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JS 49 src_4_84 (JM 58 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_4)))))))))
private theorem b20_1 : T 60 950 19 1 0 := JAF 54 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_60_19_1)
private theorem b20_2 : T 60 950 19 2 0 := JO 42 (join (PL ⟨60,950,19,2,43,some 45,257329,[src_2_29,src_2_34],.surface⟩) (join (PL ⟨60,950,19,2,46,some 50,257329,[src_2_29,src_2_36],.surface⟩) (join (PL ⟨60,950,19,2,51,some 56,257329,[src_2_42,src_2_39],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_2))))
private theorem b20_3 : T 60 950 19 3 0 := JO 39 (join (PL ⟨60,950,19,3,40,some 42,385994,[src_3_25,src_3_30],.surface⟩) (join (PL ⟨60,950,19,3,43,some 45,385994,[src_3_33,src_3_31],.surface⟩) (join (PL ⟨60,950,19,3,46,some 50,385994,[src_3_33,src_3_38],.surface⟩) (join (PL ⟨60,950,19,3,51,some 56,385994,[src_3_44,src_3_40],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_3)))))
private theorem b20_4 : T 60 950 19 4 0 := JO 32 (join (PL ⟨60,950,19,4,33,some 33,514659,[src_4_46,src_4_51],.surface⟩) (join (PL ⟨60,950,19,4,34,some 34,514659,[src_4_46,src_4_54],.surface⟩) (join (PL ⟨60,950,19,4,35,some 36,514659,[src_4_55,src_4_60],.surface⟩) (join (PL ⟨60,950,19,4,37,some 39,514659,[src_4_64,src_4_69],.surface⟩) (join (PL ⟨60,950,19,4,40,some 42,514659,[src_4_72,src_4_76],.surface⟩) (join (PL ⟨60,950,19,4,43,some 45,514659,[src_4_80,src_4_78],.surface⟩) (join (PL ⟨60,950,19,4,46,some 49,514659,[src_4_80,src_4_84],.surface⟩) (join (PL ⟨60,950,19,4,50,some 50,514659,[src_4_80,src_4_86],.surface⟩) (join (PL ⟨60,950,19,4,51,some 54,514659,[src_4_89,src_4_86],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_4))))))))))
theorem catalogue : Catalogue book_18 mWidY_18 mDeg_18 := by
  intro b a hpos hmax
  fin_cases b
  · change a ≤ 7 at hmax; interval_cases a
    · exact b0_1
    · exact b0_2
    · exact b0_3
    · exact b0_4
    · exact b0_5
    · exact b0_6
    · exact b0_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b1_1
    · exact b1_2
    · exact b1_3
    · exact b1_4
    · exact b1_5
    · exact b1_6
    · exact b1_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b2_1
    · exact b2_2
    · exact b2_3
    · exact b2_4
    · exact b2_5
    · exact b2_6
    · exact b2_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b3_1
    · exact b3_2
    · exact b3_3
    · exact b3_4
    · exact b3_5
    · exact b3_6
    · exact b3_7
  · change a ≤ 6 at hmax; interval_cases a
    · exact b4_1
    · exact b4_2
    · exact b4_3
    · exact b4_4
    · exact b4_5
    · exact b4_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b5_1
    · exact b5_2
    · exact b5_3
    · exact b5_4
    · exact b5_5
    · exact b5_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b6_1
    · exact b6_2
    · exact b6_3
    · exact b6_4
    · exact b6_5
    · exact b6_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b7_1
    · exact b7_2
    · exact b7_3
    · exact b7_4
    · exact b7_5
    · exact b7_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b8_1
    · exact b8_2
    · exact b8_3
    · exact b8_4
    · exact b8_5
    · exact b8_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b9_1
    · exact b9_2
    · exact b9_3
    · exact b9_4
    · exact b9_5
    · exact b9_6
  · change a ≤ 5 at hmax; interval_cases a
    · exact b10_1
    · exact b10_2
    · exact b10_3
    · exact b10_4
    · exact b10_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b11_1
    · exact b11_2
    · exact b11_3
    · exact b11_4
    · exact b11_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b12_1
    · exact b12_2
    · exact b12_3
    · exact b12_4
    · exact b12_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b13_1
    · exact b13_2
    · exact b13_3
    · exact b13_4
    · exact b13_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b14_1
    · exact b14_2
    · exact b14_3
    · exact b14_4
    · exact b14_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b15_1
    · exact b15_2
    · exact b15_3
    · exact b15_4
    · exact b15_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b16_1
    · exact b16_2
    · exact b16_3
    · exact b16_4
    · exact b16_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b17_1
    · exact b17_2
    · exact b17_3
    · exact b17_4
    · exact b17_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b18_1
    · exact b18_2
    · exact b18_3
    · exact b18_4
    · exact b18_5
  · change a ≤ 4 at hmax; interval_cases a
    · exact b19_1
    · exact b19_2
    · exact b19_3
    · exact b19_4
  · change a ≤ 4 at hmax; interval_cases a
    · exact b20_1
    · exact b20_2
    · exact b20_3
    · exact b20_4
end Book_18

private theorem small_18 : pricesS2 target book_18 mWidY_18 31 = true := by decide +kernel

theorem count_18 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_18.fee book_18.ordinateCredit book_18.seedCredit mDeg_18 book_18.seedMass mWidY_18)
    (loH : 2388 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2406)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274794853391355137 :=
  count_catalogue Book_18.catalogue small_18 (by decide) F Crt P loH hiH noPole res

def book_19 : Book := ⟨156748379738693843, 9919, 32174906442000, 1609479943130⟩
abbrev mWidY_19 : ℕ := 7166
abbrev mDeg_19 : ℕ := 594

namespace Book_19
private abbrev T := Tail env 2388 2406 target book_19 mWidY_19 mDeg_19
private theorem PL (b : Row env 2388 2406)
    (ok : b.check target book_19 mWidY_19 mDeg_19 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2388 2406 target book_19 mWidY_19 mDeg_19 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2406 2388 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2388) ≤ bk.shape.m * 179623 := by decide) (h7 : bk.shape.J < 131071 - 2406 := by decide)
    (h8 : bk.shape.m * 179623 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179623 := by decide) :
    Done env 2388 2406 target book_19 mWidY_19 mDeg_19 r :=
  power_rect_bank (env := env) (first := 2388) (last := 2406) (target := target) (m := book_19) (mWidY := mWidY_19) (g := mDeg_19) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_19 mWidY_19 mDeg_19 e0 c a s1 = true := by decide +kernel) :
    Done env 2388 2406 target book_19 mWidY_19 mDeg_19 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_19) (mWidY := mWidY_19) (g := mDeg_19) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem JM {e0 e1 c a s0 : ℕ} (s1 : ℕ) (sr : Source env 2388 2406) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.marked⟩ : Row env 2388 2406).check target book_19 mWidY_19 mDeg_19 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.marked⟩ ok wt trivial) tl
private theorem JS {e0 e1 c a s0 : ℕ} (s1 : ℕ) (sr : Source env 2388 2406) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.surface⟩ : Row env 2388 2406).check target book_19 mWidY_19 mDeg_19 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.surface⟩ ok wt trivial) tl
private theorem JA {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.ambient⟩ : Row env 2388 2406).check target book_19 mWidY_19 mDeg_19 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.ambient⟩ ok wt trivial) tl
private theorem JAF {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.affine⟩ : Row env 2388 2406).check target book_19 mWidY_19 mDeg_19 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.affine⟩ ok wt trivial) tl
private theorem JO {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_19 mWidY_19 mDeg_19 e0 c a s1 = true := by decide +kernel) : T e0 e1 c a s0 :=
  join (O2 e0 e1 c a s0 s1 h1 h2 h3 h4 h5) tl
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128665 - 1) loS shS)) 2406 2388 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2388) ≤ bk.shape.m * 179623 := by decide) (h7 : bk.shape.J < 131071 - 2406 := by decide)
    (h8 : bk.shape.m * 179623 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179623 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128665 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b0_1 : T 32 32 14 1 0 := JAF 140 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_32_14_1)
private theorem b0_2 : T 32 32 14 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 178 src_2_50 (L0 lb4 lb4_ok 244000 15000 Leaves.lf_32_14_2))))))
private theorem b0_3 : T 32 32 14 3 0 := JO 34 (JM 35 src_3_18 (JM 49 src_3_19 (JM 220 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_32_14_3))))
private theorem b0_4 : T 32 32 14 4 0 := JO 27 (JM 30 src_4_29 (JM 62 src_4_38 (JM 290 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_32_14_4))))
private theorem b0_5 : T 32 32 14 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 45 src_5_32 (JM 139 src_5_114 (JM 402 src_5_148 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_32_14_5))))))
private theorem b0_6 : T 32 32 14 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 582 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_32_14_6))))))))))
private theorem b0_7 : T 32 32 14 7 0 := JA 0 (JM 11 src_7_9 (JM 27 src_7_24 (JM 49 src_7_80 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 982 src_7_288 (L0 lb1 lb1_ok 184000 75000 Leaves.lf_32_14_7))))))))))
private theorem b1_1 : T 33 33 15 1 0 := JAF 140 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_33_15_1)
private theorem b1_2 : T 33 33 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 178 src_2_50 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_33_15_2))))))
private theorem b1_3 : T 33 33 15 3 0 := JO 35 (JM 36 src_3_19 (JM 49 src_3_23 (JM 218 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_33_15_3))))
private theorem b1_4 : T 33 33 15 4 0 := JO 27 (JM 31 src_4_29 (JM 62 src_4_44 (JM 284 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_33_15_4))))
private theorem b1_5 : T 33 33 15 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 45 src_5_32 (JM 139 src_5_114 (JM 394 src_5_148 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_33_15_5))))))
private theorem b1_6 : T 33 33 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 564 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_33_15_6))))))))))
private theorem b1_7 : T 33 33 15 7 0 := JA 0 (JS 11 src_7_9 (JM 15 src_7_24 (JM 27 src_7_37 (JM 49 src_7_80 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 938 src_7_288 (L0 lb1 lb1_ok 184000 75000 Leaves.lf_33_15_7)))))))))))
private theorem b2_1 : T 34 34 15 1 0 := JAF 126 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_34_15_1)
private theorem b2_2 : T 34 34 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 154 src_2_50 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_34_15_2))))))
private theorem b2_3 : T 34 34 15 3 0 := JO 35 (JM 36 src_3_19 (JM 49 src_3_23 (JM 188 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_34_15_3))))
private theorem b2_4 : T 34 34 15 4 0 := JO 27 (JM 29 src_4_29 (JM 31 src_4_34 (JM 62 src_4_44 (JM 230 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_34_15_4)))))
private theorem b2_5 : T 34 34 15 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 37 src_5_35 (JM 108 src_5_95 (JM 306 src_5_141 (L0 lb0 lb0_ok 231000 28000 Leaves.lf_34_15_5))))))
private theorem b2_6 : T 34 34 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 404 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_34_15_6))))))))))
private theorem b2_7 : T 34 34 15 7 0 := JA 0 (JS 11 src_7_9 (JM 15 src_7_24 (JM 23 src_7_37 (JM 33 src_7_66 (JM 49 src_7_137 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 596 src_7_286 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_34_15_7))))))))))))
private theorem b3_1 : T 35 35 15 1 0 := JAF 114 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_35_15_1)
private theorem b3_2 : T 35 35 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 136 src_2_50 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_35_15_2))))))
private theorem b3_3 : T 35 35 15 3 0 := JO 35 (JM 36 src_3_19 (JM 37 src_3_23 (JM 49 src_3_24 (JM 168 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_3)))))
private theorem b3_4 : T 35 35 15 4 0 := JO 27 (JM 29 src_4_29 (JM 30 src_4_34 (JM 49 src_4_38 (JM 194 src_4_86 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_4)))))
private theorem b3_5 : T 35 35 15 5 0 := JO 19 (JM 23 src_5_27 (JM 30 src_5_35 (JM 74 src_5_51 (JM 244 src_5_130 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_5)))))
private theorem b3_6 : T 35 35 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 316 src_6_234 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_35_15_6)))))))))
private theorem b3_7 : T 35 35 15 7 0 := JA 0 (JS 11 src_7_9 (JM 15 src_7_24 (JM 19 src_7_37 (JM 23 src_7_52 (JM 30 src_7_66 (JM 39 src_7_106 (JM 49 src_7_185 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 414 src_7_286 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_35_15_7))))))))))))))
private theorem b4_1 : T 36 36 15 1 0 := JAF 106 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_36_15_1)
private theorem b4_2 : T 36 36 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 124 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_36_15_2)))))))
private theorem b4_3 : T 36 36 15 3 0 := JO 36 (JM 37 src_3_23 (JM 49 src_3_24 (JM 148 src_3_40 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_36_15_3))))
private theorem b4_4 : T 36 36 15 4 0 := JO 29 (JM 30 src_4_34 (JM 45 src_4_38 (JM 170 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_36_15_4))))
private theorem b4_5 : T 36 36 15 5 0 := JO 19 (JM 23 src_5_27 (JM 32 src_5_35 (JM 74 src_5_65 (JM 202 src_5_130 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_36_15_5)))))
private theorem b4_6 : T 36 36 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 27 src_6_37 (JM 41 src_6_55 (JM 74 src_6_159 (JM 139 src_6_196 (JM 256 src_6_220 (L0 lb0 lb0_ok 231000 28000 Leaves.lf_36_15_6)))))))))
private theorem b5_1 : T 37 37 15 1 0 := JAF 98 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_37_15_1)
private theorem b5_2 : T 37 37 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 112 src_2_50 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_37_15_2)))))))
private theorem b5_3 : T 37 37 15 3 0 := JO 36 (JS 37 src_3_23 (JM 45 src_3_24 (JM 132 src_3_38 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_37_15_3))))
private theorem b5_4 : T 37 37 15 4 0 := JO 29 (JM 31 src_4_34 (JM 45 src_4_44 (JM 152 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_4))))
private theorem b5_5 : T 37 37 15 5 0 := JO 19 (JM 23 src_5_27 (JM 29 src_5_35 (JM 62 src_5_47 (JM 174 src_5_128 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_5)))))
private theorem b5_6 : T 37 37 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 139 src_6_196 (JM 210 src_6_220 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_6))))))))))
private theorem b6_1 : T 38 38 15 1 0 := JAF 92 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_38_15_1)
private theorem b6_2 : T 38 38 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 104 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_38_15_2)))))))
private theorem b6_3 : T 38 38 15 3 0 := JO 36 (JS 37 src_3_23 (JM 39 src_3_24 (JM 45 src_3_30 (JM 120 src_3_38 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_38_15_3)))))
private theorem b6_4 : T 38 38 15 4 0 := JO 29 (JM 30 src_4_34 (JM 32 src_4_38 (JM 45 src_4_50 (JM 138 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_4)))))
private theorem b6_5 : T 38 38 15 5 0 := JO 19 (JM 23 src_5_27 (JM 29 src_5_35 (JM 62 src_5_47 (JM 154 src_5_128 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_5)))))
private theorem b6_6 : T 38 38 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 139 src_6_196 (JM 178 src_6_220 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_6))))))))))
private theorem b7_1 : T 39 39 15 1 0 := JAF 88 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_39_15_1)
private theorem b7_2 : T 39 39 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 98 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_39_15_2)))))))
private theorem b7_3 : T 39 39 15 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 45 src_3_30 (JM 110 src_3_38 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_39_15_3)))))
private theorem b7_4 : T 39 39 15 4 0 := JO 30 (JM 32 src_4_38 (JM 45 src_4_50 (JM 126 src_4_84 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_39_15_4))))
private theorem b7_5 : T 39 39 15 5 0 := JO 19 (JM 23 src_5_27 (JM 27 src_5_35 (JM 49 src_5_41 (JM 138 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_39_15_5)))))
private theorem b7_6 : T 39 39 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 108 src_6_196 (JM 154 src_6_211 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_39_15_6))))))))))
private theorem b8_1 : T 40 40 15 1 0 := JAF 84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_1)
private theorem b8_2 : T 40 40 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 92 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_2)))))))
private theorem b8_3 : T 40 40 15 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 45 src_3_30 (JM 102 src_3_38 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_3)))))
private theorem b8_4 : T 40 40 15 4 0 := JO 30 (JM 31 src_4_38 (JM 32 src_4_44 (JM 41 src_4_50 (JM 114 src_4_78 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_40_15_4)))))
private theorem b8_5 : T 40 40 15 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 45 src_5_41 (JM 124 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_40_15_5)))))
private theorem b8_6 : T 40 40 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 136 src_6_196 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_40_15_6)))))))))
private theorem b9_1 : T 41 41 16 1 0 := JAF 84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_1)
private theorem b9_2 : T 41 41 16 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 92 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_2)))))))
private theorem b9_3 : T 41 41 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 49 src_3_30 (JM 102 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_3)))))
private theorem b9_4 : T 41 41 16 4 0 := JO 30 (JS 31 src_4_38 (JM 33 src_4_44 (JM 45 src_4_53 (JM 114 src_4_84 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_41_16_4)))))
private theorem b9_5 : T 41 41 16 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 49 src_5_41 (JM 124 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_41_16_5)))))
private theorem b9_6 : T 41 41 16 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JS 19 src_6_27 (JM 23 src_6_37 (JM 30 src_6_46 (JM 45 src_6_74 (JM 74 src_6_174 (JM 134 src_6_196 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_41_16_6)))))))))
private theorem b10_1 : T 42 42 16 1 0 := JAF 80 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_42_16_1)
private theorem b10_2 : T 42 42 16 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 86 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_42_16_2)))))))
private theorem b10_3 : T 42 42 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JM 49 src_3_31 (JM 94 src_3_40 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_42_16_3))))))
private theorem b10_4 : T 42 42 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JM 34 src_4_51 (JM 45 src_4_60 (JM 104 src_4_84 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_42_16_4))))))
private theorem b10_5 : T 42 42 16 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 29 src_5_41 (JM 49 src_5_47 (JM 114 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_42_16_5))))))
private theorem b11_1 : T 43 43 16 1 0 := JAF 78 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_1)
private theorem b11_2 : T 43 43 16 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 82 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_2)))))))
private theorem b11_3 : T 43 43 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JM 49 src_3_31 (JM 90 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_3))))))
private theorem b11_4 : T 43 43 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JM 45 src_4_60 (JM 98 src_4_84 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_43_16_4)))))))
private theorem b11_5 : T 43 43 16 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 29 src_5_41 (JM 45 src_5_47 (JM 106 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_43_16_5))))))
private theorem b12_1 : T 44 45 16 1 0 := JAF 76 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_1)
private theorem b12_2 : T 44 45 16 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 78 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_2)))))))
private theorem b12_3 : T 44 45 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JM 49 src_3_38 (JM 84 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_3)))))))
private theorem b12_4 : T 44 45 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JM 45 src_4_69 (JM 92 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_4))))))))
private theorem b12_5 : T 44 45 16 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JM 30 src_5_41 (JM 45 src_5_51 (JM 98 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_44_16_5))))))
private theorem b13_1 : T 46 47 17 1 0 := JAF 72 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_1)
private theorem b13_2 : T 46 47 17 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 76 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_2)))))))
private theorem b13_3 : T 46 47 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 80 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_3)))))))
private theorem b13_4 : T 46 47 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JM 45 src_4_69 (JM 86 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_4))))))))
private theorem b13_5 : T 46 47 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JM 34 src_5_47 (JM 49 src_5_77 (JM 92 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_46_17_5)))))))
private theorem b14_1 : T 48 49 17 1 0 := JAF 68 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_48_17_1)
private theorem b14_2 : T 48 49 17 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 70 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_2)))))))
private theorem b14_3 : T 48 49 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 74 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_3))))))))
private theorem b14_4 : T 48 49 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JS 39 src_4_69 (JM 45 src_4_76 (JM 78 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_4)))))))))
private theorem b14_5 : T 48 49 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 30 src_5_41 (JS 32 src_5_51 (JM 33 src_5_65 (JM 37 src_5_70 (JM 49 src_5_97 (JM 80 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_48_17_5)))))))))
private theorem b15_1 : T 50 51 17 1 0 := JAF 64 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_50_17_1)
private theorem b15_2 : T 50 51 17 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (join (PL ⟨50,51,17,2,63,some 66,257329,[src_2_47,src_2_50],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_2)))))))
private theorem b15_3 : T 50 51 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 68 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_3))))))))
private theorem b15_4 : T 50 51 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JS 39 src_4_69 (JM 45 src_4_76 (JM 70 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_4)))))))))
private theorem b15_5 : T 50 51 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JM 35 src_5_80 (JM 36 src_5_85 (JM 39 src_5_92 (JM 49 src_5_103 (JM 72 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_50_17_5)))))))))))))
private theorem b16_1 : T 52 53 18 1 0 := JAF 62 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_52_18_1)
private theorem b16_2 : T 52 53 18 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (join (PL ⟨52,53,18,2,63,some 66,257329,[src_2_47,src_2_50],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_2)))))))
private theorem b16_3 : T 52 53 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 66 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_3))))))))
private theorem b16_4 : T 52 53 18 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JM 49 src_4_84 (JM 68 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_4))))))))))
private theorem b16_5 : T 52 53 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JM 37 src_5_92 (JM 39 src_5_97 (JM 41 src_5_103 (JM 49 src_5_107 (JM 68 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_52_18_5)))))))))))))))
private theorem b17_1 : T 54 55 18 1 0 := JAF 60 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_54_18_1)
private theorem b17_2 : T 54 55 18 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_2))))))
private theorem b17_3 : T 54 55 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_3)))))))
private theorem b17_4 : T 54 55 18 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JM 49 src_4_84 (JM 64 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_4))))))))))
private theorem b17_5 : T 54 55 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JS 37 src_5_92 (JM 39 src_5_97 (JM 45 src_5_103 (JM 62 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_54_18_5))))))))))))))
private theorem b18_1 : T 56 57 18 1 0 := JAF 58 (L0 lb0 lb0_ok 251000 8000 Leaves.lf_56_18_1)
private theorem b18_2 : T 56 57 18 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 60 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_2))))))
private theorem b18_3 : T 56 57 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JS 60 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_3)))))))
private theorem b18_4 : T 56 57 18 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 35 src_4_54 (JS 37 src_4_63 (JS 41 src_4_71 (JS 45 src_4_78 (JS 49 src_4_84 (JM 60 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_4))))))))))
private theorem b18_5 : T 56 57 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JS 37 src_5_92 (JS 39 src_5_97 (JM 41 src_5_103 (JM 45 src_5_107 (JM 54 src_5_114 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_56_18_5)))))))))))))))
private theorem b19_1 : T 58 59 19 1 0 := JAF 56 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_58_19_1)
private theorem b19_2 : T 58 59 19 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 42 src_2_27 (JS 45 src_2_34 (JS 49 src_2_36 (JS 58 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_2)))))))
private theorem b19_3 : T 58 59 19 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JS 58 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_3)))))))
private theorem b19_4 : T 58 59 19 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 35 src_4_60 (JS 37 src_4_63 (JS 41 src_4_71 (JS 45 src_4_78 (JS 49 src_4_84 (JM 58 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_4)))))))))))
private theorem b20_1 : T 60 594 19 1 0 := JAF 54 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_60_19_1)
private theorem b20_2 : T 60 594 19 2 0 := JO 42 (join (PL ⟨60,594,19,2,43,some 45,257329,[src_2_29,src_2_34],.surface⟩) (join (PL ⟨60,594,19,2,46,some 49,257329,[src_2_29,src_2_36],.surface⟩) (join (PL ⟨60,594,19,2,50,some 50,257329,[src_2_29,src_2_41],.surface⟩) (join (PL ⟨60,594,19,2,51,some 56,257329,[src_2_42,src_2_39],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_2)))))
private theorem b20_3 : T 60 594 19 3 0 := JO 38 (join (PL ⟨60,594,19,3,39,some 39,385994,[src_3_25,src_3_24],.surface⟩) (join (PL ⟨60,594,19,3,40,some 42,385994,[src_3_25,src_3_30],.surface⟩) (join (PL ⟨60,594,19,3,43,some 45,385994,[src_3_33,src_3_31],.surface⟩) (join (PL ⟨60,594,19,3,46,some 50,385994,[src_3_33,src_3_38],.surface⟩) (join (PL ⟨60,594,19,3,51,some 56,385994,[src_3_44,src_3_40],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_3))))))
private theorem b20_4 : T 60 594 19 4 0 := JO 33 (join (PL ⟨60,594,19,4,34,some 34,514659,[src_4_46,src_4_54],.surface⟩) (join (PL ⟨60,594,19,4,35,some 36,514659,[src_4_55,src_4_60],.surface⟩) (join (PL ⟨60,594,19,4,37,some 39,514659,[src_4_64,src_4_69],.surface⟩) (join (PL ⟨60,594,19,4,40,some 42,514659,[src_4_72,src_4_76],.surface⟩) (join (PL ⟨60,594,19,4,43,some 45,514659,[src_4_80,src_4_78],.surface⟩) (join (PL ⟨60,594,19,4,46,some 49,514659,[src_4_80,src_4_84],.surface⟩) (join (PL ⟨60,594,19,4,50,some 50,514659,[src_4_80,src_4_86],.surface⟩) (join (PL ⟨60,594,19,4,51,some 54,514659,[src_4_89,src_4_86],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_4)))))))))
theorem catalogue : Catalogue book_19 mWidY_19 mDeg_19 := by
  intro b a hpos hmax
  fin_cases b
  · change a ≤ 7 at hmax; interval_cases a
    · exact b0_1
    · exact b0_2
    · exact b0_3
    · exact b0_4
    · exact b0_5
    · exact b0_6
    · exact b0_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b1_1
    · exact b1_2
    · exact b1_3
    · exact b1_4
    · exact b1_5
    · exact b1_6
    · exact b1_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b2_1
    · exact b2_2
    · exact b2_3
    · exact b2_4
    · exact b2_5
    · exact b2_6
    · exact b2_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b3_1
    · exact b3_2
    · exact b3_3
    · exact b3_4
    · exact b3_5
    · exact b3_6
    · exact b3_7
  · change a ≤ 6 at hmax; interval_cases a
    · exact b4_1
    · exact b4_2
    · exact b4_3
    · exact b4_4
    · exact b4_5
    · exact b4_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b5_1
    · exact b5_2
    · exact b5_3
    · exact b5_4
    · exact b5_5
    · exact b5_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b6_1
    · exact b6_2
    · exact b6_3
    · exact b6_4
    · exact b6_5
    · exact b6_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b7_1
    · exact b7_2
    · exact b7_3
    · exact b7_4
    · exact b7_5
    · exact b7_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b8_1
    · exact b8_2
    · exact b8_3
    · exact b8_4
    · exact b8_5
    · exact b8_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b9_1
    · exact b9_2
    · exact b9_3
    · exact b9_4
    · exact b9_5
    · exact b9_6
  · change a ≤ 5 at hmax; interval_cases a
    · exact b10_1
    · exact b10_2
    · exact b10_3
    · exact b10_4
    · exact b10_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b11_1
    · exact b11_2
    · exact b11_3
    · exact b11_4
    · exact b11_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b12_1
    · exact b12_2
    · exact b12_3
    · exact b12_4
    · exact b12_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b13_1
    · exact b13_2
    · exact b13_3
    · exact b13_4
    · exact b13_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b14_1
    · exact b14_2
    · exact b14_3
    · exact b14_4
    · exact b14_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b15_1
    · exact b15_2
    · exact b15_3
    · exact b15_4
    · exact b15_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b16_1
    · exact b16_2
    · exact b16_3
    · exact b16_4
    · exact b16_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b17_1
    · exact b17_2
    · exact b17_3
    · exact b17_4
    · exact b17_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b18_1
    · exact b18_2
    · exact b18_3
    · exact b18_4
    · exact b18_5
  · change a ≤ 4 at hmax; interval_cases a
    · exact b19_1
    · exact b19_2
    · exact b19_3
    · exact b19_4
  · change a ≤ 4 at hmax; interval_cases a
    · exact b20_1
    · exact b20_2
    · exact b20_3
    · exact b20_4
end Book_19

private theorem small_19 : pricesS2 target book_19 mWidY_19 31 = true := by decide +kernel

theorem count_19 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_19.fee book_19.ordinateCredit book_19.seedCredit mDeg_19 book_19.seedMass mWidY_19)
    (loH : 2388 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2406)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274794853391355137 :=
  count_catalogue Book_19.catalogue small_19 (by decide) F Crt P loH hiH noPole res

def book_20 : Book := ⟨150703737218632443, 10446, 35615435506000, 1308103146430⟩
abbrev mWidY_20 : ℕ := 7402
abbrev mDeg_20 : ℕ := 950

namespace Book_20
private abbrev T := Tail env 2388 2406 target book_20 mWidY_20 mDeg_20
private theorem PL (b : Row env 2388 2406)
    (ok : b.check target book_20 mWidY_20 mDeg_20 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2388 2406 target book_20 mWidY_20 mDeg_20 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2406 2388 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2388) ≤ bk.shape.m * 179623 := by decide) (h7 : bk.shape.J < 131071 - 2406 := by decide)
    (h8 : bk.shape.m * 179623 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179623 := by decide) :
    Done env 2388 2406 target book_20 mWidY_20 mDeg_20 r :=
  power_rect_bank (env := env) (first := 2388) (last := 2406) (target := target) (m := book_20) (mWidY := mWidY_20) (g := mDeg_20) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_20 mWidY_20 mDeg_20 e0 c a s1 = true := by decide +kernel) :
    Done env 2388 2406 target book_20 mWidY_20 mDeg_20 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_20) (mWidY := mWidY_20) (g := mDeg_20) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem JM {e0 e1 c a s0 : ℕ} (s1 : ℕ) (sr : Source env 2388 2406) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.marked⟩ : Row env 2388 2406).check target book_20 mWidY_20 mDeg_20 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.marked⟩ ok wt trivial) tl
private theorem JS {e0 e1 c a s0 : ℕ} (s1 : ℕ) (sr : Source env 2388 2406) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.surface⟩ : Row env 2388 2406).check target book_20 mWidY_20 mDeg_20 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.surface⟩ ok wt trivial) tl
private theorem JA {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.ambient⟩ : Row env 2388 2406).check target book_20 mWidY_20 mDeg_20 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.ambient⟩ ok wt trivial) tl
private theorem JAF {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.affine⟩ : Row env 2388 2406).check target book_20 mWidY_20 mDeg_20 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.affine⟩ ok wt trivial) tl
private theorem JO {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_20 mWidY_20 mDeg_20 e0 c a s1 = true := by decide +kernel) : T e0 e1 c a s0 :=
  join (O2 e0 e1 c a s0 s1 h1 h2 h3 h4 h5) tl
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128665 - 1) loS shS)) 2406 2388 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2388) ≤ bk.shape.m * 179623 := by decide) (h7 : bk.shape.J < 131071 - 2406 := by decide)
    (h8 : bk.shape.m * 179623 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179623 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128665 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b0_1 : T 32 32 14 1 0 := JAF 140 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_32_14_1)
private theorem b0_2 : T 32 32 14 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 178 src_2_50 (L0 lb4 lb4_ok 244000 15000 Leaves.lf_32_14_2)))))
private theorem b0_3 : T 32 32 14 3 0 := JO 34 (JM 35 src_3_18 (JM 49 src_3_19 (JM 220 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_32_14_3))))
private theorem b0_4 : T 32 32 14 4 0 := JO 27 (JM 30 src_4_29 (JM 62 src_4_38 (JM 290 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_32_14_4))))
private theorem b0_5 : T 32 32 14 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 45 src_5_32 (JM 139 src_5_114 (JM 402 src_5_148 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_32_14_5))))))
private theorem b0_6 : T 32 32 14 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 582 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_32_14_6))))))))))
private theorem b0_7 : T 32 32 14 7 0 := JA 0 (JM 11 src_7_9 (JM 27 src_7_24 (JM 49 src_7_80 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 982 src_7_288 (L0 lb1 lb1_ok 184000 75000 Leaves.lf_32_14_7))))))))))
private theorem b1_1 : T 33 33 15 1 0 := JAF 140 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_33_15_1)
private theorem b1_2 : T 33 33 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 178 src_2_50 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_33_15_2)))))
private theorem b1_3 : T 33 33 15 3 0 := JO 35 (JM 36 src_3_19 (JM 49 src_3_23 (JM 218 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_33_15_3))))
private theorem b1_4 : T 33 33 15 4 0 := JO 27 (JM 31 src_4_29 (JM 62 src_4_44 (JM 284 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_33_15_4))))
private theorem b1_5 : T 33 33 15 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 45 src_5_32 (JM 139 src_5_114 (JM 394 src_5_148 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_33_15_5))))))
private theorem b1_6 : T 33 33 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 564 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_33_15_6))))))))))
private theorem b1_7 : T 33 33 15 7 0 := JA 0 (JS 11 src_7_9 (JM 27 src_7_24 (JM 49 src_7_80 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 938 src_7_288 (L0 lb1 lb1_ok 184000 75000 Leaves.lf_33_15_7))))))))))
private theorem b2_1 : T 34 34 15 1 0 := JAF 126 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_34_15_1)
private theorem b2_2 : T 34 34 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 154 src_2_50 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_34_15_2)))))
private theorem b2_3 : T 34 34 15 3 0 := JO 35 (JM 36 src_3_19 (JM 49 src_3_23 (JM 188 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_34_15_3))))
private theorem b2_4 : T 34 34 15 4 0 := JO 27 (JM 29 src_4_29 (JM 31 src_4_34 (JM 62 src_4_44 (JM 230 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_34_15_4)))))
private theorem b2_5 : T 34 34 15 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 37 src_5_35 (JM 108 src_5_95 (JM 306 src_5_141 (L0 lb0 lb0_ok 231000 28000 Leaves.lf_34_15_5))))))
private theorem b2_6 : T 34 34 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 404 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_34_15_6))))))))))
private theorem b2_7 : T 34 34 15 7 0 := JA 0 (JS 11 src_7_9 (JM 15 src_7_24 (JM 23 src_7_37 (JM 33 src_7_66 (JM 49 src_7_137 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 596 src_7_286 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_34_15_7))))))))))))
private theorem b3_1 : T 35 35 15 1 0 := JAF 114 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_35_15_1)
private theorem b3_2 : T 35 35 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 136 src_2_50 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_35_15_2)))))
private theorem b3_3 : T 35 35 15 3 0 := JO 35 (JM 36 src_3_19 (JM 37 src_3_23 (JM 49 src_3_24 (JM 168 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_3)))))
private theorem b3_4 : T 35 35 15 4 0 := JO 27 (JM 29 src_4_29 (JM 30 src_4_34 (JM 49 src_4_38 (JM 194 src_4_86 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_4)))))
private theorem b3_5 : T 35 35 15 5 0 := JO 19 (JM 23 src_5_27 (JM 30 src_5_35 (JM 74 src_5_51 (JM 244 src_5_130 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_5)))))
private theorem b3_6 : T 35 35 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 316 src_6_234 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_35_15_6)))))))))
private theorem b3_7 : T 35 35 15 7 0 := JA 0 (JS 11 src_7_9 (JM 15 src_7_24 (JM 19 src_7_37 (JM 23 src_7_52 (JM 30 src_7_66 (JM 39 src_7_106 (JM 49 src_7_185 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 414 src_7_286 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_35_15_7))))))))))))))
private theorem b4_1 : T 36 36 15 1 0 := JAF 106 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_36_15_1)
private theorem b4_2 : T 36 36 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 124 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_36_15_2)))))
private theorem b4_3 : T 36 36 15 3 0 := JO 36 (JM 37 src_3_23 (JM 49 src_3_24 (JM 148 src_3_40 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_36_15_3))))
private theorem b4_4 : T 36 36 15 4 0 := JO 29 (JM 30 src_4_34 (JM 45 src_4_38 (JM 170 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_36_15_4))))
private theorem b4_5 : T 36 36 15 5 0 := JO 19 (JM 23 src_5_27 (JM 32 src_5_35 (JM 74 src_5_65 (JM 202 src_5_130 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_36_15_5)))))
private theorem b4_6 : T 36 36 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 27 src_6_37 (JM 41 src_6_55 (JM 74 src_6_159 (JM 139 src_6_196 (JM 256 src_6_220 (L0 lb0 lb0_ok 231000 28000 Leaves.lf_36_15_6)))))))))
private theorem b5_1 : T 37 37 15 1 0 := JAF 98 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_37_15_1)
private theorem b5_2 : T 37 37 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 112 src_2_50 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_37_15_2))))))
private theorem b5_3 : T 37 37 15 3 0 := JO 36 (JM 37 src_3_23 (JM 45 src_3_24 (JM 132 src_3_38 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_37_15_3))))
private theorem b5_4 : T 37 37 15 4 0 := JO 29 (JM 31 src_4_34 (JM 45 src_4_44 (JM 152 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_4))))
private theorem b5_5 : T 37 37 15 5 0 := JO 19 (JM 23 src_5_27 (JM 29 src_5_35 (JM 62 src_5_47 (JM 174 src_5_128 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_5)))))
private theorem b5_6 : T 37 37 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 139 src_6_196 (JM 210 src_6_220 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_6))))))))))
private theorem b6_1 : T 38 38 15 1 0 := JAF 92 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_38_15_1)
private theorem b6_2 : T 38 38 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 104 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_38_15_2))))))
private theorem b6_3 : T 38 38 15 3 0 := JO 36 (JS 37 src_3_23 (JM 39 src_3_24 (JM 45 src_3_30 (JM 120 src_3_38 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_38_15_3)))))
private theorem b6_4 : T 38 38 15 4 0 := JO 29 (JM 30 src_4_34 (JM 32 src_4_38 (JM 45 src_4_50 (JM 138 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_4)))))
private theorem b6_5 : T 38 38 15 5 0 := JO 19 (JM 23 src_5_27 (JM 29 src_5_35 (JM 62 src_5_47 (JM 154 src_5_128 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_5)))))
private theorem b6_6 : T 38 38 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 139 src_6_196 (JM 178 src_6_220 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_6))))))))))
private theorem b7_1 : T 39 39 15 1 0 := JAF 88 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_39_15_1)
private theorem b7_2 : T 39 39 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 98 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_39_15_2))))))
private theorem b7_3 : T 39 39 15 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 45 src_3_30 (JM 110 src_3_38 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_39_15_3)))))
private theorem b7_4 : T 39 39 15 4 0 := JO 30 (JM 32 src_4_38 (JM 45 src_4_50 (JM 126 src_4_84 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_39_15_4))))
private theorem b7_5 : T 39 39 15 5 0 := JO 19 (JM 23 src_5_27 (JM 27 src_5_35 (JM 49 src_5_41 (JM 138 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_39_15_5)))))
private theorem b7_6 : T 39 39 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 108 src_6_196 (JM 154 src_6_211 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_39_15_6))))))))))
private theorem b8_1 : T 40 40 15 1 0 := JAF 84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_1)
private theorem b8_2 : T 40 40 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 92 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_2))))))
private theorem b8_3 : T 40 40 15 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 45 src_3_30 (JM 102 src_3_38 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_3)))))
private theorem b8_4 : T 40 40 15 4 0 := JO 30 (JM 31 src_4_38 (JM 32 src_4_44 (JM 41 src_4_50 (JM 114 src_4_78 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_40_15_4)))))
private theorem b8_5 : T 40 40 15 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 45 src_5_41 (JM 124 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_40_15_5)))))
private theorem b8_6 : T 40 40 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 136 src_6_196 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_40_15_6)))))))))
private theorem b9_1 : T 41 41 16 1 0 := JAF 84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_1)
private theorem b9_2 : T 41 41 16 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 92 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_2))))))
private theorem b9_3 : T 41 41 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 49 src_3_30 (JM 102 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_3)))))
private theorem b9_4 : T 41 41 16 4 0 := JO 30 (JS 31 src_4_38 (JM 33 src_4_44 (JM 45 src_4_53 (JM 114 src_4_84 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_41_16_4)))))
private theorem b9_5 : T 41 41 16 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 49 src_5_41 (JM 124 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_41_16_5)))))
private theorem b9_6 : T 41 41 16 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JS 19 src_6_27 (JM 23 src_6_37 (JM 30 src_6_46 (JM 45 src_6_74 (JM 74 src_6_174 (JM 134 src_6_196 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_41_16_6)))))))))
private theorem b10_1 : T 42 42 16 1 0 := JAF 80 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_42_16_1)
private theorem b10_2 : T 42 42 16 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 86 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_42_16_2)))))
private theorem b10_3 : T 42 42 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JM 49 src_3_31 (JM 94 src_3_40 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_42_16_3))))))
private theorem b10_4 : T 42 42 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JM 33 src_4_51 (JM 41 src_4_54 (JM 104 src_4_78 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_42_16_4))))))
private theorem b10_5 : T 42 42 16 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 29 src_5_41 (JM 49 src_5_47 (JM 114 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_42_16_5))))))
private theorem b11_1 : T 43 43 16 1 0 := JAF 78 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_1)
private theorem b11_2 : T 43 43 16 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 82 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_2)))))
private theorem b11_3 : T 43 43 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JM 49 src_3_31 (JM 90 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_3))))))
private theorem b11_4 : T 43 43 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JM 34 src_4_54 (JM 45 src_4_60 (JM 98 src_4_84 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_43_16_4)))))))
private theorem b11_5 : T 43 43 16 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 29 src_5_41 (JM 45 src_5_47 (JM 106 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_43_16_5))))))
private theorem b12_1 : T 44 45 16 1 0 := JAF 76 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_1)
private theorem b12_2 : T 44 45 16 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 78 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_2)))))
private theorem b12_3 : T 44 45 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JM 49 src_3_38 (JM 84 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_3)))))))
private theorem b12_4 : T 44 45 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 35 src_4_54 (JM 45 src_4_63 (JM 92 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_4)))))))
private theorem b12_5 : T 44 45 16 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JM 30 src_5_41 (JM 45 src_5_51 (JM 98 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_44_16_5))))))
private theorem b13_1 : T 46 47 17 1 0 := JAF 72 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_1)
private theorem b13_2 : T 46 47 17 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 76 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_2)))))
private theorem b13_3 : T 46 47 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 80 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_3)))))))
private theorem b13_4 : T 46 47 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JM 45 src_4_69 (JM 86 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_4))))))))
private theorem b13_5 : T 46 47 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JM 34 src_5_47 (JM 49 src_5_77 (JM 92 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_46_17_5)))))))
private theorem b14_1 : T 48 49 17 1 0 := JAF 68 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_48_17_1)
private theorem b14_2 : T 48 49 17 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 70 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_2)))))
private theorem b14_3 : T 48 49 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 74 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_3))))))))
private theorem b14_4 : T 48 49 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JS 39 src_4_69 (JM 45 src_4_76 (JM 78 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_4)))))))))
private theorem b14_5 : T 48 49 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 30 src_5_41 (JS 32 src_5_51 (JM 33 src_5_65 (JM 37 src_5_70 (JM 49 src_5_97 (JM 80 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_48_17_5)))))))))
private theorem b15_1 : T 50 51 17 1 0 := JAF 64 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_50_17_1)
private theorem b15_2 : T 50 51 17 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (join (PL ⟨50,51,17,2,63,some 66,257329,[src_2_47,src_2_50],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_2)))))
private theorem b15_3 : T 50 51 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 68 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_3))))))))
private theorem b15_4 : T 50 51 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JS 39 src_4_69 (JM 45 src_4_76 (JM 70 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_4)))))))))
private theorem b15_5 : T 50 51 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JM 35 src_5_80 (JM 36 src_5_85 (JM 39 src_5_92 (JM 49 src_5_103 (JM 72 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_50_17_5)))))))))))))
private theorem b16_1 : T 52 53 18 1 0 := JAF 62 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_52_18_1)
private theorem b16_2 : T 52 53 18 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (join (PL ⟨52,53,18,2,63,some 66,257329,[src_2_47,src_2_50],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_2)))))
private theorem b16_3 : T 52 53 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 66 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_3))))))))
private theorem b16_4 : T 52 53 18 4 0 := JO 31 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JM 49 src_4_84 (JM 68 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_4)))))))))
private theorem b16_5 : T 52 53 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JM 37 src_5_92 (JM 39 src_5_97 (JM 41 src_5_103 (JM 49 src_5_107 (JM 68 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_52_18_5)))))))))))))))
private theorem b17_1 : T 54 55 18 1 0 := JAF 60 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_54_18_1)
private theorem b17_2 : T 54 55 18 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_2))))
private theorem b17_3 : T 54 55 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_3)))))))
private theorem b17_4 : T 54 55 18 4 0 := JO 31 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JM 49 src_4_84 (JM 64 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_4)))))))))
private theorem b17_5 : T 54 55 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JS 37 src_5_92 (JM 39 src_5_97 (JM 45 src_5_103 (JM 62 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_54_18_5))))))))))))))
private theorem b18_1 : T 56 57 18 1 0 := JAF 58 (L0 lb0 lb0_ok 251000 8000 Leaves.lf_56_18_1)
private theorem b18_2 : T 56 57 18 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 60 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_2))))
private theorem b18_3 : T 56 57 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JS 60 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_3)))))))
private theorem b18_4 : T 56 57 18 4 0 := JO 31 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JS 49 src_4_84 (JM 60 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_4)))))))))
private theorem b18_5 : T 56 57 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JS 37 src_5_92 (JS 39 src_5_97 (JM 41 src_5_103 (JM 45 src_5_107 (JM 54 src_5_114 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_56_18_5)))))))))))))))
private theorem b19_1 : T 58 59 19 1 0 := JAF 56 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_58_19_1)
private theorem b19_2 : T 58 59 19 2 0 := JO 41 (JS 42 src_2_27 (JS 45 src_2_34 (JS 49 src_2_36 (JS 58 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_2)))))
private theorem b19_3 : T 58 59 19 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JS 58 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_3)))))))
private theorem b19_4 : T 58 59 19 4 0 := JO 31 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JS 49 src_4_84 (JM 58 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_4)))))))))
private theorem b20_1 : T 60 950 19 1 0 := JAF 54 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_60_19_1)
private theorem b20_2 : T 60 950 19 2 0 := JO 42 (join (PL ⟨60,950,19,2,43,some 45,257329,[src_2_29,src_2_34],.surface⟩) (join (PL ⟨60,950,19,2,46,some 50,257329,[src_2_29,src_2_36],.surface⟩) (join (PL ⟨60,950,19,2,51,some 56,257329,[src_2_42,src_2_39],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_2))))
private theorem b20_3 : T 60 950 19 3 0 := JO 39 (join (PL ⟨60,950,19,3,40,some 42,385994,[src_3_25,src_3_30],.surface⟩) (join (PL ⟨60,950,19,3,43,some 45,385994,[src_3_33,src_3_31],.surface⟩) (join (PL ⟨60,950,19,3,46,some 50,385994,[src_3_33,src_3_38],.surface⟩) (join (PL ⟨60,950,19,3,51,some 56,385994,[src_3_44,src_3_40],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_3)))))
private theorem b20_4 : T 60 950 19 4 0 := JO 32 (join (PL ⟨60,950,19,4,33,some 33,514659,[src_4_46,src_4_51],.surface⟩) (join (PL ⟨60,950,19,4,34,some 34,514659,[src_4_46,src_4_54],.surface⟩) (join (PL ⟨60,950,19,4,35,some 36,514659,[src_4_55,src_4_60],.surface⟩) (join (PL ⟨60,950,19,4,37,some 39,514659,[src_4_64,src_4_69],.surface⟩) (join (PL ⟨60,950,19,4,40,some 42,514659,[src_4_72,src_4_76],.surface⟩) (join (PL ⟨60,950,19,4,43,some 45,514659,[src_4_80,src_4_78],.surface⟩) (join (PL ⟨60,950,19,4,46,some 49,514659,[src_4_80,src_4_84],.surface⟩) (join (PL ⟨60,950,19,4,50,some 50,514659,[src_4_80,src_4_86],.surface⟩) (join (PL ⟨60,950,19,4,51,some 54,514659,[src_4_89,src_4_86],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_4))))))))))
theorem catalogue : Catalogue book_20 mWidY_20 mDeg_20 := by
  intro b a hpos hmax
  fin_cases b
  · change a ≤ 7 at hmax; interval_cases a
    · exact b0_1
    · exact b0_2
    · exact b0_3
    · exact b0_4
    · exact b0_5
    · exact b0_6
    · exact b0_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b1_1
    · exact b1_2
    · exact b1_3
    · exact b1_4
    · exact b1_5
    · exact b1_6
    · exact b1_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b2_1
    · exact b2_2
    · exact b2_3
    · exact b2_4
    · exact b2_5
    · exact b2_6
    · exact b2_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b3_1
    · exact b3_2
    · exact b3_3
    · exact b3_4
    · exact b3_5
    · exact b3_6
    · exact b3_7
  · change a ≤ 6 at hmax; interval_cases a
    · exact b4_1
    · exact b4_2
    · exact b4_3
    · exact b4_4
    · exact b4_5
    · exact b4_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b5_1
    · exact b5_2
    · exact b5_3
    · exact b5_4
    · exact b5_5
    · exact b5_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b6_1
    · exact b6_2
    · exact b6_3
    · exact b6_4
    · exact b6_5
    · exact b6_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b7_1
    · exact b7_2
    · exact b7_3
    · exact b7_4
    · exact b7_5
    · exact b7_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b8_1
    · exact b8_2
    · exact b8_3
    · exact b8_4
    · exact b8_5
    · exact b8_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b9_1
    · exact b9_2
    · exact b9_3
    · exact b9_4
    · exact b9_5
    · exact b9_6
  · change a ≤ 5 at hmax; interval_cases a
    · exact b10_1
    · exact b10_2
    · exact b10_3
    · exact b10_4
    · exact b10_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b11_1
    · exact b11_2
    · exact b11_3
    · exact b11_4
    · exact b11_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b12_1
    · exact b12_2
    · exact b12_3
    · exact b12_4
    · exact b12_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b13_1
    · exact b13_2
    · exact b13_3
    · exact b13_4
    · exact b13_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b14_1
    · exact b14_2
    · exact b14_3
    · exact b14_4
    · exact b14_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b15_1
    · exact b15_2
    · exact b15_3
    · exact b15_4
    · exact b15_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b16_1
    · exact b16_2
    · exact b16_3
    · exact b16_4
    · exact b16_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b17_1
    · exact b17_2
    · exact b17_3
    · exact b17_4
    · exact b17_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b18_1
    · exact b18_2
    · exact b18_3
    · exact b18_4
    · exact b18_5
  · change a ≤ 4 at hmax; interval_cases a
    · exact b19_1
    · exact b19_2
    · exact b19_3
    · exact b19_4
  · change a ≤ 4 at hmax; interval_cases a
    · exact b20_1
    · exact b20_2
    · exact b20_3
    · exact b20_4
end Book_20

private theorem small_20 : pricesS2 target book_20 mWidY_20 31 = true := by decide +kernel

theorem count_20 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_20.fee book_20.ordinateCredit book_20.seedCredit mDeg_20 book_20.seedMass mWidY_20)
    (loH : 2388 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2406)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274794853391355137 :=
  count_catalogue Book_20.catalogue small_20 (by decide) F Crt P loH hiH noPole res

def book_21 : Book := ⟨170361695632665275, 5506, 35615435506000, 1308103146430⟩
abbrev mWidY_21 : ℕ := 2753
abbrev mDeg_21 : ℕ := 950

namespace Book_21
private abbrev T := Tail env 2388 2406 target book_21 mWidY_21 mDeg_21
private theorem PL (b : Row env 2388 2406)
    (ok : b.check target book_21 mWidY_21 mDeg_21 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2388 2406 target book_21 mWidY_21 mDeg_21 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2406 2388 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2388) ≤ bk.shape.m * 179623 := by decide) (h7 : bk.shape.J < 131071 - 2406 := by decide)
    (h8 : bk.shape.m * 179623 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179623 := by decide) :
    Done env 2388 2406 target book_21 mWidY_21 mDeg_21 r :=
  power_rect_bank (env := env) (first := 2388) (last := 2406) (target := target) (m := book_21) (mWidY := mWidY_21) (g := mDeg_21) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_21 mWidY_21 mDeg_21 e0 c a s1 = true := by decide +kernel) :
    Done env 2388 2406 target book_21 mWidY_21 mDeg_21 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_21) (mWidY := mWidY_21) (g := mDeg_21) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem JM {e0 e1 c a s0 : ℕ} (s1 : ℕ) (sr : Source env 2388 2406) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.marked⟩ : Row env 2388 2406).check target book_21 mWidY_21 mDeg_21 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.marked⟩ ok wt trivial) tl
private theorem JS {e0 e1 c a s0 : ℕ} (s1 : ℕ) (sr : Source env 2388 2406) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.surface⟩ : Row env 2388 2406).check target book_21 mWidY_21 mDeg_21 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.surface⟩ ok wt trivial) tl
private theorem JA {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.ambient⟩ : Row env 2388 2406).check target book_21 mWidY_21 mDeg_21 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.ambient⟩ ok wt trivial) tl
private theorem JAF {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.affine⟩ : Row env 2388 2406).check target book_21 mWidY_21 mDeg_21 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.affine⟩ ok wt trivial) tl
private theorem JO {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_21 mWidY_21 mDeg_21 e0 c a s1 = true := by decide +kernel) : T e0 e1 c a s0 :=
  join (O2 e0 e1 c a s0 s1 h1 h2 h3 h4 h5) tl
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128665 - 1) loS shS)) 2406 2388 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2388) ≤ bk.shape.m * 179623 := by decide) (h7 : bk.shape.J < 131071 - 2406 := by decide)
    (h8 : bk.shape.m * 179623 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179623 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128665 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b0_1 : T 32 32 14 1 0 := JAF 140 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_32_14_1)
private theorem b0_2 : T 32 32 14 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 178 src_2_50 (L0 lb4 lb4_ok 244000 15000 Leaves.lf_32_14_2)))))
private theorem b0_3 : T 32 32 14 3 0 := JO 34 (JM 35 src_3_18 (JM 49 src_3_19 (JM 220 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_32_14_3))))
private theorem b0_4 : T 32 32 14 4 0 := JO 27 (JM 30 src_4_29 (JM 62 src_4_38 (JM 290 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_32_14_4))))
private theorem b0_5 : T 32 32 14 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 45 src_5_32 (JM 139 src_5_114 (JM 402 src_5_148 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_32_14_5))))))
private theorem b0_6 : T 32 32 14 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 582 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_32_14_6))))))))))
private theorem b0_7 : T 32 32 14 7 0 := JA 0 (JM 11 src_7_9 (JM 27 src_7_24 (JM 49 src_7_80 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 982 src_7_288 (L0 lb1 lb1_ok 184000 75000 Leaves.lf_32_14_7))))))))))
private theorem b1_1 : T 33 33 15 1 0 := JAF 140 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_33_15_1)
private theorem b1_2 : T 33 33 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 178 src_2_50 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_33_15_2)))))
private theorem b1_3 : T 33 33 15 3 0 := JO 35 (JM 36 src_3_19 (JM 49 src_3_23 (JM 218 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_33_15_3))))
private theorem b1_4 : T 33 33 15 4 0 := JO 27 (JM 31 src_4_29 (JM 62 src_4_44 (JM 284 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_33_15_4))))
private theorem b1_5 : T 33 33 15 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 45 src_5_32 (JM 139 src_5_114 (JM 394 src_5_148 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_33_15_5))))))
private theorem b1_6 : T 33 33 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 564 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_33_15_6))))))))))
private theorem b1_7 : T 33 33 15 7 0 := JA 0 (JS 11 src_7_9 (JM 27 src_7_24 (JM 49 src_7_80 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 938 src_7_288 (L0 lb1 lb1_ok 184000 75000 Leaves.lf_33_15_7))))))))))
private theorem b2_1 : T 34 34 15 1 0 := JAF 126 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_34_15_1)
private theorem b2_2 : T 34 34 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 154 src_2_50 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_34_15_2)))))
private theorem b2_3 : T 34 34 15 3 0 := JO 35 (JM 36 src_3_19 (JM 49 src_3_23 (JM 188 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_34_15_3))))
private theorem b2_4 : T 34 34 15 4 0 := JO 27 (JM 29 src_4_29 (JM 31 src_4_34 (JM 62 src_4_44 (JM 230 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_34_15_4)))))
private theorem b2_5 : T 34 34 15 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 37 src_5_35 (JM 108 src_5_95 (JM 306 src_5_141 (L0 lb0 lb0_ok 231000 28000 Leaves.lf_34_15_5))))))
private theorem b2_6 : T 34 34 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 404 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_34_15_6))))))))))
private theorem b2_7 : T 34 34 15 7 0 := JA 0 (JS 11 src_7_9 (JM 15 src_7_24 (JM 23 src_7_37 (JM 33 src_7_66 (JM 49 src_7_137 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 596 src_7_286 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_34_15_7))))))))))))
private theorem b3_1 : T 35 35 15 1 0 := JAF 114 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_35_15_1)
private theorem b3_2 : T 35 35 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 136 src_2_50 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_35_15_2)))))
private theorem b3_3 : T 35 35 15 3 0 := JO 35 (JM 36 src_3_19 (JM 37 src_3_23 (JM 49 src_3_24 (JM 168 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_3)))))
private theorem b3_4 : T 35 35 15 4 0 := JO 27 (JM 29 src_4_29 (JM 30 src_4_34 (JM 49 src_4_38 (JM 194 src_4_86 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_4)))))
private theorem b3_5 : T 35 35 15 5 0 := JO 19 (JM 23 src_5_27 (JM 30 src_5_35 (JM 74 src_5_51 (JM 244 src_5_130 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_5)))))
private theorem b3_6 : T 35 35 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 316 src_6_234 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_35_15_6)))))))))
private theorem b3_7 : T 35 35 15 7 0 := JA 0 (JS 11 src_7_9 (JM 15 src_7_24 (JM 19 src_7_37 (JM 23 src_7_52 (JM 30 src_7_66 (JM 39 src_7_106 (JM 49 src_7_185 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 414 src_7_286 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_35_15_7))))))))))))))
private theorem b4_1 : T 36 36 15 1 0 := JAF 106 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_36_15_1)
private theorem b4_2 : T 36 36 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 124 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_36_15_2)))))
private theorem b4_3 : T 36 36 15 3 0 := JO 36 (JM 37 src_3_23 (JM 49 src_3_24 (JM 148 src_3_40 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_36_15_3))))
private theorem b4_4 : T 36 36 15 4 0 := JO 29 (JM 30 src_4_34 (JM 45 src_4_38 (JM 170 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_36_15_4))))
private theorem b4_5 : T 36 36 15 5 0 := JO 19 (JM 23 src_5_27 (JM 32 src_5_35 (JM 74 src_5_65 (JM 202 src_5_130 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_36_15_5)))))
private theorem b4_6 : T 36 36 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 27 src_6_37 (JM 41 src_6_55 (JM 74 src_6_159 (JM 139 src_6_196 (JM 256 src_6_220 (L0 lb0 lb0_ok 231000 28000 Leaves.lf_36_15_6)))))))))
private theorem b5_1 : T 37 37 15 1 0 := JAF 98 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_37_15_1)
private theorem b5_2 : T 37 37 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 112 src_2_50 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_37_15_2))))))
private theorem b5_3 : T 37 37 15 3 0 := JO 36 (JM 37 src_3_23 (JM 45 src_3_24 (JM 132 src_3_38 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_37_15_3))))
private theorem b5_4 : T 37 37 15 4 0 := JO 29 (JM 31 src_4_34 (JM 45 src_4_44 (JM 152 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_4))))
private theorem b5_5 : T 37 37 15 5 0 := JO 19 (JM 23 src_5_27 (JM 29 src_5_35 (JM 62 src_5_47 (JM 174 src_5_128 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_5)))))
private theorem b5_6 : T 37 37 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 139 src_6_196 (JM 210 src_6_220 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_6))))))))))
private theorem b6_1 : T 38 38 15 1 0 := JAF 92 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_38_15_1)
private theorem b6_2 : T 38 38 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 104 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_38_15_2))))))
private theorem b6_3 : T 38 38 15 3 0 := JO 36 (JS 37 src_3_23 (JM 39 src_3_24 (JM 45 src_3_30 (JM 120 src_3_38 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_38_15_3)))))
private theorem b6_4 : T 38 38 15 4 0 := JO 29 (JM 30 src_4_34 (JM 32 src_4_38 (JM 45 src_4_50 (JM 138 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_4)))))
private theorem b6_5 : T 38 38 15 5 0 := JO 19 (JM 23 src_5_27 (JM 29 src_5_35 (JM 62 src_5_47 (JM 154 src_5_128 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_5)))))
private theorem b6_6 : T 38 38 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 139 src_6_196 (JM 178 src_6_220 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_6))))))))))
private theorem b7_1 : T 39 39 15 1 0 := JAF 88 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_39_15_1)
private theorem b7_2 : T 39 39 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 98 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_39_15_2))))))
private theorem b7_3 : T 39 39 15 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 45 src_3_30 (JM 110 src_3_38 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_39_15_3)))))
private theorem b7_4 : T 39 39 15 4 0 := JO 30 (JM 32 src_4_38 (JM 45 src_4_50 (JM 126 src_4_84 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_39_15_4))))
private theorem b7_5 : T 39 39 15 5 0 := JO 19 (JM 23 src_5_27 (JM 27 src_5_35 (JM 49 src_5_41 (JM 138 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_39_15_5)))))
private theorem b7_6 : T 39 39 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 108 src_6_196 (JM 154 src_6_211 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_39_15_6))))))))))
private theorem b8_1 : T 40 40 15 1 0 := JAF 84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_1)
private theorem b8_2 : T 40 40 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 92 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_2))))))
private theorem b8_3 : T 40 40 15 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 45 src_3_30 (JM 102 src_3_38 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_3)))))
private theorem b8_4 : T 40 40 15 4 0 := JO 30 (JM 31 src_4_38 (JM 32 src_4_44 (JM 41 src_4_50 (JM 114 src_4_78 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_40_15_4)))))
private theorem b8_5 : T 40 40 15 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 45 src_5_41 (JM 124 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_40_15_5)))))
private theorem b8_6 : T 40 40 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 136 src_6_196 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_40_15_6)))))))))
private theorem b9_1 : T 41 41 16 1 0 := JAF 84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_1)
private theorem b9_2 : T 41 41 16 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 92 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_2))))))
private theorem b9_3 : T 41 41 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 49 src_3_30 (JM 102 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_3)))))
private theorem b9_4 : T 41 41 16 4 0 := JO 30 (JS 31 src_4_38 (JM 33 src_4_44 (JM 45 src_4_53 (JM 114 src_4_84 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_41_16_4)))))
private theorem b9_5 : T 41 41 16 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 49 src_5_41 (JM 124 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_41_16_5)))))
private theorem b9_6 : T 41 41 16 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JS 19 src_6_27 (JM 23 src_6_37 (JM 30 src_6_46 (JM 45 src_6_74 (JM 74 src_6_174 (JM 134 src_6_196 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_41_16_6)))))))))
private theorem b10_1 : T 42 42 16 1 0 := JAF 80 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_42_16_1)
private theorem b10_2 : T 42 42 16 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 86 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_42_16_2)))))
private theorem b10_3 : T 42 42 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JM 49 src_3_31 (JM 94 src_3_40 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_42_16_3))))))
private theorem b10_4 : T 42 42 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JM 33 src_4_51 (JM 41 src_4_54 (JM 104 src_4_78 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_42_16_4))))))
private theorem b10_5 : T 42 42 16 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 29 src_5_41 (JM 49 src_5_47 (JM 114 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_42_16_5))))))
private theorem b11_1 : T 43 43 16 1 0 := JAF 78 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_1)
private theorem b11_2 : T 43 43 16 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 82 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_2)))))
private theorem b11_3 : T 43 43 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JM 49 src_3_31 (JM 90 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_3))))))
private theorem b11_4 : T 43 43 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JM 34 src_4_54 (JM 45 src_4_60 (JM 98 src_4_84 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_43_16_4)))))))
private theorem b11_5 : T 43 43 16 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 29 src_5_41 (JM 45 src_5_47 (JM 106 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_43_16_5))))))
private theorem b12_1 : T 44 45 16 1 0 := JAF 76 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_1)
private theorem b12_2 : T 44 45 16 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 78 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_2)))))
private theorem b12_3 : T 44 45 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JM 49 src_3_38 (JM 84 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_3)))))))
private theorem b12_4 : T 44 45 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 35 src_4_54 (JM 45 src_4_63 (JM 92 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_4)))))))
private theorem b12_5 : T 44 45 16 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JM 30 src_5_41 (JM 45 src_5_51 (JM 98 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_44_16_5))))))
private theorem b13_1 : T 46 47 17 1 0 := JAF 72 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_1)
private theorem b13_2 : T 46 47 17 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 76 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_2)))))
private theorem b13_3 : T 46 47 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 80 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_3)))))))
private theorem b13_4 : T 46 47 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JM 45 src_4_69 (JM 86 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_4))))))))
private theorem b13_5 : T 46 47 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JM 34 src_5_47 (JM 49 src_5_77 (JM 92 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_46_17_5)))))))
private theorem b14_1 : T 48 49 17 1 0 := JAF 68 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_48_17_1)
private theorem b14_2 : T 48 49 17 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 70 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_2)))))
private theorem b14_3 : T 48 49 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 74 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_3))))))))
private theorem b14_4 : T 48 49 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JS 39 src_4_69 (JM 45 src_4_76 (JM 78 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_4)))))))))
private theorem b14_5 : T 48 49 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 30 src_5_41 (JS 32 src_5_51 (JM 33 src_5_65 (JM 37 src_5_70 (JM 49 src_5_97 (JM 80 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_48_17_5)))))))))
private theorem b15_1 : T 50 51 17 1 0 := JAF 64 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_50_17_1)
private theorem b15_2 : T 50 51 17 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (join (PL ⟨50,51,17,2,63,some 66,257329,[src_2_47,src_2_50],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_2)))))
private theorem b15_3 : T 50 51 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 68 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_3))))))))
private theorem b15_4 : T 50 51 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JS 39 src_4_69 (JM 45 src_4_76 (JM 70 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_4)))))))))
private theorem b15_5 : T 50 51 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JM 35 src_5_80 (JM 36 src_5_85 (JM 39 src_5_92 (JM 49 src_5_103 (JM 72 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_50_17_5)))))))))))))
private theorem b16_1 : T 52 53 18 1 0 := JAF 62 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_52_18_1)
private theorem b16_2 : T 52 53 18 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (join (PL ⟨52,53,18,2,63,some 66,257329,[src_2_47,src_2_50],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_2)))))
private theorem b16_3 : T 52 53 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 66 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_3))))))))
private theorem b16_4 : T 52 53 18 4 0 := JO 31 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JM 49 src_4_84 (JM 68 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_4)))))))))
private theorem b16_5 : T 52 53 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JM 37 src_5_92 (JM 39 src_5_97 (JM 41 src_5_103 (JM 49 src_5_107 (JM 68 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_52_18_5)))))))))))))))
private theorem b17_1 : T 54 55 18 1 0 := JAF 60 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_54_18_1)
private theorem b17_2 : T 54 55 18 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_2))))
private theorem b17_3 : T 54 55 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_3)))))))
private theorem b17_4 : T 54 55 18 4 0 := JO 31 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JM 49 src_4_84 (JM 64 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_4)))))))))
private theorem b17_5 : T 54 55 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JS 37 src_5_92 (JM 39 src_5_97 (JM 45 src_5_103 (JM 62 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_54_18_5))))))))))))))
private theorem b18_1 : T 56 57 18 1 0 := JAF 58 (L0 lb0 lb0_ok 251000 8000 Leaves.lf_56_18_1)
private theorem b18_2 : T 56 57 18 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 60 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_2))))
private theorem b18_3 : T 56 57 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JS 60 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_3)))))))
private theorem b18_4 : T 56 57 18 4 0 := JO 31 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JS 49 src_4_84 (JM 60 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_4)))))))))
private theorem b18_5 : T 56 57 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JS 37 src_5_92 (JS 39 src_5_97 (JM 41 src_5_103 (JM 45 src_5_107 (JM 54 src_5_114 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_56_18_5)))))))))))))))
private theorem b19_1 : T 58 59 19 1 0 := JAF 56 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_58_19_1)
private theorem b19_2 : T 58 59 19 2 0 := JO 41 (JS 42 src_2_27 (JS 45 src_2_34 (JS 49 src_2_36 (JS 58 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_2)))))
private theorem b19_3 : T 58 59 19 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JS 58 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_3)))))))
private theorem b19_4 : T 58 59 19 4 0 := JO 31 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JS 49 src_4_84 (JM 58 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_4)))))))))
private theorem b20_1 : T 60 950 19 1 0 := JAF 54 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_60_19_1)
private theorem b20_2 : T 60 950 19 2 0 := JO 42 (join (PL ⟨60,950,19,2,43,some 45,257329,[src_2_29,src_2_34],.surface⟩) (join (PL ⟨60,950,19,2,46,some 50,257329,[src_2_29,src_2_36],.surface⟩) (join (PL ⟨60,950,19,2,51,some 56,257329,[src_2_42,src_2_39],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_2))))
private theorem b20_3 : T 60 950 19 3 0 := JO 39 (join (PL ⟨60,950,19,3,40,some 42,385994,[src_3_25,src_3_30],.surface⟩) (join (PL ⟨60,950,19,3,43,some 45,385994,[src_3_33,src_3_31],.surface⟩) (join (PL ⟨60,950,19,3,46,some 50,385994,[src_3_33,src_3_38],.surface⟩) (join (PL ⟨60,950,19,3,51,some 56,385994,[src_3_44,src_3_40],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_3)))))
private theorem b20_4 : T 60 950 19 4 0 := JO 32 (join (PL ⟨60,950,19,4,33,some 33,514659,[src_4_46,src_4_51],.surface⟩) (join (PL ⟨60,950,19,4,34,some 34,514659,[src_4_46,src_4_54],.surface⟩) (join (PL ⟨60,950,19,4,35,some 36,514659,[src_4_55,src_4_60],.surface⟩) (join (PL ⟨60,950,19,4,37,some 39,514659,[src_4_64,src_4_69],.surface⟩) (join (PL ⟨60,950,19,4,40,some 42,514659,[src_4_72,src_4_76],.surface⟩) (join (PL ⟨60,950,19,4,43,some 45,514659,[src_4_80,src_4_78],.surface⟩) (join (PL ⟨60,950,19,4,46,some 49,514659,[src_4_80,src_4_84],.surface⟩) (join (PL ⟨60,950,19,4,50,some 50,514659,[src_4_80,src_4_86],.surface⟩) (join (PL ⟨60,950,19,4,51,some 54,514659,[src_4_89,src_4_86],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_4))))))))))
theorem catalogue : Catalogue book_21 mWidY_21 mDeg_21 := by
  intro b a hpos hmax
  fin_cases b
  · change a ≤ 7 at hmax; interval_cases a
    · exact b0_1
    · exact b0_2
    · exact b0_3
    · exact b0_4
    · exact b0_5
    · exact b0_6
    · exact b0_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b1_1
    · exact b1_2
    · exact b1_3
    · exact b1_4
    · exact b1_5
    · exact b1_6
    · exact b1_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b2_1
    · exact b2_2
    · exact b2_3
    · exact b2_4
    · exact b2_5
    · exact b2_6
    · exact b2_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b3_1
    · exact b3_2
    · exact b3_3
    · exact b3_4
    · exact b3_5
    · exact b3_6
    · exact b3_7
  · change a ≤ 6 at hmax; interval_cases a
    · exact b4_1
    · exact b4_2
    · exact b4_3
    · exact b4_4
    · exact b4_5
    · exact b4_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b5_1
    · exact b5_2
    · exact b5_3
    · exact b5_4
    · exact b5_5
    · exact b5_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b6_1
    · exact b6_2
    · exact b6_3
    · exact b6_4
    · exact b6_5
    · exact b6_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b7_1
    · exact b7_2
    · exact b7_3
    · exact b7_4
    · exact b7_5
    · exact b7_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b8_1
    · exact b8_2
    · exact b8_3
    · exact b8_4
    · exact b8_5
    · exact b8_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b9_1
    · exact b9_2
    · exact b9_3
    · exact b9_4
    · exact b9_5
    · exact b9_6
  · change a ≤ 5 at hmax; interval_cases a
    · exact b10_1
    · exact b10_2
    · exact b10_3
    · exact b10_4
    · exact b10_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b11_1
    · exact b11_2
    · exact b11_3
    · exact b11_4
    · exact b11_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b12_1
    · exact b12_2
    · exact b12_3
    · exact b12_4
    · exact b12_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b13_1
    · exact b13_2
    · exact b13_3
    · exact b13_4
    · exact b13_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b14_1
    · exact b14_2
    · exact b14_3
    · exact b14_4
    · exact b14_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b15_1
    · exact b15_2
    · exact b15_3
    · exact b15_4
    · exact b15_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b16_1
    · exact b16_2
    · exact b16_3
    · exact b16_4
    · exact b16_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b17_1
    · exact b17_2
    · exact b17_3
    · exact b17_4
    · exact b17_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b18_1
    · exact b18_2
    · exact b18_3
    · exact b18_4
    · exact b18_5
  · change a ≤ 4 at hmax; interval_cases a
    · exact b19_1
    · exact b19_2
    · exact b19_3
    · exact b19_4
  · change a ≤ 4 at hmax; interval_cases a
    · exact b20_1
    · exact b20_2
    · exact b20_3
    · exact b20_4
end Book_21

private theorem small_21 : pricesS2 target book_21 mWidY_21 31 = true := by decide +kernel

theorem count_21 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_21.fee book_21.ordinateCredit book_21.seedCredit mDeg_21 book_21.seedMass mWidY_21)
    (loH : 2388 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2406)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274794853391355137 :=
  count_catalogue Book_21.catalogue small_21 (by decide) F Crt P loH hiH noPole res

def book_22 : Book := ⟨160433500341580696, 9326, 32000000000000, 1450000000000⟩
abbrev mWidY_22 : ℕ := 6282
abbrev mDeg_22 : ℕ := 950

namespace Book_22
private abbrev T := Tail env 2388 2406 target book_22 mWidY_22 mDeg_22
private theorem PL (b : Row env 2388 2406)
    (ok : b.check target book_22 mWidY_22 mDeg_22 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2388 2406 target book_22 mWidY_22 mDeg_22 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2406 2388 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2388) ≤ bk.shape.m * 179623 := by decide) (h7 : bk.shape.J < 131071 - 2406 := by decide)
    (h8 : bk.shape.m * 179623 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179623 := by decide) :
    Done env 2388 2406 target book_22 mWidY_22 mDeg_22 r :=
  power_rect_bank (env := env) (first := 2388) (last := 2406) (target := target) (m := book_22) (mWidY := mWidY_22) (g := mDeg_22) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_22 mWidY_22 mDeg_22 e0 c a s1 = true := by decide +kernel) :
    Done env 2388 2406 target book_22 mWidY_22 mDeg_22 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_22) (mWidY := mWidY_22) (g := mDeg_22) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem JM {e0 e1 c a s0 : ℕ} (s1 : ℕ) (sr : Source env 2388 2406) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.marked⟩ : Row env 2388 2406).check target book_22 mWidY_22 mDeg_22 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.marked⟩ ok wt trivial) tl
private theorem JS {e0 e1 c a s0 : ℕ} (s1 : ℕ) (sr : Source env 2388 2406) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.surface⟩ : Row env 2388 2406).check target book_22 mWidY_22 mDeg_22 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.surface⟩ ok wt trivial) tl
private theorem JA {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.ambient⟩ : Row env 2388 2406).check target book_22 mWidY_22 mDeg_22 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.ambient⟩ ok wt trivial) tl
private theorem JAF {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.affine⟩ : Row env 2388 2406).check target book_22 mWidY_22 mDeg_22 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.affine⟩ ok wt trivial) tl
private theorem JO {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_22 mWidY_22 mDeg_22 e0 c a s1 = true := by decide +kernel) : T e0 e1 c a s0 :=
  join (O2 e0 e1 c a s0 s1 h1 h2 h3 h4 h5) tl
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128665 - 1) loS shS)) 2406 2388 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2388) ≤ bk.shape.m * 179623 := by decide) (h7 : bk.shape.J < 131071 - 2406 := by decide)
    (h8 : bk.shape.m * 179623 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179623 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128665 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b0_1 : T 32 32 14 1 0 := JAF 140 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_32_14_1)
private theorem b0_2 : T 32 32 14 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 178 src_2_50 (L0 lb4 lb4_ok 244000 15000 Leaves.lf_32_14_2))))))
private theorem b0_3 : T 32 32 14 3 0 := JO 34 (JM 35 src_3_18 (JM 49 src_3_19 (JM 220 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_32_14_3))))
private theorem b0_4 : T 32 32 14 4 0 := JO 27 (JM 30 src_4_29 (JM 62 src_4_38 (JM 290 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_32_14_4))))
private theorem b0_5 : T 32 32 14 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 45 src_5_32 (JM 139 src_5_114 (JM 402 src_5_148 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_32_14_5))))))
private theorem b0_6 : T 32 32 14 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 582 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_32_14_6))))))))))
private theorem b0_7 : T 32 32 14 7 0 := JA 0 (JM 11 src_7_9 (JM 27 src_7_24 (JM 49 src_7_80 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 982 src_7_288 (L0 lb1 lb1_ok 184000 75000 Leaves.lf_32_14_7))))))))))
private theorem b1_1 : T 33 33 15 1 0 := JAF 140 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_33_15_1)
private theorem b1_2 : T 33 33 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 178 src_2_50 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_33_15_2))))))
private theorem b1_3 : T 33 33 15 3 0 := JO 35 (JM 36 src_3_19 (JM 49 src_3_23 (JM 218 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_33_15_3))))
private theorem b1_4 : T 33 33 15 4 0 := JO 27 (JM 31 src_4_29 (JM 62 src_4_44 (JM 284 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_33_15_4))))
private theorem b1_5 : T 33 33 15 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 45 src_5_32 (JM 139 src_5_114 (JM 394 src_5_148 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_33_15_5))))))
private theorem b1_6 : T 33 33 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 564 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_33_15_6))))))))))
private theorem b1_7 : T 33 33 15 7 0 := JA 0 (JS 11 src_7_9 (JM 15 src_7_24 (JM 27 src_7_37 (JM 49 src_7_80 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 938 src_7_288 (L0 lb1 lb1_ok 184000 75000 Leaves.lf_33_15_7)))))))))))
private theorem b2_1 : T 34 34 15 1 0 := JAF 126 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_34_15_1)
private theorem b2_2 : T 34 34 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 154 src_2_50 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_34_15_2))))))
private theorem b2_3 : T 34 34 15 3 0 := JO 35 (JM 36 src_3_19 (JM 49 src_3_23 (JM 188 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_34_15_3))))
private theorem b2_4 : T 34 34 15 4 0 := JO 27 (JM 29 src_4_29 (JM 31 src_4_34 (JM 62 src_4_44 (JM 230 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_34_15_4)))))
private theorem b2_5 : T 34 34 15 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 37 src_5_35 (JM 108 src_5_95 (JM 306 src_5_141 (L0 lb0 lb0_ok 231000 28000 Leaves.lf_34_15_5))))))
private theorem b2_6 : T 34 34 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 404 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_34_15_6))))))))))
private theorem b2_7 : T 34 34 15 7 0 := JA 0 (JS 11 src_7_9 (JM 15 src_7_24 (JM 23 src_7_37 (JM 33 src_7_66 (JM 49 src_7_137 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 596 src_7_286 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_34_15_7))))))))))))
private theorem b3_1 : T 35 35 15 1 0 := JAF 114 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_35_15_1)
private theorem b3_2 : T 35 35 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 136 src_2_50 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_35_15_2))))))
private theorem b3_3 : T 35 35 15 3 0 := JO 35 (JM 36 src_3_19 (JM 37 src_3_23 (JM 49 src_3_24 (JM 168 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_3)))))
private theorem b3_4 : T 35 35 15 4 0 := JO 27 (JM 29 src_4_29 (JM 30 src_4_34 (JM 49 src_4_38 (JM 194 src_4_86 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_4)))))
private theorem b3_5 : T 35 35 15 5 0 := JO 19 (JM 23 src_5_27 (JM 30 src_5_35 (JM 74 src_5_51 (JM 244 src_5_130 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_5)))))
private theorem b3_6 : T 35 35 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 316 src_6_234 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_35_15_6)))))))))
private theorem b3_7 : T 35 35 15 7 0 := JA 0 (JS 11 src_7_9 (JM 15 src_7_24 (JM 19 src_7_37 (JM 23 src_7_52 (JM 30 src_7_66 (JM 39 src_7_106 (JM 49 src_7_185 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 414 src_7_286 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_35_15_7))))))))))))))
private theorem b4_1 : T 36 36 15 1 0 := JAF 106 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_36_15_1)
private theorem b4_2 : T 36 36 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 124 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_36_15_2))))))
private theorem b4_3 : T 36 36 15 3 0 := JO 36 (JM 37 src_3_23 (JM 49 src_3_24 (JM 148 src_3_40 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_36_15_3))))
private theorem b4_4 : T 36 36 15 4 0 := JO 29 (JM 30 src_4_34 (JM 45 src_4_38 (JM 170 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_36_15_4))))
private theorem b4_5 : T 36 36 15 5 0 := JO 19 (JM 23 src_5_27 (JM 32 src_5_35 (JM 74 src_5_65 (JM 202 src_5_130 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_36_15_5)))))
private theorem b4_6 : T 36 36 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 27 src_6_37 (JM 41 src_6_55 (JM 74 src_6_159 (JM 139 src_6_196 (JM 256 src_6_220 (L0 lb0 lb0_ok 231000 28000 Leaves.lf_36_15_6)))))))))
private theorem b5_1 : T 37 37 15 1 0 := JAF 98 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_37_15_1)
private theorem b5_2 : T 37 37 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 112 src_2_50 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_37_15_2))))))
private theorem b5_3 : T 37 37 15 3 0 := JO 36 (JS 37 src_3_23 (JM 45 src_3_24 (JM 132 src_3_38 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_37_15_3))))
private theorem b5_4 : T 37 37 15 4 0 := JO 29 (JM 31 src_4_34 (JM 45 src_4_44 (JM 152 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_4))))
private theorem b5_5 : T 37 37 15 5 0 := JO 19 (JM 23 src_5_27 (JM 29 src_5_35 (JM 62 src_5_47 (JM 174 src_5_128 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_5)))))
private theorem b5_6 : T 37 37 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 139 src_6_196 (JM 210 src_6_220 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_6))))))))))
private theorem b6_1 : T 38 38 15 1 0 := JAF 92 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_38_15_1)
private theorem b6_2 : T 38 38 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 104 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_38_15_2))))))
private theorem b6_3 : T 38 38 15 3 0 := JO 36 (JS 37 src_3_23 (JM 39 src_3_24 (JM 45 src_3_30 (JM 120 src_3_38 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_38_15_3)))))
private theorem b6_4 : T 38 38 15 4 0 := JO 29 (JM 30 src_4_34 (JM 32 src_4_38 (JM 45 src_4_50 (JM 138 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_4)))))
private theorem b6_5 : T 38 38 15 5 0 := JO 19 (JM 23 src_5_27 (JM 29 src_5_35 (JM 62 src_5_47 (JM 154 src_5_128 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_5)))))
private theorem b6_6 : T 38 38 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 139 src_6_196 (JM 178 src_6_220 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_6))))))))))
private theorem b7_1 : T 39 39 15 1 0 := JAF 88 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_39_15_1)
private theorem b7_2 : T 39 39 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 98 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_39_15_2))))))
private theorem b7_3 : T 39 39 15 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 45 src_3_30 (JM 110 src_3_38 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_39_15_3)))))
private theorem b7_4 : T 39 39 15 4 0 := JO 30 (JM 32 src_4_38 (JM 45 src_4_50 (JM 126 src_4_84 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_39_15_4))))
private theorem b7_5 : T 39 39 15 5 0 := JO 19 (JM 23 src_5_27 (JM 27 src_5_35 (JM 49 src_5_41 (JM 138 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_39_15_5)))))
private theorem b7_6 : T 39 39 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 108 src_6_196 (JM 154 src_6_211 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_39_15_6))))))))))
private theorem b8_1 : T 40 40 15 1 0 := JAF 84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_1)
private theorem b8_2 : T 40 40 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 92 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_2))))))
private theorem b8_3 : T 40 40 15 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 45 src_3_30 (JM 102 src_3_38 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_3)))))
private theorem b8_4 : T 40 40 15 4 0 := JO 30 (JM 31 src_4_38 (JM 32 src_4_44 (JM 41 src_4_50 (JM 114 src_4_78 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_40_15_4)))))
private theorem b8_5 : T 40 40 15 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 45 src_5_41 (JM 124 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_40_15_5)))))
private theorem b8_6 : T 40 40 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JS 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 136 src_6_196 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_40_15_6)))))))))
private theorem b9_1 : T 41 41 16 1 0 := JAF 84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_1)
private theorem b9_2 : T 41 41 16 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 92 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_2))))))
private theorem b9_3 : T 41 41 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 49 src_3_30 (JM 102 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_3)))))
private theorem b9_4 : T 41 41 16 4 0 := JO 30 (JS 31 src_4_38 (JM 33 src_4_44 (JM 45 src_4_53 (JM 114 src_4_84 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_41_16_4)))))
private theorem b9_5 : T 41 41 16 5 0 := JO 19 (JS 23 src_5_27 (JM 29 src_5_35 (JM 49 src_5_47 (JM 124 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_41_16_5)))))
private theorem b9_6 : T 41 41 16 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JS 19 src_6_27 (JM 23 src_6_37 (JM 30 src_6_46 (JM 45 src_6_74 (JM 74 src_6_174 (JM 134 src_6_196 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_41_16_6)))))))))
private theorem b10_1 : T 42 42 16 1 0 := JAF 80 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_42_16_1)
private theorem b10_2 : T 42 42 16 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 86 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_42_16_2))))))
private theorem b10_3 : T 42 42 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JM 49 src_3_31 (JM 94 src_3_40 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_42_16_3))))))
private theorem b10_4 : T 42 42 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JM 34 src_4_51 (JM 45 src_4_60 (JM 104 src_4_84 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_42_16_4))))))
private theorem b10_5 : T 42 42 16 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 29 src_5_41 (JM 49 src_5_47 (JM 114 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_42_16_5))))))
private theorem b11_1 : T 43 43 16 1 0 := JAF 78 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_1)
private theorem b11_2 : T 43 43 16 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 82 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_2))))))
private theorem b11_3 : T 43 43 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JM 49 src_3_31 (JM 90 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_3))))))
private theorem b11_4 : T 43 43 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JM 45 src_4_60 (JM 98 src_4_84 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_43_16_4)))))))
private theorem b11_5 : T 43 43 16 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 29 src_5_41 (JM 45 src_5_47 (JM 106 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_43_16_5))))))
private theorem b12_1 : T 44 45 16 1 0 := JAF 76 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_1)
private theorem b12_2 : T 44 45 16 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 78 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_2))))))
private theorem b12_3 : T 44 45 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JM 49 src_3_38 (JM 84 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_3)))))))
private theorem b12_4 : T 44 45 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 35 src_4_54 (JM 45 src_4_63 (JM 92 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_4)))))))
private theorem b12_5 : T 44 45 16 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JM 30 src_5_41 (JM 45 src_5_51 (JM 98 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_44_16_5))))))
private theorem b13_1 : T 46 47 17 1 0 := JAF 72 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_1)
private theorem b13_2 : T 46 47 17 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 76 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_2))))))
private theorem b13_3 : T 46 47 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 80 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_3)))))))
private theorem b13_4 : T 46 47 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JM 45 src_4_69 (JM 86 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_4))))))))
private theorem b13_5 : T 46 47 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 30 src_5_41 (JM 34 src_5_51 (JM 49 src_5_77 (JM 92 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_46_17_5)))))))
private theorem b14_1 : T 48 49 17 1 0 := JAF 68 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_48_17_1)
private theorem b14_2 : T 48 49 17 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 70 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_2))))))
private theorem b14_3 : T 48 49 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 74 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_3))))))))
private theorem b14_4 : T 48 49 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JS 39 src_4_69 (JM 45 src_4_76 (JM 78 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_4)))))))))
private theorem b14_5 : T 48 49 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JM 33 src_5_65 (JM 37 src_5_70 (JM 49 src_5_97 (JM 80 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_48_17_5))))))))))
private theorem b15_1 : T 50 51 17 1 0 := JAF 64 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_50_17_1)
private theorem b15_2 : T 50 51 17 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (join (PL ⟨50,51,17,2,63,some 66,257329,[src_2_47,src_2_50],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_2))))))
private theorem b15_3 : T 50 51 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 68 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_3))))))))
private theorem b15_4 : T 50 51 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JS 39 src_4_69 (JM 45 src_4_76 (JM 70 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_4)))))))))
private theorem b15_5 : T 50 51 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JM 35 src_5_80 (JM 36 src_5_85 (JM 39 src_5_92 (JM 49 src_5_103 (JM 72 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_50_17_5)))))))))))))
private theorem b16_1 : T 52 53 18 1 0 := JAF 62 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_52_18_1)
private theorem b16_2 : T 52 53 18 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (join (PL ⟨52,53,18,2,63,some 66,257329,[src_2_47,src_2_50],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_2))))))
private theorem b16_3 : T 52 53 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 66 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_3))))))))
private theorem b16_4 : T 52 53 18 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JM 49 src_4_84 (JM 68 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_4))))))))))
private theorem b16_5 : T 52 53 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JM 37 src_5_92 (JM 39 src_5_97 (JM 41 src_5_103 (JM 49 src_5_107 (JM 68 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_52_18_5)))))))))))))))
private theorem b17_1 : T 54 55 18 1 0 := JAF 60 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_54_18_1)
private theorem b17_2 : T 54 55 18 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_2)))))
private theorem b17_3 : T 54 55 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_3)))))))
private theorem b17_4 : T 54 55 18 4 0 := JO 31 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JM 49 src_4_84 (JM 64 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_4)))))))))
private theorem b17_5 : T 54 55 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JS 37 src_5_92 (JM 39 src_5_97 (JM 45 src_5_103 (JM 62 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_54_18_5))))))))))))))
private theorem b18_1 : T 56 57 18 1 0 := JAF 58 (L0 lb0 lb0_ok 251000 8000 Leaves.lf_56_18_1)
private theorem b18_2 : T 56 57 18 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 60 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_2))))
private theorem b18_3 : T 56 57 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JS 60 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_3)))))))
private theorem b18_4 : T 56 57 18 4 0 := JO 31 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JS 49 src_4_84 (JM 60 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_4)))))))))
private theorem b18_5 : T 56 57 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JS 37 src_5_92 (JS 39 src_5_97 (JM 41 src_5_103 (JM 45 src_5_107 (JM 54 src_5_114 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_56_18_5)))))))))))))))
private theorem b19_1 : T 58 59 19 1 0 := JAF 56 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_58_19_1)
private theorem b19_2 : T 58 59 19 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 58 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_2))))
private theorem b19_3 : T 58 59 19 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JS 58 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_3)))))))
private theorem b19_4 : T 58 59 19 4 0 := JO 31 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JS 49 src_4_84 (JM 58 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_4)))))))))
private theorem b20_1 : T 60 950 19 1 0 := JAF 54 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_60_19_1)
private theorem b20_2 : T 60 950 19 2 0 := JO 42 (join (PL ⟨60,950,19,2,43,some 45,257329,[src_2_29,src_2_34],.surface⟩) (join (PL ⟨60,950,19,2,46,some 50,257329,[src_2_29,src_2_36],.surface⟩) (join (PL ⟨60,950,19,2,51,some 56,257329,[src_2_42,src_2_39],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_2))))
private theorem b20_3 : T 60 950 19 3 0 := JO 39 (join (PL ⟨60,950,19,3,40,some 42,385994,[src_3_25,src_3_30],.surface⟩) (join (PL ⟨60,950,19,3,43,some 45,385994,[src_3_33,src_3_31],.surface⟩) (join (PL ⟨60,950,19,3,46,some 50,385994,[src_3_33,src_3_38],.surface⟩) (join (PL ⟨60,950,19,3,51,some 56,385994,[src_3_44,src_3_40],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_3)))))
private theorem b20_4 : T 60 950 19 4 0 := JO 32 (join (PL ⟨60,950,19,4,33,some 33,514659,[src_4_46,src_4_51],.surface⟩) (join (PL ⟨60,950,19,4,34,some 34,514659,[src_4_46,src_4_54],.surface⟩) (join (PL ⟨60,950,19,4,35,some 36,514659,[src_4_55,src_4_60],.surface⟩) (join (PL ⟨60,950,19,4,37,some 39,514659,[src_4_64,src_4_69],.surface⟩) (join (PL ⟨60,950,19,4,40,some 42,514659,[src_4_72,src_4_76],.surface⟩) (join (PL ⟨60,950,19,4,43,some 45,514659,[src_4_80,src_4_78],.surface⟩) (join (PL ⟨60,950,19,4,46,some 49,514659,[src_4_80,src_4_84],.surface⟩) (join (PL ⟨60,950,19,4,50,some 50,514659,[src_4_80,src_4_86],.surface⟩) (join (PL ⟨60,950,19,4,51,some 54,514659,[src_4_89,src_4_86],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_4))))))))))
theorem catalogue : Catalogue book_22 mWidY_22 mDeg_22 := by
  intro b a hpos hmax
  fin_cases b
  · change a ≤ 7 at hmax; interval_cases a
    · exact b0_1
    · exact b0_2
    · exact b0_3
    · exact b0_4
    · exact b0_5
    · exact b0_6
    · exact b0_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b1_1
    · exact b1_2
    · exact b1_3
    · exact b1_4
    · exact b1_5
    · exact b1_6
    · exact b1_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b2_1
    · exact b2_2
    · exact b2_3
    · exact b2_4
    · exact b2_5
    · exact b2_6
    · exact b2_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b3_1
    · exact b3_2
    · exact b3_3
    · exact b3_4
    · exact b3_5
    · exact b3_6
    · exact b3_7
  · change a ≤ 6 at hmax; interval_cases a
    · exact b4_1
    · exact b4_2
    · exact b4_3
    · exact b4_4
    · exact b4_5
    · exact b4_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b5_1
    · exact b5_2
    · exact b5_3
    · exact b5_4
    · exact b5_5
    · exact b5_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b6_1
    · exact b6_2
    · exact b6_3
    · exact b6_4
    · exact b6_5
    · exact b6_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b7_1
    · exact b7_2
    · exact b7_3
    · exact b7_4
    · exact b7_5
    · exact b7_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b8_1
    · exact b8_2
    · exact b8_3
    · exact b8_4
    · exact b8_5
    · exact b8_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b9_1
    · exact b9_2
    · exact b9_3
    · exact b9_4
    · exact b9_5
    · exact b9_6
  · change a ≤ 5 at hmax; interval_cases a
    · exact b10_1
    · exact b10_2
    · exact b10_3
    · exact b10_4
    · exact b10_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b11_1
    · exact b11_2
    · exact b11_3
    · exact b11_4
    · exact b11_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b12_1
    · exact b12_2
    · exact b12_3
    · exact b12_4
    · exact b12_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b13_1
    · exact b13_2
    · exact b13_3
    · exact b13_4
    · exact b13_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b14_1
    · exact b14_2
    · exact b14_3
    · exact b14_4
    · exact b14_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b15_1
    · exact b15_2
    · exact b15_3
    · exact b15_4
    · exact b15_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b16_1
    · exact b16_2
    · exact b16_3
    · exact b16_4
    · exact b16_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b17_1
    · exact b17_2
    · exact b17_3
    · exact b17_4
    · exact b17_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b18_1
    · exact b18_2
    · exact b18_3
    · exact b18_4
    · exact b18_5
  · change a ≤ 4 at hmax; interval_cases a
    · exact b19_1
    · exact b19_2
    · exact b19_3
    · exact b19_4
  · change a ≤ 4 at hmax; interval_cases a
    · exact b20_1
    · exact b20_2
    · exact b20_3
    · exact b20_4
end Book_22

private theorem small_22 : pricesS2 target book_22 mWidY_22 31 = true := by decide +kernel

theorem count_22 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_22.fee book_22.ordinateCredit book_22.seedCredit mDeg_22 book_22.seedMass mWidY_22)
    (loH : 2388 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2406)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274794853391355137 :=
  count_catalogue Book_22.catalogue small_22 (by decide) F Crt P loH hiH noPole res

def book_23 : Book := ⟨172732212029976232, 4544, 33072586456000, 1630200858510⟩
abbrev mWidY_23 : ℕ := 2272
abbrev mDeg_23 : ℕ := 950

namespace Book_23
private abbrev T := Tail env 2388 2406 target book_23 mWidY_23 mDeg_23
private theorem PL (b : Row env 2388 2406)
    (ok : b.check target book_23 mWidY_23 mDeg_23 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2388 2406 target book_23 mWidY_23 mDeg_23 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2406 2388 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2388) ≤ bk.shape.m * 179623 := by decide) (h7 : bk.shape.J < 131071 - 2406 := by decide)
    (h8 : bk.shape.m * 179623 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179623 := by decide) :
    Done env 2388 2406 target book_23 mWidY_23 mDeg_23 r :=
  power_rect_bank (env := env) (first := 2388) (last := 2406) (target := target) (m := book_23) (mWidY := mWidY_23) (g := mDeg_23) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_23 mWidY_23 mDeg_23 e0 c a s1 = true := by decide +kernel) :
    Done env 2388 2406 target book_23 mWidY_23 mDeg_23 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_23) (mWidY := mWidY_23) (g := mDeg_23) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem JM {e0 e1 c a s0 : ℕ} (s1 : ℕ) (sr : Source env 2388 2406) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.marked⟩ : Row env 2388 2406).check target book_23 mWidY_23 mDeg_23 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.marked⟩ ok wt trivial) tl
private theorem JS {e0 e1 c a s0 : ℕ} (s1 : ℕ) (sr : Source env 2388 2406) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.surface⟩ : Row env 2388 2406).check target book_23 mWidY_23 mDeg_23 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.surface⟩ ok wt trivial) tl
private theorem JA {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.ambient⟩ : Row env 2388 2406).check target book_23 mWidY_23 mDeg_23 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.ambient⟩ ok wt trivial) tl
private theorem JAF {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.affine⟩ : Row env 2388 2406).check target book_23 mWidY_23 mDeg_23 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.affine⟩ ok wt trivial) tl
private theorem JO {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_23 mWidY_23 mDeg_23 e0 c a s1 = true := by decide +kernel) : T e0 e1 c a s0 :=
  join (O2 e0 e1 c a s0 s1 h1 h2 h3 h4 h5) tl
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128665 - 1) loS shS)) 2406 2388 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2388) ≤ bk.shape.m * 179623 := by decide) (h7 : bk.shape.J < 131071 - 2406 := by decide)
    (h8 : bk.shape.m * 179623 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179623 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128665 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b0_1 : T 32 32 14 1 0 := JAF 140 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_32_14_1)
private theorem b0_2 : T 32 32 14 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 178 src_2_50 (L0 lb4 lb4_ok 244000 15000 Leaves.lf_32_14_2)))))
private theorem b0_3 : T 32 32 14 3 0 := JO 34 (JM 35 src_3_18 (JM 49 src_3_19 (JM 220 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_32_14_3))))
private theorem b0_4 : T 32 32 14 4 0 := JO 27 (JM 30 src_4_29 (JM 62 src_4_38 (JM 290 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_32_14_4))))
private theorem b0_5 : T 32 32 14 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 45 src_5_32 (JM 139 src_5_114 (JM 402 src_5_148 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_32_14_5))))))
private theorem b0_6 : T 32 32 14 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 582 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_32_14_6))))))))))
private theorem b0_7 : T 32 32 14 7 0 := JA 0 (JM 11 src_7_9 (JM 27 src_7_24 (JM 49 src_7_80 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 982 src_7_288 (L0 lb1 lb1_ok 184000 75000 Leaves.lf_32_14_7))))))))))
private theorem b1_1 : T 33 33 15 1 0 := JAF 140 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_33_15_1)
private theorem b1_2 : T 33 33 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 178 src_2_50 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_33_15_2)))))
private theorem b1_3 : T 33 33 15 3 0 := JO 35 (JM 36 src_3_19 (JM 49 src_3_23 (JM 218 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_33_15_3))))
private theorem b1_4 : T 33 33 15 4 0 := JO 27 (JM 31 src_4_29 (JM 62 src_4_44 (JM 284 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_33_15_4))))
private theorem b1_5 : T 33 33 15 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 45 src_5_32 (JM 139 src_5_114 (JM 394 src_5_148 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_33_15_5))))))
private theorem b1_6 : T 33 33 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 564 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_33_15_6))))))))))
private theorem b1_7 : T 33 33 15 7 0 := JA 0 (JS 11 src_7_9 (JM 27 src_7_24 (JM 49 src_7_80 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 938 src_7_288 (L0 lb1 lb1_ok 184000 75000 Leaves.lf_33_15_7))))))))))
private theorem b2_1 : T 34 34 15 1 0 := JAF 126 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_34_15_1)
private theorem b2_2 : T 34 34 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 154 src_2_50 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_34_15_2)))))
private theorem b2_3 : T 34 34 15 3 0 := JO 35 (JM 36 src_3_19 (JM 49 src_3_23 (JM 188 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_34_15_3))))
private theorem b2_4 : T 34 34 15 4 0 := JO 27 (JM 29 src_4_29 (JM 31 src_4_34 (JM 62 src_4_44 (JM 230 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_34_15_4)))))
private theorem b2_5 : T 34 34 15 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 37 src_5_35 (JM 108 src_5_95 (JM 306 src_5_141 (L0 lb0 lb0_ok 231000 28000 Leaves.lf_34_15_5))))))
private theorem b2_6 : T 34 34 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 404 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_34_15_6))))))))))
private theorem b2_7 : T 34 34 15 7 0 := JA 0 (JS 11 src_7_9 (JM 15 src_7_24 (JM 23 src_7_37 (JM 33 src_7_66 (JM 49 src_7_137 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 596 src_7_286 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_34_15_7))))))))))))
private theorem b3_1 : T 35 35 15 1 0 := JAF 114 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_35_15_1)
private theorem b3_2 : T 35 35 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 136 src_2_50 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_35_15_2)))))
private theorem b3_3 : T 35 35 15 3 0 := JO 35 (JM 36 src_3_19 (JM 37 src_3_23 (JM 49 src_3_24 (JM 168 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_3)))))
private theorem b3_4 : T 35 35 15 4 0 := JO 27 (JM 29 src_4_29 (JM 30 src_4_34 (JM 49 src_4_38 (JM 194 src_4_86 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_4)))))
private theorem b3_5 : T 35 35 15 5 0 := JO 19 (JM 23 src_5_27 (JM 30 src_5_35 (JM 74 src_5_51 (JM 244 src_5_130 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_5)))))
private theorem b3_6 : T 35 35 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 316 src_6_234 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_35_15_6)))))))))
private theorem b3_7 : T 35 35 15 7 0 := JA 0 (JS 11 src_7_9 (JM 15 src_7_24 (JM 19 src_7_37 (JM 23 src_7_52 (JM 30 src_7_66 (JM 39 src_7_106 (JM 49 src_7_185 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 414 src_7_286 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_35_15_7))))))))))))))
private theorem b4_1 : T 36 36 15 1 0 := JAF 106 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_36_15_1)
private theorem b4_2 : T 36 36 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 124 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_36_15_2)))))
private theorem b4_3 : T 36 36 15 3 0 := JO 36 (JM 37 src_3_23 (JM 49 src_3_24 (JM 148 src_3_40 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_36_15_3))))
private theorem b4_4 : T 36 36 15 4 0 := JO 29 (JM 30 src_4_34 (JM 45 src_4_38 (JM 170 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_36_15_4))))
private theorem b4_5 : T 36 36 15 5 0 := JO 19 (JM 23 src_5_27 (JM 32 src_5_35 (JM 74 src_5_65 (JM 202 src_5_130 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_36_15_5)))))
private theorem b4_6 : T 36 36 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 27 src_6_37 (JM 41 src_6_55 (JM 74 src_6_159 (JM 139 src_6_196 (JM 256 src_6_220 (L0 lb0 lb0_ok 231000 28000 Leaves.lf_36_15_6)))))))))
private theorem b5_1 : T 37 37 15 1 0 := JAF 98 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_37_15_1)
private theorem b5_2 : T 37 37 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 112 src_2_50 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_37_15_2))))))
private theorem b5_3 : T 37 37 15 3 0 := JO 36 (JM 37 src_3_23 (JM 45 src_3_24 (JM 132 src_3_38 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_37_15_3))))
private theorem b5_4 : T 37 37 15 4 0 := JO 29 (JM 31 src_4_34 (JM 45 src_4_44 (JM 152 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_4))))
private theorem b5_5 : T 37 37 15 5 0 := JO 19 (JM 23 src_5_27 (JM 29 src_5_35 (JM 62 src_5_47 (JM 174 src_5_128 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_5)))))
private theorem b5_6 : T 37 37 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 139 src_6_196 (JM 210 src_6_220 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_6))))))))))
private theorem b6_1 : T 38 38 15 1 0 := JAF 92 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_38_15_1)
private theorem b6_2 : T 38 38 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 104 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_38_15_2))))))
private theorem b6_3 : T 38 38 15 3 0 := JO 36 (JS 37 src_3_23 (JM 39 src_3_24 (JM 45 src_3_30 (JM 120 src_3_38 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_38_15_3)))))
private theorem b6_4 : T 38 38 15 4 0 := JO 29 (JM 30 src_4_34 (JM 32 src_4_38 (JM 45 src_4_50 (JM 138 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_4)))))
private theorem b6_5 : T 38 38 15 5 0 := JO 19 (JM 23 src_5_27 (JM 29 src_5_35 (JM 62 src_5_47 (JM 154 src_5_128 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_5)))))
private theorem b6_6 : T 38 38 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 139 src_6_196 (JM 178 src_6_220 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_6))))))))))
private theorem b7_1 : T 39 39 15 1 0 := JAF 88 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_39_15_1)
private theorem b7_2 : T 39 39 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 98 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_39_15_2))))))
private theorem b7_3 : T 39 39 15 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 45 src_3_30 (JM 110 src_3_38 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_39_15_3)))))
private theorem b7_4 : T 39 39 15 4 0 := JO 30 (JM 32 src_4_38 (JM 45 src_4_50 (JM 126 src_4_84 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_39_15_4))))
private theorem b7_5 : T 39 39 15 5 0 := JO 19 (JM 23 src_5_27 (JM 27 src_5_35 (JM 49 src_5_41 (JM 138 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_39_15_5)))))
private theorem b7_6 : T 39 39 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 108 src_6_196 (JM 154 src_6_211 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_39_15_6))))))))))
private theorem b8_1 : T 40 40 15 1 0 := JAF 84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_1)
private theorem b8_2 : T 40 40 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 92 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_2))))))
private theorem b8_3 : T 40 40 15 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 45 src_3_30 (JM 102 src_3_38 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_3)))))
private theorem b8_4 : T 40 40 15 4 0 := JO 30 (JM 31 src_4_38 (JM 32 src_4_44 (JM 41 src_4_50 (JM 114 src_4_78 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_40_15_4)))))
private theorem b8_5 : T 40 40 15 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 45 src_5_41 (JM 124 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_40_15_5)))))
private theorem b8_6 : T 40 40 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 136 src_6_196 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_40_15_6)))))))))
private theorem b9_1 : T 41 41 16 1 0 := JAF 84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_1)
private theorem b9_2 : T 41 41 16 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 92 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_2))))))
private theorem b9_3 : T 41 41 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 49 src_3_30 (JM 102 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_3)))))
private theorem b9_4 : T 41 41 16 4 0 := JO 30 (JS 31 src_4_38 (JM 33 src_4_44 (JM 45 src_4_53 (JM 114 src_4_84 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_41_16_4)))))
private theorem b9_5 : T 41 41 16 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 49 src_5_41 (JM 124 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_41_16_5)))))
private theorem b9_6 : T 41 41 16 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JS 19 src_6_27 (JM 23 src_6_37 (JM 30 src_6_46 (JM 45 src_6_74 (JM 74 src_6_174 (JM 134 src_6_196 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_41_16_6)))))))))
private theorem b10_1 : T 42 42 16 1 0 := JAF 80 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_42_16_1)
private theorem b10_2 : T 42 42 16 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 86 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_42_16_2)))))
private theorem b10_3 : T 42 42 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JM 49 src_3_31 (JM 94 src_3_40 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_42_16_3))))))
private theorem b10_4 : T 42 42 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JM 33 src_4_51 (JM 41 src_4_54 (JM 104 src_4_78 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_42_16_4))))))
private theorem b10_5 : T 42 42 16 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 29 src_5_41 (JM 49 src_5_47 (JM 114 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_42_16_5))))))
private theorem b11_1 : T 43 43 16 1 0 := JAF 78 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_1)
private theorem b11_2 : T 43 43 16 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 82 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_2)))))
private theorem b11_3 : T 43 43 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JM 49 src_3_31 (JM 90 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_3))))))
private theorem b11_4 : T 43 43 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JM 34 src_4_54 (JM 45 src_4_60 (JM 98 src_4_84 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_43_16_4)))))))
private theorem b11_5 : T 43 43 16 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 29 src_5_41 (JM 45 src_5_47 (JM 106 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_43_16_5))))))
private theorem b12_1 : T 44 45 16 1 0 := JAF 76 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_1)
private theorem b12_2 : T 44 45 16 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 78 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_2)))))
private theorem b12_3 : T 44 45 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JM 49 src_3_38 (JM 84 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_3)))))))
private theorem b12_4 : T 44 45 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 35 src_4_54 (JM 45 src_4_63 (JM 92 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_4)))))))
private theorem b12_5 : T 44 45 16 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JM 30 src_5_41 (JM 45 src_5_51 (JM 98 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_44_16_5))))))
private theorem b13_1 : T 46 47 17 1 0 := JAF 72 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_1)
private theorem b13_2 : T 46 47 17 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 76 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_2)))))
private theorem b13_3 : T 46 47 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 80 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_3)))))))
private theorem b13_4 : T 46 47 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JM 45 src_4_69 (JM 86 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_4))))))))
private theorem b13_5 : T 46 47 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JM 34 src_5_47 (JM 49 src_5_77 (JM 92 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_46_17_5)))))))
private theorem b14_1 : T 48 49 17 1 0 := JAF 68 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_48_17_1)
private theorem b14_2 : T 48 49 17 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 70 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_2)))))
private theorem b14_3 : T 48 49 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 74 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_3))))))))
private theorem b14_4 : T 48 49 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JS 39 src_4_69 (JM 45 src_4_76 (JM 78 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_4)))))))))
private theorem b14_5 : T 48 49 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 30 src_5_41 (JS 32 src_5_51 (JM 33 src_5_65 (JM 37 src_5_70 (JM 49 src_5_97 (JM 80 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_48_17_5)))))))))
private theorem b15_1 : T 50 51 17 1 0 := JAF 64 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_50_17_1)
private theorem b15_2 : T 50 51 17 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (join (PL ⟨50,51,17,2,63,some 66,257329,[src_2_47,src_2_50],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_2)))))
private theorem b15_3 : T 50 51 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 68 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_3))))))))
private theorem b15_4 : T 50 51 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JS 39 src_4_69 (JM 45 src_4_76 (JM 70 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_4)))))))))
private theorem b15_5 : T 50 51 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JM 35 src_5_80 (JM 36 src_5_85 (JM 39 src_5_92 (JM 49 src_5_103 (JM 72 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_50_17_5)))))))))))))
private theorem b16_1 : T 52 53 18 1 0 := JAF 62 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_52_18_1)
private theorem b16_2 : T 52 53 18 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (join (PL ⟨52,53,18,2,63,some 66,257329,[src_2_47,src_2_50],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_2)))))
private theorem b16_3 : T 52 53 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 66 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_3))))))))
private theorem b16_4 : T 52 53 18 4 0 := JO 31 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JM 49 src_4_84 (JM 68 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_4)))))))))
private theorem b16_5 : T 52 53 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JM 37 src_5_92 (JM 39 src_5_97 (JM 41 src_5_103 (JM 49 src_5_107 (JM 68 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_52_18_5)))))))))))))))
private theorem b17_1 : T 54 55 18 1 0 := JAF 60 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_54_18_1)
private theorem b17_2 : T 54 55 18 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_2))))
private theorem b17_3 : T 54 55 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_3)))))))
private theorem b17_4 : T 54 55 18 4 0 := JO 31 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JM 49 src_4_84 (JM 64 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_4)))))))))
private theorem b17_5 : T 54 55 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JS 37 src_5_92 (JM 39 src_5_97 (JM 45 src_5_103 (JM 62 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_54_18_5))))))))))))))
private theorem b18_1 : T 56 57 18 1 0 := JAF 58 (L0 lb0 lb0_ok 251000 8000 Leaves.lf_56_18_1)
private theorem b18_2 : T 56 57 18 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 60 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_2))))
private theorem b18_3 : T 56 57 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JS 60 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_3)))))))
private theorem b18_4 : T 56 57 18 4 0 := JO 31 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JS 49 src_4_84 (JM 60 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_4)))))))))
private theorem b18_5 : T 56 57 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JS 37 src_5_92 (JS 39 src_5_97 (JM 41 src_5_103 (JM 45 src_5_107 (JM 54 src_5_114 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_56_18_5)))))))))))))))
private theorem b19_1 : T 58 59 19 1 0 := JAF 56 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_58_19_1)
private theorem b19_2 : T 58 59 19 2 0 := JO 41 (JS 42 src_2_27 (JS 45 src_2_34 (JS 49 src_2_36 (JS 58 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_2)))))
private theorem b19_3 : T 58 59 19 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JS 58 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_3)))))))
private theorem b19_4 : T 58 59 19 4 0 := JO 31 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JS 49 src_4_84 (JM 58 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_4)))))))))
private theorem b20_1 : T 60 950 19 1 0 := JAF 54 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_60_19_1)
private theorem b20_2 : T 60 950 19 2 0 := JO 42 (join (PL ⟨60,950,19,2,43,some 45,257329,[src_2_29,src_2_34],.surface⟩) (join (PL ⟨60,950,19,2,46,some 50,257329,[src_2_29,src_2_36],.surface⟩) (join (PL ⟨60,950,19,2,51,some 56,257329,[src_2_42,src_2_39],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_2))))
private theorem b20_3 : T 60 950 19 3 0 := JO 39 (join (PL ⟨60,950,19,3,40,some 42,385994,[src_3_25,src_3_30],.surface⟩) (join (PL ⟨60,950,19,3,43,some 45,385994,[src_3_33,src_3_31],.surface⟩) (join (PL ⟨60,950,19,3,46,some 50,385994,[src_3_33,src_3_38],.surface⟩) (join (PL ⟨60,950,19,3,51,some 56,385994,[src_3_44,src_3_40],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_3)))))
private theorem b20_4 : T 60 950 19 4 0 := JO 32 (join (PL ⟨60,950,19,4,33,some 33,514659,[src_4_46,src_4_51],.surface⟩) (join (PL ⟨60,950,19,4,34,some 34,514659,[src_4_46,src_4_54],.surface⟩) (join (PL ⟨60,950,19,4,35,some 36,514659,[src_4_55,src_4_60],.surface⟩) (join (PL ⟨60,950,19,4,37,some 39,514659,[src_4_64,src_4_69],.surface⟩) (join (PL ⟨60,950,19,4,40,some 42,514659,[src_4_72,src_4_76],.surface⟩) (join (PL ⟨60,950,19,4,43,some 45,514659,[src_4_80,src_4_78],.surface⟩) (join (PL ⟨60,950,19,4,46,some 49,514659,[src_4_80,src_4_84],.surface⟩) (join (PL ⟨60,950,19,4,50,some 50,514659,[src_4_80,src_4_86],.surface⟩) (join (PL ⟨60,950,19,4,51,some 54,514659,[src_4_89,src_4_86],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_4))))))))))
theorem catalogue : Catalogue book_23 mWidY_23 mDeg_23 := by
  intro b a hpos hmax
  fin_cases b
  · change a ≤ 7 at hmax; interval_cases a
    · exact b0_1
    · exact b0_2
    · exact b0_3
    · exact b0_4
    · exact b0_5
    · exact b0_6
    · exact b0_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b1_1
    · exact b1_2
    · exact b1_3
    · exact b1_4
    · exact b1_5
    · exact b1_6
    · exact b1_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b2_1
    · exact b2_2
    · exact b2_3
    · exact b2_4
    · exact b2_5
    · exact b2_6
    · exact b2_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b3_1
    · exact b3_2
    · exact b3_3
    · exact b3_4
    · exact b3_5
    · exact b3_6
    · exact b3_7
  · change a ≤ 6 at hmax; interval_cases a
    · exact b4_1
    · exact b4_2
    · exact b4_3
    · exact b4_4
    · exact b4_5
    · exact b4_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b5_1
    · exact b5_2
    · exact b5_3
    · exact b5_4
    · exact b5_5
    · exact b5_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b6_1
    · exact b6_2
    · exact b6_3
    · exact b6_4
    · exact b6_5
    · exact b6_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b7_1
    · exact b7_2
    · exact b7_3
    · exact b7_4
    · exact b7_5
    · exact b7_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b8_1
    · exact b8_2
    · exact b8_3
    · exact b8_4
    · exact b8_5
    · exact b8_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b9_1
    · exact b9_2
    · exact b9_3
    · exact b9_4
    · exact b9_5
    · exact b9_6
  · change a ≤ 5 at hmax; interval_cases a
    · exact b10_1
    · exact b10_2
    · exact b10_3
    · exact b10_4
    · exact b10_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b11_1
    · exact b11_2
    · exact b11_3
    · exact b11_4
    · exact b11_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b12_1
    · exact b12_2
    · exact b12_3
    · exact b12_4
    · exact b12_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b13_1
    · exact b13_2
    · exact b13_3
    · exact b13_4
    · exact b13_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b14_1
    · exact b14_2
    · exact b14_3
    · exact b14_4
    · exact b14_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b15_1
    · exact b15_2
    · exact b15_3
    · exact b15_4
    · exact b15_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b16_1
    · exact b16_2
    · exact b16_3
    · exact b16_4
    · exact b16_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b17_1
    · exact b17_2
    · exact b17_3
    · exact b17_4
    · exact b17_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b18_1
    · exact b18_2
    · exact b18_3
    · exact b18_4
    · exact b18_5
  · change a ≤ 4 at hmax; interval_cases a
    · exact b19_1
    · exact b19_2
    · exact b19_3
    · exact b19_4
  · change a ≤ 4 at hmax; interval_cases a
    · exact b20_1
    · exact b20_2
    · exact b20_3
    · exact b20_4
end Book_23

private theorem small_23 : pricesS2 target book_23 mWidY_23 31 = true := by decide +kernel

theorem count_23 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_23.fee book_23.ordinateCredit book_23.seedCredit mDeg_23 book_23.seedMass mWidY_23)
    (loH : 2388 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2406)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274794853391355137 :=
  count_catalogue Book_23.catalogue small_23 (by decide) F Crt P loH hiH noPole res

def book_24 : Book := ⟨155180829328444431, 10235, 32000000000000, 1450000000000⟩
abbrev mWidY_24 : ℕ := 7191
abbrev mDeg_24 : ℕ := 950

namespace Book_24
private abbrev T := Tail env 2388 2406 target book_24 mWidY_24 mDeg_24
private theorem PL (b : Row env 2388 2406)
    (ok : b.check target book_24 mWidY_24 mDeg_24 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2388 2406 target book_24 mWidY_24 mDeg_24 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2406 2388 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2388) ≤ bk.shape.m * 179623 := by decide) (h7 : bk.shape.J < 131071 - 2406 := by decide)
    (h8 : bk.shape.m * 179623 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179623 := by decide) :
    Done env 2388 2406 target book_24 mWidY_24 mDeg_24 r :=
  power_rect_bank (env := env) (first := 2388) (last := 2406) (target := target) (m := book_24) (mWidY := mWidY_24) (g := mDeg_24) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_24 mWidY_24 mDeg_24 e0 c a s1 = true := by decide +kernel) :
    Done env 2388 2406 target book_24 mWidY_24 mDeg_24 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_24) (mWidY := mWidY_24) (g := mDeg_24) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem JM {e0 e1 c a s0 : ℕ} (s1 : ℕ) (sr : Source env 2388 2406) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.marked⟩ : Row env 2388 2406).check target book_24 mWidY_24 mDeg_24 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.marked⟩ ok wt trivial) tl
private theorem JS {e0 e1 c a s0 : ℕ} (s1 : ℕ) (sr : Source env 2388 2406) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.surface⟩ : Row env 2388 2406).check target book_24 mWidY_24 mDeg_24 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[sr],.surface⟩ ok wt trivial) tl
private theorem JA {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.ambient⟩ : Row env 2388 2406).check target book_24 mWidY_24 mDeg_24 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.ambient⟩ ok wt trivial) tl
private theorem JAF {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.affine⟩ : Row env 2388 2406).check target book_24 mWidY_24 mDeg_24 := by decide +kernel)
    (wt : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128665 - 1,[],.affine⟩ ok wt trivial) tl
private theorem JO {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_24 mWidY_24 mDeg_24 e0 c a s1 = true := by decide +kernel) : T e0 e1 c a s0 :=
  join (O2 e0 e1 c a s0 s1 h1 h2 h3 h4 h5) tl
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128665 - 1) loS shS)) 2406 2388 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128665 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2406 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2388) ≤ bk.shape.m * 179623 := by decide) (h7 : bk.shape.J < 131071 - 2406 := by decide)
    (h8 : bk.shape.m * 179623 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179623 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128665 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b0_1 : T 32 32 14 1 0 := JAF 140 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_32_14_1)
private theorem b0_2 : T 32 32 14 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 178 src_2_50 (L0 lb4 lb4_ok 244000 15000 Leaves.lf_32_14_2))))))
private theorem b0_3 : T 32 32 14 3 0 := JO 34 (JM 35 src_3_18 (JM 49 src_3_19 (JM 220 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_32_14_3))))
private theorem b0_4 : T 32 32 14 4 0 := JO 27 (JM 30 src_4_29 (JM 62 src_4_38 (JM 290 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_32_14_4))))
private theorem b0_5 : T 32 32 14 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 45 src_5_32 (JM 139 src_5_114 (JM 402 src_5_148 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_32_14_5))))))
private theorem b0_6 : T 32 32 14 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 582 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_32_14_6))))))))))
private theorem b0_7 : T 32 32 14 7 0 := JA 0 (JM 11 src_7_9 (JM 27 src_7_24 (JM 49 src_7_80 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 982 src_7_288 (L0 lb1 lb1_ok 184000 75000 Leaves.lf_32_14_7))))))))))
private theorem b1_1 : T 33 33 15 1 0 := JAF 140 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_33_15_1)
private theorem b1_2 : T 33 33 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 178 src_2_50 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_33_15_2))))))
private theorem b1_3 : T 33 33 15 3 0 := JO 35 (JM 36 src_3_19 (JM 49 src_3_23 (JM 218 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_33_15_3))))
private theorem b1_4 : T 33 33 15 4 0 := JO 27 (JM 31 src_4_29 (JM 62 src_4_44 (JM 284 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_33_15_4))))
private theorem b1_5 : T 33 33 15 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 45 src_5_32 (JM 139 src_5_114 (JM 394 src_5_148 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_33_15_5))))))
private theorem b1_6 : T 33 33 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 564 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_33_15_6))))))))))
private theorem b1_7 : T 33 33 15 7 0 := JA 0 (JS 11 src_7_9 (JM 15 src_7_24 (JM 27 src_7_37 (JM 49 src_7_80 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 938 src_7_288 (L0 lb1 lb1_ok 184000 75000 Leaves.lf_33_15_7)))))))))))
private theorem b2_1 : T 34 34 15 1 0 := JAF 126 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_34_15_1)
private theorem b2_2 : T 34 34 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 154 src_2_50 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_34_15_2))))))
private theorem b2_3 : T 34 34 15 3 0 := JO 35 (JM 36 src_3_19 (JM 49 src_3_23 (JM 188 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_34_15_3))))
private theorem b2_4 : T 34 34 15 4 0 := JO 27 (JM 29 src_4_29 (JM 31 src_4_34 (JM 62 src_4_44 (JM 230 src_4_96 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_34_15_4)))))
private theorem b2_5 : T 34 34 15 5 0 := JO 15 (JM 19 src_5_20 (JM 23 src_5_27 (JM 37 src_5_35 (JM 108 src_5_95 (JM 306 src_5_141 (L0 lb0 lb0_ok 231000 28000 Leaves.lf_34_15_5))))))
private theorem b2_6 : T 34 34 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 349 src_6_234 (JM 404 src_6_242 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_34_15_6))))))))))
private theorem b2_7 : T 34 34 15 7 0 := JA 0 (JS 11 src_7_9 (JM 15 src_7_24 (JM 23 src_7_37 (JM 33 src_7_66 (JM 49 src_7_137 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 596 src_7_286 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_34_15_7))))))))))))
private theorem b3_1 : T 35 35 15 1 0 := JAF 114 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_35_15_1)
private theorem b3_2 : T 35 35 15 2 0 := JO 38 (JS 39 src_2_24 (JS 41 src_2_25 (JS 45 src_2_27 (JM 62 src_2_36 (JM 136 src_2_50 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_35_15_2))))))
private theorem b3_3 : T 35 35 15 3 0 := JO 35 (JM 36 src_3_19 (JM 37 src_3_23 (JM 49 src_3_24 (JM 168 src_3_40 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_3)))))
private theorem b3_4 : T 35 35 15 4 0 := JO 27 (JM 29 src_4_29 (JM 30 src_4_34 (JM 49 src_4_38 (JM 194 src_4_86 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_4)))))
private theorem b3_5 : T 35 35 15 5 0 := JO 19 (JM 23 src_5_27 (JM 30 src_5_35 (JM 74 src_5_51 (JM 244 src_5_130 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_35_15_5)))))
private theorem b3_6 : T 35 35 15 6 0 := JA 0 (JS 11 src_6_8 (JM 15 src_6_17 (JM 23 src_6_27 (JM 37 src_6_46 (JM 74 src_6_138 (JM 139 src_6_196 (JM 278 src_6_220 (JM 316 src_6_234 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_35_15_6)))))))))
private theorem b3_7 : T 35 35 15 7 0 := JA 0 (JS 11 src_7_9 (JM 15 src_7_24 (JM 19 src_7_37 (JM 23 src_7_52 (JM 30 src_7_66 (JM 39 src_7_106 (JM 49 src_7_185 (JM 74 src_7_227 (JM 108 src_7_236 (JM 139 src_7_254 (JM 278 src_7_259 (JM 349 src_7_276 (JM 414 src_7_286 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_35_15_7))))))))))))))
private theorem b4_1 : T 36 36 15 1 0 := JAF 106 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_36_15_1)
private theorem b4_2 : T 36 36 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 124 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_36_15_2))))))
private theorem b4_3 : T 36 36 15 3 0 := JO 36 (JM 37 src_3_23 (JM 49 src_3_24 (JM 148 src_3_40 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_36_15_3))))
private theorem b4_4 : T 36 36 15 4 0 := JO 29 (JM 30 src_4_34 (JM 45 src_4_38 (JM 170 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_36_15_4))))
private theorem b4_5 : T 36 36 15 5 0 := JO 19 (JM 23 src_5_27 (JM 32 src_5_35 (JM 74 src_5_65 (JM 202 src_5_130 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_36_15_5)))))
private theorem b4_6 : T 36 36 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 27 src_6_37 (JM 41 src_6_55 (JM 74 src_6_159 (JM 139 src_6_196 (JM 256 src_6_220 (L0 lb0 lb0_ok 231000 28000 Leaves.lf_36_15_6)))))))))
private theorem b5_1 : T 37 37 15 1 0 := JAF 98 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_37_15_1)
private theorem b5_2 : T 37 37 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 112 src_2_50 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_37_15_2))))))
private theorem b5_3 : T 37 37 15 3 0 := JO 36 (JS 37 src_3_23 (JM 45 src_3_24 (JM 132 src_3_38 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_37_15_3))))
private theorem b5_4 : T 37 37 15 4 0 := JO 29 (JM 31 src_4_34 (JM 45 src_4_44 (JM 152 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_4))))
private theorem b5_5 : T 37 37 15 5 0 := JO 19 (JM 23 src_5_27 (JM 29 src_5_35 (JM 62 src_5_47 (JM 174 src_5_128 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_5)))))
private theorem b5_6 : T 37 37 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 139 src_6_196 (JM 210 src_6_220 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_37_15_6))))))))))
private theorem b6_1 : T 38 38 15 1 0 := JAF 92 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_38_15_1)
private theorem b6_2 : T 38 38 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 104 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_38_15_2))))))
private theorem b6_3 : T 38 38 15 3 0 := JO 36 (JS 37 src_3_23 (JM 39 src_3_24 (JM 45 src_3_30 (JM 120 src_3_38 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_38_15_3)))))
private theorem b6_4 : T 38 38 15 4 0 := JO 29 (JM 30 src_4_34 (JM 32 src_4_38 (JM 45 src_4_50 (JM 138 src_4_84 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_4)))))
private theorem b6_5 : T 38 38 15 5 0 := JO 19 (JM 23 src_5_27 (JM 29 src_5_35 (JM 62 src_5_47 (JM 154 src_5_128 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_5)))))
private theorem b6_6 : T 38 38 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 139 src_6_196 (JM 178 src_6_220 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_38_15_6))))))))))
private theorem b7_1 : T 39 39 15 1 0 := JAF 88 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_39_15_1)
private theorem b7_2 : T 39 39 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 98 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_39_15_2))))))
private theorem b7_3 : T 39 39 15 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 45 src_3_30 (JM 110 src_3_38 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_39_15_3)))))
private theorem b7_4 : T 39 39 15 4 0 := JO 30 (JM 32 src_4_38 (JM 45 src_4_50 (JM 126 src_4_84 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_39_15_4))))
private theorem b7_5 : T 39 39 15 5 0 := JO 19 (JM 23 src_5_27 (JM 27 src_5_35 (JM 49 src_5_41 (JM 138 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_39_15_5)))))
private theorem b7_6 : T 39 39 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JM 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 108 src_6_196 (JM 154 src_6_211 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_39_15_6))))))))))
private theorem b8_1 : T 40 40 15 1 0 := JAF 84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_1)
private theorem b8_2 : T 40 40 15 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 92 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_2))))))
private theorem b8_3 : T 40 40 15 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 45 src_3_30 (JM 102 src_3_38 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_40_15_3)))))
private theorem b8_4 : T 40 40 15 4 0 := JO 30 (JM 31 src_4_38 (JM 32 src_4_44 (JM 41 src_4_50 (JM 114 src_4_78 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_40_15_4)))))
private theorem b8_5 : T 40 40 15 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 45 src_5_41 (JM 124 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_40_15_5)))))
private theorem b8_6 : T 40 40 15 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JS 19 src_6_27 (JM 23 src_6_37 (JM 29 src_6_46 (JM 45 src_6_66 (JM 74 src_6_174 (JM 136 src_6_196 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_40_15_6)))))))))
private theorem b9_1 : T 41 41 16 1 0 := JAF 84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_1)
private theorem b9_2 : T 41 41 16 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JM 62 src_2_39 (JM 92 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_2))))))
private theorem b9_3 : T 41 41 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JM 49 src_3_30 (JM 102 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_41_16_3)))))
private theorem b9_4 : T 41 41 16 4 0 := JO 30 (JS 31 src_4_38 (JM 33 src_4_44 (JM 45 src_4_53 (JM 114 src_4_84 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_41_16_4)))))
private theorem b9_5 : T 41 41 16 5 0 := JO 19 (JS 23 src_5_27 (JM 29 src_5_35 (JM 49 src_5_47 (JM 124 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_41_16_5)))))
private theorem b9_6 : T 41 41 16 6 0 := JA 0 (JS 11 src_6_8 (JS 15 src_6_17 (JS 19 src_6_27 (JM 23 src_6_37 (JM 30 src_6_46 (JM 45 src_6_74 (JM 74 src_6_174 (JM 134 src_6_196 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_41_16_6)))))))))
private theorem b10_1 : T 42 42 16 1 0 := JAF 80 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_42_16_1)
private theorem b10_2 : T 42 42 16 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 86 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_42_16_2))))))
private theorem b10_3 : T 42 42 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JM 49 src_3_31 (JM 94 src_3_40 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_42_16_3))))))
private theorem b10_4 : T 42 42 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JM 34 src_4_51 (JM 45 src_4_60 (JM 104 src_4_84 (L0 lb2 lb2_ok 244000 15000 Leaves.lf_42_16_4))))))
private theorem b10_5 : T 42 42 16 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 29 src_5_41 (JM 49 src_5_47 (JM 114 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_42_16_5))))))
private theorem b11_1 : T 43 43 16 1 0 := JAF 78 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_1)
private theorem b11_2 : T 43 43 16 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 82 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_2))))))
private theorem b11_3 : T 43 43 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JM 49 src_3_31 (JM 90 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_43_16_3))))))
private theorem b11_4 : T 43 43 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JM 45 src_4_60 (JM 98 src_4_84 (L0 lb0 lb0_ok 244000 15000 Leaves.lf_43_16_4)))))))
private theorem b11_5 : T 43 43 16 5 0 := JO 19 (JS 23 src_5_27 (JM 27 src_5_35 (JM 29 src_5_41 (JM 45 src_5_47 (JM 106 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_43_16_5))))))
private theorem b12_1 : T 44 45 16 1 0 := JAF 76 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_1)
private theorem b12_2 : T 44 45 16 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 78 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_2))))))
private theorem b12_3 : T 44 45 16 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JM 49 src_3_38 (JM 84 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_3)))))))
private theorem b12_4 : T 44 45 16 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 35 src_4_54 (JM 45 src_4_63 (JM 92 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_44_16_4)))))))
private theorem b12_5 : T 44 45 16 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JM 30 src_5_41 (JM 45 src_5_51 (JM 98 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_44_16_5))))))
private theorem b13_1 : T 46 47 17 1 0 := JAF 72 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_1)
private theorem b13_2 : T 46 47 17 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 76 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_2))))))
private theorem b13_3 : T 46 47 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 80 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_3)))))))
private theorem b13_4 : T 46 47 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JM 45 src_4_69 (JM 86 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_46_17_4))))))))
private theorem b13_5 : T 46 47 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 30 src_5_41 (JM 34 src_5_51 (JM 49 src_5_77 (JM 92 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_46_17_5)))))))
private theorem b14_1 : T 48 49 17 1 0 := JAF 68 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_48_17_1)
private theorem b14_2 : T 48 49 17 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (JM 70 src_2_50 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_2))))))
private theorem b14_3 : T 48 49 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 74 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_3))))))))
private theorem b14_4 : T 48 49 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JS 39 src_4_69 (JM 45 src_4_76 (JM 78 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_48_17_4)))))))))
private theorem b14_5 : T 48 49 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JM 33 src_5_65 (JM 37 src_5_70 (JM 49 src_5_97 (JM 80 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_48_17_5))))))))))
private theorem b15_1 : T 50 51 17 1 0 := JAF 64 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_50_17_1)
private theorem b15_2 : T 50 51 17 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (join (PL ⟨50,51,17,2,63,some 66,257329,[src_2_47,src_2_50],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_2))))))
private theorem b15_3 : T 50 51 17 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 68 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_3))))))))
private theorem b15_4 : T 50 51 17 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 36 src_4_60 (JS 39 src_4_69 (JM 45 src_4_76 (JM 70 src_4_84 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_50_17_4)))))))))
private theorem b15_5 : T 50 51 17 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JM 35 src_5_80 (JM 36 src_5_85 (JM 39 src_5_92 (JM 49 src_5_103 (JM 72 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_50_17_5)))))))))))))
private theorem b16_1 : T 52 53 18 1 0 := JAF 62 (L0 lb3 lb3_ok 251000 8000 Leaves.lf_52_18_1)
private theorem b16_2 : T 52 53 18 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (join (PL ⟨52,53,18,2,63,some 66,257329,[src_2_47,src_2_50],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_2))))))
private theorem b16_3 : T 52 53 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (JM 66 src_3_51 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_3))))))))
private theorem b16_4 : T 52 53 18 4 0 := JO 30 (JS 31 src_4_38 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JM 49 src_4_84 (JM 68 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_52_18_4))))))))))
private theorem b16_5 : T 52 53 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JM 37 src_5_92 (JM 39 src_5_97 (JM 41 src_5_103 (JM 49 src_5_107 (JM 68 src_5_118 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_52_18_5)))))))))))))))
private theorem b17_1 : T 54 55 18 1 0 := JAF 60 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_54_18_1)
private theorem b17_2 : T 54 55 18 2 0 := JO 39 (JS 41 src_2_25 (JS 45 src_2_27 (JS 49 src_2_36 (JS 62 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_2)))))
private theorem b17_3 : T 54 55 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JM 62 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_3)))))))
private theorem b17_4 : T 54 55 18 4 0 := JO 31 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JM 49 src_4_84 (JM 64 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_54_18_4)))))))))
private theorem b17_5 : T 54 55 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JS 37 src_5_92 (JM 39 src_5_97 (JM 45 src_5_103 (JM 62 src_5_114 (L0 lb1 lb1_ok 231000 28000 Leaves.lf_54_18_5))))))))))))))
private theorem b18_1 : T 56 57 18 1 0 := JAF 58 (L0 lb0 lb0_ok 251000 8000 Leaves.lf_56_18_1)
private theorem b18_2 : T 56 57 18 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 60 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_2))))
private theorem b18_3 : T 56 57 18 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JS 60 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_3)))))))
private theorem b18_4 : T 56 57 18 4 0 := JO 31 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JS 49 src_4_84 (JM 60 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_56_18_4)))))))))
private theorem b18_5 : T 56 57 18 5 0 := JO 19 (JS 23 src_5_27 (JS 27 src_5_35 (JS 29 src_5_41 (JS 31 src_5_47 (JS 32 src_5_58 (JS 33 src_5_65 (JS 34 src_5_70 (JS 35 src_5_80 (JS 36 src_5_85 (JS 37 src_5_92 (JS 39 src_5_97 (JM 41 src_5_103 (JM 45 src_5_107 (JM 54 src_5_114 (L0 lb1 lb1_ok 211000 48000 Leaves.lf_56_18_5)))))))))))))))
private theorem b19_1 : T 58 59 19 1 0 := JAF 56 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_58_19_1)
private theorem b19_2 : T 58 59 19 2 0 := JO 41 (JS 45 src_2_27 (JS 49 src_2_36 (JS 58 src_2_39 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_2))))
private theorem b19_3 : T 58 59 19 3 0 := JO 36 (JS 37 src_3_23 (JS 39 src_3_24 (JS 41 src_3_30 (JS 45 src_3_31 (JS 49 src_3_38 (JS 58 src_3_40 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_3)))))))
private theorem b19_4 : T 58 59 19 4 0 := JO 31 (JS 32 src_4_44 (JS 33 src_4_51 (JS 34 src_4_54 (JS 37 src_4_60 (JS 41 src_4_71 (JS 45 src_4_78 (JS 49 src_4_84 (JM 58 src_4_86 (L0 lb1 lb1_ok 244000 15000 Leaves.lf_58_19_4)))))))))
private theorem b20_1 : T 60 950 19 1 0 := JAF 54 (L0 lb2 lb2_ok 251000 8000 Leaves.lf_60_19_1)
private theorem b20_2 : T 60 950 19 2 0 := JO 42 (join (PL ⟨60,950,19,2,43,some 45,257329,[src_2_29,src_2_34],.surface⟩) (join (PL ⟨60,950,19,2,46,some 50,257329,[src_2_29,src_2_36],.surface⟩) (join (PL ⟨60,950,19,2,51,some 56,257329,[src_2_42,src_2_39],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_2))))
private theorem b20_3 : T 60 950 19 3 0 := JO 39 (join (PL ⟨60,950,19,3,40,some 42,385994,[src_3_25,src_3_30],.surface⟩) (join (PL ⟨60,950,19,3,43,some 45,385994,[src_3_33,src_3_31],.surface⟩) (join (PL ⟨60,950,19,3,46,some 50,385994,[src_3_33,src_3_38],.surface⟩) (join (PL ⟨60,950,19,3,51,some 56,385994,[src_3_44,src_3_40],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_3)))))
private theorem b20_4 : T 60 950 19 4 0 := JO 32 (join (PL ⟨60,950,19,4,33,some 33,514659,[src_4_46,src_4_51],.surface⟩) (join (PL ⟨60,950,19,4,34,some 34,514659,[src_4_46,src_4_54],.surface⟩) (join (PL ⟨60,950,19,4,35,some 36,514659,[src_4_55,src_4_60],.surface⟩) (join (PL ⟨60,950,19,4,37,some 39,514659,[src_4_64,src_4_69],.surface⟩) (join (PL ⟨60,950,19,4,40,some 42,514659,[src_4_72,src_4_76],.surface⟩) (join (PL ⟨60,950,19,4,43,some 45,514659,[src_4_80,src_4_78],.surface⟩) (join (PL ⟨60,950,19,4,46,some 49,514659,[src_4_80,src_4_84],.surface⟩) (join (PL ⟨60,950,19,4,50,some 50,514659,[src_4_80,src_4_86],.surface⟩) (join (PL ⟨60,950,19,4,51,some 54,514659,[src_4_89,src_4_86],.surface⟩) (L0 lb1 lb1_ok 244000 15000 Leaves.lf_60_19_4))))))))))
theorem catalogue : Catalogue book_24 mWidY_24 mDeg_24 := by
  intro b a hpos hmax
  fin_cases b
  · change a ≤ 7 at hmax; interval_cases a
    · exact b0_1
    · exact b0_2
    · exact b0_3
    · exact b0_4
    · exact b0_5
    · exact b0_6
    · exact b0_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b1_1
    · exact b1_2
    · exact b1_3
    · exact b1_4
    · exact b1_5
    · exact b1_6
    · exact b1_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b2_1
    · exact b2_2
    · exact b2_3
    · exact b2_4
    · exact b2_5
    · exact b2_6
    · exact b2_7
  · change a ≤ 7 at hmax; interval_cases a
    · exact b3_1
    · exact b3_2
    · exact b3_3
    · exact b3_4
    · exact b3_5
    · exact b3_6
    · exact b3_7
  · change a ≤ 6 at hmax; interval_cases a
    · exact b4_1
    · exact b4_2
    · exact b4_3
    · exact b4_4
    · exact b4_5
    · exact b4_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b5_1
    · exact b5_2
    · exact b5_3
    · exact b5_4
    · exact b5_5
    · exact b5_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b6_1
    · exact b6_2
    · exact b6_3
    · exact b6_4
    · exact b6_5
    · exact b6_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b7_1
    · exact b7_2
    · exact b7_3
    · exact b7_4
    · exact b7_5
    · exact b7_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b8_1
    · exact b8_2
    · exact b8_3
    · exact b8_4
    · exact b8_5
    · exact b8_6
  · change a ≤ 6 at hmax; interval_cases a
    · exact b9_1
    · exact b9_2
    · exact b9_3
    · exact b9_4
    · exact b9_5
    · exact b9_6
  · change a ≤ 5 at hmax; interval_cases a
    · exact b10_1
    · exact b10_2
    · exact b10_3
    · exact b10_4
    · exact b10_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b11_1
    · exact b11_2
    · exact b11_3
    · exact b11_4
    · exact b11_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b12_1
    · exact b12_2
    · exact b12_3
    · exact b12_4
    · exact b12_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b13_1
    · exact b13_2
    · exact b13_3
    · exact b13_4
    · exact b13_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b14_1
    · exact b14_2
    · exact b14_3
    · exact b14_4
    · exact b14_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b15_1
    · exact b15_2
    · exact b15_3
    · exact b15_4
    · exact b15_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b16_1
    · exact b16_2
    · exact b16_3
    · exact b16_4
    · exact b16_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b17_1
    · exact b17_2
    · exact b17_3
    · exact b17_4
    · exact b17_5
  · change a ≤ 5 at hmax; interval_cases a
    · exact b18_1
    · exact b18_2
    · exact b18_3
    · exact b18_4
    · exact b18_5
  · change a ≤ 4 at hmax; interval_cases a
    · exact b19_1
    · exact b19_2
    · exact b19_3
    · exact b19_4
  · change a ≤ 4 at hmax; interval_cases a
    · exact b20_1
    · exact b20_2
    · exact b20_3
    · exact b20_4
end Book_24

private theorem small_24 : pricesS2 target book_24 mWidY_24 31 = true := by decide +kernel

theorem count_24 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_24.fee book_24.ordinateCredit book_24.seedCredit mDeg_24 book_24.seedMass mWidY_24)
    (loH : 2388 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2406)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274794853391355137 :=
  count_catalogue Book_24.catalogue small_24 (by decide) F Crt P loH hiH noPole res

end
end Koala6978.Band78B.Books

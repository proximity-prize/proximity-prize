import ProximityPrize.SubmissionLower.Band78D_SpreadWide
import ProximityPrize.SubmissionLower.Band78D_OrdSources
import ProximityPrize.SubmissionLower.Band78D_Leaves

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Koala6978.Band78D.Books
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
open Koala6978.Band78D.Classification (grade content maxGraph band band_top lower_bound graph_above)
open Koala6978.Band78D.OrdSources
open Koala6978.Band78D
open scoped Classical

def upperN (cap : ℕ) : ℕ → ℕ
  | 0 => 31
  | 1 => 32
  | 2 => 33
  | 3 => 34
  | 4 => 35
  | 5 => 36
  | 6 => 37
  | 7 => 38
  | 8 => 39
  | 9 => 40
  | 10 => 41
  | 11 => 42
  | 12 => 43
  | 13 => 45
  | 14 => 47
  | 15 => 49
  | 16 => 51
  | 17 => 53
  | 18 => 55
  | 19 => 57
  | _ => cap
def upper (cap : ℕ) (b : Fin 21) : ℕ := upperN cap b.val

theorem upper_band {e cap : ℕ} (room : e ≤ cap) : e ≤ upper cap (band e) := by
  rcases Nat.lt_or_ge e 31 with h0 | h0
  · exact (Nat.le_of_lt_succ (Nat.lt_succ_of_lt h0)).trans (by unfold band; rw [ite_eq_left (by omega)]; show 31 ≤ 31; decide)
  rcases Nat.lt_or_ge e 58 with hl | hl
  · interval_cases e
    · show 31 ≤ 31; decide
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
  · rw [band_top hl]; exact room

def Catalogue (m : Book) (mWidY g : ℕ) : Prop :=
  ∀ (b : Fin 21) (a : ℕ), 0 < a → a ≤ maxGraph b →
    Tail env 2407 2486 target m mWidY g (grade b) (upper g b) (content b) a 0

theorem count_catalogue {m : Book} {mWidY g : ℕ} (valid : Catalogue m mWidY g)
    (small : pricesS2 target m mWidY 30 = true) (char : 59 * m.seedMass < p)
    {u del} {M : Model u del} {Γ} (F : Family M Γ) {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env m.fee m.ordinateCredit m.seedCredit g m.seedMass mWidY)
    (loH : 2407 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2486)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) : Γ.card ≤ target := by
  have hi2733 : M.overhead.toNat ≤ 2798 := hiH.trans (by decide)
  by_cases tiny : P.projected.natDegree ≤ 30
  · exact count_small_s2 small (by decide) char F Crt P hi2733 tiny
  have large : 31 ≤ P.projected.natDegree := by omega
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
  let x : Context env 2407 2486 m mWidY g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
    content b, ctrl, by decide, by decide, loH, hiH, noPole, res⟩
  have positive : 0 < G.graphDegree := by
    unfold Pade.Row.graphDegree; exact (Nat.zero_lt_succ _).trans_le (le_max_left ..)
  exact valid b G.graphDegree positive cap x ⟨lower_bound large, upper_band P.degree_cap,
    rfl, rfl, Nat.zero_le _, by simp⟩


private abbrev lb0 := Leaves.lbank_2739_3813_828_205000
private abbrev lb0_ok := Leaves.lbank_2739_3813_828_205000_ok
private abbrev lb1 := Leaves.lbank_2263_3150_684_205000
private abbrev lb1_ok := Leaves.lbank_2263_3150_684_205000_ok
private abbrev lb2 := Leaves.lbank_2978_4145_900_205000
private abbrev lb2_ok := Leaves.lbank_2978_4145_900_205000_ok
private abbrev lb3 := Leaves.lbank_2501_3481_756_205000
private abbrev lb3_ok := Leaves.lbank_2501_3481_756_205000_ok
private abbrev lb4 := Leaves.lbank_2507_3481_756_205000
private abbrev lb4_ok := Leaves.lbank_2507_3481_756_205000_ok
private abbrev lb5 := Leaves.lbank_2029_2818_612_205000
private abbrev lb5_ok := Leaves.lbank_2029_2818_612_205000_ok

def book_0 : Book := ⟨157250761106276164, 15200, 36000000000000, 1450000000000⟩
abbrev mWidY_0 : ℕ := 7600
abbrev mDeg_0 : ℕ := 950

namespace Book_0
private abbrev T := Tail env 2407 2486 target book_0 mWidY_0 mDeg_0
private theorem PL (b : Row env 2407 2486)
    (ok : b.check target book_0 mWidY_0 mDeg_0 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2486 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2407 2486 target book_0 mWidY_0 mDeg_0 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2486 2407 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2486 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2407) ≤ bk.shape.m * 179623 := by decide) (h7 : bk.shape.J < 131071 - 2486 := by decide)
    (h8 : bk.shape.m * 179623 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179623 := by decide) :
    Done env 2407 2486 target book_0 mWidY_0 mDeg_0 r :=
  power_rect_bank (env := env) (first := 2407) (last := 2486) (target := target) (m := book_0) (mWidY := mWidY_0) (g := mDeg_0) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_0 mWidY_0 mDeg_0 e0 c a s1 = true := by decide +kernel) :
    Done env 2407 2486 target book_0 mWidY_0 mDeg_0 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_0) (mWidY := mWidY_0) (g := mDeg_0) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem JM {e0 e1 c a s0 : ℕ} (s1 : ℕ) (sr : Source env 2407 2486) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128585 - 1,[sr],.marked⟩ : Row env 2407 2486).check target book_0 mWidY_0 mDeg_0 := by decide +kernel)
    (wt : a * 128585 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2486 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128585 - 1,[sr],.marked⟩ ok wt trivial) tl
private theorem JS {e0 e1 c a s0 : ℕ} (s1 : ℕ) (sr : Source env 2407 2486) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128585 - 1,[sr],.surface⟩ : Row env 2407 2486).check target book_0 mWidY_0 mDeg_0 := by decide +kernel)
    (wt : a * 128585 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2486 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128585 - 1,[sr],.surface⟩ ok wt trivial) tl
private theorem JA {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128585 - 1,[],.ambient⟩ : Row env 2407 2486).check target book_0 mWidY_0 mDeg_0 := by decide +kernel)
    (wt : a * 128585 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2486 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128585 - 1,[],.ambient⟩ ok wt trivial) tl
private theorem JAF {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128585 - 1,[],.affine⟩ : Row env 2407 2486).check target book_0 mWidY_0 mDeg_0 := by decide +kernel)
    (wt : a * 128585 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2486 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128585 - 1,[],.affine⟩ ok wt trivial) tl
private theorem JO {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_0 mWidY_0 mDeg_0 e0 c a s1 = true := by decide +kernel) : T e0 e1 c a s0 :=
  join (O2 e0 e1 c a s0 s1 h1 h2 h3 h4 h5) tl
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128585 - 1) loS shS)) 2486 2407 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128585 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2486 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2407) ≤ bk.shape.m * 179623 := by decide) (h7 : bk.shape.J < 131071 - 2486 := by decide)
    (h8 : bk.shape.m * 179623 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179623 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128585 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b0_1 : T 31 31 14 1 0 := JAF 148 (L0 lb0 lb0_ok 190000 15000 Leaves.lf_31_14_1)
private theorem b0_2 : T 31 31 14 2 0 := JO 41 (JS 45 src_2_22 (JM 62 src_2_30 (JM 192 src_2_44 (L0 lb1 lb1_ok 190000 15000 Leaves.lf_31_14_2))))
private theorem b0_3 : T 31 31 14 3 0 := JO 35 (JM 36 src_3_17 (JM 50 src_3_21 (JM 240 src_3_43 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_31_14_3))))
private theorem b0_4 : T 31 31 14 4 0 := JO 27 (JM 30 src_4_24 (JM 62 src_4_34 (JM 326 src_4_88 (L0 lb3 lb3_ok 177000 28000 Leaves.lf_31_14_4))))
private theorem b0_5 : T 31 31 14 5 0 := JO 15 (JM 19 src_5_17 (JM 23 src_5_22 (JM 36 src_5_32 (JM 108 src_5_93 (JM 278 src_5_148 (JM 466 src_5_170 (L0 lb2 lb2_ok 157000 48000 Leaves.lf_31_14_5)))))))
private theorem b0_6 : T 31 31 14 6 0 := JO 11 (JM 19 src_6_17 (JM 34 src_6_39 (JM 74 src_6_116 (JM 139 src_6_194 (JM 278 src_6_214 (JM 349 src_6_230 (JM 740 src_6_242 (L0 lb0 lb0_ok 157000 48000 Leaves.lf_31_14_6))))))))
private theorem b0_7 : T 31 31 14 7 0 := JA 0 (JM 11 src_7_11 (JM 15 src_7_24 (JM 27 src_7_36 (JM 45 src_7_72 (JM 74 src_7_203 (JM 108 src_7_229 (JM 139 src_7_246 (JM 278 src_7_252 (JM 349 src_7_266 (JM 1099 src_7_279 (JM 1436 src_7_294 (L0 lb3 lb3_ok 136667 68333 Leaves.lf_31_14_7))))))))))))
private theorem b1_1 : T 32 32 14 1 0 := JAF 132 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_32_14_1)
private theorem b1_2 : T 32 32 14 2 0 := JO 41 (JS 45 src_2_22 (JM 62 src_2_30 (JM 164 src_2_44 (L0 lb3 lb3_ok 190000 15000 Leaves.lf_32_14_2))))
private theorem b1_3 : T 32 32 14 3 0 := JO 35 (JM 36 src_3_17 (JM 49 src_3_21 (JM 202 src_3_37 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_32_14_3))))
private theorem b1_4 : T 32 32 14 4 0 := JO 27 (JM 29 src_4_24 (JM 31 src_4_29 (JM 62 src_4_38 (JM 254 src_4_88 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_32_14_4)))))
private theorem b1_5 : T 32 32 14 5 0 := JO 15 (JM 19 src_5_17 (JM 23 src_5_22 (JM 45 src_5_29 (JM 139 src_5_117 (JM 348 src_5_158 (L0 lb3 lb3_ok 177000 28000 Leaves.lf_32_14_5))))))
private theorem b1_6 : T 32 32 14 6 0 := JO 11 (JM 15 src_6_17 (JM 23 src_6_30 (JM 37 src_6_49 (JM 74 src_6_144 (JM 139 src_6_194 (JM 278 src_6_214 (JM 349 src_6_230 (JM 480 src_6_241 (L0 lb2 lb2_ok 157000 48000 Leaves.lf_32_14_6)))))))))
private theorem b1_7 : T 32 32 14 7 0 := JA 0 (JM 11 src_7_11 (JM 15 src_7_24 (JM 27 src_7_36 (JM 45 src_7_72 (JM 74 src_7_203 (JM 108 src_7_229 (JM 139 src_7_246 (JM 278 src_7_252 (JM 349 src_7_266 (JM 772 src_7_279 (L0 lb3 lb3_ok 157000 48000 Leaves.lf_32_14_7)))))))))))
private theorem b2_1 : T 33 33 14 1 0 := JAF 118 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_33_14_1)
private theorem b2_2 : T 33 33 14 2 0 := JO 41 (JS 45 src_2_22 (JM 62 src_2_30 (JM 142 src_2_44 (L0 lb3 lb3_ok 190000 15000 Leaves.lf_33_14_2))))
private theorem b2_3 : T 33 33 14 3 0 := JO 36 (JM 37 src_3_21 (JM 49 src_3_22 (JM 176 src_3_37 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_33_14_3))))
private theorem b2_4 : T 33 33 14 4 0 := JO 27 (JM 29 src_4_24 (JM 30 src_4_29 (JM 49 src_4_34 (JM 208 src_4_78 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_33_14_4)))))
private theorem b2_5 : T 33 33 14 5 0 := JO 15 (JM 19 src_5_17 (JM 30 src_5_22 (JM 74 src_5_53 (JM 268 src_5_138 (L0 lb0 lb0_ok 177000 28000 Leaves.lf_33_14_5)))))
private theorem b2_6 : T 33 33 14 6 0 := JO 11 (JM 15 src_6_17 (JM 23 src_6_30 (JM 37 src_6_49 (JM 74 src_6_144 (JM 139 src_6_194 (JM 278 src_6_214 (JM 349 src_6_230 (JM 356 src_6_240 (L0 lb2 lb2_ok 157000 48000 Leaves.lf_33_14_6)))))))))
private theorem b2_7 : T 33 33 14 7 0 := JA 0 (JS 11 src_7_11 (JM 15 src_7_24 (JM 27 src_7_36 (JM 45 src_7_72 (JM 74 src_7_203 (JM 108 src_7_229 (JM 139 src_7_246 (JM 278 src_7_252 (JM 349 src_7_266 (JM 494 src_7_279 (L0 lb2 lb2_ok 157000 48000 Leaves.lf_33_14_7)))))))))))
private theorem b3_1 : T 34 34 14 1 0 := JAF 108 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_34_14_1)
private theorem b3_2 : T 34 34 14 2 0 := JO 41 (JS 45 src_2_22 (JM 62 src_2_30 (JM 128 src_2_44 (L0 lb0 lb0_ok 190000 15000 Leaves.lf_34_14_2))))
private theorem b3_3 : T 34 34 14 3 0 := JO 36 (JM 37 src_3_21 (JM 45 src_3_22 (JM 152 src_3_35 (L0 lb1 lb1_ok 190000 15000 Leaves.lf_34_14_3))))
private theorem b3_4 : T 34 34 14 4 0 := JO 29 (JM 30 src_4_29 (JM 45 src_4_34 (JM 178 src_4_76 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_34_14_4))))
private theorem b3_5 : T 34 34 14 5 0 := JO 19 (JM 23 src_5_22 (JM 31 src_5_32 (JM 74 src_5_58 (JM 218 src_5_138 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_34_14_5)))))
private theorem b3_6 : T 34 34 14 6 0 := JO 11 (JM 15 src_6_17 (JM 23 src_6_30 (JM 37 src_6_49 (JM 74 src_6_144 (JM 139 src_6_194 (JM 278 src_6_214 (L0 lb3 lb3_ok 177000 28000 Leaves.lf_34_14_6)))))))
private theorem b4_1 : T 35 35 14 1 0 := JAF 100 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_35_14_1)
private theorem b4_2 : T 35 35 14 2 0 := JO 41 (JS 45 src_2_22 (JS 49 src_2_30 (JM 62 src_2_33 (JM 116 src_2_44 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_35_14_2)))))
private theorem b4_3 : T 35 35 14 3 0 := JO 36 (JM 37 src_3_21 (JM 45 src_3_22 (JM 136 src_3_35 (L0 lb3 lb3_ok 190000 15000 Leaves.lf_35_14_3))))
private theorem b4_4 : T 35 35 14 4 0 := JO 29 (JM 30 src_4_29 (JM 45 src_4_34 (JM 158 src_4_76 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_35_14_4))))
private theorem b4_5 : T 35 35 14 5 0 := JO 19 (JM 23 src_5_22 (JM 29 src_5_32 (JM 62 src_5_45 (JM 182 src_5_136 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_35_14_5)))))
private theorem b4_6 : T 35 35 14 6 0 := JO 11 (JM 15 src_6_17 (JM 23 src_6_30 (JM 37 src_6_49 (JM 74 src_6_144 (JM 139 src_6_194 (JM 224 src_6_217 (L0 lb0 lb0_ok 177000 28000 Leaves.lf_35_14_6)))))))
private theorem b5_1 : T 36 36 15 1 0 := JAF 100 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_36_15_1)
private theorem b5_2 : T 36 36 15 2 0 := JO 41 (JS 45 src_2_22 (JS 49 src_2_30 (JM 62 src_2_33 (JM 114 src_2_44 (L0 lb0 lb0_ok 190000 15000 Leaves.lf_36_15_2)))))
private theorem b5_3 : T 36 36 15 3 0 := JO 36 (JM 37 src_3_21 (JM 45 src_3_22 (JM 134 src_3_35 (L0 lb3 lb3_ok 190000 15000 Leaves.lf_36_15_3))))
private theorem b5_4 : T 36 36 15 4 0 := JO 29 (JM 31 src_4_29 (JM 45 src_4_38 (JM 156 src_4_76 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_36_15_4))))
private theorem b5_5 : T 36 36 15 5 0 := JO 19 (JM 23 src_5_22 (JM 29 src_5_32 (JM 62 src_5_45 (JM 180 src_5_136 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_36_15_5)))))
private theorem b5_6 : T 36 36 15 6 0 := JO 11 (JS 15 src_6_17 (JM 19 src_6_30 (JM 27 src_6_39 (JM 41 src_6_59 (JM 74 src_6_163 (JM 139 src_6_194 (JM 220 src_6_217 (L0 lb0 lb0_ok 177000 28000 Leaves.lf_36_15_6))))))))
private theorem b6_1 : T 37 37 15 1 0 := JAF 94 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_37_15_1)
private theorem b6_2 : T 37 37 15 2 0 := JO 41 (JS 45 src_2_22 (JS 49 src_2_30 (JM 62 src_2_33 (JM 106 src_2_44 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_37_15_2)))))
private theorem b6_3 : T 37 37 15 3 0 := JO 37 (JM 39 src_3_22 (JM 45 src_3_28 (JM 120 src_3_35 (L0 lb3 lb3_ok 190000 15000 Leaves.lf_37_15_3))))
private theorem b6_4 : T 37 37 15 4 0 := JO 29 (JM 30 src_4_29 (JM 31 src_4_34 (JM 45 src_4_38 (JM 140 src_4_76 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_37_15_4)))))
private theorem b6_5 : T 37 37 15 5 0 := JO 19 (JM 23 src_5_22 (JM 29 src_5_32 (JM 62 src_5_45 (JM 156 src_5_136 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_37_15_5)))))
private theorem b6_6 : T 37 37 15 6 0 := JO 11 (JS 15 src_6_17 (JM 19 src_6_30 (JM 27 src_6_39 (JM 41 src_6_59 (JM 74 src_6_163 (JM 139 src_6_194 (JM 182 src_6_217 (L0 lb0 lb0_ok 177000 28000 Leaves.lf_37_15_6))))))))
private theorem b7_1 : T 38 38 15 1 0 := JAF 88 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_38_15_1)
private theorem b7_2 : T 38 38 15 2 0 := JO 41 (JS 45 src_2_22 (JS 49 src_2_30 (JM 62 src_2_33 (JM 98 src_2_44 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_38_15_2)))))
private theorem b7_3 : T 38 38 15 3 0 := JO 37 (JM 39 src_3_22 (JM 45 src_3_28 (JM 110 src_3_35 (L0 lb0 lb0_ok 190000 15000 Leaves.lf_38_15_3))))
private theorem b7_4 : T 38 38 15 4 0 := JO 30 (JM 32 src_4_34 (JM 45 src_4_43 (JM 126 src_4_76 (L0 lb1 lb1_ok 190000 15000 Leaves.lf_38_15_4))))
private theorem b7_5 : T 38 38 15 5 0 := JO 19 (JM 23 src_5_22 (JM 27 src_5_32 (JM 49 src_5_38 (JM 138 src_5_126 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_38_15_5)))))
private theorem b7_6 : T 38 38 15 6 0 := JO 11 (JS 15 src_6_17 (JM 19 src_6_30 (JM 27 src_6_39 (JM 41 src_6_59 (JM 74 src_6_163 (JM 108 src_6_194 (JM 156 src_6_207 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_38_15_6))))))))
private theorem b8_1 : T 39 39 15 1 0 := JAF 84 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_39_15_1)
private theorem b8_2 : T 39 39 15 2 0 := JO 41 (JS 45 src_2_22 (JS 49 src_2_30 (JM 62 src_2_33 (JM 92 src_2_44 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_39_15_2)))))
private theorem b8_3 : T 39 39 15 3 0 := JO 37 (JS 39 src_3_22 (JM 45 src_3_28 (JM 102 src_3_35 (L0 lb0 lb0_ok 190000 15000 Leaves.lf_39_15_3))))
private theorem b8_4 : T 39 39 15 4 0 := JO 30 (JM 31 src_4_34 (JM 32 src_4_38 (JM 41 src_4_43 (JM 114 src_4_71 (L0 lb3 lb3_ok 190000 15000 Leaves.lf_39_15_4)))))
private theorem b8_5 : T 39 39 15 5 0 := JO 19 (JM 23 src_5_22 (JM 27 src_5_32 (JM 45 src_5_38 (JM 124 src_5_120 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_39_15_5)))))
private theorem b8_6 : T 39 39 15 6 0 := JO 11 (JS 15 src_6_17 (JM 19 src_6_30 (JM 27 src_6_39 (JM 41 src_6_59 (JM 74 src_6_163 (JM 136 src_6_194 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_39_15_6)))))))
private theorem b9_1 : T 40 40 15 1 0 := JAF 80 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_40_15_1)
private theorem b9_2 : T 40 40 15 2 0 := JO 41 (JS 45 src_2_22 (JS 49 src_2_30 (JM 62 src_2_33 (JM 86 src_2_44 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_40_15_2)))))
private theorem b9_3 : T 40 40 15 3 0 := JO 37 (JS 39 src_3_22 (JM 45 src_3_28 (JM 94 src_3_35 (L0 lb0 lb0_ok 190000 15000 Leaves.lf_40_15_3))))
private theorem b9_4 : T 40 40 15 4 0 := JO 31 (JM 32 src_4_38 (JM 41 src_4_43 (JM 104 src_4_71 (L0 lb3 lb3_ok 190000 15000 Leaves.lf_40_15_4))))
private theorem b9_5 : T 40 40 15 5 0 := JO 19 (JS 23 src_5_22 (JM 27 src_5_32 (JM 45 src_5_38 (JM 114 src_5_120 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_40_15_5)))))
private theorem b10_1 : T 41 41 15 1 0 := JAF 78 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_41_15_1)
private theorem b10_2 : T 41 41 15 2 0 := JO 41 (JS 45 src_2_22 (JS 49 src_2_30 (JS 62 src_2_33 (JM 82 src_2_44 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_41_15_2)))))
private theorem b10_3 : T 41 41 15 3 0 := JO 37 (JS 39 src_3_22 (JS 41 src_3_28 (JM 45 src_3_29 (JM 88 src_3_35 (L0 lb0 lb0_ok 190000 15000 Leaves.lf_41_15_3)))))
private theorem b10_4 : T 41 41 15 4 0 := JO 31 (JM 32 src_4_38 (JM 33 src_4_43 (JM 41 src_4_46 (JM 96 src_4_71 (L0 lb3 lb3_ok 190000 15000 Leaves.lf_41_15_4)))))
private theorem b10_5 : T 41 41 15 5 0 := JO 19 (JS 23 src_5_22 (JM 27 src_5_32 (JM 45 src_5_38 (JM 104 src_5_120 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_41_15_5)))))
private theorem b11_1 : T 42 42 15 1 0 := JAF 74 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_42_15_1)
private theorem b11_2 : T 42 42 15 2 0 := JO 41 (JS 45 src_2_22 (JS 49 src_2_30 (JS 62 src_2_33 (JM 78 src_2_44 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_42_15_2)))))
private theorem b11_3 : T 42 42 15 3 0 := JO 37 (JS 39 src_3_22 (JS 41 src_3_28 (JM 45 src_3_29 (JM 84 src_3_35 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_42_15_3)))))
private theorem b11_4 : T 42 42 15 4 0 := JO 31 (JS 32 src_4_38 (JS 33 src_4_43 (JM 34 src_4_46 (JM 41 src_4_53 (JM 90 src_4_71 (L0 lb0 lb0_ok 190000 15000 Leaves.lf_42_15_4))))))
private theorem b11_5 : T 42 42 15 5 0 := JO 19 (JS 23 src_5_22 (JM 27 src_5_32 (JM 41 src_5_38 (JM 98 src_5_111 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_42_15_5)))))
private theorem b12_1 : T 43 43 16 1 0 := JAF 74 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_43_16_1)
private theorem b12_2 : T 43 43 16 2 0 := JO 41 (JS 45 src_2_22 (JS 49 src_2_30 (JS 62 src_2_33 (JM 78 src_2_44 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_43_16_2)))))
private theorem b12_3 : T 43 43 16 3 0 := JO 37 (JS 39 src_3_22 (JS 41 src_3_28 (JM 49 src_3_29 (JM 84 src_3_37 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_43_16_3)))))
private theorem b12_4 : T 43 43 16 4 0 := JO 31 (JS 32 src_4_38 (JS 33 src_4_43 (JS 34 src_4_46 (JM 41 src_4_53 (JM 90 src_4_71 (L0 lb0 lb0_ok 190000 15000 Leaves.lf_43_16_4))))))
private theorem b12_5 : T 43 43 16 5 0 := JO 19 (JS 23 src_5_22 (JM 27 src_5_32 (JM 41 src_5_38 (JM 96 src_5_113 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_43_16_5)))))
private theorem b13_1 : T 44 45 16 1 0 := JAF 72 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_44_16_1)
private theorem b13_2 : T 44 45 16 2 0 := JO 41 (JS 45 src_2_22 (JS 49 src_2_30 (JS 62 src_2_33 (JM 74 src_2_44 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_44_16_2)))))
private theorem b13_3 : T 44 45 16 3 0 := JO 37 (JS 39 src_3_22 (JS 41 src_3_28 (JS 45 src_3_29 (JM 49 src_3_35 (JM 80 src_3_37 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_44_16_3))))))
private theorem b13_4 : T 44 45 16 4 0 := JO 31 (JS 32 src_4_38 (JS 33 src_4_43 (JS 34 src_4_46 (JS 36 src_4_53 (JM 45 src_4_61 (JM 84 src_4_76 (L0 lb0 lb0_ok 190000 15000 Leaves.lf_44_16_4)))))))
private theorem b13_5 : T 44 45 16 5 0 := JO 19 (JS 23 src_5_22 (JS 27 src_5_32 (JM 30 src_5_38 (JM 45 src_5_53 (JM 90 src_5_120 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_44_16_5))))))
private theorem b14_1 : T 46 47 16 1 0 := JAF 66 (L0 lb1 lb1_ok 197000 8000 Leaves.lf_46_16_1)
private theorem b14_2 : T 46 47 16 2 0 := JO 41 (JS 42 src_2_22 (JS 45 src_2_29 (JS 49 src_2_30 (JS 62 src_2_33 (JM 70 src_2_44 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_46_16_2))))))
private theorem b14_3 : T 46 47 16 3 0 := JO 37 (JS 39 src_3_22 (JS 41 src_3_28 (JS 45 src_3_29 (JS 49 src_3_35 (JM 72 src_3_37 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_46_16_3))))))
private theorem b14_4 : T 46 47 16 4 0 := JO 31 (JS 32 src_4_38 (JS 33 src_4_43 (JS 34 src_4_46 (JS 35 src_4_53 (JS 37 src_4_56 (JM 45 src_4_63 (JM 76 src_4_76 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_46_16_4))))))))
private theorem b14_5 : T 46 47 16 5 0 := JO 19 (JS 23 src_5_22 (JS 27 src_5_32 (JS 29 src_5_38 (JM 33 src_5_45 (JM 45 src_5_73 (JM 78 src_5_120 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_46_16_5)))))))
private theorem b15_1 : T 48 49 16 1 0 := JAF 62 (L0 lb1 lb1_ok 197000 8000 Leaves.lf_48_16_1)
private theorem b15_2 : T 48 49 16 2 0 := JO 41 (JS 42 src_2_22 (JS 45 src_2_29 (JS 49 src_2_30 (JS 62 src_2_33 (JS 66 src_2_44 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_48_16_2))))))
private theorem b15_3 : T 48 49 16 3 0 := JO 37 (JS 39 src_3_22 (JS 41 src_3_28 (JS 45 src_3_29 (JS 49 src_3_35 (JM 68 src_3_37 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_48_16_3))))))
private theorem b15_4 : T 48 49 16 4 0 := JO 31 (JS 32 src_4_38 (JS 33 src_4_43 (JS 34 src_4_46 (JS 36 src_4_53 (JS 39 src_4_61 (JM 45 src_4_69 (JM 70 src_4_76 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_48_16_4))))))))
private theorem b15_5 : T 48 49 16 5 0 := JO 19 (JS 23 src_5_22 (JS 27 src_5_32 (JS 30 src_5_38 (JS 32 src_5_53 (JM 35 src_5_65 (JM 45 src_5_85 (JM 70 src_5_120 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_48_16_5))))))))
private theorem b16_1 : T 50 51 17 1 0 := JAF 60 (L0 lb1 lb1_ok 197000 8000 Leaves.lf_50_17_1)
private theorem b16_2 : T 50 51 17 2 0 := JO 41 (JS 42 src_2_22 (JS 45 src_2_29 (JS 49 src_2_30 (JS 62 src_2_33 (JS 64 src_2_44 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_50_17_2))))))
private theorem b16_3 : T 50 51 17 3 0 := JO 37 (JS 39 src_3_22 (JS 41 src_3_28 (JS 45 src_3_29 (JS 49 src_3_35 (JM 64 src_3_37 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_50_17_3))))))
private theorem b16_4 : T 50 51 17 4 0 := JO 31 (JS 32 src_4_38 (JS 33 src_4_43 (JS 34 src_4_46 (JS 35 src_4_53 (JS 37 src_4_56 (JS 41 src_4_63 (JM 45 src_4_71 (JM 66 src_4_76 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_50_17_4)))))))))
private theorem b16_5 : T 50 51 17 5 0 := JO 19 (JS 23 src_5_22 (JS 27 src_5_32 (JS 29 src_5_38 (JS 31 src_5_45 (JS 33 src_5_58 (JS 34 src_5_73 (JS 35 src_5_78 (JM 37 src_5_88 (JM 45 src_5_101 (JM 66 src_5_120 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_50_17_5)))))))))))
private theorem b17_1 : T 52 53 17 1 0 := JAF 58 (L0 lb3 lb3_ok 197000 8000 Leaves.lf_52_17_1)
private theorem b17_2 : T 52 53 17 2 0 := JO 41 (JS 42 src_2_22 (JS 45 src_2_29 (JS 49 src_2_30 (JS 60 src_2_33 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_52_17_2)))))
private theorem b17_3 : T 52 53 17 3 0 := JO 37 (JS 39 src_3_22 (JS 41 src_3_28 (JS 45 src_3_29 (JS 49 src_3_35 (JM 60 src_3_37 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_52_17_3))))))
private theorem b17_4 : T 52 53 17 4 0 := JO 31 (JS 32 src_4_38 (JS 33 src_4_43 (JS 34 src_4_46 (JS 35 src_4_53 (JS 37 src_4_56 (JS 41 src_4_63 (JS 45 src_4_71 (JM 62 src_4_76 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_52_17_4)))))))))
private theorem b17_5 : T 52 53 17 5 0 := JO 19 (JS 23 src_5_22 (JS 27 src_5_32 (JS 29 src_5_38 (JS 31 src_5_45 (JS 33 src_5_58 (JS 34 src_5_73 (JS 35 src_5_78 (JS 36 src_5_88 (JS 37 src_5_95 (JM 39 src_5_101 (JM 45 src_5_107 (JM 58 src_5_120 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_52_17_5)))))))))))))
private theorem b18_1 : T 54 55 18 1 0 := JAF 56 (L0 lb4 lb4_ok 197000 8000 Leaves.lf_54_18_1)
private theorem b18_2 : T 54 55 18 2 0 := JO 41 (JS 42 src_2_22 (JS 45 src_2_29 (JS 49 src_2_30 (JS 58 src_2_33 (L0 lb5 lb5_ok 197000 8000 Leaves.lf_54_18_2)))))
private theorem b18_3 : T 54 55 18 3 0 := JO 37 (JS 39 src_3_22 (JS 41 src_3_28 (JS 45 src_3_29 (JS 49 src_3_35 (JS 60 src_3_37 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_54_18_3))))))
private theorem b18_4 : T 54 55 18 4 0 := JO 31 (JS 32 src_4_38 (JS 33 src_4_43 (JS 34 src_4_46 (JS 35 src_4_53 (JS 37 src_4_56 (JS 41 src_4_63 (JS 45 src_4_71 (JM 49 src_4_76 (JM 60 src_4_78 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_54_18_4))))))))))
private theorem b18_5 : T 54 55 18 5 0 := JO 19 (JS 23 src_5_22 (JS 27 src_5_32 (JS 29 src_5_38 (JS 31 src_5_45 (JS 33 src_5_58 (JS 34 src_5_73 (JS 35 src_5_78 (JS 36 src_5_88 (JS 37 src_5_95 (JS 39 src_5_101 (JM 41 src_5_107 (JM 52 src_5_113 (L0 lb2 lb2_ok 157000 48000 Leaves.lf_54_18_5)))))))))))))
private theorem b19_1 : T 56 57 18 1 0 := JAF 54 (L0 lb3 lb3_ok 197000 8000 Leaves.lf_56_18_1)
private theorem b19_2 : T 56 57 18 2 0 := JO 41 (JS 42 src_2_22 (JS 45 src_2_29 (JS 49 src_2_30 (JS 56 src_2_33 (L0 lb1 lb1_ok 197000 8000 Leaves.lf_56_18_2)))))
private theorem b19_3 : T 56 57 18 3 0 := JO 37 (JS 39 src_3_22 (JS 41 src_3_28 (JS 45 src_3_29 (JS 49 src_3_35 (JS 56 src_3_37 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_56_18_3))))))
private theorem b19_4 : T 56 57 18 4 0 := JO 31 (JS 32 src_4_38 (JS 33 src_4_43 (JS 34 src_4_46 (JS 35 src_4_53 (JS 37 src_4_56 (JS 41 src_4_63 (JS 45 src_4_71 (JS 49 src_4_76 (JM 56 src_4_78 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_56_18_4))))))))))
private theorem b20_1 : T 58 950 18 1 0 := JAF 52 (L0 lb3 lb3_ok 197000 8000 Leaves.lf_58_18_1)
private theorem b20_2 : T 58 950 18 2 0 := JO 45 (join (PL ⟨58,950,18,2,46,some 49,257169,[src_2_24,src_2_30],.surface⟩) (join (PL ⟨58,950,18,2,50,some 50,257169,[src_2_24,src_2_34],.surface⟩) (join (PL ⟨58,950,18,2,51,some 54,257169,[src_2_36,src_2_33],.surface⟩) (L0 lb1 lb1_ok 197000 8000 Leaves.lf_58_18_2))))
private theorem b20_3 : T 58 950 18 3 0 := JO 39 (join (PL ⟨58,950,18,3,40,some 41,385754,[src_3_23,src_3_28],.surface⟩) (join (PL ⟨58,950,18,3,42,some 42,385754,[src_3_23,src_3_29],.surface⟩) (join (PL ⟨58,950,18,3,43,some 45,385754,[src_3_30,src_3_29],.surface⟩) (join (PL ⟨58,950,18,3,46,some 49,385754,[src_3_30,src_3_35],.surface⟩) (join (PL ⟨58,950,18,3,50,some 54,385754,[src_3_30,src_3_37],.surface⟩) (L0 lb2 lb2_ok 190000 15000 Leaves.lf_58_18_3))))))
private theorem b20_4 : T 58 950 18 4 0 := JO 33 (join (PL ⟨58,950,18,4,34,some 34,514339,[src_4_24,src_4_46],.surface⟩) (join (PL ⟨58,950,18,4,35,some 35,514339,[src_4_48,src_4_53],.surface⟩) (join (PL ⟨58,950,18,4,36,some 36,514339,[src_4_48,src_4_56],.surface⟩) (join (PL ⟨58,950,18,4,37,some 37,514339,[src_4_57,src_4_61],.surface⟩) (join (PL ⟨58,950,18,4,38,some 39,514339,[src_4_57,src_4_63],.surface⟩) (join (PL ⟨58,950,18,4,40,some 42,514339,[src_4_65,src_4_69],.surface⟩) (join (PL ⟨58,950,18,4,43,some 45,514339,[src_4_72,src_4_71],.surface⟩) (join (PL ⟨58,950,18,4,46,some 49,514339,[src_4_72,src_4_76],.surface⟩) (join (PL ⟨58,950,18,4,50,some 50,514339,[src_4_72,src_4_78],.surface⟩) (join (PL ⟨58,950,18,4,51,some 52,514339,[src_4_81,src_4_78],.surface⟩) (L0 lb2 lb2_ok 190000 15000 Leaves.lf_58_18_4)))))))))))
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
  · change a ≤ 6 at hmax; interval_cases a
    · exact b3_1
    · exact b3_2
    · exact b3_3
    · exact b3_4
    · exact b3_5
    · exact b3_6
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
  · change a ≤ 5 at hmax; interval_cases a
    · exact b9_1
    · exact b9_2
    · exact b9_3
    · exact b9_4
    · exact b9_5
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

private theorem small_0 : pricesS2 target book_0 mWidY_0 30 = true := by decide +kernel

theorem count_0 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_0.fee book_0.ordinateCredit book_0.seedCredit mDeg_0 book_0.seedMass mWidY_0)
    (loH : 2407 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2486)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274794872567713034 :=
  count_catalogue Book_0.catalogue small_0 (by decide) F Crt P loH hiH noPole res

def book_1 : Book := ⟨157785507391625397, 10329, 36000000000000, 1474040371575⟩
abbrev mWidY_1 : ℕ := 7521
abbrev mDeg_1 : ℕ := 950

namespace Book_1
private abbrev T := Tail env 2407 2486 target book_1 mWidY_1 mDeg_1
private theorem PL (b : Row env 2407 2486)
    (ok : b.check target book_1 mWidY_1 mDeg_1 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2486 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2407 2486 target book_1 mWidY_1 mDeg_1 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2486 2407 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2486 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2407) ≤ bk.shape.m * 179623 := by decide) (h7 : bk.shape.J < 131071 - 2486 := by decide)
    (h8 : bk.shape.m * 179623 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179623 := by decide) :
    Done env 2407 2486 target book_1 mWidY_1 mDeg_1 r :=
  power_rect_bank (env := env) (first := 2407) (last := 2486) (target := target) (m := book_1) (mWidY := mWidY_1) (g := mDeg_1) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_1 mWidY_1 mDeg_1 e0 c a s1 = true := by decide +kernel) :
    Done env 2407 2486 target book_1 mWidY_1 mDeg_1 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_1) (mWidY := mWidY_1) (g := mDeg_1) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem JM {e0 e1 c a s0 : ℕ} (s1 : ℕ) (sr : Source env 2407 2486) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128585 - 1,[sr],.marked⟩ : Row env 2407 2486).check target book_1 mWidY_1 mDeg_1 := by decide +kernel)
    (wt : a * 128585 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2486 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128585 - 1,[sr],.marked⟩ ok wt trivial) tl
private theorem JS {e0 e1 c a s0 : ℕ} (s1 : ℕ) (sr : Source env 2407 2486) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128585 - 1,[sr],.surface⟩ : Row env 2407 2486).check target book_1 mWidY_1 mDeg_1 := by decide +kernel)
    (wt : a * 128585 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2486 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128585 - 1,[sr],.surface⟩ ok wt trivial) tl
private theorem JA {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128585 - 1,[],.ambient⟩ : Row env 2407 2486).check target book_1 mWidY_1 mDeg_1 := by decide +kernel)
    (wt : a * 128585 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2486 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128585 - 1,[],.ambient⟩ ok wt trivial) tl
private theorem JAF {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128585 - 1,[],.affine⟩ : Row env 2407 2486).check target book_1 mWidY_1 mDeg_1 := by decide +kernel)
    (wt : a * 128585 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2486 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128585 - 1,[],.affine⟩ ok wt trivial) tl
private theorem JO {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_1 mWidY_1 mDeg_1 e0 c a s1 = true := by decide +kernel) : T e0 e1 c a s0 :=
  join (O2 e0 e1 c a s0 s1 h1 h2 h3 h4 h5) tl
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128585 - 1) loS shS)) 2486 2407 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128585 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2486 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2407) ≤ bk.shape.m * 179623 := by decide) (h7 : bk.shape.J < 131071 - 2486 := by decide)
    (h8 : bk.shape.m * 179623 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179623 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128585 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b0_1 : T 31 31 14 1 0 := JAF 148 (L0 lb0 lb0_ok 190000 15000 Leaves.lf_31_14_1)
private theorem b0_2 : T 31 31 14 2 0 := JO 41 (JS 45 src_2_22 (JM 62 src_2_30 (JM 192 src_2_44 (L0 lb1 lb1_ok 190000 15000 Leaves.lf_31_14_2))))
private theorem b0_3 : T 31 31 14 3 0 := JO 35 (JM 36 src_3_17 (JM 50 src_3_21 (JM 240 src_3_43 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_31_14_3))))
private theorem b0_4 : T 31 31 14 4 0 := JO 27 (JM 30 src_4_24 (JM 62 src_4_34 (JM 326 src_4_88 (L0 lb3 lb3_ok 177000 28000 Leaves.lf_31_14_4))))
private theorem b0_5 : T 31 31 14 5 0 := JO 15 (JM 19 src_5_17 (JM 23 src_5_22 (JM 36 src_5_32 (JM 108 src_5_93 (JM 278 src_5_148 (JM 466 src_5_170 (L0 lb2 lb2_ok 157000 48000 Leaves.lf_31_14_5)))))))
private theorem b0_6 : T 31 31 14 6 0 := JO 11 (JM 19 src_6_17 (JM 34 src_6_39 (JM 74 src_6_116 (JM 139 src_6_194 (JM 278 src_6_214 (JM 349 src_6_230 (JM 740 src_6_242 (L0 lb0 lb0_ok 157000 48000 Leaves.lf_31_14_6))))))))
private theorem b0_7 : T 31 31 14 7 0 := JA 0 (JM 11 src_7_11 (JM 15 src_7_24 (JM 27 src_7_36 (JM 45 src_7_72 (JM 74 src_7_203 (JM 108 src_7_229 (JM 139 src_7_246 (JM 278 src_7_252 (JM 349 src_7_266 (JM 1099 src_7_279 (JM 1436 src_7_294 (L0 lb3 lb3_ok 136667 68333 Leaves.lf_31_14_7))))))))))))
private theorem b1_1 : T 32 32 14 1 0 := JAF 132 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_32_14_1)
private theorem b1_2 : T 32 32 14 2 0 := JO 41 (JS 45 src_2_22 (JM 62 src_2_30 (JM 164 src_2_44 (L0 lb3 lb3_ok 190000 15000 Leaves.lf_32_14_2))))
private theorem b1_3 : T 32 32 14 3 0 := JO 35 (JM 36 src_3_17 (JM 49 src_3_21 (JM 202 src_3_37 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_32_14_3))))
private theorem b1_4 : T 32 32 14 4 0 := JO 27 (JM 29 src_4_24 (JM 31 src_4_29 (JM 62 src_4_38 (JM 254 src_4_88 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_32_14_4)))))
private theorem b1_5 : T 32 32 14 5 0 := JO 15 (JM 19 src_5_17 (JM 23 src_5_22 (JM 45 src_5_29 (JM 139 src_5_117 (JM 348 src_5_158 (L0 lb3 lb3_ok 177000 28000 Leaves.lf_32_14_5))))))
private theorem b1_6 : T 32 32 14 6 0 := JO 11 (JM 15 src_6_17 (JM 23 src_6_30 (JM 37 src_6_49 (JM 74 src_6_144 (JM 139 src_6_194 (JM 278 src_6_214 (JM 349 src_6_230 (JM 480 src_6_241 (L0 lb2 lb2_ok 157000 48000 Leaves.lf_32_14_6)))))))))
private theorem b1_7 : T 32 32 14 7 0 := JA 0 (JM 11 src_7_11 (JM 15 src_7_24 (JM 27 src_7_36 (JM 45 src_7_72 (JM 74 src_7_203 (JM 108 src_7_229 (JM 139 src_7_246 (JM 278 src_7_252 (JM 349 src_7_266 (JM 772 src_7_279 (L0 lb3 lb3_ok 157000 48000 Leaves.lf_32_14_7)))))))))))
private theorem b2_1 : T 33 33 14 1 0 := JAF 118 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_33_14_1)
private theorem b2_2 : T 33 33 14 2 0 := JO 41 (JS 45 src_2_22 (JM 62 src_2_30 (JM 142 src_2_44 (L0 lb3 lb3_ok 190000 15000 Leaves.lf_33_14_2))))
private theorem b2_3 : T 33 33 14 3 0 := JO 36 (JM 37 src_3_21 (JM 49 src_3_22 (JM 176 src_3_37 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_33_14_3))))
private theorem b2_4 : T 33 33 14 4 0 := JO 27 (JM 29 src_4_24 (JM 30 src_4_29 (JM 49 src_4_34 (JM 208 src_4_78 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_33_14_4)))))
private theorem b2_5 : T 33 33 14 5 0 := JO 15 (JM 19 src_5_17 (JM 30 src_5_22 (JM 74 src_5_53 (JM 268 src_5_138 (L0 lb0 lb0_ok 177000 28000 Leaves.lf_33_14_5)))))
private theorem b2_6 : T 33 33 14 6 0 := JO 11 (JM 15 src_6_17 (JM 23 src_6_30 (JM 37 src_6_49 (JM 74 src_6_144 (JM 139 src_6_194 (JM 278 src_6_214 (JM 349 src_6_230 (JM 356 src_6_240 (L0 lb2 lb2_ok 157000 48000 Leaves.lf_33_14_6)))))))))
private theorem b2_7 : T 33 33 14 7 0 := JA 0 (JS 11 src_7_11 (JM 15 src_7_24 (JM 27 src_7_36 (JM 45 src_7_72 (JM 74 src_7_203 (JM 108 src_7_229 (JM 139 src_7_246 (JM 278 src_7_252 (JM 349 src_7_266 (JM 494 src_7_279 (L0 lb2 lb2_ok 157000 48000 Leaves.lf_33_14_7)))))))))))
private theorem b3_1 : T 34 34 14 1 0 := JAF 108 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_34_14_1)
private theorem b3_2 : T 34 34 14 2 0 := JO 41 (JS 45 src_2_22 (JM 62 src_2_30 (JM 128 src_2_44 (L0 lb0 lb0_ok 190000 15000 Leaves.lf_34_14_2))))
private theorem b3_3 : T 34 34 14 3 0 := JO 36 (JM 37 src_3_21 (JM 45 src_3_22 (JM 152 src_3_35 (L0 lb1 lb1_ok 190000 15000 Leaves.lf_34_14_3))))
private theorem b3_4 : T 34 34 14 4 0 := JO 29 (JM 30 src_4_29 (JM 45 src_4_34 (JM 178 src_4_76 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_34_14_4))))
private theorem b3_5 : T 34 34 14 5 0 := JO 19 (JM 23 src_5_22 (JM 31 src_5_32 (JM 74 src_5_58 (JM 218 src_5_138 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_34_14_5)))))
private theorem b3_6 : T 34 34 14 6 0 := JO 11 (JM 15 src_6_17 (JM 23 src_6_30 (JM 37 src_6_49 (JM 74 src_6_144 (JM 139 src_6_194 (JM 278 src_6_214 (L0 lb3 lb3_ok 177000 28000 Leaves.lf_34_14_6)))))))
private theorem b4_1 : T 35 35 14 1 0 := JAF 100 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_35_14_1)
private theorem b4_2 : T 35 35 14 2 0 := JO 41 (JS 45 src_2_22 (JS 49 src_2_30 (JM 62 src_2_33 (JM 116 src_2_44 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_35_14_2)))))
private theorem b4_3 : T 35 35 14 3 0 := JO 36 (JM 37 src_3_21 (JM 45 src_3_22 (JM 136 src_3_35 (L0 lb3 lb3_ok 190000 15000 Leaves.lf_35_14_3))))
private theorem b4_4 : T 35 35 14 4 0 := JO 29 (JM 30 src_4_29 (JM 45 src_4_34 (JM 158 src_4_76 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_35_14_4))))
private theorem b4_5 : T 35 35 14 5 0 := JO 19 (JM 23 src_5_22 (JM 29 src_5_32 (JM 62 src_5_45 (JM 182 src_5_136 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_35_14_5)))))
private theorem b4_6 : T 35 35 14 6 0 := JO 11 (JM 15 src_6_17 (JM 23 src_6_30 (JM 37 src_6_49 (JM 74 src_6_144 (JM 139 src_6_194 (JM 224 src_6_217 (L0 lb0 lb0_ok 177000 28000 Leaves.lf_35_14_6)))))))
private theorem b5_1 : T 36 36 15 1 0 := JAF 100 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_36_15_1)
private theorem b5_2 : T 36 36 15 2 0 := JO 41 (JS 45 src_2_22 (JS 49 src_2_30 (JM 62 src_2_33 (JM 114 src_2_44 (L0 lb0 lb0_ok 190000 15000 Leaves.lf_36_15_2)))))
private theorem b5_3 : T 36 36 15 3 0 := JO 36 (JM 37 src_3_21 (JM 45 src_3_22 (JM 134 src_3_35 (L0 lb3 lb3_ok 190000 15000 Leaves.lf_36_15_3))))
private theorem b5_4 : T 36 36 15 4 0 := JO 29 (JM 31 src_4_29 (JM 45 src_4_38 (JM 156 src_4_76 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_36_15_4))))
private theorem b5_5 : T 36 36 15 5 0 := JO 19 (JM 23 src_5_22 (JM 29 src_5_32 (JM 62 src_5_45 (JM 180 src_5_136 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_36_15_5)))))
private theorem b5_6 : T 36 36 15 6 0 := JO 11 (JS 15 src_6_17 (JM 19 src_6_30 (JM 27 src_6_39 (JM 41 src_6_59 (JM 74 src_6_163 (JM 139 src_6_194 (JM 220 src_6_217 (L0 lb0 lb0_ok 177000 28000 Leaves.lf_36_15_6))))))))
private theorem b6_1 : T 37 37 15 1 0 := JAF 94 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_37_15_1)
private theorem b6_2 : T 37 37 15 2 0 := JO 41 (JS 45 src_2_22 (JS 49 src_2_30 (JM 62 src_2_33 (JM 106 src_2_44 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_37_15_2)))))
private theorem b6_3 : T 37 37 15 3 0 := JO 37 (JM 39 src_3_22 (JM 45 src_3_28 (JM 120 src_3_35 (L0 lb3 lb3_ok 190000 15000 Leaves.lf_37_15_3))))
private theorem b6_4 : T 37 37 15 4 0 := JO 29 (JM 30 src_4_29 (JM 31 src_4_34 (JM 45 src_4_38 (JM 140 src_4_76 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_37_15_4)))))
private theorem b6_5 : T 37 37 15 5 0 := JO 19 (JM 23 src_5_22 (JM 29 src_5_32 (JM 62 src_5_45 (JM 156 src_5_136 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_37_15_5)))))
private theorem b6_6 : T 37 37 15 6 0 := JO 11 (JS 15 src_6_17 (JM 19 src_6_30 (JM 27 src_6_39 (JM 41 src_6_59 (JM 74 src_6_163 (JM 139 src_6_194 (JM 182 src_6_217 (L0 lb0 lb0_ok 177000 28000 Leaves.lf_37_15_6))))))))
private theorem b7_1 : T 38 38 15 1 0 := JAF 88 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_38_15_1)
private theorem b7_2 : T 38 38 15 2 0 := JO 41 (JS 45 src_2_22 (JS 49 src_2_30 (JM 62 src_2_33 (JM 98 src_2_44 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_38_15_2)))))
private theorem b7_3 : T 38 38 15 3 0 := JO 37 (JM 39 src_3_22 (JM 45 src_3_28 (JM 110 src_3_35 (L0 lb0 lb0_ok 190000 15000 Leaves.lf_38_15_3))))
private theorem b7_4 : T 38 38 15 4 0 := JO 30 (JM 32 src_4_34 (JM 45 src_4_43 (JM 126 src_4_76 (L0 lb1 lb1_ok 190000 15000 Leaves.lf_38_15_4))))
private theorem b7_5 : T 38 38 15 5 0 := JO 19 (JM 23 src_5_22 (JM 27 src_5_32 (JM 49 src_5_38 (JM 138 src_5_126 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_38_15_5)))))
private theorem b7_6 : T 38 38 15 6 0 := JO 11 (JS 15 src_6_17 (JM 19 src_6_30 (JM 27 src_6_39 (JM 41 src_6_59 (JM 74 src_6_163 (JM 108 src_6_194 (JM 156 src_6_207 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_38_15_6))))))))
private theorem b8_1 : T 39 39 15 1 0 := JAF 84 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_39_15_1)
private theorem b8_2 : T 39 39 15 2 0 := JO 41 (JS 45 src_2_22 (JS 49 src_2_30 (JM 62 src_2_33 (JM 92 src_2_44 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_39_15_2)))))
private theorem b8_3 : T 39 39 15 3 0 := JO 37 (JS 39 src_3_22 (JM 45 src_3_28 (JM 102 src_3_35 (L0 lb0 lb0_ok 190000 15000 Leaves.lf_39_15_3))))
private theorem b8_4 : T 39 39 15 4 0 := JO 30 (JM 31 src_4_34 (JM 32 src_4_38 (JM 41 src_4_43 (JM 114 src_4_71 (L0 lb3 lb3_ok 190000 15000 Leaves.lf_39_15_4)))))
private theorem b8_5 : T 39 39 15 5 0 := JO 19 (JM 23 src_5_22 (JM 27 src_5_32 (JM 45 src_5_38 (JM 124 src_5_120 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_39_15_5)))))
private theorem b8_6 : T 39 39 15 6 0 := JO 11 (JS 15 src_6_17 (JM 19 src_6_30 (JM 27 src_6_39 (JM 41 src_6_59 (JM 74 src_6_163 (JM 136 src_6_194 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_39_15_6)))))))
private theorem b9_1 : T 40 40 15 1 0 := JAF 80 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_40_15_1)
private theorem b9_2 : T 40 40 15 2 0 := JO 41 (JS 45 src_2_22 (JS 49 src_2_30 (JM 62 src_2_33 (JM 86 src_2_44 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_40_15_2)))))
private theorem b9_3 : T 40 40 15 3 0 := JO 37 (JS 39 src_3_22 (JM 45 src_3_28 (JM 94 src_3_35 (L0 lb0 lb0_ok 190000 15000 Leaves.lf_40_15_3))))
private theorem b9_4 : T 40 40 15 4 0 := JO 31 (JM 32 src_4_38 (JM 41 src_4_43 (JM 104 src_4_71 (L0 lb3 lb3_ok 190000 15000 Leaves.lf_40_15_4))))
private theorem b9_5 : T 40 40 15 5 0 := JO 19 (JS 23 src_5_22 (JM 27 src_5_32 (JM 45 src_5_38 (JM 114 src_5_120 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_40_15_5)))))
private theorem b10_1 : T 41 41 15 1 0 := JAF 78 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_41_15_1)
private theorem b10_2 : T 41 41 15 2 0 := JO 41 (JS 45 src_2_22 (JS 49 src_2_30 (JS 62 src_2_33 (JM 82 src_2_44 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_41_15_2)))))
private theorem b10_3 : T 41 41 15 3 0 := JO 37 (JS 39 src_3_22 (JS 41 src_3_28 (JM 45 src_3_29 (JM 88 src_3_35 (L0 lb0 lb0_ok 190000 15000 Leaves.lf_41_15_3)))))
private theorem b10_4 : T 41 41 15 4 0 := JO 31 (JM 32 src_4_38 (JM 33 src_4_43 (JM 41 src_4_46 (JM 96 src_4_71 (L0 lb3 lb3_ok 190000 15000 Leaves.lf_41_15_4)))))
private theorem b10_5 : T 41 41 15 5 0 := JO 19 (JS 23 src_5_22 (JM 27 src_5_32 (JM 45 src_5_38 (JM 104 src_5_120 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_41_15_5)))))
private theorem b11_1 : T 42 42 15 1 0 := JAF 74 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_42_15_1)
private theorem b11_2 : T 42 42 15 2 0 := JO 41 (JS 45 src_2_22 (JS 49 src_2_30 (JS 62 src_2_33 (JM 78 src_2_44 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_42_15_2)))))
private theorem b11_3 : T 42 42 15 3 0 := JO 37 (JS 39 src_3_22 (JS 41 src_3_28 (JM 45 src_3_29 (JM 84 src_3_35 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_42_15_3)))))
private theorem b11_4 : T 42 42 15 4 0 := JO 31 (JS 32 src_4_38 (JS 33 src_4_43 (JM 34 src_4_46 (JM 41 src_4_53 (JM 90 src_4_71 (L0 lb0 lb0_ok 190000 15000 Leaves.lf_42_15_4))))))
private theorem b11_5 : T 42 42 15 5 0 := JO 19 (JS 23 src_5_22 (JM 27 src_5_32 (JM 41 src_5_38 (JM 98 src_5_111 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_42_15_5)))))
private theorem b12_1 : T 43 43 16 1 0 := JAF 74 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_43_16_1)
private theorem b12_2 : T 43 43 16 2 0 := JO 41 (JS 45 src_2_22 (JS 49 src_2_30 (JS 62 src_2_33 (JM 78 src_2_44 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_43_16_2)))))
private theorem b12_3 : T 43 43 16 3 0 := JO 37 (JS 39 src_3_22 (JS 41 src_3_28 (JM 49 src_3_29 (JM 84 src_3_37 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_43_16_3)))))
private theorem b12_4 : T 43 43 16 4 0 := JO 31 (JS 32 src_4_38 (JS 33 src_4_43 (JS 34 src_4_46 (JM 41 src_4_53 (JM 90 src_4_71 (L0 lb0 lb0_ok 190000 15000 Leaves.lf_43_16_4))))))
private theorem b12_5 : T 43 43 16 5 0 := JO 19 (JS 23 src_5_22 (JM 27 src_5_32 (JM 41 src_5_38 (JM 96 src_5_113 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_43_16_5)))))
private theorem b13_1 : T 44 45 16 1 0 := JAF 72 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_44_16_1)
private theorem b13_2 : T 44 45 16 2 0 := JO 41 (JS 45 src_2_22 (JS 49 src_2_30 (JS 62 src_2_33 (JM 74 src_2_44 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_44_16_2)))))
private theorem b13_3 : T 44 45 16 3 0 := JO 37 (JS 39 src_3_22 (JS 41 src_3_28 (JS 45 src_3_29 (JM 49 src_3_35 (JM 80 src_3_37 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_44_16_3))))))
private theorem b13_4 : T 44 45 16 4 0 := JO 31 (JS 32 src_4_38 (JS 33 src_4_43 (JS 34 src_4_46 (JS 36 src_4_53 (JM 45 src_4_61 (JM 84 src_4_76 (L0 lb0 lb0_ok 190000 15000 Leaves.lf_44_16_4)))))))
private theorem b13_5 : T 44 45 16 5 0 := JO 19 (JS 23 src_5_22 (JS 27 src_5_32 (JM 30 src_5_38 (JM 45 src_5_53 (JM 90 src_5_120 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_44_16_5))))))
private theorem b14_1 : T 46 47 16 1 0 := JAF 66 (L0 lb1 lb1_ok 197000 8000 Leaves.lf_46_16_1)
private theorem b14_2 : T 46 47 16 2 0 := JO 41 (JS 42 src_2_22 (JS 45 src_2_29 (JS 49 src_2_30 (JS 62 src_2_33 (JM 70 src_2_44 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_46_16_2))))))
private theorem b14_3 : T 46 47 16 3 0 := JO 37 (JS 39 src_3_22 (JS 41 src_3_28 (JS 45 src_3_29 (JS 49 src_3_35 (JM 72 src_3_37 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_46_16_3))))))
private theorem b14_4 : T 46 47 16 4 0 := JO 31 (JS 32 src_4_38 (JS 33 src_4_43 (JS 34 src_4_46 (JS 35 src_4_53 (JS 37 src_4_56 (JM 45 src_4_63 (JM 76 src_4_76 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_46_16_4))))))))
private theorem b14_5 : T 46 47 16 5 0 := JO 19 (JS 23 src_5_22 (JS 27 src_5_32 (JS 29 src_5_38 (JM 33 src_5_45 (JM 45 src_5_73 (JM 78 src_5_120 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_46_16_5)))))))
private theorem b15_1 : T 48 49 16 1 0 := JAF 62 (L0 lb1 lb1_ok 197000 8000 Leaves.lf_48_16_1)
private theorem b15_2 : T 48 49 16 2 0 := JO 41 (JS 42 src_2_22 (JS 45 src_2_29 (JS 49 src_2_30 (JS 62 src_2_33 (JS 66 src_2_44 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_48_16_2))))))
private theorem b15_3 : T 48 49 16 3 0 := JO 37 (JS 39 src_3_22 (JS 41 src_3_28 (JS 45 src_3_29 (JS 49 src_3_35 (JM 68 src_3_37 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_48_16_3))))))
private theorem b15_4 : T 48 49 16 4 0 := JO 31 (JS 32 src_4_38 (JS 33 src_4_43 (JS 34 src_4_46 (JS 36 src_4_53 (JS 39 src_4_61 (JM 45 src_4_69 (JM 70 src_4_76 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_48_16_4))))))))
private theorem b15_5 : T 48 49 16 5 0 := JO 19 (JS 23 src_5_22 (JS 27 src_5_32 (JS 30 src_5_38 (JS 32 src_5_53 (JM 35 src_5_65 (JM 45 src_5_85 (JM 70 src_5_120 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_48_16_5))))))))
private theorem b16_1 : T 50 51 17 1 0 := JAF 60 (L0 lb1 lb1_ok 197000 8000 Leaves.lf_50_17_1)
private theorem b16_2 : T 50 51 17 2 0 := JO 41 (JS 42 src_2_22 (JS 45 src_2_29 (JS 49 src_2_30 (JS 62 src_2_33 (JS 64 src_2_44 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_50_17_2))))))
private theorem b16_3 : T 50 51 17 3 0 := JO 37 (JS 39 src_3_22 (JS 41 src_3_28 (JS 45 src_3_29 (JS 49 src_3_35 (JM 64 src_3_37 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_50_17_3))))))
private theorem b16_4 : T 50 51 17 4 0 := JO 31 (JS 32 src_4_38 (JS 33 src_4_43 (JS 34 src_4_46 (JS 35 src_4_53 (JS 37 src_4_56 (JS 41 src_4_63 (JM 45 src_4_71 (JM 66 src_4_76 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_50_17_4)))))))))
private theorem b16_5 : T 50 51 17 5 0 := JO 19 (JS 23 src_5_22 (JS 27 src_5_32 (JS 29 src_5_38 (JS 31 src_5_45 (JS 33 src_5_58 (JS 34 src_5_73 (JS 35 src_5_78 (JM 37 src_5_88 (JM 45 src_5_101 (JM 66 src_5_120 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_50_17_5)))))))))))
private theorem b17_1 : T 52 53 17 1 0 := JAF 58 (L0 lb3 lb3_ok 197000 8000 Leaves.lf_52_17_1)
private theorem b17_2 : T 52 53 17 2 0 := JO 41 (JS 42 src_2_22 (JS 45 src_2_29 (JS 49 src_2_30 (JS 60 src_2_33 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_52_17_2)))))
private theorem b17_3 : T 52 53 17 3 0 := JO 37 (JS 39 src_3_22 (JS 41 src_3_28 (JS 45 src_3_29 (JS 49 src_3_35 (JM 60 src_3_37 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_52_17_3))))))
private theorem b17_4 : T 52 53 17 4 0 := JO 31 (JS 32 src_4_38 (JS 33 src_4_43 (JS 34 src_4_46 (JS 35 src_4_53 (JS 37 src_4_56 (JS 41 src_4_63 (JS 45 src_4_71 (JM 62 src_4_76 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_52_17_4)))))))))
private theorem b17_5 : T 52 53 17 5 0 := JO 19 (JS 23 src_5_22 (JS 27 src_5_32 (JS 29 src_5_38 (JS 31 src_5_45 (JS 33 src_5_58 (JS 34 src_5_73 (JS 35 src_5_78 (JS 36 src_5_88 (JS 37 src_5_95 (JM 39 src_5_101 (JM 45 src_5_107 (JM 58 src_5_120 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_52_17_5)))))))))))))
private theorem b18_1 : T 54 55 18 1 0 := JAF 56 (L0 lb4 lb4_ok 197000 8000 Leaves.lf_54_18_1)
private theorem b18_2 : T 54 55 18 2 0 := JO 41 (JS 42 src_2_22 (JS 45 src_2_29 (JS 49 src_2_30 (JS 58 src_2_33 (L0 lb5 lb5_ok 197000 8000 Leaves.lf_54_18_2)))))
private theorem b18_3 : T 54 55 18 3 0 := JO 37 (JS 39 src_3_22 (JS 41 src_3_28 (JS 45 src_3_29 (JS 49 src_3_35 (JS 60 src_3_37 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_54_18_3))))))
private theorem b18_4 : T 54 55 18 4 0 := JO 31 (JS 32 src_4_38 (JS 33 src_4_43 (JS 34 src_4_46 (JS 35 src_4_53 (JS 37 src_4_56 (JS 41 src_4_63 (JS 45 src_4_71 (JM 49 src_4_76 (JM 60 src_4_78 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_54_18_4))))))))))
private theorem b18_5 : T 54 55 18 5 0 := JO 19 (JS 23 src_5_22 (JS 27 src_5_32 (JS 29 src_5_38 (JS 31 src_5_45 (JS 33 src_5_58 (JS 34 src_5_73 (JS 35 src_5_78 (JS 36 src_5_88 (JS 37 src_5_95 (JS 39 src_5_101 (JM 41 src_5_107 (JM 52 src_5_113 (L0 lb2 lb2_ok 157000 48000 Leaves.lf_54_18_5)))))))))))))
private theorem b19_1 : T 56 57 18 1 0 := JAF 54 (L0 lb3 lb3_ok 197000 8000 Leaves.lf_56_18_1)
private theorem b19_2 : T 56 57 18 2 0 := JO 41 (JS 42 src_2_22 (JS 45 src_2_29 (JS 49 src_2_30 (JS 56 src_2_33 (L0 lb1 lb1_ok 197000 8000 Leaves.lf_56_18_2)))))
private theorem b19_3 : T 56 57 18 3 0 := JO 37 (JS 39 src_3_22 (JS 41 src_3_28 (JS 45 src_3_29 (JS 49 src_3_35 (JS 56 src_3_37 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_56_18_3))))))
private theorem b19_4 : T 56 57 18 4 0 := JO 31 (JS 32 src_4_38 (JS 33 src_4_43 (JS 34 src_4_46 (JS 35 src_4_53 (JS 37 src_4_56 (JS 41 src_4_63 (JS 45 src_4_71 (JS 49 src_4_76 (JM 56 src_4_78 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_56_18_4))))))))))
private theorem b20_1 : T 58 950 18 1 0 := JAF 52 (L0 lb3 lb3_ok 197000 8000 Leaves.lf_58_18_1)
private theorem b20_2 : T 58 950 18 2 0 := JO 45 (join (PL ⟨58,950,18,2,46,some 49,257169,[src_2_24,src_2_30],.surface⟩) (join (PL ⟨58,950,18,2,50,some 50,257169,[src_2_24,src_2_34],.surface⟩) (join (PL ⟨58,950,18,2,51,some 54,257169,[src_2_36,src_2_33],.surface⟩) (L0 lb1 lb1_ok 197000 8000 Leaves.lf_58_18_2))))
private theorem b20_3 : T 58 950 18 3 0 := JO 39 (join (PL ⟨58,950,18,3,40,some 41,385754,[src_3_23,src_3_28],.surface⟩) (join (PL ⟨58,950,18,3,42,some 42,385754,[src_3_23,src_3_29],.surface⟩) (join (PL ⟨58,950,18,3,43,some 45,385754,[src_3_30,src_3_29],.surface⟩) (join (PL ⟨58,950,18,3,46,some 49,385754,[src_3_30,src_3_35],.surface⟩) (join (PL ⟨58,950,18,3,50,some 54,385754,[src_3_30,src_3_37],.surface⟩) (L0 lb2 lb2_ok 190000 15000 Leaves.lf_58_18_3))))))
private theorem b20_4 : T 58 950 18 4 0 := JO 33 (join (PL ⟨58,950,18,4,34,some 34,514339,[src_4_24,src_4_46],.surface⟩) (join (PL ⟨58,950,18,4,35,some 35,514339,[src_4_48,src_4_53],.surface⟩) (join (PL ⟨58,950,18,4,36,some 36,514339,[src_4_48,src_4_56],.surface⟩) (join (PL ⟨58,950,18,4,37,some 37,514339,[src_4_57,src_4_61],.surface⟩) (join (PL ⟨58,950,18,4,38,some 39,514339,[src_4_57,src_4_63],.surface⟩) (join (PL ⟨58,950,18,4,40,some 42,514339,[src_4_65,src_4_69],.surface⟩) (join (PL ⟨58,950,18,4,43,some 45,514339,[src_4_72,src_4_71],.surface⟩) (join (PL ⟨58,950,18,4,46,some 49,514339,[src_4_72,src_4_76],.surface⟩) (join (PL ⟨58,950,18,4,50,some 50,514339,[src_4_72,src_4_78],.surface⟩) (join (PL ⟨58,950,18,4,51,some 52,514339,[src_4_81,src_4_78],.surface⟩) (L0 lb2 lb2_ok 190000 15000 Leaves.lf_58_18_4)))))))))))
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
  · change a ≤ 6 at hmax; interval_cases a
    · exact b3_1
    · exact b3_2
    · exact b3_3
    · exact b3_4
    · exact b3_5
    · exact b3_6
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
  · change a ≤ 5 at hmax; interval_cases a
    · exact b9_1
    · exact b9_2
    · exact b9_3
    · exact b9_4
    · exact b9_5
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

private theorem small_1 : pricesS2 target book_1 mWidY_1 30 = true := by decide +kernel

theorem count_1 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_1.fee book_1.ordinateCredit book_1.seedCredit mDeg_1 book_1.seedMass mWidY_1)
    (loH : 2407 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2486)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274794872567713034 :=
  count_catalogue Book_1.catalogue small_1 (by decide) F Crt P loH hiH noPole res

def book_2 : Book := ⟨162330366444902023, 8185, 41175892380000, 1474040371575⟩
abbrev mWidY_2 : ℕ := 6088
abbrev mDeg_2 : ℕ := 950

namespace Book_2
private abbrev T := Tail env 2407 2486 target book_2 mWidY_2 mDeg_2
private theorem PL (b : Row env 2407 2486)
    (ok : b.check target book_2 mWidY_2 mDeg_2 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2486 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2407 2486 target book_2 mWidY_2 mDeg_2 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2486 2407 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2486 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2407) ≤ bk.shape.m * 179623 := by decide) (h7 : bk.shape.J < 131071 - 2486 := by decide)
    (h8 : bk.shape.m * 179623 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179623 := by decide) :
    Done env 2407 2486 target book_2 mWidY_2 mDeg_2 r :=
  power_rect_bank (env := env) (first := 2407) (last := 2486) (target := target) (m := book_2) (mWidY := mWidY_2) (g := mDeg_2) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_2 mWidY_2 mDeg_2 e0 c a s1 = true := by decide +kernel) :
    Done env 2407 2486 target book_2 mWidY_2 mDeg_2 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_2) (mWidY := mWidY_2) (g := mDeg_2) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem JM {e0 e1 c a s0 : ℕ} (s1 : ℕ) (sr : Source env 2407 2486) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128585 - 1,[sr],.marked⟩ : Row env 2407 2486).check target book_2 mWidY_2 mDeg_2 := by decide +kernel)
    (wt : a * 128585 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2486 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128585 - 1,[sr],.marked⟩ ok wt trivial) tl
private theorem JS {e0 e1 c a s0 : ℕ} (s1 : ℕ) (sr : Source env 2407 2486) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128585 - 1,[sr],.surface⟩ : Row env 2407 2486).check target book_2 mWidY_2 mDeg_2 := by decide +kernel)
    (wt : a * 128585 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2486 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128585 - 1,[sr],.surface⟩ ok wt trivial) tl
private theorem JA {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128585 - 1,[],.ambient⟩ : Row env 2407 2486).check target book_2 mWidY_2 mDeg_2 := by decide +kernel)
    (wt : a * 128585 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2486 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128585 - 1,[],.ambient⟩ ok wt trivial) tl
private theorem JAF {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (ok : (⟨e0,e1,c,a,s0,some s1,a * 128585 - 1,[],.affine⟩ : Row env 2407 2486).check target book_2 mWidY_2 mDeg_2 := by decide +kernel)
    (wt : a * 128585 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2486 a := by decide) : T e0 e1 c a s0 :=
  join (plain ⟨e0,e1,c,a,s0,some s1,a * 128585 - 1,[],.affine⟩ ok wt trivial) tl
private theorem JO {e0 e1 c a s0 : ℕ} (s1 : ℕ) (tl : T e0 e1 c a (s1 + 1))
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_2 mWidY_2 mDeg_2 e0 c a s1 = true := by decide +kernel) : T e0 e1 c a s0 :=
  join (O2 e0 e1 c a s0 s1 h1 h2 h3 h4 h5) tl
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128585 - 1) loS shS)) 2486 2407 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128585 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2486 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2407) ≤ bk.shape.m * 179623 := by decide) (h7 : bk.shape.J < 131071 - 2486 := by decide)
    (h8 : bk.shape.m * 179623 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179623 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128585 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b0_1 : T 31 31 14 1 0 := JAF 148 (L0 lb0 lb0_ok 190000 15000 Leaves.lf_31_14_1)
private theorem b0_2 : T 31 31 14 2 0 := JO 41 (JS 45 src_2_22 (JM 62 src_2_30 (JM 192 src_2_44 (L0 lb1 lb1_ok 190000 15000 Leaves.lf_31_14_2))))
private theorem b0_3 : T 31 31 14 3 0 := JO 35 (JM 36 src_3_17 (JM 50 src_3_21 (JM 240 src_3_43 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_31_14_3))))
private theorem b0_4 : T 31 31 14 4 0 := JO 27 (JM 30 src_4_24 (JM 62 src_4_34 (JM 326 src_4_88 (L0 lb3 lb3_ok 177000 28000 Leaves.lf_31_14_4))))
private theorem b0_5 : T 31 31 14 5 0 := JO 15 (JM 19 src_5_17 (JM 23 src_5_22 (JM 36 src_5_32 (JM 108 src_5_93 (JM 278 src_5_148 (JM 466 src_5_170 (L0 lb2 lb2_ok 157000 48000 Leaves.lf_31_14_5)))))))
private theorem b0_6 : T 31 31 14 6 0 := JO 11 (JM 19 src_6_17 (JM 34 src_6_39 (JM 74 src_6_116 (JM 139 src_6_194 (JM 278 src_6_214 (JM 349 src_6_230 (JM 740 src_6_242 (L0 lb0 lb0_ok 157000 48000 Leaves.lf_31_14_6))))))))
private theorem b0_7 : T 31 31 14 7 0 := JA 0 (JM 11 src_7_11 (JM 15 src_7_24 (JM 27 src_7_36 (JM 45 src_7_72 (JM 74 src_7_203 (JM 108 src_7_229 (JM 139 src_7_246 (JM 278 src_7_252 (JM 349 src_7_266 (JM 1099 src_7_279 (JM 1436 src_7_294 (L0 lb3 lb3_ok 136667 68333 Leaves.lf_31_14_7))))))))))))
private theorem b1_1 : T 32 32 14 1 0 := JAF 132 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_32_14_1)
private theorem b1_2 : T 32 32 14 2 0 := JO 41 (JS 45 src_2_22 (JM 62 src_2_30 (JM 164 src_2_44 (L0 lb3 lb3_ok 190000 15000 Leaves.lf_32_14_2))))
private theorem b1_3 : T 32 32 14 3 0 := JO 35 (JM 36 src_3_17 (JM 49 src_3_21 (JM 202 src_3_37 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_32_14_3))))
private theorem b1_4 : T 32 32 14 4 0 := JO 27 (JM 29 src_4_24 (JM 31 src_4_29 (JM 62 src_4_38 (JM 254 src_4_88 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_32_14_4)))))
private theorem b1_5 : T 32 32 14 5 0 := JO 15 (JM 19 src_5_17 (JM 23 src_5_22 (JM 45 src_5_29 (JM 139 src_5_117 (JM 348 src_5_158 (L0 lb3 lb3_ok 177000 28000 Leaves.lf_32_14_5))))))
private theorem b1_6 : T 32 32 14 6 0 := JO 11 (JM 15 src_6_17 (JM 23 src_6_30 (JM 37 src_6_49 (JM 74 src_6_144 (JM 139 src_6_194 (JM 278 src_6_214 (JM 349 src_6_230 (JM 480 src_6_241 (L0 lb2 lb2_ok 157000 48000 Leaves.lf_32_14_6)))))))))
private theorem b1_7 : T 32 32 14 7 0 := JA 0 (JM 11 src_7_11 (JM 15 src_7_24 (JM 27 src_7_36 (JM 45 src_7_72 (JM 74 src_7_203 (JM 108 src_7_229 (JM 139 src_7_246 (JM 278 src_7_252 (JM 349 src_7_266 (JM 772 src_7_279 (L0 lb3 lb3_ok 157000 48000 Leaves.lf_32_14_7)))))))))))
private theorem b2_1 : T 33 33 14 1 0 := JAF 118 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_33_14_1)
private theorem b2_2 : T 33 33 14 2 0 := JO 41 (JS 45 src_2_22 (JM 62 src_2_30 (JM 142 src_2_44 (L0 lb3 lb3_ok 190000 15000 Leaves.lf_33_14_2))))
private theorem b2_3 : T 33 33 14 3 0 := JO 36 (JM 37 src_3_21 (JM 49 src_3_22 (JM 176 src_3_37 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_33_14_3))))
private theorem b2_4 : T 33 33 14 4 0 := JO 27 (JM 29 src_4_24 (JM 30 src_4_29 (JM 49 src_4_34 (JM 208 src_4_78 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_33_14_4)))))
private theorem b2_5 : T 33 33 14 5 0 := JO 15 (JM 19 src_5_17 (JM 30 src_5_22 (JM 74 src_5_53 (JM 268 src_5_138 (L0 lb0 lb0_ok 177000 28000 Leaves.lf_33_14_5)))))
private theorem b2_6 : T 33 33 14 6 0 := JO 11 (JM 15 src_6_17 (JM 23 src_6_30 (JM 37 src_6_49 (JM 74 src_6_144 (JM 139 src_6_194 (JM 278 src_6_214 (JM 349 src_6_230 (JM 356 src_6_240 (L0 lb2 lb2_ok 157000 48000 Leaves.lf_33_14_6)))))))))
private theorem b2_7 : T 33 33 14 7 0 := JA 0 (JS 11 src_7_11 (JM 15 src_7_24 (JM 27 src_7_36 (JM 45 src_7_72 (JM 74 src_7_203 (JM 108 src_7_229 (JM 139 src_7_246 (JM 278 src_7_252 (JM 349 src_7_266 (JM 494 src_7_279 (L0 lb2 lb2_ok 157000 48000 Leaves.lf_33_14_7)))))))))))
private theorem b3_1 : T 34 34 14 1 0 := JAF 108 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_34_14_1)
private theorem b3_2 : T 34 34 14 2 0 := JO 41 (JS 45 src_2_22 (JM 62 src_2_30 (JM 128 src_2_44 (L0 lb0 lb0_ok 190000 15000 Leaves.lf_34_14_2))))
private theorem b3_3 : T 34 34 14 3 0 := JO 36 (JM 37 src_3_21 (JM 45 src_3_22 (JM 152 src_3_35 (L0 lb1 lb1_ok 190000 15000 Leaves.lf_34_14_3))))
private theorem b3_4 : T 34 34 14 4 0 := JO 29 (JM 30 src_4_29 (JM 45 src_4_34 (JM 178 src_4_76 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_34_14_4))))
private theorem b3_5 : T 34 34 14 5 0 := JO 19 (JM 23 src_5_22 (JM 31 src_5_32 (JM 74 src_5_58 (JM 218 src_5_138 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_34_14_5)))))
private theorem b3_6 : T 34 34 14 6 0 := JO 11 (JM 15 src_6_17 (JM 23 src_6_30 (JM 37 src_6_49 (JM 74 src_6_144 (JM 139 src_6_194 (JM 278 src_6_214 (L0 lb3 lb3_ok 177000 28000 Leaves.lf_34_14_6)))))))
private theorem b4_1 : T 35 35 14 1 0 := JAF 100 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_35_14_1)
private theorem b4_2 : T 35 35 14 2 0 := JO 41 (JS 45 src_2_22 (JS 49 src_2_30 (JM 62 src_2_33 (JM 116 src_2_44 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_35_14_2)))))
private theorem b4_3 : T 35 35 14 3 0 := JO 36 (JM 37 src_3_21 (JM 45 src_3_22 (JM 136 src_3_35 (L0 lb3 lb3_ok 190000 15000 Leaves.lf_35_14_3))))
private theorem b4_4 : T 35 35 14 4 0 := JO 29 (JM 30 src_4_29 (JM 45 src_4_34 (JM 158 src_4_76 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_35_14_4))))
private theorem b4_5 : T 35 35 14 5 0 := JO 19 (JM 23 src_5_22 (JM 29 src_5_32 (JM 62 src_5_45 (JM 182 src_5_136 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_35_14_5)))))
private theorem b4_6 : T 35 35 14 6 0 := JO 11 (JM 15 src_6_17 (JM 23 src_6_30 (JM 37 src_6_49 (JM 74 src_6_144 (JM 139 src_6_194 (JM 224 src_6_217 (L0 lb0 lb0_ok 177000 28000 Leaves.lf_35_14_6)))))))
private theorem b5_1 : T 36 36 15 1 0 := JAF 100 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_36_15_1)
private theorem b5_2 : T 36 36 15 2 0 := JO 41 (JS 45 src_2_22 (JS 49 src_2_30 (JM 62 src_2_33 (JM 114 src_2_44 (L0 lb0 lb0_ok 190000 15000 Leaves.lf_36_15_2)))))
private theorem b5_3 : T 36 36 15 3 0 := JO 36 (JM 37 src_3_21 (JM 45 src_3_22 (JM 134 src_3_35 (L0 lb3 lb3_ok 190000 15000 Leaves.lf_36_15_3))))
private theorem b5_4 : T 36 36 15 4 0 := JO 29 (JM 31 src_4_29 (JM 45 src_4_38 (JM 156 src_4_76 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_36_15_4))))
private theorem b5_5 : T 36 36 15 5 0 := JO 19 (JM 23 src_5_22 (JM 29 src_5_32 (JM 62 src_5_45 (JM 180 src_5_136 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_36_15_5)))))
private theorem b5_6 : T 36 36 15 6 0 := JO 11 (JS 15 src_6_17 (JM 19 src_6_30 (JM 27 src_6_39 (JM 41 src_6_59 (JM 74 src_6_163 (JM 139 src_6_194 (JM 220 src_6_217 (L0 lb0 lb0_ok 177000 28000 Leaves.lf_36_15_6))))))))
private theorem b6_1 : T 37 37 15 1 0 := JAF 94 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_37_15_1)
private theorem b6_2 : T 37 37 15 2 0 := JO 41 (JS 45 src_2_22 (JS 49 src_2_30 (JM 62 src_2_33 (JM 106 src_2_44 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_37_15_2)))))
private theorem b6_3 : T 37 37 15 3 0 := JO 37 (JM 39 src_3_22 (JM 45 src_3_28 (JM 120 src_3_35 (L0 lb3 lb3_ok 190000 15000 Leaves.lf_37_15_3))))
private theorem b6_4 : T 37 37 15 4 0 := JO 29 (JM 30 src_4_29 (JM 31 src_4_34 (JM 45 src_4_38 (JM 140 src_4_76 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_37_15_4)))))
private theorem b6_5 : T 37 37 15 5 0 := JO 19 (JM 23 src_5_22 (JM 29 src_5_32 (JM 62 src_5_45 (JM 156 src_5_136 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_37_15_5)))))
private theorem b6_6 : T 37 37 15 6 0 := JO 11 (JS 15 src_6_17 (JM 19 src_6_30 (JM 27 src_6_39 (JM 41 src_6_59 (JM 74 src_6_163 (JM 139 src_6_194 (JM 182 src_6_217 (L0 lb0 lb0_ok 177000 28000 Leaves.lf_37_15_6))))))))
private theorem b7_1 : T 38 38 15 1 0 := JAF 88 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_38_15_1)
private theorem b7_2 : T 38 38 15 2 0 := JO 41 (JS 45 src_2_22 (JS 49 src_2_30 (JM 62 src_2_33 (JM 98 src_2_44 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_38_15_2)))))
private theorem b7_3 : T 38 38 15 3 0 := JO 37 (JM 39 src_3_22 (JM 45 src_3_28 (JM 110 src_3_35 (L0 lb0 lb0_ok 190000 15000 Leaves.lf_38_15_3))))
private theorem b7_4 : T 38 38 15 4 0 := JO 30 (JM 32 src_4_34 (JM 45 src_4_43 (JM 126 src_4_76 (L0 lb1 lb1_ok 190000 15000 Leaves.lf_38_15_4))))
private theorem b7_5 : T 38 38 15 5 0 := JO 19 (JM 23 src_5_22 (JM 27 src_5_32 (JM 49 src_5_38 (JM 138 src_5_126 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_38_15_5)))))
private theorem b7_6 : T 38 38 15 6 0 := JO 11 (JS 15 src_6_17 (JM 19 src_6_30 (JM 27 src_6_39 (JM 41 src_6_59 (JM 74 src_6_163 (JM 108 src_6_194 (JM 156 src_6_207 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_38_15_6))))))))
private theorem b8_1 : T 39 39 15 1 0 := JAF 84 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_39_15_1)
private theorem b8_2 : T 39 39 15 2 0 := JO 41 (JS 45 src_2_22 (JS 49 src_2_30 (JM 62 src_2_33 (JM 92 src_2_44 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_39_15_2)))))
private theorem b8_3 : T 39 39 15 3 0 := JO 37 (JS 39 src_3_22 (JM 45 src_3_28 (JM 102 src_3_35 (L0 lb0 lb0_ok 190000 15000 Leaves.lf_39_15_3))))
private theorem b8_4 : T 39 39 15 4 0 := JO 30 (JM 31 src_4_34 (JM 32 src_4_38 (JM 41 src_4_43 (JM 114 src_4_71 (L0 lb3 lb3_ok 190000 15000 Leaves.lf_39_15_4)))))
private theorem b8_5 : T 39 39 15 5 0 := JO 19 (JM 23 src_5_22 (JM 27 src_5_32 (JM 45 src_5_38 (JM 124 src_5_120 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_39_15_5)))))
private theorem b8_6 : T 39 39 15 6 0 := JO 11 (JS 15 src_6_17 (JM 19 src_6_30 (JM 27 src_6_39 (JM 41 src_6_59 (JM 74 src_6_163 (JM 136 src_6_194 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_39_15_6)))))))
private theorem b9_1 : T 40 40 15 1 0 := JAF 80 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_40_15_1)
private theorem b9_2 : T 40 40 15 2 0 := JO 41 (JS 45 src_2_22 (JS 49 src_2_30 (JM 62 src_2_33 (JM 86 src_2_44 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_40_15_2)))))
private theorem b9_3 : T 40 40 15 3 0 := JO 37 (JS 39 src_3_22 (JM 45 src_3_28 (JM 94 src_3_35 (L0 lb0 lb0_ok 190000 15000 Leaves.lf_40_15_3))))
private theorem b9_4 : T 40 40 15 4 0 := JO 31 (JM 32 src_4_38 (JM 41 src_4_43 (JM 104 src_4_71 (L0 lb3 lb3_ok 190000 15000 Leaves.lf_40_15_4))))
private theorem b9_5 : T 40 40 15 5 0 := JO 19 (JS 23 src_5_22 (JM 27 src_5_32 (JM 45 src_5_38 (JM 114 src_5_120 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_40_15_5)))))
private theorem b10_1 : T 41 41 15 1 0 := JAF 78 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_41_15_1)
private theorem b10_2 : T 41 41 15 2 0 := JO 41 (JS 45 src_2_22 (JS 49 src_2_30 (JS 62 src_2_33 (JM 82 src_2_44 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_41_15_2)))))
private theorem b10_3 : T 41 41 15 3 0 := JO 37 (JS 39 src_3_22 (JS 41 src_3_28 (JM 45 src_3_29 (JM 88 src_3_35 (L0 lb0 lb0_ok 190000 15000 Leaves.lf_41_15_3)))))
private theorem b10_4 : T 41 41 15 4 0 := JO 31 (JM 32 src_4_38 (JM 33 src_4_43 (JM 41 src_4_46 (JM 96 src_4_71 (L0 lb3 lb3_ok 190000 15000 Leaves.lf_41_15_4)))))
private theorem b10_5 : T 41 41 15 5 0 := JO 19 (JS 23 src_5_22 (JM 27 src_5_32 (JM 45 src_5_38 (JM 104 src_5_120 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_41_15_5)))))
private theorem b11_1 : T 42 42 15 1 0 := JAF 74 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_42_15_1)
private theorem b11_2 : T 42 42 15 2 0 := JO 41 (JS 45 src_2_22 (JS 49 src_2_30 (JS 62 src_2_33 (JM 78 src_2_44 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_42_15_2)))))
private theorem b11_3 : T 42 42 15 3 0 := JO 37 (JS 39 src_3_22 (JS 41 src_3_28 (JM 45 src_3_29 (JM 84 src_3_35 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_42_15_3)))))
private theorem b11_4 : T 42 42 15 4 0 := JO 31 (JS 32 src_4_38 (JS 33 src_4_43 (JM 34 src_4_46 (JM 41 src_4_53 (JM 90 src_4_71 (L0 lb0 lb0_ok 190000 15000 Leaves.lf_42_15_4))))))
private theorem b11_5 : T 42 42 15 5 0 := JO 19 (JS 23 src_5_22 (JM 27 src_5_32 (JM 41 src_5_38 (JM 98 src_5_111 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_42_15_5)))))
private theorem b12_1 : T 43 43 16 1 0 := JAF 74 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_43_16_1)
private theorem b12_2 : T 43 43 16 2 0 := JO 41 (JS 45 src_2_22 (JS 49 src_2_30 (JS 62 src_2_33 (JM 78 src_2_44 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_43_16_2)))))
private theorem b12_3 : T 43 43 16 3 0 := JO 37 (JS 39 src_3_22 (JS 41 src_3_28 (JM 49 src_3_29 (JM 84 src_3_37 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_43_16_3)))))
private theorem b12_4 : T 43 43 16 4 0 := JO 31 (JS 32 src_4_38 (JS 33 src_4_43 (JS 34 src_4_46 (JM 41 src_4_53 (JM 90 src_4_71 (L0 lb0 lb0_ok 190000 15000 Leaves.lf_43_16_4))))))
private theorem b12_5 : T 43 43 16 5 0 := JO 19 (JS 23 src_5_22 (JM 27 src_5_32 (JM 41 src_5_38 (JM 96 src_5_113 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_43_16_5)))))
private theorem b13_1 : T 44 45 16 1 0 := JAF 72 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_44_16_1)
private theorem b13_2 : T 44 45 16 2 0 := JO 41 (JS 45 src_2_22 (JS 49 src_2_30 (JS 62 src_2_33 (JM 74 src_2_44 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_44_16_2)))))
private theorem b13_3 : T 44 45 16 3 0 := JO 37 (JS 39 src_3_22 (JS 41 src_3_28 (JS 45 src_3_29 (JM 49 src_3_35 (JM 80 src_3_37 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_44_16_3))))))
private theorem b13_4 : T 44 45 16 4 0 := JO 31 (JS 32 src_4_38 (JS 33 src_4_43 (JS 34 src_4_46 (JS 36 src_4_53 (JM 45 src_4_61 (JM 84 src_4_76 (L0 lb0 lb0_ok 190000 15000 Leaves.lf_44_16_4)))))))
private theorem b13_5 : T 44 45 16 5 0 := JO 19 (JS 23 src_5_22 (JS 27 src_5_32 (JM 30 src_5_38 (JM 45 src_5_53 (JM 90 src_5_120 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_44_16_5))))))
private theorem b14_1 : T 46 47 16 1 0 := JAF 66 (L0 lb1 lb1_ok 197000 8000 Leaves.lf_46_16_1)
private theorem b14_2 : T 46 47 16 2 0 := JO 41 (JS 42 src_2_22 (JS 45 src_2_29 (JS 49 src_2_30 (JS 62 src_2_33 (JM 70 src_2_44 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_46_16_2))))))
private theorem b14_3 : T 46 47 16 3 0 := JO 37 (JS 39 src_3_22 (JS 41 src_3_28 (JS 45 src_3_29 (JS 49 src_3_35 (JM 72 src_3_37 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_46_16_3))))))
private theorem b14_4 : T 46 47 16 4 0 := JO 31 (JS 32 src_4_38 (JS 33 src_4_43 (JS 34 src_4_46 (JS 35 src_4_53 (JS 37 src_4_56 (JM 45 src_4_63 (JM 76 src_4_76 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_46_16_4))))))))
private theorem b14_5 : T 46 47 16 5 0 := JO 19 (JS 23 src_5_22 (JS 27 src_5_32 (JS 29 src_5_38 (JM 33 src_5_45 (JM 45 src_5_73 (JM 78 src_5_120 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_46_16_5)))))))
private theorem b15_1 : T 48 49 16 1 0 := JAF 62 (L0 lb1 lb1_ok 197000 8000 Leaves.lf_48_16_1)
private theorem b15_2 : T 48 49 16 2 0 := JO 41 (JS 42 src_2_22 (JS 45 src_2_29 (JS 49 src_2_30 (JS 62 src_2_33 (JS 66 src_2_44 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_48_16_2))))))
private theorem b15_3 : T 48 49 16 3 0 := JO 37 (JS 39 src_3_22 (JS 41 src_3_28 (JS 45 src_3_29 (JS 49 src_3_35 (JM 68 src_3_37 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_48_16_3))))))
private theorem b15_4 : T 48 49 16 4 0 := JO 31 (JS 32 src_4_38 (JS 33 src_4_43 (JS 34 src_4_46 (JS 36 src_4_53 (JS 39 src_4_61 (JM 45 src_4_69 (JM 70 src_4_76 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_48_16_4))))))))
private theorem b15_5 : T 48 49 16 5 0 := JO 19 (JS 23 src_5_22 (JS 27 src_5_32 (JS 30 src_5_38 (JS 32 src_5_53 (JM 35 src_5_65 (JM 45 src_5_85 (JM 70 src_5_120 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_48_16_5))))))))
private theorem b16_1 : T 50 51 17 1 0 := JAF 60 (L0 lb1 lb1_ok 197000 8000 Leaves.lf_50_17_1)
private theorem b16_2 : T 50 51 17 2 0 := JO 41 (JS 42 src_2_22 (JS 45 src_2_29 (JS 49 src_2_30 (JS 62 src_2_33 (JS 64 src_2_44 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_50_17_2))))))
private theorem b16_3 : T 50 51 17 3 0 := JO 37 (JS 39 src_3_22 (JS 41 src_3_28 (JS 45 src_3_29 (JS 49 src_3_35 (JM 64 src_3_37 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_50_17_3))))))
private theorem b16_4 : T 50 51 17 4 0 := JO 31 (JS 32 src_4_38 (JS 33 src_4_43 (JS 34 src_4_46 (JS 35 src_4_53 (JS 37 src_4_56 (JS 41 src_4_63 (JM 45 src_4_71 (JM 66 src_4_76 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_50_17_4)))))))))
private theorem b16_5 : T 50 51 17 5 0 := JO 19 (JS 23 src_5_22 (JS 27 src_5_32 (JS 29 src_5_38 (JS 31 src_5_45 (JS 33 src_5_58 (JS 34 src_5_73 (JS 35 src_5_78 (JM 37 src_5_88 (JM 45 src_5_101 (JM 66 src_5_120 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_50_17_5)))))))))))
private theorem b17_1 : T 52 53 17 1 0 := JAF 58 (L0 lb3 lb3_ok 197000 8000 Leaves.lf_52_17_1)
private theorem b17_2 : T 52 53 17 2 0 := JO 41 (JS 42 src_2_22 (JS 45 src_2_29 (JS 49 src_2_30 (JS 60 src_2_33 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_52_17_2)))))
private theorem b17_3 : T 52 53 17 3 0 := JO 37 (JS 39 src_3_22 (JS 41 src_3_28 (JS 45 src_3_29 (JS 49 src_3_35 (JM 60 src_3_37 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_52_17_3))))))
private theorem b17_4 : T 52 53 17 4 0 := JO 31 (JS 32 src_4_38 (JS 33 src_4_43 (JS 34 src_4_46 (JS 35 src_4_53 (JS 37 src_4_56 (JS 41 src_4_63 (JS 45 src_4_71 (JM 62 src_4_76 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_52_17_4)))))))))
private theorem b17_5 : T 52 53 17 5 0 := JO 19 (JS 23 src_5_22 (JS 27 src_5_32 (JS 29 src_5_38 (JS 31 src_5_45 (JS 33 src_5_58 (JS 34 src_5_73 (JS 35 src_5_78 (JS 36 src_5_88 (JS 37 src_5_95 (JM 39 src_5_101 (JM 45 src_5_107 (JM 58 src_5_120 (L0 lb2 lb2_ok 177000 28000 Leaves.lf_52_17_5)))))))))))))
private theorem b18_1 : T 54 55 18 1 0 := JAF 56 (L0 lb4 lb4_ok 197000 8000 Leaves.lf_54_18_1)
private theorem b18_2 : T 54 55 18 2 0 := JO 41 (JS 42 src_2_22 (JS 45 src_2_29 (JS 49 src_2_30 (JS 58 src_2_33 (L0 lb5 lb5_ok 197000 8000 Leaves.lf_54_18_2)))))
private theorem b18_3 : T 54 55 18 3 0 := JO 37 (JS 39 src_3_22 (JS 41 src_3_28 (JS 45 src_3_29 (JS 49 src_3_35 (JS 60 src_3_37 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_54_18_3))))))
private theorem b18_4 : T 54 55 18 4 0 := JO 31 (JS 32 src_4_38 (JS 33 src_4_43 (JS 34 src_4_46 (JS 35 src_4_53 (JS 37 src_4_56 (JS 41 src_4_63 (JS 45 src_4_71 (JM 49 src_4_76 (JM 60 src_4_78 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_54_18_4))))))))))
private theorem b18_5 : T 54 55 18 5 0 := JO 19 (JS 23 src_5_22 (JS 27 src_5_32 (JS 29 src_5_38 (JS 31 src_5_45 (JS 33 src_5_58 (JS 34 src_5_73 (JS 35 src_5_78 (JS 36 src_5_88 (JS 37 src_5_95 (JS 39 src_5_101 (JM 41 src_5_107 (JM 52 src_5_113 (L0 lb2 lb2_ok 157000 48000 Leaves.lf_54_18_5)))))))))))))
private theorem b19_1 : T 56 57 18 1 0 := JAF 54 (L0 lb3 lb3_ok 197000 8000 Leaves.lf_56_18_1)
private theorem b19_2 : T 56 57 18 2 0 := JO 41 (JS 42 src_2_22 (JS 45 src_2_29 (JS 49 src_2_30 (JS 56 src_2_33 (L0 lb1 lb1_ok 197000 8000 Leaves.lf_56_18_2)))))
private theorem b19_3 : T 56 57 18 3 0 := JO 37 (JS 39 src_3_22 (JS 41 src_3_28 (JS 45 src_3_29 (JS 49 src_3_35 (JS 56 src_3_37 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_56_18_3))))))
private theorem b19_4 : T 56 57 18 4 0 := JO 31 (JS 32 src_4_38 (JS 33 src_4_43 (JS 34 src_4_46 (JS 35 src_4_53 (JS 37 src_4_56 (JS 41 src_4_63 (JS 45 src_4_71 (JS 49 src_4_76 (JM 56 src_4_78 (L0 lb2 lb2_ok 190000 15000 Leaves.lf_56_18_4))))))))))
private theorem b20_1 : T 58 950 18 1 0 := JAF 52 (L0 lb3 lb3_ok 197000 8000 Leaves.lf_58_18_1)
private theorem b20_2 : T 58 950 18 2 0 := JO 45 (join (PL ⟨58,950,18,2,46,some 49,257169,[src_2_24,src_2_30],.surface⟩) (join (PL ⟨58,950,18,2,50,some 50,257169,[src_2_24,src_2_34],.surface⟩) (join (PL ⟨58,950,18,2,51,some 54,257169,[src_2_36,src_2_33],.surface⟩) (L0 lb1 lb1_ok 197000 8000 Leaves.lf_58_18_2))))
private theorem b20_3 : T 58 950 18 3 0 := JO 39 (join (PL ⟨58,950,18,3,40,some 41,385754,[src_3_23,src_3_28],.surface⟩) (join (PL ⟨58,950,18,3,42,some 42,385754,[src_3_23,src_3_29],.surface⟩) (join (PL ⟨58,950,18,3,43,some 45,385754,[src_3_30,src_3_29],.surface⟩) (join (PL ⟨58,950,18,3,46,some 49,385754,[src_3_30,src_3_35],.surface⟩) (join (PL ⟨58,950,18,3,50,some 54,385754,[src_3_30,src_3_37],.surface⟩) (L0 lb2 lb2_ok 190000 15000 Leaves.lf_58_18_3))))))
private theorem b20_4 : T 58 950 18 4 0 := JO 33 (join (PL ⟨58,950,18,4,34,some 34,514339,[src_4_24,src_4_46],.surface⟩) (join (PL ⟨58,950,18,4,35,some 35,514339,[src_4_48,src_4_53],.surface⟩) (join (PL ⟨58,950,18,4,36,some 36,514339,[src_4_48,src_4_56],.surface⟩) (join (PL ⟨58,950,18,4,37,some 37,514339,[src_4_57,src_4_61],.surface⟩) (join (PL ⟨58,950,18,4,38,some 39,514339,[src_4_57,src_4_63],.surface⟩) (join (PL ⟨58,950,18,4,40,some 42,514339,[src_4_65,src_4_69],.surface⟩) (join (PL ⟨58,950,18,4,43,some 45,514339,[src_4_72,src_4_71],.surface⟩) (join (PL ⟨58,950,18,4,46,some 49,514339,[src_4_72,src_4_76],.surface⟩) (join (PL ⟨58,950,18,4,50,some 50,514339,[src_4_72,src_4_78],.surface⟩) (join (PL ⟨58,950,18,4,51,some 52,514339,[src_4_81,src_4_78],.surface⟩) (L0 lb2 lb2_ok 190000 15000 Leaves.lf_58_18_4)))))))))))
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
  · change a ≤ 6 at hmax; interval_cases a
    · exact b3_1
    · exact b3_2
    · exact b3_3
    · exact b3_4
    · exact b3_5
    · exact b3_6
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
  · change a ≤ 5 at hmax; interval_cases a
    · exact b9_1
    · exact b9_2
    · exact b9_3
    · exact b9_4
    · exact b9_5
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

private theorem small_2 : pricesS2 target book_2 mWidY_2 30 = true := by decide +kernel

theorem count_2 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_2.fee book_2.ordinateCredit book_2.seedCredit mDeg_2 book_2.seedMass mWidY_2)
    (loH : 2407 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2486)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274794872567713034 :=
  count_catalogue Book_2.catalogue small_2 (by decide) F Crt P loH hiH noPole res

end
end Koala6978.Band78D.Books

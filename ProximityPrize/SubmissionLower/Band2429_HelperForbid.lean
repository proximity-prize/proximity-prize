import ProximityPrize.SubmissionLower.Opt6972FastCover
import ProximityPrize.SubmissionLower.Band2429_Helper5
import ProximityPrize.SubmissionLower.Z6969Pack0556

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

namespace Koala6978.Band2429.HelperForbid
noncomputable section

open Polynomial Finset
open K1_14 (Jet L Shape)
open K1_14_1 (PoleData CRTLift evaluated)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open _root_.Lower6960 _root_.Research6969
open PhysicalWindow
open Koala6978.Band2429.Helper5 (bankAt helperBank helperReserve helperU helperCutoff bankAt_ok helper_bank_ok)
open Research6966
open scoped Classical

def forbidCutoff (k : Fin 5) (a : ℕ) : ℕ :=
  match k.val, a with
  | 0, 2 => 55
  | 0, 3 => 50
  | 0, 4 => 43
  | 0, 5 => 33
  | 0, 6 => 21
  | 0, 7 => 5
  | 1, 2 => 57
  | 1, 3 => 51
  | 1, 4 => 43
  | 1, 5 => 34
  | 1, 6 => 21
  | 1, 7 => 4
  | 2, 2 => 57
  | 2, 3 => 51
  | 2, 4 => 44
  | 2, 5 => 34
  | 2, 6 => 21
  | 2, 7 => 4
  | 3, 2 => 57
  | 3, 3 => 52
  | 3, 4 => 44
  | 3, 5 => 34
  | 3, 6 => 21
  | 3, 7 => 4
  | 4, 2 => 57
  | 4, 3 => 53
  | 4, 4 => 45
  | 4, 5 => 35
  | 4, 6 => 21
  | 4, 7 => 3
  | _, _ => 57

theorem avoiding_of_tri_cover (req : Request) (ends : List ℕ)
    (hr : P3_7_1.BankOK req.bank) (hsl : req.slope = 1)
    (hJ : req.shape.J < 131071 - 2641) (hU : req.shape.U < K1.p)
    (hres : 2 * req.reserve ≤ req.shape.B)
    (hw : Lower6960.HelperSource.WidthGuard req.bank 179623 2487 req.reserve)
    (hcov : Cover (Triangular req) 2641 2487 ends)
    {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hdeg : req.jet ≤ jetDegree G)
    (hwt : req.weight ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hseed : req.seed ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word req.shape (req.top h - 1), ¬ G ∣ Q := by
  obtain ⟨a, b, ha, hb, hble, htri⟩ := covered hcov lo hi
  have hp : 0 < h := by omega
  have hl : h ≤ 131070 := by omega
  have hwide := Lower6960.HelperSource.width_at_height req.bank 179623 2487 h req.reserve
    lo (hi.trans (by decide)) hres hw
  have hnz : 0 < req.top h := (Nat.zero_le _).trans_lt hwide
  have hpos := triangle_positive req hp ha hb (hJ.trans_le (by omega)) (by omega) htri
  by_contra all
  push Not at all
  exact HelperAvoidance.triangle_contradiction hp hl Crt word req.bank M irr.ne_zero
    hdeg (hsl ▸ sl) hwt hseed hr.moment.2 hnz hwide.le hr.nodes hr.moment.1 hpos fun W hW P hP => by
      apply RectangularHelperShift.common_power hp hW Crt word req.shape _ irr sl us hU _ P hP
      rw [RectangularHelperShift.all_axes]; exact all

private theorem raw_wt_ge {h a : ℕ} {D : PoleData h} {Crt : CRTLift D}
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (hi : h ≤ 2641)
    (sl : G.natDegree = 1) (ha : a ≤ jetDegree G) :
    a * 128430 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw := by
  have h1 := HelperWeightCap.weight_lower M irr.ne_zero (131071 - h) (by omega)
  rw [sl] at h1
  have hmono : 128430 * jetDegree G ≤ (131071 - h) * jetDegree G := Nat.mul_le_mul_right _ (by omega)
  have h2 : 128430 * a ≤ 128430 * jetDegree G := Nat.mul_le_mul_left _ ha
  have h3 : a * 128430 = 128430 * a := Nat.mul_comm _ _
  omega

private def req_0_2 : Request := ⟨helperBank 0, helperReserve 0, 2, 1, 256859, 55⟩
private theorem cov_0_2 : Cover (Triangular req_0_2) 2641 2487 [2491, 2509, 2577, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_0_3 : Request := ⟨helperBank 0, helperReserve 0, 3, 1, 385289, 50⟩
private theorem cov_0_3 : Cover (Triangular req_0_3) 2641 2487 [2503, 2567, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_0_4 : Request := ⟨helperBank 0, helperReserve 0, 4, 1, 513719, 43⟩
private theorem cov_0_4 : Cover (Triangular req_0_4) 2641 2487 [2502, 2562, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_0_5 : Request := ⟨helperBank 0, helperReserve 0, 5, 1, 642149, 33⟩
private theorem cov_0_5 : Cover (Triangular req_0_5) 2641 2487 [2490, 2505, 2561, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_0_6 : Request := ⟨helperBank 0, helperReserve 0, 6, 1, 770579, 21⟩
private theorem cov_0_6 : Cover (Triangular req_0_6) 2641 2487 [2497, 2538, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_0_7 : Request := ⟨helperBank 0, helperReserve 0, 7, 1, 899009, 5⟩
private theorem cov_0_7 : Cover (Triangular req_0_7) 2641 2487 [2496, 2533, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_1_3 : Request := ⟨helperBank 1, helperReserve 1, 3, 1, 385289, 51⟩
private theorem cov_1_3 : Cover (Triangular req_1_3) 2641 2487 [2501, 2554, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_1_4 : Request := ⟨helperBank 1, helperReserve 1, 4, 1, 513719, 43⟩
private theorem cov_1_4 : Cover (Triangular req_1_4) 2641 2487 [2489, 2500, 2539, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_1_5 : Request := ⟨helperBank 1, helperReserve 1, 5, 1, 642149, 34⟩
private theorem cov_1_5 : Cover (Triangular req_1_5) 2641 2487 [2499, 2546, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_1_6 : Request := ⟨helperBank 1, helperReserve 1, 6, 1, 770579, 21⟩
private theorem cov_1_6 : Cover (Triangular req_1_6) 2641 2487 [2500, 2550, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_1_7 : Request := ⟨helperBank 1, helperReserve 1, 7, 1, 899009, 4⟩
private theorem cov_1_7 : Cover (Triangular req_1_7) 2641 2487 [2497, 2536, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_2_3 : Request := ⟨helperBank 2, helperReserve 2, 3, 1, 385289, 51⟩
private theorem cov_2_3 : Cover (Triangular req_2_3) 2641 2487 [2492, 2512, 2579, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_2_4 : Request := ⟨helperBank 2, helperReserve 2, 4, 1, 513719, 44⟩
private theorem cov_2_4 : Cover (Triangular req_2_4) 2641 2487 [2496, 2530, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_2_5 : Request := ⟨helperBank 2, helperReserve 2, 5, 1, 642149, 34⟩
private theorem cov_2_5 : Cover (Triangular req_2_5) 2641 2487 [2491, 2508, 2565, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_2_6 : Request := ⟨helperBank 2, helperReserve 2, 6, 1, 770579, 21⟩
private theorem cov_2_6 : Cover (Triangular req_2_6) 2641 2487 [2492, 2512, 2579, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_2_7 : Request := ⟨helperBank 2, helperReserve 2, 7, 1, 899009, 4⟩
private theorem cov_2_7 : Cover (Triangular req_2_7) 2641 2487 [2489, 2499, 2532, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_3_3 : Request := ⟨helperBank 3, helperReserve 3, 3, 1, 385289, 52⟩
private theorem cov_3_3 : Cover (Triangular req_3_3) 2641 2487 [2500, 2543, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_3_4 : Request := ⟨helperBank 3, helperReserve 3, 4, 1, 513719, 44⟩
private theorem cov_3_4 : Cover (Triangular req_3_4) 2641 2487 [2492, 2510, 2566, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_3_5 : Request := ⟨helperBank 3, helperReserve 3, 5, 1, 642149, 34⟩
private theorem cov_3_5 : Cover (Triangular req_3_5) 2641 2487 [2490, 2503, 2543, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_3_6 : Request := ⟨helperBank 3, helperReserve 3, 6, 1, 770579, 21⟩
private theorem cov_3_6 : Cover (Triangular req_3_6) 2641 2487 [2494, 2519, 2596, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_3_7 : Request := ⟨helperBank 3, helperReserve 3, 7, 1, 899009, 4⟩
private theorem cov_3_7 : Cover (Triangular req_3_7) 2641 2487 [2494, 2519, 2596, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_4_3 : Request := ⟨helperBank 4, helperReserve 4, 3, 1, 385289, 53⟩
private theorem cov_4_3 : Cover (Triangular req_4_3) 2641 2487 [2500, 2541, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_4_4 : Request := ⟨helperBank 4, helperReserve 4, 4, 1, 513719, 45⟩
private theorem cov_4_4 : Cover (Triangular req_4_4) 2641 2487 [2496, 2525, 2610, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_4_5 : Request := ⟨helperBank 4, helperReserve 4, 5, 1, 642149, 35⟩
private theorem cov_4_5 : Cover (Triangular req_4_5) 2641 2487 [2499, 2537, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_4_6 : Request := ⟨helperBank 4, helperReserve 4, 6, 1, 770579, 21⟩
private theorem cov_4_6 : Cover (Triangular req_4_6) 2641 2487 [2498, 2533, 2636, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_4_7 : Request := ⟨helperBank 4, helperReserve 4, 7, 1, 899009, 3⟩
private theorem cov_4_7 : Cover (Triangular req_4_7) 2641 2487 [2495, 2522, 2601, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)

theorem seed_lt_forbidCutoff (k : Fin 5) {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G)
    (ha2 : 2 ≤ jetDegree G) (ha7 : jetDegree G ≤ 7)
    (hcom : ∀ Q ∈ evaluated Crt word (helperBank k).shape (helperCutoff k h), G ∣ Q) :
    seedDegree G < forbidCutoff k (jetDegree G) := by
  by_contra hge
  push Not at hge
  generalize ha : jetDegree G = a at ha2 ha7 hge
  rcases k with ⟨kv, hkv⟩
  interval_cases kv <;> interval_cases a
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_0_2 [2491, 2509, 2577, 2641] (helper_bank_ok 0) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_0_2; decide +kernel) cov_0_2 lo hi Crt word M irr (by omega) us (by change 2 ≤ _; omega) (raw_wt_ge (a := 2) M irr hi sl (by omega)) (by change 55 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_0_3 [2503, 2567, 2641] (helper_bank_ok 0) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_0_3; decide +kernel) cov_0_3 lo hi Crt word M irr (by omega) us (by change 3 ≤ _; omega) (raw_wt_ge (a := 3) M irr hi sl (by omega)) (by change 50 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_0_4 [2502, 2562, 2641] (helper_bank_ok 0) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_0_4; decide +kernel) cov_0_4 lo hi Crt word M irr (by omega) us (by change 4 ≤ _; omega) (raw_wt_ge (a := 4) M irr hi sl (by omega)) (by change 43 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_0_5 [2490, 2505, 2561, 2641] (helper_bank_ok 0) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_0_5; decide +kernel) cov_0_5 lo hi Crt word M irr (by omega) us (by change 5 ≤ _; omega) (raw_wt_ge (a := 5) M irr hi sl (by omega)) (by change 33 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_0_6 [2497, 2538, 2641] (helper_bank_ok 0) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_0_6; decide +kernel) cov_0_6 lo hi Crt word M irr (by omega) us (by change 6 ≤ _; omega) (raw_wt_ge (a := 6) M irr hi sl (by omega)) (by change 21 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_0_7 [2496, 2533, 2641] (helper_bank_ok 0) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_0_7; decide +kernel) cov_0_7 lo hi Crt word M irr (by omega) us (by change 7 ≤ _; omega) (raw_wt_ge (a := 7) M irr hi sl (by omega)) (by change 5 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · have hcaps := Koala6978.Band2429.Helper5.helper_common_caps 1 Crt word (by omega) (by omega) irr us (by omega) hcom; change 57 ≤ _ at hge; omega
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_1_3 [2501, 2554, 2641] (helper_bank_ok 1) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_1_3; decide +kernel) cov_1_3 lo hi Crt word M irr (by omega) us (by change 3 ≤ _; omega) (raw_wt_ge (a := 3) M irr hi sl (by omega)) (by change 51 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_1_4 [2489, 2500, 2539, 2641] (helper_bank_ok 1) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_1_4; decide +kernel) cov_1_4 lo hi Crt word M irr (by omega) us (by change 4 ≤ _; omega) (raw_wt_ge (a := 4) M irr hi sl (by omega)) (by change 43 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_1_5 [2499, 2546, 2641] (helper_bank_ok 1) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_1_5; decide +kernel) cov_1_5 lo hi Crt word M irr (by omega) us (by change 5 ≤ _; omega) (raw_wt_ge (a := 5) M irr hi sl (by omega)) (by change 34 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_1_6 [2500, 2550, 2641] (helper_bank_ok 1) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_1_6; decide +kernel) cov_1_6 lo hi Crt word M irr (by omega) us (by change 6 ≤ _; omega) (raw_wt_ge (a := 6) M irr hi sl (by omega)) (by change 21 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_1_7 [2497, 2536, 2641] (helper_bank_ok 1) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_1_7; decide +kernel) cov_1_7 lo hi Crt word M irr (by omega) us (by change 7 ≤ _; omega) (raw_wt_ge (a := 7) M irr hi sl (by omega)) (by change 4 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · have hcaps := Koala6978.Band2429.Helper5.helper_common_caps 2 Crt word (by omega) (by omega) irr us (by omega) hcom; change 57 ≤ _ at hge; omega
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_2_3 [2492, 2512, 2579, 2641] (helper_bank_ok 2) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_2_3; decide +kernel) cov_2_3 lo hi Crt word M irr (by omega) us (by change 3 ≤ _; omega) (raw_wt_ge (a := 3) M irr hi sl (by omega)) (by change 51 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_2_4 [2496, 2530, 2641] (helper_bank_ok 2) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_2_4; decide +kernel) cov_2_4 lo hi Crt word M irr (by omega) us (by change 4 ≤ _; omega) (raw_wt_ge (a := 4) M irr hi sl (by omega)) (by change 44 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_2_5 [2491, 2508, 2565, 2641] (helper_bank_ok 2) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_2_5; decide +kernel) cov_2_5 lo hi Crt word M irr (by omega) us (by change 5 ≤ _; omega) (raw_wt_ge (a := 5) M irr hi sl (by omega)) (by change 34 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_2_6 [2492, 2512, 2579, 2641] (helper_bank_ok 2) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_2_6; decide +kernel) cov_2_6 lo hi Crt word M irr (by omega) us (by change 6 ≤ _; omega) (raw_wt_ge (a := 6) M irr hi sl (by omega)) (by change 21 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_2_7 [2489, 2499, 2532, 2641] (helper_bank_ok 2) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_2_7; decide +kernel) cov_2_7 lo hi Crt word M irr (by omega) us (by change 7 ≤ _; omega) (raw_wt_ge (a := 7) M irr hi sl (by omega)) (by change 4 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · have hcaps := Koala6978.Band2429.Helper5.helper_common_caps 3 Crt word (by omega) (by omega) irr us (by omega) hcom; change 57 ≤ _ at hge; omega
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_3_3 [2500, 2543, 2641] (helper_bank_ok 3) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_3_3; decide +kernel) cov_3_3 lo hi Crt word M irr (by omega) us (by change 3 ≤ _; omega) (raw_wt_ge (a := 3) M irr hi sl (by omega)) (by change 52 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_3_4 [2492, 2510, 2566, 2641] (helper_bank_ok 3) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_3_4; decide +kernel) cov_3_4 lo hi Crt word M irr (by omega) us (by change 4 ≤ _; omega) (raw_wt_ge (a := 4) M irr hi sl (by omega)) (by change 44 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_3_5 [2490, 2503, 2543, 2641] (helper_bank_ok 3) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_3_5; decide +kernel) cov_3_5 lo hi Crt word M irr (by omega) us (by change 5 ≤ _; omega) (raw_wt_ge (a := 5) M irr hi sl (by omega)) (by change 34 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_3_6 [2494, 2519, 2596, 2641] (helper_bank_ok 3) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_3_6; decide +kernel) cov_3_6 lo hi Crt word M irr (by omega) us (by change 6 ≤ _; omega) (raw_wt_ge (a := 6) M irr hi sl (by omega)) (by change 21 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_3_7 [2494, 2519, 2596, 2641] (helper_bank_ok 3) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_3_7; decide +kernel) cov_3_7 lo hi Crt word M irr (by omega) us (by change 7 ≤ _; omega) (raw_wt_ge (a := 7) M irr hi sl (by omega)) (by change 4 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · have hcaps := Koala6978.Band2429.Helper5.helper_common_caps 4 Crt word (by omega) (by omega) irr us (by omega) hcom; change 57 ≤ _ at hge; omega
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_4_3 [2500, 2541, 2641] (helper_bank_ok 4) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_4_3; decide +kernel) cov_4_3 lo hi Crt word M irr (by omega) us (by change 3 ≤ _; omega) (raw_wt_ge (a := 3) M irr hi sl (by omega)) (by change 53 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_4_4 [2496, 2525, 2610, 2641] (helper_bank_ok 4) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_4_4; decide +kernel) cov_4_4 lo hi Crt word M irr (by omega) us (by change 4 ≤ _; omega) (raw_wt_ge (a := 4) M irr hi sl (by omega)) (by change 45 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_4_5 [2499, 2537, 2641] (helper_bank_ok 4) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_4_5; decide +kernel) cov_4_5 lo hi Crt word M irr (by omega) us (by change 5 ≤ _; omega) (raw_wt_ge (a := 5) M irr hi sl (by omega)) (by change 35 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_4_6 [2498, 2533, 2636, 2641] (helper_bank_ok 4) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_4_6; decide +kernel) cov_4_6 lo hi Crt word M irr (by omega) us (by change 6 ≤ _; omega) (raw_wt_ge (a := 6) M irr hi sl (by omega)) (by change 21 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_4_7 [2495, 2522, 2601, 2641] (helper_bank_ok 4) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_4_7; decide +kernel) cov_4_7 lo hi Crt word M irr (by omega) us (by change 7 ≤ _; omega) (raw_wt_ge (a := 7) M irr hi sl (by omega)) (by change 3 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))

/-! ### T1 (`a ≥ 2, s ≥ 1`) Helper Shrinking -/

def t1U (k : Fin 5) : ℕ :=
  match k.val with
  | 0 => 4932
  | 1 => 5968
  | 2 => 7928
  | 3 => 14953
  | _ => 35866

theorem t1U_le (k : Fin 5) : t1U k ≤ helperU k := by
  fin_cases k <;> decide

private theorem shrink_core (k : Fin 5) (u deg wt sd : ℕ) (ends : List ℕ)
    (hu : u ≤ helperU k) (hJ : (bankAt k u).shape.J < 131071 - 2641)
    (hU : (bankAt k u).shape.U < K1.p)
    (hres : 2 * helperReserve k ≤ (bankAt k u).shape.B)
    (hw : Lower6960.HelperSource.WidthGuard (bankAt k u) 179623 2487 (helperReserve k))
    (hcov : Cover (Triangular ⟨bankAt k u, helperReserve k, deg + 1, 2, wt + 128429, sd + 1⟩) 2641 2487 ends)
    {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (common : PrefixRows.Common (evaluated Crt word (helperBank k).shape (helperCutoff k h)) G)
    (jd : deg ≤ jetDegree G)
    (wd : wt ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : sd ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt k u).shape (helperCutoff k h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt k u).shape (helperCutoff k h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt k u).shape (helperCutoff k h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt k u).shape (helperCutoff k h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) := by
  obtain ⟨a, b, ha, hb, hble, htri⟩ := covered hcov lo hi
  have hp : 0 < h := by omega
  have hl : h ≤ 131070 := by omega
  have hwide := Lower6960.HelperSource.width_at_height (bankAt k u) 179623 2487 h (helperReserve k)
    lo (hi.trans (by decide)) hres hw
  have hcut : (⟨bankAt k u, helperReserve k, deg + 1, 2, wt + 128429, sd + 1⟩ : Request).top h - 1 =
      helperCutoff k h := by
    fin_cases k <;> rfl
  have hsub : evaluated Crt word (bankAt k u).shape (helperCutoff k h) ≤
      evaluated Crt word (helperBank k).shape (helperCutoff k h) := by
    intro Q hQ
    have hm : (bankAt k u).shape.m = (helperBank k).shape.m := by fin_cases k <;> rfl
    have hB : (bankAt k u).shape.B = (helperBank k).shape.B := by fin_cases k <;> rfl
    have hJeq : (bankAt k u).shape.J = (helperBank k).shape.J := by fin_cases k <;> rfl
    have hUle : (bankAt k u).shape.U ≤ (helperBank k).shape.U := by fin_cases k <;> exact hu
    exact K1_14_1.evaluated_mono Crt word (by rw [hm]) (by rw [hB]) (by rw [hJeq]) hUle le_rfl hQ
  have hcom : PrefixRows.Common (evaluated Crt word (bankAt k u).shape (helperCutoff k h)) G :=
    ⟨common.1, common.2.1, common.2.2.1, fun Q hQ => common.2.2.2 Q (hsub hQ)⟩
  have hnz := Lower6960.Prefix6969KnownHelper.restricted_nonzero
    ⟨bankAt k u, helperReserve k, deg + 1, 2, wt + 128429, sd + 1⟩
    hp hl ha hb (hJ.trans_le (by omega)) (by dsimp; omega) htri (bankAt_ok k u) hwide Crt word
  have huniq := Lower6960.Prefix6969KnownHelper.known_unique (bankAt k u) (helperReserve k)
    deg wt sd 128429 hp hl ha hb (hJ.trans_le (by omega)) (bankAt_ok k u) hU hwide htri
    Crt word phys (by simpa only [Lower6960.Prefix6969KnownHelper.restricted, hcut] using hcom)
    jd wd ud (by omega)
  refine ⟨hcom, ?_, ?_⟩
  · simpa only [Lower6960.Prefix6969KnownHelper.restricted, hcut] using hnz
  · intro Q₁ Q₂ hQ₁ hQ₂ hcop
    exact huniq Q₁ Q₂ (by simpa only [Lower6960.Prefix6969KnownHelper.restricted, hcut] using hQ₁)
      (by simpa only [Lower6960.Prefix6969KnownHelper.restricted, hcut] using hQ₂) hcop

private def req_t1_0 : Request := ⟨bankAt 0 4932, helperReserve 0, 3, 2, 385288, 2⟩
private theorem cov_t1_0 : Cover (Triangular req_t1_0) 2641 2487 [2487, 2490, 2501, 2542, 2641] :=
  Opt6972FastCover.triangleCover (by decide +kernel)
private def req_t1_1 : Request := ⟨bankAt 1 5968, helperReserve 1, 3, 2, 385288, 2⟩
private theorem cov_t1_1 : Cover (Triangular req_t1_1) 2641 2487 [2487, 2490, 2501, 2540, 2641] :=
  Opt6972FastCover.triangleCover (by decide +kernel)
private def req_t1_2 : Request := ⟨bankAt 2 7928, helperReserve 2, 3, 2, 385288, 2⟩
private theorem cov_t1_2 : Cover (Triangular req_t1_2) 2641 2487 [2487, 2490, 2500, 2533, 2641] :=
  Opt6972FastCover.triangleCover (by decide +kernel)
private def req_t1_3 : Request := ⟨bankAt 3 14953, helperReserve 3, 3, 2, 385288, 2⟩
private theorem cov_t1_3 : Cover (Triangular req_t1_3) 2641 2487 [2487, 2490, 2499, 2526, 2609, 2641] :=
  Opt6972FastCover.triangleCover (by decide +kernel)
private def req_t1_4 : Request := ⟨bankAt 4 35866, helperReserve 4, 3, 2, 385288, 2⟩
private theorem cov_t1_4 : Cover (Triangular req_t1_4) 2641 2487 [2487, 2489, 2495, 2513, 2565, 2641] :=
  Opt6972FastCover.triangleCover (by decide +kernel)

theorem shrunk_t1 (k : Fin 5) {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : PrefixRows.Common (evaluated Crt word (helperBank k).shape (helperCutoff k h)) G)
    (sl : G.natDegree = 1) (ha2 : 2 ≤ jetDegree G) (hs1 : 1 ≤ seedDegree G) :
    PrefixRows.Common (evaluated Crt word (bankAt k (t1U k)).shape (helperCutoff k h)) G ∧
    (∃ H ∈ evaluated Crt word (bankAt k (t1U k)).shape (helperCutoff k h), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      PrefixRows.Common (evaluated Crt word (bankAt k (t1U k)).shape (helperCutoff k h)) Q₁ →
      PrefixRows.Common (evaluated Crt word (bankAt k (t1U k)).shape (helperCutoff k h)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) := by
  have hwt : 256859 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw :=
    raw_wt_ge (a := 2) phys com.1 hi sl ha2
  fin_cases k
  · exact shrink_core 0 4932 2 256859 1 [2487, 2490, 2501, 2542, 2641] (by decide) (by decide) (by decide) (by decide)
      (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_t1_0 lo hi Crt word phys com ha2 hwt hs1
  · exact shrink_core 1 5968 2 256859 1 [2487, 2490, 2501, 2540, 2641] (by decide) (by decide) (by decide) (by decide)
      (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_t1_1 lo hi Crt word phys com ha2 hwt hs1
  · exact shrink_core 2 7928 2 256859 1 [2487, 2490, 2500, 2533, 2641] (by decide) (by decide) (by decide) (by decide)
      (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_t1_2 lo hi Crt word phys com ha2 hwt hs1
  · exact shrink_core 3 14953 2 256859 1 [2487, 2490, 2499, 2526, 2609, 2641] (by decide) (by decide) (by decide) (by decide)
      (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_t1_3 lo hi Crt word phys com ha2 hwt hs1
  · exact shrink_core 4 35866 2 256859 1 [2487, 2489, 2495, 2513, 2565, 2641] (by decide) (by decide) (by decide) (by decide)
      (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) cov_t1_4 lo hi Crt word phys com ha2 hwt hs1

end
end Koala6978.Band2429.HelperForbid

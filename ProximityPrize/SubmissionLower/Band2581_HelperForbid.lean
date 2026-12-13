import ProximityPrize.SubmissionLower.Opt6972FastCover
import ProximityPrize.SubmissionLower.Band2581_Helper5
import ProximityPrize.SubmissionLower.Z6969Pack0556

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

namespace Koala6978.Band2581.HelperForbid
noncomputable section

open Polynomial Finset
open K1_14 (Jet L Shape)
open K1_14_1 (PoleData CRTLift evaluated)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open _root_.Lower6960 _root_.Research6969
open PhysicalWindow
open Koala6978.Band2581.Helper5 (helperBank helperReserve helperCutoff helper_bank_ok)
open Research6966
open scoped Classical

def forbidCutoff (k : Fin 5) (a : ℕ) : ℕ :=
  match k.val, a with
  | 0, 2 => 36
  | 0, 3 => 33
  | 0, 4 => 28
  | 0, 5 => 22
  | 0, 6 => 14
  | 0, 7 => 4
  | 1, 2 => 37
  | 1, 3 => 33
  | 1, 4 => 28
  | 1, 5 => 22
  | 1, 6 => 14
  | 1, 7 => 3
  | 2, 2 => 38
  | 2, 3 => 34
  | 2, 4 => 29
  | 2, 5 => 23
  | 2, 6 => 14
  | 2, 7 => 3
  | 3, 2 => 38
  | 3, 3 => 34
  | 3, 4 => 29
  | 3, 5 => 23
  | 3, 6 => 14
  | 3, 7 => 3
  | 4, 2 => 39
  | 4, 3 => 35
  | 4, 4 => 30
  | 4, 5 => 24
  | 4, 6 => 16
  | 4, 7 => 5
  | _, _ => 57

theorem avoiding_of_tri_cover (req : Request) (ends : List ℕ)
    (hr : P3_7_1.BankOK req.bank) (hsl : req.slope = 1)
    (hJ : req.shape.J < 131071 - 2753) (hU : req.shape.U < K1.p)
    (hres : 2 * req.reserve ≤ req.shape.B)
    (hw : Lower6960.HelperSource.WidthGuard req.bank 179643 2600 req.reserve)
    (hcov : Cover (Triangular req) 2753 2600 ends)
    {h : ℕ} (lo : 2600 ≤ h) (hi : h ≤ 2753)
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
  have hwide := Lower6960.HelperSource.width_at_height req.bank 179643 2600 h req.reserve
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
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (hi : h ≤ 2753)
    (sl : G.natDegree = 1) (ha : a ≤ jetDegree G) :
    a * 128318 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw := by
  have h1 := HelperWeightCap.weight_lower M irr.ne_zero (131071 - h) (by omega)
  rw [sl] at h1
  have hmono : 128318 * jetDegree G ≤ (131071 - h) * jetDegree G := Nat.mul_le_mul_right _ (by omega)
  have h2 : 128318 * a ≤ 128318 * jetDegree G := Nat.mul_le_mul_left _ ha
  have h3 : a * 128318 = 128318 * a := Nat.mul_comm _ _
  omega

private def req_0_2 : Request := ⟨helperBank 0, helperReserve 0, 2, 1, 256635, 36⟩
private theorem cov_0_2 : Cover (Triangular req_0_2) 2753 2600 [2609, 2641, 2744, 2753] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_0_3 : Request := ⟨helperBank 0, helperReserve 0, 3, 1, 384953, 33⟩
private theorem cov_0_3 : Cover (Triangular req_0_3) 2753 2600 [2625, 2709, 2753] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_0_4 : Request := ⟨helperBank 0, helperReserve 0, 4, 1, 513271, 28⟩
private theorem cov_0_4 : Cover (Triangular req_0_4) 2753 2600 [2612, 2654, 2753] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_0_5 : Request := ⟨helperBank 0, helperReserve 0, 5, 1, 641589, 22⟩
private theorem cov_0_5 : Cover (Triangular req_0_5) 2753 2600 [2611, 2650, 2753] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_0_6 : Request := ⟨helperBank 0, helperReserve 0, 6, 1, 769907, 14⟩
private theorem cov_0_6 : Cover (Triangular req_0_6) 2753 2600 [2611, 2650, 2753] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_0_7 : Request := ⟨helperBank 0, helperReserve 0, 7, 1, 898225, 4⟩
private theorem cov_0_7 : Cover (Triangular req_0_7) 2753 2600 [2615, 2667, 2753] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_1_2 : Request := ⟨helperBank 1, helperReserve 1, 2, 1, 256635, 37⟩
private theorem cov_1_2 : Cover (Triangular req_1_2) 2753 2600 [2618, 2677, 2753] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_1_3 : Request := ⟨helperBank 1, helperReserve 1, 3, 1, 384953, 33⟩
private theorem cov_1_3 : Cover (Triangular req_1_3) 2753 2600 [2612, 2652, 2753] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_1_4 : Request := ⟨helperBank 1, helperReserve 1, 4, 1, 513271, 28⟩
private theorem cov_1_4 : Cover (Triangular req_1_4) 2753 2600 [2605, 2623, 2679, 2753] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_1_5 : Request := ⟨helperBank 1, helperReserve 1, 5, 1, 641589, 22⟩
private theorem cov_1_5 : Cover (Triangular req_1_5) 2753 2600 [2609, 2640, 2736, 2753] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_1_6 : Request := ⟨helperBank 1, helperReserve 1, 6, 1, 769907, 14⟩
private theorem cov_1_6 : Cover (Triangular req_1_6) 2753 2600 [2616, 2668, 2753] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_1_7 : Request := ⟨helperBank 1, helperReserve 1, 7, 1, 898225, 3⟩
private theorem cov_1_7 : Cover (Triangular req_1_7) 2753 2600 [2610, 2644, 2750, 2753] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_2_2 : Request := ⟨helperBank 2, helperReserve 2, 2, 1, 256635, 38⟩
private theorem cov_2_2 : Cover (Triangular req_2_2) 2753 2600 [2626, 2706, 2753] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_2_3 : Request := ⟨helperBank 2, helperReserve 2, 3, 1, 384953, 34⟩
private theorem cov_2_3 : Cover (Triangular req_2_3) 2753 2600 [2621, 2686, 2753] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_2_4 : Request := ⟨helperBank 2, helperReserve 2, 4, 1, 513271, 29⟩
private theorem cov_2_4 : Cover (Triangular req_2_4) 2753 2600 [2614, 2658, 2753] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_2_5 : Request := ⟨helperBank 2, helperReserve 2, 5, 1, 641589, 23⟩
private theorem cov_2_5 : Cover (Triangular req_2_5) 2753 2600 [2617, 2670, 2753] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_2_6 : Request := ⟨helperBank 2, helperReserve 2, 6, 1, 769907, 14⟩
private theorem cov_2_6 : Cover (Triangular req_2_6) 2753 2600 [2606, 2627, 2689, 2753] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_2_7 : Request := ⟨helperBank 2, helperReserve 2, 7, 1, 898225, 3⟩
private theorem cov_2_7 : Cover (Triangular req_2_7) 2753 2600 [2603, 2615, 2650, 2753] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_3_2 : Request := ⟨helperBank 3, helperReserve 3, 2, 1, 256635, 38⟩
private theorem cov_3_2 : Cover (Triangular req_3_2) 2753 2600 [2611, 2644, 2735, 2753] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_3_3 : Request := ⟨helperBank 3, helperReserve 3, 3, 1, 384953, 34⟩
private theorem cov_3_3 : Cover (Triangular req_3_3) 2753 2600 [2609, 2636, 2710, 2753] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_3_4 : Request := ⟨helperBank 3, helperReserve 3, 4, 1, 513271, 29⟩
private theorem cov_3_4 : Cover (Triangular req_3_4) 2753 2600 [2605, 2622, 2669, 2753] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_3_5 : Request := ⟨helperBank 3, helperReserve 3, 5, 1, 641589, 23⟩
private theorem cov_3_5 : Cover (Triangular req_3_5) 2753 2600 [2612, 2648, 2747, 2753] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_3_6 : Request := ⟨helperBank 3, helperReserve 3, 6, 1, 769907, 14⟩
private theorem cov_3_6 : Cover (Triangular req_3_6) 2753 2600 [2607, 2629, 2689, 2753] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_3_7 : Request := ⟨helperBank 3, helperReserve 3, 7, 1, 898225, 3⟩
private theorem cov_3_7 : Cover (Triangular req_3_7) 2753 2600 [2608, 2632, 2698, 2753] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_4_2 : Request := ⟨helperBank 4, helperReserve 4, 2, 1, 256635, 39⟩
private theorem cov_4_2 : Cover (Triangular req_4_2) 2753 2600 [2613, 2650, 2748, 2753] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_4_3 : Request := ⟨helperBank 4, helperReserve 4, 3, 1, 384953, 35⟩
private theorem cov_4_3 : Cover (Triangular req_4_3) 2753 2600 [2611, 2642, 2724, 2753] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_4_4 : Request := ⟨helperBank 4, helperReserve 4, 4, 1, 513271, 30⟩
private theorem cov_4_4 : Cover (Triangular req_4_4) 2753 2600 [2607, 2628, 2683, 2753] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_4_5 : Request := ⟨helperBank 4, helperReserve 4, 5, 1, 641589, 24⟩
private theorem cov_4_5 : Cover (Triangular req_4_5) 2753 2600 [2611, 2643, 2727, 2753] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_4_6 : Request := ⟨helperBank 4, helperReserve 4, 6, 1, 769907, 16⟩
private theorem cov_4_6 : Cover (Triangular req_4_6) 2753 2600 [2617, 2665, 2753] := Opt6972FastCover.triangleCover (by decide +kernel)
private def req_4_7 : Request := ⟨helperBank 4, helperReserve 4, 7, 1, 898225, 5⟩
private theorem cov_4_7 : Cover (Triangular req_4_7) 2753 2600 [2613, 2650, 2748, 2753] := Opt6972FastCover.triangleCover (by decide +kernel)

theorem seed_lt_forbidCutoff (k : Fin 5) {h : ℕ} (lo : 2600 ≤ h) (hi : h ≤ 2753)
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
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_0_2 [2609, 2641, 2744, 2753] (helper_bank_ok 0) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_0_2; decide +kernel) cov_0_2 lo hi Crt word M irr (by omega) us (by change 2 ≤ _; omega) (raw_wt_ge (a := 2) M irr hi sl (by omega)) (by change 36 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_0_3 [2625, 2709, 2753] (helper_bank_ok 0) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_0_3; decide +kernel) cov_0_3 lo hi Crt word M irr (by omega) us (by change 3 ≤ _; omega) (raw_wt_ge (a := 3) M irr hi sl (by omega)) (by change 33 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_0_4 [2612, 2654, 2753] (helper_bank_ok 0) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_0_4; decide +kernel) cov_0_4 lo hi Crt word M irr (by omega) us (by change 4 ≤ _; omega) (raw_wt_ge (a := 4) M irr hi sl (by omega)) (by change 28 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_0_5 [2611, 2650, 2753] (helper_bank_ok 0) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_0_5; decide +kernel) cov_0_5 lo hi Crt word M irr (by omega) us (by change 5 ≤ _; omega) (raw_wt_ge (a := 5) M irr hi sl (by omega)) (by change 22 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_0_6 [2611, 2650, 2753] (helper_bank_ok 0) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_0_6; decide +kernel) cov_0_6 lo hi Crt word M irr (by omega) us (by change 6 ≤ _; omega) (raw_wt_ge (a := 6) M irr hi sl (by omega)) (by change 14 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_0_7 [2615, 2667, 2753] (helper_bank_ok 0) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_0_7; decide +kernel) cov_0_7 lo hi Crt word M irr (by omega) us (by change 7 ≤ _; omega) (raw_wt_ge (a := 7) M irr hi sl (by omega)) (by change 4 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_1_2 [2618, 2677, 2753] (helper_bank_ok 1) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_1_2; decide +kernel) cov_1_2 lo hi Crt word M irr (by omega) us (by change 2 ≤ _; omega) (raw_wt_ge (a := 2) M irr hi sl (by omega)) (by change 37 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_1_3 [2612, 2652, 2753] (helper_bank_ok 1) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_1_3; decide +kernel) cov_1_3 lo hi Crt word M irr (by omega) us (by change 3 ≤ _; omega) (raw_wt_ge (a := 3) M irr hi sl (by omega)) (by change 33 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_1_4 [2605, 2623, 2679, 2753] (helper_bank_ok 1) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_1_4; decide +kernel) cov_1_4 lo hi Crt word M irr (by omega) us (by change 4 ≤ _; omega) (raw_wt_ge (a := 4) M irr hi sl (by omega)) (by change 28 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_1_5 [2609, 2640, 2736, 2753] (helper_bank_ok 1) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_1_5; decide +kernel) cov_1_5 lo hi Crt word M irr (by omega) us (by change 5 ≤ _; omega) (raw_wt_ge (a := 5) M irr hi sl (by omega)) (by change 22 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_1_6 [2616, 2668, 2753] (helper_bank_ok 1) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_1_6; decide +kernel) cov_1_6 lo hi Crt word M irr (by omega) us (by change 6 ≤ _; omega) (raw_wt_ge (a := 6) M irr hi sl (by omega)) (by change 14 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_1_7 [2610, 2644, 2750, 2753] (helper_bank_ok 1) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_1_7; decide +kernel) cov_1_7 lo hi Crt word M irr (by omega) us (by change 7 ≤ _; omega) (raw_wt_ge (a := 7) M irr hi sl (by omega)) (by change 3 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_2_2 [2626, 2706, 2753] (helper_bank_ok 2) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_2_2; decide +kernel) cov_2_2 lo hi Crt word M irr (by omega) us (by change 2 ≤ _; omega) (raw_wt_ge (a := 2) M irr hi sl (by omega)) (by change 38 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_2_3 [2621, 2686, 2753] (helper_bank_ok 2) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_2_3; decide +kernel) cov_2_3 lo hi Crt word M irr (by omega) us (by change 3 ≤ _; omega) (raw_wt_ge (a := 3) M irr hi sl (by omega)) (by change 34 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_2_4 [2614, 2658, 2753] (helper_bank_ok 2) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_2_4; decide +kernel) cov_2_4 lo hi Crt word M irr (by omega) us (by change 4 ≤ _; omega) (raw_wt_ge (a := 4) M irr hi sl (by omega)) (by change 29 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_2_5 [2617, 2670, 2753] (helper_bank_ok 2) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_2_5; decide +kernel) cov_2_5 lo hi Crt word M irr (by omega) us (by change 5 ≤ _; omega) (raw_wt_ge (a := 5) M irr hi sl (by omega)) (by change 23 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_2_6 [2606, 2627, 2689, 2753] (helper_bank_ok 2) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_2_6; decide +kernel) cov_2_6 lo hi Crt word M irr (by omega) us (by change 6 ≤ _; omega) (raw_wt_ge (a := 6) M irr hi sl (by omega)) (by change 14 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_2_7 [2603, 2615, 2650, 2753] (helper_bank_ok 2) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_2_7; decide +kernel) cov_2_7 lo hi Crt word M irr (by omega) us (by change 7 ≤ _; omega) (raw_wt_ge (a := 7) M irr hi sl (by omega)) (by change 3 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_3_2 [2611, 2644, 2735, 2753] (helper_bank_ok 3) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_3_2; decide +kernel) cov_3_2 lo hi Crt word M irr (by omega) us (by change 2 ≤ _; omega) (raw_wt_ge (a := 2) M irr hi sl (by omega)) (by change 38 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_3_3 [2609, 2636, 2710, 2753] (helper_bank_ok 3) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_3_3; decide +kernel) cov_3_3 lo hi Crt word M irr (by omega) us (by change 3 ≤ _; omega) (raw_wt_ge (a := 3) M irr hi sl (by omega)) (by change 34 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_3_4 [2605, 2622, 2669, 2753] (helper_bank_ok 3) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_3_4; decide +kernel) cov_3_4 lo hi Crt word M irr (by omega) us (by change 4 ≤ _; omega) (raw_wt_ge (a := 4) M irr hi sl (by omega)) (by change 29 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_3_5 [2612, 2648, 2747, 2753] (helper_bank_ok 3) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_3_5; decide +kernel) cov_3_5 lo hi Crt word M irr (by omega) us (by change 5 ≤ _; omega) (raw_wt_ge (a := 5) M irr hi sl (by omega)) (by change 23 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_3_6 [2607, 2629, 2689, 2753] (helper_bank_ok 3) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_3_6; decide +kernel) cov_3_6 lo hi Crt word M irr (by omega) us (by change 6 ≤ _; omega) (raw_wt_ge (a := 6) M irr hi sl (by omega)) (by change 14 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_3_7 [2608, 2632, 2698, 2753] (helper_bank_ok 3) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_3_7; decide +kernel) cov_3_7 lo hi Crt word M irr (by omega) us (by change 7 ≤ _; omega) (raw_wt_ge (a := 7) M irr hi sl (by omega)) (by change 3 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_4_2 [2613, 2650, 2748, 2753] (helper_bank_ok 4) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_4_2; decide +kernel) cov_4_2 lo hi Crt word M irr (by omega) us (by change 2 ≤ _; omega) (raw_wt_ge (a := 2) M irr hi sl (by omega)) (by change 39 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_4_3 [2611, 2642, 2724, 2753] (helper_bank_ok 4) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_4_3; decide +kernel) cov_4_3 lo hi Crt word M irr (by omega) us (by change 3 ≤ _; omega) (raw_wt_ge (a := 3) M irr hi sl (by omega)) (by change 35 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_4_4 [2607, 2628, 2683, 2753] (helper_bank_ok 4) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_4_4; decide +kernel) cov_4_4 lo hi Crt word M irr (by omega) us (by change 4 ≤ _; omega) (raw_wt_ge (a := 4) M irr hi sl (by omega)) (by change 30 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_4_5 [2611, 2643, 2727, 2753] (helper_bank_ok 4) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_4_5; decide +kernel) cov_4_5 lo hi Crt word M irr (by omega) us (by change 5 ≤ _; omega) (raw_wt_ge (a := 5) M irr hi sl (by omega)) (by change 24 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_4_6 [2617, 2665, 2753] (helper_bank_ok 4) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_4_6; decide +kernel) cov_4_6 lo hi Crt word M irr (by omega) us (by change 6 ≤ _; omega) (raw_wt_ge (a := 6) M irr hi sl (by omega)) (by change 16 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))
  · obtain ⟨Q, hQ, hav⟩ := avoiding_of_tri_cover req_4_7 [2613, 2650, 2748, 2753] (helper_bank_ok 4) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_4_7; decide +kernel) cov_4_7 lo hi Crt word M irr (by omega) us (by change 7 ≤ _; omega) (raw_wt_ge (a := 7) M irr hi sl (by omega)) (by change 5 ≤ _; exact hge); exact False.elim (hav (hcom Q hQ))

end
end Koala6978.Band2581.HelperForbid

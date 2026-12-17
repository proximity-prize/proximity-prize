import ProximityPrize.SubmissionLower.Quota110
import ProximityPrize.SubmissionLower.Core115

set_option Elab.async false
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

namespace Koala6978.Band78A1.Helper5

noncomputable section
open Finset Polynomial
open K1_14 (Jet L)
open K1_14_1 (PoleData CRTLift)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (seedDegree jetDegree jetDegree_le)
open _root_.Lower6960 _root_.Research6969 Research6966
open Koala6978.ShaveS2Core (squareBox)
open Koala6978.RectHelper
  (rect_helper_avoids_of_virt_surplus rect_helper_not_two_of_virt_surplus
   rect_helper_nonzero_of_virt_surplus)

open K1_14_2_2_2_1 (jetDegree_mul seedDegree_mul)
open Research6969.PhysicalWindow (Request Cover)
theorem weight115 {h : ℕ} (hi : h ≤ 2703) {D : PoleData h} (Crt : CRTLift D)
    (word : K1.I → L) : Oct86.Quota115 245800 Crt word := by
  intro s W U m G com M
  exact (Oct86.Physical110.extra m com (by omega) M).1

theorem helper_rect_avoids (k : Fin 5) {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 2401 ≤ h) (hi : h ≤ 2703) (t : HelperTest) {G : Jet} (irr : Irreducible G)
    (seeded : UsesSeed G) (slope : t.slope ≤ G.natDegree) (seed : t.seed ≤ seedDegree G)
    (excess : G.natDegree + t.excess ≤ jetDegree G) :
    ∃ Q ∈ helperSub Crt word k, ¬ G ∣ Q :=
  by
  obtain ⟨x,y,xy,yu,hc,hm⟩ := mainOK k t lo hi
  have hd : 0 < t.slope := by cases t <;> decide
  obtain ⟨M⟩ := HelperPhysicalModel.exists_model Crt irr (hd.trans_le slope)
  have gj : t.slope + t.excess ≤ jetDegree G := (Nat.add_le_add_right slope _).trans excess
  have gw : 128367*(t.slope+t.excess) ≤ RawPhysicalDegree.weight (131071-h) (131071-h-1) M.raw := by
    have h1 := HelperWeightCap.weight_lower M irr.ne_zero (131071-h) (by omega)
    have h2 := Nat.mul_le_mul (show 128367 ≤ 131071-h-1 by omega) gj
    have h3 : (131071-h-1) * jetDegree G + jetDegree G = (131071-h) * jetDegree G := by
      rw [← Nat.succ_mul, show (131071-h-1).succ = 131071-h by omega]
    omega
  by_contra! common
  have hw : (mainReq k t).weight ≤ RawPhysicalDegree.weight (131071-h) (131071-h-1) M.raw := by
    cases t with
    | twoSlopes => exact (Oct86.Physical110.extra (helper_rect_nonzero k Crt word lo hi) ⟨irr,hd.trans_le slope,seeded,common⟩ (by omega) M).2 slope
    | jetBoundary => exact gw
  obtain ⟨P,hP,pne⟩ := Oct86.avoid_aux (mainReq k t) xy yu hc (helper_bank_ok k) (by cases t <;> fin_cases k <;> decide)
    lo hi (helper_width k lo (by omega)) hm Crt word M irr (hd.trans_le slope) seeded gj slope hw seed
  exact pne (common P hP)

private theorem shape_lower_bound {G : Jet} (nz : G ≠ 0) : G.natDegree ≤ jetDegree G := by
  have coeff : ((G.coeff G.natDegree).coeff G.leadingCoeff.natDegree) ≠ 0 := by
    rw [coeff_natDegree, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr nz)
  have cap := (jetDegree_le G _).1 le_rfl _ _ coeff
  omega

theorem helper_rect_common_caps (k : Fin 5) {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 2401 ≤ h) (hi : h ≤ 2703) {G : Jet} (irr : Irreducible G)
    (seeded : UsesSeed G) (slope : 0 < G.natDegree)
    (common : ∀ Q ∈ helperSub Crt word k, G ∣ Q) :
    G.natDegree = 1 ∧ 1 ≤ jetDegree G ∧ jetDegree G ≤ 7 ∧ 1 ≤ seedDegree G := by
  have sb : 1 ≤ seedDegree G := by
    obtain ⟨j, i, hs⟩ := seeded
    have ge := (K1_14_2_2_2_1.seedDegree_le G _).1 le_rfl j i
    omega
  have jb := shape_lower_bound irr.ne_zero
  have not_test (t : HelperTest) (a : t.slope ≤ G.natDegree)
      (b : t.seed ≤ seedDegree G) (c : G.natDegree + t.excess ≤ jetDegree G) : False := by
    obtain ⟨Q, hQ, avoid⟩ := helper_rect_avoids k Crt word lo hi t irr seeded a b c
    exact avoid (common Q hQ)
  have linear : G.natDegree = 1 := by
    by_contra! bad
    exact not_test .twoSlopes (by change 2 ≤ G.natDegree; omega) sb
      (by simpa [HelperTest.excess] using jb)
  refine ⟨linear, by omega, ?_, sb⟩
  by_contra! bad
  exact not_test .jetBoundary (by change 1 ≤ G.natDegree; omega) sb
    (by change G.natDegree + 7 ≤ jetDegree G; omega)

theorem helper_rect_not_two (k : Fin 5) {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 2401 ≤ h) (hi : h ≤ 2703) {G H : Jet} (g : Irreducible G) (i : Irreducible H)
    (cop : IsRelPrime G H) (gs : 0 < G.natDegree) (hs : 0 < H.natDegree)
    (gu : UsesSeed G) (hu : UsesSeed H)
    (allG : ∀ Q ∈ helperSub Crt word k, G ∣ Q)
    (allH : ∀ Q ∈ helperSub Crt word k, H ∣ Q) : False :=
  by
  have hp : 0 < h := by omega
  have hl : h ≤ 131070 := by omega
  have hU : (helperBank k).shape.U < K1.p := by fin_cases k <;> decide
  obtain ⟨x,y,xy,yu,hc,hm⟩ := mainOK k .twoSlopes lo hi
  have hw := helper_width k lo (hi.trans (by decide))
  have nz : 0 < (mainReq k .twoSlopes).top h := (Nat.zero_le _).trans_lt hw
  have hr := helper_bank_ok k
  obtain ⟨MG⟩ := HelperPhysicalModel.exists_model Crt g gs
  obtain ⟨MH⟩ := HelperPhysicalModel.exists_model Crt i hs
  have hjdG : G.natDegree ≤ jetDegree G := by
    have coef : (G.coeff G.natDegree).coeff G.leadingCoeff.natDegree ≠ 0 := by
      rw [coeff_natDegree, coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr g.ne_zero)
    have bound := (K1_14_2_2_2_1.jetDegree_le G _).1 le_rfl _ _ coef
    omega
  have hjdH : H.natDegree ≤ jetDegree H := by
    have coef : (H.coeff H.natDegree).coeff H.leadingCoeff.natDegree ≠ 0 := by
      rw [coeff_natDegree, coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr i.ne_zero)
    have bound := (K1_14_2_2_2_1.jetDegree_le H _).1 le_rfl _ _ coef
    omega
  have hsdG : 1 ≤ seedDegree G := by
    obtain ⟨j, i, hs'⟩ := gu
    have b := (K1_14_2_2_2_1.seedDegree_le G _).1 le_rfl j i
    omega
  have hwtGH : 380000 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) (MG.mul MH).raw := by
    change _ ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) (MG.raw * MH.raw)
    rw [RawPhysicalDegree.weight_product _ _ MG.primitive.ne_zero MH.primitive.ne_zero]
    have has := helper_rect_nonzero k Crt word lo hi
    have x := weight115 hi Crt word has ⟨g,gs,gu,allG⟩ MG
    have y := weight115 hi Crt word has ⟨i,hs,hu,allH⟩ MH
    omega
  have hdegGH : 2 + 0 ≤ jetDegree (G * H) := by
    rw [jetDegree_mul g.ne_zero i.ne_zero]; omega
  have hslGH : 2 ≤ (G * H).natDegree := by
    rw [natDegree_mul g.ne_zero i.ne_zero]; omega
  have hsdGH : 1 ≤ seedDegree (G * H) := by
    rw [seedDegree_mul g.ne_zero i.ne_zero]; omega
  apply Oct86.contradiction (mainReq k .twoSlopes) x y xy yu hp hl Crt word (MG.mul MH)
    (mul_ne_zero g.ne_zero i.ne_zero) hsdGH hdegGH hslGH
    hwtGH
    hr.moment.2 nz hw.le hr.nodes.le hr.moment.1 hm
  intro ax W hW P inside
  apply HelperPrefix.product_power cop
  · exact RectangularHelperShift.common_power hp hW Crt word (helperBank k).shape (Oct86.byAxis ax x y)
      g gs gu hU (fun _ mem => allG _ (Oct86.sub_axis Crt word ax xy hc mem)) P inside
  · exact RectangularHelperShift.common_power hp hW Crt word (helperBank k).shape (Oct86.byAxis ax x y)
      i hs hu hU (fun _ mem => allH _ (Oct86.sub_axis Crt word ax xy hc mem)) P inside
end
end Koala6978.Band78A1.Helper5

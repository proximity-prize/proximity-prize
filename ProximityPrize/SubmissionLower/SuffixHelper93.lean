/- Adapted for Koala6993 (A = 179506, window 2412..2669) from the 69.92
   middle-window suffix proof (Codex GPT-6 math/integration lanes) and
   gunjoh001's Apache-2.0 sources (8991a39f, d4cc60c3, e02d44a6, c11d6c77). -/
import ProximityPrize.SubmissionLower.GateMath93
import ProximityPrize.SubmissionLower.Band78A1_Helper5

/-!
The four moving-factor helper banks for agreement 179506. This ports the
source and common-factor argument from gunjoh001's Apache-2.0 submission
8991a39f-a753-47cb-aeb3-6ecbe7f1583e with revised seed and contact caps.
-/
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace Koala6978.Band78A1.SuffixHelper93

noncomputable section

open Finset Polynomial
open K1 (I p)
open K1_14 (L Jet shapeSum)
open K1_14_1 (PoleData CRTLift)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (jetDegree seedDegree jetDegree_le jetDegree_mul seedDegree_le seedDegree_mul)
open Lower6960.HelperSource (WidthGuard cutoffCount width_at_height)
open Research6966
open Research6969.PhysicalWindow (Request Cover covered)
open GateMath93 (Check93 cover93 request93)
open KoalaRect (rectEvaluated)
open Helper5 (HelperTest)

def seedCap (i : Fin 4) : ℕ :=
  ![24362, 27266, 33676, 60100] i

def reserve (i : Fin 4) : ℕ :=
  ![0,1,4,17] i

def halfWidth (i : Fin 4) : ℕ :=
  ![17226,19279,23812,42497] i

abbrev bank (i : Fin 4) : P1_7.Bank :=
  match i with
  | ⟨0, _⟩ => ⟨⟨463,644,141,24362⟩,3031000678400,4815978208⟩
  | ⟨1, _⟩ => ⟨⟨503,699,153,27266⟩,3879775764480,6675978363⟩
  | ⟨2, _⟩ => ⟨⟨653,907,199,33676⟩,8482507980800,18907987461⟩
  | _ => ⟨⟨1336,1857,407,60100⟩,72357474467840,330412882491⟩

abbrev cutoff (i : Fin 4) (h : ℕ) :=
  cutoffCount (bank i).shape 179506 h (reserve i) - 1

abbrev request (i : Fin 4) (test : HelperTest) : Request :=
  request93 (bank i) (reserve i) (test.slope + test.excess) test.slope test.seed

abbrev rowsAt {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : I → L) (i : Fin 4) :=
  rectEvaluated Crt word (bank i).shape (cutoff i h) (Oct86.auxBox (bank i).shape.U)

theorem bank_ok (i : Fin 4) : P3_7_1.BankOK (bank i) := by
  fin_cases i
  · exact Banks.bank_ok_fast 463 644 141 24362 3031000678400 4815978208
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · exact Banks.bank_ok_fast 503 699 153 27266 3879775764480 6675978363
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · exact Banks.bank_ok_fast 653 907 199 33676 8482507980800 18907987461
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · exact Banks.bank_ok_fast 1336 1857 407 60100 72357474467840 330412882491
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem legal_width (i : Fin 4) {h : ℕ} (lo : 2412 ≤ h) (hi : h ≤ 2669) :
    WidthGuard (bank i) 179506 h (reserve i) :=
  width_at_height (bank i) 179506 2412 h (reserve i) lo (by omega)
    (by fin_cases i <;> decide)
    (by fin_cases i <;> unfold WidthGuard <;> decide +kernel)

theorem mark_cutoff (i : Fin 4) {h : ℕ} (lo : 2412 ≤ h) (hi : h ≤ 2669) :
    cutoff i h + 2 * h * reserve i < (bank i).shape.m * 179506 :=
  Lower6960.FreeSource.buffered_fit (bank i) 179506 h (reserve i) (legal_width i lo hi)

private theorem height_margin (i : Fin 4) (test : HelperTest) {h : ℕ}
    (lo : 2412 ≤ h) (hi : h ≤ 2669) :
    GateMath93.Margin (request i test) (halfWidth i) (halfWidth i) h := by
  have step {ends : List ℕ}
      (cert : Cover (Check93 (request i test) (halfWidth i) (halfWidth i))
        2669 2412 ends) : GateMath93.Margin (request i test) (halfWidth i) (halfWidth i) h := by
    obtain ⟨a,b,ha,hb,ab,good⟩ := covered cert lo hi
    have narrow : (bank i).shape.J < 131071 - 2669 := by fin_cases i <;> decide
    exact GateMath93.positive (request i test) _ _ (by omega) ha hb
      (narrow.trans_le (Nat.sub_le_sub_left ab _))
      (by change 0 < test.slope; cases test <;> decide) good
  fin_cases i <;> cases test
  · exact step (ends := [2417, 2445, 2578, 2669]) (cover93 (by decide +kernel))
  · exact step (ends := [2596, 2669]) (cover93 (by decide +kernel))
  · exact step (ends := [2417, 2444, 2569, 2669]) (cover93 (by decide +kernel))
  · exact step (ends := [2591, 2669]) (cover93 (by decide +kernel))
  · exact step (ends := [2415, 2433, 2511, 2669]) (cover93 (by decide +kernel))
  · exact step (ends := [2581, 2669]) (cover93 (by decide +kernel))
  · exact step (ends := [2413, 2421, 2454, 2586, 2669]) (cover93 (by decide +kernel))
  · exact step (ends := [2560, 2669]) (cover93 (by decide +kernel))

private theorem axes (i : Fin 4) :
    halfWidth i ≤ (bank i).shape.U ∧ halfWidth i ≤ Oct86.side (bank i).shape.U := by
  fin_cases i <;> decide

private theorem slope_le_jet {G : Jet} (nz : G ≠ 0) : G.natDegree ≤ jetDegree G := by
  have c : ((G.coeff G.natDegree).coeff G.leadingCoeff.natDegree) ≠ 0 := by
    rw [coeff_natDegree, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr nz)
  have := (jetDegree_le G _).1 le_rfl _ _ c
  omega

theorem rows_nonzero (i : Fin 4) {h : ℕ} {D : PoleData h}
    (Crt : CRTLift D) (word : I → L) (lo : 2412 ≤ h) (hi : h ≤ 2669) :
    ∃ P ∈ rowsAt Crt word i, P ≠ 0 := by
  have margin := height_margin i .twoSlopes lo hi
  obtain ⟨P,mem,nz⟩ :=
    Oct86.exists_single_of_volume (bank i) (cutoffCount (bank i).shape 179506 h (reserve i))
      (halfWidth i) (halfWidth i) le_rfl (axes i).1 0 (by omega) (by omega)
      Crt word (bank_ok i) (legal_width i lo hi) ((Nat.le_add_right _ _).trans_lt margin)
  exact ⟨P, Oct86.sub_axis Crt word 0 le_rfl (axes i).2 mem, nz⟩

theorem rows_avoid (i : Fin 4) (test : HelperTest) {h : ℕ} {D : PoleData h}
    (Crt : CRTLift D) (word : I → L) (lo : 2412 ≤ h) (hi : h ≤ 2669)
    {G : Jet} (ir : Irreducible G) (uses : UsesSeed G)
    (slope : test.slope ≤ G.natDegree) (seeds : test.seed ≤ seedDegree G)
    (grade : test.slope + test.excess ≤ jetDegree G) :
    ∃ P ∈ rowsAt Crt word i, ¬ G ∣ P := by
  have hp : 0 < h := by omega
  have sl : 0 < G.natDegree := (by cases test <;> decide : 0 < test.slope).trans_le slope
  obtain ⟨M⟩ := HelperPhysicalModel.exists_model Crt ir sl
  have w := HelperWeightCap.weight_lower M ir.ne_zero (131071-h) (by omega)
  have wd : 128401 * (test.slope + test.excess) ≤
      RawPhysicalDegree.weight (131071-h) (131071-h-1) M.raw := by
    have j := slope_le_jet ir.ne_zero
    have ge := Nat.mul_le_mul_right (jetDegree G) (by omega : 128402 ≤ 131071 - h)
    exact (Nat.mul_le_mul_left 128401 grade).trans (by omega)
  have fit := legal_width i lo hi
  have nz : 0 < cutoffCount (bank i).shape 179506 h (reserve i) := (Nat.zero_le _).trans_lt fit
  have small : (bank i).shape.U < p := by fin_cases i <;> decide
  have margin := height_margin i test lo hi
  by_contra! all
  apply GateMath93.contradiction (request i test) (halfWidth i) (halfWidth i)
    le_rfl (axes i).1 hp (by omega) Crt word M ir.ne_zero seeds grade slope wd
    (bank_ok i).moment.2 nz fit.le (bank_ok i).nodes.le (bank_ok i).moment.1 margin
  intro axis W hW
  exact RectangularHelperShift.common_power hp hW Crt word (bank i).shape
    (Oct86.byAxis axis (halfWidth i) (halfWidth i)) ir sl uses small
    (fun P mem => all P (Oct86.sub_axis Crt word axis le_rfl (axes i).2 mem))

theorem common_caps (i : Fin 4) {h : ℕ} {D : PoleData h}
    (Crt : CRTLift D) (word : I → L) (lo : 2412 ≤ h) (hi : h ≤ 2669)
    {G : Jet} (ir : Irreducible G) (uses : UsesSeed G) (slope : 0 < G.natDegree)
    (common : ∀ P ∈ rowsAt Crt word i, G ∣ P) :
    G.natDegree = 1 ∧ 1 ≤ jetDegree G ∧ jetDegree G ≤ 7 ∧ 1 ≤ seedDegree G := by
  have seed : 1 ≤ seedDegree G := by
    obtain ⟨j,k,nonzero⟩ := uses
    have := (seedDegree_le G _).1 le_rfl j k
    omega
  have order := slope_le_jet ir.ne_zero
  have linear : G.natDegree = 1 := by
    by_contra! bad
    obtain ⟨P,mem,avoid⟩ := rows_avoid i .twoSlopes Crt word lo hi ir uses
      (by change 2 ≤ G.natDegree; omega) seed (by change 2 ≤ jetDegree G; omega)
    exact avoid (common P mem)
  refine ⟨linear, by omega, ?_, seed⟩
  by_contra! bad
  obtain ⟨P,mem,avoid⟩ := rows_avoid i .jetBoundary Crt word lo hi ir uses
    (by change 1 ≤ G.natDegree; omega) seed (by change 8 ≤ jetDegree G; omega)
  exact avoid (common P mem)

theorem not_two (k : Fin 4) {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 2412 ≤ h) (hi : h ≤ 2669) {G H : Jet} (g : Irreducible G) (i : Irreducible H)
    (cop : IsRelPrime G H) (gs : 0 < G.natDegree) (hs : 0 < H.natDegree)
    (gu : UsesSeed G) (hu : UsesSeed H)
    (allG : ∀ Q ∈ rowsAt Crt word k, G ∣ Q)
    (allH : ∀ Q ∈ rowsAt Crt word k, H ∣ Q) : False := by
  have hp : 0 < h := by omega
  have hl : h ≤ 131070 := by omega
  have hU : (bank k).shape.U < K1.p := by fin_cases k <;> decide
  let x := halfWidth k
  let y := halfWidth k
  have xy : x ≤ y := le_rfl
  have yu : y ≤ (bank k).shape.U := (axes k).1
  have hc : y ≤ Oct86.side (bank k).shape.U := (axes k).2
  have hm := height_margin k .twoSlopes lo hi
  have hw := legal_width k lo hi
  have nz : 0 < cutoffCount (bank k).shape 179506 h (reserve k) := (Nat.zero_le _).trans_lt hw
  have hr := bank_ok k
  obtain ⟨MG⟩ := HelperPhysicalModel.exists_model Crt g gs
  obtain ⟨MH⟩ := HelperPhysicalModel.exists_model Crt i hs
  have hjdG := slope_le_jet g.ne_zero
  have hjdH := slope_le_jet i.ne_zero
  have hsdG : 1 ≤ seedDegree G := by
    obtain ⟨j, i, hs'⟩ := gu
    have b := (K1_14_2_2_2_1.seedDegree_le G _).1 le_rfl j i
    omega
  have hw1 : 1 ≤ 131071 - h := by omega
  have hwt1 (F : Jet) (hFnz : F ≠ 0) (hFsl : 0 < F.natDegree) (hFjd : F.natDegree ≤ jetDegree F)
      (MF : HelperPhysicalModel.Model Crt F) :
      131071 - h - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) MF.raw := by
    have h1 := HelperWeightCap.weight_lower MF hFnz (131071 - h) (by omega)
    have h2 : (131071 - h - 1) * 1 ≤ (131071 - h - 1) * F.natDegree := Nat.mul_le_mul_left _ hFsl
    have h3 : (131071 - h - 1) * F.natDegree + F.natDegree = (131071 - h) * F.natDegree := by
      zify [hw1]; ring
    have h4 : (131071 - h) * F.natDegree ≤ (131071 - h) * jetDegree F := Nat.mul_le_mul_left _ hFjd
    omega
  have hwtGH : 2 * (131071 - h - 1) ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) (MG.mul MH).raw := by
    change _ ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) (MG.raw * MH.raw)
    rw [RawPhysicalDegree.weight_product _ _ MG.primitive.ne_zero MH.primitive.ne_zero]
    have hG := hwt1 G g.ne_zero gs hjdG MG
    have hH := hwt1 H i.ne_zero hs hjdH MH
    omega
  have hdegGH : 2 + 0 ≤ jetDegree (G * H) := by
    rw [jetDegree_mul g.ne_zero i.ne_zero]; omega
  have hslGH : 2 ≤ (G * H).natDegree := by
    rw [natDegree_mul g.ne_zero i.ne_zero]; omega
  have hsdGH : 1 ≤ seedDegree (G * H) := by
    rw [seedDegree_mul g.ne_zero i.ne_zero]; omega
  have weight : 128401 * (2 + 0) ≤
      RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) (MG.mul MH).raw := by
    have hw := Nat.mul_le_mul_left 2 (show 128401 ≤ 131071 - h - 1 by omega)
    omega
  apply GateMath93.contradiction (request k .twoSlopes) x y xy yu hp hl Crt word (MG.mul MH)
    (mul_ne_zero g.ne_zero i.ne_zero) hsdGH hdegGH hslGH weight
    hr.moment.2 nz hw.le hr.nodes.le hr.moment.1 hm
  intro ax W hW P inside
  apply Lower6960.HelperPrefix.product_power cop
  · exact RectangularHelperShift.common_power hp hW Crt word (bank k).shape (Oct86.byAxis ax x y)
      g gs gu hU (fun _ mem => allG _ (Oct86.sub_axis Crt word ax xy hc mem)) P inside
  · exact RectangularHelperShift.common_power hp hW Crt word (bank k).shape (Oct86.byAxis ax x y)
      i hs hu hU (fun _ mem => allH _ (Oct86.sub_axis Crt word ax xy hc mem)) P inside

#print axioms common_caps
#print axioms not_two

end
end Koala6978.Band78A1.SuffixHelper93

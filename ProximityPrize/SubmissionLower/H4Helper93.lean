/- Adapted for Koala6993 (A = 179506, window 2412..2669) from the 69.92
   middle-window suffix proof (Codex GPT-6 math/integration lanes) and
   gunjoh001's Apache-2.0 sources (8991a39f, d4cc60c3, e02d44a6, c11d6c77). -/
import ProximityPrize.SubmissionLower.GateMath93
import ProximityPrize.SubmissionLower.Band78A1_Helper5

/- Axis 1 is always the short side. No assumption on which axis occurs
   in a common factor. Based on WideHelper6990 and gunjoh001 8991a39f
   Apache-2.0. We debit the full residual seed support at every order. -/
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false

namespace Koala6978.Band78A1.H4Helper93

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

abbrev bank : P1_7.Bank := ⟨⟨3673,5107,1120,190000⟩,1501272122589184,18855441222971⟩
abbrev cutoff (h:ℕ) := cutoffCount bank.shape 179506 h 58 - 1
abbrev box := Oct86.byAxis 1 67984 144957
abbrev rowsAt {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : I → L) :=
  rectEvaluated Crt word bank.shape (cutoff h) box
abbrev request (test:HelperTest) : Request :=
  request93 bank 58 (test.slope + test.excess) test.slope 0

theorem bank_ok : P3_7_1.BankOK bank :=
  Banks.bank_ok_fast 3673 5107 1120 190000 1501272122589184 18855441222971
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem legal_width {h:ℕ} (lo:2412≤h) (hi:h≤2669) : WidthGuard bank 179506 h 58 :=
  width_at_height bank 179506 2412 h 58 lo (by omega) (by decide) (by unfold WidthGuard;decide +kernel)
theorem mark_cutoff {h:ℕ} (lo:2412≤h) (hi:h≤2669) :
    cutoff h + 2*h*58 < bank.shape.m*179506 :=
  Lower6960.FreeSource.buffered_fit bank 179506 h 58 (legal_width lo hi)

private theorem height_margin (test : HelperTest) {h : ℕ}
    (lo : 2412 ≤ h) (hi : h ≤ 2669) :
    GateMath93.Margin (request test) 67984 144957 h := by
  have step {ends : List ℕ}
      (cert : Cover (Check93 (request test) 67984 144957) 2669 2412 ends) :
      GateMath93.Margin (request test) 67984 144957 h := by
    obtain ⟨a,b,ha,hb,ab,good⟩ := covered cert lo hi
    have narrow : bank.shape.J < 131071 - 2669 := by decide
    exact GateMath93.positive (request test) _ _ (by omega) ha hb
      (narrow.trans_le (Nat.sub_le_sub_left ab _))
      (by change 0 < test.slope; cases test <;> decide) good
  cases test
  · exact step (ends := [2433, 2517, 2669]) (cover93 (by decide +kernel))
  · exact step (ends := [2573, 2669]) (cover93 (by decide +kernel))

private theorem slope_le_jet {G : Jet} (nz : G ≠ 0) : G.natDegree ≤ jetDegree G := by
  have c : ((G.coeff G.natDegree).coeff G.leadingCoeff.natDegree) ≠ 0 := by
    rw [coeff_natDegree, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr nz)
  have := (jetDegree_le G _).1 le_rfl _ _ c
  omega

theorem rows_nonzero {h : ℕ} {D : PoleData h}
    (Crt : CRTLift D) (word : I → L) (lo : 2412 ≤ h) (hi : h ≤ 2669) :
    ∃ P ∈ rowsAt Crt word, P ≠ 0 :=
  Oct86.exists_single_of_volume bank (cutoffCount bank.shape 179506 h 58)
    67984 144957 (by decide) (by decide) 1 (by omega) (by omega)
    Crt word bank_ok (legal_width lo hi)
    ((Nat.le_add_right _ _).trans_lt (height_margin .twoSlopes lo hi))

theorem rows_avoid (test : HelperTest) {h : ℕ} {D : PoleData h}
    (Crt : CRTLift D) (word : I → L) (lo : 2412 ≤ h) (hi : h ≤ 2669)
    {G : Jet} (ir : Irreducible G) (uses : UsesSeed G)
    (slope : test.slope ≤ G.natDegree) (seeds : test.seed ≤ seedDegree G)
    (grade : test.slope + test.excess ≤ jetDegree G) :
    ∃ P ∈ rowsAt Crt word, ¬ G ∣ P := by
  have hp : 0 < h := by omega
  have sl : 0 < G.natDegree := (by cases test <;> decide : 0 < test.slope).trans_le slope
  obtain ⟨M⟩ := HelperPhysicalModel.exists_model Crt ir sl
  have w := HelperWeightCap.weight_lower M ir.ne_zero (131071-h) (by omega)
  have wd : 128401 * (test.slope + test.excess) ≤
      RawPhysicalDegree.weight (131071-h) (131071-h-1) M.raw := by
    have j := slope_le_jet ir.ne_zero
    have ge := Nat.mul_le_mul_right (jetDegree G) (by omega : 128402 ≤ 131071 - h)
    exact (Nat.mul_le_mul_left 128401 grade).trans (by omega)
  have fit := legal_width lo hi
  have nz : 0 < cutoffCount bank.shape 179506 h 58 := (Nat.zero_le _).trans_lt fit
  have small : bank.shape.U < p := by decide
  have margin := height_margin test lo hi
  by_contra! all
  apply GateMath93.fixedOrientation 1 (request test) rfl 67984 144957 (by decide) (by change 144957 ≤ 190000;decide)
    hp (by omega) Crt word M ir.ne_zero (Nat.zero_le _) grade slope wd
    bank_ok.moment.2 nz fit.le bank_ok.nodes.le bank_ok.moment.1 margin
  intro W hW
  exact RectangularHelperShift.common_power hp hW Crt word bank.shape box ir sl uses small all

theorem common_caps {h : ℕ} {D : PoleData h}
    (Crt : CRTLift D) (word : I → L) (lo : 2412 ≤ h) (hi : h ≤ 2669)
    {G : Jet} (ir : Irreducible G) (uses : UsesSeed G) (slope : 0 < G.natDegree)
    (common : ∀ P ∈ rowsAt Crt word, G ∣ P) :
    G.natDegree = 1 ∧ 1 ≤ jetDegree G ∧ jetDegree G ≤ 7 ∧ 1 ≤ seedDegree G := by
  have seed : 1 ≤ seedDegree G := by
    obtain ⟨j,k,nonzero⟩ := uses
    have := (seedDegree_le G _).1 le_rfl j k
    omega
  have order := slope_le_jet ir.ne_zero
  have linear : G.natDegree = 1 := by
    by_contra! bad
    obtain ⟨P,mem,avoid⟩ := rows_avoid .twoSlopes Crt word lo hi ir uses
      (by change 2 ≤ G.natDegree; omega) seed (by change 2 ≤ jetDegree G; omega)
    exact avoid (common P mem)
  refine ⟨linear, by omega, ?_, seed⟩
  by_contra! bad
  obtain ⟨P,mem,avoid⟩ := rows_avoid .jetBoundary Crt word lo hi ir uses
    (by change 1 ≤ G.natDegree; omega) seed (by change 8 ≤ jetDegree G; omega)
  exact avoid (common P mem)

theorem not_two {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 2412 ≤ h) (hi : h ≤ 2669) {G H : Jet} (g : Irreducible G) (i : Irreducible H)
    (cop : IsRelPrime G H) (gs : 0 < G.natDegree) (hs : 0 < H.natDegree)
    (gu : UsesSeed G) (hu : UsesSeed H)
    (allG : ∀ Q ∈ rowsAt Crt word, G ∣ Q)
    (allH : ∀ Q ∈ rowsAt Crt word, H ∣ Q) : False := by
  have hp : 0 < h := by omega
  have hl : h ≤ 131070 := by omega
  have hU : bank.shape.U < K1.p := by decide
  have hm := height_margin .twoSlopes lo hi
  have hw := legal_width lo hi
  have nz : 0 < cutoffCount bank.shape 179506 h 58 := (Nat.zero_le _).trans_lt hw
  have hr := bank_ok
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
  apply GateMath93.fixedOrientation 1 (request .twoSlopes) rfl 67984 144957 (by decide) (by decide)
    hp hl Crt word (MG.mul MH) (mul_ne_zero g.ne_zero i.ne_zero) (Nat.zero_le _) hdegGH hslGH weight
    hr.moment.2 nz hw.le hr.nodes.le hr.moment.1 hm
  intro W hW P inside
  apply Lower6960.HelperPrefix.product_power cop
  · exact RectangularHelperShift.common_power hp hW Crt word bank.shape box g gs gu hU allG P inside
  · exact RectangularHelperShift.common_power hp hW Crt word bank.shape box i hs hu hU allH P inside

#print axioms common_caps
#print axioms not_two

end
end Koala6978.Band78A1.H4Helper93

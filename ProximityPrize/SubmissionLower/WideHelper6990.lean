import ProximityPrize.SubmissionLower.Avoid6990
import ProximityPrize.SubmissionLower.Band78A1_Helper5

/-!
The five moving-factor helper banks for agreement 179526. This ports the
source and common-factor argument from gunjoh001's Apache-2.0 submission
8991a39f-a753-47cb-aeb3-6ecbe7f1583e with revised seed and contact caps.
-/
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace Koala6978.Band78A1.WideHelper6990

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
open Gate6990 (Check90 cover90 request90)
open KoalaRect (rectEvaluated)
open Helper5 (HelperTest)

def seedCap (i : Fin 5) : ℕ :=
  ![20734, 23096, 28660, 64272, 154348] i

def reserve (i : Fin 5) : ℕ :=
  ![0, 1, 4, 20, 61] i

def halfWidth (i : Fin 5) : ℕ :=
  ![14661, 16331, 20265, 45447, 81298] i

abbrev bank (i : Fin 5) : P1_7.Bank :=
  match i with
  | ⟨0, _⟩ => ⟨⟨463,644,141,20734⟩,3031000678400,4815978208⟩
  | ⟨1, _⟩ => ⟨⟨503,699,153,23096⟩,3879775764480,6675978363⟩
  | ⟨2, _⟩ => ⟨⟨653,907,199,28660⟩,8482507980800,18907987461⟩
  | ⟨3, _⟩ => ⟨⟨1336,1857,407,64272⟩,72357474467840,330412882491⟩
  | _ => ⟨⟨3673,5105,1121,154348⟩,1502290947604480,18844768728588⟩

abbrev cutoff (i : Fin 5) (h : ℕ) :=
  cutoffCount (bank i).shape 179526 h (reserve i) - 1

abbrev request (i : Fin 5) (test : HelperTest) : Request :=
  request90 (bank i) (reserve i) (test.slope + test.excess) test.slope test.seed

abbrev rowsAt {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : I → L) (i : Fin 5) :=
  rectEvaluated Crt word (bank i).shape (cutoff i h) (Oct86.auxBox (bank i).shape.U)

theorem bank_ok (i : Fin 5) : P3_7_1.BankOK (bank i) := by
  fin_cases i
  · exact Banks.bank_ok_fast 463 644 141 20734 3031000678400 4815978208
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · exact Banks.bank_ok_fast 503 699 153 23096 3879775764480 6675978363
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · exact Banks.bank_ok_fast 653 907 199 28660 8482507980800 18907987461
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · exact Banks.bank_ok_fast 1336 1857 407 64272 72357474467840 330412882491
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · exact Banks.bank_ok_fast 3673 5105 1121 154348 1502290947604480 18844768728588
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem legal_width (i : Fin 5) {h : ℕ} (lo : 2390 ≤ h) (hi : h ≤ 2619) :
    WidthGuard (bank i) 179526 h (reserve i) :=
  width_at_height (bank i) 179526 2390 h (reserve i) lo (by omega)
    (by fin_cases i <;> decide)
    (by fin_cases i <;> unfold WidthGuard <;> decide +kernel)

theorem mark_cutoff (i : Fin 5) {h : ℕ} (lo : 2390 ≤ h) (hi : h ≤ 2619) :
    cutoff i h + 2 * h * reserve i < (bank i).shape.m * 179526 :=
  Lower6960.FreeSource.buffered_fit (bank i) 179526 h (reserve i) (legal_width i lo hi)

private theorem height_margin (i : Fin 5) (test : HelperTest) {h : ℕ}
    (lo : 2390 ≤ h) (hi : h ≤ 2619) :
    Gate6990.Margin (request i test) (halfWidth i) (halfWidth i) h := by
  have step {ends : List ℕ}
      (cert : Cover (Check90 (request i test) (halfWidth i) (halfWidth i))
        2619 2390 ends) : Gate6990.Margin (request i test) (halfWidth i) (halfWidth i) h := by
    obtain ⟨a,b,ha,hb,ab,good⟩ := covered cert lo hi
    have narrow : (bank i).shape.J < 131071 - 2619 := by fin_cases i <;> decide
    exact Gate6990.positive (request i test) _ _ (by omega) ha hb
      (narrow.trans_le (Nat.sub_le_sub_left ab _))
      (by change 0 < test.slope; cases test <;> decide) good
  fin_cases i <;> cases test
  · exact step (ends := [2390,2391,2392,2393,2396,2408,2450,2570,2619]) (cover90 (by decide +kernel))
  · exact step (ends := [2390,2391,2392,2393,2396,2408,2450,2570,2619]) (cover90 (by decide +kernel))
  · exact step (ends := [2390,2391,2392,2393,2396,2408,2450,2570,2619]) (cover90 (by decide +kernel))
  · exact step (ends := [2390,2391,2392,2393,2396,2408,2450,2570,2619]) (cover90 (by decide +kernel))
  · exact step (ends := [2390,2391,2392,2393,2396,2408,2450,2570,2619]) (cover90 (by decide +kernel))
  · exact step (ends := [2390,2391,2392,2393,2396,2408,2450,2570,2619]) (cover90 (by decide +kernel))
  · exact step (ends := [2390,2391,2392,2393,2396,2408,2450,2570,2619]) (cover90 (by decide +kernel))
  · exact step (ends := [2390,2391,2392,2393,2396,2408,2450,2570,2619]) (cover90 (by decide +kernel))
  · exact step (ends := [2390,2391,2392,2393,2396,2408,2450,2570,2619]) (cover90 (by decide +kernel))
  · exact step (ends := [2390,2391,2392,2393,2396,2408,2450,2570,2619]) (cover90 (by decide +kernel))

private theorem axes (i : Fin 5) :
    halfWidth i ≤ (bank i).shape.U ∧ halfWidth i ≤ Oct86.side (bank i).shape.U := by
  fin_cases i <;> decide

private theorem slope_le_jet {G : Jet} (nz : G ≠ 0) : G.natDegree ≤ jetDegree G := by
  have c : ((G.coeff G.natDegree).coeff G.leadingCoeff.natDegree) ≠ 0 := by
    rw [coeff_natDegree, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr nz)
  have := (jetDegree_le G _).1 le_rfl _ _ c
  omega

theorem rows_nonzero (i : Fin 5) {h : ℕ} {D : PoleData h}
    (Crt : CRTLift D) (word : I → L) (lo : 2390 ≤ h) (hi : h ≤ 2619) :
    ∃ P ∈ rowsAt Crt word i, P ≠ 0 := by
  have margin := height_margin i .twoSlopes lo hi
  obtain ⟨P,mem,nz⟩ :=
    Oct86.exists_single_of_volume (bank i) (cutoffCount (bank i).shape 179526 h (reserve i))
      (halfWidth i) (halfWidth i) le_rfl (axes i).1 0 (by omega) (by omega)
      Crt word (bank_ok i) (legal_width i lo hi) ((Nat.le_add_right _ _).trans_lt margin)
  exact ⟨P, Oct86.sub_axis Crt word 0 le_rfl (axes i).2 mem, nz⟩

theorem rows_avoid (i : Fin 5) (test : HelperTest) {h : ℕ} {D : PoleData h}
    (Crt : CRTLift D) (word : I → L) (lo : 2390 ≤ h) (hi : h ≤ 2619)
    {G : Jet} (ir : Irreducible G) (uses : UsesSeed G)
    (slope : test.slope ≤ G.natDegree) (seeds : test.seed ≤ seedDegree G)
    (grade : test.slope + test.excess ≤ jetDegree G) :
    ∃ P ∈ rowsAt Crt word i, ¬ G ∣ P := by
  have hp : 0 < h := by omega
  have sl : 0 < G.natDegree := (by cases test <;> decide : 0 < test.slope).trans_le slope
  obtain ⟨M⟩ := HelperPhysicalModel.exists_model Crt ir sl
  have w := HelperWeightCap.weight_lower M ir.ne_zero (131071-h) (by omega)
  have wd : 128451 * (test.slope + test.excess) ≤
      RawPhysicalDegree.weight (131071-h) (131071-h-1) M.raw := by
    have j := slope_le_jet ir.ne_zero
    have ge := Nat.mul_le_mul_right (jetDegree G) (by omega : 128452 ≤ 131071 - h)
    exact (Nat.mul_le_mul_left 128451 grade).trans (by omega)
  have fit := legal_width i lo hi
  have nz : 0 < cutoffCount (bank i).shape 179526 h (reserve i) := (Nat.zero_le _).trans_lt fit
  have small : (bank i).shape.U < p := by fin_cases i <;> decide
  have margin := height_margin i test lo hi
  by_contra! all
  apply Gate6990.contradiction (request i test) (halfWidth i) (halfWidth i)
    le_rfl (axes i).1 hp (by omega) Crt word M ir.ne_zero seeds grade slope wd
    (bank_ok i).moment.2 nz fit.le (bank_ok i).nodes.le (bank_ok i).moment.1 margin
  intro axis W hW
  exact RectangularHelperShift.common_power hp hW Crt word (bank i).shape
    (Oct86.byAxis axis (halfWidth i) (halfWidth i)) ir sl uses small
    (fun P mem => all P (Oct86.sub_axis Crt word axis le_rfl (axes i).2 mem))

theorem common_caps (i : Fin 5) {h : ℕ} {D : PoleData h}
    (Crt : CRTLift D) (word : I → L) (lo : 2390 ≤ h) (hi : h ≤ 2619)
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

theorem not_two (k : Fin 5) {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 2390 ≤ h) (hi : h ≤ 2619) {G H : Jet} (g : Irreducible G) (i : Irreducible H)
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
  have nz : 0 < cutoffCount (bank k).shape 179526 h (reserve k) := (Nat.zero_le _).trans_lt hw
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
  have weight : 128451 * (2 + 0) ≤
      RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) (MG.mul MH).raw := by
    have hw := Nat.mul_le_mul_left 2 (show 128451 ≤ 131071 - h - 1 by omega)
    omega
  apply Gate6990.contradiction (request k .twoSlopes) x y xy yu hp hl Crt word (MG.mul MH)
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
end Koala6978.Band78A1.WideHelper6990

import ProximityPrize.SubmissionLower.Asymmetric7029
import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7000.MiddleBanks

open Polynomial Finset
open K1 (I K)
open K1_14 (L liftPoly)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL)
open Koala6971.Order2 (Source2 physical2 sourceHasse2 evalAt2)
open Koala7000.TriNodeRank (TriRectAmbient triLayerCount triLayerIndex triCount triDegreeSum triIndexSum
  triLayerRank triRank triLayerFast triRankFast triRank_eq_fast)
open Koala7000.Plucker (cCount rCount uCount gradeU gradeNum gradeG pluckerU pluckerG
  triSum cCountNat rCountNat uCountNat gradeUNat gradeNumNat gradeGNat pluckerUNat pluckerGNat
  cCount_eq_nat rCount_eq_nat pluckerU_eq_nat pluckerG_eq_nat greedyFill greedyFillGo
  TriWeightedAmbient singleBlockPoleSliceSpace triWeightedAmbient_le_rect
  exists_one_pole_donor exists_two_pole_donor evalAt2_zero_of_one_pole evalAt2_zero_of_two_pole
  postgraph2 postgraph2_ne_zero exists_rectangular_donor evalAt2_zero_of_rectangular)
open scoped Polynomial BigOperators

private def skewMargin (r : BankRow) (M m h : ℕ) : ℤ :=
  (M + 1 : ℤ) * (r.A + 1 : ℤ) *
        ((r.S : ℤ) * T7000 * triCount r.D r.w r.t r.u - ((b7000 + h : ℕ) : ℤ) * triDegreeSum r.D r.w r.t r.u +
        triIndexSum r.D r.w r.t r.u - (n7000 : ℤ) * triRank r.S r.D r.w r.t r.u) +
      (r.A + 1 : ℤ) * (h : ℤ) * ((M + 1 : ℤ) * pluckerU r.D r.w r.t r.u (r.D + r.w) m - pluckerG r.D r.w r.t r.u (r.D + r.w) m) +
      (M + 1 : ℤ) * (h : ℤ) * ((r.A + 1 : ℤ) * pluckerU r.D r.w r.t r.u (r.D + r.w) r.g - pluckerG r.D r.w r.t r.u (r.D + r.w) r.g)

private lemma skewCheck_implies {lo hi M m h : ℕ} {r : BankRow}
    (hok : skewCheck lo hi M m r = true) (hlo : lo ≤ h) (hhi : h ≤ hi) :
    M < K1.p ∧
    0 < r.S * T7000 + 2 * h * (r.D + r.w) ∧
    r.S * T7000 + 2 * h * (r.D + r.w) < K1.p ∧ 0 < skewMargin r M m h := by
  unfold skewCheck at hok
  simp only [skewFromVals, Bool.and_eq_true, Nat.ble_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨hD, hf⟩, hg⟩, hA⟩, hWlo⟩, hWhi⟩, hSloN⟩, hShiN⟩
  have hstats := triStatsFast_eq r.D r.w r.t r.u
  have hrank := triRankFastB_eq r.S r.D r.w r.t r.u
  have hug := pluckerUGFast_eq r.D r.w r.t r.u (r.D + r.w) m (by omega) hf
  have hvg := pluckerUGFast_eq r.D r.w r.t r.u (r.D + r.w) r.g (by omega) hg
  rw [hstats, hrank, hug, hvg] at hSloN hShiN
  have endpoint (x : ℕ)
      (hx : (M + 1) * (r.A + 1) * ((b7000 + x) * triDegreeSum r.D r.w r.t r.u +
          n7000 * triRank r.S r.D r.w r.t r.u) +
        (r.A + 1) * x * pluckerG r.D r.w r.t r.u (r.D + r.w) m +
        (M + 1) * x * pluckerG r.D r.w r.t r.u (r.D + r.w) r.g + 1 ≤
        (M + 1) * (r.A + 1) * (r.S * T7000 * triCount r.D r.w r.t r.u +
          triIndexSum r.D r.w r.t r.u + x * (pluckerU r.D r.w r.t r.u (r.D + r.w) m +
          pluckerU r.D r.w r.t r.u (r.D + r.w) r.g))) :
      0 < skewMargin r M m x := by
    have hc := Int.ofNat_le.mpr hx
    unfold skewMargin
    push_cast at hc ⊢
    linarith only [hc]
  have hp : K1.p = p7000 := rfl
  refine ⟨by omega, ?_, ?_, ?_⟩
  · have hm : 2 * lo * (r.D + r.w) ≤ 2 * h * (r.D + r.w) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hlo)
    omega
  · have hm : 2 * h * (r.D + r.w) ≤ 2 * hi * (r.D + r.w) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hhi)
    omega
  · have ha := endpoint lo hSloN
    have hb := endpoint hi hShiN
    by_cases htop : h = hi
    · rwa [htop]
    have heq : ((hi : ℤ) - lo) * skewMargin r M m h =
        ((hi : ℤ) - h) * skewMargin r M m lo + ((h : ℤ) - lo) * skewMargin r M m hi := by
      unfold skewMargin
      push_cast
      ring
    apply pos_of_mul_pos_right _ (by omega : (0 : ℤ) ≤ (hi : ℤ) - lo)
    rw [heq]
    exact add_pos_of_pos_of_nonneg (mul_pos (by omega) ha) (mul_nonneg (by omega) hb.le)

theorem all_rect_end7045 {u del} (M : P1.ModelAt 35211 u del) {Γ : Finset K}
    (F : P1.FamilyAt 179002 M Γ) (hlo_int : 122 ≤ M.overhead) (hhi_int : M.overhead ≤ 3439)
    {lo hi m A : ℕ} {r : BankRow} (hw_lo : lo ≤ M.overhead.toNat)
    (hw_hi : M.overhead.toNat ≤ hi) (hr : skewCheck lo hi A m r = true) :
    ∃ P : Source2, P ≠ 0 ∧
      P ∈ TriWeightedAmbient r.D r.w r.t r.u A r.A (b7000 + M.overhead.toNat)
        (r.S * T7000 + 2 * M.overhead.toNat * (r.D + r.w)) ∧
      (∀ γ ∈ Γ, ∀ i ≤ m, ∀ j ≤ r.g,
        evalAt2 (sourceHasse2 1 j (sourceHasse2 0 i P)) (M.label γ) (F.scalar γ) = 0) := by
  classical
  set h := M.overhead.toNat
  have hh_pos : 0 < h := by omega
  have hh_lt : h < K1.p := by change h < 2130706433; omega
  obtain ⟨Dpole, ⟨Crt⟩, hnode, hres⟩ := Lower6960.Far7000PoleChart.of_family M F
  let wordL : I → L := fun i => algebraMap K L (M.word i)
  have hdeg_mark : ∀ γ ∈ Γ, (liftPoly (F.scalar γ)).natDegree ≤ b7000 + h := by
    intro γ hγ
    have hm := (F.mark γ hγ).scalar_degree
    rw [liftPoly, Polynomial.natDegree_map]
    rcases hm with h0 | hle
    · simp [h0]
    · have hk_val : (P1.k : ℤ) - 1 = (b7000 : ℤ) := by decide
      omega
  have hhits_mark : ∀ γ (hγ : γ ∈ Γ), ∀ j ∈ (F.mark γ hγ).bad.support,
      (liftPoly (F.scalar γ)).eval (nodeL j) = wordL j := by
    intro γ hγ j hj
    dsimp only [liftPoly, nodeL, wordL]
    rw [Polynomial.eval_map_apply, (F.mark γ hγ).scalar_hits j hj]
  obtain ⟨hA, hWpos, _, hsur⟩ := skewCheck_implies hr hw_lo hw_hi
  have hcard : n7000 = Fintype.card I := ProximityPrize.Benchmark.IRSProfile.card_index.symm
  unfold skewMargin at hsur
  rw [hcard] at hsur
  obtain ⟨P, hPne, hPamb, hPphys, hPpole0, hPpole1⟩ :=
    exists_rectangular_donor hh_pos hh_lt Dpole Crt wordL r.S T7000 (b7000 + h) r.D r.w r.t r.u m r.g A r.A hsur
  refine ⟨P, hPne, hPamb, ?_⟩
  intro γ hγ r0 hr0 r1 hr1
  exact evalAt2_zero_of_rectangular Crt wordL (by omega) hWpos hnode hPamb hPphys hPpole0 hPpole1
    (M.label γ) (F.scalar γ) (hres γ hγ) (hdeg_mark γ hγ)
    (F.mark γ hγ).bad.support (F.mark γ hγ).bad.agreement (hhits_mark γ hγ) r0 r1 hr0 hr1

end Koala7000.MiddleBanks

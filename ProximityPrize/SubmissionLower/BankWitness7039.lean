import ProximityPrize.SubmissionLower.SliceDonor7049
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

noncomputable section


def Tested {u del} (M : P1.ModelAt 35289 u del) {Γ : Finset K}
    (F : P1.FamilyAt 178963 M Γ) (W : WindowCert) : Prop :=
  ∀ (m : ℕ) (r : BankRow), skewCheck W.lo W.hi 25000 m r →
    ∃ P : Source2, P ≠ 0 ∧
      P ∈ TriWeightedAmbient r.D r.w r.t r.u 25000 r.A (b7000 + M.overhead.toNat)
        (r.S * T7000 + 2 * M.overhead.toNat * (r.D + r.w)) ∧
      (∀ γ ∈ Γ, ∀ i ≤ m, ∀ j ≤ r.g,
        evalAt2 (sourceHasse2 1 j (sourceHasse2 0 i P)) (M.label γ) (F.scalar γ) = 0)

structure MiddleBanksData {u del} (M : P1.ModelAt 35289 u del) {Γ : Finset K}
    (F : P1.FamilyAt 178963 M Γ) (W : WindowCert) where
  hlo : W.lo ≤ M.overhead.toNat
  hhi : M.overhead.toNat ≤ W.hi
  Dpole : PoleData M.overhead.toNat
  Crt : CRTLift Dpole
  hnode : ∀ j i, (Dpole.block j).eval (nodeL i) ≠ 0
  hres : ∀ γ ∈ Γ, MarkResidues Dpole (M.label γ) (F.scalar γ)
  /-- One-pole rows with a common starting polynomial. -/
  P1 : Fin 10 → Source2
  P1_ne : ∀ idx, P1 idx ≠ 0
  P1_post_ne : ∀ idx, postgraph2 (P1 idx) ≠ 0
  P1_amb : ∀ idx,
    let r := W.ones idx
    P1 idx ∈ TriWeightedAmbient r.D r.w r.t r.u r.A 0 (b7000 + M.overhead.toNat)
      (r.S * T7000 + M.overhead.toNat * (r.D + r.w))
  P1_phys : ∀ idx,
    let r := W.ones idx
    P1 idx ∈ physical2 (fun i => algebraMap K L (M.word i)) r.S
  P1_pole : ∀ idx,
    let r := W.ones idx
    P1 idx ∈ singleBlockPoleSliceSpace Crt 0 (r.D + r.w) r.g
  P1_zero : ∀ idx (γ : K), γ ∈ Γ → ∀ s ≤ (W.ones idx).g,
    evalAt2 (sourceHasse2 0 s (P1 idx)) (M.label γ) (F.scalar γ) = 0
  /-- Cheap 2-pole isolator `H0` (`g0 = 1`). -/
  H0 : Source2
  H0_ne : H0 ≠ 0
  H0_post_ne : postgraph2 H0 ≠ 0
  H0_amb :
    let r := W.h0
    H0 ∈ TriWeightedAmbient r.D r.w r.t r.u r.A r.A (b7000 + M.overhead.toNat)
      (r.S * T7000 + 2 * M.overhead.toNat * (r.D + r.w))
  H0_phys : H0 ∈ physical2 (fun i => algebraMap K L (M.word i)) W.h0.S
  H0_pole0 : H0 ∈ singleBlockPoleSliceSpace Crt 0 (W.h0.D + W.h0.w) W.h0.g
  H0_pole1 : H0 ∈ singleBlockPoleSliceSpace Crt 1 (W.h0.D + W.h0.w) W.h0.g
  H0_zero : ∀ γ ∈ Γ, ∀ r0 ≤ W.h0.g, ∀ r1 ≤ W.h0.g,
    evalAt2 (sourceHasse2 1 r1 (sourceHasse2 0 r0 H0)) (M.label γ) (F.scalar γ) = 0
  tests : Tested M F W

theorem middle_banks_of_checks (W : WindowCert)
    (win_ok : windowCheck W)
    {u del} (M : P1.ModelAt 35289 u del) {Γ : Finset K} (F : P1.FamilyAt 178963 M Γ)
    (hlo_int : 391 ≤ M.overhead) (hhi_int : M.overhead ≤ 3509)
    (hw_lo : W.lo ≤ M.overhead.toNat) (hw_hi : M.overhead.toNat ≤ W.hi) :
    Nonempty (MiddleBanksData M F W) := by
  classical
  set h := M.overhead.toNat
  have hh_lo : 391 ≤ h := by omega
  have hh_hi : h ≤ 3509 := by omega
  obtain ⟨hW_pos, _, hW_lt, hOnes_ok, hH0_ok⟩ := win_ok
  have hh_pos : 0 < h := by omega
  have hh_lt : h < K1.p := by change h < p7000; omega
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
  -- Construct all 10 one-pole donors
  have hex1 : ∀ idx : Fin 10,
      let r := W.ones idx
      ∃ P : Source2, P ≠ 0 ∧ postgraph2 P ≠ 0 ∧
        P ∈ TriWeightedAmbient r.D r.w r.t r.u r.A 0 (b7000 + h) (r.S * T7000 + h * (r.D + r.w)) ∧
        P ∈ physical2 wordL r.S ∧
        P ∈ singleBlockPoleSliceSpace Crt 0 (r.D + r.w) r.g ∧
        (∀ γ ∈ Γ, ∀ s ≤ r.g, evalAt2 (sourceHasse2 0 s P) (M.label γ) (F.scalar γ) = 0) := by
    intro idx
    set r := W.ones idx
    obtain ⟨hA, hWpos, _, hsur⟩ := rowCheck_implies (hOnes_ok idx) hw_lo hw_hi
    simp only [Nat.cast_one, one_mul] at hsur hWpos
    obtain ⟨P, hPne, hPamb, hPphys, hPpole⟩ :=
      Koala7000.Plucker.Sliced.one hh_pos hh_lt Dpole Crt wordL r.S T7000 (b7000 + h) r.D r.w r.t r.u r.g r.A hsur
    refine ⟨P, hPne, postgraph2_ne_zero hA hPne (triWeightedAmbient_le_rect _ _ _ _ _ _ _ _ hPamb),
      hPamb, hPphys, hPpole, ?_⟩
    intro γ hγ s hs
    exact evalAt2_zero_of_one_pole Crt wordL (by omega) hWpos (hnode 0) hPamb hPphys hPpole
      (M.label γ) (F.scalar γ) (hres γ hγ) (hdeg_mark γ hγ)
      (F.mark γ hγ).bad.support (F.mark γ hγ).bad.agreement (hhits_mark γ hγ) s hs
  choose P1 hP1 using hex1
  -- Construct 2-pole isolator `H0`
  have hexH0 :
      let r := W.h0
      ∃ P : Source2, P ≠ 0 ∧ postgraph2 P ≠ 0 ∧
        P ∈ TriWeightedAmbient r.D r.w r.t r.u r.A r.A (b7000 + h) (r.S * T7000 + 2 * h * (r.D + r.w)) ∧
        P ∈ physical2 wordL r.S ∧
        P ∈ singleBlockPoleSliceSpace Crt 0 (r.D + r.w) r.g ∧
        P ∈ singleBlockPoleSliceSpace Crt 1 (r.D + r.w) r.g ∧
        (∀ γ ∈ Γ, ∀ r0 ≤ r.g, ∀ r1 ≤ r.g,
          evalAt2 (sourceHasse2 1 r1 (sourceHasse2 0 r0 P)) (M.label γ) (F.scalar γ) = 0) := by
    set r := W.h0
    obtain ⟨hA, hWpos, _, hsur⟩ := rowCheck_implies hH0_ok hw_lo hw_hi
    obtain ⟨P, hPne, hPamb, hPphys, hPpole0, hPpole1⟩ :=
      Koala7000.Plucker.Sliced.two hh_pos hh_lt Dpole Crt wordL r.S T7000 (b7000 + h) r.D r.w r.t r.u
        r.g r.g r.A r.A (by
          have hp : (0 : ℤ) < r.A + 1 := by positivity
          have hz := mul_pos hp hsur
          push_cast at hz ⊢
          linarith only [hz])
    refine ⟨P, hPne, postgraph2_ne_zero hA hPne (triWeightedAmbient_le_rect _ _ _ _ _ _ _ _ hPamb),
      hPamb, hPphys, hPpole0, hPpole1, ?_⟩
    intro γ hγ r0 hr0 r1 hr1
    exact evalAt2_zero_of_two_pole Crt wordL (by omega) hWpos hnode hPamb hPphys hPpole0 hPpole1
      (M.label γ) (F.scalar γ) (hres γ hγ) (hdeg_mark γ hγ)
      (F.mark γ hγ).bad.support (F.mark γ hγ).bad.agreement (hhits_mark γ hγ) r0 r1 hr0 hr1
  obtain ⟨H0, hH0_ne, hH0_post, hH0_amb, hH0_phys, hH0_p0, hH0_p1, hH0_z⟩ := hexH0
  have ht : Tested M F W := by
    intro m r hr
    obtain ⟨hA, hWpos, _, hsur⟩ := skewCheck_implies hr hw_lo hw_hi
    obtain ⟨P, hPne, hPamb, hPphys, hPpole0, hPpole1⟩ :=
      Koala7000.Plucker.Sliced.two hh_pos hh_lt Dpole Crt wordL r.S T7000 (b7000 + h) r.D r.w r.t r.u m r.g 25000 r.A hsur
    refine ⟨P, hPne, hPamb, ?_⟩
    intro γ hγ r0 hr0 r1 hr1
    exact evalAt2_zero_of_rectangular Crt wordL (by omega) hWpos hnode hPamb hPphys hPpole0 hPpole1
      (M.label γ) (F.scalar γ) (hres γ hγ) (hdeg_mark γ hγ)
      (F.mark γ hγ).bad.support (F.mark γ hγ).bad.agreement (hhits_mark γ hγ) r0 r1 hr0 hr1
  exact ⟨⟨hw_lo, hw_hi, Dpole, Crt, hnode, hres,
    P1, fun i => (hP1 i).1, fun i => (hP1 i).2.1, fun i => (hP1 i).2.2.1,
    fun i => (hP1 i).2.2.2.1, fun i => (hP1 i).2.2.2.2.1, fun i => (hP1 i).2.2.2.2.2,
    H0, hH0_ne, hH0_post, hH0_amb, hH0_phys, hH0_p0, hH0_p1, hH0_z,
    ht⟩⟩

end
end Koala7000.MiddleBanks

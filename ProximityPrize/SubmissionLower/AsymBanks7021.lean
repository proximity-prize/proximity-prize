import ProximityPrize.SubmissionLower.AsymBudget7021
import ProximityPrize.SubmissionLower.MiddleBanks7000
import ProximityPrize.SubmissionLower.AsymPlucker7021

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false

namespace Koala7000.MiddleBanks
noncomputable section

open Polynomial Finset
open K1 (I K)
open K1_14 (L liftPoly)
open K1_14_1 (nodeL)
open Koala6971.Order2 (Source2 sourceHasse2 evalAt2)
open Koala7000.Plucker (TriWeightedAmbient exists_asym_pole_donor evalAt2_zero_of_asym_pole)

theorem asym_banks_7021 {u del} (M : P1.ModelAt 34785 u del) {Γ : Finset K}
    (F : P1.FamilyAt 179215 M Γ) (banks : MiddleBanksData M F) :
    let q := qRow21 (win banks.wIdx).hi
    ∃ Q : Source2, Q ≠ 0 ∧
      Q ∈ TriWeightedAmbient q.D q.w q.t q.u 60000 q.A (b7000 + M.overhead.toNat)
        (q.S * T7000 + 2 * M.overhead.toNat * (q.D + q.w)) ∧
      ∀ γ ∈ Γ, ∀ r0 ≤ q.u, ∀ r1 ≤ q.g,
        evalAt2 (sourceHasse2 1 r1 (sourceHasse2 0 r0 Q)) (M.label γ) (F.scalar γ) = 0 := by
  classical
  set h := M.overhead.toNat
  let q := qRow21 (win banks.wIdx).hi
  have ⟨hh_pos, hWpos, hsur⟩ := budget21 banks.wIdx banks.hlo banks.hhi
  have hh_lt : h < K1.p := by
    have hx : ∀ j, (win j).hi ≤ 3600 := by intro j; fin_cases j <;> decide
    exact lt_of_le_of_lt (banks.hhi.trans (hx banks.wIdx)) (by decide)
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
  obtain ⟨Q, hne, hamb, hphys, hp0, hp1⟩ :=
    exists_asym_pole_donor hh_pos hh_lt banks.Dpole banks.Crt wordL q.S T7000 (b7000 + h)
      q.D q.w q.t q.u q.u q.g 60000 q.A hsur
  refine ⟨Q, hne, hamb, ?_⟩
  intro γ hγ r0 hr0 r1 hr1
  exact evalAt2_zero_of_asym_pole banks.Crt wordL (by unfold b7000; omega)
    hWpos banks.hnode hamb hphys hp0 hp1 (M.label γ) (F.scalar γ)
    (banks.hres γ hγ) (hdeg_mark γ hγ) (F.mark γ hγ).bad.support
    (F.mark γ hγ).bad.agreement (hhits_mark γ hγ) r0 r1 hr0 hr1
theorem early_banks_7022 {u del} (M : P1.ModelAt 34785 u del) {Γ : Finset K}
    (F : P1.FamilyAt 179215 M Γ) (banks : MiddleBanksData M F) :
    let q := eRow22 (win banks.wIdx).hi
    ∃ Q : Source2, Q ≠ 0 ∧
      Q ∈ TriWeightedAmbient q.D q.w q.t q.u 60000 q.A (b7000 + M.overhead.toNat)
        (q.S * T7000 + 2 * M.overhead.toNat * (q.D + q.w)) ∧
      ∀ γ ∈ Γ, ∀ r0 ≤ eOrder22 (win banks.wIdx).hi, ∀ r1 ≤ q.g,
        evalAt2 (sourceHasse2 1 r1 (sourceHasse2 0 r0 Q)) (M.label γ) (F.scalar γ) = 0 := by
  classical
  set h := M.overhead.toNat
  let q := eRow22 (win banks.wIdx).hi
  have ⟨hh_pos, hWpos, hsur⟩ := budgetE22 banks.wIdx banks.hlo banks.hhi
  have hh_lt : h < K1.p := by
    have hx : ∀ j, (win j).hi ≤ 3600 := by intro j; fin_cases j <;> decide
    exact lt_of_le_of_lt (banks.hhi.trans (hx banks.wIdx)) (by decide)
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
  obtain ⟨Q, hne, hamb, hphys, hp0, hp1⟩ :=
    exists_asym_pole_donor hh_pos hh_lt banks.Dpole banks.Crt wordL q.S T7000 (b7000 + h)
      q.D q.w q.t q.u (eOrder22 (win banks.wIdx).hi) q.g 60000 q.A hsur
  refine ⟨Q, hne, hamb, ?_⟩
  intro γ hγ r0 hr0 r1 hr1
  exact evalAt2_zero_of_asym_pole banks.Crt wordL (by unfold b7000; omega)
    hWpos banks.hnode hamb hphys hp0 hp1 (M.label γ) (F.scalar γ)
    (banks.hres γ hγ) (hdeg_mark γ hγ) (F.mark γ hγ).bad.support
    (F.mark γ hγ).bad.agreement (hhits_mark γ hγ) r0 r1 hr0 hr1

end
end Koala7000.MiddleBanks

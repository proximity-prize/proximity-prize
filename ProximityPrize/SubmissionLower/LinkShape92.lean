import ProximityPrize.SubmissionLower.LinkedEscape92

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false

namespace Koala6992.LinkShape

noncomputable section

open Finset Polynomial
open K1 (I K p)
open K1_14 (L FX Equation Jet atX liftPoly jetAt triangle)
open K1_14_1 (PoleData CRTLift nodeL)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Koala6971.Order2
open Koala6971.Order2.Seal83
open ProximityPrize.SubmissionLower.PeelRankLB (peelLB)
open Research6966.NonlinearMarkRows (evaluate)
open Research6969
open scoped Polynomial BigOperators Differential

attribute [local instance] Research6966.GenericPhysicalCentre.physical
  Research6966.GenericPhysicalCentre.seeds

private def sumRange (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumRange f n + f n

private theorem sumRange_eq (f : ℕ → ℕ) (n : ℕ) :
    sumRange f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumRange, ih, sum_range_succ]

private def slotMoment (f : ℕ → ℕ → ℕ) : ℕ :=
  sumRange (fun q => sumRange (fun r => slotCount2 q r * f q r) (min 23 (2 * q) + 1)) 86

private theorem slotMoment_eq (f : ℕ → ℕ → ℕ) :
    slotMoment f = ∑ q ∈ range 86, ∑ r ∈ range (min 23 (2 * q) + 1), slotCount2 q r * f q r := by
  unfold slotMoment
  rw [sumRange_eq]
  exact sum_congr rfl fun q _ => sumRange_eq _ _

private theorem slots : Koala6971.Order2.Seal83.sumSlots2 85 23 = 11622 := by
  calc
    _ = slotMoment (fun _ _ => 1) := by
      rw [slotMoment_eq, Koala6971.Order2.Seal83.sumSlots2]
      simp only [mul_one]
    _ = _ := by decide +kernel

private theorem index : Koala6971.Order2.Seal83.sumOrd2 85 23 = 172224 := by
  calc
    _ = slotMoment (fun _ r => r) := (slotMoment_eq _).symm
    _ = _ := by decide +kernel

private theorem degree : Koala6971.Order2.Seal83.sumDeg2 85 23 = 558740 := by
  calc
    _ = slotMoment (fun q _ => q) := (slotMoment_eq _).symm
    _ = _ := by decide +kernel

private theorem shell : extra91 85 23 = 962 := by
  calc
    _ = slotMoment (fun q r => r + 7 - (85 + 23 - q)) := (slotMoment_eq _).symm
    _ = _ := by decide +kernel

private theorem pole : moment89 85 23 = 22031467 := by
  calc
    _ = slotMoment (fun q r => (85 + 23 - q - (r + 7)) * (85 - q)) := (slotMoment_eq _).symm
    _ = _ := by decide +kernel

private theorem avoidance : Koala6971.Order2.Seal83.sumJetBC2 85 23 = 129610 := by
  rw [Koala6971.Order2.Seal83.sumJetBC2_eq_formula]
  have eq : Koala6971.Order2.Seal83.sumJetBC2Formula 85 23 =
      sumRange (fun q => sumRange (fun e2 =>
        sumRange (fun e1 => e1 + e2) (min (q - e2) (23 - 2 * e2) + 1)) (min q 11 + 1)) 86 := by
    rw [sumRange_eq]
    unfold Koala6971.Order2.Seal83.sumJetBC2Formula
    apply sum_congr rfl
    intro q _
    rw [sumRange_eq]
    apply sum_congr rfl
    intro e2 _
    rw [sumRange_eq]
  rw [eq]
  decide +kernel

private theorem jets : peelLB 2 62 85 23 = 214968 := by
  rw [Koala6974.Order2Peel.peelLB_2_eq_fast]
  decide +kernel

private theorem raw_width {h : ℕ} (lo : 2659 ≤ h) : rawWidthCond2 h 85 23 11129371 := by
  intro q hq r _
  have limit : q * (131071 - h) ≤ 85 * (131071 - 2659) :=
    Nat.mul_le_mul hq (by omega)
  omega

private theorem balance {h raw : ℕ} (lo : 2659 ≤ h) (hi : h ≤ 3062)
    (volume : raw + (131071 - h) * 558740 = 11129372 * 11622 + 172224) :
    262144 * (623169 * 214968) +
      2 * h * (623169 * 962 + 1070 * 22031467) + 3 * h * 625521 * 129610 < 623169 * raw := by
  omega

theorem explicit_escape {h : ℕ} (lo : 2659 ≤ h) (hi : h ≤ 3062)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L) (G : Jet) (nonzero : jacDet G ≠ 0) :
    ∃ k < 62 * 179506, ∃ Q ∈ complete2 Crt word 62 85 23 1117 k,
      substEval2 G (centerEval2 Q) ≠ 0 := by
  have width := raw_width lo
  have volume := Koala6971.Order2.Seal83.rawSlotVolume2_eq width
  rw [degree, slots, index] at volume
  have receipt := balance lo hi volume
  refine LinkedEscape.escape (W := 11129371) (x := 1069) (by omega)
    (by change h < 2130706433; omega) (by omega) (by decide) (by omega) (by decide) width ?_ Crt word G nonzero
  rw [show Fintype.card I = 262144 from Fintype.card_fin (2 ^ 18), jets, shell, pole, avoidance]
  change 262144 * (623169 * 214968) +
    2 * h * (623169 * 962 + 1070 * 22031467) + 3 * h * 625521 * 129610 <
      623169 * rawSlotVolume2 h 85 23 11129371
  exact receipt

private theorem balance_late {h raw : ℕ} (lo : 2680 ≤ h) (hi : h ≤ 3062)
    (volume : raw + (131071 - h) * 558740 = 11129372 * 11622 + 172224) :
    262144 * (623169 * 214968) +
      2 * h * (623169 * 962 + 1070 * 22031467) + 3 * h * 625521 * 129610 < 623169 * raw := by
  omega

theorem explicit_escape_late {h : ℕ} (lo : 2680 ≤ h) (hi : h ≤ 3062)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L) (G : Jet) (nonzero : jacDet G ≠ 0) :
    ∃ k < 62 * 179506, ∃ Q ∈ complete2 Crt word 62 85 23 1117 k,
      substEval2 G (centerEval2 Q) ≠ 0 := by
  have width := raw_width (show 2659 ≤ h by omega)
  have volume := Koala6971.Order2.Seal83.rawSlotVolume2_eq width
  rw [degree, slots, index] at volume
  have receipt := balance_late lo hi volume
  refine LinkedEscape.escape (W := 11129371) (x := 1069) (by omega)
    (by change h < 2130706433; omega) (by omega) (by decide) (by omega) (by decide) width ?_ Crt word G nonzero
  rw [show Fintype.card I = 262144 from Fintype.card_fin (2 ^ 18), jets, shell, pole, avoidance]
  change 262144 * (623169 * 214968) +
    2 * h * (623169 * 962 + 1070 * 22031467) + 3 * h * 625521 * 129610 <
      623169 * rawSlotVolume2 h 85 23 11129371
  exact receipt

private theorem equation_with_seed {H U : ℕ} {u del} {M : P1.ModelAt H u del} {Γ : Finset K}
    (F : P1.FamilyAt 179506 M Γ)
    {G : Jet} {a s : ℕ} (ha : 2 ≤ a) (slope : G.natDegree = 1)
    (grade : jetDegree G ≤ a) (seed : seedDegree G ≤ s)
    (escape : ∀ {D : PoleData M.overhead.toNat} (Crt : CRTLift D) (word : I → L),
      ∃ k < 62 * 179506, ∃ Q ∈ complete2 Crt word 62 85 23 U k,
        substEval2 G (centerEval2 Q) ≠ 0) :
    ∃ E : Equation, E ≠ 0 ∧ E.natDegree ≤ 85 + 34 * (a - 1) ∧
      (∀ i, (E.coeff i).totalDegree ≤ U + 34 * s) ∧
      ∀ γ ∈ Γ, jetAt G (M.label γ) (F.scalar γ) = 0 →
        evaluate (NativeSurfaceCount.label (M.label γ)) (atX (F.scalar γ)) E = 0 := by
  obtain ⟨D, ⟨Crt⟩, nodes, residues⟩ := Lower6960.Far6978PoleChart.of_family M F
  let word : I → L := fun i => algebraMap K L (M.word i)
  obtain ⟨w, hw, Q, hQ, escaped⟩ := escape Crt word
  obtain ⟨E, hn, hd, hs, onMark⟩ :=
    LinkedEscape.terminal_projection Crt word nodes ha slope grade seed hw hQ escaped
  refine ⟨E, hn, hd, hs, ?_⟩
  intro γ hγ root
  have marked := F.mark γ hγ
  have deg : (F.scalar γ).natDegree ≤ 131071 + M.overhead.toNat := by
    rcases marked.scalar_degree with zero | bound
    · simp [zero]
    · change ((F.scalar γ).natDegree : ℤ) ≤ (131072 : ℤ) - 1 + M.overhead at bound
      omega
  refine onMark (M.label γ) (F.scalar γ) (residues γ hγ)
    (Polynomial.natDegree_map_le.trans deg) marked.bad.support marked.bad.agreement ?_ root
  intro i hi'
  dsimp only [liftPoly, nodeL, word]
  rw [Polynomial.eval_map_apply, marked.scalar_hits i hi']

theorem equation_of_family {H : ℕ} {u del} {M : P1.ModelAt H u del} {Γ : Finset K}
    (F : P1.FamilyAt 179506 M Γ)
    (lo : 2659 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 3062)
    {G : Jet} {a s : ℕ} (ha : 2 ≤ a) (slope : G.natDegree = 1)
    (grade : jetDegree G ≤ a) (seed : seedDegree G ≤ s) (nonzero : jacDet G ≠ 0) :
    ∃ E : Equation, E ≠ 0 ∧ E.natDegree ≤ 85 + 34 * (a - 1) ∧
      (∀ i, (E.coeff i).totalDegree ≤ 1117 + 34 * s) ∧
      ∀ γ ∈ Γ, jetAt G (M.label γ) (F.scalar γ) = 0 →
        evaluate (NativeSurfaceCount.label (M.label γ)) (atX (F.scalar γ)) E = 0 :=
  equation_with_seed F ha slope grade seed fun Crt word => explicit_escape lo hi Crt word G nonzero

theorem equation_of_family_late {H : ℕ} {u del} {M : P1.ModelAt H u del} {Γ : Finset K}
    (F : P1.FamilyAt 179506 M Γ)
    (lo : 2680 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 3062)
    {G : Jet} {a s : ℕ} (ha : 2 ≤ a) (slope : G.natDegree = 1)
    (grade : jetDegree G ≤ a) (seed : seedDegree G ≤ s) (nonzero : jacDet G ≠ 0) :
    ∃ E : Equation, E ≠ 0 ∧ E.natDegree ≤ 85 + 34 * (a - 1) ∧
      (∀ i, (E.coeff i).totalDegree ≤ 1117 + 34 * s) ∧
      ∀ γ ∈ Γ, jetAt G (M.label γ) (F.scalar γ) = 0 →
        evaluate (NativeSurfaceCount.label (M.label γ)) (atX (F.scalar γ)) E = 0 :=
  equation_with_seed F ha slope grade seed fun Crt word => explicit_escape_late lo hi Crt word G nonzero

end

#print axioms explicit_escape
#print axioms equation_of_family
#print axioms explicit_escape_late
#print axioms equation_of_family_late

end Koala6992.LinkShape

import ProximityPrize.SubmissionLower.Leaf6990
/- Adapted from gunjoh001 8991a39f Leaf86Volume and Band2429, Apache-2.0. -/

set_option Elab.async false
set_option autoImplicit false

namespace Koala6978.Band2429.BankNumbers
theorem choose_axis_rectangle6990 {R : Type*} [CommSemiring R] (S : MvPolynomial (Fin 2) R)
    {seed : ℕ} (lower : (seed+1)/2 ≤ S.degreeOf 0 ∨ (seed+1)/2 ≤ S.degreeOf 1) (long short : ℕ) :
    ∃ u w : Fin 2 → ℕ, u 0 + u 1 = long + short ∧
      rectArea u = (long + 1) * (short + 1) ∧ (∀ i, w i ≤ S.degreeOf i) ∧
      rectSlots u w = rectSlots (side long short) (side 0 ((seed + 1) / 2)) := by
  have one : (1 : Fin 2) ≠ 0 := by decide
  rcases lower with left | right
  · refine ⟨side short long, side ((seed + 1) / 2) 0, ?_, ?_, ?_, ?_⟩
    · simp [side, one, Nat.add_comm]
    · simp [rectArea, side, one, Nat.mul_comm]
    · exact Fin.forall_fin_two.mpr ⟨by simpa [side] using left, by simp [side, one]⟩
    · funext k
      simp [rectSlots, rectArea, side, Fin.forall_fin_two, one, Nat.mul_comm]
  · refine ⟨side long short, side 0 ((seed + 1) / 2), ?_, ?_, ?_, rfl⟩
    · simp [side, one]
    · simp [rectArea, side, one]
    · exact Fin.forall_fin_two.mpr ⟨by simp [side], by simpa [side, one] using right⟩


end Koala6978.Band2429.BankNumbers
namespace Research6966.Leaf6990
open Polynomial Finset Module
open K1_14 (FX Seeds Jet L Shape)
open K1_14_1 (PoleData CRTLift centerEval jetConstant)
open K1_14_3 (SeedField SeedClosure Parent Surface fibreRow ProjectedProduct)
open PadeRank (Plane)
open KoalaRect (rectEvaluated rectComplete area)
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 1500000
set_option maxSynthPendingDepth 24
set_option backward.isDefEq.respectTransparency false

private abbrev E:=SeedClosure
private abbrev f:=algebraMap SeedField E


open Research6966.Leaf86
open Koala6978.Band2429.BankNumbers (side choose_native_rectangle)
open KoalaRect (rectCapacity rectDebit rectPower)
open _root_.Research6969
open K1 (I p)
open K1_14 (Equation)

theorem excluded_axis (b : Case) {n o:ℕ} {lo hi h : ℕ} (hp : 0 < h) (left : lo ≤ h) (right : h ≤ hi)
    (hiD : hi < 131071) (narrow : b.shape.J < 131071 - hi)
    (full : b.shape.B * (131071 - lo) ≤ b.N) (size : b.N < p) (nonzero : 0 < b.N)
    (rank : P3_7_1.BankOK b.bank) (within : b.long + b.short ≤ b.shape.U) (ep : 0 < b.grade)
    (cert : Good b n o lo hi) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {env : Shape} (fits : TerminalBanks.inside b.shape env) {parents : Finset Surface}
    (geo : ∀ q ∈ parents, Parent q) (pass : ∀ q ∈ parents, TerminalBanks.Pass Crt word A env q)
    {f : Equation} (pr : ProjectedProduct parents f) (grade : b.grade ≤ f.natDegree)
    {G : Pade.Row SeedField} (gp : G.primitive) (eq : G.graphDegree = b.graph)
    (native : PadeNativeQuotient.Native G)
    (physical : HelperPhysicalModel.Model Crt native.poly)
    (_wt : b.weight ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) physical.raw)
    (seed : b.stepSeed ≤ PadeNativeQuotient.axis native.poly 0 ∨ b.stepSeed ≤ PadeNativeQuotient.axis native.poly 1)
    (ys os : Finset SeedClosure) (v : SeedClosure → SeedClosure) (num : ys.card = n) (numO:os.card=o) (dis:Disjoint ys os)
    (many : 2 * b.graph - 1 < n)
    (sheets : ∀ y ∈ ys, (∃ q ∈ parents, K1_14_3.OnSeedFibre q y (v y)) ∧
      (G.map (algebraMap SeedField SeedClosure)).err v y = 0)
    (away : ∀ y ∈ os, (∃ q ∈ parents, K1_14_3.OnSeedFibre q y (v y)) ∧
      (G.map (algebraMap SeedField SeedClosure)).err v y ≠ 0) : False := by
  classical
  obtain ⟨u, w, usum, uarea, w_le, slots_eq⟩ := Koala6978.Band2429.BankNumbers.choose_axis_rectangle6990 (K1_14_2_2_2_1.seedVariables native.poly) (seed := b.seed) seed b.long b.short
  have uwithin : u 0 + u 1 ≤ b.shape.U := usum.trans_le within
  have area_eq : area u = b.rectArea := uarea
  obtain ⟨M, same⟩ := SharedPhysicalModel.compatible Crt gp native physical
  let F := fun W => finrank FX (rectEvaluated Crt word b.shape W u)
  have hl : h ≤ 131070 := by omega
  have step : 0 < 131071 - hi := by omega
  have sw : 131071 - hi ≤ 131071 - h := Nat.sub_le_sub_left right _
  have wp : 0 < 131071 - h := step.trans_le sw
  have basis : K1_14_1.rawWidthCond h b.shape (b.N - 1) := by
    intro q hq j _
    rw [Nat.sub_add_cancel nonzero]
    exact (Nat.mul_le_mul hq (Nat.sub_le_sub_left left _)).trans (full.trans (Nat.le_add_right ..))
  have floor := KoalaRect.rectRankFloor hp hl (hl.trans_lt (by decide)) Crt word b.shape (b.N - 1)
    u uwithin rank.moment.2 basis rank.nodes.le rank.moment.1
  rw [Nat.sub_add_cancel nonzero] at floor
  have lex (W : ℕ) (hw : W < b.N) : F W ≤ rectCapacity A h b.shape b.grade u (fun _ => 0) W := by
    apply KoalaRect.rectCutoff_finrank_le _ _ _ _ _ _ _ _ pr.primitive.ne_zero grade wp ep
    · intro P hP; exact K1_14_1.evaluated_shape Crt word (KoalaRect.rectEvaluated_le Crt word b.shape W u hP)
    · intro P hP; exact KoalaRect.rectEvaluated_axis Crt word hP
    · intro P hP hn; exact P0_10_1.leading_bound hp hl Crt word b.shape W P (KoalaRect.rectEvaluated_le Crt word b.shape W u hP) hn
    · intro P hP hn; exact KoalaRect.rectDivides hp Crt word A b.shape u size geo (fun q hq => pass q hq _ fits) pr hw hP hn
    · intro z; simpa [KoalaRect.rectSlots, area] using KoalaRect.rectSlots_antitone u (KoalaRect.axisDegree f) (Nat.zero_le z)
  have live (W : ℕ) (hw : W < b.N) : F W ≤ cost b n o (rectPower A h b.shape W) := by
    let k := rectPower A h b.shape W
    let r := (b.N - 1 - W) / (2 * h)
    have kr : k = r + 1 := Nat.add_comm ..
    have div : r * (2 * h) ≤ b.N - 1 - W := Nat.div_mul_le_self ..
    have issued : W + 2 * h * r < b.N := by rw [Nat.mul_comm (2 * h) r]; omega
    have safe : r + 1 < p := by have le : r ≤ b.N - 1 - W := Nat.div_le_self ..; omega
    have ord : 2 * G.graphDegree - 1 < ys.card := by rwa [eq,num]
    have gp1:1≤G.graphDegree:=(Nat.succ_le_succ (Nat.zero_le _)).trans (le_max_left ..)
    have upper:=mixed hp hl Crt word u fits safe issued geo pass gp M native ys os v sheets away dis gp1 ord w w_le slots_eq
    rw [eq,num,numO,←kr] at upper
    exact upper
  have cap := SpreadBucket.sum_by_order (scale := 1) (K := b.maxK) hp F (cost b n o)
    (fun W hw _ => by simpa only [one_mul] using live W hw)
    (fun W hw far => Nat.eq_zero_of_le_zero ((lex W hw).trans_eq (SpreadWindow.rect_zero A h b.grade W b.shape u wp ep far)))
  have sum_eq : (∑ k ∈ range b.maxK, cost b n o (k + 1)) = total b n o :=
    (HelperWindowGrouping.sumCount_eq ..).symm
  rw [one_mul, sum_eq] at cap
  have deb_eq : rectDebit h b.bank.nodeRows b.bank.poleMoment u = b.rectDebitAt h := by
    simp only [rectDebit, Case.rectDebitAt, area_eq, usum]
  change area u * SpreadBucket.raw b.shape A h ≤ rectDebit h b.bank.nodeRows b.bank.poleMoment u + ∑ W ∈ range b.N, F W at floor
  rw [area_eq, deb_eq] at floor
  exact (Nat.not_lt_of_ge (floor.trans (Nat.add_le_add_left cap _)))
    (positive_height b left right hiD.le narrow full cert)

#print axioms excluded_axis
end
end Research6966.Leaf6990

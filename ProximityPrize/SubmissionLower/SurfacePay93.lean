/- Adapted for Koala6993 (A = 179506, window 2412..2669) from the 69.92
   middle-window proof (Codex GPT-6 math lane) and gunjoh001's Apache-2.0
   sources (8991a39f, d4cc60c3, e02d44a6, c11d6c77). -/
import ProximityPrize.SubmissionLower.Table93
import ProximityPrize.SubmissionLower.Off93
import ProximityPrize.SubmissionLower.Far6978Chart

/- Low seed payments extend the campaign's Table80 and Off92 work.
   The underlying order-two and marked estimates derive from gunjoh001's
   Apache-2.0 submissions 8991a39f and e02d44a6, with the earlier source credits. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 22000

namespace Koala6993.SurfacePay93
noncomputable section
open K1 (I K)
open K1_14 (Equation Jet jetAt)
open K1_14_3 (SeedField Surface)
open K1_14_2_2_2_1 (seedDegree)
open Research6966 Research6969
open Research6966.PadeNativeQuotient (Native)
open Koala6993.Middle93 (chargeOff off_add)
open Koala6993.NewSmall93 (smallCap seed_zero_card_le)

theorem surface_pay {u : P1.Words} {deleted : Finset I} {M : P1.ModelAt 34203 u deleted}
    {Γ T : Finset K} {F : P1.FamilyAt 179506 M Γ} (sub : T ⊆ Γ)
    (lo : 2412 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2669)
    {parents : Finset Surface} {G : Pade.Row SeedField} {f H J : Equation}
    (N : Native G) (gp : G.primitive) (S : Research6969.Off93.Parts F T parents N.poly f H J)
    (gradeLo : 2 ≤ G.graphDegree) (gradeHi : G.graphDegree ≤ 6)
    {s : ℕ} (sLo : 1 ≤ s) (sHi : s ≤ 55) (seed : seedDegree N.poly ≤ s) :
    S.onLabels.card ≤ smallCap G.graphDegree s := by
  classical
  have roots : ∀ z ∈ S.onLabels, jetAt N.poly (M.label z) (F.scalar z) = 0 := by
    intro z hz
    obtain ⟨q,hq,atQ⟩ := S.onSurface z hz
    exact atQ _ (Finset.mem_filter.mp hq).2
  have prime := Research6969.OrdinaryCell.native_prime N gp
  have slope := Research6966.NativeGraphMarks.slope_degree N gp
  have degree := Research6966.HelperWeightCap.native_degree N gp
  obtain ⟨D,⟨Crt⟩,safe,residues⟩ := Lower6960.Far6978PoleChart.of_family M F
  exact seed_zero_card_le F (S.onSub.trans sub) Crt lo hi safe residues
    gradeLo (gradeHi.trans (by decide)) sLo sHi prime slope degree seed roots

def seedCap (a e : ℕ) : ℕ :=
  if a = 5 then
    if e < 55 then 49 else 50
  else if a = 6 then 45 else 55

private def budgetRow (a e : ℕ) : Prop :=
  let d := Research6966.Five93.limit e a - a
  d ≤ 63 ∧ smallCap a (seedCap a e) + chargeOff 4193 d + 152700002149680000 ≤ 274740684965377448

private instance (a e : ℕ) : Decidable (budgetRow a e) := by
  unfold budgetRow
  infer_instance

private theorem tableRows : ∀ (a : Fin 5) (e : Fin 16), budgetRow (a.val + 2) (e.val + 40) := by
  decide +kernel

theorem price_of_small_seed {u : P1.Words} {deleted : Finset I} {M : P1.ModelAt 34203 u deleted}
    {Γ T : Finset K} {F : P1.FamilyAt 179506 M Γ} (sub : T ⊆ Γ)
    (lo : 2412 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2669)
    {parents : Finset Surface} {G : Pade.Row SeedField} {f H J : Equation}
    (N : Native G) (gp : G.primitive) (S : Research6969.Off93.Parts F T parents N.poly f H J)
    (gradeLo : 2 ≤ G.graphDegree) (gradeHi : G.graphDegree ≤ 6) (projected : 40 ≤ f.natDegree)
    {w : ℕ} (width : w ≤ 4193)
    (off : J.natDegree ≤ Research6966.Five93.limit (min f.natDegree 55) G.graphDegree - G.graphDegree)
    (seed : seedDegree N.poly ≤ seedCap G.graphDegree (min f.natDegree 55)) :
    S.onLabels.card + chargeOff w J.natDegree + 152700002149680000 ≤ 274740684965377448 := by
  let a := G.graphDegree
  let e := min f.natDegree 55
  let d := Research6966.Five93.limit e a - a
  have eLo : 40 ≤ e := le_min projected (by decide)
  have eHi : e ≤ 55 := min_le_right ..
  have ati : a - 2 < 5 := by change G.graphDegree - 2 < 5; omega
  have eti : e - 40 < 16 := by omega
  have raw := tableRows ⟨a - 2,ati⟩ ⟨e - 40,eti⟩
  have aa : a - 2 + 2 = a := Nat.sub_add_cancel gradeLo
  have ee : e - 40 + 40 = e := Nat.sub_add_cancel eLo
  change budgetRow (a - 2 + 2) (e - 40 + 40) at raw
  rw [aa,ee] at raw
  change d ≤ 63 ∧ smallCap a (seedCap a e) + chargeOff 4193 d + 152700002149680000
    ≤ 274740684965377448 at raw
  have sRange : 1 ≤ seedCap a e ∧ seedCap a e ≤ 55 := by
    unfold seedCap
    split <;> split <;> omega
  have on := surface_pay sub lo hi N gp S gradeLo gradeHi sRange.1 sRange.2 seed
  have joinOff : J.natDegree + (d - J.natDegree) = d :=
    Nat.add_sub_of_le off
  have enlarge := off_add w J.natDegree (d - J.natDegree) (joinOff.trans_le raw.1)
  rw [joinOff] at enlarge
  have charged : chargeOff w J.natDegree ≤ chargeOff 4193 d :=
    ((Nat.le_add_right ..).trans enlarge).trans (Nat.mul_le_mul_right _ width)
  exact (Nat.add_le_add_right (Nat.add_le_add on charged) _).trans raw.2

#print axioms surface_pay
#print axioms price_of_small_seed

end
end Koala6993.SurfacePay93

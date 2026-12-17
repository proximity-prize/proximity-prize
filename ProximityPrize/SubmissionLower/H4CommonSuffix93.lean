/- Adapted for Koala6993 (A = 179506, window 2412..2669) from the 69.92
   middle-window suffix proof (Codex GPT-6 math/integration lanes) and
   gunjoh001's Apache-2.0 sources (8991a39f, d4cc60c3, e02d44a6, c11d6c77). -/
import ProximityPrize.SubmissionLower.H4Seven93

/- Common-factor bounds at 2412..2669 for the directional final helper.
   Codex GPT-6, adapting the private MiddleCommon6990 and gunjoh001
   8991a39f-a753-47cb-aeb3-6ecbe7f1583e (Apache-2.0). -/
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false

namespace Koala6978.Band78A1.H4CommonSuffix93
noncomputable section

open Finset Polynomial
open K1 (I p)
open K1_14 (L Jet)
open K1_14_1 (PoleData CRTLift)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Lower6960.HelperSource (cutoffCount)
open Research6966
open Research6969.PhysicalWindow (Request Cover covered)
open GateMath93 (Check93 cover93 request93)
open KoalaRect (rectEvaluated)
open H4Helper93 (bank rowsAt box cutoff)

def cap : Fin 7 → ℕ := ![74,72,70,66,62,54,17]
private def x : Fin 7 → ℕ := ![13596,13596,13596,16996,16996,67984,67984]
private def ends : Fin 7 → List ℕ :=
  ![[2421,2459,2605,2669],[2423,2469,2645,2669],[2426,2483,2669],[2424,2474,2666,2669],[2419,2450,2568,2669],[2416,2435,2508,2669],[]]
private abbrev probe (i : Fin 7) : Request := request93 bank 58 (i.val+1) 1 (cap i+1)

private theorem checks (i : Fin 7) (skip : i ≠ 6) :
    Cover (Check93 (probe i) (x i) 67984) 2669 2412 (ends i) := by
  fin_cases i <;> first | exact (skip rfl).elim | (apply cover93; decide +kernel)

private theorem subbox {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    (ax : Fin 2) {v : ℕ} (small : v ≤ 67984) :
    rectEvaluated Crt word bank.shape (cutoff h) (Oct86.byAxis ax v 67984) ≤ rowsAt Crt word := by
  apply Submodule.span_mono
  apply Set.image_mono
  intro Q hQ
  refine ⟨hQ.1, ?_⟩
  intro j u a e hz z
  apply (hQ.2 j u a e hz z).trans
  unfold box Oct86.byAxis
  split_ifs <;> omega

theorem common_bound {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    (lo : 2412 ≤ h) (hi : h ≤ 2669) {G : Jet} (ir : Irreducible G)
    (uses : UsesSeed G) (slope : 0 < G.natDegree)
    (div : ∀ P ∈ rowsAt Crt word, G ∣ P) (i : Fin 7) (jet : jetDegree G = i.val+1) :
    seedDegree G ≤ cap i := by
  by_cases last : i = 6
  · subst i
    change jetDegree G = 7 at jet
    have strong := H4Seven93.seed_lt_eighteen Crt word (by omega) hi ir uses slope div jet.ge
    change seedDegree G ≤ 17
    omega
  have sl := (H4Helper93.common_caps Crt word (by omega) hi ir uses slope div).1
  have small : bank.shape.U < p := by decide
  have narrow : bank.shape.J < 131071 - 2669 := by decide
  have fit := H4Helper93.legal_width (by omega) hi
  have nz : 0 < cutoffCount bank.shape 179506 h 58 := (Nat.zero_le _).trans_lt fit
  obtain ⟨l,r,lh,rh,hr,cell⟩ := covered (checks i last) lo hi
  have axis : x i ≤ 67984 := by fin_cases i <;> decide
  have margin := GateMath93.positive (probe i) _ _ (by omega) lh rh
    (narrow.trans_le (Nat.sub_le_sub_left hr _)) (show 0 < 1 by decide) cell
  obtain ⟨M⟩ := HelperPhysicalModel.exists_model Crt ir slope
  have w := HelperWeightCap.weight_lower M ir.ne_zero (131071-h) (by omega)
  have prod := Nat.mul_le_mul_right (jetDegree G) (by omega : 128402 ≤ 131071-h)
  rw [sl] at w
  have weight : 128401 * (i.val+1) ≤
      RawPhysicalDegree.weight (131071-h) (131071-h-1) M.raw := by
    rw [← jet]
    omega
  by_contra! big
  have good := H4Helper93.bank_ok
  apply GateMath93.contradiction (probe i) (x i) 67984 axis (by change 67984 ≤ bank.shape.U; decide) (by omega) (by omega) Crt word
    M ir.ne_zero big jet.ge slope weight good.moment.2 nz fit.le good.nodes.le good.moment.1 margin
  intro ax W hW
  exact RectangularHelperShift.common_power (by omega) hW Crt word bank.shape
    (Oct86.byAxis ax (x i) 67984) ir slope uses small
    (fun P mem => div P (subbox Crt word ax axis mem))

#print axioms common_bound
end
end Koala6978.Band78A1.H4CommonSuffix93

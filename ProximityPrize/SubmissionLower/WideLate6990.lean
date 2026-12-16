import ProximityPrize.SubmissionLower.Aux88
import ProximityPrize.SubmissionLower.Far6978Banks
import ProximityPrize.SubmissionLower.R6960ExceptionalStage
import ProximityPrize.SubmissionLower.WideFree6990
import ProximityPrize.SubmissionLower.WideGate6990
import ProximityPrize.SubmissionLower.WideHelper6990

/-!
The late-stage intersection bound on the actual agreement-179526 chart.
As in gunjoh001's Apache-2.0 submission 8991a39f-a753-47cb-aeb3-6ecbe7f1583e,
a surviving stage either receives a smaller degree cap or supplies a
proper vanishing cut for its ledger.
-/
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false

namespace Koala6978.Band78A1.WideLate6990

noncomputable section

open K1 (I K p)
open K1_14 (Shape Jet jetAt)
open K1_14_1 (PoleData CRTLift evaluated_shape MarkResidues nodeL)
open K1_14_2 (Ambient toJet UsesSeed)
open K1_14_2_2 (RowCaps Active dual FixedPart fixedOn orderOn sectionDegree)
open K1_14_2_2_2_1 (jetDegree)
open K1_14_2_2_4 (pairCap)
open K1_14_2_2R (chainCompatible)
open K1_14_3 (NoMovingCommon)
open P1_7_4_1 (ownShape)
open Lower6960.Far6978RescueGeometry (Model Family OnMark word contact_at_mark)
open Lower6960.HelperPrefix (timesShape dual_order_of_tests)
open Lower6960.HelperSource (WidthGuard width_at_height)
open Gate6990 (Supply)
open WideGate6990 (s22Bank s23Bank s24Bank)
open WideData (Ext)

variable {u : P1.Words} {deleted : Finset I} {M : Model u deleted}
  {Γ : Finset K} {F : Family M Γ} {D : PoleData M.overhead.toNat}
  {Crt : CRTLift D} {J : Ideal Ambient}

/-- The cut applies to every mark on the current family and incident on J. -/
def Cut (F : Family M Γ) (J : Ideal Ambient) (s : Shape) : Prop :=
  ∃ C : Jet, RowCaps C s ∧ toJet C ∉ J ∧
    ∀ γ ∈ Γ, OnMark F J γ → jetAt C (M.label γ) (F.scalar γ) = 0

theorem power_or_cut {b : P1_7.Bank} {r : ℕ} {G : Jet}
    (lo : 2390 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2619)
    (regular : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    (width : WidthGuard b 179526 2390 r) (push : 2*r ≤ b.shape.B)
    (small : r < p) (act : Active J) (du : dual J)
    (supply : Supply b r Crt (word M) G) :
    Cut F J b.shape ∨ ∃ Q : Jet, ¬ G ∣ Q ∧ RowCaps Q b.shape ∧ orderOn J Q (r+1) := by
  obtain ⟨Q,inside,avoid⟩ := supply
  have cap := evaluated_shape Crt (word M) inside
  by_cases test : Lower6960.DifferentialContact.Native J (r+1) Q
  · exact Or.inr ⟨Q,avoid,cap,dual_order_of_tests act du Q r small
      (fun w hw => test w (Nat.lt_succ_of_le hw))⟩
  obtain ⟨C,c,d,zero⟩ := Lower6960.PrefixStage.failed_contact cap test
  refine Or.inl ⟨C,c,d,?_⟩
  intro γ hit _
  have fit := width_at_height b 179526 2390 M.overhead.toNat r lo (by omega) push width
  apply zero
  exact contact_at_mark F Crt regular residues inside
    (Lower6960.FreeSource.buffered_fit b 179526 _ r fit) γ hit

def auxiliary : Fin 3 → P1_7.Bank := ![s22Bank,s23Bank,s24Bank]
def auxiliaryReserve : Fin 3 → ℕ := ![27,44,33]
def stageCap : Fin 3 → ℕ := ![289,259,237]
def copies : Fin 3 → ℕ := ![3,4,4]

def index (k : Fin 3) : Ext := .inl ⟨22 + k.val, by have := k.isLt; omega⟩

abbrev freeShape (k : Fin 3) := (WideFree6990.bank (index k)).shape
abbrev movingShape (k : Fin 3) :=
  timesShape (copies k) (WideHelper6990.bank 4).shape

abbrev contactOrder (k : Fin 3) := WideFree6990.reserve (index k) + 1

private theorem moving_cap (k : Fin 3) (G : Jet) :
    pairCap (ownShape G) (movingShape k) 0 =
      copies k * (jetDegree G * 1121 + G.natDegree * 3984) := by
  change jetDegree G * (copies k * 1121) + (copies k * 5105) * G.natDegree -
      G.natDegree * (copies k * 1121) = _
  have le : copies k * 1121 * G.natDegree ≤ copies k * 5105 * G.natDegree :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by decide))
  rw [Nat.mul_comm G.natDegree (copies k * 1121), Nat.add_sub_assoc le]
  have diff : copies k * 5105 * G.natDegree - copies k * 1121 * G.natDegree =
      copies k * 3984 * G.natDegree := by
    rw [← Nat.sub_mul, ← Nat.mul_sub_left_distrib]
  rw [diff]
  ring

private theorem late_supply (k : Fin 3) {h : ℕ} {D' : PoleData h}
    (Crt : CRTLift D') (word : I → K1_14.L) (lo : 2390 ≤ h) (hi : h ≤ 2619)
    {G : Jet} (ir : Irreducible G) (uses : UsesSeed G) (sl : 0 < G.natDegree)
    (big : contactOrder k * stageCap k < pairCap (ownShape G) (movingShape k) 0) :
    Supply (auxiliary k) (auxiliaryReserve k) Crt word G := by
  rw [moving_cap] at big
  fin_cases k
  · exact WideGate6990.s22Supply2390 lo hi Crt word ir uses sl big
  · exact WideGate6990.s23Supply2390 lo hi Crt word ir uses sl big
  · exact WideGate6990.s24Supply2390 lo hi Crt word ir uses sl big

private theorem width (k : Fin 3) :
    WidthGuard (auxiliary k) 179526 2390 (auxiliaryReserve k) := by
  fin_cases k
  · exact WideGate6990.s22Wide2390
  · exact WideGate6990.s23Wide2390
  · exact WideGate6990.s24Wide2390

/- The local estimate applies once the two actual stage rows satisfy
the incoming contact and compatibility conditions. -/
include Crt in
theorem holds2390 (k : Fin 3)
    (lo : 2390 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2619)
    (regular : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    (act : Active J) (du : dual J) {P Q : Jet} (pn : P ≠ 0) (qn : Q ≠ 0)
    (pc : RowCaps P (freeShape k)) (qc : RowCaps Q (movingShape k))
    (fixed : FixedPart P (freeShape k)) (clean : ¬ fixedOn fixed.equation J)
    (nom : NoMovingCommon P Q) (compatible : chainCompatible P P J)
    (left : orderOn J P (contactOrder k)) (right : orderOn J Q (contactOrder k)) :
    sectionDegree J 0 ≤ stageCap k ∨ Cut F J (auxiliary k).shape := by
  by_cases found : Cut F J (auxiliary k).shape
  · exact Or.inr found
  left
  apply Aux88.cut (b := (auxiliary k).shape) act du pn qn pc qc fixed clean nom compatible (contactOrder k)
    (auxiliaryReserve k+1) (stageCap k)
    (by fin_cases k <;> decide) (by fin_cases k <;> decide)
    (Nat.succ_pos _) (by fin_cases k <;> decide) left right
    (by fin_cases k <;> decide) (by fin_cases k <;> decide)
    (by fin_cases k <;> decide) (by fin_cases k <;> decide) (by fin_cases k <;> decide)
    (by fin_cases k <;> decide +kernel) (by fin_cases k <;> decide)
    (by fin_cases k <;> decide) (by fin_cases k <;> decide)
  intro G ir _ uses slope big
  exact (power_or_cut (Crt := Crt) lo hi regular residues (width k)
    (by fin_cases k <;> decide) (by fin_cases k <;> decide) act du
    (late_supply k Crt (word M) lo hi ir uses slope big)).resolve_left found

include Crt in
theorem holds (k : Fin 3)
    (lo : 2391 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2619)
    (regular : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    (act : Active J) (du : dual J) {P Q : Jet} (pn : P ≠ 0) (qn : Q ≠ 0)
    (pc : RowCaps P (freeShape k)) (qc : RowCaps Q (movingShape k))
    (fixed : FixedPart P (freeShape k)) (clean : ¬ fixedOn fixed.equation J)
    (nom : NoMovingCommon P Q) (compatible : chainCompatible P P J)
    (left : orderOn J P (contactOrder k)) (right : orderOn J Q (contactOrder k)) :
    sectionDegree J 0 ≤ stageCap k ∨ Cut F J (auxiliary k).shape :=
  holds2390 (Crt := Crt) k (by omega) hi regular residues act du pn qn pc qc fixed clean nom compatible
    left right

#print axioms holds2390
#print axioms holds

end
end Koala6978.Band78A1.WideLate6990

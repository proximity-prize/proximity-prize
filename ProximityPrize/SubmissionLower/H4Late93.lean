/- Adapted for Koala6993 (A = 179506, window 2412..2669) from the 69.92
   middle-window suffix proof (Codex GPT-6 math/integration lanes) and
   gunjoh001's Apache-2.0 sources (8991a39f, d4cc60c3, e02d44a6, c11d6c77). -/
import ProximityPrize.SubmissionLower.Aux88
import ProximityPrize.SubmissionLower.R6960HelperPrefix
import ProximityPrize.SubmissionLower.R6960ExceptionalStage
import ProximityPrize.SubmissionLower.H4Aux93
import ProximityPrize.SubmissionLower.H4Helper93
/- Section bounds on an actual family in the 2412 window. From
   WideLate6990 and the gunjoh001 8991a39f (Apache-2.0) chart.
   Retuned by Codex GPT-6. -/
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false

namespace Koala6978.Band78A1.H4Late93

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
open Lower6960.HelperPrefix (timesShape dual_order_of_tests)
open Lower6960.HelperSource (WidthGuard width_at_height)
open GateMath93 (Supply)
open H4Aux93 (s22Bank s23Bank s24Bank)
open Finset Polynomial
open K1_14 (L liftPoly)
open K1_14_1 (evaluated)
open K1_14_2 (OnJet jetMarkHom)
open Lower6960.DifferentialContact (Native)

abbrev Model (u : P1.Words) (deleted : Finset I) := P1.ModelAt 34203 u deleted
abbrev Family {u deleted} (M : Model u deleted) (Γ : Finset K) := P1.FamilyAt 179506 M Γ
def word {u deleted} (M : Model u deleted) : I→L := fun i => algebraMap K L (M.word i)
def OnMark {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ)
    (A : Ideal Ambient) (γ : K) : Prop := OnJet A (M.label γ) (F.scalar γ)
theorem contact_at_mark {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (noPole : ∀ j i,(D.block j).eval (nodeL i)≠0)
    (residues : ∀ γ∈Γ,MarkResidues D (M.label γ) (F.scalar γ))
    {s : Shape} {W r : ℕ} {P : Jet} (inside : P∈evaluated Crt (word M) s W)
    (width : W+2*M.overhead.toNat*r<s.m*179506)
    (γ : K) (hγ : γ∈Γ) :
    Native (RingHom.ker (jetMarkHom (M.label γ) (F.scalar γ))) (r+1) P := by
  let B := F.mark γ hγ
  have degree : (liftPoly (F.scalar γ)).natDegree≤131071+M.overhead.toNat := by
    rw [liftPoly, Polynomial.natDegree_map]
    rcases B.scalar_degree with hzero | hd
    · simp [hzero]
    · change ((F.scalar γ).natDegree : ℤ)≤131071+M.overhead at hd
      omega
  refine Lower6960.PrefixRows.contact_of_crt Crt (word M) s P inside width noPole
    (M.label γ) (F.scalar γ) (residues γ hγ) degree B.bad.support B.bad.agreement ?_
  intro i hit
  rw [word,liftPoly,nodeL,Polynomial.eval_map,Polynomial.eval₂_hom]
  exact congrArg (algebraMap K L) (B.scalar_hits i hit)

variable {u : P1.Words} {deleted : Finset I} {M : Model u deleted}
  {Γ : Finset K} {F : Family M Γ} {D : PoleData M.overhead.toNat}
  {Crt : CRTLift D} {J : Ideal Ambient}

/-- The cut applies to every mark on the current family and incident on J. -/
def Cut (F : Family M Γ) (J : Ideal Ambient) (s : Shape) : Prop :=
  ∃ C : Jet, RowCaps C s ∧ toJet C ∉ J ∧
    ∀ γ ∈ Γ, OnMark F J γ → jetAt C (M.label γ) (F.scalar γ) = 0

theorem power_or_cut {b : P1_7.Bank} {r : ℕ} {G : Jet}
    (lo : 2412 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2669)
    (regular : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    (width : WidthGuard b 179506 2412 r) (push : 2*r ≤ b.shape.B)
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
  have fit := width_at_height b 179506 2412 M.overhead.toNat r lo (by omega) push width
  apply zero
  exact contact_at_mark F Crt regular residues inside
    (Lower6960.FreeSource.buffered_fit b 179506 _ r fit) γ hit

def auxiliary : Fin 3 → P1_7.Bank := ![s22Bank,s23Bank,s24Bank]
def auxiliaryReserve : Fin 3 → ℕ := ![19,80,43]
def stageCap : Fin 3 → ℕ := ![292,266,240]
def copies : Fin 3 → ℕ := ![3,4,4]

abbrev freeShape : Fin 3 → Shape :=
  ![⟨1626,2262,503,204919⟩,⟨2999,4167,922,57238⟩,⟨2384,3316,741,333863⟩]
abbrev movingShape (k:Fin 3) := timesShape (copies k) H4Helper93.bank.shape
abbrev contactOrder : Fin 3 → ℕ := ![153,227,230]

private theorem moving_cap (k : Fin 3) (G : Jet) :
    pairCap (ownShape G) (movingShape k) 0 =
      copies k * (jetDegree G * 1120 + G.natDegree * 3987) := by
  change jetDegree G * (copies k * 1120) + (copies k * 5107) * G.natDegree -
      G.natDegree * (copies k * 1120) = _
  have le : copies k * 1120 * G.natDegree ≤ copies k * 5107 * G.natDegree :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by decide))
  rw [Nat.mul_comm G.natDegree (copies k * 1120), Nat.add_sub_assoc le]
  have diff : copies k * 5107 * G.natDegree - copies k * 1120 * G.natDegree =
      copies k * 3987 * G.natDegree := by
    rw [← Nat.sub_mul, ← Nat.mul_sub_left_distrib]
  rw [diff]
  ring

private theorem late_supply (k : Fin 3) {h : ℕ} {D' : PoleData h}
    (Crt : CRTLift D') (word : I → K1_14.L) (lo : 2412 ≤ h) (hi : h ≤ 2669)
    {G : Jet} (ir : Irreducible G) (uses : UsesSeed G) (sl : 0 < G.natDegree)
    (big : contactOrder k * stageCap k < pairCap (ownShape G) (movingShape k) 0) :
    Supply (auxiliary k) (auxiliaryReserve k) Crt word G := by
  rw [moving_cap] at big
  fin_cases k
  · exact H4Aux93.s22Supply lo hi Crt word ir uses sl big
  · exact H4Aux93.s23Supply lo hi Crt word ir uses sl big
  · exact H4Aux93.s24Supply lo hi Crt word ir uses sl big

private theorem width (k : Fin 3) :
    WidthGuard (auxiliary k) 179506 2412 (auxiliaryReserve k) := by
  fin_cases k
  · exact H4Aux93.s22Wide
  · exact H4Aux93.s23Wide
  · exact H4Aux93.s24Wide

/- The local estimate applies once the two actual stage rows satisfy
the incoming contact and compatibility conditions. -/
include Crt in
theorem holds2412 (k : Fin 3)
    (lo : 2412 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2669)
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

#print axioms holds2412
end
end Koala6978.Band78A1.H4Late93

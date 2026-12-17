/- Adapted for Koala6993 (A = 179506, window 2412..2669) from the 69.92
   middle-window suffix proof (Codex GPT-6 math/integration lanes) and
   gunjoh001's Apache-2.0 sources (8991a39f, d4cc60c3, e02d44a6, c11d6c77). -/
import ProximityPrize.SubmissionLower.SuffixExceptions93
import ProximityPrize.SubmissionLower.SuffixRescueBands93
import ProximityPrize.SubmissionLower.SuffixOneRescue93
import ProximityPrize.SubmissionLower.SuffixBoost93

/-!
The actual five exceptional pieces. The menu uses the exact common-factor
seed caps and the same coupon predicate as the retained histories.
Codex GPT-6, adapting private MiddleDispatch6990 and gunjoh001's
Apache-2.0 submission 8991a39f-a753-47cb-aeb3-6ecbe7f1583e.
-/
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 13000000
set_option backward.isDefEq.respectTransparency false

namespace Koala6978.Band78A1.SuffixRescueDispatch93
noncomputable section
open Finset Polynomial
open K1 (I K p)
open K1_14 (Jet Seeds Equation jetAt)
open K1_14_1 (CRTLift PoleData MarkResidues nodeL)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Koala6971.Order2 (jacDet)
open Koala6993.Order2Small93 (caseB_equation93 residual93)
open H4Late93 (Model Family word)
open Layer89.SuffixTier93 (Above grade)
open Koala6993.Middle93 (Piece)
open SuffixRows93 (Rows ExceptionGeometry exceptionCap exceptionMarks exception_affine_count
  couponCuts qualifies flagged flag)
open SuffixGradeSevenSource93 (Entry equation_of)
open SuffixOneRescue93 (capPair graphShape graphShape_caps of_equation)
open SuffixRescueBands93 (Slot choose entries source guards)
open scoped Classical BigOperators

def surcharge : Fin 5 → ℕ := ![14000000000000,303000000000000,14000000000000,14000000000000,14000000000000]

theorem surcharge_total : (∑ k, surcharge k) = 359000000000000 := by decide +kernel

private def High (k : Fin 5) (a s : ℕ) : Prop :=
  k = 0 ∨ k = 4 ∨ ∃ e ∈ couponCuts k, Above e ⟨a,1,s⟩

private instance (k : Fin 5) (a s : ℕ) : Decidable (High k a s) := by
  unfold High
  infer_instance

private def funds (k : Fin 5) (a s : ℕ) : ℕ :=
  (if High k a s then SuffixTickets93.ceiling 0 else SuffixTickets93.ceiling k) + surcharge k

private abbrev affine (s : ℕ) := Koala6978.NativeAffineShave.tightAffineFee 179506 133740 s

private abbrev degenDegree (r : Entry) := r.a + (r.a-1)*(r.a+2)
private abbrev degenSeed (r : Entry) := (r.a+2)*r.high
private abbrev feeA (r : Entry) := SuffixOneRescue93.fee r.a r.high r.outDegree r.outSeed
private abbrev feeB (r : Entry) :=
  SuffixOneRescue93.fee r.a r.high (degenDegree r) (degenSeed r) + residual93 r.a r.high

private theorem menu (k : Fin 5) (a : Fin 7) :
    ∀ s : Fin 77, 0 < s.val → s.val ≤ exceptionCap k a →
      (a.val = 0 → affine s.val ≤ funds k (a.val+1) s.val) ∧
      (0 < a.val →
        let r := entries (choose (a.val+1) s.val)
        r.a = a.val+1 ∧ r.low ≤ s.val ∧ s.val ≤ r.high ∧
          feeA r ≤ funds k (a.val+1) s.val ∧ feeB r ≤ funds k (a.val+1) s.val) := by
  fin_cases k <;> fin_cases a <;> decide +kernel

private theorem entry_bounds (i : Slot) :
    let r := entries i
    2 ≤ r.a ∧ r.a ≤ 7 ∧ 0 < r.high ∧ r.high ≤ 74 ∧ (2*r.a-1)*r.high < p ∧
      (∀ k, capPair r.a r.high r.outDegree r.outSeed k < p) ∧
      0 < r.outSeed ∧ r.outSeed ≤ 2566 ∧ r.outDegree ≤ 235 ∧
      (∀ k, capPair r.a r.high (degenDegree r) (degenSeed r) k < p) ∧
      0 < degenSeed r ∧ degenSeed r ≤ 2566 ∧ degenDegree r ≤ 235 := by
  fin_cases i <;> decide +kernel

private def weaken {u : P1.Words} {del : Finset I} {M : Model u del} {Γ T : Finset K}
    {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    {f g e v : ℕ} (P : Piece F Crt (word M) T f e v) (pay : f ≤ g)
    (degree : e ≤ 235) (seed : v ≤ 2566) : Piece F Crt (word M) T g 235 2566 where
  paid := P.paid
  parents := P.parents
  src := P.src
  payment := P.payment.trans pay
  active := P.active
  mass0 := P.mass0.trans degree
  mass1 := P.mass1.trans seed
  geo := P.geo
  terminal := P.terminal
  origin := P.origin
  axes := P.axes
  cover := P.cover

variable {u : P1.Words} {del : Finset I} {M : Model u del} {Γ : Finset K}
  {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D}

private theorem funds_eq (R : Rows F Crt) (k : Fin 5) (a : Fin 7)
    (geom : ExceptionGeometry R k a) :
    funds k (a.val+1) (seedDegree (R.exception k)) = SuffixRows93.fee R k + surcharge k := by
  have high : High k (a.val+1) (seedDegree (R.exception k)) ↔
      SuffixTickets93.flags (flag R 1) (flag R 2) (flag R 3) k = true := by
    rw [flagged]
    unfold High qualifies
    simp only [grade,geom.grade,geom.slope]
  simp only [funds,SuffixRows93.fee,SuffixTickets93.rescue,high]

theorem exceptions (R : Rows F Crt) (k : Fin 5)
    (lo : 2412 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2669)
    (safe : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Nonempty (Piece F Crt (word M) (exceptionMarks R k)
      (SuffixRows93.fee R k + surcharge k) 235 2566) := by
  let G := R.exception k
  let T := exceptionMarks R k
  let f := SuffixRows93.fee R k + surcharge k
  let : UniqueFactorizationMonoid Seeds := MvPolynomial.uniqueFactorizationMonoid (Fin 2)
  let : UniqueFactorizationMonoid Equation := Polynomial.uniqueFactorizationMonoid (D := Seeds)
  let : UniqueFactorizationMonoid Jet := Polynomial.uniqueFactorizationMonoid (D := Equation)
  rcases SuffixRows93.exception_geometry R k lo hi with unit | ⟨a,geom⟩
  · have empty : T.card ≤ 0 := by simp [T,exceptionMarks,unit,jetAt]
    exact ⟨weaken (Piece.of_card empty) (Nat.zero_le f) (by decide) (by decide)⟩
  have small : exceptionCap k a < 77 := by fin_cases k <;> fin_cases a <;> decide
  let s : Fin 77 := ⟨seedDegree G,geom.width.trans_lt small⟩
  have rates := menu k a s geom.positive geom.width
  have fund : funds k (a.val+1) s.val = f := funds_eq R k a geom
  by_cases linear : a.val = 0
  · have card := exception_affine_count R k hi geom linear s.val (by
        have := s.isLt
        change s.val < 2130706433
        omega) le_rfl
    rw [fund] at rates
    exact ⟨weaken (Piece.of_card card) (rates.1 linear) (by decide) (by decide)⟩
  · let i := choose (a.val+1) s.val
    let r := entries i
    obtain ⟨ga,low,wide,pa,pb⟩ := rates.2 (Nat.pos_of_ne_zero linear)
    obtain ⟨a2,a7,s1,s74,char,capA,vA,vAmax,bAmax,capB,vB,vBmax,bBmax⟩ := entry_bounds i
    have caps : RowCaps G (graphShape r.a r.high) := graphShape_caps geom.slope
      (geom.grade.trans ga.symm).le wide
    have roots (z : K) (mem : z ∈ T) : jetAt G (M.label z) (F.scalar z) = 0 := (mem_filter.mp mem).2
    have sub : T ⊆ Γ := filter_subset _ _
    have prime := geom.irreducible.prime
    by_cases jac : jacDet G = 0
    · obtain ⟨T₀,sub₀,H,nz,hd,hv,on,rest⟩ := caseB_equation93 F sub hi a2 a7 s1 s74
        prime geom.slope (geom.grade.trans ga.symm) wide jac roots
      obtain ⟨Q⟩ := of_equation F Crt (sub₀.trans sub) hi safe res geom.irreducible prime
        a2 s1 geom.slope caps char capB vB (vBmax.trans (by decide)) nz hd hv
        (fun z mem => roots z (sub₀ mem)) on
      let outside : Piece F Crt (word M) (T \ T₀) (residual93 r.a r.high) 0 0 := Piece.of_card rest
      have cover : T ⊆ T₀ ∪ (T \ T₀) := by
        intro z mem
        by_cases hit : z ∈ T₀
        · exact mem_union_left _ hit
        · exact mem_union_right _ (mem_sdiff.mpr ⟨mem,hit⟩)
      exact ⟨weaken ((Q.union outside).restrict cover) (pb.trans_eq fund)
        (by simpa only [add_zero] using bBmax) (by simpa only [add_zero] using vBmax)⟩
    · obtain ⟨H,nz,hd,hv,on⟩ := equation_of r F sub Crt (source i) (guards i) a2
        lo hi safe res prime geom.slope jac (geom.grade.trans ga.symm) low wide roots
      obtain ⟨Q⟩ := of_equation F Crt sub hi safe res geom.irreducible prime a2 s1 geom.slope
        caps char capA vA (vAmax.trans (by decide)) nz hd hv roots on
      exact ⟨weaken Q (pa.trans_eq fund) bAmax vAmax⟩

#print axioms surcharge_total
#print axioms exceptions
end
end Koala6978.Band78A1.SuffixRescueDispatch93

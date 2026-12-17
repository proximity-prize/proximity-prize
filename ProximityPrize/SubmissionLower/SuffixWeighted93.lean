/- Adapted for Koala6993 (A = 179506, window 2412..2669) from the 69.92
   middle-window suffix proof (Codex GPT-6 math/integration lanes) and
   gunjoh001's Apache-2.0 sources (8991a39f, d4cc60c3, e02d44a6, c11d6c77). -/
import ProximityPrize.SubmissionLower.SuffixRows93
import ProximityPrize.SubmissionLower.SuffixTickets93
import ProximityPrize.SubmissionLower.Stage82

/- Five weighted opening bounds from the q280 history, adapted by
   Codex GPT-6 from gunjoh001 8991a39f (Apache-2.0). -/
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 21000
set_option backward.isDefEq.respectTransparency false
namespace Koala6978.Band78A1.SuffixRows93
noncomputable section
open Finset Polynomial
open K1 (I K)
open K1_14_1 (PoleData CRTLift)
open K1_14_2 (Ambient ODE fixedAt)
open K1_14_2_2 (mass Active dual FixedPart fixedOn)
open H4Late93 (Model Family)
open WideData (Ext)
open SuffixTickets93 (history)
open scoped Classical
variable {u : P1.Words} {deleted : Finset I} {M : Model u deleted} {Γ : Finset K}
  {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D}

def Rows.family (R : Rows F Crt) : Family M R.marks :=
  ⟨F.scalar, fun z hz => F.mark z (mem_filter.mp hz).1, F.distinct.mono (filter_subset _ _)⟩

def Rows.fixedFree (R : Rows F Crt) (i : Ext) : FixedPart (R.free i) (shape i) :=
  Classical.choice (K1_14_2_2_1.proof _ _ ((R.slot (helperIndex i)).free_ne i)
    ((R.slot (helperIndex i)).free_caps i))

def Rows.fixedMoving (R : Rows F Crt) (i : Fin 25) : FixedPart (R.moving (.inl i)) (movingShape (.inl i)) :=
  Classical.choice (K1_14_2_2_1.proof _ _ (pow_ne_zero _ (R.slot (helperIndex (.inl i))).helper_ne)
    ((R.slot (helperIndex (.inl i))).moving_caps (.inl i)))

def Rows.fixedMarksOf (R : Rows F Crt) (eq : ODE) : Finset K :=
  R.marks.filter (fun z => fixedAt eq (F.scalar z) = 0)

def Rows.fixedMarks (R : Rows F Crt) : Finset K :=
  (univ : Finset Ext).biUnion (fun i => R.fixedMarksOf (R.fixedFree i).equation) ∪
  (univ : Finset (Fin 25)).biUnion (fun i => R.fixedMarksOf (R.fixedMoving i).equation)

def Rows.Clean (R : Rows F Crt) (J : Ideal Ambient) : Prop :=
  (∀ i, ¬ fixedOn (R.fixedFree i).equation J) ∧
  (∀ i, ¬ fixedOn (R.fixedMoving i).equation J)

private def rates (i : Fin 25) (k : Fin 4) : ℕ × ℕ × ℕ :=
  match i.val,k.val with
  | 1,0 => (3,1,4)
  | 2,0 => (7,1,16)
  | 5,0 | 5,1 | 5,2 => (9,1,25)
  | _,_ => (0,0,0)

private def Weighted (i : Fin 25) (k : Fin 4) : Prop :=
  let (a,b,d) := rates i k
  Weighted82.validRate (order (.inl i)) k a b d ∧
    Weighted82.bound (shape (.inl i)) (movingShape (.inl i)) k
      ((a : ℚ)/d) ((b : ℚ)/d) < ((history i k + 1 : ℕ) : ℚ)

private instance (i : Fin 25) (k : Fin 4) : Decidable (Weighted i k) := by
  unfold Weighted
  rcases rates i k with ⟨a,b,d⟩
  dsimp only
  unfold Weighted82.validRate
  infer_instance

def Ready (R : Rows F Crt) (S : Finset (Ideal Ambient)) (i : Fin 25) : Prop :=
  ∀ J ∈ S, Active J ∧ dual J ∧ R.Clean J ∧ R.Passes (.inl i) J

private theorem weighted (R : Rows F Crt) {S : Finset (Ideal Ambient)} (i : Fin 25)
    (ok : Ready R S i) (k : Fin 4) (good : Weighted i k) : mass S k ≤ history i k := by
  let e : Ext := .inl i
  let slot := R.slot (helperIndex e)
  rcases eq : rates i k with ⟨a,b,d⟩
  unfold Weighted at good
  rw [eq] at good
  obtain ⟨rate,cap⟩ := good
  have h := Weighted82.stageBound (shape e) (movingShape e) (order e) k a b d rate
    (by fin_cases i <;> decide) (by fin_cases i <;> decide) (R.free e) (R.moving e)
    (shape_small e) (by fin_cases i <;> decide) (slot.free_ne e) (pow_ne_zero _ slot.helper_ne)
    (slot.free_caps e) (slot.moving_caps e) (slot.no_moving e) (R.fixedFree e) (R.fixedMoving i)
    S (fun J mem => (ok J mem).2.1) (by
      intro J mem
      obtain ⟨live,_,clean,pass⟩ := ok J mem
      exact ⟨live,pass.2.2,clean.1 e,clean.2 i,pass.1,pass.2.1⟩)
  have lt : ((mass S k : ℕ) : ℚ) < ((history i k + 1 : ℕ) : ℚ) := h.trans_lt cap
  have ltNat : mass S k < history i k + 1 := by exact_mod_cast lt
  omega

theorem opening (R : Rows F Crt) {S : Fin 25 → Finset (Ideal Ambient)}
    (one : Ready R (S 1) 1) (two : Ready R (S 2) 2) (five : Ready R (S 5) 5) :
    mass (S 1) 0 ≤ 15354 ∧ mass (S 2) 0 ≤ 10979 ∧
      ∀ k : Fin 4, k ≠ 3 → mass (S 5) k ≤ history 5 k := by
  refine ⟨weighted R 1 one 0 (by decide +kernel),weighted R 2 two 0 (by decide +kernel),?_⟩
  intro k nz
  apply weighted R 5 five k
  fin_cases k
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact False.elim (nz rfl)

#print axioms opening
end
end Koala6978.Band78A1.SuffixRows93

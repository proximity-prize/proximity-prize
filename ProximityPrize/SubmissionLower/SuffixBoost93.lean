/- Adapted for Koala6993 (A = 179506, window 2412..2669) from the 69.92
   middle-window suffix proof (Codex GPT-6 math/integration lanes) and
   gunjoh001's Apache-2.0 sources (8991a39f, d4cc60c3, e02d44a6, c11d6c77). -/
import ProximityPrize.SubmissionLower.SuffixStages93
import ProximityPrize.SubmissionLower.SuffixCredits93

/-! Four correlated coupons on the actual common factors. Codex GPT-6,
adapted from private q280 and gunjoh001 8991a39f (Apache-2.0). -/
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 23000
set_option backward.isDefEq.respectTransparency false
namespace Koala6978.Band78A1.SuffixRows93
noncomputable section
open Finset Polynomial
open K1 (I K p)
open K1_14 (Jet Seeds Equation)
open K1_14_1 (CRTLift PoleData)
open K1_14_2 (Ambient)
open K1_14_2_2 (mass)
open H4Late93 (Model Family word)
open WideData (Ext)
open Layer89 (Stage)
open Layer89.SuffixTier93 (Bank Point Above grade)
open Layer89.SuffixTier93.Dir (Basis Holds)
open SuffixCredits93 (charged bank cuts owner q0 point_slope)
open scoped Classical

variable {u : P1.Words} {del : Finset I} {M : Model u del} {Γ : Finset K}
  {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D}

def couponCuts : Fin 5 → List Point := ![[],cuts 1,cuts 2,cuts 3,[]]
def qualifies (R : Rows F Crt) (k : Fin 5) : Prop :=
  ∃ e ∈ couponCuts k, Above e (grade (R.exception k))
def flag (R : Rows F Crt) (k : Fin 5) : Bool := decide (qualifies R k)
abbrev fee (R : Rows F Crt) := SuffixTickets93.rescue (flag R 1) (flag R 2) (flag R 3)

theorem flagged (R : Rows F Crt) (k : Fin 5) :
    SuffixTickets93.flags (flag R 1) (flag R 2) (flag R 3) k = true ↔
      k = 0 ∨ k = 4 ∨ qualifies R k := by
  fin_cases k <;> simp [SuffixTickets93.flags, flag]

private theorem selected (R : Rows F Crt) (k : Fin 5) (h : flag R k = true) : qualifies R k := by
  simpa only [flag,decide_eq_true_eq] using h

private theorem aligned (R : Rows F Crt) (i : Fin 25) (mem : i ∈ charged) :
    let j := helperIndex (.inl i)
    let b := bank (owner i)
    (SuffixTickets93.flags (flag R 1) (flag R 2) (flag R 3) (SuffixTickets93.owner i) = true →
      ∃ e ∈ cuts (owner i), Above e (grade (R.exception j))) ∧
    helperShape j = b.shape ∧ helperOrder j = q0 i ∧
    (∀ Q : Jet, Layer89.SuffixTier93.Dir.band Crt (word M) b.shape
       (Layer89.SuffixTier93.ceiling b.shape (q0 i) M.overhead.toNat) (fun _ => b.side) Q →
         Q ∈ Space Crt j) := by
  simp only [charged,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact ⟨selected R 1,
      rfl,rfl, fun _ h => h⟩
  · exact ⟨selected R 2,
      rfl,rfl, fun _ h => h⟩
  · exact ⟨selected R 3,
      rfl,rfl, fun _ h => h⟩
  · exact ⟨selected R 3,
      rfl,rfl, fun _ h => h⟩

theorem funded (R : Rows F Crt) {S : SuffixHistory93.Kept}
    (lo : 2412 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2669)
    (hist : ∀ i k, mass (S i) k ≤ SuffixTickets93.history i k)
    (boost : ∀ i ∈ charged, Boosted R S i) (i : Fin 25) (k : Fin 4) :
    mass (S i) k ≤ SuffixTickets93.raw (flag R 1) (flag R 2) (flag R 3) i k := by
  refine SuffixCredits93.raw_bound hist ?_ i k
  intro n mem useFlag t
  let e : Ext := .inl n
  let j := helperIndex e
  let prep := R.slot j
  let b := bank (owner n)
  obtain ⟨ok,extra⟩ := boost n mem
  obtain ⟨qual,same,eqOrder,incl⟩ := aligned R n mem
  obtain ⟨point,pointMem,above⟩ := qual useFlag
  have stage : Stage (S n) (R.free e) b.shape := by
    rw [← same]
    exact Layer89.makeStage (fun _ h => ⟨(ok _ h).1,(ok _ h).2.1⟩)
      (by fin_cases n <;> decide) (prep.free_ne e) (prep.free_caps e) (shape_small e)
      (R.fixedFree e) (fun _ h => (ok _ h).2.2.1.1 e) (fun J h => (extra J h).2.1)
  have nonunit : R.exception j ≠ 1 := by
    intro h
    have pos : 0 < point.j := (show 0 < 1 by decide).trans_le (point_slope _ point pointMem).symm.le
    have w : point.j ≤ (R.exception j).natDegree := above.2.1
    rw [h] at w
    simp at w
    omega
  obtain ⟨ir,sl,us,div⟩ := prep.kind.resolve_left nonunit
  let : UniqueFactorizationMonoid Seeds := MvPolynomial.uniqueFactorizationMonoid (Fin 2)
  let : UniqueFactorizationMonoid Equation := Polynomial.uniqueFactorizationMonoid (D := Seeds)
  let : UniqueFactorizationMonoid Jet := Polynomial.uniqueFactorizationMonoid (D := Equation)
  have nc := Layer89.lower_moving (prep.no_moving e) (copies_pos e)
  have relativelyPrime : IsRelPrime (R.exception j) (R.free e) :=
    ir.isRelPrime_iff_not_dvd.mpr (fun dvd =>
      Layer89.avoid nc ir dvd us sl (div _ prep.helper_mem))
  have small : b.shape.U < p := by
    exact (show ∀ a : Fin 4, (bank a).shape.U < p from by intro a; fin_cases a <;> decide) _
  have basis : Basis (R.free e) Crt (word M) b (fun _ => b.side) (q0 n) (cuts (owner n)) := by
    refine ⟨point,pointMem,R.exception j,SuffixHelper93.bank_ok _,lo,hi,Nat.succ_pos _,
      ir.ne_zero,relativelyPrime,above,Layer89.SuffixTier93.Dir.forced (by omega) small ir us ?_⟩
    exact fun Q inside => div Q (incl Q inside)
  have data : Holds (S n) (R.free e) Crt (word M) b (q0 n) (cuts (owner n)) (R.helper j) := by
    refine ⟨basis,stage,prep.free_ne e,?_,nc,?_,?_⟩
    · rw [← same]
      exact R.helper_caps _ _ prep.helper_mem
    · rw [← eqOrder]
      exact fun J h => (extra J h).1
    · rw [← same]
      exact fun J h => (extra J h).2.2
  exact SuffixCredits93.discount n mem data (prep.free_caps e)
    (fun _ h => (ok _ h).2.2.2.1) t (hist n t)

#print axioms flagged
#print axioms funded
end
end Koala6978.Band78A1.SuffixRows93

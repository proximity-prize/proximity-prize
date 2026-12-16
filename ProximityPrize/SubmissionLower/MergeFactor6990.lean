import ProximityPrize.SubmissionLower.MiddlePacket6990
import ProximityPrize.SubmissionLower.AxisFactor89
import ProximityPrize.SubmissionLower.AxisOwn89
/- Adapted from gunjoh001 8991a39f (Apache 2.0), AxisCost89 and AxisFactor89.
   Apply the marked bound to every irreducible separately. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6978.Band78A1.MiddlePacket6990
open K1 (K I p)
open K1_14 K1_14_3 Polynomial Finset
open K1_14_4 (seedDegree seedDegree_mul)
open KoalaRect (axisDegree)
open Research6969
open Koala6978.ShaveS2Core
open Lower6960.Far6978RescueGeometry (Model Family)
open scoped Classical
noncomputable section

def net (credit e : ℕ) := coeffP e * p - credit

theorem base_pay (credit : ℕ) {x y z : ℕ} (le : y ≤ x) (hi : z ≤ 63) :
    priceS2 z x y ≤ (credit + coeffP 63)*x + net credit z*y + 2*z^2 := by
  unfold priceS2 priceS2Axis
  split
  · exact Nat.zero_le _
  have c := Nat.mul_le_mul_right x (coeffP_mono hi)
  have e : coeffP z * p ≤ credit + net credit z := by unfold net; omega
  have t := Nat.mul_le_mul_right y e
  rw [add_mul] at t
  have v := Nat.mul_le_mul_left credit le
  have u : (max 3 z - 1)*z ≤ 2*z^2 := by
    have h : max 3 z - 1 ≤ 2*z := by omega
    exact (Nat.mul_le_mul_right z h).trans (by rw [pow_two,mul_assoc])
  rw [mul_add,← mul_assoc,add_mul]
  omega

variable {u : P1.Words} {del : Finset I} {M : Model u del} {Γ : Finset K} {F : Family M Γ}

theorem recursive_pay (credit : ℕ) (L : ℕ → ℕ) (n : ℕ) (hn : n ≤ 63)
    (sup : ∀ a b, a+b ≤ n → L a + L b ≤ L (a+b))
    (hi : M.overhead.toNat ≤ 2619) (k : ℕ) {J : Equation} {T : Finset K}
    (sub : T ⊆ Γ) (prim : J.IsPrimitive)
    (sep : (J.map (algebraMap Seeds SeedField)).Separable)
    (dg : J.natDegree ≤ n) (fuel : J.natDegree ≤ k) (sc : seedDegree J ≤ 60000)
    (bound : ∀ H : Equation, H ∣ J → Irreducible H → net credit H.natDegree * axisDegree H 1 ≤ L H.natDegree)
    (roots : ∀ z ∈ T, (J.map (graphEval (M.label z))).eval (atX (F.scalar z)) = 0) :
    T.card ≤ (credit + coeffP 63)*seedDegree J + L J.natDegree + 2*J.natDegree^2 := by
  induction k generalizing J T with
  | zero =>
    have h : J.natDegree = 0 := by omega
    have q := marked_count (F:=F) sub hi J prim sep (by omega) (by rw [h]; simp [K1.p]) roots
    rw [h,priceS2,priceS2Axis,if_pos rfl] at q
    exact q.trans (Nat.zero_le _)
  | succ k ih =>
    by_cases simple : J.natDegree = 0 ∨ Irreducible J
    · have ch := (Nat.mul_le_mul (show 2*J.natDegree-1 ≤ 125 by omega) sc).trans_lt
        (show 125*60000 < p by decide)
      have ct := marked_count (F:=F) sub hi J prim sep (by omega) ch roots
      have b : net credit J.natDegree * axisDegree J 1 ≤ L J.natDegree := by
        rcases simple with eq|ir
        · simp [eq,net,coeffP_zero]
        exact bound J dvd_rfl ir
      exact (ct.trans (base_pay credit (axisDegree_le_seedDegree J 1) (dg.trans hn))).trans
        (Nat.add_le_add_right (Nat.add_le_add_left b _) _)
    push Not at simple
    have nu : ¬ IsUnit J := fun v => simple.1 (natDegree_eq_zero_of_isUnit v)
    obtain ⟨A,B,eq,na,nb⟩ : ∃ A B : Equation, J=A*B ∧ ¬ IsUnit A ∧ ¬ IsUnit B := by
      by_contra! h
      exact simple.2 ⟨nu, fun a b he => or_iff_not_imp_left.mpr (h a b he)⟩
    have ad : A ∣ J := ⟨B,eq⟩
    have bd : B ∣ J := ⟨A,eq.trans (mul_comm ..)⟩
    have ap := isPrimitive_of_dvd prim ad
    have bp := isPrimitive_of_dvd prim bd
    have an : A.natDegree ≠ 0 := fun h => na (JointOwnership.zero_grade_unit ap h)
    have bn : B.natDegree ≠ 0 := fun h => nb (JointOwnership.zero_grade_unit bp h)
    have d : J.natDegree = A.natDegree+B.natDegree := by rw [eq,natDegree_mul ap.ne_zero bp.ne_zero]
    have s : seedDegree J = seedDegree A+seedDegree B := by rw [eq,seedDegree_mul ap.ne_zero bp.ne_zero]
    rw [eq,Polynomial.map_mul] at sep
    let test := fun z => (A.map (graphEval (M.label z))).eval (atX (F.scalar z)) = 0
    have ca := ih (J:=A) ((filter_subset test T).trans sub) ap (sep.of_dvd (dvd_mul_right ..))
      (by omega) (by omega) (by omega) (fun H h => bound H (h.trans ad)) (fun z hz => (mem_filter.mp hz).2)
    have cb := ih (J:=B) ((filter_subset (fun z => ¬test z) T).trans sub) bp (sep.of_dvd (dvd_mul_left ..))
      (by omega) (by omega) (by omega) (fun H h => bound H (h.trans bd)) (by
        intro z hz
        have r := roots z (mem_filter.mp hz).1
        rw [eq,Polynomial.map_mul,eval_mul,mul_eq_zero] at r
        exact r.resolve_left (mem_filter.mp hz).2)
    have sq : 2*A.natDegree^2 + 2*B.natDegree^2 ≤ 2*(A.natDegree+B.natDegree)^2 := by nlinarith
    have both := T.card_filter_add_card_filter_not test
    have add := sup A.natDegree B.natDegree (by omega)
    rw [d,s,mul_add,← both]
    refine (Nat.add_le_add ca cb).trans ?_
    calc
      _ = (credit+coeffP 63)*seedDegree A + (credit+coeffP 63)*seedDegree B +
          (L A.natDegree + L B.natDegree) + (2*A.natDegree^2+2*B.natDegree^2) := by ring
      _ ≤ _ := Nat.add_le_add (Nat.add_le_add_left add _) sq

#print axioms recursive_pay
end
end Koala6978.Band78A1.MiddlePacket6990

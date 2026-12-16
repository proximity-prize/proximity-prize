import ProximityPrize.SubmissionBinaryLower.Binary6402Table4CommonPart0
import ProximityPrize.SubmissionBinaryLower.LinearCertificate
set_option Elab.async false

/-! Normalize the actual 6402 geometric rows and extend a profile by its
exceptional order-two fraction. These are the inputs of the rational checker. -/
namespace ProximityPrize.SubmissionBinaryLower.B6402PriceRows
open B6402LinearCertificate B6402IntFarkas B6402Table4Common
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000

def extend {n : ℕ} (x : Fin n → ℚ) (v : ℚ) (j : Fin (n+1)) : ℚ :=
  if hj : j.val< n then x ⟨j.val,hj⟩ else v

def normalize (t : ℚ) (r : SparseRow) : Row :=
  ⟨r.entries.map (fun e => (e.1,t*(e.2 : ℚ)/(BASE_DEN : ℚ))),
    t*(r.rhsNum : ℚ)/(r.rhsDen : ℚ)⟩

private theorem linearize {n : ℕ} (x : Fin n → ℚ) (ls : List (ℕ × ℚ)) (b : ℚ) :
    lhs ⟨ls,b⟩ x=(ls.map (fun e => if h : e.1< n then e.2*x ⟨e.1,h⟩ else 0)).sum := by
  induction ls with
  | nil => simp [lhs,dot,coeff]
  | cons e es ih =>
    simp only [lhs,dot,coeff,List.map_cons,List.sum_cons,add_mul,Finset.sum_add_distrib] at ih ⊢
    rw [ih]
    congr 1
    by_cases hi : e.1< n
    · rw [dif_pos hi,Finset.sum_eq_single (⟨e.1,hi⟩ : Fin n)]
      · simp
      · intro j _ hne
        have h : e.1≠j.val := fun h => hne (Fin.ext h.symm)
        simp [h]
      · simp
    · rw [dif_neg hi]
      apply Finset.sum_eq_zero
      intro j _
      have h : e.1≠j.val := fun h => hi (h ▸ j.isLt)
      simp [h]




def baseRows (ub eq : Array SparseRow) : Array Row :=
  (ub.map (normalize 1)) ++ ((eq.toList.flatMap fun r => [normalize 1 r,normalize (-1) r]).toArray)


theorem row_lhs {n : ℕ} (r : Row) (x : Fin n → ℚ) :
    lhs r x=(r.entries.map (fun e => if hi : e.1< n then e.2*x ⟨e.1,hi⟩ else 0)).sum := by
  cases r with | mk l b => exact linearize x l b

end ProximityPrize.SubmissionBinaryLower.B6402PriceRows

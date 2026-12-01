import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ScalarAlphabetCount

open scoped BigOperators
set_option autoImplicit false

abbrev p : ℚ := 1482269/2097152
abbrev c : ℚ := (1-p)^2/3

theorem local_two_wrong (x : ℚ) : 2*p*x-p^2+c≤x^2+(1-x)^2/2 := by
  calc
    _ ≤ (2*p*x-p^2+c)+(3*x-2*p-1)^2/6 := le_add_of_nonneg_right (by positivity)
    _ = _ := by unfold c; ring

private theorem sum_bonus {I : Type*} [Fintype I] (s : Finset I) (a : ℚ) [DecidableEq I] :
    (∑ i : I,if i∈s then a else 0)=(s.card:ℚ)*a := by
  rw [←Finset.sum_filter,show Finset.univ.filter (·∈s)=s by ext i; simp,Finset.sum_const,nsmul_eq_mul]

/-- The exceptional-site bound from normalized agreement incidences.
The global upper premise counts all ordered equal-value pairs, including
the diagonal. The exceptional premise comes from at most two wrong values. -/
theorem exceptional_count {I : Type*} [Fintype I] [DecidableEq I]
    (sites : Fintype.card I=2097152) (E B : Finset I) (disjoint : Disjoint E B)
    (x score : I→ℚ)
    (fits : (1482269:ℚ)≤∑ i,x i)
    (pairs : (∑ i,score i)≤(91680*1048575+2097152)/91681)
    (floorScore : ∀ i,(x i)^2≤score i)
    (exceptional : ∀ i∈E,(x i)^2+(1-x i)^2/2≤score i)
    (forced : ∀ i∈B,x i=1) : E.card+3*B.card≤32012 := by
  have per (i : I) : 2*p*x i-p^2+(if i∈E then c else 0)+(if i∈B then 3*c else 0)≤score i := by
    by_cases e : i∈E
    · have ne : i∉B := fun b => Finset.disjoint_left.mp disjoint e b
      rw [ite_eq_left e,ite_eq_right ne,add_zero]
      exact (local_two_wrong (x i)).trans (exceptional i e)
    rw [ite_eq_right e,add_zero]
    by_cases b : i∈B
    · rw [ite_eq_left b]
      calc
        _ = (x i)^2 := by rw [forced i b]; unfold c; ring
        _ ≤ _ := floorScore i
    rw [ite_eq_right b,add_zero]
    nlinarith only [floorScore i,sq_nonneg (x i-p)]
  have sum := Finset.sum_le_sum fun i (_ : i∈Finset.univ) => per i
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,sum_bonus,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,sites] at sum
  by_contra notBound
  have hl : (32013:ℚ)≤(E.card:ℚ)+3*(B.card:ℚ) := by exact_mod_cast (show 32013≤E.card+3*B.card by omega)
  have hS : (2*p)*(1482269:ℚ) ≤ (2*p)*(∑ i,x i) := by
    apply mul_le_mul_of_nonneg_left fits
    unfold p; positivity
  have hcnn : (0:ℚ) ≤ c := by unfold c; positivity
  have hV : c*(32013:ℚ) ≤ c*((E.card:ℚ)+3*(B.card:ℚ)) := mul_le_mul_of_nonneg_left hl hcnn
  norm_num [p,c] at sum pairs hS hV ⊢
  linarith only [sum,pairs,hS,hV]

end ProximityPrize.SubmissionBinaryLower.B6407ScalarAlphabetCount

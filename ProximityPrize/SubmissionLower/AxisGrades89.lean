import ProximityPrize.SubmissionLower.AxisRows89

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 250000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Research6966.AxisWitness89
open Finset Polynomial Module
open K1_14 (Shape Equation L Jet FX Seeds)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (SeedField SeedClosure Surface Parent ProjectedProduct OnSeedFibre OrderAt fibreRow)
open PadeNativeQuotient (Native axis axis_le axis_mul)
open KoalaRect (axisDegree axisDegree_le_iff axisDegree_mul axisDegree_pow)
open scoped Classical
variable {q : Surface} {H F : Equation} {P Q : Jet}
open K1_14_2_2_2_1 (jetDegree jetDegree_le jetDegree_mul jetDegree_C)
open KoalaRect (rectPower rectEvaluated)

open K1_14_4 (finrank_le_grades gradeMap mem_filtered)
open KoalaRect (rank_rect_multiples_le)
variable {b j x y k:ℕ}

theorem grade_bound (V:Submodule FX Jet) (shape:∀ P∈V,Rows P b j x y)
    (n:ℕ) (cap:j+1≤n) (price:ℕ→ℕ)
    (width:∀ P∈V, ∀ i:ℕ, P.natDegree ≤ i→P.coeff i≠0→(P.coeff i).natDegree<price i) :
    finrank FX V ≤ (x+1)*(y+1)*(∑ i∈range n,price i) := by
  rw [mul_sum]
  refine finrank_le_grades (F:=FX) (A:=Equation) V (fun i=>(x+1)*(y+1)*price i) n ?_ ?_
  · intro i

    let T:= (![x,y] : Fin 2 → ℕ)
    have hmul := rank_rect_multiples_le (gradeMap (F:=FX) (A:=Equation) V i).range
      (g:=(1:Equation)) one_ne_zero (a:=price i) (yspent:=0)
      (U:=T) (spent:=fun _=>0) (Nat.zero_le _) (fun _=>Nat.zero_le _) ?_
    · apply hmul.trans
      change (↑((price i-0)*(x+1-0)*(y+1-0)) : Cardinal) ≤ ↑((x+1)*(y+1)*price i)
      exact_mod_cast (show (price i-0)*(x+1-0)*(y+1-0)≤(x+1)*(y+1)*price i by
        simp only [Nat.sub_zero]; exact le_of_eq (by ring))
    · rintro c ⟨⟨P,hP⟩,rfl⟩ nz
      change P.coeff i ≠ 0 at nz
      obtain ⟨pv,hd⟩ := mem_filtered.mp hP
      have pn:P≠0:=by rintro rfl;simp at nz
      have le:P.natDegree ≤ i:=Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt pn).2 hd)
      exact ⟨width P pv i le nz,fun r z=>
        (axisDegree_le_iff ..).mp ((shape P pv).axcap i z) r,one_dvd _⟩
  · intro P pv
    by_cases pn:P=0
    · simp [pn]
    exact (natDegree_lt_iff_degree_lt pn).1 ((Nat.lt_succ_of_le (shape P pv).top).trans_le cap)

theorem row_bound (V:Submodule FX Jet) (shape:∀ P∈V,Rows P b j x y) :
    finrank FX V ≤ (x+1)*(y+1)*(∑ i∈range (j+1), (b+1-i)) := by
  refine grade_bound V shape (j+1) le_rfl (fun i=>b+1-i) ?_
  intro P pv i _ nz
  have z:=(shape P pv).cap i nz
  omega

theorem col_bound (V:Submodule FX Jet) (shape:∀ P∈V,Rows P b j x y) :
    finrank FX V ≤ (b+1)*(x+1)*((y+1)*(j+1)) := by
  have sum:(∑ i∈range (j+1),(b+1-i))≤(j+1)*(b+1) := by
    simpa using sum_le_sum (s:=range (j+1)) (f:=fun i=>b+1-i) (g:=fun _=>b+1)
      (fun i _=>Nat.sub_le ..)
  apply (row_bound V shape).trans
  exact (Nat.mul_le_mul_left _ sum).trans_eq (by ring)

end Research6966.AxisWitness89
end


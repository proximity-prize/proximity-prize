import ProximityPrize.SubmissionLower.AxisOwn89
import ProximityPrize.SubmissionLower.AxisInterp89

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 250000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency true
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

open NativeGraphExceptional (den rhs)
open NativeProjectedWitness (graph_eq)
variable {G:Pade.Row SeedField} {A B:Equation} {d:ℕ}

def slopePoly (A B:Equation) : Jet := C A*Polynomial.X-C B

theorem owns (geo:Parent q) (whole:ProjectedProduct {q} H)
    (N:Native G) (gp:G.primitive) (owner:N.poly∈q.asIdeal)
    (rel:H∣(A*rhs N - B*den N)) : slopePoly A B ∈ q.asIdeal := by
  obtain ⟨R,fac⟩:=rel
  have eq:C (den N)*slopePoly A B = C A*N.poly + C H*C R := by
    rw [←graph_eq N gp,←C_mul,←fac,slopePoly,map_sub,map_mul,map_mul]
    ring
  have m:C (den N)*slopePoly A B ∈ q.asIdeal:=by
    rw [eq]
    exact q.asIdeal.add_mem (Ideal.mul_mem_left _ _ owner)
      (Ideal.mul_mem_right _ _ (whole.vanishes q (mem_singleton_self _)))
  exact (q.isPrime.mem_or_mem m).resolve_left (den_out geo N gp owner)

private theorem cnt {R:Type} [CommRing R] (a b:R) (j:ℕ) :
    (C a * Polynomial.X - C b).coeff j =
       if j=0 then -b else if j=1 then a else 0 := by
  cases j with
  | zero=>simp [coeff_sub,coeff_C_mul]
  | succ j=>cases j <;>simp [coeff_sub,coeff_C_mul]

theorem slope_cap (a:axisDegree A 1 ≤ d) (b:axisDegree B 1 ≤ d) :
    axis (slopePoly A B) 1 ≤ d := by
  apply (axis_le ..).mpr
  intro j i
  have eq:(slopePoly A B).coeff j = if j=0 then -B else if j=1 then A else 0 := cnt A B j
  rw [eq]
  split_ifs
  · simpa only [coeff_neg,MvPolynomial.degreeOf_neg] using (axisDegree_le_iff ..).mp b i
  · exact (axisDegree_le_iff ..).mp a i
  · simp

theorem slope_one (an:A≠0) (B:Equation) : (slopePoly A B).natDegree=1 := by
  apply le_antisymm
  · exact natDegree_sub_le .. |>.trans (by simp [an])
  · apply le_natDegree_of_ne_zero
    have eq:(slopePoly A B).coeff 1 = A := by exact (cnt A B 1).trans (by simp)
    rwa [eq]

theorem checked_slope (geo:Parent q) (whole:ProjectedProduct {q} H)
    (N:Native G) (gp:G.primitive) (owner:N.poly∈q.asIdeal)
    (hz:2100≤axisDegree H 1) :
    ∃ A B:Equation,A≠0 ∧ slopePoly A B ∈ q.asIdeal ∧
       axis (slopePoly A B) 1 ≤ axisDegree H 1/2 := by
  let W:=H.natDegree + axisDegree H 0 + axisDegree H 1 +
    (rhs N).natDegree + axisDegree (rhs N) 0 + axisDegree (rhs N) 1 +
    (den N).natDegree + axisDegree (den N) 0 + axisDegree (den N) 1
  have broad:axisDegree H 1≤W:=by unfold W;omega
  have r:Fits (rhs N) W W W:=by constructor <;>unfold W <;>omega
  have s:Fits (den N) W W W:=by constructor <;>unfold W <;>omega
  have eq:Fits H W W (axisDegree H 1):=by refine ⟨?_,?_,le_rfl⟩ <;>unfold W <;>omega
  obtain ⟨P,Q,a,b,rel,ne⟩:=null_pair (d:=axisDegree H 1/2) whole.primitive.ne_zero broad
    (by omega) r s eq
  have own:=owns geo whole N gp owner rel
  refine ⟨P,Q,?_,own,slope_cap a b⟩
  intro pn
  have qin:C Q∈q.asIdeal:=by simpa [pn,slopePoly] using own
  exact ne.elim (fun h=>h pn) (fun h=>h (small_ground whole qin (by omega)))

end Research6966.AxisWitness89
end


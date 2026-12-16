import ProximityPrize.SubmissionBinaryLower.PrefixForestResultant6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix

open Polynomial
open scoped Classical BigOperators
set_option autoImplicit false

variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]

/-- Adding a regular linear factor to one input has no effect on the
valuation of the original padded resultant. -/
theorem padded_resultant_mul_linear (f g : R[X]) (d e : ℕ) (fn : f≠0)
    (fd : f.natDegree≤d) (gd : g.natDegree≤e) (c : R) (l : ℕ) :
    resultant (f*(X-C c)^l) g (d+l) e =
      resultant f g d e * (g.eval c)^l := by
  let p : R[X] := (X-C c)^l
  have degp : p.natDegree=l := by simp [p,natDegree_pow]
  have fm : (f*p).natDegree=f.natDegree+l := by
    rw [natDegree_mul fn (pow_ne_zero _ (X_sub_C_ne_zero _)),degp]
  let k := d-f.natDegree
  have d₀ : f.natDegree+k=d := Nat.add_sub_of_le fd
  change resultant (f*p) g (d+l) e = _
  calc
    _ = resultant (f*p) g ((f.natDegree+l)+k) e := by congr 1; omega
    _ = (-1)^(e*k)*(g.coeff e)^k*resultant (f*p) g (f.natDegree+l) e :=
      resultant_add_left_deg _ _ _ _ _ fm.le
    _ = (-1)^(e*k)*(g.coeff e)^k*(resultant f g f.natDegree e*(g.eval c)^l) := by
      rw [←degp,resultant_mul_left _ _ _ _ gd,degp]
      exact congrArg (fun a : R => (-1)^(e*k)*(g.coeff e)^k*(resultant f g f.natDegree e*a))
        (resultant_X_sub_C_pow_left c g l e gd)
    _ = _ := by
      rw [←d₀,resultant_add_left_deg _ _ _ _ _ le_rfl]
      ring

/-- The forest may require a higher cap on the first input than the original
Sylvester determinant uses. Pad on a residue where the second input is a unit. -/
theorem forest_resultant_budget_pad_left (π : R) (pn : π≠0)
    (red : R→+*k) (redπ : red π=0) (units : ∀ x,red x≠0→IsUnit x)
    {h n : ℕ} (F : Fin n→JetTree R h)
    (ad : ∀ i,(F i).admissible red)
    (separated : Pairwise fun i j => red (F i).center≠red (F j).center)
    (f g : R[X]) (d e : ℕ) (dp : 0<d) (ep : 0<e)
    (fd : f.natDegree≤d) (gd : g.natDegree≤e)
    (fne : f≠0) (c : R) (reg : IsUnit (g.eval c))
    (fits_e : (∑ i,(F i).mass)≤e)
    (hf : ∀ i,(F i).satisfies π f) (hg : ∀ i,(F i).satisfies π g) :
    π^(∑ i,(F i).squareMass)∣resultant f g d e := by
  let p : R[X] := (X-C c)^e
  have pd : p.natDegree=e := by simp [p,natDegree_pow]
  have le : (f*p).natDegree≤d+e := natDegree_mul_le.trans (by rw [pd]; omega)
  have H := forest_resultant_budget π pn red redπ units F ad separated
    (f*p) g (d+e) e (by omega) ep le gd (by omega) fits_e
    (fun i => JetTree.mul_right π _ _ p (hf i)) hg
  change _ ∣ resultant (f*(X-C c)^e) g (d+e) e at H
  rw [padded_resultant_mul_linear f g d e fne fd gd c e] at H
  exact (IsUnit.dvd_mul_right (reg.pow e)).mp H

end ProximityPrize.SubmissionBinaryLower.B6407Prefix

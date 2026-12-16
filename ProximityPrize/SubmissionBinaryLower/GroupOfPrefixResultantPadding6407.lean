import ProximityPrize.SubmissionBinaryLower.GroupOfPrefixForestResultant6407
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.PowerSeries.Inverse

-- Source unit PrefixForestMap6407.lean
section UnitOfPrefixForestMap6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix

open Polynomial
open scoped Classical BigOperators
set_option autoImplicit false

variable {R S k : Type*} [CommRing R] [IsDomain R]
  [CommRing S] [IsDomain S] [Field k]

def JetTree.map (φ : R→+*S) : {h : ℕ}→ JetTree R h→ JetTree S h
  | 0,t => (φ t.1,t.2)
  | _+1,t => (φ t.1,t.2.1,t.2.2.map (JetTree.map φ))

@[simp] theorem JetTree.map_center (φ : R→+*S) {h : ℕ} (t : JetTree R h) :
    (t.map φ).center=φ t.center := by cases h <;> rfl

@[simp] theorem JetTree.map_mass (φ : R→+*S) {h : ℕ} (t : JetTree R h) :
    (t.map φ).mass=t.mass := by cases h <;> rfl

@[simp] theorem JetTree.map_squareMass (φ : R→+*S) {h : ℕ} (t : JetTree R h) :
    (t.map φ).squareMass=t.squareMass := by
  induction h with
  | zero => rfl
  | succ h ih =>
    change t.2.1^2+((t.2.2.map (JetTree.map φ)).map JetTree.squareMass).sum=_
    rw [List.map_map]
    have e : (JetTree.squareMass ∘ JetTree.map φ : JetTree R h→ℕ)=JetTree.squareMass := by
      funext c
      exact ih c
    rw [e]
    rfl

theorem JetTree.map_admissible (φ : R→+*S) (r : S→+*k) {h : ℕ} (t : JetTree R h)
    (good : t.admissible (r.comp φ)) : (t.map φ).admissible r := by
  induction h with
  | zero => exact good
  | succ h ih =>
    change 0< t.2.1 ∧ ((t.2.2.map (JetTree.map φ)).map JetTree.mass).sum≤ t.2.1 ∧
      (t.2.2.map (JetTree.map φ)).Pairwise (fun a b => r a.center≠r b.center) ∧
      ∀ c∈t.2.2.map (JetTree.map φ),c.admissible r
    refine ⟨good.1,?_,?_,?_⟩
    · rw [List.map_map]
      have e : (JetTree.mass ∘ JetTree.map φ : JetTree R h→ℕ)=JetTree.mass := by
        funext c
        exact JetTree.map_mass φ c
      rw [e]
      exact good.2.1
    · rw [List.pairwise_map]
      simpa only [JetTree.map_center,RingHom.comp_apply] using good.2.2.1
    · intro c hc
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
      exact ih d (good.2.2.2 _ hd)

theorem JetTree.map_satisfies (φ : R→+*S) (π : R) {h : ℕ} (t : JetTree R h)
    (p : R[X]) (hp : t.satisfies π p) : (t.map φ).satisfies (φ π) (p.map φ) := by
  induction h generalizing p with
  | zero =>
    change ClusterCondition (φ π) (φ t.1) 1 t.2 (p.map φ)
    change ClusterCondition π t.1 1 t.2 p at hp
    unfold ClusterCondition at *
    obtain ⟨q,e⟩ := hp
    refine ⟨q.map φ,?_⟩
    have v := congrArg (Polynomial.map φ) e
    rw [map_comp,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,
      Polynomial.map_C,Polynomial.map_C,Polynomial.map_C,Polynomial.map_X,map_pow,map_pow] at v
    simpa only [map_pow,pow_one] using v
  | succ h ih =>
    obtain ⟨q,e,all⟩ := hp
    refine ⟨q.map φ,?_,?_⟩
    · have v := congrArg (Polynomial.map φ) e
      rw [map_comp,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,
        Polynomial.map_C,Polynomial.map_C,Polynomial.map_C,Polynomial.map_X,map_pow] at v
      exact v
    · intro c hc
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
      exact ih d q (all d hd)

end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfPrefixForestMap6407

-- Source unit PrefixResultantPadding6407.lean
section UnitOfPrefixResultantPadding6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix

open Polynomial
open scoped Classical BigOperators
set_option autoImplicit false

variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]

/-- Adding a regular linear factor to one input has no effect on the
valuation of the original padded resultant. -/
theorem padded_resultant_mul_linear (f g : R[X]) (d e : ℕ) (fn : f≠0)
    (fd : f.natDegree≤ d) (gd : g.natDegree≤ e) (c : R) (l : ℕ) :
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
    (red : R→+*k) (redπ : red π=0) (units : ∀ x,red x≠0→ IsUnit x)
    {h n : ℕ} (F : Fin n→ JetTree R h)
    (ad : ∀ i,(F i).admissible red)
    (separated : Pairwise fun i j => red (F i).center≠red (F j).center)
    (f g : R[X]) (d e : ℕ) (dp : 0< d) (ep : 0< e)
    (fd : f.natDegree≤ d) (gd : g.natDegree≤ e)
    (fne : f≠0) (c : R) (reg : IsUnit (g.eval c))
    (fits_e : (∑ i,(F i).mass)≤ e)
    (hf : ∀ i,(F i).satisfies π f) (hg : ∀ i,(F i).satisfies π g) :
    π^(∑ i,(F i).squareMass)∣resultant f g d e := by
  let p : R[X] := (X-C c)^e
  have pd : p.natDegree=e := by simp [p,natDegree_pow]
  have le : (f*p).natDegree≤ d+e := natDegree_mul_le.trans (by rw [pd]; omega)
  have H := forest_resultant_budget π pn red redπ units F ad separated
    (f*p) g (d+e) e (by omega) ep le gd (by omega) fits_e
    (fun i => JetTree.mul_right π _ _ p (hf i)) hg
  change _ ∣ resultant (f*(X-C c)^e) g (d+e) e at H
  rw [padded_resultant_mul_linear f g d e fne fd gd c e] at H
  exact (IsUnit.dvd_mul_right (reg.pow e)).mp H

end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfPrefixResultantPadding6407

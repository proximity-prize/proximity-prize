import ProximityPrize.SubmissionBinaryLower.PrefixNativeRewards6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix

open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2500000
local notation (priority := high) "X" => Polynomial.X

variable {K : Type*} [Field K] [CharP K 2]

/-- Irreducibility of a slope-linear graph equation rules out any
simultaneously vanishing finite spatial fibre. -/
theorem primitive_finite_fibre (f h : BiPoly K) (hn : h≠0)
    (ir : Irreducible (C f+C h*X : ContactPoly K)) (x : K) :
    f.map (evalRingHom x)≠0 ∨ h.map (evalRingHom x)≠0 := by
  by_contra! z
  let a : K[X] := X-C x
  have factor (p : BiPoly K) (pzero : p.map (evalRingHom x)=0) : C a∣p := by
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro j
    apply dvd_iff_isRoot.mpr
    have eq := congrArg (fun q : K[X] => q.coeff j) pzero
    rw [coeff_map,coeff_zero] at eq
    exact eq
  obtain ⟨f',df⟩ := factor f z.1
  obtain ⟨h',dh⟩ := factor h z.2
  have hn' : h'≠0 := by intro hz; exact hn (by rw [dh,hz,mul_zero])
  let a' : ContactPoly K := C (C a : BiPoly K)
  have eq : (C f+C h*X : ContactPoly K)=a'*(C f'+C h'*X) := by
    change _=C (C a : BiPoly K)*_
    rw [df,dh,Polynomial.C_mul,Polynomial.C_mul]
    ring
  rcases ir.isUnit_or_isUnit eq with ha | hb
  · have u := isUnit_C.mp (isUnit_C.mp ha)
    have d := natDegree_eq_zero_of_isUnit u
    have e : a.natDegree=1 := natDegree_X_sub_C x
    omega
  · have d := natDegree_eq_zero_of_isUnit hb
    have c : (C f'+C h'*X : ContactPoly K).coeff 1=h' := by
      rw [coeff_add,coeff_C,coeff_C_mul_X]
      simp
    have zero := coeff_eq_zero_of_natDegree_lt (p := (C f'+C h'*X : ContactPoly K))
      (n := 1) (by omega)
    exact hn' (c.symm.trans zero)

theorem spatial_shift_primitive (f h : BiPoly K) (hn : h≠0)
    (ir : Irreducible (C f+C h*X : ContactPoly K)) (x : K) :
    residue (shiftBi x 0 f)≠0 ∨ residue (shiftBi x 0 h)≠0 := by
  have e (p : BiPoly K) : residue (shiftBi x 0 p)=p.map (evalRingHom x) := by
    unfold residue shiftBi
    simp only [C_0,zero_add,comp_X,map_map]
    congr 1
    apply RingHom.ext
    intro q
    change (q.comp (C x+X)).eval 0=q.eval x
    simp [eval_comp]
  rw [e,e]
  exact primitive_finite_fibre f h hn ir x

end ProximityPrize.SubmissionBinaryLower.B6407Prefix

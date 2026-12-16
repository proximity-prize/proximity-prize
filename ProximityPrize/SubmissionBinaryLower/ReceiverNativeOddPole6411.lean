import ProximityPrize.SubmissionBinaryLower.ReceiverGenericPole6411
import ProximityPrize.SubmissionBinaryLower.ReceiverExteriorPersist6411
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.ReceiverPencil6411
open B6407GradedShear
local notation (priority := high) "X" => Polynomial.X
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000
variable {F L : Type*} [Field F] [Field L] [CharP F 2] [CharP L 2]

/-- With the seed left formal, the leading form, its spatial derivative, and the graded shear
denominator all vanish at an exterior anchor. This applies to every seed by specialization. -/
theorem native_odd_fixed_jet6411 (ι:F→+*L) (a d:F[X][X]) (red:IsReduced a d)
    (G:Finset F) (short:∀ i:ℕ,(a.coeff i).natDegree<G.card) (z:F) (x:L)
    (an:((a.map (evalRingHom z)).map ι)≠0)
    (m:ℕ) (em:((a.map (evalRingHom z)).map ι).rootMultiplicity x=m)
    (odd:m%2=1) (en:2 ≤ m)
    (free:∀ z'∈G,(X-C x)^m∣(a.map (evalRingHom z')).map ι) :
    ((a.map (Polynomial.mapRingHom ι)).eval (C x))=0 ∧
    ((a.derivative.map (Polynomial.mapRingHom ι)).eval (C x))=0 ∧
    ((d.map (Polynomial.mapRingHom ι)).eval (C x))=0 := by
  let j:=Polynomial.mapRingHom ι
  let y : L[X]:=C x
  let t : L[X][X] := X-C y
  have cdiv := generic_divisor_interpolate6411 ι a ((X-C x)^m) G short free
  have ex : t^m∣a.map j := by simpa only [Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C] using cdiv
  obtain ⟨r,ar⟩:=ex
  have sp : (a.map j).map (evalRingHom (ι z))=(a.map (evalRingHom z)).map ι := by
    apply Polynomial.ext
    intro i
    simp only [coeff_map,Polynomial.coe_mapRingHom,Polynomial.coe_evalRingHom,j,eval_map_apply]
  have rx : r.eval y≠0 := by
    intro nz
    have dv := dvd_iff_isRoot.mpr nz
    change t∣r at dv
    have gr : t^(m+1)∣a.map j := by obtain ⟨u,ur⟩:=dv; exact ⟨u,by rw [ar,ur,pow_succ];ring⟩
    have gr' := _root_.map_dvd (Polynomial.mapRingHom (evalRingHom (ι z))) gr
    have gsp : (X-C x)^(m+1)∣(a.map (evalRingHom z)).map ι := by
      rw [←sp]
      simpa only [t,y,Polynomial.coe_mapRingHom,Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,
        Polynomial.map_C,Polynomial.coe_evalRingHom,eval_C] using gr'
    have e := (le_rootMultiplicity_iff an).mpr gsp
    omega
  obtain ⟨g,_,ag,ad⟩:=red.2.2
  have rel : d*a.derivative=d.derivative*a := by rw [ad,ag]; ring
  have mapped := congrArg (Polynomial.map j) rel
  simp only [Polynomial.map_mul,←derivative_map] at mapped
  have e : (d.map j).eval y=0 := log_relation_at_odd6411 (a.map j) (d.map j) r y m odd ar rx mapped
  have ty : t.eval y=0:=by simp [t]
  have dt : t.derivative=1:=by simp [t,derivative_sub]
  have az : (a.map j).eval y=0 := by rw [ar,eval_mul,eval_pow,ty,zero_pow (by omega),zero_mul]
  refine ⟨az,?_,e⟩
  change (a.derivative.map j).eval y=0
  rw [←derivative_map,ar,derivative_mul,derivative_pow,dt,mul_one,eval_add,eval_mul,eval_mul,eval_mul,
    eval_pow,eval_pow,ty,zero_pow (show m-1≠0 by omega),zero_pow (show m≠0 by omega),mul_zero,zero_mul,zero_mul,add_zero]

#print axioms native_odd_fixed_jet6411
end ProximityPrize.SubmissionBinaryLower.ReceiverPencil6411

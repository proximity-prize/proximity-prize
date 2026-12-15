import ProximityPrize.SubmissionBinaryLower.PDCBase47
namespace ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000
noncomputable section
variable {F : Type*} [Field F] [CharP F 2]
variable (s : Coeff F) (u : F) (d : Hasse F)

def q7 (s : Coeff F) (u : F) : F := y7 (plusOne s) u

theorem y67chain (hu : u≠0) : d.d1 (y5 s u)=0 ∧ d.d1 (y6 s u)=d.d1 u*y7 s u := by
  have ht := pow_ne_zero 4 hu
  have e5 : y5 s u*u^4=g1 (lower45 s) u := div_mul_cancel₀ _ ht
  have e6 : y6 s u*u^4=g2 (lower45 s) u := div_mul_cancel₀ _ ht
  have e7 : y7 s u*u^4=g3 (lower45 s) u := div_mul_cancel₀ _ ht
  have v := congrArg d.d1 e5
  have w := congrArg d.d1 e6
  rw [d.m1,(d.pow4 u).1,mul_zero,zero_add,(lower45chain (lower45 s) u d).1] at v
  rw [d.m1,(d.pow4 u).1,mul_zero,zero_add,(lower45chain (lower45 s) u d).2.2.1,←e7,←mul_assoc] at w
  exact ⟨(mul_eq_zero.mp v).resolve_right ht,mul_right_cancel₀ ht w⟩

theorem q7_inv (y : Coeff F) (du : d.d1 u≠0) (inv : g s u*g y u=1) (hu : u≠0) :
    q7 s u*g y u+q6 s u*g1 y u+q5 s u*g2 y u+q4 s u*g3 y u+
      g3 s u*q4 y u+g2 s u*q5 y u+g1 s u*q6 y u+g s u*q7 y u=0 := by
  have w := congrArg d.d1 (inverse_high45 s y u d du inv hu).2
  obtain ⟨s1,_,s3,_,s5,_⟩ := lower45chain s u d
  obtain ⟨r1,_,r3,_,r5,_⟩ := lower45chain y u d
  have h (z : Coeff F) : d.d1 (q5 z u)=0 ∧ d.d1 (q6 z u)=d.d1 u*q7 z u :=
    y67chain (plusOne z) u d hu
  simp only [map_zero,map_add,d.m1,s1,s3,s5,r1,r3,r5,(d.chain s u).1,(d.chain y u).1,
    (h s).1,(h s).2,(h y).1,(h y).2,(q45chain s u d hu).1,(q45chain y u d hu).1,
    zero_mul,mul_zero,add_zero,zero_add] at w
  apply mul_left_cancel₀ du
  linear_combination w

variable (J e : F) (p : Place F)

theorem clear7 (hu : u≠0) (he : e*u=J) :
    let A := e*d.d1 J+J*d.d1 e
    A^11*y7 s u=e^2*d.d1 (A^10*y6 s u) := by
  intro A
  have da : d.d1 (A^10)=0 := by rw [show A^10=(A^5)^2 by ring,d.sq1]
  rw [d.m1,da,zero_mul,add_zero,(y67chain s u d hu).2]
  have aa : e^2*d.d1 u=A := (ratio_chain d J e u he).1
  linear_combination -A^10*(y7 s u)*aa

theorem y7tail {t : F} (hc : Coordinate d t) (ht : t≠0)
    (htv : p.ord t=1 ∨ p.ord t= -1) (hu : e*u=J) (un : u≠0) (hg : g s u≠0)
    {k r x : ℤ} (den : p.lb e k)
    (z : p.lb ((e*d.d1 J+J*d.d1 e)^10*y6 s u/g s u) r)
    (cap : x≤2*k+r-p.ord t) :
    let A := e*d.d1 J+J*d.d1 e
    p.lb (A^11*y7 s u/g s u) x := by
  have gv : p.lb (g s u) (p.ord (g s u)) := Or.inr (le_refl _)
  have zg := z.mul gv
  rw [div_mul_cancel₀ _ hg] at zg
  obtain ⟨r1,_,_,_⟩ := p.jet_bounds d hc ht htv _ _ zg
  dsimp only
  rw [clear7 s u d J e un hu]
  exact (((den.power 2 (by decide)).mul r1).div hg).weaken (by omega)

theorem y7regular {t : F} (hc : Coordinate d t) (ht : t≠0)
    (htv : p.ord t=1) (hu : e*u=J) (un : u≠0)
    (den : p.lb e 0)
    (z : p.lb ((e*d.d1 J+J*d.d1 e)^10*y6 s u) 0) :
    let A := e*d.d1 J+J*d.d1 e
    p.lb (A^11*y7 s u) 0 := by
  have z1 := (p.regular_jets d hc ht htv _ z).1
  dsimp only
  rw [clear7 s u d J e un hu]
  exact ((den.power 2 (by decide)).mul z1).weaken (by decide)

end
end ProximityPrize.SubmissionBinaryLower.FifthJet.Trial

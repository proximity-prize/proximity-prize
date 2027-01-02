import ProximityPrize.SubmissionLower.ShiftLaw20
/-! Projective degree input specialized to equations in triangular coordinates.
The degree of the curve over its plane projection is the minimal polynomial
degree of the third coordinate on that projection. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Shift
open Module Finset MvPolynomial
open scoped Classical
variable{k C E:Type*} [Field k][Field C][Field E][Algebra k C][Algebra k E]
  {p q d l w:ℕ}{F G:MvPolynomial (Fin 5) k}
  {u:Fin 5→ C}{v:Fin 5→E}
local notation "L" => RatFunc k
def shiftMap(z:E)(hz:Transcendental k z):RatFunc k →ₐ[k] E:=
 (IntermediateField.adjoin k ({z}:Set E)).val.comp
  (RatFunc.algEquivOfTranscendental z hz).toAlgHom
theorem t65(z:E)(hz:Transcendental k z):
  shiftMap z hz RatFunc.X=z:=
 RatFunc.algEquivOfTranscendental_X z hz
theorem prod_eval(u:Fin 5→ C)(v:Fin 5→E)(F:MvPolynomial (Fin 5) k):
  aeval (fun i=>(u i,v i)) F=(aeval u F,aeval v F):=by
 have h:(aeval (fun i=>(u i,v i)):MvPolynomial (Fin 5) k →ₐ[k] C×E) =
   (aeval u).prod (aeval v):=by
  ext i
  all_goals simp
 rw[h]
 rfl
theorem t63(hb:Bounds F p q)(hB:0<p+2*q)
  (ht:0<degreeOf 3 F)(hs:Transcendental k (v 3))
  (hC:aeval u F=0)(hE:aeval v F=0)(hc:law F u)
  (hG:plane G v)(hg:aNp G d)(hd:0<d)(hw:w≤l):
  (w+1)*(2*l+2-w)*degreeOf 3 F≤2*(
   finrank k (ag9 k (v 0) (v 1) (v 3) l w 0 (degreeOf 3 F)) +
   ∑i∈range (w+1),ajE l w (p+2*q) (degreeOf 3 F) (d*extent k v) i):=by
 let α:=shiftMap _ (t56 hc ht)
 let β:=shiftMap _ (t6j hG hg hd)
 letI:Algebra L C:=α.toRingHom.toAlgebra
 letI:Algebra L E:=β.toRingHom.toAlgebra
 letI:IsScalarTower k L C:=IsScalarTower.of_algebraMap_eq (fun x=>(α.commutes x).symm)
 letI:IsScalarTower k L E:=IsScalarTower.of_algebraMap_eq (fun x=>(β.commutes x).symm)
 have hu:algebraMap L C RatFunc.X=u 0^2*u 1:=t65 _ (t56 hc ht)
 have hv:algebraMap L E RatFunc.X=v 0^2*v 1:=t65 _ (t6j hG hg hd)
 let a:Fin 5→ C×E:=fun i=>(u i,v i)
 have hh:algebraMap L (C×E) RatFunc.X=a 0^2*a 1:=Prod.ext hu hv
 have hF:aeval a F=0:=by
  unfold a
  rw[prod_eval,hC,hE]
  rfl
 let f:=AlgHom.fst L C E
 let g:=AlgHom.snd L C E
 have h₀:u 0≠0:=fun h=>(t56 hc ht).ne_zero (by rw[h,zero_pow (by decide:2≠0),zero_mul])
 have hP:f (a 0^(2*q)*aeval a (bm1 F))≠0:=by
  unfold a
  rw[prod_eval]
  exact mul_ne_zero (pow_ne_zero _ h₀) (t62 hb ht hc)
 have h₁:=nwe (v:=v) hb
 have h₂:=t61 hb hv hE
 have h₃:Polynomial.aeval (v 3) (edge F p)≠0:=
  fun he=>fBx hb (transcendental_iff.mp hs _ he)
 have h₄:=exchange hB h₁ h₂ h₃ (f3z hG hg hv)
 apply dRb (RatFunc.transcendental_X (K:=k)) hv _ hw
 intro r
 have h₅:=t64 (x:=a 0) (y:=a 3) f g hB ht
  (t57 hc ht hu (r+1)) (t55 hc hb.aNp hu)
  (blv hb hh) (t66 hb hh hF) hP (d*degreeOf 3 F+extent k v)
 exact h₅.trans (Nat.add_le_add_left (Nat.sub_le_sub_left h₄ _) _)
end ahk.Shift

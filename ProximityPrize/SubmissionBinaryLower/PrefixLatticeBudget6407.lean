import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Data.Nat.Choose.Basic
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.Ew
open Polynomial
open scoped Classical BigOperators
set_option maxHeartbeats 1800000
def triangle(n:ℕ):ℕ:=n*(n+1)/2
lemma eip(n:ℕ):2*triangle n=n*(n+1):=by
 unfold triangle
 have a:2∣n*(n+1):=even_iff_two_dvd.mp (Nat.even_mul_succ_self n)
 rw[mul_comm 2,Nat.div_mul_cancel a]
lemma lY7{R V:Type*} [CommRing R] [IsDomain R]
  [Fintype V] [DecidableEq V](π:R)(j:π≠0)(a b:ℕ)
  (S B C D:Matrix V V R)(u v:R)(h:IsUnit u)
  (source:B.det=π^(a)*u)
  (e:C.det=π^(a+b)*v)
  (d:S*B=C*D):
  π^(b)∣S.det:=by
 have g:=congrArg Matrix.det d
 rw[Matrix.det_mul,Matrix.det_mul,source,e,pow_add] at g
 have c:π^a*(S.det*u)=π^a*(π^b*(v*D.det)):=by
  calc
   _=S.det*(π^a*u):=by ring
   _=(π^a*π^b*v)*D.det:=g
   _=_:=by ring
 have f:=mul_left_cancel₀ (pow_ne_zero _ j) c
 obtain⟨unit,rfl⟩:=h
 refine⟨v*D.det*↑unit⁻¹,?_⟩
 calc
  S.det=(S.det*↑unit)*↑unit⁻¹:=by rw[mul_assoc,Units.mul_inv,mul_one]
  _=_:=by rw[f];ring

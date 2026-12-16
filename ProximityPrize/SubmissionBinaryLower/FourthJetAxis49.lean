import ProximityPrize.SubmissionBinaryLower.FourthJetDeck49
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49

open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false

def bcut (q:BiPoly L) (n:ℕ):Prop:= C (X:L[X])^n∣q
lemma bcut.add {p q:BiPoly L} {n:ℕ} (a:bcut p n) (b:bcut q n):bcut (p+q) n:=dvd_add a b
lemma bcut.mul {p q:BiPoly L} {n j:ℕ} (a:bcut p n) (b:bcut q j):bcut (p*q) (n+j):=by
  unfold bcut;rw[pow_add];exact mul_dvd_mul a b
lemma bcut.pow {p:BiPoly L} {n:ℕ} (a:bcut p n) (k:ℕ):bcut (p^k) (k*n):=by
  unfold bcut;rw[Nat.mul_comm,pow_mul];exact pow_dvd_pow_of_dvd a k
lemma bcut.down {p:BiPoly L} {n j:ℕ} (a:bcut p n) (le:j≤ n):bcut p j:=
  dvd_trans (pow_dvd_pow _ le) a
lemma cut.lift {p:L[X]} {n:ℕ} (q:cut p n):bcut (C p) n:=by
  unfold bcut;rw [←map_pow];exact map_dvd C q

lemma bcut.comp {p:BiPoly L} {n:ℕ} (a:bcut p n) (q:BiPoly L):bcut (p.comp q) n:=by
  obtain ⟨r,h⟩:=a
  rw [h,mul_comp,pow_comp,C_comp]; exact dvd_mul_right _ _

lemma bcut.see {p:BiPoly L} {n:ℕ} (a:bcut p n) (j:ℕ):cut (p.coeff j) n:=by
  unfold bcut at a
  rw [←map_pow,C_dvd_iff_dvd_coeff] at a
  exact a j

lemma bcut.ord {p:BiPoly L} {n:ℕ} (a:bcut (blow p) n):OrdinaryOrder p n:=by
  intro i j ij
  have v:=a.see j
  rw [blow_coeff] at v
  have u:=X_pow_dvd_iff.mp v (i+j) (by omega)
  rwa [coeff_X_pow_mul] at u

lemma bcut.offset (p:BiPoly L) (r:L[X]) (n:ℕ) :
    bcut (p.comp (C (X*r)+C (X:L[X])*X)) n ↔ bcut (blow p) n:=by
  constructor
  · intro h
    have e:=h.comp (X-C r)
    rw [comp_assoc,add_comp,C_comp,mul_comp,C_comp,X_comp,map_mul] at e
    rw [show C (X:L[X])*C r+C X*(X-C r)=C X*X by ring] at e
    exact e
  intro h
  have e:=h.comp (X+C r)
  change bcut ((p.comp (C X*X)).comp _) _ at e
  rw [comp_assoc,mul_comp,C_comp,X_comp] at e
  rw [map_mul,←show C (X:L[X])*(X+C r)=C X*C r+C X*X by ring]
  exact e

lemma xcut {P:L[X]} (f:P.eval 0=0):X∣P:=X_dvd_iff.mpr (by rw [coeff_zero_eq_eval_zero];exact f)

namespace Curve.Sect
variable {g:Curve L} {B:ℕ} (s:g.Sect B)

theorem h_j (j:ℕ) (Z':BiPoly L) (sz:bcut Z' j):
    bcut (g.h.comp (C s.P+Z')) (s.M j):=by
  have h:=congrArg (fun p:BiPoly L=>p.comp Z') s.shift_h
  simp only [comp_assoc,add_comp,mul_comp,pow_comp,C_comp,X_comp] at h
  rw [h]
  exact ((s.cutR.lift.down (s.leR j)).add
    (((cutB g.a B).lift.mul (sz.pow 4)).down (s.ca j))).add
      (((cutB g.b B).lift.mul (sz.pow 2)).down (s.cb j))

theorem f_j (j:ℕ) (Z':BiPoly L) (sz:bcut Z' j):
    bcut (g.f.comp (C s.P+Z')+g.h.comp (C s.P+Z')*C s.P.derivative) (s.M j+j-1):=by
  have h:=congrArg (fun p:BiPoly L=>p.comp Z') s.shift_f
  simp only [comp_assoc,add_comp,mul_comp,pow_comp,C_comp,X_comp] at h
  rw [h]
  have aa:=s.ca j;have bb:=s.cb j;have rr:=s.leR j;have dp:=s.cd j;have ep:=s.ce j
  have A:cut g.a (a g B):=cutB _ _
  have B':cut g.b (b g B):=cutB _ _
  have D:cut (g.D s.P) s.d:=cutB _ _
  have E:cut (g.E s.P) s.e:=cutB _ _
  exact ((((s.cutR.deriv.lift.mul sz).down (by omega) |>.add
    ((D.lift.mul (sz.pow 2)).down (by omega))).add
    ((B'.deriv.lift.mul (sz.pow 3)).down (by omega))).add
    ((E.lift.mul (sz.pow 4)).down (by omega))).add
    ((A.deriv.lift.mul (sz.pow 5)).down (by omega))

theorem head_exact {n:ℕ} (fit:s.P.eval 0=0)
    (ex:¬OrdinaryOrder g.f (n+1) ∨ ¬OrdinaryOrder g.h (n+1)):s.m 0≤ n:=by
  by_contra! h
  have en:s.m 0=s.M 1:=by simp [m]
  let Z':BiPoly L:=C (X:L[X])*X
  have sz:bcut Z' 1:=by simp [bcut,Z']
  have hh:=(s.h_j 1 Z' sz).down (show n+1≤ s.M 1 by omega)
  have f':=(s.f_j 1 Z' sz).down (show n+1≤ s.M 1+1-1 by omega)
  have ff:bcut (g.f.comp (C s.P+Z')) (n+1):=(dvd_add_left (dvd_mul_of_dvd_left hh _)).mp f'
  unfold Z' at hh ff
  obtain ⟨r,e⟩:=xcut fit
  rw [e] at hh ff
  exact ex.elim (fun h=>h ((bcut.offset g.f r _).mp ff).ord)
    (fun h=>h ((bcut.offset g.h r _).mp hh).ord)
end Curve.Sect
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
end

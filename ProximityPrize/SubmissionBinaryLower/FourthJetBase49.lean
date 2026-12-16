import ProximityPrize.SubmissionBinaryLower.PackOfFourthOverlay47
import ProximityPrize.SubmissionBinaryLower.FourthValuation49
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

structure Curve (L:Type) [Field L] where
  a : L[X]
  b : L[X]
  c : L[X]
  u : L[X]
  v : L[X]
  w : L[X]

namespace Curve
variable (g:Curve L)
def h : BiPoly L := C g.a*X^4+C g.b*X^2+C g.c
def f : BiPoly L := C g.a.derivative*X^5+C g.u*X^4+C g.b.derivative*X^3+
  C g.v*X^2+C g.c.derivative*X+C g.w
def E (p:L[X]) := g.u+(g.a*p).derivative
def D (p:L[X]) := g.v+(g.b*p).derivative

theorem h_add (p z:L[X]) :
    g.h.eval (p+z)=g.h.eval p+g.a*z^4+g.b*z^2 := by
  simp only [h,eval_add,eval_mul,eval_pow,eval_X,eval_C,CharTwo.add_sq]
  rw [show (p+z)^4=p^4+z^4 from add_pow_char_pow p z 2 2]; ring

theorem h_eval (p:L[X]) : g.h.eval p=g.a*p^4+g.b*p^2+g.c := by simp [h]
theorem f_eval (p:L[X]) : g.f.eval p=g.a.derivative*p^5+g.u*p^4+g.b.derivative*p^3+
    g.v*p^2+g.c.derivative*p+g.w := by simp [f]

theorem f_shift (p z:L[X]) (eq:g.f.eval p=g.h.eval p*p.derivative) :
    g.f.eval (p+z)+g.h.eval (p+z)*p.derivative =
    (g.h.eval p).derivative*z+g.D p*z^2+g.b.derivative*z^3+g.E p*z^4+g.a.derivative*z^5 := by
  have two : (p+z)^2=p^2+z^2 := CharTwo.add_sq p z
  have four : (p+z)^4=p^4+z^4 := by
    rw [show 4=2*2 by decide,pow_mul,two,CharTwo.add_sq,←pow_mul,←pow_mul]
  have third : (p+z)^3=(p^2+z^2)*(p+z) := by rw [←two];ring
  have fifth : (p+z)^5=(p^4+z^4)*(p+z) := by rw [←four];ring
  have pp:(p^2).derivative=0:=by simp [pow_two,CharTwo.add_self_eq_zero,mul_comm]
  have p4:(p^4).derivative=0:=by rw [show 4=2*2 by decide,pow_mul]; simp [pow_two,CharTwo.add_self_eq_zero,mul_comm]
  have h0:g.f.eval p+g.h.eval p*p.derivative=0:=by rw[eq,CharTwo.add_self_eq_zero]
  rw [g.h_add,g.f_eval,fifth,four,third,two]
  rw [g.f_eval,g.h_eval] at h0
  simp only [g.h_eval,derivative_add,derivative_mul,p4,pp,D,E]
  linear_combination h0

structure Sect (B:ℕ) where
  P : L[X]
  good : g.h.eval P≠0
  eq : g.f.eval P=g.h.eval P*P.derivative
  cap : rootMultiplicity 0 (g.h.eval P)≤ B
end Curve

def ordB (B:ℕ) (p:L[X]) : ℕ := if p=0 then B else rootMultiplicity 0 p
def cut (p:L[X]) (k:ℕ) := (X:L[X])^k∣p

theorem cut_ord {p:L[X]} {n:ℕ} (pn:p≠0) : cut p n ↔ n≤ rootMultiplicity 0 p := by
  rw [le_rootMultiplicity_iff pn,C_0,sub_zero];rfl
theorem cut.toOrd {p:L[X]} {n B:ℕ} (h:cut p n) (le:n≤ B) : n≤ ordB B p := by
  unfold ordB
  split_ifs with z
  · exact le
  exact (cut_ord z).mp h
theorem cut.down {p:L[X]} {n m:ℕ} (h:cut p n) (le:m≤ n) : cut p m :=
  dvd_trans (pow_dvd_pow _ le) h
theorem cutB (p:L[X]) (B:ℕ) : cut p (ordB B p) := by
  unfold ordB; split_ifs with z
  · rw [z];exact dvd_zero _
  exact (cut_ord z).mpr le_rfl
theorem cut.mul {p q:L[X]} {n m:ℕ} (h:cut p n) (k:cut q m) : cut (p*q) (n+m) := by
  unfold cut;rw[pow_add];exact mul_dvd_mul h k
theorem cut.pow {p:L[X]} {n:ℕ} (h:cut p n) (m:ℕ) : cut (p^m) (m*n) := by
  unfold cut; rw [Nat.mul_comm,pow_mul]; exact pow_dvd_pow_of_dvd h m
theorem cut.add {p q:L[X]} {n:ℕ} (h:cut p n) (k:cut q n) : cut (p+q) n := dvd_add h k
theorem cut.deriv {p:L[X]} {n:ℕ} (h:cut p n) : cut p.derivative (n-1) := by
  obtain ⟨q,rfl⟩:=h
  rw [derivative_mul,derivative_X_pow]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)

end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
end

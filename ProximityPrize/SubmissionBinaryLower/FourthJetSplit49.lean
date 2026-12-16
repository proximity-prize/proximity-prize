import ProximityPrize.SubmissionBinaryLower.FourthJetMass49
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

theorem cut.flip {p q:L[X]} {n:ℕ} (h:cut (p+q) n) : cut p n ↔ cut q n := by
  constructor
  · intro hp
    simpa [←add_assoc,CharTwo.add_self_eq_zero] using hp.add h
  · intro hq
    simpa [add_assoc,CharTwo.add_self_eq_zero] using h.add hq

structure Exact (p:L[X]) (k:ℕ) : Prop where
  low : cut p k
  strict : ¬cut p (k+1)

theorem Exact.ne {p:L[X]} {k:ℕ} (h:Exact p k) : p≠0 := by
  intro z; exact h.strict (z ▸ (dvd_zero ((X:L[X])^(k+1))))
theorem Exact.order {p:L[X]} {k:ℕ} (h:Exact p k) : rootMultiplicity 0 p=k := by
  have lo:=(cut_ord h.ne).mp h.low
  have hi:=mt (cut_ord h.ne).mpr h.strict
  omega

theorem Exact.lo {p q:L[X]} {j m k B:ℕ} (h:Exact p j) (c:cut (q*p^m) k)
    (kb:k≤ B+m*j) : k≤ ordB B q+m*j := by
  by_cases z:q=0
  · simpa [ordB,z] using kb
  have R:=(cut_ord (mul_ne_zero z (pow_ne_zero m h.ne))).mp c
  have pw (l:ℕ) : rootMultiplicity 0 (p^l)=l*j:=by
    induction l with
    | zero=>simp
    | succ n ih =>
      rw [pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n h.ne) h.ne),ih,h.order,Nat.succ_mul]
  rw [rootMultiplicity_mul (mul_ne_zero z (pow_ne_zero m h.ne)),pw] at R
  rwa [ordB,ite_eq_right z]

theorem Exact.crit {p q:L[X]} {j m k B:ℕ} (h:Exact p j) (kb:k≤ B+m*j) :
    cut (q*p^m) k ↔ k≤ ordB B q+m*j :=
  ⟨fun c=>h.lo c kb,fun le=>((cutB q B).mul (h.low.pow m)).down le⟩

theorem Exact.branch {p q u v:L[X]} {j k B:ℕ} (h:Exact u j) (g:Exact v j)
    (sum:Exact (u+v) j) (kb:k≤ B+2*j)
    (a:cut (p*u^4+q*u^2) k) (b:cut (p*v^4+q*v^2) k) : k≤ ordB B p+4*j := by
  have kill:cut (p*(u+v)^2) (k-2*j):=by
    have af : cut ((p*u^2+q)*u^2) k:=by convert a using 1;ring
    have bf : cut ((p*v^2+q)*v^2) k:=by convert b using 1;ring
    have aa:= (cutB (p*u^2+q) B).down (show k-2*j≤ ordB B (p*u^2+q) by
      have:=h.lo af kb;omega)
    have bb:= (cutB (p*v^2+q) B).down (show k-2*j≤ ordB B (p*v^2+q) by
      have:=g.lo bf kb;omega)
    rw [CharTwo.add_sq,mul_add]
    simpa [add_add_add_comm (p*u^2) q _ q,CharTwo.add_self_eq_zero] using aa.add bb
  have:=sum.lo kill (show k-2*j≤ B+2*j by omega)
  omega

namespace Curve.Sect
variable {g:Curve L} {B:ℕ}
variable (s t:g.Sect B) {j:ℕ} (same:Exact (s.P+t.P) j)
    (hs:0< s.m j) (ht:0< t.m j)
include same hs ht

theorem hsquare : cut (g.a*(s.P+t.P)^4+g.b*(s.P+t.P)^2) (s.M j+1) := by
  have H:s.M j=t.M j:=s.same t j same.low
  have s0:=s.step j;have t0:=t.step j;have s1:=s.leR (j+1);have t1:=t.leR (j+1)
  have e:=g.h_add s.P (s.P+t.P)
  rw [←add_assoc s.P,CharTwo.add_self_eq_zero,zero_add,add_assoc] at e
  have D:=s.cutR.down (show s.M j+1≤ s.r by omega)
  exact (cut.flip (p:=g.h.eval s.P) (q:=g.a*(s.P+t.P)^4+g.b*(s.P+t.P)^2)
    (n:=s.M j+1) (e ▸ t.cutR.down (by omega))).mp D

theorem fsquare (ha:s.M j< a g B+4*j) (hb:s.M j< b g B+2*j) :
    cut (g.E s.P*(s.P+t.P)^4+g.D s.P*(s.P+t.P)^2) (s.M j+j) := by
  let z:=s.P+t.P
  have H:s.M j=t.M j:=s.same t j same.low
  have s0:=s.step j;have t0:=t.step j;have s1:=s.leR (j+1);have t1:=t.leR (j+1)
  have e:=g.f_shift s.P (s.P+t.P) s.eq
  rw [←add_assoc s.P,CharTwo.add_self_eq_zero,zero_add,t.eq,←mul_add,add_comm t.P.derivative,
    ←derivative_add] at e
  have zd:cut (g.h.eval t.P*z.derivative) (s.M j+j):=(t.cutR.mul same.low.deriv).down (by omega)
  have h0:cut ((g.h.eval s.P).derivative*z) (s.M j+j):=(s.cutR.deriv.mul same.low).down (by omega)
  have ac:cut (g.a.derivative*z^5) (s.M j+j):=by
    have x:cut g.a (a g B):=cutB _ _
    exact (x.deriv.mul (same.low.pow 5)).down (by omega)
  have bc:cut (g.b.derivative*z^3) (s.M j+j):=by
    have x:cut g.b (b g B):=cutB _ _
    exact (x.deriv.mul (same.low.pow 3)).down (by omega)
  have eq:g.E s.P*z^4+g.D s.P*z^2 = g.h.eval t.P*z.derivative+
      (g.h.eval s.P).derivative*z+g.b.derivative*z^3+g.a.derivative*z^5:=by
    dsimp [z]
    rw [e]
    calc
      _ = g.E s.P*(s.P+t.P)^4+g.D s.P*(s.P+t.P)^2 + ((g.h.eval s.P).derivative*(s.P+t.P)+(g.h.eval s.P).derivative*(s.P+t.P))+
         (g.b.derivative*(s.P+t.P)^3+g.b.derivative*(s.P+t.P)^3)+
         (g.a.derivative*(s.P+t.P)^5+g.a.derivative*(s.P+t.P)^5) := by
          simp [CharTwo.add_self_eq_zero]
      _ = _ := by ring
  exact eq.symm ▸ ((zd.add h0).add bc).add ac

end Curve.Sect

end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
end

import ProximityPrize.SubmissionBinaryLower.BlockDarbouxOrdersValue51
set_option autoImplicit false
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section

open B6401ContactKerD

open FifthJet
namespace Sections51
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:Hasse (FractionRing K[X])}
variable (N:Native (F:=K) d)

open Jet51
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p

open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]

namespace Grove

structure Garden (K:Type) [Field K] (I:Type) where
  rows:Finset I
  prev:I→ Stamp K
  node:I→ Stamp K
  link: ∀i∈rows,(prev i).link (node i)
  before: ∀i∈rows,(prev i).mass=0 ∨ ∃j∈rows,node j=prev i
  H:BiPoly K
  sq: ∃W:BiPoly K,H=W^2

namespace Garden
variable {I:Type} (p:Garden K I)
def cost:= ∑i∈p.rows,(p.prev i).charge (p.node i)

def serves (R:BiPoly K) (y z:E) (m t:ℕ):=
  ∃i∈p.rows,let s:=p.node i
    s.mass=m∧s.t=t∧high s.depth (y-φ s.P) ∧
    high (2*s.r) (V(y) R+V(y) s.W)∧high (2*s.t) (z+V(y) (p.H*R)+V(y) s.G)

theorem reserve (F:Box K M) (sm:smooth F) (R:BiPoly K):
    Budget K p.cost (fun u=>∀(y z:E) (m t:ℕ),p.serves R y z m t→
      ∀j:Fin 3,high (2*(m-j.val*t)) (vals F u y (V(y) R) z j)):=by
  refine (forest p.rows p.prev p.node (tilt F p.H R)
    (sm.tilt R p.sq) p.link p.before).map ?_
  intro u hu y z m t served j
  obtain ⟨i,hi,rfl,rfl,hy,hr,ht⟩:=served
  rw [←valsTilt F p.H R u y z]
  exact (p.node i).finish (hu i hi) hy hr ht j

end Garden

end Grove

end Sections51

end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 90000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section

open B6401ContactKerD

open FifthJet
namespace Sections51
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:Hasse (FractionRing K[X])}
variable (N:Native (F:=K) d)

open Jet51
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p

open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]

namespace Grove

namespace high
variable {u v:FractionRing K[X]} {i j k:ℕ}

omit [CharP K 2] in
theorem cancel {b:K[X]} (bn:b.eval 0≠0) (h:high i (φ b*u)):high i u:=by
  obtain ⟨a,c,cn,e⟩:=h
  exact ⟨a,c*b,by rw [eval_mul];exact mul_ne_zero cn bn,by rw [map_mul,mul_assoc,e]⟩

omit [CharP K 2] in
theorem sub (a:high i u) (b:high i v):high i (u-v):=by
  obtain ⟨c,e,en,y⟩:=b
  have bn:high i (-v):=⟨-c,e,en,by rw [mul_neg,y,mul_neg,map_neg]⟩
  rw [sub_eq_add_neg];exact a.add bn

omit [CharP K 2] in
include N in
theorem reg1 (h:high 0 u):high 0 (d.d1 u):=by
  obtain ⟨a,b,bn,e⟩:=h
  rw [pow_zero,one_mul] at e
  have z:=congrArg d.d1 e
  rw [d.m1,N.map1,N.map1] at z
  apply cancel bn
  rw [eq_sub_of_add_eq z]
  have hh:high 0 u:=⟨a,b,bn,by rw [e,pow_zero,one_mul]⟩
  have ha:=basic (hasseDeriv 1 a)
  have hc:=(basic (hasseDeriv 1 b)).mul hh
  exact ha.sub hc

omit [CharP K 2] in
include N in
theorem reg2 (h:high 0 u):high 0 (d.d2 u):=by
  obtain ⟨a,b,bn,e⟩:=h
  have hh:high 0 u:=⟨a,b,bn,e⟩
  have z:=congrArg d.d2 e
  rw [d.m2,N.map2,N.map1,N.map2] at z
  apply cancel bn
  rw [eq_sub_of_add_eq (eq_sub_of_add_eq z)]
  have ha:=basic (hasseDeriv 2 (X^0*a))
  have hc:=(basic (hasseDeriv 2 b)).mul hh
  have hd:=(basic (hasseDeriv 1 b)).mul (reg1 N hh)
  exact (ha.sub hc).sub hd

omit [CharP K 2] in
theorem haxis (i j:ℕ):high (i-j) (φ (hasseDeriv j (X^i))):=by
  have c:(X:K[X])^(i-j)∣hasseDeriv j (X^i):=by
    rw [X_pow_dvd_iff]
    intro t ht
    rw [hasseDeriv_coeff,coeff_X_pow,ite_eq_right (by omega)]
    simp
  obtain ⟨r,e⟩:=c
  exact ⟨r,1,by rw [eval_one];exact one_ne_zero,by rw [map_one,one_mul,e]⟩

omit [CharP K 2] in
include N in
theorem diff1 (h:high i u):high (i-1) (d.d1 u):=by
  obtain ⟨z,zh,t⟩:=h.split
  rw [t,d.m1,N.map1]
  have a:=((axis (K:=K) i).mul (reg1 N zh)).down (j:=i-1) (by omega)
  have b:=(haxis (K:=K) i 1).mul zh
  rw [Nat.add_zero] at b
  exact a.add b

omit [CharP K 2] in
include N in
theorem diff2 (h:high i u):high (i-2) (d.d2 u):=by
  obtain ⟨z,zh,t⟩:=h.split
  rw [t,d.m2,N.map2,N.map1]
  have a:=((axis (K:=K) i).mul (reg2 N zh)).down (j:=i-2) (by omega)
  have b:=((haxis (K:=K) i 1).mul (reg1 N zh)).down (j:=i-2) (by omega)
  have c:=(haxis (K:=K) i 2).mul zh
  rw [Nat.add_zero] at c
  exact (a.add b).add c
end high

end Grove

end Sections51

end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section

open B6401ContactKerD

open FifthJet
namespace Sections51
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:Hasse (FractionRing K[X])}
variable (N:Native (F:=K) d)

open Jet51
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p

open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]

namespace Grove

namespace high
variable {u v:FractionRing K[X]} {i j k:ℕ}

include N in
theorem bump (a:high (2*i+1) u) (f:d.d1 u=0):high (2*i+2) u:=by
  obtain ⟨z,zh,t⟩:=a.split
  rw [t,pow_succ,map_mul φ,mul_assoc,show 2*i=i*2 by omega,pow_mul,map_pow φ,d.m1,d.sq1,zero_mul,
    add_zero] at f
  have xn:φ (X:K[X])≠0:=(_root_.map_ne_zero_iff φ (IsFractionRing.injective K[X] E)).mpr X_ne_zero
  have nz:φ (X^i)^2≠0:=by rw [map_pow];exact pow_ne_zero _ (pow_ne_zero _ xn)
  have e:=(mul_eq_zero.mp f).resolve_left nz
  rw [d.m1,N.map1,hasseDeriv_one,derivative_X,map_one,one_mul] at e
  have v:high 1 z:=by
    rw [(eq_neg_of_add_eq_zero_right e).trans (CharTwo.neg_eq _)]
    simpa only [pow_one] using ((axis (K:=K) 1).mul (reg1 N zh))
  rw [t]
  exact ((axis (K:=K) _).mul v).down (by omega)

include N in
theorem fourth (a:high (4*i+2) u) (f:d.d2 u=0):high (4*i+4) u:=by
  obtain ⟨z,zh,t⟩:=a.split
  rw [t,pow_add,map_mul φ,mul_assoc,show 4*i=i*4 by omega,pow_mul,map_pow φ,d.m2,
    (d.pow4 _).1,(d.pow4 _).2.1,zero_mul,zero_mul,add_zero,add_zero] at f
  have xn:φ (X:K[X])≠0:=(_root_.map_ne_zero_iff φ (IsFractionRing.injective K[X] E)).mpr X_ne_zero
  have nz:φ (X^i)^4≠0:=by rw [map_pow];exact pow_ne_zero _ (pow_ne_zero _ xn)
  have e:=(mul_eq_zero.mp f).resolve_left nz
  rw [map_pow,d.m2,d.sq1,d.sq2,N.map1,hasseDeriv_one,derivative_X,map_one,one_pow,one_mul,
    zero_mul,add_zero] at e
  have v:high 2 z:=by
    rw [(eq_neg_of_add_eq_zero_right e).trans (CharTwo.neg_eq _)]
    simpa only [map_pow] using ((axis (K:=K) 2).mul (reg2 N zh))
  rw [t]
  exact ((axis (K:=K) _).mul v).down (by omega)

include N in
theorem even (a:high i u) (f:d.d1 u=0):high (2*((i+1)/2)) u:=by
  rcases Nat.even_or_odd i with ⟨j,e⟩|⟨j,e⟩
  · exact a.down (by omega)
  rw [e] at a
  exact (bump N a f).down (by omega)

include N in
theorem turn (a:high (2*i) u) (f:d.d2 u=0):high (4*((i+1)/2)) u:=by
  rcases Nat.even_or_odd i with ⟨j,e⟩|⟨j,e⟩
  · exact a.down (by omega)
  rw [show 2*i=4*j+2 by omega] at a
  exact (fourth N a f).down (by omega)
end high

end Grove

end Sections51

end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 280000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section

open B6401ContactKerD

open FifthJet
namespace Sections51
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:Hasse (FractionRing K[X])}
variable (N:Native (F:=K) d)

open Jet51
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p

open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]

namespace Grove

def tiltAt (mode:Bool) (h:BiPoly K):=if mode then (dXBi h)^2 else 0
def shiftAt (mode:Bool) (h f W:BiPoly K):=
  if mode then (D51 h f W)^2 else (D51 h f W+dXBi h*W)^2
def rRate (k m:ℕ):=(m+k+1)/2
def tRate (mode:Bool) (m r:ℕ):=
  if mode then m+2*(r/2) else 2*((m+r)/2)
def align (d:Hasse E) (mode:Bool) (a b:E):=
  if mode then a^2*d.d2 b else a^2*d.d2 b+d.d1 a^2*b

variable {y u v:FractionRing K[X]} {i k m r:ℕ}
omit [CharP K 2] in
theorem tiltAtSq (mode:Bool) (h:BiPoly K): ∃A:BiPoly K,tiltAt mode h=A^2:=by
  cases mode
  · exact ⟨0,by simp [tiltAt]⟩
  exact ⟨_,rfl⟩

omit [CharP K 2] in
theorem shiftAtSq (mode:Bool) (h f W:BiPoly K): ∃A:BiPoly K,shiftAt mode h f W=A^2:=by
  cases mode <;> exact ⟨_,rfl⟩

include N in
theorem alignEq (p:Plane51 h f) (dy:V(y) f=V(y) h*d.d1 y) (mode:Bool) (W:BiPoly K):
    value51 h f d y+V(y) (tiltAt mode h*R51 h f)+V(y) (shiftAt mode h f W)=
      align d mode (V(y) h) (V(y) (R51 h f)+V(y) (W^2)):=by
  have dh:=(chain N y h).1
  rw [p.hy,map_zero,mul_zero,add_zero] at dh
  rw [evSecond N p y dy]
  cases mode
  · simp only [align,tiltAt,shiftAt,Bool.false_eq_true,ite_false,map_pow,zero_mul,map_zero,
      add_zero,map_add,map_mul,CharTwo.add_sq,evD N y dy,dh,d.sq2]
    ring
  · simp only [align,tiltAt,shiftAt,ite_true,map_pow,map_add,map_mul,evD N y dy,d.sq2]
    linear_combination V(y) (dXBi h)^2*V(y) (R51 h f)*CharTwo.two_eq_zero (R:=E)

include N in
theorem alignFourth (a b:E):d.d2 (align d false a b)=0:=by
  simp only [align,Bool.false_eq_true,ite_false,map_add,d.m2,d.sq1,d.sq2,(iter N b).2.1,
    (iter N a).1,zero_pow (by decide:2≠0),zero_mul,mul_zero,add_zero,zero_add,
    CharTwo.add_self_eq_zero]

include N in
theorem alignHigh (a:high m u) (b:high (2*r) v) (mode:Bool):
    high (2*tRate mode m r) (align d mode u v):=by
  cases mode
  · have x:=(a.pow 2).mul (high.diff2 N b)
    have z:=((high.diff1 N a).pow 2).mul b
    have e:high (2*(m+r-1)) (align d false u v):=
      (x.down (by omega)).add (z.down (by omega))
    have y:=high.turn N e (alignFourth N _ _)
    simp only [tRate,Bool.false_eq_true,ite_false]
    exact y.down (by omega)
  · have v2:=high.diff2 N b
    rw [show 2*r-2=2*(r-1) by omega] at v2
    have x:=high.turn N v2 (iter N v).2.1
    simp only [tRate,ite_true,align]
    exact ((a.pow 2).mul x).down (by omega)

include N in
theorem credits (p:Plane51 h f) (dy:V(y) f=V(y) h*d.d1 y) (mode:Bool) (W:BiPoly K)
    (a:high m (V(y) h)) (b:high (m+k) (V(y) (R51 h f)+V(y) (W^2))):
    high (2*rRate k m) (V(y) (R51 h f)+V(y) (W^2)) ∧
    high (2*tRate mode m (rRate k m))
      (value51 h f d y+V(y) (tiltAt mode h*R51 h f)+V(y) (shiftAt mode h f W)):=by
  have v:=high.even N b (by rw [map_add,evFirst N p _ dy,map_pow,d.sq1,add_zero])
  rw [alignEq N p dy]
  exact ⟨v,alignHigh N a v mode⟩

end Grove

end Sections51

end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section

open B6401ContactKerD

open FifthJet
namespace Sections51
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:Hasse (FractionRing K[X])}
variable (N:Native (F:=K) d)

open Jet51
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p

open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]

namespace Grove

section
def foot (P:K[X]):BiPoly K:=X+C P
def drift (f h:BiPoly K) (P:K[X]):=f+C P.derivative*h
def correction (h f:BiPoly K) (P:K[X]):=
  R51 h f+C X*drift f h P+foot P*h+C X*foot P*dXBi h

structure Gauge (h f:BiPoly K) (P:K[X]) (k m:ℕ):Prop where
  pk:0< k
  a:order P k m h
  b:order P k (m+k-1) (drift f h P)

variable {P Q:K[X]} {i k m r:ℕ}

theorem fix (p:Plane51 h f) (P:K[X])
    (root:∀a:K[X],a.derivative=0→∃z,a=z^2):
    ∃W:BiPoly K,correction h f P=W^2:=by
  have e:(dXBi h).derivative=0:=by rw [←dxy,p.hy,dxzero]
  apply square_of_flat root
  · simp only [correction,foot,drift,map_add,(grad p).2,derivative_mul,derivative_C,
      p.fy,p.hy,e,derivative_X,zero_mul,mul_zero,one_mul,mul_one,add_zero,zero_add]
    linear_combination (h+C X*dXBi h)*CharTwo.two_eq_zero (R:=BiPoly K)
  · have d:P.derivative.derivative=0:=by
      ext n
      rw [coeff_derivative,coeff_derivative,coeff_zero,←Nat.cast_succ,←Nat.cast_succ]
      rcases (show (n+1)%2=0∨(n+1+1)%2=0 by omega) with w|w
      · rw [CharTwo.natCast_eq_mod (n+1),w,Nat.cast_zero,mul_zero]
      rw [CharTwo.natCast_eq_mod (n+1+1),w,Nat.cast_zero,mul_zero,zero_mul]
    simp only [correction,foot,drift,dXBi_add,(grad p).1,dXBi_mul,dxC,dxX,p.fx,
      d,dx2,derivative_X,map_zero,map_one,zero_mul,mul_zero,one_mul,add_zero,zero_add]
    linear_combination (f+C P.derivative*h+C X*C P.derivative*dXBi h+
      (X+C P)*dXBi h)*CharTwo.two_eq_zero (R:=BiPoly K)

omit [CharP K 2] in
theorem order.axis (P:K[X]) (k:ℕ):order P k 1 (C X):=by
  rw [order,chartApply,C_comp,pow_one]

theorem order.foot (P:K[X]) (k:ℕ):order P k k (Grove.foot P):=by
  rw [order,chartApply,Grove.foot,add_comp,X_comp,C_comp,add_right_comm,
    CharTwo.add_self_eq_zero,zero_add]
  exact dvd_mul_right _ _

omit [CharP K 2] in
theorem order.comp (a:order P k m A) (B:BiPoly K):
    C (X^m) ∣ (chart P k A).comp B:=by
  obtain ⟨W,e⟩:=a
  rw [e,mul_comp,C_comp]
  exact dvd_mul_right _ _

omit [CharP K 2] in
theorem cdiv (X A:BiPoly K) (pr:Prime X) (m:ℕ) (a:X^m∣A^2):
    X^((m+1)/2)∣A:=by
  induction m using Nat.strong_induction_on generalizing A with
  | ind m ih=>
    by_cases z:m=0
    · simp [z]
    have d:X∣A:=pr.dvd_of_dvd_pow ((dvd_pow_self X z).trans a)
    by_cases o:m=1
    · rw [o,show (1+1)/2=1 by decide,pow_one]
      exact d
    obtain ⟨B,rfl⟩:=d
    rw [show m=m-2+2 by omega,pow_add,mul_pow,mul_comm (X^(m-2))] at a
    have e:=ih (m-2) (by omega) B ((mul_dvd_mul_iff_left (pow_ne_zero 2 pr.ne_zero)).mp a)
    rw [show (m+1)/2=(m-2+1)/2+1 by omega,pow_succ',mul_dvd_mul_iff_left pr.ne_zero]
    exact e

omit [CharP K 2] in
theorem order.squareCut (a:order P k m (A^2)):order P k ((m+1)/2) A:=by
  rw [order,chartPow,map_pow] at a
  rw [order,map_pow]
  exact cdiv _ _ (Polynomial.prime_C_iff.mpr Polynomial.prime_X) m a

end
section
variable {P Q:K[X]} {i k m r:ℕ}

omit [CharP K 2] in
theorem dxcomp (A B:BiPoly K):
    dXBi (A.comp B)=(dXBi A).comp B+A.derivative.comp B*dXBi B:=by
  induction A using Polynomial.induction_on' with
  | add A H h t=>
    rw [add_comp,dXBi_add,h,t,dXBi_add,map_add,add_comp,add_comp]
    ring
  | monomial n a=>
    rw [←C_mul_X_pow_eq_monomial]
    induction n with
    | zero=>
      rw [pow_zero,mul_one,C_comp,dxC,derivative_C,C_comp,zero_comp,zero_mul,add_zero]
    | succ n ih=>
      rw [pow_succ,←mul_assoc,mul_comp,X_comp,dXBi_mul,ih]
      conv_rhs=> rw [dXBi_mul,dxX,mul_zero,add_zero,derivative_mul,derivative_X,mul_one,
        mul_comp,X_comp,add_comp,mul_comp,X_comp]
      ring

omit [CharP K 2] in
theorem dyChart (P:K[X]) (k:ℕ) (A:BiPoly K):
    (chart P k A).derivative=chart P k A.derivative*C (X^k):=by
  rw [chartApply,derivative_comp,derivative_add,derivative_C,derivative_mul,
    derivative_C,derivative_X,zero_mul,zero_add,zero_add,mul_one,chartApply,mul_comm]

def rot (A:BiPoly K):=C X*dXBi A

theorem dxLift (p:Plane51 h f) (P:K[X]) (k:ℕ) (A:BiPoly K):
    C X*chart P k (D51 h f A) =
      chart P k h*rot (chart P k A)+rot (chart P k (R51 h f))*chart P k A.derivative:=by
  let W:=C P+C (X^k)*X
  rw [D51,map_add,chartMul,chartMul,rot,rot,chartApply P k A,chartApply P k (R51 h f),
    dxcomp,dxcomp,(grad p).1,(grad p).2]
  simp only [chartApply]
  linear_combination -(C X*h.comp W*A.derivative.comp W*dXBi W)*CharTwo.two_eq_zero (R:=BiPoly K)

omit [CharP K 2] in
theorem dxClosed (a:h.derivative=0) (P:K[X]) (k:ℕ):
    rot (chart P k h)=C X*chart P k (dXBi h):=by
  rw [rot,chartApply,dxcomp,a,zero_comp,zero_mul,add_zero,chartApply]

omit [CharP K 2] in
theorem rotRate (a:C (X^m)∣A):C (X^(m+1))∣rot A-(m:BiPoly K)*A:=by
  obtain ⟨B,rfl⟩:=a
  refine ⟨dXBi B,?_⟩
  have t:(X:K[X])*(X^m).derivative=(m:K[X])*X^m:=by
    cases m
    · simp
    · rw [derivative_X_pow,Nat.add_sub_cancel,pow_succ,map_natCast];ring
  have e:=congrArg (C:K[X]→+*BiPoly K) t
  rw [map_mul,map_mul,map_natCast] at e
  rw [rot,dXBi_mul,dxC,pow_succ,map_mul]
  linear_combination B*e

omit [CharP K 2] in
theorem rotVal (a:C (X^m)∣A):C (X^m)∣rot A:=by
  have v:(C (X^m):BiPoly K)∣C (X^(m+1)):=
    by rw [pow_succ,map_mul];exact dvd_mul_right _ _
  have e:=dvd_add (v.trans (rotRate a)) (dvd_mul_of_dvd_right a (m:BiPoly K))
  rw [sub_add_cancel] at e
  exact e

omit [CharP K 2] in
theorem kick (k m:ℕ) (A:BiPoly K)
    (e:C (X^m)∣C (X^k)*A):C (X^(m-k))∣A:=by
  by_cases h:m≤ k
  · rw [Nat.sub_eq_zero_of_le h,pow_zero,map_one];exact one_dvd _
  rw [show m=k+(m-k) by omega,pow_add,map_mul] at e
  exact (mul_dvd_mul_iff_left (C_ne_zero.mpr (pow_ne_zero _ X_ne_zero))).mp e

omit [CharP K 2] in
theorem order.dx (a:order P k m h) (e:h.derivative=0):
    order P k (m-1) (dXBi h):=by
  have v:=rotVal a
  rw [dxClosed e] at v
  exact kick 1 m _ (by rw [pow_one];exact v)

omit [CharP K 2] in
theorem order.dy (a:order P k m A):
    order P k (m-k) A.derivative:=by
  obtain ⟨B,e⟩:=a
  have v:=congrArg derivative e
  rw [dyChart,derivative_mul,derivative_C,zero_mul,zero_add,mul_comm (chart _ _ _)] at v
  exact kick k m _ (by rw [v];exact dvd_mul_right _ _)

end
end Grove
end Sections51
end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 125000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section

open B6401ContactKerD

open FifthJet
namespace Sections51
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:Hasse (FractionRing K[X])}
variable (N:Native (F:=K) d)

open Jet51
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p

open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]

namespace Grove

variable {P Q:K[X]} {i k m r:ℕ}

theorem Gauge.field (g:Gauge h f P k m) (p:Plane51 h f):
    order P k (m+k) (R51 h f+correction h f P):=by
  rw [correction,←add_assoc,←add_assoc,←add_assoc,CharTwo.add_self_eq_zero,zero_add]
  have x:=order.axis P k
  have y:=order.foot P k
  have d:=g.pk
  exact (((x.mul g.b).weaken (by omega)).add ((y.mul g.a).weaken (by omega))).add
    (((x.mul y).mul (g.a.dx p.hy)).weaken (by omega))

theorem Gauge.samefix (g:Gauge h f P k m) (p:Plane51 h f) (W:BiPoly K)
    (e:correction h f P=W^2):order P k (m+k) (R51 h f+W^2):=e ▸ g.field p

omit [CharP K 2] in
theorem order.base {P Q:K[X]} (a:order P k r A) (share:X^k∣Q-P):
    order Q k r A:=rebase P Q k r A share a

omit [CharP K 2] in
theorem Gauge.base (g:Gauge h f P k m) (share:X^k∣Q-P):Gauge h f Q k m:=by
  have a:=g.a.base share
  refine ⟨g.pk,a,?_⟩
  have z:X^(k-1)∣(Q-P).derivative:=by
    rw [X_pow_dvd_iff]
    intro i hi
    rw [coeff_derivative,X_pow_dvd_iff.mp share _ (by omega),zero_mul]
  have z0:order Q k (k-1) (C (Q-P).derivative):=by
    rw [order,chartApply,C_comp]
    obtain ⟨r,e⟩:=z
    rw [e,map_mul]
    exact dvd_mul_right _ _
  rw [show drift f h Q=drift f h P+C (Q-P).derivative*h by
    rw [drift,drift,derivative_sub,map_sub];ring]
  exact (g.b.base share).add ((z0.mul a).weaken (by omega))

theorem Gauge.exchange (g:Gauge h f P k m) (p:Plane51 h f) (X₀ X₁:BiPoly K)
    (a:correction h f P=X₀^2) (b:correction h f Q=X₁^2) (share:X^k∣Q-P):
    order Q k (rRate k m) (X₀+X₁):=by
  have v:=((g.samefix p X₀ a).base share).add ((g.base share).samefix p X₁ b)
  rw [add_add_add_comm,CharTwo.add_self_eq_zero,zero_add,←CharTwo.add_sq] at v
  exact v.squareCut

theorem Gauge.spin (g:Gauge h f P k m) (p:Plane51 h f) (W:BiPoly K)
    (e:correction h f P=W^2):
    C (X^(m+k))∣rot (chart P k (R51 h f)) ∧
       ((m+k)%2=0→ C (X^(m+k+1))∣rot (chart P k (R51 h f))):=by
  have v:=g.samefix p W e
  have d:=rotVal v
  have dv:=rotRate v
  rw [map_add,chartPow,rot,dXBi_add,sqdx,add_zero] at d
  refine ⟨d,fun h0=>?_⟩
  rw [CharTwo.natCast_eq_mod,h0,Nat.cast_zero,zero_mul,sub_zero,map_add,chartPow,rot,
    dXBi_add,sqdx,add_zero] at dv
  exact dv

end Grove

end Sections51

end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 210000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section

open B6401ContactKerD

open FifthJet
namespace Sections51
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:Hasse (FractionRing K[X])}
variable (N:Native (F:=K) d)

open Jet51
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p

open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]

namespace Grove

variable {P Q:K[X]} {i k m r:ℕ}

def sw (mode:Bool) (h f A:BiPoly K):=if mode then D51 h f A else D51 h f A+dXBi h*A
def part (mode:Bool) (h A:BiPoly K):=if mode then h*rot A else rot (h*A)

theorem spinEq (mode:Bool) (p:Plane51 h f) (P:K[X]) (k:ℕ) (A:BiPoly K):
    C X*chart P k (sw mode h f A) =
      part mode (chart P k h) (chart P k A)+rot (chart P k (R51 h f))*chart P k A.derivative:=by
  cases mode
  · have d:rot (chart P k h*chart P k A)=
        rot (chart P k h)*chart P k A+chart P k h*rot (chart P k A):=by
      rw [rot,dXBi_mul,rot,rot];ring
    simp only [sw,part,Bool.false_eq_true,ite_false,map_add,chartMul,mul_add,dxLift p,
      d,dxClosed p.hy]
    ring
  exact dxLift p P k A

omit [CharP K 2] in
theorem combine {A B:BiPoly K} (a:C (X^m)∣A) (b:C (X^r)∣B):
    C (X^(m+r))∣A*B:=by
  rw [pow_add,map_mul]
  exact mul_dvd_mul a b

omit [CharP K 2] in
theorem grow {A:BiPoly K} (a:C (X^m)∣A) (d:r≤ m):C (X^r)∣A:=by
  rw [map_pow] at a ⊢
  exact (pow_dvd_pow _ d).trans a

def evenRate (mode:Bool) (m r:ℕ):=(if mode then r else m+r)%2=0

theorem rotRateEven (a:C (X^m)∣A) (z:m%2=0):
    C (X^(m+1))∣rot A:=by
  have v:=rotRate a
  rw [CharTwo.natCast_eq_mod,z,Nat.cast_zero,zero_mul,sub_zero] at v
  exact v

theorem coeffRate (mode:Bool) (ah:C (X^m)∣h) (aa:C (X^r)∣A):
    C (X^(m+r))∣part mode h A ∧
      (evenRate mode m r→ C (X^(m+r+1))∣part mode h A):=by
  cases mode
  · exact ⟨rotVal (combine ah aa),fun e=>rotRateEven (combine ah aa) e⟩
  exact ⟨combine ah (rotVal aa),fun e=>combine (m:=m) (r:=r+1) ah (rotRateEven aa e)⟩

def tStep (mode:Bool) (k m:ℕ):=
  if (m+k)%2=0 then tRate mode m (rRate k m) else m+rRate k m-1

theorem Gauge.shield (g:Gauge h f P k m) (p:Plane51 h f) (W:BiPoly K)
    (e:correction h f P=W^2) (mode:Bool) (a:order P k (rRate k m) A):
    order P k (tStep mode k m) (sw mode h f A):=by
  let r:=rRate k m
  have t:=g.spin p W e
  have u:=coeffRate (h:=chart P k h) (A:=chart P k A) (m:=m) (r:=r) mode g.a a
  have v:C (X^(r-k))∣chart P k A.derivative:=a.dy
  have low:order P k (m+r-1) (sw mode h f A):=by
    refine kick 1 (m+r) _ ?_
    rw [pow_one,spinEq mode p]
    exact dvd_add u.1 (grow (combine t.1 v) (by omega))
  by_cases z:(m+k)%2=0
  · rw [tStep,ite_eq_left z]
    by_cases q:evenRate mode m r
    · have h0:C (X^(m+r+1))∣C (X^1)*chart P k (sw mode h f A):=by
        rw [pow_one,spinEq mode p]
        exact dvd_add (u.2 q) (grow (combine (t.2 z) v) (by omega))
      apply order.weaken (kick 1 (m+r+1) _ h0)
      unfold r tRate
      split_ifs <;> omega
    apply low.weaken
    unfold r evenRate tRate at *
    split_ifs at * <;> omega
  rw [tStep,ite_eq_right z]
  exact low

end Grove

end Sections51

end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 210000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section

open B6401ContactKerD

open FifthJet
namespace Sections51
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:Hasse (FractionRing K[X])}
variable (N:Native (F:=K) d)

open Jet51
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p

open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]

namespace Grove

variable {P Q:K[X]} {i k m r:ℕ}

structure Patch (h f:BiPoly K) where
  P:K[X]
  depth:ℕ
  height:ℕ
  W:BiPoly K
  good:Gauge h f P depth height
  fix:correction h f P=W^2

namespace Patch
variable (p q:Patch h f)

def stamp (mode:Bool) (mass:ℕ):Stamp K where
  P:=p.P
  depth:=p.depth
  mass:=mass
  t:=tStep mode p.depth p.height
  r:=rRate p.depth p.height
  G:=shiftAt mode h f p.W
  W:=p.W^2

theorem shiftEq (mode:Bool):
    shiftAt mode h f p.W+shiftAt mode h f q.W=(sw mode h f (p.W+q.W))^2:=by
  cases mode
  · simp only [shiftAt,sw,Bool.false_eq_true,ite_false,Dadd,mul_add,←CharTwo.add_sq]
    congr 1;ring
  simp only [shiftAt,sw,ite_true,Dadd,CharTwo.add_sq]

theorem attach (p₀:Plane51 h f) (mode:Bool) (m n:ℕ)
    (step:q.depth=p.depth+1) (share:X^p.depth∣q.P-p.P):
    (p.stamp mode m).link (q.stamp mode n):=by
  have v:=p.good.exchange p₀ p.W q.W p.fix q.fix share
  refine ⟨step,share,?_,?_,shiftAtSq _ _ _ _,⟨q.W,rfl⟩⟩
  · have u:=(p.good.base share).shield p₀ q.W q.fix mode v
    simp only [stamp,sees,p.shiftEq q mode]
    rw [mul_comm 2]
    exact u.pow 2
  simp only [stamp,sees,←CharTwo.add_sq]
  rw [mul_comm 2]
  exact v.pow 2

include N in
theorem marks (p₀:Plane51 h f) (mode:Bool) (y:E)
    (dy:V(y) f=V(y) h*d.d1 y) (hy:high p.depth (y-φ p.P)):
    high (2*rRate p.depth p.height) (V(y) (R51 h f)+V(y) (p.W^2)) ∧
    high (2*tStep mode p.depth p.height)
      (value51 h f d y+V(y) (tiltAt mode h*R51 h f)+V(y) (shiftAt mode h f p.W)):=by
  have a:=high.chartOrder p.good.a hy
  have b:=high.chartOrder (p.good.samefix p₀ p.W p.fix) hy
  rw [map_add] at b
  have c:=credits N p₀ dy mode p.W a b
  refine ⟨c.1,c.2.down ?_⟩
  unfold tStep tRate
  split_ifs <;> omega

end Patch

def empty (K:Type) [Field K]:Stamp K where
  P:=0
  depth:=0
  mass:=0
  t:=0
  r:=0
  G:=0
  W:=0

omit [CharP K 2] in
theorem Patch.root (p:Patch h f) (mode:Bool) (m:ℕ) (step:p.depth=1):
    (empty K).link (p.stamp mode m):=by
  refine ⟨step,?_,?_,?_,shiftAtSq _ _ _ _,⟨p.W,rfl⟩⟩
  · simp [empty]
  · exact order.zero _ _ _
  exact order.zero _ _ _

end Grove

end Sections51

end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section

open B6401ContactKerD

open FifthJet
namespace Sections51
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:Hasse (FractionRing K[X])}
variable (N:Native (F:=K) d)

open Jet51
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p

open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]

namespace Grove

variable {P Q:K[X]} {i k m r:ℕ}
namespace high
variable {a b c:FractionRing K[X]}

include N in
theorem six (u:high 6 b):high 8 (φ (X:K[X])^2*d.d2 b+b):=by
  obtain ⟨z,zh,t⟩:=u.split
  have v:high 8 (φ (X:K[X])^8*d.d2 z):=by
    rw [←map_pow φ]
    exact ((axis (K:=K) 8).mul (reg2 N zh)).down (by decide)
  rw [t,map_pow,show (6:ℕ)=4+2 by decide,pow_add,mul_assoc,d.m2,
    (d.pow4 _).1,(d.pow4 _).2.1,zero_mul,zero_mul,add_zero,add_zero,
    d.m2,d.sq1,d.sq2,N.map1,hasseDeriv_one,derivative_X,map_one,one_pow,one_mul,
    zero_mul,add_zero]
  convert v using 1
  linear_combination (φ (X:K[X])^6*z)*CharTwo.two_eq_zero (R:=E)

include N in
theorem seven (u:high 5 (a+φ (X:K[X])*c)) (v:high 6 b) (w:high 3 c):
    high 14 (a^2*d.d2 b+c^2*b):=by
  have ua:high 14 ((a+φ (X:K[X])*c)^2*d.d2 b):=((u.pow 2).mul (diff2 N v)).down (by decide)
  have wz:high 14 (c^2*(φ (X:K[X])^2*d.d2 b+b)):=((w.pow 2).mul (six N v)).down (by decide)
  have z:=ua.add wz
  convert z using 1
  rw [CharTwo.add_sq]
  linear_combination -(φ (X:K[X])^2*c^2*d.d2 b)*CharTwo.two_eq_zero (R:=E)

end high

end Grove

end Sections51

end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end

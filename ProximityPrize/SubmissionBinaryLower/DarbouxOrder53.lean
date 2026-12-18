import ProximityPrize.SubmissionBinaryLower.BlockDarbouxPushQuota51
import ProximityPrize.SubmissionBinaryLower.DarbouxSlope53
set_option Elab.async false
set_option maxHeartbeats 470000
set_option maxRecDepth 5400
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial B6401ContactKerD FifthJet Sections51 Sections51.Grove B6401KerDOrders B6407Prefix
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {d:Hasse (FractionRing L[X])} (N:Native (F:=L) d)
theorem ordinary53 {g:BiPoly L} {x:L} {y:E}
  (hi:high 1 (y+φ (C x))) (ord:OrdinaryOrder (g.comp (C (C x)+X)) 3):
  high 3 (V(y) g):=by
 rw [←CharTwo.sub_eq_add] at hi
 apply high.chartOrder (P:=C x) (k:=1) _ hi
 have b:=blow_divisible _ _ ord
 change C (X:L[X])^3∣(g.comp (C (C x)+X)).comp (C X*X) at b
 rw [comp_assoc,add_comp,C_comp,X_comp,←map_pow] at b
 rw [order,chartApply,pow_one]
 exact b
theorem van53 {g:BiPoly L} {y:E} (hi:high 1 y) (ord:OrdinaryOrder g 3):
  high 3 (V(y) g):=by
 apply ordinary53 (x:=0)
 ·simpa using hi
 simpa using ord
theorem base53 (x:L) {h:BiPoly L} {a b c:L[X]}
  (src:h=C a*X^4+C b*X^2+C c) (bb:X∣b) (cc:X^3∣h.eval (C x)):
  OrdinaryOrder (h.comp (C (C x)+X)) 3:=by
 have hh:h.comp (C (C x)+X)=C a*X^4+C b*X^2+C (h.eval (C x)):=by
  rw [src,add_comp,add_comp,mul_comp,mul_comp,pow_comp,pow_comp,X_comp,C_comp,C_comp,C_comp,
   show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
  simp only [eval_add,eval_C,eval_mul,eval_pow,eval_X,map_add,map_mul,map_pow]
  ring
 rw [hh]
 have b0:=X_dvd_iff.mp bb
 intro i j hj
 have hju:j≤2:=by omega
 interval_cases j <;> simp only [coeff_add,coeff_C_mul,coeff_X_pow,coeff_C] <;> norm_num
 ·exact X_pow_dvd_iff.mp cc i hj
 ·have : i=0:=by omega
  rw [this];exact b0
theorem deduct53 {g:BiPoly L} {x:L} {y:E} (hi:high 1 (y+φ (C x)))
  (low:X^2∣(g.comp (C (C x)+X)).coeff 1)
  (hp:high 3 (V(y) g)):
  let F:=g.comp (C (C x)+X)
  high 3 (φ (F.coeff 0)+φ (F.coeff 2)*(y+φ (C x))^2):=by
 intro F
 let R:=F+(C (F.coeff 0)+C (F.coeff 2)*X^2)
 have o:OrdinaryOrder R 3:=by
  intro i j ij
  unfold R
  have hju:j≤2:=by omega
  interval_cases j <;> simp only [coeff_add,coeff_C_mul,coeff_X_pow,coeff_C] <;>
   norm_num [CharTwo.add_self_eq_zero]
  exact X_pow_dvd_iff.mp low i (by omega)
 have yv:V(y+φ (C x)) F=V(y) g:=by
  unfold F
  simp only [coe_eval₂RingHom,eval₂_comp,eval₂_add,eval₂_C,eval₂_X]
  rw [add_comm y,←add_assoc,CharTwo.add_self_eq_zero,zero_add]
 have c:=hp.add (van53 hi o)
 unfold R at c
 rw [map_add,yv,←add_assoc,CharTwo.add_self_eq_zero,zero_add] at c
 simpa only [map_add,map_mul,map_pow,coe_eval₂RingHom,eval₂_C,eval₂_X] using c
theorem twice53 {p:L[X]} (u:X^3∣p^2):X^2∣p:=by
 by_cases pn:p=0
 ·simp [pn]
 have h:3≤(p*p).rootMultiplicity 0:=by
  rw [le_rootMultiplicity_iff (mul_ne_zero pn pn),C_0,sub_zero,←pow_two]
  exact u
 rw [rootMultiplicity_mul (mul_ne_zero pn pn)] at h
 simpa using (le_rootMultiplicity_iff (a:=0) pn).mp (show 2≤p.rootMultiplicity 0 by omega)
theorem lead53 (F:BiPoly L) (u:E) (yi:high 1 u)
  (li:high 3 (φ (F.coeff 0)+φ (F.coeff 2)*u^2))
  (fc:X^2∣F.coeff 1) (bad:¬OrdinaryOrder F 3):
  (F.coeff 2).eval 0≠0:=by
 intro z
 have dvd:X^1∣F.coeff 2:=by rw [pow_one,X_dvd_iff,coeff_zero_eq_eval_zero,z]
 have y2:=yi.pow 2
 rw [one_mul] at y2
 have h1:high 1 (φ (F.coeff 2)):=hpoly (i:=1) (P:=F.coeff 2) dvd
 have hu:=h1.mul y2
 rw [show (1:ℕ)+2=3 from rfl] at hu
 have d₀:=li.add hu
 rw [add_assoc,CharTwo.add_self_eq_zero,add_zero] at d₀
 have f0:=unpoly (P:=F.coeff 0) (i:=3) d₀
 apply bad
 intro m v uv
 have hvu:v≤2:=by omega
 interval_cases v
 ·exact X_pow_dvd_iff.mp f0 _ (by omega)
 ·exact X_pow_dvd_iff.mp fc _ (by omega)
 ·exact X_pow_dvd_iff.mp dvd _ (by omega)
theorem sum53 {u v q:E} {P Q A B a b:L[X]}
  (ye:φ Q*u=φ P) (yf:φ B*v=φ A)
  (li:high 3 (φ a+φ b*(u+q)^2)) (lj:high 3 (φ a+φ b*(v+q)^2))
  (nz:b.eval 0≠0):X^2∣P*B-Q*A:=by
 have sq:high 3 ((u+v)^2):=by
  apply divreg nz
  have w:=li.add lj
  rw [add_add_add_comm,CharTwo.add_self_eq_zero,zero_add,←mul_add,
    ←add_pow_char _ _ 2,add_add_add_comm,CharTwo.add_self_eq_zero,add_zero] at w
  exact w
 apply twice53
 apply unpoly
 rw [CharTwo.sub_eq_add,map_pow,map_add,map_mul,map_mul,←ye,←yf,
  show φ Q*u*φ B+φ Q*(φ B*v)=φ (Q*B)*(u+v) by rw [map_mul];ring,mul_pow]
 have hb:=((high.basic (Q*B)).pow 2).mul sq
 rw [zero_mul,zero_add] at hb
 exact hb
include N in
theorem forced53 {I:Type} {P Q:I→ L[X]} {p:I→ℕ} {y:I→ E} {h f:BiPoly L} {x:L} {a b c:L[X]}
  (src:h=C a*X^4+C b*X^2+C c)
  (exactm:¬OrdinaryOrder (f.comp (C (C x)+X)) 3 ∨ ¬OrdinaryOrder (h.comp (C (C x)+X)) 3)
  (fe:(f.comp (C (C x)+X)).coeff 1=((h.comp (C (C x)+X)).coeff 0).derivative)
  (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
  (ye:∀i,φ (Q i)*y i=φ (P i))
  (slo:∀i,V(y i) f=V(y i) h*d.d1 (y i))
  (hit:∀i,p i=if (P i).eval 0=x*(Q i).eval 0 then 1 else 0)
  (bb:X∣b) (cc:X^3∣h.eval (C x)):
  shared53 P Q p:=by
 have ho:=base53 x src bb cc
 let F:=f.comp (C (C x)+X)
 have fc:X^2∣F.coeff 1:=by
  unfold F
  rw [fe,X_pow_dvd_iff]
  intro i hi
  rw [coeff_derivative,ho (i+1) 0 (by omega),zero_mul]
 have pay (i:I) (hi:p i=1):high 1 (y i+φ (C x)) ∧
   high 3 (φ (F.coeff 0)+φ (F.coeff 2)*(y i+φ (C x))^2):=by
  rw [hit] at hi
  split at hi
  case isFalse=>omega
  rename_i e
  obtain ⟨yr,ys⟩:=finiteHit (y:=y i) (P:=P i) (Q:=Q i) (c:=x) (pq i) e (ye i)
  refine ⟨ys,deduct53 (g:=f) (y:=y i) (x:=x) ys fc ?_⟩
  rw [slo]
  apply high.mul (i:=3) (j:=0)
  ·exact ordinary53 (g:=h) (y:=y i) (x:=x) ys ho
  exact (regular12 N yr).1
 intro i j hi hj
 obtain ⟨yi,li⟩:=pay i hi
 obtain ⟨_,lj⟩:=pay j hj
 have nz:=lead53 F _ yi li fc (exactm.resolve_right (fun e=> e ho))
 exact sum53 (q:=φ (C x)) (a:=F.coeff 0) (b:=F.coeff 2) (ye i) (ye j) li lj nz
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end

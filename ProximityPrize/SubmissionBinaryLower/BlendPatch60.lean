import ProximityPrize.SubmissionBinaryLower.BlendLink60
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxVertPrice51
set_option linter.all false

set_option Elab.async false
set_option maxHeartbeats 1120000
set_option maxRecDepth 6800
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial B6401ContactKerD B6407Prefix B6407Prefix.Jet49 FifthJet Sections51 Sections51.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
namespace Blend
local notation "Fr" => FractionRing L[X]
local notation "φ" => algebraMap L[X] Fr
local notation "V("y")" => eval₂RingHom φ y
variable {d:Hasse (FractionRing L[X])} (N:Native (F:=L) d)
include N in
theorem jetVar {A h f J:BiPoly L} {y:Fr} (s:ℕ) (c:L) (ah:h=C X*A+J)
  (yy:high 0 y) (hit:high 1 (y+φ (C c)))
  (ord:high (s+1) (V(y) h)) (res:high (s+2) (V(y) J))
  (slope:V(y) h*d.d1 y=V(y) f):
  high (3*s+4) (V(y) h^3*d.d2 y+V(y) (modQ A f h c)):=by
  have two:=(regular12 N yy).2
  have t:=markTaylor N c hit
  have he:V(y) h=φ X*V(y) A+V(y) J:=by
   simpa only [map_add,map_mul,coe_eval₂RingHom,eval₂_C] using congrArg (V(y)) ah
  have hi:high s (V(y) A):=by
   apply peel
   have ee:φ X*V(y) A=V(y) h+V(y) J:=by
    rw[he,add_assoc,CharTwo.add_self_eq_zero,add_zero]
   rw[ee];exact ord.add (res.down (by omega))
  have rs:=high.mul (high.pow res 2) two
  have hs:=high.mul (high.pow hi 2) t
  have z:=high.mul ord (high.add (high.down rs (show s*2+3≤(s+2)*2+0 by omega)) hs)
  rw[show s+1+(s*2+3)=3*s+4 by omega] at z
  convert z using 1
  rw[modQ,map_mul,map_pow,map_add,map_mul,map_mul,map_add]
  simp only[coe_eval₂RingHom,eval₂_C,eval₂_X] at *
  rw[←slope,he]
  linear_combination (φ X*eval₂ φ y A*eval₂ φ y J*
   (φ X*eval₂ φ y A+eval₂ φ y J)*d.d2 y)*CharTwo.two_eq_zero (R:=Fr)
variable {h f B g:BiPoly L} {a b c:L[X]} {α:L} {m e:ℕ}
theorem peak3 [Fintype I] (src:h=C a*X^4+C b*X^2+C c) (hd:h.natDegree≤4)
 (b0:X∣b) (tag:I→ Prop) (y:I→ Fr) (r:I→ℕ)
 (hy:∀i,tag i→ high 0 (y i)∧high 1 (y i+φ (C α)))
 (ord:∀i,tag i→ high (r i) (V(y i) h)) (pos:∀i,tag i→ 3≤r i)
 (i:I) (hi:tag i) (exact3:¬high 4 (V(y i) h)):
 ∃A J:BiPoly L,A.natDegree≤4∧h=C X*A+J∧∀j,tag j→ high (r j+1) (V(y j) J):=by
 have h0:X∣h.eval (C α):=by
  have t:=valSum src 1 (hy i hi).2 ((ord i hi).down (by have:=pos i hi;omega))
  rw[scalarVal src] at t
  simpa only [pow_one] using unpoly t
 have m3:X^2∣b→ ¬X^4∣h.eval (C α):=by
  intro b2 z
  apply exact3
  have p1:=(hpoly b2).mul ((hy i hi).2.pow 2)
  have p2:=(high.basic a).mul ((hy i hi).2.pow 4)
  have p:=(p1.down (show 4≤_ by decide)).add (p2.down (by decide))
  rw[crossSum src,scalarVal src] at p
  have w:=p.add (hpoly z)
  rwa [add_assoc,CharTwo.add_self_eq_zero,add_zero] at w
 obtain ⟨T,te,peak⟩:=valPeak src b0 m3 tag y r hy ord
 obtain ⟨A,ad,eq⟩:=liftRestCore src hd b0 h0 te
 refine ⟨A,_,ad,eq,?_⟩
 intro j hj
 have q:=(high.basic a).mul (peak j hj)
 rw[zero_add] at q
 simpa only [liftRest,map_mul,map_add,map_pow,coe_eval₂RingHom,eval₂_X,eval₂_C] using q
theorem peak1 (src:h=C a*X^4+C b*X^2+C c) (hd:h.natDegree≤4)
 (tag:I→ Prop) (y:I→ Fr) (r:I→ℕ)
 (hy:∀i,tag i→ high 0 (y i)∧high 1 (y i+φ (C α)))
 (ord:∀i,tag i→ high (r i) (V(y i) h)) (pos:∀i,tag i→ 1≤r i)
 (i:I) (hi:tag i) (exact1:¬high 2 (V(y i) h)):
 ∃A J:BiPoly L,A.natDegree≤4∧h=C X*A+J∧∀j,tag j→ high (r j+1) (V(y j) J):=by
 have h0:X∣h.eval (C α):=by
  have t:=valSum src 1 (hy i hi).2 ((ord i hi).down (pos i hi))
  rw[scalarVal src] at t
  simpa only [pow_one] using unpoly t
 have t:h.map (evalRingHom 0)=(C (a.eval 0))*(X+C α)^4+C (b.eval 0)*(X+C α)^2:=by
  rw[X_dvd_iff,coeff_zero_eq_eval_zero,src] at h0
  simp only[eval_add,eval_mul,eval_C,eval_X,eval_pow] at h0
  have e:c.eval 0=a.eval 0*α^4+b.eval 0*α^2:=by
   rw[add_comm,←CharTwo.sub_eq_add] at h0;exact sub_eq_zero.mp h0
  rw[src]
  simp only[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,map_C,
    coe_evalRingHom,e]
  have sq (p q:L[X]):(p+q)^2=p^2+q^2:=by
   linear_combination (p*q)*CharTwo.two_eq_zero (R:=L[X])
  rw[show (X+C α)^4=((X+C α)^2)^2 by ring,sq,sq,map_add,map_mul,map_mul,map_pow,map_pow];ring
 obtain ⟨A,ad,eq⟩:=splitH_fact hd
 refine ⟨A,_,ad,eq,?_⟩
 intro j hj
 have lo:r j≤1:=by
  by_contra! z
  apply exact1
  have v:high 1 (y i+y j):=by
   have k:=(hy i hi).2.add (hy j hj).2
   rwa [add_add_add_comm,CharTwo.add_self_eq_zero,add_zero] at k
  have u:=((high.basic b).mul (v.pow 2)).add (((high.basic a).mul (v.pow 4)).down (by decide))
  rw[crossSum src] at u
  have k:=u.add ((ord j hj).down (by omega))
  rwa [add_assoc,CharTwo.add_self_eq_zero,add_zero] at k
 rw[splitH,←Polynomial.map_map,t]
 simp only[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,map_C,
   map_mul,map_pow,map_add,coe_eval₂RingHom,eval₂_X,eval₂_C]
 exact (((high.basic (C (a.eval 0))).mul ((hy j hj).2.pow 4)).down (by omega)).add
       (((high.basic (C (b.eval 0))).mul ((hy j hj).2.pow 2)).down (by omega))

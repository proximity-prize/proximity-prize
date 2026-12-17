import ProximityPrize.SubmissionBinaryLower.BlockDarbouxPushQuota51
set_option autoImplicit false
section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 580000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial B6401ContactKerD FifthJet Sections51 Sections51.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {d:Hasse (FractionRing L[X])} (N:Native (F:=L) d)
variable {h f A B g:BiPoly L} {P Q:L[X]} {a m e:ℕ} {y:FractionRing L[X]}

theorem boostSq {b t:L[X]} {v:FractionRing L[X]} {r:ℕ}
    (b0:X∣b) (b1:¬ X^2∣b) (h0:high 1 v)
    (u:high r (φ b*v^2+φ t*v^4)):high (r+1) (v^4):=by
   obtain ⟨p,rfl⟩:=b0
   have pn:p.eval 0≠0:=by
     intro z
     apply b1
     rw [pow_two]
     apply mul_dvd_mul_left
     rwa [X_dvd_iff,coeff_zero_eq_eval_zero]
   have w:high (r-1) (v^2):=by
     have aux(k:ℕ)(hk:k+1≤ r):high k (v^2):=by
       induction k with
       | zero=> exact (h0.pow 2).down (by decide)
       | succ k ih=>
         by_cases small:k+1≤2
         · exact (h0.pow 2).down small
         have v4:high (k+1+1) (φ t*v^4):=by
           rw [show v^4=(v^2)^2 by ring]
           exact ((high.basic t).mul ((ih (by omega)).pow 2)).down (by omega)
         apply divreg pn
         apply peel
         rw [←mul_assoc,←map_mul]
         have z:=(u.down hk).add v4
         rwa [add_assoc (φ _*v^2),CharTwo.add_self_eq_zero,add_zero] at z
     by_cases h:r=0
     · exact (h0.pow 2).down (by omega)
     exact aux _ (by omega)
   by_cases h:r≤3
   · exact (h0.pow 4).down (by omega)
   rw [show v^4=(v^2)^2 by ring]
   exact (w.pow 2).down (by omega)

theorem approxTag (k:ℕ) (u:high 0 y):
    ∃T:L[X],high k (y+φ T):=by
   obtain ⟨p,q,n,z⟩:=id u
   rw [pow_zero,one_mul] at z
   have h:IsCoprime X q:=irreducible_X.coprime_iff_not_dvd.mpr (by
     rw [X_dvd_iff,coeff_zero_eq_eval_zero];exact n)
   obtain ⟨a,b,c⟩:=h.pow_left (m:=k)
   refine ⟨b*p,?_⟩
   have e:y+φ (b*p)=φ (X^k)*φ a*y:=by
     rw [map_mul,←z,←mul_assoc,←map_mul]
     nth_rw 1 [←one_mul y]
     rw [←add_mul,←map_one (algebraMap L[X] E),←map_add]
     have g:1+b*q=X^k*a:=by
       rw [←c,add_assoc,CharTwo.add_self_eq_zero,add_zero,mul_comm]
     rw [g,map_mul]
   rw [e]
   exact (((high.axis k).mul (high.basic a)).mul u).down (by omega)

theorem binSq (v w:FractionRing L[X]):(v+w)^2=v^2+w^2:=by
   linear_combination (v*w)*CharTwo.two_eq_zero (R:=E)
theorem binQu (v w:FractionRing L[X]):(v+w)^4=v^4+w^4:=by
   rw [show (v+w)^4=((v+w)^2)^2 by ring,binSq,binSq];ring

theorem crossSum {a b c:L[X]} (src:h=C a*X^4+C b*X^2+C c) (y z:FractionRing L[X]):
    φ b*(y+z)^2+φ a*(y+z)^4=V(y) h+V(z) h:=by
   rw [binSq,binQu,src]
   simp only [map_add,map_mul,map_pow,coe_eval₂RingHom,eval₂_C,eval₂_X]
   linear_combination (-φ c)*CharTwo.two_eq_zero (R:=E)

theorem valSum {a b c:L[X]} (src:h=C a*X^4+C b*X^2+C c) {y z:FractionRing L[X]}
    (k:ℕ) (u:high k (y+z)) (s:high k (V(y) h)):high k (V(z) h):=by
   have r:=(((high.basic b).mul (u.pow 2)).down (show k≤0+k*2 by omega)).add
      (((high.basic a).mul (u.pow 4)).down (by omega))
   rw [crossSum src] at r
   have w:=s.add r
   rwa [←add_assoc,CharTwo.add_self_eq_zero,zero_add] at w

theorem scalarVal {a b c:L[X]} (src:h=C a*X^4+C b*X^2+C c) (T:L[X]):
    V(φ T) h=φ (h.eval T):=by
   rw [src]
   simp only [map_add,map_mul,map_pow,coe_eval₂RingHom,eval₂_C,eval₂_X,eval_add,eval_mul,eval_C,
     eval_X,eval_pow]

theorem valCubic {a b c:L[X]} {α:L} (src:h=C a*X^4+C b*X^2+C c)
    (b2:X^2∣b) (c4:¬X^4∣h.eval (C α)) (hit:high 1 (y+φ (C α)))
    {r:ℕ} (u:high r (V(y) h)):r≤3:=by
   by_contra fail
   have s:=(hpoly b2).mul (hit.pow 2)
   have t:=(high.basic a).mul (hit.pow 4)
   have z:=s.add t
   rw [crossSum src] at z
   have w:=(u.down (show 2+1*2≤ r by omega)).add z
   rw [←add_assoc (V(y) h),CharTwo.add_self_eq_zero (V(y) h),zero_add,scalarVal src] at w
   exact c4 (unpoly w)

theorem valPeak {I:Type} [Fintype I] {α:L} {a b c:L[X]} (src:h=C a*X^4+C b*X^2+C c)
    (b0:X∣b) (m3:X^2∣b→¬X^4∣h.eval (C α))
    (tag:I→ Prop) (val:I→ FractionRing L[X]) (k:I→ℕ)
    (hy:∀i,tag i→ high 0 (val i)∧high 1 (val i+φ (C α)))
    (ord:∀i,tag i→ high (k i) (V(val i) h)):
    ∃T:L[X],T.eval 0=α ∧ ∀i,tag i→ high (k i+1) ((val i+φ T)^4):=by
   let s:=Finset.univ.filter tag
   by_cases sn:s.Nonempty
   · obtain ⟨i,hi,top⟩:=Finset.exists_max_image s k sn
     have ti:tag i:=(Finset.mem_filter.mp hi).2
     obtain ⟨T,ap⟩:=approxTag (k i+1) (hy i ti).1
     have shift:high 1 (φ (T+C α)):=by
       have hit:=(ap.down (Nat.le_add_left 1 (k i))).add (hy i ti).2
       rw [map_add]
       rw [add_add_add_comm,CharTwo.add_self_eq_zero,zero_add] at hit
       exact hit
     have eq:=unpoly shift
     rw [pow_one,X_dvd_iff,coeff_zero_eq_eval_zero,eval_add,eval_C] at eq
     refine ⟨T,?_,?_⟩
     · rw [←CharTwo.sub_eq_add] at eq
       exact sub_eq_zero.mp eq
     intro j tj
     have w:high 1 (val j+φ T):=by
       rw [map_add,add_comm] at shift
       have s:=(hy j tj).2.add shift
       rwa [←add_assoc,add_assoc (val j),CharTwo.add_self_eq_zero,add_zero] at s
     by_cases b2:X^2∣b
     · have up:=valCubic src b2 (m3 b2) (hy j tj).2 (ord j tj)
       exact (w.pow 4).down (by omega)
     apply boostSq (t:=a) b0 b2 w
     rw [crossSum src]
     exact (ord j tj).add (valSum src _ (ap.down
       (Nat.le.step (top j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,tj⟩))))
         ((ord i ti).down (top j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,tj⟩))))
   refine ⟨C α,eval_C,fun j tj=>?_⟩
   exact (sn ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,tj⟩⟩).elim
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 580000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial B6401ContactKerD FifthJet Sections51 Sections51.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {d:Hasse (FractionRing L[X])} (N:Native (F:=L) d)
variable {h f A B g:BiPoly L} {P Q:L[X]} {a m e:ℕ} {y:FractionRing L[X]}

def liftQ (A f h:BiPoly L) (c:L):=
    A*(C X*f+(X+C (C c))*h)

theorem liftQ_degree (c:L) (ad:A.natDegree≤4) (fd:f.natDegree≤5) (hd:h.natDegree≤4):
    (liftQ A f h c).natDegree≤9:=by
   have r:((X:BiPoly L)+C (C c)).natDegree≤1:=natDegree_add_le _ _ |>.trans (by simp)
   have u:(C (X:L[X])*f).natDegree≤5:=natDegree_mul_le.trans (by rw [natDegree_C];omega)
   have v:(((X:BiPoly L)+C (C c))*h).natDegree≤5:=natDegree_mul_le.trans (by omega)
   exact natDegree_mul_le.trans (Nat.add_le_add ad ((natDegree_add_le _ _).trans (max_le u v)))

include N in
theorem liftJet (s:ℕ) (c:L) (ah:h=C X*A+g)
    (yy:high 0 y) (hit:high 1 (y+φ (C c)))
    (ord:high s (V(y) h)) (res:high (s+1) (V(y) g))
    (slope:V(y) h*d.d1 y=V(y) f):
    high (3*s+2) (φ X*(V(y) h^3*d.d2 y)+V(y) h*V(y) (liftQ A f h c)):=by
   have two:=(regular12 N yy).2
   have t:=markTaylor N c hit
   have he:V(y) h=φ X*V(y) A+V(y) g:=by
     simpa only [map_add,map_mul,coe_eval₂RingHom,eval₂_C] using congrArg (V(y)) ah
   have hi:high s (φ X*V(y) A):=by
     have ee:φ X*V(y) A=V(y) h+V(y) g:=by
       rw [he,add_assoc,CharTwo.add_self_eq_zero,add_zero]
     rw [ee];exact ord.add (res.down (by omega))
   have rs:=high.mul ((high.axis (K:=L) 2).mul res) two
   have hs:=high.mul hi t
   have z:=high.mul (high.pow ord 2) (high.add hs (high.down rs (by omega)))
   rw [show s*2+(s+3)=3*s+2+1 by omega,map_pow] at z
   apply peel
   convert z using 1
   rw [liftQ,map_mul,map_add,map_mul,map_mul,map_add]
   simp only [coe_eval₂RingHom,eval₂_C,eval₂_X] at *
   rw [←slope,he]
   ring

theorem gLiftSize (hd:h.natDegree≤4) (fd:f.natDegree≤5) (ad:A.natDegree≤4)
    (c:L)(r:L[X]) (bd:B.natDegree≤ e) (room:13≤ e):
    (C (X:L[X])*B+h*(C r*liftQ A f h c)).natDegree≤ e:=by
   have v:=(natDegree_C_mul_le r (liftQ A f h c)).trans (liftQ_degree c ad fd hd)
   exact (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans bd)
     (natDegree_mul_le.trans (by omega)))

include N in
theorem recoverJet {r:L[X]} {s k:ℕ} (c:L) (ah:h=C X*A+g)
    (yy:high 0 y) (hit:high 1 (y+φ (C c)))
    (ord:high s (V(y) h)) (res:high (s+1) (V(y) g))
    (slope:V(y) h*d.d1 y=V(y) f)
    (recov:V(y) B=φ r*(V(y) h^3*d.d2 y)) (rk:X^k∣r):
    high (3*s+k+2) (V(y) (C X*B+h*(C r*liftQ A f h c))):=by
   have z:=(hpoly rk).mul (liftJet N s c ah yy hit ord res slope)
   rw [show k+(3*s+2)=3*s+k+2 by omega] at z
   convert z using 1
   rw [map_add,map_mul,map_mul,map_mul,recov]
   simp only [coe_eval₂RingHom,eval₂_C]
   ring
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial B6401ContactKerD FifthJet Sections51 Sections51.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {d:Hasse (FractionRing L[X])} (N:Native (F:=L) d)
variable {h f A B g:BiPoly L} {P Q:L[X]} {a m e:ℕ} {y:FractionRing L[X]}

theorem valForm {k:ℕ} (qn:Q.eval 0≠0) (hn:Q≠0) (ye:φ Q*y=φ P)
    (hd:h.natDegree≤4) (x:X^k∣form h 4 P Q):high k (V(y) h):=by
   have r:=hpoly x
   rw [frmRat h 4 hd hn ye,←map_pow] at r
   exact divreg (by rw [eval_pow];exact pow_ne_zero 4 qn) r

theorem formPay {k:ℕ} (hn:Q≠0) (ye:φ Q*y=φ P)
    (bd:B.natDegree≤ e) (hk:high k (V(y) B)):X^k∣form B e P Q:=by
   apply unpoly
   rw [frmRat B e bd hn ye]
   simpa only [zero_mul,zero_add] using ((high.basic Q).pow e).mul hk

variable {I:Type} {r:L[X]} {Vv:ℕ}

theorem verticalDegree (hd:h.natDegree≤4) (h0:h=C X*A):A.natDegree≤4:=by
   by_cases u:A=0
   · simp [u]
   rw [h0,natDegree_mul (C_ne_zero.mpr X_ne_zero) u,natDegree_C,zero_add] at hd
   exact hd

include N in
theorem verticalFix (α:L) (P Q:I→ L[X]) (k:I→ℕ)
    (hd:h.natDegree≤4) (fd:f.natDegree≤5) (bd:B.natDegree≤ e) (room:13≤ e)
    (hn:∀i,Q i≠0) (pair:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
    (y:I→ FractionRing L[X]) (ye:∀i,φ (Q i)*y i=φ (P i))
    (slo:∀i,V(y i) f=V(y i) h*d.d1 (y i))
    (recov:∀i,V(y i) B=φ r*(V(y i) h^3*d.d2 (y i)))
    (hv:C X∣h) (rk:X^Vv∣r) (kh:∀i,X^(k i)∣form h 4 (P i) (Q i)):
    ∃A:BiPoly L,(0< Vv→ C X∣A)∧(B+h*A).natDegree≤ e ∧
     ∀i,(P i).eval 0=α*(Q i).eval 0→ X^(3*k i+Vv+1)∣form (B+h*A) e (P i) (Q i):=by
   obtain ⟨H,eq⟩:=hv
   have hh:=verticalDegree hd eq
   let D:=C r*(H*(f+(X+C (C α))*H))
   have div:C X*D=C r*liftQ H f h α:=by
     dsimp only [D,liftQ];rw [eq];ring
   have dx:C X*(B+h*D)=C X*B+h*(C r*liftQ H f h α):=by rw [←div];ring
   have deg:(B+h*D).natDegree≤ e:=by
     by_cases z:B+h*D=0
     · simp [z]
     have db:=gLiftSize hd fd hh α r bd room
     rwa [←dx,natDegree_mul (C_ne_zero.mpr X_ne_zero) z,natDegree_C,zero_add] at db
   refine ⟨D,?_,deg,?_⟩
   · intro k0
     have w:(X:L[X])∣r:=dvd_trans (dvd_pow_self _ k0.ne') rk
     exact dvd_mul_of_dvd_left (_root_.map_dvd (C:L[X]→+*L[X][X]) w) _
   intro i hit
   have qn:(Q i).eval 0≠0:=by
     intro z;rw [z,mul_zero] at hit
     exact (pair i).elim (fun h=>h hit) (fun h=>h z)
   obtain ⟨yy,hi⟩:=finiteHit (pair i) hit (ye i)
   apply formPay (hn i) (ye i) deg
   apply peel
   have u:=recoverJet N (s:=k i) α (h:=h) (A:=H) (g:=0) (by rwa [add_zero]) yy hi
     (valForm qn (hn i) (ye i) hd (kh i)) (by rw [map_zero];exact high.vanish _)
      (slo i).symm (recov i) rk
   rw [←dx,map_mul] at u
   simpa only [coe_eval₂RingHom,eval₂_C] using u
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 580000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial B6401ContactKerD FifthJet Sections51 Sections51.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {d:Hasse (FractionRing L[X])} (N:Native (F:=L) d)
variable {h f A B g:BiPoly L} {P Q:L[X]} {a m e:ℕ} {y:FractionRing L[X]}

def liftRest (a T:L[X]):BiPoly L:=C a*(X+C T)^4
theorem liftRestCore {a b c T:L[X]} {α:L} (src:h=C a*X^4+C b*X^2+C c)
    (hd:h.natDegree≤4) (b0:X∣b) (h0:X∣h.eval (C α)) (te:T.eval 0=α):
    ∃A:BiPoly L,A.natDegree≤4∧h=C X*A+liftRest a T:=by
   have b1:b.eval 0=0:=by rwa [X_dvd_iff,coeff_zero_eq_eval_zero] at b0
   rw [X_dvd_iff,coeff_zero_eq_eval_zero,src] at h0
   simp only [eval_add,eval_mul,eval_C,eval_X,eval_pow,b1,zero_mul,add_zero] at h0
   have xr:c.eval 0=a.eval 0*α^4:=by
     rw [add_comm,←CharTwo.sub_eq_add] at h0;exact sub_eq_zero.mp h0
   have h1:(h-liftRest a T).map (evalRingHom 0)=0:=by
     rw [Polynomial.map_sub,src,liftRest]
     simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,map_C,
       coe_evalRingHom,b1,te,xr,map_zero,zero_mul,add_zero]
     have d:((X:L[X])+C α)^4=X^4+C α^4:=by
       have two(z w:L[X]):(z+w)^2=z^2+w^2:=by
         linear_combination (z*w)*CharTwo.two_eq_zero (R:=L[X])
       rw [show (X+C α)^4=((X+C α)^2)^2 by ring,two,two];ring
     rw [d,map_mul,map_pow,mul_add,sub_self]
   have dd:C X∣h-liftRest a T:=by
     rw [C_dvd_iff_dvd_coeff]
     intro i
     rw [X_dvd_iff,coeff_zero_eq_eval_zero,←coe_evalRingHom,←coeff_map,h1,coeff_zero]
   obtain ⟨A,aa⟩:=dd
   refine ⟨A,?_,sub_eq_iff_eq_add.mp aa⟩
   by_cases n:A=0
   · simp [n]
   have dg:(liftRest a T).natDegree≤4:=by
     unfold liftRest
     apply (natDegree_C_mul_le _ _).trans
     have hw:((X:BiPoly L)+C T).natDegree≤1:=(natDegree_add_le _ _).trans (by simp)
     rw [natDegree_pow];omega
   have vb:=(natDegree_sub_le _ _).trans (max_le hd dg)
   rwa [aa,natDegree_mul (C_ne_zero.mpr X_ne_zero) n,natDegree_C,zero_add] at vb

theorem shaveLift {D:BiPoly L} (hd:h.natDegree≤4) (bd:B.natDegree≤ e)
    (e1:(C X*B+h*D).natDegree≤ e) (rk:(C (X:L[X]))^2∣D):
    ∃D':BiPoly L,C X∣D'∧C X*B+h*D=C X*(B+h*D')∧(B+h*D').natDegree≤ e:=by
   obtain ⟨slab,rfl⟩:=rk
   have eq:C X*B+h*((C X)^2*slab)=C X*(B+h*(C X*slab)):=by ring
   refine ⟨_,dvd_mul_right _ _,eq,?_⟩
   by_cases z:B+h*(C X*slab)=0
   · simp [z]
   rwa [eq,natDegree_mul (C_ne_zero.mpr X_ne_zero) z,natDegree_C,zero_add] at e1
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial B6401ContactKerD FifthJet Sections51 Sections51.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {d:Hasse (FractionRing L[X])} (N:Native (F:=L) d)
variable {h f A B g:BiPoly L} {P Q:L[X]} {a m e:ℕ} {y:FractionRing L[X]}

variable {I:Type} [Fintype I] {r a b c:L[X]} {Vv:ℕ}
include N in
theorem regularFix (α:L) (P Q:I→ L[X]) (k:I→ℕ)
    (hd:h.natDegree≤4) (fd:f.natDegree≤5) (bd:B.natDegree≤ e) (room:13≤ e)
    (hn:∀i,Q i≠0) (pair:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
    (y:I→ FractionRing L[X]) (ye:∀i,φ (Q i)*y i=φ (P i))
    (slo:∀i,V(y i) f=V(y i) h*d.d1 (y i))
    (recov:∀i,V(y i) B=φ r*(V(y i) h^3*d.d2 (y i)))
    (src:h=C a*X^4+C b*X^2+C c) (b0:X∣b) (h0:X∣h.eval (C α))
    (m3:X^2∣b→¬X^4∣h.eval (C α))
    (rk:X^Vv∣r) (kh:∀i,X^(k i)∣form h 4 (P i) (Q i)) (v:Vv=0∨2≤ Vv):
    let u:=if Vv=0 then 1 else 0
    ∃A:BiPoly L,(0< Vv→ C X∣A)∧(C (X^u)*B+h*A).natDegree≤ e ∧
     ∀i,(P i).eval 0=α*(Q i).eval 0→ X^(3*k i+Vv+(u+1))∣form (C (X^u)*B+h*A) e (P i) (Q i):=by
   let tag:=fun i=>(P i).eval 0=α*(Q i).eval 0
   have hy (i:I)(hi:tag i):high 0 (y i)∧high 1 (y i+φ (C α)):=finiteHit (pair i) hi (ye i)
   have ho (i:I)(hi:tag i):high (k i) (V(y i) h):=by
     have qn:(Q i).eval 0≠0:=by
       intro zero
       unfold tag at hi
       rw [zero,mul_zero] at hi
       exact (pair i).elim (fun h=>h hi) (fun h=>h zero)
     exact valForm qn (hn i) (ye i) hd (kh i)
   obtain ⟨T,te,peak⟩:=valPeak src b0 m3 tag y k hy ho
   obtain ⟨H,ad,eq⟩:=liftRestCore src hd b0 h0 te
   let D:=C r*liftQ H f h α
   have deg:(C X*B+h*D).natDegree≤ e:=gLiftSize hd fd ad α r bd room
   have raw (i:I) (hi:tag i):high (3*k i+Vv+2) (V(y i) (C X*B+h*D)):=by
     apply recoverJet N α eq (hy i hi).1 (hy i hi).2 (ho i hi) _ (slo i).symm (recov i) rk
     have q:=(high.basic a).mul (peak i hi)
     rw [zero_add] at q
     simpa only [liftRest,map_mul,map_add,map_pow,coe_eval₂RingHom,eval₂_X,eval₂_C] using q
   dsimp only
   by_cases ze:Vv=0
   · rw [if_pos ze,pow_one]
     refine ⟨D,by omega,deg,fun i hi=>formPay (hn i) (ye i) deg (raw i hi)⟩
   rw [if_neg ze,pow_zero,map_one,one_mul]
   have dd:(C (X:L[X]))^2∣D:=by
     have p:(X:L[X])^2∣r:=dvd_trans (pow_dvd_pow _ (show 2≤ Vv by omega)) rk
     rw [←map_pow]
     exact dvd_mul_of_dvd_left (_root_.map_dvd (C:L[X]→+*L[X][X]) p) _
   obtain ⟨U,du,q,deg'⟩:=shaveLift hd bd deg dd
   refine ⟨U,fun _=>du,deg',?_⟩
   intro i hi
   apply formPay (hn i) (ye i) deg'
   apply peel
   have hp:=raw i hi
   rw [q,map_mul] at hp
   simpa only [coe_eval₂RingHom,eval₂_C] using hp
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial B6401ContactKerD FifthJet Sections51 Sections51.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {d:Hasse (FractionRing L[X])} (N:Native (F:=L) d)
variable {h f A B g:BiPoly L} {P Q:L[X]} {a m e:ℕ} {y:FractionRing L[X]}
variable {I:Type} {r:L[X]} {Vv:ℕ}

include N in
theorem thickFix (α:L) (P Q:I→ L[X]) (k:I→ℕ)
    (hd:h.natDegree≤4) (fd:f.natDegree≤5) (bd:B.natDegree≤ e) (room:13≤ e)
    (hn:∀i,Q i≠0) (pair:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
    (y:I→ FractionRing L[X]) (ye:∀i,φ (Q i)*y i=φ (P i))
    (slo:∀i,V(y i) f=V(y i) h*d.d1 (y i))
    (recov:∀i,V(y i) B=φ r*(V(y i) h^3*d.d2 (y i)))
    (hv:4≤ Vv) (rk:X^Vv∣r) (kh:∀i,X^(k i)∣form h 4 (P i) (Q i)):
    ∃A:BiPoly L,(0< Vv→ C X∣A)∧(B+h*A).natDegree≤ e ∧
     ∀i,(P i).eval 0=α*(Q i).eval 0→ X^(3*k i+Vv+1)∣form (B+h*A) e (P i) (Q i):=by
   obtain ⟨p,hp⟩:=rk
   let q:=X^(Vv-2)*p
   have q2:(X:L[X])^2*q=r:=by
     dsimp only [q]
     rw [←mul_assoc,←pow_add,Nat.add_sub_of_le (by omega:2≤ Vv),hp]
   let D:=C q*liftQ h f h α
   have da:D.natDegree≤9:=
     (natDegree_C_mul_le _ _).trans (liftQ_degree α hd fd hd)
   have deg:(B+h*D).natDegree≤ e:=
      (natDegree_add_le _ _).trans (max_le bd (natDegree_mul_le.trans (by omega)))
   refine ⟨D,?_,deg,?_⟩
   · intro _
     have qx:(X:L[X])∣q:=dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
     exact dvd_mul_of_dvd_left (_root_.map_dvd (C:L[X]→+*L[X][X]) qx) _
   intro i hit
   have qn:(Q i).eval 0≠0:=by
     intro z;rw [z,mul_zero] at hit
     exact (pair i).elim (fun h=>h hit) (fun h=>h z)
   obtain ⟨yy,hi⟩:=finiteHit (pair i) hit (ye i)
   apply formPay (hn i) (ye i) deg
   have hh:=valForm qn (hn i) (ye i) hd (kh i)
   have qu:high (Vv-2) (φ q):=hpoly (dvd_mul_right _ _)
   have u:=(qu.mul (hh.pow 3)).mul (markTaylor N α hi)
   rw [show Vv-2+k i*3+3=3*k i+Vv+1 by omega] at u
   convert u using 1
   dsimp only [D,liftQ]
   simp only [_root_.map_add,_root_.map_mul]
   rw [recov,←q2,map_mul,map_pow,slo]
   simp only [coe_eval₂RingHom,eval₂_C,eval₂_X]
   ring
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial B6401ContactKerD FifthJet Sections51 Sections51.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {d:Hasse (FractionRing L[X])} (N:Native (F:=L) d)
include N in
theorem Bench.quote [Infinite L] {I:Type} [Fintype I] [Nonempty I]
    {h H f B:L[X][X]} {e d₀ g:ℕ} {P Q:I→ L[X]}
    {a p:I→ℕ} {x:L} (v:Bench h B e P Q a p x g)
    {z:ℝ} (hz:z=13/2∨z=7)
    (fac:h=C (X^d₀)*H) (pr:H.map (evalRingHom 0)≠0)
    (paint:0< d₀→ Nonempty (Paint P Q p H x d₀))
    {A₄ A₂ A₀ r:L[X]}
    (src:h=C A₄*X^4+C A₂*X^2+C A₀)
    (b0:X∣A₂) (h0:X∣h.eval (C x))
    (fd:f.natDegree≤5) (rk:X^(2*g)∣r)
    (y:I→ FractionRing L[X]) (ye:∀i,φ (Q i)*y i=φ (P i))
    (slo:∀i,V(y i) f=V(y i) h*d.d1 (y i))
    (recov:∀i,V(y i) B=φ r*(V(y i) h^3*d.d2 (y i))):
    scope h B e P Q a p g z≤
      (if 0< d₀ then 2 else 0)+(if X^2∣A₂∧X^4∣h.eval (C x) then debt d₀ else 0):=by
  have kh(i:I):X^(a i)∣form h 4 (P i) (Q i):=by
    rw [v.eq];simpa using pow_rootMultiplicity_dvd (form h 4 (P i) (Q i)) (0:L)
  have div(l:0< d₀):C X∣h:=by
    rw [fac,map_pow]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ l.ne') _
  refine v.settle hz fac pr paint ?_ ?_ src ?_
  · intro l zero α
    obtain ⟨A,_,deg,pay⟩:=verticalFix N α P Q a v.hd.le fd v.bd v.room v.qn v.pq
      y ye slo recov (div l) rk kh
    exact ⟨A,deg,by simpa only [zero,mul_zero,add_zero] using pay⟩
  · intro h
    simp only [PatchFee,pow_zero,map_one,one_mul]
    by_cases l:0< d₀
    · exact verticalFix N x P Q a v.hd.le fd v.bd v.room v.qn v.pq
        y ye slo recov (div l) rk kh
    exact thickFix N x P Q a v.hd.le fd v.bd v.room v.qn v.pq
      y ye slo recov (by omega) rk kh
  · intro m
    exact regularFix N x P Q a v.hd.le fd v.bd v.room v.qn v.pq
      y ye slo recov src b0 h0 m rk kh (by omega)
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial B6401ContactKerD FifthJet Sections51 Sections51.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {I:Type} {w G H J e:ℕ} {g h B:L[X][X]} {P Q:I→ L[X]}
variable (v:Frame w G H J e g h B P Q)
namespace Frame
include v
theorem bench51 (x α:L) (p:I→ℕ)
    (room:13≤ e)
    (hit:∀i,p i=if (P i).eval x=α*(Q i).eval x then 1 else 0)
    (raw:∀i,X^(3*valueG w H 4 h P Q (some x) i+2*varG w G g (some x))∣
      form (chart w J B (some x)) e (up w P Q (some x) i) (dn Q (some x) i)):
    Bench (chart w H h (some x)) (chart w J B (some x)) e (up w P Q (some x)) (dn Q (some x))
      (valueG w H 4 h P Q (some x)) p α (varG w G g (some x)):=by
  refine ⟨⟨?_,natDegree_map_le.trans v.sheet.bd,?_,fun i=>uni_ne (v.sheet.qn i) _ _,
      v.sheet.local_pair _,?_,fun i=>rfl⟩,room,?_,?_,raw⟩
  · exact (chart_ne v.hSheet.gn w H _).2.trans v.hd
  · rw [chart,chart,resultant_map_map]
    exact (map_ne_zero_iff (taylorEquiv x) (taylorEquiv x).injective).mpr v.rn
  · intro i
    rw [up,dn,form_place 4 v.hc (v.sheet.pd i)]
    exact uni_ne (v.fn i) _ _
  · intro i
    simpa only [up,dn,uni,taylor_eval,zero_add] using hit i
  intro gt
  apply (v.sheet.local_prim (some x)).resolve_left
  intro nn
  have gd:(chart w G g (some x)).natDegree=0:=
       Nat.eq_zero_of_le_zero (natDegree_map_le.trans v.sheet.gd)
  rw [eq_C_of_natDegree_eq_zero gd,Polynomial.map_C,coe_evalRingHom] at nn
  have nc:(chart w G g (some x)).coeff 0≠0:=by
     rw [← gd]
     exact leadingCoeff_ne_zero.mpr (chart_ne v.sheet.gn w G _).1
  have gv:((chart w G g (some x)).coeff 0).eval 0=0:=(rootMultiplicity_pos nc).mp gt
  exact nn (by rw [gv,C_0])
theorem graph51 (x:L) {f:L[X][X]} {d:Hasse (FractionRing L[X])} (N:Native (F:=L) d)
    (eq:∀i,let y:=φ (P i)/φ (Q i)
         V(y) f=V(y) h*d.d1 y ∧
         V(y) B=(V(y) g)^2*(V(y) h)^3*d.d2 y):
    let h':=chart w H h (some x)
    let f':=f.map (shifted x)
    let g':=chart w G g (some x)
    let B':=chart w J B (some x)
    let r:=(g'.coeff 0)^2
    X^(2*varG w G g (some x))∣r ∧
    ∃y:I→ FractionRing L[X],(∀i,φ (dn Q (some x) i)*y i=φ (up w P Q (some x) i)) ∧
        (∀i,V(y i) f'=V(y i) h'*d.d1 (y i)) ∧
        (∀i,V(y i) B'=φ r*(V(y i) h'^3*d.d2 (y i))):=by
   intro h' f' g' B' r
   let y:=fun i=>φ (P i)/φ (Q i)
   refine ⟨?_,fun i=>Grove.move x (y i),?_,?_,?_⟩
   · rw [mul_comm,pow_mul]
     exact pow_dvd_pow_of_dvd (by simpa only [varG,g',map_zero,sub_zero] using pow_rootMultiplicity_dvd (g'.coeff 0) 0) _
   · intro i
     change φ (taylor x (Q i))*Grove.move x (y i)=φ (taylor x (P i))
     rw [←move_map,←move_map,←map_mul]
     have nz:φ (Q i)≠0:=(map_ne_zero_iff φ (IsFractionRing.injective _ _)).mpr (v.sheet.qn i)
     rw [show φ (Q i)*y i=φ (P i) from mul_div_cancel₀ _ nz]
   · intro i
     have u:=congrArg (Grove.move x) (eq i).1
     rw [map_mul,Grove.move_eval,Grove.move_eval,(move_d12 N x (y i)).1] at u
     exact u
   intro i
   have u:=congrArg (Grove.move x) (eq i).2
   rw [map_mul,map_mul,map_pow,map_pow,Grove.move_eval,Grove.move_eval,Grove.move_eval,(move_d12 N x (y i)).2,mul_assoc] at u
   have gd:g'.natDegree=0:=Nat.eq_zero_of_le_zero (natDegree_map_le.trans v.sheet.gd)
   have tz:V(Grove.move x (y i)) g'=φ (g'.coeff 0):=by
     exact (congrArg (V(Grove.move x (y i))) (eq_C_of_natDegree_eq_zero gd)).trans (eval₂_C _ _)
   unfold r
   rw [map_pow,←tz]
   exact u
end Frame
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push

theorem price520 (t n m v b z i u J tags hh e G j budget:ℝ) (hn:0≤hh)
   (tl:0≤ t) (nl:0≤ n) (ml:0≤ m) (il:0≤ i) (jl:0≤ J)
   (el:e=13∨e=14∨e=15) (gl:0≤ G)
   (ge:13< e→ e*(1048575+i)≤ j)
   (jhi:j+1≤2*G+3*(4*(1048575+i)+t)+(1048575+i))
   (a:98000*t+217438*n+155720*m+2000*tags <
         29668409600+148000*v+94500*b+148500*z+120250*i+19000*u+160000*J+61700*hh)
   (c:101385*t+246478*n+165208*m+2000*tags <
         30707184400+148000*v+66000*b+120000*z+113795*i+19000*u+160000*J+81270*hh)
   (be:budget≤29*(u+5*i+z)+13*z+
         16*(7*t-2097166+8*(n+m)-11*v-(12*b+3*u+18*z+18*i)-10*J)+2*tags+28*v)
   (pay:∀q:ℝ,q=13/2∨q=7 →
    let w:=1048575+i
    let H:=4*w+t
    let r:=b+z
    6*q*(H+4*r+(q*141/200-3)*(1478821-2*n-m+hh))-3*q^2*(w+2*r) ≤
      budget-(29-3*(q*141/200)^2)*(2097152-n-m)-
       (38/3+4*q*(1-141/200)-2*e/3)*G+(e*H+4*j-4*e*w)+1500+G/5000):
    False:=by
   rcases el with eq|eq|eq <;> subst e
   · have w:=pay _ (.inl rfl)
     dsimp only at w
     linarith only [hn,w,a,be,jhi,nl,ml,jl,gl]
   · have w:=pay _ (.inr rfl)
     dsimp only at w
     have x:=ge (by norm_num)
     linarith only [hn,w,c,be,jhi,x,nl,ml,gl]
   · have w:=pay _ (.inr rfl)
     dsimp only at w
     have x:=ge (by norm_num)
     linarith only [hn,w,c,be,jhi,x,nl,ml,gl,il,tl]
#print axioms price520
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push

theorem scale519 (z n w H G q p N A r budget:ℝ)
   (zl:13/2≤ z) (zu:z≤7) (nn:2000000≤ n) (wl:0≤ w) (hl:0≤ H)
   (hu:H≤4510000) (gl:0≤ G) (nl:0≤ N) (nu:N≤2097152)
   (al:0≤ A) (au:A≤1478821) (ru:r≤1800)
   (ql:0≤ q) (qu:q≤ n*r) (pn:n*A≤ p)
   (ineq:6*(z/n)*(n*H+4*q)+6*(z/n)*(z*141/200-3)*p-
    3*(z/n)^2*(3*(n*H+4*q)+2*n*G+2*p+n*N+(n-1)*(n*w+2*q))≤ budget):
   6*z*(H+4*r+(z*141/200-3)*A)-3*z^2*(w+2*r)≤ budget+1500+G/5000:=by
  have n0:0< n:=by linarith
  have z0:0≤ z:=by linarith
  have s0:0≤ z/n:=by positivity
  have sl:z/n≤1/1000:=(div_le_iff₀ n0).mpr (by linarith)
  have pay:=mul_nonneg (mul_nonneg s0
      (show 0≤ z*141/200-3-z/n by linarith)) (sub_nonneg.mpr pn)
  have ext:=mul_nonneg (sq_nonneg (z/n)) (show 0≤ n*w+2*q by positivity)
  have pq:=mul_nonneg (sq_nonneg (z/n)) (sub_nonneg.mpr qu)
  have rr:0≤ r:=nonneg_of_mul_nonneg_right (ql.trans qu) n0
  have qr:=(div_le_iff₀ n0).mpr (show q≤ r*n by rwa [mul_comm])
  have aux:6*(z/n)*(n*H+4*q)+6*(z/n)*(z*141/200-3)*(n*A)-
       3*(z/n)^2*(3*(n*H+4*(n*r))+2*n*G+2*(n*A)+n*N+n*(n*w+2*q))≤ budget:=by
    linarith only [ineq,pay,ext,pq]
  have pc:6*z*(H+4*(q/n)+(z*141/200-3)*A)-3*z^2*(w+2*(q/n))≤
      budget+3*z^2/n*(3*(H+4*r)+2*G+2*A+N):=by
    field_simp at aux ⊢
    linarith only [aux]
  have dc:3*z^2/n≤147/2000000:=(div_le_iff₀ n0).mpr (by
     linarith only [nn,mul_self_le_mul_self z0 zu])
  have dm:=mul_le_mul_of_nonneg_right dc (show 0≤3*(H+4*r)+2*G+2*A+N by positivity)
  have qz:=mul_nonneg (mul_nonneg z0 (show 0≤ z-4 by linarith)) (sub_nonneg.mpr qr)
  linarith only [pc,qz,dm,nu,au,hu,ru,gl]
#print axioms scale519
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end

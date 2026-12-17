import ProximityPrize.SubmissionBinaryLower.BlockDarbouxPushTaylor51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxOrdersValue51
import ProximityPrize.SubmissionBinaryLower.GroupOfPrefixFiniteChart6407
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxMotionYield51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxPushTrial51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxPushInf51
import ProximityPrize.SubmissionBinaryLower.GroupOfWeightedResultant
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxPushVal51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxEven51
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

theorem peel {r:FractionRing L[X]} {i:ℕ} (u:high (i+1) (φ X*r)):high i r:=by
   obtain ⟨p,q,hn,u⟩:=u
   have n:φ X≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective L[X] E)).mpr X_ne_zero
   refine ⟨p,q,hn,mul_left_cancel₀ n ?_⟩
   rw [mul_left_comm,u,pow_succ',mul_assoc,map_mul]

def splitH (h:BiPoly L):=h.map ((C (R:=L)).comp (evalRingHom 0))
theorem splitH_degree (hd:h.natDegree≤4):(splitH h).natDegree≤4:=natDegree_map_le.trans hd
theorem splitH_fact (hd:h.natDegree≤4):
    ∃A:BiPoly L,A.natDegree≤4∧h=C X*A+splitH h:=by
   have u:C (X:L[X])∣h-splitH h:=by
     rw [C_dvd_iff_dvd_coeff]
     intro i
     rw [coeff_sub,splitH,coeff_map,X_dvd_iff,RingHom.comp_apply,coe_evalRingHom,
        coeff_sub,coeff_C_zero,coeff_zero_eq_eval_zero,sub_self]
   obtain ⟨A,u⟩:=u
   refine ⟨A,?_,sub_eq_iff_eq_add.mp u⟩
   by_cases e:A=0
   · simp [e]
   have b:=(natDegree_sub_le h (splitH h)).trans (max_le hd (splitH_degree hd))
   rw [u,natDegree_mul (C_ne_zero.mpr X_ne_zero) e,natDegree_C,zero_add] at b
   exact b

def modQ (A f h:BiPoly L) (c:L):=
    A^2*(C X*f+(X+C (C c))*h)

theorem modQ_degree (c:L) (ad:A.natDegree≤4) (fd:f.natDegree≤5) (hd:h.natDegree≤4):
    (modQ A f h c).natDegree≤13:=by
   have p:(A^2).natDegree≤8:=by rw [natDegree_pow];omega
   have r:((X:BiPoly L)+C (C c)).natDegree≤1:=natDegree_add_le _ _ |>.trans (by simp)
   have u:(C (X:L[X])*f).natDegree≤5:=natDegree_mul_le.trans (by rw [natDegree_C];omega)
   have v:(((X:BiPoly L)+C (C c))*h).natDegree≤5:=natDegree_mul_le.trans (by omega)
   exact natDegree_mul_le.trans (Nat.add_le_add p ((natDegree_add_le _ _).trans (max_le u v)))

include N in
theorem jetHit (s:ℕ) (c:L) (ah:h=C X*A+splitH h)
    (yy:high 0 y) (hit:high 1 (y+φ (C c)))
    (ord:high (s+1) (V(y) h)) (res:high (s+2) (V(y) (splitH h)))
    (slope:V(y) h*d.d1 y=V(y) f):
    high (3*s+4) (V(y) h^3*d.d2 y+V(y) (modQ A f h c)):=by
   have two:=(regular12 N yy).2
   have t:=markTaylor N c hit
   have he:V(y) h=φ X*V(y) A+V(y) (splitH h):=by
     simpa only [map_add,map_mul,coe_eval₂RingHom,eval₂_C] using congrArg (V(y)) ah
   have hi:high s (V(y) A):=by
     apply peel
     have ee:φ X*V(y) A=V(y) h+V(y) (splitH h):=by
       rw [he,add_assoc,CharTwo.add_self_eq_zero,add_zero]
     rw [ee];exact ord.add (res.down (by omega))
   have rs:=high.mul (high.pow res 2) two
   have hs:=high.mul (high.pow hi 2) t
   have z:=high.mul ord (high.add (high.down rs (show s*2+3≤(s+2)*2+0 by omega)) hs)
   rw [show s+1+(s*2+3)=3*s+4 by omega] at z
   convert z using 1
   rw [modQ,map_mul,map_pow,map_add,map_mul,map_mul,map_add]
   simp only [coe_eval₂RingHom,eval₂_C,eval₂_X] at *
   rw [←slope,he]
   linear_combination (φ X*eval₂ φ y A*eval₂ φ y (splitH h)*
      (φ X*eval₂ φ y A+eval₂ φ y (splitH h))*d.d2 y)*CharTwo.two_eq_zero (R:=E)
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

theorem chargeBound (gd:g.natDegree≤ m) (bd:B.natDegree≤ e) (room:2*m+14≤ e)
    (an:A.natDegree≤13) (hn:Q≠0) (ye:φ Q*y=φ P)
    (recov:V(y) B=V(y) g^2*(V(y) h^3*d.d2 y)) (ag:X^a∣form g m P Q)
    {k:ℕ} (jet:high k (V(y) h^3*d.d2 y+V(y) A)):
    X^(2*a+k)∣form (B+g^2*A) e P Q:=by
   have b1:(g^2*A).natDegree≤2*m+13:=natDegree_mul_le.trans
      (Nat.add_le_add (by rw [natDegree_pow];omega) an)
   have b2:(B+g^2*A).natDegree≤ e:=(natDegree_add_le _ _).trans (max_le bd (by omega))
   apply unpoly
   rw [frmRat _ e b2 hn ye,map_add,map_mul,map_pow,recov,←mul_add]
   obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (show 2*m≤ e by omega)
   have g1:high a (φ Q^m*V(y) g):=by
     rw [←frmRat g m gd hn ye];exact hpoly ag
   have g2:=high.mul (high.pow g1 2) jet
   have g3:=high.mul (high.pow (high.basic Q) j) g2
   rw [zero_mul,zero_add,mul_comm a 2] at g3
   convert g3 using 1
   rw [pow_add,pow_mul]
   ring

theorem finiteHit {c:L} (pn:P.eval 0≠0∨Q.eval 0≠0)
    (eq:P.eval 0=c*Q.eval 0) (ye:φ Q*y=φ P):
    high 0 y∧high 1 (y+φ (C c)):=by
   have yn:Q.eval 0≠0:=by
     intro z
     rw [z,mul_zero] at eq
     exact pn.elim (fun h=>h eq) (fun h=>h z)
   refine ⟨divreg yn (by rw [ye];exact high.basic P),divreg yn ?_⟩
   rw [mul_add,ye,←map_mul,←map_add]
   apply hpoly
   rw [pow_one,X_dvd_iff,coeff_zero_eq_eval_zero,eval_add,eval_mul,eval_C,eq,mul_comm c,
     CharTwo.add_self_eq_zero]

theorem sameHit {c:L} {p q:L[X]} (pn:p.eval 0≠0∨q.eval 0≠0)
    (eq:p.eval 0=c*q.eval 0) (cr:(p*Q-q*P).eval 0=0):
    P.eval 0=c*Q.eval 0:=by
   have yn:q.eval 0≠0:=by
     intro z
     rw [z,mul_zero] at eq
     exact pn.elim (fun h=>h eq) (fun h=>h z)
   rw [eval_sub,eval_mul,eval_mul,sub_eq_zero,eq,mul_comm c,mul_assoc] at cr
   exact (mul_left_cancel₀ yn cr).symm

theorem patchSize (gd:g.natDegree≤ m) (bd:B.natDegree≤ e) (room:2*m+14≤ e)
    (an:A.natDegree≤13):
    (B+g^2*A).natDegree≤ e∧g∣(B+g^2*A)-B∧(g.natDegree< m→(B+g^2*A).coeff e=B.coeff e):=by
   have b1:(g^2*A).natDegree≤2*m+13:=natDegree_mul_le.trans
     (Nat.add_le_add (by rw [natDegree_pow];omega) an)
   refine ⟨(natDegree_add_le _ _).trans (max_le bd (by omega)),?_,?_⟩
   · rw [add_sub_cancel_left,pow_two,mul_assoc];exact dvd_mul_right _ _
   · intro _
     rw [coeff_add,coeff_eq_zero_of_natDegree_lt (show (g^2*A).natDegree< e by omega),add_zero]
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

open B6401KerDOrders B6407Prefix
theorem peelShift (x:L):compRingHom (C x+X)=shifted x:=by
  ext z <;> simp [shifted,taylor_apply,add_comm]
theorem gridOrd (x c:L) {s:ℕ} (u:high 1 (y+φ (C c)))
    (ord:OrdinaryOrder (shiftBi x c h) s):
    high s (V(y) (h.map (shifted x))):=by
   rw [shiftBi,peelShift] at ord
   rw [←CharTwo.sub_eq_add] at u
   apply high.chartOrder (P:=C c) (k:=1) _ u
   have b:=blow_divisible _ _ ord
   change C (X:L[X])^s∣((h.map (shifted x)).comp (C (C c)+X)).comp (C X*X) at b
   rw [comp_assoc,add_comp,C_comp,X_comp,←map_pow] at b
   rw [order,chartApply,pow_one]
   exact b
theorem splitShift (x c:L) (p:BiPoly L):
    (splitH (p.map (shifted x))).comp (C (C c)+X)=splitH (shiftBi x c p):=by
   rw [shiftBi,peelShift,splitH,splitH,map_comp,Polynomial.map_add,map_C,map_X,RingHom.comp_apply,
     coe_evalRingHom,eval_C]

theorem gridResidue (x c:L) {s:ℕ} (u:high 1 (y+φ (C c))) (ev:s%2=0)
    (ord:OrdinaryOrder (shiftBi x c h) (s+1))
    (odd:∀j:ℕ,j%2=1→(shiftBi x c h).coeff j=0):
    high (s+2) (V(y) (splitH (h.map (shifted x)))):=by
   have more:OrdinaryOrder (splitH (shiftBi x c h)) (s+2):=by
      intro i j ij
      rw [splitH,coeff_map,RingHom.comp_apply,coe_evalRingHom,coeff_C]
      split_ifs with iz
      · by_cases j1:j< s+1
        · rw [←coeff_zero_eq_eval_zero];exact ord 0 j (by omega)
        rw [odd j (by omega),eval_zero]
      · rfl
   rw [←splitShift x c h] at more
   have b:=blow_divisible _ _ more
   change C (X:L[X])^(s+2)∣((splitH (h.map (shifted x))).comp (C (C c)+X)).comp (C X*X) at b
   rw [comp_assoc,add_comp,C_comp,X_comp,←map_pow] at b
   rw [←CharTwo.sub_eq_add] at u
   apply high.chartOrder (P:=C c) (k:=1) _ u
   rw [order,chartApply,pow_one];exact b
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

open B6401KerDOrders B6407Prefix
variable {I:Type}

def RankGrid (x α:L) (c:ℕ) (h:BiPoly L):Prop:=
  c=0 ∨ ∃s:ℕ,s%2=0∧c=3*s+4∧OrdinaryOrder (shiftBi x α h) (s+1) ∧
       ∀j:ℕ,j%2=1→(shiftBi x α h).coeff j=0

include N in
theorem finiteCorr (x α:L) (c:ℕ) (P Q:I→ L[X]) (k:I→ℕ)
    (hd:h.natDegree≤4) (fd:f.natDegree≤5) (gd:g.natDegree≤ m)
    (bd:B.natDegree≤ e) (room:2*m+14≤ e)
    (hn:∀i,Q i≠0) (pair:∀i,(P i).eval x≠0∨(Q i).eval x≠0)
    (y:I→ FractionRing L[X]) (ye:∀i,φ (Q i)*y i=φ (P i))
    (slo:∀i,V(y i) f=V(y i) h*d.d1 (y i))
    (recov:∀i,V(y i) B=V(y i) g^2*V(y i) h^3*d.d2 (y i))
    (rank:RankGrid x α c h)
    (ke:∀i,k i=if (P i).eval x=α*(Q i).eval x then c else 0):
    let p:=fun i=>taylor x (P i)
    let q:=fun i=>taylor x (Q i)
    Corrections (g.map (shifted x)) (B.map (shifted x)) m e p q
       (fun i=>(form (g.map (shifted x)) m (p i) (q i)).rootMultiplicity 0) k:=by
   intro p q
   let z:=fun i=>Grove.move x (y i)
   let a:=fun i=>(form (g.map (shifted x)) m (p i) (q i)).rootMultiplicity 0
   have gh:(g.map (shifted x)).natDegree≤ m:=natDegree_map_le.trans gd
   have bh:(B.map (shifted x)).natDegree≤ e:=natDegree_map_le.trans bd
   have hh:(h.map (shifted x)).natDegree≤4:=natDegree_map_le.trans hd
   have fh:(f.map (shifted x)).natDegree≤5:=natDegree_map_le.trans fd
   have qn (i:I):q i≠0:=(map_ne_zero_iff (taylorEquiv x) (taylorEquiv x).injective).mpr (hn i)
   have pq (i:I):(p i).eval 0≠0∨(q i).eval 0≠0:=by
      simpa only [p,q,taylor_eval,zero_add,add_zero] using pair i
   have kk (i:I):k i=if (p i).eval 0=α*(q i).eval 0 then c else 0:=by
      simpa only [p,q,taylor_eval,zero_add,add_zero] using ke i
   have zy (i:I):φ (q i)*z i=φ (p i):=by
      dsimp only [p,q,z]
      rw [←move_map,←move_map,←map_mul,ye]
   have zs (i:I):V(z i) (h.map (shifted x))*d.d1 (z i)=V(z i) (f.map (shifted x)):=by
      have u:=congrArg (Grove.move x) (slo i).symm
      rw [map_mul,Grove.move_eval,Grove.move_eval,(move_d12 N x (y i)).1] at u
      exact u
   have zr (i:I):V(z i) (B.map (shifted x))=V(z i) (g.map (shifted x))^2*
      (V(z i) (h.map (shifted x))^3*d.d2 (z i)):=by
      have u:=congrArg (Grove.move x) (recov i)
      rw [map_mul,map_mul,map_pow,map_pow,Grove.move_eval,Grove.move_eval,Grove.move_eval,(move_d12 N x (y i)).2,mul_assoc] at u
      exact u
   have ag (j:I):X^(a j)∣form (g.map (shifted x)) m (p j) (q j):=by
      simpa only [sub_zero,map_zero] using pow_rootMultiplicity_dvd (form (g.map (shifted x)) m (p j) (q j)) 0
   intro i
   by_cases active:(p i).eval 0=α*(q i).eval 0∧c≠0
   · obtain ⟨s,sev,ce,ord,odd⟩:=rank.resolve_left active.2
     obtain ⟨A,ad,ah⟩:=splitH_fact hh
     obtain ⟨size,dv,top⟩:=patchSize gh bh room (modQ_degree α ad fh hh)
     refine ⟨_,size,dv,top,?_⟩
     intro j cr
     have hit:=sameHit (pq i) active.1 cr
     obtain ⟨yy,u⟩:=finiteHit (pq j) hit (zy j)
     rw [kk j,if_pos hit,ce]
     exact chargeBound gh bh room (modQ_degree α ad fh hh) (qn j) (zy j) (zr j) (ag j)
       (jetHit N s α ah yy u (gridOrd x α u ord) (gridResidue x α u sev ord odd) (zs j))
   · refine ⟨_,bh,by simp,fun _=>rfl,?_⟩
     intro j cr
     have ku:k j=0:=by
       rw [kk j];split_ifs with hit
       · by_contra hn
         have cr':(p j*q i-q j*p i).eval 0=0:=by
           rw [eval_sub,eval_mul,eval_mul,sub_eq_zero] at cr ⊢
           rw [mul_comm,←cr,mul_comm]
         exact active ⟨sameHit (pq j) hit cr',hn⟩
       · rfl
     rw [ku,Nat.add_zero]
     exact basePay N hh fh gh bh room (qn j) (zy j) (zs j) (zr j) (ag j)

#print axioms finiteCorr
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 320000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial
open B6401ContactKerD B6407Prefix Sections51.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}

open FifthJet
local notation "FracL" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] FracL
local notation "V("y")" => eval₂RingHom ψ y

def wage (P Q:I→ L[X]) (α:L→ L) (c:L→ℕ):Option L→ I→ℕ
  | none,_=>0
  | some x,i=>if (P i).eval x=α x*(Q i).eval x then c x else 0

def wageCost (c:L→ℕ):Option L→ℝ
  | none=>0
  | some x=>(c x:ℝ)^2

namespace Sheet
variable {w G J d e H:ℕ} {g B h f:L[X][X]} {P Q:I→ L[X]}
variable (z:Sheet w G J d e g B P Q) {σ:Hasse (FractionRing L[X])} (N:Native (F:=L) σ)
include z

theorem cover_all [Fintype I] (α:L→ L) (c:L→ℕ) (x:Option L):
    covers w G d g P Q (wage P Q α c) x (wageCost c x):=by
   have le (i:I):wage P Q α c x i≤ capM w G d g P Q (wage P Q α c) x i:=Nat.le_add_left _ _
   cases x with
   | none=>
      rw [wageCost,show (0:ℝ)=(↑(0:ℕ):ℝ)^2 by norm_num]
      apply cover51 (z.local_pair none) le 0 0
      intro i;rw [wage];split<;> rfl
   | some x=>
      apply cover51 (z.local_pair (some x)) le (α x) (c x)
      intro i
      simp only [wage,up,dn,uni,taylor_eval,zero_add,add_zero]

include N in
theorem pay_all (α:L→ L) (c:L→ℕ)
    (hd:h.natDegree≤4) (fd:f.natDegree≤5) (room:2*d+14≤ e)
    (hc:WeightedCap w H h) (bj:2*G+3*H+w≤ J+2)
    (eq:∀i,let y:=ψ (P i)/ψ (Q i)
        V(y) f=V(y) h*σ.d1 y ∧
        V(y) B=(V(y) g)^2*(V(y) h)^3*σ.d2 y)
    (rank:∀x,RankGrid x (α x) (c x) h)
    (x:Option L):
    fixes w G J d e g B P Q (wage P Q α c) x:=by
   cases x with
   | none=>exact z.infFix N hd (fun i=>(eq i).2) hc bj (fun _=>rfl)
   | some x=>
     have yes (i:I):ψ (Q i)*(ψ (P i)/ψ (Q i))=ψ (P i):=by
        have n:ψ (Q i)≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective L[X] FracL)).mpr (z.qn i)
        exact mul_div_cancel₀ _ n
     exact finiteCorr N x (α x) (c x) P Q _ hd fd z.gd z.bd room z.qn (fun i=>z.pq i x)
        (fun i=>ψ (P i)/ψ (Q i)) yes (fun i=>(eq i).1) (fun i=>(eq i).2) (rank x) (fun _=>rfl)
#print axioms pay_all
#print axioms cover_all
end Sheet

end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial
open B6401ContactKerD B6407Prefix Sections51.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
open FifthJet
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {dL:Hasse (FractionRing L[X])}

structure Vert (w t:ℕ) (g B:L[X][X]) where
   G:ℕ
   J:ℕ
   e:ℕ
   low:13≤ e
   high:e≤15
   gd:g.natDegree=0
   bd:B.natDegree≤ e
   ge:2*G+3*(4*w+t)+w≤ J+2
   le:J+1≤2*G+3*(4*w+t)+w
   gc:WeightedCap w G g
   bc:WeightedCap w J B
   reach:(∃j:ℕ,g.coeff j≠0∧(g.coeff j).natDegree+j*w=G)∨(∃j:ℕ,B.coeff j≠0∧(B.coeff j).natDegree+j*w=J)
   lower:13< e→ e*w≤ J
open B6401KerD2
omit [CharP L 2] in
theorem vert_of {g B:L[X][X]} {w t:ℕ}
    (gn:g≠0) (gd:g.natDegree=0) (bd:B.natDegree≤15)
    (wl:1048575≤ w) (tu:t≤308000):Nonempty (Vert w t g B):=by
   obtain ⟨c⟩:=tier_of gn (by omega) (by omega:B.natDegree≤124) wl tu
   let e:=max 13 B.natDegree
   refine ⟨⟨c.G,c.J,e,le_max_left _ _,max_le (by decide) bd,gd,le_max_right _ _,c.ge,c.le,c.gc,c.bc,c.reach,?_⟩⟩
   intro a
   rw [show e=B.natDegree from max_eq_right (by unfold e at a;omega)]
   exact (weight_min B w).trans (Sheet.cap_w c.bc)
variable {K:Type} [Field K] [Algebra K L] [Algebra.IsAlgebraic K L]
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
variable {g B:K[X][X]} {w t:ℕ} {P Q:I→ L[X]}

omit [CharP L 2] in
theorem Vert.assemble (a:Vert w t (g.map μ) (B.map μ)) (gn:g≠0) (cp:IsRelPrime B (g^2))
    (qn:∀i,Q i≠0) (pq:∀i,IsCoprime (P i) (Q i))
    (pd:∀i,(P i).natDegree≤ w+(Q i).natDegree)
    (an:∀i,V(φ (P i)/φ (Q i)) (g.map μ)≠0)
    (sep:Function.Injective (fun i=>φ (P i)/φ (Q i))):
    Sheet w a.G a.J 0 a.e (g.map μ) (B.map μ) P Q:=by
   have r:IsRelPrime B g:=cp.of_dvd_right (dvd_pow_self _ (by decide))
   have n:g.map μ≠0:=fun z=>gn (Polynomial.map_injective μ (Polynomial.map_injective ι (ι).injective) (by rwa [Polynomial.map_zero]))
   exact ⟨a.gd.le,by omega,n,a.bd,a.gc,a.bc,a.reach,res_lift gn r a.gd.le a.bd (Or.inl a.gd),
     prim_rel r,qn,fun i=>pair_good (pq i),pd,fun i=>form_nz (qn i) a.gd.le (an i),
     fun i j ne=>pair_nz (qn i) (qn j) (fun e=>ne (sep e))⟩
#print axioms Vert.assemble

end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1850000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial
open B6401ContactKerD B6407Prefix Sections51.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
open Jet51
variable {h f A B g p:L[X][X]}
section
omit [CharP L 2] in
theorem res_by_flat {d e:ℕ} (hd:h.natDegree=d) (pos:0< d) (bd:B.natDegree≤ e)
    (flat:∀p:L[X][X],p∣h→ p∣B→ p.natDegree=0):
    resultant h B d e≠0:=by
   intro z
   have hn:h≠0:=fun eq=>by rw [eq,natDegree_zero] at hd;omega
   have bn:B≠0:=by
      intro b
      have m:=flat h dvd_rfl (by rw [b];exact dvd_zero _)
      omega
   obtain ⟨p,q,pd,_,a,u⟩:=sylv_zero hd.le bd z
   have pn:p≠0:=by
      intro n
      rw [n,mul_zero,add_zero] at a
      exact u n ((mul_eq_zero.mp a).resolve_left hn)
   let r:=GCDMonoid.gcd h B
   have rg:r.natDegree=0:=flat r (gcd_dvd_left _ _) (gcd_dvd_right _ _)
   have rn:r≠0:=by rintro eq;exact hn (zero_dvd_iff.mp (eq ▸ (show r∣h from gcd_dvd_left _ _)))
   have div:GCDMonoid.lcm h B∣B*p:=lcm_dvd ⟨-q,by linear_combination a⟩ (dvd_mul_right _ _)
   have k:h*B∣r*(B*p):=(GCDMonoid.gcd_mul_lcm h B).symm.dvd.trans (mul_dvd_mul_left _ div)
   rw [mul_left_comm r B,mul_comm h B] at k
   have l:=natDegree_le_of_dvd ((mul_dvd_mul_iff_left bn).mp k) (mul_ne_zero rn pn)
   rw [natDegree_mul rn pn,rg,zero_add,hd] at l
   exact (not_lt.mpr l) ((natDegree_lt_iff_degree_lt pn).mpr pd)
#print axioms res_by_flat

end
section
omit [CharP L 2] in
theorem co_deriv (hy:h.derivative=0)
    (bez:∃t:L[X],t≠0 ∧ ∃m n:L[X][X],C t=h*m+dXBi h*n)
    (div:p∣h):p.derivative=0:=by
   obtain ⟨t,tn,m,n,be⟩:=bez
   have e:p∣C t*p.derivative:=by
     obtain ⟨q,rfl⟩:=div
     rw [be,dXBi_mul]
     rw [derivative_mul] at hy
     refine ⟨q*m*p.derivative-dXBi p*n*q.derivative+dXBi q*n*p.derivative,?_⟩
     linear_combination dXBi p*n*hy
   by_contra pn
   have pr:p.natDegree≠0:=by
     intro z;apply pn;rw [eq_C_of_natDegree_eq_zero z,derivative_C]
   have b:=natDegree_le_of_dvd e (mul_ne_zero (C_ne_zero.mpr tn) pn)
   rw [natDegree_mul (C_ne_zero.mpr tn) pn,natDegree_C,zero_add] at b
   exact (not_le_of_gt (natDegree_derivative_lt pr)) b
omit [CharP L 2] in
theorem common_part (ag:h*g^2∣B.derivative+g^2*J51 h f h+h*(D51 h f g)^2)
    (hy:h.derivative=0)
    (bez:∃t:L[X],t≠0 ∧ ∃m n:L[X][X],C t=h*m+dXBi h*n)
    (hd:p∣h) (bd:p∣B):
    p∣g^2*(f^2*hasseDeriv 2 h):=by
   have d:p∣B.derivative:=by
      obtain ⟨q,rfl⟩:=bd
      rw [derivative_mul,co_deriv hy bez hd,zero_mul,zero_add]
      exact dvd_mul_right _ _
   have u:p∣g^2*J51 h f h:=by
      obtain ⟨a,e⟩:=ag
      obtain ⟨c,k⟩:=d
      obtain ⟨r,rfl⟩:=hd
      refine ⟨r*g^2*a-c-r*(D51 (p*r) f g)^2,?_⟩
      linear_combination e-k
   have v:p∣g^2*(h^2*Hxx51 h+h*f*dXBi h.derivative):=by
      obtain ⟨r,rfl⟩:=hd
      exact ⟨g^2*(p*r^2*Hxx51 (p*r)+r*f*dXBi (p*r).derivative),by ring⟩
   rw [J51,mul_add] at u
   exact (dvd_add_right v).mp u
#print axioms common_part

end
section
theorem jet_res {e:ℕ} (j:Jet51 h f B g) (cp:IsRelPrime B (g^2))
    (bez:∃t:L[X],t≠0 ∧ ∃m n:L[X][X],C t=h*m+dXBi h*n)
    (mid:∃b:L[X],b≠0∧hasseDeriv 2 h=C b)
    (hd:h.natDegree=4) (fd:f.natDegree≤5) (rn:resultant f h 5 4≠0)
    (bd:B.natDegree≤ e):
    resultant h B 4 e≠0:=by
   obtain ⟨b,bn,hb⟩:=mid
   obtain ⟨m,n,_,_,eq⟩:=exists_mul_add_mul_eq_C_resultant f h fd hd.le (Or.inr (by decide))
   apply res_by_flat hd (by decide) bd
   intro p ph pb
   have a:p∣f^2*C b:=by
      rw [←hb]
      exact (cp.of_dvd_left pb).dvd_of_dvd_mul_left (common_part j.aligned j.hy bez ph pb)
   have b':p∣C (resultant f h 5 4)^2*C b:=by
      rw [←eq,add_sq,CharTwo.two_eq_zero (R:=L[X][X]),zero_mul,zero_mul,add_zero,add_mul,mul_pow]
      exact dvd_add (by rw [mul_right_comm];exact dvd_mul_of_dvd_left a _)
         (dvd_mul_of_dvd_left (dvd_pow (dvd_mul_of_dvd_left ph _) (by decide)) _)
   rw [←map_pow,←map_mul] at b'
   exact Nat.eq_zero_of_le_zero ((natDegree_le_of_dvd b' (C_ne_zero.mpr
      (mul_ne_zero (pow_ne_zero 2 rn) bn))).trans_eq (natDegree_C _))
#print axioms jet_res

end
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4600
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial
open B6407Prefix.Jet49
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => Ext L
local notation "ι" => emb L
variable {I:Type} {h H B:L[X][X]} {e d:ℕ} {P Q:I→ L[X]}
    {a p k M:I→ℕ} {w c u b g:ℕ} {z:ℝ} {x:L}
def PatchFee (h B:L[X][X]) (e:ℕ) (P Q:I→ L[X]) (a:I→ℕ) (x:L) (V c u:ℕ):Prop:=
  ∃ A:L[X][X],(0< V→ C X∣A)∧(C (X^u)*B+h*A).natDegree≤ e ∧
    ∀i,(P i).eval 0=x*(Q i).eval 0→X^(3*a i+V+c)∣form (C (X^u)*B+h*A) e (P i) (Q i)
structure Bench (h B:L[X][X]) (e:ℕ) (P Q:I→ L[X]) (a p:I→ℕ) (x:L) (g:ℕ) extends Wall h B e P Q a where
  room:13≤ e
  hit: ∀i,p i=if (P i).eval 0=x*(Q i).eval 0 then 1 else 0
  prim:0< g→ B.map (evalRingHom 0)≠0
  raw: ∀i,X^(3*a i+2*g)∣form B e (P i) (Q i)
namespace Bench
variable (v:Bench h B e P Q a p x g)
include v
theorem repair (pr:g=0→ h.map (evalRingHom 0)≠0)
    (tr:Trial h 4 P Q p w) (su:0< g→ u=0)
    (fix:0< c→ PatchFee h B e P Q a x (2*g) c u):
    Repair h B e P Q a p w (2*g) c u:=by
  refine ⟨tr,v.hd,v.bd,v.rn,?_,fun hv=>⟨su (by omega),v.prim (by omega)⟩,
    v.qn,v.pq,v.fn,v.eq,v.raw,?_⟩
  · by_cases s:g=0
    · exact Or.inl (pr s)
    · exact Or.inr ⟨su (by omega),v.prim (by omega)⟩
  intro hc
  obtain ⟨A,b,d,q⟩:=fix hc
  exact ⟨A,b,d,fun i hi=>q i (by by_contra ne;rw [v.hit,if_neg ne] at hi;omega)⟩

theorem plain [Infinite L] [Fintype I] [Nonempty I]
    (hz:z=13/2∨z=7)
    (pr:g=0→ h.map (evalRingHom 0)≠0)
    (src:∃T:L[X],T.eval 0=x ∧ ¬X^4∣h.eval T)
    (pay:let u:ℕ:=if 2*g=0 then 1 else 0;PatchFee h B e P Q a x (2*g) (u+1) u):
    scope h B e P Q a p g z≤0:=by
  refine plainScope (v.repair (u:=if 2*g=0 then 1 else 0) (c:=(if 2*g=0 then 1 else 0)+1) pr (makeTrial v.hd v.hit src) ?_ (fun _=>pay)) ?_ hz
  all_goals split_ifs <;> intros <;> omega
theorem four [Infinite L] [Fintype I] [Nonempty I]
    (hz:z=13/2∨z=7)
    (pr:g=0→ h.map (evalRingHom 0)≠0)
    (fac:h=C (X^d)*H)
    (src:∃T:L[X],T.eval 0=x ∧ ¬X^5∣H.eval T)
    (pay:1< g∨0< d→ PatchFee h B e P Q a x (2*g) 1 0):
    scope h B e P Q a p g z≤ debt d:=by
  obtain ⟨T,eq,no⟩:=src
  have tr:Trial h 4 P Q p (4+d):=by
    apply makeTrial v.hd v.hit
    refine ⟨T,eq,?_⟩
    rwa [fac,eval_mul,eval_C,show 4+d+1=d+5 by omega,pow_add,
         mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)]
  by_cases hg:1< g∨0< d
  · exact plainFour (v.repair pr tr (fun _=>rfl) (fun _=>pay hg)) le_rfl (by omega) hz
  · exact plainFour (c:=0) (v.repair pr tr (fun _=>rfl) (by omega)) (by omega) (by omega) hz
theorem settle [Infinite L] [Fintype I] [Nonempty I]
    (hz:z=13/2∨z=7)
    (fac:h=C (X^d)*H)
    (pr:H.map (evalRingHom 0)≠0)
    (paint:0< d→ Nonempty (Paint P Q p H x d))
    (alt:0< d→ g=0→ quotaV h B e P Q a)
    (top:1< g∨0< d→ PatchFee h B e P Q a x (2*g) 1 0)
    {A₄ A₂ A₀:L[X]} (src:h=C A₄*X^4+C A₂*X^2+C A₀)
    (reg:(X^2∣A₂→¬X^4∣h.eval (C x))→
       let u:ℕ:=if 2*g=0 then 1 else 0
       PatchFee h B e P Q a x (2*g) (u+1) u):
    scope h B e P Q a p g z≤
      (if 0< d then 2 else 0)+(if X^2∣A₂∧X^4∣h.eval (C x) then debt d else 0):=by
  obtain ⟨red,eq,rc⟩:=v.toWall.reduce fac
  by_cases iv:0< d∧g=0
  · rcases iv with ⟨lo,rfl⟩
    rw [if_pos lo]
    split_ifs with m
    · exact paintFour v.toWall fac pr (alt lo rfl) (fun i=>((paint lo).some.pt i).2.1) lo v.room
        (makeTrial red.hd v.hit (slope4 (split51 src fac) pr x)) (paint lo).some hz
    rw [add_zero]
    obtain ⟨T,eq,no⟩:=slope3 (x:=x) src (fun l h=>m ⟨l,h⟩)
    rw [fac,eval_mul,eval_C] at no
    have le:d≤3:=by
      by_contra! h
      exact no (dvd_mul_of_dvd_left (pow_dvd_pow _ h) _)
    refine paintThree v.toWall fac pr (alt lo rfl) (fun i=>((paint lo).some.pt i).2.1) lo v.room
        (makeTrial (w:=3-d) red.hd v.hit ⟨T,eq,?_⟩) (by omega) (paint lo).some hz
    rwa [show (4:ℕ)=d+(3-d+1) by omega,pow_add,mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)] at no
  have p0:g=0→ h.map (evalRingHom 0)≠0:=by
     intro e
     simpa only [fac,show d=0 by omega,pow_zero,map_one,one_mul] using pr
  by_cases m:X^2∣A₂∧X^4∣h.eval (C x)
  · rw [if_pos m]
    exact (v.four hz p0 fac (slope4 (split51 src fac) pr x) top).trans
      (le_add_of_nonneg_left (by split_ifs <;> norm_num))
  rw [if_neg m,add_zero]
  have h3:X^2∣A₂→¬X^4∣h.eval (C x):=fun l h=>m ⟨l,h⟩
  exact (v.plain hz p0 (slope3 src h3) (reg h3)).trans (by split_ifs <;> norm_num)
end Bench
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end

import ProximityPrize.SubmissionBinaryLower.BlockDarbouxPushTaylor51
set_option linter.all false
set_option Elab.async false
section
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
section
theorem peel {r:FractionRing L[X]} {i:ℕ} (u:high (i+1) (φ X*r)):high i r:=by
  obtain ⟨p,q,hn,u⟩:=u
  have n:φ X≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective L[X] E)).mpr X_ne_zero
  refine ⟨p,q,hn,mul_left_cancel₀ n ?_⟩
  rw[mul_left_comm,u,pow_succ',mul_assoc,map_mul]
def splitH (h:BiPoly L):=h.map ((C (R:=L)).comp (evalRingHom 0))
theorem splitH_degree (hd:h.natDegree≤4):(splitH h).natDegree≤4:=natDegree_map_le.trans hd
theorem splitH_fact (hd:h.natDegree≤4):
  ∃A:BiPoly L,A.natDegree≤4∧h=C X*A+splitH h:=by
  have u:C (X:L[X])∣h-splitH h:=by
   rw[C_dvd_iff_dvd_coeff]
   intro i
   rw[coeff_sub,splitH,coeff_map,X_dvd_iff,RingHom.comp_apply,coe_evalRingHom,
    coeff_sub,coeff_C_zero,coeff_zero_eq_eval_zero,sub_self]
  obtain ⟨A,u⟩:=u
  refine ⟨A,?_,sub_eq_iff_eq_add.mp u⟩
  by_cases e:A=0
  ·simp[e]
  have b:=(natDegree_sub_le h (splitH h)).trans (max_le hd (splitH_degree hd))
  rw[u,natDegree_mul (C_ne_zero.mpr X_ne_zero) e,natDegree_C,zero_add] at b
  exact b
def modQ (A f h:BiPoly L) (c:L):=
  A^2*(C X*f+(X+C (C c))*h)
theorem modQ_degree (c:L) (ad:A.natDegree≤4) (fd:f.natDegree≤5) (hd:h.natDegree≤4):
  (modQ A f h c).natDegree≤13:=by
  have p:(A^2).natDegree≤8:=by rw[natDegree_pow];omega
  have r:((X:BiPoly L)+C (C c)).natDegree≤1:=natDegree_add_le _ _ |>.trans (by simp)
  have u:(C (X:L[X])*f).natDegree≤5:=natDegree_mul_le.trans (by rw[natDegree_C];omega)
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
  linear_combination (φ X*eval₂ φ y A*eval₂ φ y (splitH h)*
   (φ X*eval₂ φ y A+eval₂ φ y (splitH h))*d.d2 y)*CharTwo.two_eq_zero (R:=E)
end
section
theorem chargeBound (gd:g.natDegree≤ m) (bd:B.natDegree≤ e) (room:2*m+14≤ e)
  (an:A.natDegree≤13) (hn:Q≠0) (ye:φ Q*y=φ P)
  (recov:V(y) B=V(y) g^2*(V(y) h^3*d.d2 y)) (ag:X^a∣form g m P Q)
  {k:ℕ} (jet:high k (V(y) h^3*d.d2 y+V(y) A)):
  X^(2*a+k)∣form (B+g^2*A) e P Q:=by
  have b1:(g^2*A).natDegree≤2*m+13:=natDegree_mul_le.trans
   (Nat.add_le_add (by rw[natDegree_pow];omega) an)
  have b2:(B+g^2*A).natDegree≤ e:=(natDegree_add_le _ _).trans (max_le bd (by omega))
  apply unpoly
  rw[frmRat _ e b2 hn ye,map_add,map_mul,map_pow,recov,←mul_add]
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (show 2*m≤ e by omega)
  have g1:high a (φ Q^m*V(y) g):=by
   rw[←frmRat g m gd hn ye];exact hpoly ag
  have g2:=high.mul (high.pow g1 2) jet
  have g3:=high.mul (high.pow (high.basic Q) j) g2
  rw[zero_mul,zero_add,mul_comm a 2] at g3
  convert g3 using 1
  rw[pow_add,pow_mul]
  ring
theorem finiteHit {c:L} (pn:P.eval 0≠0∨Q.eval 0≠0)
  (eq:P.eval 0=c*Q.eval 0) (ye:φ Q*y=φ P):
  high 0 y∧high 1 (y+φ (C c)):=by
  have yn:Q.eval 0≠0:=by
   intro z
   rw[z,mul_zero] at eq
   exact pn.elim (fun h=>h eq) (fun h=>h z)
  refine ⟨divreg yn (by rw[ye];exact high.basic P),divreg yn ?_⟩
  rw[mul_add,ye,←map_mul,←map_add]
  apply hpoly
  rw[pow_one,X_dvd_iff,coeff_zero_eq_eval_zero,eval_add,eval_mul,eval_C,eq,mul_comm c,
   CharTwo.add_self_eq_zero]
theorem sameHit {c:L} {p q:L[X]} (pn:p.eval 0≠0∨q.eval 0≠0)
  (eq:p.eval 0=c*q.eval 0) (cr:(p*Q-q*P).eval 0=0):
  P.eval 0=c*Q.eval 0:=by
  have yn:q.eval 0≠0:=by
   intro z
   rw[z,mul_zero] at eq
   exact pn.elim (fun h=>h eq) (fun h=>h z)
  rw[eval_sub,eval_mul,eval_mul,sub_eq_zero,eq,mul_comm c,mul_assoc] at cr
  exact (mul_left_cancel₀ yn cr).symm
theorem patchSize (gd:g.natDegree≤ m) (bd:B.natDegree≤ e) (room:2*m+14≤ e)
  (an:A.natDegree≤13):
  (B+g^2*A).natDegree≤ e∧g∣(B+g^2*A)-B∧(g.natDegree< m→(B+g^2*A).coeff e=B.coeff e):=by
  have b1:(g^2*A).natDegree≤2*m+13:=natDegree_mul_le.trans
   (Nat.add_le_add (by rw[natDegree_pow];omega) an)
  refine ⟨(natDegree_add_le _ _).trans (max_le bd (by omega)),?_,?_⟩
  ·rw[add_sub_cancel_left,pow_two,mul_assoc];exact dvd_mul_right _ _
  ·intro _
   rw[coeff_add,coeff_eq_zero_of_natDegree_lt (show (g^2*A).natDegree< e by omega),add_zero]
end
section
open B6401KerDOrders B6407Prefix
section
theorem peelShift (x:L):compRingHom (C x+X)=shifted x:=by
 ext z<;>simp[shifted,taylor_apply,add_comm]
theorem gridOrd (x c:L) {s:ℕ} (u:high 1 (y+φ (C c)))
  (ord:OrdinaryOrder (shiftBi x c h) s):
  high s (V(y) (h.map (shifted x))):=by
  rw[shiftBi,peelShift] at ord
  rw[←CharTwo.sub_eq_add] at u
  apply high.chartOrder (P:=C c) (k:=1) _ u
  have b:=blow_divisible _ _ ord
  change C (X:L[X])^s∣((h.map (shifted x)).comp (C (C c)+X)).comp (C X*X) at b
  rw[comp_assoc,add_comp,C_comp,X_comp,←map_pow] at b
  rw[order,chartApply,pow_one]
  exact b
theorem splitShift (x c:L) (p:BiPoly L):
  (splitH (p.map (shifted x))).comp (C (C c)+X)=splitH (shiftBi x c p):=by
  rw[shiftBi,peelShift,splitH,splitH,map_comp,Polynomial.map_add,map_C,map_X,RingHom.comp_apply,
   coe_evalRingHom,eval_C]
theorem gridResidue (x c:L) {s:ℕ} (u:high 1 (y+φ (C c))) (ev:s%2=0)
  (ord:OrdinaryOrder (shiftBi x c h) (s+1))
  (odd:∀j:ℕ,j%2=1→(shiftBi x c h).coeff j=0):
  high (s+2) (V(y) (splitH (h.map (shifted x)))):=by
  have more:OrdinaryOrder (splitH (shiftBi x c h)) (s+2):=by
   intro i j ij
   rw[splitH,coeff_map,RingHom.comp_apply,coe_evalRingHom,coeff_C]
   split_ifs with iz
   ·by_cases j1:j< s+1
    ·rw[←coeff_zero_eq_eval_zero];exact ord 0 j (by omega)
    rw[odd j (by omega),eval_zero]
   ·rfl
  rw[←splitShift x c h] at more
  have b:=blow_divisible _ _ more
  change C (X:L[X])^(s+2)∣((splitH (h.map (shifted x))).comp (C (C c)+X)).comp (C X*X) at b
  rw[comp_assoc,add_comp,C_comp,X_comp,←map_pow] at b
  rw[←CharTwo.sub_eq_add] at u
  apply high.chartOrder (P:=C c) (k:=1) _ u
  rw[order,chartApply,pow_one];exact b
end
section
variable {I:Type}
def RankGrid (x α:L) (c:ℕ) (h:BiPoly L):Prop:=
 c=0∨∃s:ℕ,s%2=0∧c=3*s+4∧OrdinaryOrder (shiftBi x α h) (s+1) ∧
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
   dsimp only[p,q,z]
   rw[←move_map,←move_map,←map_mul,ye]
  have zs (i:I):V(z i) (h.map (shifted x))*d.d1 (z i)=V(z i) (f.map (shifted x)):=by
   have u:=congrArg (Grove.move x) (slo i).symm
   rw[map_mul,Grove.move_eval,Grove.move_eval,(move_d12 N x (y i)).1] at u
   exact u
  have zr (i:I):V(z i) (B.map (shifted x))=V(z i) (g.map (shifted x))^2*
   (V(z i) (h.map (shifted x))^3*d.d2 (z i)):=by
   have u:=congrArg (Grove.move x) (recov i)
   rw[map_mul,map_mul,map_pow,map_pow,Grove.move_eval,Grove.move_eval,Grove.move_eval,(move_d12 N x (y i)).2,mul_assoc] at u
   exact u
  have ag (j:I):X^(a j)∣form (g.map (shifted x)) m (p j) (q j):=by
   simpa only [sub_zero,map_zero] using pow_rootMultiplicity_dvd (form (g.map (shifted x)) m (p j) (q j)) 0
  intro i
  by_cases active:(p i).eval 0=α*(q i).eval 0∧c≠0
  ·obtain ⟨s,sev,ce,ord,odd⟩:=rank.resolve_left active.2
   obtain ⟨A,ad,ah⟩:=splitH_fact hh
   obtain ⟨size,dv,top⟩:=patchSize gh bh room (modQ_degree α ad fh hh)
   refine ⟨_,size,dv,top,?_⟩
   intro j cr
   have hit:=sameHit (pq i) active.1 cr
   obtain ⟨yy,u⟩:=finiteHit (pq j) hit (zy j)
   rw[kk j,if_pos hit,ce]
   exact chargeBound gh bh room (modQ_degree α ad fh hh) (qn j) (zy j) (zr j) (ag j)
    (jetHit N s α ah yy u (gridOrd x α u ord) (gridResidue x α u sev ord odd) (zs j))
  ·refine ⟨_,bh,by simp,fun _=>rfl,?_⟩
   intro j cr
   have ku:k j=0:=by
    rw[kk j];split_ifs with hit
    ·by_contra hn
     have cr':(p j*q i-q j*p i).eval 0=0:=by
      rw[eval_sub,eval_mul,eval_mul,sub_eq_zero] at cr ⊢
      rw[mul_comm,←cr,mul_comm]
     exact active ⟨sameHit (pq j) hit cr',hn⟩
    ·rfl
   rw[ku,Nat.add_zero]
   exact basePay N hh fh gh bh room (qn j) (zy j) (zs j) (zr j) (ag j)
end
end
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
section
section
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
end Sheet
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
section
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
  (wl:1048575≤ w) (tu:t≤345002):Nonempty (Vert w t g B):=by
  obtain ⟨c⟩:=tier_of gn (by omega) (by omega:B.natDegree≤31) wl tu
  let e:=max 13 B.natDegree
  refine ⟨⟨c.G,c.J,e,le_max_left _ _,max_le (by decide) bd,gd,le_max_right _ _,c.ge,c.le,c.gc,c.bc,c.reach,?_⟩⟩
  intro a
  rw[show e=B.natDegree from max_eq_right (by unfold e at a;omega)]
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
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
section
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
  have hn:h≠0:=fun eq=>by rw[eq,natDegree_zero] at hd;omega
  have bn:B≠0:=by
   intro b
   have m:=flat h dvd_rfl (by rw[b];exact dvd_zero _)
   omega
  obtain ⟨p,q,pd,_,a,u⟩:=sylv_zero hd.le bd z
  have pn:p≠0:=by
   intro n
   rw[n,mul_zero,add_zero] at a
   exact u n ((mul_eq_zero.mp a).resolve_left hn)
  let r:=GCDMonoid.gcd h B
  have rg:r.natDegree=0:=flat r (gcd_dvd_left _ _) (gcd_dvd_right _ _)
  have rn:r≠0:=by rintro eq;exact hn (zero_dvd_iff.mp (eq ▸ (show r∣h from gcd_dvd_left _ _)))
  have div:GCDMonoid.lcm h B∣B*p:=lcm_dvd ⟨-q,by linear_combination a⟩ (dvd_mul_right _ _)
  have k:h*B∣r*(B*p):=(GCDMonoid.gcd_mul_lcm h B).symm.dvd.trans (mul_dvd_mul_left _ div)
  rw[mul_left_comm r B,mul_comm h B] at k
  have l:=natDegree_le_of_dvd ((mul_dvd_mul_iff_left bn).mp k) (mul_ne_zero rn pn)
  rw[natDegree_mul rn pn,rg,zero_add,hd] at l
  exact (not_lt.mpr l) ((natDegree_lt_iff_degree_lt pn).mpr pd)
end
section
omit [CharP L 2] in
theorem co_deriv (hy:h.derivative=0)
  (bez:∃t:L[X],t≠0∧∃m n:L[X][X],C t=h*m+dXBi h*n)
  (div:p∣h):p.derivative=0:=by
  obtain ⟨t,tn,m,n,be⟩:=bez
  have e:p∣C t*p.derivative:=by
   obtain ⟨q,rfl⟩:=div
   rw[be,dXBi_mul]
   rw[derivative_mul] at hy
   refine ⟨q*m*p.derivative-dXBi p*n*q.derivative+dXBi q*n*p.derivative,?_⟩
   linear_combination dXBi p*n*hy
  by_contra pn
  have pr:p.natDegree≠0:=by
   intro z;apply pn;rw[eq_C_of_natDegree_eq_zero z,derivative_C]
  have b:=natDegree_le_of_dvd e (mul_ne_zero (C_ne_zero.mpr tn) pn)
  rw[natDegree_mul (C_ne_zero.mpr tn) pn,natDegree_C,zero_add] at b
  exact (not_le_of_gt (natDegree_derivative_lt pr)) b
omit [CharP L 2] in
theorem common_part (ag:h*g^2∣B.derivative+g^2*J51 h f h+h*(D51 h f g)^2)
  (hy:h.derivative=0)
  (bez:∃t:L[X],t≠0∧∃m n:L[X][X],C t=h*m+dXBi h*n)
  (hd:p∣h) (bd:p∣B):
  p∣g^2*(f^2*hasseDeriv 2 h):=by
  have d:p∣B.derivative:=by
   obtain ⟨q,rfl⟩:=bd
   rw[derivative_mul,co_deriv hy bez hd,zero_mul,zero_add]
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
  rw[J51,mul_add] at u
  exact (dvd_add_right v).mp u
end
section
theorem jet_res {e:ℕ} (j:Jet51 h f B g) (cp:IsRelPrime B (g^2))
  (bez:∃t:L[X],t≠0∧∃m n:L[X][X],C t=h*m+dXBi h*n)
  (mid:∃b:L[X],b≠0∧hasseDeriv 2 h=C b)
  (hd:h.natDegree=4) (fd:f.natDegree≤5) (rn:resultant f h 5 4≠0)
  (bd:B.natDegree≤ e):
  resultant h B 4 e≠0:=by
  obtain ⟨b,bn,hb⟩:=mid
  obtain ⟨m,n,_,_,eq⟩:=exists_mul_add_mul_eq_C_resultant f h fd hd.le (Or.inr (by decide))
  apply res_by_flat hd (by decide) bd
  intro p ph pb
  have a:p∣f^2*C b:=by
   rw[←hb]
   exact (cp.of_dvd_left pb).dvd_of_dvd_mul_left (common_part j.aligned j.hy bez ph pb)
  have b':p∣C (resultant f h 5 4)^2*C b:=by
   rw[←eq,add_sq,CharTwo.two_eq_zero (R:=L[X][X]),zero_mul,zero_mul,add_zero,add_mul,mul_pow]
   exact dvd_add (by rw[mul_right_comm];exact dvd_mul_of_dvd_left a _)
     (dvd_mul_of_dvd_left (dvd_pow (dvd_mul_of_dvd_left ph _) (by decide)) _)
  rw[←map_pow,←map_mul] at b'
  exact Nat.eq_zero_of_le_zero ((natDegree_le_of_dvd b' (C_ne_zero.mpr
   (mul_ne_zero (pow_ne_zero 2 rn) bn))).trans_eq (natDegree_C _))
end
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
section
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
 ·by_cases s:g=0
  ·exact Or.inl (pr s)
  ·exact Or.inr ⟨su (by omega),v.prim (by omega)⟩
 intro hc
 obtain ⟨A,b,d,q⟩:=fix hc
 exact ⟨A,b,d,fun i hi=>q i (by by_contra ne;rw[v.hit,if_neg ne] at hi;omega)⟩
end Bench
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial
open B6401ContactKerD B6407Prefix Sections51.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
namespace Outside
variable {h B:L[X][X]} {e c v t:ℕ} {P Q:I→ L[X]}
section
omit [CharP L 2] in
theorem pull {b:L[X]} {a:ℕ}
  (r:X^(3*a+2*v)∣X^(2*t)*b):
  X^(3*a+2*(v-t))∣X^(2*(t-v))*b:=by
  have n:X^(2*min v t)≠(0:L[X]):=pow_ne_zero _ X_ne_zero
  apply (mul_dvd_mul_iff_left n).mp
  rw[←pow_add,←mul_assoc,←pow_add,show 2*min v t+(3*a+2*(v-t))=3*a+2*v by omega,
   show 2*min v t+2*(t-v)=2*t by omega]
  exact r
omit [CharP L 2] in
theorem formC (B:L[X][X]) (e:ℕ) (u v t:L[X]):
  form (C t*B) e u v=t*form B e u v:=by
  simp only[form,coeff_C_mul,Finset.mul_sum,mul_assoc]
omit [CharP L 2] in
theorem charge (h:L[X][X]) (e:ℕ) (u v:L[X]) (c:ℕ)
  (fn:form (C (X^c)*h) e u v≠0):
  form h e u v≠0∧rootMultiplicity 0 (form (C (X^c)*h) e u v)=
    rootMultiplicity 0 (form h e u v)+c:=by
  rw[formC] at fn ⊢
  have n:=right_ne_zero_of_mul fn
  refine ⟨n,?_⟩
  rw[mul_comm]
  simpa using rootMultiplicity_mul_X_sub_C_pow (a:=(0:L)) (n:=c) n
omit [CharP L 2] in
theorem costs (rn:resultant (C (X^c)*h) B 4 e ≠0) (k:ℕ):
  resultant h (C (X^k)*B) 4 e≠0 ∧
  rootMultiplicity 0 (resultant h (C (X^k)*B) 4 e)+c*e=
   rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e)+k*4:=by
  rw[resultant_C_mul_left,←pow_mul] at rn ⊢
  have n:=right_ne_zero_of_mul rn
  rw[resultant_C_mul_right,←pow_mul]
  refine ⟨mul_ne_zero (pow_ne_zero _ X_ne_zero) n,?_⟩
  have eq (m:ℕ):rootMultiplicity 0 (X^m*resultant h B 4 e)=
   rootMultiplicity 0 (resultant h B 4 e)+m:=by
   rw[mul_comm]
   simpa using rootMultiplicity_mul_X_sub_C_pow (a:=(0:L)) (n:=m) n
  rw[eq,eq];omega
end
section
theorem build (hd:(C (X^c)*h).natDegree=4) (bd:B.natDegree≤ e)
  (rn:resultant (C (X^c)*h) B 4 e ≠0) (hn:h.map (evalRingHom 0)≠0)
  (vp:0< v→ B.map (evalRingHom 0)≠0) (qn:∀i,Q i≠0)
  (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
  (fn:∀i,form (C (X^c)*h) 4 (P i) (Q i)≠0)
  (raw:∀i,X^(3*rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))+2*v) ∣
   X^(2*t)*form B e (P i) (Q i)):
  Repair h (C (X^(2*(t-v)))*B) e P Q
   (fun i=>rootMultiplicity 0 (form h 4 (P i) (Q i))) (fun _=>0) 0 (2*(v-t)) 0 0:=by
  have n:X^c≠(0:L[X]):=pow_ne_zero _ X_ne_zero
  refine ⟨Or.inl (fun _=>rfl),?_,(natDegree_C_mul_le _ _).trans bd,(costs rn _).1,Or.inl hn,?_,
  qn,pq,fun i=>(charge _ _ _ _ _ (fn i)).1,fun i=>rfl,?_,fun a=>by omega⟩
  ·have f:h≠0:=by intro z;rw[z,Polynomial.map_zero] at hn;contradiction
   rw[natDegree_mul (C_ne_zero.mpr n) f,natDegree_C,zero_add] at hd
   exact hd
  ·intro pos
   rw[show t-v=0 by omega,mul_zero,pow_zero,C_1,one_mul]
   exact ⟨rfl,vp (by omega)⟩
  intro i
  rw[formC]
  have b:=pull (raw i)
  rw[(charge h _ _ _ _ (fn i)).2] at b
  exact (pow_dvd_pow _ (by omega)).trans b
end
section
end
section
end
end Outside
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
section
set_option maxHeartbeats 320000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial
open B6401ContactKerD B6407Prefix Sections51.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
namespace Frame
variable {w G H J e:ℕ} {g h B:L[X][X]} {P Q:I→ L[X]} (f:Frame w G H J e g h B P Q)
include f
omit [CharP L 2] in
theorem posPrim (x:Option L) (pos:0< varG w G g x):
  (chart w J B x).map (evalRingHom 0)≠0:=by
  refine (f.sheet.local_prim x).resolve_left (not_not.mpr ?_)
  apply Polynomial.ext
  intro i
  rw[coeff_map,coe_evalRingHom,coeff_zero]
  by_cases z:i=0
  ·subst i
   by_contra n
   exact (ne_of_gt pos) (rootMultiplicity_eq_zero n)
  have b:=f.sheet.gd
  have d:=(chart_ne f.sheet.gn w G x).2
  rw[coeff_eq_zero_of_natDegree_lt (p:=chart w G g x) (by omega),eval_zero]
end Frame
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
section
structure Prices52 (t n m r i J ℓ d:ℕ):Prop where
 capMass:ℓ≤n
 small:10*n+6*m+10*J≤138000
 short:r≤1700
 gain:24*t+80*n+92*m+128*r+104*i+80*J≤9152288
 first:2400*t+36200*ℓ+4800*m+51042*r+30281*i+36200*J<783627425+10000*n+9960*d
 firstLarge:4800*t+34200*n+14480*m+63842*r+40681*i+44200*J<1698856225
 second:9600*t+156400*ℓ+19200*m+243202*r+138321*i+156400*J<3256169025+40000*n+43320*d
 secondLarge:4800*t+38000*n+16000*m+76800*r+46400*i+48000*J<1778910800

import ProximityPrize.SubmissionBinaryLower.GroupOfFourthProjectiveGrid47
set_option linter.all false

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
open B6430Wall1R B6407NativePlace B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47
attribute [local irreducible] Ndom
open B6407NativePlace.Fourth47.Projective47 (zcop zmap zapply)
variable {U:Finset K} {P S:K→ K[X]} {r t u g:K[X]} {ix loss:ℕ}
theorem scaled_parity49 {v:L} {u:K[X]} (e:u.derivative=0) (D:KerD45Data) (c:L):
  Parity47 (shiftBi v c (F47 D u)) (shiftBi v c (H47 D u)):=by
 have pow (n:ℕ):derivative (u^n)=0:=by simp[derivative_pow,e]
 have vx:dXBi (F47 D u)=0∧(H47 D u).derivative=0∧(F47 D u).derivative=dXBi (H47 D u):=by
  apply three_equations47
  ·intro j
   rw[F47,large47,coeff_map,scale_coeff47 _ D.f0_natDegree_le,coe_mapRingHom,
    derivative_map,derivative_mul,(Native_eq47 D j).2.1,pow]
   simp
  ·intro j
   rw[F47,H47,large47,large47,coeff_map,coeff_map,scale_coeff47 _ D.f0_natDegree_le,
    scale_coeff47 _ D.f1_natDegree_eq.le,coe_mapRingHom,derivative_map,
    derivative_mul,(Native_eq47 D j).1,pow,mul_zero,add_zero,show 5-(2*j+1)=4-2*j by omega]
  ·intro j
   rw[H47,large47,coeff_map,scale_coeff47 _ D.f1_natDegree_eq.le,(Native_eq47 D j).2.2,zero_mul,map_zero]
 have z:shiftBi v c 0=0:=by simp[shiftBi]
 apply ofFlow47
 ·rw[(Tangent47.shiftD _ _ _).1,vx.1,z]
 ·rw[(Tangent47.shiftD _ _ _).2,vx.2.1,z]
 ·rw[(Tangent47.shiftD _ _ _).2,(Tangent47.shiftD _ _ _).1,vx.2.2]
open Jet49
theorem outside_deck49 (B:ℕ) (f h:BiPoly L) (x:L)
  (fc:f.natDegree≤5) (hc:h.natDegree=4)
  (prim:residue (shiftBi x 0 f)≠0∨residue (shiftBi x 0 h)≠0)
  (rn:resultant f h 5 4≠0) (p:Parity47 (shiftBi x 0 f) (shiftBi x 0 h)) {bon:ℕ}
  (permit:Shift.Check54 f h x 0 0 B
   (max (profit51 x (rootMultiplicity x (resultant f h 5 4)) (h.coeff 4) (h.coeff 2)) bon)):
  ∃d:Deck L,d.cost+20000000*max (max (cash51 x (h.coeff 4) (h.coeff 2) (rootMultiplicity x (resultant f h 5 4)) 25)
   (rootMultiplicity x (resultant f h 5 4)+bon-25)) (creditD53 x (rootMultiplicity x (resultant f h 5 4)) (h.coeff 4) (h.coeff 2) (f.coeff 2))≤10000^2*rootMultiplicity x (resultant f h 5 4) ∧
   ∀P:L[X],h.eval P≠0→f.eval P=h.eval P*P.derivative →
    rootMultiplicity x (h.eval P)≤ B →
    10000*rootMultiplicity x (h.eval P)≤ d.reward (taylor x P) ∧
    d.count (taylor x P)≤ rootMultiplicity x (h.eval P):=by
 by_cases big:25≤ rootMultiplicity x (resultant f h 5 4)+bon
 ·have s:Shift f h x 0:=⟨fc,hc,rn,prim,p.hodd,p.fe⟩
  by_cases high:25≤rootMultiplicity x (resultant f h 5 4)∧max (cash51 x (h.coeff 4) (h.coeff 2) (rootMultiplicity x (resultant f h 5 4)) 25)
   (rootMultiplicity x (resultant f h 5 4)+bon-25)≤
   creditD53 x (rootMultiplicity x (resultant f h 5 4)) (h.coeff 4) (h.coeff 2) (f.coeff 2)
  ·rw[max_eq_right high.2]
   obtain ⟨d,c,r⟩:=s.baseD53 B high.1
   refine ⟨d,c,?_⟩
   intro P hn eq cap
   obtain ⟨rw,m⟩:=r P hn eq cap
   exact ⟨rw.ge,m⟩
  have zz:creditD53 x (rootMultiplicity x (resultant f h 5 4)) (h.coeff 4) (h.coeff 2) (f.coeff 2) ≤
    max (cash51 x (h.coeff 4) (h.coeff 2) (rootMultiplicity x (resultant f h 5 4)) 25) (rootMultiplicity x (resultant f h 5 4)+bon-25):=by
   by_cases b:25≤rootMultiplicity x (resultant f h 5 4)
   ·exact le_of_not_ge (fun le=>high ⟨b,le⟩)
   simp only[creditD53,b,false_and,ite_false,Nat.zero_le]
  rw[max_eq_left zz]
  obtain ⟨d,c,r⟩ :=s.base B permit
  refine ⟨d,by unfold cash51;split<;>omega,?_⟩
  intro P hn eq cap
  obtain ⟨rw,m⟩:=r P hn eq cap
  exact ⟨rw.ge,m⟩
 have nb:¬25≤rootMultiplicity x (resultant f h 5 4):=by omega
 have cz (a b c:L[X]):creditD53 x (rootMultiplicity x (resultant f h 5 4)) a b c=0:=by
  simp only[creditD53,nb,false_and,ite_false]
 rw[(cash_cap51).2 (lt_of_not_ge nb),Nat.sub_eq_zero_of_le (le_of_not_ge big),cz,max_self,max_self,mul_zero]
 simp only[add_zero]
 exact outside_deck47 B f h x fc hc prim rn
noncomputable def tagD53 (D:KerD45Data) (v:L):ℕ :=
 20000000*max
  (max (cash51 v ((D.gj 2).map ι) ((D.gj 1).map ι) (rootMultiplicity v (resultant47 D)) 25)
   (Light54.cash D v (rootMultiplicity v (resultant47 D)) 25))
  (creditD53 v (rootMultiplicity v (resultant47 D)) ((D.gj 2).map ι) ((D.gj 1).map ι)
   ((D.f0.coeff 2).map ι))
theorem scaleD53 (D:KerD45Data) (v:L) {u:K[X]} (cv:(u.map ι).eval v≠0) (R:ℕ):
  creditD53 v R ((H47 D u).coeff 4) ((H47 D u).coeff 2) ((F47 D u).coeff 2)=
  creditD53 v R ((D.gj 2).map ι) ((D.gj 1).map ι) ((D.f0.coeff 2).map ι):=by
 have ha:D.f1.coeff 4=D.gj 2:=D.f1_coeff_even 2
 have hb:D.f1.coeff 2=D.gj 1:=D.f1_coeff_even 1
 have part (a:L[X]) (k:ℕ):rootMultiplicity v (a*(u.map ι)^k)=rootMultiplicity v a ∧
   (a*(u.map ι)^k=0↔a=0):=by
  have un:(u.map ι)^k≠0:=pow_ne_zero _ (fun h=>cv (by rw[h,eval_zero]))
  have nt:¬IsRoot ((u.map ι)^k) v:=by rw[IsRoot,eval_pow];exact pow_ne_zero _ cv
  by_cases an:a=0
  ·simp[an]
  have nz:=mul_ne_zero an un
  simp only[rootMultiplicity_mul nz,rootMultiplicity_eq_zero nt,add_zero,nz,an,iff_self,and_self]
 simp only[H47,F47,large47,coeff_map,scale_coeff47 _ D.f1_natDegree_eq.le,
  scale_coeff47 _ D.f0_natDegree_le,ha,hb,coe_mapRingHom,show (4:ℕ)-4=0 by decide,
  pow_zero,mul_one,Polynomial.map_mul,Polynomial.map_pow]
 simp only[creditD53,ne_eq,(part _ _).2,(part _ _).1]
namespace Graph47
noncomputable section
variable (a:Graph47 D U P S r t u g ix loss)
include a
theorem outside49 (ct:ChartNative47 D) (v:L) (tt:zmap v t≠0):
  ∃d:Slot47,d.d.cost+tagD53 D v≤10000^2*rootMultiplicity v (resultant47 D) ∧
   (∀i∈U,10000*ord v (hval D P S t i)≤ d.credit i∧d.cnt i i≤ ord v (hval D P S t i)) ∧
   (∀i∈U,∀j∈U,i≠j→ d.cnt i j≤ ord v (dif P S i j)):=by
 let V:=U.filter fun i=>zmap v (S i*t)≠0
 have sub:V⊆U:=Finset.filter_subset _ _
 obtain ⟨c,b,cn,der,eq,nz⟩:=common47 V (q t S) (fun _ hi=>a.qn (sub hi))
 have cv:(c.map ι).eval v≠0:=nz v (fun _ hi=>(Finset.mem_filter.mp hi).2)
 have w:=scalar_upper47 D c
 have hh:residue (shiftBi v 0 (F47 D c))≠0∨residue (shiftBi v 0 (H47 D c))≠0:=
  (ct.prim v).imp (scale_prim47 D.f0_natDegree_le v cv) (scale_prim47 D.f1_natDegree_eq.le v cv)
 have rn:resultant (F47 D c) (H47 D c) 5 4≠0:=by
  rw[scalar_scale47]
  exact mul_ne_zero (pow_ne_zero _ (mapped cn)) ct.rn
 have nt:¬IsRoot ((c.map ι)^20) v:=by rw[IsRoot,eval_pow];exact pow_ne_zero _ cv
 let m (i:K):=ord v (hval D P S t i)
 obtain ⟨d,fee,gain⟩:=outside_deck49 (V.sup m) (F47 D c) (H47 D c) v w.1 w.2 hh rn (scaled_parity49 der D 0)
   (Lit54.grant D der cv (Nat.zero_le _) w.1 w.2)
 rw[scalar_scale47,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (mapped cn)) ct.rn),
  rootMultiplicity_eq_zero nt,zero_add,cash51,scale_profit51 D v cv,scaleD53 D v cv] at fee
 let z (i:K):=(b i*P i).map ι
 let e:Slot47:=⟨d,(·∈V),fun i=>taylor v (z i)⟩
 refine ⟨e,by rw[tagD53,cash51,Light54.cash];exact fee,?_,?_⟩
 ·intro i hi
  rw[Slot47.self]
  by_cases vi:i∈V
  ·obtain ⟨g,n,h⟩:=scalar_sect47 cn der (eq i vi) (a.graph i hi)
   have ev:((b i).map ι).eval v≠0:=by
    intro ze
    rw[eq i vi,Polynomial.map_mul,eval_mul,ze,mul_zero] at cv
    exact cv rfl
   have nb:¬IsRoot (((b i).map ι)^4) v:=by rw[IsRoot,eval_pow];exact pow_ne_zero _ ev
   have mv:rootMultiplicity v ((H47 D c).eval (z i))=ord v (hval D P S t i):=by
    unfold z
    rw[h,rootMultiplicity_mul (h ▸ n),rootMultiplicity_eq_zero nb,zero_add]
    rfl
   have gh:=gain (z i) n g (mv.le.trans (Finset.le_sup (f:=m) vi))
   rw[mv] at gh
   simpa only [e,Slot47.credit,if_pos vi] using gh
  ·have ze:zmap v (S i*t)=0:=by
    by_contra no
    exact vi (Finset.mem_filter.mpr ⟨hi,no⟩)
   simp[a.pole v tt i hi ze,e,vi]
 ·intro i hi j hj ne
  apply e.bound
  intro k li lj dv
  have e0 (h:K) (hh:h∈V):z h*(S h*t).map ι=(c.map ι)*(P h).map ι:=by
   unfold z
   rw[eq h hh]
   simp only[q,Polynomial.map_mul]
   ring
  exact a.match_bound hi hj ne cv (e0 i li) (e0 j lj) k dv
end
end Graph47
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
section
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
open B6430Wall1R B6407NativePlace B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47
attribute [local irreducible] Ndom
open B6407NativePlace.Fourth47.Projective47 (zcop zmap zapply)
variable {U:Finset K} {P S:K→ K[X]} {r t u g:K[X]} {ix loss:ℕ}
namespace Graph47
noncomputable section
variable (a:Graph47 D U P S r t u g ix loss)
section
def fee (r t u g:K[X]) (v:L) :=
 20*ord v r+9*ord v u+19*ord v t+6*ord v g
def take (r t u g:K[X]) (v:L) :=
 4*ord v r+ord v u+4*ord v t+ord v g
def openAt (r t:K[X]) (v:L):Prop:=zmap v r≠0∧zmap v t≠0
include a
theorem rzero (v:L) (hr:zmap v r≠0):ord v r=0∧ord v u=0:=by
 have hd:=ord_dvd v (pow_ne_zero _ a.rn) a.ur
 rw[ord_pow v a.rn,ord_zero hr] at hd
 exact ⟨ord_zero hr,by omega⟩
theorem tzero (v:L) (ht:zmap v t≠0):ord v t=0∧ord v g=0:=by
 have hd:=ord_dvd v a.tn a.gt
 rw[ord_zero ht] at hd
 exact ⟨ord_zero ht,by omega⟩
theorem empty (v:L) (h:openAt r t v) :
  fee r t u g v=0∧take r t u g v=0∧ord v r=0:=by
 obtain ⟨ra,ub⟩:=a.rzero v h.1
 obtain ⟨ta,gb⟩:=a.tzero v h.2
 simp[fee,take,ra,ub,ta,gb]
theorem covered (v:L) (e:¬openAt r t v) :
  fee r t u g v≤ rootMultiplicity v (resultant47 D) ∧
  ∀j∈U,ord v (hval D P S t j)=take r t u g v:=by
 have re:rootMultiplicity v (resultant47 D)=ord v D.ResY:=by
  unfold resultant47 ord h f
  rw[resultant_map_map]
  rfl
 rw[re]
 unfold fee take
 by_cases hr:zmap v r=0
 ·have tn:=((zcop _ _).mp a.rt v).resolve_left (not_not.mpr hr)
  obtain ⟨to',go⟩:=a.tzero v tn
  rw[to',go]
  constructor
  ·have h:=ord_dvd v D.ResY_ne_zero a.res
   rw[ord_add v (mul_ne_zero (pow_ne_zero _ a.rn) (pow_ne_zero _ a.un)),
     ord_pow v a.rn,ord_pow v a.un] at h
   omega
  intro i hi
  obtain ⟨M,eq,c⟩:=a.rm _ hi
  have m:=((zcop _ _).mp c v).resolve_right (not_not.mpr hr)
  have n:=a.hn hi
  unfold hval at n ⊢
  rw[eq] at n ⊢
  rw[ord_add _ n,ord_add _ (left_ne_zero_of_mul n),ord_pow v a.rn,ord_zero m]<;>omega
 ·have tt:zmap v t=0:=by by_contra ht;exact e ⟨hr,ht⟩
  obtain ⟨ro,uo⟩:=a.rzero v hr
  rw[ro,uo]
  constructor
  ·have h:=ord_dvd v D.ResY_ne_zero a.trs.2.1
   rw[ord_add v (mul_ne_zero (pow_ne_zero _ a.tn) (pow_ne_zero _ a.gn)),
     ord_pow v a.tn,ord_pow v a.gn] at h
   omega
  intro i hi
  obtain ⟨M,eq,c⟩:=a.tm _ hi
  have m:=((zcop _ _).mp c v).resolve_right (not_not.mpr tt)
  have n:=a.hn hi
  unfold hval at n ⊢
  rw[eq] at n ⊢
  rw[ord_add _ n,ord_add _ (left_ne_zero_of_mul n),ord_pow v a.tn,ord_zero m]<;>omega
end
section
def pilot (D:KerD45Data) (t:K[X]) (i:I) :=
 flag (D.k i=1∧t.eval (BinaryIRSProfile.domain i)=0)
theorem pilot_sum (D:KerD45Data) (t:K[X]) :
  (∑i,pilot D t i)=Tloss47 D t:=by
 unfold pilot Tloss47
 exact flag_sum _
def gain49 (D:KerD45Data) (r t u:K[X]) (v:L) :=
 20000000*(refund49 D r (t^2*u) v-(ord v u+9*ord v t))
private theorem re49 (D:KerD45Data) (v:L) :
  rootMultiplicity v (resultant47 D)=ord v D.ResY:=by
 unfold resultant47 ord h f
 rw[resultant_map_map]
 rfl
theorem light_mono54 {D:KerD45Data} {v:L} {r due t:ℕ} (h:t≤due):
 Light54.cash D v r due≤Light54.cash D v r t:=by
 unfold Light54.cash
 omega
theorem on_grid49 (D:KerD45Data) (r t u:K[X]) (i:I) (closed:ord (x i) (t^2*u)=0):
  gain49 D r t u (x i)≤ tag51 D (x i) (45+21*(if D.k i≤1 then 1 else 0)):=by
 have node:=square_polar_order_locator (x i) ⟨i,rfl⟩
 rw[extended_polynomial_order] at node
 have lo:=terminal_allowance_at (D:=D) (x:=x i) (j:=i) rfl
 unfold gain49 refund49 tag51
 rw[re49,lo]
 unfold ord ι at closed ⊢
 rw[closed,show ∀R c i,poleCash53 R c 0 i=0 from fun _ _ _=>rfl]
 have nn:rootMultiplicity (x i) (Ndom.map (algebraMap K L))≠0:=by omega
 simp only[nn,and_false,ite_false,max_eq_right (Nat.zero_le _)]
 apply Nat.mul_le_mul_left
 apply le_trans (Nat.sub_le _ _)
 apply max_le_max
 ·apply Jet49.guard_mono51
  split_ifs<;>omega
 split
 ·apply light_mono54
  split_ifs<;>omega
 exact Nat.zero_le _
theorem off_grid49 (D:KerD45Data) (r t u:K[X]) (v:L) (closed:ord v (t^2*u)=0):
  gain49 D r t u v≤ tagD53 D v:=by
 unfold gain49 refund49 tagD53
 rw[re49]
 unfold ord ι at closed ⊢
 rw[closed,show ∀R c i,poleCash53 R c 0 i=0 from fun _ _ _=>rfl]
 apply Nat.mul_le_mul_left
 apply le_trans (Nat.sub_le _ _)
 rw[max_assoc]
 apply max_le_max
 ·apply Jet49.guard_mono51
  omega
 rw[max_comm]
 apply max_le_max
 ·split
  ·apply light_mono54
   omega
  exact Nat.zero_le _
 split<;>omega
include a
theorem closed53 (v:L) (h:openAt r t v):ord v (t^2*u)=0:=by
 rw[ord_add v (mul_ne_zero (pow_ne_zero 2 a.tn) a.un),ord_pow v a.tn,
  (a.rzero v h.1).2,(a.tzero v h.2).1]
theorem simple67 (v:L):ord v g≤1:=by
 have sep:g.Separable:=a.trs.1
 exact rootMultiplicity_le_one_of_separable (sep.map (f:=algebraMap K L)) v
theorem covered_fee49 (v:L)
  (e:fee r t u g v≤ rootMultiplicity v (resultant47 D)):
  gain49 D r t u v+10000^2*fee r t u g v≤10000^2*rootMultiplicity v (resultant47 D):=by
 have pole:=ord_add v (mul_ne_zero (pow_ne_zero 2 a.tn) a.un)
 rw[ord_pow v a.tn] at pole
 have tg:=ord_dvd v a.tn a.gt
 have sg:=a.simple67 v
 unfold gain49
 rw[show (10000:ℕ)^2=20000000*5 by decide,mul_assoc,mul_assoc,←Nat.mul_add]
 apply Nat.mul_le_mul_left
 unfold refund49
 rw[re49] at e ⊢
 unfold fee at e ⊢
 unfold ord ι at *
 rw[show ∀ x y d:ℕ,max x y-d=max (x-d) (y-d) from by intros;omega,← max_add_add_right,max_le_iff]
 constructor
 ·apply Jet49.guard_due51 (by omega) (by omega) e
 rw[show ∀ x y d:ℕ,max x y-d=max (x-d) (y-d) from by intros;omega,← max_add_add_right,max_le_iff]
 constructor
 case right =>
  split
  ·have h:=Light54.cash_le D v (R:=rootMultiplicity v (D.ResY.map (algebraMap K L)))
    (due:=25+20*rootMultiplicity v (Ndom.map (algebraMap K L))+21*(squarePolarAllowance D v).toNat) (by omega)
   omega
  omega
 split
 ·have:=Jet49.creditDcap53 v (rootMultiplicity v (D.ResY.map (algebraMap K L)))
   ((D.gj 2).map (algebraMap K L)) ((D.gj 1).map (algebraMap K L))
   ((D.f0.coeff 2).map (algebraMap K L))
  omega
 unfold poleCash53
 split<;>omega
omit a in
private theorem guardPilot52 {v:L} {b c:L[X]} {R due toll debit fee:ℕ}
  (d:debit+7≤toll) (f:fee+34≤due+debit) (e:fee+6≤R):
  Jet49.guarded51 v b c R due toll-debit+5*fee+7≤5*R:=by
 by_cases h:R<due
 ·rw[Jet49.guarded51,(Jet49.cash_cap51).2 h]
  omega
 unfold Jet49.guarded51
 omega
theorem pilot_fee52 (i:I) (hk:D.k i=1) (ht:t.eval (BinaryIRSProfile.domain i)=0)
  (rn:zmap (x i) r≠0):
  gain49 D r t u (x i)+10000^2*fee r t u g (x i)+20000000*7≤
   10000^2*rootMultiplicity (x i) (resultant47 D):=by
 let h:=X-C (BinaryIRSProfile.domain i)
 have hn:h≠0:=X_sub_C_ne_zero _
 have hd:0<ord (x i) h:=by
  change 0<rootMultiplicity (ι (BinaryIRSProfile.domain i)) (h.map ι)
  rw[←eq_rootMultiplicity_map ι.injective]
  exact (rootMultiplicity_pos hn).mpr (by simp[h,IsRoot])
 have t0:=ord_dvd (x i) a.tn (show h∣t from dvd_iff_isRoot.mpr ht)
 have tg:=ord_dvd (x i) a.tn a.gt
 have sg:=a.simple67 (x i)
 obtain ⟨ro,uo⟩:=a.rzero (x i) rn
 have e:=ord_dvd (x i) D.ResY_ne_zero (a.trs.2.2 i hk ht)
 have n:=mul_ne_zero (pow_ne_zero 19 a.tn) (pow_ne_zero 6 a.gn)
 rw[ord_add _ (mul_ne_zero n (pow_ne_zero 6 hn)),ord_add _ n,
  ord_pow _ a.tn,ord_pow _ a.gn,ord_pow _ hn] at e
 have pole:=ord_add (x i) (mul_ne_zero (pow_ne_zero 2 a.tn) a.un)
 rw[ord_pow _ a.tn] at pole
 unfold gain49
 rw[show (10000:ℕ)^2=20000000*5 by decide,mul_assoc,mul_assoc,←Nat.mul_add,←Nat.mul_add]
 apply Nat.mul_le_mul_left
 unfold refund49
 rw[re49]
 unfold fee
 unfold ord ι at *
 rw[show ∀ x y d:ℕ,max x y-d=max (x-d) (y-d) from by intros;omega,← max_add_add_right,← max_add_add_right,max_le_iff]
 constructor
 ·apply guardPilot52<;>omega
 have lo:=terminal_allowance_at (D:=D) (x:=x i) (j:=i) rfl
 rw[if_neg (by omega),if_neg (by omega),max_eq_left (Nat.zero_le _),lo,hk,if_pos (by decide)]
 unfold poleCash53
 split<;>omega
theorem finite_grid47 (ct:ChartNative47 D) (i:I) (cap:D.k i≤3) :
  ∃ (d:Slot47) (c:ℕ),c=0∧(t.eval (BinaryIRSProfile.domain i)=0→d=Slot47.blank) ∧
  d.d.cost+gain49 D r t u (x i)+10000^2*fee r t u g (x i)+3050000000*zero D i+1420000000*one D i+2580250000*pilot D t i ≤
   10000^2*rootMultiplicity (x i) (resultant47 D)+3870250000+3229750000*three D i+200000*c ∧
  (i∈regular D → [y D i]∈d.d.keys∧d.d.wt [y D i]=70500∧∀j∈U,
   (70500:ℤ)^2≤d.value j [y D i]*d.value j [y D i]+4100000000*(getFit D P S t j i:ℤ)) ∧
  (t.eval (BinaryIRSProfile.domain i)≠0 →
   (D.k i=3 → [y D i]∈d.d.keys∧d.d.wt [y D i]=100000∧∀j∈U,d.scored j [y D i]→i∈fitsProjective47 D (P j) (S j*t) t) ∧
   (D.k i=1 → [y D i]∈d.d.keys∧20250≤d.d.wt [y D i]∧∀j∈U,d.scored j [y D i]→i∈fitsProjective47 D (P j) (S j*t) t)) ∧
  (∀j∈U,10000*ord (x i) (hval D P S t j)+40500*getFit D P S t j i+9500*three D i+c ≤
    d.credit j+10000*take r t u g (x i) ∧
    d.cnt j j+2*getFit D P S t j i≤ord (x i) (hval D P S t j)+4*(zero D i+one D i)) ∧
  (∀j∈U,∀k∈U,j≠k→ d.cnt j k+ord (x i) r≤ ord (x i) (dif P S j k)):=by
 have zx (p:K[X]):zmap (x i) p=ι (p.eval (BinaryIRSProfile.domain i)):=eval_map_apply ι _
 have rn:zmap (x i) r≠0:=by rw[zx];exact (map_ne_zero_iff ι ι.injective).mpr (grid_unit47 a.rc i)
 by_cases tn:t.eval (BinaryIRSProfile.domain i)≠0
 ·have tt:zmap (x i) t≠0:=by rw[zx];exact (map_ne_zero_iff ι ι.injective).mpr tn
  obtain ⟨f0,g0,h0⟩:=a.empty (x i) ⟨rn,tt⟩
  simp only[f0,g0,h0,mul_zero,add_zero]
  simp only[show pilot D t i=0 by simp[pilot,flag,tn],mul_zero,add_zero]
  obtain ⟨d,c,cz,b,m,m13,e,p⟩:=a.at_grid ct i cap tn
  exact ⟨d,c,cz,fun z=>False.elim (tn z),by have :=on_grid49 D r t u i (a.closed53 _ ⟨rn,tt⟩); omega,m,fun _=>m13,e,p⟩
 ·have ht:¬openAt r t (x i):=by intro hu;apply hu.2;rw[zx,not_not.mp tn,map_zero]
  have low:D.k i≤1:=Nat.le_of_not_gt fun h=>tn (a.clear i h)
  obtain ⟨fee0,cm⟩:=a.covered (x i) ht
  have th:three D i=0:=by unfold three flag;split_ifs<;>omega
  refine ⟨Slot47.blank,0,rfl,fun _=>rfl,?_,?_,fun h=>False.elim (tn h),?_,?_⟩
  ·have h:=a.covered_fee49 _ fee0
   rw[Slot47.blank_cost,th]
   have hs:D.k i=1→gain49 D r t u (x i)+10000^2*fee r t u g (x i)+20000000*7≤
     10000^2*rootMultiplicity (x i) (resultant47 D):=
    fun hk=>a.pilot_fee52 i hk (not_not.mp tn) rn
   unfold zero one pilot flag
   have:=not_not.mp tn
   split_ifs<;>omega
  ·intro reg
   have :=(Finset.mem_filter.mp reg).2
   omega
  ·intro j hj
   have get:getFit D P S t j i=0:=by simp[getFit,fitsProjective47,tn,flag]
   rw[get,th,Slot47.blank_cnt,Slot47.blank_credit,cm j hj]
   omega
  ·intro j hj k hk ne
   rw[Slot47.blank_cnt,ord_zero rn,zero_add]
   exact Nat.zero_le _
theorem finite_out47 (ct:ChartNative47 D) (v:L) :
  ∃d:Slot47,(zmap v t=0→d=Slot47.blank)∧d.d.cost+gain49 D r t u v+10000^2*fee r t u g v≤10000^2*rootMultiplicity v (resultant47 D) ∧
   (∀i∈U,10000*ord v (hval D P S t i)≤ d.credit i+10000*take r t u g v ∧
    d.cnt i i≤ ord v (hval D P S t i)) ∧
   (∀i∈U,∀j∈U,i≠j→ d.cnt i j+ord v r≤ ord v (dif P S i j)):=by
 by_cases h:openAt r t v
 ·obtain ⟨f0,g0,h0⟩:=a.empty v h
  simp only[f0,g0,h0,mul_zero,add_zero]
  obtain ⟨d,b,e,p⟩:=a.outside49 ct v h.2
  exact ⟨d,fun z=>False.elim (h.2 z),by have :=off_grid49 D r t u v (a.closed53 _ h); omega,e,p⟩
 obtain ⟨fee0,cm⟩:=a.covered v h
 refine ⟨Slot47.blank,fun _=>rfl,?_,?_,?_⟩
 ·rw[Slot47.blank_cost,zero_add]
  exact a.covered_fee49 _ fee0
 ·intro j hj
  rw[Slot47.blank_cnt,Slot47.blank_credit,cm j hj]
  omega
 ·intro j hj k hk ne
  rw[Slot47.blank_cnt,zero_add]
  exact ord_dvd v (a.dn hj hk ne) (a.pair j hj k hk ne).2
def kept50 (D:KerD45Data) (P S:K→ K[X]) (t:K[X]) (j:K) (C:Finset I) (i:I):=
 flag (i∈(fitsProjective47 D (P j) (S j*t) t)\C)
omit a in
theorem saved50 (C:Finset I):(∑i,flag (i∈C))=C.card:=by
 simp only[flag_sum,Finset.filter_mem_eq_inter,Finset.univ_inter]
theorem grid50 (ct:ChartNative47 D) (i:I) (cap:D.k i≤3) (C:Finset I) (lo:∀j∈C,D.k j=0) :
  ∃ (d:Slot47) (c:ℕ),c=0∧(t.eval (BinaryIRSProfile.domain i)=0→d=Slot47.blank) ∧
  (i∈C→∀j∈U,d.cnt j j≤ ord (x i) (hval D P S t j)) ∧
  d.d.cost+gain49 D r t u (x i)+10000^2*fee r t u g (x i)+3050000000*zero D i+1420000000*one D i+2580250000*pilot D t i+820250000*flag (i∈C) ≤
   10000^2*rootMultiplicity (x i) (resultant47 D)+3870250000+3229750000*three D i+200000*c ∧
  (i∈regular D → [y D i]∈d.d.keys∧d.d.wt [y D i]=70500∧∀j∈U,
   (70500:ℤ)^2≤d.value j [y D i]*d.value j [y D i]+4100000000*(kept50 D P S t j C i:ℤ)) ∧
  (t.eval (BinaryIRSProfile.domain i)≠0 →
   (D.k i=3 → [y D i]∈d.d.keys∧d.d.wt [y D i]=100000∧∀j∈U,d.scored j [y D i]→i∈fitsProjective47 D (P j) (S j*t) t) ∧
   (D.k i=1 → [y D i]∈d.d.keys∧20250≤d.d.wt [y D i]∧∀j∈U,d.scored j [y D i]→i∈fitsProjective47 D (P j) (S j*t) t)) ∧
  (∀j∈U,10000*ord (x i) (hval D P S t j)+40500*kept50 D P S t j C i+9500*three D i+c ≤
    d.credit j+10000*take r t u g (x i) ∧
    d.cnt j j+2*kept50 D P S t j C i≤ord (x i) (hval D P S t j)+4*(zero D i+one D i)) ∧
  (∀j∈U,∀k∈U,j≠k→ d.cnt j k+ord (x i) r≤ ord (x i) (dif P S j k)):=by
 by_cases ci:i∈C
 ·have k:=lo i ci
  obtain ⟨d,dry,w,m,p⟩:=a.finite_out47 ct (x i)
  have e:∀j,kept50 D P S t j C i=0:=by intro j;simp[kept50,flag,ci]
  have zero0:zero D i=1:=by simp[zero,flag,k]
  have one0:one D i=0:=by simp[one,flag,k]
  have three0:three D i=0:=by simp[three,flag,k]
  have pilot0:pilot D t i=0:=by simp[pilot,flag,k]
  have ci0:flag (i∈C)=1:=by simp[flag,ci]
  simp only[e,zero0,one0,three0,pilot0,ci0]
  refine ⟨d,0,rfl,?_,fun _ j hj=>(m j hj).2,by omega,?_,fun _=>⟨fun h3=>by omega,fun h1=>by omega⟩,?_,p⟩
  ·intro h;apply dry;rw[show zmap (x i) t=ι (t.eval (BinaryIRSProfile.domain i)) from eval_map_apply ι _,h,map_zero]
  ·intro hi
   have :=(Finset.mem_filter.mp hi).2
   omega
  ·intro j hj
   obtain ⟨a,b⟩:=m j hj
   constructor<;>omega
 ·have e:∀j,kept50 D P S t j C i=getFit D P S t j i:=by intro j;simp[kept50,getFit,ci]
  have ci0:flag (i∈C)=0:=by simp[flag,ci]
  simp only[e,ci0,mul_zero,add_zero]
  obtain ⟨d,c,cz,dry,e⟩:=a.finite_grid47 ct i cap
  exact ⟨d,c,cz,dry,fun v=>False.elim (ci v),e⟩
end
section
def InfReady (D:KerD45Data) (ix:ℕ):Prop :=
 ∀ c:K[X],c≠0 →
  (∀p:L[X],p.natDegree≤1048575+ix+c.natDegree →
   ((H47 D c).eval p).natDegree≤ H D+4*(ix+c.natDegree)) ∧
  ∃ (d:Deck L) (v:ℕ),v≤4*ix ∧
   d.cost+9*10000^2*v≤10000^2*(R D+20*ix-(resultant47 D).natDegree) ∧
   ∀ p:L[X],p.natDegree≤1048575+ix+c.natDegree →
    (H47 D c).eval p≠0 → (F47 D c).eval p=(H47 D c).eval p*p.derivative →
    let m:=H D+4*(ix+c.natDegree)-((H47 D c).eval p).natDegree
    10000*m≤ d.reward (reflect (1048575+ix+c.natDegree) p)+10000*v ∧
    d.count (reflect (1048575+ix+c.natDegree) p)≤ m
def heightH (D:KerD45Data) (S:K→ K[X]) (t:K[X]) (ix:ℕ) (j:K):=
 H D+4*cover S t ix j
include a
theorem inf_pair {i j:K} (hi:i∈U) (hj:j∈U) (ne:i≠j)
  {c:K[X]} (cn:c≠0) {z w:L[X]}
  (ez:z*(S i*t).map ι=c.map ι*(P i).map ι)
  (ew:w*(S j*t).map ι=c.map ι*(P j).map ι)
  (dz:z.natDegree≤1048575+ix+c.natDegree) (dw:w.natDegree≤1048575+ix+c.natDegree)
  (l:ℕ) (dv:X^l∣reflect (1048575+ix+c.natDegree) z-reflect (1048575+ix+c.natDegree) w) :
  l≤ width S t ix i j-(dif P S i j).natDegree:=by
 let k:=1048575+ix+c.natDegree
 have pn:=mapped (a.dn hi hj ne)
 have nn:=mul_ne_zero (mapped cn) pn
 have eq:c.map ι*(dif P S i j).map ι=(z-w)*((S i).map ι*(S j).map ι*t.map ι):=by
  rw[dif,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul]
  rw[Polynomial.map_mul] at ez ew
  rw[CharTwo.sub_eq_add]
  linear_combination -(S j).map ι*ez-(S i).map ι*ew
 have dn:=left_ne_zero_of_mul (eq ▸ nn:(z-w)*((S i).map ι*(S j).map ι*t.map ι)≠0)
 have rn:reflect k (z-w)≠0:=fun h=>dn (reflect_eq_zero_iff.mp h)
 have dd:=(natDegree_sub_le z w).trans (max_le dz dw)
 have h:l≤ rootMultiplicity 0 (reflect k (z-w)):=by
  apply (le_rootMultiplicity_iff rn).mpr
  rw[C_0,sub_zero,reflect_sub]
  exact dv
 rw[reflection_order _ _ dn dd] at h
 have p:=congrArg natDegree eq
 have si:=mapped (a.base i hi).1
 have sj:=mapped (a.base j hj).1
 have st:=mapped a.tn
 rw[natDegree_mul (mapped cn) pn,natDegree_mul dn (mul_ne_zero (mul_ne_zero si sj) st),
  natDegree_mul (mul_ne_zero si sj) st,natDegree_mul si sj] at p
 simp only[natDegree_map] at p
 unfold width
 omega
theorem infinite47 (ready:InfReady D ix) :
  ∃ (d:Slot47) (v:ℕ),v≤4*ix ∧
   d.d.cost+9*10000^2*v≤10000^2*(R D+20*ix-(resultant47 D).natDegree) ∧
   (∀i∈U,(hval D P S t i).natDegree≤ heightH D S t ix i ∧
    10000*(heightH D S t ix i-(hval D P S t i).natDegree)≤ d.credit i+10000*v ∧
    d.cnt i i≤ heightH D S t ix i-(hval D P S t i).natDegree) ∧
   (∀i∈U,∀j∈U,i≠j→ d.cnt i j≤ width S t ix i j-(dif P S i j).natDegree):=by
 obtain ⟨c,b,cn,der,eq,_⟩:=common47 U (q t S) (fun _ hi=>a.qn hi)
 obtain ⟨height,d,v,cap,fee,earn⟩:=ready c cn
 let z (i:K):=(b i*P i).map ι
 let k:=1048575+ix+c.natDegree
 let w:Slot47:=⟨d,fun _=>True,fun i=>reflect k (z i)⟩
 have bn (i:K) (hi:i∈U):b i≠0:=right_ne_zero_of_mul
  (show q t S i*b i≠0 from (eq i hi) ▸ cn)
 have bd (i:K) (hi:i∈U):c.natDegree=(S i).natDegree+t.natDegree+(b i).natDegree:=by
  rw[eq i hi,natDegree_mul (a.qn hi) (bn i hi),q,natDegree_mul (a.base _ hi).1 a.tn]
 have zd (i:K) (hi:i∈U):(z i).natDegree≤ k:=by
  unfold z k
  rw[natDegree_map,bd i hi]
  have :=a.deg i hi
  exact natDegree_mul_le.trans (by omega)
 refine ⟨w,v,cap,fee,?_,?_⟩
 ·intro i hi
  obtain ⟨gr,n,e⟩:=scalar_sect47 cn der (eq i hi) (a.graph i hi)
  have h:=earn (z i) (zd i hi) n gr
  have sc:=height _ (zd i hi)
  have dd:((H47 D c).eval (z i)).natDegree=4*(b i).natDegree+(hval D P S t i).natDegree:=by
   unfold z
   have n₀:=mapped (a.hn hi)
   change (liftH D (P i) (q t S i)).map ι≠0 at n₀
   rw[e,natDegree_mul (pow_ne_zero 4 (mapped (bn i hi))) n₀,natDegree_pow,natDegree_map,natDegree_map]
   rfl
  dsimp only at h
  rw[dd] at h sc
  have be:=bd i hi
  unfold heightH cover
  rw[Slot47.self]
  simp only[w,Slot47.credit,ite_true,k]
  omega
 ·intro i hi j hj ne
  apply w.bound
  intro l _ _ dv
  have e (i:K) (hi:i∈U):z i*(S i*t).map ι=c.map ι*(P i).map ι:=by
   unfold z
   rw[eq i hi]
   simp only[q,Polynomial.map_mul]
   ring
  exact a.inf_pair hi hj ne cn (e i hi) (e j hj) (zd i hi) (zd j hj) l dv
end
end
end Graph47
end
section
open Polynomial B6401KerDOrders B6401ContactKerD B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47 B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
noncomputable section
variable {D:KerD45Data}
open B6401KerD2 (wdegBi natDegree_resultant_le_wdegBi)
section
section base
variable {F:Type*} [Field F]
theorem tight_weight47 (p:BiPoly F) (w r:ℕ) :
  WeightedCap w r p↔wdegBi w p≤ r:=by
 rw[B6401KerD2.wdegBi,Finset.sup_le_iff]
 simp only[WeightedCap,Polynomial.mem_support_iff]
theorem attained47 {p:BiPoly F} (pn:p≠0) (w r:ℕ) (eq:wdegBi w p=r) :
  ∃ j,(p.coeff j)≠0∧(p.coeff j).natDegree+j*w=r:=by
 subst r
 have ne:p.support.Nonempty:=Finset.nonempty_iff_ne_empty.mpr (mt Polynomial.support_eq_empty.mp pn)
 obtain ⟨j,hj,e⟩:=Finset.exists_mem_eq_sup p.support ne (fun j=>(p.coeff j).natDegree+j*w)
 exact ⟨j,Polynomial.mem_support_iff.mp hj,e.symm⟩
theorem primitive_weight47 {p:BiPoly F} (w r:ℕ)
  (cap:WeightedCap w r p) (pr:residue (infinityChart w r p)≠0) :
  ∃ j,(p.coeff j)≠0∧(p.coeff j).natDegree+j*w=r:=by
 by_contra! h
 apply pr
 ext j
 rw[residue,coeff_map,infinity_coeff,coeff_zero]
 change (reflect (r-j*w) (p.coeff j)).eval 0=0
 by_cases z:p.coeff j=0
 ·rw[z,reflect_eq_zero_iff.mpr rfl,eval_zero]
 have low: (p.coeff j).natDegree< r-j*w:=by
  have:=cap j z
  have:=h j z
  omega
 rw[←coeff_zero_eq_eval_zero,coeff_reflect,revAt_le (by omega:0≤ r-j*w),Nat.sub_zero]
 exact coeff_eq_zero_of_natDegree_lt low
end base
end
section
section large
variable {p:BiPoly K} {d:ℕ} (u:K[X]) (hp:p.natDegree≤ d)
include hp
theorem large_coeff47 (j:ℕ) :
  (large47 p u d).coeff j=(p.map (mapRingHom ι)).coeff j*(u.map ι)^(d-j):=by
 rw[large47,coeff_map,scale_coeff47 _ hp j,coeff_map,map_mul,map_pow]
 rfl
theorem large_weight47 (ix:ℕ) {w r:ℕ} (cap:WeightedCap w r (p.map (mapRingHom ι))) :
  WeightedCap (w+ix+u.natDegree) (r+d*(ix+u.natDegree)) (large47 p u d):=by
 intro j jn
 rw[large_coeff47 u hp] at jn ⊢
 have n:=left_ne_zero_of_mul jn
 have jle:j≤ d:=(le_natDegree_of_ne_zero n).trans (natDegree_map_le.trans hp)
 have a:=cap j n
 rw[natDegree_mul n (right_ne_zero_of_mul jn),natDegree_pow,natDegree_map]
 have z:=Nat.mul_le_mul_right ix jle
 have y:=Nat.mul_le_mul_right u.natDegree jle
 rw[mul_add,mul_add,mul_add,Nat.sub_mul]
 omega
theorem large_lower47 (un:u≠0) (ix w j:ℕ) (n:(p.map (mapRingHom ι)).coeff j≠0) :
  ((p.map (mapRingHom ι)).coeff j).natDegree+j*w+j*ix+d*u.natDegree≤
  wdegBi (w+ix+u.natDegree) (large47 p u d):=by
 have jle:j≤ d:=(le_natDegree_of_ne_zero n).trans (natDegree_map_le.trans hp)
 have y:=Nat.mul_le_mul_right u.natDegree jle
 have vn:(u.map ι)^(d-j)≠0:=pow_ne_zero _ (map_ne_zero un)
 have t:=((tight_weight47 (large47 p u d) (w+ix+u.natDegree) _).mpr le_rfl) j
 rw[large_coeff47 u hp] at t
 specialize t (mul_ne_zero n vn)
 rw[natDegree_mul n vn,natDegree_pow,natDegree_map,mul_add,mul_add,Nat.sub_mul] at t
 omega
end large
end
section
theorem weighted_height47 (ct:ChartNative47 D) (u:K[X]) (_un:u≠0) (ix:ℕ) (_small:ix≤10000) :
  ∀P:L[X],P.natDegree≤1048575+ix+u.natDegree→
  ((H47 D u).eval P).natDegree≤ H D+4*(ix+u.natDegree):=by
 intro P pd
 exact eval_degree_le_of_cap _ _ _ _ pd (large_weight47 u D.f1_natDegree_eq.le ix ct.hw)

import ProximityPrize.SubmissionBinaryLower.ShiftD53
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthProjectiveGrid47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option maxHeartbeats 3200000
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
 have pow (n:ℕ):derivative (u^n)=0:=by simp [derivative_pow,e]
 have vx:dXBi (F47 D u)=0∧(H47 D u).derivative=0∧(F47 D u).derivative=dXBi (H47 D u):=by
  apply three_equations47
  ·intro j
   rw [F47,large47,coeff_map,scale_coeff47 _ D.f0_natDegree_le,coe_mapRingHom,
    derivative_map,derivative_mul,(Native_eq47 D j).2.1,pow]
   simp
  ·intro j
   rw [F47,H47,large47,large47,coeff_map,coeff_map,scale_coeff47 _ D.f0_natDegree_le,
    scale_coeff47 _ D.f1_natDegree_eq.le,coe_mapRingHom,derivative_map,
    derivative_mul,(Native_eq47 D j).1,pow,mul_zero,add_zero,show 5-(2*j+1)=4-2*j by omega]
  ·intro j
   rw [H47,large47,coeff_map,scale_coeff47 _ D.f1_natDegree_eq.le,(Native_eq47 D j).2.2,zero_mul,map_zero]
 have z:shiftBi v c 0=0:=by simp [shiftBi]
 apply ofFlow47
 ·rw [(Tangent47.shiftD _ _ _).1,vx.1,z]
 ·rw [(Tangent47.shiftD _ _ _).2,vx.2.1,z]
 ·rw [(Tangent47.shiftD _ _ _).2,(Tangent47.shiftD _ _ _).1,vx.2.2]
open Jet49
theorem outside_deck49 (B:ℕ) (f h:BiPoly L) (x:L)
  (fc:f.natDegree≤5) (hc:h.natDegree=4)
  (prim:residue (shiftBi x 0 f)≠0∨residue (shiftBi x 0 h)≠0)
  (rn:resultant f h 5 4≠0) (p:Parity47 (shiftBi x 0 f) (shiftBi x 0 h)) {bon:ℕ}
  (permit:Shift.Check54 f h x 0 0 B
   (max (profit51 x (rootMultiplicity x (resultant f h 5 4)) (h.coeff 4) (h.coeff 2)) bon)):
  ∃d:Deck L,d.cost+17766125*max (max (cash51 x (h.coeff 4) (h.coeff 2) (rootMultiplicity x (resultant f h 5 4)) 25)
   (if 25≤rootMultiplicity x (resultant f h 5 4) then rootMultiplicity x (resultant f h 5 4)-25+bon else 0)) (creditD53 x (rootMultiplicity x (resultant f h 5 4)) (h.coeff 4) (h.coeff 2) (f.coeff 2))≤9425^2*rootMultiplicity x (resultant f h 5 4) ∧
   ∀P:L[X],h.eval P≠0→f.eval P=h.eval P*P.derivative →
    rootMultiplicity x (h.eval P)≤ B →
    9425*rootMultiplicity x (h.eval P)≤ d.reward (taylor x P) ∧
    d.count (taylor x P)≤ rootMultiplicity x (h.eval P):=by
 by_cases big:25≤ rootMultiplicity x (resultant f h 5 4)
 ·have s:Shift f h x 0:=⟨fc,hc,rn,prim,p.hodd,p.fe⟩
  by_cases high:max (cash51 x (h.coeff 4) (h.coeff 2) (rootMultiplicity x (resultant f h 5 4)) 25)
   (if 25≤rootMultiplicity x (resultant f h 5 4) then rootMultiplicity x (resultant f h 5 4)-25+bon else 0)≤
   creditD53 x (rootMultiplicity x (resultant f h 5 4)) (h.coeff 4) (h.coeff 2) (f.coeff 2)
  ·rw [max_eq_right high]
   obtain ⟨d,c,r⟩:=s.baseD53 B big
   refine ⟨d,c,?_⟩
   intro P hn eq cap
   obtain ⟨rw,m⟩:=r P hn eq cap
   exact ⟨rw.ge,m⟩
  rw [max_eq_left (le_of_not_ge high)]
  obtain ⟨d,c,r⟩ :=s.base B permit
  refine ⟨d,by rw [cash51,ite_eq_left big,ite_eq_left big,max_add_add_left];omega,?_⟩
  intro P hn eq cap
  obtain ⟨rw,m⟩:=r P hn eq cap
  exact ⟨rw.ge,m⟩
 have cz (a b c:L[X]):creditD53 x (rootMultiplicity x (resultant f h 5 4)) a b c=0:=by
  simp only [creditD53,big,false_and,ite_false]
 rw [(cash_cap51).2 (lt_of_not_ge big),if_neg big,cz,max_self,max_self,mul_zero]
 simp only [add_zero]
 exact outside_deck47 B f h x fc hc prim rn
noncomputable def tagD53 (D:KerD45Data) (v:L):ℕ :=
 17766125*max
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
  have un:(u.map ι)^k≠0:=pow_ne_zero _ (fun h=>cv (by rw [h,eval_zero]))
  have nt:¬IsRoot ((u.map ι)^k) v:=by rw [IsRoot,eval_pow];exact pow_ne_zero _ cv
  by_cases an:a=0
  ·simp [an]
  have nz:=mul_ne_zero an un
  simp only [rootMultiplicity_mul nz,rootMultiplicity_eq_zero nt,add_zero,nz,an,iff_self,and_self]
 simp only [H47,F47,large47,coeff_map,scale_coeff47 _ D.f1_natDegree_eq.le,
  scale_coeff47 _ D.f0_natDegree_le,ha,hb,coe_mapRingHom,show (4:ℕ)-4=0 by decide,
  pow_zero,mul_one,Polynomial.map_mul,Polynomial.map_pow]
 simp only [creditD53,ne_eq,(part _ _).2,(part _ _).1]
namespace Graph47
noncomputable section
variable (a:Graph47 D U P S r t u g ix loss)
include a
theorem outside49 (ct:ChartNative47 D) (v:L) (tt:zmap v t≠0):
  ∃d:Slot47,d.d.cost+tagD53 D v≤9425^2*rootMultiplicity v (resultant47 D) ∧
   (∀i∈U,9425*ord v (hval D P S t i)≤ d.credit i∧d.cnt i i≤ ord v (hval D P S t i)) ∧
   (∀i∈U,∀j∈U,i≠j→ d.cnt i j≤ ord v (dif P S i j)):=by
 let V:=U.filter fun i=>zmap v (S i*t)≠0
 have sub:V⊆U:=Finset.filter_subset _ _
 obtain ⟨c,b,cn,der,eq,nz⟩:=common47 V (q t S) (fun _ hi=>a.qn (sub hi))
 have cv:(c.map ι).eval v≠0:=nz v (fun _ hi=>(Finset.mem_filter.mp hi).2)
 have w:=scalar_upper47 D c
 have hh:residue (shiftBi v 0 (F47 D c))≠0∨residue (shiftBi v 0 (H47 D c))≠0:=
  (ct.prim v).imp (scale_prim47 D.f0_natDegree_le v cv) (scale_prim47 D.f1_natDegree_eq.le v cv)
 have rn:resultant (F47 D c) (H47 D c) 5 4≠0:=by
  rw [scalar_scale47]
  exact mul_ne_zero (pow_ne_zero _ (mapped cn)) ct.rn
 have nt:¬IsRoot ((c.map ι)^20) v:=by rw [IsRoot,eval_pow];exact pow_ne_zero _ cv
 let m (i:K):=ord v (hval D P S t i)
 obtain ⟨d,fee,gain⟩:=outside_deck49 (V.sup m) (F47 D c) (H47 D c) v w.1 w.2 hh rn (scaled_parity49 der D 0)
   (Lit54.grant D der cv (Nat.zero_le _) w.1 w.2)
 rw [scalar_scale47,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (mapped cn)) ct.rn),
  rootMultiplicity_eq_zero nt,zero_add,cash51,scale_profit51 D v cv,scaleD53 D v cv] at fee
 let z (i:K):=(b i*P i).map ι
 let e:Slot47:=⟨d,(·∈V),fun i=>taylor v (z i)⟩
 refine ⟨e,by rw [tagD53,cash51,Light54.cash];exact fee,?_,?_⟩
 ·intro i hi
  rw [Slot47.self]
  by_cases vi:i∈V
  ·obtain ⟨g,n,h⟩:=scalar_sect47 cn der (eq i vi) (a.graph i hi)
   have ev:((b i).map ι).eval v≠0:=by
    intro ze
    rw [eq i vi,Polynomial.map_mul,eval_mul,ze,mul_zero] at cv
    exact cv rfl
   have nb:¬IsRoot (((b i).map ι)^4) v:=by rw [IsRoot,eval_pow];exact pow_ne_zero _ ev
   have mv:rootMultiplicity v ((H47 D c).eval (z i))=ord v (hval D P S t i):=by
    unfold z
    rw [h,rootMultiplicity_mul (h ▸ n),rootMultiplicity_eq_zero nb,zero_add]
    rfl
   have gh:=gain (z i) n g (mv.le.trans (Finset.le_sup (f:=m) vi))
   rw [mv] at gh
   simpa only [e,Slot47.credit,if_pos vi] using gh
  ·have ze:zmap v (S i*t)=0:=by
    by_contra no
    exact vi (Finset.mem_filter.mpr ⟨hi,no⟩)
   simp [a.pole v tt i hi ze,e,vi]
 ·intro i hi j hj ne
  apply e.bound
  intro k li lj dv
  have e0 (h:K) (hh:h∈V):z h*(S h*t).map ι=(c.map ι)*(P h).map ι:=by
   unfold z
   rw [eq h hh]
   simp only [q,Polynomial.map_mul]
   ring
  exact a.match_bound hi hj ne cv (e0 i li) (e0 j lj) k dv

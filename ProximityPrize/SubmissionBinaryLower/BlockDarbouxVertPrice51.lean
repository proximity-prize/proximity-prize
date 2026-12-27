import ProximityPrize.SubmissionBinaryLower.B6401KerD2
import ProximityPrize.SubmissionBinaryLower.FourthJetMint49
set_option Elab.async false

set_option linter.all false
section UnitBlockDarbouxPushInf51
section
section
set_option maxHeartbeats 1300000
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
theorem form_eval {R:Type} [Field R] (p:R[X]) (n:ℕ) (u v:R) (vn:v≠0)
  (pn:p.natDegree≤ n):form p n u v=v^n*p.eval (u/v):=by
 rw[eval_eq_sum_range' (by exact Nat.lt_succ_of_le pn),Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro i hi
 have le:i≤ n:=Nat.le_of_lt_succ (Finset.mem_range.mp hi)
 rw[div_pow,show v^n=v^(n-i)*v^i by rw[←pow_add,Nat.sub_add_cancel le]]
 field_simp
theorem form_one {R:Type} [CommRing R] (p:R[X]) (n:ℕ) (u:R)
  (pn:p.natDegree≤ n):form p n u 1=p.eval u:=by
 rw[eval_eq_sum_range' (Nat.lt_succ_of_le pn)]
 simp[form]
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
section
def chart (w t:ℕ) (g:L[X][X]):Option L→ L[X][X]
 | some x=>g.map (shifted x)
 | none=>infinityChart w t g
def uni (t:ℕ) (p:L[X]):Option L→ L[X]
 | some x=>taylor x p
 | none=>reflect t p
def up (w:ℕ) (P Q:I→ L[X]) (x:Option L) (i:I):=uni (w+(Q i).natDegree) (P i) x
def dn (Q:I→ L[X]) (x:Option L) (i:I):=uni (Q i).natDegree (Q i) x
def valueG (w G d:ℕ) (g:L[X][X]) (P Q:I→ L[X]) (x:Option L) (i:I):=
  (form (chart w G g x) d (up w P Q x i) (dn Q x i)).rootMultiplicity 0
structure Sheet (w G J d e:ℕ) (g B:L[X][X]) (P Q:I→ L[X]):Prop where
  gd:g.natDegree≤ d
  lead:d*w≤ G ∨ e*w≤ J
  gn:g≠0
  bd:B.natDegree≤ e
  gc:WeightedCap w G g
  bc:WeightedCap w J B
  reach:(∃j:ℕ,g.coeff j≠0∧(g.coeff j).natDegree+j*w=G)∨(∃j:ℕ,B.coeff j≠0∧(B.coeff j).natDegree+j*w=J)
  rn:resultant g B d e≠0
  prim:∀x:L,g.map (evalRingHom x)≠0∨B.map (evalRingHom x)≠0
  qn:∀i,Q i≠0
  pq:∀i,∀x:L,(P i).eval x≠0∨(Q i).eval x≠0
  pd:∀i,(P i).natDegree≤ w+(Q i).natDegree
  fn:∀i,form g d (P i) (Q i)≠0
  sep:∀i j,i≠j→ P i*Q j-Q i*P j≠0
def places (V:Finset L):=insert none (V.image some)
end
section
omit [CharP L 2] in
private theorem flipSum {I:Type*} (s:Finset I) (W:ℕ) (f:I→ L[X]):
  reflect W (∑ i∈s,f i)=∑ i∈s,reflect W (f i):=by
 induction s using Finset.induction_on with
 | empty=> simp only[Finset.sum_empty,reflect_zero]
 | @insert a s h ih=>
  rw[Finset.sum_insert h,reflect_add,ih,Finset.sum_insert h]
omit [CharP L 2] in
private theorem flipPow (p:L[X]) (w n:ℕ) (hp:p.natDegree≤ w):
  reflect (n*w) (p^n)=(reflect w p)^n:=by
 induction n with
 | zero=> simp[reflect_C]
 | succ n ih=>
  rw[Nat.succ_mul,pow_succ,reflect_mul _ _ (natDegree_pow_le_of_le _ hp) hp,ih,pow_succ]
variable {w G d:ℕ} {g:L[X][X]} {p q:L[X]}
omit [CharP L 2] in
theorem form_deg (cap:WeightedCap w G g) (pd:p.natDegree≤ w+q.natDegree):
  (form g d p q).natDegree≤ G+d*q.natDegree:=by
  unfold form
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have le:i≤ d:=Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  by_cases e:g.coeff i=0
  ·simp[e]
  have b:=cap i e
  have u:=natDegree_mul_le (p:=g.coeff i) (q:=p^i)
  have v:=natDegree_mul_le (p:=g.coeff i*p^i) (q:=q^(d-i))
  rw[natDegree_pow] at u v
  rw[Nat.sub_mul] at v
  have c:=Nat.mul_le_mul_right q.natDegree le
  have a:=Nat.mul_le_mul_left i pd
  rw[mul_add] at a
  omega
omit [CharP L 2] in
theorem form_inf (d:ℕ) (cap:WeightedCap w G g) (pd:p.natDegree≤ w+q.natDegree):
  form (infinityChart w G g) d (reflect (w+q.natDegree) p) (reflect q.natDegree q)=
    reflect (G+d*q.natDegree) (form g d p q):=by
  rw[form,form,flipSum]
  apply Finset.sum_congr rfl
  intro i hi
  rw[infinity_coeff]
  by_cases e:g.coeff i=0
  ·simp[e,reflect_zero]
  have b:=cap i e
  have le:i≤ d:=Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have c:=Nat.mul_le_mul_right q.natDegree le
  have balance:G+d*q.natDegree=(G-i*w)+i*(w+q.natDegree)+(d-i)*q.natDegree:=by
   rw[mul_add,Nat.sub_mul]
   omega
  have a:(g.coeff i).natDegree≤ G-i*w:=by omega
  have z:=(natDegree_mul_le (p:=g.coeff i) (q:=p^i)).trans
    (Nat.add_le_add a (natDegree_pow_le_of_le i pd))
  rw[balance,reflect_mul _ _ z (natDegree_pow_le_of_le _ le_rfl),
    reflect_mul _ _ a (natDegree_pow_le_of_le _ pd),flipPow _ _ _ pd,flipPow _ _ _ le_rfl]
omit [CharP L 2] in
theorem form_place (d:ℕ) (cap:WeightedCap w G g) (pd:p.natDegree≤ w+q.natDegree) (x:Option L):
  form (chart w G g x) d (uni (w+q.natDegree) p x) (uni q.natDegree q x)=
    uni (G+d*q.natDegree) (form g d p q) x:=by
  cases x with
  | some x=>exact (form_map (shifted x) g d p q).symm
  | none=>exact form_inf d cap pd
end
section
omit [CharP L 2] in
theorem uni_ne {p:L[X]} (pn:p≠0) (t:ℕ) (x:Option L):uni t p x≠0:=by
  cases x
  ·exact mt reflect_eq_zero_iff.mp pn
  ·exact mt (taylor_eq_zero _ _).mp pn
theorem orderSome {p:L[X]} (pn:p≠0) (t:ℕ) (x:L):
  rootMultiplicity 0 (uni t p (some x))=rootMultiplicity x p:=by
  have e (m:ℕ):m≤ rootMultiplicity 0 (uni t p (some x))↔m≤ rootMultiplicity x p:=by
   rw[le_rootMultiplicity_iff (uni_ne pn _ _),le_rootMultiplicity_iff pn,C_0,sub_zero]
   exact taylor_power_dvd _ _ _
  exact le_antisymm ((e _).mp le_rfl) ((e _).mpr le_rfl)
omit [CharP L 2] in
theorem splitPlaces (V:Finset L) (f:Option L→ℕ):
  (∑x∈places V,f x)=f none+∑x∈V,f (some x):=by
  rw[places,Finset.sum_insert (by simp),Finset.sum_image
   (show Function.Injective (some:L→ Option L) from fun _ _ h=>Option.some.inj h).injOn]
omit [CharP L 2] in
theorem sumRoot [IsAlgClosed L] (V:Finset L) (p:L[X]) (inc:p.roots.toFinset⊆V):
  (∑x∈V,rootMultiplicity x p)=p.natDegree:=by
  simp_rw[←count_roots]
  rw[←Finset.sum_subset inc]
  ·rw[Multiset.toFinset_sum_count_eq,(IsAlgClosed.splits p).natDegree_eq_card_roots]
  ·intro x _ hx
   exact Multiset.count_eq_zero.mpr (fun hm=>hx (Multiset.mem_toFinset.mpr hm))
theorem sumUni [IsAlgClosed L] (V:Finset L) {p:L[X]} {t:ℕ} (pn:p≠0)
  (pd:p.natDegree≤ t) (inc:p.roots.toFinset⊆V):
  (∑x∈places V,rootMultiplicity 0 (uni t p x))=t:=by
  rw[splitPlaces,uni,reflection_order _ _ pn pd]
  simp_rw[orderSome pn]
  rw[sumRoot V p inc,Nat.sub_add_cancel pd]
theorem boundUni [IsAlgClosed L] (V:Finset L) {p:L[X]} {t:ℕ} (pn:p≠0)
  (pd:p.natDegree≤ t):(∑x∈places V,rootMultiplicity 0 (uni t p x))≤ t:=by
  apply le_trans _ (sumUni (V∪p.roots.toFinset) pn pd Finset.subset_union_right).le
  apply Finset.sum_le_sum_of_subset
  exact Finset.insert_subset_insert _ (Finset.image_mono _ Finset.subset_union_left)
end
section
omit [CharP L 2] in
theorem coeChart (g:L[X][X]) (w G:ℕ) (x:Option L) (i:ℕ):
  (chart w G g x).coeff i=uni (G-i*w) (g.coeff i) x:=by
  cases x
  ·exact infinity_coeff _ _ _ _
  ·rw[chart,coeff_map];rfl
omit [CharP L 2] in
theorem chart_ne {g:L[X][X]} (gn:g≠0) (w G:ℕ) (x:Option L):
  chart w G g x≠0∧(chart w G g x).natDegree=g.natDegree:=by
  have e:(chart w G g x).coeff g.natDegree≠0:=by
   rw[coeChart];exact uni_ne (leadingCoeff_ne_zero.mpr gn) _ _
  refine ⟨fun h=>e (by rw[h,coeff_zero]),le_antisymm ?_ (le_natDegree_of_ne_zero e)⟩
  cases x
  ·exact infinity_ordinate _ _ _
  ·exact natDegree_map_le
omit [CharP L 2] in
theorem reflectedUnit {p:L[X]} (pn:p≠0):(reflect p.natDegree p).eval 0≠0:=by
  rw[←coeff_zero_eq_eval_zero,coeff_reflect,revAt_le (Nat.zero_le _),Nat.sub_zero,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr pn
namespace Sheet
variable {w G J d e:ℕ} {g B:L[X][X]} {P Q:I→ L[X]}
variable (h:Sheet w G J d e g B P Q)
include h
omit [CharP L 2] in
theorem local_prim (x:Option L):
  (chart w G g x).map (evalRingHom 0)≠0∨(chart w J B x).map (evalRingHom 0)≠0:=by
  cases x with
  | some x=>
   have t (g:L[X][X]) (G:ℕ):
     (chart w G g (some x)).map (evalRingHom 0)=g.map (evalRingHom x):=by
    apply Polynomial.ext
    intro j
    rw[coeff_map,coeff_map,coeChart,uni,coe_evalRingHom,coe_evalRingHom,taylor_eval,zero_add]
   rw[t,t]
   exact h.prim x
  | none=>
   have cap {p:L[X][X]} {t:ℕ} (a:∃j:ℕ,p.coeff j≠0∧(p.coeff j).natDegree+j*w=t):
     (chart w t p none).map (evalRingHom 0)≠0:=by
    obtain ⟨j,n,e⟩:=a
    intro z
    have a:=congrArg (·.coeff j) z
    rw[coeff_map,coeChart,uni,coe_evalRingHom,coeff_zero,show t-j*w=(p.coeff j).natDegree by omega] at a
    exact reflectedUnit n a
   exact h.reach.imp cap cap
omit [CharP L 2] in
theorem local_pair (x:Option L) (i:I):
  (up w P Q x i).eval 0≠0∨(dn Q x i).eval 0≠0:=by
  cases x with
  | none=>exact Or.inr (reflectedUnit (h.qn i))
  | some x=>
   rw[up,dn,uni,uni,taylor_eval,taylor_eval,zero_add]
   exact h.pq i x
end Sheet
end
section
variable {p q r s:L[X]} {w:ℕ}
omit [CharP L 2] in
theorem cross_deg (pd:p.natDegree≤ w+q.natDegree) (rd:r.natDegree≤ w+s.natDegree):
  (p*s-q*r).natDegree≤ w+q.natDegree+s.natDegree:=by
  have a:=natDegree_mul_le (p:=p) (q:=s)
  have b:=natDegree_mul_le (p:=q) (q:=r)
  exact (natDegree_sub_le _ _).trans (max_le (by omega) (by omega))
omit [CharP L 2] in
theorem cross_place (pd:p.natDegree≤ w+q.natDegree) (rd:r.natDegree≤ w+s.natDegree) (x:Option L):
  uni (w+q.natDegree) p x*uni s.natDegree s x-uni q.natDegree q x*uni (w+s.natDegree) r x=
    uni (w+q.natDegree+s.natDegree) (p*s-q*r) x:=by
  cases x with
  | some x=>simp only[uni,map_sub,taylor_mul]
  | none=>
   rw[uni,uni,uni,uni,uni,reflect_sub,reflect_mul _ _ pd le_rfl]
   rw[show w+q.natDegree+s.natDegree=q.natDegree+(w+s.natDegree) by omega,
     reflect_mul _ _ le_rfl rd]
namespace Sheet
variable {w G J d e:ℕ} {g B:L[X][X]} {P Q:I→ L[X]}
variable (h:Sheet w G J d e g B P Q)
open B6401KerD2
omit [CharP L 2] in
theorem cap_w {p:L[X][X]} (a:WeightedCap w G p):wdegBi w p≤ G:=by
  unfold wdegBi
  exact Finset.sup_le fun i hi=>a i (mem_support_iff.mp hi)
include h
omit [CharP L 2] in
theorem lower:d*e*w≤e*G+d*J:=by
  rcases h.lead with l|l
  ·have u:=Nat.mul_le_mul_right e l
   rw[show d*w*e=d*e*w by ring,mul_comm G e] at u
   omega
  have u:=Nat.mul_le_mul_left d l
  rw[←mul_assoc] at u
  omega
omit [CharP L 2] in
theorem balance:G*e+J*d=(e*G+d*J-d*e*w)+w*(d*e):=by
  rw[show w*(d*e)=d*e*w by ring,Nat.sub_add_cancel h.lower]
  ring
omit [CharP L 2] in
theorem res_deg:(resultant g B d e).natDegree≤ e*G+d*J-d*e*w:=
  natDegree_resultant_le_wdegBi _ _ _ _ _ g B (cap_w h.gc) (cap_w h.bc) h.gd h.bd
omit [CharP L 2] in
theorem res_place (x:Option L):resultant (chart w G g x) (chart w J B x) d e=
   uni (e*G+d*J-d*e*w) (resultant g B d e) x:=by
  cases x with
  | some x=>rw[chart,chart,resultant_map_map];rfl
  | none=>exact infinity_resultant _ _ _ _ _ _ _ _ h.gc h.bc h.res_deg h.balance
end Sheet
end
namespace Sheet
variable {w G J d e:ℕ} {g B:L[X][X]} {P Q:I→ L[X]}
variable (h:Sheet w G J d e g B P Q)
variable [IsAlgClosed L]
include h
theorem sum_resultant (V:Finset L):
  (∑x∈places V,(resultant (chart w G g x) (chart w J B x) d e).rootMultiplicity 0)
   ≤ e*G+d*J-d*e*w:=by
  simp_rw[h.res_place]
  exact boundUni V h.rn h.res_deg
theorem sum_value (V:Finset L) (i:I)
  (inc:(form g d (P i) (Q i)).roots.toFinset⊆V):
  (∑x∈places V,valueG w G d g P Q x i)=G+d*(Q i).natDegree:=by
  simp_rw[valueG,up,dn,form_place d h.gc (h.pd i)]
  exact sumUni V (h.fn i) (form_deg h.gc (h.pd i)) inc
theorem sum_pair (V:Finset L) {i j:I} (n:i≠j):
  (∑x∈places V,(up w P Q x i*dn Q x j-dn Q x i*up w P Q x j).rootMultiplicity 0)
   ≤ w+(Q i).natDegree+(Q j).natDegree:=by
  simp_rw[up,dn,cross_place (h.pd i) (h.pd j)]
  exact boundUni V (h.sep i j n) (cross_deg (h.pd i) (h.pd j))
omit [CharP L 2] [IsAlgClosed L] in
theorem pair_ne (x:Option L) {i j:I} (n:i≠j):
  up w P Q x i*dn Q x j-dn Q x i*up w P Q x j≠0:=by
  rw[up,dn,dn,up,cross_place (h.pd i) (h.pd j)]
  exact uni_ne (h.sep i j n) _ _
end Sheet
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
variable {I:Type}
def Corrections (g B:L[X][X]) (d e:ℕ) (P Q:I→ L[X]) (a k:I→ℕ):Prop:=
 ∀i:I,∃ B':L[X][X],B'.natDegree≤ e∧g∣B'-B∧(g.natDegree< d→B'.coeff e=B.coeff e) ∧
  ∀j:I,(P i*Q j-Q i*P j).eval 0=0 →
   X^(2*a j+k j)∣form B' e (P j) (Q j)
def kernel (P Q:I→ L[X]) (M:I→ℕ) (i j:I):ℝ:=
 if P i*Q j-Q i*P j=0 then (min (M i) (M j):ℕ)
 else (min (min (M i) (M j)) ((P i*Q j-Q i*P j).rootMultiplicity 0):ℕ)
structure Inputs (g B:L[X][X]) (d e:ℕ) (P Q:I→ L[X]) (a k M:I→ℕ):Prop where
 gd:g.natDegree≤ d
 gn:g≠0
 bd:B.natDegree≤ e
 rn:resultant g B d e≠0
 prim:g.map (evalRingHom 0)≠0∨B.map (evalRingHom 0)≠0
 qn: ∀i,Q i≠0
 pq: ∀i,(P i).eval 0≠0∨(Q i).eval 0≠0
 fn: ∀i,form g d (P i) (Q i)≠0
 eq: ∀i,a i=(form g d (P i) (Q i)).rootMultiplicity 0
 cap: ∀i,2*a i+k i≤M i
 charge:Corrections g B d e P Q a k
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
def capM (w G d:ℕ) (g:L[X][X]) (P Q:I→ L[X]) (k:Option L→ I→ℕ) (x:Option L) (i:I):=
  2*valueG w G d g P Q x i+k x i
def depth (w G d:ℕ) (g:L[X][X]) (P Q:I→ L[X]) (k:Option L→ I→ℕ) (x:Option L):=
  kernel (up w P Q x) (dn Q x) (capM w G d g P Q k x)
def covers (w G d:ℕ) (g:L[X][X]) (P Q:I→ L[X]) [Fintype I]
  (k:Option L→ I→ℕ) (x:Option L) (b:ℝ):Prop:=
  Cover (depth w G d g P Q k x) (fun i=>(k x i:ℝ)) b
def fixes (w G J d e:ℕ) (g B:L[X][X]) (P Q:I→ L[X])
  (k:Option L→ I→ℕ) (x:Option L):Prop:=
  Corrections (chart w G g x) (chart w J B x) d e (up w P Q x) (dn Q x)
    (valueG w G d g P Q x) (k x)
namespace Sheet
variable {w G J d e:ℕ} {g B:L[X][X]} {P Q:I→ L[X]}
variable (h:Sheet w G J d e g B P Q)
variable {k:Option L→ I→ℕ}
include h in
omit [CharP L 2] in
theorem inputs (x:Option L) (c:fixes w G J d e g B P Q k x):
  Inputs (chart w G g x) (chart w J B x) d e (up w P Q x) (dn Q x)
   (valueG w G d g P Q x) (k x) (capM w G d g P Q k x):=by
  have n:=chart_ne h.gn w G x
  refine ⟨n.2.trans_le h.gd,n.1,?_,?_,h.local_prim x,fun i=>uni_ne (h.qn i) _ _,h.local_pair x,
   ?_,fun _=>rfl,fun _=>le_rfl,c⟩
  ·by_cases bn:B=0
   ·subst B
    cases x
    ·exact (infinity_ordinate _ _ _).trans h.bd
    ·exact natDegree_map_le.trans h.bd
   exact (chart_ne bn w J x).2.trans_le h.bd
  ·rw[h.res_place]
   exact uni_ne h.rn _ _
  intro i
  rw[up,dn,form_place d h.gc (h.pd i)]
  exact uni_ne (h.fn i) _ _
end Sheet
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
section
set_option maxHeartbeats 600000
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial
open B6401ContactKerD B6407Prefix FifthJet
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("p")" => eval₂RingHom φ p
def ratio2 (P Q:L[X]):=
 hasseDeriv 2 P*Q^2 -
 hasseDeriv 1 P*hasseDeriv 1 Q*Q +
 P*(hasseDeriv 1 Q)^2-P*hasseDeriv 2 Q*Q
variable {dL:Hasse (FractionRing L[X])}
theorem ratio2_eq (N:Native (F:=L) dL) (P Q:L[X]) (qn:Q≠0):
  φ (ratio2 P Q)=(φ Q)^3*dL.d2 (φ P/φ Q):=by
 let y:=φ P/φ Q
 have n:φ Q≠0:=IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
  (mem_nonZeroDivisors_of_ne_zero qn)
 have e:y*φ Q=φ P:=div_mul_cancel₀ _ n
 have a:=dL.m1 y (φ Q)
 have b:=dL.m2 y (φ Q)
 rw[e] at a b
 rw[ratio2,map_sub,map_add,map_sub]
 change _=_*dL.d2 y
 simp only[map_mul,map_pow,←N.map1,←N.map2,a,b]
 rw[←e]
 ring
theorem ratio2_bound (P Q:L[X]) (nz:ratio2 P Q≠0):
  (ratio2 P Q).natDegree+2≤ P.natDegree+2*Q.natDegree:=by
 let D:=P.natDegree+2*Q.natDegree
 have two:2≤ D:=by
  by_contra! h
  have q:Q.natDegree=0:=by unfold D at h;omega
  have p:P.natDegree<2:=by unfold D at h;omega
  apply nz
  simp only[ratio2,hasseDeriv_eq_zero_of_lt_natDegree P 2 p,
   hasseDeriv_eq_zero_of_lt_natDegree Q 1 (by omega),
   hasseDeriv_eq_zero_of_lt_natDegree Q 2 (by omega)]<;>simp
 have l (P Q R:L[X]) (a b c:ℕ)
   (de:P.natDegree+Q.natDegree+R.natDegree=D) (su:a+b+c=2):
   (hasseDeriv a P*hasseDeriv b Q*hasseDeriv c R).natDegree≤ D-2:=by
  by_cases h:P.natDegree< a
  ·simp[hasseDeriv_eq_zero_of_lt_natDegree P a h]
  by_cases k:Q.natDegree< b
  ·simp[hasseDeriv_eq_zero_of_lt_natDegree Q b k]
  by_cases j:R.natDegree< c
  ·simp[hasseDeriv_eq_zero_of_lt_natDegree R c j]
  apply natDegree_mul_le.trans
  apply (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add
   (natDegree_hasseDeriv_le P a) (natDegree_hasseDeriv_le Q b))) (natDegree_hasseDeriv_le R c)).trans
  omega
 have e:P.natDegree+Q.natDegree+Q.natDegree=D:=by unfold D;omega
 have p:=l P Q Q 2 0 0 e rfl
 have q:=l P Q Q 1 1 0 e rfl
 have r:=l P Q Q 0 1 1 e rfl
 have s:=l P Q Q 0 2 0 e rfl
 simp only[hasseDeriv_zero'] at p q r s
 have h:(ratio2 P Q).natDegree≤D-2:=by
  unfold ratio2
  rw[sq,sq,←mul_assoc (hasseDeriv 2 P),←mul_assoc P (hasseDeriv 1 Q)]
  exact (natDegree_sub_le _ _).trans (max_le
   ((natDegree_add_le _ _).trans (max_le
    ((natDegree_sub_le _ _).trans (max_le p q)) r)) s)
 unfold D at *
 omega
theorem formFrac (f:L[X][X]) (p q:L[X]) {n:ℕ} (qn:q≠0) (fd:f.natDegree≤ n):
  φ (form f n p q)=(φ q)^n*V(φ p/φ q) f:=by
 have n0:φ q≠0:=IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
  (mem_nonZeroDivisors_of_ne_zero qn)
 rw[form_map,form_eval _ _ _ _ n0 (natDegree_map_le.trans fd),eval_map]
 rfl
namespace Sheet
variable {w G J d e H:ℕ} {g B h:L[X][X]} {P Q:I→ L[X]}
  (v:Sheet w G J d e g B P Q) (N:Native (F:=L) dL)
  (hd:h.natDegree≤4)
  (eq:∀i,let y:=(algebraMap L[X] (FractionRing L[X])) (P i)/(algebraMap L[X] (FractionRing L[X])) (Q i);
      eval₂RingHom (algebraMap L[X] (FractionRing L[X])) y B=(eval₂RingHom (algebraMap L[X] (FractionRing L[X])) y g)^2*(eval₂RingHom (algebraMap L[X] (FractionRing L[X])) y h)^3*dL.d2 y)
include v N hd eq in
theorem cleared (i:I):
  form B e (P i) (Q i)*Q i^(2*d+15)=
  (form g d (P i) (Q i))^2*(form h 4 (P i) (Q i))^3*ratio2 (P i) (Q i)*Q i^e:=by
 apply IsFractionRing.injective L[X] E
 simp only[map_mul,map_pow,formFrac _ _ _ (v.qn i) v.gd,formFrac _ _ _ (v.qn i) v.bd,
  formFrac _ _ _ (v.qn i) hd,ratio2_eq N _ _ (v.qn i),eq i]
 ring
end Sheet
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
end
end UnitBlockDarbouxPushInf51

section UnitBlockDarbouxPushVal51
section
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
namespace Sheet
variable {w G J e H:ℕ} {g B h:L[X][X]} {P Q:I→ L[X]}
  (v:Sheet w G J 0 e g B P Q) (N:Native (F:=L) dL)
  (hd:h.natDegree≤4)
  (eq:∀i,let y:=(algebraMap L[X] (FractionRing L[X])) (P i)/(algebraMap L[X] (FractionRing L[X])) (Q i);
      eval₂RingHom (algebraMap L[X] (FractionRing L[X])) y B=(eval₂RingHom (algebraMap L[X] (FractionRing L[X])) y g)^2*(eval₂RingHom (algebraMap L[X] (FractionRing L[X])) y h)^3*dL.d2 y)
include v N hd eq in
theorem skyBound (i:I) (hc:WeightedCap w H h)
  (bj:2*G+3*H+w≤ J+2)
  (bn:form B e (P i) (Q i)≠0):
  (form B e (P i) (Q i)).natDegree+2*G+3*(H+4*(Q i).natDegree) ≤
   J+e*(Q i).natDegree+2*(form g 0 (P i) (Q i)).natDegree+3*(form h 4 (P i) (Q i)).natDegree:=by
 have r:=v.cleared N hd eq i
 have nz:=mul_ne_zero bn (pow_ne_zero (2*0+15) (v.qn i))
 rw[r] at nz
 have nz':=left_ne_zero_of_mul nz
 have nz'':=left_ne_zero_of_mul nz'
 have d0:=congrArg natDegree r
 rw[natDegree_mul bn (pow_ne_zero _ (v.qn i)),
  natDegree_mul nz' (pow_ne_zero _ (v.qn i)),
  natDegree_mul nz'' (right_ne_zero_of_mul nz'),
  natDegree_mul (left_ne_zero_of_mul nz'') (right_ne_zero_of_mul nz''),
  natDegree_pow,natDegree_pow,natDegree_pow,natDegree_pow,
  Nat.add_mul,Nat.mul_assoc] at d0
 have f:=form_deg (d:=4) hc (v.pd i)
 have f2:=ratio2_bound _ _ (right_ne_zero_of_mul nz')
 have f3:=v.pd i
 omega
include v N hd eq in
theorem skyRaw (i:I) (hc:WeightedCap w H h)
  (bj:2*G+3*H+w≤ J+2) (hn:form h 4 (P i) (Q i)≠0):
  X^(3*valueG w H 4 h P Q none i+2*valueG w G 0 g P Q none i)∣
  form (chart w J B none) e (up w P Q none i) (dn Q none i):=by
 rw[valueG,valueG,up,dn,form_place e v.bc (v.pd i),
  form_place 0 v.gc (v.pd i),form_place 4 hc (v.pd i)]
 simp only[uni]
 by_cases bn:form B e (P i) (Q i)=0
 ·simp[bn,reflect_eq_zero_iff.mpr (rfl:(0:L[X])=0)]
 have n:=uni_ne bn (J+e*(Q i).natDegree) none
 rw[uni] at n
 rw[←sub_zero (X:L[X]),←C_0 (R:=L)]
 apply (le_rootMultiplicity_iff (a:=0) n).mp
 have a:=form_deg (d:=0) v.gc (v.pd i)
 have b:=form_deg (d:=4) hc (v.pd i)
 rw[reflection_order _ _ (v.fn i) a,reflection_order _ _ hn b,
  reflection_order _ _ bn (form_deg v.bc (v.pd i))]
 have de:=v.skyBound N hd eq i hc bj bn
 rw[zero_mul,add_zero] at a
 omega
end Sheet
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
section
open B6401KerD2
variable {w t:ℕ} {g B:L[X][X]}
structure Tier (w t:ℕ) (g B:L[X][X]) where
  G:ℕ
  J:ℕ
  d:ℕ
  e:ℕ
  gd:g.natDegree≤ d
  bd:B.natDegree≤ e
  top:g.natDegree=d∨B.natDegree=e∧B≠0
  low:2*d+14≤ e
  high:e≤2*d+15
  dm:d≤8
  /-- When the top coefficient is present, retain the exact weight inequality. -/
  bg:(e=2*d+15→ 2*(d*w)+2*w≤2*G+3*t)
  ge:2*G+3*(4*w+t)+w≤ J+2
  le:J+1≤2*G+3*(4*w+t)+w
  lead:d*w≤ G+18000 ∧ (d*w≤G ∨ 2*(d*w)+w≤2*G+3*t)
  gc:WeightedCap w G g
  bc:WeightedCap w J B
  reach:(∃j:ℕ,g.coeff j≠0∧(g.coeff j).natDegree+j*w=G)∨(∃j:ℕ,B.coeff j≠0∧(B.coeff j).natDegree+j*w=J)
omit [CharP L 2] in
theorem reach_top (g:L[X][X]) (gn:g≠0) (w:ℕ):
  ∃j:ℕ,g.coeff j≠0∧(g.coeff j).natDegree+j*w=wdegBi w g:=by
  obtain ⟨j,hj,s⟩:=g.support.exists_mem_eq_sup (support_nonempty.mpr gn)
    (fun j=>(g.coeff j).natDegree+j*w)
  exact ⟨j,mem_support_iff.mp hj,s.symm⟩
omit [CharP L 2] in
theorem full_cap (g:L[X][X]) (w:ℕ):WeightedCap w (wdegBi w g) g:=by
  intro i hi
  exact Finset.le_sup (f:=fun i=>(g.coeff i).natDegree+i*w) (mem_support_iff.mpr hi)
omit [CharP L 2] in
theorem weight_min (g:L[X][X]) (w:ℕ):g.natDegree*w≤ wdegBi w g:=by
  by_cases n:g=0
  ·rw[n,natDegree_zero,zero_mul];omega
  exact (Nat.le_add_left _ _).trans (full_cap g w g.natDegree (leadingCoeff_ne_zero.mpr n))
omit [CharP L 2] in
theorem tier_of (gn:g≠0) (gd:g.natDegree≤8) (bd:B.natDegree≤31)
  (wl:1048575≤ w) (tu:t≤361402):Nonempty (Tier w t g B):=by
  let d:=max g.natDegree ((B.natDegree-14)/2)
  let e:=max B.natDegree (2*d+14)
  let z:=3*(4*w+t)+w
  let G:=max (wdegBi w g) ((wdegBi w B+2-z)/2)
  let J:=max (wdegBi w B) (2*G+z-2)
  have gd':g.natDegree≤ d:=le_max_left _ _
  have bd':B.natDegree≤ e:=le_max_left _ _
  have lo:2*d+14≤ e:=le_max_right _ _
  have dg:wdegBi w g≤ G:=le_max_left _ _
  have db:wdegBi w B≤ J:=le_max_left _ _
  have le:J+1≤2*G+3*(4*w+t)+w:=by unfold J G z;omega
  have ge:2*G+3*(4*w+t)+w≤ J+2:=by unfold J z;omega
  have top:g.natDegree=d∨B.natDegree=e∧B≠0:=by
   by_cases n:B=0
   ·left;unfold d;rw[n,natDegree_zero];omega
   by_cases r:g.natDegree=d
   ·exact Or.inl r
   right;refine ⟨?_,n⟩
   unfold e d;unfold d at r
   omega
  have bg (ep:B.natDegree=e) (k:ℕ) (kb:2*d+14+k≤ e):
    (2*d+14+k)*w≤ J:=(Nat.mul_le_mul_right w (kb.trans_eq ep.symm)).trans ((weight_min B w).trans db)
  refine ⟨⟨G,J,d,e,gd',bd',top,lo,by unfold e d;omega,by unfold d;omega,?_,ge,le,?_,
    fun j n=>(full_cap g w j n).trans dg,fun j n=>(full_cap B w j n).trans db,?_⟩⟩
  ·intro eq
   have ep:B.natDegree=e:=by unfold e at *;omega
   have h:=bg ep 1 (by omega)
   rw[show (2*d+14+1)*w=2*(d*w)+15*w by ring] at h
   omega
  ·rcases top with a|⟨ep,_⟩
   ·rw[←a];have topg:=(weight_min g w).trans dg;omega
   have h:=bg ep 0 (by omega)
   rw[show (2*d+14+0)*w=2*(d*w)+14*w by ring] at h
   omega
  by_cases n:G=wdegBi w g
  ·left;rw[n];exact reach_top g gn w
  right
  have je:J=wdegBi w B:=by unfold J G;unfold G at n;omega
  have bn:B≠0:=by
   intro z'
   rw[z'] at je
   simp[wdegBi] at je
   omega
  rw[je]
  exact reach_top B bn w
end
section
local notation "F" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] F
local notation "V("y")" => eval₂RingHom ψ y
variable {p q r s:L[X]} {A:L[X][X]} {d:ℕ}
omit [CharP L 2] in
theorem form_nz (qd:q≠0) (ad:A.natDegree≤ d)
  (an:V(ψ p/ψ q) A≠0):form A d p q≠0:=by
  have n:ψ q≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective L[X] F)).mpr qd
  intro z
  apply mul_ne_zero (pow_ne_zero d n) an
  have a:=congrArg ψ z
  rw[form_map,form_eval _ _ _ _ n (natDegree_map_le.trans ad),eval_map,_root_.map_zero] at a
  exact a
omit [CharP L 2] in
theorem pair_nz (qn:q≠0) (sn:s≠0) (ne:ψ p/ψ q≠ψ r/ψ s):p*s-q*r≠0:=by
  have n (q:L[X]) (qn:q≠0):ψ q≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective L[X] F)).mpr qn
  intro z
  apply ne
  apply (div_eq_div_iff (n q qn) (n s sn)).mpr
  rw[←map_mul,←map_mul,sub_eq_zero.mp z,mul_comm q]
omit [CharP L 2] in
theorem pair_good (cp:IsCoprime p q) (x:L):p.eval x≠0∨q.eval x≠0:=by
  by_contra! h
  obtain ⟨a,b,e⟩:=cp
  have eq:=congrArg (eval x) e
  simp only[eval_add,eval_mul,h.1,h.2,mul_zero,zero_add,eval_one] at eq
  exact zero_ne_one eq
end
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
section
def tord (T:L[X]) (x:Option L):ℕ:=Option.elim x 0 (fun x=>rootMultiplicity x T)
def SplitT (h g:L[X][X]) (T Q:L[X]):Prop:=
  ∃R:L[X],Q∣R*T∧R≠0∧IsCoprime R T∧IsCoprime R (h.coeff 4*g.coeff 0)
omit [CharP L 2] in
theorem at_pole (p:L[X][X]) (d:ℕ) (u v:L[X]) (x:L) (e:v.eval x=0):
  (form p d u v).eval x=(p.coeff d).eval x*(u.eval x)^d:=by
  rw[←coe_evalRingHom,form_map,form]
  rw[Finset.sum_eq_single d]
  ·rw[coeff_map,Nat.sub_self,pow_zero,mul_one]
  ·intro i hi ne
   have a:(d-i)≠0:=by have:=Finset.mem_range.mp hi;omega
   rw[coe_evalRingHom,e,zero_pow a,mul_zero]
  ·intro no
   exact (no (Finset.mem_range.mpr (by omega))).elim
omit [CharP L 2] in
theorem split_ord {h g:L[X][X]} {T P Q:L[X]} (x:L) (sp:SplitT h g T Q)
  (pq:P.eval x≠0∨Q.eval x≠0) (tn:T≠0):
  rootMultiplicity x Q≤ rootMultiplicity x T ∨
    rootMultiplicity x (form h 4 P Q)=0∧rootMultiplicity x (form g 0 P Q)=0:=by
  obtain ⟨R,d,rn,rt,cp⟩:=sp
  by_cases r:R.eval x=0
  ·by_cases q:Q.eval x=0
   ·right
    have b:=(pair_good cp x).resolve_left (not_not.mpr r)
    rw[eval_mul] at b
    have p:=pq.resolve_right (not_not.mpr q)
    refine ⟨rootMultiplicity_eq_zero ?_,rootMultiplicity_eq_zero ?_⟩
    ·change (form h 4 P Q).eval x≠0
     rw[at_pole _ _ _ _ _ q]
     exact mul_ne_zero (left_ne_zero_of_mul b) (pow_ne_zero _ p)
    ·change (form g 0 P Q).eval x≠0
     rw[at_pole _ _ _ _ _ q]
     exact mul_ne_zero (right_ne_zero_of_mul b) (pow_ne_zero _ p)
   left;rw[rootMultiplicity_eq_zero q];exact Nat.zero_le _
  left
  have n:=mul_ne_zero rn tn
  have l:rootMultiplicity x Q≤ rootMultiplicity x (R*T):=
   (le_rootMultiplicity_iff n).mpr ((pow_rootMultiplicity_dvd Q x).trans d)
  rwa [rootMultiplicity_mul n,rootMultiplicity_eq_zero r,zero_add] at l
end
namespace Sheet
variable {w G J e H:ℕ} {g B h:L[X][X]} {P Q:I→ L[X]}
section
variable (v:Sheet w G J 0 e g B P Q) (N:Native (F:=L) dL)
  (hd:h.natDegree≤4)
  (eq:∀i,let y:=(algebraMap L[X] (FractionRing L[X])) (P i)/(algebraMap L[X] (FractionRing L[X])) (Q i);
      eval₂RingHom (algebraMap L[X] (FractionRing L[X])) y B=(eval₂RingHom (algebraMap L[X] (FractionRing L[X])) y g)^2*(eval₂RingHom (algebraMap L[X] (FractionRing L[X])) y h)^3*dL.d2 y)
omit [CharP L 2] in
theorem multiplicity_pow (x:L) {p:L[X]} (pn:p≠0) (m:ℕ):
  rootMultiplicity x (p^m)=m*rootMultiplicity x p:=by
  induction m with
  | zero=>simp
  | succ m ih=>
   rw[pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ pn) pn),ih,Nat.succ_mul]
include v N hd eq in
theorem ground_bound (i:I) (x:L) (T:L[X]) (tn:T≠0) (sp:SplitT h g T (Q i))
  (top:13≤ e)
  (bn:form B e (P i) (Q i)≠0):
  3*rootMultiplicity x (form h 4 (P i) (Q i))+2*rootMultiplicity x (form g 0 (P i) (Q i))≤
   rootMultiplicity x (form B e (P i) (Q i))+2*rootMultiplicity x T:=by
  rcases split_ord x sp (v.pq i x) tn with m|⟨a,b⟩
  case inr=>rw[a,b];omega
  have r:=v.cleared N hd eq i
  have nz:=mul_ne_zero bn (pow_ne_zero (2*0+15) (v.qn i))
  rw[r] at nz
  have nz':=left_ne_zero_of_mul nz
  have nz'':=left_ne_zero_of_mul nz'
  have d0:=congrArg (rootMultiplicity x) r
  have hn:=fun a:L[X]=>show a^3≠0→ a≠0 from fun e z=>e (by rw[z];simp)
  rw[rootMultiplicity_mul (mul_ne_zero bn (pow_ne_zero _ (v.qn i))),
   rootMultiplicity_mul nz,rootMultiplicity_mul nz',rootMultiplicity_mul nz'',
   multiplicity_pow x (v.qn i),multiplicity_pow x (v.qn i),multiplicity_pow x (v.fn i),
   multiplicity_pow x (hn _ (right_ne_zero_of_mul nz''))] at d0
  have b:=Nat.mul_le_mul_right (rootMultiplicity x (Q i)) top
  omega
end
section
variable (v:Sheet w G J 0 e g B P Q) (N:Native (F:=L) dL)
  (hd:h.natDegree≤4)
  (eq:∀i,let y:=(algebraMap L[X] (FractionRing L[X])) (P i)/(algebraMap L[X] (FractionRing L[X])) (Q i);
      eval₂RingHom (algebraMap L[X] (FractionRing L[X])) y B=(eval₂RingHom (algebraMap L[X] (FractionRing L[X])) y g)^2*(eval₂RingHom (algebraMap L[X] (FractionRing L[X])) y h)^3*dL.d2 y)
include v N hd eq in
theorem rawVertical (T:L[X]) (tn:T≠0) (sp:∀i,SplitT h g T (Q i))
  (top:13≤ e) (hc:WeightedCap w H h)
  (bj:2*G+3*H+w≤ J+2) (hn:∀i,form h 4 (P i) (Q i)≠0) (x:Option L) (i:I):
  X^(3*valueG w H 4 h P Q x i+2*valueG w G 0 g P Q x i) ∣
  X^(2*tord T x)*form (chart w J B x) e (up w P Q x i) (dn Q x i):=by
  cases x with
  | none=>
   change _∣X^(2*0)*_
   rw[mul_zero,pow_zero,one_mul]
   exact v.skyRaw N hd eq i hc bj (hn i)
  | some x=>
   rw[valueG,valueG,up,dn,form_place e v.bc (v.pd i),
    form_place 0 v.gc (v.pd i),form_place 4 hc (v.pd i),
    orderSome (hn i),orderSome (v.fn i)]
   by_cases bn:form B e (P i) (Q i)=0
   ·simp[uni,bn]
   have n:=uni_ne bn (J+e*(Q i).natDegree) (some x)
   rw[mul_comm (X^_),←sub_zero (X:L[X]),←C_0 (R:=L)]
   apply (le_rootMultiplicity_iff (a:=0) (mul_ne_zero n
     (pow_ne_zero _ (by simp:(X:L[X])-C 0≠0)))).mp
   rw[rootMultiplicity_mul_X_sub_C_pow n,orderSome bn]
   exact v.ground_bound N hd eq i x T tn (sp i) top bn
end
end Sheet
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
section
variable [Fintype I]
def massV (G d:ℕ) (Q:I→ L[X]):ℝ:=
  (Fintype.card I:ℝ)*G+d*(∑i,((Q i).natDegree:ℝ))
def massK (V:Finset L) (k:Option L→ I→ℕ):ℝ:= ∑x∈places V,∑i,(k x i:ℝ)
def areaD (w:ℕ) (Q:I→ L[X]):ℝ:=
  ((Fintype.card I:ℝ)-1)*((Fintype.card I:ℝ)*w+2*(∑i,((Q i).natDegree:ℝ)))
theorem diagSum (D:I→ I→ℝ) (M b:I→ℝ) (W:ℝ)
  (diag:∀i,D i i=M i) (cross:∀i j,i≠j→ D i j≤ W+b i+b j):
  ∑i,∑j,D i j≤(∑i,M i)+((Fintype.card I:ℝ)-1)*((Fintype.card I:ℝ)*W+2*∑i,b i):=by
  have e (i j:I):D i j≤ (W+b i+b j)+(if i=j then M i-W-b i-b i else 0):=by
   split
   ·next h=>subst j;rw[diag];linarith
   ·next n=>rw[add_zero];exact cross i j n
  apply le_trans (Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j _=>e i j)
  have inner (i:I):
   ∑j,((W+b i+b j)+(if i=j then M i-W-b i-b i else 0)) =
    (Fintype.card I:ℝ)*(W+b i)+(∑j,b j)+(M i-W-b i-b i):=by
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
     nsmul_eq_mul,Finset.sum_ite_eq,if_pos (Finset.mem_univ _)]
  simp_rw[inner]
  simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,
   Finset.card_univ,nsmul_eq_mul]
  exact le_of_eq (by ring)
namespace Sheet
variable {w G J d e:ℕ} {g B:L[X][X]} {P Q:I→ L[X]}
variable (h:Sheet w G J d e g B P Q)
variable [IsAlgClosed L]
include h
theorem totalV (V:Finset L) (inc:∀i,(form g d (P i) (Q i)).roots.toFinset⊆V):
  (∑x∈places V,∑i,(valueG w G d g P Q x i:ℝ))=massV G d Q:=by
  rw[Finset.sum_comm]
  have a (i:I):(∑x∈places V,(valueG w G d g P Q x i:ℝ))=(G:ℝ)+d*(Q i).natDegree:=by
   exact_mod_cast h.sum_value V i (inc i)
  simp_rw[a]
  rw[Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rfl
end Sheet
end
namespace Sheet
variable {w G J d e:ℕ} {g B:L[X][X]} {P Q:I→ L[X]}
variable (h:Sheet w G J d e g B P Q)
variable [Fintype I] [IsAlgClosed L]
variable (V:Finset L) (inc:∀i,(form g d (P i) (Q i)).roots.toFinset⊆V) (k:Option L→ I→ℕ)
section
include h inc
theorem diagPrice:
 (∑x∈places V,∑i,∑j,depth w G d g P Q k x i j)≤
  2*massV G d Q+massK V k+areaD w Q:=by
  let D (i j:I):= ∑x∈places V,depth w G d g P Q k x i j
  let M (i:I):= ∑x∈places V,(capM w G d g P Q k x i:ℝ)
  have diag (i:I):D i i=M i:=by
   apply Finset.sum_congr rfl
   intro x _
   unfold depth kernel
   rw[mul_comm (dn Q x i),sub_self,if_pos rfl,min_self]
  have off (i j:I) (n:i≠j):D i j≤(w:ℝ)+(Q i).natDegree+(Q j).natDegree:=by
   apply le_trans (b:=∑x∈places V,((up w P Q x i*dn Q x j-dn Q x i*up w P Q x j).rootMultiplicity 0:ℝ))
   ·apply Finset.sum_le_sum
    intro x _
    unfold depth kernel
    rw[if_neg (h.pair_ne x n)]
    exact_mod_cast min_le_right _ _
   exact_mod_cast h.sum_pair V n
  have m:(∑i,M i)=2*massV G d Q+massK V k:=by
   unfold M capM
   rw[Finset.sum_comm]
   simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Finset.sum_add_distrib,←Finset.mul_sum,
    h.totalV V inc,massK]
  have d:=diagSum D M (fun i=>(Q i).natDegree) (w:ℝ) diag off
  rw[m] at d
  apply le_trans _ d
  rw[Finset.sum_comm]
  exact le_of_eq (Finset.sum_congr rfl fun _ _=> Finset.sum_comm)
omit inc in
theorem resPrice:
  (∑x∈places V,((resultant (chart w G g x) (chart w J B x) d e).rootMultiplicity 0:ℝ))
   ≤ (e:ℝ)*G+d*J-d*e*w:=by
  have y:d*e*w≤ e*G+d*J:=h.lower
  have a:=Nat.cast_le (α:=ℝ) |>.mpr (h.sum_resultant V)
  rw[Nat.cast_sub y,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul] at a
  simpa only [Nat.cast_sum] using a
end
section
include h inc
theorem combine (b:Option L→ℝ) (s:ℝ)
  (point:∀x∈places V,
    2*s*(∑i,(4*(valueG w G d g P Q x i:ℝ)+k x i))≤
    8*((resultant (chart w G g x) (chart w J B x) d e).rootMultiplicity 0:ℝ)+b x+
     s^2*(∑i,∑j,depth w G d g P Q k x i j)):
  2*s*(4*massV G d Q+massK V k)≤
    8*((e:ℝ)*G+d*J-d*e*w)+(∑x∈places V,b x)+
     s^2*(2*massV G d Q+massK V k+areaD w Q):=by
  have p:=Finset.sum_le_sum point
  simp only[Finset.sum_add_distrib,←Finset.mul_sum] at p
  rw[h.totalV V inc] at p
  exact p.trans (add_le_add
   (add_le_add (mul_le_mul_of_nonneg_left (h.resPrice V) (by norm_num)) le_rfl)
   (mul_le_mul_of_nonneg_left (h.diagPrice V inc k) (sq_nonneg _)))
end
end Sheet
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
theorem inject:Function.Injective (emb L):=
 (algebraMap (FractionRing L[X]) E).injective.comp
  (IsFractionRing.injective L[X] (FractionRing L[X]))
theorem inj0 {p:L[X]} (pn:p≠0):ι p≠0:=by
 intro e;exact pn (inject (e.trans (map_zero _).symm))
variable (m:Measure L)
def richV (x:E) (t:ℝ):Prop:=x=0∨t≤ m.val x
namespace richV
variable {m} {x y:Ext L} {t u:ℝ}
theorem mono (h:richV m x t) (e:u≤ t):richV m x u:=
 Or.imp id (le_trans e) h
theorem val (h:richV m x t) (xn:x≠0):t≤ m.val x:=h.resolve_left xn
theorem mul (h:richV m x t) (k:richV m y u):richV m (x*y) (t+u):=by
 by_cases a:x=0
 ·exact Or.inl (by simp[a])
 by_cases b:y=0
 ·exact Or.inl (by simp[b])
 exact Or.inr (by rw[m.prod a b];exact add_le_add (h.val a) (k.val b))
theorem dot (h:richV m x 0) (k:richV m y u):richV m (x*y) u:=
 (h.mul k).mono (by linarith)
theorem add (h:richV m x t) (k:richV m y t):richV m (x+y) t:=m.add h k
theorem sub (h:richV m x t) (k:richV m y t):richV m (x-y) t:=by
 rw[sub_eq_add_neg,CharTwo.neg_eq];exact h.add k
theorem pol (m:Measure L) (p:L[X]):richV m (ι p) 0:=by
 by_cases a:p=0
 ·left;simp[a]
 right;rw[m.pol a];positivity
theorem one (m:Measure L):m.val 1=0:=by
 have h:=m.prod (u:=1) (v:=1) one_ne_zero one_ne_zero
 rw[mul_one] at h;linarith
theorem pow (h:richV m x t) (n:ℕ):richV m (x^n) (n*t):=by
 induction n with
 | zero=>right;simp[one m]
 | succ n ih=>
  rw[pow_succ]
  exact (ih.mul h).mono (by push_cast;linarith)
theorem sum {I:Type} {f:I→ E} (s:Finset I) (h:∀i∈s,richV m (f i) t):
  richV m (∑i∈s,f i) t:=by
 induction s using Finset.induction_on with
 | empty=>left;simp
 | @insert a s ha ih=>
  rw[Finset.sum_insert ha]
  exact (h a (by simp)).add (ih fun i hi=>h i (by simp[hi]))
theorem pow_val (m:Measure L) {x:E} (xn:x≠0) (n:ℕ):
  m.val (x^n)=n*m.val x:=by
 induction n with
 | zero=>simp[one m]
 | succ n ih=>
  rw[pow_succ,m.prod (pow_ne_zero _ xn) xn,ih]
  push_cast;ring
theorem prod_val {I:Type} (m:Measure L) {f:I→ E} (s:Finset I) (h:∀i∈s,f i≠0):
  m.val (∏i∈s,f i)=∑i∈s,m.val (f i):=by
 induction s using Finset.induction_on with
 | empty=>simp[one m]
 | @insert a s ha ih=>
  have h': ∀i∈s,f i≠0:=fun i hi=>h i (by simp[hi])
  rw[Finset.prod_insert ha,Finset.sum_insert ha,m.prod (h a (by simp))
   (Finset.prod_ne_zero_iff.mpr h'),ih h']
theorem strict (m:Measure L) {x y:E} (xn:x≠0) (h:richV m y t) (less:m.val x< t):
  x+y≠0∧m.val (x+y)=m.val x:=by
 have nz:x+y≠0:=by
  intro e
  have q:=add_eq_zero_iff_eq_neg.mp e
  rw[CharTwo.neg_eq] at q
  subst y;exact not_lt.mpr (h.resolve_left xn) less
 refine ⟨nz,le_antisymm ?_ (((show richV m x (m.val x) from Or.inr le_rfl).add
   (h.mono less.le)).val nz)⟩
 by_contra! h'
 have e:=richV.sub (show richV m (x+y) (min (m.val (x+y)) t) from Or.inr (min_le_left _ _))
   (h.mono (min_le_right _ _))
 rw[add_sub_cancel_right] at e
 exact not_lt.mpr (e.val xn) (lt_min h' less)
end richV
structure Pair (m:Measure L) where
 x:E
 y:E
 okx:richV m x 0
 oky:richV m y 0
 unit:(x≠0∧m.val x=0)∨(y≠0∧m.val y=0)
namespace Pair
variable {m}
def det (a b:Pair m):E:=a.x*b.y-a.y*b.x
theorem ok (a b:Pair m):richV m (a.det b) 0:=
 (a.okx.dot b.oky).sub (a.oky.dot b.okx)
theorem sym (a b:Pair m):a.det b=b.det a:=by
 simp only[det,sub_eq_add_neg,CharTwo.neg_eq];ring
theorem self (a:Pair m):a.det a=0:=by unfold det;ring
theorem cross (a b c:Pair m) {t:ℝ} (ab:richV m (a.det b) t)
  (bc:richV m (b.det c) t):richV m (a.det c) t:=by
 have aux {x:E} (xn:x≠0) (xe:m.val x=0) (h:richV m (x*a.det c) t):
   richV m (a.det c) t:=by
  rcases eq_or_ne (a.det c) 0 with q|q
  ·exact Or.inl q
  right
  simpa [m.prod xn q,xe] using h.resolve_left (mul_ne_zero xn q)
 rcases b.unit with ⟨xn,xe⟩|⟨yn,ye⟩
 ·apply aux xn xe
  rw[show b.x*a.det c=a.x*b.det c+c.x*a.det b by unfold det;ring]
  exact (a.okx.dot bc).add (c.okx.dot ab)
 ·apply aux yn ye
  rw[show b.y*a.det c=a.y*b.det c+c.y*a.det b by unfold det;ring]
  exact (a.oky.dot bc).add (c.oky.dot ab)
end Pair
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
end
end UnitBlockDarbouxPushVal51

section UnitBlockDarbouxPushBill51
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
section
structure Point (m:Measure L) where
 pt:Pair m
 cap:ℝ
 pos:0< cap
variable {m:Measure L}
namespace Point
def depth (a b:Point m):ℝ:=
 if a.pt.det b.pt=0 then min a.cap b.cap
  else min (min a.cap b.cap) (m.val (a.pt.det b.pt))
theorem spec (a b:Point m) (t:ℝ):t≤ a.depth b ↔
  t≤ a.cap∧t≤ b.cap∧richV m (a.pt.det b.pt) t:=by
 by_cases e:a.pt.det b.pt=0
 ·simp[depth,e,richV,le_min_iff]
 simp[depth,e,richV,le_min_iff,and_assoc]
theorem self (a:Point m):a.depth a=a.cap:=by simp[depth,a.pt.self]
theorem sym (a b:Point m):a.depth b=b.depth a:=by
 unfold depth
 rw[Pair.sym,min_comm a.cap]
theorem enough (a b:Point m):richV m (a.pt.det b.pt) (a.depth b):=
 ((a.spec b _).mp le_rfl).2.2
def paths (m:Measure L):Paths (Point m) where
 d:=depth
 self:=fun u=>by rw[u.self];exact u.pos
 nn:=fun a b=>(spec _ _ _).mpr ⟨a.pos.le,b.pos.le,a.pt.ok b.pt⟩
 sym:=sym
 tree:=by
  intro a b c
  have l:=(a.spec b _).mp le_rfl
  have r:=(b.spec c _).mp le_rfl
  apply (a.spec c _).mpr
  exact ⟨(min_le_left _ _).trans l.1,(min_le_right _ _).trans r.2.1,
   a.pt.cross b.pt c.pt (l.2.2.mono (min_le_left _ _)) (r.2.2.mono (min_le_right _ _))⟩
theorem near (a b:Point m):0< a.depth b ↔
  a.pt.det b.pt=0∨0< m.val (a.pt.det b.pt):=by
 by_cases e:a.pt.det b.pt=0
 ·simp[depth,e,a.pos,b.pos]
 simp[depth,e,a.pos,b.pos]
end Point
end
section
theorem indexed {F:Type} {n:ℕ} (s:Multiset F) (e:s.card=n):
  ∃r:Fin n→ F,s=↑(List.ofFn r):=by
 have eq:n=s.toList.length:=by rw[Multiset.length_toList,e]
 rw[eq]
 exact ⟨s.toList.get,by rw[List.ofFn_get,Multiset.coe_toList]⟩
theorem multiset_prod {F M:Type} [CommMonoid M] {n:ℕ} {s:Multiset F}
  {r:Fin n→ F} (eq:s=↑(List.ofFn r)) (f:F→ M):
  (s.map f).prod=∏i,f (r i):=by
 rw[eq,Multiset.map_coe,Multiset.prod_coe,List.map_ofFn,List.prod_ofFn]
 rfl
variable (m:Measure L)
theorem normal (x:E): ∃ r:Pair m,r.y≠0∧r.x=r.y*x:=by
 by_cases hx:richV m x 0
 ·exact ⟨⟨x,1,hx,Or.inr (richV.one m).ge,Or.inr ⟨one_ne_zero,richV.one m⟩⟩,
   one_ne_zero,(one_mul x).symm⟩
 have xn:x≠0:=fun e=>hx (Or.inl e)
 have vn:m.val x<0:=lt_of_not_ge (fun e=>hx (Or.inr e))
 have ip:0≤ m.val x⁻¹:=by
  have e:=m.prod (inv_ne_zero xn) xn
  rw[inv_mul_cancel₀ xn,richV.one] at e
  linarith
 exact ⟨⟨1,x⁻¹,Or.inr (richV.one m).ge,Or.inr ip,Or.inl ⟨one_ne_zero,richV.one m⟩⟩,
  inv_ne_zero xn,(inv_mul_cancel₀ xn).symm⟩
structure Fac (m:Measure L) (p:L[X][X]) (d:ℕ) where
 α:Fin d→ Pair m
 z:E
 nz:z≠0
 val: ∀u v:E,v≠0→form (p.map ι) d u v=z*∏i,(u*(α i).y-v*(α i).x)
variable {m} {p:L[X][X]} {d:ℕ}
structure Resolves (h:Fac m p d):Prop where
 fin: ∀i,(h.α i).y≠0
 zero: ∀i,(p.map ι).eval ((h.α i).x/(h.α i).y)=0
 res: ∀(q:L[X][X]) (e:ℕ),q.natDegree≤ e →
  ι (resultant p q d e)=h.z^e*∏i,form (q.map ι) e (h.α i).x (h.α i).y
theorem fac_exact (m:Measure L) (ne:p≠0) (pd:p.natDegree=d):
  ∃h:Fac m p d,Resolves h:=by
 let f:=p.map ι
 have fd:f.natDegree=d:=(natDegree_map_eq_of_injective inject _).trans pd
 have fn:f.leadingCoeff≠0:=by
  unfold f
  rw[leadingCoeff_map_of_injective inject]
  exact inj0 (leadingCoeff_ne_zero.mpr ne)
 have fs:=IsAlgClosed.splits f
 obtain ⟨r,re⟩:=indexed f.roots (fs.natDegree_eq_card_roots.symm.trans fd)
 have poly:f=C f.leadingCoeff * ∏i,(X-C (r i)):=
  fs.eq_prod_roots.trans (congrArg (C f.leadingCoeff * ·) (multiset_prod re _))
 choose a af ae using fun i=>normal m (r i)
 have ra (i):(a i).x/(a i).y=r i:=by
  rw[ae];field_simp[af]
 let D:=∏i,(a i).y
 have dn:D≠0:=Finset.prod_ne_zero_iff.mpr fun i _=>af i
 have val (u v:E) (vn:v≠0):
   form f d u v=f.leadingCoeff/D*∏i,(u*(a i).y-v*(a i).x):=by
  rw[form_eval f d u v vn fd.le]
  have ev:=congrArg (eval (u/v)) poly
  simp only[eval_mul,eval_C,eval_prod,eval_sub,eval_X] at ev
  rw[ev]
  have e (i):u*(a i).y-v*(a i).x=((u/v-r i)*v)*(a i).y:=by
   rw[ae];field_simp
  simp only[e,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  change _=_/D*(_*D)
  field_simp
 refine ⟨⟨a,_,div_ne_zero fn dn,val⟩,af, ?_, ?_⟩
 ·intro i
  change f.eval ((a i).x/(a i).y)=0
  rw[ra,poly,eval_mul,eval_prod]
  exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i)
   (by simp))
 ·intro q e qe
  change ι (resultant p q d e)=(f.leadingCoeff/D)^e*∏i,form (q.map ι) e (a i).x (a i).y
  have qd:(q.map ι).natDegree≤e:=natDegree_map_le.trans qe
  have r0:=resultant_eq_prod_eval f (q.map ι) e qd fs
  rw[fd,multiset_prod re] at r0
  rw[←resultant_map_map,r0]
  simp only[fun i=>form_eval (q.map ι) e (a i).x (a i).y (af i) qd,ra,
   Finset.prod_mul_distrib,Finset.prod_pow]
  change _=(_/D)^e*(D^e*_)
  rw[div_pow];field_simp
def far (m:Measure L):Pair m:=
 ⟨1,0,Or.inr (richV.one m).ge,Or.inl rfl,Or.inl ⟨one_ne_zero,richV.one m⟩⟩
theorem fac_any (m:Measure L) (ne:p≠0) (pd:p.natDegree≤ d):
  Nonempty (Fac m p d):=by
 obtain ⟨h,_⟩:=fac_exact m ne (rfl:p.natDegree=_)
 obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le pd
 refine ⟨⟨Fin.append h.α (fun _:Fin k=>far m),h.z,h.nz,?_⟩⟩
 intro u v vn
 rw[Fin.prod_univ_add]
 simp only[Fin.append_left,Fin.append_right,far,mul_zero,mul_one,zero_sub,
  CharTwo.neg_eq,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
 rw[←mul_assoc,←h.val _ _ vn]
 have fd:=natDegree_map_eq_of_injective inject p
 rw[form_eval _ _ _ _ vn (fd.le.trans (Nat.le_add_right _ _)),
  form_eval _ _ _ _ vn fd.le,pow_add]
 ring
end
section
def seed (m:Measure L) (x:L):Pair m:=
 ⟨ι (C x),1,richV.pol m _,Or.inr (richV.one m).ge,Or.inr ⟨one_ne_zero,richV.one m⟩⟩
theorem seed_sep (m:Measure L) {x y:L} (hn:x≠y):
  (seed m x).det (seed m y)≠0∧m.val ((seed m x).det (seed m y))=0:=by
 have d:(seed m x).det (seed m y)=ι (C (x-y)):=by
  simp[seed,Pair.det]
 rw[d]
 have n:C (x-y)≠(0:L[X]):=C_ne_zero.mpr (sub_ne_zero.mpr hn)
 refine ⟨inj0 n,?_⟩
 have ne: ¬(C (x-y):L[X]).IsRoot 0:=by
  simp only[IsRoot,eval_C];exact sub_ne_zero.mpr hn
 rw[m.pol n,rootMultiplicity_eq_zero ne,Nat.cast_zero]
variable {m:Measure L} {d:ℕ} {p:L[X][X]}
theorem outside [Infinite L] {A:Type} [Fintype A] (α:A→ Pair m):
  ∃x:L,∀i,(seed m x).det (α i)≠0∧m.val ((seed m x).det (α i))=0:=by
 let r (a:Pair m):Point m:=⟨a,1,one_pos⟩
 let bad (i:A):Set L:={x:L | 0<(r (seed m x)).depth (r (α i))}
 have fb (i:A):(bad i).Finite:=by
  apply Set.Subsingleton.finite
  intro x hx y hy
  by_contra h
  obtain ⟨ne,z⟩:=seed_sep m h
  have e:0<(r (seed m x)).depth (r (seed m y)):=
   (Point.paths m).residue (u:=r (seed m x)) (z:=r (α i)) (v:=r (seed m y)) hx hy
  exact (not_lt.mpr z.le) (((r _).near _).mp e |>.resolve_left ne)
 obtain ⟨x,hx⟩:=(Set.finite_iUnion fb).exists_notMem
 refine ⟨x,?_⟩
 intro i
 have h: ¬ 0<(r (seed m x)).depth (r (α i)):=
  fun e=>hx (Set.mem_iUnion.mpr ⟨i,e⟩)
 rw[Point.near] at h
 have ne:(seed m x).det (α i)≠0:=fun e=>h (Or.inl e)
 exact ⟨ne,le_antisymm (le_of_not_gt (fun e=>h (Or.inr e))) (((seed m x).ok _).val ne)⟩
namespace Fac
variable (h:Fac m p d)
theorem valPair (u:Pair m) (un:u.y≠0):
  form (p.map ι) d u.x u.y=h.z*∏i,u.det (h.α i):=h.val _ _ un
theorem pointValue (u:Pair m) (un:u.y≠0)
  (fn:form (p.map ι) d u.x u.y≠0):
  (∀i,u.det (h.α i)≠0)∧m.val (form (p.map ι) d u.x u.y)=
   m.val h.z+∑i,m.val (u.det (h.α i)):=by
 rw[h.valPair u un] at fn ⊢
 have pn:=right_ne_zero_of_mul fn
 have sn:=Finset.prod_ne_zero_iff.mp pn
 exact ⟨fun i=>sn i (Finset.mem_univ _),
  (m.prod h.nz pn).trans (congrArg (m.val h.z+·) (richV.prod_val _ _ sn))⟩
theorem nn [Infinite L]:0≤ m.val h.z:=by
 obtain ⟨x,hx⟩:=outside h.α
 have n:(seed m x).y≠0:=one_ne_zero
 have ev:=h.valPair (seed m x) n
 have pn:(∏i,(seed m x).det (h.α i))≠0:=Finset.prod_ne_zero_iff.mpr
  (fun i _=>(hx i).1)
 have vn:form (p.map ι) d (seed m x).x (seed m x).y ≠0:=by
  rw[ev];exact mul_ne_zero h.nz pn
 have r:richV m (form (p.map ι) d (seed m x).x (seed m x).y) 0:=by
  change richV m (form (p.map ι) d (ι (C x)) 1) 0
  simpa only [form_map,map_one] using richV.pol m (form p d (C x) 1)
 have e:=r.val vn
 rw[(h.pointValue _ n vn).2] at e
 simpa only [fun i=>(hx i).2,Finset.sum_const_zero,add_zero] using e
theorem overAt (u:Pair m) (un:u.y≠0):
  richV m (form (p.map ι) d u.x u.y) (m.val h.z):=by
 by_cases e:form (p.map ι) d u.x u.y=0
 ·exact Or.inl e
 rw[richV]
 right
 obtain ⟨pn,w⟩:=h.pointValue u un e
 rw[w]
 exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _=>(u.ok _).val (pn i))
theorem vanish [Infinite L] (pd:p.natDegree≤ d) (v:0< m.val h.z):
  p.map (evalRingHom 0)=0:=by
 apply eq_of_infinite_eval_eq
 apply Set.infinite_univ.mono
 intro x _
 change (p.map (evalRingHom 0)).eval x=eval x (0:L[X])
 have e:(p.map (evalRingHom 0)).eval x=(p.eval (C x)).eval 0:=by
  simpa using eval_map_apply (p:=p) (evalRingHom 0) (C x)
 rw[e,eval_zero]
 have z:=h.overAt (seed m x) one_ne_zero
 change richV m (form (p.map ι) d (ι (C x)) 1) _ at z
 rw[form_one _ _ _ (natDegree_map_le.trans pd),eval_map_apply] at z
 by_cases ne:p.eval (C x)=0
 ·rw[ne,eval_zero]
 have z':=v.trans_le (z.val (inj0 ne))
 rw[m.pol ne,Nat.cast_pos,rootMultiplicity_pos ne] at z'
 exact z'
end Fac
end
section
theorem shallow (m:Measure L) {A:Type} [Fintype A] (r:A→ℝ) (rn:∀i,0< r i):
  ∃ t:E,t≠0∧0< m.val t∧∀i,m.val t< r i:=by
 obtain ⟨n,hn⟩:=exists_nat_gt (∑i,(r i)⁻¹)
 have np:0<(n:ℝ):=lt_of_le_of_lt (Finset.sum_nonneg fun i _=>(inv_pos.mpr (rn i)).le) hn
 obtain ⟨t,te⟩:=IsAlgClosed.exists_pow_nat_eq (ι (X:L[X]))
  (n:=n) (by exact_mod_cast np)
 have ne:t≠0:=by
  intro e
  rw[e,zero_pow (Nat.ne_of_gt (by exact_mod_cast np))] at te
  exact inj0 X_ne_zero te.symm
 have v:(n:ℝ)*m.val t=1:=by
  rw[←richV.pow_val m ne,te,m.pol X_ne_zero]
  have x:(X:L[X]).rootMultiplicity 0=1:=by
   simpa using rootMultiplicity_X_sub_C (x:=(0:L)) (y:=0)
  rw[x,Nat.cast_one]
 refine ⟨t,ne,pos_of_mul_pos_right (v.symm ▸ zero_lt_one) np.le,?_⟩
 intro i
 have iw:(r i)⁻¹<(n:ℝ):=lt_of_le_of_lt (Finset.single_le_sum
  (f:=fun i=>(r i)⁻¹) (fun j _=>(inv_pos.mpr (rn j)).le) (Finset.mem_univ _)) hn
 apply lt_of_mul_lt_mul_left _ np.le
 rw[v]
 exact (inv_lt_iff_one_lt_mul₀ (rn i)).mp iw
variable {m:Measure L}
theorem probed (u v:Point m) (t w:E) (tn:t≠0) (tp:0< m.val t)
  (lt:m.val t< u.depth v∨u.depth v≤0)
  (wn:w≠0) (we:m.val w=0):
  u.pt.det v.pt+t*w≠0∧m.val (u.pt.det v.pt+t*w)=(Point.paths m).near u v*m.val t:=by
 have tw:m.val (t*w)=m.val t:=by rw[m.prod tn wn,we,add_zero]
 change _∧_=(if 0< u.depth v then (1:ℝ) else 0)*_
 rcases lt with lt|no
 ·rw[if_pos (tp.trans lt),one_mul,add_comm]
  have e:=richV.strict m (mul_ne_zero tn wn) (u.enough v) (by rwa [tw])
  exact ⟨e.1,e.2.trans tw⟩
 ·have ne:u.pt.det v.pt≠0:=by
   intro c;exact (not_lt.mpr no) ((u.near v).mpr (Or.inl c))
  have ev:m.val (u.pt.det v.pt)=0:=le_antisymm
   (le_of_not_gt fun q=>(not_lt.mpr no) ((u.near v).mpr (Or.inr q))) ((u.pt.ok _).val ne)
  rw[if_neg (not_lt.mpr no),zero_mul]
  have e:=richV.strict m ne (show richV m (t*w) (m.val t) from Or.inr tw.ge) (by rwa [ev])
  exact ⟨e.1,e.2.trans ev⟩
theorem probe [Infinite L] (u:Point m) {A:Type} [Fintype A] (β:A→ Point m) (e:ℕ):
  ∃ (x y:E) (t:ℝ),y≠0∧richV m x 0∧richV m y 0∧0< t∧e*t<1 ∧
   ∀i,(x*(β i).pt.y-y*(β i).pt.x)≠0 ∧
    m.val (x*(β i).pt.y-y*(β i).pt.x)=(Point.paths m).near u (β i)*t:=by
 let γ:Option A→ Point m:=fun i=>i.elim ⟨far m,1,one_pos⟩ β
 let r:Option A→ℝ:=fun i=> if 0< u.depth (γ i) then u.depth (γ i) else 1
 let s:ℝ:=((e:ℝ)+1)⁻¹
 have sp:0< s:=by unfold s;positivity
 obtain ⟨t,tn,tp,tb⟩:=shallow m (fun i=>min s (r i)) (fun i=>by
  apply lt_min sp
  dsimp[r];split<;>first | assumption | exact one_pos)
 obtain ⟨c,hc⟩:=outside (fun i=>(γ i).pt)
 let a:=seed m c
 let x:=u.pt.x+t*a.x
 let y:=u.pt.y+t*a.y
 have d (i:Option A):(x*(γ i).pt.y-y*(γ i).pt.x)≠0 ∧
    m.val (x*(γ i).pt.y-y*(γ i).pt.x)=(Point.paths m).near u (γ i)*m.val t:=by
  rw[show x*(γ i).pt.y-y*(γ i).pt.x=u.pt.det (γ i).pt+t*(a.det (γ i).pt)
   by unfold x y Pair.det;ring]
  apply probed _ _ _ _ tn tp _ (hc i).1 (hc i).2
  rcases lt_or_ge 0 (u.depth (γ i)) with h|h
  ·left;simpa only [r,if_pos h] using (lt_min_iff.mp (tb i)).2
  ·exact Or.inr h
 have yn:y≠0:=by
  intro hy
  have dn:=(d none).1
  change x*0-y*1 ≠0 at dn
  simp[hy] at dn
 have tzero:richV m t 0:=Or.inr tp.le
 refine ⟨x,y,m.val t,yn,u.pt.okx.add (tzero.dot a.okx),u.pt.oky.add (tzero.dot a.oky),
  tp,?_,fun i=>d (some i)⟩
 have h:=(lt_min_iff.mp (tb none)).1
 unfold s at h
 rw[←one_div] at h;have h':=(lt_div_iff₀ (by positivity:0<(e:ℝ)+1)).mp h
 linarith
end
section
variable {m:Measure L} {e:ℕ} {p q:L[X][X]}
theorem congr_one (eq:p.map (evalRingHom 0)=q.map (evalRingHom 0)) {x y:E}
  (xo:richV m x 0) (yo:richV m y 0) (n:ℕ):
  richV m (form (p.map ι) n x y-form (q.map ι) n x y) 1:=by
 unfold form
 rw[←Finset.sum_sub_distrib]
 apply richV.sum
 intro i _
 have ep:(p.coeff i-q.coeff i).eval 0=0:=by
  have e:=congrArg (fun r:L[X]=>r.coeff i) eq
  simpa [sub_eq_zero] using e
 have v:richV m (ι (p.coeff i-q.coeff i)) 1:=by
  by_cases ne:p.coeff i-q.coeff i=0
  ·left;rw[ne,map_zero]
  right
  rw[m.pol ne]
  exact_mod_cast (rootMultiplicity_pos ne).mpr (show IsRoot _ _ from ep)
 rw[coeff_map,coeff_map,←sub_mul,←sub_mul,←map_sub]
 exact ((v.mul (xo.pow i)).mul (yo.pow (n-i))).mono (by simp)
namespace Fac
variable (h:Fac m p e)
def points (h:Fac m p e) (R:ℝ) (rp:0< R) (i:Fin e):Point m:=⟨h.α i,R,rp⟩
theorem measure (u:Point m) (R:ℝ) (rp:0< R) {x y:E} (yn:y≠0) {t:ℝ}
  (w:∀i,(x*(h.α i).y-y*(h.α i).x)≠0 ∧
    m.val (x*(h.α i).y-y*(h.α i).x)=(Point.paths m).near u (h.points R rp i)*t):
  form (p.map ι) e x y≠0 ∧
  m.val (form (p.map ι) e x y)=m.val h.z+(Point.paths m).count u (h.points R rp)*t:=by
 rw[h.val _ _ yn]
 have np:(∏i,(x*(h.α i).y-y*(h.α i).x))≠0:=
  Finset.prod_ne_zero_iff.mpr (fun i _=>(w i).1)
 refine ⟨mul_ne_zero h.nz np,?_⟩
 rw[m.prod h.nz np,richV.prod_val _ _ (Finset.prod_ne_zero_iff.mp np)]
 simp only[Paths.count,Finset.sum_mul,fun i=>(w i).2]
theorem noCost [Infinite L] (pd:p.natDegree≤ e) (pn:p.map (evalRingHom 0)≠0):
  m.val h.z=0:=
 le_antisymm (le_of_not_gt (fun e=>pn (h.vanish pd e))) h.nn
theorem same [Infinite L] (h':Fac m q e)
  (pd:p.natDegree≤ e) (qd:q.natDegree≤ e)
  (pn:p.map (evalRingHom 0)≠0)
  (eq:q.map (evalRingHom 0)=p.map (evalRingHom 0))
  (u:Point m) (R:ℝ) (rp:0< R):
  (Point.paths m).count u (h'.points R rp)=(Point.paths m).count u (h.points R rp):=by
 let pair:Fin e ⊕ Fin e→Point m:=Sum.elim (h.points R rp) (h'.points R rp)
 obtain ⟨x,y,t,yn,xo,yo,tp,tu,hp⟩:=probe u pair e
 obtain ⟨n,v⟩:=h.measure u R rp yn (x:=x) (t:=t) (fun i=>hp (Sum.inl i))
 have v':=(h'.measure u R rp yn (x:=x) (t:=t) (fun i=>hp (Sum.inr i))).2
 rw[h.noCost pd pn,zero_add] at v
 rw[h'.noCost qd (eq.symm ▸ pn),zero_add] at v'
 have lim:m.val (form (p.map ι) e x y)<1:=by
  rw[v]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right _ tp.le) tu
  suffices (Point.paths m).count u (h.points R rp) ≤ ∑_i:Fin e,(1:ℝ) by simpa using this
  apply Finset.sum_le_sum
  intro i _
  unfold Paths.near
  split<;>norm_num
 have e':=(richV.strict m n (congr_one eq xo yo e) lim).2
 rw[add_comm,sub_add_cancel,v',v] at e'
 exact mul_right_cancel₀ tp.ne' e'
end Fac
end
section
theorem form_far {R:Type} [CommRing R] (p:R[X]) (e:ℕ):
  form p e 1 0=p.coeff e:=by
 unfold form
 rw[Finset.sum_eq_single_of_mem e (Finset.mem_range.mpr (by omega))]
 ·simp
 intro i hi ne
 have:=Finset.mem_range.mp hi
 rw[zero_pow (by omega:e-i≠0),mul_zero]
variable {m:Measure L} {e:ℕ} {p q:L[X][X]}
theorem Fac.anyValue (h:Fac m p e) (u v:E):
  form (p.map ι) e u v=h.z*∏i,(u*(h.α i).y-v*(h.α i).x):=by
 let f:E[X]:=form ((p.map ι).map C) e (C u) X
 let b:E[X]:=C h.z * ∏i,(C (u*(h.α i).y)-X*C (h.α i).x)
 have fe (x:E):f.eval x=form (p.map ι) e u x:=by
  change (evalRingHom x) f=_
  simp only[f,form,map_sum,map_mul,map_pow,coeff_map,coe_evalRingHom,eval_C,eval_X]
 have be (x:E):b.eval x=h.z*∏i,(u*(h.α i).y-x*(h.α i).x):=by
  simp only[b,eval_mul,eval_C,eval_prod,eval_sub,eval_X]
 have eq:f=b:=by
  apply eq_of_infinite_eval_eq
  refine (Set.infinite_univ.diff (Set.finite_singleton (0:E))).mono ?_
  rintro x ⟨_,xn⟩
  exact (fe x).trans ((h.val _ _ xn).trans (be x).symm)
 exact (fe v).symm.trans ((congrArg (eval v) eq).trans (be v))
variable {d:ℕ} {g:L[X][X]}
structure Covers (h:Fac m g d):Prop where
 roots: ∀i,((h.α i).y≠0∧(g.map ι).eval ((h.α i).x/(h.α i).y)=0) ∨
  (g.natDegree< d∧h.α i=far m)
 res: ∀(q:L[X][X]) (e:ℕ),q.natDegree≤ e →
  ι (resultant g q d e)=h.z^e*∏i,form (q.map ι) e (h.α i).x (h.α i).y
theorem fac_pad (m:Measure L) (ne:g≠0) (gd:g.natDegree≤ d):
  ∃ h:Fac m g d,Covers h:=by
 obtain ⟨h,t⟩:=fac_exact m ne (rfl:g.natDegree=_)
 obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le gd
 let α:Fin (g.natDegree+k)→ Pair m:=Fin.append h.α (fun _:Fin k=>far m)
 have f (i:Fin g.natDegree):α (Fin.castAdd k i)=h.α i:=by simp[α]
 have z (i:Fin k):α (Fin.natAdd g.natDegree i)=far m:=by simp[α]
 have val (u v:E) (vn:v≠0):form (g.map ι) (g.natDegree+k) u v=
   h.z*∏i,(u*(α i).y-v*(α i).x):=by
  rw[Fin.prod_univ_add]
  simp only[f,z,far,mul_zero,mul_one,zero_sub,
   CharTwo.neg_eq,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw[←mul_assoc,←h.val _ _ vn]
  have fd:=natDegree_map_eq_of_injective inject g
  rw[form_eval _ _ _ _ vn (fd.le.trans (Nat.le_add_right _ _)),
   form_eval _ _ _ _ vn fd.le,pow_add]
  ring
 refine ⟨⟨α,h.z,h.nz,val⟩,?_,?_⟩
 ·intro i
  change ((α i).y≠0∧(g.map ι).eval ((α i).x/(α i).y)=0) ∨
   (g.natDegree< g.natDegree+k∧α i=far m)
  cases i using Fin.addCases with
  | left i=>rw[f];exact Or.inl ⟨t.fin _,t.zero _⟩
  | right i=>exact Or.inr ⟨by have:=i.isLt;omega,z i⟩
 ·intro q e qd
  change ι (resultant g q (g.natDegree+k) e)=h.z^e*
   ∏i,form (q.map ι) e (α i).x (α i).y
  rw[resultant_add_left_deg _ _ _ _ _ le_rfl,CharTwo.neg_eq,
   one_pow,one_mul,map_mul,map_pow,t.res q e qd,Fin.prod_univ_add]
  simp only[f,z,far,form_far,coeff_map,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  ring
end
section
variable {m:Measure L} {e:ℕ} {p q:L[X][X]}
namespace Fac
variable (h:Fac m p e)
theorem upper (u:Point m) (R:ℝ) (rp:0< R)
  (fn:form (p.map ι) e u.pt.x u.pt.y≠0):
  m.val h.z+∑i,u.depth (h.points R rp i)≤m.val (form (p.map ι) e u.pt.x u.pt.y):=by
 have eq:form (p.map ι) e u.pt.x u.pt.y=h.z*∏i,u.pt.det (h.α i):=h.anyValue _ _
 rw[eq] at fn ⊢
 have ne:=right_ne_zero_of_mul fn
 have pn (i:Fin e):=Finset.prod_ne_zero_iff.mp ne i (Finset.mem_univ _)
 rw[m.prod h.nz ne,richV.prod_val _ _ (Finset.prod_ne_zero_iff.mp ne)]
 exact add_le_add_right (Finset.sum_le_sum (fun i _=>(u.enough (h.points R rp i)).val (pn i))) _
theorem lower [Infinite L] (u:Point m) (un:u.pt.y≠0) (R:ℝ) (rp:0< R)
  {t:ℝ} (uc:t≤ u.cap) (rc:t≤ R)
  (good:richV m (form (p.map ι) e u.pt.x u.pt.y) t):
  t≤ m.val h.z+∑i,u.depth (h.points R rp i):=by
 by_contra! no
 have sm (i:Fin e):u.depth (h.points R rp i)< t:=by
  apply lt_of_le_of_lt _ no
  apply le_add_of_nonneg_of_le h.nn
  exact Finset.single_le_sum (f:=fun i=>u.depth (h.points R rp i))
   (fun j _=>(Point.paths m).nn u (h.points R rp j)) (Finset.mem_univ _)
 have all (i:Fin e):u.pt.det (h.α i)≠0 ∧
   m.val (u.pt.det (h.α i))=u.depth (h.points R rp i):=by
  have cap:t≤ min u.cap (h.points R rp i).cap:=le_min uc rc
  have ne:u.pt.det (h.points R rp i).pt≠0:=by
   intro c
   have l:=sm i
   rw[Point.depth,if_pos c] at l
   exact not_lt.mpr cap l
  have l:=sm i
  rw[Point.depth,if_neg ne] at l ⊢
  have h':=(min_lt_iff.mp l).resolve_left (not_lt.mpr cap)
  exact ⟨ne,(min_eq_right (h'.le.trans cap)).symm⟩
 have n:form (p.map ι) e u.pt.x u.pt.y≠0:=by
  rw[h.valPair _ un]
  exact mul_ne_zero h.nz (Finset.prod_ne_zero_iff.mpr (fun i _=>(all i).1))
 have g:=good.val n
 rw[(h.pointValue _ un n).2] at g
 simp only[fun i=>(all i).2] at g
 exact not_lt.mpr g no
end Fac
theorem credit {g:L[X][X]} {d:ℕ} (h:Fac m g d) (r:Covers h)
  (pq:p.natDegree≤ e)
  (rn:resultant g p d e ≠0):
  (∀j,form (p.map ι) e (h.α j).x (h.α j).y ≠0) ∧
  ((resultant g p d e).rootMultiplicity 0:ℝ)=
   m.val h.z*(Fintype.card (Fin e):ℝ)+∑j,m.val (form (p.map ι) e (h.α j).x (h.α j).y):=by
 have n:=inj0 rn
 rw[r.res p e pq] at n
 have ne:=right_ne_zero_of_mul n
 have ns:=Finset.prod_ne_zero_iff.mp ne
 refine ⟨fun i=>ns i (Finset.mem_univ _),?_⟩
 rw[←m.pol rn,r.res p e pq,m.prod (pow_ne_zero _ h.nz) ne,richV.prod_val _ _ ns,
  richV.pow_val m h.nz,Fintype.card_fin,mul_comm (e:ℝ)]
theorem amend {g:L[X][X]} {d:ℕ} (h:Fac m g d) (r:Covers h)
  (pd:p.natDegree≤ e) (qd:q.natDegree≤ e) (dv:g∣q-p) (top:g.natDegree< d→ q.coeff e=p.coeff e) (i:Fin d):
  form (q.map ι) e (h.α i).x (h.α i).y =
  form (p.map ι) e (h.α i).x (h.α i).y:=by
 rcases r.roots i with ⟨fin,zero⟩ | ⟨lt,atF⟩
 case inr=>
  rw[atF]
  simp only[far,form_far,coeff_map,top lt]
 rw[form_eval _ _ _ _ fin (natDegree_map_le.trans qd),
  form_eval _ _ _ _ fin (natDegree_map_le.trans pd)]
 obtain ⟨z,hz⟩:=dv
 rw[sub_eq_iff_eq_add.mp hz,Polynomial.map_add,Polynomial.map_mul,
  eval_add,eval_mul,zero,zero_mul,zero_add]
end
section
theorem normalized (m:Measure L) {p:L[X]} (pn:p.eval 0≠0):
  ι p≠0∧m.val (ι p)=0:=by
 have n:p≠0:=by intro e;simp[e] at pn
 exact ⟨inj0 n,by rw[m.pol n,rootMultiplicity_eq_zero pn,Nat.cast_zero]⟩
theorem atLeast (m:Measure L) {p:L[X]} {n:ℕ} (dv:X^n∣p):
  richV m (ι p) (n:ℝ):=by
 obtain ⟨q,rfl⟩:=dv
 have v:richV m (ι (X:L[X])) 1:=by
  right
  rw[m.pol X_ne_zero]
  have z:((X:L[X]).rootMultiplicity 0)=1:=by
   simpa using rootMultiplicity_X_sub_C (x:=(0:L)) (y:=0)
  rw[z,Nat.cast_one]
 rw[map_mul,map_pow]
 exact ((v.pow n).mul (richV.pol m q)).mono (by simp)
namespace Inputs
variable {I:Type} {g B:L[X][X]} {d e:ℕ}
 {P Q:I→ L[X]} {a k M:I→ℕ}
variable (v:Inputs g B d e P Q a k M) (m:Measure L) (pos:∀i,0< M i)
def tag (v:Inputs g B d e P Q a k M) (m:Measure L) (pos:∀i,0< M i) (i:I):Point m:=
 ⟨⟨ι (P i),ι (Q i),richV.pol m _,richV.pol m _,
   (v.pq i).imp (normalized m) (normalized m)⟩,(M i:ℝ),by exact_mod_cast pos i⟩
theorem det (i j:I):
  (v.tag m pos i).pt.det (v.tag m pos j).pt=ι (P i*Q j-Q i*P j):=by
 simp[tag,Pair.det]
theorem depth (i j:I):
  (v.tag m pos i).depth (v.tag m pos j)=kernel P Q M i j:=by
 unfold Point.depth kernel
 rw[v.det]
 change (if _ then min (M i:ℝ) (M j:ℝ) else min (min (M i:ℝ) (M j:ℝ)) _)=_
 by_cases n:P i*Q j-Q i*P j=0
 ·simp[n]
 rw[if_neg (inj0 n),if_neg n,m.pol n];simp[min_assoc]
theorem meet (i j:I) (h:0<(v.tag m pos i).depth (v.tag m pos j)):
  (P i*Q j-Q i*P j).eval 0=0:=by
 rw[Point.near,v.det] at h
 by_contra n
 exact (not_lt.mpr (normalized m n).2.le) (h.resolve_left (normalized m n).1)
theorem fn' (i:I):
  form (g.map ι) d (v.tag m pos i).pt.x (v.tag m pos i).pt.y ≠0:=by
 simpa only [form_map,tag] using inj0 (v.fn i)
theorem value (i:I):
  m.val (form (g.map ι) d (v.tag m pos i).pt.x (v.tag m pos i).pt.y)=(a i:ℝ):=by
 change m.val (form (g.map ι) d (ι (P i)) (ι (Q i)))=_
 rw[←form_map,m.pol (v.fn i),v.eq i]
theorem exacts [Infinite L] (h:Fac m g d) {R:ℝ} (rp:0< R)
  (mr:∀i,(M i:ℝ)≤ R) (i:I):
  (a i:ℝ)=m.val h.z+∑j,(v.tag m pos i).depth (h.points R rp j):=by
 have uc:(a i:ℝ)≤(M i:ℝ):=by exact_mod_cast (show a i≤M i by have e:=v.cap i;omega)
 have un:(v.tag m pos i).pt.y≠0:=inj0 (v.qn i)
 apply le_antisymm (h.lower _ un _ rp uc (uc.trans (mr i)) (Or.inr (v.value m pos i).ge))
 exact (h.upper _ _ rp (v.fn' m pos i)).trans (v.value m pos i).le
theorem charged [Infinite L] {R:ℝ} (rp:0< R)
  (mr:∀i,(M i:ℝ)≤ R) (u:Point m):
  ∃ B':L[X][X],B'.natDegree≤ e∧g∣B'-B∧(g.natDegree< d→ B'.coeff e=B.coeff e) ∧
   ∀h':Fac m B' e,(Point.paths m).asks (v.tag m pos)
    (fun i=>2*(a i:ℝ)+(k i:ℝ)) u (m.val h'.z) (h'.points R rp):=by
 by_cases ex:∃i,0< u.depth (v.tag m pos i)
 ·obtain ⟨i,hi⟩:=ex
  obtain ⟨B',bd,dv,top,all⟩:=v.charge i
  refine ⟨B',bd,dv,top,?_⟩
  intro h' j hj
  have e:0<(v.tag m pos i).depth (v.tag m pos j):=by
   have u₀:=Point.sym u (v.tag m pos i)
   have u₁:=Point.sym u (v.tag m pos j)
   exact (lt_min (hi.trans_eq u₀) hj).trans_le ((Point.paths m).tree _ u _)
  have cap:2*(a j:ℝ)+k j≤(M j:ℝ):=by exact_mod_cast v.cap j
  apply h'.lower (v.tag m pos j) (inj0 (v.qn j)) _ rp cap (cap.trans (mr j))
  have w:=atLeast m (all j (v.meet m pos i j e))
  rw[form_map] at w
  push_cast at w
  exact w
 ·exact ⟨B,v.bd,by simp,fun _=>rfl,fun _ i hi=>(ex ⟨i,hi⟩).elim⟩
end Inputs
end
namespace Inputs
variable {I:Type} {g B:L[X][X]} {d e:ℕ}
 {P Q:I→ L[X]} {a k M:I→ℕ}
variable (v:Inputs g B d e P Q a k M) (m:Measure L) (pos:∀i,0< M i)
theorem chargeVert [Infinite L] (h:Fac m g d) {R:ℝ} (rp:0< R)
  (mr:∀i,(M i:ℝ)≤ R) (up:0< m.val h.z):
  ∃β:Fin e→ Point m,(Point.paths m).basal (v.tag m pos) (fun i=>2*(a i:ℝ)+k i) β:=by
 have vanish:=h.vanish v.gd up
 have bn:=v.prim.resolve_left (not_not.mpr vanish)
 obtain ⟨f⟩:=fac_any m (show B≠0 by intro eq;simp[eq] at bn) v.bd
 refine ⟨f.points R rp,?_⟩
 intro u
 obtain ⟨q,qd,dv,top,all⟩:=v.charged m pos rp mr u
 have eq:q.map (evalRingHom 0)=B.map (evalRingHom 0):=by
  obtain ⟨z,ze⟩:=dv
  rw[sub_eq_iff_eq_add.mp ze,Polynomial.map_add,Polynomial.map_mul,vanish,zero_mul,zero_add]
 have qn:=eq.trans_ne bn
 obtain ⟨f'⟩:=fac_any m (show q≠0 by intro en;simp[en] at qn) qd
 refine ⟨f'.points R rp,?_,(f.same f' v.bd qd bn eq u R rp).le⟩
 rw[←f'.noCost qd qn]
 exact all f'
theorem chargeRoot [Infinite L] (h:Fac m g d) (r:Covers h) {R:ℝ} (rp:0< R)
  (mr:∀i,(M i:ℝ)≤ R) (j:Fin d):
  (Point.paths m).hit (v.tag m pos) (fun i=>2*(a i:ℝ)+k i) (h.points R rp j)
   (m.val (form (B.map ι) e (h.α j).x (h.α j).y)) (Fin e):=by
 obtain ⟨q,qd,dv,top,all⟩:=v.charged m pos rp mr (h.points R rp j)
 have change:=amend h r v.bd qd dv top j
 have n:=(credit h r v.bd v.rn).1 j
 rw[←change] at n ⊢
 obtain ⟨f⟩:=fac_any m (show q≠0 by intro en;simp[en,form] at n) qd
 exact ⟨m.val f.z,f.points R rp,f.nn,all f,f.upper (h.points R rp j) R rp n⟩
theorem positive [Infinite L] [Fintype I] (v:Inputs g B d e P Q a k M) (pos:∀i,0< M i)
  {β:ℝ} (cov:Cover (kernel P Q M) (fun i=>(k i:ℝ)) β) (s:ℝ):
  2*s*(∑i,(4*(a i:ℝ)+k i)) ≤
   8*((resultant g B d e).rootMultiplicity 0:ℝ)+β+s^2*(∑i,∑j,kernel P Q M i j):=by
 obtain ⟨m,_⟩:=measure_zero_exists L
 obtain ⟨h,r⟩:=fac_pad m v.gn v.gd
 let R:ℝ:=1+∑i,(M i:ℝ)
 have rp:0< R:=by unfold R;positivity
 have mr (i:I):(M i:ℝ)≤ R:=by
  exact le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum (f:=fun i=>(M i:ℝ))
   (fun i _=>by positivity) (Finset.mem_univ _))
 have eq:kernel P Q M =
   fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j):=by
  ext i j;exact (v.depth m pos i j).symm
 rw[eq] at cov ⊢
 exact (Point.paths m).price (a:=fun i=>(a i:ℝ)) (F:=Fin e)
  (v.tag m pos) (h.points R rp) (m.val h.z)
  (fun j=>m.val (form (B.map ι) e (h.α j).x (h.α j).y))
  h.nn (v.exacts m pos h rp mr) (v.chargeRoot m pos h r rp mr)
  (v.chargeVert m pos h rp mr) (credit h r v.bd v.rn).2.ge cov s
end Inputs
section
variable {I:Type} [Fintype I]
theorem trim (p:I→ Prop) [DecidablePred p] (f:I→ℝ) (van:∀i,¬p i→ f i=0):
  (∑i,f i)=∑i:Subtype p,f i:=by
 rw[←Fintype.sum_subtype_add_sum_subtype p f]
 simp only[fun i:{i//¬p i}=>van i i.property,Finset.sum_const_zero,add_zero]
theorem Cover.restrict {D:I→ I→ℝ} {k:I→ℝ} {b:ℝ} (h:Cover D k b) (p:I→ Prop)
  [DecidablePred p]:
  Cover (fun i j:Subtype p=>D i j) (fun i=>k i) b:=by
 intro c
 let v:I→ℝ:=fun i=>if e:p i then c ⟨i,e⟩ else 0
 have vi(i:Subtype p):v i=c i:=by simp[v,i.property]
 have z(i:I)(no:¬p i):v i=0:=by simp[v,no]
 have inner (i:I):(∑j,D i j*v j) = ∑j:Subtype p,D i j*c j:=by
  rw[trim p _ (fun j hj=>by simp[z j hj])]
  simp only[vi]
 have hc:=h v
 rw[trim p (fun i=>v i*k i) (fun i hi=>by simp[z i hi]),
   trim p (fun i=>v i*(∑j,D i j*v j)) (fun i hi=>by simp[z i hi])] at hc
 simpa only [inner,vi] using hc
namespace Inputs
variable {g B:L[X][X]} {d e:ℕ} {P Q:I→ L[X]} {a k M:I→ℕ}
theorem restrict (v:Inputs g B d e P Q a k M) (p:I→ Prop):
  Inputs g B d e (fun i:Subtype p=>P i) (fun i=>Q i) (fun i=>a i)
   (fun i=>k i) (fun i=>M i):=by
 refine ⟨v.gd,v.gn,v.bd,v.rn,v.prim,fun i=>v.qn i,fun i=>v.pq i,fun i=>v.fn i,
  fun i=>v.eq i,fun i=>v.cap i,?_⟩
 intro i
 obtain ⟨z,zd,zg,top,ze⟩:=v.charge i
 exact ⟨z,zd,zg,top,fun j=>ze j⟩
theorem bill [Infinite L] (v:Inputs g B d e P Q a k M)
  {β:ℝ} (cov:Cover (kernel P Q M) (fun i=>(k i:ℝ)) β) (s:ℝ):
  2*s*(∑i,(4*(a i:ℝ)+k i)) ≤
   8*((resultant g B d e).rootMultiplicity 0:ℝ)+β+s^2*(∑i,∑j,kernel P Q M i j):=by
 let p:=fun i=>0< M i
 letI:DecidablePred p:=fun i=>Nat.decLt 0 (M i)
 have zero (i:I) (hi:¬p i):M i=0:=Nat.eq_zero_of_not_pos hi
 have sm (i:I) (hi:¬p i):4*(a i:ℝ)+k i=0:=by
  have hc:=v.cap i
  rw[zero i hi] at hc
  simp[show a i=0 by omega,show k i=0 by omega]
 have sn (i:I) (hi:¬p i):(∑j,kernel P Q M i j)=0:=by
  simp[kernel,zero i hi]
 have se (i:I):(∑j,kernel P Q M i j)=∑j:Subtype p,kernel P Q M i j:=
  trim p _ (fun j hj=>by simp[kernel,zero j hj])
 rw[trim p _ sm,trim p _ sn]
 simp only[se]
 exact (v.restrict p).positive (fun i=>i.property) (cov.restrict p) s
end Inputs
end
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
end UnitBlockDarbouxPushBill51

section UnitBlockDarbouxPushResidues51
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
namespace Sheet
variable {w G J d e:ℕ} {g B:L[X][X]} {P Q:I→ L[X]}
variable (h:Sheet w G J d e g B P Q)
variable [Fintype I] [IsAlgClosed L]
include h
theorem global_bill (V:Finset L) (inc:∀i,(form g d (P i) (Q i)).roots.toFinset⊆V)
  (k:Option L→ I→ℕ) (b:Option L→ℝ) (s:ℝ)
  (c:∀x∈places V,fixes w G J d e g B P Q k x)
  (o:∀x∈places V,covers w G d g P Q k x (b x)):
  2*s*(4*massV G d Q+massK V k)≤
    8*((e:ℝ)*G+d*J-d*e*w)+(∑x∈places V,b x)+
     s^2*(2*massV G d Q+massK V k+areaD w Q):=by
  apply h.combine V inc k b s
  intro x hx
  exact (h.inputs x (c x hx)).bill (o x hx) s
end Sheet
section
variable {w G J H e:ℕ} {g h B:L[X][X]} {P Q:I→ L[X]}
section
def varG (w G:ℕ) (g:L[X][X]) (x:Option L):ℕ:=
  ((chart w G g x).coeff 0).rootMultiplicity 0
def varRes (w H J e:ℕ) (h B:L[X][X]) (x:Option L):ℕ:=
  (resultant (chart w H h x) (chart w J B x) 4 e).rootMultiplicity 0
def capV (a p:I→ℕ) (u:ℕ):I→ℕ:=fun i=>3*a i+2*u+2*p i
def metric (w G H:ℕ) (g h:L[X][X]) (P Q:I→ L[X]) (p:Option L→ I→ℕ) (x:Option L):=
  kernel (up w P Q x) (dn Q x) (capV (valueG w H 4 h P Q x) (p x) (varG w G g x))
structure Frame (w G H J e:ℕ) (g h B:L[X][X]) (P Q:I→ L[X]):Prop where
 sheet:Sheet w G J 0 e g B P Q
 hd:h.natDegree=4
 hc:WeightedCap w H h
 rn:resultant h B 4 e ≠0
 fn:∀i,form h 4 (P i) (Q i)≠0
 ht:4*w≤ H
namespace Frame
variable (v:Frame w G H J e g h B P Q)
include v
omit [CharP L 2] in
theorem hSheet:Sheet w H 0 4 0 h 1 P Q:=by
  have n:h≠0:=by intro z;have:=v.hd;rw[z,natDegree_zero] at this;omega
  refine ⟨v.hd.le,Or.inl v.ht,n,by simp,v.hc,?_,Or.inr ⟨0,by simp,by simp⟩,
   by simp,fun _=>Or.inr (by simp),v.sheet.qn,v.sheet.pq,v.sheet.pd,v.fn,v.sheet.sep⟩
  intro i hi
  by_cases r:i=0
  ·simp[r]
  exact (hi (by simp[coeff_one,r])).elim
omit [CharP L 2] in
theorem nz:g.coeff 0≠0:=by
  have k:g.natDegree=0:=Nat.eq_zero_of_le_zero v.sheet.gd
  simpa only [k] using (show g.coeff g.natDegree≠0 from leadingCoeff_ne_zero.mpr v.sheet.gn)
omit [CharP L 2] in
theorem var_eq (x:Option L) (i:I):
  valueG w G 0 g P Q x i=varG w G g x:=by
  simp[valueG,varG,form]
theorem totalG [IsAlgClosed L] (V:Finset L) (inc:(g.coeff 0).roots.toFinset⊆V):
  (∑x∈places V,(varG w G g x:ℝ))=(G:ℝ):=by
  have le:(g.coeff 0).natDegree≤ G:=by simpa using v.sheet.gc 0 v.nz
  simp_rw[varG,coeChart,zero_mul,tsub_zero]
  exact_mod_cast sumUni V v.nz le inc
end Frame
end
section
open B6401KerD2
namespace Frame
variable (v:Frame w G H J e g h B P Q)
include v
omit [CharP L 2] in
theorem localResult (x:Option L):resultant (chart w H h x) (chart w J B x) 4 e =
  uni (e*H+4*J-4*e*w) (resultant h B 4 e) x:=by
  cases x with
  | some x=>rw[chart,chart,resultant_map_map];rfl
  | none=>
   have u:=Nat.mul_le_mul_right e v.ht
   rw[show 4*w*e=4*e*w by ring,mul_comm H e] at u
   have b:H*e+J*4=e*H+4*J-4*e*w+w*(4*e):=by
    rw[show w*(4*e)=4*e*w by ring,Nat.sub_add_cancel (by omega)]
    ring
   have d:=(natDegree_resultant_le_wdegBi _ _ _ _ _ h B (Sheet.cap_w v.hc)
     (Sheet.cap_w v.sheet.bc) v.hd.le v.sheet.bd)
   exact infinity_resultant _ _ _ _ _ _ _ _ v.hc v.sheet.bc d b
omit [CharP L 2] in
theorem chart_rn (x:Option L):
  resultant (chart w H h x) (chart w J B x) 4 e ≠0:=by
  rw[v.localResult];exact uni_ne v.rn _ _
theorem totalRes [IsAlgClosed L] (V:Finset L):
  (∑x∈places V,(varRes w H J e h B x:ℝ))≤(e:ℝ)*H+4*J-4*e*w:=by
  have u:=Nat.mul_le_mul_right e v.ht
  rw[show 4*w*e=4*e*w by ring,mul_comm H e] at u
  have m:4*e*w≤ e*H+4*J:=by omega
  have d:=(natDegree_resultant_le_wdegBi _ _ _ _ _ h B (Sheet.cap_w v.hc)
     (Sheet.cap_w v.sheet.bc) v.hd.le v.sheet.bd)
  have b:=Nat.cast_le (α:=ℝ) |>.mpr (boundUni V v.rn d)
  rw[Nat.cast_sub m,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul] at b
  simpa only [Nat.cast_ofNat,Nat.cast_sum,varRes,v.localResult] using b
end Frame
end
namespace Frame
variable (v:Frame w G H J e g h B P Q)
include v
variable [Fintype I] [IsAlgClosed L]
end Frame
section
def capW (a p:I→ℕ) (u j:ℕ):I→ℕ:=fun i=>capV a p u i+j
def metricW (w G H:ℕ) (g h:L[X][X]) (P Q:I→ L[X]) (p:Option L→ I→ℕ)
  (mark:Option L→ℕ) (x:Option L):=
  kernel (up w P Q x) (dn Q x) (capW (valueG w H 4 h P Q x) (p x) (varG w G g x) (mark x))
namespace Frame
variable (v:Frame w G H J e g h B P Q)
include v
variable [Fintype I] [IsAlgClosed L]
theorem totalMetricW (V:Finset L) (ig:(g.coeff 0).roots.toFinset⊆V)
  (ih:∀i,(form h 4 (P i) (Q i)).roots.toFinset⊆V) (p:Option L→ I→ℕ) (mark:Option L→ℕ):
  (∑x∈places V,∑i,∑j,metricW w G H g h P Q p mark x i j)≤
  3*massV H 4 Q+2*(Fintype.card I:ℝ)*G+2*massK V p+(Fintype.card I:ℝ)*(∑x∈places V,(mark x:ℝ))+areaD w Q:=by
  let k:=fun x i=>valueG w H 4 h P Q x i+2*varG w G g x+2*p x i+mark x
  have e:depth w H 4 h P Q k=metricW w G H g h P Q p mark:=by
   funext x
   unfold depth metricW
   apply congrArg (kernel _ _)
   funext i
   unfold capW capV capM k
   omega
  have a:=v.hSheet.diagPrice V ih k
  rw[e] at a
  apply a.trans
  have mk:massK V k=massV H 4 Q+(Fintype.card I:ℝ)*(2*G)+2*massK V p+(Fintype.card I:ℝ)*(∑x∈places V,(mark x:ℝ)):=by
   simp only[massK,k,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Finset.sum_add_distrib,
     Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Finset.mul_sum,v.hSheet.totalV V ih,v.totalG V ig]
  rw[mk]
  exact le_of_eq (by ring)
end Frame
end
end
section
omit [CharP L 2] in
theorem primitiveFactor {h:L[X][X]} (hn:h≠0):
  ∃ (c:ℕ) (H:L[X][X]),h=C (X^c)*H∧H.map (evalRingHom 0)≠0:=by
  suffices ∀n,∀p:L[X][X],p≠0→ p.leadingCoeff.natDegree=n→
    ∃ (c:ℕ) (H:L[X][X]),p=C (X^c)*H∧H.map (evalRingHom 0)≠0 from
   this _ h hn rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih=>
   intro p pn d
   by_cases z:p.map (evalRingHom 0)=0
   case neg=>exact ⟨0,p,by simp,z⟩
   have f:C (X:L[X])∣p:=by
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    have b:=congrArg (·.coeff i) z
    rw[coeff_map,coe_evalRingHom,coeff_zero] at b
    rw[X_dvd_iff,coeff_zero_eq_eval_zero];exact b
   obtain ⟨u,rfl⟩:=f
   have un:=right_ne_zero_of_mul pn
   rw[leadingCoeff_mul,leadingCoeff_C,natDegree_mul X_ne_zero (leadingCoeff_ne_zero.mpr un),
    natDegree_X] at d
   obtain ⟨c,H,e,v⟩:=ih u.leadingCoeff.natDegree (by omega) u un rfl
   exact ⟨c+1,H,by rw[pow_succ',map_mul,mul_assoc,e],v⟩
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
section
variable {I:Type} [Fintype I]
def row (r:I→ I→ Prop) [DecidableRel r] (c:I→ℝ) (i:I):ℝ:=
 ∑j,if r i j then c j else 0
def fee (r:I→ I→ Prop) [DecidableRel r] (c:I→ℝ) (s:Finset I):ℝ:=
 ∑i∈s,c i*row r c i
theorem detach (r:I→ I→ Prop) [DecidableRel r] (c:I→ℝ)
  (sy:∀{i j},r i j→ r j i) (tr:∀{i j k},r i j→ r j k→ r i k)
  (s:Finset I) (cl:∀i∈s,∀j,r i j→ j∈s) (x:I) (hx:x∈s):
  fee r c s=(row r c x)^2+fee r c (s.filter (fun i=>¬r x i)):=by
 unfold fee
 rw[←Finset.sum_filter_add_sum_filter_not s (r x)]
 congr 1
 have eq:(s.filter (r x))=Finset.univ.filter (r x):=by
  ext i
  simp only[Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨fun h=>h.2,fun e=>⟨cl x hx i e,e⟩⟩
 have f:(∑i∈s.filter (r x),c i)=row r c x:=by rw[eq,Finset.sum_filter];rfl
 rw[sq,←f,Finset.sum_mul]
 apply Finset.sum_congr rfl
 intro i hi
 rw[f]
 have h:=(Finset.mem_filter.mp hi).2
 have e:r i=r x:=funext fun j=>propext ⟨tr h,tr (sy h)⟩
 congr 1
 apply Finset.sum_congr rfl
 intro j _
 simp[show r i j↔r x j by rw[e]]
theorem retained (r:I→ I→ Prop) [DecidableRel r] (tr:∀{i j k},r i j→ r j k→ r i k)
  (sy:∀{i j},r i j→ r j i) (x:I)
  (s:Finset I) (cl:∀i∈s,∀j,r i j→ j∈s):
  ∀i∈s.filter (fun i=>¬r x i),∀j,r i j→ j∈s.filter (fun i=>¬r x i):=by
 intro i hi j ij
 obtain ⟨inc,ne⟩:=Finset.mem_filter.mp hi
 exact Finset.mem_filter.mpr ⟨cl i inc _ ij,fun e=>ne (tr e (sy ij))⟩
theorem nn_fee (r:I→ I→ Prop) [DecidableRel r] (c:I→ℝ)
  (sy:∀{i j},r i j→ r j i) (tr:∀{i j k},r i j→ r j k→ r i k)
  (s:Finset I) (cl:∀i∈s,∀j,r i j→ j∈s):0≤ fee r c s:=by
 induction s using Finset.strongInductionOn with
 | _ s ih=>
 by_cases split:∃i∈s,r i i
 ·obtain ⟨i,hi,ii⟩:=split
  rw[detach r c sy tr s cl i hi]
  refine add_nonneg (sq_nonneg _) (ih _ ?_ (retained r tr sy i s cl))
  exact ⟨Finset.filter_subset _ _,fun f=>(Finset.mem_filter.mp (f hi)).2 ii⟩
 ·apply le_of_eq
  symm
  apply Finset.sum_eq_zero
  intro i hi
  have e (j:I):¬r i j:=fun h=>split ⟨i,hi,tr h (sy h)⟩
  simp[row,e]
variable (P Q:I→ L[X]) (M:I→ℕ)
def tie (n:ℕ) (i j:I):Prop:=
 n< M i∧n< M j∧X^(n+1)∣P i*Q j-Q i*P j
theorem swap (n:ℕ) {i j:I} (h:tie P Q M n i j):tie P Q M n j i:=by
 refine ⟨h.2.1,h.1,?_⟩
 rw[show P j*Q i-Q j*P i=-(P i*Q j-Q i*P j) by ring]
 exact dvd_neg.mpr h.2.2
theorem merge (n:ℕ) (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0) {i j k:I}
  (l:tie P Q M n i j) (r:tie P Q M n j k):tie P Q M n i k:=by
 refine ⟨l.1,r.2.1,?_⟩
 have cop (a:L[X]) (an:a.eval 0≠0):IsCoprime (X^(n+1)) a:=by
  apply IsCoprime.pow_left
  apply irreducible_X.coprime_iff_not_dvd.mpr
  rw[X_dvd_iff,coeff_zero_eq_eval_zero];exact an
 rcases pq j with h|h
 ·apply (cop _ h).dvd_of_dvd_mul_left
  convert dvd_add (dvd_mul_of_dvd_left l.2.2 (P k))
   (dvd_mul_of_dvd_left r.2.2 (P i)) using 1
  ring
 ·apply (cop _ h).dvd_of_dvd_mul_left
  convert dvd_add (dvd_mul_of_dvd_left l.2.2 (Q k))
   (dvd_mul_of_dvd_left r.2.2 (Q i)) using 1
  ring
theorem decompose (i j:I) (b:ℕ) (hb:M i≤ b):
  kernel P Q M i j = ∑n∈Finset.range b,if tie P Q M n i j then (1:ℝ) else 0:=by
 let p:=P i*Q j-Q i*P j
 let d:=if p=0 then min (M i) (M j) else min (min (M i) (M j)) (p.rootMultiplicity 0)
 have bd:d≤ b:=by unfold d;split<;>omega
 have eq:(Finset.range b).filter (fun n=>tie P Q M n i j)=Finset.range d:=by
  ext n
  rw[Finset.mem_filter,Finset.mem_range,Finset.mem_range]
  unfold tie
  change n< b∧(n< M i∧n< M j∧X^(n+1)∣p)↔_
  by_cases pn:p=0
  ·simp[pn,d];omega
  have e:=le_rootMultiplicity_iff (n:=n+1) (a:=0) pn
  rw[C_0,sub_zero] at e
  rw[←e]
  unfold d
  rw[if_neg pn]
  omega
 rw[←Finset.sum_filter,eq,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
 change ((if p=0 then (min (M i) (M j):ℕ) else (min (min (M i) (M j))
  (p.rootMultiplicity 0):ℕ)):ℝ)=_
 unfold d;split<;>rfl
set_option maxHeartbeats 270000 in
theorem initial (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
  (c:I→ℝ):fee (tie P Q M 0) c Finset.univ ≤
   ∑i,c i*(∑j,kernel P Q M i j*c j):=by
 let b:=1+∑i,M i
 have bi (i:I):M i≤b:=le_add_of_nonneg_of_le (Nat.zero_le _)
  (Finset.single_le_sum (f:=M) (fun _ _=>Nat.zero_le _) (Finset.mem_univ _))
 have eq (i:I):c i*(∑j,kernel P Q M i j*c j) =
    ∑n∈Finset.range b,c i*row (tie P Q M n) c i:=by
  rw[←Finset.mul_sum]
  apply congrArg (c i*·)
  have h (j:I):kernel P Q M i j*c j =
    ∑n∈Finset.range b,if tie P Q M n i j then c j else 0:=by
   rw[decompose P Q M i j b (bi i),Finset.sum_mul]
   simp only[ite_mul,one_mul,zero_mul]
  rw[Finset.sum_congr rfl fun j _=>h j,Finset.sum_comm]
  rfl
 rw[Finset.sum_congr rfl fun i _=>eq i,Finset.sum_comm]
 refine Finset.single_le_sum (a:=0) (s:=Finset.range b) (f:=fun n=>fee (tie P Q M n) c Finset.univ) ?_ ?_
 ·intro n _
  exact nn_fee (tie P Q M n) c (swap P Q M n) (merge P Q M n pq)
   _ (fun _ _ _ _=>Finset.mem_univ _)
 ·exact Finset.mem_range.mpr (by unfold b;omega)
end
section
variable {I:Type} [Fintype I] {P Q:I→ L[X]} {M k:I→ℕ}
theorem cover51 (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
  (mk:∀i,k i≤ M i) (x:L) (a:ℕ)
  (ke:∀i,k i=if (P i).eval 0=x*(Q i).eval 0 then a else 0):
  Cover (kernel P Q M) (fun i=>(k i:ℝ)) ((a:ℝ)^2):=by
 intro c
 apply le_trans _ (add_le_add_right (initial P Q M pq c) _)
 have sy:=@swap _ _ _ I _ P Q M 0
 have tr:=@merge _ _ _ I _ P Q M 0 pq
 let r:=tie P Q M 0
 have all:∀i∈(Finset.univ:Finset I),∀j,r i j→ j∈(Finset.univ:Finset I):=
  fun _ _ _ _=>Finset.mem_univ _
 by_cases ex:∃i,0< k i
 case neg=>
  have z(i:I):k i=0:=Nat.eq_zero_of_not_pos (fun e=>ex ⟨i,e⟩)
  simp only[z,Nat.cast_zero,mul_zero,Finset.sum_const_zero,add_zero]
  exact add_nonneg (sq_nonneg _) (nn_fee r c sy tr _ all)
 obtain ⟨i,hi⟩:=ex
 have ii:=hi.trans_le (mk i)
 rw[ke i] at hi
 split at hi
 case isFalse=>omega
 rename_i e
 have nz:(Q i).eval 0≠0:=by
  rcases pq i with n|n
  ·exact right_ne_zero_of_mul (e ▸ n)
  exact n
 have cmp (j:I):(P j).eval 0=x*(Q j).eval 0↔r i j:=by
  have pe:X^(0+1)∣P i*Q j-Q i*P j↔(P j).eval 0=x*(Q j).eval 0:=by
   rw[pow_one,X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,eval_mul,e,
    sub_eq_zero,mul_comm x ((Q i).eval 0),mul_assoc]
   exact ⟨fun h=>(mul_left_cancel₀ nz h).symm,fun h=>by rw[h]⟩
  exact ⟨fun h=>⟨ii,hi.trans_le (by simpa [ke j,h] using mk j),pe.mpr h⟩,
   fun h=>pe.mp h.2.2⟩
 have eq:(∑j,c j*(k j:ℝ))=row r c i*a:=by
  rw[row,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw[ke j]
  by_cases h:r i j
  ·simp[h,(cmp j).mpr h]
  simp[h,mt (cmp j).mp h]
 rw[eq,detach r c sy tr _ all i (Finset.mem_univ _)]
 have nonneg:=nn_fee r c sy tr _ (retained r tr sy i _ all)
 nlinarith [sq_nonneg ((a:ℝ)+row r c i)]
end
section
variable {I:Type} [Fintype I] {D:I→ I→ℝ} {p a v:I→ℝ}
theorem Cover.scaled (cov:Cover D p 1) (η:ℝ) (nz:η≠0) (t:I→ℝ):
  0≤η^2+2*η*(∑i,t i*p i)+∑i,t i*(∑j,D i j*t j):=by
 have h:=mul_nonneg (sq_nonneg η) (cov (fun i=>t i/η))
 have a₀ (i:I):(∑j,D i j*(t j/η))=(∑j,D i j*t j)/η:=by
  simp only[← mul_div_assoc,←Finset.sum_div]
 rw[show (η^2+2*η*(∑i,t i*p i)+∑i,t i*(∑j,D i j*t j))=
  η^2*(1+2*(∑i,t i/η*p i)+∑i,t i/η*(∑j,D i j*(t j/η))) by
  simp only[a₀,mul_add,Finset.mul_sum,mul_one]
  congr 2
  ·apply Finset.sum_congr rfl
   intro i _
   field_simp
  ·funext i;rw[← Finset.mul_sum];field_simp]
 exact h
theorem tangent (v:I→ℝ) (sym:∀i j,D i j=D j i)
  (ve:∀i,potential D v i=a i)
  (c r m η z:ℝ)
  (cap:∑i,v i*p i≤ m)
  (bill:∑i,(3*a i+c*p i)*v i≤r)
  (le:c≤6*η)
  (cov:∀t:I→ℝ,0≤η^2+2*η*(∑i,t i*p i)+∑i,t i*(∑j,D i j*t j)):
  6*z*∑i,a i+6*z*η*∑i,p i-3*η^2+(c-6*η)*m≤ r+3*z^2*∑i,∑j,D i j:=by
 let t:=fun i=>v i-z
 have act (i:I):(∑j,D i j*t j)=a i-z*(∑j,D i j):=by
  simp only[←ve i,potential,t,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,mul_comm z]
 have av:(∑i,v i*(∑j,D i j))=∑i,a i:=by
  simp only[Finset.mul_sum]
  rw[Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw[←ve]
  apply Finset.sum_congr rfl
  intro j _
  rw[sym i j,mul_comm]
 have cost:(∑i,(3*a i+c*p i)*v i) =
   3*(∑i,v i*a i)+c*(∑i,v i*p i):=by
  simp only[Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring
 have residual:(∑i,t i*(∑j,D i j*t j)) =
   (∑i,v i*a i)-2*z*(∑i,a i)+z^2*(∑i,∑j,D i j):=by
  have eq (i:I):(t i*(∑j,D i j*t j)) =
    v i*a i-z*a i-z*(v i*(∑j,D i j))+z^2*(∑j,D i j):=by
   rw[act];unfold t;ring
  simp only[eq,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,av]
  ring
 have hit:(∑i,t i*p i)=(∑i,v i*p i)-z*(∑i,p i):=by
  simp only[t,sub_mul,Finset.sum_sub_distrib,←Finset.mul_sum]
 have pay:=cov t
 rw[hit,residual] at pay
 rw[cost] at bill
 linarith only[pay,bill,mul_le_mul_of_nonneg_left cap (sub_nonneg.mpr le)]
end
section
variable {I:Type} {g B:L[X][X]} {d e:ℕ} {P Q:I→ L[X]} {a p k M:I→ℕ}
def Trial (g:L[X][X]) (d:ℕ) (P Q:I→ L[X]) (p:I→ℕ) (w:ℕ):Prop:=
 (∀i,p i=0)∨∃T:L[X],form g d T 1≠0∧(form g d T 1).rootMultiplicity 0≤ w ∧
  ∀i,p i=if (P i).eval 0=T.eval 0*(Q i).eval 0 then 1 else 0
namespace Trial
variable {w:ℕ}
theorem restrict (t:Trial g d P Q p w) (r:I→ Prop):
  Trial g d (fun i:Subtype r=>P i) (fun i=>Q i) (fun i=>p i) w:=by
 rcases t with h|⟨T,tn,td,eq⟩
 ·exact Or.inl fun i=>h i
 exact Or.inr ⟨T,tn,td,fun i=>eq i⟩
theorem upper [Fintype I] [Infinite L] (t:Trial g d P Q p w)
  (v:Inputs g B d e P Q a k M) (m:Measure L) (pos:∀i,0< M i)
  (h:Fac m g d) {R:ℝ} (rp:0< R)
  {u:ℝ} (un:0≤ u) {r:I→ℝ} (rn:∀i,0≤ r i)
  (ru:∀s,(Point.paths m).run (v.tag m pos) r s ≤
    m.val h.z+u+∑j,s.depth (h.points R rp j)):
  ∑i,r i*p i≤ w+u:=by
 rcases t with q|⟨T,tn,td,eq⟩
 ·simp[q];positivity
 let s:Point m:=⟨⟨ι T,ι 1,richV.pol m _,richV.pol m _,
   Or.inr (normalized m (by simp))⟩,1,one_pos⟩
 have ns:form (g.map ι) d s.pt.x s.pt.y≠0:=by
  change form (g.map ι) d (ι T) (ι 1)≠0
  rw[← form_map];exact inj0 tn
 have q:m.val h.z+∑j,s.depth (h.points R rp j)≤(w:ℝ):=by
  apply (h.upper _ _ rp ns).trans
  change m.val (form (g.map ι) d (ι T) (ι 1))≤_
  rw[←form_map,m.pol tn];exact_mod_cast td
 apply le_trans _ ((ru s).trans (by linarith only[q]))
 apply Finset.sum_le_sum
 intro i _
 rw[mul_comm,eq]
 apply mul_le_mul_of_nonneg_right _ (rn i)
 split
 case isFalse=>simpa using (Point.paths m).nn s (v.tag m pos i)
 rename_i e
 have one:(1:ℝ)≤(M i:ℝ):=by exact_mod_cast pos i
 rw[Nat.cast_one]
 apply (Point.spec _ _ _).mpr
 refine ⟨le_rfl,one,?_⟩
 change richV m (ι T*ι (Q i)-ι 1*ι (P i)) 1
 rw[←map_mul,←map_mul,←map_sub]
 have dvd:X^1∣T*Q i-1*P i:=by
  rw[pow_one,X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,one_mul]
  exact sub_eq_zero.mpr e.symm
 simpa using atLeast m dvd
theorem covered [Fintype I] (t:Trial g d P Q p w)
  (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
  (pm:∀i,p i≤ M i) (η:ℝ) (u:I→ℝ):
  0≤η^2+2*η*(∑i,u i*p i)+∑i,u i*(∑j,kernel P Q M i j*u j):=by
 have psd:0≤∑i,u i*(∑j,kernel P Q M i j*u j):=
  (nn_fee (tie P Q M 0) u (swap P Q M 0) (merge P Q M 0 pq)
   _ (fun _ _ _ _=>Finset.mem_univ _)).trans (initial P Q M pq u)
 by_cases nz:η=0
 ·simpa [nz]
 rcases t with h|⟨T,_,_,eq⟩
 ·simpa [h] using add_nonneg (sq_nonneg η) psd
 have cv:Cover (kernel P Q M) (fun i=>(p i:ℝ)) 1:=by
  simpa using cover51 pq pm (T.eval 0) 1 eq
 exact cv.scaled η nz u
end Trial
end
section
variable {I:Type}
def Seal (g B:L[X][X]) (d e:ℕ) (P Q:I→ L[X]) (a k:I→ℕ):Prop:=
 ∀i:I,∃ B':L[X][X],B'.natDegree≤ e∧g∣B'-B∧B'.map (evalRingHom 0)=B.map (evalRingHom 0)∧(g.natDegree< d→B'.coeff e=B.coeff e) ∧
  ∀j:I,(P i*Q j-Q i*P j).eval 0=0 →
   X^(2*a j+k j)∣form B' e (P j) (Q j)
namespace Inputs
variable {I:Type} {g B:L[X][X]} {d e:ℕ}
 {P Q:I→ L[X]} {a k M:I→ℕ}
variable (v:Inputs g B d e P Q a k M) (m:Measure L) (pos:∀i,0< M i)
theorem chargedPlus (sealV:Seal g B d e P Q a k) [Infinite L] {R:ℝ} (rp:0< R)
  (mr:∀i,(M i:ℝ)≤ R) (u:Point m):
  ∃ B':L[X][X],B'.natDegree≤ e∧g∣B'-B∧B'.map (evalRingHom 0)=B.map (evalRingHom 0)∧(g.natDegree< d→ B'.coeff e=B.coeff e) ∧
   ∀h':Fac m B' e,(Point.paths m).asks (v.tag m pos)
    (fun i=>2*(a i:ℝ)+(k i:ℝ)) u (m.val h'.z) (h'.points R rp):=by
 by_cases ex:∃i,0< u.depth (v.tag m pos i)
 ·obtain ⟨i,hi⟩:=ex
  obtain ⟨B',bd,dv,se,top,all⟩:=sealV i
  refine ⟨B',bd,dv,se,top,?_⟩
  intro h' j hj
  have e:0<(v.tag m pos i).depth (v.tag m pos j):=by
   have u₀:=Point.sym u (v.tag m pos i)
   have u₁:=Point.sym u (v.tag m pos j)
   exact (lt_min (hi.trans_eq u₀) hj).trans_le ((Point.paths m).tree _ u _)
  have cap:2*(a j:ℝ)+k j≤(M j:ℝ):=by exact_mod_cast v.cap j
  apply h'.lower (v.tag m pos j) (inj0 (v.qn j)) _ rp cap (cap.trans (mr j))
  have w:=atLeast m (all j (v.meet m pos i j e))
  rw[form_map] at w
  push_cast at w
  exact w
 ·exact ⟨B,v.bd,by simp,rfl,fun _=>rfl,fun _ i hi=>(ex ⟨i,hi⟩).elim⟩
theorem chargeExtra [Infinite L] (sealV:Seal g B d e P Q a k) {R:ℝ} (rp:0< R)
  (mr:∀i,(M i:ℝ)≤ R) (bn:B.map (evalRingHom 0)≠0):
  ∃β:Fin e→ Point m,(Point.paths m).basal (v.tag m pos) (fun i=>2*(a i:ℝ)+k i) β:=by
 obtain ⟨f⟩:=fac_any m (show B≠0 by intro eq;simp[eq] at bn) v.bd
 refine ⟨f.points R rp,?_⟩
 intro u
 obtain ⟨q,qd,dv,eq,top,all⟩:=v.chargedPlus m pos sealV rp mr u
 have qn:=eq.trans_ne bn
 obtain ⟨f'⟩:=fac_any m (show q≠0 by intro en;simp[en] at qn) qd
 refine ⟨f'.points R rp,?_,(f.same f' v.bd qd bn eq u R rp).le⟩
 rw[←f'.noCost qd qn]
 exact all f'
end Inputs
variable {g B:L[X][X]} {d e:ℕ} {P Q:I→ L[X]} {a p k M:I→ℕ}
theorem Seal.restrict (v:Seal g B d e P Q a k) (t:I→ Prop):
  Seal g B d e (fun i:Subtype t=>P i) (fun i=>Q i) (fun i=>a i)
   (fun i=>k i):=by
 intro i
 obtain ⟨z,zd,zg,eq,top,ze⟩:=v i
 exact ⟨z,zd,zg,eq,top,fun j=>ze j⟩
end
namespace Inputs
variable {I:Type} [Fintype I] {g B:L[X][X]} {d e:ℕ} {P Q:I→ L[X]}
  {a p k M:I→ℕ} {w V c:ℕ}
theorem tangentPos [Infinite L] (v:Inputs g B d e P Q a k M) (pos:∀i,0< M i)
  (pm:∀i,p i≤ M i) (trial:Trial g d P Q p w)
  (ks:∀i,k i=a i+V+c*p i)
  (vert:0< V→ B.map (evalRingHom 0)≠0∧Seal g B d e P Q a k)
  (η z:ℝ) (le:(c:ℝ)≤6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2+((c:ℝ)-6*η)*((w:ℝ)+V/3)
  ≤ ((resultant g B d e).rootMultiplicity 0:ℝ)+(V:ℝ)/3*e+
   3*z^2*∑i,∑j,kernel P Q M i j:=by
 obtain ⟨m,_⟩:=measure_zero_exists L
 obtain ⟨h,r⟩:=fac_pad m v.gn v.gd
 let R:ℝ:=1+∑i,(M i:ℝ)
 have rp:0< R:=by unfold R;positivity
 have mr (i:I):(M i:ℝ)≤ R:=by
  exact le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum (f:=fun i=>(M i:ℝ))
   (fun i _=>by positivity) (Finset.mem_univ _))
 have eq:kernel P Q M =
   fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j):=by
  ext i j;exact (v.depth m pos i j).symm
 have ex (i:I):(a i:ℝ)+V/3=m.val h.z+V/3 +
   ∑j,(Point.paths m).d (v.tag m pos i) (h.points R rp j):=by
  rw[v.exacts m pos h rp mr i]
  change _=_ + ∑j,(v.tag m pos i).depth (h.points R rp j)
  ring
 have vn:0≤(V:ℝ)/3:=by positivity
 obtain ⟨l,ln,lv,lu,lc⟩:=(Point.paths m).projectPlus (F:=Fin e)
  (v.tag m pos) (fun i=>2*(a i:ℝ)+(k i:ℝ)) (fun i=>(a i:ℝ)+V/3)
  (h.points R rp) (m.val h.z+V/3)
  (fun j=>m.val (form (B.map ι) e (h.α j).x (h.α j).y))
  (add_nonneg h.nn vn) ex (v.chargeRoot m pos h r rp mr)
  (by
   intro up
   by_cases vh:0< V
   ·exact v.chargeExtra m pos (vert vh).2 rp mr (vert vh).1
   have vv:V=0:=Nat.eq_zero_of_not_pos vh
   exact v.chargeVert m pos h rp mr (by simpa [vv] using up))
 have cov:=trial.covered v.pq pm η
 rw[eq] at cov ⊢
 refine tangent (D:=fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j))
  (a:=fun i=>(a i:ℝ)+V/3) (p:=fun i=>(p i:ℝ)) l
  (fun _ _=>Point.sym _ _) lv _ _ _ _ _ (trial.upper v m pos h rp vn ln lu) ?_ le cov
 apply le_trans _ (lc.trans _)
 ·apply Finset.sum_le_sum
  intro i _
  rw[ks]
  push_cast
  exact le_of_eq (by ring)
 ·have eq:=(credit h r v.bd v.rn).2
  rw[Fintype.card_fin] at eq ⊢
  linarith only[eq]
theorem tangent51 [Infinite L] (v:Inputs g B d e P Q a k M)
  (pm:∀i,p i≤ M i) (trial:Trial g d P Q p w)
  (ks:∀i,k i=a i+V+c*p i)
  (vert:0< V→ B.map (evalRingHom 0)≠0∧Seal g B d e P Q a k)
  (η z:ℝ) (le:(c:ℝ)≤6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2+((c:ℝ)-6*η)*((w:ℝ)+V/3)
  ≤ ((resultant g B d e).rootMultiplicity 0:ℝ)+(V:ℝ)/3*e+
   3*z^2*∑i,∑j,kernel P Q M i j:=by
 let r:=fun i=>0< M i
 letI:DecidablePred r:=fun i=>Nat.decLt 0 (M i)
 have zero (i:I) (hi:¬r i):M i=0:=Nat.eq_zero_of_not_pos hi
 have sm (i:I) (hi:¬r i):(a i:ℝ)+V/3=0:=by
  have hc:=v.cap i
  rw[ks,zero i hi] at hc
  simp[show a i=0 by omega,show V=0 by omega]
 have sp (i:I) (hi:¬r i):(p i:ℝ)=0:=by
  have hc:=pm i;rw[zero i hi] at hc
  simp[show p i=0 by omega]
 have sn (i:I) (hi:¬r i):(∑j,kernel P Q M i j)=0:=by
  simp[kernel,zero i hi]
 have se (i:I):(∑j,kernel P Q M i j)=∑j:Subtype r,kernel P Q M i j:=
  trim r _ (fun j hj=>by simp[kernel,zero j hj])
 rw[trim r _ sm,trim r _ sp,trim r _ sn]
 simp only[se]
 exact (v.restrict r).tangentPos (fun i=>i.property) (fun i=>pm i) (trial.restrict r)
  (fun i=>ks i) (fun h=>⟨(vert h).1,(vert h).2.restrict r⟩) η z le
end Inputs
section
variable {I:Type} {h B:L[X][X]} {e:ℕ} {P Q:I→ L[X]}
  {a p k M:I→ℕ} {w V c u:ℕ}
def demand (a p:I→ℕ) (V c:ℕ):I→ℕ:=fun i=>a i+V+c*p i
structure Repair (h B:L[X][X]) (e:ℕ) (P Q:I→ L[X]) (a p:I→ℕ) (w V c u:ℕ):Prop where
 trial:Trial h 4 P Q p w
 hdeg:h.natDegree=4
 bdeg:B.natDegree≤ e
 rn:resultant h B 4 e ≠0
 prim:h.map (evalRingHom 0)≠0∨(u=0∧B.map (evalRingHom 0)≠0)
 extra:0< V→ u=0∧B.map (evalRingHom 0)≠0
 qn: ∀i,Q i≠0
 pq: ∀i,(P i).eval 0≠0∨(Q i).eval 0≠0
 fn: ∀i,form h 4 (P i) (Q i)≠0
 eq: ∀i,a i=(form h 4 (P i) (Q i)).rootMultiplicity 0
 raw: ∀i,X^(3*a i+V)∣form B e (P i) (Q i)
 fix:0< c → ∃ A:L[X][X],(0< V→ C X∣A)∧(C (X^u)*B+h*A).natDegree≤ e ∧
  ∀i,0< p i→ X^(3*a i+V+c)∣form (C (X^u)*B+h*A) e (P i) (Q i)
namespace Repair
variable (r:Repair h B e P Q a p w V c u)
include r
theorem deg:(C (X^u)*B).natDegree≤ e:=
 (natDegree_C_mul_le _ _).trans r.bdeg
theorem raw' (i:I):X^(3*a i+V)∣form (C (X^u)*B) e (P i) (Q i):=by
 have eq:form (C (X^u)*B) e (P i) (Q i)=X^u*form B e (P i) (Q i):=by
  simp only[form,coeff_C_mul,Finset.mul_sum,mul_assoc]
 rw[eq];exact dvd_mul_of_dvd_right (r.raw i) _
theorem same {i j:I} (meet:(P i*Q j-Q i*P j).eval 0=0):p i=p j:=by
 rcases r.trial with h0|⟨T,_,_,hp⟩
 ·rw[h0,h0]
 rw[hp,hp]
 rw[eval_sub,eval_mul,eval_mul,sub_eq_zero] at meet
 split<;>split
 ·rfl
 ·rename_i u v
  have q:(Q i).eval 0≠0:=by
   rcases r.pq i with h|h
   ·exact right_ne_zero_of_mul (u ▸ h)
   exact h
  rw[u,mul_comm (T.eval 0),mul_assoc] at meet
  exact (v (mul_left_cancel₀ q meet.symm)).elim
 ·rename_i u v
  have q:(Q j).eval 0≠0:=by
   rcases r.pq j with h|h
   ·exact right_ne_zero_of_mul (v ▸ h)
   exact h
  rw[v,←mul_assoc,mul_comm ((Q i).eval 0)] at meet
  exact (u (mul_right_cancel₀ q meet)).elim
 ·rfl
theorem patched (i:I):
  ∃ B':L[X][X],B'.natDegree≤ e∧h∣B'-C (X^u)*B ∧
   (0< V→ B'.map (evalRingHom 0)=(C (X^u)*B).map (evalRingHom 0)) ∧
   ∀j:I,(P i*Q j-Q i*P j).eval 0=0→
    X^(2*a j+demand a p V c j)∣form B' e (P j) (Q j):=by
 by_cases no:c=0∨p i=0
 ·refine ⟨_,r.deg,by simp,fun _=>rfl,?_⟩
  intro j meet
  rw[demand,←r.same meet,show c*p i=0 from mul_eq_zero.mpr no,
   show 2*a j+(a j+V+0)=3*a j+V by omega]
  exact r.raw' j
 push Not at no
 obtain ⟨A,ax,deg,pay⟩:=r.fix (Nat.pos_of_ne_zero no.1)
 refine ⟨_,deg,by simp,?_,?_⟩
 ·intro hn
  obtain ⟨z,rfl⟩:=ax hn
  simp
 intro j meet
 have pj:p j=1:=by
  rcases r.trial with h0|⟨T,_,_,hp⟩
  ·exact (no.2 (h0 i)).elim
  rw[←r.same meet,hp]
  split
  ·rfl
  rename_i neg
  exact (no.2 (by rw[hp,if_neg neg])).elim
 rw[demand,pj,mul_one,show 2*a j+(a j+V+c)=3*a j+V+c by omega]
 exact pay j (by omega)
end Repair
end
namespace Repair
variable {I:Type} {h B:L[X][X]} {e:ℕ} {P Q:I→ L[X]}
  {a p k M:I→ℕ} {w V c u:ℕ}
variable (r:Repair h B e P Q a p w V c u)
include r
theorem inputs (cap:∀i,3*a i+V+c*p i≤ M i):
  Inputs h (C (X^u)*B) 4 e P Q a (demand a p V c) M:=by
 refine ⟨r.hdeg.le,?_,r.deg,?_,?_,r.qn,r.pq,r.fn,r.eq,?_,?_⟩
 ·intro hn;have hd:=r.hdeg;simp[hn] at hd
 ·rw[resultant_C_mul_right]
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ X_ne_zero)) r.rn
 ·rcases r.prim with h|⟨z,h⟩
  ·exact Or.inl h
  ·exact Or.inr (by simpa [z])
 ·intro i
  unfold demand;have hi:=cap i;omega
 ·intro i
  obtain ⟨A,ad,dv,_,hits⟩:=r.patched i
  exact ⟨A,ad,dv,fun lt=>False.elim ((not_lt.mpr r.hdeg.ge) lt),hits⟩
theorem tariff [Fintype I] [Infinite L] (cap:∀i,3*a i+V+c*p i≤ M i) (pm:∀i,p i≤ M i)
  (η z:ℝ) (le:(c:ℝ)≤6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2+((c:ℝ)-6*η)*((w:ℝ)+V/3)
  ≤ ((resultant h B 4 e).rootMultiplicity 0:ℝ)+4*u+(V:ℝ)/3*e+
   3*z^2*∑i,∑j,kernel P Q M i j:=by
 have v:=r.inputs cap
 have fr (hv:0< V):(C (X^u)*B).map (evalRingHom 0)≠0 ∧
   Seal h (C (X^u)*B) 4 e P Q a (demand a p V c):=by
  obtain ⟨eq,bn⟩:=r.extra hv
  refine ⟨by simpa [eq] using bn,?_⟩
  intro i
  obtain ⟨A,ad,dv,se,hits⟩:=r.patched i
  exact ⟨A,ad,dv,se hv,fun lt=>False.elim ((not_lt.mpr r.hdeg.ge) lt),hits⟩
 have pay:=v.tangent51 pm r.trial (c:=c) (V:=V) (fun i=>rfl) fr η z le
 have ct:(resultant h (C (X^u)*B) 4 e).rootMultiplicity 0=
   (resultant h B 4 e).rootMultiplicity 0+4*u:=by
  rw[resultant_C_mul_right,←pow_mul,mul_comm (X^(u*4))]
  simpa [mul_comm u 4] using rootMultiplicity_mul_X_sub_C_pow (a:=(0:L)) (n:=u*4) r.rn
 rw[ct] at pay
 push_cast at pay
 exact pay
end Repair
section
variable {I A:Type} [Fintype I] {P Q:I→ L[X]} {M p:I→ℕ}
variable {s:Finset A} {r:I→ A}
theorem sum_by (rs:∀i,r i∈s) (v:I→ℝ):
  (∑i,v i)=∑l∈s,∑i,if r i=l then v i else 0:=by
 rw[Finset.sum_comm]
 exact Finset.sum_congr rfl fun i _=>by simp[rs i]
theorem palette (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
  (pos:∀i,0< M i) (rs:∀i,r i∈s)
  (same:∀i j,r i=r j↔(P i*Q j-Q i*P j).eval 0=0)
  (b:A→ℝ) (v:I→ℝ):
  0≤(∑l∈s,b l^2)+2*(∑i,v i*b (r i))+∑i,v i*(∑j,kernel P Q M i j*v j):=by
 let c:A→ℝ:=fun l=>∑i,if r i=l then v i else 0
 have act (i:I):row (tie P Q M 0) v i=c (r i):=by
  apply Finset.sum_congr rfl
  intro j _
  simp only[tie,pos,true_and,Nat.zero_add,pow_one,X_dvd_iff,coeff_zero_eq_eval_zero,
   ←same,show r j=r i↔r i=r j from eq_comm]
 have fi:fee (tie P Q M 0) v Finset.univ=∑l∈s,c l^2:=by
  simp only[fee,act]
  rw[sum_by rs]
  apply Finset.sum_congr rfl
  intro l _
  rw[sq]
  change _=(∑i,if r i=l then v i else 0)*c l
  rw[Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hy:r i=l<;>simp[hy]
 have bi:(∑i,v i*b (r i))=∑l∈s,c l*b l:=by
  rw[sum_by rs]
  apply Finset.sum_congr rfl
  intro l _
  unfold c
  rw[Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hy:r i=l<;>simp[hy]
 apply le_trans _ (add_le_add_right (initial P Q M pq v) _)
 rw[fi,bi,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
 exact Finset.sum_nonneg fun l _=>by nlinarith [sq_nonneg (b l+c l)]
end
section
variable {I:Type} [Fintype I] {D:I→ I→ℝ} {a p v:I→ℝ}
theorem hue (v:I→ℝ) (sym:∀i j,D i j=D j i)
  (ve:∀i,potential D v i=a i)
  (c r m η ζ z n:ℝ)
  (cap:∑i,v i*p i≤ m)
  (bill:∑i,(3*a i+c)*v i≤r)
  (le:c≤6*η+6*ζ)
  (lev:(c-6*ζ)*(∑i,v i*p i)≤(c-6*ζ)*(∑i,v i))
  (cov:∀t:I→ℝ,0≤(η+ζ)^2+n*ζ^2+2*(∑i,t i*(η*p i+ζ))+∑i,t i*(∑j,D i j*t j)):
  6*z*∑i,a i+6*z*η*∑i,p i+6*z*ζ*Fintype.card I-
   3*((η+ζ)^2+n*ζ^2)+(c-6*η-6*ζ)*m≤ r+3*z^2*∑i,∑j,D i j:=by
 let t:=fun i=>v i-z
 have act (i:I):(∑j,D i j*t j)=a i-z*(∑j,D i j):=by
  simp only[←ve i,potential,t,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,mul_comm z]
 have av:(∑i,v i*(∑j,D i j))=∑i,a i:=by
  simp only[Finset.mul_sum]
  rw[Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw[←ve]
  apply Finset.sum_congr rfl
  intro j _
  rw[sym i j,mul_comm]
 have cost:(∑i,(3*a i+c)*v i) =
   3*(∑i,v i*a i)+c*(∑i,v i):=by
  simp only[Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring
 have residual:(∑i,t i*(∑j,D i j*t j)) =
   (∑i,v i*a i)-2*z*(∑i,a i)+z^2*(∑i,∑j,D i j):=by
  have eq (i:I):(t i*(∑j,D i j*t j)) =
    v i*a i-z*a i-z*(v i*(∑j,D i j))+z^2*(∑j,D i j):=by
   rw[act];unfold t;ring
  simp only[eq,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,av]
  ring
 have hit:(∑i,t i*(η*p i+ζ))=
   η*(∑i,v i*p i)+ζ*(∑i,v i)-η*z*(∑i,p i)-ζ*z*(Fintype.card I:ℝ):=by
  simp only[←show (∑_i:I,(1:ℝ))=Fintype.card I by simp,Finset.mul_sum,
   ←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold t;ring
 have pay:=cov t
 rw[hit,residual] at pay
 rw[cost] at bill
 linarith only[pay,bill,lev,mul_le_mul_of_nonneg_left cap (sub_nonneg.mpr le)]
end
section
variable {I A:Type} [Fintype I] {h B:L[X][X]} {e:ℕ} {P Q:I→ L[X]}
  {a p k M:I→ℕ} {w c:ℕ}
structure Cluster (P Q:I→ L[X]) (p:I→ℕ) (n:ℕ) where
 y:I→ L
 cols:Finset L
 root:L
 c0:root∈cols
 nc:cols.card≤ n+1
 mem: ∀i,y i∈cols
 match': ∀i,p i=if y i=root then 1 else 0
 same: ∀i j,y i=y j↔(P i*Q j-Q i*P j).eval 0=0
theorem Cluster.gram {n:ℕ} (u:Cluster P Q p n)
  (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
  (pos:∀i,0< M i) (η ζ:ℝ) (v:I→ℝ):
  0≤(η+ζ)^2+(n:ℝ)*ζ^2+2*(∑i,v i*(η*p i+ζ))+∑i,v i*(∑j,kernel P Q M i j*v j):=by
 let b:=fun x=>if x=u.root then η+ζ else ζ
 have act (i:I):b (u.y i)=η*p i+ζ:=by
  simp only[u.match',b]
  split<;>simp
 have pay:=palette pq pos u.mem u.same b v
 simp only[act] at pay
 have nc:(u.cols.erase u.root).card≤ n:=by
  rw[Finset.card_erase_of_mem u.c0]
  have:=u.nc
  omega
 have ncr:((u.cols.erase u.root).card:ℝ)≤ n:=by exact_mod_cast nc
 apply pay.trans
 apply add_le_add_left
 apply add_le_add_left
 rw[←Finset.add_sum_erase _ _ u.c0]
 have b0:b u.root=η+ζ:=by simp[b]
 rw[b0]
 apply add_le_add_right
 have eq:(∑x∈u.cols.erase u.root,b x^2)=∑_x∈u.cols.erase u.root,ζ^2:=by
  exact Finset.sum_congr rfl fun x hx=>by simp[b,(Finset.mem_erase.mp hx).1]
 rw[eq,Finset.sum_const,nsmul_eq_mul]
 exact mul_le_mul_of_nonneg_right ncr (sq_nonneg _)
end
namespace Inputs
variable {I:Type} [Fintype I] {g B:L[X][X]} {d e:ℕ} {P Q:I→ L[X]}
  {a p k M:I→ℕ} {w c n:ℕ}
theorem hue51 [Infinite L] (v:Inputs g B d e P Q a k M) (pos:∀i,0< M i)
  (trial:Trial g d P Q p w) (u:Cluster P Q p n)
  (ks:∀i,k i=a i+c)
  (η ζ z:ℝ) (le:(c:ℝ)≤6*η+6*ζ)
  (exceed:(6*ζ≤(c:ℝ))∨∀i,p i=0→ a i=0):
  6*z*∑i,(a i:ℝ)+6*z*η*∑i,(p i:ℝ)+6*z*ζ*Fintype.card I-
   3*((η+ζ)^2+(n:ℝ)*ζ^2)+((c:ℝ)-6*η-6*ζ)*w≤
   ((resultant g B d e).rootMultiplicity 0:ℝ)+3*z^2*∑i,∑j,kernel P Q M i j:=by
 obtain ⟨m,_⟩:=measure_zero_exists L
 obtain ⟨h,r⟩:=fac_pad m v.gn v.gd
 let R:ℝ:=1+∑i,(M i:ℝ)
 have rp:0< R:=by unfold R;positivity
 have mr (i:I):(M i:ℝ)≤ R:=by
  exact le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum (f:=fun i=>(M i:ℝ))
   (fun i _=>by positivity) (Finset.mem_univ _))
 have eq:kernel P Q M =
   fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j):=by
  ext i j;exact (v.depth m pos i j).symm
 obtain ⟨l,ln,lv,lu,lc⟩:=(Point.paths m).projectPlus (F:=Fin e)
  (v.tag m pos) (fun i=>2*(a i:ℝ)+(k i:ℝ)) (fun i=>(a i:ℝ))
  (h.points R rp) (m.val h.z)
  (fun j=>m.val (form (B.map ι) e (h.α j).x (h.α j).y))
  h.nn (v.exacts m pos h rp mr) (v.chargeRoot m pos h r rp mr)
  (v.chargeVert m pos h rp mr)
 have ul:∑i,l i*p i≤(w:ℝ):=by
  have q:=trial.upper v m pos h rp (u:=0) le_rfl ln (by simp only[add_zero];exact lu)
  simpa using q
 have cov:=u.gram v.pq pos η ζ
 rw[eq] at cov ⊢
 refine hue (D:=fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j))
  (a:=fun i=>(a i:ℝ)) (p:=fun i=>(p i:ℝ)) l
  (fun _ _=>Point.sym _ _) lv _ _ _ _ _ _ _ ul ?_ le ?_ cov
 ·apply le_trans _ (lc.trans (credit h r v.bd v.rn).2.ge)
  apply Finset.sum_le_sum
  intro i _
  rw[ks]
  push_cast
  exact le_of_eq (by ring)
 rcases exceed with hle|hzero
 ·apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hle)
  apply Finset.sum_le_sum
  intro i _
  rw[u.match']
  split<;>simp[ln i]
 apply le_of_eq
 congr 1
 apply Finset.sum_congr rfl
 intro i _
 by_cases hit:u.y i=u.root
 ·simp[u.match',hit]
 have z:a i=0:=hzero i (by simp[u.match',hit])
 have zer:l i=0:=by
  rcases (ln i).eq_or_lt with q|q
  ·exact q.symm
  have positive:0<(Point.paths m).run (v.tag m pos) l (v.tag m pos i):=
   lt_of_lt_of_le (mul_pos ((Point.paths m).self _) q) (Finset.single_le_sum
    (f:=fun j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j)*l j)
    (fun j _=>mul_nonneg ((Point.paths m).nn _ _) (ln j)) (Finset.mem_univ _))
  simp[lv,z] at positive
 simp[zer]
end Inputs
section
variable {I:Type} {h H B:L[X][X]} {e d:ℕ} {P Q:I→ L[X]}
  {a p k M:I→ℕ} {w c u b:ℕ}
structure Wall (h B:L[X][X]) (e:ℕ) (P Q:I→ L[X]) (a:I→ℕ):Prop where
 hd:h.natDegree=4
 bd:B.natDegree≤ e
 rn:resultant h B 4 e ≠0
 qn: ∀i,Q i≠0
 pq: ∀i,(P i).eval 0≠0∨(Q i).eval 0≠0
 fn: ∀i,form h 4 (P i) (Q i)≠0
 eq: ∀i,a i=(form h 4 (P i) (Q i)).rootMultiplicity 0
def shade (a:I→ℕ) (d:ℕ):I→ℕ:=fun i=>a i-d
theorem form_Cmul51 (Q:L[X][X]) (n:ℕ) (u v t:L[X]):
  form (C t*Q) n u v=t*form Q n u v:=by
 simp only[form,coeff_C_mul,Finset.mul_sum,mul_assoc]
theorem ord_add51 {u:L[X]} (un:u≠0) (n:ℕ):
  (X^n*u).rootMultiplicity 0=u.rootMultiplicity 0+n:=by
 simpa [mul_comm u] using rootMultiplicity_mul_X_sub_C_pow (a:=(0:L)) (n:=n) un
namespace Wall
variable (v:Wall h B e P Q a)
include v
theorem hn:h≠0:=by intro he;have:=v.hd;rw[he,natDegree_zero] at this;omega
theorem reduce (fac:h=C (X^d)*H):
  Wall H B e P Q (shade a d)∧(∀i,a i=shade a d i+d) ∧
  (resultant h B 4 e).rootMultiplicity 0=(resultant H B 4 e).rootMultiplicity 0+d*e:=by
 have fn(i:I):form H 4 (P i) (Q i)≠0:=by
  have:=v.fn i
  rw[fac,form_Cmul51] at this
  exact right_ne_zero_of_mul this
 have eq(i:I):a i=(form H 4 (P i) (Q i)).rootMultiplicity 0+d:=by
  rw[v.eq,fac,form_Cmul51,ord_add51 (fn i)]
 have hn:=v.hn
 rw[fac] at hn
 have hd:=v.hd
 rw[fac,natDegree_mul (C_ne_zero.mpr (pow_ne_zero _ X_ne_zero)) (right_ne_zero_of_mul hn),
  natDegree_C,zero_add] at hd
 have rn:=v.rn
 rw[fac,resultant_C_mul_left,←pow_mul] at rn
 have nr:=right_ne_zero_of_mul rn
 refine ⟨⟨hd,v.bd,nr,v.qn,v.pq,fn,fun i=>by rw[shade,eq];omega⟩,
  fun i=>by rw[shade,eq];omega,?_⟩
 rw[fac,resultant_C_mul_left,←pow_mul,ord_add51 nr]
end Wall
end
section
variable {I:Type} {P Q:I→ L[X]} {a p:I→ℕ}
lemma multi2 (f:L[X]) (x:L) (v:f.eval x=0) (d:f.derivative.eval x=0):
  (X-C x)^2∣f:=by
 obtain ⟨P,e⟩:=dvd_iff_isRoot.mpr (show IsRoot f x from v)
 rw[e,derivative_mul] at d
 simp at d
 rw[e,pow_two]
 exact mul_dvd_mul (dvd_refl _) (dvd_iff_isRoot.mpr d)
theorem boundResidues (f:L[X]) (x:L) (fn:f≠0) (fd:f.natDegree≤5)
  (fr:(X-C x)^3∣f):
  (∃y,∀z,f.eval z=0→ z=x∨z=y) ∨
  ((∃s:Finset L,x∈s∧s.card≤3∧∀z,f.eval z=0→ z∈s) ∧
    ∀z,f.eval z=0→ z≠x→ f.derivative.eval z≠0):=by
 obtain ⟨g,e⟩:=fr
 have gn:g≠0:=right_ne_zero_of_mul (e ▸ fn)
 have gd:g.natDegree≤2:=by
  rw[e,natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) gn,
   natDegree_pow,natDegree_X_sub_C] at fd
  omega
 by_cases light:∀z,f.eval z=0→ z≠x→ f.derivative.eval z≠0
 ·right
  refine ⟨⟨insert x g.roots.toFinset,Finset.mem_insert_self _ _,?_,?_⟩,light⟩
  ·have h:=g.roots.toFinset_card_le
   have u:=g.card_roots'
   have c:=Finset.card_insert_le x g.roots.toFinset
   omega
  intro z fz
  simp[e,sub_eq_zero] at fz
  exact Finset.mem_insert.mpr (fz.imp_right fun h=>Multiset.mem_toFinset.mpr ((mem_roots gn).mpr h))
 push Not at light
 obtain ⟨y,fy,yx,yd⟩:=light
 have gdv:(X-C y)^2∣g:=by
  have cp:IsCoprime (X-C y) (X-C x):=(irreducible_X_sub_C y).coprime_iff_not_dvd.mpr
   (fun h=>yx (by simpa [IsRoot,sub_eq_zero] using dvd_iff_isRoot.mp h))
  have w:=multi2 _ _ fy yd
  rw[e] at w
  exact cp.pow.dvd_of_dvd_mul_left w
 obtain ⟨t,te⟩:=gdv
 have tn:t≠0:=right_ne_zero_of_mul (te ▸ gn)
 have td:t.natDegree=0:=by
  rw[te,natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) tn,
   natDegree_pow,natDegree_X_sub_C] at gd
  omega
 left
 refine ⟨y,?_⟩
 have u:=eq_C_of_natDegree_eq_zero td
 have nz:t.coeff 0≠0:=by intro he;exact tn (by rw[u,he,map_zero])
 intro z fz
 rw[e,te,u] at fz
 simpa [nz,sub_eq_zero] using fz
end
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
end UnitBlockDarbouxPushResidues51

section UnitBlockDarbouxPushTaylor51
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
section
variable {I:Type} [Fintype I] (P Q:I→ L[X]) (M:I→ℕ)
set_option maxHeartbeats 630000 in
theorem initial53 (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
  (c:I→ℝ):fee (tie P Q M 0) c Finset.univ+fee (tie P Q M 1) c Finset.univ ≤
   ∑i,c i*(∑j,kernel P Q M i j*c j):=by
 let b:=2+∑i,M i
 have bi (i:I):M i≤b:=le_add_of_nonneg_of_le (Nat.zero_le _)
  (Finset.single_le_sum (f:=M) (fun _ _=>Nat.zero_le _) (Finset.mem_univ _))
 have eq (i:I):c i*(∑j,kernel P Q M i j*c j) =
    ∑n∈Finset.range b,c i*row (tie P Q M n) c i:=by
  rw[←Finset.mul_sum]
  apply congrArg (c i*·)
  have h (j:I):kernel P Q M i j*c j =
    ∑n∈Finset.range b,if tie P Q M n i j then c j else 0:=by
   rw[decompose P Q M i j b (bi i),Finset.sum_mul]
   simp only[ite_mul,one_mul,zero_mul]
  rw[Finset.sum_congr rfl fun j _=>h j,Finset.sum_comm]
  rfl
 rw[Finset.sum_congr rfl fun i _=>eq i,Finset.sum_comm]
 let f:=fun n=>fee (tie P Q M n) c Finset.univ
 have h:(∑n∈({0,1}:Finset ℕ),f n) ≤ ∑n∈Finset.range b,f n:=by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  ·intro n hn
   simp only[Finset.mem_insert,Finset.mem_singleton] at hn
   apply Finset.mem_range.mpr
   unfold b
   omega
  ·intro n _ _
   exact nn_fee (tie P Q M n) c (swap P Q M n) (merge P Q M n pq)
    _ (fun _ _ _ _=>Finset.mem_univ _)
 rw[Finset.sum_pair (by decide:0≠(1:ℕ))] at h
 exact h
end
section
variable {I:Type} [Fintype I] {P Q:I→ L[X]} {M p:I→ℕ}
def shared53 (P Q:I→ L[X]) (p:I→ℕ):Prop:=
 ∀i j,p i=1→p j=1→X^2∣P i*Q j-Q i*P j
def fan54 (P Q:I→ L[X]) (p:I→ℕ) (k:ℕ):Prop:=
 ∃S:Finset L,S.card≤k∧∃l:I→L,(∀i,p i=1→l i∈S) ∧
   ∀i j,p i=1→p j=1→l i=l j→X^2∣P i*Q j-Q i*P j
theorem shared53.fan (sh:shared53 P Q p):fan54 P Q p 1:=
 ⟨{0},by simp,fun _=>0,fun _ _=>by simp,fun i j u v _=>sh i j u v⟩
theorem fan54.restrict {k:ℕ} (sh:fan54 P Q p k) (r:I→Prop):
 fan54 (fun i:Subtype r=>P i) (fun i=>Q i) (fun i=>p i) k:=by
 obtain ⟨S,h,l,u,w⟩:=sh
 exact ⟨S,h,fun i=>l i,fun i=>u i,fun i j=>w i j⟩
private theorem fanFee54 (r:I→I→Prop) [DecidableRel r] (u:I→ℝ)
  (sy:∀{i j},r i j→ r j i) (tr:∀{i j k},r i j→ r j k→ r i k)
  (p:I→ℕ) (pp:∀i,p i=0∨p i=1)
  (cp:∀i j,p i=1→ r i j→p j=1) (l:I→L)
  (gr:∀i j,p i=1→p j=1→l i=l j→ r i j)
  (a:ℝ) (s:Finset I) (cl:∀i∈s,∀j,r i j→j∈s)
  (S:Finset L) (hit:∀i∈s,p i=1→l i∈S):
  0≤(S.card:ℝ)*a^2+2*a*(∑i∈s,u i*p i)+fee r u s:=by
 induction s using Finset.strongInductionOn generalizing S with
 | _ s ih=>
 by_cases h:∃i∈s,p i=1
 case neg=>
  have e:(∑i∈s,u i*p i)=0:=Finset.sum_eq_zero fun i hi=>by
   rw[(pp i).resolve_right (fun z=>h ⟨i,hi,z⟩),Nat.cast_zero,mul_zero]
  rw[e,mul_zero,add_zero]
  exact add_nonneg (by positivity) (nn_fee r u sy tr s cl)
 obtain ⟨i,hi,ip⟩:=h
 have ii:=gr i i ip ip rfl
 have sub:s.filter (fun j=>¬r i j)⊂s:=
  ⟨Finset.filter_subset _ _,fun f=>(Finset.mem_filter.mp (f hi)).2 ii⟩
 have aux:=ih _ sub (retained r tr sy i s cl) (S.erase (l i)) (by
  intro j hj jp
  obtain ⟨hj,n⟩:=Finset.mem_filter.mp hj
  exact Finset.mem_erase.mpr ⟨fun y=>n (gr i j ip jp y.symm),hit j hj jp⟩)
 have eq:(∑j∈s.filter (r i),u j*p j)=row r u i:=by
  have e:(s.filter (r i))=Finset.univ.filter (r i):=by
   ext j
   simp only[Finset.mem_filter,Finset.mem_univ,true_and]
   exact ⟨And.right,fun v=>⟨cl i hi j v,v⟩⟩
  rw[e,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  split
  ·rename_i v
   simp[cp i j ip v]
  ·rfl
 have card:(S.card:ℝ)=((S.erase (l i)).card:ℝ)+1:=by
  exact_mod_cast (Finset.card_erase_add_one (hit i hi ip)).symm
 rw[detach r u sy tr s cl i hi,←Finset.sum_filter_add_sum_filter_not s (r i),eq,card]
 linarith only[aux,sq_nonneg (a+row r u i)]
theorem cover54 {g:L[X][X]} {d w k:ℕ} (t:Trial g d P Q p w)
  (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
  (pm:∀i,2*p i≤ M i) (sh:fan54 P Q p k) (nk:k=1∨k=5∨k=3∨k=2) (η:ℝ) (u:I→ℝ):
  0≤η^2*((k:ℝ)/(k+1))+2*η*(∑i,u i*p i)+∑i,u i*(∑j,kernel P Q M i j*u j):=by
 have eq:∃x:L,∀i,p i=1→(P i).eval 0=x*(Q i).eval 0:=by
  rcases t with h|⟨T,_,_,e⟩
  ·exact ⟨0,fun i hi=>by simp[h] at hi⟩
  exact ⟨T.eval 0,fun i hi=>by by_contra ne;simp[e,ne] at hi⟩
 obtain ⟨x,hx⟩:=eq
 have pp(i:I):p i=0∨p i=1:=by
  rcases t with h|⟨_,_,_,e⟩
  ·exact .inl (h i)
  rw[e];split <;>simp
 have cp(n:ℕ)(i j:I)(ip:p i=1)(s:tie P Q M n i j):p j=1:=by
  rcases t with h|⟨T,_,_,e⟩
  ·simp[h] at ip
  have hi:(P i).eval 0=T.eval 0*(Q i).eval 0:=by by_contra ne;simp[e,ne] at ip
  have nz:(Q i).eval 0≠0:=by
   rcases pq i with o|o
   ·exact right_ne_zero_of_mul (hi ▸ o)
   exact o
  have b:X∣P i*Q j-Q i*P j:=dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero n)) s.2.2
  rw[X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,eval_mul,hi,
    sub_eq_zero,mul_comm _ ((Q i).eval 0),mul_assoc] at b
  rw[e,if_pos (mul_left_cancel₀ nz b).symm]
 have one(a:ℝ):0≤1*a^2+2*a*(∑i,u i*p i)+fee (tie P Q M 0) u Finset.univ:=by
  have ac:=fanFee54 (tie P Q M 0) u (swap P Q M 0) (merge P Q M 0 pq) p pp (cp 0)
    (fun _=>(0:L)) (by
     intro i j ip jp _
     have:=pm i
     have:=pm j
     refine ⟨by omega,by omega,?_⟩
     rw[zero_add,pow_one,X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,eval_mul,hx i ip,hx j jp]
     ring) a Finset.univ (fun _ _ _ _=>Finset.mem_univ _) {0} (fun _ _ _=>by simp)
  simpa only [Finset.card_singleton,Nat.cast_one] using ac
 obtain ⟨S,sk,l,s,gr⟩:=sh
 have two(a:ℝ):0≤(k:ℝ)*a^2+2*a*(∑i,u i*p i)+fee (tie P Q M 1) u Finset.univ:=by
  have ac:=fanFee54 (tie P Q M 1) u (swap P Q M 1) (merge P Q M 1 pq) p pp (cp 1)
    l (by
     intro i j ip jp eq
     have:=pm i
     have:=pm j
     exact ⟨by omega,by omega,gr i j ip jp eq⟩) a Finset.univ (fun _ _ _ _=>Finset.mem_univ _) S
     (fun i _=>s i)
  linarith only[ac,mul_le_mul_of_nonneg_right (show (S.card:ℝ)≤k by exact_mod_cast sk) (sq_nonneg a)]
 have v:=initial53 P Q M pq u
 rcases nk with h|h|h|h<;>subst k<;>norm_num at two ⊢
 ·linarith only[v,one (η/2),two (η/2)]
 ·linarith only[v,one (5*η/6),two (η/6)]
 ·linarith only[v,one (3*η/4),two (η/4)]
 ·linarith only[v,one (2*η/3),two (η/3)]
end
section
variable {I:Type} {g B:L[X][X]} {d e w:ℕ} {P Q:I→ L[X]} {a p k M:I→ℕ} {W:ℝ}
def Route54 (g:L[X][X]) (d:ℕ) (P Q:I→ L[X]) (p:I→ℕ) (w:ℕ) (W:ℝ):Prop:=
 (w:ℝ)≤W∨(0≤W∧∀i,p i=1→∃T:L[X],form g d T 1≠0∧((form g d T 1).rootMultiplicity 0:ℝ)≤2*W ∧
  ∀j,p j=1→X^2∣T*Q j-P j)
theorem Route54.restrict (u:Route54 g d P Q p w W) (r:I→Prop):
 Route54 g d (fun i:Subtype r=>P i) (fun i=>Q i) (fun i=>p i) w W:=by
 rcases u with h|⟨nn,q⟩
 ·exact .inl h
 refine .inr ⟨nn,fun i hi=>?_⟩
 obtain ⟨T,h,k,e⟩:=q i hi
 exact ⟨T,h,k,fun j=>e j⟩
theorem Trial.upper54 [Fintype I] [Infinite L] (t:Trial g d P Q p w)
  (pm:∀i,2*p i≤ M i) (b:Route54 g d P Q p w W)
  (v:Inputs g B d e P Q a k M) (m:Measure L) (pos:∀i,0< M i)
  (h:Fac m g d) {R:ℝ} (rp:0< R)
  {u:ℝ} (un:0≤ u) {r:I→ℝ} (rn:∀i,0≤ r i)
  (ru:∀s,(Point.paths m).run (v.tag m pos) r s ≤
    m.val h.z+u+∑j,s.depth (h.points R rp j)):
  ∑i,r i*p i≤ W+u:=by
 rcases b with bw|⟨nn,u'⟩
 ·exact (t.upper v m pos h rp un rn ru).trans (by gcongr)
 by_cases zero:∀i,p i=0
 ·simp[zero,add_nonneg nn un]
 push Not at zero
 obtain ⟨j,nj⟩:=zero
 have pp(i:I):p i=0∨p i=1:=by
  rcases t with a|⟨_,_,_,e⟩
  ·exact .inl (a i)
  rw[e];split <;>simp
 obtain ⟨T,tn,td,eq⟩:=u' j ((pp j).resolve_left nj)
 let s:Point m:=⟨⟨ι T,ι 1,richV.pol m _,richV.pol m _,
   Or.inr (normalized m (by simp))⟩,2,by norm_num⟩
 have ns:form (g.map ι) d s.pt.x s.pt.y≠0:=by
  change form (g.map ι) d (ι T) (ι 1)≠0
  rw[← form_map];exact inj0 tn
 have q:m.val h.z+∑j,s.depth (h.points R rp j)≤2*W:=by
  apply (h.upper _ _ rp ns).trans
  change m.val (form (g.map ι) d (ι T) (ι 1))≤_
  rw[←form_map,m.pol tn];exact td
 have y:2*(∑i,r i*p i)≤(Point.paths m).run (v.tag m pos) r s:=by
  rw[Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw[mul_comm (r i),←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (rn i)
  rcases pp i with h0|h1
  ·simpa [h0] using (Point.paths m).nn s (v.tag m pos i)
  have two:(2:ℝ)≤(M i:ℝ):=by exact_mod_cast (show 2≤M i by have:=pm i;omega)
  rw[h1,Nat.cast_one,mul_one]
  apply (Point.spec _ _ _).mpr
  refine ⟨le_rfl,two,?_⟩
  change richV m (ι T*ι (Q i)-ι 1*ι (P i)) 2
  rw[←map_mul,←map_mul,←map_sub,one_mul]
  simpa using atLeast m (eq i h1)
 linarith only[y,ru s,q,un]
end
section
variable {I:Type} [Fintype I] {D:I→ I→ℝ} {p a v:I→ℝ}
theorem tangent54 (v:I→ℝ) (sym:∀i j,D i j=D j i)
  (ve:∀i,potential D v i=a i)
  (c r m η z ρ:ℝ)
  (cap:∑i,v i*p i≤ m)
  (bill:∑i,(3*a i+c*p i)*v i≤r)
  (le:c≤6*η)
  (cov:∀t:I→ℝ,0≤η^2*ρ+2*η*(∑i,t i*p i)+∑i,t i*(∑j,D i j*t j)):
  6*z*∑i,a i+6*z*η*∑i,p i-3*η^2*ρ+(c-6*η)*m≤ r+3*z^2*∑i,∑j,D i j:=by
 let t:=fun i=>v i-z
 have act (i:I):(∑j,D i j*t j)=a i-z*(∑j,D i j):=by
  simp only[←ve i,potential,t,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,mul_comm z]
 have av:(∑i,v i*(∑j,D i j))=∑i,a i:=by
  simp only[Finset.mul_sum]
  rw[Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw[←ve]
  apply Finset.sum_congr rfl
  intro j _
  rw[sym i j,mul_comm]
 have cost:(∑i,(3*a i+c*p i)*v i) =
   3*(∑i,v i*a i)+c*(∑i,v i*p i):=by
  simp only[Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring
 have residual:(∑i,t i*(∑j,D i j*t j)) =
   (∑i,v i*a i)-2*z*(∑i,a i)+z^2*(∑i,∑j,D i j):=by
  have eq (i:I):(t i*(∑j,D i j*t j)) =
    v i*a i-z*a i-z*(v i*(∑j,D i j))+z^2*(∑j,D i j):=by
   rw[act];unfold t;ring
  simp only[eq,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,av]
  ring
 have hit:(∑i,t i*p i)=(∑i,v i*p i)-z*(∑i,p i):=by
  simp only[t,sub_mul,Finset.sum_sub_distrib,←Finset.mul_sum]
 have pay:=cov t
 rw[hit,residual] at pay
 rw[cost] at bill
 linarith only[pay,bill,mul_le_mul_of_nonneg_left cap (sub_nonneg.mpr le)]
end
namespace Inputs
variable {I:Type} [Fintype I] {g B:L[X][X]} {d e:ℕ} {P Q:I→ L[X]}
  {a p k M:I→ℕ} {w V c:ℕ}
theorem tangentPos54 [Infinite L] (v:Inputs g B d e P Q a k M) (pos:∀i,0< M i)
  (pm:∀i,2*p i≤ M i) {m:ℕ} {W:ℝ} (sh:fan54 P Q p m) (nk:m=1∨m=5∨m=3∨m=2) (b:Route54 g d P Q p w W) (trial:Trial g d P Q p w)
  (ks:∀i,k i=a i+V+c*p i)
  (vert:0< V→ B.map (evalRingHom 0)≠0∧Seal g B d e P Q a k)
  (η z:ℝ) (le:(c:ℝ)≤6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2*((m:ℝ)/(m+1))+((c:ℝ)-6*η)*(W+V/3)
  ≤ ((resultant g B d e).rootMultiplicity 0:ℝ)+(V:ℝ)/3*e+
   3*z^2*∑i,∑j,kernel P Q M i j:=by
 obtain ⟨m,_⟩:=measure_zero_exists L
 obtain ⟨h,r⟩:=fac_pad m v.gn v.gd
 let R:ℝ:=1+∑i,(M i:ℝ)
 have rp:0< R:=by unfold R;positivity
 have mr (i:I):(M i:ℝ)≤ R:=by
  exact le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum (f:=fun i=>(M i:ℝ))
   (fun i _=>by positivity) (Finset.mem_univ _))
 have eq:kernel P Q M =
   fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j):=by
  ext i j;exact (v.depth m pos i j).symm
 have ex (i:I):(a i:ℝ)+V/3=m.val h.z+V/3 +
   ∑j,(Point.paths m).d (v.tag m pos i) (h.points R rp j):=by
  rw[v.exacts m pos h rp mr i]
  change _=_ + ∑j,(v.tag m pos i).depth (h.points R rp j)
  ring
 have vn:0≤(V:ℝ)/3:=by positivity
 obtain ⟨l,ln,lv,lu,lc⟩:=(Point.paths m).projectPlus (F:=Fin e)
  (v.tag m pos) (fun i=>2*(a i:ℝ)+(k i:ℝ)) (fun i=>(a i:ℝ)+V/3)
  (h.points R rp) (m.val h.z+V/3)
  (fun j=>m.val (form (B.map ι) e (h.α j).x (h.α j).y))
  (add_nonneg h.nn vn) ex (v.chargeRoot m pos h r rp mr)
  (by
   intro up
   by_cases vh:0< V
   ·exact v.chargeExtra m pos (vert vh).2 rp mr (vert vh).1
   have vv:V=0:=Nat.eq_zero_of_not_pos vh
   exact v.chargeVert m pos h rp mr (by simpa [vv] using up))
 have cov:=cover54 trial v.pq pm sh nk η
 rw[eq] at cov ⊢
 refine tangent54 (D:=fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j))
  (a:=fun i=>(a i:ℝ)+V/3) (p:=fun i=>(p i:ℝ)) l
  (fun _ _=>Point.sym _ _) lv _ _ _ _ _ _ (trial.upper54 pm b v m pos h rp vn ln lu) ?_ le cov
 apply le_trans _ (lc.trans _)
 ·apply Finset.sum_le_sum
  intro i _
  rw[ks]
  push_cast
  exact le_of_eq (by ring)
 ·have eq:=(credit h r v.bd v.rn).2
  rw[Fintype.card_fin] at eq ⊢
  linarith only[eq]
theorem tangent545 [Infinite L] (v:Inputs g B d e P Q a k M)
  (pm:∀i,2*p i≤ M i) {m:ℕ} {W:ℝ} (sh:fan54 P Q p m) (nk:m=1∨m=5∨m=3∨m=2) (b:Route54 g d P Q p w W) (trial:Trial g d P Q p w)
  (ks:∀i,k i=a i+V+c*p i)
  (vert:0< V→ B.map (evalRingHom 0)≠0∧Seal g B d e P Q a k)
  (η z:ℝ) (le:(c:ℝ)≤6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2*((m:ℝ)/(m+1))+((c:ℝ)-6*η)*(W+V/3)
  ≤ ((resultant g B d e).rootMultiplicity 0:ℝ)+(V:ℝ)/3*e+
   3*z^2*∑i,∑j,kernel P Q M i j:=by
 let r:=fun i=>0< M i
 letI:DecidablePred r:=fun i=>Nat.decLt 0 (M i)
 have zero (i:I) (hi:¬r i):M i=0:=Nat.eq_zero_of_not_pos hi
 have sm (i:I) (hi:¬r i):(a i:ℝ)+V/3=0:=by
  have hc:=v.cap i
  rw[ks,zero i hi] at hc
  simp[show a i=0 by omega,show V=0 by omega]
 have sp (i:I) (hi:¬r i):(p i:ℝ)=0:=by
  have hc:=pm i;rw[zero i hi] at hc
  simp[show p i=0 by omega]
 have sn (i:I) (hi:¬r i):(∑j,kernel P Q M i j)=0:=by
  simp[kernel,zero i hi]
 have se (i:I):(∑j,kernel P Q M i j)=∑j:Subtype r,kernel P Q M i j:=
  trim r _ (fun j hj=>by simp[kernel,zero j hj])
 rw[trim r _ sm,trim r _ sp,trim r _ sn]
 simp only[se]
 exact (v.restrict r).tangentPos54 (fun i=>i.property) (fun i=>pm i) (sh.restrict r) nk (b.restrict r) (trial.restrict r)
  (fun i=>ks i) (fun h=>⟨(vert h).1,(vert h).2.restrict r⟩) η z le
end Inputs
namespace Repair
variable {I:Type} {h B:L[X][X]} {e:ℕ} {P Q:I→ L[X]} {a p k M:I→ℕ} {w V c u:ℕ}
variable (r:Repair h B e P Q a p w V c u)
include r
theorem tariff54 [Fintype I] [Infinite L] (cap:∀i,3*a i+V+c*p i≤ M i) (pm:∀i,2*p i≤ M i) {m:ℕ} {W:ℝ} (sh:fan54 P Q p m) (nk:m=1∨m=5∨m=3∨m=2) (b:Route54 h 4 P Q p w W)
  (η z:ℝ) (le:(c:ℝ)≤6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2*((m:ℝ)/(m+1))+((c:ℝ)-6*η)*(W+V/3)
  ≤ ((resultant h B 4 e).rootMultiplicity 0:ℝ)+4*u+(V:ℝ)/3*e+
   3*z^2*∑i,∑j,kernel P Q M i j:=by
 have v:=r.inputs cap
 have fr (hv:0< V):(C (X^u)*B).map (evalRingHom 0)≠0 ∧
   Seal h (C (X^u)*B) 4 e P Q a (demand a p V c):=by
  obtain ⟨eq,bn⟩:=r.extra hv
  refine ⟨by simpa [eq] using bn,?_⟩
  intro i
  obtain ⟨A,ad,dv,se,hits⟩:=r.patched i
  exact ⟨A,ad,dv,se hv,fun lt=>False.elim ((not_lt.mpr r.hdeg.ge) lt),hits⟩
 have pay:=v.tangent545 pm sh nk b r.trial (c:=c) (V:=V) (fun i=>rfl) fr η z le
 have ct:(resultant h (C (X^u)*B) 4 e).rootMultiplicity 0=
   (resultant h B 4 e).rootMultiplicity 0+4*u:=by
  rw[resultant_C_mul_right,←pow_mul,mul_comm (X^(u*4))]
  simpa [mul_comm u 4] using rootMultiplicity_mul_X_sub_C_pow (a:=(0:L)) (n:=u*4) r.rn
 rw[ct] at pay
 push_cast at pay
 exact pay
end Repair
section
variable {I:Type} {P Q:I→ L[X]} {a p:I→ℕ}
structure Paint (P Q:I→ L[X]) (p:I→ℕ) (H:L[X][X]) (x:L) (d:ℕ) where
 y:I→ L
 f:L[X]
 n:f≠0
 b:f.natDegree≤5
 c:(X-C x)^3∣f
 v:d=1→ f.derivative=H.map (evalRingHom 0)
 t:d≠1→ f.derivative=0
 pt: ∀i,(P i).eval 0=y i*(Q i).eval 0∧(Q i).eval 0≠0∧f.eval (y i)=0
 hit: ∀i,p i=if (P i).eval 0=x*(Q i).eval 0 then 1 else 0
namespace Paint
variable {H B:L[X][X]} {x:L} {d e:ℕ} (u:Paint P Q p H x d)
theorem agree (i:I):p i=if u.y i=x then 1 else 0:=by
 rw[u.hit,(u.pt i).1,mul_left_inj' (u.pt i).2.1]
theorem same (i j:I):u.y i=u.y j↔(P i*Q j-Q i*P j).eval 0=0:=by
 rw[eval_sub,eval_mul,eval_mul,sub_eq_zero,(u.pt i).1,(u.pt j).1,mul_assoc,
   mul_left_comm ((Q i).eval 0),mul_left_inj' (mul_ne_zero (u.pt i).2.1 (u.pt j).2.1)]
theorem unique (fd:u.f.derivative=0) (i:I):u.y i=x:=by
 obtain ⟨g,e₁⟩:=u.c
 have e:g.eval x=0:=by
  let l:=X-C x
  have ne:l^2≠0:=pow_ne_zero _ (X_sub_C_ne_zero _)
  have h:l^2*(g+l*g.derivative)=0:=by
   rw[e₁,show (X-C x)^3=l^2*l by unfold l;ring,
    mul_assoc,derivative_mul,B6407ExteriorHasse.derivative_square,derivative_mul] at fd
   simpa [l] using fd
  have g1:=(mul_eq_zero.mp h).resolve_left ne
  simpa [l] using congrArg (fun q:L[X]=>q.eval x) g1
 by_contra neq
 have dx:(X-C x)^4∣u.f:=by
  rw[e₁,show (4:ℕ)=3+1 by decide,pow_add,pow_one]
  exact mul_dvd_mul (dvd_refl _) (dvd_iff_isRoot.mpr e)
 have dy:=multi2 _ _ (u.pt i).2.2 (by rw[fd,eval_zero])
 have cp:IsCoprime (X-C x) (X-C (u.y i)):=(irreducible_X_sub_C x).coprime_iff_not_dvd.mpr
   (fun h=>Ne.symm neq (by simpa [IsRoot,sub_eq_zero] using dvd_iff_isRoot.mp h))
 have mn:=natDegree_le_of_dvd (cp.pow.mul_dvd dx dy) u.n
 rw[natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) (pow_ne_zero _ (X_sub_C_ne_zero _)),
   natDegree_pow,natDegree_pow,natDegree_X_sub_C,natDegree_X_sub_C] at mn
 have:=u.b;omega
theorem nonscalar (fd:d=1) (v:Wall H B e P Q a) (i:I) (nz:u.f.derivative.eval (u.y i)≠0):
  a i=0:=by
 rw[v.eq]
 apply rootMultiplicity_eq_zero
 have q:(Q i).eval 0≠0:=(u.pt i).2.1
 change (form H 4 (P i) (Q i)).eval 0≠0
 rw[u.v fd] at nz
 rw[←coe_evalRingHom,form_map,coe_evalRingHom,form_eval _ _ _ _ q (natDegree_map_le.trans v.hd.le),
  (u.pt i).1,mul_div_cancel_right₀ _ q]
 exact mul_ne_zero (pow_ne_zero _ q) nz
include u
theorem classes (v:Wall H B e P Q a):
  (d=1∧(Nonempty (Cluster P Q p 1)∨(Nonempty (Cluster P Q p 2)∧∀i,p i=0→ a i=0))) ∨
  (d≠1∧Nonempty (Cluster P Q p 0)∧∀i,p i=1):=by
 by_cases fd:d=1
 case neg=>
  have root:=u.unique (u.t fd)
  exact Or.inr ⟨fd,⟨⟨u.y,{x},x,by simp,by simp,by simp[root],u.agree,u.same⟩⟩,
   by simp[u.agree,root]⟩
 left
 refine ⟨fd,?_⟩
 rcases boundResidues u.f x u.n u.b u.c with ⟨y,h⟩|⟨⟨s,hs,n,sf⟩,raw⟩
 ·have card:({x,y}:Finset L).card≤1+1:=by
   have:=Finset.card_insert_le x ({y}:Finset L)
   simpa using this
  left
  refine ⟨⟨u.y,{x,y},x,by simp,card,?_,u.agree,u.same⟩⟩
  exact fun i=>by simpa using h _ (u.pt i).2.2
 right
 refine ⟨⟨⟨u.y,s,x,hs,n,fun i=>sf _ (u.pt i).2.2,u.agree,u.same⟩⟩,?_⟩
 intro i hi
 rw[u.agree] at hi
 exact u.nonscalar fd v i (raw _ (u.pt i).2.2 (by simpa using hi))
end Paint
end
section
variable {I:Type} {P Q:I→ L[X]} {a p:I→ℕ}
variable {h H:L[X][X]} {A B D:L[X]} {w d:ℕ} {x:L}
theorem walk51 (src:h=C A*X^4+C B*X^2+C D) (u v:L[X]):
  h.eval (u+v)=h.eval u+(A*v^4+B*v^2):=by
 simp only[src,eval_add,eval_mul,eval_C,eval_pow,eval_X]
 have ep:(u+v)^4=u^4+v^4:=by
  rw[show (4:ℕ)=2*2 by decide,pow_mul,add_pow_char _ _ 2,add_pow_char _ _ 2,pow_mul,pow_mul]
 rw[ep,add_pow_char _ _ 2];ring
theorem slope3 (src:h=C A*X^4+C B*X^2+C D)
  (thin:X^2∣B→¬X^4∣h.eval (C x)):
  ∃T:L[X],T.eval 0=x∧¬X^4∣h.eval T:=by
 by_cases bad:X^4∣h.eval (C x)
 case neg=>exact ⟨C x,eval_C,bad⟩
 refine ⟨C x+X,by simp,fun dvd=>thin ?_ bad⟩
 rw[walk51 src] at dvd
 have q:(X:L[X])^4∣B*X^2:=by
  exact (dvd_add_right (dvd_mul_of_dvd_right (dvd_refl _) A)).mp ((dvd_add_right bad).mp dvd)
 rw[show (4:ℕ)=2+2 by decide,pow_add] at q
 exact (mul_dvd_mul_iff_right (pow_ne_zero _ X_ne_zero)).mp q
theorem split51 (src:h=C A*X^4+C B*X^2+C D) (fac:h=C (X^d)*H):
  H=C (H.coeff 4)*X^4+C (H.coeff 2)*X^2+C (H.coeff 0):=by
 apply mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero d (X_ne_zero (R:=L))))
 have e(j:ℕ):(X:L[X])^d*H.coeff j=(C A*X^4+C B*X^2+C D).coeff j:=by
  rw[←coeff_C_mul,←fac,src]
 rw[←fac,src,mul_add,mul_add,←mul_assoc,←mul_assoc (C (X^d)) (C (H.coeff 2)),
  ←map_mul,←map_mul,←map_mul,e,e,e]
 simp[coeff_C_mul,coeff_X_pow,coeff_C]
theorem slope4 [Infinite L] (src:h=C A*X^4+C B*X^2+C D)
  (pr:h.map (evalRingHom 0)≠0) (x:L):
  ∃T:L[X],T.eval 0=x∧¬X^5∣h.eval T:=by
 by_contra! no
 have base:=no (C x) (by simp)
 have tilt (s:L):X^5∣A*(C s*X)^4+B*(C s*X)^2:=by
  have q:=no (C x+C s*X) (by simp)
  rw[walk51 src] at q
  exact (dvd_add_right base).mp q
 have one:X^5∣A*X^4+B*X^2:=by simpa using tilt 1
 obtain ⟨s,hs⟩:=Infinite.exists_notMem_finset ({0,1}:Finset L)
 simp at hs
 have n:s^4-s^2≠0:=by
  rw[show s^4-s^2=s^2*(s-1)^2 by linear_combination CharTwo.two_eq_zero (R:=L)*(s^3-s^2)]
  exact mul_ne_zero (pow_ne_zero _ hs.1) (pow_ne_zero _ (sub_ne_zero.mpr hs.2))
 have a5:X^5∣(A*C (s^4-s^2))*X^4:=by
  have d:=dvd_sub (tilt s) (dvd_mul_of_dvd_right one ((C s)^2))
  rwa [show A*(C s*X)^4+B*(C s*X)^2-C s^2*(A*X^4+B*X^2)=
   (A*C (s^4-s^2))*X^4 by rw[map_sub,map_pow,map_pow];ring] at d
 rw[show (5:ℕ)=1+4 by decide,pow_add,pow_one] at a5
 have an:=(mul_dvd_mul_iff_right (pow_ne_zero _ X_ne_zero)).mp a5
 rw[X_dvd_iff,coeff_zero_eq_eval_zero,eval_mul,eval_C] at an
 have a0:=(mul_eq_zero.mp an).resolve_right n
 have b3:X^3∣A*X^2+B:=by
  rw[show (5:ℕ)=3+2 by decide,pow_add,show A*X^4+B*X^2=(A*X^2+B)*X^2 by ring] at one
  exact (mul_dvd_mul_iff_right (pow_ne_zero _ X_ne_zero)).mp one
 have b0:=dvd_iff_isRoot.mp ((dvd_pow_self _ (by decide:(3:ℕ)≠0)).trans
  (by simpa using b3:(X-C 0)^3∣A*X^2+B))
 simp[IsRoot] at b0
 have c0:=dvd_iff_isRoot.mp ((dvd_pow_self _ (by decide:(5:ℕ)≠0)).trans
  (by simpa using base:(X-C 0)^5∣h.eval (C x)))
 simp[IsRoot,src,a0,b0] at c0
 apply pr
 simp[src,a0,b0,c0]
theorem makeTrial (hd:h.natDegree=4)
  (pm:∀i,p i=if (P i).eval 0=x*(Q i).eval 0 then 1 else 0)
  (input:∃T:L[X],T.eval 0=x∧¬X^(w+1)∣h.eval T):Trial h 4 P Q p w:=by
 obtain ⟨T,T₀,he⟩:=input
 have hn:h.eval T≠0:=by intro hz;exact he (hz ▸ dvd_zero _)
 have hc:(h.eval T).rootMultiplicity 0≤ w:=by
  by_contra! h
  apply he
  simpa using (le_rootMultiplicity_iff (a:=(0:L)) hn).mp h
 exact Or.inr ⟨T,by rwa [form_one _ _ _ hd.le],by rwa [form_one _ _ _ hd.le],
  fun i=>by rw[T₀,pm]⟩
end
section
variable {I:Type} [Fintype I] {h H B:L[X][X]} {e d:ℕ} {P Q:I→ L[X]}
  {a p k M:I→ℕ} {w c u b:ℕ}
def scope (h B:L[X][X]) (e:ℕ) (P Q:I→ L[X]) (a p:I→ℕ) (g:ℕ) (z:ℝ):ℝ:=
 let n:ℝ:=Fintype.card I
 let η:=z*1413/2000-3
 6*(z/n)*(∑i,(a i:ℝ))+
 6*(z/n)*η*(∑i,(p i:ℝ))+(29-3*(z*1413/2000)^2)+
 (38/3+4*z*(1-1413/2000)-2*(e:ℝ)/3)*(g:ℝ)-
 ((resultant h B 4 e).rootMultiplicity 0:ℝ)-
 3*(z/n)^2*(∑i,∑j,kernel P Q (capW a p g 1) i j)
def quotaV (h B:L[X][X]) (e:ℕ) (P Q:I→ L[X]) (a:I→ℕ):Prop:=
 ∀x:L,∃A:L[X][X],(B+h*A).natDegree≤ e ∧
   ∀i,(P i).eval 0=x*(Q i).eval 0→ X^(3*a i+1)∣form (B+h*A) e (P i) (Q i)
theorem hueWall (v:Wall h B e P Q a)
  (fac:h=C (X^d)*H) (pr:H.map (evalRingHom 0)≠0)
  (fixed:quotaV h B e P Q a)
  (unit:∀i,(Q i).eval 0≠0) (lo:0< d) (hi:c≤3*d+1):
  Inputs H B 4 e P Q (shade a d) (fun i=>shade a d i+c) (capW a p 0 1):=by
 obtain ⟨v',eq,_⟩:=v.reduce fac
 refine ⟨v'.hd.le,v'.hn,v'.bd,v'.rn,Or.inl pr,v'.qn,v'.pq,v'.fn,v'.eq,?_,?_⟩
 ·intro i
  unfold capW capV
  have:=eq i
  omega
 intro i
 let y:=(P i).eval 0/(Q i).eval 0
 obtain ⟨A,deg,pay⟩:=fixed y
 refine ⟨_,deg,by rw[add_sub_cancel_left,fac];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _,
  fun lt=>False.elim ((not_lt.mpr v'.hd.ge) lt),?_⟩
 intro j meet
 have act:(P j).eval 0=y*(Q j).eval 0:=by
  unfold y
  rw[eval_sub,eval_mul,eval_mul,sub_eq_zero] at meet
  rw[div_mul_eq_mul_div,meet,mul_div_cancel_left₀ _ (unit i)]
 apply dvd_trans _ (pay j act)
 apply pow_dvd_pow
 have:=eq j
 dsimp only
 omega
end
section
variable {I:Type} [Fintype I] [Nonempty I] [Infinite L]
  {h H B:L[X][X]} {e d:ℕ} {P Q:I→ L[X]}
  {a p k M:I→ℕ} {w c u b g:ℕ} {z:ℝ}
def debt (d:ℕ) (deep:Prop):ℝ:=
 if d=0 then 55/4 else if d=1 then 28 else if deep then 55/4*(3*(d:ℝ)-2)
 else if d=2 then 165/4 else 55/4*(3*(d:ℝ)-4)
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
section
variable {K:Type} [Field K] {g B:K[X][X]} {d e:ℕ}
theorem sylv_zero (gd:g.natDegree≤ d) (bd:B.natDegree≤ e)
  (z:resultant g B d e=0):
  ∃p q:K[X][X],p.degree< d∧q.degree< e∧g*q+B*p=0∧(p=0→ q≠0):=by
  have r:=(Matrix.exists_mulVec_eq_zero_iff (M:=sylvester g B d e)).mpr z
  obtain ⟨v,vn,ve⟩:=r
  let b:=((degreeLT.basis K[X] d).prod (degreeLT.basis K[X] e)).reindex finSumFinEquiv
  let c:=degreeLT.basis K[X] (d+e)
  obtain ⟨u,rfl⟩:=b.equivFun.surjective v
  have l:=LinearMap.toMatrix_mulVec_repr b c (sylvesterMap g B gd bd) u
  change (LinearMap.toMatrix b c _).mulVec (b.equivFun u)=c.equivFun _ at l
  dsimp[b,c] at l
  dsimp[b] at ve
  rw[toMatrix_sylvesterMap',ve] at l
  have zz:sylvesterMap g B gd bd u=0:=c.equivFun.injective (by rw[map_zero];exact l.symm)
  refine ⟨u.1.1,u.2.1,mem_degreeLT.mp u.1.2,mem_degreeLT.mp u.2.2,?_,?_⟩
  ·exact congrArg Subtype.val zz
  intro a b'
  have h:u=0:=Prod.ext (Subtype.ext a) (Subtype.ext b')
  exact vn (by rw[h,map_zero])
theorem res_rel (gn:g≠0) (gd:g.natDegree≤ d) (bd:B.natDegree≤ e)
  (top:g.natDegree=d∨B.natDegree=e∧B≠0) (cp:IsRelPrime B g):
  resultant g B d e≠0:=by
  intro z
  obtain ⟨p,q,pd,qd,h,nz⟩:=sylv_zero gd bd z
  have p0:p=0:=by
   rcases top with a|⟨a,b⟩
   ·by_contra pn
    have t:g∣p:=cp.symm.dvd_of_dvd_mul_left ⟨-q,by linear_combination h⟩
    have m:=natDegree_le_of_dvd t pn
    have n:=(natDegree_lt_iff_degree_lt pn).mpr pd
    omega
   have q0:q=0:=by
    by_contra qn
    have t:B∣q:=cp.dvd_of_dvd_mul_left ⟨-p,by linear_combination h⟩
    have m:=natDegree_le_of_dvd t qn
    have n:=(natDegree_lt_iff_degree_lt qn).mpr qd
    omega
   rw[q0,mul_zero,zero_add] at h
   exact (mul_eq_zero.mp h).resolve_left b
  rw[p0,mul_zero,add_zero] at h
  exact nz p0 ((mul_eq_zero.mp h).resolve_left gn)
end
section
variable {K:Type} [Field K] [Algebra K L] [Algebra.IsAlgebraic K L]
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
variable {g B:K[X][X]}
omit [CharP L 2] in
theorem prim_rel (cp:IsRelPrime B g) (x:L):
  (g.map μ).map (evalRingHom x)≠0∨(B.map μ).map (evalRingHom x)≠0:=by
  by_contra! h
  have div (q:K[X][X]) (z:(q.map μ).map (evalRingHom x)=0):C (minpoly K x)∣q:=by
   apply (C_dvd_iff_dvd_coeff _ _).mpr
   intro i
   apply minpoly.dvd
   have a:=congrArg (·.coeff i) z
   rw[coeff_map,coeff_map,coe_evalRingHom,coeff_zero] at a
   change ((q.coeff i).map ι).eval x=0 at a
   rw[eval_map] at a
   rw[aeval_def];exact a
  have u:=isUnit_C.mp (cp (div B h.2) (div g h.1))
  letI:Algebra.IsIntegral K L:=Algebra.IsAlgebraic.isIntegral
  exact (minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (R:=K) x)).ne' (natDegree_eq_zero_of_isUnit u)
omit [CharP L 2] [Algebra.IsAlgebraic K L] in
theorem res_lift (gn:g≠0) (cp:IsRelPrime B g)
  {d e:ℕ} (gd:(g.map μ).natDegree≤ d) (bd:(B.map μ).natDegree≤ e)
  (top:(g.map μ).natDegree=d∨(B.map μ).natDegree=e∧B.map μ≠0):
  resultant (g.map μ) (B.map μ) d e≠0:=by
  have mi:Function.Injective μ:=Polynomial.map_injective ι (ι).injective
  rw[resultant_map_map]
  apply (_root_.map_ne_zero_iff μ mi).mpr
  rw[natDegree_map_eq_of_injective mi] at gd bd
  apply res_rel gn gd bd _ cp
  rw[natDegree_map_eq_of_injective mi,natDegree_map_eq_of_injective mi] at top
  exact top.imp_right fun h=>⟨h.1,fun e=>h.2 (by rw[e,Polynomial.map_zero])⟩
end
section
local notation "F" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] F
local notation "V("y")" => eval₂RingHom ψ y
variable {K:Type} [Field K] [Algebra K L] [Algebra.IsAlgebraic K L]
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
variable {g B:K[X][X]} {w t:ℕ} {P Q:I→ L[X]}
omit [CharP L 2] in
theorem Tier.assemble (a:Tier w t (g.map μ) (B.map μ)) (gn:g≠0) (cp:IsRelPrime B (g^2))
  (qn:∀i,Q i≠0) (pq:∀i,IsCoprime (P i) (Q i))
  (pd:∀i,(P i).natDegree≤ w+(Q i).natDegree)
  (an:∀i,V(ψ (P i)/ψ (Q i)) (g.map μ)≠0)
  (sep:Function.Injective (fun i=>ψ (P i)/ψ (Q i))):
  Sheet w a.G a.J a.d a.e (g.map μ) (B.map μ) P Q:=by
  have r:IsRelPrime B g:=cp.of_dvd_right (dvd_pow_self _ (by decide))
  have n:g.map μ≠0:=fun z=>gn (Polynomial.map_injective μ (Polynomial.map_injective ι (ι).injective) (by rwa [Polynomial.map_zero]))
  have lead:a.d*w≤a.G ∨ a.e*w≤a.J:=by
   rcases a.top with dg|⟨db,_⟩
   ·left;rw[←dg];exact (weight_min _ w).trans (Sheet.cap_w a.gc)
   right;rw[←db];exact (weight_min _ w).trans (Sheet.cap_w a.bc)
  exact ⟨a.gd,lead,n,a.bd,a.gc,a.bc,a.reach,res_lift gn r a.gd a.bd a.top,
   prim_rel r,qn,fun i=>pair_good (pq i),pd,fun i=>form_nz (qn i) a.gd (an i),
   fun i j ne=>pair_nz (qn i) (qn j) (fun e=>ne (sep e))⟩
end
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
section
set_option maxHeartbeats 2100000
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
theorem frmRat (p:BiPoly L) (n:ℕ) (pn:p.natDegree≤ n) (hn:Q≠0) (ye:φ Q*y=φ P):
  φ (form p n P Q)=φ Q^n*V(y) p:=by
 have q:φ Q≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective L[X] E)).mpr hn
 rw[form_map,form_eval _ _ _ _ q ((natDegree_map_le).trans pn),←ye,mul_div_cancel_left₀ _ q,eval_map]
 rfl
include N in
theorem clear14 (hd:h.natDegree≤4) (fd:f.natDegree≤5)
  (hn:Q≠0) (ye:φ Q*y=φ P) (slope:V(y) h*d.d1 y=V(y) f):
  ∃A:L[X],φ Q^14*(V(y) h^3*d.d2 y)=φ A:=by
 let H:=form h 4 P Q
 let F:=form f 5 P Q
 refine ⟨H^2*(H*(Q*hasseDeriv 2 P+hasseDeriv 2 Q*P)+hasseDeriv 1 Q*F),?_⟩
 have der:=congrArg d.d2 ye
 rw[d.m2,N.map2,N.map1,N.map2] at der
 dsimp only[H,F]
 rw[map_mul,map_pow,map_add,map_mul,map_add,map_mul,map_mul,map_mul,frmRat h 4 hd hn ye,
  frmRat f 5 fd hn ye,←ye,←slope,←der]
 linear_combination -(φ Q^12*V(y) h^2*(V(y) h*φ (hasseDeriv 2 Q)*φ Q*y+φ (hasseDeriv 1 Q)*φ Q*V(y) h*d.d1 y))*CharTwo.two_eq_zero (R:=E)
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
section
set_option maxHeartbeats 510000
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
include N in
theorem basePay (hd:h.natDegree≤4) (fd:f.natDegree≤5) (gd:g.natDegree≤ m)
  (bd:B.natDegree≤ e) (room:2*m+14≤ e)
  (hn:Q≠0) (ye:φ Q*y=φ P) (slope:V(y) h*d.d1 y=V(y) f)
  (recov:V(y) B=V(y) g^2*(V(y) h^3*d.d2 y)) (ag:X^a∣form g m P Q):
  X^(2*a)∣form B e P Q:=by
 obtain ⟨A,u⟩:=clear14 N hd fd hn ye slope
 have act:(form g m P Q)^2∣form B e P Q:=by
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le room
  refine ⟨A*Q^j,IsFractionRing.injective _ E ?_⟩
  rw[frmRat B _ bd hn ye,map_mul,map_pow,map_mul,map_pow,frmRat g _ gd hn ye,recov,←u]
  rw[pow_add,pow_add,pow_mul]
  ring
 rw[mul_comm 2,pow_mul]
 exact dvd_trans (pow_dvd_pow_of_dvd ag 2) act
theorem hpoly {P:L[X]} {i:ℕ} (dv:X^i∣P):high i (φ P):=by
 obtain ⟨p,rfl⟩:=dv
 exact ⟨p,1,by simp,by simp⟩
theorem unpoly {P:L[X]} {i:ℕ} (u:high i (φ P)):X^i∣P:=by
 obtain ⟨a,b,bn,e⟩:=u
 rw[←map_mul] at e
 have c:IsCoprime X b:=irreducible_X.coprime_iff_not_dvd.mpr (by rw[X_dvd_iff,coeff_zero_eq_eval_zero];exact bn)
 exact c.pow_left.dvd_of_dvd_mul_left ⟨a,IsFractionRing.injective _ _ e⟩
theorem divreg {y:FractionRing L[X]} (rn:Q.eval 0≠0) {i:ℕ} (hy:high i (φ Q*y)):
  high i y:=by
 obtain ⟨a,b,bn,e⟩:=hy
 exact ⟨a,b*Q,by rw[eval_mul];exact mul_ne_zero bn rn,by rw[map_mul,mul_assoc,e]⟩
include N in
theorem regular12 (hy:high 0 y):high 0 (d.d1 y)∧high 0 (d.d2 y):=by
 have orig:=hy
 obtain ⟨p,q,qn,eq⟩:=hy
 rw[pow_zero,one_mul] at eq
 have a:=congrArg d.d1 eq
 have b:=congrArg d.d2 eq
 rw[d.m1,N.map1,N.map1] at a
 rw[d.m2,N.map2,N.map1,N.map2] at b
 have h1:high 0 (d.d1 y):=by
  apply divreg qn
  have r:φ q*d.d1 y=φ (hasseDeriv 1 p)+φ (hasseDeriv 1 q)*y:=by
   rw[←a]
   linear_combination -(φ (hasseDeriv 1 q)*y)*CharTwo.two_eq_zero (R:=E)
  rw[r]
  have h0:=high.mul (high.basic (hasseDeriv 1 q)) orig
  exact high.add (high.basic (hasseDeriv 1 p)) h0
 refine ⟨h1,divreg qn ?_⟩
 have r:φ q*d.d2 y=φ (hasseDeriv 2 p)+(φ (hasseDeriv 2 q)*y+φ (hasseDeriv 1 q)*d.d1 y):=by
  rw[←b]
  linear_combination -(φ (hasseDeriv 2 q)*y+φ (hasseDeriv 1 q)*d.d1 y)*CharTwo.two_eq_zero (R:=E)
 rw[r]
 have r1:=high.mul (high.basic (hasseDeriv 2 q)) orig
 have r2:=high.mul (high.basic (hasseDeriv 1 q)) h1
 exact high.add (high.basic (hasseDeriv 2 p)) (high.add r1 r2)
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
section
set_option maxHeartbeats 350000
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
include N in
theorem markTaylor (c:L) (u:high 1 (y+φ (C c))):
  high 3 (φ X*d.d1 y+(y+φ (C c))+φ X^2*d.d2 y):=by
  obtain ⟨p,q,qn,eq⟩:=u
  have n:φ q≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective L[X] E)).mpr
   (by intro h;rw[h,eval_zero] at qn;exact qn rfl)
  let r:=φ p/φ q
  have er:φ q*r=φ p:=mul_div_cancel₀ _ n
  have reg:high 0 r:=⟨p,q,qn,by rwa [pow_zero,one_mul]⟩
  have z:=(regular12 N reg).2
  have h:y+φ (C c)=φ X*r:=by
   apply mul_left_cancel₀ n
   rw[eq,map_mul,pow_one,mul_left_comm,er]
  have d1:=congrArg d.d1 h
  have d2:=congrArg d.d2 h
  rw[map_add,d.m1,N.map1,N.map1] at d1
  rw[map_add,d.m2,N.map2,N.map2,N.map1] at d2
  simp only[hasseDeriv_one,derivative_X,derivative_C,map_zero,map_one,one_mul,add_zero] at d1 d2
  have ax:hasseDeriv 2 (X:L[X])=0:=by ext i;rw[hasseDeriv_coeff,coeff_X];simp
  have ac:hasseDeriv 2 (C c)=0:=by ext i;rw[hasseDeriv_coeff,coeff_C];simp
  simp only[ax,ac,map_zero,add_zero,zero_mul] at d2
  rw[h,d1,d2]
  have w:=high.mul (high.axis 3) z
  rw[map_pow] at w
  convert w using 1
  linear_combination (φ X*r+φ X^2*d.d1 r)*CharTwo.two_eq_zero (R:=E)
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
end
end UnitBlockDarbouxPushTaylor51

section UnitBlockDarbouxPushFinish51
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
  actual14:e=14 → B.natDegree=14
open B6401KerD2
omit [CharP L 2] in
theorem vert_of {g B:L[X][X]} {w t:ℕ}
  (gn:g≠0) (gd:g.natDegree=0) (bd:B.natDegree≤15)
  (wl:1048575≤ w) (tu:t≤361402):Nonempty (Vert w t g B):=by
  obtain ⟨c⟩:=tier_of gn (by omega) (by omega:B.natDegree≤31) wl tu
  let e:=max 13 B.natDegree
  refine ⟨⟨c.G,c.J,e,le_max_left _ _,max_le (by decide) bd,gd,le_max_right _ _,c.ge,c.le,c.gc,c.bc,c.reach,?_,by unfold e;omega⟩⟩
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
  exact ⟨a.gd.le,Or.inl (by omega),n,a.bd,a.gc,a.bc,a.reach,res_lift gn r a.gd.le a.bd (Or.inl a.gd),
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
end
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
end
end UnitBlockDarbouxPushFinish51

section UnitDarbouxOrder53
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
 rw[←CharTwo.sub_eq_add] at hi
 apply high.chartOrder (P:=C x) (k:=1) _ hi
 have b:=blow_divisible _ _ ord
 change C (X:L[X])^3∣(g.comp (C (C x)+X)).comp (C X*X) at b
 rw[comp_assoc,add_comp,C_comp,X_comp,←map_pow] at b
 rw[order,chartApply,pow_one]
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
  rw[src,add_comp,add_comp,mul_comp,mul_comp,pow_comp,pow_comp,X_comp,C_comp,C_comp,C_comp,
   show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
  simp only[eval_add,eval_C,eval_mul,eval_pow,eval_X,map_add,map_mul,map_pow]
  ring
 rw[hh]
 have b0:=X_dvd_iff.mp bb
 intro i j hj
 have hju:j≤2:=by omega
 interval_cases j<;>simp only[coeff_add,coeff_C_mul,coeff_X_pow,coeff_C]<;>norm_num
 ·exact X_pow_dvd_iff.mp cc i hj
 ·have:i=0:=by omega
  rw[this];exact b0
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
  interval_cases j<;>simp only[coeff_add,coeff_C_mul,coeff_X_pow,coeff_C] <;>
   norm_num[CharTwo.add_self_eq_zero]
  exact X_pow_dvd_iff.mp low i (by omega)
 have yv:V(y+φ (C x)) F=V(y) g:=by
  unfold F
  simp only[coe_eval₂RingHom,eval₂_comp,eval₂_add,eval₂_C,eval₂_X]
  rw[add_comm y,←add_assoc,CharTwo.add_self_eq_zero,zero_add]
 have c:=hp.add (van53 hi o)
 unfold R at c
 rw[map_add,yv,←add_assoc,CharTwo.add_self_eq_zero,zero_add] at c
 simpa only [map_add,map_mul,map_pow,coe_eval₂RingHom,eval₂_C,eval₂_X] using c
theorem twice53 {p:L[X]} (u:X^3∣p^2):X^2∣p:=by
 by_cases pn:p=0
 ·simp[pn]
 have h:3≤(p*p).rootMultiplicity 0:=by
  rw[le_rootMultiplicity_iff (mul_ne_zero pn pn),C_0,sub_zero,←pow_two]
  exact u
 rw[rootMultiplicity_mul (mul_ne_zero pn pn)] at h
 simpa using (le_rootMultiplicity_iff (a:=0) pn).mp (show 2≤p.rootMultiplicity 0 by omega)
theorem lead53 (F:BiPoly L) (u:E) (yi:high 1 u)
  (li:high 3 (φ (F.coeff 0)+φ (F.coeff 2)*u^2))
  (fc:X^2∣F.coeff 1) (bad:¬OrdinaryOrder F 3):
  (F.coeff 2).eval 0≠0:=by
 intro z
 have dvd:X^1∣F.coeff 2:=by rw[pow_one,X_dvd_iff,coeff_zero_eq_eval_zero,z]
 have y2:=yi.pow 2
 rw[one_mul] at y2
 have h1:high 1 (φ (F.coeff 2)):=hpoly (i:=1) (P:=F.coeff 2) dvd
 have hu:=h1.mul y2
 rw[show (1:ℕ)+2=3 from rfl] at hu
 have d₀:=li.add hu
 rw[add_assoc,CharTwo.add_self_eq_zero,add_zero] at d₀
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
  rw[add_add_add_comm,CharTwo.add_self_eq_zero,zero_add,←mul_add,
    ←add_pow_char _ _ 2,add_add_add_comm,CharTwo.add_self_eq_zero,add_zero] at w
  exact w
 apply twice53
 apply unpoly
 rw[CharTwo.sub_eq_add,map_pow,map_add,map_mul,map_mul,←ye,←yf,
  show φ Q*u*φ B+φ Q*(φ B*v)=φ (Q*B)*(u+v) by rw[map_mul];ring,mul_pow]
 have hb:=((high.basic (Q*B)).pow 2).mul sq
 rw[zero_mul,zero_add] at hb
 exact hb
include N in
theorem forced53 {I:Type} {P Q:I→ L[X]} {p:I→ℕ} {y:I→ E} {h f:BiPoly L} {x:L} {a b c:L[X]}
  (src:h=C a*X^4+C b*X^2+C c)
  (exactm:¬OrdinaryOrder (f.comp (C (C x)+X)) 3∨¬OrdinaryOrder (h.comp (C (C x)+X)) 3)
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
  rw[fe,X_pow_dvd_iff]
  intro i hi
  rw[coeff_derivative,ho (i+1) 0 (by omega),zero_mul]
 have pay (i:I) (hi:p i=1):high 1 (y i+φ (C x)) ∧
   high 3 (φ (F.coeff 0)+φ (F.coeff 2)*(y i+φ (C x))^2):=by
  rw[hit] at hi
  split at hi
  case isFalse=>omega
  rename_i e
  obtain ⟨yr,ys⟩:=finiteHit (y:=y i) (P:=P i) (Q:=Q i) (c:=x) (pq i) e (ye i)
  refine ⟨ys,deduct53 (g:=f) (y:=y i) (x:=x) ys fc ?_⟩
  rw[slo]
  apply high.mul (i:=3) (j:=0)
  ·exact ordinary53 (g:=h) (y:=y i) (x:=x) ys ho
  exact (regular12 N yr).1
 intro i j hi hj
 obtain ⟨yi,li⟩:=pay i hi
 obtain ⟨_,lj⟩:=pay j hj
 have nz:=lead53 F _ yi li fc (exactm.resolve_right (fun e=> e ho))
 exact sum53 (q:=φ (C x)) (a:=F.coeff 0) (b:=F.coeff 2) (ye i) (ye j) li lj nz
set_option maxHeartbeats 410000
variable {h f:BiPoly L} {x:L} {a b c:L[X]}
private theorem fanTerm54
  (src:h=C a*X^4+C b*X^2+C c) (bb:X^2∣b) (cc:X^4∣h.eval (C x))
  (pr:h.map (evalRingHom 0)≠0) (fd:f.natDegree≤5) (hd:h.natDegree≤4):
  ∃G:BiPoly L,G.natDegree≤5∧¬X^5∣G.coeff 5 ∧
    ∀v y:E,y=φ (C x)+φ X*v→V(v) G=V(y) f+v*V(y) h:=by
 let R:=C (C x)+(X:BiPoly L)
 let F:=f.comp R
 let H:=h.comp R
 have hh:H=C a*X^4+C b*X^2+C (h.eval (C x)):=by
  unfold H R
  rw[src,add_comp,add_comp,mul_comp,mul_comp,pow_comp,pow_comp,X_comp,C_comp,C_comp,C_comp,
   show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
  simp only[eval_add,eval_C,eval_mul,eval_pow,eval_X,map_add,map_mul,map_pow]
  ring
 have hc:H.coeff 4=a:=by rw[hh];simp[coeff_C_mul,coeff_X_pow,coeff_C]
 have an:a.eval 0≠0:=by
  intro z
  have bv:b.eval 0=0:=by
   rw[←coeff_zero_eq_eval_zero];exact X_pow_dvd_iff.mp bb _ (by decide)
  have cv:(h.eval (C x)).eval 0=0:=by
   rw[←coeff_zero_eq_eval_zero];exact X_pow_dvd_iff.mp cc _ (by decide)
  simp[src,z,bv] at cv
  exact pr (by simp[src,z,bv,cv])
 have deg(g:BiPoly L):(blow (g.comp R)).natDegree≤g.natDegree:=by
  change ((g.comp R).comp (C X*X)).natDegree≤_
  have small:R.natDegree≤1:=(natDegree_add_le _ _).trans (by simp)
  rw[natDegree_comp,natDegree_C_mul X_ne_zero,natDegree_X,mul_one,natDegree_comp]
  exact (Nat.mul_le_mul_left _ small).trans_eq (mul_one _)
 refine ⟨blow F+X*blow H,(natDegree_add_le _ _).trans (max_le ((deg f).trans fd)
   (natDegree_mul_le.trans ?_)),?_,?_⟩
 ·rw[natDegree_X];have h':(blow H).natDegree≤4:=(deg h).trans hd
  omega
 ·rw[coeff_add,show (5:ℕ)=4+1 from rfl,coeff_X_mul,blow_coeff,blow_coeff,hc]
  intro z
  have v:(X:L[X])^4*X∣X^4*a:=by
   rw[←pow_succ]
   exact (dvd_add_right (dvd_mul_right _ _)).mp z
  have d:=(mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)).mp v
  exact an (by rw[←coeff_zero_eq_eval_zero];exact X_dvd_iff.mp d)
 intro v y e
 change eval₂ φ v (F.comp (C X*X)+X*H.comp (C X*X))=_
 unfold F H R
 simp only[eval₂_comp,eval₂_mul,eval₂_add,eval₂_C,eval₂_X,←e,coe_eval₂RingHom]
private theorem fanRoot54 {G T:BiPoly L} {j:ℕ} {Q R:L[X]} {v:E}
  (pr:T.map (evalRingHom 0)≠0) (td:T.natDegree≤5)
  (je:G=C (X^j)*T) (jl:j<5) (qn:Q.eval 0≠0)
  (ve:φ Q*v=φ R) (hv:high 5 (V(v) G)):
  R.eval 0/Q.eval 0∈(T.map (evalRingHom 0)).roots.toFinset:=by
 have dv:X^5∣X^j*form T 5 R Q:=by
  apply unpoly
  have eq:φ (X^j*form T 5 R Q)=φ Q^5*V(v) G:=by
   rw[map_mul,frmRat T 5 td (by intro z;apply qn;rw[z,eval_zero]) ve,je,map_mul]
   rw[show V(v) (C (X^j))=φ (X^j) from eval₂_C _ _]
   exact mul_left_comm _ _ _
  rw[eq]
  have a:=((high.basic Q).pow 5).mul hv
  simpa only [zero_mul,mul_zero,zero_add] using a
 have w: X^j*X∣X^j*form T 5 R Q:=by
  rw[←pow_succ];exact (pow_dvd_pow _ jl).trans dv
 have zm:=(mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)).mp w
 rw[X_dvd_iff,coeff_zero_eq_eval_zero,←coe_evalRingHom,form_map,coe_evalRingHom,
    form_eval _ _ _ _ qn (natDegree_map_le.trans td)] at zm
 exact Multiset.mem_toFinset.mpr ((mem_roots pr).mpr ((mul_eq_zero.mp zm).resolve_left (pow_ne_zero _ qn)))
private theorem base54 (x:L) {h:BiPoly L} {a b c:L[X]}
  (src:h=C a*X^4+C b*X^2+C c) (bb:X^2∣b) (cc:X^4∣h.eval (C x)):
  OrdinaryOrder (h.comp (C (C x)+X)) 4:=by
 have hh:h.comp (C (C x)+X)=C a*X^4+C b*X^2+C (h.eval (C x)):=by
  rw[src,add_comp,add_comp,mul_comp,mul_comp,pow_comp,pow_comp,X_comp,C_comp,C_comp,C_comp,
   show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
  simp only[eval_add,eval_C,eval_mul,eval_pow,eval_X,map_add,map_mul,map_pow]
  ring
 rw[hh]
 intro i j hj
 have hju:j≤3:=by omega
 interval_cases j<;>simp only[coeff_add,coeff_C_mul,coeff_X_pow,coeff_C]<;>norm_num
 ·exact X_pow_dvd_iff.mp cc i hj
 ·exact X_pow_dvd_iff.mp bb _ (by omega)
include N in
private theorem fanHigh54 {v y:E}
  (src:h=C a*X^4+C b*X^2+C c) (bb:X^2∣b) (cc:X^4∣h.eval (C x))
  (yv:y=φ (C x)+φ X*v) (hv:high 0 v) (slo:V(y) f=V(y) h*d.d1 y):
  high 5 (V(y) f+v*V(y) h):=by
 have hX:high 1 (φ X):=by simpa only [pow_one] using (high.axis (K:=L) 1)
 have he:high 4 (V(y) h):=by
  have hi:=high.mul hX hv
  rw[Nat.add_zero,←show y-φ (C x)=φ X*v by rw[yv,add_sub_cancel_left]] at hi
  apply high.chartOrder (P:=C x) (k:=1) _ hi
  have r:=blow_divisible _ _ (base54 x src bb cc)
  change C (X:L[X])^4∣(h.comp (C (C x)+X)).comp (C X*X) at r
  rw[comp_assoc,add_comp,C_comp,X_comp,←map_pow] at r
  rw[order,chartApply,pow_one]
  exact r
 have dy:d.d1 y=φ X*d.d1 v+v:=by
  rw[yv,map_add,d.m1,N.map1,N.map1,hasseDeriv_one,derivative_C,derivative_X,map_zero,map_one,one_mul,zero_add]
 rw[slo,dy,mul_add,add_assoc,mul_comm v,CharTwo.add_self_eq_zero,add_zero]
 have der:high 0 (d.d1 v):=(regular12 N hv).1
 have ra:=high.mul he (high.mul hX der)
 norm_num only [Nat.add_zero,show (4:ℕ)+1=5 from rfl] at ra
 exact ra
include N in
theorem slopeFan54 {I:Type} {P Q:I→ L[X]} {p:I→ℕ} {y:I→ E}
  (src:h=C a*X^4+C b*X^2+C c) (bb:X^2∣b) (cc:X^4∣h.eval (C x))
  (pr:h.map (evalRingHom 0)≠0) (fd:f.natDegree≤5) (hd:h.natDegree≤4)
  (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
  (ye:∀i,φ (Q i)*y i=φ (P i))
  (slo:∀i,V(y i) f=V(y i) h*d.d1 (y i))
  (hit:∀i,p i=if (P i).eval 0=x*(Q i).eval 0 then 1 else 0):
  fan54 P Q p 5:=by
 obtain ⟨G,gd,gg,ge⟩:=fanTerm54 src bb cc pr fd hd
 have gn:G≠0:=fun z=>gg (by rw[z,coeff_zero];exact dvd_zero _)
 obtain ⟨j,T,fac,tn⟩:=primitiveFactor gn
 have td:T.natDegree≤5:=by rw[fac,natDegree_C_mul (pow_ne_zero _ X_ne_zero)] at gd;exact gd
 have jl:j<5:=by
  by_contra! bad
  apply gg
  rw[fac,coeff_C_mul]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ bad) _
 have dec (i:I):∃R:L[X],p i=1→(Q i).eval 0≠0∧P i=C x*Q i+X*R:=by
  by_cases ip:p i=1
  case neg=>exact ⟨0,fun u=>False.elim (ip u)⟩
  have e:(P i).eval 0=x*(Q i).eval 0:=by by_contra ne;simp[hit,ne] at ip
  have qn:(Q i).eval 0≠0:=by
   rcases pq i with o|o
   ·exact right_ne_zero_of_mul (e ▸ o)
   exact o
  have dv:X∣P i-C x*Q i:=by rw[X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,eval_C,e,sub_self]
  obtain ⟨R,eq⟩:=dv
  exact ⟨R,fun _=>⟨qn,by rw[←eq];ring⟩⟩
 choose R de using dec
 refine ⟨(T.map (evalRingHom 0)).roots.toFinset,(Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans (natDegree_map_le.trans td)),fun i=>(R i).eval 0/(Q i).eval 0,?_,?_⟩
 ·intro i ip
  obtain ⟨qn,e⟩:=de i ip
  have n:φ (Q i)≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective L[X] E)).mpr
    (by intro z;apply qn;rw[z,eval_zero])
  let v:=φ (R i)/φ (Q i)
  have ve:φ (Q i)*v=φ (R i):=mul_div_cancel₀ _ n
  have hv:high 0 v:=divreg qn (by rw[ve];exact high.basic _)
  have yv:y i=φ (C x)+φ X*v:=by
   apply mul_left_cancel₀ n
   rw[ye,e,map_add,map_mul,map_mul,mul_add,←ve]
   ring
  apply fanRoot54 tn td fac jl qn ve
  rw[ge v _ yv]
  exact fanHigh54 N src bb cc yv hv (slo i)
 intro i l ip lp same
 obtain ⟨n,e⟩:=de i ip
 obtain ⟨m,a⟩:=de l lp
 have d:X∣R i*Q l-Q i*R l:=by
  rw[X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,eval_mul,sub_eq_zero,mul_comm ((Q i).eval 0)]
  exact (div_eq_div_iff n m).mp same
 rw[e,a,show (C x*Q i+X*R i)*Q l-Q i*(C x*Q l+X*R l)=X*(R i*Q l-Q i*R l) by ring,sq]
 exact mul_dvd_mul dvd_rfl d
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end UnitDarbouxOrder53

section UnitBlockDarbouxVertPrice51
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
theorem boostSq {b t:L[X]} {v:FractionRing L[X]} {r:ℕ}
  (b0:X∣b) (b1:¬ X^2∣b) (h0:high 1 v)
  (u:high r (φ b*v^2+φ t*v^4)):high (r+1) (v^4):=by
  obtain ⟨p,rfl⟩:=b0
  have pn:p.eval 0≠0:=by
   intro z
   apply b1
   rw[pow_two]
   apply mul_dvd_mul_left
   rwa [X_dvd_iff,coeff_zero_eq_eval_zero]
  have w:high (r-1) (v^2):=by
   have aux(k:ℕ)(hk:k+1≤ r):high k (v^2):=by
    induction k with
    | zero=> exact (h0.pow 2).down (by decide)
    | succ k ih=>
     by_cases small:k+1≤2
     ·exact (h0.pow 2).down small
     have v4:high (k+1+1) (φ t*v^4):=by
      rw[show v^4=(v^2)^2 by ring]
      exact ((high.basic t).mul ((ih (by omega)).pow 2)).down (by omega)
     apply divreg pn
     apply peel
     rw[←mul_assoc,←map_mul]
     have z:=(u.down hk).add v4
     rwa [add_assoc (φ _*v^2),CharTwo.add_self_eq_zero,add_zero] at z
   by_cases h:r=0
   ·exact (h0.pow 2).down (by omega)
   exact aux _ (by omega)
  by_cases h:r≤3
  ·exact (h0.pow 4).down (by omega)
  rw[show v^4=(v^2)^2 by ring]
  exact (w.pow 2).down (by omega)
theorem approxTag (k:ℕ) (u:high 0 y):
  ∃T:L[X],high k (y+φ T):=by
  obtain ⟨p,q,n,z⟩:=id u
  rw[pow_zero,one_mul] at z
  have h:IsCoprime X q:=irreducible_X.coprime_iff_not_dvd.mpr (by
   rw[X_dvd_iff,coeff_zero_eq_eval_zero];exact n)
  obtain ⟨a,b,c⟩:=h.pow_left (m:=k)
  refine ⟨b*p,?_⟩
  have e:y+φ (b*p)=φ (X^k)*φ a*y:=by
   rw[map_mul,←z,←mul_assoc,←map_mul]
   nth_rw 1 [←one_mul y]
   rw[←add_mul,←map_one (algebraMap L[X] E),←map_add]
   have g:1+b*q=X^k*a:=by
    rw[←c,add_assoc,CharTwo.add_self_eq_zero,add_zero,mul_comm]
   rw[g,map_mul]
  rw[e]
  exact (((high.axis k).mul (high.basic a)).mul u).down (by omega)
theorem binSq (v w:FractionRing L[X]):(v+w)^2=v^2+w^2:=by
  linear_combination (v*w)*CharTwo.two_eq_zero (R:=E)
theorem binQu (v w:FractionRing L[X]):(v+w)^4=v^4+w^4:=by
  rw[show (v+w)^4=((v+w)^2)^2 by ring,binSq,binSq];ring
theorem crossSum {a b c:L[X]} (src:h=C a*X^4+C b*X^2+C c) (y z:FractionRing L[X]):
  φ b*(y+z)^2+φ a*(y+z)^4=V(y) h+V(z) h:=by
  rw[binSq,binQu,src]
  simp only[map_add,map_mul,map_pow,coe_eval₂RingHom,eval₂_C,eval₂_X]
  linear_combination (-φ c)*CharTwo.two_eq_zero (R:=E)
theorem valSum {a b c:L[X]} (src:h=C a*X^4+C b*X^2+C c) {y z:FractionRing L[X]}
  (k:ℕ) (u:high k (y+z)) (s:high k (V(y) h)):high k (V(z) h):=by
  have r:=(((high.basic b).mul (u.pow 2)).down (show k≤0+k*2 by omega)).add
   (((high.basic a).mul (u.pow 4)).down (by omega))
  rw[crossSum src] at r
  have w:=s.add r
  rwa [←add_assoc,CharTwo.add_self_eq_zero,zero_add] at w
theorem scalarVal {a b c:L[X]} (src:h=C a*X^4+C b*X^2+C c) (T:L[X]):
  V(φ T) h=φ (h.eval T):=by
  rw[src]
  simp only[map_add,map_mul,map_pow,coe_eval₂RingHom,eval₂_C,eval₂_X,eval_add,eval_mul,eval_C,
   eval_X,eval_pow]
theorem valCubic {a b c:L[X]} {α:L} (src:h=C a*X^4+C b*X^2+C c)
  (b2:X^2∣b) (c4:¬X^4∣h.eval (C α)) (hit:high 1 (y+φ (C α)))
  {r:ℕ} (u:high r (V(y) h)):r≤3:=by
  by_contra fail
  have s:=(hpoly b2).mul (hit.pow 2)
  have t:=(high.basic a).mul (hit.pow 4)
  have z:=s.add t
  rw[crossSum src] at z
  have w:=(u.down (show 2+1*2≤ r by omega)).add z
  rw[←add_assoc (V(y) h),CharTwo.add_self_eq_zero (V(y) h),zero_add,scalarVal src] at w
  exact c4 (unpoly w)
theorem valPeak {I:Type} [Fintype I] {α:L} {a b c:L[X]} (src:h=C a*X^4+C b*X^2+C c)
  (b0:X∣b) (m3:X^2∣b→¬X^4∣h.eval (C α))
  (tag:I→ Prop) (val:I→ FractionRing L[X]) (k:I→ℕ)
  (hy:∀i,tag i→ high 0 (val i)∧high 1 (val i+φ (C α)))
  (ord:∀i,tag i→ high (k i) (V(val i) h)):
  ∃T:L[X],T.eval 0=α∧∀i,tag i→ high (k i+1) ((val i+φ T)^4):=by
  let s:=Finset.univ.filter tag
  by_cases sn:s.Nonempty
  ·obtain ⟨i,hi,top⟩:=Finset.exists_max_image s k sn
   have ti:tag i:=(Finset.mem_filter.mp hi).2
   obtain ⟨T,ap⟩:=approxTag (k i+1) (hy i ti).1
   have shift:high 1 (φ (T+C α)):=by
    have hit:=(ap.down (Nat.le_add_left 1 (k i))).add (hy i ti).2
    rw[map_add]
    rw[add_add_add_comm,CharTwo.add_self_eq_zero,zero_add] at hit
    exact hit
   have eq:=unpoly shift
   rw[pow_one,X_dvd_iff,coeff_zero_eq_eval_zero,eval_add,eval_C] at eq
   refine ⟨T,?_,?_⟩
   ·rw[←CharTwo.sub_eq_add] at eq
    exact sub_eq_zero.mp eq
   intro j tj
   have w:high 1 (val j+φ T):=by
    rw[map_add,add_comm] at shift
    have s:=(hy j tj).2.add shift
    rwa [←add_assoc,add_assoc (val j),CharTwo.add_self_eq_zero,add_zero] at s
   by_cases b2:X^2∣b
   ·have up:=valCubic src b2 (m3 b2) (hy j tj).2 (ord j tj)
    exact (w.pow 4).down (by omega)
   apply boostSq (t:=a) b0 b2 w
   rw[crossSum src]
   exact (ord j tj).add (valSum src _ (ap.down
    (Nat.le.step (top j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,tj⟩))))
     ((ord i ti).down (top j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,tj⟩))))
  refine ⟨C α,eval_C,fun j tj=>?_⟩
  exact (sn ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,tj⟩⟩).elim
end
section
def liftQ (A f h:BiPoly L) (c:L):=
  A*(C X*f+(X+C (C c))*h)
theorem liftQ_degree (c:L) (ad:A.natDegree≤4) (fd:f.natDegree≤5) (hd:h.natDegree≤4):
  (liftQ A f h c).natDegree≤9:=by
  have r:((X:BiPoly L)+C (C c)).natDegree≤1:=natDegree_add_le _ _ |>.trans (by simp)
  have u:(C (X:L[X])*f).natDegree≤5:=natDegree_mul_le.trans (by rw[natDegree_C];omega)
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
    rw[he,add_assoc,CharTwo.add_self_eq_zero,add_zero]
   rw[ee];exact ord.add (res.down (by omega))
  have rs:=high.mul ((high.axis (K:=L) 2).mul res) two
  have hs:=high.mul hi t
  have z:=high.mul (high.pow ord 2) (high.add hs (high.down rs (by omega)))
  rw[show s*2+(s+3)=3*s+2+1 by omega,map_pow] at z
  apply peel
  convert z using 1
  rw[liftQ,map_mul,map_add,map_mul,map_mul,map_add]
  simp only[coe_eval₂RingHom,eval₂_C,eval₂_X] at *
  rw[←slope,he]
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
  rw[show k+(3*s+2)=3*s+k+2 by omega] at z
  convert z using 1
  rw[map_add,map_mul,map_mul,map_mul,recov]
  simp only[coe_eval₂RingHom,eval₂_C]
  ring
end
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
section
section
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
  rw[frmRat h 4 hd hn ye,←map_pow] at r
  exact divreg (by rw[eval_pow];exact pow_ne_zero 4 qn) r
theorem formPay {k:ℕ} (hn:Q≠0) (ye:φ Q*y=φ P)
  (bd:B.natDegree≤ e) (hk:high k (V(y) B)):X^k∣form B e P Q:=by
  apply unpoly
  rw[frmRat B e bd hn ye]
  simpa only [zero_mul,zero_add] using ((high.basic Q).pow e).mul hk
variable {I:Type} {r:L[X]} {Vv:ℕ}
theorem verticalDegree (hd:h.natDegree≤4) (h0:h=C X*A):A.natDegree≤4:=by
  by_cases u:A=0
  ·simp[u]
  rw[h0,natDegree_mul (C_ne_zero.mpr X_ne_zero) u,natDegree_C,zero_add] at hd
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
   dsimp only[D,liftQ];rw[eq];ring
  have dx:C X*(B+h*D)=C X*B+h*(C r*liftQ H f h α):=by rw[←div];ring
  have deg:(B+h*D).natDegree≤ e:=by
   by_cases z:B+h*D=0
   ·simp[z]
   have db:=gLiftSize hd fd hh α r bd room
   rwa [←dx,natDegree_mul (C_ne_zero.mpr X_ne_zero) z,natDegree_C,zero_add] at db
  refine ⟨D,?_,deg,?_⟩
  ·intro k0
   have w:(X:L[X])∣r:=dvd_trans (dvd_pow_self _ k0.ne') rk
   exact dvd_mul_of_dvd_left (_root_.map_dvd (C:L[X]→+*L[X][X]) w) _
  intro i hit
  have qn:(Q i).eval 0≠0:=by
   intro z;rw[z,mul_zero] at hit
   exact (pair i).elim (fun h=>h hit) (fun h=>h z)
  obtain ⟨yy,hi⟩:=finiteHit (pair i) hit (ye i)
  apply formPay (hn i) (ye i) deg
  apply peel
  have u:=recoverJet N (s:=k i) α (h:=h) (A:=H) (g:=0) (by rwa [add_zero]) yy hi
   (valForm qn (hn i) (ye i) hd (kh i)) (by rw[map_zero];exact high.vanish _)
   (slo i).symm (recov i) rk
  rw[←dx,map_mul] at u
  simpa only [coe_eval₂RingHom,eval₂_C] using u
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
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
def liftRest (a T:L[X]):BiPoly L:=C a*(X+C T)^4
theorem liftRestCore {a b c T:L[X]} {α:L} (src:h=C a*X^4+C b*X^2+C c)
  (hd:h.natDegree≤4) (b0:X∣b) (h0:X∣h.eval (C α)) (te:T.eval 0=α):
  ∃A:BiPoly L,A.natDegree≤4∧h=C X*A+liftRest a T:=by
  have b1:b.eval 0=0:=by rwa [X_dvd_iff,coeff_zero_eq_eval_zero] at b0
  rw[X_dvd_iff,coeff_zero_eq_eval_zero,src] at h0
  simp only[eval_add,eval_mul,eval_C,eval_X,eval_pow,b1,zero_mul,add_zero] at h0
  have xr:c.eval 0=a.eval 0*α^4:=by
   rw[add_comm,←CharTwo.sub_eq_add] at h0;exact sub_eq_zero.mp h0
  have h1:(h-liftRest a T).map (evalRingHom 0)=0:=by
   rw[Polynomial.map_sub,src,liftRest]
   simp only[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,map_C,
    coe_evalRingHom,b1,te,xr,map_zero,zero_mul,add_zero]
   have d:((X:L[X])+C α)^4=X^4+C α^4:=by
    have two(z w:L[X]):(z+w)^2=z^2+w^2:=by
     linear_combination (z*w)*CharTwo.two_eq_zero (R:=L[X])
    rw[show (X+C α)^4=((X+C α)^2)^2 by ring,two,two];ring
   rw[d,map_mul,map_pow,mul_add,sub_self]
  have dd:C X∣h-liftRest a T:=by
   rw[C_dvd_iff_dvd_coeff]
   intro i
   rw[X_dvd_iff,coeff_zero_eq_eval_zero,←coe_evalRingHom,←coeff_map,h1,coeff_zero]
  obtain ⟨A,aa⟩:=dd
  refine ⟨A,?_,sub_eq_iff_eq_add.mp aa⟩
  by_cases n:A=0
  ·simp[n]
  have dg:(liftRest a T).natDegree≤4:=by
   unfold liftRest
   apply (natDegree_C_mul_le _ _).trans
   have hw:((X:BiPoly L)+C T).natDegree≤1:=(natDegree_add_le _ _).trans (by simp)
   rw[natDegree_pow];omega
  have vb:=(natDegree_sub_le _ _).trans (max_le hd dg)
  rwa [aa,natDegree_mul (C_ne_zero.mpr X_ne_zero) n,natDegree_C,zero_add] at vb
theorem shaveLift {D:BiPoly L} (hd:h.natDegree≤4) (bd:B.natDegree≤ e)
  (e1:(C X*B+h*D).natDegree≤ e) (rk:(C (X:L[X]))^2∣D):
  ∃D':BiPoly L,C X∣D'∧C X*B+h*D=C X*(B+h*D')∧(B+h*D').natDegree≤ e:=by
  obtain ⟨slab,rfl⟩:=rk
  have eq:C X*B+h*((C X)^2*slab)=C X*(B+h*(C X*slab)):=by ring
  refine ⟨_,dvd_mul_right _ _,eq,?_⟩
  by_cases z:B+h*(C X*slab)=0
  ·simp[z]
  rwa [eq,natDegree_mul (C_ne_zero.mpr X_ne_zero) z,natDegree_C,zero_add] at e1
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
section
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
section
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
    rw[zero,mul_zero] at hi
    exact (pair i).elim (fun h=>h hi) (fun h=>h zero)
   exact valForm qn (hn i) (ye i) hd (kh i)
  obtain ⟨T,te,peak⟩:=valPeak src b0 m3 tag y k hy ho
  obtain ⟨H,ad,eq⟩:=liftRestCore src hd b0 h0 te
  let D:=C r*liftQ H f h α
  have deg:(C X*B+h*D).natDegree≤ e:=gLiftSize hd fd ad α r bd room
  have raw (i:I) (hi:tag i):high (3*k i+Vv+2) (V(y i) (C X*B+h*D)):=by
   apply recoverJet N α eq (hy i hi).1 (hy i hi).2 (ho i hi) _ (slo i).symm (recov i) rk
   have q:=(high.basic a).mul (peak i hi)
   rw[zero_add] at q
   simpa only [liftRest,map_mul,map_add,map_pow,coe_eval₂RingHom,eval₂_X,eval₂_C] using q
  dsimp only
  by_cases ze:Vv=0
  ·rw[if_pos ze,pow_one]
   refine ⟨D,by omega,deg,fun i hi=>formPay (hn i) (ye i) deg (raw i hi)⟩
  rw[if_neg ze,pow_zero,map_one,one_mul]
  have dd:(C (X:L[X]))^2∣D:=by
   have p:(X:L[X])^2∣r:=dvd_trans (pow_dvd_pow _ (show 2≤ Vv by omega)) rk
   rw[←map_pow]
   exact dvd_mul_of_dvd_left (_root_.map_dvd (C:L[X]→+*L[X][X]) p) _
  obtain ⟨U,du,q,deg'⟩:=shaveLift hd bd deg dd
  refine ⟨U,fun _=>du,deg',?_⟩
  intro i hi
  apply formPay (hn i) (ye i) deg'
  apply peel
  have hp:=raw i hi
  rw[q,map_mul] at hp
  simpa only [coe_eval₂RingHom,eval₂_C] using hp
end
section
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
   dsimp only[q]
   rw[←mul_assoc,←pow_add,Nat.add_sub_of_le (by omega:2≤ Vv),hp]
  let D:=C q*liftQ h f h α
  have da:D.natDegree≤9:=
   (natDegree_C_mul_le _ _).trans (liftQ_degree α hd fd hd)
  have deg:(B+h*D).natDegree≤ e:=
   (natDegree_add_le _ _).trans (max_le bd (natDegree_mul_le.trans (by omega)))
  refine ⟨D,?_,deg,?_⟩
  ·intro _
   have qx:(X:L[X])∣q:=dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
   exact dvd_mul_of_dvd_left (_root_.map_dvd (C:L[X]→+*L[X][X]) qx) _
  intro i hit
  have qn:(Q i).eval 0≠0:=by
   intro z;rw[z,mul_zero] at hit
   exact (pair i).elim (fun h=>h hit) (fun h=>h z)
  obtain ⟨yy,hi⟩:=finiteHit (pair i) hit (ye i)
  apply formPay (hn i) (ye i) deg
  have hh:=valForm qn (hn i) (ye i) hd (kh i)
  have qu:high (Vv-2) (φ q):=hpoly (dvd_mul_right _ _)
  have u:=(qu.mul (hh.pow 3)).mul (markTaylor N α hi)
  rw[show Vv-2+k i*3+3=3*k i+Vv+1 by omega] at u
  convert u using 1
  dsimp only[D,liftQ]
  simp only[_root_.map_add,_root_.map_mul]
  rw[recov,←q2,map_mul,map_pow,slo]
  simp only[coe_eval₂RingHom,eval₂_C,eval₂_X]
  ring
end
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
section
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
section
variable {d:Hasse (FractionRing L[X])} (N:Native (F:=L) d)
end
section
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
 ·exact (chart_ne v.hSheet.gn w H _).2.trans v.hd
 ·rw[chart,chart,resultant_map_map]
  exact (map_ne_zero_iff (taylorEquiv x) (taylorEquiv x).injective).mpr v.rn
 ·intro i
  rw[up,dn,form_place 4 v.hc (v.sheet.pd i)]
  exact uni_ne (v.fn i) _ _
 ·intro i
  simpa only [up,dn,uni,taylor_eval,zero_add] using hit i
 intro gt
 apply (v.sheet.local_prim (some x)).resolve_left
 intro nn
 have gd:(chart w G g (some x)).natDegree=0:=
    Nat.eq_zero_of_le_zero (natDegree_map_le.trans v.sheet.gd)
 rw[eq_C_of_natDegree_eq_zero gd,Polynomial.map_C,coe_evalRingHom] at nn
 have nc:(chart w G g (some x)).coeff 0≠0:=by
   rw[← gd]
   exact leadingCoeff_ne_zero.mpr (chart_ne v.sheet.gn w G _).1
 have gv:((chart w G g (some x)).coeff 0).eval 0=0:=(rootMultiplicity_pos nc).mp gt
 exact nn (by rw[gv,C_0])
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
  ·rw[mul_comm,pow_mul]
   exact pow_dvd_pow_of_dvd (by simpa only [varG,g',map_zero,sub_zero] using pow_rootMultiplicity_dvd (g'.coeff 0) 0) _
  ·intro i
   change φ (taylor x (Q i))*Grove.move x (y i)=φ (taylor x (P i))
   rw[←move_map,←move_map,←map_mul]
   have nz:φ (Q i)≠0:=(map_ne_zero_iff φ (IsFractionRing.injective _ _)).mpr (v.sheet.qn i)
   rw[show φ (Q i)*y i=φ (P i) from mul_div_cancel₀ _ nz]
  ·intro i
   have u:=congrArg (Grove.move x) (eq i).1
   rw[map_mul,Grove.move_eval,Grove.move_eval,(move_d12 N x (y i)).1] at u
   exact u
  intro i
  have u:=congrArg (Grove.move x) (eq i).2
  rw[map_mul,map_mul,map_pow,map_pow,Grove.move_eval,Grove.move_eval,Grove.move_eval,(move_d12 N x (y i)).2,mul_assoc] at u
  have gd:g'.natDegree=0:=Nat.eq_zero_of_le_zero (natDegree_map_le.trans v.sheet.gd)
  have tz:V(Grove.move x (y i)) g'=φ (g'.coeff 0):=by
   exact (congrArg (V(Grove.move x (y i))) (eq_C_of_natDegree_eq_zero gd)).trans (eval₂_C _ _)
  unfold r
  rw[map_pow,←tz]
  exact u
end Frame
end
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
section
set_option maxHeartbeats 3500000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
end
end UnitBlockDarbouxVertPrice51

import ProximityPrize.SubmissionBinaryLower.BlockDarbouxDivide51
import ProximityPrize.SubmissionBinaryLower.FourthFactors49
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxMotionYield51
import ProximityPrize.SubmissionBinaryLower.GroupOfWeightedResultant
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxRank51
set_option autoImplicit false
section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X

theorem form_eval {R:Type} [Field R] (p:R[X]) (n:ℕ) (u v:R) (vn:v≠0)
    (pn:p.natDegree≤ n):form p n u v=v^n*p.eval (u/v):=by
  rw [eval_eq_sum_range' (by exact Nat.lt_succ_of_le pn),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have le:i≤ n:=Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [div_pow,show v^n=v^(n-i)*v^i by rw [←pow_add,Nat.sub_add_cancel le]]
  field_simp

theorem form_one {R:Type} [CommRing R] (p:R[X]) (n:ℕ) (u:R)
    (pn:p.natDegree≤ n):form p n u 1=p.eval u:=by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le pn)]
  simp [form]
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
   lead:d*w≤ G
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
  | empty=> simp only [Finset.sum_empty,reflect_zero]
  | @insert a s h ih=>
    rw [Finset.sum_insert h,reflect_add,ih,Finset.sum_insert h]

omit [CharP L 2] in
private theorem flipPow (p:L[X]) (w n:ℕ) (hp:p.natDegree≤ w):
    reflect (n*w) (p^n)=(reflect w p)^n:=by
  induction n with
  | zero=> simp [reflect_C]
  | succ n ih=>
    rw [Nat.succ_mul,pow_succ,reflect_mul _ _ (natDegree_pow_le_of_le _ hp) hp,ih,pow_succ]

variable {w G d:ℕ} {g:L[X][X]} {p q:L[X]}

omit [CharP L 2] in
theorem form_deg (cap:WeightedCap w G g) (pd:p.natDegree≤ w+q.natDegree):
    (form g d p q).natDegree≤ G+d*q.natDegree:=by
   unfold form
   apply natDegree_sum_le_of_forall_le
   intro i hi
   have le:i≤ d:=Nat.le_of_lt_succ (Finset.mem_range.mp hi)
   by_cases e:g.coeff i=0
   · simp [e]
   have b:=cap i e
   have u:=natDegree_mul_le (p:=g.coeff i) (q:=p^i)
   have v:=natDegree_mul_le (p:=g.coeff i*p^i) (q:=q^(d-i))
   rw [natDegree_pow] at u v
   rw [Nat.sub_mul] at v
   have c:=Nat.mul_le_mul_right q.natDegree le
   have a:=Nat.mul_le_mul_left i pd
   rw [mul_add] at a
   omega
omit [CharP L 2] in
theorem form_inf (d:ℕ) (cap:WeightedCap w G g) (pd:p.natDegree≤ w+q.natDegree):
    form (infinityChart w G g) d (reflect (w+q.natDegree) p) (reflect q.natDegree q)=
       reflect (G+d*q.natDegree) (form g d p q):=by
   rw [form,form,flipSum]
   apply Finset.sum_congr rfl
   intro i hi
   rw [infinity_coeff]
   by_cases e:g.coeff i=0
   · simp [e,reflect_zero]
   have b:=cap i e
   have le:i≤ d:=Nat.le_of_lt_succ (Finset.mem_range.mp hi)
   have c:=Nat.mul_le_mul_right q.natDegree le
   have balance:G+d*q.natDegree=(G-i*w)+i*(w+q.natDegree)+(d-i)*q.natDegree:=by
      rw [mul_add,Nat.sub_mul]
      omega
   have a:(g.coeff i).natDegree≤ G-i*w:=by omega
   have z:=(natDegree_mul_le (p:=g.coeff i) (q:=p^i)).trans
       (Nat.add_le_add a (natDegree_pow_le_of_le i pd))
   rw [balance,reflect_mul _ _ z (natDegree_pow_le_of_le _ le_rfl),
       reflect_mul _ _ a (natDegree_pow_le_of_le _ pd),flipPow _ _ _ pd,flipPow _ _ _ le_rfl]

omit [CharP L 2] in
theorem form_place (d:ℕ) (cap:WeightedCap w G g) (pd:p.natDegree≤ w+q.natDegree) (x:Option L):
    form (chart w G g x) d (uni (w+q.natDegree) p x) (uni q.natDegree q x)=
       uni (G+d*q.natDegree) (form g d p q) x:=by
   cases x with
   | some x=>exact (form_map (shifted x) g d p q).symm
   | none=>exact form_inf d cap pd
#print axioms form_place

end
section

omit [CharP L 2] in
theorem uni_ne {p:L[X]} (pn:p≠0) (t:ℕ) (x:Option L):uni t p x≠0:=by
   cases x
   · exact mt reflect_eq_zero_iff.mp pn
   · exact mt (taylor_eq_zero _ _).mp pn

theorem orderSome {p:L[X]} (pn:p≠0) (t:ℕ) (x:L):
    rootMultiplicity 0 (uni t p (some x))=rootMultiplicity x p:=by
   have e (m:ℕ):m≤ rootMultiplicity 0 (uni t p (some x))↔m≤ rootMultiplicity x p:=by
     rw [le_rootMultiplicity_iff (uni_ne pn _ _),le_rootMultiplicity_iff pn,C_0,sub_zero]
     exact taylor_power_dvd _ _ _
   exact le_antisymm ((e _).mp le_rfl) ((e _).mpr le_rfl)

omit [CharP L 2] in
theorem splitPlaces (V:Finset L) (f:Option L→ℕ):
    (∑x∈places V,f x)=f none+∑x∈V,f (some x):=by
   rw [places,Finset.sum_insert (by simp),Finset.sum_image
      (show Function.Injective (some:L→ Option L) from fun _ _ h=>Option.some.inj h).injOn]

omit [CharP L 2] in
theorem sumRoot [IsAlgClosed L] (V:Finset L) (p:L[X]) (inc:p.roots.toFinset⊆V):
    (∑x∈V,rootMultiplicity x p)=p.natDegree:=by
   simp_rw [←count_roots]
   rw [←Finset.sum_subset inc]
   · rw [Multiset.toFinset_sum_count_eq,(IsAlgClosed.splits p).natDegree_eq_card_roots]
   · intro x _ hx
     exact Multiset.count_eq_zero.mpr (fun hm=>hx (Multiset.mem_toFinset.mpr hm))

theorem sumUni [IsAlgClosed L] (V:Finset L) {p:L[X]} {t:ℕ} (pn:p≠0)
    (pd:p.natDegree≤ t) (inc:p.roots.toFinset⊆V):
    (∑x∈places V,rootMultiplicity 0 (uni t p x))=t:=by
   rw [splitPlaces,uni,reflection_order _ _ pn pd]
   simp_rw [orderSome pn]
   rw [sumRoot V p inc,Nat.sub_add_cancel pd]

theorem boundUni [IsAlgClosed L] (V:Finset L) {p:L[X]} {t:ℕ} (pn:p≠0)
    (pd:p.natDegree≤ t):(∑x∈places V,rootMultiplicity 0 (uni t p x))≤ t:=by
   apply le_trans _ (sumUni (V∪p.roots.toFinset) pn pd Finset.subset_union_right).le
   apply Finset.sum_le_sum_of_subset
   exact Finset.insert_subset_insert _ (Finset.image_mono _ Finset.subset_union_left)

end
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
omit [CharP L 2] in
theorem coeChart (g:L[X][X]) (w G:ℕ) (x:Option L) (i:ℕ):
    (chart w G g x).coeff i=uni (G-i*w) (g.coeff i) x:=by
   cases x
   · exact infinity_coeff _ _ _ _
   · rw [chart,coeff_map];rfl

omit [CharP L 2] in
theorem chart_ne {g:L[X][X]} (gn:g≠0) (w G:ℕ) (x:Option L):
    chart w G g x≠0∧(chart w G g x).natDegree=g.natDegree:=by
   have e:(chart w G g x).coeff g.natDegree≠0:=by
      rw [coeChart];exact uni_ne (leadingCoeff_ne_zero.mpr gn) _ _
   refine ⟨fun h=>e (by rw [h,coeff_zero]),le_antisymm ?_ (le_natDegree_of_ne_zero e)⟩
   cases x
   · exact infinity_ordinate _ _ _
   · exact natDegree_map_le
omit [CharP L 2] in
theorem reflectedUnit {p:L[X]} (pn:p≠0):(reflect p.natDegree p).eval 0≠0:=by
   rw [←coeff_zero_eq_eval_zero,coeff_reflect,revAt_le (Nat.zero_le _),Nat.sub_zero,coeff_natDegree]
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
        rw [coeff_map,coeff_map,coeChart,uni,coe_evalRingHom,coe_evalRingHom,taylor_eval,zero_add]
      rw [t,t]
      exact h.prim x
   | none=>
      have cap {p:L[X][X]} {t:ℕ} (a:∃j:ℕ,p.coeff j≠0∧(p.coeff j).natDegree+j*w=t):
          (chart w t p none).map (evalRingHom 0)≠0:=by
        obtain ⟨j,n,e⟩:=a
        intro z
        have a:=congrArg (·.coeff j) z
        rw [coeff_map,coeChart,uni,coe_evalRingHom,coeff_zero,show t-j*w=(p.coeff j).natDegree by omega] at a
        exact reflectedUnit n a
      exact h.reach.imp cap cap

omit [CharP L 2] in
theorem local_pair (x:Option L) (i:I):
    (up w P Q x i).eval 0≠0∨(dn Q x i).eval 0≠0:=by
   cases x with
   | none=>exact Or.inr (reflectedUnit (h.qn i))
   | some x=>
     rw [up,dn,uni,uni,taylor_eval,taylor_eval,zero_add]
     exact h.pq i x
#print axioms local_prim
end Sheet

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
   | some x=>simp only [uni,map_sub,taylor_mul]
   | none=>
      rw [uni,uni,uni,uni,uni,reflect_sub,reflect_mul _ _ pd le_rfl]
      rw [show w+q.natDegree+s.natDegree=q.natDegree+(w+s.natDegree) by omega,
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
theorem lower:d*w≤ G:=h.lead

omit [CharP L 2] in
theorem balance:G*e+J*d=(e*G+d*J-d*e*w)+w*(d*e):=by
   have a:=Nat.mul_le_mul_right e h.lower
   rw [show d*w*e=d*e*w by ring,mul_comm G e] at a
   rw [show w*(d*e)=d*e*w by ring,Nat.sub_add_cancel (by omega)]
   ring

omit [CharP L 2] in
theorem res_deg:(resultant g B d e).natDegree≤ e*G+d*J-d*e*w:=
   natDegree_resultant_le_wdegBi _ _ _ _ _ g B (cap_w h.gc) (cap_w h.bc) h.gd h.bd
omit [CharP L 2] in
theorem res_place (x:Option L):resultant (chart w G g x) (chart w J B x) d e=
     uni (e*G+d*J-d*e*w) (resultant g B d e) x:=by
   cases x with
   | some x=>rw [chart,chart,resultant_map_map];rfl
   | none=>exact infinity_resultant _ _ _ _ _ _ _ _ h.gc h.bc h.res_deg h.balance
#print axioms res_place
end Sheet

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

namespace Sheet
variable {w G J d e:ℕ} {g B:L[X][X]} {P Q:I→ L[X]}
variable (h:Sheet w G J d e g B P Q)
variable [IsAlgClosed L]
include h
theorem sum_resultant (V:Finset L):
   (∑x∈places V,(resultant (chart w G g x) (chart w J B x) d e).rootMultiplicity 0)
     ≤ e*G+d*J-d*e*w:=by
   simp_rw [h.res_place]
   exact boundUni V h.rn h.res_deg

theorem sum_value (V:Finset L) (i:I)
    (inc:(form g d (P i) (Q i)).roots.toFinset⊆V):
    (∑x∈places V,valueG w G d g P Q x i)=G+d*(Q i).natDegree:=by
   simp_rw [valueG,up,dn,form_place d h.gc (h.pd i)]
   exact sumUni V (h.fn i) (form_deg h.gc (h.pd i)) inc

theorem sum_pair (V:Finset L) {i j:I} (n:i≠j):
   (∑x∈places V,(up w P Q x i*dn Q x j-dn Q x i*up w P Q x j).rootMultiplicity 0)
      ≤ w+(Q i).natDegree+(Q j).natDegree:=by
   simp_rw [up,dn,cross_place (h.pd i) (h.pd j)]
   exact boundUni V (h.sep i j n) (cross_deg (h.pd i) (h.pd j))
omit [CharP L 2] [IsAlgClosed L] in
theorem pair_ne (x:Option L) {i j:I} (n:i≠j):
   up w P Q x i*dn Q x j-dn Q x i*up w P Q x j≠0:=by
   rw [up,dn,dn,up,cross_place (h.pd i) (h.pd j)]
   exact uni_ne (h.sep i j n) _ _
#print axioms sum_value
#print axioms sum_pair
end Sheet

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
   · by_cases bn:B=0
     · subst B
       cases x
       · exact (infinity_ordinate _ _ _).trans h.bd
       · exact natDegree_map_le.trans h.bd
     exact (chart_ne bn w J x).2.trans_le h.bd
   · rw [h.res_place]
     exact uni_ne h.rn _ _
   intro i
   rw [up,dn,form_place d h.gc (h.pd i)]
   exact uni_ne (h.fn i) _ _
#print axioms inputs
end Sheet

end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
section
set_option autoImplicit false
set_option Elab.async false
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
  P*(hasseDeriv 1 Q)^2 - P*hasseDeriv 2 Q*Q

variable {dL:Hasse (FractionRing L[X])}

theorem ratio2_eq (N:Native (F:=L) dL) (P Q:L[X]) (qn:Q≠0):
    φ (ratio2 P Q)=(φ Q)^3*dL.d2 (φ P/φ Q):=by
  let y:=φ P/φ Q
  have n:φ Q≠0:=IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero qn)
  have e:y*φ Q=φ P:=div_mul_cancel₀ _ n
  have a:=dL.m1 y (φ Q)
  have b:=dL.m2 y (φ Q)
  rw [e] at a b
  rw [ratio2,map_sub,map_add,map_sub]
  change _=_*dL.d2 y
  simp only [map_mul,map_pow,←N.map1,←N.map2,a,b]
  rw [←e]
  ring

theorem ratio2_bound (P Q:L[X]) (nz:ratio2 P Q≠0):
    (ratio2 P Q).natDegree+2≤ P.natDegree+2*Q.natDegree:=by
  let D:=P.natDegree+2*Q.natDegree
  have two:2≤ D:=by
    by_contra! h
    have q:Q.natDegree=0:=by unfold D at h;omega
    have p:P.natDegree<2:=by unfold D at h;omega
    apply nz
    simp only [ratio2,hasseDeriv_eq_zero_of_lt_natDegree P 2 p,
      hasseDeriv_eq_zero_of_lt_natDegree Q 1 (by omega),
      hasseDeriv_eq_zero_of_lt_natDegree Q 2 (by omega)] <;> simp
  have l (P Q R:L[X]) (a b c:ℕ)
      (de:P.natDegree+Q.natDegree+R.natDegree=D) (su:a+b+c=2):
      (hasseDeriv a P*hasseDeriv b Q*hasseDeriv c R).natDegree≤ D-2:=by
    by_cases h:P.natDegree< a
    · simp [hasseDeriv_eq_zero_of_lt_natDegree P a h]
    by_cases k:Q.natDegree< b
    · simp [hasseDeriv_eq_zero_of_lt_natDegree Q b k]
    by_cases j:R.natDegree< c
    · simp [hasseDeriv_eq_zero_of_lt_natDegree R c j]
    apply natDegree_mul_le.trans
    apply (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add
      (natDegree_hasseDeriv_le P a) (natDegree_hasseDeriv_le Q b))) (natDegree_hasseDeriv_le R c)).trans
    omega
  have e:P.natDegree+Q.natDegree+Q.natDegree=D:=by unfold D;omega
  have p:=l P Q Q 2 0 0 e rfl
  have q:=l P Q Q 1 1 0 e rfl
  have r:=l P Q Q 0 1 1 e rfl
  have s:=l P Q Q 0 2 0 e rfl
  simp only [hasseDeriv_zero'] at p q r s
  have h:(ratio2 P Q).natDegree≤D-2:=by
    unfold ratio2
    rw [sq,sq,←mul_assoc (hasseDeriv 2 P),←mul_assoc P (hasseDeriv 1 Q)]
    exact (natDegree_sub_le _ _).trans (max_le
      ((natDegree_add_le _ _).trans (max_le
        ((natDegree_sub_le _ _).trans (max_le p q)) r)) s)
  unfold D at *
  omega

theorem formFrac (f:L[X][X]) (p q:L[X]) {n:ℕ} (qn:q≠0) (fd:f.natDegree≤ n):
    φ (form f n p q)=(φ q)^n*V(φ p/φ q) f:=by
  have n0:φ q≠0:=IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero qn)
  rw [form_map,form_eval _ _ _ _ n0 (natDegree_map_le.trans fd),eval_map]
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
  simp only [map_mul,map_pow,formFrac _ _ _ (v.qn i) v.gd,formFrac _ _ _ (v.qn i) v.bd,
    formFrac _ _ _ (v.qn i) hd,ratio2_eq N _ _ (v.qn i),eq i]
  ring

include v N hd eq in
theorem excess (i:I) (hc:WeightedCap w H h)
    (bj:2*G+3*H+w≤ J+2)
    (bn:form B e (P i) (Q i)≠0):
    (form B e (P i) (Q i)).natDegree+2*(G+d*(Q i).natDegree) ≤
      J+e*(Q i).natDegree+2*(form g d (P i) (Q i)).natDegree:=by
  have r:=v.cleared N hd eq i
  have nz:=mul_ne_zero bn (pow_ne_zero (2*d+15) (v.qn i))
  rw [r] at nz
  have nz':=left_ne_zero_of_mul nz
  have nz'':=left_ne_zero_of_mul nz'
  have d0:=congrArg natDegree r
  rw [natDegree_mul bn (pow_ne_zero _ (v.qn i)),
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
theorem infFix {k:Option L→ I→ℕ} (hc:WeightedCap w H h)
    (bj:2*G+3*H+w≤ J+2) (kn:∀i,k none i=0):
    fixes w G J d e g B P Q k none:=by
  intro i
  refine ⟨chart w J B none,(infinity_ordinate _ _ _).trans v.bd,by simp,fun _=>rfl,?_⟩
  intro j _
  rw [kn,add_zero,valueG,up,dn,form_place e v.bc (v.pd j),
    form_place d v.gc (v.pd j)]
  simp only [uni]
  by_cases bn:form B e (P j) (Q j)=0
  · simp [bn,reflect_eq_zero_iff.mpr (rfl:(0:L[X])=0)]
  have n:=uni_ne bn (J+e*(Q j).natDegree) none
  rw [uni] at n
  rw [←sub_zero (X:L[X]), ←C_0 (R:=L)]
  apply (le_rootMultiplicity_iff (a:=0) n).mp
  rw [reflection_order _ _ (v.fn j) (form_deg v.gc (v.pd j)),
    reflection_order _ _ bn (form_deg v.bc (v.pd j))]
  have de:=v.excess N hd eq j hc bj bn
  omega
#print axioms infFix
end Sheet
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end

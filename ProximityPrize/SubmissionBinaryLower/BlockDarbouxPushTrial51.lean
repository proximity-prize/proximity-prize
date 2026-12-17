import ProximityPrize.SubmissionBinaryLower.BlockDarbouxPushVal51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxPushBill51
import ProximityPrize.SubmissionBinaryLower.GroupOfWeightedResultant
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxMotionYield51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxPushInf51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxDivide51
set_option autoImplicit false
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
#print axioms global_bill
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
variable {w G J H e:ℕ} {g h B:L[X][X]} {P Q:I→ L[X]}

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
   refine ⟨v.hd.le,v.ht,n,by simp,v.hc,?_,Or.inr ⟨0,by simp,by simp⟩,
      by simp,fun _=>Or.inr (by simp),v.sheet.qn,v.sheet.pq,v.sheet.pd,v.fn,v.sheet.sep⟩
   intro i hi
   by_cases r:i=0
   · simp [r]
   exact (hi (by simp [coeff_one,r])).elim
omit [CharP L 2] in
theorem nz:g.coeff 0≠0:=by
   have k:g.natDegree=0:=Nat.eq_zero_of_le_zero v.sheet.gd
   simpa only [k] using (show g.coeff g.natDegree≠0 from leadingCoeff_ne_zero.mpr v.sheet.gn)
omit [CharP L 2] in
theorem var_eq (x:Option L) (i:I):
    valueG w G 0 g P Q x i=varG w G g x:=by
   simp [valueG,varG,form]

theorem totalG [IsAlgClosed L] (V:Finset L) (inc:(g.coeff 0).roots.toFinset⊆V):
    (∑x∈places V,(varG w G g x:ℝ))=(G:ℝ):=by
   have le:(g.coeff 0).natDegree≤ G:=by simpa using v.sheet.gc 0 v.nz
   simp_rw [varG,coeChart,zero_mul,tsub_zero]
   exact_mod_cast sumUni V v.nz le inc
#print axioms hSheet
#print axioms totalG
end Frame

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
variable {w G J H e:ℕ} {g h B:L[X][X]} {P Q:I→ L[X]}
open B6401KerD2
namespace Frame
variable (v:Frame w G H J e g h B P Q)
include v
omit [CharP L 2] in
theorem localResult (x:Option L):resultant (chart w H h x) (chart w J B x) 4 e =
    uni (e*H+4*J-4*e*w) (resultant h B 4 e) x:=by
   cases x with
   | some x=>rw [chart,chart,resultant_map_map];rfl
   | none=>
     have u:=Nat.mul_le_mul_right e v.ht
     rw [show 4*w*e=4*e*w by ring,mul_comm H e] at u
     have b:H*e+J*4=e*H+4*J-4*e*w+w*(4*e):=by
        rw [show w*(4*e)=4*e*w by ring,Nat.sub_add_cancel (by omega)]
        ring
     have d:=(natDegree_resultant_le_wdegBi _ _ _ _ _ h B (Sheet.cap_w v.hc)
         (Sheet.cap_w v.sheet.bc) v.hd.le v.sheet.bd)
     exact infinity_resultant _ _ _ _ _ _ _ _ v.hc v.sheet.bc d b
omit [CharP L 2] in
theorem chart_rn (x:Option L):
    resultant (chart w H h x) (chart w J B x) 4 e ≠0:=by
   rw [v.localResult];exact uni_ne v.rn _ _

theorem totalRes [IsAlgClosed L] (V:Finset L):
    (∑x∈places V,(varRes w H J e h B x:ℝ))≤(e:ℝ)*H+4*J-4*e*w:=by
   have u:=Nat.mul_le_mul_right e v.ht
   rw [show 4*w*e=4*e*w by ring,mul_comm H e] at u
   have m:4*e*w≤ e*H+4*J:=by omega
   have d:=(natDegree_resultant_le_wdegBi _ _ _ _ _ h B (Sheet.cap_w v.hc)
         (Sheet.cap_w v.sheet.bc) v.hd.le v.sheet.bd)
   have b:=Nat.cast_le (α:=ℝ) |>.mpr (boundUni V v.rn d)
   rw [Nat.cast_sub m,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul] at b
   simpa only [Nat.cast_ofNat,Nat.cast_sum,varRes,v.localResult] using b
#print axioms totalRes
end Frame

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
variable {w G J H e:ℕ} {g h B:L[X][X]} {P Q:I→ L[X]}
namespace Frame
variable (v:Frame w G H J e g h B P Q)
include v
variable [Fintype I] [IsAlgClosed L]

end Frame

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
variable {w G J H e:ℕ} {g h B:L[X][X]} {P Q:I→ L[X]}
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
   rw [e] at a
   apply a.trans
   have mk:massK V k=massV H 4 Q+(Fintype.card I:ℝ)*(2*G)+2*massK V p+(Fintype.card I:ℝ)*(∑x∈places V,(mark x:ℝ)):=by
      simp only [massK,k,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Finset.sum_add_distrib,
         Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Finset.mul_sum,v.hSheet.totalV V ih,v.totalG V ig]
   rw [mk]
   exact le_of_eq (by ring)
#print axioms totalMetricW
end Frame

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
       rw [coeff_map,coe_evalRingHom,coeff_zero] at b
       rw [X_dvd_iff,coeff_zero_eq_eval_zero];exact b
     obtain ⟨u,rfl⟩:=f
     have un:=right_ne_zero_of_mul pn
     rw [leadingCoeff_mul,leadingCoeff_C,natDegree_mul X_ne_zero (leadingCoeff_ne_zero.mpr un),
       natDegree_X] at d
     obtain ⟨c,H,e,v⟩:=ih u.leadingCoeff.natDegree (by omega) u un rfl
     exact ⟨c+1,H,by rw [pow_succ',map_mul,mul_assoc,e],v⟩
#print axioms primitiveFactor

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
  rw [←Finset.sum_filter_add_sum_filter_not s (r x)]
  congr 1
  have eq:(s.filter (r x))=Finset.univ.filter (r x):=by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun h=>h.2,fun e=>⟨cl x hx i e,e⟩⟩
  have f:(∑i∈s.filter (r x),c i)=row r c x:=by rw [eq,Finset.sum_filter];rfl
  rw [sq,←f,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [f]
  have h:=(Finset.mem_filter.mp hi).2
  have e:r i=r x:=funext fun j=>propext ⟨tr h,tr (sy h)⟩
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp [show r i j↔r x j by rw [e]]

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
  · obtain ⟨i,hi,ii⟩:=split
    rw [detach r c sy tr s cl i hi]
    refine add_nonneg (sq_nonneg _) (ih _ ?_ (retained r tr sy i s cl))
    exact ⟨Finset.filter_subset _ _,fun f=>(Finset.mem_filter.mp (f hi)).2 ii⟩
  · apply le_of_eq
    symm
    apply Finset.sum_eq_zero
    intro i hi
    have e (j:I):¬r i j:=fun h=>split ⟨i,hi,tr h (sy h)⟩
    simp [row,e]

variable (P Q:I→ L[X]) (M:I→ℕ)
def tie (n:ℕ) (i j:I):Prop:=
  n< M i∧n< M j∧X^(n+1)∣P i*Q j-Q i*P j

theorem swap (n:ℕ) {i j:I} (h:tie P Q M n i j):tie P Q M n j i:=by
  refine ⟨h.2.1,h.1,?_⟩
  rw [show P j*Q i-Q j*P i=-(P i*Q j-Q i*P j) by ring]
  exact dvd_neg.mpr h.2.2

theorem merge (n:ℕ) (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0) {i j k:I}
    (l:tie P Q M n i j) (r:tie P Q M n j k):tie P Q M n i k:=by
  refine ⟨l.1,r.2.1,?_⟩
  have cop (a:L[X]) (an:a.eval 0≠0):IsCoprime (X^(n+1)) a:=by
    apply IsCoprime.pow_left
    apply irreducible_X.coprime_iff_not_dvd.mpr
    rw [X_dvd_iff,coeff_zero_eq_eval_zero];exact an
  rcases pq j with h|h
  · apply (cop _ h).dvd_of_dvd_mul_left
    convert dvd_add (dvd_mul_of_dvd_left l.2.2 (P k))
      (dvd_mul_of_dvd_left r.2.2 (P i)) using 1
    ring
  · apply (cop _ h).dvd_of_dvd_mul_left
    convert dvd_add (dvd_mul_of_dvd_left l.2.2 (Q k))
      (dvd_mul_of_dvd_left r.2.2 (Q i)) using 1
    ring

theorem decompose (i j:I) (b:ℕ) (hb:M i≤ b):
    kernel P Q M i j = ∑n∈Finset.range b,if tie P Q M n i j then (1:ℝ) else 0:=by
  let p:=P i*Q j-Q i*P j
  let d:=if p=0 then min (M i) (M j) else min (min (M i) (M j)) (p.rootMultiplicity 0)
  have bd:d≤ b:=by unfold d;split <;> omega
  have eq:(Finset.range b).filter (fun n=>tie P Q M n i j)=Finset.range d:=by
    ext n
    rw [Finset.mem_filter,Finset.mem_range,Finset.mem_range]
    unfold tie
    change n< b∧(n< M i∧n< M j∧X^(n+1)∣p)↔_
    by_cases pn:p=0
    · simp [pn,d];omega
    have e:=le_rootMultiplicity_iff (n:=n+1) (a:=0) pn
    rw [C_0,sub_zero] at e
    rw [←e]
    unfold d
    rw [if_neg pn]
    omega
  rw [←Finset.sum_filter,eq,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
  change ((if p=0 then (min (M i) (M j):ℕ) else (min (min (M i) (M j))
    (p.rootMultiplicity 0):ℕ)):ℝ)=_
  unfold d;split <;> rfl

set_option maxHeartbeats 270000 in
theorem initial (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
    (c:I→ℝ):fee (tie P Q M 0) c Finset.univ ≤
      ∑i,c i*(∑j,kernel P Q M i j*c j):=by
  let b:=1+∑i,M i
  have bi (i:I):M i≤b:=le_add_of_nonneg_of_le (Nat.zero_le _)
    (Finset.single_le_sum (f:=M) (fun _ _=>Nat.zero_le _) (Finset.mem_univ _))
  have eq (i:I):c i*(∑j,kernel P Q M i j*c j) =
       ∑n∈Finset.range b,c i*row (tie P Q M n) c i:=by
    rw [←Finset.mul_sum]
    apply congrArg (c i*·)
    have h (j:I):kernel P Q M i j*c j =
        ∑n∈Finset.range b,if tie P Q M n i j then c j else 0:=by
      rw [decompose P Q M i j b (bi i),Finset.sum_mul]
      simp only [ite_mul,one_mul,zero_mul]
    rw [Finset.sum_congr rfl fun j _=>h j,Finset.sum_comm]
    rfl
  rw [Finset.sum_congr rfl fun i _=>eq i,Finset.sum_comm]
  refine Finset.single_le_sum (a:=0) (s:=Finset.range b) (f:=fun n=>fee (tie P Q M n) c Finset.univ) ?_ ?_
  · intro n _
    exact nn_fee (tie P Q M n) c (swap P Q M n) (merge P Q M n pq)
      _ (fun _ _ _ _=>Finset.mem_univ _)
  · exact Finset.mem_range.mpr (by unfold b;omega)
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
    simp only [z,Nat.cast_zero,mul_zero,Finset.sum_const_zero,add_zero]
    exact add_nonneg (sq_nonneg _) (nn_fee r c sy tr _ all)
  obtain ⟨i,hi⟩:=ex
  have ii:=hi.trans_le (mk i)
  rw [ke i] at hi
  split at hi
  case isFalse=>omega
  rename_i e
  have nz:(Q i).eval 0≠0:=by
    rcases pq i with n|n
    · exact right_ne_zero_of_mul (e ▸ n)
    exact n
  have cmp (j:I):(P j).eval 0=x*(Q j).eval 0↔r i j:=by
    have pe:X^(0+1)∣P i*Q j-Q i*P j↔(P j).eval 0=x*(Q j).eval 0:=by
      rw [pow_one,X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,eval_mul,e,
        sub_eq_zero,mul_comm x ((Q i).eval 0),mul_assoc]
      exact ⟨fun h=>(mul_left_cancel₀ nz h).symm,fun h=>by rw [h]⟩
    exact ⟨fun h=>⟨ii,hi.trans_le (by simpa [ke j,h] using mk j),pe.mpr h⟩,
      fun h=>pe.mp h.2.2⟩
  have eq:(∑j,c j*(k j:ℝ))=row r c i*a:=by
    rw [row,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [ke j]
    by_cases h:r i j
    · simp [h,(cmp j).mpr h]
    simp [h,mt (cmp j).mp h]
  rw [eq,detach r c sy tr _ all i (Finset.mem_univ _)]
  have nonneg:=nn_fee r c sy tr _ (retained r tr sy i _ all)
  nlinarith [sq_nonneg ((a:ℝ)+row r c i)]
end
section
variable {I:Type} [Fintype I] {D:I→ I→ℝ} {p a v:I→ℝ}

theorem Cover.scaled (cov:Cover D p 1) (η:ℝ) (nz:η≠0) (t:I→ℝ):
    0≤η^2+2*η*(∑i,t i*p i)+∑i,t i*(∑j,D i j*t j):=by
  have h:=mul_nonneg (sq_nonneg η) (cov (fun i=>t i/η))
  have a₀ (i:I):(∑j,D i j*(t j/η))=(∑j,D i j*t j)/η:=by
    simp only [← mul_div_assoc, ←Finset.sum_div]
  rw [show (η^2+2*η*(∑i,t i*p i)+∑i,t i*(∑j,D i j*t j))=
    η^2*(1+2*(∑i,t i/η*p i)+∑i,t i/η*(∑j,D i j*(t j/η))) by
    simp only [a₀,mul_add,Finset.mul_sum,mul_one]
    congr 2
    · apply Finset.sum_congr rfl
      intro i _
      field_simp
    · funext i;rw [← Finset.mul_sum];field_simp]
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
    simp only [←ve i,potential,t,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,mul_comm z]
  have av:(∑i,v i*(∑j,D i j))=∑i,a i:=by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [←ve]
    apply Finset.sum_congr rfl
    intro j _
    rw [sym i j,mul_comm]
  have cost:(∑i,(3*a i+c*p i)*v i) =
      3*(∑i,v i*a i)+c*(∑i,v i*p i):=by
    simp only [Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have residual:(∑i,t i*(∑j,D i j*t j)) =
      (∑i,v i*a i)-2*z*(∑i,a i)+z^2*(∑i,∑j,D i j):=by
    have eq (i:I):(t i*(∑j,D i j*t j)) =
        v i*a i-z*a i-z*(v i*(∑j,D i j))+z^2*(∑j,D i j):=by
      rw [act];unfold t;ring
    simp only [eq,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,av]
    ring
  have hit:(∑i,t i*p i)=(∑i,v i*p i)-z*(∑i,p i):=by
    simp only [t,sub_mul,Finset.sum_sub_distrib,←Finset.mul_sum]
  have pay:=cov t
  rw [hit,residual] at pay
  rw [cost] at bill
  linarith only [pay,bill,mul_le_mul_of_nonneg_left cap (sub_nonneg.mpr le)]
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
variable {I:Type} {g B:L[X][X]} {d e:ℕ} {P Q:I→ L[X]} {a p k M:I→ℕ}

def Trial (g:L[X][X]) (d:ℕ) (P Q:I→ L[X]) (p:I→ℕ) (w:ℕ):Prop:=
  (∀i,p i=0) ∨ ∃T:L[X],form g d T 1≠0∧(form g d T 1).rootMultiplicity 0≤ w ∧
    ∀i,p i=if (P i).eval 0=T.eval 0*(Q i).eval 0 then 1 else 0
namespace Trial
variable {w:ℕ}
theorem restrict (t:Trial g d P Q p w) (r:I→ Prop):
    Trial g d (fun i:Subtype r=>P i) (fun i=>Q i) (fun i=>p i) w:=by
  rcases t with h|⟨T,tn,td,eq⟩
  · exact Or.inl fun i=>h i
  exact Or.inr ⟨T,tn,td,fun i=>eq i⟩

theorem upper [Fintype I] [Infinite L] (t:Trial g d P Q p w)
    (v:Inputs g B d e P Q a k M) (m:Measure L) (pos:∀i,0< M i)
    (h:Fac m g d) {R:ℝ} (rp:0< R)
    {u:ℝ} (un:0≤ u) {r:I→ℝ} (rn:∀i,0≤ r i)
    (ru:∀s,(Point.paths m).run (v.tag m pos) r s ≤
        m.val h.z+u+∑j,s.depth (h.points R rp j)):
    ∑i,r i*p i≤ w+u:=by
  rcases t with q|⟨T,tn,td,eq⟩
  · simp [q];positivity
  let s:Point m:=⟨⟨ι T,ι 1,richV.pol m _,richV.pol m _,
      Or.inr (normalized m (by simp))⟩,1,one_pos⟩
  have ns:form (g.map ι) d s.pt.x s.pt.y≠0:=by
    change form (g.map ι) d (ι T) (ι 1)≠0
    rw [← form_map];exact inj0 tn
  have q:m.val h.z+∑j,s.depth (h.points R rp j)≤(w:ℝ):=by
    apply (h.upper _ _ rp ns).trans
    change m.val (form (g.map ι) d (ι T) (ι 1))≤_
    rw [←form_map,m.pol tn];exact_mod_cast td
  apply le_trans _ ((ru s).trans (by linarith only [q]))
  apply Finset.sum_le_sum
  intro i _
  rw [mul_comm,eq]
  apply mul_le_mul_of_nonneg_right _ (rn i)
  split
  case isFalse=>simpa using (Point.paths m).nn s (v.tag m pos i)
  rename_i e
  have one:(1:ℝ)≤(M i:ℝ):=by exact_mod_cast pos i
  rw [Nat.cast_one]

  apply (Point.spec _ _ _).mpr
  refine ⟨le_rfl,one,?_⟩
  change richV m (ι T*ι (Q i) - ι 1*ι (P i)) 1
  rw [←map_mul,←map_mul,←map_sub]
  have dvd:X^1∣T*Q i-1*P i:=by
    rw [pow_one,X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,one_mul]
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
  · simpa [nz]
  rcases t with h|⟨T,_,_,eq⟩
  · simpa [h] using add_nonneg (sq_nonneg η) psd
  have cv:Cover (kernel P Q M) (fun i=>(p i:ℝ)) 1:=by
    simpa using cover51 pq pm (T.eval 0) 1 eq
  exact cv.scaled η nz u
end Trial
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end

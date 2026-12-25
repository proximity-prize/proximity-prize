import ProximityPrize.SubmissionBinaryLower.BlockDarbouxPushBill51
set_option linter.all false
set_option Elab.async false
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
  refine ⟨v.hd.le,v.ht,n,by simp,v.hc,?_,Or.inr ⟨0,by simp,by simp⟩,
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

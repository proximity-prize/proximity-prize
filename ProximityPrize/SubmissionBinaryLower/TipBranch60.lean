import ProximityPrize.SubmissionBinaryLower.GroupOfWeightedResultant
set_option Elab.async false

set_option linter.all false

section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
section
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
structure Deck (L:Type*) where
 keys:Finset (List L)
 wt:List L → ℕ
 pos:∀e∈keys,e≠[]
 unit:∀e∈keys,10000≤ wt e∧5∣wt e
variable {L:Type*} [Field L] [CharP L 2]
noncomputable def Deck.cost (d:Deck L):ℕ := ∑k∈d.keys,(d.wt k)^2
noncomputable def Deck.reward (d:Deck L) (P:L[X]):ℕ :=
 ∑k∈d.keys,if keyMatches k P then d.wt k else 0
noncomputable def Deck.count (d:Deck L) (P:L[X]):ℕ :=
 ∑k∈d.keys,if keyMatches k P then 1 else 0
end
section
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
namespace N47
noncomputable abbrev ι:K →+* L:=algebraMap K L
noncomputable abbrev x (i:I):=ι (BinaryIRSProfile.domain i)
noncomputable abbrev y (D:KerD45Data) (i:I):=ι (D.y i)
noncomputable abbrev a (D:KerD45Data) (i:I):=ι ((D.gj 2).eval (BinaryIRSProfile.domain i))
noncomputable abbrev f (D:KerD45Data):BiPoly L:=D.f0.map (mapRingHom ι)
noncomputable abbrev h (D:KerD45Data):BiPoly L:=D.f1.map (mapRingHom ι)
abbrev H (D:KerD45Data):=D.W_F-1048574
abbrev R (D:KerD45Data):=4*D.W_F+5*H D-20*1048575
noncomputable abbrev sf (D:KerD45Data) (i:I):=shiftBi (x i) (y D i) (f D)
noncomputable abbrev sh (D:KerD45Data) (i:I):=shiftBi (x i) (y D i) (h D)
end N47
open N47
structure ChartNative47 (D:KerD45Data):Prop where
 fc:(f D).natDegree≤5
 hc:(h D).natDegree=4
 rn:resultant (f D) (h D) 5 4≠0
 rd:(resultant (f D) (h D) 5 4).natDegree≤ R D
 fw:WeightedCap 1048575 D.W_F (f D)
 hw:WeightedCap 1048575 (H D) (h D)
 inf:residue (infinityChart 1048575 D.W_F (f D))≠0∨residue (infinityChart 1048575 (H D) (h D))≠0
 prim:∀z:L,residue (shiftBi z 0 (f D))≠0∨residue (shiftBi z 0 (h D))≠0
 low:∀i:I,D.k i≤1 → ∃m:ℕ,(m=2*D.k i-1∨m=2*D.k i) ∧
  OrdinaryOrder (sf D i) m∧OrdinaryOrder (sh D i) m ∧
  (¬OrdinaryOrder (sf D i) (m+1)∨¬OrdinaryOrder (sh D i) (m+1))
 hodd:∀(i:I) (j:ℕ),j%2=1 → (sh D i).coeff j=0
 fodd:∀(i:I) (a b:ℕ),a%2=1 → b%2=1 → ((sf D i).coeff b).coeff a=0
 two:∀i:I,D.k i=2 → residue (sh D i)=monomial 4 (a D i) ∧
  OrdinaryOrder (sf D i) 3∧OrdinaryOrder (sh D i) 3 ∧
  OrdinaryOrder (corrected (sf D i) (sh D i)) 5 ∧
  (¬OrdinaryOrder (sf D i) 5∨¬OrdinaryOrder (sh D i) 5)
 fr:∀i:I,residue (sh D i)=0 → residue (sf D i)≠0
 fe:∀(i:I) (j:ℕ),(sf D i).coeff (2*j+1)=((sh D i).coeff (2*j)).derivative
 ec:∀(i:I) (j:ℕ),((sf D i).coeff (2*j)).derivative=0
 three:∀i:I,D.k i=3 → OrdinaryOrder (sh D i) 5∧¬OrdinaryOrder (sh D i) 6 ∧
  OrdinaryOrder (corrected (sf D i) (sh D i)) 7
 force:∀i:I,D.k i=3 → ∀P:L[X],(f D).eval P=(h D).eval P*P.derivative →
  P.eval (x i)=y D i
end
section
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
variable {L:Type*} [Field L] [CharP L 2]
section
theorem raw_deck47 (E:List (Event L)) (distinct:E.Pairwise (fun x y=>x.1≠y.1))
  (pos:∀e∈E,0< e.2) (nonempty:∀e∈E,e.1≠[]) :
  ∃ d:Deck L,d.cost=10000^2*eventCost E ∧
   (∀P:L[X],d.reward P=10000*eventReward E P∧d.count P≤eventReward E P) ∧
   (∀k,k∈d.keys↔∃ n,(k,n)∈E)∧(∀e∈E,d.wt e.1=10000*e.2):=by
 induction E with
 | nil =>
  refine ⟨⟨∅,fun _=>0,by simp,by simp⟩,?_⟩
  simp[Deck.cost,Deck.count,Deck.reward,eventReward,eventCost]
 | cons e E ih =>
  obtain ⟨diff,rest⟩:=List.pairwise_cons.mp distinct
  obtain ⟨d,c,r,key,wt⟩:=ih rest (fun j hj => pos j (List.mem_cons_of_mem _ hj))
   (fun j hj => nonempty j (List.mem_cons_of_mem _ hj))
  have no:e.1 ∉ d.keys:=by
   intro h
   obtain ⟨n,hn⟩:=(key e.1).mp h
   exact diff _ hn rfl
  let w (k:List L):=if k=e.1 then 10000*e.2 else d.wt k
  have old (k:List L) (hk:k∈d.keys):w k=d.wt k:=by
   exact if_neg (by rintro rfl; exact no hk)
  have new:w e.1=10000*e.2:=if_pos rfl
  have base:=pos e (List.mem_cons_self ..)
  let d':Deck L:={
   keys:=insert e.1 d.keys
   wt:=w
   pos:=by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    ·exact nonempty _ (List.mem_cons_self ..)
    ·exact d.pos _ hk
   unit:=by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    ·rw[new]
     exact ⟨by omega,⟨2000*e.2,by ring⟩⟩
    ·rw[old k hk]
     exact d.unit _ hk }
  refine ⟨d',?_,?_,?_,?_⟩
  ·have h:(∑k∈d.keys,(w k)^2)=d.cost :=
    Finset.sum_congr rfl fun k hk => by rw[old k hk]
   change (∑k∈insert e.1 d.keys,(w k)^2)=_
   rw[Finset.sum_insert no,h,new,c]
   simp only[eventCost,List.map_cons,List.sum_cons]
   ring
  ·intro P
   have h:(∑k∈d.keys,if keyMatches k P then w k else 0)=d.reward P :=
    Finset.sum_congr rfl fun k hk => by rw[old k hk]
   obtain ⟨rr,dc⟩:=r P
   have z:eventReward (e::E) P=(if keyMatches e.1 P then e.2 else 0)+eventReward E P:=rfl
   constructor
   ·change (∑k∈insert e.1 d.keys,if keyMatches k P then w k else 0)=_
    rw[Finset.sum_insert no,h,new,rr,z]
    split_ifs<;>ring
   ·change (∑k∈insert e.1 d.keys,if keyMatches k P then 1 else 0)≤_
    rw[Finset.sum_insert no,z]
    unfold Deck.count at dc
    split_ifs<;>omega
  ·intro k
   change k∈insert e.1 d.keys↔_
   rw[Finset.mem_insert,key]
   constructor
   ·rintro (rfl | ⟨n,hn⟩)
    ·exact ⟨e.2,List.mem_cons_self ..⟩
    ·exact ⟨n,List.mem_cons_of_mem _ hn⟩
   ·rintro ⟨n,hn⟩
    rcases List.mem_cons.mp hn with he | hn
    ·exact Or.inl (congrArg Prod.fst he)
    ·exact Or.inr ⟨n,hn⟩
  ·intro j hj
   change w j.1=_
   rcases List.mem_cons.mp hj with rfl | hj
   ·exact new
   ·exact (old _ ((key j.1).mpr ⟨j.2,hj⟩)).trans (wt _ hj)
end
namespace Deck
noncomputable def overlay (d e:Deck L):Deck L where
 keys:=d.keys ∪ e.keys
 wt:=fun k => (if k∈d.keys then d.wt k else 0)+(if k∈e.keys then e.wt k else 0)
 pos:=by
  intro k hk
  rcases Finset.mem_union.mp hk with h|h
  ·exact d.pos _ h
  ·exact e.pos _ h
 unit:=by
  intro k hk
  constructor
  ·rcases Finset.mem_union.mp hk with h|h
   ·rw[if_pos h]
    exact (d.unit _ h).1.trans (Nat.le_add_right _ _)
   ·rw[if_pos h]
    exact (e.unit _ h).1.trans (Nat.le_add_left _ _)
  ·refine dvd_add ?_ ?_
   ·split_ifs with h
    ·exact (d.unit _ h).2
    ·exact dvd_zero 5
   ·split_ifs with h
    ·exact (e.unit _ h).2
    ·exact dvd_zero 5
theorem sum_extend {J:Type*} {s t:Finset J} (h:s⊆t) (f:J→ℕ) :
  (∑k∈t,if k∈s then f k else 0)=∑k∈s,f k:=by
 rw[← Finset.sum_filter]
 have u:t.filter (fun k=> k∈s)=s:=by
  ext k
  exact Finset.mem_filter.trans (and_iff_right_of_imp fun x=>h x)
 rw[u]
theorem overlay_cost (d e:Deck L) :
  (d.overlay e).cost=d.cost+e.cost+2*(∑ k∈e.keys,if k∈d.keys then d.wt k*e.wt k else 0):=by
 unfold cost
 let t:=d.keys ∪ e.keys
 have a:d.keys⊆t:=Finset.subset_union_left
 have b:e.keys⊆t:=Finset.subset_union_right
 conv_rhs =>
  rw[←sum_extend a (fun k=>(d.wt k)^2),←sum_extend b (fun k=>(e.wt k)^2),
   ←sum_extend b (fun k=>if k∈d.keys then d.wt k*e.wt k else 0),Finset.mul_sum,
   ←Finset.sum_add_distrib,←Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro k _
 simp only[overlay]
 split_ifs<;>ring
theorem overlay_reward (d e:Deck L) (P:L[X]) :
  (d.overlay e).reward P=d.reward P+e.reward P:=by
 unfold reward
 let t:=d.keys ∪ e.keys
 have a:d.keys⊆t:=Finset.subset_union_left
 have b:e.keys⊆t:=Finset.subset_union_right
 conv_rhs =>
  rw[←sum_extend a (fun k=>if keyMatches k P then d.wt k else 0),
   ←sum_extend b (fun k=>if keyMatches k P then e.wt k else 0),←Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro k _
 simp only[overlay]
 split_ifs<;>ring
theorem overlay_count (d e:Deck L) (P:L[X]) :
  (d.overlay e).count P≤ d.count P+e.count P:=by
 unfold count
 let t:=d.keys ∪ e.keys
 have a:d.keys⊆t:=Finset.subset_union_left
 have b:e.keys⊆t:=Finset.subset_union_right
 conv_rhs =>
  rw[←sum_extend a (fun k=>if keyMatches k P then 1 else 0),
   ←sum_extend b (fun k=>if keyMatches k P then 1 else 0),←Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro k hk
 rcases Finset.mem_union.mp hk with h|h
 ·rw[if_pos h]
  exact Nat.le_add_right _ _
 ·rw[if_pos h]
  exact Nat.le_add_left _ _
end Deck
end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Tip52
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
section
set_option maxHeartbeats 650000
local notation (priority := high) "X" => Polynomial.X
variable {L:Type*} [Field L] [CharP L 2]
private theorem span60 (H T U:L[X]) (m:ℕ) (v:(X:L[X])^m∣H) (un:U.eval 0≠0)
  (eq:(H*T).derivative=T^2*U):(X:L[X])^(m-1)∣T:=by
 by_cases z:T=0
 ·rw[z];exact dvd_zero _
 have n:U≠0:=by intro h;apply un;simp[h]
 let j:=rootMultiplicity 0 T
 have r:(X:L[X])^j∣T:=by simpa using (le_rootMultiplicity_iff z).mp (le_rfl:j≤_)
 have d:(X:L[X])^(m+j)∣H*T:=by rw[pow_add];exact mul_dvd_mul v r
 have t:(X:L[X])^(m+j-1)∣(H*T).derivative:=by
  obtain ⟨q,e⟩:=d
  rw[e,derivative_mul,derivative_X_pow]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
 rw[eq] at t
 have a:=(le_rootMultiplicity_iff (mul_ne_zero (pow_ne_zero 2 z) n) (a:=0)).mpr
    (show (X-C 0)^(m+j-1)∣T^2*U by simpa using t)
 rw[rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 z) n),rootMultiplicity_eq_zero un,pow_two,rootMultiplicity_mul (mul_ne_zero z z)] at a
 exact dvd_trans (pow_dvd_pow _ (show m-1≤j by unfold j at *;omega)) r
theorem meet60 (f h:BiPoly L) (fc:f.natDegree≤5) (hc:h.natDegree≤5)
  (hodd:∀j:ℕ,j%2=1→h.coeff j=0)
  (fe:∀j,f.coeff (2*j+1)=(h.coeff (2*j)).derivative)
  (P Q:L[X]) (pg:f.eval P=h.eval P*P.derivative) (qg:f.eval Q=h.eval Q*Q.derivative)
  (p0:P.eval 0=0) (q0:Q.eval 0=0) (unit:(f.coeff 2).coeff 0≠(h.coeff 2).coeff 0*Q.coeff 1)
  (m:ℕ) (v:(X:L[X])^m∣h.eval P):(X:L[X])^(m-1)∣Q-P:=by
 rw[CharTwo.sub_eq_add]
 let U:=f.coeff 2+f.coeff 3*Q+(f.coeff 4+f.coeff 5*Q)*(Q+P)^2+(h.coeff 2+h.coeff 4*(Q+P)^2)*Q.derivative
 refine span60 (h.eval P) _ U m v ?_ ?_
 ·simp only[U,eval_add,eval_mul,eval_pow,q0,p0,zero_add,mul_zero,add_zero,ne_eq,←coeff_zero_eq_eval_zero,coeff_derivative]
  simpa [←CharTwo.sub_eq_add,sub_eq_zero] using unit
 have he (T:L[X]):h.eval T=h.coeff 0+h.coeff 2*T^2+h.coeff 4*T^4:=by
  rw[eval_eq_sum_range' (n:=6) (by omega)]
  simp[Finset.sum_range_succ,hodd 1 rfl,hodd 3 rfl,hodd 5 rfl]
 have hp:(h.eval P).derivative=f.coeff 1+f.coeff 3*P^2+f.coeff 5*P^4:=by
  have d2:(P^2).derivative=0:=by simp[pow_two,CharTwo.add_self_eq_zero,mul_comm]
  have d4:(P^4).derivative=0:=by rw[show 4=2*2 by decide,pow_mul,pow_two (P^2),derivative_mul];simp[d2]
  rw[he,derivative_add,derivative_add,derivative_mul,derivative_mul,d2,d4,
   ←show f.coeff 1=(h.coeff 0).derivative from fe 0,←show f.coeff 3=(h.coeff 2).derivative from fe 1,←show f.coeff 5=(h.coeff 4).derivative from fe 2]
  ring
 have e:h.eval P*P.derivative+h.eval Q*Q.derivative=f.eval P+f.eval Q:=by rw[pg,qg]
 rw[he,he,eval_eq_sum_range' (n:=6) (by omega),eval_eq_sum_range' (n:=6) (by omega)] at e
 simp only[Finset.sum_range_succ,Finset.sum_range_zero,zero_add] at e
 rw[derivative_mul,hp,he,derivative_add]
 unfold U
 rw[CharTwo.add_sq]
 have zz:(2:L[X])=0:=CharTwo.two_eq_zero
 linear_combination e+(f.coeff 0+f.coeff 1*(Q+P)+f.coeff 3*P^3+f.coeff 5*P^5-(f.coeff 4+f.coeff 5*Q)*P^2*Q^2-
  (h.coeff 2*Q^2+h.coeff 4*Q^4+h.coeff 4*P^2*Q^2)*Q.derivative)*zz
end
section
set_option maxHeartbeats 600000
local notation (priority := high) "X" => Polynomial.X
variable {L:Type*} [Field L]
noncomputable def weight (d:Deck L) (k:List L):ℕ:=if k∈d.keys then d.wt k else 0
theorem key60 {d:Deck L} {y z:L} {m lc:ℕ} (l:0<lc) (P:L[X]) (py:P.eval 0=y) (pz:P.coeff 1=z)
  (raw:d.reward P=lc*m) (big:4≤m) (a:weight d [y]=2*lc) (b:weight d [y,z]=2*lc)
  (wf:∀k:List L,k.head?=some y→weight d k=0∨weight d k=lc∨weight d k=2*lc):
  ∃c:List L,3≤c.length∧weight d c≤lc∧(∀Q:L[X],keyMatches c Q→Q.coeff 1=z)∧∀Q:L[X],(X:L[X])^(m-1)∣Q-P→keyMatches c Q:=by
 let k (j:ℕ):=List.ofFn (fun i:Fin (j+1)=>P.coeff i.val)
 have size (j:ℕ):(k j).length=j+1:=by simp[k]
 have fit (j:ℕ):keyMatches (k j) P:=by
  intro i
  exact (List.get_ofFn (fun i:Fin (j+1)=>P.coeff i.val) i).symm
 have one (j:ℕ):(k j).head?=some y:=by simp[k,List.ofFn_succ,coeff_zero_eq_eval_zero,py]
 suffices ∃j∈Finset.range (m-1),weight d (k j)≤lc by
  obtain ⟨j,hj,lj⟩:=this
  have hi:2≤j:=by
   by_contra! t
   interval_cases j
   ·rw[show k 0=[y] by simp[k,List.ofFn_succ,coeff_zero_eq_eval_zero,py],a] at lj;omega
   ·rw[show k 1=[y,z] by simp[k,List.ofFn_succ,coeff_zero_eq_eval_zero,py,pz],b] at lj;omega
  refine ⟨k j,by rw[size];omega,lj,?_,?_⟩
  ·intro Q hq
   let i:Fin (k j).length:=⟨1,by rw[size];omega⟩
   exact (hq i).trans (((fit j i).symm).trans pz)
  intro Q hQ i
  have lt:=Finset.mem_range.mp hj
  have le:=i.isLt
  have jl:=size j
  have c:=X_pow_dvd_iff.mp hQ i.val (by omega)
  rw[coeff_sub,sub_eq_zero] at c
  exact c.trans (fit j i)
 by_contra! no
 have e (j:ℕ) (hj:j∈Finset.range (m-1)):weight d (k j)=2*lc:=by
  have t:=no j hj
  have v:=wf _ (one j)
  omega
 have sub:(Finset.range (m-1)).image k⊆d.keys:=by
  intro q hq
  obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hq
  by_contra nn
  have t:=no j hj
  simp[weight,nn] at t
 have inj:Function.Injective k:=by
  intro i j h
  have u:=congrArg List.length h
  simpa only [size,Nat.add_right_cancel_iff] using u
 have lim:=(Finset.sum_le_sum_of_subset (f:=fun q=>if keyMatches q P then d.wt q else 0) sub)
 rw[Finset.sum_image inj.injOn] at lim
 change (∑j∈Finset.range (m-1),if keyMatches (k j) P then d.wt (k j) else 0)≤d.reward P at lim
 have eq (j:ℕ) (hj:j∈Finset.range (m-1)):(if keyMatches (k j) P then d.wt (k j) else 0)=2*lc:=by
  rw[if_pos (fit j),←e j hj,weight,if_pos (sub (Finset.mem_image_of_mem k hj))]
 rw[Finset.sum_congr rfl eq,Finset.sum_const,Finset.card_range,smul_eq_mul,raw] at lim
 have x:=Nat.mul_lt_mul_of_pos_right (show m<(m-1)*2 by omega) l
 rw[Nat.mul_assoc,Nat.mul_comm m] at x
 exact x.not_ge lim
end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Tip52
section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
variable {L:Type*} [Field L] [CharP L 2]
local notation (priority := high) "X" => Polynomial.X
namespace Tip52
private theorem cm0 (a b:L[X]): (a*b).coeff 0=a.coeff 0*b.coeff 0:=by
 simp[coeff_zero_eq_eval_zero]
private theorem cm1 (a b:L[X]): (a*b).coeff 1=a.coeff 0*b.coeff 1+a.coeff 1*b.coeff 0:=by
 rw[coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
 simp[Finset.sum_range_succ]
private theorem cm2 (a b:L[X]): (a*b).coeff 2 =
  a.coeff 0*b.coeff 2+a.coeff 1*b.coeff 1+a.coeff 2*b.coeff 0:=by
 rw[coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
 simp[Finset.sum_range_succ]
private theorem cm3 (a b:L[X]): (a*b).coeff 3 =
  a.coeff 0*b.coeff 3+a.coeff 1*b.coeff 2+a.coeff 2*b.coeff 1+a.coeff 3*b.coeff 0:=by
 rw[coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
 simp[Finset.sum_range_succ]
private theorem cm4 (a b:L[X]): (a*b).coeff 4 =
  a.coeff 0*b.coeff 4+a.coeff 1*b.coeff 3+a.coeff 2*b.coeff 2+a.coeff 3*b.coeff 1+a.coeff 4*b.coeff 0:=by
 rw[coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
 simp[Finset.sum_range_succ]
private theorem coeffs (p:BiPoly L) (P:L[X]) (pn:p.natDegree≤5)
  (ord:OrdinaryOrder p 2) (p11:(p.coeff 1).coeff 1=0) (p13:(p.coeff 1).coeff 3=0)
  (p31:(p.coeff 3).coeff 1=0) (hz:P.coeff 0=0):
  (p.eval P).coeff 0=0∧(p.eval P).coeff 1=0 ∧
  (p.eval P).coeff 2=(p.coeff 0).coeff 2+(p.coeff 2).coeff 0*(P.coeff 1)^2 ∧
  (p.eval P).coeff 3=(p.coeff 0).coeff 3+(p.coeff 1).coeff 2*P.coeff 1+
   (p.coeff 2).coeff 1*(P.coeff 1)^2+(p.coeff 3).coeff 0*(P.coeff 1)^3 ∧
  (p.eval P).coeff 4=(p.coeff 0).coeff 4+(p.coeff 2).coeff 2*(P.coeff 1)^2+
   (p.coeff 4).coeff 0*(P.coeff 1)^4+(p.coeff 2).coeff 0*(P.coeff 2)^2+
   ((p.coeff 1).coeff 2+(p.coeff 3).coeff 0*(P.coeff 1)^2)*P.coeff 2:=by
 have p00:=ord 0 0 (by decide)
 have p10:=ord 1 0 (by decide)
 have p01:=ord 0 1 (by decide)
 have pp: (P*P).coeff 3=0:=by
  rw[cm3,hz,zero_mul,mul_zero,add_zero,mul_comm (P.coeff 2),zero_add,CharTwo.add_self_eq_zero]
 have sq:(P*P).coeff 4=(P.coeff 2)^2:=by
  rw[cm4,hz,zero_mul,mul_zero,zero_add,add_zero,mul_comm (P.coeff 3),add_right_comm,
   CharTwo.add_self_eq_zero,zero_add,pow_two]
 rw[eval_eq_sum_range' (n:=6) (by omega)]
 simp only[Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_succ,pow_zero,one_mul,mul_one,
  coeff_add,pp,sq,cm2,cm3,cm4,cm0,cm1,hz,p00,p01,p10,p11,p13,p31,
  zero_mul,mul_zero,add_zero,zero_add]
 ring_nf
 simp
private def leading (p:BiPoly L) (z:L):L:=(p.coeff 0).coeff 2+(p.coeff 2).coeff 0*z^2
private def side (p:BiPoly L) (z:L):L:=(p.coeff 0).coeff 4+(p.coeff 2).coeff 2*z^2+(p.coeff 4).coeff 0*z^4
private theorem contact (p q:BiPoly L) (pn:p.natDegree≤5) (qn:q.natDegree≤5)
  (fo:OrdinaryOrder p 2) (ho:OrdinaryOrder q 2)
  (hodd:∀j:ℕ,j%2=1→q.coeff j=0)
  (fodd:∀a b:ℕ,a%2=1→b%2=1→(p.coeff b).coeff a=0)
  (fe:∀j,p.coeff (2*j+1)=(q.coeff (2*j)).derivative)
  (P:L[X]) (hz:P.coeff 0=0) (g:p.eval P=q.eval P*P.derivative):
  leading p (P.coeff 1)=leading q (P.coeff 1)*P.coeff 1 ∧
  (q.eval P).coeff 2=leading q (P.coeff 1) ∧
  ((q.eval P).coeff 2=0→(q.eval P).coeff 3=0→
   side p (P.coeff 1)+(p.coeff 2).coeff 0*(P.coeff 2)^2=
   (side q (P.coeff 1)+(q.coeff 2).coeff 0*(P.coeff 2)^2)*P.coeff 1):=by
 obtain ⟨_,_,f2,_,f4⟩:=coeffs p P pn fo (fodd 1 1 rfl rfl) (fodd 3 1 rfl rfl) (fodd 1 3 rfl rfl) hz
 have h1:=hodd 1 rfl
 have h3:=hodd 3 rfl
 obtain ⟨a,b,h2,hc,h4⟩:=coeffs q P qn ho (by rw[h1,coeff_zero]) (by rw[h1,coeff_zero])
  (by rw[h3,coeff_zero]) hz
 have der:P.derivative.coeff 0=P.coeff 1:=by simp[coeff_derivative]
 refine ⟨?_,h2,?_⟩
 ·change _=leading q (P.coeff 1)*_
  unfold leading
  rw[←f2,g,cm2,a,b,der,h2,zero_mul,zero_mul,zero_add,zero_add]
 intro c d
 have f12:(p.coeff 1).coeff 2=(q.coeff 0).coeff 3:=by
  rw[show p.coeff 1=(q.coeff 0).derivative from fe 0,coeff_derivative]
  simp[CharTwo.two_eq_zero]
 have f30:(p.coeff 3).coeff 0=(q.coeff 2).coeff 1:=by
  rw[show p.coeff 3=(q.coeff 2).derivative from fe 1,coeff_derivative]
  simp
 rw[h1,h3] at hc h4
 simp only[coeff_zero,zero_mul,add_zero] at hc h4
 rw[f12,f30,←hc,d,zero_mul,add_zero] at f4
 unfold side
 rw[←f4,←h4,g,cm4,a,b,c,d,der]
 simp
private theorem sqinj {z w:L} (e:z^2=w^2):z=w:=by
 have t:(z-w)^2=0:=by
  rw[sub_sq,e,show (2:L)=0 from CharTwo.two_eq_zero,zero_mul,zero_mul,sub_zero,CharTwo.add_self_eq_zero]
 exact sub_eq_zero.mp (by by_contra n;exact pow_ne_zero 2 n t)
private theorem stiff (p q:BiPoly L)
  (fo:OrdinaryOrder p 2) (ho:OrdinaryOrder q 2)
  (ex:¬OrdinaryOrder p 3∨¬OrdinaryOrder q 3)
  (f11:(p.coeff 1).coeff 1=0) (h11:(q.coeff 1).coeff 1=0)
  {z w:L} (ne:z≠w) (h:leading q z=0) (f:leading p z=leading q z*z)
  (g:leading p w=leading q w*w):
  leading q w≠0∧(p.coeff 2).coeff 0≠(q.coeff 2).coeff 0*z:=by
 rw[h,zero_mul] at f
 have zz:w^2-z^2≠0:=sub_ne_zero.mpr (fun e=>ne (sqinj e.symm))
 have step (a:BiPoly L) (a0:leading a z=0):leading a w=(a.coeff 2).coeff 0*(w^2-z^2):=by
  unfold leading at *
  linear_combination a0
 have next (a:BiPoly L) (o:OrdinaryOrder a 2) (one:(a.coeff 1).coeff 1=0)
   (az:leading a z=0) (aw:leading a w=0):OrdinaryOrder a 3:=by
  have v:(a.coeff 2).coeff 0=0:=by
   rw[step a az] at aw
   exact (mul_eq_zero.mp aw).resolve_right zz
  unfold leading at az
  rw[v,zero_mul,add_zero] at az
  intro i j ij
  by_cases lo:i+j<2
  ·exact o i j lo
  rcases (show (i=0∧j=2)∨(i=1∧j=1)∨(i=2∧j=0) by omega) with
   ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>assumption
 have n:leading q w≠0:=by
  intro m
  rw[m,zero_mul] at g
  exact ex.elim (fun v=>v (next p fo f11 f g)) (fun v=>v (next q ho h11 h m))
 refine ⟨n,?_⟩
 intro a
 have d:leading q w*z=leading q w*w:=by
  rw[←g,step p f,step q h,a]
  ring
 exact ne (mul_left_cancel₀ n d)
theorem stiff_shift (f h:BiPoly L) (x y:L) (fc:f.natDegree≤5) (hc:h.natDegree=4)
  (fo:OrdinaryOrder (shiftBi x y f) 2) (ho:OrdinaryOrder (shiftBi x y h) 2)
  (ex:¬OrdinaryOrder (shiftBi x y f) 3∨¬OrdinaryOrder (shiftBi x y h) 3)
  (hodd:∀j:ℕ,j%2=1→(shiftBi x y h).coeff j=0)
  (fodd:∀a b:ℕ,a%2=1→b%2=1→((shiftBi x y f).coeff b).coeff a=0)
  (fe:∀j,(shiftBi x y f).coeff (2*j+1)=((shiftBi x y h).coeff (2*j)).derivative)
  {P W:L[X]} (p0:(taylor x P).eval 0=y) (w0:(taylor x W).eval 0=y)
  (pg:f.eval P=h.eval P*P.derivative) (wg:f.eval W=h.eval W*W.derivative)
  (ne:(taylor x P).coeff 1≠(taylor x W).coeff 1)
  (p2:(taylor x (h.eval P)).coeff 2=0):
  (taylor x (h.eval W)).coeff 2≠0 ∧
  ((shiftBi x y f).coeff 2).coeff 0≠((shiftBi x y h).coeff 2).coeff 0*(taylor x P).coeff 1:=by
 let a:=shiftBi x y f
 let b:=shiftBi x y h
 have contact' (R:L[X]) (r0:(taylor x R).eval 0=y) (rg:f.eval R=h.eval R*R.derivative):
   leading a ((taylor x R).coeff 1)=leading b ((taylor x R).coeff 1)*(taylor x R).coeff 1 ∧
   (taylor x (h.eval R)).coeff 2=leading b ((taylor x R).coeff 1) ∧
   ((taylor x (h.eval R)).coeff 2=0→(taylor x (h.eval R)).coeff 3=0→
    side a ((taylor x R).coeff 1)+(a.coeff 2).coeff 0*((taylor x R).coeff 2)^2=
    (side b ((taylor x R).coeff 1)+(b.coeff 2).coeff 0*((taylor x R).coeff 2)^2)*(taylor x R).coeff 1):=by
  have c:=contact a b ((shift_degree f x y).le.trans fc)
   ((shift_degree h x y).le.trans (by omega)) fo ho hodd fodd fe (taylor x R-C y)
   (by rw[coeff_zero_eq_eval_zero,eval_sub,r0,eval_C,sub_self]) (by
    unfold a b
    rw[shifted_eval,shifted_eval,rg,taylor_mul,taylor_derivative,derivative_sub,derivative_C,sub_zero])
  unfold b at c
  rw[shifted_eval] at c
  simpa only [coeff_sub,coeff_C,ite_eq_right (show (1:ℕ)≠0 by decide),ite_eq_right (show (2:ℕ)≠0 by decide),sub_zero] using c
 obtain ⟨pf,ph,pd⟩:=contact' P p0 pg
 obtain ⟨wf,wh,_⟩:=contact' W w0 wg
 obtain ⟨n,c⟩:=stiff a b fo ho ex (fodd 1 1 rfl rfl) (by unfold b;rw[hodd 1 rfl,coeff_zero])
  ne (ph.symm.trans p2) pf wf
 exact ⟨wh ▸ n,c⟩
private theorem take (d:Deck L) (e:Deck L):
  (d.overlay e).cost=d.cost+e.cost+2*(∑ k∈e.keys,weight d k*e.wt k):=by
 rw[Deck.overlay_cost]
 simp only[weight,ite_mul,zero_mul]
theorem base_reward (d:Deck L) {y z:L} {P:L[X]} (py:P.eval 0=y) (pz:P.coeff 1=z):
  weight d [y]+weight d [y,z]≤d.reward P:=by
 have h:keyMatches [y] P:=by simp[keyMatches,coeff_zero_eq_eval_zero,py]
 have g:keyMatches [y,z] P:=by
  rw[matches_cons]
  simp only[keyMatches,List.length_singleton,Fin.forall_fin_one,Fin.val_zero,sectionTail_coeff,zero_add]
  simp[py,pz]
 let U:Finset (List L):={[y],[y,z]}
 have sub:U.filter (·∈d.keys) ⊆ d.keys:=fun _ t=>(Finset.mem_filter.mp t).2
 unfold Deck.reward
 refine le_trans ?_ (Finset.sum_le_sum_of_subset sub)
 rw[Finset.sum_filter]
 unfold U
 rw[Finset.sum_insert (by simp),Finset.sum_singleton]
 simp[h,g,weight]
private theorem two (P:L[X]) (y z:L):keyMatches [y,z] P↔P.eval 0=y∧P.coeff 1=z:=by
 rw[matches_cons]
 simp only[keyMatches,List.length_singleton,Fin.forall_fin_one,Fin.val_zero,
  sectionTail_coeff,zero_add]
 simp[eq_comm]
private theorem one (P:L[X]) (y:L):keyMatches [y] P↔P.eval 0=y:=by
 simp[keyMatches,coeff_zero_eq_eval_zero]

/-- A key of weight at most one unit can take the entire bonus at the
first coefficient. The extra cross term fits exactly at one unit. -/
private noncomputable def single70 (y:L):Deck L where
 keys:={[y]}
 wt:=fun _=>40500
 pos:=by intro k hk;simp at hk;subst k;simp
 unit:=by intro k _;exact ⟨by decide,by decide⟩
theorem bonus70 (d:Deck L) (y:L) (sm:weight d [y]≤10000):
 ∃e:Deck L,e.cost≤d.cost+2450250000∧[y]∈e.keys∧40500≤e.wt [y]∧∀P:L[X],
  d.reward P+(if P.eval 0=y then 40500 else 0)≤e.reward P∧e.count P≤d.count P+2:=by
 refine ⟨d.overlay (single70 y),?_,Finset.mem_union.mpr (Or.inr (by simp[single70])),?_,?_⟩
 ·rw[take]
  simp only[Deck.cost,single70,Finset.sum_singleton]
  omega
 ·simp[Deck.overlay,single70]
 intro P
 constructor
 ·rw[Deck.overlay_reward]
  simp only[Deck.reward,single70,Finset.sum_singleton,one,le_refl]
 refine (Deck.overlay_count _ _ _).trans (Nat.add_le_add_left ?_ _)
 simp only[Deck.count,single70,Finset.sum_singleton]
 split <;> decide
private noncomputable def twin (y w:L) (c:List L) (len:2≤c.length):Deck L where
 keys:={[y],c,[y,w]}
 wt:=fun k=>if k=[y] then 27000 else 13500
 pos:=by
  intro k hk
  simp at hk
  rcases hk with rfl|rfl|rfl
  ·simp
  ·intro h;simp[h] at len
  ·simp
 unit:=by intro k _;split<;>exact ⟨by decide,by decide⟩
theorem branch (f h:BiPoly L) (x y:L) (fc:f.natDegree≤5) (hc:h.natDegree=4)
  (fo:OrdinaryOrder (shiftBi x y f) 2) (ho:OrdinaryOrder (shiftBi x y h) 2)
  (ex:¬OrdinaryOrder (shiftBi x y f) 3∨¬OrdinaryOrder (shiftBi x y h) 3)
  (hodd:∀j:ℕ,j%2=1→(shiftBi x y h).coeff j=0)
  (fodd:∀a b:ℕ,a%2=1→b%2=1→((shiftBi x y f).coeff b).coeff a=0)
  (fe:∀j,(shiftBi x y f).coeff (2*j+1)=((shiftBi x y h).coeff (2*j)).derivative)
  (V:Finset L) (size:V.card=2) (d:Deck L)
  (weight_eq:∀k:List L,k.head?=some y→ weight d k=0∨weight d k=10000∨weight d k=20000)
  (F:L[X]→Prop)
  (graph:∀P,F P→ h.eval P≠0∧f.eval P=h.eval P*P.derivative)
  (raw:∀P,F P→ d.reward (taylor x P)=10000*rootMultiplicity x (h.eval P))
  (full:∀z∈V,∃P,F P∧(taylor x P).eval 0=y∧(taylor x P).coeff 1=z)
  (hit:∀P,F P→(taylor x P).eval 0=y→(taylor x P).coeff 1∈V):
  ∃e:Deck L,e.cost≤d.cost+2450250000∧[y]∈e.keys∧40500≤e.wt [y]∧∀P,F P→
   d.reward (taylor x P)+(if (taylor x P).eval 0=y then 40500 else 0)≤e.reward (taylor x P) ∧
   e.count (taylor x P)≤d.count (taylor x P)+2:=by
 by_cases sm:weight d [y]≤10000
 ·obtain ⟨e,c,k,w,pay⟩:=bonus70 d y sm
  exact ⟨e,c,k,w,fun P _=>pay (taylor x P)⟩
 have lo:=weight_eq [y] rfl
 have main70:weight d [y]=20000:=by omega
 have v (P:L[X]) (hp:F P) (py:(taylor x P).eval 0=y) {z:L} (pz:(taylor x P).coeff 1=z)
   (i:ℕ) (budget:10000*i<weight d [y]+weight d [y,z]):(taylor x (h.eval P)).coeff i=0:=by
  have a:=base_reward d py pz
  rw[raw P hp] at a
  have ne:= (graph P hp).1
  have lb:i+1≤rootMultiplicity x (h.eval P):=by omega
  have b:=(le_rootMultiplicity_iff ne).mp lb
  obtain ⟨c,e⟩:=b
  apply X_pow_dvd_iff.mp _ _ (show i < i+1 by omega)
  rw[e,taylor_mul,taylor_pow]
  simp[taylor_apply,add_comm]
 obtain ⟨z,w,ne,eq,larger⟩:∃z w:L,z≠w∧V={z,w}∧weight d [y,w]≤weight d [y,z]:=by
  obtain ⟨z,w,ne,eq⟩:=Finset.card_eq_two.mp size
  rcases le_total (weight d [y,w]) (weight d [y,z]) with a|a
  ·exact ⟨z,w,ne,eq,a⟩
  ·exact ⟨w,z,ne.symm,eq.trans (Finset.pair_comm z w),a⟩
 have zc:=weight_eq [y,z] rfl
 have wc:=weight_eq [y,w] rfl
 obtain ⟨c,len,neq,cap,atZ,onZ⟩:∃c:List L,2≤c.length∧c≠[y,w]∧
   2*weight d [y]+weight d c+weight d [y,w]≤50000∧
   (∀Q:L[X],keyMatches c Q→Q.coeff 1=z)∧
   ∀Q,F Q→(taylor x Q).eval 0=y→(taylor x Q).coeff 1=z→keyMatches c (taylor x Q):=by
  by_cases easy:2*weight d [y]+weight d [y,z]+weight d [y,w]≤50000
  ·exact ⟨[y,z],le_rfl,by simp[ne],easy,fun Q h=>((two _ _ _).mp h).2,fun Q _ hy hz=>(two _ _ _).mpr ⟨hy,hz⟩⟩
  obtain ⟨P,hp,py,pz⟩:=full z (by simp[eq])
  obtain ⟨W,hw,wy,wz⟩:=full w (by simp[eq])
  have n:(taylor x P).coeff 1≠(taylor x W).coeff 1:=by rwa [pz,wz]
  obtain ⟨r,u⟩:=stiff_shift f h x y fc hc fo ho ex hodd fodd fe py wy (graph P hp).2
   (graph W hw).2 n (v P hp py pz 2 (by omega))
  have h0:weight d [y]=20000∧weight d [y,z]=20000∧weight d [y,w]=0:=by
   have hw0:weight d [y]+weight d [y,w]≤20000:=by
    by_contra! hg
    exact r (v W hw wy wz 2 (by omega))
   omega
  have br:=base_reward d py pz
  rw[raw P hp] at br
  obtain ⟨c,len,cost,atZ,common⟩:=key60 (lc:=10000) (by decide) _ py pz (raw P hp) (by omega) h0.1 h0.2.1 weight_eq
  have neq:c≠[y,w]:=by intro a;rw[a] at len;simp at len
  refine ⟨c,by omega,neq,by omega,atZ,?_⟩
  intro Q hq qy qz
  apply common
  have conv (S:L[X]) (hs:F S):(shiftBi x y f).eval (taylor x S-C y)=(shiftBi x y h).eval (taylor x S-C y)*(taylor x S-C y).derivative:=by
   rw[shifted_eval,shifted_eval,(graph S hs).2,taylor_mul,taylor_derivative,derivative_sub,derivative_C,sub_zero]
  rw[←sub_sub_sub_cancel_right (taylor x Q) (taylor x P) (C y)]
  apply meet60 _ _ ((shift_degree f x y).le.trans fc) ((shift_degree h x y).le.trans (by omega))
   hodd fe _ _ (conv P hp) (conv Q hq)
  ·simp[py]
  ·simp[qy]
  ·simpa [coeff_sub,pz,qz] using u
  ·rw[shifted_eval,taylor_power_dvd]
   exact (le_rootMultiplicity_iff (graph P hp).1).mp le_rfl
 have a:c≠[y]:=by intro e;rw[e] at len;simp at len
 refine ⟨d.overlay (twin y w c len),?_,Finset.mem_union.mpr (Or.inr (by simp[twin])),?_,?_⟩
 ·rw[take]
  unfold Deck.cost
  simp[twin,a,Ne.symm a,neq]
  omega
 ·simp only[Deck.overlay,twin,Finset.mem_insert,Finset.mem_singleton,true_or,↓reduceIte]
  unfold weight at main70
  omega
 intro P hp
 have choose:(taylor x P).eval 0=y→(taylor x P).coeff 1=z∨(taylor x P).coeff 1=w:=by
  intro h
  simpa [eq] using hit P hp h
 constructor
 ·rw[Deck.overlay_reward]
  apply Nat.add_le_add_left
  unfold Deck.reward
  by_cases h:(taylor x P).eval 0=y
  ·rcases choose h with r|r
   ·simp[twin,a,Ne.symm a,neq,h,one,two,onZ P hp h r];omega
   ·simp[twin,a,Ne.symm a,neq,h,one,two,r];omega
  ·simp[h]
 refine (Deck.overlay_count _ _ _).trans (Nat.add_le_add_left ?_ _)
 change (∑k∈({[y],c,[y,w]}:Finset (List L)),if keyMatches k (taylor x P) then 1 else 0)≤_
 rw[Finset.sum_insert (by simp[Ne.symm a]),Finset.sum_insert (by simp[neq]),Finset.sum_singleton]
 by_cases h:keyMatches c (taylor x P)
 ·have r:=(atZ _ h).trans_ne ne
  rw[if_pos h,if_neg (fun v=>r ((two _ _ _).mp v).2)]
  split<;>decide
 ·rw[if_neg h]
  split_ifs<;>decide

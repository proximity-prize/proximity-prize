import ProximityPrize.SubmissionBinaryLower.GroupOfWeightedResultant
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.Ew
section
open Polynomial ubi NQ
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
structure VU (L:Type*) where
 keys:Finset (List L)
 wt:List L->ℕ
 pos:∀e∈keys,e≠[]
 unit:∀e∈keys,10000<=wt e/\5∣wt e
variable {L:Type*} [Field L] [CharP L 2]
noncomputable def VU.cost (d:VU L):ℕ:= ∑k∈d.keys,(d.wt k)^2
noncomputable def VU.acw (d:VU L)(P:L[X]):ℕ:=
 ∑k∈d.keys,if aiG k P then d.wt k else 0
noncomputable def VU.count (d:VU L)(P:L[X]):ℕ:=
 ∑k∈d.keys,if aiG k P then 1 else 0
end
section
open Polynomial ubi NQ lY
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority:=high) "X" => Polynomial.X
namespace TK
noncomputable abbrev ι:K →+* L:=algebraMap K L
noncomputable abbrev x (i:I):=ι (BinaryIRSProfile.domain i)
noncomputable abbrev y (D:kA)(i:I):=ι (D.y i)
noncomputable abbrev a (D:kA)(i:I):=ι ((D.gj 2).eval (BinaryIRSProfile.domain i))
noncomputable abbrev f (D:kA):BiPoly L:=D.f0.map (mapRingHom ι)
noncomputable abbrev h (D:kA):BiPoly L:=D.f1.map (mapRingHom ι)
abbrev H(D:kA):=D.W_F-1048574
abbrev R(D:kA):=4*D.W_F+5*H D-20*1048575
noncomputable abbrev sf (D:kA)(i:I):=tU (x i) (y D i) (f D)
noncomputable abbrev sh (D:kA)(i:I):=tU (x i) (y D i) (h D)
end TK
open TK
structure adH (D:kA):Prop where
 fc:(f D).natDegree<=5
 hc:(h D).natDegree=4
 rn:resultant (f D) (h D) 5 4≠0
 rd:(resultant (f D) (h D) 5 4).natDegree<=R D
 fw:amw 1048575 D.W_F (f D)
 hw:amw 1048575 (H D) (h D)
 inf:residue (aya 1048575 D.W_F (f D))≠0\/residue (aya 1048575 (H D) (h D))≠0
 prim:∀z:L,residue (tU z 0 (f D))≠0\/residue (tU z 0 (h D))≠0
 low:∀i:I,D.k i<=1 -> ∃m:ℕ,(m=2*D.k i-1\/m=2*D.k i) /\
  Oi (sf D i) m/\Oi (sh D i) m /\
  (¬Oi (sf D i) (m+1)\/¬Oi (sh D i) (m+1))
 hodd:∀(i:I)(j:ℕ),j%2=1->(sh D i).coeff j=0
 fodd:∀(i:I)(a b:ℕ),a%2=1->b%2=1->((sf D i).coeff b).coeff a=0
 two:∀i:I,D.k i=2->residue (sh D i)=monomial 4 (a D i) /\
  Oi (sf D i) 3/\Oi (sh D i) 3 /\
  Oi (aim (sf D i) (sh D i)) 5 /\
  (¬Oi (sf D i) 5\/¬Oi (sh D i) 5)
 fr:∀i:I,residue (sh D i)=0->residue (sf D i)≠0
 fe:∀(i:I)(j:ℕ),(sf D i).coeff (2*j+1)=((sh D i).coeff (2*j)).derivative
 ec:∀(i:I)(j:ℕ),((sf D i).coeff (2*j)).derivative=0
 three:∀i:I,D.k i=3->Oi (sh D i) 5/\¬Oi (sh D i) 6 /\
  Oi (aim (sf D i) (sh D i)) 7
 force:∀i:I,D.k i=3 -> ∀P:L[X],(f D).eval P=(h D).eval P*P.derivative ->
  P.eval (x i)=y D i
end
section
open Polynomial ubi NQ
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
variable {L:Type*} [Field L] [CharP L 2]
section
lemma u8R(E:List (Event L))(f:E.Pairwise (fun x y=>x.1≠y.1))
  (pos:∀e∈E,0< e.2)(a:∀e∈E,e.1≠[]):
  ∃ d:VU L,d.cost=10000^2*aOY E /\
   (∀P:L[X],d.acw P=10000*aAQ E P/\d.count P<=aAQ E P) /\
   (∀k,k∈d.keys↔∃ n,(k,n)∈E)/\(∀e∈E,d.wt e.1=10000*e.2):=by
 induction E with
 | nil=>
  refine⟨⟨∅,fun _=>0,by simp,by simp⟩,?_⟩
  simp[VU.cost,VU.count,VU.acw,aAQ,aOY]
 | cons e E ih=>
  obtain⟨diff,Tj⟩:=List.pairwise_cons.mp f
  obtain⟨d,c,r,key,wt⟩:=ih Tj (fun j m=>pos j (List.mem_cons_of_mem _ m))
   (fun j m=>a j (List.mem_cons_of_mem _ m))
  have p:e.1 ∉ d.keys:=by
   intro h
   obtain⟨n,o⟩:=(key e.1).mp h
   exact diff _ o rfl
  let w (k:List L):=if k=e.1 then 10000*e.2 else d.wt k
  have l (k:List L)(b:k∈d.keys):w k=d.wt k:=by
   exact if_neg (by rintro rfl;exact p b)
  have g:w e.1=10000*e.2:=if_pos rfl
  have q:=pos e (List.mem_cons_self ..)
  let s:VU L:={
   keys:=insert e.1 d.keys
   wt:=w
   pos:=by
    intro k b
    rcases Finset.mem_insert.mp b with rfl | b
    ·exact a _ (List.mem_cons_self ..)
    ·exact d.pos _ b
   unit:=by
    intro k b
    rcases Finset.mem_insert.mp b with rfl | b
    ·rw[g]
     exact⟨by omega,⟨2000*e.2,by ring⟩⟩
    ·rw[l k b]
     exact d.unit _ b}
  refine⟨s,?_,?_,?_,?_⟩
  ·have h:(∑k∈d.keys,(w k)^2)=d.cost:=
    Finset.sum_congr rfl fun k b=>by rw[l k b]
   change (∑k∈insert e.1 d.keys,(w k)^2)=_
   rw[Finset.sum_insert p,h,g,c]
   simp only[aOY,List.map_cons,List.sum_cons]
   ring
  ·intro P
   have h:(∑k∈d.keys,if aiG k P then w k else 0)=d.acw P:=
    Finset.sum_congr rfl fun k b=>by rw[l k b]
   obtain⟨rr,dc⟩:=r P
   have z:aAQ (e::E) P=(if aiG e.1 P then e.2 else 0)+aAQ E P:=rfl
   constructor
   ·change (∑k∈insert e.1 d.keys,if aiG k P then w k else 0)=_
    rw[Finset.sum_insert p,h,g,rr,z]
    split_ifs<;>ring
   ·change (∑k∈insert e.1 d.keys,if aiG k P then 1 else 0)<=_
    rw[Finset.sum_insert p,z]
    unfold VU.count at dc
    split_ifs<;>omega
  ·intro k
   change k∈insert e.1 d.keys↔_
   rw[Finset.mem_insert,key]
   constructor
   ·rintro(rfl | ⟨n,o⟩)
    ·exact⟨e.2,List.mem_cons_self ..⟩
    ·exact⟨n,List.mem_cons_of_mem _ o⟩
   ·rintro⟨n,o⟩
    rcases List.mem_cons.mp o with t | o
    ·exact Or.inl (congrArg Prod.fst t)
    ·exact Or.inr ⟨n,o⟩
  ·intro j m
   change w j.1=_
   rcases List.mem_cons.mp m with rfl | m
   ·exact g
   ·exact(l _ ((key j.1).mpr ⟨j.2,m⟩)).trans (wt _ m)
end
namespace VU
noncomputable def aBR (d e:VU L):VU L where
 keys:=d.keys∪e.keys
 wt:=fun k=>(if k∈d.keys then d.wt k else 0)+(if k∈e.keys then e.wt k else 0)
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
    exact(d.unit _ h).1.trans (Nat.le_add_right _ _)
   ·rw[if_pos h]
    exact(e.unit _ h).1.trans (Nat.le_add_left _ _)
  ·refine dvd_add ?_ ?_
   ·split_ifs with h
    ·exact(d.unit _ h).2
    ·exact dvd_zero 5
   ·split_ifs with h
    ·exact(e.unit _ h).2
    ·exact dvd_zero 5
lemma sum_extend{J:Type*}{s t:Finset J}(h:s⊆t)(f:J->ℕ):
  (∑k∈t,if k∈s then f k else 0)=∑k∈s,f k:=by
 rw[<- Finset.sum_filter]
 have u:t.filter (fun k=>k∈s)=s:=by
  ext k
  exact Finset.mem_filter.trans (and_iff_right_of_imp fun x=>h x)
 rw[u]
lemma u7x(d e:VU L):
  (d.aBR e).cost=d.cost+e.cost+2*(∑ k∈e.keys,if k∈d.keys then d.wt k*e.wt k else 0):=by
 unfold cost
 let t:=d.keys∪e.keys
 have a:d.keys⊆t:=Finset.subset_union_left
 have b:e.keys⊆t:=Finset.subset_union_right
 conv_rhs=>
  rw[<-sum_extend a (fun k=>(d.wt k)^2),<-sum_extend b (fun k=>(e.wt k)^2),
   <-sum_extend b (fun k=>if k∈d.keys then d.wt k*e.wt k else 0),Finset.mul_sum,
   <-Finset.sum_add_distrib,<-Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro k _
 simp only[aBR]
 split_ifs<;>ring
lemma u49(d e:VU L)(P:L[X]):
  (d.aBR e).acw P=d.acw P+e.acw P:=by
 unfold acw
 let t:=d.keys∪e.keys
 have a:d.keys⊆t:=Finset.subset_union_left
 have b:e.keys⊆t:=Finset.subset_union_right
 conv_rhs=>
  rw[<-sum_extend a (fun k=>if aiG k P then d.wt k else 0),
   <-sum_extend b (fun k=>if aiG k P then e.wt k else 0),<-Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro k _
 simp only[aBR]
 split_ifs<;>ring
lemma u48(d e:VU L)(P:L[X]):
  (d.aBR e).count P<=d.count P+e.count P:=by
 unfold count
 let t:=d.keys∪e.keys
 have a:d.keys⊆t:=Finset.subset_union_left
 have b:e.keys⊆t:=Finset.subset_union_right
 conv_rhs=>
  rw[<-sum_extend a (fun k=>if aiG k P then 1 else 0),
   <-sum_extend b (fun k=>if aiG k P then 1 else 0),<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro k c
 rcases Finset.mem_union.mp c with h|h
 ·rw[if_pos h]
  exact Nat.le_add_right _ _
 ·rw[if_pos h]
  exact Nat.le_add_left _ _
end VU
end
end ProximityPrize.SubmissionBinaryLower.Ew
end
namespace ProximityPrize.SubmissionBinaryLower.Ew.bui
open Polynomial ubi NQ
open scoped Classical BigOperators
section
set_option maxHeartbeats 650000
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type*} [Field L] [CharP L 2]
private lemma jcp(H T U:L[X])(m:ℕ)(v:(X:L[X])^m∣H)(b:U.eval 0≠0)
  (c:(H*T).derivative=T^2*U):(X:L[X])^(m-1)∣T:=by
 by_cases z:T=0
 ·rw[z];exact dvd_zero _
 have n:U≠0:=by intro h;apply b;simp[h]
 let j:=rootMultiplicity 0 T
 have r:(X:L[X])^j∣T:=by simpa using (le_rootMultiplicity_iff z).mp (le_rfl:j<=_)
 have d:(X:L[X])^(m+j)∣H*T:=by rw[pow_add];exact mul_dvd_mul v r
 have t:(X:L[X])^(m+j-1)∣(H*T).derivative:=by
  obtain⟨q,e⟩:=d
  rw[e,derivative_mul,derivative_X_pow]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
 rw[c] at t
 have a:=(le_rootMultiplicity_iff (mul_ne_zero (pow_ne_zero 2 z) n) (a:=0)).mpr
   (show (X-C 0)^(m+j-1)∣T^2*U by simpa using t)
 rw[rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 z) n),rootMultiplicity_eq_zero b,pow_two,rootMultiplicity_mul (mul_ne_zero z z)] at a
 exact dvd_trans (pow_dvd_pow _ (show m-1<=j by unfold j at *;omega)) r
lemma i9P(f h:BiPoly L)(s:f.natDegree<=5)(t:h.natDegree<=5)
  (a:∀j:ℕ,j%2=1->h.coeff j=0)
  (d:∀j,f.coeff (2*j+1)=(h.coeff (2*j)).derivative)
  (P Q:L[X])(o:f.eval P=h.eval P*P.derivative)(q:f.eval Q=h.eval Q*Q.derivative)
  (p0:P.eval 0=0)(p:Q.eval 0=0)(b:(f.coeff 2).coeff 0≠(h.coeff 2).coeff 0*Q.coeff 1)
  (m:ℕ)(v:(X:L[X])^m∣h.eval P):(X:L[X])^(m-1)∣Q-P:=by
 rw[CharTwo.sub_eq_add]
 let U:=f.coeff 2+f.coeff 3*Q+(f.coeff 4+f.coeff 5*Q)*(Q+P)^2+(h.coeff 2+h.coeff 4*(Q+P)^2)*Q.derivative
 refine jcp (h.eval P) _ U m v ?_ ?_
 ·simp only[U,eval_add,eval_mul,eval_pow,p,p0,zero_add,mul_zero,add_zero,ne_eq,<-coeff_zero_eq_eval_zero,coeff_derivative]
  simpa [<-CharTwo.sub_eq_add,sub_eq_zero] using b
 have c (T:L[X]):h.eval T=h.coeff 0+h.coeff 2*T^2+h.coeff 4*T^4:=by
  rw[eval_eq_sum_range' (n:=6) (by omega)]
  simp[Finset.sum_range_succ,a 1 rfl,a 3 rfl,a 5 rfl]
 have l:(h.eval P).derivative=f.coeff 1+f.coeff 3*P^2+f.coeff 5*P^4:=by
  have g:(P^2).derivative=0:=by simp[pow_two,CharTwo.add_self_eq_zero,mul_comm]
  have k:(P^4).derivative=0:=by rw[show 4=2*2 by decide,pow_mul,pow_two (P^2),derivative_mul];simp[g]
  rw[c,derivative_add,derivative_add,derivative_mul,derivative_mul,g,k,
   <-show f.coeff 1=(h.coeff 0).derivative from d 0,<-show f.coeff 3=(h.coeff 2).derivative from d 1,<-show f.coeff 5=(h.coeff 4).derivative from d 2]
  ring
 have e:h.eval P*P.derivative+h.eval Q*Q.derivative=f.eval P+f.eval Q:=by rw[o,q]
 rw[c,c,eval_eq_sum_range' (n:=6) (by omega),eval_eq_sum_range' (n:=6) (by omega)] at e
 simp only[Finset.sum_range_succ,Finset.sum_range_zero,zero_add] at e
 rw[derivative_mul,l,c,derivative_add]
 unfold U
 rw[CharTwo.add_sq]
 have r:(2:L[X])=0:=CharTwo.two_eq_zero
 linear_combination e+(f.coeff 0+f.coeff 1*(Q+P)+f.coeff 3*P^3+f.coeff 5*P^5-(f.coeff 4+f.coeff 5*Q)*P^2*Q^2-
  (h.coeff 2*Q^2+h.coeff 4*Q^4+h.coeff 4*P^2*Q^2)*Q.derivative)*r
end
section
set_option maxHeartbeats 600000
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type*} [Field L]
noncomputable def weight (d:VU L)(k:List L):ℕ:=if k∈d.keys then d.wt k else 0
lemma jRk{d:VU L}{y z:L}{m lc:ℕ}(l:0<lc)(P:L[X])(A:P.eval 0=y)(C:P.coeff 1=z)
  (raw:d.acw P=lc*m)(EV:4<=m)(a:weight d [y]=2*lc)(b:weight d [y,z]=2*lc)
  (wf:∀k:List L,k.head?=some y->weight d k=0\/weight d k=lc\/weight d k=2*lc):
  ∃c:List L,3<=c.length/\weight d c<=lc/\(∀Q:L[X],aiG c Q->Q.coeff 1=z)/\∀Q:L[X],(X:L[X])^(m-1)∣Q-P->aiG c Q:=by
 let k (j:ℕ):=List.ofFn (fun i:Fin (j+1)=>P.coeff i.val)
 have g (j:ℕ):(k j).length=j+1:=by simp[k]
 have o (j:ℕ):aiG (k j) P:=by
  intro i
  exact(List.get_ofFn (fun i:Fin (j+1)=>P.coeff i.val) i).symm
 have w (j:ℕ):(k j).head?=some y:=by simp[k,List.ofFn_succ,coeff_zero_eq_eval_zero,A]
 suffices ∃j∈Finset.range (m-1),weight d (k j)<=lc by
  obtain⟨j,hj,lj⟩:=this
  have H:2<=j:=by
   by_contra! t
   interval_cases j
   ·rw[show k 0=[y] by simp[k,List.ofFn_succ,coeff_zero_eq_eval_zero,A],a] at lj;omega
   ·rw[show k 1=[y,z] by simp[k,List.ofFn_succ,coeff_zero_eq_eval_zero,A,C],b] at lj;omega
  refine⟨k j,by rw[g];omega,lj,?_,?_⟩
  ·intro Q r
   let i:Fin (k j).length:=⟨1,by rw[g];omega⟩
   exact(r i).trans (((o j i).symm).trans C)
  intro Q E i
  have N:=Finset.mem_range.mp hj
  have M:=i.isLt
  have J:=g j
  have c:=X_pow_dvd_iff.mp E i.val (by omega)
  rw[coeff_sub,sub_eq_zero] at c
  exact c.trans (o j i)
 by_contra! B
 have e (j:ℕ)(hj:j∈Finset.range (m-1)):weight d (k j)=2*lc:=by
  have t:=B j hj
  have v:=wf _ (w j)
  omega
 have p:(Finset.range (m-1)).image k⊆d.keys:=by
  intro q r
  obtain⟨j,hj,rfl⟩:=Finset.mem_image.mp r
  by_contra G
  have t:=B j hj
  simp[weight,G] at t
 have s:Function.Injective k:=by
  intro i j h
  have u:=congrArg List.length h
  simpa only[g,Nat.add_right_cancel_iff] using u
 have n:=(Finset.sum_le_sum_of_subset (f:=fun q=>if aiG q P then d.wt q else 0) p)
 rw[Finset.sum_image s.injOn] at n
 change (∑j∈Finset.range (m-1),if aiG (k j) P then d.wt (k j) else 0)<=d.acw P at n
 have D (j:ℕ)(hj:j∈Finset.range (m-1)):(if aiG (k j) P then d.wt (k j) else 0)=2*lc:=by
  rw[if_pos (o j),<-e j hj,weight,if_pos (p (Finset.mem_image_of_mem k hj))]
 rw[Finset.sum_congr rfl D,Finset.sum_const,Finset.card_range,smul_eq_mul,raw] at n
 have x:=Nat.mul_lt_mul_of_pos_right (show m<(m-1)*2 by omega) l
 rw[Nat.mul_assoc,Nat.mul_comm m] at x
 exact x.not_ge n
end
end ProximityPrize.SubmissionBinaryLower.Ew.bui
section
namespace ProximityPrize.SubmissionBinaryLower.Ew
open Polynomial ubi NQ
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
variable {L:Type*} [Field L] [CharP L 2]
local notation (priority:=high) "X" => Polynomial.X
namespace bui
private lemma cm0(a b:L[X]):(a*b).coeff 0=a.coeff 0*b.coeff 0:=by
 simp[coeff_zero_eq_eval_zero]
private lemma cm1(a b:L[X]):(a*b).coeff 1=a.coeff 0*b.coeff 1+a.coeff 1*b.coeff 0:=by
 rw[coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
 simp[Finset.sum_range_succ]
private lemma cm2(a b:L[X]):(a*b).coeff 2=
  a.coeff 0*b.coeff 2+a.coeff 1*b.coeff 1+a.coeff 2*b.coeff 0:=by
 rw[coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
 simp[Finset.sum_range_succ]
private lemma cm3(a b:L[X]):(a*b).coeff 3=
  a.coeff 0*b.coeff 3+a.coeff 1*b.coeff 2+a.coeff 2*b.coeff 1+a.coeff 3*b.coeff 0:=by
 rw[coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
 simp[Finset.sum_range_succ]
private lemma cm4(a b:L[X]):(a*b).coeff 4=
  a.coeff 0*b.coeff 4+a.coeff 1*b.coeff 3+a.coeff 2*b.coeff 2+a.coeff 3*b.coeff 1+a.coeff 4*b.coeff 0:=by
 rw[coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
 simp[Finset.sum_range_succ]
private lemma coeffs(p:BiPoly L)(P:L[X])(l:p.natDegree<=5)
  (a:Oi p 2)(f:(p.coeff 1).coeff 1=0)(g:(p.coeff 1).coeff 3=0)
  (h:(p.coeff 3).coeff 1=0)(b:P.coeff 0=0):
  (p.eval P).coeff 0=0/\(p.eval P).coeff 1=0 /\
  (p.eval P).coeff 2=(p.coeff 0).coeff 2+(p.coeff 2).coeff 0*(P.coeff 1)^2 /\
  (p.eval P).coeff 3=(p.coeff 0).coeff 3+(p.coeff 1).coeff 2*P.coeff 1+
   (p.coeff 2).coeff 1*(P.coeff 1)^2+(p.coeff 3).coeff 0*(P.coeff 1)^3 /\
  (p.eval P).coeff 4=(p.coeff 0).coeff 4+(p.coeff 2).coeff 2*(P.coeff 1)^2+
   (p.coeff 4).coeff 0*(P.coeff 1)^4+(p.coeff 2).coeff 0*(P.coeff 2)^2+
   ((p.coeff 1).coeff 2+(p.coeff 3).coeff 0*(P.coeff 1)^2)*P.coeff 2:=by
 have c:=a 0 0 (by decide)
 have e:=a 1 0 (by decide)
 have d:=a 0 1 (by decide)
 have j:(P*P).coeff 3=0:=by
  rw[cm3,b,zero_mul,mul_zero,add_zero,mul_comm (P.coeff 2),zero_add,CharTwo.add_self_eq_zero]
 have k:(P*P).coeff 4=(P.coeff 2)^2:=by
  rw[cm4,b,zero_mul,mul_zero,zero_add,add_zero,mul_comm (P.coeff 3),add_right_comm,
   CharTwo.add_self_eq_zero,zero_add,pow_two]
 rw[eval_eq_sum_range' (n:=6) (by omega)]
 simp only[Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_succ,pow_zero,one_mul,mul_one,
  coeff_add,j,k,cm2,cm3,cm4,cm0,cm1,b,c,d,e,f,g,h,
  zero_mul,mul_zero,add_zero,zero_add]
 ring_nf
 simp
private def leading(p:BiPoly L)(z:L):L:=(p.coeff 0).coeff 2+(p.coeff 2).coeff 0*z^2
private def side(p:BiPoly L)(z:L):L:=(p.coeff 0).coeff 4+(p.coeff 2).coeff 2*z^2+(p.coeff 4).coeff 0*z^4
private lemma aed(p q:BiPoly L)(u:p.natDegree<=5)(v:q.natDegree<=5)
  (s:Oi p 2)(t:Oi q 2)
  (f:∀j:ℕ,j%2=1->q.coeff j=0)
  (e:∀a b:ℕ,a%2=1->b%2=1->(p.coeff b).coeff a=0)
  (n:∀j,p.coeff (2*j+1)=(q.coeff (2*j)).derivative)
  (P:L[X])(r:P.coeff 0=0)(g:p.eval P=q.eval P*P.derivative):
  leading p (P.coeff 1)=leading q (P.coeff 1)*P.coeff 1 /\
  (q.eval P).coeff 2=leading q (P.coeff 1) /\
  ((q.eval P).coeff 2=0->(q.eval P).coeff 3=0->
   side p (P.coeff 1)+(p.coeff 2).coeff 0*(P.coeff 2)^2=
   (side q (P.coeff 1)+(q.coeff 2).coeff 0*(P.coeff 2)^2)*P.coeff 1):=by
 obtain⟨_,_,f2,_,f4⟩:=coeffs p P u s (e 1 1 rfl rfl) (e 3 1 rfl rfl) (e 1 3 rfl rfl) r
 have m:=f 1 rfl
 have o:=f 3 rfl
 obtain⟨a,b,h2,hc,h4⟩:=coeffs q P v t (by rw[m,coeff_zero]) (by rw[m,coeff_zero])
  (by rw[o,coeff_zero]) r
 have h:P.derivative.coeff 0=P.coeff 1:=by simp[coeff_derivative]
 refine⟨?_,h2,?_⟩
 ·change _=leading q (P.coeff 1)*_
  unfold leading
  rw[<-f2,g,cm2,a,b,h,h2,zero_mul,zero_mul,zero_add,zero_add]
 intro c d
 have k:(p.coeff 1).coeff 2=(q.coeff 0).coeff 3:=by
  rw[show p.coeff 1=(q.coeff 0).derivative from n 0,coeff_derivative]
  simp[CharTwo.two_eq_zero]
 have l:(p.coeff 3).coeff 0=(q.coeff 2).coeff 1:=by
  rw[show p.coeff 3=(q.coeff 2).derivative from n 1,coeff_derivative]
  simp
 rw[m,o] at hc h4
 simp only[coeff_zero,zero_mul,add_zero] at hc h4
 rw[k,l,<-hc,d,zero_mul,add_zero] at f4
 unfold side
 rw[<-f4,<-h4,g,cm4,a,b,c,d,h]
 simp
private lemma c0R{z w:L}(e:z^2=w^2):z=w:=by
 have t:(z-w)^2=0:=by
  rw[sub_sq,e,show (2:L)=0 from CharTwo.two_eq_zero,zero_mul,zero_mul,sub_zero,CharTwo.add_self_eq_zero]
 exact sub_eq_zero.mp (by by_contra n;exact pow_ne_zero 2 n t)
private lemma jUN(p q:BiPoly L)
  (r:Oi p 2)(s:Oi q 2)
  (l:¬Oi p 3\/¬Oi q 3)
  (c:(p.coeff 1).coeff 1=0)(lW:(q.coeff 1).coeff 1=0)
  {z w:L}(k:z≠w)(h:leading q z=0)(f:leading p z=leading q z*z)
  (g:leading p w=leading q w*w):
  leading q w≠0/\(p.coeff 2).coeff 0≠(q.coeff 2).coeff 0*z:=by
 rw[h,zero_mul] at f
 have u:w^2-z^2≠0:=sub_ne_zero.mpr (fun e=>k (c0R e.symm))
 have b (a:BiPoly L)(a0:leading a z=0):leading a w=(a.coeff 2).coeff 0*(w^2-z^2):=by
  unfold leading at *
  linear_combination a0
 have next (a:BiPoly L)(o:Oi a 2)(one:(a.coeff 1).coeff 1=0)
   (az:leading a z=0)(aw:leading a w=0):Oi a 3:=by
  have v:(a.coeff 2).coeff 0=0:=by
   rw[b a az] at aw
   exact(mul_eq_zero.mp aw).resolve_right u
  unfold leading at az
  rw[v,zero_mul,add_zero] at az
  intro i j x
  by_cases t:i+j<2
  ·exact o i j t
  rcases(show (i=0/\j=2)\/(i=1/\j=1)\/(i=2/\j=0) by omega) with
   ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>assumption
 have n:leading q w≠0:=by
  intro m
  rw[m,zero_mul] at g
  exact l.elim (fun v=>v (next p r c f g)) (fun v=>v (next q s lW h m))
 refine⟨n,?_⟩
 intro a
 have d:leading q w*z=leading q w*w:=by
  rw[<-g,b p f,b q h,a]
  ring
 exact k (mul_left_cancel₀ n d)
lemma mJi(f h:BiPoly L)(x y:L)(o:f.natDegree<=5)(u:h.natDegree=4)
  (k:Oi (tU x y f) 2)(l:Oi (tU x y h) 2)
  (m:¬Oi (tU x y f) 3\/¬Oi (tU x y h) 3)
  (g:∀j:ℕ,j%2=1->(tU x y h).coeff j=0)
  (e:∀a b:ℕ,a%2=1->b%2=1->((tU x y f).coeff b).coeff a=0)
  (p:∀j,(tU x y f).coeff (2*j+1)=((tU x y h).coeff (2*j)).derivative)
  {P W:L[X]}(p0:(taylor x P).eval 0=y)(s:(taylor x W).eval 0=y)
  (r:f.eval P=h.eval P*P.derivative)(t:f.eval W=h.eval W*W.derivative)
  (q:(taylor x P).coeff 1≠(taylor x W).coeff 1)
  (p2:(taylor x (h.eval P)).coeff 2=0):
  (taylor x (h.eval W)).coeff 2≠0 /\
  ((tU x y f).coeff 2).coeff 0≠((tU x y h).coeff 2).coeff 0*(taylor x P).coeff 1:=by
 let a:=tU x y f
 let b:=tU x y h
 have d (R:L[X])(r0:(taylor x R).eval 0=y)(rg:f.eval R=h.eval R*R.derivative):
   leading a ((taylor x R).coeff 1)=leading b ((taylor x R).coeff 1)*(taylor x R).coeff 1 /\
   (taylor x (h.eval R)).coeff 2=leading b ((taylor x R).coeff 1) /\
   ((taylor x (h.eval R)).coeff 2=0->(taylor x (h.eval R)).coeff 3=0->
    side a ((taylor x R).coeff 1)+(a.coeff 2).coeff 0*((taylor x R).coeff 2)^2=
    (side b ((taylor x R).coeff 1)+(b.coeff 2).coeff 0*((taylor x R).coeff 2)^2)*(taylor x R).coeff 1):=by
  have c:=aed a b ((uo8 f x y).le.trans o)
   ((uo8 h x y).le.trans (by omega)) k l g e p (taylor x R-C y)
   (by rw[coeff_zero_eq_eval_zero,eval_sub,r0,eval_C,sub_self]) (by
    unfold a b
    rw[unu,unu,rg,taylor_mul,taylor_derivative,derivative_sub,derivative_C,sub_zero])
  unfold b at c
  rw[unu] at c
  simpa only[coeff_sub,coeff_C,ite_eq_right (show (1:ℕ)≠0 by decide),ite_eq_right (show (2:ℕ)≠0 by decide),sub_zero] using c
 obtain⟨pf,ph,pd⟩:=d P p0 r
 obtain⟨wf,wh,_⟩:=d W s t
 obtain⟨n,c⟩:=jUN a b k l m (e 1 1 rfl rfl) (by unfold b;rw[g 1 rfl,coeff_zero])
  q (ph.symm.trans p2) pf wf
 exact⟨wh ▸ n,c⟩
private lemma take(d:VU L)(e:VU L):
  (d.aBR e).cost=d.cost+e.cost+2*(∑ k∈e.keys,weight d k*e.wt k):=by
 rw[VU.u7x]
 simp only[weight,ite_mul,zero_mul]
lemma hFa(d:VU L){y z:L}{P:L[X]}(b:P.eval 0=y)(c:P.coeff 1=z):
  weight d [y]+weight d [y,z]<=d.acw P:=by
 have h:aiG [y] P:=by simp[aiG,coeff_zero_eq_eval_zero,b]
 have g:aiG [y,z] P:=by
  rw[us6]
  simp only[aiG,List.length_singleton,Fin.forall_fin_one,Fin.val_zero,u2w,zero_add]
  simp[b,c]
 let U:Finset (List L):={[y],[y,z]}
 have a:U.filter (·∈d.keys)⊆d.keys:=fun _ t=>(Finset.mem_filter.mp t).2
 unfold VU.acw
 refine le_trans ?_ (Finset.sum_le_sum_of_subset a)
 rw[Finset.sum_filter]
 unfold U
 rw[Finset.sum_insert (by simp),Finset.sum_singleton]
 simp[h,g,weight]
private lemma two(P:L[X])(y z:L):aiG [y,z] P↔P.eval 0=y/\P.coeff 1=z:=by
 rw[us6]
 simp only[aiG,List.length_singleton,Fin.forall_fin_one,Fin.val_zero,
  u2w,zero_add]
 simp[eq_comm]
private lemma one(P:L[X])(y:L):aiG [y] P↔P.eval 0=y:=by
 simp[aiG,coeff_zero_eq_eval_zero]
private noncomputable def cLz (y:L):VU L where
 keys:={[y]}
 wt:=fun _=>40500
 pos:=by intro k hk;simp at hk;subst k;simp
 unit:=by intro k _;exact⟨by decide,by decide⟩
private noncomputable def tip81 (y:L):VU L where
 keys:={[y]}
 wt:=fun _=>42500
 pos:=by intro k hk;simp at hk;subst k;simp
 unit:=by intro k _;exact⟨by decide,by decide⟩
set_option maxRecDepth 12000 in
lemma ufk(d:VU L)(y:L)(a:weight d [y]<=10000):
 ∃e:VU L,e.cost<=d.cost+2450250000/\[y]∈e.keys/\42500<=e.wt [y]/\∀P:L[X],
  d.acw P+(if P.eval 0=y then 40500 else 0)<=e.acw P/\e.count P<=d.count P+2:=by
 by_cases hy:[y]∈d.keys
 case neg =>
  refine⟨d.aBR (tip81 y),?_,Finset.mem_union.mpr (Or.inr (by simp[tip81])),?_,?_⟩
  ·rw[take]
   simp only[VU.cost,tip81,Finset.sum_singleton,weight,if_neg hy,zero_mul,mul_zero,add_zero]
   exact Nat.add_le_add_left (by decide) _
  ·simp only[VU.aBR,tip81,hy,if_false,Finset.mem_singleton,if_true,zero_add,le_refl]
  intro P
  constructor
  ·rw[VU.u49]
   simp only[VU.acw,tip81,Finset.sum_singleton,one]
   split<;>omega
  refine(VU.u48 _ _ _).trans (Nat.add_le_add_left ?_ _)
  simp only[VU.count,tip81,Finset.sum_singleton]
  split<;>decide
 refine⟨d.aBR (cLz y),?_,Finset.mem_union.mpr (Or.inr (by simp[cLz])),?_,?_⟩
 ·rw[take]
  simp only[VU.cost,cLz,Finset.sum_singleton]
  omega
 ·have h:=(d.unit _ hy).1
  simp only[VU.aBR,cLz,hy,if_true,Finset.mem_singleton]
  omega
 intro P
 constructor
 ·rw[VU.u49]
  simp only[VU.acw,cLz,Finset.sum_singleton,one,le_refl]
 refine(VU.u48 _ _ _).trans (Nat.add_le_add_left ?_ _)
 simp only[VU.count,cLz,Finset.sum_singleton]
 split<;>decide
private noncomputable def aQL (y w:L)(c:List L)(len:2<=c.length):VU L where
 keys:={[y],c,[y,w]}
 wt:=fun k=>if k=[y] then 27000 else 13500
 pos:=by
  intro k hk
  simp at hk
  rcases hk with rfl|rfl|rfl
  ·simp
  ·intro h;simp[h] at len
  ·simp
 unit:=by intro k _;split<;>exact⟨by decide,by decide⟩
lemma branch(f h:BiPoly L)(x y:L)(J:f.natDegree<=5)(U:h.natDegree=4)
  (T:Oi (tU x y f) 2)(ho:Oi (tU x y h) 2)
  (R:¬Oi (tU x y f) 3\/¬Oi (tU x y h) 3)
  (A:∀j:ℕ,j%2=1->(tU x y h).coeff j=0)
  (E:∀a b:ℕ,a%2=1->b%2=1->((tU x y f).coeff b).coeff a=0)
  (M:∀j,(tU x y f).coeff (2*j+1)=((tU x y h).coeff (2*j)).derivative)
  (V:Finset L)(G:V.card=2)(d:VU L)
  (g:∀k:List L,k.head?=some y->weight d k=0\/weight d k=10000\/weight d k=20000)
  (F:L[X]->Prop)
  (l:∀P,F P->h.eval P≠0/\f.eval P=h.eval P*P.derivative)
  (raw:∀P,F P->d.acw (taylor x P)=10000*rootMultiplicity x (h.eval P))
  (t:∀z∈V,∃P,F P/\(taylor x P).eval 0=y/\(taylor x P).coeff 1=z)
  (H:∀P,F P->(taylor x P).eval 0=y->(taylor x P).coeff 1∈V):
  ∃e:VU L,e.cost<=d.cost+2450250000/\[y]∈e.keys/\42500<=e.wt [y]/\∀P,F P->
   d.acw (taylor x P)+(if (taylor x P).eval 0=y then 40500 else 0)<=e.acw (taylor x P) /\
   e.count (taylor x P)<=d.count (taylor x P)+2:=by
 by_cases sm:weight d [y]<=10000
 ·obtain⟨e,c,k,w,pay⟩:=ufk d y sm
  exact⟨e,c,k,w,fun P _=>pay (taylor x P)⟩
 have lo:=g [y] rfl
 have q:weight d [y]=20000:=by omega
 have v (P:L[X])(o:F P)(py:(taylor x P).eval 0=y){z:L}(pz:(taylor x P).coeff 1=z)
   (i:ℕ)(budget:10000*i<weight d [y]+weight d [y,z]):(taylor x (h.eval P)).coeff i=0:=by
  have a:=hFa d py pz
  rw[raw P o] at a
  have B:=(l P o).1
  have lb:i+1<=rootMultiplicity x (h.eval P):=by omega
  have b:=(le_rootMultiplicity_iff B).mp lb
  obtain⟨c,e⟩:=b
  apply X_pow_dvd_iff.mp _ _ (show i < i+1 by omega)
  rw[e,taylor_mul,taylor_pow]
  simp[taylor_apply,add_comm]
 obtain⟨z,w,B,eq,larger⟩:∃z w:L,z≠w/\V={z,w}/\weight d [y,w]<=weight d [y,z]:=by
  obtain⟨z,w,B,eq⟩:=Finset.card_eq_two.mp G
  obtain a|a:=le_total (weight d [y,w]) (weight d [y,z])
  ·exact⟨z,w,B,eq,a⟩
  ·exact⟨w,z,B.symm,eq.trans (Finset.pair_comm z w),a⟩
 have zc:=g [y,z] rfl
 have wc:=g [y,w] rfl
 obtain⟨c,len,m,cap,atZ,onZ⟩:∃c:List L,2<=c.length/\c≠[y,w]/\
   2*weight d [y]+weight d c+weight d [y,w]<=50000/\
   (∀Q:L[X],aiG c Q->Q.coeff 1=z)/\
   ∀Q,F Q->(taylor x Q).eval 0=y->(taylor x Q).coeff 1=z->aiG c (taylor x Q):=by
  by_cases D:2*weight d [y]+weight d [y,z]+weight d [y,w]<=50000
  ·exact⟨[y,z],le_rfl,by simp[B],D,fun Q h=>((two _ _ _).mp h).2,fun Q _ hy hz=>(two _ _ _).mpr ⟨hy,hz⟩⟩
  obtain⟨P,o,py,pz⟩:=t z (by simp[eq])
  obtain⟨W,hw,wy,wz⟩:=t w (by simp[eq])
  have n:(taylor x P).coeff 1≠(taylor x W).coeff 1:=by rwa [pz,wz]
  obtain⟨r,u⟩:=mJi f h x y J U T ho R A E M py wy (l P o).2
   (l W hw).2 n (v P o py pz 2 (by omega))
  have N:weight d [y]=20000/\weight d [y,z]=20000/\weight d [y,w]=0:=by
   have wa:weight d [y]+weight d [y,w]<=20000:=by
    by_contra! hg
    exact r (v W hw wy wz 2 (by omega))
   omega
  have O:=hFa d py pz
  rw[raw P o] at O
  obtain⟨c,len,cost,atZ,common⟩:=jRk (lc:=10000) (by decide) _ py pz (raw P o) (by omega) N.1 N.2.1 g
  have m:c≠[y,w]:=by intro a;rw[a] at len;simp at len
  refine⟨c,by omega,m,by omega,atZ,?_⟩
  intro Q hq qy qz
  apply common
  have s (S:L[X])(hs:F S):(tU x y f).eval (taylor x S-C y)=(tU x y h).eval (taylor x S-C y)*(taylor x S-C y).derivative:=by
   rw[unu,unu,(l S hs).2,taylor_mul,taylor_derivative,derivative_sub,derivative_C,sub_zero]
  rw[<-sub_sub_sub_cancel_right (taylor x Q) (taylor x P) (C y)]
  apply i9P _ _ ((uo8 f x y).le.trans J) ((uo8 h x y).le.trans (by omega))
   A M _ _ (s P o) (s Q hq)
  ·simp[py]
  ·simp[qy]
  ·simpa [coeff_sub,pz,qz] using u
  ·rw[unu,uqU]
   exact(le_rootMultiplicity_iff (l P o).1).mp le_rfl
 have a:c≠[y]:=by intro e;rw[e] at len;simp at len
 refine⟨d.aBR (aQL y w c len),?_,Finset.mem_union.mpr (Or.inr (by simp[aQL])),?_,?_⟩
 ·rw[take]
  unfold VU.cost
  simp[aQL,a,Ne.symm a,m]
  omega
 ·simp only[VU.aBR,aQL,Finset.mem_insert,Finset.mem_singleton,true_or,↓reduceIte]
  unfold weight at q
  omega
 intro P o
 have p:(taylor x P).eval 0=y->(taylor x P).coeff 1=z\/(taylor x P).coeff 1=w:=by
  intro h
  simpa [eq] using H P o h
 constructor
 ·rw[VU.u49]
  apply Nat.add_le_add_left
  unfold VU.acw
  by_cases h:(taylor x P).eval 0=y
  ·rcases p h with r|r
   ·simp[aQL,a,Ne.symm a,m,h,one,two,onZ P o h r];omega
   ·simp[aQL,a,Ne.symm a,m,h,one,two,r];omega
  ·simp[h]
 refine(VU.u48 _ _ _).trans (Nat.add_le_add_left ?_ _)
 change (∑k∈({[y],c,[y,w]}:Finset (List L)),if aiG k (taylor x P) then 1 else 0)<=_
 rw[Finset.sum_insert (by simp[Ne.symm a]),Finset.sum_insert (by simp[m]),Finset.sum_singleton]
 by_cases h:aiG c (taylor x P)
 ·have r:=(atZ _ h).trans_ne B
  rw[if_pos h,if_neg (fun v=>r ((two _ _ _).mp v).2)]
  split<;>decide
 ·rw[if_neg h]
  split_ifs<;>decide

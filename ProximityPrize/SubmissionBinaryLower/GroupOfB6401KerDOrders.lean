import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import ProximityPrize.SubmissionBinaryLower.B6401QuotInterp
import Mathlib.FieldTheory.Finite.Basic
set_option Elab.async false
set_option linter.all false
section
set_option maxHeartbeats 800000
namespace ProximityPrize.SubmissionBinaryLower
namespace umb
open Polynomial Matrix
open scoped BigOperators
def ayi(m w i:ℕ):ℕ :=
 (m-w*i)-(m-w*(i+1))
lemma mHN(m w k:ℕ) :
  ∑ i∈Finset.range k,ayi m w i=m-(m-w*k):=by
 induction k with
 | zero=>simp[ayi]
 | succ k ih =>
   rw[Finset.sum_range_succ,ih]
   unfold ayi
   have a:m-w*(k+1)<=m-w*k:=Nat.sub_le_sub_left (Nat.mul_le_mul_left w (Nat.le_succ k)) m
   have b:m-w*k<=m:=Nat.sub_le m (w*k)
   omega
lemma hBj(m w k:ℕ) :
  m-w*k + ∑ i∈Finset.range k,ayi m w i=m:=by
 rw[mHN]
 have:m-w*k<=m:=Nat.sub_le m (w*k)
 omega
def u3n(a d dg e w:ℕ):List ℕ :=
 let b:List ℕ:=(List.range a).flatMap fun i=>List.replicate dg (ayi d w i)
 let c:List ℕ:=(List.range dg).flatMap fun j=>List.replicate a (ayi e w j)
 (b ++ c).mergeSort (· >= ·)
def uk7(a b dg c w:ℕ):ℕ :=
 if a=0 then dg*b
 else if dg=0 then a*c
 else dg*b+a*c-((u3n a b dg c w).take (a*dg)).sum
def ug0(a b dg c:ℕ):ℕ :=
 if a=0 then dg*b
 else if dg=0 then a*c
 else dg*b+a*c+(a-b)*(dg-c)-a*dg
private lemma hzR{α β:Type*}{l:List α}{f g:α->List β}
  (h:∀ x∈l,(f x).Sublist (g x)):(l.flatMap f).Sublist (l.flatMap g):=by
 induction l with
 | nil=>simp
 | cons x xs ih =>
   simp only[List.flatMap_cons]
   exact(h x (by simp)).append (ih fun y a=>h y (by simp[a]))
private lemma egl(n:ℕ)(f:ℕ->ℕ) :
  ((List.range n).map f).sum = ∑ i∈Finset.range n,f i:=by
 induction n with
 | zero=>simp
 | succ n ih =>
   rw[List.range_succ,List.map_append,List.sum_append,ih,Finset.sum_range_succ]
   simp
private lemma hzW{α:Type*}(l:List α)(f:α->List ℕ) :
  (l.flatMap f).sum=(l.map fun x=>(f x).sum).sum:=by
 induction l with
 | nil=>simp
 | cons x xs ih =>
   simp[List.flatMap_cons,List.sum_append,ih]
lemma hTm{s l:List ℕ}(q:s.Sublist l) :
  s.sum<=((l.mergeSort (· >= ·)).take s.length).sum:=by
 have m:(l.mergeSort (· >= ·)).Perm l:=List.mergeSort_perm l (· >= ·)
 have g:(l.mergeSort (· >= ·)).Pairwise (· >= ·) :=
  List.pairwise_mergeSort' (· >= ·) l
 have p:∀ (L:List ℕ),L.Pairwise (· >= ·) ->
   ∀ (S:Multiset ℕ),S<=(L:Multiset ℕ)->S.sum<=(L.take (Multiset.card S)).sum:=by
  intro L w
  induction L with
  | nil =>
    intro S u
    have:S=0:=Multiset.le_zero.mp u
    simp[this]
  | cons a t ih =>
    intro S u
    have y:t.Pairwise (· >= ·):=(List.pairwise_cons.mp w).2
    have z:∀ x∈t,a>=x:=(List.pairwise_cons.mp w).1
    by_cases n:S=0
    ·simp[n]
    ·by_cases o:a∈S
     ·obtain⟨S',rfl⟩:=Multiset.exists_cons_of_mem o
      have h:S'<=(t:Multiset ℕ):=by
       rw[<- Multiset.cons_le_cons_iff a]
       exact u
      have c:Multiset.card (a ::ₘ S')=Multiset.card S'+1:=Multiset.card_cons a S'
      rw[c,List.take_succ_cons,List.sum_cons,Multiset.sum_cons]
      exact Nat.add_le_add_left (ih y S' h) a
     ·obtain⟨b,hb⟩:=Multiset.exists_mem_of_ne_zero n
      obtain⟨S',rfl⟩:=Multiset.exists_cons_of_mem hb
      have d:b ::ₘ S'<=(t:Multiset ℕ):=by
       have k:∀ x,Multiset.count x (b ::ₘ S')<=Multiset.count x (t:Multiset ℕ):=by
        intro x
        have j:=Multiset.le_iff_count.mp u x
        change Multiset.count x (b ::ₘ S')<=Multiset.count x (a ::ₘ (t:Multiset ℕ)) at j
        by_cases r:x=a
        ·subst r
         have A:Multiset.count x (b ::ₘ S')=0:=Multiset.count_eq_zero.mpr o
         omega
        ·rw[Multiset.count_cons_of_ne r] at j
         exact j
       exact Multiset.le_iff_count.mpr k
      have f:S'<=(t:Multiset ℕ):=(Multiset.le_cons_self S' b).trans d
      have e:b∈t:=by
       have:b∈(t:Multiset ℕ):=Multiset.mem_of_le d (Multiset.mem_cons_self b S')
       simpa using this
      have v:b<=a:=z b e
      have c:Multiset.card (b ::ₘ S')=Multiset.card S'+1:=Multiset.card_cons b S'
      rw[c,List.take_succ_cons,List.sum_cons,Multiset.sum_cons]
      exact Nat.add_le_add v (ih y S' f)
 have k:(s:Multiset ℕ)<=((l.mergeSort (· >= ·)):Multiset ℕ):=by
  rw[Multiset.coe_eq_coe.mpr m]
  exact Multiset.coe_le.mpr q.subperm
 simpa using p (l.mergeSort (· >= ·)) g (s:Multiset ℕ) k
theorem mKG(b f dg g w:ℕ)
  (c:Fin dg->ℕ)(d:Fin b->ℕ)
  (B:∀ r,c r<=b)(D:∀ a,d a<=dg)
  (z:(∑ r:Fin dg,c r)+(∑ a:Fin b,d a)=b*dg) :
  uk7 b f dg g w <=
   (∑ r:Fin dg,(f-w*c r))+(∑ a:Fin b,(g-w*d a)):=by
 by_cases m:b=0
 ·subst m
  simp only[uk7, ↓reduceIte,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  have C:∀ r:Fin dg,c r=0:=fun r=>Nat.eq_zero_of_le_zero (B r)
  simp[C]
 by_cases x:dg=0
 ·subst x
  simp only[uk7,m, ↓reduceIte,Finset.univ_eq_empty,Finset.sum_empty,zero_add]
  have E:∀ a:Fin b,d a=0:=fun a=>Nat.eq_zero_of_le_zero (D a)
  simp[E]
 unfold uk7
 simp only[m,x, ↓reduceIte]
 have I:(∑ r:Fin dg,(f-w*c r)) +
   (∑ r:Fin dg, ∑ u∈Finset.range (c r),ayi f w u)=dg*f:=by
  rw[<- Finset.sum_add_distrib]
  simp_rw[hBj]
  simp
 have J:(∑ a:Fin b,(g-w*d a)) +
   (∑ a:Fin b, ∑ v∈Finset.range (d a),ayi g w v)=b*g:=by
  rw[<- Finset.sum_add_distrib]
  simp_rw[hBj]
  simp
 let j:List ℕ:=(List.range b).flatMap fun u =>
  List.replicate ((Finset.univ.filter fun r:Fin dg=>u < c r).card) (ayi f w u)
 let k:List ℕ:=(List.range dg).flatMap fun v =>
  List.replicate ((Finset.univ.filter fun a:Fin b=>v<d a).card) (ayi g w v)
 let G:List ℕ:=(List.range b).flatMap fun u=>List.replicate dg (ayi f w u)
 let H:List ℕ:=(List.range dg).flatMap fun v=>List.replicate b (ayi g w v)
 have p:j.Sublist G:=hzR fun u _ =>
  (List.replicate_sublist_replicate _).mpr (by
   have:=Finset.card_le_univ (Finset.univ.filter fun r:Fin dg=>u < c r)
   simpa using this)
 have q:k.Sublist H:=hzR fun v _ =>
  (List.replicate_sublist_replicate _).mpr (by
   have:=Finset.card_le_univ (Finset.univ.filter fun a:Fin b=>v<d a)
   simpa using this)
 have y:(j ++ k).Sublist (G ++ H):=p.append q
 have n:j.length = ∑ r:Fin dg,c r:=by
  have l:j.length = ∑ u∈Finset.range b,(Finset.univ.filter fun r:Fin dg=>u < c r).card:=by
   simp only[j,List.length_flatMap,List.length_replicate]
   exact egl b _
  rw[l]
  simp_rw[Finset.card_filter]
  rw[Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  have:(∑ u∈Finset.range b,if u < c r then 1 else 0)=(Finset.range (c r)).card:=by
   rw[<- Finset.card_filter]
   congr 1
   ext u
   simp only[Finset.mem_filter,Finset.mem_range]
   constructor
   ·intro h;exact h.2
   ·intro h;exact⟨lt_of_lt_of_le h (B r),h⟩
  rw[this,Finset.card_range]
 have o:k.length = ∑ a:Fin b,d a:=by
  have l:k.length = ∑ v∈Finset.range dg,(Finset.univ.filter fun a:Fin b=>v<d a).card:=by
   simp only[k,List.length_flatMap,List.length_replicate]
   exact egl dg _
  rw[l]
  simp_rw[Finset.card_filter]
  rw[Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  have:(∑ v∈Finset.range dg,if v<d a then 1 else 0)=(Finset.range (d a)).card:=by
   rw[<- Finset.card_filter]
   congr 1
   ext v
   simp only[Finset.mem_filter,Finset.mem_range]
   constructor
   ·intro h;exact h.2
   ·intro h;exact⟨lt_of_lt_of_le h (D a),h⟩
  rw[this,Finset.card_range]
 have s:j.sum = ∑ r:Fin dg, ∑ u∈Finset.range (c r),ayi f w u:=by
  have l:j.sum = ∑ u∈Finset.range b,
    (Finset.univ.filter fun r:Fin dg=>u < c r).card*ayi f w u:=by
   rw[show j.sum=((List.range b).map fun u =>
      (List.replicate ((Finset.univ.filter fun r:Fin dg=>u < c r).card) (ayi f w u)).sum).sum from
     hzW _ _]
   simp only[List.sum_replicate,smul_eq_mul]
   exact egl b _
  rw[l]
  have A:∀ u,(Finset.univ.filter fun r:Fin dg=>u < c r).card*ayi f w u =
    ∑ r:Fin dg,if u < c r then ayi f w u else 0:=by
   intro u
   rw[<- Finset.sum_filter,Finset.sum_const,smul_eq_mul]
  simp_rw[A]
  rw[Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw[<- Finset.sum_filter]
  congr 1
  ext u
  simp only[Finset.mem_filter,Finset.mem_range]
  exact⟨fun h=>h.2,fun h=>⟨lt_of_lt_of_le h (B r),h⟩⟩
 have t:k.sum = ∑ a:Fin b, ∑ v∈Finset.range (d a),ayi g w v:=by
  have l:k.sum = ∑ v∈Finset.range dg,
    (Finset.univ.filter fun a:Fin b=>v<d a).card*ayi g w v:=by
   rw[show k.sum=((List.range dg).map fun v =>
      (List.replicate ((Finset.univ.filter fun a:Fin b=>v<d a).card) (ayi g w v)).sum).sum from
     hzW _ _]
   simp only[List.sum_replicate,smul_eq_mul]
   exact egl dg _
  rw[l]
  have A:∀ v,(Finset.univ.filter fun a:Fin b=>v<d a).card*ayi g w v =
    ∑ a:Fin b,if v<d a then ayi g w v else 0:=by
   intro v
   rw[<- Finset.sum_filter,Finset.sum_const,smul_eq_mul]
  simp_rw[A]
  rw[Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw[<- Finset.sum_filter]
  congr 1
  ext v
  simp only[Finset.mem_filter,Finset.mem_range]
  exact⟨fun h=>h.2,fun h=>⟨lt_of_lt_of_le h (D a),h⟩⟩
 have e:=hTm y
 rw[List.length_append,n,o,z,List.sum_append,s,t] at e
 change (∑ r:Fin dg, ∑ u∈Finset.range (c r),ayi f w u) +
   (∑ a:Fin b, ∑ v∈Finset.range (d a),ayi g w v) <=
   ((u3n b f dg g w).take (b*dg)).sum at e
 omega
theorem ehj{R:Type*} [CommRing R](t:R)
  (f g:R[X])(b v dg x w:ℕ)
  (D:f.natDegree<=b)(G:g.natDegree<=dg)
  (C:∀ i,t^(v-w*i)∣f.coeff i)
  (E:∀ j,t^(x-w*j)∣g.coeff j) :
  t^uk7 b v dg x w∣Polynomial.resultant f g b dg:=by
 classical
 rw[Polynomial.resultant,Matrix.det_apply]
 apply Finset.dvd_sum
 intro σ _
 rw[Units.smul_def,zsmul_eq_mul]
 apply dvd_mul_of_dvd_right
 by_cases d:∃ j:Fin (b+dg),Polynomial.sylvester f g b dg (σ j) j=0
 ·obtain⟨j,hj⟩:=d
  have A:(∏ i:Fin (b+dg),Polynomial.sylvester f g b dg (σ i) i)=0 :=
   Finset.prod_eq_zero (Finset.mem_univ j) hj
  rw[A]
  exact dvd_zero _
 ·push Not at d
  let m:Fin b->ℕ:=fun c=>(σ (Fin.castAdd dg c)).val-c.val
  let l:Fin dg->ℕ:=fun r=>(σ (Fin.natAdd b r)).val-r.val
  have a :
   (∀ c:Fin b,c.val<=(σ (Fin.castAdd dg c)).val /\
    (σ (Fin.castAdd dg c)).val<=c.val+dg /\
    Polynomial.sylvester f g b dg (σ (Fin.castAdd dg c)) (Fin.castAdd dg c)=g.coeff (m c)) /\
   (∀ r:Fin dg,r.val<=(σ (Fin.natAdd b r)).val /\
    (σ (Fin.natAdd b r)).val<=r.val+b /\
    Polynomial.sylvester f g b dg (σ (Fin.natAdd b r)) (Fin.natAdd b r)=f.coeff (l r)):=by
   constructor
   ·intro c
    have h:=d (Fin.castAdd dg c)
    simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_left,Set.mem_Icc] at h ⊢
    split_ifs at h ⊢ with s
    ·exact⟨s.1,s.2,rfl⟩
    ·exact absurd rfl h
   ·intro r
    have h:=d (Fin.natAdd b r)
    simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_right,Set.mem_Icc] at h ⊢
    split_ifs at h ⊢ with s
    ·exact⟨s.1,s.2,rfl⟩
    ·exact absurd rfl h
  have H:∀ r,l r<=b:=fun r=>by
   have y:=(a.2 r).1;have B:=(a.2 r).2.1;dsimp[l];omega
  have hj:∀ c,m c<=dg:=fun c=>by
   have y:=(a.1 c).1;have B:=(a.1 c).2.1;dsimp[m];omega
  have u:(∑ r:Fin dg,l r)+(∑ c:Fin b,m c)=b*dg:=by
   have n : ∑ k:Fin (b+dg),(σ k).val = ∑ k:Fin (b+dg),k.val :=
    Equiv.sum_comp σ (fun k:Fin (b+dg)=>k.val)
   have p : ∑ k:Fin (b+dg),(σ k).val =
     (∑ c:Fin b,(σ (Fin.castAdd dg c)).val) +
     (∑ r:Fin dg,(σ (Fin.natAdd b r)).val):=Fin.sum_univ_add _
   have o : ∑ k:Fin (b+dg),k.val =
     (∑ c:Fin b,c.val)+(∑ r:Fin dg,(b+r.val)):=by
    rw[Fin.sum_univ_add];rfl
   have J:(∑ c:Fin b,m c)+(∑ c:Fin b,c.val) =
     ∑ c:Fin b,(σ (Fin.castAdd dg c)).val:=by
    rw[<- Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro c _
    have y:=(a.1 c).1;dsimp[m];omega
   have I:(∑ r:Fin dg,l r)+(∑ r:Fin dg,r.val) =
     ∑ r:Fin dg,(σ (Fin.natAdd b r)).val:=by
    rw[<- Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro r _
    have y:=(a.2 r).1;dsimp[l];omega
   have q : ∑ r:Fin dg,(b+r.val)=dg*b + ∑ r:Fin dg,r.val:=by
    rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
   have z:dg*b=b*dg:=mul_comm dg b
   omega
  have e:t^((∑ r:Fin dg,(v-w*l r))+(∑ c:Fin b,(x-w*m c))) ∣
    ∏ j:Fin (b+dg),Polynomial.sylvester f g b dg (σ j) j:=by
   rw[Fin.prod_univ_add,add_comm,pow_add,<- Finset.prod_pow_eq_pow_sum,<- Finset.prod_pow_eq_pow_sum]
   apply mul_dvd_mul
   ·apply Finset.prod_dvd_prod_of_dvd
    intro c _
    simpa [(a.1 c).2.2] using E (m c)
   ·apply Finset.prod_dvd_prod_of_dvd
    intro r _
    simpa [(a.2 r).2.2] using C (l r)
  exact(pow_dvd_pow t (mKG b v dg x w l m H hj u)).trans e
private lemma fAE(n:ℕ)(S:Finset (Fin n)) :
  2*(∑ x∈S,x.val)+S.card*(S.card+1)<=2*S.card*n:=by
 have d:∑ t∈Finset.range S.card,t<=∑ x∈S,(n-1-x.val):=by
  have q:(S.image (fun x:Fin n=>n-1-x.val)).card=S.card:=
   Finset.card_image_of_injective _ (fun x y h=>Fin.ext (by omega))
  have a:∑ y∈S.image (fun x:Fin n=>n-1-x.val),y=∑ x∈S,(n-1-x.val):=
   Finset.sum_image (fun x _ y _ h=>Fin.ext (by omega))
  rw[<- a]
  generalize hU:S.image (fun x:Fin n=>n-1-x.val)=U
  rw[hU] at q;rw[<- q]
  clear q a hU S n
  induction U using Finset.strongInduction with
  | H U ih =>
    by_cases k:U=∅
    ·subst k;simp
    ·have l:U.Nonempty:=Finset.nonempty_iff_ne_empty.mpr k
     let m:=U.max' l
     have s:m∈U:=Finset.max'_mem U l
     let g:=U.erase m
     have o:g⊂U:=Finset.erase_ssubset s
     have f:U.card=g.card+1:=(Finset.card_erase_add_one s).symm
     have r:g.card<=m:=by
      have b:g⊆Finset.range m:=by
       intro x hx;rw[Finset.mem_range]
       exact lt_of_le_of_ne (Finset.le_max' U x (Finset.mem_of_mem_erase hx)) (Finset.mem_erase.mp hx).1
      exact(Finset.card_le_card b).trans (by simp)
     rw[f,Finset.sum_range_succ,<- Finset.add_sum_erase U (fun y=>y) s]
     have:=ih g o
     dsimp only[g,m] at this r ⊢;omega
 have e:2*∑ t∈Finset.range S.card,t=S.card*(S.card-1):=by
  have:=Finset.sum_range_id_mul_two S.card;linarith only[this]
 have c:(∑ x∈S,x.val)+(∑ x∈S,(n-1-x.val))=S.card*(n-1):=by
  rw[<- Finset.sum_add_distrib]
  have:∀ x∈S,x.val+(n-1-x.val)=n-1:=fun x _=>by omega
  rw[Finset.sum_congr rfl this,Finset.sum_const,smul_eq_mul]
 by_cases j:S.card=0
 ·have p:S=∅:=Finset.card_eq_zero.mp j;subst p;simp
 ·have u:1<=n:=by
   obtain⟨x,_⟩:=Finset.card_pos.mp (Nat.pos_of_ne_zero j)
   have hx:=x.isLt;omega
  zify [u,show 1<=S.card by omega] at d e c ⊢
  nlinarith only[d,e,c]
theorem lKI{R:Type*} [CommRing R](t:R)
  (f g:R[X])(d n dg o:ℕ)
  (wD:f.natDegree<=d)(wE:g.natDegree<=dg)
  (hf:∀ i,t^(n-i)∣f.coeff i)
  (hg:∀ j,t^(o-j)∣g.coeff j) :
  t^ug0 d n dg o∣Polynomial.resultant f g d dg:=by
 classical
 rw[Polynomial.resultant,Matrix.det_apply]
 apply Finset.dvd_sum
 intro σ _
 rw[Units.smul_def,zsmul_eq_mul]
 apply dvd_mul_of_dvd_right
 by_cases E:∃ j:Fin (d+dg),Polynomial.sylvester f g d dg (σ j) j=0
 ·obtain⟨j,hj⟩:=E
  have h0:(∏ i:Fin (d+dg),Polynomial.sylvester f g d dg (σ i) i)=0 :=
   Finset.prod_eq_zero (Finset.mem_univ j) hj
  rw[h0]
  exact dvd_zero _
 ·push Not at E
  let s:Fin d->ℕ:=fun c=>(σ (Fin.castAdd dg c)).val-c.val
  let q:Fin dg->ℕ:=fun r=>(σ (Fin.natAdd d r)).val-r.val
  have m :
   (∀ c:Fin d,c.val<=(σ (Fin.castAdd dg c)).val /\
    (σ (Fin.castAdd dg c)).val<=c.val+dg /\
    Polynomial.sylvester f g d dg (σ (Fin.castAdd dg c)) (Fin.castAdd dg c)=g.coeff (s c)) /\
   (∀ r:Fin dg,r.val<=(σ (Fin.natAdd d r)).val /\
    (σ (Fin.natAdd d r)).val<=r.val+d /\
    Polynomial.sylvester f g d dg (σ (Fin.natAdd d r)) (Fin.natAdd d r)=f.coeff (q r)):=by
   constructor
   ·intro c
    have M:=E (Fin.castAdd dg c)
    simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_left,Set.mem_Icc] at M ⊢
    split_ifs at M ⊢ with hc
    ·exact⟨hc.1,hc.2,rfl⟩
    ·exact absurd rfl M
   ·intro r
    have M:=E (Fin.natAdd d r)
    simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_right,Set.mem_Icc] at M ⊢
    split_ifs at M ⊢ with hc
    ·exact⟨hc.1,hc.2,rfl⟩
    ·exact absurd rfl M
  have wp:(∑ r:Fin dg,q r)+(∑ c:Fin d,s c)=d*dg:=by
   have wf : ∑ k:Fin (d+dg),(σ k).val = ∑ k:Fin (d+dg),k.val :=
    Equiv.sum_comp σ (fun k:Fin (d+dg)=>k.val)
   have wh : ∑ k:Fin (d+dg),(σ k).val =
     (∑ c:Fin d,(σ (Fin.castAdd dg c)).val) +
     (∑ r:Fin dg,(σ (Fin.natAdd d r)).val):=Fin.sum_univ_add _
   have wg : ∑ k:Fin (d+dg),k.val =
     (∑ c:Fin d,c.val)+(∑ r:Fin dg,(d+r.val)):=by
    rw[Fin.sum_univ_add];rfl
   have hG:(∑ c:Fin d,s c)+(∑ c:Fin d,c.val) =
     ∑ c:Fin d,(σ (Fin.castAdd dg c)).val:=by
    rw[<- Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro c _
    have G:=(m.1 c).1;dsimp[s];omega
   have hF:(∑ r:Fin dg,q r)+(∑ r:Fin dg,r.val) =
     ∑ r:Fin dg,(σ (Fin.natAdd d r)).val:=by
    rw[<- Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro r _
    have G:=(m.2 r).1;dsimp[q];omega
   have wj : ∑ r:Fin dg,(d+r.val)=dg*d + ∑ r:Fin dg,r.val:=by
    rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
   have wu:dg*d=d*dg:=mul_comm dg d
   omega
  have L:t^((∑ r:Fin dg,(n-q r))+(∑ c:Fin d,(o-s c))) ∣
    ∏ j:Fin (d+dg),Polynomial.sylvester f g d dg (σ j) j:=by
   rw[Fin.prod_univ_add,add_comm,pow_add,<- Finset.prod_pow_eq_pow_sum,<- Finset.prod_pow_eq_pow_sum]
   apply mul_dvd_mul
   ·apply Finset.prod_dvd_prod_of_dvd;intro c _
    simpa [(m.1 c).2.2] using hg (s c)
   ·apply Finset.prod_dvd_prod_of_dvd;intro r _
    simpa [(m.2 r).2.2] using hf (q r)
  have wm:ug0 d n dg o<=(∑ r:Fin dg,(n-q r))+(∑ c:Fin d,(o-s c)):=by
   by_cases we:d=0
   ·subst we;simp only[ug0, ↓reduceIte,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    have wv:∀ r:Fin dg,q r=0:=fun r=>by
     have G:=(m.2 r).1;have O:=(m.2 r).2.1;dsimp[q];omega
    simp[wv]
   by_cases wl:dg=0
   ·subst wl;simp only[ug0,we, ↓reduceIte,Finset.univ_eq_empty,Finset.sum_empty,zero_add]
    have wy:∀ c:Fin d,s c=0:=fun c=>by
     have G:=(m.1 c).1
     have O:=(m.1 c).2.1
     change (σ (Fin.castAdd 0 c)).val-c.val=0
     omega
    simp[wy]
   unfold ug0;simp only[we,wl, ↓reduceIte]
   have p:((∑ r:Fin dg,(n-q r))+(∑ c:Fin d,(o-s c)):ℤ) =
     (dg*n+d*o-d*dg:ℤ) +
     ((∑ r:Fin dg,(q r-n))+(∑ c:Fin d,(s c-o)):ℤ):=by
    have hF:(∑ r:Fin dg,((n-q r:ℕ):ℤ))-(∑ r:Fin dg,((q r-n:ℕ):ℤ)) =
      (dg:ℤ)*n - ∑ r:Fin dg,(q r:ℤ):=by
     rw[<- Finset.sum_sub_distrib]
     have:∀ r:Fin dg,((n-q r:ℕ):ℤ)-((q r-n:ℕ):ℤ)=(n:ℤ)-q r:=fun r=>by omega
     simp_rw[this,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hG:(∑ c:Fin d,((o-s c:ℕ):ℤ))-(∑ c:Fin d,((s c-o:ℕ):ℤ)) =
      (d:ℤ)*o - ∑ c:Fin d,(s c:ℤ):=by
     rw[<- Finset.sum_sub_distrib]
     have:∀ c:Fin d,((o-s c:ℕ):ℤ)-((s c-o:ℕ):ℤ)=(o:ℤ)-s c:=fun c=>by omega
     simp_rw[this,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have N:(∑ r:Fin dg,(q r:ℤ))+(∑ c:Fin d,(s c:ℤ))=(d:ℤ)*dg:=by
     exact_mod_cast wp
    push_cast at hF hG ⊢;linarith only[hF,hG,N]
   by_cases P:n<d/\o<dg
   ·rcases P with ⟨wA,wB⟩
    let a:=d-n
    let b:=dg-o
    let e:=Finset.univ.filter fun c:Fin d=>n+o<=(σ (Fin.castAdd dg c)).val
    let l:=Finset.univ.filter fun r:Fin dg=>n+o<=(σ (Fin.natAdd d r)).val
    let w:=Finset.univ.filter fun i:Fin (d+dg)=>n+o<=i.val
    have K:w.card=a+b:=by
     have:w=(Finset.Ico (n+o) (d+dg)).attach.image (fun x=>⟨x.1,(Finset.mem_Ico.mp x.2).2⟩):=by
      ext i;simp only[w,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image,
       Finset.mem_attach,true_and,Subtype.exists,Finset.mem_Ico]
      constructor
      ·intro h;exact⟨i.val,⟨h,i.isLt⟩,rfl⟩
      ·rintro⟨v,⟨hv,_⟩,rfl⟩;exact hv
     rw[this,Finset.card_image_of_injective _ (fun x y h=>Subtype.ext (congrArg Fin.val h)),
      Finset.card_attach,Nat.card_Ico];omega
    have u:2*(∑ i∈w,i.val)=(a+b)*(2*(n+o)+(a+b)-1):=by
     have wk : ∑ i∈w,i.val = ∑ t∈Finset.range (a+b),(n+o+t):=by
      refine Finset.sum_bij (fun i _=>i.val-(n+o)) ?_ ?_ ?_ ?_
      ·intro i hi;rw[Finset.mem_range];have G:=(Finset.mem_filter.mp hi).2;dsimp only[a,b];omega
      ·intro i1 ww i2 wx h;apply Fin.ext
       have G:=(Finset.mem_filter.mp ww).2;have O:=(Finset.mem_filter.mp wx).2;omega
      ·intro t ht;rw[Finset.mem_range] at ht
       refine⟨⟨n+o+t,by dsimp only[a,b] at ht;omega⟩, ?_,by simp⟩
       exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp⟩
      ·intro i hi;have G:=(Finset.mem_filter.mp hi).2;omega
     rw[wk,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,smul_eq_mul]
     have wd:2 * ∑ t∈Finset.range (a+b),t=(a+b)*(a+b-1):=by
      have:=Finset.sum_range_id_mul_two (a+b);linarith only[this]
     have G:1<=a+b:=by dsimp only[a,b];omega
     have O:1<=2*(n+o)+(a+b):=by omega
     zify [G,O] at wd ⊢
     nlinarith only[wd]
    let I:=Finset.univ.filter fun j:Fin (d+dg)=>n+o<=(σ j).val
    have H:I=e.image (Fin.castAdd dg)∪l.image (Fin.natAdd d):=by
     ext j;induction j using Fin.addCases with
     | left c =>
       simp only[I,e,l,Finset.mem_union,Finset.mem_image,Finset.mem_filter,
        Finset.mem_univ,true_and]
       constructor
       ·intro h;left;exact⟨c,h,rfl⟩
       ·rintro(⟨r'',hr'',C⟩ | ⟨r,_,C⟩)
        ·have:r''=c:=Fin.castAdd_injective d dg C;subst this;exact hr''
        ·exfalso;have:=congrArg Fin.val C;simp at this;omega
     | right r =>
       simp only[I,e,l,Finset.mem_union,Finset.mem_image,Finset.mem_filter,
        Finset.mem_univ,true_and]
       constructor
       ·intro h;right;exact⟨r,h,rfl⟩
       ·rintro(⟨c,_,C⟩ | ⟨r'',hr'',C⟩)
        ·exfalso;have:=congrArg Fin.val C;simp at this;omega
        ·have:r''=r:=Fin.natAdd_injective dg d C;subst this;exact hr''
    have z:Disjoint (e.image (Fin.castAdd dg)) (l.image (Fin.natAdd d)):=by
     rw[Finset.disjoint_left];intro j G O
     rcases Finset.mem_image.mp G with ⟨c,_,rfl⟩
     rcases Finset.mem_image.mp O with ⟨r,_,C⟩
     have:=congrArg Fin.val C;simp at this;omega
    have J:I.card=e.card+l.card:=by
     rw[H,Finset.card_union_of_disjoint z,
      Finset.card_image_of_injective _ (Fin.castAdd_injective d dg),
      Finset.card_image_of_injective _ (Fin.natAdd_injective dg d)]
    have B:I.image σ=w:=by
     ext i;simp only[I,w,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
     constructor
     ·rintro⟨j,hj,rfl⟩;exact hj
     ·intro hi;exact⟨σ.symm i,by simpa using hi,by simp⟩
    have wz:e.card+l.card=a+b:=by
     rw[<- J,<- Finset.card_image_of_injective I σ.injective,B,K]
    have F:(∑ c∈e,(σ (Fin.castAdd dg c)).val) +
      (∑ r∈l,(σ (Fin.natAdd d r)).val) = ∑ i∈w,i.val:=by
     rw[<- B,Finset.sum_image (fun _ _ _ _ h=>σ.injective h),H,
      Finset.sum_union z,
      Finset.sum_image (fun _ _ _ _ h=>Fin.castAdd_injective d dg h),
      Finset.sum_image (fun _ _ _ _ h=>Fin.natAdd_injective dg d h)]
    have Q:=fAE d e
    have S:=fAE dg l
    have wa:(∑ r∈l,((q r:ℤ)-n))+(∑ c∈e,((s c:ℤ)-o)) <=
      ((∑ r:Fin dg,(q r-n))+(∑ c:Fin d,(s c-o)):ℤ):=by
     have G : ∑ r∈l,((q r:ℤ)-n) <= ∑ r:Fin dg,((q r-n:ℕ):ℤ):=by
      refine(Finset.sum_le_sum fun r _=>(by omega:((q r:ℤ)-n)<=((q r-n:ℕ):ℤ))).trans ?_
      exact Finset.sum_le_univ_sum_of_nonneg fun r=>Nat.cast_nonneg _
     have O : ∑ c∈e,((s c:ℤ)-o) <= ∑ c:Fin d,((s c-o:ℕ):ℤ):=by
      refine(Finset.sum_le_sum fun c _=>(by omega:((s c:ℤ)-o)<=((s c-o:ℕ):ℤ))).trans ?_
      exact Finset.sum_le_univ_sum_of_nonneg fun c=>Nat.cast_nonneg _
     push_cast;linarith only[G,O]
    have T:(∑ r∈l,((q r:ℤ)-n))+(∑ c∈e,((s c:ℤ)-o)) =
      (∑ i∈w,(i.val:ℤ))-(∑ r∈l,(r.val:ℤ))-(∑ c∈e,(c.val:ℤ)) -
      (l.card:ℤ)*n-(e.card:ℤ)*o:=by
     have G : ∑ r∈l,((q r:ℤ)-n) =
       (∑ r∈l,((σ (Fin.natAdd d r)).val:ℤ))-(∑ r∈l,(r.val:ℤ))-(l.card:ℤ)*n:=by
      have:∀ r∈l,((q r:ℤ)-n)=((σ (Fin.natAdd d r)).val:ℤ)-r.val-n:=fun r _=>by
       have G:=(m.2 r).1;dsimp[q];omega
      rw[Finset.sum_congr rfl this,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
       Finset.sum_const,nsmul_eq_mul]
     have O : ∑ c∈e,((s c:ℤ)-o) =
       (∑ c∈e,((σ (Fin.castAdd dg c)).val:ℤ))-(∑ c∈e,(c.val:ℤ))-(e.card:ℤ)*o:=by
      have:∀ c∈e,((s c:ℤ)-o)=((σ (Fin.castAdd dg c)).val:ℤ)-c.val-o:=fun c _=>by
       have G:=(m.1 c).1;dsimp[s];omega
      rw[Finset.sum_congr rfl this,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
       Finset.sum_const,nsmul_eq_mul]
     have N:(∑ c∈e,((σ (Fin.castAdd dg c)).val:ℤ)) +
       (∑ r∈l,((σ (Fin.natAdd d r)).val:ℤ)) = ∑ i∈w,(i.val:ℤ):=by
      exact_mod_cast F
     linarith only[G,O,N]
    have A:(a:ℤ)*b<=((∑ r:Fin dg,(q r-n))+(∑ c:Fin d,(s c-o)):ℤ):=by
     have wC:(0:ℤ)<=((e.card:ℤ)-a)^2:=sq_nonneg _
     have wi:2*(∑ i∈w,(i.val:ℤ))=((a:ℤ)+b)*(2*((n:ℤ)+o)+((a:ℤ)+b)-1):=by
      have O:1<=2*(n+o)+(a+b):=by dsimp only[a,b];omega
      zify [O] at u
      push_cast at u ⊢
      exact u
     have ws:2*(∑ c∈e,(c.val:ℤ))+(e.card:ℤ)*((e.card:ℤ)+1)<=2*(e.card:ℤ)*d:=by
      exact_mod_cast Q
     have wt:2*(∑ r∈l,(r.val:ℤ))+(l.card:ℤ)*((l.card:ℤ)+1)<=2*(l.card:ℤ)*dg:=by
      exact_mod_cast S
     have wn:(e.card:ℤ)+(l.card:ℤ)=(a:ℤ)+b:=by exact_mod_cast wz
     have U:(d:ℤ)=n+a:=by dsimp only[a];omega
     have V:(dg:ℤ)=o+b:=by dsimp only[b];omega
     nlinarith only[wC,wi,ws,wt,wn,U,V,T,wa]
    have W:d*dg<=dg*n+d*o+a*b:=by
     have wq:n<=d:=le_of_lt wA
     have wr:o<=dg:=le_of_lt wB
     have U:(d:ℤ)=n+a:=by dsimp only[a];omega
     have V:(dg:ℤ)=o+b:=by dsimp only[b];omega
     zify
     nlinarith only[U,V]
    have D:((dg*n+d*o+(d-n)*(dg-o)-d*dg:ℕ):ℤ) <=
      ((∑ r:Fin dg,(n-q r))+(∑ c:Fin d,(o-s c)):ℤ):=by
     rw[Nat.cast_sub W]
     push_cast at p A ⊢
     dsimp only[a,b] at A
     linarith only[p,A]
    exact_mod_cast D
   ·have wb:(d-n)*(dg-o)=0:=by
     rcases not_and_or.mp P with G | O
     ·rw[Nat.sub_eq_zero_of_le (not_lt.mp G),zero_mul]
     ·rw[Nat.sub_eq_zero_of_le (not_lt.mp O),mul_zero]
    rw[wb,add_zero]
    have wo:(0:ℤ)<=((∑ r:Fin dg,(q r-n))+(∑ c:Fin d,(s c-o)):ℤ):=Nat.cast_nonneg _
    by_cases wc:d*dg<=dg*n+d*o
    ·have D:((dg*n+d*o-d*dg:ℕ):ℤ) <=
       ((∑ r:Fin dg,(n-q r))+(∑ c:Fin d,(o-s c)):ℤ):=by
      rw[Nat.cast_sub wc]
      push_cast at p wo ⊢
      linarith only[p,wo]
     exact_mod_cast D
    ·rw[Nat.sub_eq_zero_of_le (le_of_not_ge wc)];exact Nat.zero_le _
  exact(pow_dvd_pow t wm).trans L
end umb
namespace NQ
open Polynomial ubi ubw umb
open scoped BigOperators
section BivarOrd
variable {A:Type*} [CommRing A]
noncomputable def tU (x0 y0:A)(f:BiPoly A):BiPoly A :=
 (f.map (Polynomial.compRingHom (C x0+X))).comp (C (C y0)+X)
def ave(x0 y0:A)(f:BiPoly A)(m:ℕ):Prop :=
 ∀ i j,i+j < m->((tU x0 y0 f).coeff j).coeff i=0
def upY(w m:ℕ)(P:BiPoly A):Prop :=
 ∀ j,X^(m-w*j)∣P.coeff j
lemma u6K(x0 y0:A)(f:BiPoly A)(m:ℕ) :
  ave x0 y0 f m↔upY 1 m (tU x0 y0 f):=by
 constructor
 ·intro h j
  rw[X_pow_dvd_iff]
  intro i c
  exact h i j (by omega)
 ·intro h i j b
  have a:=(X_pow_dvd_iff).mp (h j)
  exact a i (by omega)
lemma uwC(x0 y0:A)(f g:BiPoly A) :
  tU x0 y0 (f+g)=tU x0 y0 f+tU x0 y0 g:=by
 unfold tU;simp[Polynomial.map_add,add_comp]
lemma ukZ(x0 y0:A)(f g:BiPoly A) :
  tU x0 y0 (f*g)=tU x0 y0 f*tU x0 y0 g:=by
 unfold tU;simp[Polynomial.map_mul,mul_comp]
lemma aLu(x0 y0:A)(p:Polynomial A) :
  tU x0 y0 (C p)=C (p.comp (C x0+X)):=by
 unfold tU;simp[map_C,C_comp]
lemma bcU(x0 y0:A) :
  tU x0 y0 (X:BiPoly A)=C (C y0)+X:=by
 unfold tU;simp
lemma uoE(x0 y0:A)(f:BiPoly A)(n:ℕ) :
  tU x0 y0 (f^n)=(tU x0 y0 f)^n:=by
 unfold tU;simp[Polynomial.map_pow,pow_comp]
theorem djv(x0 y0:A)(f g:BiPoly A)(h k dg l:ℕ)
  (p:ave x0 y0 f k)(q:ave x0 y0 g l)
  (d:f.natDegree<=h)(e:g.natDegree<=dg) :
  X^ug0 h k dg l ∣
   Polynomial.resultant (tU x0 y0 f) (tU x0 y0 g) h dg:=by
 have n:upY 1 k (tU x0 y0 f):=(u6K x0 y0 f k).mp p
 have o:upY 1 l (tU x0 y0 g):=(u6K x0 y0 g l).mp q
 have b:(tU x0 y0 f).natDegree<=h:=by
  unfold tU
  refine natDegree_comp_le.trans ?_
  have a:(f.map (Polynomial.compRingHom (C x0+X))).natDegree<=h:=natDegree_map_le.trans d
  have m:(C (C y0)+X:BiPoly A).natDegree<=1:=(natDegree_add_le _ _).trans (max_le (by simp) natDegree_X_le)
  nlinarith only[a,m]
 have c:(tU x0 y0 g).natDegree<=dg:=by
  unfold tU
  refine natDegree_comp_le.trans ?_
  have a:(g.map (Polynomial.compRingHom (C x0+X))).natDegree<=dg:=natDegree_map_le.trans e
  have m:(C (C y0)+X:BiPoly A).natDegree<=1:=(natDegree_add_le _ _).trans (max_le (by simp) natDegree_X_le)
  nlinarith only[a,m]
 exact lKI (X:Polynomial A) (tU x0 y0 f) (tU x0 y0 g)
  h k dg l b c (fun i=>by simpa using n i) (fun j=>by simpa using o j)
lemma u8a(x0 y0:A)(f g:BiPoly A)(a dg:ℕ)
  (J:f.natDegree<=a)(K:g.natDegree<=dg) :
  Polynomial.resultant (tU x0 y0 f) (tU x0 y0 g) a dg =
   (Polynomial.resultant f g a dg).comp (C x0+X):=by
 unfold tU
 let φ:Polynomial A →+* Polynomial A:=Polynomial.compRingHom (C x0+X)
 have N:Polynomial.resultant (f.map φ) (g.map φ) a dg =
   φ (Polynomial.resultant f g a dg):=Polynomial.resultant_map_map f g a dg φ
 have E:∀ (p q:BiPoly A)(c:Polynomial A),
   p.natDegree<=a->q.natDegree<=dg ->
   Polynomial.resultant (p.comp (C c+X)) (q.comp (C c+X)) a dg =
    Polynomial.resultant p q a dg:=by
  intro p q c S T
  let M (k:ℕ):Matrix (Fin k) (Fin k) (Polynomial A) :=
   Matrix.of fun i j =>
    if i.val<=j.val then ((Nat.choose j.val i.val:ℕ):Polynomial A)*c^(j.val-i.val)
    else 0
  have o:∀ k,(M k).det=1:=by
   intro k
   have R:(M k).BlockTriangular id:=by
    intro i j hij;dsimp[M];rw[if_neg (by change j.val < i.val at hij;omega)]
   rw[Matrix.det_of_upperTriangular R]
   apply Finset.prod_eq_one;intro i _
   dsimp[M];simp[Nat.choose_self]
  have b:∀ (k:ℕ)(h:BiPoly A),(∀ d ≥k,h.coeff d=0) ->
    ∀ i:Fin k,(h.comp (C c+X)).coeff i.val = ∑ j:Fin k,M k i j*h.coeff j.val:=by
   intro k h V i
   have Q:h = ∑ j:Fin k,monomial j.val (h.coeff j.val):=by
    apply Polynomial.ext;intro d;rw[udi]
    by_cases z:d<k
    ·rw[Finset.sum_eq_single ⟨d,z⟩]
     ·simp[coeff_monomial]
     ·intro j _ hne;have:j.val≠d:=fun D=>hne (Fin.ext D);simp[coeff_monomial,this]
     ·intro e;exact absurd (Finset.mem_univ _) e
    ·rw[V d (by omega)]
     symm;apply Finset.sum_eq_zero;intro j _
     have:j.val≠d:=by have:=j.isLt;omega
     simp[coeff_monomial,this]
   conv_lhs=>rw[Q]
   rw[sum_comp,udi]
   apply Finset.sum_congr rfl;intro j _
   rw[monomial_comp,coeff_C_mul,mul_comm]
   congr 1
   rw[add_comm,add_pow,udi]
   dsimp[M]
   by_cases hij:i.val<=j.val
   ·rw[if_pos hij,Finset.sum_eq_single i.val]
    ·rw[show X^i.val*C c^(j.val-i.val)*(Nat.choose j.val i.val:BiPoly A) =
       C (((Nat.choose j.val i.val:ℕ):Polynomial A)*c^(j.val-i.val))*X^i.val by
      rw[<- C_pow,<- C_eq_natCast,map_mul];ring]
     rw[coeff_C_mul_X_pow,if_pos rfl]
    ·intro l _ hne
     rw[show X^l*C c^(j.val-l)*(Nat.choose j.val l:BiPoly A) =
       C (((Nat.choose j.val l:ℕ):Polynomial A)*c^(j.val-l))*X^l by
      rw[<- C_pow,<- C_eq_natCast,map_mul];ring]
     rw[coeff_C_mul_X_pow,if_neg hne.symm]
    ·intro e;exact absurd (Finset.mem_range.mpr (by omega)) e
   ·rw[if_neg hij]
    apply Finset.sum_eq_zero;intro l W
    have hne:l≠i.val:=by have:=Finset.mem_range.mp W;omega
    rw[show X^l*C c^(j.val-l)*(Nat.choose j.val l:BiPoly A) =
      C (((Nat.choose j.val l:ℕ):Polynomial A)*c^(j.val-l))*X^l by
     rw[<- C_pow,<- C_eq_natCast,map_mul];ring]
    rw[coeff_C_mul_X_pow,if_neg hne.symm]
  let B:Matrix (Fin (a+dg)) (Fin (a+dg)) (Polynomial A) :=
   (Matrix.fromBlocks (M a) 0 0 (M dg)).reindex finSumFinEquiv finSumFinEquiv
  have L:B.det=1:=by
   change ((Matrix.fromBlocks (M a) 0 0 (M dg)).reindex finSumFinEquiv finSumFinEquiv).det=1
   rw[Matrix.det_reindex_self,Matrix.det_fromBlocks_zero₂₁,o,o,mul_one]
  have u:M (a+dg)*Polynomial.sylvester p q a dg =
    Polynomial.sylvester (p.comp (C c+X)) (q.comp (C c+X)) a dg*B:=by
   apply Matrix.ext;intro i j
   have y:∀ (m:Fin a)(k:Fin (a+dg)),
     Polynomial.sylvester p q a dg k (Fin.castAdd dg m)=(X^m.val*q).coeff k.val:=by
    intro m k
    simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_left,Set.mem_Icc,coeff_X_pow_mul']
    split_ifs with h1 I
    ·rfl
    ·exfalso;exact I h1.1
    ·exact(coeff_eq_zero_of_natDegree_lt (by omega)).symm
    ·rfl
   have x:∀ (r:Fin dg)(k:Fin (a+dg)),
     Polynomial.sylvester p q a dg k (Fin.natAdd a r)=(X^r.val*p).coeff k.val:=by
    intro r k
    simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_right,Set.mem_Icc,coeff_X_pow_mul']
    split_ifs with h1 I
    ·rfl
    ·exfalso;exact I h1.1
    ·exact(coeff_eq_zero_of_natDegree_lt (by omega)).symm
    ·rfl
   have O:(p.comp (C c+X)).natDegree<=a:=by
    exact natDegree_comp_le.trans (by
     have h1:(C c+X:BiPoly A).natDegree<=1 :=
      (natDegree_add_le _ _).trans (max_le (by simp) natDegree_X_le)
     nlinarith only[S,h1])
   have P:(q.comp (C c+X)).natDegree<=dg:=by
    exact natDegree_comp_le.trans (by
     have h1:(C c+X:BiPoly A).natDegree<=1 :=
      (natDegree_add_le _ _).trans (max_le (by simp) natDegree_X_le)
     nlinarith only[T,h1])
   have w:∀ (m:Fin a)(k:Fin (a+dg)),
     Polynomial.sylvester (p.comp (C c+X)) (q.comp (C c+X)) a dg k (Fin.castAdd dg m) =
      (X^m.val*q.comp (C c+X)).coeff k.val:=by
    intro m k
    simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_left,Set.mem_Icc,coeff_X_pow_mul']
    split_ifs with h1 I
    ·rfl
    ·exfalso;exact I h1.1
    ·exact(coeff_eq_zero_of_natDegree_lt (by omega)).symm
    ·rfl
   have v:∀ (r:Fin dg)(k:Fin (a+dg)),
     Polynomial.sylvester (p.comp (C c+X)) (q.comp (C c+X)) a dg k (Fin.natAdd a r) =
      (X^r.val*p.comp (C c+X)).coeff k.val:=by
    intro r k
    simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_right,Set.mem_Icc,coeff_X_pow_mul']
    split_ifs with h1 I
    ·rfl
    ·exfalso;exact I h1.1
    ·exact(coeff_eq_zero_of_natDegree_lt (by omega)).symm
    ·rfl
   induction j using Fin.addCases with
   | left m =>
     rw[Matrix.mul_apply,Matrix.mul_apply]
     have s:(∑ k:Fin (a+dg),M (a+dg) i k*Polynomial.sylvester p q a dg k (Fin.castAdd dg m)) =
       ((X^m.val*q).comp (C c+X)).coeff i.val:=by
      simp_rw[y]
      symm;apply b
      intro d z
      exact coeff_eq_zero_of_natDegree_lt
       ((natDegree_mul_le.trans (Nat.add_le_add (natDegree_X_pow_le m.val) T)).trans_lt (by have:=m.isLt;omega))
     have t:(∑ k:Fin (a+dg),
       Polynomial.sylvester (p.comp (C c+X)) (q.comp (C c+X)) a dg i k*B k (Fin.castAdd dg m)) =
       ∑ l:Fin a,(X^l.val*q.comp (C c+X)).coeff i.val*M a l m:=by
      rw[Fin.sum_univ_add]
      have H:(∑ l:Fin dg,Polynomial.sylvester (p.comp (C c+X)) (q.comp (C c+X)) a dg i (Fin.natAdd a l) *
        B (Fin.natAdd a l) (Fin.castAdd dg m))=0:=by
       apply Finset.sum_eq_zero;intro l _
       simp[B,Matrix.reindex_apply,Matrix.submatrix_apply]
      rw[H,add_zero]
      apply Finset.sum_congr rfl;intro l _
      rw[w]
      simp[B,Matrix.reindex_apply,Matrix.submatrix_apply]
     rw[s,t,mul_comp,pow_comp,X_comp]
     have n:(C c+X:BiPoly A)^m.val = ∑ l:Fin a,C (M a l m)*X^l.val:=by
      apply Polynomial.ext;intro d;rw[udi]
      have h:=b a (X^m.val) (fun U hd'=>by
       rw[coeff_X_pow];exact if_neg (by have:=m.isLt;omega))
      by_cases z:d<a
      ·have hd':=h ⟨d,z⟩
       rw[pow_comp,X_comp] at hd'
       rw[hd',Finset.sum_eq_single m]
       ·simp only[coeff_X_pow,if_pos rfl,mul_one]
        rw[Finset.sum_eq_single ⟨d,z⟩]
        ·simp[coeff_C_mul_X_pow]
        ·intro l _ hne;have:d≠l.val:=fun D=>hne (Fin.ext D.symm)
         simp[coeff_C_mul_X_pow,this]
        ·intro e;exact absurd (Finset.mem_univ _) e
       ·intro j _ hne;have:j.val≠m.val:=fun D=>hne (Fin.ext D)
        simp[coeff_X_pow,this]
       ·intro e;exact absurd (Finset.mem_univ _) e
      ·have H:((C c+X:BiPoly A)^m.val).coeff d=0:=by
        apply coeff_eq_zero_of_natDegree_lt
        have h1:(C c+X:BiPoly A).natDegree<=1 :=
         (natDegree_add_le _ _).trans (max_le (by simp) natDegree_X_le)
        exact(natDegree_pow_le.trans (by nlinarith only[h1])).trans_lt (by have:=m.isLt;omega)
       rw[H];symm;apply Finset.sum_eq_zero;intro l _
       rw[coeff_C_mul_X_pow,if_neg (by have:=l.isLt;omega)]
     rw[n,Finset.sum_mul,udi]
     apply Finset.sum_congr rfl;intro l _
     rw[mul_assoc,coeff_C_mul,mul_comm]
   | right r =>
     rw[Matrix.mul_apply,Matrix.mul_apply]
     have s:(∑ k:Fin (a+dg),M (a+dg) i k*Polynomial.sylvester p q a dg k (Fin.natAdd a r)) =
       ((X^r.val*p).comp (C c+X)).coeff i.val:=by
      simp_rw[x]
      symm;apply b
      intro d z
      exact coeff_eq_zero_of_natDegree_lt
       ((natDegree_mul_le.trans (Nat.add_le_add (natDegree_X_pow_le r.val) S)).trans_lt (by have:=r.isLt;omega))
     have t:(∑ k:Fin (a+dg),
       Polynomial.sylvester (p.comp (C c+X)) (q.comp (C c+X)) a dg i k*B k (Fin.natAdd a r)) =
       ∑ l:Fin dg,(X^l.val*p.comp (C c+X)).coeff i.val*M dg l r:=by
      rw[Fin.sum_univ_add]
      have H:(∑ l:Fin a,Polynomial.sylvester (p.comp (C c+X)) (q.comp (C c+X)) a dg i (Fin.castAdd dg l) *
        B (Fin.castAdd dg l) (Fin.natAdd a r))=0:=by
       apply Finset.sum_eq_zero;intro l _
       simp[B,Matrix.reindex_apply,Matrix.submatrix_apply]
      rw[H,zero_add]
      apply Finset.sum_congr rfl;intro l _
      rw[v]
      simp[B,Matrix.reindex_apply,Matrix.submatrix_apply]
     rw[s,t,mul_comp,pow_comp,X_comp]
     have n:(C c+X:BiPoly A)^r.val = ∑ l:Fin dg,C (M dg l r)*X^l.val:=by
      apply Polynomial.ext;intro d;rw[udi]
      have h:=b dg (X^r.val) (fun U hd'=>by
       rw[coeff_X_pow];exact if_neg (by have:=r.isLt;omega))
      by_cases z:d<dg
      ·have hd':=h ⟨d,z⟩
       rw[pow_comp,X_comp] at hd'
       rw[hd',Finset.sum_eq_single r]
       ·simp only[coeff_X_pow,if_pos rfl,mul_one]
        rw[Finset.sum_eq_single ⟨d,z⟩]
        ·simp[coeff_C_mul_X_pow]
        ·intro l _ hne;have:d≠l.val:=fun D=>hne (Fin.ext D.symm)
         simp[coeff_C_mul_X_pow,this]
        ·intro e;exact absurd (Finset.mem_univ _) e
       ·intro j _ hne;have:j.val≠r.val:=fun D=>hne (Fin.ext D)
        simp[coeff_X_pow,this]
       ·intro e;exact absurd (Finset.mem_univ _) e
      ·have H:((C c+X:BiPoly A)^r.val).coeff d=0:=by
        apply coeff_eq_zero_of_natDegree_lt
        have h1:(C c+X:BiPoly A).natDegree<=1 :=
         (natDegree_add_le _ _).trans (max_le (by simp) natDegree_X_le)
        exact(natDegree_pow_le.trans (by nlinarith only[h1])).trans_lt (by have:=r.isLt;omega)
       rw[H];symm;apply Finset.sum_eq_zero;intro l _
       rw[coeff_C_mul_X_pow,if_neg (by have:=l.isLt;omega)]
     rw[n,Finset.sum_mul,udi]
     apply Finset.sum_congr rfl;intro l _
     rw[mul_assoc,coeff_C_mul,mul_comm]
  have G:=congrArg Matrix.det u
  rw[Matrix.det_mul,Matrix.det_mul,o,L,one_mul,mul_one] at G
  exact G.symm
 rw[E (f.map φ) (g.map φ) (C y0) (natDegree_map_le.trans J) (natDegree_map_le.trans K),N]
 rfl
end BivarOrd
section KerDLocalOrders
variable {F:Type*} [Field F] [CharP F 2]
private lemma caJ(c:F)(n i:ℕ) :
  (((C c+X:Polynomial F)^2)^n).coeff i =
   if i % 2=0 then (Nat.choose n (i/2):F)*(c^2)^(n-i/2) else 0:=by
 have e:(C c+X:Polynomial F)^2=C (c^2)+X^2:=by rw[CharTwo.add_sq,map_pow]
 rw[e,add_comm,add_pow,udi]
 have a:∀ l,((X^2:Polynomial F)^l*C (c^2)^(n-l)*(Nat.choose n l:Polynomial F)).coeff i =
   if i=2*l then (Nat.choose n l:F)*(c^2)^(n-l) else 0:=by
  intro l
  rw[show (X^2:Polynomial F)^l*C (c^2)^(n-l)*(Nat.choose n l:Polynomial F) =
    C ((Nat.choose n l:F)*(c^2)^(n-l))*X^(2*l) by
   rw[<- pow_mul,<- map_pow,<- C_eq_natCast,map_mul];ring,coeff_C_mul_X_pow]
 simp_rw[a]
 by_cases f:i % 2=0
 ·rw[if_pos f]
  by_cases g:i/2<n+1
  ·rw[Finset.sum_eq_single (i/2)]
   ·rw[if_pos (by omega)]
   ·intro l _ h;rw[if_neg (by omega)]
   ·intro b;exact absurd (Finset.mem_range.mpr g) b
  ·rw[Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,zero_mul]
   apply Finset.sum_eq_zero;intro l d
   have:=Finset.mem_range.mp d;rw[if_neg (by omega)]
 ·rw[if_neg f]
  apply Finset.sum_eq_zero;intro l _;rw[if_neg (by omega)]
private lemma fz1(c:F)(n i:ℕ) :
  ((C c+X)*((C c+X:Polynomial F)^2)^n).coeff i =
   if i % 2=0 then c*((Nat.choose n (i/2):F)*(c^2)^(n-i/2))
   else (Nat.choose n (i/2):F)*(c^2)^(n-i/2):=by
 rw[add_mul,coeff_add,coeff_C_mul]
 cases i with
 | zero =>
   rw[coeff_X_mul_zero,add_zero,caJ];simp
 | succ m =>
   rw[coeff_X_mul,caJ,caJ]
   by_cases b:(m+1) % 2=0
   ·have e:m % 2≠0:=by omega
    rw[if_pos b,if_neg e,add_zero,if_pos b]
   ·have d:m % 2=0:=by omega
    have a:m/2=(m+1)/2:=by omega
    rw[if_neg b,if_pos d,mul_zero,zero_add,a,if_neg b]
private lemma ek5(p q:Polynomial F)(j i:ℕ) :
  ((C p*q.map C:BiPoly F).coeff j).coeff i=p.coeff i*q.coeff j:=by
 rw[Polynomial.coeff_C_mul,Polynomial.coeff_map,Polynomial.coeff_mul_C]
private lemma fAp(y0:F)(a:ℕ) :
  ((C (C y0)+X:BiPoly F)^2)^a=(((C y0+X:Polynomial F)^2)^a).map C:=by
 simp only[Polynomial.map_pow,Polynomial.map_add,Polynomial.map_C,Polynomial.map_X]
private lemma fBB(x0 y0 c:F)(a b i j:ℕ) :
  ((tU x0 y0 (C (C c)*C (X^2)^a*(X^2)^b)).coeff j).coeff i =
   if i % 2=0/\j % 2=0 then
    c*(Nat.choose a (i/2):F)*(x0^2)^(a-i/2)*((Nat.choose b (j/2):F)*(y0^2)^(b-j/2))
   else 0:=by
 rw[ukZ,ukZ,aLu,uoE,aLu,uoE,uoE,bcU]
 simp only[C_comp,pow_comp,X_comp,<- map_pow,<- map_mul]
 rw[fAp,ek5,coeff_C_mul,
   caJ,caJ]
 split_ifs<;>simp only[mul_zero,zero_mul,mul_assoc]
 all_goals omega
private lemma ipN(x0 y0 c:F)(b a i j:ℕ) :
  ((tU x0 y0 (C (C c)*X*C (X^2)^b*(X^2)^a)).coeff j).coeff i =
   if i % 2=0/\j % 2=0 then
    c*y0*(Nat.choose b (i/2):F)*(x0^2)^(b-i/2)*((Nat.choose a (j/2):F)*(y0^2)^(a-j/2))
   else if i % 2=0/\j % 2=1 then
    c*(Nat.choose b (i/2):F)*(x0^2)^(b-i/2)*((Nat.choose a (j/2):F)*(y0^2)^(a-j/2))
   else 0:=by
 rw[show C (C c)*X*C (X^2)^b*(X^2)^a =
   (C (C c)*C (X^2)^b)*(X*(X^2)^a) by ring]
 rw[ukZ,ukZ,ukZ,aLu,uoE,aLu,bcU,uoE,uoE,bcU]
 simp only[C_comp,pow_comp,X_comp,<- map_pow,<- map_mul]
 rw[show (C (C y0)+X:BiPoly F)*((C (C y0)+X)^2)^a =
   ((C y0+X)*((C y0+X:Polynomial F)^2)^a).map C by
  simp only[Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,Polynomial.map_C,Polynomial.map_X]]
 rw[ek5,coeff_C_mul,
   caJ,fz1]
 split_ifs<;>first | omega | ring
private lemma ipM(x0 y0 c:F)(a b i j:ℕ) :
  ((tU x0 y0 (C (C c)*C X*C (X^2)^a*(X^2)^b)).coeff j).coeff i =
   if i % 2=0/\j % 2=0 then
    c*x0*(Nat.choose a (i/2):F)*(x0^2)^(a-i/2)*((Nat.choose b (j/2):F)*(y0^2)^(b-j/2))
   else if i % 2=1/\j % 2=0 then
    c*(Nat.choose a (i/2):F)*(x0^2)^(a-i/2)*((Nat.choose b (j/2):F)*(y0^2)^(b-j/2))
   else 0:=by
 rw[ukZ,ukZ,ukZ,aLu,aLu,uoE,aLu,uoE,uoE,bcU]
 simp only[C_comp,pow_comp,X_comp,<- map_pow,<- map_mul]
 rw[fAp,ek5,
   show C c*(C x0+X)*((C x0+X)^2)^a=C c*((C x0+X)*((C x0+X)^2)^a) by ring,
   coeff_C_mul,fz1,caJ]
 split_ifs<;>first | omega | ring
private lemma dtX(c x0 y0:F)(f h e g:ℕ) :
  c*(Nat.choose f e:F)*(x0^2)^(f-e)*((Nat.choose h g:F)*(y0^2)^(h-g)) =
   c*∑ b∈Finset.range (f+1),∑ a∈Finset.range (h+1),
    (Nat.choose f b:F)*(x0^2)^(f-b)*((Nat.choose h a:F)*(y0^2)^(h-a))*
    (if e=b/\g=a then (1:F) else 0):=by
 by_cases m:e<=f
 ·by_cases o:g<=h
  ·rw[Finset.sum_eq_single e,Finset.sum_eq_single g]
   ·simp only[and_self,↓reduceIte,mul_one];ring
   ·intro a _ hne;simp only[hne.symm,and_false,↓reduceIte,mul_zero]
   ·intro d;exact absurd (Finset.mem_range.mpr (by omega)) d
   ·intro b _ hne
    apply Finset.sum_eq_zero;intro a _;simp only[hne.symm,false_and,↓reduceIte,mul_zero]
   ·intro d;exact absurd (Finset.mem_range.mpr (by omega)) d
  ·rw[Nat.choose_eq_zero_of_lt (n:=h) (k:=g) (by omega)];simp only[Nat.cast_zero,zero_mul,mul_zero]
   symm;rw[mul_eq_zero];right
   apply Finset.sum_eq_zero;intro b _;apply Finset.sum_eq_zero;intro a l
   have hne:g≠a:=by have:=Finset.mem_range.mp l;omega
   simp only[hne,and_false,↓reduceIte,mul_zero]
 ·rw[Nat.choose_eq_zero_of_lt (n:=f) (k:=e) (by omega)];simp only[Nat.cast_zero,zero_mul,mul_zero]
  symm;rw[mul_eq_zero];right
  apply Finset.sum_eq_zero;intro b j;apply Finset.sum_eq_zero;intro a _
  have hne:e≠b:=by have:=Finset.mem_range.mp j;omega
  simp only[hne,false_and,↓reduceIte,mul_zero]
private lemma fz6(c s x0 y0:F)(d e f g:ℕ) :
  c*s*(Nat.choose d f:F)*(x0^2)^(d-f)*((Nat.choose e g:F)*(y0^2)^(e-g)) =
   c*∑ a∈Finset.range (d+1),∑ b∈Finset.range (e+1),
    (Nat.choose d a:F)*(x0^2)^(d-a)*((Nat.choose e b:F)*(y0^2)^(e-b))*
    (s*(if f=a/\g=b then (1:F) else 0)):=by
 rw[dtX (c*s) x0 y0 d e f g,mul_assoc,Finset.mul_sum]
 congr 1;apply Finset.sum_congr rfl;intro a _
 rw[Finset.mul_sum];apply Finset.sum_congr rfl;intro b _;ring
private lemma fAD{ι:Type*}(x0 y0:F)(S:Finset ι)(g:ι->BiPoly F) :
  tU x0 y0 (∑ e∈S,g e)=∑ e∈S,tU x0 y0 (g e):=by
 classical
 induction S using Finset.induction_on with
 | empty=>unfold tU;simp
 | insert a S ha ih=>rw[Finset.sum_insert ha,uwC,ih,Finset.sum_insert ha]
private lemma bcs(k q j c d:ℕ)(b:IL k 1)(o:j<2) :
  ufB k 1 q j c d b=if b.1=(q,j,c,d) then (1:ℕ) else 0:=by
 by_cases p:q+c+d<k
 ·cases c with
  | zero=>rfl
  | succ a =>
    unfold ufB
    have n:¬(q+(a+1)+d>=k):=by omega
    simp[n,o]
 ·have l:q+c+d>=k:=by omega
  have f:b.1≠(q,j,c,d):=by
   intro h;rcases b with ⟨⟨s,r,a,g⟩,e⟩
   have m:=((ujg k 1 s r a g).mp e).2.1
   simp only[Prod.mk.injEq] at h;rcases h with ⟨rfl,rfl,rfl,rfl⟩;omega
  rw[if_neg f]
  cases c with
  | zero=>unfold ufB;exact if_neg f
  | succ a=>unfold ufB;simp[l]
private lemma iGq{wY W_F k:ℕ}(o:0<wY)(x0 y0:F)
  (b:KerDIdx wY W_F 1->F)
  (m:twOrdGE (∑ e:KerDIdx wY W_F 1,locC (b e)*udF x0 y0 e.1) k) :
  ∀ c:IL k 1,
   (∑ e:KerDIdx wY W_F 1,b e*ugP k 1 x0 y0 e.1 c)=0:=by
 apply u4l k 1
 have j:twOrdGE ((∑ e:KerDIdx wY W_F 1,locC (b e)*udF x0 y0 e.1) -
   ∑ c:IL k 1,locC (∑ e:KerDIdx wY W_F 1,b e*ugP k 1 x0 y0 e.1 c) *
    SI c.1) k:=by
  have l:(∑ e:KerDIdx wY W_F 1,locC (b e)*udF x0 y0 e.1) -
    ∑ c:IL k 1,locC (∑ e:KerDIdx wY W_F 1,b e*ugP k 1 x0 y0 e.1 c) *
     SI c.1 =
    ∑ e:KerDIdx wY W_F 1,locC (b e) *
     (udF x0 y0 e.1 -
      ∑ c:IL k 1,locC (ugP k 1 x0 y0 e.1 c)*SI c.1):=by
   simp_rw[locC,map_sum,Finset.sum_mul]
   rw[Finset.sum_comm,<- Finset.sum_sub_distrib (G:=LocalPoly F)]
   apply Finset.sum_congr rfl;intro e _
   have n:∀ x y z:LocalPoly F,x*(y-z)=x*y-x*z:=fun x y z =>
    eq_sub_of_add_eq (G:=LocalPoly F) (by rw[<- mul_add,sub_add_cancel (G:=LocalPoly F)])
   rw[n];refine congrArg₂ (· - ·) rfl ?_
   refine(Finset.sum_congr rfl fun c _ => ?_).trans (Finset.mul_sum _ _ _).symm
   simp only[map_mul,mul_assoc]
  rw[l]
  have g:∀ (S:Finset (KerDIdx wY W_F 1))(f:KerDIdx wY W_F 1->LocalPoly F),
    (∀ e∈S,twOrdGE (f e) k)->twOrdGE (∑ e∈S,f e) k:=by
   intro S f p;classical
   induction S using Finset.induction_on with
   | empty=>simp[u3K]
   | insert a S ha ih =>
     rw[Finset.sum_insert ha]
     exact uwI (p a (Finset.mem_insert_self _ _))
      (ih fun y q=>p y (Finset.mem_insert_of_mem q))
  apply g;intro e _
  have h:=(uew wY W_F 1 o e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
  simpa using ulc (unY _)
   (u1I k 1 x0 y0 e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2 h.1 h.2.1)
 have d:=uxQ m j
 rw[sub_sub_cancel (G:=LocalPoly F)] at d
 exact d
private def cTG{wY W_F:ℕ}(x0 y0:F)(a:KerDIdx wY W_F 1->F)(b c:ℕ):F :=
 ∑ e:KerDIdx wY W_F 1,
  if e.1.1=0/\e.1.2.1=0 then
   a e*(Nat.choose e.1.2.2.2 b:F)*(x0^2)^(e.1.2.2.2-b) *
    ((Nat.choose e.1.2.2.1 c:F)*(y0^2)^(e.1.2.2.1-c))
  else if e.1.1=0/\e.1.2.1=1 then
   a e*y0*(Nat.choose e.1.2.2.2 b:F)*(x0^2)^(e.1.2.2.2-b) *
    ((Nat.choose e.1.2.2.1 c:F)*(y0^2)^(e.1.2.2.1-c))
  else 0
private def cTH{wY W_F:ℕ}(x0 y0:F)(a:KerDIdx wY W_F 1->F)(b c:ℕ):F :=
 ∑ e:KerDIdx wY W_F 1,
  if e.1.1=1/\e.1.2.1=0 then
   a e*(Nat.choose e.1.2.2.2 b:F)*(x0^2)^(e.1.2.2.2-b) *
    ((Nat.choose e.1.2.2.1 c:F)*(y0^2)^(e.1.2.2.1-c))
  else if e.1.1=0/\e.1.2.1=1 then
   a e*x0*(Nat.choose e.1.2.2.2 b:F)*(x0^2)^(e.1.2.2.2-b) *
    ((Nat.choose e.1.2.2.1 c:F)*(y0^2)^(e.1.2.2.1-c))
  else 0
private def b1g{wY W_F:ℕ}(x0 y0:F)(a:KerDIdx wY W_F 1->F)(b c:ℕ):F :=
 ∑ e:KerDIdx wY W_F 1,
  if e.1.1=0/\e.1.2.1=1 then
   a e*(Nat.choose e.1.2.2.2 b:F)*(x0^2)^(e.1.2.2.2-b) *
    ((Nat.choose e.1.2.2.1 c:F)*(y0^2)^(e.1.2.2.1-c))
  else 0
theorem dh7{wY W_F k:ℕ}(h:0<wY)(x0 y0:F)
  (a:KerDIdx wY W_F 1->F)
  (u:twOrdGE (∑ e:KerDIdx wY W_F 1,locC (a e)*udF x0 y0 e.1) k) :
  let Fpoly:ContactPoly F := ∑ e:KerDIdx wY W_F 1,cC (a e)*ucS e.1
  ave x0 y0 (Fpoly.coeff 0) (2*k-1) /\
  ave x0 y0 (Fpoly.coeff 1) (2*k-1):=by
 intro Fpoly
 have n:=iGq h x0 y0 a u
 clear u
 have o:∀ c d,c+d<k->cTG x0 y0 a c d=0:=by
  intro c d v
  let b:IL k 1:=⟨(0,0,c,d),(ujg k 1 0 0 c d).mpr ⟨by omega,by omega,Or.inl (by omega)⟩⟩
  rw[<- n b];dsimp only[cTG]
  apply Finset.sum_congr rfl;intro⟨⟨k1,r1,b1,a1⟩,he⟩ _
  have g:=(uew wY W_F 1 h k1 r1 b1 a1).mp he
  unfold ugP
  rcases(show (k1=0/\r1=0)\/(k1=1/\r1=0)\/(k1=0/\r1=1) by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·simp only[true_and,↓reduceIte,bcs k 0 0 _ _ b (by omega),b,Prod.mk.injEq,
    Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
   exact dtX _ x0 y0 a1 b1 c d
  ·simp only[one_ne_zero,false_and,↓reduceIte,bcs k 0 1 _ _ b (by omega),b,
    Prod.mk.injEq,zero_ne_one,and_false,false_and,Nat.cast_zero,mul_zero,Finset.sum_const_zero]
  ·simp only[one_ne_zero,and_false,↓reduceIte,true_and,
    bcs k 0 0 _ _ b (by omega),bcs k 0 1 _ _ b (by omega),
    bcs k 1 0 _ _ b (by omega),b,Prod.mk.injEq,zero_ne_one,and_false,
    false_and,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,mul_zero,add_zero]
   exact fz6 _ y0 x0 y0 a1 b1 c d
 have s:∀ c d,c+d<k->cTH x0 y0 a c d=0:=by
  intro c d v
  let b:IL k 1:=⟨(0,1,c,d),(ujg k 1 0 1 c d).mpr ⟨by omega,by omega,Or.inl (by omega)⟩⟩
  rw[<- n b];dsimp only[cTH]
  apply Finset.sum_congr rfl;intro⟨⟨k1,r1,b1,a1⟩,he⟩ _
  have g:=(uew wY W_F 1 h k1 r1 b1 a1).mp he
  unfold ugP
  rcases(show (k1=0/\r1=0)\/(k1=1/\r1=0)\/(k1=0/\r1=1) by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·simp only[zero_ne_one,false_and,↓reduceIte,bcs k 0 0 _ _ b (by omega),b,
    Prod.mk.injEq,one_ne_zero,and_false,false_and,Nat.cast_zero,mul_zero,Finset.sum_const_zero]
  ·simp only[true_and,↓reduceIte,bcs k 0 1 _ _ b (by omega),b,Prod.mk.injEq,
    Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
   exact dtX _ x0 y0 a1 b1 c d
  ·simp only[zero_ne_one,false_and,↓reduceIte,true_and,one_ne_zero,
    bcs k 0 0 _ _ b (by omega),bcs k 0 1 _ _ b (by omega),
    bcs k 1 0 _ _ b (by omega),b,Prod.mk.injEq,and_false,Nat.cast_ite,Nat.cast_one,
    Nat.cast_zero,mul_zero,zero_add,add_zero]
   exact fz6 _ x0 x0 y0 a1 b1 c d
 have f:∀ c d,1+c+d<k->b1g x0 y0 a c d=0:=by
  intro c d v
  let b:IL k 1:=⟨(1,0,c,d),(ujg k 1 1 0 c d).mpr ⟨by omega,by omega,Or.inl (by omega)⟩⟩
  rw[<- n b];dsimp only[b1g]
  apply Finset.sum_congr rfl;intro⟨⟨k1,r1,b1,a1⟩,he⟩ _
  have g:=(uew wY W_F 1 h k1 r1 b1 a1).mp he
  unfold ugP
  rcases(show (k1=0/\r1=0)\/(k1=1/\r1=0)\/(k1=0/\r1=1) by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·simp only[zero_ne_one,and_false,↓reduceIte,bcs k 0 0 _ _ b (by omega),b,
    Prod.mk.injEq,one_ne_zero,false_and,Nat.cast_zero,mul_zero,Finset.sum_const_zero]
  ·simp only[one_ne_zero,false_and,↓reduceIte,bcs k 0 1 _ _ b (by omega),b,
    Prod.mk.injEq,false_and,Nat.cast_zero,mul_zero,Finset.sum_const_zero]
  ·simp only[true_and,one_ne_zero,↓reduceIte,
    bcs k 0 0 _ _ b (by omega),bcs k 0 1 _ _ b (by omega),
    bcs k 1 0 _ _ b (by omega),b,Prod.mk.injEq,false_and,Nat.cast_ite,Nat.cast_one,
    Nat.cast_zero,mul_zero,zero_add]
   exact dtX _ x0 y0 a1 b1 c d
 clear n
 have l:∀ i j,((tU x0 y0 (Fpoly.coeff 0)).coeff j).coeff i =
   if i % 2=0/\j % 2=0 then cTG x0 y0 a (i/2) (j/2)
   else if i % 2=0/\j % 2=1 then b1g x0 y0 a (i/2) (j/2)
   else 0:=by
  intro i j
  have w:Fpoly.coeff 0 =
    ∑ e:KerDIdx wY W_F 1,
     if e.1.1=0/\e.1.2.1=0 then
      C (C (a e))*(C (X^2)^e.1.2.2.2)*(X^2)^e.1.2.2.1
     else if e.1.1=0/\e.1.2.1=1 then
      C (C (a e))*X*(C (X^2)^e.1.2.2.2)*(X^2)^e.1.2.2.1
     else 0:=by
   dsimp[Fpoly];rw[udi]
   apply Finset.sum_congr rfl;intro⟨⟨k1,r1,b1,a1⟩,he⟩ _
   have g:=(uew wY W_F 1 h k1 r1 b1 a1).mp he
   rcases(show (k1=0/\r1=0)\/(k1=1/\r1=0)\/(k1=0/\r1=1) by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
   ·simp only[true_and,↓reduceIte];unfold ucS cC cR cY cX;dsimp only
    rw[pow_zero,pow_zero,one_mul,one_mul,
     show C (C (C (a ⟨(0,0,b1,a1),he⟩)))*((C (C X)^2)^a1*(C X^2)^b1) =
      C (C (C (a ⟨(0,0,b1,a1),he⟩))*C (X^2)^a1*(X^2)^b1) by simp only[map_mul,map_pow];ring,
     coeff_C,if_pos rfl]
   ·simp only[one_ne_zero,false_and,↓reduceIte];unfold ucS cC cR cY cX;dsimp only
    rw[pow_one,pow_zero,mul_one,
     show ∀ (p q r:ContactPoly F),p*(X*q*r)=X*(p*q*r) by intros;ring,coeff_X_mul_zero]
   ·simp only[one_ne_zero,and_false,↓reduceIte,true_and];unfold ucS cC cR cY cX;dsimp only
    rw[pow_zero,pow_one,one_mul,
     show C (C (C (a ⟨(0,1,b1,a1),he⟩)))*((C X+C (C X)*X)*(C (C X)^2)^a1*(C X^2)^b1) =
      C (C (C (a ⟨(0,1,b1,a1),he⟩))*X*C (X^2)^a1*(X^2)^b1) +
      X*C (C (C (a ⟨(0,1,b1,a1),he⟩))*C X*C (X^2)^a1*(X^2)^b1) by simp only[map_mul,map_pow];ring,
     coeff_add,coeff_C,if_pos rfl,coeff_X_mul_zero,add_zero]
  rw[w,fAD,udi,udi]
  have t:(if i % 2=0/\j % 2=0 then cTG x0 y0 a (i/2) (j/2)
    else if i % 2=0/\j % 2=1 then b1g x0 y0 a (i/2) (j/2) else 0) =
    ∑ e:KerDIdx wY W_F 1,
     if i % 2=0/\j % 2=0 then
      (if e.1.1=0/\e.1.2.1=0 then
       a e*(Nat.choose e.1.2.2.2 (i/2):F)*(x0^2)^(e.1.2.2.2-i/2)*((Nat.choose e.1.2.2.1 (j/2):F)*(y0^2)^(e.1.2.2.1-j/2))
       else if e.1.1=0/\e.1.2.1=1 then
       a e*y0*(Nat.choose e.1.2.2.2 (i/2):F)*(x0^2)^(e.1.2.2.2-i/2)*((Nat.choose e.1.2.2.1 (j/2):F)*(y0^2)^(e.1.2.2.1-j/2))
       else 0)
     else if i % 2=0/\j % 2=1 then
      (if e.1.1=0/\e.1.2.1=1 then
       a e*(Nat.choose e.1.2.2.2 (i/2):F)*(x0^2)^(e.1.2.2.2-i/2)*((Nat.choose e.1.2.2.1 (j/2):F)*(y0^2)^(e.1.2.2.1-j/2))
       else 0)
     else 0:=by dsimp only[cTG,b1g];split_ifs<;>[rfl;rfl;simp]
  rw[t]
  apply Finset.sum_congr rfl;intro⟨⟨k1,r1,b1,a1⟩,he⟩ _
  have g:=(uew wY W_F 1 h k1 r1 b1 a1).mp he
  rcases(show (k1=0/\r1=0)\/(k1=0/\r1=1)\/(k1=1/\r1=0) by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·simp only[true_and,false_and,zero_ne_one,one_ne_zero,and_false,↓reduceIte]
   rw[fBB];split_ifs<;>rfl
  ·simp only[true_and,false_and,zero_ne_one,one_ne_zero,and_false,↓reduceIte]
   exact ipN x0 y0 _ a1 b1 i j
  ·simp only[true_and,false_and,zero_ne_one,one_ne_zero,and_false,↓reduceIte]
   unfold tU;simp
 have m:∀ i j,((tU x0 y0 (Fpoly.coeff 1)).coeff j).coeff i =
   if i % 2=0/\j % 2=0 then cTH x0 y0 a (i/2) (j/2)
   else if i % 2=1/\j % 2=0 then b1g x0 y0 a (i/2) (j/2)
   else 0:=by
  intro i j
  have x:Fpoly.coeff 1 =
    ∑ e:KerDIdx wY W_F 1,
     if e.1.1=1/\e.1.2.1=0 then
      C (C (a e))*(C (X^2)^e.1.2.2.2)*(X^2)^e.1.2.2.1
     else if e.1.1=0/\e.1.2.1=1 then
      C (C (a e))*C X*(C (X^2)^e.1.2.2.2)*(X^2)^e.1.2.2.1
     else 0:=by
   dsimp[Fpoly];rw[udi]
   apply Finset.sum_congr rfl;intro⟨⟨k1,r1,b1,a1⟩,he⟩ _
   have g:=(uew wY W_F 1 h k1 r1 b1 a1).mp he
   rcases(show (k1=0/\r1=0)\/(k1=1/\r1=0)\/(k1=0/\r1=1) by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
   ·simp only[zero_ne_one,false_and,true_and,and_false,↓reduceIte];unfold ucS cC cR cY cX;dsimp only
    rw[pow_zero,pow_zero,one_mul,one_mul,
     show C (C (C (a ⟨(0,0,b1,a1),he⟩)))*((C (C X)^2)^a1*(C X^2)^b1) =
      C (C (C (a ⟨(0,0,b1,a1),he⟩))*C (X^2)^a1*(X^2)^b1) by simp only[map_mul,map_pow];ring,
     coeff_C,if_neg one_ne_zero]
   ·simp only[true_and,↓reduceIte];unfold ucS cC cR cY cX;dsimp only
    rw[pow_one,pow_zero,mul_one,
     show C (C (C (a ⟨(1,0,b1,a1),he⟩)))*(X*(C (C X)^2)^a1*(C X^2)^b1) =
      X*C (C (C (a ⟨(1,0,b1,a1),he⟩))*C (X^2)^a1*(X^2)^b1) by simp only[map_mul,map_pow];ring,
     coeff_X_mul,coeff_C,if_pos rfl]
   ·simp only[zero_ne_one,false_and,↓reduceIte,true_and];unfold ucS cC cR cY cX;dsimp only
    rw[pow_zero,pow_one,one_mul,
     show C (C (C (a ⟨(0,1,b1,a1),he⟩)))*((C X+C (C X)*X)*(C (C X)^2)^a1*(C X^2)^b1) =
      C (C (C (a ⟨(0,1,b1,a1),he⟩))*X*C (X^2)^a1*(X^2)^b1) +
      X*C (C (C (a ⟨(0,1,b1,a1),he⟩))*C X*C (X^2)^a1*(X^2)^b1) by simp only[map_mul,map_pow];ring,
     coeff_add,coeff_C,if_neg one_ne_zero,zero_add,coeff_X_mul,coeff_C,if_pos rfl]
  rw[x,fAD,udi,udi]
  have t:(if i % 2=0/\j % 2=0 then cTH x0 y0 a (i/2) (j/2)
    else if i % 2=1/\j % 2=0 then b1g x0 y0 a (i/2) (j/2) else 0) =
    ∑ e:KerDIdx wY W_F 1,
     if i % 2=0/\j % 2=0 then
      (if e.1.1=1/\e.1.2.1=0 then
       a e*(Nat.choose e.1.2.2.2 (i/2):F)*(x0^2)^(e.1.2.2.2-i/2)*((Nat.choose e.1.2.2.1 (j/2):F)*(y0^2)^(e.1.2.2.1-j/2))
       else if e.1.1=0/\e.1.2.1=1 then
       a e*x0*(Nat.choose e.1.2.2.2 (i/2):F)*(x0^2)^(e.1.2.2.2-i/2)*((Nat.choose e.1.2.2.1 (j/2):F)*(y0^2)^(e.1.2.2.1-j/2))
       else 0)
     else if i % 2=1/\j % 2=0 then
      (if e.1.1=0/\e.1.2.1=1 then
       a e*(Nat.choose e.1.2.2.2 (i/2):F)*(x0^2)^(e.1.2.2.2-i/2)*((Nat.choose e.1.2.2.1 (j/2):F)*(y0^2)^(e.1.2.2.1-j/2))
       else 0)
     else 0:=by dsimp only[cTH,b1g];split_ifs<;>[rfl;rfl;simp]
  rw[t]
  apply Finset.sum_congr rfl;intro⟨⟨k1,r1,b1,a1⟩,he⟩ _
  have g:=(uew wY W_F 1 h k1 r1 b1 a1).mp he
  rcases(show (k1=1/\r1=0)\/(k1=0/\r1=1)\/(k1=0/\r1=0) by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·simp only[true_and,false_and,zero_ne_one,one_ne_zero,and_false,↓reduceIte]
   rw[fBB];split_ifs<;>rfl
  ·simp only[true_and,false_and,zero_ne_one,one_ne_zero,and_false,↓reduceIte]
   exact ipM x0 y0 _ a1 b1 i j
  ·simp only[true_and,false_and,zero_ne_one,one_ne_zero,and_false,↓reduceIte]
   unfold tU;simp
 constructor
 ·intro i j y;rw[l];split_ifs with z A
  ·exact o (i/2) (j/2) (by omega)
  ·exact f (i/2) (j/2) (by omega)
  ·rfl
 ·intro i j y;rw[m];split_ifs with z A
  ·exact s (i/2) (j/2) (by omega)
  ·exact f (i/2) (j/2) (by omega)
  ·rfl
noncomputable def byZ (F:Type*) [Field F] [Fintype F] [CharP F 2]:F ≃+* F :=
 RingEquiv.ofBijective (frobenius F 2)
  ((Fintype.bijective_iff_injective_and_card (frobenius F 2)).mpr
   ⟨frobenius_inj F 2,rfl⟩)
lemma dik{F:Type*} [Field F] [Fintype F] [CharP F 2](a:F) :
  ((byZ F).symm a)^2=a:=by
 have h:=(byZ F).apply_symm_apply a
 change frobenius F 2 ((byZ F).symm a)=a at h
 rwa [frobenius_def] at h

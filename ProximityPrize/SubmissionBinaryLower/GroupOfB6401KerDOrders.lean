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
def Ba3 (m w i:ℕ):ℕ:=
 (m-w*i)-(m-w*(i+1))
lemma Syx (m w k:ℕ):
  ∑ i∈Finset.range k,Ba3 m w i=m-(m-w*k):=by
 induction k with
 | zero=>simp[Ba3]
 | succ k ih=>
   rw[Finset.sum_range_succ,ih]
   unfold Ba3
   have h1:m-w*(k+1)<=m-w*k:=Nat.sub_le_sub_left (Nat.mul_le_mul_left w (Nat.le_succ k)) m
   have h2:m-w*k<=m:=Nat.sub_le m (w*k)
   omega
lemma Mrb (m w k:ℕ):
  m-w*k+∑ i∈Finset.range k,Ba3 m w i=m:=by
 rw[Syx]
 have:m-w*k<=m:=Nat.sub_le m (w*k)
 omega
def u3n (df mf dg mg w:ℕ):List ℕ:=
 let gf:List ℕ:=(List.range df).flatMap fun i=>List.replicate dg (Ba3 mf w i)
 let gg:List ℕ:=(List.range dg).flatMap fun j=>List.replicate df (Ba3 mg w j)
 (gf++gg).mergeSort (·>=·)
def uk7 (df mf dg mg w:ℕ):ℕ:=
 if df=0 then dg*mf
 else if dg=0 then df*mg
 else dg*mf+df*mg-((u3n df mf dg mg w).take (df*dg)).sum
def ug0 (df mf dg mg:ℕ):ℕ:=
 if df=0 then dg*mf
 else if dg=0 then df*mg
 else dg*mf+df*mg+(df-mf)*(dg-mg)-df*dg
private lemma Lx {α β:Type*} {l:List α} {f g:α ->List β}
  (h:∀ x∈l,(f x).Sublist (g x)):(l.flatMap f).Sublist (l.flatMap g):=by
 induction l with
 | nil=>simp
 | cons x xs ih=>
   simp only[List.flatMap_cons]
   exact (h x (by simp)).append (ih fun y hy=>h y (by simp[hy]))
private lemma K7 (n:ℕ) (f:ℕ ->ℕ):
  ((List.range n).map f).sum=∑ i∈Finset.range n,f i:=by
 induction n with
 | zero=>simp
 | succ n ih=>
   rw[List.range_succ,List.map_append,List.sum_append,ih,Finset.sum_range_succ]
   simp
private lemma M5 {α:Type*} (l:List α) (f:α ->List ℕ):
  (l.flatMap f).sum=(l.map fun x=>(f x).sum).sum:=by
 induction l with
 | nil=>simp
 | cons x xs ih=>
   simp[List.flatMap_cons,List.sum_append,ih]
lemma M55 {s l:List ℕ} (AQ2:s.Sublist l):
  s.sum<=((l.mergeSort (·>=·)).take s.length).sum:=by
 have C7T:(l.mergeSort (·>=·)).Perm l:=List.mergeSort_perm l (·>=·)
 have N0:(l.mergeSort (·>=·)).Pairwise (·>=·):=
  List.pairwise_mergeSort' (·>=·) l
 have I8B:∀ (L:List ℕ),L.Pairwise (·>=·) ->
   ∀ (S:Multiset ℕ),S<=(L:Multiset ℕ) ->S.sum<=(L.take (Multiset.card S)).sum:=by
  intro L hL
  induction L with
  | nil=>
    intro S hS
    have:S=0:=Multiset.le_zero.mp hS
    simp[this]
  | cons a t ih=>
    intro S hS
    have ht:t.Pairwise (·>=·):=(List.pairwise_cons.mp hL).2
    have ha:∀ x∈t,a>=x:=(List.pairwise_cons.mp hL).1
    by_cases hS0:S=0
    .simp[hS0]
    .by_cases haS:a∈S
     .obtain ⟨S',rfl⟩:=Multiset.exists_cons_of_mem haS
      have N8:S'<=(t:Multiset ℕ):=by
       rw[<-Multiset.cons_le_cons_iff a]
       exact hS
      have AeP:Multiset.card (a::ₘ S')=Multiset.card S'+1:=Multiset.card_cons a S'
      rw[AeP,List.take_succ_cons,List.sum_cons,Multiset.sum_cons]
      exact Nat.add_le_add_left (ih ht S' N8) a
     .obtain ⟨b,hb⟩:=Multiset.exists_mem_of_ne_zero hS0
      obtain ⟨S',rfl⟩:=Multiset.exists_cons_of_mem hb
      have Lw:b::ₘ S'<=(t:Multiset ℕ):=by
       have hle:∀ x,Multiset.count x (b::ₘ S')<=Multiset.count x (t:Multiset ℕ):=by
        intro x
        have LR:=Multiset.le_iff_count.mp hS x
        change Multiset.count x (b::ₘ S')<=Multiset.count x (a::ₘ (t:Multiset ℕ)) at LR
        by_cases hxa:x=a
        .subst hxa
         have h0:Multiset.count x (b::ₘ S')=0:=Multiset.count_eq_zero.mpr haS
         omega
        .rw[Multiset.count_cons_of_ne hxa] at LR
         exact LR
       exact Multiset.le_iff_count.mpr hle
      have Md:S'<=(t:Multiset ℕ):=(Multiset.le_cons_self S' b).trans Lw
      have MZ:b∈t:=by
       have:b∈(t:Multiset ℕ):=Multiset.mem_of_le Lw (Multiset.mem_cons_self b S')
       simpa using this
      have hba:b<=a:=ha b MZ
      have AeP:Multiset.card (b::ₘ S')=Multiset.card S'+1:=Multiset.card_cons b S'
      rw[AeP,List.take_succ_cons,List.sum_cons,Multiset.sum_cons]
      exact Nat.add_le_add hba (ih ht S' Md)
 have hle:(s:Multiset ℕ)<=((l.mergeSort (·>=·)):Multiset ℕ):=by
  rw[Multiset.coe_eq_coe.mpr C7T]
  exact Multiset.coe_le.mpr AQ2.subperm
 simpa using I8B (l.mergeSort (·>=·)) N0 (s:Multiset ℕ) hle
theorem S1o (df mf dg mg w:ℕ)
  (ir:Fin dg ->ℕ) (jr:Fin df ->ℕ)
  (hi:∀ r,ir r<=df) (hj:∀ r',jr r'<=dg)
  (ACa:(∑ r:Fin dg,ir r)+(∑ r':Fin df,jr r')=df*dg):
  uk7 df mf dg mg w<=
   (∑ r:Fin dg,(mf-w*ir r))+(∑ r':Fin df,(mg-w*jr r')):=by
 by_cases hdf:df=0
 .subst hdf
  simp only[uk7,↓reduceIte,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  have hi0:∀ r:Fin dg,ir r=0:=fun r=>Nat.eq_zero_of_le_zero (hi r)
  simp[hi0]
 by_cases hdg:dg=0
 .subst hdg
  simp only[uk7,hdf,↓reduceIte,Finset.univ_eq_empty,Finset.sum_empty,zero_add]
  have hj0:∀ r':Fin df,jr r'=0:=fun r'=>Nat.eq_zero_of_le_zero (hj r')
  simp[hj0]
 unfold uk7
 simp only[hdf,hdg,↓reduceIte]
 have Pe:(∑ r:Fin dg,(mf-w*ir r))+
   (∑ r:Fin dg,∑ u∈Finset.range (ir r),Ba3 mf w u)=dg*mf:=by
  rw[<-Finset.sum_add_distrib]
  simp_rw[Mrb]
  simp
 have Pn:(∑ r':Fin df,(mg-w*jr r'))+
   (∑ r':Fin df,∑ v∈Finset.range (jr r'),Ba3 mg w v)=df*mg:=by
  rw[<-Finset.sum_add_distrib]
  simp_rw[Mrb]
  simp
 let sF:List ℕ:=(List.range df).flatMap fun u=>
  List.replicate ((Finset.univ.filter fun r:Fin dg=>u< ir r).card) (Ba3 mf w u)
 let sG:List ℕ:=(List.range dg).flatMap fun v=>
  List.replicate ((Finset.univ.filter fun r':Fin df=>v<jr r').card) (Ba3 mg w v)
 let gF:List ℕ:=(List.range df).flatMap fun u=>List.replicate dg (Ba3 mf w u)
 let gG:List ℕ:=(List.range dg).flatMap fun v=>List.replicate df (Ba3 mg w v)
 have Nr:sF.Sublist gF:=Lx fun u _=>
  (List.replicate_sublist_replicate _).mpr (by
   have:=Finset.card_le_univ (Finset.univ.filter fun r:Fin dg=>u< ir r)
   simpa using this)
 have Nt:sG.Sublist gG:=Lx fun v _=>
  (List.replicate_sublist_replicate _).mpr (by
   have:=Finset.card_le_univ (Finset.univ.filter fun r':Fin df=>v<jr r')
   simpa using this)
 have AQ2:(sF++sG).Sublist (gF++gG):=Nr.append Nt
 have NL:sF.length=∑ r:Fin dg,ir r:=by
  have h1:sF.length=∑ u∈Finset.range df,(Finset.univ.filter fun r:Fin dg=>u< ir r).card:=by
   simp only[sF,List.length_flatMap,List.length_replicate]
   exact K7 df _
  rw[h1]
  simp_rw[Finset.card_filter]
  rw[Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  have:(∑ u∈Finset.range df,if u< ir r then 1 else 0)=(Finset.range (ir r)).card:=by
   rw[<-Finset.card_filter]
   congr 1
   ext u
   simp only[Finset.mem_filter,Finset.mem_range]
   constructor
   .intro h;exact h.2
   .intro h;exact ⟨lt_of_lt_of_le h (hi r),h⟩
  rw[this,Finset.card_range]
 have Nn:sG.length=∑ r':Fin df,jr r':=by
  have h1:sG.length=∑ v∈Finset.range dg,(Finset.univ.filter fun r':Fin df=>v<jr r').card:=by
   simp only[sG,List.length_flatMap,List.length_replicate]
   exact K7 dg _
  rw[h1]
  simp_rw[Finset.card_filter]
  rw[Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r' _
  have:(∑ v∈Finset.range dg,if v<jr r' then 1 else 0)=(Finset.range (jr r')).card:=by
   rw[<-Finset.card_filter]
   congr 1
   ext v
   simp only[Finset.mem_filter,Finset.mem_range]
   constructor
   .intro h;exact h.2
   .intro h;exact ⟨lt_of_lt_of_le h (hj r'),h⟩
  rw[this,Finset.card_range]
 have Lde:sF.sum=∑ r:Fin dg,∑ u∈Finset.range (ir r),Ba3 mf w u:=by
  have h1:sF.sum=∑ u∈Finset.range df,
    (Finset.univ.filter fun r:Fin dg=>u< ir r).card*Ba3 mf w u:=by
   rw[show sF.sum=((List.range df).map fun u=>
      (List.replicate ((Finset.univ.filter fun r:Fin dg=>u< ir r).card) (Ba3 mf w u)).sum).sum from
     M5 _ _]
   simp only[List.sum_replicate,smul_eq_mul]
   exact K7 df _
  rw[h1]
  have h2:∀ u,(Finset.univ.filter fun r:Fin dg=>u< ir r).card*Ba3 mf w u=
    ∑ r:Fin dg,if u< ir r then Ba3 mf w u else 0:=by
   intro u
   rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul]
  simp_rw[h2]
  rw[Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw[<-Finset.sum_filter]
  congr 1
  ext u
  simp only[Finset.mem_filter,Finset.mem_range]
  exact ⟨fun h=>h.2,fun h=>⟨lt_of_lt_of_le h (hi r),h⟩⟩
 have Ldf:sG.sum=∑ r':Fin df,∑ v∈Finset.range (jr r'),Ba3 mg w v:=by
  have h1:sG.sum=∑ v∈Finset.range dg,
    (Finset.univ.filter fun r':Fin df=>v<jr r').card*Ba3 mg w v:=by
   rw[show sG.sum=((List.range dg).map fun v=>
      (List.replicate ((Finset.univ.filter fun r':Fin df=>v<jr r').card) (Ba3 mg w v)).sum).sum from
     M5 _ _]
   simp only[List.sum_replicate,smul_eq_mul]
   exact K7 dg _
  rw[h1]
  have h2:∀ v,(Finset.univ.filter fun r':Fin df=>v<jr r').card*Ba3 mg w v=
    ∑ r':Fin df,if v<jr r' then Ba3 mg w v else 0:=by
   intro v
   rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul]
  simp_rw[h2]
  rw[Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r' _
  rw[<-Finset.sum_filter]
  congr 1
  ext v
  simp only[Finset.mem_filter,Finset.mem_range]
  exact ⟨fun h=>h.2,fun h=>⟨lt_of_lt_of_le h (hj r'),h⟩⟩
 have hbound:=M55 AQ2
 rw[List.length_append,NL,Nn,ACa,List.sum_append,Lde,Ldf] at hbound
 change (∑ r:Fin dg,∑ u∈Finset.range (ir r),Ba3 mf w u)+
   (∑ r':Fin df,∑ v∈Finset.range (jr r'),Ba3 mg w v)<=
   ((u3n df mf dg mg w).take (df*dg)).sum at hbound
 omega
theorem IDD {R:Type*} [CommRing R] (t:R)
  (f g:R[X]) (df mf dg mg w:ℕ)
  (P6:f.natDegree<=df) (hgd:g.natDegree<=dg)
  (hf:∀ i,t ^ (mf-w*i)∣f.coeff i)
  (hg:∀ j,t ^ (mg-w*j)∣g.coeff j):
  t ^ uk7 df mf dg mg w∣Polynomial.resultant f g df dg:=by
 classical
 rw[Polynomial.resultant,Matrix.det_apply]
 apply Finset.dvd_sum
 intro σ _
 rw[Units.smul_def,zsmul_eq_mul]
 apply dvd_mul_of_dvd_right
 by_cases hzero:∃ j:Fin (df+dg),Polynomial.sylvester f g df dg (σ j) j=0
 .obtain ⟨j,hj⟩:=hzero
  have h0:(∏ i:Fin (df+dg),Polynomial.sylvester f g df dg (σ i) i)=0:=
   Finset.prod_eq_zero (Finset.mem_univ j) hj
  rw[h0]
  exact dvd_zero _
 .push Not at hzero
  let jr:Fin df ->ℕ:=fun r'=>(σ (Fin.castAdd dg r')).val-r'.val
  let ir:Fin dg ->ℕ:=fun r=>(σ (Fin.natAdd df r)).val-r.val
  have BTk:
   (∀ r':Fin df,r'.val<=(σ (Fin.castAdd dg r')).val/\
    (σ (Fin.castAdd dg r')).val<=r'.val+dg/\
    Polynomial.sylvester f g df dg (σ (Fin.castAdd dg r')) (Fin.castAdd dg r')=g.coeff (jr r'))/\
   (∀ r:Fin dg,r.val<=(σ (Fin.natAdd df r)).val/\
    (σ (Fin.natAdd df r)).val<=r.val+df/\
    Polynomial.sylvester f g df dg (σ (Fin.natAdd df r)) (Fin.natAdd df r)=f.coeff (ir r)):=by
   constructor
   .intro r'
    have UA:=hzero (Fin.castAdd dg r')
    simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_left,Set.mem_Icc] at UA ⊢
    split_ifs at UA ⊢ with hc
    .exact ⟨hc.1,hc.2,rfl⟩
    .exact absurd rfl UA
   .intro r
    have UA:=hzero (Fin.natAdd df r)
    simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_right,Set.mem_Icc] at UA ⊢
    split_ifs at UA ⊢ with hc
    .exact ⟨hc.1,hc.2,rfl⟩
    .exact absurd rfl UA
  have hi:∀ r,ir r<=df:=fun r=>by
   have h1:=(BTk.2 r).1;have h2:=(BTk.2 r).2.1;dsimp[ir];omega
  have hj:∀ r',jr r'<=dg:=fun r'=>by
   have h1:=(BTk.1 r').1;have h2:=(BTk.1 r').2.1;dsimp[jr];omega
  have ACa:(∑ r:Fin dg,ir r)+(∑ r':Fin df,jr r')=df*dg:=by
   have LIm:∑ k:Fin (df+dg),(σ k).val=∑ k:Fin (df+dg),k.val:=
    Equiv.sum_comp σ (fun k:Fin (df+dg)=>k.val)
   have LIo:∑ k:Fin (df+dg),(σ k).val=
     (∑ r':Fin df,(σ (Fin.castAdd dg r')).val)+
     (∑ r:Fin dg,(σ (Fin.natAdd df r)).val):=Fin.sum_univ_add _
   have LIn:∑ k:Fin (df+dg),k.val=
     (∑ r':Fin df,r'.val)+(∑ r:Fin dg,(df+r.val)):=by
    rw[Fin.sum_univ_add];rfl
   have hG:(∑ r':Fin df,jr r')+(∑ r':Fin df,r'.val)=
     ∑ r':Fin df,(σ (Fin.castAdd dg r')).val:=by
    rw[<-Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro r' _
    have h1:=(BTk.1 r').1;dsimp[jr];omega
   have hF:(∑ r:Fin dg,ir r)+(∑ r:Fin dg,r.val)=
     ∑ r:Fin dg,(σ (Fin.natAdd df r)).val:=by
    rw[<-Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro r _
    have h1:=(BTk.2 r).1;dsimp[ir];omega
   have LRk:∑ r:Fin dg,(df+r.val)=dg*df+∑ r:Fin dg,r.val:=by
    rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
   have Bhj:dg*df=df*dg:=mul_comm dg df
   omega
  have Dzo:t ^ ((∑ r:Fin dg,(mf-w*ir r))+(∑ r':Fin df,(mg-w*jr r')))∣
    ∏ j:Fin (df+dg),Polynomial.sylvester f g df dg (σ j) j:=by
   rw[Fin.prod_univ_add,add_comm,pow_add,<-Finset.prod_pow_eq_pow_sum,<-Finset.prod_pow_eq_pow_sum]
   apply mul_dvd_mul
   .apply Finset.prod_dvd_prod_of_dvd
    intro r' _
    simpa [(BTk.1 r').2.2] using hg (jr r')
   .apply Finset.prod_dvd_prod_of_dvd
    intro r _
    simpa [(BTk.2 r).2.2] using hf (ir r)
  exact (pow_dvd_pow t (S1o df mf dg mg w ir jr hi hj ACa)).trans Dzo
theorem SAC {R:Type*} [CommRing R] (t:R)
  (f g:R[X]) (df mf dg mg:ℕ)
  (P6:f.natDegree<=df) (hgd:g.natDegree<=dg)
  (hf:∀ i,t ^ (mf-i)∣f.coeff i)
  (hg:∀ j,t ^ (mg-j)∣g.coeff j):
  t ^ ug0 df mf dg mg∣Polynomial.resultant f g df dg:=by
 classical
 rw[Polynomial.resultant,Matrix.det_apply]
 apply Finset.dvd_sum
 intro σ _
 rw[Units.smul_def,zsmul_eq_mul]
 apply dvd_mul_of_dvd_right
 by_cases hzero:∃ j:Fin (df+dg),Polynomial.sylvester f g df dg (σ j) j=0
 .obtain ⟨j,hj⟩:=hzero
  have h0:(∏ i:Fin (df+dg),Polynomial.sylvester f g df dg (σ i) i)=0:=
   Finset.prod_eq_zero (Finset.mem_univ j) hj
  rw[h0]
  exact dvd_zero _
 .push Not at hzero
  let jr:Fin df ->ℕ:=fun r'=>(σ (Fin.castAdd dg r')).val-r'.val
  let ir:Fin dg ->ℕ:=fun r=>(σ (Fin.natAdd df r)).val-r.val
  have BTk:
   (∀ r':Fin df,r'.val<=(σ (Fin.castAdd dg r')).val/\
    (σ (Fin.castAdd dg r')).val<=r'.val+dg/\
    Polynomial.sylvester f g df dg (σ (Fin.castAdd dg r')) (Fin.castAdd dg r')=g.coeff (jr r'))/\
   (∀ r:Fin dg,r.val<=(σ (Fin.natAdd df r)).val/\
    (σ (Fin.natAdd df r)).val<=r.val+df/\
    Polynomial.sylvester f g df dg (σ (Fin.natAdd df r)) (Fin.natAdd df r)=f.coeff (ir r)):=by
   constructor
   .intro r'
    have UA:=hzero (Fin.castAdd dg r')
    simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_left,Set.mem_Icc] at UA ⊢
    split_ifs at UA ⊢ with hc
    .exact ⟨hc.1,hc.2,rfl⟩
    .exact absurd rfl UA
   .intro r
    have UA:=hzero (Fin.natAdd df r)
    simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_right,Set.mem_Icc] at UA ⊢
    split_ifs at UA ⊢ with hc
    .exact ⟨hc.1,hc.2,rfl⟩
    .exact absurd rfl UA
  have ACa:(∑ r:Fin dg,ir r)+(∑ r':Fin df,jr r')=df*dg:=by
   have LIm:∑ k:Fin (df+dg),(σ k).val=∑ k:Fin (df+dg),k.val:=
    Equiv.sum_comp σ (fun k:Fin (df+dg)=>k.val)
   have LIo:∑ k:Fin (df+dg),(σ k).val=
     (∑ r':Fin df,(σ (Fin.castAdd dg r')).val)+
     (∑ r:Fin dg,(σ (Fin.natAdd df r)).val):=Fin.sum_univ_add _
   have LIn:∑ k:Fin (df+dg),k.val=
     (∑ r':Fin df,r'.val)+(∑ r:Fin dg,(df+r.val)):=by
    rw[Fin.sum_univ_add];rfl
   have hG:(∑ r':Fin df,jr r')+(∑ r':Fin df,r'.val)=
     ∑ r':Fin df,(σ (Fin.castAdd dg r')).val:=by
    rw[<-Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro r' _
    have h1:=(BTk.1 r').1;dsimp[jr];omega
   have hF:(∑ r:Fin dg,ir r)+(∑ r:Fin dg,r.val)=
     ∑ r:Fin dg,(σ (Fin.natAdd df r)).val:=by
    rw[<-Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro r _
    have h1:=(BTk.2 r).1;dsimp[ir];omega
   have LRk:∑ r:Fin dg,(df+r.val)=dg*df+∑ r:Fin dg,r.val:=by
    rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
   have Bhj:dg*df=df*dg:=mul_comm dg df
   omega
  have Dzo:t ^ ((∑ r:Fin dg,(mf-ir r))+(∑ r':Fin df,(mg-jr r')))∣
    ∏ j:Fin (df+dg),Polynomial.sylvester f g df dg (σ j) j:=by
   rw[Fin.prod_univ_add,add_comm,pow_add,<-Finset.prod_pow_eq_pow_sum,<-Finset.prod_pow_eq_pow_sum]
   apply mul_dvd_mul
   .apply Finset.prod_dvd_prod_of_dvd;intro r' _
    simpa [(BTk.1 r').2.2] using hg (jr r')
   .apply Finset.prod_dvd_prod_of_dvd;intro r _
    simpa [(BTk.2 r).2.2] using hf (ir r)
  have DSz:ug0 df mf dg mg<=(∑ r:Fin dg,(mf-ir r))+(∑ r':Fin df,(mg-jr r')):=by
   by_cases hdf:df=0
   .subst hdf;simp only[ug0,↓reduceIte,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    have hi0:∀ r:Fin dg,ir r=0:=fun r=>by
     have h1:=(BTk.2 r).1;have h2:=(BTk.2 r).2.1;dsimp[ir];omega
    simp[hi0]
   by_cases hdg:dg=0
   .subst hdg;simp only[ug0,hdf,↓reduceIte,Finset.univ_eq_empty,Finset.sum_empty,zero_add]
    have hj0:∀ r':Fin df,jr r'=0:=fun r'=>by
     have h1:=(BTk.1 r').1
     have h2:=(BTk.1 r').2.1
     change (σ (Fin.castAdd 0 r')).val-r'.val=0
     omega
    simp[hj0]
   unfold ug0;simp only[hdf,hdg,↓reduceIte]
   have K6:((∑ r:Fin dg,(mf-ir r))+(∑ r':Fin df,(mg-jr r')):ℤ)=
     (dg*mf+df*mg-df*dg:ℤ)+
     ((∑ r:Fin dg,(ir r-mf))+(∑ r':Fin df,(jr r' -mg)):ℤ):=by
    have hF:(∑ r:Fin dg,((mf-ir r:ℕ):ℤ))-(∑ r:Fin dg,((ir r-mf:ℕ):ℤ))=
      (dg:ℤ)*mf -∑ r:Fin dg,(ir r:ℤ):=by
     rw[<-Finset.sum_sub_distrib]
     have:∀ r:Fin dg,((mf-ir r:ℕ):ℤ)-((ir r-mf:ℕ):ℤ)=(mf:ℤ)-ir r:=fun r=>by omega
     simp_rw[this,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hG:(∑ r':Fin df,((mg-jr r':ℕ):ℤ))-(∑ r':Fin df,((jr r' -mg:ℕ):ℤ))=
      (df:ℤ)*mg -∑ r':Fin df,(jr r':ℤ):=by
     rw[<-Finset.sum_sub_distrib]
     have:∀ r':Fin df,((mg-jr r':ℕ):ℤ)-((jr r' -mg:ℕ):ℤ)=(mg:ℤ)-jr r':=fun r'=>by omega
     simp_rw[this,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have EZx:(∑ r:Fin dg,(ir r:ℤ))+(∑ r':Fin df,(jr r':ℤ))=(df:ℤ)*dg:=by
     exact_mod_cast ACa
    push_cast at hF hG ⊢;linarith only[hF,hG,EZx]
   by_cases BVC:mf<df/\mg<dg
   .rcases BVC with ⟨hmf,hmg⟩
    let a:=df-mf
    let b:=dg-mg
    let AMS:=Finset.univ.filter fun r':Fin df=>mf+mg<=(σ (Fin.castAdd dg r')).val
    let K2:=Finset.univ.filter fun r:Fin dg=>mf+mg<=(σ (Fin.natAdd df r)).val
    let Top:=Finset.univ.filter fun i:Fin (df+dg)=>mf+mg<=i.val
    have MM:Top.card=a+b:=by
     have:Top=(Finset.Ico (mf+mg) (df+dg)).attach.image (fun x=>⟨x.1,(Finset.mem_Ico.mp x.2).2⟩):=by
      ext i;simp only[Top,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image,
       Finset.mem_attach,true_and,Subtype.exists,Finset.mem_Ico]
      constructor
      .intro h;exact ⟨i.val,⟨h,i.isLt⟩,rfl⟩
      .rintro ⟨v,⟨hv,_⟩,rfl⟩;exact hv
     rw[this,Finset.card_image_of_injective _ (fun x y h=>Subtype.ext (congrArg Fin.val h)),
      Finset.card_attach,Nat.card_Ico];omega
    have K9:2*(∑ i∈Top,i.val)=(a+b)*(2*(mf+mg)+(a+b)-1):=by
     have I8C:∑ i∈Top,i.val=∑ t∈Finset.range (a+b),(mf+mg+t):=by
      refine Finset.sum_bij (fun i _=>i.val-(mf+mg)) ?_ ?_ ?_ ?_
      .intro i hi;rw[Finset.mem_range];have h1:=(Finset.mem_filter.mp hi).2;dsimp only[a,b];omega
      .intro i1 hi1 i2 hi2 h;apply Fin.ext
       have h1:=(Finset.mem_filter.mp hi1).2;have h2:=(Finset.mem_filter.mp hi2).2;omega
      .intro t ht;rw[Finset.mem_range] at ht
       refine ⟨⟨mf+mg+t,by dsimp only[a,b] at ht;omega⟩,?_,by simp⟩
       exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp⟩
      .intro i hi;have h1:=(Finset.mem_filter.mp hi).2;omega
     rw[I8C,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,smul_eq_mul]
     have A5C:2*∑ t∈Finset.range (a+b),t=(a+b)*(a+b-1):=by
      have:=Finset.sum_range_id_mul_two (a+b);linarith only[this]
     have h1:1<=a+b:=by dsimp only[a,b];omega
     have h2:1<=2*(mf+mg)+(a+b):=by omega
     zify [h1,h2] at A5C ⊢
     nlinarith only[A5C]
    let Pre:=Finset.univ.filter fun j:Fin (df+dg)=>mf+mg<=(σ j).val
    have Ls:Pre=AMS.image (Fin.castAdd dg) ∪ K2.image (Fin.natAdd df):=by
     ext j;induction j using Fin.addCases with
     | left r'=>
       simp only[Pre,AMS,K2,Finset.mem_union,Finset.mem_image,Finset.mem_filter,
        Finset.mem_univ,true_and]
       constructor
       .intro h;left;exact ⟨r',h,rfl⟩
       .rintro (⟨r'',hr'',heq⟩ | ⟨r,_,heq⟩)
        .have:r''=r':=Fin.castAdd_injective df dg heq;subst this;exact hr''
        .exfalso;have:=congrArg Fin.val heq;simp at this;omega
     | right r=>
       simp only[Pre,AMS,K2,Finset.mem_union,Finset.mem_image,Finset.mem_filter,
        Finset.mem_univ,true_and]
       constructor
       .intro h;right;exact ⟨r,h,rfl⟩
       .rintro (⟨r',_,heq⟩ | ⟨r'',hr'',heq⟩)
        .exfalso;have:=congrArg Fin.val heq;simp at this;omega
        .have:r''=r:=Fin.natAdd_injective dg df heq;subst this;exact hr''
    have Ln:Disjoint (AMS.image (Fin.castAdd dg)) (K2.image (Fin.natAdd df)):=by
     rw[Finset.disjoint_left];intro j h1 h2
     rcases Finset.mem_image.mp h1 with ⟨r',_,rfl⟩
     rcases Finset.mem_image.mp h2 with ⟨r,_,heq⟩
     have:=congrArg Fin.val heq;simp at this;omega
    have M9:Pre.card=AMS.card+K2.card:=by
     rw[Ls,Finset.card_union_of_disjoint Ln,
      Finset.card_image_of_injective _ (Fin.castAdd_injective df dg),
      Finset.card_image_of_injective _ (Fin.natAdd_injective dg df)]
    have Lo:Pre.image σ=Top:=by
     ext i;simp only[Pre,Top,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
     constructor
     .rintro ⟨j,hj,rfl⟩;exact hj
     .intro hi;exact ⟨σ.symm i,by simpa using hi,by simp⟩
    have hkl:AMS.card+K2.card=a+b:=by
     rw[<-M9,<-Finset.card_image_of_injective Pre σ.injective,Lo,MM]
    have N1:(∑ r'∈AMS,(σ (Fin.castAdd dg r')).val)+
      (∑ r∈K2,(σ (Fin.natAdd df r)).val)=∑ i∈Top,i.val:=by
     rw[<-Lo,Finset.sum_image (fun _ _ _ _ h=>σ.injective h),Ls,
      Finset.sum_union Ln,
      Finset.sum_image (fun _ _ _ _ h=>Fin.castAdd_injective df dg h),
      Finset.sum_image (fun _ _ _ _ h=>Fin.natAdd_injective dg df h)]
    have Lg:∀ (n:ℕ) (S:Finset (Fin n)),
      2*(∑ x∈S,x.val)+S.card*(S.card+1)<=2*S.card*n:=by
     intro n S
     have Hr8:∑ t∈Finset.range S.card,t<=∑ x∈S,(n-1-x.val):=by
      have hT:(S.image (fun x:Fin n=>n-1-x.val)).card=S.card:=
       Finset.card_image_of_injective _ (fun x y h=>Fin.ext (by omega))
      have Lq:∑ y∈S.image (fun x:Fin n=>n-1-x.val),y=∑ x∈S,(n-1-x.val):=
       Finset.sum_image (fun x _ y _ h=>Fin.ext (by omega))
      rw[<-Lq]
      generalize hU:S.image (fun x:Fin n=>n-1-x.val)=U
      rw[hU] at hT;rw[<-hT]
      clear hT Lq hU S n
      induction U using Finset.strongInduction with
      | H U ih=>
        by_cases hU0:U=∅
        .subst hU0;simp
        .have UA:U.Nonempty:=Finset.nonempty_iff_ne_empty.mpr hU0
         let m:=U.max' UA
         have hm:m∈U:=Finset.max'_mem U UA
         let U':=U.erase m
         have AQ2:U' ⊂ U:=Finset.erase_ssubset hm
         have AeP:U.card=U'.card+1:=(Finset.card_erase_add_one hm).symm
         have hge:U'.card<=m:=by
          have M8:U' ⊆ Finset.range m:=by
           intro x hx
           rw[Finset.mem_range]
           have P7:x∈U:=Finset.mem_of_mem_erase hx
           have COk:x≠m:=(Finset.mem_erase.mp hx).1
           exact lt_of_le_of_ne (Finset.le_max' U x P7) COk
          exact (Finset.card_le_card M8).trans (by simp)
         rw[AeP,Finset.sum_range_succ,<-Finset.add_sum_erase U (fun y=>y) hm]
         have:=ih U' AQ2
         dsimp only[U',m] at this hge ⊢;omega
     have A5C:2*∑ t∈Finset.range S.card,t=S.card*(S.card-1):=by
      have:=Finset.sum_range_id_mul_two S.card;linarith only[this]
     have AyQ:(∑ x∈S,x.val)+(∑ x∈S,(n-1-x.val))=S.card*(n-1):=by
      rw[<-Finset.sum_add_distrib]
      have:∀ x∈S,x.val+(n-1-x.val)=n-1:=fun x _=>by omega
      rw[Finset.sum_congr rfl this,Finset.sum_const,smul_eq_mul]
     by_cases hS0:S.card=0
     .have P5:S=∅:=Finset.card_eq_zero.mp hS0;subst P5;simp
     .have TI:1<=n:=by
       obtain ⟨x,_⟩:=Finset.card_pos.mp (Nat.pos_of_ne_zero hS0)
       have hx:=x.isLt;omega
      zify [TI,show 1<=S.card by omega] at Hr8 A5C AyQ ⊢
      nlinarith only[Hr8,A5C,AyQ]
    have MP:=Lg df AMS
    have MT:=Lg dg K2
    have N5:(∑ r∈K2,((ir r:ℤ)-mf))+(∑ r'∈AMS,((jr r':ℤ)-mg))<=
      ((∑ r:Fin dg,(ir r-mf))+(∑ r':Fin df,(jr r' -mg)):ℤ):=by
     have h1:∑ r∈K2,((ir r:ℤ)-mf)<=∑ r:Fin dg,((ir r-mf:ℕ):ℤ):=by
      refine (Finset.sum_le_sum fun r _=>(by omega:((ir r:ℤ)-mf)<=((ir r-mf:ℕ):ℤ))).trans ?_
      exact Finset.sum_le_univ_sum_of_nonneg fun r=>Nat.cast_nonneg _
     have h2:∑ r'∈AMS,((jr r':ℤ)-mg)<=∑ r':Fin df,((jr r' -mg:ℕ):ℤ):=by
      refine (Finset.sum_le_sum fun r' _=>(by omega:((jr r':ℤ)-mg)<=((jr r' -mg:ℕ):ℤ))).trans ?_
      exact Finset.sum_le_univ_sum_of_nonneg fun r'=>Nat.cast_nonneg _
     push_cast;linarith only[h1,h2]
    have Mc:(∑ r∈K2,((ir r:ℤ)-mf))+(∑ r'∈AMS,((jr r':ℤ)-mg))=
      (∑ i∈Top,(i.val:ℤ))-(∑ r∈K2,(r.val:ℤ))-(∑ r'∈AMS,(r'.val:ℤ)) -
      (K2.card:ℤ)*mf-(AMS.card:ℤ)*mg:=by
     have h1:∑ r∈K2,((ir r:ℤ)-mf)=
       (∑ r∈K2,((σ (Fin.natAdd df r)).val:ℤ))-(∑ r∈K2,(r.val:ℤ))-(K2.card:ℤ)*mf:=by
      have:∀ r∈K2,((ir r:ℤ)-mf)=((σ (Fin.natAdd df r)).val:ℤ)-r.val-mf:=fun r _=>by
       have h1:=(BTk.2 r).1;dsimp[ir];omega
      rw[Finset.sum_congr rfl this,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
       Finset.sum_const,nsmul_eq_mul]
     have h2:∑ r'∈AMS,((jr r':ℤ)-mg)=
       (∑ r'∈AMS,((σ (Fin.castAdd dg r')).val:ℤ))-(∑ r'∈AMS,(r'.val:ℤ))-(AMS.card:ℤ)*mg:=by
      have:∀ r'∈AMS,((jr r':ℤ)-mg)=((σ (Fin.castAdd dg r')).val:ℤ)-r'.val-mg:=fun r' _=>by
       have h1:=(BTk.1 r').1;dsimp[jr];omega
      rw[Finset.sum_congr rfl this,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
       Finset.sum_const,nsmul_eq_mul]
     have EZx:(∑ r'∈AMS,((σ (Fin.castAdd dg r')).val:ℤ))+
       (∑ r∈K2,((σ (Fin.natAdd df r)).val:ℤ))=∑ i∈Top,(i.val:ℤ):=by
      exact_mod_cast N1
     linarith only[h1,h2,EZx]
    have Kj:(a:ℤ)*b<=((∑ r:Fin dg,(ir r-mf))+(∑ r':Fin df,(jr r' -mg)):ℤ):=by
     have hsq:(0:ℤ)<=((AMS.card:ℤ)-a) ^ 2:=sq_nonneg _
     have Nz:2*(∑ i∈Top,(i.val:ℤ))=((a:ℤ)+b)*(2*((mf:ℤ)+mg)+((a:ℤ)+b)-1):=by
      have h2:1<=2*(mf+mg)+(a+b):=by dsimp only[a,b];omega
      zify [h2] at K9
      push_cast at K9 ⊢
      exact K9
     have O2:2*(∑ r'∈AMS,(r'.val:ℤ))+(AMS.card:ℤ)*((AMS.card:ℤ)+1)<=2*(AMS.card:ℤ)*df:=by
      exact_mod_cast MP
     have On:2*(∑ r∈K2,(r.val:ℤ))+(K2.card:ℤ)*((K2.card:ℤ)+1)<=2*(K2.card:ℤ)*dg:=by
      exact_mod_cast MT
     have O0:(AMS.card:ℤ)+(K2.card:ℤ)=(a:ℤ)+b:=by exact_mod_cast hkl
     have LL:(df:ℤ)=mf+a:=by dsimp only[a];omega
     have LP:(dg:ℤ)=mg+b:=by dsimp only[b];omega
     nlinarith only[hsq,Nz,O2,On,O0,LL,LP,Mc,N5]
    have FGs:df*dg<=dg*mf+df*mg+a*b:=by
     have PL:mf<=df:=le_of_lt hmf
     have PR:mg<=dg:=le_of_lt hmg
     have LL:(df:ℤ)=mf+a:=by dsimp only[a];omega
     have LP:(dg:ℤ)=mg+b:=by dsimp only[b];omega
     zify
     nlinarith only[LL,LP]
    have L6:((dg*mf+df*mg+(df-mf)*(dg-mg)-df*dg:ℕ):ℤ)<=
      ((∑ r:Fin dg,(mf-ir r))+(∑ r':Fin df,(mg-jr r')):ℤ):=by
     rw[Nat.cast_sub FGs]
     push_cast at K6 Kj ⊢
     dsimp only[a,b] at Kj
     linarith only[K6,Kj]
    exact_mod_cast L6
   .have N6:(df-mf)*(dg-mg)=0:=by
     rcases not_and_or.mp BVC with h1 | h2
     .rw[Nat.sub_eq_zero_of_le (not_lt.mp h1),zero_mul]
     .rw[Nat.sub_eq_zero_of_le (not_lt.mp h2),mul_zero]
    rw[N6,add_zero]
    have hnn:(0:ℤ)<=((∑ r:Fin dg,(ir r-mf))+(∑ r':Fin df,(jr r' -mg)):ℤ):=by positivity
    by_cases AQ2:df*dg<=dg*mf+df*mg
    .have L6:((dg*mf+df*mg-df*dg:ℕ):ℤ)<=
       ((∑ r:Fin dg,(mf-ir r))+(∑ r':Fin df,(mg-jr r')):ℤ):=by
      rw[Nat.cast_sub AQ2]
      push_cast at K6 hnn ⊢
      linarith only[K6,hnn]
     exact_mod_cast L6
    .rw[Nat.sub_eq_zero_of_le (le_of_not_ge AQ2)];exact Nat.zero_le _
  exact (pow_dvd_pow t DSz).trans Dzo
end umb
namespace ucn
open Polynomial ubi ubw umb
open scoped BigOperators
section BivarOrd
variable {A:Type*} [CommRing A]
noncomputable def VZ (x0 y0:A) (f:Nd A):Nd A:=
 (f.map (Polynomial.compRingHom (C x0+X))).comp (C (C y0)+X)
def BR8 (x0 y0:A) (f:Nd A) (m:ℕ):Prop:=
 ∀ i j,i+j<m ->((VZ x0 y0 f).coeff j).coeff i=0
def upY (w m:ℕ) (P:Nd A):Prop:=
 ∀ j,X ^ (m-w*j)∣P.coeff j
lemma u6K (x0 y0:A) (f:Nd A) (m:ℕ):
  BR8 x0 y0 f m↔upY 1 m (VZ x0 y0 f):=by
 constructor
 .intro h j
  rw[X_pow_dvd_iff]
  intro i hi
  exact h i j (by omega)
 .intro h i j hij
  have hd:=(X_pow_dvd_iff).mp (h j)
  exact hd i (by omega)
lemma uwC (x0 y0:A) (f g:Nd A):
  VZ x0 y0 (f+g)=VZ x0 y0 f+VZ x0 y0 g:=by
 unfold VZ;simp[Polynomial.map_add,add_comp]
lemma ukZ (x0 y0:A) (f g:Nd A):
  VZ x0 y0 (f*g)=VZ x0 y0 f*VZ x0 y0 g:=by
 unfold VZ;simp[Polynomial.map_mul,mul_comp]
lemma B05 (x0 y0:A) (p:Polynomial A):
  VZ x0 y0 (C p)=C (p.comp (C x0+X)):=by
 unfold VZ;simp[map_C,C_comp]
lemma C6E (x0 y0:A):
  VZ x0 y0 (X:Nd A)=C (C y0)+X:=by
 unfold VZ;simp
lemma uoE (x0 y0:A) (f:Nd A) (n:ℕ):
  VZ x0 y0 (f ^ n)=(VZ x0 y0 f) ^ n:=by
 unfold VZ;simp[Polynomial.map_pow,pow_comp]
theorem G3n (x0 y0:A) (f g:Nd A) (df mf dg mg:ℕ)
  (hf:BR8 x0 y0 f mf) (hg:BR8 x0 y0 g mg)
  (L8:f.natDegree<=df) (L9:g.natDegree<=dg):
  X ^ ug0 df mf dg mg∣
   Polynomial.resultant (VZ x0 y0 f) (VZ x0 y0 g) df dg:=by
 have h1:upY 1 mf (VZ x0 y0 f):=(u6K x0 y0 f mf).mp hf
 have h2:upY 1 mg (VZ x0 y0 g):=(u6K x0 y0 g mg).mp hg
 have CRu:(VZ x0 y0 f).natDegree<=df:=by
  unfold VZ
  refine natDegree_comp_le.trans ?_
  have Clf:(f.map (Polynomial.compRingHom (C x0+X))).natDegree<=df:=natDegree_map_le.trans L8
  have hX:(C (C y0)+X:Nd A).natDegree<=1:=(natDegree_add_le _ _).trans (max_le (by simp) natDegree_X_le)
  nlinarith only[Clf,hX]
 have B1W:(VZ x0 y0 g).natDegree<=dg:=by
  unfold VZ
  refine natDegree_comp_le.trans ?_
  have Clf:(g.map (Polynomial.compRingHom (C x0+X))).natDegree<=dg:=natDegree_map_le.trans L9
  have hX:(C (C y0)+X:Nd A).natDegree<=1:=(natDegree_add_le _ _).trans (max_le (by simp) natDegree_X_le)
  nlinarith only[Clf,hX]
 exact SAC (X:Polynomial A) (VZ x0 y0 f) (VZ x0 y0 g)
  df mf dg mg CRu B1W (fun i=>by simpa using h1 i) (fun j=>by simpa using h2 j)
lemma u8a (x0 y0:A) (f g:Nd A) (df dg:ℕ)
  (L8:f.natDegree<=df) (L9:g.natDegree<=dg):
  Polynomial.resultant (VZ x0 y0 f) (VZ x0 y0 g) df dg=
   (Polynomial.resultant f g df dg).comp (C x0+X):=by
 unfold VZ
 let φ:Polynomial A→+*Polynomial A:=Polynomial.compRingHom (C x0+X)
 have Clf:Polynomial.resultant (f.map φ) (g.map φ) df dg=
   φ (Polynomial.resultant f g df dg):=Polynomial.resultant_map_map f g df dg φ
 have N7:∀ (p q:Nd A) (c:Polynomial A),
   p.natDegree<=df ->q.natDegree<=dg ->
   Polynomial.resultant (p.comp (C c+X)) (q.comp (C c+X)) df dg=
    Polynomial.resultant p q df dg:=by
  intro p q c hp hq
  let M (k:ℕ):Matrix (Fin k) (Fin k) (Polynomial A):=
   Matrix.of fun i j=>
    if i.val<=j.val then ((Nat.choose j.val i.val:ℕ):Polynomial A)*c ^ (j.val-i.val)
    else 0
  have LC:∀ k,(M k).det=1:=by
   intro k
   have A5C:(M k).BlockTriangular id:=by
    intro i j hij;dsimp[M];rw[if_neg (by change j.val< i.val at hij;omega)]
   rw[Matrix.det_of_upperTriangular A5C]
   apply Finset.prod_eq_one;intro i _
   dsimp[M];simp[Nat.choose_self]
  have K3:∀ (k:ℕ) (h:Nd A),(∀ d≥k,h.coeff d=0) ->
    ∀ i:Fin k,(h.comp (C c+X)).coeff i.val=∑ j:Fin k,M k i j*h.coeff j.val:=by
   intro k h hh i
   have ACa:h=∑ j:Fin k,monomial j.val (h.coeff j.val):=by
    apply Polynomial.ext;intro d;rw[udi]
    by_cases hd:d<k
    .rw[Finset.sum_eq_single ⟨d,hd⟩]
     .simp[coeff_monomial]
     .intro j _ UA;have:j.val≠d:=fun he=>UA (Fin.ext he);simp[coeff_monomial,this]
     .intro hnot;exact absurd (Finset.mem_univ _) hnot
    .rw[hh d (by omega)]
     symm;apply Finset.sum_eq_zero;intro j _
     have:j.val≠d:=by have:=j.isLt;omega
     simp[coeff_monomial,this]
   conv_lhs=>rw[ACa]
   rw[sum_comp,udi]
   apply Finset.sum_congr rfl;intro j _
   rw[monomial_comp,coeff_C_mul,mul_comm]
   congr 1
   rw[add_comm,add_pow,udi]
   dsimp[M]
   by_cases hij:i.val<=j.val
   .rw[if_pos hij,Finset.sum_eq_single i.val]
    .rw[show X ^ i.val*C c ^ (j.val-i.val)*(Nat.choose j.val i.val:Nd A)=
       C (((Nat.choose j.val i.val:ℕ):Polynomial A)*c ^ (j.val-i.val))*X ^ i.val by
      rw[<-C_pow,<-C_eq_natCast,map_mul];ring]
     rw[coeff_C_mul_X_pow,if_pos rfl]
    .intro l _ UA
     rw[show X ^ l*C c ^ (j.val-l)*(Nat.choose j.val l:Nd A)=
       C (((Nat.choose j.val l:ℕ):Polynomial A)*c ^ (j.val-l))*X ^ l by
      rw[<-C_pow,<-C_eq_natCast,map_mul];ring]
     rw[coeff_C_mul_X_pow,if_neg UA.symm]
    .intro hnot;exact absurd (Finset.mem_range.mpr (by omega)) hnot
   .rw[if_neg hij]
    apply Finset.sum_eq_zero;intro l hl
    have UA:l≠i.val:=by have:=Finset.mem_range.mp hl;omega
    rw[show X ^ l*C c ^ (j.val-l)*(Nat.choose j.val l:Nd A)=
      C (((Nat.choose j.val l:ℕ):Polynomial A)*c ^ (j.val-l))*X ^ l by
     rw[<-C_pow,<-C_eq_natCast,map_mul];ring]
    rw[coeff_C_mul_X_pow,if_neg UA.symm]
  let B:Matrix (Fin (df+dg)) (Fin (df+dg)) (Polynomial A):=
   (Matrix.fromBlocks (M df) 0 0 (M dg)).reindex finSumFinEquiv finSumFinEquiv
  have N9:B.det=1:=by
   change ((Matrix.fromBlocks (M df) 0 0 (M dg)).reindex finSumFinEquiv finSumFinEquiv).det=1
   rw[Matrix.det_reindex_self,Matrix.det_fromBlocks_zero₂₁,LC,LC,mul_one]
  have Mo:M (df+dg)*Polynomial.sylvester p q df dg=
    Polynomial.sylvester (p.comp (C c+X)) (q.comp (C c+X)) df dg*B:=by
   apply Matrix.ext;intro i j
   have N4:∀ (r':Fin df) (k:Fin (df+dg)),
     Polynomial.sylvester p q df dg k (Fin.castAdd dg r')=(X ^ r'.val*q).coeff k.val:=by
    intro r' k
    simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_left,Set.mem_Icc,coeff_X_pow_mul']
    split_ifs with h1 h2
    .rfl
    .exfalso;exact h2 h1.1
    .exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
    .rfl
   have N2:∀ (r:Fin dg) (k:Fin (df+dg)),
     Polynomial.sylvester p q df dg k (Fin.natAdd df r)=(X ^ r.val*p).coeff k.val:=by
    intro r k
    simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_right,Set.mem_Icc,coeff_X_pow_mul']
    split_ifs with h1 h2
    .rfl
    .exfalso;exact h2 h1.1
    .exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
    .rfl
   have P8:(p.comp (C c+X)).natDegree<=df:=by
    exact natDegree_comp_le.trans (by
     have h1:(C c+X:Nd A).natDegree<=1:=
      (natDegree_add_le _ _).trans (max_le (by simp) natDegree_X_le)
     nlinarith only[hp,h1])
   have P9:(q.comp (C c+X)).natDegree<=dg:=by
    exact natDegree_comp_le.trans (by
     have h1:(C c+X:Nd A).natDegree<=1:=
      (natDegree_add_le _ _).trans (max_le (by simp) natDegree_X_le)
     nlinarith only[hq,h1])
   have Mr:∀ (r':Fin df) (k:Fin (df+dg)),
     Polynomial.sylvester (p.comp (C c+X)) (q.comp (C c+X)) df dg k (Fin.castAdd dg r')=
      (X ^ r'.val*q.comp (C c+X)).coeff k.val:=by
    intro r' k
    simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_left,Set.mem_Icc,coeff_X_pow_mul']
    split_ifs with h1 h2
    .rfl
    .exfalso;exact h2 h1.1
    .exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
    .rfl
   have Mp:∀ (r:Fin dg) (k:Fin (df+dg)),
     Polynomial.sylvester (p.comp (C c+X)) (q.comp (C c+X)) df dg k (Fin.natAdd df r)=
      (X ^ r.val*p.comp (C c+X)).coeff k.val:=by
    intro r k
    simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_right,Set.mem_Icc,coeff_X_pow_mul']
    split_ifs with h1 h2
    .rfl
    .exfalso;exact h2 h1.1
    .exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
    .rfl
   induction j using Fin.addCases with
   | left r'=>
     rw[Matrix.mul_apply,Matrix.mul_apply]
     have Ed6:(∑ k:Fin (df+dg),M (df+dg) i k*Polynomial.sylvester p q df dg k (Fin.castAdd dg r'))=
       ((X ^ r'.val*q).comp (C c+X)).coeff i.val:=by
      simp_rw[N4]
      symm;apply K3
      intro d hd
      exact coeff_eq_zero_of_natDegree_lt
       ((natDegree_mul_le.trans (Nat.add_le_add (natDegree_X_pow_le r'.val) hq)).trans_lt (by have:=r'.isLt;omega))
     have C1L:(∑ k:Fin (df+dg),
       Polynomial.sylvester (p.comp (C c+X)) (q.comp (C c+X)) df dg i k*B k (Fin.castAdd dg r'))=
       ∑ l:Fin df,(X ^ l.val*q.comp (C c+X)).coeff i.val*M df l r':=by
      rw[Fin.sum_univ_add]
      have h0:(∑ l:Fin dg,Polynomial.sylvester (p.comp (C c+X)) (q.comp (C c+X)) df dg i (Fin.natAdd df l)*
        B (Fin.natAdd df l) (Fin.castAdd dg r'))=0:=by
       apply Finset.sum_eq_zero;intro l _
       simp[B,Matrix.reindex_apply,Matrix.submatrix_apply]
      rw[h0,add_zero]
      apply Finset.sum_congr rfl;intro l _
      rw[Mr]
      simp[B,Matrix.reindex_apply,Matrix.submatrix_apply]
     rw[Ed6,C1L,mul_comp,pow_comp,X_comp]
     have L7:(C c+X:Nd A) ^ r'.val=∑ l:Fin df,C (M df l r')*X ^ l.val:=by
      apply Polynomial.ext;intro d;rw[udi]
      have h:=K3 df (X ^ r'.val) (fun d' hd'=>by
       rw[coeff_X_pow];exact if_neg (by have:=r'.isLt;omega))
      by_cases hd:d<df
      .have hd':=h ⟨d,hd⟩
       rw[pow_comp,X_comp] at hd'
       rw[hd',Finset.sum_eq_single r']
       .simp only[coeff_X_pow,if_pos rfl,mul_one]
        rw[Finset.sum_eq_single ⟨d,hd⟩]
        .simp[coeff_C_mul_X_pow]
        .intro l _ UA;have:d≠l.val:=fun he=>UA (Fin.ext he.symm)
         simp[coeff_C_mul_X_pow,this]
        .intro hnot;exact absurd (Finset.mem_univ _) hnot
       .intro j _ UA;have:j.val≠r'.val:=fun he=>UA (Fin.ext he)
        simp[coeff_X_pow,this]
       .intro hnot;exact absurd (Finset.mem_univ _) hnot
      .have h0:((C c+X:Nd A) ^ r'.val).coeff d=0:=by
        apply coeff_eq_zero_of_natDegree_lt
        have h1:(C c+X:Nd A).natDegree<=1:=
         (natDegree_add_le _ _).trans (max_le (by simp) natDegree_X_le)
        exact (natDegree_pow_le.trans (by nlinarith only[h1])).trans_lt (by have:=r'.isLt;omega)
       rw[h0];symm;apply Finset.sum_eq_zero;intro l _
       rw[coeff_C_mul_X_pow,if_neg (by have:=l.isLt;omega)]
     rw[L7,Finset.sum_mul,udi]
     apply Finset.sum_congr rfl;intro l _
     rw[mul_assoc,coeff_C_mul,mul_comm]
   | right r=>
     rw[Matrix.mul_apply,Matrix.mul_apply]
     have Ed6:(∑ k:Fin (df+dg),M (df+dg) i k*Polynomial.sylvester p q df dg k (Fin.natAdd df r))=
       ((X ^ r.val*p).comp (C c+X)).coeff i.val:=by
      simp_rw[N2]
      symm;apply K3
      intro d hd
      exact coeff_eq_zero_of_natDegree_lt
       ((natDegree_mul_le.trans (Nat.add_le_add (natDegree_X_pow_le r.val) hp)).trans_lt (by have:=r.isLt;omega))
     have C1L:(∑ k:Fin (df+dg),
       Polynomial.sylvester (p.comp (C c+X)) (q.comp (C c+X)) df dg i k*B k (Fin.natAdd df r))=
       ∑ l:Fin dg,(X ^ l.val*p.comp (C c+X)).coeff i.val*M dg l r:=by
      rw[Fin.sum_univ_add]
      have h0:(∑ l:Fin df,Polynomial.sylvester (p.comp (C c+X)) (q.comp (C c+X)) df dg i (Fin.castAdd dg l)*
        B (Fin.castAdd dg l) (Fin.natAdd df r))=0:=by
       apply Finset.sum_eq_zero;intro l _
       simp[B,Matrix.reindex_apply,Matrix.submatrix_apply]
      rw[h0,zero_add]
      apply Finset.sum_congr rfl;intro l _
      rw[Mp]
      simp[B,Matrix.reindex_apply,Matrix.submatrix_apply]
     rw[Ed6,C1L,mul_comp,pow_comp,X_comp]
     have L7:(C c+X:Nd A) ^ r.val=∑ l:Fin dg,C (M dg l r)*X ^ l.val:=by
      apply Polynomial.ext;intro d;rw[udi]
      have h:=K3 dg (X ^ r.val) (fun d' hd'=>by
       rw[coeff_X_pow];exact if_neg (by have:=r.isLt;omega))
      by_cases hd:d<dg
      .have hd':=h ⟨d,hd⟩
       rw[pow_comp,X_comp] at hd'
       rw[hd',Finset.sum_eq_single r]
       .simp only[coeff_X_pow,if_pos rfl,mul_one]
        rw[Finset.sum_eq_single ⟨d,hd⟩]
        .simp[coeff_C_mul_X_pow]
        .intro l _ UA;have:d≠l.val:=fun he=>UA (Fin.ext he.symm)
         simp[coeff_C_mul_X_pow,this]
        .intro hnot;exact absurd (Finset.mem_univ _) hnot
       .intro j _ UA;have:j.val≠r.val:=fun he=>UA (Fin.ext he)
        simp[coeff_X_pow,this]
       .intro hnot;exact absurd (Finset.mem_univ _) hnot
      .have h0:((C c+X:Nd A) ^ r.val).coeff d=0:=by
        apply coeff_eq_zero_of_natDegree_lt
        have h1:(C c+X:Nd A).natDegree<=1:=
         (natDegree_add_le _ _).trans (max_le (by simp) natDegree_X_le)
        exact (natDegree_pow_le.trans (by nlinarith only[h1])).trans_lt (by have:=r.isLt;omega)
       rw[h0];symm;apply Finset.sum_eq_zero;intro l _
       rw[coeff_C_mul_X_pow,if_neg (by have:=l.isLt;omega)]
     rw[L7,Finset.sum_mul,udi]
     apply Finset.sum_congr rfl;intro l _
     rw[mul_assoc,coeff_C_mul,mul_comm]
  have CfD:=congrArg Matrix.det Mo
  rw[Matrix.det_mul,Matrix.det_mul,LC,N9,one_mul,mul_one] at CfD
  exact CfD.symm
 rw[N7 (f.map φ) (g.map φ) (C y0) (natDegree_map_le.trans L8) (natDegree_map_le.trans L9),Clf]
 rfl
end BivarOrd
section KerDLocalOrders
variable {F:Type*} [Field F] [CharP F 2]
theorem G2T {wY Mg k:ℕ} (hwY:0<wY) (x0 y0:F)
  (WZ:UK wY Mg 1 ->F)
  (Amv:AHM (∑ e:UK wY Mg 1,YS (WZ e)*udF x0 y0 e.1) k):
  let XB:Wa F:=∑ e:UK wY Mg 1,cC (WZ e)*ucS e.1
  BR8 x0 y0 (XB.coeff 0) (2*k-1)/\
  BR8 x0 y0 (XB.coeff 1) (2*k-1):=by
 intro XB
 let A0 (a' b':ℕ):F:=
  ∑ e:UK wY Mg 1,
   if e.1.1=0/\e.1.2.1=0 then
    WZ e*(Nat.choose e.1.2.2.2 a':F)*(x0 ^ 2) ^ (e.1.2.2.2-a')*
     ((Nat.choose e.1.2.2.1 b':F)*(y0 ^ 2) ^ (e.1.2.2.1-b'))
   else if e.1.1=0/\e.1.2.1=1 then
    WZ e*y0*(Nat.choose e.1.2.2.2 a':F)*(x0 ^ 2) ^ (e.1.2.2.2-a')*
     ((Nat.choose e.1.2.2.1 b':F)*(y0 ^ 2) ^ (e.1.2.2.1-b'))
   else 0
 let A1 (a' b':ℕ):F:=
  ∑ e:UK wY Mg 1,
   if e.1.1=1/\e.1.2.1=0 then
    WZ e*(Nat.choose e.1.2.2.2 a':F)*(x0 ^ 2) ^ (e.1.2.2.2-a')*
     ((Nat.choose e.1.2.2.1 b':F)*(y0 ^ 2) ^ (e.1.2.2.1-b'))
   else if e.1.1=0/\e.1.2.1=1 then
    WZ e*x0*(Nat.choose e.1.2.2.2 a':F)*(x0 ^ 2) ^ (e.1.2.2.2-a')*
     ((Nat.choose e.1.2.2.1 b':F)*(y0 ^ 2) ^ (e.1.2.2.1-b'))
   else 0
 let C0 (a' b':ℕ):F:=
  ∑ e:UK wY Mg 1,
   if e.1.1=0/\e.1.2.1=1 then
    WZ e*(Nat.choose e.1.2.2.2 a':F)*(x0 ^ 2) ^ (e.1.2.2.2-a')*
     ((Nat.choose e.1.2.2.1 b':F)*(y0 ^ 2) ^ (e.1.2.2.1-b'))
   else 0
 have C9g:∀ idx:AAY k 1,
   (∑ e:UK wY Mg 1,WZ e*ugP k 1 x0 y0 e.1 idx)=0:=by
  apply u4l k 1
  have CRv:AHM ((∑ e:UK wY Mg 1,YS (WZ e)*udF x0 y0 e.1) -
    ∑ idx:AAY k 1,YS (∑ e:UK wY Mg 1,WZ e*ugP k 1 x0 y0 e.1 idx)*
     udE idx.1) k:=by
   have Ahi:(∑ e:UK wY Mg 1,YS (WZ e)*udF x0 y0 e.1) -
     ∑ idx:AAY k 1,YS (∑ e:UK wY Mg 1,WZ e*ugP k 1 x0 y0 e.1 idx)*
      udE idx.1=
     ∑ e:UK wY Mg 1,YS (WZ e)*
      (udF x0 y0 e.1 -
       ∑ idx:AAY k 1,YS (ugP k 1 x0 y0 e.1 idx)*udE idx.1):=by
    simp_rw[YS,map_sum,Finset.sum_mul]
    rw[Finset.sum_comm,<-Finset.sum_sub_distrib (G:=AHu F)]
    apply Finset.sum_congr rfl;intro e _
    have hms:∀ x y z:AHu F,x*(y-z)=x*y-x*z:=fun x y z=>
     eq_sub_of_add_eq (G:=AHu F) (by rw[<-mul_add,sub_add_cancel (G:=AHu F)])
    rw[hms]
    refine congrArg₂ (· -·) rfl ?_
    refine (Finset.sum_congr rfl fun idx _=>?_).trans (Finset.mul_sum _ _ _).symm
    simp only[map_mul,mul_assoc]
   rw[Ahi]
   have GWo:∀ (S:Finset (UK wY Mg 1)) (f:UK wY Mg 1 ->AHu F),
     (∀ e∈S,AHM (f e) k) ->AHM (∑ e∈S,f e) k:=by
    intro S f hf;classical
    induction S using Finset.induction_on with
    | empty=>simp[u3K]
    | insert a S ha ih=>
      rw[Finset.sum_insert ha]
      exact uwI (hf a (Finset.mem_insert_self _ _))
       (ih fun y hy=>hf y (Finset.mem_insert_of_mem hy))
   apply GWo;intro e _
   have AEr:=(uew wY Mg 1 hwY e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
   simpa using ulc (unY _)
    (u1I k 1 x0 y0 e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2 AEr.1 AEr.2.1)
  have AZ0:=uxQ Amv CRv
  rw[sub_sub_cancel (G:=AHu F)] at AZ0
  exact AZ0
 have MN:∀ (q j a' b':ℕ) (idx:AAY k 1),
   j<2 ->q+a'+b'<k ->
   ufB k 1 q j a' b' idx=if idx.1=(q,j,a',b') then 1 else 0:=by
  intro q j a' b' idx hj hlt
  cases a' with
  | zero=>rfl
  | succ a''=>
    unfold ufB
    have h1:¬ (q+(a''+1)+b'>=k):=by omega
    simp[h1,hj]
 have Mx:∀ (q j a' b':ℕ) (idx:AAY k 1),
   j<2 ->q+a'+b'>=k ->ufB k 1 q j a' b' idx=0:=by
  intro q j a' b' idx hj hge
  cases a' with
  | zero=>
    unfold ufB
    have UA:idx.1≠(q,j,0,b'):=by
     intro h
     rcases idx with ⟨⟨q',j',a'',b''⟩,CEo⟩
     have hlt:=((ujg k 1 q' j' a'' b'').mp CEo).2.1
     simp only[Prod.mk.injEq] at h
     rcases h with ⟨rfl,rfl,rfl,rfl⟩
     omega
    simp[UA]
  | succ a''=>
    unfold ufB
    simp[hge]
 have B9D:∀ (q j a' b':ℕ) (idx:AAY k 1),
   j<2 ->ufB k 1 q j a' b' idx=if idx.1=(q,j,a',b') then 1 else 0:=by
  intro q j a' b' idx hj
  by_cases hlt:q+a'+b'<k
  .exact MN q j a' b' idx hj hlt
  .rw[Mx q j a' b' idx hj (by omega)]
   have UA:idx.1≠(q,j,a',b'):=by
    intro h
    rcases idx with ⟨⟨q',j',a'',b''⟩,CEo⟩
    have Cle:=((ujg k 1 q' j' a'' b'').mp CEo).2.1
    simp only[Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl⟩
    omega
   simp[UA]
 have GUw:∀ a' b',a'+b'<k ->A0 a' b'=0:=by
  intro a' b' hlt
  let idx:AAY k 1:=⟨(0,0,a',b'),(ujg k 1 0 0 a' b').mpr ⟨by omega,by omega,Or.inl (by omega)⟩⟩
  have h0:=C9g idx
  rw[<-h0]
  dsimp[A0];apply Finset.sum_congr rfl;intro e _
  rcases e with ⟨⟨k1,r1,b1,a1⟩,he⟩
  have AEr:=(uew wY Mg 1 hwY k1 r1 b1 a1).mp he
  unfold ugP
  have BVB:(k1=0/\r1=0)\/(k1=1/\r1=0)\/(k1=0/\r1=1):=by omega
  rcases BVB with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  .simp only[true_and,↓reduceIte,B9D 0 0 _ _ idx (by omega),idx,Prod.mk.injEq,
    true_and]
   by_cases ha:a'<=a1
   .by_cases hb:b'<=b1
    .rw[Finset.sum_eq_single a',Finset.sum_eq_single b']
     .simp;ring
     .intro b'' _ UA;simp[UA.symm]
     .intro hnot;exact absurd (Finset.mem_range.mpr (by omega)) hnot
     .intro a'' _ UA
      apply Finset.sum_eq_zero;intro b'' _;simp[UA.symm]
     .intro hnot;exact absurd (Finset.mem_range.mpr (by omega)) hnot
    .rw[Nat.choose_eq_zero_of_lt (n:=b1) (k:=b') (by omega)];simp only[Nat.cast_zero,zero_mul,mul_zero]
     symm;rw[mul_eq_zero];right
     apply Finset.sum_eq_zero;intro a'' _;apply Finset.sum_eq_zero;intro b'' hb''
     have UA:b'≠b'':=by have:=Finset.mem_range.mp hb'';omega
     simp[UA]
   .rw[Nat.choose_eq_zero_of_lt (n:=a1) (k:=a') (by omega)];simp only[Nat.cast_zero,zero_mul,mul_zero]
    symm;rw[mul_eq_zero];right
    apply Finset.sum_eq_zero;intro a'' ha'';apply Finset.sum_eq_zero;intro b'' _
    have UA:a'≠a'':=by have:=Finset.mem_range.mp ha'';omega
    simp[UA]
  .simp only[one_ne_zero,false_and,↓reduceIte,B9D 0 1 _ _ idx (by omega),idx,
    Prod.mk.injEq,zero_ne_one,and_false,false_and,Nat.cast_zero,mul_zero,
    Finset.sum_const_zero]
  .simp only[one_ne_zero,and_false,↓reduceIte,true_and,
    B9D 0 0 _ _ idx (by omega),B9D 0 1 _ _ idx (by omega),B9D 1 0 _ _ idx (by omega),
    idx,Prod.mk.injEq,zero_ne_one,and_false,false_and,Nat.cast_zero,mul_zero,add_zero]
   by_cases ha:a'<=a1
   .by_cases hb:b'<=b1
    .rw[Finset.sum_eq_single a',Finset.sum_eq_single b']
     .simp;ring
     .intro b'' _ UA;simp[UA.symm]
     .intro hnot;exact absurd (Finset.mem_range.mpr (by omega)) hnot
     .intro a'' _ UA
      apply Finset.sum_eq_zero;intro b'' _;simp[UA.symm]
     .intro hnot;exact absurd (Finset.mem_range.mpr (by omega)) hnot
    .rw[Nat.choose_eq_zero_of_lt (n:=b1) (k:=b') (by omega)];simp only[Nat.cast_zero,zero_mul,mul_zero]
     symm;rw[mul_eq_zero];right
     apply Finset.sum_eq_zero;intro a'' _;apply Finset.sum_eq_zero;intro b'' hb''
     have UA:b'≠b'':=by have:=Finset.mem_range.mp hb'';omega
     simp[UA]
   .rw[Nat.choose_eq_zero_of_lt (n:=a1) (k:=a') (by omega)];simp only[Nat.cast_zero,zero_mul,mul_zero]
    symm;rw[mul_eq_zero];right
    apply Finset.sum_eq_zero;intro a'' ha'';apply Finset.sum_eq_zero;intro b'' _
    have UA:a'≠a'':=by have:=Finset.mem_range.mp ha'';omega
    simp[UA]
 have EqR:∀ a' b',a'+b'<k ->A1 a' b'=0:=by
  intro a' b' hlt
  let idx:AAY k 1:=⟨(0,1,a',b'),(ujg k 1 0 1 a' b').mpr ⟨by omega,by omega,Or.inl (by omega)⟩⟩
  have h0:=C9g idx
  rw[<-h0]
  dsimp[A1];apply Finset.sum_congr rfl;intro e _
  rcases e with ⟨⟨k1,r1,b1,a1⟩,he⟩
  have AEr:=(uew wY Mg 1 hwY k1 r1 b1 a1).mp he
  unfold ugP
  have BVB:(k1=0/\r1=0)\/(k1=1/\r1=0)\/(k1=0/\r1=1):=by omega
  rcases BVB with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  .simp only[zero_ne_one,false_and,↓reduceIte,B9D 0 0 _ _ idx (by omega),idx,
    Prod.mk.injEq,one_ne_zero,and_false,false_and,Nat.cast_zero,mul_zero,
    Finset.sum_const_zero]
  .simp only[true_and,↓reduceIte,B9D 0 1 _ _ idx (by omega),idx,Prod.mk.injEq,
    true_and]
   by_cases ha:a'<=a1
   .by_cases hb:b'<=b1
    .rw[Finset.sum_eq_single a',Finset.sum_eq_single b']
     .simp;ring
     .intro b'' _ UA;simp[UA.symm]
     .intro hnot;exact absurd (Finset.mem_range.mpr (by omega)) hnot
     .intro a'' _ UA;apply Finset.sum_eq_zero;intro b'' _;simp[UA.symm]
     .intro hnot;exact absurd (Finset.mem_range.mpr (by omega)) hnot
    .rw[Nat.choose_eq_zero_of_lt (n:=b1) (k:=b') (by omega)];simp only[Nat.cast_zero,zero_mul,mul_zero]
     symm;rw[mul_eq_zero];right
     apply Finset.sum_eq_zero;intro a'' _;apply Finset.sum_eq_zero;intro b'' hb''
     have UA:b'≠b'':=by have:=Finset.mem_range.mp hb'';omega
     simp[UA]
   .rw[Nat.choose_eq_zero_of_lt (n:=a1) (k:=a') (by omega)];simp only[Nat.cast_zero,zero_mul,mul_zero]
    symm;rw[mul_eq_zero];right
    apply Finset.sum_eq_zero;intro a'' ha'';apply Finset.sum_eq_zero;intro b'' _
    have UA:a'≠a'':=by have:=Finset.mem_range.mp ha'';omega
    simp[UA]
  .simp only[zero_ne_one,false_and,↓reduceIte,true_and,one_ne_zero,
    B9D 0 0 _ _ idx (by omega),B9D 0 1 _ _ idx (by omega),B9D 1 0 _ _ idx (by omega),
    idx,Prod.mk.injEq,one_ne_zero,zero_ne_one,and_false,false_and,Nat.cast_zero,mul_zero,
    zero_add,add_zero]
   by_cases ha:a'<=a1
   .by_cases hb:b'<=b1
    .rw[Finset.sum_eq_single a',Finset.sum_eq_single b']
     .simp;ring
     .intro b'' _ UA;simp[UA.symm]
     .intro hnot;exact absurd (Finset.mem_range.mpr (by omega)) hnot
     .intro a'' _ UA;apply Finset.sum_eq_zero;intro b'' _;simp[UA.symm]
     .intro hnot;exact absurd (Finset.mem_range.mpr (by omega)) hnot
    .rw[Nat.choose_eq_zero_of_lt (n:=b1) (k:=b') (by omega)];simp only[Nat.cast_zero,zero_mul,mul_zero]
     symm;rw[mul_eq_zero];right
     apply Finset.sum_eq_zero;intro a'' _;apply Finset.sum_eq_zero;intro b'' hb''
     have UA:b'≠b'':=by have:=Finset.mem_range.mp hb'';omega
     simp[UA]
   .rw[Nat.choose_eq_zero_of_lt (n:=a1) (k:=a') (by omega)];simp only[Nat.cast_zero,zero_mul,mul_zero]
    symm;rw[mul_eq_zero];right
    apply Finset.sum_eq_zero;intro a'' ha'';apply Finset.sum_eq_zero;intro b'' _
    have UA:a'≠a'':=by have:=Finset.mem_range.mp ha'';omega
    simp[UA]
 have GU1:∀ a' b',1+a'+b'<k ->C0 a' b'=0:=by
  intro a' b' hlt
  let idx:AAY k 1:=⟨(1,0,a',b'),(ujg k 1 1 0 a' b').mpr ⟨by omega,by omega,Or.inl (by omega)⟩⟩
  have h0:=C9g idx
  rw[<-h0]
  dsimp[C0];apply Finset.sum_congr rfl;intro e _
  rcases e with ⟨⟨k1,r1,b1,a1⟩,he⟩
  have AEr:=(uew wY Mg 1 hwY k1 r1 b1 a1).mp he
  unfold ugP
  have BVB:(k1=0/\r1=0)\/(k1=1/\r1=0)\/(k1=0/\r1=1):=by omega
  rcases BVB with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  .simp only[zero_ne_one,and_false,↓reduceIte,B9D 0 0 _ _ idx (by omega),idx,
    Prod.mk.injEq,one_ne_zero,false_and,Nat.cast_zero,mul_zero,Finset.sum_const_zero]
  .simp only[one_ne_zero,false_and,↓reduceIte,B9D 0 1 _ _ idx (by omega),idx,
    Prod.mk.injEq,one_ne_zero,false_and,Nat.cast_zero,mul_zero,Finset.sum_const_zero]
  .simp only[true_and,one_ne_zero,↓reduceIte,
    B9D 0 0 _ _ idx (by omega),B9D 0 1 _ _ idx (by omega),B9D 1 0 _ _ idx (by omega),
    idx,Prod.mk.injEq,one_ne_zero,false_and,Nat.cast_zero,mul_zero,zero_add]
   by_cases ha:a'<=a1
   .by_cases hb:b'<=b1
    .rw[Finset.sum_eq_single a',Finset.sum_eq_single b']
     .simp;ring
     .intro b'' _ UA;simp[UA.symm]
     .intro hnot;exact absurd (Finset.mem_range.mpr (by omega)) hnot
     .intro a'' _ UA;apply Finset.sum_eq_zero;intro b'' _;simp[UA.symm]
     .intro hnot;exact absurd (Finset.mem_range.mpr (by omega)) hnot
    .rw[Nat.choose_eq_zero_of_lt (n:=b1) (k:=b') (by omega)];simp only[Nat.cast_zero,zero_mul,mul_zero]
     symm;rw[mul_eq_zero];right
     apply Finset.sum_eq_zero;intro a'' _;apply Finset.sum_eq_zero;intro b'' hb''
     have UA:b'≠b'':=by have:=Finset.mem_range.mp hb'';omega
     simp[UA]
   .rw[Nat.choose_eq_zero_of_lt (n:=a1) (k:=a') (by omega)];simp only[Nat.cast_zero,zero_mul,mul_zero]
    symm;rw[mul_eq_zero];right
    apply Finset.sum_eq_zero;intro a'' ha'';apply Finset.sum_eq_zero;intro b'' _
    have UA:a'≠a'':=by have:=Finset.mem_range.mp ha'';omega
    simp[UA]
 have K5:∀ (c:F) (n:ℕ),((C c+X:Polynomial F) ^ 2) ^ n=
   ∑ l∈Finset.range (n+1),C ((Nat.choose n l:F)*(c ^ 2) ^ (n-l))*X ^ (2*l):=by
  intro c n
  have hsq:(C c+X:Polynomial F) ^ 2=C (c ^ 2)+X ^ 2:=by
   have h2:(2:Polynomial F)=0:=by
    rw[show (2:Polynomial F)=C (2:F) by
     rw[show (2:Polynomial F)=1+1 by ring,show (2:F)=1+1 by ring,map_add,map_one],
     CharTwo.two_eq_zero,map_zero]
   calc
    (C c+X:Polynomial F) ^ 2=C c ^ 2+2*C c*X+X ^ 2:=by ring
    _=C (c ^ 2)+X ^ 2:=by rw[h2,<-map_pow];ring
  rw[hsq,add_comm,add_pow]
  apply Finset.sum_congr rfl;intro l _
  rw[<-pow_mul,<-map_pow,mul_assoc,show C ((c ^ 2) ^ (n-l))*(Nat.choose n l:Polynomial F)=
   C ((Nat.choose n l:F)*(c ^ 2) ^ (n-l)) by simp[mul_comm],mul_comm]
 have K4:∀ (c:F) (n:ℕ),((C (C c)+X:Nd F) ^ 2) ^ n=
   ∑ l∈Finset.range (n+1),C (C ((Nat.choose n l:F)*(c ^ 2) ^ (n-l)))*X ^ (2*l):=by
  intro c n
  have hsq:(C (C c)+X:Nd F) ^ 2=C (C (c ^ 2))+X ^ 2:=by
   have h2:(2:Nd F)=0:=by
    rw[show (2:Nd F)=C (C (2:F)) by
     rw[show (2:Nd F)=1+1 by ring,show (2:F)=1+1 by ring,map_add,map_one,map_add,map_one],
     CharTwo.two_eq_zero,map_zero,map_zero]
   calc
    (C (C c)+X:Nd F) ^ 2=C (C c) ^ 2+2*C (C c)*X+X ^ 2:=by ring
    _=C (C (c ^ 2))+X ^ 2:=by rw[h2,<-map_pow,<-map_pow];ring
  rw[hsq,add_comm,add_pow]
  apply Finset.sum_congr rfl;intro l _
  rw[<-pow_mul,<-map_pow,<-map_pow,mul_assoc,
   show C (C ((c ^ 2) ^ (n-l)))*(Nat.choose n l:Nd F)=
    C (C ((Nat.choose n l:F)*(c ^ 2) ^ (n-l))) by simp[mul_comm],mul_comm]
 have DD8:∀ i j,((VZ x0 y0 (XB.coeff 0)).coeff j).coeff i=
   if i % 2=0/\j % 2=0 then A0 (i/2) (j/2)
   else if i % 2=0/\j % 2=1 then C0 (i/2) (j/2)
   else 0:=by
  intro i j
  have hf0:XB.coeff 0=
    ∑ e:UK wY Mg 1,
     if e.1.1=0/\e.1.2.1=0 then
      C (C (WZ e))*(C (X ^ 2) ^ e.1.2.2.2)*(X ^ 2) ^ e.1.2.2.1
     else if e.1.1=0/\e.1.2.1=1 then
      C (C (WZ e))*X*(C (X ^ 2) ^ e.1.2.2.2)*(X ^ 2) ^ e.1.2.2.1
     else 0:=by
   dsimp[XB];rw[udi]
   apply Finset.sum_congr rfl;intro ⟨⟨k1,r1,b1,a1⟩,he⟩ _
   have AEr:=(uew wY Mg 1 hwY k1 r1 b1 a1).mp he
   have BVB:(k1=0/\r1=0)\/(k1=1/\r1=0)\/(k1=0/\r1=1):=by omega
   rcases BVB with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
   .simp only[true_and,↓reduceIte]
    unfold ucS cC cR cY cX;dsimp only
    rw[pow_zero,pow_zero,one_mul,one_mul,
     show C (C (C (WZ ⟨(0,0,b1,a1),he⟩)))*
       ((C (C X) ^ 2) ^ a1*(C X ^ 2) ^ b1)=
      C (C (C (WZ ⟨(0,0,b1,a1),he⟩))*C (X ^ 2) ^ a1*(X ^ 2) ^ b1) by
     simp only[map_mul,map_pow];ring,
     coeff_C,if_pos rfl]
   .simp only[one_ne_zero,false_and,↓reduceIte]
    unfold ucS cC cR cY cX;dsimp only
    rw[pow_one,pow_zero,mul_one,
     show ∀ (p q r:Wa F),p*(X*q*r)=X*(p*q*r) by intros;ring,
     coeff_X_mul_zero]
   .simp only[one_ne_zero,and_false,↓reduceIte,true_and]
    unfold ucS cC cR cY cX;dsimp only
    rw[pow_zero,pow_one,one_mul,
     show C (C (C (WZ ⟨(0,1,b1,a1),he⟩)))*
       ((C X+C (C X)*X)*(C (C X) ^ 2) ^ a1*(C X ^ 2) ^ b1)=
      C (C (C (WZ ⟨(0,1,b1,a1),he⟩))*X*C (X ^ 2) ^ a1*(X ^ 2) ^ b1)+
      X*C (C (C (WZ ⟨(0,1,b1,a1),he⟩))*C X*C (X ^ 2) ^ a1*(X ^ 2) ^ b1) by
     simp only[map_mul,map_pow];ring,
     coeff_add,coeff_C,if_pos rfl,coeff_X_mul_zero,add_zero]
  rw[hf0]
  have K8:∀ (S:Finset (UK wY Mg 1)) (g:UK wY Mg 1 ->Nd F),
    VZ x0 y0 (∑ e∈S,g e)=∑ e∈S,VZ x0 y0 (g e):=by
   intro S g;classical
   induction S using Finset.induction_on with
   | empty=>unfold VZ;simp
   | insert a S ha ih=>rw[Finset.sum_insert ha,uwC,ih,Finset.sum_insert ha]
  rw[K8,udi,udi]
  have C1L:(if i % 2=0/\j % 2=0 then A0 (i/2) (j/2)
    else if i % 2=0/\j % 2=1 then C0 (i/2) (j/2)
    else 0)=
    ∑ e:UK wY Mg 1,
     if i % 2=0/\j % 2=0 then
      (if e.1.1=0/\e.1.2.1=0 then
       WZ e*(Nat.choose e.1.2.2.2 (i/2):F)*(x0 ^ 2) ^ (e.1.2.2.2-i/2)*
        ((Nat.choose e.1.2.2.1 (j/2):F)*(y0 ^ 2) ^ (e.1.2.2.1-j/2))
       else if e.1.1=0/\e.1.2.1=1 then
       WZ e*y0*(Nat.choose e.1.2.2.2 (i/2):F)*(x0 ^ 2) ^ (e.1.2.2.2-i/2)*
        ((Nat.choose e.1.2.2.1 (j/2):F)*(y0 ^ 2) ^ (e.1.2.2.1-j/2))
       else 0)
     else if i % 2=0/\j % 2=1 then
      (if e.1.1=0/\e.1.2.1=1 then
       WZ e*(Nat.choose e.1.2.2.2 (i/2):F)*(x0 ^ 2) ^ (e.1.2.2.2-i/2)*
        ((Nat.choose e.1.2.2.1 (j/2):F)*(y0 ^ 2) ^ (e.1.2.2.1-j/2))
       else 0)
     else 0:=by
   split_ifs<;>[rfl;rfl;simp]
  rw[C1L]
  apply Finset.sum_congr rfl;intro ⟨⟨k1,r1,b1,a1⟩,he⟩ _
  have AEr:=(uew wY Mg 1 hwY k1 r1 b1 a1).mp he
  have BVB:(k1=0/\r1=0)\/(k1=0/\r1=1)\/(k1=1/\r1=0):=by omega
  rcases BVB with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
   simp only[true_and,false_and,zero_ne_one,one_ne_zero,and_false,↓reduceIte]
   rw[ukZ,ukZ,B05,uoE,B05,uoE,uoE,C6E]
   simp only[C_comp,pow_comp,X_comp,<-map_pow,K5,K4]
   rw[show C (C (WZ ⟨(0,0,b1,a1),he⟩))*
     C (∑ l∈Finset.range (a1+1),C ((Nat.choose a1 l:F)*(x0 ^ 2) ^ (a1-l))*X ^ (2*l))*
     (∑ m∈Finset.range (b1+1),C (C ((Nat.choose b1 m:F)*(y0 ^ 2) ^ (b1-m)))*X ^ (2*m))=
     ∑ m∈Finset.range (b1+1),
      C (∑ l∈Finset.range (a1+1),
       C (WZ ⟨(0,0,b1,a1),he⟩*(Nat.choose a1 l:F)*(x0 ^ 2) ^ (a1-l)*
        ((Nat.choose b1 m:F)*(y0 ^ 2) ^ (b1-m)))*X ^ (2*l))*X ^ (2*m) by
    rw[Finset.mul_sum];apply Finset.sum_congr rfl;intro m _
    rw[<-mul_assoc,<-map_mul,<-map_mul,Finset.mul_sum,Finset.sum_mul]
    congr 1;congr 1;apply Finset.sum_congr rfl;intro l _
    simp only[map_mul];ring]
   rw[udi,udi]
   simp_rw[coeff_C_mul_X_pow]
   split_ifs with hij1 hij2
   .rcases hij1 with ⟨hi,hj⟩
    by_cases hm:j/2<b1+1
    .rw[Finset.sum_eq_single (j/2)]
     .rw[if_pos (by omega),udi]
      by_cases hl:i/2<a1+1
      .rw[Finset.sum_eq_single (i/2)]
       .rw[coeff_C_mul_X_pow,if_pos (by omega)]
       .intro l _ UA;rw[coeff_C_mul_X_pow,if_neg (by omega)]
       .intro hnot;exact absurd (Finset.mem_range.mpr hl) hnot
      .rw[Nat.choose_eq_zero_of_lt (n:=a1) (k:=i/2) (by omega)];simp only[Nat.cast_zero,mul_zero,zero_mul]
       apply Finset.sum_eq_zero;intro l hl'
       have:=Finset.mem_range.mp hl'
       rw[coeff_C_mul_X_pow,if_neg (by omega)]
     .intro m _ UA;rw[if_neg (by omega),coeff_zero]
     .intro hnot;exact absurd (Finset.mem_range.mpr hm) hnot
    .rw[Nat.choose_eq_zero_of_lt (n:=b1) (k:=j/2) (by omega)];simp only[Nat.cast_zero,zero_mul,mul_zero]
     apply Finset.sum_eq_zero;intro m hm'
     have:=Finset.mem_range.mp hm'
     rw[if_neg (by omega),coeff_zero]
   ·
    apply Finset.sum_eq_zero;intro m _
    rw[if_neg (by omega),coeff_zero]
   ·
    apply Finset.sum_eq_zero;intro m _
    by_cases hmj:j=2*m
    .rw[if_pos hmj,udi]
     apply Finset.sum_eq_zero;intro l _
     rw[coeff_C_mul_X_pow,if_neg (by omega)]
    .rw[if_neg hmj,coeff_zero]
  ·
   simp only[true_and,false_and,zero_ne_one,one_ne_zero,and_false,↓reduceIte]
   rw[ukZ,ukZ,ukZ,B05,C6E,uoE,B05,
    uoE,uoE,C6E]
   simp only[C_comp,pow_comp,X_comp,<-map_pow,K5,K4]
   rw[show C (C (WZ ⟨(0,1,b1,a1),he⟩))*(C (C y0)+X)*
     C (∑ l∈Finset.range (a1+1),C ((Nat.choose a1 l:F)*(x0 ^ 2) ^ (a1-l))*X ^ (2*l))*
     (∑ m∈Finset.range (b1+1),C (C ((Nat.choose b1 m:F)*(y0 ^ 2) ^ (b1-m)))*X ^ (2*m))=
     (∑ m∈Finset.range (b1+1),
      C (∑ l∈Finset.range (a1+1),
       C (WZ ⟨(0,1,b1,a1),he⟩*y0*(Nat.choose a1 l:F)*(x0 ^ 2) ^ (a1-l)*
        ((Nat.choose b1 m:F)*(y0 ^ 2) ^ (b1-m)))*X ^ (2*l))*X ^ (2*m))+
     (∑ m∈Finset.range (b1+1),
      C (∑ l∈Finset.range (a1+1),
       C (WZ ⟨(0,1,b1,a1),he⟩*(Nat.choose a1 l:F)*(x0 ^ 2) ^ (a1-l)*
        ((Nat.choose b1 m:F)*(y0 ^ 2) ^ (b1-m)))*X ^ (2*l))*X ^ (2*m+1)) by
    rw[<-Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro m _
    rw[pow_succ,show ∀ p1 p2 p3 p4:Nd F,p1*(p2+X)*p3*(p4*X ^ (2*m))=
     (p1*p2*p3*p4)*X ^ (2*m)+(p1*p3*p4)*(X ^ (2*m)*X) by intros;ring]
    refine congrArg₂ (·+·) ?_ ?_
    .congr 1;simp only[<-map_mul,Finset.mul_sum,Finset.sum_mul];congr 1
     apply Finset.sum_congr rfl;intro l _
     simp only[map_mul];ring
    .congr 1;simp only[<-map_mul,Finset.mul_sum,Finset.sum_mul];congr 1
     apply Finset.sum_congr rfl;intro l _
     simp only[map_mul];ring]
   rw[coeff_add,coeff_add,udi,udi,udi,udi]
   simp_rw[coeff_C_mul_X_pow]
   split_ifs with hij1 hij2
   .rcases hij1 with ⟨hi,hj⟩
    have LI:(∑ m∈Finset.range (b1+1),
      (if j=2*m+1 then ∑ l∈Finset.range (a1+1),
       C (WZ ⟨(0,1,b1,a1),he⟩*(Nat.choose a1 l:F)*(x0 ^ 2) ^ (a1-l)*
        ((Nat.choose b1 m:F)*(y0 ^ 2) ^ (b1-m)))*X ^ (2*l) else 0).coeff i)=0:=by
     apply Finset.sum_eq_zero;intro m _;rw[if_neg (by omega),coeff_zero]
    rw[LI,add_zero]
    by_cases hm:j/2<b1+1
    .rw[Finset.sum_eq_single (j/2)]
     .rw[if_pos (by omega),udi]
      by_cases hl:i/2<a1+1
      .rw[Finset.sum_eq_single (i/2)]
       .rw[coeff_C_mul_X_pow,if_pos (by omega)]
       .intro l _ UA;rw[coeff_C_mul_X_pow,if_neg (by omega)]
       .intro hnot;exact absurd (Finset.mem_range.mpr hl) hnot
      .rw[Nat.choose_eq_zero_of_lt (n:=a1) (k:=i/2) (by omega)];simp only[Nat.cast_zero,mul_zero,zero_mul]
       apply Finset.sum_eq_zero;intro l hl'
       have:=Finset.mem_range.mp hl';rw[coeff_C_mul_X_pow,if_neg (by omega)]
     .intro m _ UA;rw[if_neg (by omega),coeff_zero]
     .intro hnot;exact absurd (Finset.mem_range.mpr hm) hnot
    .rw[Nat.choose_eq_zero_of_lt (n:=b1) (k:=j/2) (by omega)];simp only[Nat.cast_zero,zero_mul,mul_zero]
     apply Finset.sum_eq_zero;intro m hm'
     have:=Finset.mem_range.mp hm';rw[if_neg (by omega),coeff_zero]
   .rcases hij2 with ⟨hi,hj⟩
    have L5:(∑ m∈Finset.range (b1+1),
      (if j=2*m then ∑ l∈Finset.range (a1+1),
       C (WZ ⟨(0,1,b1,a1),he⟩*y0*(Nat.choose a1 l:F)*(x0 ^ 2) ^ (a1-l)*
        ((Nat.choose b1 m:F)*(y0 ^ 2) ^ (b1-m)))*X ^ (2*l) else 0).coeff i)=0:=by
     apply Finset.sum_eq_zero;intro m _;rw[if_neg (by omega),coeff_zero]
    rw[L5,zero_add]
    by_cases hm:j/2<b1+1
    .rw[Finset.sum_eq_single (j/2)]
     .rw[if_pos (by omega),udi]
      by_cases hl:i/2<a1+1
      .rw[Finset.sum_eq_single (i/2)]
       .rw[coeff_C_mul_X_pow,if_pos (by omega)]
       .intro l _ UA;rw[coeff_C_mul_X_pow,if_neg (by omega)]
       .intro hnot;exact absurd (Finset.mem_range.mpr hl) hnot
      .rw[Nat.choose_eq_zero_of_lt (n:=a1) (k:=i/2) (by omega)];simp only[Nat.cast_zero,mul_zero,zero_mul]
       apply Finset.sum_eq_zero;intro l hl'
       have:=Finset.mem_range.mp hl';rw[coeff_C_mul_X_pow,if_neg (by omega)]
     .intro m _ UA;rw[if_neg (by omega),coeff_zero]
     .intro hnot;exact absurd (Finset.mem_range.mpr hm) hnot
    .rw[Nat.choose_eq_zero_of_lt (n:=b1) (k:=j/2) (by omega)];simp only[Nat.cast_zero,zero_mul,mul_zero]
     apply Finset.sum_eq_zero;intro m hm'
     have:=Finset.mem_range.mp hm';rw[if_neg (by omega),coeff_zero]
   ·
    have O1j:i % 2=1:=by omega
    have h1:(∑ m∈Finset.range (b1+1),(if j=2*m then ∑ l∈Finset.range (a1+1),
      C (WZ ⟨(0,1,b1,a1),he⟩*y0*(Nat.choose a1 l:F)*(x0 ^ 2) ^ (a1-l)*
       ((Nat.choose b1 m:F)*(y0 ^ 2) ^ (b1-m)))*X ^ (2*l) else 0).coeff i)=0:=by
     apply Finset.sum_eq_zero;intro m _
     split_ifs
     .rw[udi];apply Finset.sum_eq_zero;intro l _;rw[coeff_C_mul_X_pow,if_neg (by omega)]
     .simp
    have h2:(∑ m∈Finset.range (b1+1),(if j=2*m+1 then ∑ l∈Finset.range (a1+1),
      C (WZ ⟨(0,1,b1,a1),he⟩*(Nat.choose a1 l:F)*(x0 ^ 2) ^ (a1-l)*
       ((Nat.choose b1 m:F)*(y0 ^ 2) ^ (b1-m)))*X ^ (2*l) else 0).coeff i)=0:=by
     apply Finset.sum_eq_zero;intro m _
     split_ifs
     .rw[udi];apply Finset.sum_eq_zero;intro l _;rw[coeff_C_mul_X_pow,if_neg (by omega)]
     .simp
    rw[h1,h2,add_zero]
  ·
   simp only[true_and,false_and,zero_ne_one,one_ne_zero,and_false,↓reduceIte]
   unfold VZ;simp
 have DZh:∀ i j,((VZ x0 y0 (XB.coeff 1)).coeff j).coeff i=
   if i % 2=0/\j % 2=0 then A1 (i/2) (j/2)
   else if i % 2=1/\j % 2=0 then C0 (i/2) (j/2)
   else 0:=by
  intro i j
  have hf1:XB.coeff 1=
    ∑ e:UK wY Mg 1,
     if e.1.1=1/\e.1.2.1=0 then
      C (C (WZ e))*(C (X ^ 2) ^ e.1.2.2.2)*(X ^ 2) ^ e.1.2.2.1
     else if e.1.1=0/\e.1.2.1=1 then
      C (C (WZ e))*C X*(C (X ^ 2) ^ e.1.2.2.2)*(X ^ 2) ^ e.1.2.2.1
     else 0:=by
   dsimp[XB];rw[udi]
   apply Finset.sum_congr rfl;intro ⟨⟨k1,r1,b1,a1⟩,he⟩ _
   have AEr:=(uew wY Mg 1 hwY k1 r1 b1 a1).mp he
   have BVB:(k1=0/\r1=0)\/(k1=1/\r1=0)\/(k1=0/\r1=1):=by omega
   rcases BVB with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
   .simp only[zero_ne_one,false_and,true_and,and_false,↓reduceIte]
    unfold ucS cC cR cY cX;dsimp only
    rw[pow_zero,pow_zero,one_mul,one_mul,
     show C (C (C (WZ ⟨(0,0,b1,a1),he⟩)))*
       ((C (C X) ^ 2) ^ a1*(C X ^ 2) ^ b1)=
      C (C (C (WZ ⟨(0,0,b1,a1),he⟩))*C (X ^ 2) ^ a1*(X ^ 2) ^ b1) by
     simp only[map_mul,map_pow];ring,
     coeff_C,if_neg one_ne_zero]
   .simp only[true_and,↓reduceIte]
    unfold ucS cC cR cY cX;dsimp only
    rw[pow_one,pow_zero,mul_one,
     show C (C (C (WZ ⟨(1,0,b1,a1),he⟩)))*
       (X*(C (C X) ^ 2) ^ a1*(C X ^ 2) ^ b1)=
      X*C (C (C (WZ ⟨(1,0,b1,a1),he⟩))*C (X ^ 2) ^ a1*(X ^ 2) ^ b1) by
     simp only[map_mul,map_pow];ring,
     coeff_X_mul,coeff_C,if_pos rfl]
   .simp only[zero_ne_one,false_and,↓reduceIte,true_and]
    unfold ucS cC cR cY cX;dsimp only
    rw[pow_zero,pow_one,one_mul,
     show C (C (C (WZ ⟨(0,1,b1,a1),he⟩)))*
       ((C X+C (C X)*X)*(C (C X) ^ 2) ^ a1*(C X ^ 2) ^ b1)=
      C (C (C (WZ ⟨(0,1,b1,a1),he⟩))*X*C (X ^ 2) ^ a1*(X ^ 2) ^ b1)+
      X*C (C (C (WZ ⟨(0,1,b1,a1),he⟩))*C X*C (X ^ 2) ^ a1*(X ^ 2) ^ b1) by
     simp only[map_mul,map_pow];ring,
     coeff_add,coeff_C,if_neg one_ne_zero,zero_add,coeff_X_mul,coeff_C,if_pos rfl]
  rw[hf1]
  have K8:∀ (S:Finset (UK wY Mg 1)) (g:UK wY Mg 1 ->Nd F),
    VZ x0 y0 (∑ e∈S,g e)=∑ e∈S,VZ x0 y0 (g e):=by
   intro S g;classical
   induction S using Finset.induction_on with
   | empty=>unfold VZ;simp
   | insert a S ha ih=>rw[Finset.sum_insert ha,uwC,ih,Finset.sum_insert ha]
  rw[K8,udi,udi]
  have C1L:(if i % 2=0/\j % 2=0 then A1 (i/2) (j/2)
    else if i % 2=1/\j % 2=0 then C0 (i/2) (j/2)
    else 0)=
    ∑ e:UK wY Mg 1,
     if i % 2=0/\j % 2=0 then
      (if e.1.1=1/\e.1.2.1=0 then
       WZ e*(Nat.choose e.1.2.2.2 (i/2):F)*(x0 ^ 2) ^ (e.1.2.2.2-i/2)*
        ((Nat.choose e.1.2.2.1 (j/2):F)*(y0 ^ 2) ^ (e.1.2.2.1-j/2))
       else if e.1.1=0/\e.1.2.1=1 then
       WZ e*x0*(Nat.choose e.1.2.2.2 (i/2):F)*(x0 ^ 2) ^ (e.1.2.2.2-i/2)*
        ((Nat.choose e.1.2.2.1 (j/2):F)*(y0 ^ 2) ^ (e.1.2.2.1-j/2))
       else 0)
     else if i % 2=1/\j % 2=0 then
      (if e.1.1=0/\e.1.2.1=1 then
       WZ e*(Nat.choose e.1.2.2.2 (i/2):F)*(x0 ^ 2) ^ (e.1.2.2.2-i/2)*
        ((Nat.choose e.1.2.2.1 (j/2):F)*(y0 ^ 2) ^ (e.1.2.2.1-j/2))
       else 0)
     else 0:=by
   split_ifs<;>[rfl;rfl;simp]
  rw[C1L]
  apply Finset.sum_congr rfl;intro ⟨⟨k1,r1,b1,a1⟩,he⟩ _
  have AEr:=(uew wY Mg 1 hwY k1 r1 b1 a1).mp he
  have BVB:(k1=1/\r1=0)\/(k1=0/\r1=1)\/(k1=0/\r1=0):=by omega
  rcases BVB with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  .simp only[true_and,false_and,zero_ne_one,one_ne_zero,and_false,↓reduceIte]
   rw[ukZ,ukZ,B05,uoE,B05,uoE,uoE,C6E]
   simp only[C_comp,pow_comp,X_comp,<-map_pow,K5,K4]
   rw[show C (C (WZ ⟨(1,0,b1,a1),he⟩))*
     C (∑ l∈Finset.range (a1+1),C ((Nat.choose a1 l:F)*(x0 ^ 2) ^ (a1-l))*X ^ (2*l))*
     (∑ m∈Finset.range (b1+1),C (C ((Nat.choose b1 m:F)*(y0 ^ 2) ^ (b1-m)))*X ^ (2*m))=
     ∑ m∈Finset.range (b1+1),
      C (∑ l∈Finset.range (a1+1),
       C (WZ ⟨(1,0,b1,a1),he⟩*(Nat.choose a1 l:F)*(x0 ^ 2) ^ (a1-l)*
        ((Nat.choose b1 m:F)*(y0 ^ 2) ^ (b1-m)))*X ^ (2*l))*X ^ (2*m) by
    rw[Finset.mul_sum];apply Finset.sum_congr rfl;intro m _
    rw[<-mul_assoc,<-map_mul,<-map_mul,Finset.mul_sum,Finset.sum_mul]
    congr 1;congr 1;apply Finset.sum_congr rfl;intro l _
    simp only[map_mul];ring]
   rw[udi,udi];simp_rw[coeff_C_mul_X_pow]
   split_ifs with hij1 hij2
   .rcases hij1 with ⟨hi,hj⟩
    by_cases hm:j/2<b1+1
    .rw[Finset.sum_eq_single (j/2)]
     .rw[if_pos (by omega),udi]
      by_cases hl:i/2<a1+1
      .rw[Finset.sum_eq_single (i/2)]
       .rw[coeff_C_mul_X_pow,if_pos (by omega)]
       .intro l _ UA;rw[coeff_C_mul_X_pow,if_neg (by omega)]
       .intro hnot;exact absurd (Finset.mem_range.mpr hl) hnot
      .rw[Nat.choose_eq_zero_of_lt (n:=a1) (k:=i/2) (by omega)];simp only[Nat.cast_zero,mul_zero,zero_mul]
       apply Finset.sum_eq_zero;intro l hl';have:=Finset.mem_range.mp hl';rw[coeff_C_mul_X_pow,if_neg (by omega)]
     .intro m _ UA;rw[if_neg (by omega),coeff_zero]
     .intro hnot;exact absurd (Finset.mem_range.mpr hm) hnot
    .rw[Nat.choose_eq_zero_of_lt (n:=b1) (k:=j/2) (by omega)];simp only[Nat.cast_zero,zero_mul,mul_zero]
     apply Finset.sum_eq_zero;intro m hm';have:=Finset.mem_range.mp hm';rw[if_neg (by omega),coeff_zero]
   .apply Finset.sum_eq_zero;intro m _
    by_cases hmj:j=2*m
    .rw[if_pos hmj,udi];apply Finset.sum_eq_zero;intro l _;rw[coeff_C_mul_X_pow,if_neg (by omega)]
    .rw[if_neg hmj,coeff_zero]
   .apply Finset.sum_eq_zero;intro m _;rw[if_neg (by omega),coeff_zero]
  .simp only[true_and,false_and,zero_ne_one,one_ne_zero,and_false,↓reduceIte]
   rw[ukZ,ukZ,ukZ,B05,B05,uoE,B05,
    uoE,uoE,C6E]
   simp only[C_comp,pow_comp,X_comp,<-map_pow,K5,K4]
   rw[show C (C (WZ ⟨(0,1,b1,a1),he⟩))*C (C x0+X)*
     C (∑ l∈Finset.range (a1+1),C ((Nat.choose a1 l:F)*(x0 ^ 2) ^ (a1-l))*X ^ (2*l))*
     (∑ m∈Finset.range (b1+1),C (C ((Nat.choose b1 m:F)*(y0 ^ 2) ^ (b1-m)))*X ^ (2*m))=
     ∑ m∈Finset.range (b1+1),
      C ((∑ l∈Finset.range (a1+1),
        C (WZ ⟨(0,1,b1,a1),he⟩*x0*(Nat.choose a1 l:F)*(x0 ^ 2) ^ (a1-l)*
         ((Nat.choose b1 m:F)*(y0 ^ 2) ^ (b1-m)))*X ^ (2*l))+
        (∑ l∈Finset.range (a1+1),
        C (WZ ⟨(0,1,b1,a1),he⟩*(Nat.choose a1 l:F)*(x0 ^ 2) ^ (a1-l)*
         ((Nat.choose b1 m:F)*(y0 ^ 2) ^ (b1-m)))*X ^ (2*l+1)))*X ^ (2*m) by
    rw[Finset.mul_sum];apply Finset.sum_congr rfl;intro m _
    rw[<-mul_assoc,<-map_mul,<-map_mul,<-map_mul,<-Finset.sum_add_distrib]
    congr 1;congr 1
    rw[show C (WZ ⟨(0,1,b1,a1),he⟩)*(C x0+X)*
     (∑ l∈Finset.range (a1+1),C ((Nat.choose a1 l:F)*(x0 ^ 2) ^ (a1-l))*X ^ (2*l))*
     C ((Nat.choose b1 m:F)*(y0 ^ 2) ^ (b1-m))=
     ∑ l∈Finset.range (a1+1),
      (C (WZ ⟨(0,1,b1,a1),he⟩)*(C x0+X)*
       (C ((Nat.choose a1 l:F)*(x0 ^ 2) ^ (a1-l))*X ^ (2*l))*
       C ((Nat.choose b1 m:F)*(y0 ^ 2) ^ (b1-m))) by
     rw[Finset.mul_sum,Finset.sum_mul]]
    apply Finset.sum_congr rfl;intro l _
    rw[pow_succ];simp only[map_mul];ring]
   rw[udi,udi];simp_rw[coeff_C_mul_X_pow]
   split_ifs with hij1 hij2
   .rcases hij1 with ⟨hi,hj⟩
    by_cases hm:j/2<b1+1
    .rw[Finset.sum_eq_single (j/2)]
     .rw[if_pos (by omega),coeff_add,udi,udi]
      have LI:(∑ l∈Finset.range (a1+1),(C (WZ ⟨(0,1,b1,a1),he⟩*
        (Nat.choose a1 l:F)*(x0 ^ 2) ^ (a1-l)*
        ((Nat.choose b1 (j/2):F)*(y0 ^ 2) ^ (b1-j/2)))*X ^ (2*l+1)).coeff i)=0:=by
       apply Finset.sum_eq_zero;intro l _;rw[coeff_C_mul_X_pow,if_neg (by omega)]
      rw[LI,add_zero]
      by_cases hl:i/2<a1+1
      .rw[Finset.sum_eq_single (i/2)]
       .rw[coeff_C_mul_X_pow,if_pos (by omega)]
       .intro l _ UA;rw[coeff_C_mul_X_pow,if_neg (by omega)]
       .intro hnot;exact absurd (Finset.mem_range.mpr hl) hnot
      .rw[Nat.choose_eq_zero_of_lt (n:=a1) (k:=i/2) (by omega)];simp only[Nat.cast_zero,mul_zero,zero_mul]
       apply Finset.sum_eq_zero;intro l hl';have:=Finset.mem_range.mp hl';rw[coeff_C_mul_X_pow,if_neg (by omega)]
     .intro m _ UA;rw[if_neg (by omega),coeff_zero]
     .intro hnot;exact absurd (Finset.mem_range.mpr hm) hnot
    .rw[Nat.choose_eq_zero_of_lt (n:=b1) (k:=j/2) (by omega)];simp only[Nat.cast_zero,zero_mul,mul_zero]
     apply Finset.sum_eq_zero;intro m hm';have:=Finset.mem_range.mp hm';rw[if_neg (by omega),coeff_zero]
   .rcases hij2 with ⟨hi,hj⟩
    by_cases hm:j/2<b1+1
    .rw[Finset.sum_eq_single (j/2)]
     .rw[if_pos (by omega),coeff_add,udi,udi]
      have L5:(∑ l∈Finset.range (a1+1),(C (WZ ⟨(0,1,b1,a1),he⟩*x0*
        (Nat.choose a1 l:F)*(x0 ^ 2) ^ (a1-l)*
        ((Nat.choose b1 (j/2):F)*(y0 ^ 2) ^ (b1-j/2)))*X ^ (2*l)).coeff i)=0:=by
       apply Finset.sum_eq_zero;intro l _;rw[coeff_C_mul_X_pow,if_neg (by omega)]
      rw[L5,zero_add]
      by_cases hl:i/2<a1+1
      .rw[Finset.sum_eq_single (i/2)]
       .rw[coeff_C_mul_X_pow,if_pos (by omega)]
       .intro l _ UA;rw[coeff_C_mul_X_pow,if_neg (by omega)]
       .intro hnot;exact absurd (Finset.mem_range.mpr hl) hnot
      .rw[Nat.choose_eq_zero_of_lt (n:=a1) (k:=i/2) (by omega)];simp only[Nat.cast_zero,mul_zero,zero_mul]
       apply Finset.sum_eq_zero;intro l hl';have:=Finset.mem_range.mp hl';rw[coeff_C_mul_X_pow,if_neg (by omega)]
     .intro m _ UA;rw[if_neg (by omega),coeff_zero]
     .intro hnot;exact absurd (Finset.mem_range.mpr hm) hnot
    .rw[Nat.choose_eq_zero_of_lt (n:=b1) (k:=j/2) (by omega)];simp only[Nat.cast_zero,zero_mul,mul_zero]
     apply Finset.sum_eq_zero;intro m hm';have:=Finset.mem_range.mp hm';rw[if_neg (by omega),coeff_zero]
   .apply Finset.sum_eq_zero;intro m _;rw[if_neg (by omega),coeff_zero]
  .simp only[true_and,false_and,zero_ne_one,one_ne_zero,and_false,↓reduceIte]
   unfold VZ;simp
 constructor
 .intro i j hij
  rw[DD8]
  split_ifs with h1 h2
  .exact GUw (i/2) (j/2) (by omega)
  .exact GU1 (i/2) (j/2) (by omega)
  .rfl
 .intro i j hij
  rw[DZh]
  split_ifs with h1 h2
  .exact EqR (i/2) (j/2) (by omega)
  .exact GU1 (i/2) (j/2) (by omega)
  .rfl
noncomputable def Dzn (F:Type*) [Field F] [Fintype F] [CharP F 2]:F ≃+*F:=
 RingEquiv.ofBijective (frobenius F 2)
  ((Fintype.bijective_iff_injective_and_card (frobenius F 2)).mpr
   ⟨frobenius_inj F 2,rfl⟩)
lemma G2c {F:Type*} [Field F] [Fintype F] [CharP F 2] (a:F):
  ((Dzn F).symm a) ^ 2=a:=by
 have h:=(Dzn F).apply_symm_apply a
 change frobenius F 2 ((Dzn F).symm a)=a at h
 rwa [frobenius_def] at h

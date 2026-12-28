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
def YMu (m w i:ℕ):ℕ :=
 (m-w*i)-(m-w*(i+1))
lemma zqs (m w k:ℕ) :
  ∑ i∈Finset.range k,YMu m w i=m-(m-w*k):=by
 induction k with
 | zero => simp[YMu]
 | succ k ih =>
   rw[Finset.sum_range_succ,ih]
   unfold YMu
   have h1:m-w*(k+1)<=m-w*k:=Nat.sub_le_sub_left (Nat.mul_le_mul_left w (Nat.le_succ k)) m
   have h2:m-w*k<=m:=Nat.sub_le m (w*k)
   omega
lemma zqr (m w k:ℕ) :
  m-w*k + ∑ i∈Finset.range k,YMu m w i=m:=by
 rw[zqs]
 have:m-w*k<=m:=Nat.sub_le m (w*k)
 omega
def u3n (df mf dg mg w:ℕ):List ℕ :=
 let gf:List ℕ:=(List.range df).flatMap fun i => List.replicate dg (YMu mf w i)
 let gg:List ℕ:=(List.range dg).flatMap fun j => List.replicate df (YMu mg w j)
 (gf ++ gg).mergeSort (· >= ·)
def uk7 (df mf dg mg w:ℕ):ℕ :=
 if df=0 then dg*mf
 else if dg=0 then df*mg
 else dg*mf+df*mg-((u3n df mf dg mg w).take (df*dg)).sum
def ug0 (df mf dg mg:ℕ):ℕ :=
 if df=0 then dg*mf
 else if dg=0 then df*mg
 else dg*mf+df*mg+(df-mf)*(dg-mg)-df*dg
private lemma a8 {α β:Type*} {l:List α} {f g:α ->List β}
  (h:∀ x∈l,(f x).Sublist (g x)):(l.flatMap f).Sublist (l.flatMap g):=by
 induction l with
 | nil => simp
 | cons x xs ih =>
   simp only[List.flatMap_cons]
   exact (h x (by simp)).append (ih fun y hy => h y (by simp[hy]))
private lemma a7 (n:ℕ) (f:ℕ -> ℕ) :
  ((List.range n).map f).sum = ∑ i∈Finset.range n,f i:=by
 induction n with
 | zero => simp
 | succ n ih =>
   rw[List.range_succ,List.map_append,List.sum_append,ih,Finset.sum_range_succ]
   simp
private lemma a9 {α:Type*} (l:List α) (f:α ->List ℕ) :
  (l.flatMap f).sum=(l.map fun x => (f x).sum).sum:=by
 induction l with
 | nil => simp
 | cons x xs ih =>
   simp[List.flatMap_cons,List.sum_append,ih]
lemma YN5 {s l:List ℕ} (hsub:s.Sublist l) :
  s.sum<=((l.mergeSort (· >= ·)).take s.length).sum:=by
 have ao:(l.mergeSort (· >= ·)).Perm l:=List.mergeSort_perm l (· >= ·)
 have ak:(l.mergeSort (· >= ·)).Pairwise (· >= ·):=
  List.pairwise_mergeSort' (· >= ·) l
 have ap:∀ (L:List ℕ),L.Pairwise (· >= ·) →
   ∀ (S:Multiset ℕ),S<=(L:Multiset ℕ)->S.sum<=(L.take (Multiset.card S)).sum:=by
  intro L hL
  induction L with
  | nil =>
    intro S hS
    have:S=0:=Multiset.le_zero.mp hS
    simp[this]
  | cons a t ih =>
    intro S hS
    have ht:t.Pairwise (· >= ·):=(List.pairwise_cons.mp hL).2
    have ha:∀ x∈t,a>=x:=(List.pairwise_cons.mp hL).1
    by_cases hS0:S=0
    ·simp[hS0]
    ·by_cases haS:a∈S
     ·obtain ⟨S',rfl⟩:=Multiset.exists_cons_of_mem haS
      have hS'le:S'<=(t:Multiset ℕ):=by
       rw[← Multiset.cons_le_cons_iff a]
       exact hS
      have ab:Multiset.card (a ::ₘ S')=Multiset.card S'+1:=Multiset.card_cons a S'
      rw[ab,List.take_succ_cons,List.sum_cons,Multiset.sum_cons]
      exact Nat.add_le_add_left (ih ht S' hS'le) a
     ·obtain ⟨b,hb⟩:=Multiset.exists_mem_of_ne_zero hS0
      obtain ⟨S',rfl⟩:=Multiset.exists_cons_of_mem hb
      have ai:b ::ₘ S'<=(t:Multiset ℕ):=by
       have al:∀ x,Multiset.count x (b ::ₘ S')<=Multiset.count x (t:Multiset ℕ):=by
        intro x
        have am:=Multiset.le_iff_count.mp hS x
        change Multiset.count x (b ::ₘ S')<=Multiset.count x (a ::ₘ (t:Multiset ℕ)) at am
        by_cases hxa:x=a
        ·subst hxa
         have h0:Multiset.count x (b ::ₘ S')=0:=Multiset.count_eq_zero.mpr haS
         omega
        ·rw[Multiset.count_cons_of_ne hxa] at am
         exact am
       exact Multiset.le_iff_count.mpr al
      have hS'le_t:S'<=(t:Multiset ℕ):=(Multiset.le_cons_self S' b).trans ai
      have aj:b∈t:=by
       have:b∈(t:Multiset ℕ):=Multiset.mem_of_le ai (Multiset.mem_cons_self b S')
       simpa using this
      have aq:b<=a:=ha b aj
      have ab:Multiset.card (b ::ₘ S')=Multiset.card S'+1:=Multiset.card_cons b S'
      rw[ab,List.take_succ_cons,List.sum_cons,Multiset.sum_cons]
      exact Nat.add_le_add aq (ih ht S' hS'le_t)
 have al:(s:Multiset ℕ)<=((l.mergeSort (· >= ·)):Multiset ℕ):=by
  rw[Multiset.coe_eq_coe.mpr ao]
  exact Multiset.coe_le.mpr hsub.subperm
 simpa using ap (l.mergeSort (· >= ·)) ak (s:Multiset ℕ) al
theorem zqt (df mf dg mg w:ℕ)
  (ir:Fin dg-> ℕ) (jr:Fin df-> ℕ)
  (hi:∀ r,ir r<=df) (hj:∀ r',jr r'<=dg)
  (ap:(∑ r:Fin dg,ir r)+(∑ r':Fin df,jr r')=df*dg) :
  uk7 df mf dg mg w<=
   (∑ r:Fin dg,(mf-w*ir r))+(∑ r':Fin df,(mg-w*jr r')):=by
 by_cases hdf:df=0
 ·subst hdf
  simp only[uk7,↓reduceIte,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  have av:∀ r:Fin dg,ir r=0:=fun r => Nat.eq_zero_of_le_zero (hi r)
  simp[av]
 by_cases hdg:dg=0
 ·subst hdg
  simp only[uk7,hdf,↓reduceIte,Finset.univ_eq_empty,Finset.sum_empty,zero_add]
  have aq:∀ r':Fin df,jr r'=0:=fun r' => Nat.eq_zero_of_le_zero (hj r')
  simp[aq]
 unfold uk7
 simp only[hdf,hdg,↓reduceIte]
 have hEqF:(∑ r:Fin dg,(mf-w*ir r)) +
   (∑ r:Fin dg,∑ u∈Finset.range (ir r),YMu mf w u)=dg*mf:=by
  rw[← Finset.sum_add_distrib]
  simp_rw[zqr]
  simp
 have hEqG:(∑ r':Fin df,(mg-w*jr r')) +
   (∑ r':Fin df,∑ v∈Finset.range (jr r'),YMu mg w v)=df*mg:=by
  rw[← Finset.sum_add_distrib]
  simp_rw[zqr]
  simp
 let sF:List ℕ:=(List.range df).flatMap fun u =>
  List.replicate ((Finset.univ.filter fun r:Fin dg => u < ir r).card) (YMu mf w u)
 let sG:List ℕ:=(List.range dg).flatMap fun v =>
  List.replicate ((Finset.univ.filter fun r':Fin df => v<jr r').card) (YMu mg w v)
 let gF:List ℕ:=(List.range df).flatMap fun u => List.replicate dg (YMu mf w u)
 let gG:List ℕ:=(List.range dg).flatMap fun v => List.replicate df (YMu mg w v)
 have ao:sF.Sublist gF:=a8 fun u _ =>
  (List.replicate_sublist_replicate _).mpr (by
   have:=Finset.card_le_univ (Finset.univ.filter fun r:Fin dg => u < ir r)
   simpa using this)
 have al:sG.Sublist gG:=a8 fun v _ =>
  (List.replicate_sublist_replicate _).mpr (by
   have:=Finset.card_le_univ (Finset.univ.filter fun r':Fin df => v<jr r')
   simpa using this)
 have hsub:(sF ++ sG).Sublist (gF ++ gG):=ao.append al
 have ai:sF.length = ∑ r:Fin dg,ir r:=by
  have h1:sF.length = ∑ u∈Finset.range df,(Finset.univ.filter fun r:Fin dg => u < ir r).card:=by
   simp only[sF,List.length_flatMap,List.length_replicate]
   exact a7 df _
  rw[h1]
  simp_rw[Finset.card_filter]
  rw[Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  have:(∑ u∈Finset.range df,if u < ir r then 1 else 0)=(Finset.range (ir r)).card:=by
   rw[← Finset.card_filter]
   congr 1
   ext u
   simp only[Finset.mem_filter,Finset.mem_range]
   constructor
   ·intro h;exact h.2
   ·intro h;exact ⟨lt_of_lt_of_le h (hi r),h⟩
  rw[this,Finset.card_range]
 have aj:sG.length = ∑ r':Fin df,jr r':=by
  have h1:sG.length = ∑ v∈Finset.range dg,(Finset.univ.filter fun r':Fin df => v<jr r').card:=by
   simp only[sG,List.length_flatMap,List.length_replicate]
   exact a7 dg _
  rw[h1]
  simp_rw[Finset.card_filter]
  rw[Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r' _
  have:(∑ v∈Finset.range dg,if v<jr r' then 1 else 0)=(Finset.range (jr r')).card:=by
   rw[← Finset.card_filter]
   congr 1
   ext v
   simp only[Finset.mem_filter,Finset.mem_range]
   constructor
   ·intro h;exact h.2
   ·intro h;exact ⟨lt_of_lt_of_le h (hj r'),h⟩
  rw[this,Finset.card_range]
 have ak:sF.sum = ∑ r:Fin dg,∑ u∈Finset.range (ir r),YMu mf w u:=by
  have h1:sF.sum = ∑ u∈Finset.range df,
    (Finset.univ.filter fun r:Fin dg => u < ir r).card*YMu mf w u:=by
   rw[show sF.sum=((List.range df).map fun u =>
      (List.replicate ((Finset.univ.filter fun r:Fin dg => u < ir r).card) (YMu mf w u)).sum).sum from
     a9 _ _]
   simp only[List.sum_replicate,smul_eq_mul]
   exact a7 df _
  rw[h1]
  have h2:∀ u,(Finset.univ.filter fun r:Fin dg => u < ir r).card*YMu mf w u =
    ∑ r:Fin dg,if u < ir r then YMu mf w u else 0:=by
   intro u
   rw[← Finset.sum_filter,Finset.sum_const,smul_eq_mul]
  simp_rw[h2]
  rw[Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw[← Finset.sum_filter]
  congr 1
  ext u
  simp only[Finset.mem_filter,Finset.mem_range]
  exact ⟨fun h => h.2,fun h => ⟨lt_of_lt_of_le h (hi r),h⟩⟩
 have am:sG.sum = ∑ r':Fin df,∑ v∈Finset.range (jr r'),YMu mg w v:=by
  have h1:sG.sum = ∑ v∈Finset.range dg,
    (Finset.univ.filter fun r':Fin df => v<jr r').card*YMu mg w v:=by
   rw[show sG.sum=((List.range dg).map fun v =>
      (List.replicate ((Finset.univ.filter fun r':Fin df => v<jr r').card) (YMu mg w v)).sum).sum from
     a9 _ _]
   simp only[List.sum_replicate,smul_eq_mul]
   exact a7 dg _
  rw[h1]
  have h2:∀ v,(Finset.univ.filter fun r':Fin df => v<jr r').card*YMu mg w v =
    ∑ r':Fin df,if v<jr r' then YMu mg w v else 0:=by
   intro v
   rw[← Finset.sum_filter,Finset.sum_const,smul_eq_mul]
  simp_rw[h2]
  rw[Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r' _
  rw[← Finset.sum_filter]
  congr 1
  ext v
  simp only[Finset.mem_filter,Finset.mem_range]
  exact ⟨fun h => h.2,fun h => ⟨lt_of_lt_of_le h (hj r'),h⟩⟩
 have ab:=YN5 hsub
 rw[List.length_append,ai,aj,ap,List.sum_append,ak,am] at ab
 change (∑ r:Fin dg,∑ u∈Finset.range (ir r),YMu mf w u) +
   (∑ r':Fin df,∑ v∈Finset.range (jr r'),YMu mg w v)<=
   ((u3n df mf dg mg w).take (df*dg)).sum at ab
 omega
theorem YN1 {R:Type*} [CommRing R] (t:R)
  (f g:R[X]) (df mf dg mg w:ℕ)
  (hfd:f.natDegree<=df) (hgd:g.natDegree<=dg)
  (hf:∀ i,t ^ (mf-w*i)∣f.coeff i)
  (hg:∀ j,t ^ (mg-w*j)∣g.coeff j) :
  t ^ uk7 df mf dg mg w∣Polynomial.resultant f g df dg:=by
 classical
 rw[Polynomial.resultant,Matrix.det_apply]
 apply Finset.dvd_sum
 intro σ _
 rw[Units.smul_def,zsmul_eq_mul]
 apply dvd_mul_of_dvd_right
 by_cases hzero:∃ j:Fin (df+dg),Polynomial.sylvester f g df dg (σ j) j=0
 ·obtain ⟨j,hj⟩:=hzero
  have h0:(∏ i:Fin (df+dg),Polynomial.sylvester f g df dg (σ i) i)=0:=
   Finset.prod_eq_zero (Finset.mem_univ j) hj
  rw[h0]
  exact dvd_zero _
 ·push Not at hzero
  let jr:Fin df-> ℕ:=fun r' => (σ (Fin.castAdd dg r')).val-r'.val
  let ir:Fin dg-> ℕ:=fun r => (σ (Fin.natAdd df r)).val-r.val
  have ab :
   (∀ r':Fin df,r'.val<=(σ (Fin.castAdd dg r')).val/\
    (σ (Fin.castAdd dg r')).val<=r'.val+dg/\
    Polynomial.sylvester f g df dg (σ (Fin.castAdd dg r')) (Fin.castAdd dg r')=g.coeff (jr r'))/\
   (∀ r:Fin dg,r.val<=(σ (Fin.natAdd df r)).val/\
    (σ (Fin.natAdd df r)).val<=r.val+df/\
    Polynomial.sylvester f g df dg (σ (Fin.natAdd df r)) (Fin.natAdd df r)=f.coeff (ir r)):=by
   constructor
   ·intro r'
    have aj:=hzero (Fin.castAdd dg r')
    simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_left,Set.mem_Icc] at aj ⊢
    split_ifs at aj ⊢ with hc
    ·exact ⟨hc.1,hc.2,rfl⟩
    ·exact absurd rfl aj
   ·intro r
    have aj:=hzero (Fin.natAdd df r)
    simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_right,Set.mem_Icc] at aj ⊢
    split_ifs at aj ⊢ with hc
    ·exact ⟨hc.1,hc.2,rfl⟩
    ·exact absurd rfl aj
  have hi:∀ r,ir r<=df:=fun r => by
   have h1:=(ab.2 r).1;have h2:=(ab.2 r).2.1;dsimp[ir];omega
  have hj:∀ r',jr r'<=dg:=fun r' => by
   have h1:=(ab.1 r').1;have h2:=(ab.1 r').2.1;dsimp[jr];omega
  have ao:(∑ r:Fin dg,ir r)+(∑ r':Fin df,jr r')=df*dg:=by
   have hperm_sum : ∑ k:Fin (df+dg),(σ k).val = ∑ k:Fin (df+dg),k.val:=
    Equiv.sum_comp σ (fun k:Fin (df+dg) => k.val)
   have hsplit_σ : ∑ k:Fin (df+dg),(σ k).val =
     (∑ r':Fin df,(σ (Fin.castAdd dg r')).val) +
     (∑ r:Fin dg,(σ (Fin.natAdd df r)).val):=Fin.sum_univ_add _
   have hsplit_id : ∑ k:Fin (df+dg),k.val =
     (∑ r':Fin df,r'.val)+(∑ r:Fin dg,(df+r.val)):=by
    rw[Fin.sum_univ_add];rfl
   have hG:(∑ r':Fin df,jr r')+(∑ r':Fin df,r'.val) =
     ∑ r':Fin df,(σ (Fin.castAdd dg r')).val:=by
    rw[← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro r' _
    have h1:=(ab.1 r').1;dsimp[jr];omega
   have hF:(∑ r:Fin dg,ir r)+(∑ r:Fin dg,r.val) =
     ∑ r:Fin dg,(σ (Fin.natAdd df r)).val:=by
    rw[← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro r _
    have h1:=(ab.2 r).1;dsimp[ir];omega
   have hadd_id : ∑ r:Fin dg,(df+r.val)=dg*df + ∑ r:Fin dg,r.val:=by
    rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
   have hcomm:dg*df=df*dg:=mul_comm dg df
   omega
  have ai:t ^ ((∑ r:Fin dg,(mf-w*ir r))+(∑ r':Fin df,(mg-w*jr r'))) ∣
    ∏ j:Fin (df+dg),Polynomial.sylvester f g df dg (σ j) j:=by
   rw[Fin.prod_univ_add,add_comm,pow_add,← Finset.prod_pow_eq_pow_sum,← Finset.prod_pow_eq_pow_sum]
   apply mul_dvd_mul
   ·apply Finset.prod_dvd_prod_of_dvd
    intro r' _
    simpa [(ab.1 r').2.2] using hg (jr r')
   ·apply Finset.prod_dvd_prod_of_dvd
    intro r _
    simpa [(ab.2 r).2.2] using hf (ir r)
  exact (pow_dvd_pow t (zqt df mf dg mg w ir jr hi hj ao)).trans ai
theorem zqu {R:Type*} [CommRing R] (t:R)
  (f g:R[X]) (df mf dg mg:ℕ)
  (hfd:f.natDegree<=df) (hgd:g.natDegree<=dg)
  (hf:∀ i,t ^ (mf-i)∣f.coeff i)
  (hg:∀ j,t ^ (mg-j)∣g.coeff j) :
  t ^ ug0 df mf dg mg∣Polynomial.resultant f g df dg:=by
 classical
 rw[Polynomial.resultant,Matrix.det_apply]
 apply Finset.dvd_sum
 intro σ _
 rw[Units.smul_def,zsmul_eq_mul]
 apply dvd_mul_of_dvd_right
 by_cases hzero:∃ j:Fin (df+dg),Polynomial.sylvester f g df dg (σ j) j=0
 ·obtain ⟨j,hj⟩:=hzero
  have h0:(∏ i:Fin (df+dg),Polynomial.sylvester f g df dg (σ i) i)=0:=
   Finset.prod_eq_zero (Finset.mem_univ j) hj
  rw[h0]
  exact dvd_zero _
 ·push Not at hzero
  let jr:Fin df-> ℕ:=fun r' => (σ (Fin.castAdd dg r')).val-r'.val
  let ir:Fin dg-> ℕ:=fun r => (σ (Fin.natAdd df r)).val-r.val
  have ab :
   (∀ r':Fin df,r'.val<=(σ (Fin.castAdd dg r')).val/\
    (σ (Fin.castAdd dg r')).val<=r'.val+dg/\
    Polynomial.sylvester f g df dg (σ (Fin.castAdd dg r')) (Fin.castAdd dg r')=g.coeff (jr r'))/\
   (∀ r:Fin dg,r.val<=(σ (Fin.natAdd df r)).val/\
    (σ (Fin.natAdd df r)).val<=r.val+df/\
    Polynomial.sylvester f g df dg (σ (Fin.natAdd df r)) (Fin.natAdd df r)=f.coeff (ir r)):=by
   constructor
   ·intro r'
    have al:=hzero (Fin.castAdd dg r')
    simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_left,Set.mem_Icc] at al ⊢
    split_ifs at al ⊢ with hc
    ·exact ⟨hc.1,hc.2,rfl⟩
    ·exact absurd rfl al
   ·intro r
    have al:=hzero (Fin.natAdd df r)
    simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_right,Set.mem_Icc] at al ⊢
    split_ifs at al ⊢ with hc
    ·exact ⟨hc.1,hc.2,rfl⟩
    ·exact absurd rfl al
  have aZ:(∑ r:Fin dg,ir r)+(∑ r':Fin df,jr r')=df*dg:=by
   have hperm_sum : ∑ k:Fin (df+dg),(σ k).val = ∑ k:Fin (df+dg),k.val:=
    Equiv.sum_comp σ (fun k:Fin (df+dg) => k.val)
   have hsplit_σ : ∑ k:Fin (df+dg),(σ k).val =
     (∑ r':Fin df,(σ (Fin.castAdd dg r')).val) +
     (∑ r:Fin dg,(σ (Fin.natAdd df r)).val):=Fin.sum_univ_add _
   have hsplit_id : ∑ k:Fin (df+dg),k.val =
     (∑ r':Fin df,r'.val)+(∑ r:Fin dg,(df+r.val)):=by
    rw[Fin.sum_univ_add];rfl
   have hG:(∑ r':Fin df,jr r')+(∑ r':Fin df,r'.val) =
     ∑ r':Fin df,(σ (Fin.castAdd dg r')).val:=by
    rw[← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro r' _
    have h1:=(ab.1 r').1;dsimp[jr];omega
   have hF:(∑ r:Fin dg,ir r)+(∑ r:Fin dg,r.val) =
     ∑ r:Fin dg,(σ (Fin.natAdd df r)).val:=by
    rw[← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro r _
    have h1:=(ab.2 r).1;dsimp[ir];omega
   have hadd_id : ∑ r:Fin dg,(df+r.val)=dg*df + ∑ r:Fin dg,r.val:=by
    rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
   have hcomm:dg*df=df*dg:=mul_comm dg df
   omega
  have aC:t ^ ((∑ r:Fin dg,(mf-ir r))+(∑ r':Fin df,(mg-jr r'))) ∣
    ∏ j:Fin (df+dg),Polynomial.sylvester f g df dg (σ j) j:=by
   rw[Fin.prod_univ_add,add_comm,pow_add,← Finset.prod_pow_eq_pow_sum,← Finset.prod_pow_eq_pow_sum]
   apply mul_dvd_mul
   ·apply Finset.prod_dvd_prod_of_dvd;intro r' _
    simpa [(ab.1 r').2.2] using hg (jr r')
   ·apply Finset.prod_dvd_prod_of_dvd;intro r _
    simpa [(ab.2 r).2.2] using hf (ir r)
  have aY:ug0 df mf dg mg<=(∑ r:Fin dg,(mf-ir r))+(∑ r':Fin df,(mg-jr r')):=by
   by_cases hdf:df=0
   ·subst hdf;simp only[ug0,↓reduceIte,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    have ba:∀ r:Fin dg,ir r=0:=fun r => by
     have h1:=(ab.2 r).1;have h2:=(ab.2 r).2.1;dsimp[ir];omega
    simp[ba]
   by_cases hdg:dg=0
   ·subst hdg;simp only[ug0,hdf,↓reduceIte,Finset.univ_eq_empty,Finset.sum_empty,zero_add]
    have bl:∀ r':Fin df,jr r'=0:=fun r' => by
     have h1:=(ab.1 r').1
     have h2:=(ab.1 r').2.1
     change (σ (Fin.castAdd 0 r')).val-r'.val=0
     omega
    simp[bl]
   unfold ug0;simp only[hdf,hdg,↓reduceIte]
   have ai:((∑ r:Fin dg,(mf-ir r))+(∑ r':Fin df,(mg-jr r')):ℤ) =
     (dg*mf+df*mg-df*dg:ℤ) +
     ((∑ r:Fin dg,(ir r-mf))+(∑ r':Fin df,(jr r' - mg)):ℤ):=by
    have hF:(∑ r:Fin dg,((mf-ir r:ℕ):ℤ))-(∑ r:Fin dg,((ir r-mf:ℕ):ℤ)) =
      (dg:ℤ)*mf - ∑ r:Fin dg,(ir r:ℤ):=by
     rw[← Finset.sum_sub_distrib]
     have:∀ r:Fin dg,((mf-ir r:ℕ):ℤ)-((ir r-mf:ℕ):ℤ)=(mf:ℤ)-ir r:=fun r => by omega
     simp_rw[this,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hG:(∑ r':Fin df,((mg-jr r':ℕ):ℤ))-(∑ r':Fin df,((jr r' - mg:ℕ):ℤ)) =
      (df:ℤ)*mg - ∑ r':Fin df,(jr r':ℤ):=by
     rw[← Finset.sum_sub_distrib]
     have:∀ r':Fin df,((mg-jr r':ℕ):ℤ)-((jr r' - mg:ℕ):ℤ)=(mg:ℤ)-jr r':=fun r' => by omega
     simp_rw[this,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have aF:(∑ r:Fin dg,(ir r:ℤ))+(∑ r':Fin df,(jr r':ℤ))=(df:ℤ)*dg:=by
     exact_mod_cast aZ
    push_cast at hF hG ⊢;linarith only[hF,hG,aF]
   by_cases hsmall:mf<df/\mg<dg
   ·rcases hsmall with ⟨hmf,hmg⟩
    let a:=df-mf
    let b:=dg-mg
    let Aset:=Finset.univ.filter fun r':Fin df => mf+mg<=(σ (Fin.castAdd dg r')).val
    let Bset:=Finset.univ.filter fun r:Fin dg => mf+mg<=(σ (Fin.natAdd df r)).val
    let Top:=Finset.univ.filter fun i:Fin (df+dg) => mf+mg<=i.val
    have aD:Top.card=a+b:=by
     have:Top=(Finset.Ico (mf+mg) (df+dg)).attach.image (fun x => ⟨x.1,(Finset.mem_Ico.mp x.2).2⟩):=by
      ext i;simp only[Top,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image,
       Finset.mem_attach,true_and,Subtype.exists,Finset.mem_Ico]
      constructor
      ·intro h;exact ⟨i.val,⟨h,i.isLt⟩,rfl⟩
      ·rintro ⟨v,⟨hv,_⟩,rfl⟩;exact hv
     rw[this,Finset.card_image_of_injective _ (fun x y h => Subtype.ext (congrArg Fin.val h)),
      Finset.card_attach,Nat.card_Ico];omega
    have ak:2*(∑ i∈Top,i.val)=(a+b)*(2*(mf+mg)+(a+b)-1):=by
     have a_ : ∑ i∈Top,i.val = ∑ t∈Finset.range (a+b),(mf+mg+t):=by
      refine Finset.sum_bij (fun i _ => i.val-(mf+mg)) ?_ ?_ ?_ ?_
      ·intro i hi;rw[Finset.mem_range];have h1:=(Finset.mem_filter.mp hi).2;dsimp only[a,b];omega
      ·intro i1 hi1 i2 hi2 h;apply Fin.ext
       have h1:=(Finset.mem_filter.mp hi1).2;have h2:=(Finset.mem_filter.mp hi2).2;omega
      ·intro t ht;rw[Finset.mem_range] at ht
       refine ⟨⟨mf+mg+t,by dsimp only[a,b] at ht;omega⟩,?_,by simp⟩
       exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp⟩
      ·intro i hi;have h1:=(Finset.mem_filter.mp hi).2;omega
     rw[a_,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,smul_eq_mul]
     have aw:2 * ∑ t∈Finset.range (a+b),t=(a+b)*(a+b-1):=by
      have:=Finset.sum_range_id_mul_two (a+b);linarith only[this]
     have h1:1<=a+b:=by dsimp only[a,b];omega
     have h2:1<=2*(mf+mg)+(a+b):=by omega
     zify [h1,h2] at aw ⊢
     nlinarith only[aw]
    let Pre:=Finset.univ.filter fun j:Fin (df+dg) => mf+mg<=(σ j).val
    have aA:Pre=Aset.image (Fin.castAdd dg) ∪ Bset.image (Fin.natAdd df):=by
     ext j;induction j using Fin.addCases with
     | left r' =>
       simp only[Pre,Aset,Bset,Finset.mem_union,Finset.mem_image,Finset.mem_filter,
        Finset.mem_univ,true_and]
       constructor
       ·intro h;left;exact ⟨r',h,rfl⟩
       ·rintro (⟨r'',hr'',heq⟩|⟨r,_,heq⟩)
        ·have:r''=r':=Fin.castAdd_injective df dg heq;subst this;exact hr''
        ·exfalso;have:=congrArg Fin.val heq;simp at this;omega
     | right r =>
       simp only[Pre,Aset,Bset,Finset.mem_union,Finset.mem_image,Finset.mem_filter,
        Finset.mem_univ,true_and]
       constructor
       ·intro h;right;exact ⟨r,h,rfl⟩
       ·rintro (⟨r',_,heq⟩|⟨r'',hr'',heq⟩)
        ·exfalso;have:=congrArg Fin.val heq;simp at this;omega
        ·have:r''=r:=Fin.natAdd_injective dg df heq;subst this;exact hr''
    have ao:Disjoint (Aset.image (Fin.castAdd dg)) (Bset.image (Fin.natAdd df)):=by
     rw[Finset.disjoint_left];intro j h1 h2
     rcases Finset.mem_image.mp h1 with ⟨r',_,rfl⟩
     rcases Finset.mem_image.mp h2 with ⟨r,_,heq⟩
     have:=congrArg Fin.val heq;simp at this;omega
    have aG:Pre.card=Aset.card+Bset.card:=by
     rw[aA,Finset.card_union_of_disjoint ao,
      Finset.card_image_of_injective _ (Fin.castAdd_injective df dg),
      Finset.card_image_of_injective _ (Fin.natAdd_injective dg df)]
    have aq:Pre.image σ=Top:=by
     ext i;simp only[Pre,Top,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
     constructor
     ·rintro ⟨j,hj,rfl⟩;exact hj
     ·intro hi;exact ⟨σ.symm i,by simpa using hi,by simp⟩
    have bf:Aset.card+Bset.card=a+b:=by
     rw[← aG,← Finset.card_image_of_injective Pre σ.injective,aq,aD]
    have aL:(∑ r'∈Aset,(σ (Fin.castAdd dg r')).val) +
      (∑ r∈Bset,(σ (Fin.natAdd df r)).val) = ∑ i∈Top,i.val:=by
     rw[← aq,Finset.sum_image (fun _ _ _ _ h => σ.injective h),aA,
      Finset.sum_union ao,
      Finset.sum_image (fun _ _ _ _ h => Fin.castAdd_injective df dg h),
      Finset.sum_image (fun _ _ _ _ h => Fin.natAdd_injective dg df h)]
    have aj:∀ (n:ℕ) (S:Finset (Fin n)),
      2*(∑ x∈S,x.val)+S.card*(S.card+1)<=2*S.card*n:=by
     intro n S
     have aQ : ∑ t∈Finset.range S.card,t<= ∑ x∈S,(n-1-x.val):=by
      have hT:(S.image (fun x:Fin n => n-1-x.val)).card=S.card:=
       Finset.card_image_of_injective _ (fun x y h => Fin.ext (by omega))
      have ap : ∑ y∈S.image (fun x:Fin n => n-1-x.val),y = ∑ x∈S,(n-1-x.val):=
       Finset.sum_image (fun x _ y _ h => Fin.ext (by omega))
      rw[← ap]
      generalize hU:S.image (fun x:Fin n => n-1-x.val)=U
      rw[hU] at hT;rw[← hT]
      clear hT ap hU S n
      induction U using Finset.strongInduction with
      | H U ih =>
        by_cases hU0:U = ∅
        ·subst hU0;simp
        ·have al:U.Nonempty:=Finset.nonempty_iff_ne_empty.mpr hU0
         let m:=U.max' al
         have hm:m∈U:=Finset.max'_mem U al
         let U':=U.erase m
         have hsub:U' ⊂ U:=Finset.erase_ssubset hm
         have aR:U.card=U'.card+1:=(Finset.card_erase_add_one hm).symm
         have bt:U'.card<=m:=by
          have aB:U' ⊆ Finset.range m:=by
           intro x hx
           rw[Finset.mem_range]
           have bj:x∈U:=Finset.mem_of_mem_erase hx
           have al':x≠m:=(Finset.mem_erase.mp hx).1
           exact lt_of_le_of_ne (Finset.le_max' U x bj) al'
          exact (Finset.card_le_card aB).trans (by simp)
         rw[aR,Finset.sum_range_succ,← Finset.add_sum_erase U (fun y => y) hm]
         have:=ih U' hsub
         dsimp only[U',m] at this bt ⊢;omega
     have aw:2 * ∑ t∈Finset.range S.card,t=S.card*(S.card-1):=by
      have:=Finset.sum_range_id_mul_two S.card;linarith only[this]
     have hadd:(∑ x∈S,x.val)+(∑ x∈S,(n-1-x.val))=S.card*(n-1):=by
      rw[← Finset.sum_add_distrib]
      have:∀ x∈S,x.val+(n-1-x.val)=n-1:=fun x _ => by omega
      rw[Finset.sum_congr rfl this,Finset.sum_const,smul_eq_mul]
     by_cases hS0:S.card=0
     ·have bo:S = ∅:=Finset.card_eq_zero.mp hS0;subst bo;simp
     ·have bq:1<=n:=by
       obtain ⟨x,_⟩:=Finset.card_pos.mp (Nat.pos_of_ne_zero hS0)
       have hx:=x.isLt;omega
      zify [bq,show 1<=S.card by omega] at aQ aw hadd ⊢
      nlinarith only[aQ,aw,hadd]
    have aI:=aj df Aset
    have aH:=aj dg Bset
    have aO:(∑ r∈Bset,((ir r:ℤ)-mf))+(∑ r'∈Aset,((jr r':ℤ)-mg))<=
      ((∑ r:Fin dg,(ir r-mf))+(∑ r':Fin df,(jr r' - mg)):ℤ):=by
     have h1 : ∑ r∈Bset,((ir r:ℤ)-mf)<= ∑ r:Fin dg,((ir r-mf:ℕ):ℤ):=by
      refine (Finset.sum_le_sum fun r _ => (by omega:((ir r:ℤ)-mf)<=((ir r-mf:ℕ):ℤ))).trans ?_
      exact Finset.sum_le_univ_sum_of_nonneg fun r => Nat.cast_nonneg _
     have h2 : ∑ r'∈Aset,((jr r':ℤ)-mg)<= ∑ r':Fin df,((jr r' - mg:ℕ):ℤ):=by
      refine (Finset.sum_le_sum fun r' _ => (by omega:((jr r':ℤ)-mg)<=((jr r' - mg:ℕ):ℤ))).trans ?_
      exact Finset.sum_le_univ_sum_of_nonneg fun r' => Nat.cast_nonneg _
     push_cast;linarith only[h1,h2]
    have aJ:(∑ r∈Bset,((ir r:ℤ)-mf))+(∑ r'∈Aset,((jr r':ℤ)-mg)) =
      (∑ i∈Top,(i.val:ℤ))-(∑ r∈Bset,(r.val:ℤ))-(∑ r'∈Aset,(r'.val:ℤ)) -
      (Bset.card:ℤ)*mf-(Aset.card:ℤ)*mg:=by
     have h1 : ∑ r∈Bset,((ir r:ℤ)-mf) =
       (∑ r∈Bset,((σ (Fin.natAdd df r)).val:ℤ))-(∑ r∈Bset,(r.val:ℤ))-(Bset.card:ℤ)*mf:=by
      have:∀ r∈Bset,((ir r:ℤ)-mf)=((σ (Fin.natAdd df r)).val:ℤ)-r.val-mf:=fun r _ => by
       have h1:=(ab.2 r).1;dsimp[ir];omega
      rw[Finset.sum_congr rfl this,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
       Finset.sum_const,nsmul_eq_mul]
     have h2 : ∑ r'∈Aset,((jr r':ℤ)-mg) =
       (∑ r'∈Aset,((σ (Fin.castAdd dg r')).val:ℤ))-(∑ r'∈Aset,(r'.val:ℤ))-(Aset.card:ℤ)*mg:=by
      have:∀ r'∈Aset,((jr r':ℤ)-mg)=((σ (Fin.castAdd dg r')).val:ℤ)-r'.val-mg:=fun r' _ => by
       have h1:=(ab.1 r').1;dsimp[jr];omega
      rw[Finset.sum_congr rfl this,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
       Finset.sum_const,nsmul_eq_mul]
     have aF:(∑ r'∈Aset,((σ (Fin.castAdd dg r')).val:ℤ)) +
       (∑ r∈Bset,((σ (Fin.natAdd df r)).val:ℤ)) = ∑ i∈Top,(i.val:ℤ):=by
      exact_mod_cast aL
     linarith only[h1,h2,aF]
    have am:(a:ℤ)*b<=((∑ r:Fin dg,(ir r-mf))+(∑ r':Fin df,(jr r' - mg)):ℤ):=by
     have hsq:(0:ℤ)<=((Aset.card:ℤ)-a) ^ 2:=sq_nonneg _
     have aU:2*(∑ i∈Top,(i.val:ℤ))=((a:ℤ)+b)*(2*((mf:ℤ)+mg)+((a:ℤ)+b)-1):=by
      have h2:1<=2*(mf+mg)+(a+b):=by dsimp only[a,b];omega
      zify [h2] at ak
      push_cast at ak ⊢
      exact ak
     have bm:2*(∑ r'∈Aset,(r'.val:ℤ))+(Aset.card:ℤ)*((Aset.card:ℤ)+1)<=2*(Aset.card:ℤ)*df:=by
      exact_mod_cast aI
     have be:2*(∑ r∈Bset,(r.val:ℤ))+(Bset.card:ℤ)*((Bset.card:ℤ)+1)<=2*(Bset.card:ℤ)*dg:=by
      exact_mod_cast aH
     have aW:(Aset.card:ℤ)+(Bset.card:ℤ)=(a:ℤ)+b:=by exact_mod_cast bf
     have aM:(df:ℤ)=mf+a:=by dsimp only[a];omega
     have aN:(dg:ℤ)=mg+b:=by dsimp only[b];omega
     nlinarith only[hsq,aU,bm,be,aW,aM,aN,aJ,aO]
    have aK:df*dg<=dg*mf+df*mg+a*b:=by
     have hmf_le:mf<=df:=le_of_lt hmf
     have hmg_le:mg<=dg:=le_of_lt hmg
     have aM:(df:ℤ)=mf+a:=by dsimp only[a];omega
     have aN:(dg:ℤ)=mg+b:=by dsimp only[b];omega
     zify
     nlinarith only[aM,aN]
    have av:((dg*mf+df*mg+(df-mf)*(dg-mg)-df*dg:ℕ):ℤ)<=
      ((∑ r:Fin dg,(mf-ir r))+(∑ r':Fin df,(mg-jr r')):ℤ):=by
     rw[Nat.cast_sub aK]
     push_cast at ai am ⊢
     dsimp only[a,b] at am
     linarith only[ai,am]
    exact_mod_cast av
   ·have aP:(df-mf)*(dg-mg)=0:=by
     rcases not_and_or.mp hsmall with h1|h2
     ·rw[Nat.sub_eq_zero_of_le (not_lt.mp h1),zero_mul]
     ·rw[Nat.sub_eq_zero_of_le (not_lt.mp h2),mul_zero]
    rw[aP,add_zero]
    have aV:(0:ℤ)<=((∑ r:Fin dg,(ir r-mf))+(∑ r':Fin df,(jr r' - mg)):ℤ):=by positivity
    by_cases hsub:df*dg<=dg*mf+df*mg
    ·have av:((dg*mf+df*mg-df*dg:ℕ):ℤ)<=
       ((∑ r:Fin dg,(mf-ir r))+(∑ r':Fin df,(mg-jr r')):ℤ):=by
      rw[Nat.cast_sub hsub]
      push_cast at ai aV ⊢
      linarith only[ai,aV]
     exact_mod_cast av
    ·rw[Nat.sub_eq_zero_of_le (le_of_not_ge hsub)];exact Nat.zero_le _
  exact (pow_dvd_pow t aY).trans aC
end umb
namespace ucn
open Polynomial ubi ubw umb
open scoped BigOperators
section BivarOrd
variable {A:Type*} [CommRing A]
noncomputable def YKV (x0 y0:A) (f:Jas A):Jas A:=
 (f.map (Polynomial.compRingHom (C x0+X))).comp (C (C y0)+X)
def YL2 (x0 y0:A) (f:Jas A) (m:ℕ):Prop:=
 ∀ i j,i+j < m->((YKV x0 y0 f).coeff j).coeff i=0
def upY (w m:ℕ) (P:Jas A):Prop:=
 ∀ j,X ^ (m-w*j)∣P.coeff j
lemma u6K (x0 y0:A) (f:Jas A) (m:ℕ) :
  YL2 x0 y0 f m↔upY 1 m (YKV x0 y0 f):=by
 constructor
 ·intro h j
  rw[X_pow_dvd_iff]
  intro i hi
  exact h i j (by omega)
 ·intro h i j hij
  have hd:=(X_pow_dvd_iff).mp (h j)
  exact hd i (by omega)
lemma uwC (x0 y0:A) (f g:Jas A) :
  YKV x0 y0 (f+g)=YKV x0 y0 f+YKV x0 y0 g:=by
 unfold YKV;simp[Polynomial.map_add,add_comp]
lemma ukZ (x0 y0:A) (f g:Jas A) :
  YKV x0 y0 (f*g)=YKV x0 y0 f*YKV x0 y0 g:=by
 unfold YKV;simp[Polynomial.map_mul,mul_comp]
lemma YMv (x0 y0:A) (p:Polynomial A) :
  YKV x0 y0 (C p)=C (p.comp (C x0+X)):=by
 unfold YKV;simp[map_C,C_comp]
lemma YMy (x0 y0:A) :
  YKV x0 y0 (X:Jas A)=C (C y0)+X:=by
 unfold YKV;simp
lemma uoE (x0 y0:A) (f:Jas A) (n:ℕ) :
  YKV x0 y0 (f ^ n)=(YKV x0 y0 f) ^ n:=by
 unfold YKV;simp[Polynomial.map_pow,pow_comp]
theorem YMY (x0 y0:A) (f g:Jas A) (df mf dg mg:ℕ)
  (hf:YL2 x0 y0 f mf) (hg:YL2 x0 y0 g mg)
  (aj:f.natDegree<=df) (ak:g.natDegree<=dg) :
  X ^ ug0 df mf dg mg ∣
   Polynomial.resultant (YKV x0 y0 f) (YKV x0 y0 g) df dg:=by
 have h1:upY 1 mf (YKV x0 y0 f):=(u6K x0 y0 f mf).mp hf
 have h2:upY 1 mg (YKV x0 y0 g):=(u6K x0 y0 g mg).mp hg
 have ai:(YKV x0 y0 f).natDegree<=df:=by
  unfold YKV
  refine natDegree_comp_le.trans ?_
  have ab:(f.map (Polynomial.compRingHom (C x0+X))).natDegree<=df:=natDegree_map_le.trans aj
  have hX:(C (C y0)+X:Jas A).natDegree<=1:=(natDegree_add_le _ _).trans (max_le (by simp) natDegree_X_le)
  nlinarith only[ab,hX]
 have hdeg2:(YKV x0 y0 g).natDegree<=dg:=by
  unfold YKV
  refine natDegree_comp_le.trans ?_
  have ab:(g.map (Polynomial.compRingHom (C x0+X))).natDegree<=dg:=natDegree_map_le.trans ak
  have hX:(C (C y0)+X:Jas A).natDegree<=1:=(natDegree_add_le _ _).trans (max_le (by simp) natDegree_X_le)
  nlinarith only[ab,hX]
 exact zqu (X:Polynomial A) (YKV x0 y0 f) (YKV x0 y0 g)
  df mf dg mg ai hdeg2 (fun i => by simpa using h1 i) (fun j => by simpa using h2 j)
lemma u8a (x0 y0:A) (f g:Jas A) (df dg:ℕ)
  (aC:f.natDegree<=df) (aD:g.natDegree<=dg) :
  Polynomial.resultant (YKV x0 y0 f) (YKV x0 y0 g) df dg =
   (Polynomial.resultant f g df dg).comp (C x0+X):=by
 unfold YKV
 let φ:Polynomial A →+* Polynomial A:=Polynomial.compRingHom (C x0+X)
 have aI:Polynomial.resultant (f.map φ) (g.map φ) df dg =
   φ (Polynomial.resultant f g df dg):=Polynomial.resultant_map_map f g df dg φ
 have aA:∀ (p q:Jas A) (c:Polynomial A),
   p.natDegree<=df->q.natDegree<=dg →
   Polynomial.resultant (p.comp (C c+X)) (q.comp (C c+X)) df dg =
    Polynomial.resultant p q df dg:=by
  intro p q c hp hq
  let M (k:ℕ):Matrix (Fin k) (Fin k) (Polynomial A):=
   Matrix.of fun i j =>
    if i.val<=j.val then ((Nat.choose j.val i.val:ℕ):Polynomial A)*c ^ (j.val-i.val)
    else 0
  have ak:∀ k,(M k).det=1:=by
   intro k
   have aG:(M k).BlockTriangular id:=by
    intro i j hij;dsimp[M];rw[if_neg (by change j.val < i.val at hij;omega)]
   rw[Matrix.det_of_upperTriangular aG]
   apply Finset.prod_eq_one;intro i _
   dsimp[M];simp[Nat.choose_self]
  have ab:∀ (k:ℕ) (h:Jas A),(∀ d≥k,h.coeff d=0) →
    ∀ i:Fin k,(h.comp (C c+X)).coeff i.val = ∑ j:Fin k,M k i j*h.coeff j.val:=by
   intro k h hh i
   have aK:h = ∑ j:Fin k,monomial j.val (h.coeff j.val):=by
    apply Polynomial.ext;intro d;rw[udi]
    by_cases hd:d<k
    ·rw[Finset.sum_eq_single ⟨d,hd⟩]
     ·simp[coeff_monomial]
     ·intro j _ ai;have:j.val≠d:=fun he => ai (Fin.ext he);simp[coeff_monomial,this]
     ·intro hnot;exact absurd (Finset.mem_univ _) hnot
    ·rw[hh d (by omega)]
     symm;apply Finset.sum_eq_zero;intro j _
     have:j.val≠d:=by have:=j.isLt;omega
     simp[coeff_monomial,this]
   conv_lhs => rw[aK]
   rw[sum_comp,udi]
   apply Finset.sum_congr rfl;intro j _
   rw[monomial_comp,coeff_C_mul,mul_comm]
   congr 1
   rw[add_comm,add_pow,udi]
   dsimp[M]
   by_cases hij:i.val<=j.val
   ·rw[if_pos hij,Finset.sum_eq_single i.val]
    ·rw[show X ^ i.val*C c ^ (j.val-i.val)*(Nat.choose j.val i.val:Jas A) =
       C (((Nat.choose j.val i.val:ℕ):Polynomial A)*c ^ (j.val-i.val))*X ^ i.val by
      rw[← C_pow,← C_eq_natCast,map_mul];ring]
     rw[coeff_C_mul_X_pow,if_pos rfl]
    ·intro l _ ai
     rw[show X ^ l*C c ^ (j.val-l)*(Nat.choose j.val l:Jas A) =
       C (((Nat.choose j.val l:ℕ):Polynomial A)*c ^ (j.val-l))*X ^ l by
      rw[← C_pow,← C_eq_natCast,map_mul];ring]
     rw[coeff_C_mul_X_pow,if_neg ai.symm]
    ·intro hnot;exact absurd (Finset.mem_range.mpr (by omega)) hnot
   ·rw[if_neg hij]
    apply Finset.sum_eq_zero;intro l hl
    have ai:l≠i.val:=by have:=Finset.mem_range.mp hl;omega
    rw[show X ^ l*C c ^ (j.val-l)*(Nat.choose j.val l:Jas A) =
      C (((Nat.choose j.val l:ℕ):Polynomial A)*c ^ (j.val-l))*X ^ l by
     rw[← C_pow,← C_eq_natCast,map_mul];ring]
    rw[coeff_C_mul_X_pow,if_neg ai.symm]
  let B:Matrix (Fin (df+dg)) (Fin (df+dg)) (Polynomial A):=
   (Matrix.fromBlocks (M df) 0 0 (M dg)).reindex finSumFinEquiv finSumFinEquiv
  have aF:B.det=1:=by
   change ((Matrix.fromBlocks (M df) 0 0 (M dg)).reindex finSumFinEquiv finSumFinEquiv).det=1
   rw[Matrix.det_reindex_self,Matrix.det_fromBlocks_zero₂₁,ak,ak,mul_one]
  have al:M (df+dg)*Polynomial.sylvester p q df dg =
    Polynomial.sylvester (p.comp (C c+X)) (q.comp (C c+X)) df dg*B:=by
   apply Matrix.ext;intro i j
   have av:∀ (r':Fin df) (k:Fin (df+dg)),
     Polynomial.sylvester p q df dg k (Fin.castAdd dg r')=(X ^ r'.val*q).coeff k.val:=by
    intro r' k
    simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_left,Set.mem_Icc,coeff_X_pow_mul']
    split_ifs with h1 h2
    ·rfl
    ·exfalso;exact h2 h1.1
    ·exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
    ·rfl
   have aw:∀ (r:Fin dg) (k:Fin (df+dg)),
     Polynomial.sylvester p q df dg k (Fin.natAdd df r)=(X ^ r.val*p).coeff k.val:=by
    intro r k
    simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_right,Set.mem_Icc,coeff_X_pow_mul']
    split_ifs with h1 h2
    ·rfl
    ·exfalso;exact h2 h1.1
    ·exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
    ·rfl
   have hp_comp:(p.comp (C c+X)).natDegree<=df:=by
    exact natDegree_comp_le.trans (by
     have h1:(C c+X:Jas A).natDegree<=1:=
      (natDegree_add_le _ _).trans (max_le (by simp) natDegree_X_le)
     nlinarith only[hp,h1])
   have hq_comp:(q.comp (C c+X)).natDegree<=dg:=by
    exact natDegree_comp_le.trans (by
     have h1:(C c+X:Jas A).natDegree<=1:=
      (natDegree_add_le _ _).trans (max_le (by simp) natDegree_X_le)
     nlinarith only[hq,h1])
   have am:∀ (r':Fin df) (k:Fin (df+dg)),
     Polynomial.sylvester (p.comp (C c+X)) (q.comp (C c+X)) df dg k (Fin.castAdd dg r') =
      (X ^ r'.val*q.comp (C c+X)).coeff k.val:=by
    intro r' k
    simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_left,Set.mem_Icc,coeff_X_pow_mul']
    split_ifs with h1 h2
    ·rfl
    ·exfalso;exact h2 h1.1
    ·exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
    ·rfl
   have aq:∀ (r:Fin dg) (k:Fin (df+dg)),
     Polynomial.sylvester (p.comp (C c+X)) (q.comp (C c+X)) df dg k (Fin.natAdd df r) =
      (X ^ r.val*p.comp (C c+X)).coeff k.val:=by
    intro r k
    simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_right,Set.mem_Icc,coeff_X_pow_mul']
    split_ifs with h1 h2
    ·rfl
    ·exfalso;exact h2 h1.1
    ·exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
    ·rfl
   induction j using Fin.addCases with
   | left r' =>
     rw[Matrix.mul_apply,Matrix.mul_apply]
     have ap:(∑ k:Fin (df+dg),M (df+dg) i k*Polynomial.sylvester p q df dg k (Fin.castAdd dg r')) =
       ((X ^ r'.val*q).comp (C c+X)).coeff i.val:=by
      simp_rw[av]
      symm;apply ab
      intro d hd
      exact coeff_eq_zero_of_natDegree_lt
       ((natDegree_mul_le.trans (Nat.add_le_add (natDegree_X_pow_le r'.val) hq)).trans_lt (by have:=r'.isLt;omega))
     have ao:(∑ k:Fin (df+dg),
       Polynomial.sylvester (p.comp (C c+X)) (q.comp (C c+X)) df dg i k*B k (Fin.castAdd dg r')) =
       ∑ l:Fin df,(X ^ l.val*q.comp (C c+X)).coeff i.val*M df l r':=by
      rw[Fin.sum_univ_add]
      have h0:(∑ l:Fin dg,Polynomial.sylvester (p.comp (C c+X)) (q.comp (C c+X)) df dg i (Fin.natAdd df l) *
        B (Fin.natAdd df l) (Fin.castAdd dg r'))=0:=by
       apply Finset.sum_eq_zero;intro l _
       simp[B,Matrix.reindex_apply,Matrix.submatrix_apply]
      rw[h0,add_zero]
      apply Finset.sum_congr rfl;intro l _
      rw[am]
      simp[B,Matrix.reindex_apply,Matrix.submatrix_apply]
     rw[ap,ao,mul_comp,pow_comp,X_comp]
     have aj:(C c+X:Jas A) ^ r'.val = ∑ l:Fin df,C (M df l r')*X ^ l.val:=by
      apply Polynomial.ext;intro d;rw[udi]
      have h:=ab df (X ^ r'.val) (fun d' hd' => by
       rw[coeff_X_pow];exact if_neg (by have:=r'.isLt;omega))
      by_cases hd:d<df
      ·have hd':=h ⟨d,hd⟩
       rw[pow_comp,X_comp] at hd'
       rw[hd',Finset.sum_eq_single r']
       ·simp only[coeff_X_pow,if_pos rfl,mul_one]
        rw[Finset.sum_eq_single ⟨d,hd⟩]
        ·simp[coeff_C_mul_X_pow]
        ·intro l _ ai;have:d≠l.val:=fun he => ai (Fin.ext he.symm)
         simp[coeff_C_mul_X_pow,this]
        ·intro hnot;exact absurd (Finset.mem_univ _) hnot
       ·intro j _ ai;have:j.val≠r'.val:=fun he => ai (Fin.ext he)
        simp[coeff_X_pow,this]
       ·intro hnot;exact absurd (Finset.mem_univ _) hnot
      ·have h0:((C c+X:Jas A) ^ r'.val).coeff d=0:=by
        apply coeff_eq_zero_of_natDegree_lt
        have h1:(C c+X:Jas A).natDegree<=1:=
         (natDegree_add_le _ _).trans (max_le (by simp) natDegree_X_le)
        exact (natDegree_pow_le.trans (by nlinarith only[h1])).trans_lt (by have:=r'.isLt;omega)
       rw[h0];symm;apply Finset.sum_eq_zero;intro l _
       rw[coeff_C_mul_X_pow,if_neg (by have:=l.isLt;omega)]
     rw[aj,Finset.sum_mul,udi]
     apply Finset.sum_congr rfl;intro l _
     rw[mul_assoc,coeff_C_mul,mul_comm]
   | right r =>
     rw[Matrix.mul_apply,Matrix.mul_apply]
     have ap:(∑ k:Fin (df+dg),M (df+dg) i k*Polynomial.sylvester p q df dg k (Fin.natAdd df r)) =
       ((X ^ r.val*p).comp (C c+X)).coeff i.val:=by
      simp_rw[aw]
      symm;apply ab
      intro d hd
      exact coeff_eq_zero_of_natDegree_lt
       ((natDegree_mul_le.trans (Nat.add_le_add (natDegree_X_pow_le r.val) hp)).trans_lt (by have:=r.isLt;omega))
     have ao:(∑ k:Fin (df+dg),
       Polynomial.sylvester (p.comp (C c+X)) (q.comp (C c+X)) df dg i k*B k (Fin.natAdd df r)) =
       ∑ l:Fin dg,(X ^ l.val*p.comp (C c+X)).coeff i.val*M dg l r:=by
      rw[Fin.sum_univ_add]
      have h0:(∑ l:Fin df,Polynomial.sylvester (p.comp (C c+X)) (q.comp (C c+X)) df dg i (Fin.castAdd dg l) *
        B (Fin.castAdd dg l) (Fin.natAdd df r))=0:=by
       apply Finset.sum_eq_zero;intro l _
       simp[B,Matrix.reindex_apply,Matrix.submatrix_apply]
      rw[h0,zero_add]
      apply Finset.sum_congr rfl;intro l _
      rw[aq]
      simp[B,Matrix.reindex_apply,Matrix.submatrix_apply]
     rw[ap,ao,mul_comp,pow_comp,X_comp]
     have aj:(C c+X:Jas A) ^ r.val = ∑ l:Fin dg,C (M dg l r)*X ^ l.val:=by
      apply Polynomial.ext;intro d;rw[udi]
      have h:=ab dg (X ^ r.val) (fun d' hd' => by
       rw[coeff_X_pow];exact if_neg (by have:=r.isLt;omega))
      by_cases hd:d<dg
      ·have hd':=h ⟨d,hd⟩
       rw[pow_comp,X_comp] at hd'
       rw[hd',Finset.sum_eq_single r]
       ·simp only[coeff_X_pow,if_pos rfl,mul_one]
        rw[Finset.sum_eq_single ⟨d,hd⟩]
        ·simp[coeff_C_mul_X_pow]
        ·intro l _ ai;have:d≠l.val:=fun he => ai (Fin.ext he.symm)
         simp[coeff_C_mul_X_pow,this]
        ·intro hnot;exact absurd (Finset.mem_univ _) hnot
       ·intro j _ ai;have:j.val≠r.val:=fun he => ai (Fin.ext he)
        simp[coeff_X_pow,this]
       ·intro hnot;exact absurd (Finset.mem_univ _) hnot
      ·have h0:((C c+X:Jas A) ^ r.val).coeff d=0:=by
        apply coeff_eq_zero_of_natDegree_lt
        have h1:(C c+X:Jas A).natDegree<=1:=
         (natDegree_add_le _ _).trans (max_le (by simp) natDegree_X_le)
        exact (natDegree_pow_le.trans (by nlinarith only[h1])).trans_lt (by have:=r.isLt;omega)
       rw[h0];symm;apply Finset.sum_eq_zero;intro l _
       rw[coeff_C_mul_X_pow,if_neg (by have:=l.isLt;omega)]
     rw[aj,Finset.sum_mul,udi]
     apply Finset.sum_congr rfl;intro l _
     rw[mul_assoc,coeff_C_mul,mul_comm]
  have aB:=congrArg Matrix.det al
  rw[Matrix.det_mul,Matrix.det_mul,ak,aF,one_mul,mul_one] at aB
  exact aB.symm
 rw[aA (f.map φ) (g.map φ) (C y0) (natDegree_map_le.trans aC) (natDegree_map_le.trans aD),aI]
 rfl
end BivarOrd
section KerDLocalOrders
variable {F:Type*} [Field F] [CharP F 2]
theorem YMZ {wY W_F k:ℕ} (av:0<wY) (x0 y0:F)
  (f_coord:Jsx wY W_F 1->F)
  (hvan:JsG (∑ e:Jsx wY W_F 1,JQF (f_coord e)*udF x0 y0 e.1) k) :
  let Fpoly:Jf9 F:= ∑ e:Jsx wY W_F 1,cC (f_coord e)*ucS e.1
  YL2 x0 y0 (Fpoly.coeff 0) (2*k-1)/\
  YL2 x0 y0 (Fpoly.coeff 1) (2*k-1):=by
 intro Fpoly
 let A0 (a' b':ℕ):F:=
  ∑ e:Jsx wY W_F 1,
   if e.1.1=0/\e.1.2.1=0 then
    f_coord e*(Nat.choose e.1.2.2.2 a':F)*(x0 ^ 2) ^ (e.1.2.2.2-a') *
     ((Nat.choose e.1.2.2.1 b':F)*(y0 ^ 2) ^ (e.1.2.2.1-b'))
   else if e.1.1=0/\e.1.2.1=1 then
    f_coord e*y0*(Nat.choose e.1.2.2.2 a':F)*(x0 ^ 2) ^ (e.1.2.2.2-a') *
     ((Nat.choose e.1.2.2.1 b':F)*(y0 ^ 2) ^ (e.1.2.2.1-b'))
   else 0
 let A1 (a' b':ℕ):F:=
  ∑ e:Jsx wY W_F 1,
   if e.1.1=1/\e.1.2.1=0 then
    f_coord e*(Nat.choose e.1.2.2.2 a':F)*(x0 ^ 2) ^ (e.1.2.2.2-a') *
     ((Nat.choose e.1.2.2.1 b':F)*(y0 ^ 2) ^ (e.1.2.2.1-b'))
   else if e.1.1=0/\e.1.2.1=1 then
    f_coord e*x0*(Nat.choose e.1.2.2.2 a':F)*(x0 ^ 2) ^ (e.1.2.2.2-a') *
     ((Nat.choose e.1.2.2.1 b':F)*(y0 ^ 2) ^ (e.1.2.2.1-b'))
   else 0
 let C0 (a' b':ℕ):F:=
  ∑ e:Jsx wY W_F 1,
   if e.1.1=0/\e.1.2.1=1 then
    f_coord e*(Nat.choose e.1.2.2.2 a':F)*(x0 ^ 2) ^ (e.1.2.2.2-a') *
     ((Nat.choose e.1.2.2.1 b':F)*(y0 ^ 2) ^ (e.1.2.2.1-b'))
   else 0
 have aI:∀ idx:Jsr k 1,
   (∑ e:Jsx wY W_F 1,f_coord e*ugP k 1 x0 y0 e.1 idx)=0:=by
  apply u4l k 1
  have aM:JsG ((∑ e:Jsx wY W_F 1,JQF (f_coord e)*udF x0 y0 e.1) -
    ∑ idx:Jsr k 1,JQF (∑ e:Jsx wY W_F 1,f_coord e*ugP k 1 x0 y0 e.1 idx) *
     udE idx.1) k:=by
   have aN:(∑ e:Jsx wY W_F 1,JQF (f_coord e)*udF x0 y0 e.1) -
     ∑ idx:Jsr k 1,JQF (∑ e:Jsx wY W_F 1,f_coord e*ugP k 1 x0 y0 e.1 idx) *
      udE idx.1 =
     ∑ e:Jsx wY W_F 1,JQF (f_coord e) *
      (udF x0 y0 e.1 -
       ∑ idx:Jsr k 1,JQF (ugP k 1 x0 y0 e.1 idx)*udE idx.1):=by
    simp_rw[JQF,map_sum,Finset.sum_mul]
    rw[Finset.sum_comm,← Finset.sum_sub_distrib (G:=JsD F)]
    apply Finset.sum_congr rfl;intro e _
    have aP:∀ x y z:JsD F,x*(y-z)=x*y-x*z:=fun x y z =>
     eq_sub_of_add_eq (G:=JsD F) (by rw[← mul_add,sub_add_cancel (G:=JsD F)])
    rw[aP]
    refine congrArg₂ (· - ·) rfl ?_
    refine (Finset.sum_congr rfl fun idx _ => ?_).trans (Finset.mul_sum _ _ _).symm
    simp only[map_mul,mul_assoc]
   rw[aN]
   have aK:∀ (S:Finset (Jsx wY W_F 1)) (f:Jsx wY W_F 1->JsD F),
     (∀ e∈S,JsG (f e) k)->JsG (∑ e∈S,f e) k:=by
    intro S f hf;classical
    induction S using Finset.induction_on with
    | empty => simp[u3K]
    | insert a S ha ih =>
      rw[Finset.sum_insert ha]
      exact uwI (hf a (Finset.mem_insert_self _ _))
       (ih fun y hy => hf y (Finset.mem_insert_of_mem hy))
   apply aK;intro e _
   have ao:=(uew wY W_F 1 av e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
   simpa using ulc (unY _)
    (u1I k 1 x0 y0 e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2 ao.1 ao.2.1)
  have aH:=uxQ hvan aM
  rw[sub_sub_cancel (G:=JsD F)] at aH
  exact aH
 have aC:∀ (q j a' b':ℕ) (idx:Jsr k 1),
   j<2->q+a'+b'<k →
   ufB k 1 q j a' b' idx=if idx.1=(q,j,a',b') then 1 else 0:=by
  intro q j a' b' idx hj aF
  cases a' with
  | zero => rfl
  | succ a'' =>
    unfold ufB
    have h1:¬ (q+(a''+1)+b'>=k):=by omega
    simp[h1,hj]
 have aL:∀ (q j a' b':ℕ) (idx:Jsr k 1),
   j<2->q+a'+b'>=k->ufB k 1 q j a' b' idx=0:=by
  intro q j a' b' idx hj hge
  cases a' with
  | zero =>
    unfold ufB
    have ai:idx.1≠(q,j,0,b'):=by
     intro h
     rcases idx with ⟨⟨q',j',a'',b''⟩,hidx⟩
     have aF:=((ujg k 1 q' j' a'' b'').mp hidx).2.1
     simp only[Prod.mk.injEq] at h
     rcases h with ⟨rfl,rfl,rfl,rfl⟩
     omega
    simp[ai]
  | succ a'' =>
    unfold ufB
    simp[hge]
 have ab:∀ (q j a' b':ℕ) (idx:Jsr k 1),
   j<2->ufB k 1 q j a' b' idx=if idx.1=(q,j,a',b') then 1 else 0:=by
  intro q j a' b' idx hj
  by_cases aF:q+a'+b'<k
  ·exact aC q j a' b' idx hj aF
  ·rw[aL q j a' b' idx hj (by omega)]
   have ai:idx.1≠(q,j,a',b'):=by
    intro h
    rcases idx with ⟨⟨q',j',a'',b''⟩,hidx⟩
    have hlt2:=((ujg k 1 q' j' a'' b'').mp hidx).2.1
    simp only[Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl⟩
    omega
   simp[ai]
 have aD:∀ a' b',a'+b'<k->A0 a' b'=0:=by
  intro a' b' aF
  let idx:Jsr k 1:=⟨(0,0,a',b'),(ujg k 1 0 0 a' b').mpr ⟨by omega,by omega,Or.inl (by omega)⟩⟩
  have h0:=aI idx
  rw[← h0]
  dsimp[A0];apply Finset.sum_congr rfl;intro e _
  rcases e with ⟨⟨k1,r1,b1,a1⟩,he⟩
  have ao:=(uew wY W_F 1 av k1 r1 b1 a1).mp he
  unfold ugP
  have aj:(k1=0/\r1=0)\/(k1=1/\r1=0)\/(k1=0/\r1=1):=by omega
  rcases aj with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  ·simp only[true_and,↓reduceIte,ab 0 0 _ _ idx (by omega),idx,Prod.mk.injEq,
    true_and]
   by_cases ha:a'<=a1
   ·by_cases hb:b'<=b1
    ·rw[Finset.sum_eq_single a',Finset.sum_eq_single b']
     ·simp;ring
     ·intro b'' _ ai;simp[ai.symm]
     ·intro hnot;exact absurd (Finset.mem_range.mpr (by omega)) hnot
     ·intro a'' _ ai
      apply Finset.sum_eq_zero;intro b'' _;simp[ai.symm]
     ·intro hnot;exact absurd (Finset.mem_range.mpr (by omega)) hnot
    ·rw[Nat.choose_eq_zero_of_lt (n:=b1) (k:=b') (by omega)];simp only[Nat.cast_zero,zero_mul,mul_zero]
     symm;rw[mul_eq_zero];right
     apply Finset.sum_eq_zero;intro a'' _;apply Finset.sum_eq_zero;intro b'' hb''
     have ai:b'≠b'':=by have:=Finset.mem_range.mp hb'';omega
     simp[ai]
   ·rw[Nat.choose_eq_zero_of_lt (n:=a1) (k:=a') (by omega)];simp only[Nat.cast_zero,zero_mul,mul_zero]
    symm;rw[mul_eq_zero];right
    apply Finset.sum_eq_zero;intro a'' ha'';apply Finset.sum_eq_zero;intro b'' _
    have ai:a'≠a'':=by have:=Finset.mem_range.mp ha'';omega
    simp[ai]
  ·simp only[one_ne_zero,false_and,↓reduceIte,ab 0 1 _ _ idx (by omega),idx,
    Prod.mk.injEq,zero_ne_one,and_false,false_and,Nat.cast_zero,mul_zero,
    Finset.sum_const_zero]
  ·simp only[one_ne_zero,and_false,↓reduceIte,true_and,
    ab 0 0 _ _ idx (by omega),ab 0 1 _ _ idx (by omega),ab 1 0 _ _ idx (by omega),
    idx,Prod.mk.injEq,zero_ne_one,and_false,false_and,Nat.cast_zero,mul_zero,add_zero]
   by_cases ha:a'<=a1
   ·by_cases hb:b'<=b1
    ·rw[Finset.sum_eq_single a',Finset.sum_eq_single b']
     ·simp;ring
     ·intro b'' _ ai;simp[ai.symm]
     ·intro hnot;exact absurd (Finset.mem_range.mpr (by omega)) hnot
     ·intro a'' _ ai
      apply Finset.sum_eq_zero;intro b'' _;simp[ai.symm]
     ·intro hnot;exact absurd (Finset.mem_range.mpr (by omega)) hnot
    ·rw[Nat.choose_eq_zero_of_lt (n:=b1) (k:=b') (by omega)];simp only[Nat.cast_zero,zero_mul,mul_zero]
     symm;rw[mul_eq_zero];right
     apply Finset.sum_eq_zero;intro a'' _;apply Finset.sum_eq_zero;intro b'' hb''
     have ai:b'≠b'':=by have:=Finset.mem_range.mp hb'';omega
     simp[ai]
   ·rw[Nat.choose_eq_zero_of_lt (n:=a1) (k:=a') (by omega)];simp only[Nat.cast_zero,zero_mul,mul_zero]
    symm;rw[mul_eq_zero];right
    apply Finset.sum_eq_zero;intro a'' ha'';apply Finset.sum_eq_zero;intro b'' _
    have ai:a'≠a'':=by have:=Finset.mem_range.mp ha'';omega
    simp[ai]
 have aG:∀ a' b',a'+b'<k->A1 a' b'=0:=by
  intro a' b' aF
  let idx:Jsr k 1:=⟨(0,1,a',b'),(ujg k 1 0 1 a' b').mpr ⟨by omega,by omega,Or.inl (by omega)⟩⟩
  have h0:=aI idx
  rw[← h0]
  dsimp[A1];apply Finset.sum_congr rfl;intro e _
  rcases e with ⟨⟨k1,r1,b1,a1⟩,he⟩
  have ao:=(uew wY W_F 1 av k1 r1 b1 a1).mp he
  unfold ugP
  have aj:(k1=0/\r1=0)\/(k1=1/\r1=0)\/(k1=0/\r1=1):=by omega
  rcases aj with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  ·simp only[zero_ne_one,false_and,↓reduceIte,ab 0 0 _ _ idx (by omega),idx,
    Prod.mk.injEq,one_ne_zero,and_false,false_and,Nat.cast_zero,mul_zero,
    Finset.sum_const_zero]
  ·simp only[true_and,↓reduceIte,ab 0 1 _ _ idx (by omega),idx,Prod.mk.injEq,
    true_and]
   by_cases ha:a'<=a1
   ·by_cases hb:b'<=b1
    ·rw[Finset.sum_eq_single a',Finset.sum_eq_single b']
     ·simp;ring
     ·intro b'' _ ai;simp[ai.symm]
     ·intro hnot;exact absurd (Finset.mem_range.mpr (by omega)) hnot
     ·intro a'' _ ai;apply Finset.sum_eq_zero;intro b'' _;simp[ai.symm]
     ·intro hnot;exact absurd (Finset.mem_range.mpr (by omega)) hnot
    ·rw[Nat.choose_eq_zero_of_lt (n:=b1) (k:=b') (by omega)];simp only[Nat.cast_zero,zero_mul,mul_zero]
     symm;rw[mul_eq_zero];right
     apply Finset.sum_eq_zero;intro a'' _;apply Finset.sum_eq_zero;intro b'' hb''
     have ai:b'≠b'':=by have:=Finset.mem_range.mp hb'';omega
     simp[ai]
   ·rw[Nat.choose_eq_zero_of_lt (n:=a1) (k:=a') (by omega)];simp only[Nat.cast_zero,zero_mul,mul_zero]
    symm;rw[mul_eq_zero];right
    apply Finset.sum_eq_zero;intro a'' ha'';apply Finset.sum_eq_zero;intro b'' _
    have ai:a'≠a'':=by have:=Finset.mem_range.mp ha'';omega
    simp[ai]
  ·simp only[zero_ne_one,false_and,↓reduceIte,true_and,one_ne_zero,
    ab 0 0 _ _ idx (by omega),ab 0 1 _ _ idx (by omega),ab 1 0 _ _ idx (by omega),
    idx,Prod.mk.injEq,one_ne_zero,zero_ne_one,and_false,false_and,Nat.cast_zero,mul_zero,
    zero_add,add_zero]
   by_cases ha:a'<=a1
   ·by_cases hb:b'<=b1
    ·rw[Finset.sum_eq_single a',Finset.sum_eq_single b']
     ·simp;ring
     ·intro b'' _ ai;simp[ai.symm]
     ·intro hnot;exact absurd (Finset.mem_range.mpr (by omega)) hnot
     ·intro a'' _ ai;apply Finset.sum_eq_zero;intro b'' _;simp[ai.symm]
     ·intro hnot;exact absurd (Finset.mem_range.mpr (by omega)) hnot
    ·rw[Nat.choose_eq_zero_of_lt (n:=b1) (k:=b') (by omega)];simp only[Nat.cast_zero,zero_mul,mul_zero]
     symm;rw[mul_eq_zero];right
     apply Finset.sum_eq_zero;intro a'' _;apply Finset.sum_eq_zero;intro b'' hb''
     have ai:b'≠b'':=by have:=Finset.mem_range.mp hb'';omega
     simp[ai]
   ·rw[Nat.choose_eq_zero_of_lt (n:=a1) (k:=a') (by omega)];simp only[Nat.cast_zero,zero_mul,mul_zero]
    symm;rw[mul_eq_zero];right
    apply Finset.sum_eq_zero;intro a'' ha'';apply Finset.sum_eq_zero;intro b'' _
    have ai:a'≠a'':=by have:=Finset.mem_range.mp ha'';omega
    simp[ai]
 have ap:∀ a' b',1+a'+b'<k->C0 a' b'=0:=by
  intro a' b' aF
  let idx:Jsr k 1:=⟨(1,0,a',b'),(ujg k 1 1 0 a' b').mpr ⟨by omega,by omega,Or.inl (by omega)⟩⟩
  have h0:=aI idx
  rw[← h0]
  dsimp[C0];apply Finset.sum_congr rfl;intro e _
  rcases e with ⟨⟨k1,r1,b1,a1⟩,he⟩
  have ao:=(uew wY W_F 1 av k1 r1 b1 a1).mp he
  unfold ugP
  have aj:(k1=0/\r1=0)\/(k1=1/\r1=0)\/(k1=0/\r1=1):=by omega
  rcases aj with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  ·simp only[zero_ne_one,and_false,↓reduceIte,ab 0 0 _ _ idx (by omega),idx,
    Prod.mk.injEq,one_ne_zero,false_and,Nat.cast_zero,mul_zero,Finset.sum_const_zero]
  ·simp only[one_ne_zero,false_and,↓reduceIte,ab 0 1 _ _ idx (by omega),idx,
    Prod.mk.injEq,one_ne_zero,false_and,Nat.cast_zero,mul_zero,Finset.sum_const_zero]
  ·simp only[true_and,one_ne_zero,↓reduceIte,
    ab 0 0 _ _ idx (by omega),ab 0 1 _ _ idx (by omega),ab 1 0 _ _ idx (by omega),
    idx,Prod.mk.injEq,one_ne_zero,false_and,Nat.cast_zero,mul_zero,zero_add]
   by_cases ha:a'<=a1
   ·by_cases hb:b'<=b1
    ·rw[Finset.sum_eq_single a',Finset.sum_eq_single b']
     ·simp;ring
     ·intro b'' _ ai;simp[ai.symm]
     ·intro hnot;exact absurd (Finset.mem_range.mpr (by omega)) hnot
     ·intro a'' _ ai;apply Finset.sum_eq_zero;intro b'' _;simp[ai.symm]
     ·intro hnot;exact absurd (Finset.mem_range.mpr (by omega)) hnot
    ·rw[Nat.choose_eq_zero_of_lt (n:=b1) (k:=b') (by omega)];simp only[Nat.cast_zero,zero_mul,mul_zero]
     symm;rw[mul_eq_zero];right
     apply Finset.sum_eq_zero;intro a'' _;apply Finset.sum_eq_zero;intro b'' hb''
     have ai:b'≠b'':=by have:=Finset.mem_range.mp hb'';omega
     simp[ai]
   ·rw[Nat.choose_eq_zero_of_lt (n:=a1) (k:=a') (by omega)];simp only[Nat.cast_zero,zero_mul,mul_zero]
    symm;rw[mul_eq_zero];right
    apply Finset.sum_eq_zero;intro a'' ha'';apply Finset.sum_eq_zero;intro b'' _
    have ai:a'≠a'':=by have:=Finset.mem_range.mp ha'';omega
    simp[ai]
 have al:∀ (c:F) (n:ℕ),((C c+X:Polynomial F) ^ 2) ^ n =
   ∑ l∈Finset.range (n+1),C ((Nat.choose n l:F)*(c ^ 2) ^ (n-l))*X ^ (2*l):=by
  intro c n
  have hsq:(C c+X:Polynomial F) ^ 2=C (c ^ 2)+X ^ 2:=by
   have h2:(2:Polynomial F)=0:=by
    rw[show (2:Polynomial F)=C (2:F) by
     rw[show (2:Polynomial F)=1+1 by ring,show (2:F)=1+1 by ring,map_add,map_one],
     CharTwo.two_eq_zero,map_zero]
   calc
    (C c+X:Polynomial F) ^ 2=C c ^ 2+2*C c*X+X ^ 2:=by ring
    _=C (c ^ 2)+X ^ 2:=by rw[h2,← map_pow];ring
  rw[hsq,add_comm,add_pow]
  apply Finset.sum_congr rfl;intro l _
  rw[← pow_mul,← map_pow,mul_assoc,show C ((c ^ 2) ^ (n-l))*(Nat.choose n l:Polynomial F) =
   C ((Nat.choose n l:F)*(c ^ 2) ^ (n-l)) by simp[mul_comm],mul_comm]
 have ak:∀ (c:F) (n:ℕ),((C (C c)+X:Jas F) ^ 2) ^ n =
   ∑ l∈Finset.range (n+1),C (C ((Nat.choose n l:F)*(c ^ 2) ^ (n-l)))*X ^ (2*l):=by
  intro c n
  have hsq:(C (C c)+X:Jas F) ^ 2=C (C (c ^ 2))+X ^ 2:=by
   have h2:(2:Jas F)=0:=by
    rw[show (2:Jas F)=C (C (2:F)) by
     rw[show (2:Jas F)=1+1 by ring,show (2:F)=1+1 by ring,map_add,map_one,map_add,map_one],
     CharTwo.two_eq_zero,map_zero,map_zero]
   calc
    (C (C c)+X:Jas F) ^ 2=C (C c) ^ 2+2*C (C c)*X+X ^ 2:=by ring
    _=C (C (c ^ 2))+X ^ 2:=by rw[h2,← map_pow,← map_pow];ring
  rw[hsq,add_comm,add_pow]
  apply Finset.sum_congr rfl;intro l _
  rw[← pow_mul,← map_pow,← map_pow,mul_assoc,
   show C (C ((c ^ 2) ^ (n-l)))*(Nat.choose n l:Jas F) =
    C (C ((Nat.choose n l:F)*(c ^ 2) ^ (n-l))) by simp[mul_comm],mul_comm]
 have aw:∀ i j,((YKV x0 y0 (Fpoly.coeff 0)).coeff j).coeff i =
   if i % 2=0/\j % 2=0 then A0 (i/2) (j/2)
   else if i % 2=0/\j % 2=1 then C0 (i/2) (j/2)
   else 0:=by
  intro i j
  have aQ:Fpoly.coeff 0 =
    ∑ e:Jsx wY W_F 1,
     if e.1.1=0/\e.1.2.1=0 then
      C (C (f_coord e))*(C (X ^ 2) ^ e.1.2.2.2)*(X ^ 2) ^ e.1.2.2.1
     else if e.1.1=0/\e.1.2.1=1 then
      C (C (f_coord e))*X*(C (X ^ 2) ^ e.1.2.2.2)*(X ^ 2) ^ e.1.2.2.1
     else 0:=by
   dsimp[Fpoly];rw[udi]
   apply Finset.sum_congr rfl;intro ⟨⟨k1,r1,b1,a1⟩,he⟩ _
   have ao:=(uew wY W_F 1 av k1 r1 b1 a1).mp he
   have aj:(k1=0/\r1=0)\/(k1=1/\r1=0)\/(k1=0/\r1=1):=by omega
   rcases aj with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
   ·simp only[true_and,↓reduceIte]
    unfold ucS cC cR cY cX;dsimp only
    rw[pow_zero,pow_zero,one_mul,one_mul,
     show C (C (C (f_coord ⟨(0,0,b1,a1),he⟩))) *
       ((C (C X) ^ 2) ^ a1*(C X ^ 2) ^ b1) =
      C (C (C (f_coord ⟨(0,0,b1,a1),he⟩))*C (X ^ 2) ^ a1*(X ^ 2) ^ b1) by
     simp only[map_mul,map_pow];ring,
     coeff_C,if_pos rfl]
   ·simp only[one_ne_zero,false_and,↓reduceIte]
    unfold ucS cC cR cY cX;dsimp only
    rw[pow_one,pow_zero,mul_one,
     show ∀ (p q r:Jf9 F),p*(X*q*r)=X*(p*q*r) by intros;ring,
     coeff_X_mul_zero]
   ·simp only[one_ne_zero,and_false,↓reduceIte,true_and]
    unfold ucS cC cR cY cX;dsimp only
    rw[pow_zero,pow_one,one_mul,
     show C (C (C (f_coord ⟨(0,1,b1,a1),he⟩))) *
       ((C X+C (C X)*X)*(C (C X) ^ 2) ^ a1*(C X ^ 2) ^ b1) =
      C (C (C (f_coord ⟨(0,1,b1,a1),he⟩))*X*C (X ^ 2) ^ a1*(X ^ 2) ^ b1) +
      X*C (C (C (f_coord ⟨(0,1,b1,a1),he⟩))*C X*C (X ^ 2) ^ a1*(X ^ 2) ^ b1) by
     simp only[map_mul,map_pow];ring,
     coeff_add,coeff_C,if_pos rfl,coeff_X_mul_zero,add_zero]
  rw[aQ]
  have am:∀ (S:Finset (Jsx wY W_F 1)) (g:Jsx wY W_F 1->Jas F),
    YKV x0 y0 (∑ e∈S,g e) = ∑ e∈S,YKV x0 y0 (g e):=by
   intro S g;classical
   induction S using Finset.induction_on with
   | empty => unfold YKV;simp
   | insert a S ha ih => rw[Finset.sum_insert ha,uwC,ih,Finset.sum_insert ha]
  rw[am,udi,udi]
  have aJ:(if i % 2=0/\j % 2=0 then A0 (i/2) (j/2)
    else if i % 2=0/\j % 2=1 then C0 (i/2) (j/2)
    else 0) =
    ∑ e:Jsx wY W_F 1,
     if i % 2=0/\j % 2=0 then
      (if e.1.1=0/\e.1.2.1=0 then
       f_coord e*(Nat.choose e.1.2.2.2 (i/2):F)*(x0 ^ 2) ^ (e.1.2.2.2-i/2) *
        ((Nat.choose e.1.2.2.1 (j/2):F)*(y0 ^ 2) ^ (e.1.2.2.1-j/2))
       else if e.1.1=0/\e.1.2.1=1 then
       f_coord e*y0*(Nat.choose e.1.2.2.2 (i/2):F)*(x0 ^ 2) ^ (e.1.2.2.2-i/2) *
        ((Nat.choose e.1.2.2.1 (j/2):F)*(y0 ^ 2) ^ (e.1.2.2.1-j/2))
       else 0)
     else if i % 2=0/\j % 2=1 then
      (if e.1.1=0/\e.1.2.1=1 then
       f_coord e*(Nat.choose e.1.2.2.2 (i/2):F)*(x0 ^ 2) ^ (e.1.2.2.2-i/2) *
        ((Nat.choose e.1.2.2.1 (j/2):F)*(y0 ^ 2) ^ (e.1.2.2.1-j/2))
       else 0)
     else 0:=by
   split_ifs<;>[rfl;rfl;simp]
  rw[aJ]
  apply Finset.sum_congr rfl;intro ⟨⟨k1,r1,b1,a1⟩,he⟩ _
  have ao:=(uew wY W_F 1 av k1 r1 b1 a1).mp he
  have aj:(k1=0/\r1=0)\/(k1=0/\r1=1)\/(k1=1/\r1=0):=by omega
  rcases aj with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  ·
   simp only[true_and,false_and,zero_ne_one,one_ne_zero,and_false,↓reduceIte]
   rw[ukZ,ukZ,YMv,uoE,YMv,uoE,uoE,YMy]
   simp only[C_comp,pow_comp,X_comp,← map_pow,al,ak]
   rw[show C (C (f_coord ⟨(0,0,b1,a1),he⟩)) *
     C (∑ l∈Finset.range (a1+1),C ((Nat.choose a1 l:F)*(x0 ^ 2) ^ (a1-l))*X ^ (2*l)) *
     (∑ m∈Finset.range (b1+1),C (C ((Nat.choose b1 m:F)*(y0 ^ 2) ^ (b1-m)))*X ^ (2*m)) =
     ∑ m∈Finset.range (b1+1),
      C (∑ l∈Finset.range (a1+1),
       C (f_coord ⟨(0,0,b1,a1),he⟩*(Nat.choose a1 l:F)*(x0 ^ 2) ^ (a1-l) *
        ((Nat.choose b1 m:F)*(y0 ^ 2) ^ (b1-m)))*X ^ (2*l))*X ^ (2*m) by
    rw[Finset.mul_sum];apply Finset.sum_congr rfl;intro m _
    rw[← mul_assoc,← map_mul,← map_mul,Finset.mul_sum,Finset.sum_mul]
    congr 1;congr 1;apply Finset.sum_congr rfl;intro l _
    simp only[map_mul];ring]
   rw[udi,udi]
   simp_rw[coeff_C_mul_X_pow]
   split_ifs with hij1 hij2
   ·rcases hij1 with ⟨hi,hj⟩
    by_cases hm:j/2<b1+1
    ·rw[Finset.sum_eq_single (j/2)]
     ·rw[if_pos (by omega),udi]
      by_cases hl:i/2<a1+1
      ·rw[Finset.sum_eq_single (i/2)]
       ·rw[coeff_C_mul_X_pow,if_pos (by omega)]
       ·intro l _ ai;rw[coeff_C_mul_X_pow,if_neg (by omega)]
       ·intro hnot;exact absurd (Finset.mem_range.mpr hl) hnot
      ·rw[Nat.choose_eq_zero_of_lt (n:=a1) (k:=i/2) (by omega)];simp only[Nat.cast_zero,mul_zero,zero_mul]
       apply Finset.sum_eq_zero;intro l hl'
       have:=Finset.mem_range.mp hl'
       rw[coeff_C_mul_X_pow,if_neg (by omega)]
     ·intro m _ ai;rw[if_neg (by omega),coeff_zero]
     ·intro hnot;exact absurd (Finset.mem_range.mpr hm) hnot
    ·rw[Nat.choose_eq_zero_of_lt (n:=b1) (k:=j/2) (by omega)];simp only[Nat.cast_zero,zero_mul,mul_zero]
     apply Finset.sum_eq_zero;intro m hm'
     have:=Finset.mem_range.mp hm'
     rw[if_neg (by omega),coeff_zero]
   ·
    apply Finset.sum_eq_zero;intro m _
    rw[if_neg (by omega),coeff_zero]
   ·
    apply Finset.sum_eq_zero;intro m _
    by_cases hmj:j=2*m
    ·rw[if_pos hmj,udi]
     apply Finset.sum_eq_zero;intro l _
     rw[coeff_C_mul_X_pow,if_neg (by omega)]
    ·rw[if_neg hmj,coeff_zero]
  ·
   simp only[true_and,false_and,zero_ne_one,one_ne_zero,and_false,↓reduceIte]
   rw[ukZ,ukZ,ukZ,YMv,YMy,uoE,YMv,
    uoE,uoE,YMy]
   simp only[C_comp,pow_comp,X_comp,← map_pow,al,ak]
   rw[show C (C (f_coord ⟨(0,1,b1,a1),he⟩))*(C (C y0)+X) *
     C (∑ l∈Finset.range (a1+1),C ((Nat.choose a1 l:F)*(x0 ^ 2) ^ (a1-l))*X ^ (2*l)) *
     (∑ m∈Finset.range (b1+1),C (C ((Nat.choose b1 m:F)*(y0 ^ 2) ^ (b1-m)))*X ^ (2*m)) =
     (∑ m∈Finset.range (b1+1),
      C (∑ l∈Finset.range (a1+1),
       C (f_coord ⟨(0,1,b1,a1),he⟩*y0*(Nat.choose a1 l:F)*(x0 ^ 2) ^ (a1-l) *
        ((Nat.choose b1 m:F)*(y0 ^ 2) ^ (b1-m)))*X ^ (2*l))*X ^ (2*m)) +
     (∑ m∈Finset.range (b1+1),
      C (∑ l∈Finset.range (a1+1),
       C (f_coord ⟨(0,1,b1,a1),he⟩*(Nat.choose a1 l:F)*(x0 ^ 2) ^ (a1-l) *
        ((Nat.choose b1 m:F)*(y0 ^ 2) ^ (b1-m)))*X ^ (2*l))*X ^ (2*m+1)) by
    rw[← Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro m _
    rw[pow_succ,show ∀ p1 p2 p3 p4:Jas F,p1*(p2+X)*p3*(p4*X ^ (2*m)) =
     (p1*p2*p3*p4)*X ^ (2*m)+(p1*p3*p4)*(X ^ (2*m)*X) by intros;ring]
    refine congrArg₂ (· + ·) ?_ ?_
    ·congr 1;simp only[← map_mul,Finset.mul_sum,Finset.sum_mul];congr 1
     apply Finset.sum_congr rfl;intro l _
     simp only[map_mul];ring
    ·congr 1;simp only[← map_mul,Finset.mul_sum,Finset.sum_mul];congr 1
     apply Finset.sum_congr rfl;intro l _
     simp only[map_mul];ring]
   rw[coeff_add,coeff_add,udi,udi,udi,udi]
   simp_rw[coeff_C_mul_X_pow]
   split_ifs with hij1 hij2
   ·rcases hij1 with ⟨hi,hj⟩
    have aA:(∑ m∈Finset.range (b1+1),
      (if j=2*m+1 then ∑ l∈Finset.range (a1+1),
       C (f_coord ⟨(0,1,b1,a1),he⟩*(Nat.choose a1 l:F)*(x0 ^ 2) ^ (a1-l) *
        ((Nat.choose b1 m:F)*(y0 ^ 2) ^ (b1-m)))*X ^ (2*l) else 0).coeff i)=0:=by
     apply Finset.sum_eq_zero;intro m _;rw[if_neg (by omega),coeff_zero]
    rw[aA,add_zero]
    by_cases hm:j/2<b1+1
    ·rw[Finset.sum_eq_single (j/2)]
     ·rw[if_pos (by omega),udi]
      by_cases hl:i/2<a1+1
      ·rw[Finset.sum_eq_single (i/2)]
       ·rw[coeff_C_mul_X_pow,if_pos (by omega)]
       ·intro l _ ai;rw[coeff_C_mul_X_pow,if_neg (by omega)]
       ·intro hnot;exact absurd (Finset.mem_range.mpr hl) hnot
      ·rw[Nat.choose_eq_zero_of_lt (n:=a1) (k:=i/2) (by omega)];simp only[Nat.cast_zero,mul_zero,zero_mul]
       apply Finset.sum_eq_zero;intro l hl'
       have:=Finset.mem_range.mp hl';rw[coeff_C_mul_X_pow,if_neg (by omega)]
     ·intro m _ ai;rw[if_neg (by omega),coeff_zero]
     ·intro hnot;exact absurd (Finset.mem_range.mpr hm) hnot
    ·rw[Nat.choose_eq_zero_of_lt (n:=b1) (k:=j/2) (by omega)];simp only[Nat.cast_zero,zero_mul,mul_zero]
     apply Finset.sum_eq_zero;intro m hm'
     have:=Finset.mem_range.mp hm';rw[if_neg (by omega),coeff_zero]
   ·rcases hij2 with ⟨hi,hj⟩
    have aq:(∑ m∈Finset.range (b1+1),
      (if j=2*m then ∑ l∈Finset.range (a1+1),
       C (f_coord ⟨(0,1,b1,a1),he⟩*y0*(Nat.choose a1 l:F)*(x0 ^ 2) ^ (a1-l) *
        ((Nat.choose b1 m:F)*(y0 ^ 2) ^ (b1-m)))*X ^ (2*l) else 0).coeff i)=0:=by
     apply Finset.sum_eq_zero;intro m _;rw[if_neg (by omega),coeff_zero]
    rw[aq,zero_add]
    by_cases hm:j/2<b1+1
    ·rw[Finset.sum_eq_single (j/2)]
     ·rw[if_pos (by omega),udi]
      by_cases hl:i/2<a1+1
      ·rw[Finset.sum_eq_single (i/2)]
       ·rw[coeff_C_mul_X_pow,if_pos (by omega)]
       ·intro l _ ai;rw[coeff_C_mul_X_pow,if_neg (by omega)]
       ·intro hnot;exact absurd (Finset.mem_range.mpr hl) hnot
      ·rw[Nat.choose_eq_zero_of_lt (n:=a1) (k:=i/2) (by omega)];simp only[Nat.cast_zero,mul_zero,zero_mul]
       apply Finset.sum_eq_zero;intro l hl'
       have:=Finset.mem_range.mp hl';rw[coeff_C_mul_X_pow,if_neg (by omega)]
     ·intro m _ ai;rw[if_neg (by omega),coeff_zero]
     ·intro hnot;exact absurd (Finset.mem_range.mpr hm) hnot
    ·rw[Nat.choose_eq_zero_of_lt (n:=b1) (k:=j/2) (by omega)];simp only[Nat.cast_zero,zero_mul,mul_zero]
     apply Finset.sum_eq_zero;intro m hm'
     have:=Finset.mem_range.mp hm';rw[if_neg (by omega),coeff_zero]
   ·
    have hi_odd:i % 2=1:=by omega
    have h1:(∑ m∈Finset.range (b1+1),(if j=2*m then ∑ l∈Finset.range (a1+1),
      C (f_coord ⟨(0,1,b1,a1),he⟩*y0*(Nat.choose a1 l:F)*(x0 ^ 2) ^ (a1-l) *
       ((Nat.choose b1 m:F)*(y0 ^ 2) ^ (b1-m)))*X ^ (2*l) else 0).coeff i)=0:=by
     apply Finset.sum_eq_zero;intro m _
     split_ifs
     ·rw[udi];apply Finset.sum_eq_zero;intro l _;rw[coeff_C_mul_X_pow,if_neg (by omega)]
     ·simp
    have h2:(∑ m∈Finset.range (b1+1),(if j=2*m+1 then ∑ l∈Finset.range (a1+1),
      C (f_coord ⟨(0,1,b1,a1),he⟩*(Nat.choose a1 l:F)*(x0 ^ 2) ^ (a1-l) *
       ((Nat.choose b1 m:F)*(y0 ^ 2) ^ (b1-m)))*X ^ (2*l) else 0).coeff i)=0:=by
     apply Finset.sum_eq_zero;intro m _
     split_ifs
     ·rw[udi];apply Finset.sum_eq_zero;intro l _;rw[coeff_C_mul_X_pow,if_neg (by omega)]
     ·simp
    rw[h1,h2,add_zero]
  ·
   simp only[true_and,false_and,zero_ne_one,one_ne_zero,and_false,↓reduceIte]
   unfold YKV;simp
 have aB:∀ i j,((YKV x0 y0 (Fpoly.coeff 1)).coeff j).coeff i =
   if i % 2=0/\j % 2=0 then A1 (i/2) (j/2)
   else if i % 2=1/\j % 2=0 then C0 (i/2) (j/2)
   else 0:=by
  intro i j
  have aR:Fpoly.coeff 1 =
    ∑ e:Jsx wY W_F 1,
     if e.1.1=1/\e.1.2.1=0 then
      C (C (f_coord e))*(C (X ^ 2) ^ e.1.2.2.2)*(X ^ 2) ^ e.1.2.2.1
     else if e.1.1=0/\e.1.2.1=1 then
      C (C (f_coord e))*C X*(C (X ^ 2) ^ e.1.2.2.2)*(X ^ 2) ^ e.1.2.2.1
     else 0:=by
   dsimp[Fpoly];rw[udi]
   apply Finset.sum_congr rfl;intro ⟨⟨k1,r1,b1,a1⟩,he⟩ _
   have ao:=(uew wY W_F 1 av k1 r1 b1 a1).mp he
   have aj:(k1=0/\r1=0)\/(k1=1/\r1=0)\/(k1=0/\r1=1):=by omega
   rcases aj with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
   ·simp only[zero_ne_one,false_and,true_and,and_false,↓reduceIte]
    unfold ucS cC cR cY cX;dsimp only
    rw[pow_zero,pow_zero,one_mul,one_mul,
     show C (C (C (f_coord ⟨(0,0,b1,a1),he⟩))) *
       ((C (C X) ^ 2) ^ a1*(C X ^ 2) ^ b1) =
      C (C (C (f_coord ⟨(0,0,b1,a1),he⟩))*C (X ^ 2) ^ a1*(X ^ 2) ^ b1) by
     simp only[map_mul,map_pow];ring,
     coeff_C,if_neg one_ne_zero]
   ·simp only[true_and,↓reduceIte]
    unfold ucS cC cR cY cX;dsimp only
    rw[pow_one,pow_zero,mul_one,
     show C (C (C (f_coord ⟨(1,0,b1,a1),he⟩))) *
       (X*(C (C X) ^ 2) ^ a1*(C X ^ 2) ^ b1) =
      X*C (C (C (f_coord ⟨(1,0,b1,a1),he⟩))*C (X ^ 2) ^ a1*(X ^ 2) ^ b1) by
     simp only[map_mul,map_pow];ring,
     coeff_X_mul,coeff_C,if_pos rfl]
   ·simp only[zero_ne_one,false_and,↓reduceIte,true_and]
    unfold ucS cC cR cY cX;dsimp only
    rw[pow_zero,pow_one,one_mul,
     show C (C (C (f_coord ⟨(0,1,b1,a1),he⟩))) *
       ((C X+C (C X)*X)*(C (C X) ^ 2) ^ a1*(C X ^ 2) ^ b1) =
      C (C (C (f_coord ⟨(0,1,b1,a1),he⟩))*X*C (X ^ 2) ^ a1*(X ^ 2) ^ b1) +
      X*C (C (C (f_coord ⟨(0,1,b1,a1),he⟩))*C X*C (X ^ 2) ^ a1*(X ^ 2) ^ b1) by
     simp only[map_mul,map_pow];ring,
     coeff_add,coeff_C,if_neg one_ne_zero,zero_add,coeff_X_mul,coeff_C,if_pos rfl]
  rw[aR]
  have am:∀ (S:Finset (Jsx wY W_F 1)) (g:Jsx wY W_F 1->Jas F),
    YKV x0 y0 (∑ e∈S,g e) = ∑ e∈S,YKV x0 y0 (g e):=by
   intro S g;classical
   induction S using Finset.induction_on with
   | empty => unfold YKV;simp
   | insert a S ha ih => rw[Finset.sum_insert ha,uwC,ih,Finset.sum_insert ha]
  rw[am,udi,udi]
  have aJ:(if i % 2=0/\j % 2=0 then A1 (i/2) (j/2)
    else if i % 2=1/\j % 2=0 then C0 (i/2) (j/2)
    else 0) =
    ∑ e:Jsx wY W_F 1,
     if i % 2=0/\j % 2=0 then
      (if e.1.1=1/\e.1.2.1=0 then
       f_coord e*(Nat.choose e.1.2.2.2 (i/2):F)*(x0 ^ 2) ^ (e.1.2.2.2-i/2) *
        ((Nat.choose e.1.2.2.1 (j/2):F)*(y0 ^ 2) ^ (e.1.2.2.1-j/2))
       else if e.1.1=0/\e.1.2.1=1 then
       f_coord e*x0*(Nat.choose e.1.2.2.2 (i/2):F)*(x0 ^ 2) ^ (e.1.2.2.2-i/2) *
        ((Nat.choose e.1.2.2.1 (j/2):F)*(y0 ^ 2) ^ (e.1.2.2.1-j/2))
       else 0)
     else if i % 2=1/\j % 2=0 then
      (if e.1.1=0/\e.1.2.1=1 then
       f_coord e*(Nat.choose e.1.2.2.2 (i/2):F)*(x0 ^ 2) ^ (e.1.2.2.2-i/2) *
        ((Nat.choose e.1.2.2.1 (j/2):F)*(y0 ^ 2) ^ (e.1.2.2.1-j/2))
       else 0)
     else 0:=by
   split_ifs<;>[rfl;rfl;simp]
  rw[aJ]
  apply Finset.sum_congr rfl;intro ⟨⟨k1,r1,b1,a1⟩,he⟩ _
  have ao:=(uew wY W_F 1 av k1 r1 b1 a1).mp he
  have aj:(k1=1/\r1=0)\/(k1=0/\r1=1)\/(k1=0/\r1=0):=by omega
  rcases aj with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  ·simp only[true_and,false_and,zero_ne_one,one_ne_zero,and_false,↓reduceIte]
   rw[ukZ,ukZ,YMv,uoE,YMv,uoE,uoE,YMy]
   simp only[C_comp,pow_comp,X_comp,← map_pow,al,ak]
   rw[show C (C (f_coord ⟨(1,0,b1,a1),he⟩)) *
     C (∑ l∈Finset.range (a1+1),C ((Nat.choose a1 l:F)*(x0 ^ 2) ^ (a1-l))*X ^ (2*l)) *
     (∑ m∈Finset.range (b1+1),C (C ((Nat.choose b1 m:F)*(y0 ^ 2) ^ (b1-m)))*X ^ (2*m)) =
     ∑ m∈Finset.range (b1+1),
      C (∑ l∈Finset.range (a1+1),
       C (f_coord ⟨(1,0,b1,a1),he⟩*(Nat.choose a1 l:F)*(x0 ^ 2) ^ (a1-l) *
        ((Nat.choose b1 m:F)*(y0 ^ 2) ^ (b1-m)))*X ^ (2*l))*X ^ (2*m) by
    rw[Finset.mul_sum];apply Finset.sum_congr rfl;intro m _
    rw[← mul_assoc,← map_mul,← map_mul,Finset.mul_sum,Finset.sum_mul]
    congr 1;congr 1;apply Finset.sum_congr rfl;intro l _
    simp only[map_mul];ring]
   rw[udi,udi];simp_rw[coeff_C_mul_X_pow]
   split_ifs with hij1 hij2
   ·rcases hij1 with ⟨hi,hj⟩
    by_cases hm:j/2<b1+1
    ·rw[Finset.sum_eq_single (j/2)]
     ·rw[if_pos (by omega),udi]
      by_cases hl:i/2<a1+1
      ·rw[Finset.sum_eq_single (i/2)]
       ·rw[coeff_C_mul_X_pow,if_pos (by omega)]
       ·intro l _ ai;rw[coeff_C_mul_X_pow,if_neg (by omega)]
       ·intro hnot;exact absurd (Finset.mem_range.mpr hl) hnot
      ·rw[Nat.choose_eq_zero_of_lt (n:=a1) (k:=i/2) (by omega)];simp only[Nat.cast_zero,mul_zero,zero_mul]
       apply Finset.sum_eq_zero;intro l hl';have:=Finset.mem_range.mp hl';rw[coeff_C_mul_X_pow,if_neg (by omega)]
     ·intro m _ ai;rw[if_neg (by omega),coeff_zero]
     ·intro hnot;exact absurd (Finset.mem_range.mpr hm) hnot
    ·rw[Nat.choose_eq_zero_of_lt (n:=b1) (k:=j/2) (by omega)];simp only[Nat.cast_zero,zero_mul,mul_zero]
     apply Finset.sum_eq_zero;intro m hm';have:=Finset.mem_range.mp hm';rw[if_neg (by omega),coeff_zero]
   ·apply Finset.sum_eq_zero;intro m _
    by_cases hmj:j=2*m
    ·rw[if_pos hmj,udi];apply Finset.sum_eq_zero;intro l _;rw[coeff_C_mul_X_pow,if_neg (by omega)]
    ·rw[if_neg hmj,coeff_zero]
   ·apply Finset.sum_eq_zero;intro m _;rw[if_neg (by omega),coeff_zero]
  ·simp only[true_and,false_and,zero_ne_one,one_ne_zero,and_false,↓reduceIte]
   rw[ukZ,ukZ,ukZ,YMv,YMv,uoE,YMv,
    uoE,uoE,YMy]
   simp only[C_comp,pow_comp,X_comp,← map_pow,al,ak]
   rw[show C (C (f_coord ⟨(0,1,b1,a1),he⟩))*C (C x0+X) *
     C (∑ l∈Finset.range (a1+1),C ((Nat.choose a1 l:F)*(x0 ^ 2) ^ (a1-l))*X ^ (2*l)) *
     (∑ m∈Finset.range (b1+1),C (C ((Nat.choose b1 m:F)*(y0 ^ 2) ^ (b1-m)))*X ^ (2*m)) =
     ∑ m∈Finset.range (b1+1),
      C ((∑ l∈Finset.range (a1+1),
        C (f_coord ⟨(0,1,b1,a1),he⟩*x0*(Nat.choose a1 l:F)*(x0 ^ 2) ^ (a1-l) *
         ((Nat.choose b1 m:F)*(y0 ^ 2) ^ (b1-m)))*X ^ (2*l)) +
        (∑ l∈Finset.range (a1+1),
        C (f_coord ⟨(0,1,b1,a1),he⟩*(Nat.choose a1 l:F)*(x0 ^ 2) ^ (a1-l) *
         ((Nat.choose b1 m:F)*(y0 ^ 2) ^ (b1-m)))*X ^ (2*l+1)))*X ^ (2*m) by
    rw[Finset.mul_sum];apply Finset.sum_congr rfl;intro m _
    rw[← mul_assoc,← map_mul,← map_mul,← map_mul,← Finset.sum_add_distrib]
    congr 1;congr 1
    rw[show C (f_coord ⟨(0,1,b1,a1),he⟩)*(C x0+X) *
     (∑ l∈Finset.range (a1+1),C ((Nat.choose a1 l:F)*(x0 ^ 2) ^ (a1-l))*X ^ (2*l)) *
     C ((Nat.choose b1 m:F)*(y0 ^ 2) ^ (b1-m)) =
     ∑ l∈Finset.range (a1+1),
      (C (f_coord ⟨(0,1,b1,a1),he⟩)*(C x0+X) *
       (C ((Nat.choose a1 l:F)*(x0 ^ 2) ^ (a1-l))*X ^ (2*l)) *
       C ((Nat.choose b1 m:F)*(y0 ^ 2) ^ (b1-m))) by
     rw[Finset.mul_sum,Finset.sum_mul]]
    apply Finset.sum_congr rfl;intro l _
    rw[pow_succ];simp only[map_mul];ring]
   rw[udi,udi];simp_rw[coeff_C_mul_X_pow]
   split_ifs with hij1 hij2
   ·rcases hij1 with ⟨hi,hj⟩
    by_cases hm:j/2<b1+1
    ·rw[Finset.sum_eq_single (j/2)]
     ·rw[if_pos (by omega),coeff_add,udi,udi]
      have aA:(∑ l∈Finset.range (a1+1),(C (f_coord ⟨(0,1,b1,a1),he⟩ *
        (Nat.choose a1 l:F)*(x0 ^ 2) ^ (a1-l) *
        ((Nat.choose b1 (j/2):F)*(y0 ^ 2) ^ (b1-j/2)))*X ^ (2*l+1)).coeff i)=0:=by
       apply Finset.sum_eq_zero;intro l _;rw[coeff_C_mul_X_pow,if_neg (by omega)]
      rw[aA,add_zero]
      by_cases hl:i/2<a1+1
      ·rw[Finset.sum_eq_single (i/2)]
       ·rw[coeff_C_mul_X_pow,if_pos (by omega)]
       ·intro l _ ai;rw[coeff_C_mul_X_pow,if_neg (by omega)]
       ·intro hnot;exact absurd (Finset.mem_range.mpr hl) hnot
      ·rw[Nat.choose_eq_zero_of_lt (n:=a1) (k:=i/2) (by omega)];simp only[Nat.cast_zero,mul_zero,zero_mul]
       apply Finset.sum_eq_zero;intro l hl';have:=Finset.mem_range.mp hl';rw[coeff_C_mul_X_pow,if_neg (by omega)]
     ·intro m _ ai;rw[if_neg (by omega),coeff_zero]
     ·intro hnot;exact absurd (Finset.mem_range.mpr hm) hnot
    ·rw[Nat.choose_eq_zero_of_lt (n:=b1) (k:=j/2) (by omega)];simp only[Nat.cast_zero,zero_mul,mul_zero]
     apply Finset.sum_eq_zero;intro m hm';have:=Finset.mem_range.mp hm';rw[if_neg (by omega),coeff_zero]
   ·rcases hij2 with ⟨hi,hj⟩
    by_cases hm:j/2<b1+1
    ·rw[Finset.sum_eq_single (j/2)]
     ·rw[if_pos (by omega),coeff_add,udi,udi]
      have aq:(∑ l∈Finset.range (a1+1),(C (f_coord ⟨(0,1,b1,a1),he⟩*x0 *
        (Nat.choose a1 l:F)*(x0 ^ 2) ^ (a1-l) *
        ((Nat.choose b1 (j/2):F)*(y0 ^ 2) ^ (b1-j/2)))*X ^ (2*l)).coeff i)=0:=by
       apply Finset.sum_eq_zero;intro l _;rw[coeff_C_mul_X_pow,if_neg (by omega)]
      rw[aq,zero_add]
      by_cases hl:i/2<a1+1
      ·rw[Finset.sum_eq_single (i/2)]
       ·rw[coeff_C_mul_X_pow,if_pos (by omega)]
       ·intro l _ ai;rw[coeff_C_mul_X_pow,if_neg (by omega)]
       ·intro hnot;exact absurd (Finset.mem_range.mpr hl) hnot
      ·rw[Nat.choose_eq_zero_of_lt (n:=a1) (k:=i/2) (by omega)];simp only[Nat.cast_zero,mul_zero,zero_mul]
       apply Finset.sum_eq_zero;intro l hl';have:=Finset.mem_range.mp hl';rw[coeff_C_mul_X_pow,if_neg (by omega)]
     ·intro m _ ai;rw[if_neg (by omega),coeff_zero]
     ·intro hnot;exact absurd (Finset.mem_range.mpr hm) hnot
    ·rw[Nat.choose_eq_zero_of_lt (n:=b1) (k:=j/2) (by omega)];simp only[Nat.cast_zero,zero_mul,mul_zero]
     apply Finset.sum_eq_zero;intro m hm';have:=Finset.mem_range.mp hm';rw[if_neg (by omega),coeff_zero]
   ·apply Finset.sum_eq_zero;intro m _;rw[if_neg (by omega),coeff_zero]
  ·simp only[true_and,false_and,zero_ne_one,one_ne_zero,and_false,↓reduceIte]
   unfold YKV;simp
 constructor
 ·intro i j hij
  rw[aw]
  split_ifs with h1 h2
  ·exact aD (i/2) (j/2) (by omega)
  ·exact ap (i/2) (j/2) (by omega)
  ·rfl
 ·intro i j hij
  rw[aB]
  split_ifs with h1 h2
  ·exact aG (i/2) (j/2) (by omega)
  ·exact ap (i/2) (j/2) (by omega)
  ·rfl
noncomputable def YMG (F:Type*) [Field F] [Fintype F] [CharP F 2]:F ≃+* F:=
 RingEquiv.ofBijective (frobenius F 2)
  ((Fintype.bijective_iff_injective_and_card (frobenius F 2)).mpr
   ⟨frobenius_inj F 2,rfl⟩)
lemma YN0 {F:Type*} [Field F] [Fintype F] [CharP F 2] (a:F) :
  ((YMG F).symm a) ^ 2=a:=by
 have h:=(YMG F).apply_symm_apply a
 change frobenius F 2 ((YMG F).symm a)=a at h
 rwa [frobenius_def] at h

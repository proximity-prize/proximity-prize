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
def stepGain (m w i:ℕ):ℕ :=
 (m-w*i)-(m-w*(i+1))
lemma uDeL (m w k:ℕ) :
  ∑ i∈Finset.range k,stepGain m w i=m-(m-w*k):=by
 induction k with
 | zero=>simp[stepGain]
 | succ k ih =>
   rw[Finset.sum_range_succ,ih];unfold stepGain;have h1:m-w*(k+1) <= m-w*k:=Nat.sub_le_sub_left (Nat.mul_le_mul_left w (Nat.le_succ k)) m;have h2:m-w*k <= m:=Nat.sub_le m (w*k);omega
lemma uA8v (m w k:ℕ) :
  m-w*k + ∑ i∈Finset.range k,stepGain m w i=m:=by
 rw[uDeL];have:m-w*k <= m:=Nat.sub_le m (w*k);omega
def u3n (a e b f w:ℕ):List ℕ :=
 let c:List ℕ:=(List.range a).flatMap fun i=>List.replicate b (stepGain e w i)
 let d:List ℕ:=(List.range b).flatMap fun j=>List.replicate a (stepGain f w j)
 (c ++ d).mergeSort (· >= ·)
def uk7 (a c b d w:ℕ):ℕ :=
 if a=0 then b*c
 else if b=0 then a*d
 else b*c+a*d-((u3n a c b d w).take (a*b)).sum
def ug0 (a c b d:ℕ):ℕ :=
 if a=0 then b*c
 else if b=0 then a*d
 else b*c+a*d+(a-c)*(b-d)-a*b
private lemma uA3N {α β:Type*} {l:List α} {f g:α -> List β}(h:∀ x∈l,(f x).Sublist (g x)):(l.flatMap f).Sublist (l.flatMap g):=by
 induction l with
 | nil=>simp
 | cons x xs ih =>
   simp only[List.flatMap_cons];exact (h x (by simp)).append (ih fun y hy=>h y (by simp[hy]))
private lemma uAUk (n:ℕ)(f:ℕ -> ℕ) :
  ((List.range n).map f).sum = ∑ i∈Finset.range n,f i:=by
 induction n with
 | zero=>simp
 | succ n ih =>
   rw[List.range_succ,List.map_append,List.sum_append,ih,Finset.sum_range_succ];simp
private lemma uA3P {α:Type*}(l:List α)(f:α -> List ℕ) :
  (l.flatMap f).sum=(l.map fun x=>(f x).sum).sum:=by
 induction l with
 | nil=>simp
 | cons x xs ih =>
   simp[List.flatMap_cons,List.sum_append,ih]
lemma uBOm {s l:List ℕ}(r:s.Sublist l) :
  s.sum<=((l.mergeSort (· >= ·)).take s.length).sum:=by
 have p:(l.mergeSort (· >= ·)).Perm l:=List.mergeSort_perm l (· >= ·)
 have n:(l.mergeSort (· >= ·)).Pairwise (· >= ·) :=
  List.pairwise_mergeSort' (· >= ·) l
 have q:∀ (L:List ℕ),L.Pairwise (· >= ·) ->
   ∀ (S:Multiset ℕ),S<=(L:Multiset ℕ) -> S.sum<=(L.take (Multiset.card S)).sum:=by
  intro L hL
  induction L with
  | nil =>
    intro S hS
    have:S=0:=Multiset.le_zero.mp hS
    simp[this]
  | cons a t ih =>
    intro S hS
    have j:t.Pairwise (· >= ·):=(List.pairwise_cons.mp hL).2
    have ha:∀ x∈t,a>=x:=(List.pairwise_cons.mp hL).1
    by_cases g:S=0
    .simp[g]
    .by_cases h:a∈S
     .obtain ⟨S',rfl⟩:=Multiset.exists_cons_of_mem h
      have o:S'<=(t:Multiset ℕ):=by
       rw[<- Multiset.cons_le_cons_iff a]
       exact hS
      have c:Multiset.card (a ::ₘ S')=Multiset.card S'+1:=Multiset.card_cons a S'
      rw[c,List.take_succ_cons,List.sum_cons,Multiset.sum_cons]
      exact Nat.add_le_add_left (ih j S' o) a
     .obtain ⟨b,hb⟩:=Multiset.exists_mem_of_ne_zero g
      obtain ⟨S',rfl⟩:=Multiset.exists_cons_of_mem hb
      have f:b ::ₘ S'<=(t:Multiset ℕ):=by
       have e:∀ x,Multiset.count x (b ::ₘ S')<=Multiset.count x (t:Multiset ℕ):=by
        intro x
        have d:=Multiset.le_iff_count.mp hS x
        change Multiset.count x (b ::ₘ S')<=Multiset.count x (a ::ₘ (t:Multiset ℕ)) at d
        by_cases i:x=a
        .subst i
         have h0:Multiset.count x (b ::ₘ S')=0:=Multiset.count_eq_zero.mpr h
         omega
        .rw[Multiset.count_cons_of_ne i] at d
         exact d
       exact Multiset.le_iff_count.mpr e
      have m:S'<=(t:Multiset ℕ):=(Multiset.le_cons_self S' b).trans f
      have k:b∈t:=by
       have:b∈(t:Multiset ℕ):=Multiset.mem_of_le f (Multiset.mem_cons_self b S')
       simpa using this
      have v:b<=a:=ha b k
      have c:Multiset.card (b ::ₘ S')=Multiset.card S'+1:=Multiset.card_cons b S'
      rw[c,List.take_succ_cons,List.sum_cons,Multiset.sum_cons]
      exact Nat.add_le_add v (ih j S' m)
 have e:(s:Multiset ℕ)<=((l.mergeSort (· >= ·)):Multiset ℕ):=by
  rw[Multiset.coe_eq_coe.mpr p]
  exact Multiset.coe_le.mpr r.subperm
 simpa using q (l.mergeSort (· >= ·)) n (s:Multiset ℕ) e
lemma uDhS (a e b f w:ℕ)(c:Fin b -> ℕ)(d:Fin a -> ℕ)(k:∀ r,c r<=a)(l:∀ r',d r'<=b)(aa:(∑ r:Fin b,c r)+(∑ r':Fin a,d r')=a*b) :
  uk7 a e b f w <=
   (∑ r:Fin b,(e-w*c r))+(∑ r':Fin a,(f-w*d r')):=by
 by_cases j:a=0
 .subst j
  simp only[uk7,↓reduceIte,Finset.univ_eq_empty,Finset.sum_empty,add_zero];have ab:∀ r:Fin b,c r=0:=fun r=>Nat.eq_zero_of_le_zero (k r)
  simp[ab]
 by_cases n:b=0
 .subst n
  simp only[uk7,j,↓reduceIte,Finset.univ_eq_empty,Finset.sum_empty,zero_add];have ac:∀ r':Fin a,d r'=0:=fun r'=>Nat.eq_zero_of_le_zero (l r')
  simp[ac]
 unfold uk7;simp only[j,n,↓reduceIte]
 have ad:(∑ r:Fin b,(e-w*c r)) +
   (∑ r:Fin b,∑ u∈Finset.range (c r),stepGain e w u)=b*e:=by
  rw[<- Finset.sum_add_distrib]
  simp_rw[uA8v]
  simp
 have ae:(∑ r':Fin a,(f-w*d r')) +
   (∑ r':Fin a,∑ v∈Finset.range (d r'),stepGain f w v)=a*f:=by
  rw[<- Finset.sum_add_distrib]
  simp_rw[uA8v]
  simp
 let g:List ℕ:=(List.range a).flatMap fun u =>
  List.replicate ((Finset.univ.filter fun r:Fin b=>u < c r).card) (stepGain e w u)
 let i:List ℕ:=(List.range b).flatMap fun v =>
  List.replicate ((Finset.univ.filter fun r':Fin a=>v<d r').card) (stepGain f w v)
 let o:List ℕ:=(List.range a).flatMap fun u=>List.replicate b (stepGain e w u)
 let p:List ℕ:=(List.range b).flatMap fun v=>List.replicate a (stepGain f w v)
 have t:g.Sublist o:=uA3N fun u _ =>
  (List.replicate_sublist_replicate _).mpr (by
   have:=Finset.card_le_univ (Finset.univ.filter fun r:Fin b=>u < c r)
   simpa using this)
 have x:i.Sublist p:=uA3N fun v _ =>
  (List.replicate_sublist_replicate _).mpr (by
   have:=Finset.card_le_univ (Finset.univ.filter fun r':Fin a=>v<d r')
   simpa using this)
 have hsub:(g ++ i).Sublist (o ++ p):=t.append x
 have q:g.length = ∑ r:Fin b,c r:=by
  have h1:g.length = ∑ u∈Finset.range a,(Finset.univ.filter fun r:Fin b=>u < c r).card:=by
   simp only[g,List.length_flatMap,List.length_replicate];exact uAUk a _
  rw[h1]
  simp_rw[Finset.card_filter]
  rw[Finset.sum_comm];apply Finset.sum_congr rfl;intro r _
  have:(∑ u∈Finset.range a,if u < c r then 1 else 0)=(Finset.range (c r)).card:=by
   rw[<- Finset.card_filter];congr 1;ext u;simp only[Finset.mem_filter,Finset.mem_range];constructor
   .intro h;exact h.2
   .intro h;exact ⟨lt_of_lt_of_le h (k r),h⟩
  rw[this,Finset.card_range]
 have s:i.length = ∑ r':Fin a,d r':=by
  have h1:i.length = ∑ v∈Finset.range b,(Finset.univ.filter fun r':Fin a=>v<d r').card:=by
   simp only[i,List.length_flatMap,List.length_replicate];exact uAUk b _
  rw[h1]
  simp_rw[Finset.card_filter]
  rw[Finset.sum_comm];apply Finset.sum_congr rfl;intro r' _
  have:(∑ v∈Finset.range b,if v<d r' then 1 else 0)=(Finset.range (d r')).card:=by
   rw[<- Finset.card_filter];congr 1;ext v;simp only[Finset.mem_filter,Finset.mem_range];constructor
   .intro h;exact h.2
   .intro h;exact ⟨lt_of_lt_of_le h (l r'),h⟩
  rw[this,Finset.card_range]
 have y:g.sum = ∑ r:Fin b,∑ u∈Finset.range (c r),stepGain e w u:=by
  have h1:g.sum = ∑ u∈Finset.range a,
    (Finset.univ.filter fun r:Fin b=>u < c r).card*stepGain e w u:=by
   rw[show g.sum=((List.range a).map fun u =>
      (List.replicate ((Finset.univ.filter fun r:Fin b=>u < c r).card) (stepGain e w u)).sum).sum from
     uA3P _ _]
   simp only[List.sum_replicate,smul_eq_mul];exact uAUk a _
  rw[h1]
  have h2:∀ u,(Finset.univ.filter fun r:Fin b=>u < c r).card*stepGain e w u =
    ∑ r:Fin b,if u < c r then stepGain e w u else 0:=by
   intro u;rw[<- Finset.sum_filter,Finset.sum_const,smul_eq_mul]
  simp_rw[h2]
  rw[Finset.sum_comm];apply Finset.sum_congr rfl;intro r _;rw[<- Finset.sum_filter];congr 1;ext u;simp only[Finset.mem_filter,Finset.mem_range];exact ⟨fun h=>h.2,fun h=>⟨lt_of_lt_of_le h (k r),h⟩⟩
 have z:i.sum = ∑ r':Fin a,∑ v∈Finset.range (d r'),stepGain f w v:=by
  have h1:i.sum = ∑ v∈Finset.range b,
    (Finset.univ.filter fun r':Fin a=>v<d r').card*stepGain f w v:=by
   rw[show i.sum=((List.range b).map fun v =>
      (List.replicate ((Finset.univ.filter fun r':Fin a=>v<d r').card) (stepGain f w v)).sum).sum from
     uA3P _ _]
   simp only[List.sum_replicate,smul_eq_mul];exact uAUk b _
  rw[h1]
  have h2:∀ v,(Finset.univ.filter fun r':Fin a=>v<d r').card*stepGain f w v =
    ∑ r':Fin a,if v<d r' then stepGain f w v else 0:=by
   intro v;rw[<- Finset.sum_filter,Finset.sum_const,smul_eq_mul]
  simp_rw[h2]
  rw[Finset.sum_comm];apply Finset.sum_congr rfl;intro r' _;rw[<- Finset.sum_filter];congr 1;ext v;simp only[Finset.mem_filter,Finset.mem_range];exact ⟨fun h=>h.2,fun h=>⟨lt_of_lt_of_le h (l r'),h⟩⟩
 have m:=uBOm hsub;rw[List.length_append,q,s,aa,List.sum_append,y,z] at m
 change (∑ r:Fin b,∑ u∈Finset.range (c r),stepGain e w u) +
   (∑ r':Fin a,∑ v∈Finset.range (d r'),stepGain f w v) <=
   ((u3n a e b f w).take (a*b)).sum at m
 omega
lemma uAWO {R:Type*} [CommRing R](t:R)(f g:R[X])(a m b n w:ℕ)(ac:f.natDegree<=a)(ad:g.natDegree<=b)(q:∀ i,t ^ (m-w*i)∣f.coeff i)(s:∀ j,t ^ (n-w*j)∣g.coeff j) :
  t ^ uk7 a m b n w∣Polynomial.resultant f g a b:=by
 classical
 rw[Polynomial.resultant,Matrix.det_apply];apply Finset.dvd_sum;intro σ _;rw[Units.smul_def,zsmul_eq_mul];apply dvd_mul_of_dvd_right
 by_cases l:∃ j:Fin (a+b),Polynomial.sylvester f g a b (σ j) j=0
 .obtain ⟨j,hj⟩:=l
  have h0:(∏ i:Fin (a+b),Polynomial.sylvester f g a b (σ i) i)=0 :=
   Finset.prod_eq_zero (Finset.mem_univ j) hj
  rw[h0];exact dvd_zero _
 .push Not at l
  let d:Fin a -> ℕ:=fun r'=>(σ (Fin.castAdd b r')).val-r'.val
  let c:Fin b -> ℕ:=fun r=>(σ (Fin.natAdd a r)).val-r.val
  have e :
   (∀ r':Fin a,r'.val<=(σ (Fin.castAdd b r')).val /\
    (σ (Fin.castAdd b r')).val <= r'.val+b /\
    Polynomial.sylvester f g a b (σ (Fin.castAdd b r')) (Fin.castAdd b r')=g.coeff (d r')) /\
   (∀ r:Fin b,r.val<=(σ (Fin.natAdd a r)).val /\
    (σ (Fin.natAdd a r)).val <= r.val+a /\
    Polynomial.sylvester f g a b (σ (Fin.natAdd a r)) (Fin.natAdd a r)=f.coeff (c r)):=by
   constructor
   .intro r'
    have h:=l (Fin.castAdd b r');simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_left,Set.mem_Icc] at h ⊢;split_ifs at h ⊢ with hc
    .exact ⟨hc.1,hc.2,rfl⟩
    .exact absurd rfl h
   .intro r
    have h:=l (Fin.natAdd a r);simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_right,Set.mem_Icc] at h ⊢;split_ifs at h ⊢ with hc
    .exact ⟨hc.1,hc.2,rfl⟩
    .exact absurd rfl h
  have v:∀ r,c r<=a:=fun r=>by
   have h1:=(e.2 r).1;have h2:=(e.2 r).2.1;dsimp[c];omega
  have hj:∀ r',d r'<=b:=fun r'=>by
   have h1:=(e.1 r').1;have h2:=(e.1 r').2.1;dsimp[d];omega
  have p:(∑ r:Fin b,c r)+(∑ r':Fin a,d r')=a*b:=by
   have x : ∑ k:Fin (a+b),(σ k).val = ∑ k:Fin (a+b),k.val :=
    Equiv.sum_comp σ (fun k:Fin (a+b)=>k.val)
   have z : ∑ k:Fin (a+b),(σ k).val =
     (∑ r':Fin a,(σ (Fin.castAdd b r')).val) +
     (∑ r:Fin b,(σ (Fin.natAdd a r)).val):=Fin.sum_univ_add _
   have y : ∑ k:Fin (a+b),k.val =
     (∑ r':Fin a,r'.val)+(∑ r:Fin b,(a+r.val)):=by
    rw[Fin.sum_univ_add];rfl
   have hG:(∑ r':Fin a,d r')+(∑ r':Fin a,r'.val) =
     ∑ r':Fin a,(σ (Fin.castAdd b r')).val:=by
    rw[<- Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro r' _
    have h1:=(e.1 r').1;dsimp[d];omega
   have hF:(∑ r:Fin b,c r)+(∑ r:Fin b,r.val) =
     ∑ r:Fin b,(σ (Fin.natAdd a r)).val:=by
    rw[<- Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro r _
    have h1:=(e.2 r).1;dsimp[c];omega
   have aa : ∑ r:Fin b,(a+r.val)=b*a + ∑ r:Fin b,r.val:=by
    rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
   have ab:b*a=a*b:=mul_comm b a;omega
  have o:t ^ ((∑ r:Fin b,(m-w*c r))+(∑ r':Fin a,(n-w*d r'))) ∣
    ∏ j:Fin (a+b),Polynomial.sylvester f g a b (σ j) j:=by
   rw[Fin.prod_univ_add,add_comm,pow_add,<- Finset.prod_pow_eq_pow_sum,<- Finset.prod_pow_eq_pow_sum];apply mul_dvd_mul
   .apply Finset.prod_dvd_prod_of_dvd
    intro r' _;simpa [(e.1 r').2.2] using s (d r')
   .apply Finset.prod_dvd_prod_of_dvd
    intro r _;simpa [(e.2 r).2.2] using q (c r)
  exact (pow_dvd_pow t (uDhS a m b n w c d v hj p)).trans o
lemma uC8h {R:Type*} [CommRing R](t:R)(f g:R[X])(c e d l:ℕ)(a8:f.natDegree<=c)(a9:g.natDegree<=d)(hf:∀ i,t ^ (e-i)∣f.coeff i)(hg:∀ j,t ^ (l-j)∣g.coeff j) :
  t ^ ug0 c e d l∣Polynomial.resultant f g c d:=by
 classical
 rw[Polynomial.resultant,Matrix.det_apply];apply Finset.dvd_sum;intro σ _;rw[Units.smul_def,zsmul_eq_mul];apply dvd_mul_of_dvd_right
 by_cases ae:∃ j:Fin (c+d),Polynomial.sylvester f g c d (σ j) j=0
 .obtain ⟨j,hj⟩:=ae
  have h0:(∏ i:Fin (c+d),Polynomial.sylvester f g c d (σ i) i)=0 :=
   Finset.prod_eq_zero (Finset.mem_univ j) hj
  rw[h0];exact dvd_zero _
 .push Not at ae
  let p:Fin c -> ℕ:=fun r'=>(σ (Fin.castAdd d r')).val-r'.val
  let o:Fin d -> ℕ:=fun r=>(σ (Fin.natAdd c r)).val-r.val
  have z :
   (∀ r':Fin c,r'.val<=(σ (Fin.castAdd d r')).val /\
    (σ (Fin.castAdd d r')).val <= r'.val+d /\
    Polynomial.sylvester f g c d (σ (Fin.castAdd d r')) (Fin.castAdd d r')=g.coeff (p r')) /\
   (∀ r:Fin d,r.val<=(σ (Fin.natAdd c r)).val /\
    (σ (Fin.natAdd c r)).val <= r.val+c /\
    Polynomial.sylvester f g c d (σ (Fin.natAdd c r)) (Fin.natAdd c r)=f.coeff (o r)):=by
   constructor
   .intro r'
    have aa:=ae (Fin.castAdd d r');simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_left,Set.mem_Icc] at aa ⊢;split_ifs at aa ⊢ with hc
    .exact ⟨hc.1,hc.2,rfl⟩
    .exact absurd rfl aa
   .intro r
    have aa:=ae (Fin.natAdd c r);simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_right,Set.mem_Icc] at aa ⊢;split_ifs at aa ⊢ with hc
    .exact ⟨hc.1,hc.2,rfl⟩
    .exact absurd rfl aa
  have aQ:(∑ r:Fin d,o r)+(∑ r':Fin c,p r')=c*d:=by
   have a1 : ∑ k:Fin (c+d),(σ k).val = ∑ k:Fin (c+d),k.val :=
    Equiv.sum_comp σ (fun k:Fin (c+d)=>k.val)
   have a3 : ∑ k:Fin (c+d),(σ k).val =
     (∑ r':Fin c,(σ (Fin.castAdd d r')).val) +
     (∑ r:Fin d,(σ (Fin.natAdd c r)).val):=Fin.sum_univ_add _
   have a2 : ∑ k:Fin (c+d),k.val =
     (∑ r':Fin c,r'.val)+(∑ r:Fin d,(c+r.val)):=by
    rw[Fin.sum_univ_add];rfl
   have hG:(∑ r':Fin c,p r')+(∑ r':Fin c,r'.val) =
     ∑ r':Fin c,(σ (Fin.castAdd d r')).val:=by
    rw[<- Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro r' _
    have h1:=(z.1 r').1;dsimp[p];omega
   have hF:(∑ r:Fin d,o r)+(∑ r:Fin d,r.val) =
     ∑ r:Fin d,(σ (Fin.natAdd c r)).val:=by
    rw[<- Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro r _
    have h1:=(z.2 r).1;dsimp[o];omega
   have a4 : ∑ r:Fin d,(c+r.val)=d*c + ∑ r:Fin d,r.val:=by
    rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
   have a7:d*c=c*d:=mul_comm d c;omega
  have aD:t ^ ((∑ r:Fin d,(e-o r))+(∑ r':Fin c,(l-p r'))) ∣
    ∏ j:Fin (c+d),Polynomial.sylvester f g c d (σ j) j:=by
   rw[Fin.prod_univ_add,add_comm,pow_add,<- Finset.prod_pow_eq_pow_sum,<- Finset.prod_pow_eq_pow_sum];apply mul_dvd_mul
   .apply Finset.prod_dvd_prod_of_dvd;intro r' _
    simpa [(z.1 r').2.2] using hg (p r')
   .apply Finset.prod_dvd_prod_of_dvd;intro r _
    simpa [(z.2 r).2.2] using hf (o r)
  have aN:ug0 c e d l<=(∑ r:Fin d,(e-o r))+(∑ r':Fin c,(l-p r')):=by
   by_cases am:c=0
   .subst am;simp only[ug0,↓reduceIte,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    have aV:∀ r:Fin d,o r=0:=fun r=>by
     have h1:=(z.2 r).1;have h2:=(z.2 r).2.1;dsimp[o];omega
    simp[aV]
   by_cases ay:d=0
   .subst ay;simp only[ug0,am,↓reduceIte,Finset.univ_eq_empty,Finset.sum_empty,zero_add]
    have aW:∀ r':Fin c,p r'=0:=fun r'=>by
     have h1:=(z.1 r').1;have h2:=(z.1 r').2.1;change (σ (Fin.castAdd 0 r')).val-r'.val=0;omega
    simp[aW]
   unfold ug0;simp only[am,ay,↓reduceIte]
   have ad:((∑ r:Fin d,(e-o r))+(∑ r':Fin c,(l-p r')):ℤ) =
     (d*e+c*l-c*d:ℤ) +
     ((∑ r:Fin d,(o r-e))+(∑ r':Fin c,(p r' - l)):ℤ):=by
    have hF:(∑ r:Fin d,((e-o r:ℕ):ℤ))-(∑ r:Fin d,((o r-e:ℕ):ℤ)) =
      (d:ℤ)*e - ∑ r:Fin d,(o r:ℤ):=by
     rw[<- Finset.sum_sub_distrib];have:∀ r:Fin d,((e-o r:ℕ):ℤ)-((o r-e:ℕ):ℤ)=(e:ℤ)-o r:=fun r=>by omega
     simp_rw[this,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hG:(∑ r':Fin c,((l-p r':ℕ):ℤ))-(∑ r':Fin c,((p r' - l:ℕ):ℤ)) =
      (c:ℤ)*l - ∑ r':Fin c,(p r':ℤ):=by
     rw[<- Finset.sum_sub_distrib];have:∀ r':Fin c,((l-p r':ℕ):ℤ)-((p r' - l:ℕ):ℤ)=(l:ℤ)-p r':=fun r'=>by omega
     simp_rw[this,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have aj:(∑ r:Fin d,(o r:ℤ))+(∑ r':Fin c,(p r':ℤ))=(c:ℤ)*d:=by
     exact_mod_cast aQ
    push_cast at hF hG ⊢;linarith only[hF,hG,aj]
   by_cases au:e<c/\l<d
   .rcases au with ⟨hmf,hmg⟩
    let a:=c-e;let b:=d-l;let q:=Finset.univ.filter fun r':Fin c=>e+l<=(σ (Fin.castAdd d r')).val
    let s:=Finset.univ.filter fun r:Fin d=>e+l<=(σ (Fin.natAdd c r)).val
    let w:=Finset.univ.filter fun i:Fin (c+d)=>e+l <= i.val
    have aC:w.card=a+b:=by
     have:w=(Finset.Ico (e+l) (c+d)).attach.image (fun x=>⟨x.1,(Finset.mem_Ico.mp x.2).2⟩):=by
      ext i;simp only[w,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image,
       Finset.mem_attach,true_and,Subtype.exists,Finset.mem_Ico]
      constructor
      .intro h;exact ⟨i.val,⟨h,i.isLt⟩,rfl⟩
      .rintro ⟨v,⟨hv,_⟩,rfl⟩;exact hv
     rw[this,Finset.card_image_of_injective _ (fun x y h=>Subtype.ext (congrArg Fin.val h)),
      Finset.card_attach,Nat.card_Ico];omega
    have ag:2*(∑ i∈w,i.val)=(a+b)*(2*(e+l)+(a+b)-1):=by
     have aM : ∑ i∈w,i.val = ∑ t∈Finset.range (a+b),(e+l+t):=by
      refine Finset.sum_bij (fun i _=>i.val-(e+l)) ?_ ?_ ?_ ?_
      .intro i hi;rw[Finset.mem_range];have h1:=(Finset.mem_filter.mp hi).2;dsimp only[a,b];omega
      .intro i1 hi1 i2 hi2 h;apply Fin.ext
       have h1:=(Finset.mem_filter.mp hi1).2;have h2:=(Finset.mem_filter.mp hi2).2;omega
      .intro t ht;rw[Finset.mem_range] at ht
       refine ⟨⟨e+l+t,by dsimp only[a,b] at ht;omega⟩,?_,by simp⟩
       exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp⟩
      .intro i hi;have h1:=(Finset.mem_filter.mp hi).2;omega
     rw[aM,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,smul_eq_mul]
     have ac:2 * ∑ t∈Finset.range (a+b),t=(a+b)*(a+b-1):=by
      have:=Finset.sum_range_id_mul_two (a+b);linarith only[this]
     have h1:1<=a+b:=by dsimp only[a,b];omega
     have h2:1<=2*(e+l)+(a+b):=by omega
     zify [h1,h2] at ac ⊢
     nlinarith only[ac]
    let ab:=Finset.univ.filter fun j:Fin (c+d)=>e+l<=(σ j).val
    have ar:ab=q.image (Fin.castAdd d) ∪ s.image (Fin.natAdd c):=by
     ext j;induction j using Fin.addCases with
     | left r' =>
       simp only[ab,q,s,Finset.mem_union,Finset.mem_image,Finset.mem_filter,
        Finset.mem_univ,true_and]
       constructor
       .intro h;left;exact ⟨r',h,rfl⟩
       .rintro (⟨r'',hr'',heq⟩ | ⟨r,_,heq⟩)
        .have:r''=r':=Fin.castAdd_injective c d heq;subst this;exact hr''
        .exfalso;have:=congrArg Fin.val heq;simp at this;omega
     | right r =>
       simp only[ab,q,s,Finset.mem_union,Finset.mem_image,Finset.mem_filter,
        Finset.mem_univ,true_and]
       constructor
       .intro h;right;exact ⟨r,h,rfl⟩
       .rintro (⟨r',_,heq⟩ | ⟨r'',hr'',heq⟩)
        .exfalso;have:=congrArg Fin.val heq;simp at this;omega
        .have:r''=r:=Fin.natAdd_injective d c heq;subst this;exact hr''
    have ao:Disjoint (q.image (Fin.castAdd d)) (s.image (Fin.natAdd c)):=by
     rw[Finset.disjoint_left];intro j h1 h2
     rcases Finset.mem_image.mp h1 with ⟨r',_,rfl⟩;rcases Finset.mem_image.mp h2 with ⟨r,_,heq⟩;have:=congrArg Fin.val heq;simp at this;omega
    have aB:ab.card=q.card+s.card:=by
     rw[ar,Finset.card_union_of_disjoint ao,
      Finset.card_image_of_injective _ (Fin.castAdd_injective c d),
      Finset.card_image_of_injective _ (Fin.natAdd_injective d c)]
    have ap:ab.image σ=w:=by
     ext i;simp only[ab,w,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
     constructor
     .rintro ⟨j,hj,rfl⟩;exact hj
     .intro hi;exact ⟨σ.symm i,by simpa using hi,by simp⟩
    have aX:q.card+s.card=a+b:=by
     rw[<- aB,<- Finset.card_image_of_injective ab σ.injective,ap,aC]
    have aI:(∑ r'∈q,(σ (Fin.castAdd d r')).val) +
      (∑ r∈s,(σ (Fin.natAdd c r)).val) = ∑ i∈w,i.val:=by
     rw[<- ap,Finset.sum_image (fun _ _ _ _ h=>σ.injective h),ar,
      Finset.sum_union ao,
      Finset.sum_image (fun _ _ _ _ h=>Fin.castAdd_injective c d h),
      Finset.sum_image (fun _ _ _ _ h=>Fin.natAdd_injective d c h)]
    have an:∀ (n:ℕ) (S:Finset (Fin n)),
      2*(∑ x∈S,x.val)+S.card*(S.card+1)<=2*S.card*n:=by
     intro n S
     have av : ∑ t∈Finset.range S.card,t <= ∑ x∈S,(n-1-x.val):=by
      have hT:(S.image (fun x:Fin n=>n-1-x.val)).card=S.card :=
       Finset.card_image_of_injective _ (fun x y h=>Fin.ext (by omega))
      have aq : ∑ y∈S.image (fun x:Fin n=>n-1-x.val),y = ∑ x∈S,(n-1-x.val) :=
       Finset.sum_image (fun x _ y _ h=>Fin.ext (by omega))
      rw[<- aq]
      generalize hU:S.image (fun x:Fin n=>n-1-x.val)=U
      rw[hU] at hT;rw[<- hT]
      clear hT aq hU S n
      induction U using Finset.strongInduction with
      | H U ih =>
        by_cases ax:U = ∅
        .subst ax;simp
        .have aa:U.Nonempty:=Finset.nonempty_iff_ne_empty.mpr ax
         let m:=U.max' aa;have hm:m∈U:=Finset.max'_mem U aa;let U':=U.erase m;have af:U' ⊂ U:=Finset.erase_ssubset hm;have hcard:U.card=U'.card+1:=(Finset.card_erase_add_one hm).symm
         have aU:U'.card <= m:=by
          have aA:U' ⊆ Finset.range m:=by
           intro x hx;rw[Finset.mem_range];have a0:x∈U:=Finset.mem_of_mem_erase hx;have aP:x≠m:=(Finset.mem_erase.mp hx).1;exact lt_of_le_of_ne (Finset.le_max' U x a0) aP
          exact (Finset.card_le_card aA).trans (by simp)
         rw[hcard,Finset.sum_range_succ,<- Finset.add_sum_erase U (fun y=>y) hm]
         have:=ih U' af;dsimp only[U',m] at this aU ⊢;omega
     have ac:2 * ∑ t∈Finset.range S.card,t=S.card*(S.card-1):=by
      have:=Finset.sum_range_id_mul_two S.card;linarith only[this]
     have hadd:(∑ x∈S,x.val)+(∑ x∈S,(n-1-x.val))=S.card*(n-1):=by
      rw[<- Finset.sum_add_distrib];have:∀ x∈S,x.val+(n-1-x.val)=n-1:=fun x _=>by omega
      rw[Finset.sum_congr rfl this,Finset.sum_const,smul_eq_mul]
     by_cases aw:S.card=0
     .have aT:S = ∅:=Finset.card_eq_zero.mp aw;subst aT;simp
     .have aY:1<=n:=by
       obtain ⟨x,_⟩:=Finset.card_pos.mp (Nat.pos_of_ne_zero aw);have hx:=x.isLt;omega
      zify [aY,show 1<=S.card by omega] at av ac hadd ⊢
      nlinarith only[av,ac,hadd]
    have aE:=an c q;have aF:=an d s
    have aJ:(∑ r∈s,((o r:ℤ)-e))+(∑ r'∈q,((p r':ℤ)-l)) <=
      ((∑ r:Fin d,(o r-e))+(∑ r':Fin c,(p r' - l)):ℤ):=by
     have h1 : ∑ r∈s,((o r:ℤ)-e) <= ∑ r:Fin d,((o r-e:ℕ):ℤ):=by
      refine (Finset.sum_le_sum fun r _=>(by omega:((o r:ℤ)-e)<=((o r-e:ℕ):ℤ))).trans ?_
      exact Finset.sum_le_univ_sum_of_nonneg fun r=>Nat.cast_nonneg _
     have h2 : ∑ r'∈q,((p r':ℤ)-l) <= ∑ r':Fin c,((p r' - l:ℕ):ℤ):=by
      refine (Finset.sum_le_sum fun r' _=>(by omega:((p r':ℤ)-l)<=((p r' - l:ℕ):ℤ))).trans ?_
      exact Finset.sum_le_univ_sum_of_nonneg fun r'=>Nat.cast_nonneg _
     push_cast;linarith only[h1,h2]
    have aG:(∑ r∈s,((o r:ℤ)-e))+(∑ r'∈q,((p r':ℤ)-l)) =
      (∑ i∈w,(i.val:ℤ))-(∑ r∈s,(r.val:ℤ))-(∑ r'∈q,(r'.val:ℤ)) -
      (s.card:ℤ)*e-(q.card:ℤ)*l:=by
     have h1 : ∑ r∈s,((o r:ℤ)-e) =
       (∑ r∈s,((σ (Fin.natAdd c r)).val:ℤ))-(∑ r∈s,(r.val:ℤ))-(s.card:ℤ)*e:=by
      have:∀ r∈s,((o r:ℤ)-e)=((σ (Fin.natAdd c r)).val:ℤ)-r.val-e:=fun r _=>by
       have h1:=(z.2 r).1;dsimp[o];omega
      rw[Finset.sum_congr rfl this,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
       Finset.sum_const,nsmul_eq_mul]
     have h2 : ∑ r'∈q,((p r':ℤ)-l) =
       (∑ r'∈q,((σ (Fin.castAdd d r')).val:ℤ))-(∑ r'∈q,(r'.val:ℤ))-(q.card:ℤ)*l:=by
      have:∀ r'∈q,((p r':ℤ)-l)=((σ (Fin.castAdd d r')).val:ℤ)-r'.val-l:=fun r' _=>by
       have h1:=(z.1 r').1;dsimp[p];omega
      rw[Finset.sum_congr rfl this,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
       Finset.sum_const,nsmul_eq_mul]
     have aj:(∑ r'∈q,((σ (Fin.castAdd d r')).val:ℤ)) +
       (∑ r∈s,((σ (Fin.natAdd c r)).val:ℤ)) = ∑ i∈w,(i.val:ℤ):=by
      exact_mod_cast aI
     linarith only[h1,h2,aj]
    have ah:(a:ℤ)*b<=((∑ r:Fin d,(o r-e))+(∑ r':Fin c,(p r' - l)):ℤ):=by
     have aZ:(0:ℤ)<=((q.card:ℤ)-a) ^ 2:=sq_nonneg _
     have aL:2*(∑ i∈w,(i.val:ℤ))=((a:ℤ)+b)*(2*((e:ℤ)+l)+((a:ℤ)+b)-1):=by
      have h2:1<=2*(e+l)+(a+b):=by dsimp only[a,b];omega
      zify [h2] at ag
      push_cast at ag ⊢
      exact ag
     have aR:2*(∑ r'∈q,(r'.val:ℤ))+(q.card:ℤ)*((q.card:ℤ)+1)<=2*(q.card:ℤ)*c:=by
      exact_mod_cast aE
     have aS:2*(∑ r∈s,(r.val:ℤ))+(s.card:ℤ)*((s.card:ℤ)+1)<=2*(s.card:ℤ)*d:=by
      exact_mod_cast aF
     have aO:(q.card:ℤ)+(s.card:ℤ)=(a:ℤ)+b:=by exact_mod_cast aX
     have ak:(c:ℤ)=e+a:=by dsimp only[a];omega
     have al:(d:ℤ)=l+b:=by dsimp only[b];omega
     nlinarith only[aZ,aL,aR,aS,aO,ak,al,aG,aJ]
    have aH:c*d<=d*e+c*l+a*b:=by
     have a5:e<=c:=le_of_lt hmf;have a6:l<=d:=le_of_lt hmg;have ak:(c:ℤ)=e+a:=by dsimp only[a];omega
     have al:(d:ℤ)=l+b:=by dsimp only[b];omega
     zify
     nlinarith only[ak,al]
    have ai:((d*e+c*l+(c-e)*(d-l)-c*d:ℕ):ℤ) <=
      ((∑ r:Fin d,(e-o r))+(∑ r':Fin c,(l-p r')):ℤ):=by
     rw[Nat.cast_sub aH]
     push_cast at ad ah ⊢
     dsimp only[a,b] at ah;linarith only[ad,ah]
    exact_mod_cast ai
   .have aK:(c-e)*(d-l)=0:=by
     rcases not_and_or.mp au with h1 | h2
     .rw[Nat.sub_eq_zero_of_le (not_lt.mp h1),zero_mul]
     .rw[Nat.sub_eq_zero_of_le (not_lt.mp h2),mul_zero]
    rw[aK,add_zero];have az:(0:ℤ)<=((∑ r:Fin d,(o r-e))+(∑ r':Fin c,(p r' - l)):ℤ):=by positivity
    by_cases af:c*d<=d*e+c*l
    .have ai:((d*e+c*l-c*d:ℕ):ℤ) <=
       ((∑ r:Fin d,(e-o r))+(∑ r':Fin c,(l-p r')):ℤ):=by
      rw[Nat.cast_sub af]
      push_cast at ad az ⊢
      linarith only[ad,az]
     exact_mod_cast ai
    .rw[Nat.sub_eq_zero_of_le (le_of_not_ge af)];exact Nat.zero_le _
  exact (pow_dvd_pow t aN).trans aD
end umb
namespace ucn
open Polynomial ubi ubw umb
open scoped BigOperators
section BivarOrd
variable {A:Type*} [CommRing A]
noncomputable def shiftBi (x0 y0:A)(f:BiPoly A):BiPoly A :=
 (f.map (Polynomial.compRingHom (C x0+X))).comp (C (C y0)+X)
def biMultGE (x0 y0:A)(f:BiPoly A)(m:ℕ):Prop :=
 ∀ i j,i+j < m -> ((shiftBi x0 y0 f).coeff j).coeff i=0
def upY (w m:ℕ)(P:BiPoly A):Prop :=
 ∀ j,X ^ (m-w*j)∣P.coeff j
lemma u6K (x0 y0:A)(f:BiPoly A)(m:ℕ) :
  biMultGE x0 y0 f m↔upY 1 m (shiftBi x0 y0 f):=by
 constructor
 .intro h j
  rw[X_pow_dvd_iff];intro i hi;exact h i j (by omega)
 .intro h i j hij
  have a:=(X_pow_dvd_iff).mp (h j);exact a i (by omega)
lemma uwC (x0 y0:A)(f g:BiPoly A) :
  shiftBi x0 y0 (f+g)=shiftBi x0 y0 f+shiftBi x0 y0 g:=by
 unfold shiftBi;simp[Polynomial.map_add,add_comp]
lemma ukZ (x0 y0:A)(f g:BiPoly A) :
  shiftBi x0 y0 (f*g)=shiftBi x0 y0 f*shiftBi x0 y0 g:=by
 unfold shiftBi;simp[Polynomial.map_mul,mul_comp]
lemma shiftBi_C (x0 y0:A)(p:Polynomial A) :
  shiftBi x0 y0 (C p)=C (p.comp (C x0+X)):=by
 unfold shiftBi;simp[map_C,C_comp]
lemma shiftBi_X (x0 y0:A) :
  shiftBi x0 y0 (X:BiPoly A)=C (C y0)+X:=by
 unfold shiftBi;simp
lemma uoE (x0 y0:A)(f:BiPoly A)(n:ℕ) :
  shiftBi x0 y0 (f ^ n)=(shiftBi x0 y0 f) ^ n:=by
 unfold shiftBi;simp[Polynomial.map_pow,pow_comp]
lemma uAHM (x0 y0:A)(f g:BiPoly A)(a c b d:ℕ)(o:biMultGE x0 y0 f c)(p:biMultGE x0 y0 g d)(m:f.natDegree<=a)(n:g.natDegree<=b) :
  X ^ ug0 a c b d ∣
   Polynomial.resultant (shiftBi x0 y0 f) (shiftBi x0 y0 g) a b:=by
 have h1:upY 1 c (shiftBi x0 y0 f):=(u6K x0 y0 f c).mp o;have h2:upY 1 d (shiftBi x0 y0 g):=(u6K x0 y0 g d).mp p
 have k:(shiftBi x0 y0 f).natDegree<=a:=by
  unfold shiftBi;refine natDegree_comp_le.trans ?_;have e:(f.map (Polynomial.compRingHom (C x0+X))).natDegree<=a:=natDegree_map_le.trans m;have h:(C (C y0)+X:BiPoly A).natDegree<=1:=(natDegree_add_le _ _).trans (max_le (by simp) natDegree_X_le)
  nlinarith only[e,h]
 have l:(shiftBi x0 y0 g).natDegree<=b:=by
  unfold shiftBi;refine natDegree_comp_le.trans ?_;have e:(g.map (Polynomial.compRingHom (C x0+X))).natDegree<=b:=natDegree_map_le.trans n;have h:(C (C y0)+X:BiPoly A).natDegree<=1:=(natDegree_add_le _ _).trans (max_le (by simp) natDegree_X_le)
  nlinarith only[e,h]
 exact uC8h (X:Polynomial A) (shiftBi x0 y0 f) (shiftBi x0 y0 g)
  a c b d k l (fun i=>by simpa using h1 i) (fun j=>by simpa using h2 j)
lemma u8a (x0 y0:A)(f g:BiPoly A)(a b:ℕ)(ab:f.natDegree<=a)(ac:g.natDegree<=b) :
  Polynomial.resultant (shiftBi x0 y0 f) (shiftBi x0 y0 g) a b =
   (Polynomial.resultant f g a b).comp (C x0+X):=by
 unfold shiftBi;let φ:Polynomial A →+* Polynomial A:=Polynomial.compRingHom (C x0+X)
 have ae:Polynomial.resultant (f.map φ) (g.map φ) a b =
   φ (Polynomial.resultant f g a b):=Polynomial.resultant_map_map f g a b φ
 have aa:∀ (p q:BiPoly A) (c:Polynomial A),
   p.natDegree<=a -> q.natDegree<=b ->
   Polynomial.resultant (p.comp (C c+X)) (q.comp (C c+X)) a b =
    Polynomial.resultant p q a b:=by
  intro p q c hp hq
  let M (k:ℕ):Matrix (Fin k) (Fin k) (Polynomial A) :=
   Matrix.of fun i j =>
    if i.val<=j.val then ((Nat.choose j.val i.val:ℕ):Polynomial A)*c ^ (j.val-i.val)
    else 0
  have o:∀ k,(M k).det=1:=by
   intro k
   have ag:(M k).BlockTriangular id:=by
    intro i j hij;dsimp[M];rw[if_neg (by change j.val < i.val at hij;omega)]
   rw[Matrix.det_of_upperTriangular ag];apply Finset.prod_eq_one;intro i _
   dsimp[M];simp[Nat.choose_self]
  have m:∀ (k:ℕ) (h:BiPoly A),(∀ d≥k,h.coeff d=0) ->
    ∀ i:Fin k,(h.comp (C c+X)).coeff i.val = ∑ j:Fin k,M k i j*h.coeff j.val:=by
   intro k h hh i
   have af:h = ∑ j:Fin k,monomial j.val (h.coeff j.val):=by
    apply Polynomial.ext;intro d;rw[udi]
    by_cases hd:d<k
    .rw[Finset.sum_eq_single ⟨d,hd⟩]
     .simp[coeff_monomial]
     .intro j _ hne;have:j.val≠d:=fun he=>hne (Fin.ext he);simp[coeff_monomial,this]
     .intro e;exact absurd (Finset.mem_univ _) e
    .rw[hh d (by omega)]
     symm;apply Finset.sum_eq_zero;intro j _
     have:j.val≠d:=by have:=j.isLt;omega
     simp[coeff_monomial,this]
   conv_lhs=>rw[af]
   rw[sum_comp,udi];apply Finset.sum_congr rfl;intro j _
   rw[monomial_comp,coeff_C_mul,mul_comm];congr 1;rw[add_comm,add_pow,udi];dsimp[M]
   by_cases hij:i.val<=j.val
   .rw[if_pos hij,Finset.sum_eq_single i.val]
    .rw[show X ^ i.val*C c ^ (j.val-i.val)*(Nat.choose j.val i.val:BiPoly A) =
       C (((Nat.choose j.val i.val:ℕ):Polynomial A)*c ^ (j.val-i.val))*X ^ i.val by
      rw[<- C_pow,<- C_eq_natCast,map_mul];ring]
     rw[coeff_C_mul_X_pow,if_pos rfl]
    .intro l _ hne
     rw[show X ^ l*C c ^ (j.val-l)*(Nat.choose j.val l:BiPoly A) =
       C (((Nat.choose j.val l:ℕ):Polynomial A)*c ^ (j.val-l))*X ^ l by
      rw[<- C_pow,<- C_eq_natCast,map_mul];ring]
     rw[coeff_C_mul_X_pow,if_neg hne.symm]
    .intro e;exact absurd (Finset.mem_range.mpr (by omega)) e
   .rw[if_neg hij]
    apply Finset.sum_eq_zero;intro l hl
    have hne:l≠i.val:=by have:=Finset.mem_range.mp hl;omega
    rw[show X ^ l*C c ^ (j.val-l)*(Nat.choose j.val l:BiPoly A) =
      C (((Nat.choose j.val l:ℕ):Polynomial A)*c ^ (j.val-l))*X ^ l by
     rw[<- C_pow,<- C_eq_natCast,map_mul];ring]
    rw[coeff_C_mul_X_pow,if_neg hne.symm]
  let B:Matrix (Fin (a+b)) (Fin (a+b)) (Polynomial A) :=
   (Matrix.fromBlocks (M a) 0 0 (M b)).reindex finSumFinEquiv finSumFinEquiv
  have ad:B.det=1:=by
   change ((Matrix.fromBlocks (M a) 0 0 (M b)).reindex finSumFinEquiv finSumFinEquiv).det=1;rw[Matrix.det_reindex_self,Matrix.det_fromBlocks_zero₂₁,o,o,mul_one]
  have v:M (a+b)*Polynomial.sylvester p q a b =
    Polynomial.sylvester (p.comp (C c+X)) (q.comp (C c+X)) a b*B:=by
   apply Matrix.ext;intro i j
   have z:∀ (r':Fin a) (k:Fin (a+b)),
     Polynomial.sylvester p q a b k (Fin.castAdd b r')=(X ^ r'.val*q).coeff k.val:=by
    intro r' k;simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_left,Set.mem_Icc,coeff_X_pow_mul'];split_ifs with h1 h2
    .rfl
    .exfalso;exact h2 h1.1
    .exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
    .rfl
   have y:∀ (r:Fin b) (k:Fin (a+b)),
     Polynomial.sylvester p q a b k (Fin.natAdd a r)=(X ^ r.val*p).coeff k.val:=by
    intro r k;simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_right,Set.mem_Icc,coeff_X_pow_mul'];split_ifs with h1 h2
    .rfl
    .exfalso;exact h2 h1.1
    .exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
    .rfl
   have ah:(p.comp (C c+X)).natDegree<=a:=by
    exact natDegree_comp_le.trans (by
     have h1:(C c+X:BiPoly A).natDegree<=1 :=
      (natDegree_add_le _ _).trans (max_le (by simp) natDegree_X_le)
     nlinarith only[hp,h1])
   have ai:(q.comp (C c+X)).natDegree<=b:=by
    exact natDegree_comp_le.trans (by
     have h1:(C c+X:BiPoly A).natDegree<=1 :=
      (natDegree_add_le _ _).trans (max_le (by simp) natDegree_X_le)
     nlinarith only[hq,h1])
   have x:∀ (r':Fin a) (k:Fin (a+b)),
     Polynomial.sylvester (p.comp (C c+X)) (q.comp (C c+X)) a b k (Fin.castAdd b r') =
      (X ^ r'.val*q.comp (C c+X)).coeff k.val:=by
    intro r' k;simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_left,Set.mem_Icc,coeff_X_pow_mul'];split_ifs with h1 h2
    .rfl
    .exfalso;exact h2 h1.1
    .exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
    .rfl
   have w:∀ (r:Fin b) (k:Fin (a+b)),
     Polynomial.sylvester (p.comp (C c+X)) (q.comp (C c+X)) a b k (Fin.natAdd a r) =
      (X ^ r.val*p.comp (C c+X)).coeff k.val:=by
    intro r k;simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_right,Set.mem_Icc,coeff_X_pow_mul'];split_ifs with h1 h2
    .rfl
    .exfalso;exact h2 h1.1
    .exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
    .rfl
   induction j using Fin.addCases with
   | left r' =>
     rw[Matrix.mul_apply,Matrix.mul_apply]
     have s:(∑ k:Fin (a+b),M (a+b) i k*Polynomial.sylvester p q a b k (Fin.castAdd b r')) =
       ((X ^ r'.val*q).comp (C c+X)).coeff i.val:=by
      simp_rw[z]
      symm;apply m
      intro d hd
      exact coeff_eq_zero_of_natDegree_lt
       ((natDegree_mul_le.trans (Nat.add_le_add (natDegree_X_pow_le r'.val) hq)).trans_lt (by have:=r'.isLt;omega))
     have t:(∑ k:Fin (a+b),
       Polynomial.sylvester (p.comp (C c+X)) (q.comp (C c+X)) a b i k*B k (Fin.castAdd b r')) =
       ∑ l:Fin a,(X ^ l.val*q.comp (C c+X)).coeff i.val*M a l r':=by
      rw[Fin.sum_univ_add]
      have h0:(∑ l:Fin b,Polynomial.sylvester (p.comp (C c+X)) (q.comp (C c+X)) a b i (Fin.natAdd a l) *
        B (Fin.natAdd a l) (Fin.castAdd b r'))=0:=by
       apply Finset.sum_eq_zero;intro l _
       simp[B,Matrix.reindex_apply,Matrix.submatrix_apply]
      rw[h0,add_zero];apply Finset.sum_congr rfl;intro l _
      rw[x];simp[B,Matrix.reindex_apply,Matrix.submatrix_apply]
     rw[s,t,mul_comp,pow_comp,X_comp]
     have n:(C c+X:BiPoly A) ^ r'.val = ∑ l:Fin a,C (M a l r')*X ^ l.val:=by
      apply Polynomial.ext;intro d;rw[udi]
      have h:=m a (X ^ r'.val) (fun d' hd'=>by
       rw[coeff_X_pow];exact if_neg (by have:=r'.isLt;omega))
      by_cases hd:d<a
      .have hd':=h ⟨d,hd⟩
       rw[pow_comp,X_comp] at hd';rw[hd',Finset.sum_eq_single r']
       .simp only[coeff_X_pow,if_pos rfl,mul_one]
        rw[Finset.sum_eq_single ⟨d,hd⟩]
        .simp[coeff_C_mul_X_pow]
        .intro l _ hne;have:d≠l.val:=fun he=>hne (Fin.ext he.symm)
         simp[coeff_C_mul_X_pow,this]
        .intro e;exact absurd (Finset.mem_univ _) e
       .intro j _ hne;have:j.val≠r'.val:=fun he=>hne (Fin.ext he)
        simp[coeff_X_pow,this]
       .intro e;exact absurd (Finset.mem_univ _) e
      .have h0:((C c+X:BiPoly A) ^ r'.val).coeff d=0:=by
        apply coeff_eq_zero_of_natDegree_lt
        have h1:(C c+X:BiPoly A).natDegree<=1 :=
         (natDegree_add_le _ _).trans (max_le (by simp) natDegree_X_le)
        exact (natDegree_pow_le.trans (by nlinarith only[h1])).trans_lt (by have:=r'.isLt;omega)
       rw[h0];symm;apply Finset.sum_eq_zero;intro l _
       rw[coeff_C_mul_X_pow,if_neg (by have:=l.isLt;omega)]
     rw[n,Finset.sum_mul,udi];apply Finset.sum_congr rfl;intro l _
     rw[mul_assoc,coeff_C_mul,mul_comm]
   | right r =>
     rw[Matrix.mul_apply,Matrix.mul_apply]
     have s:(∑ k:Fin (a+b),M (a+b) i k*Polynomial.sylvester p q a b k (Fin.natAdd a r)) =
       ((X ^ r.val*p).comp (C c+X)).coeff i.val:=by
      simp_rw[y]
      symm;apply m
      intro d hd
      exact coeff_eq_zero_of_natDegree_lt
       ((natDegree_mul_le.trans (Nat.add_le_add (natDegree_X_pow_le r.val) hp)).trans_lt (by have:=r.isLt;omega))
     have t:(∑ k:Fin (a+b),
       Polynomial.sylvester (p.comp (C c+X)) (q.comp (C c+X)) a b i k*B k (Fin.natAdd a r)) =
       ∑ l:Fin b,(X ^ l.val*p.comp (C c+X)).coeff i.val*M b l r:=by
      rw[Fin.sum_univ_add]
      have h0:(∑ l:Fin a,Polynomial.sylvester (p.comp (C c+X)) (q.comp (C c+X)) a b i (Fin.castAdd b l) *
        B (Fin.castAdd b l) (Fin.natAdd a r))=0:=by
       apply Finset.sum_eq_zero;intro l _
       simp[B,Matrix.reindex_apply,Matrix.submatrix_apply]
      rw[h0,zero_add];apply Finset.sum_congr rfl;intro l _
      rw[w];simp[B,Matrix.reindex_apply,Matrix.submatrix_apply]
     rw[s,t,mul_comp,pow_comp,X_comp]
     have n:(C c+X:BiPoly A) ^ r.val = ∑ l:Fin b,C (M b l r)*X ^ l.val:=by
      apply Polynomial.ext;intro d;rw[udi]
      have h:=m b (X ^ r.val) (fun d' hd'=>by
       rw[coeff_X_pow];exact if_neg (by have:=r.isLt;omega))
      by_cases hd:d<b
      .have hd':=h ⟨d,hd⟩
       rw[pow_comp,X_comp] at hd';rw[hd',Finset.sum_eq_single r]
       .simp only[coeff_X_pow,if_pos rfl,mul_one]
        rw[Finset.sum_eq_single ⟨d,hd⟩]
        .simp[coeff_C_mul_X_pow]
        .intro l _ hne;have:d≠l.val:=fun he=>hne (Fin.ext he.symm)
         simp[coeff_C_mul_X_pow,this]
        .intro e;exact absurd (Finset.mem_univ _) e
       .intro j _ hne;have:j.val≠r.val:=fun he=>hne (Fin.ext he)
        simp[coeff_X_pow,this]
       .intro e;exact absurd (Finset.mem_univ _) e
      .have h0:((C c+X:BiPoly A) ^ r.val).coeff d=0:=by
        apply coeff_eq_zero_of_natDegree_lt
        have h1:(C c+X:BiPoly A).natDegree<=1 :=
         (natDegree_add_le _ _).trans (max_le (by simp) natDegree_X_le)
        exact (natDegree_pow_le.trans (by nlinarith only[h1])).trans_lt (by have:=r.isLt;omega)
       rw[h0];symm;apply Finset.sum_eq_zero;intro l _
       rw[coeff_C_mul_X_pow,if_neg (by have:=l.isLt;omega)]
     rw[n,Finset.sum_mul,udi];apply Finset.sum_congr rfl;intro l _
     rw[mul_assoc,coeff_C_mul,mul_comm]
  have hdet:=congrArg Matrix.det v;rw[Matrix.det_mul,Matrix.det_mul,o,ad,one_mul,mul_one] at hdet;exact hdet.symm
 rw[aa (f.map φ) (g.map φ) (C y0) (natDegree_map_le.trans ab) (natDegree_map_le.trans ac),ae]
 rfl
end BivarOrd
section KerDLocalOrders
variable {F:Type*} [Field F] [CharP F 2]
lemma uAF0 {wY W_F k:ℕ}(w:0<wY)(x0 y0:F)(d:KerDIdx wY W_F 1 -> F)(aw:twOrdGE (∑ e:KerDIdx wY W_F 1,locC (d e)*udF x0 y0 e.1) k) :
  let Fpoly:ContactPoly F:=∑ e:KerDIdx wY W_F 1,cC (d e)*ucS e.1
  biMultGE x0 y0 (Fpoly.coeff 0) (2*k-1) /\
  biMultGE x0 y0 (Fpoly.coeff 1) (2*k-1):=by
 intro Fpoly
 let A0 (a' b':ℕ):F :=
  ∑ e:KerDIdx wY W_F 1,
   if e.1.1=0/\e.1.2.1=0 then
    d e*(Nat.choose e.1.2.2.2 a':F)*(x0 ^ 2) ^ (e.1.2.2.2-a') *
     ((Nat.choose e.1.2.2.1 b':F)*(y0 ^ 2) ^ (e.1.2.2.1-b'))
   else if e.1.1=0/\e.1.2.1=1 then
    d e*y0*(Nat.choose e.1.2.2.2 a':F)*(x0 ^ 2) ^ (e.1.2.2.2-a') *
     ((Nat.choose e.1.2.2.1 b':F)*(y0 ^ 2) ^ (e.1.2.2.1-b'))
   else 0
 let A1 (a' b':ℕ):F :=
  ∑ e:KerDIdx wY W_F 1,
   if e.1.1=1/\e.1.2.1=0 then
    d e*(Nat.choose e.1.2.2.2 a':F)*(x0 ^ 2) ^ (e.1.2.2.2-a') *
     ((Nat.choose e.1.2.2.1 b':F)*(y0 ^ 2) ^ (e.1.2.2.1-b'))
   else if e.1.1=0/\e.1.2.1=1 then
    d e*x0*(Nat.choose e.1.2.2.2 a':F)*(x0 ^ 2) ^ (e.1.2.2.2-a') *
     ((Nat.choose e.1.2.2.1 b':F)*(y0 ^ 2) ^ (e.1.2.2.1-b'))
   else 0
 let C0 (a' b':ℕ):F :=
  ∑ e:KerDIdx wY W_F 1,
   if e.1.1=0/\e.1.2.1=1 then
    d e*(Nat.choose e.1.2.2.2 a':F)*(x0 ^ 2) ^ (e.1.2.2.2-a') *
     ((Nat.choose e.1.2.2.1 b':F)*(y0 ^ 2) ^ (e.1.2.2.1-b'))
   else 0
 have ag:∀ idx:LocalBasisIdx k 1,
   (∑ e:KerDIdx wY W_F 1,d e*ugP k 1 x0 y0 e.1 idx)=0:=by
  apply u4l k 1
  have au:twOrdGE ((∑ e:KerDIdx wY W_F 1,locC (d e)*udF x0 y0 e.1) -
    ∑ idx:LocalBasisIdx k 1,locC (∑ e:KerDIdx wY W_F 1,d e*ugP k 1 x0 y0 e.1 idx) *
     udE idx.1) k:=by
   have av:(∑ e:KerDIdx wY W_F 1,locC (d e)*udF x0 y0 e.1) -
     ∑ idx:LocalBasisIdx k 1,locC (∑ e:KerDIdx wY W_F 1,d e*ugP k 1 x0 y0 e.1 idx) *
      udE idx.1 =
     ∑ e:KerDIdx wY W_F 1,locC (d e) *
      (udF x0 y0 e.1 -
       ∑ idx:LocalBasisIdx k 1,locC (ugP k 1 x0 y0 e.1 idx)*udE idx.1):=by
    simp_rw[locC,map_sum,Finset.sum_mul]
    rw[Finset.sum_comm,<- Finset.sum_sub_distrib (G:=LocalPoly F)]
    apply Finset.sum_congr rfl;intro e _
    have az:∀ x y z:LocalPoly F,x*(y-z)=x*y-x*z:=fun x y z =>
     eq_sub_of_add_eq (G:=LocalPoly F) (by rw[<- mul_add,sub_add_cancel (G:=LocalPoly F)])
    rw[az]
    refine congrArg₂ (· - ·) rfl ?_
    refine (Finset.sum_congr rfl fun idx _=>?_).trans (Finset.mul_sum _ _ _).symm
    simp only[map_mul,mul_assoc]
   rw[av]
   have ar:∀ (S:Finset (KerDIdx wY W_F 1)) (f:KerDIdx wY W_F 1 -> LocalPoly F),
     (∀ e∈S,twOrdGE (f e) k) -> twOrdGE (∑ e∈S,f e) k:=by
    intro S f hf;classical
    induction S using Finset.induction_on with
    | empty=>simp[u3K]
    | insert a S ha ih =>
      rw[Finset.sum_insert ha]
      exact uwI (hf a (Finset.mem_insert_self _ _))
       (ih fun y hy=>hf y (Finset.mem_insert_of_mem hy))
   apply ar;intro e _
   have v:=(uew wY W_F 1 w e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
   simpa using ulc (unY _)
    (u1I k 1 x0 y0 e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2 v.1 v.2.1)
  have ak:=uxQ aw au
  rw[sub_sub_cancel (G:=LocalPoly F)] at ak
  exact ak
 have al:∀ (q j a' b':ℕ) (idx:LocalBasisIdx k 1),
   j<2 -> q+a'+b'<k ->
   ufB k 1 q j a' b' idx=if idx.1=(q,j,a',b') then 1 else 0:=by
  intro q j a' b' idx hj hlt
  cases a' with
  | zero=>rfl
  | succ a'' =>
    unfold ufB
    have h1:¬ (q+(a''+1)+b'>=k):=by omega
    simp[h1,hj]
 have aq:∀ (q j a' b':ℕ) (idx:LocalBasisIdx k 1),
   j<2 -> q+a'+b'>=k -> ufB k 1 q j a' b' idx=0:=by
  intro q j a' b' idx hj hge
  cases a' with
  | zero =>
    unfold ufB
    have b:idx.1≠(q,j,0,b'):=by
     intro h
     rcases idx with ⟨⟨q',j',a'',b''⟩,hidx⟩
     have hlt:=((ujg k 1 q' j' a'' b'').mp hidx).2.1
     simp only[Prod.mk.injEq] at h
     rcases h with ⟨rfl,rfl,rfl,rfl⟩
     omega
    simp[b]
  | succ a'' =>
    unfold ufB
    simp[hge]
 have s:∀ (q j a' b':ℕ) (idx:LocalBasisIdx k 1),
   j<2 -> ufB k 1 q j a' b' idx=if idx.1=(q,j,a',b') then 1 else 0:=by
  intro q j a' b' idx hj
  by_cases hlt:q+a'+b'<k
  .exact al q j a' b' idx hj hlt
  .rw[aq q j a' b' idx hj (by omega)]
   have b:idx.1≠(q,j,a',b'):=by
    intro h
    rcases idx with ⟨⟨q',j',a'',b''⟩,hidx⟩
    have aB:=((ujg k 1 q' j' a'' b'').mp hidx).2.1
    simp only[Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl⟩
    omega
   simp[b]
 have ao:∀ a' b',a'+b'<k -> A0 a' b'=0:=by
  intro a' b' hlt
  let idx:LocalBasisIdx k 1:=⟨(0,0,a',b'),(ujg k 1 0 0 a' b').mpr ⟨by omega,by omega,Or.inl (by omega)⟩⟩
  have h0:=ag idx
  rw[<- h0]
  dsimp[A0];apply Finset.sum_congr rfl;intro e _
  rcases e with ⟨⟨k1,r1,b1,a1⟩,he⟩
  have v:=(uew wY W_F 1 w k1 r1 b1 a1).mp he
  unfold ugP
  have t:(k1=0/\r1=0)\/(k1=1/\r1=0)\/(k1=0/\r1=1):=by omega
  rcases t with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  .simp only[true_and,↓reduceIte,s 0 0 _ _ idx (by omega),idx,Prod.mk.injEq,
    true_and]
   by_cases ha:a'<=a1
   .by_cases hb:b'<=b1
    .rw[Finset.sum_eq_single a',Finset.sum_eq_single b']
     .simp;ring
     .intro b'' _ b;simp[b.symm]
     .intro o;exact absurd (Finset.mem_range.mpr (by omega)) o
     .intro a'' _ b
      apply Finset.sum_eq_zero;intro b'' _;simp[b.symm]
     .intro o;exact absurd (Finset.mem_range.mpr (by omega)) o
    .rw[Nat.choose_eq_zero_of_lt (n:=b1) (k:=b') (by omega)];simp only[Nat.cast_zero,zero_mul,mul_zero]
     symm;rw[mul_eq_zero];right
     apply Finset.sum_eq_zero;intro a'' _;apply Finset.sum_eq_zero;intro b'' hb''
     have b:b'≠b'':=by have:=Finset.mem_range.mp hb'';omega
     simp[b]
   .rw[Nat.choose_eq_zero_of_lt (n:=a1) (k:=a') (by omega)];simp only[Nat.cast_zero,zero_mul,mul_zero]
    symm;rw[mul_eq_zero];right
    apply Finset.sum_eq_zero;intro a'' ha'';apply Finset.sum_eq_zero;intro b'' _
    have b:a'≠a'':=by have:=Finset.mem_range.mp ha'';omega
    simp[b]
  .simp only[one_ne_zero,false_and,↓reduceIte,s 0 1 _ _ idx (by omega),idx,
    Prod.mk.injEq,zero_ne_one,and_false,false_and,Nat.cast_zero,mul_zero,
    Finset.sum_const_zero]
  .simp only[one_ne_zero,and_false,↓reduceIte,true_and,
    s 0 0 _ _ idx (by omega),s 0 1 _ _ idx (by omega),s 1 0 _ _ idx (by omega),
    idx,Prod.mk.injEq,zero_ne_one,and_false,false_and,Nat.cast_zero,mul_zero,add_zero]
   by_cases ha:a'<=a1
   .by_cases hb:b'<=b1
    .rw[Finset.sum_eq_single a',Finset.sum_eq_single b']
     .simp;ring
     .intro b'' _ b;simp[b.symm]
     .intro o;exact absurd (Finset.mem_range.mpr (by omega)) o
     .intro a'' _ b
      apply Finset.sum_eq_zero;intro b'' _;simp[b.symm]
     .intro o;exact absurd (Finset.mem_range.mpr (by omega)) o
    .rw[Nat.choose_eq_zero_of_lt (n:=b1) (k:=b') (by omega)];simp only[Nat.cast_zero,zero_mul,mul_zero]
     symm;rw[mul_eq_zero];right
     apply Finset.sum_eq_zero;intro a'' _;apply Finset.sum_eq_zero;intro b'' hb''
     have b:b'≠b'':=by have:=Finset.mem_range.mp hb'';omega
     simp[b]
   .rw[Nat.choose_eq_zero_of_lt (n:=a1) (k:=a') (by omega)];simp only[Nat.cast_zero,zero_mul,mul_zero]
    symm;rw[mul_eq_zero];right
    apply Finset.sum_eq_zero;intro a'' ha'';apply Finset.sum_eq_zero;intro b'' _
    have b:a'≠a'':=by have:=Finset.mem_range.mp ha'';omega
    simp[b]
 have ap:∀ a' b',a'+b'<k -> A1 a' b'=0:=by
  intro a' b' hlt
  let idx:LocalBasisIdx k 1:=⟨(0,1,a',b'),(ujg k 1 0 1 a' b').mpr ⟨by omega,by omega,Or.inl (by omega)⟩⟩
  have h0:=ag idx
  rw[<- h0]
  dsimp[A1];apply Finset.sum_congr rfl;intro e _
  rcases e with ⟨⟨k1,r1,b1,a1⟩,he⟩
  have v:=(uew wY W_F 1 w k1 r1 b1 a1).mp he
  unfold ugP
  have t:(k1=0/\r1=0)\/(k1=1/\r1=0)\/(k1=0/\r1=1):=by omega
  rcases t with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  .simp only[zero_ne_one,false_and,↓reduceIte,s 0 0 _ _ idx (by omega),idx,
    Prod.mk.injEq,one_ne_zero,and_false,false_and,Nat.cast_zero,mul_zero,
    Finset.sum_const_zero]
  .simp only[true_and,↓reduceIte,s 0 1 _ _ idx (by omega),idx,Prod.mk.injEq,
    true_and]
   by_cases ha:a'<=a1
   .by_cases hb:b'<=b1
    .rw[Finset.sum_eq_single a',Finset.sum_eq_single b']
     .simp;ring
     .intro b'' _ b;simp[b.symm]
     .intro o;exact absurd (Finset.mem_range.mpr (by omega)) o
     .intro a'' _ b;apply Finset.sum_eq_zero;intro b'' _;simp[b.symm]
     .intro o;exact absurd (Finset.mem_range.mpr (by omega)) o
    .rw[Nat.choose_eq_zero_of_lt (n:=b1) (k:=b') (by omega)];simp only[Nat.cast_zero,zero_mul,mul_zero]
     symm;rw[mul_eq_zero];right
     apply Finset.sum_eq_zero;intro a'' _;apply Finset.sum_eq_zero;intro b'' hb''
     have b:b'≠b'':=by have:=Finset.mem_range.mp hb'';omega
     simp[b]
   .rw[Nat.choose_eq_zero_of_lt (n:=a1) (k:=a') (by omega)];simp only[Nat.cast_zero,zero_mul,mul_zero]
    symm;rw[mul_eq_zero];right
    apply Finset.sum_eq_zero;intro a'' ha'';apply Finset.sum_eq_zero;intro b'' _
    have b:a'≠a'':=by have:=Finset.mem_range.mp ha'';omega
    simp[b]
  .simp only[zero_ne_one,false_and,↓reduceIte,true_and,one_ne_zero,
    s 0 0 _ _ idx (by omega),s 0 1 _ _ idx (by omega),s 1 0 _ _ idx (by omega),
    idx,Prod.mk.injEq,one_ne_zero,zero_ne_one,and_false,false_and,Nat.cast_zero,mul_zero,
    zero_add,add_zero]
   by_cases ha:a'<=a1
   .by_cases hb:b'<=b1
    .rw[Finset.sum_eq_single a',Finset.sum_eq_single b']
     .simp;ring
     .intro b'' _ b;simp[b.symm]
     .intro o;exact absurd (Finset.mem_range.mpr (by omega)) o
     .intro a'' _ b;apply Finset.sum_eq_zero;intro b'' _;simp[b.symm]
     .intro o;exact absurd (Finset.mem_range.mpr (by omega)) o
    .rw[Nat.choose_eq_zero_of_lt (n:=b1) (k:=b') (by omega)];simp only[Nat.cast_zero,zero_mul,mul_zero]
     symm;rw[mul_eq_zero];right
     apply Finset.sum_eq_zero;intro a'' _;apply Finset.sum_eq_zero;intro b'' hb''
     have b:b'≠b'':=by have:=Finset.mem_range.mp hb'';omega
     simp[b]
   .rw[Nat.choose_eq_zero_of_lt (n:=a1) (k:=a') (by omega)];simp only[Nat.cast_zero,zero_mul,mul_zero]
    symm;rw[mul_eq_zero];right
    apply Finset.sum_eq_zero;intro a'' ha'';apply Finset.sum_eq_zero;intro b'' _
    have b:a'≠a'':=by have:=Finset.mem_range.mp ha'';omega
    simp[b]
 have aj:∀ a' b',1+a'+b'<k -> C0 a' b'=0:=by
  intro a' b' hlt
  let idx:LocalBasisIdx k 1:=⟨(1,0,a',b'),(ujg k 1 1 0 a' b').mpr ⟨by omega,by omega,Or.inl (by omega)⟩⟩
  have h0:=ag idx
  rw[<- h0]
  dsimp[C0];apply Finset.sum_congr rfl;intro e _
  rcases e with ⟨⟨k1,r1,b1,a1⟩,he⟩
  have v:=(uew wY W_F 1 w k1 r1 b1 a1).mp he
  unfold ugP
  have t:(k1=0/\r1=0)\/(k1=1/\r1=0)\/(k1=0/\r1=1):=by omega
  rcases t with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  .simp only[zero_ne_one,and_false,↓reduceIte,s 0 0 _ _ idx (by omega),idx,
    Prod.mk.injEq,one_ne_zero,false_and,Nat.cast_zero,mul_zero,Finset.sum_const_zero]
  .simp only[one_ne_zero,false_and,↓reduceIte,s 0 1 _ _ idx (by omega),idx,
    Prod.mk.injEq,one_ne_zero,false_and,Nat.cast_zero,mul_zero,Finset.sum_const_zero]
  .simp only[true_and,one_ne_zero,↓reduceIte,
    s 0 0 _ _ idx (by omega),s 0 1 _ _ idx (by omega),s 1 0 _ _ idx (by omega),
    idx,Prod.mk.injEq,one_ne_zero,false_and,Nat.cast_zero,mul_zero,zero_add]
   by_cases ha:a'<=a1
   .by_cases hb:b'<=b1
    .rw[Finset.sum_eq_single a',Finset.sum_eq_single b']
     .simp;ring
     .intro b'' _ b;simp[b.symm]
     .intro o;exact absurd (Finset.mem_range.mpr (by omega)) o
     .intro a'' _ b;apply Finset.sum_eq_zero;intro b'' _;simp[b.symm]
     .intro o;exact absurd (Finset.mem_range.mpr (by omega)) o
    .rw[Nat.choose_eq_zero_of_lt (n:=b1) (k:=b') (by omega)];simp only[Nat.cast_zero,zero_mul,mul_zero]
     symm;rw[mul_eq_zero];right
     apply Finset.sum_eq_zero;intro a'' _;apply Finset.sum_eq_zero;intro b'' hb''
     have b:b'≠b'':=by have:=Finset.mem_range.mp hb'';omega
     simp[b]
   .rw[Nat.choose_eq_zero_of_lt (n:=a1) (k:=a') (by omega)];simp only[Nat.cast_zero,zero_mul,mul_zero]
    symm;rw[mul_eq_zero];right
    apply Finset.sum_eq_zero;intro a'' ha'';apply Finset.sum_eq_zero;intro b'' _
    have b:a'≠a'':=by have:=Finset.mem_range.mp ha'';omega
    simp[b]
 have ac:∀ (c:F) (n:ℕ),((C c+X:Polynomial F) ^ 2) ^ n =
   ∑ l∈Finset.range (n+1),C ((Nat.choose n l:F)*(c ^ 2) ^ (n-l))*X ^ (2*l):=by
  intro c n
  have ai:(C c+X:Polynomial F) ^ 2=C (c ^ 2)+X ^ 2:=by
   have h2:(2:Polynomial F)=0:=by
    rw[show (2:Polynomial F)=C (2:F) by
     rw[show (2:Polynomial F)=1+1 by ring,show (2:F)=1+1 by ring,map_add,map_one],
     CharTwo.two_eq_zero,map_zero]
   calc
    (C c+X:Polynomial F) ^ 2=C c ^ 2+2*C c*X+X ^ 2:=by ring
    _=C (c ^ 2)+X ^ 2:=by rw[h2,<- map_pow];ring
  rw[ai,add_comm,add_pow]
  apply Finset.sum_congr rfl;intro l _
  rw[<- pow_mul,<- map_pow,mul_assoc,show C ((c ^ 2) ^ (n-l))*(Nat.choose n l:Polynomial F) =
   C ((Nat.choose n l:F)*(c ^ 2) ^ (n-l)) by simp[mul_comm],mul_comm]
 have ab:∀ (c:F) (n:ℕ),((C (C c)+X:BiPoly F) ^ 2) ^ n =
   ∑ l∈Finset.range (n+1),C (C ((Nat.choose n l:F)*(c ^ 2) ^ (n-l)))*X ^ (2*l):=by
  intro c n
  have ai:(C (C c)+X:BiPoly F) ^ 2=C (C (c ^ 2))+X ^ 2:=by
   have h2:(2:BiPoly F)=0:=by
    rw[show (2:BiPoly F)=C (C (2:F)) by
     rw[show (2:BiPoly F)=1+1 by ring,show (2:F)=1+1 by ring,map_add,map_one,map_add,map_one],
     CharTwo.two_eq_zero,map_zero,map_zero]
   calc
    (C (C c)+X:BiPoly F) ^ 2=C (C c) ^ 2+2*C (C c)*X+X ^ 2:=by ring
    _=C (C (c ^ 2))+X ^ 2:=by rw[h2,<- map_pow,<- map_pow];ring
  rw[ai,add_comm,add_pow]
  apply Finset.sum_congr rfl;intro l _
  rw[<- pow_mul,<- map_pow,<- map_pow,mul_assoc,
   show C (C ((c ^ 2) ^ (n-l)))*(Nat.choose n l:BiPoly F) =
    C (C ((Nat.choose n l:F)*(c ^ 2) ^ (n-l))) by simp[mul_comm],mul_comm]
 have am:∀ i j,((shiftBi x0 y0 (Fpoly.coeff 0)).coeff j).coeff i =
   if i % 2=0/\j % 2=0 then A0 (i/2) (j/2)
   else if i % 2=0/\j % 2=1 then C0 (i/2) (j/2)
   else 0:=by
  intro i j
  have ax:Fpoly.coeff 0 =
    ∑ e:KerDIdx wY W_F 1,
     if e.1.1=0/\e.1.2.1=0 then
      C (C (d e))*(C (X ^ 2) ^ e.1.2.2.2)*(X ^ 2) ^ e.1.2.2.1
     else if e.1.1=0/\e.1.2.1=1 then
      C (C (d e))*X*(C (X ^ 2) ^ e.1.2.2.2)*(X ^ 2) ^ e.1.2.2.1
     else 0:=by
   dsimp[Fpoly];rw[udi]
   apply Finset.sum_congr rfl;intro ⟨⟨k1,r1,b1,a1⟩,he⟩ _
   have v:=(uew wY W_F 1 w k1 r1 b1 a1).mp he
   have t:(k1=0/\r1=0)\/(k1=1/\r1=0)\/(k1=0/\r1=1):=by omega
   rcases t with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
   .simp only[true_and,↓reduceIte]
    unfold ucS cC cR cY cX;dsimp only
    rw[pow_zero,pow_zero,one_mul,one_mul,
     show C (C (C (d ⟨(0,0,b1,a1),he⟩))) *
       ((C (C X) ^ 2) ^ a1*(C X ^ 2) ^ b1) =
      C (C (C (d ⟨(0,0,b1,a1),he⟩))*C (X ^ 2) ^ a1*(X ^ 2) ^ b1) by
     simp only[map_mul,map_pow];ring,
     coeff_C,if_pos rfl]
   .simp only[one_ne_zero,false_and,↓reduceIte]
    unfold ucS cC cR cY cX;dsimp only
    rw[pow_one,pow_zero,mul_one,
     show ∀ (p q r:ContactPoly F),p*(X*q*r)=X*(p*q*r) by intros;ring,
     coeff_X_mul_zero]
   .simp only[one_ne_zero,and_false,↓reduceIte,true_and]
    unfold ucS cC cR cY cX;dsimp only
    rw[pow_zero,pow_one,one_mul,
     show C (C (C (d ⟨(0,1,b1,a1),he⟩))) *
       ((C X+C (C X)*X)*(C (C X) ^ 2) ^ a1*(C X ^ 2) ^ b1) =
      C (C (C (d ⟨(0,1,b1,a1),he⟩))*X*C (X ^ 2) ^ a1*(X ^ 2) ^ b1) +
      X*C (C (C (d ⟨(0,1,b1,a1),he⟩))*C X*C (X ^ 2) ^ a1*(X ^ 2) ^ b1) by
     simp only[map_mul,map_pow];ring,
     coeff_add,coeff_C,if_pos rfl,coeff_X_mul_zero,add_zero]
  rw[ax]
  have ad:∀ (S:Finset (KerDIdx wY W_F 1)) (g:KerDIdx wY W_F 1 -> BiPoly F),
    shiftBi x0 y0 (∑ e∈S,g e) = ∑ e∈S,shiftBi x0 y0 (g e):=by
   intro S g;classical
   induction S using Finset.induction_on with
   | empty=>unfold shiftBi;simp
   | insert a S ha ih=>rw[Finset.sum_insert ha,uwC,ih,Finset.sum_insert ha]
  rw[ad,udi,udi]
  have ah:(if i % 2=0/\j % 2=0 then A0 (i/2) (j/2)
    else if i % 2=0/\j % 2=1 then C0 (i/2) (j/2)
    else 0) =
    ∑ e:KerDIdx wY W_F 1,
     if i % 2=0/\j % 2=0 then
      (if e.1.1=0/\e.1.2.1=0 then
       d e*(Nat.choose e.1.2.2.2 (i/2):F)*(x0 ^ 2) ^ (e.1.2.2.2-i/2) *
        ((Nat.choose e.1.2.2.1 (j/2):F)*(y0 ^ 2) ^ (e.1.2.2.1-j/2))
       else if e.1.1=0/\e.1.2.1=1 then
       d e*y0*(Nat.choose e.1.2.2.2 (i/2):F)*(x0 ^ 2) ^ (e.1.2.2.2-i/2) *
        ((Nat.choose e.1.2.2.1 (j/2):F)*(y0 ^ 2) ^ (e.1.2.2.1-j/2))
       else 0)
     else if i % 2=0/\j % 2=1 then
      (if e.1.1=0/\e.1.2.1=1 then
       d e*(Nat.choose e.1.2.2.2 (i/2):F)*(x0 ^ 2) ^ (e.1.2.2.2-i/2) *
        ((Nat.choose e.1.2.2.1 (j/2):F)*(y0 ^ 2) ^ (e.1.2.2.1-j/2))
       else 0)
     else 0:=by
   split_ifs<;>[rfl;rfl;simp]
  rw[ah]
  apply Finset.sum_congr rfl;intro ⟨⟨k1,r1,b1,a1⟩,he⟩ _
  have v:=(uew wY W_F 1 w k1 r1 b1 a1).mp he
  have t:(k1=0/\r1=0)\/(k1=0/\r1=1)\/(k1=1/\r1=0):=by omega
  rcases t with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·
   simp only[true_and,false_and,zero_ne_one,one_ne_zero,and_false,↓reduceIte]
   rw[ukZ,ukZ,shiftBi_C,uoE,shiftBi_C,uoE,uoE,shiftBi_X]
   simp only[C_comp,pow_comp,X_comp,<- map_pow,ac,ab]
   rw[show C (C (d ⟨(0,0,b1,a1),he⟩)) *
     C (∑ l∈Finset.range (a1+1),C ((Nat.choose a1 l:F)*(x0 ^ 2) ^ (a1-l))*X ^ (2*l)) *
     (∑ m∈Finset.range (b1+1),C (C ((Nat.choose b1 m:F)*(y0 ^ 2) ^ (b1-m)))*X ^ (2*m)) =
     ∑ m∈Finset.range (b1+1),
      C (∑ l∈Finset.range (a1+1),
       C (d ⟨(0,0,b1,a1),he⟩ * (Nat.choose a1 l:F)*(x0 ^ 2) ^ (a1-l) *
        ((Nat.choose b1 m:F)*(y0 ^ 2) ^ (b1-m)))*X ^ (2*l))*X ^ (2*m) by
    rw[Finset.mul_sum];apply Finset.sum_congr rfl;intro m _
    rw[<- mul_assoc,<- map_mul,<- map_mul,Finset.mul_sum,Finset.sum_mul]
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
       .intro l _ b;rw[coeff_C_mul_X_pow,if_neg (by omega)]
       .intro o;exact absurd (Finset.mem_range.mpr hl) o
      .rw[Nat.choose_eq_zero_of_lt (n:=a1) (k:=i/2) (by omega)];simp only[Nat.cast_zero,mul_zero,zero_mul]
       apply Finset.sum_eq_zero;intro l hl'
       have:=Finset.mem_range.mp hl'
       rw[coeff_C_mul_X_pow,if_neg (by omega)]
     .intro m _ b;rw[if_neg (by omega),coeff_zero]
     .intro o;exact absurd (Finset.mem_range.mpr hm) o
    .rw[Nat.choose_eq_zero_of_lt (n:=b1) (k:=j/2) (by omega)];simp only[Nat.cast_zero,zero_mul,mul_zero]
     apply Finset.sum_eq_zero;intro m hm'
     have:=Finset.mem_range.mp hm'
     rw[if_neg (by omega),coeff_zero]
   ·
    apply Finset.sum_eq_zero;intro m _
    rw[if_neg (by omega),coeff_zero]
   ·
    apply Finset.sum_eq_zero;intro m _
    by_cases aa:j=2*m
    .rw[if_pos aa,udi]
     apply Finset.sum_eq_zero;intro l _
     rw[coeff_C_mul_X_pow,if_neg (by omega)]
    .rw[if_neg aa,coeff_zero]
  ·
   simp only[true_and,false_and,zero_ne_one,one_ne_zero,and_false,↓reduceIte]
   rw[ukZ,ukZ,ukZ,shiftBi_C,shiftBi_X,uoE,shiftBi_C,
    uoE,uoE,shiftBi_X]
   simp only[C_comp,pow_comp,X_comp,<- map_pow,ac,ab]
   rw[show C (C (d ⟨(0,1,b1,a1),he⟩))*(C (C y0)+X) *
     C (∑ l∈Finset.range (a1+1),C ((Nat.choose a1 l:F)*(x0 ^ 2) ^ (a1-l))*X ^ (2*l)) *
     (∑ m∈Finset.range (b1+1),C (C ((Nat.choose b1 m:F)*(y0 ^ 2) ^ (b1-m)))*X ^ (2*m)) =
     (∑ m∈Finset.range (b1+1),
      C (∑ l∈Finset.range (a1+1),
       C (d ⟨(0,1,b1,a1),he⟩ * y0*(Nat.choose a1 l:F)*(x0 ^ 2) ^ (a1-l) *
        ((Nat.choose b1 m:F)*(y0 ^ 2) ^ (b1-m)))*X ^ (2*l))*X ^ (2*m)) +
     (∑ m∈Finset.range (b1+1),
      C (∑ l∈Finset.range (a1+1),
       C (d ⟨(0,1,b1,a1),he⟩ * (Nat.choose a1 l:F)*(x0 ^ 2) ^ (a1-l) *
        ((Nat.choose b1 m:F)*(y0 ^ 2) ^ (b1-m)))*X ^ (2*l))*X ^ (2*m+1)) by
    rw[<- Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro m _
    rw[pow_succ,show ∀ p1 p2 p3 p4:BiPoly F,p1*(p2+X)*p3*(p4*X ^ (2*m)) =
     (p1*p2*p3*p4)*X ^ (2*m)+(p1*p3*p4)*(X ^ (2*m)*X) by intros;ring]
    refine congrArg₂ (· + ·) ?_ ?_
    .congr 1;simp only[<- map_mul,Finset.mul_sum,Finset.sum_mul];congr 1
     apply Finset.sum_congr rfl;intro l _
     simp only[map_mul];ring
    .congr 1;simp only[<- map_mul,Finset.mul_sum,Finset.sum_mul];congr 1
     apply Finset.sum_congr rfl;intro l _
     simp only[map_mul];ring]
   rw[coeff_add,coeff_add,udi,udi,udi,udi]
   simp_rw[coeff_C_mul_X_pow]
   split_ifs with hij1 hij2
   .rcases hij1 with ⟨hi,hj⟩
    have af:(∑ m∈Finset.range (b1+1),
      (if j=2*m+1 then ∑ l∈Finset.range (a1+1),
       C (d ⟨(0,1,b1,a1),he⟩ * (Nat.choose a1 l:F)*(x0 ^ 2) ^ (a1-l) *
        ((Nat.choose b1 m:F)*(y0 ^ 2) ^ (b1-m)))*X ^ (2*l) else 0).coeff i)=0:=by
     apply Finset.sum_eq_zero;intro m _;rw[if_neg (by omega),coeff_zero]
    rw[af,add_zero]
    by_cases hm:j/2<b1+1
    .rw[Finset.sum_eq_single (j/2)]
     .rw[if_pos (by omega),udi]
      by_cases hl:i/2<a1+1
      .rw[Finset.sum_eq_single (i/2)]
       .rw[coeff_C_mul_X_pow,if_pos (by omega)]
       .intro l _ b;rw[coeff_C_mul_X_pow,if_neg (by omega)]
       .intro o;exact absurd (Finset.mem_range.mpr hl) o
      .rw[Nat.choose_eq_zero_of_lt (n:=a1) (k:=i/2) (by omega)];simp only[Nat.cast_zero,mul_zero,zero_mul]
       apply Finset.sum_eq_zero;intro l hl'
       have:=Finset.mem_range.mp hl';rw[coeff_C_mul_X_pow,if_neg (by omega)]
     .intro m _ b;rw[if_neg (by omega),coeff_zero]
     .intro o;exact absurd (Finset.mem_range.mpr hm) o
    .rw[Nat.choose_eq_zero_of_lt (n:=b1) (k:=j/2) (by omega)];simp only[Nat.cast_zero,zero_mul,mul_zero]
     apply Finset.sum_eq_zero;intro m hm'
     have:=Finset.mem_range.mp hm';rw[if_neg (by omega),coeff_zero]
   .rcases hij2 with ⟨hi,hj⟩
    have ae:(∑ m∈Finset.range (b1+1),
      (if j=2*m then ∑ l∈Finset.range (a1+1),
       C (d ⟨(0,1,b1,a1),he⟩ * y0*(Nat.choose a1 l:F)*(x0 ^ 2) ^ (a1-l) *
        ((Nat.choose b1 m:F)*(y0 ^ 2) ^ (b1-m)))*X ^ (2*l) else 0).coeff i)=0:=by
     apply Finset.sum_eq_zero;intro m _;rw[if_neg (by omega),coeff_zero]
    rw[ae,zero_add]
    by_cases hm:j/2<b1+1
    .rw[Finset.sum_eq_single (j/2)]
     .rw[if_pos (by omega),udi]
      by_cases hl:i/2<a1+1
      .rw[Finset.sum_eq_single (i/2)]
       .rw[coeff_C_mul_X_pow,if_pos (by omega)]
       .intro l _ b;rw[coeff_C_mul_X_pow,if_neg (by omega)]
       .intro o;exact absurd (Finset.mem_range.mpr hl) o
      .rw[Nat.choose_eq_zero_of_lt (n:=a1) (k:=i/2) (by omega)];simp only[Nat.cast_zero,mul_zero,zero_mul]
       apply Finset.sum_eq_zero;intro l hl'
       have:=Finset.mem_range.mp hl';rw[coeff_C_mul_X_pow,if_neg (by omega)]
     .intro m _ b;rw[if_neg (by omega),coeff_zero]
     .intro o;exact absurd (Finset.mem_range.mpr hm) o
    .rw[Nat.choose_eq_zero_of_lt (n:=b1) (k:=j/2) (by omega)];simp only[Nat.cast_zero,zero_mul,mul_zero]
     apply Finset.sum_eq_zero;intro m hm'
     have:=Finset.mem_range.mp hm';rw[if_neg (by omega),coeff_zero]
   ·
    have aA:i % 2=1:=by omega
    have h1:(∑ m∈Finset.range (b1+1),(if j=2*m then ∑ l∈Finset.range (a1+1),
      C (d ⟨(0,1,b1,a1),he⟩ * y0*(Nat.choose a1 l:F)*(x0 ^ 2) ^ (a1-l) *
       ((Nat.choose b1 m:F)*(y0 ^ 2) ^ (b1-m)))*X ^ (2*l) else 0).coeff i)=0:=by
     apply Finset.sum_eq_zero;intro m _
     split_ifs
     .rw[udi];apply Finset.sum_eq_zero;intro l _;rw[coeff_C_mul_X_pow,if_neg (by omega)]
     .simp
    have h2:(∑ m∈Finset.range (b1+1),(if j=2*m+1 then ∑ l∈Finset.range (a1+1),
      C (d ⟨(0,1,b1,a1),he⟩ * (Nat.choose a1 l:F)*(x0 ^ 2) ^ (a1-l) *
       ((Nat.choose b1 m:F)*(y0 ^ 2) ^ (b1-m)))*X ^ (2*l) else 0).coeff i)=0:=by
     apply Finset.sum_eq_zero;intro m _
     split_ifs
     .rw[udi];apply Finset.sum_eq_zero;intro l _;rw[coeff_C_mul_X_pow,if_neg (by omega)]
     .simp
    rw[h1,h2,add_zero]
  ·
   simp only[true_and,false_and,zero_ne_one,one_ne_zero,and_false,↓reduceIte]
   unfold shiftBi;simp
 have an:∀ i j,((shiftBi x0 y0 (Fpoly.coeff 1)).coeff j).coeff i =
   if i % 2=0/\j % 2=0 then A1 (i/2) (j/2)
   else if i % 2=1/\j % 2=0 then C0 (i/2) (j/2)
   else 0:=by
  intro i j
  have ay:Fpoly.coeff 1 =
    ∑ e:KerDIdx wY W_F 1,
     if e.1.1=1/\e.1.2.1=0 then
      C (C (d e))*(C (X ^ 2) ^ e.1.2.2.2)*(X ^ 2) ^ e.1.2.2.1
     else if e.1.1=0/\e.1.2.1=1 then
      C (C (d e))*C X*(C (X ^ 2) ^ e.1.2.2.2)*(X ^ 2) ^ e.1.2.2.1
     else 0:=by
   dsimp[Fpoly];rw[udi]
   apply Finset.sum_congr rfl;intro ⟨⟨k1,r1,b1,a1⟩,he⟩ _
   have v:=(uew wY W_F 1 w k1 r1 b1 a1).mp he
   have t:(k1=0/\r1=0)\/(k1=1/\r1=0)\/(k1=0/\r1=1):=by omega
   rcases t with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
   .simp only[zero_ne_one,false_and,true_and,and_false,↓reduceIte]
    unfold ucS cC cR cY cX;dsimp only
    rw[pow_zero,pow_zero,one_mul,one_mul,
     show C (C (C (d ⟨(0,0,b1,a1),he⟩))) *
       ((C (C X) ^ 2) ^ a1*(C X ^ 2) ^ b1) =
      C (C (C (d ⟨(0,0,b1,a1),he⟩))*C (X ^ 2) ^ a1*(X ^ 2) ^ b1) by
     simp only[map_mul,map_pow];ring,
     coeff_C,if_neg one_ne_zero]
   .simp only[true_and,↓reduceIte]
    unfold ucS cC cR cY cX;dsimp only
    rw[pow_one,pow_zero,mul_one,
     show C (C (C (d ⟨(1,0,b1,a1),he⟩))) *
       (X*(C (C X) ^ 2) ^ a1*(C X ^ 2) ^ b1) =
      X*C (C (C (d ⟨(1,0,b1,a1),he⟩))*C (X ^ 2) ^ a1*(X ^ 2) ^ b1) by
     simp only[map_mul,map_pow];ring,
     coeff_X_mul,coeff_C,if_pos rfl]
   .simp only[zero_ne_one,false_and,↓reduceIte,true_and]
    unfold ucS cC cR cY cX;dsimp only
    rw[pow_zero,pow_one,one_mul,
     show C (C (C (d ⟨(0,1,b1,a1),he⟩))) *
       ((C X+C (C X)*X)*(C (C X) ^ 2) ^ a1*(C X ^ 2) ^ b1) =
      C (C (C (d ⟨(0,1,b1,a1),he⟩))*X*C (X ^ 2) ^ a1*(X ^ 2) ^ b1) +
      X*C (C (C (d ⟨(0,1,b1,a1),he⟩))*C X*C (X ^ 2) ^ a1*(X ^ 2) ^ b1) by
     simp only[map_mul,map_pow];ring,
     coeff_add,coeff_C,if_neg one_ne_zero,zero_add,coeff_X_mul,coeff_C,if_pos rfl]
  rw[ay]
  have ad:∀ (S:Finset (KerDIdx wY W_F 1)) (g:KerDIdx wY W_F 1 -> BiPoly F),
    shiftBi x0 y0 (∑ e∈S,g e) = ∑ e∈S,shiftBi x0 y0 (g e):=by
   intro S g;classical
   induction S using Finset.induction_on with
   | empty=>unfold shiftBi;simp
   | insert a S ha ih=>rw[Finset.sum_insert ha,uwC,ih,Finset.sum_insert ha]
  rw[ad,udi,udi]
  have ah:(if i % 2=0/\j % 2=0 then A1 (i/2) (j/2)
    else if i % 2=1/\j % 2=0 then C0 (i/2) (j/2)
    else 0) =
    ∑ e:KerDIdx wY W_F 1,
     if i % 2=0/\j % 2=0 then
      (if e.1.1=1/\e.1.2.1=0 then
       d e*(Nat.choose e.1.2.2.2 (i/2):F)*(x0 ^ 2) ^ (e.1.2.2.2-i/2) *
        ((Nat.choose e.1.2.2.1 (j/2):F)*(y0 ^ 2) ^ (e.1.2.2.1-j/2))
       else if e.1.1=0/\e.1.2.1=1 then
       d e*x0*(Nat.choose e.1.2.2.2 (i/2):F)*(x0 ^ 2) ^ (e.1.2.2.2-i/2) *
        ((Nat.choose e.1.2.2.1 (j/2):F)*(y0 ^ 2) ^ (e.1.2.2.1-j/2))
       else 0)
     else if i % 2=1/\j % 2=0 then
      (if e.1.1=0/\e.1.2.1=1 then
       d e*(Nat.choose e.1.2.2.2 (i/2):F)*(x0 ^ 2) ^ (e.1.2.2.2-i/2) *
        ((Nat.choose e.1.2.2.1 (j/2):F)*(y0 ^ 2) ^ (e.1.2.2.1-j/2))
       else 0)
     else 0:=by
   split_ifs<;>[rfl;rfl;simp]
  rw[ah]
  apply Finset.sum_congr rfl;intro ⟨⟨k1,r1,b1,a1⟩,he⟩ _
  have v:=(uew wY W_F 1 w k1 r1 b1 a1).mp he
  have t:(k1=1/\r1=0)\/(k1=0/\r1=1)\/(k1=0/\r1=0):=by omega
  rcases t with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  .simp only[true_and,false_and,zero_ne_one,one_ne_zero,and_false,↓reduceIte]
   rw[ukZ,ukZ,shiftBi_C,uoE,shiftBi_C,uoE,uoE,shiftBi_X]
   simp only[C_comp,pow_comp,X_comp,<- map_pow,ac,ab]
   rw[show C (C (d ⟨(1,0,b1,a1),he⟩)) *
     C (∑ l∈Finset.range (a1+1),C ((Nat.choose a1 l:F)*(x0 ^ 2) ^ (a1-l))*X ^ (2*l)) *
     (∑ m∈Finset.range (b1+1),C (C ((Nat.choose b1 m:F)*(y0 ^ 2) ^ (b1-m)))*X ^ (2*m)) =
     ∑ m∈Finset.range (b1+1),
      C (∑ l∈Finset.range (a1+1),
       C (d ⟨(1,0,b1,a1),he⟩ * (Nat.choose a1 l:F)*(x0 ^ 2) ^ (a1-l) *
        ((Nat.choose b1 m:F)*(y0 ^ 2) ^ (b1-m)))*X ^ (2*l))*X ^ (2*m) by
    rw[Finset.mul_sum];apply Finset.sum_congr rfl;intro m _
    rw[<- mul_assoc,<- map_mul,<- map_mul,Finset.mul_sum,Finset.sum_mul]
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
       .intro l _ b;rw[coeff_C_mul_X_pow,if_neg (by omega)]
       .intro o;exact absurd (Finset.mem_range.mpr hl) o
      .rw[Nat.choose_eq_zero_of_lt (n:=a1) (k:=i/2) (by omega)];simp only[Nat.cast_zero,mul_zero,zero_mul]
       apply Finset.sum_eq_zero;intro l hl';have:=Finset.mem_range.mp hl';rw[coeff_C_mul_X_pow,if_neg (by omega)]
     .intro m _ b;rw[if_neg (by omega),coeff_zero]
     .intro o;exact absurd (Finset.mem_range.mpr hm) o
    .rw[Nat.choose_eq_zero_of_lt (n:=b1) (k:=j/2) (by omega)];simp only[Nat.cast_zero,zero_mul,mul_zero]
     apply Finset.sum_eq_zero;intro m hm';have:=Finset.mem_range.mp hm';rw[if_neg (by omega),coeff_zero]
   .apply Finset.sum_eq_zero;intro m _
    by_cases aa:j=2*m
    .rw[if_pos aa,udi];apply Finset.sum_eq_zero;intro l _;rw[coeff_C_mul_X_pow,if_neg (by omega)]
    .rw[if_neg aa,coeff_zero]
   .apply Finset.sum_eq_zero;intro m _;rw[if_neg (by omega),coeff_zero]
  .simp only[true_and,false_and,zero_ne_one,one_ne_zero,and_false,↓reduceIte]
   rw[ukZ,ukZ,ukZ,shiftBi_C,shiftBi_C,uoE,shiftBi_C,
    uoE,uoE,shiftBi_X]
   simp only[C_comp,pow_comp,X_comp,<- map_pow,ac,ab]
   rw[show C (C (d ⟨(0,1,b1,a1),he⟩))*C (C x0+X) *
     C (∑ l∈Finset.range (a1+1),C ((Nat.choose a1 l:F)*(x0 ^ 2) ^ (a1-l))*X ^ (2*l)) *
     (∑ m∈Finset.range (b1+1),C (C ((Nat.choose b1 m:F)*(y0 ^ 2) ^ (b1-m)))*X ^ (2*m)) =
     ∑ m∈Finset.range (b1+1),
      C ((∑ l∈Finset.range (a1+1),
        C (d ⟨(0,1,b1,a1),he⟩ * x0*(Nat.choose a1 l:F)*(x0 ^ 2) ^ (a1-l) *
         ((Nat.choose b1 m:F)*(y0 ^ 2) ^ (b1-m)))*X ^ (2*l)) +
        (∑ l∈Finset.range (a1+1),
        C (d ⟨(0,1,b1,a1),he⟩ * (Nat.choose a1 l:F)*(x0 ^ 2) ^ (a1-l) *
         ((Nat.choose b1 m:F)*(y0 ^ 2) ^ (b1-m)))*X ^ (2*l+1)))*X ^ (2*m) by
    rw[Finset.mul_sum];apply Finset.sum_congr rfl;intro m _
    rw[<- mul_assoc,<- map_mul,<- map_mul,<- map_mul,<- Finset.sum_add_distrib]
    congr 1;congr 1
    rw[show C (d ⟨(0,1,b1,a1),he⟩)*(C x0+X) *
     (∑ l∈Finset.range (a1+1),C ((Nat.choose a1 l:F)*(x0 ^ 2) ^ (a1-l))*X ^ (2*l)) *
     C ((Nat.choose b1 m:F)*(y0 ^ 2) ^ (b1-m)) =
     ∑ l∈Finset.range (a1+1),
      (C (d ⟨(0,1,b1,a1),he⟩)*(C x0+X) *
       (C ((Nat.choose a1 l:F)*(x0 ^ 2) ^ (a1-l))*X ^ (2*l)) *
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
      have af:(∑ l∈Finset.range (a1+1),(C (d ⟨(0,1,b1,a1),he⟩ *
        (Nat.choose a1 l:F)*(x0 ^ 2) ^ (a1-l) *
        ((Nat.choose b1 (j/2):F)*(y0 ^ 2) ^ (b1-j/2)))*X ^ (2*l+1)).coeff i)=0:=by
       apply Finset.sum_eq_zero;intro l _;rw[coeff_C_mul_X_pow,if_neg (by omega)]
      rw[af,add_zero]
      by_cases hl:i/2<a1+1
      .rw[Finset.sum_eq_single (i/2)]
       .rw[coeff_C_mul_X_pow,if_pos (by omega)]
       .intro l _ b;rw[coeff_C_mul_X_pow,if_neg (by omega)]
       .intro o;exact absurd (Finset.mem_range.mpr hl) o
      .rw[Nat.choose_eq_zero_of_lt (n:=a1) (k:=i/2) (by omega)];simp only[Nat.cast_zero,mul_zero,zero_mul]
       apply Finset.sum_eq_zero;intro l hl';have:=Finset.mem_range.mp hl';rw[coeff_C_mul_X_pow,if_neg (by omega)]
     .intro m _ b;rw[if_neg (by omega),coeff_zero]
     .intro o;exact absurd (Finset.mem_range.mpr hm) o
    .rw[Nat.choose_eq_zero_of_lt (n:=b1) (k:=j/2) (by omega)];simp only[Nat.cast_zero,zero_mul,mul_zero]
     apply Finset.sum_eq_zero;intro m hm';have:=Finset.mem_range.mp hm';rw[if_neg (by omega),coeff_zero]
   .rcases hij2 with ⟨hi,hj⟩
    by_cases hm:j/2<b1+1
    .rw[Finset.sum_eq_single (j/2)]
     .rw[if_pos (by omega),coeff_add,udi,udi]
      have ae:(∑ l∈Finset.range (a1+1),(C (d ⟨(0,1,b1,a1),he⟩ * x0 *
        (Nat.choose a1 l:F)*(x0 ^ 2) ^ (a1-l) *
        ((Nat.choose b1 (j/2):F)*(y0 ^ 2) ^ (b1-j/2)))*X ^ (2*l)).coeff i)=0:=by
       apply Finset.sum_eq_zero;intro l _;rw[coeff_C_mul_X_pow,if_neg (by omega)]
      rw[ae,zero_add]
      by_cases hl:i/2<a1+1
      .rw[Finset.sum_eq_single (i/2)]
       .rw[coeff_C_mul_X_pow,if_pos (by omega)]
       .intro l _ b;rw[coeff_C_mul_X_pow,if_neg (by omega)]
       .intro o;exact absurd (Finset.mem_range.mpr hl) o
      .rw[Nat.choose_eq_zero_of_lt (n:=a1) (k:=i/2) (by omega)];simp only[Nat.cast_zero,mul_zero,zero_mul]
       apply Finset.sum_eq_zero;intro l hl';have:=Finset.mem_range.mp hl';rw[coeff_C_mul_X_pow,if_neg (by omega)]
     .intro m _ b;rw[if_neg (by omega),coeff_zero]
     .intro o;exact absurd (Finset.mem_range.mpr hm) o
    .rw[Nat.choose_eq_zero_of_lt (n:=b1) (k:=j/2) (by omega)];simp only[Nat.cast_zero,zero_mul,mul_zero]
     apply Finset.sum_eq_zero;intro m hm';have:=Finset.mem_range.mp hm';rw[if_neg (by omega),coeff_zero]
   .apply Finset.sum_eq_zero;intro m _;rw[if_neg (by omega),coeff_zero]
  .simp only[true_and,false_and,zero_ne_one,one_ne_zero,and_false,↓reduceIte]
   unfold shiftBi;simp
 constructor
 .intro i j hij
  rw[am]
  split_ifs with h1 h2
  .exact ao (i/2) (j/2) (by omega)
  .exact aj (i/2) (j/2) (by omega)
  .rfl
 .intro i j hij
  rw[an]
  split_ifs with h1 h2
  .exact ap (i/2) (j/2) (by omega)
  .exact aj (i/2) (j/2) (by omega)
  .rfl
noncomputable def frobEquiv (F:Type*) [Field F] [Fintype F] [CharP F 2]:F ≃+* F :=
 RingEquiv.ofBijective (frobenius F 2)
  ((Fintype.bijective_iff_injective_and_card (frobenius F 2)).mpr
   ⟨frobenius_inj F 2,rfl⟩)
lemma uAFI {F:Type*} [Field F] [Fintype F] [CharP F 2](a:F) :
  ((frobEquiv F).symm a) ^ 2=a:=by
 have h:=(frobEquiv F).apply_symm_apply a;change frobenius F 2 ((frobEquiv F).symm a)=a at h;rwa [frobenius_def] at h

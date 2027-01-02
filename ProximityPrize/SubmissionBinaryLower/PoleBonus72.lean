import ProximityPrize.SubmissionBinaryLower.FastF73
import ProximityPrize.SubmissionBinaryLower.FourthColorCount48
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial lY Hv Fl
open uu7 ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1600000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
noncomputable section
lemma fuJ(t:K[X])(h:t≠0)(V:Finset L):
 (∑ x∈V,25*max (2*ord x (ext (ji t))-2) 0)<=(ukG t:ℤ):=by
 let p:=t.map jK
 have c:p≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr h
 let S:=p.roots.toFinset
 have d (x:L):25*max (2*ord x (ext (ji t))-2) 0=
     50*((p.rootMultiplicity x:ℤ)-if x∈S then 1 else 0):=by
  rw[LD]
  change 25*max (2*(p.rootMultiplicity x:ℤ)-2) 0=_
  simp only[S,Multiset.mem_toFinset,Polynomial.mem_roots c,<-rootMultiplicity_pos c]
  split<;>omega
 simp_rw[d]
 rw[<-Finset.mul_sum]
 have e:(∑x∈V,((p.rootMultiplicity x:ℤ)-if x∈S then 1 else 0))<=
     ∑x∈S,((p.rootMultiplicity x:ℤ)-if x∈S then 1 else 0):=by
  apply le_trans (b:=∑x∈V∪S,((p.rootMultiplicity x:ℤ)-if x∈S then 1 else 0))
  ·apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left)
   intro x g _
   simp only[S,Multiset.mem_toFinset,Polynomial.mem_roots c,<-rootMultiplicity_pos c]
   split<;>omega
  apply le_of_eq
  symm
  apply Finset.sum_subset (Finset.subset_union_right)
  intro x g f
  simp only[S,Multiset.mem_toFinset,Polynomial.mem_roots c,<-rootMultiplicity_pos c] at f ⊢
  split<;>omega
 have s:(∑x∈S,p.rootMultiplicity x)=t.natDegree:=by
  simp only[<-count_roots,S,Multiset.toFinset_sum_count_eq,<-(IsAlgClosed.splits p).natDegree_eq_card_roots]
  exact natDegree_map _
 have a:(∑x∈S,((p.rootMultiplicity x:ℤ)-if x∈S then 1 else 0))=(t.natDegree:ℤ)-S.card:=by
  rw[Finset.sum_sub_distrib,<-Nat.cast_sum,s]
  simp[Finset.sum_ite_mem]
 rw[a] at e
 change _<=(↑(50*(t.natDegree-S.card):ℕ):ℤ)
 omega
end
end ProximityPrize.SubmissionBinaryLower.ubQ
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open Ew jZ ubw TK Ew.Ns ubr
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
namespace ugW
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
variable {D:kA}{t:K[X]}
lemma ljq(s:adH D)(k:uh7 D t):
    ukG t<=50*ME.UM.ce6 D t:=by
 let r:=EuclideanDomain.gcd t (D.gj 0)
 have f:r∣t:=EuclideanDomain.gcd_dvd_left _ _
 have m:r∣D.gj 0:=EuclideanDomain.gcd_dvd_right _ _
 obtain⟨m2,m1,a,b,ea,eb,_⟩:=k.att
 have g:r.Separable:=by
  apply(amh _ _).mpr
  intro x
  by_cases h:VH x r=0
  ·right
   have d {p:K[X]}(rp:r∣p):VH x p=0:=by obtain⟨w,rfl⟩:=rp;rw[map_mul,h,zero_mul]
   have e:=d f
   have n:VH x (D.gj 0).derivative≠0:=by
    refine djx s x ?_ ?_ (d m) ?_ ?_ (d (f.trans m1))
     (d (f.trans ((dvd_pow_self _ (by decide:3≠0)).trans m2)))
    ·rw[ea,map_mul,map_pow,e];simp
    ·rw[eb,map_mul,map_pow,e];simp
    ·rw[ea,derivative_mul,ufG,zero_mul,zero_add,map_mul,map_pow,e];simp
    ·rw[eb,derivative_mul,RA,zero_mul,zero_add,map_mul,map_pow,e];simp
   obtain⟨c,hc⟩:=m
   rw[hc,derivative_mul,map_add,map_mul,map_mul,h,zero_mul,add_zero] at n
   exact left_ne_zero_of_mul n
  exact .inl h
 have j:(r.map jK).roots.toFinset⊆(t.map jK).roots.toFinset:=by
  intro x l
  obtain⟨q,hq⟩:=f
  have u:r≠0:=ne_zero_of_dvd_ne_zero k.tn ⟨q,hq⟩
  rw[Multiset.mem_toFinset,mem_roots ((Polynomial.map_ne_zero_iff (jK).injective).mpr u),IsRoot.def] at l
  rw[Multiset.mem_toFinset,mem_roots ((Polynomial.map_ne_zero_iff (jK).injective).mpr k.tn),IsRoot.def,
   hq,Polynomial.map_mul,eval_mul,l,zero_mul]
 have o:=Finset.card_le_card j
 rw[Multiset.toFinset_card_of_nodup (nodup_roots g.map),
   <-(IsAlgClosed.splits _).natDegree_eq_card_roots,natDegree_map] at o
 change 50*(t.natDegree-(t.map jK).roots.toFinset.card)<=50*(t.natDegree-r.natDegree)
 omega
end ugW
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
lemma cNp{g t:K[X]}(b:g.Separable)(a:g∣t)(d:t≠0):
   50*g.natDegree+ukG t<=50*t.natDegree:=by
 have c:(g.map jK).roots.toFinset⊆(t.map jK).roots.toFinset:=by
  intro x e
  have h:g≠0:=ne_zero_of_dvd_ne_zero d a
  obtain⟨q,hq⟩:=a
  rw[Multiset.mem_toFinset,mem_roots ((Polynomial.map_ne_zero_iff (jK).injective).mpr h),IsRoot.def] at e
  rw[Multiset.mem_toFinset,mem_roots ((Polynomial.map_ne_zero_iff (jK).injective).mpr d),IsRoot.def,
   hq,Polynomial.map_mul,eval_mul,e,zero_mul]
 have f:=Finset.card_le_card c
 rw[Multiset.toFinset_card_of_nodup (nodup_roots b.map),
   <-(IsAlgClosed.splits _).natDegree_eq_card_roots,natDegree_map] at f
 have j:=natDegree_le_of_dvd a d
 unfold ukG
 omega

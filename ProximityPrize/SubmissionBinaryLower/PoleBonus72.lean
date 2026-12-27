import ProximityPrize.SubmissionBinaryLower.FourthColorCount48
set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6407Table4Common B6407ExteriorNative B6407TerminalResultant
open B6407Table4NonK B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1600000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
noncomputable section

/-- Only copies after the first are charged. -/
def poleBoost72 (t:K[X]):ℕ :=
 50*(t.natDegree-(t.map jK).roots.toFinset.card)
theorem poleBoost_sum72 (t:K[X]) (tn:t≠0) (V:Finset L) :
 (∑ x∈V,25*max (2*ord x (ext (planeMap t))-2) 0)≤(poleBoost72 t:ℤ):=by
 let p:=t.map jK
 have pn:p≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr tn
 let S:=p.roots.toFinset
 have one (x:L):25*max (2*ord x (ext (planeMap t))-2) 0=
     50*((p.rootMultiplicity x:ℤ)-if x∈S then 1 else 0):=by
  rw[extended_polynomial_order]
  change 25*max (2*(p.rootMultiplicity x:ℤ)-2) 0=_
  simp only[S,Multiset.mem_toFinset,Polynomial.mem_roots pn,←rootMultiplicity_pos pn]
  split <;> omega
 simp_rw[one]
 rw[←Finset.mul_sum]
 have sub:(∑x∈V,((p.rootMultiplicity x:ℤ)-if x∈S then 1 else 0))≤
     ∑x∈S,((p.rootMultiplicity x:ℤ)-if x∈S then 1 else 0):=by
  apply le_trans (b:=∑x∈V∪S,((p.rootMultiplicity x:ℤ)-if x∈S then 1 else 0))
  ·apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left)
   intro x hx _
   simp only[S,Multiset.mem_toFinset,Polynomial.mem_roots pn,←rootMultiplicity_pos pn]
   split <;> omega
  apply le_of_eq
  symm
  apply Finset.sum_subset (Finset.subset_union_right)
  intro x hx hn
  simp only[S,Multiset.mem_toFinset,Polynomial.mem_roots pn,←rootMultiplicity_pos pn] at hn ⊢
  split <;> omega
 have s:(∑x∈S,p.rootMultiplicity x)=t.natDegree:=by
  simp only[←count_roots,S,Multiset.toFinset_sum_count_eq,←(IsAlgClosed.splits p).natDegree_eq_card_roots]
  exact natDegree_map _
 have value:(∑x∈S,((p.rootMultiplicity x:ℤ)-if x∈S then 1 else 0))=(t.natDegree:ℤ)-S.card:=by
  rw[Finset.sum_sub_distrib,←Nat.cast_sum,s]
  simp[Finset.sum_ite_mem]
 rw[value] at sub
 change _≤(↑(50*(t.natDegree-S.card):ℕ):ℤ)
 omega
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407Prefix B6430Wall1R B6401QuotInterp N47 B6407Prefix.Sphere47 Family47
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
namespace Projective47
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
variable {D:KerD45Data} {t:K[X]}
theorem boost_le72 (ct:ChartNative47 D) (tp:TInput47 D t) :
    poleBoost72 t≤50*Graph47.Ledger.tCut50 D t:=by
 let r:=EuclideanDomain.gcd t (D.gj 0)
 have rt:r∣t:=EuclideanDomain.gcd_dvd_left _ _
 have rc:r∣D.gj 0:=EuclideanDomain.gcd_dvd_right _ _
 obtain ⟨m2,m1,a,b,ea,eb,_⟩:=tp.charges
 have sep:r.Separable:=by
  apply (zcop _ _).mpr
  intro x
  by_cases h:zmap x r=0
  ·right
   have van {p:K[X]} (rp:r∣p):zmap x p=0:=by obtain ⟨w,rfl⟩:=rp; rw[map_mul,h,zero_mul]
   have ht:=van rt
   have n:zmap x (D.gj 0).derivative≠0:=by
    refine primitive_at ct x ?_ ?_ (van rc) ?_ ?_ (van (rt.trans m1))
     (van (rt.trans ((dvd_pow_self _ (by decide:3≠0)).trans m2)))
    ·rw[ea,map_mul,map_pow,ht];simp
    ·rw[eb,map_mul,map_pow,ht];simp
    ·rw[ea,derivative_mul,derivative_fourth,zero_mul,zero_add,map_mul,map_pow,ht];simp
    ·rw[eb,derivative_mul,derivative_square,zero_mul,zero_add,map_mul,map_pow,ht];simp
   obtain ⟨c,hc⟩:=rc
   rw[hc,derivative_mul,map_add,map_mul,map_mul,h,zero_mul,add_zero] at n
   exact left_ne_zero_of_mul n
  exact .inl h
 have sub:(r.map jK).roots.toFinset⊆(t.map jK).roots.toFinset:=by
  intro x hx
  obtain ⟨q,hq⟩:=rt
  have rn:r≠0:=ne_zero_of_dvd_ne_zero tp.tn ⟨q,hq⟩
  rw[Multiset.mem_toFinset,mem_roots ((Polynomial.map_ne_zero_iff (jK).injective).mpr rn),IsRoot.def] at hx
  rw[Multiset.mem_toFinset,mem_roots ((Polynomial.map_ne_zero_iff (jK).injective).mpr tp.tn),IsRoot.def,
   hq,Polynomial.map_mul,eval_mul,hx,zero_mul]
 have bd:=Finset.card_le_card sub
 rw[Multiset.toFinset_card_of_nodup (nodup_roots sep.map),
   ←(IsAlgClosed.splits _).natDegree_eq_card_roots,natDegree_map] at bd
 change 50*(t.natDegree-(t.map jK).roots.toFinset.card)≤50*(t.natDegree-r.natDegree)
 omega
end Projective47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
theorem boost_reserve72 {g t:K[X]} (sep:g.Separable) (gt:g∣t) (tn:t≠0):
   50*g.natDegree+poleBoost72 t≤50*t.natDegree:=by
 have sub:(g.map jK).roots.toFinset⊆(t.map jK).roots.toFinset:=by
  intro x hx
  have gn:g≠0:=ne_zero_of_dvd_ne_zero tn gt
  obtain ⟨q,hq⟩:=gt
  rw[Multiset.mem_toFinset,mem_roots ((Polynomial.map_ne_zero_iff (jK).injective).mpr gn),IsRoot.def] at hx
  rw[Multiset.mem_toFinset,mem_roots ((Polynomial.map_ne_zero_iff (jK).injective).mpr tn),IsRoot.def,
   hq,Polynomial.map_mul,eval_mul,hx,zero_mul]
 have bd:=Finset.card_le_card sub
 rw[Multiset.toFinset_card_of_nodup (nodup_roots sep.map),
   ←(IsAlgClosed.splits _).natDegree_eq_card_roots,natDegree_map] at bd
 have gd:=natDegree_le_of_dvd gt tn
 unfold poleBoost72
 omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace

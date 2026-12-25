import ProximityPrize.SubmissionBinaryLower.HeightPairs65
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
section
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
open B6430Wall1R B6407NativePlace B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47
attribute [local irreducible] Ndom
open B6407NativePlace.Fourth47.Projective47 (zcop zmap zapply)
variable {U:Finset K} {P S:K→ K[X]} {r t u g:K[X]} {ix loss:ℕ}
namespace Graph47
noncomputable section
variable (a:Graph47 D U P S r t u g ix loss)
variable {M:Finset L}
namespace Ledger
variable {C:Finset I} (b:Ledger U D P S r t u g ix C) (w:Ground M U D P S r t u g)
section
variable {F J:Type*} (V:Finset F) (Q:Finset J)
theorem high65 (f:F→ J→ℤ)
  (top:∀i∈V,Sphere47.gram Q f i i≤10000000000000000)
  (pair:∀i∈V,∀j∈V,i≠j→ Sphere47.gram Q f i j≤-100000000000):
  V.card≤100001:=by
 let G:=Sphere47.gram Q f
 have pos:0≤∑i∈V,∑j∈V,G i j:=by
  calc
   _ ≤ ∑k∈Q,(∑i∈V,f i k)^2:=Finset.sum_nonneg fun _ _=>sq_nonneg _
   _=_:=by
    unfold G Sphere47.gram
    simp_rw[pow_two,Finset.sum_mul,Finset.mul_sum]
    rw[Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _=>Finset.sum_comm
 have ub (i:F) (hi:i∈V):
   (∑j∈V,G i j)≤10000100000000000-(V.card:ℤ)*100000000000:=by
  calc
   _ ≤ ∑j∈V,((if i=j then 10000100000000000 else 0)-100000000000:ℤ):=by
    refine Finset.sum_le_sum fun j hj=>?_
    split_ifs with h
    ·subst j
     exact top i hi
    ·exact pair i hi j hj h
   _=_:=by simp[Finset.sum_sub_distrib,hi]
 have h:=pos.trans (Finset.sum_le_sum ub)
 rw[Finset.sum_const,nsmul_eq_mul] at h
 by_contra fail
 exact not_lt.mpr h (mul_neg_of_pos_of_neg (by omega) (by omega))
end

variable (cn:C.card=D.n0) (ar:Area D)
 (span:3*(r.natDegree+t.natDegree+ix)+2*(D.n0+t.natDegree)≤29100)
 (ha:(D.gj 2).natDegree+4*ix+5242874≤ D.W_F)
 (hb:(D.gj 1).natDegree+2*ix+2+5242874≤2097152+D.W_F)
include a b w cn ar span
theorem cluster65 (V:Finset K) (sub:V⊆U) (e:∀i∈V,poor65 D P S r t u ix C i)
 (n:ℕ) (buck:∀i∈V,n≤drop65 D P S t ix i ∧ drop65 D P S t ix i<n+50)
 (pair:∀i∈V,∀j∈V,i≠j→near65 D P S t ix n i j):
 V.card≤100001:=by
 apply high65 V (b.sites65 M) b.row
 ·intro i hi
  have bi:=b.fee65 a w cn (sub hi) (e i hi)
  have he:=(b.right65 w i (sub hi)).2
  have hd:=(b.ina i (sub hi)).1
  have ht:=Tloss47_t D a.tn
  have sd:=(a.base i (sub hi)).2.1
  obtain ⟨l,k,lm,lk,fit,_⟩:=e i hi
  have lo:=ar.low
  have cap:=ar.cap
  unfold bill65 width drop65 heightH cover at bi
  unfold heightH cover at hd
  rw[b.gs65 a w]
  clear * - bi he hd ht sd lm fit lo cap span
  omega
 intro i hi j hj ne
 have bi:=b.fee65 a w cn (sub hi) (e i hi)
 have bj:=b.fee65 a w cn (sub hj) (e j hj)
 have p:=b.pair65 a w i (sub hi) j (sub hj) ne
 have li:=(buck i hi).2
 have lj:=(buck j hj).2
 have h:=pair i hi j hj ne
 have x:=a.dd (sub hi) (sub hj)
 unfold near65 off65 width at h
 unfold width at x
 unfold bill65 width at bi bj
 rw[b.gs65 a w]
 have e1:drop65 D P S t ix i+drop65 D P S t ix j+8*(dif P S i j).natDegree≤
     8*width S t ix i j+β65 D+γ65 D+2*ix+100:=by
  clear * - li lj h x
  unfold width
  omega
 have e2:drop65 D P S t ix i+drop65 D P S t ix j+10*(b.tally65 M i j+r.natDegree)≤
     10*width S t ix i j+β65 D+γ65 D+2*ix+100:=by
  clear * - e1 x p
  unfold width at e1 ⊢
  omega
 clear * - bi bj e2
 unfold width at e2
 omega
include ha hb
theorem bucket65 (V:Finset K) (sub:V⊆U) (e:∀i∈V,poor65 D P S r t u ix C i)
 (n:ℕ) (buck:∀i∈V,n≤drop65 D P S t ix i ∧ drop65 D P S t ix i<n+50):
 V.card≤200004:=by
 have low (i:K) (hi:i∈V):n+(hval D P S t i).natDegree≤heightH D S t ix i:=by
  have l:=(buck i hi).1
  have u:=(b.ina i (sub hi)).1
  unfold drop65 at l
  omega
 by_cases h:∀i∈V,∀j∈V,i≠j→near65 D P S t ix n i j
 ·exact (b.cluster65 a w cn ar span V sub e n buck h).trans (by decide)
 push Not at h
 obtain ⟨i,hi,j,hj,ne,far⟩:=h
 have le:β65 D≤γ65 D+2*ix:=by
  by_contra! lt
  have bn:D.gj 1≠0:=by
   intro z
   unfold β65 γ65 at lt
   rw[z,natDegree_zero] at lt
   omega
  exact far (two65 a (sub hi) (sub hj) ne bn ha hb lt (low i hi) (low j hj))
 let f (z:K):=V.filter (near65 D P S t ix n z)
 have cover:V⊆insert i (insert j (f i∪f j)):=by
  intro k hk
  by_cases e1:i=k
  ·exact Finset.mem_insert.mpr (.inl e1.symm)
  apply Finset.mem_insert_of_mem
  by_cases e2:j=k
  ·exact Finset.mem_insert.mpr (.inl e2.symm)
  apply Finset.mem_insert_of_mem
  have alt:=(three65 a (sub hi) (sub hj) (sub hk) ne e1 e2 ha le (low i hi) (low j hj) (low k hk)).resolve_left far
  exact Finset.mem_union.mpr (alt.imp (fun g=>Finset.mem_filter.mpr ⟨hk,g⟩) (fun g=>Finset.mem_filter.mpr ⟨hk,g⟩))
 have cap (z:K) (hz:z∈V):(f z).card≤100001:=by
  have sb:f z⊆V:=Finset.filter_subset _ _
  apply b.cluster65 a w cn ar span (f z) (sb.trans sub) (fun k h=>e k (sb h)) n (fun k h=>buck k (sb h))
  intro k hk l hl kl
  exact chain65 a (sub hz) (sub (sb hk)) (sub (sb hl)) kl (Finset.mem_filter.mp hk).2 (Finset.mem_filter.mp hl).2
 have p:=Finset.card_le_card cover
 have m:=Finset.card_insert_le i (insert j (f i∪f j))
 have l:=Finset.card_insert_le j (f i∪f j)
 have w:=(Finset.card_union_le _ _).trans (Nat.add_le_add (cap i hi) (cap j hj))
 omega
theorem count65 (V:Finset K) (sub:V⊆U) (e:∀i∈V,poor65 D P S r t u ix C i):
 V.card≤20000400000:=by
 let m (i:K):=drop65 D P S t ix i/50
 have lim (i:K) (hi:i∈V):m i∈Finset.range 100000:=by
  have h:=(a.base i (sub hi)).2.1
  have c:=ar.cap
  rw[Finset.mem_range]
  unfold m drop65 heightH cover
  omega
 have h (k:ℕ) (_:k∈Finset.range 100000):(V.filter fun i=>m i=k).card≤200004:=by
  have sb:(V.filter fun i=>m i=k)⊆V:=Finset.filter_subset _ _
  apply b.bucket65 a w cn ar span ha hb _ (sb.trans sub) (fun i h=>e i (sb h)) (50*k)
  intro i hi
  have hh:=(Finset.mem_filter.mp hi).2
  unfold m at hh
  omega
 have c:=Finset.sum_le_sum h
 rw[←Finset.card_eq_sum_card_fiberwise (s:=V) (t:=Finset.range 100000) (f:=m)
    (fun {i} h=>lim i h),Finset.sum_const,smul_eq_mul,Finset.card_range] at c
 exact c
end Ledger
end
end Graph47
end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47

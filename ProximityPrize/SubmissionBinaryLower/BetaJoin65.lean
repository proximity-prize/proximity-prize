import ProximityPrize.SubmissionBinaryLower.BetaBase60
import ProximityPrize.SubmissionBinaryLower.BetaSource64
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open BetaKernel.NativeTypes B6444Field B6444Jet
open scoped Classical BigOperators
set_option maxHeartbeats 2600000
set_option maxRecDepth 6200
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => algebraMap K L
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
variable {D:KerD45Data} {S:KerD45Syzygy D} {p q r:K[X]}
variable {data:NativeFlatBetaData S p q r}
theorem sourceExterior65 (F:NativeRootLevel data) (eight:F.j=8):
 (∑i:I,sourceOrder data (nativeDomainEmbedding i))+1023≤(data.source.natDegree:ℤ):=by
 have form:data.source=Ndom*F.e0^(2^(9+2))+F.d0^(2^(9+2)):=by
  rw[data.source_form,F.denominator,F.numerator,eight,←pow_mul,←pow_mul]
  rfl
 have size:=source_at64 9 Ndom _ _ _ _ _ F.e_nonzero
  (linear_degree emb low9 10 (by decide) (by decide +kernel)) split9 form
 change data.source.natDegree=max (1024+2048*F.e0.natDegree)
    (2048*(F.d0+linear emb high9*F.e0).natDegree) at size
 have sz:F.d0.natDegree=1024+F.e0.natDegree:=by
  have h:=data.degree_d
  rw[F.numerator,F.denominator,eight,natDegree_pow,natDegree_pow] at h
  norm_num at h
  omega
 let A:=Finset.univ.filter fun i=>0<sourceOrder data (nativeDomainEmbedding i)
 let R:=A.map nativeDomainEmbedding
 have sep:(data.source.map jK).Separable:=
  (PerfectField.separable_iff_squarefree.mpr data.source_squarefree).map
 have sub:(∑ i:I,sourceOrder data (nativeDomainEmbedding i))≤(R.card:ℤ):=by
  rw[show R.card=A.card from Finset.card_map _]
  calc
   _ ≤ ∑ i:I,if 0<sourceOrder data (nativeDomainEmbedding i) then (1:ℤ) else 0:=by
    apply Finset.sum_le_sum
    intro i _
    split_ifs with ht
    ·unfold sourceOrder
     exact_mod_cast rootMultiplicity_le_one_of_separable sep (nativeDomainEmbedding i)
    exact le_of_not_gt ht
   _ = _:=by rw[← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
 have joint (x:L) (hx:x∈R):F.d0.eval₂ jK x=0∧Ndom.eval₂ jK x=0:=by
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
  have hm:=(Finset.mem_filter.mp hi).2
  unfold sourceOrder at hm
  have hr:(data.source.map jK).eval (nativeDomainEmbedding i)=0:=
    (rootMultiplicity_pos sep.ne_zero).mp (by exact_mod_cast hm)
  have hw:Ndom.eval₂ jK (nativeDomainEmbedding i)=0:=by
   change Ndom.eval₂ jK (jK (BinaryIRSProfile.domain i))=0
   rw[←eval_map,eval_map_apply,show Ndom.eval _=0 from locator_root i,map_zero]
  rw[eval_map,form,eval₂_add,eval₂_mul,hw,zero_mul,zero_add,eval₂_pow] at hr
  exact ⟨by by_contra ne;exact pow_ne_zero _ ne hr,hw⟩
 by_cases sm:data.source.natDegree<2048
 ·have ed:F.e0.natDegree=0:=by omega
  have ad:(F.d0+linear emb high9*F.e0).natDegree=0:=by omega
  obtain ⟨e,he⟩:=natDegree_eq_zero.mp ed
  obtain ⟨a,ha⟩:=natDegree_eq_zero.mp ad
  have en:jK e≠0:=by
   intro hz
   have h:= (jK).injective (hz.trans (map_zero jK).symm)
   exact F.e_nonzero (by rw[←he,h,map_zero])
  have val (x:L) (h:x∈R):
    leval ((jK).comp emb) high9 x*jK e=jK a∧
    leval ((jK).comp emb) low9 x+(leval ((jK).comp emb) high9 x)^2048=0:=by
   obtain ⟨u,v⟩:=joint x h
   have w:=congrArg (fun p:K[X]=>p.eval₂ jK x) ha
   rw[eval₂_C,eval₂_add,u,zero_add,eval₂_mul,←he,eval₂_C,linear_eval] at w
   rw[split9,eval₂_add,eval₂_pow,linear_eval,linear_eval] at v
   exact ⟨w.symm,v⟩
  have small:R.card≤1:=by
   apply Finset.card_le_one.mpr
   intro x hx y hy
   have p:=val x hx
   have q:=val y hy
   have g:=mul_right_cancel₀ en (p.1.trans q.1.symm)
   rw[g] at p
   have j:=add_right_cancel (p.2.trans q.2.symm)
   have z:x+y=0:=by
    apply inject9 ((jK).comp emb)
    ·rw[ladd,j,CharTwo.add_self_eq_zero]
    rw[ladd,g,CharTwo.add_self_eq_zero]
   simpa only[CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left z
  omega
 have big:R.card≤F.d0.natDegree:=by
  have h:=sum_rootMultiplicity_le_natDegree (W:=F.d0.map jK) R
  rw[natDegree_map] at h
  apply le_trans _ h
  simpa using Finset.sum_le_sum (s:=R) (fun x hx=>show 1≤(F.d0.map jK).rootMultiplicity x from
   (rootMultiplicity_pos ((Polynomial.map_ne_zero_iff (jK).injective).mpr F.d_nonzero)).mpr
     (by change (F.d0.map jK).eval x=0;rw[eval_map];exact (joint x hx).1))
 omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace

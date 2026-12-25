import ProximityPrize.SubmissionBinaryLower.ZGlobal60
import ProximityPrize.SubmissionBinaryLower.BetaBase60
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open Polynomial B6401Params B6407Table4Common B6407Table4Common.KerD45Data B6407Table4K
open B6407NativePlace B6407TerminalResultant B6407ExteriorNative B6407ExteriorHasse
open BetaKernel.NativeTypes B6444Field B6444Jet B6445Zero
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 2400000
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => algebraMap Fld L
attribute [local irreducible] Ndom
variable {D:KerD45Data} {S:KerD45Syzygy D} {p q r:Fld[X]}
variable {data:NativeFlatBetaData S p q r}
theorem jointBound62 (F:NativeRootLevel data) (five:F.j=5) :
    3*(∑ i:I, sourceOrder data (nativeDomainEmbedding i)) ≤ (data.source.natDegree:ℤ)+4550:=by
 let u:=F.d0.map jK
 let v:=F.e0.map jK
 have un:u≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr F.d_nonzero
 have vn:v≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr F.e_nonzero
 have cop:IsCoprime u v:=F.reduced.map (Polynomial.mapRingHom jK)
 have sz:u.natDegree=v.natDegree+8192:=by
  have hh:=data.degree_d
  rw[F.numerator,F.denominator,five,natDegree_pow,natDegree_pow] at hh
  unfold u v
  rw[natDegree_map,natDegree_map]
  norm_num at hh
  omega
 obtain ⟨P,b,f,ju,ev,src⟩:=make_split60 _ u v (Ndom.map jK) un vn cop sz B6445Zero.split60
 have he:P.U=data.source.map jK:=by
  rw[src,data.source_form,F.denominator,F.numerator,five,Polynomial.map_add,Polynomial.map_mul,
   Polynomial.map_pow,Polynomial.map_pow,Polynomial.map_pow,Polynomial.map_pow,←pow_mul,←pow_mul]
  rfl
 let A:Finset I:=Finset.univ.filter fun i=>0<sourceOrder data (nativeDomainEmbedding i)
 let R:=A.map nativeDomainEmbedding
 have joint:Joint P R:=by
  intro x hx
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
  have hm:= (Finset.mem_filter.mp hi).2
  unfold sourceOrder at hm
  have hn:data.source.map jK≠0:=by rw[←he];exact f.un
  have hr: (data.source.map jK).eval (nativeDomainEmbedding i)=0:=
   (rootMultiplicity_pos hn).mp (by exact_mod_cast hm)
  have hw:(Ndom.map jK).eval (nativeDomainEmbedding i)=0:=by
   change (Ndom.map jK).eval (jK (BinaryIRSProfile.domain i))=0
   rw[eval_map_apply,show Ndom.eval _=0 from locator_root i,map_zero]
  have z:=hr
  rw[←he,src,eval_add,eval_mul,hw,zero_mul,zero_add,eval_pow] at z
  have j:u.eval (nativeDomainEmbedding i)=0:=by
   by_contra nz
   exact pow_ne_zero _ nz z
  rw[ju,he,ev]
  refine ⟨j,hr,?_⟩
  intro ve
  obtain ⟨a,b,eq⟩:=cop
  have h:=congrArg (Polynomial.eval (nativeDomainEmbedding i)) eq
  simp [eval_add,eval_mul,j,ve] at h
 have bd:=Narrow62.finish_joint62 _ f joint
 rw[he,natDegree_map,show R.card=A.card from Finset.card_map _] at bd
 have sub:(∑ i:I,sourceOrder data (nativeDomainEmbedding i))≤(A.card:ℤ):=by
  have sep:(data.source.map jK).Separable:=
   (PerfectField.separable_iff_squarefree.mpr data.source_squarefree).map
  calc
   _ ≤ ∑ i:I,if 0<sourceOrder data (nativeDomainEmbedding i) then (1:ℤ) else 0:=by
    apply Finset.sum_le_sum
    intro i _
    split_ifs with ht
    ·unfold sourceOrder
     exact_mod_cast rootMultiplicity_le_one_of_separable sep (nativeDomainEmbedding i)
    exact le_of_not_gt ht
   _ = _:=by rw[← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
 omega
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60


import ProximityPrize.SubmissionBinaryLower.ZGlobal60
set_option Elab.async false

set_option linter.all false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open Polynomial B6444Field
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
noncomputable section
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
local notation "emb" => (algebraMap BF64 K)
private theorem linearK73 (xs:List BF64) :
 (linear emb xs).map jK = linear ((jK).comp emb) xs:=by
 have e:(mapRingHom jK).comp (C.comp emb) = C.comp ((jK).comp emb):=by ext;simp
 unfold linear
 have h:=leval_map (C.comp emb) (mapRingHom jK) xs (Polynomial.X:K[X])
 rw[e] at h
 simpa using h
theorem Frame.transferF73 {S:Source K} {p:K[X]}
 (f:Frame S 256 8192 (linear emb high6) (linear emb low6) p):
 Witness S ((4550+S.U.natDegree)/3):=by
 let A:Source L:=⟨S.e.map jK,S.J.map jK,S.U.map jK,S.ℓ⟩
 have un:A.U≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr f.un
 have cop:IsCoprime A.J A.e:=f.red.map (mapRingHom jK)
 have cr:IsCoprime A.U (A.e^A.ℓ):=by
  change IsCoprime (S.U.map jK) ((S.e.map jK)^S.ℓ)
  rw[←Polynomial.map_pow]
  exact f.redU.map (mapRingHom jK)
 have raw:Frame A 256 8192 (linear ((jK).comp emb) high6) (linear ((jK).comp emb) low6) (p.map jK):=by
  refine ⟨f.len,f.pow,(Polynomial.map_ne_zero_iff (jK).injective).mpr f.jn,
   (Polynomial.map_ne_zero_iff (jK).injective).mpr f.en,un,cop,cr,add_linear _ _,add_linear _ _,?_,?_,?_,?_⟩
  ·change S.J.map jK=_
   rw[f.ej,Polynomial.map_add,Polynomial.map_mul,linearK73]
  ·change S.U.map jK=_
   rw[f.eu,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_pow,linearK73]
  ·change (S.J.map jK).natDegree=(S.e.map jK).natDegree+8192
   rw[natDegree_map,natDegree_map,f.jd]
  ·change (S.U.map jK).natDegree=max (256*(S.e.map jK).natDegree+256/2) (256*(p.map jK).natDegree)
   rw[natDegree_map,natDegree_map,natDegree_map,f.top]
 let R:=A.U.roots.toFinset.filter (fun x=>A.J.eval x=0)
 have rt:B6445Zero.Joint A R:=by
  intro x hx
  obtain ⟨u,v⟩:=Finset.mem_filter.mp hx
  have hu: A.U.eval x=0:=(mem_roots un).mp (Multiset.mem_toFinset.mp u)
  refine ⟨v,hu,?_⟩
  intro ne
  obtain ⟨b,c,eq⟩:=cop
  have hh:=congrArg (Polynomial.eval x) eq
  simp [eval_add,eval_mul,v,ne] at hh
 have bd:=Narrow62.finish_joint62 _ raw rt
 have nd:A.U.natDegree=S.U.natDegree:=natDegree_map jK
 rw[nd] at bd
 let Q:=∏ a∈R,(Polynomial.X-C a)
 have qn:Q≠0:=Finset.prod_ne_zero_iff.mpr fun i _=>X_sub_C_ne_zero _
 have qd:Q.natDegree=R.card:=natDegree_finsetProd_X_sub_C_eq_card R (fun a=>a)
 refine ⟨1,by decide,Q,qn,by omega,?_⟩
 intro x hx hu
 have mem:x∈R:=Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots un).mpr hu),hx⟩
 apply (rootMultiplicity_pos qn).mpr
 exact dvd_iff_isRoot.mp (Finset.dvd_prod_of_mem (fun a=>Polynomial.X-C a) mem)
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet

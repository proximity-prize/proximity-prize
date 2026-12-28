import ProximityPrize.SubmissionBinaryLower.ZGlobal60
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial ucw
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
noncomputable section
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
local notation "emb" => (algebraMap BF64 K)
private theorem uA3D (xs:List BF64) :
 (linear emb xs).map jK = linear ((jK).comp emb) xs:=by
 have e:(mapRingHom jK).comp (C.comp emb) = C.comp ((jK).comp emb):=by ext;simp
 unfold linear
 have h:=leval_map (C.comp emb) (mapRingHom jK) xs (Polynomial.X:K[X])
 rw[e] at h
 simpa using h
theorem Frame.uBPV {S:Source K} {p:K[X]}
 (f:Frame S 256 8192 (linear emb high6) (linear emb low6) p):
 ∃ M:ℕ,Witness S M ∧ 3*M≤4550+S.U.natDegree ∧
 (S.U.natDegree≤9856 ∨ 17280≤S.U.natDegree ∨
   (5*M≤17054+S.U.natDegree ∧ 1280*M≤4194304+266*S.U.natDegree)) ∧
 (S.U.natDegree≤12416 ∨ 14976≤S.U.natDegree ∨ 8*M≤17312+2*S.U.natDegree ∨
  ((S.U.natDegree=256*S.e.natDegree+2048 ∨ S.U.natDegree=256*S.e.natDegree+4096) ∧
    7*M≤25794+S.U.natDegree) ∨ S.U.natDegree=256*S.e.natDegree+8192):=by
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
   rw[f.ej,Polynomial.map_add,Polynomial.map_mul,uA3D]
  ·change S.U.map jK=_
   rw[f.eu,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_pow,uA3D]
  ·change (S.J.map jK).natDegree=(S.e.map jK).natDegree+8192
   rw[natDegree_map,natDegree_map,f.jd]
  ·change (S.U.map jK).natDegree=max (256*(S.e.map jK).natDegree+256/2) (256*(p.map jK).natDegree)
   rw[natDegree_map,natDegree_map,natDegree_map,f.top]
 let R:=A.U.roots.toFinset.filter (fun x=>A.J.eval x=0)
 have rt:ujy.Joint A R:=by
  intro x hx
  obtain ⟨u,v⟩:=Finset.mem_filter.mp hx
  have hu: A.U.eval x=0:=(mem_roots un).mp (Multiset.mem_toFinset.mp u)
  refine ⟨v,hu,?_⟩
  intro ne
  obtain ⟨b,c,eq⟩:=cop
  have hh:=congrArg (Polynomial.eval x) eq
  simp [eval_add,eval_mul,v,ne] at hh
 have bd:=umz.uAeU _ raw rt
 have nd:A.U.natDegree=S.U.natDegree:=natDegree_map jK
 have ne:A.e.natDegree=S.e.natDegree:=natDegree_map jK
 rw[nd] at bd
 refine ⟨R.card,?_,bd,?_,?_⟩
 rotate_left
 ·
  have t:=f.top
  by_cases h:S.U.natDegree≤9856 ∨ 17280≤S.U.natDegree
  ·omega
  have r:=ujy.cut_card (uADQ.uBCB _ raw (by omega) (by omega)) rt
  omega
 ·
  by_cases h:S.U.natDegree≤12416 ∨ 14976≤S.U.natDegree
  ·omega
  have r:=umz.uAib _ raw rt (by omega) (by omega)
  rw[nd,ne] at r
  exact .inr (.inr r)
 let Q:=∏ a∈R,(Polynomial.X-C a)
 have qn:Q≠0:=Finset.prod_ne_zero_iff.mpr fun i _=>X_sub_C_ne_zero _
 have qd:Q.natDegree=R.card:=natDegree_finsetProd_X_sub_C_eq_card R (fun a=>a)
 refine ⟨1,by decide,Q,qn,by clear * - qd;omega,?_⟩
 intro x hx hu
 have mem:x∈R:=Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots un).mpr hu),hx⟩
 apply (rootMultiplicity_pos qn).mpr
 exact dvd_iff_isRoot.mp (Finset.dvd_prod_of_mem (fun a=>Polynomial.X-C a) mem)

theorem Frame.uBPV75 {S:Source K} {p:K[X]}
 (f:Frame S 256 8192 (linear emb high6) (linear emb low6) p):
 ∃ M:ℕ,Witness S M ∧
 (S.U.natDegree≤8192 ∨ 9856<S.U.natDegree ∨ 4*M≤8496+S.U.natDegree) ∧
 (S.U.natDegree≤8192 ∨ 12288≤S.U.natDegree ∨ 4*M≤8656+S.U.natDegree) ∧
 (S.U.natDegree≤12287 ∨ 14976<S.U.natDegree ∨ 4*M≤8656+S.U.natDegree ∨
  ((S.U.natDegree=256*S.e.natDegree+4096 ∨ S.U.natDegree=256*S.e.natDegree+8192) ∧
    7*M≤25731+S.U.natDegree) ∨
  (14080<S.U.natDegree ∧ (S.U.natDegree=256*S.e.natDegree+2048 ∨ S.U.natDegree=256*S.e.natDegree+4096) ∧
    7*M≤25794+S.U.natDegree) ∨
  (14080<S.U.natDegree ∧ S.U.natDegree=256*S.e.natDegree+8192)):=by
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
   rw[f.ej,Polynomial.map_add,Polynomial.map_mul,uA3D]
  ·change S.U.map jK=_
   rw[f.eu,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_pow,uA3D]
  ·change (S.J.map jK).natDegree=(S.e.map jK).natDegree+8192
   rw[natDegree_map,natDegree_map,f.jd]
  ·change (S.U.map jK).natDegree=max (256*(S.e.map jK).natDegree+256/2) (256*(p.map jK).natDegree)
   rw[natDegree_map,natDegree_map,natDegree_map,f.top]
 let R:=A.U.roots.toFinset.filter (fun x=>A.J.eval x=0)
 have rt:ujy.Joint A R:=by
  intro x hx
  obtain ⟨u,v⟩:=Finset.mem_filter.mp hx
  have hu: A.U.eval x=0:=(mem_roots un).mp (Multiset.mem_toFinset.mp u)
  refine ⟨v,hu,?_⟩
  intro ne
  obtain ⟨b,c,eq⟩:=cop
  have hh:=congrArg (Polynomial.eval x) eq
  simp [eval_add,eval_mul,v,ne] at hh
 have nd:A.U.natDegree=S.U.natDegree:=natDegree_map jK
 have ne:A.e.natDegree=S.e.natDegree:=natDegree_map jK
 have np:(p.map jK).natDegree=p.natDegree:=natDegree_map jK
 have hd:(linear ((jK).comp emb) high6).natDegree=8192:=udv ((jK).comp emb) high6 13 unA.1 unA.2
 have copP:IsCoprime (p.map jK) A.e:=by
  obtain ⟨u,v,eq⟩:=raw.red
  rw[raw.ej] at eq
  refine ⟨u,u*linear ((jK).comp emb) high6+v,?_⟩
  linear_combination eq
 have topA:=raw.top
 have ind_low (lo:8192<A.U.natDegree) (hi:A.U.natDegree<12288):
   uvA.Independent A.e (A.e*linear ((jK).comp emb) high6+p.map jK) (linear ((jK).comp emb) low6):=by
  have lo':8192 < max (256 * A.e.natDegree + 128) (256 * (p.map jK).natDegree):=by omega
  have hi':max A.e.natDegree (p.map jK).natDegree ≤ 55:=by omega
  by_cases d16:(p.map jK).natDegree=A.e.natDegree+16
  ·rcases umz.uDPm ((jK).comp emb) raw.en copP lo' hi' d16 with a|⟨big,_⟩
   ·exact a
   ·omega
  by_cases d32:(p.map jK).natDegree=A.e.natDegree+32
  ·rcases umz.uDih ((jK).comp emb) raw.en copP lo' hi' d32 with a|⟨big,_⟩
   ·exact a
   ·omega
  by_cases d8:(p.map jK).natDegree=A.e.natDegree+8
  ·exact umz.uAuI ((jK).comp emb) raw.en copP lo' hi' d8
  exact umz.uAz7 ((jK).comp emb) raw.en copP lo' (by omega) d8 d16 d32
 refine ⟨R.card,?_,?_,?_,?_⟩
 ·let Q:=∏ a∈R,(Polynomial.X-C a)
  have qn:Q≠0:=Finset.prod_ne_zero_iff.mpr fun i _=>X_sub_C_ne_zero _
  have qd:Q.natDegree=R.card:=natDegree_finsetProd_X_sub_C_eq_card R (fun a=>a)
  refine ⟨1,by decide,Q,qn,by clear * - qd;omega,?_⟩
  intro x hx hu
  have mem:x∈R:=Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots un).mpr hu),hx⟩
  apply (rootMultiplicity_pos qn).mpr
  exact dvd_iff_isRoot.mp (Finset.dvd_prod_of_mem (fun a=>Polynomial.X-C a) mem)
 ·by_cases h:S.U.natDegree≤8192 ∨ 9856<S.U.natDegree
  ·omega
  have r:=uvA.uBCD75_lo raw rt hd (by omega) (by omega) (ind_low (by omega) (by omega))
  omega
 ·by_cases h:S.U.natDegree≤8192 ∨ 12288≤S.U.natDegree
  ·omega
  have r:=uvA.uBCD75 raw rt hd (by omega) (by omega) (ind_low (by omega) (by omega))
  omega
 ·by_cases h:S.U.natDegree≤12287 ∨ 14976<S.U.natDegree
  ·omega
  have lo':8192 < max (256 * A.e.natDegree + 128) (256 * (p.map jK).natDegree):=by omega
  by_cases mid:S.U.natDegree≤14080
  ·have hi':max A.e.natDegree (p.map jK).natDegree ≤ 55:=by omega
   by_cases d16:(p.map jK).natDegree=A.e.natDegree+16
   ·rcases umz.uDPm ((jK).comp emb) raw.en copP lo' hi' d16 with a|⟨_,a⟩
    ·have r:=uvA.uBCD75 raw rt hd (by omega) (by omega) a
     omega
    ·have r:=uvA.uBCA75 raw rt hd (by omega) (by omega) a
     right;right;right;left;exact ⟨.inl (by omega),by omega⟩
   by_cases d32:(p.map jK).natDegree=A.e.natDegree+32
   ·rcases umz.uDih ((jK).comp emb) raw.en copP lo' hi' d32 with a|⟨_,a⟩
    ·have r:=uvA.uBCD75 raw rt hd (by omega) (by omega) a
     omega
    ·have r:=uvA.uBCA75 raw rt hd (by omega) (by omega) a
     right;right;right;left;exact ⟨.inr (by omega),by omega⟩
   by_cases d8:(p.map jK).natDegree=A.e.natDegree+8
   ·have r:=uvA.uBCD75 raw rt hd (by omega) (by omega) (umz.uAuI ((jK).comp emb) raw.en copP lo' hi' d8)
    omega
   have r:=uvA.uBCD75 raw rt hd (by omega) (by omega) (umz.uAz7 ((jK).comp emb) raw.en copP lo' (by omega) d8 d16 d32)
   omega
  have hi':max A.e.natDegree (p.map jK).natDegree ≤ 58:=by omega
  by_cases d32:(p.map jK).natDegree=A.e.natDegree+32
  ·right;right;right;right;right;exact ⟨by omega,by omega⟩
  by_cases gap:(p.map jK).natDegree=A.e.natDegree+8 ∨ (p.map jK).natDegree=A.e.natDegree+16
  ·have sep:A.U.natDegree=256*A.e.natDegree+2048 ∨ A.U.natDegree=256*A.e.natDegree+4096:=by omega
   have cut:=raw.uCHt hd 3 58 1218 7 ((25794+A.U.natDegree)/7)
     (by omega) le_rfl sep (by decide) (by decide) (by omega) (by decide)
   have r:=ujy.cut_card cut rt
   right;right;right;right;left;exact ⟨by omega,by omega,by omega⟩
  have r:=uvA.uBCD75 raw rt hd (by omega) (by omega) (umz.uAz7 ((jK).comp emb) raw.en copP lo' hi' (by omega) (by omega) d32)
  omega


theorem Frame.uBPV75_hi {S:Source K} {p:K[X]}
 (f:Frame S 256 8192 (linear emb high6) (linear emb low6) p):
 ∃ M:ℕ,Witness S M ∧
 (S.U.natDegree≤8192 ∨ 12288≤S.U.natDegree ∨ 128*M≤262144+33*S.U.natDegree) ∧
 (S.U.natDegree≤8192 ∨ 256*S.e.natDegree+16384≤S.U.natDegree ∨
  128*M≤262144+33*S.U.natDegree ∨
  (S.U.natDegree≤14080 ∧ (S.U.natDegree=256*S.e.natDegree+4096 ∨ S.U.natDegree=256*S.e.natDegree+8192) ∧ 7*M≤25731+S.U.natDegree) ∨
  (14080<S.U.natDegree ∧ S.U.natDegree≤14976 ∧ (S.U.natDegree=256*S.e.natDegree+2048 ∨ S.U.natDegree=256*S.e.natDegree+4096) ∧ 7*M≤25794+S.U.natDegree) ∨
  (14080<S.U.natDegree ∧ (S.U.natDegree=256*S.e.natDegree+2048 ∨ S.U.natDegree=256*S.e.natDegree+4096 ∨ S.U.natDegree=256*S.e.natDegree+8192))):=by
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
   rw[f.ej,Polynomial.map_add,Polynomial.map_mul,uA3D]
  ·change S.U.map jK=_
   rw[f.eu,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_pow,uA3D]
  ·change (S.J.map jK).natDegree=(S.e.map jK).natDegree+8192
   rw[natDegree_map,natDegree_map,f.jd]
  ·change (S.U.map jK).natDegree=max (256*(S.e.map jK).natDegree+256/2) (256*(p.map jK).natDegree)
   rw[natDegree_map,natDegree_map,natDegree_map,f.top]
 let R:=A.U.roots.toFinset.filter (fun x=>A.J.eval x=0)
 have rt:ujy.Joint A R:=by
  intro x hx
  obtain ⟨u,v⟩:=Finset.mem_filter.mp hx
  have hu: A.U.eval x=0:=(mem_roots un).mp (Multiset.mem_toFinset.mp u)
  refine ⟨v,hu,?_⟩
  intro ne
  obtain ⟨b,c,eq⟩:=cop
  have hh:=congrArg (Polynomial.eval x) eq
  simp [eval_add,eval_mul,v,ne] at hh
 have nd:A.U.natDegree=S.U.natDegree:=natDegree_map jK
 have ne:A.e.natDegree=S.e.natDegree:=natDegree_map jK
 have np:(p.map jK).natDegree=p.natDegree:=natDegree_map jK
 have hd:(linear ((jK).comp emb) high6).natDegree=8192:=udv ((jK).comp emb) high6 13 unA.1 unA.2
 have copP:IsCoprime (p.map jK) A.e:=by
  obtain ⟨u,v,eq⟩:=raw.red
  rw[raw.ej] at eq
  refine ⟨u,u*linear ((jK).comp emb) high6+v,?_⟩
  linear_combination eq
 have topA:=raw.top
 refine ⟨R.card,?_,?_,?_⟩
 ·let Q:=∏ a∈R,(Polynomial.X-C a)
  have qn:Q≠0:=Finset.prod_ne_zero_iff.mpr fun i _=>X_sub_C_ne_zero _
  have qd:Q.natDegree=R.card:=natDegree_finsetProd_X_sub_C_eq_card R (fun a=>a)
  refine ⟨1,by decide,Q,qn,by clear * - qd;omega,?_⟩
  intro x hx hu
  have mem:x∈R:=Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots un).mpr hu),hx⟩
  apply (rootMultiplicity_pos qn).mpr
  exact dvd_iff_isRoot.mp (Finset.dvd_prod_of_mem (fun a=>Polynomial.X-C a) mem)
 ·by_cases h:S.U.natDegree≤8192 ∨ 12288≤S.U.natDegree
  ·omega
  have lo':8192 < max (256 * A.e.natDegree + 128) (256 * (p.map jK).natDegree):=by omega
  have hi':max A.e.natDegree (p.map jK).natDegree ≤ 55:=by omega
  have ind:uvA.Independent A.e (A.e*linear ((jK).comp emb) high6+p.map jK) (linear ((jK).comp emb) low6):=by
   by_cases d16:(p.map jK).natDegree=A.e.natDegree+16
   ·rcases umz.uDPm ((jK).comp emb) raw.en copP lo' hi' d16 with a|⟨big,_⟩
    ·exact a
    ·omega
   by_cases d32:(p.map jK).natDegree=A.e.natDegree+32
   ·rcases umz.uDih ((jK).comp emb) raw.en copP lo' hi' d32 with a|⟨big,_⟩
    ·exact a
    ·omega
   by_cases d8:(p.map jK).natDegree=A.e.natDegree+8
   ·exact umz.uAuI ((jK).comp emb) raw.en copP lo' hi' d8
   exact umz.uAz7_75 ((jK).comp emb) raw.en copP lo' (by omega) d8 d16 d32
  have r:=uvA.uBCD75_dyn raw rt hd ind
  omega
 ·by_cases h:S.U.natDegree≤8192 ∨ 256*S.e.natDegree+16384≤S.U.natDegree
  ·omega
  have lo':8192 < max (256 * A.e.natDegree + 128) (256 * (p.map jK).natDegree):=by omega
  have hlt:(p.map jK).natDegree < A.e.natDegree + 64:=by omega
  by_cases mid:S.U.natDegree≤14080
  ·have hi':max A.e.natDegree (p.map jK).natDegree ≤ 55:=by omega
   by_cases d16:(p.map jK).natDegree=A.e.natDegree+16
   ·rcases umz.uDPm ((jK).comp emb) raw.en copP lo' hi' d16 with a|⟨_,a⟩
    ·have r:=uvA.uBCD75_dyn raw rt hd a
     omega
    ·have r:=uvA.uBCA75 raw rt hd (by omega) (by omega) a
     right;right;right;left;exact ⟨by omega,.inl (by omega),by omega⟩
   by_cases d32:(p.map jK).natDegree=A.e.natDegree+32
   ·rcases umz.uDih ((jK).comp emb) raw.en copP lo' hi' d32 with a|⟨_,a⟩
    ·have r:=uvA.uBCD75_dyn raw rt hd a
     omega
    ·have r:=uvA.uBCA75 raw rt hd (by omega) (by omega) a
     right;right;right;left;exact ⟨by omega,.inr (by omega),by omega⟩
   by_cases d8:(p.map jK).natDegree=A.e.natDegree+8
   ·have r:=uvA.uBCD75_dyn raw rt hd (umz.uAuI ((jK).comp emb) raw.en copP lo' hi' d8)
    omega
   have r:=uvA.uBCD75_dyn raw rt hd (umz.uAz7_75 ((jK).comp emb) raw.en copP lo' hlt d8 d16 d32)
   omega
  by_cases d32:(p.map jK).natDegree=A.e.natDegree+32
  ·right;right;right;right;right;exact ⟨by omega,.inr (.inr (by omega))⟩
  by_cases gap:(p.map jK).natDegree=A.e.natDegree+8 ∨ (p.map jK).natDegree=A.e.natDegree+16
  ·by_cases cap14:S.U.natDegree≤14976
   ·have sep:A.U.natDegree=256*A.e.natDegree+2048 ∨ A.U.natDegree=256*A.e.natDegree+4096:=by omega
    have cut:=raw.uCHt hd 3 58 1218 7 ((25794+A.U.natDegree)/7)
      (by omega) le_rfl sep (by decide) (by decide) (by omega) (by decide)
    have r:=ujy.cut_card cut rt
    right;right;right;right;left;exact ⟨by omega,cap14,by omega,by omega⟩
   right;right;right;right;right
   rcases gap with g8|g16
   ·exact ⟨by omega,.inl (by omega)⟩
   ·exact ⟨by omega,.inr (.inl (by omega))⟩
  have r:=uvA.uBCD75_dyn raw rt hd (umz.uAz7_75 ((jK).comp emb) raw.en copP lo' hlt (by omega) (by omega) d32)
  omega


theorem Frame.uBPV75_v3 {S:Source K} {p:K[X]}
 (f:Frame S 256 8192 (linear emb high6) (linear emb low6) p):
 ∃ M:ℕ,Witness S M ∧
 (S.U.natDegree≤8192 ∨ 256*S.e.natDegree+16384≤S.U.natDegree ∨
  128*M≤262144+33*S.U.natDegree ∨
  ((S.U.natDegree=256*S.e.natDegree+4096 ∨ S.U.natDegree=256*S.e.natDegree+8192) ∧
   1792*M≤6291456+277*S.U.natDegree) ∨
  (16128<S.U.natDegree ∧ S.U.natDegree=256*S.e.natDegree+8192)):=by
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
   rw[f.ej,Polynomial.map_add,Polynomial.map_mul,uA3D]
  ·change S.U.map jK=_
   rw[f.eu,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_pow,uA3D]
  ·change (S.J.map jK).natDegree=(S.e.map jK).natDegree+8192
   rw[natDegree_map,natDegree_map,f.jd]
  ·change (S.U.map jK).natDegree=max (256*(S.e.map jK).natDegree+256/2) (256*(p.map jK).natDegree)
   rw[natDegree_map,natDegree_map,natDegree_map,f.top]
 let R:=A.U.roots.toFinset.filter (fun x=>A.J.eval x=0)
 have rt:ujy.Joint A R:=by
  intro x hx
  obtain ⟨u,v⟩:=Finset.mem_filter.mp hx
  have hu: A.U.eval x=0:=(mem_roots un).mp (Multiset.mem_toFinset.mp u)
  refine ⟨v,hu,?_⟩
  intro ne
  obtain ⟨b,c,eq⟩:=cop
  have hh:=congrArg (Polynomial.eval x) eq
  simp [eval_add,eval_mul,v,ne] at hh
 have nd:A.U.natDegree=S.U.natDegree:=natDegree_map jK
 have ne:A.e.natDegree=S.e.natDegree:=natDegree_map jK
 have np:(p.map jK).natDegree=p.natDegree:=natDegree_map jK
 have top:=f.top
 have hd:(linear ((jK).comp emb) high6).natDegree=8192:=udv _ high6 13 unA.1 unA.2
 have copP:IsCoprime (p.map jK) A.e:=by
  obtain ⟨u,v,eq⟩:=cop
  refine ⟨u,v+u*linear ((jK).comp emb) high6,?_⟩
  rw[raw.ej] at eq
  linear_combination eq
 refine ⟨R.card,?_,?_⟩
 ·let Q:=∏ a∈R,(Polynomial.X-C a)
  have qn:Q≠0:=Finset.prod_ne_zero_iff.mpr fun i _=>X_sub_C_ne_zero _
  have qd:Q.natDegree=R.card:=natDegree_finsetProd_X_sub_C_eq_card R (fun a=>a)
  refine ⟨1,by decide,Q,qn,by clear * - qd;omega,?_⟩
  intro x hx hu
  have mem:x∈R:=Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots un).mpr hu),hx⟩
  apply (rootMultiplicity_pos qn).mpr
  exact dvd_iff_isRoot.mp (Finset.dvd_prod_of_mem (fun a=>Polynomial.X-C a) mem)
 ·by_cases h:S.U.natDegree≤8192 ∨ 256*S.e.natDegree+16384≤S.U.natDegree
  ·omega
  have lo':8192 < max (256 * A.e.natDegree + 128) (256 * (p.map jK).natDegree):=by omega
  have hlt:(p.map jK).natDegree < A.e.natDegree + 64:=by omega
  by_cases d8:(p.map jK).natDegree=A.e.natDegree+8
  ·have r:=uvA.uBCD75_dyn raw rt hd (umz.uAuI75 ((jK).comp emb) raw.en copP lo' d8)
   omega
  by_cases d16:(p.map jK).natDegree=A.e.natDegree+16
  ·rcases umz.uDPm75 ((jK).comp emb) raw.en copP lo' d16 with a|⟨_,a⟩
   ·have r:=uvA.uBCD75_dyn raw rt hd a
    omega
   ·have r:=uvA.uBCA75_dyn raw rt hd a
    right;right;right;left;exact ⟨.inl (by omega),by omega⟩
  by_cases d32:(p.map jK).natDegree=A.e.natDegree+32
  ·by_cases cap16:S.U.natDegree≤16128
   ·rcases umz.uDih75 ((jK).comp emb) raw.en copP lo' (by omega) d32 with a|⟨_,a⟩
    ·have r:=uvA.uBCD75_dyn raw rt hd a
     omega
    ·have r:=uvA.uBCA75_dyn raw rt hd a
     right;right;right;left;exact ⟨.inr (by omega),by omega⟩
   ·right;right;right;right;exact ⟨by omega,by omega⟩
  have r:=uvA.uBCD75_dyn raw rt hd (umz.uAz7_75 ((jK).comp emb) raw.en copP lo' hlt d8 d16 d32)
  omega


private theorem rect128 {F : Type} [Field F] [CharP F 2] {S : Source F}
    {a b c d A B C D T U : ℕ} (u : Axis S a b c d T) (v : Axis S A B C D U)
    (m n k r M j q : ℕ) (t : T = 2 ^ j * (k + 1)) (t' : U = q * (k + 1)) (odd : Odd q)
    (small : n < 2 ^ j) (rp : 0 < r) (rl : r ≤ S.ℓ)
    (high : m * (d + T) + n * (D + U) + k < (M + 1) * r)
    (count : (m * c + n * C + k + 1) * r < (m + 1) * (n + 1) * (k + 1)) : Cut S M := by
  apply grid u v (flat S) m n 0 k r M rp rl _ (by simpa using high) (by simpa using count)
  rintro ⟨i, l, w, x⟩ ⟨i', l', w', x'⟩ eq
  simp only [t, t', mul_zero, add_zero, ← mul_assoc, ← add_mul] at eq
  have ex := congrArg (fun b : ℕ => b % (k + 1)) eq
  rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
    Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt x'.isLt] at ex
  rw [ex] at eq
  replace eq := Nat.eq_of_mul_eq_mul_right (show 0 < k + 1 by omega) (Nat.add_right_cancel eq)
  have code : l.val * q ≡ l'.val * q [MOD 2 ^ j] := by
    have e := congrArg (fun b : ℕ => b % (2 ^ j)) eq
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right] at e
    exact e
  have ll := Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.cancel_right_of_coprime
    ((Nat.coprime_two_left.mpr odd).pow_left j) code) (by omega) (by omega)
  rw [ll] at eq
  have ii := Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2 ^ j) (Nat.add_right_cancel eq)
  ext <;> dsimp only <;> omega

private theorem u4e_shift {F : Type} [Field F] [CharP F 2] {S : Source F} {h l p h' p' : F[X]}
    (f : Frame S 128 16384 h l p) (hh' : AddPoly h') (ej' : S.J = S.e * h' + p')
    (c' : ℕ) (cc' : max S.e.natDegree p'.natDegree ≤ c') :
    Packed S 1 0 c' (1 : F[X]) ∧ Packed S 1 0 c' h' := by
  have e0 : Packed S 1 0 c' (1 : F[X]) := by
    refine ⟨here S.e, (here_deg S.e).trans ((le_max_left _ _).trans cc'), ?_⟩
    intro R _ _ σ x y nil hJ hU he
    rw [map_one, see_here, pow_one, pow_zero, mul_one, one_mul]
  have e1 : Packed S 1 0 c' h' := by
    refine ⟨here S.e * C h' - here p', ?_, ?_⟩
    · apply (natDegree_sub_le _ _).trans
      apply le_trans _ cc'
      exact max_le (natDegree_mul_le.trans (by rw [natDegree_C, add_zero]; exact (here_deg S.e).trans (le_max_left _ _)))
        ((here_deg p').trans (le_max_right _ _))
    · intro R _ _ σ x y nil hJ hU he
      rw [ej', eval₂_add, eval₂_mul] at hJ
      simp only [pow_one, pow_zero, one_mul, map_sub, map_mul, see_here, see_eval]
      change S.e.eval₂ σ x * (h'.eval₂ σ (x + y)) = _
      rw [hh' R σ x y]
      linear_combination hJ
  exact ⟨e0, e1⟩

private theorem add_poly_scale {F : Type} [Field F] [CharP F 2] (α : F) {q : F[X]} (hq : AddPoly q) :
    AddPoly (C α * q) := by
  intro R _ _ σ x y
  rw [eval₂_mul, eval₂_mul, eval₂_mul, eval₂_C, eval₂_C, eval₂_C, hq R σ x y, mul_add]

private theorem add_poly_add {F : Type} [Field F] [CharP F 2] {a b : F[X]} (ha : AddPoly a) (hb : AddPoly b) :
    AddPoly (a + b) := by
  intro R _ _ σ x y
  rw [eval₂_add, eval₂_add, eval₂_add, ha R σ x y, hb R σ x y]; ring

private theorem axes_128 {F : Type} [Field F] [CharP F 2] {S : Source F} {h l p : F[X]}
    (f : Frame S 128 16384 h l p) (hd : h.natDegree = 16384)
    (s c : ℕ) (pd : p.natDegree = S.e.natDegree + s) (sp : 0 < s) (cc : p.natDegree ≤ c) :
    Axis S 1 0 c 0 16384 ∧ Axis S 0 128 0 (128 * S.e.natDegree) (128 * s) := by
  obtain ⟨a, b⟩ := f.u4e hd (by decide) c (by omega)
  have hn : h ≠ 0 := fun hz => by rw [hz, natDegree_zero] at hd; omega
  have tt := f.top
  obtain ⟨_, _, pu, pv⟩ := f.pack le_rfl
  rw [f.len] at pu pv
  exact ⟨⟨⟨1, one_ne_zero, natDegree_one, a⟩, ⟨h, hn, hd, b⟩⟩,
    ⟨⟨S.e ^ 128, pow_ne_zero _ f.en, by rw [natDegree_pow], pv⟩,
     ⟨S.U, f.un, by omega, pu⟩⟩⟩

private theorem high5_split_32 {F : Type} [Field F] [CharP F 2] (η : BF64 →+* F) :
    linear η high5 - (linear η umz.coc32) ^ 128 =
      linear η umz.coV32 + C (η umz.coa32) * linear η low5 + C (η umz.cob32) * linear η umz.coT32 := by
  have h1 : high5 = plus (plus (plus umz.coV32 (scale umz.coa32 low5)) (scale umz.cob32 umz.coT32))
      (shift 7 umz.coc32) := by decide +kernel
  have h2 : linear η high5 = linear η umz.coV32 + C (η umz.coa32) * linear η low5 +
      C (η umz.cob32) * linear η umz.coT32 + (linear η umz.coc32) ^ 128 := by
    let σ : BF64 →+* F[X] := C.comp η
    change ucw.leval σ high5 Polynomial.X = _
    rw [h1, ucw.lplus, ucw.lplus, ucw.lplus, ucw.lscale, ucw.lscale, ucw.lshift]
    rfl
  rw [h2, add_sub_cancel_right]

private theorem coc32_deg {F : Type} [Field F] [CharP F 2] (η : BF64 →+* F) :
    (linear η umz.coc32).natDegree = 128 ∧ (linear η umz.coc32).leadingCoeff = 1 := by
  have hd : (linear η umz.coc32).natDegree = 128 := udv η umz.coc32 7 (by decide) (by decide +kernel)
  refine ⟨hd, ?_⟩
  rw [leadingCoeff, hd, show (128 : ℕ) = 2 ^ 7 by decide, uek]
  have h1 : atIndex umz.coc32 7 = 1 := by decide +kernel
  rw [h1, map_one]

private theorem coc32_sub_X128_deg {F : Type} [Field F] [CharP F 2] (η : BF64 →+* F) :
    (linear η umz.coc32 - Polynomial.X ^ 128).natDegree ≤ 64 := by
  have h1 : umz.coc32 = plus (plus (plus umz.coR032 (scale umz.cor032 low5)) (scale umz.cor132 umz.coT32))
      (shift 7 [1]) := by decide +kernel
  have h2 : linear η umz.coc32 - Polynomial.X ^ 128 =
      linear η umz.coR032 + C (η umz.cor032) * linear η low5 + C (η umz.cor132) * linear η umz.coT32 := by
    let σ : BF64 →+* F[X] := C.comp η
    have hs : linear η umz.coc32 = linear η umz.coR032 + C (η umz.cor032) * linear η low5 +
        C (η umz.cor132) * linear η umz.coT32 + Polynomial.X ^ 128 := by
      change ucw.leval σ umz.coc32 Polynomial.X = _
      rw [h1, ucw.lplus, ucw.lplus, ucw.lplus, ucw.lscale, ucw.lscale, ucw.lshift]
      simp [linear, ucw.leval, σ]
    rw [hs, add_sub_cancel_right]
  rw [h2]
  have d1 : (linear η umz.coR032).natDegree ≤ 16 := ujC η umz.coR032 4 (by decide)
  have d2 : (C (η umz.cor032) * linear η low5).natDegree ≤ 64 :=
    (natDegree_C_mul_le _ _).trans (udv η low5 6 unQ.1 unQ.2).le
  have d3 : (C (η umz.cor132) * linear η umz.coT32).natDegree ≤ 32 :=
    (natDegree_C_mul_le _ _).trans (ujC η umz.coT32 5 (by decide))
  exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (by omega) d2)) (by omega))

theorem Frame.uBPV75_32 {S : Source K} {p : K[X]}
    (f : Frame S 128 16384 (linear emb high5) (linear emb low5) p) :
    ∃ M : ℕ, Witness S M ∧
      (S.U.natDegree ≤ 16384 ∨ 32768 ≤ S.U.natDegree ∨ 128 * S.e.natDegree + 32768 ≤ S.U.natDegree ∨
       (S.U.natDegree ≤ 21119 ∧ 1408 * M ≤ 10373120 + 183 * S.U.natDegree) ∨
       (21120 ≤ S.U.natDegree ∧ 100 * M ≤ 245000 + 37 * S.U.natDegree) ∨
       (S.U.natDegree = 128 * S.e.natDegree + 16384 ∧ M ≤ S.U.natDegree - 15360) ∨
       (S.U.natDegree = 128 * S.e.natDegree + 1024 ∧ 896 * M ≤ 6291456 + 149 * S.U.natDegree)) := by
  let η := (jK).comp emb
  let A : Source L := ⟨S.e.map jK, S.J.map jK, S.U.map jK, S.ℓ⟩
  have un : A.U ≠ 0 := (Polynomial.map_ne_zero_iff (jK).injective).mpr f.un
  have cop : IsCoprime A.J A.e := f.red.map (mapRingHom jK)
  have cr : IsCoprime A.U (A.e ^ A.ℓ) := by
    change IsCoprime (S.U.map jK) ((S.e.map jK) ^ S.ℓ)
    rw [← Polynomial.map_pow]; exact f.redU.map (mapRingHom jK)
  let pL := p.map jK
  have raw : Frame A 128 16384 (linear η high5) (linear η low5) pL := by
    refine ⟨f.len, f.pow, (Polynomial.map_ne_zero_iff (jK).injective).mpr f.jn,
      (Polynomial.map_ne_zero_iff (jK).injective).mpr f.en, un, cop, cr, add_linear _ _, add_linear _ _,
      ?_, ?_, ?_, ?_⟩
    · change S.J.map jK = _; rw [f.ej, Polynomial.map_add, Polynomial.map_mul, uA3D]
    · change S.U.map jK = _; rw [f.eu, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow, uA3D]
    · change (S.J.map jK).natDegree = (S.e.map jK).natDegree + 16384; rw [natDegree_map, natDegree_map, f.jd]
    · change (S.U.map jK).natDegree = max (128 * (S.e.map jK).natDegree + 128 / 2) (128 * pL.natDegree)
      rw [natDegree_map, natDegree_map, natDegree_map, f.top]
  let R := A.U.roots.toFinset.filter (fun x => A.J.eval x = 0)
  have rt : ujy.Joint A R := by
    intro x hx
    obtain ⟨u, v⟩ := Finset.mem_filter.mp hx
    have hu : A.U.eval x = 0 := (mem_roots un).mp (Multiset.mem_toFinset.mp u)
    refine ⟨v, hu, ?_⟩
    intro ne; obtain ⟨b, c, eq⟩ := cop
    have hh := congrArg (Polynomial.eval x) eq
    simp [eval_add, eval_mul, v, ne] at hh
  have nd : A.U.natDegree = S.U.natDegree := natDegree_map jK
  have ne : A.e.natDegree = S.e.natDegree := natDegree_map jK
  have np : pL.natDegree = p.natDegree := natDegree_map jK
  have top := raw.top
  have hd : (linear η high5).natDegree = 16384 := udv η high5 14 uhw.1 uhw.2
  have hdl : (linear η low5).natDegree = 64 := udv η low5 6 unQ.1 unQ.2
  have copP : IsCoprime pL A.e := by
    obtain ⟨u, v, eq⟩ := cop
    refine ⟨u, v + u * linear η high5, ?_⟩
    rw [raw.ej] at eq; linear_combination eq
  refine ⟨R.card, ?_, ?_⟩
  · let Q := ∏ a ∈ R, (Polynomial.X - C a)
    have qn : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => X_sub_C_ne_zero _
    have qd : Q.natDegree = R.card := natDegree_finsetProd_X_sub_C_eq_card R (fun a => a)
    refine ⟨1, by decide, Q, qn, by clear * - qd; omega, ?_⟩
    intro x hx hu
    have mem : x ∈ R := Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots un).mpr hu), hx⟩
    apply (rootMultiplicity_pos qn).mpr
    exact dvd_iff_isRoot.mp (Finset.dvd_prod_of_mem (fun a => Polynomial.X - C a) mem)
  · by_cases out : S.U.natDegree ≤ 16384 ∨ 32768 ≤ S.U.natDegree ∨ 128 * S.e.natDegree + 32768 ≤ S.U.natDegree
    · rcases out with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    push_neg at out
    have hlo : 16384 < A.U.natDegree := by omega
    have hhi : A.U.natDegree < 32768 := by omega
    have hgap : A.U.natDegree < 128 * A.e.natDegree + 32768 := by omega
    let c := A.U.natDegree / 128
    have hc : 128 ≤ c ∧ c ≤ 255 := by unfold c; omega
    have finish_env (h1 : A.U.natDegree ≤ 21119 → 1408 * R.card ≤ 10373120 + 183 * A.U.natDegree)
        (h2 : 21120 ≤ A.U.natDegree → 100 * R.card ≤ 245000 + 37 * A.U.natDegree) :
        S.U.natDegree ≤ 16384 ∨ 32768 ≤ S.U.natDegree ∨ 128 * S.e.natDegree + 32768 ≤ S.U.natDegree ∨
        (S.U.natDegree ≤ 21119 ∧ 1408 * R.card ≤ 10373120 + 183 * S.U.natDegree) ∨
        (21120 ≤ S.U.natDegree ∧ 100 * R.card ≤ 245000 + 37 * S.U.natDegree) ∨
        (S.U.natDegree = 128 * S.e.natDegree + 16384 ∧ R.card ≤ S.U.natDegree - 15360) ∨
        (S.U.natDegree = 128 * S.e.natDegree + 1024 ∧ 896 * R.card ≤ 6291456 + 149 * S.U.natDegree) := by
      by_cases h21 : A.U.natDegree ≤ 21119
      · right; right; right; left; exact ⟨by omega, by have := h1 h21; omega⟩
      · right; right; right; right; left; exact ⟨by omega, by have := h2 (by omega); omega⟩
    have finish_3x3 (ind : uvA.Independent128 A.e (A.e * linear η high5 + pL) (linear η low5)) := by
      have r := uvA.uBCD75_128 raw rt hd ind
      exact finish_env (by omega) (by omega)
    by_cases ple : pL.natDegree ≤ A.e.natDegree
    · exact finish_3x3 (umz.uAz7_128 η raw.en (by omega) (by omega) (by omega) (by omega))
    let s := pL.natDegree - A.e.natDegree
    have hs : 1 ≤ s ∧ s ≤ 255 ∧ pL.natDegree = A.e.natDegree + s ∧ A.U.natDegree = 128 * A.e.natDegree + 128 * s := by
      unfold s; omega
    by_cases hs32 : s < 32
    · by_cases h4 : s = 4
      · exact finish_3x3 (umz.uAuI_128 η raw.en (by omega) (by omega))
      by_cases h8 : s = 8
      · rcases umz.uDPm_128 η raw.en copP (by omega) (by omega) with a | a
        · exact finish_3x3 a
        · have r := uvA.uBCA75_128 raw rt hd (by omega) a
          right; right; right; right; right; right; exact ⟨by omega, by omega⟩
      by_cases h16 : s = 16
      · obtain ⟨u, v⟩ := axes_128 raw hd s c hs.2.2.1 (by omega) (by unfold c; omega)
        have hcnt : (2 * c + 7 * 0 + 2047 + 1) * 19 < (2 + 1) * (7 + 1) * (2047 + 1) := by clear * - hc; omega
        have cut := rect128 u v 2 7 2047 19 ((34815 + 7 * A.U.natDegree) / 19) 3 1
          rfl (by omega) ⟨0, by decide⟩ (by decide) (by decide) (by rw [raw.len]; decide) (by clear * - hlo hhi hs; omega) hcnt
        have rc := ujy.cut_card cut rt
        exact finish_env (by omega) (by omega)
      · exact finish_3x3 (umz.uAz7_128 η raw.en (by omega) (by omega) (by omega) (by omega))
    -- s >= 32
    by_cases h16 : ¬ 16 ∣ s
    · exact finish_3x3 (umz.uAz7_hi_128 η raw.en hs.2.2.1 (by omega) h16)
    push Not at h16
    obtain ⟨k0, hk0⟩ := h16
    by_cases hodd : Odd k0
    · obtain ⟨u, v⟩ := axes_128 raw hd s c hs.2.2.1 (by omega) (by unfold c; omega)
      have hcnt : (2 * c + 7 * 0 + 2047 + 1) * 19 < (2 + 1) * (7 + 1) * (2047 + 1) := by clear * - hc; omega
      have cut := rect128 u v 2 7 2047 19 ((34815 + 7 * A.U.natDegree) / 19) 3 k0
        rfl (by omega) hodd (by decide) (by decide) (by rw [raw.len]; decide) (by clear * - hlo hhi hs; omega) hcnt
      have rc := ujy.cut_card cut rt
      exact finish_env (by omega) (by omega)
    by_cases hm4 : k0 % 4 = 2
    · obtain ⟨u, v⟩ := axes_128 raw hd s c hs.2.2.1 (by omega) (by unfold c; omega)
      have hcnt : (2 * c + 2 * 0 + 4095 + 1) * 8 < (2 + 1) * (2 + 1) * (4095 + 1) := by clear * - hc; omega
      have cut := rect128 u v 2 2 4095 8 ((36863 + 2 * A.U.natDegree) / 8) 2 (k0 / 2)
        rfl (by omega) ⟨k0 / 4, by omega⟩ (by decide) (by decide) (by rw [raw.len]; decide) (by clear * - hlo hhi hs; omega) hcnt
      have rc := ujy.cut_card cut rt
      exact finish_env (by omega) (by omega)
    -- Remaining: 4 ∣ k0, i.e., s ∈ {64, 128, 192}!
    have hcase3 : s = 64 ∨ s = 128 ∨ s = 192 := by
      have : k0 % 2 = 0 := by
        by_contra h; exact hodd ⟨k0 / 2, by omega⟩
      omega
    rcases hcase3 with hs64 | hs128 | hs192
    · -- Case s = 64 (y = 4*z + 8192)
      let L5 := linear η low5
      have hL5d : L5.natDegree = 64 := hdl
      have l5n : L5 ≠ 0 := by intro hz; rw [hz, natDegree_zero] at hL5d; omega
      let α := pL.leadingCoeff / (L5.leadingCoeff * A.e.leadingCoeff)
      let p1 := pL - C α * L5 * A.e
      have hp : pL = C α * L5 * A.e + p1 := by unfold p1; ring
      have dp1_lt : p1.natDegree < A.e.natDegree + 64 := by
        have dmul : (C α * L5 * A.e).natDegree ≤ A.e.natDegree + 64 :=
          natDegree_mul_le.trans ((Nat.add_le_add (natDegree_C_mul_le _ _) le_rfl).trans (by omega))
        have dle : p1.natDegree ≤ A.e.natDegree + 64 := (natDegree_sub_le _ _).trans (max_le (by omega) dmul)
        apply lt_of_le_of_ne dle
        intro heq
        have hc0 : p1.coeff (A.e.natDegree + 64) = 0 := by
          unfold p1
          rw [coeff_sub, mul_assoc, coeff_C_mul, show A.e.natDegree + 64 = pL.natDegree by omega,
            coeff_natDegree, show pL.natDegree = (L5 * A.e).natDegree by rw [natDegree_mul l5n raw.en]; omega,
            coeff_natDegree, leadingCoeff_mul]
          unfold α
          rw [div_mul_cancel₀ _ (mul_ne_zero (leadingCoeff_ne_zero.mpr l5n) (leadingCoeff_ne_zero.mpr raw.en)), sub_self]
        rw [← heq, coeff_natDegree, leadingCoeff_eq_zero] at hc0
        rw [hc0, natDegree_zero] at heq; omega
      by_cases hp1_lo : p1.natDegree ≤ A.e.natDegree + 48
      · let h' := linear η high5 + C α * L5
        have hh' : AddPoly h' := add_poly_add raw.high (add_poly_scale α raw.low)
        have ej' : A.J = A.e * h' + p1 := by
          rw [raw.ej, hp]; unfold h'; ring
        have dh' : h'.natDegree = 16384 := by
          have l : (C α * L5).natDegree ≤ 64 := (natDegree_C_mul_le _ _).trans hL5d.le
          unfold h'; exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans hd
        have h'n : h' ≠ 0 := by intro hz; rw [hz, natDegree_zero] at dh'; omega
        let c' := c - 16
        obtain ⟨a0, b0⟩ := u4e_shift raw hh' ej' c' (by unfold c' c; omega)
        obtain ⟨_, v⟩ := axes_128 raw hd s c hs.2.2.1 (by omega) (by unfold c; omega)
        let u' : Axis A 1 0 c' 0 16384 := ⟨⟨1, one_ne_zero, natDegree_one, a0⟩, ⟨h', h'n, dh', b0⟩⟩
        have inj (m k : ℕ) (hk : k < 8192) :
            Function.Injective (fun z : Fin (m + 1) × Fin 2 × Fin 1 × Fin (k + 1) =>
              z.1.val * 16384 + z.2.1.val * 8192 + z.2.2.1.val * 0 + z.2.2.2.val) := by
          rintro ⟨i, l, w, x⟩ ⟨i', l', w', x'⟩ eq
          dsimp only at eq
          have hi := i.isLt; have hi' := i'.isLt; have hl := l.isLt; have hl' := l'.isLt
          have hw := w.isLt; have hw' := w'.isLt; have hx := x.isLt; have hx' := x'.isLt
          ext <;> dsimp only <;> omega
        by_cases h21 : A.U.natDegree ≤ 21119
        · have cut : Cut A ((5 * 16384 + A.U.natDegree + 55 * c') / 11) :=
            grid u' v (flat A) 5 1 0 (55 * c') 11 _ (by decide) (by rw [raw.len]; decide)
              (by simpa [hs64] using inj 5 (55 * c') (by unfold c' c; omega))
              (by omega) (by unfold c' c; omega)
          have rc := ujy.cut_card cut rt
          exact finish_env (by unfold c' c at rc; omega) (by omega)
        by_cases h31 : A.U.natDegree ≤ 31231
        · have cut : Cut A ((4 * 16384 + A.U.natDegree + 36 * c') / 9) :=
            grid u' v (flat A) 4 1 0 (36 * c') 9 _ (by decide) (by rw [raw.len]; decide)
              (by simpa [hs64] using inj 4 (36 * c') (by unfold c' c; omega))
              (by omega) (by unfold c' c; omega)
          have rc := ujy.cut_card cut rt
          exact finish_env (by omega) (by unfold c' c at rc; omega)
        · have cut : Cut A ((3 * 16384 + A.U.natDegree + 21 * c') / 7) :=
            grid u' v (flat A) 3 1 0 (21 * c') 7 _ (by decide) (by rw [raw.len]; decide)
              (by simpa [hs64] using inj 3 (21 * c') (by unfold c' c; omega))
              (by omega) (by unfold c' c; omega)
          have rc := ujy.cut_card cut rt
          exact finish_env (by omega) (by unfold c' c at rc; omega)
      · -- 49 <= p1 - e <= 63: use uAz7_64_128!
        let s1 := p1.natDegree - A.e.natDegree
        have hs1 : p1.natDegree = A.e.natDegree + s1 ∧ 48 < s1 ∧ s1 < 64 ∧ ¬ 16 ∣ s1 := by
          unfold s1; refine ⟨by omega, by omega, by omega, ?_⟩; rintro ⟨t, ht⟩; omega
        exact finish_3x3 (umz.uAz7_64_128 η α raw.en hp hs1.1 (by omega) hs1.2.2.1 hs1.2.2.2)
    · -- Case s = 128 (y = 4*z + 16384)
      have hepos : 0 < A.e.natDegree := by omega
      let T5 := linear η umz.coc32
      have hT5 := coc32_deg η
      have hT5d : T5.natDegree = 128 := hT5.1
      have hT5n : T5 ≠ 0 := by intro hz; rw [hz, natDegree_zero] at hT5d; omega
      let α := pL.leadingCoeff / A.e.leadingCoeff
      let Q := pL - C α * T5 * A.e
      have hpQ : pL = C α * T5 * A.e + Q := by unfold Q; ring
      have dQ_lt : Q.natDegree < A.e.natDegree + 128 := by
        have dmul : (C α * T5 * A.e).natDegree ≤ A.e.natDegree + 128 :=
          natDegree_mul_le.trans ((Nat.add_le_add (natDegree_C_mul_le _ _) le_rfl).trans (by omega))
        have dle : Q.natDegree ≤ A.e.natDegree + 128 := (natDegree_sub_le _ _).trans (max_le (by omega) dmul)
        apply lt_of_le_of_ne dle
        intro heq
        have hc0 : Q.coeff (A.e.natDegree + 128) = 0 := by
          unfold Q
          rw [coeff_sub, mul_assoc, coeff_C_mul, show A.e.natDegree + 128 = pL.natDegree by omega,
            coeff_natDegree, show pL.natDegree = (T5 * A.e).natDegree by rw [natDegree_mul hT5n raw.en]; omega,
            coeff_natDegree, leadingCoeff_mul, hT5.2, one_mul]
          unfold α
          rw [div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr raw.en), sub_self]
        rw [← heq, coeff_natDegree, leadingCoeff_eq_zero] at hc0
        rw [hc0, natDegree_zero] at heq; omega
      -- Subcase 9a: Q.natDegree <= A.e.natDegree + 8 -> direct vanishing polynomial G!
      by_cases hQ8 : Q.natDegree ≤ A.e.natDegree + 8
      · let G := A.U + C (α ^ 128) * A.e ^ 127 * A.J
        have hGn : G ≠ 0 := by
          intro hGz
          have hdvd : A.e ∣ A.U := by
            refine ⟨C (α ^ 128) * A.e ^ 126 * A.J, ?_⟩
            have h0 : A.U = -(C (α ^ 128) * A.e ^ 127 * A.J) := eq_neg_of_add_eq_zero_left hGz
            rw [h0, CharTwo.neg_eq]; ring
          have hdvd2 : A.e ∣ A.e ^ A.ℓ := dvd_pow_self A.e (by rw [raw.len]; decide)
          have hu := cr.isUnit_of_dvd' hdvd hdvd2
          have := natDegree_eq_zero_of_isUnit hu; omega
        have hGev : ∀ x ∈ R, G.eval x = 0 := by
          intro x hx; have := rt x hx
          unfold G; simp [eval_add, eval_mul, this.1, this.2.1]
        have hGdeg : G.natDegree ≤ A.U.natDegree - 15360 := by
          have hsp := high5_split_32 η
          have hBdeg : (linear η high5 - T5 ^ 128).natDegree ≤ 64 := by
            rw [hsp]
            have d1 : (linear η umz.coV32).natDegree ≤ 16 := ujC η umz.coV32 4 (by decide)
            have d2 : (C (η umz.coa32) * linear η low5).natDegree ≤ 64 := (natDegree_C_mul_le _ _).trans hdl.le
            have d3 : (C (η umz.cob32) * linear η umz.coT32).natDegree ≤ 32 :=
              (natDegree_C_mul_le _ _).trans (ujC η umz.coT32 5 (by decide))
            exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (by omega) d2)) (by omega))
          have hGeq : G = (linear η low5 + C (α ^ 128) * (linear η high5 - T5 ^ 128) +
              C (α ^ 128 * α) * T5) * A.e ^ 128 + Q ^ 128 + C (α ^ 128) * A.e ^ 127 * Q := by
            unfold G
            rw [raw.eu, raw.len, raw.ej, hpQ]
            have hpow : (C α * T5 * A.e + Q) ^ 128 = C (α ^ 128) * T5 ^ 128 * A.e ^ 128 + Q ^ 128 := by
              rw [show (128 : ℕ) = 2 ^ 7 by decide, add_pow_char_pow _ _ 2, mul_pow, mul_pow, ← map_pow]
            rw [hpow, map_mul]
            have hsub : linear η high5 = (linear η high5 - T5 ^ 128) + T5 ^ 128 := by ring
            rw [hsub]
            have h2 : (2 : L[X]) = 0 := CharTwo.two_eq_zero
            linear_combination C (α ^ 128) * T5 ^ 128 * A.e ^ 128 * h2
          rw [hGeq]
          have t1 : ((linear η low5 + C (α ^ 128) * (linear η high5 - T5 ^ 128) +
              C (α ^ 128 * α) * T5) * A.e ^ 128).natDegree ≤ 128 * A.e.natDegree + 1024 := by
            have d0 : (linear η low5 + C (α ^ 128) * (linear η high5 - T5 ^ 128) +
                C (α ^ 128 * α) * T5).natDegree ≤ 128 :=
              (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
                (max_le (by omega) ((natDegree_C_mul_le _ _).trans (by omega))))
                ((natDegree_C_mul_le _ _).trans (by omega)))
            exact natDegree_mul_le.trans (by rw [natDegree_pow]; omega)
          have t2 : (Q ^ 128).natDegree ≤ 128 * A.e.natDegree + 1024 := by rw [natDegree_pow]; omega
          have t3 : (C (α ^ 128) * A.e ^ 127 * Q).natDegree ≤ 128 * A.e.natDegree + 1024 :=
            natDegree_mul_le.trans ((Nat.add_le_add ((natDegree_C_mul_le _ _).trans (by rw [natDegree_pow])) le_rfl).trans (by omega))
          exact ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le t1 t2)) t3)).trans (by omega)
        have hRle : R.card ≤ G.natDegree := by
          by_contra! hlt; exact hGn (ujy.vanish_on G R hlt hGev)
        right; right; right; right; right; left; exact ⟨by omega, by omega⟩
      -- Q.natDegree = A.e.natDegree + s' with 9 <= s' <= 127
      let s' := Q.natDegree - A.e.natDegree
      have hs' : 9 ≤ s' ∧ s' ≤ 127 ∧ Q.natDegree = A.e.natDegree + s' := by unfold s'; omega
      -- Subcase 9b: 65 <= s' <= 127 and ¬ 16 ∣ s'
      by_cases h9b : 64 < s' ∧ ¬ 16 ∣ s'
      · let p1 := pL - C α * Polynomial.X ^ 128 * A.e
        have hp1_eq : p1 = C α * (T5 - Polynomial.X ^ 128) * A.e + Q := by unfold p1; rw [hpQ]; ring
        have dp1 : p1.natDegree = A.e.natDegree + s' := by
          have l : (C α * (T5 - Polynomial.X ^ 128) * A.e).natDegree ≤ A.e.natDegree + 64 :=
            natDegree_mul_le.trans ((Nat.add_le_add ((natDegree_C_mul_le _ _).trans (coc32_sub_X128_deg η)) le_rfl).trans (by omega))
          rw [hp1_eq, natDegree_add_eq_right_of_natDegree_lt (by omega), hs'.2.2]
        have hr_eq : A.e * linear η high5 + pL = (A.e * linear η high5 + p1) + C α * Polynomial.X ^ 128 * A.e := by
          unfold p1; ring
        have ind1 := umz.uAz7_hi_128 η raw.en dp1 (by omega) h9b.2
        have ind := umz.indep128_shift α ind1
        rw [← hr_eq] at ind
        exact finish_3x3 ind
      -- Subcase 9e/9f: (33 <= s' <= 63 ∧ ¬ 16 ∣ s') ∨ (9 <= s' <= 31 ∧ ¬ 4 ∣ s')
      by_cases h9ef : (32 < s' ∧ s' < 64 ∧ ¬ 16 ∣ s') ∨ (8 < s' ∧ s' < 32 ∧ ¬ 4 ∣ s')
      · exact finish_3x3 (umz.uAz7_128_Q η α raw.en hpQ hs'.2.2 h9ef)
      -- Remaining s' ∈ {12, 16, 20, 24, 28, 32, 40, 48, 56, 64, 80, 96, 112} (ALL 4 ∣ s'!)
      -- Build g := C (α ^ 128) * (linear η high5 * A.e ^ 128) + A.U
      let g := C (α ^ 128) * (linear η high5 * A.e ^ 128) + A.U
      have hg_deg : g.natDegree = 128 * A.e.natDegree + 128 * s' := by
        have hsp := high5_split_32 η
        have hBdeg : (linear η high5 - T5 ^ 128).natDegree ≤ 64 := by
          rw [hsp]
          have d1 : (linear η umz.coV32).natDegree ≤ 16 := ujC η umz.coV32 4 (by decide)
          have d2 : (C (η umz.coa32) * linear η low5).natDegree ≤ 64 := (natDegree_C_mul_le _ _).trans hdl.le
          have d3 : (C (η umz.cob32) * linear η umz.coT32).natDegree ≤ 32 :=
            (natDegree_C_mul_le _ _).trans (ujC η umz.coT32 5 (by decide))
          exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (by omega) d2)) (by omega))
        have hgeq : g = (C (α ^ 128) * (linear η high5 - T5 ^ 128) + linear η low5) * A.e ^ 128 + Q ^ 128 := by
          unfold g; rw [raw.eu, raw.len, hpQ]
          have hpow : (C α * T5 * A.e + Q) ^ 128 = C (α ^ 128) * T5 ^ 128 * A.e ^ 128 + Q ^ 128 := by
            rw [show (128 : ℕ) = 2 ^ 7 by decide, add_pow_char_pow _ _ 2, mul_pow, mul_pow, ← map_pow]
          rw [hpow]
          have hsub : linear η high5 = (linear η high5 - T5 ^ 128) + T5 ^ 128 := by ring
          rw [hsub]
          have h2 : (2 : L[X]) = 0 := CharTwo.two_eq_zero
          linear_combination C (α ^ 128) * T5 ^ 128 * A.e ^ 128 * h2
        rw [hgeq]
        have l1 : ((C (α ^ 128) * (linear η high5 - T5 ^ 128) + linear η low5) * A.e ^ 128).natDegree ≤
            128 * A.e.natDegree + 64 := by
          have ha0 : (C (α ^ 128) * (linear η high5 - T5 ^ 128) + linear η low5).natDegree ≤ 64 :=
            (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans hBdeg) hdl.le)
          exact natDegree_mul_le.trans (by rw [natDegree_pow]; omega)
        have l2 : (Q ^ 128).natDegree = 128 * A.e.natDegree + 128 * s' := by rw [natDegree_pow, hs'.2.2]; omega
        rw [natDegree_add_eq_right_of_natDegree_lt (by omega), l2]
      have hgn : g ≠ 0 := by intro hz; rw [hz, natDegree_zero] at hg_deg; omega
      obtain ⟨p1_c, ph_c⟩ := raw.u4e hd (by decide) c (by unfold c; omega)
      obtain ⟨_, _, pu_c, pv_c⟩ := raw.pack le_rfl
      rw [raw.len] at pu_c pv_c
      have pg0 : Packed A 1 128 c (A.e ^ 128) := by
        simpa only [one_mul, mul_zero, add_zero, zero_add] using p1_c.mul pv_c
      have pg1 : Packed A 1 128 c g := by
        apply Packed.add
        · apply Packed.scale
          simpa only [mul_zero, add_zero, zero_add] using ph_c.mul pv_c
        · simpa only [one_mul, mul_zero, add_zero, zero_add] using p1_c.mul pu_c
      let vg : Axis A 1 128 c (128 * A.e.natDegree) (128 * s') :=
        ⟨⟨A.e ^ 128, pow_ne_zero _ raw.en, by rw [natDegree_pow], pg0⟩, ⟨g, hgn, hg_deg, pg1⟩⟩
      let uU : Axis A 0 128 0 (128 * A.e.natDegree) 16384 :=
        ⟨⟨A.e ^ 128, pow_ne_zero _ raw.en, by rw [natDegree_pow], pv_c⟩, ⟨A.U, raw.un, by omega, pu_c⟩⟩
      -- Subcase 9d: s' = 64 -> rect128 on u={1,h} and vg
      by_cases hs64' : s' = 64
      · obtain ⟨uh, _⟩ := axes_128 raw hd s c hs.2.2.1 (by omega) (by unfold c; omega)
        have hcnt : (3 * c + 1 * c + 8191 + 1) * 7 < (3 + 1) * (1 + 1) * (8191 + 1) := by clear * - hc; omega
        have cut := rect128 uh vg 3 1 8191 7 ((49151 + A.U.natDegree) / 7) 1 1
          rfl (by clear * - hs64'; omega) ⟨0, by decide⟩ (by decide) (by decide) (by rw [raw.len]; decide)
          (by clear * - hlo hhi hs hs128 hs64'; omega) hcnt
        have rc := ujy.cut_card cut rt
        exact finish_env (by omega) (by omega)
      -- Subcase 9c helper: finish with max(env, y - 15360)
      have h128eq : S.U.natDegree = 128 * S.e.natDegree + 16384 := by rw [← nd, ← ne, hs.2.2.2, hs128]
      have finish_s128 (hM : R.card ≤ (10373120 + 183 * A.U.natDegree) / 1408 ∨
          (21120 ≤ A.U.natDegree ∧ R.card ≤ (245000 + 37 * A.U.natDegree) / 100) ∨
          R.card ≤ A.U.natDegree - 15360) :
          S.U.natDegree ≤ 16384 ∨ 32768 ≤ S.U.natDegree ∨ 128 * S.e.natDegree + 32768 ≤ S.U.natDegree ∨
          (S.U.natDegree ≤ 21119 ∧ 1408 * R.card ≤ 10373120 + 183 * S.U.natDegree) ∨
          (21120 ≤ S.U.natDegree ∧ 100 * R.card ≤ 245000 + 37 * S.U.natDegree) ∨
          (S.U.natDegree = 128 * S.e.natDegree + 16384 ∧ R.card ≤ S.U.natDegree - 15360) ∨
          (S.U.natDegree = 128 * S.e.natDegree + 1024 ∧ 896 * R.card ≤ 6291456 + 149 * S.U.natDegree) := by
        rcases hM with h1 | ⟨h2a, h2b⟩ | h3
        · exact finish_env (by clear * - h1; omega) (by clear * - h1 hlo hhi; omega)
        · right; right; right; right; left; exact ⟨by rw [← nd]; exact h2a, by rw [← nd]; clear * - h2b; omega⟩
        · right; right; right; right; right; left; exact ⟨h128eq, by rw [← nd]; exact h3⟩
      -- Subcase 9c: 32 ∣ s' (32, 96)
      by_cases h32' : 32 ∣ s'
      · obtain ⟨q32, hq32⟩ := h32'
        have hqodd : Odd q32 := ⟨q32 / 2, by clear * - hq32 hs' hs64'; omega⟩
        have hs'le : s' ≤ 96 := by clear * - hq32 hs'; omega
        have hcnt : (4 * 0 + 2 * c + 4095 + 1) * 13 < (4 + 1) * (2 + 1) * (4095 + 1) := by clear * - hc; omega
        have cut := rect128 uU vg 4 2 4095 13 ((4 * A.U.natDegree + 2 * (A.U.natDegree - 16384 + 128 * s') + 4095) / 13) 2 q32
          rfl (by clear * - hq32; omega) hqodd (by decide) (by decide) (by rw [raw.len]; decide)
          (by clear * - hlo hhi hs hs128 hs'; omega) hcnt
        have rc := ujy.cut_card cut rt
        apply finish_s128
        by_cases h21 : A.U.natDegree ≤ 21119
        · left; clear * - rc hlo h21 hs'le; omega
        · by_cases h28 : A.U.natDegree ≤ 28269
          · right; left; exact ⟨by clear * - h21; omega, by clear * - rc h21 h28 hs'le; omega⟩
          · right; right; clear * - rc h28 hhi hs'le; omega
      -- Subcase 9c: 16 ∣ s' (16, 48, 80, 112)
      by_cases h16' : 16 ∣ s'
      · obtain ⟨q16, hq16⟩ := h16'
        have hqodd : Odd q16 := by
          by_contra ho
          have h2 : q16 % 2 = 0 := by by_contra h; exact ho ⟨q16 / 2, by omega⟩
          exact h32' ⟨q16 / 2, by clear * - hq16 h2; omega⟩
        have hs'le : s' ≤ 112 := by clear * - hq16 hs'; omega
        have hcnt : (9 * 0 + 2 * c + 2047 + 1) * 24 < (9 + 1) * (2 + 1) * (2047 + 1) := by clear * - hc; omega
        have cut := rect128 uU vg 9 2 2047 24 ((9 * A.U.natDegree + 2 * (A.U.natDegree - 16384 + 128 * s') + 2047) / 24) 3 q16
          rfl (by clear * - hq16; omega) hqodd (by decide) (by decide) (by rw [raw.len]; decide)
          (by clear * - hlo hhi hs hs128 hs'; omega) hcnt
        have rc := ujy.cut_card cut rt
        apply finish_s128
        by_cases h21 : A.U.natDegree ≤ 21119
        · left; clear * - rc hlo h21 hs'le; omega
        · by_cases h28 : A.U.natDegree ≤ 28269
          · right; left; exact ⟨by clear * - h21; omega, by clear * - rc h21 h28 hs'le; omega⟩
          · right; right; clear * - rc h28 hhi hs'le; omega
      -- Subcase 9c: 8 ∣ s' (24, 40, 56; note s' < 64 because >64 & ¬16∣s' was handled by h9b!)
      by_cases h8' : 8 ∣ s'
      · obtain ⟨q8, hq8⟩ := h8'
        have hs'64 : s' < 64 := by by_contra hge; exact h9b ⟨by omega, h16'⟩
        have hqodd : Odd q8 := by
          by_contra ho
          have h2 : q8 % 2 = 0 := by by_contra h; exact ho ⟨q8 / 2, by clear * - h; omega⟩
          exact h16' ⟨q8 / 2, by clear * - hq8 h2; omega⟩
        have hs'le : s' ≤ 56 := by clear * - hq8 hs'64; omega
        have hcnt : (27 * 0 + 3 * c + 1023 + 1) * 64 < (27 + 1) * (3 + 1) * (1023 + 1) := by clear * - hc; omega
        have cut := rect128 uU vg 27 3 1023 64 ((27 * A.U.natDegree + 3 * (A.U.natDegree - 16384 + 128 * s') + 1023) / 64) 4 q8
          rfl (by clear * - hq8; omega) hqodd (by decide) (by decide) (by rw [raw.len]; decide)
          (by clear * - hlo hhi hs hs128 hs'; omega) hcnt
        have rc := ujy.cut_card cut rt
        apply finish_s128
        by_cases h21 : A.U.natDegree ≤ 21119
        · left; clear * - rc hlo h21 hs'le; omega
        · by_cases h28 : A.U.natDegree ≤ 28269
          · right; left; exact ⟨by clear * - h21; omega, by clear * - rc h21 h28 hs'le; omega⟩
          · right; right; clear * - rc h28 hhi hs'le; omega
      -- Remaining: s' ∈ {12, 20, 28} (4 ∣ s', ¬ 8 ∣ s', s' < 32)! Use h' = h + C α * T5, c' = c - 96!
      have hs'32 : s' < 32 ∧ 4 ∣ s' := by
        have hlt64 : s' < 64 := by by_contra hge; exact h9b ⟨by omega, h16'⟩
        have hlt32 : s' < 32 := by by_contra hge; exact h9ef (.inl ⟨by omega, hlt64, h16'⟩)
        have h4 : 4 ∣ s' := by by_contra hn4; exact h9ef (.inr ⟨by omega, hlt32, hn4⟩)
        exact ⟨hlt32, h4⟩
      obtain ⟨q4, hq4⟩ := hs'32.2
      have hs'le : s' ≤ 28 := by clear * - hq4 hs'32; omega
      have hqodd : Odd q4 := by
        by_contra ho
        have h2 : q4 % 2 = 0 := by by_contra h; exact ho ⟨q4 / 2, by clear * - h; omega⟩
        exact h8' ⟨q4 / 2, by clear * - hq4 h2; omega⟩
      let h' := linear η high5 + C α * T5
      have hh' : AddPoly h' := add_poly_add raw.high (add_poly_scale α (add_linear _ _))
      have ej' : A.J = A.e * h' + Q := by rw [raw.ej, hpQ]; unfold h'; ring
      let c' := c - 96
      have hc' : c' ≤ 159 := by unfold c'; omega
      obtain ⟨p1', ph'⟩ := u4e_shift raw hh' ej' c' (by unfold c' c; omega)
      let g' := C (α ^ 128) * (h' * A.e ^ 128) + A.U
      have hg'_deg : g'.natDegree = 128 * A.e.natDegree + 128 * s' := by
        have hge : g' = g + C (α ^ 128 * α) * T5 * A.e ^ 128 := by
          unfold g' g h'; rw [map_mul]; ring
        have l2 : (C (α ^ 128 * α) * T5 * A.e ^ 128).natDegree ≤ 128 * A.e.natDegree + 128 :=
          natDegree_mul_le.trans ((Nat.add_le_add ((natDegree_C_mul_le _ _).trans hT5.1.le) (by rw [natDegree_pow])).trans (by omega))
        rw [hge, natDegree_add_eq_left_of_natDegree_lt (by omega), hg_deg]
      have hg'n : g' ≠ 0 := by intro hz; rw [hz, natDegree_zero] at hg'_deg; omega
      have pg0' : Packed A 1 128 c' (A.e ^ 128) := by
        simpa only [one_mul, mul_zero, add_zero, zero_add] using p1'.mul pv_c
      have pg1' : Packed A 1 128 c' g' := by
        apply Packed.add
        · apply Packed.scale; simpa only [mul_zero, add_zero, zero_add] using ph'.mul pv_c
        · simpa only [one_mul, mul_zero, add_zero, zero_add] using p1'.mul pu_c
      let vg' : Axis A 1 128 c' (128 * A.e.natDegree) (128 * s') :=
        ⟨⟨A.e ^ 128, pow_ne_zero _ raw.en, by rw [natDegree_pow], pg0'⟩, ⟨g', hg'n, hg'_deg, pg1'⟩⟩
      have hcnt : (25 * 0 + 5 * c' + 511 + 1) * 61 < (25 + 1) * (5 + 1) * (511 + 1) := by clear * - hc'; omega
      have cut := rect128 uU vg' 25 5 511 61 ((25 * A.U.natDegree + 5 * (A.U.natDegree - 16384 + 128 * s') + 511) / 61) 5 q4
        rfl (by clear * - hq4; omega) hqodd (by decide) (by decide) (by rw [raw.len]; decide)
        (by clear * - hlo hhi hs hs128 hs'32 hs'; omega) hcnt
      have rc := ujy.cut_card cut rt
      apply finish_s128
      by_cases h21 : A.U.natDegree ≤ 21119
      · left; clear * - rc hlo h21 hs'le; omega
      · by_cases h28 : A.U.natDegree ≤ 28269
        · right; left; exact ⟨by clear * - h21; omega, by clear * - rc h21 h28 hs'le; omega⟩
        · right; right; clear * - rc h28 hhi hs'le; omega
    · -- Case s = 192 (y = 4*z + 24576 >= 24576)
      obtain ⟨u, v⟩ := axes_128 raw hd s c hs.2.2.1 (by omega) (by unfold c; omega)
      by_cases h29 : A.U.natDegree ≤ 29183
      · have hc227 : c ≤ 227 := by unfold c; omega
        have hcnt : (4 * c + 1 * 0 + 8191 + 1) * 9 < (4 + 1) * (1 + 1) * (8191 + 1) := by clear * - hc227; omega
        have cut := rect128 u v 4 1 8191 9 ((73727 + A.U.natDegree) / 9) 1 3
          rfl (by clear * - hs192; omega) ⟨1, by decide⟩ (by decide) (by decide) (by rw [raw.len]; decide)
          (by clear * - hlo hhi hs hs192; omega) hcnt
        have rc := ujy.cut_card cut rt
        exact finish_env (by clear * - rc hlo hhi h29 hs hs192; omega) (by clear * - rc hlo hhi h29 hs hs192; omega)
      · have hcnt : (3 * c + 1 * 0 + 8191 + 1) * 7 < (3 + 1) * (1 + 1) * (8191 + 1) := by clear * - hc; omega
        have cut := rect128 u v 3 1 8191 7 ((57343 + A.U.natDegree) / 7) 1 3
          rfl (by clear * - hs192; omega) ⟨1, by decide⟩ (by decide) (by decide) (by rw [raw.len]; decide)
          (by clear * - hlo hhi hs hs192; omega) hcnt
        have rc := ujy.cut_card cut rt
        exact finish_env (by clear * - rc hlo hhi h29 hs hs192; omega) (by clear * - rc hlo hhi h29 hs hs192; omega)


-- === 64.76 Director Overlay: 3x4 H=64 and H=32 transfer theorems ===
theorem Frame.uBPV76_64 {S : Source K} {p : K[X]}
    (f : Frame S 256 8192 (linear emb high6) (linear emb low6) p) :
    ∃ M : ℕ, Witness S M ∧
    (256 * S.e.natDegree + 16384 ≤ S.U.natDegree ∨
      1408 * M ≤ 2097152 + 395 * S.U.natDegree ∨
      ((S.U.natDegree = 256 * S.e.natDegree + 4096 ∨ S.U.natDegree = 256 * S.e.natDegree + 8192) ∧
        12288 ≤ S.U.natDegree ∧ 1792 * M ≤ 6291456 + 277 * S.U.natDegree) ∨
      (16128 < S.U.natDegree ∧ S.U.natDegree = 256 * S.e.natDegree + 8192)) := by
  let A : Source L := ⟨S.e.map jK, S.J.map jK, S.U.map jK, S.ℓ⟩
  have un : A.U ≠ 0 := (Polynomial.map_ne_zero_iff (jK).injective).mpr f.un
  have cop : IsCoprime A.J A.e := f.red.map (mapRingHom jK)
  have cr : IsCoprime A.U (A.e ^ A.ℓ) := by
    change IsCoprime (S.U.map jK) ((S.e.map jK) ^ S.ℓ)
    rw [← Polynomial.map_pow]
    exact f.redU.map (mapRingHom jK)
  have raw : Frame A 256 8192 (linear ((jK).comp emb) high6) (linear ((jK).comp emb) low6) (p.map jK) := by
    refine ⟨f.len, f.pow, (Polynomial.map_ne_zero_iff (jK).injective).mpr f.jn,
      (Polynomial.map_ne_zero_iff (jK).injective).mpr f.en, un, cop, cr, add_linear _ _, add_linear _ _,
      ?_, ?_, ?_, ?_⟩
    · change S.J.map jK = _; rw [f.ej, Polynomial.map_add, Polynomial.map_mul, uA3D]
    · change S.U.map jK = _; rw [f.eu, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow, uA3D]
    · change (S.J.map jK).natDegree = (S.e.map jK).natDegree + 8192; rw [natDegree_map, natDegree_map, f.jd]
    · change (S.U.map jK).natDegree = max (256 * (S.e.map jK).natDegree + 256 / 2) (256 * (p.map jK).natDegree)
      rw [natDegree_map, natDegree_map, natDegree_map, f.top]
  let R := A.U.roots.toFinset.filter (fun x => A.J.eval x = 0)
  have rt : ujy.Joint A R := by
    intro x hx
    obtain ⟨u, v⟩ := Finset.mem_filter.mp hx
    have hu : A.U.eval x = 0 := (mem_roots un).mp (Multiset.mem_toFinset.mp u)
    refine ⟨v, hu, ?_⟩
    intro ne
    obtain ⟨b, c, eq⟩ := cop
    have hh := congrArg (Polynomial.eval x) eq
    simp [eval_add, eval_mul, v, ne] at hh
  have nd : A.U.natDegree = S.U.natDegree := natDegree_map jK
  have ne : A.e.natDegree = S.e.natDegree := natDegree_map jK
  have np : (p.map jK).natDegree = p.natDegree := natDegree_map jK
  have top := f.top
  have hd : (linear ((jK).comp emb) high6).natDegree = 8192 := udv _ high6 13 unA.1 unA.2
  have copP : IsCoprime (p.map jK) A.e := by
    obtain ⟨u, v, eq⟩ := cop
    refine ⟨u, v + u * linear ((jK).comp emb) high6, ?_⟩
    rw [raw.ej] at eq; linear_combination eq
  refine ⟨R.card, ?_, ?_⟩
  · let Q := ∏ a ∈ R, (Polynomial.X - C a)
    have qn : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => X_sub_C_ne_zero _
    have qd : Q.natDegree = R.card := natDegree_finsetProd_X_sub_C_eq_card R (fun a => a)
    refine ⟨1, by decide, Q, qn, by omega, ?_⟩
    intro x hx hu
    have mem : x ∈ R := Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots un).mpr hu), hx⟩
    apply (rootMultiplicity_pos qn).mpr
    exact dvd_iff_isRoot.mp (Finset.dvd_prod_of_mem (fun a => Polynomial.X - C a) mem)
  · by_cases h : 256 * S.e.natDegree + 16384 ≤ S.U.natDegree
    · left; exact h
    have hlt : (p.map jK).natDegree < A.e.natDegree + 64 := by omega
    have small64 : ∀ Q : L[X], Q ≠ 0 → Q.natDegree ≤ 64 →
        (∀ x : L, (A.e * linear ((jK).comp emb) high6 + p.map jK).eval x = 0 →
          (A.e ^ 256 * linear ((jK).comp emb) low6 + (p.map jK) ^ 256).eval x = 0 → Q.eval x = 0) →
        R.card ≤ 64 := by
      intro Q qn qd hQ
      have hsub : R ⊆ Q.roots.toFinset := by
        intro x hx
        have ⟨hJ, hU, _⟩ := rt x hx
        have hJ' : (A.e * linear ((jK).comp emb) high6 + p.map jK).eval x = 0 := by
          rw [mul_comm, ← raw.ej]; exact hJ
        have hU' : (A.e ^ 256 * linear ((jK).comp emb) low6 + (p.map jK) ^ 256).eval x = 0 := by
          have hl : A.ℓ = 256 := raw.len
          rw [mul_comm, ← hl, ← raw.eu]; exact hU
        exact Multiset.mem_toFinset.mpr ((mem_roots qn).mpr (hQ x hJ' hU'))
      exact ((Finset.card_le_card hsub).trans (Multiset.toFinset_card_le _)).trans ((Polynomial.card_roots' Q).trans qd)
    by_cases d8 : (p.map jK).natDegree = A.e.natDegree + 8
    · by_cases he : 0 < A.e.natDegree
      · have r := uvA.uBCD76_34 raw rt hd (umz.uAuI76_34 ((jK).comp emb) raw.en he d8)
        right; left; omega
      · have r := uvA.uBCD76_34 raw rt hd (umz.uAuI76_34_z0 (p := p.map jK) ((jK).comp emb) raw.en (by omega) (by omega))
        right; left; omega
    by_cases d16 : (p.map jK).natDegree = A.e.natDegree + 16
    · by_cases he : 0 < A.e.natDegree
      · rcases umz.uDPm76_34 ((jK).comp emb) raw.en copP he d16 with a | ⟨h12, a⟩
        · have r := uvA.uBCD76_34 raw rt hd a
          right; left; omega
        · have r := uvA.uBCA75_dyn raw rt hd a
          right; right; left; exact ⟨.inl (by omega), by omega, by omega⟩
      · rcases umz.uDPm76_34_z0 (p := p.map jK) ((jK).comp emb) raw.en (by omega) (by omega) with a | ⟨Q, qn, qd, hQ⟩
        · have r := uvA.uBCD76_34 raw rt hd a
          right; left; omega
        · have rc := small64 Q qn qd hQ
          right; left; omega
    by_cases d32 : (p.map jK).natDegree = A.e.natDegree + 32
    · by_cases he : 0 < A.e.natDegree
      · by_cases cap16 : S.U.natDegree ≤ 16128
        · rcases umz.uDih76_34 ((jK).comp emb) raw.en copP he (by omega) d32 with a | ⟨h12, a⟩
          · have r := uvA.uBCD76_34 raw rt hd a
            right; left; omega
          · have r := uvA.uBCA75_dyn raw rt hd a
            right; right; left; exact ⟨.inr (by omega), by omega, by omega⟩
        · right; right; right; exact ⟨by omega, by omega⟩
      · rcases umz.uDih76_34_z0 (p := p.map jK) ((jK).comp emb) raw.en (by omega) (by omega) with a | ⟨Q, qn, qd, hQ⟩
        · have r := uvA.uBCD76_34 raw rt hd a
          right; left; omega
        · have rc := small64 Q qn qd hQ
          right; left; omega
    have r := uvA.uBCD76_34 raw rt hd (umz.uAz7_76_34 ((jK).comp emb) raw.en hlt d8 d16 d32)
    right; left; omega

theorem Frame.uBPV76_32 {S : Source K} {p : K[X]}
    (f : Frame S 128 16384 (linear emb high5) (linear emb low5) p) :
    ∃ M : ℕ, Witness S M ∧
    (128 * S.e.natDegree + 4096 ≤ S.U.natDegree ∨
      704 * M ≤ 2097152 + 203 * S.U.natDegree ∨
      (S.U.natDegree = 128 * S.e.natDegree + 1024 ∧ (32768 < S.U.natDegree ∨ 896 * M ≤ 6291456 + 149 * S.U.natDegree)) ∨
      S.U.natDegree = 128 * S.e.natDegree + 2048 ∨
      (S.e.natDegree = 0 ∧ (S.U.natDegree = 512 ∨ S.U.natDegree = 1024))) := by
  let A : Source L := ⟨S.e.map jK, S.J.map jK, S.U.map jK, S.ℓ⟩
  have un : A.U ≠ 0 := (Polynomial.map_ne_zero_iff (jK).injective).mpr f.un
  have cop : IsCoprime A.J A.e := f.red.map (mapRingHom jK)
  have cr : IsCoprime A.U (A.e ^ A.ℓ) := by
    change IsCoprime (S.U.map jK) ((S.e.map jK) ^ S.ℓ)
    rw [← Polynomial.map_pow]
    exact f.redU.map (mapRingHom jK)
  have raw : Frame A 128 16384 (linear ((jK).comp emb) high5) (linear ((jK).comp emb) low5) (p.map jK) := by
    refine ⟨f.len, f.pow, (Polynomial.map_ne_zero_iff (jK).injective).mpr f.jn,
      (Polynomial.map_ne_zero_iff (jK).injective).mpr f.en, un, cop, cr, add_linear _ _, add_linear _ _,
      ?_, ?_, ?_, ?_⟩
    · change S.J.map jK = _; rw [f.ej, Polynomial.map_add, Polynomial.map_mul, uA3D]
    · change S.U.map jK = _; rw [f.eu, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow, uA3D]
    · change (S.J.map jK).natDegree = (S.e.map jK).natDegree + 16384; rw [natDegree_map, natDegree_map, f.jd]
    · change (S.U.map jK).natDegree = max (128 * (S.e.map jK).natDegree + 128 / 2) (128 * (p.map jK).natDegree)
      rw [natDegree_map, natDegree_map, natDegree_map, f.top]
  let R := A.U.roots.toFinset.filter (fun x => A.J.eval x = 0)
  have rt : ujy.Joint A R := by
    intro x hx
    obtain ⟨u, v⟩ := Finset.mem_filter.mp hx
    have hu : A.U.eval x = 0 := (mem_roots un).mp (Multiset.mem_toFinset.mp u)
    refine ⟨v, hu, ?_⟩
    intro ne
    obtain ⟨b, c, eq⟩ := cop
    have hh := congrArg (Polynomial.eval x) eq
    simp [eval_add, eval_mul, v, ne] at hh
  have nd : A.U.natDegree = S.U.natDegree := natDegree_map jK
  have ne : A.e.natDegree = S.e.natDegree := natDegree_map jK
  have np : (p.map jK).natDegree = p.natDegree := natDegree_map jK
  have top := f.top
  have hd : (linear ((jK).comp emb) high5).natDegree = 16384 := udv _ high5 14 uhw.1 uhw.2
  have copP : IsCoprime (p.map jK) A.e := by
    obtain ⟨u, v, eq⟩ := cop
    refine ⟨u, v + u * linear ((jK).comp emb) high5, ?_⟩
    rw [raw.ej] at eq; linear_combination eq
  refine ⟨R.card, ?_, ?_⟩
  · let Q := ∏ a ∈ R, (Polynomial.X - C a)
    have qn : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => X_sub_C_ne_zero _
    have qd : Q.natDegree = R.card := natDegree_finsetProd_X_sub_C_eq_card R (fun a => a)
    refine ⟨1, by decide, Q, qn, by omega, ?_⟩
    intro x hx hu
    have mem : x ∈ R := Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots un).mpr hu), hx⟩
    apply (rootMultiplicity_pos qn).mpr
    exact dvd_iff_isRoot.mp (Finset.dvd_prod_of_mem (fun a => Polynomial.X - C a) mem)
  · by_cases h : 128 * S.e.natDegree + 4096 ≤ S.U.natDegree
    · left; exact h
    have hlt : (p.map jK).natDegree < A.e.natDegree + 32 := by omega
    by_cases d4 : (p.map jK).natDegree = A.e.natDegree + 4
    · by_cases he : 0 < A.e.natDegree
      · have r := uvA.uBCD76_34_128 raw rt hd (umz.uAuI76_34_128 ((jK).comp emb) raw.en he d4)
        right; left; omega
      · right; right; right; right; exact ⟨by omega, .inl (by omega)⟩
    by_cases d8 : (p.map jK).natDegree = A.e.natDegree + 8
    · by_cases he : 0 < A.e.natDegree
      · rcases umz.uDPm76_34_128 ((jK).comp emb) raw.en copP he d8 with a | a
        · have r := uvA.uBCD76_34_128 raw rt hd a
          right; left; omega
        · by_cases hi32 : S.U.natDegree ≤ 32768
          · have r := uvA.uBCA75_128 raw rt hd (by omega) a
            right; right; left; exact ⟨by omega, .inr (by omega)⟩
          · right; right; left; exact ⟨by omega, .inl (by omega)⟩
      · right; right; right; right; exact ⟨by omega, .inr (by omega)⟩
    by_cases d16 : (p.map jK).natDegree = A.e.natDegree + 16
    · right; right; right; left; omega
    have r := uvA.uBCD76_34_128 raw rt hd (umz.uAz7_76_34_128 ((jK).comp emb) raw.en hlt d4 d8 d16)
    right; left; omega

end
end ProximityPrize.SubmissionBinaryLower.ucG

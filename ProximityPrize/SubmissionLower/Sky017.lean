import ProximityPrize.SubmissionLower.Sky021
import ProximityPrize.SubmissionLower.PluckerMobius
import ProximityPrize.SubmissionLower.LegacyPart170
import ProximityPrize.SubmissionLower.Sky013
import ProximityPrize.SubmissionLower.LegacyPart172
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option autoImplicit false
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisDegreeZero -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Module Atlas71.Multi Koala73.Geometry MvPolynomial
variable{k σ τ ι:Type} [Field k][Finite σ][Finite τ][Fintype ι]
variable{I:Ideal (MvPolynomial σ k)}
theorem zero_maximal(hp:I.IsPrime)(hd:dim I=0):I.IsMaximal:=by
 let S:=MvPolynomial σ k ⧸ I
 let:Module.Finite k S:=moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero hd
 let:=Algebra.IsIntegral.of_finite k S
 have hs:=(Algebra.IsIntegral.isField_iff_isField (R:=k) (S:=S)
  (algebraMap k S).injective).mp (Field.toIsField k)
 exact(Ideal.Quotient.maximal_ideal_iff_isField_quotient I).mpr hs
variable[Infinite k]
theorem zero_rank(hd:dim I=0):mixed I []=finrank k (MvPolynomial σ k ⧸ I):=by
 let:=moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero hd
 have h:=ordinary_deg I
 rw[affineDegree_eq_finrank,deg,hd] at h
 exact h
theorem zero_positive(hp:I.IsPrime)(hd:dim I=0):1≤ mixed I []:=by
 let:=moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero hd
 rw[zero_rank hd]
 exact_mod_cast (finrank_pos (R:=k) (M:=MvPolynomial σ k ⧸ I))
variable(e:(τ ⊕ ι) ≃ σ)
theorem generic_zero(hp:I.IsPrime)(hi:independent e I)(hd:dim I=Fintype.card ι):
  dim (I.map (generic e k))=0:=by
 have:=generic_dimension e hp hi
 omega
theorem generic_rank(hp:I.IsPrime)(hi:independent e I)(hd:dim I=Fintype.card ι):
  mixed I (directions k (seedPoly e k)) =
   finrank (Param k ι) (MvPolynomial τ (Param k ι) ⧸ I.map (generic e k)):=by
 let:Infinite (Param k ι):=Infinite.of_injective _ (algebraMap k (Param k ι)).injective
 have h:=generic_mixed e (l:=[]) hp hi (by simp[ProperList]) (by simp[hd])
 rw[List.append_nil,List.map_nil,zero_rank (generic_zero e hp hi hd)] at h
 exact h
theorem via_fibre{Q:Prop}(hp:I.IsPrime)(hi:independent e I)(hd:dim I=Fintype.card ι)
  (h:∀(E:Type)[Field E][Algebra k E][Algebra (Param k ι) E]
   [IsScalarTower k (Param k ι) E][Module.Finite (Param k ι) E]
   (f:MvPolynomial σ k →ₐ[k] E)(g:MvPolynomial τ (Param k ι) →ₐ[Param k ι] E),
    (∀x,x∈I↔f x=0)→(∀x,g (generic e k x)=f x) →
    Function.Surjective g →
    mixed I (directions k (seedPoly e k))=finrank (Param k ι) E→Q):Q:=by
 let D:=Param k ι
 let J:=I.map (generic e k)
 let E:=MvPolynomial τ D ⧸ J
 obtain⟨hj,hc⟩:=generic_prime e hp hi
 have h₀:=generic_zero e hp hi hd
 let:J.IsMaximal:=zero_maximal hj h₀
 let:Field E:=Ideal.Quotient.field J
 let:Module.Finite D E:=moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero h₀
 let g:MvPolynomial τ D →ₐ[D] E:=Ideal.Quotient.mkₐ D J
 let f:=(g.restrictScalars k).comp (generic e k)
 apply h E f g _ (fun _=>rfl) (Ideal.Quotient.mk_surjective)
  (generic_rank e hp hi hd)
 intro x
 have hmem:x∈I↔generic e k x∈J:=by
  exact Iff.of_eq (congrArg (fun P:Ideal _=>x∈P) hc.symm)
 exact hmem.trans Ideal.Quotient.eq_zero_iff_mem.symm
variable{E:Type} [Field E][Algebra k E][Algebra (Param k ι) E]
variable{f:MvPolynomial σ k →ₐ[k] E}{g:MvPolynomial τ (Param k ι) →ₐ[Param k ι] E}
omit [Infinite k] [Finite σ] [Finite τ] [Fintype ι] in
theorem generic_kernel(hf:∀x,x∈I↔f x=0)(hc:∀x,g (generic e k x)=f x):
  I.map (generic e k)=RingHom.ker g:=by
 apply le_antisymm
 · apply Ideal.map_le_iff_le_comap.mpr
   intro x hx
   exact(hc x).trans ((hf x).mp hx)
 · intro x hx
   obtain⟨a,b,ha,hb⟩:=generic_cover e x
   have hh:a∈I:=by
    rw[hf,←hc,ha,map_mul,show g x=0 from hx,zero_mul]
   apply(Ideal.unit_mul_mem_iff_mem _ hb).mp
   rw[mul_comm,←ha]
   exact Ideal.mem_map_of_mem _ hh
end Iris71.Height
end
end

/- IrisGeoFibre -/
section
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Atlas71.Multi Koala73.Geometry Iris71.Height
open MvPolynomial (aeval)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable{J:Ideal R}{E:Type} [Field E][Algebra Ω E]
variable{f:R →ₐ[Ω] E}
theorem coordinate_trans(hf:∀x,x∈J↔f x=0){i:Fin 5}(h:Nonconstant J i):
  Transcendental Ω (f (MvPolynomial.X i)):=by
 intro ha
 obtain⟨c,hc⟩:=closed_const ha
 apply h c
 rw[hf,map_sub,sub_eq_zero]
 exact hc.trans (f.commutes _).symm
variable[Algebra (Generic 1) E][IsScalarTower Ω (Generic 1) E]
structure Fibre(J:Ideal R) (f:R →ₐ[Ω] E):Prop where
 vanish:∀x,x∈J↔f x=0
 seed:f (MvPolynomial.X 3) =
  algebraMap (Generic 1) E (coeffMap Ω (Fin 1) (MvPolynomial.X 0))
 full:Function.Surjective (aeval (R:=Generic 1)
  ![f (MvPolynomial.X 0),f (MvPolynomial.X 1),f (MvPolynomial.X 2),f (MvPolynomial.X 4)])
 degree:lineN J=finrank (Generic 1) E
theorem via_line{Q:Prop}(hp:J.IsPrime)(hd:dim J=1)(hs:Nonconstant J 3)
  (h:∀(E:Type)[Field E][Algebra Ω E][Algebra (Generic 1) E]
   [IsScalarTower Ω (Generic 1) E][Module.Finite (Generic 1) E]
   (f:R →ₐ[Ω] E),Fibre J f→Q):Q:=by
 apply via_fibre slotsS hp (independent_slotsS hp hs) (by simpa using hd)
 intro E _ _ _ _ _ f g hf hc hg hn
 apply h E f
 rw[directions_slotsS] at hn
 refine⟨hf,?_,?_,hn⟩
 · have ht:=hc (seedPoly slotsS Ω 0)
   rw[generic_right,g.commutes] at ht
   exact ht.symm
 · have hv (i:Fin 4):=hc (MvPolynomial.X (slotsS (.inl i)))
   have hh:aeval (R:=Generic 1) ![f (MvPolynomial.X 0),f (MvPolynomial.X 1),
     f (MvPolynomial.X 2),f (MvPolynomial.X 4)]=g:=by
    ext i
    rw[MvPolynomial.aeval_X]
    have he:=hv i
    rw[generic_left] at he
    rw[he]
    fin_cases i<;>rfl
   rw[hh]
   exact hg
section Surface
variable[Algebra (Generic 2) E][IsScalarTower Ω (Generic 2) E]
structure Fibre2(J:Ideal R) (f:R →ₐ[Ω] E):Prop where
 vanish:∀x,x∈J↔f x=0
 seed:∀i,f (seedPoly slots Ω i) =
  algebraMap (Generic 2) E (coeffMap Ω (Fin 2) (MvPolynomial.X i))
 full:Function.Surjective (aeval (R:=Generic 2)
  ![f (MvPolynomial.X 0),f (MvPolynomial.X 1),f (MvPolynomial.X 2)])
 degree:surfaceN J=finrank (Generic 2) E
theorem via_surface{Q:Prop}(hp:J.IsPrime)(hd:dim J=2)(hs:seedIdeal J= ⊥)
  (h:∀(E:Type)[Field E][Algebra Ω E][Algebra (Generic 2) E]
   [IsScalarTower Ω (Generic 2) E][Module.Finite (Generic 2) E]
   (f:R →ₐ[Ω] E),Fibre2 J f→Q):Q:=by
 apply via_fibre slots hp (independent_slots hs) (by simpa using hd)
 intro E _ _ _ _ _ f g hf hc hg hn
 apply h E f
 have hl:ProperList [S,T]:=by
  intro A h
  simp at h
  rcases h with rfl|rfl<;>exact box_good ..
 rw[←mixed_perm hl (I:=J) (by simp[hd]) directions_slots_perm.symm] at hn
 refine⟨hf,?_,?_,hn⟩
 · intro i
   have ht:=hc (seedPoly slots Ω i)
   rw[generic_right,g.commutes] at ht
   exact ht.symm
 · have hv (i:Fin 3):=hc (MvPolynomial.X (slots (.inl i)))
   have hh:aeval (R:=Generic 2) ![f (MvPolynomial.X 0),f (MvPolynomial.X 1),
     f (MvPolynomial.X 2)]=g:=by
    ext i
    rw[MvPolynomial.aeval_X]
    have he:=hv i
    rw[generic_left] at he
    rw[he]
    fin_cases i<;>rfl
   rw[hh]
   exact hg
end Surface
end Iris71.Geo
end
end
section
set_option maxHeartbeats 1250000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Descent
section
open Module Submodule TensorProduct
open scoped TensorProduct

/- IrisDescentTensor -/
section
variable{k Ω L F ι:Type*} [Field k][Field Ω][Field L][Field F]
variable[Algebra k Ω][Algebra k L][Algebra Ω L][IsScalarTower k Ω L]
variable[Algebra k F][Fintype ι]
theorem agree[Normal k Ω](j:L →ₐ[k] F)(i:Ω →ₐ[k] F)(x:Ω):
  ∃y:Ω,j (algebraMap Ω L y)=i x:=by
 let a:=j.comp (IsScalarTower.toAlgHom k Ω L)
 letI:Algebra Ω F:=a.toAlgebra
 letI:IsScalarTower k Ω F:=IsScalarTower.of_algebraMap_eq fun x=>(a.commutes x).symm
 exact⟨i.restrictNormal Ω x,i.restrictNormal_commutes Ω x⟩
theorem independent[Normal k Ω](j:L →ₐ[k] F)(i:Ω →ₐ[k] F)
  {b:ι→ L}(hb:LinearIndependent Ω b)(c:ι→Ω)
  (h: ∑t,i (c t)*j (b t)=0):∀t,c t=0:=by
 choose d hd using fun t=>agree j i (c t)
 have dz: ∑t,d t•b t=0:=by
  apply j.injective
  change j (∑t,d t•b t)=j 0
  simp only[map_sum,Algebra.smul_def,map_mul,hd,map_zero,h]
 have de:=Fintype.linearIndependent_iff.mp hb d dz
 intro t
 apply i.injective
 change i (c t)=i 0
 rw[←hd,de,map_zero,map_zero,map_zero]
def descend(k Ω L:Type*)[Field k][Field Ω][Field L][Algebra k Ω]
  [Algebra k L][Algebra Ω L][IsScalarTower k Ω L]:
  (Ω ⊗[k] L) →ₐ[Ω] L:=
 Algebra.TensorProduct.lift (Algebra.ofId Ω L) (AlgHom.id k L) (fun _ _=>Commute.all _ _)
@[simp] theorem descend_tmul (c:Ω) (x:L):
  descend k Ω L (c ⊗ₜ[k] x)=c•x:=(Algebra.smul_def _ _).symm
theorem unit_sum[Normal k Ω]{b:ι→ L}(hb:LinearIndependent Ω b)
  {c:ι→Ω}(hc:¬∀t,c t=0):
  IsUnit (∑t,c t ⊗ₜ[k] b t:Ω ⊗[k] L):=by
 by_contra hn
 obtain⟨M,hM,hx⟩:=exists_max_ideal_of_mem_nonunits hn
 letI:=Ideal.Quotient.field M
 let q:=Ideal.Quotient.mkₐ k M
 let i:=q.comp (Algebra.TensorProduct.includeLeft:Ω →ₐ[k] Ω ⊗[k] L)
 let j:=q.comp (Algebra.TensorProduct.includeRight:L →ₐ[k] Ω ⊗[k] L)
 apply hc
 apply independent j i hb
 have h₀:q (∑t,c t ⊗ₜ[k] b t)=0:=Ideal.Quotient.eq_zero_iff_mem.mpr hx
 rw[map_sum] at h₀
 simp only[i,j,AlgHom.comp_apply,←map_mul,Algebra.TensorProduct.includeLeft_apply,
  Algebra.TensorProduct.includeRight_apply,Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
 exact h₀
end

/- IrisDescentRank -/
section
variable{k Ω L ι:Type*} [Field k][Field Ω][Field L]
variable[Algebra k Ω][Algebra k L][Algebra Ω L][IsScalarTower k Ω L]
variable[Fintype ι]
theorem finrank_extension(Ω:Type*)[Field Ω][Algebra k Ω]
  {U:Submodule k L}(hf:U.FG):
  finrank Ω (U.baseChange Ω)≤finrank k U:=by
 letI:Module.Finite k U:=Module.Finite.iff_fg.mpr hf
 have h:=LinearMap.finrank_le_finrank_of_surjective (U.toBaseChange_surjective Ω)
 rwa[Module.finrank_baseChange] at h
theorem product_tmul{U V:Submodule k L}{g:Ω ⊗[k] L}
  (hg:g∈U.baseChange Ω)(c:Ω){b:L}(hb:b∈V):
  g*(c ⊗ₜ[k] b)∈(U*V).baseChange Ω:=by
 let f:=LinearMap.mulRight Ω (c ⊗ₜ[k] b)
 have h:U.baseChange Ω≤((U*V).baseChange Ω).comap f:=by
  rw[baseChange_le_iff_le_comap]
  intro x hx
  change (1 ⊗ₜ[k] x)*(c ⊗ₜ[k] b)∈(U*V).baseChange Ω
  rw[Algebra.TensorProduct.tmul_mul_tmul]
  exact tmul_mem_baseChange_of_mem _ (mul_mem_mul hx hb)
 exact h hg
def paired(g:Ω ⊗[k] L)(b:ι→ L):
  ((ι→Ω)×(ι→Ω)) →ₗ[Ω] (Ω ⊗[k] L) where
 toFun w:=(∑i,w.1 i ⊗ₜ[k] b i)+g*(∑i,w.2 i ⊗ₜ[k] b i)
 map_add' x y:=by
  simp only[Prod.fst_add,Prod.snd_add,Pi.add_apply,add_tmul,Finset.sum_add_distrib,mul_add]
  exact add_add_add_comm _ _ _ _
 map_smul' c x:=by
  simp only[Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,←smul_tmul',←Finset.smul_sum,
   mul_smul_comm,RingHom.id_apply,smul_add]
theorem paired_injective[Normal k Ω]{b:ι→ L}(hb:LinearIndependent Ω b)
  {g:Ω ⊗[k] L}(hg:g≠0)(h0:descend k Ω L g=0):
  Function.Injective (paired g b):=by
 refine(injective_iff_map_eq_zero _).mpr ?_
 rintro ⟨a,c⟩ (h:(∑i,a i ⊗ₜ[k] b i)+g*(∑i,c i ⊗ₜ[k] b i)=0)
 have h':=congrArg (descend k Ω L) h
 simp only[map_add,map_sum,map_mul,h0,zero_mul,add_zero,map_zero,descend_tmul] at h'
 have ha:a=0:=funext <| Fintype.linearIndependent_iff.mp hb a h'
 subst a
 simp only[Pi.zero_apply,zero_tmul,Finset.sum_const_zero,zero_add] at h
 have hc:∀i,c i=0:=by
  by_contra hn
  obtain⟨v,hv⟩:=unit_sum (k:=k) hb hn
  apply hg
  rw[←hv] at h
  have:=congrArg (fun x=>x*(↑v⁻¹:Ω ⊗[k] L)) h
  simpa[mul_assoc] using this
 exact Prod.ext rfl (funext hc)
theorem doubled[Normal k Ω]{U V:Submodule k L}(h1:1∈U)(hf:U.FG)(ht:V.FG)
  {g:Ω ⊗[k] L}(hg:g≠0)(hu:g∈U.baseChange Ω)(h0:descend k Ω L g=0)
  {b:ι→ L}(hb:LinearIndependent Ω b)(hv:∀i,b i∈V):
  2*Fintype.card ι≤finrank k (U*V:Submodule k L):=by
 letI:Module.Finite k (U*V:Submodule k L):=Module.Finite.iff_fg.mpr (hf.mul ht)
 letI:Module.Finite Ω ((U*V).baseChange Ω):=
  Module.Finite.of_surjective _ ((U*V).toBaseChange_surjective Ω)
 have hmem:∀w,paired g b w∈(U*V).baseChange Ω:=by
  rintro ⟨a,c⟩
  apply add_mem
  · apply sum_mem
    intro i _
    exact tmul_mem_baseChange_of_mem _ (by simpa using mul_mem_mul h1 (hv i))
  · rw[Finset.mul_sum]
    exact sum_mem fun i _=>product_tmul hu _ (hv i)
 let f:=(paired g b).codRestrict ((U*V).baseChange Ω) hmem
 have hin:Function.Injective f:=fun _ _ h=>
  paired_injective hb hg h0 (congrArg Subtype.val h)
 have h:=LinearMap.finrank_le_finrank_of_injective hin
 rw[Module.finrank_prod,Module.finrank_pi,←two_mul] at h
 exact h.trans (finrank_extension Ω (hf.mul ht))
end
end

/- IrisDescentSegments -/
section
open Module Submodule
open scoped Pointwise
variable{k L:Type*} [Field k][Field L][Algebra k L]
variable{s:L}{m n:ℕ}{V:Submodule k L}
def seg(k:Type*)[Field k][Algebra k L](s:L)(m:ℕ):Submodule k L:=
 span k (Set.range fun i:Fin m=>s^i.val)
theorem seg_fg(k:Type*)[Field k][Algebra k L](s:L)(m:ℕ):(seg k s m).FG:=
 fg_span (Set.finite_range _)
theorem seg_mem(k:Type*)[Field k][Algebra k L](s:L){i m:ℕ}(h:i< m):
  s^i∈seg k s m:=subset_span ⟨⟨i,h⟩,rfl⟩
theorem seg_one(k:Type*)[Field k][Algebra k L](s:L)(hm:0< m):
  (1:L)∈seg k s m:=by simpa using seg_mem k s hm
theorem seg_monotone(h:m≤n):seg k s m≤ seg k s n:=
 span_le.mpr fun _ ⟨i,hi⟩=>hi ▸ seg_mem k s (i.isLt.trans_le h)
theorem seg_mul(s:L)(m n:ℕ):seg k s m*seg k s n≤ seg k s (m+n):=by
 unfold seg
 rw[span_mul_span,span_le]
 rintro _ ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
 change s^i.val*s^j.val∈seg k s (m+n)
 rw[←pow_add]
 exact seg_mem k s (Nat.add_lt_add i.isLt j.isLt)
theorem seg_split(s:L)(m n:ℕ):seg k s (m+n) ≤
  seg k s m⊔(span k {s^m})*seg k s n:=by
 apply span_le.mpr
 rintro _ ⟨i,rfl⟩
 by_cases hi:i.val< m
 · exact mem_sup_left (seg_mem k s hi)
 apply mem_sup_right
 apply mem_span_singleton_mul.mpr
 refine⟨s^(i.val-m),seg_mem k s (by omega),?_⟩
 rw[←pow_add,Nat.add_sub_of_le (Nat.le_of_not_gt hi)]
theorem single_rank(a:L)(hf:V.FG):
  finrank k ↥(span k {a}*V)≤finrank k V:=by
 letI:=Module.Finite.iff_fg.mpr hf
 have he:span k {a}*V=V.map (LinearMap.mulLeft k a):=by
  ext
  exact mem_span_singleton_mul
 rw[he]
 apply Submodule.finrank_map_le
theorem block_rank(s:L)(m q:ℕ)(hf:V.FG):
  finrank k ↥(V*seg k s (q*m))≤q*finrank k ↥(V*seg k s m):=by
 induction q with
 | zero=>
  have he:seg k s 0= ⊥ := eq_bot_iff.mpr <| span_le.mpr fun _ ⟨i,_⟩=>Fin.elim0 i
  rw[Nat.zero_mul,he,Submodule.mul_bot]
  simp
 | succ q ih=>
  let A:=V*seg k s (q*m)
  let B:=V*seg k s m
  let D:=span k {s^(q*m)}*B
  have hA:A.FG:=hf.mul (seg_fg _ _ _)
  have hB:B.FG:=hf.mul (seg_fg _ _ _)
  have hD:D.FG:=(fg_span_singleton _).mul hB
  letI:=Module.Finite.iff_fg.mpr hA
  letI:=Module.Finite.iff_fg.mpr hD
  have hs:V*seg k s (q*m+m)≤A⊔D:=by
   have h:V*seg k s (q*m+m)≤V*(seg k s (q*m)⊔span k {s^(q*m)}*seg k s m):=
    mul_le.mpr fun _ hx _ hy=>mul_mem_mul hx (seg_split s (q*m) m hy)
   rw[Submodule.mul_sup,mul_left_comm V (span k {s^(q*m)})] at h
   exact h
  rw[Nat.succ_mul,Nat.succ_mul]
  apply(finrank_mono hs).trans
  apply(Nat.le_add_right _ (finrank k ↥(A⊓D))).trans
  rw[finrank_sup_add_finrank_inf_eq]
  exact Nat.add_le_add ih (single_rank _ hB)
end
end Iris71.Descent
end
end

/- IrisDescentSmall -/
section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Descent
open Module Submodule TensorProduct
open scoped TensorProduct
variable{k Ω L:Type*} [Field k][Field Ω][Field L]
variable[Algebra k Ω][Algebra k L][Algebra Ω L][IsScalarTower k Ω L]
variable{s:L}{m n:ℕ}{B:Submodule k L}
def Free(Ω:Type*)[Field Ω][Algebra Ω L](s:L)(B:Submodule k L)(n:ℕ):Prop:=
 ∀q:ℕ, ∃b:(Fin n×Fin q)→ L,LinearIndependent Ω b∧ ∀i,b i∈B*seg k s q
theorem rank_gap{a t:ℕ}(h:a<2*(m*n)):
  ∃q:ℕ,(t+q)*a<2*(n*(q*m)):=by
 let q:=t*a+1
 refine⟨q,?_⟩
 rw[Nat.add_mul]
 have h1:=Nat.mul_le_mul_left q (Nat.succ_le_of_lt h)
 rw[Nat.mul_succ] at h1
 have h2:q*(2*(m*n))=2*(n*(q*m)):=by ring
 rw[h2] at h1
 have ht:t*a<q:=Nat.lt_succ_self _
 omega
theorem enlarge(hm:0< m)(t q:ℕ):
  (B^2*seg k s t)*(B*seg k s (q*m))≤B^3*seg k s ((t+q)*m):=by
 rw[mul_mul_mul_comm,←pow_succ,Nat.add_mul]
 apply mul_le.mpr
 intro x hx y hy
 have hm':t≤t*m:=by simpa using Nat.mul_le_mul_left t hm
 exact mul_mem_mul hx (seg_monotone (Nat.add_le_add_right hm' _) (seg_mul s _ _ hy))
theorem small[Normal k Ω](hs:Free Ω s B n)(h1:1∈B)(hf:B.FG)
  (hm:0< m)(hr:finrank k ↥(B^3*seg k s m)<2*(m*n)){t:ℕ}(ht:0<t)
  {g:Ω ⊗[k] L}(hu:g∈(B^2*seg k s t).baseChange Ω)(h0:descend k Ω L g=0):
  g=0:=by
 by_contra hg
 obtain⟨q,hq⟩:=rank_gap (t:=t) hr
 obtain⟨b,hb,hv⟩:=hs (q*m)
 have hU:1∈B^2*seg k s t:=by
  simpa using mul_mem_mul (show(1:L)∈B^2 by simpa using pow_mem_pow B h1 2) (seg_one k s ht)
 have hd:=doubled hU ((hf.pow 2).mul (seg_fg _ _ _)) (hf.mul (seg_fg _ _ _)) hg hu h0 hb hv
 rw[Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hd
 letI:=Module.Finite.iff_fg.mpr ((hf.pow 3).mul (seg_fg k s ((t+q)*m)))
 exact hq.not_ge (hd.trans ((finrank_mono (enlarge hm t q)).trans
  (block_rank s m (t+q) (hf.pow 3))))
end Iris71.Descent
end
end
section
set_option maxHeartbeats 1250000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Descent

/- IrisDescentFree -/
section
open Module Submodule Polynomial
variable{k Ω D L:Type*} [Field k][Field Ω][Field D][Field L]
variable[Algebra k L][Algebra Ω D][Algebra Ω L][Algebra D L][IsScalarTower Ω D L]
variable{n:ℕ}{B:Submodule k L}{x:D}
theorem powers(hx:Transcendental Ω x)(q:ℕ):
  LinearIndependent Ω (fun i:Fin q=>x^i.val):=by
 have h:=(basisMonomials Ω).linearIndependent.map' (aeval x).toLinearMap
  (LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp hx))
 have hc:=h.comp (fun i:Fin q=>i.val) Fin.val_injective
 simpa only[coe_basisMonomials,Function.comp_def,AlgHom.toLinearMap_apply,aeval_monomial,
  map_one,one_mul] using hc
theorem free_basis(hx:Transcendental Ω x){b:Fin n→ L}(hb:LinearIndependent D b)
  (hB:∀i,b i∈B):Free Ω (algebraMap D L x) B n:=by
 intro q
 refine⟨fun p=>x^p.2.val•b p.1,?_,?_⟩
 · apply Fintype.linearIndependent_iff.mpr
   intro c hc p
   rw[Fintype.sum_prod_type] at hc
   let d (i:Fin n):= ∑j:Fin q,c (i,j)•x^j.val
   have hd: ∑i,d i•b i=0:=by
    simpa only[d,Finset.sum_smul,smul_assoc] using hc
   have hd':=Fintype.linearIndependent_iff.mp hb d hd p.1
   exact Fintype.linearIndependent_iff.mp (powers hx q) (fun j=>c (p.1,j)) hd' p.2
 · intro p
   simp only[Algebra.smul_def,map_pow]
   exact mul_mem_mul_rev (hB p.1) (seg_mem k _ p.2.isLt)
end

/- IrisDescentDirect -/
section
open Module Submodule TensorProduct
open scoped TensorProduct
variable{k Ω L:Type*} [Field k][Field Ω][Field L]
variable[Algebra k Ω][Algebra k L][Algebra Ω L][IsScalarTower k Ω L]
variable{U V:Submodule k L}{W:Submodule Ω L}
def Direct(Ω:Type*)[Field Ω][Algebra k Ω][Algebra Ω L][IsScalarTower k Ω L]
  (U:Submodule k L):Prop:=
 ∀g∈U.baseChange Ω,descend k Ω L g=0→ g=0
theorem Direct.mono(h:Direct Ω U)(hle:V≤U):Direct Ω V:=by
 intro g hg
 apply h g
 have hin:V.baseChange Ω≤U.baseChange Ω:=by
  apply baseChange_le_iff_le_comap.mpr
  intro x hx
  exact tmul_mem_baseChange_of_mem 1 (hle hx)
 exact hin hg
theorem Direct.scale{a:L}(h:Direct Ω U)(ha:a≠0)
  (hle:∀x∈V,a*x∈U):Direct Ω V:=by
 let f:=LinearMap.mulLeft Ω ((1:Ω) ⊗ₜ[k] a)
 have hin:V.baseChange Ω≤(U.baseChange Ω).comap f:=by
  rw[baseChange_le_iff_le_comap]
  intro x hx
  change ((1:Ω) ⊗ₜ[k] a)*((1:Ω) ⊗ₜ[k] x)∈U.baseChange Ω
  rw[Algebra.TensorProduct.tmul_mul_tmul]
  exact tmul_mem_baseChange_of_mem _ (hle x hx)
 intro g hg hz
 have hz':descend k Ω L (f g)=0:=by
  change descend k Ω L (((1:Ω) ⊗ₜ[k] a)*g)=0
  rw[map_mul,hz,mul_zero]
 have he:=congrArg (fun u=>((1:Ω) ⊗ₜ[k] a⁻¹)*u) (h _ (hin hg) hz')
 change ((1:Ω) ⊗ₜ[k] a⁻¹)*(((1:Ω) ⊗ₜ[k] a)*g)=_ at he
 simpa only[←mul_assoc,Algebra.TensorProduct.tmul_mul_tmul,inv_mul_cancel₀ ha,
  one_mul,←Algebra.TensorProduct.one_def,mul_zero] using he
theorem Direct.linear{ι:Type*}{b:ι→ L}(h:Direct Ω U)(hb:LinearIndependent k b)
  (hv:∀i,b i∈U):LinearIndependent Ω b:=by
 have h1:=Module.Flat.linearIndependent_one_tmul (S:=Ω) hb
 have h2:span Ω (Set.range (fun i=>(1:Ω) ⊗ₜ[k] b i))≤U.baseChange Ω:=
  span_le.mpr fun _ ⟨i,hi⟩=>hi ▸ tmul_mem_baseChange_of_mem 1 (hv i)
 have h3:Disjoint (span Ω (Set.range (fun i=>(1:Ω) ⊗ₜ[k] b i)))
   (LinearMap.ker (descend k Ω L).toLinearMap):=by
  rw[disjoint_iff]
  exact eq_bot_iff.mpr fun g hg=>h g (h2 hg.1) hg.2
 simpa only[Function.comp_def,AlgHom.toLinearMap_apply,descend_tmul,one_smul]
  using h1.map h3
theorem Direct.rank(h:Direct Ω U)(hu:U.FG)(hw:W.FG)(hle:∀x∈U,x∈W):
  finrank k U≤finrank Ω W:=by
 letI:=Module.Finite.iff_fg.mpr hu
 letI:=Module.Finite.iff_fg.mpr hw
 let b:=Module.finBasis k U
 have hb:=b.linearIndependent.map' U.subtype (LinearMap.ker_eq_bot.mpr U.injective_subtype)
 have h1:=h.linear hb (fun i=>(b i).2)
 have h2:span Ω (Set.range (U.subtype ∘ b))≤W:=
  span_le.mpr fun _ ⟨i,hi⟩=>hi ▸ hle _ (b i).2
 simpa only[finrank_span_eq_card h1,Fintype.card_fin] using finrank_mono h2
end

/- IrisDescentDenom -/
section
open Module Submodule
variable{k D L:Type*} [Field k][Field D][Field L][Algebra k L][Algebra D L]
variable{s a b x y:L}{m n:ℕ}{U V:Submodule k L}
def Fractions(k D:Type*)[Field k][Field D][Algebra k L][Algebra D L](s:L):Prop:=
 ∀z:D, ∃a:L, ∃m:ℕ,a≠0∧0< m∧a∈seg k s m ∧
  a*algebraMap D L z∈seg k s m
theorem seg_scale(ha:a∈seg k s m)(hx:x∈U*seg k s n):
  a*x∈U*seg k s (m+n):=by
 have h:seg k s m*(U*seg k s n)≤U*seg k s (m+n):=by
  rw[mul_left_comm]
  exact mul_le.mpr fun _ hu _ hs=>mul_mem_mul hu (seg_mul s m n hs)
 exact h (mul_mem_mul ha hx)
def Admits(s:L)(U:Submodule k L)(x:L):Prop:=
 ∃a:L, ∃m:ℕ,a≠0∧0< m∧a∈seg k s m∧a*x∈U*seg k s m
theorem Admits.mem(s:L)(hx:x∈U):Admits s U x:=
 ⟨1,1,one_ne_zero,by decide,seg_one k s Dp,
  by simpa using mul_mem_mul hx (seg_one k s (by decide:0<1))⟩
theorem Admits.add(hx:Admits s U x)(hy:Admits s U y):Admits s U (x+y):=by
 obtain⟨a,m,ha,hm,hma,hx⟩:=hx
 obtain⟨b,n,hb,hn,hnb,hy⟩:=hy
 refine⟨a*b,m+n,mul_ne_zero ha hb,Nat.add_pos_left hm _,seg_mul s m n (mul_mem_mul hma hnb),?_⟩
 rw[mul_add,mul_assoc,mul_assoc,mul_left_comm a b x]
 apply add_mem
 · rw[Nat.add_comm]
   exact seg_scale hnb hx
 · exact seg_scale hma hy
theorem Admits.smul(hf:Fractions k D s)(z:D)(hx:Admits s U x):
  Admits s U (z•x):=by
 obtain⟨a,m,ha,hm,hma,ha'⟩:=hf z
 obtain⟨b,n,hb,hn,hnb,hx⟩:=hx
 refine⟨a*b,m+n,mul_ne_zero ha hb,Nat.add_pos_left hm _,seg_mul s m n (mul_mem_mul hma hnb),?_⟩
 rw[Algebra.smul_def,mul_mul_mul_comm]
 exact seg_scale ha' hx
theorem admits_span(hf:Fractions k D s)(hx:x∈span D (U:Set L)):Admits s U x:=by
 induction hx using Submodule.span_induction with
 | mem _ h=>exact Admits.mem s h
 | zero=>exact Admits.mem s (zero_mem _)
 | add _ _ _ _ h h'=>exact h.add h'
 | smul z _ _ h=>exact Admits.smul hf z h
theorem clear(hV:V.FG)(hx:∀x∈V,Admits s U x):
  ∃a:L, ∃m:ℕ,a≠0∧0< m∧a∈seg k s m∧ ∀x∈V,a*x∈U*seg k s m:=by
 induction V,hV using Submodule.fg_induction with
 | singleton x=>
  obtain⟨a,m,ha,hm,hma,h⟩:=hx x (mem_span_singleton_self x)
  refine⟨a,m,ha,hm,hma,?_⟩
  intro y hy
  obtain⟨c,rfl⟩:=mem_span_singleton.mp hy
  rw[mul_smul_comm]
  exact smul_mem _ c h
 | sup V W hV hW iv iw=>
  obtain⟨a,m,ha,hm,hma,h⟩:=iv fun y hy=>hx _ (mem_sup_left hy)
  obtain⟨b,n,hb,hn,hnb,h'⟩:=iw fun y hy=>hx _ (mem_sup_right hy)
  refine⟨a*b,m+n,mul_ne_zero ha hb,Nat.add_pos_left hm _,seg_mul s m n (mul_mem_mul hma hnb),?_⟩
  intro z hz
  obtain⟨x,hx,y,hy,rfl⟩:=Submodule.mem_sup.mp hz
  rw[mul_add,mul_assoc,mul_assoc,mul_left_comm a b x]
  apply add_mem
  · rw[Nat.add_comm]
    exact seg_scale hnb (h _ hx)
  · exact seg_scale hma (h' _ hy)
variable{Ω:Type*} [Field Ω][Algebra k Ω][Algebra Ω L][IsScalarTower k Ω L]
theorem direct_span(hf:Fractions k D s)(ht:∀t,0<t→Direct Ω (U*seg k s t))
  (hV:V.FG)(hx:∀x∈V,x∈span D (U:Set L)):Direct Ω V:=by
 obtain⟨a,m,ha,hm,_,h⟩:=clear hV fun x hx'=>admits_span hf (hx x hx')
 exact(ht m hm).scale ha h
end

/- IrisDescentFractions -/
section
open Module Submodule Polynomial
variable{k D L:Type*} [Field k][Field D][Field L]
variable[Algebra k L][Algebra D L]
theorem polynomial_segment(s:L)(p:Polynomial k):
  ∃m:ℕ,0< m∧aeval s p∈seg k s m:=by
 induction p using Polynomial.induction_on' with
 | monomial n c=>
  refine⟨n+1,Nat.succ_pos _,?_⟩
  rw[aeval_monomial,←Algebra.smul_def]
  exact smul_mem _ c (seg_mem k s (Nat.lt_succ_self n))
 | add p q hp hq=>
  obtain⟨m,hm,hp⟩:=hp
  obtain⟨n,hn,hq⟩:=hq
  refine⟨m+n,Nat.add_pos_left hm _,?_⟩
  rw[map_add]
  exact add_mem (seg_monotone (Nat.le_add_right m n) hp)
   (seg_monotone (Nat.le_add_left n m) hq)
variable[Algebra k D][Algebra (Polynomial k) D][IsScalarTower k (Polynomial k) D]
variable[IsScalarTower k D L][IsFractionRing (Polynomial k) D]
theorem parameter_eval(p:Polynomial k):
  aeval (algebraMap D L (algebraMap (Polynomial k) D Polynomial.X)) p =
   algebraMap D L (algebraMap (Polynomial k) D p):=by
 let f:=(IsScalarTower.toAlgHom k D L).comp (IsScalarTower.toAlgHom k (Polynomial k) D)
 change aeval (f Polynomial.X) p=f p
 rw[aeval_algHom_apply,aeval_X_left];rfl
theorem parameter_fractions:
  Fractions k D (algebraMap D L (algebraMap (Polynomial k) D Polynomial.X)):=by
 let s:=algebraMap D L (algebraMap (Polynomial k) D Polynomial.X)
 intro z
 obtain⟨p,q,hq,rfl⟩:=IsFractionRing.div_surjective (Polynomial k) z
 obtain⟨m,hm,hp⟩:=polynomial_segment s p
 obtain⟨n,hn,hq'⟩:=polynomial_segment s q
 have hq0:algebraMap D L (algebraMap (Polynomial k) D q)≠0:=by
  exact(map_ne_zero_iff _ (algebraMap D L).injective).mpr
   ((map_ne_zero_iff _ (IsFractionRing.injective (Polynomial k) D)).mpr
    (nonZeroDivisors.ne_zero hq))
 unfold s at hp hq'
 rw[parameter_eval] at hp hq'
 refine⟨_,m+n,hq0,Nat.add_pos_left hm _,seg_monotone (Nat.le_add_left n m) hq',?_⟩
 rw[map_div₀,mul_div_cancel₀ _ hq0]
 exact seg_monotone (Nat.le_add_right m n) hp
theorem parameter_transcendental:
  Transcendental k (algebraMap (Polynomial k) D Polynomial.X):=by
 rw[transcendental_iff_injective]
 let f:=IsScalarTower.toAlgHom k (Polynomial k) D
 have he:aeval (R:=k) (f Polynomial.X)=f:=by ext;simp
 change Function.Injective (aeval (R:=k) (f Polynomial.X))
 rw[he]
 exact IsFractionRing.injective (Polynomial k) D
end
end Iris71.Descent
end
end

/- IrisDescentClosure -/
section
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Descent
open Module Submodule
open scoped Pointwise
variable{k Ω D L:Type*} [Field k][Field Ω][Field D][Field L]
variable[Algebra k Ω][Algebra k L][Algebra Ω L][IsScalarTower k Ω L]
variable[Algebra k D][Algebra D L][IsScalarTower k D L]
variable{B:Submodule k L}{s:L}{x:D}{n:ℕ}{b:Fin n→ L}
def Tight(Ω:Type*)[Field Ω][Algebra Ω L](s:L)(U:Submodule k L)(n:ℕ):Prop:=
 ∃q>0, ∃W:Submodule Ω L,W.FG∧finrank Ω W<(n+1)*q ∧
  ∀z∈U*seg k s q,z∈W
theorem single_square(h1:(1:L)∈B):B≤B^2:=by
 rw[sq]
 exact fun _ hz=>by simpa using mul_mem_mul hz h1
theorem forced(ht:∀t,0<t→Direct Ω (B^2*seg k s t))
  (hu:Tight Ω s (B^2) n)
  (hx:Transcendental k x)(hs:algebraMap D L x=s)
  (hb:LinearIndependent D b)(hm:∀i,b i∈B)(h1:(1:L)∈B):
  ∀z∈B^2,z∈span D (Set.range b):=by
 intro z hz
 by_contra hn
 let c:=(Fin.cons z b:Fin (n+1)→ L)
 have hc:LinearIndependent D c:=hb.finCons hn
 have hc':∀i,c i∈B^2:=by
  intro i
  cases i using Fin.cases with
  | zero=>simpa[c]
  | succ i=>simpa[c] using single_square h1 (hm i)
 obtain⟨q,hq,W,hW,hr,hsub⟩:=hu
 have hfree:Free k s (B^2:Submodule k L) (n+1):=by
  rw[←hs]
  exact free_basis hx hc hc'
 obtain⟨v,hi,hv⟩:=hfree q
 have hi':=(ht q hq).linear hi hv
 have hle:span Ω (Set.range v)≤W:=
  span_le.mpr fun _ ⟨i,hi⟩=>hi ▸ hsub _ (hv i)
 letI:=Module.Finite.iff_fg.mpr hW
 have hh:=finrank_mono hle
 rw[finrank_span_eq_card hi',Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hh
 exact hr.not_ge hh
def algebra(h1:(1:L)∈B)(hm:∀i,b i∈B)
  (hc:∀z∈B^2,z∈span D (Set.range b)):Subalgebra D L where
 carrier:=span D (Set.range b)
 zero_mem':=zero_mem _
 add_mem':=fun ha hb=>add_mem ha hb
 one_mem':=hc _ (single_square h1 h1)
 algebraMap_mem' a:=by
  change algebraMap D L a∈span D (Set.range b)
  rw[Algebra.algebraMap_eq_smul_one]
  exact smul_mem _ a (hc _ (single_square h1 h1))
 mul_mem':=by
  have h:span D (Set.range b)*span D (Set.range b)≤ span D (Set.range b):=by
   rw[span_mul_span,span_le]
   rintro _ ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
   exact hc _ (by rw[sq];exact mul_mem_mul (hm i) (hm j))
  intro a b ha hb
  exact h (mul_mem_mul ha hb)
theorem algebra_direct(hf:Fractions k D s)(ht:∀t,0<t→Direct Ω (B^2*seg k s t))
  (h1:(1:L)∈B)(hm:∀i,b i∈B)
  (hc:∀z∈B^2,z∈span D (Set.range b))
  {V:Submodule k L}(hv:V.FG)(hle:∀x∈V,x∈algebra h1 hm hc):
  Direct Ω V:=by
 have h:span D (Set.range b)≤ span D (↑(B^2:Submodule k L):Set L):=
  span_mono fun _ ⟨i,hi⟩=>hi ▸ single_square h1 (hm i)
 exact direct_span hf ht hv fun x hx=>h (hle x hx)
end Iris71.Descent
end
end

/- IrisDescentTight -/
section
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Descent
open Module Submodule
open scoped Pointwise
variable{k Ω D L:Type*} [Field k][Field Ω][Field D][Field L]
variable[Algebra k Ω][Algebra k L][Algebra Ω L][IsScalarTower k Ω L]
variable[Algebra Ω D][Algebra D L][IsScalarTower Ω D L]
variable{U:Submodule k L}{s:L}{n:ℕ}{b:Fin n→ L}
theorem product_bound(Ω:Type*)[Field Ω][Algebra Ω L](b:Fin n→ L)(s:L)(m:ℕ):
  finrank Ω ↥(span Ω (Set.range b)*seg Ω s m)≤n*m:=by
 let f:(Fin n×Fin m)→ L:=fun p=>b p.1*s^p.2.val
 have h:span Ω (Set.range b)*seg Ω s m≤ span Ω (Set.range f):=by
  rw[seg,span_mul_span]
  apply span_mono
  rintro _ ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
  exact⟨(i,j),rfl⟩
 letI:=Module.Finite.iff_fg.mpr (fg_span (R:=Ω) (Set.finite_range f))
 apply(finrank_mono h).trans
 apply(finrank_span_le_ncard _ (Set.finite_range f)).trans
 simpa[Nat.card_prod] using Finite.card_range_le f
theorem extend_fg(Ω:Type*)[Field Ω][Algebra k Ω][Algebra Ω L][IsScalarTower k Ω L]
  (hf:U.FG):(span Ω (U:Set L)).FG:=by
 obtain⟨t,ht,he⟩:=fg_def.mp hf
 rw[←he,span_span_of_tower]
 exact fg_span ht
theorem tight(hf:U.FG)(hd:Fractions Ω D s)(hs:∀x∈U,x∈span D (Set.range b)):
  Tight Ω s U n:=by
 let A:=span Ω (Set.range b)
 let W:=span Ω (U:Set L)
 have hw:W≤(span D (A:Set L)).restrictScalars Ω:=by
  apply span_le.mpr
  intro x hx
  exact span_mono (show Set.range b⊆(A:Set L) from subset_span) (hs x hx)
 obtain⟨a,m,ha,hm,_,hac⟩:=clear (extend_fg Ω hf) (fun x hx=>admits_span hd (show x ∈
  span D (A:Set L) from hw hx))
 let q:=n*m+1
 let f:=LinearMap.mulLeft Ω a⁻¹
 let J:=A*seg Ω s (q+m)
 have hfJ:J.FG:=(fg_span (Set.finite_range b)).mul (seg_fg Ω s _)
 letI:=Module.Finite.iff_fg.mpr hfJ
 refine⟨q,Nat.succ_pos _,J.map f,hfJ.map f,?_,?_⟩
 · apply(Submodule.finrank_map_le f J).trans_lt
   apply(product_bound Ω b s (q+m)).trans_lt
   rw[Nat.mul_add,Nat.succ_mul]
   exact Nat.add_lt_add_left (Nat.lt_succ_self _) _
 · have h:U*seg k s q≤(J.map f).restrictScalars k:=by
    apply mul_le.mpr
    intro x hx y hy
    have hy':y∈seg Ω s q:=
     (show seg k s q≤(seg Ω s q).restrictScalars k from
      span_le.mpr fun _ ⟨i,hi⟩=>hi ▸ seg_mem Ω s i.isLt) hy
    have hax:a*x∈A*seg Ω s m:=hac x (subset_span hx)
    refine⟨y*(a*x),seg_scale hy' hax,?_⟩
    change a⁻¹*(y*(a*x))=x*y
    rw[mul_comm y,←mul_assoc,←mul_assoc,inv_mul_cancel₀ ha,one_mul]
   exact fun _ hx=>h hx
end Iris71.Descent
end
end
section
set_option maxHeartbeats 1250000

/- IrisDescentSamples -/
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Descent
open Module Submodule
variable{k R E ι:Type*} [Field k][CommRing R][Field E][Algebra k R][Algebra k E]
variable{V A:Submodule k R}{N m:ℕ}{t:Finset ι}{x:R}
theorem rank_at(φ:R →ₐ[k] E)(g:ι→R →ₐ[k] k)(hv:V.FG)(ht:N≤t.card)
  (h:∀u⊆t,N≤u.card→ ∀f∈V,(∀i∈u,g i f=0)→φ f=0):
  finrank k ↥(V.map φ.toLinearMap)≤N:=by
 obtain⟨u,hu,he⟩:=Finset.exists_subset_card_eq ht
 let f:=φ.toLinearMap.domRestrict V
 let p:=LinearMap.pi fun i:u=>(g i).toLinearMap.domRestrict V
 letI:=Module.Finite.iff_fg.mpr hv
 have hle:LinearMap.ker p≤LinearMap.ker f:=by
  intro v hv
  change p v=0 at hv
  exact h u hu he.ge _ v.2 fun i hi=>congrFun hv ⟨i,hi⟩
 have h1:=finrank_mono hle
 have h2:=f.finrank_range_add_finrank_ker
 have h3:=p.finrank_range_add_finrank_ker
 have h4:=Submodule.finrank_le (LinearMap.range p)
 rw[Module.finrank_pi,Fintype.card_coe,he] at h4
 rw[←LinearMap.range_domRestrict]
 change finrank k (LinearMap.range f)≤N
 omega
theorem all_powers{s:E}{A:Submodule k E}(h1:(1:E)∈A)(hs:s∈A)(m:ℕ):
  seg k s m≤A^(m-1):=by
 apply span_le.mpr
 rintro _ ⟨i,rfl⟩
 have e:m-1=i.val+(m-1-i.val):=by omega
 rw[e,pow_add]
 simpa using mul_mem_mul (pow_mem_pow A hs i.val) (pow_mem_pow A h1 (m-1-i.val))
theorem rank_window(φ:R →ₐ[k] E)(g:ι→R →ₐ[k] k)(hv:V.FG)(ha:A.FG)
  (h1:(1:R)∈A)(hx:x∈A)(ht:N≤t.card)
  (h:∀u⊆t,N≤u.card→ ∀f∈V^3*A^(m-1),(∀i∈u,g i f=0)→φ f=0):
  finrank k ↥((V.map φ.toLinearMap)^3*seg k (φ x) m)≤N:=by
 have hh:=rank_at φ g ((hv.pow 3).mul (ha.pow (m-1))) ht h
 rw[Submodule.map_mul,Submodule.map_pow,Submodule.map_pow] at hh
 letI:=Module.Finite.iff_fg.mpr (((hv.map φ.toLinearMap).pow 3).mul
  ((ha.map φ.toLinearMap).pow (m-1)))
 have h1':(1:E)∈A.map φ.toLinearMap:=⟨1,h1,map_one φ⟩
 have h2':φ x∈A.map φ.toLinearMap:=⟨x,hx,rfl⟩
 exact(finrank_mono (mul_le.mpr fun _ ha _ hb=>
  mul_mem_mul ha (all_powers h1' h2' _ hb))).trans hh
end Iris71.Descent
end
end

/- IrisParameter -/
section
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Parameter
open Module Submodule Atlas71.Multi
open Iris71.Descent
open MvPolynomial («X»)
abbrev FieldOf(Ω:Type) [Field Ω]:=Param Ω (Fin 1)
variable{Ω E:Type} [Field Ω][Field E]
variable[Algebra Ω E][Algebra (FieldOf Ω) E][IsScalarTower Ω (FieldOf Ω) E]
def parameter (w : Ω) : FieldOf Ω := coeffMap Ω (Fin 1) («X» 0) + algebraMap Ω _ w
theorem trans(w:Ω):Transcendental Ω (parameter w):=by
 have hx : Transcendental Ω (coeffMap Ω (Fin 1) («X» 0)) :=
  (transcendental_algebraMap_iff (IsFractionRing.injective _ _)).mpr
   (MvPolynomial.transcendental_X Ω (0:Fin 1))
 intro ha
 have hb:=ha.sub (isAlgebraic_algebraMap (A:=FieldOf Ω) w)
 apply hx
 simpa only[parameter,add_sub_cancel_right] using hb
def src(E:Type)[Field E](w:Ω)[Algebra (FieldOf Ω) E]:=
 algebraMap (FieldOf Ω) E (parameter w)
theorem src_eq(w:Ω):
  src E w = algebraMap (FieldOf Ω) E (coeffMap Ω (Fin 1) («X» 0)) + algebraMap Ω E w := by
 rw[src,parameter,map_add,←IsScalarTower.algebraMap_apply]
theorem polynomial(w:Ω)(f:MvPolynomial (Fin 1) Ω):
  ∃m:ℕ,0< m∧algebraMap (FieldOf Ω) E (coeffMap Ω (Fin 1) f)∈seg Ω (src E w) m:=by
 induction f using MvPolynomial.induction_on with
 | C c=>
  refine⟨1,by decide,?_⟩
  rw[show MvPolynomial.C c=algebraMap Ω (MvPolynomial (Fin 1) Ω) c from rfl,
   AlgHom.commutes,←IsScalarTower.algebraMap_apply,Algebra.algebraMap_eq_smul_one]
  exact smul_mem _ _ (seg_one _ _ Dp)
 | add p q hp hq=>
  obtain⟨m,hm,hp⟩:=hp
  obtain⟨n,hn,hq⟩:=hq
  refine⟨m+n,Nat.add_pos_left hm _,?_⟩
  rw[map_add,map_add]
  exact add_mem (seg_monotone (Nat.le_add_right m n) hp) (seg_monotone (Nat.le_add_left n m) hq)
 | mul_X p i hp=>
  obtain⟨m,hm,hp⟩:=hp
  refine⟨m+2,Nat.add_pos_left hm _,?_⟩
  rw[map_mul,map_mul,Subsingleton.elim i (0:Fin 1)]
  apply seg_mul (k:=Ω) (src E w) m 2
  apply mul_mem_mul hp
  have hx:src E w∈seg Ω (src E w) 2:=by
   simpa using seg_mem Ω (src E w) (show 1<2 by decide)
  have hc:algebraMap Ω E w∈seg Ω (src E w) 2:=by
   rw[Algebra.algebraMap_eq_smul_one]
   exact smul_mem _ _ (seg_one _ _ Dp)
  simpa only[src_eq,add_sub_cancel_right] using sub_mem hx hc
theorem fractions(w:Ω):Fractions Ω (FieldOf Ω) (src E w):=by
 intro z
 let θ:=coeffMap Ω (Fin 1)
 obtain⟨p,q,hq,rfl⟩:=IsFractionRing.div_surjective (MvPolynomial (Fin 1) Ω) z
 obtain⟨m,hm,hp⟩:=polynomial (E:=E) w p
 obtain⟨n,hn,hq'⟩:=polynomial (E:=E) w q
 have hq0:algebraMap (FieldOf Ω) E (θ q)≠0:=
  (map_ne_zero_iff _ (algebraMap (FieldOf Ω) E).injective).mpr
   ((map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin 1) Ω) (FieldOf Ω))).mpr
    (nonZeroDivisors.ne_zero hq))
 refine⟨_,m+n,hq0,Nat.add_pos_left hm _,seg_monotone (Nat.le_add_left n m) hq',?_⟩
 change algebraMap (FieldOf Ω) E (θ q)*algebraMap (FieldOf Ω) E (θ p/θ q)∈_
 rw[map_div₀,mul_div_cancel₀ _ hq0]
 exact seg_monotone (Nat.le_add_right m n) hp
end Iris71.Parameter
end
end
end
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height

/- IrisHeightPush -/
section
open Module Submodule Atlas71.Multi Koala73.Geometry MvPolynomial Filter
open Iris71.Descent
variable{k Ω E R W:Type*} [Field k][Field Ω][Field E][CommRing R][CommRing W]
variable[Algebra k Ω][Algebra k E][Algebra Ω E][IsScalarTower k Ω E]
variable[Algebra k R][Algebra Ω W]
variable{f:R →ₐ[k] E}{g:W →ₐ[Ω] E}
variable{A A':Submodule k R}{B B':Submodule Ω W}
def Realize(f:R →ₐ[k] E)(g:W →ₐ[Ω] E)(A:Submodule k R)(B:Submodule Ω W):Prop:=
 ∀a∈A,f a∈B.map g.toLinearMap
theorem Realize.mul(h:Realize f g A B)(h':Realize f g A' B'):
  Realize f g (A*A') (B*B'):=by
 intro a ha
 rw[Submodule.map_mul]
 exact Submodule.mul_induction_on ha
  (fun x hx y hy=>by rw[map_mul];exact mul_mem_mul (h x hx) (h' y hy))
  (fun x y hx hy=>by rw[map_add];exact add_mem hx hy)
theorem Realize.pow(h:Realize f g A B)(n:ℕ):Realize f g (A^n) (B^n):=by
 induction n with
 | zero=>
  rw[pow_zero,pow_zero]
  intro x hx
  obtain⟨a,rfl⟩:=Submodule.mem_one.mp hx
  rw[AlgHom.commutes,IsScalarTower.algebraMap_apply k Ω E,Submodule.map_one]
  exact Submodule.mem_one.mpr ⟨_,rfl⟩
 | succ n ih=>rw[pow_succ,pow_succ];exact ih.mul h
theorem col_map{I:Ideal R}(hf:∀x,x∈I↔f x=0)[Module.Finite k A]:
  col I A=finrank k (A.map f.toLinearMap):=by
 have h:=image_rank A f.toLinearMap
 have he:LinearMap.ker f.toLinearMap=I.restrictScalars k:=by
  ext x
  exact(hf x).symm
 rw[he] at h
 rw[col_eq]
 omega
theorem Realize.col_le{I:Ideal R}{J:Ideal W}(h:Realize f g A B)
  (hf:∀x,x∈I↔f x=0)(hg:∀x,x∈J↔g x=0)
  (ha:Good A)(hb:Good B)(hd:Direct Ω (A.map f.toLinearMap)):
  col I A≤col J B:=by
 letI:=ha.2
 letI:=hb.2
 rw[col_map hf,col_map hg]
 exact_mod_cast hd.rank (FG.of_finite (N:=A.map f.toLinearMap))
  (FG.of_finite (N:=B.map g.toLinearMap)) (by rintro _ ⟨a,ha,rfl⟩;exact h a ha)
theorem slope_mono{F G:ℕ→ℤ}{a b:ℤ}{u v:ℕ}
  (hf:∀m≥u,F (m+1)-F m=a)(hg:∀m≥v,G (m+1)-G m=b)
  (h:∀m,F m≤G m):a≤b:=by
 by_contra! hn
 let t:=u+v
 have gap (m:ℕ):G (t+m)-F (t+m)+m≤G t-F t:=by
  induction m with
  | zero=>simp
  | succ m ih=>
   have hf':=hf (t+m) (by unfold t;omega)
   have hg':=hg (t+m) (by unfold t;omega)
   rw[←Nat.add_assoc]
   omega
 let m:=(G t-F t).toNat+1
 have:=gap m
 have:=h (t+m)
 unfold m at *
 omega
variable{σ τ:Type*} [Finite σ][Finite τ]
variable{I:Ideal (MvPolynomial σ k)}{J:Ideal (MvPolynomial τ Ω)}
theorem dim_le(h:∀n:ℕ,col I ((standard σ k)^n)≤col J ((standard τ Ω)^n)):
  dim I≤dim J:=by
 have he:∀ᶠ n:ℕ in atTop,(affineHilbertPolynomial I).eval (n:ℚ) ≤
   (affineHilbertPolynomial J).eval (n:ℚ):=by
  filter_upwards [eventually_eval_affineHilbertPolynomial I,
   eventually_eval_affineHilbertPolynomial J] with n hn hn'
  rw[hn,hn']
  have hh:=h n
  rw[standard_pow,standard_pow] at hh
  exact_mod_cast (show affineHilbertFunction I n≤affineHilbertFunction J n from
   Int.ofNat_le.mp hh)
 exact(Polynomial.natDegree_le_of_eventually_eval_natCast_le
  (eventually_eval_affineHilbertPolynomial_nonneg I) he).1
variable[Infinite k][Infinite Ω]
variable{U:Submodule k (MvPolynomial σ k)}{V:Submodule Ω (MvPolynomial τ Ω)}
theorem diff_at(hu:Good U)(hd:dim I≤1):
  ∃t:ℕ, ∀j≥t, ∀m≥t,
   col I ((standard σ k)^j*U^(m+1))-col I ((standard σ k)^j*U^m)=symbol I [U]:=by
 obtain⟨t,ht⟩:=on_pair (l:=[U]) (I:=I) (standard_ample σ k) (standard_good σ k) hu
  (fun _ ha=> .inr (List.mem_singleton.mp ha)) hd
 refine⟨t,fun j hj m hm=> ?_⟩
 rw[pow_succ,←mul_assoc]
 exact ht j m hj hm
theorem degree_le(hu:Good U)(hv:Good V)(hi:dim I≤1)(hj:dim J≤1)
  (h:∀i j:ℕ,col I ((standard σ k)^i*U^j)≤col J ((standard τ Ω)^i*V^j)):
  mixed I [U]≤ mixed J [V]:=by
 obtain⟨a,ha⟩:=diff_at hu hi
 obtain⟨b,hb⟩:=diff_at hv hj
 have hh:=slope_mono (ha (a+b) (Nat.le_add_right _ _)) (hb (a+b) (Nat.le_add_left _ _))
  (h (a+b))
 unfold mixed
 exact_mod_cast hh
end
section
open Module Submodule Atlas71.Multi Koala73.Geometry MvPolynomial

/- IrisHeightMono -/
section
open scoped Pointwise
variable{k:Type*} [Field k]{σ τ:Type*} [Finite σ][Finite τ]
variable{I:Ideal (MvPolynomial σ k)}{S T:Set (σ →₀ ℕ)}
omit [Finite σ] in
theorem support_map[Finite S](h0:0∈S):
  (standard S k).map (monomialMap k S).toLinearMap=restrictSupport k S:=by
 apply le_antisymm
 · rintro _ ⟨p,hp,rfl⟩
   simpa only[one_smul,AlgHom.toLinearMap_apply] using monomialMap_mem_restrictSupport_nsmul h0
    ((mem_restrictTotalDegree S 1 p).mp hp)
 · rw[restrictSupport_eq_span,span_le]
   rintro _ ⟨m,hm,rfl⟩
   exact⟨MvPolynomial.X ⟨m,hm⟩,by simp[standard,mem_restrictTotalDegree],monomialMap_X ⟨m,hm⟩⟩
omit [Finite σ] in
theorem support_mul(k:Type*)[Field k](S T:Set (σ →₀ ℕ)):
  restrictSupport k (S+T)=restrictSupport k S*restrictSupport k T:=by
 rw[restrictSupport_eq_span,restrictSupport_eq_span,restrictSupport_eq_span,span_mul_span]
 congr 1
 ext x
 constructor
 · rintro ⟨_,⟨a,ha,b,hb,rfl⟩,rfl⟩
   exact⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,by simp[monomial_mul_monomial]⟩
 · rintro ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩
   exact⟨_,⟨a,ha,b,hb,rfl⟩,by simp[monomial_mul_monomial]⟩
omit [Finite σ] in
theorem support_good[Finite S](h0:0∈S):Good (restrictSupport k S):=by
 rw[←support_map h0]
 refine⟨⟨1,(standard_good S k).1,map_one (monomialMap k S)⟩,?_⟩
 letI:=(standard_good S k).2
 infer_instance
omit [Finite σ] in
theorem support_ample[Finite S](h0:0∈S)(hs:∀i,Finsupp.single i 1∈S):
  Ample (restrictSupport k S):=by
 apply ample_coords (support_good h0).1
 intro i
 exact(monomial_mem_restrictSupport _).mpr (.inl (hs i))
theorem col_comap(φ:MvPolynomial τ k →ₐ[k] MvPolynomial σ k)
  (A:Submodule k (MvPolynomial τ k))[Module.Finite k A]:
  col (I.comap φ) A=col I (A.map φ.toLinearMap):=by
 let f:=((Ideal.Quotient.mkₐ k I).toLinearMap).comp φ.toLinearMap
 have h:=image_rank A f
 have he:LinearMap.ker f=(I.comap φ).restrictScalars k:=by
  ext x
  exact Ideal.Quotient.eq_zero_iff_mem
 have hm:A.map f=(A.map φ.toLinearMap).map (Ideal.Quotient.mkₐ k I).toLinearMap:=by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact⟨_,⟨x,hx,rfl⟩,rfl⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact⟨x,hx,rfl⟩
 rw[he,hm] at h
 rw[col_eq,col]
 omega
theorem support_rank[Finite S](h0:0∈S)(n:ℕ):
  (affineHilbertFunction (I.comap (monomialMap k S)) n:ℤ) =
   col I ((restrictSupport k S)^n):=by
 letI:=((standard_good S k).pow n).2
 have h:=col_comap (I:=I) (monomialMap k S) ((standard S k)^n)
 rw[Submodule.map_pow,support_map h0,standard_pow] at h
 exact h
theorem coeff_one{d:ℤ}(I:Ideal (MvPolynomial σ k))
  (h:Atlas71.Coeff (fun n=>affineHilbertFunction I n) 1 d):
  (affineHilbertPolynomial I).coeff 1=d:=by
 obtain⟨m,hm⟩:=h
 let Q:=Polynomial.C ((affineHilbertFunction I m:ℚ)-(d:ℚ)*m) +
  Polynomial.C (d:ℚ)*Polynomial.X
 have hQ:Q=affineHilbertPolynomial I:=by
  apply eq_affineHilbertPolynomial_of_eval_eq (N₀:=m)
  intro n hn
  induction n,hn using Nat.le_induction with
  | base=>simp[Q]
  | succ n hn ih=>
   have ht:(affineHilbertFunction I (n+1):ℤ)-affineHilbertFunction I n=d:=hm n hn
   have ht':(affineHilbertFunction I (n+1):ℚ)-affineHilbertFunction I n=d:=by
    exact_mod_cast ht
   simp only[Q,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_mul,
    Polynomial.eval_X,Nat.cast_succ] at ih ⊢
   linarith
 rw[←hQ]
 unfold Q
 rw[Polynomial.coeff_add,Polynomial.coeff_C,Polynomial.coeff_C_mul,Polynomial.coeff_X]
 simp
theorem support_coeff[Infinite k][Finite S](hd:dim I≤1)
  (h0:0∈S)(hs:∀i,Finsupp.single i 1∈S):
  (affineHilbertPolynomial (I.comap (monomialMap k S))).coeff 1 =
   mixed I [restrictSupport k S]:=by
 apply coeff_one
 simp_rw [support_rank h0]
 exact pure_symbol I (support_good h0) (support_ample h0 hs) hd
end

/- IrisHeightProjection -/
section
open Iris71.Descent
variable{k Ω E σ τ:Type*} [Field k][Field Ω][Field E]
variable[Algebra k Ω][Algebra k E][Algebra Ω E][IsScalarTower k Ω E]
variable{I:Ideal (MvPolynomial σ k)}{J:Ideal (MvPolynomial τ Ω)}
variable{f:MvPolynomial σ k →ₐ[k] E}{g:MvPolynomial τ Ω →ₐ[Ω] E}
variable{A:Submodule k (MvPolynomial σ k)}{B:Submodule Ω (MvPolynomial τ Ω)}
theorem standard_single{d:σ →₀ ℕ}(hd:d.degree≤1)(hn:d≠0):
  ∃i,d=Finsupp.single i 1:=by
 obtain⟨i,hi⟩:=Finsupp.support_nonempty_iff.mpr hn
 have hl:Finsupp.single i 1≤d:=Finsupp.single_le_iff.mpr
  (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
 have hg:=congrArg Finsupp.degree (tsub_add_cancel_of_le hl)
 rw[map_add,Finsupp.degree_single] at hg
 have hz:=(Finsupp.degree_eq_zero_iff _).mp (show(d-Finsupp.single i 1).degree=0 by omega)
 exact⟨i,le_antisymm (tsub_eq_zero_iff_le.mp hz) hl⟩
theorem realize_standard(h0:f 1∈B.map g.toLinearMap)
  (h : ∀ i, f («X» i) ∈ B.map g.toLinearMap) : Realize f g (standard σ k) B := by
 intro p hp
 rw[standard,mem_restrictTotalDegree] at hp
 rw[as_sum p,map_sum]
 apply sum_mem
 intro d hd
 let c:=p.coeff d
 have he:monomial d (p.coeff d)=c•(monomial d (1:k)):=by
  simp[c,smul_monomial]
 rw[he,map_smul,←IsScalarTower.algebraMap_smul Ω c]
 apply smul_mem
 by_cases hz:d=0
 · simpa[hz] using h0
 obtain⟨i,hi⟩:=standard_single ((le_totalDegree hd).trans hp) hz
 rw[hi]
 exact h i
theorem realize_support{S:Set (σ →₀ ℕ)}
  (h:∀d∈S,f (monomial d 1)∈B.map g.toLinearMap):
  Realize f g (restrictSupport k S) B:=by
 have hs:restrictSupport k S ≤
   ((B.map g.toLinearMap).restrictScalars k).comap f.toLinearMap:=by
  rw[restrictSupport_eq_span,span_le]
  rintro _ ⟨d,hd,rfl⟩
  exact h d hd
 exact fun _ hx=>hs hx
variable[Finite σ][Finite τ][Infinite k][Infinite Ω]
theorem projection(hf:∀x,x∈I↔f x=0)(hg:∀x,x∈J↔g x=0)
  (hs:Realize f g (standard σ k) (standard τ Ω))
  (hd:∀U:Submodule k (MvPolynomial σ k),U.FG→Direct Ω (U.map f.toLinearMap))
  (hj:dim J≤1):
  dim I≤1∧ ∀U V,Good U→Good V→Realize f g U V→mixed I [U]≤ mixed J [V]:=by
 have hi:dim I≤1:=by
  apply LE.le.trans _ hj
  apply dim_le
  intro n
  exact(hs.pow n).col_le hf hg ((standard_good σ k).pow n) ((standard_good τ Ω).pow n)
   (hd _ (Module.Finite.iff_fg.mp ((standard_good σ k).pow n).2))
 refine⟨hi,?_⟩
 intro U V hu hv h
 apply degree_le hu hv hi hj
 intro i j
 have hA:=((standard_good σ k).pow i).mul (hu.pow j)
 have hB:=((standard_good τ Ω).pow i).mul (hv.pow j)
 exact((hs.pow i).mul (h.pow j)).col_le hf hg hA hB (hd _ (Module.Finite.iff_fg.mp hA.2))
end
end
end Iris71.Height
end
end

/- IrisHeightFour -/
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Module Submodule Atlas71.Multi Koala73.Geometry MvPolynomial
open Koala7000.IsolatedJet22J (BaseField Poly4)
open Koala7014.Bezout4Cap
open scoped Pointwise
local instance:Infinite BaseField:=
 Infinite.of_injective (algebraMap (Polynomial K1_14.L) BaseField)
  (IsFractionRing.injective (Polynomial K1_14.L) BaseField)
variable{I:Ideal Poly4}{s:Cap4}
def flat(s:Cap4):=Support4Cap s.1 s.2.1 s.2.2.1 s.2.2.2 0
instance (s:Cap4):Finite (flat s):=by unfold flat;infer_instance
theorem cap_four_coeff(hd:dim I≤1){d t u w:ℕ}(hd':1≤d)
  (ht:1≤t)(hu:1≤u)(hw:2≤w):
  (affineHilbertPolynomial (I.comap
   (monomialMap BaseField (Support4Cap d t u w 1)))).coeff 1 =
  mixed I [restrictSupport BaseField (Support4Cap d t u w 1)]:=by
 apply support_coeff hd (zero_mem_Support4Cap ..)
 intro i
 fin_cases i<;>simp[Support4Cap]<;>omega
theorem cap_four(hd:dim I≤1)(hs:Chamber4 s):
  deg4Cap I s=mixed I [restrictSupport BaseField (flat s)]:=by
 obtain⟨h2,h1⟩:=support4Cap_deg4Cap_sets hs
 have ha:Good (restrictSupport BaseField (flat s)):=support_good (zero_mem_Support4Cap ..)
 have hb:=support_good (k:=BaseField) (zero_mem_Support4Cap 1 1 1 2 1)
 unfold flat at ha ⊢
 unfold deg4Cap
 rw[cap_four_coeff hd (by omega) (by omega) (by omega) (by omega),
  cap_four_coeff hd (by omega) (by omega) (by omega) (by omega),←h2,←h1,two_smul,add_assoc,
  support_mul,support_mul,mixed_mul (l:=[]) (by simp[ProperList]) hd ha (ha.mul hb)]
 simp
theorem flat_single:flat (1,0,0,0)={0,Finsupp.single 0 1}:=by
 ext m
 constructor
 · intro h
   have hh:m 3≤0∧m 2≤0∧m 1+m 2≤0∧m 1+2*m 2≤0∧m 0+m 1+m 2≤1:=h
   by_cases hx:m 0=0
   · exact .inl (by ext i;fin_cases i<;>simp<;>omega)
   · exact .inr (show m=Finsupp.single 0 1 by ext i;fin_cases i<;>simp<;>omega)
 · rintro (rfl|h)
   · exact zero_mem_Support4Cap ..
   · rw[Set.mem_singleton_iff] at h
     rw[h]
     simp[flat,Support4Cap]
end Iris71.Height
end
end

/- IrisCurveGrowth -/
section
noncomputable section
open Submodule Module
namespace Iris71.Height
variable{k L:Type*} [Field k][Field L][Algebra k L]
variable{A U V:Submodule k L}{d:ℕ}
structure Growth(A:Submodule k L) (d:ℕ):Prop where
 finite:A.FG
 unit:(1:L)∈A
 bound:∀U:Submodule k L,U.FG →
  ∃b:ℕ, ∀m:ℕ,finrank k ↥(A^m*U)≤ m*d+b
def Cost(A:Submodule k L)(d:ℕ):Prop:=
 ∀U:Submodule k L,U.FG→ ∃V:Submodule k L,U≤V∧V.FG ∧
  finrank k ↥(A*V)≤finrank k V+d
def Charge(A:Submodule k L)(d:ℕ):Prop:=
 ∃U:Submodule k L,U.FG∧ ∀V:Submodule k L,U≤V→V.FG →
  finrank k V+d≤finrank k ↥(A*V)
theorem le_inc(h:(1:L)∈A)(U:Submodule k L):U≤A*U:=by
 intro x hx
 simpa using mul_mem_mul h hx
theorem dim_inc(hf:A.FG)(h:(1:L)∈A)(hu:U.FG):
  finrank k U≤finrank k ↥(A*U):=by
 have:=Module.Finite.iff_fg.mpr (hf.mul hu)
 exact finrank_mono (le_inc h U)
theorem Growth.step(h:Growth A d)(hu:U.FG):
  ∃m:ℕ,finrank k ↥(A*(A^m*U))≤finrank k ↥(A^m*U)+d:=by
 by_contra! hn
 obtain⟨b,hb⟩:=h.bound U hu
 have h₁ (m:ℕ):m*d+m≤finrank k ↥(A^m*U):=by
  induction m with
  | zero=>simp
  | succ m ih=>
   rw[Nat.succ_mul,pow_succ',mul_assoc]
   have:=hn m
   omega
 have:=h₁ (b+1)
 have:=hb (b+1)
 omega
theorem Growth.cost(h:Growth A d):Cost A d:=by
 intro U hu
 obtain⟨m,hm⟩:=h.step hu
 refine⟨A^m*U,?_,(h.finite.pow m).mul hu,hm⟩
 clear hm
 induction m with
 | zero=>simp
 | succ m ih=>
  rw[pow_succ',mul_assoc]
  exact ih.trans (le_inc h.unit _)
theorem Cost.exact(h:Cost A d)(hf:A.FG)(ha:(1:L)∈A):
  ∃m≤d,Cost A m∧Charge A m:=by
 classical
 have h₀:Charge A 0:=
  ⟨⊥,fg_bot,fun _ _ hv=>by simpa using dim_inc hf ha hv⟩
 let m:=Nat.findGreatest (Charge A) d
 have hm:m≤d:=Nat.findGreatest_le _
 refine⟨m,hm,?_,Nat.findGreatest_spec (Nat.zero_le d) h₀⟩
 rcases hm.eq_or_lt with he|hl
 · rwa[he]
 by_contra hn
 apply Nat.findGreatest_is_greatest (P:=Charge A) (show m< m+1 by omega) hl
 unfold Cost at hn
 push Not at hn
 obtain⟨U,hU,hu⟩:=hn
 exact⟨U,hU,fun V hV hv=>by have:=hu V hV hv;omega⟩
theorem submodular(hf:A.FG)(hu:U.FG)(hv:V.FG):
  finrank k ↥(A*(U⊔V))+finrank k ↥(A*(U⊓V)) ≤
   finrank k ↥(A*U)+finrank k ↥(A*V):=by
 have h₁:=Module.Finite.iff_fg.mpr (hf.mul hu)
 have h₂:=Module.Finite.iff_fg.mpr (hf.mul hv)
 have hs:A*(U⊓V)≤A*U⊓A*V:=by
  apply le_inf<;>apply mul_le.mpr
  · exact fun _ ha _ h=>mul_mem_mul ha h.1
  · exact fun _ ha _ h=>mul_mem_mul ha h.2
 rw[Submodule.mul_sup,←finrank_sup_add_finrank_inf_eq (A*U) (A*V)]
 exact Nat.add_le_add_left (finrank_mono hs) _
end Iris71.Height
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisPhysical -/
section
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Physical
open Module Submodule Koala7000.IsolatedJet22J
open Bezoutian3Cap7000 (isLocalization_poly3Z poly4SubmonoidZ toPoly3Z_C toPoly3Z_X_lt)
open Quartz71.Census
open MvPolynomial (aeval aeval_X aeval_C monomial)
open Iris71.Descent
variable{E:Type*} [Field E][Algebra RatZ E]
variable(y:Fin 3→E)
def seed(E:Type*)[Field E][Algebra RatZ E]:E:=
 algebraMap RatZ E (algebraMap (Polynomial BaseField) RatZ Polynomial.X)
def coords:Fin 4→E:= ![y 0,y 1,y 2,seed E]
def curve:Ideal Poly4:=(RingHom.ker (aeval (R:=RatZ) y)).comap toPoly3Z
theorem generic:
  (curve y).map toPoly3Z=RingHom.ker (aeval (R:=RatZ) y):=by
 letI:Algebra Poly4 Poly3Z:=toPoly3Z.toAlgebra
 letI:IsLocalization poly4SubmonoidZ Poly3Z:=isLocalization_poly3Z
 exact IsLocalization.map_under poly4SubmonoidZ Poly3Z _
abbrev Payload:=Poly3Z ⧸ (curve y).map toPoly3Z
def inclusion:Payload y →ₐ[RatZ] E:=
 Ideal.Quotient.liftₐ _ (aeval y) fun p hp=>RingHom.mem_ker.mp (by rwa[←generic y])
@[simp] theorem inclusion_apply (p:Poly3Z):
  inclusion y (Ideal.Quotient.mk ((curve y).map toPoly3Z) p)=aeval y p:=rfl
theorem inclusion_injective:Function.Injective (inclusion y):=by
 apply(injective_iff_map_eq_zero _).mpr
 intro x
 obtain⟨p,rfl⟩:=Ideal.Quotient.mk_surjective x
 rw[inclusion_apply,Ideal.Quotient.eq_zero_iff_mem,generic,RingHom.mem_ker]
 exact id
def image(S:Set (Fin 3 →₀ ℕ)):Submodule RatZ E:=
 span RatZ ((fun m=>aeval y (monomial m (1:RatZ))) '' S)
theorem spans{S:Set (Fin 3 →₀ ℕ)}(hs:∀p:Poly3Z,aeval y p∈image y S):
  Spans (curve y) S:=by
 apply Submodule.map_injective_of_injective (f:=(inclusion y).toLinearMap) (inclusion_injective y)
 rw[Submodule.map_top,Submodule.map_span,Set.image_image]
 change image y S=LinearMap.range (inclusion y).toLinearMap
 apply le_antisymm
 · apply span_le.mpr
   rintro _ ⟨m,_,rfl⟩
   exact⟨Ideal.Quotient.mk _ (monomial m (1:RatZ)),rfl⟩
 · rintro _ ⟨x,rfl⟩
   obtain⟨p,rfl⟩:=Ideal.Quotient.mk_surjective x
   exact hs p
variable[Algebra BaseField E][IsScalarTower BaseField RatZ E]
theorem eval(p:Poly4):aeval y (toPoly3Z p)=aeval (coords y) p:=by
 induction p using MvPolynomial.induction_on with
 | C r=>
  rw[toPoly3Z_C,aeval_C,aeval_C,←IsScalarTower.algebraMap_apply]
 | add p q h h'=>rw[map_add,map_add,map_add,h,h']
 | mul_X p i h=>
  rw[map_mul,map_mul,map_mul,h,aeval_X]
  congr 1
  fin_cases i
  · exact(congrArg (aeval y) (toPoly3Z_X_lt 0)).trans (aeval_X y 0)
  · exact(congrArg (aeval y) (toPoly3Z_X_lt 1)).trans (aeval_X y 1)
  · exact(congrArg (aeval y) (toPoly3Z_X_lt 2)).trans (aeval_X y 2)
  · unfold toPoly3Z
    rw[MvPolynomial.eval₂Hom_X']
    change aeval y (MvPolynomial.C (algebraMap (Polynomial BaseField) RatZ Polynomial.X))=seed E
    rw[aeval_C];rfl
theorem curve_iff{p:Poly4}:p∈curve y↔aeval (coords y) p=0:=by
 rw[curve,Ideal.mem_comap,RingHom.mem_ker,eval]
theorem dom{i:Fin 4}(hi:Transcendental BaseField (coords y i))
  (p:Polynomial BaseField)(hp:p≠0):
  Polynomial.aeval (MvPolynomial.X i) p∉curve y:=by
 rw[curve_iff,←Polynomial.aeval_algHom_apply,aeval_X]
 exact fun h=>hp ((transcendental_iff.mp hi) _ h)
theorem seed_transcendental:Transcendental BaseField (seed E):=by
 rw[transcendental_iff]
 intro p hp
 rw[seed,parameter_eval] at hp
 exact(map_eq_zero_iff _ (IsFractionRing.injective (Polynomial BaseField) RatZ)).mp
  ((map_eq_zero_iff _ (algebraMap RatZ E).injective).mp hp)
theorem core{W:Submodule RatZ E}(h0:Transcendental BaseField (y 0))
  (hf:W.FG)(hn:finrank RatZ W<p7000)(hy:∀p:Poly3Z,aeval y p∈W):
  Core (curve y):=by
 have hmem:∀z,inclusion y z∈W:=by
  intro z
  obtain⟨p,rfl⟩:=Ideal.Quotient.mk_surjective z
  exact hy p
 let h:=(inclusion y).toLinearMap.codRestrict W hmem
 have hin:Function.Injective h:=fun _ _ he=>inclusion_injective y (congrArg Subtype.val he)
 letI:=Module.Finite.iff_fg.mpr hf
 have hf':=Module.Finite.of_injective h hin
 have hn':=(LinearMap.finrank_le_finrank_of_injective hin).trans_lt hn
 letI:Nontrivial (Payload y):=⟨0,1,fun e=>by
  have he:=congrArg (inclusion y) e
  rw[map_zero,map_one] at he
  exact zero_ne_one he⟩
 refine⟨?_,dom y seed_transcendental,dom y h0,hf',Module.finrank_pos,hn'⟩
 letI:=RingHom.ker_isPrime (aeval (R:=RatZ) y)
 exact Ideal.comap_isPrime _ _
end Iris71.Physical
end
end
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Physical
open Module Submodule Koala7000.IsolatedJet22J Quartz71.Census

/- IrisPhysicalReady -/
section
open MvPolynomial (aeval aeval_X aeval_C)
open Iris71.Descent
variable{E Ω:Type*} [Field E][Field Ω]
variable[Algebra BaseField Ω][Algebra BaseField E][Algebra Ω E][IsScalarTower BaseField Ω E]
variable[Algebra RatZ E][IsScalarTower BaseField RatZ E]
variable{y:Fin 3→E}{S:Set (Fin 3 →₀ ℕ)}{n:ℕ}
structure Ready(Ω:Type*) [Field Ω] [Algebra BaseField Ω] [Algebra Ω E]
  [IsScalarTower BaseField Ω E](y:Fin 3→E)(S:Set (Fin 3 →₀ ℕ)):Prop where
 core:Core (curve y)
 spans:Spans (curve y) S
 direct:∀V:Submodule BaseField Poly4,V.FG →
  Direct Ω (V.map (aeval (coords y)).toLinearMap)
theorem aeval_mem{F σ:Type*} [Field F][Algebra F E](A:Subalgebra F E)
  (y:σ→E)(hy:∀i,y i∈A)(p:MvPolynomial σ F):aeval y p∈A:=by
 induction p using MvPolynomial.induction_on with
 | C c=>rw[aeval_C];exact A.algebraMap_mem c
 | add _ _ h h'=>rw[map_add];exact A.add_mem h h'
 | mul_X _ i h=>rw[map_mul,aeval_X];exact A.mul_mem h (hy i)
theorem ready[Normal BaseField Ω]{B:Submodule BaseField E}{b:Fin n→E}{m:ℕ}
  (h0:Transcendental BaseField (y 0))(hn:n<p7000)
  (h1:(1:E)∈B)(hf:B.FG)(hy:∀i,y i∈B)(hi:∀x∈B,x∈image y S)
  (hb:LinearIndependent RatZ b)(hm:∀i,b i∈B)
  (hs:Free Ω (seed E) B n)(hu:Tight Ω (seed E) (B^2) n)
  (hp:0< m)(hr:finrank BaseField ↥(B^3*seg BaseField (seed E) m)<2*(m*n)):
  Ready Ω y S:=by
 have ht:∀t,0<t→Direct Ω (B^2*seg BaseField (seed E) t):=
  fun _ h _ hmem hzero=>small hs h1 hf hp hr h hmem hzero
 have hc:=forced ht hu (parameter_transcendental (k:=BaseField) (D:=RatZ)) rfl hb hm h1
 let A:=algebra h1 hm hc
 have hYA:∀i,y i∈A:=fun i=>hc _ (single_square h1 (hy i))
 have hspan:span RatZ (Set.range b)≤ image y S:=
  span_le.mpr fun _ ⟨i,hi'⟩=>hi' ▸ hi _ (hm i)
 have hrank:finrank RatZ (span RatZ (Set.range b))<p7000:=by
  rw[finrank_span_eq_card hb,Fintype.card_fin]
  exact hn
 refine⟨core y h0 (fg_span (Set.finite_range b)) hrank (aeval_mem A y hYA),
  spans y (fun p=>hspan (aeval_mem A y hYA p)),?_⟩
 intro V hv
 apply algebra_direct (parameter_fractions (k:=BaseField) (D:=RatZ)) ht h1 hm hc (hv.map _)
 rintro _ ⟨p,_,rfl⟩
 apply aeval_mem (A.restrictScalars BaseField) (coords y) _ p
 intro i
 fin_cases i
 · exact hYA 0
 · exact hYA 1
 · exact hYA 2
 · exact A.algebraMap_mem (algebraMap (Polynomial BaseField) RatZ Polynomial.X)
theorem segment_choice(H:ℕ)(hn:0<n):
  let m:=3*H/n+1
  3*H+(m-1)*n≤6*H∧3*H+(m-1)*n+1<2*(m*n):=by
 dsimp
 have hl:=Nat.div_mul_le_self (3*H) n
 have hh:=Nat.mod_lt (3*H) hn
 have he:=Nat.mod_add_div (3*H) n
 rw[Nat.mul_comm n] at he
 rw[Nat.succ_mul (3*H/n) n]
 omega
end

/- IrisPhysicalSamples -/
section
open MvPolynomial (aeval)
open Iris71.Descent
variable{E Ω D ι:Type*} [Field E][Field Ω][Field D]
variable[Algebra BaseField Ω][Algebra BaseField E][Algebra Ω E][IsScalarTower BaseField Ω E]
variable[Algebra RatZ E][IsScalarTower BaseField RatZ E]
variable{y:Fin 3→E}{S:Set (Fin 3 →₀ ℕ)}{n H:ℕ}
variable{V A:Submodule BaseField Poly4}{t:Finset ι}
def Recorded(y:Fin 3→E)(V:Submodule BaseField Poly4):=
 V.map (aeval (coords y)).toLinearMap
def Census(y:Fin 3→E)(V A:Submodule BaseField Poly4)
  (H n:ℕ)(t:Finset ι)(g:ι→ Poly4 →ₐ[BaseField] BaseField):Prop:=
 ∀d, ∀u⊆t,3*H+d*n+1≤u.card→ ∀f∈V^3*A^d,
  (∀i∈u,g i f=0)→aeval (coords y) f=0
theorem from_census[Normal BaseField Ω]{b:Fin n→E}(h0:Transcendental BaseField (y 0))
  (hn:0<n)(hn':n<p7000)(hV:V.FG)(h1:(1:Poly4)∈V)
  (hA:A.FG)(ha:(1:Poly4)∈A)(hx:MvPolynomial.X 3∈A)
  (hy:∀i,y i∈Recorded y V)(hi:∀x∈Recorded y V,x∈image y S)
  (hb:LinearIndependent RatZ b)(hm:∀i,b i∈Recorded y V)
  (hs:Free Ω (seed E) (Recorded y V) n)(hu:Tight Ω (seed E) ((Recorded y V)^2) n)
  {g:ι→ Poly4 →ₐ[BaseField] BaseField}(hc:Census y V A H n t g):
  t.card≤6*H∨Ready Ω y S:=by
 by_cases hl:t.card≤6*H
 · exact .inl hl
 right
 let m:=3*H/n+1
 obtain⟨hle,hlt⟩:=segment_choice H hn
 have ht:3*H+(m-1)*n+1≤t.card:=Nat.succ_le_of_lt (hle.trans_lt (lt_of_not_ge hl))
 have hg:=rank_window (aeval (coords y)) g hV hA ha hx ht (hc (m-1))
 rw[MvPolynomial.aeval_X] at hg
 have h1':(1:E)∈Recorded y V:=⟨1,h1,map_one (aeval (coords y))⟩
 exact ready h0 hn' h1' (hV.map _) hy hi hb hm hs hu (Nat.succ_pos _)
  (lt_of_le_of_lt hg hlt)
variable[Algebra Ω D][Algebra D E][IsScalarTower Ω D E]
variable[Algebra RatZ D][IsScalarTower RatZ D E]
theorem from_basis[Normal BaseField Ω]{b:Fin n→E}(h0:Transcendental BaseField (y 0))
  (hn:0<n)(hn':n<p7000)(hV:V.FG)(h1:(1:Poly4)∈V)
  (hA:A.FG)(ha:(1:Poly4)∈A)(hx:MvPolynomial.X 3∈A)
  (hy:∀i,y i∈Recorded y V)(hi:∀x∈Recorded y V,x∈image y S)
  (hb:LinearIndependent D b)(hm:∀i,b i∈Recorded y V)
  (hgen:∀x∈(Recorded y V)^2,x∈span D (Set.range b))
  {d:D}(hs:algebraMap D E d=seed E)(hd:Transcendental Ω d)
  (hfrac:Fractions Ω D (seed E))
  {g:ι→ Poly4 →ₐ[BaseField] BaseField}(hc:Census y V A H n t g):
  t.card≤6*H∨Ready Ω y S:=by
 have hfree:=free_basis hd hb hm
 rw[hs] at hfree
 have hf:(Recorded y V).FG:=hV.map _
 exact from_census h0 hn hn' hV h1 hA ha hx hy hi (hb.restrict_scalars' RatZ) hm hfree
  (tight (hf.pow 2) hfrac hgen) hc
end
end Iris71.Physical
end
end

/- IrisPhysicalHeight -/
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Physical
open Module Submodule Atlas71.Multi Koala73.Geometry Quartz71.Census
open Koala7000.IsolatedJet22J (BaseField Poly4 RatZ)
open Koala7014.Bezout4Cap (Cap4 Chamber4 deg4Cap zero_mem_Support4Cap)
open MvPolynomial (aeval restrictSupport)
open Iris71.Height
variable{E Ω σ:Type*} [Field E][Field Ω][Finite σ][Infinite Ω]
variable[Algebra BaseField Ω][Algebra BaseField E][Algebra Ω E][IsScalarTower BaseField Ω E]
variable[Algebra RatZ E][IsScalarTower BaseField RatZ E]
variable{y:Fin 3→E}{S:Set (Fin 3 →₀ ℕ)}
variable{J:Ideal (MvPolynomial σ Ω)}{g:MvPolynomial σ Ω →ₐ[Ω] E}
local instance:Infinite BaseField:=
 Infinite.of_injective (algebraMap (Polynomial K1_14.L) BaseField)
  (IsFractionRing.injective (Polynomial K1_14.L) BaseField)
structure Chart(J:Ideal (MvPolynomial σ Ω)) (g:MvPolynomial σ Ω →ₐ[Ω] E)
  (y:Fin 3→E):Prop where
 vanish:∀x,x∈J↔g x=0
 small:dim J≤1
 linear:∀i,coords y i∈(standard σ Ω).map g.toLinearMap
theorem Chart.standard(c:Chart J g y):
  Realize (aeval (coords y)) g (Atlas71.Multi.standard (Fin 4) BaseField)
   (Atlas71.Multi.standard σ Ω):=by
 apply realize_standard
 · rw[map_one]
   exact⟨1,(standard_good σ Ω).1,map_one g⟩
 · intro i
   rw[MvPolynomial.aeval_X]
   exact c.linear i
theorem Ready.transfer(h:Ready Ω y S)(c:Chart J g y):
  dim (curve y)≤1∧ ∀U V,Good U→Good V→Realize (aeval (coords y)) g U V →
   mixed (curve y) [U]≤ mixed J [V]:=
 projection (fun _=>curve_iff y) c.vanish c.standard h.direct c.small
theorem Ready.cap(h:Ready Ω y S)(c:Chart J g y){s:Cap4}(hs:Chamber4 s)
  {V:Submodule Ω (MvPolynomial σ Ω)}(hv:Good V)
  (ht:Realize (aeval (coords y)) g (restrictSupport BaseField (flat s)) V):
  deg4Cap (curve y) s≤ mixed J [V]:=by
 obtain⟨hd,hm⟩:=h.transfer c
 rw[cap_four hd hs]
 exact hm _ _ (support_good (zero_mem_Support4Cap ..)) hv ht
theorem pole_zero{I:Ideal Poly4}{H:ℕ}(h:deg4Cap I (1,0,0,0)≤H):
  PoleBound I 0 H:=by
 intro D hC
 rw[Window.jet_weight hC (by unfold Chamber4;decide) Dp] at h
 unfold Window.weight Window.pole at h
 rw[←Bezoutian4Cap7014.poleDivOfSet_congr hC flat_single]
 exact_mod_cast h
theorem Ready.pole(h:Ready Ω y S)(c:Chart J g y)
  {V:Submodule Ω (MvPolynomial σ Ω)}(hv:Good V)(ht:y 0∈V.map g.toLinearMap)
  {H:ℕ}(hle:mixed J [V]≤H):PoleBound (curve y) 0 H:=by
 apply pole_zero
 apply LE.le.trans _ hle
 apply h.cap c (by unfold Chamber4;decide) hv
 apply realize_support
 rw[flat_single]
 rintro d (rfl|hd)
 · simp only[MvPolynomial.monomial_zero',map_one]
   exact⟨1,hv.1,map_one g⟩
 · rw[Set.mem_singleton_iff] at hd
   rw[hd,←MvPolynomial.X,MvPolynomial.aeval_X]
   exact ht
end Iris71.Physical
end
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height

/- IrisCurveProject -/
section
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Parameter
open MvPolynomial («X» C aeval aeval_X aeval_C)
open Iris71.Descent
variable{k Ω E σ:Type} [Field k][Field Ω][Field E][Algebra Ω E]
theorem direct_self(U:Submodule Ω E):Direct Ω U:=by
 intro g hg h
 apply(TensorProduct.lid Ω E).injective
 rw[map_zero]
 suffices (TensorProduct.lid Ω E) g=descend Ω Ω E g from this.trans h
 clear h hg
 induction g using TensorProduct.inductionOn with
 | tmul a b=>rw[TensorProduct.lid_tmul,descend_tmul]
 | add x y hx hy=>rw[map_add,map_add,hx,hy]
theorem varied_sub{R:Type} [CommRing R][Algebra k R](x:R)(c:k):
  varied k (x-algebraMap k R c)=varied k x:=by
 have hc (t:R):algebraMap k R c∈varied k t:=by
  rw[Algebra.algebraMap_eq_smul_one]
  exact smul_mem _ c (varied_good t).1
 apply le_antisymm
 · apply span_le.mpr
   rintro _ (rfl|hd)
   · exact(varied_good x).1
   · rw[Set.mem_singleton_iff] at hd
     rw[hd]
     exact sub_mem (subset_span (by simp)) (hc _)
 · apply span_le.mpr
   rintro _ (rfl|hd)
   · exact(varied_good _).1
   · rw[Set.mem_singleton_iff] at hd
     rw[hd]
     simpa[varied] using add_mem (subset_span (R:=k)
      (show x-algebraMap k R c∈({1,x-algebraMap k R c}: Set R) by simp)) (hc _)
variable[Infinite Ω][Algebra (FieldOf Ω) E][IsScalarTower Ω (FieldOf Ω) E]
variable{y:Fin 3→E}{v:Fin 4→E}
theorem degree_shifted(w:Ω)(hv:v= ![y 0,y 1,y 2,src E w])
  (hd:dim (RingHom.ker (aeval (R:=Ω) v))≤1):
  mixed (RingHom.ker (aeval (R:=Ω) v)) [varied Ω («X» 3 : MvPolynomial (Fin 4) Ω)] =
   finrank (FieldOf Ω) (aeval (R:=FieldOf Ω) y).range:=by
 let D:=FieldOf Ω
 let:Infinite D:=Infinite.of_injective _ (algebraMap Ω D).injective
 let G:=MvPolynomial (Fin 3) D
 let π:MvPolynomial (Fin 4) Ω →ₐ[Ω] G:=
  aeval ![«X» 0,«X» 1,«X» 2,algebraMap D G (parameter w)]
 let g:G →ₐ[D] E:=aeval y
 let J:=RingHom.ker g
 let z := fun _ : Fin 1 => («X» 3 - C w : MvPolynomial (Fin 4) Ω)
 have hz (i : Fin 1) : π (z i) = algebraMap D G (coeffMap Ω (Fin 1) («X» i)) := by
  rw[Subsingleton.elim i (0:Fin 1)]
  unfold π z
  rw[map_sub,aeval_X,aeval_C]
  change algebraMap D G (parameter w)-algebraMap Ω G w=_
  rw[parameter,map_add,←IsScalarTower.algebraMap_apply Ω D G,add_sub_cancel_right]
 have hπ (i : Fin 3) : ∃ j, π («X» j) = «X» i :=
  ⟨i.castSucc,by unfold π;rw[aeval_X];fin_cases i<;>rfl⟩
 have hg:(g.restrictScalars Ω).comp π=aeval v:=by
  ext i
  rw[AlgHom.comp_apply,hv,aeval_X]
  rw[aeval_X]
  change g _=_
  fin_cases i
  · exact aeval_X y 0
  · exact aeval_X y 1
  · exact aeval_X y 2
  · exact g.commutes (parameter w)
 have he:RingHom.ker (aeval (R:=Ω) v)=J.comap π:=by
  rw[←hg]
  rfl
 rw[he] at hd ⊢
 have hj:J.IsPrime:=RingHom.ker_isPrime _
 have hm:=fraction_model Ω (Fin 1)
 have hd':=project_dimension hm hz hπ hj (parameter_trdeg Ω (Fin 1))
 rw[Fintype.card_fin] at hd'
 have h0:dim J=0:=by omega
 have h:=project_mixed hm hz hπ hj (l:=[]) (by simp[ProperList])
  (by simpa only[List.length_append,directions_length,Fintype.card_fin,List.length_nil]
    using hd) h0.le
 rw[List.append_nil,List.map_nil,directions_single,zero_rank h0] at h
 change mixed (J.comap π) [varied Ω ((«X» 3 : MvPolynomial (Fin 4) Ω)-algebraMap Ω _ w)] = _ at h
 rw[varied_sub] at h
 exact h.trans (congrArg Nat.cast (Ideal.quotientKerEquivRange g).toLinearEquiv.finrank_eq)
end

/- IrisPointCut -/
section
open Module Atlas71 Atlas71.Multi Koala73.Geometry MvPolynomial
variable{k σ ι:Type} [Field k][Infinite k][Finite σ]
variable{I:Ideal (MvPolynomial σ k)}
variable{A:Submodule k (MvPolynomial σ k)}{f:MvPolynomial σ k}
variable{u:Finset ι}{z:ι→σ→k}
theorem point_cut(hp:I.IsPrime)(hd:dim I≤1)(hA:Good A)
  (hf:f∉I)(ha:f∈A)(hi:Function.Injective z)
  (hu:∀i∈u, ∀a∈I,aeval (z i) a=0)(hz:∀i∈u,aeval (z i) f=0):
  (u.card:ℚ)≤ mixed I [A]:=by
 classical
 let P:ι→Ideal _:=fun i=>RingHom.ker (aeval (R:=k) (z i))
 have hi':Function.Injective P:=by
  intro i j h
  apply hi
  funext a
  have hh:MvPolynomial.X a-C (z j a)∈P i:=by
   rw[h]
   change aeval (R:=k) (z j) _=0
   simp
  change aeval (R:=k) (z i) _=0 at hh
  simpa[sub_eq_zero] using hh
 have hp' (i:ι):(P i).IsPrime:=RingHom.ker_isPrime _
 have ht (i:ι) (h:i∈u):I<P i:=
  lt_of_le_not_ge (fun _ ha=>hu i h _ ha) (fun hn=>hf (hn (hz i h)))
 rcases u.eq_empty_or_nonempty with he|⟨i,hi⟩
 · rw[he,Finset.card_empty,Nat.cast_zero]
   exact mixed_nonneg (by simpa[ProperList] using hA) hd
 have hd':dim I=0+1:=by
  have:=dim_strict hp (ht i hi) (hp' i).ne_top
  omega
 obtain⟨S,hS⟩:=proper_cut hp hf hd'
 have hs:u.image P⊆S.toFinset:=by
  intro Q h
  obtain⟨j,hj,rfl⟩:=Finset.mem_image.mp h
  apply List.mem_toFinset.mpr
  apply hS.full _ (hp' j) (ht j hj).le (hz j hj)
  have:=dim_strict hp (ht j hj) (hp' j).ne_top
  omega
 have hc:=(Finset.card_le_card hs).trans (List.toFinset_card_le S)
 rw[Finset.card_image_of_injective _ hi'] at hc
 have hm (s:List (Ideal (MvPolynomial σ k))) (hh:∀J∈s,1≤ mixed J []):
   (s.length:ℚ)≤(s.map (fun J=>mixed J [])).sum:=by
  induction s with
  | nil=>simp
  | cons a l ih=>
   have:=hh a (by simp)
   have h':=ih (fun _ h=>hh _ (List.mem_cons_of_mem _ h))
   rw[List.length_cons,Nat.cast_succ,List.map_cons,List.sum_cons,add_comm]
   exact add_le_add this h'
 refine le_trans (Nat.cast_le.mpr hc) (le_trans (hm S ?_) ?_)
 · intro J hj
   obtain⟨h₁,_,_,h₂⟩:=hS.has _ hj
   exact zero_positive h₁ h₂
 · exact hS.globals [] A (by simp[ProperList]) rfl hA ha
end
end Iris71.Height
end
end

/- IrisPhysicalCut -/
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Physical
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Parameter
open Koala7000.IsolatedJet22J (BaseField Poly4 RatZ)
open MvPolynomial (aeval)
variable{Ω E σ ι:Type} [Field Ω][Infinite Ω][Field E][Finite σ]
variable[Algebra BaseField Ω][Algebra BaseField E][Algebra Ω E][IsScalarTower BaseField Ω E]
variable[Algebra RatZ E][IsScalarTower BaseField RatZ E]
variable{J:Ideal (MvPolynomial σ Ω)}{g:MvPolynomial σ Ω →ₐ[Ω] E}
variable{y:Fin 3→E}{V:Submodule BaseField Poly4}{B:Submodule Ω (MvPolynomial σ Ω)}
def extend(Ω:Type)[Field Ω][Algebra BaseField Ω]:
  Poly4 →ₐ[BaseField] MvPolynomial (Fin 4) Ω:=aeval MvPolynomial.X
omit [Infinite Ω] [Algebra RatZ E] [IsScalarTower BaseField RatZ E] in
theorem extend_apply(v:Fin 4→E)(f:Poly4):
  aeval (R:=Ω) v (extend Ω f)=aeval v f:=by
 have hh:((aeval (R:=Ω) v).restrictScalars BaseField).comp (extend Ω)=aeval v:=by
  ext i
  unfold extend
  rw[AlgHom.comp_apply,MvPolynomial.aeval_X,MvPolynomial.aeval_X]
  exact MvPolynomial.aeval_X (R:=Ω) v i
 exact DFunLike.congr_fun hh f
omit [Infinite Ω] [Finite σ] [IsScalarTower BaseField RatZ E] in
theorem realize_extend(h:Realize (aeval (coords y)) g V B):
  Realize (aeval (R:=Ω) (coords y)) g (liftSystem Ω (extend Ω) V) B:=by
 let a:=aeval (R:=Ω) (coords y)
 have hh:liftSystem Ω (extend Ω) V≤(B.map g.toLinearMap).comap a.toLinearMap:=by
  rw[liftSystem,span_le]
  rintro _ ⟨f,hf,rfl⟩
  change aeval (R:=Ω) (coords y) (extend Ω f)∈B.map g.toLinearMap
  rw[extend_apply]
  exact h f hf
 exact fun _ hf=>hh hf
omit [IsScalarTower BaseField RatZ E] in
theorem Chart.geometric(c:Chart J g y):
  let P:=RingHom.ker (aeval (R:=Ω) (coords y))
  dim P≤1∧ ∀U W,Good U→Good W →
   Realize (aeval (R:=Ω) (coords y)) g U W→mixed P [U]≤ mixed J [W]:=by
 apply projection (fun _=>RingHom.mem_ker) c.vanish _ (fun _ _=>direct_self _) c.small
 apply realize_standard
 · rw[map_one]
   exact⟨1,(standard_good σ Ω).1,map_one g⟩
 · intro i
   rw[MvPolynomial.aeval_X]
   exact c.linear i
variable[Algebra (FieldOf Ω) E][IsScalarTower Ω (FieldOf Ω) E]
def lifted(Ω:Type)[Field Ω][Algebra BaseField Ω](z:ι→Fin 4→BaseField)
  (i:ι):Fin 4→Ω:=algebraMap BaseField Ω ∘ z i
omit [Infinite Ω] in
theorem extend_point(z:ι→Fin 4→BaseField)(i:ι)(f:Poly4):
  aeval (R:=Ω) (lifted Ω z i) (extend Ω f) =
   algebraMap BaseField Ω (aeval (z i) f):=by
 rw[extend_apply]
 have hh:aeval (R:=BaseField) (lifted Ω z i) =
   (Algebra.ofId BaseField Ω).comp (aeval (z i)):=by
  ext a
  rw[AlgHom.comp_apply,MvPolynomial.aeval_X,MvPolynomial.aeval_X]
  rfl
 exact DFunLike.congr_fun hh f
omit [Infinite Ω] in
theorem lifted_injective{z:ι→Fin 4→BaseField}(hz:Function.Injective z):
  Function.Injective (lifted Ω z):=by
 intro i j hij
 apply hz
 funext a
 exact(algebraMap BaseField Ω).injective (congrFun hij a)
omit [IsScalarTower BaseField RatZ E] in
theorem Chart.census(c:Chart J g y){z:ι→Fin 4→BaseField}{t:Finset ι}
  {H n:ℕ}{w:Ω}(hw:seed E=src E w)
  (hz:Function.Injective z)
  (hP:∀i∈t, ∀f:MvPolynomial (Fin 4) Ω,aeval (coords y) f=0 →
   aeval (lifted Ω z i) f=0)
  (hV:Good V)(hB:Good B)(hv:Realize (aeval (coords y)) g V B)
  (hH:mixed J [B]≤H)(hn:finrank (FieldOf Ω) (aeval (R:=FieldOf Ω) y).range=n):
  Census y V (varied BaseField (MvPolynomial.X 3)) H n t (fun i=>aeval (z i)):=by
 intro d u hu hc f hf hf'
 let a:=aeval (R:=Ω) (coords y)
 let P:=RingHom.ker a
 let W:=liftSystem Ω (extend Ω) V
 let Zwin:=varied Ω (MvPolynomial.X 3:MvPolynomial (Fin 4) Ω)
 have hW:Good W:=hV.change_system Ω _
 have hZ:Good Zwin:=varied_good _
 obtain⟨hd,hm⟩:=c.geometric
 have hh:mixed P [W]≤H:=le_trans (hm _ _ hW hB (realize_extend hv)) hH
 have hs:mixed P [Zwin]=n:=by
  rw[←hn]
  apply degree_shifted w _ hd
  unfold coords
  rw[hw]
 have hf₀:extend Ω f∈W^3*Zwin^d:=by
  have h:=change_mem Ω (extend Ω) hf
  have he:liftSystem Ω (extend Ω) (varied BaseField (MvPolynomial.X 3))=Zwin:=by
   rw[varied,change_span,Set.image_insert_eq,Set.image_singleton,map_one]
   unfold extend
   rw[MvPolynomial.aeval_X]
   rfl
  rw[change_mul,change_pow,change_pow,he] at h
  exact h
 by_contra hnz
 have hnz':extend Ω f∉P:=by
  change ¬ a (extend Ω f)=0
  rw[show a _=_ from extend_apply (Ω:=Ω) (coords y) f]
  exact hnz
 have hh':=point_cut (u:=u) (RingHom.ker_isPrime a) hd ((hW.pow 3).mul (hZ.pow d))
  hnz' hf₀ (lifted_injective (Ω:=Ω) hz)
  (fun i hi _ h=>hP i (hu hi) _ h) (fun i hi=>by rw[extend_point,hf' i hi,map_zero])
 have hl:ProperList ([]:List (Submodule Ω (MvPolynomial (Fin 4) Ω))):=by simp[ProperList]
 rw[mixed_mul hl hd (hW.pow 3) (hZ.pow d),mixed_pow hl hd hW,mixed_pow hl hd hZ,hs] at hh'
 have hu':(3:ℚ)*H+d*(n:ℚ)+1≤u.card:=by exact_mod_cast hc
 norm_num at hh'
 linarith
end Iris71.Physical
end
end

/- IrisPhysicalChart -/
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Physical
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Height
open Koala7000.IsolatedJet22J (BaseField Poly4 RatZ)
open MvPolynomial (aeval)
variable{Ω E σ ι:Type} [Field Ω][Field E][Finite σ]
variable[Algebra BaseField Ω][Algebra BaseField E][Algebra Ω E][IsScalarTower BaseField Ω E]
variable[Algebra RatZ E][IsScalarTower BaseField RatZ E]
variable{J:Ideal (MvPolynomial σ Ω)}{g:MvPolynomial σ Ω →ₐ[Ω] E}
variable{y:Fin 3→E}{B:Submodule Ω (MvPolynomial σ Ω)}
variable{z:ι→Fin 4→BaseField}{t:Finset ι}
structure Data(J:Ideal (MvPolynomial σ Ω)) (g:MvPolynomial σ Ω →ₐ[Ω] E)
  (y:Fin 3→E)(z:ι→Fin 4→BaseField)(t:Finset ι)
  : Prop extends Chart J g y where
 injective:Function.Injective z
 samples:∀i∈t, ∀f:MvPolynomial (Fin 4) Ω,aeval (coords y) f=0 →
   aeval (lifted Ω z i) f=0
omit [IsScalarTower BaseField RatZ E] [Algebra BaseField E] [IsScalarTower BaseField Ω E] in
theorem Data.of_projection(h:∀f,f∈J↔g f=0)(hd:dim J≤1)
  (v:Fin 4→MvPolynomial σ Ω)(hv:∀i,g (v i)=coords y i)
  (hl:∀i,v i∈standard σ Ω)(hz:Function.Injective z)
  (p:ι→σ→Ω)(hp:∀i∈t, ∀f∈J,aeval (p i) f=0)
  (hr:∀i∈t, ∀j,aeval (p i) (v j)=lifted Ω z i j):Data J g y z t:=by
 have hh:g.comp (aeval v)=aeval (coords y):=by
  ext i
  rw[AlgHom.comp_apply,MvPolynomial.aeval_X,MvPolynomial.aeval_X,hv]
 refine⟨⟨h,hd,fun i=>⟨v i,hl i,hv i⟩⟩,hz,?_⟩
 intro i hi f hf
 have h':(aeval (R:=Ω) (p i)).comp (aeval v)=aeval (lifted Ω z i):=by
  ext j
  rw[AlgHom.comp_apply,MvPolynomial.aeval_X,MvPolynomial.aeval_X,hr i hi]
 rw[←h',AlgHom.comp_apply]
 apply hp i hi
 rw[h,←AlgHom.comp_apply g,hh]
 exact hf
theorem Data.evaluation(h:Data J g y z t):
  ∀i∈t, ∀f∈curve y,MvPolynomial.eval (z i) f=0:=by
 intro i hi f hf
 have hh:=h.samples i hi (extend Ω f) (by rw[extend_apply];exact(curve_iff y).mp hf)
 rw[extend_point,map_eq_zero_iff _ (algebraMap BaseField Ω).injective] at hh
 exact hh
end Iris71.Physical
end
end

/- IrisGeoCharts -/
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Atlas71.Multi Koala73.Geometry Iris71.Physical Iris71.Parameter
open MvPolynomial (aeval)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Quartz71.Curve (Keep point4)
open Quartz71.Census (rectPoint)
open Koala7000.IsolatedJet22J (RatZ)
open Soft.Twist (σ)
variable{J:Ideal R}{E:Type} [Field E][Algebra Ω E]
variable{f:R →ₐ[Ω] E}{w:K}{G:Decoders}{Γ:Finset K}
def jet(f:R →ₐ[Ω] E)(keep:Keep):Fin 3→E:=
 ![f (MvPolynomial.X 0),if keep.first then f (MvPolynomial.X 1) else 0,
  if keep.second then f (MvPolynomial.X 2) else 0]
def conjugate(f:R →ₐ[Ω] E)(w:K):=
 f (MvPolynomial.X 4)+algebraMap Ω E (label (σ w))
def pair(f:R →ₐ[Ω] E)(w:K):Fin 3→E:=
 ![f (MvPolynomial.X 0),conjugate f w,0]
theorem conjugate_trans(hf:∀x,x∈J↔f x=0)(ht:Nonconstant J 4)(w:K):
  Transcendental Ω (conjugate f w):=by
 intro ha
 have hx:=ha.sub (isAlgebraic_algebraMap (A:=E) (label (σ w)))
 apply coordinate_trans hf ht
 simpa only[conjugate,add_sub_cancel_right] using hx
variable[Algebra (Generic 1) E][IsScalarTower Ω (Generic 1) E]
theorem Fibre.shift(hf:Fibre J f)(w:K):
  f (MvPolynomial.X 3+MvPolynomial.C (label w))=src E (label w):=by
 rw[map_add,hf.seed,src_eq]
 exact congrArg (_ + ·) (f.commutes _)
variable[Algebra RatZ E]
theorem Fibre.jet_data(hf:Fibre J f)(hd:dim J≤1)(hz:On G w J Γ)
  (hs:Physical.seed E=src E (label w))(keep:Keep):
  Data J f (jet f keep) (point4 keep G) Γ:=by
 apply Data.of_projection hf.vanish hd (jetMap keep w) _ (jet_linear w keep)
  (jet_injective G keep) (point G w) hz (fun z _=>jet_actual G w z keep)
 intro i
 fin_cases i
 · rfl
 · by_cases h:keep.first=true<;>simp[jetMap,Physical.coords,jet,h]
 · by_cases h:keep.second=true<;>simp[jetMap,Physical.coords,jet,h]
 · exact(hf.shift w).trans hs.symm
theorem Fibre.rect_data(hf:Fibre J f)(hd:dim J≤1)(hz:On G w J Γ)
  (hs:Physical.seed E=src E (label w)):
  Data J f (pair f w) (rectPoint G) Γ:=by
 apply Data.of_projection hf.vanish hd (rectMap w) _ (rect_linear w)
  (rect_injective G) (point G w) hz (fun z _=>rect_actual G w z)
 intro i
 fin_cases i
 · rfl
 · change f (MvPolynomial.X 4+MvPolynomial.C (label (σ w)))=conjugate f w
   rw[map_add,conjugate]
   exact congrArg (_ + ·) (f.commutes _)
 · exact map_zero f
 · exact(hf.shift w).trans hs.symm
end Iris71.Geo
end
end

/- IrisPhysicalProject -/
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Physical
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Parameter
open Koala7000.IsolatedJet22J (BaseField Poly4 RatZ p7000)
open MvPolynomial (aeval)
variable{Ω E σ ι D:Type} [Field Ω][Infinite Ω][Field E][Finite σ][Field D]
variable[Algebra BaseField Ω][Algebra BaseField E][Algebra Ω E][IsScalarTower BaseField Ω E]
variable[Algebra RatZ E][IsScalarTower BaseField RatZ E]
variable{J:Ideal (MvPolynomial σ Ω)}{g:MvPolynomial σ Ω →ₐ[Ω] E}
variable{y:Fin 3→E}{V:Submodule BaseField Poly4}{B:Submodule Ω (MvPolynomial σ Ω)}
variable{S:Set (Fin 3 →₀ ℕ)}
theorem recorded_range(D:Type)[Field D][Algebra D E][Algebra RatZ D][IsScalarTower RatZ D E]
  (y:Fin 3→E)(V:Submodule BaseField Poly4):
  ∀x∈Recorded y V,x∈(aeval (R:=D) y).range:=by
 let A:=(aeval (R:=D) y).range
 let A':=(A.restrictScalars RatZ).restrictScalars BaseField
 have hc (i:Fin 4):coords y i∈A':=by
  fin_cases i
  · exact⟨MvPolynomial.X 0,MvPolynomial.aeval_X y 0⟩
  · exact⟨MvPolynomial.X 1,MvPolynomial.aeval_X y 1⟩
  · exact⟨MvPolynomial.X 2,MvPolynomial.aeval_X y 2⟩
  · exact(A.restrictScalars RatZ).algebraMap_mem (algebraMap (Polynomial BaseField) RatZ Polynomial.X)
 rintro _ ⟨f,_,rfl⟩
 exact aeval_mem A' _ hc f
variable[Algebra (FieldOf Ω) E][IsScalarTower Ω (FieldOf Ω) E]
variable[Algebra RatZ (FieldOf Ω)][IsScalarTower RatZ (FieldOf Ω) E][Module.Finite (FieldOf Ω) E]
theorem Chart.dichotomy [Normal BaseField Ω] (c:Chart J g y)
  {z:ι→Fin 4→BaseField} {t:Finset ι} {H:ℕ} {w:Ω} (hw:seed E=src E w)
  (hz:Function.Injective z)
  (hP : ∀ i∈t, ∀ f:MvPolynomial (Fin 4) Ω,aeval (coords y) f=0 →
   aeval (lifted Ω z i) f=0)
  (hV:Good V) (hB:Good B) (hv:Realize (aeval (coords y)) g V B)
  (hH:mixed J [B]≤H) (hn:finrank (FieldOf Ω) E<p7000)
  (h0:Transcendental BaseField (y 0))
  (hy : ∀ i,y i∈Recorded y V) (hi : ∀ x∈Recorded y V,x∈image y S)
  (hspan : ∀ p,aeval (R:=FieldOf Ω) y p∈span (FieldOf Ω) (Recorded y V:Set E)) :
  t.card≤6*H∨Ready Ω y S:=by
 let D:=FieldOf Ω
 let A:=(aeval (R:=D) y).range
 let U:=span D (Recorded y V:Set E)
 have ha:U=A.toSubmodule:=by
  apply le_antisymm
  · exact span_le.mpr (fun _ hx => recorded_range D y V _ hx)
  · rintro _ ⟨p,rfl⟩
    exact hspan p
 have hdim:finrank D A=finrank D U:=by rw [ha,Subalgebra.finrank_toSubmodule]
 obtain ⟨b,hb,hs,hl⟩:=exists_fun_fin_finrank_span_eq D (Recorded y V:Set E)
 have hp:0<finrank D U:=by rw [← hdim]; exact finrank_pos
 have hn':finrank D U<p7000:=(Submodule.finrank_le _).trans_lt hn
 have hg : ∀ x∈(Recorded y V)^2,x∈span D (Set.range b):=by
  intro x hx
  rw [hs]
  change x∈U
  rw [ha]
  rw [sq] at hx
  exact Submodule.mul_induction_on hx
   (fun _ h _ h' => A.mul_mem (recorded_range D y V _ h) (recorded_range D y V _ h'))
   (fun _ _ h h' => A.add_mem h h')
 have hf:=fractions (E:=E) w
 rw [← hw] at hf
 have hZ:=varied_good (K:=BaseField) (MvPolynomial.X 3:Poly4)
 exact from_basis (D:=D) (Ω:=Ω) h0 hp hn' (Module.Finite.iff_fg.mp hV.2) hV.1
  (Module.Finite.iff_fg.mp hZ.2) hZ.1 (subset_span (by simp)) hy hi hl hb hg
  hw.symm (trans w) hf (c.census hw hz hP hV hB hv hH hdim)
end Iris71.Physical
end
end

/- IrisPhysicalSupport -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Physical
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Height
open Koala7000.IsolatedJet22J (BaseField Poly4 RatZ)
open Bezoutian3Cap7000 (embed3 proj3 toPoly3Z_monomial_embed3)
open Koala7014.Bezout4Cap (Cap4 Support4Cap Support4Cap3)
open Quartz71.Census (Slice Rectangle)
open MvPolynomial (aeval monomial restrictSupport)
def window(S:Set (Fin 3 →₀ ℕ)):Submodule BaseField Poly4:=
 restrictSupport BaseField (embed3 '' S)
def value{E:Type} [Field E](y:Fin 3→E)(m:Fin 3 →₀ ℕ):=
 y 0^m 0*y 1^m 1*y 2^m 2
def space{E:Type} [Field E](D:Type)[Field D][Algebra D E]
  (y:Fin 3→E)(S:Set (Fin 3 →₀ ℕ)):Submodule D E:=span D (value y '' S)
variable{E D:Type} [Field E][Field D][Algebra D E]
variable{S:Set (Fin 3 →₀ ℕ)}{y:Fin 3→E}
theorem eval_jet(D:Type)[Field D][Algebra D E](y:Fin 3→E)(m:Fin 3 →₀ ℕ):
  aeval y (monomial m (1:D))=value y m:=by
 rw[MvPolynomial.monomial_eq,map_one,one_mul,Finsupp.prod_fintype _ _ (fun _=>pow_zero _),
  Fin.prod_univ_three,map_mul,map_mul,map_pow,map_pow,map_pow]
 simp[value]
theorem window_good(h₀:0∈S)(h:S.Finite):Good (window S):=by
 let:Finite (embed3 '' S):=(h.image _).to_subtype
 exact support_good ⟨0,h₀,by simp[embed3]⟩
theorem slice_flat(s:Cap4):embed3 '' Slice s=flat s:=by
 ext m
 constructor
 · rintro ⟨a,ha,rfl⟩
   simp[flat,Support4Cap,embed3]
   simpa[Quartz71.Census.Slice,Support4Cap3] using ha
 · intro hm
   obtain⟨h₀,h₁,h₂,h₃,h₄⟩:=hm
   refine⟨proj3 m,?_,?_⟩
   · simpa[Quartz71.Census.Slice,Support4Cap3,proj3] using And.intro h₁ (And.intro h₂ (And.intro h₃ h₄))
   · ext i
     fin_cases i<;>simp[embed3,proj3]<;>omega
variable[Algebra BaseField E][Algebra RatZ E][IsScalarTower BaseField RatZ E]
theorem window_eval(y:Fin 3→E)(m:Fin 3 →₀ ℕ):
  aeval (coords y) (monomial (embed3 m) (1:BaseField))=value y m:=by
 rw[←eval,toPoly3Z_monomial_embed3,eval_jet]
theorem record_eq(y:Fin 3→E)(S:Set (Fin 3 →₀ ℕ)):
  Recorded y (window S)=space BaseField y S:=by
 rw[Recorded,window,MvPolynomial.restrictSupport_eq_span,Submodule.map_span,
  Set.image_image,Set.image_image,space]
 simp only[AlgHom.toLinearMap_apply,window_eval]
theorem image_eq(y:Fin 3→E)(S:Set (Fin 3 →₀ ℕ)):
  image y S=space RatZ y S:=by simp only[image,eval_jet,space]
theorem record_image(y:Fin 3→E)(S:Set (Fin 3 →₀ ℕ)):
  ∀x∈Recorded y (window S),x∈image y S:=by
 rw[record_eq,image_eq]
 exact fun _ hx=>(span_le_restrictScalars (R:=BaseField) (S:=RatZ) _) hx
theorem record_coords(h:∀i,y i=0∨Finsupp.single i 1∈S):
  ∀i,y i∈Recorded y (window S):=by
 intro i
 rcases h i with he|hi
 · rw[he];exact zero_mem _
 · rw[record_eq]
   apply subset_span
   exact⟨_,hi,by fin_cases i<;>simp[value]⟩
variable[Algebra RatZ D][IsScalarTower RatZ D E]
theorem record_span(h:∀p,aeval (R:=D) y p∈space D y S):
  ∀p,aeval (R:=D) y p∈span D (Recorded y (window S):Set E):=by
 rw[record_eq,space]
 let:Algebra BaseField D:=((algebraMap RatZ D).comp (algebraMap BaseField RatZ)).toAlgebra
 let:IsScalarTower BaseField D E:=IsScalarTower.of_algebraMap_eq fun x=>by
  rw[IsScalarTower.algebraMap_apply BaseField RatZ E,IsScalarTower.algebraMap_apply RatZ D E]
  rfl
 rw[span_span_of_tower]
 exact h
end Iris71.Physical
end
end
section
set_option maxHeartbeats 1500000

/- IrisPhysicalSwap -/
section
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Physical
open Module Submodule Koala7000.IsolatedJet22J Quartz71.Census
open MvPolynomial (aeval monomial rename renameEquiv)
open Iris71.Descent
variable{E Ω σ:Type*} [Field E][Field Ω][Finite σ][Infinite Ω]
variable[Algebra BaseField Ω][Algebra BaseField E][Algebra Ω E][IsScalarTower BaseField Ω E]
variable[Algebra RatZ E][IsScalarTower BaseField RatZ E]
variable{S:Set (Fin 3 →₀ ℕ)}
variable{J:Ideal (MvPolynomial σ Ω)}{g:MvPolynomial σ Ω →ₐ[Ω] E}
variable(y:Fin 3→E)
def s3:Equiv.Perm (Fin 3):=Equiv.swap 0 1
def s4:Equiv.Perm (Fin 4):=Equiv.swap 0 1
def flipped:Fin 3→E:=y ∘ s3
theorem flipped_coords:coords (flipped y)=coords y ∘ s4:=by
 funext i
 fin_cases i<;>rfl
def exchange:Poly3Z ≃ₐ[RatZ] Poly3Z:=renameEquiv RatZ s3
theorem exchange_ideal:
  (curve (flipped y)).map toPoly3Z =
   ((curve y).map toPoly3Z).map (exchange:Poly3Z →+* Poly3Z):=by
 rw[generic,generic]
 refine Eq.trans ?_ (Ideal.map_comap_of_equiv (I:=RingHom.ker (aeval (R:=RatZ) y))
  exchange.toRingEquiv).symm
 ext p
 rw[Ideal.mem_comap,RingHom.mem_ker,RingHom.mem_ker]
 change aeval (flipped y) p=0↔aeval y (rename s3.symm p)=0
 rw[MvPolynomial.aeval_rename]
 rfl
def swapPayload:Payload y ≃ₐ[RatZ] Payload (flipped y):=
 Ideal.quotientEquivAlg _ _ exchange (exchange_ideal y)
theorem swap_payload_mk(p:Poly3Z):
  swapPayload y (Ideal.Quotient.mk _ p) =
  Ideal.Quotient.mk _ (rename s3 p):=rfl
theorem spans_all:Spans (curve y) Set.univ:=by
 apply spans
 intro p
 rw[MvPolynomial.as_sum p,map_sum]
 apply sum_mem
 intro d hd
 have he:monomial d (p.coeff d)=p.coeff d•(monomial d (1:RatZ)):=
  by simp[MvPolynomial.smul_monomial]
 rw[he,map_smul]
 exact smul_mem _ _ (subset_span ⟨d,Set.mem_univ _,rfl⟩)
variable{y}
theorem flip_core(hc:Core (curve y))(ht:Transcendental BaseField (y 1)):
  Core (curve (flipped y)):=by
 letI:=hc.fin_over_z
 let e:=swapPayload y
 have he:=e.toLinearEquiv.finrank_eq
 have hf:Module.Finite RatZ (Payload (flipped y)):=
  Module.Finite.of_surjective e.toLinearMap e.surjective
 have hp:1≤finrank RatZ (Payload (flipped y)):=hc.deg_pos.trans_eq he
 have hn:finrank RatZ (Payload (flipped y))<p7000:=he.symm.trans_lt hc.deg_lt_p
 refine⟨?_,dom _ seed_transcendental,dom _ ht,hf,hp,hn⟩
 letI:=RingHom.ker_isPrime (aeval (R:=RatZ) (flipped y))
 exact Ideal.comap_isPrime _ _
theorem Ready.flip(h:Ready Ω y S)(ht:Transcendental BaseField (y 1)):
  Ready Ω (flipped y) Set.univ:=by
 refine⟨flip_core h.core ht,spans_all _,?_⟩
 intro V hv
 apply Direct.mono (h.direct _ (hv.map (rename s4).toLinearMap))
 rintro _ ⟨p,hp,rfl⟩
 refine⟨_,⟨p,hp,rfl⟩,?_⟩
 change aeval (coords y) (rename s4 p)=aeval (coords (flipped y)) p
 rw[MvPolynomial.aeval_rename,flipped_coords]
theorem Chart.flip(h:Chart J g y):Chart J g (flipped y):=
 ⟨h.vanish,h.small,fun i=>by rw[flipped_coords];exact h.linear (s4 i)⟩
end Iris71.Physical
end
end

/- IrisPhysicalPlaces -/
section
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Physical
open Module Submodule Koala7000.IsolatedJet22J Quartz71.Census
open K1_14 (L)
open CurveRR7000 CurveRRConst7000 CurveFiberDeg7000 TameJung7000 Bezoutian4Cap7014
open Bezoutian3Cap7000 (baseFieldEquivRatFunc toPoly3Z_X_lt)
variable{C:Ideal Poly4}{a d:ℕ}
abbrev FieldX(hC:Witness C a):=FiberX L (CurveK4 C hC)
def underlying(hC:Witness C a):FieldX hC ≃+* (Poly3Z ⧸ C.map toPoly3Z):=
 (toFX L (CurveK4 C hC)).symm.trans (CurveK4.ringEquivQuot C hC)
theorem underlying_base(hC:Witness C a)(r:BaseField):
  underlying hC (algebraMap (RatFunc L) (FieldX hC) (baseFieldEquivRatFunc r)) =
   algebraMap RatZ (Poly3Z ⧸ C.map toPoly3Z) (algebraMap BaseField RatZ r):=by
 rw[←evalFX_C]
 change CurveK4.ringEquivQuot C hC (CurveK4.fromPoly4 C hC (MvPolynomial.C r))=_
 rw[CurveK4.fromPoly4_C]
 rfl
theorem underlying_coord(hC:Witness C a)(i:Fin 3):
  underlying hC (evalFX hC (MvPolynomial.X i.castSucc)) =
   Ideal.Quotient.mk _ (MvPolynomial.X i):=by
 change Ideal.Quotient.mk _ (toPoly3Z (MvPolynomial.X i.castSucc))=_
 rw[toPoly3Z_X_lt]
variable{E:Type*} [Field E][Algebra RatZ E][Algebra BaseField E]
variable[IsScalarTower BaseField RatZ E]{y:Fin 3→E}
variable(hc:Witness (curve y) a)(hd:Witness (curve (flipped y)) d)
def exchangeFX:FieldX hc ≃ₐ[RatFunc L] FieldX hd where
 __:=((underlying hc).trans (swapPayload y).toRingEquiv).trans (underlying hd).symm
 commutes' r:=by
  obtain⟨u,rfl⟩:=baseFieldEquivRatFunc.surjective r
  apply(underlying hd).injective
  change underlying hd ((underlying hd).symm (swapPayload y (underlying hc (algebraMap (RatFunc L) (FieldX hc) (baseFieldEquivRatFunc u)))))=_
  rw[RingEquiv.apply_symm_apply,underlying_base,underlying_base,AlgEquiv.commutes]
theorem exchangeFX_coordinate:
  exchangeFX hc hd (evalFX hc (MvPolynomial.X 1))=evalFX hd (MvPolynomial.X 0):=by
 apply(underlying hd).injective
 change underlying hd ((underlying hd).symm (swapPayload y
  (underlying hc (evalFX hc (MvPolynomial.X (Fin.castSucc 1)))))) =
   underlying hd (evalFX hd (MvPolynomial.X (Fin.castSucc 0)))
 rw[RingEquiv.apply_symm_apply,underlying_coord,underlying_coord,swap_payload_mk,
  MvPolynomial.rename_X]
 rfl
end Iris71.Physical
end
end
end

/- IrisPhysicalPole -/
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 17000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Physical
open Module Submodule Koala7000.IsolatedJet22J Quartz71.Census
open K1_14 (L)
open CurveRR7000 CurveRRConst7000 CurveFiberDeg7000 TameJung7000 Bezoutian4Cap7014
variable{C:Ideal Poly4}{a d:ℕ}
def simple(hc:Witness C a)(i:Fin 4):=
 poleDivOfSet hc ({0,Finsupp.single i 1}:Set (Fin 4 →₀ ℕ))
theorem simple_at(hc:Witness C a)(i:Fin 4)(v:Place (RatFunc L) (FieldX hc)):
  simple hc i v =
   ((max 0 (-Place.ord (RatFunc L) (FieldX hc) v (evalFX hc (MvPolynomial.X i)))).toNat:ℤ):=by
 classical
 let S:=({0,Finsupp.single i 1}:Set (Fin 4 →₀ ℕ))
 have hs:S.toFinite.toFinset={0,Finsupp.single i 1}:=by ext;simp[S]
 have ho:Place.ord (RatFunc L) (FieldX hc) v 1=0:=by simp[Place.ord]
 unfold simple
 rw[poleDivOfSet_apply,hs,Finset.sup_insert,Finset.sup_singleton]
 simp[MvPolynomial.monomial_zero',MvPolynomial.X,ho]
variable{E:Type*} [Field E][Algebra RatZ E][Algebra BaseField E]
variable[IsScalarTower BaseField RatZ E]{y:Fin 3→E}
theorem simple_swap(hc:Witness (curve y) a)(hd:Witness (curve (flipped y)) d):
  Divisor.deg (RatFunc L) (FieldX hd) (simple hd 0) =
  Divisor.deg (RatFunc L) (FieldX hc) (simple hc 1):=by
 obtain⟨e,_,ho,he⟩:=exists_place_equiv_of_ringEquiv (exchangeFX hc hd)
 have hv (P:Place (RatFunc L) (FieldX hc)):simple hd 0 (e P)=simple hc 1 P:=by
  rw[simple_at,simple_at,←exchangeFX_coordinate hc hd,ho]
 have hs:(simple hd 0).support=(simple hc 1).support.map e.toEmbedding:=by
  ext Q
  simp only[Finsupp.mem_support_iff,Finset.mem_map,Equiv.toEmbedding_apply]
  constructor
  · intro h
    refine⟨e.symm Q,?_,e.apply_symm_apply Q⟩
    rwa[←hv,e.apply_symm_apply]
  · rintro ⟨P,hP,rfl⟩
    rwa[hv]
 unfold Divisor.deg
 rw[Finsupp.sum,Finsupp.sum,hs,Finset.sum_map]
 exact Finset.sum_congr rfl fun P _=>by simp only[Equiv.toEmbedding_apply,hv,he]
variable{Ω σ:Type*} [Field Ω][Finite σ][Infinite Ω]
variable[Algebra BaseField Ω][Algebra Ω E][IsScalarTower BaseField Ω E]
variable{S:Set (Fin 3 →₀ ℕ)}
variable{J:Ideal (MvPolynomial σ Ω)}{g:MvPolynomial σ Ω →ₐ[Ω] E}
open Atlas71.Multi
theorem Ready.pole_one(h:Ready Ω y S)(c:Chart J g y)
  (ht:Transcendental BaseField (y 1))
  {V:Submodule Ω (MvPolynomial σ Ω)}(hv:Good V)(hx:y 1∈V.map g.toLinearMap)
  {H:ℕ}(hle:mixed J [V]≤H):PoleBound (curve y) 1 H:=by
 have h':=h.flip ht
 obtain⟨d,hd⟩:=h'.core.witness
 have hp:=h'.pole c.flip hv hx hle d hd
 intro a hc
 exact(simple_swap hc hd).symm.trans_le hp
end Iris71.Physical
end
end
section
set_option maxHeartbeats 1750000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Physical
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Parameter
open Koala7000.IsolatedJet22J (BaseField Poly4 RatZ p7000)
open Koala7014.Bezout4Cap (Cap4 Chamber4 Support4Cap3 Support4Cap3_finite zero_mem_Support4Cap3)
open Koala7014.IsolatedJet22J (lamMode1 Kcost1)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Quartz71.Curve (Keep Admissible point4)
open Quartz71.Census (Rectangle rectPoint)
open MvPolynomial (aeval)
variable{Ω E σ:Type} [Field Ω][Infinite Ω][Field E][Finite σ]
variable[Algebra BaseField Ω][Algebra BaseField E][Algebra Ω E][IsScalarTower BaseField Ω E]
variable[Algebra RatZ E][IsScalarTower BaseField RatZ E][Normal BaseField Ω]
variable{J:Ideal (MvPolynomial σ Ω)}{g:MvPolynomial σ Ω →ₐ[Ω] E}
variable{y:Fin 3→E}{W:Submodule Ω (MvPolynomial σ Ω)}
variable{S:Set (Fin 3 →₀ ℕ)}
variable[Algebra (FieldOf Ω) E][IsScalarTower Ω (FieldOf Ω) E]
variable[Algebra RatZ (FieldOf Ω)][IsScalarTower RatZ (FieldOf Ω) E][Module.Finite (FieldOf Ω) E]
variable{r:I→K}{G F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}

/- IrisPhysicalPrice -/
section
theorem Data.alternative{z:K→Fin 4→BaseField}(c:Data J g y z Γ)
  {v:Ω}(hv:seed E=src E v)(hn:finrank (FieldOf Ω) E<p7000)
  (h0:Transcendental BaseField (y 0))
  (hS:0∈S)(hf:S.Finite)(hy:∀i,y i=0∨Finsupp.single i 1∈S)
  (hW:Good W)(hw:∀m∈S,value y m∈W.map g.toLinearMap)
  (hspan:∀p,aeval (R:=FieldOf Ω) y p∈space (FieldOf Ω) y S):
  (Γ.card:ℚ)≤6*mixed J [W]∨Ready Ω y S:=by
 have he:Realize (aeval (coords y)) g (window S) W:=by
  apply realize_support
  rintro _ ⟨m,hm,rfl⟩
  rw[window_eval]
  exact hw _ hm
 have hh:mixed J [W]=((symbol J [W]).toNat:ℚ):=by
  have hh:=symbol_lower (l:=[W]) (I:=J) (by simpa[ProperList] using hW) c.small
  unfold mixed
  rw[←Int.cast_natCast,Int.toNat_of_nonneg hh]
 rcases c.toChart.dichotomy hv c.injective c.samples (window_good hS hf) hW he hh.le hn h0
  (record_coords hy) (record_image y S) (record_span hspan) with hl|hr
 · left;rw[hh];exact_mod_cast hl
 · exact .inr hr
theorem Data.jet{keep:Keep}{s:Cap4}(c:Data J g y (point4 keep G) Γ)
  (h:Quartz71.Input r G t B V F a w)(hΓ:Γ⊆t)
  {v:Ω}(hv:seed E=src E v)(hn:finrank (FieldOf Ω) E<p7000)
  (h0:Transcendental BaseField (y 0))
  (hk:Admissible keep s)(hch:Chamber4 s)(hp:1≤ s.1)
  (heps:1000*lamMode1 178363 (131071+(B.natDegree-a)) s<129*p7000)
  (hy:∀i,y i=0∨Finsupp.single i 1∈Quartz71.Census.Slice s)
  (hW:Good W)(hw:∀m∈Quartz71.Census.Slice s,value y m∈W.map g.toLinearMap)
  (hspan:∀p,aeval (R:=FieldOf Ω) y p∈space (FieldOf Ω) y (Quartz71.Census.Slice s)):
  (10000:ℚ)*Γ.card≤(Kcost1 178363 (131071+(B.natDegree-a)) s:ℚ)*mixed J [W]:=by
 rcases c.alternative hv hn h0 (zero_mem_Support4Cap3 ..) (Support4Cap3_finite ..) hy hW hw hspan
  with hl|hr
 · have hmin:(89000:ℚ)≤Kcost1 178363 (131071+(B.natDegree-a)) s:=by
    exact_mod_cast (le_max_left _ _:89000≤Kcost1 178363 (131071+(B.natDegree-a)) s)
   have hh:=mixed_nonneg (l:=[W]) (I:=J) (by simpa[ProperList] using hW) c.small
   linarith only[hl,hh,mul_le_mul_of_nonneg_right hmin hh]
 · have he:=h.spanning hΓ keep hk hch hp heps hr.core hr.spans c.evaluation
   push_cast at he
   refine he.trans (mul_le_mul_of_nonneg_left (hr.cap c.toChart hch hW ?_) (Nat.cast_nonneg _))
   apply realize_support
   rw[←slice_flat]
   rintro _ ⟨m,hm,rfl⟩
   rw[window_eval]
   exact hw _ hm
end

/- IrisPhysicalRect -/
section
open Atlas71 (pow_inc)
theorem rectangle_finite(d a:ℕ):(Rectangle d a).Finite:=by
 apply(Support4Cap3_finite (d+a) a 0 a).subset
 rintro m ⟨h₀,h₁,h₂⟩
 exact⟨by omega,by omega,by omega,by omega⟩
theorem mixed_nat(hW:Good W)(hd:dim J≤1):∃H:ℕ,mixed J [W]=H:=by
 have hh:=symbol_lower (l:=[W]) (I:=J) (by simpa[ProperList] using hW) hd
 refine⟨(symbol J [W]).toNat,?_⟩
 unfold mixed
 rw[←Int.cast_natCast,Int.toNat_of_nonneg hh]
theorem rectangle_system(d₁ b:ℕ){U T:Submodule Ω (MvPolynomial σ Ω)}
  (hd:dim J≤1)
  (hU:Good U)(hu:y 0∈U.map g.toLinearMap)(hT:Good T)(ht:y 1∈T.map g.toLinearMap):
  ∃M,Good M∧mixed J [M]=d₁*mixed J [U]+b*mixed J [T] ∧
   ∀m∈Rectangle d₁ b,value y m∈M.map g.toLinearMap:=by
 let M:=U^d₁*T^b
 have hm:Good M:=(hU.pow d₁).mul (hT.pow b)
 have hw (m:Fin 3 →₀ ℕ) (h:m∈Rectangle d₁ b):value y m∈M.map g.toLinearMap:=by
  obtain⟨d,e,f⟩:=h
  rw[value,f,pow_zero,mul_one]
  unfold M
  rw[Submodule.map_mul,Submodule.map_pow,Submodule.map_pow]
  have hu':(1:E)∈U.map g.toLinearMap:=⟨1,hU.1,map_one g⟩
  have ht':(1:E)∈T.map g.toLinearMap:=⟨1,hT.1,map_one g⟩
  exact mul_mem_mul (pow_inc hu' d (Submodule.pow_mem_pow _ hu _))
   (pow_inc ht' e (Submodule.pow_mem_pow _ ht _))
 refine⟨M,hm,?_,hw⟩
 have hh:ProperList ([]:List (Submodule Ω (MvPolynomial σ Ω))):=by simp[ProperList]
 unfold M
 rw[mixed_mul hh hd (hU.pow d₁) (hT.pow b),mixed_pow hh hd hU,
  mixed_pow hh hd hT]
theorem Data.rectangle{U T:Submodule Ω (MvPolynomial σ Ω)}{b:ℕ}
  (c:Data J g y (rectPoint G) Γ)(h:Quartz71.Input r G t B V F a w)(hΓ:Γ⊆t)
  {v:Ω}(hv:seed E=src E v)(hn:finrank (FieldOf Ω) E<p7000)(hb:1≤b)
  (h0:Transcendental BaseField (y 0))(h1:Transcendental BaseField (y 1))(h2:y 2=0)
  (hU:Good U)(hu:y 0∈U.map g.toLinearMap)(hT:Good T)(ht:y 1∈T.map g.toLinearMap)
  (hspan:∀p,aeval (R:=FieldOf Ω) y p∈space (FieldOf Ω) y (Rectangle 1000 b)):
  (10000:ℚ)*Γ.card≤89000*(1000*mixed J [U]+b*mixed J [T]):=by
 obtain⟨M,hm,he,hw⟩:=rectangle_system 1000 b c.small hU hu hT ht
 have hy (i:Fin 3):y i=0∨Finsupp.single i 1∈Rectangle 1000 b:=by
  fin_cases i
  · exact .inr (by simp[Rectangle])
  · exact .inr (by simp[Rectangle,hb])
  · exact .inl h2
 rcases c.alternative hv hn h0 (by simp[Rectangle]) (rectangle_finite 1000 b) hy hm hw hspan
  with hl|hr
 · rw[he] at hl
   norm_num at hl
   linarith only[hl,Nat.cast_nonneg (α:=ℚ) Γ.card]
 · obtain⟨H,hH⟩:=mixed_nat hU c.small
   obtain⟨n,hn⟩:=mixed_nat hT c.small
   rw[hH,hn]
   exact_mod_cast h.rectangle hΓ hr.core hr.spans (hr.pole c.toChart hU hu hH.le)
    (hr.pole_one c.toChart h1 hT ht hn.le) c.evaluation
end
end Iris71.Physical
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisCurveCost -/
section
noncomputable section
set_option maxHeartbeats 1250000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Height
open Module Submodule
variable{k L:Type*} [Field k][Field L][Algebra k L]
variable{A B U V W:Submodule k L}{d:ℕ}
def Efficient(A:Submodule k L)(d:ℕ)(V:Submodule k L):Prop:=
 finrank k ↥(A*V)≤finrank k V+d
def Minimizes(A:Submodule k L)(d:ℕ)(U:Submodule k L):Prop:=
 ∀V:Submodule k L,U≤V→V.FG→finrank k V+d≤finrank k ↥(A*V)
theorem Efficient.sup(h:Efficient A d V)(h':Efficient A d W)(ha:A.FG)
  (hv:V.FG)(hw:W.FG)(hm:Minimizes A d U)(h₀:U≤V)(h₁:U≤W):
  Efficient A d (V⊔W):=by
 let:=Module.Finite.iff_fg.mpr hv
 let:=Module.Finite.iff_fg.mpr hw
 have hi:=hm _ (le_inf h₀ h₁) (FG.of_finite (N:=V⊓W))
 have hs:=submodular ha hv hw
 have he:=finrank_sup_add_finrank_inf_eq V W
 unfold Efficient at *
 omega
theorem translate_rank{x:L}(hn:x≠0)(V:Submodule k L):
  finrank k ↥(span k {x}*V)=finrank k V:=by
 let f:=LinearMap.mulLeft k x
 have hh:span k {x}*V=V.map f:=by
  ext a
  exact mem_span_singleton_mul
 have hi:Function.Injective f:=fun _ _ he=>mul_left_cancel₀ hn he
 rw[hh]
 exact(Submodule.equivMapOfInjective f hi _).finrank_eq.symm
theorem Efficient.translate(h:Efficient A d V){x:L}(hn:x≠0):
  Efficient A d (span k {x}*V):=by
 unfold Efficient
 rw[mul_left_comm,translate_rank hn,translate_rank hn]
 exact h
theorem stable_aux(ha:A.FG)(hb:B.FG)(hu:U.FG)(hm:Minimizes A d U):
  ∃W:Submodule k L,W.FG∧U≤W ∧
   ∀V:Submodule k L,W≤V→V.FG→Efficient A d V→Efficient A d (V⊔B*V):=by
 induction B,hb using Submodule.fg_induction with
 | singleton x=>
  by_cases hx:x=0
  · refine⟨U,hu,le_rfl,fun V _ _ h=> ?_⟩
    simpa[hx] using h
  let «Y» := span k {x⁻¹} * U
  have hy : «Y».FG := (fg_span_singleton _).mul hu
  refine ⟨U ⊔ «Y»,hu.sup hy,le_sup_left,?_⟩
  intro V hv hf he
  apply he.sup (he.translate hx) ha hf ((fg_span_singleton _).mul hf) hm (le_trans le_sup_left hv)
  intro u hu
  have h₁ : x⁻¹*u ∈ «Y» := mul_mem_mul (mem_span_singleton_self _) hu
  have h₂:x⁻¹*u∈V:=hv (mem_sup_right h₁)
  simpa only[mul_inv_cancel_left₀ hx] using mul_mem_mul (mem_span_singleton_self x) h₂
 | sup B C hb hc ib ic=>
  obtain ⟨«Y»,hy,h₁,iy⟩ := ib
  obtain ⟨«Z»,hz,h₂,iz⟩ := ic
  refine ⟨«Y» ⊔ «Z»,hy.sup hz,le_trans h₁ le_sup_left,?_⟩
  intro V hv hf he
  have hv₁ : «Y» ≤ V := le_trans le_sup_left hv
  have hv₂ : «Z» ≤ V := le_trans le_sup_right hv
  have hu':=le_trans h₁ hv₁
  have h:=(iy V hv₁ hf he).sup (iz V hv₂ hf he) ha (hf.sup (hb.mul hf))
   (hf.sup (hc.mul hf)) hm (hu'.trans le_sup_left) (hu'.trans le_sup_left)
  rw[Submodule.sup_mul]
  have hh:(V⊔B*V)⊔(V⊔C*V)=V⊔(B*V⊔C*V):=by
   calc
    _=(V⊔V)⊔(B*V⊔C*V):=by ac_rfl
    _=_:=by rw[sup_idem]
  rwa[hh] at h
theorem le_powers(hb:(1:L)∈B)(V:Submodule k L)(m:ℕ):V≤B^m*V:=by
 apply le_inc
 simpa only[one_pow] using B.pow_mem_pow hb m
theorem Cost.stable(h:Cost A d)(ha:A.FG)(ha':(1:L)∈A)
  (hb:B.FG)(hb':(1:L)∈B)(hv:V.FG):
  ∃W:Submodule k L,W.FG∧V≤W∧ ∀m:ℕ,Efficient A d (B^m*W):=by
 obtain⟨e,he,hc,U,hu,hm⟩:=h.exact ha ha'
 obtain ⟨«Y»,hy,_,ht⟩ := stable_aux ha hb hu (show Minimizes A e U from hm)
 obtain⟨W,hw,hf,hw'⟩:=hc _ (hv.sup hy)
 have h₀ (m:ℕ):Efficient A e (B^m*W):=by
  induction m with
  | zero=>simpa using (show Efficient A e W from hw')
  | succ m ih=>
   have hv' := ((show «Y» ≤ V ⊔ «Y» from le_sup_right).trans hw).trans (le_powers hb' W m)
   have hh:=ht _ hv' ((hb.pow m).mul hf) ih
   rw[sup_eq_right.mpr (le_inc hb' _)] at hh
   rw[pow_succ',mul_assoc]
   exact hh
 exact⟨W,hf,le_trans le_sup_left hw,fun m=>
  (show finrank k ↥(A*(B^m*W))≤_ from h₀ m).trans (Nat.add_le_add_left he _)⟩
theorem Cost.growth(h:Cost A d)(ha:A.FG)(ha':(1:L)∈A):Growth A d:=by
 refine⟨ha,ha',?_⟩
 intro V hv
 obtain⟨W,hf,hw,he⟩:=h.stable ha ha' ha ha' hv
 refine⟨finrank k W,?_⟩
 have hh (m:ℕ):finrank k ↥(A^m*W)≤ m*d+finrank k W:=by
  induction m with
  | zero=>rw[pow_zero,one_mul,Nat.zero_mul,Nat.zero_add]
  | succ m ih=>
   rw[pow_succ',mul_assoc,Nat.succ_mul]
   have hme:=he m
   unfold Efficient at hme
   omega
 intro m
 let:=Module.Finite.iff_fg.mpr ((ha.pow m).mul hf)
 apply le_trans _ (hh m)
 exact finrank_mono (mul_le.mpr (fun _ hx _ hy=>mul_mem_mul hx (hw hy)))
theorem Growth.mul{e:ℕ}(h:Growth A d)(g:Growth B e):Growth (A*B) (d+e):=by
 apply Cost.growth _ (h.finite.mul g.finite) (by simpa only[one_mul] using mul_mem_mul h.unit g.unit)
 intro V hv
 obtain⟨W,hf,hw,he⟩:=h.cost.stable h.finite h.unit g.finite g.unit hv
 obtain⟨m,hm⟩:=g.step hf
 refine⟨B^m*W,hw.trans (le_powers g.unit _ _),(g.finite.pow m).mul hf,?_⟩
 have hh:=he (m+1)
 unfold Efficient at hh
 rw[pow_succ',mul_assoc] at hh
 rw[mul_assoc]
 omega
end Iris71.Height
end
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section

/- IrisCurveUpper -/
section
namespace Iris71.Height
open Module Submodule Atlas71.Multi Koala73.Geometry
open Atlas71 (Cover pow_inc cover_from_ratios)
variable{k E σ:Type} [Field k][Field E][Algebra k E][Finite σ][Infinite k]
variable{J:Ideal (MvPolynomial σ k)}{f:MvPolynomial σ k →ₐ[k] E}
variable{U:Submodule k (MvPolynomial σ k)}{d:ℕ}
theorem degree_growth(hf:∀x,x∈J↔f x=0)(hd:dim J≤1)
  (hc:Cover ((standard σ k).map f.toLinearMap))(hu:Good U)(he:mixed J [U]=d):
  Growth (U.map f.toLinearMap) d:=by
 let A:=(standard σ k).map f.toLinearMap
 let B:=U.map f.toLinearMap
 have hA:=standard_good σ k
 have h₁:(1:E)∈A:=⟨1,hA.1,map_one f⟩
 have h₂:(1:E)∈B:=⟨1,hu.1,map_one f⟩
 have ha:A.FG:=(Module.Finite.iff_fg.mp hA.2).map _
 have hb:B.FG:=(Module.Finite.iff_fg.mp hu.2).map _
 obtain⟨t,ht⟩:=diff_at hu hd
 have hh (n m:ℕ):col J (standard σ k^n*U^m)=finrank k ↥(A^n*B^m):=by
  let:=((hA.pow n).mul (hu.pow m)).2
  rw[col_map hf,Submodule.map_mul,Submodule.map_pow,Submodule.map_pow]
 have he':symbol J [U]=d:=by unfold mixed at he;exact_mod_cast he
 apply Cost.growth _ hb h₂
 intro V hv
 let:=Module.Finite.iff_fg.mpr hv
 obtain⟨r,c,hc,hV⟩:=hc.clear V
 let W:=A^(r+t)*B^t
 let ZZ:=span k {c⁻¹}
 have hy:ZZ.FG:=fg_span_singleton _
 have hw:W.FG:=(ha.pow _).mul (hb.pow _)
 refine⟨ZZ*W,?_,hy.mul hw,?_⟩
 · intro x hx
   have hs:c*x∈A^(r+t):=pow_inc h₁ (Nat.le_add_right _ _) (hV x hx)
   have hbt:(1:E)∈B^t:=by simpa using B.pow_mem_pow h₂ t
   have hh:c*x∈W:=by simpa using mul_mem_mul hs hbt
   simpa only[inv_mul_cancel_left₀ hc] using
    mul_mem_mul (show c⁻¹∈ZZ from mem_span_singleton_self _) hh
 · change finrank k ↥(B*(ZZ*W))≤_
   unfold ZZ
   rw[mul_left_comm B,translate_rank (inv_ne_zero hc),translate_rank (inv_ne_zero hc)]
   have h:=ht (r+t) (Nat.le_add_left _ _) t le_rfl
   rw[hh,hh,he',pow_succ' B,mul_left_comm (A^(r+t)) B] at h
   unfold W
   omega
end Iris71.Height
namespace Iris71.Geo
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Height
open Atlas71 (Cover pow_inc cover_from_ratios)
open MvPolynomial (aeval)
variable{J:Ideal R}{E:Type} [Field E][Algebra Ω E]{f:R →ₐ[Ω] E}
variable[Algebra (Generic 1) E][IsScalarTower Ω (Generic 1) E]
theorem Fibre.cover(hf:Fibre J f):Cover ((standard (Fin 5) Ω).map f.toLinearMap):=by
 let v:= ![f (MvPolynomial.X 0),f (MvPolynomial.X 1),f (MvPolynomial.X 2),f (MvPolynomial.X 4)]
 let g:=aeval (R:=Generic 1) v
 have hh:(g.restrictScalars Ω).comp (generic slotsS Ω)=f:=by
  ext i
  rw[AlgHom.comp_apply]
  obtain⟨j,rfl⟩:=slotsS.surjective i
  cases j with
  | inl j=>
   change g (generic slotsS Ω _)=_
   rw[generic_left]
   unfold g
   rw[MvPolynomial.aeval_X]
   fin_cases j<;>rfl
  | inr j=>
   change g (generic slotsS Ω (seedPoly slotsS Ω j))=_
   rw[generic_right,g.commutes,Subsingleton.elim j (0:Fin 1)]
   exact hf.seed.symm
 have he (x:R):g (generic slotsS Ω x)=f x:=DFunLike.congr_fun hh x
 apply cover_from_ratios
 intro x
 obtain⟨p,hp⟩:=hf.full x
 obtain⟨a,b,ha,hb⟩:=generic_cover slotsS p
 have hc:f b≠0:=by rw[←he];exact(hb.map g).ne_zero
 have hd:f b*x=f a:=by
  rw[←he,←he,ha,map_mul,show g p=x from hp,mul_comm]
 refine⟨a.totalDegree+b.totalDegree,f b,hc,?_,?_⟩
 · rw[←Submodule.map_pow,standard_pow]
   exact⟨_,(MvPolynomial.mem_restrictTotalDegree ..).mpr (Nat.le_add_left _ _),rfl⟩
 · rw[hd,←Submodule.map_pow,standard_pow]
   exact⟨_,(MvPolynomial.mem_restrictTotalDegree ..).mpr (Nat.le_add_right _ _),rfl⟩
end Iris71.Geo
end
namespace Iris71.Height

/- IrisSpecialTransfer -/
section
open Module Submodule Atlas71.Multi
open MvPolynomial (aeval)
variable{k D E F R ι:Type} [Field k][Field D][Field E][Field F]
variable[CommRing R][Algebra k R][Algebra k E][Algebra k D][Algebra k F]
variable[Algebra D F][IsScalarTower k D F][Algebra (Param k ι) E][IsScalarTower k (Param k ι) E]
variable{u:ι→R}{f:R →ₐ[k] E}{g:R →ₐ[k] F}{V:Submodule D F}
theorem seed_action(hv:∀i, ∀y∈V,g (u i)*y∈V)
  (b:MvPolynomial ι k)(y:F)(hy:y∈V):
  g (aeval u b)*y∈V:=by
 induction b using MvPolynomial.induction_on generalizing y with
 | C a=>
  rw[MvPolynomial.aeval_C,g.commutes,IsScalarTower.algebraMap_apply k D F,←Algebra.smul_def]
  exact V.smul_mem _ hy
 | add b c hb hc=>
  rw[map_add,map_add,add_mul]
  exact V.add_mem (hb y hy) (hc y hy)
 | mul_X b i hb=>
  rw[map_mul,map_mul,MvPolynomial.aeval_X,mul_assoc]
  exact hb _ (hv _ _ hy)
theorem seed_scalar(hf:∀i,f (u i)=algebraMap (Param k ι) E (coeffMap k ι (MvPolynomial.X i)))
  (b:MvPolynomial ι k):
  f (aeval u b)=algebraMap (Param k ι) E (coeffMap k ι b):=by
 induction b using MvPolynomial.induction_on with
 | C a=>
  rw[MvPolynomial.aeval_C,f.commutes,show MvPolynomial.C a =
   algebraMap k (MvPolynomial ι k) a from rfl,AlgHom.commutes,
   ←IsScalarTower.algebraMap_apply]
 | add b c hb hc=>rw[map_add,map_add,hb,hc,map_add,map_add]
 | mul_X b i hb=>rw[map_mul,map_mul,MvPolynomial.aeval_X,hb,hf,map_mul,map_mul]
theorem seed_ne(hf:∀i,f (u i)=algebraMap (Param k ι) E (coeffMap k ι (MvPolynomial.X i)))
  {b:MvPolynomial ι k}(hb:b≠0):
  f (aeval u b)≠0:=by
 rw[seed_scalar hf]
 exact(map_ne_zero_iff _ (algebraMap (Param k ι) E).injective).mpr
  ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hb)
theorem seed_clear(hf:∀i,f (u i)=algebraMap (Param k ι) E (coeffMap k ι (MvPolynomial.X i)))
  (hv:∀i, ∀y∈V,g (u i)*y∈V)
  {A:Set R}(ha:∀a∈A,g a∈V)
  {z:E}(hz:z∈span (Param k ι) (f '' A)):
  ∃b:MvPolynomial ι k,b≠0∧ ∃a:R,g a∈V∧f (aeval u b)*z=f a:=by
 induction hz using Submodule.span_induction with
 | mem x hx=>
  obtain⟨a,ha',rfl⟩:=hx
  exact⟨1,one_ne_zero,a,ha a ha',by simp⟩
 | zero=>exact⟨1,one_ne_zero,0,by simp,by simp⟩
 | add x y _ _ hx hy=>
  obtain⟨b,hb,a,ha,he⟩:=hx
  obtain⟨d,hd,c,hc,he'⟩:=hy
  refine⟨b*d,mul_ne_zero hb hd,aeval u d*a+aeval u b*c,?_,?_⟩
  · rw[map_add,map_mul,map_mul]
    exact V.add_mem (seed_action hv d _ ha) (seed_action hv b _ hc)
  rw[map_mul,map_mul,map_add,map_mul,map_mul,←he,←he']
  ring
 | smul x z _ hz=>
  obtain⟨b,hb,a,ha,he⟩:=hz
  obtain⟨p,q,hq,rfl⟩:=IsFractionRing.div_surjective (MvPolynomial ι k) x
  have hq':=nonZeroDivisors.ne_zero hq
  refine⟨b*q,mul_ne_zero hb hq',aeval u p*a,?_,?_⟩
  · rw[map_mul]
    exact seed_action hv p _ ha
  change f (aeval u (b*q))*((coeffMap k ι p/coeffMap k ι q)•z)=_
  rw[map_mul,map_mul,map_mul,Algebra.smul_def,map_div₀,←seed_scalar hf,
   ←seed_scalar hf,←he]
  have hn:=seed_ne hf hq'
  field_simp
theorem transfer(hf:∀i,f (u i)=algebraMap (Param k ι) E (coeffMap k ι (MvPolynomial.X i)))
  (hg:∀x:R,f x=0↔g x=0)(hv:∀i, ∀y∈V,g (u i)*y∈V)
  [Module.Finite D V]{A:Set R}(ha:∀a∈A,g a∈V)
  {w:R}(hw:f w∈span (Param k ι) (f '' A)):g w∈V:=by
 obtain⟨b,hb,a,ha,he⟩:=seed_clear hf hv ha hw
 have hn:g (aeval u b)≠0:=fun h=>seed_ne hf hb ((hg _).mpr h)
 have he':g (aeval u b)*g w=g a:=by
  rw[←map_mul,←sub_eq_zero,←map_sub,←hg,map_sub,map_mul,he,sub_self]
 have hm:span D {g (aeval u b)}*V≤V:=by
  intro z hz
  obtain⟨v,hv',rfl⟩:=mem_span_singleton_mul.mp hz
  exact seed_action hv _ _ hv'
 have ht:=Submodule.eq_of_le_of_finrank_eq hm (translate_rank hn V)
 have hh:g (aeval u b)*g w∈span D {g (aeval u b)}*V:=by rw[ht,he'];exact ha
 obtain⟨v,hv',he''⟩:=mem_span_singleton_mul.mp hh
 rwa[←mul_left_cancel₀ hn he'']
end
section
open Module Submodule
variable{k E:Type} [Field k][Field E][Algebra k E]

/- IrisSpecialOrigin -/
section
variable{A U V:Submodule k E}{d:ℕ}
structure Origin(A:Submodule k E) (d:ℕ) (V:Submodule k E):Prop where
 finite:V.FG
 unit:(1:E)∈V
 step:Efficient A d V
theorem Growth.origin(g:Growth A d):
  ∃e≤d, ∃V,Origin A e V ∧
   (∀U:Submodule k E,U.FG→(1:E)∈U→finrank k U+e≤finrank k ↥(A*U)) ∧
   (∀U,Origin A e U→finrank k V≤finrank k U):=by
 classical
 let P (e:ℕ):= ∃V,Origin A e V
 have h:P d:=by
  obtain⟨V,h₁,hV,he⟩:=g.cost _ (fg_span_singleton (R:=k) (1:E))
  exact⟨V,hV,h₁ (mem_span_singleton_self _),he⟩
 have hP:∃e,P e:=⟨_,h⟩
 let e:=Nat.find hP
 have hj:P e:=Nat.find_spec hP
 let R (n:ℕ):= ∃V,Origin A e V∧finrank k V=n
 have hR:∃n,R n:=by
  obtain⟨V,hV⟩:=hj
  exact⟨_,V,hV,rfl⟩
 obtain⟨V,hV,hv⟩:=Nat.find_spec hR
 refine⟨e,Nat.find_min' hP h,V,hV,?_,?_⟩
 · intro U hu h₁
   let n:=finrank k ↥(A*U)-finrank k U
   have hn:P n:=⟨U,hu,h₁,by unfold Efficient n;omega⟩
   have he:e≤n:=Nat.find_min' hP hn
   have h₀:=dim_inc g.finite g.unit hu
   unfold n at he
   omega
 · intro U hU
   rw[hv]
   exact Nat.find_min' hR ⟨U,hU,rfl⟩
theorem Growth.closed(g:Growth A d):
  ∃V,Origin A d V∧V*V≤V:=by
 obtain⟨e,he,V,hV,h₁,h₂⟩:=g.origin
 have hv:=hV.step
 unfold Efficient at hv
 let:=Module.Finite.iff_fg.mpr hV.finite
 refine⟨V,⟨hV.finite,hV.unit,by unfold Efficient;omega⟩,mul_le.mpr ?_⟩
 intro x hx y hy
 by_cases h:x=0
 · simp[h]
 let W:=span k {x⁻¹}*V
 have hw:W.FG:=(fg_span_singleton _).mul hV.finite
 have hw':(1:E)∈W:=mem_span_singleton_mul.mpr ⟨x,hx,inv_mul_cancel₀ h⟩
 have hu:=h₁ (V⊔W) (hV.finite.sup hw) (mem_sup_left hV.unit)
 have hj:Efficient A e W:=hV.step.translate (inv_ne_zero h)
 unfold Efficient at hj
 have hI:Origin A e (V⊓W):=by
  refine⟨FG.of_finite,⟨hV.unit,hw'⟩,?_⟩
  have ht:=submodular g.finite hV.finite hw
  let:=Module.Finite.iff_fg.mpr hw
  have hh:=finrank_sup_add_finrank_inf_eq V W
  unfold Efficient
  omega
 have hi:V⊓W=V:=Submodule.eq_of_le_of_finrank_le inf_le_left (h₂ _ hI)
 have hy':y∈V⊓W:=hi.symm ▸ hy
 obtain⟨z,hz,hzy⟩:=mem_span_singleton_mul.mp hy'.2
 rw[←hzy,mul_inv_cancel_left₀ h]
 exact hz
end

/- IrisSpecialSlope -/
section
variable{A U V W:Submodule k E}{d m n:ℕ}{s:E}
def pencil(k:Type)[Field k][Algebra k E](s:E):Submodule k E:=
 1⊔span k {s}
theorem pencil_unit(k:Type)[Field k][Algebra k E](s:E):(1:E)∈pencil k s:=
 mem_sup_left (Submodule.mem_one.mpr ⟨1,map_one _⟩)
theorem pencil_mem(k:Type)[Field k][Algebra k E](s:E):s∈pencil k s:=
 mem_sup_right (mem_span_singleton_self _)
theorem pencil_mul(s:E)(V:Submodule k E):
  pencil k s*V=V⊔span k {s}*V:=by rw[pencil,Submodule.sup_mul,one_mul]
theorem pencil_next(s:E)(V:Submodule k E)(m:ℕ):
  pencil k s^(m+1)*V=V⊔span k {s}*(pencil k s^m*V):=by
 induction m with
 | zero=>rw[pow_zero,one_mul,pow_one,pencil_mul]
 | succ m ih=>
  rw[pow_succ' _ (m+1),mul_assoc,pencil_mul]
  apply le_antisymm
  · refine sup_le ?_ le_sup_right
    conv_lhs=>rw[ih]
    exact sup_le_sup le_rfl (mul_le.mpr fun _ hx _ hy=>
     mul_mem_mul hx (by rw[pow_succ',mul_assoc];exact le_inc (pencil_unit _ _) _ hy))
  exact sup_le_sup (le_powers (pencil_unit _ _) _ _) le_rfl
theorem pencil_strict(hx:Transcendental k s)(hV:V.FG)(hv:(1:E)∈V):
  ¬ span k {s}*V≤V:=by
 intro h
 have ht (i:ℕ):s^i∈V:=by
  induction i with
  | zero=>simpa using hv
  | succ i ih=>
   rw[pow_succ']
   exact h (mul_mem_mul (mem_span_singleton_self _) ih)
 let:=Module.Finite.iff_fg.mpr hV
 have hi:=Descent.powers hx (finrank k V+1)
 have hh:span k (Set.range (fun i:Fin (finrank k V+1)=>s^i.val))≤V:=
  span_le.mpr fun _ ⟨i,h⟩=>h ▸ ht i.val
 have hq:=finrank_mono hh
 rw[finrank_span_eq_card hi,Fintype.card_fin] at hq
 omega
theorem closed_rank(hx:Transcendental k s)(g:Growth (pencil k s) n)
  (hV:V.FG)(hv:(1:E)∈V)(hm:V*V≤V):finrank k V≤n:=by
 let S:=pencil k s
 obtain⟨m,h⟩:=g.step hV
 let W:=S^m*V
 have hw:W.FG:=(g.finite.pow _).mul hV
 have hh:span k {s}*W≤S*W:=
  mul_le.mpr fun _ hx _ hy=>mul_mem_mul (mem_sup_right hx) hy
 let:=Module.Finite.iff_fg.mpr hw
 let:=Module.Finite.iff_fg.mpr (g.finite.mul hw)
 have hs:¬ V≤ span k {s}*W:=by
  intro hi
  have ht:S*W=span k {s}*W:=by
   unfold W S
   rw[←mul_assoc,←pow_succ',pencil_next]
   exact sup_eq_right.mpr hi
  have he:W=S*W:=Submodule.eq_of_le_of_finrank_eq
   (le_inc g.unit W) (by rw[ht,translate_rank hx.ne_zero])
  have hu:(1:E)∈W:=le_powers g.unit V m hv
  exact pencil_strict hx hw hu (ht.symm.trans he.symm).le
 have hi:V⊓(span k {s}*W)= ⊥ := by
  by_contra hn
  obtain⟨x,hx',hne⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hn
  have hxv:span k {x}*V≤V:=by
   apply le_trans _ hm
   have ht:span k {x}≤V:=by rw[span_singleton_le_iff_mem];exact hx'.1
   exact mul_le.mpr fun _ ha _ hb=>mul_mem_mul (ht ha) hb
  let:=Module.Finite.iff_fg.mpr hV
  have he:=Submodule.eq_of_le_of_finrank_eq hxv (translate_rank hne V)
  apply hs
  conv_lhs=>rw[←he]
  have ht:span k {x}≤ span k {s}*W:=by rw[span_singleton_le_iff_mem];exact hx'.2
  have hm':W*V≤W:=by
   unfold W
   rw[mul_assoc]
   exact mul_le.mpr fun _ ha _ hb=>mul_mem_mul ha (hm hb)
  calc
   _≤(span k {s}*W)*V:=mul_le.mpr fun _ ha _ hb=>mul_mem_mul (ht ha) hb
   _≤_:=by rw[mul_assoc];exact mul_le.mpr fun _ ha _ hb=>mul_mem_mul ha (hm' hb)
 let:=Module.Finite.iff_fg.mpr hV
 let:=Module.Finite.iff_fg.mpr ((fg_span_singleton s).mul hw)
 have he:=finrank_sup_add_finrank_inf_eq V (span k {s}*W)
 rw[hi,finrank_bot,add_zero,translate_rank hx.ne_zero] at he
 change finrank k ↥(S*W)≤finrank k W+n at h
 have h₁:V⊔span k {s}*W≤S*W:=sup_le
  ((le_powers g.unit V m).trans (le_inc g.unit W)) hh
 have h₂:=finrank_mono h₁
 omega
theorem Growth.rank(g:Growth A d)(hx:Transcendental k s)
  (gs:Growth (pencil k s) n):finrank k A≤n+d:=by
 obtain⟨V,hV,hm⟩:=g.closed
 have ht:=closed_rank hx gs hV.finite hV.unit hm
 let:=Module.Finite.iff_fg.mpr (g.finite.mul hV.finite)
 have ha:A≤A*V:=by rw[mul_comm];exact le_inc hV.unit A
 exact(finrank_mono ha).trans (hV.step.trans (Nat.add_le_add_right ht d))
end
end
end Iris71.Height
end
end

/- IrisCurveTower -/
section
noncomputable section
set_option maxHeartbeats 1250000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Height
open Module Submodule
variable{k E L:Type} [Field k][Field E][Field L][Algebra k E][Algebra k L]
variable{A U:Submodule k E}{V:Submodule k L}{d n:ℕ}
theorem product_finrank(f:E →ₐ[k] L)(u:U.FG)(b:Fin n→ L):
  finrank k ↥(U.map f.toLinearMap*span k (Set.range b))≤finrank k U*n:=by
 let:=Module.Finite.iff_fg.mpr u
 let a:=Module.finBasis k U
 let q:=fun i=>(a i).val
 have he:span k (Set.range q)=U:=by
  have ht:Set.range q=U.subtype '' Set.range a:=by
   rw[←Set.range_comp];rfl
  rw[ht,←Submodule.map_span,a.span_eq,Submodule.map_top,U.range_subtype]
 let g:=fun i:Fin (finrank k U)×Fin n=>f (q i.1)*b i.2
 have hs:U.map f.toLinearMap*span k (Set.range b)≤ span k (Set.range g):=by
  have hq:=congrArg (fun W:Submodule k E=>W.map f.toLinearMap) he
  change (span k (Set.range q)).map f.toLinearMap=U.map f.toLinearMap at hq
  rw[←hq,Submodule.map_span,←Set.range_comp,span_mul_span]
  apply span_mono
  rintro _ ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
  exact⟨(i,j),rfl⟩
 let:=Module.Finite.iff_fg.mpr (fg_span (R:=k) (Set.finite_range g))
 apply(finrank_mono hs).trans
 apply(finrank_span_le_ncard _ (Set.finite_range g)).trans
 simpa[Nat.card_prod] using Finite.card_range_le g
variable[Algebra E L][IsScalarTower k E L]
theorem basis_cover(b:Basis (Fin n) E L)(hv:V.FG):
  ∃U:Submodule k E,U.FG∧V≤U.map (IsScalarTower.toAlgHom k E L).toLinearMap *
   span k (Set.range b):=by
 let f:=IsScalarTower.toAlgHom k E L
 induction V,hv using Submodule.fg_induction with
 | singleton x=>
  let q:=fun i=>b.repr x i
  refine⟨span k (Set.range q),fg_span (Set.finite_range q),?_⟩
  rw[span_singleton_le_iff_mem,←b.sum_repr x]
  apply Submodule.sum_mem
  intro i _
  rw[Algebra.smul_def]
  exact mul_mem_mul (show algebraMap E L (b.repr x i)∈(span k (Set.range q)).map f.toLinearMap
   from ⟨q i,subset_span (Set.mem_range_self _),rfl⟩) (subset_span (Set.mem_range_self _))
 | sup A B ha hb ia ib=>
  obtain⟨U,hu,h₁⟩:=ia
  obtain⟨W,hw,h₂⟩:=ib
  exact⟨U⊔W,hu.sup hw,by rw[Submodule.map_sup,Submodule.sup_mul];exact sup_le_sup h₁ h₂⟩
theorem Growth.extend[Module.Finite E L](h:Growth A d):
  Growth (A.map (IsScalarTower.toAlgHom k E L).toLinearMap) (d*finrank E L):=by
 let f:=IsScalarTower.toAlgHom k E L
 let b:=Module.finBasis E L
 refine⟨h.finite.map _,⟨1,h.unit,map_one f⟩,?_⟩
 intro V hv
 obtain⟨U,hu,hs⟩:=basis_cover b hv
 obtain⟨r,hr⟩:=h.bound U hu
 refine⟨r*finrank E L,?_⟩
 intro m
 have he:(A.map f.toLinearMap)^m*V ≤
   (A^m*U).map f.toLinearMap*span k (Set.range b):=by
  rw[Submodule.map_mul,Submodule.map_pow,mul_assoc]
  exact mul_le.mpr fun _ ha _ hv=>mul_mem_mul ha (hs hv)
 have hU:=(h.finite.pow m).mul hu
 let:=Module.Finite.iff_fg.mpr ((hU.map f.toLinearMap).mul (fg_span (R:=k) (Set.finite_range b)))
 exact(finrank_mono he).trans ((product_finrank f hU b).trans
  ((Nat.mul_le_mul_right (finrank E L) (hr m)).trans (by rw[Nat.add_mul,Nat.mul_assoc])))
end Iris71.Height
end
end
section
set_option maxHeartbeats 1250000
section
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
section
open Module Submodule

/- IrisCurveConj -/
section
variable{k E L D:Type} [Field k][Field E][Field L][Field D][Algebra k E][Algebra k L]
variable{A:Submodule k E}{d n:ℕ}
theorem Growth.one:Growth (1:Submodule k E) 0:=by
 refine⟨?_,Submodule.mem_one.mpr ⟨1,map_one _⟩,?_⟩
 · rw[Submodule.one_eq_span];exact fg_span_singleton _
 · intro U _
   exact⟨finrank k U,fun m=>by rw[one_pow,one_mul,Nat.mul_zero,Nat.zero_add]⟩
variable{ι:Type}{V:ι→ Submodule k E}
theorem Growth.prod(s:Finset ι)(h:∀i,Growth (V i) d):
  Growth (∏i∈s,V i) (s.card*d):=by
 classical
 induction s using Finset.induction with
 | empty=>rw[Finset.prod_empty,Finset.card_empty,Nat.zero_mul];exact Growth.one
 | @insert i s hi ih=>
  rw[Finset.prod_insert hi,Finset.card_insert_of_notMem hi,Nat.succ_mul,Nat.add_comm]
  exact(h i).mul ih
theorem prod_mem(s:Finset ι){v:ι→E}(h:∀i,v i∈V i):
  ∏i∈s,v i∈ ∏i∈s,V i:=by
 classical
 induction s using Finset.induction with
 | empty=>rw[Finset.prod_empty,Finset.prod_empty];exact Submodule.mem_one.mpr ⟨1,map_one _⟩
 | @insert i s hi ih=>
  rw[Finset.prod_insert hi,Finset.prod_insert hi]
  exact mul_mem_mul (h i) ih
theorem det_mem[Fintype ι][DecidableEq ι]{M:Matrix ι ι E}(h:∀i j,M i j∈V i):
  M.det∈ ∏i,V i:=by
 rw[←Matrix.det_transpose M,Matrix.det_apply]
 apply Submodule.sum_mem
 intro σ _
 rw[Units.smul_def]
 exact zsmul_mem (prod_mem _ (fun i=>h i (σ i))) _
variable[Algebra k D][Algebra D E][Algebra D L][IsScalarTower k D E][IsScalarTower k D L]
variable[Module.Finite D E][Module.Finite D L]
theorem Growth.conjugate(h:Growth A d)(f:E →ₐ[D] L):
  Growth (A.map (f.restrictScalars k).toLinearMap)
   (d*(finrank D L/finrank D E)):=by
 let:Algebra E L:=f.toAlgebra
 let:IsScalarTower D E L:=IsScalarTower.of_algebraMap_eq fun x=>(f.commutes x).symm
 let:IsScalarTower k E L:=IsScalarTower.of_algebraMap_eq fun x=>
  ((f.restrictScalars k).commutes x).symm
 let:Module.Finite E L:=Module.Finite.of_restrictScalars_finite D E L
 rw[←finrank_mul_finrank D E L,Nat.mul_div_cancel_left _ finrank_pos]
 exact h.extend
theorem Growth.conjugate_product[Fintype ι](h:Growth A d)(f:ι→E →ₐ[D] L):
  Growth (∏i,A.map ((f i).restrictScalars k).toLinearMap)
   (Fintype.card ι*(d*(finrank D L/finrank D E))):=by
 simpa only[Finset.card_univ] using
  Growth.prod Finset.univ (fun i=>h.conjugate (f i))
end

/- IrisSpecialImage -/
section
variable{k E F:Type} [Field k][Field E][Field F][Algebra k E][Algebra k F]
variable {A U V W «Z» : Submodule k E} {d m n : ℕ} {s : E} {φ : E →ₗ[k] F}
theorem Growth.pow(g:Growth A d)(m:ℕ):Growth (A^m) (m*d):=by
 induction m with
 | zero=>rw[pow_zero,Nat.zero_mul];exact Growth.one
 | succ m ih=>rw[pow_succ,Nat.succ_mul];exact ih.mul g
theorem image_nullity(φ:E →ₗ[k] F)(hu:U.FG):
  finrank k ↥(U.map φ)+finrank k ↥(U⊓LinearMap.ker φ)=finrank k U:=by
 let:=Module.Finite.iff_fg.mpr hu
 have hh:=LinearMap.finrank_range_add_finrank_ker (φ.domRestrict U)
 rw[LinearMap.range_domRestrict] at hh
 have he:=(Submodule.equivMapOfInjective U.subtype U.subtype_injective
  (LinearMap.ker (φ.domRestrict U))).finrank_eq
 have hk:(LinearMap.ker (φ.domRestrict U)).map U.subtype=U⊓LinearMap.ker φ:=by
  change ((LinearMap.ker φ).comap U.subtype).map U.subtype=_
  rw[Submodule.map_comap_eq,U.range_subtype,inf_comm]
 rw[hk] at he
 rwa[←he]
theorem image_compare(φ:E →ₗ[k] F)(hu:U.FG)(hv:V.FG)(hl:U≤V):
  finrank k ↥(V.map φ)+finrank k U≤finrank k ↥(U.map φ)+finrank k V:=by
 let:=Module.Finite.iff_fg.mpr hv
 have hi:U⊓LinearMap.ker φ≤V⊓LinearMap.ker φ:=inf_le_inf hl le_rfl
 have h:=finrank_mono hi
 have h₁:=image_nullity φ hu
 have h₂:=image_nullity φ hv
 omega
theorem image_gap (hw : W.FG) (hz : «Z».FG) (ha : A.FG)
  (h₁ : W ≤ A) (h₂ : «Z» ≤ A) (h₃ : «Z» ≤ LinearMap.ker φ)
  (h₄ : finrank k A ≤ finrank k «Z» + finrank k W) :
  finrank k ↥(A.map φ) ≤ finrank k ↥(W.map φ) + finrank k ↥(W ⊓ «Z») := by
 have hi:=image_compare φ (hw.sup hz) ha (sup_le h₁ h₂)
 have hz' : «Z».map φ = ⊥ := by
  apply bot_unique
  rintro _ ⟨z,hz,rfl⟩
  exact(show φ z=0 from h₃ hz)
 rw[Submodule.map_sup,hz',sup_bot_eq] at hi
 let:=Module.Finite.iff_fg.mpr hw
 let:=Module.Finite.iff_fg.mpr hz
 have hh := finrank_sup_add_finrank_inf_eq W «Z»
 rw [inf_comm W «Z»] at hh
 rw [inf_comm W «Z»]
 omega
variable{f:E}{M:Submodule k E}
theorem pow_inside(hl:A*M≤M)(h:V≤M)(m:ℕ):A^m*V≤M:=by
 induction m with
 | zero=>simpa using h
 | succ m ih=>
  rw[pow_succ',mul_assoc]
  exact mul_le.mpr fun _ ha _ hx=>hl (mul_mem_mul ha (ih hx))
theorem Growth.image(g:Growth A n)(hf:f≠0)(hf':f∈A)
  (hl:A*M≤M)(hk:span k {f}*M≤LinearMap.ker φ)
  (hw:W.FG)(hw':W≤M)(hn:n≤finrank k W)
  (hv:V.FG)(hv':V≤M)(he:V.map φ= ⊤):
  finrank k F≤finrank k ↥(W.map φ)+finrank k ↥(W⊓(span k {f}*M)):=by
 obtain⟨m,hm⟩:=g.step (hw.sup hv)
 let B:=A^m*(W⊔V)
 have hb:B.FG:=(g.finite.pow _).mul (hw.sup hv)
 have hi:W⊔V≤A*B:=(le_powers g.unit _ m).trans (le_inc g.unit B)
 have hi':(A*B).map φ= ⊤ :=
  top_unique (he.symm.le.trans (Submodule.map_mono (le_trans le_sup_right hi)))
 have hB:B≤M:=pow_inside hl (sup_le hw' hv') _
 have hZ:span k {f}*B≤ span k {f}*M:=
  mul_le.mpr fun _ ha _ hx=>mul_mem_mul ha (hB hx)
 have hf₁:span k {f}≤A:=by rwa[span_singleton_le_iff_mem]
 have hf₂:span k {f}*B≤A*B:=mul_le.mpr fun _ ha _ hx=>mul_mem_mul (hf₁ ha) hx
 have hh:=image_gap hw ((fg_span_singleton f).mul hb) (g.finite.mul hb)
  (le_trans le_sup_left hi) hf₂ (hZ.trans hk)
  (by rw[translate_rank hf];exact hm.trans (Nat.add_le_add_left hn _))
 rw[hi',finrank_top] at hh
 let:=Module.Finite.iff_fg.mpr hw
 exact hh.trans (Nat.add_le_add_left (finrank_mono (inf_le_inf le_rfl hZ)) _)
end

/- IrisSpecialMask -/
section
variable{k E:Type} [Field k][Field E][Algebra k E]
variable{A S U V W T M:Submodule k E}{d m n:ℕ}{s:E}
theorem prod_mono(h:U≤V)(h':W≤T):U*W≤V*T:=
 mul_le.mpr fun _ hx _ hy=>mul_mem_mul (h hx) (h' hy)
theorem pow_increase(h:(1:E)∈S)(hl:m≤n):S^m≤S^n:=by
 obtain⟨q,rfl⟩:=Nat.exists_eq_add_of_le hl
 rw[pow_add,mul_comm]
 exact le_powers h _ _
theorem Growth.mask(g:Growth A d)(hT:T.FG)(hv:V.FG)(h₁:(1:E)∈V)
  (h:T*V≤A*V):Growth (A⊔T) d:=by
 have hm (m:ℕ):(A⊔T)^m*V=A^m*V:=by
  induction m with
  | zero=>rw[pow_zero,pow_zero]
  | succ m ih=>
   rw[pow_succ',mul_assoc,ih,mul_left_comm (A⊔T),Submodule.sup_mul,sup_eq_left.mpr h,
    ←mul_assoc,←pow_succ]
 refine⟨g.finite.sup hT,mem_sup_left g.unit,?_⟩
 intro U hu
 obtain⟨b,hb⟩:=g.bound _ (hv.mul hu)
 refine⟨b,?_⟩
 intro m
 have hh:(A⊔T)^m*U≤A^m*(V*U):=by
  rw[←mul_assoc,←hm,mul_assoc]
  exact prod_mono le_rfl (le_inc h₁ _)
 let:=Module.Finite.iff_fg.mpr ((g.finite.pow m).mul (hv.mul hu))
 exact(finrank_mono hh).trans (hb m)
theorem stable_rec(h₁:(1:E)∈S)(h:S*T≤T⊔A)(n:ℕ):
  S^n*T≤T⊔S^n*A:=by
 induction n with
 | zero=>rw[pow_zero,one_mul];exact le_sup_left
 | succ n ih=>
  rw[pow_succ',mul_assoc,mul_assoc]
  refine le_trans (prod_mono le_rfl ih) ?_
  rw[Submodule.mul_sup]
  exact sup_le (h.trans (sup_le_sup le_rfl ((le_powers h₁ A n).trans (le_inc h₁ _)))) le_sup_right
theorem Growth.stabilize(g:Growth A d)(hT:T.FG)(hv:V.FG)(h₁:(1:E)∈V)
  (hs:(1:E)∈S)(hs':S.FG)(h:S*T≤T⊔A)(hb:T*V≤S^n*(A*V)):
  Growth (A⊔T) d:=by
 apply g.mask hT ((hs'.pow n).mul hv) (le_powers hs V n h₁)
 rw[mul_left_comm,←mul_assoc,mul_left_comm A]
 refine le_trans (prod_mono (stable_rec hs h n) le_rfl) ?_
 rw[Submodule.sup_mul,mul_assoc]
 exact sup_le hb le_rfl
def Covered(S B V:Submodule k E)(x:E):Prop:=
 ∃n:ℕ, ∀y∈V,x*y∈S^n*B
theorem cover_finite(h₁:(1:E)∈S)(ht:T.FG)(h:∀x∈T,Covered S U V x):
  ∃n:ℕ,T*V≤S^n*U:=by
 induction T,ht using Submodule.fg_induction with
 | singleton x=>
  obtain⟨m,hm⟩:=h x (mem_span_singleton_self x)
  refine⟨m,?_⟩
  intro z hz
  obtain⟨y,hy,rfl⟩:=mem_span_singleton_mul.mp hz
  exact hm y hy
 | sup T W hT hW ih ih'=>
  obtain⟨m,hm⟩:=ih fun x hx=>h x (mem_sup_left hx)
  obtain⟨n,hn⟩:=ih' fun x hx=>h x (mem_sup_right hx)
  rw[Submodule.sup_mul]
  exact⟨m+n,sup_le (hm.trans (prod_mono (pow_increase h₁ (Nat.le_add_right m n)) le_rfl))
   (hn.trans (prod_mono (pow_increase h₁ (Nat.le_add_left n m)) le_rfl))⟩
def room(S B V:Submodule k E)(h₁:(1:E)∈S):Submodule k E where
 carrier:={x | Covered S B V x}
 zero_mem':=⟨0,fun _ _=>by simp⟩
 add_mem':=by
  rintro x y ⟨m,hx⟩ ⟨n,hy⟩
  refine⟨m+n,?_⟩
  intro z hz
  rw[add_mul]
  exact add_mem (prod_mono (pow_increase h₁ (Nat.le_add_right m n)) le_rfl (hx z hz))
   (prod_mono (pow_increase h₁ (Nat.le_add_left n m)) le_rfl (hy z hz))
 smul_mem':=by
  rintro c x ⟨m,hx⟩
  exact⟨m,fun z hz=>by rw[smul_mul_assoc];exact smul_mem _ _ (hx z hz)⟩
theorem room_stable(hs:(1:E)∈S)(B V:Submodule k E):
  S*room S B V hs≤room S B V hs:=by
 apply mul_le.mpr
 rintro x hx y ⟨m,hy⟩
 refine⟨m+1,?_⟩
 intro z hz
 rw[mul_assoc,pow_succ',mul_assoc]
 exact mul_mem_mul hx (hy _ hz)
end
end
section
open Module Submodule Iris71.Descent

/- IrisSpecialShift -/
section
variable{k E:Type} [Field k][Field E][Algebra k E]
variable{U:Submodule k E}{p n:ℕ}{s:E}
theorem seg_first(k:Type)[Field k][Algebra k E](s:E):
  seg k s 1=1:=by
 rw[Submodule.one_eq_span]
 refine le_antisymm (span_le.mpr ?_) ?_
 · rintro _ ⟨i,rfl⟩
   rw[Subsingleton.elim i (0:Fin 1)]
   exact pow_zero s ▸ mem_span_singleton_self _
 · rw[span_singleton_le_iff_mem];exact seg_one k s Dp
theorem shift(k:Type)[Field k][Algebra k E](s:E)(p:ℕ):
  pencil k s*seg k s p≤ seg k s (p+1):=by
 rw[pencil_mul]
 apply sup_le (seg_monotone (by omega))
 unfold seg
 rw[span_mul_span,span_le]
 rintro _ ⟨a,ha,_,⟨j,rfl⟩,rfl⟩
 rw[Set.mem_singleton_iff] at ha
 subst a
 change s*s^j.val∈seg k s (p+1)
 rw[←pow_succ']
 exact seg_mem k s (Nat.succ_lt_succ j.isLt)
theorem pencil_pow(k:Type)[Field k][Algebra k E](s:E)(m:ℕ):
  pencil k s^m=seg k s (m+1):=by
 apply le_antisymm
 · induction m with
   | zero=>rw[pow_zero,seg_first]
   | succ m ih=>
    rw[pow_succ']
    exact(prod_mono le_rfl ih).trans (shift _ _ _)
 apply span_le.mpr
 rintro _ ⟨i,rfl⟩
 exact pow_increase (pencil_unit k s) (Nat.le_of_lt_succ i.isLt)
  ((pencil k s).pow_mem_pow (pencil_mem k s) i.val)
theorem pencil_pred(hp:0<p)(k:Type)[Field k][Algebra k E](s:E):
  pencil k s^(p-1)=seg k s p:=by rw[pencil_pow,Nat.sub_add_cancel hp]
theorem graph_block(hp:0<p)(s:E)(a:k):
  seg k s (p+1)≤ seg k s p⊔span k {s^p-algebraMap k E a}:=by
 apply span_le.mpr
 rintro _ ⟨i,rfl⟩
 rcases (Nat.le_of_lt_succ i.isLt).eq_or_lt with he|hl
 · change s^i.val∈seg k s p⊔span k {s^p-algebraMap k E a}
   rw[he]
   have hh:algebraMap k E a∈seg k s p:=by
    rw[Algebra.algebraMap_eq_smul_one]
    exact smul_mem _ _ (seg_one k s hp)
   simpa only[add_sub_cancel] using add_mem (mem_sup_left hh)
    (mem_sup_right (mem_span_singleton_self (R:=k) (s^p-algebraMap k E a)))
 exact mem_sup_left (seg_mem k s hl)
theorem block_lower(h:Descent.Free k s U n)(hu:U.FG)(m:ℕ):
  m*n≤finrank k ↥(seg k s m*U):=by
 obtain⟨b,hb,hv⟩:=h m
 have hl:span k (Set.range b)≤U*seg k s m:=span_le.mpr fun _ ⟨i,hi⟩=>hi ▸ hv i
 let:=Module.Finite.iff_fg.mpr (hu.mul (seg_fg k s m))
 have hh:=finrank_mono hl
 rw[finrank_span_eq_card hb,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hh
 rwa[mul_comm _ U,Nat.mul_comm]
theorem block_upper(hu:U.FG)(s:E)(m:ℕ):
  finrank k ↥(seg k s m*U)≤ m*finrank k U:=by
 have hh:=block_rank s 1 m hu
 rw[Nat.mul_one,seg_first,mul_one,mul_comm U] at hh
 exact hh
theorem graph_disjoint(hp:0<p)(a:k)(h:Descent.Free k s U n)
  (hu:U.FG)(hn:finrank k U=n):
  (seg k s p*U)⊓(span k {s^p-algebraMap k E a}*U)= ⊥ := by
 let W:=seg k s p*U
 let «Z» := span k {s^p-algebraMap k E a}*U
 let:=Module.Finite.iff_fg.mpr ((seg_fg k s p).mul hu)
 let:=Module.Finite.iff_fg.mpr ((fg_span_singleton (s^p-algebraMap k E a)).mul hu)
 have hi : seg k s (p+1)*U ≤ W ⊔ «Z» := by
  have ht:=prod_mono (graph_block hp s a) (le_refl U)
  rwa[Submodule.sup_mul] at ht
 have hl:=(block_lower h hu (p+1)).trans (finrank_mono hi)
 rw[Nat.succ_mul] at hl
 have hw:finrank k W≤p*n:=by rw[←hn];exact block_upper hu _ _
 have hz : finrank k «Z» ≤ n := (single_rank _ hu).trans hn.le
 have he := finrank_sup_add_finrank_inf_eq W «Z»
 apply Submodule.finrank_eq_zero.mp
 change finrank k ↥(W ⊓ «Z») = 0
 omega
end

/- IrisSpecialLoss -/
section
variable{k E F:Type} [Field k][Field E][Field F][Algebra k E][Algebra k F]
variable{U V M W A H S:Submodule k E}{p n d:ℕ}{s f:E}{φ:E →ₗ[k] F}
def quot(f:E)(M W:Submodule k E):Submodule k E:=
 span k {f⁻¹}*(W⊓(span k {f}*M))
theorem mem_quot(hf:f≠0){x:E}:
  x∈quot f M W↔x∈M∧f*x∈W:=by
 constructor
 · intro h
   obtain⟨y,hy,rfl⟩:=mem_span_singleton_mul.mp h
   rw[mul_inv_cancel_left₀ hf]
   refine⟨?_,hy.1⟩
   obtain⟨z,hz,rfl⟩:=mem_span_singleton_mul.mp hy.2
   rwa[inv_mul_cancel_left₀ hf]
 · rintro ⟨hx,hw⟩
   exact mem_span_singleton_mul.mpr ⟨f*x,⟨hw,mem_span_singleton_mul.mpr ⟨x,hx,rfl⟩⟩,
    inv_mul_cancel_left₀ hf _⟩
theorem quot_disjoint(hf:f≠0)(hd:W⊓(span k {f}*U)= ⊥):
  U⊓quot f M W= ⊥ := by
 apply bot_unique
 intro x hx
 have hh:f*x∈W⊓(span k {f}*U):=
  ⟨((mem_quot hf).mp hx.2).2,mem_span_singleton_mul.mpr ⟨x,hx.1,rfl⟩⟩
 rw[hd,Submodule.mem_bot,mul_eq_zero] at hh
 exact hh.resolve_left hf
theorem quot_stable(hf:f≠0)(h:S*M≤M)
  (hu:U≤M)(ha:U≤A)(hw:S*W≤W⊔span k {f}*U):
  S*quot f M W≤quot f M W⊔A:=by
 apply mul_le.mpr
 intro x hx y hy
 obtain⟨hy',hy''⟩:=(mem_quot hf).mp hy
 have hh:=hw (mul_mem_mul hx hy'')
 obtain⟨b,hb,c,hc,he⟩:=Submodule.mem_sup.mp hh
 obtain⟨z,hz,rfl⟩:=mem_span_singleton_mul.mp hc
 refine Submodule.mem_sup.mpr ⟨x*y-z,(mem_quot hf).mpr ?_,z,ha hz,sub_add_cancel _ _⟩
 refine⟨sub_mem (h (mul_mem_mul hx hy')) (hu hz),?_⟩
 rw[mul_sub,mul_left_comm f x,←he,add_sub_cancel_right]
 exact hb
theorem Growth.loss(g:Growth A d)(hx:Transcendental k s)
  (gs:Growth (pencil k s) n)(hp:0<p)(a:k)
  (hf:f=s^p-algebraMap k E a)(hf':f≠0)
  (hu:U.FG)(hn:finrank k U=n)(hc:Descent.Free k s U n)(ha:U≤A)
  (hm:pencil k s*M≤M)(hU:U≤M)(hk:span k {f}*M≤LinearMap.ker φ)
  (hh:H.FG)(hh':H≤M)(hH:H.map φ= ⊤)
  (hv:V.FG)(hv':(1:E)∈V)(hV:∀x∈M,Covered (pencil k s) (A*V) V x):
  finrank k F≤finrank k ↥((seg k s p*U).map φ)+d:=by
 let W:=seg k s p*U
 let T:=quot f M W
 have hW:W.FG:=(seg_fg k s _).mul hu
 let:=Module.Finite.iff_fg.mpr hW
 have hT:T.FG:=(fg_span_singleton _).mul (FG.of_finite (N:=W⊓span k {f}*M))
 have h₁:f∈pencil k s^p:=by
  rw[hf,pencil_pow]
  apply sub_mem (seg_mem k s (Nat.lt_succ_self p))
  rw[Algebra.algebraMap_eq_smul_one]
  exact smul_mem _ _ (seg_one k s (by omega))
 have h₂:pencil k s^p*M≤M:=pow_inside hm le_rfl _
 have h₃:W≤M:=by
  unfold W
  rw[←pencil_pred hp]
  exact pow_inside hm hU _
 have hi:=(gs.pow p).image hf' h₁ h₂ hk hW h₃ (block_lower hc hu _) hh hh' hH
 have h₄:pencil k s*W≤W⊔span k {f}*U:=by
  unfold W
  rw[←mul_assoc,hf,←Submodule.sup_mul]
  exact prod_mono ((shift k s p).trans (graph_block hp s a)) le_rfl
 have hs:=quot_stable hf' hm hU ha h₄
 obtain⟨l,hl⟩:=cover_finite gs.unit hT fun x h=>hV x ((mem_quot hf').mp h).1
 have hg:=g.stabilize hT hv hv' gs.unit gs.finite hs hl
 have hd:U⊓T= ⊥ := quot_disjoint hf' (by rw[hf];exact graph_disjoint hp a hc hu hn)
 let:=Module.Finite.iff_fg.mpr hu
 let:=Module.Finite.iff_fg.mpr hT
 let:=Module.Finite.iff_fg.mpr hg.finite
 have hb:=(finrank_mono (sup_le_sup ha (le_refl T))).trans (hg.rank hx gs)
 have he:=finrank_sup_add_finrank_inf_eq U T
 rw[hd,finrank_bot,hn] at he
 have ht:finrank k T=finrank k ↥(W⊓span k {f}*M):=
  translate_rank (inv_ne_zero hf') _
 exact hi.trans (Nat.add_le_add_left (ht.symm.le.trans (by omega)) _)
end
end
end Iris71.Height
end
end

/- IrisCurvePrimitive -/
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Polynomial Submodule
variable{k ι:Type} [Field k][Fintype ι]
variable{d m:ℕ}{f p q r:k[X]}
theorem short_quotient(hd:d=f.natDegree)(hp:0<d)(hm:0< m)
  (hr:r.natDegree<d+m)(hl:f*q+r=p)(ht:p.natDegree<d+m):
  q.natDegree< m:=by
 by_cases hq:q=0
 · simpa[hq] using hm
 have hf:f≠0:=by intro he;rw[he,natDegree_zero] at hd;omega
 have hs:=natDegree_sub_le p r
 rw[←eq_sub_iff_add_eq.mpr hl,natDegree_mul hf hq] at hs
 omega
theorem short_div(hd:d=f.natDegree)(hp:0<d)(hm:0< m)(h:d≤ m)
  (ht:p.natDegree<d+m):(p/f).natDegree< m:=by
 have hr:=(natDegree_mod_lt p (show f.natDegree≠0 by omega)).trans_le (hd ▸ h)
 exact short_quotient hd hp hm (hr.trans_le (Nat.le_add_left _ _)) (EuclideanDomain.div_add_mod p f) ht
theorem primitive_short{P:ι→k[X]}(H:Ideal.span (Set.range P)= ⊤)
  (i₀:ι)(hd:d=(P i₀).natDegree)(hp:0<d)
  (hb:∀i,(P i).natDegree≤d)
  (U:Submodule k k[X])(hU:∀i, ∀r:k[X],r.natDegree<d→ P i*r∈U)
  (ht:p.natDegree<d+d):p∈U:=by
 obtain⟨c,hc⟩:=Ideal.mem_span_range_iff_exists_fun.mp
  (show p∈Ideal.span (Set.range P) by rw[H];trivial)
 let f:=P i₀
 let a:=fun i=>c i%f
 let b:=fun i=>c i/f
 let q:= ∑i,b i*P i
 let r:= ∑i,P i*a i
 have ha (i:ι):(a i).natDegree<d:=by
  rw[hd]
  exact natDegree_mod_lt (c i) (show(P i₀).natDegree≠0 by omega)
 have hr:r.natDegree<d+d:=by
  refine lt_of_le_of_lt (natDegree_sum_le _ _) ?_
  apply Finset.sup_lt_iff (by omega:0<d+d) |>.mpr
  intro i _
  exact natDegree_mul_le.trans_lt (Nat.add_lt_add_of_le_of_lt (hb i) (ha i))
 have he:f*q+r=p:=by
  unfold q r
  rw[Finset.mul_sum,←Finset.sum_add_distrib,←hc]
  apply Finset.sum_congr rfl
  intro i _
  have hh:f*b i+a i=c i:=EuclideanDomain.div_add_mod _ _
  rw[mul_comm (P i),←mul_assoc,←add_mul,hh]
 have hq:=short_quotient hd hp (by omega:0<d) hr he ht
 rw[←he]
 apply add_mem (hU i₀ q hq)
 exact Submodule.sum_mem _ (fun i _=>hU i _ (ha i))
end Iris71.Height
end
end
section
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height

/- IrisCurveLower -/
section
open Module Submodule Polynomial
open Iris71.Descent
variable{k D L ι:Type} [Field k][Field D][Field L][Fintype ι][Algebra k L]
variable{s a:L}{A:Submodule k L}{d m:ℕ}{P:ι→k[X]}
theorem seg_eval(s:L){p:k[X]}(hp:p.natDegree<d):aeval s p∈seg k s d:=by
 rw[←sum_monomial_eq p]
 unfold Polynomial.sum
 rw[map_sum]
 apply Submodule.sum_mem
 intro i hi
 rw[aeval_monomial,←Algebra.smul_def]
 exact smul_mem _ _ (seg_mem k s ((le_natDegree_of_mem_supp i hi).trans_lt hp))
theorem tuple_growth(h:Ideal.span (Set.range P)= ⊤)(i:ι)(hd:d=(P i).natDegree)
  (hp:0<d)(hb:∀j,(P j).natDegree≤d)
  (hm:∀j,a*aeval s (P j)∈A)(m:ℕ){p:k[X]}(ht:p.natDegree<(m+1)*d):
  a^m*aeval s p∈A^m*seg k s d:=by
 induction m generalizing p with
 | zero=>
  rw[pow_zero,one_mul,pow_zero,one_mul]
  exact seg_eval s (by simpa using ht)
 | succ m ih=>
  let q:=p/P i
  let r:=p%P i
  have hr:r.natDegree<d:=hd.symm ▸ natDegree_mod_lt p (show(P i).natDegree≠0 by omega)
  have hv:d≤(m+1)*d:=by rw[Nat.succ_mul];omega
  have hq:q.natDegree<(m+1)*d:=
   short_div hd hp (hp.trans_le hv) hv (by rwa[add_comm,←Nat.succ_mul])
  have he:P i*q+r=p:=EuclideanDomain.div_add_mod _ _
  let W:=A^(m+1)*seg k s d
  let U:=W.comap ((LinearMap.mulLeft k (a^(m+1))).comp (aeval s).toLinearMap)
  have hy (j:ι) (v:k[X]) (h:v.natDegree<(m+1)*d):P j*v∈U:=by
   change a^(m+1)*aeval s (P j*v)∈A^(m+1)*seg k s d
   rw[map_mul,pow_succ' a,pow_succ' A,mul_assoc A,mul_mul_mul_comm a]
   exact mul_mem_mul (hm j) (ih h)
  change p∈U
  rw[←he]
  apply add_mem (hy i _ hq)
  exact primitive_short h i hd hp hb U (fun j v h=>hy j v (h.trans_le hv)) (by omega)
theorem tuple_span(h:Ideal.span (Set.range P)= ⊤)(i:ι)(hd:d=(P i).natDegree)
  (hp:0<d)(hb:∀j,(P j).natDegree≤d)
  (hm:∀j,a*aeval s (P j)∈A)(m:ℕ):
  span k {a^m}*seg k s ((m+1)*d)≤A^m*seg k s d:=by
 intro x hx
 obtain⟨r,hr,rfl⟩:=mem_span_singleton_mul.mp hx
 have ht:seg k s ((m+1)*d)≤(A^m*seg k s d).comap (LinearMap.mulLeft k (a^m)):=by
  apply span_le.mpr
  rintro _ ⟨j,rfl⟩
  change a^m*s^j.val∈A^m*seg k s d
  simpa only[map_pow,aeval_X] using tuple_growth h i hd hp hb hm m
   (p:=Polynomial.X^j.val) (by rw[natDegree_X_pow];exact j.isLt)
 exact ht hr
end
section
open Module Submodule Polynomial Iris71.Descent

/- IrisSpecialTail -/
section
variable{k E F:Type} [Field k][Field E][Field F][Algebra k E][Algebra k F]
variable{m d:ℕ}{s y:E}{Q:Fin m→k[X]}
def tail(Q:Fin m→k[X])(s y:E)(j:Fin m):E:=
 ∑i,if j.val≤ i.val then aeval s (Q i)*y^(i.val-j.val+1) else 0
theorem tail_short(Q:Fin m→k[X])(s y:E)(j:Fin m)
  (hQ:∀i,(Q i).natDegree≤d)(u:Fin m)(hu:u.val+1<j.val):
  tail Q s y j*y^u.val∈seg k s (d+1)*seg k y m:=by
 rw[tail,Finset.sum_mul]
 apply Submodule.sum_mem
 intro i _
 split
 · rw[mul_assoc,←pow_add]
   exact mul_mem_mul (seg_eval _ (Nat.lt_succ_of_le (hQ i))) (seg_mem _ _ (by omega))
 rw[zero_mul];exact zero_mem _
theorem tail_long(h: ∑i,aeval s (Q i)*y^i.val=0)
  (hQ:∀i,(Q i).natDegree≤d)(j u:Fin m)(hu:j.val≤u.val+1):
  tail Q s y j*y^u.val∈seg k s (d+1)*seg k y m:=by
 let b:=fun i:Fin m=>if i.val<j.val then aeval s (Q i)*y^(i.val+(u.val+1-j.val)) else 0
 have hb: ∑i,b i∈seg k s (d+1)*seg k y m:=by
  apply Submodule.sum_mem
  intro i _
  unfold b
  split
  · exact mul_mem_mul (seg_eval _ (Nat.lt_succ_of_le (hQ i))) (seg_mem _ _ (by omega))
  exact zero_mem _
 have he:tail Q s y j*y^u.val + ∑i,b i=0:=by
  rw[tail,Finset.sum_mul,←Finset.sum_add_distrib]
  conv_rhs=>rw[←zero_mul (y^(u.val+1-j.val)),←h,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  unfold b
  rcases lt_or_ge i.val j.val with h'|h'
  · rw[ite_eq_right h'.not_ge,zero_mul,zero_add,ite_eq_left h',mul_assoc,←pow_add]
  rw[ite_eq_left h',ite_eq_right h'.not_gt,add_zero,mul_assoc,mul_assoc,←pow_add,←pow_add,
   show i.val-j.val+1+u.val=i.val+(u.val+1-j.val) by omega]
 rw[eq_neg_of_add_eq_zero_left he]
 exact neg_mem hb
theorem tail_covered(h: ∑i,aeval s (Q i)*y^i.val=0)(j:Fin m):
  Covered (pencil k s) (seg k y m) (seg k y m) (tail Q s y j):=by
 let d:=Finset.univ.sup (fun i=>(Q i).natDegree)
 have hQ (i):(Q i).natDegree≤d:=Finset.le_sup (f:=fun i=>(Q i).natDegree) (Finset.mem_univ i)
 refine⟨d,?_⟩
 rw[pencil_pow]
 have hl:seg k y m≤(seg k s (d+1)*seg k y m).comap (LinearMap.mulLeft k (tail Q s y j)):=by
  apply span_le.mpr
  rintro _ ⟨u,rfl⟩
  rcases lt_or_ge (u.val+1) j.val with hh|hh
  · exact tail_short Q s y j hQ u hh
  exact tail_long h hQ j u hh
 exact fun _ hv=>hl hv
theorem tail_eval(s y:E)(j:Fin m)
  (h:∀i,j.val< i.val→aeval s (Q i)=0):
  tail Q s y j=aeval s (Q j)*y:=by
 unfold tail
 rw[Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
 · simp
 intro i _ hi
 split
 · rw[h i (by omega),zero_mul]
 rfl
theorem tail_map{R:Type} [CommRing R][Algebra k R](f:R →ₐ[k] E)
  (Q:Fin m→k[X])(s y:R)(j:Fin m):
  f (∑i,if j.val≤ i.val then aeval s (Q i)*y^(i.val-j.val+1) else 0) =
   tail Q (f s) (f y) j:=by
 rw[map_sum,tail]
 apply Finset.sum_congr rfl
 intro i _
 split<;>simp[aeval_algHom_apply]
end

/- IrisCurveClear -/
section
variable{k D ι:Type} [Field k][Field D][Fintype ι][Algebra k D]
variable{x:D}{m:ℕ}{c:ι→D}{i:ι}
theorem eval_seg{a:D}(ha:a∈seg k x m):∃p:k[X],aeval x p=a:=by
 have hl:seg k x m≤LinearMap.range (aeval (R:=k) x).toLinearMap:=by
  apply span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact⟨Polynomial.X^j.val,by simp⟩
 exact hl ha
theorem primitive_tuple_aux(P:ι→k[X])(hi:P i≠0):
  ∃g:k[X],g≠0∧ ∃Q:ι→k[X],Ideal.span (Set.range Q)= ⊤ ∧ ∀j,P j=g*Q j:=by
 let I:=Ideal.span (Set.range P)
 let g:=IsPrincipal.generator I
 have hs (j:ι):g∣P j:=
  (IsPrincipal.mem_iff_generator_dvd _).mp (Ideal.subset_span (Set.mem_range_self _))
 choose Q hQ using hs
 have hg:g≠0:=by intro hz;exact hi (by rw[hQ,hz,zero_mul])
 refine⟨g,hg,Q,?_,hQ⟩
 obtain⟨u,hu⟩:=Ideal.mem_span_range_iff_exists_fun.mp (IsPrincipal.generator_mem I)
 apply(Ideal.eq_top_iff_one _).mpr
 apply Ideal.mem_span_range_iff_exists_fun.mpr
 refine⟨u,mul_left_cancel₀ hg ?_⟩
 rw[mul_one,Finset.mul_sum]
 exact Eq.trans (Finset.sum_congr rfl fun j _=>by rw[mul_left_comm,←hQ]) hu
theorem primitive_tuple(hx:Transcendental k x)(hf:Fractions k D x)(hi:c i≠0):
  ∃(a:D) (Q:ι→k[X]),a≠0∧Ideal.span (Set.range Q)= ⊤ ∧
   ∀j,aeval x (Q j)=a*c j:=by
 have h (z:D):Admits x (1:Submodule k D) z:=by
  obtain⟨a,m,ha,hm,ha',hz⟩:=hf z
  exact⟨a,m,ha,hm,ha',by simpa using hz⟩
 obtain⟨a,m,ha,_,_,hz⟩:=Descent.clear (fg_span (R:=k) (Set.finite_range c)) fun z _=>h z
 have hp (j:ι):∃p:k[X],aeval x p=a*c j:=
  eval_seg (m:=m) (by simpa using hz _ (subset_span (Set.mem_range_self j)))
 choose P hP using hp
 have h₀:P i≠0:=by
  intro hz;exact mul_ne_zero ha hi (by rw[←hP,hz,map_zero])
 obtain⟨g,hg,Q,hQ,he⟩:=primitive_tuple_aux P h₀
 have h₁:=(map_ne_zero_iff _ (transcendental_iff_injective.mp hx)).mpr hg
 refine⟨(aeval x g)⁻¹*a,Q,mul_ne_zero (inv_ne_zero h₁) ha,hQ,?_⟩
 intro j
 rw[mul_assoc,←hP,he,map_mul,inv_mul_cancel_left₀ h₁]
end

/- IrisSpecialPoly -/
section
variable{k D E F:Type} [Field k][Field D][Field E][Field F]
variable[Algebra k D][Algebra k E][Algebra k F][Algebra D E][IsScalarTower k D E]
variable{m:ℕ}{Q:Fin m→k[X]}{x:D}{s:E}{V:Submodule k E}
theorem survives(h:Ideal.span (Set.range Q)= ⊤)(r:F):
  ∃j:Fin m,aeval r (Q j)≠0∧ ∀i,j.val< i.val→aeval r (Q i)=0:=by
 classical
 let I:=Finset.univ.filter fun i=>aeval r (Q i)≠0
 have hn:I.Nonempty:=by
  obtain⟨a,ha⟩:=Ideal.mem_span_range_iff_exists_fun.mp
   (show(1:k[X])∈Ideal.span (Set.range Q) by rw[h];trivial)
  by_contra hh
  have hz (i:Fin m):aeval r (Q i)=0:=
   by_contra fun hs=>hh ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩⟩
  have he:=DFunLike.congr_arg (aeval r) ha
  simp[hz] at he
 obtain⟨j,hj,hm⟩:=Finset.exists_max_image I Fin.val hn
 refine⟨j,(Finset.mem_filter.mp hj).2,?_⟩
 intro i hi
 by_contra hz
 exact hi.not_ge (hm i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩))
theorem primitive_eq[Module.Finite D E](hx:Transcendental k x)(hf:Fractions k D x)
  (y:E)(r:F):
  ∃(m:ℕ) (Q:Fin m→k[X]) (j:Fin m),aeval r (Q j)≠0 ∧
   (∀i,j.val< i.val→aeval r (Q i)=0) ∧
   ∑i,aeval (algebraMap D E x) (Q i)*y^i.val=0:=by
 let P:=minpoly D y
 let c:=fun i:Fin (P.natDegree+1)=>P.coeff i.val
 have hh:c ⟨P.natDegree,Nat.lt_succ_self _⟩≠0:=
  leadingCoeff_ne_zero.mpr (minpoly.ne_zero (IsIntegral.of_finite _ _))
 obtain⟨t,Q,_,hg,hQ⟩:=primitive_tuple hx hf hh
 obtain⟨j,hj,hs⟩:=survives hg r
 refine⟨_,Q,j,hj,hs,?_⟩
 have hn: ∑i,c i•y^i.val=0:=by
  unfold c
  rw[Fin.sum_univ_eq_sum_range fun i=>P.coeff i•y^i,←aeval_eq_sum_range]
  exact minpoly.aeval _ _
 conv_rhs=>rw[←smul_zero t,←hn,Finset.smul_sum]
 let e:=IsScalarTower.toAlgHom k D E
 apply Finset.sum_congr rfl
 intro i _
 change aeval (e x) _*_=_
 rw[aeval_algHom_apply,hQ,←mul_smul,Algebra.smul_def]
 rfl
theorem inverse_poly[Module.Finite k F](r:F)(P:k[X]):
  ∃R:k[X],aeval r R=(aeval r P)⁻¹:=by
 have hi:(aeval r P)⁻¹∈Algebra.adjoin k {r}:=by
  have hh:Algebra.adjoin k {aeval r P}≤Algebra.adjoin k {r}:=by
   apply Algebra.adjoin_le
   rw[Set.singleton_subset_iff,Algebra.adjoin_singleton_eq_range_aeval]
   exact⟨P,rfl⟩
  exact hh (IsIntegral.of_finite _ _).inv_mem_adjoin
 rw[Algebra.adjoin_singleton_eq_range_aeval] at hi
 exact hi
theorem Covered.polynomial{y:E}(hy:Covered (pencil k s) V V y)(P:k[X]):
  Covered (pencil k s) V V (aeval s P*y):=by
 obtain⟨m,hm⟩:=hy
 refine⟨P.natDegree+m,?_⟩
 intro z hz
 rw[mul_assoc,pow_add,mul_assoc,pencil_pow]
 exact mul_mem_mul (seg_eval s (Nat.lt_succ_self _)) (hm z hz)
end
end
end Iris71.Height
end
end
end
end
namespace Koala7014.IsolatedJet22J
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
open Koala7014.Bezout4Cap (Cap4)
/-- Absorb rounding at large degrees. At small degrees the fixed charge suffices. -/
theorem lam_upper{s:Cap4}(hs:s.2.1≤ s.1){h:ℕ}(hl:980≤h)(hh:h≤5433):
  lamMode1 178363 (131071+h) s≤ max 18720360 ((9920+h)*s.1+122920*s.2.1):=by
 have hx:(131071+h-121358)*(s.1-s.2.1)+235368+(131071+h)*s.2.1 =
   (9713+h)*s.1+121358*s.2.1+235368:=by
  rw[show 131071+h-121358=9713+h by omega]
  nlinarith only[congrArg (fun x=>(9713+h)*x) (Nat.sub_add_cancel hs)]
 unfold lamMode1
 rw[hx]
 rcases le_or_gt ((9713+h)*s.1+121358*s.2.1+235368) 18720360 with he|he
 · exact le_max_of_le_left he
 have hc:235368≤207*s.1+1562*s.2.1:=by
  have hu:=Nat.mul_le_mul_right s.1 (show 9713+h≤15146 by omega)
  omega
 apply le_max_of_le_right
 linarith only[hc]

theorem lam_scale{s:Cap4}(hs:s.2.1≤ s.1){h:ℕ}(hl:980≤h)(hh:h≤5433):
  (lamMode1 178363 (131071+h) s:ℚ)≤ max 18720360 ((9920+(h:ℚ))*s.1+122920*s.2.1):=by
 exact_mod_cast lam_upper hs hl hh

end Koala7014.IsolatedJet22J
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisPhysicalSeed -/
noncomputable section
namespace Iris71.Physical
set_option backward.isDefEq.respectTransparency false
open Koala7000.IsolatedJet22J Iris71.Parameter
variable{Ω D:Type} [Field Ω][Field D][Algebra BaseField Ω][Algebra Ω D]
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
theorem with_seed(E:Type)[Field E][Algebra Ω E][Algebra D E]
  [IsScalarTower Ω D E]{d:D}(ht:Transcendental Ω d){P:Prop}
  (h:∀[Algebra BaseField E][IsScalarTower BaseField Ω E]
   [Algebra RatZ D][Algebra RatZ E][IsScalarTower BaseField RatZ E]
   [IsScalarTower RatZ D E],seed E=algebraMap D E d→ P):P:=by
 let:Algebra BaseField D:=((algebraMap Ω D).comp (algebraMap BaseField Ω)).toAlgebra
 let:IsScalarTower BaseField Ω D:=IsScalarTower.of_algebraMap_eq fun _=>rfl
 let:Algebra BaseField E:=((algebraMap D E).comp (algebraMap BaseField D)).toAlgebra
 let:IsScalarTower BaseField Ω E:=IsScalarTower.of_algebraMap_eq fun x=>
  (IsScalarTower.algebraMap_apply Ω D E (algebraMap BaseField Ω x)).symm
 have hd:Transcendental BaseField d:=
  Transcendental.restrictScalars (algebraMap BaseField Ω).injective ht
 let θ:RatZ →ₐ[BaseField] D:=IsFractionRing.liftAlgHom (transcendental_iff_injective.mp hd)
 let:Algebra RatZ D:=θ.toAlgebra
 let:Algebra RatZ E:=((algebraMap D E).comp θ.toRingHom).toAlgebra
 let:IsScalarTower RatZ D E:=IsScalarTower.of_algebraMap_eq fun _=>rfl
 let:IsScalarTower BaseField RatZ E:=IsScalarTower.of_algebraMap_eq fun x=>
  congrArg (algebraMap D E) (θ.commutes x).symm
 apply h
 change algebraMap D E (θ (algebraMap (Polynomial BaseField) RatZ Polynomial.X))=_
 unfold θ
 rw[IsFractionRing.liftAlgHom_apply,IsFractionRing.lift_algebraMap]
 exact congrArg (algebraMap D E) (Polynomial.aeval_X d)
end Iris71.Physical
end

/- IrisGeoPrice -/
noncomputable section
namespace Iris71.Geo
set_option backward.isDefEq.respectTransparency false
open Module Atlas71.Multi Koala73.Geometry Iris71.Physical Iris71.Parameter
open MvPolynomial (aeval)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Quartz71.Curve (Keep Admissible point4)
open Quartz71.Census (Rectangle rectPoint)
open Koala7014.Bezout4Cap (Cap4 Chamber4 Support4Cap3)
open Koala7014.IsolatedJet22J (lamMode1 Kcost1)
open Soft.Twist (σ)
variable{J:Ideal R}{E:Type} [Field E][Algebra Ω E]
variable{f:R →ₐ[Ω] E}{w:K}{G:Decoders}{Γ t:Finset K}{h:ℕ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
def U:System:=varied Ω (MvPolynomial.X 0:R)
def pick(s:Cap4):Keep:=⟨decide (1≤ s.2.1),decide (1≤ s.2.2.1)⟩
theorem pick_ok(s:Cap4):Admissible (pick s) s:=by simp[Admissible,pick];omega
theorem pick_coords(f:R →ₐ[Ω] E){s:Cap4}(hch:Chamber4 s)(hp:1≤ s.1):
  ∀i,jet f (pick s) i=0∨Finsupp.single i 1∈Quartz71.Census.Slice s:=by
 intro i
 unfold Chamber4 at hch
 fin_cases i
 · exact .inr (by simp[Quartz71.Census.Slice,Support4Cap3,hp])
 · by_cases hh:1≤ s.2.1
   · exact .inr (by simp[Quartz71.Census.Slice,Support4Cap3];omega)
   · exact .inl (by simp[jet,pick,hh])
 · by_cases hh:1≤ s.2.2.1
   · exact .inr (by simp[Quartz71.Census.Slice,Support4Cap3];omega)
   · exact .inl (by simp[jet,pick,hh])
theorem value_mem(f:R →ₐ[Ω] E):f (MvPolynomial.X 0)∈U.map f.toLinearMap:=
 ⟨_,Submodule.subset_span (by simp),rfl⟩
theorem conjugate_mem(f:R →ₐ[Ω] E)(w:K):conjugate f w∈T.map f.toLinearMap:=by
 rw[T_varied]
 refine⟨MvPolynomial.X 4+MvPolynomial.C (label (σ w)),?_,?_⟩
 · apply Submodule.add_mem
   · exact Submodule.subset_span (by simp)
   · change algebraMap Ω R _∈_
     rw[Algebra.algebraMap_eq_smul_one]
     exact Submodule.smul_mem _ _ (varied_good _).1
 · rw[AlgHom.toLinearMap_apply,map_add,conjugate]
   exact congrArg (_ + ·) (f.commutes _)
variable[Algebra (Generic 1) E][IsScalarTower Ω (Generic 1) E][Module.Finite (Generic 1) E]
theorem Fibre.jet_price(hf:Fibre J f)(hd:dim J≤1)(hu:Nonconstant J 0)
  (hz:On G w J Γ)(p:Packet G w t h)(hl:980≤h)(hh:h≤5433)(hΓ:Γ⊆t)
  (hn:lineN J<p7000){s:Cap4}(hch:Chamber4 s)(hp:1≤ s.1)
  (heps:1000*lamMode1 178363 (131071+h) s<129*p7000)
  {W:System}(hW:Good W)
  (hw:∀m∈Quartz71.Census.Slice s,Physical.value (jet f (pick s)) m∈W.map f.toLinearMap)
  (hspan:∀q,aeval (R:=Generic 1) (jet f (pick s)) q ∈
   space (Generic 1) (jet f (pick s)) (Quartz71.Census.Slice s)):
  (10000:ℚ)*Γ.card≤(Kcost1 178363 (131071+h) s:ℚ)*mixed J [W]:=by
 obtain⟨r,B,V,F,a,hI,he⟩:=p.input hl hh
 rw[←he] at heps ⊢
 rw[hf.degree] at hn
 apply with_seed E (trans (label w))
 intro _ _ _ _ _ _ hs
 have h0:Transcendental BaseField (f (MvPolynomial.X 0)):=
  Transcendental.restrictScalars (algebraMap BaseField Ω).injective (coordinate_trans hf.vanish hu)
 exact(hf.jet_data hd hz hs (pick s)).jet hI hΓ hs (by exact_mod_cast hn) h0
  (pick_ok s) hch hp heps (pick_coords f hch hp) hW hw hspan
theorem Fibre.rectangle_price(hf:Fibre J f)(hd:dim J≤1)(hu:Nonconstant J 0)
  (ht:Nonconstant J 4)(hz:On G w J Γ)(p:Packet G w t h)
  (hl:980≤h)(hh:h≤5433)(hΓ:Γ⊆t)
  (hn:lineN J<p7000){b:ℕ}(hb:1≤b)
  (hspan:∀q,aeval (R:=Generic 1) (pair f w) q ∈
   space (Generic 1) (pair f w) (Rectangle 1000 b)):
  (10000:ℚ)*Γ.card≤89000*(1000*mixed J [U]+b*lineR J):=by
 obtain⟨r,B,V,F,a,hI,_⟩:=p.input hl hh
 rw[hf.degree] at hn
 apply with_seed E (trans (label w))
 intro _ _ _ _ _ _ hs
 have h0:Transcendental BaseField (f (MvPolynomial.X 0)):=
  Transcendental.restrictScalars (algebraMap BaseField Ω).injective (coordinate_trans hf.vanish hu)
 have h1:Transcendental BaseField (conjugate f w):=
  Transcendental.restrictScalars (algebraMap BaseField Ω).injective (conjugate_trans hf.vanish ht w)
 exact(hf.rect_data hd hz hs).rectangle hI hΓ hs (by exact_mod_cast hn) hb h0 h1 rfl
  (varied_good _) (value_mem f) (box_good ..) (conjugate_mem f w) hspan
end Iris71.Geo
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section

/- IrisPriceDual -/
section
namespace Iris71.Dual
open Koala7014.Bezout4Cap (Cap4)
open Koala7014.IsolatedJet22J (lamMode1 Kcost1)
open Iris71.Geo (p7000)
variable{N D n h:ℕ}{x:ℚ}
theorem reciprocal_active(hx:0<reciprocal x):x<274860000:=by
 by_contra! hh
 have he:max 0 (1-x/274860000)=0:=max_eq_left (by linarith)
 norm_num[reciprocal,he] at hx
theorem active_lam(hn:(n:ℚ)≤x)(hx:0<reciprocal x):
  1000*n<129*p7000:=by
 have hn':=hn.trans_lt (reciprocal_active hx)
 have hi:n<274860000:=by exact_mod_cast hn'
 unfold p7000
 omega
theorem exact_ceiling(hn:N≤D):
  ((40000*D*(D+N)+N*N-1)/(N*N))*(N*N)≤40010*D*(D+N):=by
 have h₁:=Nat.div_mul_le_self (40000*D*(D+N)+N*N-1) (N*N)
 have h₂:=Nat.sub_le (40000*D*(D+N)+N*N) 1
 have h₃:=Nat.mul_le_mul hn (Nat.le_add_left N D)
 nlinarith only[h₁,h₂,h₃]
theorem reciprocal_scaled(hn:0<N)(hd:N≤D)
  (hx:(274860000:ℚ)*(1-(N:ℚ)/D)≤x):
  reciprocal x*((40000*D*(D+N)+N*N-1)/(N*N):ℕ)≤10000:=by
 let e:=(N:ℚ)/D
 let m:=(40000*D*(D+N)+N*N-1)/(N*N)
 have hd₀:0<D:=hn.trans_le hd
 have he:0<e:=by unfold e;positivity
 have h₁:reciprocal x≤e^2/(4001/1000*(1+e)):=by
  apply(reciprocal_anti hx).trans
  unfold reciprocal
  dsimp only
  apply(min_le_right _ _).trans
  rw[show 1-274860000*(1-(N:ℚ)/D)/274860000=e from by unfold e;ring,max_eq_right he.le]
 apply(mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg m)).trans
 rw[div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
 have ha:(m:ℚ)*(N*N:ℚ)≤40010*D*((D:ℚ)+N):=by exact_mod_cast exact_ceiling hd
 unfold e
 field_simp
 linarith only[ha]
theorem reciprocal_cost{T k:ℕ}{s:Cap4}
  (hn:(lamMode1 T k s:ℚ)≤x)(hx:0<reciprocal x):
  reciprocal x*Kcost1 T k s≤10000:=by
 let l:=lamMode1 T k s
 let D:=129*p7000
 let N:=D-1000*l
 have hm:1000*l<D:=active_lam hn hx
 have hd:N≤D:=Nat.sub_le _ _
 have hN:0<N:=Nat.sub_pos_of_lt hm
 have hq:(274860000:ℚ)*(1-(N:ℚ)/D)≤x:=by
  apply le_trans _ hn
  change _≤(l:ℚ)
  unfold N
  rw[Nat.cast_sub hm.le]
  norm_num[D,p7000]
  linarith only[Nat.cast_nonneg (α:=ℚ) l]
 unfold Kcost1
 dsimp only
 rw[Nat.cast_max,mul_max_of_nonneg _ _ hx.le]
 apply max_le
 · norm_num
   have hh:reciprocal x≤10/89:=min_le_left _ _
   linarith only[hh]
 exact reciprocal_scaled hN hd hq
end Iris71.Dual
end
namespace Iris71.Height
open Module Submodule Polynomial Iris71.Descent

/- IrisSpecialLifts -/
section
variable{k D E F ι:Type} [Field k][Field D][Field E][Field F]
variable[Algebra k D][Algebra k E][Algebra k F][Algebra D E][IsScalarTower k D E]
variable{x:D}{s y:E}{S V W A:Submodule k E}{B:Subalgebra k E}
def Stable(S:Submodule k E)(y:E):Prop:=
 ∃V:Submodule k E,V.FG∧(1:E)∈V∧Covered S V V y
theorem stable_lift[Module.Finite D E][Module.Finite k F]
  (hx:Transcendental k x)(hf:Fractions k D x)(hs:algebraMap D E x∈B)
  (e:B →ₐ[k] F)(y:B):
  ∃z:B,e z=e y∧Stable (pencil k (algebraMap D E x)) z.val:=by
 let s:B:=⟨_,hs⟩
 obtain⟨m,Q,j,hj,hz,h⟩:=primitive_eq hx hf y.val (e s)
 obtain⟨R,hR⟩:=inverse_poly (e s) (Q j)
 let z:B:= ∑i,if j.val≤ i.val then aeval s (Q i)*y^(i.val-j.val+1) else 0
 refine⟨aeval s R*z,?_,seg k y.val m,seg_fg ..,seg_one _ _ (Nat.zero_lt_of_lt j.isLt),?_⟩
 · have he:e z=tail Q (e s) (e y) j:=tail_map e Q s y j
   rw[map_mul,he,←aeval_algHom_apply,hR,tail_eval _ _ j hz,inv_mul_cancel_left₀ hj]
 · have he:B.val z=tail Q (algebraMap D E x) y.val j:=tail_map B.val Q s y j
   change Covered _ _ _ (B.val (aeval s R*z))
   rw[map_mul,he,←aeval_algHom_apply]
   exact(tail_covered h j).polynomial R
theorem Covered.mul(hc:Covered S V V y)(W:Submodule k E):Covered S (V*W) (V*W) y:=by
 obtain⟨m,hm⟩:=hc
 have hh:span k {y}*V≤S^m*V:=by
  intro x hx
  obtain⟨v,hv,rfl⟩:=mem_span_singleton_mul.mp hx
  exact hm _ hv
 have he:=prod_mono hh (le_refl W)
 rw[mul_assoc,mul_assoc] at he
 exact⟨m,fun _ hx=>he (mul_mem_mul (mem_span_singleton_self _) hx)⟩
theorem stable_collection(Y₀:ι→E)(h:∀i,Stable S (Y₀ i))(I:Finset ι):
  ∃V:Submodule k E,V.FG∧(1:E)∈V∧ ∀i∈I,Covered S V V (Y₀ i):=by
 classical
 induction I using Finset.induction with
 | empty=>exact⟨span k {1},fg_span_singleton _,mem_span_singleton_self _,by simp⟩
 | @insert i I hi ih=>
  obtain⟨V,hv,hv',hV⟩:=ih
  obtain⟨W,hw,hw',hW⟩:=h i
  refine⟨V*W,hv.mul hw,by simpa using mul_mem_mul hv' hw',?_⟩
  intro l hl
  rcases Finset.mem_insert.mp hl with rfl|hl
  · rw[mul_comm V];exact hW.mul V
  exact(hV _ hl).mul W
theorem stable_basis[Module.Finite D E][Module.Finite k F]
  (hx:Transcendental k x)(hf:Fractions k D x)(hs:algebraMap D E x∈B)
  (e:B →ₐ[k] F)(he:Function.Surjective e)(ha:(1:E)∈A)
  (φ:E →ₗ[k] F)(hφ:∀z:B,φ z.val=e z):
  ∃(V H:Submodule k E),V.FG∧(1:E)∈V∧H.FG∧H.map φ= ⊤ ∧
   H≤B.toSubmodule⊓room (pencil k (algebraMap D E x)) (A*V) V (pencil_unit _ _):=by
 let b:=Module.finBasis k F
 have h (i):∃z:B,e z=b i∧Stable (pencil k (algebraMap D E x)) z.val:=by
  obtain⟨y,hy⟩:=he (b i)
  obtain⟨z,hz,hz'⟩:=stable_lift hx hf hs e y
  exact⟨z,hz.trans hy,hz'⟩
 choose z hz hm using h
 let y:=fun i=>(z i).val
 obtain⟨V,hv,hv',hV⟩:=stable_collection y hm Finset.univ
 refine⟨V,span k (Set.range y),hv,hv',fg_span (Set.finite_range _),?_,?_⟩
 · have hh:φ ∘ y=b:=funext fun i=>(hφ (z i)).trans (hz i)
   rw[Submodule.map_span,←Set.range_comp,hh,b.span_eq]
 · apply span_le.mpr
   rintro _ ⟨i,rfl⟩
   refine⟨(z i).property,?_⟩
   obtain⟨m,h₁⟩:=hV i (Finset.mem_univ _)
   exact⟨m,fun t ht=>prod_mono le_rfl (le_inc ha V) (h₁ t ht)⟩
end

/- IrisSpecialDefect -/
section
variable{k D E F:Type} [Field k][Field D][Field E][Field F]
variable[Algebra k D][Algebra k E][Algebra k F][Algebra D E][IsScalarTower k D E]
variable{x:D}{s:E}{A U:Submodule k E}{B:Subalgebra k E}
variable{J:Submodule k F}{p d:ℕ}
theorem subalgebra_stable{s:E}(hs:s∈B):
  pencil k s*B.toSubmodule≤B.toSubmodule:=by
 rw[pencil_mul]
 apply sup_le le_rfl
 intro x hx
 obtain⟨y,hy,rfl⟩:=mem_span_singleton_mul.mp hx
 exact B.mul_mem hs hy
theorem residue(e:B →ₐ[k] F)(φ:E →ₗ[k] F)
  (hφ:∀z:B,φ z.val=e z)(hs:s∈B)
  (hu:U≤B.toSubmodule)(hi:∀y:B,y.val∈U→e y∈J)
  (hj:∀z∈J,e ⟨s,hs⟩*z∈J)(m:ℕ):
  (pencil k s^m*U).map φ≤J:=by
 induction m with
 | zero=>
  rw[pow_zero,one_mul]
  rintro _ ⟨y,hy,rfl⟩
  exact(hφ ⟨y,hu hy⟩).symm ▸ hi ⟨y,hu hy⟩ hy
 | succ m ih=>
  rw[pow_succ',mul_assoc,pencil_mul,Submodule.map_sup]
  apply sup_le ih
  rintro _ ⟨y,hy,rfl⟩
  obtain⟨a,ha,rfl⟩:=mem_span_singleton_mul.mp hy
  let b:B:=⟨a,pow_inside (subalgebra_stable hs) hu m ha⟩
  have hh:e b∈J:=by rw[←hφ];exact ih ⟨a,ha,rfl⟩
  change φ ((⟨s,hs⟩*b:B).val)∈J
  rw[hφ,map_mul]
  exact hj _ hh
variable[Module.Finite D E][Module.Finite k F]
theorem free_columns(hx:Transcendental k x)(ha:span D (A:Set E)= ⊤):
  ∃U:Submodule k E,U.FG∧U≤A∧finrank k U=finrank D E ∧
   Descent.Free k (algebraMap D E x) U (finrank D E):=by
 obtain⟨b,hb,_,hi⟩:=exists_fun_fin_finrank_span_eq D (A:Set E)
 have hn:finrank D E=finrank D (span D (A:Set E)):=by rw[ha,finrank_top]
 let u:=b ∘ Fin.cast hn
 have hu:LinearIndependent D u:=hi.comp _ (Fin.cast_injective _)
 refine⟨span k (Set.range u),fg_span (Set.finite_range _),?_,?_,?_⟩
 · exact span_le.mpr fun _ ⟨i,he⟩=>he ▸ hb _
 · rw[finrank_span_eq_card (hu.restrict_scalars' k),Fintype.card_fin]
 exact free_basis hx hu (fun i=>subset_span (Set.mem_range_self _))
theorem graph_ne(hx:Transcendental k x)(hp:0<p)(a:k):
  algebraMap D E x^p-algebraMap k E a≠0:=by
 intro he
 have hh:Transcendental k (algebraMap D E x):=
  (transcendental_algebraMap_iff (algebraMap D E).injective).mpr hx
 apply hh
 exact⟨Polynomial.X^p-C a,X_pow_sub_C_ne_zero hp a,by simpa using he⟩
theorem Growth.defect(g:Growth A d)(hx:Transcendental k x)(hf:Fractions k D x)
  (gs:Growth (pencil k (algebraMap D E x)) (finrank D E))
  (hA:span D (A:Set E)= ⊤)(ha:A≤B.toSubmodule)
  (e:B →ₐ[k] F)(he:Function.Surjective e)
  (hs:algebraMap D E x∈B)(hp:0<p)(a:k)
  (h:e ⟨_,hs⟩^p=algebraMap k F a)
  (hi:∀y:B,y.val∈A→e y∈J)(hj:∀z∈J,e ⟨_,hs⟩*z∈J):
  finrank k F≤finrank k J+d:=by
 let s:=algebraMap D E x
 let S:=pencil k s
 let f:=s^p-algebraMap k E a
 obtain⟨φ,hφ⟩:=LinearMap.exists_extend (p:=B.toSubmodule) e.toLinearMap
 have he' (z:B):φ z.val=e z:=DFunLike.congr_fun hφ z
 obtain⟨U,hu,hU,hn,hfree⟩:=free_columns hx hA
 obtain⟨V,H,hv,hv',hh,hH,hM⟩:=stable_basis hx hf hs e he g.unit φ he'
 let M:=B.toSubmodule⊓room S (A*V) V gs.unit
 have h₁:S*M≤M:=le_inf ((prod_mono le_rfl inf_le_left).trans (subalgebra_stable hs))
  ((prod_mono le_rfl inf_le_right).trans (room_stable gs.unit _ _))
 have h₂:U≤M:=by
  refine le_inf (hU.trans ha) ?_
  intro u h
  exact⟨0,fun v hv=>by rw[pow_zero,one_mul];exact mul_mem_mul (hU h) hv⟩
 have h₃:span k {f}*M≤LinearMap.ker φ:=by
  intro z hz
  obtain⟨y,hy,rfl⟩:=mem_span_singleton_mul.mp hz
  let b:B:=⟨y,hy.1⟩
  change φ (((⟨s,hs⟩^p-algebraMap k B a)*b:B).val)=0
  rw[he',map_mul,map_sub,map_pow,e.commutes,h,sub_self,zero_mul]
 have ht:Transcendental k s:=
  (transcendental_algebraMap_iff (algebraMap D E).injective).mpr hx
 have h₄:=g.loss ht gs hp a rfl (graph_ne hx hp a) hu hn hfree hU h₁ h₂ h₃
  hh hM hH hv hv' (fun _ h=>h.2)
 rw[←pencil_pred hp] at h₄
 exact h₄.trans (Nat.add_le_add_right (finrank_mono
  (residue e φ he' hs (hU.trans ha) (fun z hz=>hi z (hU hz)) hj _)) _)
end
end Iris71.Height

/- IrisSpecialSeeds -/
section
namespace Iris71.Geo.Cut
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Height
open MvPolynomial (aeval)
abbrev Kt:=Generic 1
abbrev Kts:=Param Kt (Fin 1)
abbrev Rt:=MvPolynomial (Fin 4) Kt
abbrev Rts:=MvPolynomial (Fin 3) Kts
abbrev vt:R →ₐ[Ω] Rt:=generic slotsT Ω
def duo:(Fin 1 ⊕ Fin 1) ≃ Fin 2:=finSumFinEquiv
def lastSlot:(Fin 3 ⊕ Fin 1) ≃ Fin 4:=finSumFinEquiv
abbrev sy:MvPolynomial (Fin 1) Kt →ₐ[Kt] Rt:=aeval (seedPoly lastSlot Kt)
abbrev st:MvPolynomial (Fin 2) Ω →ₐ[Ω] R:=aeval (seedPoly slots Ω)
abbrev sv:Rt →ₐ[Kt] Rts:=generic lastSlot Kt
theorem square(x:MvPolynomial (Fin 2) Ω):
  vt (st x)=sy (generic duo Ω x):=by
 have he:vt.comp st=(sy.restrictScalars Ω).comp (generic duo Ω):=by
  ext i:1
  rw[AlgHom.comp_apply,AlgHom.comp_apply,MvPolynomial.aeval_X]
  change vt (seedPoly slots Ω i)=sy (generic duo Ω (MvPolynomial.X i))
  fin_cases i
  · change generic slotsT Ω (MvPolynomial.X (slotsT (.inl 3))) =
     sy (generic duo Ω (MvPolynomial.X (duo (.inl 0))))
    rw[generic_left,generic_left,MvPolynomial.aeval_X]
    rfl
  · change generic slotsT Ω (seedPoly slotsT Ω 0)=sy (generic duo Ω (seedPoly duo Ω 0))
    rw[generic_right,generic_right,sy.commutes]
 exact DFunLike.congr_fun he x
variable{C:Ideal R}
theorem after_t(ht:Nonconstant C 4)(hp:C.IsPrime)(h:seedIdeal C= ⊥):
  independent lastSlot (C.map vt):=by
 apply bot_unique
 intro x hx
 change sy x∈C.map vt at hx
 obtain⟨a,b,ha,hb⟩:=generic_cover duo x
 have ha':st a∈C:=by
  have hc:=(generic_prime slotsT hp (independent_slotsT hp ht)).2
  rw[←hc,Ideal.mem_comap]
  change vt (st a)∈C.map vt
  rw[square,ha,map_mul]
  exact Ideal.mul_mem_right _ _ hx
 have he:a∈C.comap st:=ha'
 rw[show C.comap st= ⊥ from independent_slots h,Ideal.mem_bot] at he
 rw[he,map_zero] at ha
 exact Ideal.mem_bot.mpr (eq_zero_of_ne_zero_of_mul_right_eq_zero hb.ne_zero ha.symm)
end Iris71.Geo.Cut
end
end
end

/- IrisSpecialCurve -/
noncomputable section
namespace Iris71.Geo.Cut
set_option backward.isDefEq.respectTransparency false
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Descent
open Atlas71 (Cover cover_from_ratios)
open Iris71.Parameter
variable{E F:Type} [Field E][Field F]
variable[Algebra Kt E][Algebra Kts E][IsScalarTower Kt Kts E]
variable[Algebra Kt F]
variable{P:Ideal Rt}{h:Rt →ₐ[Kt] E}{g:Rts →ₐ[Kts] E}
variable{f:Rt →ₐ[Kt] F}{A:Submodule Kt Rt}{J:Submodule Kt F}{d p:ℕ}
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
theorem full_cover(hc:∀x,g (sv x)=h x)(hg:Function.Surjective g):
  Cover ((standard (Fin 4) Kt).map h.toLinearMap):=by
 apply cover_from_ratios
 intro x
 obtain⟨q,hq⟩:=hg x
 obtain⟨a,b,ha,hb⟩:=generic_cover lastSlot q
 have hn:h b≠0:=by rw[←hc];exact(hb.map g).ne_zero
 have he:h b*x=h a:=by rw[←hc,←hc];unfold sv;rw[ha,map_mul,hq,mul_comm]
 refine⟨a.totalDegree+b.totalDegree,h b,hn,?_,?_⟩
 · rw[←Submodule.map_pow,standard_pow]
   exact⟨_,(MvPolynomial.mem_restrictTotalDegree ..).mpr (Nat.le_add_left _ _),rfl⟩
 · rw[he,←Submodule.map_pow,standard_pow]
   exact⟨_,(MvPolynomial.mem_restrictTotalDegree ..).mpr (Nat.le_add_right _ _),rfl⟩
theorem first_eq(hc:∀x,g (sv x)=h x):
  h (MvPolynomial.X 3)=algebraMap Kts E (parameter (0:Kt)):=by
 have he:=hc (seedPoly lastSlot Kt 0)
 unfold sv at he
 rw[generic_right,g.commutes] at he
 rw[parameter,map_zero,add_zero]
 exact he.symm
theorem first_pencil(hc:∀x,g (sv x)=h x):
  (varied Kt (seedPoly lastSlot Kt 0)).map h.toLinearMap =
   Height.pencil Kt (algebraMap Kts E (parameter (0:Kt))):=by
 rw[←first_eq hc,varied,Submodule.map_span,Height.pencil,Submodule.one_eq_span,
  ←Submodule.span_union]
 simp only[Set.image_insert_eq,Set.image_singleton,AlgHom.toLinearMap_apply,map_one]
 rfl
theorem fibre_cut(hP:∀x,x∈P↔h x=0)(hd:dim P≤1)
  (hc:∀x,g (sv x)=h x)(hg:Function.Surjective g)
  (hn:mixed P (directions Kt (seedPoly lastSlot Kt))=finrank Kts E)
  [Module.Finite Kts E][Module.Finite Kt F]
  (hA:Good A)(ha:mixed P [A]=d)
  (hs:span Kts (A.map h.toLinearMap:Set E)= ⊤)
  (hf:Function.Surjective f)(hu:P≤RingHom.ker f)
  (hp:0<p)(a:Kt)(he:f (MvPolynomial.X 3)^p=algebraMap Kt F a)
  (hi:∀x∈A,f x∈J)(hj:∀z∈J,f (MvPolynomial.X 3)*z∈J):
  finrank Kt F≤finrank Kt J+d:=by
 let:Infinite Kt:=Infinite.of_injective _ (algebraMap Ω Kt).injective
 have hh:=full_cover hc hg
 have gA:=degree_growth hP hd hh hA ha
 rw[directions_single] at hn
 have gS:=degree_growth hP hd hh (varied_good _) hn
 rw[first_pencil hc] at gS
 have hle:RingHom.ker h.rangeRestrict.toRingHom≤RingHom.ker f.toRingHom:=by
  intro x hx
  exact hu ((hP x).mpr (congrArg Subtype.val (show h.rangeRestrict x=0 from hx)))
 let e:=AlgHom.liftOfSurjective h.rangeRestrict h.rangeRestrict_surjective f hle
 have ep:=AlgHom.liftOfSurjective_surjective h.rangeRestrict h.rangeRestrict_surjective f hle hf
 have eq (x:Rt):e (h.rangeRestrict x)=f x:=AlgHom.liftOfSurjective_apply ..
 have hr:algebraMap Kts E (parameter (0:Kt))∈h.range:=
  ⟨_,first_eq hc⟩
 have hy:e ⟨_,hr⟩=f (MvPolynomial.X 3):=by
  rw[←eq];congr 1;exact Subtype.ext (first_eq hc).symm
 have ht:Fractions Kt Kts (parameter (0:Kt)):=by
  simpa only[src,Algebra.algebraMap_self_apply] using fractions (E:=Kts) (0:Kt)
 apply gA.defect (trans (0:Kt)) ht gS hs _ e ep hr hp a
 · rw[hy];exact he
 · rintro y ⟨x,hx,hxy⟩
   have hm:h.rangeRestrict x=y:=Subtype.ext hxy
   rw[←hm,eq]
   exact hi x hx
 · rw[hy];exact hj
 · rintro _ ⟨x,_,rfl⟩
   exact⟨x,rfl⟩
end Iris71.Geo.Cut
end

/- IrisSpecialSpan -/
noncomputable section
namespace Iris71.Geo.Cut
set_option backward.isDefEq.respectTransparency false
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Parameter
variable{k E A ι:Type} [Field k][Field E][Algebra k E][CommRing A]
variable{V:Submodule k E}
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
theorem full_image(g:MvPolynomial ι k →ₐ[k] E)(hg:Function.Surjective g)
  (f:A →+* E)(hv:∀x,f x∈V)
  (hx:∀i, ∃a,f a=g (MvPolynomial.X i)):V= ⊤ := by
 have hh (p:MvPolynomial ι k) (x:A):g p*f x∈V:=by
  induction p using MvPolynomial.induction_on generalizing x with
  | C c=>
   rw[show MvPolynomial.C c=algebraMap k _ c from rfl,g.commutes,←Algebra.smul_def]
   exact V.smul_mem _ (hv x)
  | add p q hp hq=>
   rw[map_add,add_mul]
   exact V.add_mem (hp x) (hq x)
  | mul_X p i hp=>
   obtain⟨a,ha⟩:=hx i
   rw[map_mul,mul_assoc,←ha,←map_mul]
   exact hp _
 apply top_unique
 intro y _
 obtain⟨p,rfl⟩:=hg y
 simpa only[map_one,mul_one] using hh p 1
variable{C:Ideal R}{W:System}
variable{E₀:Type} [Field E₀][Algebra Ω E₀][Algebra (Generic 2) E₀]
variable[IsScalarTower Ω (Generic 2) E₀]{f₀:R →ₐ[Ω] E₀}
variable[Algebra Kt E][Algebra Kts E][IsScalarTower Kt Kts E][Module.Finite Kts E]
variable{h:Rt →ₐ[Kt] E}{g:Rts →ₐ[Kts] E}
theorem span_after(hp:C.IsPrime)(ht:Nonconstant C 4)
  (hf:Fibre2 C f₀)(hW:span (Generic 2) (f₀ '' (W:Set R))= ⊤)
  (hP:∀x,x∈C.map vt↔h x=0)
  (hc:∀x,g (sv x)=h x)(hg:Function.Surjective g):
  span Kts (((liftSystem Kt vt W).map h.toLinearMap):Set E)= ⊤ := by
 let:Algebra Ω E:=((algebraMap Kt E).comp (algebraMap Ω Kt)).toAlgebra
 let:IsScalarTower Ω Kt E:=IsScalarTower.of_algebraMap_eq' rfl
 let:IsScalarTower Ω Kts E:=IsScalarTower.of_algebraMap_eq fun x=>by
  rw[IsScalarTower.algebraMap_apply Ω Kt E,IsScalarTower.algebraMap_apply Ω Kt Kts,
   ←IsScalarTower.algebraMap_apply Kt Kts E]
 let f:=(h.restrictScalars Ω).comp vt
 let bank:=span Kts (((liftSystem Kt vt W).map h.toLinearMap):Set E)
 have hv (x:R):f₀ x=0↔f x=0:=by
  have hh:=(generic_prime slotsT hp (independent_slotsT hp ht)).2
  rw[←hf.vanish,←hh,Ideal.mem_comap]
  exact hP _
 have hs (i:Fin 2) (y:E) (hy:y∈bank):f (seedPoly slots Ω i)*y∈bank:=by
  fin_cases i
  · change h (generic slotsT Ω (MvPolynomial.X (slotsT (.inl 3))))*y∈bank
    rw[generic_left,first_eq hc,←Algebra.smul_def]
    exact bank.smul_mem _ hy
  · change h (generic slotsT Ω (seedPoly slotsT Ω 0))*y∈bank
    rw[generic_right,h.commutes,IsScalarTower.algebraMap_apply Kt Kts E,←Algebra.smul_def]
    exact bank.smul_mem _ hy
 have hw (x:R) (hx:x∈W):f x∈bank:=
  subset_span (show f x∈(liftSystem Kt vt W).map h.toLinearMap from
   ⟨vt x,change_mem Kt vt hx,rfl⟩)
 apply full_image g hg f.toRingHom
 · intro x
   apply transfer hf.seed hv hs hw
   rw[hW];exact mem_top
 intro i
 refine⟨MvPolynomial.X (slotsT (.inl (lastSlot (.inl i)))),?_⟩
 change h (generic slotsT Ω (MvPolynomial.X _))=_
 rw[generic_left,←hc]
 unfold sv
 rw[generic_left]
end Iris71.Geo.Cut
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section

/- IrisSpecialBlock -/
section
namespace Iris71.Geo.Cut
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Descent
variable{E F:Type} [Field E][Field F][Algebra Ω E][Algebra Ω F]
variable[Algebra Kt E][Algebra Kt F][IsScalarTower Ω Kt E][IsScalarTower Ω Kt F]
variable[Module.Finite Kt E][Module.Finite Kt F]
variable{f:R →ₐ[Ω] E}{g:R →ₐ[Ω] F}{J:Ideal R}{p:ℕ}
theorem block_space(hf:Fibre J f)(hg:∀x,x∈J↔g x=0)
  (hp:0<p){a:Kt}(hs:g (MvPolynomial.X 3)^p=algebraMap Kt F a)
  (W:System):
  ∃V:Submodule Kt F,finrank Kt V≤p*finrank Kt ↥(span Kt (f '' (W:Set R))) ∧
   (∀x∈W,g x∈V)∧(∀z∈V,g (MvPolynomial.X 3)*z∈V):=by
 obtain⟨b,hb,hb',_⟩:=exists_fun_fin_finrank_span_eq Kt (f '' (W:Set R))
 choose u hu hu' using hb
 let B:=span Kt (Set.range (g ∘ u))
 let s:=g (MvPolynomial.X 3)
 let V:=seg Kt s p*B
 have hseg:Height.pencil Kt s*seg Kt s p≤ seg Kt s p:=by
  have h:=graph_block hp s a
  rw[show s^p=_ from hs,sub_self,span_zero_singleton,sup_bot_eq] at h
  exact(shift _ _ _).trans h
 have hv (z:F) (hz:z∈V):s*z∈V:=by
  have hm:Height.pencil Kt s*V≤V:=by
   unfold V
   rw[←mul_assoc]
   exact prod_mono hseg le_rfl
  exact hm (mul_mem_mul (pencil_mem Kt s) hz)
 refine⟨V,?_,?_,hv⟩
 · apply(block_upper (U:=B) (FG.of_finite) s p).trans
   apply Nat.mul_le_mul_left
   simpa only[Fintype.card_fin] using! finrank_range_le_card (R:=Kt) (g ∘ u)
 intro x hx
 have hv' (i:Fin 1) (z:F) (hz:z∈V):g (seedPoly slotsS Ω i)*z∈V:=by
  rw[Subsingleton.elim i (0:Fin 1)]
  exact hv _ hz
 have hf' (i:Fin 1):f (seedPoly slotsS Ω i) =
   algebraMap Kt E (coeffMap Ω (Fin 1) (MvPolynomial.X i)):=by
  rw[Subsingleton.elim i (0:Fin 1)]
  exact hf.seed
 apply transfer hf' (fun y=>(hf.vanish y).symm.trans (hg y)) hv' (A:=Set.range u)
 · rintro _ ⟨i,rfl⟩
   have hh:g (u i)∈B:=subset_span ⟨i,rfl⟩
   simpa using mul_mem_mul (seg_one Kt s hp) hh
 rw[←Set.range_comp,show f ∘ u=b from funext hu',hb']
 exact subset_span ⟨x,hx,rfl⟩
end Iris71.Geo.Cut
end

/- IrisVaried -/
section
namespace Iris71.Height
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry
open MvPolynomial («X»)
variable{k R E σ:Type} [Field k][CommRing R][Field E][Algebra k R][Algebra k E]
theorem varied_var(x:R):x∈varied k x:=subset_span (by simp)
theorem power_increase{A:Submodule k R}(h:(1:R)∈A):Monotone (fun n:ℕ=>A^n):=by
 apply monotone_nat_of_le_succ
 intro n x hx
 rw[pow_succ]
 simpa using mul_mem_mul hx h
theorem varied_mem(x:R){m n:ℕ}(h:m≤n):x^m∈(varied k x)^n:=
 power_increase (varied_good (K:=k) x).1 h ((varied k x).pow_mem_pow (varied_var x) m)
theorem varied_le(x:R){M:Submodule k R}{n:ℕ}(h:∀i≤n,x^i∈M):
  (varied k x)^n≤M:=by
 induction n generalizing M with
 | zero=>
  rw[pow_zero,Submodule.one_le]
  simpa only[pow_zero] using h 0 le_rfl
 | succ n ih=>
  rw[pow_succ]
  apply mul_le.mpr
  intro a ha
  have he:varied k x≤M.comap (LinearMap.mulLeft k a):=by
   apply span_le.mpr
   rintro _ (rfl|hh)
   · change a*1∈M
     rw[mul_one]
     exact ih (fun i hi=>h _ (hi.trans (Nat.le_succ _))) ha
   · rw[Set.mem_singleton_iff] at hh
     rw[hh]
     change a∈M.comap (LinearMap.mulRight k x)
     refine ih ?_ ha
     intro i hi
     change x^i*x∈M
     rw[←pow_succ]
     exact h _ (Nat.succ_le_succ hi)
  exact fun _ hy=>he hy
theorem varied_power_pad(x:R){A:Submodule k R}(hA:Good A)(hx:x∈A)
  {d:ℕ}(hd:0<d)(m:ℕ):
  ((varied k x)^d)^m≤A^d*(varied k (x^d))^m:=by
 rw[←pow_mul]
 apply varied_le
 intro i hi
 have hu:i/d≤ m:=Nat.div_le_of_le_mul hi
 have hv:i%d≤d:=(Nat.mod_lt i hd).le
 have hs:=power_increase hA.1 hv (A.pow_mem_pow hx (i%d))
 have hm:=varied_mem (k:=k) (x^d) hu
 have hh:=mul_mem_mul hs hm
 rw[←pow_mul,←pow_add,Nat.mod_add_div] at hh
 exact hh
variable[Finite σ][Infinite k]{J:Ideal (MvPolynomial σ k)}
variable{U V:Submodule k (MvPolynomial σ k)}{f:MvPolynomial σ k →ₐ[k] E}
theorem degree_pad(hu:Good U)(hv:Good V)(hd:dim J≤1)
  (hf:∀x,x∈J↔f x=0){r:ℕ}
  (h:∀m,Realize f f (U^m) ((standard σ k)^r*V^m)):
  mixed J [U]≤ mixed J [V]:=by
 obtain⟨a,ha⟩:=diff_at hu hd
 obtain⟨b,hb⟩:=diff_at hv hd
 let A:=standard σ k
 have hA:=standard_good σ k
 have hle (m:ℕ):
   col J (A^(a+b)*U^m)≤col J (A^(a+b+r)*V^m):=by
  have ht:Realize f f A A:=fun x hx=>⟨x,hx,rfl⟩
  rw[pow_add A (a+b) r,mul_assoc]
  exact((ht.pow _).mul (h m)).col_le hf hf ((hA.pow _).mul (hu.pow _))
   ((hA.pow _).mul ((hA.pow _).mul (hv.pow _))) (direct_self _)
 have hh:=slope_mono (ha (a+b) (by omega)) (hb (a+b+r) (by omega)) hle
 unfold mixed
 exact_mod_cast hh
theorem power_degree(hd:dim J≤1)(hf:∀x,x∈J↔f x=0)
  {i j : σ} {d : ℕ} (hp : 0 < d) (he : f («X» i)^d = f («X» j)) :
  (d:ℚ)*mixed J [varied k («X» i)] ≤ mixed J [varied k («X» j)] := by
 rw[←mixed_pow (l:=[]) (by simp[ProperList]) hd (varied_good _) d]
 apply degree_pad ((varied_good _).pow _) (varied_good _) hd hf (r:=d)
 intro m x hx
 have ha:=standard_good σ k
 have hi : «X» i ∈ standard σ k := by simp [standard,MvPolynomial.mem_restrictTotalDegree]
 have hh := varied_power_pad («X» i) ha hi hp m hx
 have hs:=Submodule.mem_map_of_mem (f:=f.toLinearMap) hh
 rw [Submodule.map_mul,Submodule.map_pow (M:=varied k ((«X» i)^d))] at hs
 have hm : (varied k ((«X» i)^d)).map f.toLinearMap = (varied k («X» j)).map f.toLinearMap := by
  simp[varied,Submodule.map_span,he]
 rw[hm,←Submodule.map_pow,←Submodule.map_mul] at hs
 exact hs
end Iris71.Height
end
end
end

/- IrisSpecialGraph -/
noncomputable section
namespace Iris71.Geo
set_option backward.isDefEq.respectTransparency false
section
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Parameter
open Cut
variable{C J:Ideal R}{W:System}{p:ℕ}
variable{E₀:Type} [Field E₀][Algebra Ω E₀][Algebra (Generic 2) E₀]
variable[IsScalarTower Ω (Generic 2) E₀]{f₀:R →ₐ[Ω] E₀}
variable{E:Type} [Field E][Algebra Ω E][Algebra (Generic 1) E]
variable[IsScalarTower Ω (Generic 1) E]{f:R →ₐ[Ω] E}
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
theorem Fibre.power_varies(hf:Fibre J f)(hs:Nonconstant J 3)
  (hp:0<p)(he:f (MvPolynomial.X 3)^p=f (MvPolynomial.X 4)):Nonconstant J 4:=by
 intro c hc
 rw[hf.vanish,map_sub,sub_eq_zero,←he] at hc
 apply(coordinate_trans hf.vanish hs).pow hp
 rw[hc,show MvPolynomial.C c=algebraMap Ω R c from rfl,f.commutes]
 exact isAlgebraic_algebraMap c
theorem Fibre2.graph_bound(hf₀: Fibre2 C f₀)(hC: C.IsPrime)(hd: dim C= 2)
    (hi: seedIdeal C= ⊥)(hW: Good W)(hz: span (Generic 2) (f₀ '' (W: Set R))= ⊤)
    [Module.Finite (Generic 1) E](hf: Fibre J f)(hJ: J.IsPrime)(hdJ: dim J= 1)
    (hs: Nonconstant J 3)(hl: C≤ J)
    (hp: 0 < p)(he: f (MvPolynomial.X 3)^p= f (MvPolynomial.X 4)):
    (p:ℚ)*finrank (Generic 1) E ≤
    (p:ℚ)*finrank (Generic 1) ↥(span (Generic 1) (f '' (W: Set R))) + mixed C [T,W]:= by
  let: Infinite Kt:= Infinite.of_injective _ (algebraMap Ω Kt).injective
  have ht:= hf.power_varies hs hp he
  have ht': Nonconstant C 4:= fun c hc=>ht c (hl hc)
  have hh: (p:ℚ)*finrank (Generic 1) E≤ lineR J:= by
    rw[←hf.degree,lineR,lineN,S_varied,T_varied]
    exact power_degree hdJ.le hf.vanish hp he
  let P:= C.map vt
  let A:= liftSystem Kt vt W
  have hA: Good A:= hW.change_system Kt vt
  have hP: P.IsPrime:= (generic_prime slotsT hC (independent_slotsT hC ht')).1
  have hdP: dim P= 1:= by
    have ht:= generic_dimension slotsT hC (independent_slotsT hC ht')
    simpa only[hd,Fintype.card_fin,show(2:ℕ)= 1+1 by rfl,Nat.add_right_inj] using ht.symm
  have hdA: mixed C [T,W]= mixed P [A]:=
    mixed_slotsT hC ht' (by simpa[ProperList] using hW) (by simp[hd])
  let d:= (symbol P [A]).toNat
  have ha: mixed P [A]= d:= by
    have hb:= symbol_lower (I:=P) (l:=[A]) (by simpa[ProperList] using hA) hdP.le
    unfold mixed d
    rw[←Int.cast_natCast,Int.toNat_of_nonneg hb]
  apply via_fibre slotsT hJ (independent_slotsT hJ ht) (by simpa using hdJ)
  intro F _ _ _ _ _ φ ψ hφ hψ surj degJ
  rw[directions_slotsT] at degJ
  rw[lineR,degJ] at hh
  have hv: ψ (MvPolynomial.X 3)^p= algebraMap Kt F (coeffMap Ω (Fin 1) (MvPolynomial.X 0)):= by
    have eq: φ (MvPolynomial.X 3)^p= φ (MvPolynomial.X 4):= by
      rw[←map_pow,←sub_eq_zero,←map_sub,←hφ,hf.vanish,map_sub,map_pow,he,sub_self]
    change φ (MvPolynomial.X (slotsT (.inl 3)))^p= φ (seedPoly slotsT Ω 0) at eq
    rw[←hψ,←hψ,generic_left,generic_right,ψ.commutes] at eq
    exact eq
  obtain⟨V,hr,hw,hv'⟩:= block_space hf hφ hp (a:=coeffMap Ω (Fin 1) (MvPolynomial.X 0))
    (by rw[←hψ];change ψ (generic slotsT Ω (MvPolynomial.X (slotsT (.inl 3))))^p= _;
        rw[generic_left];exact hv) W
  have hi':∀x∈ A, ψ x∈ V:= by
    suffices h: A≤ V.comap ψ.toLinearMap from fun _ hx=>h hx
    apply span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    change ψ (generic slotsT Ω x)∈ V
    rw[hψ]
    exact hw _ hx
  have hj:∀z∈ V, ψ (MvPolynomial.X 3)*z∈ V:= by
    intro z hz'
    have h:= hv' z hz'
    change φ (MvPolynomial.X (slotsT (.inl 3)))*z∈ V at h
    rw[←hψ,generic_left] at h
    exact h
  have hu: P≤ RingHom.ker ψ:= by
    rw[←generic_kernel slotsT hφ hψ]
    exact Ideal.map_mono hl
  apply via_fibre lastSlot hP (after_t ht' hC hi) (by simpa using hdP)
  intro E' _ _ _ _ _ h g hh' hg surj' degP
  have hw':= span_after hC ht' hf₀ hz hh' hg surj'
  have hc:= fibre_cut hh' hdP.le hg surj' degP hA ha hw' surj hu hp _ hv hi' hj
  rw[hdA,ha]
  exact hh.trans (by exact_mod_cast hc.trans (Nat.add_le_add_right hr d))
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
/- IrisGeoWeight -/
section
open Module Atlas71 Atlas71.Multi Koala73.Geometry
variable{J:Ideal R}{d w q:ℕ}
def frame(d w:ℕ):System:=boxSpace slots Ω d w ![0,0]
theorem frame_good(d w:ℕ):Good (frame d w):=box_good ..
theorem frame_mem{a b c:ℕ}(hd:a+b+c≤d)(hw:b+2*c≤w):
  (MvPolynomial.X 0:R)^a*MvPolynomial.X 1^b*MvPolynomial.X 2^c∈frame d w:=by
 rw[MvPolynomial.X_pow_eq_monomial,MvPolynomial.X_pow_eq_monomial,
  MvPolynomial.X_pow_eq_monomial,MvPolynomial.monomial_mul_monomial,
  MvPolynomial.monomial_mul_monomial]
 apply(MvPolynomial.monomial_mem_restrictSupport _).mpr
 left
 let e:=Finsupp.single (0:Fin 5) a+Finsupp.single 1 b+Finsupp.single 2 c
 change e 0+e 1+e 2≤d∧e 1+2*e 2≤w∧ ∀i,e (seedSlot slots i)≤ ![0,0] i
 refine⟨by simpa[e] using hd,by simpa[e] using hw,?_⟩
 intro i
 fin_cases i
 · change e 3≤0
   simp[e]
 · change e 4≤0
   simp[e]
theorem frame_power{n m:ℕ}(hd:n*d≤ m*88024)(hw:n*w≤ m*28896):
  frame d w ^ n ≤ «Y» ^ m := by
 change _≤(boxSpace slots Ω 88024 (2*14448) ![0,0])^m
 rw[box_power_eq slots Dp]
 intro x hx
 exact box_incl slots hd hw (by intro i;fin_cases i<;>simp) (box_pow slots hx)
theorem frame_degree_mul(h:dim J≤1){n m:ℕ}
  (hd:n*d≤ m*88024)(hw:n*w≤ m*28896):
  n*mixed J [frame d w] ≤ m*mixed J [«Y»] := by
 have hl:ProperList ([]:List System):=by simp[ProperList]
 have hy : Good «Y» := box_good ..
 have hh:=mixed_mono hl h ((frame_good d w).pow n) (hy.pow m) (frame_power hd hw)
 rw[mixed_pow hl h (frame_good d w),mixed_pow hl h hy] at hh
 exact hh
theorem frame_degree(h:dim J≤1)(hd:d≤q)(hw:88024*w≤28896*q):
  mixed J [frame d w]≤q*lineH J:=by
 have hh:=frame_degree_mul (d:=d) (w:=w) (n:=88024) (m:=q) h (by omega) (by omega)
 unfold lineH
 norm_num at hh
 linarith
end

/- IrisSpecialFill -/
section
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height
variable{C J:Ideal R}{d w r p:ℕ}
variable{E:Type} [Field E][Algebra Ω E][Algebra (Generic 1) E]
variable[IsScalarTower Ω (Generic 1) E]{f:R →ₐ[Ω] E}
def lifted(f:R →ₐ[Ω] E)(d w:ℕ):=liftSystem (Generic 1) f (frame d w)
theorem frame_order{d' w':ℕ}(hd:d≤d')(hw:w≤w'):frame d w≤frame d' w':=
 box_incl slots hd hw (fun _=>le_rfl)
theorem lifted_order{d' w':ℕ}(hd:d≤d')(hw:w≤w'):
  lifted f d w≤lifted f d' w':=
 span_mono (Set.image_mono (show(frame d w:Set R)⊆frame d' w' from frame_order hd hw))
theorem lifted_mul(f:R →ₐ[Ω] E)(d w:ℕ):
  lifted f d w*lifted f 1 2≤lifted f (d+1) (w+2):=by
 unfold lifted
 rw[←change_mul]
 have hh:frame d w*frame 1 2≤frame (d+1) (w+2):=by
  apply mul_le.mpr
  intro a ha b hb
  apply box_incl slots le_rfl le_rfl _ (box_mul slots ha hb)
  intro i;fin_cases i<;>decide
 exact span_mono (Set.image_mono (show(_:Set R)⊆_ from hh))
theorem lifted_unit(f:R →ₐ[Ω] E)(d w:ℕ):(1:E)∈lifted f d w:=
 (Good.change_system (Generic 1) f (frame_good d w)).1
theorem lifted_var(f:R →ₐ[Ω] E)(i:Fin 3):
  f (MvPolynomial.X (slots (.inl i)))∈lifted f 1 2:=by
 apply change_mem
 fin_cases i
 · simpa only[pow_one,pow_zero,mul_one] using!
    (frame_mem (d:=1) (w:=2) (a:=1) (b:=0) (c:=0) Dp Dp)
 · simpa only[pow_one,pow_zero,mul_one,one_mul] using!
    (frame_mem (d:=1) (w:=2) (a:=0) (b:=1) (c:=0) Dp Dp)
 · simpa only[pow_one,pow_zero,mul_one,one_mul] using!
    (frame_mem (d:=1) (w:=2) (a:=0) (b:=0) (c:=1) Dp Dp)
theorem Fibre.stable(hf:Fibre J f)(he:f (MvPolynomial.X 3)^p=f (MvPolynomial.X 4))
  (h:lifted f (d+1) (w+2)≤lifted f d w):
  lifted f d w= ⊤ := by
 let v:= ![f (MvPolynomial.X 0),f (MvPolynomial.X 1),f (MvPolynomial.X 2),f (MvPolynomial.X 4)]
 let g:=MvPolynomial.aeval (R:=Generic 1) v
 have hh (q:MvPolynomial (Fin 4) (Generic 1)):g q∈lifted f d w:=by
  induction q using MvPolynomial.induction_on with
  | C c=>
   rw[show MvPolynomial.C c=algebraMap (Generic 1) _ c from rfl,g.commutes,
    Algebra.algebraMap_eq_smul_one]
   exact smul_mem _ _ (lifted_unit f d w)
  | add q u hq hu=>
   rw[map_add];exact add_mem hq hu
  | mul_X q i hq=>
   rw[map_mul,show g (MvPolynomial.X i)=v i from MvPolynomial.aeval_X v i]
   fin_cases i
   · exact h (lifted_mul f d w (mul_mem_mul hq (lifted_var f 0)))
   · exact h (lifted_mul f d w (mul_mem_mul hq (lifted_var f 1)))
   · exact h (lifted_mul f d w (mul_mem_mul hq (lifted_var f 2)))
   · change g q*f (MvPolynomial.X 4)∈_
     rw[←he,hf.seed,←map_pow,mul_comm,←Algebra.smul_def]
     exact smul_mem _ _ hq
 apply top_unique
 intro x _
 obtain⟨q,rfl⟩:=hf.full x
 exact hh q
variable[Module.Finite (Generic 1) E]
theorem Fibre.fill(hf:Fibre J f)(he:f (MvPolynomial.X 3)^p=f (MvPolynomial.X 4))
  (h:finrank (Generic 1) E≤finrank (Generic 1) (lifted f d w)+r):
  lifted f (d+r) (w+2*r)= ⊤ := by
 induction r generalizing d w with
 | zero=>
  rw[Nat.add_zero] at h
  rw[Nat.add_zero,Nat.mul_zero,Nat.add_zero]
  apply Submodule.eq_of_le_of_finrank_eq le_top
  rw[finrank_top]
  exact le_antisymm (Submodule.finrank_le _) h
 | succ r ih=>
  rcases (lifted_order (f:=f) (d:=d) (w:=w) (d':=d+1) (w':=w+2) (by omega) (by omega)).lt_or_eq with
   ht|ht
  · have hr:=Submodule.finrank_lt_finrank_of_lt ht
    rw[show d+r.succ=(d+1)+r by omega,show w+2*r.succ=(w+2)+2*r by omega]
    exact ih (by omega)
  apply top_unique
  exact(hf.stable he ht.ge).ge.trans (lifted_order (by omega) (by omega))
end
end
end Iris71.Geo
end

/- IrisGeoJet -/
noncomputable section
namespace Iris71.Geo
set_option backward.isDefEq.respectTransparency false
section
open Module Atlas71.Multi Koala73.Geometry Iris71.Physical
open MvPolynomial (aeval)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Koala7014.Bezout4Cap (Cap4 Chamber4)
open Koala7014.IsolatedJet22J (lamMode1 Kcost1)
variable{J:Ideal R}{E:Type} [Field E][Algebra Ω E]
variable{f:R →ₐ[Ω] E}{w:K}{G:Decoders}{Γ t:Finset K}{h:ℕ}
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
theorem frame_value(f:R →ₐ[Ω] E)(s:Cap4)(m:Fin 3 →₀ ℕ)
  (hm:m∈Quartz71.Census.Slice s):
  Physical.value (jet f (pick s)) m∈(frame s.1 s.2.2.2).map f.toLinearMap:=by
 obtain⟨h₂,h₁,hi,hd⟩:=hm
 refine⟨_,frame_mem hd hi,?_⟩
 rw[AlgHom.toLinearMap_apply,map_mul,map_mul,map_pow,map_pow,map_pow,Physical.value]
 have hv:jet f (pick s) 1^m 1=f (MvPolynomial.X 1)^m 1:=by
  by_cases hh:1≤ s.2.1
  · simp[jet,pick,hh]
  · rw[show m 1=0 from by omega,pow_zero,pow_zero]
 have hw:jet f (pick s) 2^m 2=f (MvPolynomial.X 2)^m 2:=by
  by_cases hh:1≤ s.2.2.1
  · simp[jet,pick,hh]
  · rw[show m 2=0 from by omega,pow_zero,pow_zero]
 rw[hv,hw]
 rfl
theorem value_le(hd:dim J≤1):mixed J [U]≤lineH J:=by
 have hl:U≤frame 1 0:=by
  apply Submodule.span_le.mpr
  rintro _ (rfl|h)
  · exact(frame_good ..).1
  · rw[Set.mem_singleton_iff] at h
    rw[h]
    change MvPolynomial.X 0∈frame 1 0
    simpa only[pow_one,pow_zero,mul_one] using
     (frame_mem (d:=1) (w:=0) (a:=1) (b:=0) (c:=0) Dp Dp)
 have hh:=mixed_mono (l:=[]) (by simp[ProperList]) hd (varied_good _) (frame_good ..) hl
 exact hh.trans (by simpa using frame_degree (d:=1) (w:=0) (q:=1) hd Dp Dp)
variable[Algebra (Generic 1) E][IsScalarTower Ω (Generic 1) E][Module.Finite (Generic 1) E]
theorem Fibre.direct(hf:Fibre J f)(hd:dim J≤1)(hu:Nonconstant J 0)
  (hz:On G w J Γ)(p:Packet G w t h)(hl:980≤h)(hh:h≤5433)(hΓ:Γ⊆t)
  (hn:lineN J<p7000){s:Cap4}(hch:Chamber4 s)(hp:1≤ s.1)
  (heps:1000*lamMode1 178363 (131071+h) s<129*p7000){q:ℕ}
  (hD:s.1≤q)(hW:88024*s.2.2.2≤28896*q)
  (hspan:∀p,aeval (R:=Generic 1) (jet f (pick s)) p ∈
   space (Generic 1) (jet f (pick s)) (Quartz71.Census.Slice s)):
  (10000:ℚ)*Γ.card≤(Kcost1 178363 (131071+h) s:ℚ)*(q*lineH J):=
 (hf.jet_price hd hu hz p hl hh hΓ hn hch hp heps (frame_good ..) (frame_value f s) hspan).trans
  (mul_le_mul_of_nonneg_left (frame_degree hd hD hW) (Nat.cast_nonneg _))
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
/- IrisSpecialSlice -/
section
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Physical
open Koala7014.Bezout4Cap (Cap4 Chamber4)
def caps(d w:ℕ):Cap4:=(d,w,w/2,w)
variable{d w:ℕ}
variable{E:Type} [Field E][Algebra Ω E][Algebra (Generic 1) E]
variable[IsScalarTower Ω (Generic 1) E]{f:R →ₐ[Ω] E}
theorem caps_chamber(h:w≤d):Chamber4 (caps d w):=by
 simp only[Chamber4,caps]
 omega
theorem junior(m:Fin 5 →₀ ℕ)(hm:m∈box slots d w ![0,0]):
  m=Finsupp.single 0 (m 0)+Finsupp.single 1 (m 1)+Finsupp.single 2 (m 2):=by
 have h₃:m 3=0:=Nat.eq_zero_of_le_zero (hm.2.2 0)
 have h₄:m 4=0:=Nat.eq_zero_of_le_zero (hm.2.2 1)
 ext i
 fin_cases i<;>simp[h₃,h₄]
theorem cap_monomial(f:R →ₐ[Ω] E)(m:Fin 5 →₀ ℕ)(hm:m∈box slots d w ![0,0]):
  f (MvPolynomial.monomial m 1) ∈
   value (jet f (pick (caps d w))) '' Quartz71.Census.Slice (caps d w):=by
 let a:=m 0
 let b:=m 1
 let c:=m 2
 let u:Fin 3 →₀ ℕ:=Finsupp.single 0 a+Finsupp.single 1 b+Finsupp.single 2 c
 have hd:a+b+c≤d:=hm.1
 have hw:b+2*c≤w:=hm.2.1
 have he:MvPolynomial.monomial m (1:Ω) =
   (MvPolynomial.X 0:R)^a*MvPolynomial.X 1^b*MvPolynomial.X 2^c:=by
  rw[MvPolynomial.X_pow_eq_monomial,MvPolynomial.X_pow_eq_monomial,
   MvPolynomial.X_pow_eq_monomial,MvPolynomial.monomial_mul_monomial,
   MvPolynomial.monomial_mul_monomial,one_mul,one_mul]
  exact congrArg (fun m=>MvPolynomial.monomial m (1:Ω)) (junior m hm)
 refine⟨u,?_,?_⟩
 · change u 2≤w/2∧u 1+u 2≤w∧u 1+2*u 2≤w∧u 0+u 1+u 2≤d
   simp[u]
   omega
 rw[he,map_mul,map_mul,map_pow,map_pow,map_pow,value]
 have hv:jet f (pick (caps d w)) 1^b=f (MvPolynomial.X 1)^b:=by
  by_cases hh:1≤w
  · simp[jet,pick,caps,hh]
  · rw[show b=0 from by omega,pow_zero,pow_zero]
 have hw':jet f (pick (caps d w)) 2^c=f (MvPolynomial.X 2)^c:=by
  by_cases hh:1≤w/2
  · simp[jet,pick,caps,hh]
  · rw[show c=0 from by omega,pow_zero,pow_zero]
 rw[show u 0=a by simp[u],show u 1=b by simp[u],show u 2=c by simp[u],hv,hw']
 rfl
theorem lifted_le(f:R →ₐ[Ω] E)(d w:ℕ):
  lifted f d w≤ space (Generic 1) (jet f (pick (caps d w))) (Quartz71.Census.Slice (caps d w)):=by
 rw[lifted,frame,boxSpace,MvPolynomial.restrictSupport_eq_span,change_span]
 apply span_mono
 rintro _ ⟨_,⟨m,hm,rfl⟩,rfl⟩
 exact cap_monomial f _ hm
end

/- IrisSpecialMixed -/
section
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height
variable{C J:Ideal R}{d w r p:ℕ}{D:ℚ}{l:List System}
theorem mixed_frame(hl:ProperList l)(hd:dim J≤l.length+1)
  (hD:(d:ℚ)≤D)(hw:88024*(w:ℚ)≤28896*D):
  mixed J (frame d w :: l) ≤ D * (mixed J («Y» :: l) / 88024) := by
 have hy : Good «Y» := box_good ..
 have hn:=mixed_nonneg (hl.cons hy) hd
 have hh (n m:ℕ) (h₁:n*d≤ m*88024) (h₂:n*w≤ m*28896):
   n*mixed J (frame d w :: l) ≤ m*mixed J («Y» :: l) := by
  have ht:=mixed_mono hl hd ((frame_good d w).pow n) (hy.pow m) (frame_power h₁ h₂)
  rw[mixed_pow hl hd (frame_good d w),mixed_pow hl hd hy] at ht
  exact ht
 rcases le_total (88024*w) (28896*d) with h|h
 · have he:=hh 88024 d (by omega) (by omega)
   norm_num at he
   linarith only[he,mul_le_mul_of_nonneg_right hD hn]
 · have he:=hh 28896 w (by omega) (by omega)
   norm_num at he
   linarith only[he,mul_le_mul_of_nonneg_right hw hn]
theorem mixed_frame_line(hd:dim J≤1)
  (hD:(d:ℚ)≤D)(hw:88024*(w:ℚ)≤28896*D):
  mixed J [frame d w]≤D*lineH J:=
 mixed_frame (l:=[]) (by simp[ProperList]) hd hD hw
theorem mixed_frame_surface(hd:dim C≤2)
  (hD:(d:ℚ)≤D)(hw:88024*(w:ℚ)≤28896*D):
  mixed C [T,frame d w]≤D*surfaceJ C:=by
 have hl:ProperList [T]:=by simpa[ProperList] using (show Good T from box_good ..)
 rw[←mixed_perm (hl.cons (frame_good d w)) hd (List.Perm.swap _ _ _)]
 exact mixed_frame hl hd hD hw
variable{E₀:Type} [Field E₀][Algebra Ω E₀][Algebra (Generic 2) E₀]
variable[IsScalarTower Ω (Generic 2) E₀]{f₀:R →ₐ[Ω] E₀}
variable{E:Type} [Field E][Algebra Ω E][Algebra (Generic 1) E]
variable[IsScalarTower Ω (Generic 1) E][Module.Finite (Generic 1) E]{f:R →ₐ[Ω] E}
theorem Fibre2.padded(hf₀:Fibre2 C f₀){δ:ℚ}(hδ:δ=101/100∨(δ=1∧D≤600))(hC:C.IsPrime)(hd:dim C=2)
  (hi:seedIdeal C= ⊥)(hz:span (Generic 2) (f₀ '' (frame d w:Set R))= ⊤)
  (hD:(d:ℚ)≤D)(hw:88024*(w:ℚ)≤28896*D)(hH:surfaceJ C≤3490000)
  (hf:Fibre J f)(hJ:J.IsPrime)(hdJ:dim J=1)
  (hs:Nonconstant J 3)(hl:C≤J)
  (he:f (MvPolynomial.X 3)^p7000=f (MvPolynomial.X 4)):
  ∃d' w':ℕ,d≤d'∧(d':ℚ)≤δ*D∧88024*(w':ℚ)≤28896*(δ*D) ∧
   lifted f d' w'= ⊤ := by
 have h:=hf₀.graph_bound hC hd hi (frame_good ..) hz hf hJ hdJ hs hl Dp he
 let n:=finrank (Generic 1) E
 let m:=finrank (Generic 1) (lifted f d w)
 let r:=n-m
 have hm:m≤n:=Submodule.finrank_le _
 have h₀:=(Nat.cast_nonneg d).trans hD
 have hr:2130706433*(r:ℚ)≤D*3490000:=by
  have h₁:=(mixed_frame_surface hd.le hD hw).trans (mul_le_mul_of_nonneg_left hH h₀)
  change (↑p7000:ℚ)*n≤ ↑p7000*m+mixed C [T,frame d w] at h
  norm_num[p7000] at h
  rw[show r=n-m from rfl,Nat.cast_sub hm]
  linarith only[h,h₁]
 rcases hδ with rfl | ⟨rfl,hd₀⟩
 · refine⟨d+r,w+2*r,Nat.le_add_right _ _,?_,?_,hf.fill he (by change n≤ m+(n-m);omega)⟩
   · push_cast
     linarith only[hr,hD,h₀]
   · push_cast
     linarith only[hr,hw,h₀]
 · have hz₀:(r:ℚ)<1:=by linarith only[hr,hd₀]
   have hz₁:r<1:=by exact_mod_cast hz₀
   refine⟨d,w,le_rfl,by simpa using hD,by simpa using hw,?_⟩
   have hn:n≤ m+0:=by unfold r at hz₁;omega
   simpa using hf.fill he hn
end
end
end Iris71.Geo
end

/- IrisPriceJet -/
noncomputable section
namespace Iris71.Geo
set_option backward.isDefEq.respectTransparency false
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Physical Iris71.Dual
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Koala7014.Bezout4Cap (Cap4 Chamber4)
open Koala7014.IsolatedJet22J (lamMode1 Kcost1)
set_option maxHeartbeats 1450000
set_option maxRecDepth 12000
structure Tuning(P:Phase) (h:ℕ):Prop where
 low:980≤h
 high:h≤5433
 value:9920+h≤P.L₀
 jet:88024*(9920+h)+122920*28896≤88024*P.L
 doubled:2*(131071+h)≤P.L₂
variable{P:Phase}{h:ℕ}{d w:ℕ}{D x:ℚ}
theorem Tuning.jet_lam(ht:Tuning P h){s:Cap4}(hs:s.2.1≤ s.1)
  (hd:(s.1:ℚ)≤D)(hw:88024*(s.2.1:ℚ)≤28896*D):
  (lamMode1 178363 (131071+h) s:ℚ)≤ max 18720360 (P.L*D):=by
 apply(Koala7014.IsolatedJet22J.lam_scale hs ht.low ht.high).trans
 apply max_le_max le_rfl
 have hn:=(Nat.cast_nonneg _).trans hd
 have hk:88024*(9920+(h:ℚ))+122920*28896≤88024*P.L:=by exact_mod_cast ht.jet
 linarith only[mul_le_mul_of_nonneg_right hk hn,
  mul_le_mul_of_nonneg_left hd (show(0:ℚ)≤9920+h by positivity),hw]
variable{J:Ideal R}{E:Type} [Field E][Algebra Ω E][Algebra (Generic 1) E]
variable[IsScalarTower Ω (Generic 1) E][Module.Finite (Generic 1) E]
variable{f:R →ₐ[Ω] E}{b:K}{G:Decoders}{Γ t:Finset K}
theorem Fibre.weighted(hf:Fibre J f)(hd:dim J≤1)(hu:Nonconstant J 0)
  (hz:On G b J Γ)(p:Packet G b t h)(ht:Tuning P h)(hΓ:Γ⊆t)
  (hn:lineN J<p7000){s:Cap4}(hch:Chamber4 s)(hp:1≤ s.1)
  (hx:(lamMode1 178363 (131071+h) s:ℚ)≤ max 18720360 x){W:System}(hW:Good W)
  (hw:∀m∈Quartz71.Census.Slice s,Physical.value (jet f (pick s)) m∈W.map f.toLinearMap)
  (hspan:∀q,MvPolynomial.aeval (R:=Generic 1) (jet f (pick s)) q ∈
   space (Generic 1) (jet f (pick s)) (Quartz71.Census.Slice s)):
  reciprocal x*Γ.card≤ mixed J [W]:=by
 have h₀:=mixed_nonneg (I:=J) (l:=[W]) (by simpa[ProperList] using hW) hd
 rcases (reciprocal_nn x).eq_or_lt with he|he
 · rw[←he,zero_mul];exact h₀
 rcases le_max_iff.mp hx with hx|hx
 · have hl:lamMode1 178363 (131071+h) s≤18720360:=by exact_mod_cast hx
   obtain⟨hl,hk⟩:=Quartz71.Curve.cost_low hl
   have hh:=hf.jet_price hd hu hz p ht.low ht.high hΓ hn hch hp hl hW hw hspan
   have hg:(Kcost1 178363 (131071+h) s:ℚ)≤89000:=by exact_mod_cast hk
   have hc:reciprocal x≤10/89:=min_le_left _ _
   linarith only[mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_right hg h₀)) he.le,
    mul_le_mul_of_nonneg_right hc h₀]
 have hh:=hf.jet_price hd hu hz p ht.low ht.high hΓ hn hch hp (active_lam hx he) hW hw hspan
 have hc:=reciprocal_cost hx he
 linarith only[mul_le_mul_of_nonneg_left hh he.le,mul_le_mul_of_nonneg_right hc h₀]
theorem Fibre.full_price(hf:Fibre J f)(hd:dim J≤1)(hu:Nonconstant J 0)
  (hz:On G b J Γ)(p:Packet G b t h)(ht:Tuning P h)(hΓ:Γ⊆t)
  (hn:lineN J<p7000)(hp:1≤d)(hD:(d:ℚ)≤D)(hw:88024*(w:ℚ)≤28896*D)
  (hspan:lifted f d w= ⊤):
  reciprocal (P.L*D)*Γ.card≤D*lineH J:=by
 have h₀:=(Nat.cast_nonneg _).trans hD
 let n:=max d w
 have hx:(n:ℚ)≤D:=by
  rw[show n=max d w from rfl,Nat.cast_max]
  exact max_le hD (by linarith only[hw,h₀])
 have hs:lifted f n w= ⊤ :=
  top_unique (hspan.ge.trans (lifted_order (le_max_left _ _) le_rfl))
 apply le_trans _ (mixed_frame_line hd hx hw)
 have hh:Chamber4 (caps n w):=caps_chamber (le_max_right _ _)
 apply hf.weighted hd hu hz p ht hΓ hn hh (hp.trans (le_max_left _ _))
  (ht.jet_lam hh.2.1 hx hw) (frame_good n w) (frame_value f (caps n w))
 intro q
 exact lifted_le f n w (hs.ge mem_top)
end Iris71.Geo
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section

/- IrisGeoDispatch -/
section
namespace Iris71.Geo
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable{C J:Ideal R}{u:R}{n h:ℕ}{L:List (Ideal R)}
variable{b:K}{G:Decoders}{Γ t:Finset K}
def atPrime(G:Decoders)(b:K)(J:Ideal R)(z:K):Prop:=
 ∀a∈J,MvPolynomial.aeval (point G b z) a=0
def taken(G:Decoders)(b:K)(Γ:Finset K)(J:Ideal R):=
 Γ.filter (atPrime G b J)
theorem taken_sub(G:Decoders)(b:K)(Γ:Finset K)(J:Ideal R):
  taken G b Γ J⊆Γ:=Finset.filter_subset _ _
theorem taken_on(G:Decoders)(b:K)(Γ:Finset K)(J:Ideal R):
  On G b J (taken G b Γ J):=fun _ hz=>(Finset.mem_filter.mp hz).2
theorem div_hit(hd:Divisor C u n L)(hp:C.IsPrime)(he:dim C=n+1)
  (hu:u∉C)(hj:J.IsPrime)(hc:C≤J)(hx:u∈J):
  ∃A∈L,A≤J:=by
 have h₁:C⊔Ideal.span {u}≤J:=sup_le hc (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx))
 obtain⟨A,hA,hj'⟩:=Ideal.exists_minimalPrimes_le h₁
 have h₂:dim A+1=dim C:=MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hu hA
 exact⟨A,hd.full A hA.isPrime (le_sup_left.trans hA.le)
  (hA.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self u))) (by omega),hj'⟩
theorem list_count{ι:Type}{s:List ι}{f:ι→Finset K}{price:ι→ℚ}
  (hc:∀z∈Γ, ∃a∈s,z∈f a){x:ℚ}(hx:0≤x)
  (h:∀a∈s,x*(f a).card≤price a):
  x*Γ.card≤(s.map price).sum:=by
 induction s generalizing Γ with
 | nil=>
  have he:Γ= ∅ := Finset.eq_empty_of_forall_notMem (by intro z hz;simpa using hc z hz)
  simp[he]
 | cons a s ih=>
  have hh:=h a (by simp)
  have ht:=ih (Γ:=Γ \ f a) (by
   intro z hz
   obtain⟨hz,hz'⟩:=Finset.mem_sdiff.mp hz
   obtain⟨i,hi,hzi⟩:=hc z hz
   rcases List.mem_cons.mp hi with rfl|hi
   · exact(hz' hzi).elim
   exact⟨i,hi,hzi⟩) (fun i hi=>h _ (List.mem_cons_of_mem _ hi))
  have he:(Γ.card:ℚ)≤(f a).card+((Γ \ f a).card:ℚ):=by
   have hm:=Finset.card_le_card (show Γ⊆f a ∪ (Γ \ f a) by
    intro z hz;by_cases hf:z∈f a<;>simp[hf,hz])
   exact_mod_cast hm.trans (Finset.card_union_le _ _)
  rw[List.map_cons,List.sum_cons]
  linarith only[mul_le_mul_of_nonneg_left he hx,hh,ht]
theorem div_sum(hd:Divisor C u n L)(hp:C.IsPrime)(he:dim C=n+1)
  (hu:u∉C)(hg:On G b C Γ)(hz:∀z∈Γ,MvPolynomial.aeval (point G b z) u=0)
  {x:ℚ}(hx:0≤x){price:Ideal R→ℚ}
  (h:∀J∈L, ∀Γ'⊆Γ,On G b J Γ'→x*(Γ':Finset K).card≤price J):
  x*Γ.card≤(L.map price).sum:=by
 apply list_count (f:=taken G b Γ) _ hx (fun J hj=>h J hj _ (taken_sub ..) (taken_on G b Γ J))
 intro z hzg
 let e:=MvPolynomial.aeval (R:=Ω) (point G b z)
 obtain⟨A,ha,ha'⟩:=div_hit hd hp he hu (RingHom.ker_isPrime e) (fun _ hy=>hg z hzg _ hy) (hz z hzg)
 exact⟨A,ha,Finset.mem_filter.mpr ⟨hzg,fun a hm=>ha' hm⟩⟩
end Iris71.Geo
end

/- IrisSeedRank -/
section
namespace Iris71.Height
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Parameter
open MvPolynomial («X» aeval)
variable{D E Ω ι:Type} [Field D][Field E][Field Ω][Algebra D E]
theorem rank_single[Module.Finite D E](α:E):
  finrank D (aeval (R:=D) ![0,α,0]).range≤(minpoly D α).natDegree:=by
 let A:=IntermediateField.adjoin D ({α}:Set E)
 let B:=(aeval (R:=D) ![0,α,0]).range
 have he:B≤A.toSubalgebra:=by
  change (aeval (R:=D) ![0,α,0]).range≤_
  rw[←Algebra.adjoin_range_eq_range_aeval]
  apply Algebra.adjoin_le
  rintro _ ⟨i,rfl⟩
  fin_cases i
  · exact zero_mem _
  · exact IntermediateField.subset_adjoin D _ (by simp)
  · exact zero_mem _
 rw[←IntermediateField.adjoin.finrank (IsIntegral.of_finite D α)]
 exact Submodule.finrank_mono (show B.toSubmodule≤A.toSubalgebra.toSubmodule from he)
variable[Infinite Ω][Algebra Ω E][Algebra (FieldOf Ω) E]
variable[IsScalarTower Ω (FieldOf Ω) E][Module.Finite (FieldOf Ω) E]
variable{v:Fin 4→E}{α:E}{w:Ω}
theorem seed_projection(hv:v= ![0,α,0,src E w])
  (hd:dim (RingHom.ker (aeval (R:=Ω) v))≤1):
  mixed (RingHom.ker (aeval (R:=Ω) v)) [varied Ω («X» 3 : MvPolynomial (Fin 4) Ω)] ≤
   (minpoly (FieldOf Ω) α).natDegree:=by
 rw[degree_shifted (y:=![0,α,0]) w hv hd]
 exact Nat.cast_le.mpr (rank_single α)
theorem graph_cut{J:Ideal (MvPolynomial (Fin 4) Ω)}{z:ι→Fin 4→Ω}{u:Finset ι}
  {d:ℕ}(hp:J.IsPrime)(hd:dim J≤1)
  (hi:Function.Injective z)(hu:∀i∈u, ∀f∈J,aeval (z i) f=0)
  (hz:∀i∈u,z i 1=z i 3^d)
  (hn : «X» 1 - «X» 3 ^ d ∉ J) :
  (u.card : ℚ) ≤ mixed J [varied Ω («X» 1)] + d * mixed J [varied Ω («X» 3)] := by
 let U := varied Ω («X» 1 : MvPolynomial (Fin 4) Ω)
 let S := varied Ω («X» 3 : MvPolynomial (Fin 4) Ω)
 have hU:Good U:=varied_good _
 have hS:Good S:=varied_good _
 have hx : «X» 1 - «X» 3 ^ d ∈ U*S^d := by
  apply sub_mem
  · have h₁ : «X» 1 ∈ U := subset_span (by simp)
    simpa only[mul_one] using mul_mem_mul h₁ (hS.pow d).1
  · have h₃ : «X» 3 ∈ S := subset_span (by simp)
    simpa only[one_mul] using mul_mem_mul hU.1 (S.pow_mem_pow h₃ d)
 have hh:=point_cut hp hd (hU.mul (hS.pow d)) hn hx hi hu (fun i hi=>by
  rw[map_sub,map_pow,MvPolynomial.aeval_X,MvPolynomial.aeval_X,hz i hi,sub_self])
 have hl:ProperList ([]:List (Submodule Ω (MvPolynomial (Fin 4) Ω))):=by simp[ProperList]
 rw[mixed_mul hl hd hU (hS.pow d),mixed_pow hl hd hS] at hh
 exact hh
end Iris71.Height
end
end
end

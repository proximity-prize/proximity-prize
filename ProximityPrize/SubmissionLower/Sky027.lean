import ProximityPrize.SubmissionLower.North050
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1800000
set_option maxRecDepth 17000
set_option synthInstance.maxHeartbeats 100000
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
/- IrisDegreeZero -/
noncomputable section
namespace ahk.Height
set_option backward.isDefEq.respectTransparency false
open Module baw.baA abk.Geometry MvPolynomial
variable{k σ τ ι:Type} [Field k][Finite σ][Finite τ][Fintype ι]
variable{I:Ideal (MvPolynomial σ k)}
theorem uiz(hp:I.IsPrime)(hd:dim I=0):I.IsMaximal:=by
 let S:=MvPolynomial σ k ⧸ I
 let:Module.Finite k S:=moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero hd
 let:=Algebra.IsIntegral.of_finite k S
 have hs:=(Algebra.IsIntegral.isField_iff_isField (R:=k) (S:=S)
  (algebraMap k S).injective).mp (Field.toIsField k)
 exact(Ideal.Quotient.maximal_ideal_iff_isField_quotient I).mpr hs
variable[Infinite k]
theorem uiB(hd:dim I=0):mixed I []=finrank k (MvPolynomial σ k ⧸ I):=by
 let:=moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero hd
 have h:=ifC I
 rw[affineDegree_eq_finrank,deg,hd] at h
 exact h
theorem uiA(hp:I.IsPrime)(hd:dim I=0):1≤mixed I []:=by
 let:=moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero hd
 rw[uiB hd]
 exact_mod_cast (finrank_pos (R:=k) (M:=MvPolynomial σ k ⧸ I))
variable(e:(τ ⊕ ι) ≃ σ)
theorem hHE(hp:I.IsPrime)(hi:independent e I)(hd:dim I=Fintype.card ι):
  dim (I.map (dIt e k))=0:=by
 have:=hE9 e hp hi
 omega
theorem uh8(hp:I.IsPrime)(hi:independent e I)(hd:dim I=Fintype.card ι):
  mixed I (mWy k (swV e k)) =
   finrank (Param k ι) (MvPolynomial τ (Param k ι) ⧸ I.map (dIt e k)):=by
 let:Infinite (Param k ι):=Infinite.of_injective _ (algebraMap k (Param k ι)).injective
 have h:=uhx e (l:=[]) hp hi (by simp[hEW]) (by simp[hd])
 rw[List.append_nil,List.map_nil,uiB (hHE e hp hi hd)] at h
 exact h
theorem uiy{Q:Prop}(hp:I.IsPrime)(hi:independent e I)(hd:dim I=Fintype.card ι)
  (h:∀(E:Type)[Field E][Algebra k E][Algebra (Param k ι) E]
   [IsScalarTower k (Param k ι) E][Module.Finite (Param k ι) E]
   (f:MvPolynomial σ k →ₐ[k] E)(g:MvPolynomial τ (Param k ι) →ₐ[Param k ι] E),
    (∀x,x∈I↔f x=0)→(∀x,g (dIt e k x)=f x) →
    Function.Surjective g →
    mixed I (mWy k (swV e k))=finrank (Param k ι) E→Q):Q:=by
 let D:=Param k ι
 let J:=I.map (dIt e k)
 let E:=MvPolynomial τ D ⧸ J
 obtain⟨hj,hc⟩:=hFc e hp hi
 have h₀:=hHE e hp hi hd
 let:J.IsMaximal:=uiz hj h₀
 let:Field E:=Ideal.Quotient.field J
 let:Module.Finite D E:=moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero h₀
 let g:MvPolynomial τ D →ₐ[D] E:=Ideal.Quotient.mkₐ D J
 let f:=(g.restrictScalars k).comp (dIt e k)
 apply h E f g _ (fun _=>rfl) (Ideal.Quotient.mk_surjective)
  (uh8 e hp hi hd)
 intro x
 have hmem:x∈I↔dIt e k x∈J:=by
  exact Iff.of_eq (congrArg (fun P:Ideal _=>x∈P) hc.symm)
 exact hmem.trans Ideal.Quotient.eq_zero_iff_mem.symm
variable{E:Type} [Field E][Algebra k E][Algebra (Param k ι) E]
variable{f:MvPolynomial σ k →ₐ[k] E}{g:MvPolynomial τ (Param k ι) →ₐ[Param k ι] E}
omit [Infinite k] [Finite σ] [Finite τ] [Fintype ι] in
theorem mbN(hf:∀x,x∈I↔f x=0)(hc:∀x,g (dIt e k x)=f x):
  I.map (dIt e k)=RingHom.ker g:=by
 apply le_antisymm
 · apply Ideal.map_le_iff_le_comap.mpr
   intro x hx
   exact(hc x).trans ((hf x).mp hx)
 · intro x hx
   obtain⟨a,b,ha,hb⟩:=uhw e x
   have hh:a∈I:=by
    rw[hf,←hc,ha,map_mul,show g x=0 from hx,zero_mul]
   apply(Ideal.unit_mul_mem_iff_mem _ hb).mp
   rw[mul_comm,←ha]
   exact Ideal.mem_map_of_mem _ hh
theorem uh7(hp:I.IsPrime)(hi:independent e I)(hd:dim I≤Fintype.card ι)
  (hf:∀x,x∈I↔f x=0)(hc:∀x,g (dIt e k x)=f x):
  mixed I (mWy k (swV e k))=finrank (Param k ι) g.range:=by
 have h:=hE9 e hp hi
 rw[uh8 e hp hi (by omega),mbN e hf hc,
  (Ideal.quotientKerEquivRange g).toLinearEquiv.finrank_eq]
end ahk.Height
end
/- IrisGeoFibre -/
noncomputable section
namespace ahk.Geo
set_option backward.isDefEq.respectTransparency false
open Module baw.baA abk.Geometry ahk.Height
open MvPolynomial (aeval)
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{J:Ideal R}{E:Type} [Field E][Algebra Ω E]
variable{f:R →ₐ[Ω] E}
theorem gdC(hf:∀x,x∈J↔f x=0){i:Fin 5}(h:gdy J i):
  Transcendental Ω (f (MvPolynomial.X i)):=by
 intro ha
 obtain⟨c,hc⟩:=ssD ha
 apply h c
 rw[hf,map_sub,sub_eq_zero]
 exact hc.trans (f.commutes _).symm
variable[Algebra (Generic 1) E][IsScalarTower Ω (Generic 1) E]
structure Fibre(J:Ideal R) (f:R →ₐ[Ω] E):Prop where
 acv:∀x,x∈J↔f x=0
 seed:f (MvPolynomial.X 3) =
  algebraMap (Generic 1) E (anV Ω (Fin 1) (MvPolynomial.X 0))
 full:Function.Surjective (aeval (R:=Generic 1)
  ![f (MvPolynomial.X 0),f (MvPolynomial.X 1),f (MvPolynomial.X 2),f (MvPolynomial.X 4)])
 degree:gdJ J=finrank (Generic 1) E
theorem gd4{Q:Prop}(hp:J.IsPrime)(hd:dim J=1)(hs:gdy J 3)
  (h:∀(E:Type)[Field E][Algebra Ω E][Algebra (Generic 1) E]
   [IsScalarTower Ω (Generic 1) E][Module.Finite (Generic 1) E]
   (f:R →ₐ[Ω] E),Fibre J f→Q):Q:=by
 apply uiy fza hp (rSQ hp hs) (by simpa using hd)
 intro E _ _ _ _ _ f g hf hc hg hn
 apply h E f
 rw[rTd] at hn
 refine⟨hf,?_,?_,hn⟩
 · have ht:=hc (swV fza Ω 0)
   rw[tTA,g.commutes] at ht
   exact ht.symm
 · have hv (i:Fin 4):=hc (MvPolynomial.X (fza (.inl i)))
   have hh:aeval (R:=Generic 1) ![f (MvPolynomial.X 0),f (MvPolynomial.X 1),
     f (MvPolynomial.X 2),f (MvPolynomial.X 4)]=g:=by
    ext i
    rw[MvPolynomial.aeval_X]
    have he:=hv i
    rw[tTz] at he
    rw[he]
    fin_cases i<;>rfl
   rw[hh]
   exact hg
section hEX
variable[Algebra (Generic 2) E][IsScalarTower Ω (Generic 2) E]
structure qqI(J:Ideal R) (f:R →ₐ[Ω] E):Prop where
 acv:∀x,x∈J↔f x=0
 seed:∀i,f (swV slots Ω i) =
  algebraMap (Generic 2) E (anV Ω (Fin 2) (MvPolynomial.X i))
 full:Function.Surjective (aeval (R:=Generic 2)
  ![f (MvPolynomial.X 0),f (MvPolynomial.X 1),f (MvPolynomial.X 2)])
 degree:hFx J=finrank (Generic 2) E
theorem qrh{Q:Prop}(hp:J.IsPrime)(hd:dim J=2)(hs:lWr J= ⊥)
  (h:∀(E:Type)[Field E][Algebra Ω E][Algebra (Generic 2) E]
   [IsScalarTower Ω (Generic 2) E][Module.Finite (Generic 2) E]
   (f:R →ₐ[Ω] E),qqI J f→Q):Q:=by
 apply uiy slots hp (hFg hs) (by simpa using hd)
 intro E _ _ _ _ _ f g hf hc hg hn
 apply h E f
 have hl:hEW [S,T]:=by
  intro A h
  simp at h
  rcases h with rfl|rfl<;>exact fyC ..
 rw[←ptn hl (I:=J) (by simp[hd]) uhv.symm] at hn
 refine⟨hf,?_,?_,hn⟩
 · intro i
   have ht:=hc (swV slots Ω i)
   rw[tTA,g.commutes] at ht
   exact ht.symm
 · have hv (i:Fin 3):=hc (MvPolynomial.X (slots (.inl i)))
   have hh:aeval (R:=Generic 2) ![f (MvPolynomial.X 0),f (MvPolynomial.X 1),
     f (MvPolynomial.X 2)]=g:=by
    ext i
    rw[MvPolynomial.aeval_X]
    have he:=hv i
    rw[tTz] at he
    rw[he]
    fin_cases i<;>rfl
   rw[hh]
   exact hg
end hEX
end ahk.Geo
end
noncomputable section
namespace ahk.Descent
set_option backward.isDefEq.respectTransparency false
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
@[simp] theorem uh3 (c:Ω) (x:L):
  descend k Ω L (c ⊗ₜ[k] x)=c•x:=(Algebra.smul_def _ _).symm
theorem sa9[Normal k Ω]{b:ι→ L}(hb:LinearIndependent Ω b)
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
theorem uif{U V:Submodule k L}{g:Ω ⊗[k] L}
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
def aE3(g:Ω ⊗[k] L)(b:ι→ L):
  ((ι→Ω)×(ι→Ω)) →ₗ[Ω] (Ω ⊗[k] L) where
 toFun w:=(∑i,w.1 i ⊗ₜ[k] b i)+g*(∑i,w.2 i ⊗ₜ[k] b i)
 map_add' x y:=by
  simp only[Prod.fst_add,Prod.snd_add,Pi.add_apply,add_tmul,Finset.sum_add_distrib,mul_add]
  exact add_add_add_comm _ _ _ _
 map_smul' c x:=by
  simp only[Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,←smul_tmul',←Finset.smul_sum,
   mul_smul_comm,RingHom.id_apply,smul_add]
theorem uia[Normal k Ω]{b:ι→ L}(hb:LinearIndependent Ω b)
  {g:Ω ⊗[k] L}(hg:g≠0)(h0:descend k Ω L g=0):
  Function.Injective (aE3 g b):=by
 refine(injective_iff_map_eq_zero _).mpr ?_
 rintro ⟨a,c⟩ (h:(∑i,a i ⊗ₜ[k] b i)+g*(∑i,c i ⊗ₜ[k] b i)=0)
 have h':=congrArg (descend k Ω L) h
 simp only[map_add,map_sum,map_mul,h0,zero_mul,add_zero,map_zero,uh3] at h'
 have ha:a=0:=funext <| Fintype.linearIndependent_iff.mp hb a h'
 subst a
 simp only[Pi.zero_apply,zero_tmul,Finset.sum_const_zero,zero_add] at h
 have hc:∀i,c i=0:=by
  by_contra hn
  obtain⟨v,hv⟩:=sa9 (k:=k) hb hn
  apply hg
  rw[←hv] at h
  have:=congrArg (fun x=>x*(↑v⁻¹:Ω ⊗[k] L)) h
  simpa[mul_assoc] using this
 exact Prod.ext rfl (funext hc)
theorem qqS[Normal k Ω]{U V:Submodule k L}(h1:1∈U)(hf:U.FG)(ht:V.FG)
  {g:Ω ⊗[k] L}(hg:g≠0)(hu:g∈U.baseChange Ω)(h0:descend k Ω L g=0)
  {b:ι→ L}(hb:LinearIndependent Ω b)(hv:∀i,b i∈V):
  2*Fintype.card ι≤finrank k (U*V:Submodule k L):=by
 letI:Module.Finite k (U*V:Submodule k L):=Module.Finite.iff_fg.mpr (hf.mul ht)
 letI:Module.Finite Ω ((U*V).baseChange Ω):=
  Module.Finite.of_surjective _ ((U*V).toBaseChange_surjective Ω)
 have hmem:∀w,aE3 g b w∈(U*V).baseChange Ω:=by
  rintro ⟨a,c⟩
  apply add_mem
  · apply sum_mem
    intro i _
    exact tmul_mem_baseChange_of_mem _ (by simpa using mul_mem_mul h1 (hv i))
  · rw[Finset.mul_sum]
    exact sum_mem fun i _=>uif hu _ (hv i)
 let f:=(aE3 g b).codRestrict ((U*V).baseChange Ω) hmem
 have hin:Function.Injective f:=fun _ _ h=>
  uia hb hg h0 (congrArg Subtype.val h)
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
theorem uij(k:Type*)[Field k][Algebra k L](s:L)(m:ℕ):(seg k s m).FG:=
 fg_span (Set.finite_range _)
theorem uik(k:Type*)[Field k][Algebra k L](s:L){i m:ℕ}(h:i< m):
  s^i∈seg k s m:=subset_span ⟨⟨i,h⟩,rfl⟩
theorem uin(k:Type*)[Field k][Algebra k L](s:L)(hm:0< m):
  (1:L)∈seg k s m:=by simpa using uik k s hm
theorem uil(h:m≤n):seg k s m≤ seg k s n:=
 span_le.mpr fun _ ⟨i,hi⟩=>hi ▸ uik k s (i.isLt.trans_le h)
theorem uim(s:L)(m n:ℕ):seg k s m*seg k s n≤ seg k s (m+n):=by
 unfold seg
 rw[span_mul_span,span_le]
 rintro _ ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
 change s^i.val*s^j.val∈seg k s (m+n)
 rw[←pow_add]
 exact uik k s (Nat.add_lt_add i.isLt j.isLt)
theorem uip(s:L)(m n:ℕ):seg k s (m+n) ≤
  seg k s m⊔(span k {s^m})*seg k s n:=by
 apply span_le.mpr
 rintro _ ⟨i,rfl⟩
 by_cases hi:i.val< m
 · exact mem_sup_left (uik k s hi)
 apply mem_sup_right
 apply mem_span_singleton_mul.mpr
 refine⟨s^(i.val-m),uik k s (by omega),?_⟩
 rw[←pow_add,Nat.add_sub_of_le (Nat.le_of_not_gt hi)]
theorem uir(a:L)(hf:V.FG):
  finrank k ↥(span k {a}*V)≤finrank k V:=by
 letI:=Module.Finite.iff_fg.mpr hf
 have he:span k {a}*V=V.map (LinearMap.mulLeft k a):=by
  ext
  exact mem_span_singleton_mul
 rw[he]
 apply Submodule.finrank_map_le
theorem uh0(s:L)(m q:ℕ)(hf:V.FG):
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
  have hA:A.FG:=hf.mul (uij _ _ _)
  have hB:B.FG:=hf.mul (uij _ _ _)
  have hD:D.FG:=(fg_span_singleton _).mul hB
  letI:=Module.Finite.iff_fg.mpr hA
  letI:=Module.Finite.iff_fg.mpr hD
  have hs:V*seg k s (q*m+m)≤A⊔D:=by
   have h:V*seg k s (q*m+m)≤V*(seg k s (q*m)⊔span k {s^(q*m)}*seg k s m):=
    mul_le.mpr fun _ hx _ hy=>mul_mem_mul hx (uip s (q*m) m hy)
   rw[Submodule.mul_sup,mul_left_comm V (span k {s^(q*m)})] at h
   exact h
  rw[Nat.succ_mul,Nat.succ_mul]
  apply(finrank_mono hs).trans
  apply(Nat.le_add_right _ (finrank k ↥(A⊓D))).trans
  rw[finrank_sup_add_finrank_inf_eq]
  exact Nat.add_le_add ih (uir _ hB)
end
end ahk.Descent
end
/- IrisDescentSmall -/
noncomputable section
namespace ahk.Descent
set_option backward.isDefEq.respectTransparency false
section
open Module Submodule TensorProduct
open scoped TensorProduct
variable{k Ω L:Type*} [Field k][Field Ω][Field L]
variable[Algebra k Ω][Algebra k L][Algebra Ω L][IsScalarTower k Ω L]
variable{s:L}{m n:ℕ}{B:Submodule k L}
def Free(Ω:Type*)[Field Ω][Algebra Ω L](s:L)(B:Submodule k L)(n:ℕ):Prop:=
 ∀q:ℕ, ∃b:(Fin n×Fin q)→ L,LinearIndependent Ω b∧ ∀i,b i∈B*seg k s q
theorem uig{a t:ℕ}(h:a<2*(m*n)):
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
 exact mul_mem_mul hx (uil (Nat.add_le_add_right hm' _) (uim s _ _ hy))
theorem small[Normal k Ω](hs:Free Ω s B n)(h1:1∈B)(hf:B.FG)
  (hm:0< m)(hr:finrank k ↥(B^3*seg k s m)<2*(m*n)){t:ℕ}(ht:0<t)
  {g:Ω ⊗[k] L}(hu:g∈(B^2*seg k s t).baseChange Ω)(h0:descend k Ω L g=0):
  g=0:=by
 by_contra hg
 obtain⟨q,hq⟩:=uig (t:=t) hr
 obtain⟨b,hb,hv⟩:=hs (q*m)
 have hU:1∈B^2*seg k s t:=by
  simpa using mul_mem_mul (show(1:L)∈B^2 by simpa using pow_mem_pow B h1 2) (uin k s ht)
 have hd:=qqS hU ((hf.pow 2).mul (uij _ _ _)) (hf.mul (uij _ _ _)) hg hu h0 hb hv
 rw[Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hd
 letI:=Module.Finite.iff_fg.mpr ((hf.pow 3).mul (uij k s ((t+q)*m)))
 exact hq.not_ge (hd.trans ((finrank_mono (enlarge hm t q)).trans
  (uh0 s m (t+q) (hf.pow 3))))
end
section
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
theorem t7A(hx:Transcendental Ω x){b:Fin n→ L}(hb:LinearIndependent D b)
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
   exact mul_mem_mul_rev (hB p.1) (uik k _ p.2.isLt)
end
/- IrisDescentDirect -/
section
open Module Submodule TensorProduct
open scoped TensorProduct
variable{k Ω L:Type*} [Field k][Field Ω][Field L]
variable[Algebra k Ω][Algebra k L][Algebra Ω L][IsScalarTower k Ω L]
variable{U V:Submodule k L}{W:Submodule Ω L}
def gjw(Ω:Type*)[Field Ω][Algebra k Ω][Algebra Ω L][IsScalarTower k Ω L]
  (U:Submodule k L):Prop:=
 ∀g∈U.baseChange Ω,descend k Ω L g=0→ g=0
theorem gjw.mono(h:gjw Ω U)(hle:V≤U):gjw Ω V:=by
 intro g hg
 apply h g
 have hin:V.baseChange Ω≤U.baseChange Ω:=by
  apply baseChange_le_iff_le_comap.mpr
  intro x hx
  exact tmul_mem_baseChange_of_mem 1 (hle hx)
 exact hin hg
theorem gjw.scale{a:L}(h:gjw Ω U)(ha:a≠0)
  (hle:∀x∈V,a*x∈U):gjw Ω V:=by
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
theorem gjw.linear{ι:Type*}{b:ι→ L}(h:gjw Ω U)(hb:LinearIndependent k b)
  (hv:∀i,b i∈U):LinearIndependent Ω b:=by
 have h1:=Module.Flat.linearIndependent_one_tmul (S:=Ω) hb
 have h2:span Ω (Set.range (fun i=>(1:Ω) ⊗ₜ[k] b i))≤U.baseChange Ω:=
  span_le.mpr fun _ ⟨i,hi⟩=>hi ▸ tmul_mem_baseChange_of_mem 1 (hv i)
 have h3:Disjoint (span Ω (Set.range (fun i=>(1:Ω) ⊗ₜ[k] b i)))
   (LinearMap.ker (descend k Ω L).toLinearMap):=by
  rw[disjoint_iff]
  exact eq_bot_iff.mpr fun g hg=>h g (h2 hg.1) hg.2
 simpa only[Function.comp_def,AlgHom.toLinearMap_apply,uh3,one_smul]
  using h1.map h3
theorem gjw.rank(h:gjw Ω U)(hu:U.FG)(hw:W.FG)(hle:∀x∈U,x∈W):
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
theorem uio(ha:a∈seg k s m)(hx:x∈U*seg k s n):
  a*x∈U*seg k s (m+n):=by
 have h:seg k s m*(U*seg k s n)≤U*seg k s (m+n):=by
  rw[mul_left_comm]
  exact mul_le.mpr fun _ hu _ hs=>mul_mem_mul hu (uim s m n hs)
 exact h (mul_mem_mul ha hx)
def d2T(s:L)(U:Submodule k L)(x:L):Prop:=
 ∃a:L, ∃m:ℕ,a≠0∧0< m∧a∈seg k s m∧a*x∈U*seg k s m
theorem d2T.mem(s:L)(hx:x∈U):d2T s U x:=
 ⟨1,1,one_ne_zero,by decide,uin k s (by decide),
  by simpa using mul_mem_mul hx (uin k s (by decide:0<1))⟩
theorem d2T.add(hx:d2T s U x)(hy:d2T s U y):d2T s U (x+y):=by
 obtain⟨a,m,ha,hm,hma,hx⟩:=hx
 obtain⟨b,n,hb,hn,hnb,hy⟩:=hy
 refine⟨a*b,m+n,mul_ne_zero ha hb,Nat.add_pos_left hm _,uim s m n (mul_mem_mul hma hnb),?_⟩
 rw[mul_add,mul_assoc,mul_assoc,mul_left_comm a b x]
 apply add_mem
 · rw[Nat.add_comm]
   exact uio hnb hx
 · exact uio hma hy
theorem d2T.smul(hf:Fractions k D s)(z:D)(hx:d2T s U x):
  d2T s U (z•x):=by
 obtain⟨a,m,ha,hm,hma,ha'⟩:=hf z
 obtain⟨b,n,hb,hn,hnb,hx⟩:=hx
 refine⟨a*b,m+n,mul_ne_zero ha hb,Nat.add_pos_left hm _,uim s m n (mul_mem_mul hma hnb),?_⟩
 rw[Algebra.smul_def,mul_mul_mul_comm]
 exact uio ha' hx
theorem uhX(hf:Fractions k D s)(hx:x∈span D (U:Set L)):d2T s U x:=by
 induction hx using Submodule.span_induction with
 | mem _ h=>exact d2T.mem s h
 | zero=>exact d2T.mem s (zero_mem _)
 | add _ _ _ _ h h'=>exact h.add h'
 | smul z _ _ h=>exact d2T.smul hf z h
theorem clear(hV:V.FG)(hx:∀x∈V,d2T s U x):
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
  refine⟨a*b,m+n,mul_ne_zero ha hb,Nat.add_pos_left hm _,uim s m n (mul_mem_mul hma hnb),?_⟩
  intro z hz
  obtain⟨x,hx,y,hy,rfl⟩:=Submodule.mem_sup.mp hz
  rw[mul_add,mul_assoc,mul_assoc,mul_left_comm a b x]
  apply add_mem
  · rw[Nat.add_comm]
    exact uio hnb (h _ hx)
  · exact uio hma (h' _ hy)
variable{Ω:Type*} [Field Ω][Algebra k Ω][Algebra Ω L][IsScalarTower k Ω L]
theorem uh5(hf:Fractions k D s)(ht:∀t,0<t→ gjw Ω (U*seg k s t))
  (hV:V.FG)(hx:∀x∈V,x∈span D (U:Set L)):gjw Ω V:=by
 obtain⟨a,m,ha,hm,_,h⟩:=clear hV fun x hx'=>uhX hf (hx x hx')
 exact(ht m hm).scale ha h
end
/- IrisDescentFractions -/
section
open Module Submodule Polynomial
variable{k D L:Type*} [Field k][Field D][Field L]
variable[Algebra k L][Algebra D L]
theorem uie(s:L)(p:Polynomial k):
  ∃m:ℕ,0< m∧aeval s p∈seg k s m:=by
 induction p using Polynomial.induction_on' with
 | monomial n c=>
  refine⟨n+1,Nat.succ_pos _,?_⟩
  rw[aeval_monomial,←Algebra.smul_def]
  exact smul_mem _ c (uik k s (Nat.lt_succ_self n))
 | add p q hp hq=>
  obtain⟨m,hm,hp⟩:=hp
  obtain⟨n,hn,hq⟩:=hq
  refine⟨m+n,Nat.add_pos_left hm _,?_⟩
  rw[map_add]
  exact add_mem (uil (Nat.le_add_right m n) hp)
   (uil (Nat.le_add_left n m) hq)
variable[Algebra k D][Algebra (Polynomial k) D][IsScalarTower k (Polynomial k) D]
variable[IsScalarTower k D L][IsFractionRing (Polynomial k) D]
theorem uib(p:Polynomial k):
  aeval (algebraMap D L (algebraMap (Polynomial k) D Polynomial.X)) p =
   algebraMap D L (algebraMap (Polynomial k) D p):=by
 let f:=(IsScalarTower.toAlgHom k D L).comp (IsScalarTower.toAlgHom k (Polynomial k) D)
 change aeval (f Polynomial.X) p=f p
 rw[aeval_algHom_apply,aeval_X_left];rfl
theorem uic:
  Fractions k D (algebraMap D L (algebraMap (Polynomial k) D Polynomial.X)):=by
 let s:=algebraMap D L (algebraMap (Polynomial k) D Polynomial.X)
 intro z
 obtain⟨p,q,hq,rfl⟩:=IsFractionRing.div_surjective (Polynomial k) z
 obtain⟨m,hm,hp⟩:=uie s p
 obtain⟨n,hn,hq'⟩:=uie s q
 have hq0:algebraMap D L (algebraMap (Polynomial k) D q)≠0:=by
  exact(map_ne_zero_iff _ (algebraMap D L).injective).mpr
   ((map_ne_zero_iff _ (IsFractionRing.injective (Polynomial k) D)).mpr
    (nonZeroDivisors.ne_zero hq))
 unfold s at hp hq'
 rw[uib] at hp hq'
 refine⟨_,m+n,hq0,Nat.add_pos_left hm _,uil (Nat.le_add_left n m) hq',?_⟩
 rw[map_div₀,mul_div_cancel₀ _ hq0]
 exact uil (Nat.le_add_right m n) hp
theorem t7B:
  Transcendental k (algebraMap (Polynomial k) D Polynomial.X):=by
 rw[transcendental_iff_injective]
 let f:=IsScalarTower.toAlgHom k (Polynomial k) D
 have he:aeval (R:=k) (f Polynomial.X)=f:=by ext;simp
 change Function.Injective (aeval (R:=k) (f Polynomial.X))
 rw[he]
 exact IsFractionRing.injective (Polynomial k) D
end
end
end ahk.Descent
end
/- IrisDescentClosure -/
noncomputable section
namespace ahk.Descent
set_option backward.isDefEq.respectTransparency false
open Module Submodule
open scoped Pointwise
variable{k Ω D L:Type*} [Field k][Field Ω][Field D][Field L]
variable[Algebra k Ω][Algebra k L][Algebra Ω L][IsScalarTower k Ω L]
variable[Algebra k D][Algebra D L][IsScalarTower k D L]
variable{B:Submodule k L}{s:L}{x:D}{n:ℕ}{b:Fin n→ L}
def Tight(Ω:Type*)[Field Ω][Algebra Ω L](s:L)(U:Submodule k L)(n:ℕ):Prop:=
 ∃q>0, ∃W:Submodule Ω L,W.FG∧finrank Ω W<(n+1)*q ∧
  ∀z∈U*seg k s q,z∈W
theorem uis(h1:(1:L)∈B):B≤B^2:=by
 rw[sq]
 exact fun _ hz=>by simpa using mul_mem_mul hz h1
theorem forced(ht:∀t,0<t→ gjw Ω (B^2*seg k s t))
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
  | succ i=>simpa[c] using uis h1 (hm i)
 obtain⟨q,hq,W,hW,hr,hsub⟩:=hu
 have hfree:Free k s (B^2:Submodule k L) (n+1):=by
  rw[←hs]
  exact t7A hx hc hc'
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
 one_mem':=hc _ (uis h1 h1)
 algebraMap_mem' a:=by
  change algebraMap D L a∈span D (Set.range b)
  rw[Algebra.algebraMap_eq_smul_one]
  exact smul_mem _ a (hc _ (uis h1 h1))
 mul_mem':=by
  have h:span D (Set.range b)*span D (Set.range b)≤ span D (Set.range b):=by
   rw[span_mul_span,span_le]
   rintro _ ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
   exact hc _ (by rw[sq];exact mul_mem_mul (hm i) (hm j))
  intro a b ha hb
  exact h (mul_mem_mul ha hb)
theorem uhY(hf:Fractions k D s)(ht:∀t,0<t→ gjw Ω (B^2*seg k s t))
  (h1:(1:L)∈B)(hm:∀i,b i∈B)
  (hc:∀z∈B^2,z∈span D (Set.range b))
  {V:Submodule k L}(hv:V.FG)(hle:∀x∈V,x∈algebra h1 hm hc):
  gjw Ω V:=by
 have h:span D (Set.range b)≤ span D (↑(B^2:Submodule k L):Set L):=
  span_mono fun _ ⟨i,hi⟩=>hi ▸ uis h1 (hm i)
 exact uh5 hf ht hv fun x hx=>h (hle x hx)
end ahk.Descent
end
/- IrisDescentTight -/
noncomputable section
namespace ahk.Descent
set_option backward.isDefEq.respectTransparency false
open Module Submodule
open scoped Pointwise
variable{k Ω D L:Type*} [Field k][Field Ω][Field D][Field L]
variable[Algebra k Ω][Algebra k L][Algebra Ω L][IsScalarTower k Ω L]
variable[Algebra Ω D][Algebra D L][IsScalarTower Ω D L]
variable{U:Submodule k L}{s:L}{n:ℕ}{b:Fin n→ L}
theorem ue7(Ω:Type*)[Field Ω][Algebra Ω L](b:Fin n→ L)(s:L)(m:ℕ):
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
theorem uh6(Ω:Type*)[Field Ω][Algebra k Ω][Algebra Ω L][IsScalarTower k Ω L]
  (hf:U.FG):(span Ω (U:Set L)).FG:=by
 obtain⟨t,ht,he⟩:=fg_def.mp hf
 rw[←he,span_span_of_tower]
 exact fg_span ht
theorem anE(hf:U.FG)(hd:Fractions Ω D s)(hs:∀x∈U,x∈span D (Set.range b)):
  Tight Ω s U n:=by
 let A:=span Ω (Set.range b)
 let W:=span Ω (U:Set L)
 have hw:W≤(span D (A:Set L)).restrictScalars Ω:=by
  apply span_le.mpr
  intro x hx
  exact span_mono (show Set.range b⊆(A:Set L) from subset_span) (hs x hx)
 obtain⟨a,m,ha,hm,_,hac⟩:=clear (uh6 Ω hf) (fun x hx=>uhX hd (show x ∈
  span D (A:Set L) from hw hx))
 let q:=n*m+1
 let f:=LinearMap.mulLeft Ω a⁻¹
 let J:=A*seg Ω s (q+m)
 have hfJ:J.FG:=(fg_span (Set.finite_range b)).mul (uij Ω s _)
 letI:=Module.Finite.iff_fg.mpr hfJ
 refine⟨q,Nat.succ_pos _,J.map f,hfJ.map f,?_,?_⟩
 · apply(Submodule.finrank_map_le f J).trans_lt
   apply(ue7 Ω b s (q+m)).trans_lt
   rw[Nat.mul_add,Nat.succ_mul]
   exact Nat.add_lt_add_left (Nat.lt_succ_self _) _
 · have h:U*seg k s q≤(J.map f).restrictScalars k:=by
    apply mul_le.mpr
    intro x hx y hy
    have hy':y∈seg Ω s q:=
     (show seg k s q≤(seg Ω s q).restrictScalars k from
      span_le.mpr fun _ ⟨i,hi⟩=>hi ▸ uik Ω s i.isLt) hy
    have hax:a*x∈A*seg Ω s m:=hac x (subset_span hx)
    refine⟨y*(a*x),uio hy' hax,?_⟩
    change a⁻¹*(y*(a*x))=x*y
    rw[mul_comm y,←mul_assoc,←mul_assoc,inv_mul_cancel₀ ha,one_mul]
   exact fun _ hx=>h hx
end ahk.Descent
end
section
/- IrisDescentSamples -/
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Descent
open Module Submodule
variable{k R E ι:Type*} [Field k][CommRing R][Field E][Algebra k R][Algebra k E]
variable{V A:Submodule k R}{N m:ℕ}{t:Finset ι}{x:R}
theorem ptX(φ:R →ₐ[k] E)(g:ι→R →ₐ[k] k)(hv:V.FG)(ht:N≤t.card)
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
theorem uhZ{s:E}{A:Submodule k E}(h1:(1:E)∈A)(hs:s∈A)(m:ℕ):
  seg k s m≤A^(m-1):=by
 apply span_le.mpr
 rintro _ ⟨i,rfl⟩
 have e:m-1=i.val+(m-1-i.val):=by omega
 rw[e,pow_add]
 simpa using mul_mem_mul (pow_mem_pow A hs i.val) (pow_mem_pow A h1 (m-1-i.val))
theorem uih(φ:R →ₐ[k] E)(g:ι→R →ₐ[k] k)(hv:V.FG)(ha:A.FG)
  (h1:(1:R)∈A)(hx:x∈A)(ht:N≤t.card)
  (h:∀u⊆t,N≤u.card→ ∀f∈V^3*A^(m-1),(∀i∈u,g i f=0)→φ f=0):
  finrank k ↥((V.map φ.toLinearMap)^3*seg k (φ x) m)≤N:=by
 have hh:=ptX φ g ((hv.pow 3).mul (ha.pow (m-1))) ht h
 rw[Submodule.map_mul,Submodule.map_pow,Submodule.map_pow] at hh
 letI:=Module.Finite.iff_fg.mpr (((hv.map φ.toLinearMap).pow 3).mul
  ((ha.map φ.toLinearMap).pow (m-1)))
 have h1':(1:E)∈A.map φ.toLinearMap:=⟨1,h1,map_one φ⟩
 have h2':φ x∈A.map φ.toLinearMap:=⟨x,hx,rfl⟩
 exact(finrank_mono (mul_le.mpr fun _ ha _ hb=>
  mul_mem_mul ha (uhZ h1' h2' _ hb))).trans hh
end ahk.Descent
end
end
/- IrisParameter -/
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Parameter
open Module Submodule baw.baA
open ahk.Descent
open MvPolynomial («X»)
abbrev ma3(Ω:Type) [Field Ω]:=Param Ω (Fin 1)
variable{Ω E:Type} [Field Ω][Field E]
variable[Algebra Ω E][Algebra (ma3 Ω) E][IsScalarTower Ω (ma3 Ω) E]
def parameter (w : Ω) : ma3 Ω := anV Ω (Fin 1) («X» 0) + algebraMap Ω _ w
theorem trans(w:Ω):Transcendental Ω (parameter w):=by
 have hx : Transcendental Ω (anV Ω (Fin 1) («X» 0)) :=
  (transcendental_algebraMap_iff (IsFractionRing.injective _ _)).mpr
   (MvPolynomial.transcendental_X Ω (0:Fin 1))
 intro ha
 have hb:=ha.sub (isAlgebraic_algebraMap (A:=ma3 Ω) w)
 apply hx
 simpa only[parameter,add_sub_cancel_right] using hb
def src(E:Type)[Field E](w:Ω)[Algebra (ma3 Ω) E]:=
 algebraMap (ma3 Ω) E (parameter w)
theorem src_eq(w:Ω):
  src E w = algebraMap (ma3 Ω) E (anV Ω (Fin 1) («X» 0)) + algebraMap Ω E w := by
 rw[src,parameter,map_add,←IsScalarTower.algebraMap_apply]
theorem polynomial(w:Ω)(f:MvPolynomial (Fin 1) Ω):
  ∃m:ℕ,0< m∧algebraMap (ma3 Ω) E (anV Ω (Fin 1) f)∈seg Ω (src E w) m:=by
 induction f using MvPolynomial.induction_on with
 | C c=>
  refine⟨1,by decide,?_⟩
  rw[show MvPolynomial.C c=algebraMap Ω (MvPolynomial (Fin 1) Ω) c from rfl,
   AlgHom.commutes,←IsScalarTower.algebraMap_apply,Algebra.algebraMap_eq_smul_one]
  exact smul_mem _ _ (uin _ _ (by decide))
 | add p q hp hq=>
  obtain⟨m,hm,hp⟩:=hp
  obtain⟨n,hn,hq⟩:=hq
  refine⟨m+n,Nat.add_pos_left hm _,?_⟩
  rw[map_add,map_add]
  exact add_mem (uil (Nat.le_add_right m n) hp) (uil (Nat.le_add_left n m) hq)
 | mul_X p i hp=>
  obtain⟨m,hm,hp⟩:=hp
  refine⟨m+2,Nat.add_pos_left hm _,?_⟩
  rw[map_mul,map_mul,Subsingleton.elim i (0:Fin 1)]
  apply uim (k:=Ω) (src E w) m 2
  apply mul_mem_mul hp
  have hx:src E w∈seg Ω (src E w) 2:=by
   simpa using uik Ω (src E w) (show 1<2 by decide)
  have hc:algebraMap Ω E w∈seg Ω (src E w) 2:=by
   rw[Algebra.algebraMap_eq_smul_one]
   exact smul_mem _ _ (uin _ _ (by decide))
  simpa only[src_eq,add_sub_cancel_right] using sub_mem hx hc
theorem kuE(w:Ω):Fractions Ω (ma3 Ω) (src E w):=by
 intro z
 let θ:=anV Ω (Fin 1)
 obtain⟨p,q,hq,rfl⟩:=IsFractionRing.div_surjective (MvPolynomial (Fin 1) Ω) z
 obtain⟨m,hm,hp⟩:=polynomial (E:=E) w p
 obtain⟨n,hn,hq'⟩:=polynomial (E:=E) w q
 have hq0:algebraMap (ma3 Ω) E (θ q)≠0:=
  (map_ne_zero_iff _ (algebraMap (ma3 Ω) E).injective).mpr
   ((map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin 1) Ω) (ma3 Ω))).mpr
    (nonZeroDivisors.ne_zero hq))
 refine⟨_,m+n,hq0,Nat.add_pos_left hm _,uil (Nat.le_add_left n m) hq',?_⟩
 change algebraMap (ma3 Ω) E (θ q)*algebraMap (ma3 Ω) E (θ p/θ q)∈_
 rw[map_div₀,mul_div_cancel₀ _ hq0]
 exact uil (Nat.le_add_right m n) hp
end ahk.Parameter
end
end
end
noncomputable section
namespace ahk.Height
set_option backward.isDefEq.respectTransparency false
/- IrisHeightPush -/
section
open Module Submodule baw.baA abk.Geometry MvPolynomial Filter
open ahk.Descent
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
 have h:=dUF A f.toLinearMap
 have he:LinearMap.ker f.toLinearMap=I.restrictScalars k:=by
  ext x
  exact(hf x).symm
 rw[he] at h
 rw[ucz]
 omega
theorem Realize.ugi{I:Ideal R}{J:Ideal W}(h:Realize f g A B)
  (hf:∀x,x∈I↔f x=0)(hg:∀x,x∈J↔g x=0)
  (ha:amg A)(hb:amg B)(hd:gjw Ω (A.map f.toLinearMap)):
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
  rw[rPD,rPD] at hh
  exact_mod_cast (show affineHilbertFunction I n≤affineHilbertFunction J n from
   Int.ofNat_le.mp hh)
 exact(Polynomial.natDegree_le_of_eventually_eval_natCast_le
  (eventually_eval_affineHilbertPolynomial_nonneg I) he).1
variable[Infinite k][Infinite Ω]
variable{U:Submodule k (MvPolynomial σ k)}{V:Submodule Ω (MvPolynomial τ Ω)}
theorem uau(hu:amg U)(hd:dim I≤1):
  ∃t:ℕ, ∀j≥t, ∀m≥t,
   col I ((standard σ k)^j*U^(m+1))-col I ((standard σ k)^j*U^m)=symbol I [U]:=by
 obtain⟨t,ht⟩:=dQl (l:=[U]) (I:=I) (ptC σ k) (ptD σ k) hu
  (fun _ ha=> .inr (List.mem_singleton.mp ha)) hd
 refine⟨t,fun j hj m hm=> ?_⟩
 rw[pow_succ,←mul_assoc]
 exact ht j m hj hm
theorem degree_le(hu:amg U)(hv:amg V)(hi:dim I≤1)(hj:dim J≤1)
  (h:∀i j:ℕ,col I ((standard σ k)^i*U^j)≤col J ((standard τ Ω)^i*V^j)):
  mixed I [U]≤mixed J [V]:=by
 obtain⟨a,ha⟩:=uau hu hi
 obtain⟨b,hb⟩:=uau hv hj
 have hh:=slope_mono (ha (a+b) (Nat.le_add_right _ _)) (hb (a+b) (Nat.le_add_left _ _))
  (h (a+b))
 unfold mixed
 exact_mod_cast hh
end
section
open Module Submodule baw.baA abk.Geometry MvPolynomial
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
theorem uiw[Finite S](h0:0∈S):amg (restrictSupport k S):=by
 rw[←support_map h0]
 refine⟨⟨1,(ptD S k).1,map_one (monomialMap k S)⟩,?_⟩
 letI:=(ptD S k).2
 infer_instance
omit [Finite σ] in
theorem uiv[Finite S](h0:0∈S)(hs:∀i,Finsupp.single i 1∈S):
  ifa (restrictSupport k S):=by
 apply ifg (uiw h0).1
 intro i
 exact(monomial_mem_restrictSupport _).mpr (.inl (hs i))
theorem uh2(φ:MvPolynomial τ k →ₐ[k] MvPolynomial σ k)
  (A:Submodule k (MvPolynomial τ k))[Module.Finite k A]:
  col (I.comap φ) A=col I (A.map φ.toLinearMap):=by
 let f:=((Ideal.Quotient.mkₐ k I).toLinearMap).comp φ.toLinearMap
 have h:=dUF A f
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
 rw[ucz,col]
 omega
theorem uix[Finite S](h0:0∈S)(n:ℕ):
  (affineHilbertFunction (I.comap (monomialMap k S)) n:ℤ) =
   col I ((restrictSupport k S)^n):=by
 letI:=((ptD S k).pow n).2
 have h:=uh2 (I:=I) (monomialMap k S) ((standard S k)^n)
 rw[Submodule.map_pow,support_map h0,rPD] at h
 exact h
theorem coeff_one{d:ℤ}(I:Ideal (MvPolynomial σ k))
  (h:baw.Coeff (fun n=>affineHilbertFunction I n) 1 d):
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
 simp_rw [uix h0]
 exact ifH I (uiw h0) (uiv h0 hs) hd
end
/- IrisHeightProjection -/
section
open ahk.Descent
variable{k Ω E σ τ:Type*} [Field k][Field Ω][Field E]
variable[Algebra k Ω][Algebra k E][Algebra Ω E][IsScalarTower k Ω E]
variable{I:Ideal (MvPolynomial σ k)}{J:Ideal (MvPolynomial τ Ω)}
variable{f:MvPolynomial σ k →ₐ[k] E}{g:MvPolynomial τ Ω →ₐ[Ω] E}
variable{A:Submodule k (MvPolynomial σ k)}{B:Submodule Ω (MvPolynomial τ Ω)}
theorem uit{d:σ →₀ ℕ}(hd:d.degree≤1)(hn:d≠0):
  ∃i,d=Finsupp.single i 1:=by
 obtain⟨i,hi⟩:=Finsupp.support_nonempty_iff.mpr hn
 have hl:Finsupp.single i 1≤d:=Finsupp.single_le_iff.mpr
  (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
 have hg:=congrArg Finsupp.degree (tsub_add_cancel_of_le hl)
 rw[map_add,Finsupp.degree_single] at hg
 have hz:=(Finsupp.degree_eq_zero_iff _).mp (show(d-Finsupp.single i 1).degree=0 by omega)
 exact⟨i,le_antisymm (tsub_eq_zero_iff_le.mp hz) hl⟩
theorem uii(h0:f 1∈B.map g.toLinearMap)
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
 obtain⟨i,hi⟩:=uit ((le_totalDegree hd).trans hp) hz
 rw[hi]
 exact h i
theorem ghS{S:Set (σ →₀ ℕ)}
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
  (hd:∀U:Submodule k (MvPolynomial σ k),U.FG→ gjw Ω (U.map f.toLinearMap))
  (hj:dim J≤1):
  dim I≤1∧ ∀U V,amg U→amg V→Realize f g U V→mixed I [U]≤mixed J [V]:=by
 have hi:dim I≤1:=by
  apply LE.le.trans _ hj
  apply dim_le
  intro n
  exact(hs.pow n).ugi hf hg ((ptD σ k).pow n) ((ptD τ Ω).pow n)
   (hd _ (Module.Finite.iff_fg.mp ((ptD σ k).pow n).2))
 refine⟨hi,?_⟩
 intro U V hu hv h
 apply degree_le hu hv hi hj
 intro i j
 have hA:=((ptD σ k).pow i).mul (hu.pow j)
 have hB:=((ptD τ Ω).pow i).mul (hv.pow j)
 exact((hs.pow i).mul (h.pow j)).ugi hf hg hA hB (hd _ (Module.Finite.iff_fg.mp hA.2))
end
end
end ahk.Height
end
/- IrisHeightFour -/
noncomputable section
namespace ahk.Height
set_option backward.isDefEq.respectTransparency false
open Module Submodule baw.baA abk.Geometry MvPolynomial
open dRo.dTh (dVZ bdH)
open bd8.dTf
open scoped Pointwise
local instance:Infinite dVZ:=
 Infinite.of_injective (algebraMap (Polynomial a6C.L) dVZ)
  (IsFractionRing.injective (Polynomial a6C.L) dVZ)
variable{I:Ideal bdH}{s:dTg}
def flat(s:dTg):=gfj s.1 s.2.1 s.2.2.1 s.2.2.2 0
instance (s:dTg):Finite (flat s):=by unfold flat;infer_instance
theorem uh1(hd:dim I≤1){d t u w:ℕ}(hd':1≤d)
  (ht:1≤t)(hu:1≤u)(hw:2≤w):
  (affineHilbertPolynomial (I.comap
   (monomialMap dVZ (gfj d t u w 1)))).coeff 1 =
  mixed I [restrictSupport dVZ (gfj d t u w 1)]:=by
 apply support_coeff hd (ggl ..)
 intro i
 fin_cases i<;>simp[gfj]<;>omega
theorem tQu(hd:dim I≤1)(hs:geX s):
  gfy I s=mixed I [restrictSupport dVZ (flat s)]:=by
 obtain⟨h2,h1⟩:=myv hs
 have ha:amg (restrictSupport dVZ (flat s)):=uiw (ggl ..)
 have hb:=uiw (k:=dVZ) (ggl 1 1 1 2 1)
 unfold flat at ha ⊢
 unfold gfy
 rw[uh1 hd (by omega) (by omega) (by omega) (by omega),
  uh1 hd (by omega) (by omega) (by omega) (by omega),←h2,←h1,two_smul,add_assoc,
  support_mul,support_mul,ptm (l:=[]) (by simp[hEW]) hd ha (ha.mul hb)]
 simp
theorem m6j:flat (1,0,0,0)={0,Finsupp.single 0 1}:=by
 ext m
 constructor
 · intro h
   have hh:m 3≤0∧m 2≤0∧m 1+m 2≤0∧m 1+2*m 2≤0∧m 0+m 1+m 2≤1:=h
   by_cases hx:m 0=0
   · exact .inl (by ext i;fin_cases i<;>simp<;>omega)
   · exact .inr (show m=Finsupp.single 0 1 by ext i;fin_cases i<;>simp<;>omega)
 · rintro (rfl|h)
   · exact ggl ..
   · rw[Set.mem_singleton_iff] at h
     rw[h]
     simp[flat,gfj]
end ahk.Height
end
/- IrisCurveGrowth -/
section
noncomputable section
open Submodule Module
namespace ahk.Height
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
theorem uh9(h:(1:L)∈A)(U:Submodule k L):U≤A*U:=by
 intro x hx
 simpa using mul_mem_mul h hx
theorem uh4(hf:A.FG)(h:(1:L)∈A)(hu:U.FG):
  finrank k U≤finrank k ↥(A*U):=by
 have:=Module.Finite.iff_fg.mpr (hf.mul hu)
 exact finrank_mono (uh9 h U)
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
  exact ih.trans (uh9 h.unit _)
theorem Cost.exact(h:Cost A d)(hf:A.FG)(ha:(1:L)∈A):
  ∃m≤d,Cost A m∧Charge A m:=by
 classical
 have h₀:Charge A 0:=
  ⟨⊥,fg_bot,fun _ _ hv=>by simpa using uh4 hf ha hv⟩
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
theorem uiu(hf:A.FG)(hu:U.FG)(hv:V.FG):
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
end ahk.Height
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
/- IrisPhysical -/
noncomputable section
namespace ahk.avW
set_option backward.isDefEq.respectTransparency false
section
open Module Submodule dRo.dTh
open geU (myV myW toPoly3Z_C toPoly3Z_X_lt)
open ghP.aae
open MvPolynomial (aeval aeval_X aeval_C monomial)
open ahk.Descent
variable{E:Type*} [Field E][Algebra gdz E]
variable(y:Fin 3→E)
def seed(E:Type*)[Field E][Algebra gdz E]:E:=
 algebraMap gdz E (algebraMap (Polynomial dVZ) gdz Polynomial.X)
def coords:Fin 4→E:= ![y 0,y 1,y 2,seed E]
def curve:Ideal bdH:=(RingHom.ker (aeval (R:=gdz) y)).comap toPoly3Z
theorem dIt:
  (curve y).map toPoly3Z=RingHom.ker (aeval (R:=gdz) y):=by
 letI:Algebra bdH Poly3Z:=toPoly3Z.toAlgebra
 letI:IsLocalization myW Poly3Z:=myV
 exact IsLocalization.map_under myW Poly3Z _
abbrev t7v:=Poly3Z ⧸ (curve y).map toPoly3Z
def inclusion:t7v y →ₐ[gdz] E:=
 Ideal.Quotient.liftₐ _ (aeval y) fun p hp=>RingHom.mem_ker.mp (by rwa[←dIt y])
@[simp] theorem inclusion_apply (p:Poly3Z):
  inclusion y (Ideal.Quotient.mk ((curve y).map toPoly3Z) p)=aeval y p:=rfl
theorem inclusion_injective:Function.Injective (inclusion y):=by
 apply(injective_iff_map_eq_zero _).mpr
 intro x
 obtain⟨p,rfl⟩:=Ideal.Quotient.mk_surjective x
 rw[inclusion_apply,Ideal.Quotient.eq_zero_iff_mem,dIt,RingHom.mem_ker]
 exact id
def image(S:Set (Fin 3 →₀ ℕ)):Submodule gdz E:=
 span gdz ((fun m=>aeval y (monomial m (1:gdz))) '' S)
theorem gd1{S:Set (Fin 3 →₀ ℕ)}(hs:∀p:Poly3Z,aeval y p∈image y S):
  gdA (curve y) S:=by
 apply Submodule.map_injective_of_injective (f:=(inclusion y).toLinearMap) (inclusion_injective y)
 rw[Submodule.map_top,Submodule.map_span,Set.image_image]
 change image y S=LinearMap.range (inclusion y).toLinearMap
 apply le_antisymm
 · apply span_le.mpr
   rintro _ ⟨m,_,rfl⟩
   exact⟨Ideal.Quotient.mk _ (monomial m (1:gdz)),rfl⟩
 · rintro _ ⟨x,rfl⟩
   obtain⟨p,rfl⟩:=Ideal.Quotient.mk_surjective x
   exact hs p
variable[Algebra dVZ E][IsScalarTower dVZ gdz E]
theorem eval(p:bdH):aeval y (toPoly3Z p)=aeval (coords y) p:=by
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
    change aeval y (MvPolynomial.C (algebraMap (Polynomial dVZ) gdz Polynomial.X))=seed E
    rw[aeval_C];rfl
theorem uiE{p:bdH}:p∈curve y↔aeval (coords y) p=0:=by
 rw[curve,Ideal.mem_comap,RingHom.mem_ker,eval]
theorem dom{i:Fin 4}(hi:Transcendental dVZ (coords y i))
  (p:Polynomial dVZ)(hp:p≠0):
  Polynomial.aeval (MvPolynomial.X i) p∉curve y:=by
 rw[uiE,←Polynomial.aeval_algHom_apply,aeval_X]
 exact fun h=>hp ((transcendental_iff.mp hi) _ h)
theorem uiU:Transcendental dVZ (seed E):=by
 rw[transcendental_iff]
 intro p hp
 rw[seed,uib] at hp
 exact(map_eq_zero_iff _ (IsFractionRing.injective (Polynomial dVZ) gdz)).mp
  ((map_eq_zero_iff _ (algebraMap gdz E).injective).mp hp)
theorem core{W:Submodule gdz E}(h0:Transcendental dVZ (y 0))
  (hf:W.FG)(hn:finrank gdz W<bb9)(hy:∀p:Poly3Z,aeval y p∈W):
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
 letI:Nontrivial (t7v y):=⟨0,1,fun e=>by
  have he:=congrArg (inclusion y) e
  rw[map_zero,map_one] at he
  exact zero_ne_one he⟩
 refine⟨?_,dom y uiU,dom y h0,hf',Module.finrank_pos,hn'⟩
 letI:=RingHom.ker_isPrime (aeval (R:=gdz) y)
 exact Ideal.comap_isPrime _ _
end
section
open Module Submodule dRo.dTh ghP.aae
/- IrisPhysicalReady -/
section
open MvPolynomial (aeval aeval_X aeval_C)
open ahk.Descent
variable{E Ω:Type*} [Field E][Field Ω]
variable[Algebra dVZ Ω][Algebra dVZ E][Algebra Ω E][IsScalarTower dVZ Ω E]
variable[Algebra gdz E][IsScalarTower dVZ gdz E]
variable{y:Fin 3→E}{S:Set (Fin 3 →₀ ℕ)}{n:ℕ}
structure dcu(Ω:Type*) [Field Ω] [Algebra dVZ Ω] [Algebra Ω E]
  [IsScalarTower dVZ Ω E](y:Fin 3→E)(S:Set (Fin 3 →₀ ℕ)):Prop where
 core:Core (curve y)
 gd1:gdA (curve y) S
 direct:∀V:Submodule dVZ bdH,V.FG →
  gjw Ω (V.map (aeval (coords y)).toLinearMap)
theorem uiD{F σ:Type*} [Field F][Algebra F E](A:Subalgebra F E)
  (y:σ→E)(hy:∀i,y i∈A)(p:MvPolynomial σ F):aeval y p∈A:=by
 induction p using MvPolynomial.induction_on with
 | C c=>rw[aeval_C];exact A.algebraMap_mem c
 | add _ _ h h'=>rw[map_add];exact A.add_mem h h'
 | mul_X _ i h=>rw[map_mul,aeval_X];exact A.mul_mem h (hy i)
theorem ready[Normal dVZ Ω]{B:Submodule dVZ E}{b:Fin n→E}{m:ℕ}
  (h0:Transcendental dVZ (y 0))(hn:n<bb9)
  (h1:(1:E)∈B)(hf:B.FG)(hy:∀i,y i∈B)(hi:∀x∈B,x∈image y S)
  (hb:LinearIndependent gdz b)(hm:∀i,b i∈B)
  (hs:Free Ω (seed E) B n)(hu:Tight Ω (seed E) (B^2) n)
  (hp:0< m)(hr:finrank dVZ ↥(B^3*seg dVZ (seed E) m)<2*(m*n)):
  dcu Ω y S:=by
 have ht:∀t,0<t→ gjw Ω (B^2*seg dVZ (seed E) t):=
  fun _ h _ hmem hzero=>small hs h1 hf hp hr h hmem hzero
 have hc:=forced ht hu (t7B (k:=dVZ) (D:=gdz)) rfl hb hm h1
 let A:=algebra h1 hm hc
 have hYA:∀i,y i∈A:=fun i=>hc _ (uis h1 (hy i))
 have hspan:span gdz (Set.range b)≤ image y S:=
  span_le.mpr fun _ ⟨i,hi'⟩=>hi' ▸ hi _ (hm i)
 have hrank:finrank gdz (span gdz (Set.range b))<bb9:=by
  rw[finrank_span_eq_card hb,Fintype.card_fin]
  exact hn
 refine⟨core y h0 (fg_span (Set.finite_range b)) hrank (uiD A y hYA),
  gd1 y (fun p=>hspan (uiD A y hYA p)),?_⟩
 intro V hv
 apply uhY (uic (k:=dVZ) (D:=gdz)) ht h1 hm hc (hv.map _)
 rintro _ ⟨p,_,rfl⟩
 apply uiD (A.restrictScalars dVZ) (coords y) _ p
 intro i
 fin_cases i
 · exact hYA 0
 · exact hYA 1
 · exact hYA 2
 · exact A.algebraMap_mem (algebraMap (Polynomial dVZ) gdz Polynomial.X)
theorem uiV(H:ℕ)(hn:0<n):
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
open ahk.Descent
variable{E Ω D ι:Type*} [Field E][Field Ω][Field D]
variable[Algebra dVZ Ω][Algebra dVZ E][Algebra Ω E][IsScalarTower dVZ Ω E]
variable[Algebra gdz E][IsScalarTower dVZ gdz E]
variable{y:Fin 3→E}{S:Set (Fin 3 →₀ ℕ)}{n H:ℕ}
variable{V A:Submodule dVZ bdH}{t:Finset ι}
def t7w(y:Fin 3→E)(V:Submodule dVZ bdH):=
 V.map (aeval (coords y)).toLinearMap
def aae(y:Fin 3→E)(V A:Submodule dVZ bdH)
  (H n:ℕ)(t:Finset ι)(g:ι→ bdH →ₐ[dVZ] dVZ):Prop:=
 ∀d, ∀u⊆t,3*H+d*n+1≤u.card→ ∀f∈V^3*A^d,
  (∀i∈u,g i f=0)→aeval (coords y) f=0
theorem uiN[Normal dVZ Ω]{b:Fin n→E}(h0:Transcendental dVZ (y 0))
  (hn:0<n)(hn':n<bb9)(hV:V.FG)(h1:(1:bdH)∈V)
  (hA:A.FG)(ha:(1:bdH)∈A)(hx:MvPolynomial.X 3∈A)
  (hy:∀i,y i∈t7w y V)(hi:∀x∈t7w y V,x∈image y S)
  (hb:LinearIndependent gdz b)(hm:∀i,b i∈t7w y V)
  (hs:Free Ω (seed E) (t7w y V) n)(hu:Tight Ω (seed E) ((t7w y V)^2) n)
  {g:ι→ bdH →ₐ[dVZ] dVZ}(hc:aae y V A H n t g):
  t.card≤6*H∨dcu Ω y S:=by
 by_cases hl:t.card≤6*H
 · exact .inl hl
 right
 let m:=3*H/n+1
 obtain⟨hle,hlt⟩:=uiV H hn
 have ht:3*H+(m-1)*n+1≤t.card:=Nat.succ_le_of_lt (hle.trans_lt (lt_of_not_ge hl))
 have hg:=uih (aeval (coords y)) g hV hA ha hx ht (hc (m-1))
 rw[MvPolynomial.aeval_X] at hg
 have h1':(1:E)∈t7w y V:=⟨1,h1,map_one (aeval (coords y))⟩
 exact ready h0 hn' h1' (hV.map _) hy hi hb hm hs hu (Nat.succ_pos _)
  (lt_of_le_of_lt hg hlt)
variable[Algebra Ω D][Algebra D E][IsScalarTower Ω D E]
variable[Algebra gdz D][IsScalarTower gdz D E]
theorem uiM[Normal dVZ Ω]{b:Fin n→E}(h0:Transcendental dVZ (y 0))
  (hn:0<n)(hn':n<bb9)(hV:V.FG)(h1:(1:bdH)∈V)
  (hA:A.FG)(ha:(1:bdH)∈A)(hx:MvPolynomial.X 3∈A)
  (hy:∀i,y i∈t7w y V)(hi:∀x∈t7w y V,x∈image y S)
  (hb:LinearIndependent D b)(hm:∀i,b i∈t7w y V)
  (hgen:∀x∈(t7w y V)^2,x∈span D (Set.range b))
  {d:D}(hs:algebraMap D E d=seed E)(hd:Transcendental Ω d)
  (dIw:Fractions Ω D (seed E))
  {g:ι→ bdH →ₐ[dVZ] dVZ}(hc:aae y V A H n t g):
  t.card≤6*H∨dcu Ω y S:=by
 have hfree:=t7A hd hb hm
 rw[hs] at hfree
 have hf:(t7w y V).FG:=hV.map _
 exact uiN h0 hn hn' hV h1 hA ha hx hy hi (hb.restrict_scalars' gdz) hm hfree
  (anE (hf.pow 2) dIw hgen) hc
end
end
end ahk.avW
end
/- IrisPhysicalHeight -/
noncomputable section
namespace ahk.avW
set_option backward.isDefEq.respectTransparency false
open Module Submodule baw.baA abk.Geometry ghP.aae
open dRo.dTh (dVZ bdH gdz)
open bd8.dTf (dTg geX gfy ggl)
open MvPolynomial (aeval restrictSupport)
open ahk.Height
variable{E Ω σ:Type*} [Field E][Field Ω][Finite σ][Infinite Ω]
variable[Algebra dVZ Ω][Algebra dVZ E][Algebra Ω E][IsScalarTower dVZ Ω E]
variable[Algebra gdz E][IsScalarTower dVZ gdz E]
variable{y:Fin 3→E}{S:Set (Fin 3 →₀ ℕ)}
variable{J:Ideal (MvPolynomial σ Ω)}{g:MvPolynomial σ Ω →ₐ[Ω] E}
local instance:Infinite dVZ:=
 Infinite.of_injective (algebraMap (Polynomial a6C.L) dVZ)
  (IsFractionRing.injective (Polynomial a6C.L) dVZ)
structure Chart(J:Ideal (MvPolynomial σ Ω)) (g:MvPolynomial σ Ω →ₐ[Ω] E)
  (y:Fin 3→E):Prop where
 acv:∀x,x∈J↔g x=0
 small:dim J≤1
 linear:∀i,coords y i∈(standard σ Ω).map g.toLinearMap
theorem Chart.standard(c:Chart J g y):
  Realize (aeval (coords y)) g (baw.baA.standard (Fin 4) dVZ)
   (baw.baA.standard σ Ω):=by
 apply uii
 · rw[map_one]
   exact⟨1,(ptD σ Ω).1,map_one g⟩
 · intro i
   rw[MvPolynomial.aeval_X]
   exact c.linear i
theorem dcu.transfer(h:dcu Ω y S)(c:Chart J g y):
  dim (curve y)≤1∧ ∀U V,amg U→amg V→Realize (aeval (coords y)) g U V →
   mixed (curve y) [U]≤mixed J [V]:=
 projection (fun _=>uiE y) c.acv c.standard h.direct c.small
theorem dcu.cap(h:dcu Ω y S)(c:Chart J g y){s:dTg}(hs:geX s)
  {V:Submodule Ω (MvPolynomial σ Ω)}(hv:amg V)
  (ht:Realize (aeval (coords y)) g (restrictSupport dVZ (flat s)) V):
  gfy (curve y) s≤mixed J [V]:=by
 obtain⟨hd,hm⟩:=h.transfer c
 rw[tQu hd hs]
 exact hm _ _ (uiw (ggl ..)) hv ht
theorem aIF{I:Ideal bdH}{H:ℕ}(h:gfy I (1,0,0,0)≤H):
  m6b I 0 H:=by
 intro D hC
 rw[aj0.ggV hC (by unfold geX;decide) (by decide)] at h
 unfold aj0.weight aj0.pole at h
 rw[←mzm.mz1 hC m6j]
 exact_mod_cast h
theorem dcu.pole(h:dcu Ω y S)(c:Chart J g y)
  {V:Submodule Ω (MvPolynomial σ Ω)}(hv:amg V)(ht:y 0∈V.map g.toLinearMap)
  {H:ℕ}(hle:mixed J [V]≤H):m6b (curve y) 0 H:=by
 apply aIF
 apply LE.le.trans _ hle
 apply h.cap c (by unfold geX;decide) hv
 apply ghS
 rw[m6j]
 rintro d (rfl|hd)
 · simp only[MvPolynomial.monomial_zero',map_one]
   exact⟨1,hv.1,map_one g⟩
 · rw[Set.mem_singleton_iff] at hd
   rw[hd,←MvPolynomial.X,MvPolynomial.aeval_X]
   exact ht
end ahk.avW
end
noncomputable section
namespace ahk.Height
set_option backward.isDefEq.respectTransparency false
/- IrisCurveProject -/
section
open Module Submodule baw baw.baA abk.Geometry ahk.Parameter
open MvPolynomial («X» C aeval aeval_X aeval_C)
open ahk.Descent
variable{k Ω E σ:Type} [Field k][Field Ω][Field E][Algebra Ω E]
theorem uiF(U:Submodule Ω E):gjw Ω U:=by
 intro g hg h
 apply(TensorProduct.lid Ω E).injective
 rw[map_zero]
 suffices (TensorProduct.lid Ω E) g=descend Ω Ω E g from this.trans h
 clear h hg
 induction g using TensorProduct.inductionOn with
 | tmul a b=>rw[TensorProduct.lid_tmul,uh3]
 | add x y hx hy=>rw[map_add,map_add,hx,hy]
theorem ui1{R:Type} [CommRing R][Algebra k R](x:R)(c:k):
  j4Q k (x-algebraMap k R c)=j4Q k x:=by
 have hc (t:R):algebraMap k R c∈j4Q k t:=by
  rw[Algebra.algebraMap_eq_smul_one]
  exact smul_mem _ c (m6V t).1
 apply le_antisymm
 · apply span_le.mpr
   rintro _ (rfl|hd)
   · exact(m6V x).1
   · rw[Set.mem_singleton_iff] at hd
     rw[hd]
     exact sub_mem (subset_span (by simp)) (hc _)
 · apply span_le.mpr
   rintro _ (rfl|hd)
   · exact(m6V _).1
   · rw[Set.mem_singleton_iff] at hd
     rw[hd]
     simpa[j4Q] using add_mem (subset_span (R:=k)
      (show x-algebraMap k R c∈({1,x-algebraMap k R c}: Set R) by simp)) (hc _)
variable[Infinite Ω][Algebra (ma3 Ω) E][IsScalarTower Ω (ma3 Ω) E]
variable{y:Fin 3→E}{v:Fin 4→E}
theorem bdR(w:Ω)(hv:v= ![y 0,y 1,y 2,src E w])
  (hd:dim (RingHom.ker (aeval (R:=Ω) v))≤1):
  mixed (RingHom.ker (aeval (R:=Ω) v)) [j4Q Ω («X» 3 : MvPolynomial (Fin 4) Ω)] =
   finrank (ma3 Ω) (aeval (R:=ma3 Ω) y).range:=by
 let D:=ma3 Ω
 let:Infinite D:=Infinite.of_injective _ (algebraMap Ω D).injective
 let G:=MvPolynomial (Fin 3) D
 let π:MvPolynomial (Fin 4) Ω →ₐ[Ω] G:=
  aeval ![«X» 0,«X» 1,«X» 2,algebraMap D G (parameter w)]
 let g:G →ₐ[D] E:=aeval y
 let J:=RingHom.ker g
 let z := fun _ : Fin 1 => («X» 3 - C w : MvPolynomial (Fin 4) Ω)
 have hz (i : Fin 1) : π (z i) = algebraMap D G (anV Ω (Fin 1) («X» i)) := by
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
 have hm:=tTS Ω (Fin 1)
 have hd':=uhB hm hz hπ hj (uhz Ω (Fin 1))
 rw[Fintype.card_fin] at hd'
 have h0:dim J=0:=by omega
 have h:=uhC hm hz hπ hj (l:=[]) (by simp[hEW])
  (by simpa only[List.length_append,uhq,Fintype.card_fin,List.length_nil]
    using hd) h0.le
 rw[List.append_nil,List.map_nil,uht,uiB h0] at h
 change mixed (J.comap π) [j4Q Ω ((«X» 3 : MvPolynomial (Fin 4) Ω)-algebraMap Ω _ w)] = _ at h
 rw[ui1] at h
 exact h.trans (congrArg Nat.cast (Ideal.quotientKerEquivRange g).toLinearEquiv.finrank_eq)
end
/- IrisPointCut -/
section
open Module baw baw.baA abk.Geometry MvPolynomial
variable{k σ ι:Type} [Field k][Infinite k][Finite σ]
variable{I:Ideal (MvPolynomial σ k)}
variable{A:Submodule k (MvPolynomial σ k)}{f:MvPolynomial σ k}
variable{u:Finset ι}{z:ι→σ→k}
theorem ska(hp:I.IsPrime)(hd:dim I≤1)(hA:amg A)
  (hf:f∉I)(ha:f∈A)(hi:Function.Injective z)
  (hu:∀i∈u, ∀a∈I,aeval (z i) a=0)(hz:∀i∈u,aeval (z i) f=0):
  (u.card:ℚ)≤mixed I [A]:=by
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
   exact gdM (by simpa[hEW] using hA) hd
 have hd':dim I=0+1:=by
  have:=hHz hp (ht i hi) (hp' i).ne_top
  omega
 obtain⟨S,hS⟩:=gds hp hf hd'
 have hs:u.image P⊆S.toFinset:=by
  intro Q h
  obtain⟨j,hj,rfl⟩:=Finset.mem_image.mp h
  apply List.mem_toFinset.mpr
  apply hS.full _ (hp' j) (ht j hj).le (hz j hj)
  have:=hHz hp (ht j hj) (hp' j).ne_top
  omega
 have hc:=(Finset.card_le_card hs).trans (List.toFinset_card_le S)
 rw[Finset.card_image_of_injective _ hi'] at hc
 have hm (s:List (Ideal (MvPolynomial σ k))) (hh:∀J∈s,1≤mixed J []):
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
   exact uiA h₁ h₂
 · exact hS.ptj [] A (by simp[hEW]) rfl hA ha
end
end ahk.Height
end
/- IrisPhysicalCut -/
noncomputable section
namespace ahk.avW
set_option backward.isDefEq.respectTransparency false
open Module Submodule baw.baA abk.Geometry ahk.Height ahk.Parameter
open dRo.dTh (dVZ bdH gdz)
open MvPolynomial (aeval)
variable{Ω E σ ι:Type} [Field Ω][Infinite Ω][Field E][Finite σ]
variable[Algebra dVZ Ω][Algebra dVZ E][Algebra Ω E][IsScalarTower dVZ Ω E]
variable[Algebra gdz E][IsScalarTower dVZ gdz E]
variable{J:Ideal (MvPolynomial σ Ω)}{g:MvPolynomial σ Ω →ₐ[Ω] E}
variable{y:Fin 3→E}{V:Submodule dVZ bdH}{B:Submodule Ω (MvPolynomial σ Ω)}
def extend(Ω:Type)[Field Ω][Algebra dVZ Ω]:
  bdH →ₐ[dVZ] MvPolynomial (Fin 4) Ω:=aeval MvPolynomial.X
omit [Infinite Ω] [Algebra gdz E] [IsScalarTower dVZ gdz E] in
theorem extend_apply(v:Fin 4→E)(f:bdH):
  aeval (R:=Ω) v (extend Ω f)=aeval v f:=by
 have hh:((aeval (R:=Ω) v).restrictScalars dVZ).comp (extend Ω)=aeval v:=by
  ext i
  unfold extend
  rw[AlgHom.comp_apply,MvPolynomial.aeval_X,MvPolynomial.aeval_X]
  exact MvPolynomial.aeval_X (R:=Ω) v i
 exact DFunLike.congr_fun hh f
omit [Infinite Ω] [Finite σ] [IsScalarTower dVZ gdz E] in
theorem uiP(h:Realize (aeval (coords y)) g V B):
  Realize (aeval (R:=Ω) (coords y)) g (fyZ Ω (extend Ω) V) B:=by
 let a:=aeval (R:=Ω) (coords y)
 have hh:fyZ Ω (extend Ω) V≤(B.map g.toLinearMap).comap a.toLinearMap:=by
  rw[fyZ,span_le]
  rintro _ ⟨f,hf,rfl⟩
  change aeval (R:=Ω) (coords y) (extend Ω f)∈B.map g.toLinearMap
  rw[extend_apply]
  exact h f hf
 exact fun _ hf=>hh hf
omit [IsScalarTower dVZ gdz E] in
theorem Chart.lFy(c:Chart J g y):
  let P:=RingHom.ker (aeval (R:=Ω) (coords y))
  dim P≤1∧ ∀U W,amg U→amg W →
   Realize (aeval (R:=Ω) (coords y)) g U W→mixed P [U]≤mixed J [W]:=by
 apply projection (fun _=>RingHom.mem_ker) c.acv _ (fun _ _=>uiF _) c.small
 apply uii
 · rw[map_one]
   exact⟨1,(ptD σ Ω).1,map_one g⟩
 · intro i
   rw[MvPolynomial.aeval_X]
   exact c.linear i
variable[Algebra (ma3 Ω) E][IsScalarTower Ω (ma3 Ω) E]
def afd(Ω:Type)[Field Ω][Algebra dVZ Ω](z:ι→Fin 4→dVZ)
  (i:ι):Fin 4→Ω:=algebraMap dVZ Ω ∘ z i
omit [Infinite Ω] in
theorem uiJ(z:ι→Fin 4→dVZ)(i:ι)(f:bdH):
  aeval (R:=Ω) (afd Ω z i) (extend Ω f) =
   algebraMap dVZ Ω (aeval (z i) f):=by
 rw[extend_apply]
 have hh:aeval (R:=dVZ) (afd Ω z i) =
   (Algebra.ofId dVZ Ω).comp (aeval (z i)):=by
  ext a
  rw[AlgHom.comp_apply,MvPolynomial.aeval_X,MvPolynomial.aeval_X]
  rfl
 exact DFunLike.congr_fun hh f
omit [Infinite Ω] in
theorem uiO{z:ι→Fin 4→dVZ}(hz:Function.Injective z):
  Function.Injective (afd Ω z):=by
 intro i j hij
 apply hz
 funext a
 exact(algebraMap dVZ Ω).injective (congrFun hij a)
omit [IsScalarTower dVZ gdz E] in
theorem Chart.hGE(c:Chart J g y){z:ι→Fin 4→dVZ}{t:Finset ι}
  {H n:ℕ}{w:Ω}(hw:seed E=src E w)
  (hz:Function.Injective z)
  (hP:∀i∈t, ∀f:MvPolynomial (Fin 4) Ω,aeval (coords y) f=0 →
   aeval (afd Ω z i) f=0)
  (hV:amg V)(hB:amg B)(hv:Realize (aeval (coords y)) g V B)
  (hH:mixed J [B]≤H)(hn:finrank (ma3 Ω) (aeval (R:=ma3 Ω) y).range=n):
  aae y V (j4Q dVZ (MvPolynomial.X 3)) H n t (fun i=>aeval (z i)):=by
 intro d u hu hc f hf hf'
 let a:=aeval (R:=Ω) (coords y)
 let P:=RingHom.ker a
 let W:=fyZ Ω (extend Ω) V
 let Zwin:=j4Q Ω (MvPolynomial.X 3:MvPolynomial (Fin 4) Ω)
 have hW:amg W:=hV.rSJ Ω _
 have hZ:amg Zwin:=m6V _
 obtain⟨hd,hm⟩:=c.lFy
 have hh:mixed P [W]≤H:=le_trans (hm _ _ hW hB (uiP hv)) hH
 have hs:mixed P [Zwin]=n:=by
  rw[←hn]
  apply bdR w _ hd
  unfold coords
  rw[hw]
 have hf₀:extend Ω f∈W^3*Zwin^d:=by
  have h:=fyF Ω (extend Ω) hf
  have he:fyZ Ω (extend Ω) (j4Q dVZ (MvPolynomial.X 3))=Zwin:=by
   rw[j4Q,ugQ,Set.image_insert_eq,Set.image_singleton,map_one]
   unfold extend
   rw[MvPolynomial.aeval_X]
   rfl
  rw[ugM,ugP,ugP,he] at h
  exact h
 by_contra hnz
 have hnz':extend Ω f∉P:=by
  change ¬ a (extend Ω f)=0
  rw[show a _=_ from extend_apply (Ω:=Ω) (coords y) f]
  exact hnz
 have hh':=ska (u:=u) (RingHom.ker_isPrime a) hd ((hW.pow 3).mul (hZ.pow d))
  hnz' hf₀ (uiO (Ω:=Ω) hz)
  (fun i hi _ h=>hP i (hu hi) _ h) (fun i hi=>by rw[uiJ,hf' i hi,map_zero])
 have hl:hEW ([]:List (Submodule Ω (MvPolynomial (Fin 4) Ω))):=by simp[hEW]
 rw[ptm hl hd (hW.pow 3) (hZ.pow d),hJv hl hd hW,hJv hl hd hZ,hs] at hh'
 have hu':(3:ℚ)*H+d*(n:ℚ)+1≤u.card:=by exact_mod_cast hc
 norm_num at hh'
 linarith
end ahk.avW
end
/- IrisPhysicalChart -/
noncomputable section
namespace ahk.avW
set_option backward.isDefEq.respectTransparency false
open Module Submodule baw.baA abk.Geometry ahk.Height
open dRo.dTh (dVZ bdH gdz)
open MvPolynomial (aeval)
variable{Ω E σ ι:Type} [Field Ω][Field E][Finite σ]
variable[Algebra dVZ Ω][Algebra dVZ E][Algebra Ω E][IsScalarTower dVZ Ω E]
variable[Algebra gdz E][IsScalarTower dVZ gdz E]
variable{J:Ideal (MvPolynomial σ Ω)}{g:MvPolynomial σ Ω →ₐ[Ω] E}
variable{y:Fin 3→E}{B:Submodule Ω (MvPolynomial σ Ω)}
variable{z:ι→Fin 4→dVZ}{t:Finset ι}
structure Data(J:Ideal (MvPolynomial σ Ω)) (g:MvPolynomial σ Ω →ₐ[Ω] E)
  (y:Fin 3→E)(z:ι→Fin 4→dVZ)(t:Finset ι)
  : Prop extends Chart J g y where
 injective:Function.Injective z
 afs:∀i∈t, ∀f:MvPolynomial (Fin 4) Ω,aeval (coords y) f=0 →
   aeval (afd Ω z i) f=0
omit [IsScalarTower dVZ gdz E] [Algebra dVZ E] [IsScalarTower dVZ Ω E] in
theorem Data.t9d(h:∀f,f∈J↔g f=0)(hd:dim J≤1)
  (v:Fin 4→MvPolynomial σ Ω)(hv:∀i,g (v i)=coords y i)
  (hl:∀i,v i∈standard σ Ω)(hz:Function.Injective z)
  (p:ι→σ→Ω)(hp:∀i∈t, ∀f∈J,aeval (p i) f=0)
  (hr:∀i∈t, ∀j,aeval (p i) (v j)=afd Ω z i j):Data J g y z t:=by
 have hh:g.comp (aeval v)=aeval (coords y):=by
  ext i
  rw[AlgHom.comp_apply,MvPolynomial.aeval_X,MvPolynomial.aeval_X,hv]
 refine⟨⟨h,hd,fun i=>⟨v i,hl i,hv i⟩⟩,hz,?_⟩
 intro i hi f hf
 have h':(aeval (R:=Ω) (p i)).comp (aeval v)=aeval (afd Ω z i):=by
  ext j
  rw[AlgHom.comp_apply,MvPolynomial.aeval_X,MvPolynomial.aeval_X,hr i hi]
 rw[←h',AlgHom.comp_apply]
 apply hp i hi
 rw[h,←AlgHom.comp_apply g,hh]
 exact hf
theorem Data.evaluation(h:Data J g y z t):
  ∀i∈t, ∀f∈curve y,MvPolynomial.eval (z i) f=0:=by
 intro i hi f hf
 have hh:=h.afs i hi (extend Ω f) (by rw[extend_apply];exact(uiE y).mp hf)
 rw[uiJ,map_eq_zero_iff _ (algebraMap dVZ Ω).injective] at hh
 exact hh
end ahk.avW
end
/- IrisGeoCharts -/
noncomputable section
namespace ahk.Geo
set_option backward.isDefEq.respectTransparency false
open Module baw.baA abk.Geometry ahk.avW ahk.Parameter
open MvPolynomial (aeval)
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ghP.Curve (ggT ggX)
open ghP.aae (m6A)
open dRo.dTh (gdz)
open a6J.a6M (σ)
variable{J:Ideal R}{E:Type} [Field E][Algebra Ω E]
variable{f:R →ₐ[Ω] E}{w:K}{G:a5j}{Γ:Finset K}
def jet(f:R →ₐ[Ω] E)(keep:ggT):Fin 3→E:=
 ![f (MvPolynomial.X 0),if keep.first then f (MvPolynomial.X 1) else 0,
  if keep.second then f (MvPolynomial.X 2) else 0]
def conjugate(f:R →ₐ[Ω] E)(w:K):=
 f (MvPolynomial.X 4)+algebraMap Ω E (label (σ w))
def pair(f:R →ₐ[Ω] E)(w:K):Fin 3→E:=
 ![f (MvPolynomial.X 0),conjugate f w,0]
theorem m6e(hf:∀x,x∈J↔f x=0)(ht:gdy J 4)(w:K):
  Transcendental Ω (conjugate f w):=by
 intro ha
 have hx:=ha.sub (isAlgebraic_algebraMap (A:=E) (label (σ w)))
 apply gdC hf ht
 simpa only[conjugate,add_sub_cancel_right] using hx
variable[Algebra (Generic 1) E][IsScalarTower Ω (Generic 1) E]
theorem Fibre.shift(hf:Fibre J f)(w:K):
  f (MvPolynomial.X 3+MvPolynomial.C (label w))=src E (label w):=by
 rw[map_add,hf.seed,src_eq]
 exact congrArg (_ + ·) (f.commutes _)
variable[Algebra gdz E]
theorem Fibre.m6o(hf:Fibre J f)(hd:dim J≤1)(hz:On G w J Γ)
  (hs:avW.seed E=src E (label w))(keep:ggT):
  Data J f (jet f keep) (ggX keep G) Γ:=by
 apply Data.t9d hf.acv hd (lTu keep w) _ (t9b w keep)
  (t9a G keep) (point G w) hz (fun z _=>t89 G w z keep)
 intro i
 fin_cases i
 · rfl
 · by_cases h:keep.first=true<;>simp[lTu,avW.coords,jet,h]
 · by_cases h:keep.second=true<;>simp[lTu,avW.coords,jet,h]
 · exact(hf.shift w).trans hs.symm
theorem Fibre.m6B(hf:Fibre J f)(hd:dim J≤1)(hz:On G w J Γ)
  (hs:avW.seed E=src E (label w)):
  Data J f (pair f w) (m6A G) Γ:=by
 apply Data.t9d hf.acv hd (uhS w) _ (uhV w)
  (uhU G) (point G w) hz (fun z _=>uhT G w z)
 intro i
 fin_cases i
 · rfl
 · change f (MvPolynomial.X 4+MvPolynomial.C (label (σ w)))=conjugate f w
   rw[map_add,conjugate]
   exact congrArg (_ + ·) (f.commutes _)
 · exact map_zero f
 · exact(hf.shift w).trans hs.symm
end ahk.Geo
end
/- IrisPhysicalProject -/
noncomputable section
namespace ahk.avW
set_option backward.isDefEq.respectTransparency false
open Module Submodule baw.baA abk.Geometry ahk.Height ahk.Parameter
open dRo.dTh (dVZ bdH gdz bb9)
open MvPolynomial (aeval)
variable{Ω E σ ι D:Type} [Field Ω][Infinite Ω][Field E][Finite σ][Field D]
variable[Algebra dVZ Ω][Algebra dVZ E][Algebra Ω E][IsScalarTower dVZ Ω E]
variable[Algebra gdz E][IsScalarTower dVZ gdz E]
variable{J:Ideal (MvPolynomial σ Ω)}{g:MvPolynomial σ Ω →ₐ[Ω] E}
variable{y:Fin 3→E}{V:Submodule dVZ bdH}{B:Submodule Ω (MvPolynomial σ Ω)}
variable{S:Set (Fin 3 →₀ ℕ)}
theorem uiT(D:Type)[Field D][Algebra D E][Algebra gdz D][IsScalarTower gdz D E]
  (y:Fin 3→E)(V:Submodule dVZ bdH):
  ∀x∈t7w y V,x∈(aeval (R:=D) y).range:=by
 let A:=(aeval (R:=D) y).range
 let A':=(A.restrictScalars gdz).restrictScalars dVZ
 have hc (i:Fin 4):coords y i∈A':=by
  fin_cases i
  · exact⟨MvPolynomial.X 0,MvPolynomial.aeval_X y 0⟩
  · exact⟨MvPolynomial.X 1,MvPolynomial.aeval_X y 1⟩
  · exact⟨MvPolynomial.X 2,MvPolynomial.aeval_X y 2⟩
  · exact(A.restrictScalars gdz).algebraMap_mem (algebraMap (Polynomial dVZ) gdz Polynomial.X)
 rintro _ ⟨f,_,rfl⟩
 exact uiD A' _ hc f
variable[Algebra (ma3 Ω) E][IsScalarTower Ω (ma3 Ω) E]
variable[Algebra gdz (ma3 Ω)][IsScalarTower gdz (ma3 Ω) E][Module.Finite (ma3 Ω) E]
theorem Chart.dichotomy [Normal dVZ Ω] (c : Chart J g y)
    {z : ι → Fin 4 → dVZ} {t : Finset ι} {H : ℕ} {w : Ω} (hw : seed E = src E w)
    (hz : Function.Injective z)
    (hP : ∀ i ∈ t, ∀ f : MvPolynomial (Fin 4) Ω, aeval (coords y) f = 0 →
      aeval (afd Ω z i) f = 0)
    (hV : amg V) (hB : amg B) (hv : Realize (aeval (coords y)) g V B)
    (hH : mixed J [B] ≤ H) (hn : finrank (ma3 Ω) E < bb9)
    (h0 : Transcendental dVZ (y 0))
    (hy : ∀ i, y i ∈ t7w y V) (hi : ∀ x ∈ t7w y V, x ∈ image y S)
    (hspan : ∀ p, aeval (R:=ma3 Ω) y p ∈ span (ma3 Ω) (t7w y V : Set E)) :
    t.card ≤ 6*H ∨ dcu Ω y S := by
  let D := ma3 Ω
  let A := (aeval (R:=D) y).range
  let U := span D (t7w y V : Set E)
  have ha : U = A.toSubmodule := by
    apply le_antisymm
    · exact span_le.mpr (fun _ hx => uiT D y V _ hx)
    · rintro _ ⟨p,rfl⟩
      exact hspan p
  have hdim : finrank D A = finrank D U := by rw [ha,Subalgebra.finrank_toSubmodule]
  obtain ⟨b,hb,hs,hl⟩ := exists_fun_fin_finrank_span_eq D (t7w y V : Set E)
  have hp : 0 < finrank D U := by rw [← hdim]; exact finrank_pos
  have hn' : finrank D U < bb9 := (Submodule.finrank_le _).trans_lt hn
  have hg : ∀ x ∈ (t7w y V)^2, x ∈ span D (Set.range b) := by
    intro x hx
    rw [hs]
    change x ∈ U
    rw [ha]
    rw [sq] at hx
    exact Submodule.mul_induction_on hx
      (fun _ h _ h' => A.mul_mem (uiT D y V _ h) (uiT D y V _ h'))
      (fun _ _ h h' => A.add_mem h h')
  have hf := kuE (E:=E) w
  rw [← hw] at hf
  have hZ := m6V (K:=dVZ) (MvPolynomial.X 3 : bdH)
  exact uiM (D:=D) (Ω:=Ω) h0 hp hn' (Module.Finite.iff_fg.mp hV.2) hV.1
    (Module.Finite.iff_fg.mp hZ.2) hZ.1 (subset_span (by simp)) hy hi hl hb hg
    hw.symm (trans w) hf (c.hGE hw hz hP hV hB hv hH hdim)
end ahk.avW
end
/- IrisPhysicalSupport -/
noncomputable section
namespace ahk.avW
set_option backward.isDefEq.respectTransparency false
open Module Submodule baw.baA abk.Geometry ahk.Height
open dRo.dTh (dVZ bdH gdz)
open geU (bcS my3 toPoly3Z_monomial_embed3)
open bd8.dTf (dTg gfj gfk)
open ghP.aae (Slice Rectangle)
open MvPolynomial (aeval monomial restrictSupport)
def aEe(S:Set (Fin 3 →₀ ℕ)):Submodule dVZ bdH:=
 restrictSupport dVZ (bcS '' S)
def value{E:Type} [Field E](y:Fin 3→E)(m:Fin 3 →₀ ℕ):=
 y 0^m 0*y 1^m 1*y 2^m 2
def space{E:Type} [Field E](D:Type)[Field D][Algebra D E]
  (y:Fin 3→E)(S:Set (Fin 3 →₀ ℕ)):Submodule D E:=span D (value y '' S)
variable{E D:Type} [Field E][Field D][Algebra D E]
variable{S:Set (Fin 3 →₀ ℕ)}{y:Fin 3→E}
theorem t7x(D:Type)[Field D][Algebra D E](y:Fin 3→E)(m:Fin 3 →₀ ℕ):
  aeval y (monomial m (1:D))=value y m:=by
 rw[MvPolynomial.monomial_eq,map_one,one_mul,Finsupp.prod_fintype _ _ (fun _=>pow_zero _),
  Fin.prod_univ_three,map_mul,map_mul,map_pow,map_pow,map_pow]
 simp[value]
theorem t7G(h₀:0∈S)(h:S.Finite):amg (aEe S):=by
 let:Finite (bcS '' S):=(h.image _).to_subtype
 exact uiw ⟨0,h₀,by simp[bcS]⟩
theorem ghU(s:dTg):bcS '' Slice s=flat s:=by
 ext m
 constructor
 · rintro ⟨a,ha,rfl⟩
   simp[flat,gfj,bcS]
   simpa[ghP.aae.Slice,gfk] using ha
 · intro hm
   obtain⟨h₀,h₁,h₂,h₃,h₄⟩:=hm
   refine⟨my3 m,?_,?_⟩
   · simpa[ghP.aae.Slice,gfk,my3] using And.intro h₁ (And.intro h₂ (And.intro h₃ h₄))
   · ext i
     fin_cases i<;>simp[bcS,my3]<;>omega
variable[Algebra dVZ E][Algebra gdz E][IsScalarTower dVZ gdz E]
theorem ghV(y:Fin 3→E)(m:Fin 3 →₀ ℕ):
  aeval (coords y) (monomial (bcS m) (1:dVZ))=value y m:=by
 rw[←eval,toPoly3Z_monomial_embed3,t7x]
theorem t7D(y:Fin 3→E)(S:Set (Fin 3 →₀ ℕ)):
  t7w y (aEe S)=space dVZ y S:=by
 rw[t7w,aEe,MvPolynomial.restrictSupport_eq_span,Submodule.map_span,
  Set.image_image,Set.image_image,space]
 simp only[AlgHom.toLinearMap_apply,ghV]
theorem image_eq(y:Fin 3→E)(S:Set (Fin 3 →₀ ℕ)):
  image y S=space gdz y S:=by simp only[image,t7x,space]
theorem uiR(y:Fin 3→E)(S:Set (Fin 3 →₀ ℕ)):
  ∀x∈t7w y (aEe S),x∈image y S:=by
 rw[t7D,image_eq]
 exact fun _ hx=>(span_le_restrictScalars (R:=dVZ) (S:=gdz) _) hx
theorem uiQ(h:∀i,y i=0∨Finsupp.single i 1∈S):
  ∀i,y i∈t7w y (aEe S):=by
 intro i
 rcases h i with he|hi
 · rw[he];exact zero_mem _
 · rw[t7D]
   apply subset_span
   exact⟨_,hi,by fin_cases i<;>simp[value]⟩
variable[Algebra gdz D][IsScalarTower gdz D E]
theorem uiS(h:∀p,aeval (R:=D) y p∈space D y S):
  ∀p,aeval (R:=D) y p∈span D (t7w y (aEe S):Set E):=by
 rw[t7D,space]
 let:Algebra dVZ D:=((algebraMap gdz D).comp (algebraMap dVZ gdz)).toAlgebra
 let:IsScalarTower dVZ D E:=IsScalarTower.of_algebraMap_eq fun x=>by
  rw[IsScalarTower.algebraMap_apply dVZ gdz E,IsScalarTower.algebraMap_apply gdz D E]
  rfl
 rw[span_span_of_tower]
 exact h
end ahk.avW
end
section
/- IrisPhysicalSwap -/
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.avW
open Module Submodule dRo.dTh ghP.aae
open MvPolynomial (aeval monomial rename renameEquiv)
open ahk.Descent
variable{E Ω σ:Type*} [Field E][Field Ω][Finite σ][Infinite Ω]
variable[Algebra dVZ Ω][Algebra dVZ E][Algebra Ω E][IsScalarTower dVZ Ω E]
variable[Algebra gdz E][IsScalarTower dVZ gdz E]
variable{S:Set (Fin 3 →₀ ℕ)}
variable{J:Ideal (MvPolynomial σ Ω)}{g:MvPolynomial σ Ω →ₐ[Ω] E}
variable(y:Fin 3→E)
def s3:Equiv.Perm (Fin 3):=Equiv.swap 0 1
def s4:Equiv.Perm (Fin 4):=Equiv.swap 0 1
def flipped:Fin 3→E:=y ∘ s3
theorem uiL:coords (flipped y)=coords y ∘ s4:=by
 funext i
 fin_cases i<;>rfl
def exchange:Poly3Z ≃ₐ[gdz] Poly3Z:=renameEquiv gdz s3
theorem uiI:
  (curve (flipped y)).map toPoly3Z =
   ((curve y).map toPoly3Z).map (exchange:Poly3Z →+* Poly3Z):=by
 rw[dIt,dIt]
 refine Eq.trans ?_ (Ideal.map_comap_of_equiv (I:=RingHom.ker (aeval (R:=gdz) y))
  exchange.toRingEquiv).symm
 ext p
 rw[Ideal.mem_comap,RingHom.mem_ker,RingHom.mem_ker]
 change aeval (flipped y) p=0↔aeval y (rename s3.symm p)=0
 rw[MvPolynomial.aeval_rename]
 rfl
def m6N:t7v y ≃ₐ[gdz] t7v (flipped y):=
 Ideal.quotientEquivAlg _ _ exchange (uiI y)
theorem m6O(p:Poly3Z):
  m6N y (Ideal.Quotient.mk _ p) =
  Ideal.Quotient.mk _ (rename s3 p):=rfl
theorem uiY:gdA (curve y) Set.univ:=by
 apply gd1
 intro p
 rw[MvPolynomial.as_sum p,map_sum]
 apply sum_mem
 intro d hd
 have he:monomial d (p.coeff d)=p.coeff d•(monomial d (1:gdz)):=
  by simp[MvPolynomial.smul_monomial]
 rw[he,map_smul]
 exact smul_mem _ _ (subset_span ⟨d,Set.mem_univ _,rfl⟩)
variable{y}
theorem uiK(hc:Core (curve y))(ht:Transcendental dVZ (y 1)):
  Core (curve (flipped y)):=by
 letI:=hc.myK
 let e:=m6N y
 have he:=e.toLinearEquiv.finrank_eq
 have hf:Module.Finite gdz (t7v (flipped y)):=
  Module.Finite.of_surjective e.toLinearMap e.surjective
 have hp:1≤finrank gdz (t7v (flipped y)):=hc.deg_pos.trans_eq he
 have hn:finrank gdz (t7v (flipped y))<bb9:=he.symm.trans_lt hc.myH
 refine⟨?_,dom _ uiU,dom _ ht,hf,hp,hn⟩
 letI:=RingHom.ker_isPrime (aeval (R:=gdz) (flipped y))
 exact Ideal.comap_isPrime _ _
theorem dcu.flip(h:dcu Ω y S)(ht:Transcendental dVZ (y 1)):
  dcu Ω (flipped y) Set.univ:=by
 refine⟨uiK h.core ht,uiY _,?_⟩
 intro V hv
 apply gjw.mono (h.direct _ (hv.map (rename s4).toLinearMap))
 rintro _ ⟨p,hp,rfl⟩
 refine⟨_,⟨p,hp,rfl⟩,?_⟩
 change aeval (coords y) (rename s4 p)=aeval (coords (flipped y)) p
 rw[MvPolynomial.aeval_rename,uiL]
theorem Chart.flip(h:Chart J g y):Chart J g (flipped y):=
 ⟨h.acv,h.small,fun i=>by rw[uiL];exact h.linear (s4 i)⟩
end ahk.avW
end
end
/- IrisPhysicalPlaces -/
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.avW
open Module Submodule dRo.dTh ghP.aae
open a6C (L)
open ge2 ge3 ge0 gfs mzm
open geU (gft toPoly3Z_X_lt)
variable{C:Ideal bdH}{a d:ℕ}
abbrev uiC(hC:Witness C a):=ge4 L (ge1 C hC)
def underlying(hC:Witness C a):uiC hC ≃+* (Poly3Z ⧸ C.map toPoly3Z):=
 (toFX L (ge1 C hC)).symm.trans (ge1.ringEquivQuot C hC)
theorem uiZ(hC:Witness C a)(r:dVZ):
  underlying hC (algebraMap (RatFunc L) (uiC hC) (gft r)) =
   algebraMap gdz (Poly3Z ⧸ C.map toPoly3Z) (algebraMap dVZ gdz r):=by
 rw[←mzv]
 change ge1.ringEquivQuot C hC (ge1.gfI C hC (MvPolynomial.C r))=_
 rw[ge1.mzA]
 rfl
theorem ui0(hC:Witness C a)(i:Fin 3):
  underlying hC (gfC hC (MvPolynomial.X i.castSucc)) =
   Ideal.Quotient.mk _ (MvPolynomial.X i):=by
 change Ideal.Quotient.mk _ (toPoly3Z (MvPolynomial.X i.castSucc))=_
 rw[toPoly3Z_X_lt]
variable{E:Type*} [Field E][Algebra gdz E][Algebra dVZ E]
variable[IsScalarTower dVZ gdz E]{y:Fin 3→E}
variable(hc:Witness (curve y) a)(hd:Witness (curve (flipped y)) d)
def uiG:uiC hc ≃ₐ[RatFunc L] uiC hd where
 __:=((underlying hc).trans (m6N y).toRingEquiv).trans (underlying hd).symm
 commutes' r:=by
  obtain⟨u,rfl⟩:=gft.surjective r
  apply(underlying hd).injective
  change underlying hd ((underlying hd).symm (m6N y (underlying hc (algebraMap (RatFunc L) (uiC hc) (gft u)))))=_
  rw[RingEquiv.apply_symm_apply,uiZ,uiZ,AlgEquiv.commutes]
theorem uiH:
  uiG hc hd (gfC hc (MvPolynomial.X 1))=gfC hd (MvPolynomial.X 0):=by
 apply(underlying hd).injective
 change underlying hd ((underlying hd).symm (m6N y
  (underlying hc (gfC hc (MvPolynomial.X (Fin.castSucc 1)))))) =
   underlying hd (gfC hd (MvPolynomial.X (Fin.castSucc 0)))
 rw[RingEquiv.apply_symm_apply,ui0,ui0,m6O,
  MvPolynomial.rename_X]
 rfl
end ahk.avW
end
end
end
/- IrisPhysicalPole -/
noncomputable section
namespace ahk.avW
set_option backward.isDefEq.respectTransparency false
section
open Module Submodule dRo.dTh ghP.aae
open a6C (L)
open ge2 ge3 ge0 gfs mzm
variable{C:Ideal bdH}{a d:ℕ}
def simple(hc:Witness C a)(i:Fin 4):=
 mzY hc ({0,Finsupp.single i 1}:Set (Fin 4 →₀ ℕ))
theorem uiW(hc:Witness C a)(i:Fin 4)(v:Place (RatFunc L) (uiC hc)):
  simple hc i v =
   ((max 0 (-Place.ord (RatFunc L) (uiC hc) v (gfC hc (MvPolynomial.X i)))).toNat:ℤ):=by
 classical
 let S:=({0,Finsupp.single i 1}:Set (Fin 4 →₀ ℕ))
 have hs:S.toFinite.toFinset={0,Finsupp.single i 1}:=by ext;simp[S]
 have ho:Place.ord (RatFunc L) (uiC hc) v 1=0:=by simp[Place.ord]
 unfold simple
 rw[mz0,hs,Finset.sup_insert,Finset.sup_singleton]
 simp[MvPolynomial.monomial_zero',MvPolynomial.X,ho]
variable{E:Type*} [Field E][Algebra gdz E][Algebra dVZ E]
variable[IsScalarTower dVZ gdz E]{y:Fin 3→E}
theorem uiX(hc:Witness (curve y) a)(hd:Witness (curve (flipped y)) d):
  Divisor.deg (RatFunc L) (uiC hd) (simple hd 0) =
  Divisor.deg (RatFunc L) (uiC hc) (simple hc 1):=by
 obtain⟨e,_,ho,he⟩:=lyd (uiG hc hd)
 have hv (P:Place (RatFunc L) (uiC hc)):simple hd 0 (e P)=simple hc 1 P:=by
  rw[uiW,uiW,←uiH hc hd,ho]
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
variable[Algebra dVZ Ω][Algebra Ω E][IsScalarTower dVZ Ω E]
variable{S:Set (Fin 3 →₀ ℕ)}
variable{J:Ideal (MvPolynomial σ Ω)}{g:MvPolynomial σ Ω →ₐ[Ω] E}
open baw.baA
theorem dcu.fuB(h:dcu Ω y S)(c:Chart J g y)
  (ht:Transcendental dVZ (y 1))
  {V:Submodule Ω (MvPolynomial σ Ω)}(hv:amg V)(hx:y 1∈V.map g.toLinearMap)
  {H:ℕ}(hle:mixed J [V]≤H):m6b (curve y) 1 H:=by
 have h':=h.flip ht
 obtain⟨d,hd⟩:=h'.core.witness
 have hp:=h'.pole c.flip hv hx hle d hd
 intro a hc
 exact(uiX hc hd).symm.trans_le hp
end
section
open Module Submodule baw.baA abk.Geometry ahk.Height ahk.Parameter
open dRo.dTh (dVZ bdH gdz bb9)
open bd8.dTf (dTg geX gfk ghQ ghX)
open bd8.dTh (dTi ge9)
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ghP.Curve (ggT Admissible ggX)
open ghP.aae (Rectangle m6A)
open MvPolynomial (aeval)
variable{Ω E σ:Type} [Field Ω][Infinite Ω][Field E][Finite σ]
variable[Algebra dVZ Ω][Algebra dVZ E][Algebra Ω E][IsScalarTower dVZ Ω E]
variable[Algebra gdz E][IsScalarTower dVZ gdz E][Normal dVZ Ω]
variable{J:Ideal (MvPolynomial σ Ω)}{g:MvPolynomial σ Ω →ₐ[Ω] E}
variable{y:Fin 3→E}{W:Submodule Ω (MvPolynomial σ Ω)}
variable{S:Set (Fin 3 →₀ ℕ)}
variable[Algebra (ma3 Ω) E][IsScalarTower Ω (ma3 Ω) E]
variable[Algebra gdz (ma3 Ω)][IsScalarTower gdz (ma3 Ω) E][Module.Finite (ma3 Ω) E]
variable{r:I→K}{G F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
/- IrisPhysicalPrice -/
section
theorem Data.alternative{z:K→Fin 4→dVZ}(c:Data J g y z Γ)
  {v:Ω}(hv:seed E=src E v)(hn:finrank (ma3 Ω) E<bb9)
  (h0:Transcendental dVZ (y 0))
  (hS:0∈S)(hf:S.Finite)(hy:∀i,y i=0∨Finsupp.single i 1∈S)
  (hW:amg W)(hw:∀m∈S,value y m∈W.map g.toLinearMap)
  (hspan:∀p,aeval (R:=ma3 Ω) y p∈space (ma3 Ω) y S):
  (Γ.card:ℚ)≤6*mixed J [W]∨dcu Ω y S:=by
 have he:Realize (aeval (coords y)) g (aEe S) W:=by
  apply ghS
  rintro _ ⟨m,hm,rfl⟩
  rw[ghV]
  exact hw _ hm
 have hh:mixed J [W]=((symbol J [W]).toNat:ℚ):=by
  have hh:=sxw (l:=[W]) (I:=J) (by simpa[hEW] using hW) c.small
  unfold mixed
  rw[←Int.cast_natCast,Int.toNat_of_nonneg hh]
 rcases c.toChart.dichotomy hv c.injective c.afs (t7G hS hf) hW he hh.le hn h0
  (uiQ hy) (uiR y S) (uiS hspan) with hl|hr
 · left;rw[hh];exact_mod_cast hl
 · exact .inr hr
theorem Data.jet{keep:ggT}{s:dTg}(c:Data J g y (ggX keep G) Γ)
  (h:ghP.Input r G t B V F a w)(hΓ:Γ⊆t)
  {v:Ω}(hv:seed E=src E v)(hn:finrank (ma3 Ω) E<bb9)
  (h0:Transcendental dVZ (y 0))
  (hk:Admissible keep s)(hch:geX s)(hp:1≤ s.1)
  (heps:1000*dTi 178363 (131071+(B.natDegree-a)) s<129*bb9)
  (hy:∀i,y i=0∨Finsupp.single i 1∈ghP.aae.Slice s)
  (hW:amg W)(hw:∀m∈ghP.aae.Slice s,value y m∈W.map g.toLinearMap)
  (hspan:∀p,aeval (R:=ma3 Ω) y p∈space (ma3 Ω) y (ghP.aae.Slice s)):
  (10000:ℚ)*Γ.card≤(ge9 178363 (131071+(B.natDegree-a)) s:ℚ)*mixed J [W]:=by
 rcases c.alternative hv hn h0 (ghX ..) (ghQ ..) hy hW hw hspan
  with hl|hr
 · have hmin:(89000:ℚ)≤ge9 178363 (131071+(B.natDegree-a)) s:=by
    exact_mod_cast (le_max_left _ _:89000≤ge9 178363 (131071+(B.natDegree-a)) s)
   have hh:=gdM (l:=[W]) (I:=J) (by simpa[hEW] using hW) c.small
   linarith only[hl,hh,mul_le_mul_of_nonneg_right hmin hh]
 · have he:=h.spanning hΓ keep hk hch hp heps hr.core hr.gd1 c.evaluation
   push_cast at he
   refine he.trans (mul_le_mul_of_nonneg_left (hr.cap c.toChart hch hW ?_) (Nat.cast_nonneg _))
   apply ghS
   rw[←ghU]
   rintro _ ⟨m,hm,rfl⟩
   rw[ghV]
   exact hw _ hm
end
/- IrisPhysicalRect -/
section
open baw (sv7)
theorem m6D(d a:ℕ):(Rectangle d a).Finite:=by
 apply(ghQ (d+a) a 0 a).subset
 rintro m ⟨h₀,h₁,h₂⟩
 exact⟨by omega,by omega,by omega,by omega⟩
theorem m6v(hW:amg W)(hd:dim J≤1):∃H:ℕ,mixed J [W]=H:=by
 have hh:=sxw (l:=[W]) (I:=J) (by simpa[hEW] using hW) hd
 refine⟨(symbol J [W]).toNat,?_⟩
 unfold mixed
 rw[←Int.cast_natCast,Int.toNat_of_nonneg hh]
theorem m6F(d₁ b:ℕ){U T:Submodule Ω (MvPolynomial σ Ω)}
  (hd:dim J≤1)
  (hU:amg U)(hu:y 0∈U.map g.toLinearMap)(hT:amg T)(ht:y 1∈T.map g.toLinearMap):
  ∃M,amg M∧mixed J [M]=d₁*mixed J [U]+b*mixed J [T] ∧
   ∀m∈Rectangle d₁ b,value y m∈M.map g.toLinearMap:=by
 let M:=U^d₁*T^b
 have hm:amg M:=(hU.pow d₁).mul (hT.pow b)
 have hw (m:Fin 3 →₀ ℕ) (h:m∈Rectangle d₁ b):value y m∈M.map g.toLinearMap:=by
  obtain⟨d,e,f⟩:=h
  rw[value,f,pow_zero,mul_one]
  unfold M
  rw[Submodule.map_mul,Submodule.map_pow,Submodule.map_pow]
  have hu':(1:E)∈U.map g.toLinearMap:=⟨1,hU.1,map_one g⟩
  have ht':(1:E)∈T.map g.toLinearMap:=⟨1,hT.1,map_one g⟩
  exact mul_mem_mul (sv7 hu' d (Submodule.pow_mem_pow _ hu _))
   (sv7 ht' e (Submodule.pow_mem_pow _ ht _))
 refine⟨M,hm,?_,hw⟩
 have hh:hEW ([]:List (Submodule Ω (MvPolynomial σ Ω))):=by simp[hEW]
 unfold M
 rw[ptm hh hd (hU.pow d₁) (hT.pow b),hJv hh hd hU,
  hJv hh hd hT]
theorem Data.rectangle{U T:Submodule Ω (MvPolynomial σ Ω)}{b:ℕ}
  (c:Data J g y (m6A G) Γ)(h:ghP.Input r G t B V F a w)(hΓ:Γ⊆t)
  {v:Ω}(hv:seed E=src E v)(hn:finrank (ma3 Ω) E<bb9)(hb:1≤b)
  (h0:Transcendental dVZ (y 0))(h1:Transcendental dVZ (y 1))(h2:y 2=0)
  (hU:amg U)(hu:y 0∈U.map g.toLinearMap)(hT:amg T)(ht:y 1∈T.map g.toLinearMap)
  (hspan:∀p,aeval (R:=ma3 Ω) y p∈space (ma3 Ω) y (Rectangle 1000 b)):
  (10000:ℚ)*Γ.card≤89000*(1000*mixed J [U]+b*mixed J [T]):=by
 obtain⟨M,hm,he,hw⟩:=m6F 1000 b c.small hU hu hT ht
 have hy (i:Fin 3):y i=0∨Finsupp.single i 1∈Rectangle 1000 b:=by
  fin_cases i
  · exact .inr (by simp[Rectangle])
  · exact .inr (by simp[Rectangle,hb])
  · exact .inl h2
 rcases c.alternative hv hn h0 (by simp[Rectangle]) (m6D 1000 b) hy hm hw hspan
  with hl|hr
 · rw[he] at hl
   norm_num at hl
   linarith only[hl,Nat.cast_nonneg (α:=ℚ) Γ.card]
 · obtain⟨H,hH⟩:=m6v hU c.small
   obtain⟨n,hn⟩:=m6v hT c.small
   rw[hH,hn]
   exact_mod_cast h.rectangle hΓ hr.core hr.gd1 (hr.pole c.toChart hU hu hH.le)
    (hr.fuB c.toChart h1 hT ht hn.le) c.evaluation
end
end
end ahk.avW
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
/- IrisCurveCost -/
noncomputable section
namespace ahk.Height
set_option backward.isDefEq.respectTransparency false
open Module Submodule
variable{k L:Type*} [Field k][Field L][Algebra k L]
variable{A B U V W:Submodule k L}{d:ℕ}
def ui2(A:Submodule k L)(d:ℕ)(V:Submodule k L):Prop:=
 finrank k ↥(A*V)≤finrank k V+d
def ui3(A:Submodule k L)(d:ℕ)(U:Submodule k L):Prop:=
 ∀V:Submodule k L,U≤V→V.FG→finrank k V+d≤finrank k ↥(A*V)
theorem ui2.sup(h:ui2 A d V)(h':ui2 A d W)(ha:A.FG)
  (hv:V.FG)(hw:W.FG)(hm:ui3 A d U)(h₀:U≤V)(h₁:U≤W):
  ui2 A d (V⊔W):=by
 let:=Module.Finite.iff_fg.mpr hv
 let:=Module.Finite.iff_fg.mpr hw
 have hi:=hm _ (le_inf h₀ h₁) (FG.of_finite (N:=V⊓W))
 have hs:=uiu ha hv hw
 have he:=finrank_sup_add_finrank_inf_eq V W
 unfold ui2 at *
 omega
theorem ujN{x:L}(hn:x≠0)(V:Submodule k L):
  finrank k ↥(span k {x}*V)=finrank k V:=by
 let f:=LinearMap.mulLeft k x
 have hh:span k {x}*V=V.map f:=by
  ext a
  exact mem_span_singleton_mul
 have hi:Function.Injective f:=fun _ _ he=>mul_left_cancel₀ hn he
 rw[hh]
 exact(Submodule.equivMapOfInjective f hi _).finrank_eq.symm
theorem ui2.translate(h:ui2 A d V){x:L}(hn:x≠0):
  ui2 A d (span k {x}*V):=by
 unfold ui2
 rw[mul_left_comm,ujN hn,ujN hn]
 exact h
theorem ujI(ha:A.FG)(hb:B.FG)(hu:U.FG)(hm:ui3 A d U):
  ∃W:Submodule k L,W.FG∧U≤W ∧
   ∀V:Submodule k L,W≤V→V.FG→ui2 A d V→ui2 A d (V⊔B*V):=by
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
theorem uji(hb:(1:L)∈B)(V:Submodule k L)(m:ℕ):V≤B^m*V:=by
 apply uh9
 simpa only[one_pow] using B.pow_mem_pow hb m
theorem Cost.aAn(h:Cost A d)(ha:A.FG)(ha':(1:L)∈A)
  (hb:B.FG)(hb':(1:L)∈B)(hv:V.FG):
  ∃W:Submodule k L,W.FG∧V≤W∧ ∀m:ℕ,ui2 A d (B^m*W):=by
 obtain⟨e,he,hc,U,hu,hm⟩:=h.exact ha ha'
 obtain ⟨«Y»,hy,_,ht⟩ := ujI ha hb hu (show ui3 A e U from hm)
 obtain⟨W,hw,hf,hw'⟩:=hc _ (hv.sup hy)
 have h₀ (m:ℕ):ui2 A e (B^m*W):=by
  induction m with
  | zero=>simpa using (show ui2 A e W from hw')
  | succ m ih=>
   have hv' := ((show «Y» ≤ V ⊔ «Y» from le_sup_right).trans hw).trans (uji hb' W m)
   have hh:=ht _ hv' ((hb.pow m).mul hf) ih
   rw[sup_eq_right.mpr (uh9 hb' _)] at hh
   rw[pow_succ',mul_assoc]
   exact hh
 exact⟨W,hf,le_trans le_sup_left hw,fun m=>
  (show finrank k ↥(A*(B^m*W))≤_ from h₀ m).trans (Nat.add_le_add_left he _)⟩
theorem Cost.ai0(h:Cost A d)(ha:A.FG)(ha':(1:L)∈A):Growth A d:=by
 refine⟨ha,ha',?_⟩
 intro V hv
 obtain⟨W,hf,hw,he⟩:=h.aAn ha ha' ha ha' hv
 refine⟨finrank k W,?_⟩
 have hh (m:ℕ):finrank k ↥(A^m*W)≤ m*d+finrank k W:=by
  induction m with
  | zero=>rw[pow_zero,one_mul,Nat.zero_mul,Nat.zero_add]
  | succ m ih=>
   rw[pow_succ',mul_assoc,Nat.succ_mul]
   have hme:=he m
   unfold ui2 at hme
   omega
 intro m
 let:=Module.Finite.iff_fg.mpr ((ha.pow m).mul hf)
 apply le_trans _ (hh m)
 exact finrank_mono (mul_le.mpr (fun _ hx _ hy=>mul_mem_mul hx (hw hy)))
theorem Growth.mul{e:ℕ}(h:Growth A d)(g:Growth B e):Growth (A*B) (d+e):=by
 apply Cost.ai0 _ (h.finite.mul g.finite) (by simpa only[one_mul] using mul_mem_mul h.unit g.unit)
 intro V hv
 obtain⟨W,hf,hw,he⟩:=h.cost.aAn h.finite h.unit g.finite g.unit hv
 obtain⟨m,hm⟩:=g.step hf
 refine⟨B^m*W,hw.trans (uji g.unit _ _),(g.finite.pow m).mul hf,?_⟩
 have hh:=he (m+1)
 unfold ui2 at hh
 rw[pow_succ',mul_assoc] at hh
 rw[mul_assoc]
 omega
end ahk.Height
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
/- IrisCurveUpper -/
section
namespace ahk.Height
open Module Submodule baw.baA abk.Geometry
open baw (Cover sv7 ssR)
variable{k E σ:Type} [Field k][Field E][Algebra k E][Finite σ][Infinite k]
variable{J:Ideal (MvPolynomial σ k)}{f:MvPolynomial σ k →ₐ[k] E}
variable{U:Submodule k (MvPolynomial σ k)}{d:ℕ}
theorem ui9(hf:∀x,x∈J↔f x=0)(hd:dim J≤1)
  (hc:Cover ((standard σ k).map f.toLinearMap))(hu:amg U)(he:mixed J [U]=d):
  Growth (U.map f.toLinearMap) d:=by
 let A:=(standard σ k).map f.toLinearMap
 let B:=U.map f.toLinearMap
 have hA:=ptD σ k
 have h₁:(1:E)∈A:=⟨1,hA.1,map_one f⟩
 have h₂:(1:E)∈B:=⟨1,hu.1,map_one f⟩
 have ha:A.FG:=(Module.Finite.iff_fg.mp hA.2).map _
 have hb:B.FG:=(Module.Finite.iff_fg.mp hu.2).map _
 obtain⟨t,ht⟩:=uau hu hd
 have hh (n m:ℕ):col J (standard σ k^n*U^m)=finrank k ↥(A^n*B^m):=by
  let:=((hA.pow n).mul (hu.pow m)).2
  rw[col_map hf,Submodule.map_mul,Submodule.map_pow,Submodule.map_pow]
 have he':symbol J [U]=d:=by unfold mixed at he;exact_mod_cast he
 apply Cost.ai0 _ hb h₂
 intro V hv
 let:=Module.Finite.iff_fg.mpr hv
 obtain⟨r,c,hc,hV⟩:=hc.clear V
 let W:=A^(r+t)*B^t
 let ZZ:=span k {c⁻¹}
 have hy:ZZ.FG:=fg_span_singleton _
 have hw:W.FG:=(ha.pow _).mul (hb.pow _)
 refine⟨ZZ*W,?_,hy.mul hw,?_⟩
 · intro x hx
   have hs:c*x∈A^(r+t):=sv7 h₁ (Nat.le_add_right _ _) (hV x hx)
   have hbt:(1:E)∈B^t:=by simpa using B.pow_mem_pow h₂ t
   have hh:c*x∈W:=by simpa using mul_mem_mul hs hbt
   simpa only[inv_mul_cancel_left₀ hc] using
    mul_mem_mul (show c⁻¹∈ZZ from mem_span_singleton_self _) hh
 · change finrank k ↥(B*(ZZ*W))≤_
   unfold ZZ
   rw[mul_left_comm B,ujN (inv_ne_zero hc),ujN (inv_ne_zero hc)]
   have h:=ht (r+t) (Nat.le_add_left _ _) t le_rfl
   rw[hh,hh,he',pow_succ' B,mul_left_comm (A^(r+t)) B] at h
   unfold W
   omega
end ahk.Height
namespace ahk.Geo
open Module Submodule baw.baA abk.Geometry ahk.Height
open baw (Cover sv7 ssR)
open MvPolynomial (aeval)
variable{J:Ideal R}{E:Type} [Field E][Algebra Ω E]{f:R →ₐ[Ω] E}
variable[Algebra (Generic 1) E][IsScalarTower Ω (Generic 1) E]
theorem Fibre.cover(hf:Fibre J f):Cover ((standard (Fin 5) Ω).map f.toLinearMap):=by
 let v:= ![f (MvPolynomial.X 0),f (MvPolynomial.X 1),f (MvPolynomial.X 2),f (MvPolynomial.X 4)]
 let g:=aeval (R:=Generic 1) v
 have hh:(g.restrictScalars Ω).comp (dIt fza Ω)=f:=by
  ext i
  rw[AlgHom.comp_apply]
  obtain⟨j,rfl⟩:=fza.surjective i
  cases j with
  | inl j=>
   change g (dIt fza Ω _)=_
   rw[tTz]
   unfold g
   rw[MvPolynomial.aeval_X]
   fin_cases j<;>rfl
  | inr j=>
   change g (dIt fza Ω (swV fza Ω j))=_
   rw[tTA,g.commutes,Subsingleton.elim j (0:Fin 1)]
   exact hf.seed.symm
 have he (x:R):g (dIt fza Ω x)=f x:=DFunLike.congr_fun hh x
 apply ssR
 intro x
 obtain⟨p,hp⟩:=hf.full x
 obtain⟨a,b,ha,hb⟩:=uhw fza p
 have hc:f b≠0:=by rw[←he];exact(hb.map g).ne_zero
 have hd:f b*x=f a:=by
  rw[←he,←he,ha,map_mul,show g p=x from hp,mul_comm]
 refine⟨a.totalDegree+b.totalDegree,f b,hc,?_,?_⟩
 · rw[←Submodule.map_pow,rPD]
   exact⟨_,(MvPolynomial.mem_restrictTotalDegree ..).mpr (Nat.le_add_left _ _),rfl⟩
 · rw[hd,←Submodule.map_pow,rPD]
   exact⟨_,(MvPolynomial.mem_restrictTotalDegree ..).mpr (Nat.le_add_right _ _),rfl⟩
end ahk.Geo
end
namespace ahk.Height
/- IrisSpecialTransfer -/
section
open Module Submodule baw.baA
open MvPolynomial (aeval)
variable{k D E F R ι:Type} [Field k][Field D][Field E][Field F]
variable[CommRing R][Algebra k R][Algebra k E][Algebra k D][Algebra k F]
variable[Algebra D F][IsScalarTower k D F][Algebra (Param k ι) E][IsScalarTower k (Param k ι) E]
variable{u:ι→R}{f:R →ₐ[k] E}{g:R →ₐ[k] F}{V:Submodule D F}
theorem ujC(hv:∀i, ∀y∈V,g (u i)*y∈V)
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
theorem l7e(hf:∀i,f (u i)=algebraMap (Param k ι) E (anV k ι (MvPolynomial.X i)))
  (b:MvPolynomial ι k):
  f (aeval u b)=algebraMap (Param k ι) E (anV k ι b):=by
 induction b using MvPolynomial.induction_on with
 | C a=>
  rw[MvPolynomial.aeval_C,f.commutes,show MvPolynomial.C a =
   algebraMap k (MvPolynomial ι k) a from rfl,AlgHom.commutes,
   ←IsScalarTower.algebraMap_apply]
 | add b c hb hc=>rw[map_add,map_add,hb,hc,map_add,map_add]
 | mul_X b i hb=>rw[map_mul,map_mul,MvPolynomial.aeval_X,hb,hf,map_mul,map_mul]
theorem a8M(hf:∀i,f (u i)=algebraMap (Param k ι) E (anV k ι (MvPolynomial.X i)))
  {b:MvPolynomial ι k}(hb:b≠0):
  f (aeval u b)≠0:=by
 rw[l7e hf]
 exact(map_ne_zero_iff _ (algebraMap (Param k ι) E).injective).mpr
  ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hb)
theorem ujD(hf:∀i,f (u i)=algebraMap (Param k ι) E (anV k ι (MvPolynomial.X i)))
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
    exact V.add_mem (ujC hv d _ ha) (ujC hv b _ hc)
  rw[map_mul,map_mul,map_add,map_mul,map_mul,←he,←he']
  ring
 | smul x z _ hz=>
  obtain⟨b,hb,a,ha,he⟩:=hz
  obtain⟨p,q,hq,rfl⟩:=IsFractionRing.div_surjective (MvPolynomial ι k) x
  have hq':=nonZeroDivisors.ne_zero hq
  refine⟨b*q,mul_ne_zero hb hq',aeval u p*a,?_,?_⟩
  · rw[map_mul]
    exact ujC hv p _ ha
  change f (aeval u (b*q))*((anV k ι p/anV k ι q)•z)=_
  rw[map_mul,map_mul,map_mul,Algebra.smul_def,map_div₀,←l7e hf,
   ←l7e hf,←he]
  have hn:=a8M hf hq'
  field_simp
theorem transfer(hf:∀i,f (u i)=algebraMap (Param k ι) E (anV k ι (MvPolynomial.X i)))
  (hg:∀x:R,f x=0↔g x=0)(hv:∀i, ∀y∈V,g (u i)*y∈V)
  [Module.Finite D V]{A:Set R}(ha:∀a∈A,g a∈V)
  {w:R}(hw:f w∈span (Param k ι) (f '' A)):g w∈V:=by
 obtain⟨b,hb,a,ha,he⟩:=ujD hf hv ha hw
 have hn:g (aeval u b)≠0:=fun h=>a8M hf hb ((hg _).mpr h)
 have he':g (aeval u b)*g w=g a:=by
  rw[←map_mul,←sub_eq_zero,←map_sub,←hg,map_sub,map_mul,he,sub_self]
 have hm:span D {g (aeval u b)}*V≤V:=by
  intro z hz
  obtain⟨v,hv',rfl⟩:=mem_span_singleton_mul.mp hz
  exact ujC hv _ _ hv'
 have ht:=Submodule.eq_of_le_of_finrank_eq hm (ujN hn V)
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
 step:ui2 A d V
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
   have hn:P n:=⟨U,hu,h₁,by unfold ui2 n;omega⟩
   have he:e≤n:=Nat.find_min' hP hn
   have h₀:=uh4 g.finite g.unit hu
   unfold n at he
   omega
 · intro U hU
   rw[hv]
   exact Nat.find_min' hR ⟨U,hU,rfl⟩
theorem Growth.closed(g:Growth A d):
  ∃V,Origin A d V∧V*V≤V:=by
 obtain⟨e,he,V,hV,h₁,h₂⟩:=g.origin
 have hv:=hV.step
 unfold ui2 at hv
 let:=Module.Finite.iff_fg.mpr hV.finite
 refine⟨V,⟨hV.finite,hV.unit,by unfold ui2;omega⟩,mul_le.mpr ?_⟩
 intro x hx y hy
 by_cases h:x=0
 · simp[h]
 let W:=span k {x⁻¹}*V
 have hw:W.FG:=(fg_span_singleton _).mul hV.finite
 have hw':(1:E)∈W:=mem_span_singleton_mul.mpr ⟨x,hx,inv_mul_cancel₀ h⟩
 have hu:=h₁ (V⊔W) (hV.finite.sup hw) (mem_sup_left hV.unit)
 have hj:ui2 A e W:=hV.step.translate (inv_ne_zero h)
 unfold ui2 at hj
 have hI:Origin A e (V⊓W):=by
  refine⟨FG.of_finite,⟨hV.unit,hw'⟩,?_⟩
  have ht:=uiu g.finite hV.finite hw
  let:=Module.Finite.iff_fg.mpr hw
  have hh:=finrank_sup_add_finrank_inf_eq V W
  unfold ui2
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
def a6w(k:Type)[Field k][Algebra k E](s:E):Submodule k E:=
 1⊔span k {s}
theorem ujk(k:Type)[Field k][Algebra k E](s:E):(a6w k s).FG:=by
 rw[a6w,Submodule.one_eq_span]
 exact(fg_span_singleton _).sup (fg_span_singleton _)
theorem ujr(k:Type)[Field k][Algebra k E](s:E):(1:E)∈a6w k s:=
 mem_sup_left (Submodule.mem_one.mpr ⟨1,map_one _⟩)
theorem ujl(k:Type)[Field k][Algebra k E](s:E):s∈a6w k s:=
 mem_sup_right (mem_span_singleton_self _)
theorem ujm(s:E)(V:Submodule k E):
  a6w k s*V=V⊔span k {s}*V:=by rw[a6w,Submodule.sup_mul,one_mul]
theorem ujn(s:E)(V:Submodule k E)(m:ℕ):
  a6w k s^(m+1)*V=V⊔span k {s}*(a6w k s^m*V):=by
 induction m with
 | zero=>rw[pow_zero,one_mul,pow_one,ujm]
 | succ m ih=>
  rw[pow_succ' _ (m+1),mul_assoc,ujm]
  apply le_antisymm
  · refine sup_le ?_ le_sup_right
    conv_lhs=>rw[ih]
    exact sup_le_sup le_rfl (mul_le.mpr fun _ hx _ hy=>
     mul_mem_mul hx (by rw[pow_succ',mul_assoc];exact uh9 (ujr _ _) _ hy))
  exact sup_le_sup (uji (ujr _ _) _ _) le_rfl
theorem ujq(hx:Transcendental k s)(hV:V.FG)(hv:(1:E)∈V):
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
theorem ui7(hx:Transcendental k s)(g:Growth (a6w k s) n)
  (hV:V.FG)(hv:(1:E)∈V)(hm:V*V≤V):finrank k V≤n:=by
 let S:=a6w k s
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
   rw[←mul_assoc,←pow_succ',ujn]
   exact sup_eq_right.mpr hi
  have he:W=S*W:=Submodule.eq_of_le_of_finrank_eq
   (uh9 g.unit W) (by rw[ht,ujN hx.ne_zero])
  have hu:(1:E)∈W:=uji g.unit V m hv
  exact ujq hx hw hu (ht.symm.trans he.symm).le
 have hi:V⊓(span k {s}*W)= ⊥ := by
  by_contra hn
  obtain⟨x,hx',hne⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hn
  have hxv:span k {x}*V≤V:=by
   apply le_trans _ hm
   have ht:span k {x}≤V:=by rw[span_singleton_le_iff_mem];exact hx'.1
   exact mul_le.mpr fun _ ha _ hb=>mul_mem_mul (ht ha) hb
  let:=Module.Finite.iff_fg.mpr hV
  have he:=Submodule.eq_of_le_of_finrank_eq hxv (ujN hne V)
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
 rw[hi,finrank_bot,add_zero,ujN hx.ne_zero] at he
 change finrank k ↥(S*W)≤finrank k W+n at h
 have h₁:V⊔span k {s}*W≤S*W:=sup_le
  ((uji g.unit V m).trans (uh9 g.unit W)) hh
 have h₂:=finrank_mono h₁
 omega
theorem Growth.rank(g:Growth A d)(hx:Transcendental k s)
  (gs:Growth (a6w k s) n):finrank k A≤n+d:=by
 obtain⟨V,hV,hm⟩:=g.closed
 have ht:=ui7 hx gs hV.finite hV.unit hm
 let:=Module.Finite.iff_fg.mpr (g.finite.mul hV.finite)
 have ha:A≤A*V:=by rw[mul_comm];exact uh9 hV.unit A
 exact(finrank_mono ha).trans (hV.step.trans (Nat.add_le_add_right ht d))
end
end
end ahk.Height
end
end
/- IrisCurveTower -/
noncomputable section
namespace ahk.Height
set_option backward.isDefEq.respectTransparency false
open Module Submodule
variable{k E L:Type} [Field k][Field E][Field L][Algebra k E][Algebra k L]
variable{A U:Submodule k E}{V:Submodule k L}{d n:ℕ}
theorem ujy(f:E →ₐ[k] L)(u:U.FG)(b:Fin n→ L):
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
theorem ui4(b:Basis (Fin n) E L)(hv:V.FG):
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
 obtain⟨U,hu,hs⟩:=ui4 b hv
 obtain⟨r,hr⟩:=h.bound U hu
 refine⟨r*finrank E L,?_⟩
 intro m
 have he:(A.map f.toLinearMap)^m*V ≤
   (A^m*U).map f.toLinearMap*span k (Set.range b):=by
  rw[Submodule.map_mul,Submodule.map_pow,mul_assoc]
  exact mul_le.mpr fun _ ha _ hv=>mul_mem_mul ha (hs hv)
 have hU:=(h.finite.pow m).mul hu
 let:=Module.Finite.iff_fg.mpr ((hU.map f.toLinearMap).mul (fg_span (R:=k) (Set.finite_range b)))
 exact(finrank_mono he).trans ((ujy f hU b).trans
  ((Nat.mul_le_mul_right (finrank E L) (hr m)).trans (by rw[Nat.add_mul,Nat.mul_assoc])))
end ahk.Height
end
section
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Height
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
theorem uja[Fintype ι][DecidableEq ι]{M:Matrix ι ι E}(h:∀i j,M i j∈V i):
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
theorem Growth.ui8[Fintype ι](h:Growth A d)(f:ι→E →ₐ[D] L):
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
theorem ujg(φ:E →ₗ[k] F)(hu:U.FG):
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
theorem uje(φ:E →ₗ[k] F)(hu:U.FG)(hv:V.FG)(hl:U≤V):
  finrank k ↥(V.map φ)+finrank k U≤finrank k ↥(U.map φ)+finrank k V:=by
 let:=Module.Finite.iff_fg.mpr hv
 have hi:U⊓LinearMap.ker φ≤V⊓LinearMap.ker φ:=inf_le_inf hl le_rfl
 have h:=finrank_mono hi
 have h₁:=ujg φ hu
 have h₂:=ujg φ hv
 omega
theorem ujf (hw : W.FG) (hz : «Z».FG) (ha : A.FG)
  (h₁ : W ≤ A) (h₂ : «Z» ≤ A) (h₃ : «Z» ≤ LinearMap.ker φ)
  (h₄ : finrank k A ≤ finrank k «Z» + finrank k W) :
  finrank k ↥(A.map φ) ≤ finrank k ↥(W.map φ) + finrank k ↥(W ⊓ «Z») := by
 have hi:=uje φ (hw.sup hz) ha (sup_le h₁ h₂)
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
theorem ujt(hl:A*M≤M)(h:V≤M)(m:ℕ):A^m*V≤M:=by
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
 have hi:W⊔V≤A*B:=(uji g.unit _ m).trans (uh9 g.unit B)
 have hi':(A*B).map φ= ⊤ :=
  top_unique (he.symm.le.trans (Submodule.map_mono (le_trans le_sup_right hi)))
 have hB:B≤M:=ujt hl (sup_le hw' hv') _
 have hZ:span k {f}*B≤ span k {f}*M:=
  mul_le.mpr fun _ ha _ hx=>mul_mem_mul ha (hB hx)
 have hf₁:span k {f}≤A:=by rwa[span_singleton_le_iff_mem]
 have hf₂:span k {f}*B≤A*B:=mul_le.mpr fun _ ha _ hx=>mul_mem_mul (hf₁ ha) hx
 have hh:=ujf hw ((fg_span_singleton f).mul hb) (g.finite.mul hb)
  (le_trans le_sup_left hi) hf₂ (hZ.trans hk)
  (by rw[ujN hf];exact hm.trans (Nat.add_le_add_left hn _))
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
theorem ujs(h:(1:E)∈S)(hl:m≤n):S^m≤S^n:=by
 obtain⟨q,rfl⟩:=Nat.exists_eq_add_of_le hl
 rw[pow_add,mul_comm]
 exact uji h _ _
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
  exact prod_mono le_rfl (uh9 h₁ _)
 let:=Module.Finite.iff_fg.mpr ((g.finite.pow m).mul (hv.mul hu))
 exact(finrank_mono hh).trans (hb m)
theorem ujJ(h₁:(1:E)∈S)(h:S*T≤T⊔A)(n:ℕ):
  S^n*T≤T⊔S^n*A:=by
 induction n with
 | zero=>rw[pow_zero,one_mul];exact le_sup_left
 | succ n ih=>
  rw[pow_succ',mul_assoc,mul_assoc]
  refine le_trans (prod_mono le_rfl ih) ?_
  rw[Submodule.mul_sup]
  exact sup_le (h.trans (sup_le_sup le_rfl ((uji h₁ A n).trans (uh9 h₁ _)))) le_sup_right
theorem Growth.ujH(g:Growth A d)(hT:T.FG)(hv:V.FG)(h₁:(1:E)∈V)
  (hs:(1:E)∈S)(hs':S.FG)(h:S*T≤T⊔A)(hb:T*V≤S^n*(A*V)):
  Growth (A⊔T) d:=by
 apply g.mask hT ((hs'.pow n).mul hv) (uji hs V n h₁)
 rw[mul_left_comm,←mul_assoc,mul_left_comm A]
 refine le_trans (prod_mono (ujJ hs h n) le_rfl) ?_
 rw[Submodule.sup_mul,mul_assoc]
 exact sup_le hb le_rfl
def anK(S B V:Submodule k E)(x:E):Prop:=
 ∃n:ℕ, ∀y∈V,x*y∈S^n*B
theorem ftr(h₁:(1:E)∈S)(ht:T.FG)(h:∀x∈T,anK S U V x):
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
  exact⟨m+n,sup_le (hm.trans (prod_mono (ujs h₁ (Nat.le_add_right m n)) le_rfl))
   (hn.trans (prod_mono (ujs h₁ (Nat.le_add_left n m)) le_rfl))⟩
def agE(S B V:Submodule k E)(h₁:(1:E)∈S):Submodule k E where
 carrier:={x | anK S B V x}
 zero_mem':=⟨0,fun _ _=>by simp⟩
 add_mem':=by
  rintro x y ⟨m,hx⟩ ⟨n,hy⟩
  refine⟨m+n,?_⟩
  intro z hz
  rw[add_mul]
  exact add_mem (prod_mono (ujs h₁ (Nat.le_add_right m n)) le_rfl (hx z hz))
   (prod_mono (ujs h₁ (Nat.le_add_left n m)) le_rfl (hy z hz))
 smul_mem':=by
  rintro c x ⟨m,hx⟩
  exact⟨m,fun z hz=>by rw[smul_mul_assoc];exact smul_mem _ _ (hx z hz)⟩
theorem ujB(hs:(1:E)∈S)(B V:Submodule k E):
  S*agE S B V hs≤agE S B V hs:=by
 apply mul_le.mpr
 rintro x hx y ⟨m,hy⟩
 refine⟨m+1,?_⟩
 intro z hz
 rw[mul_assoc,pow_succ',mul_assoc]
 exact mul_mem_mul hx (hy _ hz)
end
end
section
open Module Submodule ahk.Descent
/- IrisSpecialShift -/
section
variable{k E:Type} [Field k][Field E][Algebra k E]
variable{U:Submodule k E}{p n:ℕ}{s:E}
theorem ujE(k:Type)[Field k][Algebra k E](s:E):
  seg k s 1=1:=by
 rw[Submodule.one_eq_span]
 refine le_antisymm (span_le.mpr ?_) ?_
 · rintro _ ⟨i,rfl⟩
   rw[Subsingleton.elim i (0:Fin 1)]
   exact pow_zero s ▸ mem_span_singleton_self _
 · rw[span_singleton_le_iff_mem];exact uin k s (by decide)
theorem shift(k:Type)[Field k][Algebra k E](s:E)(p:ℕ):
  a6w k s*seg k s p≤ seg k s (p+1):=by
 rw[ujm]
 apply sup_le (uil (by omega))
 unfold seg
 rw[span_mul_span,span_le]
 rintro _ ⟨a,ha,_,⟨j,rfl⟩,rfl⟩
 rw[Set.mem_singleton_iff] at ha
 subst a
 change s*s^j.val∈seg k s (p+1)
 rw[←pow_succ']
 exact uik k s (Nat.succ_lt_succ j.isLt)
theorem ujo(k:Type)[Field k][Algebra k E](s:E)(m:ℕ):
  a6w k s^m=seg k s (m+1):=by
 apply le_antisymm
 · induction m with
   | zero=>rw[pow_zero,ujE]
   | succ m ih=>
    rw[pow_succ']
    exact(prod_mono le_rfl ih).trans (shift _ _ _)
 apply span_le.mpr
 rintro _ ⟨i,rfl⟩
 exact ujs (ujr k s) (Nat.le_of_lt_succ i.isLt)
  ((a6w k s).pow_mem_pow (ujl k s) i.val)
theorem ujp(hp:0<p)(k:Type)[Field k][Algebra k E](s:E):
  a6w k s^(p-1)=seg k s p:=by rw[ujo,Nat.sub_add_cancel hp]
theorem ujc(hp:0<p)(s:E)(a:k):
  seg k s (p+1)≤ seg k s p⊔span k {s^p-algebraMap k E a}:=by
 apply span_le.mpr
 rintro _ ⟨i,rfl⟩
 rcases (Nat.le_of_lt_succ i.isLt).eq_or_lt with he|hl
 · change s^i.val∈seg k s p⊔span k {s^p-algebraMap k E a}
   rw[he]
   have hh:algebraMap k E a∈seg k s p:=by
    rw[Algebra.algebraMap_eq_smul_one]
    exact smul_mem _ _ (uin k s hp)
   simpa only[add_sub_cancel] using add_mem (mem_sup_left hh)
    (mem_sup_right (mem_span_singleton_self (R:=k) (s^p-algebraMap k E a)))
 exact mem_sup_left (uik k s hl)
theorem ui5(h:Descent.Free k s U n)(hu:U.FG)(m:ℕ):
  m*n≤finrank k ↥(seg k s m*U):=by
 obtain⟨b,hb,hv⟩:=h m
 have hl:span k (Set.range b)≤U*seg k s m:=span_le.mpr fun _ ⟨i,hi⟩=>hi ▸ hv i
 let:=Module.Finite.iff_fg.mpr (hu.mul (uij k s m))
 have hh:=finrank_mono hl
 rw[finrank_span_eq_card hb,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hh
 rwa[mul_comm _ U,Nat.mul_comm]
theorem ui6(hu:U.FG)(s:E)(m:ℕ):
  finrank k ↥(seg k s m*U)≤ m*finrank k U:=by
 have hh:=uh0 s 1 m hu
 rw[Nat.mul_one,ujE,mul_one,mul_comm U] at hh
 exact hh
theorem ujd(hp:0<p)(a:k)(h:Descent.Free k s U n)
  (hu:U.FG)(hn:finrank k U=n):
  (seg k s p*U)⊓(span k {s^p-algebraMap k E a}*U)= ⊥ := by
 let W:=seg k s p*U
 let «Z» := span k {s^p-algebraMap k E a}*U
 let:=Module.Finite.iff_fg.mpr ((uij k s p).mul hu)
 let:=Module.Finite.iff_fg.mpr ((fg_span_singleton (s^p-algebraMap k E a)).mul hu)
 have hi : seg k s (p+1)*U ≤ W ⊔ «Z» := by
  have ht:=prod_mono (ujc hp s a) (le_refl U)
  rwa[Submodule.sup_mul] at ht
 have hl:=(ui5 h hu (p+1)).trans (finrank_mono hi)
 rw[Nat.succ_mul] at hl
 have hw:finrank k W≤p*n:=by rw[←hn];exact ui6 hu _ _
 have hz : finrank k «Z» ≤ n := (uir _ hu).trans hn.le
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
theorem ujj(hf:f≠0){x:E}:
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
theorem ujz(hf:f≠0)(hd:W⊓(span k {f}*U)= ⊥):
  U⊓quot f M W= ⊥ := by
 apply bot_unique
 intro x hx
 have hh:f*x∈W⊓(span k {f}*U):=
  ⟨((ujj hf).mp hx.2).2,mem_span_singleton_mul.mpr ⟨x,hx.1,rfl⟩⟩
 rw[hd,Submodule.mem_bot,mul_eq_zero] at hh
 exact hh.resolve_left hf
theorem ujA(hf:f≠0)(h:S*M≤M)
  (hu:U≤M)(ha:U≤A)(hw:S*W≤W⊔span k {f}*U):
  S*quot f M W≤quot f M W⊔A:=by
 apply mul_le.mpr
 intro x hx y hy
 obtain⟨hy',hy''⟩:=(ujj hf).mp hy
 have hh:=hw (mul_mem_mul hx hy'')
 obtain⟨b,hb,c,hc,he⟩:=Submodule.mem_sup.mp hh
 obtain⟨z,hz,rfl⟩:=mem_span_singleton_mul.mp hc
 refine Submodule.mem_sup.mpr ⟨x*y-z,(ujj hf).mpr ?_,z,ha hz,sub_add_cancel _ _⟩
 refine⟨sub_mem (h (mul_mem_mul hx hy')) (hu hz),?_⟩
 rw[mul_sub,mul_left_comm f x,←he,add_sub_cancel_right]
 exact hb
theorem Growth.ajE(g:Growth A d)(hx:Transcendental k s)
  (gs:Growth (a6w k s) n)(hp:0<p)(a:k)
  (hf:f=s^p-algebraMap k E a)(hf':f≠0)
  (hu:U.FG)(hn:finrank k U=n)(hc:Descent.Free k s U n)(ha:U≤A)
  (hm:a6w k s*M≤M)(hU:U≤M)(hk:span k {f}*M≤LinearMap.ker φ)
  (hh:H.FG)(hh':H≤M)(hH:H.map φ= ⊤)
  (hv:V.FG)(hv':(1:E)∈V)(hV:∀x∈M,anK (a6w k s) (A*V) V x):
  finrank k F≤finrank k ↥((seg k s p*U).map φ)+d:=by
 let W:=seg k s p*U
 let T:=quot f M W
 have hW:W.FG:=(uij k s _).mul hu
 let:=Module.Finite.iff_fg.mpr hW
 have hT:T.FG:=(fg_span_singleton _).mul (FG.of_finite (N:=W⊓span k {f}*M))
 have h₁:f∈a6w k s^p:=by
  rw[hf,ujo]
  apply sub_mem (uik k s (Nat.lt_succ_self p))
  rw[Algebra.algebraMap_eq_smul_one]
  exact smul_mem _ _ (uin k s (by omega))
 have h₂:a6w k s^p*M≤M:=ujt hm le_rfl _
 have h₃:W≤M:=by
  unfold W
  rw[←ujp hp]
  exact ujt hm hU _
 have hi:=(gs.pow p).image hf' h₁ h₂ hk hW h₃ (ui5 hc hu _) hh hh' hH
 have h₄:a6w k s*W≤W⊔span k {f}*U:=by
  unfold W
  rw[←mul_assoc,hf,←Submodule.sup_mul]
  exact prod_mono ((shift k s p).trans (ujc hp s a)) le_rfl
 have hs:=ujA hf' hm hU ha h₄
 obtain⟨l,hl⟩:=ftr gs.unit hT fun x h=>hV x ((ujj hf').mp h).1
 have hg:=g.ujH hT hv hv' gs.unit gs.finite hs hl
 have hd:U⊓T= ⊥ := ujz hf' (by rw[hf];exact ujd hp a hc hu hn)
 let:=Module.Finite.iff_fg.mpr hu
 let:=Module.Finite.iff_fg.mpr hT
 let:=Module.Finite.iff_fg.mpr hg.finite
 have hb:=(finrank_mono (sup_le_sup ha (le_refl T))).trans (hg.rank hx gs)
 have he:=finrank_sup_add_finrank_inf_eq U T
 rw[hd,finrank_bot,hn] at he
 have ht:finrank k T=finrank k ↥(W⊓span k {f}*M):=
  ujN (inv_ne_zero hf') _
 exact hi.trans (Nat.add_le_add_left (ht.symm.le.trans (by omega)) _)
end
end
end ahk.Height
end
end
/- IrisCurvePrimitive -/
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Height
open Polynomial Submodule
variable{k ι:Type} [Field k][Fintype ι]
variable{d m:ℕ}{f p q r:k[X]}
theorem ujG(hd:d=f.natDegree)(hp:0<d)(hm:0< m)
  (hr:r.natDegree<d+m)(hl:f*q+r=p)(ht:p.natDegree<d+m):
  q.natDegree< m:=by
 by_cases hq:q=0
 · simpa[hq] using hm
 have hf:f≠0:=by intro he;rw[he,natDegree_zero] at hd;omega
 have hs:=natDegree_sub_le p r
 rw[←eq_sub_iff_add_eq.mpr hl,natDegree_mul hf hq] at hs
 omega
theorem ujF(hd:d=f.natDegree)(hp:0<d)(hm:0< m)(h:d≤ m)
  (ht:p.natDegree<d+m):(p/f).natDegree< m:=by
 have hr:=(natDegree_mod_lt p (show f.natDegree≠0 by omega)).trans_le (hd ▸ h)
 exact ujG hd hp hm (hr.trans_le (Nat.le_add_left _ _)) (EuclideanDomain.div_add_mod p f) ht
theorem ujv{P:ι→k[X]}(H:Ideal.span (Set.range P)= ⊤)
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
 have hq:=ujG hd hp (by omega:0<d) hr he ht
 rw[←he]
 apply add_mem (hU i₀ q hq)
 exact Submodule.sum_mem _ (fun i _=>hU i _ (ha i))
end ahk.Height
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Height
/- IrisCurveLower -/
section
open Module Submodule Polynomial
open ahk.Descent
variable{k D L ι:Type} [Field k][Field D][Field L][Fintype ι][Algebra k L]
variable{s a:L}{A:Submodule k L}{d m:ℕ}{P:ι→k[X]}
theorem k0j(s:L){p:k[X]}(hp:p.natDegree<d):aeval s p∈seg k s d:=by
 rw[←sum_monomial_eq p]
 unfold Polynomial.sum
 rw[map_sum]
 apply Submodule.sum_mem
 intro i hi
 rw[aeval_monomial,←Algebra.smul_def]
 exact smul_mem _ _ (uik k s ((le_natDegree_of_mem_supp i hi).trans_lt hp))
theorem ujO(h:Ideal.span (Set.range P)= ⊤)(i:ι)(hd:d=(P i).natDegree)
  (hp:0<d)(hb:∀j,(P j).natDegree≤d)
  (hm:∀j,a*aeval s (P j)∈A)(m:ℕ){p:k[X]}(ht:p.natDegree<(m+1)*d):
  a^m*aeval s p∈A^m*seg k s d:=by
 induction m generalizing p with
 | zero=>
  rw[pow_zero,one_mul,pow_zero,one_mul]
  exact k0j s (by simpa using ht)
 | succ m ih=>
  let q:=p/P i
  let r:=p%P i
  have hr:r.natDegree<d:=hd.symm ▸ natDegree_mod_lt p (show(P i).natDegree≠0 by omega)
  have hv:d≤(m+1)*d:=by rw[Nat.succ_mul];omega
  have hq:q.natDegree<(m+1)*d:=
   ujF hd hp (hp.trans_le hv) hv (by rwa[add_comm,←Nat.succ_mul])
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
  exact ujv h i hd hp hb U (fun j v h=>hy j v (h.trans_le hv)) (by omega)
theorem ujP(h:Ideal.span (Set.range P)= ⊤)(i:ι)(hd:d=(P i).natDegree)
  (hp:0<d)(hb:∀j,(P j).natDegree≤d)
  (hm:∀j,a*aeval s (P j)∈A)(m:ℕ):
  span k {a^m}*seg k s ((m+1)*d)≤A^m*seg k s d:=by
 intro x hx
 obtain⟨r,hr,rfl⟩:=mem_span_singleton_mul.mp hx
 have ht:seg k s ((m+1)*d)≤(A^m*seg k s d).comap (LinearMap.mulLeft k (a^m)):=by
  apply span_le.mpr
  rintro _ ⟨j,rfl⟩
  change a^m*s^j.val∈A^m*seg k s d
  simpa only[map_pow,aeval_X] using ujO h i hd hp hb hm m
   (p:=Polynomial.X^j.val) (by rw[natDegree_X_pow];exact j.isLt)
 exact ht hr
end
section
open Module Submodule Polynomial ahk.Descent
/- IrisSpecialTail -/
section
variable{k E F:Type} [Field k][Field E][Field F][Algebra k E][Algebra k F]
variable{m d:ℕ}{s y:E}{Q:Fin m→k[X]}
def tail(Q:Fin m→k[X])(s y:E)(j:Fin m):E:=
 ∑i,if j.val≤ i.val then aeval s (Q i)*y^(i.val-j.val+1) else 0
theorem ujM(Q:Fin m→k[X])(s y:E)(j:Fin m)
  (hQ:∀i,(Q i).natDegree≤d)(u:Fin m)(hu:u.val+1<j.val):
  tail Q s y j*y^u.val∈seg k s (d+1)*seg k y m:=by
 rw[tail,Finset.sum_mul]
 apply Submodule.sum_mem
 intro i _
 split
 · rw[mul_assoc,←pow_add]
   exact mul_mem_mul (k0j _ (Nat.lt_succ_of_le (hQ i))) (uik _ _ (by omega))
 rw[zero_mul];exact zero_mem _
theorem ujL(h: ∑i,aeval s (Q i)*y^i.val=0)
  (hQ:∀i,(Q i).natDegree≤d)(j u:Fin m)(hu:j.val≤u.val+1):
  tail Q s y j*y^u.val∈seg k s (d+1)*seg k y m:=by
 let b:=fun i:Fin m=>if i.val<j.val then aeval s (Q i)*y^(i.val+(u.val+1-j.val)) else 0
 have hb: ∑i,b i∈seg k s (d+1)*seg k y m:=by
  apply Submodule.sum_mem
  intro i _
  unfold b
  split
  · exact mul_mem_mul (k0j _ (Nat.lt_succ_of_le (hQ i))) (uik _ _ (by omega))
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
theorem ujK(h: ∑i,aeval s (Q i)*y^i.val=0)(j:Fin m):
  anK (a6w k s) (seg k y m) (seg k y m) (tail Q s y j):=by
 let d:=Finset.univ.sup (fun i=>(Q i).natDegree)
 have hQ (i):(Q i).natDegree≤d:=Finset.le_sup (f:=fun i=>(Q i).natDegree) (Finset.mem_univ i)
 refine⟨d,?_⟩
 rw[ujo]
 have hl:seg k y m≤(seg k s (d+1)*seg k y m).comap (LinearMap.mulLeft k (tail Q s y j)):=by
  apply span_le.mpr
  rintro _ ⟨u,rfl⟩
  rcases lt_or_ge (u.val+1) j.val with hh|hh
  · exact ujM Q s y j hQ u hh
  exact ujL h hQ j u hh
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
theorem ujb{a:D}(ha:a∈seg k x m):∃p:k[X],aeval x p=a:=by
 have hl:seg k x m≤LinearMap.range (aeval (R:=k) x).toLinearMap:=by
  apply span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact⟨Polynomial.X^j.val,by simp⟩
 exact hl ha
theorem ujx(P:ι→k[X])(hi:P i≠0):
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
theorem ujw(hx:Transcendental k x)(hf:Fractions k D x)(hi:c i≠0):
  ∃(a:D) (Q:ι→k[X]),a≠0∧Ideal.span (Set.range Q)= ⊤ ∧
   ∀j,aeval x (Q j)=a*c j:=by
 have h (z:D):d2T x (1:Submodule k D) z:=by
  obtain⟨a,m,ha,hm,ha',hz⟩:=hf z
  exact⟨a,m,ha,hm,ha',by simpa using hz⟩
 obtain⟨a,m,ha,_,_,hz⟩:=Descent.clear (fg_span (R:=k) (Set.finite_range c)) fun z _=>h z
 have hp (j:ι):∃p:k[X],aeval x p=a*c j:=
  ujb (m:=m) (by simpa using hz _ (subset_span (Set.mem_range_self j)))
 choose P hP using hp
 have h₀:P i≠0:=by
  intro hz;exact mul_ne_zero ha hi (by rw[←hP,hz,map_zero])
 obtain⟨g,hg,Q,hQ,he⟩:=ujx P h₀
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
theorem miY(h:Ideal.span (Set.range Q)= ⊤)(r:F):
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
theorem uju[Module.Finite D E](hx:Transcendental k x)(hf:Fractions k D x)
  (y:E)(r:F):
  ∃(m:ℕ) (Q:Fin m→k[X]) (j:Fin m),aeval r (Q j)≠0 ∧
   (∀i,j.val< i.val→aeval r (Q i)=0) ∧
   ∑i,aeval (algebraMap D E x) (Q i)*y^i.val=0:=by
 let P:=minpoly D y
 let c:=fun i:Fin (P.natDegree+1)=>P.coeff i.val
 have hh:c ⟨P.natDegree,Nat.lt_succ_self _⟩≠0:=
  leadingCoeff_ne_zero.mpr (minpoly.ne_zero (IsIntegral.of_finite _ _))
 obtain⟨t,Q,_,hg,hQ⟩:=ujw hx hf hh
 obtain⟨j,hj,hs⟩:=miY hg r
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
theorem ujh[Module.Finite k F](r:F)(P:k[X]):
  ∃R:k[X],aeval r R=(aeval r P)⁻¹:=by
 have hi:(aeval r P)⁻¹∈Algebra.adjoin k {r}:=by
  have hh:Algebra.adjoin k {aeval r P}≤Algebra.adjoin k {r}:=by
   apply Algebra.adjoin_le
   rw[Set.singleton_subset_iff,Algebra.adjoin_singleton_eq_range_aeval]
   exact⟨P,rfl⟩
  exact hh (IsIntegral.of_finite _ _).inv_mem_adjoin
 rw[Algebra.adjoin_singleton_eq_range_aeval] at hi
 exact hi
theorem anK.polynomial{y:E}(hy:anK (a6w k s) V V y)(P:k[X]):
  anK (a6w k s) V V (aeval s P*y):=by
 obtain⟨m,hm⟩:=hy
 refine⟨P.natDegree+m,?_⟩
 intro z hz
 rw[mul_assoc,pow_add,mul_assoc,ujo]
 exact mul_mem_mul (k0j s (Nat.lt_succ_self _)) (hm z hz)
end
end
end ahk.Height
end
end
end
end
section
namespace bd8.dTh
open bd8.dTf (dTg)
/-- Absorb rounding at large degrees. At small degrees the fixed charge suffices. -/
theorem dTk{s:dTg}(hs:s.2.1≤ s.1){h:ℕ}(hl:980≤h)(hh:h≤5433):
  dTi 178363 (131071+h) s≤ max 18720360 ((9920+h)*s.1+122920*s.2.1):=by
 have hx:(131071+h-121358)*(s.1-s.2.1)+235368+(131071+h)*s.2.1 =
   (9713+h)*s.1+121358*s.2.1+235368:=by
  rw[show 131071+h-121358=9713+h by omega]
  nlinarith only[congrArg (fun x=>(9713+h)*x) (Nat.sub_add_cancel hs)]
 unfold dTi
 rw[hx]
 rcases le_or_gt ((9713+h)*s.1+121358*s.2.1+235368) 18720360 with he|he
 · exact le_max_of_le_left he
 have hc:235368≤207*s.1+1562*s.2.1:=by
  have hu:=Nat.mul_le_mul_right s.1 (show 9713+h≤15146 by omega)
  omega
 apply le_max_of_le_right
 linarith only[hc]
theorem dTj{s:dTg}(hs:s.2.1≤ s.1){h:ℕ}(hl:980≤h)(hh:h≤5433):
  (dTi 178363 (131071+h) s:ℚ)≤ max 18720360 ((9920+(h:ℚ))*s.1+122920*s.2.1):=by
 exact_mod_cast dTk hs hl hh
end bd8.dTh
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
/- IrisPhysicalSeed -/
noncomputable section
namespace ahk.avW
set_option backward.isDefEq.respectTransparency false
open dRo.dTh ahk.Parameter
variable{Ω D:Type} [Field Ω][Field D][Algebra dVZ Ω][Algebra Ω D]
theorem gd5(E:Type)[Field E][Algebra Ω E][Algebra D E]
  [IsScalarTower Ω D E]{d:D}(ht:Transcendental Ω d){P:Prop}
  (h:∀[Algebra dVZ E][IsScalarTower dVZ Ω E]
   [Algebra gdz D][Algebra gdz E][IsScalarTower dVZ gdz E]
   [IsScalarTower gdz D E],seed E=algebraMap D E d→ P):P:=by
 let:Algebra dVZ D:=((algebraMap Ω D).comp (algebraMap dVZ Ω)).toAlgebra
 let:IsScalarTower dVZ Ω D:=IsScalarTower.of_algebraMap_eq fun _=>rfl
 let:Algebra dVZ E:=((algebraMap D E).comp (algebraMap dVZ D)).toAlgebra
 let:IsScalarTower dVZ Ω E:=IsScalarTower.of_algebraMap_eq fun x=>
  (IsScalarTower.algebraMap_apply Ω D E (algebraMap dVZ Ω x)).symm
 have hd:Transcendental dVZ d:=
  Transcendental.restrictScalars (algebraMap dVZ Ω).injective ht
 let θ:gdz →ₐ[dVZ] D:=IsFractionRing.liftAlgHom (transcendental_iff_injective.mp hd)
 let:Algebra gdz D:=θ.toAlgebra
 let:Algebra gdz E:=((algebraMap D E).comp θ.toRingHom).toAlgebra
 let:IsScalarTower gdz D E:=IsScalarTower.of_algebraMap_eq fun _=>rfl
 let:IsScalarTower dVZ gdz E:=IsScalarTower.of_algebraMap_eq fun x=>
  congrArg (algebraMap D E) (θ.commutes x).symm
 apply h
 change algebraMap D E (θ (algebraMap (Polynomial dVZ) gdz Polynomial.X))=_
 unfold θ
 rw[IsFractionRing.liftAlgHom_apply,IsFractionRing.lift_algebraMap]
 exact congrArg (algebraMap D E) (Polynomial.aeval_X d)
end ahk.avW
end
/- IrisGeoPrice -/
noncomputable section
namespace ahk.Geo
set_option backward.isDefEq.respectTransparency false
open Module baw.baA abk.Geometry ahk.avW ahk.Parameter
open MvPolynomial (aeval)
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ghP.Curve (ggT Admissible ggX)
open ghP.aae (Rectangle m6A)
open bd8.dTf (dTg geX gfk)
open bd8.dTh (dTi ge9)
open a6J.a6M (σ)
variable{J:Ideal R}{E:Type} [Field E][Algebra Ω E]
variable{f:R →ₐ[Ω] E}{w:K}{G:a5j}{Γ t:Finset K}{h:ℕ}
def U:System:=j4Q Ω (MvPolynomial.X 0:R)
def pick(s:dTg):ggT:=⟨decide (1≤ s.2.1),decide (1≤ s.2.2.1)⟩
theorem gdP(s:dTg):Admissible (pick s) s:=by simp[Admissible,pick];omega
theorem gdO(f:R →ₐ[Ω] E){s:dTg}(hch:geX s)(hp:1≤ s.1):
  ∀i,jet f (pick s) i=0∨Finsupp.single i 1∈ghP.aae.Slice s:=by
 intro i
 unfold geX at hch
 fin_cases i
 · exact .inr (by simp[ghP.aae.Slice,gfk,hp])
 · by_cases hh:1≤ s.2.1
   · exact .inr (by simp[ghP.aae.Slice,gfk];omega)
   · exact .inl (by simp[jet,pick,hh])
 · by_cases hh:1≤ s.2.2.1
   · exact .inr (by simp[ghP.aae.Slice,gfk];omega)
   · exact .inl (by simp[jet,pick,hh])
theorem gd3(f:R →ₐ[Ω] E):f (MvPolynomial.X 0)∈U.map f.toLinearMap:=
 ⟨_,Submodule.subset_span (by simp),rfl⟩
theorem m6d(f:R →ₐ[Ω] E)(w:K):conjugate f w∈T.map f.toLinearMap:=by
 rw[ps9]
 refine⟨MvPolynomial.X 4+MvPolynomial.C (label (σ w)),?_,?_⟩
 · apply Submodule.add_mem
   · exact Submodule.subset_span (by simp)
   · change algebraMap Ω R _∈_
     rw[Algebra.algebraMap_eq_smul_one]
     exact Submodule.smul_mem _ _ (m6V _).1
 · rw[AlgHom.toLinearMap_apply,map_add,conjugate]
   exact congrArg (_ + ·) (f.commutes _)
variable[Algebra (Generic 1) E][IsScalarTower Ω (Generic 1) E][Module.Finite (Generic 1) E]
theorem Fibre.rTJ(hf:Fibre J f)(hd:dim J≤1)(hu:gdy J 0)
  (hz:On G w J Γ)(p:Packet G w t h)(hl:980≤h)(hh:h≤5433)(hΓ:Γ⊆t)
  (hn:gdJ J<bb9){s:dTg}(hch:geX s)(hp:1≤ s.1)
  (heps:1000*dTi 178363 (131071+h) s<129*bb9)
  {W:System}(hW:amg W)
  (hw:∀m∈ghP.aae.Slice s,avW.value (jet f (pick s)) m∈W.map f.toLinearMap)
  (hspan:∀q,aeval (R:=Generic 1) (jet f (pick s)) q ∈
   space (Generic 1) (jet f (pick s)) (ghP.aae.Slice s)):
  (10000:ℚ)*Γ.card≤(ge9 178363 (131071+h) s:ℚ)*mixed J [W]:=by
 obtain⟨r,B,V,F,a,hI,he⟩:=p.input hl hh
 rw[←he] at heps ⊢
 rw[hf.degree] at hn
 apply gd5 E (trans (label w))
 intro _ _ _ _ _ _ hs
 have h0:Transcendental dVZ (f (MvPolynomial.X 0)):=
  Transcendental.restrictScalars (algebraMap dVZ Ω).injective (gdC hf.acv hu)
 exact(hf.m6o hd hz hs (pick s)).jet hI hΓ hs (by exact_mod_cast hn) h0
  (gdP s) hch hp heps (gdO f hch hp) hW hw hspan
theorem Fibre.ukg(hf:Fibre J f)(hd:dim J≤1)(hu:gdy J 0)
  (ht:gdy J 4)(hz:On G w J Γ)(p:Packet G w t h)
  (hl:980≤h)(hh:h≤5433)(hΓ:Γ⊆t)
  (hn:gdJ J<bb9){b:ℕ}(hb:1≤b)
  (hspan:∀q,aeval (R:=Generic 1) (pair f w) q ∈
   space (Generic 1) (pair f w) (Rectangle 1000 b)):
  (10000:ℚ)*Γ.card≤89000*(1000*mixed J [U]+b*hGL J):=by
 obtain⟨r,B,V,F,a,hI,_⟩:=p.input hl hh
 rw[hf.degree] at hn
 apply gd5 E (trans (label w))
 intro _ _ _ _ _ _ hs
 have h0:Transcendental dVZ (f (MvPolynomial.X 0)):=
  Transcendental.restrictScalars (algebraMap dVZ Ω).injective (gdC hf.acv hu)
 have h1:Transcendental dVZ (conjugate f w):=
  Transcendental.restrictScalars (algebraMap dVZ Ω).injective (m6e hf.acv ht w)
 exact(hf.m6B hd hz hs).rectangle hI hΓ hs (by exact_mod_cast hn) hb h0 h1 rfl
  (m6V _) (gd3 f) (fyC ..) (m6d f w) hspan
end ahk.Geo
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
/- IrisPriceDual -/
section
namespace ahk.Dual
open bd8.dTf (dTg)
open bd8.dTh (dTi ge9)
open ahk.Geo (bb9)
variable{N D n h:ℕ}{x:ℚ}
theorem uke(hx:0<a5d x):x<274860000:=by
 by_contra! hh
 have he:max 0 (1-x/274860000)=0:=max_eq_left (by linarith)
 norm_num[a5d,he] at hx
theorem qqL(hn:(n:ℚ)≤x)(hx:0<a5d x):
  1000*n<129*bb9:=by
 have hn':=hn.trans_lt (uke hx)
 have hi:n<274860000:=by exact_mod_cast hn'
 unfold bb9
 omega
theorem ujU(hn:N≤D):
  ((40000*D*(D+N)+N*N-1)/(N*N))*(N*N)≤40010*D*(D+N):=by
 have h₁:=Nat.div_mul_le_self (40000*D*(D+N)+N*N-1) (N*N)
 have h₂:=Nat.sub_le (40000*D*(D+N)+N*N) 1
 have h₃:=Nat.mul_le_mul hn (Nat.le_add_left N D)
 nlinarith only[h₁,h₂,h₃]
theorem qrb(hn:0<N)(hd:N≤D)
  (hx:(274860000:ℚ)*(1-(N:ℚ)/D)≤x):
  a5d x*((40000*D*(D+N)+N*N-1)/(N*N):ℕ)≤10000:=by
 let e:=(N:ℚ)/D
 let m:=(40000*D*(D+N)+N*N-1)/(N*N)
 have hd₀:0<D:=hn.trans_le hd
 have he:0<e:=by unfold e;positivity
 have h₁:a5d x≤e^2/(4001/1000*(1+e)):=by
  apply(m7e hx).trans
  unfold a5d
  dsimp only
  apply(min_le_right _ _).trans
  rw[show 1-274860000*(1-(N:ℚ)/D)/274860000=e from by unfold e;ring,max_eq_right he.le]
 apply(mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg m)).trans
 rw[div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
 have ha:(m:ℚ)*(N*N:ℚ)≤40010*D*((D:ℚ)+N):=by exact_mod_cast ujU hd
 unfold e
 field_simp
 linarith only[ha]
theorem ukf{T k:ℕ}{s:dTg}
  (hn:(dTi T k s:ℚ)≤x)(hx:0<a5d x):
  a5d x*ge9 T k s≤10000:=by
 let l:=dTi T k s
 let D:=129*bb9
 let N:=D-1000*l
 have hm:1000*l<D:=qqL hn hx
 have hd:N≤D:=Nat.sub_le _ _
 have hN:0<N:=Nat.sub_pos_of_lt hm
 have hq:(274860000:ℚ)*(1-(N:ℚ)/D)≤x:=by
  apply le_trans _ hn
  change _≤(l:ℚ)
  unfold N
  rw[Nat.cast_sub hm.le]
  norm_num[D,bb9]
  linarith only[Nat.cast_nonneg (α:=ℚ) l]
 unfold ge9
 dsimp only
 rw[Nat.cast_max,mul_max_of_nonneg _ _ hx.le]
 apply max_le
 · norm_num
   have hh:a5d x≤10/89:=min_le_left _ _
   linarith only[hh]
 exact qrb hN hd hq
end ahk.Dual
end
namespace ahk.Height
open Module Submodule Polynomial ahk.Descent
/- IrisSpecialLifts -/
section
variable{k D E F ι:Type} [Field k][Field D][Field E][Field F]
variable[Algebra k D][Algebra k E][Algebra k F][Algebra D E][IsScalarTower k D E]
variable{x:D}{s y:E}{S V W A:Submodule k E}{B:Subalgebra k E}
def Stable(S:Submodule k E)(y:E):Prop:=
 ∃V:Submodule k E,V.FG∧(1:E)∈V∧anK S V V y
theorem ukk[Module.Finite D E][Module.Finite k F]
  (hx:Transcendental k x)(hf:Fractions k D x)(hs:algebraMap D E x∈B)
  (e:B →ₐ[k] F)(y:B):
  ∃z:B,e z=e y∧Stable (a6w k (algebraMap D E x)) z.val:=by
 let s:B:=⟨_,hs⟩
 obtain⟨m,Q,j,hj,hz,h⟩:=uju hx hf y.val (e s)
 obtain⟨R,hR⟩:=ujh (e s) (Q j)
 let z:B:= ∑i,if j.val≤ i.val then aeval s (Q i)*y^(i.val-j.val+1) else 0
 refine⟨aeval s R*z,?_,seg k y.val m,uij ..,uin _ _ (Nat.zero_lt_of_lt j.isLt),?_⟩
 · have he:e z=tail Q (e s) (e y) j:=tail_map e Q s y j
   rw[map_mul,he,←aeval_algHom_apply,hR,tail_eval _ _ j hz,inv_mul_cancel_left₀ hj]
 · have he:B.val z=tail Q (algebraMap D E x) y.val j:=tail_map B.val Q s y j
   change anK _ _ _ (B.val (aeval s R*z))
   rw[map_mul,he,←aeval_algHom_apply]
   exact(ujK h j).polynomial R
theorem anK.mul(hc:anK S V V y)(W:Submodule k E):anK S (V*W) (V*W) y:=by
 obtain⟨m,hm⟩:=hc
 have hh:span k {y}*V≤S^m*V:=by
  intro x hx
  obtain⟨v,hv,rfl⟩:=mem_span_singleton_mul.mp hx
  exact hm _ hv
 have he:=prod_mono hh (le_refl W)
 rw[mul_assoc,mul_assoc] at he
 exact⟨m,fun _ hx=>he (mul_mem_mul (mem_span_singleton_self _) hx)⟩
theorem ukj(Y₀:ι→E)(h:∀i,Stable S (Y₀ i))(I:Finset ι):
  ∃V:Submodule k E,V.FG∧(1:E)∈V∧ ∀i∈I,anK S V V (Y₀ i):=by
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
theorem uki[Module.Finite D E][Module.Finite k F]
  (hx:Transcendental k x)(hf:Fractions k D x)(hs:algebraMap D E x∈B)
  (e:B →ₐ[k] F)(he:Function.Surjective e)(ha:(1:E)∈A)
  (φ:E →ₗ[k] F)(hφ:∀z:B,φ z.val=e z):
  ∃(V H:Submodule k E),V.FG∧(1:E)∈V∧H.FG∧H.map φ= ⊤ ∧
   H≤B.toSubmodule⊓agE (a6w k (algebraMap D E x)) (A*V) V (ujr _ _):=by
 let b:=Module.finBasis k F
 have h (i):∃z:B,e z=b i∧Stable (a6w k (algebraMap D E x)) z.val:=by
  obtain⟨y,hy⟩:=he (b i)
  obtain⟨z,hz,hz'⟩:=ukk hx hf hs e y
  exact⟨z,hz.trans hy,hz'⟩
 choose z hz hm using h
 let y:=fun i=>(z i).val
 obtain⟨V,hv,hv',hV⟩:=ukj y hm Finset.univ
 refine⟨V,span k (Set.range y),hv,hv',fg_span (Set.finite_range _),?_,?_⟩
 · have hh:φ ∘ y=b:=funext fun i=>(hφ (z i)).trans (hz i)
   rw[Submodule.map_span,←Set.range_comp,hh,b.span_eq]
 · apply span_le.mpr
   rintro _ ⟨i,rfl⟩
   refine⟨(z i).property,?_⟩
   obtain⟨m,h₁⟩:=hV i (Finset.mem_univ _)
   exact⟨m,fun t ht=>prod_mono le_rfl (uh9 ha V) (h₁ t ht)⟩
end
/- IrisSpecialDefect -/
section
variable{k D E F:Type} [Field k][Field D][Field E][Field F]
variable[Algebra k D][Algebra k E][Algebra k F][Algebra D E][IsScalarTower k D E]
variable{x:D}{s:E}{A U:Submodule k E}{B:Subalgebra k E}
variable{J:Submodule k F}{p d:ℕ}
theorem ukl{s:E}(hs:s∈B):
  a6w k s*B.toSubmodule≤B.toSubmodule:=by
 rw[ujm]
 apply sup_le le_rfl
 intro x hx
 obtain⟨y,hy,rfl⟩:=mem_span_singleton_mul.mp hx
 exact B.mul_mem hs hy
theorem residue(e:B →ₐ[k] F)(φ:E →ₗ[k] F)
  (hφ:∀z:B,φ z.val=e z)(hs:s∈B)
  (hu:U≤B.toSubmodule)(hi:∀y:B,y.val∈U→e y∈J)
  (hj:∀z∈J,e ⟨s,hs⟩*z∈J)(m:ℕ):
  (a6w k s^m*U).map φ≤J:=by
 induction m with
 | zero=>
  rw[pow_zero,one_mul]
  rintro _ ⟨y,hy,rfl⟩
  exact(hφ ⟨y,hu hy⟩).symm ▸ hi ⟨y,hu hy⟩ hy
 | succ m ih=>
  rw[pow_succ',mul_assoc,ujm,Submodule.map_sup]
  apply sup_le ih
  rintro _ ⟨y,hy,rfl⟩
  obtain⟨a,ha,rfl⟩:=mem_span_singleton_mul.mp hy
  let b:B:=⟨a,ujt (ukl hs) hu m ha⟩
  have hh:e b∈J:=by rw[←hφ];exact ih ⟨a,ha,rfl⟩
  change φ ((⟨s,hs⟩*b:B).val)∈J
  rw[hφ,map_mul]
  exact hj _ hh
variable[Module.Finite D E][Module.Finite k F]
theorem ujZ(hx:Transcendental k x)(ha:span D (A:Set E)= ⊤):
  ∃U:Submodule k E,U.FG∧U≤A∧finrank k U=finrank D E ∧
   Descent.Free k (algebraMap D E x) U (finrank D E):=by
 obtain⟨b,hb,_,hi⟩:=exists_fun_fin_finrank_span_eq D (A:Set E)
 have hn:finrank D E=finrank D (span D (A:Set E)):=by rw[ha,finrank_top]
 let u:=b ∘ Fin.cast hn
 have hu:LinearIndependent D u:=hi.comp _ (Fin.cast_injective _)
 refine⟨span k (Set.range u),fg_span (Set.finite_range _),?_,?_,?_⟩
 · exact span_le.mpr fun _ ⟨i,he⟩=>he ▸ hb _
 · rw[finrank_span_eq_card (hu.restrict_scalars' k),Fintype.card_fin]
 exact t7A hx hu (fun i=>subset_span (Set.mem_range_self _))
theorem uj3(hx:Transcendental k x)(hp:0<p)(a:k):
  algebraMap D E x^p-algebraMap k E a≠0:=by
 intro he
 have hh:Transcendental k (algebraMap D E x):=
  (transcendental_algebraMap_iff (algebraMap D E).injective).mpr hx
 apply hh
 exact⟨Polynomial.X^p-C a,X_pow_sub_C_ne_zero hp a,by simpa using he⟩
theorem Growth.defect(g:Growth A d)(hx:Transcendental k x)(hf:Fractions k D x)
  (gs:Growth (a6w k (algebraMap D E x)) (finrank D E))
  (hA:span D (A:Set E)= ⊤)(ha:A≤B.toSubmodule)
  (e:B →ₐ[k] F)(he:Function.Surjective e)
  (hs:algebraMap D E x∈B)(hp:0<p)(a:k)
  (h:e ⟨_,hs⟩^p=algebraMap k F a)
  (hi:∀y:B,y.val∈A→e y∈J)(hj:∀z∈J,e ⟨_,hs⟩*z∈J):
  finrank k F≤finrank k J+d:=by
 let s:=algebraMap D E x
 let S:=a6w k s
 let f:=s^p-algebraMap k E a
 obtain⟨φ,hφ⟩:=LinearMap.exists_extend (p:=B.toSubmodule) e.toLinearMap
 have he' (z:B):φ z.val=e z:=DFunLike.congr_fun hφ z
 obtain⟨U,hu,hU,hn,hfree⟩:=ujZ hx hA
 obtain⟨V,H,hv,hv',hh,hH,hM⟩:=uki hx hf hs e he g.unit φ he'
 let M:=B.toSubmodule⊓agE S (A*V) V gs.unit
 have h₁:S*M≤M:=le_inf ((prod_mono le_rfl inf_le_left).trans (ukl hs))
  ((prod_mono le_rfl inf_le_right).trans (ujB gs.unit _ _))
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
 have h₄:=g.ajE ht gs hp a rfl (uj3 hx hp a) hu hn hfree hU h₁ h₂ h₃
  hh hM hH hv hv' (fun _ h=>h.2)
 rw[←ujp hp] at h₄
 exact h₄.trans (Nat.add_le_add_right (finrank_mono
  (residue e φ he' hs (hU.trans ha) (fun z hz=>hi z (hU hz)) hj _)) _)
end
end ahk.Height
/- IrisSpecialSeeds -/
section
namespace ahk.Geo.Cut
open Module Submodule baw.baA abk.Geometry ahk.Height
open MvPolynomial (aeval)
abbrev Kt:=Generic 1
abbrev Kts:=Param Kt (Fin 1)
abbrev Rt:=MvPolynomial (Fin 4) Kt
abbrev Rts:=MvPolynomial (Fin 3) Kts
abbrev vt:R →ₐ[Ω] Rt:=dIt fAI Ω
def duo:(Fin 1 ⊕ Fin 1) ≃ Fin 2:=finSumFinEquiv
def dOt:(Fin 3 ⊕ Fin 1) ≃ Fin 4:=finSumFinEquiv
abbrev sy:MvPolynomial (Fin 1) Kt →ₐ[Kt] Rt:=aeval (swV dOt Kt)
abbrev st:MvPolynomial (Fin 2) Ω →ₐ[Ω] R:=aeval (swV slots Ω)
abbrev sv:Rt →ₐ[Kt] Rts:=dIt dOt Kt
theorem square(x:MvPolynomial (Fin 2) Ω):
  vt (st x)=sy (dIt duo Ω x):=by
 have he:vt.comp st=(sy.restrictScalars Ω).comp (dIt duo Ω):=by
  ext i:1
  rw[AlgHom.comp_apply,AlgHom.comp_apply,MvPolynomial.aeval_X]
  change vt (swV slots Ω i)=sy (dIt duo Ω (MvPolynomial.X i))
  fin_cases i
  · change dIt fAI Ω (MvPolynomial.X (fAI (.inl 3))) =
     sy (dIt duo Ω (MvPolynomial.X (duo (.inl 0))))
    rw[tTz,tTz,MvPolynomial.aeval_X]
    rfl
  · change dIt fAI Ω (swV fAI Ω 0)=sy (dIt duo Ω (swV duo Ω 0))
    rw[tTA,tTA,sy.commutes]
 exact DFunLike.congr_fun he x
variable{C:Ideal R}
theorem ujR(ht:gdy C 4)(hp:C.IsPrime)(h:lWr C= ⊥):
  independent dOt (C.map vt):=by
 apply bot_unique
 intro x hx
 change sy x∈C.map vt at hx
 obtain⟨a,b,ha,hb⟩:=uhw duo x
 have ha':st a∈C:=by
  have hc:=(hFc fAI hp (rY1 hp ht)).2
  rw[←hc,Ideal.mem_comap]
  change vt (st a)∈C.map vt
  rw[square,ha,map_mul]
  exact Ideal.mul_mem_right _ _ hx
 have he:a∈C.comap st:=ha'
 rw[show C.comap st= ⊥ from hFg h,Ideal.mem_bot] at he
 rw[he,map_zero] at ha
 exact Ideal.mem_bot.mpr (eq_zero_of_ne_zero_of_mul_right_eq_zero hb.ne_zero ha.symm)
end ahk.Geo.Cut
end
end
end
/- IrisSpecialCurve -/
noncomputable section
namespace ahk.Geo.Cut
set_option backward.isDefEq.respectTransparency false
open Module Submodule baw.baA abk.Geometry ahk.Height ahk.Descent
open baw (Cover ssR)
open ahk.Parameter
variable{E F:Type} [Field E][Field F]
variable[Algebra Kt E][Algebra Kts E][IsScalarTower Kt Kts E]
variable[Algebra Kt F]
variable{P:Ideal Rt}{h:Rt →ₐ[Kt] E}{g:Rts →ₐ[Kts] E}
variable{f:Rt →ₐ[Kt] F}{A:Submodule Kt Rt}{J:Submodule Kt F}{d p:ℕ}
theorem uj0(hc:∀x,g (sv x)=h x)(hg:Function.Surjective g):
  Cover ((standard (Fin 4) Kt).map h.toLinearMap):=by
 apply ssR
 intro x
 obtain⟨q,hq⟩:=hg x
 obtain⟨a,b,ha,hb⟩:=uhw dOt q
 have hn:h b≠0:=by rw[←hc];exact(hb.map g).ne_zero
 have he:h b*x=h a:=by rw[←hc,←hc];unfold sv;rw[ha,map_mul,hq,mul_comm]
 refine⟨a.totalDegree+b.totalDegree,h b,hn,?_,?_⟩
 · rw[←Submodule.map_pow,rPD]
   exact⟨_,(MvPolynomial.mem_restrictTotalDegree ..).mpr (Nat.le_add_left _ _),rfl⟩
 · rw[he,←Submodule.map_pow,rPD]
   exact⟨_,(MvPolynomial.mem_restrictTotalDegree ..).mpr (Nat.le_add_right _ _),rfl⟩
theorem bjr(hc:∀x,g (sv x)=h x):
  h (MvPolynomial.X 3)=algebraMap Kts E (parameter (0:Kt)):=by
 have he:=hc (swV dOt Kt 0)
 unfold sv at he
 rw[tTA,g.commutes] at he
 rw[parameter,map_zero,add_zero]
 exact he.symm
theorem ujW(hc:∀x,g (sv x)=h x):
  (j4Q Kt (swV dOt Kt 0)).map h.toLinearMap =
   Height.a6w Kt (algebraMap Kts E (parameter (0:Kt))):=by
 rw[←bjr hc,j4Q,Submodule.map_span,Height.a6w,Submodule.one_eq_span,
  ←Submodule.span_union]
 simp only[Set.image_insert_eq,Set.image_singleton,AlgHom.toLinearMap_apply,map_one]
 rfl
theorem ujV(hP:∀x,x∈P↔h x=0)(hd:dim P≤1)
  (hc:∀x,g (sv x)=h x)(hg:Function.Surjective g)
  (hn:mixed P (mWy Kt (swV dOt Kt))=finrank Kts E)
  [Module.Finite Kts E][Module.Finite Kt F]
  (hA:amg A)(ha:mixed P [A]=d)
  (hs:span Kts (A.map h.toLinearMap:Set E)= ⊤)
  (hf:Function.Surjective f)(hu:P≤RingHom.ker f)
  (hp:0<p)(a:Kt)(he:f (MvPolynomial.X 3)^p=algebraMap Kt F a)
  (hi:∀x∈A,f x∈J)(hj:∀z∈J,f (MvPolynomial.X 3)*z∈J):
  finrank Kt F≤finrank Kt J+d:=by
 let:Infinite Kt:=Infinite.of_injective _ (algebraMap Ω Kt).injective
 have hh:=uj0 hc hg
 have gA:=ui9 hP hd hh hA ha
 rw[uht] at hn
 have gS:=ui9 hP hd hh (m6V _) hn
 rw[ujW hc] at gS
 have hle:RingHom.ker h.rangeRestrict.toRingHom≤RingHom.ker f.toRingHom:=by
  intro x hx
  exact hu ((hP x).mpr (congrArg Subtype.val (show h.rangeRestrict x=0 from hx)))
 let e:=AlgHom.liftOfSurjective h.rangeRestrict h.rangeRestrict_surjective f hle
 have ep:=AlgHom.liftOfSurjective_surjective h.rangeRestrict h.rangeRestrict_surjective f hle hf
 have eq (x:Rt):e (h.rangeRestrict x)=f x:=AlgHom.liftOfSurjective_apply ..
 have hr:algebraMap Kts E (parameter (0:Kt))∈h.range:=
  ⟨_,bjr hc⟩
 have hy:e ⟨_,hr⟩=f (MvPolynomial.X 3):=by
  rw[←eq];congr 1;exact Subtype.ext (bjr hc).symm
 have ht:Fractions Kt Kts (parameter (0:Kt)):=by
  simpa only[src,Algebra.algebraMap_self_apply] using kuE (E:=Kts) (0:Kt)
 apply gA.defect (trans (0:Kt)) ht gS hs _ e ep hr hp a
 · rw[hy];exact he
 · rintro y ⟨x,hx,hxy⟩
   have hm:h.rangeRestrict x=y:=Subtype.ext hxy
   rw[←hm,eq]
   exact hi x hx
 · rw[hy];exact hj
 · rintro _ ⟨x,_,rfl⟩
   exact⟨x,rfl⟩
end ahk.Geo.Cut
end
/- IrisSpecialSpan -/
noncomputable section
namespace ahk.Geo.Cut
set_option backward.isDefEq.respectTransparency false
open Module Submodule baw.baA abk.Geometry ahk.Height ahk.Parameter
variable{k E A ι:Type} [Field k][Field E][Algebra k E][CommRing A]
variable{V:Submodule k E}
theorem uj1(g:MvPolynomial ι k →ₐ[k] E)(hg:Function.Surjective g)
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
theorem ukh(hp:C.IsPrime)(ht:gdy C 4)
  (hf:qqI C f₀)(hW:span (Generic 2) (f₀ '' (W:Set R))= ⊤)
  (hP:∀x,x∈C.map vt↔h x=0)
  (hc:∀x,g (sv x)=h x)(hg:Function.Surjective g):
  span Kts (((fyZ Kt vt W).map h.toLinearMap):Set E)= ⊤ := by
 let:Algebra Ω E:=((algebraMap Kt E).comp (algebraMap Ω Kt)).toAlgebra
 let:IsScalarTower Ω Kt E:=IsScalarTower.of_algebraMap_eq' rfl
 let:IsScalarTower Ω Kts E:=IsScalarTower.of_algebraMap_eq fun x=>by
  rw[IsScalarTower.algebraMap_apply Ω Kt E,IsScalarTower.algebraMap_apply Ω Kt Kts,
   ←IsScalarTower.algebraMap_apply Kt Kts E]
 let f:=(h.restrictScalars Ω).comp vt
 let dQK:=span Kts (((fyZ Kt vt W).map h.toLinearMap):Set E)
 have hv (x:R):f₀ x=0↔f x=0:=by
  have hh:=(hFc fAI hp (rY1 hp ht)).2
  rw[←hf.acv,←hh,Ideal.mem_comap]
  exact hP _
 have hs (i:Fin 2) (y:E) (hy:y∈dQK):f (swV slots Ω i)*y∈dQK:=by
  fin_cases i
  · change h (dIt fAI Ω (MvPolynomial.X (fAI (.inl 3))))*y∈dQK
    rw[tTz,bjr hc,←Algebra.smul_def]
    exact dQK.smul_mem _ hy
  · change h (dIt fAI Ω (swV fAI Ω 0))*y∈dQK
    rw[tTA,h.commutes,IsScalarTower.algebraMap_apply Kt Kts E,←Algebra.smul_def]
    exact dQK.smul_mem _ hy
 have hw (x:R) (hx:x∈W):f x∈dQK:=
  subset_span (show f x∈(fyZ Kt vt W).map h.toLinearMap from
   ⟨vt x,fyF Kt vt hx,rfl⟩)
 apply uj1 g hg f.toRingHom
 · intro x
   apply transfer hf.seed hv hs hw
   rw[hW];exact mem_top
 intro i
 refine⟨MvPolynomial.X (fAI (.inl (dOt (.inl i)))),?_⟩
 change h (dIt fAI Ω (MvPolynomial.X _))=_
 rw[tTz,←hc]
 unfold sv
 rw[tTz]
end ahk.Geo.Cut
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
/- IrisSpecialBlock -/
section
namespace ahk.Geo.Cut
open Module Submodule baw.baA abk.Geometry ahk.Height ahk.Descent
variable{E F:Type} [Field E][Field F][Algebra Ω E][Algebra Ω F]
variable[Algebra Kt E][Algebra Kt F][IsScalarTower Ω Kt E][IsScalarTower Ω Kt F]
variable[Module.Finite Kt E][Module.Finite Kt F]
variable{f:R →ₐ[Ω] E}{g:R →ₐ[Ω] F}{J:Ideal R}{p:ℕ}
theorem ujS(hf:Fibre J f)(hg:∀x,x∈J↔g x=0)
  (hp:0<p){a:Kt}(hs:g (MvPolynomial.X 3)^p=algebraMap Kt F a)
  (W:System):
  ∃V:Submodule Kt F,finrank Kt V≤p*finrank Kt ↥(span Kt (f '' (W:Set R))) ∧
   (∀x∈W,g x∈V)∧(∀z∈V,g (MvPolynomial.X 3)*z∈V):=by
 obtain⟨b,hb,hb',_⟩:=exists_fun_fin_finrank_span_eq Kt (f '' (W:Set R))
 choose u hu hu' using hb
 let B:=span Kt (Set.range (g ∘ u))
 let s:=g (MvPolynomial.X 3)
 let V:=seg Kt s p*B
 have hseg:Height.a6w Kt s*seg Kt s p≤ seg Kt s p:=by
  have h:=ujc hp s a
  rw[show s^p=_ from hs,sub_self,span_zero_singleton,sup_bot_eq] at h
  exact(shift _ _ _).trans h
 have hv (z:F) (hz:z∈V):s*z∈V:=by
  have hm:Height.a6w Kt s*V≤V:=by
   unfold V
   rw[←mul_assoc]
   exact prod_mono hseg le_rfl
  exact hm (mul_mem_mul (ujl Kt s) hz)
 refine⟨V,?_,?_,hv⟩
 · apply(ui6 (U:=B) (FG.of_finite) s p).trans
   apply Nat.mul_le_mul_left
   simpa only[Fintype.card_fin] using! finrank_range_le_card (R:=Kt) (g ∘ u)
 intro x hx
 have hv' (i:Fin 1) (z:F) (hz:z∈V):g (swV fza Ω i)*z∈V:=by
  rw[Subsingleton.elim i (0:Fin 1)]
  exact hv _ hz
 have hf' (i:Fin 1):f (swV fza Ω i) =
   algebraMap Kt E (anV Ω (Fin 1) (MvPolynomial.X i)):=by
  rw[Subsingleton.elim i (0:Fin 1)]
  exact hf.seed
 apply transfer hf' (fun y=>(hf.acv y).symm.trans (hg y)) hv' (A:=Set.range u)
 · rintro _ ⟨i,rfl⟩
   have hh:g (u i)∈B:=subset_span ⟨i,rfl⟩
   simpa using mul_mem_mul (uin Kt s hp) hh
 rw[←Set.range_comp,show f ∘ u=b from funext hu',hb']
 exact subset_span ⟨x,hx,rfl⟩
end ahk.Geo.Cut
end
/- IrisVaried -/
section
namespace ahk.Height
open Module Submodule baw baw.baA abk.Geometry
open MvPolynomial («X»)
variable{k R E σ:Type} [Field k][CommRing R][Field E][Algebra k R][Algebra k E]
theorem m7W(x:R):x∈j4Q k x:=subset_span (by simp)
theorem ukb{A:Submodule k R}(h:(1:R)∈A):Monotone (fun n:ℕ=>A^n):=by
 apply monotone_nat_of_le_succ
 intro n x hx
 rw[pow_succ]
 simpa using mul_mem_mul hx h
theorem uko(x:R){m n:ℕ}(h:m≤n):x^m∈(j4Q k x)^n:=
 ukb (m6V (K:=k) x).1 h ((j4Q k x).pow_mem_pow (m7W x) m)
theorem ptH(x:R){M:Submodule k R}{n:ℕ}(h:∀i≤n,x^i∈M):
  (j4Q k x)^n≤M:=by
 induction n generalizing M with
 | zero=>
  rw[pow_zero,Submodule.one_le]
  simpa only[pow_zero] using h 0 le_rfl
 | succ n ih=>
  rw[pow_succ]
  apply mul_le.mpr
  intro a ha
  have he:j4Q k x≤M.comap (LinearMap.mulLeft k a):=by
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
theorem ukp(x:R){A:Submodule k R}(hA:amg A)(hx:x∈A)
  {d:ℕ}(hd:0<d)(m:ℕ):
  ((j4Q k x)^d)^m≤A^d*(j4Q k (x^d))^m:=by
 rw[←pow_mul]
 apply ptH
 intro i hi
 have hu:i/d≤ m:=Nat.div_le_of_le_mul hi
 have hv:i%d≤d:=(Nat.mod_lt i hd).le
 have hs:=ukb hA.1 hv (A.pow_mem_pow hx (i%d))
 have hm:=uko (k:=k) (x^d) hu
 have hh:=mul_mem_mul hs hm
 rw[←pow_mul,←pow_add,Nat.mod_add_div] at hh
 exact hh
variable[Finite σ][Infinite k]{J:Ideal (MvPolynomial σ k)}
variable{U V:Submodule k (MvPolynomial σ k)}{f:MvPolynomial σ k →ₐ[k] E}
theorem scb(hu:amg U)(hv:amg V)(hd:dim J≤1)
  (hf:∀x,x∈J↔f x=0){r:ℕ}
  (h:∀m,Realize f f (U^m) ((standard σ k)^r*V^m)):
  mixed J [U]≤mixed J [V]:=by
 obtain⟨a,ha⟩:=uau hu hd
 obtain⟨b,hb⟩:=uau hv hd
 let A:=standard σ k
 have hA:=ptD σ k
 have hle (m:ℕ):
   col J (A^(a+b)*U^m)≤col J (A^(a+b+r)*V^m):=by
  have ht:Realize f f A A:=fun x hx=>⟨x,hx,rfl⟩
  rw[pow_add A (a+b) r,mul_assoc]
  exact((ht.pow _).mul (h m)).ugi hf hf ((hA.pow _).mul (hu.pow _))
   ((hA.pow _).mul ((hA.pow _).mul (hv.pow _))) (uiF _)
 have hh:=slope_mono (ha (a+b) (by omega)) (hb (a+b+r) (by omega)) hle
 unfold mixed
 exact_mod_cast hh
theorem uka(hd:dim J≤1)(hf:∀x,x∈J↔f x=0)
  {i j : σ} {d : ℕ} (hp : 0 < d) (he : f («X» i)^d = f («X» j)) :
  (d:ℚ)*mixed J [j4Q k («X» i)] ≤ mixed J [j4Q k («X» j)] := by
 rw[←hJv (l:=[]) (by simp[hEW]) hd (m6V _) d]
 apply scb ((m6V _).pow _) (m6V _) hd hf (r:=d)
 intro m x hx
 have ha:=ptD σ k
 have hi : «X» i ∈ standard σ k := by simp [standard,MvPolynomial.mem_restrictTotalDegree]
 have hh := ukp («X» i) ha hi hp m hx
 have hs:=Submodule.mem_map_of_mem (f:=f.toLinearMap) hh
 rw [Submodule.map_mul,Submodule.map_pow (M:=j4Q k ((«X» i)^d))] at hs
 have hm : (j4Q k ((«X» i)^d)).map f.toLinearMap = (j4Q k («X» j)).map f.toLinearMap := by
  simp[j4Q,Submodule.map_span,he]
 rw[hm,←Submodule.map_pow,←Submodule.map_mul] at hs
 exact hs
end ahk.Height
end
end
end
/- IrisSpecialGraph -/
noncomputable section
namespace ahk.Geo
set_option backward.isDefEq.respectTransparency false
section
open Module Submodule baw.baA abk.Geometry ahk.Height ahk.Parameter
open Cut
variable{C J:Ideal R}{W:System}{p:ℕ}
variable{E₀:Type} [Field E₀][Algebra Ω E₀][Algebra (Generic 2) E₀]
variable[IsScalarTower Ω (Generic 2) E₀]{f₀:R →ₐ[Ω] E₀}
variable{E:Type} [Field E][Algebra Ω E][Algebra (Generic 1) E]
variable[IsScalarTower Ω (Generic 1) E]{f:R →ₐ[Ω] E}
theorem Fibre.ukc(hf:Fibre J f)(hs:gdy J 3)
  (hp:0<p)(he:f (MvPolynomial.X 3)^p=f (MvPolynomial.X 4)):gdy J 4:=by
 intro c hc
 rw[hf.acv,map_sub,sub_eq_zero,←he] at hc
 apply(gdC hf.acv hs).pow hp
 rw[hc,show MvPolynomial.C c=algebraMap Ω R c from rfl,f.commutes]
 exact isAlgebraic_algebraMap c
theorem qqI.gbn (hf₀ : qqI C f₀) (hC : C.IsPrime) (hd : dim C = 2)
    (hi : lWr C = ⊥) (hW : amg W) (hz : span (Generic 2) (f₀ '' (W : Set R)) = ⊤)
    [Module.Finite (Generic 1) E] (hf : Fibre J f) (hJ : J.IsPrime) (hdJ : dim J = 1)
    (hs : gdy J 3) (hl : C ≤ J)
    (hp : 0 < p) (he : f (MvPolynomial.X 3)^p = f (MvPolynomial.X 4)) :
    (p:ℚ)*finrank (Generic 1) E ≤
    (p:ℚ)*finrank (Generic 1) ↥(span (Generic 1) (f '' (W : Set R))) + mixed C [T,W] := by
  let : Infinite Kt := Infinite.of_injective _ (algebraMap Ω Kt).injective
  have ht := hf.ukc hs hp he
  have ht' : gdy C 4 := fun c hc => ht c (hl hc)
  have hh : (p:ℚ)*finrank (Generic 1) E ≤ hGL J := by
    rw [← hf.degree,hGL,gdJ,rOM,ps9]
    exact uka hdJ.le hf.acv hp he
  let P := C.map vt
  let A := fyZ Kt vt W
  have hA : amg A := hW.rSJ Kt vt
  have hP : P.IsPrime := (hFc fAI hC (rY1 hC ht')).1
  have hdP : dim P = 1 := by
    have ht := hE9 fAI hC (rY1 hC ht')
    simpa only [hd,Fintype.card_fin,show (2:ℕ) = 1+1 by rfl,Nat.add_right_inj] using ht.symm
  have hdA : mixed C [T,W] = mixed P [A] :=
    sro hC ht' (by simpa [hEW] using hW) (by simp [hd])
  let d := (symbol P [A]).toNat
  have ha : mixed P [A] = d := by
    have hb := sxw (I:=P) (l:=[A]) (by simpa [hEW] using hA) hdP.le
    unfold mixed d
    rw [← Int.cast_natCast,Int.toNat_of_nonneg hb]
  apply uiy fAI hJ (rY1 hJ ht) (by simpa using hdJ)
  intro F _ _ _ _ _ φ ψ hφ hψ surj degJ
  rw [uhu] at degJ
  rw [hGL,degJ] at hh
  have hv : ψ (MvPolynomial.X 3)^p = algebraMap Kt F (anV Ω (Fin 1) (MvPolynomial.X 0)) := by
    have eq : φ (MvPolynomial.X 3)^p = φ (MvPolynomial.X 4) := by
      rw [← map_pow,← sub_eq_zero,← map_sub,← hφ,hf.acv,map_sub,map_pow,he,sub_self]
    change φ (MvPolynomial.X (fAI (.inl 3)))^p = φ (swV fAI Ω 0) at eq
    rw [← hψ,← hψ,tTz,tTA,ψ.commutes] at eq
    exact eq
  obtain ⟨V,hr,hw,hv'⟩ := ujS hf hφ hp (a:=anV Ω (Fin 1) (MvPolynomial.X 0))
    (by rw [← hψ];change ψ (dIt fAI Ω (MvPolynomial.X (fAI (.inl 3))))^p = _;
        rw [tTz];exact hv) W
  have hi' : ∀ x ∈ A, ψ x ∈ V := by
    suffices h : A ≤ V.comap ψ.toLinearMap from fun _ hx => h hx
    apply span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    change ψ (dIt fAI Ω x) ∈ V
    rw [hψ]
    exact hw _ hx
  have hj : ∀ z ∈ V, ψ (MvPolynomial.X 3)*z ∈ V := by
    intro z hz'
    have h := hv' z hz'
    change φ (MvPolynomial.X (fAI (.inl 3)))*z ∈ V at h
    rw [← hψ,tTz] at h
    exact h
  have hu : P ≤ RingHom.ker ψ := by
    rw [← mbN fAI hφ hψ]
    exact Ideal.map_mono hl
  apply uiy dOt hP (ujR ht' hC hi) (by simpa using hdP)
  intro E' _ _ _ _ _ h g hh' hg surj' degP
  have hw' := ukh hC ht' hf₀ hz hh' hg surj'
  have hc := ujV hh' hdP.le hg surj' degP hA ha hw' surj hu hp _ hv hi' hj
  rw [hdA,ha]
  exact hh.trans (by exact_mod_cast hc.trans (Nat.add_le_add_right hr d))
end
section
/- IrisGeoWeight -/
section
open Module baw baw.baA abk.Geometry
variable{J:Ideal R}{d w q:ℕ}
def frame(d w:ℕ):System:=ba8 slots Ω d w ![0,0]
theorem gdo(d w:ℕ):amg (frame d w):=fyC ..
theorem st0{a b c:ℕ}(hd:a+b+c≤d)(hw:b+2*c≤w):
  (MvPolynomial.X 0:R)^a*MvPolynomial.X 1^b*MvPolynomial.X 2^c∈frame d w:=by
 rw[MvPolynomial.X_pow_eq_monomial,MvPolynomial.X_pow_eq_monomial,
  MvPolynomial.X_pow_eq_monomial,MvPolynomial.monomial_mul_monomial,
  MvPolynomial.monomial_mul_monomial]
 apply(MvPolynomial.monomial_mem_restrictSupport _).mpr
 left
 let e:=Finsupp.single (0:Fin 5) a+Finsupp.single 1 b+Finsupp.single 2 c
 change e 0+e 1+e 2≤d∧e 1+2*e 2≤w∧ ∀i,e (rqv slots i)≤ ![0,0] i
 refine⟨by simpa[e] using hd,by simpa[e] using hw,?_⟩
 intro i
 fin_cases i
 · change e 3≤0
   simp[e]
 · change e 4≤0
   simp[e]
theorem st1{n m:ℕ}(hd:n*d≤ m*88024)(hw:n*w≤ m*28896):
  frame d w ^ n ≤ «Y» ^ m := by
 change _≤(ba8 slots Ω 88024 (2*14448) ![0,0])^m
 rw[hJg slots Dp]
 intro x hx
 exact hJf slots hd hw (by intro i;fin_cases i<;>simp) (dJ7 slots hx)
theorem ujX(h:dim J≤1){n m:ℕ}
  (hd:n*d≤ m*88024)(hw:n*w≤ m*28896):
  n*mixed J [frame d w] ≤ m*mixed J [«Y»] := by
 have hl:hEW ([]:List System):=by simp[hEW]
 have hy : amg «Y» := fyC ..
 have hh:=hJu hl h ((gdo d w).pow n) (hy.pow m) (st1 hd hw)
 rw[hJv hl h (gdo d w),hJv hl h hy] at hh
 exact hh
theorem m6k(h:dim J≤1)(hd:d≤q)(hw:88024*w≤28896*q):
  mixed J [frame d w]≤q*hGH J:=by
 have hh:=ujX (d:=d) (w:=w) (n:=88024) (m:=q) h (by omega) (by omega)
 unfold hGH
 norm_num at hh
 linarith
end
/- IrisSpecialFill -/
section
open Module Submodule baw baw.baA abk.Geometry ahk.Height
variable{C J:Ideal R}{d w r p:ℕ}
variable{E:Type} [Field E][Algebra Ω E][Algebra (Generic 1) E]
variable[IsScalarTower Ω (Generic 1) E]{f:R →ₐ[Ω] E}
def afd(f:R →ₐ[Ω] E)(d w:ℕ):=fyZ (Generic 1) f (frame d w)
theorem ujY{d' w':ℕ}(hd:d≤d')(hw:w≤w'):frame d w≤frame d' w':=
 hJf slots hd hw (fun _=>le_rfl)
theorem qq2{d' w':ℕ}(hd:d≤d')(hw:w≤w'):
  afd f d w≤afd f d' w':=
 span_mono (Set.image_mono (show(frame d w:Set R)⊆frame d' w' from ujY hd hw))
theorem uj5(f:R →ₐ[Ω] E)(d w:ℕ):
  afd f d w*afd f 1 2≤afd f (d+1) (w+2):=by
 unfold afd
 rw[←ugM]
 have hh:frame d w*frame 1 2≤frame (d+1) (w+2):=by
  apply mul_le.mpr
  intro a ha b hb
  apply hJf slots le_rfl le_rfl _ (tSW slots ha hb)
  intro i;fin_cases i<;>decide
 exact span_mono (Set.image_mono (show(_:Set R)⊆_ from hh))
theorem uj6(f:R →ₐ[Ω] E)(d w:ℕ):(1:E)∈afd f d w:=
 (amg.rSJ (Generic 1) f (gdo d w)).1
theorem uj7(f:R →ₐ[Ω] E)(i:Fin 3):
  f (MvPolynomial.X (slots (.inl i)))∈afd f 1 2:=by
 apply fyF
 fin_cases i
 · simpa only[pow_one,pow_zero,mul_one] using!
    (st0 (d:=1) (w:=2) (a:=1) (b:=0) (c:=0) Dp Dp)
 · simpa only[pow_one,pow_zero,mul_one,one_mul] using!
    (st0 (d:=1) (w:=2) (a:=0) (b:=1) (c:=0) Dp Dp)
 · simpa only[pow_one,pow_zero,mul_one,one_mul] using!
    (st0 (d:=1) (w:=2) (a:=0) (b:=0) (c:=1) Dp Dp)
theorem Fibre.aAn(hf:Fibre J f)(he:f (MvPolynomial.X 3)^p=f (MvPolynomial.X 4))
  (h:afd f (d+1) (w+2)≤afd f d w):
  afd f d w= ⊤ := by
 let v:= ![f (MvPolynomial.X 0),f (MvPolynomial.X 1),f (MvPolynomial.X 2),f (MvPolynomial.X 4)]
 let g:=MvPolynomial.aeval (R:=Generic 1) v
 have hh (q:MvPolynomial (Fin 4) (Generic 1)):g q∈afd f d w:=by
  induction q using MvPolynomial.induction_on with
  | C c=>
   rw[show MvPolynomial.C c=algebraMap (Generic 1) _ c from rfl,g.commutes,
    Algebra.algebraMap_eq_smul_one]
   exact smul_mem _ _ (uj6 f d w)
  | add q u hq hu=>
   rw[map_add];exact add_mem hq hu
  | mul_X q i hq=>
   rw[map_mul,show g (MvPolynomial.X i)=v i from MvPolynomial.aeval_X v i]
   fin_cases i
   · exact h (uj5 f d w (mul_mem_mul hq (uj7 f 0)))
   · exact h (uj5 f d w (mul_mem_mul hq (uj7 f 1)))
   · exact h (uj5 f d w (mul_mem_mul hq (uj7 f 2)))
   · change g q*f (MvPolynomial.X 4)∈_
     rw[←he,hf.seed,←map_pow,mul_comm,←Algebra.smul_def]
     exact smul_mem _ _ hq
 apply top_unique
 intro x _
 obtain⟨q,rfl⟩:=hf.full x
 exact hh q
variable[Module.Finite (Generic 1) E]
theorem Fibre.fill(hf:Fibre J f)(he:f (MvPolynomial.X 3)^p=f (MvPolynomial.X 4))
  (h:finrank (Generic 1) E≤finrank (Generic 1) (afd f d w)+r):
  afd f (d+r) (w+2*r)= ⊤ := by
 induction r generalizing d w with
 | zero=>
  rw[Nat.add_zero] at h
  rw[Nat.add_zero,Nat.mul_zero,Nat.add_zero]
  apply Submodule.eq_of_le_of_finrank_eq le_top
  rw[finrank_top]
  exact le_antisymm (Submodule.finrank_le _) h
 | succ r ih=>
  rcases (qq2 (f:=f) (d:=d) (w:=w) (d':=d+1) (w':=w+2) (by omega) (by omega)).lt_or_eq with
   ht|ht
  · have hr:=Submodule.finrank_lt_finrank_of_lt ht
    rw[show d+r.succ=(d+1)+r by omega,show w+2*r.succ=(w+2)+2*r by omega]
    exact ih (by omega)
  apply top_unique
  exact(hf.aAn he ht.ge).ge.trans (qq2 (by omega) (by omega))
end
end
end ahk.Geo
end
/- IrisGeoJet -/
noncomputable section
namespace ahk.Geo
set_option backward.isDefEq.respectTransparency false
section
open Module baw.baA abk.Geometry ahk.avW
open MvPolynomial (aeval)
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open bd8.dTf (dTg geX)
open bd8.dTh (dTi ge9)
variable{J:Ideal R}{E:Type} [Field E][Algebra Ω E]
variable{f:R →ₐ[Ω] E}{w:K}{G:a5j}{Γ t:Finset K}{h:ℕ}
theorem m6l(f:R →ₐ[Ω] E)(s:dTg)(m:Fin 3 →₀ ℕ)
  (hm:m∈ghP.aae.Slice s):
  avW.value (jet f (pick s)) m∈(frame s.1 s.2.2.2).map f.toLinearMap:=by
 obtain⟨h₂,h₁,hi,hd⟩:=hm
 refine⟨_,st0 hd hi,?_⟩
 rw[AlgHom.toLinearMap_apply,map_mul,map_mul,map_pow,map_pow,map_pow,avW.value]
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
theorem qrz(hd:dim J≤1):mixed J [U]≤hGH J:=by
 have hl:U≤frame 1 0:=by
  apply Submodule.span_le.mpr
  rintro _ (rfl|h)
  · exact(gdo ..).1
  · rw[Set.mem_singleton_iff] at h
    rw[h]
    change MvPolynomial.X 0∈frame 1 0
    simpa only[pow_one,pow_zero,mul_one] using
     (st0 (d:=1) (w:=0) (a:=1) (b:=0) (c:=0) Dp Dp)
 have hh:=hJu (l:=[]) (by simp[hEW]) hd (m6V _) (gdo ..) hl
 exact hh.trans (by simpa using m6k (d:=1) (w:=0) (q:=1) hd Dp Dp)
variable[Algebra (Generic 1) E][IsScalarTower Ω (Generic 1) E][Module.Finite (Generic 1) E]
theorem Fibre.direct(hf:Fibre J f)(hd:dim J≤1)(hu:gdy J 0)
  (hz:On G w J Γ)(p:Packet G w t h)(hl:980≤h)(hh:h≤5433)(hΓ:Γ⊆t)
  (hn:gdJ J<bb9){s:dTg}(hch:geX s)(hp:1≤ s.1)
  (heps:1000*dTi 178363 (131071+h) s<129*bb9){q:ℕ}
  (hD:s.1≤q)(hW:88024*s.2.2.2≤28896*q)
  (hspan:∀p,aeval (R:=Generic 1) (jet f (pick s)) p ∈
   space (Generic 1) (jet f (pick s)) (ghP.aae.Slice s)):
  (10000:ℚ)*Γ.card≤(ge9 178363 (131071+h) s:ℚ)*(q*hGH J):=
 (hf.rTJ hd hu hz p hl hh hΓ hn hch hp heps (gdo ..) (m6l f s) hspan).trans
  (mul_le_mul_of_nonneg_left (m6k hd hD hW) (Nat.cast_nonneg _))
end
section
/- IrisSpecialSlice -/
section
open Module Submodule baw baw.baA abk.Geometry ahk.avW
open bd8.dTf (dTg geX)
def bio(d w:ℕ):dTg:=(d,w,w/2,w)
variable{d w:ℕ}
variable{E:Type} [Field E][Algebra Ω E][Algebra (Generic 1) E]
variable[IsScalarTower Ω (Generic 1) E]{f:R →ₐ[Ω] E}
theorem qqN(h:w≤d):geX (bio d w):=by
 simp only[geX,bio]
 omega
theorem uj4(m:Fin 5 →₀ ℕ)(hm:m∈box slots d w ![0,0]):
  m=Finsupp.single 0 (m 0)+Finsupp.single 1 (m 1)+Finsupp.single 2 (m 2):=by
 have h₃:m 3=0:=Nat.eq_zero_of_le_zero (hm.2.2 0)
 have h₄:m 4=0:=Nat.eq_zero_of_le_zero (hm.2.2 1)
 ext i
 fin_cases i<;>simp[h₃,h₄]
theorem ujT(f:R →ₐ[Ω] E)(m:Fin 5 →₀ ℕ)(hm:m∈box slots d w ![0,0]):
  f (MvPolynomial.monomial m 1) ∈
   value (jet f (pick (bio d w))) '' ghP.aae.Slice (bio d w):=by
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
  exact congrArg (fun m=>MvPolynomial.monomial m (1:Ω)) (uj4 m hm)
 refine⟨u,?_,?_⟩
 · change u 2≤w/2∧u 1+u 2≤w∧u 1+2*u 2≤w∧u 0+u 1+u 2≤d
   simp[u]
   omega
 rw[he,map_mul,map_mul,map_pow,map_pow,map_pow,value]
 have hv:jet f (pick (bio d w)) 1^b=f (MvPolynomial.X 1)^b:=by
  by_cases hh:1≤w
  · simp[jet,pick,bio,hh]
  · rw[show b=0 from by omega,pow_zero,pow_zero]
 have hw':jet f (pick (bio d w)) 2^c=f (MvPolynomial.X 2)^c:=by
  by_cases hh:1≤w/2
  · simp[jet,pick,bio,hh]
  · rw[show c=0 from by omega,pow_zero,pow_zero]
 rw[show u 0=a by simp[u],show u 1=b by simp[u],show u 2=c by simp[u],hv,hw']
 rfl
theorem qq1(f:R →ₐ[Ω] E)(d w:ℕ):
  afd f d w≤ space (Generic 1) (jet f (pick (bio d w))) (ghP.aae.Slice (bio d w)):=by
 rw[afd,frame,ba8,MvPolynomial.restrictSupport_eq_span,ugQ]
 apply span_mono
 rintro _ ⟨_,⟨m,hm,rfl⟩,rfl⟩
 exact ujT f _ hm
end
/- IrisSpecialMixed -/
section
open Module Submodule baw baw.baA abk.Geometry ahk.Height
variable{C J:Ideal R}{d w r p:ℕ}{D:ℚ}{l:List System}
theorem uj8(hl:hEW l)(hd:dim J≤l.length+1)
  (hD:(d:ℚ)≤D)(hw:88024*(w:ℚ)≤28896*D):
  mixed J (frame d w :: l) ≤ D * (mixed J («Y» :: l) / 88024) := by
 have hy : amg «Y» := fyC ..
 have hn:=gdM (hl.cons hy) hd
 have hh (n m:ℕ) (h₁:n*d≤ m*88024) (h₂:n*w≤ m*28896):
   n*mixed J (frame d w :: l) ≤ m*mixed J («Y» :: l) := by
  have ht:=hJu hl hd ((gdo d w).pow n) (hy.pow m) (st1 h₁ h₂)
  rw[hJv hl hd (gdo d w),hJv hl hd hy] at ht
  exact ht
 rcases le_total (88024*w) (28896*d) with h|h
 · have he:=hh 88024 d (by omega) (by omega)
   norm_num at he
   linarith only[he,mul_le_mul_of_nonneg_right hD hn]
 · have he:=hh 28896 w (by omega) (by omega)
   norm_num at he
   linarith only[he,mul_le_mul_of_nonneg_right hw hn]
theorem qq4(hd:dim J≤1)
  (hD:(d:ℚ)≤D)(hw:88024*(w:ℚ)≤28896*D):
  mixed J [frame d w]≤D*hGH J:=
 uj8 (l:=[]) (by simp[hEW]) hd hD hw
theorem uj9(hd:dim C≤2)
  (hD:(d:ℚ)≤D)(hw:88024*(w:ℚ)≤28896*D):
  mixed C [T,frame d w]≤D*hF3 C:=by
 have hl:hEW [T]:=by simpa[hEW] using (show amg T from fyC ..)
 rw[←ptn (hl.cons (gdo d w)) hd (List.Perm.swap _ _ _)]
 exact uj8 hl hd hD hw
variable{E₀:Type} [Field E₀][Algebra Ω E₀][Algebra (Generic 2) E₀]
variable[IsScalarTower Ω (Generic 2) E₀]{f₀:R →ₐ[Ω] E₀}
variable{E:Type} [Field E][Algebra Ω E][Algebra (Generic 1) E]
variable[IsScalarTower Ω (Generic 1) E][Module.Finite (Generic 1) E]{f:R →ₐ[Ω] E}
theorem qqI.mMF(hf₀:qqI C f₀){δ:ℚ}(hδ:δ=101/100∨(δ=1∧D≤600))(hC:C.IsPrime)(hd:dim C=2)
  (hi:lWr C= ⊥)(hz:span (Generic 2) (f₀ '' (frame d w:Set R))= ⊤)
  (hD:(d:ℚ)≤D)(hw:88024*(w:ℚ)≤28896*D)(hH:hF3 C≤3490000)
  (hf:Fibre J f)(hJ:J.IsPrime)(hdJ:dim J=1)
  (hs:gdy J 3)(hl:C≤J)
  (he:f (MvPolynomial.X 3)^bb9=f (MvPolynomial.X 4)):
  ∃d' w':ℕ,d≤d'∧(d':ℚ)≤δ*D∧88024*(w':ℚ)≤28896*(δ*D) ∧
   afd f d' w'= ⊤ := by
 have h:=hf₀.gbn hC hd hi (gdo ..) hz hf hJ hdJ hs hl Dp he
 let n:=finrank (Generic 1) E
 let m:=finrank (Generic 1) (afd f d w)
 let r:=n-m
 have hm:m≤n:=Submodule.finrank_le _
 have h₀:=(Nat.cast_nonneg d).trans hD
 have hr:2130706433*(r:ℚ)≤D*3490000:=by
  have h₁:=(uj9 hd.le hD hw).trans (mul_le_mul_of_nonneg_left hH h₀)
  change (↑bb9:ℚ)*n≤ ↑bb9*m+mixed C [T,frame d w] at h
  norm_num[bb9] at h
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
end ahk.Geo
end
/- IrisPriceJet -/
noncomputable section
namespace ahk.Geo
set_option backward.isDefEq.respectTransparency false
open Module Submodule baw baw.baA abk.Geometry ahk.avW ahk.Dual
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open bd8.dTf (dTg geX)
open bd8.dTh (dTi ge9)
structure ujQ(P:Phase) (h:ℕ):Prop where
 low:980≤h
 high:h≤5433
 value:9920+h≤P.L₀
 jet:88024*(9920+h)+122920*28896≤88024*P.L
 qqS:2*(131071+h)≤P.L₂
variable{P:Phase}{h:ℕ}{d w:ℕ}{D x:ℚ}
theorem ukm(hl:980≤h)(hh:h≤1514):ujQ Dual.first h:=by
 constructor<;>(try simp only[Dual.first])<;>omega
theorem ukn(hl:1515≤h)(hh:h≤5433):ujQ Dual.second h:=by
 constructor<;>(try simp only[Dual.second])<;>omega
theorem ujQ.qqZ(ht:ujQ P h){s:dTg}(hs:s.2.1≤ s.1)
  (hd:(s.1:ℚ)≤D)(hw:88024*(s.2.1:ℚ)≤28896*D):
  (dTi 178363 (131071+h) s:ℚ)≤ max 18720360 (P.L*D):=by
 apply(bd8.dTh.dTj hs ht.low ht.high).trans
 apply max_le_max le_rfl
 have hn:=(Nat.cast_nonneg _).trans hd
 have hk:88024*(9920+(h:ℚ))+122920*28896≤88024*P.L:=by exact_mod_cast ht.jet
 linarith only[mul_le_mul_of_nonneg_right hk hn,
  mul_le_mul_of_nonneg_left hd (show(0:ℚ)≤9920+h by positivity),hw]
variable{J:Ideal R}{E:Type} [Field E][Algebra Ω E][Algebra (Generic 1) E]
variable[IsScalarTower Ω (Generic 1) E][Module.Finite (Generic 1) E]
variable{f:R →ₐ[Ω] E}{b:K}{G:a5j}{Γ t:Finset K}
theorem Fibre.atw(hf:Fibre J f)(hd:dim J≤1)(hu:gdy J 0)
  (hz:On G b J Γ)(p:Packet G b t h)(ht:ujQ P h)(hΓ:Γ⊆t)
  (hn:gdJ J<bb9){s:dTg}(hch:geX s)(hp:1≤ s.1)
  (hx:(dTi 178363 (131071+h) s:ℚ)≤ max 18720360 x){W:System}(hW:amg W)
  (hw:∀m∈ghP.aae.Slice s,avW.value (jet f (pick s)) m∈W.map f.toLinearMap)
  (hspan:∀q,MvPolynomial.aeval (R:=Generic 1) (jet f (pick s)) q ∈
   space (Generic 1) (jet f (pick s)) (ghP.aae.Slice s)):
  a5d x*Γ.card≤mixed J [W]:=by
 have h₀:=gdM (I:=J) (l:=[W]) (by simpa[hEW] using hW) hd
 rcases (m7S x).eq_or_lt with he|he
 · rw[←he,zero_mul];exact h₀
 rcases le_max_iff.mp hx with hx|hx
 · have hl:dTi 178363 (131071+h) s≤18720360:=by exact_mod_cast hx
   obtain⟨hl,hk⟩:=ghP.Curve.mWI hl
   have hh:=hf.rTJ hd hu hz p ht.low ht.high hΓ hn hch hp hl hW hw hspan
   have hg:(ge9 178363 (131071+h) s:ℚ)≤89000:=by exact_mod_cast hk
   have hc:a5d x≤10/89:=min_le_left _ _
   linarith only[mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_right hg h₀)) he.le,
    mul_le_mul_of_nonneg_right hc h₀]
 have hh:=hf.rTJ hd hu hz p ht.low ht.high hΓ hn hch hp (qqL hx he) hW hw hspan
 have hc:=ukf hx he
 linarith only[mul_le_mul_of_nonneg_left hh he.le,mul_le_mul_of_nonneg_right hc h₀]
theorem Fibre.uj2(hf:Fibre J f)(hd:dim J≤1)(hu:gdy J 0)
  (hz:On G b J Γ)(p:Packet G b t h)(ht:ujQ P h)(hΓ:Γ⊆t)
  (hn:gdJ J<bb9)(hp:1≤d)(hD:(d:ℚ)≤D)(hw:88024*(w:ℚ)≤28896*D)
  (hspan:afd f d w= ⊤):
  a5d (P.L*D)*Γ.card≤D*hGH J:=by
 have h₀:=(Nat.cast_nonneg _).trans hD
 let n:=max d w
 have hx:(n:ℚ)≤D:=by
  rw[show n=max d w from rfl,Nat.cast_max]
  exact max_le hD (by linarith only[hw,h₀])
 have hs:afd f n w= ⊤ :=
  top_unique (hspan.ge.trans (qq2 (le_max_left _ _) le_rfl))
 apply le_trans _ (qq4 hd hx hw)
 have hh:geX (bio n w):=qqN (le_max_right _ _)
 apply hf.atw hd hu hz p ht hΓ hn hh (hp.trans (le_max_left _ _))
  (ht.qqZ hh.2.1 hx hw) (gdo n w) (m6l f (bio n w))
 intro q
 exact qq1 f n w (hs.ge mem_top)
end ahk.Geo
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
/- IrisGeoDispatch -/
section
namespace ahk.Geo
open Module Submodule baw baw.baA abk.Geometry
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
variable{C J:Ideal R}{u:R}{n h:ℕ}{L:List (Ideal R)}
variable{b:K}{G:a5j}{Γ t:Finset K}
def sr8(G:a5j)(b:K)(J:Ideal R)(z:K):Prop:=
 ∀a∈J,MvPolynomial.aeval (point G b z) a=0
def sxz(G:a5j)(b:K)(Γ:Finset K)(J:Ideal R):=
 Γ.filter (sr8 G b J)
theorem gie(G:a5j)(b:K)(Γ:Finset K)(J:Ideal R):
  sxz G b Γ J⊆Γ:=Finset.filter_subset _ _
theorem gic(G:a5j)(b:K)(Γ:Finset K)(J:Ideal R):
  On G b J (sxz G b Γ J):=fun _ hz=>(Finset.mem_filter.mp hz).2
theorem stg(hd:Divisor C u n L)(hp:C.IsPrime)(he:dim C=n+1)
  (hu:u∉C)(hj:J.IsPrime)(hc:C≤J)(hx:u∈J):
  ∃A∈L,A≤J:=by
 have h₁:C⊔Ideal.span {u}≤J:=sup_le hc (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx))
 obtain⟨A,hA,hj'⟩:=Ideal.exists_minimalPrimes_le h₁
 have h₂:dim A+1=dim C:=MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hu hA
 exact⟨A,hd.full A hA.isPrime (le_sup_left.trans hA.le)
  (hA.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self u))) (by omega),hj'⟩
theorem su5{ι:Type}{s:List ι}{f:ι→Finset K}{agx:ι→ℚ}
  (hc:∀z∈Γ, ∃a∈s,z∈f a){x:ℚ}(hx:0≤x)
  (h:∀a∈s,x*(f a).card≤agx a):
  x*Γ.card≤(s.map agx).sum:=by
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
theorem ggx(hd:Divisor C u n L)(hp:C.IsPrime)(he:dim C=n+1)
  (hu:u∉C)(hg:On G b C Γ)(hz:∀z∈Γ,MvPolynomial.aeval (point G b z) u=0)
  {x:ℚ}(hx:0≤x){agx:Ideal R→ℚ}
  (h:∀J∈L, ∀Γ'⊆Γ,On G b J Γ'→x*(Γ':Finset K).card≤agx J):
  x*Γ.card≤(L.map agx).sum:=by
 apply su5 (f:=sxz G b Γ) _ hx (fun J hj=>h J hj _ (gie ..) (gic G b Γ J))
 intro z hzg
 let e:=MvPolynomial.aeval (R:=Ω) (point G b z)
 obtain⟨A,ha,ha'⟩:=stg hd hp he hu (RingHom.ker_isPrime e) (fun _ hy=>hg z hzg _ hy) (hz z hzg)
 exact⟨A,ha,Finset.mem_filter.mpr ⟨hzg,fun a hm=>ha' hm⟩⟩
end ahk.Geo
end
/- IrisSeedRank -/
section
namespace ahk.Height
open Module Submodule baw.baA abk.Geometry ahk.Parameter
open MvPolynomial («X» aeval)
variable{D E Ω ι:Type} [Field D][Field E][Field Ω][Algebra D E]
theorem ukd[Module.Finite D E](α:E):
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
variable[Infinite Ω][Algebra Ω E][Algebra (ma3 Ω) E]
variable[IsScalarTower Ω (ma3 Ω) E][Module.Finite (ma3 Ω) E]
variable{v:Fin 4→E}{α:E}{w:Ω}
theorem mnd(hv:v= ![0,α,0,src E w])
  (hd:dim (RingHom.ker (aeval (R:=Ω) v))≤1):
  mixed (RingHom.ker (aeval (R:=Ω) v)) [j4Q Ω («X» 3 : MvPolynomial (Fin 4) Ω)] ≤
   (minpoly (ma3 Ω) α).natDegree:=by
 rw[bdR (y:=![0,α,0]) w hv hd]
 exact Nat.cast_le.mpr (ukd α)
theorem hOt{J:Ideal (MvPolynomial (Fin 4) Ω)}{z:ι→Fin 4→Ω}{u:Finset ι}
  {d:ℕ}(hp:J.IsPrime)(hd:dim J≤1)
  (hi:Function.Injective z)(hu:∀i∈u, ∀f∈J,aeval (z i) f=0)
  (hz:∀i∈u,z i 1=z i 3^d)
  (hn : «X» 1 - «X» 3 ^ d ∉ J) :
  (u.card : ℚ) ≤ mixed J [j4Q Ω («X» 1)] + d * mixed J [j4Q Ω («X» 3)] := by
 let U := j4Q Ω («X» 1 : MvPolynomial (Fin 4) Ω)
 let S := j4Q Ω («X» 3 : MvPolynomial (Fin 4) Ω)
 have hU:amg U:=m6V _
 have hS:amg S:=m6V _
 have hx : «X» 1 - «X» 3 ^ d ∈ U*S^d := by
  apply sub_mem
  · have h₁ : «X» 1 ∈ U := subset_span (by simp)
    simpa only[mul_one] using mul_mem_mul h₁ (hS.pow d).1
  · have h₃ : «X» 3 ∈ S := subset_span (by simp)
    simpa only[one_mul] using mul_mem_mul hU.1 (S.pow_mem_pow h₃ d)
 have hh:=ska hp hd (hU.mul (hS.pow d)) hn hx hi hu (fun i hi=>by
  rw[map_sub,map_pow,MvPolynomial.aeval_X,MvPolynomial.aeval_X,hz i hi,sub_self])
 have hl:hEW ([]:List (Submodule Ω (MvPolynomial (Fin 4) Ω))):=by simp[hEW]
 rw[ptm hl hd hU (hS.pow d),hJv hl hd hS] at hh
 exact hh
end ahk.Height
end
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
/- IrisPlaneDegree -/
noncomputable section
section
open Polynomial Finset
section
open scoped Polynomial.Bivariate
namespace ahk.Plane
section
variable{k:Type*} [Field k]{F G:k[X][Y]}{x y d w i j:ℕ}
def aba:k[X][Y] →+* k[X][Y]:=
 eval₂RingHom (mapRingHom C) (C («X» : k[X]) * «X»)
def total(F:k[X][Y]):ℕ:=(aba F).natDegree
theorem ulp(F:k[X][Y])(t j:ℕ):
  ((aba F).coeff t).coeff j =
   if j≤t then (F.coeff j).coeff (t-j) else 0:=by
 induction F using Polynomial.induction_on' with
 | add p q hp hq=>
  simp only[map_add,coeff_add,hp,hq]
  split<;>simp
 | monomial n p=>
  change ((eval₂ (mapRingHom C) (C («X» : k[X]) * «X») (monomial n p)).coeff t).coeff j = _
  rw[eval₂_monomial,mul_pow,←mul_assoc,coeff_mul_X_pow']
  rw[coeff_monomial,Finsupp.single_apply]
  rw[show(mapRingHom (C:k →+* k[X])) p=p.map C by rfl,←C_pow]
  by_cases hnj:n=j
  · subst j
    rw[ite_eq_left (rfl:n=n)]
    by_cases hnt:n≤t
    · rw[ite_eq_left hnt,ite_eq_left hnt,coeff_mul_C,coeff_map,coeff_C_mul,
       coeff_X_pow,ite_eq_left rfl,mul_one]
    · rw[ite_eq_right hnt,ite_eq_right hnt,coeff_zero]
  · rw[ite_eq_right hnj,coeff_zero,ite_self]
    by_cases hnt:n≤t
    · rw[ite_eq_left hnt,coeff_mul_C,coeff_map,coeff_C_mul,coeff_X_pow,
       ite_eq_right (Ne.symm hnj),mul_zero]
    · rw[ite_eq_right hnt,coeff_zero]
theorem ulr(F:k[X][Y])(i j:ℕ):
  ((aba F).coeff (i+j)).coeff j=(F.coeff j).coeff i:=by
 simp[ulp]
theorem ulq(hF:F≠0):aba F≠0:=by
 intro h
 apply hF
 ext i j
 rw[←ulr,h]
 simp
theorem nzT(hF:F≠0)(hG:G≠0):
  total (F*G)=total F+total G:=by
 unfold total
 rw[map_mul,natDegree_mul (ulq hF) (ulq hG)]
theorem uly(F G:k[X][Y]):total (F*G)≤total F+total G:=by
 unfold total
 rw[map_mul]
 exact natDegree_mul_le
theorem ulA(F G:k[X][Y]):total (F-G)≤ max (total F) (total G):=by
 unfold total
 rw[map_sub]
 exact natDegree_sub_le _ _
theorem ulx:total F≤x↔
  ∀i j,x< i+j→(F.coeff j).coeff i=0:=by
 constructor
 · intro h i j hij
   rw[←ulr,coeff_eq_zero_of_natDegree_lt (h.trans_lt hij),coeff_zero]
 · intro h
   apply natDegree_le_iff_coeff_eq_zero.mpr
   intro t ht
   ext j
   rw[ulp,coeff_zero]
   split
   · exact h _ _ (by omega)
   · rfl
theorem ukv(h:total F≤x)(hj:F.coeff j≠0):
  (F.coeff j).natDegree+j≤x:=by
 by_contra! hlt
 have hz:=ulx.mp h _ _ hlt
 rw[coeff_natDegree] at hz
 exact(leadingCoeff_ne_zero.mpr hj) hz
theorem ulB(F:k[X][Y]):F.natDegree≤total F:=by
 by_cases hf:F=0
 · simp[hf]
 have h:=ukv (le_refl (total F))
  (show F.coeff F.natDegree≠0 by simpa using leadingCoeff_ne_zero.mpr hf)
 omega
def Box(F:k[X][Y])(d w:ℕ):Prop:=total F≤d∧F.natDegree≤w
theorem Box.coeff_zero(h:Box F d w)(hi:d< i+j∨w<j):
  (F.coeff j).coeff i=0:=by
 rcases hi with h₁|h₁
 · exact ulx.mp h.1 i j h₁
 · rw[coeff_eq_zero_of_natDegree_lt (h.2.trans_lt h₁),Polynomial.coeff_zero]
theorem Box.of_coeff(h:∀i j,d< i+j∨w<j→(F.coeff j).coeff i=0):
  Box F d w:=by
 refine⟨ulx.mpr (fun i j hij=>h i j (.inl hij)),?_⟩
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro j hj
 ext i
 exact(h i j (.inr hj)).trans (Polynomial.coeff_zero _).symm
theorem Box.mul(hF:Box F d w)(hG:Box G x y):Box (F*G) (d+x) (w+y):=
 ⟨(uly F G).trans (Nat.add_le_add hF.1 hG.1),
  natDegree_mul_le.trans (Nat.add_le_add hF.2 hG.2)⟩
end
/- IrisPlaneBasis -/
section
def shape(d w:ℕ):Finset (Σ _:ℕ,ℕ):=
 (range (w+1)).sigma fun j=>range (d+1-j)
variable{k:Type*} [Field k]{d w i j:ℕ}
theorem ukS:(⟨j,i⟩:Σ _:ℕ,ℕ)∈shape d w↔i+j≤d∧j≤w:=by
 simp only[shape,mem_sigma,mem_range]
 omega
theorem ulm(h:w≤d+1):
  2*(shape d w).card+w*(w+1)=(w+1)*(2*d+2):=by
 simp only[shape,card_sigma,card_range]
 induction w with
 | zero=>simp;omega
 | succ w ih=>
  rw[sum_range_succ]
  have hh:=ih (by omega)
  have he:=Nat.sub_add_cancel h
  nlinarith only[hh,he]
def build(d w:ℕ):(↥(shape d w)→k) →ₗ[k] k[X][Y] where
 toFun c:= ∑p: ↥(shape d w),monomial p.val.1 (monomial p.val.2 (c p))
 map_add' c e:=by simp[sum_add_distrib]
 map_smul' a c:=by
  simp only[Pi.smul_apply,RingHom.id_apply,Finset.smul_sum]
  refine sum_congr rfl fun p _=> ?_
  ext i j
  simp only[AddMonoidAlgebra.coeff_smul_apply,coeff_monomial,Finsupp.single_apply]
  split_ifs<;>simp[Finsupp.single_apply,mul_ite]
theorem ukt(c: ↥(shape d w)→k)(h:(⟨j,i⟩:Σ _:ℕ,ℕ)∈shape d w):
  ((build d w c).coeff j).coeff i=c ⟨⟨j,i⟩,h⟩:=by
 change ((∑p: ↥(shape d w),monomial p.val.1 (monomial p.val.2 (c p)):
  k[X][Y]).coeff j).coeff i=_
 simp only[finsetSum_coeff]
 rw[sum_eq_single_of_mem (⟨⟨j,i⟩,h⟩: ↥(shape d w)) (mem_univ _)]
 · rw[coeff_monomial_same,coeff_monomial_same]
 · rintro ⟨⟨l,u⟩,hp⟩ _ hn
   by_cases hl:j=l
   · subst l
     have hi:i≠u:=by
      rintro rfl
      exact hn rfl
     rw[coeff_monomial_same,coeff_monomial_of_ne _ hi]
   · rw[coeff_monomial_of_ne _ hl,coeff_zero]
theorem uks(c: ↥(shape d w)→k):Box (build d w c) d w:=by
 apply Box.of_coeff
 intro i j hij
 change ((∑p: ↥(shape d w),monomial p.val.1 (monomial p.val.2 (c p)):
  k[X][Y]).coeff j).coeff i=0
 simp only[finsetSum_coeff]
 apply sum_eq_zero
 rintro ⟨⟨l,u⟩,hp⟩ _
 have:=ukS.mp hp
 by_cases hl:j=l
 · subst l
   rw[coeff_monomial_same,coeff_monomial_of_ne _ (show i≠u by omega)]
 · rw[coeff_monomial_of_ne _ hl,coeff_zero]
theorem uku{c: ↥(shape d w)→k}(h:build d w c=0):c=0:=by
 funext p
 rcases p with ⟨⟨j,i⟩,hp⟩
 rw[←ukt c hp,h]
 simp
def sample(d w u v:ℕ):k[X][Y] →ₗ[k] (↥(shape d w)→k) where
 toFun P p:=(P.coeff (v+p.val.1)).coeff (u+p.val.2)
 map_add' P Q:=by funext p;simp
 map_smul' a P:=by funext p;simp
theorem uld{u v:ℕ}{F:k[X][Y]}(hz:sample d w u v F=0)
  (hd:i+j≤d)(hw:j≤w):(F.coeff (v+j)).coeff (u+i)=0:=
 congrFun hz ⟨⟨j,i⟩,ukS.mpr ⟨hd,hw⟩⟩
end
end ahk.Plane
end
/- IrisPlaneSequence -/
section
namespace ahk.Plane
variable{k E:Type*} [Field k][Field E][Algebra k E]
variable(α:E)(f:E →ₗ[k] k)
def ukU(γ:E)(i:ℕ):k:=
 ∑j∈range (minpoly k α).natDegree,
  (minpoly k α).coeff (i+j+1)*f (α^j*γ)
def ukW(γ:E):k[X]:=
 ∑i∈range (minpoly k α).natDegree,monomial i (ukU α f γ i)
theorem ukV(γ:E){i:ℕ}(hi:(minpoly k α).natDegree≤ i):
  ukU α f γ i=0:=by
 apply sum_eq_zero
 intro j _
 rw[coeff_eq_zero_of_natDegree_lt (show(minpoly k α).natDegree< i+j+1 by omega),zero_mul]
theorem ukY(γ:E)(i:ℕ):(ukW α f γ).coeff i=ukU α f γ i:=by
 unfold ukW
 rw[finsetSum_coeff]
 rw[sum_eq_single i]
 · exact coeff_monomial_same _ _
 · exact fun j _ h=>coeff_monomial_of_ne _ (Ne.symm h)
 · intro h
   rw[coeff_monomial_same,ukV _ _ _ (le_of_not_gt (mt mem_range.mpr h))]
def phi:E →ₗ[k] k[X] where
 toFun:=ukW α f
 map_add' x y:=by
  ext i
  simp only[coeff_add,ukY,ukU,mul_add,map_add,sum_add_distrib]
 map_smul' r x:=by
  ext i
  simp only[RingHom.id_apply,AddMonoidAlgebra.coeff_smul_apply,ukY,ukU,mul_smul_comm,
   map_smul,smul_eq_mul,Finset.mul_sum]
  exact sum_congr rfl (fun j _=>by ring)
theorem ukX(γ:E)(i:ℕ):(phi α f γ).coeff i=ukU α f γ i:=
 ukY α f γ i
theorem uk5(γ:E)(i:ℕ):
  ukU α f γ i =
   ukU α f (α*γ) (i+1)+(minpoly k α).coeff (i+1)*f γ:=by
 let A:=minpoly k α
 let h:=fun j=>A.coeff (i+j+1)*f (α^j*γ)
 have hz:h A.natDegree=0:=by
  unfold h
  rw[coeff_eq_zero_of_natDegree_lt (show A.natDegree< i+A.natDegree+1 by omega),zero_mul]
 have hsum:ukU α f γ i= ∑j∈range (A.natDegree+1),h j:=by
  rw[sum_range_succ,hz,add_zero];rfl
 rw[hsum,sum_range_succ']
 have h₀:h 0=A.coeff (i+1)*f γ:=by simp[h]
 rw[h₀]
 congr 1
 unfold ukU
 refine sum_congr rfl fun j _=> ?_
 unfold h
 rw[pow_succ,mul_assoc,show i+(j+1)+1=i+1+j+1 by omega]
theorem uk6(γ:E):
  ukU α f (α*γ) 0+(minpoly k α).coeff 0*f γ=0:=by
 let A:=minpoly k α
 have h:(∑i∈range (A.natDegree+1),A.coeff i•α^i)=0:=by
  rw[←aeval_eq_sum_range]
  exact minpoly.aeval k α
 have he:=congrArg (fun a=>f (a*γ)) h
 simp only[sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul,zero_mul,map_zero] at he
 rw[sum_range_succ'] at he
 simp only[pow_zero,one_mul,pow_succ,mul_assoc] at he
 simpa only[ukU,zero_add] using he
theorem uk2(γ:E):Polynomial.X*phi α f γ =
  phi α f (α*γ)+minpoly k α*C (f γ):=by
 ext i
 cases i with
 | zero=>
  rw[coeff_X_mul_zero,coeff_add,coeff_mul_C,ukX,uk6]
 | succ i=>
  rw[coeff_X_mul,coeff_add,coeff_mul_C,ukX,ukX,uk5]
theorem uk1(γ:E):
  aeval α (phi α f (α*γ))=α*aeval α (phi α f γ):=by
 have h:=congrArg (aeval α) (uk2 α f γ)
 simp only[map_mul,map_add,aeval_X,minpoly.aeval,zero_mul,add_zero] at h
 exact h.symm
theorem uk7(hα:IsIntegral k α){γ:E}(h:phi α f γ=0):
  f γ=0∧phi α f (α*γ)=0:=by
 have hs:=uk2 α f γ
 rw[h,mul_zero] at hs
 have hc:=congrArg (fun p:k[X]=>p.coeff (minpoly k α).natDegree) hs
 simp only[coeff_zero,coeff_add,coeff_mul_C,ukX,ukV α f _ le_rfl,
  coeff_natDegree,(minpoly.monic hα).leadingCoeff,one_mul,zero_add] at hc
 have hz:f γ=0:=hc.symm
 rw[hz,map_zero,mul_zero,add_zero] at hs
 exact⟨hz,hs.symm⟩
end ahk.Plane
end
section
open scoped Polynomial.Bivariate
namespace ahk.Plane
/- IrisPlaneLow -/
section
variable{k:Type*} [Field k]{F G S:k[X][Y]}{w j:ℕ}
theorem ukT{A:Type*} [Semiring A](F G:A[X])(j:ℕ):
  (F*G).coeff j= ∑i∈range (j+1),F.coeff i*G.coeff (j-i):=by
 rw[coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i l=>
  F.coeff i*G.coeff l)]
def aAd(w:ℕ)(b:ℕ→k[X]):k[X][Y]:=
 ∑i∈range (w+1),monomial i (b i)
theorem ull(w:ℕ)(b:ℕ→k[X])(j:ℕ):
  (aAd w b).coeff j=if j≤w then b j else 0:=by
 unfold aAd
 rw[finsetSum_coeff]
 by_cases h:j≤w
 · rw[sum_eq_single_of_mem j (mem_range.mpr (Nat.lt_succ_of_le h))
    (fun i _ hi=>coeff_monomial_of_ne _ (Ne.symm hi)),coeff_monomial_same,ite_eq_left h]
 · rw[ite_eq_right h]
   exact sum_eq_zero fun i hi=>coeff_monomial_of_ne _
    (show j≠i by have:=mem_range.mp hi;omega)
def low(w:ℕ):k[X][Y] →ₗ[k] k[X][Y] where
 toFun F:=aAd w F.coeff
 map_add' F G:=by
  apply AddMonoidAlgebra.ext;apply Finsupp.ext;intro i
  simp only[ull,coeff_add]
  split<;>simp
 map_smul' a F:=by
  apply AddMonoidAlgebra.ext;apply Finsupp.ext;intro i
  simp only[ull,AddMonoidAlgebra.coeff_smul_apply,RingHom.id_apply]
  split<;>simp
theorem fz3(w:ℕ)(F:k[X][Y])(j:ℕ):
  (low w F).coeff j=if j≤w then F.coeff j else 0:=
 ull w F.coeff j
theorem ukL(w:ℕ)(F:k[X][Y]):Box (low w F) (total F) w:=by
 apply Box.of_coeff
 intro i j h
 rw[fz3]
 split
 · exact ulx.mp le_rfl _ _ (by omega)
 · exact coeff_zero _
theorem ukM(F G:k[X][Y])(h:j≤w):
  (F*low w G).coeff j=(F*G).coeff j:=by
 rw[ukT,ukT]
 refine sum_congr rfl fun i hi=> ?_
 rw[fz3,ite_eq_left ((Nat.sub_le j i).trans h)]
theorem ukN(h₀:F.coeff 0≠0)(hs:S≠0)(hw:S.natDegree≤w):
  low w (F*S)≠0:=by
 intro hz
 apply hs
 apply AddMonoidAlgebra.ext;apply Finsupp.ext;intro i
 rw[coeff_zero]
 induction i using Nat.strong_induction_on with
 | ind i ih=>
  rcases le_or_gt i w with hi|hi
  · have h:=congrArg (fun P:k[X][Y]=>P.coeff i) hz
    simp only[fz3,ite_eq_left hi,coeff_zero,ukT] at h
    rw[sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos _)),Nat.sub_zero] at h
    · exact(mul_eq_zero.mp h).resolve_left h₀
    · intro j hj hj'
      have:=mem_range.mp hj
      rw[ih (i-j) (by omega),mul_zero]
  · exact coeff_eq_zero_of_natDegree_lt (hw.trans_lt hi)
def comm(w:ℕ)(S F:k[X][Y]):k[X][Y] →ₗ[k] k[X][Y] where
 toFun G:=G*low w (F*S)-F*low w (G*S)
 map_add' G H:=by simp only[add_mul,map_add,mul_add];ring
 map_smul' a G:=by
  simp only[RingHom.id_apply,smul_mul_assoc,map_smul,mul_smul_comm,smul_sub]
theorem comm_apply(w:ℕ)(S F G:k[X][Y]):
  comm w S F G=G*low w (F*S)-F*low w (G*S):=rfl
theorem ukz(h:j≤w)(S F G:k[X][Y]):
  (comm w S F G).coeff j=0:=by
 rw[comm_apply,coeff_sub,ukM _ _ h,ukM _ _ h,
  show G*(F*S)=F*(G*S) by ring,sub_self]
theorem ukA(w:ℕ)(S F G:k[X][Y]):
  total (comm w S F G)≤total G+total F+total S:=by
 rw[comm_apply]
 apply(ulA _ _).trans
 apply max_le
 · exact(uly _ _).trans ((Nat.add_le_add_left
    ((ukL w (F*S)).1.trans (uly F S)) _).trans (by omega))
 · exact(uly _ _).trans ((Nat.add_le_add_left
    ((ukL w (G*S)).1.trans (uly G S)) _).trans (by omega))
theorem ukB{y:ℕ}(hf:F.natDegree=y)(hg:G.natDegree≤w+1)
  (h:(low w (F*S)).natDegree<y):(comm w S F G).natDegree≤w+y:=by
 rw[comm_apply]
 apply(natDegree_sub_le _ _).trans
 have hl:=(ukL w (G*S)).2
 exact max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega))
end
section
variable{k E:Type*} [Field k][Field E][Algebra k E]
/- IrisPlaneShift -/
section
variable{α β:E}{f:E →ₗ[k] k}{d w:ℕ}
theorem uk4{γ:E}{i:ℕ}(h:∀j< i,f (α^j*γ)=0):
  «X»^i * phi α f γ = phi α f (α^i * γ) := by
 induction i with
 | zero=>simp
 | succ i ih=>
  rw [pow_succ' («X» : k[X]),mul_assoc,ih (fun j hj => h j (by omega)),
   uk2,h i (by omega),map_zero,mul_zero,add_zero,pow_succ',mul_assoc]
theorem uk3(p:k[X]){γ:E}(h:∀j<p.natDegree,f (α^j*γ)=0):
  p*phi α f γ=phi α f (aeval α p*γ):=by
 rw[aeval_eq_sum_range,sum_mul,map_sum]
 conv_lhs=>rw[p.as_sum_range_C_mul_X_pow,sum_mul]
 refine sum_congr rfl fun i hi=> ?_
 have hi':=Nat.le_of_lt_succ (mem_range.mp hi)
 rw[mul_assoc,uk4 (fun j hj=>h j (hj.trans_le hi')),
  smul_mul_assoc,map_smul,Polynomial.smul_eq_C_mul]
theorem uk0(α γ:E)(f:E →ₗ[k] k)(i:ℕ):
  aeval α (phi α f (α^i*γ))=α^i*aeval α (phi α f γ):=by
 induction i with
 | zero=>simp
 | succ i ih=>rw[pow_succ',mul_assoc,uk1,ih,mul_assoc]
theorem ukZ(α γ:E)(f:E →ₗ[k] k)(p:k[X]):
  aeval α (p*phi α f γ)=aeval α (phi α f (aeval α p*γ)):=by
 rw[map_mul,aeval_eq_sum_range α (p:=p),sum_mul,sum_mul,map_sum,map_sum]
 refine sum_congr rfl fun i _=> ?_
 rw[smul_mul_assoc,smul_mul_assoc,map_smul,map_smul,uk0]
theorem eval_sum{G:k[X][Y]}{m:ℕ}(hG:G.natDegree< m)(α β:E):
  aevalAeval α β G= ∑i∈range m,aeval α (G.coeff i)*β^i:=by
 conv_lhs=>rw[G.as_sum_range_C_mul_X_pow' hG]
 simp only[map_sum,map_mul,aevalAeval_C,map_pow,aevalAeval_Y]
def ukq(α β:E)(f:E →ₗ[k] k)(d w:ℕ):Prop:=
 ∀i j:ℕ,i+j≤d→j≤w→f (α^i*β^j)=0
def seq(α β:E)(f:E →ₗ[k] k)(w:ℕ):k[X][Y]:=
 aAd w fun i=>phi α f (β^(w-i))
theorem uli(α β:E)(f:E →ₗ[k] k)(w i:ℕ):
  (seq α β f w).coeff i=if i≤w then phi α f (β^(w-i)) else 0:=
 ull _ _ _
theorem ulj(α β:E)(f:E →ₗ[k] k)(w:ℕ):
  (seq α β f w).natDegree≤w:=by
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro j hj
 rw[uli,ite_eq_right hj.not_ge]
theorem ulk(hα:IsIntegral k α){i j:ℕ}(hj:j≤w)
  (hn:f (α^i*β^j)≠0):seq α β f w≠0:=by
 intro h
 have hz:=congrArg (fun P:k[X][Y]=>P.coeff (w-j)) h
 simp only[uli,ite_eq_left (Nat.sub_le _ _),Nat.sub_sub_self hj,coeff_zero] at hz
 have hpow:∀n:ℕ,phi α f (α^n*β^j)=0:=by
  intro n
  induction n with
  | zero=>simpa using hz
  | succ n ih=>
   rw[pow_succ',mul_assoc]
   exact(uk7 α f hα ih).2
 exact hn (uk7 α f hα (hpow i)).1
theorem ulh(h:ukq α β f d w)(hs:seq α β f w≠0):
  total (seq α β f w)+d+2≤(minpoly k α).natDegree+w:=by
 have acv:∀i j,(minpoly k α).natDegree+w< i+j+d+2 →
   ((seq α β f w).coeff j).coeff i=0:=by
  intro i j hij
  rw[uli]
  split
  · rename_i hj
    rw[ukX]
    apply sum_eq_zero
    intro l hl
    rcases lt_or_ge (minpoly k α).natDegree (i+l+1) with hlt|hle
    · rw[coeff_eq_zero_of_natDegree_lt hlt,zero_mul]
    · rw[h l (w-j) (by omega) (by omega),mul_zero]
  · exact coeff_zero _
 have hsize:d+2≤(minpoly k α).natDegree+w:=by
  by_contra! hbad
  apply hs
  ext i j
  rw[acv _ _ (by omega)]
  simp
 have htotal:total (seq α β f w)≤(minpoly k α).natDegree+w-(d+2):=
  ulx.mpr fun i j hij=>acv _ _ (by omega)
 omega
end
section
variable{α β:E}{f:E →ₗ[k] k}{d w j:ℕ}{G F:k[X][Y]}
/- IrisPlaneTail -/
section
theorem ukO(G:k[X][Y])(h:j≤w)(α β:E)(f:E →ₗ[k] k):
  (low w (G*seq α β f w)).coeff j =
   ∑i∈range (j+1),G.coeff i*phi α f (β^(w-j+i)):=by
 rw[fz3,ite_eq_left h,ukT]
 refine sum_congr rfl fun i hi=> ?_
 have:=mem_range.mp hi
 rw[uli,ite_eq_left (show j-i≤w by omega),show w-(j-i)=w-j+i by omega]
theorem ukR(hf:ukq α β f d w)(hF:aevalAeval α β F=0)
  (hy:F.natDegree≤j)(hj:j≤w)(hd:total F+w≤d+F.natDegree+1):
  (low w (F*seq α β f w)).coeff j=0:=by
 rw[ukO _ hj]
 have h:∀i∈range (j+1),F.coeff i*phi α f (β^(w-j+i)) =
   phi α f (aeval α (F.coeff i)*β^i*β^(w-j)):=by
  intro i hi
  have:=mem_range.mp hi
  rw[mul_assoc,←pow_add,add_comm i]
  apply uk3
  intro m hm
  have hn:F.coeff i≠0:=by
   intro h
   rw[h,natDegree_zero] at hm
   omega
  have ht:=ukv (le_refl (total F)) hn
  exact hf m _ (by omega) (by omega)
 simp_rw [sum_congr rfl h]
 rw[←map_sum,←sum_mul,←eval_sum (Nat.lt_succ_of_le hy),hF,zero_mul,map_zero]
theorem ukP(hf:ukq α β f d w)(hF:aevalAeval α β F=0)
  (hy:0<F.natDegree)(hd:total F+w≤d+F.natDegree+1):
  (low w (F*seq α β f w)).natDegree<F.natDegree:=by
 suffices (low w (F*seq α β f w)).natDegree≤F.natDegree-1 by omega
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro j hj
 rcases le_or_gt j w with hjw|hjw
 · exact ukR hf hF (by omega) hjw hd
 · rw[fz3,ite_eq_right hjw.not_ge]
theorem ukQ(hG:aevalAeval α β G=0)(hg:G.natDegree≤w+1)
  (j:ℕ)(f:E →ₗ[k] k):
  aeval α ((low w (G*seq α β f w)).coeff j) =
   - ∑l∈range (w+2),if j<l then
    aeval α (G.coeff l*phi α f (β^(w+l-j))) else 0:=by
 by_cases hj:j≤w
 · let h:=fun l=>aeval α (G.coeff l*phi α f (β^(w-j+l)))
   have ht: ∑l∈range (w+2),h l=0:=by
    have hm:∀l,h l=aeval α (phi α f (aeval α (G.coeff l)*β^l*β^(w-j))):=by
     intro l
     unfold h
     rw[ukZ,mul_assoc,←pow_add,add_comm l]
    simp_rw [hm]
    rw[←map_sum,←map_sum,←sum_mul,←eval_sum (Nat.lt_succ_of_le hg),hG,
     zero_mul,map_zero,map_zero]
   rw[ukO _ hj,map_sum]
   apply eq_neg_of_add_eq_zero_left
   change (∑l∈range (j+1),h l)+_=0
   have hsub:range (j+1)=(range (w+2)).filter (fun i=> ¬j< i):=by
    ext i
    simp only[mem_range,mem_filter]
    omega
   rw[hsub,sum_filter,←sum_add_distrib]
   apply Eq.trans _ ht
   refine sum_congr rfl fun i _=> ?_
   by_cases hi:j< i
   · rw[ite_eq_right (not_not.mpr hi),ite_eq_left hi,zero_add]
     unfold h
     rw[show w+i-j=w-j+i by omega]
   · rw[ite_eq_left hi,ite_eq_right hi,add_zero]
 · rw[fz3,ite_eq_right hj,map_zero]
   symm
   rw[neg_eq_zero]
   refine sum_eq_zero fun i hi=> ?_
   have:=mem_range.mp hi
   exact ite_eq_right (by omega)
end
/- IrisPlaneCommutator -/
section
theorem ukr(hg:G.natDegree≤w+1)(hj:w+1≤j)(F:k[X][Y]):
  (G*F).coeff j= ∑i∈range (w+2),G.coeff i*F.coeff (j-i):=by
 rw[ukT]
 symm
 apply sum_subset (range_mono (show w+2≤j+1 by omega))
 intro i hi h
 have hw:=mt mem_range.mpr h
 rw[coeff_eq_zero_of_natDegree_lt (show G.natDegree< i by omega),zero_mul]
def ulu(α β:E)(f:E →ₗ[k] k)(w j:ℕ)
  (G F:k[X][Y])(i l:ℕ):E:=
 if j< i+l then
  aeval α (G.coeff i*F.coeff l*phi α f (β^(w+(i+l)-j))) else 0
theorem ulv(α β:E)(f:E →ₗ[k] k)(w j:ℕ)
  (G F:k[X][Y])(i l:ℕ):
  ulu α β f w j G F i l=ulu α β f w j F G l i:=by
 unfold ulu
 rw[add_comm i,mul_comm (G.coeff i)]
theorem uk8(hF:aevalAeval α β F=0)(hf:F.natDegree≤w+1)
  (hg:G.natDegree≤w+1)(hj:w+1≤j)(f:E →ₗ[k] k):
  aeval α ((G*low w (F*seq α β f w)).coeff j) =
   -∑i∈range (w+2), ∑l∈range (w+2),ulu α β f w j G F i l:=by
 rw[ukr hg hj,map_sum,←sum_neg_distrib]
 refine sum_congr rfl fun i hi=> ?_
 rw[map_mul,ukQ hF hf,mul_neg,mul_sum]
 congr 1
 refine sum_congr rfl fun l hl=> ?_
 have:=mem_range.mp hi
 have h:j-i<l↔j< i+l:=by omega
 unfold ulu
 rw[if_congr h rfl rfl]
 split
 · rw[←map_mul,←mul_assoc,show w+l-(j-i)=w+(i+l)-j by omega]
 · simp
theorem ukx(hF:aevalAeval α β F=0)(hf:F.natDegree≤w+1)
  (hG:aevalAeval α β G=0)(hg:G.natDegree≤w+1)(j:ℕ)(f:E →ₗ[k] k):
  aeval α ((comm w (seq α β f w) F G).coeff j)=0:=by
 rcases le_or_gt j w with hj|hj
 · rw[ukz hj,map_zero]
 rw[comm_apply,coeff_sub,map_sub,uk8 hF hf hg hj,
  uk8 hG hg hf hj,sum_comm,sub_eq_zero]
 simp_rw [ulv α β f w j G F]
theorem ukw(hF:aevalAeval α β F=0)(hf:F.natDegree≤w+1)
  (hG:aevalAeval α β G=0)(hg:G.natDegree≤w+1)(j:ℕ)(f:E →ₗ[k] k):
  minpoly k α∣(comm w (seq α β f w) F G).coeff j:=
 minpoly.dvd k α (ukx hF hf hG hg j f)
theorem uky{S:k[X][Y]}(hF:Prime F)
  (hne:low w (F*S)≠0)(hdeg:(low w (F*S)).natDegree<F.natDegree)
  (hz:comm w S F G=0):F∣G:=by
 rw[comm_apply,sub_eq_zero] at hz
 have hdiv:F∣G*low w (F*S):=⟨_,hz⟩
 exact(hF.dvd_or_dvd hdiv).resolve_right fun h=>hdeg.not_ge (natDegree_le_of_dvd h hne)
end
end
end
/- IrisPlaneRead -/
section
variable{k:Type*} [Field k]{F G Q:k[X][Y]}{A:k[X]}{w d x y:ℕ}
theorem ulb(hlow:∀j≤w,Q.coeff j=0)
  (hhigh:Q.natDegree≤w+y)(hdiv:∀j,A∣Q.coeff j)
  (ht:total Q≤d+A.natDegree+(w+1))
  (hz:sample d (y-1) A.natDegree (w+1) Q=0):Q=0:=by
 apply AddMonoidAlgebra.ext
 apply Finsupp.ext
 intro j
 rw[coeff_zero]
 by_contra hn
 have hj:w<j:=lt_of_not_ge fun h=>hn (hlow j h)
 have hj':j≤Q.natDegree:=
  le_of_not_gt fun h=>hn (coeff_eq_zero_of_natDegree_lt h)
 have hi:=natDegree_le_of_dvd (hdiv j) hn
 have hsum:=ukv ht hn
 have hzero:=uld (i:=(Q.coeff j).natDegree-A.natDegree)
  (j:=j-(w+1)) hz (by omega) (by omega)
 rw[Nat.add_sub_of_le (show w+1≤j by omega),Nat.add_sub_of_le hi,coeff_natDegree] at hzero
 exact leadingCoeff_ne_zero.mpr hn hzero
theorem ulc(hF:F≠0)(hdiv:F∣G)
  (hB:Box G d w)
  (hz:sample (d-total F) (w-F.natDegree) F.leadingCoeff.natDegree F.natDegree G=0):
  G=0:=by
 obtain⟨H,rfl⟩:=hdiv
 by_cases hH:H=0
 · simp[hH]
 obtain⟨hd,hw⟩:=hB
 rw[nzT hF hH] at hd
 rw[natDegree_mul hF hH] at hw
 have ht:=ukv (le_refl (total H)) (show H.coeff H.natDegree≠0 by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr hH)
 rw[coeff_natDegree] at ht
 have hzero:=uld (i:=H.leadingCoeff.natDegree) (j:=H.natDegree)
  hz (by omega) (by omega)
 rw[coeff_mul_degree_add_degree,coeff_mul_degree_add_degree] at hzero
 exact False.elim (mul_ne_zero
  (leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hF))
  (leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hH)) hzero)
def aaS(d w x y:ℕ):=d+w+x+y+4
def narrow(w x y:ℕ):=w+2*x+y+1
theorem uln{n:ℕ}(hy:0<y)(hw:y≤w+1)
  (h:(shape (aaS d w x y) (w+1)).card≤n +
   ((shape (aaS d w x y-x) (w+1-y)).card+(shape (narrow w x y) (y-1)).card)):
  d*y+w*(x-y)+y^2+2*x+y≤n+2*x*y+w*(y-x):=by
 have h₁:=ulm (d:=aaS d w x y) (w:=w+1) (by unfold aaS;omega)
 have h₂:=ulm (d:=aaS d w x y-x) (w:=w+1-y) (by unfold aaS;omega)
 have h₃:=ulm (d:=narrow w x y) (w:=y-1) (by unfold narrow;omega)
 have h₄:(x-y)+y=(y-x)+x:=by omega
 have h₅:=congrArg (w * ·) h₄
 have h₆:=Nat.sub_add_cancel hw
 have h₇:=Nat.sub_add_cancel (show 1≤y by omega)
 have h₈:=Nat.sub_add_cancel (show x≤aaS d w x y by unfold aaS;omega)
 zify at h h₁ h₂ h₃ h₅ h₆ h₇ h₈ ⊢
 have he:=sub_eq_of_eq_add (show((w:ℤ)+1)= ↑(w+1-y)+(y:ℤ) by linarith only[h₆])
 rw[←he] at h₂
 have he':=sub_eq_of_eq_add (show(y:ℤ)= ↑(y-1)+(1:ℤ) by linarith only[h₇])
 rw[←he'] at h₃
 have he'':=sub_eq_of_eq_add (show(aaS d w x y:ℤ)= ↑(aaS d w x y-x)+(x:ℤ) by linarith only[h₈])
 rw[←he''] at h₂
 unfold aaS narrow at *
 push_cast at *
 linarith only[h,h₁,h₂,h₃,h₅]
end
end ahk.Plane
end
end
/- IrisPlaneRank -/
section
open Polynomial Finset Module
open scoped Polynomial.Bivariate
namespace ahk.Plane
variable{k E:Type*} [Field k][Field E][Algebra k E]
variable{α β:E}{f:E →ₗ[k] k}{F:k[X][Y]}{d w:ℕ}
def uk9(α β:E)(f:E →ₗ[k] k)(F:k[X][Y])(d w:ℕ):=
 let x:=total F
 let y:=F.natDegree
 let U:=sample (aaS d w x y-x) (w+1-y) F.leadingCoeff.natDegree y (k:=k)
 let V:=sample (narrow w x y) (y-1) (minpoly k α).natDegree (w+1) (k:=k)
 ((aevalAeval α β).toLinearMap.prod (U.prod (V.comp (comm w (seq α β f w) F)))).comp
  (build (aaS d w x y) (w+1))
theorem ula(hp:Prime F)(h₀:F.coeff 0≠0)
  (hF:aevalAeval α β F=0)
  (hy:0<F.natDegree)(hw:F.natDegree≤w+1)
  (hd:total F+w≤d+F.natDegree+1)
  (hf:ukq α β f d w)(hs:seq α β f w≠0):
  Function.Injective (uk9 α β f F d w):=by
 apply LinearMap.ker_eq_bot.mp
 apply LinearMap.ker_eq_bot'.mpr
 intro c hc
 let x:=total F
 let y:=F.natDegree
 let m:=aaS d w x y
 let G:=build m (w+1) c
 let Q:=comm w (seq α β f w) F G
 have hval:aevalAeval α β G=0:=congrArg Prod.fst hc
 have hlead:sample (m-x) (w+1-y) F.leadingCoeff.natDegree y G=0:=
  congrArg (fun v=>v.2.1) hc
 have hslice:sample (narrow w x y) (y-1) (minpoly k α).natDegree (w+1) Q=0:=
  congrArg (fun v=>v.2.2) hc
 have hb:Box G m (w+1):=uks c
 have hl:=ukP hf hF hy hd
 have hv:Q.natDegree≤w+y:=ukB rfl hb.2 hl
 have hq:total Q≤narrow w x y+(minpoly k α).natDegree+(w+1):=by
  have hq₀:total Q≤total G+x+total (seq α β f w):=ukA _ _ _ _
  have h₁:=ulh hf hs
  have h₂:total G≤aaS d w x y:=hb.1
  unfold narrow
  unfold aaS at h₂
  omega
 have hz:Q=0:=ulb (fun _ hj=>ukz hj _ _ _) hv
  (fun j=>ukw hF hw hval hb.2 j f) hq hslice
 have hne:=ukN h₀ hs (ulj α β f w)
 have hg:=uky hp hne hl hz
 exact uku (ulc hp.ne_zero hg hb hlead)
theorem ukD[FiniteDimensional k E](hp:Prime F)(h₀:F.coeff 0≠0)
  (hF:aevalAeval α β F=0)
  (hy:0<F.natDegree)(hw:F.natDegree≤w+1)
  (hd:total F+w≤d+F.natDegree+1)
  (hf:ukq α β f d w){i j:ℕ}(hj:j≤w)(hne:f (α^i*β^j)≠0):
  d*F.natDegree+w*(total F-F.natDegree)+F.natDegree^2+2*total F+F.natDegree
   ≤ finrank k E+2*total F*F.natDegree:=by
 have hα:=Algebra.IsIntegral.isIntegral (R:=k) α
 have hs:=ulk hα hj hne
 have hi:=ula hp h₀ hF hy hw hd hf hs
 have h:=LinearMap.finrank_le_finrank_of_injective hi
 simp only[finrank_fintype_fun_eq_card,finrank_prod,Fintype.card_coe] at h
 have hx:=uln hy hw h
 rw[Nat.sub_eq_zero_of_le (ulB F),mul_zero,add_zero] at hx
 exact hx
end ahk.Plane
end
end
section
noncomputable section
open Polynomial Finset Module
open scoped Polynomial.Bivariate
namespace ahk.Plane
variable{k E:Type*} [Field k][Field E][Algebra k E]
/- IrisPlaneSpan -/
section
variable{α β:E}{f:E →ₗ[k] k}{F:k[X][Y]}{d w:ℕ}
theorem eval_surjective(h:Algebra.adjoin k ({α,β}:Set E)= ⊤):
  Function.Surjective (aevalAeval α β:k[X][Y] →ₐ[k] E):=by
 apply(AlgHom.range_eq_top _).mp
 apply top_unique
 rw[←h]
 apply Algebra.adjoin_le
 intro x hx
 rcases hx with rfl|hx
 · exact⟨C Polynomial.X,aevalAeval_X _ _⟩
 · rw[Set.mem_singleton_iff] at hx
   subst x
   exact⟨Polynomial.X,aevalAeval_Y _ _⟩
theorem ukC(hF:Prime F)(hy:0<F.natDegree)
  (hα:IsIntegral k α):
  ∃j≤F.natDegree,aeval α (F.coeff j)≠0:=by
 by_contra! h
 have hd:C (minpoly k α)∣F:=by
  apply(C_dvd_iff_dvd_coeff _ _).mpr
  intro i
  rcases le_or_gt i F.natDegree with hi|hi
  · exact minpoly.dvd _ _ (h _ hi)
  · rw[coeff_eq_zero_of_natDegree_lt hi]
    exact dvd_zero _
 obtain⟨P,hp⟩:=hd
 rcases hF.irreducible.isUnit_or_isUnit hp with hu|hu
 · exact(minpoly.irreducible hα).not_isUnit (Polynomial.isUnit_C.mp hu)
 · have hl:=natDegree_mul_le (p:=C (minpoly k α)) (q:=P)
   rw[←hp,natDegree_C,natDegree_eq_zero_of_isUnit hu] at hl
   omega
variable[FiniteDimensional k E]
theorem ukK(α:E)(p:k[X]):
  ∃q:k[X],aeval α q=(aeval α p)⁻¹:=by
 have h:=Algebra.IsIntegral.isIntegral (R:=k) (aeval α p)
 have hsub:Algebra.adjoin k ({aeval α p}:Set E)≤(aeval (R:=k) α).range:=
  Algebra.adjoin_le (Set.singleton_subset_iff.mpr ⟨p,rfl⟩)
 exact hsub h.inv_mem_adjoin
theorem ulC(hp:Prime F)(hF:aevalAeval α β F=0)
  (hy:0<F.natDegree)(hw:F.natDegree≤w+1)
  (hgen:Algebra.adjoin k ({α,β}:Set E)= ⊤)
  (hz:∀i j:ℕ,j≤w→f (α^i*β^j)=0):f=0:=by
 classical
 let I:=(range (F.natDegree+1)).filter fun j=>aeval α (F.coeff j)≠0
 have hI:I.Nonempty:=by
  obtain⟨j,hj,h⟩:=ukC hp hy
   (Algebra.IsIntegral.isIntegral (R:=k) α)
  exact⟨j,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hj),h⟩⟩
 let m:=I.max' hI
 have hm:=mem_filter.mp (I.max'_mem hI)
 have hm':m≤w+1:=(Nat.le_of_lt_succ (mem_range.mp hm.1)).trans hw
 have hne:aeval α (F.coeff m)≠0:=hm.2
 obtain⟨q,hq⟩:=ukK α (F.coeff m)
 have hall:∀j:ℕ, ∀p:k[X],f (aeval α p*β^j)=0:=by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih=>
   intro p
   rcases le_or_gt j w with hj|hj
   · rw[aeval_eq_sum_range,sum_mul,map_sum]
     refine sum_eq_zero fun i _=> ?_
     rw[smul_mul_assoc,map_smul,hz _ _ hj,smul_zero]
   let c:=aeval α (p*q)*β^(j-m)
   have hsum:=congrArg (fun x=>f (x*c)) hF
   simp only[eval_sum (Nat.lt_succ_self F.natDegree),sum_mul,map_sum,zero_mul,map_zero] at hsum
   rw[sum_eq_single_of_mem m hm.1] at hsum
   · have heq:aeval α (F.coeff m)*β^m*c=aeval α p*β^j:=by
      unfold c
      rw[map_mul,hq]
      calc
       _=(aeval α (F.coeff m)*(aeval α (F.coeff m))⁻¹) *
         aeval α p*β^(j-m+m):=by rw[pow_add];ring
       _=_:=by rw[mul_inv_cancel₀ hne,one_mul,Nat.sub_add_cancel (by omega)]
     rwa[heq] at hsum
   · intro i hi him
     rcases lt_or_gt_of_ne him with hlt|hgt
     · have hsmall:i+(j-m)<j:=by omega
       convert ih _ hsmall (F.coeff i*(p*q)) using 2
       unfold c
       simp only[map_mul,pow_add]
       ring
     · have h₀:aeval α (F.coeff i)=0:=by
        by_contra hi'
        exact hgt.not_ge (le_max' I i (mem_filter.mpr ⟨hi,hi'⟩))
       rw[h₀,zero_mul,zero_mul,map_zero]
 apply LinearMap.ext
 intro x
 obtain⟨G,rfl⟩:=eval_surjective hgen x
 rw[LinearMap.zero_apply,eval_sum (Nat.lt_succ_self _),map_sum]
 exact sum_eq_zero fun j _=>hall j _
def support(k:Type*)[Field k][Algebra k E](α β:E)(d w:ℕ):Submodule k E:=
 Submodule.span k {v | ∃i j:ℕ,i+j≤d∧j≤w∧v=α^i*β^j}
theorem ulo(hp:Prime F)(h₀:F.coeff 0≠0)
  (hF:aevalAeval α β F=0)
  (hy:0<F.natDegree)(hw:F.natDegree≤w+1)
  (hd:total F+w≤d+F.natDegree+1)
  (hgen:Algebra.adjoin k ({α,β}:Set E)= ⊤)
  (hn:finrank k E+2*total F*F.natDegree <
   d*F.natDegree+w*(total F-F.natDegree)+F.natDegree^2+2*total F+F.natDegree):
  support k α β d w= ⊤ := by
 apply Submodule.dualAnnihilator_eq_bot_iff.mp
 apply(Submodule.eq_bot_iff _).mpr
 intro f hf
 have hv:ukq α β f d w:=fun i j hi hj=>
  (Submodule.mem_dualAnnihilator f).mp hf _
   (Submodule.subset_span ⟨i,j,hi,hj,rfl⟩)
 apply ulC hp hF hy hw hgen
 intro i j hj
 by_contra h
 exact hn.not_ge (ukD hp h₀ hF hy hw hd hv hj h)
end
/- IrisPlane -/
section
variable{α β:E}{F:k[X][Y]}{d w:ℕ}
theorem ulw:total (Polynomial.X:k[X][Y])=1:=by
 have hx:(C (Polynomial.X:k[X]))≠0:=by simp
 change (eval₂ (mapRingHom C) (C (Polynomial.X:k[X])*Polynomial.X) (Polynomial.X:k[X][Y])).natDegree=1
 rw[eval₂_X,natDegree_mul hx X_ne_zero,natDegree_C,natDegree_X]
theorem ulz:total (1:k[X][Y])=0:=by simp[total]
theorem ulf(hp:Prime F)(hc:F.coeff 0=0)
  (hF:aevalAeval α β F=0):
  F.natDegree=1∧total F=1∧β=0:=by
 obtain⟨G,hg⟩:=Polynomial.X_dvd_iff.mpr hc
 have hu:=(hp.irreducible.isUnit_or_isUnit hg).resolve_left
  (fun h=>by simpa using natDegree_eq_zero_of_isUnit h)
 have hu':=hu.map (aevalAeval (R:=k) α β)
 rw[hg,map_mul,aevalAeval_Y] at hF
 rw[hg,natDegree_mul X_ne_zero hu.ne_zero,natDegree_X,natDegree_eq_zero_of_isUnit hu,
  nzT X_ne_zero hu.ne_zero,ulw]
 have ht:total G=0:=natDegree_eq_zero_of_isUnit (hu.map aba)
 exact⟨rfl,by rw[ht],(mul_eq_zero.mp hF).resolve_right hu'.ne_zero⟩
variable[FiniteDimensional k E]
theorem ulg(hgen:Algebra.adjoin k ({α}:Set E)= ⊤)
  (hn:finrank k E≤d+1)(β:E)(w:ℕ):
  support k α β d w= ⊤ := by
 let F₁:k[X][Y]:=Polynomial.X-1
 have hp:Prime F₁:=by simpa[F₁] using prime_X_sub_C (1:k[X])
 have hy:F₁.natDegree=1:=by simpa[F₁] using natDegree_X_sub_C (1:k[X])
 have ht:total F₁=1:=
  le_antisymm ((ulA _ _).trans (by rw[ulw,ulz];decide))
   (hy.symm.le.trans (ulB F₁))
 have hgen₁:Algebra.adjoin k ({α,1}:Set E)= ⊤ := by
  apply top_unique
  rw[←hgen]
  exact Algebra.adjoin_mono (by simp)
 have htop:support k α (1:E) d 0= ⊤ := by
  apply ulo (F:=F₁) hp
  · simp[F₁]
  · simp[F₁]
  · omega
  · omega
  · omega
  · exact hgen₁
  · rw[ht,hy]
    omega
 apply top_unique
 rw[←htop]
 apply Submodule.span_le.mpr
 rintro v ⟨i,j,hij,hj,rfl⟩
 have hv:α^i*(1:E)^j=α^i*β^0:=by simp
 exact Submodule.subset_span ⟨i,0,by omega,Nat.zero_le _,hv⟩
theorem nu7(hp:Prime F)(hF:aevalAeval α β F=0)
  (hy:0<F.natDegree)(hw:F.natDegree≤w+1)
  (hd:total F+w≤d+F.natDegree+1)
  (hgen:Algebra.adjoin k ({α,β}:Set E)= ⊤)
  (hn:finrank k E+2*total F*F.natDegree <
   d*F.natDegree+w*(total F-F.natDegree)+F.natDegree^2+2*total F+F.natDegree):
  support k α β d w= ⊤ := by
 by_cases hc:F.coeff 0=0
 · obtain⟨h₁,h₂,rfl⟩:=ulf hp hc hF
   rw[h₁,h₂] at hn
   apply ulg _ (by omega)
   apply top_unique
   rw[←hgen]
   apply Algebra.adjoin_le
   intro x hx
   rcases hx with rfl|hx
   · exact Algebra.subset_adjoin (Set.mem_singleton _)
   · rw[Set.mem_singleton_iff] at hx
     rw[hx]
     exact zero_mem _
 · exact ulo hp hc hF hy hw hd hgen hn
end
end ahk.Plane
end
end
noncomputable section
/- IrisRectDegree -/
section
open Polynomial Finset Module
open scoped Polynomial.Bivariate
namespace ahk.lMK
open Plane
variable{k:Type*} [Field k]{F G:k[X][Y]}{d w x y:ℕ}
def horizontal(F:k[X][Y]):=(Bivariate.swap F).natDegree
theorem uls(F:k[X][Y])(i j:ℕ):
  ((Bivariate.swap F).coeff i).coeff j=(F.coeff j).coeff i:=by
 induction F using Polynomial.induction_on' with
 | add p q hp hq=>simp only[map_add,coeff_add,hp,hq]
 | monomial n p=>
  rw[Bivariate.swap_monomial,coeff_mul_C,coeff_map,coeff_C_mul,coeff_X_pow]
  by_cases h:j=n
  · rw[h,ite_eq_left rfl,mul_one,coeff_monomial_same]
  · rw[ite_eq_right h,mul_zero,coeff_monomial_of_ne _ h,coeff_zero]
theorem ukF:horizontal F≤x↔ ∀i j,x< i→(F.coeff j).coeff i=0:=by
 constructor
 · intro h i j hi
   rw[←uls,coeff_eq_zero_of_natDegree_lt (h.trans_lt hi),coeff_zero]
 · intro h
   apply natDegree_le_iff_coeff_eq_zero.mpr
   intro i hi
   ext j
   rw[uls,coeff_zero]
   exact h _ _ hi
theorem m6m(F:k[X][Y])(j:ℕ):
  (F.coeff j).natDegree≤horizontal F:=
 natDegree_le_iff_coeff_eq_zero.mpr fun i hi=>ukF.mp le_rfl i j hi
theorem ukH(hF:F≠0)(hG:G≠0):
  horizontal (F*G)=horizontal F+horizontal G:=by
 unfold horizontal
 rw[map_mul,natDegree_mul (by simpa using hF) (by simpa using hG)]
theorem ukI(F G:k[X][Y]):
  horizontal (F*G)≤horizontal F+horizontal G:=by
 unfold horizontal
 rw[map_mul]
 exact natDegree_mul_le
theorem ukJ(F G:k[X][Y]):
  horizontal (F-G)≤ max (horizontal F) (horizontal G):=by
 unfold horizontal
 rw[map_sub]
 exact natDegree_sub_le _ _
theorem ukG(w:ℕ)(F:k[X][Y]):horizontal (low w F)≤horizontal F:=by
 apply ukF.mpr
 intro i j hi
 rw[fz3]
 split
 · exact ukF.mp le_rfl i j hi
 · exact coeff_zero _
theorem ukE(w:ℕ)(S F G:k[X][Y]):
  horizontal (comm w S F G)≤horizontal G+horizontal F+horizontal S:=by
 rw[comm_apply]
 apply(ukJ _ _).trans
 apply max_le
 · exact(ukI _ _).trans ((Nat.add_le_add_left
    ((ukG w (F*S)).trans (ukI F S)) _).trans (by omega))
 · exact(ukI _ _).trans ((Nat.add_le_add_left
    ((ukG w (G*S)).trans (ukI G S)) _).trans (by omega))
def aAv(F:k[X][Y])(d w:ℕ):Prop:=horizontal F≤d∧F.natDegree≤w
theorem aAv.of_coeff(h:∀i j,d< i∨w<j→(F.coeff j).coeff i=0):
  aAv F d w:=by
 refine⟨ukF.mpr (fun i j hij=>h i j (.inl hij)),?_⟩
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro j hj
 ext i
 exact(h i j (.inr hj)).trans (Polynomial.coeff_zero _).symm
end ahk.lMK
end
/- IrisRectBasis -/
section
open Polynomial Finset
open scoped Polynomial.Bivariate
namespace ahk.lMK
open Plane
def shape(d w:ℕ):Finset (Σ _:ℕ,ℕ):=
 (range (w+1)).sigma fun _=>range (d+1)
variable{k:Type*} [Field k]{d w i j:ℕ}
theorem ukS:(⟨j,i⟩:Σ _:ℕ,ℕ)∈shape d w↔i≤d∧j≤w:=by
 simp only[shape,mem_sigma,mem_range]
 omega
theorem ulm:(shape d w).card=(w+1)*(d+1):=by
 simp[shape,card_sigma]
def build(d w:ℕ):(↥(shape d w)→k) →ₗ[k] k[X][Y] where
 toFun c:= ∑p: ↥(shape d w),monomial p.val.1 (monomial p.val.2 (c p))
 map_add' c e:=by simp[sum_add_distrib]
 map_smul' a c:=by
  simp only[Pi.smul_apply,RingHom.id_apply,Finset.smul_sum]
  refine sum_congr rfl fun p _=> ?_
  ext i j
  simp only[AddMonoidAlgebra.coeff_smul_apply,coeff_monomial,Finsupp.single_apply]
  split_ifs<;>simp[Finsupp.single_apply,mul_ite]
theorem ukt(c: ↥(shape d w)→k)(h:(⟨j,i⟩:Σ _:ℕ,ℕ)∈shape d w):
  ((build d w c).coeff j).coeff i=c ⟨⟨j,i⟩,h⟩:=by
 change ((∑p: ↥(shape d w),monomial p.val.1 (monomial p.val.2 (c p)):
  k[X][Y]).coeff j).coeff i=_
 simp only[finsetSum_coeff]
 rw[sum_eq_single_of_mem (⟨⟨j,i⟩,h⟩: ↥(shape d w)) (mem_univ _)]
 · rw[coeff_monomial_same,coeff_monomial_same]
 · rintro ⟨⟨l,u⟩,hp⟩ _ hn
   by_cases hl:j=l
   · subst l
     have hi:i≠u:=by
      rintro rfl
      exact hn rfl
     rw[coeff_monomial_same,coeff_monomial_of_ne _ hi]
   · rw[coeff_monomial_of_ne _ hl,coeff_zero]
theorem m6c(c: ↥(shape d w)→k):aAv (build d w c) d w:=by
 apply aAv.of_coeff
 intro i j hij
 change ((∑p: ↥(shape d w),monomial p.val.1 (monomial p.val.2 (c p)):
  k[X][Y]).coeff j).coeff i=0
 simp only[finsetSum_coeff]
 apply sum_eq_zero
 rintro ⟨⟨l,u⟩,hp⟩ _
 have:=ukS.mp hp
 by_cases hl:j=l
 · subst l
   rw[coeff_monomial_same,coeff_monomial_of_ne _ (show i≠u by omega)]
 · rw[coeff_monomial_of_ne _ hl,coeff_zero]
theorem uku{c: ↥(shape d w)→k}(h:build d w c=0):c=0:=by
 funext p
 rcases p with ⟨⟨j,i⟩,hp⟩
 rw[←ukt c hp,h]
 simp
def sample(d w u v:ℕ):k[X][Y] →ₗ[k] (↥(shape d w)→k) where
 toFun P p:=(P.coeff (v+p.val.1)).coeff (u+p.val.2)
 map_add' P Q:=by funext p;simp
 map_smul' a P:=by funext p;simp
theorem uld{u v:ℕ}{F:k[X][Y]}(hz:sample d w u v F=0)
  (hd:i≤d)(hw:j≤w):(F.coeff (v+j)).coeff (u+i)=0:=
 congrFun hz ⟨⟨j,i⟩,ukS.mpr ⟨hd,hw⟩⟩
end ahk.lMK
end
/- IrisRectShift -/
section
open Polynomial Finset Module
open scoped Polynomial.Bivariate
namespace ahk.lMK
open Plane
variable{k E:Type*} [Field k][Field E][Algebra k E]
variable{α β:E}{f:E →ₗ[k] k}{d w j:ℕ}{G F:k[X][Y]}
def ukq(α β:E)(f:E →ₗ[k] k)(d w:ℕ):Prop:=
 ∀i j:ℕ,i≤d→j≤w→f (α^i*β^j)=0
theorem ulh(h:ukq α β f d w)(hs:seq α β f w≠0):
  horizontal (seq α β f w)+d+2≤(minpoly k α).natDegree:=by
 have acv:∀i j,(minpoly k α).natDegree< i+d+2 →
   ((seq α β f w).coeff j).coeff i=0:=by
  intro i j hij
  rw[uli]
  split
  · rename_i hj
    rw[ukX]
    apply sum_eq_zero
    intro l hl
    rcases lt_or_ge (minpoly k α).natDegree (i+l+1) with hlt|hle
    · rw[coeff_eq_zero_of_natDegree_lt hlt,zero_mul]
    · rw[h l (w-j) (by omega) (by omega),mul_zero]
  · exact coeff_zero _
 have hsize:d+2≤(minpoly k α).natDegree:=by
  by_contra! hbad
  apply hs
  ext i j
  rw[acv _ _ (by omega)]
  simp
 have htotal:horizontal (seq α β f w)≤(minpoly k α).natDegree-(d+2):=
  ukF.mpr fun i j hij=>acv _ _ (by omega)
 omega
theorem ukR(hf:ukq α β f d w)(hF:aevalAeval α β F=0)
  (hy:F.natDegree≤j)(hj:j≤w)(hd:horizontal F≤d+1):
  (low w (F*seq α β f w)).coeff j=0:=by
 rw[ukO _ hj]
 have h:∀i∈range (j+1),F.coeff i*phi α f (β^(w-j+i)) =
   phi α f (aeval α (F.coeff i)*β^i*β^(w-j)):=by
  intro i hi
  have:=mem_range.mp hi
  rw[mul_assoc,←pow_add,add_comm i]
  apply uk3
  intro m hm
  have ht:=m6m F i
  exact hf m _ (by omega) (by omega)
 simp_rw [sum_congr rfl h]
 rw[←map_sum,←sum_mul,←Plane.eval_sum (Nat.lt_succ_of_le hy),hF,zero_mul,map_zero]
theorem ukP(hf:ukq α β f d w)(hF:aevalAeval α β F=0)
  (hy:0<F.natDegree)(hd:horizontal F≤d+1):
  (low w (F*seq α β f w)).natDegree<F.natDegree:=by
 suffices (low w (F*seq α β f w)).natDegree≤F.natDegree-1 by omega
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro j hj
 rcases le_or_gt j w with hjw|hjw
 · exact ukR hf hF (by omega) hjw hd
 · rw[fz3,ite_eq_right hjw.not_ge]
end ahk.lMK
end
/- IrisRectRead -/
section
open Polynomial Finset
open scoped Polynomial.Bivariate
namespace ahk.lMK
open Plane
variable{k:Type*} [Field k]{F G Q:k[X][Y]}{A:k[X]}{w d x y:ℕ}
theorem ulb(hlow:∀j≤w,Q.coeff j=0)
  (hhigh:Q.natDegree≤w+y)(hdiv:∀j,A∣Q.coeff j)
  (ht:horizontal Q≤d+A.natDegree)
  (hz:sample d (y-1) A.natDegree (w+1) Q=0):Q=0:=by
 apply AddMonoidAlgebra.ext
 apply Finsupp.ext
 intro j
 rw[coeff_zero]
 by_contra hn
 have hj:w<j:=lt_of_not_ge fun h=>hn (hlow j h)
 have hj':j≤Q.natDegree:=
  le_of_not_gt fun h=>hn (coeff_eq_zero_of_natDegree_lt h)
 have hi:=natDegree_le_of_dvd (hdiv j) hn
 have hsum:=(m6m Q j).trans ht
 have hzero:=uld (i:=(Q.coeff j).natDegree-A.natDegree)
  (j:=j-(w+1)) hz (by omega) (by omega)
 rw[Nat.add_sub_of_le (show w+1≤j by omega),Nat.add_sub_of_le hi,coeff_natDegree] at hzero
 exact leadingCoeff_ne_zero.mpr hn hzero
theorem ulc(hF:F≠0)(hdiv:F∣G)
  (hB:aAv G d w)
  (hz:sample (d-horizontal F) (w-F.natDegree) F.leadingCoeff.natDegree F.natDegree G=0):
  G=0:=by
 obtain⟨H,rfl⟩:=hdiv
 by_cases hH:H=0
 · simp[hH]
 obtain⟨hd,hw⟩:=hB
 rw[ukH hF hH] at hd
 rw[natDegree_mul hF hH] at hw
 have ht:=m6m H H.natDegree
 rw[coeff_natDegree] at ht
 have hzero:=uld (i:=H.leadingCoeff.natDegree) (j:=H.natDegree)
  hz (by omega) (by omega)
 rw[coeff_mul_degree_add_degree,coeff_mul_degree_add_degree] at hzero
 exact False.elim (mul_ne_zero
  (leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hF))
  (leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hH)) hzero)
theorem uln{n:ℕ}(hy:0<y)(hw:y≤w+1)
  (h:(shape (d+x+2) (w+1)).card≤n +
   ((shape (d+2) (w+1-y)).card+(shape (2*x) (y-1)).card)):
  (d+2)*y+(w+2)*x≤n+2*x*y:=by
 simp only[ulm] at h
 have h₁:=congrArg (· * (d+2+1)) (Nat.sub_add_cancel hw)
 rw[Nat.sub_add_cancel (show 1≤y by omega)] at h
 linarith only[h,h₁]
end ahk.lMK
end
section
open Polynomial Finset Module
open scoped Polynomial.Bivariate
namespace ahk.lMK
open Plane
/- IrisRectRank -/
section
variable{k E:Type*} [Field k][Field E][Algebra k E]
variable{α β:E}{f:E →ₗ[k] k}{F:k[X][Y]}{d w:ℕ}
def uk9(α β:E)(f:E →ₗ[k] k)(F:k[X][Y])(d w:ℕ):=
 let x:=horizontal F
 let y:=F.natDegree
 let U:=sample (d+2) (w+1-y) F.leadingCoeff.natDegree y (k:=k)
 let V:=sample (2*x) (y-1) (minpoly k α).natDegree (w+1) (k:=k)
 ((aevalAeval α β).toLinearMap.prod (U.prod (V.comp (comm w (seq α β f w) F)))).comp
  (build (d+x+2) (w+1))
theorem ula(hp:Prime F)(h₀:F.coeff 0≠0)
  (hF:aevalAeval α β F=0)
  (hy:0<F.natDegree)(hw:F.natDegree≤w+1)
  (hd:horizontal F≤d+1)
  (hf:ukq α β f d w)(hs:seq α β f w≠0):
  Function.Injective (uk9 α β f F d w):=by
 apply LinearMap.ker_eq_bot.mp
 apply LinearMap.ker_eq_bot'.mpr
 intro c hc
 let x:=horizontal F
 let y:=F.natDegree
 let m:=d+x+2
 let G:=build m (w+1) c
 let Q:=comm w (seq α β f w) F G
 have hval:aevalAeval α β G=0:=congrArg Prod.fst hc
 have hlead:sample (d+2) (w+1-y) F.leadingCoeff.natDegree y G=0:=
  congrArg (fun v=>v.2.1) hc
 have hslice:sample (2*x) (y-1) (minpoly k α).natDegree (w+1) Q=0:=
  congrArg (fun v=>v.2.2) hc
 have hb:aAv G m (w+1):=m6c c
 have hl:=ukP hf hF hy hd
 have hv:Q.natDegree≤w+y:=ukB rfl hb.2 hl
 have hq:horizontal Q≤2*x+(minpoly k α).natDegree:=by
  have hq₀:horizontal Q≤horizontal G+x+horizontal (seq α β f w):=ukE _ _ _ _
  have h₁:=ulh hf hs
  have h₂:horizontal G≤d+x+2:=hb.1
  omega
 have hz:Q=0:=ulb (fun _ hj=>ukz hj _ _ _) hv
  (fun j=>ukw hF hw hval hb.2 j f) hq hslice
 have hne:=ukN h₀ hs (ulj α β f w)
 have hg:=uky hp hne hl hz
 have he:m-horizontal F=d+2:=by unfold m x;omega
 rw[←he] at hlead
 exact uku (ulc hp.ne_zero hg hb hlead)
theorem ukD[FiniteDimensional k E](hp:Prime F)(h₀:F.coeff 0≠0)
  (hF:aevalAeval α β F=0)
  (hy:0<F.natDegree)(hw:F.natDegree≤w+1)
  (hd:horizontal F≤d+1)
  (hf:ukq α β f d w){i j:ℕ}(hj:j≤w)(hne:f (α^i*β^j)≠0):
  (d+2)*F.natDegree+(w+2)*horizontal F
   ≤ finrank k E+2*horizontal F*F.natDegree:=by
 have hα:=Algebra.IsIntegral.isIntegral (R:=k) α
 have hs:=ulk hα hj hne
 have hi:=ula hp h₀ hF hy hw hd hf hs
 have h:=LinearMap.finrank_le_finrank_of_injective hi
 simp only[finrank_fintype_fun_eq_card,finrank_prod,Fintype.card_coe] at h
 exact uln hy hw h
end
/- IrisRectSpan -/
section
variable{k E:Type*} [Field k][Field E][Algebra k E][FiniteDimensional k E]
variable{α β:E}{f:E →ₗ[k] k}{F:k[X][Y]}{d w:ℕ}
def support(k:Type*)[Field k][Algebra k E](α β:E)(d w:ℕ):Submodule k E:=
 Submodule.span k {v | ∃i j:ℕ,i≤d∧j≤w∧v=α^i*β^j}
theorem ulo(hp:Prime F)(h₀:F.coeff 0≠0)
  (hF:aevalAeval α β F=0)
  (hy:0<F.natDegree)(hw:F.natDegree≤w+1)
  (hd:horizontal F≤d+1)
  (hgen:Algebra.adjoin k ({α,β}:Set E)= ⊤)
  (hn:finrank k E+2*horizontal F*F.natDegree <
   (d+2)*F.natDegree+(w+2)*horizontal F):
  support k α β d w= ⊤ := by
 apply Submodule.dualAnnihilator_eq_bot_iff.mp
 apply(Submodule.eq_bot_iff _).mpr
 intro f hf
 have hv:ukq α β f d w:=fun i j hi hj=>
  (Submodule.mem_dualAnnihilator f).mp hf _
   (Submodule.subset_span ⟨i,j,hi,hj,rfl⟩)
 apply ulC hp hF hy hw hgen
 intro i j hj
 by_contra h
 exact hn.not_ge (ukD hp h₀ hF hy hw hd hv hj h)
theorem nu7(hp:Prime F)(hF:aevalAeval α β F=0)
  (hy:0<F.natDegree)(hw:F.natDegree≤w+1)
  (hd:horizontal F≤d+1)
  (hgen:Algebra.adjoin k ({α,β}:Set E)= ⊤)
  (hn:finrank k E+2*horizontal F*F.natDegree <
   (d+2)*F.natDegree+(w+2)*horizontal F):
  support k α β d w= ⊤ := by
 by_cases hc:F.coeff 0=0
 · obtain⟨h₁,h₂,rfl⟩:=ulf hp hc hF
   have h₃:horizontal F=0:=by
    obtain⟨G,hg⟩:=Polynomial.X_dvd_iff.mpr hc
    have hu:=(hp.irreducible.isUnit_or_isUnit hg).resolve_left
     (fun h=>by simpa using natDegree_eq_zero_of_isUnit h)
    rw[hg,ukH X_ne_zero hu.ne_zero]
    unfold horizontal
    rw[Bivariate.swap_Y,natDegree_C,natDegree_eq_zero_of_isUnit (hu.map Bivariate.swap)]
   rw[h₁,h₃] at hn
   have hgen₀:Algebra.adjoin k ({α}:Set E)= ⊤ := by
    apply top_unique
    rw[←hgen]
    apply Algebra.adjoin_le
    intro x hx
    rcases hx with rfl|hx
    · exact Algebra.subset_adjoin (Set.mem_singleton _)
    · rw[Set.mem_singleton_iff] at hx
      rw[hx]
      exact zero_mem _
   apply top_unique
   rw[←Plane.ulg hgen₀ (show finrank k E≤d+1 by omega) (0:E) w]
   apply Submodule.span_le.mpr
   rintro v ⟨i,j,hij,hj,rfl⟩
   exact Submodule.subset_span ⟨i,j,by omega,hj,rfl⟩
 · exact ulo hp hc hF hy hw hd hgen hn
end
end ahk.lMK
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
/- IrisRectSection -/
noncomputable section
open Polynomial Finset Module
open scoped Polynomial.Bivariate
namespace ahk.lMK
variable{k E:Type*} [Field k][Field E][Algebra k E]
section
variable{α β:E}{F G:k[X][Y]}{d w x y i j:ℕ}
theorem aAv.mul(h:aAv F d w)(h':aAv G x y):
  aAv (F*G) (d+x) (w+y):=
 ⟨(ukI _ _).trans (Nat.add_le_add h.1 h'.1),
  natDegree_mul_le.trans (Nat.add_le_add h.2 h'.2)⟩
theorem aAv.add(h:aAv F d w)(h':aAv G d w):aAv (F+G) d w:=by
 refine⟨?_,natDegree_add_le _ _ |>.trans (max_le h.2 h'.2)⟩
 unfold horizontal
 rw[map_add]
 exact(natDegree_add_le _ _).trans (max_le h.1 h'.1)
theorem aAv.off(h:aAv F d w)(hij:¬(i≤d∧j≤w)):
  (F.coeff j).coeff i=0:=by
 rcases le_or_gt i d with hi|hi
 · rw[coeff_eq_zero_of_natDegree_lt (h.2.trans_lt (show w<j by omega)),coeff_zero]
 · exact ukF.mp h.1 i j hi
theorem aAv.rebuild(h:aAv F d w):
  build d w (sample d w 0 0 F)=F:=by
 ext j i
 by_cases hij:i≤d∧j≤w
 · rw[ukt _ (ukS.mpr hij)]
   change (F.coeff (0+j)).coeff (0+i)=_
   rw[zero_add,zero_add]
 · rw[aAv.off (m6c _) hij,h.off hij]
theorem aAv.aK2(h:aAv F d w)(hz:sample d w 0 0 F=0):F=0:=by
 rw[←h.rebuild,hz,map_zero]
def qrl(k:Type*)[Field k][Algebra k E](α β:E)(d w:ℕ):=
 (aevalAeval α β).toLinearMap.comp (build d w (k:=k))
theorem ulV(h:support k α β d w= ⊤):
  (qrl k α β d w).range= ⊤ := by
 apply top_unique
 rw[←h]
 apply Submodule.span_le.mpr
 rintro v ⟨i,j,hi,hj,rfl⟩
 let F:k[X][Y]:=monomial j (monomial i 1)
 have hb:aAv F d w:=by
  apply aAv.of_coeff
  intro a b hab
  unfold F
  by_cases hbj:b=j
  · subst b
    rw[coeff_monomial_same,coeff_monomial_of_ne _ (show a≠i by omega)]
  · rw[coeff_monomial_of_ne _ hbj,coeff_zero]
 refine⟨sample d w 0 0 F,?_⟩
 change aevalAeval α β (build d w (sample d w 0 0 F))=_
 rw[hb.rebuild]
 unfold F
 rw[←C_mul_X_pow_eq_monomial,←C_mul_X_pow_eq_monomial]
 simp
theorem uma(h:support k α β d w= ⊤):
  ∃f:E →ₗ[k] k[X][Y],(∀e,aevalAeval α β (f e)=e)∧ ∀e,aAv (f e) d w:=by
 obtain⟨r,hr⟩:=LinearMap.exists_rightInverse_of_surjective _ (ulV h)
 exact⟨(build d w).comp r,fun e=>DFunLike.congr_fun hr e,fun _=>m6c _⟩
theorem umc[FiniteDimensional k E](α β:E)
  (h:finrank k E<(d+1)*(w+1)):
  ∃F:k[X][Y],F≠0∧aAv F d w∧aevalAeval α β F=0:=by
 have hker:(qrl k α β d w).ker≠ ⊥ := by
  apply LinearMap.ker_ne_bot_of_finrank_lt
  rw[finrank_fintype_fun_eq_card,Fintype.card_coe,ulm,mul_comm (w+1)]
  exact h
 obtain⟨v,hv,hne⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hker
 exact⟨build d w v,fun hz=>hne (uku hz),m6c v,hv⟩
end
/- IrisRectBezout -/
section
variable{α β:E}{F G:k[X][Y]}{s:E →ₗ[k] k[X][Y]}{n x y:ℕ}
abbrev Coeff(k:Type*) (x y:ℕ):= ↥(shape x y)→k
def compare(s:E →ₗ[k] k[X][Y])(F G:k[X][Y])(n x y:ℕ):=
 let A:=Coeff k (x+n) (y+n)
 let B:=build (x+n) (y+n) (k:=k)
 let R:=(LinearMap.snd k E (A×A))
 let P:=B.comp ((LinearMap.fst k A A).comp R)
 let Q:=B.comp ((LinearMap.snd k A A).comp R)
 let val:=s.comp (LinearMap.fst k E (A×A))
 let C:=val+(LinearMap.mulLeft k F).comp P+(LinearMap.mulLeft k G).comp Q
 ((sample (x+(x+n)) (y+(y+n)) 0 0).comp C).prod
  ((sample n n F.leadingCoeff.natDegree y).comp Q)
theorem ulM(hp:Prime F)(hG:aAv G (horizontal F) F.natDegree)
  (hnd:¬F∣G)(hf:aevalAeval α β F=0)(hg:aevalAeval α β G=0)
  (h₁:∀e,aevalAeval α β (s e)=e)
  (h₂:∀e,aAv (s e) (horizontal F+(horizontal F+n)) (F.natDegree+(F.natDegree+n))):
  Function.Injective (compare s F G n (horizontal F) F.natDegree):=by
 apply LinearMap.ker_eq_bot.mp
 apply LinearMap.ker_eq_bot'.mpr
 rintro ⟨e,p,q⟩ hv
 let x:=horizontal F
 let y:=F.natDegree
 let P:=build (x+n) (y+n) p
 let Q:=build (x+n) (y+n) q
 have hb:aAv F x y:=⟨le_rfl,le_rfl⟩
 have h₃:aAv Q (x+n) (y+n):=m6c q
 have h₄:=((h₂ e).add (hb.mul (m6c p))).add (hG.mul h₃)
 have hz:s e+F*P+G*Q=0:=h₄.aK2 (congrArg Prod.fst hv)
 have hq:sample n n F.leadingCoeff.natDegree y Q=0:=congrArg Prod.snd hv
 have he:=congrArg (aevalAeval (R:=k) α β) hz
 simp only[map_add,map_mul,h₁,hf,hg,zero_mul,add_zero,map_zero] at he
 subst e
 rw[map_zero,zero_add] at hz
 have hd:F∣G*Q:=by
  rw[eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hz)]
  exact dvd_neg.mpr (dvd_mul_right F _)
 have hdiv:=(hp.dvd_or_dvd hd).resolve_left hnd
 have hzq:Q=0:=by
  apply ulc hp.ne_zero hdiv h₃
  rw[show x+n-horizontal F=n by unfold x;omega,show y+n-F.natDegree=n by unfold y;omega]
  exact hq
 rw[hzq,mul_zero,add_zero] at hz
 have hp₀:=uku ((mul_eq_zero.mp hz).resolve_left hp.ne_zero)
 have hq₀:=uku hzq
 rw[hp₀,hq₀]
 rfl
theorem rpM[FiniteDimensional k E](hp:Prime F)
  (hy:0<F.natDegree)(hG:aAv G (horizontal F) F.natDegree)
  (hnd:¬F∣G)(hf:aevalAeval α β F=0)(hg:aevalAeval α β G=0)
  (hgen:Algebra.adjoin k ({α,β}:Set E)= ⊤):
  finrank k E≤2*horizontal F*F.natDegree:=by
 let x:=horizontal F
 let y:=F.natDegree
 let n:=finrank k E
 have h:support k α β (x+(x+n)) (y+(y+n))= ⊤ := by
  apply nu7 hp hf hy (by unfold y;omega) (by unfold x;omega) hgen
  have h₀:n≤n*y:=Nat.le_mul_of_pos_right _ hy
  change n+2*x*y<(x+(x+n)+2)*y+(y+(y+n)+2)*x
  nlinarith [show 0<y from hy]
 obtain⟨s,h₁,h₂⟩:=uma h
 have hi:=ulM hp hG hnd hf hg h₁ h₂
 have hd:=LinearMap.finrank_le_finrank_of_injective hi
 simp only[Coeff,finrank_prod,finrank_fintype_fun_eq_card,Fintype.card_coe,ulm] at hd
 unfold n at hd
 linarith only[hd]
end
/- IrisRectPrime -/
section
variable{α β:E}{F G:k[X][Y]}{d w:ℕ}
theorem ul6(h:F≠0)(hf:aevalAeval α β F=0):
  ∃G:k[X][Y],Prime G∧G∣F∧aevalAeval α β G=0:=by
 induction F using UniqueFactorizationMonoid.induction_on_prime with
 | h₁=>exact(h rfl).elim
 | h₂ x hx=>exact((hx.map (aevalAeval α β)).ne_zero hf).elim
 | h₃ a p ha hp ih=>
  rw[map_mul,mul_eq_zero] at hf
  rcases hf with h₁|h₂
  · exact⟨p,hp,dvd_mul_right _ _,h₁⟩
  obtain⟨q,hq,hdiv,he⟩:=ih ha h₂
  exact⟨q,hq,hdiv.trans (dvd_mul_left _ _),he⟩
theorem ul7[FiniteDimensional k E](α β:E)
  (h:finrank k E<(d+1)*(w+1)):
  ∃F:k[X][Y],Prime F∧aAv F d w∧aevalAeval α β F=0:=by
 obtain⟨F,hne,hb,hf⟩:=umc α β h
 obtain⟨G,hp,hd,hg⟩:=ul6 hne hf
 have hl:=natDegree_le_of_dvd (map_dvd Bivariate.swap hd) (by simpa using hne)
 exact⟨G,hp,⟨hl.trans hb.1,(natDegree_le_of_dvd hd hne).trans hb.2⟩,hg⟩
variable[FiniteDimensional k E]
theorem ul4(hp:Prime F)(hy:0<F.natDegree)
  (hf:aevalAeval α β F=0)(hgen:Algebra.adjoin k ({α,β}:Set E)= ⊤)
  (hn:2*horizontal F*F.natDegree<finrank k E)
  (hG:aAv G (horizontal F) F.natDegree)(hg:aevalAeval α β G=0):
  ∃z:k,z•F=G:=by
 have hd:F∣G:=by
  by_contra hnd
  exact hn.not_ge (rpM hp hy hG hnd hf hg hgen)
 obtain⟨Q,rfl⟩:=hd
 by_cases hq:Q=0
 · exact⟨0,by simp[hq]⟩
 obtain⟨hx,hw⟩:=hG
 rw[ukH hp.ne_zero hq] at hx
 rw[natDegree_mul hp.ne_zero hq] at hw
 have h₁:=eq_C_of_natDegree_eq_zero (show Q.natDegree=0 by omega)
 have h₂:=eq_C_of_natDegree_eq_zero
  (show(Q.coeff 0).natDegree=0 by have:=m6m Q 0;omega)
 refine⟨(Q.coeff 0).coeff 0,?_⟩
 have he:(Q.coeff 0).coeff 0•(1:k[X][Y])=Q:=by
  apply Eq.trans _ (h₁.trans (congrArg C h₂)).symm
  ext i j
  simp only[AddMonoidAlgebra.coeff_smul_apply,coeff_one,coeff_C]
  split_ifs
  · change (Q.coeff 0).coeff 0•((1:k[X]).coeff j)=(C ((Q.coeff 0).coeff 0)).coeff j
    rw[coeff_one,coeff_C]
    split<;>simp
  · simp
 conv_rhs=>rw[←he]
 rw[mul_smul_comm,mul_one]
theorem ulT(hp:Prime F)(hy:0<F.natDegree)
  (hf:aevalAeval α β F=0)(hgen:Algebra.adjoin k ({α,β}:Set E)= ⊤)
  (hn:2*horizontal F*F.natDegree<finrank k E):
  (qrl k α β (horizontal F) F.natDegree).ker =
   Submodule.span k {sample (horizontal F) F.natDegree 0 0 F}:=by
 have hb:aAv F (horizontal F) F.natDegree:=⟨le_rfl,le_rfl⟩
 apply le_antisymm
 · intro v hv
   obtain⟨z,hz⟩:=ul4 hp hy hf hgen hn (m6c v) hv
   apply Submodule.mem_span_singleton.mpr
   refine⟨z,?_⟩
   apply sub_eq_zero.mp
   apply uku
   rw[map_sub,map_smul,hb.rebuild,hz,sub_self]
 · apply Submodule.span_le.mpr
   apply Set.singleton_subset_iff.mpr
   change aevalAeval α β (build _ _ (sample _ _ 0 0 F))=0
   rwa[hb.rebuild]
theorem ulU(hp:Prime F)(hy:0<F.natDegree)
  (hf:aevalAeval α β F=0)(hgen:Algebra.adjoin k ({α,β}:Set E)= ⊤)
  (hn:2*horizontal F*F.natDegree<finrank k E):
  finrank k (qrl k α β (horizontal F) F.natDegree).range =
   horizontal F*F.natDegree+horizontal F+F.natDegree:=by
 have hb:aAv F (horizontal F) F.natDegree:=⟨le_rfl,le_rfl⟩
 have hz:sample (horizontal F) F.natDegree 0 0 F≠0:=
  fun h=>hp.ne_zero (hb.aK2 h)
 have h:=(qrl k α β (horizontal F) F.natDegree).finrank_range_add_finrank_ker
 rw[ulT hp hy hf hgen hn,finrank_span_singleton hz,finrank_fintype_fun_eq_card,
  Fintype.card_coe,ulm] at h
 linarith only[h]
end
end ahk.lMK
end
/- IrisRectThin -/
namespace ahk.lMK
structure Test(c s v:ℚ):Prop where
 cost:4≤c
 width:2≤ s
 abu:2*s≤c
 pos:0<v
 small:v<1/2
 root:(1+2*v)^2≤4*c*v
structure atF(c v J n a j:ℚ):Prop where
 horizontal:a*J≤n
 vertical:j*c≤J
 area:a*j≤v*n
variable{c s v J A a j n:ℚ}
theorem Test.umd(h:Test c s v){u:ℚ}(hu:u≤1)
  (hq:4*c*u≤(1+2*u)^2):u≤v:=by
 by_contra! hlt
 have h₀:0<c-1-u-v:=by linarith only[h.cost,h.small,hu]
 linarith only[h.root,hq,mul_pos (sub_pos.mpr hlt) h₀]
theorem Test.thin(h:Test c s v)(hn:0<n)(hJ:0<J)
  (ha:0≤a)(hj:0≤j)(h₁:a*J≤ s*n)(h₂:j*s≤J)
  (hA:c*n≤A*J)(hcut:A*j+J*a≤n+2*a*j):atF c v J n a j:=by
 have hs:0<s:=by linarith only[h.width]
 have hA':2*a≤A:=by
  apply le_of_mul_le_mul_right _ hJ
  linarith only[h₁,hA,mul_le_mul_of_nonneg_right h.abu hn.le]
 have hJ':2*j≤J:=by
  linarith only[h₂,mul_le_mul_of_nonneg_right h.width hj]
 have h₃:A*j≤n:=by
  linarith only[hcut,mul_le_mul_of_nonneg_left hJ' ha]
 have h₄:J*a≤n:=by
  linarith only[hcut,mul_le_mul_of_nonneg_right hA' hj]
 have h₅:a*j≤n:=by
  apply le_of_mul_le_mul_right _ hs
  linarith only[h₁,mul_le_mul_of_nonneg_left h₂ ha]
 refine⟨by linarith only[h₄],?_,?_⟩
 · apply le_of_mul_le_mul_right _ hn
   linarith only[mul_le_mul_of_nonneg_right hA hj,mul_le_mul_of_nonneg_right h₃ hJ.le]
 · apply(div_le_iff₀ hn).mp
   apply h.umd ((div_le_one hn).mpr h₅)
   have h₆:0≤A:=by linarith only[hA',ha]
   have h₇:0≤A*j+J*a:=by positivity
   have h₈:=pow_le_pow_left₀ h₇ hcut 2
   have h₉:=mul_le_mul_of_nonneg_right hA (mul_nonneg ha hj)
   field_simp
   linarith only[h₈,h₉,sq_nonneg (A*j-J*a)]
end ahk.lMK
/- IrisRectAlternative -/
section
noncomputable section
open Polynomial Finset Module
open scoped Polynomial.Bivariate
namespace ahk.lMK
variable{c s v:ℚ}{n J:ℕ}
def dQP(c:ℚ)(n J:ℕ):= ⌊c*n/J⌋₊
theorem Test.box(h:Test c s v)(hJ:0<J)(n:ℕ):
  ∃d w:ℕ,d≤dQP c n J∧w≤J∧(d:ℚ)*J≤ s*n ∧
   (w:ℚ)*s≤J∧n<(d+1)*(w+1):=by
 have hs:0<s:=by linarith only[h.width]
 have hj:0<(J:ℚ):=by exact_mod_cast hJ
 have h₀:s*(n:ℚ)/J≤c*n/J:=by
  have hsc:s≤c:=by linarith only[h.abu,hs]
  gcongr
 have h₁:0≤ s*(n:ℚ)/J:=by positivity
 have h₂:(J:ℚ)/s≤J:=by
  apply(div_le_iff₀ hs).mpr
  linarith only[mul_le_mul_of_nonneg_left h.width hj.le,hj]
 have h₃:0≤(J:ℚ)/s:=by positivity
 let d:= ⌊s*(n:ℚ)/J⌋₊
 let w:= ⌊(J:ℚ)/s⌋₊
 have hd:(d:ℚ)≤ s*n/J:=Nat.floor_le h₁
 have hw:(w:ℚ)≤J/s:=Nat.floor_le h₃
 refine⟨d,w,Nat.le_floor (hd.trans h₀),Nat.cast_le.mp (hw.trans h₂),
  (le_div_iff₀ hj).mp hd,(le_div_iff₀ hs).mp hw,?_⟩
 have h₄:s*(n:ℚ)/J<(d:ℚ)+1:=Nat.lt_floor_add_one _
 have h₅:(J:ℚ)/s<(w:ℚ)+1:=Nat.lt_floor_add_one _
 have hp:(n:ℚ)<((d:ℚ)+1)*((w:ℚ)+1):=by
  calc
   _=(s*n/J)*(J/s):=by field_simp
   _<_:=mul_lt_mul_of_nonneg_of_pos h₄ h₅.le h₁ (by positivity)
 exact_mod_cast hp
theorem Test.cap(_h:Test c s v)(hJ:0<J)(n:ℕ):
  c*n≤((dQP c n J:ℚ)+2)*J:=by
 have hj:0<(J:ℚ):=by exact_mod_cast hJ
 have h₀:c*n/J<(dQP c n J:ℚ)+1:=Nat.lt_floor_add_one _
 linarith only[(div_lt_iff₀ hj).mp h₀,hj]
variable{k E:Type*} [Field k][Field E][Algebra k E][FiniteDimensional k E]
variable{α β:E}
theorem Test.alternative(h:Test c s v)(hJ:0<J)
  (hgen:Algebra.adjoin k ({α,β}:Set E)= ⊤):
  support k α β (dQP c (finrank k E) J) J= ⊤ ∨
  ∃F:k[X][Y],Prime F∧aevalAeval α β F=0 ∧
   ((F.natDegree=0∧(horizontal F:ℚ)*J≤ s*finrank k E) ∨
    (0<F.natDegree∧atF c v J (finrank k E) (horizontal F) F.natDegree ∧
    finrank k (qrl k α β (horizontal F) F.natDegree).range =
     horizontal F*F.natDegree+horizontal F+F.natDegree)):=by
 let n:=finrank k E
 let A:=dQP c n J
 have hn:0<(n:ℚ):=Nat.cast_pos.mpr finrank_pos
 have hj:0<(J:ℚ):=Nat.cast_pos.mpr hJ
 obtain⟨d,w,hd,hw,hd',hw',hsize⟩:=h.box hJ n
 obtain⟨F,hp,hgrid,hf⟩:=ul7 α β hsize
 have ha:(horizontal F:ℚ)*J≤ s*n:=
  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hgrid.1) hj.le).trans hd'
 rcases Nat.eq_zero_or_pos F.natDegree with hz|hz
 · exact .inr ⟨F,hp,hf,.inl ⟨hz,ha⟩⟩
 have hv:(F.natDegree:ℚ)*s≤J:=
  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hgrid.2)
   (show 0≤ s by linarith only[h.width])).trans hw'
 by_cases hcut:n+2*horizontal F*F.natDegree <
   (A+2)*F.natDegree+(J+2)*horizontal F
 · exact .inl (nu7 hp hf hz (by have:=hgrid.2;omega)
    ((hgrid.1.trans hd).trans (Nat.le_succ _)) hgen hcut)
 have h₀:(A+2:ℚ)*F.natDegree+(J+2:ℚ)*horizontal F ≤
   n+2*(horizontal F:ℚ)*F.natDegree:=by exact_mod_cast le_of_not_gt hcut
 have h₁:(A+2:ℚ)*F.natDegree+(J:ℚ)*horizontal F ≤
   n+2*(horizontal F:ℚ)*F.natDegree:=by
  linarith only[h₀,Nat.cast_nonneg (α:=ℚ) (horizontal F)]
 have hh:=h.thin hn hj (Nat.cast_nonneg _) (Nat.cast_nonneg _) ha hv (h.cap hJ n) h₁
 have h₂:2*(horizontal F:ℚ)*F.natDegree<n:=by
  linarith only[hh.area,mul_lt_mul_of_pos_right h.small hn]
 exact .inr ⟨F,hp,hf,.inr ⟨hz,hh,ulU hp hz hf hgen (by exact_mod_cast h₂)⟩⟩
end ahk.lMK
end
end
/- IrisCensusPrice -/
namespace ahk.aae
def p:ℚ:=2130706433
def scale:ℚ:=1000000000000000
def v:ℚ:=157/5000
def μ(u:ℚ):=max (23/5000/u) (1/3)
def error(u n n' H:ℚ):=35*n'+n+600000000*(41/20000)*u*H
def aav(u n n' H:ℚ):=μ u*p*n+error u n n' H
theorem p_pos:0<p:=by norm_num[p]
theorem gj8:0<scale:=by norm_num[scale]
theorem test:lMK.Test 9 3 v:=by constructor<;>norm_num[v]
structure hGu(u n n' H:ℚ):Prop where
 time:155/20000≤u
 degree:0<n
 reverse:0≤n'
 height:0≤H
 cap:u*n'≤551/10000*p
inductive bGG(n n' H N:ℚ):Prop where
 | value (bound:N≤8900*H)
 | seed (bound:N≤p*3*n/1000+n')
 | rectangle (bound:N≤8900/1000*(9*n*n'/1000+1000*H))
 | relation {a j δ:ℚ}
   (ha:1≤a)(hj:1≤j)(hn:lMK.atF 9 v 1000 n a j)
   (hd:δ*n≤(a*j+a+j)*(a*n'+j*H))
   (bound:N≤89/10*j*(p*a+δ)+j)
variable{u n n' H N a j δ:ℚ}
theorem μ_min(u:ℚ):1/3≤μ u:=le_max_right _ _
theorem μ_pos(u:ℚ):0<μ u:=lt_of_lt_of_le (by norm_num) (μ_min u)
theorem hGu.pos(h:hGu u n n' H):0<u:=by linarith only[h.time]
theorem hGu.small(h:hGu u n n' H):n'≤(25/2)*(μ u*p):=by
 apply le_trans _ (mul_le_mul_of_nonneg_left
  (mul_le_mul_of_nonneg_right (le_max_left _ _) p_pos.le) (by norm_num))
 rw[div_mul_eq_mul_div _ u p,←mul_div_assoc]
 apply(le_div_iff₀ h.pos).mpr
 linarith only[h.cap,p_pos]
theorem hGu.ajE(h:hGu u n n' H):9400*H≤600000000*(41/20000)*u*H:=
 mul_le_mul_of_nonneg_right (by linarith only[h.time]) h.height
theorem hGu.rectangle(h:hGu u n n' H):
  8900/1000*(9*n*n'/1000+1000*H)≤aav u n n' H:=by
 have h₀:8900/1000*9*n'/1000≤μ u*p:=by
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) p_pos.le)
  rw[div_mul_eq_mul_div _ u p]
  apply(le_div_iff₀ h.pos).mpr
  linarith only[h.cap,p_pos]
 unfold aav error
 linarith only[mul_le_mul_of_nonneg_right h₀ h.degree.le,h.ajE,h.reverse,h.height,h.degree]
theorem hGu.value(h:hGu u n n' H):8900*H≤aav u n n' H:=by
 apply le_trans _ h.rectangle
 linarith only[mul_nonneg h.degree.le h.reverse]
theorem hGu.seed(h:hGu u n n' H):p*3*n/1000+n'≤aav u n n' H:=by
 have hh:=mul_le_mul_of_nonneg_right (μ_min u) (mul_nonneg p_pos.le h.degree.le)
 unfold aav error
 linarith only[hh,h.ajE,h.reverse,h.height,h.degree,mul_nonneg p_pos.le h.degree.le]
theorem hGu.rUM(h:hGu u n n' H)(ha:1≤a)(hj:1≤j)
  (hn:lMK.atF 9 v 1000 n a j)
  (hd:δ*n≤(a*j+a+j)*(a*n'+j*H)):
  j*δ≤(v+1/1000)*v*n*n'+v*(1000/9)*n'+(5/2)*v*(1000/9)^2*H:=by
 have hv:=test.pos
 have h₀:0≤a:=by linarith only[ha]
 have h₁:0≤j:=by linarith only[hj]
 have h₂:a*j+a≤(v+1/1000)*n:=by linarith only[hn.area,hn.horizontal]
 have h₃:j≤1000/9:=by linarith only[hn.vertical]
 have h₄:a*j+a+j≤(5/2)*v*n:=by
  have hx:=hn.horizontal
  have hu:=hn.area
  unfold v at hu ⊢
  linarith only[hx,hu,mul_le_mul_of_nonneg_right ha h₁,h.degree]
 have h₅:=mul_le_mul h₂ hn.area (mul_nonneg h₀ h₁)
  (mul_nonneg (by positivity) h.degree.le)
 have h₆:=mul_le_mul hn.area h₃ h₁ (mul_nonneg hv.le h.degree.le)
 have h₇:=mul_le_mul h₄ (pow_le_pow_left₀ h₁ h₃ 2) (sq_nonneg _)
  (mul_nonneg (by positivity) h.degree.le)
 apply le_of_mul_le_mul_right _ h.degree
 linarith only[mul_le_mul_of_nonneg_left hd h₁,mul_le_mul_of_nonneg_right h₅ h.reverse,
  mul_le_mul_of_nonneg_right h₆ h.reverse,mul_le_mul_of_nonneg_right h₇ h.height]
theorem hGu.relation(h:hGu u n n' H)(ha:1≤a)(hj:1≤j)
  (hn:lMK.atF 9 v 1000 n a j)
  (hd:δ*n≤(a*j+a+j)*(a*n'+j*H)):
  89/10*j*(p*a+δ)+j≤aav u n n' H:=by
 have h₀:=h.rUM ha hj hn hd
 have h₁:=mul_le_mul_of_nonneg_left hn.area p_pos.le
 have h₂:=mul_le_mul_of_nonneg_left h.small h.degree.le
 have h₃:j≤n:=by
  have h₄:=mul_le_mul_of_nonneg_right ha (show 0≤j by linarith only[hj])
  have h₅:=mul_le_mul_of_nonneg_right test.small.le h.degree.le
  linarith only[h₄,h₅,hn.area,h.degree]
 have h₄:=mul_le_mul_of_nonneg_right (μ_min u) (mul_nonneg p_pos.le h.degree.le)
 unfold v at h₀ h₁
 unfold aav error
 linarith only[h₀,h₁,h₂,h₃,h₄,h.ajE,h.height,h.reverse,mul_nonneg p_pos.le h.degree.le]
theorem bGG.bound(h:hGu u n n' H)(hc:bGG n n' H N):
  N≤aav u n n' H:=by
 cases hc with
 | value he=>exact he.trans h.value
 | seed he=>exact he.trans h.seed
 | rectangle he=>exact he.trans h.rectangle
 | relation ha hj hn hd he=>exact he.trans (h.relation ha hj hn hd)
end ahk.aae
namespace ahk.Dual
section
open aae
/- IrisDualFrame -/
section
def θ:ℚ:=28896/88024
def A:ℚ:=3612000/88024
def B:ℚ:=277200/88024
def V:ℚ:=92151602049024/682029720077824
def E₁:ℚ:=15803/1000
def E₂:ℚ:=404/27
def gap:ℚ:=41/20000
def norm(E:ℚ):=4*B*V*E
def ul9(E:ℚ):=4*A*V*E
theorem ulZ:0<gap:=by norm_num[gap]
theorem hEi:0<B:=by norm_num[B]
theorem ulD:0<A:=by norm_num[A]
theorem hHe:0<V:=by norm_num[V]
theorem θ_pos:0<θ:=by norm_num[θ]
theorem norm_pos{E:ℚ}(h:0<E):0<norm E:=
 mul_pos (mul_pos (mul_pos (by norm_num) hEi) hHe) h
structure Frame(P:Phase) (E:ℚ):Prop where
 positive:0<E
 ga9:val 101000000*(E+2)≤val P.C
 side:val P.s≤V*E
 base:P.base*p*norm E≤ scale
 axis:val P.axis*norm E≤1
 order:P.a4b≤P.hLi
 a4b:3*P.a4b*(23/5000:ℚ)*(155/20000-gap)≤P.hLi*(155/20000:ℚ)^2
 hLi:3*P.hLi*(23/5000:ℚ)*(261/20000-gap)≤P.hLi*(261/20000:ℚ)^2
 eta:P.hLi*p*norm E*E≤3*gap*scale
 cap:(8477/200)*ul9 E*E≤551/10000*p*gap
 forward:(8477/200)*norm E*E≤15/2000*p*gap
 line:P.L₀+122920*θ≤P.L
 high:2*max (122920+(P.L₀:ℚ)) (P.L₀/θ)≤P.L₂
theorem ulW:Frame first E₁:=by
 constructor<;>norm_num[first,E₁,A,B,V,θ,norm,ul9,gap,p,scale,val,unit,
  Certificate.rat,max_def]
theorem ulX:Frame second E₂:=by
 constructor<;>norm_num[second,E₂,A,B,V,θ,norm,ul9,gap,p,scale,val,unit,
  Certificate.rat,max_def]
end
/- IrisCensusRate -/
section
variable{r u t E:ℚ}{P:Phase}{z:Entry}
theorem ulP{k l:ℕ}(hu:t≤u)(ht:2*gap≤t)
  (hr:0≤r)(hru:r≤u-gap)(hk:k≤l)
  (h:3*k*(23/5000:ℚ)*(t-gap)≤l*t^2):
  k*r*μ u≤l*u/3:=by
 have ht':0<t:=by linarith only[ulZ,ht]
 have hu':=ht'.trans_le hu
 have hw:r*t^2≤(t-gap)*u^2:=by
  have hh:gap*t≤(t-gap)*u:=
   (mul_le_mul_of_nonneg_right (by linarith only[ht]:gap≤t-gap) ht'.le).trans
    (mul_le_mul_of_nonneg_left hu (by linarith only[ht,ulZ]))
  linarith only[mul_le_mul_of_nonneg_right hru (sq_nonneg t),
   mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hh)]
 unfold μ
 rw[mul_max_of_nonneg _ _ (mul_nonneg (Nat.cast_nonneg _) hr)]
 apply max_le
 · rw[←mul_div_assoc]
   apply(div_le_iff₀ hu').mpr
   apply le_of_mul_le_mul_right _ (pow_pos ht' 2)
   linarith only[mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α:=ℚ) k),
    mul_le_mul_of_nonneg_right h (sq_nonneg u)]
 · have h₀:(k:ℚ)*r≤l*u:=mul_le_mul (Nat.cast_le.mpr hk)
    (by linarith only[hru,ulZ]) hr (Nat.cast_nonneg _)
   linarith only[h₀]
theorem Frame.ulS(h:Frame P E)(ha:Active z r):
  P.eta r*μ (z.t-9/20000)≤P.hLi*(z.t-9/20000)/3:=by
 obtain⟨ht,hr,hu⟩:=ha
 norm_num[val,unit,Certificate.rat] at ht hu
 have hv:r≤z.t-9/20000-gap:=by unfold gap;linarith only[hu]
 unfold Phase.eta
 split
 · exact ulP (by linarith only[ht]) (by norm_num[gap]) hr.le hv h.order h.a4b
 · rename_i hn
   norm_num[val,unit,Certificate.rat] at hn
   split
   · rename_i hh
     norm_num[val,unit,Certificate.rat] at hh
     have hz:69/5000≤z.t-9/20000:=by linarith only[hu,hh]
     have he:μ (z.t-9/20000)=1/3:=by
      apply max_eq_right
      apply(div_le_iff₀ (by linarith only[hz])).mpr
      linarith only[hz]
     rw[he]
     have hx:r+val 205000≤z.t-9/20000:=by
      norm_num[val,unit,Certificate.rat]
      linarith only[hu]
     linarith only[mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α:=ℚ) P.hLi)]
   exact ulP (by linarith only[hu,hn]) (by norm_num[gap]) hr.le hv le_rfl h.hLi
theorem Frame.ulQ(h:Frame P E)(ha:Active z r){n:ℚ}(hn:0≤n):
  P.eta r*(μ (z.t-9/20000)*p*n/scale) ≤
   (z.t-9/20000)*gap*n/(norm E*E):=by
 have hu:0<z.t-9/20000:=by
  have h₀:=ha.1
  norm_num[val,unit,Certificate.rat] at h₀
  linarith only[h₀]
 have hh:=norm_pos h.positive
 have hk:=h.positive
 have hp:=p_pos
 have hs:=gj8
 rw[←mul_div_assoc,div_le_div_iff₀ hs (by positivity)]
 have h₁:=mul_le_mul_of_nonneg_right (h.ulS ha)
  (show 0≤p*n*(norm E*E) by positivity)
 have h₂:=mul_le_mul_of_nonneg_right h.eta (mul_nonneg hu.le hn)
 linarith only[h₁,h₂]
theorem Frame.ulK(h:Frame P E)(ha:val 820000<z.t)
  {n n' H:ℚ}(hn:0<n)(hn':0≤n')(hh:0≤H)
  (hcap:(z.t-9/20000)*gap*n'≤(8477/200)*ul9 E*E):
  hGu (z.t-9/20000) n n' H:=by
 norm_num[val,unit,Certificate.rat] at ha
 refine⟨by linarith only[ha],hn,hn',hh,?_⟩
 apply le_of_mul_le_mul_right _ ulZ
 linarith only[hcap,h.cap]
theorem Frame.ulL(h:Frame P E)(ha:val 820000<z.t)
  {n:ℚ}(hn:0≤n)(hcap:(z.t-9/20000)*gap*n≤(8477/200)*norm E*E):n<p:=by
 norm_num[val,unit,Certificate.rat] at ha
 have hh:=hcap.trans h.forward
 unfold gap at hh
 linarith only[hh,mul_le_mul_of_nonneg_right ha.le hn,p_pos]
end
end
section
open Certificate
/- IrisDualDirect -/
section
structure ps8(P:Phase) (z:Entry):Prop extends z.Basic where
 inside:val P.s*z.Q≤z.H
 front:z.G/2≤z.H
 sww:z.G/2≤z.J
 limit:z.N≤265
structure bGG(z:Entry) (u ρ top:ℚ):Prop where
 cost:z.G/2+u*z.N≤z.H
 side:z.G/2+ρ*u*z.N≤z.J
 limit:z.N≤top
variable{P:Phase}{z:Entry}{w:Weights}{p:Parameters}{f:Family}
variable{q b l u ρ top:ℕ}{x y:ℚ}
theorem ps8.sex(h:ps8 P z)(hq:val q*z.N≤z.Q):
  val (times P.s q)*z.N≤z.H:=by
 apply le_trans (mul_le_mul_of_nonneg_right (gcj _ _) h.afs)
 rw[mul_assoc]
 exact(mul_le_mul_of_nonneg_left hq (gcn _)).trans h.inside
theorem bGG.round(h:bGG z x y (val top))(hn:0≤z.N)
  (hu:val u≤x)(hρ:val ρ≤y):bGG z (val u) (val ρ) (val top):=by
 have hr:=mul_le_mul hρ hu (gcn _) ((gcn _).trans hρ)
 exact⟨(add_le_add_right (mul_le_mul_of_nonneg_right hu hn) _).trans h.cost,
  (add_le_add_right (mul_le_mul_of_nonneg_right hr hn) _).trans h.side,h.limit⟩
theorem bGG.direct(h:bGG z (val u) (val ρ) (val top))
  (hl:val l≤z.G):
  val («over» l top)*z.N ≤ z.G :=
 (mul_le_mul_of_nonneg_left h.limit (gcn _)).trans ((gbW _ _).trans hl)
theorem bGG.kCH(h:bGG z (val u) (val ρ) (val top))
  (hb:z.H≤val b)(hl:val l≤z.G)(hz:z.Basic):
  val («over» (times l u) (b-l/2))*z.N ≤ z.G := by
 let y:=b-l/2
 have hu:val u*z.N≤val y:=by
  unfold y
  rw[gco]
  apply le_max_of_le_right
  linarith only[h.cost,hb,hl,m63 l]
 rcases Nat.eq_zero_or_pos y with hy|hy
 · change val («over» _ y)*z.N ≤ z.G
   rw[hy]
   simp [«over»,hz.degree]
 have hr : val («over» (times l u) y)*val y ≤ z.G*val u :=
  ((gbW _ _).trans (gcj _ _)).trans (mul_le_mul_of_nonneg_right hl (gcn _))
 apply le_of_mul_le_mul_right _ (val_pos hy)
 linarith only[mul_le_mul_of_nonneg_right hr hz.afs,mul_le_mul_of_nonneg_left hu hz.degree]
def Score.direct(s:Score)(P:Phase)(f:Family)(l u b top ρ q:ℕ):Bool:=
 let g:=khF l u b top
 s.pass f g (max (g/2+u) (times P.s q)) (g/2+times ρ u) q
theorem bGG.lower(h:bGG z (val u) (val ρ) (val top))
  (hc:ps8 P z)(hf:z.family=f)
  (hb:z.H≤val b)(hl:val l≤z.G)
  (hq:val q*z.N≤z.Q):
  let g:=khF l u b top
  aOK z f g (max (g/2+u) (times P.s q)) (g/2+times ρ u) q:=by
 let g:=khF l u b top
 have h₁:val g*z.N≤z.G:=by
  unfold g khF
  rw[val_max,max_mul_of_nonneg _ _ hc.afs]
  exact max_le (h.direct hl) (h.kCH hb hl hc.toBasic)
 have h₂:val (g/2)*z.N≤z.G/2:=by
  linarith only[h₁,mul_le_mul_of_nonneg_right (m63 g) hc.afs]
 refine⟨hf,h₁,?_,?_,hq⟩
 · rw[val_max,max_mul_of_nonneg _ _ hc.afs,val_add]
   exact max_le (by linarith only[h₂,h.cost]) (hc.sex hq)
 · rw[val_add]
   linarith only[h₂,h.side,mul_le_mul_of_nonneg_right (gcj ρ u) hc.afs]
theorem Score.ulO{t:ℕ}
  (hr:bGG z (val u) (val ρ) (val top))
  (hc:ps8 P z)(hf:z.family=f)
  (hb:z.H≤val b)(hl:val l≤z.G)
  (hq:val q*z.N≤z.Q)(hz:z.t≤val t)
  (hs:(w.atTime p t).direct P f l u b top ρ q=true):
  z.N≤w.charge p z:=
 Score.sound hz hc.afs (hr.lower hc hf hb hl hq) hs
end
/- IrisDualSmall -/
section
def Phase.gb6(P:Phase)(x:ℚ):=max (val 6000000) (val P.proper*(x+35))
def Phase.gbc(P:Phase)(x:ℚ):=val P.curve*(x+38)^2
def Phase.umb(P:Phase)(W:aj0):=
 max 6000000 (gch P.proper (W.C+35*unit))
def Phase.ulN(P:Phase)(W:aj0):=
 let x:=max W.G W.H+38*unit
 gch P.curve (gch x x)
inductive Small(P:Phase) (z:Entry):Prop where
 | front (hf:z.family= .base) (he:∀x≥z.H,z.N≤P.gb6 x*z.H)
 | back (hf:z.family= .base) (he:z.N≤val 3030000*z.J)
 | proper (hf:z.family= .front∨z.family= .full)
   (he:∀x≥z.sG,z.sH≤x→z.N≤P.gbc x*z.H)
def Score.small(s:Score)(P:Phase)(W:aj0):Bool:=
 let q:=P.ucX W.r 0
 s.pass .base 0 («over» unit (P.umb W)) 0 q &&
  s.pass .base 0 0 («over» unit 3030000) q &&
  s.pass .front 0 («over» unit (P.ulN W)) 0 q
variable{P:Phase}{z:Entry}{w:Weights}{p:Parameters}{W:aj0}
theorem Phase.gb7(P:Phase)(W:aj0):
  P.gb6 (val W.C)≤val (P.umb W):=by
 unfold gb6 umb
 rw[val_max]
 have h:=gbE P.proper (W.C+35*unit)
 rw[val_add,gcq] at h
 norm_num at h
 exact max_le_max le_rfl h
theorem Phase.gbd(P:Phase)(W:aj0):
  P.gbc (val (max W.G W.H))≤val (P.ulN W):=by
 let x:=max W.G W.H+38*unit
 have h:=(mul_le_mul_of_nonneg_left (gbE x x) (gcn P.curve)).trans
  (gbE _ _)
 have he:val x=val (max W.G W.H)+38:=by rw[show x=_ from rfl,val_add,gcq];norm_num
 change val P.curve*(val (max W.G W.H)+38)^2≤_
 rw[←he,sq]
 exact h
theorem gbu{x:ℚ}{u:ℕ}(hx:0≤x)(hh:z.N≤val u*x):
  val («over» unit u)*z.N ≤ x := by
 have h:=gbW unit u
 rw[val_unit] at h
 linarith only [mul_le_mul_of_nonneg_left hh (gcn («over» unit u)),
  mul_le_mul_of_nonneg_right h hx]
theorem Score.aSP(hp:0<P.C)(hw:W.gaT z)
  (hb:z.Basic)(hc:Small P z)(hq:P.aEk z)
  (hs:(w.atTime p W.t).small P W=true):z.N≤w.charge p z:=by
 simp only[small,Bool.and_eq_true] at hs
 obtain⟨⟨h₁,h₂⟩,h₃⟩:=hs
 have hq':=hq.kBB hp hb hw
 have hg:val 0*z.N≤z.G:=by simpa using hb.degree
 have hh:val 0*z.N≤z.H:=by simpa using hb.height
 have hj:val 0*z.N≤z.J:=by simpa using hb.reverse
 cases hc with
 | front hf he=>
  have hu:=gbu hb.height ((he _ hw.front).trans
   (mul_le_mul_of_nonneg_right (P.gb7 _) hb.height))
  exact Score.sound hw.right hb.afs ⟨hf,hg,hu,hj,hq'⟩ h₁
 | back hf he=>
  exact Score.sound hw.right hb.afs ⟨hf,hg,hh,gbu hb.reverse he,hq'⟩ h₂
 | proper hf he=>
  have hl:=hw.G.trans (val_le.mpr (le_max_left W.G W.H))
  have hr:=hw.H.trans (val_le.mpr (le_max_right W.G W.H))
  have hu:=gbu hb.height ((he _ hl hr).trans
   (mul_le_mul_of_nonneg_right (P.gbd _) hb.height))
  rcases hf with hf|hf
  · exact Score.sound hw.right hb.afs ⟨hf,hg,hu,hj,hq'⟩ h₃
  · exact Score.sound hw.right hb.afs ⟨hf,hg,hu,hj,hq'⟩ h₃
def Weights.free(w:Weights)(P:Phase):=
 decide (unit*unit≤w.X*P.ucX 5060000 0)
theorem Weights.ulY(hp:0<P.C)
  (h:w.free P=true)(ht:z.t=val 5310000)
  (hb:z.Basic)(hf:z.family= .base)
  (hq:P.aEk z):z.N≤w.charge p z:=by
 have ha:Active z (val 5060000):=by
  unfold Active
  rw[ht]
  norm_num[val,unit,rat]
 have hh:val (P.ucX 5060000 0)*z.N≤z.Q:=by
  apply le_trans _ (hq _ ha)
  apply mul_le_mul_of_nonneg_right _ hb.afs
  unfold Phase.ucX Phase.j9K
  rw[val_min,val_max,Phase.ucE,val_zero]
  exact min_le_min le_rfl (max_le_max (Phase.gba hp (by decide)) le_rfl)
 apply Score.sound (p:=p) (w:=w) ht.le hb.afs
  (f:= .base) (g:=0) (h:=0) (j:=0)
  ⟨hf,by simpa using hb.degree,by simpa using hb.height,by simpa using hb.reverse,hh⟩
 simpa[Weights.free,Score.pass,Weights.atTime,Family.gcm,Family.gcl] using h
end
/- IrisDualAxis -/
section
structure ajz where
 family:Family
 G:ℕ
 H:ℕ
 J:ℕ
 g:ℕ
 h:ℕ
 j:ℕ
 z:ℕ
 root:ℕ
 wide:Bool
def ajz.tick(a:ajz):ℕ:=if a.wide then
  match a.family with
  | .weak=>9
  | .base | .front=>8
  | _=>24
 else 23
def ajz.check(a:ajz):Bool:=
 decide ((a.root+a.tick*a.z)^2≤4*52152*a.z*unit∧(a.z=0→a.root=0))
/-- Near the right end of a window we can use a second supporting
line for the reciprocal, because the admissible degree times the
elapsed time is bounded by the phase constant. -/
def Phase.dWr(P:Phase)(r:ℚ):ℚ:=
 if P.L≤51786∧P.C≤1800000000 then
  min (val P.ajE) (max 0 (1565/100-307*r))
 else val P.ajE
def Phase.ulI(P:Phase)(n:ℕ):ℕ:=
 if P.L≤51786∧P.C≤1800000000 then
  min P.ajE (1565000000-307*n)
 else P.ajE
theorem Phase.ulJ(P:Phase)(n:ℕ):
  val (P.ulI n)=P.dWr (val n):=by
 unfold ulI dWr
 split
 · rw[val_min,gco,gcp]
   norm_num[val,unit,Certificate.rat]
 rfl
def Phase.gaP(P:Phase)(z:Entry)(tick:ℕ)(x:ℚ):Prop:=
 ∀r,Active z r→ ∀u,
  (∀d:ℚ,0<d→d*r≤val P.C →
   u≤52152*r/d+x*r*max 0 (d-tick)) →
  P.j9K r (val P.axis*max 0 (u-P.dWr r*r))*z.N≤z.Q
structure ajz.Matches(a:ajz) (P:Phase) (z:Entry):Prop where
 family:z.family=a.family
 G:val a.G≤z.G
 H:val a.H≤z.H
 J:val a.J≤z.J
 g:val a.g*z.N≤z.G
 h:val a.h*z.N≤z.H
 j:val a.j*z.N≤z.J
 agx:if a.z=0 then P.aEk z else P.gaP z a.tick (val a.z)
def ajz.aaP(a:ajz)(P:Phase)(r:ℕ):ℕ:=
 let tangent:=times a.root r
 if a.z*P.C^2≤52152*r^2*unit∧a.tick*r≤P.C then
  max tangent («over» (times (52152*r) r) P.C + times a.z (P.C-a.tick*r))
 else tangent
def ajz.rate(a:ajz)(P:Phase)(r:ℕ):ℕ:=
 if a.z=0 then 0 else
 times P.axis (a.aaP P r-gch (P.ulI r) r)
variable{a:ajz}{P:Phase}{z:Entry}{W:aj0}{r d:ℚ}
theorem ajz.gb3(hc:a.check=true):
  (val a.root+a.tick*val a.z)^2≤4*52152*val a.z:=by
 obtain⟨hs,_⟩:=of_decide_eq_true hc
 have hh:=Nat.cast_le (α:=ℚ) |>.mpr hs
 push_cast at hh
 unfold val rat
 have hu:=gck
 field_simp
 linarith only[hh]
theorem ajz.tangent(hc:a.check=true)(hr:0<r)(hd:0<d):
  val a.root*r≤52152*r/d+val a.z*r*max 0 (d-a.tick):=by
 have hx:=gb3 hc
 have hu:(val a.root+a.tick*val a.z)*d≤52152+val a.z*d^2:=by
  by_contra! hlt
  have hp:=mul_pos (by norm_num:(0:ℚ)<4*52152) (sub_pos.mpr hlt)
  linarith only[hp,mul_le_mul_of_nonneg_right hx (sq_nonneg d),
   sq_nonneg ((val a.root+a.tick*val a.z)*d-2*52152)]
 have hz:val a.root≤52152/d+val a.z*max 0 (d-a.tick):=by
  have h₁:=mul_le_mul_of_nonneg_left (le_max_right (0:ℚ) (d-a.tick)) (gcn a.z)
  apply le_trans _ (add_le_add_right h₁ _)
  field_simp
  linarith only[hu]
 rw[←div_mul_eq_mul_div]
 linarith only[mul_le_mul_of_nonneg_right hz hr.le]
theorem ajz.ajb(hP:0<P.C)(hr:0<r)(hd:0<d)
  (hc:d*r≤val P.C)(hz:val a.z*(val P.C)^2≤52152*r^2):
  52152*r*r/val P.C+val a.z*(val P.C-a.tick*r) ≤
   52152*r/d+val a.z*r*max 0 (d-a.tick):=by
 have hv:=val_pos hP
 have h₁:val a.z*d*val P.C≤52152*r:=by
  apply le_of_mul_le_mul_right _ hr
  linarith only[hz,mul_le_mul_of_nonneg_left hc (mul_nonneg (gcn a.z) hv.le)]
 apply le_trans _ (add_le_add_right
  (mul_le_mul_of_nonneg_left (le_max_right (0:ℚ) (d-a.tick)) (mul_nonneg (gcn a.z) hr.le)) _)
 field_simp
 linarith only[mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr h₁)]
theorem ajz.ul0{n:ℕ}(hc:a.check=true)(hP:0<P.C)(hn:0<val n)
  (hd:0<d)(he:d*val n≤val P.C):
  val (a.aaP P n)≤52152*val n/d+val a.z*val n*max 0 (d-a.tick):=by
 have h₀:=(gcj _ _).trans (tangent hc hn hd)
 unfold aaP
 dsimp only
 split
 · rename_i h
   rw[val_max,val_add]
   apply max_le h₀
   have hz:val a.z*(val P.C)^2≤52152*(val n)^2:=by
    have hh:=Nat.cast_le (α:=ℚ) |>.mpr h.1
    push_cast at hh
    unfold val rat
    have:=gck
    field_simp
    linarith only[hh]
   apply le_trans _ (ajb hP hn hd he hz)
   apply add_le_add
   · apply le_trans (gbV _ hP)
     apply div_le_div_of_nonneg_right _ (gcn _)
     have hh:=gcj (52152*n) n
     rw[gcp] at hh
     norm_num at hh
     exact hh
   · have hh:=gcj a.z (P.C-a.tick*n)
     rw[val_sub h.2,gcp] at hh
     norm_num at hh
     exact hh
 · exact h₀
theorem ajz.Matches.charge(hm:a.Matches P z)(hw:W.gaT z)
  (hp:0<P.C)(hb:z.Basic)(hc:a.check=true):
  val (P.ucX W.r (a.rate P W.r))*z.N≤z.Q:=by
 have h:=hm.agx
 unfold ajz.rate
 split
 · rename_i he
   rw[ite_eq_left he] at h
   exact h.kBB hp hb hw
 · rename_i he
   rw[ite_eq_right he] at h
   apply Phase.gaW.ucR (f:=fun r=>
    val P.axis*max 0 (val (a.aaP P W.r)-P.dWr r*r)) hp _ hb hw
   · intro _
     apply le_trans (gcj _ _)
     rw[gco,←Phase.ulJ]
     exact mul_le_mul_of_nonneg_left (max_le_max le_rfl (sub_le_sub_left (gbE _ _) _))
      (gcn _)
   · intro hr
     exact h _ hr _ fun d hd hD=>ajz.ul0 hc hp hr.2.1 hd hD
end
/- IrisDualCatalog -/
section
def ajz.allowed(a:ajz)(W:aj0):Bool:=
 match a.family with
 | .full=>decide (a.G≤W.G∧a.H≤W.H∧a.J≤W.H)
 | .weak=>decide (a.G≤W.g∧a.H≤W.h∧a.J≤W.C)
 | .front=>decide (a.H≤W.H∧a.J≤W.C)
 | .back=>decide (a.H≤W.C∧a.J≤W.H)
 | .base=>decide (a.H≤W.C∧a.J≤W.C)
/-- A single entry can consume at most the entire pressure of its bin. -/
def ul1(k q g m:ℕ):ℕ:=
 max g («over» (times m q) (k*500000))
theorem ul2{k q g m:ℕ}{x n:ℚ}
  (hn:0≤n)(hq:val q*n≤rat 200 k)(hg:val g*n≤x)(hm:val m≤x):
  val (ul1 k q g m)*n≤x:=by
 rw[ul1,val_max,max_mul_of_nonneg _ _ hn]
 refine max_le hg ?_
 rcases Nat.eq_zero_or_pos k with h|h
 · subst k
   simp only [Nat.zero_mul,«over»,Nat.div_zero,val_zero,zero_mul]
   exact(gcn _).trans hm
 have hp:0<val (k*500000):=val_pos (by omega)
 have he:rat 200 k=val (k*500000):=by
  norm_num[val,rat,unit]
  ring
 rw[he] at hq
 have hh:=(gbW (times m q) (k*500000)).trans (gcj m q)
 apply le_of_mul_le_mul_right _ hp
 calc
  _ = (val («over» (times m q) (k*500000))*val (k*500000))*n := by ring
  _≤val m*val q*n:=mul_le_mul_of_nonneg_right hh hn
  _=val m*(val q*n):=by ring
  _≤val m*val (k*500000):=mul_le_mul_of_nonneg_left hq (gcn _)
  _≤_:=mul_le_mul_of_nonneg_right hm hp.le
def ajz.as3(a:ajz)(k:ℕ)(s:Score)(P:Phase)(W:aj0):Bool:=
 !a.allowed W ||
  let q:=P.ucX W.r (a.rate P W.r)
  s.pass a.family (ul1 k q a.g a.G)
   (max (ul1 k q a.h a.H) (times P.s q)) (ul1 k q a.j a.J) q
structure dQA where
 size:ℕ
 item:ℕ→ajz
def dQA.valid(D:dQA):Bool:=
 hJ8 D.size fun i=>(D.item i).check
def dQA.ga6(D:dQA)(k:ℕ)(s:Score)(P:Phase)(W:aj0):Bool:=
 hJ8 D.size fun i=>(D.item i).as3 k s P W
def dQA.ulE(D:dQA)(P:Phase)(z:Entry):Prop:=
 ∃i<D.size,(D.item i).Matches P z
variable{a:ajz}{P:Phase}{z:Entry}{W:aj0}
variable{p:Parameters}{w:Weights}{D:dQA}
theorem ajz.Matches.allowed(hm:a.Matches P z)(hw:W.gaT z):
  a.allowed W=true:=by
 have hf:=hm.family
 have h₁:=hw.G
 have h₂:=hw.H
 have h₃:=hw.J
 have h₄:=hw.g
 have h₅:=hw.h
 have hh:=val_le.mp (hm.H.trans hw.front)
 have hj:=val_le.mp (hm.J.trans hw.back)
 unfold Entry.sG at h₁
 unfold Entry.sH at h₂
 unfold Entry.sJ at h₃
 unfold Entry.g at h₄
 unfold Entry.h at h₅
 rw[hf] at h₁ h₂ h₃ h₄ h₅
 unfold ajz.allowed
 cases he:a.family<;>rw[he] at h₁ h₂ h₃ h₄ h₅<;>apply decide_eq_true
 · exact⟨val_le.mp (hm.G.trans h₁),val_le.mp (hm.H.trans h₂),val_le.mp (hm.J.trans h₃)⟩
 · exact⟨val_le.mp (hm.G.trans h₄),val_le.mp (hm.H.trans h₅),hj⟩
 · exact⟨val_le.mp (hm.H.trans h₂),hj⟩
 · exact⟨hh,val_le.mp (hm.J.trans h₃)⟩
 · exact⟨hh,hj⟩
theorem dQA.sound{k:ℕ}(hp:0<P.C)(hd:D.valid=true)
  (hi:W.gaT z)(hc:ps8 P z)(hm:D.ulE P z)
  (hk:z.Q≤rat 200 k)(hs:D.ga6 k (w.atTime p W.t) P W=true):
  z.N≤w.charge p z:=by
 obtain⟨i,hj,h⟩:=hm
 have ha:=hJ9.mp hs i hj
 change (D.item i).as3 k _ _ _=true at ha
 rw[ajz.as3,h.allowed hi,Bool.not_true,Bool.false_or] at ha
 have hq:=h.charge hi hp hc.toBasic (hJ9.mp hd i hj)
 have hl:=hq.trans hk
 refine Score.sound hi.right hc.afs ⟨h.family,ul2 hc.afs hl h.g h.G,?_,
  ul2 hc.afs hl h.j h.J,hq⟩ ha
 rw[val_max,max_mul_of_nonneg _ _ hc.afs]
 exact max_le (ul2 hc.afs hl h.h h.H) (hc.sex hq)
theorem ajz.Matches.ul5{g h j b N:ℚ}
  (hf:z.family=a.family)(hg:val a.G≤g)(hh:val a.H≤h)(hj:val a.J≤j)
  (hg':g≤z.G)(hh':h≤z.H)(hj':j≤z.J)(hn:z.N≤N)
  (hc:val a.g*N≤g)(hd:val a.h*N≤h)(he:val a.j*N≤j)
  (hz:val a.z*N≤b)
  (hq:a.z=0→ P.aEk z)
  (ha:a.z≠0→ ∀x≥0,x*z.N≤b→ P.gaP z a.tick x):
  a.Matches P z:=by
 refine⟨hf,hg.trans hg',hh.trans hh',hj.trans hj',?_,?_,?_,?_⟩
 · exact(mul_le_mul_of_nonneg_left hn (gcn _)).trans (hc.trans hg')
 · exact(mul_le_mul_of_nonneg_left hn (gcn _)).trans (hd.trans hh')
 · exact(mul_le_mul_of_nonneg_left hn (gcn _)).trans (he.trans hj')
 · split
   · exact hq ‹_›
   · exact ha ‹_› _ (gcn _) ((mul_le_mul_of_nonneg_left hn (gcn _)).trans hz)
end
end
/- IrisDualLinks -/
section
def gbL(x:ℚ):=max 10 (val 610000000*x)
def jetDegree(x:ℚ):=val 364500000*x
def Phase.gbQ(P:Phase)(x:ℚ):=
 6813*a5d (P.L₀*gbL x)/gbL x
def ga1(x:ℚ):=max (val 3720000000*x) (val 1330000000*x^2+2)
def Phase.ul8(P:Phase)(x:ℚ):=
 37247*a5d (P.L₂*x)/ga1 x
def gbl(x h:ℚ):=val 216123*x^2+val 4387*h^2+val 359*x*h
def ul3(x r v:ℚ):=
 max (jetDegree x) (max (2/r) (val 182300000*x+(1+v)/(2*r)))
def Phase.gaY(P:Phase)(z:Entry)(D:ℚ→ℚ):Prop:=
 ∀cap≥z.H,P.gaW z (fun r=>P.direct r (val 101000000*D r) cap)
def Phase.ulF(P:Phase)(z:Entry):Prop:=
 ∀x≥z.G, ∀v≥0,1+val 119700000*x≤v^2 →
  P.gaY z (fun r=>ul3 x r v)
def Phase.gaZ(P:Phase)(z:Entry):Prop:=
 ∀x≥z.G, ∀h≥z.J-z.G/2,0<a5d (P.L₂*x) →
  ∀y≥0,(x^2*h/a5d (P.L₂*x))^3≤y^4 →
   z.N≤val 649064*x*h+val 167182*y
inductive ulG:Family→ℕ→ℕ→ Prop where
 | medium:ulG .weak (265*unit) 0
 | front:ulG .front (265*unit) 0
 | cheap:ulG .base 364898893 0
inductive kBs(P:Phase) (z:Entry):Prop where
 | proper (hf:z.family= .full)
   (hb:∀x≥z.G,bGG z (P.ul8 x) 0 265)
   (hq:∀x≥z.G,P.gaY z (fun _=>jetDegree x))
 | graph (hf:z.family= .full)
   (hb:∀x≥z.G, ∀h≥z.H-z.G/2,bGG z (1/gbl x h) 0 265)
   (hq:P.ulF z)
 | dormant (hf:z.family= .full) (hb:P.gaZ z) (hq:P.ulF z)
 | low {top ρ:ℕ} (hf:ulG z.family top ρ)
   (hb:∀x≥z.G,bGG z (P.gbQ x) (val ρ) (val top))
   (hq:∀x≥z.G,P.gaY z (fun _=>gbL x))
inductive Local(P:Phase) (D:dQA) (z:Entry):Prop where
 | free (ht:z.t=val 5310000) (hf:z.family= .base) (hq:P.aEk z)
 | small (hc:Small P z) (hq:P.aEk z)
 | axis (hc:ps8 P z) (ha:D.ulE P z)
 | linked (hc:ps8 P z) (hg:val 15000000≤z.G) (hl:kBs P z)
end
/- IrisSheet -/
section
open aae
structure avX where
 N:ℚ
 n:ℚ
 H:ℚ
 afs:0≤N
 degree:0≤n
 height:0≤H
def avX.mass(C:avX):=C.H+B*C.n
def avX.q(C:avX)(E t:ℚ):=(t-val 250000)*C.mass/norm E
def avX.Span(C:avX)(P:Phase)(d:ℚ):=
 a5d (P.L*d)*C.N*scale≤d*p*C.H
def avX.Cartesian(C:avX)(P:Phase)(E t:ℚ):=
 C.Span P (val 101000000*((E+2)/(t-val 250000))) ∧
 ((E+2)/(t-val 250000)≤600→ C.Span P ((E+2)/(t-val 250000)))
def avX.qqK(C:avX)(P:Phase)(d cap:ℚ):=
 ∀x≥0,x*d≤a5d (P.L*d)→x*(8*cap)≤1→x*C.N*scale≤p*C.mass
variable{P:Phase}{C:avX}{E r d d' cap:ℚ}{z:Entry}
theorem Active.aNJ(ha:Active z r):0<z.t-val 250000:=ha.2.1.trans_le ha.2.2
theorem avX.hEv(C:avX):C.H≤C.mass:=
 le_add_of_nonneg_right (mul_nonneg hEi.le C.degree)
theorem avX.hEC(C:avX):0≤C.mass:=C.height.trans C.hEv
theorem avX.Span.mono(h:C.Span P d)(hle:d≤d'):C.Span P d':=by
 have hh:=m7e (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg P.L))
 apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh C.afs)
  gj8.le)
 exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle p_pos.le) C.height)
theorem avX.Span.charge(h:C.Span P d)(hd:0<d):C.qqK P d cap:=by
 intro x _ hx _
 unfold Span at h
 apply le_of_mul_le_mul_right _ hd
 linarith only[h,mul_le_mul_of_nonneg_right hx (mul_nonneg C.afs gj8.le),
  mul_le_mul_of_nonneg_left C.hEv (mul_nonneg hd.le p_pos.le)]
theorem avX.qqP(h:C.N*scale≤8*cap*p*C.mass):
  C.qqK P d cap:=by
 intro x hx _ hk
 linarith only[mul_le_mul_of_nonneg_left h hx,
  mul_le_mul_of_nonneg_right hk (mul_nonneg p_pos.le C.hEC)]
theorem avX.rate{y:ℚ}(hf:Frame P E)(ha:Active z r)
  (hy:y*C.N*scale≤P.base*r*p*C.mass):y*C.N≤C.q E z.t:=by
 apply(le_div_iff₀ (norm_pos hf.positive)).mpr
 apply le_of_mul_le_mul_right _ gj8
 have ht:=mul_le_mul_of_nonneg_right ha.2.2 (mul_nonneg C.hEC gj8.le)
 have hb:=mul_le_mul_of_nonneg_right hf.base (mul_nonneg ha.2.1.le C.hEC)
 linarith only[mul_le_mul_of_nonneg_right hy (norm_pos hf.positive).le,ht,hb]
theorem avX.hEz(hf:Frame P E)(ha:Active z r)
  (hd:0<d)(h:C.Span P d):P.line r d*C.N≤C.q E z.t:=by
 apply rate hf ha
 unfold Phase.line
 rw[div_mul_eq_mul_div,div_mul_eq_mul_div]
 apply(div_le_iff₀ hd).mpr
 have hr:=mul_nonneg (Nat.cast_nonneg P.base) ha.2.1.le
 linarith only[mul_le_mul_of_nonneg_left h hr,mul_le_mul_of_nonneg_left C.hEv
  (mul_nonneg hr (mul_nonneg hd.le p_pos.le))]
theorem Frame.hEm(hf:Frame P E):0<val P.C:=by
 apply lt_of_lt_of_le _ hf.ga9
 exact mul_pos (val_pos (by decide)) (by linarith only[hf.positive])
theorem avX.Cartesian.bound(h:C.Cartesian P E z.t)(hf:Frame P E)
  (ha:Active z r):P.ga9 r*C.N≤C.q E z.t:=by
 unfold Phase.ga9 Phase.hEl
 split
 · rename_i ht
   have h₀:=hf.ga9
   rw[show val 101000000=101/100 by norm_num[val,unit,Certificate.rat]] at h₀
   have h₁:100*P.C≤101*P.narrow:=by unfold Phase.narrow;omega
   have h₂:=val_le.mpr h₁
   rw[gcp,gcp] at h₂
   norm_num at h₂
   have hv:E+2≤val P.narrow:=by linarith only[h₀,h₂]
   have hpos:0<val P.narrow:=by linarith only[hv,hf.positive]
   have hc:(E+2)/(z.t-val 250000)≤600:=by
    apply(div_le_iff₀ ha.aNJ).mpr
    norm_num at ht
    linarith only[hv,ht,ha.2.2]
   apply hEz hf ha (div_pos hpos ha.2.1)
   exact Span.mono (h.2 hc) (div_le_div₀ hpos.le hv ha.2.1 ha.2.2)
 · apply hEz hf ha (div_pos hf.hEm ha.2.1)
   apply Span.mono h.1
   rw[←mul_div_assoc]
   exact div_le_div₀ hf.hEm.le hf.ga9 ha.2.1 ha.2.2
theorem Phase.gia(P:Phase)(hr:0≤r)(hd:0≤d):
  0≤P.line r d:=
 div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hr) (m7S _)) hd
theorem Phase.hEu(P:Phase)(hr:0≤r)(hd:0≤d)(hc:0≤cap):
  0≤P.direct r d cap:=
 le_min (P.gia hr hd) (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hr) (by positivity))
theorem avX.qqK.bound(h:C.qqK P d cap)(hf:Frame P E)
  (ha:Active z r)(hd:0<d)(hc:0<cap):
  P.direct r d cap*C.N≤C.q E z.t:=by
 have hr:=ha.2.1
 have ht:=P.hEu hr.le hd.le hc.le
 have h₀:=(min_le_left (P.line r d) (P.base*r/(8*cap)))
 have h₁:=(min_le_right (P.line r d) (P.base*r/(8*cap)))
 change P.direct r d cap≤_ at h₀ h₁
 apply rate hf ha
 rcases Nat.eq_zero_or_pos P.base with hz|hp
 · have hy:P.direct r d cap≤0:=by simpa[hz] using h₁
   rw[le_antisymm hy ht,hz]
   simp
 have he:=mul_pos (Nat.cast_pos (α:=ℚ) |>.mpr hp) hr
 have hb:=h (P.direct r d cap/(P.base*r)) (div_nonneg ht he.le)
  (by
   rw[div_mul_eq_mul_div]
   apply(div_le_iff₀ he).mpr
   linarith only[(le_div_iff₀ hd).mp h₀])
  (by
   rw[div_mul_eq_mul_div]
   apply(div_le_iff₀ he).mpr
   linarith only[(le_div_iff₀ (by positivity:(0:ℚ)<8*cap)).mp h₁])
 rw[div_mul_eq_mul_div,div_mul_eq_mul_div] at hb
 linarith only[(div_le_iff₀ he).mp hb]
end
/- IrisAssign -/
section
open aae Finset
structure Curve where
 N:ℚ
 n:ℚ
 afs:0≤N
 degree:0≤n
def Curve.q(L:Curve)(E t:ℚ):=(t-9/20000)*gap*L.n/(norm E*E)
def Curve.Main(L:Curve)(t:ℚ):=L.N≤μ (t-9/20000)*p*L.n/scale
def main(u n n' H N:ℚ):=max 0 ((N-error u n n' H)/scale)
theorem Curve.ulH{u n n' H N:ℚ}(h:hGu u n n' H)
  (hp:aae.bGG n n' H N):
  main u n n' H N≤μ u*p*n/scale:=by
 apply max_le
 · exact div_nonneg (mul_nonneg (mul_nonneg (μ_pos _).le p_pos.le) h.degree.le) gj8.le
 · apply div_le_div_of_nonneg_right _ gj8.le
   exact sub_le_iff_le_add.mpr (hp.bound h)
variable{E r:ℚ}{P:Phase}{z:Entry}{C:avX}{L:Curve}
theorem Phase.ulR(P:Phase)(hr:0≤r):0≤P.eta r:=by
 unfold eta
 split
 · exact mul_nonneg (Nat.cast_nonneg _) hr
 split
 · exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg hr (gcn _))
 exact mul_nonneg (Nat.cast_nonneg _) hr
theorem Phase.hEa(P:Phase)(hr:0≤r):0≤P.ga9 r:=
 P.gia hr (div_nonneg (gcn _) hr)
theorem Curve.Main.bound(hm:L.Main z.t)(hf:Frame P E)
  (ha:Active z r):P.eta r*L.N≤L.q E z.t:=
 (mul_le_mul_of_nonneg_left hm (P.ulR ha.2.1.le)).trans (hf.ulQ ha L.degree)
structure ps7{ι κ:Type*} (P:Phase) (E:ℚ) (z:Entry)
  (I:Finset ι)(J:Finset κ)(s:ι→avX)(l:κ→ Curve):Prop where
 ga9:∀i∈I,val 820000<z.t→(s i).Cartesian P E z.t
 curve:∀j∈J,val 820000<z.t→(l j).Main z.t
 afs:val 820000<z.t→z.N≤(∑i∈I,(s i).N) + ∑j∈J,(l j).N
 charge:val 820000<z.t →
  (∑i∈I,(s i).q E z.t)+(∑j∈J,(l j).q E z.t)≤z.Q
variable{ι κ:Type*}{I:Finset ι}{J:Finset κ}{s:ι→avX}{l:κ→ Curve}
theorem ps7.nzt(h:ps7 P E z I J s l)(hf:Frame P E)
  (ha:Active z r){x:ℚ}(hx:∀i∈I,x*(s i).N≤(s i).q E z.t):
  P.j9K r x*z.N≤z.Q:=by
 have hp:0≤P.j9K r x:=
  le_min (P.ulR ha.2.1.le) (le_max_of_le_left (P.hEa ha.2.1.le))
 apply(mul_le_mul_of_nonneg_left (h.afs ha.1) hp).trans
 apply le_trans _ (h.charge ha.1)
 rw[mul_add,mul_sum,mul_sum]
 apply add_le_add<;>apply sum_le_sum
 · intro i hi
   apply(mul_le_mul_of_nonneg_right (min_le_right _ _) (s i).afs).trans
   rw[max_mul_of_nonneg _ _ (s i).afs]
   exact max_le ((h.ga9 i hi ha.1).bound hf ha) (hx i hi)
 · intro i hi
   apply(mul_le_mul_of_nonneg_right (min_le_left _ _) (l i).afs).trans
   exact(h.curve i hi ha.1).bound hf ha
theorem ps7.aKV(h:ps7 P E z I J s l)(hf:Frame P E)
  {f:ℚ→ℚ}(hx:∀i∈I, ∀r,Active z r→f r*(s i).N≤(s i).q E z.t):
  P.gaW z f:=fun r ha=>h.nzt hf ha (fun i hi=>hx i hi r ha)
theorem ps7.plain(h:ps7 P E z I J s l)(hf:Frame P E):
  P.aEk z:=by
 apply h.aKV hf
 intro i hi r ha
 apply le_trans _ ((h.ga9 i hi ha.1).bound hf ha)
 exact mul_le_mul_of_nonneg_right (P.hEa ha.2.1.le) (s i).afs
theorem ps7.apx(h:ps7 P E z I J s l)(hf:Frame P E)
  (hh:0<z.H){D:ℚ→ℚ}(hd:∀r,Active z r→0<D r)
  (hc:∀i∈I, ∀r,Active z r→(s i).qqK P (val 101000000*D r) z.H):
  P.gaY z D:=by
 intro cap hcap
 apply h.aKV hf
 intro i hi r ha
 have hm:(s i).qqK P (val 101000000*D r) cap:=by
  intro x hx h₁ h₂
  apply hc i hi r ha x hx h₁
  exact(mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcap (by norm_num:(0:ℚ)≤8)) hx).trans h₂
 exact hm.bound hf ha (mul_pos (val_pos (by decide)) (hd _ ha)) (hh.trans_le hcap)
end
end ahk.Dual
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
/- IrisGeoSeed -/
noncomputable section
namespace ahk.Geo
set_option backward.isDefEq.respectTransparency false
section
open Module Submodule baw.baA abk.Geometry ahk.Height ahk.Parameter
open MvPolynomial (aeval)
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open a6C (L)
variable{J:Ideal R}{E:Type} [Field E][Algebra Ω E]
variable{f:R →ₐ[Ω] E}{w:K}{G:a5j}{Γ:Finset K}
def dGM(G:a5j)(w z:K):Fin 4→Ω:=
 ![0,point G w z 4,0,point G w z 3]
def umv:Fin 4→R:= ![0,MvPolynomial.X 4,0,MvPolynomial.X 3]
def kfX(f:R →ₐ[Ω] E):Fin 4→E:=f ∘ umv
def umy(f:R →ₐ[Ω] E):Ideal (MvPolynomial (Fin 4) Ω):=
 RingHom.ker (aeval (R:=Ω) (kfX f))
theorem umF(i:Fin 4):umv i∈standard (Fin 5) Ω:=by
 fin_cases i<;>simp[umv,standard,MvPolynomial.mem_restrictTotalDegree]
theorem umE(G:a5j)(w:K):Function.Injective (dGM G w):=by
 intro x y h
 suffices he:x-w=y-w by simpa using congrArg (fun t=>t+w) he
 apply(algebraMap K L).injective
 apply Polynomial.C_injective
 apply IsFractionRing.injective (Polynomial L) dVZ
 apply(algebraMap dVZ Ω).injective
 exact congrFun h 3
private theorem umz(a b c d e:dVZ):
  (![a,b,c,d,e]:Fin 5→dVZ) 4=e:=rfl
private theorem umD(a b c d e:dVZ):
  (![a,b,c,d,e]:Fin 5→dVZ) 3=d:=rfl
theorem d0g(G:a5j)(w z:K):dGM G w z 1=dGM G w z 3^bb9:=by
 change point G w z 4=point G w z 3^bb9
 unfold point kfg
 rw[umz,umD,map_pow]
theorem umB(h:∀p,p∈J↔f p=0)(hd:dim J≤1):
  dim (umy f)≤1 ∧
   mixed (umy f) [j4Q Ω (MvPolynomial.X 1)]≤hGL J:=by
 let a:=aeval (R:=Ω) (kfX f)
 have hs:Realize a f (standard (Fin 4) Ω) (standard (Fin 5) Ω):=by
  apply uii
  · rw[map_one];exact⟨1,(ptD _ _).1,map_one f⟩
  · intro i
    unfold a
    rw[MvPolynomial.aeval_X]
    exact⟨_,umF i,rfl⟩
 obtain⟨hd,hm⟩:=projection (I:=umy f) (fun _=>RingHom.mem_ker) h hs
  (fun _ _=>uiF _) hd
 refine⟨hd,?_⟩
 rw[hGL,ps9]
 apply hm _ _ (m6V _) (m6V _)
 intro p hp
 have hx:(j4Q Ω (MvPolynomial.X 1:MvPolynomial (Fin 4) Ω)).map a.toLinearMap =
   (j4Q Ω (MvPolynomial.X 4:R)).map f.toLinearMap:=by
  simp only[j4Q,Submodule.map_span,Set.image_insert_eq,Set.image_singleton,
   AlgHom.toLinearMap_apply,map_one]
  unfold a
  rw[MvPolynomial.aeval_X]
  rfl
 rw[←hx]
 exact mem_map_of_mem hp
theorem umC(h:∀p,p∈J↔f p=0)(hz:On G w J Γ):
  ∀z∈Γ, ∀p∈umy f,aeval (dGM G w z) p=0:=by
 have hg:f.comp (aeval umv)=aeval (kfX f):=by
  ext i
  rw[AlgHom.comp_apply,MvPolynomial.aeval_X,MvPolynomial.aeval_X]
  rfl
 intro z hZ p hp
 have hh:(aeval (R:=Ω) (point G w z)).comp (aeval umv)=aeval (dGM G w z):=by
  ext i
  rw[AlgHom.comp_apply,MvPolynomial.aeval_X,MvPolynomial.aeval_X]
  fin_cases i<;>simp[umv,dGM]
 rw[←hh,AlgHom.comp_apply]
 apply hz z hZ
 rw[h,←AlgHom.comp_apply f,hg]
 exact hp
theorem umA(hf:∀p,p∈J↔f p=0)(hd:dim J≤1)
  (hz:On G w J Γ){d:ℕ}(hp:0<d)(he:∀z∈Γ,dGM G w z 1=dGM G w z 3^d):
  (Γ.card:ℚ)≤hGL J +
   d*mixed (umy f) [j4Q Ω (MvPolynomial.X 3)] ∨
  (d:ℚ)*gdJ J≤hGL J:=by
 obtain⟨hd',hr⟩:=umB hf hd
 by_cases hn:MvPolynomial.X 1-MvPolynomial.X 3^d∈umy f
 · right
   change aeval (R:=Ω) (kfX f) _=0 at hn
   rw[map_sub,map_pow,MvPolynomial.aeval_X,MvPolynomial.aeval_X,sub_eq_zero] at hn
   rw[gdJ,hGL,rOM,ps9]
   exact uka hd hf hp hn.symm
 · left
   have hP:(umy f).IsPrime:=RingHom.ker_isPrime _
   exact(hOt hP hd' (umE G w) (umC hf hz) he hn).trans
    (add_le_add_left hr _)
variable[Algebra (Generic 1) E][IsScalarTower Ω (Generic 1) E][Module.Finite (Generic 1) E]
theorem Fibre.qrw(hf:Fibre J f)(hd:dim J≤1)(hz:On G w J Γ):
  (Γ.card:ℚ)≤hGL J+bb9*((minpoly (Generic 1) (f (MvPolynomial.X 4))).natDegree:ℚ) ∨
  (bb9:ℚ)*gdJ J≤hGL J:=by
 have hv:kfX f= ![0,f (MvPolynomial.X 4),0,src E (0:Ω)]:=by
  funext i
  fin_cases i<;>simp[kfX,umv,hf.seed,src_eq]
 have h:=mnd hv (umB hf.acv hd).1
 rcases umA hf.acv hd hz (d:=bb9) Dp (fun z _=>d0g G w z)
  with he|he
 · exact .inl (he.trans (add_le_add_right (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)) _))
 · exact .inr he
end
section
section
open Module Submodule baw baw.baA abk.Geometry ahk.Height
/- IrisGeoVertical -/
section
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open MvPolynomial (aeval)
variable{C J:Ideal R}{P:Dual.Phase}{b:K}{G:a5j}{Γ t:Finset K}{h:ℕ}
def geN:R:=MvPolynomial.X 3^bb9-MvPolynomial.X 4
theorem ggG(G:a5j)(b z:K):aeval (point G b z) geN=0:=by
 rw[geN,map_sub,map_pow,MvPolynomial.aeval_X,MvPolynomial.aeval_X,sub_eq_zero]
 exact(d0g G b z).symm
theorem npV(G:a5j)(b:K):Function.Injective (fun z=>point G b z 3):=by
 intro x y he
 simp only[arP,sub_left_inj] at he
 exact uhR he
theorem sv6(G:a5j)(b:K):Function.Injective (point G b):=
 fun _ _ he=>npV G b (congrFun he 3)
theorem umk(hz:On G b J Γ)(hu:¬ gdy J 0)
  (p:Packet G b t h)(ht:ujQ P h)(hΓ:Γ⊆t):
  (Γ.card:ℚ)≤1:=by
 obtain⟨r,B,V,F,a,hp,_⟩:=p.input ht.low ht.high
 obtain⟨c,hc⟩:=not_forall_not.mp hu
 have he (z:K) (hx:z∈Γ):point G b z 0=c:=by
  have hh:=hz z hx _ hc
  simpa only[map_sub,MvPolynomial.aeval_X,MvPolynomial.aeval_C,sub_eq_zero,
   Algebra.algebraMap_self_apply] using hh
 suffices Γ.card≤1 by exact_mod_cast this
 apply Finset.card_le_one.mpr
 intro x hx y hy
 apply ghP.Curve.qqQ hp ghP.Curve.value (hΓ hx) (hΓ hy)
 exact(algebraMap dVZ Ω).injective ((he x hx).trans (he y hy).symm)
open Algebra in
theorem umG(hj:J.IsPrime)(hd:0<dim J):∃i,gdy J i:=by
 by_contra! hh
 choose c hc using fun i=>not_forall_not.mp (hh i)
 let e:=aeval (R:=Ω) c
 let q:=Ideal.Quotient.mkₐ Ω J
 have he:(ofId Ω (R ⧸ J)).comp e=q:=by
  ext i:1
  rw[AlgHom.comp_apply,MvPolynomial.aeval_X]
  have hh:q (MvPolynomial.X i-MvPolynomial.C (c i))=0:=
   Ideal.Quotient.eq_zero_iff_mem.mpr (hc i)
  rw[map_sub,sub_eq_zero] at hh
  exact hh.symm
 have he' (x:R):e x=0↔x∈J:=by
  rw[←Ideal.Quotient.eq_zero_iff_mem]
  change e x=0↔q x=0
  rw[←he,AlgHom.comp_apply]
  exact(map_eq_zero_iff _ (ofId Ω (R ⧸ J)).injective).symm
 let g:=Ideal.Quotient.liftₐ J e (fun x hx=>(he' x).mpr hx)
 have hi:Function.Injective g:=by
  apply(injective_iff_map_eq_zero g).mpr
  intro y hy
  obtain⟨x,rfl⟩:=Ideal.Quotient.mk_surjective y
  exact Ideal.Quotient.eq_zero_iff_mem.mpr ((he' _).mp hy)
 have ht:=trdeg_le_of_injective g hi
 rw[rPr hj,show trdeg Ω Ω=0 from trdeg_eq_zero] at ht
 exact(not_le.mpr hd) (by exact_mod_cast ht)
theorem umo(hx:geN∈J)(hs:¬ gdy J 3):¬ gdy J 4:=by
 obtain⟨c,hc⟩:=not_forall_not.mp hs
 intro ht
 apply ht (c^bb9)
 let q:=Ideal.Quotient.mkₐ Ω J
 have he:q (MvPolynomial.X 3-MvPolynomial.C c)=0:=
  Ideal.Quotient.eq_zero_iff_mem.mpr hc
 have he':q geN=0:=Ideal.Quotient.eq_zero_iff_mem.mpr hx
 rw[map_sub,sub_eq_zero] at he
 rw[geN,map_sub,map_pow,he,sub_eq_zero] at he'
 rw[←Ideal.Quotient.eq_zero_iff_mem]
 change q _=0
 rw[map_sub,map_pow,map_pow,he',sub_self]
theorem vertical(hj:J.IsPrime)(hd:dim J=1)(hx:geN∈J)
  (hs:¬ gdy J 3)(hz:On G b J Γ):
  (Γ.card:ℚ)≤7*hGH J:=by
 have hn : 0 ≤ hGH J := div_nonneg (gdM (l:=[«Y»])
  (by simpa [hEW] using (show amg «Y» from fyC ..)) hd.le) Dp
 rcases Γ.eq_empty_or_nonempty with h|⟨z,hz'⟩
 · rw[h,Finset.card_empty,Nat.cast_zero];positivity
 obtain⟨c,hc⟩:=not_forall_not.mp hs
 have eq (x:K) (hx:x∈Γ):point G b x 3=c:=by
  have hh:=hz x hx _ hc
  simpa only[map_sub,MvPolynomial.aeval_X,MvPolynomial.aeval_C,sub_eq_zero,
   Algebra.algebraMap_self_apply] using hh
 obtain⟨i,hi⟩:=umG hj (by omega)
 have hm:MvPolynomial.X i∈frame 1 2:=by
  fin_cases i
  · simpa only[pow_one,pow_zero,mul_one] using!
     (st0 (d:=1) (w:=2) (a:=1) (b:=0) (c:=0) Dp Dp)
  · simpa only[pow_one,pow_zero,mul_one,one_mul] using!
     (st0 (d:=1) (w:=2) (a:=0) (b:=1) (c:=0) Dp Dp)
  · simpa only[pow_one,pow_zero,mul_one,one_mul] using!
     (st0 (d:=1) (w:=2) (a:=0) (b:=0) (c:=1) Dp Dp)
  · exact(hs hi).elim
  · exact(umo hx hs hi).elim
 apply le_trans _ (qq4 (d:=1) (w:=2) hd.le (D:=7) (by norm_num) (by norm_num))
 apply ska hj hd.le (gdo ..) (hi (point G b z i)) _ (sv6 G b) hz
 · intro x hx'
   have he:x=z:=npV G b ((eq x hx').trans (eq z hz').symm)
   simp[he]
 apply sub_mem hm
 rw[show MvPolynomial.C _=algebraMap Ω R _ from rfl,Algebra.algebraMap_eq_smul_one]
 exact smul_mem _ _ (gdo 1 2).1
end
/- IrisGeoGraphCut -/
section
open MvPolynomial (aeval)
variable{C J:Ideal R}{L:List (Ideal R)}{A:System}
theorem ggA(hi:lWr C= ⊥):geN∉C:=by
 intro h
 let q:MvPolynomial (Fin 2) Ω:=MvPolynomial.X 0^bb9-MvPolynomial.X 1
 have hq:q∈C.comap Cut.st:=by
  rw[Ideal.mem_comap]
  unfold q
  rw[map_sub,map_pow,MvPolynomial.aeval_X,MvPolynomial.aeval_X]
  exact h
 rw[show C.comap Cut.st= ⊥ from hFg hi,Ideal.mem_bot] at hq
 have he:=congrArg (aeval (R:=Ω) (![1,0]:Fin 2→Ω)) hq
 simp[q] at he
theorem geO(hi:lWr C= ⊥):gdy C 3:=by
 intro a h
 let q:MvPolynomial (Fin 2) Ω:=MvPolynomial.X 0-MvPolynomial.C a
 have hq:q∈C.comap Cut.st:=by
  rw[Ideal.mem_comap]
  unfold q
  rw[map_sub,MvPolynomial.aeval_X,MvPolynomial.aeval_C]
  exact h
 rw[show C.comap Cut.st= ⊥ from hFg hi,Ideal.mem_bot] at hq
 have he:=congrArg (aeval (R:=Ω) (![a+1,0]:Fin 2→Ω)) hq
 simp[q] at he
theorem geD:amg S:=fyC ..
theorem hGD:amg T:=fyC ..
theorem hDM : amg «Y» := fyC ..
theorem rSI:fyZ (Generic 1) (dIt fza Ω) S=1:=by
 rw[rOM,j4Q,ugQ,Set.image_insert_eq,Set.image_singleton,map_one]
 change span (Generic 1) {1,dIt fza Ω (swV fza Ω 0)}=_
 rw[tTA]
 apply le_antisymm (span_le.mpr ?_) (Submodule.one_le.mpr (subset_span (by simp)))
 rintro _ (rfl|hx)
 · exact Submodule.mem_one.mpr ⟨1,map_one _⟩
 rw[Set.mem_singleton_iff] at hx
 exact Submodule.mem_one.mpr ⟨_,hx.symm⟩
theorem umg(hp:C.IsPrime)(hd:dim C=2)(hi:lWr C= ⊥):
  mixed C [S,S]=0:=by
 let:Infinite (Generic 1):=Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
 let J:=C.map (dIt fza Ω)
 have hs:=geO hi
 have hm:=hE9 fza hp (rSQ hp hs)
 have hj:dim J≤1:=by
  rw[hd,Fintype.card_fin] at hm
  unfold J
  omega
 have he:=hJv (l:=[]) (by simp[hEW]) hj
  (ptD (Fin 4) (Generic 1)) 0
 rw[pow_zero,Nat.cast_zero,zero_mul] at he
 rw[rSS hp hs (l:=[S]) (by simpa[hEW] using geD) (by simp[hd]),
  List.map_cons,List.map_nil,rSI]
 exact he
theorem ptk(m:ℕ):(MvPolynomial.X 3^m-MvPolynomial.X 4)∈S^m*T:=by
 have hs:MvPolynomial.X 3∈S:=by rw[rOM];exact m7W _
 have ht:MvPolynomial.X 4∈T:=by rw[ps9];exact m7W _
 have h₁:=(geD.pow m).1
 apply sub_mem
 · simpa only[mul_one] using mul_mem_mul (S.pow_mem_pow hs m) hGD.1
 simpa only[one_mul] using mul_mem_mul h₁ ht
theorem ump(m:ℕ)(h:Divisor C (MvPolynomial.X 3^m-MvPolynomial.X 4) 1 L)(hd:dim C=2)(ha:amg A):
  (L.map (fun J=>mixed J [A])).sum≤ m*mixed C [A,S]+mixed C [A,T]:=by
 have hl:hEW [A]:=by simpa[hEW] using ha
 have hh:=h.ptj [A] _ hl rfl ((geD.pow m).mul hGD) (ptk m)
 rw[ptm hl hd.le (geD.pow m) hGD,hJv hl hd.le geD,
  ptn (hl.cons geD) hd.le (List.Perm.swap _ _ _),
  ptn (hl.cons hGD) hd.le (List.Perm.swap _ _ _)] at hh
 exact hh
theorem sun(h:Divisor C geN 1 L)(hd:dim C=2)(ha:amg A):
  (L.map (fun J=>mixed J [A])).sum≤bb9*mixed C [A,S]+mixed C [A,T]:=
 ump bb9 h hd ha
theorem aCm(h:Divisor C geN 1 L)(hp:C.IsPrime)
  (hd:dim C=2)(hi:lWr C= ⊥):
  (L.map gdJ).sum≤hFx C:=by
 have hh:=sun h hd geD
 rw[umg hp hd hi,mul_zero,zero_add] at hh
 exact hh
end
/- IrisGeoAggregate -/
section
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{C J:Ideal R}{L:List (Ideal R)}{P:Dual.Phase}
variable{b:K}{G:a5j}{Γ t:Finset K}{h:ℕ}
theorem hGJ (hd : dim J ≤ 1) : 0 ≤ hGH J := div_nonneg (gdM (l:=[«Y»])
 (by simpa[hEW] using hDM) hd) (by norm_num)
theorem ggN(hd:dim J≤1):0≤gdJ J:=
 gdM (l:=[S]) (by simpa[hEW] using geD) hd
theorem hGK(hp:J.IsPrime)(hd:dim J=1)(hs:gdy J 3):1≤gdJ J:=by
 apply gd4 hp hd hs
 intro E _ _ _ _ _ f hf
 rw[hf.degree]
 exact_mod_cast (finrank_pos (R:=Generic 1) (M:=E))
theorem rQQ(hd:dim C≤2):0≤hFY C:=by
 have hs:hEW [S]:=by simpa[hEW] using geD
 exact div_nonneg (gdM (hs.cons hDM) hd) (by norm_num)
theorem rQR(hd:dim C≤2):0≤hF3 C:=by
 have hs:hEW [T]:=by simpa[hEW] using hGD
 exact div_nonneg (gdM (hs.cons hDM) hd) (by norm_num)
theorem hF5(hd:dim C≤2):0≤hFx C:=by
 have hs:hEW [T]:=by simpa[hEW] using hGD
 exact gdM (hs.cons geD) hd
theorem qq3{ι:Type}{s:List ι}{f:ι→ℚ}{i:ι}
  (hi:i∈s)(hf:∀j∈s,0≤f j):f i≤(s.map f).sum:=by
 induction s with
 | nil=>simp at hi
 | cons a s ih=>
  have hh:=hf a (by simp)
  have ht:∀j∈s,0≤f j:=fun _ h=>hf _ (List.mem_cons_of_mem _ h)
  rw[List.map_cons,List.sum_cons]
  rcases List.mem_cons.mp hi with rfl|hs
  · exact le_add_of_nonneg_right (List.sum_nonneg (by
     intro x hx
     obtain⟨j,hj,rfl⟩:=List.mem_map.mp hx
     exact ht j hj))
  exact(ih hs ht).trans (le_add_of_nonneg_left hh)
theorem qqW(h:Divisor C geN 1 L)(hp:C.IsPrime)
  (hd:dim C=2)(hi:lWr C= ⊥){y z:ℚ}(hy:0≤y)(hz:0≤z):
  (L.map (fun J=>y*hGH J+z*gdJ J)).sum ≤
   y*(bb9*hFY C+hF3 C)+z*hFx C:=by
 have h₁ (l:List (Ideal R)):
   (l.map (fun J=>y*hGH J+z*gdJ J)).sum =
    y*((l.map (fun J => mixed J [«Y»])).sum/88024)+z*(l.map gdJ).sum := by
  induction l with
  | nil=>simp
  | cons a l ih=>
   simp only[List.map_cons,List.sum_cons,ih]
   unfold hGH
   ring
 rw[h₁]
 apply add_le_add _ (mul_le_mul_of_nonneg_left (aCm h hp hd hi) hz)
 apply mul_le_mul_of_nonneg_left _ hy
 unfold hFY hF3
 rw[←mul_div_assoc,←add_div]
 exact div_le_div_of_nonneg_right (sun h hd hDM) (by norm_num)
theorem umn(hp:C.IsPrime)(hd:dim C=2)(hi:lWr C= ⊥)
  (hn:hFx C<bb9)(hg:On G b C Γ)(p:Packet G b t h)
  (ht:ujQ P h)(hΓ:Γ⊆t)
  {x y z:ℚ}(hx:0≤x)(hy:7*x≤y)(hz:x≤z)
  (hm:∀J:Ideal R,J.IsPrime→dim J=1→ C≤J→ geN∈J →
   gdy J 3→ gdy J 0→ gdJ J<bb9 →
   ∀Γ'⊆Γ,On G b J Γ'→x*(Γ':Finset K).card≤y*hGH J+z*gdJ J):
  x*Γ.card≤y*(bb9*hFY C+hF3 C)+z*hFx C:=by
 obtain⟨L,hL⟩:=gds hp (ggA hi) (show dim C=1+1 from hd)
 have h₁:0≤y:=by linarith only[hx,hy]
 have h₂:=hx.trans hz
 apply le_trans _ (qqW hL hp hd hi h₁ h₂)
 apply ggx hL hp hd (ggA hi) hg (fun z _=>ggG G b z) hx
 intro J hj Γ' hsub h'
 obtain⟨hJ,hl,hf,hj'⟩:=hL.has J hj
 have hu:=hGJ hj'.le
 have hs:=ggN hj'.le
 by_cases h₃:gdy J 3
 · by_cases h₀:gdy J 0
   · have hh:=qq3 (f:=gdJ) hj (fun i hi=>ggN (hL.has i hi).2.2.2.le)
     exact hm J hJ hj' hl hf h₃ h₀ (hh.trans_lt ((aCm hL hp hd hi).trans_lt hn)) Γ' hsub h'
   have hh:=umk h' h₀ p ht (hsub.trans hΓ)
   linarith only[mul_le_mul_of_nonneg_left hh hx,mul_nonneg h₁ hu,hz,
    mul_le_mul_of_nonneg_left (hGK hJ hj' h₃) h₂]
 have hh:=vertical hJ hj' hf h₃ h'
 linarith only[mul_le_mul_of_nonneg_left hh hx,mul_le_mul_of_nonneg_right hy hu,mul_nonneg h₂ hs]
end
end
/- IrisGeoSheet -/
section
open Module Submodule baw.baA
open abk.Geometry (dim)
open ahk.Dual ahk.aae
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{C J:Ideal R}{P:Phase}{b:K}{G:a5j}{Γ t:Finset K}
variable{h d w:ℕ}{D x N:ℚ}
def hF4(C:Ideal R):=hFx C+800000*hF3 C
def hF6(C:Ideal R)(hd:dim C≤2)(N:ℚ):avX:=
 ⟨max 0 ((N-hF4 C)/scale),hFx C,hFY C,le_max_left _ _,
  hF5 hd,rQQ hd⟩
theorem srC(C:Ideal R)(hd:dim C≤2)(N:ℚ):
  N≤(hF6 C hd N).N*scale+hF4 C:=by
 rw[←sub_le_iff_le_add]
 exact(div_le_iff₀ gj8).mp (le_max_right (0:ℚ) ((N-hF4 C)/scale))
theorem hG1(hd:dim C≤2):0≤hF4 C:=
 add_nonneg (hF5 hd) (mul_nonneg (by norm_num) (rQR hd))
theorem rQs:(bb9:ℚ)=aae.p:=by norm_num[bb9,aae.p]
theorem umu(hL:P.L≤72936)(hd:D≤3252):
  D≤800000*a5d (P.L*D):=by
 have hl:(P.L:ℚ)≤72936:=by exact_mod_cast hL
 have hx:=mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg P.L)
 have hr:=m7e (v:=72936*3252) (by linarith only[hl,hx]:P.L*D≤_)
 apply hd.trans
 apply le_trans _ (mul_le_mul_of_nonneg_left hr (by norm_num:(0:ℚ)≤800000))
 norm_num[a5d]
theorem rQL{M:ℚ}(hd:dim C≤2)(hx:0≤x)(hM:0≤M)
  (h:x*N≤M+x*hF4 C):
  x*(hF6 C hd N).N*scale≤M:=by
 unfold hF6
 dsimp only
 rw[mul_max_of_nonneg _ _ hx,mul_zero,max_mul_of_nonneg _ _ gj8.le,zero_mul,
  ←mul_div_assoc,div_mul_cancel₀ _ gj8.ne']
 exact max_le hM (by linarith only[h])
theorem qrd(hd:dim C≤2)(hL:P.L≤72936)(hD:0≤D)(hu:D≤3252)
  (h:a5d (P.L*D)*N≤D*(bb9*hFY C+hF3 C)+a5d (P.L*D)*hFx C):
  (hF6 C hd N).Span P D:=by
 apply rQL hd (m7S _) (mul_nonneg (mul_nonneg hD p_pos.le) (rQQ hd))
 unfold hF4
 rw[rQs] at h
 linarith only[h,mul_le_mul_of_nonneg_right (umu hL hu) (rQR hd)]
variable{E₀:Type} [Field E₀][Algebra Ω E₀][Algebra (Generic 2) E₀]
variable[IsScalarTower Ω (Generic 2) E₀]{f₀:R →ₐ[Ω] E₀}
theorem qqI.afs(hf₀:qqI C f₀){δ:ℚ}(hδ:δ=101/100∨(δ=1∧D≤600))(hC:C.IsPrime)(hd:dim C=2)
  (hi:lWr C= ⊥)(hz:span (Generic 2) (f₀ '' (frame d w:Set R))= ⊤)
  (h₁:1≤d)(hD:(d:ℚ)≤D)(hw:88024*(w:ℚ)≤28896*D)
  (hH:hF3 C≤3490000)(hn:hFx C<bb9)
  (hg:On G b C Γ)(pk:Packet G b t h)(ht:ujQ P h)(hΓ:Γ⊆t):
  a5d (P.L*(δ*D))*Γ.card≤(δ*D)*(bb9*hFY C+hF3 C)+
   a5d (P.L*(δ*D))*hFx C:=by
 apply umn hC hd hi hn hg pk ht hΓ (m7S _) _ le_rfl
 · intro J hj hdJ hl hm hs hu hn' Γ' hsub hg'
   apply gd4 hj hdJ hs
   intro E _ _ _ _ _ f hf
   rw[hf.acv,geN,map_sub,map_pow,sub_eq_zero] at hm
   obtain⟨d',w',he,hd',hw',hz'⟩:=hf₀.mMF hδ hC hd hi hz hD hw hH hf hj hdJ hs hl hm
   exact(hf.uj2 hdJ.le hu hg' pk ht (hsub.trans hΓ) hn' (h₁.trans he) hd' hw' hz').trans
    (le_add_of_nonneg_right (mul_nonneg (m7S _) (ggN hdJ.le)))
 have he:(1:ℚ)≤d:=by exact_mod_cast h₁
 have hv:a5d (P.L*(δ*D))≤10/89:=min_le_left _ _
 rcases hδ with rfl|⟨rfl,_⟩<;>linarith only[hv,he,hD]
end
end
end ahk.Geo
end
/- IrisCensus -/
noncomputable section
namespace ahk.aae
open Polynomial Module lMK
open scoped Polynomial.Bivariate
variable(k:Type*){E:Type*} [Field k][Field E][Algebra k E][FiniteDimensional k E]
structure dQH(α β:E) (n' H N:ℚ):Prop where
 generate:Algebra.adjoin k ({α,β}:Set E)= ⊤
 small:finrank k E≤1000→N≤8900*H
 value:∀F:k[X][Y],Prime F→aevalAeval α β F=0→horizontal F=0 →
  0<F.natDegree→F.natDegree≤1000→N≤8900*H
 span:let A:=dQP 9 (finrank k E) 1000
  support k α β A 1000= ⊤ → N≤8900/1000*(A*n'+1000*H)
 seed:∀F:k[X][Y],Prime F→aevalAeval α β F=0→F.natDegree=0 →
  N≤p*horizontal F+n'∨n'=p*finrank k E
 relation:∀F:k[X][Y],Prime F→aevalAeval α β F=0 →
  0<F.natDegree→0<horizontal F →
  atF 9 v 1000 (finrank k E) (horizontal F) F.natDegree →
  finrank k (qrl k α β (horizontal F) F.natDegree).range =
   horizontal F*F.natDegree+horizontal F+F.natDegree →
  ∃δ:ℚ,δ*finrank k E ≤
   ((horizontal F:ℚ)*F.natDegree+horizontal F+F.natDegree)*
    ((horizontal F:ℚ)*n'+(F.natDegree:ℚ)*H) ∧
   N≤89/10*F.natDegree*(p*horizontal F+δ)+F.natDegree
variable{k}{α β:E}{n' H N u:ℚ}
theorem dQH.agx(h:dQH k α β n' H N)
  (hc:hGu u (finrank k E) n' H):bGG (finrank k E) n' H N:=by
 rcases test.alternative (by decide:(0:ℕ)<1000) h.generate with h₀|⟨F,hp,hf,h₀⟩
 · apply bGG.rectangle
   have hh:=h.span h₀
   have hl:(dQP 9 (finrank k E) 1000:ℚ)≤9*finrank k E/1000:=by
    unfold dQP
    push_cast
    exact Nat.floor_le (by positivity)
   linarith only[hh,mul_le_mul_of_nonneg_right hl hc.reverse]
 rcases h₀ with ⟨hz,ha⟩|⟨hj,hn,hr⟩
 · rcases h.seed F hp hf hz with he|he
   · apply bGG.seed
     push_cast at ha
     linarith only[he,mul_le_mul_of_nonneg_left ha p_pos.le]
   · apply bGG.value
     apply h.small
     have hh:(finrank k E:ℚ)≤1000:=by
      have ht:=(mul_le_mul_of_nonneg_right hc.time hc.reverse).trans hc.cap
      unfold p at he ht
      linarith only[ht,he]
     exact_mod_cast hh
 rcases Nat.eq_zero_or_pos (horizontal F) with hz|ha
 · apply bGG.value
   apply h.value F hp hf hz hj
   have hh:(F.natDegree:ℚ)≤1000:=by
    have hv:=hn.vertical
    push_cast at hv
    linarith only[hv]
   exact_mod_cast hh
 obtain⟨δ,hd,he⟩:=h.relation F hp hf hj ha hn hr
 exact bGG.relation (by exact_mod_cast ha) (by exact_mod_cast hj) hn hd he
theorem dQH.bound(h:dQH k α β n' H N)
  (hc:hGu u (finrank k E) n' H):N≤aav u (finrank k E) n' H:=
 (h.agx hc).bound hc
end ahk.aae
end
/- IrisAxisIncome -/
namespace ahk.Dual
open aae
theorem sl6{x:ℚ}(hx:0≤x):
  (1-126/100*x/274860000)/(891/100)≤a5d x:=by
 let e:=max 0 (1-x/274860000)
 have he:0≤e:=le_max_left _ _
 have hv:1-126/100*x/274860000≤126/100*e-26/100:=by
  linarith only[show 1-x/274860000≤e from le_max_right _ _]
 apply le_min
 · linarith only[hx]
 apply le_trans (div_le_div_of_nonneg_right hv (by norm_num:(0:ℚ)≤891/100))
 change _≤e^2/(4001/1000*(1+e))
 rw[div_le_div_iff₀ (by norm_num) (by positivity)]
 linarith only[sq_nonneg (e-13/25),sq_nonneg e]
def Phase.Tangent(P:Phase):Prop:=
 ∀d:ℚ,0≤d→(52152-val P.ajE*d)*val 101000000*p ≤
  (1-126/100*(P.L*(val 101000000*d))/274860000)/(891/100)*scale
theorem umH:first.Tangent:=by
 intro d hd
 norm_num[first,val,Certificate.rat,unit,p,scale]
 linarith only[hd]
theorem umI:second.Tangent:=by
 intro d hd
 norm_num[second,val,Certificate.rat,unit,p,scale]
 linarith only[hd]
variable{P:Phase}{C:avX}{E r f d x u:ℚ}{z:Entry}
theorem avX.Span.tangent(h:C.Span P (val 101000000*d))(hp:P.Tangent)
  (hd:0<d):(52152/d-val P.ajE)*C.N≤C.H:=by
 have h₀:=sl6 (mul_nonneg (Nat.cast_nonneg P.L)
  (mul_nonneg (gcn 101000000) hd.le))
 have h₁:=(hp d hd.le).trans (mul_le_mul_of_nonneg_right h₀ gj8.le)
 have h₂:=mul_le_mul_of_nonneg_right h₁ C.afs
 apply le_of_mul_le_mul_right _ (mul_pos (val_pos (show 0<101000000 by decide)) p_pos)
 apply le_of_mul_le_mul_right _ hd
 unfold Span at h
 field_simp
 linarith only[h,h₂]
private theorem ums{d r:ℚ}(hd:0<d)
  (hc:d*r≤val P.C)(hl:P.L≤51786)(hv:P.C≤1800000000):
  (52152-max 0 (1565/100-307*r)*d)*val 101000000*p ≤
   a5d (P.L*(val 101000000*d))*scale:=by
 let e:=max 0 (1-P.L*(val 101000000*d)/274860000)
 have he:0≤e:=le_max_left _ _
 have hh:1-(51786:ℚ)*(101/100*d)/274860000≤e:=by
  apply le_trans _ (le_max_right _ _)
  have hb:(P.L:ℚ)≤51786:=by exact_mod_cast hl
  norm_num[val,unit,Certificate.rat]
  linarith only[mul_le_mul_of_nonneg_right hb hd.le]
 have ht:(val P.C)≤18:=(val_le.mpr hv).trans (by norm_num[val,unit,Certificate.rat])
 have h₁:=mul_le_mul_of_nonneg_right (le_max_right (0:ℚ) (1565/100-307*r)) hd.le
 have h₂:(969*e-289)/1369/(4001/1000)≤e^2/(4001/1000*(1+e)):=by
  rw[div_le_div_iff₀ (by norm_num) (by positivity)]
  linarith only[sq_nonneg (20*e-17)]
 change _≤ min (10/89) (e^2/(4001/1000*(1+e)))*scale
 rw[min_mul_of_nonneg _ _ gj8.le]
 apply le_min
 · have h₀:=mul_nonneg (le_max_left (0:ℚ) (1565/100-307*r)) hd.le
   norm_num[val,unit,Certificate.rat,p,scale]
   linarith only[h₀]
 refine le_trans ?_ (mul_le_mul_of_nonneg_right h₂ gj8.le)
 norm_num[val,unit,Certificate.rat,p,scale]
 linarith only[hc.trans ht,h₁,hd,hh]
theorem avX.Span.aQI{r:ℚ}(h:C.Span P (val 101000000*d))
  (hp:P.Tangent)(hd:0<d)(hc:d*r≤val P.C):
  (52152/d-P.dWr r)*C.N≤C.H:=by
 unfold Phase.dWr
 split
 · rename_i hcfg
   rcases min_choice (val P.ajE) (max 0 (1565/100-307*r)) with he|he
   · rw[he]
     exact h.tangent hp hd
   rw[he]
   have h₂:=mul_le_mul_of_nonneg_right (ums hd hc hcfg.1 hcfg.2) C.afs
   apply le_of_mul_le_mul_right _ (mul_pos (val_pos (show 0<101000000 by decide)) p_pos)
   apply le_of_mul_le_mul_right _ hd
   unfold Span at h
   generalize max (0:ℚ) (1565/100-307*r)=ajE at h₂ ⊢
   field_simp
   linarith only[h,h₂]
 exact h.tangent hp hd
variable{tick:ℕ}
structure avX.ajz(C:avX) (P:Phase) (tick:ℕ) (r f:ℚ):Prop where
 span:∃d:ℚ,0<d∧d*r≤val P.C∧f*max 0 (d-tick)≤C.n ∧
  C.Span P (val 101000000*d)
theorem avX.ajz.bound(h:C.ajz P tick r f)(hf:Frame P E)
  (hp:P.Tangent)(ha:Active z r)(hx:x*C.N≤B*f)
  (hu:∀d:ℚ,0<d→d*r≤val P.C →
   u≤52152*r/d+x*r*max 0 (d-tick)):
  val P.axis*max 0 (u-P.dWr r*r)*C.N≤C.q E z.t:=by
 obtain⟨d,hd,hc,hn,hs⟩:=h.span
 have h₀:(u-P.dWr r*r)*C.N≤r*C.mass:=by
  have he:=hu d hd hc
  rw[←div_mul_eq_mul_div] at he
  unfold mass
  have h₁:=mul_le_mul_of_nonneg_right hx (le_max_left 0 (d-tick))
  have h₂:=mul_le_mul_of_nonneg_left hn hEi.le
  linarith only[mul_le_mul_of_nonneg_left (hs.aQI hp hd hc) ha.2.1.le,
   mul_le_mul_of_nonneg_left h₁ ha.2.1.le,mul_le_mul_of_nonneg_left h₂ ha.2.1.le,
   mul_le_mul_of_nonneg_right he C.afs]
 have h₁:max 0 (u-P.dWr r*r)*C.N≤(z.t-val 250000)*C.mass:=by
  rw[max_mul_of_nonneg _ _ C.afs,zero_mul]
  exact max_le (mul_nonneg ha.aNJ.le C.hEC)
   (h₀.trans (mul_le_mul_of_nonneg_right ha.2.2 C.hEC))
 rw[mul_assoc]
 apply(mul_le_mul_of_nonneg_left h₁ (gcn _)).trans
 apply(le_div_iff₀ (norm_pos hf.positive)).mpr
 linarith only[mul_le_mul_of_nonneg_right hf.axis (mul_nonneg ha.aNJ.le C.hEC)]
theorem ps7.axis{ι κ:Type*}{I:Finset ι}{J:Finset κ}
  {s:ι→avX}{l:κ→ Curve}(h:ps7 P E z I J s l)
  (hf:Frame P E)(hp:P.Tangent)
  (hx:∀i∈I,x*(s i).N≤B*f)
  (hs:∀i∈I, ∀r,Active z r→(s i).ajz P tick r f):
  P.gaP z tick x:=by
 intro r ha u hu
 exact h.nzt hf ha (fun i hi=>(hs i hi r ha).bound hf hp ha (hx i hi) hu)
end ahk.Dual
noncomputable section
open Polynomial Finset Module
open scoped Polynomial.Bivariate
namespace ahk.Plane
/- IrisPlaneDirect -/
section
structure ajh(x y j l w:ℕ):Prop where
 vertical:y≤w+1
 horizontal:x+w≤l+y+1
 size:j+2*x*y<l*y+w*(x-y)+y^2+2*x+y
theorem uml{x y j d t:ℕ}(hxy:y≤x)(hy:0<y)(hd:0<d)
  (hj:j≤d*(y^2+2*(x-y)*y+(x-y))+t):
  ajh x y j (2*d*x+t-1) (2*d*y-1):=by
 obtain⟨b,rfl⟩:=Nat.exists_eq_add_of_le hxy
 rw[Nat.add_sub_cancel_left] at hj
 have h₀:y≤d*y:=Nat.le_mul_of_pos_left _ hd
 have h₁:b≤d*b:=Nat.le_mul_of_pos_left _ hd
 have hw:2*d*y-1+1=2*d*y:=Nat.sub_add_cancel (by nlinarith only[hy,h₀])
 have hl:2*d*(y+b)+t-1+1=2*d*(y+b)+t:=by
  apply Nat.sub_add_cancel
  nlinarith only[hy,h₀,h₁,Nat.zero_le t,Nat.zero_le b]
 refine⟨by nlinarith only[hw,h₀,hy],?_,?_⟩
 · nlinarith only[hw,hl,h₁,Nat.zero_le t,Nat.zero_le b]
 · rw[Nat.add_sub_cancel_left]
   have hz:b≤b*y:=Nat.le_mul_of_pos_right _ hy
   have hq₀:b≤y^2+2*b*y:=by nlinarith
   have hq:d*b+(y^2+2*b*y)≤d*(y^2+2*b*y)+b:=by
    have h₃:=Nat.le_mul_of_pos_left (y^2+2*b*y-b) hd
    have h₄:=Nat.sub_add_cancel hq₀
    nlinarith only[h₃,h₄,congrArg (d * ·) h₄]
   have ht:t≤t*y:=Nat.le_mul_of_pos_right _ hy
   nlinarith only[hj,hy,hq,ht,congrArg (· * y) hl,congrArg (· * b) hw]
variable{k E:Type*} [Field k][Field E][Algebra k E][FiniteDimensional k E]
variable{α β:E}{F:k[X][Y]}{l w:ℕ}
theorem ajh.span(hp:Prime F)(hF:aevalAeval α β F=0)
  (hy:0<F.natDegree)(hgen:Algebra.adjoin k ({α,β}:Set E)= ⊤)
  (h:ajh (total F) F.natDegree (finrank k E) l w):
  support k α β l w= ⊤ :=
 nu7 hp hF hy h.vertical h.horizontal hgen h.size
theorem uh5{d t:ℕ}(hp:Prime F)(hF:aevalAeval α β F=0)
  (hy:0<F.natDegree)(hgen:Algebra.adjoin k ({α,β}:Set E)= ⊤)
  (hd:0<d)
  (hj:finrank k E≤d*(F.natDegree^2+2*(total F-F.natDegree)*F.natDegree+
   (total F-F.natDegree))+t):
  support k α β (2*d*total F+t-1) (2*d*F.natDegree-1)= ⊤ :=
 (uml (ulB _) hy hd hj).span hp hF hy hgen
end
/- IrisPlaneRound -/
section
def fee(θ x y:ℚ):=θ*x+(1-θ)*y
def area(x y:ℚ):=2*x*y-y^2
structure Room(θ x y j D:ℚ):Prop where
 horizontal:x≤D
 vertical:y≤θ*D
 size:j+area x y≤D*fee θ x y+x+y
 gap:(1-θ)*D≤x→j+x^2≤D*x+2*x
def Provides(θ D:ℚ)(x y j:ℕ):Prop:=
 ∃l w:ℕ,(l:ℚ)≤D∧(w:ℚ)≤θ*D∧ajh x y j l w
variable{θ x y j D l w:ℚ}
theorem Room.full(h:Room θ x y j D)(hxy:y≤x)(hy:0<y)
  (hl:D<l+1)(hw:θ*D<w+1):
  j+2*x*y<l*y+w*(x-y)+y^2+2*x+y:=by
 have hs:=h.size
 unfold area fee at hs
 linarith only[hs,mul_lt_mul_of_pos_right hl hy,
  mul_le_mul_of_nonneg_right hw.le (sub_nonneg.mpr hxy)]
theorem Room.narrow(h:Room θ x y j D)(hxy:y≤x)(hy:0<y)
  (hl:D<l+1)(hw:w+x=l+1+y)(hw':w≤θ*D):
  j+2*x*y<l*y+w*(x-y)+y^2+2*x+y:=by
 have hs:=h.gap (by linarith only[hl,hw,hw',hy])
 linarith only[hs,mul_lt_mul_of_pos_right hl (hy.trans_le hxy),congrArg (· * (x-y)) hw]
theorem Room.round{x y j:ℕ}(h:Room θ x y j D)(hxy:y≤x)(hy:0<y):
  Provides θ D x y j:=by
 let l:= ⌊D⌋₊
 let w:=min ⌊θ*D⌋₊ (l+1+y-x)
 have h₁:x≤l:=Nat.le_floor h.horizontal
 have h₂:=Nat.le_floor h.vertical
 have h₃:(w:ℚ)≤θ*D:=
  (Nat.cast_le.mpr (min_le_left _ _)).trans
   (Nat.floor_le ((Nat.cast_nonneg _).trans h.vertical))
 refine⟨l,w,Nat.floor_le ((Nat.cast_nonneg _).trans h.horizontal),h₃,?_,?_,?_⟩
 · unfold w
   omega
 · unfold w
   omega
 · apply(Nat.cast_lt (α:=ℚ)).mp
   rw[Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_add,
    Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hxy,Nat.cast_pow,
    Nat.cast_mul,Nat.cast_ofNat]
   have hxy':(y:ℚ)≤x:=by exact_mod_cast hxy
   have hy':0<(y:ℚ):=by exact_mod_cast hy
   have hl:D<(l:ℚ)+1:=Nat.lt_floor_add_one _
   rcases min_choice ⌊θ*D⌋₊ (l+1+y-x) with h₄|h₄
   · apply h.full hxy' hy' hl
     rw[show w= ⌊θ*D⌋₊ from h₄]
     exact Nat.lt_floor_add_one _
   · apply h.narrow hxy' hy' hl _ h₃
     exact_mod_cast (show w+x=l+1+y by unfold w;omega)
variable{k E:Type*} [Field k][Field E][Algebra k E][FiniteDimensional k E]
variable{α β:E}{F:k[X][Y]}
theorem Room.span(hp:Prime F)(hF:aevalAeval α β F=0)
  (hy:0<F.natDegree)(hgen:Algebra.adjoin k ({α,β}:Set E)= ⊤)
  (h:Room θ (total F) F.natDegree (finrank k E) D):
  ∃l w:ℕ,(l:ℚ)≤D∧(w:ℚ)≤θ*D∧support k α β l w= ⊤ := by
 obtain⟨l,w,hl,hw,hfit⟩:=h.round (ulB F) hy
 exact⟨l,w,hl,hw,hfit.span hp hF hy hgen⟩
end
end ahk.Plane
end
namespace ahk.Plane
/- IrisPlaneFee -/
section
def a(θ:ℚ):=θ-θ^2/2
structure Slope(θ:ℚ):Prop where
 lo:1/4≤θ
 hi:θ≤1/3
variable{θ x y D:ℚ}
theorem Slope.pos(h:Slope θ):0<θ:=by linarith only[h.lo]
theorem Slope.lt(h:Slope θ):θ<1:=by linarith only[h.hi]
theorem Slope.ap(h:Slope θ):0<a θ:=by
 unfold a
 nlinarith only[h.pos,h.lt]
theorem Slope.rP7(_h:Slope θ):a θ≤θ:=by
 unfold a
 nlinarith only[sq_nonneg θ]
theorem Slope.hJt(h:Slope θ)(hxy:y≤x):fee θ x y≤x:=by
 unfold fee
 nlinarith only[mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr h.lt.le)]
theorem Slope.gdq(h:Slope θ)(hxy:y≤x):y≤fee θ x y:=by
 unfold fee
 nlinarith only[mul_le_mul_of_nonneg_left hxy h.pos.le]
theorem Slope.aRG(h:Slope θ){u v:ℚ}(hxu:x≤u)(hyv:y≤v):
  fee θ x y≤fee θ u v:=by
 unfold fee
 exact add_le_add (mul_le_mul_of_nonneg_left hxu h.pos.le)
  (mul_le_mul_of_nonneg_left hyv (sub_nonneg.mpr h.lt.le))
theorem Slope.horizontal(h:Slope θ)(hx:0≤x)(hy:0≤y)
  (hd:fee θ x y≤D*a θ):x≤D:=by
 apply le_of_mul_le_mul_right _ h.ap
 unfold fee at hd
 linarith only[hd,mul_le_mul_of_nonneg_left h.rP7 hx,
  mul_nonneg (sub_nonneg.mpr h.lt.le) hy]
theorem Slope.vertical(h:Slope θ)(hxy:y≤x)(hy:0≤y)
  (hd:fee θ x y≤D*a θ):y≤θ*D:=by
 have hp:0≤D:=(hy.trans hxy).trans (h.horizontal (hy.trans hxy) hy hd)
 linarith only[h.gdq hxy,hd,mul_le_mul_of_nonneg_left h.rP7 hp]
theorem rP9(θ x y:ℚ):2*a θ*area x y≤(fee θ x y)^2:=by
 unfold a area fee
 linarith only[sq_nonneg (θ*x-y)]
theorem blV(hxy:y≤x)(hy:1≤y):x≤area x y:=by
 unfold area
 linarith only[mul_nonneg (sub_nonneg.mpr hxy) (show 0≤y by linarith),
  mul_nonneg (sub_nonneg.mpr hy) (show 0≤x by linarith)]
theorem Slope.sr7(h:Slope θ)(hx:0≤x)(hy:0≤y):
  a θ*(area x y+x^2)≤x*fee θ x y:=by
 have hp:0≤1-3*θ+θ^2:=by linarith only[h.hi,sq_nonneg θ]
 have h₁:=mul_nonneg hp (mul_nonneg hx hy)
 have h₂:=mul_nonneg h.ap.le (sq_nonneg y)
 unfold fee a area at *
 linarith only[h₁,h₂,sq_nonneg (θ*x)]
theorem Slope.umr(h:Slope θ)(hxy:y≤x)(hy:1≤y)
  (hb:2≤y∨4≤x):2-θ≤fee θ x y:=by
 rcases hb with hb|hb
 · linarith only[h.pos,h.gdq hxy,hb]
 · have h₁:=h.aRG hb hy
   unfold fee at *
   linarith only[h₁,h.lo]
theorem Slope.a9j:Slope (28896/88024):=by constructor<;>norm_num
end
/- IrisPlaneProper -/
section
variable{θ x y d t j D G:ℚ}
structure Proper(x y d t j:ℚ):Prop where
 xy:y≤x
 vertical:1≤y
 degree:1≤d
 agd:0≤t
 ahw:j≤d*(area x y+x-y)+t
def gbc(θ x y d t:ℚ):=d*fee θ x y+θ*t/2
theorem Proper.aaS(h:Proper x y d t j)(hθ:Slope θ):
  fee θ x y≤gbc θ x y d t:=by
 have hp:0≤fee θ x y:=le_trans (by linarith only[h.vertical]) (hθ.gdq h.xy)
 unfold gbc
 linarith only[mul_nonneg (sub_nonneg.mpr h.degree) hp,mul_nonneg hθ.pos.le h.agd]
theorem Proper.kEW(h:Proper x y d t j):
  j+area x y≤2*d*area x y+t+x+y:=by
 have hq:=blV h.xy h.vertical
 linarith only[h.ahw,mul_nonneg (sub_nonneg.mpr h.degree) (sub_nonneg.mpr hq),
  mul_nonneg (sub_nonneg.mpr h.degree) (show 0≤y by linarith only[h.vertical]),h.vertical]
theorem Proper.umm(h:Proper x y d t j):
  j+x^2≤d*(area x y+x^2)+t+2*x:=by
 have hx:=h.vertical.trans h.xy
 have hx':x≤x^2:=by nlinarith
 linarith only[h.ahw,hx,
  mul_nonneg (sub_nonneg.mpr h.degree) (sub_nonneg.mpr hx'),
  mul_nonneg (show 0≤d by linarith only[h.degree]) (show 0≤y by linarith only[h.vertical])]
theorem Proper.agE(h:Proper x y d t j)(hθ:Slope θ)
  (hb:2≤y∨4≤x)(hd:gbc θ x y d t≤D*a θ):
  Room θ x y j D:=by
 have hy:0≤y:=by linarith only[h.vertical]
 have hx:=hy.trans h.xy
 have hf:=hy.trans (hθ.gdq h.xy)
 have hp:=hθ.umr h.xy h.vertical hb
 have h₁:2*a θ≤θ*fee θ x y:=by
  have hz:=mul_le_mul_of_nonneg_left hp hθ.pos.le
  unfold a
  linarith only[hz]
 have h₂:=h.aaS hθ
 refine⟨hθ.horizontal hx hy (h₂.trans hd),hθ.vertical h.xy hy (h₂.trans hd),?_,?_⟩
 · apply le_trans h.kEW
   apply add_le_add_left
   apply add_le_add_left
   apply le_of_mul_le_mul_right _ hθ.ap
   unfold gbc at hd
   linarith only[mul_le_mul_of_nonneg_right hd hf,
    mul_le_mul_of_nonneg_left (rP9 θ x y) (show 0≤d by linarith only[h.degree]),
    mul_le_mul_of_nonneg_right h₁ h.agd]
 · intro _
   apply le_trans h.umm
   apply add_le_add_left
   apply le_of_mul_le_mul_right _ hθ.ap
   have h₃:=h₁.trans (mul_le_mul_of_nonneg_left (hθ.hJt h.xy) hθ.pos.le)
   unfold gbc at hd
   linarith only[mul_le_mul_of_nonneg_right hd hx,
    mul_le_mul_of_nonneg_left (hθ.sr7 hx hy) (show 0≤d by linarith only[h.degree]),
    mul_le_mul_of_nonneg_right h₃ h.agd]
theorem Proper.high(h:Proper x y d t j)(hθ:Slope θ)
  (hb:2≤y∨4≤x)(hg:gbc θ x y d t≤G):
  Room θ x y j (G/a θ):=by
 apply h.agE hθ hb
 rwa[div_mul_cancel₀ _ hθ.ap.ne']
theorem Proper.bct(h:Proper x 1 d t j)(hθ:Slope θ)
  (hx:x≤6)(hg:gbc θ x 1 d t≤G):
  j≤2*G/θ:=by
 have hx':0≤x:=by linarith only[h.xy]
 have hxθ:=mul_le_mul_of_nonneg_right hθ.hi hx'
 have h₁:θ*(area x 1+x-1)≤2*fee θ x 1:=by
  unfold area fee
  linarith only[hxθ,hx]
 apply(le_div_iff₀ hθ.pos).mpr
 unfold gbc at hg
 linarith only[hg,mul_le_mul_of_nonneg_right h.ahw hθ.pos.le,
  mul_le_mul_of_nonneg_left h₁ (show 0≤d by linarith only[h.degree])]
theorem Proper.low(h:Proper x 1 d t j)(hθ:Slope θ)
  (hx:x≤6)(hg:gbc θ x 1 d t≤G)
  (hD:2*G/θ+x≤D*fee θ x 1):
  Room θ x 1 j D:=by
 have hx':=h.xy
 have hf:1≤fee θ x 1:=hθ.gdq h.xy
 have hf':=(h.aaS hθ).trans hg
 have h₀:2*fee θ x 1≤(2*G/θ)*θ:=by
  rw[div_mul_cancel₀ _ hθ.pos.ne']
  linarith only[hf']
 have hD':6≤D:=by
  apply le_of_mul_le_mul_right _ (show 0<fee θ x 1 by linarith only[hf])
  have h₁:6*fee θ x 1≤2*G/θ:=by
   apply(le_div_iff₀ hθ.pos).mpr
   linarith only[hf',mul_le_mul_of_nonneg_right hθ.hi
    (show 0≤fee θ x 1 by linarith only[hf])]
  linarith only[h₁,hD,hx']
 have hd:2≤θ*D:=by
  apply le_of_mul_le_mul_right _ (show 0<fee θ x 1 by linarith only[hf])
  linarith only[h₀,mul_le_mul_of_nonneg_left hD hθ.pos.le,
   mul_nonneg hθ.pos.le (show 0≤x by linarith only[hx'])]
 have hj:=h.bct hθ hx hg
 refine⟨hx.trans hD',by linarith only[hd],?_,?_⟩
 · unfold area
   linarith only[hj,hD]
 · intro _
   have h₁:4≤(1-θ)*D:=by
    nlinarith only[hθ.hi,hD']
   have h₂:=mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hx')
   unfold fee at hD
   linarith only[hj,hD,h₂,mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr hx)]
end
/- IrisPlaneInvariant -/
section
variable{θ x y j t r z D f G:ℚ}
theorem Slope.ratio(hθ:Slope θ)(hf:0<f)(hf':f≤G)
  (h:4*a θ*(G-f)≤θ*f^2)(hz:1≤z)(hz':θ*G≤4*a θ*(z^2-z)):
  G≤z*f:=by
 have hp:=hf.trans_le hf'
 have h₁:0<G+(z-1)*f:=add_pos_of_pos_of_nonneg hp
  (mul_nonneg (sub_nonneg.mpr hz) hf.le)
 apply le_of_mul_le_mul_right _ (mul_pos hθ.ap h₁)
 linarith only[mul_le_mul_of_nonneg_right h hp.le,
  mul_le_mul_of_nonneg_right hz' (sq_nonneg f)]
theorem Slope.rQG(hθ:Slope θ){u:ℚ}(hu:1≤u)
  (hs:1+θ*G/a θ≤u^2):
  1≤(1+u)/2∧θ*G≤4*a θ*(((1+u)/2)^2-(1+u)/2):=by
 refine⟨by linarith only[hu],?_⟩
 have hh:=mul_le_mul_of_nonneg_right hs hθ.ap.le
 rw[add_mul,div_mul_cancel₀ _ hθ.ap.ne'] at hh
 linarith only[hh]
theorem Slope.central(hθ:Slope θ)(hx:(1-θ)*D≤x)
  (hx':θ*x≤D*a θ)(hd:0≤D):D^2*a θ/2≤x*(D-x):=by
 have hx₀:θ*D/2≤x:=by
  linarith only[hx,mul_le_mul_of_nonneg_right hθ.hi hd,hd]
 have hx₁:x≤D-θ*D/2:=by
  apply le_of_mul_le_mul_left _ hθ.pos
  unfold a at hx'
  linarith only[hx']
 unfold a
 linarith only[mul_nonneg (sub_nonneg.mpr hx₀) (sub_nonneg.mpr hx₁)]
theorem Slope.invariant(hθ:Slope θ)(hxy:y≤x)(hy:1≤y)(hr:0<r)
  (ht:0≤t)(ht':t+x≤area x y)
  (hG:G=fee θ x y+θ*t/2)
  (hj:j*r≤G)
  (hz:1≤z)(hz':θ*G≤4*a θ*(z^2-z))
  (h₁:G≤D*a θ)(h₂:2≤D*r)(h₃:G/(2*a θ)+z/r≤D):
  Room θ x y j D:=by
 have hy₀:0≤y:=by linarith only[hy]
 have hx:=hy₀.trans hxy
 have hf:0<fee θ x y:=(show 0<y by linarith only[hy]).trans_le (hθ.gdq hxy)
 have hf':fee θ x y≤G:=by linarith only[hG,mul_nonneg hθ.pos.le ht]
 have hp:=hf.trans_le hf'
 have hd:=hθ.horizontal hx hy₀ (hf'.trans h₁)
 have hD:=hx.trans hd
 refine⟨hd,hθ.vertical hxy hy₀ (hf'.trans h₁),?_,?_⟩
 · have hgap:4*a θ*(G-fee θ x y)≤θ*(fee θ x y)^2:=by
    have ht₁:t≤area x y:=by linarith only[ht',hx]
    rw[hG]
    linarith only[mul_le_mul_of_nonneg_left (rP9 θ x y) hθ.pos.le,
     mul_le_mul_of_nonneg_left ht₁ (mul_nonneg hθ.pos.le hθ.ap.le)]
   have hz₁:=hθ.ratio hf hf' hgap hz hz'
   have hj₁:j≤(z/r)*fee θ x y:=by
    rw[div_mul_eq_mul_div,le_div_iff₀ hr]
    exact hj.trans hz₁
   have hq:area x y≤G/(2*a θ)*fee θ x y:=by
    rw[div_mul_eq_mul_div,le_div_iff₀ (mul_pos (by norm_num) hθ.ap)]
    linarith only[rP9 θ x y,mul_le_mul_of_nonneg_right hf' hf.le]
   linarith only[mul_le_mul_of_nonneg_right h₃ hf.le,hq,hj₁,hx,hy₀]
 · intro hsmall
   have hx':θ*x≤D*a θ:=by
    have hh:=hf'.trans h₁
    unfold fee at hh
    linarith only[hh,mul_nonneg (sub_nonneg.mpr hθ.lt.le) hy₀]
   have hj₁:j≤D*G/2:=by
    apply le_of_mul_le_mul_right _ hr
    linarith only[hj,mul_le_mul_of_nonneg_right h₂ hp.le]
   linarith only[hθ.central hsmall hx' hD,mul_le_mul_of_nonneg_left h₁ hD,hj₁,hx]
end
end ahk.Plane
namespace ahk.Dual
/- IrisSheetPlane -/
section
open Plane Polynomial Module
open scoped Polynomial.Bivariate
theorem slope:Slope θ:=by constructor<;>norm_num[θ]
theorem rQp{G:ℚ}(hg:0≤G):G≤jetDegree G*a θ:=by
 norm_num[jetDegree,val,Certificate.rat,unit,a,θ]
 linarith only[hg]
theorem rQq{G:ℚ}(hg:0≤G):2*G/θ≤gbL G:=by
 apply le_max_of_le_right
 norm_num[val,Certificate.rat,unit,θ]
 linarith only[hg]
theorem umq{G r v:ℚ}(hg:0≤G):
  G/(2*a θ)+((1+v)/2)/r≤ul3 G r v:=by
 apply le_max_of_le_right
 apply le_max_of_le_right
 rw[show(1+v)/2/r=(1+v)/(2*r) by ring]
 apply add_le_add_left
 norm_num[val,Certificate.rat,unit,a,θ]
 linarith only[hg]
def avX.hFF(C:avX)(P:Phase)(x y j:ℚ):=
 ∀D,Room θ x y j D→ C.Span P (val 101000000*D)
variable{P:Phase}{C:avX}{G x y j d t r v E:ℚ}{z:Entry}
theorem avX.umw{k L:Type*} [Field k][Field L][Algebra k L]
  [FiniteDimensional k L]{α β:L}{F:k[X][Y]}
  (hp:Prime F)(hF:aevalAeval α β F=0)(hy:0<F.natDegree)
  (hgen:Algebra.adjoin k ({α,β}:Set L)= ⊤)
  (he:∀(D:ℚ)(l w:ℕ),(l:ℚ)≤D→(w:ℚ)≤θ*D →
   support k α β l w= ⊤ → C.Span P (val 101000000*D)):
  C.hFF P (total F) F.natDegree (finrank k L):=by
 intro D hr
 obtain⟨l,w,hl,hw,hs⟩:=hr.span hp hF hy hgen
 exact he D l w hl hw hs
theorem avX.hFF.proper(h:C.hFF P x y j)
  (hp:Proper x y d t j)(hb:2≤y∨4≤x)
  (hg:gbc θ x y d t≤G):C.Span P (val 101000000*jetDegree G):=by
 have hf:=(hp.aaS slope).trans hg
 have h₀:=hp.vertical.trans ((slope.gdq hp.xy).trans hf)
 exact h _ (hp.agE slope hb (hg.trans (rQp (by linarith only[h₀]))))
theorem avX.hFF.invariant(h:C.hFF P x y j)
  (hxy:y≤x)(hy:1≤y)(hr:0<r)(ht:0≤t)
  (ht':t+x≤area x y)(hG:z.G=fee θ x y+θ*t/2)
  (hj:j*r≤z.G)(hg:z.G≤G)
  (hv:0≤v)(hv':1+val 119700000*G≤v^2):
  C.Span P (val 101000000*ul3 G r v):=by
 have h₀:0≤z.G:=by
  linarith only[hG,hy,slope.gdq hxy,mul_nonneg θ_pos.le ht]
 have h₁:=h₀.trans hg
 have h₂:1+θ*z.G/a θ≤v^2:=by
  apply le_trans _ hv'
  have h₃:θ/a θ≤val 119700000:=by norm_num[a,θ,val,unit,Certificate.rat]
  rw[mul_comm θ,mul_div_assoc,mul_comm (val 119700000)]
  exact add_le_add le_rfl (mul_le_mul hg h₃ (div_nonneg θ_pos.le slope.ap.le) h₁)
 have h₄:1≤v:=by
  by_contra! hvlt
  linarith only[hv',mul_nonneg (gcn 119700000) h₁,
   mul_pos (sub_pos.mpr hvlt) (show 0<1+v by linarith only[hv])]
 obtain⟨ha,hb⟩:=slope.rQG h₄ h₂
 apply h
 apply slope.invariant hxy hy hr ht ht' hG hj ha hb
 · exact(hg.trans (rQp h₁)).trans (mul_le_mul_of_nonneg_right
    (le_max_left _ _) slope.ap.le)
 · apply(div_le_iff₀ hr).mp
   exact le_max_of_le_right (le_max_left _ _)
 · apply le_trans _ (umq h₁)
   exact add_le_add (div_le_div_of_nonneg_right hg (mul_nonneg (by norm_num) slope.ap.le)) le_rfl
end
/- IrisSheetCut -/
section
open Plane aae Finset
variable{P:Phase}{C:avX}{g h d d' b a₁ j n H H':ℚ}
theorem avX.qqK.mono(hc:C.qqK P d h)(hd:d≤d'):
  C.qqK P d' h:=by
 intro x hx hh ht
 apply hc x hx _ ht
 exact(mul_le_mul_of_nonneg_left hd hx).trans
  (hh.trans (m7e (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _))))
theorem avX.qqK.sum{ι:Type*}{I:Finset ι}{s:ι→avX}
  (hs:∀i∈I,(s i).qqK P d h)
  (hn:C.N≤ ∑i∈I,(s i).N)
  (hm:(∑i∈I,(s i).mass)≤C.mass):C.qqK P d h:=by
 intro x hx hh ht
 apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn hx) gj8.le)
 apply le_trans _ (mul_le_mul_of_nonneg_left hm p_pos.le)
 rw[mul_sum,sum_mul,mul_sum]
 exact sum_le_sum fun i hi=>hs i hi x hx hh ht
theorem umh(hg:1≤g)(ha:a₁≤397000)
  (hn:0≤n)(hn':57/10000*n≤g)
  (hH:H'≤1720000)
  (hq:p*j≤(g+1)*H'/θ+a₁*n):j≤g/θ:=by
 have h₀:=mul_le_mul_of_nonneg_left hH (show 0≤g+1 by linarith only[hg])
 have h₁:=mul_le_mul_of_nonneg_right ha hn
 norm_num[θ,p] at hq ⊢
 linarith only[hg,hn',hq,h₀,h₁]
theorem aCv{x:ℚ}(hg:1≤g)(hh:g/2≤h)(ha:a₁≤397000)
  (hb:2*a θ*b≤4*B*h)(hH:0≤H)(hn:0≤n)
  (hx:0≤x)(hd:x*(val 101000000*(g/θ))≤10/89)(ht:x*(8*h)≤1):
  x*((g+1)/θ*p*H+(p*b+a₁)*n)≤p*(H+B*n):=by
 have h₀:x*((g+1)/θ)≤1:=by
  have he:=mul_le_mul_of_nonneg_left hg hx
  norm_num[θ,val,unit,Certificate.rat] at hd ⊢
  linarith only[he,hd]
 have h₁:p*b+a₁≤8*h*p*B:=by
  norm_num[a,θ,B,p] at hb ⊢
  linarith only[hg,hh,hb,ha]
 have h₂:x*(p*b+a₁)≤p*B:=by
  linarith only[mul_le_mul_of_nonneg_left h₁ hx,
   mul_le_mul_of_nonneg_right ht (mul_nonneg p_pos.le hEi.le)]
 linarith only[mul_le_mul_of_nonneg_right h₀ (mul_nonneg p_pos.le hH),
  mul_le_mul_of_nonneg_right h₂ hn]
theorem avX.umt(hg:1≤g)(hh:g/2≤h)
  (ha:a₁≤397000)(hb:2*a θ*b≤4*B*h)
  (hq:C.N*scale≤(g+1)/θ*p*C.H+(p*b+a₁)*C.n):
  C.qqK P (val 101000000*(g/θ)) h:=by
 intro x hx hd ht
 rw[mul_assoc]
 apply le_trans (mul_le_mul_of_nonneg_left hq hx)
 exact aCv hg hh ha hb C.height C.degree hx (hd.trans (min_le_left _ _)) ht
theorem avX.umx(hg:0<g)
  (hs:C.Span P (val 101000000*(g/θ))):
  C.qqK P (val 101000000*(g/θ)) h:=
 hs.charge (mul_pos (val_pos Dp) (div_pos hg θ_pos))
theorem avX.umi(hg:1≤g)(ha:a₁≤397000)
  (hn:0≤n)(hn':57/10000*n≤g)(hH:H'≤1720000)
  (hq:p*j≤(g+1)*H'/θ+a₁*n)(hs:C.Span P (val 101000000*j)):
  C.qqK P (val 101000000*(g/θ)) h:=
 umx (by linarith only[hg]) (hs.mono (mul_le_mul_of_nonneg_left
  (umh hg ha hn hn' hH hq) (gcn _)))
end
end ahk.Dual
section
/- IrisAway -/
section
noncomputable section
namespace ahk.Dual
open Plane aae
def rQa(g:ℚ):=val 101000000*(g/θ)
def rQb(x:ℚ):=min 1 (800000*x)
variable{x g h a₁ b H n N j:ℚ}{P:Phase}
theorem rQf(hg:1≤g):1≤rQa g:=by
 norm_num[rQa,val,unit,Certificate.rat,θ]
 linarith only[hg]
theorem rQe(hg:1≤g)(hx:0≤x)
  (hd:x*rQa g≤a5d (P.L*rQa g)):7*x≤rQb x:=by
 have hh:=(mul_le_mul_of_nonneg_left (rQf hg) hx).trans (hd.trans (min_le_left _ _))
 exact le_min (by linarith only[hh]) (by linarith only[hx])
theorem rQc(hg:1≤g)(ha:a₁≤1000000)(hn:0≤n)(hn':57/10000*n≤g)
  (hH:H≤3490000)(hq:p*j≤(g+1)*H/θ+a₁*n):j≤rQa g:=by
 have h₀:=mul_le_mul_of_nonneg_left hH (show 0≤g+1 by linarith only[hg])
 have h₁:=mul_le_mul_of_nonneg_right ha hn
 norm_num[θ,p,rQa,val,unit,Certificate.rat] at hq ⊢
 linarith only[hg,hn',hq,h₀,h₁]
theorem rQh(hg:1≤g)(hu:rQa g≤3252)(hx:0≤x)
  (hd:x*rQa g≤a5d (P.L*rQa g)):
  x*((g+1)/θ)≤rQb x:=by
 have he:=mul_le_mul_of_nonneg_left hg hx
 have hh:=hd.trans (min_le_left _ _)
 have hh':=mul_le_mul_of_nonneg_left hu hx
 norm_num[θ,rQa,val,unit,Certificate.rat] at hh hh' ⊢
 exact le_min (by linarith only[hh,he]) (by linarith only[hh',he,hx])
theorem umj(hg:1≤g)(hu:rQa g≤3252)(hh:g/2≤h)
  (ha:a₁≤1000000)(hb:2*a θ*b≤4*B*h)(hH:0≤H)(hn:0≤n)
  (hx:0≤x)(hd:x*rQa g≤a5d (P.L*rQa g))(ht:x*(8*h)≤1)
  (hc:N≤(g+1)/θ*H+(p*b+a₁)*n):
  x*N≤rQb x*H+(p*B+x)*n:=by
 have h₁:p*b+a₁≤8*h*p*B:=by
  norm_num[a,θ,B,p] at hb ⊢
  linarith only[hg,hh,hb,ha]
 have h₂:x*(p*b+a₁)≤p*B+x:=by
  linarith only[hx,mul_le_mul_of_nonneg_left h₁ hx,
   mul_le_mul_of_nonneg_right ht (mul_nonneg p_pos.le hEi.le)]
 linarith only[mul_le_mul_of_nonneg_left hc hx,
  mul_le_mul_of_nonneg_right (rQh hg hu hx hd) hH,mul_le_mul_of_nonneg_right h₂ hn]
theorem rQg(hg:1≤g)(hu:rQa g≤3252)
  (hL:P.L≤72936)(hH:0≤H)(hn:0≤N)
  (hx:0≤x)(hd:x*rQa g≤a5d (P.L*rQa g))
  (hc:a5d (P.L*rQa g)*N≤rQa g*H):
  x*N≤rQb x*H:=by
 rw[rQb,min_mul_of_nonneg _ _ hH]
 apply le_min
 · apply le_of_mul_le_mul_left _ (show 0<rQa g by linarith only[rQf hg])
   linarith only[hc,mul_le_mul_of_nonneg_right hd hn]
 have h₀:=Geo.umu hL hu
 have hr:0<a5d (P.L*rQa g):=by linarith only[h₀,rQf hg]
 have hh:N≤800000*H:=by
  apply le_of_mul_le_mul_left _ hr
  linarith only[hc,mul_le_mul_of_nonneg_right h₀ hH]
 linarith only[mul_le_mul_of_nonneg_left hh hx]
end ahk.Dual
end
end
/- AtlasPlaneAPI71 -/
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo
open Module baw baw.baA abk.Geometry MvPolynomial
open scoped Classical
variable{P:Ideal R}{F:R}{d:ℕ}
def rRx:Fin 4→Fin 5:=Fin.succAbove 2
def ggH(P:Ideal R):Ideal (MvPolynomial (Fin 4) Ω):=
 P.comap (rename rRx:MvPolynomial (Fin 4) Ω →ₐ[Ω] R)
def bbh(F:R):=wt (fsQ slots) F
def bbi(F:R):=degreeOf 1 F
def bbf(F:R):=degreeOf 3 F
def bbg(F:R):=degreeOf 4 F
structure baC(P:Ideal R) (F:R) (d:ℕ):Prop where
 irreducible:Irreducible F
 free:degreeOf 2 F=0
 test:∀Q:R,degreeOf 2 Q=0→(Q∈P↔F∣Q)
 pos:0<d
 value:mixed P [j4Q Ω (MvPolynomial.X 0:R),S,T]=(d:ℚ)*bbi F
 total:mixed P [frame 1 1,S,T]=(d:ℚ)*bbh F
 first:mixed P [frame 1 1,frame 1 1,S]=(d:ℚ)*bbg F
 second:mixed P [frame 1 1,frame 1 1,T]=(d:ℚ)*bbf F
theorem baC.mem(q:baC P F d):F∈P:=(q.test F q.free).mpr dvd_rfl
theorem baC.prime(q:baC P F d):Prime F:=q.irreducible.prime
theorem baC.index(q:baC P F d):wt (fsP slots) F=bbi F:=by
 have h₂:degreeOf 2 F≤0:=q.free.le
 apply le_antisymm
 · apply Finset.sup_le
   intro m hm
   change m 1+2*m 2≤degreeOf 1 F
   rw[Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp h₂ m hm)]
   exact degreeOf_le_iff.mp le_rfl m hm
 · apply degreeOf_le_iff.mpr
   intro m hm
   have ht:=Finset.le_sup (f:=fsP slots) hm
   exact le_trans (Nat.le_add_right (m 1) (2*m 2)) ht
end ahk.Geo
end
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
/- AtlasReverse71 -/
section
section
noncomputable section
namespace baw.baA
open Module Finset MvPolynomial abk.Geometry Filter
open scoped Classical
variable{σ k:Type} [Field k][Finite σ]
local notation "R" => MvPolynomial σ k
local notation "M" => idealOfVars σ k
variable{I J:Ideal (MvPolynomial σ k)}{f:MvPolynomial σ k}{m n:ℕ}
theorem reverse_step(hf:NZ I f)(h:I⊔Ideal.span {f}≤J):
  ∃c:ℕ, ∀m≥c,amX J 0 m+amX I 0 (m-c)≤amX I 0 m:=by
 obtain⟨c,hc⟩:=hf.azo M
 refine⟨c,fun m hm=> ?_⟩
 let U:=I⊔afE 0 (m+1)
 let V:=J⊔afE 0 (m+1)
 let W:=I⊔afE 0 (m-c+1)
 have huv:U≤V:=sup_le_sup_right (le_sup_left.trans h) _
 let F:=(Ideal.Quotient.factorₐ k huv).toLinearMap
 have hs:Function.Surjective F:=Ideal.Quotient.factor_surjective huv
 let L:=(Ideal.Quotient.mkₐ k U).toLinearMap.comp (LinearMap.mulLeft k f)
 have hi:LinearMap.range L≤LinearMap.ker F:=by
  rintro _ ⟨x,rfl⟩
  rw[LinearMap.mem_ker]
  change Ideal.Quotient.mk V (f*x)=0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
   (Ideal.mem_sup_left (J.mul_mem_right _ (h (Ideal.mem_sup_right
    (Ideal.mem_span_singleton_self _)))))
 have hk:LinearMap.ker L≤W.restrictScalars k:=by
  intro x hx
  change Ideal.Quotient.mk U (f*x)=0 at hx
  unfold U at hx
  rw[Ideal.Quotient.eq_zero_iff_mem,uek] at hx
  change x∈I⊔afE 0 (m-c+1)
  rw[uek,show m-c+1=m+1-c by omega]
  exact hc _ (by omega) x hx
 let G:=(Ideal.Quotient.mkₐ k W).toLinearMap
 have hG:Function.Surjective G:=Ideal.Quotient.mk_surjective
 have hg:LinearMap.ker L≤LinearMap.ker G:=by
  intro x hx
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (hk hx)
 have ht:finrank k (R ⧸ W)≤finrank k (LinearMap.range L):=by
  rw[←L.quotKerEquivRange.finrank_eq]
  let B:=(LinearMap.ker L).liftQ G hg
  have hb:Function.Surjective B:=by
   intro x
   obtain⟨a,rfl⟩:=hG x
   exact⟨Submodule.Quotient.mk a,rfl⟩
  letI:Module.Finite k (R ⧸ LinearMap.ker L):=Module.Finite.equiv L.quotKerEquivRange.symm
  exact LinearMap.finrank_le_finrank_of_surjective (f:=B) hb
 have he:=F.finrank_range_add_finrank_ker
 rw[LinearMap.range_eq_top.mpr hs,finrank_top] at he
 exact(Nat.add_le_add_left (ht.trans (Submodule.finrank_mono hi)) _).trans_eq he
theorem upe(h:I≤afE 0 1):tangent I≠ ⊤ := by
 intro he
 have h₀:(1:R)∈tangent I:=by rw[he];exact Submodule.mem_top
 have h₁:homogeneousComponent 0 (1:R)∈I⊔M^(0+1):=h₀ _
 rw[←uek,sup_eq_right.mpr h,afF] at h₁
 simpa using h₁
theorem uo8(hf:NZ I f)(h:I⊔Ideal.span {f}≤J)(hm:J≤afE 0 1):
  dim (tangent J)<dim (tangent I):=by
 obtain⟨c,hc⟩:=reverse_step hf h
 let P:=affineHilbertPolynomial (tangent I)
 let Q:=affineHilbertPolynomial (tangent J)
 have he:∀ᶠ n:ℕ in atTop,Q.eval (n:ℚ) ≤
   (Polynomial.backwardDifference (c:ℚ) P).eval (n:ℚ):=by
  obtain⟨d,hd⟩:=eventually_atTop.mp (udF I)
  filter_upwards [udF J,eventually_ge_atTop (d+c)] with n hn hh
  unfold P Q
  rw[hn,Polynomial.eval_backwardDifference,←Nat.cast_sub (by omega:c≤n),
   hd _ (by omega),hd _ (by omega),le_sub_iff_add_le]
  exact_mod_cast hc n (by omega)
 have ht:=Polynomial.natDegree_le_of_eventually_eval_natCast_le
  (eventually_eval_affineHilbertPolynomial_nonneg (tangent J)) he
 have hd:Q≠0:=fun hh=>by
  have hpos:=leadingCoeff_affineHilbertPolynomial_pos (upe hm)
  change 0<Q.leadingCoeff at hpos
  simp[hh] at hpos
 have hbd:Polynomial.backwardDifference (c:ℚ) P≠0:=by
  intro h₀
  have hu:=Polynomial.coeff_le_of_natDegree_le_of_eventually_eval_natCast_le
   (le_refl Q.natDegree) (by rw[h₀];simp) he
  rw[h₀,Polynomial.coeff_zero] at hu
  exact(leadingCoeff_affineHilbertPolynomial_pos (upe hm)).not_ge hu
 have hp:0<P.natDegree:=by
  by_contra! hh
  have he':=Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hh)
  rw[he',Polynomial.backwardDifference_C] at hbd
  contradiction
 exact lt_of_le_of_lt ht.1 ((Polynomial.natDegree_backwardDifference_le _ _).trans_lt
  (Nat.sub_lt hp Dp))
theorem upu(σ k:Type)[Field k]:
  afE (0:σ→k) 1=RingHom.ker ((aeval (0:σ→k):MvPolynomial σ k →ₐ[k] k)):=by
 ext f;rw[afF,RingHom.mem_ker]
open Algebra in
theorem upt(σ k:Type)[Field k][Finite σ]:
  dim (afE (0:σ→k) 1)=0:=by
 rw[upu]
 let φ:=(aeval (0:σ→k):MvPolynomial σ k →ₐ[k] k)
 let J:=RingHom.ker φ
 let g:=Ideal.Quotient.liftₐ J φ (fun _ h=>h)
 have hg:Function.Injective g:=by
  apply(injective_iff_map_eq_zero g).mpr
  intro x hx
  obtain⟨f,rfl⟩:=Ideal.Quotient.mk_surjective x
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
 have he:=trdeg_le_of_injective g hg
 rw[rPr (RingHom.ker_isPrime φ),show trdeg k k=0 from trdeg_eq_zero] at he
 exact_mod_cast Nat.eq_zero_of_le_zero (show dim J≤0 by exact_mod_cast he)
theorem upI(hp:I.IsPrime)(hm:I≤afE 0 1):
  dim I≤dim (tangent I):=by
 induction I using WellFounded.induction (wellFounded_gt (α:=Ideal R)) with
 | h I ih=>
  rcases hm.eq_or_lt with he|hl
  · rw[he,upt];exact Nat.zero_le _
  obtain⟨f,hf,ha⟩:=SetLike.exists_of_lt hl
  have h₁:I⊔Ideal.span {f}≤afE 0 1:=
   sup_le hl.le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hf))
  have ht:(afE (0:σ→k) 1).IsPrime:=by rw[upu];exact RingHom.ker_isPrime _
  obtain⟨P,hP,hQ⟩:=Ideal.exists_minimalPrimes_le h₁
  have hi:I<P:=lt_of_le_not_ge (le_sup_left.trans hP.le)
   (fun h=>ha (h (hP.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))))
  have he:dim P+1=dim I:=principalCut_natDegree_affineHilbertPolynomial_add_one ha hP
  have hn:NZ I f:=fun _ h=>(hp.mem_or_mem h).resolve_left ha
  have hh:=uo8 hn hP.le hQ
  have hz:=ih P hi hP.isPrime hQ
  omega
end baw.baA
end
end
/- AtlasGeoDim71 -/
section
noncomputable section
namespace baw.baA
open Module MvPolynomial Finset abk.Geometry
open scoped Classical
variable{σ τ K L ι:Type} [Field K][Field L][Algebra K L]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial σ L
variable{I:Ideal (MvPolynomial σ K)}{b:Basis ι K L}
variable{x:σ→K}{s:Finset ι}{a:ι→MvPolynomial σ K}
variable[Finite σ][IsAlgClosed K]
variable{δ:MvPolynomial σ K →ₐ[K] L}
open Algebra
theorem upd(L:Type)[Field L][Algebra K L](v:τ→ A)(g:MvPolynomial τ K):
  aeval (fun i=>original L (v i)) (original L g)= original L (aeval v g):=by
 induction g using MvPolynomial.induction_on with
 | C c=>simp[original]
 | add f g hf hg=>simp only[map_add,hf,hg]
 | mul_X f i hf=>rw[map_mul,map_mul,hf,map_mul,map_mul];simp[original]
theorem upm(L:Type)[Field L][Algebra K L](hp:I.IsPrime)
  (v:τ→ A)(h:Function.Injective ((Ideal.Quotient.mkₐ K I).comp (aeval v))):
  Function.Injective ((Ideal.Quotient.mkₐ L (un9 L I)).comp
   (aeval (fun i=>original L (v i)))):=by
 apply(injective_iff_map_eq_zero _).mpr
 intro g hg
 obtain⟨s,x,rfl⟩:=expand (Module.Free.chooseBasis K L) g
 rw[AlgHom.comp_apply,Ideal.Quotient.mkₐ_eq_mk,Ideal.Quotient.eq_zero_iff_mem] at hg
 simp only[map_sum,map_mul,aeval_C,algebraMap_eq,upd] at hg
 have hh:=(unY (a:=fun i=>aeval v (x i)) hp).mp hg
 apply sum_eq_zero
 intro i hi
 have he:x i=0:=(map_eq_zero_iff _ h).mp (Ideal.Quotient.eq_zero_iff_mem.mpr (hh i hi))
 rw[he,map_zero,mul_zero]
theorem upl(L:Type)[Field L][Algebra K L](hp:I.IsPrime):
  dim I≤dim (un9 L I):=by
 obtain⟨d,g,hg,hfin⟩:=exists_finite_inj_algHom_of_fg K (A ⧸ I)
 have hd:dim I=d:=by
  simpa[dim,Nat.card_fin] using
   natDegree_affineHilbertPolynomial_eq_card_of_finite_of_injective g hfin hg
 choose v hv using fun i : Fin d => Ideal.Quotient.mk_surjective (g («X» i))
 have he:(Ideal.Quotient.mkₐ K I).comp (aeval v)=g:=by
  ext i;rw[AlgHom.comp_apply,aeval_X];exact hv i
 have ht:=trdeg_le_of_injective _ (upm L hp v (he.symm ▸ hg))
 rw[rPr (uoa L hp)] at ht
 rw[hd]
 simpa[Cardinal.mk_fin] using ht
omit [IsAlgClosed K] in
theorem upA(v:σ→K)(I:Ideal A):
  dim (I.map (around v))=dim I:=by
 have h₁:(I.map (around v)).comap (around v)=I:=
  I.comap_map_of_bijective _ ⟨f2o v,fun f=>⟨_,amj v f⟩⟩
 have he:=natDegree_affineHilbertPolynomial_comap_of_surjective (around v)
  (fun f=>⟨_,amj v f⟩) (I.map (around v))
 rw[h₁] at he
 exact he.symm
theorem upa(I:Ideal A)(δ:A →ₐ[K] L):
  I.map (um9 δ)=(un9 L I).map (around (umM δ)):=by
 change _=(I.map (original L)).map (around (umM δ)).toRingHom
 rw[Ideal.map_map];rfl
theorem uo9(hp:I.IsPrime)(h:I≤RingHom.ker δ):
  dim I≤dim (tangent (I.map (um9 δ))):=by
 have hi:Function.Bijective (around (umM δ)):=
  ⟨f2o _,fun f=>⟨_,amj _ f⟩⟩
 have ht:(I.map (um9 δ)).IsPrime:=by
  rw[upa]
  letI:=uoa L hp
  exact Ideal.map_isPrime_of_equiv (AlgEquiv.ofBijective _ hi)
 have hh:I.map (um9 δ)≤afE 0 1:=by
  apply Ideal.map_le_iff_le_comap.mpr
  intro f hf
  rw[Ideal.mem_comap,uek,mem_pow_idealOfVars_iff']
  intro d hd
  have he:d=0:=(Finsupp.degree_eq_zero_iff d).mp (by omega)
  rw[he,unb]
  exact h hf
 apply le_trans _ (upI ht hh)
 rw[upa,upA]
 exact upl L hp
end baw.baA
end
end
/- AtlasBranched71 -/
section
noncomputable section
namespace baw.baA
open Module Finset MvPolynomial abk.Geometry Filter
open scoped Classical
variable{σ k:Type} [Field k][Finite σ]
local notation "R" => MvPolynomial σ k
local notation "M" => idealOfVars σ k
variable{I J:Ideal (MvPolynomial σ k)}{f:MvPolynomial σ k}{m n:ℕ}
variable{τ:Type} [Finite τ]
local notation "S" => MvPolynomial τ k
variable{w:σ→ℕ}
open Algebra
theorem uoZ(φ:R →ₐ[k] S)(hf:Function.Injective φ)
  (hx:∀i, ∃n:ℕ,0<n∧ ∃a∈afE (0:σ→k) 1,φ a=MvPolynomial.X i^n)
  (hp:I.IsPrime)(hm:I≤afE 0 1):
  ∃J:Ideal S,J.IsPrime∧J.comap φ=I∧J≤afE 0 1:=by
 letI:Algebra R S:=φ.toRingHom.toAlgebra
 have hi:Algebra.IsIntegral R S:=by
  constructor
  intro f
  induction f using MvPolynomial.induction_on with
  | C c=>
   have he:algebraMap R S (C c)=C c:=φ.commutes c
   rw[←he];exact isIntegral_algebraMap
  | add f g hf hg=>exact hf.add hg
  | mul_X f i h=>
   obtain⟨n,hn,a,_,ha⟩:=hx i
   apply h.mul
   apply IsIntegral.of_pow hn
   rw[←ha];exact isIntegral_algebraMap
 have h0:(⊥ : Ideal S).under R≤I:=by
  intro f h
  have he:φ f=0:=h
  rw[(map_eq_zero_iff φ hf).mp he]
  exact I.zero_mem
 obtain⟨J,_,hj,hj'⟩:=Ideal.exists_ideal_over_prime_of_isIntegral I (⊥ : Ideal S) h0
 have hO:(afE (0:σ→k) 1).IsPrime:=by
  rw[upu];exact RingHom.ker_isPrime _
 obtain⟨Q,hQ,hq,hu⟩:=Ideal.exists_ideal_over_prime_of_isIntegral
  (afE (0:σ→k) 1) J (hj'.le.trans hm)
 have he:afE (0:τ→k) 1≤Q:=by
  rw[uek,pow_one,idealOfVars]
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  obtain⟨n,hn,a,ha,hx⟩:=hx i
  apply hq.mem_of_pow_mem (n:=n)
  rw[←hx]
  exact show a∈Q.under R from hu.ge ha
 have hh:(afE (0:τ→k) 1).IsPrime:=by
  rw[upu];exact RingHom.ker_isPrime _
 have ht:=hJX hh hq.ne_top he (by rw[upt];exact Nat.zero_le _)
 exact⟨J,hj,hj',hQ.trans ht.ge⟩
theorem upJ(h:I≤J):tangent I≤tangent J:=
 fun _ hf n=>sup_le_sup_right h _ (hf n)
theorem ie7(φ:R →ₐ[k] S){J:Ideal (MvPolynomial τ k)}(hj:J.IsPrime):
  dim (J.comap φ)≤dim J:=by
 have ht:=trdeg_le_of_injective (Ideal.quotientMapₐ J φ le_rfl) Ideal.quotientMap_injective
 rw[rPr (hj.comap φ),rPr hj] at ht
 exact_mod_cast ht
theorem upF[Fintype σ](hw:∀i,0<w i)(hp:I.IsPrime)
  (hm:I≤afE 0 1):
  dim I≤dim (tangent (I.map (aNp w k))):=by
 have hi:Function.Injective (aNp w k):=by
  intro f g h
  ext d
  rw[←unJ hw f d,h,unJ hw]
 have hx:∀i, ∃n:ℕ,0<n∧ ∃a∈afE (0:σ→k) 1,aNp w k a=MvPolynomial.X i^n:=
  fun i=>⟨w i,hw i,MvPolynomial.X i,by rw[afF,aeval_X];rfl,aeval_X _ _⟩
 obtain⟨J,hj,he,hq⟩:=uoZ _ hi hx hp hm
 have h:=ie7 (aNp w k) hj
 rw[he] at h
 exact h.trans ((upI hj hq).trans
  (ptc (upJ (Ideal.map_le_iff_le_comap.mpr he.ge))))
end baw.baA
end
end
section
noncomputable section
namespace baw.baA
/- AtlasWeighted71 -/
section
open Module MvPolynomial Finset abk.Geometry
open scoped Classical
variable{σ τ K L ι:Type} [Field K][Field L][Algebra K L]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial σ L
variable{I:Ideal (MvPolynomial σ K)}{b:Basis ι K L}
variable{x:σ→K}{s:Finset ι}{a:ι→MvPolynomial σ K}
variable[Fintype σ][IsAlgClosed K]
variable{δ:MvPolynomial σ K →ₐ[K] L}
open Algebra
variable{w:σ→ℕ}{s':Finset σ}
theorem upC(hp:I.IsPrime)(δ:A →ₐ[K] L):
  (I.map (um9 δ)).IsPrime:=by
 have hi:Function.Bijective (around (umM δ)):=
  ⟨f2o _,fun f=>⟨_,amj _ f⟩⟩
 rw[upa]
 letI:=uoa L hp
 exact Ideal.map_isPrime_of_equiv (AlgEquiv.ofBijective _ hi)
theorem upB(h:I≤RingHom.ker δ):
  I.map (um9 δ)≤afE 0 1:=by
 apply Ideal.map_le_iff_le_comap.mpr
 intro f hf
 rw[Ideal.mem_comap,uek,mem_pow_idealOfVars_iff']
 intro d hd
 have he:d=0:=(Finsupp.degree_eq_zero_iff d).mp (by omega)
 rw[he,unb]
 exact h hf
theorem upV(δ:A →ₐ[K] L)(w:σ→ℕ)(I:Ideal A):
  I.map (branch δ w)=(I.map (um9 δ)).map (aNp w L):=by
 change _=(I.map (um9 δ)).map (aNp w L).toRingHom
 rw[Ideal.map_map];rfl
theorem upU(hw:∀i,0<w i)(hp:I.IsPrime)(h:I≤RingHom.ker δ):
  dim I≤dim (tangent (I.map (branch δ w))):=by
 rw[upV]
 apply le_trans _ (upF hw (upC hp δ) (upB h))
 rw[upa,upA]
 exact upl L hp
theorem a6K.rank(hw:∀i,0<w i)(h:a6K δ w s'):
  dim (RingHom.ker δ)≤ s'.card:=
 (upU hw (RingHom.ker_isPrime δ) le_rfl).trans (unq _ (h.limit hw)).1
theorem a6K.prune(hw:∀i,0<w i)(h:a6K δ w s'){i:σ}
  {f:MvPolynomial σ K}(hf:f∈RingHom.ker δ)(hi:pderiv i f∉RingHom.ker δ)
  (ht:∀j∉s',pderiv j f∈RingHom.ker δ):
  a6K δ w (s'.erase i):=by
 intro Q hq hm hz
 apply h Q hq hm
 intro j hj
 by_cases he:j=i
 · subst j
   refine uom (show δ (pderiv i f)≠0 from hi)
    (uoq (mem_univ i) (uoj hw hf hq hm) ?_)
   intro k _ hk
   by_cases hv:k∈s'
   · exact Q.mul_mem_left _ (hz k (mem_erase.mpr ⟨hk,hv⟩))
   · have he:δ (pderiv k f)=0:=ht k hv
     simp[he]
 exact hz _ (mem_erase.mpr ⟨he,hj⟩)
theorem a6K.upz(hw:∀i,0<w i)(h:a6K δ w s')
  (hd:s'.card=dim (RingHom.ker δ)){f:MvPolynomial σ K}
  (hf:f∈RingHom.ker δ)(ht:∀j∉s',pderiv j f∈RingHom.ker δ):
  ∀i,pderiv i f∈RingHom.ker δ:=by
 intro i
 by_cases hi:i∈s'
 · by_contra hn
   have hu:=(h.prune hw hf hn ht).rank hw
   rw[←hd] at hu
   exact(card_lt_card (erase_ssubset hi)).not_ge hu
 exact ht i hi
end
section
open Finset MvPolynomial abk.Geometry
open scoped Classical
variable{σ K L τ F:Type} [Field K][Field L][Algebra K L][Field F][Algebra K F]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
local notation "Germ" => MvPolynomial σ L
variable{w:σ→ℕ}{s t:ℕ}
variable{f g:MvPolynomial σ K}{x y:MvPolynomial τ F}
variable{I:Ideal (MvPolynomial σ K)}{J:Ideal (MvPolynomial τ F)}
variable{δ:MvPolynomial σ K →ₐ[K] L}{π:MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable{ρ:MvPolynomial σ K →+* MvPolynomial σ L}
/- AtlasStable71 -/
section
variable[Fintype σ]{N:Net K σ}
variable  {n b r:ℕ}
variable{c p:ℕ}{u:Finset σ}
variable{i j:σ}
def Stable(I:Ideal A)(j:σ)(f:A)(n:ℕ):=
 ∀a≤n,((pderiv j)^[a]) f∈I
omit [Fintype σ] in
theorem Stable.zero(I:Ideal A)(j:σ)(n:ℕ):Stable I j 0 n:=by
 intro a _
 have he:((pderiv j)^[a]) (0:A)=0:=by
  induction a with
  | zero=>rfl
  | succ a ih=>rw[Function.iterate_succ_apply',ih (by omega),map_zero]
 rw[he];exact I.zero_mem
omit [Fintype σ] in
theorem Stable.mem(h:Stable I j f n):f∈I:=
 h 0 (Nat.zero_le _)
omit [Fintype σ] in
theorem Stable.step(h:Stable I j f (n+1)):Stable I j (pderiv j f) n:=
 fun a ha=>(Function.iterate_succ_apply (pderiv j) a f) ▸ h (a+1) (by omega)
omit [Fintype σ] in
theorem Stable.trunc(h:Stable I j f (n+1)):Stable I j f n:=
 fun a ha=>h a (by omega)
omit [Fintype σ] in
theorem Stable.cons(hf:f∈I)(h:Stable I j (pderiv j f) n):Stable I j f (n+1):=by
 intro a ha
 cases a with
 | zero=>exact hf
 | succ a=>rw[Function.iterate_succ_apply];exact h a (by omega)
theorem bcb[IsAlgClosed K](hp:I.IsPrime)
  (hs:letI:=hp;a6K (bb3 I) N.w u)
  (hd:u.card=dim I)(hw:∀k∉u,N.w k≤c)
  (hf:f≠0)(ht:c*n<van N I f):Stable I j f n:=by
 let:=hp
 induction n generalizing f with
 | zero=>
  intro a ha
  rw[show a=0 by omega]
  exact(bcj N hp hf).mp (by omega)
 | succ n ih=>
  have hv:Stable I j f n:=ih hf (by rw[Nat.mul_succ] at ht;omega)
  have ht' (k:σ) (hk:k∉u):Stable I j (pderiv k f) n:=by
   by_cases he:pderiv k f=0
   · rw[he];exact Stable.zero _ _ _
   have hl:=rqB N hp hf he
   have hx:=hw k hk
   rw[Nat.mul_succ] at ht
   exact ih he (by omega)
  intro a ha
  by_cases hl:a≤n
  · exact hv _ hl
  have hx (k:σ) (hk:k∉u):pderiv k ((pderiv j)^[n] f)∈RingHom.ker (bb3 I):=by
   rw[bb6,((commute_pderiv k j).iterate_right n) f]
   exact ht' k hk _ le_rfl
  rw[show a=n+1 by omega,Function.iterate_succ_apply',←bb6 I]
  exact hs.upz N.bound (by rw[bb6];exact hd)
   (by rw[bb6];exact hv n le_rfl) hx j
omit [Fintype σ] in
theorem Stable.sub(hf:Stable I j f n)(hg:Stable I j g n):
  Stable I j (f-g) n:=by
 induction n generalizing f g with
 | zero=>
  intro a ha
  rw[show a=0 by omega]
  exact I.sub_mem hf.mem hg.mem
 | succ n ih=>
  apply Stable.cons (I.sub_mem hf.mem hg.mem)
  rw[map_sub];exact ih hf.step hg.step
omit [Fintype σ] in
theorem Stable.mul(hf:Stable I j f n)(g:A):Stable I j (g*f) n:=by
 induction n generalizing f g with
 | zero=>
  intro a ha
  rw[show a=0 by omega]
  exact I.mul_mem_left g hf.mem
 | succ n ih=>
  apply Stable.cons (I.mul_mem_left g hf.mem)
  rw[pderiv_mul]
  have ht:Stable I j (-(pderiv j g*f)) n:=by
   simpa using ih hf.trunc (-(pderiv j g))
  have hx:=(ih hf.step g).sub ht
  simpa[add_comm,mul_comm] using hx
end
/- AtlasPolar71 -/
section
variable{N:Net K σ}
variable  {n b r:ℕ}
variable{c p:ℕ}{u:Finset σ}
variable{i j:σ}
theorem upD(hd:degreeOf j f≤n+1):degreeOf j (pderiv j f)≤n:=by
 apply degreeOf_le_iff.mpr
 intro a ha
 have hu:=degreeOf_le_iff.mp hd _ (rqz ha)
 rw[Finsupp.add_apply,Finsupp.single_eq_same] at hu
 exact Nat.le_of_succ_le_succ hu
theorem upW(j:σ)(f:A)(a:σ →₀ ℕ):
  («X» j * pderiv j f).coeff a = f.coeff a * (a j : K) := by
 rw[coeff_X_mul']
 split
 next h=>
  have hp:=Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h)
  rw[coeff_pderiv,tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hp),←Nat.cast_add_one]
  rw[Finsupp.tsub_apply,Finsupp.single_eq_same,Nat.sub_add_cancel hp]
 next h=>
  rw[not_iff_not.mpr Finsupp.mem_support_iff,not_ne_iff] at h
  simp[h]
theorem upP(hd:degreeOf j f≤n+1):
  degreeOf j (C ((n+1:ℕ):K) * f - «X» j * pderiv j f) ≤ n := by
 apply degreeOf_le_iff.mpr
 intro a ha
 by_contra! h
 rw[mem_support_iff,coeff_sub,coeff_C_mul,upW] at ha
 have hx:f.coeff a≠0:=by intro h₁;simp[h₁] at ha
 have he:=le_antisymm (degreeOf_le_iff.mp hd a (mem_support_iff.mpr hx)) h
 exact ha (by rw[he,mul_comm,sub_self])
def Polar(I:Ideal A)(j:σ)(z:A):=
 ∀f∈I,degreeOf j f=0→z∣f
variable{z:MvPolynomial σ K}
theorem Polar.extract[CharP K p](hz:Polar I j z)(hd:degreeOf j f≤n)
  (hn:n<p)(hs:Stable I j f n):z∣f:=by
 induction n generalizing f with
 | zero=>exact hz f hs.mem (Nat.eq_zero_of_le_zero hd)
 | succ n ih=>
  have ha:=ih (upD hd) (by omega) hs.step
  have hb:=ih (upP hd) (by omega) ((hs.trunc.mul _).sub (hs.step.mul _))
  have hc:z∣C ((n+1:ℕ):K)*f:=by
   simpa using dvd_add hb (dvd_mul_of_dvd_right ha («X» j))
  have h₀:((n+1:ℕ):K)≠0:=by
   rw[Ne,CharP.cast_eq_zero_iff K p]
   exact fun h=>hn.not_ge (Nat.le_of_dvd (Nat.succ_pos _) h)
  have hu:=dvd_mul_of_dvd_right hc (C ((n+1:ℕ):K)⁻¹)
  rwa[←mul_assoc,←map_mul,inv_mul_cancel₀ h₀,map_one,one_mul] at hu
theorem syc(j:σ)(h:f∣g)(h₀:g≠0):degreeOf j f≤degreeOf j g:=by
 obtain⟨k,rfl⟩:=h
 rw[degreeOf_mul_eq (left_ne_zero_of_mul h₀) (right_ne_zero_of_mul h₀)]
 exact Nat.le_add_right _ _
theorem bb0(j i:σ)(f:A):degreeOf j (pderiv i f)≤degreeOf j f:=by
 apply degreeOf_le_iff.mpr
 intro a ha
 have hh:=degreeOf_le_iff.mp (le_refl (degreeOf j f)) _ (rqz ha)
 exact(Nat.le_add_right _ ((Finsupp.single i (1:ℕ)) j)).trans (by rw[Finsupp.add_apply] at hh;exact hh)
theorem Polar.bound[Fintype σ][CharP K p][IsAlgClosed K](hp:I.IsPrime)
  (hs:letI:=hp;a6K (bb3 I) N.w u)
  (hd:u.card=dim I)(hw:∀k∉u,N.w k≤c)(hf:Prime f)(ha:pderiv i f≠0)
  (hz:Polar I j z)(hz':degreeOf j z=0)(hu:¬ IsUnit z)
  (hv:degreeOf j f<p):van N I f≤c*max (degreeOf j f) 1:=by
 by_contra! ht
 have ht':c*degreeOf j f<van N I f:=
  (Nat.mul_le_mul_left _ (le_max_left _ _)).trans_lt ht
 have h₁:=hz.extract le_rfl hv (bcb hp hs hd hw hf.ne_zero ht')
 have h₂:=((hf.irreducible.dvd_iff.mp h₁).resolve_left hu).dvd
 have h₀:z≠0:=ne_zero_of_dvd_ne_zero hf.ne_zero h₁
 have he:=syc j h₂ h₀
 rw[hz'] at he
 have h₃:pderiv i f∈I:=bcb (j:=i) hp hs hd hw hf.ne_zero
  ((Nat.mul_le_mul_left _ (le_max_right _ _)).trans_lt ht) 1 le_rfl
 have h₄:=hz _ h₃ (Nat.eq_zero_of_le_zero ((bb0 j i f).trans he))
 exact(kfc ha).not_ge (totalDegree_le_of_dvd_of_isDomain (h₂.trans h₄) ha)
end
end
/- AtlasPrimeView71 -/
section
open Module MvPolynomial abk.Geometry
open scoped Classical
variable{K ι σ:Type} [Field K][Fintype ι]
local notation "R" => MvPolynomial ι K
local notation "S" => MvPolynomial σ K
variable{I:Ideal (MvPolynomial ι K)}{J:Ideal (MvPolynomial σ K)}
variable{f:MvPolynomial σ K}{g:MvPolynomial ι K}{v:ι→σ}
theorem upv(hp:J.IsPrime)(hf:f≠0)(h:f∈J):
  ∃p∈J,Prime p∧p∣f:=by
 induction f using UniqueFactorizationMonoid.induction_on_prime with
 | h₁=>contradiction
 | h₂ a ha=>exact False.elim (hp.ne_top (Ideal.eq_top_of_isUnit_mem _ h ha))
 | h₃ a p ha hp' ih=>
  rcases hp.mem_or_mem h with h|h
  · exact⟨p,h,hp',dvd_mul_right _ _⟩
  obtain⟨x,hx,hx',hd⟩:=ih ha h
  exact⟨x,hx,hx',dvd_mul_of_dvd_right hd p⟩
theorem upy(hv:Function.Injective v)(h:f∣rename v g)(hg:g≠0):
  ∃p:R,rename v p=f:=by
 apply exists_rename_eq_of_vars_subset_range f v hv
 intro i hi
 have hh:degreeOf i (rename v g)≠0:=by
  have h₁:=syc i h ((map_ne_zero_iff _ (rename_injective v hv)).mpr hg)
  exact(Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp hi)).trans_le h₁ |>.ne'
 obtain⟨j,_,he⟩:=mem_vars_rename v g (mem_vars_iff_degreeOf_ne_zero.mpr hh)
 exact⟨j,he⟩
theorem ani[Nonempty ι](hv:Function.Injective v)(g:R):
  (Ideal.span {rename v g}).comap (rename v:R →ₐ[K] S)=Ideal.span {g}:=by
 let φ:S →ₐ[K] R:=rename (Function.invFun v)
 have h (x:R):φ (rename v x)=x:=by
  rw[show φ=rename (Function.invFun v) from rfl,rename_rename,
   (Function.leftInverse_invFun hv).comp_eq_id,rename_id_apply]
 ext x
 rw[Ideal.mem_comap,Ideal.mem_span_singleton,Ideal.mem_span_singleton]
 exact⟨fun hh=>by simpa only[h] using map_dvd φ hh,map_dvd _⟩
theorem sjW[Infinite K][Nonempty ι](hp:J.IsPrime)(hv:Function.Injective v)
  (hd:dim (J.comap (rename v:R →ₐ[K] S))+1=Fintype.card ι):
  ∃g:R,Prime (rename v g)∧J.comap (rename v:R →ₐ[K] S)=Ideal.span {g}:=by
 let I:=J.comap (rename v:R →ₐ[K] S)
 have hh:I≠ ⊥ := by
  intro h
  change dim I+1=_ at hd
  rw[h,pwB] at hd;omega
 obtain⟨x,hx,hx'⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hh
 obtain⟨f,hf,hp',h⟩:=upv hp ((map_ne_zero_iff _ (rename_injective v hv)).mpr hx') hx
 obtain⟨g,rfl⟩:=upy hv h hx'
 have pg:=(Ideal.isPrime_span_singleton_of_prime hp').comap (rename v:R →ₐ[K] S)
 rw[ani hv] at pg
 have h₀:g≠0:=fun h=>hp'.ne_zero (by simp[h])
 have h₁:dim (Ideal.span {g})≤dim I:=by
  have ht:=(NZ.bot h₀).aFO (n:=dim I) (by rw[pwB];exact hd.ge)
  rwa[bot_sup_eq] at ht
 exact⟨g,hp',(hJX pg (hp.comap _).ne_top
  (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hf)) h₁).symm⟩
end
end baw.baA
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo
open Module baw baw.baA abk.Geometry MvPolynomial
open scoped Classical
variable{P:Ideal R}{F:R}{d:ℕ}
section
local notation "P4" => MvPolynomial (Fin 4) Ω
local notation "π" => (rename rRx : MvPolynomial (Fin 4) Ω →ₐ[Ω] R)
variable{f:MvPolynomial (Fin 4) Ω}
/- AtlasPlaneRead71 -/
section
theorem rRy:Function.Injective rRx:=Fin.succAbove_right_injective
theorem upp(hf:degreeOf 2 F=0):∃f,π f=F:=by
 apply exists_rename_eq_of_vars_subset_range _ _ rRy
 intro i hi
 exact Fin.exists_succAbove_eq (by rintro rfl;exact(mem_vars_iff_degreeOf_ne_zero.mp hi) hf)
theorem upo(f:P4):degreeOf 2 (π f)=0:=by
 by_contra h
 obtain⟨i,_,he⟩:=mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.mpr h)
 exact Fin.succAbove_ne _ _ he
theorem ups(f:P4):bbh (π f)=uow f 0:=by
 rw[bbh,wt,support_rename_of_injective rRy,Finset.sup_image]
 apply Finset.sup_congr rfl
 intro a ha
 have hh:Finsupp.mapDomain rRx a 2=0:=by
  apply Nat.eq_zero_of_le_zero
  apply degreeOf_le_iff.mp (upo f).le
  rw[support_rename_of_injective rRy]
  exact Finset.mem_image_of_mem _ ha
 change Finsupp.mapDomain rRx a (rRx 0)+Finsupp.mapDomain rRx a (rRx 1) +
  Finsupp.mapDomain rRx a 2=_
 rw[Finsupp.mapDomain_apply_of_injective rRy,Finsupp.mapDomain_apply_of_injective
  rRy,hh,add_zero]
 simp[uoE]
theorem upK(i:Fin 4)(hi:i≠0)(f:P4):
  uow f i=degreeOf (rRx i) (π f):=by
 rw[degreeOf_rename_of_injective rRy]
 apply le_antisymm
 · refine Finset.sup_le (fun a ha=> ?_)
   simpa[uoE,hi] using degreeOf_le_iff.mp (le_refl (degreeOf i f)) a ha
 · apply degreeOf_le_iff.mpr
   intro a ha
   exact(show a i=uoE i a from by simp[uoE,hi]).le.trans
    (Finset.le_sup (f:=uoE i) ha)
theorem upq(he:ggH P=Ideal.span {f})(Q:R)(hq:degreeOf 2 Q=0):
  Q∈P↔π f∣Q:=by
 obtain⟨g,rfl⟩:=upp hq
 change g∈ggH P↔_
 rw[he,←ani rRy f,Ideal.mem_comap,Ideal.mem_span_singleton]
theorem upL(i:Fin 4)(hi:i≠1):
  carry π (uoA Ω i)=j4Q Ω (MvPolynomial.X (rRx i):R):=by
 have he:a5y (dVs i)=ugX (dVs i):=by
  ext a
  simp only[a5y,ugX,Set.mem_setOf_eq]
  have hz:dVs i 1=0:=by simp[dVs,Ne.symm hi]
  constructor
  · rintro ⟨hu,hv,hs,ht⟩ k
    rw[hz] at hu
    have h0:a 0≤dVs i 0:=by omega
    fin_cases k<;>first | exact h0 | exact hv | exact hs | exact ht
  · intro h
    exact⟨add_le_add (h 0) (h 1),h 1,h 2,h 3⟩
 have hh:uoA Ω i=ugV Ω i:=by rw[uoA,uoy,he];rfl
 rw[hh,ug2,carry,Submodule.map_span,j4Q]
 simp only[Set.image_insert_eq,Set.image_singleton,AlgHom.toLinearMap_apply,map_one,rename_X]
theorem fy9(i:Fin 2)(F:R):wt (fsT slots i) F=degreeOf (rqv slots i) F:=by
 apply le_antisymm
 · exact Finset.sup_le (fun a ha=>degreeOf_le_iff.mp le_rfl a ha)
 · exact degreeOf_le_iff.mpr (fun a ha=>Finset.le_sup (f:=fsT slots i) ha)
theorem upr{d:ℕ}(F:R):
  F∈frame d 1↔bbh F≤d∧degreeOf 1 F≤1∧degreeOf 2 F=0 ∧
   degreeOf 3 F≤0∧degreeOf 4 F≤0:=by
 rw[frame,ba9]
 have ht:wt (fsP slots) F≤1↔degreeOf 1 F≤1∧degreeOf 2 F=0:=by
  constructor
  · intro hh
    have hu (a:Fin 5 →₀ ℕ) (ha:a∈F.support):a 1+2*a 2≤1:=
     (Finset.le_sup (f:=fsP slots) ha).trans hh
    exact⟨degreeOf_le_iff.mpr (fun a ha=>by have:=hu a ha;omega),
     Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr (fun a ha=>by have:=hu a ha;omega))⟩
  · rintro ⟨ha,hb⟩
    apply Finset.sup_le
    intro a hx
    change a 1+2*a 2≤1
    have hh:=degreeOf_le_iff.mp ha a hx
    have hg:=degreeOf_le_iff.mp hb.le a hx
    omega
 simp only[ht,fy9,Fin.forall_fin_two,and_assoc]
 rfl
theorem upM:carry π (uoA Ω 1)=frame 1 1:=by
 have hh (f:P4):f∈uoA Ω 1↔π f∈frame 1 1:=by
  rw[uoA,uoM,upr,ups,upK 1 Dp,upK 2 Dp,
   upK 3 Dp,upo]
  simp only[dVs,↓reduceIte,zero_add,ne_eq,Fin.reduceEq,true_and]
  rfl
 ext F
 constructor
 · rintro ⟨f,hf,rfl⟩
   exact(hh f).mp hf
 · intro hf
   obtain⟨f,rfl⟩:=upp ((upr F).mp hf).2.2.1
   exact⟨f,(hh f).mpr hf,rfl⟩
end
/- AtlasPlane71 -/
section
theorem sv5(hp:P.IsPrime)(hd:dim P=3)(hq:dim (ggH P)=3):
  ∃F d,baC P F d:=by
 obtain⟨f,hf,he⟩:=sjW hp rRy (show dim (ggH P)+1 =
  Fintype.card (Fin 4) by rw[hq,Fintype.card_fin])
 have h₀:f≠0:=fun h=>hf.ne_zero (by simp[h])
 obtain⟨d,hd',hu⟩:=rPp hp π (hd.trans hq.symm)
 have hr (l:List (Fin 4)) (hl:l.length=3) (j:Fin 4)
   (hs:∀k,steps l (uoz (uow f)) k=2*uow f j):
   mixed P (l.map (carry π ∘ uoA Ω))=(d:ℚ)*uow f j:=by
  have hg:hEW (l.map (uoA Ω)):=by
   intro A hA
   obtain⟨i,_,rfl⟩:=List.mem_map.mp hA
   exact(uoW Ω).1 i
  have ht:=hu _ hg (by rw[List.length_map,hl];exact hq.le)
  rw[List.map_map,he,uoU _ h₀ hl _ hs] at ht
  exact ht
 have ht0:(carry π ∘ uoA Ω) 0=j4Q Ω (MvPolynomial.X 0:R):=upL 0 Dp
 have ht1:(carry π ∘ uoA Ω) 1=frame 1 1:=upM
 have ht2:(carry π ∘ uoA Ω) 2=S:=(upL 2 Dp).trans rOM.symm
 have ht3:(carry π ∘ uoA Ω) 3=T:=(upL 3 Dp).trans ps9.symm
 refine⟨π f,d,hf.irreducible,upo f,upq he,hd',?_,?_,?_,?_⟩
 · have h:=hr [0,2,3] rfl 1 (uoQ _)
   simp only[List.map_cons,List.map_nil,ht0,ht2,ht3,upK 1 Dp] at h
   exact h
 · have h:=hr [1,2,3] rfl 0 (uoP _)
   simp only[List.map_cons,List.map_nil,ht1,ht2,ht3,←ups] at h
   exact h
 · have h:=hr [1,1,2] rfl 3 (uoS _)
   simp only[List.map_cons,List.map_nil,ht1,ht2,upK 3 Dp] at h
   exact h
 · have h:=hr [1,1,3] rfl 2 (uoR _)
   simp only[List.map_cons,List.map_nil,ht1,ht3,upK 2 Dp] at h
   exact h
theorem baC.polar(q:baC P F d):Polar P 2 F:=
 fun Q hQ hd=>(q.test Q hd).mp hQ
end
/- AtlasWidth71 -/
section
theorem upN(e d:G (Fin 4)):steps [0,1,3] (uoz e) d=2*e 2:=by
 simp[steps,step,uoz,uoD,dVs]
 ring
theorem upO(e d:G (Fin 4)):steps [0,1,2] (uoz e) d=2*e 3:=by
 simp[steps,step,uoz,uoD,dVs]
 ring
def gdh:=j4Q Ω (MvPolynomial.X 0:R)
theorem rTq(hp:P.IsPrime)(hd:dim P=3)(hq:dim (ggH P)=3):
  mixed P [gdh,frame 1 1,S]=mixed P [frame 1 1,frame 1 1,S] ∧
  mixed P [gdh,frame 1 1,T]=mixed P [frame 1 1,frame 1 1,T]:=by
 obtain⟨f,hf,he⟩:=sjW hp rRy (show dim (ggH P)+1 =
  Fintype.card (Fin 4) by rw[hq,Fintype.card_fin])
 have h₀:f≠0:=fun h=>hf.ne_zero (by simp[h])
 obtain⟨d,hd',hu⟩:=rPp hp π (hd.trans hq.symm)
 have hr (l:List (Fin 4)) (hl:l.length=3) (j:Fin 4)
   (hs:∀k,steps l (uoz (uow f)) k=2*uow f j):
   mixed P (l.map (carry π ∘ uoA Ω))=(d:ℚ)*uow f j:=by
  have hg:hEW (l.map (uoA Ω)):=by
   intro A hA
   obtain⟨i,_,rfl⟩:=List.mem_map.mp hA
   exact(uoW Ω).1 i
  have ht:=hu _ hg (by rw[List.length_map,hl];exact hq.le)
  rw[List.map_map,he,uoU _ h₀ hl _ hs] at ht
  exact ht
 have ht0:(carry π ∘ uoA Ω) 0=j4Q Ω (MvPolynomial.X 0:R):=upL 0 Dp
 have ht1:(carry π ∘ uoA Ω) 1=frame 1 1:=upM
 have ht2:(carry π ∘ uoA Ω) 2=S:=(upL 2 Dp).trans rOM.symm
 have ht3:(carry π ∘ uoA Ω) 3=T:=(upL 3 Dp).trans ps9.symm
 constructor
 · have ha:=hr [0,1,2] rfl 3 (upO _)
   have hb:=hr [1,1,2] rfl 3 (uoS _)
   have hx:=ha.trans hb.symm
   simp only[List.map_cons,List.map_nil,ht0,ht1,ht2] at hx
   exact hx
 · have ha:=hr [0,1,3] rfl 2 (upN _)
   have hb:=hr [1,1,3] rfl 2 (uoR _)
   have hx:=ha.trans hb.symm
   simp only[List.map_cons,List.map_nil,ht0,ht1,ht3] at hx
   exact hx
theorem gdi:amg gdh:=m6V _
theorem uo0:gdh≤frame 1 0:=by
 apply Submodule.span_le.mpr
 rintro x (rfl|hx)
 · exact(gdo 1 0).1
 · obtain rfl:x=MvPolynomial.X 0:=hx
   simpa using st0 (a:=1) (b:=0) (c:=0) (d:=1) (w:=0) Dp Dp
theorem ssb(m:ℕ):gdh^m≤frame 1 0^m:=by
 induction m with
 | zero=>simp
 | succ n ih=>
  rw[pow_succ,pow_succ]
  exact(mul_le_mul_left ih gdh).trans (mul_le_mul_right uo0 _)
set_option backward.isDefEq.respectTransparency true in
theorem uo4(r s:ℕ)(hr:r+s≤88024)(hs:s≤28896):
  gdh^r * frame 1 1^s ≤ «Y» := by
 apply Submodule.mul_le.mpr
 intro f hf g hg
 have h₀:f∈frame 1 0^r:=ssb r hf
 have h₁:=dJ7 slots (m:=r) (D:=1) (w:=0) (A:=![0,0]) h₀
 have h₂:=dJ7 slots (m:=s) (D:=1) (w:=1) (A:=![0,0]) hg
 have h₃:=tSW slots h₁ h₂
 exact hJf slots (D':=88024) (w':=28896) (A':=![0,0]) (by simpa using hr)
  (by simpa using hs) (by intro i;fin_cases i<;>simp) h₃
theorem uo3(r s:ℕ)(hr:r+s≤88024)(hs:s≤28896)
  {l:List System}(hl:hEW l)(hd:dim P≤l.length+1):
  r * mixed P (gdh::l) + s * mixed P (frame 1 1::l) ≤ mixed P («Y»::l) := by
 have hh:=hJu hl hd ((gdi.pow r).mul ((gdo 1 1).pow s))
  (gdo 88024 28896) (uo4 r s hr hs)
 rw[ptm hl hd (gdi.pow r) ((gdo 1 1).pow s),hJv hl hd gdi,
  hJv hl hd (gdo 1 1)] at hh
 exact hh
theorem uo2{l:List System}(hl:hEW l)(hd:dim P≤l.length+1):
  59128 * mixed P (gdh::l) + 28896 * mixed P (frame 1 1::l) ≤ mixed P («Y»::l) := by
 simpa only[Nat.cast_ofNat] using uo3 59128 28896 Dp Dp hl hd
end
end
/- AtlasPlaneBound71 -/
section
open ahk.Dual (θ)
variable{D D' D₀:System}
theorem sxL(hd:dim P=3)(hD:amg D)(hD':amg D')(hZ:amg D₀):
  mixed P [D,D',D₀]=mixed P [D',D,D₀]:=by
 have h:hEW [D,D',D₀]:=by
  simp only[hEW,List.mem_cons,List.not_mem_nil,or_false]
  rintro _ (rfl|rfl|rfl)<;>assumption
 exact ptn h (by simp[hd]) (List.Perm.swap _ _ _)
theorem uo1(hd:dim P=3)(hZ:amg D₀)
  (hw:mixed P [gdh,frame 1 1,D₀]=mixed P [frame 1 1,frame 1 1,D₀]):
  (2*θ-θ^2)*mixed P [frame 1 1,frame 1 1,D₀] ≤
   mixed P [«Y»,«Y»,D₀] / 88024^2 := by
 have hD : amg «Y» := gdo 88024 28896
 have hU:=gdi
 have hV:=gdo 1 1
 have ht:hEW [D₀]:=by simp[hEW,hZ]
 have hl {W:System} (h:amg W):=uo2 (ht.cons h) (P:=P) (by simp[hd])
 have hu:=hl hU
 have hv:=hl hV
 have hy:=hl hD
 rw[sxL hd hV hU hZ,hw] at hu
 rw[hw] at hv
 rw[sxL hd hU hD hZ,sxL hd hV hD hZ] at hy
 have hh:=gdM ((ht.cons hU).cons hU) (I:=P) (by simp[hd])
 unfold θ
 linarith only[hu,hv,hy,hh]
theorem baC.svg(q:baC P F d)(hd:dim P=3):
  (d:ℚ)*(θ*bbh F+(1-θ)*bbi F)≤a7k P:=by
 have ht:hEW [S,T]:=by
  have hs:amg S:=fyC ..
  have ht:amg T:=fyC ..
  simp[hEW,hs,ht]
 have hl:=uo2 ht (P:=P) (by simp[hd])
 rw[gdh,q.value,q.total] at hl
 unfold θ a7k
 linarith only[hl]
theorem baC.aRU(q:baC P F d)(hp:P.IsPrime)(hd:dim P=3)
  (hq:dim (ggH P)=3):
  (2*θ-θ^2)*((d:ℚ)*bbg F)≤hDJ P:=by
 rw[←q.first]
 exact uo1 hd (show amg S from fyC ..) (rTq hp hd hq).1
theorem baC.h5y(q:baC P F d)(hp:P.IsPrime)(hd:dim P=3)
  (hq:dim (ggH P)=3):
  (2*θ-θ^2)*((d:ℚ)*bbf F)≤ggq P:=by
 rw[←q.second]
 exact uo1 hd (show amg T from fyC ..) (rTq hp hd hq).2
end
end ahk.Geo
namespace ahk.Plane
/- IrisPlaneBivar -/
section
open Polynomial
open scoped Polynomial.Bivariate
variable{k:Type} [Field k]
abbrev Triple(k:Type) [Field k]:=MvPolynomial (Fin 3) k
def suC(k:Type)[Field k]:k[X][Y] →ₐ[k] Triple k:=
 aevalAeval (MvPolynomial.X 0) (MvPolynomial.X 1)
def sxy(k:Type)[Field k]:Triple k →ₐ[k] k[X][Y]:=
 MvPolynomial.aeval ![Polynomial.C (Polynomial.X:Polynomial k),(Polynomial.X:Polynomial (Polynomial k)),0]
theorem upG(P:k[X][Y]):sxy k (suC k P)=P:=by
 have h:(sxy k).comp (suC k)=AlgHom.id k _:=by
  apply(aevalAevalEquiv k k[X][Y]).symm.injective
  simp only[aevalAevalEquiv_symm_apply,AlgHom.comp_apply,AlgHom.id_apply,suC,
   aevalAeval_X,aevalAeval_Y,sxy,MvPolynomial.aeval_X]
  rfl
 exact DFunLike.congr_fun h P
theorem upc{F:Triple k}(hw:MvPolynomial.degreeOf 2 F=0):
  suC k (sxy k F)=F:=by
 let g:=(suC k).comp (sxy k)
 let i:=AlgHom.id k (Triple k)
 apply MvPolynomial.hom_congr_vars (f₁:=g.toRingHom) (f₂:=i.toRingHom) (p₁:=F) _ _ rfl
 · ext c:1
   exact(g.commutes c).trans (i.commutes c).symm
 intro j hj _
 change suC k (sxy k (MvPolynomial.X j))=MvPolynomial.X j
 rw[sxy,MvPolynomial.aeval_X]
 fin_cases j
 · exact aevalAeval_X (R:=k) _ _
 · exact aevalAeval_Y (R:=k) _ _
 exact(MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hj hw).elim
theorem upH{F:Triple k}(hw:MvPolynomial.degreeOf 2 F=0)
  (hp:Prime F):Prime (sxy k F):=by
 constructor
 · intro hh
   exact hp.ne_zero ((upc hw).symm.trans (by rw[hh,map_zero]))
 constructor
 · intro hh
   exact hp.not_isUnit ((upc hw) ▸ hh.map (suC k))
 intro a b hab
 have ht:=map_dvd (suC k) hab
 rw[map_mul,upc hw] at ht
 rcases hp.dvd_or_dvd ht with h|h
 · left
   have he:=map_dvd (sxy k) h
   rwa[upG] at he
 right
 have he:=map_dvd (sxy k) h
 rwa[upG] at he
def aoH(i j:ℕ):Fin 3 →₀ ℕ:=Finsupp.single 0 i+Finsupp.single 1 j
theorem upE{i j m n:ℕ}:aoH i j=aoH m n↔i=m∧j=n:=by
 constructor
 · intro he
   have h₀:=DFunLike.congr_fun he 0
   have h₁:=DFunLike.congr_fun he 1
   simp[aoH] at h₀ h₁
   exact⟨h₀,h₁⟩
 rintro ⟨rfl,rfl⟩;rfl
theorem upb(P:k[X][Y])(i j:ℕ):
  (suC k P).coeff (aoH i j)=(P.coeff j).coeff i:=by
 induction P using Polynomial.induction_on' with
 | add p q hp hq=>rw[map_add,MvPolynomial.coeff_add,coeff_add,coeff_add,hp,hq]
 | monomial n p=>
  induction p using Polynomial.induction_on' with
  | add p q hp hq=>rw[map_add,map_add,MvPolynomial.coeff_add,coeff_add,coeff_add,hp,hq]
  | monomial m a=>
   have h:suC k (monomial n (monomial m a))=MvPolynomial.monomial (aoH m n) a:=by
    rw[←C_mul_X_pow_eq_monomial,map_mul,map_pow,suC,aevalAeval_C,aevalAeval_Y,
     ←C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_X,aeval_C]
    rw[MvPolynomial.algebraMap_eq,MvPolynomial.X_pow_eq_monomial,
     MvPolynomial.X_pow_eq_monomial,MvPolynomial.C_mul_monomial,
     MvPolynomial.monomial_mul_monomial,mul_one,mul_one]
    rfl
   simp only[h,MvPolynomial.coeff_monomial,upE,coeff_monomial]
   by_cases hn:n=j
   · subst n
     simp[coeff_monomial,Finsupp.single_apply,eq_comm]
   simp[hn,Ne.symm hn]
end
/- IrisPlaneBidegree -/
section
open Polynomial baw baw.baA
open scoped Polynomial.Bivariate
variable{k:Type} [Field k]{F:Triple k}
theorem upQ(hw:MvPolynomial.degreeOf 2 F=0)(i j:ℕ):
  F.coeff (aoH i j)=((sxy k F).coeff j).coeff i:=by
 simpa only[upc hw] using upb (sxy k F) i j
theorem upR(hw:MvPolynomial.degreeOf 2 F=0)
  {a:Fin 3 →₀ ℕ}(ha:a∈F.support):a=aoH (a 0) (a 1):=by
 have he:a 2=0:=Nat.eq_zero_of_le_zero (MvPolynomial.degreeOf_le_iff.mp hw.le a ha)
 ext i;fin_cases i<;>simp[aoH,he]
theorem upT(hw:MvPolynomial.degreeOf 2 F=0):
  (sxy k F).natDegree=MvPolynomial.degreeOf 1 F:=by
 apply le_antisymm
 · apply natDegree_le_iff_coeff_eq_zero.mpr
   intro j hj
   ext i
   rw[coeff_zero,←upQ hw]
   by_contra hn
   have hh:=(MvPolynomial.degreeOf_le_iff (n:=1)).mp le_rfl _
    (MvPolynomial.mem_support_iff.mpr hn)
   simp[aoH] at hh
   exact(not_le.mpr hj) hh
 apply MvPolynomial.degreeOf_le_iff.mpr
 intro a ha
 by_contra! hn
 have he:=MvPolynomial.mem_support_iff.mp ha
 rw[upR hw ha,upQ hw,coeff_eq_zero_of_natDegree_lt hn,coeff_zero] at he
 exact he rfl
theorem upS(hw:MvPolynomial.degreeOf 2 F=0):
  total (sxy k F)=wt (fun m=>m 0+m 1+m 2) F:=by
 apply le_antisymm
 · apply ulx.mpr
   intro i j hij
   rw[←upQ hw]
   by_contra hn
   have hh:=Finset.le_sup (f:=fun m:Fin 3 →₀ ℕ=>m 0+m 1+m 2)
    (MvPolynomial.mem_support_iff.mpr hn)
   apply not_le.mpr hij
   simpa[aoH,wt] using hh
 apply Finset.sup_le
 intro a ha
 have h₂:=Nat.eq_zero_of_le_zero (MvPolynomial.degreeOf_le_iff.mp hw.le a ha)
 rw[h₂,add_zero]
 by_contra! hn
 have he:=MvPolynomial.mem_support_iff.mp ha
 rw[upR hw ha,upQ hw,ulx.mp le_rfl _ _ hn] at he
 exact he rfl
end
end ahk.Plane
namespace ahk.Geo
/- IrisGeoCartesian -/
section
open Module Submodule baw.baA ahk.Dual
open abk.Geometry (dim)
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{C:Ideal R}{P:Phase}{b:K}{G:a5j}{Γ t:Finset K}
variable{h d w:ℕ}{η τ D:ℚ}
structure hHs(C:Ideal R) (D:ℚ):Prop where
 basis:∀(E:Type) [Field E] [Algebra Ω E] [Algebra (Generic 2) E]
  [IsScalarTower Ω (Generic 2) E][Module.Finite (Generic 2) E]
  (f:R →ₐ[Ω] E),qqI C f→ ∃d w:ℕ,1≤d∧(d:ℚ)≤D ∧
   88024*(w:ℚ)≤28896*D∧span (Generic 2) (f '' (frame d w:Set R))= ⊤
theorem hHs.upn(q:hHs C D){δ:ℚ}(hδ:δ=101/100∨(δ=1∧D≤600))(hp:C.IsPrime)(hd:dim C=2)(hi:lWr C= ⊥)
  (hH:hF3 C≤3490000)(hn:hFx C<bb9)
  (hg:On G b C Γ)(pk:Packet G b t h)(ht:ujQ P h)(hΓ:Γ⊆t)
  (hL:P.L≤72936)(hu:δ*D≤3252):
  (hF6 C hd.le Γ.card).Span P (δ*D):=by
 apply qrh hp hd hi
 intro E _ _ _ _ _ f hf
 obtain⟨d,w,h₁,hD,hw,hz⟩:=q.basis E f hf
 have hδ₀:0≤δ:=by rcases hδ with rfl|⟨rfl,_⟩<;>norm_num
 have h₀:=(Nat.cast_nonneg d).trans hD
 apply qrd hd.le hL (by positivity) hu
 exact hf.afs hδ hp hd hi hz h₁ hD hw hH hn hg pk ht hΓ
theorem hHs.cfa(q:hHs C D)(hp:C.IsPrime)(hd:dim C=2)(hi:lWr C= ⊥)
  (hH:hF3 C≤3490000)(hn:hFx C<bb9)
  (hg:On G b C Γ)(pk:Packet G b t h)(ht:ujQ P h)(hΓ:Γ⊆t)
  (hL:P.L≤72936)(hu:101/100*D≤3252):
  (hF6 C hd.le Γ.card).Span P (val 101000000*D):=by
 rw[show val 101000000=101/100 by norm_num[val,Certificate.rat,unit]]
 exact q.upn (Or.inl rfl) hp hd hi hH hn hg pk ht hΓ hL hu
def uo5(η τ:ℚ):=(η+2)/(τ-val 250000)
theorem uo6(hη:η≤E₁)(hτ:val 820000<τ):
  101/100*uo5 η τ≤3252:=by
 have hp:0<τ-val 250000:=by
  norm_num[val,Certificate.rat,unit] at hτ ⊢
  linarith only[hτ]
 rw[uo5,←mul_div_assoc]
 apply(div_le_iff₀ hp).mpr
 norm_num[val,Certificate.rat,unit,E₁] at hτ hη ⊢
 linarith only[hτ,hη]
theorem hEX.hFM(s:hEX C)(q:hHs C (uo5 η τ))
  (hH:hF3 C≤3490000)(hn:hFx C<bb9)
  (hg:On G b C Γ)(pk:Packet G b t h)(ht:ujQ P h)(hΓ:Γ⊆t)
  (hL:P.L≤72936)(hη:η≤E₁)(hτ:val 820000<τ):
  (hF6 C s.size.le Γ.card).Cartesian P η τ:=
 by
  refine⟨q.cfa s.prime s.size s.dGM hH hn hg pk ht hΓ hL (uo6 hη hτ),?_⟩
  intro he
  have h₀:=q.upn (δ:=1) (Or.inr ⟨rfl,he⟩) s.prime s.size s.dGM hH hn hg pk ht hΓ hL
   (by change 1*uo5 η τ≤3252;linarith only[show uo5 η τ≤600 from he])
  simpa[uo5] using h₀
end
section
open Module Submodule baw baw.baA abk.Geometry
/- IrisPlaneProjection -/
section
open MvPolynomial (aeval)
variable{C J:Ideal R}{keep:Bool}
def mask(keep:Bool):R →ₐ[Ω] R:=
 aeval ![MvPolynomial.X 0,if keep then MvPolynomial.X 1 else 0,0,MvPolynomial.X 3,MvPolynomial.X 4]
def apx(keep:Bool)(J:Ideal R):=J.comap (mask keep)
theorem upk(k:Bool)(i:Fin 2):mask k (swV slots Ω i)=swV slots Ω i:=by
 rw[mask,swV,MvPolynomial.aeval_X]
 fin_cases i<;>rfl
theorem upf(k:Bool):mask k (MvPolynomial.X 3)=MvPolynomial.X 3:=upk k 0
theorem upg(k:Bool):mask k (MvPolynomial.X 4)=MvPolynomial.X 4:=upk k 1
theorem rQx(hi:lWr C= ⊥)(k:Bool):
  lWr (apx k C)= ⊥ := by
 have he:(mask k).comp Cut.st=Cut.st:=by
  ext i:1
  rw[AlgHom.comp_apply,MvPolynomial.aeval_X,upk]
 rw[lWr,apx]
 change (C.comap (mask k)).comap (MvPolynomial.rename (fun i=>slots (.inr i)))= ⊥
 rw[←mGP]
 change C.comap ((mask k).comp Cut.st)= ⊥
 rw[he]
 exact hFg hi
open Algebra in
theorem uo7(hp:J.IsPrime)(π:R →ₐ[Ω] R):dim (J.comap π)≤dim J:=by
 let q:=Ideal.Quotient.mkₐ Ω J
 let e:=q.comp π
 let g:=Ideal.Quotient.liftₐ (J.comap π) e (fun x hx=>Ideal.Quotient.eq_zero_iff_mem.mpr hx)
 have hi:Function.Injective g:=by
  apply(injective_iff_map_eq_zero _).mpr
  intro y hy
  obtain⟨x,rfl⟩:=Ideal.Quotient.mk_surjective y
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  change π x∈J
  exact Ideal.Quotient.eq_zero_iff_mem.mp hy
 have ht:=trdeg_le_of_injective g hi
 rw[rPr (hp.comap π),rPr hp] at ht
 exact_mod_cast ht
theorem hHn(hp:C.IsPrime)(hd:dim C=2)(hi:lWr C= ⊥)(k:Bool):
  dim (apx k C)=2:=by
 have hh:dim (apx k C)≤2:=(uo7 hp (mask k)).trans hd.le
 have hm:=hE9 slots (show(apx k C).IsPrime from hp.comap _)
  (hFg (rQx hi k))
 rw[Fintype.card_fin] at hm
 omega
theorem gdV(hs:gdy J 3)(k:Bool):gdy (apx k J) 3:=by
 intro a ha
 rw[apx,Ideal.mem_comap,map_sub,upf] at ha
 rw[show MvPolynomial.C a=algebraMap Ω R a from rfl,AlgHom.commutes] at ha
 exact hs a ha
theorem gdT(hp:J.IsPrime)(hd:dim J=1)(hs:gdy J 3)(k:Bool):
  dim (apx k J)=1:=by
 have hh:dim (apx k J)≤1:=(uo7 hp (mask k)).trans hd.le
 have h:=(show(apx k J).IsPrime from hp.comap _)
 have hm:=hE9 fza h (rSQ h (gdV hs k))
 rw[Fintype.card_fin] at hm
 omega
theorem rQw(he:geN∈J)(k:Bool):geN∈apx k J:=by
 rw[apx,Ideal.mem_comap,geN,map_sub,map_pow,upf,upg]
 exact he
end
/- IrisPlaneCarry -/
section
variable{C:Ideal R}{k:Bool}{d w:ℕ}
theorem upj(k:Bool)(m:Fin 5 →₀ ℕ)(hm:m∈box slots d w ![0,0]):
  mask k (MvPolynomial.monomial m 1)=0 ∨
   ∃a b:ℕ,a+b≤d∧b≤(if k then w else 0) ∧
   mask k (MvPolynomial.monomial m 1)=MvPolynomial.X 0^a*MvPolynomial.X 1^b:=by
 have he:MvPolynomial.monomial m (1:Ω) =
   (MvPolynomial.X 0:R)^(m 0)*MvPolynomial.X 1^(m 1)*MvPolynomial.X 2^(m 2):=by
  rw[MvPolynomial.X_pow_eq_monomial,MvPolynomial.X_pow_eq_monomial,
   MvPolynomial.X_pow_eq_monomial,MvPolynomial.monomial_mul_monomial,
   MvPolynomial.monomial_mul_monomial,one_mul,one_mul]
  exact congrArg (fun m=>MvPolynomial.monomial m (1:Ω)) (uj4 m hm)
 have hd:m 0+m 1+m 2≤d:=hm.1
 have hw:m 1+2*m 2≤w:=hm.2.1
 rw[he,mask,map_mul,map_mul,map_pow,map_pow,map_pow,
  MvPolynomial.aeval_X,MvPolynomial.aeval_X,MvPolynomial.aeval_X]
 by_cases hc:m 2=0
 · cases k
   · by_cases hb:m 1=0
     · exact .inr ⟨m 0,0,by omega,by simp,by simp[hc,hb]⟩
     exact .inl (by simp[hb])
   exact .inr ⟨m 0,m 1,by omega,by simp;omega,by simp[hc]⟩
 exact .inl (by simp[hc])
theorem t9c(k:Bool)(d w:ℕ):
  carry (mask k) (frame d w)≤frame d w:=by
 rw[carry,frame,ba8,MvPolynomial.restrictSupport_eq_span,Submodule.map_span]
 apply span_le.mpr
 rintro _ ⟨_,⟨m,hm,rfl⟩,rfl⟩
 rw[←MvPolynomial.restrictSupport_eq_span,AlgHom.toLinearMap_apply]
 rcases upj k m hm with hh|⟨a,b,hd,hw,he⟩
 · rw[hh];exact zero_mem _
 rw[he]
 have hi:b+2*0≤w:=by split at hw<;>omega
 simpa only[pow_zero,mul_one] using! st0 hd (c:=0) hi
theorem uph(k:Bool):carry (mask k) S=S:=by
 rw[rOM,carry,j4Q,Submodule.map_span]
 simp only[Set.image_insert_eq,Set.image_singleton,AlgHom.toLinearMap_apply,map_one,upf]
theorem upi(k:Bool):carry (mask k) T=T:=by
 rw[ps9,carry,j4Q,Submodule.map_span]
 simp only[Set.image_insert_eq,Set.image_singleton,AlgHom.toLinearMap_apply,map_one,upg]
theorem upx(hp:C.IsPrime)(hd:dim C=2)(hi:lWr C= ⊥)(k:Bool)
  {A B:System}(ha:amg A)(hb:amg B)
  (hle:carry (mask k) A≤A)(he:carry (mask k) B=B):
  mixed (apx k C) [A,B]≤mixed C [A,B]:=by
 have hd':=hHn hp hd hi k
 have hl:hEW [B]:=by simpa[hEW] using hb
 obtain⟨e,he',hu⟩:=rPp hp (mask k) (hd.trans hd'.symm)
 have hh:=hu [A,B] (hl.cons ha) hd'.le
 rw[List.map_cons,List.map_cons,List.map_nil,he] at hh
 have hn:=gdM (I:=apx k C) (hl.cons ha) hd'.le
 have hv:(1:ℚ)≤e:=by exact_mod_cast he'
 apply(le_mul_of_one_le_left hn hv).trans
 rw[apx,←hh]
 exact hJu hl hd.le (rOX _ ha) ha hle
theorem hHm(hp:C.IsPrime)(hd:dim C=2)(hi:lWr C= ⊥)(k:Bool):
  hFx (apx k C)≤hFx C:=
 upx hp hd hi k geD hGD (uph k).le (upi k)
theorem rQv(hp:C.IsPrime)(hd:dim C=2)(hi:lWr C= ⊥)(k:Bool):
  hF3 (apx k C)≤hF3 C:=
 div_le_div_of_nonneg_right (upx hp hd hi k hDM hGD
  (t9c k 88024 28896) (upi k)) (by norm_num)
theorem upw(hp:C.IsPrime)(hd:dim C=2)(hi:lWr C= ⊥)(k:Bool):
  hFY (apx k C)≤hFY C:=
 div_le_div_of_nonneg_right (upx hp hd hi k hDM geD
  (t9c k 88024 28896) (uph k)) (by norm_num)
end
end
end ahk.Geo
end
end
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
/- IrisPlaneSwitch -/
noncomputable section
namespace ahk.Geo
set_option backward.isDefEq.respectTransparency false
open Module Submodule baw baw.baA abk.Geometry ahk.avW ahk.Height
open bd8.dTf (dTg geX)
open MvPolynomial (aeval)
def gdD(k:Bool)(d w:ℕ):dTg:=
 (d,if k then w else 0,0,if k then w else 0)
variable{C J:Ideal R}{k:Bool}{d w:ℕ}
theorem gdE(k:Bool)(hd:w≤d):geX (gdD k d w):=by
 cases k<;>simp[gdD,geX,hd]
variable{E:Type} [Field E][Algebra Ω E][Algebra (Generic 1) E]
variable[IsScalarTower Ω (Generic 1) E]{f:R →ₐ[Ω] E}
theorem t88(f:R →ₐ[Ω] E){a b:ℕ}
  (hd:a+b≤d)(hw:b≤ if k then w else 0):
  f (MvPolynomial.X 0^a*MvPolynomial.X 1^b) ∈
   space (Generic 1) (jet f (pick (gdD k d w))) (ghP.aae.Slice (gdD k d w)):=by
 let u:Fin 3 →₀ ℕ:=Finsupp.single 0 a+Finsupp.single 1 b
 apply subset_span
 refine⟨u,?_,?_⟩
 · change u 2≤0∧u 1+u 2≤_∧u 1+2*u 2≤_∧u 0+u 1+u 2≤_
   simp[u,gdD,hd,hw]
 have hv:jet f (pick (gdD k d w)) 1^b=f (MvPolynomial.X 1)^b:=by
  by_cases hh:1≤ if k then w else 0
  · simp[jet,pick,gdD,hh]
  rw[show b=0 by omega,pow_zero,pow_zero]
 rw[value,show u 0=a by simp[u],show u 1=b by simp[u],
  show u 2=0 by simp[u],hv,pow_zero,mul_one,map_mul,map_pow,map_pow]
 rfl
theorem up0(f:R →ₐ[Ω] E)(k:Bool)(d w:ℕ):
  afd (f.comp (mask k)) d w ≤
   space (Generic 1) (jet f (pick (gdD k d w))) (ghP.aae.Slice (gdD k d w)):=by
 rw[afd,frame,ba8,MvPolynomial.restrictSupport_eq_span,ugQ]
 apply span_le.mpr
 rintro _ ⟨_,⟨m,hm,rfl⟩,rfl⟩
 rw[AlgHom.comp_apply]
 rcases upj k m hm with hh|⟨a,b,hd,hw,he⟩
 · rw[hh,map_zero];exact zero_mem _
 rw[he]
 exact t88 f hd hw
theorem upY{A:Submodule (Generic 1) E}{v:Fin 3→E}
  (hf:∀x,f x∈A)(hv:∀i, ∃a,f a=v i)
  (q:MvPolynomial (Fin 3) (Generic 1)):aeval v q∈A:=by
 have hh (p:MvPolynomial (Fin 3) (Generic 1)) (x:R):aeval v p*f x∈A:=by
  induction p using MvPolynomial.induction_on generalizing x with
  | C c=>
   rw[MvPolynomial.aeval_C,←Algebra.smul_def];exact A.smul_mem _ (hf _)
  | add p r hp hr=>
   rw[map_add,add_mul];exact A.add_mem (hp x) (hr x)
  | mul_X p i hp=>
   obtain⟨a,ha⟩:=hv i
   rw[map_mul,MvPolynomial.aeval_X,mul_assoc,←ha,←map_mul]
   exact hp _
 simpa only[map_one,mul_one] using hh q 1
variable[Module.Finite (Generic 1) E]
variable{E':Type} [Field E'][Algebra Ω E'][Algebra (Generic 1) E']
variable[IsScalarTower Ω (Generic 1) E']{g:R →ₐ[Ω] E'}
theorem Fibre.m7I(hf:Fibre J f)(hg:Fibre (apx k J) g)
  (hs:afd g d w= ⊤):
  ∀q,aeval (R:=Generic 1) (jet f (pick (gdD k d w))) q ∈
   space (Generic 1) (jet f (pick (gdD k d w))) (ghP.aae.Slice (gdD k d w)):=by
 let φ:=f.comp (mask k)
 have hh (x:R):g x=0↔φ x=0:=by
  rw[←hg.acv,apx,Ideal.mem_comap,hf.acv];rfl
 have hy (i:Fin 1):g (swV fza Ω i) =
   algebraMap (Generic 1) E' (anV Ω (Fin 1) (MvPolynomial.X i)):=by
  rw[Subsingleton.elim i (0:Fin 1)]
  exact hg.seed
 have hv (i:Fin 1) (y:E) (hy:y∈afd φ d w):φ (swV fza Ω i)*y∈afd φ d w:=by
  rw[Subsingleton.elim i (0:Fin 1)]
  change f (mask k (MvPolynomial.X 3))*y∈afd φ d w
  rw[upf,hf.seed,←Algebra.smul_def]
  exact smul_mem _ _ hy
 have hm (x:R):φ x∈afd φ d w:=
  transfer hy hh hv (A:=(frame d w:Set R)) (fun _ h=>fyF (Generic 1) φ h)
   (hs.ge mem_top)
 intro q
 apply up0 f k d w
 apply upY hm _ q
 intro i
 fin_cases i
 · exact⟨MvPolynomial.X 0,by simp[φ,mask,jet]⟩
 · by_cases ht:1≤ if k then w else 0
   · have he:k=true:=by cases k;exact(Nat.not_succ_le_zero 0 ht).elim;rfl
     subst k
     have h₁:1≤w:=ht
     exact⟨MvPolynomial.X 1,by simp[φ,mask,jet,pick,gdD,h₁]⟩
   exact⟨0,by simp[jet,pick,gdD,ht]⟩
 exact⟨0,by simp[jet,pick,gdD]⟩
end ahk.Geo
end
/- IrisPlanePayment -/
noncomputable section
namespace ahk.Geo
set_option backward.isDefEq.respectTransparency false
section
open Module Submodule baw.baA abk.Geometry ahk.Dual
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open bd8.dTf (dTg geX)
variable{C J:Ideal R}{P:Phase}{b:K}{G:a5j}{Γ t:Finset K}
variable{k:Bool}{h d w:ℕ}{D:ℚ}
section Curve
variable{E:Type} [Field E][Algebra Ω E][Algebra (Generic 1) E]
variable[IsScalarTower Ω (Generic 1) E][Module.Finite (Generic 1) E]{f:R →ₐ[Ω] E}
variable{E':Type} [Field E'][Algebra Ω E'][Algebra (Generic 1) E']
variable[IsScalarTower Ω (Generic 1) E']{g:R →ₐ[Ω] E'}
theorem Fibre.up1(hf:Fibre J f)(hd:dim J≤1)(hu:gdy J 0)
  (hz:On G b J Γ)(pk:Packet G b t h)(ht:ujQ P h)(hΓ:Γ⊆t)
  (hn:gdJ J<bb9)(hp:1≤d)(hD:(d:ℚ)≤D)(hw:88024*(w:ℚ)≤28896*D)
  (hg:Fibre (apx k J) g)(hspan:afd g d w= ⊤):
  a5d (P.L*D)*Γ.card≤D*hGH J:=by
 have h₀:=(Nat.cast_nonneg _).trans hD
 let n:=max d w
 have hx:(n:ℚ)≤D:=by
  rw[show n=max d w from rfl,Nat.cast_max]
  exact max_le hD (by linarith only[hw,h₀])
 have hs:afd g n w= ⊤ :=
  top_unique (hspan.ge.trans (qq2 (le_max_left _ _) le_rfl))
 have hw':88024*((if k then w else 0:ℕ):ℚ)≤28896*D:=by
  split
  · exact hw
  simp only[Nat.cast_zero,mul_zero];positivity
 apply le_trans _ (qq4 hd hx hw')
 have hh:geX (gdD k n w):=gdE k (le_max_right _ _)
 exact hf.atw hd hu hz pk ht hΓ hn hh (hp.trans (le_max_left _ _))
  (ht.qqZ hh.2.1 hx hw') (gdo ..) (m6l f (gdD k n w))
  (hf.m7I hg hs)
end Curve
theorem hHs.flat(q:hHs (apx k C) D)(hp:C.IsPrime)(hd:dim C=2)
  (hi:lWr C= ⊥)(hH:hF3 C≤3490000)(hn:hFx C<bb9)
  (hg:On G b C Γ)(pk:Packet G b t h)(ht:ujQ P h)(hΓ:Γ⊆t)
  (hL:P.L≤72936)(hu:101/100*D≤3252):
  (hF6 C hd.le Γ.card).Span P (val 101000000*D):=by
 have hp':(apx k C).IsPrime:=hp.comap _
 have hd':=hHn hp hd hi k
 have hi':=rQx hi k
 have hH':=(rQv hp hd hi k).trans hH
 apply qrh hp' hd' hi'
 intro E₀ _ _ _ _ _ f₀ hf₀
 obtain⟨d,w,h₁,hD,hw,hz⟩:=q.basis E₀ f₀ hf₀
 rw[show val 101000000=101/100 by norm_num[val,Certificate.rat,unit]]
 have h₀:=(Nat.cast_nonneg d).trans hD
 apply qrd hd.le hL (by positivity) hu
 apply umn hp hd hi hn hg pk ht hΓ (m7S _) _ le_rfl
 · intro J hj hdJ hl hm hs hv hn' Γ' hsub hg'
   apply gd4 hj hdJ hs
   intro E _ _ _ _ _ f hf
   have hj':(apx k J).IsPrime:=hj.comap _
   have hdJ':=gdT hj hdJ hs k
   have hs':=gdV hs k
   apply gd4 hj' hdJ' hs'
   intro F _ _ _ _ _ g hgp
   have hm':=rQw hm k
   rw[hgp.acv,geN,map_sub,map_pow,sub_eq_zero] at hm'
   have hl':apx k C≤apx k J:=Ideal.comap_mono hl
   obtain⟨d',w',he,hD',hw',hz'⟩:=hf₀.mMF (δ:=101/100) (Or.inl rfl) hp' hd' hi' hz hD hw hH' hgp hj' hdJ' hs' hl' hm'
   exact(hf.up1 hdJ.le hv hg' pk ht (hsub.trans hΓ) hn' (h₁.trans he) hD' hw' hgp hz').trans
    (le_add_of_nonneg_right (mul_nonneg (m7S _) (ggN hdJ.le)))
 have he:(1:ℚ)≤d:=by exact_mod_cast h₁
 have hv:a5d (P.L*(101/100*D))≤10/89:=min_le_left _ _
 linarith only[hv,he,hD]
end
section
/- IrisGeoPlaneBasis -/
section
open Module Submodule baw.baA abk.Geometry ahk.Dual
open MvPolynomial (aeval)
open scoped Polynomial.Bivariate
variable{C:Ideal R}{k:Bool}{D:ℚ}
variable{E:Type} [Field E][Algebra Ω E][Algebra (Generic 2) E]
variable[IsScalarTower Ω (Generic 2) E]{f:R →ₐ[Ω] E}
theorem qqI.m7E(hf:qqI (apx k C) f):
  Algebra.adjoin (Generic 2) ({f (MvPolynomial.X 0),f (MvPolynomial.X 1)}:Set E)= ⊤ := by
 have hz:f (MvPolynomial.X 2)=0:=by
  rw[←hf.acv,apx,Ideal.mem_comap,mask,MvPolynomial.aeval_X]
  exact C.zero_mem
 apply top_unique
 intro x _
 obtain⟨q,rfl⟩:=hf.full x
 have hm:aeval ![f (MvPolynomial.X 0),f (MvPolynomial.X 1),f (MvPolynomial.X 2)] q ∈
   Algebra.adjoin (Generic 2) (Set.range ![f (MvPolynomial.X 0),f (MvPolynomial.X 1),
    f (MvPolynomial.X 2)]):=by
  rw[Algebra.adjoin_range_eq_range_aeval]
  exact⟨q,rfl⟩
 refine Algebra.adjoin_le (s:=Set.range ![f (MvPolynomial.X 0),f (MvPolynomial.X 1),
  f (MvPolynomial.X 2)]) ?_ hm
 rintro _ ⟨i,rfl⟩
 fin_cases i
 · exact Algebra.subset_adjoin (by simp)
 · exact Algebra.subset_adjoin (by simp)
 · rw[hz];exact zero_mem _
theorem qqI.upX(hf:qqI (apx false C) f):
  Algebra.adjoin (Generic 2) ({f (MvPolynomial.X 0)}:Set E)= ⊤ := by
 have hz:f (MvPolynomial.X 1)=0:=by
  rw[←hf.acv,apx,Ideal.mem_comap,mask,MvPolynomial.aeval_X]
  exact C.zero_mem
 apply top_unique
 rw[←hf.m7E,hz]
 apply Algebra.adjoin_le
 rintro _ (rfl|hx)
 · exact Algebra.subset_adjoin rfl
 rw[Set.mem_singleton_iff] at hx
 rw[hx];exact zero_mem _
theorem uqp{d w:ℕ}(f:R →ₐ[Ω] E):
  Plane.support (Generic 2) (f (MvPolynomial.X 0)) (f (MvPolynomial.X 1)) d w ≤
   span (Generic 2) (f '' (frame (max 1 d) w:Set R)):=by
 apply span_le.mpr
 rintro _ ⟨i,j,hd,hw,rfl⟩
 apply subset_span
 refine⟨MvPolynomial.X 0^i*MvPolynomial.X 1^j,?_,by simp⟩
 simpa only[pow_zero,mul_one] using!
  st0 (d:=max 1 d) (w:=w) (a:=i) (b:=j) (c:=0) (by omega) (by omega)
theorem uqx(hD:1≤D)
  (h:∀(E:Type)[Field E][Algebra Ω E][Algebra (Generic 2) E]
   [IsScalarTower Ω (Generic 2) E][Module.Finite (Generic 2) E]
   (f:R →ₐ[Ω] E),qqI (apx k C) f→ ∃l w:ℕ,(l:ℚ)≤D ∧
    (w:ℚ)≤θ*D∧Plane.support (Generic 2) (f (MvPolynomial.X 0)) (f (MvPolynomial.X 1)) l w= ⊤):
  hHs (apx k C) D:=by
 constructor
 intro E _ _ _ _ _ f hf
 obtain⟨l,w,hl,hw,he⟩:=h E f hf
 refine⟨max 1 l,w,le_max_left _ _,?_,?_,top_unique (he.ge.trans (uqp f))⟩
 · rw[Nat.cast_max,Nat.cast_one]
   exact max_le hD hl
 unfold θ at hw
 linarith only[hw]
theorem rQJ(hD:1≤D)(hn:hFx (apx false C)≤D+1):
  hHs (apx false C) D:=by
 apply uqx hD
 intro E _ _ _ _ _ f hf
 have hh:finrank (Generic 2) E≤ ⌊D⌋₊+1:=by
  rw[hf.degree] at hn
  have h₂:=Nat.lt_floor_add_one D
  have h₃:(finrank (Generic 2) E:ℚ)<(⌊D⌋₊:ℚ)+2:=by linarith only[hn,h₂]
  have:finrank (Generic 2) E < ⌊D⌋₊+2:=by exact_mod_cast h₃
  omega
 have hd:0≤D:=by linarith only[hD]
 refine⟨⌊D⌋₊,0,Nat.floor_le hd,?_,Plane.ulg hf.upX hh _ _⟩
 rw[Nat.cast_zero];exact mul_nonneg θ_pos.le hd
end
/- IrisPlaneGeneric -/
section
open Module Submodule baw baw.baA abk.Geometry
open MvPolynomial (aeval degreeOf)
open Plane (suC sxy)
variable{C Z₀:Ideal R}{F:R}{d:ℕ}
def uqe(F:R):Polynomial (Polynomial (Generic 2)):=
 sxy (Generic 2) (dIt slots Ω F)
theorem up4(h:degreeOf 2 F=0):degreeOf 2 (dIt slots Ω F)=0:=by
 rw[MvPolynomial.degreeOf_eq_sup]
 change wt (fun m=>m 2) (dIt slots Ω F)=0
 rw[uoY]
 rw[MvPolynomial.degreeOf_eq_sup] at h
 exact h
theorem uqg(h:degreeOf 2 F=0):Plane.total (uqe F)=bbh F:=by
 rw[uqe,Plane.upS (up4 h),uoY]
 rfl
theorem uqh(h:degreeOf 2 F=0):(uqe F).natDegree=bbi F:=by
 rw[uqe,Plane.upT (up4 h),MvPolynomial.degreeOf_eq_sup]
 change wt (fun m=>m 1) (dIt slots Ω F)=bbi F
 rw[uoY,bbi,MvPolynomial.degreeOf_eq_sup]
 rfl
theorem aER(hp:Prime F)(hf:F∈C)(hi:lWr C= ⊥)
  (hw:degreeOf 2 F=0):Prime (uqe F):=by
 have hh:Ideal.span {F}≤C:=Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hf)
 have hs:independent slots (Ideal.span {F}):=by
  apply bot_unique
  exact(Ideal.comap_mono hh).trans (show C.comap Cut.st= ⊥ from hFg hi).le
 have hm:=(hFc slots ((Ideal.span_singleton_prime hp.ne_zero).mpr hp) hs).1
 rw[Ideal.map_span,Set.image_singleton] at hm
 have hn:=(map_ne_zero_iff _ (fyV slots Ω)).mpr hp.ne_zero
 exact Plane.upH (up4 hw) ((Ideal.span_singleton_prime hn).mp hm)
theorem t9q(hw:degreeOf 2 F=0):mask true F=F:=by
 let i:=AlgHom.id Ω R
 apply MvPolynomial.hom_congr_vars (f₁:=(mask true).toRingHom) (f₂:=i.toRingHom) (p₁:=F) _ _ rfl
 · ext c:1
   exact((mask true).commutes c).trans (i.commutes c).symm
 intro j hj _
 change mask true (MvPolynomial.X j)=MvPolynomial.X j
 rw[mask,MvPolynomial.aeval_X]
 fin_cases j
 · rfl
 · rfl
 · exact(MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hj hw).elim
 · rfl
 · rfl
variable{E:Type} [Field E][Algebra Ω E][Algebra (Generic 2) E]
variable[IsScalarTower Ω (Generic 2) E]{f:R →ₐ[Ω] E}
def uqw(f:R →ₐ[Ω] E):Plane.Triple (Generic 2) →ₐ[Generic 2] E:=
 aeval ![f (MvPolynomial.X 0),f (MvPolynomial.X 1),f (MvPolynomial.X 2)]
theorem qqI.read(hf:qqI C f)(F:R):uqw f (dIt slots Ω F)=f F:=by
 have he:((uqw f).restrictScalars Ω).comp (dIt slots Ω)=f:=by
  ext i
  rw[AlgHom.comp_apply]
  obtain⟨j,rfl⟩:=slots.surjective i
  cases j with
  | inl j=>
   change uqw f (dIt slots Ω _)=_
   rw[tTz,uqw,MvPolynomial.aeval_X]
   fin_cases j<;>rfl
  | inr j=>
   change uqw f (dIt slots Ω (swV slots Ω j))=_
   rw[tTA,AlgHom.commutes]
   exact(hf.seed j).symm
 exact DFunLike.congr_fun he F
theorem qqI.uqf(hf:qqI C f)(hF:F∈C)
  (hw:degreeOf 2 F=0):
  Polynomial.aevalAeval (f (MvPolynomial.X 0)) (f (MvPolynomial.X 1)) (uqe F)=0:=by
 have he:(uqw f).comp (suC (Generic 2)) =
   Polynomial.aevalAeval (f (MvPolynomial.X 0)) (f (MvPolynomial.X 1)):=by
  apply(Polynomial.aevalAevalEquiv (Generic 2) E).symm.injective
  simp only[Polynomial.aevalAevalEquiv_symm_apply,AlgHom.comp_apply,suC,
   Polynomial.aevalAeval_X,Polynomial.aevalAeval_Y,uqw,MvPolynomial.aeval_X]
  rfl
 rw[←he,AlgHom.comp_apply,uqe,Plane.upc (up4 hw),hf.read,←hf.acv]
 exact hF
theorem qqI.uqi(hf:qqI (apx true C) f)(hF:F∈C)
  (hw:degreeOf 2 F=0):
  Polynomial.aevalAeval (f (MvPolynomial.X 0)) (f (MvPolynomial.X 1)) (uqe F)=0:=by
 apply hf.uqf _ hw
 rwa[apx,Ideal.mem_comap,t9q hw]
end
/- IrisGeoPlaneRead -/
section
open Module Submodule baw.baA abk.Geometry ahk.Dual
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{C:Ideal R}{F:R}{P:Phase}{b:K}{G:a5j}{Γ t:Finset K}
variable{h:ℕ}{D:ℚ}
theorem rQu(hi:lWr C= ⊥)(hp:Prime F)(hF:F∈C)
  (hw:MvPolynomial.degreeOf 2 F=0)(hy:0<bbi F)
  (hr:Plane.Room θ (bbh F) (bbi F) (hFx (apx true C)) D):
  hHs (apx true C) D:=by
 have hp':=aER hp hF hi hw
 have hy':0<(uqe F).natDegree:=by rwa[uqh hw]
 have hx:(1:ℚ)≤bbh F:=by
  have h₁:1≤Plane.total (uqe F):=hy'.trans_le (Plane.ulB _)
  rw[uqg hw] at h₁
  exact_mod_cast h₁
 apply uqx (hx.trans hr.horizontal)
 intro E _ _ _ _ _ f hf
 rw[←uqg hw,←uqh hw,hf.degree] at hr
 exact hr.span hp' (hf.uqi hF hw) hy' hf.m7E
structure Panel(C:Ideal R) (P:Phase) (G:a5j) (b:K) (Γ:Finset K):Prop where
 prime:C.IsPrime
 size:dim C=2
 dGM:lWr C= ⊥
 reverse:hF3 C≤3490000
 small:hFx C<bb9
 afs:On G b C Γ
 aqR:∃t h,Packet G b t h∧ujQ P h∧Γ⊆t
 weight:P.L≤72936
 aNK:(hF6 C size.le Γ.card).Span P 3252
theorem Panel.flat(a:Panel C P G b Γ){k:Bool}(qr:hHs (apx k C) D):
  (hF6 C a.size.le Γ.card).Span P (val 101000000*D):=by
 obtain⟨t,h,pk,ht,hΓ⟩:=a.aqR
 rcases le_total (101/100*D) 3252 with hu|hu
 · exact qr.flat a.prime a.size a.dGM a.reverse a.small a.afs pk ht hΓ a.weight hu
 apply a.aNK.mono
 rwa[show val 101000000=101/100 by norm_num[val,Certificate.rat,unit]]
theorem Panel.hHo(a:Panel C P G b Γ)(hp:Prime F)(hF:F∈C)
  (hw:MvPolynomial.degreeOf 2 F=0)(hy:0<bbi F):
  (hF6 C a.size.le Γ.card).hFF P (bbh F) (bbi F)
   (hFx (apx true C)):=fun _ hr=>
 a.flat (rQu a.dGM hp hF hw hy hr)
theorem Panel.scalar(a:Panel C P G b Γ)(hD:1≤D)
  (hn:hFx (apx false C)≤D+1):
  (hF6 C a.size.le Γ.card).Span P (val 101000000*D):=
 a.flat (rQJ hD hn)
end
end
end ahk.Geo
end
namespace ahk.Dual
/- IrisDualDegree -/
section
def up6(g h:ℕ):=
 gch 216123 (gch g g)+gch 4387 (gch h h)+gch 359 (gch g h)
def up9(g r v:ℕ):=
 max (khD g) (max (khE (2*unit) r) (gch 182300000 g+khE (unit+v) (2*r)))
def Phase.uqj(P:Phase)(g:ℕ):=
 «over» (6813*gb1 (P.L₀*gbM g)) (gbM g)
def Phase.uqu(P:Phase)(g:ℕ):=
 «over» (37247*gb1 (P.L₂*g)) (ga2 g)
theorem timesUp₂(a b c:ℕ):val a*(val b*val c)≤val (gch a (gch b c)):=
 (mul_le_mul_of_nonneg_left (gbE _ _) (gcn _)).trans (gbE _ _)
theorem gbN(g:ℕ):gbL (val g)≤val (gbM g):=by
 unfold gbL gbM
 rw[val_max,gcq]
 exact max_le_max (by norm_num) (gbE _ _)
theorem gbB(g:ℕ):jetDegree (val g)≤val (khD g):=gbE _ _
theorem gbC{x:ℚ}(hx:0<x):0<jetDegree x:=
 mul_pos (val_pos Dp) hx
theorem gbO(x:ℚ):0<gbL x:=
 lt_of_lt_of_le (by norm_num:(0:ℚ)<10) (le_max_left _ _)
theorem ga3(g:ℕ):ga1 (val g)≤val (ga2 g):=by
 unfold ga1 ga2
 rw[val_max,val_add,gcq,sq]
 exact max_le_max (gbE _ _) (add_le_add (timesUp₂ _ _ _) (by norm_num))
theorem up7(g h:ℕ):
  gbl (val g) (val h)≤val (up6 g h):=by
 unfold gbl up6
 rw[val_add,val_add,sq,sq,mul_assoc]
 exact add_le_add (add_le_add (timesUp₂ _ _ _) (timesUp₂ _ _ _)) (timesUp₂ _ _ _)
theorem uqa(g v:ℕ){r:ℕ}(hr:0<r):
  ul3 (val g) (val r) (val v)≤val (up9 g r v):=by
 unfold ul3 up9
 rw[val_max,val_max,val_add]
 refine max_le_max (gbB _) (max_le_max ?_ (add_le_add (gbE _ _) ?_))
 · have h:=gbf (2*unit) hr
   rw[gcq] at h
   norm_num at h
   exact h
 · have h:=gbf (unit+v) (show 0<2*r by omega)
   rw[gcp,val_add,val_unit] at h
   norm_num at h
   exact h
theorem Phase.uqk(P:Phase)(g:ℕ):
  val (P.uqj g)≤P.gbQ (val g):=by
 unfold uqj gbQ
 apply(le_div_iff₀ (gbO _)).mpr
 apply le_trans (mul_le_mul_of_nonneg_left (gbN g) (gcn _))
 apply le_trans (gbW _ _)
 rw[gcp]
 norm_num
 apply gb2
 rw[gcp]
 exact mul_le_mul_of_nonneg_left (gbN g) (Nat.cast_nonneg _)
theorem Phase.uqv(P:Phase)(g:ℕ):
  val (P.uqu g)≤P.ul8 (val g):=by
 have hh:0<ga1 (val g):=by
  apply lt_of_lt_of_le _ (le_max_right _ _)
  have:=gcn 1330000000
  positivity
 unfold uqu ul8
 apply(le_div_iff₀ hh).mpr
 apply le_trans (mul_le_mul_of_nonneg_left (ga3 g) (gcn _))
 apply le_trans (gbW _ _)
 rw[gcp]
 norm_num
 apply gb2
 exact(gcp _ _).ge
theorem up8{g:ℕ}(h:ℕ)(hg:0<val g):
  val («over» unit (up6 g h)) ≤ 1/gbl (val g) (val h) := by
 have hh:0<gbl (val g) (val h):=by
  unfold gbl
  have h₀:=val_pos (show 0<216123 by decide)
  have h₁:=gcn 4387
  have h₂:=gcn 359
  have h₃:=gcn h
  positivity
 apply(le_div_iff₀ hh).mpr
 apply le_trans (mul_le_mul_of_nonneg_left (up7 g h) (gcn _))
 exact(gbW _ _).trans_eq val_unit
end
/- IrisSheetLinked -/
section
open Plane
inductive avX.c6V(C:avX) (P:Phase) (z:Entry):Prop where
 | scalar (hs:C.qqK P (val 101000000*(z.G/θ)) z.H)
 | plane {x y d t j:ℚ} (hp:Proper x y d t j)
   (hb:2≤y∨4≤x)(hg:gbc θ x y d t≤z.G)(hr:C.hFF P x y j)
inductive avX.Low(C:avX) (P:Phase) (z:Entry):Prop where
 | scalar (hs:C.qqK P (val 101000000*(z.G/θ)) z.H)
 | value {x d t j:ℚ} (hp:Proper x 1 d t j)
   (hx:x≤6)(hg:gbc θ x 1 d t≤z.G)
   (hr:C.Span P (val 101000000*j))
inductive avX.gaU(C:avX) (P:Phase) (z:Entry):Prop where
 | high (hs:C.c6V P z)
 | invariant {x y j t:ℚ} (hxy:y≤x) (hy:1≤y) (ht:0≤t)
   (ht':t+x≤area x y)(hG:z.G=fee θ x y+θ*t/2)
   (hj:∀r,Active z r→j*r≤z.G)(hr:C.hFF P x y j)
variable{P:Phase}{z:Entry}{C:avX}{g r v E:ℚ}
theorem avX.c6V.charge(h:C.c6V P z)(hz:0<z.G)(hg:z.G≤g):
  C.qqK P (val 101000000*jetDegree g) z.H:=by
 cases h with
 | scalar hs=>
  apply hs.mono
  apply mul_le_mul_of_nonneg_left _ (gcn _)
  apply(div_le_iff₀ θ_pos).mpr
  exact(hg.trans (rQp (hz.le.trans hg))).trans
   (mul_le_mul_of_nonneg_left slope.rP7 (gbC (hz.trans_le hg)).le)
 | plane hp hb hh hr=>
  exact(hr.proper hp hb (hh.trans hg)).charge
   (mul_pos (val_pos Dp) (gbC (hz.trans_le hg)))
theorem avX.Low.charge(h:C.Low P z)(hz:0<z.G)(hg:z.G≤g):
  C.qqK P (val 101000000*gbL g) z.H:=by
 have h₁:=rQq (hz.le.trans hg)
 cases h with
 | scalar hs=>
  apply hs.mono
  apply mul_le_mul_of_nonneg_left _ (gcn _)
  exact(div_le_div_of_nonneg_right (by linarith only[hz,hg]:z.G≤2*g) θ_pos.le).trans h₁
 | value hp hx hh hr=>
  have hj:=hp.bct slope hx (hh.trans hg)
  exact(hr.mono (mul_le_mul_of_nonneg_left (hj.trans h₁) (gcn _))).charge
   (mul_pos (val_pos Dp) (gbO _))
theorem inv_pos{g:ℚ}(hg:0<g)(r v:ℚ):0<ul3 g r v:=
 lt_of_lt_of_le (gbC hg) (le_max_left _ _)
theorem avX.gaU.charge(h:C.gaU P z)(hz:0<z.G)(hg:z.G≤g)
  (hv:0≤v)(hv':1+val 119700000*g≤v^2)(ha:Active z r):
  C.qqK P (val 101000000*ul3 g r v) z.H:=by
 cases h with
 | high hs=>
  exact(hs.charge hz hg).mono (mul_le_mul_of_nonneg_left (le_max_left _ _) (gcn _))
 | invariant hxy hy ht ht' hG hj hr=>
  exact(hr.invariant hxy hy ha.2.1 ht ht' hG (hj _ ha) hg hv hv').charge
   (mul_pos (val_pos Dp) (inv_pos (hz.trans_le hg) _ _))
variable{ι κ:Type*}{I:Finset ι}{J:Finset κ}{s:ι→avX}{l:κ→ Curve}
theorem ps7.high(h:ps7 P E z I J s l)(hf:Frame P E)
  (hc:ps8 P z)(hz:0<z.G)
  (hs:∀i∈I,val 820000<z.t→(s i).c6V P z):
  ∀g≥z.G,P.gaY z (fun _=>jetDegree g):=by
 intro g hg
 exact h.apx hf (by linarith only[hc.front,hz])
  (fun _ _=>gbC (hz.trans_le hg)) (fun i hi _ ha=>(hs i hi ha.1).charge hz hg)
theorem ps7.low(h:ps7 P E z I J s l)(hf:Frame P E)
  (hc:ps8 P z)(hz:0<z.G)
  (hs:∀i∈I,val 820000<z.t→(s i).Low P z):
  ∀g≥z.G,P.gaY z (fun _=>gbL g):=by
 intro g hg
 exact h.apx hf (by linarith only[hc.front,hz])
  (fun _ _=>gbO _) (fun i hi _ ha=>(hs i hi ha.1).charge hz hg)
theorem ps7.aaS(h:ps7 P E z I J s l)(hf:Frame P E)
  (hc:ps8 P z)(hz:0<z.G)
  (hs:∀i∈I,val 820000<z.t→(s i).gaU P z):
  P.ulF z:=by
 intro g hg v hv hv'
 exact h.apx hf (by linarith only[hc.front,hz])
  (fun r _=>inv_pos (hz.trans_le hg) r v)
  (fun i hi _ ha=>(hs i hi ha.1).charge hz hg hv hv' ha)
end
end ahk.Dual
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo
/- IrisGeoPlaneValue -/
section
open Module Submodule baw.baA abk.Geometry ahk.Dual
open MvPolynomial (degreeOf)
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{C:Ideal R}{F:R}{P:Phase}{b:K}{G:a5j}{Γ:Finset K}{g h:ℚ}
theorem up5(hw:degreeOf 2 F=0)(hy:bbi F=0):mask false F=F:=by
 let i:=AlgHom.id Ω R
 apply MvPolynomial.hom_congr_vars (f₁:=(mask false).toRingHom) (f₂:=i.toRingHom) (p₁:=F) _ _ rfl
 · ext c:1
   exact((mask false).commutes c).trans (i.commutes c).symm
 intro j hj _
 change mask false (MvPolynomial.X j)=MvPolynomial.X j
 rw[mask,MvPolynomial.aeval_X]
 fin_cases j
 · rfl
 · exact(MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hj hy).elim
 · exact(MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hj hw).elim
 · rfl
 · rfl
theorem agG{D E:Type} [Field D][Field E][Algebra D E][Module.Finite D E]
  {x:E}{f:Polynomial D}(hg:Algebra.adjoin D ({x}:Set E)= ⊤)(hn:f≠0)
  (he:Polynomial.aeval x f=0):finrank D E≤f.natDegree:=by
 have h:IntermediateField.adjoin D ({x}:Set E)= ⊤ := by
  apply top_unique
  intro z _
  have hu:Algebra.adjoin D ({x}:Set E) ≤
    (IntermediateField.adjoin D ({x}:Set E)).toSubalgebra:=
   Algebra.adjoin_le (IntermediateField.subset_adjoin D _)
  rw[hg] at hu
  exact hu (show z∈(⊤ : Subalgebra D E) from trivial)
 have hh:=Polynomial.natDegree_le_of_dvd (minpoly.dvd D x he) hn
 rwa[←IntermediateField.adjoin.finrank (IsIntegral.of_finite D x),h,
  IntermediateField.finrank_top'] at hh
theorem m6J(hp:C.IsPrime)(hd:dim C=2)(hi:lWr C= ⊥)
  (h:Prime F)(hm:F∈C)(hw:degreeOf 2 F=0)(hy:bbi F=0):
  hFx (apx false C)≤bbh F:=by
 have hn:=(aER h hm hi hw).ne_zero
 have he:=Polynomial.eq_C_of_natDegree_eq_zero ((uqh hw).trans hy)
 have hh:(uqe F).coeff 0≠0:=by
  intro hz
  apply hn
  rw[he,hz,map_zero]
 have ht:=Plane.ukv (uqg hw).le hh
 apply qrh (show(apx false C).IsPrime from hp.comap _)
  (hHn hp hd hi false) (rQx hi false)
 intro E _ _ _ _ _ f hf
 have hv:=hf.uqf (F:=F) (by rwa[apx,Ideal.mem_comap,up5 hw hy]) hw
 rw[he,Polynomial.aevalAeval_C] at hv
 rw[hf.degree]
 exact Nat.cast_le.mpr ((agG hf.upX hh hv).trans ht)
theorem Panel.umx(a:Panel C P G b Γ)(hp:Prime F)(hm:F∈C)
  (hw:degreeOf 2 F=0)(hy:bbi F=0)(hg:1≤g)(hx:θ*bbh F≤g):
  (hF6 C a.size.le Γ.card).qqK P (val 101000000*(g/θ)) h:=by
 have h₁:(bbh F:ℚ)≤g/θ:=(le_div_iff₀ θ_pos).mpr (by rwa[mul_comm])
 have h₂:1≤g/θ:=(le_div_iff₀ θ_pos).mpr (by unfold θ;linarith only[hg])
 apply avX.umx (by linarith only[hg])
 apply a.scalar h₂
 exact(m6J a.prime a.size a.dGM hp hm hw hy).trans
  (h₁.trans (le_add_of_nonneg_right zero_le_one))
end
section
open Module Submodule baw baw.baA abk.Geometry ahk.Height
/- IrisGeoSlab -/
section
open MvPolynomial (degreeOf)
local notation "u" => (MvPolynomial.X 0 : R)
local notation "v" => (MvPolynomial.X 1 : R)
local notation "w₂" => (MvPolynomial.X 2 : R)
variable{C:Ideal R}{F:R}{x y a b i j k:ℕ}
def aBV(x y a b:ℕ):System:=gdh^(x-y)*frame 1 1^y*(S^a*T^b)
theorem gdZ(x y a b:ℕ):amg (aBV x y a b):=
 ((gdi.pow _).mul ((gdo _ _).pow _)).mul ((geD.pow _).mul (hGD.pow _))
theorem upZ(m:Fin 5 →₀ ℕ):
  MvPolynomial.monomial m (1:Ω)=u^(m 0)*v^(m 1)*w₂^(m 2)*
   (MvPolynomial.X 3^(m 3)*MvPolynomial.X 4^(m 4)):=by
 simp only[MvPolynomial.X_pow_eq_monomial,MvPolynomial.monomial_mul_monomial,one_mul]
 apply congrArg (fun m=>MvPolynomial.monomial m (1:Ω))
 ext l
 fin_cases l<;>simp
theorem t9Y(h:i+j≤y):u^i*v^j∈(frame 1 1)^y:=by
 have hu:u∈frame 1 1:=by
  simpa using st0 (d:=1) (w:=1) (a:=1) (b:=0) (c:=0) Dp Dp
 have hv:v∈frame 1 1:=by
  simpa using st0 (d:=1) (w:=1) (a:=0) (b:=1) (c:=0) Dp Dp
 apply ukb (gdo 1 1).1 h
 change u^i*v^j∈(frame 1 1)^(i+j)
 rw[pow_add]
 exact mul_mem_mul (pow_mem_pow _ hu _) (pow_mem_pow _ hv _)
theorem uqq(h:i+j≤x)(hv:j≤y):u^i*v^j∈gdh^(x-y)*(frame 1 1)^y:=by
 let n:=min i (x-y)
 rw[←Nat.add_sub_of_le (show n≤ i from min_le_left _ _)]
 rw[pow_add,mul_assoc]
 exact mul_mem_mul (uko u (min_le_right i (x-y))) (t9Y (by unfold n;omega))
theorem uqB(m:Fin 5 →₀ ℕ)(h:m 0+m 1≤x)(hv:m 1≤y)
  (hw:m 2=0)(hs:m 3≤a)(ht:m 4≤b):
  MvPolynomial.monomial m (1:Ω)∈aBV x y a b:=by
 rw[upZ,hw,pow_zero,mul_one,aBV,rOM,ps9]
 exact mul_mem_mul (uqq h hv)
  (mul_mem_mul (uko _ hs) (uko _ ht))
theorem sw6(hd:bbh F≤x)(hv:bbi F≤y)(hw:degreeOf 2 F=0)
  (hs:bbf F≤a)(ht:bbg F≤b):F∈aBV x y a b:=by
 have h:MvPolynomial.restrictSupport Ω (F.support:Set (Fin 5 →₀ ℕ))≤aBV x y a b:=by
  rw[MvPolynomial.restrictSupport_eq_span]
  apply span_le.mpr
  rintro _ ⟨m,hm,rfl⟩
  have hh:m 0+m 1+m 2≤x:=(Finset.le_sup (f:=fsQ slots) hm).trans hd
  exact uqB m (by omega) (MvPolynomial.degreeOf_le_iff.mp hv _ hm)
   (Nat.eq_zero_of_le_zero (MvPolynomial.degreeOf_le_iff.mp hw.le _ hm))
   (MvPolynomial.degreeOf_le_iff.mp hs _ hm) (MvPolynomial.degreeOf_le_iff.mp ht _ hm)
 exact h ((MvPolynomial.mem_restrictSupport_iff Ω).mpr (fun _ hx=>hx))
theorem rQM{l:List System}(hl:hEW l)(hd:dim C≤l.length+1)
  (hxy:y≤x)(a b:ℕ):
  mixed C (aBV x y a b :: l) =
   ((x:ℚ)-y)*mixed C (gdh::l)+y*mixed C (frame 1 1::l) +
    (a*mixed C (S::l)+b*mixed C (T::l)):=by
 rw[aBV,ptm hl hd ((gdi.pow _).mul ((gdo _ _).pow _))
   ((geD.pow _).mul (hGD.pow _)),
  ptm hl hd (gdi.pow _) ((gdo _ _).pow _),
  ptm hl hd (geD.pow _) (hGD.pow _),hJv hl hd gdi,
  hJv hl hd (gdo _ _),hJv hl hd geD,hJv hl hd hGD,
  Nat.cast_sub hxy]
end
/- IrisGeoPair -/
section
local notation "u" => (MvPolynomial.X 0 : R)
local notation "v" => (MvPolynomial.X 1 : R)
local notation "w₂" => (MvPolynomial.X 2 : R)
variable{Z₀:Ideal R}{F:R}{x y a b i j k:ℕ}
theorem t9k(m:Fin 5 →₀ ℕ)(hm:m∈box slots x y ![0,0]):
  MvPolynomial.monomial m (1:Ω)=u^(m 0)*v^(m 1)*w₂^(m 2):=by
 have h₃:m 3=0:=Nat.eq_zero_of_le_zero (hm.2.2 0)
 have h₄:m 4=0:=Nat.eq_zero_of_le_zero (hm.2.2 1)
 simp only[upZ,h₃,h₄,pow_zero,mul_one]
theorem uqm:(frame 1 1)^2≤frame 2 2:=by
 rw[sq]
 apply Submodule.mul_le.mpr
 intro f hf g hg
 exact hJf slots (le_refl (1+1)) (le_refl (1+1)) (by intro i;fin_cases i <;>simp)
  (tSW slots hf hg)
theorem uqo:gdh*j4Q Ω w₂≤frame 2 2:=by
 apply Submodule.mul_le.mpr
 intro f hf g hg
 have hw:j4Q Ω w₂≤frame 1 2:=by
  apply span_le.mpr
  rintro _ (rfl|hh)
  · exact(gdo _ _).1
  rw[Set.mem_singleton_iff] at hh
  rw[hh]
  simpa using st0 (d:=1) (w:=2) (a:=0) (b:=0) (c:=1) Dp Dp
 exact hJf slots (le_refl (1+1)) (le_refl (0+2)) (by intro i;fin_cases i <;>simp)
  (tSW slots (uo0 hf) (hw hg))
theorem aiC:frame 2 2=(frame 1 1)^2⊔gdh*j4Q Ω w₂:=by
 apply le_antisymm _ (sup_le uqm uqo)
 rw[frame,ba8,MvPolynomial.restrictSupport_eq_span]
 apply span_le.mpr
 rintro _ ⟨m,hm,rfl⟩
 simp only[t9k m hm]
 have hd:m 0+m 1+m 2≤2:=hm.1
 have hi:m 1+2*m 2≤2:=hm.2.1
 by_cases h:m 2=0
 · rw[h,pow_zero,mul_one]
   exact Submodule.mem_sup_left (t9Y (by omega))
 rw[show m 2=1 by omega,show m 1=0 by omega,pow_zero,pow_one,mul_one]
 have hu:=uko (k:=Ω) u (show m 0≤1 by omega)
 rw[pow_one] at hu
 exact Submodule.mem_sup_right (mul_mem_mul hu (m7W _))
theorem uqD(ht:i+j+k≤x)(hv:j+2*k≤y):
  u^i*v^j*w₂^k∈gdh^(x-y)*frame y y:=by
 let n:=min i (x-y)
 rw[←Nat.add_sub_of_le (show n≤ i from min_le_left _ _),pow_add,mul_assoc (u^n) (u^(i-n)) (v^j),mul_assoc]
 exact mul_mem_mul (uko u (min_le_right i (x-y))) (st0 (d:=y) (a:=i-n) (b:=j) (c:=k) (by unfold n;omega) hv)
theorem up3(h:y≤x):frame x y=gdh^(x-y)*frame y y:=by
 apply le_antisymm
 · rw[frame,ba8,MvPolynomial.restrictSupport_eq_span]
   apply span_le.mpr
   rintro _ ⟨m,hm,rfl⟩
   simp only[t9k m hm]
   exact uqD hm.1 hm.2.1
 apply Submodule.mul_le.mpr
 intro f hf g hg
 have hh:=tSW slots (dJ7 slots (ssb _ hf)) hg
 exact hJf slots (by omega) (by omega) (by intro i;fin_cases i <;>simp) hh
theorem uqn(n:ℕ):(frame 2 2)^n=frame (n*2) (n*2):=by
 have he:(fun i=>n*(![0,0]:Fin 2→ℕ) i)= ![0,0]:=by
  funext i
  fin_cases i<;>simp
 unfold frame
 change (ba8 slots Ω 2 (2*1) ![0,0])^n=_
 rw[hJg slots (m:=1) Dp,he]
theorem rTk(n k:ℕ)(h:n*2≤k):
  frame k (n*2)=gdh^(k-n*2)*(frame 2 2)^n:=by
 rw[uqn,up3 h]
theorem uqd{l:List System}(hl:hEW l)(hd:dim Z₀≤l.length+1)
  (n k:ℕ)(h:n*2≤k):
  mixed Z₀ (frame k (n*2)::l) =
   (↑(k-n*2):ℚ)*mixed Z₀ (gdh::l)+(n:ℚ)*mixed Z₀ (frame 2 2::l):=by
 rw[rTk n k h,ptm hl hd (gdi.pow _) ((gdo _ _).pow _),
  hJv hl hd gdi,hJv hl hd (gdo _ _)]
theorem uqc{l:List System}(hl:hEW l)(hd:dim Z₀≤l.length+1):
  mixed Z₀ («Y»::l) =
   59128*mixed Z₀ (gdh::l)+14448*mixed Z₀ (frame 2 2::l):=by
 simpa only[show 88024-14448*2=59128 by decide,Nat.cast_ofNat] using!
  uqd hl hd 14448 88024 Dp
theorem geM{l:List System}(hl:hEW l)(hd:dim Z₀≤l.length+1):
  2*mixed Z₀ (frame 1 1::l)≤mixed Z₀ (frame 2 2::l):=by
 have hh:=hJu hl hd ((gdo _ _).pow _) (gdo _ _) uqm
 rw[hJv hl hd (gdo _ _),Nat.cast_ofNat] at hh
 exact hh
end
/- IrisGeoSeeds -/
section
variable{Z₀ C:Ideal R}{A:System}{F:R}
theorem swZ:hEW [S,T]:=
 (show hEW [T] by simpa[hEW] using hGD).cons geD
theorem uql(hp:Z₀.IsPrime)(hd:dim Z₀=3)(hi:lWr Z₀= ⊥)
  (hA:amg A):mixed Z₀ [A,S,T] =
   mixed (Z₀.map (dIt slots Ω)) [fyZ (Generic 2) (dIt slots Ω) A]:=by
 rw[ptn (swZ.cons hA) hd.le (show [A,S,T].Perm [S,T,A] from
  (List.Perm.swap S A [T]).trans ((List.Perm.swap T A []).cons S)),
  hFi hp hi (l:=[A]) (by simpa[hEW] using hA) (by simp[hd])]
 rfl
theorem uqy(hp:Z₀.IsPrime)(hd:dim Z₀=3)(hi:lWr Z₀= ⊥)
  (i:Fin 2):mixed Z₀ [j4Q Ω (swV slots Ω i),S,T]=0:=by
 let:Infinite (Generic 2):=Infinite.of_injective _ (algebraMap Ω (Generic 2)).injective
 have hJ:=hE9 slots hp (hFg hi)
 rw[Fintype.card_fin,hd] at hJ
 have he:=hJv (l:=[]) (by simp[hEW])
  (show dim (Z₀.map (dIt slots Ω))≤1 by omega)
  (ptD (Fin 3) (Generic 2)) 0
 rw[pow_zero,Nat.cast_zero,zero_mul] at he
 rw[uql hp hd hi (m6V _)]
 have hh:fyZ (Generic 2) (dIt slots Ω) (j4Q Ω (swV slots Ω i))=1:=by
  rw[j4Q,ugQ,Set.image_insert_eq,Set.image_singleton,map_one,tTA]
  apply le_antisymm (span_le.mpr ?_) (Submodule.one_le.mpr (subset_span (by simp)))
  rintro _ (rfl|hx)
  · exact Submodule.mem_one.mpr ⟨1,map_one _⟩
  rw[Set.mem_singleton_iff] at hx
  exact Submodule.mem_one.mpr ⟨_,hx.symm⟩
 rw[hh]
 exact he
theorem srA(hp:Z₀.IsPrime)(hd:dim Z₀=3)(hi:lWr Z₀= ⊥):
  mixed Z₀ [S,S,T]=0:=by
 conv_lhs=>arg 2;lhs;rw[rOM]
 exact uqy hp hd hi 0
theorem rTw(hp:Z₀.IsPrime)(hd:dim Z₀=3)(hi:lWr Z₀= ⊥):
  mixed Z₀ [T,S,T]=0:=by
 conv_lhs=>arg 2;lhs;rw[ps9]
 exact uqy hp hd hi 1
theorem m7F{n:ℕ}(hp:Z₀.IsPrime)(hd:dim Z₀=n+1)(hn:F∉Z₀)
  (hc:C.IsPrime)(hs:dim C=n)(hle:Z₀≤C)(hm:F∈C)
  {l:List System}(hl:hEW l)(hj:l.length=n)
  (hA:amg A)(hF:F∈A):mixed C l≤mixed Z₀ (A::l):=by
 obtain⟨L,hL⟩:=gds hp hn hd
 apply le_trans _ (hL.ptj l A hl hj hA hF)
 exact qq3 (f:=fun J=>mixed J l) (hL.full C hc hle hm hs)
  (fun J hJ=>gdM hl ((hL.has J hJ).2.2.2.le.trans hj.ge))
end
/- IrisGeoPolar -/
section
local notation "u" => (MvPolynomial.X 0 : R)
local notation "v" => (MvPolynomial.X 1 : R)
local notation "w₂" => (MvPolynomial.X 2 : R)
variable{Z₀:Ideal R}{F Q N D:R}{x y a b i j k:ℕ}
structure rP6(Q N D:R) (x y a b:ℕ):Prop where
 xy:y≤x
 vertical:0<y
 law:Q=N+w₂*D
 top:N∈aBV x (min x (y+1)) a b
 aLs:D∈aBV (x-1) (y-1) a b
theorem uqA(hxy:y≤x)(hy:0<y)(a b:ℕ):
  aBV (x-1) (y-1) a b*(frame 1 1)^2=aBV (x+1) (y+1) a b:=by
 unfold aBV
 rw[show x-1-(y-1)=x+1-(y+1) by omega,mul_right_comm,mul_assoc (gdh^_),
  ←pow_add,show y-1+2=y+1 by omega]
theorem uqC(hxy:y≤x)(a b:ℕ):
  gdh*aBV x (min x (y+1)) a b≤aBV (x+1) (y+1) a b:=by
 unfold aBV
 rcases hxy.eq_or_lt with h|h
 · subst x
   simp only[min_eq_left (Nat.le_succ y),Nat.sub_self,pow_zero,one_mul]
   rw[←mul_assoc,pow_succ']
   have hi:gdh≤frame 1 1:=uo0.trans
    (hJf slots le_rfl Dp (fun _=>le_rfl))
   exact mul_le_mul_left (mul_le_mul_left hi _) _
 rw[min_eq_right h,←mul_assoc,←mul_assoc gdh,←pow_succ',
  show x-(y+1)+1=x+1-(y+1) by omega]
theorem rP6.abE(h:rP6 Q N D x y a b){f:R}(hf:f∈gdh):
  f*N∈aBV (x-1) (y-1) a b*(frame 1 1)^2:=by
 rw[uqA h.xy h.vertical]
 exact uqC h.xy a b (mul_mem_mul hf h.top)
theorem rP6.cover(h:rP6 Q N D x y a b):
  gdh*j4Q Ω Q≤aBV (x-1) (y-1) a b*frame 2 2:=by
 let A:=aBV (x-1) (y-1) a b
 apply Submodule.mul_le.mpr
 intro f hf
 suffices hh:j4Q Ω Q≤(A*frame 2 2).comap (LinearMap.mulLeft Ω f) from
  fun _ hg=>hh hg
 apply span_le.mpr
 rintro _ (rfl|hh)
 · change f*1∈A*frame 2 2
   have hi:gdh≤frame 2 2:=uo0.trans
    (hJf slots Dp Dp (fun _=>le_rfl))
   simpa only[mul_one,one_mul] using mul_mem_mul (gdZ (x-1) (y-1) a b).1 (hi hf)
 rw[Set.mem_singleton_iff] at hh
 rw[hh]
 change f*Q∈A*frame 2 2
 rw[h.law,mul_add,mul_comm w₂,mul_left_comm]
 exact add_mem (mul_le_mul_right uqm A (h.abE hf))
  (mul_mem_mul h.aLs (uqo (mul_mem_mul hf (m7W _))))
theorem rP6.bfK(h:rP6 Q N D x y a b){l:List System}
  (hl:hEW l)(hd:dim Z₀≤l.length+1):
  mixed Z₀ (j4Q Ω Q::l)≤mixed Z₀ (frame 2 2::l) +
   ((x:ℚ)-y-1)*mixed Z₀ (gdh::l)+(y-1:ℚ)*mixed Z₀ (frame 1 1::l) +
   (a*mixed Z₀ (S::l)+b*mixed Z₀ (T::l)):=by
 have hh:=hJu hl hd (gdi.mul (m6V _))
  ((gdZ _ _ _ _).mul (gdo _ _)) h.cover
 have h₁:=h.vertical
 have h₂:=h.xy
 rw[ptm hl hd gdi (m6V _),
  ptm hl hd (gdZ _ _ _ _) (gdo _ _),
  rQM hl hd (by omega),Nat.cast_sub (by omega:1≤y),
  Nat.cast_sub (by omega:1≤x),Nat.cast_one] at hh
 linarith only[hh]
end
end
section
open Module Submodule baw baw.baA abk.Geometry ahk.Height ahk.Dual
/- IrisGeoExcess -/
section
variable{Z₀ C:Ideal R}{F Q N D:R}{d a b:ℕ}
def uqb(Z₀:Ideal R):ℚ:=
 mixed Z₀ [frame 2 2,S,T]-2*mixed Z₀ [frame 1 1,S,T]
theorem rQo(hd:dim Z₀=3):0≤uqb Z₀:=
 sub_nonneg.mpr (geM swZ hd.le)
theorem baC.xy(q:baC Z₀ F d):bbi F≤bbh F:=by
 rw[←uqh q.free,←uqg q.free]
 exact Plane.ulB _
theorem baC.rQj(q:baC Z₀ F d)(hd:dim Z₀=3):
  a7k Z₀=Plane.gbc θ (bbh F) (bbi F) d (uqb Z₀):=by
 rw[a7k,uqc swZ hd.le,gdh,q.value,uqb,q.total]
 unfold Plane.gbc Plane.fee θ
 ring
theorem baC.hJt(q:baC Z₀ F d)(hd:dim Z₀=3):
  Plane.fee θ (bbh F) (bbi F)≤a7k Z₀:=by
 have hf:=Dual.slope.gdq (x:=(bbh F:ℚ)) (y:=bbi F) (by exact_mod_cast q.xy)
 have hd':(1:ℚ)≤d:=by exact_mod_cast q.pos
 apply le_trans _ (q.svg hd)
 exact le_mul_of_one_le_left ((Nat.cast_nonneg _).trans hf) hd'
theorem baC.one_le(q:baC Z₀ F d)(hd:dim Z₀=3)(hy:0<bbi F):
  1≤a7k Z₀:=by
 exact(show(1:ℚ)≤bbi F by exact_mod_cast hy).trans
  ((Dual.slope.gdq (by exact_mod_cast q.xy)).trans (q.hJt hd))
theorem baC.uqs(q:baC Z₀ F d)(hp:Z₀.IsPrime)
  (hd:dim Z₀=3)(hi:lWr Z₀= ⊥)
  (u:rP6 Q N D (bbh F) (bbi F) a b):
  mixed Z₀ [j4Q Ω Q,S,T] ≤
   d*(Plane.area (bbh F) (bbi F)+bbh F-bbi F)+uqb Z₀:=by
 have hh:=u.bfK swZ hd.le
 rw[gdh,q.value,q.total,srA hp hd hi,rTw hp hd hi] at hh
 rw[uqb,q.total]
 unfold Plane.area
 linarith only[hh]
theorem baC.proper(q:baC Z₀ F d)(hp:Z₀.IsPrime)
  (hd:dim Z₀=3)(hi:lWr Z₀= ⊥)
  (u:rP6 Q N D (bbh F) (bbi F) a b)(hn:Q∉Z₀)
  (hc:C.IsPrime)(hs:dim C=2)(hle:Z₀≤C)(hm:Q∈C)
  {j:ℚ}(hj:j≤hFx C):
  Plane.Proper (bbh F) (bbi F) d (uqb Z₀) j:=by
 refine⟨by exact_mod_cast q.xy,by exact_mod_cast u.vertical,by exact_mod_cast q.pos,
  rQo hd,?_⟩
 exact hj.trans ((m7F hp hd hn hc hs hle hm swZ rfl
  (m6V _) (m7W _)).trans (q.uqs hp hd hi u))
end
/- IrisGeoPolarBox -/
section
local notation "w₂" => (MvPolynomial.X 2 : R)
variable{J Z₀:Ideal R}{F N Q D:R}{d x y x' y' a b:ℕ}{g:ℚ}
def budget(x y a b:ℕ):=frame x y*(S^a*T^b)
theorem srg(x y a b:ℕ):amg (budget x y a b):=
 (gdo x y).mul ((geD.pow a).mul (hGD.pow b))
theorem up2(hx:x+x'≤d)(hy:y+y'≤a):frame x y*frame x' y'≤frame d a:=by
 apply Submodule.mul_le.mpr
 intro p hp q hq
 exact hJf slots hx hy (by intro i;fin_cases i <;>simp) (tSW slots hp hq)
theorem uqz(hx:y≤x)(hy:y≤y')(a b:ℕ):
  aBV x y a b≤budget x y' a b:=by
 apply mul_le_mul_left
 apply Submodule.mul_le.mpr
 intro p hp q hq
 have hr:=tSW slots (dJ7 slots (ssb _ hp)) (dJ7 slots hq)
 exact hJf slots (by omega) (by omega) (by intro i;fin_cases i <;>simp) hr
theorem rP6.budget(h:rP6 Q N D x y a b):Q∈Geo.budget x (y+1) a b:=by
 rw[h.law]
 apply add_mem (uqz (min_le_left ..) (min_le_right ..) a b h.top)
 have hv:=h.vertical
 have hu:=h.xy
 have hw:w₂∈frame 1 2:=by
  simpa using st0 (d:=1) (w:=2) (a:=0) (b:=0) (c:=1) Dp Dp
 have hl:frame 1 2*Geo.budget (x-1) (y-1) a b≤Geo.budget x (y+1) a b:=by
  rw[Geo.budget,Geo.budget,←mul_assoc]
  exact mul_le_mul_left (up2 (by omega) (by omega)) _
 exact hl (mul_mem_mul hw (uqz (by omega:y-1≤x-1) le_rfl a b h.aLs))
theorem srf{l:List System}(hl:hEW l)(hd:dim J≤l.length+1)
  (hx:θ*(x:ℚ)≤g)(hy:(y:ℚ)≤g)(a b:ℕ):
  mixed J (budget x y a b::l) ≤ g/θ*(mixed J («Y»::l)/88024) +
   (a*mixed J (S::l)+b*mixed J (T::l)):=by
 rw[budget,ptm hl hd (gdo _ _) ((geD.pow _).mul (hGD.pow _)),
  ptm hl hd (geD.pow _) (hGD.pow _),hJv hl hd geD,hJv hl hd hGD]
 exact add_le_add (uj8 hl hd ((le_div_iff₀ θ_pos).mpr (by rwa[mul_comm]))
  (by unfold θ;linarith only[hy])) le_rfl
theorem baC.uqr(q:baC Z₀ F d)(hd:dim Z₀=3)(hg:a7k Z₀≤g)
  {l:List System}(hl:hEW l)(hj:dim J≤l.length+1)(a b:ℕ):
  mixed J (budget (bbh F) (bbi F+1) a b::l) ≤
   (g+1)/θ*(mixed J («Y»::l)/88024) + (a*mixed J (S::l) + b*mixed J (T::l)) := by
 have hf:=(q.hJt hd).trans hg
 have hy:=(Dual.slope.gdq (by exact_mod_cast q.xy)).trans hf
 unfold Plane.fee at hf
 apply srf hl hj _ _ a b
 · linarith only[hf,mul_nonneg (sub_nonneg.mpr Dual.slope.lt.le) (Nat.cast_nonneg (α:=ℚ) (bbi F))]
 rw[Nat.cast_add,Nat.cast_one]
 exact add_le_add hy le_rfl
end
end
end ahk.Geo
/- IrisHeightDivide -/
section
namespace ahk.Height
open Module Submodule baw.baA abk.Geometry
variable{K L E M:Type} [Field K][CommRing L][Algebra K L]
variable{I:Ideal L}{A B U V:Submodule K L}{d e:L}
def Clear(I:Ideal L)(d:L)(A B:Submodule K L):=
 ∀x∈A, ∃y∈B,d*x-y∈I
theorem Clear.ident(I:Ideal L)(A:Submodule K L):Clear I 1 A A:=
 fun x hx=>⟨x,hx,by simp⟩
theorem Clear.mul(h:Clear I d A B)(h':Clear I e U V):
  Clear I (d*e) (A*U) (B*V):=by
 intro x hx
 refine Submodule.mul_induction_on hx ?_ ?_
 · intro a ha b hb
   obtain⟨c,hc,he⟩:=h a ha
   obtain⟨f,hf,he'⟩:=h' b hb
   refine⟨c*f,mul_mem_mul hc hf,?_⟩
   rw[show d*e*(a*b)-c*f=e*b*(d*a-c)+c*(e*b-f) by ring]
   exact I.add_mem (I.mul_mem_left _ he) (I.mul_mem_left _ he')
 · intro a b ha hb
   obtain⟨c,hc,he⟩:=ha
   obtain⟨f,hf,he'⟩:=hb
   exact⟨c+f,add_mem hc hf,by rw[mul_add,add_sub_add_comm];exact I.add_mem he he'⟩
theorem Clear.pow(h:Clear I d A B)(n:ℕ):Clear I (d^n) (A^n) (B^n):=by
 induction n with
 | zero=>simpa only[pow_zero] using Clear.ident I (1:Submodule K L)
 | succ n ih=>rw[pow_succ,pow_succ,pow_succ];exact ih.mul h
theorem Clear.bound(h:Clear I d A B)(hp:I.IsPrime)(hn:d∉I)(hb:amg B):
  col I A≤col I B:=by
 let q:=Ideal.Quotient.mkₐ K I
 have hz:q d≠0:=fun hh=>hn (Ideal.Quotient.eq_zero_iff_mem.mp hh)
 let f:=LinearMap.mulLeft K (q d)
 have hi:Function.Injective f:=fun a b hab=>mul_left_cancel₀ hz hab
 have hl:(A.map q.toLinearMap).map f≤B.map q.toLinearMap:=by
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  obtain⟨y,hy,he⟩:=h x hx
  have hr:q (d*x-y)=0:=Ideal.Quotient.eq_zero_iff_mem.mpr he
  rw[map_sub,map_mul,sub_eq_zero] at hr
  exact⟨y,hy,hr.symm⟩
 let:=hb.2
 have hh:=(Submodule.equivMapOfInjective _ hi (A.map q.toLinearMap)).finrank_eq
 exact Int.ofNat_le.mpr (hh.le.trans (Submodule.finrank_mono hl))
variable[Field E][CommRing M][Algebra K E][Algebra K M][Algebra E M][IsScalarTower K E M]
theorem Clear.lift(h:Clear I d A B)(f:L →ₐ[K] M):
  Clear (I.map f) (f d) (fyZ E f A) (fyZ E f B):=by
 intro z hz
 unfold fyZ at hz
 induction hz using Submodule.span_induction with
 | mem a ha=>
  obtain⟨x,hx,rfl⟩:=ha
  obtain⟨y,hy,he⟩:=h x hx
  refine⟨_,fyF E f hy,?_⟩
  rw[AlgHom.toLinearMap_apply,←map_mul,←map_sub]
  exact Ideal.mem_map_of_mem _ he
 | zero=>exact⟨0,zero_mem _,by simp⟩
 | add a b _ _ ha hb=>
  obtain⟨c,hc,he⟩:=ha
  obtain⟨v,hv,he'⟩:=hb
  exact⟨c+v,add_mem hc hv,by rw[mul_add,add_sub_add_comm];exact add_mem he he'⟩
 | smul a b _ hb=>
  obtain⟨c,hc,he⟩:=hb
  refine⟨a•c,smul_mem _ _ hc,?_⟩
  rw[mul_smul_comm,←smul_sub]
  rw[Algebra.smul_def];exact(I.map f).mul_mem_left _ he
variable{σ:Type} [Finite σ][Infinite K]{J:Ideal (MvPolynomial σ K)}
variable{g:MvPolynomial σ K}{A' B':Submodule K (MvPolynomial σ K)}
theorem Clear.degree(h:Clear J g A' B')(hp:J.IsPrime)(hd:dim J≤1)
  (hn:g∉J)(ha:amg A')(hb:amg B'):mixed J [A']≤mixed J [B']:=by
 apply degree_le ha hb hd hd
 intro i j
 have he:=(Clear.ident J ((standard σ K)^i)).mul (h.pow j)
 rw[one_mul] at he
 exact he.bound hp (by simpa using mt (hp.mem_of_pow_mem (n:=j)) hn)
  (((ptD _ _).pow _).mul (hb.pow _))
end ahk.Height
end
/- IrisGeoGraphRate -/
section
namespace ahk.Geo
open Module Submodule baw baw.baA abk.Geometry ahk.Height ahk.Dual
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{J Z₀ C:Ideal R}{F N Q D:R}{d a b:ℕ}{g:ℚ}
theorem sqU:fyZ (Generic 1) (dIt fAI Ω) T=1:=by
 rw[ps9,j4Q,ugQ,Set.image_insert_eq,Set.image_singleton,map_one]
 change span (Generic 1) {1,dIt fAI Ω (swV fAI Ω 0)}=_
 rw[tTA]
 apply le_antisymm (span_le.mpr ?_) (Submodule.one_le.mpr (subset_span (by simp)))
 rintro _ (rfl|hx)
 · exact Submodule.mem_one.mpr ⟨1,map_one _⟩
 rw[Set.mem_singleton_iff] at hx
 exact Submodule.mem_one.mpr ⟨_,hx.symm⟩
theorem rYY(hp:C.IsPrime)(hd:dim C=2)(ht:gdy C 4):
  mixed C [T,T]=0:=by
 let:Infinite (Generic 1):=Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
 have hm:=hE9 fAI hp (rY1 hp ht)
 rw[hd,Fintype.card_fin] at hm
 have he:=hJv (l:=[]) (by simp[hEW])
  (show dim (C.map (dIt fAI Ω))≤1 by omega) (ptD (Fin 4) (Generic 1)) 0
 rw[pow_zero,Nat.cast_zero,zero_mul] at he
 rw[sro hp ht (l:=[T]) (by simpa[hEW] using hGD) (by simp[hd]),
  List.map_cons,List.map_nil,sqU]
 exact he
theorem lDA(h:MvPolynomial.X 3^d-MvPolynomial.X 4∈J):
  Clear J 1 T (S^d):=by
 have hi:T≤S^d⊔J.restrictScalars Ω:=by
  rw[ps9]
  apply span_le.mpr
  rintro _ (rfl|hx)
  · exact Submodule.mem_sup_left (geD.pow d).1
  rw[Set.mem_singleton_iff] at hx
  rw[hx]
  apply Submodule.mem_sup.mpr
  refine⟨MvPolynomial.X 3^d,?_,_,J.neg_mem h,by ring⟩
  rw[rOM];exact uko _ le_rfl
 intro x hx
 obtain⟨v,hv,w,hw,he⟩:=Submodule.mem_sup.mp (hi hx)
 exact⟨v,hv,by rw[one_mul,←he,add_sub_cancel_left];exact hw⟩
theorem uqt(hp:J.IsPrime)(hd:dim J=1)(hs:gdy J 3)
  (he:MvPolynomial.X 3^d-MvPolynomial.X 4∈J)(h₀:0<d):
  hGL J=d*gdJ J∧gdy J 4:=by
 apply gd4 hp hd hs
 intro E _ _ _ _ _ f hf
 have hh:=(lDA he).degree hp hd.le (fun h=>hp.ne_top ((Ideal.eq_top_iff_one J).mpr h)) hGD (geD.pow _)
 rw[hJv (l:=[]) (by simp[hEW]) hd.le geD] at hh
 rw[hf.acv,map_sub,map_pow,sub_eq_zero] at he
 refine⟨hh.antisymm ?_,hf.ukc hs h₀ he⟩
 rw[rOM,ps9]
 exact uka hd.le hf.acv h₀ he
theorem sug(hp:J.IsPrime)(hd:dim J=1)(hs:gdy J 3)
  (he:geN∈J):
  hGL J=aae.p*gdJ J∧gdy J 4:=by
 rw[←rQs]
 exact uqt hp hd hs he (show 0<bb9 by decide)
theorem baC.rP8(q:baC Z₀ F d)(hd:dim Z₀=3)(hg:a7k Z₀≤g)
  (u:rP6 Q N D (bbh F) (bbi F) a b)
  (hc:C.IsPrime)(hs:dim C=2)(hn:Q∉C)
  (hp:J.IsPrime)(hj:dim J=1)(hl:C≤J)(h₃:gdy J 3)
  (he:geN∈J)(hm:Q∈J):
  aae.p*gdJ J≤(g+1)*hF3 C/θ+a*hFx C:=by
 have ht:hEW [T]:=by simpa[hEW] using hGD
 have hh:=(m7F hc hs hn hp hj hl hm ht rfl (srg ..) u.budget).trans
  (q.uqr hd hg ht hs.le _ _)
 obtain⟨hR,hv⟩:=sug hp hj h₃ he
 rw[rYY hc hs (fun c h=>hv c (hl h)),mul_zero,add_zero] at hh
 rw[←hR]
 unfold hGL hF3 hFx θ
 unfold θ at hh
 linarith only[hh]
theorem baC.away{s:K}{G:a5j}{Γ:Finset K}
  (q:baC Z₀ F d)(hd:dim Z₀=3)(hg:a7k Z₀≤g)
  (u:rP6 Q N D (bbh F) (bbi F) a b)
  (hp:J.IsPrime)(hj:dim J=1)(h₃:gdy J 3)
  (he:geN∈J)(hm:Q∉J)(hz:On G s J Γ)
  (hQ:∀z∈Γ,MvPolynomial.aeval (point G s z) Q=0):
  (Γ.card:ℚ)≤(g+1)/θ*hGH J+(aae.p*b+a)*gdJ J:=by
 have hh:=(ska hp hj.le (srg ..) hm u.budget (sv6 G s) hz hQ).trans
  (q.uqr hd hg (l:=[]) (by simp[hEW]) hj.le _ _)
 apply hh.trans
 change _+(_*gdJ J+_*hGL J)≤_
 rw[(sug hp hj h₃ he).1]
 unfold hGH
 exact le_of_eq (by ring)
end ahk.Geo
end
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
/- IrisGeoScalar -/
noncomputable section
namespace ahk.Geo
set_option backward.isDefEq.respectTransparency false
open Module Submodule baw.baA abk.Geometry ahk.avW
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open bd8.dTf (geX gfk)
open bd8.dTh (dTi ge9)
open Polynomial
variable{E D:Type} [Field E][Field D][Algebra D E][Module.Finite D E]
variable{α:E}{d:ℕ}
theorem m6H(h:(minpoly D α).natDegree≤d+1)(f:MvPolynomial (Fin 3) D):
  MvPolynomial.aeval ![α,0,0] f∈space D ![α,0,0] (ghP.aae.Slice (d,0,0,0)):=by
 have hi:=IsIntegral.of_finite D α
 have hu:minpoly D α≠1:=by
  intro he
  have:=minpoly.natDegree_pos hi
  simp[he] at this
 have hmem:MvPolynomial.aeval ![α,0,0] f∈Algebra.adjoin D ({α}:Set E):=by
  have hn:MvPolynomial.aeval ![α,0,0] f∈Algebra.adjoin D (Set.range ![α,0,0]):=by
   rw[Algebra.adjoin_range_eq_range_aeval]
   exact⟨f,rfl⟩
  refine Algebra.adjoin_le (s:=Set.range ![α,0,0]) ?_ hn
  rintro _ ⟨i,rfl⟩
  fin_cases i
  · exact Algebra.self_mem_adjoin_singleton D α
  · exact zero_mem _
  · exact zero_mem _
 obtain⟨p,hp⟩:=Algebra.adjoin_mem_exists_aeval D α hmem
 let q:=p %ₘ minpoly D α
 have hq:q.natDegree≤d:=
  Nat.le_of_lt_succ ((natDegree_modByMonic_lt p (minpoly.monic hi) hu).trans_le h)
 have he:Polynomial.aeval α q=MvPolynomial.aeval ![α,0,0] f:=
  (minpoly.aeval_modByMonic_minpoly p α).trans hp
 rw[←he,←Polynomial.sum_monomial_eq q]
 unfold Polynomial.sum
 rw[map_sum]
 apply Submodule.sum_mem
 intro i hi
 rw[Polynomial.aeval_monomial,←Algebra.smul_def]
 apply Submodule.smul_mem
 apply Submodule.subset_span
 have hd:=(Polynomial.le_natDegree_of_mem_supp i hi).trans hq
 exact⟨Finsupp.single 0 i,by simp[ghP.aae.Slice,gfk,hd],
  by simp[avW.value]⟩
variable{J:Ideal R} [Algebra Ω E][Algebra (Generic 1) E][IsScalarTower Ω (Generic 1) E]
variable[Module.Finite (Generic 1) E]
variable{f:R →ₐ[Ω] E}{w:K}{G:a5j}{Γ t:Finset K}{h:ℕ}
theorem Fibre.nkG(hf:Fibre J f)(hd:dim J≤1)(hu:gdy J 0)
  (hz:On G w J Γ)(p:Packet G w t h)(hl:980≤h)(hh:h≤5433)(hΓ:Γ⊆t)
  (hn:gdJ J<bb9)
  (hs:(minpoly (Generic 1) (f (MvPolynomial.X 0))).natDegree≤1001):
  (Γ.card:ℚ)≤8900*hGH J:=by
 obtain⟨he,hK⟩:=ghP.Curve.m6f
  ((ghP.Curve.m6q (T:=178363) (L0:=(1000,0,0,0))
   (show 131071+h≤136504 by omega)).trans Dp)
 have hspan:∀q,MvPolynomial.aeval (R:=Generic 1) (jet f (pick (1000,0,0,0))) q ∈
   space (Generic 1) (jet f (pick (1000,0,0,0))) (ghP.aae.Slice (1000,0,0,0)):=by
  have hy:jet f (pick (1000,0,0,0))= ![f (MvPolynomial.X 0),0,0]:=by simp[jet,pick]
  rw[hy]
  exact m6H (d:=1000) hs
 have h₀:0≤hGH J:=div_nonneg
  (gdM (l:=[«Y»]) (by simpa [hEW] using (show amg «Y» from fyC ..)) hd)
  (by norm_num)
 have h₁:=hf.direct hd hu hz p hl hh hΓ hn (by unfold geX;decide) Dp
  he (q:=1000) le_rfl Dp hspan
 have hk:(ge9 178363 (131071+h) (1000,0,0,0):ℚ)≤89000:=by exact_mod_cast hK
 norm_num at h₁
 linarith only[h₁,h₀,mul_le_mul_of_nonneg_right hk h₀]
end ahk.Geo
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo
/- IrisGeoFlatPrice -/
section
open Module Submodule baw baw.baA abk.Geometry ahk.Height ahk.Dual
open ahk.avW
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open bd8.dTf (dTg geX)
open bd8.dTh (dTi ge9)
open MvPolynomial (aeval)
variable{J:Ideal R}{E:Type} [Field E][Algebra Ω E]
variable{f:R →ₐ[Ω] E}{s:K}{G:a5j}{Γ t:Finset K}{h d w:ℕ}
variable{P:Phase}{D x:ℚ}
theorem gd0(f:R →ₐ[Ω] E)(d w:ℕ)(m:Fin 3 →₀ ℕ)
  (hm:m∈ghP.aae.Slice (d,w,0,w)):
  avW.value (jet f (pick (d,w,0,w))) m∈(aBV d w 0 0).map f.toLinearMap:=by
 obtain⟨h₂,h₁,hi,hd⟩:=hm
 dsimp only at h₂ h₁ hi hd
 have hh:=uqq (i:=m 0) (j:=m 1) (x:=d) (y:=w) (by omega) (by omega)
 have hv:jet f (pick (d,w,0,w)) 1^m 1=f (MvPolynomial.X 1)^m 1:=by
  by_cases h:1≤w
  · simp[jet,pick,h]
  rw[show m 1=0 by omega,pow_zero,pow_zero]
 rw[aBV,pow_zero,pow_zero,mul_one,mul_one]
 refine⟨_,hh,?_⟩
 rw[AlgHom.toLinearMap_apply,map_mul,map_pow,map_pow,avW.value,hv,
  show m 2=0 by omega,pow_zero,mul_one]
 rfl
variable[Algebra (Generic 1) E][IsScalarTower Ω (Generic 1) E][Module.Finite (Generic 1) E]
theorem Fibre.urc(hf:Fibre J f)(hd:dim J≤1)(hu:gdy J 0)
  (hz:On G s J Γ)(p:Packet G s t h)(ht:ujQ P h)(hΓ:Γ⊆t)
  (hn:gdJ J<bb9)(hw:w≤d)(hp:1≤d)
  (hx:((9920+h:ℕ):ℚ)*d+122920*w≤x)
  (hspan:∀q,aeval (R:=Generic 1) (jet f (pick (d,w,0,w))) q ∈
   space (Generic 1) (jet f (pick (d,w,0,w))) (ghP.aae.Slice (d,w,0,w))):
  a5d x*Γ.card≤((d:ℚ)-w)*mixed J [gdh]+w*mixed J [frame 1 1]:=by
 have hh:geX (d,w,0,w):=gdE true hw
 have hx':(dTi 178363 (131071+h) (d,w,0,w):ℚ)≤ max 18720360 x:=by
  apply(bd8.dTh.dTj (s:=(d,w,0,w)) hw ht.low ht.high).trans
  apply max_le_max le_rfl
  simpa only[Nat.cast_add,Nat.cast_ofNat] using hx
 have h₁:=hf.atw hd hu hz p ht hΓ hn hh hp hx' (gdZ d w 0 0) (gd0 f d w) hspan
 rw[rQM (l:=[]) (by simp[hEW]) hd hw] at h₁
 simpa only[Nat.cast_zero,zero_mul,add_zero] using h₁
theorem Fibre.urd(hf:Fibre J f)(hd:dim J≤1)(hu:gdy J 0)
  (hz:On G s J Γ)(p:Packet G s t h)(ht:ujQ P h)(hΓ:Γ⊆t)
  (hn:gdJ J<bb9)(hd':1≤d)
  (hx:((9920+h:ℕ):ℚ)*d≤x)
  (hs:(minpoly (Generic 1) (f (MvPolynomial.X 0))).natDegree≤d+1):
  a5d x*Γ.card≤d*mixed J [gdh]:=by
 have hy:jet f (pick (d,0,0,0))= ![f (MvPolynomial.X 0),0,0]:=by simp[jet,pick]
 have hh:=hf.urc hd hu hz p ht hΓ hn (Nat.zero_le _) hd'
  (x:=x) (by simpa using hx) (by rw[hy];exact m6H hs)
 simpa only[Nat.cast_zero,zero_mul,add_zero,sub_zero] using hh
theorem ura(hp:J.IsPrime)(hd:dim J=1)(hs:gdy J 3)
  (hu:gdy J 0)(hz:On G s J Γ)(p:Packet G s t h)(ht:ujQ P h)(hΓ:Γ⊆t)
  (hn:gdJ J<bb9)(hD:gdJ J≤D):
  a5d (P.L*D)*Γ.card≤D*hGH J:=by
 have h₀:=(hGK hp hd hs).trans hD
 have h₁:1≤ ⌊D⌋₊ := Nat.le_floor (by simpa using h₀)
 have h₂:=Nat.floor_le (by linarith only[h₀]:0≤D)
 apply gd4 hp hd hs
 intro E _ _ _ _ _ f hf
 have hx:((9920+h:ℕ):ℚ)*⌊D⌋₊ ≤ P.L*D:=by
  have h₃:9920+h≤P.L:=by have:=ht.jet;omega
  exact mul_le_mul (Nat.cast_le.mpr h₃) h₂ (Nat.cast_nonneg _) (Nat.cast_nonneg _)
 rw[hf.degree] at hD
 have h₄:=Nat.le_floor hD
 have hh:=hf.urd hd.le hu hz p ht hΓ hn h₁ hx
  ((minpoly.natDegree_le _).trans (h₄.trans (Nat.le_succ _)))
 exact hh.trans (mul_le_mul h₂ (qrz hd.le)
  (gdM (l:=[gdh]) (by simpa[hEW] using gdi) hd.le)
  (by linarith only[h₀]))
end
/- IrisGeoOnCut -/
section
open Module Submodule baw baw.baA abk.Geometry ahk.Dual
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{Z₀ C:Ideal R}{F Q N D:R}{d a b:ℕ}{P:Phase}
variable{s:K}{G:a5j}{Γ:Finset K}{z:Entry}
theorem Panel.uqS(c:Panel C P G s Γ)(q:baC Z₀ F d)(hp:Z₀.IsPrime)
  (hd:dim Z₀=3)(hi:lWr Z₀= ⊥)(hle:Z₀≤C)
  (u:rP6 Q N D (bbh F) (bbi F) a b)(hn:Q∉Z₀)(hm:Q∈C)
  (hg:a7k Z₀≤z.G)(hb:2≤bbi F∨4≤bbh F):
  (hF6 C c.size.le Γ.card).c6V P z:=by
 have hj:=hHm c.prime c.size c.dGM true
 exact avX.c6V.plane (q.proper hp hd hi u hn c.prime c.size hle hm hj)
  (by exact_mod_cast hb) ((q.rQj hd).ge.trans hg)
  (c.hHo q.prime (hle q.mem) q.free u.vertical)
theorem Panel.rQr(c:Panel C P G s Γ)(q:baC Z₀ F d)(hp:Z₀.IsPrime)
  (hd:dim Z₀=3)(hi:lWr Z₀= ⊥)(hle:Z₀≤C)
  (u:rP6 Q N D (bbh F) (bbi F) a b)(hn:Q∉Z₀)(hm:Q∈C)
  (hg:a7k Z₀≤z.G)(hy:bbi F=1)(hx:bbh F≤6):
  (hF6 C c.size.le Γ.card).Low P z:=by
 have hj:=hHm c.prime c.size c.dGM false
 have hh:=q.proper hp hd hi u hn c.prime c.size hle hm hj
 have hG:=(q.rQj hd).ge.trans hg
 rw[hy,Nat.cast_one] at hh hG
 have h₁:1≤hFx (apx false C):=by
  apply qrh (show(apx false C).IsPrime from c.prime.comap _)
   (hHn c.prime c.size c.dGM false) (rQx c.dGM false)
  intro E _ _ _ _ _ f hf
  rw[hf.degree]
  exact_mod_cast (finrank_pos (R:=Generic 2) (M:=E))
 exact avX.Low.value hh (by exact_mod_cast hx) hG (c.scalar h₁ (le_add_of_nonneg_right zero_le_one))
theorem Panel.uqT(c:Panel C P G s Γ)(q:baC Z₀ F d)
  (hd:dim Z₀=3)(hle:Z₀≤C)
  (hg:a7k Z₀≤z.G)(hy:bbi F=0)(h₁:1≤z.G):
  (hF6 C c.size.le Γ.card).c6V P z:=by
 have hx:=(q.hJt hd).trans hg
 rw[Plane.fee,hy,Nat.cast_zero,mul_zero,add_zero] at hx
 exact avX.c6V.scalar (c.umx q.prime (hle q.mem) q.free hy h₁ hx)
end
/- IrisGeoInvariant -/
section
open Module Submodule baw baw.baA abk.Geometry ahk.Height ahk.Dual
local notation "w₂" => (MvPolynomial.X 2 : R)
variable{Z₀ C:Ideal R}{A B:System}{F Q N D:R}{x y d a b:ℕ}
theorem uqQ(hp:Z₀.IsPrime)(hd:dim Z₀=3)(hi:lWr Z₀= ⊥)
  (ha:amg A)(hb:amg B)(hn:D∉Z₀)(hc:Clear Z₀ D A B):
  mixed Z₀ [A,S,T]≤mixed Z₀ [B,S,T]:=by
 let:Infinite (Generic 2):=Infinite.of_injective _ (algebraMap Ω (Generic 2)).injective
 rw[uql hp hd hi ha,uql hp hd hi hb]
 obtain⟨hj,he⟩:=hFc slots hp (hFg hi)
 have hJ:=hE9 slots hp (hFg hi)
 rw[Fintype.card_fin,hd] at hJ
 have hn':dIt slots Ω D∉Z₀.map (dIt slots Ω):=by
  intro hv
  apply hn
  rw[←he]
  exact hv
 exact(hc.lift (E:=Generic 2) (dIt slots Ω)).degree hj (by omega) hn'
  (ha.rSJ _ _) (hb.rSJ _ _)
theorem rP6.resolve(h:rP6 Q N D x y a b)(hz:Q∈Z₀):
  Clear Z₀ D (frame 2 2) (aBV (x-1) (y-1) a b*(frame 1 1)^2):=by
 let M:=aBV (x-1) (y-1) a b*(frame 1 1)^2
 let H:=M⊔Z₀.restrictScalars Ω
 suffices hl:frame 2 2≤H.comap (LinearMap.mulLeft Ω D) by
  intro f hf
  obtain⟨g,hg,t,ht,he⟩:=Submodule.mem_sup.mp (show D*f∈H from hl hf)
  exact⟨g,hg,by rw[←he,add_sub_cancel_left];exact ht⟩
 rw[aiC]
 refine sup_le ?_ ?_
 · intro f hf
   exact Submodule.mem_sup_left (mul_mem_mul h.aLs hf)
 apply Submodule.mul_le.mpr
 intro f hf
 suffices hl:j4Q Ω w₂≤H.comap (LinearMap.mulLeft Ω (D*f)) by
  intro g hg
  change D*(f*g)∈H
  rw[←mul_assoc]
  exact hl hg
 apply span_le.mpr
 rintro _ (rfl|hh)
 · change D*f*1∈H
   rw[mul_one]
   have hi:gdh≤(frame 1 1)^2:=by
    rw[sq]
    exact(uo0.trans (hJf slots le_rfl (by decide:0≤1) (fun _=>le_rfl))).trans
     (le_prod (gdo 1 1).1)
   exact Submodule.mem_sup_left (mul_mem_mul h.aLs (hi hf))
 rw[Set.mem_singleton_iff] at hh
 rw[hh]
 change D*f*w₂∈H
 apply Submodule.mem_sup.mpr
 refine⟨-(f*N),neg_mem (h.abE hf),f*Q,Z₀.mul_mem_left _ hz,?_⟩
 rw[h.law]
 ring
theorem baC.rQn(q:baC Z₀ F d)(hp:Z₀.IsPrime)
  (hd:dim Z₀=3)(hi:lWr Z₀= ⊥)
  (u:rP6 Q N D (bbh F) (bbi F) a b)(hz:Q∈Z₀)(hn:D∉Z₀):
  uqb Z₀≤d*(Plane.area (bbh F) (bbi F)-bbh F):=by
 have hh:=uqQ hp hd hi (gdo 2 2)
  ((gdZ _ _ _ _).mul ((gdo _ _).pow _)) hn (u.resolve hz)
 have h₁:=u.vertical
 have h₂:=u.xy
 rw[ptm swZ hd.le (gdZ ..) ((gdo _ _).pow _),
  hJv swZ hd.le (gdo _ _),rQM swZ hd.le (by omega),
  gdh,q.value,q.total,srA hp hd hi,rTw hp hd hi,Nat.cast_ofNat,
  Nat.cast_sub (by omega:1≤bbi F),Nat.cast_sub (by omega:1≤bbh F),
  Nat.cast_one] at hh
 rw[uqb,q.total]
 unfold Plane.area
 linarith only[hh]
end
end ahk.Geo
/- IrisGeoBirational -/
section
namespace ahk.Height
open Module Submodule baw baw.baA abk.Geometry
variable{K E σ ι:Type} [Field K][Field E][Algebra K E]
variable{f:(MvPolynomial σ K) →ₐ[K] E}{g₁:(MvPolynomial ι K) →ₐ[K] E}{φ:(MvPolynomial ι K) →ₐ[K] (MvPolynomial σ K)}
def uqG(g₁:(MvPolynomial ι K) →ₐ[K] E)(x:E):= ∃a b,g₁ b≠0∧g₁ a/g₁ b=x
theorem uqG.eval(g₁:(MvPolynomial ι K) →ₐ[K] E)(p:(MvPolynomial ι K)):uqG g₁ (g₁ p):=
 ⟨p,1,by simp,by simp⟩
variable{x y:E}
theorem uqG.add(h:uqG g₁ x)(h':uqG g₁ y):uqG g₁ (x+y):=by
 obtain⟨a,b,hb,rfl⟩:=h
 obtain⟨c,d,hd,rfl⟩:=h'
 exact⟨a*d+b*c,b*d,by rw[map_mul];exact mul_ne_zero hb hd,
  by rw[map_add,map_mul,map_mul,map_mul,div_add_div _ _ hb hd]⟩
theorem uqG.mul(h:uqG g₁ x)(h':uqG g₁ y):uqG g₁ (x*y):=by
 obtain⟨a,b,hb,rfl⟩:=h
 obtain⟨c,d,hd,rfl⟩:=h'
 exact⟨a*c,b*d,by rw[map_mul];exact mul_ne_zero hb hd,
  by rw[map_mul,map_mul,div_mul_div_comm]⟩
theorem uqG.div(h:uqG g₁ x)(h':uqG g₁ y)(hy:y≠0):uqG g₁ (x/y):=by
 obtain⟨a,b,hb,rfl⟩:=h
 obtain⟨c,d,hd,rfl⟩:=h'
 have hc:g₁ c≠0:=fun h=>hy (by rw[h,zero_div])
 exact⟨a*d,b*c,by rw[map_mul];exact mul_ne_zero hb hc,
  by rw[map_mul,map_mul,div_div_div_eq]⟩
theorem uq8(hf:rYD f)
  (h:∀i,uqG g₁ (f (MvPolynomial.X i))):rYD g₁:=by
 have he (p:(MvPolynomial σ K)):uqG g₁ (f p):=by
  induction p using MvPolynomial.induction_on with
  | C c=>
   rw[show MvPolynomial.C c=algebraMap K (MvPolynomial σ K) c from rfl,AlgHom.commutes,←g₁.commutes]
   exact uqG.eval _ _
  | add p q hp hq=>rw[map_add];exact hp.add hq
  | mul_X p i hp=>rw[map_mul];exact hp.mul (h i)
 intro x
 obtain⟨p,q,hq,rfl⟩:=hf x
 exact(he p).div (he q) hq
variable[Fintype ι][Fintype σ][Infinite K]{l:List (Submodule K (MvPolynomial ι K))}
theorem uq7(h:rYD (f.comp φ))(hl:hEW l)
  (hd:dim (RingHom.ker f)≤l.length)(he:dim (RingHom.ker (f.comp φ))≤l.length):
  mixed (RingHom.ker f) (l.map (carry φ))=mixed (RingHom.ker (f.comp φ)) l:=by
 have hh:f.comp φ=rYG (f.comp φ) E:=by ext p:1;rfl
 obtain⟨k,hk⟩:=horizontal h hh hl hd he
 have hk':rYH E f k=1:=by
  have hi:=unU E f k
  have hu:=Submodule.finrank_le
   («over» E (((standard σ K)^k : Submodule K (MvPolynomial σ K)).map f.toLinearMap))
  rw[Module.finrank_self] at hu
  unfold rYH at *
  omega
 rw[hk _ le_rfl,hk',Nat.cast_one,one_mul]
end ahk.Height
end
namespace ahk.Geo
/- IrisGeoPlaneGraph -/
section
open Module Submodule baw baw.baA abk.Geometry ahk.Height
open MvPolynomial (degreeOf rename)
local notation "π" => (rename rRx : MvPolynomial (Fin 4) Ω →ₐ[Ω] R)
local notation "w₂" => (MvPolynomial.X 2 : R)
variable{Z₀:Ideal R}{A B:System}{F Q N D:R}{x y d a b:ℕ}
theorem uq1(ha:A≤(π).range.toSubmodule)(hb:B≤(π).range.toSubmodule):
  A*B≤(π).range.toSubmodule:=Submodule.mul_le.mpr (fun _ hx _ hy=>
 (π).range.mul_mem (ha hx) (hb hy))
theorem uq2(ha:A≤(π).range.toSubmodule)(n:ℕ):A^n≤(π).range.toSubmodule:=by
 induction n with
 | zero=>rw[pow_zero];exact Submodule.one_le.mpr (π).range.one_mem
 | succ n ih=>rw[pow_succ];exact uq1 ih ha
theorem uq3{i:Fin 5}(h:i≠2):
  j4Q Ω (MvPolynomial.X i:R)≤(π).range.toSubmodule:=by
 apply span_le.mpr
 rintro _ (rfl|hh)
 · exact(π).range.one_mem
 rw[Set.mem_singleton_iff] at hh
 rw[hh]
 exact upp (F:=MvPolynomial.X i) (by simp[MvPolynomial.degreeOf_X,Ne.symm h,h])
theorem urb(h:F∈aBV x y a b):∃f,π f=F:=by
 have h₀:gdh≤(π).range.toSubmodule:=uq3 Dp
 have h₁:frame 1 1≤(π).range.toSubmodule:=fun f hf=>
  upp ((upr f).mp hf).2.2.1
 have h₂:S≤(π).range.toSubmodule:=by rw[rOM];exact uq3 Dp
 have h₃:T≤(π).range.toSubmodule:=by rw[ps9];exact uq3 Dp
 exact uq1 (uq1 (uq2 h₀ _) (uq2 h₁ _)) (uq1 (uq2 h₂ _) (uq2 h₃ _)) h
theorem rP6.lLs(h:rP6 Q N D x y a b)[Z₀.IsPrime]
  (hz:Q∈Z₀)(hn:D∉Z₀):rYD ((bb3 Z₀).comp π):=by
 let f:=bb3 Z₀
 let g₀:=f.comp π
 apply uq8 (rYI Z₀)
 intro i
 by_cases hi:i=2
 · subst i
   obtain⟨n,hn'⟩:=urb h.top
   obtain⟨d,hd⟩:=urb h.aLs
   have hq:f Q=0:=by rw[←RingHom.mem_ker,bb6];exact hz
   have hd':f D≠0:=fun he=>hn (by rw[←bb6 Z₀];exact he)
   have hg:g₀ d≠0:=by rw[show g₀=f.comp π from rfl,AlgHom.comp_apply,hd];exact hd'
   refine⟨-n,d,hg,?_⟩
   apply(div_eq_iff hg).mpr
   change g₀ (-n)=f w₂*g₀ d
   rw[show g₀=f.comp π from rfl,map_neg,AlgHom.comp_apply,AlgHom.comp_apply,hn',hd]
   rw[h.law,map_add,map_mul] at hq
   exact neg_eq_of_add_eq_zero_right hq
 obtain⟨j,hj⟩:=Fin.exists_succAbove_eq hi
 have hh:(π (MvPolynomial.X j))=MvPolynomial.X i:=by
  rw[MvPolynomial.rename_X];exact congrArg MvPolynomial.X hj
 rw[←hh]
 exact uqG.eval _ _
end
/- IrisGeoDegreeOne -/
section
open Module Submodule baw baw.baA abk.Geometry ahk.Height ahk.Dual
open MvPolynomial (degreeOf rename)
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
local notation "π" => (rename rRx : MvPolynomial (Fin 4) Ω →ₐ[Ω] R)
variable{Z₀ C:Ideal R}{F Q N D:R}{x y d a b:ℕ}
theorem baC.uqK(q:baC Z₀ F d){f:MvPolynomial (Fin 4) Ω}(he:π f=F):
  ggH Z₀=Ideal.span {f}:=by
 ext g
 change π g∈Z₀↔_
 rw[q.test (π g) (upo g),←he,←ani rRy f,
  Ideal.mem_comap,Ideal.mem_span_singleton]
theorem baC.degree_one(q:baC Z₀ F d)(hp:Z₀.IsPrime)
  (hd:dim Z₀=3)(u:rP6 Q N D (bbh F) (bbi F) a b)
  (hz:Q∈Z₀)(hn:D∉Z₀):d=1:=by
 obtain⟨f,hf⟩:=upp q.free
 have hf₀:f≠0:=fun h=>q.prime.ne_zero (by rw[←hf,h,map_zero])
 have he:RingHom.ker ((bb3 Z₀).comp π)=ggH Z₀:=
  congrArg (fun I:Ideal R=>I.comap π) (bb6 Z₀)
 have hw:=q.uqK hf
 have hl:hEW ([0,2,3].map (uoA Ω)):=by
  intro A hA
  obtain⟨i,_,rfl⟩:=List.mem_map.mp hA
  exact(uoW Ω).1 i
 have he':dim (ggH Z₀)≤3:=by
  have ht:=(NZ.bot hf₀).aFO (n:=3) (by rw[pwB,Fintype.card_fin])
  rwa[bot_sup_eq,←hw] at ht
 have hh:=uq7 (u.lLs hz hn) hl (by rw[bb6,hd];exact le_rfl)
  (by rw[he];exact he')
 rw[List.map_map,bb6,he,hw,uoU _ hf₀ rfl _ (uoQ _)] at hh
 have hu:(carry π ∘ uoA Ω) 0=gdh:=upL 0 Dp
 have hs:(carry π ∘ uoA Ω) 2=S:=(upL 2 Dp).trans rOM.symm
 have ht:(carry π ∘ uoA Ω) 3=T:=(upL 3 Dp).trans ps9.symm
 simp only[List.map_cons,List.map_nil,hu,hs,ht,upK 1 Dp,hf] at hh
 change mixed Z₀ [gdh,S,T]=(bbi F:ℚ) at hh
 rw[gdh,q.value] at hh
 have hv:(bbi F:ℚ)≠0:=by exact_mod_cast u.vertical.ne'
 have hh':=mul_right_cancel₀ hv (hh.trans (one_mul _).symm)
 exact_mod_cast hh'
variable{P:Phase}{s:K}{G:a5j}{Γ:Finset K}{z:Entry}
theorem Panel.invariant(c:Panel C P G s Γ)(q:baC Z₀ F d)(hp:Z₀.IsPrime)
  (hd:dim Z₀=3)(hi:lWr Z₀= ⊥)(hle:Z₀≤C)
  (u:rP6 Q N D (bbh F) (bbi F) a b)(hz:Q∈Z₀)(hn:D∉Z₀)
  (hg:a7k Z₀=z.G)(hn':∀r,Active z r→hFx C*r≤z.G):
  (hF6 C c.size.le Γ.card).gaU P z:=by
 have ht:=q.rQn hp hd hi u hz hn
 have hG:=hg.symm.trans (q.rQj hd)
 rw[q.degree_one hp hd u hz hn,Nat.cast_one,one_mul] at ht
 rw[Plane.gbc,q.degree_one hp hd u hz hn,Nat.cast_one,one_mul] at hG
 apply avX.gaU.invariant (by exact_mod_cast q.xy) (by exact_mod_cast u.vertical)
  (rQo hd) (by linarith only[ht]) hG _ (c.hHo q.prime (hle q.mem) q.free u.vertical)
 intro r hr
 exact(mul_le_mul_of_nonneg_right (hHm c.prime c.size c.dGM true) hr.2.1.le).trans
  (hn' _ hr)
end
/- IrisGeoAway -/
section
open Module Submodule baw.baA abk.Geometry ahk.Dual ahk.aae
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{Z₀ C:Ideal R}{F Q N D:R}{d a b:ℕ}{P:Phase}
variable{s:K}{G:a5j}{Γ:Finset K}{z:Entry}{x:ℚ}
theorem Panel.away(c:Panel C P G s Γ)(q:baC Z₀ F d)
  (hd:dim Z₀=3)(hg:a7k Z₀≤z.G)(hh:z.G/2≤z.H)
  (u:rP6 Q N D (bbh F) (bbi F) a b)(hn:Q∉C)
  (hQ:∀v∈Γ,MvPolynomial.aeval (point G s v) Q=0)
  (ha:(a:ℚ)≤1000000)(hb:2*Plane.a θ*b≤4*B*z.H)
  (hc:57/10000*hFx C≤z.G):
  (hF6 C c.size.le Γ.card).qqK P (val 101000000*(z.G/θ)) z.H:=by
 have h₁:=(q.one_le hd u.vertical).trans hg
 rcases le_total (rQa z.G) 3252 with hD|hD
 · obtain⟨t,h,pk,ht,hΓ⟩:=c.aqR
   intro x hx h₀ h₂
   have hy:=rQe (P:=P) h₁ hx h₀
   have hz:=mul_nonneg p_pos.le hEi.le
   have hu:=umn c.prime c.size c.dGM c.small c.afs pk ht hΓ hx hy
    (show x≤p*B+x from le_add_of_nonneg_left hz)
   have ht':x*Γ.card≤rQb x*(bb9*hFY C+hF3 C)+(p*B+x)*hFx C:=by
    apply hu
    intro J hj hdJ hl he hs hv hn' Γ' hsub hg'
    by_cases hm:Q∈J
    · have ha₀:=q.rP8 hd hg u c.prime c.size hn hj hdJ hl hs he hm
      have ad3:=ura hj hdJ hs hv hg' pk ht (hsub.trans hΓ) hn'
       (rQc h₁ ha (hF5 c.size.le) hc c.reverse ha₀)
      exact(rQg h₁ hD c.weight (hGJ hdJ.le) (Nat.cast_nonneg _) hx h₀ ad3).trans
       (le_add_of_nonneg_right (mul_nonneg (add_nonneg hz hx) (ggN hdJ.le)))
    exact umj h₁ hD hh ha hb (hGJ hdJ.le) (ggN hdJ.le) hx h₀ h₂
     (q.away hd hg u hj hdJ hs he hm hg' (fun v hv=>hQ v (hsub hv)))
   apply rQL c.size.le hx (mul_nonneg p_pos.le (hF6 C c.size.le Γ.card).hEC)
   rw[rQs] at ht'
   change _≤p*(hFY C+B*hFx C)+x*(hFx C+800000*hF3 C)
   have h₃:rQb x≤1:=min_le_left _ _
   have h₄:rQb x≤800000*x:=min_le_right _ _
   linarith only[ht',mul_le_mul_of_nonneg_right h₃ (mul_nonneg p_pos.le (rQQ c.size.le)),
    mul_le_mul_of_nonneg_right h₄ (rQR c.size.le)]
 exact(c.aNK.mono hD).charge (lt_of_lt_of_le (by norm_num) (rQf h₁))
end
/- IrisGeoPanel -/
section
open Module Submodule baw.baA abk.Geometry ahk.Dual
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{Z₀ C:Ideal R}{F Q N D:R}{d h:ℕ}{P:Phase}
variable{s:K}{G:a5j}{Γ t:Finset K}{z:Entry}{η τ:ℚ}
theorem hEX.ak5(sC:hEX C)(q:hHs C (uo5 η τ))
  (hH:hF3 C≤3490000)(hn:hFx C<bb9)
  (hg:On G s C Γ)(pk:Packet G s t h)(ht:ujQ P h)(hΓ:Γ⊆t)
  (hL:P.L≤72936)(hη:η≤E₁)(hτ:val 820000<τ):
  Panel C P G s Γ:=by
 refine⟨sC.prime,sC.size,sC.dGM,hH,hn,hg,⟨t,h,pk,ht,hΓ⟩,hL,?_⟩
 apply(q.cfa sC.prime sC.size sC.dGM hH hn hg pk ht hΓ hL
  (uo6 hη hτ)).mono
 rw[show val 101000000=101/100 by norm_num[val,unit,Certificate.rat]]
 exact uo6 hη hτ
structure uqE(Z₀:Ideal R) (z:Entry):Prop where
 prime:Z₀.IsPrime
 size:dim Z₀=3
 dGM:lWr Z₀= ⊥
 view:dim (ggH Z₀)=3
 kEE:a7k Z₀=z.G
 uq4:hDJ Z₀≤4*B*z.H
 kEG:ggq Z₀≤4*Dual.A*z.J
 reverse:z.J≤1500
 front:z.G/2≤z.H
theorem uqE.narrow(b:uqE Z₀ z)(q:baC Z₀ F d):
  (bbf F:ℚ)≤1000000∧2*Plane.a θ*bbg F≤4*B*z.H:=by
 have hd:(1:ℚ)≤d:=by exact_mod_cast q.pos
 have hp:0<2*θ-θ^2:=by norm_num[θ]
 constructor
 · have ht:=(q.h5y b.prime b.size b.view).trans b.kEG
   have h₂:=mul_le_mul_of_nonneg_left b.reverse (show 0≤4*Dual.A by norm_num[Dual.A])
   have h₃:=mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (Nat.cast_nonneg (bbf F)) hd) hp.le
   have h₄:=(h₃.trans ht).trans h₂
   norm_num[θ,Dual.A] at h₄
   linarith only[h₄]
 rw[show 2*Plane.a θ=2*θ-θ^2 by unfold Plane.a;ring]
 exact(mul_le_mul_of_nonneg_left
  (le_mul_of_one_le_left (Nat.cast_nonneg (bbg F)) hd) hp.le).trans
  ((q.aRU b.prime b.size b.view).trans b.uq4)
structure uqF(Z₀ C:Ideal R) (P:Phase) (G:a5j) (s:K)
  (Γ:Finset K)(z:Entry):Prop where
 budget:uqE Z₀ z
 ak5:Panel C P G s Γ
 agn:Z₀≤C
 active:val 820000<z.t
 count:∀r,Active z r→hFx C*r≤z.G
theorem uqF.aCv(b:uqF Z₀ C P G s Γ z)(q:baC Z₀ F d)
  (u:rP6 Q N D (bbh F) (bbi F) (bbf F) (bbg F))
  (hn:Q∉C)(hv:∀v∈Γ,MvPolynomial.aeval (point G s v) Q=0):
  (hF6 C b.ak5.size.le Γ.card).qqK P (val 101000000*(z.G/θ)) z.H:=by
 obtain⟨ha,hb⟩:=b.budget.narrow q
 apply b.ak5.away q b.budget.size b.budget.kEE.le b.budget.front u hn hv ha hb
 rw[mul_comm]
 apply b.count
 refine⟨b.active,by norm_num,?_⟩
 have h₀:=b.active
 norm_num[val,unit,Certificate.rat] at h₀ ⊢
 linarith only[h₀]
theorem uqF.high(b:uqF Z₀ C P G s Γ z)(q:baC Z₀ F d)
  (u:rP6 Q N D (bbh F) (bbi F) (bbf F) (bbg F))
  (hn:Q∉Z₀)(hv:∀v∈Γ,MvPolynomial.aeval (point G s v) Q=0)
  (hb:2≤bbi F∨4≤bbh F):
  (hF6 C b.ak5.size.le Γ.card).c6V P z:=by
 by_cases hm:Q∈C
 · exact b.ak5.uqS q b.budget.prime b.budget.size b.budget.dGM b.agn u hn hm
    b.budget.kEE.le hb
 exact .scalar (b.aCv q u hm hv)
theorem uqF.low(b:uqF Z₀ C P G s Γ z)(q:baC Z₀ F d)
  (u:rP6 Q N D (bbh F) (bbi F) (bbf F) (bbg F))
  (hn:Q∉Z₀)(hv:∀v∈Γ,MvPolynomial.aeval (point G s v) Q=0)
  (hy:bbi F=1)(hx:bbh F≤6):
  (hF6 C b.ak5.size.le Γ.card).Low P z:=by
 by_cases hm:Q∈C
 · exact b.ak5.rQr q b.budget.prime b.budget.size b.budget.dGM b.agn u hn hm
    b.budget.kEE.le hy hx
 exact .scalar (b.aCv q u hm hv)
theorem uqF.invariant(b:uqF Z₀ C P G s Γ z)(q:baC Z₀ F d)
  (u:rP6 Q N D (bbh F) (bbi F) (bbf F) (bbg F))
  (hz:Q∈Z₀)(hn:D∉Z₀):
  (hF6 C b.ak5.size.le Γ.card).gaU P z:=
 b.ak5.invariant q b.budget.prime b.budget.size b.budget.dGM b.agn u hz hn
  b.budget.kEE b.count
theorem uqF.value(b:uqF Z₀ C P G s Γ z)(q:baC Z₀ F d)
  (hy:bbi F=0)(h₁:1≤z.G):
  (hF6 C b.ak5.size.le Γ.card).c6V P z:=
 b.ak5.uqT q b.budget.size b.agn b.budget.kEE.le hy h₁
end
end ahk.Geo
end
end
/- IrisGeoDerivative -/
section
/-! Rational-function derivation and the five-coordinate chain rule.
Adapted from the StaticDiff7000 four-coordinate computation. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.Flow
open Polynomial MvPolynomial Finset
open scoped Polynomial BigOperators TensorProduct Pointwise
abbrev Raw:=MvPolynomial (Fin 5) dVZ
local notation "hasse2" => Polynomial.hasseDeriv 2
section
variable{L:Type} [Field L]
local notation "fieldX" => FractionRing (Polynomial L)
def dX(x:fieldX):fieldX:=
 Localization.liftOn x (fun (a:Polynomial L) (b:nonZeroDivisors (Polynomial L))=>
  (algebraMap (Polynomial L) fieldX a.derivative*algebraMap (Polynomial L) fieldX b.1 -
   algebraMap (Polynomial L) fieldX a*algebraMap (Polynomial L) fieldX b.1.derivative) /
  (algebraMap (Polynomial L) fieldX b.1)^2) <| by
  intro a1 a2 b1 b2 heq
  have hb1:algebraMap (Polynomial L) fieldX b1.1≠0:=by
   exact fun h=>nonZeroDivisors.ne_zero b1.2 ((IsFractionRing.injective (Polynomial L) fieldX) (h.trans (map_zero _).symm))
  have hb2:algebraMap (Polynomial L) fieldX b2.1≠0:=by
   exact fun h=>nonZeroDivisors.ne_zero b2.2 ((IsFractionRing.injective (Polynomial L) fieldX) (h.trans (map_zero _).symm))
  have hcross:a1*b2.1=a2*b1.1:=by
   have h1:=Localization.r_iff_exists.mp heq
   obtain⟨c,hc⟩:=h1
   have hc0:(c:Polynomial L)≠0:=nonZeroDivisors.ne_zero c.2
   exact mul_left_cancel₀ hc0 (by linear_combination hc)
  have hder:=congrArg Polynomial.derivative hcross
  simp only[Polynomial.derivative_mul] at hder
  have hderF:=congrArg (algebraMap (Polynomial L) fieldX) hder
  have hcrossF:=congrArg (algebraMap (Polynomial L) fieldX) hcross
  simp only[map_add,map_mul] at hderF hcrossF
  rw[div_eq_div_iff (pow_ne_zero 2 hb1) (pow_ne_zero 2 hb2)]
  linear_combination
   algebraMap (Polynomial L) fieldX b1.1*algebraMap (Polynomial L) fieldX b2.1*hderF -
   (algebraMap (Polynomial L) fieldX b1.1*algebraMap (Polynomial L) fieldX b2.1.derivative +
    algebraMap (Polynomial L) fieldX b2.1*algebraMap (Polynomial L) fieldX b1.1.derivative)*hcrossF
lemma mCw(a:Polynomial L)(b:nonZeroDivisors (Polynomial L)):
  dX (Localization.mk a b) =
   (algebraMap (Polynomial L) fieldX a.derivative*algebraMap (Polynomial L) fieldX b.1 -
    algebraMap (Polynomial L) fieldX a*algebraMap (Polynomial L) fieldX b.1.derivative) /
   (algebraMap (Polynomial L) fieldX b.1)^2:=
 Localization.liftOn_mk _ _ a b
lemma mCs(a:Polynomial L):
  dX (algebraMap (Polynomial L) fieldX a)=algebraMap (Polynomial L) fieldX a.derivative:=by
 have hmk:algebraMap (Polynomial L) fieldX a=Localization.mk a 1:=
  (Localization.mk_one_eq_algebraMap a).symm
 rw[hmk,mCw]
 simp
lemma mCD:dX (0:fieldX)=0:=by
 simpa using mCs (0:Polynomial L)
lemma mCy:dX (1:fieldX)=0:=by
 simpa using mCs (1:Polynomial L)
lemma mCq(c:L):dX (algebraMap (Polynomial L) fieldX (Polynomial.C c))=0:=by
 rw[mCs,Polynomial.derivative_C,map_zero]
lemma mCr(x y:fieldX):dX (x+y)=dX x+dX y:=by
 refine Localization.induction_on₂ x y (fun ⟨a1,b1⟩ ⟨a2,b2⟩=> ?_)
 rw[Localization.add_mk,mCw,mCw,mCw]
 have hb1:algebraMap (Polynomial L) fieldX b1.1≠0:=by
  exact fun h=>nonZeroDivisors.ne_zero b1.2 ((IsFractionRing.injective (Polynomial L) fieldX) (h.trans (map_zero _).symm))
 have hb2:algebraMap (Polynomial L) fieldX b2.1≠0:=by
  exact fun h=>nonZeroDivisors.ne_zero b2.2 ((IsFractionRing.injective (Polynomial L) fieldX) (h.trans (map_zero _).symm))
 simp only[Submonoid.coe_mul,Polynomial.derivative_mul,
  map_add,map_mul]
 field_simp [hb1,hb2]
 ring
lemma mCx(x y:fieldX):dX (x*y)=dX x*y+x*dX y:=by
 refine Localization.induction_on₂ x y (fun ⟨a1,b1⟩ ⟨a2,b2⟩=> ?_)
 rw[Localization.mk_mul,mCw,mCw,mCw]
 have hb1:algebraMap (Polynomial L) fieldX b1.1≠0:=by
  exact fun h=>nonZeroDivisors.ne_zero b1.2 ((IsFractionRing.injective (Polynomial L) fieldX) (h.trans (map_zero _).symm))
 have hb2:algebraMap (Polynomial L) fieldX b2.1≠0:=by
  exact fun h=>nonZeroDivisors.ne_zero b2.2 ((IsFractionRing.injective (Polynomial L) fieldX) (h.trans (map_zero _).symm))
 have hmk1:Localization.mk a1 b1=algebraMap (Polynomial L) fieldX a1/algebraMap (Polynomial L) fieldX b1.1:=by
  rw[Localization.mk_eq_mk',IsFractionRing.mk'_eq_div]
 have hmk2:Localization.mk a2 b2=algebraMap (Polynomial L) fieldX a2/algebraMap (Polynomial L) fieldX b2.1:=by
  rw[Localization.mk_eq_mk',IsFractionRing.mk'_eq_div]
 rw[hmk1,hmk2]
 simp only[Submonoid.coe_mul,Polynomial.derivative_mul,map_add,map_mul]
 field_simp [hb1,hb2]
 ring
lemma uqI(x:fieldX):dX (-x)= -dX x:=by
 have h:=mCr x (-x)
 rw[add_neg_cancel,mCD] at h
 exact eq_neg_of_add_eq_zero_right h.symm
lemma uqJ(x y:fieldX):dX (x-y)=dX x-dX y:=by
 rw[sub_eq_add_neg,mCr,uqI, ←sub_eq_add_neg]
lemma mCC(x:fieldX)(n:ℕ):dX (x^n)=(n:fieldX)*x^(n-1)*dX x:=by
 induction n with
 | zero=>simp[mCy]
 | succ n ih=>
  rw[pow_succ,mCx,ih]
  cases n with
  | zero=>simp
  | succ m=>
   simp only[Nat.add_sub_cancel,Nat.cast_succ]
   rw[pow_succ x m]
   ring
end
open a6C (L a7X)
def kff(f:Raw):Raw:=
 ∑m∈f.support,MvPolynomial.monomial m (dX (f.coeff m))
lemma mCp(f:Raw)(m:Fin 5 →₀ ℕ):
  (kff f).coeff m=dX (f.coeff m):=by
 classical
 unfold kff
 rw[MvPolynomial.coeff_sum]
 simp_rw [MvPolynomial.coeff_monomial]
 by_cases hm:m∈f.support
 · rw[Finset.sum_eq_single m]
   · simp
   · intro b _ hbm;simp[hbm]
   · intro h;exact(h hm).elim
 · rw[Finset.sum_eq_zero]
   · rw[MvPolynomial.notMem_support_iff.mp hm,mCD]
   · intro b hb;simp[show b≠m from fun h=>hm (h ▸ hb)]
lemma kgD(f:Raw):(kff f).support⊆f.support:=by
 intro m hm
 rw[MvPolynomial.mem_support_iff,mCp] at hm
 rw[MvPolynomial.mem_support_iff]
 intro h0;exact hm (by rw[h0,mCD])
lemma uqW:kff 0=0:=by ext m;simp[mCp,mCD]
lemma mDr(c:dVZ):kff (MvPolynomial.C c)=MvPolynomial.C (dX c):=by
 ext m;rw[mCp,MvPolynomial.coeff_C,MvPolynomial.coeff_C]
 split_ifs<;>simp[mCD]
lemma mDs(i:Fin 5):kff (MvPolynomial.X i)=0:=by
 ext m;rw[mCp,MvPolynomial.coeff_X,AddMonoidAlgebra.coeff_zero]
 split_ifs<;>simp[mCy,mCD]
lemma mDt(f g:Raw):kff (f+g)=kff f+kff g:=by
 ext m;simp[mCp,mCr]
lemma uqU(f:Raw):kff (-f)= -kff f:=by
 ext m;simp[mCp,uqI]
lemma uqV(f g:Raw):kff (f-g)=kff f-kff g:=by
 ext m;simp[mCp,uqJ]
lemma mDu(f g:Raw):kff (f*g)=kff f*g+f*kff g:=by
 ext m
 rw[mCp]
 change dX ((f*g).coeff m)=(kff f*g).coeff m+(f*kff g).coeff m
 rw[MvPolynomial.coeff_mul,MvPolynomial.coeff_mul,MvPolynomial.coeff_mul]
 have hdSum:∀(s:Finset ((Fin 5 →₀ ℕ)×(Fin 5 →₀ ℕ))) (h:(Fin 5 →₀ ℕ)×(Fin 5 →₀ ℕ)→dVZ),
   dX (∑x∈s,h x)= ∑x∈s,dX (h x):=by
  intro s h
  induction s using Finset.induction_on with
  | empty=>simp[mCD]
  | insert a s ha ih=>rw[Finset.sum_insert ha,mCr,ih,Finset.sum_insert ha]
 rw[hdSum, ←Finset.sum_add_distrib]
 refine Finset.sum_congr rfl fun x _=> ?_
 rw[mCx,mCp,mCp]
lemma mCt(x:Fin 5→dVZ)(f:Raw):
  dX (MvPolynomial.eval x f) =
   MvPolynomial.eval x (kff f) +
    ∑i:Fin 5,MvPolynomial.eval x (MvPolynomial.pderiv i f)*dX (x i):=by
 induction f using MvPolynomial.induction_on with
 | C c=>simp[mDr]
 | add p q hp hq=>
  rw[map_add,mCr,hp,hq,mDt,map_add]
  simp only[map_add,add_mul,Finset.sum_add_distrib]
  ring
 | mul_X p i hp=>
  rw[map_mul,MvPolynomial.eval_X,mCx,hp,mDu,mDs,mul_zero,add_zero,
   map_mul,MvPolynomial.eval_X]
  have hpi: ∑j:Fin 5,MvPolynomial.eval x (MvPolynomial.pderiv j (p*MvPolynomial.X i))*dX (x j) =
    MvPolynomial.eval x p*dX (x i) +
    (∑j:Fin 5,MvPolynomial.eval x (MvPolynomial.pderiv j p)*dX (x j))*x i:=by
   rw[Finset.sum_mul]
   have hsplit:∀j:Fin 5,
     MvPolynomial.eval x (MvPolynomial.pderiv j (p*MvPolynomial.X i))*dX (x j) =
     MvPolynomial.eval x p*MvPolynomial.eval x (MvPolynomial.pderiv j (MvPolynomial.X i))*dX (x j) +
      MvPolynomial.eval x (MvPolynomial.pderiv j p)*dX (x j)*x i:=fun j=>by
    rw[Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,MvPolynomial.eval_X];ring
   simp_rw [hsplit,Finset.sum_add_distrib]
   congr 1
   rw[Finset.sum_eq_single i]
   · simp[MvPolynomial.pderiv_X]
   · intro j _ hji
     rw[MvPolynomial.pderiv_X_of_ne (Ne.symm hji),map_zero,mul_zero,zero_mul]
   · simp
  rw[hpi];ring
lemma mDB(g:Polynomial L):
  (2:Polynomial L)*hasse2 g=g.derivative.derivative:=by
 ext m
 rw[Polynomial.coeff_derivative,Polynomial.coeff_derivative]
 have h2:((2:Polynomial L)*hasse2 g).coeff m=(2:L)*(hasse2 g).coeff m:=by
  rw[show(2:Polynomial L)=Polynomial.C (2:L) from (Polynomial.C_ofNat 2).symm,Polynomial.coeff_C_mul]
 rw[h2]
 have hhasse:(hasse2 g).coeff m=(((m+2).choose 2:ℕ):L)*g.coeff (m+2):=by
  rw[Polynomial.hasseDeriv_coeff]
 rw[hhasse]
 have hch:2*(m+2).choose 2=(m+1)*(m+2):=by
  have h1:=Nat.choose_two_right (m+2)
  have hsub:m+2-1=m+1:=by omega
  rw[hsub] at h1
  have h2dvd:2∣(m+2)*(m+1):=by
   simpa[Nat.mul_comm] using (Nat.even_mul_succ_self (m+1)).two_dvd
  rw[h1,Nat.mul_div_cancel' h2dvd,Nat.mul_comm]
 have hchL:(2:L)*(((m+2).choose 2:ℕ):L)=((m+1:ℕ):L)*((m+2:ℕ):L):=by
  have:=congrArg (Nat.cast (R:=L)) hch
  simpa[Nat.cast_mul,Nat.cast_ofNat] using this
 calc (2:L)*((((m+2).choose 2:ℕ):L)*g.coeff (m+2))
   = ((2:L)*(((m+2).choose 2:ℕ):L))*g.coeff (m+2):=by ring
  _=((m+1:ℕ):L)*((m+2:ℕ):L)*g.coeff (m+2):=by rw[hchL]
  _=g.coeff (m+1+1)*(↑(m+1)+1)*(↑m+1):=by
    rw[show m+1+1=m+2 by omega];push_cast;ring
end ahk.Geo.Flow
end
end
noncomputable section
namespace ahk.Geo.Flow
set_option backward.isDefEq.respectTransparency false
section
open MvPolynomial
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
/- IrisGeoRaw -/
section
def bb4:Raw →+* R:=MvPolynomial.map (algebraMap dVZ Ω)
theorem skb:Function.Injective bb4:=
 map_injective _ (algebraMap dVZ Ω).injective
theorem swn(H:Raw):(bb4 H).support=H.support:=
 support_map_of_injective H (algebraMap dVZ Ω).injective
theorem h5A(H:Raw)(g:a5j)(s z:K):
  aeval (point g s z) (bb4 H) =
   algebraMap dVZ Ω (eval (kfg g s z) H):=by
 rw[aeval_eq_eval,bb4,eval_map,eval₂_comp];rfl
def extract(l:Ω →ₗ[dVZ] dVZ)(F:R):Raw:=
 ∑m∈F.support,monomial m (l (F.coeff m))
theorem uqP(l:Ω →ₗ[dVZ] dVZ)(F:R)(m:Fin 5 →₀ ℕ):
  (extract l F).coeff m=l (F.coeff m):=by
 classical
 rw[extract,coeff_sum,Finset.sum_eq_single m,coeff_monomial,ite_eq_left rfl]
 · intro n _ h
   simp[coeff_monomial,h]
 · intro h
   simp[notMem_support_iff.mp h]
theorem uqN(l:Ω →ₗ[dVZ] dVZ)(F:R)(G:a5j)(s z:K):
  eval (kfg G s z) (extract l F)=l (aeval (point G s z) F):=by
 rw[extract,map_sum,aeval_eq_eval,eval_eq,map_sum]
 apply Finset.sum_congr rfl
 intro m hm
 have hh:=map_smul l
  (∏i∈m.support,kfg G s z i^m i) (F.coeff m)
 rw[Algebra.smul_def,smul_eq_mul,map_prod] at hh
 simp only[map_pow] at hh
 rw[eval_monomial,mul_comm (F.coeff m),mul_comm (l (F.coeff m))]
 exact hh.symm
structure Lift(F:R) (H:Raw):Prop where
 source:∃l,H=extract l F
 akE:H≠0
 small:(bb4 H).support⊆F.support
 zeros:∀(G:a5j) (s z:K),aeval (point G s z) F=0 →
  eval (kfg G s z) H=0
variable{F Q:R}{H:Raw}
theorem h5o(h:F≠0):∃H:Raw,Lift F H:=by
 obtain⟨m,hm⟩:=support_nonempty.mpr h
 obtain⟨l,hl⟩:=Module.Projective.exists_dual_ne_zero dVZ (mem_support_iff.mp hm)
 refine⟨extract l F,⟨l,rfl⟩,?_,?_,?_⟩
 · intro hz
   exact hl (by rw[←uqP,hz];rfl)
 · rw[swn]
   intro n hn
   rw[mem_support_iff,uqP] at hn
   exact mem_support_iff.mpr fun h=>hn (by rw[h,map_zero])
 · intro G s z hz
   rw[uqN,hz,map_zero]
theorem Lift.ne(h:Lift F H):bb4 H≠0:=
 fun he=>h.akE (skb (he.trans (map_zero _).symm))
theorem Lift.dS9(h:Lift F H)(hd:F∣bb4 H):
  ∃a:Ω,a≠0∧bb4 H=C a*F:=by
 obtain⟨k,hk⟩:=hd
 have hn:=h.ne
 rw[hk] at hn
 have ht:(bb4 H).totalDegree≤F.totalDegree:=Finset.sup_mono h.small
 rw[hk,totalDegree_mul_of_isDomain (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at ht
 have hc:=totalDegree_eq_zero_iff_eq_C.mp (show k.totalDegree=0 by omega)
 refine⟨k.coeff 0,?_,hk.trans (by rw[mul_comm];exact congrArg (· * F) hc)⟩
 intro hz
 exact right_ne_zero_of_mul hn (hc.trans (by rw[hz,map_zero]))
end
/- IrisGeoOperator -/
section
open a6C (L a7X)
def slope(H:Raw):Raw:=2*pderiv 1 H
def aaE(H:Raw):Raw:=kff H+MvPolynomial.X 1*pderiv 0 H
def move(H:Raw):Raw:=aaE H+MvPolynomial.X 2*slope H
theorem uqR(H K:Raw):move (H*K)=move H*K+H*move K:=by
 simp only[move,aaE,slope,mDu,Derivation.leibniz,smul_eq_mul]
 ring
def coords(g:Polynomial L)(c:L)(n:ℕ):Fin 5→dVZ:=
 let ι:=algebraMap (Polynomial L) dVZ
 let y:=ι (Polynomial.C c)
 ![ι g,ι g.derivative,ι (Polynomial.hasseDeriv 2 g),y,y^n]
variable{g:Polynomial L}{c:L}{n:ℕ}
theorem uqX:dX (coords g c n 0)=coords g c n 1:=
 mCs g
theorem uqY:dX (coords g c n 1)=2*coords g c n 2:=by
 let ι:=algebraMap (Polynomial L) dVZ
 change dX (ι g.derivative)=2*ι (Polynomial.hasseDeriv 2 g)
 rw[mCs,←mDB,map_mul,map_ofNat]
theorem uqZ:dX (coords g c n 3)=0:=mCq c
theorem uq0:dX (coords g c n 4)=0:=by
 change dX (coords g c n 3^n)=0
 rw[mCC,uqZ,mul_zero]
theorem uqH(H:Raw)(hw:degreeOf 2 H=0):
  eval (coords g c n) (move H)=dX (eval (coords g c n) H):=by
 have hw':pderiv 2 H=0:=pderiv_eq_zero_of_notMem_vars
  (fun h=>mem_vars_iff_degreeOf_ne_zero.mp h hw)
 rw[mCt,Fin.sum_univ_succ,Fin.sum_univ_four]
 change _=_+(eval (coords g c n) (pderiv 0 H)* dX (coords g c n 0)+
  (eval (coords g c n) (pderiv 1 H)* dX (coords g c n 1) +
   eval (coords g c n) (pderiv 2 H)* dX (coords g c n 2) +
   eval (coords g c n) (pderiv 3 H)* dX (coords g c n 3) +
   eval (coords g c n) (pderiv 4 H)* dX (coords g c n 4)))
 rw[uqX,uqY,uqZ,uq0,hw']
 simp only[move,slope,aaE,map_add,map_mul,map_ofNat,eval_X,map_zero]
 ring
theorem qsf(G:a5j)(s z:K)(H:Raw)(hw:degreeOf 2 H=0):
  eval (kfg G s z) (move H)=dX (eval (kfg G s z) H):=
 uqH (g:=a7X (G z)) (c:=algebraMap K L (z-s)) (n:=bb9) H hw
end
end
section
/- IrisGeoMoveBox -/
section
open MvPolynomial baw baw.baA Submodule
variable{F:R}{H:Raw}{x y a b:ℕ}{m:Fin 5 →₀ ℕ}
def ajh(H:Raw)(x y a b:ℕ):Prop:=
 ∀m∈H.support,m 0+m 1≤x∧m 1≤y∧m 2=0∧m 3≤a∧m 4≤b
theorem Lift.fits(h:Lift F H)(hw:degreeOf 2 F=0):
  ajh H (bbh F) (bbi F) (bbf F) (bbg F):=by
 intro m hm
 have hf:=h.small ((swn H).symm ▸ hm)
 have hx:m 0+m 1+m 2≤bbh F:=Finset.le_sup (f:=fsQ slots) hf
 exact⟨(Nat.le_add_right _ _).trans hx,degreeOf_le_iff.mp le_rfl m hf,
  Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp hw.le m hf),
  degreeOf_le_iff.mp le_rfl m hf,degreeOf_le_iff.mp le_rfl m hf⟩
theorem ajh.free(h:ajh H x y a b):degreeOf 2 H=0:=
 Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr fun m hm=>(h m hm).2.2.1.le)
theorem ajh.occurs(h:ajh H x y a b):bb4 H∈aBV x y a b:=by
 have hx:restrictSupport Ω (H.support:Set (Fin 5 →₀ ℕ))≤aBV x y a b:=by
  rw[restrictSupport_eq_span]
  apply span_le.mpr
  rintro _ ⟨m,hm,rfl⟩
  obtain⟨h₁,h₂,h₃,h₄,h₅⟩:=h m hm
  exact uqB m h₁ h₂ h₃ h₄ h₅
 apply hx
 rw[mem_restrictSupport_iff,swn]
theorem ajh.abi(h:ajh H x y a b):ajh H x (min x (y+1)) a b:=by
 intro m hm
 obtain⟨h₁,h₂,h₃⟩:=h m hm
 exact⟨h₁,by omega,h₃⟩
theorem ajh.vertical(h:ajh H x y a b):ajh (pderiv 1 H) (x-1) (y-1) a b:=by
 intro m hm
 have hu:=h _ (rqz hm)
 simp only[Finsupp.add_apply,Finsupp.single_eq_same,Finsupp.single_eq_of_ne (by decide:(0:Fin 5)≠1),
  Finsupp.single_eq_of_ne (by decide:(2:Fin 5)≠1),
  Finsupp.single_eq_of_ne (by decide:(3:Fin 5)≠1),
  Finsupp.single_eq_of_ne (by decide:(4:Fin 5)≠1),add_zero] at hu
 omega
theorem ajh.shift(h:ajh H x y a b):ajh (MvPolynomial.X 1*pderiv 0 H) x (y+1) a b:=by
 intro m hm
 rw[support_X_mul] at hm
 obtain⟨n,hn,rfl⟩:=Finset.mem_map.mp hm
 have hu:=h _ (rqz hn)
 change (Finsupp.single (1:Fin 5) (1:ℕ)+n) 0+(Finsupp.single (1:Fin 5) (1:ℕ)+n) 1≤x ∧
  (Finsupp.single (1:Fin 5) (1:ℕ)+n) 1≤y+1∧(Finsupp.single (1:Fin 5) (1:ℕ)+n) 2=0 ∧
  (Finsupp.single (1:Fin 5) (1:ℕ)+n) 3≤a∧(Finsupp.single (1:Fin 5) (1:ℕ)+n) 4≤b
 simp at hu ⊢
 omega
theorem ajh.aaE(h:ajh H x y a b):ajh (Flow.aaE H) x (min x (y+1)) a b:=by
 intro m hm
 rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hh|hh
 · exact h.abi m (kgD H hh)
 obtain⟨h₁,h₂,h₃⟩:=h.shift _ hh
 exact⟨h₁,by omega,h₃⟩
theorem ajh.slope(h:ajh H x y a b):
  bb4 (Flow.slope H)∈aBV (x-1) (y-1) a b:=by
 rw[Flow.slope,map_mul,map_ofNat,two_mul]
 exact add_mem h.vertical.occurs h.vertical.occurs
theorem ajh.polar(h:ajh H x y a b)(hxy:y≤x)(hy:0<y):
  rP6 (bb4 (move H)) (bb4 (Flow.aaE H))
   (bb4 (Flow.slope H)) x y a b:=by
 refine⟨hxy,hy,?_,h.aaE.occurs,h.slope⟩
 rw[move,map_add,map_mul,show bb4 (MvPolynomial.X 2)=MvPolynomial.X 2 from map_X ..]
theorem ajh.direct(h:ajh H x y a b)(hxy:y≤x)(hy:0<y):
  rP6 (bb4 H) (bb4 H) 0 x y a b:=
 ⟨hxy,hy,by rw[mul_zero,add_zero],h.abi.occurs,zero_mem _⟩
end
/- IrisGeoProbe -/
section
open MvPolynomial baw.baA
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{Z₀:Ideal R}{F Q N D:R}{H:Raw}{d:ℕ}
theorem nmx{n:ℕ}(hn:0<n)(hp:n<bb9):(n:Ω)≠0:=by
 let:CharP Ω K1.p:=charP_of_injective_ringHom label.injective K1.p
 rw[Ne,CharP.cast_eq_zero_iff Ω K1.p]
 exact fun h=>hp.not_ge (Nat.le_of_dvd hn h)
theorem bca(i:Fin 5)(H:Raw):degreeOf i (bb4 H)=degreeOf i H:=by
 rw[degreeOf_eq_sup,degreeOf_eq_sup,swn]
theorem Lift.regular(l:Lift F H)(hy:0<bbi F)(hp:bbi F<bb9)
  (hw:degreeOf 2 F=0)(hd:F∣bb4 H):
  degreeOf 2 (bb4 (slope H))=0∧ ¬ F∣bb4 (slope H):=by
 obtain⟨a,ha,he⟩:=l.dS9 hd
 have h₁:degreeOf 1 (bb4 H)=bbi F:=by
  rw[he,degreeOf_mul_eq (by simpa using ha) (ne_zero_of_dvd_ne_zero l.ne hd),
   degreeOf_C,zero_add];rfl
 have h₀:pderiv 1 (bb4 H)≠0:=
  pderiv_ne_zero_of_natCast_ne_zero _ _ (by rw[h₁];exact nmx hy hp)
 have h₂:(2:R)≠0:=by
  have hn:(2:Ω)≠0:=by simpa using nmx (n:=2) Dp Dp
  rw[show(2:R)=C (2:Ω) by rw[map_ofNat]]
  exact fun h=>hn (C_injective _ _ (h.trans (map_zero _).symm))
 have hs:bb4 (slope H)=2*pderiv 1 (bb4 H):=by
  rw[slope,map_mul,map_ofNat,bb4,pderiv_map]
 have hx (i:Fin 5):degreeOf i (bb4 (slope H))=degreeOf i (pderiv 1 (bb4 H)):=by
  rw[hs,degreeOf_mul_eq h₂ h₀,show(2:R)=C (2:Ω) by rw[map_ofNat],degreeOf_C,zero_add]
 constructor
 · rw[hx]
   apply Nat.eq_zero_of_le_zero
   apply(bb0 2 1 _).trans
   rw[bca,(l.fits hw).free]
 intro h
 have hr:=syc 1 h (by rw[hs];exact mul_ne_zero h₂ h₀)
 rw[hx] at hr
 have ht:=hr.trans (degreeOf_pderiv_le_sub_one _ _)
 rw[h₁] at ht
 exact(Nat.sub_lt hy (by decide:0<1)).not_ge ht
structure pud(Z₀:Ideal R) (F Q N D:R):Prop where
 polar:rP6 Q N D (bbh F) (bbi F) (bbf F) (bbg F)
 regular:Q∈Z₀→D∉Z₀
 rule:∃H:Raw,Lift F H∧(Q=bb4 H∨Q=bb4 (move H))
theorem pud.eval(a:pud Z₀ F Q N D)(hw:degreeOf 2 F=0)(G:a5j)(s z:K)
  (hf:aeval (point G s z) F=0):aeval (point G s z) Q=0:=by
 obtain⟨H,l,rfl|rfl⟩:=a.rule
 · rw[h5A,l.zeros G s z hf,map_zero]
 rw[h5A,qsf _ _ _ _ (l.fits hw).free,l.zeros G s z hf,mCD,map_zero]
theorem fAl(q:baC Z₀ F d)(hy:0<bbi F)(hp:bbi F<bb9):
  ∃Q N D,pud Z₀ F Q N D:=by
 obtain⟨H,l⟩:=h5o q.prime.ne_zero
 have hb:=l.fits q.free
 by_cases hd:F∣bb4 H
 · obtain⟨hw,hn⟩:=l.regular hy hp q.free hd
   exact⟨_,_,_,hb.polar q.xy hy,fun _ hm=>hn ((q.test _ hw).mp hm),H,l,.inr rfl⟩
 · have hw:=(bca 2 H).trans hb.free
   exact⟨_,_,_,hb.direct q.xy hy,fun hm=>(hd ((q.test _ hw).mp hm)).elim,H,l,.inl rfl⟩
end
/- IrisGeoFold -/
section
open MvPolynomial
local notation "v" => MvPolynomial.X
variable{J₀:Ideal R}{F:R}{H:Raw}{n:ℕ}
variable{A:Type} [Field A]
def put(A:Type)[Field A](n:ℕ):
  MvPolynomial (Fin 5) A →ₐ[A] MvPolynomial (Fin 5) A:=
 aeval (fun i=>if i=(4:Fin 5) then v 3^n else v i)
theorem uq6(i:Fin 5):put A n (v i)=if i=4 then v 3^n else v i:=
 aeval_X _ i
theorem uq5(c:A):put A n (C c)=C c:=aeval_C _ _
theorem swh(h:v 3^n-v 4∈J₀)(F:R):put Ω n F∈J₀↔F∈J₀:=by
 let π:R →ₐ[Ω] R ⧸ J₀:=Ideal.Quotient.mkₐ Ω J₀
 have h₀:π (v 3^n)=π (v 4):=Ideal.Quotient.eq.mpr h
 have he:π.comp (put Ω n)=π:=by
  ext i
  rw[AlgHom.comp_apply,uq6]
  split
  · subst i;exact h₀
  exact rfl
 rw[←Ideal.Quotient.eq_zero_iff_mem,←Ideal.Quotient.eq_zero_iff_mem]
 exact iff_of_eq (congrArg (· = 0) (DFunLike.congr_fun he F))
theorem uq9(n:ℕ)(H:Raw):
  bb4 (put dVZ n H)=put Ω n (bb4 H):=by
 induction H using MvPolynomial.induction_on with
 | C c=>rw[uq5,bb4,map_C,uq5]
 | add f g hf hg=>rw[map_add,map_add,hf,hg,map_add,map_add]
 | mul_X f i hf=>
  rw[map_mul,map_mul,hf,map_mul,map_mul,uq6,bb4,map_X,uq6]
  split<;>simp only[map_pow,map_X]
theorem uqM(l:Ω →ₗ[dVZ] dVZ)(F G:R):
  extract l (F+G)=extract l F+extract l G:=by
 ext m
 simp[uqP]
theorem aDj(l:Ω →ₗ[dVZ] dVZ)(F:R)(H:Raw):
  extract l (F*bb4 H)=extract l F*H:=by
 ext m
 rw[uqP,coeff_mul,coeff_mul,map_sum]
 apply Finset.sum_congr rfl
 intro z _
 rw[bb4,coeff_map,uqP,mul_comm,mul_comm _ (H.coeff z.2),←Algebra.smul_def,
  map_smul,smul_eq_mul]
theorem uqL(l:Ω →ₗ[dVZ] dVZ)(c:Ω):
  extract l (C c)=C (l c):=by
 ext m
 rw[uqP,coeff_C,coeff_C]
 split<;>simp
theorem uqO(l:Ω →ₗ[dVZ] dVZ)(n:ℕ)(F:R):
  extract l (put Ω n F)=put dVZ n (extract l F):=by
 induction F using MvPolynomial.induction_on with
 | C c=>rw[uq5,uqL,uq5]
 | add f g hf hg=>rw[map_add,uqM,hf,hg,uqM,map_add]
 | mul_X f i hf=>
  rw[show(v i:R)=bb4 (v i) from (map_X ..).symm,
   map_mul,←uq9,aDj,hf,aDj,map_mul]
theorem Lift.inherit(h:Lift F H)(n:ℕ)(J:Raw)
  (hd:bb4 J∣put Ω n F):J∣put dVZ n H:=by
 obtain⟨l,rfl⟩:=h.source
 obtain⟨q,hq⟩:=hd
 rw[←uqO,hq,mul_comm,aDj]
 exact dvd_mul_left ..
end
end
end ahk.Geo.Flow
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
/- IrisGeoSuccession -/
section
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.Flow
open MvPolynomial
local notation "v" => MvPolynomial.X
variable{J Z₀:Ideal R}{F F' Q N D:R}{H:Raw}{n:ℕ}
theorem urx(H K:Raw):move (H+K)=move H+move K:=by
 simp only[move,aaE,slope,mDt,map_add]
 ring
theorem nq8(c:dVZ):move (C c)=C (dX c):=by
 simp[move,slope,aaE,mDr]
theorem nq9(i:Fin 5):move (v i) =
  if i=0 then v 1 else if i=1 then 2*v 2 else 0:=by
 fin_cases i<;>simp[move,slope,aaE,mDs,pderiv_X];ring
theorem ury(n:ℕ):move (v 3^n)=0:=by
 induction n with
 | zero=>rw[pow_zero,←map_one C,nq8,mCy,map_zero]
 | succ n ih=>rw[pow_succ,uqR,ih,nq9];norm_num
theorem urz(n:ℕ)(H:Raw):
  put dVZ n (move H)=move (put dVZ n H):=by
 induction H using MvPolynomial.induction_on with
 | C c=>rw[nq8,uq5,uq5,nq8]
 | add f g hf hg=>rw[urx,map_add,hf,hg,map_add,urx]
 | mul_X f i hf=>
  rw[uqR,map_add,map_mul,map_mul,hf,map_mul,uqR]
  have hv:put dVZ n (move (v i))=move (put dVZ n (v i)):=by
   fin_cases i<;>simp[uq6,nq9,ury,map_ofNat]
  rw[hv]
theorem Lift.aHK(l:Lift F' H)(hd:F'∣bb4 H)(hf:F'∣put Ω n F):
  bb4 H∣put Ω n F:=by
 obtain⟨a,ha,he⟩:=l.dS9 hd
 obtain⟨k,hk⟩:=hf
 refine⟨C a⁻¹*k,?_⟩
 rw[hk,he,mul_mul_mul_comm,←map_mul,mul_inv_cancel₀ ha,map_one,one_mul]
theorem Lift.as3(l:Lift F' H)(a:pud Z₀ F Q N D)
  (hp:v 3^n-v 4∈J)(hf:F'∣put Ω n F)(hd:F'∣bb4 H)
  (hh:bb4 H∈J)(hq:Q∉J):bb4 (move H)∉J:=by
 intro hv
 obtain⟨W,t,hW⟩:=a.rule
 obtain⟨k,hk⟩:=t.inherit n H (l.aHK hd hf)
 apply hq
 rw[←swh hp]
 rcases hW with rfl|rfl
 · rw[←uq9,hk,map_mul]
   exact J.mul_mem_right _ hh
 rw[←uq9,urz,hk,uqR,map_add,map_mul,map_mul]
 exact J.add_mem (J.mul_mem_right _ hv) (J.mul_mem_right _ hh)
end ahk.Geo.Flow
end
end
/- IrisGeoFoldSupport -/
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.Flow
open MvPolynomial baw baw.baA Submodule
local notation "v" => MvPolynomial.X
local notation "Mon" => Fin 5 →₀ ℕ
variable{F J:R}{n:ℕ}
theorem urD(hf:F≠0)(ha:bbf F<n):put Ω n F≠0:=by
 let q:R:=v 3^n-v 4
 have he:degreeOf 3 q=n:=by
  have hx:degreeOf 3 (-(v 4:R))=0:=by simp;exact degreeOf_X_of_ne (by decide)
  rw[show q=_+_ from sub_eq_add_neg ..,
   degreeOf_add_eq_of_degreeOf_lt,degreeOf_X_self_pow]
  rw[hx,degreeOf_X_self_pow]
  exact(Nat.zero_le _).trans_lt ha
 intro h
 let I:=Ideal.span {q}
 have hq:q∈I:=Ideal.subset_span (Set.mem_singleton q)
 have hm:F∈I:=(swh hq F).mp (by rw[h];exact I.zero_mem)
 have hd:=syc 3 (Ideal.mem_span_singleton.mp hm) hf
 exact ha.not_ge (he ▸ hd)
def urG(n:ℕ)(m:Mon):Mon:=
 Finsupp.single 0 (m 0)+Finsupp.single 1 (m 1)+Finsupp.single 2 (m 2) +
 Finsupp.single 3 (m 3+n*m 4)
theorem urF(n:ℕ)(m:Mon):
  put Ω n (monomial m 1)=monomial (urG n m) 1:=by
 rw[upZ,upZ]
 simp only[map_mul,map_pow,uq6]
 simp[urG,pow_add,pow_mul]
theorem urE(n:ℕ)(F:R){m:Mon}(hm:m∈(put Ω n F).support):
  ∃a∈F.support,urG n a=m:=by
 let T:=restrictSupport Ω (urG n '' (F.support:Set Mon))
 have he:restrictSupport Ω (F.support:Set Mon)≤T.comap (put Ω n).toLinearMap:=by
  rw[restrictSupport_eq_span]
  apply span_le.mpr
  rintro _ ⟨a,ha,rfl⟩
  change put Ω n (monomial a 1)∈T
  rw[urF]
  apply(mem_restrictSupport_iff Ω).mpr
  intro b hb
  exact⟨a,ha,by simpa using hb⟩
 have hx:put Ω n F∈T:=he ((mem_restrictSupport_iff Ω).mpr (fun _ hx=>hx))
 exact(mem_restrictSupport_iff Ω).mp hx hm
theorem swg(F:R)(n:ℕ):degreeOf 4 (put Ω n F)=0:=by
 apply Nat.eq_zero_of_le_zero
 apply degreeOf_le_iff.mpr
 intro m hm
 obtain⟨a,_,rfl⟩:=urE _ _ hm
 simp[urG]
theorem swf{i:Fin 5}(hi:i<3)(F:R)(n:ℕ):
  degreeOf i (put Ω n F)≤degreeOf i F:=by
 apply degreeOf_le_iff.mpr
 intro m hm
 obtain⟨a,ha,rfl⟩:=urE _ _ hm
 have he:urG n a i=a i:=by fin_cases i<;>simp_all[urG]
 rw[he]
 exact degreeOf_le_iff.mp le_rfl _ ha
theorem swi(F:R)(n:ℕ):bbh (put Ω n F)≤bbh F:=by
 apply Finset.sup_le
 intro m hm
 obtain⟨a,ha,rfl⟩:=urE _ _ hm
 have he:fsQ slots (urG n a)=fsQ slots a:=by
  change urG n a 0+urG n a 1+urG n a 2=a 0+a 1+a 2
  simp[urG]
 rw[he]
 exact Finset.le_sup (f:=fsQ slots) ha
theorem rGK(hh:F∣J)(hj:J≠0):bbh F≤bbh J:=by
 obtain⟨q,rfl⟩:=hh
 rw[bbh,bbh,wt,wt,bcA _ (bcs slots)
  (left_ne_zero_of_mul hj) (right_ne_zero_of_mul hj)]
 exact Nat.le_add_right _ _
end ahk.Geo.Flow
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.Flow
open MvPolynomial baw baw.baA abk.Geometry
/- IrisGeoBranch -/
section
local notation "v" => MvPolynomial.X
variable{J Z₀:Ideal R}{F Q F':R}{n d:ℕ}
def urg:Fin 3→Fin 5:= ![0,1,3]
def svR:Fin 2→Fin 5:= ![0,1]
local notation "π" => (rename urg : MvPolynomial (Fin 3) Ω →ₐ[Ω] R)
local notation "ι" => (rename svR : MvPolynomial (Fin 2) Ω →ₐ[Ω] R)
structure Branch(J:Ideal R) (Q:R):Prop where
 prime:Prime Q
 free:degreeOf 2 Q=0
 omitted:degreeOf 4 Q=0
 test:∀P:R,degreeOf 2 P=0→degreeOf 4 P=0→(P∈J↔Q∣P)
theorem Branch.mem(b:Branch J Q):Q∈J:=(b.test Q b.free b.omitted).mpr dvd_rfl
theorem Branch.xy(b:Branch J Q):bbi Q≤bbh Q:=by
 rw[←uqh b.free,←uqg b.free]
 exact Plane.ulB _
theorem urj:Function.Injective urg:=by
 intro i j
 fin_cases i<;>fin_cases j<;>decide
theorem urk(hw:degreeOf 2 Q=0)(ht:degreeOf 4 Q=0):∃f,π f=Q:=by
 apply exists_rename_eq_of_vars_subset_range _ _ urj
 intro i hi
 have hn:=mem_vars_iff_degreeOf_ne_zero.mp hi
 fin_cases i
 · exact⟨0,rfl⟩
 · exact⟨1,rfl⟩
 · exact(hn hw).elim
 · exact⟨2,rfl⟩
 · exact(hn ht).elim
theorem urh(hp:J.IsPrime)(hd:dim J=2)(hi:J.comap ι= ⊥):
  dim (J.comap π)=2:=by
 let τ:MvPolynomial (Fin 2) Ω →ₐ[Ω] MvPolynomial (Fin 3) Ω:=rename Fin.castSucc
 have he:(π).comp τ=ι:=by
  ext i
  rw[AlgHom.comp_apply,show τ (v i)=v (Fin.castSucc i) from rename_X ..,rename_X,rename_X]
  fin_cases i<;>rfl
 have hl:=ie7 τ (hp.comap π)
 have hi':(J.comap π).comap τ= ⊥ := by
  change J.comap ((π).comp τ)= ⊥
  exact(congrArg (fun q:MvPolynomial (Fin 2) Ω →ₐ[Ω] R=>J.comap q) he).trans hi
 rw[hi',pwB,Fintype.card_fin] at hl
 exact((ie7 π hp).trans hd.le).antisymm hl
theorem branch(hp:J.IsPrime)(hd:dim J=2)(hi:J.comap ι= ⊥):
  ∃Q,Branch J Q:=by
 obtain⟨q,hq,he⟩:=sjW hp urj
  (show dim (J.comap π)+1=Fintype.card (Fin 3) by rw[urh hp hd hi,Fintype.card_fin])
 have hh (i:Fin 5) (hn:∀j,urg j≠i):degreeOf i (π q)=0:=by
  by_contra hu
  obtain⟨j,_,hv⟩:=mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.mpr hu)
  exact hn j hv
 refine⟨π q,hq,hh 2 (by intro j;fin_cases j<;>decide),
  hh 4 (by intro j;fin_cases j<;>decide),?_⟩
 intro P hw ht
 obtain⟨f,rfl⟩:=urk hw ht
 change f∈J.comap π↔_
 rw[he,←ani urj q,Ideal.mem_comap,Ideal.mem_span_singleton]
theorem Branch.specializes(b:Branch J Q)(h:v 3^n-v 4∈J)
  (hf:F∈J)(hw:degreeOf 2 F=0):Q∣put Ω n F:=
 (b.test _ (Nat.eq_zero_of_le_zero ((swf (by decide:(2:Fin 5)<3) F n).trans hw.le))
  (swg _ _)).mp ((swh h F).mpr hf)
theorem Branch.gxn(b:Branch J Q)(h:v 3^n-v 4∈J)(q:baC Z₀ F d)
  (hl:Z₀≤J)(ha:bbf F<n):bbh Q≤bbh F∧bbi Q≤bbi F:=by
 have hh:=b.specializes h (hl q.mem) q.free
 have hn:=urD q.prime.ne_zero ha
 exact⟨(rGK hh hn).trans (swi ..),
  (syc 1 hh hn).trans (swf (by decide) _ _)⟩
end
/- IrisGeoSuccessor -/
section
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
local notation "v" => MvPolynomial.X
variable{J Z₀:Ideal R}{F Q N D F':R}{n d:ℕ}
theorem Branch.successor(b:Branch J F')(h:v 3^n-v 4∈J)
  (q:baC Z₀ F d)(hl:Z₀≤J)(a:pud Z₀ F Q N D)
  (hq:Q∉J)(hy:0<bbi F'):
  ∃Q' N' D',Q'∉J ∧
   rP6 Q' N' D' (bbh F') (bbi F') (bbf F') 0 ∧
   ∀(G:a5j) (s z:K),aeval (point G s z) F'=0→aeval (point G s z) Q'=0:=by
 obtain⟨H,l⟩:=h5o b.prime.ne_zero
 have hb:ajh H (bbh F') (bbi F') (bbf F') 0:=by
  have hh:=l.fits b.free
  rw[bbg,b.omitted] at hh
  exact hh
 by_cases hh:bb4 H∈J
 · have he:degreeOf 4 H=0:=
    Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr (fun _ hm=>(hb _ hm).2.2.2.2))
   have hd:=(b.test _ ((bca 2 H).trans hb.free) ((bca 4 H).trans he)).mp hh
   exact⟨_,_,_,l.as3 a h (b.specializes h (hl q.mem) q.free) hd hh hq,
    hb.polar b.xy hy,fun G s z hf=>by rw[h5A,qsf _ _ _ _ hb.free,
     l.zeros G s z hf,mCD,map_zero]⟩
 exact⟨_,_,_,hh,hb.direct b.xy hy,fun G s z hf=>by rw[h5A,l.zeros G s z hf,map_zero]⟩
end
/- IrisGeoOneSeed -/
section
open Plane (sxy suC Triple)
local notation "v" => MvPolynomial.X
local notation "Biv" => Polynomial (Polynomial (Generic 1))
local notation "Quad" => MvPolynomial (Fin 4) (Generic 1)
local notation "toFour" => (rename Fin.castSucc : Triple (Generic 1) →ₐ[Generic 1] Quad)
variable{J:Ideal R}{F:R}{A:Triple (Generic 1)}
theorem urB(i:Fin 4)(F:R):
  degreeOf i (dIt fza Ω F)=degreeOf (fza (.inl i)) F:=by
 rw[degreeOf_eq_sup,degreeOf_eq_sup]
 exact uoY fza (fun m=>m i) F
theorem Branch.remove(q:Branch J F):∃A:Triple (Generic 1),toFour A=dIt fza Ω F:=by
 apply exists_rename_eq_of_vars_subset_range _ _ (Fin.castSucc_injective 3)
 intro i hi
 have hh:=mem_vars_iff_degreeOf_ne_zero.mp hi
 rw[urB] at hh
 fin_cases i
 · exact⟨0,rfl⟩
 · exact⟨1,rfl⟩
 · exact⟨2,rfl⟩
 exact(hh q.omitted).elim
theorem urp(h:toFour A=dIt fza Ω F)(i:Fin 3):
  degreeOf i A=degreeOf (fza (.inl i.castSucc)) F:=by
 rw[←urB,←h,degreeOf_rename_of_injective (Fin.castSucc_injective 3)]
theorem urr(h:toFour A=dIt fza Ω F):
  wt (fun m=>m 0+m 1+m 2) A=bbh F:=by
 have he:wt (fun m=>m 0+m 1+m 2) (dIt fza Ω F)=bbh F:=
  uoY fza _ _
 rw[←he,←h,wt,wt,support_rename_of_injective (Fin.castSucc_injective 3),Finset.sup_image]
 symm
 apply Finset.sup_congr rfl
 intro a _
 change Finsupp.mapDomain Fin.castSucc a (Fin.castSucc 0)+
  Finsupp.mapDomain Fin.castSucc a (Fin.castSucc 1)+
  Finsupp.mapDomain Fin.castSucc a (Fin.castSucc 2)=_
 rw[Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 3),
  Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 3),
  Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 3)]
theorem urq(h:Prime (toFour A)):Prime A:=by
 have hr (B C:Triple (Generic 1)) (hd:toFour B∣toFour C):B∣C:=by
  have he:=ani (K:=Generic 1) (Fin.castSucc_injective 3) B
  rw[←Ideal.mem_span_singleton,←he]
  exact Ideal.mem_span_singleton.mpr hd
 refine⟨fun hz=>h.ne_zero (by rw[hz,map_zero]),fun hu=>h.not_isUnit (hu.map _),?_⟩
 intro a b hab
 have ht:=map_dvd (toFour) hab
 rw[map_mul] at ht
 exact(h.dvd_or_dvd ht).imp (hr _ _) (hr _ _)
theorem Branch.over(q:Branch J F)(hp:J.IsPrime)(hs:gdy J 3):
  ∃P:Biv,Prime P∧P.natDegree=bbi F∧Plane.total P=bbh F ∧
   toFour (suC (Generic 1) P)=dIt fza Ω F:=by
 obtain⟨A,ha⟩:=q.remove
 have hw:degreeOf 2 A=0:=(urp ha 2).trans q.free
 have hh:Ideal.span {F}≤J:=Ideal.span_le.mpr (Set.singleton_subset_iff.mpr q.mem)
 have hi:independent fza (Ideal.span {F}):=by
  apply bot_unique
  exact(Ideal.comap_mono hh).trans (show _= ⊥ from rSQ hp hs).le
 have hm:=(hFc fza ((Ideal.span_singleton_prime q.prime.ne_zero).mpr q.prime) hi).1
 rw[Ideal.map_span,Set.image_singleton,←ha] at hm
 have hn:=(map_ne_zero_iff _ (fyV fza Ω)).mpr q.prime.ne_zero
 rw[←ha] at hn
 refine⟨sxy (Generic 1) A,Plane.upH hw (urq
  ((Ideal.span_singleton_prime hn).mp hm)),?_,?_,?_⟩
 · rw[Plane.upT hw];exact urp ha 1
 · rw[Plane.upS hw];exact urr ha
 · rw[Plane.upc hw,ha]
end
end ahk.Geo.Flow
/- IrisGeoBranchRead -/
section
namespace ahk.Geo
open Module Submodule MvPolynomial baw baw.baA abk.Geometry
open Plane (sxy suC Triple)
local notation "v" => MvPolynomial.X
local notation "Biv" => Polynomial (Polynomial (Generic 1))
local notation "Quad" => MvPolynomial (Fin 4) (Generic 1)
local notation "toFour" => (rename Fin.castSucc : Triple (Generic 1) →ₐ[Generic 1] Quad)
variable{J:Ideal R}{F:R}{P:Biv}{k:Bool}{n d w:ℕ}
theorem gdK(hp:J.IsPrime)(hd:dim J=1)(hs:gdy J 3)
  (k:Bool):gdJ (apx k J)≤gdJ J:=by
 have hd':=gdT hp hd hs k
 have hl:hEW [S]:=by simpa[hEW] using geD
 obtain⟨e,he,hu⟩:=rPp hp (mask k) (hd.trans hd'.symm)
 have hh:=hu [S] hl hd'.le
 rw[List.map_cons,List.map_nil,uph] at hh
 exact(le_mul_of_one_le_left (ggN hd'.le) (show(1:ℚ)≤e by exact_mod_cast he)).trans_eq hh.symm
variable{E:Type} [Field E][Algebra Ω E][Algebra (Generic 1) E]
variable[IsScalarTower Ω (Generic 1) E]{f:R →ₐ[Ω] E}
theorem Fibre.m7E(hf:Fibre (apx k J) f)(he:geN∈J):
  Algebra.adjoin (Generic 1) ({f (v 0),f (v 1)}:Set E)= ⊤ := by
 have hz:f (v 2)=0:=by
  rw[←hf.acv,apx,Ideal.mem_comap,mask,aeval_X]
  exact J.zero_mem
 have ht (n:ℕ) (h:v 3^n-v 4∈apx k J):
   f (v 4)∈Algebra.adjoin (Generic 1) ({f (v 0),f (v 1)}:Set E):=by
  rw[hf.acv,map_sub,map_pow,sub_eq_zero,hf.seed] at h
  rw[←h,←map_pow]
  exact Subalgebra.algebraMap_mem _ _
 apply top_unique
 intro x _
 obtain⟨q,rfl⟩:=hf.full x
 have hm:aeval ![f (v 0),f (v 1),f (v 2),f (v 4)] q ∈
   Algebra.adjoin (Generic 1) (Set.range ![f (v 0),f (v 1),f (v 2),f (v 4)]):=by
  rw[Algebra.adjoin_range_eq_range_aeval]
  exact⟨q,rfl⟩
 refine Algebra.adjoin_le (s:=Set.range ![f (v 0),f (v 1),f (v 2),f (v 4)]) ?_ hm
 rintro _ ⟨i,rfl⟩
 fin_cases i
 · exact Algebra.subset_adjoin (by simp)
 · exact Algebra.subset_adjoin (by simp)
 · rw[hz];exact zero_mem _
 exact ht bb9 (rQw he k)
def lFr(f:R →ₐ[Ω] E):Quad →ₐ[Generic 1] E:=
 aeval ![f (v 0),f (v 1),f (v 2),f (v 4)]
theorem Fibre.read(hf:Fibre J f)(F:R):lFr f (dIt fza Ω F)=f F:=by
 have he:((lFr f).restrictScalars Ω).comp (dIt fza Ω)=f:=by
  ext i
  rw[AlgHom.comp_apply]
  obtain⟨j,rfl⟩:=fza.surjective i
  cases j with
  | inl j=>
   change lFr f (dIt fza Ω _)=_
   rw[tTz,lFr,aeval_X]
   fin_cases j<;>rfl
  | inr j=>
   change lFr f (dIt fza Ω (swV fza Ω j))=_
   rw[tTA,AlgHom.commutes]
   rw[Subsingleton.elim j (0:Fin 1)]
   exact hf.seed.symm
 exact DFunLike.congr_fun he F
theorem Fibre.mMP(hf:Fibre (apx true J) f)(hF:F∈J)
  (hw:degreeOf 2 F=0)
  (ha:toFour (suC (Generic 1) P)=dIt fza Ω F):
  Polynomial.aevalAeval (f (v 0)) (f (v 1)) P=0:=by
 have he:((lFr f).comp (toFour)).comp (suC (Generic 1)) =
   Polynomial.aevalAeval (f (v 0)) (f (v 1)):=by
  apply(Polynomial.aevalAevalEquiv (Generic 1) E).symm.injective
  simp only[Polynomial.aevalAevalEquiv_symm_apply,AlgHom.comp_apply,suC,
   Polynomial.aevalAeval_X,Polynomial.aevalAeval_Y,rename_X,lFr,aeval_X]
  rfl
 rw[←he,AlgHom.comp_apply,AlgHom.comp_apply,ha,hf.read,←hf.acv,
  apx,Ideal.mem_comap,t9q hw]
 exact hF
theorem m7M(f:R →ₐ[Ω] E):
  Plane.support (Generic 1) (f (v 0)) (f (v 1)) d w≤afd f d w:=by
 apply span_le.mpr
 rintro _ ⟨i,j,hd,hw,rfl⟩
 apply subset_span
 refine⟨v 0^i*v 1^j,?_,by simp⟩
 simpa only[pow_zero,mul_one] using! st0 (d:=d) (w:=w) (a:=i) (b:=j)
  (c:=0) (by omega) (by omega)
end ahk.Geo
end
end
end
end
namespace ahk.gc6
open Plane
/- IrisLinkPolar -/
section
def c(θ:ℚ):=θ^2/2
def jet (θ S «X» : ℚ) := c θ*(S-«X»/2)+a θ*«X»
def high(θ G:ℚ):=max (max ((2*G-1)/c θ) (G^2/(a θ)^2+1/(2*a θ))) (G/(2*θ*a θ))
def low(θ x:ℚ):=max (θ/c θ) ((fee θ x 1+(1-θ)/2)/a θ)
structure Index (S «X» : ℚ) : Prop where
 pos : 0 ≤ «X»
 cap : «X» ≤ 2*S
variable {S «X» θ G m n W u v x y U L l w D : ℚ}
theorem hGw(h:Slope θ):0<c θ:=by
 have:=h.pos
 unfold c
 positivity
theorem Index.base (h : Index S «X») : 0 ≤ S-«X»/2 := by linarith only [h.cap]
theorem Index.nonneg (h : Index S «X») : 0 ≤ S := by linarith only [h.cap,h.pos]
theorem Index.pxf (h : Index S «X») (hθ : Slope θ) : a θ*«X» ≤ jet θ S «X» :=
 le_add_of_nonneg_left (mul_nonneg (hGw hθ).le h.base)
theorem Index.ggD (h : Index S «X») (hθ : Slope θ) : 0 ≤ jet θ S «X» :=
 (mul_nonneg hθ.ap.le h.pos).trans (h.pxf hθ)
theorem Index.factor (h : Index S «X») (hθ : Slope θ)
  (hu:u/c θ≤W)(hv:v/a θ≤W):
  u*(S-«X»/2)+v*«X» ≤ W * jet θ S «X» := by
 have hu':=(div_le_iff₀ (hGw hθ)).mp hu
 have hv':=(div_le_iff₀ hθ.ap).mp hv
 unfold jet
 linarith only[mul_le_mul_of_nonneg_right hu' h.base,mul_le_mul_of_nonneg_right hv' h.pos]
theorem nkT(hθ:Slope θ)(G:ℚ):0<high θ G:=by
 have hh:=hθ.ap
 exact lt_of_lt_of_le (show 0<G^2/(a θ)^2+1/(2*a θ) by positivity)
  ((le_max_right _ _).trans (le_max_left _ _))
theorem gbr (h : Index S «X») (hθ : Slope θ) (hn : 1 ≤ n) (hm : n ≤ m)
  (hg:fee θ m n≤G):
  «X»*(4*m*n-2*n^2-n+1)+(2*n-1)*S ≤ high θ G * jet θ S «X» := by
 have hf:=hθ.gdq hm
 have h₁:(2*n-1)/c θ≤high θ G:=by
  apply le_trans _ ((le_max_left _ _).trans (le_max_left _ _))
  exact div_le_div_of_nonneg_right (by linarith only[hf,hg]) (hGw hθ).le
 have hs:(fee θ m n)^2≤G^2:=by
  have hp:0≤fee θ m n:=by linarith only[hn,hf]
  gcongr
 have hq:=(rP9 θ m n).trans hs
 have h₂:(4*m*n-2*n^2+1/2)/a θ≤high θ G:=by
  apply le_trans _ ((le_max_right _ _).trans (le_max_left _ _))
  have ha:=hθ.ap
  field_simp
  unfold area at hq
  linarith only[hq]
 linarith only[h.factor hθ h₁ h₂]
theorem urI (h : Index S «X») (hθ : Slope θ)
  (hg:θ*m≤G):
  «X»*m/2 ≤ high θ G * jet θ S «X» := by
 have hp:=nkT hθ G
 have h₁:0/c θ≤high θ G:=by simpa using hp.le
 have h₂:(m/2)/a θ≤high θ G:=by
  apply le_trans _ (le_max_right _ _)
  have ha:=hθ.ap
  have ht:=hθ.pos
  field_simp
  linarith only[hg]
 linarith only[h.factor hθ h₁ h₂]
theorem lGB (h : Index S «X») (hθ : Slope θ) (hn : 1 ≤ n) (hm : n ≤ m)
  (hg:fee θ m n≤G)(hx:x≤ m)(hy:y≤n)
  (hu : U ≤ «X»*(y+1+n)/2) (hl : L ≤ S+«X»*(x-1+m)/2) :
  (2*m-2*n)*U+(2*n-1)*L ≤ high θ G * jet θ S «X» := by
 have hu' : U ≤ «X»*(2*n+1)/2 :=
  hu.trans (by linarith only[mul_le_mul_of_nonneg_left hy h.pos])
 have hl' : L ≤ S+«X»*(2*m-1)/2 :=
  hl.trans (by linarith only[mul_le_mul_of_nonneg_left hx h.pos])
 apply le_trans _ (gbr h hθ hn hm hg)
 linarith only[mul_le_mul_of_nonneg_left hu' (show 0≤2*m-2*n by linarith only[hm]),
  mul_le_mul_of_nonneg_left hl' (show 0≤2*n-1 by linarith only[hn]),
  mul_nonneg h.pos (show 0≤n+1/2 by linarith only[hn])]
theorem gbR (h : Index S «X») (hθ : Slope θ) (hu : U ≤ 3*«X»/2)
  (hl : L ≤ S+«X»*(2*x-1)/2) :
  (1-θ)*U+θ*L ≤ low θ x * jet θ S «X» := by
 have h₁:θ/c θ≤low θ x:=le_max_left _ _
 have h₂:(fee θ x 1+(1-θ)/2)/a θ≤low θ x:=le_max_right _ _
 have hh:=h.factor hθ h₁ h₂
 unfold fee at hh
 linarith only[hh,mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hθ.lt.le),
  mul_le_mul_of_nonneg_left hl hθ.pos.le]
theorem kEW(hU:0≤U)(hL:U≤L)
  (hl:l≤D)(hw:w≤θ*D):
  (l-w)*U+w*L≤D*((1-θ)*U+θ*L):=by
 linarith only[mul_le_mul_of_nonneg_right hl hU,mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr hL)]
end
/- IrisLinkCut -/
section
structure Mixed (S «X» α x y U L : ℚ) : Prop where
 positive:0≤α
 lower:0≤U
 upper:U≤L
 static : Index S «X»
 u : U ≤ α*«X»*(2*y+1)/2
 line : L ≤ α*(S+«X»*(2*x-1)/2)
variable {S «X» α d e k θ G m n x y U L l w D : ℚ}
theorem urw (ha : 0 ≤ α) (hi : Index S «X») (hk : 2*k ≤ «X»)
  (he:d*e=α*k)(hy:0≤y)(hx:0≤x)(hu:0≤U)(hl:U≤L)
  (hu' : U ≤ α*«X»*(y+1)/2 + e*d*y)
  (hl' : L ≤ α*(S+«X»*(x-1)/2) + e*d*x) :
  Mixed S «X» α x y U L := by
 have h₁ : 2*e*d ≤ α*«X» := by linarith only [he,mul_le_mul_of_nonneg_left hk ha]
 exact⟨ha,hu,hl,hi,by linarith only[hu',mul_le_mul_of_nonneg_right h₁ hy],
  by linarith only[hl',mul_le_mul_of_nonneg_right h₁ hx]⟩
theorem Mixed.urs (h : Mixed S «X» α x y U L) (hθ : Slope θ)
  (hn:1≤n)(hm:n≤ m)(hx:x≤ m)(hy:y≤n)(hg:fee θ m n≤G):
  (2*m-2*n)*U+(2*n-1)*L ≤ α*(high θ G * jet θ S «X») := by
 have hx₀:=h.static.pos
 have hu : «X»*(2*y+1)/2 ≤ «X»*(y+1+n)/2 := by
  linarith only[mul_le_mul_of_nonneg_left hy hx₀]
 have hl : S+«X»*(2*x-1)/2 ≤ S+«X»*(x-1+m)/2 := by
  linarith only[mul_le_mul_of_nonneg_left hx hx₀]
 have hh:=lGB h.static hθ hn hm hg hx hy hu hl
 linarith only[mul_le_mul_of_nonneg_left hh h.positive,
  mul_le_mul_of_nonneg_left h.u (show 0≤2*m-2*n by linarith only[hm]),
  mul_le_mul_of_nonneg_left h.line (show 0≤2*n-1 by linarith only[hn])]
theorem Mixed.rQq (h : Mixed S «X» α x 1 U L) (hθ : Slope θ)
  (hl:l≤D)(hw:w≤θ*D)(hd:0≤D):
  (l-w)*U+w*L ≤ D*(α*(low θ x * jet θ S «X»)) := by
 apply le_trans (kEW h.lower h.upper hl hw)
 apply mul_le_mul_of_nonneg_left _ hd
 have hh := gbR h.static hθ (le_refl (3*«X»/2)) (le_refl (S+«X»*(2*x-1)/2))
 linarith only[mul_le_mul_of_nonneg_left hh h.positive,
  mul_le_mul_of_nonneg_left h.u (sub_nonneg.mpr hθ.lt.le),
  mul_le_mul_of_nonneg_left h.line hθ.pos.le]
theorem Mixed.np7 (h : Mixed S «X» α x 1 U L) (hθ : Slope θ) (hd : 0 ≤ D) :
  D*U ≤ α*((3*D/2)/a θ * jet θ S «X») := by
 have hh:=(div_le_iff₀ hθ.ap).mpr (show 3*D/2≤(3*D/2)/a θ*a θ by
  rw[div_mul_cancel₀ _ hθ.ap.ne'])
 have hh':=mul_le_mul_of_nonneg_left (h.static.pxf hθ)
  (show 0≤(3*D/2)/a θ by have:=hθ.ap;positivity)
 rw[←mul_assoc,div_mul_cancel₀ _ hθ.ap.ne'] at hh'
 linarith only[mul_le_mul_of_nonneg_left hh' h.positive,mul_le_mul_of_nonneg_left h.u hd]
def weight(B R l w:ℚ):=l*B+w*(R-B)
def factor(θ B R:ℚ):=max R (B/θ)
theorem sux{B R:ℚ}(hθ:Slope θ)(hb:0≤B)(hr:B≤R)
  (hl:l≤2*m)(hw:w≤2*n)(hm:n≤ m)(hn:0≤n)
  (hg:fee θ m n≤G):
  weight B R l w≤2*G*factor θ B R:=by
 have h₁:R≤factor θ B R:=le_max_left _ _
 have h₂:B≤factor θ B R*θ:=
  (div_le_iff₀ hθ.pos).mp (le_max_right _ _)
 have h₃:=mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr hm)
 have h₄:=mul_le_mul_of_nonneg_right h₁ hn
 have h₅:=mul_le_mul_of_nonneg_right hg ((hb.trans hr).trans h₁)
 unfold weight
 unfold fee at h₅
 linarith only[h₃,h₄,h₅,mul_le_mul_of_nonneg_right hl hb,
  mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr hr)]
theorem urv{B R:ℚ}(hb:0≤B)(hr:B≤R)
  (hl:l≤D)(hw:w≤θ*D):
  weight B R l w≤D*(B+θ*(R-B)):=by
 unfold weight
 linarith only[mul_le_mul_of_nonneg_right hl hb,
  mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr hr)]
end
end ahk.gc6
section
/- IrisPlaneDirectBox -/
section
namespace ahk.Plane
structure srL(x y j m n:ℚ):Prop where
 one:1≤y
 order:y≤x
 horizontal:x≤ m
 vertical:y≤n
 more:n≤ m
 size:j≤(x-y)*n+(y+1)*m
variable{x y j m n l w:ℚ}
theorem srL.fill(q:srL x y j m n)(hl:l+1=2*m)(hw:w+1=2*n):
  j+2*x*y<l*y+w*(x-y)+y^2+2*x+y:=by
 linarith only[q.size,q.one,mul_nonneg (sub_nonneg.mpr q.horizontal) (sub_nonneg.mpr q.one),
  mul_nonneg (sub_nonneg.mpr q.vertical) (sub_nonneg.mpr q.order),
  congrArg (· *y) hl,congrArg (· *(x-y)) hw]
theorem srL.narrow(q:srL x y j m n)(hl:l+1=2*m)(hw:w+x=l+1+y):
  j+2*x*y<l*y+w*(x-y)+y^2+2*x+y:=by
 have hx:=q.one.trans q.order
 linarith only[q.size,hx,mul_nonneg (sub_nonneg.mpr q.horizontal) (sub_nonneg.mpr hx),
  mul_nonneg (sub_nonneg.mpr q.more) (sub_nonneg.mpr q.order),
  congrArg (· *x) hl,congrArg (· *(x-y)) hw]
theorem srL.bio{x y j M N:ℕ}(q:srL x y j m n)
  (hM:(M:ℚ)=2*m)(hN:(N:ℚ)=2*n):
  ∃l w:ℕ,1≤l∧w≤l∧(l:ℚ)+1=2*m∧(w:ℚ)+1≤2*n∧ajh x y j l w:=by
 have hxy:y≤x:=by exact_mod_cast q.order
 have hx:2*x≤M:=by exact_mod_cast (show 2*(x:ℚ)≤M by linarith only[q.horizontal,hM])
 have hy:2*y≤N:=by exact_mod_cast (show 2*(y:ℚ)≤N by linarith only[q.vertical,hN])
 have hp:1≤y:=by exact_mod_cast q.one
 have hn:N≤M:=by exact_mod_cast (show(N:ℚ)≤M by linarith only[q.more,hM,hN])
 let l:=M-1
 let w:=min (N-1) (l+1+y-x)
 have hl:(l:ℚ)+1=2*m:=by rw[←hM];exact_mod_cast (show l+1=M by omega)
 have hw:(w:ℚ)+1≤2*n:=by rw[←hN];exact_mod_cast (show w+1≤N by omega)
 refine⟨l,w,by omega,by omega,hl,hw,by omega,by omega,?_⟩
 apply(Nat.cast_lt (α:=ℚ)).mp
 rw[Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_add,
  Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hxy,Nat.cast_pow,
  Nat.cast_mul,Nat.cast_ofNat]
 by_cases he:w+1=N
 · apply q.fill hl
   rw[←hN];exact_mod_cast he
 apply q.narrow hl
 exact_mod_cast (show w+x=l+1+y by omega)
end ahk.Plane
end
section
/- IrisGeoDirectLine -/
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace ahk.Geo
open Module Submodule baw baw.baA abk.Geometry ahk.Dual
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{J C:Ideal R}{F:R}{P:Phase}{s:K}
variable{G:a5j}{Γ t:Finset K}{h l w M N:ℕ}{x m n g η:ℚ}
theorem uro(ht:ujQ P h)(hc:Frame P η)
  (hm:n≤ m)(hn:0≤n)(hg:Plane.fee θ m n≤g)
  (hl:(l:ℚ)≤2*m)(hw:(w:ℚ)≤2*n):
  ((9920+h:ℕ):ℚ)*l+122920*w≤P.L₂*g:=by
 have hu:=gc6.sux (R:=122920+P.L₀) Dual.slope (Nat.cast_nonneg P.L₀)
  (by linarith) hl hw hm hn hg
 have hg':=hn.trans ((Dual.slope.gdq hm).trans hg)
 have hy:=mul_le_mul_of_nonneg_right ((Nat.cast_le (α:=ℚ)).mpr ht.value) (Nat.cast_nonneg l)
 unfold gc6.weight gc6.factor at hu
 linarith only[hu,hy,mul_le_mul_of_nonneg_right hc.high hg']
theorem m7O(hd:dim J≤1):mixed J [gdh]≤mixed J [frame 1 1]:=
 hJu (l:=[]) (by simp[hEW]) hd gdi (gdo ..)
  (uo0.trans (ujY le_rfl (by decide)))
theorem ste(hd:dim J≤1)(hl:(l:ℚ)+1=2*m)(hw:(w:ℚ)+1≤2*n):
  ((l:ℚ)-w)*mixed J [gdh]+w*mixed J [frame 1 1] ≤
   (2*m-2*n)*mixed J [gdh]+(2*n-1)*mixed J [frame 1 1]:=by
 linarith only[congrArg (· *mixed J [gdh]) hl,mul_nonneg (sub_nonneg.mpr hw)
  (sub_nonneg.mpr (m7O hd))]
theorem Flow.Branch.urt(q:Flow.Branch C F)(hp:C.IsPrime)
  (hs:gdy C 3)(hl:C≤J)(hj:J.IsPrime)(hd:dim J=1)
  (he:geN∈J)(hs':gdy J 3)(hu:gdy J 0)(hn:gdJ J<bb9)
  (hz:On G s J Γ)(pk:Packet G s t h)(ht:ujQ P h)(hΓ:Γ⊆t)
  (hc:Frame P η)(hg:Plane.fee θ m n≤g)(hM:(M:ℚ)=2*m)(hN:(N:ℚ)=2*n)
  (hb:Plane.srL (bbh F) (bbi F) (gdJ J) m n):
  a5d (P.L₂*g)*Γ.card ≤
   (2*m-2*n)*mixed J [gdh]+(2*n-1)*mixed J [frame 1 1]:=by
 obtain⟨A,hA,hy,hx,ha⟩:=q.over hp hs
 apply gd4 hj hd hs'
 intro E _ _ _ _ _ f hf
 apply gd4 (show(apx true J).IsPrime from hj.comap _)
  (gdT hj hd hs' true) (gdV hs' true)
 intro E' _ _ _ _ _ f' hf'
 have b:Plane.srL (Plane.total A) A.natDegree (finrank (Generic 1) E') m n:=by
  rw[hx,hy,←hf'.degree]
  exact⟨hb.one,hb.order,hb.horizontal,hb.vertical,hb.more,(gdK hj hd hs' true).trans hb.size⟩
 obtain⟨l,w,hl₀,hw₀,hl₁,hw₁,hfit⟩:=b.bio hM hN
 have hv:0<A.natDegree:=by exact_mod_cast (show(0:ℚ)<A.natDegree from lt_of_lt_of_le (by norm_num) b.one)
 have hr:=hfit.span hA (hf'.mMP (hl q.mem) q.free ha) hv (hf'.m7E he)
 have htop:afd f' l w= ⊤ := top_unique (hr.ge.trans (m7M f'))
 have hn₀:0≤n:=(Nat.cast_nonneg _).trans hb.vertical
 have hx:=uro (l:=l) (w:=w) ht hc hb.more hn₀ hg
  (by linarith only[hl₁]) (by linarith only[hw₁])
 have hs₀:=hf.m7I (d:=l) (w:=w) hf' htop
 simp only[gdD,ite_true] at hs₀
 have hbill:=hf.urc (w:=w) (d:=l) (x:=P.L₂*g) hd.le hu hz pk ht hΓ hn hw₀ hl₀ hx hs₀
 exact hbill.trans (ste hd.le hl₁ hw₁)
end ahk.Geo
end
end
/- IrisGeoDirectCut -/
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo
open Module Submodule baw baw.baA abk.Geometry ahk.Dual ahk.Height
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{J C:Ideal R}{F Q N D:R}{P:Phase}{s:K}
variable{a b x y:ℕ}{m n g η u l:ℚ}
theorem rY0(hp:C.IsPrime)(hd:dim C=2)(hs:gdy C 3):
  mixed C [S,S]=0:=by
 let:Infinite (Generic 1):=Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
 let J:=C.map (dIt fza Ω)
 have hm:=hE9 fza hp (rSQ hp hs)
 have hj:dim J≤1:=by
  rw[hd,Fintype.card_fin] at hm
  unfold J
  omega
 have he:=hJv (l:=[]) (by simp[hEW]) hj
  (ptD (Fin 4) (Generic 1)) 0
 rw[pow_zero,Nat.cast_zero,zero_mul] at he
 rw[rSS hp hs (l:=[S]) (by simpa[hEW] using geD) (by simp[hd]),
  List.map_cons,List.map_nil,rSI]
 exact he
structure sr0(C:Ideal R) (m n:ℚ):Prop where
 prime:C.IsPrime
 size:dim C=2
 seed:gdy C 3
 graph:geN∈C
 value:mixed C [gdh,S]≤n
 jets:mixed C [frame 2 2,S]≤2*m
 order:n≤ m
theorem sr0.lower(b:sr0 C m n):0≤mixed C [gdh,S]:=
 gdM ((show hEW [S] by simpa[hEW] using geD).cons gdi) b.size.le
theorem sr0.jet(b:sr0 C m n):mixed C [frame 1 1,S]≤ m:=by
 have hl:hEW [S]:=by simpa[hEW] using geD
 linarith only[b.jets,geM (Z₀:=C) hl b.size.le]
theorem sr0.bound(b:sr0 C m n)(p:rP6 Q N D x y a 0):
  mixed C [j4Q Ω Q,S]≤((x:ℚ)-y-1)*mixed C [gdh,S]+(y+1)*m:=by
 have hs:hEW [S]:=by simpa[hEW] using geD
 have hh:=p.bfK (Z₀:=C) hs b.size.le
 rw[rY0 b.prime b.size b.seed,Nat.cast_zero] at hh
 have hy:(1:ℚ)≤y:=by exact_mod_cast p.vertical
 linarith only[hh,b.jets,mul_le_mul_of_nonneg_left b.jet (sub_nonneg.mpr hy)]
theorem sr0.agx(b:sr0 C m n)(p:rP6 Q N D x y a 0):
  mixed C [j4Q Ω Q,S]≤((x:ℚ)-y)*n+(y+1)*m:=by
 have hxy:(y:ℚ)≤x:=by exact_mod_cast p.xy
 linarith only[b.bound p,b.lower,mul_le_mul_of_nonneg_left b.value (sub_nonneg.mpr hxy)]
theorem sr0.direct(b:sr0 C m n)(p:rP6 Q N D x y a 0)
  (hx:(x:ℚ)≤ m)(hy:(y:ℚ)≤n)
  (hn:Q∉C)(hj:J.IsPrime)(hd:dim J=1)(hl:C≤J)(hQ:Q∈J):
  Plane.srL x y (gdJ J) m n:=by
 have hs:hEW [S]:=by simpa[hEW] using geD
 exact⟨by exact_mod_cast p.vertical,by exact_mod_cast p.xy,hx,hy,b.order,
  (m7F b.prime b.size hn hj hd hl hQ hs rfl (m6V _) (m7W _)).trans (b.agx p)⟩
theorem sr0.low(b:sr0 C m n)(p:rP6 Q N D x 1 a 0)
  (hx:x≤6)(hg:Plane.fee θ m n≤g):
  mixed C [j4Q Ω Q,S]≤gbL g:=by
 have ht:=b.bound p
 rw[Nat.cast_one] at ht
 have h₁:=(rQq ((b.lower.trans b.value).trans ((Dual.slope.gdq b.order).trans hg)))
 have h₂:(x:ℚ)≤6:=by exact_mod_cast hx
 have h₃:=mul_le_mul_of_nonneg_right h₂ b.lower
 norm_num[Plane.fee,θ] at hg h₁
 linarith only[ht,h₁,h₂,h₃,hg,b.lower,b.value]
end ahk.Geo
end
end
end
/- IrisGeoDrop -/
section
noncomputable section
namespace ahk.Geo.Flow
open Module Finset MvPolynomial abk.Geometry baw baw.baA
open scoped Classical
variable{K ι σ:Type} [Field K][Fintype ι][Fintype σ]
local notation "A" => MvPolynomial ι K
local notation "B" => MvPolynomial σ K
variable{J:Ideal (MvPolynomial σ K)}
theorem sru[Infinite K](hj:J.IsPrime)(π:A →ₐ[K] B)
  (l:List (Submodule K A))(hl:hEW l)(hd:dim J≤l.length)
  (hq:dim (J.comap π)<l.length):mixed J (l.map (carry π))=0:=by
 let I:=J.comap π
 let:I.IsPrime:=hj.comap π
 let L:=FractionRing (B ⧸ J)
 let E:=FractionRing (A ⧸ I)
 let ψ:=(bb3 J).comp π
 have he:RingHom.ker ψ=I:=congrArg (fun Q:Ideal B=>Q.comap π) (bb6 J)
 let g:=Ideal.Quotient.liftₐ I ψ (fun x hx=>show x∈RingHom.ker ψ by rw[he];exact hx)
 have hg:Function.Injective g:=by
  apply(injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain⟨a,rfl⟩:=Ideal.Quotient.mk_surjective x
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (by rw[←he];exact hx)
 let u:E →ₐ[K] L:=IsFractionRing.liftAlgHom hg
 let:Algebra E L:=u.toRingHom.toAlgebra
 let:IsScalarTower K E L:=IsScalarTower.of_algebraMap_eq fun x=>(u.commutes x).symm
 have h:(bb3 J).comp π=rYG (bb3 I) L:=by
  apply AlgHom.ext
  intro x
  change ψ x=u (algebraMap (A ⧸ I) E (Ideal.Quotient.mk I x))
  rw[show u=IsFractionRing.liftAlgHom hg from rfl,IsFractionRing.liftAlgHom_apply,
   IsFractionRing.lift_algebraMap]
  rfl
 obtain⟨k,hk⟩:=horizontal (rYI I) h hl
  (by rw[bb6];exact hd) (by rw[bb6];exact hq.le)
 have hh:=hk k le_rfl
 rw[bb6,bb6,udL hl hq,mul_zero] at hh
 exact hh
theorem srE{J:Ideal (MvPolynomial σ K)} [Infinite K](hj:J.IsPrime)
  (hd:dim J≤2)(Q:MvPolynomial σ K):mixed J [j4Q K Q,j4Q K Q]=0:=by
 let π:MvPolynomial (Fin 1) K →ₐ[K] B:=aeval (fun _=>Q)
 let V:Submodule K (MvPolynomial (Fin 1) K):=j4Q K (MvPolynomial.X 0)
 have hV:amg V:=m6V _
 have hv:carry π V=j4Q K Q:=by
  unfold carry V j4Q
  rw[Submodule.map_span]
  simp only[Set.image_insert_eq,Set.image_singleton,AlgHom.toLinearMap_apply,map_one]
  rw[show π (MvPolynomial.X 0)=Q from aeval_X ..]
 have ht:dim (J.comap π)≤1:=by
  apply(ptc (bot_le: ⊥ ≤ J.comap π)).trans
  rw[pwB,Fintype.card_fin]
 have he:=sru hj π [V,V]
  ((show hEW [V] by simpa[hEW] using hV).cons hV) hd (by simp;omega)
 simpa only[List.map_cons,List.map_nil,hv] using he
end ahk.Geo.Flow
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.Flow
section
open MvPolynomial baw baw.baA abk.Geometry
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
local notation "v" => MvPolynomial.X
/- IrisGeoValueLaw -/
section
variable{J:Ideal R}{F Q:R}{H:Raw}{x a:ℕ}
theorem Branch.dOj(q:Branch J F)(hy:bbi F=0):
  bbh F=degreeOf 0 F:=by
 apply le_antisymm
 · apply Finset.sup_le
   intro m hm
   change m 0+m 1+m 2≤degreeOf 0 F
   rw[Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp hy.le m hm),
    Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp q.free.le m hm),add_zero,add_zero]
   exact degreeOf_le_iff.mp le_rfl m hm
 apply degreeOf_le_iff.mpr
 intro m hm
 exact le_trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  (show m 0+m 1+m 2≤bbh F from Finset.le_sup (f:=fsQ slots) hm)
theorem Branch.m9a(q:Branch J F)(hp:J.IsPrime)(hs:gdy J 3)
  (hy:bbi F=0):0<degreeOf 0 F:=by
 obtain⟨P,hP,hv,hx,_⟩:=q.over hp hs
 have he:=Polynomial.eq_C_of_natDegree_eq_zero (hv.trans hy)
 have hn:P.coeff 0≠0:=fun h=>hP.ne_zero (he.trans (by rw[h,map_zero]))
 have ht:=Plane.ukv hx.le hn
 have hh:(P.coeff 0).natDegree≠0:=by
  intro h₀
  have hu:=Polynomial.eq_C_of_natDegree_eq_zero h₀
  have hz:(P.coeff 0).coeff 0≠0:=fun h=>hn (hu.trans (by rw[h,map_zero]))
  apply hP.not_isUnit
  rw[he,hu]
  exact((isUnit_iff_ne_zero.mpr hz).map Polynomial.C).map Polynomial.C
 rw[←q.dOj hy]
 exact lt_of_lt_of_le (Nat.pos_of_ne_zero hh) (by simpa using ht)
theorem ajh.urL(h:ajh H x 0 a 0):
  pderiv 1 (bb4 (Flow.aaE H))=pderiv 0 (bb4 H):=by
 have hv:degreeOf 1 H=0:=
  Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr fun _ hm=>(h _ hm).2.1)
 have hv':degreeOf 1 (kff H)=0:=
  Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr fun _ hm=>(h _ (kgD H hm)).2.1)
 have hh:degreeOf 1 (pderiv 0 H)=0:=
  Nat.eq_zero_of_le_zero ((bb0 _ _ _).trans hv.le)
 have ht {P:Raw} (ha:degreeOf 1 P=0):pderiv 1 P=0:=
  pderiv_eq_zero_of_notMem_vars (fun hm=>mem_vars_iff_degreeOf_ne_zero.mp hm ha)
 rw[bb4,pderiv_map,Flow.aaE,map_add,ht hv',pderiv_mul,ht hh,pderiv_X,pderiv_map]
 simp
theorem ajh.urm(h:ajh H x 0 a 0)(hx:0<x):
  ajh H x 1 a 0∧ajh (Flow.aaE H) x 1 a 0:=by
 rw[←show min x (0+1)=1 from min_eq_right hx]
 exact⟨h.abi,h.aaE⟩
theorem Lift.urA(l:Lift F H)(q:Branch J F)
  (h:ajh H (bbh F) 0 a 0)(hy:bbi F=0)
  (hx:0<degreeOf 0 F)(hp:bbh F<bb9)(hd:F∣bb4 H):
  bb4 (Flow.aaE H)∉J:=by
 have hx':0<bbh F:=by rwa[q.dOj hy]
 have hb:=(h.urm hx').2
 have ht:degreeOf 4 (Flow.aaE H)=0:=
  Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr fun _ hm=>(hb _ hm).2.2.2.2)
 intro hm
 have hh:=(q.test _ ((bca 2 _).trans hb.free) ((bca 4 _).trans ht)).mp hm
 have hv:F∣pderiv 0 (bb4 H):=by
  rw[←h.urL]
  obtain⟨r,hr⟩:=hh
  have he:pderiv 1 F=0:=
   pderiv_eq_zero_of_notMem_vars (fun hx=>mem_vars_iff_degreeOf_ne_zero.mp hx hy)
  rw[hr,pderiv_mul,he,zero_mul,zero_add]
  exact dvd_mul_right ..
 obtain⟨c,hc,he⟩:=l.dS9 hd
 have h₁:degreeOf 0 (bb4 H)=degreeOf 0 F:=by
  rw[he,degreeOf_mul_eq (by simpa using hc) q.prime.ne_zero,degreeOf_C,zero_add]
 have h₀:pderiv 0 (bb4 H)≠0:=
  pderiv_ne_zero_of_natCast_ne_zero _ _ (by rw[h₁];exact nmx hx ((q.dOj hy).symm.trans_lt hp))
 have hu:=(syc 0 hv h₀).trans (degreeOf_pderiv_le_sub_one _ _)
 rw[h₁] at hu
 omega
end
/- IrisGeoDirectChoice -/
section
variable{J Z₀:Ideal R}{F Q U N D F':R}{H:Raw}{x y a n d:ℕ}
structure ure(J:Ideal R) (F Q:R):Prop where
 proper:Q∉J
 zeros:∀(G:a5j) (s z:K),aeval (point G s z) F=0→aeval (point G s z) Q=0
 kind:(bbi F=0∧0<bbh F∧Q∈aBV (bbh F) 1 (bbf F) 0) ∨
  ∃N D,rP6 Q N D (bbh F) (bbi F) (bbf F) 0
theorem Branch.urK(q:Branch J F)(hp:J.IsPrime)(hs:gdy J 3)
  (hy:bbi F=0)(hx:bbh F<bb9):∃Q,ure J F Q:=by
 have hu:=q.m9a hp hs hy
 have h₁:0<bbh F:=by rwa[q.dOj hy]
 obtain⟨H,l⟩:=h5o q.prime.ne_zero
 have hb:ajh H (bbh F) 0 (bbf F) 0:=by
  have hh:=l.fits q.free
  rw[hy,bbg,q.omitted] at hh
  exact hh
 by_cases hh:bb4 H∈J
 · have he:degreeOf 4 H=0:=
    Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr (fun _ hm=>(hb _ hm).2.2.2.2))
   have hd:=(q.test _ ((bca 2 H).trans hb.free) ((bca 4 H).trans he)).mp hh
   refine⟨_,l.urA q hb hy hu hx hd,?_,.inl ⟨hy,h₁,(hb.urm h₁).2.occurs⟩⟩
   intro G s z hf
   have hv:pderiv 1 H=0:=pderiv_eq_zero_of_notMem_vars fun hi=>
    mem_vars_iff_degreeOf_ne_zero.mp hi (Nat.eq_zero_of_le_zero
     (degreeOf_le_iff.mpr fun _ hm=>(hb _ hm).2.1))
   have hd':aaE H=move H:=by rw[move,slope,hv,mul_zero,mul_zero,add_zero]
   rw[hd',h5A,qsf _ _ _ _ hb.free,l.zeros G s z hf,mCD,map_zero]
 exact⟨_,hh,fun G s z hf=>by rw[h5A,l.zeros G s z hf,map_zero],
  .inl ⟨hy,h₁,(hb.urm h₁).1.occurs⟩⟩
theorem Branch.choice(b:Branch J F')(hp:J.IsPrime)(hs:gdy J 3)
  (h:v 3^n-v 4∈J)(q:baC Z₀ F d)(hl:Z₀≤J)
  (hx:bbh F'<bb9)(hre:bbf F<n)
  (ha:0<bbi F→ ∃Q N D,pud Z₀ F Q N D∧Q∉J):
  ∃U,ure J F' U:=by
 by_cases hy:bbi F'=0
 · exact b.urK hp hs hy hx
 have hh:0<bbi F:=
  (Nat.pos_of_ne_zero hy).trans_le (b.gxn h q hl hre).2
 obtain⟨Q,N,D,hq,hn⟩:=ha hh
 obtain⟨U,N',D',hu,hu',he⟩:=b.successor h q hl hq hn (Nat.pos_of_ne_zero hy)
 exact⟨U,hu,he,.inr ⟨N',D',hu'⟩⟩
theorem urC(F:R)(n:ℕ):bbf (put Ω n F)≤bbf F+n*bbg F:=by
 apply degreeOf_le_iff.mpr
 intro m hm
 obtain⟨a,ha,rfl⟩:=urE _ _ hm
 have hs:a 3≤bbf F:=degreeOf_le_iff.mp le_rfl _ ha
 have ht:a 4≤bbg F:=degreeOf_le_iff.mp le_rfl _ ha
 simpa[urG] using Nat.add_le_add hs (Nat.mul_le_mul_left n ht)
theorem Branch.sBX(b:Branch J F')(h:v 3^n-v 4∈J)
  (q:baC Z₀ F d)(hl:Z₀≤J)(ha:bbf F<n):
  bbf F'≤bbf F+n*bbg F:=
 (syc 3 (b.specializes h (hl q.mem) q.free) (urD q.prime.ne_zero ha)).trans (urC ..)
end
end
/- IrisGeoDirectWidth -/
section
open Module Submodule baw baw.baA abk.Geometry ahk.Height
variable{A B:System}{C:Ideal R}{F Q:R}{a x y:ℚ}
theorem gdW(ha:amg A):hEW [A]:=by simpa[hEW] using ha
theorem geT(hd:dim C≤2)(ha:amg A)(hb:amg B):mixed C [A,B]=mixed C [B,A]:=
 ptn ((gdW hb).cons ha) hd (List.Perm.swap _ _ _)
theorem gdr(hd:dim C≤2)(ha:amg A)(hb:amg B):0≤mixed C [A,B]:=
 gdM ((gdW hb).cons ha) hd
theorem t8e(hd:dim C≤2)(ha:amg A):
  mixed C [gdh,A]≤mixed C [frame 1 1,A]:=
 hJu (gdW ha) hd gdi (gdo ..)
  (uo0.trans (ujY le_rfl (by decide)))
theorem urJ{x y a b:ℕ}(hd:dim C≤2)(ha:amg A)(hxy:y≤x)
  (hq:Q∈aBV x y a b):
  mixed C [j4Q Ω Q,A] ≤
   ((x:ℚ)-y)*mixed C [gdh,A]+y*mixed C [frame 1 1,A] +
    (a*mixed C [S,A]+b*mixed C [T,A]):=by
 have h:j4Q Ω Q≤aBV x y a b:=by
  apply Submodule.span_le.mpr
  intro z hz
  rcases Set.mem_insert_iff.mp hz with rfl|hz
  · exact(gdZ ..).1
  rw[Set.mem_singleton_iff] at hz
  exact hz.symm ▸ hq
 rw[←rQM (gdW ha) hd hxy]
 exact hJu (gdW ha) hd (m6V _) (gdZ ..) h
theorem ure.upper(q:ure C F Q)(hp:C.IsPrime)(hd:dim C≤2)
  (ha:(bbf F:ℚ)≤a)(hy:(bbi F:ℚ)≤y):
  mixed C [j4Q Ω Q,gdh] ≤
   ((y+1)/2)*mixed C [frame 2 2,gdh]+a*mixed C [gdh,S]:=by
 have hz:mixed C [gdh,gdh]=0:=srE hp hd (MvPolynomial.X 0)
 have hs:=mul_le_mul_of_nonneg_right ha (gdr hd geD gdi)
 have hh:=geM (Z₀:=C) (gdW gdi) hd
 have hx:=mul_le_mul_of_nonneg_right hy (gdr hd (gdo 2 2) gdi)
 rw[geT hd gdi geD]
 rcases q.kind with ⟨hy',hx',hc⟩ | ⟨N,D,hc⟩
 · have he:=urJ hd gdi hx' hc
   rw[hz,Nat.cast_one,Nat.cast_zero] at he
   rw[hy',Nat.cast_zero] at hx
   linarith only[hs,hh,hx,he]
 have he:=hc.bfK (gdW gdi) hd
 have h₁:(1:ℚ)≤bbi F:=by exact_mod_cast hc.vertical
 rw[hz,Nat.cast_zero] at he
 linarith only[hs,hx,he,mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr h₁)]
theorem ure.second(q:ure C F Q)(hd:dim C≤2)
  (ha:(bbf F:ℚ)≤a)(hx:(bbh F:ℚ)≤x):
  mixed C [j4Q Ω Q,frame 1 1]≤mixed C [frame 2 2,frame 1 1] +
   (x-1)*mixed C [frame 1 1,frame 1 1]+a*mixed C [frame 1 1,S]:=by
 have hs:=mul_le_mul_of_nonneg_right ha (gdr hd geD (gdo 1 1))
 have hh:=geM (Z₀:=C) (gdW (gdo 1 1)) hd
 have hz:=gdr hd gdi (gdo 1 1)
 have hv:=t8e hd (gdo 1 1)
 have hx':=mul_le_mul_of_nonneg_right hx (hz.trans hv)
 rw[geT hd (gdo ..) geD]
 rcases q.kind with ⟨_,hu,hc⟩ | ⟨N,D,hc⟩
 · have he:=urJ hd (gdo 1 1) hu hc
   rw[Nat.cast_one,Nat.cast_zero] at he
   have h₁:(1:ℚ)≤bbh F:=by exact_mod_cast hu
   linarith only[he,hs,hh,hx',hz,hv,mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr h₁)]
 have he:=hc.bfK (gdW (gdo 1 1)) hd
 have h₁:(bbi F:ℚ)≤bbh F:=by exact_mod_cast hc.xy
 rw[Nat.cast_zero] at he
 linarith only[he,hs,hx',hz,mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr h₁)]
end
/- IrisGeoDirectScalar -/
section
open Module Submodule MvPolynomial baw baw.baA abk.Geometry ahk.Dual
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open Plane (sxy suC Triple)
local notation "v" => MvPolynomial.X
local notation "Biv" => Polynomial (Polynomial (Generic 1))
local notation "Quad" => MvPolynomial (Fin 4) (Generic 1)
local notation "toFour" => (rename Fin.castSucc : Triple (Generic 1) →ₐ[Generic 1] Quad)
variable{J C:Ideal R}{F Q:R}{P:Phase}{s:K}
variable{G:a5j}{Γ t:Finset K}{h d:ℕ}{x m n g η D:ℚ}
theorem Branch.swK{E:Type} [Field E][Algebra Ω E][Algebra (Generic 1) E]
  [IsScalarTower Ω (Generic 1) E]{f:R →ₐ[Ω] E}(q:Branch C F)
  (hp:C.IsPrime)(hs:gdy C 3)(hy:bbi F=0)(hl:C≤J)(hf:Fibre J f):
  (minpoly (Generic 1) (f (v 0))).natDegree≤bbh F:=by
 obtain⟨A,hA,hv,hu,ha⟩:=q.over hp hs
 have he:((lFr f).comp (toFour)).comp (suC (Generic 1)) =
   Polynomial.aevalAeval (f (v 0)) (f (v 1)):=by
  apply(Polynomial.aevalAevalEquiv (Generic 1) E).symm.injective
  simp only[Polynomial.aevalAevalEquiv_symm_apply,AlgHom.comp_apply,suC,
   Polynomial.aevalAeval_X,Polynomial.aevalAeval_Y,rename_X,lFr,aeval_X]
  rfl
 have hv₀:Polynomial.aevalAeval (f (v 0)) (f (v 1)) A=0:=by
  rw[←he,AlgHom.comp_apply,AlgHom.comp_apply,ha,hf.read,←hf.acv]
  exact hl q.mem
 have hz:=Polynomial.eq_C_of_natDegree_eq_zero (hv.trans hy)
 have hn:A.coeff 0≠0:=fun h₀=>hA.ne_zero (hz.trans (by rw[h₀,map_zero]))
 rw[hz,Polynomial.aevalAeval_C] at hv₀
 have ht:=Plane.ukv hu.le hn
 exact(Polynomial.natDegree_le_of_dvd (minpoly.dvd _ _ hv₀) hn).trans (by simpa using ht)
theorem Branch.urH(q:Branch C F)(hp:C.IsPrime)
  (hs:gdy C 3)(hy:bbi F=0)(hl:C≤J)(hj:J.IsPrime)(hd:dim J=1)
  (hs':gdy J 3)(hu:gdy J 0)(hn:gdJ J<bb9)
  (hz:On G s J Γ)(pk:Packet G s t h)(ht:ujQ P h)(hΓ:Γ⊆t)
  (hx:((9920+h:ℕ):ℚ)*bbh F≤x)(hm:(bbh F:ℚ)≤D):
  a5d x*Γ.card≤D*mixed J [gdh]:=by
 apply gd4 hj hd hs'
 intro E _ _ _ _ _ f hf
 have hv:1≤bbh F:=by rw[q.dOj hy];exact q.m9a hp hs hy
 exact(hf.urd hd.le hu hz pk ht hΓ hn hv hx
  ((q.swK hp hs hy hl hf).trans (Nat.le_succ _))).trans
  (mul_le_mul_of_nonneg_right hm (gdM (gdW gdi) hd.le))
theorem urn(hj:J.IsPrime)(hd:dim J=1)(hs':gdy J 3)
  (hu:gdy J 0)(hn:gdJ J<bb9)(hz:On G s J Γ)
  (pk:Packet G s t h)(ht:ujQ P h)(hΓ:Γ⊆t)
  (hD:2≤D)(hj':gdJ J≤D):
  a5d (P.L₀*D)*Γ.card≤(D-1)*mixed J [gdh]:=by
 apply gd4 hj hd hs'
 intro E _ _ _ _ _ f hf
 have h₁:1≤ ⌊D-1⌋₊ := Nat.le_floor (by push_cast;linarith only[hD])
 have h₂:=Nat.floor_le (by linarith only[hD]:0≤D-1)
 have hx:((9920+h:ℕ):ℚ)*⌊D-1⌋₊ ≤ P.L₀*D:=
  mul_le_mul (Nat.cast_le.mpr ht.value) (by linarith only[h₂]) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
 rw[hf.degree] at hj'
 have h₃:finrank (Generic 1) E≤ ⌊D-1⌋₊+1:=by
  apply Nat.sub_le_iff_le_add.mp
  apply Nat.le_floor
  rw[Nat.cast_sub (Module.finrank_pos (R:=Generic 1) (M:=E)),Nat.cast_one]
  linarith only[hj']
 exact(hf.urd hd.le hu hz pk ht hΓ hn h₁ hx ((minpoly.natDegree_le _).trans h₃)).trans
  (mul_le_mul_of_nonneg_right h₂ (gdM (gdW gdi) hd.le))
end
/- IrisGeoDirectSpan -/
section
open Module Submodule MvPolynomial baw baw.baA abk.Geometry ahk.Dual ahk.Height
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{J C:Ideal R}{F Q:R}{P:Phase}{s:K}
variable{G:a5j}{Γ t:Finset K}{h d:ℕ}{x y m n g η D:ℚ}
structure gc5(C:Ideal R) (F Q:R) (m n:ℚ):Prop extends sr0 C m n where
 branch:Branch C F
 cut:ure C F Q
 width:(bbh F:ℚ)≤ m
 height:(bbi F:ℚ)≤n
 limit:m≤20000
theorem ure.seed(q:ure C F Q)(hp:C.IsPrime)(hd:dim C=2)
  (hs:gdy C 3)(hx:(bbh F:ℚ)≤x)(hy:(bbi F:ℚ)≤y):
  mixed C [j4Q Ω Q,S] ≤
   x*mixed C [gdh,S]+((y+1)/2)*mixed C [frame 2 2,S]:=by
 have hs':=gdr hd.le gdi geD
 have hm:=gdr hd.le (gdo 2 2) geD
 have hh:=geM (Z₀:=C) (gdW geD) hd.le
 have hu:=mul_le_mul_of_nonneg_right hx hs'
 have hv:=mul_le_mul_of_nonneg_right hy hm
 rcases q.kind with ⟨hy',hx',hc⟩ | ⟨N,D,hc⟩
 · have he:=urJ hd.le geD hx' hc
   rw[rY0 hp hd hs,Nat.cast_one,Nat.cast_zero] at he
   rw[hy',Nat.cast_zero] at hv
   linarith only[he,hh,hu,hv,hs']
 have he:=hc.bfK (gdW geD) hd.le
 have h₁:(1:ℚ)≤bbi F:=by exact_mod_cast hc.vertical
 rw[rY0 hp hd hs,Nat.cast_zero] at he
 linarith only[he,hu,hv,mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr h₁),
  mul_nonneg (show 0≤(bbi F:ℚ)+1 by positivity) hs']
theorem gc5.urf(b:gc5 C F Q m n):
  mixed C [j4Q Ω Q,S]≤ m*(2*m+1):=by
 have hp:=(Nat.cast_nonneg _).trans b.width
 have hh:=b.cut.seed b.prime b.size b.seed b.width (b.height.trans b.order)
 linarith only[hh,mul_le_mul_of_nonneg_left (b.value.trans b.order) hp,
  mul_le_mul_of_nonneg_left b.jets (show 0≤ m+1 by linarith only[hp])]
theorem gc5.small(b:gc5 C F Q m n)(hj:J.IsPrime)(hd:dim J=1)
  (hl:C≤J)(hq:Q∈J):gdJ J<bb9:=by
 have hh:=m7F b.prime b.size b.cut.proper hj hd hl hq (gdW geD) rfl
  (m6V _) (m7W _)
 refine(hh.trans b.urf).trans_lt ?_
 have hm:=b.limit
 have hp:=(Nat.cast_nonneg _).trans b.width
 have hz:(20000:ℚ)*(2*20000+1)<bb9:=by norm_num[bb9]
 exact lt_of_le_of_lt (mul_le_mul hm (by linarith only[hm])
  (by linarith only[hp]) (by norm_num)) hz
theorem gc5.min(b:gc5 C F Q m n):1≤ m:=by
 apply le_trans _ b.width
 rcases b.cut.kind with ⟨_,hx,_⟩ | ⟨_,_,h⟩
 · exact_mod_cast hx
 exact_mod_cast h.vertical.trans_le h.xy
theorem gc5.uru(b:gc5 C F Q m n)(hj:J.IsPrime)(hd:dim J=1)
  (hl:C≤J)(hq:Q∈J)(hs:gdy J 3)(hu:gdy J 0)
  (hz:On G s J Γ)(pk:Packet G s t h)(ht:ujQ P h)(hΓ:Γ⊆t)
  (hg:Plane.fee θ m n≤g)(hx:bbh F≤6)(hy:bbi F≤1):
  a5d (P.L₀*gbL g)*Γ.card≤(gbL g-1)*mixed J [gdh]:=by
 have hD:10≤gbL g:=le_max_left _ _
 have hn:=b.small hj hd hl hq
 rcases b.cut.kind with ⟨hy',_,_⟩ | ⟨N,D,hc⟩
 · have hx':(bbh F:ℚ)≤6:=by exact_mod_cast hx
   exact b.branch.urH b.prime b.seed hy' hl hj hd hs hu hn hz pk ht hΓ
    (mul_le_mul (Nat.cast_le.mpr ht.value) (by linarith only[hx',hD])
     (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by linarith only[hx',hD])
 have h₁:bbi F=1:=le_antisymm hy hc.vertical
 rw[h₁] at hc
 exact urn hj hd hs hu hn hz pk ht hΓ (by linarith only[hD])
  ((m7F b.prime b.size b.cut.proper hj hd hl hq (gdW geD) rfl
   (m6V _) (m7W _)).trans (b.low hc hx hg))
end
end ahk.Geo.Flow
end
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
/- IrisGeoDirectFare -/
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.Flow
section
open Module Submodule baw baw.baA abk.Geometry ahk.Dual
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{J C:Ideal R}{F Q:R}{P:Phase}{s:K}
variable{G:a5j}{Γ t:Finset K}{h x y M N:ℕ}{m n g η D k u l:ℚ}
inductive dFG(P:Phase) (m n g:ℚ) (x y:ℕ):ℚ→ℚ→ℚ→ Prop
 | high (hn:1≤n) (M N:ℕ) (hm:(M:ℚ)=2*m) (hv:(N:ℚ)=2*n):
  dFG P m n g x y (P.L₂*g) (2*m-2*n) (2*n-1)
 | scalar (hn:n=0) (hm:2≤ m):
  dFG P m n g x y (P.L₂*g) m (1/8)
 | low (hx:x≤6) (hy:y≤1):
  dFG P m n g x y (P.L₀*gbL g) (gbL g-1) (1/8)
theorem dFG.dSc(q:dFG P m n g x y k u l)(hm:n≤ m)(hg:0≤g):
  0≤k∧0≤u∧1/8≤l:=by
 cases q with
 | high hn _ _ _ _=>
  exact⟨by positivity,by linarith only[hm],by linarith only[hn]⟩
 | scalar _ h=>exact⟨by positivity,by linarith only[h],le_rfl⟩
 | low _ _=>
  have hh:10≤gbL g:=le_max_left _ _
  exact⟨mul_nonneg (Nat.cast_nonneg _) (by linarith only[hh]),by linarith only[hh],le_rfl⟩
theorem gc5.usb(b:gc5 C F Q m n)(hj:J.IsPrime)(hd:dim J=1)
  (hl:C≤J)(hq:Q∈J)(hs:gdy J 3)(hu:gdy J 0)
  (hz:On G s J Γ)(pk:Packet G s t h)(ht:ujQ P h)(hΓ:Γ⊆t)
  (hc:Frame P η)(hg:Plane.fee θ m n≤g)(hy:bbi F=0):
  a5d (P.L₂*g)*Γ.card≤ m*mixed J [gdh]:=by
 have hs₁:0≤ m:=le_trans (by norm_num) b.min
 have hs₂:=(Nat.cast_nonneg _).trans b.height
 have hh:=uro (l:=bbh F) (w:=0) ht hc b.order hs₂ hg
  (by linarith only[b.width,hs₁]) (by push_cast;linarith only[hs₂])
 rw[Nat.cast_zero,mul_zero,add_zero] at hh
 exact b.branch.urH b.prime b.seed hy hl hj hd hs hu (b.small hj hd hl hq)
  hz pk ht hΓ hh b.width
theorem gc5.horizontal(b:gc5 C F Q m n)(hj:J.IsPrime)(hd:dim J=1)
  (hl:C≤J)(hq:Q∈J)(hs:gdy J 3)(hu:gdy J 0)
  (hz:On G s J Γ)(pk:Packet G s t h)(ht:ujQ P h)(hΓ:Γ⊆t)
  (hc:Frame P η)(hg:Plane.fee θ m n≤g)
  (hx:bbh F≤x)(hy:bbi F≤y)(q:dFG P m n g x y k u l):
  a5d k*Γ.card≤u*mixed J [gdh]+l*mixed J [frame 1 1]:=by
 have h₀:=gdM (gdW gdi) hd.le
 have h₁:=h₀.trans (m7O hd.le)
 cases q with
 | low hx' hy'=>
  exact(b.uru hj hd hl hq hs hu hz pk ht hΓ hg (hx.trans hx') (hy.trans hy')).trans
   (le_add_of_nonneg_right (mul_nonneg (by norm_num) h₁))
 | scalar hn _=>
  have hv:bbi F=0:=Nat.eq_zero_of_le_zero
   (by exact_mod_cast b.height.trans_eq hn)
  exact(b.usb hj hd hl hq hs hu hz pk ht hΓ hc hg hv).trans
   (le_add_of_nonneg_right (mul_nonneg (by norm_num) h₁))
 | high hn M N hM hN=>
  rcases b.cut.kind with ⟨hv,_,_⟩ | ⟨a,d,hp⟩
  · apply(b.usb hj hd hl hq hs hu hz pk ht hΓ hc hg hv).trans
    linarith only[mul_nonneg (sub_nonneg.mpr b.min) h₀,mul_le_mul_of_nonneg_left
     (m7O hd.le) (show 0≤2*n-1 by linarith only[hn])]
  exact b.branch.urt b.prime b.seed hl hj hd (hl b.graph) hs hu (b.small hj hd hl hq)
   hz pk ht hΓ hc hg hM hN (b.direct hp b.width b.height b.cut.proper hj hd hl hq)
end
/- IrisGeoDirectSum -/
section
open Module Submodule baw baw.baA abk.Geometry ahk.Dual ahk.Height
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open MvPolynomial (aeval)
variable{J C Z₀:Ideal R}{L:List (Ideal R)}{F Q:R}{P:Phase}{s:K}
variable{G:a5j}{Γ t:Finset K}{h x y:ℕ}{m n g η k u l:ℚ}
def Clear(Z₀:Ideal R)(G:a5j)(s:K)(Γ:Finset K):Prop:=
 ∀J:Ideal R,J.IsPrime→dim J=1→Z₀≤J→ ¬ gdy J 3→ geN∈J →
  ∀z∈Γ,sr8 G s J z→ gdy J 0∨gdy J 1
theorem Clear.weaken(q:Clear Z₀ G s Γ)(hl:Z₀≤C){Γ':Finset K}(hs:Γ'⊆Γ):
  Clear C G s Γ':=
 fun J hp hd hj hn h z hz=>q J hp hd (hl.trans hj) hn h z (hs hz)
theorem Clear.vertical(q:Clear C G s Γ)(hj:J.IsPrime)(hd:dim J=1)(hl:C≤J)
  (he:geN∈J)(hs:¬ gdy J 3)(hz:On G s J Γ):
  (Γ.card:ℚ)≤mixed J [frame 1 1]:=by
 rcases Γ.eq_empty_or_nonempty with h|⟨z,hz'⟩
 · rw[h,Finset.card_empty,Nat.cast_zero]
   exact gdM (gdW (gdo ..)) hd.le
 obtain⟨c,hc⟩:=not_forall_not.mp hs
 have eq (a:K) (ha:a∈Γ):point G s a 3=c:=by
  have hh:=hz a ha _ hc
  simpa only[map_sub,MvPolynomial.aeval_X,MvPolynomial.aeval_C,sub_eq_zero,
   Algebra.algebraMap_self_apply] using hh
 have hi:∃i,gdy J i∧MvPolynomial.X i∈frame 1 1:=by
  rcases q J hj hd hl hs he z hz' (hz z hz') with hu|hv
  · exact⟨0,hu,by simpa only[pow_one,pow_zero,mul_one] using!
     (st0 (d:=1) (w:=1) (a:=1) (b:=0) (c:=0) Dp Dp)⟩
  exact⟨1,hv,by simpa only[pow_one,pow_zero,mul_one,one_mul] using!
    (st0 (d:=1) (w:=1) (a:=0) (b:=1) (c:=0) Dp Dp)⟩
 obtain⟨i,hi,hm⟩:=hi
 apply ska hj hd.le (gdo ..) (hi (point G s z i)) _ (sv6 G s) hz
 · intro a ha
   have hh:a=z:=npV G s ((eq a ha).trans (eq z hz').symm)
   simp[hh]
 apply sub_mem hm
 rw[show MvPolynomial.C _=algebraMap Ω R _ from rfl,Algebra.algebraMap_eq_smul_one]
 exact smul_mem _ _ (gdo 1 1).1
theorem m7V(h:Divisor C Q 1 L)(hd:dim C=2)
  (hu:0≤u)(hl:0≤l)(hk:0≤k):
  (L.map (fun J=>u*mixed J [gdh]+l*mixed J [frame 1 1]+k*gdJ J)).sum ≤
   u*mixed C [j4Q Ω Q,gdh]+l*mixed C [j4Q Ω Q,frame 1 1]+k*mixed C [j4Q Ω Q,S]:=by
 have he (s:List (Ideal R)):
   (s.map (fun J=>u*mixed J [gdh]+l*mixed J [frame 1 1]+k*gdJ J)).sum =
    u*(s.map (fun J=>mixed J [gdh])).sum+l*(s.map (fun J=>mixed J [frame 1 1])).sum+
     k*(s.map (fun J=>mixed J [S])).sum:=by
  induction s with
  | nil=>simp
  | cons a s ih=>
   simp only[List.map_cons,List.sum_cons,ih]
   unfold gdJ
   ring
 rw[he]
 have hm {A:System} (ha:amg A):=
  h.ptj [A] (j4Q Ω Q) (gdW ha) rfl (m6V _) (m7W _)
 exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hm gdi) hu)
  (mul_le_mul_of_nonneg_left (hm (gdo ..)) hl)) (mul_le_mul_of_nonneg_left (hm geD) hk)
theorem m7R(k:ℚ):a5d k≤1/8:=
 (show a5d k≤10/89 from min_le_left _ _).trans (by norm_num)
theorem gc5.sum(b:gc5 C F Q m n)(hz:On G s C Γ)(pk:Packet G s t h)
  (ht:ujQ P h)(hΓ:Γ⊆t)(hr:Clear C G s Γ)(hc:Frame P η)
  (hg:Plane.fee θ m n≤g)(hx:bbh F≤x)(hy:bbi F≤y)
  (q:dFG P m n g x y k u l):
  a5d k*Γ.card≤u*mixed C [j4Q Ω Q,gdh]+l*mixed C [j4Q Ω Q,frame 1 1]+
   a5d k*mixed C [j4Q Ω Q,S]:=by
 obtain⟨L,hL⟩:=gds b.prime b.cut.proper (show dim C=1+1 from b.size)
 have h₀:=q.dSc b.order ((b.lower.trans b.value).trans ((Dual.slope.gdq b.order).trans hg))
 have hl₀:=(m7R k).trans h₀.2.2
 have hl₁:=(m7S k).trans hl₀
 apply le_trans _ (m7V hL b.size h₀.2.1 hl₁ (m7S k))
 apply ggx hL b.prime b.size b.cut.proper hz
  (fun z hz'=>b.cut.zeros _ _ _ (hz z hz' _ b.branch.mem)) (m7S k)
 intro J hj Γ' hsub h'
 obtain⟨hJ,hl,hf,hj'⟩:=hL.has J hj
 have hu:=gdM (gdW gdi) hj'.le
 have hv:=hu.trans (m7O hj'.le)
 have hs:=mul_nonneg (m7S k) (ggN hj'.le)
 by_cases h₃:gdy J 3
 · by_cases h₁:gdy J 0
   · exact(b.horizontal hJ hj' hl hf h₃ h₁ h' pk ht (hsub.trans hΓ) hc hg hx hy q).trans
      (le_add_of_nonneg_right hs)
   have hh:=umk h' h₁ pk ht (hsub.trans hΓ)
   exact(mul_le_mul_of_nonneg_left (hh.trans (hGK hJ hj' h₃)) (m7S k)).trans
    (le_add_of_nonneg_left (add_nonneg (mul_nonneg h₀.2.1 hu) (mul_nonneg hl₁ hv)))
 have hh:=(hr.weaken le_rfl hsub).vertical hJ hj' hl (hl b.graph) h₃ h'
 exact(mul_le_mul hl₀ hh (Nat.cast_nonneg _) hl₁).trans
  ((le_add_of_nonneg_left (mul_nonneg h₀.2.1 hu)).trans (le_add_of_nonneg_right hs))
end
/- IrisGeoDirectCharge -/
section
open Module Submodule baw baw.baA abk.Geometry ahk.Dual
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{C:Ideal R}{F Q:R}{P:Phase}{s:K}
variable{G:a5j}{Γ t:Finset K}{h x y:ℕ}{m n g η k u l a w:ℚ}
local notation "U" => gdh
local notation "B₁" => frame 1 1
local notation "B₂" => frame 2 2
abbrev Measure:=System→ System→ℚ
def row(x y a k u l w:ℚ)(μ:Measure):=
 u*(((y+1)/2)*μ B₂ U+a*μ U S) +
  l*(μ B₂ B₁+(x-1)*μ B₁ B₁+a*μ B₁ S) +
  a5d k*(x*μ U S+((y+1)/2)*μ B₂ S+w*μ B₂ S)
def area(C:Ideal R):Measure:=fun A B=>mixed C [A,B]
theorem ur8{x y:ℚ}{μ ν:Measure}(hx:1≤x)(hy:0≤y)(ha:0≤a)
  (hu:0≤u)(hl:0≤l)(hw:0≤w)
  (hle:∀A B:System,amg A→amg B→μ A B≤ν A B):
  row x y a k u l w μ≤row x y a k u l w ν:=by
 have hx':0≤x:=le_trans (by norm_num) hx
 have hy':0≤(y+1)/2:=by positivity
 have hk:=m7S k
 have hz:=sub_nonneg.mpr hx
 unfold row
 gcongr<;>apply hle<;>first | exact gdi | exact geD | exact gdo ..
theorem row_add{x y:ℚ}(μ ν:Measure):
  row x y a k u l w (fun A B=>μ A B+ν A B)=row x y a k u l w μ+row x y a k u l w ν:=by
 unfold row;ring
theorem ur7{x y:ℚ}(L:List (Ideal R)):
  (L.map (fun C=>row x y a k u l w (area C))).sum =
   row x y a k u l w (fun A B=>(L.map (fun C=>mixed C [A,B])).sum):=by
 induction L with
 | nil=>simp[row]
 | cons C L ih=>
  simp only[List.map_cons,List.sum_cons,ih]
  exact(row_add (area C) (fun A B=>(L.map (fun J=>mixed J [A,B])).sum)).symm
theorem m7U{x y:ℚ}(hd:dim C≤2)(hx:1≤x)(hy:0≤y)
  (ha:0≤a)(hu:0≤u)(hl:0≤l)(hw:0≤w):
  l*mixed C [B₂,B₁]+a5d k*(w*mixed C [B₂,S])≤row x y a k u l w (area C):=by
 have hx':0≤x:=le_trans (by norm_num) hx
 have hy':0≤(y+1)/2:=by positivity
 have hh:=gdr hd (gdo 2 2) gdi
 have hz:=gdr hd gdi geD
 have ht:=gdr hd (gdo 1 1) (gdo 1 1)
 have hs:=gdr hd (gdo 1 1) geD
 have hm:=gdr hd (gdo 2 2) geD
 have hn:=sub_nonneg.mpr hx
 unfold row area
 apply add_le_add
 · exact(mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right (mul_nonneg hn ht)).trans (le_add_of_nonneg_right
     (mul_nonneg ha hs))) hl).trans (le_add_of_nonneg_left (by positivity))
 exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (m7S _)
theorem gc5.charge(b:gc5 C F Q m n)(hz:On G s C Γ)(pk:Packet G s t h)
  (ht:ujQ P h)(hΓ:Γ⊆t)(hr:Clear C G s Γ)(hc:Frame P η)
  (hg:Plane.fee θ m n≤g)(hx:bbh F≤x)(hy:bbi F≤y)
  (q:dFG P m n g x y k u l)(ha:(bbf F:ℚ)≤a)(hw:0≤w):
  a5d k*Γ.card≤row x y a k u l w (area C):=by
 have h₀:=q.dSc b.order ((b.lower.trans b.value).trans ((Dual.slope.gdq b.order).trans hg))
 apply(b.sum hz pk ht hΓ hr hc hg hx hy q).trans
 apply add_le_add
 · exact add_le_add
    (mul_le_mul_of_nonneg_left (b.cut.upper b.prime b.size.le ha (Nat.cast_le.mpr hy)) h₀.2.1)
    (mul_le_mul_of_nonneg_left (b.cut.second b.size.le ha (Nat.cast_le.mpr hx))
     (le_trans (by norm_num) h₀.2.2))
 exact mul_le_mul_of_nonneg_left ((b.cut.seed b.prime b.size b.seed
  (Nat.cast_le.mpr hx) (Nat.cast_le.mpr hy)).trans (le_add_of_nonneg_right
   (mul_nonneg hw (gdr b.size.le (gdo ..) geD)))) (m7S k)
end
/- IrisGeoDirectGraph -/
section
open Module Submodule baw baw.baA abk.Geometry ahk.Dual ahk.Height
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{C Z₀:Ideal R}{L:List (Ideal R)}{A B D:System}{s:K}{G:a5j}
variable{Γ:Finset K}{x y m n g η k u l a w:ℚ}
def geH(Z₀:Ideal R):Measure:=fun A B=>
 bb9*mixed Z₀ [A,B,S]+mixed Z₀ [A,B,T]
theorem rTt(hd:dim Z₀≤3)(ha:amg A)(hb:amg B)(hc:amg D):
  mixed Z₀ [A,B,D]=mixed Z₀ [B,D,A]:=
 ptn (((gdW hc).cons hb).cons ha) hd ((List.Perm.swap B A [D]).trans
  ((List.Perm.swap D A []).cons B))
theorem geJ(hp:Z₀.IsPrime)(hd:dim Z₀=3)(hs:gdy Z₀ 3)(ha:amg A):
  geH Z₀ A S=mixed Z₀ [A,S,T]:=by
 let:Infinite (Generic 1):=Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
 have hm:=hE9 fza hp (rSQ hp hs)
 rw[hd,Fintype.card_fin] at hm
 have hj:dim (Z₀.map (dIt fza Ω))≤2:=by omega
 have h₁:=ha.rSJ (Generic 1) (dIt fza Ω)
 have he:=hJv (l:=[fyZ (Generic 1) (dIt fza Ω) A])
  (by simpa[hEW] using h₁) hj (ptD (Fin 4) (Generic 1)) 0
 rw[pow_zero,Nat.cast_zero,zero_mul] at he
 rw[geH,rTt hd.le ha geD geD,rSS hp hs ((gdW ha).cons geD)
  (by simp[hd]),List.map_cons,List.map_cons,List.map_nil,rSI,he,mul_zero,zero_add]
theorem urS(N:ℕ)(h:Divisor Z₀ (MvPolynomial.X 3^N-MvPolynomial.X 4) 2 L)
  (hd:dim Z₀=3)(ha:amg A)(hb:amg B):
  (L.map (fun C=>mixed C [A,B])).sum≤N*mixed Z₀ [A,B,S]+mixed Z₀ [A,B,T]:=by
 have hl:=(gdW hb).cons ha
 have hh:=h.ptj [A,B] _ hl rfl ((geD.pow N).mul hGD) (ptk N)
 rw[ptm hl hd.le (geD.pow N) hGD,hJv hl hd.le geD,
  rTt hd.le geD ha hb,rTt hd.le hGD ha hb] at hh
 exact hh
theorem gbn(h:Divisor Z₀ geN 2 L)(hd:dim Z₀=3)(ha:amg A)(hb:amg B):
  (L.map (fun C=>mixed C [A,B])).sum≤geH Z₀ A B:=
 urS bb9 h hd ha hb
theorem ggB(h:Divisor Z₀ geN 2 L)(hp:Z₀.IsPrime)
  (hd:dim Z₀=3)(hi:lWr Z₀= ⊥)(hC:C∈L)(hs:gdy C 3)
  (hn:mixed Z₀ [gdh,S,T]≤n)(hm:mixed Z₀ [frame 2 2,S,T]≤2*m)(ho:n≤ m):
  sr0 C m n:=by
 obtain⟨hc,_,he,hd'⟩:=h.has C hC
 have hu {A:System} (ha:amg A):mixed C [A,S]≤mixed Z₀ [A,S,T]:=by
  rw[←geJ hp hd (geO hi) ha]
  exact(qq3 (f:=fun J=>mixed J [A,S]) hC (fun J hj=>
   gdr (h.has J hj).2.2.2.le ha geD)).trans (gbn h hd ha geD)
 exact⟨hc,hd',hs,he,(hu gdi).trans hn,(hu (gdo ..)).trans hm,ho⟩
theorem m7K(h:Divisor Z₀ geN 2 L)(hp:Z₀.IsPrime)
  (hd:dim Z₀=3)(hi:lWr Z₀= ⊥)(hz:On G s Z₀ Γ)
  (hx:1≤x)(hy:0≤y)(ha:0≤a)(hu:0≤u)(hl:0≤l)(hw:0≤w)
  (hr:∀C∈L, ∀Γ'⊆Γ,On G s C Γ' →
   a5d k*(Γ':Finset K).card≤row x y a k u l w (area C)):
  a5d k*Γ.card≤row x y a k u l w (geH Z₀):=by
 have hh:=ggx h hp hd (ggA hi) hz (fun z _=>ggG G s z)
  (m7S k) (agx:=fun C=>row x y a k u l w (area C)) hr
 rw[ur7] at hh
 exact hh.trans (ur8 hx hy ha hu hl hw (fun _ _ ha hb=>gbn h hd ha hb))
end
section
open Module Submodule baw baw.baA abk.Geometry ahk.Dual
/- IrisGeoDirectIndex -/
section
variable{Z₀:Ideal R}{A B:System}{F:R}{d:ℕ}{m n g:ℚ}
local notation "U" => gdh
local notation "B₁" => frame 1 1
local notation "B₂" => frame 2 2
def geL(Z₀:Ideal R):=geH Z₀ B₂ U
def geK(Z₀:Ideal R):=(geH Z₀ B₂ B₂-geL Z₀)/2
def geE(Z₀:Ideal R):=mixed Z₀ [B₂,S,T]/2
def geF(Z₀:Ideal R):=mixed Z₀ [U,S,T]
def m7Q(F:R):ℚ:=bbf F+(bb9:ℚ)*bbg F
theorem suo(hd:dim Z₀=3)(ha:amg A)(hb:amg B):
  0≤geH Z₀ A B:=add_nonneg
 (mul_nonneg (Nat.cast_nonneg _) (gdM (((gdW geD).cons hb).cons ha) hd.le))
 (gdM (((gdW hGD).cons hb).cons ha) hd.le)
theorem urY(hd:dim Z₀=3)(ha:amg A)(hb:amg B):
  geH Z₀ A B=geH Z₀ B A:=by
 rw[geH,sxL hd ha hb geD,sxL hd ha hb hGD];rfl
theorem urT(hd:dim Z₀=3)(ha:amg A):
  2*geH Z₀ B₁ A≤geH Z₀ B₂ A:=by
 unfold geH
 rw[mul_add,mul_left_comm]
 exact add_le_add (mul_le_mul_of_nonneg_left (geM ((gdW geD).cons ha) hd.le)
  (Nat.cast_nonneg _)) (geM ((gdW hGD).cons ha) hd.le)
theorem urW(hd:dim Z₀=3)(ha:amg A):
  geH Z₀ U A≤geH Z₀ B₁ A:=by
 have hu:U≤B₁:=uo0.trans (ujY le_rfl Dp)
 exact add_le_add (mul_le_mul_of_nonneg_left
  (hJu ((gdW geD).cons ha) hd.le gdi (gdo ..) hu)
  (Nat.cast_nonneg _)) (hJu ((gdW hGD).cons ha) hd.le gdi (gdo ..) hu)
theorem ayY(hd:dim Z₀=3)(ha:amg A):
  geH Z₀ «Y» A = 59128*geH Z₀ U A+14448*geH Z₀ B₂ A := by
 unfold geH
 rw[uqc ((gdW geD).cons ha) hd.le,uqc ((gdW hGD).cons ha) hd.le]
 ring
theorem sus(hd:dim Z₀=3):geH Z₀ B₂ B₁≤geK Z₀+geL Z₀/2:=by
 have hh:=urT hd (gdo 2 2)
 rw[urY hd (gdo 1 1) (gdo 2 2)] at hh
 unfold geK
 linarith only[hh]
theorem ggz(hd:dim Z₀=3):gc6.Index (geK Z₀) (geL Z₀):=by
 have hx:=urW hd (gdo 2 2)
 rw[urY hd gdi (gdo 2 2)] at hx
 refine⟨suo hd (gdo ..) gdi,?_⟩
 unfold geK geL
 linarith only[hx,urT hd (gdo 2 2)]
theorem gbo(hd:dim Z₀=3):
  gc6.jet θ (geK Z₀) (geL Z₀)≤bb9*hDJ Z₀+ggq Z₀:=by
 have hh:=ayY hd hDM
 rw[urY hd gdi hDM,urY hd (gdo 2 2) hDM,
  ayY hd gdi,ayY hd (gdo 2 2),urY hd gdi (gdo 2 2)] at hh
 have he : geH Z₀ «Y» «Y» / 88024^2 = bb9*hDJ Z₀+ggq Z₀ := by
  unfold geH hDJ ggq;ring
 rw[←he,hh]
 unfold gc6.jet gc6.c Plane.a θ geK geL
 linarith only[suo hd gdi gdi]
theorem suv(hp:Z₀.IsPrime)(hd:dim Z₀=3)(hv:dim (ggH Z₀)=3):
  2*geH Z₀ B₁ B₁≤geL Z₀:=by
 have hh:=urT hd gdi
 rw[urY hd (gdo 1 1) gdi,geH,
  (rTq hp hd hv).1,(rTq hp hd hv).2] at hh
 exact hh
theorem sui(q:baC Z₀ F d):
  geH Z₀ B₁ B₁=(d:ℚ)*m7Q F:=by
 rw[geH,q.first,q.second,m7Q]
 ring
theorem ggy(hd:dim Z₀=3):
  Plane.fee θ (geE Z₀) (geF Z₀)=a7k Z₀:=by
 unfold Plane.fee θ geE geF a7k
 rw[uqc swZ hd.le]
 ring
end
/- IrisGeoDirectPlane -/
section
variable{Z₀:Ideal R}{F:R}{d:ℕ}{k u l w:ℚ}
local notation "U" => gdh
local notation "B₁" => frame 1 1
local notation "B₂" => frame 2 2
theorem ss7(hd:dim Z₀=3)(q:baC Z₀ F d):
  (d:ℚ)*bbh F≤geE Z₀:=by
 unfold geE
 rw[←q.total]
 linarith only[geM swZ hd.le]
theorem ggv(q:baC Z₀ F d):geF Z₀=(d:ℚ)*bbi F:=q.value
theorem ggu(hd:dim Z₀=3):
  geF Z₀≤geE Z₀:=by
 have ht:U≤B₁:=uo0.trans (ujY le_rfl Dp)
 have hh:=hJu swZ hd.le gdi (gdo ..) ht
 unfold geF geE
 linarith only[hh,geM swZ hd.le]
theorem ggw(hd:dim Z₀=3)(q:baC Z₀ F d):
  (bbh F:ℚ)≤geE Z₀:=
 (le_mul_of_one_le_left (Nat.cast_nonneg _) (show(1:ℚ)≤d by exact_mod_cast q.pos)).trans
  (ss7 hd q)
theorem ggs(q:baC Z₀ F d):(bbi F:ℚ)≤geF Z₀:=by
 rw[ggv q]
 exact le_mul_of_one_le_left (Nat.cast_nonneg _) (show(1:ℚ)≤d by exact_mod_cast q.pos)
theorem ggt(hd:dim Z₀=3):∃M:ℕ,(M:ℚ)=2*geE Z₀:=by
 have hh:=gdM (swZ.cons (gdo 2 2)) hd.le
 unfold mixed at hh
 have ht:0≤ symbol Z₀ [B₂,S,T]:=by exact_mod_cast hh
 refine⟨(symbol Z₀ [B₂,S,T]).toNat,?_⟩
 unfold geE mixed
 rw[←Int.cast_natCast,Int.toNat_of_nonneg ht]
 ring
theorem depth_nat'(q:baC Z₀ F d):∃N:ℕ,(N:ℚ)=2*geF Z₀:=by
 refine⟨2*d*bbi F,?_⟩
 rw[ggv q];push_cast;ring
def extra(x y m n w:ℚ):=x*n+(y+1)*m+2*m*w
theorem fDQ(q:baC Z₀ F d)(hp:Z₀.IsPrime)(hd:dim Z₀=3)
  (hi:lWr Z₀= ⊥)(hv:dim (ggH Z₀)=3)(hx:1≤bbh F)
  (hu:0≤u)(hl:0≤l):
  row (bbh F) (bbi F) (m7Q F) k u l w (geH Z₀) ≤
   u*((bbi F+1/2:ℚ)*geL Z₀)+l*(geK Z₀+bbh F*geL Z₀)+
   a5d k*extra (bbh F) (bbi F) (geE Z₀) (geF Z₀) w:=by
 have hs:=geO hi
 have hw:=suv hp hd hv
 rw[sui q] at hw
 have hₓ:(1:ℚ)≤bbh F:=by exact_mod_cast hx
 have hU:geH Z₀ U S=(d:ℚ)*bbi F:=(geJ hp hd hs gdi).trans q.value
 have hL:geH Z₀ B₁ S=(d:ℚ)*bbh F:=(geJ hp hd hs (gdo ..)).trans q.total
 have hM:geH Z₀ B₂ S=2*geE Z₀:=by
  rw[geJ hp hd hs (gdo ..),geE];ring
 have hv':geH Z₀ B₂ U=geL Z₀:=rfl
 rw[row,hU,hL,hM,hv',sui q]
 apply add_le_add
 · apply add_le_add
   · apply mul_le_mul_of_nonneg_left _ hu
     linarith only[mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α:=ℚ) (bbi F))]
   apply mul_le_mul_of_nonneg_left _ hl
   linarith only[sus hd,mul_le_mul_of_nonneg_left hw
    (show 0≤(bbh F:ℚ)-1/2 by linarith only[hₓ])]
 rw[extra,ggv q]
 exact le_of_eq (by ring)
end
end
end ahk.Geo.Flow
end
/- IrisGeoDirectArithmetic -/
section
namespace ahk.Geo.Flow
open ahk.Dual Plane gc6
variable{qx b x y m n g D:ℚ}
theorem nkS(hi:Index b qx)(hx:x≤ m)(hy:y≤n)
  (ho:n≤ m)(hn:1≤n)(hg:fee θ m n≤g):
  (2*m-2*n)*((y+1/2)*qx)+(2*n-1)*(b+x*qx)≤high θ g*gc6.jet θ b qx:=by
 apply le_trans _ (gbr hi Dual.slope hn ho hg)
 have h₁:=mul_le_mul_of_nonneg_right hx hi.pos
 have h₂:=mul_le_mul_of_nonneg_right hy hi.pos
 linarith only[mul_le_mul_of_nonneg_left h₁ (show 0≤2*n-1 by linarith only[hn]),
  mul_le_mul_of_nonneg_left h₂ (show 0≤2*m-2*n by linarith only[ho]),hi.pos]
theorem avI(hi:Index b qx)(hx:x≤ m)(hy:y≤0)
  (hm:2≤ m)(hg:fee θ m 0≤g):
  m*((y+1/2)*qx)+(1/8)*(b+x*qx)≤high θ g*gc6.jet θ b qx:=by
 have h₁:(1/8)/c θ≤high θ g:=by
  apply le_trans _ ((le_max_left _ _).trans (le_max_left _ _))
  apply div_le_div_of_nonneg_right _ (hGw Dual.slope).le
  norm_num[fee,θ] at hg
  linarith only[hg,hm]
 have h₂:(5*m/8+1/16)/a θ≤high θ g:=by
  apply le_trans _ ((le_max_right _ _).trans (le_max_left _ _))
  have h₃:=pow_le_pow_left₀ (by unfold fee θ;norm_num;linarith only[hm]) hg 2
  norm_num[fee,θ,a] at h₃ ⊢
  linarith only[h₃,hm,sq_nonneg (m-1)]
 apply le_trans _ (hi.factor Dual.slope h₁ h₂)
 linarith only[mul_le_mul_of_nonneg_right hx hi.pos,mul_le_mul_of_nonneg_left
  (mul_le_mul_of_nonneg_right hy hi.pos) (show 0≤ m by linarith only[hm])]
theorem svc(hi:Index b qx)(hx:x≤6)(hy:y≤1)(hd:10≤D):
  (D-1)*((y+1/2)*qx)+(1/8)*(b+x*qx)≤((3*D/2)/a θ)*gc6.jet θ b qx:=by
 have h₁:(1/8)/c θ≤(3*D/2)/a θ:=by
  norm_num[θ,a,c];linarith only[hd]
 apply le_trans _ (hi.factor Dual.slope h₁ (le_refl _))
 linarith only[hi.pos,mul_le_mul_of_nonneg_right hx hi.pos,mul_le_mul_of_nonneg_left
  (mul_le_mul_of_nonneg_right hy hi.pos) (show 0≤D-1 by linarith only[hd])]
theorem stJ{w:ℚ}(ho:n≤ m)(hx:x≤ m)(hy:y≤ m)
  (hn:0≤n):extra x y m n w≤ m*(2*m+1+2*w):=by
 have hh:=hn.trans ho
 unfold extra
 linarith only[mul_le_mul_of_nonneg_right hx hn,mul_le_mul_of_nonneg_right hy hh,
  mul_le_mul_of_nonneg_left ho hh]
end ahk.Geo.Flow
end
end
namespace ahk.Dual
section
open gc6 Plane aae
/- IrisLinkRate -/
section
def Entry.I(z:Entry):=4*B*(z.H-z.G/2)
def Entry.R(z:Entry):=4*A*(z.J-z.G/2)
def inflate:ℚ:=10003/10000
def srW(P:Phase)(z:Entry):=
 a5d (P.L₂*z.G)*z.N*scale≤ inflate*p*z.I*high θ z.G
def srV(P:Phase)(z:Entry):=
 a5d (P.L₀*gbL z.G)*z.N*scale≤ inflate*p*z.I*((3*gbL z.G/2)/a θ)
variable{P:Phase}{z:Entry}{x:ℚ}
theorem ps8.urO(hc:ps8 P z):0≤z.I:=
 mul_nonneg (mul_nonneg (by norm_num) hEi.le) (sub_nonneg.mpr hc.front)
theorem ps8.srX(hc:ps8 P z):0≤z.R:=
 mul_nonneg (mul_nonneg (by norm_num) ulD.le) (sub_nonneg.mpr hc.sww)
theorem m66:0< inflate:=by norm_num[inflate]
theorem nkR{g:ℚ}(hg:0≤g)(hx:g≤x):high θ g≤ga1 x:=by
 have h₀:=hg.trans hx
 have h₁:=pow_le_pow_left₀ hg hx 2
 unfold high ga1
 apply max_le
 · apply max_le
   · apply le_max_of_le_left
     norm_num[θ,c,val,unit,Certificate.rat]
     linarith only[hg,hx]
   · apply le_max_of_le_right
     norm_num[θ,a,val,unit,Certificate.rat]
     linarith only[h₁,sq_nonneg g]
 · apply le_max_of_le_left
   norm_num[θ,a,val,unit,Certificate.rat]
   linarith only[hg,hx]
theorem urZ(hc:ps8 P z)(hh:srW P z)(hx:z.G≤x):
  P.ul8 x*z.N≤z.H-z.G/2:=by
 have h₀:=m7e (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg P.L₂))
 have h₁:=(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₀ hc.afs)
  gj8.le).trans hh
 have h₂:=(nkT slope _).trans_le (nkR hc.degree hx)
 have h₃:=h₁.trans (mul_le_mul_of_nonneg_left (nkR hc.degree hx)
  (mul_nonneg (mul_nonneg m66.le p_pos.le) hc.urO))
 have h₄:37247*inflate*p*(4*B)≤ scale:=by norm_num[inflate,p,B,scale]
 unfold Phase.ul8
 rw[div_mul_eq_mul_div]
 apply(div_le_iff₀ h₂).mpr
 apply le_of_mul_le_mul_right _ gj8
 unfold Entry.I at h₃
 linarith only[h₃,mul_le_mul_of_nonneg_right h₄
  (mul_nonneg (sub_nonneg.mpr hc.front) h₂.le)]
theorem dTD(hc:ps8 P z)(hh:srV P z)(hx:z.G≤x):
  P.gbQ x*z.N≤z.H-z.G/2:=by
 have hd:gbL z.G≤gbL x:=
  max_le_max le_rfl (mul_le_mul_of_nonneg_left hx (gcn _))
 have h₀:=m7e (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg P.L₀))
 have h₁:=(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₀ hc.afs)
  gj8.le).trans hh
 have hd':(3*gbL z.G/2)/a θ≤(3*gbL x/2)/a θ:=by
  apply div_le_div_of_nonneg_right _ slope.ap.le
  linarith only[hd]
 have h₂:=h₁.trans (mul_le_mul_of_nonneg_left hd'
  (mul_nonneg (mul_nonneg m66.le p_pos.le) hc.urO))
 have h₃:6813*inflate*p*(4*B)*(3/2)≤ scale*a θ:=by
  norm_num[inflate,p,B,a,θ,scale]
 unfold Phase.gbQ
 rw[div_mul_eq_mul_div]
 apply(div_le_iff₀ (gbO _)).mpr
 apply le_of_mul_le_mul_right _ (mul_pos gj8 slope.ap)
 unfold Entry.I at h₂
 rw[←mul_div_assoc] at h₂
 have h₄:=(le_div_iff₀ slope.ap).mp h₂
 linarith only[h₄,mul_le_mul_of_nonneg_right h₃
  (mul_nonneg (sub_nonneg.mpr hc.front) (gbO x).le)]
end
/- IrisLinkGraph -/
section
def kYe(z:Entry):Prop:=
 z.N*scale≤ inflate*(681/1000*(89/10)*p*z.I*(z.G/a θ)^2 +
  400520*(z.I^3/V^2+z.I^2*z.G*(1/(θ*V)+1/(2*a θ*c θ))))
variable{P:Phase}{z:Entry}{g h x y:ℚ}
theorem sug(hg:0≤g)(hh:0≤h):
  inflate*(681/1000*(89/10)*p*(4*B*h)*(g/a θ)^2 +
   400520*((4*B*h)^3/V^2+(4*B*h)^2*g*(1/(θ*V)+1/(2*a θ*c θ))))
  ≤ gbl g h*h*scale:=by
 have h₀:inflate*(681/1000*(89/10)*p*(4*B)/(a θ)^2)≤val 216123*scale:=by
  norm_num[inflate,B,p,a,θ,val,unit,Certificate.rat,scale]
 have h₁:inflate*400520*(4*B)^3/V^2≤val 4387*scale:=by
  norm_num[inflate,B,V,val,unit,Certificate.rat,scale]
 have h₂:inflate*400520*(4*B)^2*(1/(θ*V)+1/(2*a θ*c θ))≤val 359*scale:=by
  norm_num[inflate,B,V,θ,c,a,val,unit,Certificate.rat,scale]
 unfold gbl
 rw[div_pow]
 simp only[div_eq_mul_inv] at h₀ h₁ h₂ ⊢
 linarith only[mul_le_mul_of_nonneg_right h₀ (mul_nonneg (sq_nonneg g) hh),
  mul_le_mul_of_nonneg_right h₁ (pow_nonneg hh 3),
  mul_le_mul_of_nonneg_right h₂ (mul_nonneg hg (sq_nonneg h))]
theorem urX(hg:0≤g)(hh:0≤h)(hx:g≤x)(hy:h≤y):
  gbl g h≤gbl x y:=by
 refine add_le_add (add_le_add ?_ ?_) ?_
 · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg hx 2) (gcn _)
 · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh hy 2) (gcn _)
 · exact mul_le_mul (mul_le_mul_of_nonneg_left hx (gcn _)) hy hh
    (mul_nonneg (gcn _) (hg.trans hx))
theorem kYe.agx(h:kYe z)(hc:ps8 P z)(hz:0<z.G)
  (hx:z.G≤x)(hy:z.H-z.G/2≤y):bGG z (1/gbl x y) 0 265:=by
 have hh:=sub_nonneg.mpr hc.front
 have h₀:=h.trans (sug hc.degree hh)
 have h₁:=urX hc.degree hh hx hy
 have h₂:0<gbl x y:=by
  apply lt_of_lt_of_le _ h₁
  unfold gbl
  have h₃:=val_pos (show 0<216123 by decide)
  have h₄:=gcn 4387
  have h₅:=gcn 359
  positivity
 refine⟨?_,by simpa using hc.sww,hc.limit⟩
 rw[←le_sub_iff_add_le',div_mul_eq_mul_div]
 apply(div_le_iff₀ h₂).mpr
 apply le_of_mul_le_mul_right _ gj8
 linarith only[h₀,mul_le_mul_of_nonneg_right h₁ (mul_nonneg hh gj8.le)]
end
/- IrisLinkSleep -/
section
def usa:=(4*131222^2+400520)/V^2
def urN(P:Phase)(z:Entry):Prop:=
 ∃M:ℚ,0≤M∧z.N*scale≤(p+1)*z.R*z.G/c θ+M ∧
  M^4*a5d (P.L₂*z.G)^3 ≤
   usa*((p+1)*z.G^2*z.R/a θ)^3
variable{P:Phase}{z:Entry}{g h x y:ℚ}
theorem urQ(hg:0≤g)(hh:0≤h):
  (p+1)*(4*A*h)*g/c θ≤val 649064*g*h*scale:=by
 have h₀:(p+1)*(4*A)/c θ≤val 649064*scale:=by
  norm_num[p,A,c,θ,val,unit,Certificate.rat,scale]
 simp only[div_eq_mul_inv] at h₀ ⊢
 linarith only[mul_le_mul_of_nonneg_right h₀ (mul_nonneg hg hh)]
theorem urR(g:ℚ)(hh:0≤h):
  usa*((p+1)*g^2*(4*A*h)/a θ)^3 ≤
   (val 167182*scale)^4*(g^2*h)^3:=by
 have h₀:usa*((p+1)*(4*A)/a θ)^3≤(val 167182*scale)^4:=by
  norm_num[usa,V,p,A,a,θ,val,unit,Certificate.rat,scale]
 simp only[div_eq_mul_inv] at h₀ ⊢
 linarith only[mul_le_mul_of_nonneg_right h₀ (pow_nonneg (mul_nonneg (sq_nonneg g) hh) 3)]
theorem urN.agx(h:urN P z)(hc:ps8 P z):
  P.gaZ z:=by
 obtain⟨M,hm,hN,hM⟩:=h
 intro x hx y hy hu v hv hv'
 have h₀:=sub_nonneg.mpr hc.sww
 have hx':=hc.degree.trans hx
 have hy':=h₀.trans hy
 have h₁:=mul_le_mul hx hy h₀ hx'
 have h₂:=mul_le_mul (pow_le_pow_left₀ hc.degree hx 2) hy h₀ (sq_nonneg x)
 have h₃:=hM.trans (urR z.G h₀)
 have h₄:=m7e (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg P.L₂))
 have h₅:=(mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le h₄ 3) (pow_nonneg hm 4)).trans h₃
 have h₆:=h₅.trans (mul_le_mul_of_nonneg_left
  (pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) h₀) h₂ 3) (by positivity))
 rw[div_pow] at hv'
 have h₇:=(div_le_iff₀ (pow_pos hu 3)).mp hv'
 have hv₀:=gcn 167182
 have hs:=gj8
 have h₈:M≤val 167182*v*scale:=by
  by_contra! hlt
  have h₉:=pow_lt_pow_left₀ hlt (by positivity) (show 4≠(0:ℕ) by decide)
  linarith only[h₆,mul_le_mul_of_nonneg_left h₇ (show 0≤(val 167182*scale)^4 by positivity),
   mul_lt_mul_of_pos_right h₉ (pow_pos hu 3)]
 apply le_of_mul_le_mul_right _ hs
 unfold Entry.R at hN
 linarith only[hN,urQ hc.degree h₀,h₈,
  mul_le_mul_of_nonneg_left h₁ (mul_nonneg (gcn 649064) hs.le)]
end
end
/- IrisSheetAxis -/
section
open Plane
def width(j f:ℚ):=j/f+f/a θ+1
variable{P:Phase}{C:avX}{G x y j d t r v E f:ℚ}{z:Entry}
theorem usc(hxy:y≤x)(hy:1≤y)(hj:0≤j)(hf:f=fee θ x y):
  Room θ x y j (width j f):=by
 have hy':0≤y:=by linarith only[hy]
 have hx:=hy'.trans hxy
 have hp:0<f:=by linarith only[hy,hf,slope.gdq hxy]
 have h₀:=div_nonneg hj hp.le
 have h₁:f≤f/a θ*a θ:=(div_mul_cancel₀ _ slope.ap.ne').ge
 have h₂:f≤width j f*a θ:=by
  unfold width
  linarith only[h₁,mul_nonneg h₀ slope.ap.le,slope.ap]
 refine⟨slope.horizontal hx hy' (hf.ge.trans h₂),slope.vertical hxy hy' (hf.ge.trans h₂),?_,?_⟩
 · have h₃:area x y≤f/a θ*f:=by
    apply le_of_mul_le_mul_right _ slope.ap
    rw[hf]
    have h₄:=blV hxy hy
    have h₅:0≤area x y:=hx.trans h₄
    linarith only[rP9 θ x y,mul_nonneg h₅ slope.ap.le,
     congrArg (· * fee θ x y) (div_mul_cancel₀ (fee θ x y) slope.ap.ne')]
   rw[←hf]
   unfold width
   linarith only[h₃,hx,hy',hp,div_mul_cancel₀ j hp.ne']
 · intro _
   have h₃:=slope.horizontal hx hy' (hf.ge.trans h₁)
   have h₄:=hf.le.trans (slope.hJt hxy)
   unfold width
   linarith only[hx,div_mul_cancel₀ j hp.ne',mul_le_mul_of_nonneg_left h₄ h₀,
    mul_le_mul_of_nonneg_right h₃ hx]
theorem avX.hFF.axis{tick:ℕ}(h:C.hFF P x y j)(hf:Frame P E)
  (hc:C.Cartesian P E z.t)(ha:Active z r)
  (hxy:y≤x)(hy:1≤y)(hj:0≤j)(hn:j≤C.n)
  (he:f=fee θ x y)(h₆:f/a θ+1≤tick):C.ajz P tick r f:=by
 let D:=(E+2)/(z.t-val 250000)
 let d:=min D (width j f)
 have hd:0<D:=div_pos (by linarith only[hf.positive]) ha.aNJ
 have hp:0<f:=by linarith only[hy,he,slope.gdq hxy]
 have hw:=usc hxy hy hj he
 have hv:0<width j f:=by linarith only[hw.horizontal,hxy,hy]
 have ht:d*r≤val P.C:=by
  have h₁:d*r≤D*(z.t-val 250000):=mul_le_mul (min_le_left _ _) ha.2.2 ha.2.1.le hd.le
  unfold D at h₁
  rw[div_mul_cancel₀ _ ha.aNJ.ne'] at h₁
  have h₂:1≤val 101000000:=by norm_num[val,unit,Certificate.rat]
  exact h₁.trans ((le_mul_of_one_le_left (by linarith only[hf.positive]) h₂).trans hf.ga9)
 have hn':f*max 0 (d-tick)≤C.n:=by
  have h₁:=h₆
  have h₂:d≤width j f:=min_le_right _ _
  unfold width at h₂
  have h₃:d-tick≤j/f:=by linarith only[h₁,h₂]
  rw[mul_max_of_nonneg _ _ hp.le,mul_zero]
  exact max_le C.degree ((mul_le_mul_of_nonneg_left h₃ hp.le).trans
   ((mul_div_cancel₀ j hp.ne').le.trans hn))
 refine⟨d,lt_min hd hv,ht,hn',?_⟩
 rcases min_choice D (width j f) with h₁|h₁
 · change d=D at h₁
   rw[h₁]
   exact hc.1
 · change d=width j f at h₁
   rw[h₁]
   exact h _ hw
end
/- IrisLinked -/
section
variable{P:Phase}{z:Entry}{E:ℚ}{ι κ:Type*}
variable{I:Finset ι}{J:Finset κ}{s:ι→avX}{l:κ→ Curve}
variable{top ρ:ℕ}
theorem srW.agx(h:srW P z)(hc:ps8 P z):
  ∀x≥z.G,bGG z (P.ul8 x) 0 265:=by
 intro x hx
 exact⟨by linarith only[urZ hc h hx],by simpa using hc.sww,hc.limit⟩
theorem srV.agx(h:srV P z)(hc:ps8 P z)
  (ht:z.N≤val top)(hr:val ρ*A*z.I≤B*z.R):
  ∀x≥z.G,bGG z (P.gbQ x) (val ρ) (val top):=by
 have h₀:val ρ*(z.H-z.G/2)≤z.J-z.G/2:=by
  apply le_of_mul_le_mul_right _ (mul_pos ulD hEi)
  unfold Entry.I Entry.R at hr
  linarith only[hr]
 intro x hx
 have h₁:=dTD hc h hx
 exact⟨by linarith only[h₁],by
  linarith only[h₀,mul_le_mul_of_nonneg_left h₁ (gcn ρ)],ht⟩
theorem ps7.ur3(h:ps7 P E z I J s l)(hf:Frame P E)
  (hc:ps8 P z)(hz:0<z.G)(he:z.family= .full)
  (hb:srW P z)(hs:∀i∈I,val 820000<z.t→(s i).c6V P z):
  kBs P z:=
 .proper he (hb.agx hc) (h.high hf hc hz hs)
theorem ps7.ur1(h:ps7 P E z I J s l)(hf:Frame P E)
  (hc:ps8 P z)(hz:0<z.G)(he:z.family= .full)
  (hb:kYe z)(hs:∀i∈I,val 820000<z.t→(s i).gaU P z):
  kBs P z:=
 .graph he (fun _ hx _ hy=>hb.agx hc hz hx hy) (h.aaS hf hc hz hs)
theorem ps7.ur0(h:ps7 P E z I J s l)(hf:Frame P E)
  (hc:ps8 P z)(hz:0<z.G)(he:z.family= .full)
  (hb:urN P z)(hs:∀i∈I,val 820000<z.t→(s i).gaU P z):
  kBs P z:=
 .dormant he (hb.agx hc) (h.aaS hf hc hz hs)
theorem ps7.ur2(h:ps7 P E z I J s l)(hf:Frame P E)
  (hc:ps8 P z)(hz:0<z.G)(he:ulG z.family top ρ)
  (hb:srV P z)(ht:z.N≤val top)(hr:val ρ*A*z.I≤B*z.R)
  (hs:∀i∈I,val 820000<z.t→(s i).Low P z):
  kBs P z:=
 .low he (hb.agx hc ht hr) (h.low hf hc hz hs)
end
end ahk.Dual
noncomputable section
namespace ahk.Geo.Flow
set_option backward.isDefEq.respectTransparency false
section
open baw baw.baA abk.Geometry ahk.Dual
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
/- IrisGeoDirectTrial -/
section
variable{Z₀:Ideal R}{F:R}{d:ℕ}{P:Phase}{z:Entry}{Γ:Finset K}
variable{k u l v:ℚ}
def urP(g:ℚ):ℚ:=550000*(g/θ)^2
def amx(m:ℚ):ℚ:=273250*m
structure aEl(P:Phase) (z:Entry) (Z₀:Ideal R) (F:R) (d:ℕ) (Γ:Finset K):Prop where
 parent:Parent Z₀ false
 view:dim (ggH Z₀)=3
 law:baC Z₀ F d
 total:1≤bbh F
 active:1≤bbg F
 size:a7k Z₀=z.G
 left:hDJ Z₀=z.I
 right:ggq Z₀=z.R
 cap:z.R≤300000
 ahF:z.N=0∨z.N*aae.scale+urP z.G≤Γ.card
 aKV:∀k u l:ℚ,dFG P (geE Z₀) (geF Z₀) z.G (bbh F) (bbi F) k u l →
  a5d k*Γ.card ≤
   row (bbh F) (bbi F) (m7Q F) k u l (amx (geE Z₀)) (geH Z₀)
theorem aEl.factor(q:aEl P z Z₀ F d Γ):
  gc6.jet θ (geK Z₀) (geL Z₀)≤ inflate*aae.p*z.I:=by
 have hh:=gbo q.parent.size
 rw[q.left,q.right] at hh
 have hi:=q.law.aRU q.parent.prime q.parent.size q.view
 rw[q.left] at hi
 have hb:(1:ℚ)≤(d:ℚ)*bbg F:=one_le_mul_of_one_le_of_one_le
  (by exact_mod_cast q.law.pos) (by exact_mod_cast q.active)
 apply hh.trans
 norm_num[bb9,θ,inflate,aae.p] at hi ⊢
 linarith only[q.cap,hi,hb]
theorem ggr(q:baC Z₀ F d)(hd:dim Z₀=3){g:ℚ}
  (hg:a7k Z₀≤g):geE Z₀≤g/θ:=by
 apply(le_div_iff₀ Dual.slope.pos).mpr
 have hh:=(ggy hd).le.trans hg
 have hn:=(Nat.cast_nonneg _).trans (ggs q)
 unfold Plane.fee at hh
 linarith only[hh,mul_nonneg (sub_nonneg.mpr Dual.slope.lt.le) hn]
theorem aEl.ajE(q:aEl P z Z₀ F d Γ):
  extra (bbh F) (bbi F) (geE Z₀) (geF Z₀)
   (amx (geE Z₀))≤urP z.G:=by
 have hx:=ggw q.parent.size q.law
 have hy:=ggs q.law
 have ho:=ggu q.parent.size
 have hm:=(show(1:ℚ)≤bbh F by exact_mod_cast q.total).trans hx
 have hm':=le_trans (by norm_num:(0:ℚ)≤1) hm
 apply(stJ ho hx (hy.trans ho) ((Nat.cast_nonneg _).trans hy)).trans
 have hh:=pow_le_pow_left₀ hm' (ggr q.law q.parent.size q.size.le) 2
 unfold amx urP
 linarith only[hh,mul_le_mul_of_nonneg_left hm hm',hm']
theorem aEl.aav(q:aEl P z Z₀ F d Γ)
  (hf:dFG P (geE Z₀) (geF Z₀) z.G (bbh F) (bbi F) k u l)(hv:0≤v)
  (hr:u*((bbi F+1/2:ℚ)*geL Z₀)+l*(geK Z₀+bbh F*geL Z₀) ≤
   v*gc6.jet θ (geK Z₀) (geL Z₀)):
  a5d k*z.N*aae.scale≤ inflate*aae.p*z.I*v:=by
 have ho:=ggu q.parent.size
 have hg:=(ggy q.parent.size).trans q.size
 have hn:=(Nat.cast_nonneg _).trans (ggs q.law)
 have h₀:=hf.dSc ho (hn.trans ((Dual.slope.gdq ho).trans hg.le))
 have hh:=(q.aKV k u l hf).trans (fDQ q.law q.parent.prime q.parent.size
  q.parent.dGM q.view q.total h₀.2.1 (by linarith only[h₀.2.2]))
 have hi:=(ggz q.parent.size).ggD Dual.slope
 have ht:=mul_le_mul_of_nonneg_left q.factor hv
 rcases q.ahF with he|he
 · rw[he,mul_zero,zero_mul]
   exact mul_nonneg (hi.trans q.factor) hv
 linarith only[hr,ht,hh,mul_le_mul_of_nonneg_left (add_le_add_right q.ajE
  (z.N*aae.scale) |>.trans he) (m7S k)]
end
/- IrisGeoDirectBill -/
section
variable{Z₀ C:Ideal R}{F:R}{d:ℕ}{P:Phase}{z:Entry}{Γ:Finset K}
theorem aEl.proper(q:aEl P z Z₀ F d Γ)(h:1≤bbi F∨2≤bbh F):
  srW P z:=by
 have hm:=ggw q.parent.size q.law
 have hn:=ggs q.law
 have hg:=(ggy q.parent.size).trans q.size
 have hi:=ggz q.parent.size
 by_cases hy:1≤bbi F
 · have hv:1≤geF Z₀:=le_trans (by exact_mod_cast hy) hn
   obtain⟨M,hM⟩:=ggt q.parent.size
   obtain⟨N,hN⟩:=depth_nat' q.law
   exact q.aav (.high hv M N hM hN) (gc6.nkT Dual.slope _).le
    (nkS hi hm hn (ggu q.parent.size) hv hg.le)
 have hx:=h.resolve_left hy
 have hy':bbi F=0:=by omega
 have he:geF Z₀=0:=by rw[ggv q.law,hy',Nat.cast_zero,mul_zero]
 have hv:2≤geE Z₀:=le_trans (by exact_mod_cast hx) hm
 rw[he] at hg hn
 exact q.aav (.scalar he hv) (gc6.nkT Dual.slope _).le (avI hi hm hn hv hg.le)
theorem aEl.low(q:aEl P z Z₀ F d Γ)(hx:bbh F≤6)(hy:bbi F≤1):
  srV P z:=by
 have hD:10≤gbL z.G:=le_max_left _ _
 have hp:0≤gbL z.G:=le_trans (by norm_num) hD
 exact q.aav (.low hx hy) (div_nonneg (by positivity) Dual.slope.ap.le)
  (svc (ggz q.parent.size) (by exact_mod_cast hx) (by exact_mod_cast hy) hD)
def gc9(C:Ideal R):=
 C.comap (MvPolynomial.rename svR:
  MvPolynomial (Fin 2) Ω →ₐ[Ω] R)= ⊥
def urM(Z₀ C:Ideal R)(F:R):=
 0<bbi F→ ∃Q N D,pud Z₀ F Q N D∧Q∉C
theorem ggE(q:baC Z₀ F d)(hp:Parent Z₀ false)(hL:Z₀≤C)
  (hb:sr0 C (geE Z₀) (geF Z₀))(hg:a7k Z₀≤3400)
  (ha:bbf F<bb9)(hi:gc9 C)(he:urM Z₀ C F):
  ∃H Q,gc5 C H Q (geE Z₀) (geF Z₀)∧bbh H≤bbh F ∧
   bbi H≤bbi F∧(bbf H:ℚ)≤ m7Q F:=by
 obtain⟨H,b⟩:=branch hb.prime hb.size hi
 have hgraph:(MvPolynomial.X 3:R)^bb9-MvPolynomial.X 4∈C:=hb.graph
 obtain⟨h₁,h₂⟩:=b.gxn hgraph q hL ha
 have h₃:=b.sBX hgraph q hL ha
 have hm:=(ggr q hp.size hg).trans (show(3400:ℚ)/θ≤20000 by norm_num[θ])
 have hx:=(Nat.cast_le (α:=ℚ) |>.mpr h₁).trans (ggw hp.size q)
 have hy:=(Nat.cast_le (α:=ℚ) |>.mpr h₂).trans (ggs q)
 have hx':bbh H<bb9:=by
  exact_mod_cast (hx.trans hm).trans_lt (show(20000:ℚ)<bb9 by norm_num[bb9])
 obtain⟨Q,hQ⟩:=b.choice hb.prime hb.seed hgraph q hL hx' ha he
 refine⟨H,Q,⟨hb,b,hQ,hx,hy,hm⟩,h₁,h₂,?_⟩
 unfold m7Q
 exact_mod_cast h₃
end
end
section
open baw baw.baA abk.Geometry ahk.Height MvPolynomial
/- IrisGeoDirectPencil -/
section
variable{C:Ideal R}{F:R}{i j:Fin 5}
local notation "v" => MvPolynomial.X
local notation "axis" => fun i : Fin 5 => j4Q Ω (v i : R)
theorem ur4(hp:C.IsPrime)(hd:dim C=2)
  (e:(Fin 3 ⊕ Fin 2) ≃ Fin 5)(hi:independent e C):
  1≤mixed C [j4Q Ω (swV e Ω 0),j4Q Ω (swV e Ω 1)]:=by
 let:Infinite (Generic 2):=Infinite.of_injective _ (algebraMap Ω (Generic 2)).injective
 rw[←ptn (uhs (K:=Ω) (swV e Ω))
  (by rw[uhq,Fintype.card_fin,hd]) (uhr (K:=Ω) (swV e Ω))]
 have he:=uhx e (l:=[]) hp hi (by simp[hEW]) (by simp[hd])
 rw[List.append_nil,List.map_nil] at he
 rw[he]
 exact uiA (hFc e hp hi).1 (hHE e hp hi (by simpa using hd))
theorem t9l(hp:C.IsPrime)(hd:dim C=2)(h:gc9 C):
  1≤mixed C [j4Q Ω (v 0:R),j4Q Ω (v 1:R)]:=by
 let e:=slots.trans ((Equiv.swap 3 0).trans (Equiv.swap 4 1))
 have he:independent e C:=by
  rw[independent,mGP]
  have hf:(fun j=>e (.inr j))=svR:=by funext j;fin_cases j<;>rfl
  rw[hf];exact h
 exact ur4 hp hd e he
theorem ur9(hp:C.IsPrime)(hd:dim C=2)(hi:i≤1)
  (h:C.comap (rename ![i,3]:MvPolynomial (Fin 2) Ω →ₐ[Ω] R)= ⊥):
  1≤mixed C [j4Q Ω (v i:R),S]:=by
 rw[rOM]
 have:i=0∨i=1:=by omega
 rcases this with rfl|rfl
 · let e:=slots.trans ((Equiv.swap 3 0).trans (Equiv.swap 4 3))
   have he:independent e C:=by
    rw[independent,mGP]
    have hf:(fun j=>e (.inr j))= ![0,3]:=by funext j;fin_cases j<;>rfl
    rw[hf];exact h
   exact ur4 hp hd e he
 let e:=slots.trans ((Equiv.swap 3 1).trans (Equiv.swap 4 3))
 have he:independent e C:=by
  rw[independent,mGP]
  have hf:(fun j=>e (.inr j))= ![1,3]:=by funext j;fin_cases j<;>rfl
  rw[hf];exact h
 exact ur4 hp hd e he
end
/- IrisGeoDirectPower -/
section
variable{C:Ideal R}{i j:Fin 5}{n:ℕ}
local notation "v" => MvPolynomial.X
local notation "Quad" => MvPolynomial (Fin 4) (Generic 1)
theorem ur6(hp:C.IsPrime)(hd:dim C=2)(hu:gdy C i)
  (he:v 3^n-v 4∈C)(hn:0<n)(e:(Fin 4 ⊕ Fin 1) ≃ Fin 5)
  (hi:e (.inr 0)=i)(j k:Fin 4)(hj:e (.inl j)=3)(hk:e (.inl k)=4):
  (n:ℚ)*mixed C [j4Q Ω (v i:R),S]≤mixed C [j4Q Ω (v i:R),T]:=by
 let:Infinite (Generic 1):=Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
 let J:=C.map (dIt e Ω)
 have h₀:swV e Ω 0=v i:=congrArg v hi
 have h₁:independent e C:=sw4 e hp (by rw[h₀];exact hu)
 have h₂:=hE9 e hp h₁
 rw[hd,Fintype.card_fin] at h₂
 have h₃:dim J≤1:=by unfold J;omega
 letI:J.IsPrime:=(hFc e hp h₁).1
 let f:=bb3 J
 have hf (x:Quad):x∈J↔f x=0:=by
  rw[←RingHom.mem_ker]
  exact Iff.of_eq (congrArg (fun I=>x∈I) (bb6 J).symm)
 have h₄:v j^n-v k∈J:=by
  have hh:=Ideal.mem_map_of_mem (dIt e Ω) he
  rw[map_sub,map_pow,←hj,←hk,tTz,tTz] at hh
  exact hh
 rw[hf,map_sub,map_pow,sub_eq_zero] at h₄
 have hh (a:Fin 4):
   mixed C [j4Q Ω (v i:R),j4Q Ω (v (e (.inl a)):R)] =
    mixed J [j4Q (Generic 1) (v a:Quad)]:=by
  have hm:=uhx e hp h₁ (gdW (m6V (K:=Ω) (v (e (.inl a)):R)))
   (by simp[hd])
  rw[uht,h₀,List.cons_append,List.nil_append,List.map_cons,List.map_nil] at hm
  refine hm.trans ?_
  rw[j4Q,ugQ,Set.image_insert_eq,Set.image_singleton,map_one,tTz]
  rfl
 rw[rOM,ps9,←hj,←hk,hh,hh]
 exact uka h₃ hf hn h₄
theorem ur5(hp:C.IsPrime)(hd:dim C=2)(hu:gdy C i)
  (he:v 3^n-v 4∈C)(hn:0<n)(hi:i≤1):
  (n:ℚ)*mixed C [j4Q Ω (v i:R),S]≤mixed C [j4Q Ω (v i:R),T]:=by
 have:i=0∨i=1:=by omega
 rcases this with rfl|rfl
 · exact ur6 hp hd hu he hn (fAI.trans (Equiv.swap 4 0)) rfl 3 0 rfl rfl
 exact ur6 hp hd hu he hn (fAI.trans (Equiv.swap 4 1)) rfl 3 1 rfl rfl
end
/- IrisGeoDirectPencilPlane -/
section
variable{C:Ideal R}{F:R}{i j:Fin 5}{n:ℕ}
local notation "v" => MvPolynomial.X
local notation "lens" => (rename ![i,3] : MvPolynomial (Fin 2) Ω →ₐ[Ω] R)
theorem t9j(hi:i≤1):j4Q Ω (v i:R)≤frame 1 1:=by
 apply Submodule.span_le.mpr
 rintro _ (rfl|hh)
 · exact(gdo ..).1
 rw[Set.mem_singleton_iff] at hh
 rw[hh]
 have:i=0∨i=1:=by omega
 rcases this with rfl|rfl
 · simpa only[pow_one,pow_zero,mul_one] using!
    (st0 (d:=1) (w:=1) (a:=1) (b:=0) (c:=0) Dp Dp)
 simpa only[pow_one,pow_zero,mul_one,one_mul] using!
   (st0 (d:=1) (w:=1) (a:=0) (b:=1) (c:=0) Dp Dp)
theorem gc9.width(h:gc9 C)(hp:C.IsPrime)(hd:dim C=2):
  1≤mixed C [frame 1 1,frame 1 1]:=by
 let V:=j4Q Ω (v 1:R)
 have hv:amg V:=m6V _
 have ht:=hJu (gdW hv) hd.le gdi (gdo ..) (t9j (by decide:(0:Fin 5)≤1))
 apply(t9l hp hd h).trans
 apply ht.trans
 rw[geT hd.le (gdo ..) hv]
 exact hJu (gdW (gdo ..)) hd.le hv (gdo ..) (t9j (by decide:(1:Fin 5)≤1))
theorem Branch.independent(b:Branch C F)(hi:i≤1)(hj:j≤1)(hne:i≠j)
  (h:0<degreeOf j F):
  C.comap (rename ![i,3]:MvPolynomial (Fin 2) Ω →ₐ[Ω] R)= ⊥ := by
 have hinj:Function.Injective (![i,3]:Fin 2→Fin 5):=by
  intro a b he
  fin_cases a<;>fin_cases b<;>simp at he ⊢<;>omega
 apply bot_unique
 intro g hg
 rw[Ideal.mem_bot]
 by_contra hn
 have hz (k:Fin 5) (h₀:k≠i) (h₁:k≠3):degreeOf k (lens g)=0:=by
  by_contra h₂
  obtain⟨l,_,he⟩:=mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.mpr h₂)
  fin_cases l<;>simp at he<;>exact(by first | exact h₀ he.symm | exact h₁ he.symm)
 have hh:=(b.test (lens g) (hz 2 (by omega) Dp) (hz 4 (by omega) Dp)).mp hg
 have hu:=syc j hh ((map_ne_zero_iff _ (rename_injective _ hinj)).mpr hn)
 rw[hz j hne.symm (by omega)] at hu
 exact(not_le_of_gt h) hu
theorem Branch.lower(b:Branch C F)(hp:C.IsPrime)(hd:dim C=2)
  (hs:gdy C 3)(he:v 3^n-v 4∈C)(hn:0<n):
  (n:ℚ)≤mixed C [frame 1 1,T]:=by
 have hh (i j:Fin 5) (hi:i≤1) (hj:j≤1) (hne:i≠j)
   (h:0<degreeOf j F):(n:ℚ)≤mixed C [frame 1 1,T]:=by
  have h₀:=b.independent hi hj hne h
  have h₁:gdy C i:=by
   intro a ha
   have hu:(v 0-MvPolynomial.C a:MvPolynomial (Fin 2) Ω)∈C.comap
     (rename ![i,3]:MvPolynomial (Fin 2) Ω →ₐ[Ω] R):=by
    rw[Ideal.mem_comap,map_sub,rename_X,rename_C];exact ha
   rw[h₀,Ideal.mem_bot] at hu
   have hv:=congrArg (aeval (R:=Ω) (![a+1,0]:Fin 2→Ω)) hu
   simp at hv
  exact(le_mul_of_one_le_right (Nat.cast_nonneg _) (ur9 hp hd hi h₀)).trans
   ((ur5 hp hd h₁ he hn hi).trans (hJu (gdW hGD) hd.le
    (m6V _) (gdo ..) (t9j hi)))
 by_cases hv:bbi F=0
 · exact hh 1 0 Dp Dp Dp (b.m9a hp hs hv)
 exact hh 0 1 Dp Dp Dp (Nat.pos_of_ne_zero hv)
end
end
end ahk.Geo.Flow
end
end

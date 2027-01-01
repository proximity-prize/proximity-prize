import ProximityPrize.SubmissionLower.Sky020
import ProximityPrize.SubmissionLower.Sky022
import ProximityPrize.SubmissionLower.FlowTileSum
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasReverse71 -/
section
set_option maxHeartbeats 1250000
section
set_option maxRecDepth 10000
noncomputable section
namespace Atlas71.Multi
open Module Finset MvPolynomial Koala73.Geometry Filter
open scoped Classical
variable{σ k:Type} [Field k][Finite σ]
local notation "R" => MvPolynomial σ k
local notation "M" => idealOfVars σ k
variable{I J:Ideal (MvPolynomial σ k)}{f:MvPolynomial σ k}{m n:ℕ}
theorem reverse_step(hf:NZ I f)(h:I⊔Ideal.span {f}≤J):
  ∃c:ℕ, ∀m≥c,localSize J 0 m+localSize I 0 (m-c)≤localSize I 0 m:=by
 obtain⟨c,hc⟩:=hf.artin M
 refine⟨c,fun m hm=> ?_⟩
 let U:=I⊔thick 0 (m+1)
 let V:=J⊔thick 0 (m+1)
 let W:=I⊔thick 0 (m-c+1)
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
  rw[Ideal.Quotient.eq_zero_iff_mem,thick_at_zero] at hx
  change x∈I⊔thick 0 (m-c+1)
  rw[thick_at_zero,show m-c+1=m+1-c by omega]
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
theorem local_nz(h:I≤thick 0 1):tangent I≠ ⊤ := by
 intro he
 have h₀:(1:R)∈tangent I:=by rw[he];exact Submodule.mem_top
 have h₁:homogeneousComponent 0 (1:R)∈I⊔M^(0+1):=h₀ _
 rw[←thick_at_zero,sup_eq_right.mpr h,thick_one] at h₁
 simpa using h₁
theorem dim_reverse(hf:NZ I f)(h:I⊔Ideal.span {f}≤J)(hm:J≤thick 0 1):
  dim (tangent J)<dim (tangent I):=by
 obtain⟨c,hc⟩:=reverse_step hf h
 let P:=affineHilbertPolynomial (tangent I)
 let Q:=affineHilbertPolynomial (tangent J)
 have he:∀ᶠ n:ℕ in atTop,Q.eval (n:ℚ) ≤
   (Polynomial.backwardDifference (c:ℚ) P).eval (n:ℚ):=by
  obtain⟨d,hd⟩:=eventually_atTop.mp (germ_eventual I)
  filter_upwards [germ_eventual J,eventually_ge_atTop (d+c)] with n hn hh
  unfold P Q
  rw[hn,Polynomial.eval_backwardDifference,←Nat.cast_sub (by omega:c≤n),
   hd _ (by omega),hd _ (by omega),le_sub_iff_add_le]
  exact_mod_cast hc n (by omega)
 have ht:=Polynomial.natDegree_le_of_eventually_eval_natCast_le
  (eventually_eval_affineHilbertPolynomial_nonneg (tangent J)) he
 have hd:Q≠0:=fun hh=>by
  have hpos:=leadingCoeff_affineHilbertPolynomial_pos (local_nz hm)
  change 0<Q.leadingCoeff at hpos
  simp[hh] at hpos
 have hbd:Polynomial.backwardDifference (c:ℚ) P≠0:=by
  intro h₀
  have hu:=Polynomial.coeff_le_of_natDegree_le_of_eventually_eval_natCast_le
   (le_refl Q.natDegree) (by rw[h₀];simp) he
  rw[h₀,Polynomial.coeff_zero] at hu
  exact(leadingCoeff_affineHilbertPolynomial_pos (local_nz hm)).not_ge hu
 have hp:0<P.natDegree:=by
  by_contra! hh
  have he':=Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hh)
  rw[he',Polynomial.backwardDifference_C] at hbd
  contradiction
 exact lt_of_le_of_lt ht.1 ((Polynomial.natDegree_backwardDifference_le _ _).trans_lt
  (Nat.sub_lt hp Dp))
theorem point_ideal(σ k:Type)[Field k]:
  thick (0:σ→k) 1=RingHom.ker ((aeval (0:σ→k):MvPolynomial σ k →ₐ[k] k)):=by
 ext f;rw[thick_one,RingHom.mem_ker]
open Algebra in
theorem point_dimension(σ k:Type)[Field k][Finite σ]:
  dim (thick (0:σ→k) 1)=0:=by
 rw[point_ideal]
 let φ:=(aeval (0:σ→k):MvPolynomial σ k →ₐ[k] k)
 let J:=RingHom.ker φ
 let g:=Ideal.Quotient.liftₐ J φ (fun _ h=>h)
 have hg:Function.Injective g:=by
  apply(injective_iff_map_eq_zero g).mpr
  intro x hx
  obtain⟨f,rfl⟩:=Ideal.Quotient.mk_surjective x
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
 have he:=trdeg_le_of_injective g hg
 rw[quotient_dimension (RingHom.ker_isPrime φ),show trdeg k k=0 from trdeg_eq_zero] at he
 exact_mod_cast Nat.eq_zero_of_le_zero (show dim J≤0 by exact_mod_cast he)
theorem tangent_dim_lower(hp:I.IsPrime)(hm:I≤thick 0 1):
  dim I≤dim (tangent I):=by
 induction I using WellFounded.induction (wellFounded_gt (α:=Ideal R)) with
 | h I ih=>
  rcases hm.eq_or_lt with he|hl
  · rw[he,point_dimension];exact Nat.zero_le _
  obtain⟨f,hf,ha⟩:=SetLike.exists_of_lt hl
  have h₁:I⊔Ideal.span {f}≤thick 0 1:=
   sup_le hl.le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hf))
  have ht:(thick (0:σ→k) 1).IsPrime:=by rw[point_ideal];exact RingHom.ker_isPrime _
  obtain⟨P,hP,hQ⟩:=Ideal.exists_minimalPrimes_le h₁
  have hi:I<P:=lt_of_le_not_ge (le_sup_left.trans hP.le)
   (fun h=>ha (h (hP.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))))
  have he:dim P+1=dim I:=principalCut_natDegree_affineHilbertPolynomial_add_one ha hP
  have hn:NZ I f:=fun _ h=>(hp.mem_or_mem h).resolve_left ha
  have hh:=dim_reverse hn hP.le hQ
  have hz:=ih P hi hP.isPrime hQ
  omega
end Atlas71.Multi
end
end
/- AtlasGeoDim71 -/
section
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Module MvPolynomial Finset Koala73.Geometry
open scoped Classical
variable{σ τ K L ι:Type} [Field K][Field L][Algebra K L]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial σ L
variable{I:Ideal (MvPolynomial σ K)}{b:Basis ι K L}
variable{x:σ→K}{s:Finset ι}{a:ι→MvPolynomial σ K}
variable[Finite σ][IsAlgClosed K]
variable{δ:MvPolynomial σ K →ₐ[K] L}
open Algebra
theorem lift_into(L:Type)[Field L][Algebra K L](v:τ→ A)(g:MvPolynomial τ K):
  aeval (fun i=>original L (v i)) (original L g)= original L (aeval v g):=by
 induction g using MvPolynomial.induction_on with
 | C c=>simp[original]
 | add f g hf hg=>simp only[map_add,hf,hg]
 | mul_X f i hf=>rw[map_mul,map_mul,hf,map_mul,map_mul];simp[original]
theorem over_inject(L:Type)[Field L][Algebra K L](hp:I.IsPrime)
  (v:τ→ A)(h:Function.Injective ((Ideal.Quotient.mkₐ K I).comp (aeval v))):
  Function.Injective ((Ideal.Quotient.mkₐ L (overIdeal L I)).comp
   (aeval (fun i=>original L (v i)))):=by
 apply(injective_iff_map_eq_zero _).mpr
 intro g hg
 obtain⟨s,x,rfl⟩:=expand (Module.Free.chooseBasis K L) g
 rw[AlgHom.comp_apply,Ideal.Quotient.mkₐ_eq_mk,Ideal.Quotient.eq_zero_iff_mem] at hg
 simp only[map_sum,map_mul,aeval_C,algebraMap_eq,lift_into] at hg
 have hh:=(in_over (a:=fun i=>aeval v (x i)) hp).mp hg
 apply sum_eq_zero
 intro i hi
 have he:x i=0:=(map_eq_zero_iff _ h).mp (Ideal.Quotient.eq_zero_iff_mem.mpr (hh i hi))
 rw[he,map_zero,mul_zero]
theorem over_dim(L:Type)[Field L][Algebra K L](hp:I.IsPrime):
  dim I≤dim (overIdeal L I):=by
 obtain⟨d,g,hg,hfin⟩:=exists_finite_inj_algHom_of_fg K (A ⧸ I)
 have hd:dim I=d:=by
  simpa[dim,Nat.card_fin] using
   natDegree_affineHilbertPolynomial_eq_card_of_finite_of_injective g hfin hg
 choose v hv using fun i : Fin d => Ideal.Quotient.mk_surjective (g («X» i))
 have he:(Ideal.Quotient.mkₐ K I).comp (aeval v)=g:=by
  ext i;rw[AlgHom.comp_apply,aeval_X];exact hv i
 have ht:=trdeg_le_of_injective _ (over_inject L hp v (he.symm ▸ hg))
 rw[quotient_dimension (over_prime L hp)] at ht
 rw[hd]
 simpa[Cardinal.mk_fin] using ht
omit [IsAlgClosed K] in
theorem shift_dim(v:σ→K)(I:Ideal A):
  dim (I.map (around v))=dim I:=by
 have h₁:(I.map (around v)).comap (around v)=I:=
  I.comap_map_of_bijective _ ⟨around_injective v,fun f=>⟨_,around_around v f⟩⟩
 have he:=natDegree_affineHilbertPolynomial_comap_of_surjective (around v)
  (fun f=>⟨_,around_around v f⟩) (I.map (around v))
 rw[h₁] at he
 exact he.symm
theorem displacement_ideal(I:Ideal A)(δ:A →ₐ[K] L):
  I.map (displacement δ)=(overIdeal L I).map (around (atImage δ)):=by
 change _=(I.map (original L)).map (around (atImage δ)).toRingHom
 rw[Ideal.map_map];rfl
theorem displacement_dim(hp:I.IsPrime)(h:I≤RingHom.ker δ):
  dim I≤dim (tangent (I.map (displacement δ))):=by
 have hi:Function.Bijective (around (atImage δ)):=
  ⟨around_injective _,fun f=>⟨_,around_around _ f⟩⟩
 have ht:(I.map (displacement δ)).IsPrime:=by
  rw[displacement_ideal]
  letI:=over_prime L hp
  exact Ideal.map_isPrime_of_equiv (AlgEquiv.ofBijective _ hi)
 have hh:I.map (displacement δ)≤thick 0 1:=by
  apply Ideal.map_le_iff_le_comap.mpr
  intro f hf
  rw[Ideal.mem_comap,thick_at_zero,mem_pow_idealOfVars_iff']
  intro d hd
  have he:d=0:=(Finsupp.degree_eq_zero_iff d).mp (by omega)
  rw[he,displacement_zero]
  exact h hf
 apply le_trans _ (tangent_dim_lower ht hh)
 rw[displacement_ideal,shift_dim]
 exact over_dim L hp
end Atlas71.Multi
end
end
/- AtlasBranched71 -/
section
set_option maxRecDepth 10000
noncomputable section
namespace Atlas71.Multi
open Module Finset MvPolynomial Koala73.Geometry Filter
open scoped Classical
variable{σ k:Type} [Field k][Finite σ]
local notation "R" => MvPolynomial σ k
local notation "M" => idealOfVars σ k
variable{I J:Ideal (MvPolynomial σ k)}{f:MvPolynomial σ k}{m n:ℕ}
variable{τ:Type} [Finite τ]
local notation "S" => MvPolynomial τ k
variable{w:σ→ℕ}
open Algebra
theorem ascend_branch(φ:R →ₐ[k] S)(hf:Function.Injective φ)
  (hx:∀i, ∃n:ℕ,0<n∧ ∃a∈thick (0:σ→k) 1,φ a=MvPolynomial.X i^n)
  (hp:I.IsPrime)(hm:I≤thick 0 1):
  ∃J:Ideal S,J.IsPrime∧J.comap φ=I∧J≤thick 0 1:=by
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
 have hO:(thick (0:σ→k) 1).IsPrime:=by
  rw[point_ideal];exact RingHom.ker_isPrime _
 obtain⟨Q,hQ,hq,hu⟩:=Ideal.exists_ideal_over_prime_of_isIntegral
  (thick (0:σ→k) 1) J (hj'.le.trans hm)
 have he:thick (0:τ→k) 1≤Q:=by
  rw[thick_at_zero,pow_one,idealOfVars]
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  obtain⟨n,hn,a,ha,hx⟩:=hx i
  apply hq.mem_of_pow_mem (n:=n)
  rw[←hx]
  exact show a∈Q.under R from hu.ge ha
 have hh:(thick (0:τ→k) 1).IsPrime:=by
  rw[point_ideal];exact RingHom.ker_isPrime _
 have ht:=prime_eq_of_dim hh hq.ne_top he (by rw[point_dimension];exact Nat.zero_le _)
 exact⟨J,hj,hj',hQ.trans ht.ge⟩
theorem tangent_mono(h:I≤J):tangent I≤tangent J:=
 fun _ hf n=>sup_le_sup_right h _ (hf n)
theorem dim_pullback(φ:R →ₐ[k] S){J:Ideal (MvPolynomial τ k)}(hj:J.IsPrime):
  dim (J.comap φ)≤dim J:=by
 have ht:=trdeg_le_of_injective (Ideal.quotientMapₐ J φ le_rfl) Ideal.quotientMap_injective
 rw[quotient_dimension (hj.comap φ),quotient_dimension hj] at ht
 exact_mod_cast ht
theorem spread_dimension[Fintype σ](hw:∀i,0<w i)(hp:I.IsPrime)
  (hm:I≤thick 0 1):
  dim I≤dim (tangent (I.map (spread w k))):=by
 have hi:Function.Injective (spread w k):=by
  intro f g h
  ext d
  rw[←spread_read hw f d,h,spread_read hw]
 have hx:∀i, ∃n:ℕ,0<n∧ ∃a∈thick (0:σ→k) 1,spread w k a=MvPolynomial.X i^n:=
  fun i=>⟨w i,hw i,MvPolynomial.X i,by rw[thick_one,aeval_X];rfl,aeval_X _ _⟩
 obtain⟨J,hj,he,hq⟩:=ascend_branch _ hi hx hp hm
 have h:=dim_pullback (spread w k) hj
 rw[he] at h
 exact h.trans ((tangent_dim_lower hj hq).trans
  (dim_anti (tangent_mono (Ideal.map_le_iff_le_comap.mpr he.ge))))
end Atlas71.Multi
end
end
section
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
/- AtlasWeighted71 -/
section
open Module MvPolynomial Finset Koala73.Geometry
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
theorem shift_prime(hp:I.IsPrime)(δ:A →ₐ[K] L):
  (I.map (displacement δ)).IsPrime:=by
 have hi:Function.Bijective (around (atImage δ)):=
  ⟨around_injective _,fun f=>⟨_,around_around _ f⟩⟩
 rw[displacement_ideal]
 letI:=over_prime L hp
 exact Ideal.map_isPrime_of_equiv (AlgEquiv.ofBijective _ hi)
theorem shift_mem(h:I≤RingHom.ker δ):
  I.map (displacement δ)≤thick 0 1:=by
 apply Ideal.map_le_iff_le_comap.mpr
 intro f hf
 rw[Ideal.mem_comap,thick_at_zero,mem_pow_idealOfVars_iff']
 intro d hd
 have he:d=0:=(Finsupp.degree_eq_zero_iff d).mp (by omega)
 rw[he,displacement_zero]
 exact h hf
theorem weighted_image(δ:A →ₐ[K] L)(w:σ→ℕ)(I:Ideal A):
  I.map (branch δ w)=(I.map (displacement δ)).map (spread w L):=by
 change _=(I.map (displacement δ)).map (spread w L).toRingHom
 rw[Ideal.map_map];rfl
theorem weighted_dim(hw:∀i,0<w i)(hp:I.IsPrime)(h:I≤RingHom.ker δ):
  dim I≤dim (tangent (I.map (branch δ w))):=by
 rw[weighted_image]
 apply le_trans _ (spread_dimension hw (shift_prime hp δ) (shift_mem h))
 rw[displacement_ideal,shift_dim]
 exact over_dim L hp
theorem Solves.rank(hw:∀i,0<w i)(h:Solves δ w s'):
  dim (RingHom.ker δ)≤ s'.card:=
 (weighted_dim hw (RingHom.ker_isPrime δ) le_rfl).trans (local_cmp _ (h.limit hw)).1
theorem Solves.prune(hw:∀i,0<w i)(h:Solves δ w s'){i:σ}
  {f:MvPolynomial σ K}(hf:f∈RingHom.ker δ)(hi:pderiv i f∉RingHom.ker δ)
  (ht:∀j∉s',pderiv j f∈RingHom.ker δ):
  Solves δ w (s'.erase i):=by
 intro Q hq hm hz
 apply h Q hq hm
 intro j hj
 by_cases he:j=i
 · subst j
   refine solve_scale (show δ (pderiv i f)≠0 from hi)
    (sum_component (mem_univ i) (slope_in hw hf hq hm) ?_)
   intro k _ hk
   by_cases hv:k∈s'
   · exact Q.mul_mem_left _ (hz k (mem_erase.mpr ⟨hk,hv⟩))
   · have he:δ (pderiv k f)=0:=ht k hv
     simp[he]
 exact hz _ (mem_erase.mpr ⟨he,hj⟩)
theorem Solves.rigid(hw:∀i,0<w i)(h:Solves δ w s')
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
open Finset MvPolynomial Koala73.Geometry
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
theorem rigid_step[IsAlgClosed K](hp:I.IsPrime)
  (hs:letI:=hp;Solves (geomPoint I) N.w u)
  (hd:u.card=dim I)(hw:∀k∉u,N.w k≤c)
  (hf:f≠0)(ht:c*n<van N I f):Stable I j f n:=by
 let:=hp
 induction n generalizing f with
 | zero=>
  intro a ha
  rw[show a=0 by omega]
  exact(van_pos N hp hf).mp (by omega)
 | succ n ih=>
  have hv:Stable I j f n:=ih hf (by rw[Nat.mul_succ] at ht;omega)
  have ht' (k:σ) (hk:k∉u):Stable I j (pderiv k f) n:=by
   by_cases he:pderiv k f=0
   · rw[he];exact Stable.zero _ _ _
   have hl:=van_partial N hp hf he
   have hx:=hw k hk
   rw[Nat.mul_succ] at ht
   exact ih he (by omega)
  intro a ha
  by_cases hl:a≤n
  · exact hv _ hl
  have hx (k:σ) (hk:k∉u):pderiv k ((pderiv j)^[n] f)∈RingHom.ker (geomPoint I):=by
   rw[ker_geomPoint,((commute_pderiv k j).iterate_right n) f]
   exact ht' k hk _ le_rfl
  rw[show a=n+1 by omega,Function.iterate_succ_apply',←ker_geomPoint I]
  exact hs.rigid N.bound (by rw[ker_geomPoint];exact hd)
   (by rw[ker_geomPoint];exact hv n le_rfl) hx j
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
theorem smaller_var(hd:degreeOf j f≤n+1):degreeOf j (pderiv j f)≤n:=by
 apply degreeOf_le_iff.mpr
 intro a ha
 have hu:=degreeOf_le_iff.mp hd _ (support_partial ha)
 rw[Finsupp.add_apply,Finsupp.single_eq_same] at hu
 exact Nat.le_of_succ_le_succ hu
theorem x_partial(j:σ)(f:A)(a:σ →₀ ℕ):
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
theorem trim_var(hd:degreeOf j f≤n+1):
  degreeOf j (C ((n+1:ℕ):K) * f - «X» j * pderiv j f) ≤ n := by
 apply degreeOf_le_iff.mpr
 intro a ha
 by_contra! h
 rw[mem_support_iff,coeff_sub,coeff_C_mul,x_partial] at ha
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
  have ha:=ih (smaller_var hd) (by omega) hs.step
  have hb:=ih (trim_var hd) (by omega) ((hs.trunc.mul _).sub (hs.step.mul _))
  have hc:z∣C ((n+1:ℕ):K)*f:=by
   simpa using dvd_add hb (dvd_mul_of_dvd_right ha («X» j))
  have h₀:((n+1:ℕ):K)≠0:=by
   rw[Ne,CharP.cast_eq_zero_iff K p]
   exact fun h=>hn.not_ge (Nat.le_of_dvd (Nat.succ_pos _) h)
  have hu:=dvd_mul_of_dvd_right hc (C ((n+1:ℕ):K)⁻¹)
  rwa[←mul_assoc,←map_mul,inv_mul_cancel₀ h₀,map_one,one_mul] at hu
theorem var_dvd(j:σ)(h:f∣g)(h₀:g≠0):degreeOf j f≤degreeOf j g:=by
 obtain⟨k,rfl⟩:=h
 rw[degreeOf_mul_eq (left_ne_zero_of_mul h₀) (right_ne_zero_of_mul h₀)]
 exact Nat.le_add_right _ _
theorem deriv_degree(j i:σ)(f:A):degreeOf j (pderiv i f)≤degreeOf j f:=by
 apply degreeOf_le_iff.mpr
 intro a ha
 have hh:=degreeOf_le_iff.mp (le_refl (degreeOf j f)) _ (support_partial ha)
 exact(Nat.le_add_right _ ((Finsupp.single i (1:ℕ)) j)).trans (by rw[Finsupp.add_apply] at hh;exact hh)
theorem Polar.bound[Fintype σ][CharP K p][IsAlgClosed K](hp:I.IsPrime)
  (hs:letI:=hp;Solves (geomPoint I) N.w u)
  (hd:u.card=dim I)(hw:∀k∉u,N.w k≤c)(hf:Prime f)(ha:pderiv i f≠0)
  (hz:Polar I j z)(hz':degreeOf j z=0)(hu:¬ IsUnit z)
  (hv:degreeOf j f<p):van N I f≤c*max (degreeOf j f) 1:=by
 by_contra! ht
 have ht':c*degreeOf j f<van N I f:=
  (Nat.mul_le_mul_left _ (le_max_left _ _)).trans_lt ht
 have h₁:=hz.extract le_rfl hv (rigid_step hp hs hd hw hf.ne_zero ht')
 have h₂:=((hf.irreducible.dvd_iff.mp h₁).resolve_left hu).dvd
 have h₀:z≠0:=ne_zero_of_dvd_ne_zero hf.ne_zero h₁
 have he:=var_dvd j h₂ h₀
 rw[hz'] at he
 have h₃:pderiv i f∈I:=rigid_step (j:=i) hp hs hd hw hf.ne_zero
  ((Nat.mul_le_mul_left _ (le_max_right _ _)).trans_lt ht) 1 le_rfl
 have h₄:=hz _ h₃ (Nat.eq_zero_of_le_zero ((deriv_degree j i f).trans he))
 exact(partial_smaller ha).not_ge (totalDegree_le_of_dvd_of_isDomain (h₂.trans h₄) ha)
end
end
/- AtlasPrimeView71 -/
section
open Module MvPolynomial Koala73.Geometry
open scoped Classical
variable{K ι σ:Type} [Field K][Fintype ι]
local notation "R" => MvPolynomial ι K
local notation "S" => MvPolynomial σ K
variable{I:Ideal (MvPolynomial ι K)}{J:Ideal (MvPolynomial σ K)}
variable{f:MvPolynomial σ K}{g:MvPolynomial ι K}{v:ι→σ}
theorem prime_incident(hp:J.IsPrime)(hf:f≠0)(h:f∈J):
  ∃p∈J,Prime p∧p∣f:=by
 induction f using UniqueFactorizationMonoid.induction_on_prime with
 | h₁=>contradiction
 | h₂ a ha=>exact False.elim (hp.ne_top (Ideal.eq_top_of_isUnit_mem _ h ha))
 | h₃ a p ha hp' ih=>
  rcases hp.mem_or_mem h with h|h
  · exact⟨p,h,hp',dvd_mul_right _ _⟩
  obtain⟨x,hx,hx',hd⟩:=ih ha h
  exact⟨x,hx,hx',dvd_mul_of_dvd_right hd p⟩
theorem pull_factor(hv:Function.Injective v)(h:f∣rename v g)(hg:g≠0):
  ∃p:R,rename v p=f:=by
 apply exists_rename_eq_of_vars_subset_range f v hv
 intro i hi
 have hh:degreeOf i (rename v g)≠0:=by
  have h₁:=var_dvd i h ((map_ne_zero_iff _ (rename_injective v hv)).mpr hg)
  exact(Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp hi)).trans_le h₁ |>.ne'
 obtain⟨j,_,he⟩:=mem_vars_rename v g (mem_vars_iff_degreeOf_ne_zero.mpr hh)
 exact⟨j,he⟩
theorem pull_span[Nonempty ι](hv:Function.Injective v)(g:R):
  (Ideal.span {rename v g}).comap (rename v:R →ₐ[K] S)=Ideal.span {g}:=by
 let φ:S →ₐ[K] R:=rename (Function.invFun v)
 have h (x:R):φ (rename v x)=x:=by
  rw[show φ=rename (Function.invFun v) from rfl,rename_rename,
   (Function.leftInverse_invFun hv).comp_eq_id,rename_id_apply]
 ext x
 rw[Ideal.mem_comap,Ideal.mem_span_singleton,Ideal.mem_span_singleton]
 exact⟨fun hh=>by simpa only[h] using map_dvd φ hh,map_dvd _⟩
theorem prime_view[Infinite K][Nonempty ι](hp:J.IsPrime)(hv:Function.Injective v)
  (hd:dim (J.comap (rename v:R →ₐ[K] S))+1=Fintype.card ι):
  ∃g:R,Prime (rename v g)∧J.comap (rename v:R →ₐ[K] S)=Ideal.span {g}:=by
 let I:=J.comap (rename v:R →ₐ[K] S)
 have hh:I≠ ⊥ := by
  intro h
  change dim I+1=_ at hd
  rw[h,dim_zero_ideal] at hd;omega
 obtain⟨x,hx,hx'⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hh
 obtain⟨f,hf,hp',h⟩:=prime_incident hp ((map_ne_zero_iff _ (rename_injective v hv)).mpr hx') hx
 obtain⟨g,rfl⟩:=pull_factor hv h hx'
 have pg:=(Ideal.isPrime_span_singleton_of_prime hp').comap (rename v:R →ₐ[K] S)
 rw[pull_span hv] at pg
 have h₀:g≠0:=fun h=>hp'.ne_zero (by simp[h])
 have h₁:dim (Ideal.span {g})≤dim I:=by
  have ht:=(NZ.bot h₀).cut_dim (n:=dim I) (by rw[dim_zero_ideal];exact hd.ge)
  rwa[bot_sup_eq] at ht
 exact⟨g,hp',(prime_eq_of_dim pg (hp.comap _).ne_top
  (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hf)) h₁).symm⟩
end
end Atlas71.Multi
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Atlas71 Atlas71.Multi Koala73.Geometry MvPolynomial
open scoped Classical
variable{P:Ideal R}{F:R}{d:ℕ}
section
local notation "P4" => MvPolynomial (Fin 4) Ω
local notation "π" => (rename planeVar : MvPolynomial (Fin 4) Ω →ₐ[Ω] R)
variable{f:MvPolynomial (Fin 4) Ω}
/- AtlasPlaneRead71 -/
section
theorem planeVar_inj:Function.Injective planeVar:=Fin.succAbove_right_injective
theorem plane_pre(hf:degreeOf 2 F=0):∃f,π f=F:=by
 apply exists_rename_eq_of_vars_subset_range _ _ planeVar_inj
 intro i hi
 exact Fin.exists_succAbove_eq (by rintro rfl;exact(mem_vars_iff_degreeOf_ne_zero.mp hi) hf)
theorem plane_free(f:P4):degreeOf 2 (π f)=0:=by
 by_contra h
 obtain⟨i,_,he⟩:=mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.mpr h)
 exact Fin.succAbove_ne _ _ he
theorem plane_x(f:P4):planeX (π f)=tops f 0:=by
 rw[planeX,wt,support_rename_of_injective planeVar_inj,Finset.sup_image]
 apply Finset.sup_congr rfl
 intro a ha
 have hh:Finsupp.mapDomain planeVar a 2=0:=by
  apply Nat.eq_zero_of_le_zero
  apply degreeOf_le_iff.mp (plane_free f).le
  rw[support_rename_of_injective planeVar_inj]
  exact Finset.mem_image_of_mem _ ha
 change Finsupp.mapDomain planeVar a (planeVar 0)+Finsupp.mapDomain planeVar a (planeVar 1) +
  Finsupp.mapDomain planeVar a 2=_
 rw[Finsupp.mapDomain_apply_of_injective planeVar_inj,Finsupp.mapDomain_apply_of_injective
  planeVar_inj,hh,add_zero]
 simp[trapWeight]
theorem top_var(i:Fin 4)(hi:i≠0)(f:P4):
  tops f i=degreeOf (planeVar i) (π f):=by
 rw[degreeOf_rename_of_injective planeVar_inj]
 apply le_antisymm
 · refine Finset.sup_le (fun a ha=> ?_)
   simpa[trapWeight,hi] using degreeOf_le_iff.mp (le_refl (degreeOf i f)) a ha
 · apply degreeOf_le_iff.mpr
   intro a ha
   exact(show a i=trapWeight i a from by simp[trapWeight,hi]).le.trans
    (Finset.le_sup (f:=trapWeight i) ha)
theorem plane_test(he:planeIdeal P=Ideal.span {f})(Q:R)(hq:degreeOf 2 Q=0):
  Q∈P↔π f∣Q:=by
 obtain⟨g,rfl⟩:=plane_pre hq
 change g∈planeIdeal P↔_
 rw[he,←pull_span planeVar_inj f,Ideal.mem_comap,Ideal.mem_span_singleton]
theorem trap_carry(i:Fin 4)(hi:i≠1):
  carry π (trapDirs Ω i)=varied Ω (MvPolynomial.X (planeVar i):R):=by
 have he:trapezoid (unitAt i)=cubeSet (unitAt i):=by
  ext a
  simp only[trapezoid,cubeSet,Set.mem_setOf_eq]
  have hz:unitAt i 1=0:=by simp[unitAt,Ne.symm hi]
  constructor
  · rintro ⟨hu,hv,hs,ht⟩ k
    rw[hz] at hu
    have h0:a 0≤unitAt i 0:=by omega
    fin_cases k<;>first | exact h0 | exact hv | exact hs | exact ht
  · intro h
    exact⟨add_le_add (h 0) (h 1),h 1,h 2,h 3⟩
 have hh:trapDirs Ω i=cubeDirs Ω i:=by rw[trapDirs,trap,he];rfl
 rw[hh,cube_unit,carry,Submodule.map_span,varied]
 simp only[Set.image_insert_eq,Set.image_singleton,AlgHom.toLinearMap_apply,map_one,rename_X]
theorem seed_wt(i:Fin 2)(F:R):wt (seedF slots i) F=degreeOf (seedSlot slots i) F:=by
 apply le_antisymm
 · exact Finset.sup_le (fun a ha=>degreeOf_le_iff.mp le_rfl a ha)
 · exact degreeOf_le_iff.mpr (fun a ha=>Finset.le_sup (f:=seedF slots i) ha)
theorem plane_uv_mem{d:ℕ}(F:R):
  F∈frame d 1↔planeX F≤d∧degreeOf 1 F≤1∧degreeOf 2 F=0 ∧
   degreeOf 3 F≤0∧degreeOf 4 F≤0:=by
 rw[frame,box_mem]
 have ht:wt (idxF slots) F≤1↔degreeOf 1 F≤1∧degreeOf 2 F=0:=by
  constructor
  · intro hh
    have hu (a:Fin 5 →₀ ℕ) (ha:a∈F.support):a 1+2*a 2≤1:=
     (Finset.le_sup (f:=idxF slots) ha).trans hh
    exact⟨degreeOf_le_iff.mpr (fun a ha=>by have:=hu a ha;omega),
     Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr (fun a ha=>by have:=hu a ha;omega))⟩
  · rintro ⟨ha,hb⟩
    apply Finset.sup_le
    intro a hx
    change a 1+2*a 2≤1
    have hh:=degreeOf_le_iff.mp ha a hx
    have hg:=degreeOf_le_iff.mp hb.le a hx
    omega
 simp only[ht,seed_wt,Fin.forall_fin_two,and_assoc]
 rfl
theorem trap_uv:carry π (trapDirs Ω 1)=frame 1 1:=by
 have hh (f:P4):f∈trapDirs Ω 1↔π f∈frame 1 1:=by
  rw[trapDirs,trap_mem,plane_uv_mem,plane_x,top_var 1 Dp,top_var 2 Dp,
   top_var 3 Dp,plane_free]
  simp only[unitAt,↓reduceIte,zero_add,ne_eq,Fin.reduceEq,true_and]
  rfl
 ext F
 constructor
 · rintro ⟨f,hf,rfl⟩
   exact(hh f).mp hf
 · intro hf
   obtain⟨f,rfl⟩:=plane_pre ((plane_uv_mem F).mp hf).2.2.1
   exact⟨f,(hh f).mpr hf,rfl⟩
end
/- AtlasPlane71 -/
section
theorem plane_law(hp:P.IsPrime)(hd:dim P=3)(hq:dim (planeIdeal P)=3):
  ∃F d,PlaneLaw P F d:=by
 obtain⟨f,hf,he⟩:=prime_view hp planeVar_inj (show dim (planeIdeal P)+1 =
  Fintype.card (Fin 4) by rw[hq,Fintype.card_fin])
 have h₀:f≠0:=fun h=>hf.ne_zero (by simp[h])
 obtain⟨d,hd',hu⟩:=projection_degree hp π (hd.trans hq.symm)
 have hr (l:List (Fin 4)) (hl:l.length=3) (j:Fin 4)
   (hs:∀k,steps l (trapCost (tops f)) k=2*tops f j):
   mixed P (l.map (carry π ∘ trapDirs Ω))=(d:ℚ)*tops f j:=by
  have hg:ProperList (l.map (trapDirs Ω)):=by
   intro A hA
   obtain⟨i,_,rfl⟩:=List.mem_map.mp hA
   exact(trap_valid Ω).1 i
  have ht:=hu _ hg (by rw[List.length_map,hl];exact hq.le)
  rw[List.map_map,he,trap_symbol _ h₀ hl _ hs] at ht
  exact ht
 have ht0:(carry π ∘ trapDirs Ω) 0=varied Ω (MvPolynomial.X 0:R):=trap_carry 0 Dp
 have ht1:(carry π ∘ trapDirs Ω) 1=frame 1 1:=trap_uv
 have ht2:(carry π ∘ trapDirs Ω) 2=S:=(trap_carry 2 Dp).trans S_varied.symm
 have ht3:(carry π ∘ trapDirs Ω) 3=T:=(trap_carry 3 Dp).trans T_varied.symm
 refine⟨π f,d,hf.irreducible,plane_free f,plane_test he,hd',?_,?_,?_,?_⟩
 · have h:=hr [0,2,3] rfl 1 (trap_step1 _)
   simp only[List.map_cons,List.map_nil,ht0,ht2,ht3,top_var 1 Dp] at h
   exact h
 · have h:=hr [1,2,3] rfl 0 (trap_step0 _)
   simp only[List.map_cons,List.map_nil,ht1,ht2,ht3,←plane_x] at h
   exact h
 · have h:=hr [1,1,2] rfl 3 (trap_step3 _)
   simp only[List.map_cons,List.map_nil,ht1,ht2,top_var 3 Dp] at h
   exact h
 · have h:=hr [1,1,3] rfl 2 (trap_step2 _)
   simp only[List.map_cons,List.map_nil,ht1,ht3,top_var 2 Dp] at h
   exact h
theorem PlaneLaw.polar(q:PlaneLaw P F d):Polar P 2 F:=
 fun Q hQ hd=>(q.test Q hd).mp hQ
end
/- AtlasWidth71 -/
section
theorem trap_width2(e d:G (Fin 4)):steps [0,1,3] (trapCost e) d=2*e 2:=by
 simp[steps,step,trapCost,trapSize,unitAt]
 ring
theorem trap_width3(e d:G (Fin 4)):steps [0,1,2] (trapCost e) d=2*e 3:=by
 simp[steps,step,trapCost,trapSize,unitAt]
 ring
def axisU:=varied Ω (MvPolynomial.X 0:R)
theorem plane_widths(hp:P.IsPrime)(hd:dim P=3)(hq:dim (planeIdeal P)=3):
  mixed P [axisU,frame 1 1,S]=mixed P [frame 1 1,frame 1 1,S] ∧
  mixed P [axisU,frame 1 1,T]=mixed P [frame 1 1,frame 1 1,T]:=by
 obtain⟨f,hf,he⟩:=prime_view hp planeVar_inj (show dim (planeIdeal P)+1 =
  Fintype.card (Fin 4) by rw[hq,Fintype.card_fin])
 have h₀:f≠0:=fun h=>hf.ne_zero (by simp[h])
 obtain⟨d,hd',hu⟩:=projection_degree hp π (hd.trans hq.symm)
 have hr (l:List (Fin 4)) (hl:l.length=3) (j:Fin 4)
   (hs:∀k,steps l (trapCost (tops f)) k=2*tops f j):
   mixed P (l.map (carry π ∘ trapDirs Ω))=(d:ℚ)*tops f j:=by
  have hg:ProperList (l.map (trapDirs Ω)):=by
   intro A hA
   obtain⟨i,_,rfl⟩:=List.mem_map.mp hA
   exact(trap_valid Ω).1 i
  have ht:=hu _ hg (by rw[List.length_map,hl];exact hq.le)
  rw[List.map_map,he,trap_symbol _ h₀ hl _ hs] at ht
  exact ht
 have ht0:(carry π ∘ trapDirs Ω) 0=varied Ω (MvPolynomial.X 0:R):=trap_carry 0 Dp
 have ht1:(carry π ∘ trapDirs Ω) 1=frame 1 1:=trap_uv
 have ht2:(carry π ∘ trapDirs Ω) 2=S:=(trap_carry 2 Dp).trans S_varied.symm
 have ht3:(carry π ∘ trapDirs Ω) 3=T:=(trap_carry 3 Dp).trans T_varied.symm
 constructor
 · have ha:=hr [0,1,2] rfl 3 (trap_width3 _)
   have hb:=hr [1,1,2] rfl 3 (trap_step3 _)
   have hx:=ha.trans hb.symm
   simp only[List.map_cons,List.map_nil,ht0,ht1,ht2] at hx
   exact hx
 · have ha:=hr [0,1,3] rfl 2 (trap_width2 _)
   have hb:=hr [1,1,3] rfl 2 (trap_step2 _)
   have hx:=ha.trans hb.symm
   simp only[List.map_cons,List.map_nil,ht0,ht1,ht3] at hx
   exact hx
theorem axisU_good:Good axisU:=varied_good _
theorem axisU_in:axisU≤frame 1 0:=by
 apply Submodule.span_le.mpr
 rintro x (rfl|hx)
 · exact(frame_good 1 0).1
 · obtain rfl:x=MvPolynomial.X 0:=hx
   simpa using frame_mem (a:=1) (b:=0) (c:=0) (d:=1) (w:=0) Dp Dp
theorem axisU_cap(m:ℕ):axisU^m≤frame 1 0^m:=by
 induction m with
 | zero=>simp
 | succ n ih=>
  rw[pow_succ,pow_succ]
  exact(mul_le_mul_left ih axisU).trans (mul_le_mul_right axisU_in _)
set_option backward.isDefEq.respectTransparency true in
theorem axis_slab_gen(r s:ℕ)(hr:r+s≤88024)(hs:s≤28896):
  axisU^r * frame 1 1^s ≤ «Y» := by
 apply Submodule.mul_le.mpr
 intro f hf g hg
 have h₀:f∈frame 1 0^r:=axisU_cap r hf
 have h₁:=box_pow slots (m:=r) (D:=1) (w:=0) (A:=![0,0]) h₀
 have h₂:=box_pow slots (m:=s) (D:=1) (w:=1) (A:=![0,0]) hg
 have h₃:=box_mul slots h₁ h₂
 exact box_incl slots (D':=88024) (w':=28896) (A':=![0,0]) (by simpa using hr)
  (by simpa using hs) (by intro i;fin_cases i<;>simp) h₃
theorem axis_mix_gen(r s:ℕ)(hr:r+s≤88024)(hs:s≤28896)
  {l:List System}(hl:ProperList l)(hd:dim P≤l.length+1):
  r * mixed P (axisU::l) + s * mixed P (frame 1 1::l) ≤ mixed P («Y»::l) := by
 have hh:=mixed_mono hl hd ((axisU_good.pow r).mul ((frame_good 1 1).pow s))
  (frame_good 88024 28896) (axis_slab_gen r s hr hs)
 rw[mixed_mul hl hd (axisU_good.pow r) ((frame_good 1 1).pow s),mixed_pow hl hd axisU_good,
  mixed_pow hl hd (frame_good 1 1)] at hh
 exact hh
theorem axis_mix{l:List System}(hl:ProperList l)(hd:dim P≤l.length+1):
  59128 * mixed P (axisU::l) + 28896 * mixed P (frame 1 1::l) ≤ mixed P («Y»::l) := by
 simpa only[Nat.cast_ofNat] using axis_mix_gen 59128 28896 Dp Dp hl hd
end
end
/- AtlasPlaneBound71 -/
section
open Iris71.Dual (θ)
variable{D D' D₀:System}
theorem three_swap(hd:dim P=3)(hD:Good D)(hD':Good D')(hZ:Good D₀):
  mixed P [D,D',D₀]=mixed P [D',D,D₀]:=by
 have h:ProperList [D,D',D₀]:=by
  simp only[ProperList,List.mem_cons,List.not_mem_nil,or_false]
  rintro _ (rfl|rfl|rfl)<;>assumption
 exact mixed_perm h (by simp[hd]) (List.Perm.swap _ _ _)
theorem axis_bilinear(hd:dim P=3)(hZ:Good D₀)
  (hw:mixed P [axisU,frame 1 1,D₀]=mixed P [frame 1 1,frame 1 1,D₀]):
  (2*θ-θ^2)*mixed P [frame 1 1,frame 1 1,D₀] ≤
   mixed P [«Y»,«Y»,D₀] / 88024^2 := by
 have hD : Good «Y» := frame_good 88024 28896
 have hU:=axisU_good
 have hV:=frame_good 1 1
 have ht:ProperList [D₀]:=by simp[ProperList,hZ]
 have hl {W:System} (h:Good W):=axis_mix (ht.cons h) (P:=P) (by simp[hd])
 have hu:=hl hU
 have hv:=hl hV
 have hy:=hl hD
 rw[three_swap hd hV hU hZ,hw] at hu
 rw[hw] at hv
 rw[three_swap hd hU hD hZ,three_swap hd hV hD hZ] at hy
 have hh:=mixed_nonneg ((ht.cons hU).cons hU) (I:=P) (by simp[hd])
 unfold θ
 linarith only[hu,hv,hy,hh]
theorem PlaneLaw.lowerG(q:PlaneLaw P F d)(hd:dim P=3):
  (d:ℚ)*(θ*planeX F+(1-θ)*planeY F)≤degreeG P:=by
 have ht:ProperList [S,T]:=by
  have hs:Good S:=box_good ..
  have ht:Good T:=box_good ..
  simp[ProperList,hs,ht]
 have hl:=axis_mix ht (P:=P) (by simp[hd])
 rw[axisU,q.value,q.total] at hl
 unfold θ degreeG
 linarith only[hl]
theorem PlaneLaw.lowerI(q:PlaneLaw P F d)(hp:P.IsPrime)(hd:dim P=3)
  (hq:dim (planeIdeal P)=3):
  (2*θ-θ^2)*((d:ℚ)*planeB F)≤degreeI P:=by
 rw[←q.first]
 exact axis_bilinear hd (show Good S from box_good ..) (plane_widths hp hd hq).1
theorem PlaneLaw.lowerJ(q:PlaneLaw P F d)(hp:P.IsPrime)(hd:dim P=3)
  (hq:dim (planeIdeal P)=3):
  (2*θ-θ^2)*((d:ℚ)*planeA F)≤degreeJ P:=by
 rw[←q.second]
 exact axis_bilinear hd (show Good T from box_good ..) (plane_widths hp hd hq).2
end
end Iris71.Geo
namespace Iris71.Plane
/- IrisPlaneBivar -/
section
open Polynomial
open scoped Polynomial.Bivariate
variable{k:Type} [Field k]
abbrev Triple(k:Type) [Field k]:=MvPolynomial (Fin 3) k
def insertUV(k:Type)[Field k]:k[X][Y] →ₐ[k] Triple k:=
 aevalAeval (MvPolynomial.X 0) (MvPolynomial.X 1)
def takeUV(k:Type)[Field k]:Triple k →ₐ[k] k[X][Y]:=
 MvPolynomial.aeval ![Polynomial.C (Polynomial.X:Polynomial k),(Polynomial.X:Polynomial (Polynomial k)),0]
theorem take_insert(P:k[X][Y]):takeUV k (insertUV k P)=P:=by
 have h:(takeUV k).comp (insertUV k)=AlgHom.id k _:=by
  apply(aevalAevalEquiv k k[X][Y]).symm.injective
  simp only[aevalAevalEquiv_symm_apply,AlgHom.comp_apply,AlgHom.id_apply,insertUV,
   aevalAeval_X,aevalAeval_Y,takeUV,MvPolynomial.aeval_X]
  rfl
 exact DFunLike.congr_fun h P
theorem insert_take{F:Triple k}(hw:MvPolynomial.degreeOf 2 F=0):
  insertUV k (takeUV k F)=F:=by
 let g:=(insertUV k).comp (takeUV k)
 let i:=AlgHom.id k (Triple k)
 apply MvPolynomial.hom_congr_vars (f₁:=g.toRingHom) (f₂:=i.toRingHom) (p₁:=F) _ _ rfl
 · ext c:1
   exact(g.commutes c).trans (i.commutes c).symm
 intro j hj _
 change insertUV k (takeUV k (MvPolynomial.X j))=MvPolynomial.X j
 rw[takeUV,MvPolynomial.aeval_X]
 fin_cases j
 · exact aevalAeval_X (R:=k) _ _
 · exact aevalAeval_Y (R:=k) _ _
 exact(MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hj hw).elim
theorem take_prime{F:Triple k}(hw:MvPolynomial.degreeOf 2 F=0)
  (hp:Prime F):Prime (takeUV k F):=by
 constructor
 · intro hh
   exact hp.ne_zero ((insert_take hw).symm.trans (by rw[hh,map_zero]))
 constructor
 · intro hh
   exact hp.not_isUnit ((insert_take hw) ▸ hh.map (insertUV k))
 intro a b hab
 have ht:=map_dvd (insertUV k) hab
 rw[map_mul,insert_take hw] at ht
 rcases hp.dvd_or_dvd ht with h|h
 · left
   have he:=map_dvd (takeUV k) h
   rwa[take_insert] at he
 right
 have he:=map_dvd (takeUV k) h
 rwa[take_insert] at he
def spot(i j:ℕ):Fin 3 →₀ ℕ:=Finsupp.single 0 i+Finsupp.single 1 j
theorem spot_eq{i j m n:ℕ}:spot i j=spot m n↔i=m∧j=n:=by
 constructor
 · intro he
   have h₀:=DFunLike.congr_fun he 0
   have h₁:=DFunLike.congr_fun he 1
   simp[spot] at h₀ h₁
   exact⟨h₀,h₁⟩
 rintro ⟨rfl,rfl⟩;rfl
theorem insert_coeff(P:k[X][Y])(i j:ℕ):
  (insertUV k P).coeff (spot i j)=(P.coeff j).coeff i:=by
 induction P using Polynomial.induction_on' with
 | add p q hp hq=>rw[map_add,MvPolynomial.coeff_add,coeff_add,coeff_add,hp,hq]
 | monomial n p=>
  induction p using Polynomial.induction_on' with
  | add p q hp hq=>rw[map_add,map_add,MvPolynomial.coeff_add,coeff_add,coeff_add,hp,hq]
  | monomial m a=>
   have h:insertUV k (monomial n (monomial m a))=MvPolynomial.monomial (spot m n) a:=by
    rw[←C_mul_X_pow_eq_monomial,map_mul,map_pow,insertUV,aevalAeval_C,aevalAeval_Y,
     ←C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_X,aeval_C]
    rw[MvPolynomial.algebraMap_eq,MvPolynomial.X_pow_eq_monomial,
     MvPolynomial.X_pow_eq_monomial,MvPolynomial.C_mul_monomial,
     MvPolynomial.monomial_mul_monomial,mul_one,mul_one]
    rfl
   simp only[h,MvPolynomial.coeff_monomial,spot_eq,coeff_monomial]
   by_cases hn:n=j
   · subst n
     simp[coeff_monomial,Finsupp.single_apply,eq_comm]
   simp[hn,Ne.symm hn]
end
/- IrisPlaneBidegree -/
section
open Polynomial Atlas71 Atlas71.Multi
open scoped Polynomial.Bivariate
variable{k:Type} [Field k]{F:Triple k}
theorem uv_coeff(hw:MvPolynomial.degreeOf 2 F=0)(i j:ℕ):
  F.coeff (spot i j)=((takeUV k F).coeff j).coeff i:=by
 simpa only[insert_take hw] using insert_coeff (takeUV k F) i j
theorem uv_support(hw:MvPolynomial.degreeOf 2 F=0)
  {a:Fin 3 →₀ ℕ}(ha:a∈F.support):a=spot (a 0) (a 1):=by
 have he:a 2=0:=Nat.eq_zero_of_le_zero (MvPolynomial.degreeOf_le_iff.mp hw.le a ha)
 ext i;fin_cases i<;>simp[spot,he]
theorem uv_vert(hw:MvPolynomial.degreeOf 2 F=0):
  (takeUV k F).natDegree=MvPolynomial.degreeOf 1 F:=by
 apply le_antisymm
 · apply natDegree_le_iff_coeff_eq_zero.mpr
   intro j hj
   ext i
   rw[coeff_zero,←uv_coeff hw]
   by_contra hn
   have hh:=(MvPolynomial.degreeOf_le_iff (n:=1)).mp le_rfl _
    (MvPolynomial.mem_support_iff.mpr hn)
   simp[spot] at hh
   exact(not_le.mpr hj) hh
 apply MvPolynomial.degreeOf_le_iff.mpr
 intro a ha
 by_contra! hn
 have he:=MvPolynomial.mem_support_iff.mp ha
 rw[uv_support hw ha,uv_coeff hw,coeff_eq_zero_of_natDegree_lt hn,coeff_zero] at he
 exact he rfl
theorem uv_total(hw:MvPolynomial.degreeOf 2 F=0):
  total (takeUV k F)=wt (fun m=>m 0+m 1+m 2) F:=by
 apply le_antisymm
 · apply total_le_iff.mpr
   intro i j hij
   rw[←uv_coeff hw]
   by_contra hn
   have hh:=Finset.le_sup (f:=fun m:Fin 3 →₀ ℕ=>m 0+m 1+m 2)
    (MvPolynomial.mem_support_iff.mpr hn)
   apply not_le.mpr hij
   simpa[spot,wt] using hh
 apply Finset.sup_le
 intro a ha
 have h₂:=Nat.eq_zero_of_le_zero (MvPolynomial.degreeOf_le_iff.mp hw.le a ha)
 rw[h₂,add_zero]
 by_contra! hn
 have he:=MvPolynomial.mem_support_iff.mp ha
 rw[uv_support hw ha,uv_coeff hw,total_le_iff.mp le_rfl _ _ hn] at he
 exact he rfl
end
end Iris71.Plane
namespace Iris71.Geo
/- IrisGeoCartesian -/
section
open Module Submodule Atlas71.Multi Iris71.Dual
open Koala73.Geometry (dim)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable{C:Ideal R}{P:Phase}{b:K}{G:Decoders}{Γ t:Finset K}
variable{h d w:ℕ}{η τ D:ℚ}
structure Reading(C:Ideal R) (D:ℚ):Prop where
 basis:∀(E:Type) [Field E] [Algebra Ω E] [Algebra (Generic 2) E]
  [IsScalarTower Ω (Generic 2) E][Module.Finite (Generic 2) E]
  (f:R →ₐ[Ω] E),Fibre2 C f→ ∃d w:ℕ,1≤d∧(d:ℚ)≤D ∧
   88024*(w:ℚ)≤28896*D∧span (Generic 2) (f '' (frame d w:Set R))= ⊤
theorem Reading.payment_at(q:Reading C D){δ:ℚ}(hδ:δ=101/100∨(δ=1∧D≤600))(hp:C.IsPrime)(hd:dim C=2)(hi:seedIdeal C= ⊥)
  (hH:surfaceJ C≤3490000)(hn:surfaceN C<p7000)
  (hg:On G b C Γ)(pk:Packet G b t h)(ht:Tuning P h)(hΓ:Γ⊆t)
  (hL:P.L≤72936)(hu:δ*D≤3252):
  (surfaceSheet C hd.le Γ.card).Span P (δ*D):=by
 apply via_surface hp hd hi
 intro E _ _ _ _ _ f hf
 obtain⟨d,w,h₁,hD,hw,hz⟩:=q.basis E f hf
 have hδ₀:0≤δ:=by rcases hδ with rfl|⟨rfl,_⟩<;>norm_num
 have h₀:=(Nat.cast_nonneg d).trans hD
 apply sheet_span hd.le hL (by positivity) hu
 exact hf.samples hδ hp hd hi hz h₁ hD hw hH hn hg pk ht hΓ
theorem Reading.payment(q:Reading C D)(hp:C.IsPrime)(hd:dim C=2)(hi:seedIdeal C= ⊥)
  (hH:surfaceJ C≤3490000)(hn:surfaceN C<p7000)
  (hg:On G b C Γ)(pk:Packet G b t h)(ht:Tuning P h)(hΓ:Γ⊆t)
  (hL:P.L≤72936)(hu:101/100*D≤3252):
  (surfaceSheet C hd.le Γ.card).Span P (val 101000000*D):=by
 rw[show val 101000000=101/100 by norm_num[val,Certificate.rat,unit]]
 exact q.payment_at (Or.inl rfl) hp hd hi hH hn hg pk ht hΓ hL hu
def cartDegree(η τ:ℚ):=(η+2)/(τ-val 250000)
theorem cartesian_size(hη:η≤E₁)(hτ:val 820000<τ):
  101/100*cartDegree η τ≤3252:=by
 have hp:0<τ-val 250000:=by
  norm_num[val,Certificate.rat,unit] at hτ ⊢
  linarith only[hτ]
 rw[cartDegree,←mul_div_assoc]
 apply(div_le_iff₀ hp).mpr
 norm_num[val,Certificate.rat,unit,E₁] at hτ hη ⊢
 linarith only[hτ,hη]
theorem Surface.cartesian(s:Surface C)(q:Reading C (cartDegree η τ))
  (hH:surfaceJ C≤3490000)(hn:surfaceN C<p7000)
  (hg:On G b C Γ)(pk:Packet G b t h)(ht:Tuning P h)(hΓ:Γ⊆t)
  (hL:P.L≤72936)(hη:η≤E₁)(hτ:val 820000<τ):
  (surfaceSheet C s.size.le Γ.card).Cartesian P η τ:=
 by
  refine⟨q.payment s.prime s.size s.seeds hH hn hg pk ht hΓ hL (cartesian_size hη hτ),?_⟩
  intro he
  have h₀:=q.payment_at (δ:=1) (Or.inr ⟨rfl,he⟩) s.prime s.size s.seeds hH hn hg pk ht hΓ hL
   (by change 1*cartDegree η τ≤3252;linarith only[show cartDegree η τ≤600 from he])
  simpa[cartDegree] using h₀
end
section
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry
/- IrisPlaneProjection -/
section
open MvPolynomial (aeval)
variable{C J:Ideal R}{keep:Bool}
def mask(keep:Bool):R →ₐ[Ω] R:=
 aeval ![MvPolynomial.X 0,if keep then MvPolynomial.X 1 else 0,0,MvPolynomial.X 3,MvPolynomial.X 4]
def projected(keep:Bool)(J:Ideal R):=J.comap (mask keep)
theorem mask_seed(k:Bool)(i:Fin 2):mask k (seedPoly slots Ω i)=seedPoly slots Ω i:=by
 rw[mask,seedPoly,MvPolynomial.aeval_X]
 fin_cases i<;>rfl
theorem mask_S(k:Bool):mask k (MvPolynomial.X 3)=MvPolynomial.X 3:=mask_seed k 0
theorem mask_T(k:Bool):mask k (MvPolynomial.X 4)=MvPolynomial.X 4:=mask_seed k 1
theorem projected_seed(hi:seedIdeal C= ⊥)(k:Bool):
  seedIdeal (projected k C)= ⊥ := by
 have he:(mask k).comp Cut.st=Cut.st:=by
  ext i:1
  rw[AlgHom.comp_apply,MvPolynomial.aeval_X,mask_seed]
 rw[seedIdeal,projected]
 change (C.comap (mask k)).comap (MvPolynomial.rename (fun i=>slots (.inr i)))= ⊥
 rw[←seed_eq]
 change C.comap ((mask k).comp Cut.st)= ⊥
 rw[he]
 exact independent_slots hi
open Algebra in
theorem comap_dimension(hp:J.IsPrime)(π:R →ₐ[Ω] R):dim (J.comap π)≤dim J:=by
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
 rw[quotient_dimension (hp.comap π),quotient_dimension hp] at ht
 exact_mod_cast ht
theorem projected_dimension(hp:C.IsPrime)(hd:dim C=2)(hi:seedIdeal C= ⊥)(k:Bool):
  dim (projected k C)=2:=by
 have hh:dim (projected k C)≤2:=(comap_dimension hp (mask k)).trans hd.le
 have hm:=generic_dimension slots (show(projected k C).IsPrime from hp.comap _)
  (independent_slots (projected_seed hi k))
 rw[Fintype.card_fin] at hm
 omega
theorem projected_varies(hs:Nonconstant J 3)(k:Bool):Nonconstant (projected k J) 3:=by
 intro a ha
 rw[projected,Ideal.mem_comap,map_sub,mask_S] at ha
 rw[show MvPolynomial.C a=algebraMap Ω R a from rfl,AlgHom.commutes] at ha
 exact hs a ha
theorem projected_line(hp:J.IsPrime)(hd:dim J=1)(hs:Nonconstant J 3)(k:Bool):
  dim (projected k J)=1:=by
 have hh:dim (projected k J)≤1:=(comap_dimension hp (mask k)).trans hd.le
 have h:=(show(projected k J).IsPrime from hp.comap _)
 have hm:=generic_dimension slotsS h (independent_slotsS h (projected_varies hs k))
 rw[Fintype.card_fin] at hm
 omega
theorem projected_graph(he:pEquation∈J)(k:Bool):pEquation∈projected k J:=by
 rw[projected,Ideal.mem_comap,pEquation,map_sub,map_pow,mask_S,mask_T]
 exact he
end
/- IrisPlaneCarry -/
section
variable{C:Ideal R}{k:Bool}{d w:ℕ}
theorem mask_monomial(k:Bool)(m:Fin 5 →₀ ℕ)(hm:m∈box slots d w ![0,0]):
  mask k (MvPolynomial.monomial m 1)=0 ∨
   ∃a b:ℕ,a+b≤d∧b≤(if k then w else 0) ∧
   mask k (MvPolynomial.monomial m 1)=MvPolynomial.X 0^a*MvPolynomial.X 1^b:=by
 have he:MvPolynomial.monomial m (1:Ω) =
   (MvPolynomial.X 0:R)^(m 0)*MvPolynomial.X 1^(m 1)*MvPolynomial.X 2^(m 2):=by
  rw[MvPolynomial.X_pow_eq_monomial,MvPolynomial.X_pow_eq_monomial,
   MvPolynomial.X_pow_eq_monomial,MvPolynomial.monomial_mul_monomial,
   MvPolynomial.monomial_mul_monomial,one_mul,one_mul]
  exact congrArg (fun m=>MvPolynomial.monomial m (1:Ω)) (junior m hm)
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
theorem mask_frame(k:Bool)(d w:ℕ):
  carry (mask k) (frame d w)≤frame d w:=by
 rw[carry,frame,boxSpace,MvPolynomial.restrictSupport_eq_span,Submodule.map_span]
 apply span_le.mpr
 rintro _ ⟨_,⟨m,hm,rfl⟩,rfl⟩
 rw[←MvPolynomial.restrictSupport_eq_span,AlgHom.toLinearMap_apply]
 rcases mask_monomial k m hm with hh|⟨a,b,hd,hw,he⟩
 · rw[hh];exact zero_mem _
 rw[he]
 have hi:b+2*0≤w:=by split at hw<;>omega
 simpa only[pow_zero,mul_one] using! frame_mem hd (c:=0) hi
theorem mask_carry_S(k:Bool):carry (mask k) S=S:=by
 rw[S_varied,carry,varied,Submodule.map_span]
 simp only[Set.image_insert_eq,Set.image_singleton,AlgHom.toLinearMap_apply,map_one,mask_S]
theorem mask_carry_T(k:Bool):carry (mask k) T=T:=by
 rw[T_varied,carry,varied,Submodule.map_span]
 simp only[Set.image_insert_eq,Set.image_singleton,AlgHom.toLinearMap_apply,map_one,mask_T]
theorem projected_mixed(hp:C.IsPrime)(hd:dim C=2)(hi:seedIdeal C= ⊥)(k:Bool)
  {A B:System}(ha:Good A)(hb:Good B)
  (hle:carry (mask k) A≤A)(he:carry (mask k) B=B):
  mixed (projected k C) [A,B]≤ mixed C [A,B]:=by
 have hd':=projected_dimension hp hd hi k
 have hl:ProperList [B]:=by simpa[ProperList] using hb
 obtain⟨e,he',hu⟩:=projection_degree hp (mask k) (hd.trans hd'.symm)
 have hh:=hu [A,B] (hl.cons ha) hd'.le
 rw[List.map_cons,List.map_cons,List.map_nil,he] at hh
 have hn:=mixed_nonneg (I:=projected k C) (hl.cons ha) hd'.le
 have hv:(1:ℚ)≤e:=by exact_mod_cast he'
 apply(le_mul_of_one_le_left hn hv).trans
 rw[projected,←hh]
 exact mixed_mono hl hd.le (carry_good _ ha) ha hle
theorem projected_N(hp:C.IsPrime)(hd:dim C=2)(hi:seedIdeal C= ⊥)(k:Bool):
  surfaceN (projected k C)≤ surfaceN C:=
 projected_mixed hp hd hi k S_good T_good (mask_carry_S k).le (mask_carry_T k)
theorem projected_J(hp:C.IsPrime)(hd:dim C=2)(hi:seedIdeal C= ⊥)(k:Bool):
  surfaceJ (projected k C)≤ surfaceJ C:=
 div_le_div_of_nonneg_right (projected_mixed hp hd hi k jet_good T_good
  (mask_frame k 88024 28896) (mask_carry_T k)) (by norm_num)
theorem projected_H(hp:C.IsPrime)(hd:dim C=2)(hi:seedIdeal C= ⊥)(k:Bool):
  surfaceH (projected k C)≤ surfaceH C:=
 div_le_div_of_nonneg_right (projected_mixed hp hd hi k jet_good S_good
  (mask_frame k 88024 28896) (mask_carry_S k)) (by norm_num)
end
end
end Iris71.Geo
end
end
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
/- IrisPlaneSwitch -/
noncomputable section
namespace Iris71.Geo
set_option backward.isDefEq.respectTransparency false
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Physical Iris71.Height
open Koala7014.Bezout4Cap (Cap4 Chamber4)
open MvPolynomial (aeval)
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
def flatCaps(k:Bool)(d w:ℕ):Cap4:=
 (d,if k then w else 0,0,if k then w else 0)
variable{C J:Ideal R}{k:Bool}{d w:ℕ}
theorem flat_chamber(k:Bool)(hd:w≤d):Chamber4 (flatCaps k d w):=by
 cases k<;>simp[flatCaps,Chamber4,hd]
variable{E:Type} [Field E][Algebra Ω E][Algebra (Generic 1) E]
variable[IsScalarTower Ω (Generic 1) E]{f:R →ₐ[Ω] E}
theorem flat_monomial(f:R →ₐ[Ω] E){a b:ℕ}
  (hd:a+b≤d)(hw:b≤ if k then w else 0):
  f (MvPolynomial.X 0^a*MvPolynomial.X 1^b) ∈
   space (Generic 1) (jet f (pick (flatCaps k d w))) (Quartz71.Census.Slice (flatCaps k d w)):=by
 let u:Fin 3 →₀ ℕ:=Finsupp.single 0 a+Finsupp.single 1 b
 apply subset_span
 refine⟨u,?_,?_⟩
 · change u 2≤0∧u 1+u 2≤_∧u 1+2*u 2≤_∧u 0+u 1+u 2≤_
   simp[u,flatCaps,hd,hw]
 have hv:jet f (pick (flatCaps k d w)) 1^b=f (MvPolynomial.X 1)^b:=by
  by_cases hh:1≤ if k then w else 0
  · simp[jet,pick,flatCaps,hh]
  rw[show b=0 by omega,pow_zero,pow_zero]
 rw[value,show u 0=a by simp[u],show u 1=b by simp[u],
  show u 2=0 by simp[u],hv,pow_zero,mul_one,map_mul,map_pow,map_pow]
 rfl
theorem flat_le(f:R →ₐ[Ω] E)(k:Bool)(d w:ℕ):
  lifted (f.comp (mask k)) d w ≤
   space (Generic 1) (jet f (pick (flatCaps k d w))) (Quartz71.Census.Slice (flatCaps k d w)):=by
 rw[lifted,frame,boxSpace,MvPolynomial.restrictSupport_eq_span,change_span]
 apply span_le.mpr
 rintro _ ⟨_,⟨m,hm,rfl⟩,rfl⟩
 rw[AlgHom.comp_apply]
 rcases mask_monomial k m hm with hh|⟨a,b,hd,hw,he⟩
 · rw[hh,map_zero];exact zero_mem _
 rw[he]
 exact flat_monomial f hd hw
theorem eval_subspace{A:Submodule (Generic 1) E}{v:Fin 3→E}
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
theorem Fibre.flat_span(hf:Fibre J f)(hg:Fibre (projected k J) g)
  (hs:lifted g d w= ⊤):
  ∀q,aeval (R:=Generic 1) (jet f (pick (flatCaps k d w))) q ∈
   space (Generic 1) (jet f (pick (flatCaps k d w))) (Quartz71.Census.Slice (flatCaps k d w)):=by
 let φ:=f.comp (mask k)
 have hh (x:R):g x=0↔φ x=0:=by
  rw[←hg.vanish,projected,Ideal.mem_comap,hf.vanish];rfl
 have hy (i:Fin 1):g (seedPoly slotsS Ω i) =
   algebraMap (Generic 1) E' (coeffMap Ω (Fin 1) (MvPolynomial.X i)):=by
  rw[Subsingleton.elim i (0:Fin 1)]
  exact hg.seed
 have hv (i:Fin 1) (y:E) (hy:y∈lifted φ d w):φ (seedPoly slotsS Ω i)*y∈lifted φ d w:=by
  rw[Subsingleton.elim i (0:Fin 1)]
  change f (mask k (MvPolynomial.X 3))*y∈lifted φ d w
  rw[mask_S,hf.seed,←Algebra.smul_def]
  exact smul_mem _ _ hy
 have hm (x:R):φ x∈lifted φ d w:=
  transfer hy hh hv (A:=(frame d w:Set R)) (fun _ h=>change_mem (Generic 1) φ h)
   (hs.ge mem_top)
 intro q
 apply flat_le f k d w
 apply eval_subspace hm _ q
 intro i
 fin_cases i
 · exact⟨MvPolynomial.X 0,by simp[φ,mask,jet]⟩
 · by_cases ht:1≤ if k then w else 0
   · have he:k=true:=by cases k;exact(Nat.not_succ_le_zero 0 ht).elim;rfl
     subst k
     have h₁:1≤w:=ht
     exact⟨MvPolynomial.X 1,by simp[φ,mask,jet,pick,flatCaps,h₁]⟩
   exact⟨0,by simp[jet,pick,flatCaps,ht]⟩
 exact⟨0,by simp[jet,pick,flatCaps]⟩
end Iris71.Geo
end
/- IrisPlanePayment -/
noncomputable section
namespace Iris71.Geo
set_option backward.isDefEq.respectTransparency false
section
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Dual
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Koala7014.Bezout4Cap (Cap4 Chamber4)
variable{C J:Ideal R}{P:Phase}{b:K}{G:Decoders}{Γ t:Finset K}
variable{k:Bool}{h d w:ℕ}{D:ℚ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
section Curve
variable{E:Type} [Field E][Algebra Ω E][Algebra (Generic 1) E]
variable[IsScalarTower Ω (Generic 1) E][Module.Finite (Generic 1) E]{f:R →ₐ[Ω] E}
variable{E':Type} [Field E'][Algebra Ω E'][Algebra (Generic 1) E']
variable[IsScalarTower Ω (Generic 1) E']{g:R →ₐ[Ω] E'}
theorem Fibre.flat_price(hf:Fibre J f)(hd:dim J≤1)(hu:Nonconstant J 0)
  (hz:On G b J Γ)(pk:Packet G b t h)(ht:Tuning P h)(hΓ:Γ⊆t)
  (hn:lineN J<p7000)(hp:1≤d)(hD:(d:ℚ)≤D)(hw:88024*(w:ℚ)≤28896*D)
  (hg:Fibre (projected k J) g)(hspan:lifted g d w= ⊤):
  reciprocal (P.L*D)*Γ.card≤D*lineH J:=by
 have h₀:=(Nat.cast_nonneg _).trans hD
 let n:=max d w
 have hx:(n:ℚ)≤D:=by
  rw[show n=max d w from rfl,Nat.cast_max]
  exact max_le hD (by linarith only[hw,h₀])
 have hs:lifted g n w= ⊤ :=
  top_unique (hspan.ge.trans (lifted_order (le_max_left _ _) le_rfl))
 have hw':88024*((if k then w else 0:ℕ):ℚ)≤28896*D:=by
  split
  · exact hw
  simp only[Nat.cast_zero,mul_zero];positivity
 apply le_trans _ (mixed_frame_line hd hx hw')
 have hh:Chamber4 (flatCaps k n w):=flat_chamber k (le_max_right _ _)
 exact hf.weighted hd hu hz pk ht hΓ hn hh (hp.trans (le_max_left _ _))
  (ht.jet_lam hh.2.1 hx hw') (frame_good ..) (frame_value f (flatCaps k n w))
  (hf.flat_span hg hs)
end Curve
theorem Reading.flat(q:Reading (projected k C) D)(hp:C.IsPrime)(hd:dim C=2)
  (hi:seedIdeal C= ⊥)(hH:surfaceJ C≤3490000)(hn:surfaceN C<p7000)
  (hg:On G b C Γ)(pk:Packet G b t h)(ht:Tuning P h)(hΓ:Γ⊆t)
  (hL:P.L≤72936)(hu:101/100*D≤3252):
  (surfaceSheet C hd.le Γ.card).Span P (val 101000000*D):=by
 have hp':(projected k C).IsPrime:=hp.comap _
 have hd':=projected_dimension hp hd hi k
 have hi':=projected_seed hi k
 have hH':=(projected_J hp hd hi k).trans hH
 apply via_surface hp' hd' hi'
 intro E₀ _ _ _ _ _ f₀ hf₀
 obtain⟨d,w,h₁,hD,hw,hz⟩:=q.basis E₀ f₀ hf₀
 rw[show val 101000000=101/100 by norm_num[val,Certificate.rat,unit]]
 have h₀:=(Nat.cast_nonneg d).trans hD
 apply sheet_span hd.le hL (by positivity) hu
 apply graph_aggregate hp hd hi hn hg pk ht hΓ (reciprocal_nn _) _ le_rfl
 · intro J hj hdJ hl hm hs hv hn' Γ' hsub hg'
   apply via_line hj hdJ hs
   intro E _ _ _ _ _ f hf
   have hj':(projected k J).IsPrime:=hj.comap _
   have hdJ':=projected_line hj hdJ hs k
   have hs':=projected_varies hs k
   apply via_line hj' hdJ' hs'
   intro F _ _ _ _ _ g hgp
   have hm':=projected_graph hm k
   rw[hgp.vanish,pEquation,map_sub,map_pow,sub_eq_zero] at hm'
   have hl':projected k C≤projected k J:=Ideal.comap_mono hl
   obtain⟨d',w',he,hD',hw',hz'⟩:=hf₀.padded (δ:=101/100) (Or.inl rfl) hp' hd' hi' hz hD hw hH' hgp hj' hdJ' hs' hl' hm'
   exact(hf.flat_price hdJ.le hv hg' pk ht (hsub.trans hΓ) hn' (h₁.trans he) hD' hw' hgp hz').trans
    (le_add_of_nonneg_right (mul_nonneg (reciprocal_nn _) (lineN_nn hdJ.le)))
 have he:(1:ℚ)≤d:=by exact_mod_cast h₁
 have hv:reciprocal (P.L*(101/100*D))≤10/89:=min_le_left _ _
 linarith only[hv,he,hD]
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
/- IrisGeoPlaneBasis -/
section
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Dual
open MvPolynomial (aeval)
open scoped Polynomial.Bivariate
variable{C:Ideal R}{k:Bool}{D:ℚ}
variable{E:Type} [Field E][Algebra Ω E][Algebra (Generic 2) E]
variable[IsScalarTower Ω (Generic 2) E]{f:R →ₐ[Ω] E}
theorem Fibre2.adjoin_pair(hf:Fibre2 (projected k C) f):
  Algebra.adjoin (Generic 2) ({f (MvPolynomial.X 0),f (MvPolynomial.X 1)}:Set E)= ⊤ := by
 have hz:f (MvPolynomial.X 2)=0:=by
  rw[←hf.vanish,projected,Ideal.mem_comap,mask,MvPolynomial.aeval_X]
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
theorem Fibre2.adjoin_value(hf:Fibre2 (projected false C) f):
  Algebra.adjoin (Generic 2) ({f (MvPolynomial.X 0)}:Set E)= ⊤ := by
 have hz:f (MvPolynomial.X 1)=0:=by
  rw[←hf.vanish,projected,Ideal.mem_comap,mask,MvPolynomial.aeval_X]
  exact C.zero_mem
 apply top_unique
 rw[←hf.adjoin_pair,hz]
 apply Algebra.adjoin_le
 rintro _ (rfl|hx)
 · exact Algebra.subset_adjoin rfl
 rw[Set.mem_singleton_iff] at hx
 rw[hx];exact zero_mem _
theorem plane_in{d w:ℕ}(f:R →ₐ[Ω] E):
  Plane.support (Generic 2) (f (MvPolynomial.X 0)) (f (MvPolynomial.X 1)) d w ≤
   span (Generic 2) (f '' (frame (max 1 d) w:Set R)):=by
 apply span_le.mpr
 rintro _ ⟨i,j,hd,hw,rfl⟩
 apply subset_span
 refine⟨MvPolynomial.X 0^i*MvPolynomial.X 1^j,?_,by simp⟩
 simpa only[pow_zero,mul_one] using!
  frame_mem (d:=max 1 d) (w:=w) (a:=i) (b:=j) (c:=0) (by omega) (by omega)
theorem reading_plane(hD:1≤D)
  (h:∀(E:Type)[Field E][Algebra Ω E][Algebra (Generic 2) E]
   [IsScalarTower Ω (Generic 2) E][Module.Finite (Generic 2) E]
   (f:R →ₐ[Ω] E),Fibre2 (projected k C) f→ ∃l w:ℕ,(l:ℚ)≤D ∧
    (w:ℚ)≤θ*D∧Plane.support (Generic 2) (f (MvPolynomial.X 0)) (f (MvPolynomial.X 1)) l w= ⊤):
  Reading (projected k C) D:=by
 constructor
 intro E _ _ _ _ _ f hf
 obtain⟨l,w,hl,hw,he⟩:=h E f hf
 refine⟨max 1 l,w,le_max_left _ _,?_,?_,top_unique (he.ge.trans (plane_in f))⟩
 · rw[Nat.cast_max,Nat.cast_one]
   exact max_le hD hl
 unfold θ at hw
 linarith only[hw]
theorem reading_value(hD:1≤D)(hn:surfaceN (projected false C)≤D+1):
  Reading (projected false C) D:=by
 apply reading_plane hD
 intro E _ _ _ _ _ f hf
 have hh:finrank (Generic 2) E≤ ⌊D⌋₊+1:=by
  rw[hf.degree] at hn
  have h₂:=Nat.lt_floor_add_one D
  have h₃:(finrank (Generic 2) E:ℚ)<(⌊D⌋₊:ℚ)+2:=by linarith only[hn,h₂]
  have:finrank (Generic 2) E < ⌊D⌋₊+2:=by exact_mod_cast h₃
  omega
 have hd:0≤D:=by linarith only[hD]
 refine⟨⌊D⌋₊,0,Nat.floor_le hd,?_,Plane.scalar_span hf.adjoin_value hh _ _⟩
 rw[Nat.cast_zero];exact mul_nonneg θ_pos.le hd
end
/- IrisPlaneGeneric -/
section
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry
open MvPolynomial (aeval degreeOf)
open Plane (insertUV takeUV)
variable{C Z₀:Ideal R}{F:R}{d:ℕ}
def localPlane(F:R):Polynomial (Polynomial (Generic 2)):=
 takeUV (Generic 2) (generic slots Ω F)
theorem free_generic(h:degreeOf 2 F=0):degreeOf 2 (generic slots Ω F)=0:=by
 rw[MvPolynomial.degreeOf_eq_sup]
 change wt (fun m=>m 2) (generic slots Ω F)=0
 rw[wt_generic]
 rw[MvPolynomial.degreeOf_eq_sup] at h
 exact h
theorem local_total(h:degreeOf 2 F=0):Plane.total (localPlane F)=planeX F:=by
 rw[localPlane,Plane.uv_total (free_generic h),wt_generic]
 rfl
theorem local_vertical(h:degreeOf 2 F=0):(localPlane F).natDegree=planeY F:=by
 rw[localPlane,Plane.uv_vert (free_generic h),MvPolynomial.degreeOf_eq_sup]
 change wt (fun m=>m 1) (generic slots Ω F)=planeY F
 rw[wt_generic,planeY,MvPolynomial.degreeOf_eq_sup]
 rfl
theorem local_prime(hp:Prime F)(hf:F∈C)(hi:seedIdeal C= ⊥)
  (hw:degreeOf 2 F=0):Prime (localPlane F):=by
 have hh:Ideal.span {F}≤C:=Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hf)
 have hs:independent slots (Ideal.span {F}):=by
  apply bot_unique
  exact(Ideal.comap_mono hh).trans (show C.comap Cut.st= ⊥ from independent_slots hi).le
 have hm:=(generic_prime slots ((Ideal.span_singleton_prime hp.ne_zero).mpr hp) hs).1
 rw[Ideal.map_span,Set.image_singleton] at hm
 have hn:=(map_ne_zero_iff _ (generic_injective slots Ω)).mpr hp.ne_zero
 exact Plane.take_prime (free_generic hw) ((Ideal.span_singleton_prime hn).mp hm)
theorem free_mask(hw:degreeOf 2 F=0):mask true F=F:=by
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
def readGeneric(f:R →ₐ[Ω] E):Plane.Triple (Generic 2) →ₐ[Generic 2] E:=
 aeval ![f (MvPolynomial.X 0),f (MvPolynomial.X 1),f (MvPolynomial.X 2)]
theorem Fibre2.read(hf:Fibre2 C f)(F:R):readGeneric f (generic slots Ω F)=f F:=by
 have he:((readGeneric f).restrictScalars Ω).comp (generic slots Ω)=f:=by
  ext i
  rw[AlgHom.comp_apply]
  obtain⟨j,rfl⟩:=slots.surjective i
  cases j with
  | inl j=>
   change readGeneric f (generic slots Ω _)=_
   rw[generic_left,readGeneric,MvPolynomial.aeval_X]
   fin_cases j<;>rfl
  | inr j=>
   change readGeneric f (generic slots Ω (seedPoly slots Ω j))=_
   rw[generic_right,AlgHom.commutes]
   exact(hf.seed j).symm
 exact DFunLike.congr_fun he F
theorem Fibre2.local_mem(hf:Fibre2 C f)(hF:F∈C)
  (hw:degreeOf 2 F=0):
  Polynomial.aevalAeval (f (MvPolynomial.X 0)) (f (MvPolynomial.X 1)) (localPlane F)=0:=by
 have he:(readGeneric f).comp (insertUV (Generic 2)) =
   Polynomial.aevalAeval (f (MvPolynomial.X 0)) (f (MvPolynomial.X 1)):=by
  apply(Polynomial.aevalAevalEquiv (Generic 2) E).symm.injective
  simp only[Polynomial.aevalAevalEquiv_symm_apply,AlgHom.comp_apply,insertUV,
   Polynomial.aevalAeval_X,Polynomial.aevalAeval_Y,readGeneric,MvPolynomial.aeval_X]
  rfl
 rw[←he,AlgHom.comp_apply,localPlane,Plane.insert_take (free_generic hw),hf.read,←hf.vanish]
 exact hF
theorem Fibre2.local_zero(hf:Fibre2 (projected true C) f)(hF:F∈C)
  (hw:degreeOf 2 F=0):
  Polynomial.aevalAeval (f (MvPolynomial.X 0)) (f (MvPolynomial.X 1)) (localPlane F)=0:=by
 apply hf.local_mem _ hw
 rwa[projected,Ideal.mem_comap,free_mask hw]
end
/- IrisGeoPlaneRead -/
section
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Dual
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable{C:Ideal R}{F:R}{P:Phase}{b:K}{G:Decoders}{Γ t:Finset K}
variable{h:ℕ}{D:ℚ}
theorem plane_reading(hi:seedIdeal C= ⊥)(hp:Prime F)(hF:F∈C)
  (hw:MvPolynomial.degreeOf 2 F=0)(hy:0<planeY F)
  (hr:Plane.Room θ (planeX F) (planeY F) (surfaceN (projected true C)) D):
  Reading (projected true C) D:=by
 have hp':=local_prime hp hF hi hw
 have hy':0<(localPlane F).natDegree:=by rwa[local_vertical hw]
 have hx:(1:ℚ)≤planeX F:=by
  have h₁:1≤Plane.total (localPlane F):=hy'.trans_le (Plane.vertical_le_total _)
  rw[local_total hw] at h₁
  exact_mod_cast h₁
 apply reading_plane (hx.trans hr.horizontal)
 intro E _ _ _ _ _ f hf
 rw[←local_total hw,←local_vertical hw,hf.degree] at hr
 exact hr.span hp' (hf.local_zero hF hw) hy' hf.adjoin_pair
structure Panel(C:Ideal R) (P:Phase) (G:Decoders) (b:K) (Γ:Finset K):Prop where
 prime:C.IsPrime
 size:dim C=2
 seeds:seedIdeal C= ⊥
 reverse:surfaceJ C≤3490000
 small:surfaceN C<p7000
 samples:On G b C Γ
 packet:∃t h,Packet G b t h∧Tuning P h∧Γ⊆t
 weight:P.L≤72936
 baseline:(surfaceSheet C size.le Γ.card).Span P 3252
theorem Panel.flat(a:Panel C P G b Γ){k:Bool}(qr:Reading (projected k C) D):
  (surfaceSheet C a.size.le Γ.card).Span P (val 101000000*D):=by
 obtain⟨t,h,pk,ht,hΓ⟩:=a.packet
 rcases le_total (101/100*D) 3252 with hu|hu
 · exact qr.flat a.prime a.size a.seeds a.reverse a.small a.samples pk ht hΓ a.weight hu
 apply a.baseline.mono
 rwa[show val 101000000=101/100 by norm_num[val,Certificate.rat,unit]]
theorem Panel.reads(a:Panel C P G b Γ)(hp:Prime F)(hF:F∈C)
  (hw:MvPolynomial.degreeOf 2 F=0)(hy:0<planeY F):
  (surfaceSheet C a.size.le Γ.card).Reads P (planeX F) (planeY F)
   (surfaceN (projected true C)):=fun _ hr=>
 a.flat (plane_reading a.seeds hp hF hw hy hr)
theorem Panel.scalar(a:Panel C P G b Γ)(hD:1≤D)
  (hn:surfaceN (projected false C)≤D+1):
  (surfaceSheet C a.size.le Γ.card).Span P (val 101000000*D):=
 a.flat (reading_value hD hn)
end
end
end Iris71.Geo
end
namespace Iris71.Dual
/- IrisDualDegree -/
section
def graphCostN(g h:ℕ):=
 timesUp 216123 (timesUp g g)+timesUp 4387 (timesUp h h)+timesUp 359 (timesUp g h)
def invDegreeN(g r v:ℕ):=
 max (jetDegreeN g) (max (overUp (2*unit) r) (timesUp 182300000 g+overUp (unit+v) (2*r)))
def Phase.lowRateN(P:Phase)(g:ℕ):=
 «over» (6813*reciprocalN (P.L₀*lowDegreeN g)) (lowDegreeN g)
def Phase.properRateN(P:Phase)(g:ℕ):=
 «over» (37247*reciprocalN (P.L₂*g)) (areaCostN g)
theorem timesUp₂(a b c:ℕ):val a*(val b*val c)≤val (timesUp a (timesUp b c)):=
 (mul_le_mul_of_nonneg_left (le_timesUp _ _) (val_nn _)).trans (le_timesUp _ _)
theorem lowDegreeN_bound(g:ℕ):lowDegree (val g)≤val (lowDegreeN g):=by
 unfold lowDegree lowDegreeN
 rw[val_max,val_whole]
 exact max_le_max (by norm_num) (le_timesUp _ _)
theorem jetDegreeN_bound(g:ℕ):jetDegree (val g)≤val (jetDegreeN g):=le_timesUp _ _
theorem jetDegree_pos{x:ℚ}(hx:0<x):0<jetDegree x:=
 mul_pos (val_pos Dp) hx
theorem lowDegree_pos(x:ℚ):0<lowDegree x:=
 lt_of_lt_of_le (by norm_num:(0:ℚ)<10) (le_max_left _ _)
theorem areaCostN_bound(g:ℕ):areaCost (val g)≤val (areaCostN g):=by
 unfold areaCost areaCostN
 rw[val_max,val_add,val_whole,sq]
 exact max_le_max (le_timesUp _ _) (add_le_add (timesUp₂ _ _ _) (by norm_num))
theorem graphCostN_bound(g h:ℕ):
  graphCost (val g) (val h)≤val (graphCostN g h):=by
 unfold graphCost graphCostN
 rw[val_add,val_add,sq,sq,mul_assoc]
 exact add_le_add (add_le_add (timesUp₂ _ _ _) (timesUp₂ _ _ _)) (timesUp₂ _ _ _)
theorem invDegreeN_bound(g v:ℕ){r:ℕ}(hr:0<r):
  invDegree (val g) (val r) (val v)≤val (invDegreeN g r v):=by
 unfold invDegree invDegreeN
 rw[val_max,val_max,val_add]
 refine max_le_max (jetDegreeN_bound _) (max_le_max ?_ (add_le_add (le_timesUp _ _) ?_))
 · have h:=div_over (2*unit) hr
   rw[val_whole] at h
   norm_num at h
   exact h
 · have h:=div_over (unit+v) (show 0<2*r by omega)
   rw[val_scale,val_add,val_unit] at h
   norm_num at h
   exact h
theorem Phase.lowRateN_bound(P:Phase)(g:ℕ):
  val (P.lowRateN g)≤P.lowRate (val g):=by
 unfold lowRateN lowRate
 apply(le_div_iff₀ (lowDegree_pos _)).mpr
 apply le_trans (mul_le_mul_of_nonneg_left (lowDegreeN_bound g) (val_nn _))
 apply le_trans (over_le _ _)
 rw[val_scale]
 norm_num
 apply reciprocalN_le
 rw[val_scale]
 exact mul_le_mul_of_nonneg_left (lowDegreeN_bound g) (Nat.cast_nonneg _)
theorem Phase.properRateN_bound(P:Phase)(g:ℕ):
  val (P.properRateN g)≤P.properRate (val g):=by
 have hh:0<areaCost (val g):=by
  apply lt_of_lt_of_le _ (le_max_right _ _)
  have:=val_nn 1330000000
  positivity
 unfold properRateN properRate
 apply(le_div_iff₀ hh).mpr
 apply le_trans (mul_le_mul_of_nonneg_left (areaCostN_bound g) (val_nn _))
 apply le_trans (over_le _ _)
 rw[val_scale]
 norm_num
 apply reciprocalN_le
 exact(val_scale _ _).ge
theorem graphRateN_bound{g:ℕ}(h:ℕ)(hg:0<val g):
  val («over» unit (graphCostN g h)) ≤ 1/graphCost (val g) (val h) := by
 have hh:0<graphCost (val g) (val h):=by
  unfold graphCost
  have h₀:=val_pos (show 0<216123 by decide)
  have h₁:=val_nn 4387
  have h₂:=val_nn 359
  have h₃:=val_nn h
  positivity
 apply(le_div_iff₀ hh).mpr
 apply le_trans (mul_le_mul_of_nonneg_left (graphCostN_bound g h) (val_nn _))
 exact(over_le _ _).trans_eq val_unit
end
/- IrisSheetLinked -/
section
open Plane
inductive Sheet.High(C:Sheet) (P:Phase) (z:Entry):Prop where
 | scalar (hs:C.PlaneCharge P (val 101000000*(z.G/θ)) z.H)
 | plane {x y d t j:ℚ} (hp:Proper x y d t j)
   (hb:2≤y∨4≤x)(hg:curveFee θ x y d t≤z.G)(hr:C.Reads P x y j)
inductive Sheet.Low(C:Sheet) (P:Phase) (z:Entry):Prop where
 | scalar (hs:C.PlaneCharge P (val 101000000*(z.G/θ)) z.H)
 | value {x d t j:ℚ} (hp:Proper x 1 d t j)
   (hx:x≤6)(hg:curveFee θ x 1 d t≤z.G)
   (hr:C.Span P (val 101000000*j))
inductive Sheet.Large(C:Sheet) (P:Phase) (z:Entry):Prop where
 | high (hs:C.High P z)
 | invariant {x y j t:ℚ} (hxy:y≤x) (hy:1≤y) (ht:0≤t)
   (ht':t+x≤area x y)(hG:z.G=fee θ x y+θ*t/2)
   (hj:∀r,Active z r→j*r≤z.G)(hr:C.Reads P x y j)
variable{P:Phase}{z:Entry}{C:Sheet}{g r v E:ℚ}
theorem Sheet.High.charge(h:C.High P z)(hz:0<z.G)(hg:z.G≤g):
  C.PlaneCharge P (val 101000000*jetDegree g) z.H:=by
 cases h with
 | scalar hs=>
  apply hs.mono
  apply mul_le_mul_of_nonneg_left _ (val_nn _)
  apply(div_le_iff₀ θ_pos).mpr
  exact(hg.trans (jet_charge (hz.le.trans hg))).trans
   (mul_le_mul_of_nonneg_left slope.a_le (jetDegree_pos (hz.trans_le hg)).le)
 | plane hp hb hh hr=>
  exact(hr.proper hp hb (hh.trans hg)).charge
   (mul_pos (val_pos Dp) (jetDegree_pos (hz.trans_le hg)))
theorem Sheet.Low.charge(h:C.Low P z)(hz:0<z.G)(hg:z.G≤g):
  C.PlaneCharge P (val 101000000*lowDegree g) z.H:=by
 have h₁:=low_charge (hz.le.trans hg)
 cases h with
 | scalar hs=>
  apply hs.mono
  apply mul_le_mul_of_nonneg_left _ (val_nn _)
  exact(div_le_div_of_nonneg_right (by linarith only[hz,hg]:z.G≤2*g) θ_pos.le).trans h₁
 | value hp hx hh hr=>
  have hj:=hp.low_degree slope hx (hh.trans hg)
  exact(hr.mono (mul_le_mul_of_nonneg_left (hj.trans h₁) (val_nn _))).charge
   (mul_pos (val_pos Dp) (lowDegree_pos _))
theorem inv_pos{g:ℚ}(hg:0<g)(r v:ℚ):0< invDegree g r v:=
 lt_of_lt_of_le (jetDegree_pos hg) (le_max_left _ _)
theorem Sheet.Large.charge(h:C.Large P z)(hz:0<z.G)(hg:z.G≤g)
  (hv:0≤v)(hv':1+val 119700000*g≤v^2)(ha:Active z r):
  C.PlaneCharge P (val 101000000*invDegree g r v) z.H:=by
 cases h with
 | high hs=>
  exact(hs.charge hz hg).mono (mul_le_mul_of_nonneg_left (le_max_left _ _) (val_nn _))
 | invariant hxy hy ht ht' hG hj hr=>
  exact(hr.invariant hxy hy ha.2.1 ht ht' hG (hj _ ha) hg hv hv').charge
   (mul_pos (val_pos Dp) (inv_pos (hz.trans_le hg) _ _))
variable{ι κ:Type*}{I:Finset ι}{J:Finset κ}{s:ι→ Sheet}{l:κ→ Curve}
theorem Allocation.high(h:Allocation P E z I J s l)(hf:Frame P E)
  (hc:Charged P z)(hz:0<z.G)
  (hs:∀i∈I,val 820000<z.t→(s i).High P z):
  ∀g≥z.G,P.Projected z (fun _=>jetDegree g):=by
 intro g hg
 exact h.projected hf (by linarith only[hc.front,hz])
  (fun _ _=>jetDegree_pos (hz.trans_le hg)) (fun i hi _ ha=>(hs i hi ha.1).charge hz hg)
theorem Allocation.low(h:Allocation P E z I J s l)(hf:Frame P E)
  (hc:Charged P z)(hz:0<z.G)
  (hs:∀i∈I,val 820000<z.t→(s i).Low P z):
  ∀g≥z.G,P.Projected z (fun _=>lowDegree g):=by
 intro g hg
 exact h.projected hf (by linarith only[hc.front,hz])
  (fun _ _=>lowDegree_pos _) (fun i hi _ ha=>(hs i hi ha.1).charge hz hg)
theorem Allocation.large(h:Allocation P E z I J s l)(hf:Frame P E)
  (hc:Charged P z)(hz:0<z.G)
  (hs:∀i∈I,val 820000<z.t→(s i).Large P z):
  P.LargePaid z:=by
 intro g hg v hv hv'
 exact h.projected hf (by linarith only[hc.front,hz])
  (fun r _=>inv_pos (hz.trans_le hg) r v)
  (fun i hi _ ha=>(hs i hi ha.1).charge hz hg hv hv' ha)
end
end Iris71.Dual
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
/- IrisGeoPlaneValue -/
section
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Dual
open MvPolynomial (degreeOf)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable{C:Ideal R}{F:R}{P:Phase}{b:K}{G:Decoders}{Γ:Finset K}{g h:ℚ}
theorem free_value(hw:degreeOf 2 F=0)(hy:planeY F=0):mask false F=F:=by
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
theorem scalar_rank{D E:Type} [Field D][Field E][Algebra D E][Module.Finite D E]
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
theorem scalar_small(hp:C.IsPrime)(hd:dim C=2)(hi:seedIdeal C= ⊥)
  (h:Prime F)(hm:F∈C)(hw:degreeOf 2 F=0)(hy:planeY F=0):
  surfaceN (projected false C)≤planeX F:=by
 have hn:=(local_prime h hm hi hw).ne_zero
 have he:=Polynomial.eq_C_of_natDegree_eq_zero ((local_vertical hw).trans hy)
 have hh:(localPlane F).coeff 0≠0:=by
  intro hz
  apply hn
  rw[he,hz,map_zero]
 have ht:=Plane.coeff_total_le (local_total hw).le hh
 apply via_surface (show(projected false C).IsPrime from hp.comap _)
  (projected_dimension hp hd hi false) (projected_seed hi false)
 intro E _ _ _ _ _ f hf
 have hv:=hf.local_mem (F:=F) (by rwa[projected,Ideal.mem_comap,free_value hw hy]) hw
 rw[he,Polynomial.aevalAeval_C] at hv
 rw[hf.degree]
 exact Nat.cast_le.mpr ((scalar_rank hf.adjoin_value hh hv).trans ht)
theorem Panel.scalar_charge(a:Panel C P G b Γ)(hp:Prime F)(hm:F∈C)
  (hw:degreeOf 2 F=0)(hy:planeY F=0)(hg:1≤g)(hx:θ*planeX F≤g):
  (surfaceSheet C a.size.le Γ.card).PlaneCharge P (val 101000000*(g/θ)) h:=by
 have h₁:(planeX F:ℚ)≤g/θ:=(le_div_iff₀ θ_pos).mpr (by rwa[mul_comm])
 have h₂:1≤g/θ:=(le_div_iff₀ θ_pos).mpr (by unfold θ;linarith only[hg])
 apply Sheet.scalar_charge (by linarith only[hg])
 apply a.scalar h₂
 exact(scalar_small a.prime a.size a.seeds hp hm hw hy).trans
  (h₁.trans (le_add_of_nonneg_right zero_le_one))
end
section
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height
/- IrisGeoSlab -/
section
open MvPolynomial (degreeOf)
local notation "u" => (MvPolynomial.X 0 : R)
local notation "v" => (MvPolynomial.X 1 : R)
local notation "w₂" => (MvPolynomial.X 2 : R)
variable{C:Ideal R}{F:R}{x y a b i j k:ℕ}
def slab(x y a b:ℕ):System:=axisU^(x-y)*frame 1 1^y*(S^a*T^b)
theorem slab_good(x y a b:ℕ):Good (slab x y a b):=
 ((axisU_good.pow _).mul ((frame_good _ _).pow _)).mul ((S_good.pow _).mul (T_good.pow _))
theorem five_term(m:Fin 5 →₀ ℕ):
  MvPolynomial.monomial m (1:Ω)=u^(m 0)*v^(m 1)*w₂^(m 2)*
   (MvPolynomial.X 3^(m 3)*MvPolynomial.X 4^(m 4)):=by
 simp only[MvPolynomial.X_pow_eq_monomial,MvPolynomial.monomial_mul_monomial,one_mul]
 apply congrArg (fun m=>MvPolynomial.monomial m (1:Ω))
 ext l
 fin_cases l<;>simp
theorem line_term(h:i+j≤y):u^i*v^j∈(frame 1 1)^y:=by
 have hu:u∈frame 1 1:=by
  simpa using frame_mem (d:=1) (w:=1) (a:=1) (b:=0) (c:=0) Dp Dp
 have hv:v∈frame 1 1:=by
  simpa using frame_mem (d:=1) (w:=1) (a:=0) (b:=1) (c:=0) Dp Dp
 apply power_increase (frame_good 1 1).1 h
 change u^i*v^j∈(frame 1 1)^(i+j)
 rw[pow_add]
 exact mul_mem_mul (pow_mem_pow _ hu _) (pow_mem_pow _ hv _)
theorem plane_term(h:i+j≤x)(hv:j≤y):u^i*v^j∈axisU^(x-y)*(frame 1 1)^y:=by
 let n:=min i (x-y)
 rw[←Nat.add_sub_of_le (show n≤ i from min_le_left _ _)]
 rw[pow_add,mul_assoc]
 exact mul_mem_mul (varied_mem u (min_le_right i (x-y))) (line_term (by unfold n;omega))
theorem slab_term(m:Fin 5 →₀ ℕ)(h:m 0+m 1≤x)(hv:m 1≤y)
  (hw:m 2=0)(hs:m 3≤a)(ht:m 4≤b):
  MvPolynomial.monomial m (1:Ω)∈slab x y a b:=by
 rw[five_term,hw,pow_zero,mul_one,slab,S_varied,T_varied]
 exact mul_mem_mul (plane_term h hv)
  (mul_mem_mul (varied_mem _ hs) (varied_mem _ ht))
theorem slab_mem(hd:planeX F≤x)(hv:planeY F≤y)(hw:degreeOf 2 F=0)
  (hs:planeA F≤a)(ht:planeB F≤b):F∈slab x y a b:=by
 have h:MvPolynomial.restrictSupport Ω (F.support:Set (Fin 5 →₀ ℕ))≤ slab x y a b:=by
  rw[MvPolynomial.restrictSupport_eq_span]
  apply span_le.mpr
  rintro _ ⟨m,hm,rfl⟩
  have hh:m 0+m 1+m 2≤x:=(Finset.le_sup (f:=jetF slots) hm).trans hd
  exact slab_term m (by omega) (MvPolynomial.degreeOf_le_iff.mp hv _ hm)
   (Nat.eq_zero_of_le_zero (MvPolynomial.degreeOf_le_iff.mp hw.le _ hm))
   (MvPolynomial.degreeOf_le_iff.mp hs _ hm) (MvPolynomial.degreeOf_le_iff.mp ht _ hm)
 exact h ((MvPolynomial.mem_restrictSupport_iff Ω).mpr (fun _ hx=>hx))
theorem slab_mixed{l:List System}(hl:ProperList l)(hd:dim C≤l.length+1)
  (hxy:y≤x)(a b:ℕ):
  mixed C (slab x y a b :: l) =
   ((x:ℚ)-y)*mixed C (axisU::l)+y*mixed C (frame 1 1::l) +
    (a*mixed C (S::l)+b*mixed C (T::l)):=by
 rw[slab,mixed_mul hl hd ((axisU_good.pow _).mul ((frame_good _ _).pow _))
   ((S_good.pow _).mul (T_good.pow _)),
  mixed_mul hl hd (axisU_good.pow _) ((frame_good _ _).pow _),
  mixed_mul hl hd (S_good.pow _) (T_good.pow _),mixed_pow hl hd axisU_good,
  mixed_pow hl hd (frame_good _ _),mixed_pow hl hd S_good,mixed_pow hl hd T_good,
  Nat.cast_sub hxy]
end
/- IrisGeoPair -/
section
local notation "u" => (MvPolynomial.X 0 : R)
local notation "v" => (MvPolynomial.X 1 : R)
local notation "w₂" => (MvPolynomial.X 2 : R)
variable{Z₀:Ideal R}{F:R}{x y a b i j k:ℕ}
theorem junior_term(m:Fin 5 →₀ ℕ)(hm:m∈box slots x y ![0,0]):
  MvPolynomial.monomial m (1:Ω)=u^(m 0)*v^(m 1)*w₂^(m 2):=by
 have h₃:m 3=0:=Nat.eq_zero_of_le_zero (hm.2.2 0)
 have h₄:m 4=0:=Nat.eq_zero_of_le_zero (hm.2.2 1)
 simp only[five_term,h₃,h₄,pow_zero,mul_one]
theorem pair_plane:(frame 1 1)^2≤frame 2 2:=by
 rw[sq]
 apply Submodule.mul_le.mpr
 intro f hf g hg
 exact box_incl slots (le_refl (1+1)) (le_refl (1+1)) (by intro i;fin_cases i <;>simp)
  (box_mul slots hf hg)
theorem pair_w:axisU*varied Ω w₂≤frame 2 2:=by
 apply Submodule.mul_le.mpr
 intro f hf g hg
 have hw:varied Ω w₂≤frame 1 2:=by
  apply span_le.mpr
  rintro _ (rfl|hh)
  · exact(frame_good _ _).1
  rw[Set.mem_singleton_iff] at hh
  rw[hh]
  simpa using frame_mem (d:=1) (w:=2) (a:=0) (b:=0) (c:=1) Dp Dp
 exact box_incl slots (le_refl (1+1)) (le_refl (0+2)) (by intro i;fin_cases i <;>simp)
  (box_mul slots (axisU_in hf) (hw hg))
theorem pair_eq:frame 2 2=(frame 1 1)^2⊔axisU*varied Ω w₂:=by
 apply le_antisymm _ (sup_le pair_plane pair_w)
 rw[frame,boxSpace,MvPolynomial.restrictSupport_eq_span]
 apply span_le.mpr
 rintro _ ⟨m,hm,rfl⟩
 simp only[junior_term m hm]
 have hd:m 0+m 1+m 2≤2:=hm.1
 have hi:m 1+2*m 2≤2:=hm.2.1
 by_cases h:m 2=0
 · rw[h,pow_zero,mul_one]
   exact Submodule.mem_sup_left (line_term (by omega))
 rw[show m 2=1 by omega,show m 1=0 by omega,pow_zero,pow_one,mul_one]
 have hu:=varied_mem (k:=Ω) u (show m 0≤1 by omega)
 rw[pow_one] at hu
 exact Submodule.mem_sup_right (mul_mem_mul hu (varied_var _))
theorem split_term(ht:i+j+k≤x)(hv:j+2*k≤y):
  u^i*v^j*w₂^k∈axisU^(x-y)*frame y y:=by
 let n:=min i (x-y)
 rw[←Nat.add_sub_of_le (show n≤ i from min_le_left _ _),pow_add,mul_assoc (u^n) (u^(i-n)) (v^j),mul_assoc]
 exact mul_mem_mul (varied_mem u (min_le_right i (x-y))) (frame_mem (d:=y) (a:=i-n) (b:=j) (c:=k) (by unfold n;omega) hv)
theorem frame_split(h:y≤x):frame x y=axisU^(x-y)*frame y y:=by
 apply le_antisymm
 · rw[frame,boxSpace,MvPolynomial.restrictSupport_eq_span]
   apply span_le.mpr
   rintro _ ⟨m,hm,rfl⟩
   simp only[junior_term m hm]
   exact split_term hm.1 hm.2.1
 apply Submodule.mul_le.mpr
 intro f hf g hg
 have hh:=box_mul slots (box_pow slots (axisU_cap _ hf)) hg
 exact box_incl slots (by omega) (by omega) (by intro i;fin_cases i <;>simp) hh
theorem pair_pow(n:ℕ):(frame 2 2)^n=frame (n*2) (n*2):=by
 have he:(fun i=>n*(![0,0]:Fin 2→ℕ) i)= ![0,0]:=by
  funext i
  fin_cases i<;>simp
 unfold frame
 change (boxSpace slots Ω 2 (2*1) ![0,0])^n=_
 rw[box_power_eq slots (m:=1) Dp,he]
theorem jet_split_gen(n k:ℕ)(h:n*2≤k):
  frame k (n*2)=axisU^(k-n*2)*(frame 2 2)^n:=by
 rw[pair_pow,frame_split h]
theorem jet_mixed_gen{l:List System}(hl:ProperList l)(hd:dim Z₀≤l.length+1)
  (n k:ℕ)(h:n*2≤k):
  mixed Z₀ (frame k (n*2)::l) =
   (↑(k-n*2):ℚ)*mixed Z₀ (axisU::l)+(n:ℚ)*mixed Z₀ (frame 2 2::l):=by
 rw[jet_split_gen n k h,mixed_mul hl hd (axisU_good.pow _) ((frame_good _ _).pow _),
  mixed_pow hl hd axisU_good,mixed_pow hl hd (frame_good _ _)]
theorem jet_mixed{l:List System}(hl:ProperList l)(hd:dim Z₀≤l.length+1):
  mixed Z₀ («Y»::l) =
   59128*mixed Z₀ (axisU::l)+14448*mixed Z₀ (frame 2 2::l):=by
 simpa only[show 88024-14448*2=59128 by decide,Nat.cast_ofNat] using!
  jet_mixed_gen hl hd 14448 88024 Dp
theorem jet_index{l:List System}(hl:ProperList l)(hd:dim Z₀≤l.length+1):
  2*mixed Z₀ (frame 1 1::l)≤ mixed Z₀ (frame 2 2::l):=by
 have hh:=mixed_mono hl hd ((frame_good _ _).pow _) (frame_good _ _) pair_plane
 rw[mixed_pow hl hd (frame_good _ _),Nat.cast_ofNat] at hh
 exact hh
end
/- IrisGeoSeeds -/
section
variable{Z₀ C:Ideal R}{A:System}{F:R}
theorem seeds_proper:ProperList [S,T]:=
 (show ProperList [T] by simpa[ProperList] using T_good).cons S_good
theorem mixed_seed(hp:Z₀.IsPrime)(hd:dim Z₀=3)(hi:seedIdeal Z₀= ⊥)
  (hA:Good A):mixed Z₀ [A,S,T] =
   mixed (Z₀.map (generic slots Ω)) [liftSystem (Generic 2) (generic slots Ω) A]:=by
 rw[mixed_perm (seeds_proper.cons hA) hd.le (show [A,S,T].Perm [S,T,A] from
  (List.Perm.swap S A [T]).trans ((List.Perm.swap T A []).cons S)),
  mixed_slots hp hi (l:=[A]) (by simpa[ProperList] using hA) (by simp[hd])]
 rfl
theorem seed_null(hp:Z₀.IsPrime)(hd:dim Z₀=3)(hi:seedIdeal Z₀= ⊥)
  (i:Fin 2):mixed Z₀ [varied Ω (seedPoly slots Ω i),S,T]=0:=by
 let:Infinite (Generic 2):=Infinite.of_injective _ (algebraMap Ω (Generic 2)).injective
 have hJ:=generic_dimension slots hp (independent_slots hi)
 rw[Fintype.card_fin,hd] at hJ
 have he:=mixed_pow (l:=[]) (by simp[ProperList])
  (show dim (Z₀.map (generic slots Ω))≤1 by omega)
  (standard_good (Fin 3) (Generic 2)) 0
 rw[pow_zero,Nat.cast_zero,zero_mul] at he
 rw[mixed_seed hp hd hi (varied_good _)]
 have hh:liftSystem (Generic 2) (generic slots Ω) (varied Ω (seedPoly slots Ω i))=1:=by
  rw[varied,change_span,Set.image_insert_eq,Set.image_singleton,map_one,generic_right]
  apply le_antisymm (span_le.mpr ?_) (Submodule.one_le.mpr (subset_span (by simp)))
  rintro _ (rfl|hx)
  · exact Submodule.mem_one.mpr ⟨1,map_one _⟩
  rw[Set.mem_singleton_iff] at hx
  exact Submodule.mem_one.mpr ⟨_,hx.symm⟩
 rw[hh]
 exact he
theorem seeds_left(hp:Z₀.IsPrime)(hd:dim Z₀=3)(hi:seedIdeal Z₀= ⊥):
  mixed Z₀ [S,S,T]=0:=by
 conv_lhs=>arg 2;lhs;rw[S_varied]
 exact seed_null hp hd hi 0
theorem seeds_right(hp:Z₀.IsPrime)(hd:dim Z₀=3)(hi:seedIdeal Z₀= ⊥):
  mixed Z₀ [T,S,T]=0:=by
 conv_lhs=>arg 2;lhs;rw[T_varied]
 exact seed_null hp hd hi 1
theorem component_cut{n:ℕ}(hp:Z₀.IsPrime)(hd:dim Z₀=n+1)(hn:F∉Z₀)
  (hc:C.IsPrime)(hs:dim C=n)(hle:Z₀≤C)(hm:F∈C)
  {l:List System}(hl:ProperList l)(hj:l.length=n)
  (hA:Good A)(hF:F∈A):mixed C l≤ mixed Z₀ (A::l):=by
 obtain⟨L,hL⟩:=proper_cut hp hn hd
 apply le_trans _ (hL.globals l A hl hj hA hF)
 exact list_bound (f:=fun J=>mixed J l) (hL.full C hc hle hm hs)
  (fun J hJ=>mixed_nonneg hl ((hL.has J hJ).2.2.2.le.trans hj.ge))
end
/- IrisGeoPolar -/
section
local notation "u" => (MvPolynomial.X 0 : R)
local notation "v" => (MvPolynomial.X 1 : R)
local notation "w₂" => (MvPolynomial.X 2 : R)
variable{Z₀:Ideal R}{F Q N D:R}{x y a b i j k:ℕ}
structure PolarData(Q N D:R) (x y a b:ℕ):Prop where
 xy:y≤x
 vertical:0<y
 law:Q=N+w₂*D
 top:N∈slab x (min x (y+1)) a b
 bottom:D∈slab (x-1) (y-1) a b
theorem slab_pair(hxy:y≤x)(hy:0<y)(a b:ℕ):
  slab (x-1) (y-1) a b*(frame 1 1)^2=slab (x+1) (y+1) a b:=by
 unfold slab
 rw[show x-1-(y-1)=x+1-(y+1) by omega,mul_right_comm,mul_assoc (axisU^_),
  ←pow_add,show y-1+2=y+1 by omega]
theorem slab_value(hxy:y≤x)(a b:ℕ):
  axisU*slab x (min x (y+1)) a b≤ slab (x+1) (y+1) a b:=by
 unfold slab
 rcases hxy.eq_or_lt with h|h
 · subst x
   simp only[min_eq_left (Nat.le_succ y),Nat.sub_self,pow_zero,one_mul]
   rw[←mul_assoc,pow_succ']
   have hi:axisU≤frame 1 1:=axisU_in.trans
    (box_incl slots le_rfl Dp (fun _=>le_rfl))
   exact mul_le_mul_left (mul_le_mul_left hi _) _
 rw[min_eq_right h,←mul_assoc,←mul_assoc axisU,←pow_succ',
  show x-(y+1)+1=x+1-(y+1) by omega]
theorem PolarData.numerator(h:PolarData Q N D x y a b){f:R}(hf:f∈axisU):
  f*N∈slab (x-1) (y-1) a b*(frame 1 1)^2:=by
 rw[slab_pair h.xy h.vertical]
 exact slab_value h.xy a b (mul_mem_mul hf h.top)
theorem PolarData.cover(h:PolarData Q N D x y a b):
  axisU*varied Ω Q≤ slab (x-1) (y-1) a b*frame 2 2:=by
 let A:=slab (x-1) (y-1) a b
 apply Submodule.mul_le.mpr
 intro f hf
 suffices hh:varied Ω Q≤(A*frame 2 2).comap (LinearMap.mulLeft Ω f) from
  fun _ hg=>hh hg
 apply span_le.mpr
 rintro _ (rfl|hh)
 · change f*1∈A*frame 2 2
   have hi:axisU≤frame 2 2:=axisU_in.trans
    (box_incl slots Dp Dp (fun _=>le_rfl))
   simpa only[mul_one,one_mul] using mul_mem_mul (slab_good (x-1) (y-1) a b).1 (hi hf)
 rw[Set.mem_singleton_iff] at hh
 rw[hh]
 change f*Q∈A*frame 2 2
 rw[h.law,mul_add,mul_comm w₂,mul_left_comm]
 exact add_mem (mul_le_mul_right pair_plane A (h.numerator hf))
  (mul_mem_mul h.bottom (pair_w (mul_mem_mul hf (varied_var _))))
theorem PolarData.estimate(h:PolarData Q N D x y a b){l:List System}
  (hl:ProperList l)(hd:dim Z₀≤l.length+1):
  mixed Z₀ (varied Ω Q::l)≤ mixed Z₀ (frame 2 2::l) +
   ((x:ℚ)-y-1)*mixed Z₀ (axisU::l)+(y-1:ℚ)*mixed Z₀ (frame 1 1::l) +
   (a*mixed Z₀ (S::l)+b*mixed Z₀ (T::l)):=by
 have hh:=mixed_mono hl hd (axisU_good.mul (varied_good _))
  ((slab_good _ _ _ _).mul (frame_good _ _)) h.cover
 have h₁:=h.vertical
 have h₂:=h.xy
 rw[mixed_mul hl hd axisU_good (varied_good _),
  mixed_mul hl hd (slab_good _ _ _ _) (frame_good _ _),
  slab_mixed hl hd (by omega),Nat.cast_sub (by omega:1≤y),
  Nat.cast_sub (by omega:1≤x),Nat.cast_one] at hh
 linarith only[hh]
end
end
section
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual
/- IrisGeoExcess -/
section
variable{Z₀ C:Ideal R}{F Q N D:R}{d a b:ℕ}
def jetExcess(Z₀:Ideal R):ℚ:=
 mixed Z₀ [frame 2 2,S,T]-2*mixed Z₀ [frame 1 1,S,T]
theorem jetExcess_nn(hd:dim Z₀=3):0≤jetExcess Z₀:=
 sub_nonneg.mpr (jet_index seeds_proper hd.le)
theorem PlaneLaw.xy(q:PlaneLaw Z₀ F d):planeY F≤planeX F:=by
 rw[←local_vertical q.free,←local_total q.free]
 exact Plane.vertical_le_total _
theorem PlaneLaw.exactG(q:PlaneLaw Z₀ F d)(hd:dim Z₀=3):
  degreeG Z₀=Plane.curveFee θ (planeX F) (planeY F) d (jetExcess Z₀):=by
 rw[degreeG,jet_mixed seeds_proper hd.le,axisU,q.value,jetExcess,q.total]
 unfold Plane.curveFee Plane.fee θ
 ring
theorem PlaneLaw.fee_le(q:PlaneLaw Z₀ F d)(hd:dim Z₀=3):
  Plane.fee θ (planeX F) (planeY F)≤degreeG Z₀:=by
 have hf:=Dual.slope.le_fee (x:=(planeX F:ℚ)) (y:=planeY F) (by exact_mod_cast q.xy)
 have hd':(1:ℚ)≤d:=by exact_mod_cast q.pos
 apply le_trans _ (q.lowerG hd)
 exact le_mul_of_one_le_left ((Nat.cast_nonneg _).trans hf) hd'
theorem PlaneLaw.one_le(q:PlaneLaw Z₀ F d)(hd:dim Z₀=3)(hy:0<planeY F):
  1≤degreeG Z₀:=by
 exact(show(1:ℚ)≤planeY F by exact_mod_cast hy).trans
  ((Dual.slope.le_fee (by exact_mod_cast q.xy)).trans (q.fee_le hd))
theorem PlaneLaw.polar_price(q:PlaneLaw Z₀ F d)(hp:Z₀.IsPrime)
  (hd:dim Z₀=3)(hi:seedIdeal Z₀= ⊥)
  (u:PolarData Q N D (planeX F) (planeY F) a b):
  mixed Z₀ [varied Ω Q,S,T] ≤
   d*(Plane.area (planeX F) (planeY F)+planeX F-planeY F)+jetExcess Z₀:=by
 have hh:=u.estimate seeds_proper hd.le
 rw[axisU,q.value,q.total,seeds_left hp hd hi,seeds_right hp hd hi] at hh
 rw[jetExcess,q.total]
 unfold Plane.area
 linarith only[hh]
theorem PlaneLaw.proper(q:PlaneLaw Z₀ F d)(hp:Z₀.IsPrime)
  (hd:dim Z₀=3)(hi:seedIdeal Z₀= ⊥)
  (u:PolarData Q N D (planeX F) (planeY F) a b)(hn:Q∉Z₀)
  (hc:C.IsPrime)(hs:dim C=2)(hle:Z₀≤C)(hm:Q∈C)
  {j:ℚ}(hj:j≤ surfaceN C):
  Plane.Proper (planeX F) (planeY F) d (jetExcess Z₀) j:=by
 refine⟨by exact_mod_cast q.xy,by exact_mod_cast u.vertical,by exact_mod_cast q.pos,
  jetExcess_nn hd,?_⟩
 exact hj.trans ((component_cut hp hd hn hc hs hle hm seeds_proper rfl
  (varied_good _) (varied_var _)).trans (q.polar_price hp hd hi u))
end
/- IrisGeoPolarBox -/
section
local notation "w₂" => (MvPolynomial.X 2 : R)
variable{J Z₀:Ideal R}{F N Q D:R}{d x y x' y' a b:ℕ}{g:ℚ}
def budget(x y a b:ℕ):=frame x y*(S^a*T^b)
theorem budget_good(x y a b:ℕ):Good (budget x y a b):=
 (frame_good x y).mul ((S_good.pow a).mul (T_good.pow b))
theorem frame_prod(hx:x+x'≤d)(hy:y+y'≤a):frame x y*frame x' y'≤frame d a:=by
 apply Submodule.mul_le.mpr
 intro p hp q hq
 exact box_incl slots hx hy (by intro i;fin_cases i <;>simp) (box_mul slots hp hq)
theorem slab_budget(hx:y≤x)(hy:y≤y')(a b:ℕ):
  slab x y a b≤budget x y' a b:=by
 apply mul_le_mul_left
 apply Submodule.mul_le.mpr
 intro p hp q hq
 have hr:=box_mul slots (box_pow slots (axisU_cap _ hp)) (box_pow slots hq)
 exact box_incl slots (by omega) (by omega) (by intro i;fin_cases i <;>simp) hr
theorem PolarData.budget(h:PolarData Q N D x y a b):Q∈Geo.budget x (y+1) a b:=by
 rw[h.law]
 apply add_mem (slab_budget (min_le_left ..) (min_le_right ..) a b h.top)
 have hv:=h.vertical
 have hu:=h.xy
 have hw:w₂∈frame 1 2:=by
  simpa using frame_mem (d:=1) (w:=2) (a:=0) (b:=0) (c:=1) Dp Dp
 have hl:frame 1 2*Geo.budget (x-1) (y-1) a b≤Geo.budget x (y+1) a b:=by
  rw[Geo.budget,Geo.budget,←mul_assoc]
  exact mul_le_mul_left (frame_prod (by omega) (by omega)) _
 exact hl (mul_mem_mul hw (slab_budget (by omega:y-1≤x-1) le_rfl a b h.bottom))
theorem budget_bound{l:List System}(hl:ProperList l)(hd:dim J≤l.length+1)
  (hx:θ*(x:ℚ)≤g)(hy:(y:ℚ)≤g)(a b:ℕ):
  mixed J (budget x y a b::l) ≤ g/θ*(mixed J («Y»::l)/88024) +
   (a*mixed J (S::l)+b*mixed J (T::l)):=by
 rw[budget,mixed_mul hl hd (frame_good _ _) ((S_good.pow _).mul (T_good.pow _)),
  mixed_mul hl hd (S_good.pow _) (T_good.pow _),mixed_pow hl hd S_good,mixed_pow hl hd T_good]
 exact add_le_add (mixed_frame hl hd ((le_div_iff₀ θ_pos).mpr (by rwa[mul_comm]))
  (by unfold θ;linarith only[hy])) le_rfl
theorem PlaneLaw.polar_bound(q:PlaneLaw Z₀ F d)(hd:dim Z₀=3)(hg:degreeG Z₀≤g)
  {l:List System}(hl:ProperList l)(hj:dim J≤l.length+1)(a b:ℕ):
  mixed J (budget (planeX F) (planeY F+1) a b::l) ≤
   (g+1)/θ*(mixed J («Y»::l)/88024) + (a*mixed J (S::l) + b*mixed J (T::l)) := by
 have hf:=(q.fee_le hd).trans hg
 have hy:=(Dual.slope.le_fee (by exact_mod_cast q.xy)).trans hf
 unfold Plane.fee at hf
 apply budget_bound hl hj _ _ a b
 · linarith only[hf,mul_nonneg (sub_nonneg.mpr Dual.slope.lt.le) (Nat.cast_nonneg (α:=ℚ) (planeY F))]
 rw[Nat.cast_add,Nat.cast_one]
 exact add_le_add hy le_rfl
end
end
end Iris71.Geo
/- IrisHeightDivide -/
section
namespace Iris71.Height
open Module Submodule Atlas71.Multi Koala73.Geometry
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
theorem Clear.bound(h:Clear I d A B)(hp:I.IsPrime)(hn:d∉I)(hb:Good B):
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
  Clear (I.map f) (f d) (liftSystem E f A) (liftSystem E f B):=by
 intro z hz
 unfold liftSystem at hz
 induction hz using Submodule.span_induction with
 | mem a ha=>
  obtain⟨x,hx,rfl⟩:=ha
  obtain⟨y,hy,he⟩:=h x hx
  refine⟨_,change_mem E f hy,?_⟩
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
  (hn:g∉J)(ha:Good A')(hb:Good B'):mixed J [A']≤ mixed J [B']:=by
 apply degree_le ha hb hd hd
 intro i j
 have he:=(Clear.ident J ((standard σ K)^i)).mul (h.pow j)
 rw[one_mul] at he
 exact he.bound hp (by simpa using mt (hp.mem_of_pow_mem (n:=j)) hn)
  (((standard_good _ _).pow _).mul (hb.pow _))
end Iris71.Height
end
/- IrisGeoGraphRate -/
section
namespace Iris71.Geo
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable{J Z₀ C:Ideal R}{F N Q D:R}{d a b:ℕ}{g:ℚ}
theorem T_image:liftSystem (Generic 1) (generic slotsT Ω) T=1:=by
 rw[T_varied,varied,change_span,Set.image_insert_eq,Set.image_singleton,map_one]
 change span (Generic 1) {1,generic slotsT Ω (seedPoly slotsT Ω 0)}=_
 rw[generic_right]
 apply le_antisymm (span_le.mpr ?_) (Submodule.one_le.mpr (subset_span (by simp)))
 rintro _ (rfl|hx)
 · exact Submodule.mem_one.mpr ⟨1,map_one _⟩
 rw[Set.mem_singleton_iff] at hx
 exact Submodule.mem_one.mpr ⟨_,hx.symm⟩
theorem T_square(hp:C.IsPrime)(hd:dim C=2)(ht:Nonconstant C 4):
  mixed C [T,T]=0:=by
 let:Infinite (Generic 1):=Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
 have hm:=generic_dimension slotsT hp (independent_slotsT hp ht)
 rw[hd,Fintype.card_fin] at hm
 have he:=mixed_pow (l:=[]) (by simp[ProperList])
  (show dim (C.map (generic slotsT Ω))≤1 by omega) (standard_good (Fin 4) (Generic 1)) 0
 rw[pow_zero,Nat.cast_zero,zero_mul] at he
 rw[mixed_slotsT hp ht (l:=[T]) (by simpa[ProperList] using T_good) (by simp[hd]),
  List.map_cons,List.map_nil,T_image]
 exact he
theorem power_clear(h:MvPolynomial.X 3^d-MvPolynomial.X 4∈J):
  Clear J 1 T (S^d):=by
 have hi:T≤S^d⊔J.restrictScalars Ω:=by
  rw[T_varied]
  apply span_le.mpr
  rintro _ (rfl|hx)
  · exact Submodule.mem_sup_left (S_good.pow d).1
  rw[Set.mem_singleton_iff] at hx
  rw[hx]
  apply Submodule.mem_sup.mpr
  refine⟨MvPolynomial.X 3^d,?_,_,J.neg_mem h,by ring⟩
  rw[S_varied];exact varied_mem _ le_rfl
 intro x hx
 obtain⟨v,hv,w,hw,he⟩:=Submodule.mem_sup.mp (hi hx)
 exact⟨v,hv,by rw[one_mul,←he,add_sub_cancel_left];exact hw⟩
theorem power_cost(hp:J.IsPrime)(hd:dim J=1)(hs:Nonconstant J 3)
  (he:MvPolynomial.X 3^d-MvPolynomial.X 4∈J)(h₀:0<d):
  lineR J=d*lineN J∧Nonconstant J 4:=by
 apply via_line hp hd hs
 intro E _ _ _ _ _ f hf
 have hh:=(power_clear he).degree hp hd.le (fun h=>hp.ne_top ((Ideal.eq_top_iff_one J).mpr h)) T_good (S_good.pow _)
 rw[mixed_pow (l:=[]) (by simp[ProperList]) hd.le S_good] at hh
 rw[hf.vanish,map_sub,map_pow,sub_eq_zero] at he
 refine⟨hh.antisymm ?_,hf.power_varies hs h₀ he⟩
 rw[S_varied,T_varied]
 exact power_degree hd.le hf.vanish h₀ he
theorem graph_cost(hp:J.IsPrime)(hd:dim J=1)(hs:Nonconstant J 3)
  (he:pEquation∈J):
  lineR J=Census.p*lineN J∧Nonconstant J 4:=by
 rw[←p_eq]
 exact power_cost hp hd hs he (show 0<p7000 by decide)
theorem PlaneLaw.accident(q:PlaneLaw Z₀ F d)(hd:dim Z₀=3)(hg:degreeG Z₀≤g)
  (u:PolarData Q N D (planeX F) (planeY F) a b)
  (hc:C.IsPrime)(hs:dim C=2)(hn:Q∉C)
  (hp:J.IsPrime)(hj:dim J=1)(hl:C≤J)(h₃:Nonconstant J 3)
  (he:pEquation∈J)(hm:Q∈J):
  Census.p*lineN J≤(g+1)*surfaceJ C/θ+a*surfaceN C:=by
 have ht:ProperList [T]:=by simpa[ProperList] using T_good
 have hh:=(component_cut hc hs hn hp hj hl hm ht rfl (budget_good ..) u.budget).trans
  (q.polar_bound hd hg ht hs.le _ _)
 obtain⟨hR,hv⟩:=graph_cost hp hj h₃ he
 rw[T_square hc hs (fun c h=>hv c (hl h)),mul_zero,add_zero] at hh
 rw[←hR]
 unfold lineR surfaceJ surfaceN θ
 unfold θ at hh
 linarith only[hh]
theorem PlaneLaw.away{s:K}{G:Decoders}{Γ:Finset K}
  (q:PlaneLaw Z₀ F d)(hd:dim Z₀=3)(hg:degreeG Z₀≤g)
  (u:PolarData Q N D (planeX F) (planeY F) a b)
  (hp:J.IsPrime)(hj:dim J=1)(h₃:Nonconstant J 3)
  (he:pEquation∈J)(hm:Q∉J)(hz:On G s J Γ)
  (hQ:∀z∈Γ,MvPolynomial.aeval (point G s z) Q=0):
  (Γ.card:ℚ)≤(g+1)/θ*lineH J+(Census.p*b+a)*lineN J:=by
 have hh:=(point_cut hp hj.le (budget_good ..) hm u.budget (point_injective G s) hz hQ).trans
  (q.polar_bound hd hg (l:=[]) (by simp[ProperList]) hj.le _ _)
 apply hh.trans
 change _+(_*lineN J+_*lineR J)≤_
 rw[(graph_cost hp hj h₃ he).1]
 unfold lineH
 exact le_of_eq (by ring)
end Iris71.Geo
end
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
/- IrisGeoScalar -/
noncomputable section
namespace Iris71.Geo
set_option backward.isDefEq.respectTransparency false
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Physical
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Koala7014.Bezout4Cap (Chamber4 nag8)
open Koala7014.IsolatedJet22J (lamMode1 Kcost1)
open Polynomial
variable{E D:Type} [Field E][Field D][Algebra D E][Module.Finite D E]
variable{α:E}{d:ℕ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
theorem scalar_caps(h:(minpoly D α).natDegree≤d+1)(f:MvPolynomial (Fin 3) D):
  MvPolynomial.aeval ![α,0,0] f∈space D ![α,0,0] (Quartz71.Census.Slice (d,0,0,0)):=by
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
 exact⟨Finsupp.single 0 i,by simp[Quartz71.Census.Slice,nag8,hd],
  by simp[Physical.value]⟩
variable{J:Ideal R} [Algebra Ω E][Algebra (Generic 1) E][IsScalarTower Ω (Generic 1) E]
variable[Module.Finite (Generic 1) E]
variable{f:R →ₐ[Ω] E}{w:K}{G:Decoders}{Γ t:Finset K}{h:ℕ}
theorem Fibre.scalar_price(hf:Fibre J f)(hd:dim J≤1)(hu:Nonconstant J 0)
  (hz:On G w J Γ)(p:Packet G w t h)(hl:980≤h)(hh:h≤5433)(hΓ:Γ⊆t)
  (hn:lineN J<p7000)
  (hs:(minpoly (Generic 1) (f (MvPolynomial.X 0))).natDegree≤1001):
  (Γ.card:ℚ)≤8900*lineH J:=by
 obtain⟨he,hK⟩:=Quartz71.Curve.cost_rectangle
  ((Quartz71.Curve.lam_mono (T:=178363) (L0:=(1000,0,0,0))
   (show 131071+h≤136504 by omega)).trans Dp)
 have hspan:∀q,MvPolynomial.aeval (R:=Generic 1) (jet f (pick (1000,0,0,0))) q ∈
   space (Generic 1) (jet f (pick (1000,0,0,0))) (Quartz71.Census.Slice (1000,0,0,0)):=by
  have hy:jet f (pick (1000,0,0,0))= ![f (MvPolynomial.X 0),0,0]:=by simp[jet,pick]
  rw[hy]
  exact scalar_caps (d:=1000) hs
 have h₀:0≤lineH J:=div_nonneg
  (mixed_nonneg (l:=[«Y»]) (by simpa [ProperList] using (show Good «Y» from box_good ..)) hd)
  (by norm_num)
 have h₁:=hf.direct hd hu hz p hl hh hΓ hn (by unfold Chamber4;decide) Dp
  he (q:=1000) le_rfl Dp hspan
 have hk:(Kcost1 178363 (131071+h) (1000,0,0,0):ℚ)≤89000:=by exact_mod_cast hK
 norm_num at h₁
 linarith only[h₁,h₀,mul_le_mul_of_nonneg_right hk h₀]
end Iris71.Geo
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
/- IrisGeoFlatPrice -/
section
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual
open Iris71.Physical
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Koala7014.Bezout4Cap (Cap4 Chamber4)
open Koala7014.IsolatedJet22J (lamMode1 Kcost1)
open MvPolynomial (aeval)
variable{J:Ideal R}{E:Type} [Field E][Algebra Ω E]
variable{f:R →ₐ[Ω] E}{s:K}{G:Decoders}{Γ t:Finset K}{h d w:ℕ}
variable{P:Phase}{D x:ℚ}
theorem slab_value_mem(f:R →ₐ[Ω] E)(d w:ℕ)(m:Fin 3 →₀ ℕ)
  (hm:m∈Quartz71.Census.Slice (d,w,0,w)):
  Physical.value (jet f (pick (d,w,0,w))) m∈(slab d w 0 0).map f.toLinearMap:=by
 obtain⟨h₂,h₁,hi,hd⟩:=hm
 dsimp only at h₂ h₁ hi hd
 have hh:=plane_term (i:=m 0) (j:=m 1) (x:=d) (y:=w) (by omega) (by omega)
 have hv:jet f (pick (d,w,0,w)) 1^m 1=f (MvPolynomial.X 1)^m 1:=by
  by_cases h:1≤w
  · simp[jet,pick,h]
  rw[show m 1=0 by omega,pow_zero,pow_zero]
 rw[slab,pow_zero,pow_zero,mul_one,mul_one]
 refine⟨_,hh,?_⟩
 rw[AlgHom.toLinearMap_apply,map_mul,map_pow,map_pow,Physical.value,hv,
  show m 2=0 by omega,pow_zero,mul_one]
 rfl
variable[Algebra (Generic 1) E][IsScalarTower Ω (Generic 1) E][Module.Finite (Generic 1) E]
theorem Fibre.slab_weighted(hf:Fibre J f)(hd:dim J≤1)(hu:Nonconstant J 0)
  (hz:On G s J Γ)(p:Packet G s t h)(ht:Tuning P h)(hΓ:Γ⊆t)
  (hn:lineN J<p7000)(hw:w≤d)(hp:1≤d)
  (hx:((9920+h:ℕ):ℚ)*d+122920*w≤x)
  (hspan:∀q,aeval (R:=Generic 1) (jet f (pick (d,w,0,w))) q ∈
   space (Generic 1) (jet f (pick (d,w,0,w))) (Quartz71.Census.Slice (d,w,0,w))):
  reciprocal x*Γ.card≤((d:ℚ)-w)*mixed J [axisU]+w*mixed J [frame 1 1]:=by
 have hh:Chamber4 (d,w,0,w):=flat_chamber true hw
 have hx':(lamMode1 178363 (131071+h) (d,w,0,w):ℚ)≤ max 18720360 x:=by
  apply(Koala7014.IsolatedJet22J.lam_scale (s:=(d,w,0,w)) hw ht.low ht.high).trans
  apply max_le_max le_rfl
  simpa only[Nat.cast_add,Nat.cast_ofNat] using hx
 have h₁:=hf.weighted hd hu hz p ht hΓ hn hh hp hx' (slab_good d w 0 0) (slab_value_mem f d w) hspan
 rw[slab_mixed (l:=[]) (by simp[ProperList]) hd hw] at h₁
 simpa only[Nat.cast_zero,zero_mul,add_zero] using h₁
theorem Fibre.value_weighted(hf:Fibre J f)(hd:dim J≤1)(hu:Nonconstant J 0)
  (hz:On G s J Γ)(p:Packet G s t h)(ht:Tuning P h)(hΓ:Γ⊆t)
  (hn:lineN J<p7000)(hd':1≤d)
  (hx:((9920+h:ℕ):ℚ)*d≤x)
  (hs:(minpoly (Generic 1) (f (MvPolynomial.X 0))).natDegree≤d+1):
  reciprocal x*Γ.card≤d*mixed J [axisU]:=by
 have hy:jet f (pick (d,0,0,0))= ![f (MvPolynomial.X 0),0,0]:=by simp[jet,pick]
 have hh:=hf.slab_weighted hd hu hz p ht hΓ hn (Nat.zero_le _) hd'
  (x:=x) (by simpa using hx) (by rw[hy];exact scalar_caps hs)
 simpa only[Nat.cast_zero,zero_mul,add_zero,sub_zero] using hh
theorem scalar_line(hp:J.IsPrime)(hd:dim J=1)(hs:Nonconstant J 3)
  (hu:Nonconstant J 0)(hz:On G s J Γ)(p:Packet G s t h)(ht:Tuning P h)(hΓ:Γ⊆t)
  (hn:lineN J<p7000)(hD:lineN J≤D):
  reciprocal (P.L*D)*Γ.card≤D*lineH J:=by
 have h₀:=(lineN_pos hp hd hs).trans hD
 have h₁:1≤ ⌊D⌋₊ := Nat.le_floor (by simpa using h₀)
 have h₂:=Nat.floor_le (by linarith only[h₀]:0≤D)
 apply via_line hp hd hs
 intro E _ _ _ _ _ f hf
 have hx:((9920+h:ℕ):ℚ)*⌊D⌋₊ ≤ P.L*D:=by
  have h₃:9920+h≤P.L:=by have:=ht.jet;omega
  exact mul_le_mul (Nat.cast_le.mpr h₃) h₂ (Nat.cast_nonneg _) (Nat.cast_nonneg _)
 rw[hf.degree] at hD
 have h₄:=Nat.le_floor hD
 have hh:=hf.value_weighted hd.le hu hz p ht hΓ hn h₁ hx
  ((minpoly.natDegree_le _).trans (h₄.trans (Nat.le_succ _)))
 exact hh.trans (mul_le_mul h₂ (value_le hd.le)
  (mixed_nonneg (l:=[axisU]) (by simpa[ProperList] using axisU_good) hd.le)
  (by linarith only[h₀]))
end
/- IrisGeoOnCut -/
section
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable{Z₀ C:Ideal R}{F Q N D:R}{d a b:ℕ}{P:Phase}
variable{s:K}{G:Decoders}{Γ:Finset K}{z:Entry}
theorem Panel.on_high(c:Panel C P G s Γ)(q:PlaneLaw Z₀ F d)(hp:Z₀.IsPrime)
  (hd:dim Z₀=3)(hi:seedIdeal Z₀= ⊥)(hle:Z₀≤C)
  (u:PolarData Q N D (planeX F) (planeY F) a b)(hn:Q∉Z₀)(hm:Q∈C)
  (hg:degreeG Z₀≤z.G)(hb:2≤planeY F∨4≤planeX F):
  (surfaceSheet C c.size.le Γ.card).High P z:=by
 have hj:=projected_N c.prime c.size c.seeds true
 exact Sheet.High.plane (q.proper hp hd hi u hn c.prime c.size hle hm hj)
  (by exact_mod_cast hb) ((q.exactG hd).ge.trans hg)
  (c.reads q.prime (hle q.mem) q.free u.vertical)
theorem Panel.on_low(c:Panel C P G s Γ)(q:PlaneLaw Z₀ F d)(hp:Z₀.IsPrime)
  (hd:dim Z₀=3)(hi:seedIdeal Z₀= ⊥)(hle:Z₀≤C)
  (u:PolarData Q N D (planeX F) (planeY F) a b)(hn:Q∉Z₀)(hm:Q∈C)
  (hg:degreeG Z₀≤z.G)(hy:planeY F=1)(hx:planeX F≤6):
  (surfaceSheet C c.size.le Γ.card).Low P z:=by
 have hj:=projected_N c.prime c.size c.seeds false
 have hh:=q.proper hp hd hi u hn c.prime c.size hle hm hj
 have hG:=(q.exactG hd).ge.trans hg
 rw[hy,Nat.cast_one] at hh hG
 have h₁:1≤ surfaceN (projected false C):=by
  apply via_surface (show(projected false C).IsPrime from c.prime.comap _)
   (projected_dimension c.prime c.size c.seeds false) (projected_seed c.seeds false)
  intro E _ _ _ _ _ f hf
  rw[hf.degree]
  exact_mod_cast (finrank_pos (R:=Generic 2) (M:=E))
 exact Sheet.Low.value hh (by exact_mod_cast hx) hG (c.scalar h₁ (le_add_of_nonneg_right zero_le_one))
theorem Panel.on_value(c:Panel C P G s Γ)(q:PlaneLaw Z₀ F d)
  (hd:dim Z₀=3)(hle:Z₀≤C)
  (hg:degreeG Z₀≤z.G)(hy:planeY F=0)(h₁:1≤z.G):
  (surfaceSheet C c.size.le Γ.card).High P z:=by
 have hx:=(q.fee_le hd).trans hg
 rw[Plane.fee,hy,Nat.cast_zero,mul_zero,add_zero] at hx
 exact Sheet.High.scalar (c.scalar_charge q.prime (hle q.mem) q.free hy h₁ hx)
end
/- IrisGeoInvariant -/
section
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual
local notation "w₂" => (MvPolynomial.X 2 : R)
variable{Z₀ C:Ideal R}{A B:System}{F Q N D:R}{x y d a b:ℕ}
theorem mixed_clear(hp:Z₀.IsPrime)(hd:dim Z₀=3)(hi:seedIdeal Z₀= ⊥)
  (ha:Good A)(hb:Good B)(hn:D∉Z₀)(hc:Clear Z₀ D A B):
  mixed Z₀ [A,S,T]≤ mixed Z₀ [B,S,T]:=by
 let:Infinite (Generic 2):=Infinite.of_injective _ (algebraMap Ω (Generic 2)).injective
 rw[mixed_seed hp hd hi ha,mixed_seed hp hd hi hb]
 obtain⟨hj,he⟩:=generic_prime slots hp (independent_slots hi)
 have hJ:=generic_dimension slots hp (independent_slots hi)
 rw[Fintype.card_fin,hd] at hJ
 have hn':generic slots Ω D∉Z₀.map (generic slots Ω):=by
  intro hv
  apply hn
  rw[←he]
  exact hv
 exact(hc.lift (E:=Generic 2) (generic slots Ω)).degree hj (by omega) hn'
  (ha.change_system _ _) (hb.change_system _ _)
theorem PolarData.resolve(h:PolarData Q N D x y a b)(hz:Q∈Z₀):
  Clear Z₀ D (frame 2 2) (slab (x-1) (y-1) a b*(frame 1 1)^2):=by
 let M:=slab (x-1) (y-1) a b*(frame 1 1)^2
 let H:=M⊔Z₀.restrictScalars Ω
 suffices hl:frame 2 2≤H.comap (LinearMap.mulLeft Ω D) by
  intro f hf
  obtain⟨g,hg,t,ht,he⟩:=Submodule.mem_sup.mp (show D*f∈H from hl hf)
  exact⟨g,hg,by rw[←he,add_sub_cancel_left];exact ht⟩
 rw[pair_eq]
 refine sup_le ?_ ?_
 · intro f hf
   exact Submodule.mem_sup_left (mul_mem_mul h.bottom hf)
 apply Submodule.mul_le.mpr
 intro f hf
 suffices hl:varied Ω w₂≤H.comap (LinearMap.mulLeft Ω (D*f)) by
  intro g hg
  change D*(f*g)∈H
  rw[←mul_assoc]
  exact hl hg
 apply span_le.mpr
 rintro _ (rfl|hh)
 · change D*f*1∈H
   rw[mul_one]
   have hi:axisU≤(frame 1 1)^2:=by
    rw[sq]
    exact(axisU_in.trans (box_incl slots le_rfl (by decide:0≤1) (fun _=>le_rfl))).trans
     (le_prod (frame_good 1 1).1)
   exact Submodule.mem_sup_left (mul_mem_mul h.bottom (hi hf))
 rw[Set.mem_singleton_iff] at hh
 rw[hh]
 change D*f*w₂∈H
 apply Submodule.mem_sup.mpr
 refine⟨-(f*N),neg_mem (h.numerator hf),f*Q,Z₀.mul_mem_left _ hz,?_⟩
 rw[h.law]
 ring
theorem PlaneLaw.invariant_price(q:PlaneLaw Z₀ F d)(hp:Z₀.IsPrime)
  (hd:dim Z₀=3)(hi:seedIdeal Z₀= ⊥)
  (u:PolarData Q N D (planeX F) (planeY F) a b)(hz:Q∈Z₀)(hn:D∉Z₀):
  jetExcess Z₀≤d*(Plane.area (planeX F) (planeY F)-planeX F):=by
 have hh:=mixed_clear hp hd hi (frame_good 2 2)
  ((slab_good _ _ _ _).mul ((frame_good _ _).pow _)) hn (u.resolve hz)
 have h₁:=u.vertical
 have h₂:=u.xy
 rw[mixed_mul seeds_proper hd.le (slab_good ..) ((frame_good _ _).pow _),
  mixed_pow seeds_proper hd.le (frame_good _ _),slab_mixed seeds_proper hd.le (by omega),
  axisU,q.value,q.total,seeds_left hp hd hi,seeds_right hp hd hi,Nat.cast_ofNat,
  Nat.cast_sub (by omega:1≤planeY F),Nat.cast_sub (by omega:1≤planeX F),
  Nat.cast_one] at hh
 rw[jetExcess,q.total]
 unfold Plane.area
 linarith only[hh]
end
end Iris71.Geo
/- IrisGeoBirational -/
section
namespace Iris71.Height
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry
variable{K E σ ι:Type} [Field K][Field E][Algebra K E]
variable{f:(MvPolynomial σ K) →ₐ[K] E}{g₁:(MvPolynomial ι K) →ₐ[K] E}{φ:(MvPolynomial ι K) →ₐ[K] (MvPolynomial σ K)}
def Ratio(g₁:(MvPolynomial ι K) →ₐ[K] E)(x:E):= ∃a b,g₁ b≠0∧g₁ a/g₁ b=x
theorem Ratio.eval(g₁:(MvPolynomial ι K) →ₐ[K] E)(p:(MvPolynomial ι K)):Ratio g₁ (g₁ p):=
 ⟨p,1,by simp,by simp⟩
variable{x y:E}
theorem Ratio.add(h:Ratio g₁ x)(h':Ratio g₁ y):Ratio g₁ (x+y):=by
 obtain⟨a,b,hb,rfl⟩:=h
 obtain⟨c,d,hd,rfl⟩:=h'
 exact⟨a*d+b*c,b*d,by rw[map_mul];exact mul_ne_zero hb hd,
  by rw[map_add,map_mul,map_mul,map_mul,div_add_div _ _ hb hd]⟩
theorem Ratio.mul(h:Ratio g₁ x)(h':Ratio g₁ y):Ratio g₁ (x*y):=by
 obtain⟨a,b,hb,rfl⟩:=h
 obtain⟨c,d,hd,rfl⟩:=h'
 exact⟨a*c,b*d,by rw[map_mul];exact mul_ne_zero hb hd,
  by rw[map_mul,map_mul,div_mul_div_comm]⟩
theorem Ratio.div(h:Ratio g₁ x)(h':Ratio g₁ y)(hy:y≠0):Ratio g₁ (x/y):=by
 obtain⟨a,b,hb,rfl⟩:=h
 obtain⟨c,d,hd,rfl⟩:=h'
 have hc:g₁ c≠0:=fun h=>hy (by rw[h,zero_div])
 exact⟨a*d,b*c,by rw[map_mul];exact mul_ne_zero hb hc,
  by rw[map_mul,map_mul,div_div_div_eq]⟩
theorem ratios_from_coords(hf:Ratios f)
  (h:∀i,Ratio g₁ (f (MvPolynomial.X i))):Ratios g₁:=by
 have he (p:(MvPolynomial σ K)):Ratio g₁ (f p):=by
  induction p using MvPolynomial.induction_on with
  | C c=>
   rw[show MvPolynomial.C c=algebraMap K (MvPolynomial σ K) c from rfl,AlgHom.commutes,←g₁.commutes]
   exact Ratio.eval _ _
  | add p q hp hq=>rw[map_add];exact hp.add hq
  | mul_X p i hp=>rw[map_mul];exact hp.mul (h i)
 intro x
 obtain⟨p,q,hq,rfl⟩:=hf x
 exact(he p).div (he q) hq
variable[Fintype ι][Fintype σ][Infinite K]{l:List (Submodule K (MvPolynomial ι K))}
theorem ratio_mixed(h:Ratios (f.comp φ))(hl:ProperList l)
  (hd:dim (RingHom.ker f)≤l.length)(he:dim (RingHom.ker (f.comp φ))≤l.length):
  mixed (RingHom.ker f) (l.map (carry φ))=mixed (RingHom.ker (f.comp φ)) l:=by
 have hh:f.comp φ=castTo (f.comp φ) E:=by ext p:1;rfl
 obtain⟨k,hk⟩:=horizontal h hh hl hd he
 have hk':extensionSize E f k=1:=by
  have hi:=extension_pos E f k
  have hu:=Submodule.finrank_le
   («over» E (((standard σ K)^k : Submodule K (MvPolynomial σ K)).map f.toLinearMap))
  rw[Module.finrank_self] at hu
  unfold extensionSize at *
  omega
 rw[hk _ le_rfl,hk',Nat.cast_one,one_mul]
end Iris71.Height
end
namespace Iris71.Geo
/- IrisGeoPlaneGraph -/
section
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height
open MvPolynomial (degreeOf rename)
local notation "π" => (rename planeVar : MvPolynomial (Fin 4) Ω →ₐ[Ω] R)
local notation "w₂" => (MvPolynomial.X 2 : R)
variable{Z₀:Ideal R}{A B:System}{F Q N D:R}{x y d a b:ℕ}
theorem pre_mul(ha:A≤(π).range.toSubmodule)(hb:B≤(π).range.toSubmodule):
  A*B≤(π).range.toSubmodule:=Submodule.mul_le.mpr (fun _ hx _ hy=>
 (π).range.mul_mem (ha hx) (hb hy))
theorem pre_pow(ha:A≤(π).range.toSubmodule)(n:ℕ):A^n≤(π).range.toSubmodule:=by
 induction n with
 | zero=>rw[pow_zero];exact Submodule.one_le.mpr (π).range.one_mem
 | succ n ih=>rw[pow_succ];exact pre_mul ih ha
theorem pre_var{i:Fin 5}(h:i≠2):
  varied Ω (MvPolynomial.X i:R)≤(π).range.toSubmodule:=by
 apply span_le.mpr
 rintro _ (rfl|hh)
 · exact(π).range.one_mem
 rw[Set.mem_singleton_iff] at hh
 rw[hh]
 exact plane_pre (F:=MvPolynomial.X i) (by simp[MvPolynomial.degreeOf_X,Ne.symm h,h])
theorem slab_pre(h:F∈slab x y a b):∃f,π f=F:=by
 have h₀:axisU≤(π).range.toSubmodule:=pre_var Dp
 have h₁:frame 1 1≤(π).range.toSubmodule:=fun f hf=>
  plane_pre ((plane_uv_mem f).mp hf).2.2.1
 have h₂:S≤(π).range.toSubmodule:=by rw[S_varied];exact pre_var Dp
 have h₃:T≤(π).range.toSubmodule:=by rw[T_varied];exact pre_var Dp
 exact pre_mul (pre_mul (pre_pow h₀ _) (pre_pow h₁ _)) (pre_mul (pre_pow h₂ _) (pre_pow h₃ _)) h
theorem PolarData.ratios(h:PolarData Q N D x y a b)[Z₀.IsPrime]
  (hz:Q∈Z₀)(hn:D∉Z₀):Ratios ((geomPoint Z₀).comp π):=by
 let f:=geomPoint Z₀
 let g₀:=f.comp π
 apply ratios_from_coords (geom_ratios Z₀)
 intro i
 by_cases hi:i=2
 · subst i
   obtain⟨n,hn'⟩:=slab_pre h.top
   obtain⟨d,hd⟩:=slab_pre h.bottom
   have hq:f Q=0:=by rw[←RingHom.mem_ker,ker_geomPoint];exact hz
   have hd':f D≠0:=fun he=>hn (by rw[←ker_geomPoint Z₀];exact he)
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
 exact Ratio.eval _ _
end
/- IrisGeoDegreeOne -/
section
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual
open MvPolynomial (degreeOf rename)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
local notation "π" => (rename planeVar : MvPolynomial (Fin 4) Ω →ₐ[Ω] R)
variable{Z₀ C:Ideal R}{F Q N D:R}{x y d a b:ℕ}
theorem PlaneLaw.eq_span(q:PlaneLaw Z₀ F d){f:MvPolynomial (Fin 4) Ω}(he:π f=F):
  planeIdeal Z₀=Ideal.span {f}:=by
 ext g
 change π g∈Z₀↔_
 rw[q.test (π g) (plane_free g),←he,←pull_span planeVar_inj f,
  Ideal.mem_comap,Ideal.mem_span_singleton]
theorem PlaneLaw.degree_one(q:PlaneLaw Z₀ F d)(hp:Z₀.IsPrime)
  (hd:dim Z₀=3)(u:PolarData Q N D (planeX F) (planeY F) a b)
  (hz:Q∈Z₀)(hn:D∉Z₀):d=1:=by
 obtain⟨f,hf⟩:=plane_pre q.free
 have hf₀:f≠0:=fun h=>q.prime.ne_zero (by rw[←hf,h,map_zero])
 have he:RingHom.ker ((geomPoint Z₀).comp π)=planeIdeal Z₀:=
  congrArg (fun I:Ideal R=>I.comap π) (ker_geomPoint Z₀)
 have hw:=q.eq_span hf
 have hl:ProperList ([0,2,3].map (trapDirs Ω)):=by
  intro A hA
  obtain⟨i,_,rfl⟩:=List.mem_map.mp hA
  exact(trap_valid Ω).1 i
 have he':dim (planeIdeal Z₀)≤3:=by
  have ht:=(NZ.bot hf₀).cut_dim (n:=3) (by rw[dim_zero_ideal,Fintype.card_fin])
  rwa[bot_sup_eq,←hw] at ht
 have hh:=ratio_mixed (u.ratios hz hn) hl (by rw[ker_geomPoint,hd];exact le_rfl)
  (by rw[he];exact he')
 rw[List.map_map,ker_geomPoint,he,hw,trap_symbol _ hf₀ rfl _ (trap_step1 _)] at hh
 have hu:(carry π ∘ trapDirs Ω) 0=axisU:=trap_carry 0 Dp
 have hs:(carry π ∘ trapDirs Ω) 2=S:=(trap_carry 2 Dp).trans S_varied.symm
 have ht:(carry π ∘ trapDirs Ω) 3=T:=(trap_carry 3 Dp).trans T_varied.symm
 simp only[List.map_cons,List.map_nil,hu,hs,ht,top_var 1 Dp,hf] at hh
 change mixed Z₀ [axisU,S,T]=(planeY F:ℚ) at hh
 rw[axisU,q.value] at hh
 have hv:(planeY F:ℚ)≠0:=by exact_mod_cast u.vertical.ne'
 have hh':=mul_right_cancel₀ hv (hh.trans (one_mul _).symm)
 exact_mod_cast hh'
variable{P:Phase}{s:K}{G:Decoders}{Γ:Finset K}{z:Entry}
theorem Panel.invariant(c:Panel C P G s Γ)(q:PlaneLaw Z₀ F d)(hp:Z₀.IsPrime)
  (hd:dim Z₀=3)(hi:seedIdeal Z₀= ⊥)(hle:Z₀≤C)
  (u:PolarData Q N D (planeX F) (planeY F) a b)(hz:Q∈Z₀)(hn:D∉Z₀)
  (hg:degreeG Z₀=z.G)(hn':∀r,Active z r→surfaceN C*r≤z.G):
  (surfaceSheet C c.size.le Γ.card).Large P z:=by
 have ht:=q.invariant_price hp hd hi u hz hn
 have hG:=hg.symm.trans (q.exactG hd)
 rw[q.degree_one hp hd u hz hn,Nat.cast_one,one_mul] at ht
 rw[Plane.curveFee,q.degree_one hp hd u hz hn,Nat.cast_one,one_mul] at hG
 apply Sheet.Large.invariant (by exact_mod_cast q.xy) (by exact_mod_cast u.vertical)
  (jetExcess_nn hd) (by linarith only[ht]) hG _ (c.reads q.prime (hle q.mem) q.free u.vertical)
 intro r hr
 exact(mul_le_mul_of_nonneg_right (projected_N c.prime c.size c.seeds true) hr.2.1.le).trans
  (hn' _ hr)
end
/- IrisGeoAway -/
section
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Dual Iris71.Census
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable{Z₀ C:Ideal R}{F Q N D:R}{d a b:ℕ}{P:Phase}
variable{s:K}{G:Decoders}{Γ:Finset K}{z:Entry}{x:ℚ}
theorem Panel.away(c:Panel C P G s Γ)(q:PlaneLaw Z₀ F d)
  (hd:dim Z₀=3)(hg:degreeG Z₀≤z.G)(hh:z.G/2≤z.H)
  (u:PolarData Q N D (planeX F) (planeY F) a b)(hn:Q∉C)
  (hQ:∀v∈Γ,MvPolynomial.aeval (point G s v) Q=0)
  (ha:(a:ℚ)≤1000000)(hb:2*Plane.a θ*b≤4*B*z.H)
  (hc:57/10000*surfaceN C≤z.G):
  (surfaceSheet C c.size.le Γ.card).PlaneCharge P (val 101000000*(z.G/θ)) z.H:=by
 have h₁:=(q.one_le hd u.vertical).trans hg
 rcases le_total (awayDegree z.G) 3252 with hD|hD
 · obtain⟨t,h,pk,ht,hΓ⟩:=c.packet
   intro x hx h₀ h₂
   have hy:=away_low (P:=P) h₁ hx h₀
   have hz:=mul_nonneg p_pos.le B_pos.le
   have hu:=graph_aggregate c.prime c.size c.seeds c.small c.samples pk ht hΓ hx hy
    (show x≤p*B+x from le_add_of_nonneg_left hz)
   have ht':x*Γ.card≤awayRate x*(p7000*surfaceH C+surfaceJ C)+(p*B+x)*surfaceN C:=by
    apply hu
    intro J hj hdJ hl he hs hv hn' Γ' hsub hg'
    by_cases hm:Q∈J
    · have ha₀:=q.accident hd hg u c.prime c.size hn hj hdJ hl hs he hm
      have hcost:=scalar_line hj hdJ hs hv hg' pk ht (hsub.trans hΓ) hn'
       (away_accident h₁ ha (surfaceN_nn c.size.le) hc c.reverse ha₀)
      exact(away_scalar h₁ hD c.weight (lineH_nn hdJ.le) (Nat.cast_nonneg _) hx h₀ hcost).trans
       (le_add_of_nonneg_right (mul_nonneg (add_nonneg hz hx) (lineN_nn hdJ.le)))
    exact away_cost h₁ hD hh ha hb (lineH_nn hdJ.le) (lineN_nn hdJ.le) hx h₀ h₂
     (q.away hd hg u hj hdJ hs he hm hg' (fun v hv=>hQ v (hsub hv)))
   apply sheet_after c.size.le hx (mul_nonneg p_pos.le (surfaceSheet C c.size.le Γ.card).mass_nn)
   rw[p_eq] at ht'
   change _≤p*(surfaceH C+B*surfaceN C)+x*(surfaceN C+800000*surfaceJ C)
   have h₃:awayRate x≤1:=min_le_left _ _
   have h₄:awayRate x≤800000*x:=min_le_right _ _
   linarith only[ht',mul_le_mul_of_nonneg_right h₃ (mul_nonneg p_pos.le (surfaceH_nn c.size.le)),
    mul_le_mul_of_nonneg_right h₄ (surfaceJ_nn c.size.le)]
 exact(c.baseline.mono hD).charge (lt_of_lt_of_le (by norm_num) (away_one h₁))
end
/- IrisGeoPanel -/
section
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Dual
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable{Z₀ C:Ideal R}{F Q N D:R}{d h:ℕ}{P:Phase}
variable{s:K}{G:Decoders}{Γ t:Finset K}{z:Entry}{η τ:ℚ}
theorem Surface.panel(sC:Surface C)(q:Reading C (cartDegree η τ))
  (hH:surfaceJ C≤3490000)(hn:surfaceN C<p7000)
  (hg:On G s C Γ)(pk:Packet G s t h)(ht:Tuning P h)(hΓ:Γ⊆t)
  (hL:P.L≤72936)(hη:η≤E₁)(hτ:val 820000<τ):
  Panel C P G s Γ:=by
 refine⟨sC.prime,sC.size,sC.seeds,hH,hn,hg,⟨t,h,pk,ht,hΓ⟩,hL,?_⟩
 apply(q.payment sC.prime sC.size sC.seeds hH hn hg pk ht hΓ hL
  (cartesian_size hη hτ)).mono
 rw[show val 101000000=101/100 by norm_num[val,unit,Certificate.rat]]
 exact cartesian_size hη hτ
structure LinkedBudget(Z₀:Ideal R) (z:Entry):Prop where
 prime:Z₀.IsPrime
 size:dim Z₀=3
 seeds:seedIdeal Z₀= ⊥
 view:dim (planeIdeal Z₀)=3
 priceG:degreeG Z₀=z.G
 priceI:degreeI Z₀≤4*B*z.H
 priceJ:degreeJ Z₀≤4*Dual.A*z.J
 reverse:z.J≤1500
 front:z.G/2≤z.H
theorem LinkedBudget.narrow(b:LinkedBudget Z₀ z)(q:PlaneLaw Z₀ F d):
  (planeA F:ℚ)≤1000000∧2*Plane.a θ*planeB F≤4*B*z.H:=by
 have hd:(1:ℚ)≤d:=by exact_mod_cast q.pos
 have hp:0<2*θ-θ^2:=by norm_num[θ]
 constructor
 · have ht:=(q.lowerJ b.prime b.size b.view).trans b.priceJ
   have h₂:=mul_le_mul_of_nonneg_left b.reverse (show 0≤4*Dual.A by norm_num[Dual.A])
   have h₃:=mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (Nat.cast_nonneg (planeA F)) hd) hp.le
   have h₄:=(h₃.trans ht).trans h₂
   norm_num[θ,Dual.A] at h₄
   linarith only[h₄]
 rw[show 2*Plane.a θ=2*θ-θ^2 by unfold Plane.a;ring]
 exact(mul_le_mul_of_nonneg_left
  (le_mul_of_one_le_left (Nat.cast_nonneg (planeB F)) hd) hp.le).trans
  ((q.lowerI b.prime b.size b.view).trans b.priceI)
structure LinkedPanel(Z₀ C:Ideal R) (P:Phase) (G:Decoders) (s:K)
  (Γ:Finset K)(z:Entry):Prop where
 budget:LinkedBudget Z₀ z
 panel:Panel C P G s Γ
 incident:Z₀≤C
 active:val 820000<z.t
 count:∀r,Active z r→surfaceN C*r≤z.G
theorem LinkedPanel.outside(b:LinkedPanel Z₀ C P G s Γ z)(q:PlaneLaw Z₀ F d)
  (u:PolarData Q N D (planeX F) (planeY F) (planeA F) (planeB F))
  (hn:Q∉C)(hv:∀v∈Γ,MvPolynomial.aeval (point G s v) Q=0):
  (surfaceSheet C b.panel.size.le Γ.card).PlaneCharge P (val 101000000*(z.G/θ)) z.H:=by
 obtain⟨ha,hb⟩:=b.budget.narrow q
 apply b.panel.away q b.budget.size b.budget.priceG.le b.budget.front u hn hv ha hb
 rw[mul_comm]
 apply b.count
 refine⟨b.active,by norm_num,?_⟩
 have h₀:=b.active
 norm_num[val,unit,Certificate.rat] at h₀ ⊢
 linarith only[h₀]
theorem LinkedPanel.high(b:LinkedPanel Z₀ C P G s Γ z)(q:PlaneLaw Z₀ F d)
  (u:PolarData Q N D (planeX F) (planeY F) (planeA F) (planeB F))
  (hn:Q∉Z₀)(hv:∀v∈Γ,MvPolynomial.aeval (point G s v) Q=0)
  (hb:2≤planeY F∨4≤planeX F):
  (surfaceSheet C b.panel.size.le Γ.card).High P z:=by
 by_cases hm:Q∈C
 · exact b.panel.on_high q b.budget.prime b.budget.size b.budget.seeds b.incident u hn hm
    b.budget.priceG.le hb
 exact .scalar (b.outside q u hm hv)
theorem LinkedPanel.low(b:LinkedPanel Z₀ C P G s Γ z)(q:PlaneLaw Z₀ F d)
  (u:PolarData Q N D (planeX F) (planeY F) (planeA F) (planeB F))
  (hn:Q∉Z₀)(hv:∀v∈Γ,MvPolynomial.aeval (point G s v) Q=0)
  (hy:planeY F=1)(hx:planeX F≤6):
  (surfaceSheet C b.panel.size.le Γ.card).Low P z:=by
 by_cases hm:Q∈C
 · exact b.panel.on_low q b.budget.prime b.budget.size b.budget.seeds b.incident u hn hm
    b.budget.priceG.le hy hx
 exact .scalar (b.outside q u hm hv)
theorem LinkedPanel.invariant(b:LinkedPanel Z₀ C P G s Γ z)(q:PlaneLaw Z₀ F d)
  (u:PolarData Q N D (planeX F) (planeY F) (planeA F) (planeB F))
  (hz:Q∈Z₀)(hn:D∉Z₀):
  (surfaceSheet C b.panel.size.le Γ.card).Large P z:=
 b.panel.invariant q b.budget.prime b.budget.size b.budget.seeds b.incident u hz hn
  b.budget.priceG b.count
theorem LinkedPanel.value(b:LinkedPanel Z₀ C P G s Γ z)(q:PlaneLaw Z₀ F d)
  (hy:planeY F=0)(h₁:1≤z.G):
  (surfaceSheet C b.panel.size.le Γ.card).High P z:=
 b.panel.on_value q b.budget.size b.incident b.budget.priceG.le hy h₁
end
end Iris71.Geo
end
end
/- IrisGeoDerivative -/
section
/-! Rational-function derivation and the five-coordinate chain rule.
Adapted from the StaticDiff7000 four-coordinate computation. -/
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open Polynomial MvPolynomial Finset
open scoped Polynomial BigOperators TensorProduct Pointwise
abbrev Raw:=MvPolynomial (Fin 5) BaseField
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
lemma dX_mk(a:Polynomial L)(b:nonZeroDivisors (Polynomial L)):
  dX (Localization.mk a b) =
   (algebraMap (Polynomial L) fieldX a.derivative*algebraMap (Polynomial L) fieldX b.1 -
    algebraMap (Polynomial L) fieldX a*algebraMap (Polynomial L) fieldX b.1.derivative) /
   (algebraMap (Polynomial L) fieldX b.1)^2:=
 Localization.liftOn_mk _ _ a b
lemma dX_algebraMap(a:Polynomial L):
  dX (algebraMap (Polynomial L) fieldX a)=algebraMap (Polynomial L) fieldX a.derivative:=by
 have hmk:algebraMap (Polynomial L) fieldX a=Localization.mk a 1:=
  (Localization.mk_one_eq_algebraMap a).symm
 rw[hmk,dX_mk]
 simp
lemma dX_zero:dX (0:fieldX)=0:=by
 simpa using dX_algebraMap (0:Polynomial L)
lemma dX_one:dX (1:fieldX)=0:=by
 simpa using dX_algebraMap (1:Polynomial L)
lemma dX_C(c:L):dX (algebraMap (Polynomial L) fieldX (Polynomial.C c))=0:=by
 rw[dX_algebraMap,Polynomial.derivative_C,map_zero]
lemma dX_add(x y:fieldX):dX (x+y)=dX x+dX y:=by
 refine Localization.induction_on₂ x y (fun ⟨a1,b1⟩ ⟨a2,b2⟩=> ?_)
 rw[Localization.add_mk,dX_mk,dX_mk,dX_mk]
 have hb1:algebraMap (Polynomial L) fieldX b1.1≠0:=by
  exact fun h=>nonZeroDivisors.ne_zero b1.2 ((IsFractionRing.injective (Polynomial L) fieldX) (h.trans (map_zero _).symm))
 have hb2:algebraMap (Polynomial L) fieldX b2.1≠0:=by
  exact fun h=>nonZeroDivisors.ne_zero b2.2 ((IsFractionRing.injective (Polynomial L) fieldX) (h.trans (map_zero _).symm))
 simp only[Submonoid.coe_mul,Polynomial.derivative_mul,
  map_add,map_mul]
 field_simp [hb1,hb2]
 ring
lemma dX_mul(x y:fieldX):dX (x*y)=dX x*y+x*dX y:=by
 refine Localization.induction_on₂ x y (fun ⟨a1,b1⟩ ⟨a2,b2⟩=> ?_)
 rw[Localization.mk_mul,dX_mk,dX_mk,dX_mk]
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
lemma dX_neg(x:fieldX):dX (-x)= -dX x:=by
 have h:=dX_add x (-x)
 rw[add_neg_cancel,dX_zero] at h
 exact eq_neg_of_add_eq_zero_right h.symm
lemma dX_sub(x y:fieldX):dX (x-y)=dX x-dX y:=by
 rw[sub_eq_add_neg,dX_add,dX_neg, ←sub_eq_add_neg]
lemma dX_pow(x:fieldX)(n:ℕ):dX (x^n)=(n:fieldX)*x^(n-1)*dX x:=by
 induction n with
 | zero=>simp[dX_one]
 | succ n ih=>
  rw[pow_succ,dX_mul,ih]
  cases n with
  | zero=>simp
  | succ m=>
   simp only[Nat.add_sub_cancel,Nat.cast_succ]
   rw[pow_succ x m]
   ring
end
open K1_14 (L liftPoly)
def pderivX(f:Raw):Raw:=
 ∑m∈f.support,MvPolynomial.monomial m (dX (f.coeff m))
lemma coeff_pderivX(f:Raw)(m:Fin 5 →₀ ℕ):
  (pderivX f).coeff m=dX (f.coeff m):=by
 classical
 unfold pderivX
 rw[MvPolynomial.coeff_sum]
 simp_rw [MvPolynomial.coeff_monomial]
 by_cases hm:m∈f.support
 · rw[Finset.sum_eq_single m]
   · simp
   · intro b _ hbm;simp[hbm]
   · intro h;exact(h hm).elim
 · rw[Finset.sum_eq_zero]
   · rw[MvPolynomial.notMem_support_iff.mp hm,dX_zero]
   · intro b hb;simp[show b≠m from fun h=>hm (h ▸ hb)]
lemma support_pderivX_subset(f:Raw):(pderivX f).support⊆f.support:=by
 intro m hm
 rw[MvPolynomial.mem_support_iff,coeff_pderivX] at hm
 rw[MvPolynomial.mem_support_iff]
 intro h0;exact hm (by rw[h0,dX_zero])
lemma pderivX_zero:pderivX 0=0:=by ext m;simp[coeff_pderivX,dX_zero]
lemma pderivX_C(c:BaseField):pderivX (MvPolynomial.C c)=MvPolynomial.C (dX c):=by
 ext m;rw[coeff_pderivX,MvPolynomial.coeff_C,MvPolynomial.coeff_C]
 split_ifs<;>simp[dX_zero]
lemma pderivX_X(i:Fin 5):pderivX (MvPolynomial.X i)=0:=by
 ext m;rw[coeff_pderivX,MvPolynomial.coeff_X,AddMonoidAlgebra.coeff_zero]
 split_ifs<;>simp[dX_one,dX_zero]
lemma pderivX_add(f g:Raw):pderivX (f+g)=pderivX f+pderivX g:=by
 ext m;simp[coeff_pderivX,dX_add]
lemma pderivX_neg(f:Raw):pderivX (-f)= -pderivX f:=by
 ext m;simp[coeff_pderivX,dX_neg]
lemma pderivX_sub(f g:Raw):pderivX (f-g)=pderivX f-pderivX g:=by
 ext m;simp[coeff_pderivX,dX_sub]
lemma pderivX_mul(f g:Raw):pderivX (f*g)=pderivX f*g+f*pderivX g:=by
 ext m
 rw[coeff_pderivX]
 change dX ((f*g).coeff m)=(pderivX f*g).coeff m+(f*pderivX g).coeff m
 rw[MvPolynomial.coeff_mul,MvPolynomial.coeff_mul,MvPolynomial.coeff_mul]
 have hdSum:∀(s:Finset ((Fin 5 →₀ ℕ)×(Fin 5 →₀ ℕ))) (h:(Fin 5 →₀ ℕ)×(Fin 5 →₀ ℕ)→BaseField),
   dX (∑x∈s,h x)= ∑x∈s,dX (h x):=by
  intro s h
  induction s using Finset.induction_on with
  | empty=>simp[dX_zero]
  | insert a s ha ih=>rw[Finset.sum_insert ha,dX_add,ih,Finset.sum_insert ha]
 rw[hdSum, ←Finset.sum_add_distrib]
 refine Finset.sum_congr rfl fun x _=> ?_
 rw[dX_mul,coeff_pderivX,coeff_pderivX]
lemma dX_eval(x:Fin 5→BaseField)(f:Raw):
  dX (MvPolynomial.eval x f) =
   MvPolynomial.eval x (pderivX f) +
    ∑i:Fin 5,MvPolynomial.eval x (MvPolynomial.pderiv i f)*dX (x i):=by
 induction f using MvPolynomial.induction_on with
 | C c=>simp[pderivX_C]
 | add p q hp hq=>
  rw[map_add,dX_add,hp,hq,pderivX_add,map_add]
  simp only[map_add,add_mul,Finset.sum_add_distrib]
  ring
 | mul_X p i hp=>
  rw[map_mul,MvPolynomial.eval_X,dX_mul,hp,pderivX_mul,pderivX_X,mul_zero,add_zero,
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
lemma two_mul_hasse2(g:Polynomial L):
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
end Iris71.Geo.Flow
end
end
noncomputable section
namespace Iris71.Geo.Flow
set_option backward.isDefEq.respectTransparency false
section
open MvPolynomial
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
/- IrisGeoRaw -/
section
def includeRaw:Raw →+* R:=MvPolynomial.map (algebraMap BaseField Ω)
theorem raw_injective:Function.Injective includeRaw:=
 map_injective _ (algebraMap BaseField Ω).injective
theorem raw_support(H:Raw):(includeRaw H).support=H.support:=
 support_map_of_injective H (algebraMap BaseField Ω).injective
theorem raw_eval(H:Raw)(g:Decoders)(s z:K):
  aeval (point g s z) (includeRaw H) =
   algebraMap BaseField Ω (eval (physicalPoint g s z) H):=by
 rw[aeval_eq_eval,includeRaw,eval_map,eval₂_comp];rfl
def extract(l:Ω →ₗ[BaseField] BaseField)(F:R):Raw:=
 ∑m∈F.support,monomial m (l (F.coeff m))
theorem extract_support(l:Ω →ₗ[BaseField] BaseField)(F:R)(m:Fin 5 →₀ ℕ):
  (extract l F).coeff m=l (F.coeff m):=by
 classical
 rw[extract,coeff_sum,Finset.sum_eq_single m,coeff_monomial,ite_eq_left rfl]
 · intro n _ h
   simp[coeff_monomial,h]
 · intro h
   simp[notMem_support_iff.mp h]
theorem extract_eval(l:Ω →ₗ[BaseField] BaseField)(F:R)(G:Decoders)(s z:K):
  eval (physicalPoint G s z) (extract l F)=l (aeval (point G s z) F):=by
 rw[extract,map_sum,aeval_eq_eval,eval_eq,map_sum]
 apply Finset.sum_congr rfl
 intro m hm
 have hh:=map_smul l
  (∏i∈m.support,physicalPoint G s z i^m i) (F.coeff m)
 rw[Algebra.smul_def,smul_eq_mul,map_prod] at hh
 simp only[map_pow] at hh
 rw[eval_monomial,mul_comm (F.coeff m),mul_comm (l (F.coeff m))]
 exact hh.symm
structure Lift(F:R) (H:Raw):Prop where
 source:∃l,H=extract l F
 live:H≠0
 small:(includeRaw H).support⊆F.support
 zeros:∀(G:Decoders) (s z:K),aeval (point G s z) F=0 →
  eval (physicalPoint G s z) H=0
variable{F Q:R}{H:Raw}
theorem choose_lift(h:F≠0):∃H:Raw,Lift F H:=by
 obtain⟨m,hm⟩:=support_nonempty.mpr h
 obtain⟨l,hl⟩:=Module.Projective.exists_dual_ne_zero BaseField (mem_support_iff.mp hm)
 refine⟨extract l F,⟨l,rfl⟩,?_,?_,?_⟩
 · intro hz
   exact hl (by rw[←extract_support,hz];rfl)
 · rw[raw_support]
   intro n hn
   rw[mem_support_iff,extract_support] at hn
   exact mem_support_iff.mpr fun h=>hn (by rw[h,map_zero])
 · intro G s z hz
   rw[extract_eval,hz,map_zero]
theorem Lift.ne(h:Lift F H):includeRaw H≠0:=
 fun he=>h.live (raw_injective (he.trans (map_zero _).symm))
theorem Lift.proportional(h:Lift F H)(hd:F∣includeRaw H):
  ∃a:Ω,a≠0∧includeRaw H=C a*F:=by
 obtain⟨k,hk⟩:=hd
 have hn:=h.ne
 rw[hk] at hn
 have ht:(includeRaw H).totalDegree≤F.totalDegree:=Finset.sup_mono h.small
 rw[hk,totalDegree_mul_of_isDomain (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at ht
 have hc:=totalDegree_eq_zero_iff_eq_C.mp (show k.totalDegree=0 by omega)
 refine⟨k.coeff 0,?_,hk.trans (by rw[mul_comm];exact congrArg (· * F) hc)⟩
 intro hz
 exact right_ne_zero_of_mul hn (hc.trans (by rw[hz,map_zero]))
end
/- IrisGeoOperator -/
section
open K1_14 (L liftPoly)
def slope(H:Raw):Raw:=2*pderiv 1 H
def drift(H:Raw):Raw:=pderivX H+MvPolynomial.X 1*pderiv 0 H
def move(H:Raw):Raw:=drift H+MvPolynomial.X 2*slope H
theorem move_mul(H K:Raw):move (H*K)=move H*K+H*move K:=by
 simp only[move,drift,slope,pderivX_mul,Derivation.leibniz,smul_eq_mul]
 ring
def coords(g:Polynomial L)(c:L)(n:ℕ):Fin 5→BaseField:=
 let ι:=algebraMap (Polynomial L) BaseField
 let y:=ι (Polynomial.C c)
 ![ι g,ι g.derivative,ι (Polynomial.hasseDeriv 2 g),y,y^n]
variable{g:Polynomial L}{c:L}{n:ℕ}
theorem phys0:dX (coords g c n 0)=coords g c n 1:=
 dX_algebraMap g
theorem phys1:dX (coords g c n 1)=2*coords g c n 2:=by
 let ι:=algebraMap (Polynomial L) BaseField
 change dX (ι g.derivative)=2*ι (Polynomial.hasseDeriv 2 g)
 rw[dX_algebraMap,←two_mul_hasse2,map_mul,map_ofNat]
theorem phys3:dX (coords g c n 3)=0:=dX_C c
theorem phys4:dX (coords g c n 4)=0:=by
 change dX (coords g c n 3^n)=0
 rw[dX_pow,phys3,mul_zero]
theorem coords_eval(H:Raw)(hw:degreeOf 2 H=0):
  eval (coords g c n) (move H)=dX (eval (coords g c n) H):=by
 have hw':pderiv 2 H=0:=pderiv_eq_zero_of_notMem_vars
  (fun h=>mem_vars_iff_degreeOf_ne_zero.mp h hw)
 rw[dX_eval,Fin.sum_univ_succ,Fin.sum_univ_four]
 change _=_+(eval (coords g c n) (pderiv 0 H)* dX (coords g c n 0)+
  (eval (coords g c n) (pderiv 1 H)* dX (coords g c n 1) +
   eval (coords g c n) (pderiv 2 H)* dX (coords g c n 2) +
   eval (coords g c n) (pderiv 3 H)* dX (coords g c n 3) +
   eval (coords g c n) (pderiv 4 H)* dX (coords g c n 4)))
 rw[phys0,phys1,phys3,phys4,hw']
 simp only[move,slope,drift,map_add,map_mul,map_ofNat,eval_X,map_zero]
 ring
theorem move_eval(G:Decoders)(s z:K)(H:Raw)(hw:degreeOf 2 H=0):
  eval (physicalPoint G s z) (move H)=dX (eval (physicalPoint G s z) H):=
 coords_eval (g:=liftPoly (G z)) (c:=algebraMap K L (z-s)) (n:=p7000) H hw
end
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
/- IrisGeoMoveBox -/
section
open MvPolynomial Atlas71 Atlas71.Multi Submodule
variable{F:R}{H:Raw}{x y a b:ℕ}{m:Fin 5 →₀ ℕ}
def Fits(H:Raw)(x y a b:ℕ):Prop:=
 ∀m∈H.support,m 0+m 1≤x∧m 1≤y∧m 2=0∧m 3≤a∧m 4≤b
theorem Lift.fits(h:Lift F H)(hw:degreeOf 2 F=0):
  Fits H (planeX F) (planeY F) (planeA F) (planeB F):=by
 intro m hm
 have hf:=h.small ((raw_support H).symm ▸ hm)
 have hx:m 0+m 1+m 2≤planeX F:=Finset.le_sup (f:=jetF slots) hf
 exact⟨(Nat.le_add_right _ _).trans hx,degreeOf_le_iff.mp le_rfl m hf,
  Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp hw.le m hf),
  degreeOf_le_iff.mp le_rfl m hf,degreeOf_le_iff.mp le_rfl m hf⟩
theorem Fits.free(h:Fits H x y a b):degreeOf 2 H=0:=
 Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr fun m hm=>(h m hm).2.2.1.le)
theorem Fits.occurs(h:Fits H x y a b):includeRaw H∈slab x y a b:=by
 have hx:restrictSupport Ω (H.support:Set (Fin 5 →₀ ℕ))≤ slab x y a b:=by
  rw[restrictSupport_eq_span]
  apply span_le.mpr
  rintro _ ⟨m,hm,rfl⟩
  obtain⟨h₁,h₂,h₃,h₄,h₅⟩:=h m hm
  exact slab_term m h₁ h₂ h₃ h₄ h₅
 apply hx
 rw[mem_restrictSupport_iff,raw_support]
theorem Fits.widen(h:Fits H x y a b):Fits H x (min x (y+1)) a b:=by
 intro m hm
 obtain⟨h₁,h₂,h₃⟩:=h m hm
 exact⟨h₁,by omega,h₃⟩
theorem Fits.vertical(h:Fits H x y a b):Fits (pderiv 1 H) (x-1) (y-1) a b:=by
 intro m hm
 have hu:=h _ (support_partial hm)
 simp only[Finsupp.add_apply,Finsupp.single_eq_same,Finsupp.single_eq_of_ne (by decide:(0:Fin 5)≠1),
  Finsupp.single_eq_of_ne (by decide:(2:Fin 5)≠1),
  Finsupp.single_eq_of_ne (by decide:(3:Fin 5)≠1),
  Finsupp.single_eq_of_ne (by decide:(4:Fin 5)≠1),add_zero] at hu
 omega
theorem Fits.shift(h:Fits H x y a b):Fits (MvPolynomial.X 1*pderiv 0 H) x (y+1) a b:=by
 intro m hm
 rw[support_X_mul] at hm
 obtain⟨n,hn,rfl⟩:=Finset.mem_map.mp hm
 have hu:=h _ (support_partial hn)
 change (Finsupp.single (1:Fin 5) (1:ℕ)+n) 0+(Finsupp.single (1:Fin 5) (1:ℕ)+n) 1≤x ∧
  (Finsupp.single (1:Fin 5) (1:ℕ)+n) 1≤y+1∧(Finsupp.single (1:Fin 5) (1:ℕ)+n) 2=0 ∧
  (Finsupp.single (1:Fin 5) (1:ℕ)+n) 3≤a∧(Finsupp.single (1:Fin 5) (1:ℕ)+n) 4≤b
 simp at hu ⊢
 omega
theorem Fits.drift(h:Fits H x y a b):Fits (Flow.drift H) x (min x (y+1)) a b:=by
 intro m hm
 rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hh|hh
 · exact h.widen m (support_pderivX_subset H hh)
 obtain⟨h₁,h₂,h₃⟩:=h.shift _ hh
 exact⟨h₁,by omega,h₃⟩
theorem Fits.slope(h:Fits H x y a b):
  includeRaw (Flow.slope H)∈slab (x-1) (y-1) a b:=by
 rw[Flow.slope,map_mul,map_ofNat,two_mul]
 exact add_mem h.vertical.occurs h.vertical.occurs
theorem Fits.polar(h:Fits H x y a b)(hxy:y≤x)(hy:0<y):
  PolarData (includeRaw (move H)) (includeRaw (Flow.drift H))
   (includeRaw (Flow.slope H)) x y a b:=by
 refine⟨hxy,hy,?_,h.drift.occurs,h.slope⟩
 rw[move,map_add,map_mul,show includeRaw (MvPolynomial.X 2)=MvPolynomial.X 2 from map_X ..]
theorem Fits.direct(h:Fits H x y a b)(hxy:y≤x)(hy:0<y):
  PolarData (includeRaw H) (includeRaw H) 0 x y a b:=
 ⟨hxy,hy,by rw[mul_zero,add_zero],h.widen.occurs,zero_mem _⟩
end
/- IrisGeoProbe -/
section
open MvPolynomial Atlas71.Multi
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable{Z₀:Ideal R}{F Q N D:R}{H:Raw}{d:ℕ}
theorem nat_ne{n:ℕ}(hn:0<n)(hp:n<p7000):(n:Ω)≠0:=by
 let:CharP Ω K1.p:=charP_of_injective_ringHom label.injective K1.p
 rw[Ne,CharP.cast_eq_zero_iff Ω K1.p]
 exact fun h=>hp.not_ge (Nat.le_of_dvd hn h)
theorem raw_var(i:Fin 5)(H:Raw):degreeOf i (includeRaw H)=degreeOf i H:=by
 rw[degreeOf_eq_sup,degreeOf_eq_sup,raw_support]
theorem Lift.regular(l:Lift F H)(hy:0<planeY F)(hp:planeY F<p7000)
  (hw:degreeOf 2 F=0)(hd:F∣includeRaw H):
  degreeOf 2 (includeRaw (slope H))=0∧ ¬ F∣includeRaw (slope H):=by
 obtain⟨a,ha,he⟩:=l.proportional hd
 have h₁:degreeOf 1 (includeRaw H)=planeY F:=by
  rw[he,degreeOf_mul_eq (by simpa using ha) (ne_zero_of_dvd_ne_zero l.ne hd),
   degreeOf_C,zero_add];rfl
 have h₀:pderiv 1 (includeRaw H)≠0:=
  pderiv_ne_zero_of_natCast_ne_zero _ _ (by rw[h₁];exact nat_ne hy hp)
 have h₂:(2:R)≠0:=by
  have hn:(2:Ω)≠0:=by simpa using nat_ne (n:=2) Dp Dp
  rw[show(2:R)=C (2:Ω) by rw[map_ofNat]]
  exact fun h=>hn (C_injective _ _ (h.trans (map_zero _).symm))
 have hs:includeRaw (slope H)=2*pderiv 1 (includeRaw H):=by
  rw[slope,map_mul,map_ofNat,includeRaw,pderiv_map]
 have hx (i:Fin 5):degreeOf i (includeRaw (slope H))=degreeOf i (pderiv 1 (includeRaw H)):=by
  rw[hs,degreeOf_mul_eq h₂ h₀,show(2:R)=C (2:Ω) by rw[map_ofNat],degreeOf_C,zero_add]
 constructor
 · rw[hx]
   apply Nat.eq_zero_of_le_zero
   apply(deriv_degree 2 1 _).trans
   rw[raw_var,(l.fits hw).free]
 intro h
 have hr:=var_dvd 1 h (by rw[hs];exact mul_ne_zero h₂ h₀)
 rw[hx] at hr
 have ht:=hr.trans (degreeOf_pderiv_le_sub_one _ _)
 rw[h₁] at ht
 exact(Nat.sub_lt hy (by decide:0<1)).not_ge ht
structure Probe(Z₀:Ideal R) (F Q N D:R):Prop where
 polar:PolarData Q N D (planeX F) (planeY F) (planeA F) (planeB F)
 regular:Q∈Z₀→D∉Z₀
 rule:∃H:Raw,Lift F H∧(Q=includeRaw H∨Q=includeRaw (move H))
theorem Probe.eval(a:Probe Z₀ F Q N D)(hw:degreeOf 2 F=0)(G:Decoders)(s z:K)
  (hf:aeval (point G s z) F=0):aeval (point G s z) Q=0:=by
 obtain⟨H,l,rfl|rfl⟩:=a.rule
 · rw[raw_eval,l.zeros G s z hf,map_zero]
 rw[raw_eval,move_eval _ _ _ _ (l.fits hw).free,l.zeros G s z hf,dX_zero,map_zero]
theorem probe(q:PlaneLaw Z₀ F d)(hy:0<planeY F)(hp:planeY F<p7000):
  ∃Q N D,Probe Z₀ F Q N D:=by
 obtain⟨H,l⟩:=choose_lift q.prime.ne_zero
 have hb:=l.fits q.free
 by_cases hd:F∣includeRaw H
 · obtain⟨hw,hn⟩:=l.regular hy hp q.free hd
   exact⟨_,_,_,hb.polar q.xy hy,fun _ hm=>hn ((q.test _ hw).mp hm),H,l,.inr rfl⟩
 · have hw:=(raw_var 2 H).trans hb.free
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
theorem put_X(i:Fin 5):put A n (v i)=if i=4 then v 3^n else v i:=
 aeval_X _ i
theorem put_C(c:A):put A n (C c)=C c:=aeval_C _ _
theorem put_mem(h:v 3^n-v 4∈J₀)(F:R):put Ω n F∈J₀↔F∈J₀:=by
 let π:R →ₐ[Ω] R ⧸ J₀:=Ideal.Quotient.mkₐ Ω J₀
 have h₀:π (v 3^n)=π (v 4):=Ideal.Quotient.eq.mpr h
 have he:π.comp (put Ω n)=π:=by
  ext i
  rw[AlgHom.comp_apply,put_X]
  split
  · subst i;exact h₀
  exact rfl
 rw[←Ideal.Quotient.eq_zero_iff_mem,←Ideal.Quotient.eq_zero_iff_mem]
 exact iff_of_eq (congrArg (· = 0) (DFunLike.congr_fun he F))
theorem raw_put(n:ℕ)(H:Raw):
  includeRaw (put BaseField n H)=put Ω n (includeRaw H):=by
 induction H using MvPolynomial.induction_on with
 | C c=>rw[put_C,includeRaw,map_C,put_C]
 | add f g hf hg=>rw[map_add,map_add,hf,hg,map_add,map_add]
 | mul_X f i hf=>
  rw[map_mul,map_mul,hf,map_mul,map_mul,put_X,includeRaw,map_X,put_X]
  split<;>simp only[map_pow,map_X]
theorem extract_add(l:Ω →ₗ[BaseField] BaseField)(F G:R):
  extract l (F+G)=extract l F+extract l G:=by
 ext m
 simp[extract_support]
theorem extract_mul(l:Ω →ₗ[BaseField] BaseField)(F:R)(H:Raw):
  extract l (F*includeRaw H)=extract l F*H:=by
 ext m
 rw[extract_support,coeff_mul,coeff_mul,map_sum]
 apply Finset.sum_congr rfl
 intro z _
 rw[includeRaw,coeff_map,extract_support,mul_comm,mul_comm _ (H.coeff z.2),←Algebra.smul_def,
  map_smul,smul_eq_mul]
theorem extract_C(l:Ω →ₗ[BaseField] BaseField)(c:Ω):
  extract l (C c)=C (l c):=by
 ext m
 rw[extract_support,coeff_C,coeff_C]
 split<;>simp
theorem extract_put(l:Ω →ₗ[BaseField] BaseField)(n:ℕ)(F:R):
  extract l (put Ω n F)=put BaseField n (extract l F):=by
 induction F using MvPolynomial.induction_on with
 | C c=>rw[put_C,extract_C,put_C]
 | add f g hf hg=>rw[map_add,extract_add,hf,hg,extract_add,map_add]
 | mul_X f i hf=>
  rw[show(v i:R)=includeRaw (v i) from (map_X ..).symm,
   map_mul,←raw_put,extract_mul,hf,extract_mul,map_mul]
theorem Lift.inherit(h:Lift F H)(n:ℕ)(J:Raw)
  (hd:includeRaw J∣put Ω n F):J∣put BaseField n H:=by
 obtain⟨l,rfl⟩:=h.source
 obtain⟨q,hq⟩:=hd
 rw[←extract_put,hq,mul_comm,extract_mul]
 exact dvd_mul_left ..
end
end
end Iris71.Geo.Flow
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisGeoSuccession -/
section
set_option maxHeartbeats 1250000
section
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open MvPolynomial
local notation "v" => MvPolynomial.X
variable{J Z₀:Ideal R}{F F' Q N D:R}{H:Raw}{n:ℕ}
theorem move_add(H K:Raw):move (H+K)=move H+move K:=by
 simp only[move,drift,slope,pderivX_add,map_add]
 ring
theorem move_C(c:BaseField):move (C c)=C (dX c):=by
 simp[move,slope,drift,pderivX_C]
theorem move_X(i:Fin 5):move (v i) =
  if i=0 then v 1 else if i=1 then 2*v 2 else 0:=by
 fin_cases i<;>simp[move,slope,drift,pderivX_X,pderiv_X];ring
theorem move_power(n:ℕ):move (v 3^n)=0:=by
 induction n with
 | zero=>rw[pow_zero,←map_one C,move_C,dX_one,map_zero]
 | succ n ih=>rw[pow_succ,move_mul,ih,move_X];norm_num
theorem move_put(n:ℕ)(H:Raw):
  put BaseField n (move H)=move (put BaseField n H):=by
 induction H using MvPolynomial.induction_on with
 | C c=>rw[move_C,put_C,put_C,move_C]
 | add f g hf hg=>rw[move_add,map_add,hf,hg,map_add,move_add]
 | mul_X f i hf=>
  rw[move_mul,map_add,map_mul,map_mul,hf,map_mul,move_mul]
  have hv:put BaseField n (move (v i))=move (put BaseField n (v i)):=by
   fin_cases i<;>simp[put_X,move_X,move_power,map_ofNat]
  rw[hv]
theorem Lift.carries(l:Lift F' H)(hd:F'∣includeRaw H)(hf:F'∣put Ω n F):
  includeRaw H∣put Ω n F:=by
 obtain⟨a,ha,he⟩:=l.proportional hd
 obtain⟨k,hk⟩:=hf
 refine⟨C a⁻¹*k,?_⟩
 rw[hk,he,mul_mul_mul_comm,←map_mul,mul_inv_cancel₀ ha,map_one,one_mul]
theorem Lift.passes(l:Lift F' H)(a:Probe Z₀ F Q N D)
  (hp:v 3^n-v 4∈J)(hf:F'∣put Ω n F)(hd:F'∣includeRaw H)
  (hh:includeRaw H∈J)(hq:Q∉J):includeRaw (move H)∉J:=by
 intro hv
 obtain⟨W,t,hW⟩:=a.rule
 obtain⟨k,hk⟩:=t.inherit n H (l.carries hd hf)
 apply hq
 rw[←put_mem hp]
 rcases hW with rfl|rfl
 · rw[←raw_put,hk,map_mul]
   exact J.mul_mem_right _ hh
 rw[←raw_put,move_put,hk,move_mul,map_add,map_mul,map_mul]
 exact J.add_mem (J.mul_mem_right _ hv) (J.mul_mem_right _ hh)
end Iris71.Geo.Flow
end
end
/- IrisGeoFoldSupport -/
section
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open MvPolynomial Atlas71 Atlas71.Multi Submodule
local notation "v" => MvPolynomial.X
local notation "Mon" => Fin 5 →₀ ℕ
variable{F J:R}{n:ℕ}
theorem put_ne(hf:F≠0)(ha:planeA F<n):put Ω n F≠0:=by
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
 have hm:F∈I:=(put_mem hq F).mp (by rw[h];exact I.zero_mem)
 have hd:=var_dvd 3 (Ideal.mem_span_singleton.mp hm) hf
 exact ha.not_ge (he ▸ hd)
def relocate(n:ℕ)(m:Mon):Mon:=
 Finsupp.single 0 (m 0)+Finsupp.single 1 (m 1)+Finsupp.single 2 (m 2) +
 Finsupp.single 3 (m 3+n*m 4)
theorem put_term(n:ℕ)(m:Mon):
  put Ω n (monomial m 1)=monomial (relocate n m) 1:=by
 rw[five_term,five_term]
 simp only[map_mul,map_pow,put_X]
 simp[relocate,pow_add,pow_mul]
theorem put_support(n:ℕ)(F:R){m:Mon}(hm:m∈(put Ω n F).support):
  ∃a∈F.support,relocate n a=m:=by
 let T:=restrictSupport Ω (relocate n '' (F.support:Set Mon))
 have he:restrictSupport Ω (F.support:Set Mon)≤T.comap (put Ω n).toLinearMap:=by
  rw[restrictSupport_eq_span]
  apply span_le.mpr
  rintro _ ⟨a,ha,rfl⟩
  change put Ω n (monomial a 1)∈T
  rw[put_term]
  apply(mem_restrictSupport_iff Ω).mpr
  intro b hb
  exact⟨a,ha,by simpa using hb⟩
 have hx:put Ω n F∈T:=he ((mem_restrictSupport_iff Ω).mpr (fun _ hx=>hx))
 exact(mem_restrictSupport_iff Ω).mp hx hm
theorem put_free(F:R)(n:ℕ):degreeOf 4 (put Ω n F)=0:=by
 apply Nat.eq_zero_of_le_zero
 apply degreeOf_le_iff.mpr
 intro m hm
 obtain⟨a,_,rfl⟩:=put_support _ _ hm
 simp[relocate]
theorem put_degree{i:Fin 5}(hi:i<3)(F:R)(n:ℕ):
  degreeOf i (put Ω n F)≤degreeOf i F:=by
 apply degreeOf_le_iff.mpr
 intro m hm
 obtain⟨a,ha,rfl⟩:=put_support _ _ hm
 have he:relocate n a i=a i:=by fin_cases i<;>simp_all[relocate]
 rw[he]
 exact degreeOf_le_iff.mp le_rfl _ ha
theorem put_width(F:R)(n:ℕ):planeX (put Ω n F)≤planeX F:=by
 apply Finset.sup_le
 intro m hm
 obtain⟨a,ha,rfl⟩:=put_support _ _ hm
 have he:jetF slots (relocate n a)=jetF slots a:=by
  change relocate n a 0+relocate n a 1+relocate n a 2=a 0+a 1+a 2
  simp[relocate]
 rw[he]
 exact Finset.le_sup (f:=jetF slots) ha
theorem width_dvd(hh:F∣J)(hj:J≠0):planeX F≤planeX J:=by
 obtain⟨q,rfl⟩:=hh
 rw[planeX,planeX,wt,wt,sup_weight_mul_field _ (jetF_add slots)
  (left_ne_zero_of_mul hj) (right_ne_zero_of_mul hj)]
 exact Nat.le_add_right _ _
end Iris71.Geo.Flow
end
end
section
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open MvPolynomial Atlas71 Atlas71.Multi Koala73.Geometry
/- IrisGeoBranch -/
section
local notation "v" => MvPolynomial.X
variable{J Z₀:Ideal R}{F Q F':R}{n d:ℕ}
def branchVar:Fin 3→Fin 5:= ![0,1,3]
def pairVar:Fin 2→Fin 5:= ![0,1]
local notation "π" => (rename branchVar : MvPolynomial (Fin 3) Ω →ₐ[Ω] R)
local notation "ι" => (rename pairVar : MvPolynomial (Fin 2) Ω →ₐ[Ω] R)
structure Branch(J:Ideal R) (Q:R):Prop where
 prime:Prime Q
 free:degreeOf 2 Q=0
 omitted:degreeOf 4 Q=0
 test:∀P:R,degreeOf 2 P=0→degreeOf 4 P=0→(P∈J↔Q∣P)
theorem Branch.mem(b:Branch J Q):Q∈J:=(b.test Q b.free b.omitted).mpr dvd_rfl
theorem Branch.xy(b:Branch J Q):planeY Q≤planeX Q:=by
 rw[←local_vertical b.free,←local_total b.free]
 exact Plane.vertical_le_total _
theorem branch_injective:Function.Injective branchVar:=by
 intro i j
 fin_cases i<;>fin_cases j<;>decide
theorem branch_pre(hw:degreeOf 2 Q=0)(ht:degreeOf 4 Q=0):∃f,π f=Q:=by
 apply exists_rename_eq_of_vars_subset_range _ _ branch_injective
 intro i hi
 have hn:=mem_vars_iff_degreeOf_ne_zero.mp hi
 fin_cases i
 · exact⟨0,rfl⟩
 · exact⟨1,rfl⟩
 · exact(hn hw).elim
 · exact⟨2,rfl⟩
 · exact(hn ht).elim
theorem branch_dim(hp:J.IsPrime)(hd:dim J=2)(hi:J.comap ι= ⊥):
  dim (J.comap π)=2:=by
 let τ:MvPolynomial (Fin 2) Ω →ₐ[Ω] MvPolynomial (Fin 3) Ω:=rename Fin.castSucc
 have he:(π).comp τ=ι:=by
  ext i
  rw[AlgHom.comp_apply,show τ (v i)=v (Fin.castSucc i) from rename_X ..,rename_X,rename_X]
  fin_cases i<;>rfl
 have hl:=dim_pullback τ (hp.comap π)
 have hi':(J.comap π).comap τ= ⊥ := by
  change J.comap ((π).comp τ)= ⊥
  exact(congrArg (fun q:MvPolynomial (Fin 2) Ω →ₐ[Ω] R=>J.comap q) he).trans hi
 rw[hi',dim_zero_ideal,Fintype.card_fin] at hl
 exact((dim_pullback π hp).trans hd.le).antisymm hl
theorem branch(hp:J.IsPrime)(hd:dim J=2)(hi:J.comap ι= ⊥):
  ∃Q,Branch J Q:=by
 obtain⟨q,hq,he⟩:=prime_view hp branch_injective
  (show dim (J.comap π)+1=Fintype.card (Fin 3) by rw[branch_dim hp hd hi,Fintype.card_fin])
 have hh (i:Fin 5) (hn:∀j,branchVar j≠i):degreeOf i (π q)=0:=by
  by_contra hu
  obtain⟨j,_,hv⟩:=mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.mpr hu)
  exact hn j hv
 refine⟨π q,hq,hh 2 (by intro j;fin_cases j<;>decide),
  hh 4 (by intro j;fin_cases j<;>decide),?_⟩
 intro P hw ht
 obtain⟨f,rfl⟩:=branch_pre hw ht
 change f∈J.comap π↔_
 rw[he,←pull_span branch_injective q,Ideal.mem_comap,Ideal.mem_span_singleton]
theorem Branch.specializes(b:Branch J Q)(h:v 3^n-v 4∈J)
  (hf:F∈J)(hw:degreeOf 2 F=0):Q∣put Ω n F:=
 (b.test _ (Nat.eq_zero_of_le_zero ((put_degree (by decide:(2:Fin 5)<3) F n).trans hw.le))
  (put_free _ _)).mp ((put_mem h F).mpr hf)
theorem Branch.widths(b:Branch J Q)(h:v 3^n-v 4∈J)(q:PlaneLaw Z₀ F d)
  (hl:Z₀≤J)(ha:planeA F<n):planeX Q≤planeX F∧planeY Q≤planeY F:=by
 have hh:=b.specializes h (hl q.mem) q.free
 have hn:=put_ne q.prime.ne_zero ha
 exact⟨(width_dvd hh hn).trans (put_width ..),
  (var_dvd 1 hh hn).trans (put_degree (by decide) _ _)⟩
end
/- IrisGeoSuccessor -/
section
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
local notation "v" => MvPolynomial.X
variable{J Z₀:Ideal R}{F Q N D F':R}{n d:ℕ}
theorem Branch.successor(b:Branch J F')(h:v 3^n-v 4∈J)
  (q:PlaneLaw Z₀ F d)(hl:Z₀≤J)(a:Probe Z₀ F Q N D)
  (hq:Q∉J)(hy:0<planeY F'):
  ∃Q' N' D',Q'∉J ∧
   PolarData Q' N' D' (planeX F') (planeY F') (planeA F') 0 ∧
   ∀(G:Decoders) (s z:K),aeval (point G s z) F'=0→aeval (point G s z) Q'=0:=by
 obtain⟨H,l⟩:=choose_lift b.prime.ne_zero
 have hb:Fits H (planeX F') (planeY F') (planeA F') 0:=by
  have hh:=l.fits b.free
  rw[planeB,b.omitted] at hh
  exact hh
 by_cases hh:includeRaw H∈J
 · have he:degreeOf 4 H=0:=
    Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr (fun _ hm=>(hb _ hm).2.2.2.2))
   have hd:=(b.test _ ((raw_var 2 H).trans hb.free) ((raw_var 4 H).trans he)).mp hh
   exact⟨_,_,_,l.passes a h (b.specializes h (hl q.mem) q.free) hd hh hq,
    hb.polar b.xy hy,fun G s z hf=>by rw[raw_eval,move_eval _ _ _ _ hb.free,
     l.zeros G s z hf,dX_zero,map_zero]⟩
 exact⟨_,_,_,hh,hb.direct b.xy hy,fun G s z hf=>by rw[raw_eval,l.zeros G s z hf,map_zero]⟩
end
/- IrisGeoOneSeed -/
section
open Plane (takeUV insertUV Triple)
local notation "v" => MvPolynomial.X
local notation "Biv" => Polynomial (Polynomial (Generic 1))
local notation "Quad" => MvPolynomial (Fin 4) (Generic 1)
local notation "toFour" => (rename Fin.castSucc : Triple (Generic 1) →ₐ[Generic 1] Quad)
variable{J:Ideal R}{F:R}{A:Triple (Generic 1)}
theorem putS_degree(i:Fin 4)(F:R):
  degreeOf i (generic slotsS Ω F)=degreeOf (slotsS (.inl i)) F:=by
 rw[degreeOf_eq_sup,degreeOf_eq_sup]
 exact wt_generic slotsS (fun m=>m i) F
theorem Branch.remove(q:Branch J F):∃A:Triple (Generic 1),toFour A=generic slotsS Ω F:=by
 apply exists_rename_eq_of_vars_subset_range _ _ (Fin.castSucc_injective 3)
 intro i hi
 have hh:=mem_vars_iff_degreeOf_ne_zero.mp hi
 rw[putS_degree] at hh
 fin_cases i
 · exact⟨0,rfl⟩
 · exact⟨1,rfl⟩
 · exact⟨2,rfl⟩
 exact(hh q.omitted).elim
theorem from_four(h:toFour A=generic slotsS Ω F)(i:Fin 3):
  degreeOf i A=degreeOf (slotsS (.inl i.castSucc)) F:=by
 rw[←putS_degree,←h,degreeOf_rename_of_injective (Fin.castSucc_injective 3)]
theorem from_four_width(h:toFour A=generic slotsS Ω F):
  wt (fun m=>m 0+m 1+m 2) A=planeX F:=by
 have he:wt (fun m=>m 0+m 1+m 2) (generic slotsS Ω F)=planeX F:=
  wt_generic slotsS _ _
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
theorem from_four_prime(h:Prime (toFour A)):Prime A:=by
 have hr (B C:Triple (Generic 1)) (hd:toFour B∣toFour C):B∣C:=by
  have he:=pull_span (K:=Generic 1) (Fin.castSucc_injective 3) B
  rw[←Ideal.mem_span_singleton,←he]
  exact Ideal.mem_span_singleton.mpr hd
 refine⟨fun hz=>h.ne_zero (by rw[hz,map_zero]),fun hu=>h.not_isUnit (hu.map _),?_⟩
 intro a b hab
 have ht:=map_dvd (toFour) hab
 rw[map_mul] at ht
 exact(h.dvd_or_dvd ht).imp (hr _ _) (hr _ _)
theorem Branch.over(q:Branch J F)(hp:J.IsPrime)(hs:Nonconstant J 3):
  ∃P:Biv,Prime P∧P.natDegree=planeY F∧Plane.total P=planeX F ∧
   toFour (insertUV (Generic 1) P)=generic slotsS Ω F:=by
 obtain⟨A,ha⟩:=q.remove
 have hw:degreeOf 2 A=0:=(from_four ha 2).trans q.free
 have hh:Ideal.span {F}≤J:=Ideal.span_le.mpr (Set.singleton_subset_iff.mpr q.mem)
 have hi:independent slotsS (Ideal.span {F}):=by
  apply bot_unique
  exact(Ideal.comap_mono hh).trans (show _= ⊥ from independent_slotsS hp hs).le
 have hm:=(generic_prime slotsS ((Ideal.span_singleton_prime q.prime.ne_zero).mpr q.prime) hi).1
 rw[Ideal.map_span,Set.image_singleton,←ha] at hm
 have hn:=(map_ne_zero_iff _ (generic_injective slotsS Ω)).mpr q.prime.ne_zero
 rw[←ha] at hn
 refine⟨takeUV (Generic 1) A,Plane.take_prime hw (from_four_prime
  ((Ideal.span_singleton_prime hn).mp hm)),?_,?_,?_⟩
 · rw[Plane.uv_vert hw];exact from_four ha 1
 · rw[Plane.uv_total hw];exact from_four_width ha
 · rw[Plane.insert_take hw,ha]
end
end Iris71.Geo.Flow
/- IrisGeoBranchRead -/
section
namespace Iris71.Geo
open Module Submodule MvPolynomial Atlas71 Atlas71.Multi Koala73.Geometry
open Plane (takeUV insertUV Triple)
local notation "v" => MvPolynomial.X
local notation "Biv" => Polynomial (Polynomial (Generic 1))
local notation "Quad" => MvPolynomial (Fin 4) (Generic 1)
local notation "toFour" => (rename Fin.castSucc : Triple (Generic 1) →ₐ[Generic 1] Quad)
variable{J:Ideal R}{F:R}{P:Biv}{k:Bool}{n d w:ℕ}
theorem line_projection_le(hp:J.IsPrime)(hd:dim J=1)(hs:Nonconstant J 3)
  (k:Bool):lineN (projected k J)≤lineN J:=by
 have hd':=projected_line hp hd hs k
 have hl:ProperList [S]:=by simpa[ProperList] using S_good
 obtain⟨e,he,hu⟩:=projection_degree hp (mask k) (hd.trans hd'.symm)
 have hh:=hu [S] hl hd'.le
 rw[List.map_cons,List.map_nil,mask_carry_S] at hh
 exact(le_mul_of_one_le_left (lineN_nn hd'.le) (show(1:ℚ)≤e by exact_mod_cast he)).trans_eq hh.symm
variable{E:Type} [Field E][Algebra Ω E][Algebra (Generic 1) E]
variable[IsScalarTower Ω (Generic 1) E]{f:R →ₐ[Ω] E}
theorem Fibre.adjoin_pair(hf:Fibre (projected k J) f)(he:pEquation∈J):
  Algebra.adjoin (Generic 1) ({f (v 0),f (v 1)}:Set E)= ⊤ := by
 have hz:f (v 2)=0:=by
  rw[←hf.vanish,projected,Ideal.mem_comap,mask,aeval_X]
  exact J.zero_mem
 have ht (n:ℕ) (h:v 3^n-v 4∈projected k J):
   f (v 4)∈Algebra.adjoin (Generic 1) ({f (v 0),f (v 1)}:Set E):=by
  rw[hf.vanish,map_sub,map_pow,sub_eq_zero,hf.seed] at h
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
 exact ht p7000 (projected_graph he k)
def fibrePoint(f:R →ₐ[Ω] E):Quad →ₐ[Generic 1] E:=
 aeval ![f (v 0),f (v 1),f (v 2),f (v 4)]
theorem Fibre.read(hf:Fibre J f)(F:R):fibrePoint f (generic slotsS Ω F)=f F:=by
 have he:((fibrePoint f).restrictScalars Ω).comp (generic slotsS Ω)=f:=by
  ext i
  rw[AlgHom.comp_apply]
  obtain⟨j,rfl⟩:=slotsS.surjective i
  cases j with
  | inl j=>
   change fibrePoint f (generic slotsS Ω _)=_
   rw[generic_left,fibrePoint,aeval_X]
   fin_cases j<;>rfl
  | inr j=>
   change fibrePoint f (generic slotsS Ω (seedPoly slotsS Ω j))=_
   rw[generic_right,AlgHom.commutes]
   rw[Subsingleton.elim j (0:Fin 1)]
   exact hf.seed.symm
 exact DFunLike.congr_fun he F
theorem Fibre.plane_zero(hf:Fibre (projected true J) f)(hF:F∈J)
  (hw:degreeOf 2 F=0)
  (ha:toFour (insertUV (Generic 1) P)=generic slotsS Ω F):
  Polynomial.aevalAeval (f (v 0)) (f (v 1)) P=0:=by
 have he:((fibrePoint f).comp (toFour)).comp (insertUV (Generic 1)) =
   Polynomial.aevalAeval (f (v 0)) (f (v 1)):=by
  apply(Polynomial.aevalAevalEquiv (Generic 1) E).symm.injective
  simp only[Polynomial.aevalAevalEquiv_symm_apply,AlgHom.comp_apply,insertUV,
   Polynomial.aevalAeval_X,Polynomial.aevalAeval_Y,rename_X,fibrePoint,aeval_X]
  rfl
 rw[←he,AlgHom.comp_apply,AlgHom.comp_apply,ha,hf.read,←hf.vanish,
  projected,Ideal.mem_comap,free_mask hw]
 exact hF
theorem lift_plane(f:R →ₐ[Ω] E):
  Plane.support (Generic 1) (f (v 0)) (f (v 1)) d w≤lifted f d w:=by
 apply span_le.mpr
 rintro _ ⟨i,j,hd,hw,rfl⟩
 apply subset_span
 refine⟨v 0^i*v 1^j,?_,by simp⟩
 simpa only[pow_zero,mul_one] using! frame_mem (d:=d) (w:=w) (a:=i) (b:=j)
  (c:=0) (by omega) (by omega)
end Iris71.Geo
end
end
end
end
namespace Iris71.Link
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
theorem c_pos(h:Slope θ):0<c θ:=by
 have:=h.pos
 unfold c
 positivity
theorem Index.base (h : Index S «X») : 0 ≤ S-«X»/2 := by linarith only [h.cap]
theorem Index.nonneg (h : Index S «X») : 0 ≤ S := by linarith only [h.cap,h.pos]
theorem Index.jet_ge (h : Index S «X») (hθ : Slope θ) : a θ*«X» ≤ jet θ S «X» :=
 le_add_of_nonneg_left (mul_nonneg (c_pos hθ).le h.base)
theorem Index.jet_nn (h : Index S «X») (hθ : Slope θ) : 0 ≤ jet θ S «X» :=
 (mul_nonneg hθ.ap.le h.pos).trans (h.jet_ge hθ)
theorem Index.factor (h : Index S «X») (hθ : Slope θ)
  (hu:u/c θ≤W)(hv:v/a θ≤W):
  u*(S-«X»/2)+v*«X» ≤ W * jet θ S «X» := by
 have hu':=(div_le_iff₀ (c_pos hθ)).mp hu
 have hv':=(div_le_iff₀ hθ.ap).mp hv
 unfold jet
 linarith only[mul_le_mul_of_nonneg_right hu' h.base,mul_le_mul_of_nonneg_right hv' h.pos]
theorem high_pos(hθ:Slope θ)(G:ℚ):0<high θ G:=by
 have hh:=hθ.ap
 exact lt_of_lt_of_le (show 0<G^2/(a θ)^2+1/(2*a θ) by positivity)
  ((le_max_right _ _).trans (le_max_left _ _))
theorem high_bound (h : Index S «X») (hθ : Slope θ) (hn : 1 ≤ n) (hm : n ≤ m)
  (hg:fee θ m n≤G):
  «X»*(4*m*n-2*n^2-n+1)+(2*n-1)*S ≤ high θ G * jet θ S «X» := by
 have hf:=hθ.le_fee hm
 have h₁:(2*n-1)/c θ≤high θ G:=by
  apply le_trans _ ((le_max_left _ _).trans (le_max_left _ _))
  exact div_le_div_of_nonneg_right (by linarith only[hf,hg]) (c_pos hθ).le
 have hs:(fee θ m n)^2≤G^2:=by
  have hp:0≤fee θ m n:=by linarith only[hn,hf]
  gcongr
 have hq:=(area_square θ m n).trans hs
 have h₂:(4*m*n-2*n^2+1/2)/a θ≤high θ G:=by
  apply le_trans _ ((le_max_right _ _).trans (le_max_left _ _))
  have ha:=hθ.ap
  field_simp
  unfold area at hq
  linarith only[hq]
 linarith only[h.factor hθ h₁ h₂]
theorem scalar_bound (h : Index S «X») (hθ : Slope θ)
  (hg:θ*m≤G):
  «X»*m/2 ≤ high θ G * jet θ S «X» := by
 have hp:=high_pos hθ G
 have h₁:0/c θ≤high θ G:=by simpa using hp.le
 have h₂:(m/2)/a θ≤high θ G:=by
  apply le_trans _ (le_max_right _ _)
  have ha:=hθ.ap
  have ht:=hθ.pos
  field_simp
  linarith only[hg]
 linarith only[h.factor hθ h₁ h₂]
theorem height_bound (h : Index S «X») (hθ : Slope θ) (hn : 1 ≤ n) (hm : n ≤ m)
  (hg:fee θ m n≤G)(hx:x≤ m)(hy:y≤n)
  (hu : U ≤ «X»*(y+1+n)/2) (hl : L ≤ S+«X»*(x-1+m)/2) :
  (2*m-2*n)*U+(2*n-1)*L ≤ high θ G * jet θ S «X» := by
 have hu' : U ≤ «X»*(2*n+1)/2 :=
  hu.trans (by linarith only[mul_le_mul_of_nonneg_left hy h.pos])
 have hl' : L ≤ S+«X»*(2*m-1)/2 :=
  hl.trans (by linarith only[mul_le_mul_of_nonneg_left hx h.pos])
 apply le_trans _ (high_bound h hθ hn hm hg)
 linarith only[mul_le_mul_of_nonneg_left hu' (show 0≤2*m-2*n by linarith only[hm]),
  mul_le_mul_of_nonneg_left hl' (show 0≤2*n-1 by linarith only[hn]),
  mul_nonneg h.pos (show 0≤n+1/2 by linarith only[hn])]
theorem low_bound (h : Index S «X») (hθ : Slope θ) (hu : U ≤ 3*«X»/2)
  (hl : L ≤ S+«X»*(2*x-1)/2) :
  (1-θ)*U+θ*L ≤ low θ x * jet θ S «X» := by
 have h₁:θ/c θ≤low θ x:=le_max_left _ _
 have h₂:(fee θ x 1+(1-θ)/2)/a θ≤low θ x:=le_max_right _ _
 have hh:=h.factor hθ h₁ h₂
 unfold fee at hh
 linarith only[hh,mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hθ.lt.le),
  mul_le_mul_of_nonneg_left hl hθ.pos.le]
theorem plane_bound(hU:0≤U)(hL:U≤L)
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
theorem mixed_of_seed (ha : 0 ≤ α) (hi : Index S «X») (hk : 2*k ≤ «X»)
  (he:d*e=α*k)(hy:0≤y)(hx:0≤x)(hu:0≤U)(hl:U≤L)
  (hu' : U ≤ α*«X»*(y+1)/2 + e*d*y)
  (hl' : L ≤ α*(S+«X»*(x-1)/2) + e*d*x) :
  Mixed S «X» α x y U L := by
 have h₁ : 2*e*d ≤ α*«X» := by linarith only [he,mul_le_mul_of_nonneg_left hk ha]
 exact⟨ha,hu,hl,hi,by linarith only[hu',mul_le_mul_of_nonneg_right h₁ hy],
  by linarith only[hl',mul_le_mul_of_nonneg_right h₁ hx]⟩
theorem Mixed.high_charge (h : Mixed S «X» α x y U L) (hθ : Slope θ)
  (hn:1≤n)(hm:n≤ m)(hx:x≤ m)(hy:y≤n)(hg:fee θ m n≤G):
  (2*m-2*n)*U+(2*n-1)*L ≤ α*(high θ G * jet θ S «X») := by
 have hx₀:=h.static.pos
 have hu : «X»*(2*y+1)/2 ≤ «X»*(y+1+n)/2 := by
  linarith only[mul_le_mul_of_nonneg_left hy hx₀]
 have hl : S+«X»*(2*x-1)/2 ≤ S+«X»*(x-1+m)/2 := by
  linarith only[mul_le_mul_of_nonneg_left hx hx₀]
 have hh:=height_bound h.static hθ hn hm hg hx hy hu hl
 linarith only[mul_le_mul_of_nonneg_left hh h.positive,
  mul_le_mul_of_nonneg_left h.u (show 0≤2*m-2*n by linarith only[hm]),
  mul_le_mul_of_nonneg_left h.line (show 0≤2*n-1 by linarith only[hn])]
theorem Mixed.low_charge (h : Mixed S «X» α x 1 U L) (hθ : Slope θ)
  (hl:l≤D)(hw:w≤θ*D)(hd:0≤D):
  (l-w)*U+w*L ≤ D*(α*(low θ x * jet θ S «X»)) := by
 apply le_trans (plane_bound h.lower h.upper hl hw)
 apply mul_le_mul_of_nonneg_left _ hd
 have hh := low_bound h.static hθ (le_refl (3*«X»/2)) (le_refl (S+«X»*(2*x-1)/2))
 linarith only[mul_le_mul_of_nonneg_left hh h.positive,
  mul_le_mul_of_nonneg_left h.u (sub_nonneg.mpr hθ.lt.le),
  mul_le_mul_of_nonneg_left h.line hθ.pos.le]
theorem Mixed.value_charge (h : Mixed S «X» α x 1 U L) (hθ : Slope θ) (hd : 0 ≤ D) :
  D*U ≤ α*((3*D/2)/a θ * jet θ S «X») := by
 have hh:=(div_le_iff₀ hθ.ap).mpr (show 3*D/2≤(3*D/2)/a θ*a θ by
  rw[div_mul_cancel₀ _ hθ.ap.ne'])
 have hh':=mul_le_mul_of_nonneg_left (h.static.jet_ge hθ)
  (show 0≤(3*D/2)/a θ by have:=hθ.ap;positivity)
 rw[←mul_assoc,div_mul_cancel₀ _ hθ.ap.ne'] at hh'
 linarith only[mul_le_mul_of_nonneg_left hh' h.positive,mul_le_mul_of_nonneg_left h.u hd]
def weight(B R l w:ℚ):=l*B+w*(R-B)
def factor(θ B R:ℚ):=max R (B/θ)
theorem high_weight{B R:ℚ}(hθ:Slope θ)(hb:0≤B)(hr:B≤R)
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
theorem low_weight{B R:ℚ}(hb:0≤B)(hr:B≤R)
  (hl:l≤D)(hw:w≤θ*D):
  weight B R l w≤D*(B+θ*(R-B)):=by
 unfold weight
 linarith only[mul_le_mul_of_nonneg_right hl hb,
  mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr hr)]
end
end Iris71.Link
section
set_option maxHeartbeats 1250000
/- IrisPlaneDirectBox -/
section
namespace Iris71.Plane
structure DirectBox(x y j m n:ℚ):Prop where
 one:1≤y
 order:y≤x
 horizontal:x≤ m
 vertical:y≤n
 more:n≤ m
 size:j≤(x-y)*n+(y+1)*m
variable{x y j m n l w:ℚ}
theorem DirectBox.fill(q:DirectBox x y j m n)(hl:l+1=2*m)(hw:w+1=2*n):
  j+2*x*y<l*y+w*(x-y)+y^2+2*x+y:=by
 linarith only[q.size,q.one,mul_nonneg (sub_nonneg.mpr q.horizontal) (sub_nonneg.mpr q.one),
  mul_nonneg (sub_nonneg.mpr q.vertical) (sub_nonneg.mpr q.order),
  congrArg (· *y) hl,congrArg (· *(x-y)) hw]
theorem DirectBox.narrow(q:DirectBox x y j m n)(hl:l+1=2*m)(hw:w+x=l+1+y):
  j+2*x*y<l*y+w*(x-y)+y^2+2*x+y:=by
 have hx:=q.one.trans q.order
 linarith only[q.size,hx,mul_nonneg (sub_nonneg.mpr q.horizontal) (sub_nonneg.mpr hx),
  mul_nonneg (sub_nonneg.mpr q.more) (sub_nonneg.mpr q.order),
  congrArg (· *x) hl,congrArg (· *(x-y)) hw]
theorem DirectBox.caps{x y j M N:ℕ}(q:DirectBox x y j m n)
  (hM:(M:ℚ)=2*m)(hN:(N:ℚ)=2*n):
  ∃l w:ℕ,1≤l∧w≤l∧(l:ℚ)+1=2*m∧(w:ℚ)+1≤2*n∧Fits x y j l w:=by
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
end Iris71.Plane
end
section
set_option maxRecDepth 10000
/- IrisGeoDirectLine -/
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable{J C:Ideal R}{F:R}{P:Phase}{s:K}
variable{G:Decoders}{Γ t:Finset K}{h l w M N:ℕ}{x m n g η:ℚ}
theorem direct_weight(ht:Tuning P h)(hc:Frame P η)
  (hm:n≤ m)(hn:0≤n)(hg:Plane.fee θ m n≤g)
  (hl:(l:ℚ)≤2*m)(hw:(w:ℚ)≤2*n):
  ((9920+h:ℕ):ℚ)*l+122920*w≤P.L₂*g:=by
 have hu:=Link.high_weight (R:=122920+P.L₀) Dual.slope (Nat.cast_nonneg P.L₀)
  (by linarith) hl hw hm hn hg
 have hg':=hn.trans ((Dual.slope.le_fee hm).trans hg)
 have hy:=mul_le_mul_of_nonneg_right ((Nat.cast_le (α:=ℚ)).mpr ht.value) (Nat.cast_nonneg l)
 unfold Link.weight Link.factor at hu
 linarith only[hu,hy,mul_le_mul_of_nonneg_right hc.high hg']
theorem line_pair_le(hd:dim J≤1):mixed J [axisU]≤ mixed J [frame 1 1]:=
 mixed_mono (l:=[]) (by simp[ProperList]) hd axisU_good (frame_good ..)
  (axisU_in.trans (frame_order le_rfl (by decide)))
theorem direct_caps(hd:dim J≤1)(hl:(l:ℚ)+1=2*m)(hw:(w:ℚ)+1≤2*n):
  ((l:ℚ)-w)*mixed J [axisU]+w*mixed J [frame 1 1] ≤
   (2*m-2*n)*mixed J [axisU]+(2*n-1)*mixed J [frame 1 1]:=by
 linarith only[congrArg (· *mixed J [axisU]) hl,mul_nonneg (sub_nonneg.mpr hw)
  (sub_nonneg.mpr (line_pair_le hd))]
theorem Flow.Branch.line_bill(q:Flow.Branch C F)(hp:C.IsPrime)
  (hs:Nonconstant C 3)(hl:C≤J)(hj:J.IsPrime)(hd:dim J=1)
  (he:pEquation∈J)(hs':Nonconstant J 3)(hu:Nonconstant J 0)(hn:lineN J<p7000)
  (hz:On G s J Γ)(pk:Packet G s t h)(ht:Tuning P h)(hΓ:Γ⊆t)
  (hc:Frame P η)(hg:Plane.fee θ m n≤g)(hM:(M:ℚ)=2*m)(hN:(N:ℚ)=2*n)
  (hb:Plane.DirectBox (planeX F) (planeY F) (lineN J) m n):
  reciprocal (P.L₂*g)*Γ.card ≤
   (2*m-2*n)*mixed J [axisU]+(2*n-1)*mixed J [frame 1 1]:=by
 obtain⟨A,hA,hy,hx,ha⟩:=q.over hp hs
 apply via_line hj hd hs'
 intro E _ _ _ _ _ f hf
 apply via_line (show(projected true J).IsPrime from hj.comap _)
  (projected_line hj hd hs' true) (projected_varies hs' true)
 intro E' _ _ _ _ _ f' hf'
 have b:Plane.DirectBox (Plane.total A) A.natDegree (finrank (Generic 1) E') m n:=by
  rw[hx,hy,←hf'.degree]
  exact⟨hb.one,hb.order,hb.horizontal,hb.vertical,hb.more,(line_projection_le hj hd hs' true).trans hb.size⟩
 obtain⟨l,w,hl₀,hw₀,hl₁,hw₁,hfit⟩:=b.caps hM hN
 have hv:0<A.natDegree:=by exact_mod_cast (show(0:ℚ)<A.natDegree from lt_of_lt_of_le (by norm_num) b.one)
 have hr:=hfit.span hA (hf'.plane_zero (hl q.mem) q.free ha) hv (hf'.adjoin_pair he)
 have htop:lifted f' l w= ⊤ := top_unique (hr.ge.trans (lift_plane f'))
 have hn₀:0≤n:=(Nat.cast_nonneg _).trans hb.vertical
 have hx:=direct_weight (l:=l) (w:=w) ht hc hb.more hn₀ hg
  (by linarith only[hl₁]) (by linarith only[hw₁])
 have hs₀:=hf.flat_span (d:=l) (w:=w) hf' htop
 simp only[flatCaps,ite_true] at hs₀
 have hbill:=hf.slab_weighted (w:=w) (d:=l) (x:=P.L₂*g) hd.le hu hz pk ht hΓ hn hw₀ hl₀ hx hs₀
 exact hbill.trans (direct_caps hd.le hl₁ hw₁)
end Iris71.Geo
end
end
/- IrisGeoDirectCut -/
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual Iris71.Height
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable{J C:Ideal R}{F Q N D:R}{P:Phase}{s:K}
variable{a b x y:ℕ}{m n g η u l:ℚ}
theorem first_square(hp:C.IsPrime)(hd:dim C=2)(hs:Nonconstant C 3):
  mixed C [S,S]=0:=by
 let:Infinite (Generic 1):=Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
 let J:=C.map (generic slotsS Ω)
 have hm:=generic_dimension slotsS hp (independent_slotsS hp hs)
 have hj:dim J≤1:=by
  rw[hd,Fintype.card_fin] at hm
  unfold J
  omega
 have he:=mixed_pow (l:=[]) (by simp[ProperList]) hj
  (standard_good (Fin 4) (Generic 1)) 0
 rw[pow_zero,Nat.cast_zero,zero_mul] at he
 rw[mixed_slotsS hp hs (l:=[S]) (by simpa[ProperList] using S_good) (by simp[hd]),
  List.map_cons,List.map_nil,S_image]
 exact he
structure SpanBudget(C:Ideal R) (m n:ℚ):Prop where
 prime:C.IsPrime
 size:dim C=2
 seed:Nonconstant C 3
 graph:pEquation∈C
 value:mixed C [axisU,S]≤n
 jets:mixed C [frame 2 2,S]≤2*m
 order:n≤ m
theorem SpanBudget.lower(b:SpanBudget C m n):0≤ mixed C [axisU,S]:=
 mixed_nonneg ((show ProperList [S] by simpa[ProperList] using S_good).cons axisU_good) b.size.le
theorem SpanBudget.jet(b:SpanBudget C m n):mixed C [frame 1 1,S]≤ m:=by
 have hl:ProperList [S]:=by simpa[ProperList] using S_good
 linarith only[b.jets,jet_index (Z₀:=C) hl b.size.le]
theorem SpanBudget.bound(b:SpanBudget C m n)(p:PolarData Q N D x y a 0):
  mixed C [varied Ω Q,S]≤((x:ℚ)-y-1)*mixed C [axisU,S]+(y+1)*m:=by
 have hs:ProperList [S]:=by simpa[ProperList] using S_good
 have hh:=p.estimate (Z₀:=C) hs b.size.le
 rw[first_square b.prime b.size b.seed,Nat.cast_zero] at hh
 have hy:(1:ℚ)≤y:=by exact_mod_cast p.vertical
 linarith only[hh,b.jets,mul_le_mul_of_nonneg_left b.jet (sub_nonneg.mpr hy)]
theorem SpanBudget.price(b:SpanBudget C m n)(p:PolarData Q N D x y a 0):
  mixed C [varied Ω Q,S]≤((x:ℚ)-y)*n+(y+1)*m:=by
 have hxy:(y:ℚ)≤x:=by exact_mod_cast p.xy
 linarith only[b.bound p,b.lower,mul_le_mul_of_nonneg_left b.value (sub_nonneg.mpr hxy)]
theorem SpanBudget.direct(b:SpanBudget C m n)(p:PolarData Q N D x y a 0)
  (hx:(x:ℚ)≤ m)(hy:(y:ℚ)≤n)
  (hn:Q∉C)(hj:J.IsPrime)(hd:dim J=1)(hl:C≤J)(hQ:Q∈J):
  Plane.DirectBox x y (lineN J) m n:=by
 have hs:ProperList [S]:=by simpa[ProperList] using S_good
 exact⟨by exact_mod_cast p.vertical,by exact_mod_cast p.xy,hx,hy,b.order,
  (component_cut b.prime b.size hn hj hd hl hQ hs rfl (varied_good _) (varied_var _)).trans (b.price p)⟩
theorem SpanBudget.low(b:SpanBudget C m n)(p:PolarData Q N D x 1 a 0)
  (hx:x≤6)(hg:Plane.fee θ m n≤g):
  mixed C [varied Ω Q,S]≤lowDegree g:=by
 have ht:=b.bound p
 rw[Nat.cast_one] at ht
 have h₁:=(low_charge ((b.lower.trans b.value).trans ((Dual.slope.le_fee b.order).trans hg)))
 have h₂:(x:ℚ)≤6:=by exact_mod_cast hx
 have h₃:=mul_le_mul_of_nonneg_right h₂ b.lower
 norm_num[Plane.fee,θ] at hg h₁
 linarith only[ht,h₁,h₂,h₃,hg,b.lower,b.value]
end Iris71.Geo
end
end
end
/- IrisGeoDrop -/
section
set_option maxRecDepth 11000
noncomputable section
namespace Iris71.Geo.Flow
open Module Finset MvPolynomial Koala73.Geometry Atlas71 Atlas71.Multi
open scoped Classical
variable{K ι σ:Type} [Field K][Fintype ι][Fintype σ]
local notation "A" => MvPolynomial ι K
local notation "B" => MvPolynomial σ K
variable{J:Ideal (MvPolynomial σ K)}
theorem projection_drop[Infinite K](hj:J.IsPrime)(π:A →ₐ[K] B)
  (l:List (Submodule K A))(hl:ProperList l)(hd:dim J≤l.length)
  (hq:dim (J.comap π)<l.length):mixed J (l.map (carry π))=0:=by
 let I:=J.comap π
 let:I.IsPrime:=hj.comap π
 let L:=FractionRing (B ⧸ J)
 let E:=FractionRing (A ⧸ I)
 let ψ:=(geomPoint J).comp π
 have he:RingHom.ker ψ=I:=congrArg (fun Q:Ideal B=>Q.comap π) (ker_geomPoint J)
 let g:=Ideal.Quotient.liftₐ I ψ (fun x hx=>show x∈RingHom.ker ψ by rw[he];exact hx)
 have hg:Function.Injective g:=by
  apply(injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain⟨a,rfl⟩:=Ideal.Quotient.mk_surjective x
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (by rw[←he];exact hx)
 let u:E →ₐ[K] L:=IsFractionRing.liftAlgHom hg
 let:Algebra E L:=u.toRingHom.toAlgebra
 let:IsScalarTower K E L:=IsScalarTower.of_algebraMap_eq fun x=>(u.commutes x).symm
 have h:(geomPoint J).comp π=castTo (geomPoint I) L:=by
  apply AlgHom.ext
  intro x
  change ψ x=u (algebraMap (A ⧸ I) E (Ideal.Quotient.mk I x))
  rw[show u=IsFractionRing.liftAlgHom hg from rfl,IsFractionRing.liftAlgHom_apply,
   IsFractionRing.lift_algebraMap]
  rfl
 obtain⟨k,hk⟩:=horizontal (geom_ratios I) h hl
  (by rw[ker_geomPoint];exact hd) (by rw[ker_geomPoint];exact hq.le)
 have hh:=hk k le_rfl
 rw[ker_geomPoint,ker_geomPoint,mixed_drop hl hq,mul_zero] at hh
 exact hh
theorem square_null{J:Ideal (MvPolynomial σ K)} [Infinite K](hj:J.IsPrime)
  (hd:dim J≤2)(Q:MvPolynomial σ K):mixed J [varied K Q,varied K Q]=0:=by
 let π:MvPolynomial (Fin 1) K →ₐ[K] B:=aeval (fun _=>Q)
 let V:Submodule K (MvPolynomial (Fin 1) K):=varied K (MvPolynomial.X 0)
 have hV:Good V:=varied_good _
 have hv:carry π V=varied K Q:=by
  unfold carry V varied
  rw[Submodule.map_span]
  simp only[Set.image_insert_eq,Set.image_singleton,AlgHom.toLinearMap_apply,map_one]
  rw[show π (MvPolynomial.X 0)=Q from aeval_X ..]
 have ht:dim (J.comap π)≤1:=by
  apply(dim_anti (bot_le: ⊥ ≤ J.comap π)).trans
  rw[dim_zero_ideal,Fintype.card_fin]
 have he:=projection_drop hj π [V,V]
  ((show ProperList [V] by simpa[ProperList] using hV).cons hV) hd (by simp;omega)
 simpa only[List.map_cons,List.map_nil,hv] using he
end Iris71.Geo.Flow
end
end
section
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
section
open MvPolynomial Atlas71 Atlas71.Multi Koala73.Geometry
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
local notation "v" => MvPolynomial.X
/- IrisGeoValueLaw -/
section
variable{J:Ideal R}{F Q:R}{H:Raw}{x a:ℕ}
theorem Branch.value_degree(q:Branch J F)(hy:planeY F=0):
  planeX F=degreeOf 0 F:=by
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
  (show m 0+m 1+m 2≤planeX F from Finset.le_sup (f:=jetF slots) hm)
theorem Branch.value_pos(q:Branch J F)(hp:J.IsPrime)(hs:Nonconstant J 3)
  (hy:planeY F=0):0<degreeOf 0 F:=by
 obtain⟨P,hP,hv,hx,_⟩:=q.over hp hs
 have he:=Polynomial.eq_C_of_natDegree_eq_zero (hv.trans hy)
 have hn:P.coeff 0≠0:=fun h=>hP.ne_zero (he.trans (by rw[h,map_zero]))
 have ht:=Plane.coeff_total_le hx.le hn
 have hh:(P.coeff 0).natDegree≠0:=by
  intro h₀
  have hu:=Polynomial.eq_C_of_natDegree_eq_zero h₀
  have hz:(P.coeff 0).coeff 0≠0:=fun h=>hn (hu.trans (by rw[h,map_zero]))
  apply hP.not_isUnit
  rw[he,hu]
  exact((isUnit_iff_ne_zero.mpr hz).map Polynomial.C).map Polynomial.C
 rw[←q.value_degree hy]
 exact lt_of_lt_of_le (Nat.pos_of_ne_zero hh) (by simpa using ht)
theorem Fits.value_derivative(h:Fits H x 0 a 0):
  pderiv 1 (includeRaw (Flow.drift H))=pderiv 0 (includeRaw H):=by
 have hv:degreeOf 1 H=0:=
  Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr fun _ hm=>(h _ hm).2.1)
 have hv':degreeOf 1 (pderivX H)=0:=
  Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr fun _ hm=>(h _ (support_pderivX_subset H hm)).2.1)
 have hh:degreeOf 1 (pderiv 0 H)=0:=
  Nat.eq_zero_of_le_zero ((deriv_degree _ _ _).trans hv.le)
 have ht {P:Raw} (ha:degreeOf 1 P=0):pderiv 1 P=0:=
  pderiv_eq_zero_of_notMem_vars (fun hm=>mem_vars_iff_degreeOf_ne_zero.mp hm ha)
 rw[includeRaw,pderiv_map,Flow.drift,map_add,ht hv',pderiv_mul,ht hh,pderiv_X,pderiv_map]
 simp
theorem Fits.cut_shape(h:Fits H x 0 a 0)(hx:0<x):
  Fits H x 1 a 0∧Fits (Flow.drift H) x 1 a 0:=by
 rw[←show min x (0+1)=1 from min_eq_right hx]
 exact⟨h.widen,h.drift⟩
theorem Lift.no_value(l:Lift F H)(q:Branch J F)
  (h:Fits H (planeX F) 0 a 0)(hy:planeY F=0)
  (hx:0<degreeOf 0 F)(hp:planeX F<p7000)(hd:F∣includeRaw H):
  includeRaw (Flow.drift H)∉J:=by
 have hx':0<planeX F:=by rwa[q.value_degree hy]
 have hb:=(h.cut_shape hx').2
 have ht:degreeOf 4 (Flow.drift H)=0:=
  Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr fun _ hm=>(hb _ hm).2.2.2.2)
 intro hm
 have hh:=(q.test _ ((raw_var 2 _).trans hb.free) ((raw_var 4 _).trans ht)).mp hm
 have hv:F∣pderiv 0 (includeRaw H):=by
  rw[←h.value_derivative]
  obtain⟨r,hr⟩:=hh
  have he:pderiv 1 F=0:=
   pderiv_eq_zero_of_notMem_vars (fun hx=>mem_vars_iff_degreeOf_ne_zero.mp hx hy)
  rw[hr,pderiv_mul,he,zero_mul,zero_add]
  exact dvd_mul_right ..
 obtain⟨c,hc,he⟩:=l.proportional hd
 have h₁:degreeOf 0 (includeRaw H)=degreeOf 0 F:=by
  rw[he,degreeOf_mul_eq (by simpa using hc) q.prime.ne_zero,degreeOf_C,zero_add]
 have h₀:pderiv 0 (includeRaw H)≠0:=
  pderiv_ne_zero_of_natCast_ne_zero _ _ (by rw[h₁];exact nat_ne hx ((q.value_degree hy).symm.trans_lt hp))
 have hu:=(var_dvd 0 hv h₀).trans (degreeOf_pderiv_le_sub_one _ _)
 rw[h₁] at hu
 omega
end
/- IrisGeoDirectChoice -/
section
variable{J Z₀:Ideal R}{F Q U N D F':R}{H:Raw}{x y a n d:ℕ}
structure DirectCut(J:Ideal R) (F Q:R):Prop where
 proper:Q∉J
 zeros:∀(G:Decoders) (s z:K),aeval (point G s z) F=0→aeval (point G s z) Q=0
 kind:(planeY F=0∧0<planeX F∧Q∈slab (planeX F) 1 (planeA F) 0) ∨
  ∃N D,PolarData Q N D (planeX F) (planeY F) (planeA F) 0
theorem Branch.value_cut(q:Branch J F)(hp:J.IsPrime)(hs:Nonconstant J 3)
  (hy:planeY F=0)(hx:planeX F<p7000):∃Q,DirectCut J F Q:=by
 have hu:=q.value_pos hp hs hy
 have h₁:0<planeX F:=by rwa[q.value_degree hy]
 obtain⟨H,l⟩:=choose_lift q.prime.ne_zero
 have hb:Fits H (planeX F) 0 (planeA F) 0:=by
  have hh:=l.fits q.free
  rw[hy,planeB,q.omitted] at hh
  exact hh
 by_cases hh:includeRaw H∈J
 · have he:degreeOf 4 H=0:=
    Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr (fun _ hm=>(hb _ hm).2.2.2.2))
   have hd:=(q.test _ ((raw_var 2 H).trans hb.free) ((raw_var 4 H).trans he)).mp hh
   refine⟨_,l.no_value q hb hy hu hx hd,?_,.inl ⟨hy,h₁,(hb.cut_shape h₁).2.occurs⟩⟩
   intro G s z hf
   have hv:pderiv 1 H=0:=pderiv_eq_zero_of_notMem_vars fun hi=>
    mem_vars_iff_degreeOf_ne_zero.mp hi (Nat.eq_zero_of_le_zero
     (degreeOf_le_iff.mpr fun _ hm=>(hb _ hm).2.1))
   have hd':drift H=move H:=by rw[move,slope,hv,mul_zero,mul_zero,add_zero]
   rw[hd',raw_eval,move_eval _ _ _ _ hb.free,l.zeros G s z hf,dX_zero,map_zero]
 exact⟨_,hh,fun G s z hf=>by rw[raw_eval,l.zeros G s z hf,map_zero],
  .inl ⟨hy,h₁,(hb.cut_shape h₁).1.occurs⟩⟩
theorem Branch.choice(b:Branch J F')(hp:J.IsPrime)(hs:Nonconstant J 3)
  (h:v 3^n-v 4∈J)(q:PlaneLaw Z₀ F d)(hl:Z₀≤J)
  (hx:planeX F'<p7000)(hre:planeA F<n)
  (ha:0<planeY F→ ∃Q N D,Probe Z₀ F Q N D∧Q∉J):
  ∃U,DirectCut J F' U:=by
 by_cases hy:planeY F'=0
 · exact b.value_cut hp hs hy hx
 have hh:0<planeY F:=
  (Nat.pos_of_ne_zero hy).trans_le (b.widths h q hl hre).2
 obtain⟨Q,N,D,hq,hn⟩:=ha hh
 obtain⟨U,N',D',hu,hu',he⟩:=b.successor h q hl hq hn (Nat.pos_of_ne_zero hy)
 exact⟨U,hu,he,.inr ⟨N',D',hu'⟩⟩
theorem put_height(F:R)(n:ℕ):planeA (put Ω n F)≤planeA F+n*planeB F:=by
 apply degreeOf_le_iff.mpr
 intro m hm
 obtain⟨a,ha,rfl⟩:=put_support _ _ hm
 have hs:a 3≤planeA F:=degreeOf_le_iff.mp le_rfl _ ha
 have ht:a 4≤planeB F:=degreeOf_le_iff.mp le_rfl _ ha
 simpa[relocate] using Nat.add_le_add hs (Nat.mul_le_mul_left n ht)
theorem Branch.seed_bound(b:Branch J F')(h:v 3^n-v 4∈J)
  (q:PlaneLaw Z₀ F d)(hl:Z₀≤J)(ha:planeA F<n):
  planeA F'≤planeA F+n*planeB F:=
 (var_dvd 3 (b.specializes h (hl q.mem) q.free) (put_ne q.prime.ne_zero ha)).trans (put_height ..)
end
end
/- IrisGeoDirectWidth -/
section
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height
variable{A B:System}{C:Ideal R}{F Q:R}{a x y:ℚ}
theorem proper1(ha:Good A):ProperList [A]:=by simpa[ProperList] using ha
theorem swap2(hd:dim C≤2)(ha:Good A)(hb:Good B):mixed C [A,B]=mixed C [B,A]:=
 mixed_perm ((proper1 hb).cons ha) hd (List.Perm.swap _ _ _)
theorem positive2(hd:dim C≤2)(ha:Good A)(hb:Good B):0≤ mixed C [A,B]:=
 mixed_nonneg ((proper1 hb).cons ha) hd
theorem plane_house(hd:dim C≤2)(ha:Good A):
  mixed C [axisU,A]≤ mixed C [frame 1 1,A]:=
 mixed_mono (proper1 ha) hd axisU_good (frame_good ..)
  (axisU_in.trans (frame_order le_rfl (by decide)))
theorem slab_house{x y a b:ℕ}(hd:dim C≤2)(ha:Good A)(hxy:y≤x)
  (hq:Q∈slab x y a b):
  mixed C [varied Ω Q,A] ≤
   ((x:ℚ)-y)*mixed C [axisU,A]+y*mixed C [frame 1 1,A] +
    (a*mixed C [S,A]+b*mixed C [T,A]):=by
 have h:varied Ω Q≤ slab x y a b:=by
  apply Submodule.span_le.mpr
  intro z hz
  rcases Set.mem_insert_iff.mp hz with rfl|hz
  · exact(slab_good ..).1
  rw[Set.mem_singleton_iff] at hz
  exact hz.symm ▸ hq
 rw[←slab_mixed (proper1 ha) hd hxy]
 exact mixed_mono (proper1 ha) hd (varied_good _) (slab_good ..) h
theorem DirectCut.upper(q:DirectCut C F Q)(hp:C.IsPrime)(hd:dim C≤2)
  (ha:(planeA F:ℚ)≤a)(hy:(planeY F:ℚ)≤y):
  mixed C [varied Ω Q,axisU] ≤
   ((y+1)/2)*mixed C [frame 2 2,axisU]+a*mixed C [axisU,S]:=by
 have hz:mixed C [axisU,axisU]=0:=square_null hp hd (MvPolynomial.X 0)
 have hs:=mul_le_mul_of_nonneg_right ha (positive2 hd S_good axisU_good)
 have hh:=jet_index (Z₀:=C) (proper1 axisU_good) hd
 have hx:=mul_le_mul_of_nonneg_right hy (positive2 hd (frame_good 2 2) axisU_good)
 rw[swap2 hd axisU_good S_good]
 rcases q.kind with ⟨hy',hx',hc⟩ | ⟨N,D,hc⟩
 · have he:=slab_house hd axisU_good hx' hc
   rw[hz,Nat.cast_one,Nat.cast_zero] at he
   rw[hy',Nat.cast_zero] at hx
   linarith only[hs,hh,hx,he]
 have he:=hc.estimate (proper1 axisU_good) hd
 have h₁:(1:ℚ)≤planeY F:=by exact_mod_cast hc.vertical
 rw[hz,Nat.cast_zero] at he
 linarith only[hs,hx,he,mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr h₁)]
theorem DirectCut.second(q:DirectCut C F Q)(hd:dim C≤2)
  (ha:(planeA F:ℚ)≤a)(hx:(planeX F:ℚ)≤x):
  mixed C [varied Ω Q,frame 1 1]≤ mixed C [frame 2 2,frame 1 1] +
   (x-1)*mixed C [frame 1 1,frame 1 1]+a*mixed C [frame 1 1,S]:=by
 have hs:=mul_le_mul_of_nonneg_right ha (positive2 hd S_good (frame_good 1 1))
 have hh:=jet_index (Z₀:=C) (proper1 (frame_good 1 1)) hd
 have hz:=positive2 hd axisU_good (frame_good 1 1)
 have hv:=plane_house hd (frame_good 1 1)
 have hx':=mul_le_mul_of_nonneg_right hx (hz.trans hv)
 rw[swap2 hd (frame_good ..) S_good]
 rcases q.kind with ⟨_,hu,hc⟩ | ⟨N,D,hc⟩
 · have he:=slab_house hd (frame_good 1 1) hu hc
   rw[Nat.cast_one,Nat.cast_zero] at he
   have h₁:(1:ℚ)≤planeX F:=by exact_mod_cast hu
   linarith only[he,hs,hh,hx',hz,hv,mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr h₁)]
 have he:=hc.estimate (proper1 (frame_good 1 1)) hd
 have h₁:(planeY F:ℚ)≤planeX F:=by exact_mod_cast hc.xy
 rw[Nat.cast_zero] at he
 linarith only[he,hs,hx',hz,mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr h₁)]
end
/- IrisGeoDirectScalar -/
section
open Module Submodule MvPolynomial Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Plane (takeUV insertUV Triple)
local notation "v" => MvPolynomial.X
local notation "Biv" => Polynomial (Polynomial (Generic 1))
local notation "Quad" => MvPolynomial (Fin 4) (Generic 1)
local notation "toFour" => (rename Fin.castSucc : Triple (Generic 1) →ₐ[Generic 1] Quad)
variable{J C:Ideal R}{F Q:R}{P:Phase}{s:K}
variable{G:Decoders}{Γ t:Finset K}{h d:ℕ}{x m n g η D:ℚ}
theorem Branch.scalar_poly{E:Type} [Field E][Algebra Ω E][Algebra (Generic 1) E]
  [IsScalarTower Ω (Generic 1) E]{f:R →ₐ[Ω] E}(q:Branch C F)
  (hp:C.IsPrime)(hs:Nonconstant C 3)(hy:planeY F=0)(hl:C≤J)(hf:Fibre J f):
  (minpoly (Generic 1) (f (v 0))).natDegree≤planeX F:=by
 obtain⟨A,hA,hv,hu,ha⟩:=q.over hp hs
 have he:((fibrePoint f).comp (toFour)).comp (insertUV (Generic 1)) =
   Polynomial.aevalAeval (f (v 0)) (f (v 1)):=by
  apply(Polynomial.aevalAevalEquiv (Generic 1) E).symm.injective
  simp only[Polynomial.aevalAevalEquiv_symm_apply,AlgHom.comp_apply,insertUV,
   Polynomial.aevalAeval_X,Polynomial.aevalAeval_Y,rename_X,fibrePoint,aeval_X]
  rfl
 have hv₀:Polynomial.aevalAeval (f (v 0)) (f (v 1)) A=0:=by
  rw[←he,AlgHom.comp_apply,AlgHom.comp_apply,ha,hf.read,←hf.vanish]
  exact hl q.mem
 have hz:=Polynomial.eq_C_of_natDegree_eq_zero (hv.trans hy)
 have hn:A.coeff 0≠0:=fun h₀=>hA.ne_zero (hz.trans (by rw[h₀,map_zero]))
 rw[hz,Polynomial.aevalAeval_C] at hv₀
 have ht:=Plane.coeff_total_le hu.le hn
 exact(Polynomial.natDegree_le_of_dvd (minpoly.dvd _ _ hv₀) hn).trans (by simpa using ht)
theorem Branch.scalar_bill(q:Branch C F)(hp:C.IsPrime)
  (hs:Nonconstant C 3)(hy:planeY F=0)(hl:C≤J)(hj:J.IsPrime)(hd:dim J=1)
  (hs':Nonconstant J 3)(hu:Nonconstant J 0)(hn:lineN J<p7000)
  (hz:On G s J Γ)(pk:Packet G s t h)(ht:Tuning P h)(hΓ:Γ⊆t)
  (hx:((9920+h:ℕ):ℚ)*planeX F≤x)(hm:(planeX F:ℚ)≤D):
  reciprocal x*Γ.card≤D*mixed J [axisU]:=by
 apply via_line hj hd hs'
 intro E _ _ _ _ _ f hf
 have hv:1≤planeX F:=by rw[q.value_degree hy];exact q.value_pos hp hs hy
 exact(hf.value_weighted hd.le hu hz pk ht hΓ hn hv hx
  ((q.scalar_poly hp hs hy hl hf).trans (Nat.le_succ _))).trans
  (mul_le_mul_of_nonneg_right hm (mixed_nonneg (proper1 axisU_good) hd.le))
theorem degree_bill(hj:J.IsPrime)(hd:dim J=1)(hs':Nonconstant J 3)
  (hu:Nonconstant J 0)(hn:lineN J<p7000)(hz:On G s J Γ)
  (pk:Packet G s t h)(ht:Tuning P h)(hΓ:Γ⊆t)
  (hD:2≤D)(hj':lineN J≤D):
  reciprocal (P.L₀*D)*Γ.card≤(D-1)*mixed J [axisU]:=by
 apply via_line hj hd hs'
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
 exact(hf.value_weighted hd.le hu hz pk ht hΓ hn h₁ hx ((minpoly.natDegree_le _).trans h₃)).trans
  (mul_le_mul_of_nonneg_right h₂ (mixed_nonneg (proper1 axisU_good) hd.le))
end
/- IrisGeoDirectSpan -/
section
open Module Submodule MvPolynomial Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual Iris71.Height
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable{J C:Ideal R}{F Q:R}{P:Phase}{s:K}
variable{G:Decoders}{Γ t:Finset K}{h d:ℕ}{x y m n g η D:ℚ}
structure LawBudget(C:Ideal R) (F Q:R) (m n:ℚ):Prop extends SpanBudget C m n where
 branch:Branch C F
 cut:DirectCut C F Q
 width:(planeX F:ℚ)≤ m
 height:(planeY F:ℚ)≤n
 limit:m≤20000
theorem DirectCut.seed(q:DirectCut C F Q)(hp:C.IsPrime)(hd:dim C=2)
  (hs:Nonconstant C 3)(hx:(planeX F:ℚ)≤x)(hy:(planeY F:ℚ)≤y):
  mixed C [varied Ω Q,S] ≤
   x*mixed C [axisU,S]+((y+1)/2)*mixed C [frame 2 2,S]:=by
 have hs':=positive2 hd.le axisU_good S_good
 have hm:=positive2 hd.le (frame_good 2 2) S_good
 have hh:=jet_index (Z₀:=C) (proper1 S_good) hd.le
 have hu:=mul_le_mul_of_nonneg_right hx hs'
 have hv:=mul_le_mul_of_nonneg_right hy hm
 rcases q.kind with ⟨hy',hx',hc⟩ | ⟨N,D,hc⟩
 · have he:=slab_house hd.le S_good hx' hc
   rw[first_square hp hd hs,Nat.cast_one,Nat.cast_zero] at he
   rw[hy',Nat.cast_zero] at hv
   linarith only[he,hh,hu,hv,hs']
 have he:=hc.estimate (proper1 S_good) hd.le
 have h₁:(1:ℚ)≤planeY F:=by exact_mod_cast hc.vertical
 rw[first_square hp hd hs,Nat.cast_zero] at he
 linarith only[he,hu,hv,mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr h₁),
  mul_nonneg (show 0≤(planeY F:ℚ)+1 by positivity) hs']
theorem LawBudget.at_most(b:LawBudget C F Q m n):
  mixed C [varied Ω Q,S]≤ m*(2*m+1):=by
 have hp:=(Nat.cast_nonneg _).trans b.width
 have hh:=b.cut.seed b.prime b.size b.seed b.width (b.height.trans b.order)
 linarith only[hh,mul_le_mul_of_nonneg_left (b.value.trans b.order) hp,
  mul_le_mul_of_nonneg_left b.jets (show 0≤ m+1 by linarith only[hp])]
theorem LawBudget.small(b:LawBudget C F Q m n)(hj:J.IsPrime)(hd:dim J=1)
  (hl:C≤J)(hq:Q∈J):lineN J<p7000:=by
 have hh:=component_cut b.prime b.size b.cut.proper hj hd hl hq (proper1 S_good) rfl
  (varied_good _) (varied_var _)
 refine(hh.trans b.at_most).trans_lt ?_
 have hm:=b.limit
 have hp:=(Nat.cast_nonneg _).trans b.width
 have hz:(20000:ℚ)*(2*20000+1)<p7000:=by norm_num[p7000]
 exact lt_of_le_of_lt (mul_le_mul hm (by linarith only[hm])
  (by linarith only[hp]) (by norm_num)) hz
theorem LawBudget.min(b:LawBudget C F Q m n):1≤ m:=by
 apply le_trans _ b.width
 rcases b.cut.kind with ⟨_,hx,_⟩ | ⟨_,_,h⟩
 · exact_mod_cast hx
 exact_mod_cast h.vertical.trans_le h.xy
theorem LawBudget.low_bill(b:LawBudget C F Q m n)(hj:J.IsPrime)(hd:dim J=1)
  (hl:C≤J)(hq:Q∈J)(hs:Nonconstant J 3)(hu:Nonconstant J 0)
  (hz:On G s J Γ)(pk:Packet G s t h)(ht:Tuning P h)(hΓ:Γ⊆t)
  (hg:Plane.fee θ m n≤g)(hx:planeX F≤6)(hy:planeY F≤1):
  reciprocal (P.L₀*lowDegree g)*Γ.card≤(lowDegree g-1)*mixed J [axisU]:=by
 have hD:10≤lowDegree g:=le_max_left _ _
 have hn:=b.small hj hd hl hq
 rcases b.cut.kind with ⟨hy',_,_⟩ | ⟨N,D,hc⟩
 · have hx':(planeX F:ℚ)≤6:=by exact_mod_cast hx
   exact b.branch.scalar_bill b.prime b.seed hy' hl hj hd hs hu hn hz pk ht hΓ
    (mul_le_mul (Nat.cast_le.mpr ht.value) (by linarith only[hx',hD])
     (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by linarith only[hx',hD])
 have h₁:planeY F=1:=le_antisymm hy hc.vertical
 rw[h₁] at hc
 exact degree_bill hj hd hs hu hn hz pk ht hΓ (by linarith only[hD])
  ((component_cut b.prime b.size b.cut.proper hj hd hl hq (proper1 S_good) rfl
   (varied_good _) (varied_var _)).trans (b.low hc hx hg))
end
end Iris71.Geo.Flow
end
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
/- IrisGeoDirectFare -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
section
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable{J C:Ideal R}{F Q:R}{P:Phase}{s:K}
variable{G:Decoders}{Γ t:Finset K}{h x y M N:ℕ}{m n g η D k u l:ℚ}
inductive Fare(P:Phase) (m n g:ℚ) (x y:ℕ):ℚ→ℚ→ℚ→ Prop
 | high (hn:1≤n) (M N:ℕ) (hm:(M:ℚ)=2*m) (hv:(N:ℚ)=2*n):
  Fare P m n g x y (P.L₂*g) (2*m-2*n) (2*n-1)
 | scalar (hn:n=0) (hm:2≤ m):
  Fare P m n g x y (P.L₂*g) m (1/8)
 | low (hx:x≤6) (hy:y≤1):
  Fare P m n g x y (P.L₀*lowDegree g) (lowDegree g-1) (1/8)
theorem Fare.prices(q:Fare P m n g x y k u l)(hm:n≤ m)(hg:0≤g):
  0≤k∧0≤u∧1/8≤l:=by
 cases q with
 | high hn _ _ _ _=>
  exact⟨by positivity,by linarith only[hm],by linarith only[hn]⟩
 | scalar _ h=>exact⟨by positivity,by linarith only[h],le_rfl⟩
 | low _ _=>
  have hh:10≤lowDegree g:=le_max_left _ _
  exact⟨mul_nonneg (Nat.cast_nonneg _) (by linarith only[hh]),by linarith only[hh],le_rfl⟩
theorem LawBudget.value_bill(b:LawBudget C F Q m n)(hj:J.IsPrime)(hd:dim J=1)
  (hl:C≤J)(hq:Q∈J)(hs:Nonconstant J 3)(hu:Nonconstant J 0)
  (hz:On G s J Γ)(pk:Packet G s t h)(ht:Tuning P h)(hΓ:Γ⊆t)
  (hc:Frame P η)(hg:Plane.fee θ m n≤g)(hy:planeY F=0):
  reciprocal (P.L₂*g)*Γ.card≤ m*mixed J [axisU]:=by
 have hs₁:0≤ m:=le_trans (by norm_num) b.min
 have hs₂:=(Nat.cast_nonneg _).trans b.height
 have hh:=direct_weight (l:=planeX F) (w:=0) ht hc b.order hs₂ hg
  (by linarith only[b.width,hs₁]) (by push_cast;linarith only[hs₂])
 rw[Nat.cast_zero,mul_zero,add_zero] at hh
 exact b.branch.scalar_bill b.prime b.seed hy hl hj hd hs hu (b.small hj hd hl hq)
  hz pk ht hΓ hh b.width
theorem LawBudget.horizontal(b:LawBudget C F Q m n)(hj:J.IsPrime)(hd:dim J=1)
  (hl:C≤J)(hq:Q∈J)(hs:Nonconstant J 3)(hu:Nonconstant J 0)
  (hz:On G s J Γ)(pk:Packet G s t h)(ht:Tuning P h)(hΓ:Γ⊆t)
  (hc:Frame P η)(hg:Plane.fee θ m n≤g)
  (hx:planeX F≤x)(hy:planeY F≤y)(q:Fare P m n g x y k u l):
  reciprocal k*Γ.card≤u*mixed J [axisU]+l*mixed J [frame 1 1]:=by
 have h₀:=mixed_nonneg (proper1 axisU_good) hd.le
 have h₁:=h₀.trans (line_pair_le hd.le)
 cases q with
 | low hx' hy'=>
  exact(b.low_bill hj hd hl hq hs hu hz pk ht hΓ hg (hx.trans hx') (hy.trans hy')).trans
   (le_add_of_nonneg_right (mul_nonneg (by norm_num) h₁))
 | scalar hn _=>
  have hv:planeY F=0:=Nat.eq_zero_of_le_zero
   (by exact_mod_cast b.height.trans_eq hn)
  exact(b.value_bill hj hd hl hq hs hu hz pk ht hΓ hc hg hv).trans
   (le_add_of_nonneg_right (mul_nonneg (by norm_num) h₁))
 | high hn M N hM hN=>
  rcases b.cut.kind with ⟨hv,_,_⟩ | ⟨a,d,hp⟩
  · apply(b.value_bill hj hd hl hq hs hu hz pk ht hΓ hc hg hv).trans
    linarith only[mul_nonneg (sub_nonneg.mpr b.min) h₀,mul_le_mul_of_nonneg_left
     (line_pair_le hd.le) (show 0≤2*n-1 by linarith only[hn])]
  exact b.branch.line_bill b.prime b.seed hl hj hd (hl b.graph) hs hu (b.small hj hd hl hq)
   hz pk ht hΓ hc hg hM hN (b.direct hp b.width b.height b.cut.proper hj hd hl hq)
end
/- IrisGeoDirectSum -/
section
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual Iris71.Height
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open MvPolynomial (aeval)
variable{J C Z₀:Ideal R}{L:List (Ideal R)}{F Q:R}{P:Phase}{s:K}
variable{G:Decoders}{Γ t:Finset K}{h x y:ℕ}{m n g η k u l:ℚ}
def Clear(Z₀:Ideal R)(G:Decoders)(s:K)(Γ:Finset K):Prop:=
 ∀J:Ideal R,J.IsPrime→dim J=1→Z₀≤J→ ¬ Nonconstant J 3→pEquation∈J →
  ∀z∈Γ,atPrime G s J z→Nonconstant J 0∨Nonconstant J 1
theorem Clear.weaken(q:Clear Z₀ G s Γ)(hl:Z₀≤C){Γ':Finset K}(hs:Γ'⊆Γ):
  Clear C G s Γ':=
 fun J hp hd hj hn h z hz=>q J hp hd (hl.trans hj) hn h z (hs hz)
theorem Clear.vertical(q:Clear C G s Γ)(hj:J.IsPrime)(hd:dim J=1)(hl:C≤J)
  (he:pEquation∈J)(hs:¬ Nonconstant J 3)(hz:On G s J Γ):
  (Γ.card:ℚ)≤ mixed J [frame 1 1]:=by
 rcases Γ.eq_empty_or_nonempty with h|⟨z,hz'⟩
 · rw[h,Finset.card_empty,Nat.cast_zero]
   exact mixed_nonneg (proper1 (frame_good ..)) hd.le
 obtain⟨c,hc⟩:=not_forall_not.mp hs
 have eq (a:K) (ha:a∈Γ):point G s a 3=c:=by
  have hh:=hz a ha _ hc
  simpa only[map_sub,MvPolynomial.aeval_X,MvPolynomial.aeval_C,sub_eq_zero,
   Algebra.algebraMap_self_apply] using hh
 have hi:∃i,Nonconstant J i∧MvPolynomial.X i∈frame 1 1:=by
  rcases q J hj hd hl hs he z hz' (hz z hz') with hu|hv
  · exact⟨0,hu,by simpa only[pow_one,pow_zero,mul_one] using!
     (frame_mem (d:=1) (w:=1) (a:=1) (b:=0) (c:=0) Dp Dp)⟩
  exact⟨1,hv,by simpa only[pow_one,pow_zero,mul_one,one_mul] using!
    (frame_mem (d:=1) (w:=1) (a:=0) (b:=1) (c:=0) Dp Dp)⟩
 obtain⟨i,hi,hm⟩:=hi
 apply point_cut hj hd.le (frame_good ..) (hi (point G s z i)) _ (point_injective G s) hz
 · intro a ha
   have hh:a=z:=seed_injective G s ((eq a ha).trans (eq z hz').symm)
   simp[hh]
 apply sub_mem hm
 rw[show MvPolynomial.C _=algebraMap Ω R _ from rfl,Algebra.algebraMap_eq_smul_one]
 exact smul_mem _ _ (frame_good 1 1).1
theorem split_cost(h:Divisor C Q 1 L)(hd:dim C=2)
  (hu:0≤u)(hl:0≤l)(hk:0≤k):
  (L.map (fun J=>u*mixed J [axisU]+l*mixed J [frame 1 1]+k*lineN J)).sum ≤
   u*mixed C [varied Ω Q,axisU]+l*mixed C [varied Ω Q,frame 1 1]+k*mixed C [varied Ω Q,S]:=by
 have he (s:List (Ideal R)):
   (s.map (fun J=>u*mixed J [axisU]+l*mixed J [frame 1 1]+k*lineN J)).sum =
    u*(s.map (fun J=>mixed J [axisU])).sum+l*(s.map (fun J=>mixed J [frame 1 1])).sum+
     k*(s.map (fun J=>mixed J [S])).sum:=by
  induction s with
  | nil=>simp
  | cons a s ih=>
   simp only[List.map_cons,List.sum_cons,ih]
   unfold lineN
   ring
 rw[he]
 have hm {A:System} (ha:Good A):=
  h.globals [A] (varied Ω Q) (proper1 ha) rfl (varied_good _) (varied_var _)
 exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hm axisU_good) hu)
  (mul_le_mul_of_nonneg_left (hm (frame_good ..)) hl)) (mul_le_mul_of_nonneg_left (hm S_good) hk)
theorem reciprocal_eighth(k:ℚ):reciprocal k≤1/8:=
 (show reciprocal k≤10/89 from min_le_left _ _).trans (by norm_num)
theorem LawBudget.sum(b:LawBudget C F Q m n)(hz:On G s C Γ)(pk:Packet G s t h)
  (ht:Tuning P h)(hΓ:Γ⊆t)(hr:Clear C G s Γ)(hc:Frame P η)
  (hg:Plane.fee θ m n≤g)(hx:planeX F≤x)(hy:planeY F≤y)
  (q:Fare P m n g x y k u l):
  reciprocal k*Γ.card≤u*mixed C [varied Ω Q,axisU]+l*mixed C [varied Ω Q,frame 1 1]+
   reciprocal k*mixed C [varied Ω Q,S]:=by
 obtain⟨L,hL⟩:=proper_cut b.prime b.cut.proper (show dim C=1+1 from b.size)
 have h₀:=q.prices b.order ((b.lower.trans b.value).trans ((Dual.slope.le_fee b.order).trans hg))
 have hl₀:=(reciprocal_eighth k).trans h₀.2.2
 have hl₁:=(reciprocal_nn k).trans hl₀
 apply le_trans _ (split_cost hL b.size h₀.2.1 hl₁ (reciprocal_nn k))
 apply div_sum hL b.prime b.size b.cut.proper hz
  (fun z hz'=>b.cut.zeros _ _ _ (hz z hz' _ b.branch.mem)) (reciprocal_nn k)
 intro J hj Γ' hsub h'
 obtain⟨hJ,hl,hf,hj'⟩:=hL.has J hj
 have hu:=mixed_nonneg (proper1 axisU_good) hj'.le
 have hv:=hu.trans (line_pair_le hj'.le)
 have hs:=mul_nonneg (reciprocal_nn k) (lineN_nn hj'.le)
 by_cases h₃:Nonconstant J 3
 · by_cases h₁:Nonconstant J 0
   · exact(b.horizontal hJ hj' hl hf h₃ h₁ h' pk ht (hsub.trans hΓ) hc hg hx hy q).trans
      (le_add_of_nonneg_right hs)
   have hh:=constant_value h' h₁ pk ht (hsub.trans hΓ)
   exact(mul_le_mul_of_nonneg_left (hh.trans (lineN_pos hJ hj' h₃)) (reciprocal_nn k)).trans
    (le_add_of_nonneg_left (add_nonneg (mul_nonneg h₀.2.1 hu) (mul_nonneg hl₁ hv)))
 have hh:=(hr.weaken le_rfl hsub).vertical hJ hj' hl (hl b.graph) h₃ h'
 exact(mul_le_mul hl₀ hh (Nat.cast_nonneg _) hl₁).trans
  ((le_add_of_nonneg_left (mul_nonneg h₀.2.1 hu)).trans (le_add_of_nonneg_right hs))
end
/- IrisGeoDirectCharge -/
section
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable{C:Ideal R}{F Q:R}{P:Phase}{s:K}
variable{G:Decoders}{Γ t:Finset K}{h x y:ℕ}{m n g η k u l a w:ℚ}
local notation "U" => axisU
local notation "B₁" => frame 1 1
local notation "B₂" => frame 2 2
abbrev Measure:=System→ System→ℚ
def row(x y a k u l w:ℚ)(μ:Measure):=
 u*(((y+1)/2)*μ B₂ U+a*μ U S) +
  l*(μ B₂ B₁+(x-1)*μ B₁ B₁+a*μ B₁ S) +
  reciprocal k*(x*μ U S+((y+1)/2)*μ B₂ S+w*μ B₂ S)
def area(C:Ideal R):Measure:=fun A B=>mixed C [A,B]
theorem row_mono{x y:ℚ}{μ ν:Measure}(hx:1≤x)(hy:0≤y)(ha:0≤a)
  (hu:0≤u)(hl:0≤l)(hw:0≤w)
  (hle:∀A B:System,Good A→Good B→μ A B≤ν A B):
  row x y a k u l w μ≤row x y a k u l w ν:=by
 have hx':0≤x:=le_trans (by norm_num) hx
 have hy':0≤(y+1)/2:=by positivity
 have hk:=reciprocal_nn k
 have hz:=sub_nonneg.mpr hx
 unfold row
 gcongr<;>apply hle<;>first | exact axisU_good | exact S_good | exact frame_good ..
theorem row_add{x y:ℚ}(μ ν:Measure):
  row x y a k u l w (fun A B=>μ A B+ν A B)=row x y a k u l w μ+row x y a k u l w ν:=by
 unfold row;ring
theorem row_list{x y:ℚ}(L:List (Ideal R)):
  (L.map (fun C=>row x y a k u l w (area C))).sum =
   row x y a k u l w (fun A B=>(L.map (fun C=>mixed C [A,B])).sum):=by
 induction L with
 | nil=>simp[row]
 | cons C L ih=>
  simp only[List.map_cons,List.sum_cons,ih]
  exact(row_add (area C) (fun A B=>(L.map (fun J=>mixed J [A,B])).sum)).symm
theorem row_vacant{x y:ℚ}(hd:dim C≤2)(hx:1≤x)(hy:0≤y)
  (ha:0≤a)(hu:0≤u)(hl:0≤l)(hw:0≤w):
  l*mixed C [B₂,B₁]+reciprocal k*(w*mixed C [B₂,S])≤row x y a k u l w (area C):=by
 have hx':0≤x:=le_trans (by norm_num) hx
 have hy':0≤(y+1)/2:=by positivity
 have hh:=positive2 hd (frame_good 2 2) axisU_good
 have hz:=positive2 hd axisU_good S_good
 have ht:=positive2 hd (frame_good 1 1) (frame_good 1 1)
 have hs:=positive2 hd (frame_good 1 1) S_good
 have hm:=positive2 hd (frame_good 2 2) S_good
 have hn:=sub_nonneg.mpr hx
 unfold row area
 apply add_le_add
 · exact(mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right (mul_nonneg hn ht)).trans (le_add_of_nonneg_right
     (mul_nonneg ha hs))) hl).trans (le_add_of_nonneg_left (by positivity))
 exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (reciprocal_nn _)
theorem LawBudget.charge(b:LawBudget C F Q m n)(hz:On G s C Γ)(pk:Packet G s t h)
  (ht:Tuning P h)(hΓ:Γ⊆t)(hr:Clear C G s Γ)(hc:Frame P η)
  (hg:Plane.fee θ m n≤g)(hx:planeX F≤x)(hy:planeY F≤y)
  (q:Fare P m n g x y k u l)(ha:(planeA F:ℚ)≤a)(hw:0≤w):
  reciprocal k*Γ.card≤row x y a k u l w (area C):=by
 have h₀:=q.prices b.order ((b.lower.trans b.value).trans ((Dual.slope.le_fee b.order).trans hg))
 apply(b.sum hz pk ht hΓ hr hc hg hx hy q).trans
 apply add_le_add
 · exact add_le_add
    (mul_le_mul_of_nonneg_left (b.cut.upper b.prime b.size.le ha (Nat.cast_le.mpr hy)) h₀.2.1)
    (mul_le_mul_of_nonneg_left (b.cut.second b.size.le ha (Nat.cast_le.mpr hx))
     (le_trans (by norm_num) h₀.2.2))
 exact mul_le_mul_of_nonneg_left ((b.cut.seed b.prime b.size b.seed
  (Nat.cast_le.mpr hx) (Nat.cast_le.mpr hy)).trans (le_add_of_nonneg_right
   (mul_nonneg hw (positive2 b.size.le (frame_good ..) S_good)))) (reciprocal_nn k)
end
/- IrisGeoDirectGraph -/
section
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual Iris71.Height
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable{C Z₀:Ideal R}{L:List (Ideal R)}{A B D:System}{s:K}{G:Decoders}
variable{Γ:Finset K}{x y m n g η k u l a w:ℚ}
def graphArea(Z₀:Ideal R):Measure:=fun A B=>
 p7000*mixed Z₀ [A,B,S]+mixed Z₀ [A,B,T]
theorem rotate3(hd:dim Z₀≤3)(ha:Good A)(hb:Good B)(hc:Good D):
  mixed Z₀ [A,B,D]=mixed Z₀ [B,D,A]:=
 mixed_perm (((proper1 hc).cons hb).cons ha) hd ((List.Perm.swap B A [D]).trans
  ((List.Perm.swap D A []).cons B))
theorem graph_seed(hp:Z₀.IsPrime)(hd:dim Z₀=3)(hs:Nonconstant Z₀ 3)(ha:Good A):
  graphArea Z₀ A S=mixed Z₀ [A,S,T]:=by
 let:Infinite (Generic 1):=Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
 have hm:=generic_dimension slotsS hp (independent_slotsS hp hs)
 rw[hd,Fintype.card_fin] at hm
 have hj:dim (Z₀.map (generic slotsS Ω))≤2:=by omega
 have h₁:=ha.change_system (Generic 1) (generic slotsS Ω)
 have he:=mixed_pow (l:=[liftSystem (Generic 1) (generic slotsS Ω) A])
  (by simpa[ProperList] using h₁) hj (standard_good (Fin 4) (Generic 1)) 0
 rw[pow_zero,Nat.cast_zero,zero_mul] at he
 rw[graphArea,rotate3 hd.le ha S_good S_good,mixed_slotsS hp hs ((proper1 ha).cons S_good)
  (by simp[hd]),List.map_cons,List.map_cons,List.map_nil,S_image,he,mul_zero,zero_add]
theorem graph_bound_aux(N:ℕ)(h:Divisor Z₀ (MvPolynomial.X 3^N-MvPolynomial.X 4) 2 L)
  (hd:dim Z₀=3)(ha:Good A)(hb:Good B):
  (L.map (fun C=>mixed C [A,B])).sum≤N*mixed Z₀ [A,B,S]+mixed Z₀ [A,B,T]:=by
 have hl:=(proper1 hb).cons ha
 have hh:=h.globals [A,B] _ hl rfl ((S_good.pow N).mul T_good) (graph_member N)
 rw[mixed_mul hl hd.le (S_good.pow N) T_good,mixed_pow hl hd.le S_good,
  rotate3 hd.le S_good ha hb,rotate3 hd.le T_good ha hb] at hh
 exact hh
theorem graph_bound(h:Divisor Z₀ pEquation 2 L)(hd:dim Z₀=3)(ha:Good A)(hb:Good B):
  (L.map (fun C=>mixed C [A,B])).sum≤graphArea Z₀ A B:=
 graph_bound_aux p7000 h hd ha hb
theorem graph_span(h:Divisor Z₀ pEquation 2 L)(hp:Z₀.IsPrime)
  (hd:dim Z₀=3)(hi:seedIdeal Z₀= ⊥)(hC:C∈L)(hs:Nonconstant C 3)
  (hn:mixed Z₀ [axisU,S,T]≤n)(hm:mixed Z₀ [frame 2 2,S,T]≤2*m)(ho:n≤ m):
  SpanBudget C m n:=by
 obtain⟨hc,_,he,hd'⟩:=h.has C hC
 have hu {A:System} (ha:Good A):mixed C [A,S]≤ mixed Z₀ [A,S,T]:=by
  rw[←graph_seed hp hd (seed_first hi) ha]
  exact(list_bound (f:=fun J=>mixed J [A,S]) hC (fun J hj=>
   positive2 (h.has J hj).2.2.2.le ha S_good)).trans (graph_bound h hd ha S_good)
 exact⟨hc,hd',hs,he,(hu axisU_good).trans hn,(hu (frame_good ..)).trans hm,ho⟩
theorem graph_charge(h:Divisor Z₀ pEquation 2 L)(hp:Z₀.IsPrime)
  (hd:dim Z₀=3)(hi:seedIdeal Z₀= ⊥)(hz:On G s Z₀ Γ)
  (hx:1≤x)(hy:0≤y)(ha:0≤a)(hu:0≤u)(hl:0≤l)(hw:0≤w)
  (hr:∀C∈L, ∀Γ'⊆Γ,On G s C Γ' →
   reciprocal k*(Γ':Finset K).card≤row x y a k u l w (area C)):
  reciprocal k*Γ.card≤row x y a k u l w (graphArea Z₀):=by
 have hh:=div_sum h hp hd (graph_proper hi) hz (fun z _=>pEquation_zero G s z)
  (reciprocal_nn k) (price:=fun C=>row x y a k u l w (area C)) hr
 rw[row_list] at hh
 exact hh.trans (row_mono hx hy ha hu hl hw (fun _ _ ha hb=>graph_bound h hd ha hb))
end
section
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual
/- IrisGeoDirectIndex -/
section
variable{Z₀:Ideal R}{A B:System}{F:R}{d:ℕ}{m n g:ℚ}
local notation "U" => axisU
local notation "B₁" => frame 1 1
local notation "B₂" => frame 2 2
def indexX(Z₀:Ideal R):=graphArea Z₀ B₂ U
def indexS(Z₀:Ideal R):=(graphArea Z₀ B₂ B₂-indexX Z₀)/2
def depthM(Z₀:Ideal R):=mixed Z₀ [B₂,S,T]/2
def depthN(Z₀:Ideal R):=mixed Z₀ [U,S,T]
def planeHeight(F:R):ℚ:=planeA F+(p7000:ℚ)*planeB F
theorem graph_nn(hd:dim Z₀=3)(ha:Good A)(hb:Good B):
  0≤graphArea Z₀ A B:=add_nonneg
 (mul_nonneg (Nat.cast_nonneg _) (mixed_nonneg (((proper1 S_good).cons hb).cons ha) hd.le))
 (mixed_nonneg (((proper1 T_good).cons hb).cons ha) hd.le)
theorem graph_swap(hd:dim Z₀=3)(ha:Good A)(hb:Good B):
  graphArea Z₀ A B=graphArea Z₀ B A:=by
 rw[graphArea,three_swap hd ha hb S_good,three_swap hd ha hb T_good];rfl
theorem graph_double(hd:dim Z₀=3)(ha:Good A):
  2*graphArea Z₀ B₁ A≤graphArea Z₀ B₂ A:=by
 unfold graphArea
 rw[mul_add,mul_left_comm]
 exact add_le_add (mul_le_mul_of_nonneg_left (jet_index ((proper1 S_good).cons ha) hd.le)
  (Nat.cast_nonneg _)) (jet_index ((proper1 T_good).cons ha) hd.le)
theorem graph_incl(hd:dim Z₀=3)(ha:Good A):
  graphArea Z₀ U A≤graphArea Z₀ B₁ A:=by
 have hu:U≤B₁:=axisU_in.trans (frame_order le_rfl Dp)
 exact add_le_add (mul_le_mul_of_nonneg_left
  (mixed_mono ((proper1 S_good).cons ha) hd.le axisU_good (frame_good ..) hu)
  (Nat.cast_nonneg _)) (mixed_mono ((proper1 T_good).cons ha) hd.le axisU_good (frame_good ..) hu)
theorem graph_jet(hd:dim Z₀=3)(ha:Good A):
  graphArea Z₀ «Y» A = 59128*graphArea Z₀ U A+14448*graphArea Z₀ B₂ A := by
 unfold graphArea
 rw[jet_mixed ((proper1 S_good).cons ha) hd.le,jet_mixed ((proper1 T_good).cons ha) hd.le]
 ring
theorem graph_pair(hd:dim Z₀=3):graphArea Z₀ B₂ B₁≤ indexS Z₀+indexX Z₀/2:=by
 have hh:=graph_double hd (frame_good 2 2)
 rw[graph_swap hd (frame_good 1 1) (frame_good 2 2)] at hh
 unfold indexS
 linarith only[hh]
theorem graph_index(hd:dim Z₀=3):Link.Index (indexS Z₀) (indexX Z₀):=by
 have hx:=graph_incl hd (frame_good 2 2)
 rw[graph_swap hd axisU_good (frame_good 2 2)] at hx
 refine⟨graph_nn hd (frame_good ..) axisU_good,?_⟩
 unfold indexS indexX
 linarith only[hx,graph_double hd (frame_good 2 2)]
theorem graph_price(hd:dim Z₀=3):
  Link.jet θ (indexS Z₀) (indexX Z₀)≤p7000*degreeI Z₀+degreeJ Z₀:=by
 have hh:=graph_jet hd jet_good
 rw[graph_swap hd axisU_good jet_good,graph_swap hd (frame_good 2 2) jet_good,
  graph_jet hd axisU_good,graph_jet hd (frame_good 2 2),graph_swap hd axisU_good (frame_good 2 2)] at hh
 have he : graphArea Z₀ «Y» «Y» / 88024^2 = p7000*degreeI Z₀+degreeJ Z₀ := by
  unfold graphArea degreeI degreeJ;ring
 rw[←he,hh]
 unfold Link.jet Link.c Plane.a θ indexS indexX
 linarith only[graph_nn hd axisU_good axisU_good]
theorem graph_width(hp:Z₀.IsPrime)(hd:dim Z₀=3)(hv:dim (planeIdeal Z₀)=3):
  2*graphArea Z₀ B₁ B₁≤ indexX Z₀:=by
 have hh:=graph_double hd axisU_good
 rw[graph_swap hd (frame_good 1 1) axisU_good,graphArea,
  (plane_widths hp hd hv).1,(plane_widths hp hd hv).2] at hh
 exact hh
theorem graph_height(q:PlaneLaw Z₀ F d):
  graphArea Z₀ B₁ B₁=(d:ℚ)*planeHeight F:=by
 rw[graphArea,q.first,q.second,planeHeight]
 ring
theorem graph_fee(hd:dim Z₀=3):
  Plane.fee θ (depthM Z₀) (depthN Z₀)=degreeG Z₀:=by
 unfold Plane.fee θ depthM depthN degreeG
 rw[jet_mixed seeds_proper hd.le]
 ring
end
/- IrisGeoDirectPlane -/
section
variable{Z₀:Ideal R}{F:R}{d:ℕ}{k u l w:ℚ}
local notation "U" => axisU
local notation "B₁" => frame 1 1
local notation "B₂" => frame 2 2
theorem depth_total(hd:dim Z₀=3)(q:PlaneLaw Z₀ F d):
  (d:ℚ)*planeX F≤depthM Z₀:=by
 unfold depthM
 rw[←q.total]
 linarith only[jet_index seeds_proper hd.le]
theorem depth_value(q:PlaneLaw Z₀ F d):depthN Z₀=(d:ℚ)*planeY F:=q.value
theorem depth_order(hd:dim Z₀=3):
  depthN Z₀≤depthM Z₀:=by
 have ht:U≤B₁:=axisU_in.trans (frame_order le_rfl Dp)
 have hh:=mixed_mono seeds_proper hd.le axisU_good (frame_good ..) ht
 unfold depthN depthM
 linarith only[hh,jet_index seeds_proper hd.le]
theorem depth_width(hd:dim Z₀=3)(q:PlaneLaw Z₀ F d):
  (planeX F:ℚ)≤depthM Z₀:=
 (le_mul_of_one_le_left (Nat.cast_nonneg _) (show(1:ℚ)≤d by exact_mod_cast q.pos)).trans
  (depth_total hd q)
theorem depth_height(q:PlaneLaw Z₀ F d):(planeY F:ℚ)≤depthN Z₀:=by
 rw[depth_value q]
 exact le_mul_of_one_le_left (Nat.cast_nonneg _) (show(1:ℚ)≤d by exact_mod_cast q.pos)
theorem depth_nat(hd:dim Z₀=3):∃M:ℕ,(M:ℚ)=2*depthM Z₀:=by
 have hh:=mixed_nonneg (seeds_proper.cons (frame_good 2 2)) hd.le
 unfold mixed at hh
 have ht:0≤ symbol Z₀ [B₂,S,T]:=by exact_mod_cast hh
 refine⟨(symbol Z₀ [B₂,S,T]).toNat,?_⟩
 unfold depthM mixed
 rw[←Int.cast_natCast,Int.toNat_of_nonneg ht]
 ring
theorem depth_nat'(q:PlaneLaw Z₀ F d):∃N:ℕ,(N:ℚ)=2*depthN Z₀:=by
 refine⟨2*d*planeY F,?_⟩
 rw[depth_value q];push_cast;ring
def extra(x y m n w:ℚ):=x*n+(y+1)*m+2*m*w
theorem row_plane(q:PlaneLaw Z₀ F d)(hp:Z₀.IsPrime)(hd:dim Z₀=3)
  (hi:seedIdeal Z₀= ⊥)(hv:dim (planeIdeal Z₀)=3)(hx:1≤planeX F)
  (hu:0≤u)(hl:0≤l):
  row (planeX F) (planeY F) (planeHeight F) k u l w (graphArea Z₀) ≤
   u*((planeY F+1/2:ℚ)*indexX Z₀)+l*(indexS Z₀+planeX F*indexX Z₀)+
   reciprocal k*extra (planeX F) (planeY F) (depthM Z₀) (depthN Z₀) w:=by
 have hs:=seed_first hi
 have hw:=graph_width hp hd hv
 rw[graph_height q] at hw
 have hₓ:(1:ℚ)≤planeX F:=by exact_mod_cast hx
 have hU:graphArea Z₀ U S=(d:ℚ)*planeY F:=(graph_seed hp hd hs axisU_good).trans q.value
 have hL:graphArea Z₀ B₁ S=(d:ℚ)*planeX F:=(graph_seed hp hd hs (frame_good ..)).trans q.total
 have hM:graphArea Z₀ B₂ S=2*depthM Z₀:=by
  rw[graph_seed hp hd hs (frame_good ..),depthM];ring
 have hv':graphArea Z₀ B₂ U=indexX Z₀:=rfl
 rw[row,hU,hL,hM,hv',graph_height q]
 apply add_le_add
 · apply add_le_add
   · apply mul_le_mul_of_nonneg_left _ hu
     linarith only[mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α:=ℚ) (planeY F))]
   apply mul_le_mul_of_nonneg_left _ hl
   linarith only[graph_pair hd,mul_le_mul_of_nonneg_left hw
    (show 0≤(planeX F:ℚ)-1/2 by linarith only[hₓ])]
 rw[extra,depth_value q]
 exact le_of_eq (by ring)
end
end
end Iris71.Geo.Flow
end
/- IrisGeoDirectArithmetic -/
section
namespace Iris71.Geo.Flow
open Iris71.Dual Plane Link
variable{qx b x y m n g D:ℚ}
theorem high_direct(hi:Index b qx)(hx:x≤ m)(hy:y≤n)
  (ho:n≤ m)(hn:1≤n)(hg:fee θ m n≤g):
  (2*m-2*n)*((y+1/2)*qx)+(2*n-1)*(b+x*qx)≤high θ g*Link.jet θ b qx:=by
 apply le_trans _ (high_bound hi Dual.slope hn ho hg)
 have h₁:=mul_le_mul_of_nonneg_right hx hi.pos
 have h₂:=mul_le_mul_of_nonneg_right hy hi.pos
 linarith only[mul_le_mul_of_nonneg_left h₁ (show 0≤2*n-1 by linarith only[hn]),
  mul_le_mul_of_nonneg_left h₂ (show 0≤2*m-2*n by linarith only[ho]),hi.pos]
theorem scalar_direct(hi:Index b qx)(hx:x≤ m)(hy:y≤0)
  (hm:2≤ m)(hg:fee θ m 0≤g):
  m*((y+1/2)*qx)+(1/8)*(b+x*qx)≤high θ g*Link.jet θ b qx:=by
 have h₁:(1/8)/c θ≤high θ g:=by
  apply le_trans _ ((le_max_left _ _).trans (le_max_left _ _))
  apply div_le_div_of_nonneg_right _ (c_pos Dual.slope).le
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
theorem low_direct(hi:Index b qx)(hx:x≤6)(hy:y≤1)(hd:10≤D):
  (D-1)*((y+1/2)*qx)+(1/8)*(b+x*qx)≤((3*D/2)/a θ)*Link.jet θ b qx:=by
 have h₁:(1/8)/c θ≤(3*D/2)/a θ:=by
  norm_num[θ,a,c];linarith only[hd]
 apply le_trans _ (hi.factor Dual.slope h₁ (le_refl _))
 linarith only[hi.pos,mul_le_mul_of_nonneg_right hx hi.pos,mul_le_mul_of_nonneg_left
  (mul_le_mul_of_nonneg_right hy hi.pos) (show 0≤D-1 by linarith only[hd])]
theorem extra_bound{w:ℚ}(ho:n≤ m)(hx:x≤ m)(hy:y≤ m)
  (hn:0≤n):extra x y m n w≤ m*(2*m+1+2*w):=by
 have hh:=hn.trans ho
 unfold extra
 linarith only[mul_le_mul_of_nonneg_right hx hn,mul_le_mul_of_nonneg_right hy hh,
  mul_le_mul_of_nonneg_left ho hh]
end Iris71.Geo.Flow
end
end
namespace Iris71.Dual
section
open Link Plane Census
/- IrisLinkRate -/
section
def Entry.I(z:Entry):=4*B*(z.H-z.G/2)
def Entry.R(z:Entry):=4*A*(z.J-z.G/2)
def inflate:ℚ:=10003/10000
def ProperBill(P:Phase)(z:Entry):=
 reciprocal (P.L₂*z.G)*z.N*scale≤ inflate*p*z.I*high θ z.G
def LowBill(P:Phase)(z:Entry):=
 reciprocal (P.L₀*lowDegree z.G)*z.N*scale≤ inflate*p*z.I*((3*lowDegree z.G/2)/a θ)
variable{P:Phase}{z:Entry}{x:ℚ}
theorem Charged.I_nn(hc:Charged P z):0≤z.I:=
 mul_nonneg (mul_nonneg (by norm_num) B_pos.le) (sub_nonneg.mpr hc.front)
theorem Charged.R_nn(hc:Charged P z):0≤z.R:=
 mul_nonneg (mul_nonneg (by norm_num) A_pos.le) (sub_nonneg.mpr hc.reverseHalf)
theorem inflate_pos:0< inflate:=by norm_num[inflate]
theorem high_cost{g:ℚ}(hg:0≤g)(hx:g≤x):high θ g≤areaCost x:=by
 have h₀:=hg.trans hx
 have h₁:=pow_le_pow_left₀ hg hx 2
 unfold high areaCost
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
theorem high_rate(hc:Charged P z)(hh:ProperBill P z)(hx:z.G≤x):
  P.properRate x*z.N≤z.H-z.G/2:=by
 have h₀:=reciprocal_anti (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg P.L₂))
 have h₁:=(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₀ hc.samples)
  scale_pos.le).trans hh
 have h₂:=(high_pos slope _).trans_le (high_cost hc.degree hx)
 have h₃:=h₁.trans (mul_le_mul_of_nonneg_left (high_cost hc.degree hx)
  (mul_nonneg (mul_nonneg inflate_pos.le p_pos.le) hc.I_nn))
 have h₄:37247*inflate*p*(4*B)≤ scale:=by norm_num[inflate,p,B,scale]
 unfold Phase.properRate
 rw[div_mul_eq_mul_div]
 apply(div_le_iff₀ h₂).mpr
 apply le_of_mul_le_mul_right _ scale_pos
 unfold Entry.I at h₃
 linarith only[h₃,mul_le_mul_of_nonneg_right h₄
  (mul_nonneg (sub_nonneg.mpr hc.front) h₂.le)]
theorem low_rate(hc:Charged P z)(hh:LowBill P z)(hx:z.G≤x):
  P.lowRate x*z.N≤z.H-z.G/2:=by
 have hd:lowDegree z.G≤lowDegree x:=
  max_le_max le_rfl (mul_le_mul_of_nonneg_left hx (val_nn _))
 have h₀:=reciprocal_anti (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg P.L₀))
 have h₁:=(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₀ hc.samples)
  scale_pos.le).trans hh
 have hd':(3*lowDegree z.G/2)/a θ≤(3*lowDegree x/2)/a θ:=by
  apply div_le_div_of_nonneg_right _ slope.ap.le
  linarith only[hd]
 have h₂:=h₁.trans (mul_le_mul_of_nonneg_left hd'
  (mul_nonneg (mul_nonneg inflate_pos.le p_pos.le) hc.I_nn))
 have h₃:6813*inflate*p*(4*B)*(3/2)≤ scale*a θ:=by
  norm_num[inflate,p,B,a,θ,scale]
 unfold Phase.lowRate
 rw[div_mul_eq_mul_div]
 apply(div_le_iff₀ (lowDegree_pos _)).mpr
 apply le_of_mul_le_mul_right _ (mul_pos scale_pos slope.ap)
 unfold Entry.I at h₂
 rw[←mul_div_assoc] at h₂
 have h₄:=(le_div_iff₀ slope.ap).mp h₂
 linarith only[h₄,mul_le_mul_of_nonneg_right h₃
  (mul_nonneg (sub_nonneg.mpr hc.front) (lowDegree_pos x).le)]
end
/- IrisLinkGraph -/
section
def GraphBill(z:Entry):Prop:=
 z.N*scale≤ inflate*(681/1000*(89/10)*p*z.I*(z.G/a θ)^2 +
  400520*(z.I^3/V^2+z.I^2*z.G*(1/(θ*V)+1/(2*a θ*c θ))))
variable{P:Phase}{z:Entry}{g h x y:ℚ}
theorem graph_cost(hg:0≤g)(hh:0≤h):
  inflate*(681/1000*(89/10)*p*(4*B*h)*(g/a θ)^2 +
   400520*((4*B*h)^3/V^2+(4*B*h)^2*g*(1/(θ*V)+1/(2*a θ*c θ))))
  ≤ graphCost g h*h*scale:=by
 have h₀:inflate*(681/1000*(89/10)*p*(4*B)/(a θ)^2)≤val 216123*scale:=by
  norm_num[inflate,B,p,a,θ,val,unit,Certificate.rat,scale]
 have h₁:inflate*400520*(4*B)^3/V^2≤val 4387*scale:=by
  norm_num[inflate,B,V,val,unit,Certificate.rat,scale]
 have h₂:inflate*400520*(4*B)^2*(1/(θ*V)+1/(2*a θ*c θ))≤val 359*scale:=by
  norm_num[inflate,B,V,θ,c,a,val,unit,Certificate.rat,scale]
 unfold graphCost
 rw[div_pow]
 simp only[div_eq_mul_inv] at h₀ h₁ h₂ ⊢
 linarith only[mul_le_mul_of_nonneg_right h₀ (mul_nonneg (sq_nonneg g) hh),
  mul_le_mul_of_nonneg_right h₁ (pow_nonneg hh 3),
  mul_le_mul_of_nonneg_right h₂ (mul_nonneg hg (sq_nonneg h))]
theorem graph_mono(hg:0≤g)(hh:0≤h)(hx:g≤x)(hy:h≤y):
  graphCost g h≤graphCost x y:=by
 refine add_le_add (add_le_add ?_ ?_) ?_
 · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg hx 2) (val_nn _)
 · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh hy 2) (val_nn _)
 · exact mul_le_mul (mul_le_mul_of_nonneg_left hx (val_nn _)) hy hh
    (mul_nonneg (val_nn _) (hg.trans hx))
theorem GraphBill.price(h:GraphBill z)(hc:Charged P z)(hz:0<z.G)
  (hx:z.G≤x)(hy:z.H-z.G/2≤y):Price z (1/graphCost x y) 0 265:=by
 have hh:=sub_nonneg.mpr hc.front
 have h₀:=h.trans (graph_cost hc.degree hh)
 have h₁:=graph_mono hc.degree hh hx hy
 have h₂:0<graphCost x y:=by
  apply lt_of_lt_of_le _ h₁
  unfold graphCost
  have h₃:=val_pos (show 0<216123 by decide)
  have h₄:=val_nn 4387
  have h₅:=val_nn 359
  positivity
 refine⟨?_,by simpa using hc.reverseHalf,hc.limit⟩
 rw[←le_sub_iff_add_le',div_mul_eq_mul_div]
 apply(div_le_iff₀ h₂).mpr
 apply le_of_mul_le_mul_right _ scale_pos
 linarith only[h₀,mul_le_mul_of_nonneg_right h₁ (mul_nonneg hh scale_pos.le)]
end
/- IrisLinkSleep -/
section
def staticCoefficient:=(4*131222^2+400520)/V^2
def DormantBill(P:Phase)(z:Entry):Prop:=
 ∃M:ℚ,0≤M∧z.N*scale≤(p+1)*z.R*z.G/c θ+M ∧
  M^4*reciprocal (P.L₂*z.G)^3 ≤
   staticCoefficient*((p+1)*z.G^2*z.R/a θ)^3
variable{P:Phase}{z:Entry}{g h x y:ℚ}
theorem dormant_linear(hg:0≤g)(hh:0≤h):
  (p+1)*(4*A*h)*g/c θ≤val 649064*g*h*scale:=by
 have h₀:(p+1)*(4*A)/c θ≤val 649064*scale:=by
  norm_num[p,A,c,θ,val,unit,Certificate.rat,scale]
 simp only[div_eq_mul_inv] at h₀ ⊢
 linarith only[mul_le_mul_of_nonneg_right h₀ (mul_nonneg hg hh)]
theorem dormant_quartic(g:ℚ)(hh:0≤h):
  staticCoefficient*((p+1)*g^2*(4*A*h)/a θ)^3 ≤
   (val 167182*scale)^4*(g^2*h)^3:=by
 have h₀:staticCoefficient*((p+1)*(4*A)/a θ)^3≤(val 167182*scale)^4:=by
  norm_num[staticCoefficient,V,p,A,a,θ,val,unit,Certificate.rat,scale]
 simp only[div_eq_mul_inv] at h₀ ⊢
 linarith only[mul_le_mul_of_nonneg_right h₀ (pow_nonneg (mul_nonneg (sq_nonneg g) hh) 3)]
theorem DormantBill.price(h:DormantBill P z)(hc:Charged P z):
  P.Sleeping z:=by
 obtain⟨M,hm,hN,hM⟩:=h
 intro x hx y hy hu v hv hv'
 have h₀:=sub_nonneg.mpr hc.reverseHalf
 have hx':=hc.degree.trans hx
 have hy':=h₀.trans hy
 have h₁:=mul_le_mul hx hy h₀ hx'
 have h₂:=mul_le_mul (pow_le_pow_left₀ hc.degree hx 2) hy h₀ (sq_nonneg x)
 have h₃:=hM.trans (dormant_quartic z.G h₀)
 have h₄:=reciprocal_anti (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg P.L₂))
 have h₅:=(mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le h₄ 3) (pow_nonneg hm 4)).trans h₃
 have h₆:=h₅.trans (mul_le_mul_of_nonneg_left
  (pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) h₀) h₂ 3) (by positivity))
 rw[div_pow] at hv'
 have h₇:=(div_le_iff₀ (pow_pos hu 3)).mp hv'
 have hv₀:=val_nn 167182
 have hs:=scale_pos
 have h₈:M≤val 167182*v*scale:=by
  by_contra! hlt
  have h₉:=pow_lt_pow_left₀ hlt (by positivity) (show 4≠(0:ℕ) by decide)
  linarith only[h₆,mul_le_mul_of_nonneg_left h₇ (show 0≤(val 167182*scale)^4 by positivity),
   mul_lt_mul_of_pos_right h₉ (pow_pos hu 3)]
 apply le_of_mul_le_mul_right _ hs
 unfold Entry.R at hN
 linarith only[hN,dormant_linear hc.degree h₀,h₈,
  mul_le_mul_of_nonneg_left h₁ (mul_nonneg (val_nn 649064) hs.le)]
end
end
/- IrisSheetAxis -/
section
open Plane
def width(j f:ℚ):=j/f+f/a θ+1
variable{P:Phase}{C:Sheet}{G x y j d t r v E f:ℚ}{z:Entry}
theorem width_room(hxy:y≤x)(hy:1≤y)(hj:0≤j)(hf:f=fee θ x y):
  Room θ x y j (width j f):=by
 have hy':0≤y:=by linarith only[hy]
 have hx:=hy'.trans hxy
 have hp:0<f:=by linarith only[hy,hf,slope.le_fee hxy]
 have h₀:=div_nonneg hj hp.le
 have h₁:f≤f/a θ*a θ:=(div_mul_cancel₀ _ slope.ap.ne').ge
 have h₂:f≤width j f*a θ:=by
  unfold width
  linarith only[h₁,mul_nonneg h₀ slope.ap.le,slope.ap]
 refine⟨slope.horizontal hx hy' (hf.ge.trans h₂),slope.vertical hxy hy' (hf.ge.trans h₂),?_,?_⟩
 · have h₃:area x y≤f/a θ*f:=by
    apply le_of_mul_le_mul_right _ slope.ap
    rw[hf]
    have h₄:=area_le hxy hy
    have h₅:0≤area x y:=hx.trans h₄
    linarith only[area_square θ x y,mul_nonneg h₅ slope.ap.le,
     congrArg (· * fee θ x y) (div_mul_cancel₀ (fee θ x y) slope.ap.ne')]
   rw[←hf]
   unfold width
   linarith only[h₃,hx,hy',hp,div_mul_cancel₀ j hp.ne']
 · intro _
   have h₃:=slope.horizontal hx hy' (hf.ge.trans h₁)
   have h₄:=hf.le.trans (slope.fee_le hxy)
   unfold width
   linarith only[hx,div_mul_cancel₀ j hp.ne',mul_le_mul_of_nonneg_left h₄ h₀,
    mul_le_mul_of_nonneg_right h₃ hx]
theorem Sheet.Reads.axis{tick:ℕ}(h:C.Reads P x y j)(hf:Frame P E)
  (hc:C.Cartesian P E z.t)(ha:Active z r)
  (hxy:y≤x)(hy:1≤y)(hj:0≤j)(hn:j≤C.n)
  (he:f=fee θ x y)(h₆:f/a θ+1≤tick):C.Axis P tick r f:=by
 let D:=(E+2)/(z.t-val 250000)
 let d:=min D (width j f)
 have hd:0<D:=div_pos (by linarith only[hf.positive]) ha.available
 have hp:0<f:=by linarith only[hy,he,slope.le_fee hxy]
 have hw:=width_room hxy hy hj he
 have hv:0<width j f:=by linarith only[hw.horizontal,hxy,hy]
 have ht:d*r≤val P.C:=by
  have h₁:d*r≤D*(z.t-val 250000):=mul_le_mul (min_le_left _ _) ha.2.2 ha.2.1.le hd.le
  unfold D at h₁
  rw[div_mul_cancel₀ _ ha.available.ne'] at h₁
  have h₂:1≤val 101000000:=by norm_num[val,unit,Certificate.rat]
  exact h₁.trans ((le_mul_of_one_le_left (by linarith only[hf.positive]) h₂).trans hf.cart)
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
variable{I:Finset ι}{J:Finset κ}{s:ι→ Sheet}{l:κ→ Curve}
variable{top ρ:ℕ}
theorem ProperBill.price(h:ProperBill P z)(hc:Charged P z):
  ∀x≥z.G,Price z (P.properRate x) 0 265:=by
 intro x hx
 exact⟨by linarith only[high_rate hc h hx],by simpa using hc.reverseHalf,hc.limit⟩
theorem LowBill.price(h:LowBill P z)(hc:Charged P z)
  (ht:z.N≤val top)(hr:val ρ*A*z.I≤B*z.R):
  ∀x≥z.G,Price z (P.lowRate x) (val ρ) (val top):=by
 have h₀:val ρ*(z.H-z.G/2)≤z.J-z.G/2:=by
  apply le_of_mul_le_mul_right _ (mul_pos A_pos B_pos)
  unfold Entry.I Entry.R at hr
  linarith only[hr]
 intro x hx
 have h₁:=low_rate hc h hx
 exact⟨by linarith only[h₁],by
  linarith only[h₀,mul_le_mul_of_nonneg_left h₁ (val_nn ρ)],ht⟩
theorem Allocation.link_proper(h:Allocation P E z I J s l)(hf:Frame P E)
  (hc:Charged P z)(hz:0<z.G)(he:z.family= .full)
  (hb:ProperBill P z)(hs:∀i∈I,val 820000<z.t→(s i).High P z):
  Linked P z:=
 .proper he (hb.price hc) (h.high hf hc hz hs)
theorem Allocation.link_graph(h:Allocation P E z I J s l)(hf:Frame P E)
  (hc:Charged P z)(hz:0<z.G)(he:z.family= .full)
  (hb:GraphBill z)(hs:∀i∈I,val 820000<z.t→(s i).Large P z):
  Linked P z:=
 .graph he (fun _ hx _ hy=>hb.price hc hz hx hy) (h.large hf hc hz hs)
theorem Allocation.link_dormant(h:Allocation P E z I J s l)(hf:Frame P E)
  (hc:Charged P z)(hz:0<z.G)(he:z.family= .full)
  (hb:DormantBill P z)(hs:∀i∈I,val 820000<z.t→(s i).Large P z):
  Linked P z:=
 .dormant he (hb.price hc) (h.large hf hc hz hs)
theorem Allocation.link_low(h:Allocation P E z I J s l)(hf:Frame P E)
  (hc:Charged P z)(hz:0<z.G)(he:LowCase z.family top ρ)
  (hb:LowBill P z)(ht:z.N≤val top)(hr:val ρ*A*z.I≤B*z.R)
  (hs:∀i∈I,val 820000<z.t→(s i).Low P z):
  Linked P z:=
 .low he (hb.price hc ht hr) (h.low hf hc hz hs)
end
end Iris71.Dual
noncomputable section
namespace Iris71.Geo.Flow
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
section
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
/- IrisGeoDirectTrial -/
section
variable{Z₀:Ideal R}{F:R}{d:ℕ}{P:Phase}{z:Entry}{Γ:Finset K}
variable{k u l v:ℚ}
def curveLoss(g:ℚ):ℚ:=550000*(g/θ)^2
def curveRate(m:ℚ):ℚ:=273250*m
structure Trial(P:Phase) (z:Entry) (Z₀:Ideal R) (F:R) (d:ℕ) (Γ:Finset K):Prop where
 parent:Parent Z₀ false
 view:dim (planeIdeal Z₀)=3
 law:PlaneLaw Z₀ F d
 total:1≤planeX F
 active:1≤planeB F
 size:degreeG Z₀=z.G
 left:degreeI Z₀=z.I
 right:degreeJ Z₀=z.R
 cap:z.R≤300000
 usable:z.N=0∨z.N*Census.scale+curveLoss z.G≤Γ.card
 paid:∀k u l:ℚ,Fare P (depthM Z₀) (depthN Z₀) z.G (planeX F) (planeY F) k u l →
  reciprocal k*Γ.card ≤
   row (planeX F) (planeY F) (planeHeight F) k u l (curveRate (depthM Z₀)) (graphArea Z₀)
theorem Trial.factor(q:Trial P z Z₀ F d Γ):
  Link.jet θ (indexS Z₀) (indexX Z₀)≤ inflate*Census.p*z.I:=by
 have hh:=graph_price q.parent.size
 rw[q.left,q.right] at hh
 have hi:=q.law.lowerI q.parent.prime q.parent.size q.view
 rw[q.left] at hi
 have hb:(1:ℚ)≤(d:ℚ)*planeB F:=one_le_mul_of_one_le_of_one_le
  (by exact_mod_cast q.law.pos) (by exact_mod_cast q.active)
 apply hh.trans
 norm_num[p7000,θ,inflate,Census.p] at hi ⊢
 linarith only[q.cap,hi,hb]
theorem depth_global(q:PlaneLaw Z₀ F d)(hd:dim Z₀=3){g:ℚ}
  (hg:degreeG Z₀≤g):depthM Z₀≤g/θ:=by
 apply(le_div_iff₀ Dual.slope.pos).mpr
 have hh:=(graph_fee hd).le.trans hg
 have hn:=(Nat.cast_nonneg _).trans (depth_height q)
 unfold Plane.fee at hh
 linarith only[hh,mul_nonneg (sub_nonneg.mpr Dual.slope.lt.le) hn]
theorem Trial.loss(q:Trial P z Z₀ F d Γ):
  extra (planeX F) (planeY F) (depthM Z₀) (depthN Z₀)
   (curveRate (depthM Z₀))≤curveLoss z.G:=by
 have hx:=depth_width q.parent.size q.law
 have hy:=depth_height q.law
 have ho:=depth_order q.parent.size
 have hm:=(show(1:ℚ)≤planeX F by exact_mod_cast q.total).trans hx
 have hm':=le_trans (by norm_num:(0:ℚ)≤1) hm
 apply(extra_bound ho hx (hy.trans ho) ((Nat.cast_nonneg _).trans hy)).trans
 have hh:=pow_le_pow_left₀ hm' (depth_global q.law q.parent.size q.size.le) 2
 unfold curveRate curveLoss
 linarith only[hh,mul_le_mul_of_nonneg_left hm hm',hm']
theorem Trial.bill(q:Trial P z Z₀ F d Γ)
  (hf:Fare P (depthM Z₀) (depthN Z₀) z.G (planeX F) (planeY F) k u l)(hv:0≤v)
  (hr:u*((planeY F+1/2:ℚ)*indexX Z₀)+l*(indexS Z₀+planeX F*indexX Z₀) ≤
   v*Link.jet θ (indexS Z₀) (indexX Z₀)):
  reciprocal k*z.N*Census.scale≤ inflate*Census.p*z.I*v:=by
 have ho:=depth_order q.parent.size
 have hg:=(graph_fee q.parent.size).trans q.size
 have hn:=(Nat.cast_nonneg _).trans (depth_height q.law)
 have h₀:=hf.prices ho (hn.trans ((Dual.slope.le_fee ho).trans hg.le))
 have hh:=(q.paid k u l hf).trans (row_plane q.law q.parent.prime q.parent.size
  q.parent.seeds q.view q.total h₀.2.1 (by linarith only[h₀.2.2]))
 have hi:=(graph_index q.parent.size).jet_nn Dual.slope
 have ht:=mul_le_mul_of_nonneg_left q.factor hv
 rcases q.usable with he|he
 · rw[he,mul_zero,zero_mul]
   exact mul_nonneg (hi.trans q.factor) hv
 linarith only[hr,ht,hh,mul_le_mul_of_nonneg_left (add_le_add_right q.loss
  (z.N*Census.scale) |>.trans he) (reciprocal_nn k)]
end
/- IrisGeoDirectBill -/
section
variable{Z₀ C:Ideal R}{F:R}{d:ℕ}{P:Phase}{z:Entry}{Γ:Finset K}
theorem Trial.proper(q:Trial P z Z₀ F d Γ)(h:1≤planeY F∨2≤planeX F):
  ProperBill P z:=by
 have hm:=depth_width q.parent.size q.law
 have hn:=depth_height q.law
 have hg:=(graph_fee q.parent.size).trans q.size
 have hi:=graph_index q.parent.size
 by_cases hy:1≤planeY F
 · have hv:1≤depthN Z₀:=le_trans (by exact_mod_cast hy) hn
   obtain⟨M,hM⟩:=depth_nat q.parent.size
   obtain⟨N,hN⟩:=depth_nat' q.law
   exact q.bill (.high hv M N hM hN) (Link.high_pos Dual.slope _).le
    (high_direct hi hm hn (depth_order q.parent.size) hv hg.le)
 have hx:=h.resolve_left hy
 have hy':planeY F=0:=by omega
 have he:depthN Z₀=0:=by rw[depth_value q.law,hy',Nat.cast_zero,mul_zero]
 have hv:2≤depthM Z₀:=le_trans (by exact_mod_cast hx) hm
 rw[he] at hg hn
 exact q.bill (.scalar he hv) (Link.high_pos Dual.slope _).le (scalar_direct hi hm hn hv hg.le)
theorem Trial.low(q:Trial P z Z₀ F d Γ)(hx:planeX F≤6)(hy:planeY F≤1):
  LowBill P z:=by
 have hD:10≤lowDegree z.G:=le_max_left _ _
 have hp:0≤lowDegree z.G:=le_trans (by norm_num) hD
 exact q.bill (.low hx hy) (div_nonneg (by positivity) Dual.slope.ap.le)
  (low_direct (graph_index q.parent.size) (by exact_mod_cast hx) (by exact_mod_cast hy) hD)
def PairFull(C:Ideal R):=
 C.comap (MvPolynomial.rename pairVar:
  MvPolynomial (Fin 2) Ω →ₐ[Ω] R)= ⊥
def Adequate(Z₀ C:Ideal R)(F:R):=
 0<planeY F→ ∃Q N D,Probe Z₀ F Q N D∧Q∉C
theorem law_choice(q:PlaneLaw Z₀ F d)(hp:Parent Z₀ false)(hL:Z₀≤C)
  (hb:SpanBudget C (depthM Z₀) (depthN Z₀))(hg:degreeG Z₀≤3400)
  (ha:planeA F<p7000)(hi:PairFull C)(he:Adequate Z₀ C F):
  ∃H Q,LawBudget C H Q (depthM Z₀) (depthN Z₀)∧planeX H≤planeX F ∧
   planeY H≤planeY F∧(planeA H:ℚ)≤planeHeight F:=by
 obtain⟨H,b⟩:=branch hb.prime hb.size hi
 have hgraph:(MvPolynomial.X 3:R)^p7000-MvPolynomial.X 4∈C:=hb.graph
 obtain⟨h₁,h₂⟩:=b.widths hgraph q hL ha
 have h₃:=b.seed_bound hgraph q hL ha
 have hm:=(depth_global q hp.size hg).trans (show(3400:ℚ)/θ≤20000 by norm_num[θ])
 have hx:=(Nat.cast_le (α:=ℚ) |>.mpr h₁).trans (depth_width hp.size q)
 have hy:=(Nat.cast_le (α:=ℚ) |>.mpr h₂).trans (depth_height q)
 have hx':planeX H<p7000:=by
  exact_mod_cast (hx.trans hm).trans_lt (show(20000:ℚ)<p7000 by norm_num[p7000])
 obtain⟨Q,hQ⟩:=b.choice hb.prime hb.seed hgraph q hL hx' ha he
 refine⟨H,Q,⟨hb,b,hQ,hx,hy,hm⟩,h₁,h₂,?_⟩
 unfold planeHeight
 exact_mod_cast h₃
end
end
section
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height MvPolynomial
/- IrisGeoDirectPencil -/
section
variable{C:Ideal R}{F:R}{i j:Fin 5}
local notation "v" => MvPolynomial.X
local notation "axis" => fun i : Fin 5 => varied Ω (v i : R)
theorem pencil_pos(hp:C.IsPrime)(hd:dim C=2)
  (e:(Fin 3 ⊕ Fin 2) ≃ Fin 5)(hi:independent e C):
  1≤ mixed C [varied Ω (seedPoly e Ω 0),varied Ω (seedPoly e Ω 1)]:=by
 let:Infinite (Generic 2):=Infinite.of_injective _ (algebraMap Ω (Generic 2)).injective
 rw[←mixed_perm (directions_proper (K:=Ω) (seedPoly e Ω))
  (by rw[directions_length,Fintype.card_fin,hd]) (directions_pair (K:=Ω) (seedPoly e Ω))]
 have he:=generic_mixed e (l:=[]) hp hi (by simp[ProperList]) (by simp[hd])
 rw[List.append_nil,List.map_nil] at he
 rw[he]
 exact zero_positive (generic_prime e hp hi).1 (generic_zero e hp hi (by simpa using hd))
theorem pair_positive(hp:C.IsPrime)(hd:dim C=2)(h:PairFull C):
  1≤ mixed C [varied Ω (v 0:R),varied Ω (v 1:R)]:=by
 let e:=slots.trans ((Equiv.swap 3 0).trans (Equiv.swap 4 1))
 have he:independent e C:=by
  rw[independent,seed_eq]
  have hf:(fun j=>e (.inr j))=pairVar:=by funext j;fin_cases j<;>rfl
  rw[hf];exact h
 exact pencil_pos hp hd e he
theorem seed_pencil(hp:C.IsPrime)(hd:dim C=2)(hi:i≤1)
  (h:C.comap (rename ![i,3]:MvPolynomial (Fin 2) Ω →ₐ[Ω] R)= ⊥):
  1≤ mixed C [varied Ω (v i:R),S]:=by
 rw[S_varied]
 have:i=0∨i=1:=by omega
 rcases this with rfl|rfl
 · let e:=slots.trans ((Equiv.swap 3 0).trans (Equiv.swap 4 3))
   have he:independent e C:=by
    rw[independent,seed_eq]
    have hf:(fun j=>e (.inr j))= ![0,3]:=by funext j;fin_cases j<;>rfl
    rw[hf];exact h
   exact pencil_pos hp hd e he
 let e:=slots.trans ((Equiv.swap 3 1).trans (Equiv.swap 4 3))
 have he:independent e C:=by
  rw[independent,seed_eq]
  have hf:(fun j=>e (.inr j))= ![1,3]:=by funext j;fin_cases j<;>rfl
  rw[hf];exact h
 exact pencil_pos hp hd e he
end
/- IrisGeoDirectPower -/
section
variable{C:Ideal R}{i j:Fin 5}{n:ℕ}
local notation "v" => MvPolynomial.X
local notation "Quad" => MvPolynomial (Fin 4) (Generic 1)
theorem pencil_power_aux(hp:C.IsPrime)(hd:dim C=2)(hu:Nonconstant C i)
  (he:v 3^n-v 4∈C)(hn:0<n)(e:(Fin 4 ⊕ Fin 1) ≃ Fin 5)
  (hi:e (.inr 0)=i)(j k:Fin 4)(hj:e (.inl j)=3)(hk:e (.inl k)=4):
  (n:ℚ)*mixed C [varied Ω (v i:R),S]≤ mixed C [varied Ω (v i:R),T]:=by
 let:Infinite (Generic 1):=Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
 let J:=C.map (generic e Ω)
 have h₀:seedPoly e Ω 0=v i:=congrArg v hi
 have h₁:independent e C:=single_independent e hp (by rw[h₀];exact hu)
 have h₂:=generic_dimension e hp h₁
 rw[hd,Fintype.card_fin] at h₂
 have h₃:dim J≤1:=by unfold J;omega
 letI:J.IsPrime:=(generic_prime e hp h₁).1
 let f:=geomPoint J
 have hf (x:Quad):x∈J↔f x=0:=by
  rw[←RingHom.mem_ker]
  exact Iff.of_eq (congrArg (fun I=>x∈I) (ker_geomPoint J).symm)
 have h₄:v j^n-v k∈J:=by
  have hh:=Ideal.mem_map_of_mem (generic e Ω) he
  rw[map_sub,map_pow,←hj,←hk,generic_left,generic_left] at hh
  exact hh
 rw[hf,map_sub,map_pow,sub_eq_zero] at h₄
 have hh (a:Fin 4):
   mixed C [varied Ω (v i:R),varied Ω (v (e (.inl a)):R)] =
    mixed J [varied (Generic 1) (v a:Quad)]:=by
  have hm:=generic_mixed e hp h₁ (proper1 (varied_good (K:=Ω) (v (e (.inl a)):R)))
   (by simp[hd])
  rw[directions_single,h₀,List.cons_append,List.nil_append,List.map_cons,List.map_nil] at hm
  refine hm.trans ?_
  rw[varied,change_span,Set.image_insert_eq,Set.image_singleton,map_one,generic_left]
  rfl
 rw[S_varied,T_varied,←hj,←hk,hh,hh]
 exact power_degree h₃ hf hn h₄
theorem pencil_power(hp:C.IsPrime)(hd:dim C=2)(hu:Nonconstant C i)
  (he:v 3^n-v 4∈C)(hn:0<n)(hi:i≤1):
  (n:ℚ)*mixed C [varied Ω (v i:R),S]≤ mixed C [varied Ω (v i:R),T]:=by
 have:i=0∨i=1:=by omega
 rcases this with rfl|rfl
 · exact pencil_power_aux hp hd hu he hn (slotsT.trans (Equiv.swap 4 0)) rfl 3 0 rfl rfl
 exact pencil_power_aux hp hd hu he hn (slotsT.trans (Equiv.swap 4 1)) rfl 3 1 rfl rfl
end
/- IrisGeoDirectPencilPlane -/
section
variable{C:Ideal R}{F:R}{i j:Fin 5}{n:ℕ}
local notation "v" => MvPolynomial.X
local notation "lens" => (rename ![i,3] : MvPolynomial (Fin 2) Ω →ₐ[Ω] R)
theorem jet_pencil(hi:i≤1):varied Ω (v i:R)≤frame 1 1:=by
 apply Submodule.span_le.mpr
 rintro _ (rfl|hh)
 · exact(frame_good ..).1
 rw[Set.mem_singleton_iff] at hh
 rw[hh]
 have:i=0∨i=1:=by omega
 rcases this with rfl|rfl
 · simpa only[pow_one,pow_zero,mul_one] using!
    (frame_mem (d:=1) (w:=1) (a:=1) (b:=0) (c:=0) Dp Dp)
 simpa only[pow_one,pow_zero,mul_one,one_mul] using!
   (frame_mem (d:=1) (w:=1) (a:=0) (b:=1) (c:=0) Dp Dp)
theorem PairFull.width(h:PairFull C)(hp:C.IsPrime)(hd:dim C=2):
  1≤ mixed C [frame 1 1,frame 1 1]:=by
 let V:=varied Ω (v 1:R)
 have hv:Good V:=varied_good _
 have ht:=mixed_mono (proper1 hv) hd.le axisU_good (frame_good ..) (jet_pencil (by decide:(0:Fin 5)≤1))
 apply(pair_positive hp hd h).trans
 apply ht.trans
 rw[swap2 hd.le (frame_good ..) hv]
 exact mixed_mono (proper1 (frame_good ..)) hd.le hv (frame_good ..) (jet_pencil (by decide:(1:Fin 5)≤1))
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
 have hu:=var_dvd j hh ((map_ne_zero_iff _ (rename_injective _ hinj)).mpr hn)
 rw[hz j hne.symm (by omega)] at hu
 exact(not_le_of_gt h) hu
theorem Branch.lower(b:Branch C F)(hp:C.IsPrime)(hd:dim C=2)
  (hs:Nonconstant C 3)(he:v 3^n-v 4∈C)(hn:0<n):
  (n:ℚ)≤ mixed C [frame 1 1,T]:=by
 have hh (i j:Fin 5) (hi:i≤1) (hj:j≤1) (hne:i≠j)
   (h:0<degreeOf j F):(n:ℚ)≤ mixed C [frame 1 1,T]:=by
  have h₀:=b.independent hi hj hne h
  have h₁:Nonconstant C i:=by
   intro a ha
   have hu:(v 0-MvPolynomial.C a:MvPolynomial (Fin 2) Ω)∈C.comap
     (rename ![i,3]:MvPolynomial (Fin 2) Ω →ₐ[Ω] R):=by
    rw[Ideal.mem_comap,map_sub,rename_X,rename_C];exact ha
   rw[h₀,Ideal.mem_bot] at hu
   have hv:=congrArg (aeval (R:=Ω) (![a+1,0]:Fin 2→Ω)) hu
   simp at hv
  exact(le_mul_of_one_le_right (Nat.cast_nonneg _) (seed_pencil hp hd hi h₀)).trans
   ((pencil_power hp hd h₁ he hn hi).trans (mixed_mono (proper1 T_good) hd.le
    (varied_good _) (frame_good ..) (jet_pencil hi)))
 by_cases hv:planeY F=0
 · exact hh 1 0 Dp Dp Dp (b.value_pos hp hs hv)
 exact hh 0 1 Dp Dp Dp (Nat.pos_of_ne_zero hv)
end
end
end Iris71.Geo.Flow
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasCoarse71 -/
section
set_option maxHeartbeats 1250000
section
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
section
open Finset Koala73.Geometry
open scoped Classical
variable{σ K τ F ι:Type} [Field K][Field F][Algebra K F][Fintype σ][Fintype τ]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
variable{J P:Ideal (MvPolynomial τ F)}
variable{D E:Submodule F (MvPolynomial τ F)}
variable{n m r j t:ℕ}
variable{U:Finset ι}{T:ι→JetTest τ F}
variable{v:ℕ→ι→ℚ}{c b:ℕ→ℚ}{d:ℕ→ℕ}
variable{Λ W:ℚ}{N:Net K σ}{π:MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable{z:ι→ℚ}{low:ι→ℕ→ℚ}
variable{q:ι→ℚ}{k:ι→ℕ}{a x:ℚ}{y:ℕ→ℚ}{l:ℕ}
variable{L:ι→Ideal (MvPolynomial τ F)}
variable {u S s «Z» B₀ R : ℚ} {κ : Type} [Fintype κ] {e : (Fin 3 ⊕ κ) ≃ τ}
variable{lim:κ→ℕ}{ℓ:ι→ℚ}
variable[Infinite F]
section
theorem Clocked.parent_bound(H:Clocked N π D Λ)(ht:t≤N.T)
  (p : Stage D (panel N π t) ⊥ 4 d) (he : (t:ℚ)/Λ = «Z»+u)
  (hu:0<u)(hs:0<s)
  (hn:∀i∈U, ∀k∈U,L i≤L k→i=k)
  (hh : ∀ i ∈ U, Site N π D Λ (d 0) 4 (L i) (z i) (q i) 2 (parentFloor («Z»+u) «Z» s))
  (hz : ∀ i ∈ U, «Z» ≤ z i) :
  Iris71.parentDebit U q z («Z»+u) («Z»+s) ≤ stream (fee4 (clip u s) 0 0 u s) 4 (ratio d) := by
 let U' := U.filter (fun i => z i < min («Z»+u) («Z»+s))
 have hl:U'⊆U:=filter_subset _ _
 have hx (i) (hi : i ∈ U') : z i < «Z»+u ∧ z i < «Z»+s := lt_min_iff.mp (mem_filter.mp hi).2
 have h₁ := H.sum (L:=L) (U:=U') (low:=fun _ => parentFloor («Z»+u) «Z» s) (k:=fun _ => 2)
  ht p he (fun i hi j hj=>hn i (hl hi) j (hl hj)) (fun i hi=>hh i (hl hi))
  (by
   intro i hi j hj hk
   interval_cases j
   · exact(hx i hi).2.le
   exact(hx i hi).1.le)
  (by intros;exact le_rfl) (run4_pos (clip_pos hu hs).le le_rfl le_rfl u s)
  (fun i hi=>parent_shift hu (hz i (hl hi)) (hx i hi).1 s)
 apply le_of_eq_of_le _ h₁
 unfold Iris71.parentDebit
 refine(sum_subset hl ?_).symm.trans (sum_congr rfl ?_)
 · intro i hi ho
   have he : min («Z»+u) («Z»+s) ≤ z i := le_of_not_gt (fun h => ho (mem_filter.mpr ⟨hi,h⟩))
   rw[max_eq_left (sub_nonpos.mpr he),mul_zero,mul_zero]
 intro i hi
 rw[parent_rise,max_eq_right (sub_nonneg.mpr (hx i hi).1.le),
  max_eq_right (sub_nonneg.mpr (mem_filter.mp hi).2.le)]
theorem Clocked.parent_layer(H:Clocked N π (paddedBox e F lim) Λ)(ht:t≤N.T)
  (p:LayerData e lim (liftSystem F π (N.V t)) 4 R d)
  (he : (t:ℚ)/Λ = a) (hu : «Z» < a) (hs : 0 < s) (hS : 0 < S)
  (hn:∀i∈U, ∀k∈U,L i≤L k→i=k)
  (hh : ∀ i ∈ U, Site N π (paddedBox e F lim) Λ (d 0) 4 (L i) (z i) (q i/S) 2 (parentFloor a «Z» s))
  (hz : ∀ i ∈ U, «Z» ≤ z i) :
  Iris71.parentDebit U q z a («Z»+s) ≤ S *
   (if a-«Z» ≤ s then p.four.r₁ - p.four.r₂ else
    (1-p.four.r₁)+(s/(a-«Z»))*(p.four.r₁-p.four.r₂)) := by
 have ha : (t:ℚ)/Λ = «Z»+(a-«Z») := by rw [he];ring
 have hh':=H.parent_bound (q:=fun i=>q i/S) ht p.stage ha (sub_pos.mpr hu) hs hn
  (by simpa only[add_sub_cancel] using hh) hz
 rw[add_sub_cancel,p.stream_parents (sub_pos.mpr hu)] at hh'
 rw[mul_comm S,←div_le_iff₀ hS]
 unfold Iris71.parentDebit at hh' ⊢
 rw[div_eq_mul_inv,sum_mul]
 refine le_of_eq_of_le (Finset.sum_congr rfl ?_) hh'
 intro i _
 ring
end
/- AtlasPressure71 -/
section
def baseTime («Z» B₀ : ℚ) (k : ℕ) := if k = 0 then «Z»-B₀ else «Z»
def share(B₀:ℚ)(k:ℕ)(r q:ℚ):=if k=0 then (r+B₀)*B₀*q else r*q
theorem share_nn(hb:0≤B₀)(hl:0≤u)(hq:0≤x)(n:ℕ):
  0≤ share B₀ n u x:=by unfold share;split<;>positivity
theorem share_cost (k : ℕ) (hk : k ≤ 1) («Z» : ℚ) (hu : 0 < u) (hs : 0 < s) (hb : 0 ≤ B₀)
  (hl:0≤x)(hr:x≤Iris71.childCap s)(hq:0≤a):
  share B₀ k x a*u*min u s*min u (Iris71.childCap s)/Iris71.childCap s ≤
   rise («Z»+u) (baseTime «Z» B₀ k) (childFloor («Z»+u) «Z» s x) a k 4 := by
 interval_cases k
 · simp only[share,baseTime,ite_true]
   rw[curve_rise hu]
   exact Iris71.charge_curve hu.le hs hl hr hb hq
 simp only[share,baseTime,one_ne_zero,ite_false,surface_rise]
 exact Iris71.charge_surface hu.le hs hl hr hq
theorem Clocked.child_bound(H:Clocked N π D Λ)(ht:t≤N.T)
  (p : Stage D (panel N π t) ⊥ 4 d) (he : (t:ℚ)/Λ = «Z»+u)
  (hu:0<u)(hs:0<s)(hb:0≤B₀)
  (hn:∀i∈U, ∀k∈U,L i≤L k→i=k)
  (hh : ∀ i ∈ U, Site N π D Λ (d 0) 4 (L i) (baseTime «Z» B₀ (k i)) (q i) (k i)
   (childFloor («Z»+u) «Z» s (ℓ i)))
  (hk:∀i∈U,k i≤1)(hl:∀i∈U,0≤ℓ i)(hr:∀i∈U,ℓ i≤Iris71.childCap s):
  (∑i∈U,share B₀ (k i) (ℓ i) (q i))*u*min u s*min u (Iris71.childCap s)/Iris71.childCap s≤ stream (endFee u s B₀) 4 (ratio d):=by
 have hz (i : ι) : «Z»-B₀ ≤ baseTime «Z» B₀ (k i) ∧ baseTime «Z» B₀ (k i) ≤ «Z» := by
  unfold baseTime;split<;>constructor<;>linarith
 have hh':=H.sum ht p he hn hh
  (by
   intro i hi j hj _
   apply(hz i).2.trans
   have:=hl i hi
   interval_cases j<;>simp[childFloor]<;>linarith)
  (by intro i _;exact le_rfl) (end_factors hu hs hb)
  (fun i hi=>child_shift hu hs (hz i).1 (hz i).2 (hk i hi) (hr i hi))
 apply le_trans _ hh'
 rw[div_eq_mul_inv,sum_mul,sum_mul,sum_mul,sum_mul]
 exact sum_le_sum fun i hi=>by
  rw[←div_eq_mul_inv]
  exact share_cost _ (hk _ hi) «Z» hu hs hb (hl i hi) (hr i hi) (hh i hi).nonneg
theorem Clocked.child_layer(H:Clocked N π (paddedBox e F lim) Λ)(ht:t≤N.T)
  (p:LayerData e lim (liftSystem F π (N.V t)) 4 R d)
  (he : (t:ℚ)/Λ = a) (hu : «Z» < a) (hs : 0 < s) (hb : 0 ≤ B₀)
  (hn:∀i∈U, ∀k∈U,L i≤L k→i=k)
  (hh : ∀ i ∈ U, Site N π (paddedBox e F lim) Λ (d 0) 4 (L i) (baseTime «Z» B₀ (k i))
   (q i) (k i) (childFloor a «Z» s (ℓ i)))
  (hk:∀i∈U,k i≤1)(hl:∀i∈U,0≤ℓ i)(hr:∀i∈U,ℓ i≤Iris71.childCap s):
  Iris71.PressureAt R (a-«Z») s B₀ (∑ i ∈ U, share B₀ (k i) (ℓ i) (q i)) := by
 have ha : (t:ℚ)/Λ = «Z»+(a-«Z») := by rw [he];ring
 have hh':=H.child_bound (ℓ:=ℓ) (k:=k) (q:=q) ht p.stage ha (sub_pos.mpr hu) hs hb hn
  (by simpa only[add_sub_cancel] using hh) hk hl hr
 rw[p.stream_terminal (sub_pos.mpr hu) hb] at hh'
 exact⟨p.four,hh'⟩
end
end
/- AtlasTandem71 -/
section
open Finset
open scoped Classical
variable{f g:ℕ→ℤ}{a b:ℤ}{n:ℕ}
theorem diff_affine(f:ℕ→ℤ)(a b:ℤ)(d m:ℕ):
  (diff^[d+1] fun i:ℕ=>((i:ℤ)*a+b)*f i) m =
   ((m:ℤ)*a+b)*(diff^[d+1] f m)+(d+1:ℤ)*a*(diff^[d] f (m+1)):=by
 induction d generalizing m with
 | zero=>
  simp only[Function.iterate_succ_apply',Function.iterate_zero_apply,diff,Nat.cast_add,Nat.cast_one]
  ring
 | succ d ih=>
  rw[Function.iterate_succ_apply',diff,ih,ih]
  simp only[Function.iterate_succ_apply',diff,Nat.cast_succ]
  ring
theorem coeff_affine(h:Coeff f n a)(x y:ℤ):
  Coeff (fun i:ℕ=>(i*x+y)*f i) (n+1) ((n+1:ℤ)*x*a):=by
 obtain⟨k,hk⟩:=h
 refine⟨k,?_⟩
 intro m hm
 rw[diff_affine,Function.iterate_succ_apply',diff,hk m hm,hk (m+1) (by omega)]
 ring
theorem coeff_plus(h:Coeff f n a)(h':Coeff g n b):
  Coeff (fun i=>f i+g i) n (a+b):=by
 have he (d i:ℕ):(diff^[d] fun i=>f i+g i) i=diff^[d] f i+diff^[d] g i:=by
  induction d generalizing i with
  | zero=>rfl
  | succ d ih=>simp only[Function.iterate_succ_apply',diff,ih];ring
 obtain⟨u,hu⟩:=h
 obtain⟨v,hv⟩:=h'
 exact⟨u+v,fun i hi=>by rw[he,hu _ (by omega),hv _ (by omega)]⟩
structure Tandem(f g:ℕ→ℤ) (n:ℕ) (a b:ℤ):Prop where
 top:Coeff f (n+1) (((n+1).factorial:ℤ)*a)
 lower:Coeff (fun i=>f i-g i) n ((n.factorial:ℤ)*b)
theorem Tandem.start(x z:ℤ):
  Tandem (fun i=>i*x+1) (fun i=>i*x+1-z) 0 x z:=by
 constructor
 · refine⟨0,fun m _=> ?_⟩
   simp[diff];ring
 · refine⟨0,fun m _=> ?_⟩
   simp
theorem Tandem.step(h:Tandem f g n a b)(x z:ℤ):
  Tandem (fun i=>(i*x+1)*f i) (fun i=>(i*x+1-z)*g i)
   (n+1) (x*a) (x*b+z*a):=by
 constructor
 · convert coeff_affine h.top x 1 using 1
   rw[Nat.factorial_succ (n+1)]
   push_cast;ring
 · have he:(fun i=>(i*x+1)*f i-(i*x+1-z)*g i) =
     (fun i=>(i*x+(1-z))*(f i-g i)+z*f i):=by funext i;ring
   rw[he]
   convert coeff_plus (coeff_affine h.lower x (1-z)) (scale_coeff h.top z) using 1
   rw[Nat.factorial_succ n];push_cast;ring
def jetCoef(x y:ℕ):ℤ:=14448^2*(2*x-y)+2*14448*73576*y
theorem Tandem.jets(x y:ℕ):
  Tandem (fun q=>(q*14448+1:ℤ)^2*(q*73576+1))
   (fun q=>(q*14448+1-y:ℤ)^2*(q*73576+1-2*x+y)) 2 (14448^2*73576) (jetCoef x y):=by
 have h:=((Tandem.start 73576 (2*x-y)).step 14448 y).step 14448 y
 convert h using 1<;>first | funext i;ring | unfold jetCoef;ring | ring
theorem Tandem.none(A:Fin 0→ℕ)(x y:ℕ)(z:Fin 0→ℕ):
  Coeff (tariffPoly A x y z) 2 (2*jetCoef x y):=by
 unfold tariffPoly
 simpa[Nat.factorial] using (Tandem.jets x y).lower
theorem Tandem.one(A:Fin 1→ℕ)(x y:ℕ)(z:Fin 1→ℕ):
  Coeff (tariffPoly A x y z) 3
   (6*(((A 0:ℤ)+1)*jetCoef x y+2*z 0*(14448^2*73576))):=by
 have hh:=((Tandem.jets x y).step ((A 0:ℤ)+1) (2*z 0)).lower
 convert hh using 1
 · funext q
   simp only[tariffPoly,Fin.prod_univ_one]
   ring
 · norm_num[Nat.factorial]
theorem Tandem.two(A:Fin 2→ℕ)(x y:ℕ)(z:Fin 2→ℕ):
  Coeff (tariffPoly A x y z) 4
   (24*(((A 1:ℤ)+1)*(((A 0:ℤ)+1)*jetCoef x y+2*z 0*(14448^2*73576)) +
    2*z 1*(((A 0:ℤ)+1)*(14448^2*73576)))):=by
 have hh:=(((Tandem.jets x y).step ((A 0:ℤ)+1) (2*z 0)).step
  ((A 1:ℤ)+1) (2*z 1)).lower
 convert hh using 1
 · funext q
   simp only[tariffPoly,Fin.prod_univ_two]
   ring
 · norm_num[Nat.factorial]
end
end Atlas71.Multi
end
end
/- AtlasRate71 -/
section
set_option maxRecDepth 8000
noncomputable section
namespace Atlas71.Multi
open Finset Iris71
open scoped Classical
variable{ι:Type}{U:Finset ι}{W b cost a val:ι→ℚ}
variable {G V D C y H «Y» : ℚ}
def charge(G V D C W:ℚ):ℚ:=W*D/(G*V*(C*88024)^2)
def normalized(y D:ℚ):ℚ:=y*88024/D
theorem charge_positive(hG:0<G)(hV:0<V)(hD:0<D)(hC:0<C)
  {w:ℚ}(hw:0≤w):0≤charge G V D C w:=by unfold charge;positivity
theorem cost_normal(hG:0<G)(hV:0<V)(hD:0<D)(hC:0<C)
  (hv:∀i∈U,charge G V D C (W i)*b i≤val i)
  (ha:∀i∈U,0≤a i)
  (ht:D*(∑i∈U,a i*val i)≤y^2):
  (∑i∈U,W i*(a i*b i/C^2))≤G*V*normalized y D^2:=by
 let m:=G*V*88024^2/D
 have he:G*V*normalized y D^2=m*(y^2/D):=by
  unfold m normalized
  field_simp
 rw[he]
 refine le_trans ?_ (mul_le_mul_of_nonneg_left
  ((le_div_iff₀ hD).mpr (by rw[mul_comm];exact ht)) (by unfold m;positivity))
 rw[Finset.mul_sum]
 refine Finset.sum_le_sum fun i hi=> ?_
 have hh:=mul_le_mul_of_nonneg_left (hv i hi)
  (mul_nonneg (show 0≤ m by unfold m;positivity) (ha i hi))
 simp only[mul_assoc] at hh
 refine(le_of_eq ?_).trans hh
 unfold m charge
 field_simp
theorem factor_normal(hG:0<G)(hV:0<V)(hD:0<D)(hC:0<C)
  (hv:∀i∈U,charge G V D C (W i)*b i≤val i)
  (ha:∀i∈U,0≤a i)
  (ht:D*(∑i∈U,a i*val i)≤y^2)
  (hd : «Y» ≤ normalized y D)
  (hq:∀i∈U,cost i*(cost i-C)≤a i*b i)
  (hl : ∀ i ∈ U, cost i / C ≤ normalized y D / «Y» ∨
   (G*C)*(cost i-C)≤a i*b i):
  FactorBill U W (fun i=>cost i/C) (fun i=>a i*b i/C^2)
   G V (normalized y D) «Y» := by
 refine⟨hd,?_,?_,cost_normal hG hV hD hC hv ha ht⟩
 · intro i hi
   rw[le_div_iff₀ (sq_pos_of_pos hC)]
   refine(le_of_eq ?_).trans (hq i hi)
   field_simp
 · intro i hi
   exact(hl i hi).imp_right fun h=>(le_div_iff₀ (sq_pos_of_pos hC)).mpr
    ((le_of_eq (by field_simp)).trans h)
theorem partial_cost{a b C:ℕ}{v:ℚ}(h:(a:ℚ)*((a-C:ℕ):ℚ)≤v*b):
  (a:ℚ)*((a:ℚ)-C)≤v*b:=by
 refine(mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)).trans h
 rw[sub_le_iff_le_add]
 exact_mod_cast (show a≤a-C+C by omega)
theorem price_normal{k:ℕ}{q:ℕ→ℚ}
  (hD:0<D)(h:(∑i∈range k,q i)+H≤D):
  (∑i∈range k,1/88024*normalized (q i) D)≤1-H/D:=by
 simp only[normalized,div_eq_mul_inv,←Finset.mul_sum,←Finset.sum_mul]
 field_simp
 linarith
theorem square_normal {«X» «Z» : ℚ}
  (hG:0<G)(hV:0<V)(hD:0<D)(hC:0<C)
  (hw:∀i∈U,0≤W i)
  (hv:∀i∈U,a i≤cost i/(C*88024))
  (hn:∀i∈U,0≤a i)
  (h:(∑i∈U,charge G V D C (W i)*cost i^2)≤H)
  (hb : D * (H + «Z») ≤ «X» ^ 2) :
  (∑ i ∈ U, W i * a i ^ 2) ≤ G*V*((«X»/D)^2-«Z»/D) := by
 have hm:0≤G*V/D:=by positivity
 have hh : H ≤ «X»^2/D-«Z» := by
  rw[le_sub_iff_add_le,le_div_iff₀ hD,mul_comm]
  exact hb
 have he : G*V*((«X»/D)^2-«Z»/D) = G*V/D*(«X»^2/D-«Z») := by field_simp
 rw[he]
 refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.trans hh) hm)
 rw[Finset.mul_sum]
 refine Finset.sum_le_sum fun i hi=> ?_
 refine(mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hn _ hi) (hv _ hi) 2) (hw _ hi)).trans_eq ?_
 unfold charge
 field_simp
theorem cost_le_normal{k:ℕ}{q:ℕ→ℕ}{a t z:ℕ}{v l:ℚ}(hC:0<C)
  (he:(∑i∈range k,q i)=a)(hv:v≤t/(C*88024))(hl:z/(C*88024)≤l):
  max 0 (v-l-∑i∈range k,1/88024*((q i:ℚ)/C))≤((t-z-a:ℕ):ℚ)/(C*88024):=by
 have hpos:0<C*88024:=by positivity
 refine max_le (by positivity) ?_
 have hs:(∑i∈range k,1/88024*((q i:ℚ)/C))=(a:ℚ)/(C*88024):=by
  rw[←he,Nat.cast_sum]
  simp only[div_eq_mul_inv,←Finset.mul_sum,←Finset.sum_mul]
  field_simp
 rw[hs]
 refine(sub_le_sub (sub_le_sub hv hl) le_rfl).trans ?_
 rw[←sub_div,←sub_div,div_le_div_iff_of_pos_right hpos,sub_le_iff_le_add,sub_le_iff_le_add]
 exact_mod_cast (show t≤t-z-a+a+z by omega)
end Atlas71.Multi
end
end
/- AtlasUnit71 -/
section
set_option maxRecDepth 13000
noncomputable section
namespace Atlas71.Multi
open Module Finset MvPolynomial Koala73.Geometry
open scoped Classical Pointwise
universe uK
variable{σ ι K:Type} [Field K][Fintype σ]
local notation "R" => MvPolynomial σ K
variable{M N:Submodule K (MvPolynomial σ K)}{f g:MvPolynomial σ K}
variable(E:(Fin 3 ⊕ ι) ≃ σ){D w m:ℕ}{A:ι→ℕ}
variable[Fintype ι][Infinite K]{L:Type} [Field L][Algebra K L]
variable{φ:MvPolynomial σ K →ₐ[K] L}{n:ℕ}
theorem tariff_match{s:ℤ}(A:ι→ℕ)(hf:f≠0)(hd:Fintype.card σ=n+1)
  (ht:Coeff (tariffPoly A (wt (jetF E) f) (wt (idxF E) f)
   (fun i=>wt (seedF E i) f)) n s):
  2*price E (paddedBox E K A) n f=s:=by
 rw[←price_double E _ hf hd]
 obtain⟨k,hk⟩:=tariff_formula E A hf
 have h:=price_coeff E A (pow_ne_zero 2 hf) hd
 have he:=le_antisymm (h.compare ht ⟨k,fun i hi=>(hk i hi).le⟩)
  (ht.compare h ⟨k,fun i hi=>(hk i hi).ge⟩)
 unfold price mixed;rw[he]
def jetArea(x y:ℕ):ℚ:=(jetCoef x y:ℚ)/88024^2
def spaceVolume:ℚ:=92151602049024/682029720077824
def spaceMass(d:ℕ){κ:Type} [Fintype κ](A:κ→ℕ):=
 d.factorial*(14448^2*73576*∏i,(A i+1))
theorem area_formula(x y:ℕ):
  jetArea x y=2*14448^2/88024^2*x+14448*(2*73576-14448)/88024^2*y:=by
 unfold jetArea jetCoef
 push_cast
 ring
theorem area_pos(x y:ℕ):0≤jetArea x y:=by
 rw[area_formula];exact add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
  (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
theorem unit3{E:(Fin 3 ⊕ Fin 0) ≃ σ}(A:Fin 0→ℕ)(hf:f≠0):
  normalized (price E (paddedBox E K A) 2 f) (spaceMass 3 A) =
   jetArea (wt (jetF E) f) (wt (idxF E) f)/spaceVolume:=by
 have hd:Fintype.card σ=2+1:=by rw[←Fintype.card_congr E];simp
 have h:=tariff_match E A hf hd (Tandem.none _ _ _ _)
 rw[Int.cast_mul,Int.cast_ofNat] at h
 have he:=mul_left_cancel₀ (by norm_num:(2:ℚ)≠0) h
 rw[he]
 norm_num[normalized,spaceMass,jetArea,spaceVolume,Nat.factorial]
 ring
theorem unit4{E:(Fin 3 ⊕ Fin 1) ≃ σ}(A:Fin 1→ℕ)(hf:f≠0):
  normalized (price E (paddedBox E K A) 3 f) (spaceMass 4 A) =
   3/4*(jetArea (wt (jetF E) f) (wt (idxF E) f)/spaceVolume) +
   (wt (seedF E 0) f:ℚ)*88024/(4*((A 0:ℚ)+1)):=by
 have hd:Fintype.card σ=3+1:=by rw[←Fintype.card_congr E];simp
 have h:=tariff_match E A hf hd (Tandem.one _ _ _ _)
 push_cast at h
 rw[show price E (paddedBox E K A) 3 f=_ from (eq_div_iff (by norm_num:(2:ℚ)≠0)).mpr
  ((mul_comm _ _).trans h)]
 simp only[normalized,spaceMass,Fin.prod_univ_one,jetArea,spaceVolume,Nat.factorial]
 push_cast
 field_simp
 ring
theorem unit5{E:(Fin 3 ⊕ Fin 2) ≃ σ}(A:Fin 2→ℕ)(hf:f≠0):
  normalized (price E (paddedBox E K A) 4 f) (spaceMass 5 A) =
   3/5*(jetArea (wt (jetF E) f) (wt (idxF E) f)/spaceVolume) +
   (wt (seedF E 0) f:ℚ)*88024/(5*((A 0:ℚ)+1)) +
   (wt (seedF E 1) f:ℚ)*88024/(5*((A 1:ℚ)+1)):=by
 have hd:Fintype.card σ=4+1:=by rw[←Fintype.card_congr E];simp
 have h:=tariff_match E A hf hd (Tandem.two _ _ _ _)
 push_cast at h
 rw[show price E (paddedBox E K A) 4 f=_ from (eq_div_iff (by norm_num:(2:ℚ)≠0)).mpr
  ((mul_comm _ _).trans h)]
 simp only[normalized,spaceMass,Fin.prod_univ_two,jetArea,spaceVolume,Nat.factorial]
 push_cast
 field_simp
 ring
end Atlas71.Multi
end
end
/- AtlasFocus71 -/
section
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Koala73.Geometry
open scoped Classical
variable{σ K τ F ι:Type} [Field K][Field F][Algebra K F][Fintype σ][Fintype τ]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
variable{J P:Ideal (MvPolynomial τ F)}
variable{D E:Submodule F (MvPolynomial τ F)}
variable{n m r j t:ℕ}
variable{U:Finset ι}{T:ι→JetTest τ F}
variable{v:ℕ→ι→ℚ}{c b:ℕ→ℚ}{d:ℕ→ℕ}
variable{Λ W:ℚ}{N:Net K σ}{π:MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable{z:ι→ℚ}{low:ι→ℕ→ℚ}
variable{q:ι→ℚ}{k:ι→ℕ}{a x:ℚ}{y:ℕ→ℚ}{l:ℕ}
variable{L:ι→Ideal (MvPolynomial τ F)}
variable {u S s «Z» B₀ R : ℚ} {κ : Type} [Fintype κ] {e : (Fin 3 ⊕ κ) ≃ τ}
variable{lim:κ→ℕ}{ℓ:ι→ℚ}
variable[Infinite F]
variable{μ:ℚ}{rows:Iris71.Layers μ}
structure Focus(N:Net K σ) (π:A →ₐ[K] B) (e:(Fin 3 ⊕ κ) ≃ τ) (lim:κ→ℕ)
  (Λ:ℚ)(n:ℕ){μ:ℚ}(rows:Iris71.Layers μ):Prop where
 clock:Clocked N π (paddedBox e F lim) Λ
 layer:∀i<rows.n,0<rows.R i→ ∃t d,t≤N.T∧(t:ℚ)/Λ=rows.level i ∧
  LayerData e lim (liftSystem F π (N.V t)) n (rows.R i) d
theorem Focus.pressure(p:Focus N π e lim Λ 4 rows)(hs:0<s)(hb:0≤B₀)
  (hn:∀i∈U, ∀k∈U,L i≤L k→i=k)
  (hh:∀i∈U, ∀a,Site N π (paddedBox e F lim) Λ (spaceMass 4 lim) 4 (L i)
   (baseTime «Z» B₀ (k i)) (q i) (k i) (childFloor a «Z» s (ℓ i)))
  (hk:∀i∈U,k i≤1)(hl:∀i∈U,0≤ℓ i)(hr:∀i∈U,ℓ i≤Iris71.childCap s):
  Iris71.Pressure rows «Z» s B₀ (∑ i ∈ U, share B₀ (k i) (ℓ i) (q i)) := by
 intro i hi hr' hv
 obtain⟨t,d,ht,he,hd⟩:=p.layer i hi hr'
 apply p.clock.child_layer ht hd he hv hs hb hn _ hk hl hr
 intro j hj
 rw[hd.volume]
 exact hh j hj _
theorem Focus.coarse (p : Focus N π e lim Λ 4 rows) (hs : 0 < s) (hz : 0 ≤ «Z») (hS : 0 < S)
  (hn:∀i∈U, ∀k∈U,L i≤L k→i=k)
  (hh:∀i∈U, ∀a,Site N π (paddedBox e F lim) Λ (spaceMass 4 lim) 4 (L i)
   (z i) (q i/S) 2 (parentFloor a «Z» s))
  (hl : ∀ i ∈ U, «Z» ≤ z i) :
  Iris71.CoarseSource rows «Z» s S U q z := by
 refine⟨?_,hz,hs,?_⟩
 · intro i hi
   simpa[div_mul_cancel₀ _ hS.ne'] using mul_nonneg (hh i hi 0).nonneg hS.le
 intro V hV _ i hi hr hv
 obtain⟨t,d,ht,he,hd⟩:=p.layer i hi hr
 refine⟨hd.four,p.clock.parent_layer (L:=L) ht hd he hv hs hS
  (fun i hi j hj=>hn i (hV hi) j (hV hj)) ?_ (fun i hi=>hl _ (hV hi))⟩
 intro j hj
 rw[hd.volume]
 exact hh j (hV hj) _
end Atlas71.Multi
end
end
/- AtlasPhysicalFocus71 -/
section
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical
open Atlas71.Multi Koala73.Geometry MvPolynomial
open Koala7054.Contact (specialize mixed seed_comm src)
open Koala7000.IsolatedJet22J (BaseField p7000)
open Koala6971.Order2 (Source2)
open K1_13 (OrderAt)
open K1_14 (L liftPoly)
open K1 (K)
open Iris71.Geo (physicalPoint slots point Ω slotsT slotsS System R Generic)
open Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable{h i m a b:ℕ}{U:Submodule L Source2}{P:Source2}
variable{g:Decoders}{t:Finset K}{w z:K}{d:Fin 5 →₀ ℕ}
open Module
variable{μ:ℚ}{rows:Iris71.Layers μ}
variable{N:Net Ω (Fin 5)}{G C:ℕ}
def factor(C:ℕ):ℚ:=C*88024
structure Pattern(U:Submodule L Source2) (h:ℕ) {μ:ℚ} (rows:Iris71.Layers μ):Prop where
 num:rows.n=horizon h
 weight:rows.scale=(3*h*88024:ℕ)
 rank:rows.R=levelRank U h
theorem Supply.pattern_first(s:Supply g w t h U):Pattern U h s.first:=⟨rfl,rfl,rfl⟩
theorem Supply.pattern_second(s:Supply g w t h U)(h':1515≤h):
  Pattern U h (s.second h'):=⟨rfl,rfl,rfl⟩
theorem Scale.factor_pos(r:Scale h a b):0<factor (3*h*b):=by
 have hh:0<h:=by have:=r.low;omega
 have:=r.pos
 unfold factor;positivity
theorem Scale.level(r:Scale h a b)(p:Pattern U h rows)(i:ℕ):
  ((b*(i+1):ℕ):ℚ)/factor (3*h*b)=rows.level i:=by
 rw[Iris71.Layers.level,p.weight,factor]
 have hh:0<h:=by have:=r.low;omega
 have:=r.pos
 push_cast
 field_simp
<;>ring
theorem Scale.box(r:Scale h a b) (g w t j):
  (r.net g w t).V j≤boxSpace slots Ω 88021 28892 limits:=sections_le _ _ _ _ _
variable{τ κ F:Type} [Fintype τ][Fintype κ][Field F][Algebra Ω F]
variable{E:(Fin 3 ⊕ κ) ≃ τ}{lim:κ→ℕ}{n:ℕ}
variable{π:R →ₐ[Ω] MvPolynomial τ F}
theorem Scale.focus(r:Scale h a b)(p:Pattern U h rows)
  (hc:∀j,liftSystem F π ((r.net g w t).V j)≤boxSpace E F 88021 28892 lim)
  (hd:∀i<horizon h,0<levelRank U h i →
   ∃d,LayerData E lim (liftSystem F π (full r g w t i)) n (levelRank U h i) d):
  Focus (r.net g w t) π E lim (factor (3*h*b)) n rows:=by
 refine⟨⟨r.factor_pos,fun j _=>box_enlarge E (hc j) (by decide) (by decide) (fun _=>le_rfl)⟩,?_⟩
 intro i hi hr
 rw[p.num] at hi
 rw[p.rank] at hr ⊢
 obtain⟨d,hd'⟩:=hd _ hi hr
 exact⟨b*(i+1),d,Nat.mul_le_mul_left b hi,r.level p i,hd'⟩
theorem Supply.eyesS(s:Supply g w t h U)(r:Scale h a b)(p:Pattern U h rows):
  Focus (r.net g w t) (generic slotsS Ω) fourSlots (rest orderS limits) (factor (3*h*b)) 4 rows:=
 r.focus p (fun j=>alignS.box_le (r.box g w t j)) (fun _ hi=>s.fourS r hi)
theorem Supply.eyesT(s:Supply g w t h U)(r:Scale h a b)(p:Pattern U h rows):
  Focus (r.net g w t) (generic slotsT Ω) fourSlots (rest orderT limits) (factor (3*h*b)) 4 rows:=
 r.focus p (fun j=>alignT.box_le (r.box g w t j)) (fun _ hi=>s.fourT r hi)
theorem Supply.eyesBoth(s:Supply g w t h U)(r:Scale h a b)(p:Pattern U h rows):
  Focus (r.net g w t) (generic slots Ω) threeSlots (rest orderBoth limits) (factor (3*h*b)) 3 rows:=
 r.focus p (fun j=>alignBoth.box_le (r.box g w t j)) (fun _ hi=>s.three r hi)
theorem sameSystem(V:System):liftSystem Ω (AlgHom.id Ω R) V=V:=by
 change Submodule.span Ω (V.map LinearMap.id:Set R)=_
 rw[Submodule.map_id,Submodule.span_eq]
theorem Supply.eyesAll(s:Supply g w t h U)(r:Scale h a b)(p:Pattern U h rows):
  Focus (r.net g w t) (AlgHom.id Ω R) slots limits (factor (3*h*b)) 5 rows:=
 r.focus p (fun j=>by rw[sameSystem];exact r.box g w t j) (fun _ hi=>by rw[sameSystem];exact s.five r hi)
end Atlas71.Physical
end
end
section
set_option maxRecDepth 12000
/- AtlasSlices71 -/
section
noncomputable section
namespace Atlas71.Multi
open MvPolynomial Finset Koala73.Geometry
open scoped Classical Pointwise
variable{σ ι:Type} [Fintype σ]
variable(e:(Fin 3 ⊕ ι) ≃ σ)
variable(K:Type)[Field K]
theorem box_seed_add(D w:ℕ)(a b:ι→ℕ):
  boxSpace e K D w (a+b)=boxSpace e K D w a*boxSpace e K 0 0 b:=by
 have he:box e D w (a+b)=box e D w a+box e 0 0 b:=by
  ext x
  rw[Set.mem_add]
  constructor
  · rintro ⟨hd,hv,hb⟩
    let y:=packExp e 0 0 0 (fun i=>min (x (seedSlot e i)) (b i))
    have hy:y≤x:=by
     intro j
     obtain⟨i,rfl⟩:=e.surjective j
     cases i with
     | inl i=>
      change y (xSlot e i)≤_
      fin_cases i<;>simp[y]
     | inr i=>
      change y (seedSlot e i)≤x (seedSlot e i)
      simp[y]
    refine⟨x-y,?_,y,?_,tsub_add_cancel_of_le hy⟩
    · simp only[box,Set.mem_ofPred_eq,Finsupp.tsub_apply,y,pack_jet,pack_seed]
      refine⟨hd,hv,fun i=> ?_⟩
      have h:x (seedSlot e i)≤a i+b i:=hb i
      omega
    · simp[box,y]
  · rintro ⟨u,⟨hu,hv,hw⟩,v,⟨hx,hy,hz⟩,rfl⟩
    simp only[box,Set.mem_ofPred_eq,Finsupp.add_apply]
    exact⟨by omega,by omega,fun i=>Nat.add_le_add (hw i) (hz i)⟩
 rw[boxSpace,he,restrictSupport_add];rfl
theorem seeds_pow(a:ι→ℕ)(n:ℕ):
  (boxSpace e K 0 0 a)^n=boxSpace e K 0 0 (fun i=>n*a i):=by
 unfold boxSpace
 rw[←restrictSupport_nsmul]
 have he:=box_powers e (m:=0) (D:=0) (by decide) a n
 simp only[Nat.mul_zero] at he
 rw[he]
omit [Fintype σ] in
theorem change_id(V:Submodule K (MvPolynomial σ K)):
  liftSystem K (AlgHom.id K (MvPolynomial σ K)) V=V:=by
 change Submodule.span K (V.map LinearMap.id:Set (MvPolynomial σ K))=_
 rw[Submodule.map_id,Submodule.span_eq]
end Atlas71.Multi
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable{J P:Ideal R}{L:List System}{U V:System}
variable{n i j G C:ℕ}{N:Net Ω (Fin 5)}
/- AtlasFaces71 -/
section
abbrev wideBox:=paddedBox slots Ω limits
abbrev baseBox:=paddedBox threeSlots (Generic 2) (rest orderBoth limits)
abbrev leftBox:=paddedBox fourSlots (Generic 1) (rest orderS limits)
abbrev rightBox:=paddedBox fourSlots (Generic 1) (rest orderT limits)
theorem seedBox(a b:ℕ):
  boxSpace slots Ω 88024 28896 ![a,b] = «Y» * S^a * T^b := by
 rw [«Y»,S,T,seeds_pow,seeds_pow,← box_seed_add]
 change _=boxSpace slots Ω 88024 28896 (![0,0]+(fun i=>a*(![1,0] i))) *
  boxSpace slots Ω 0 0 (fun i=>b*(![0,1] i))
 rw[←box_seed_add]
 congr 1
 funext i;fin_cases i
 · change a=0+a*1+b*0
   ring
 · change b=0+a*0+b*1
   ring
theorem full_face : wideBox = «Y» * S^3612000 * T^277200 := by
 rw[←seedBox]
 change boxSpace slots Ω 88024 28896 _=_
 congr 1
 funext i;fin_cases i<;>rfl
theorem left_face : leftBox = liftSystem (Generic 1) (generic slotsS Ω) («Y» * T^277200) := by
 have he : «Y» * T^277200 = boxSpace slots Ω 88024 28896 ![0,277200] := by
  rw[seedBox,pow_zero,mul_one]
 rw[he,alignS.box_eq]
 change boxSpace fourSlots (Generic 1) 88024 28896 _=_
 congr 1;funext i;fin_cases i;rfl
theorem right_face : rightBox = liftSystem (Generic 1) (generic slotsT Ω) («Y» * S^3612000) := by
 have he : «Y» * S^3612000 = boxSpace slots Ω 88024 28896 ![3612000,0] := by
  rw[seedBox,pow_zero,mul_one]
 rw[he,alignT.box_eq]
 change boxSpace fourSlots (Generic 1) 88024 28896 _=_
 congr 1;funext i;fin_cases i;rfl
theorem base_face : baseBox = liftSystem (Generic 2) (generic slots Ω) «Y» := by
 rw [«Y»,alignBoth.box_eq]
 change boxSpace threeSlots (Generic 2) 88024 28896 _=_
 congr 1;funext i;exact Fin.elim0 i
end
/- AtlasFaceExpand71 -/
section
theorem repeat_pair(h:Good U)(g:Good V):ProperList [U,V]:=
 ((show ProperList [] by simp[ProperList]).cons g).cons h
theorem mixed_plus(hl:ProperList L)(hd:dim J≤L.length+1)
  (hu:Good U)(hv:Good V)(n:ℕ):
  mixed J ((U*V^n)::L)=mixed J (U::L)+(n:ℚ)*mixed J (V::L):=by
 rw[mixed_mul hl hd hu (hv.pow _),mixed_pow hl hd hv]
theorem cross_seed{B:System}(hb:Good B)(hu:Good U)(hv:Good V)
  (hd:dim J=3)(n:ℕ):
  mixed J [B,U*V^n,U]=mixed J [U,U,B]+(n:ℚ)*mixed J [U,B,V]:=by
 have hf:=hu.mul (hv.pow n)
 rw[mixed_perm (I:=J) ((repeat_pair hf hu).cons hb) hd.le (List.Perm.swap (U*V^n) B [U]),
  mixed_plus (repeat_pair hb hu) hd.le hu hv]
 rw[mixed_perm (I:=J) ((repeat_pair hb hu).cons hu) hd.le ((List.Perm.swap U B []).cons U),
  mixed_perm (I:=J) ((repeat_pair hb hu).cons hv) hd.le
   (show [V,B,U].Perm [U,B,V] from ((List.Perm.swap U B []).cons V).trans
    ((List.Perm.swap U V [B]).trans ((List.Perm.swap B V []).cons U)))]
theorem full_seed{B:System}(hb:Good B)(hu:Good U)(hv:Good V)
  (hd:dim J=3)(n:ℕ):
  mixed J [B,U*V^n,U*V^n]=mixed J [U,U,B]+2*n*mixed J [U,B,V] +
   (n:ℚ)^2*mixed J [V,B,V]:=by
 let W:=U*V^n
 have hf:=hu.mul (hv.pow n)
 rw[mixed_perm (I:=J) ((repeat_pair hf hf).cons hb) hd.le (List.Perm.swap W B [W]),
  mixed_plus (repeat_pair hb hf) hd.le hu hv]
 have he:mixed J [U,B,W]=mixed J [B,W,U]:=
  mixed_perm ((repeat_pair hb hf).cons hu) hd.le
   ((List.Perm.swap B U [W]).trans ((List.Perm.swap W U []).cons B))
 have he':mixed J [V,B,W]=mixed J [W,B,V]:=
  mixed_perm ((repeat_pair hb hf).cons hv) hd.le
   (((List.Perm.swap W B []).cons V).trans ((List.Perm.swap W V [B]).trans ((List.Perm.swap B V []).cons W)))
 rw[he,he']
 dsimp only[W]
 rw[cross_seed hb hu hv hd,mixed_plus (repeat_pair hb hv) hd.le hu hv]
 ring
theorem single_seed{B:System}(hb:Good B)(hu:Good U)(hv:Good V)
  (hd:dim J=2)(n:ℕ):
  mixed J [B,U*V^n]=mixed J [U,B]+(n:ℚ)*mixed J [B,V]:=by
 rw[mixed_perm (I:=J) (repeat_pair hb (hu.mul (hv.pow n))) hd.le (List.Perm.swap (U*V^n) B []),
  mixed_plus (L:= [B]) (by simpa[ProperList] using hb) hd.le hu hv,
  mixed_perm (I:=J) (repeat_pair hv hb) hd.le (List.Perm.swap B V [])]
end
/- AtlasPane71 -/
section
open Iris71.Dual (A B)
variable{axis:Bool}{d:ℕ}
theorem seed_other(hi:seedIdeal J= ⊥):Nonconstant J 4:=by
 intro a h
 let q:MvPolynomial (Fin 2) Ω:=MvPolynomial.X 1-MvPolynomial.C a
 have hq:q∈J.comap Cut.st:=by
  rw[Ideal.mem_comap]
  unfold q
  rw[map_sub,MvPolynomial.aeval_X,MvPolynomial.aeval_C]
  exact h
 rw[show J.comap Cut.st= ⊥ from independent_slots hi,Ideal.mem_bot] at hq
 have he:=congrArg (MvPolynomial.aeval (R:=Ω) (![0,a+1]:Fin 2→Ω)) hq
 simp[q] at he
theorem degree_base(hp:Parent P axis):
  deg (P.map (generic slots Ω)) baseBox=88024*degreeG P:=by
 have hd:=generic_dimension slots hp.prime (independent_slots hp.seeds)
 rw[hp.size,Fintype.card_fin] at hd
 have he:dim (P.map (generic slots Ω))=1:=by omega
 rw[deg,he,base_face,degreeG,mixed_seed hp.prime hp.size hp.seeds jet_good,
  List.replicate_succ,List.replicate_zero]
 ring
structure Pane where
 e:(Fin 4 ⊕ Fin 1) ≃ Fin 5
 o:(Fin 1 ⊕ Fin 1) ≃ Fin 2
 h:Aligned slots fourSlots e o
 u:System
 v:System
 m:ℕ
 pos:0< m
 lim:rest o limits 0+1=m
 gu:Good u
 gv:Good v
 frame:paddedBox fourSlots (Generic 1) (rest o limits) =
  liftSystem (Generic 1) (generic e Ω) («Y» * v^m)
 ind:∀{J},J.IsPrime→seedIdeal J= ⊥ → independent e J
 line:∀{J},Line J→independent e J
 proj:∀{J L},J.IsPrime→independent e J→ ProperList L→dim J≤1+L.length →
  mixed J (u::L)=mixed (J.map (generic e Ω)) (L.map (liftSystem (Generic 1) (generic e Ω)))
 drop:∀{J},J.IsPrime→dim J=3→seedIdeal J= ⊥ → mixed J [v,u,v]=0
 both : ∀ {J}, dim J = 3 → mixed J [«Y»,u,v] = mixed J [«Y»,S,T]
 pair:∀{J},dim J=2→mixed J [u,v]=mixed J [S,T]
theorem pane_proj{e:(Fin 4 ⊕ Fin 1) ≃ Fin 5}(h:directions Ω (seedPoly e Ω)=[U])
  (hp:J.IsPrime)(hi:independent e J)(hl:ProperList L)(hd:dim J≤1+L.length):
  mixed J (U::L)=mixed (J.map (generic e Ω)) (L.map (liftSystem (Generic 1) (generic e Ω))):=by
 have he:=generic_mixed e hp hi hl (by simpa using hd)
 rw[h] at he
 exact he
def firstPane:Pane where
 e:=slotsS
 o:=orderS
 h:=alignS
 u:=S
 v:=T
 m:=277200
 pos:=by decide
 lim:=rfl
 gu:=S_good
 gv:=T_good
 frame:=left_face
 ind:=fun hp hi=>independent_slotsS hp (seed_first hi)
 line:=fun hp=>independent_slotsS hp.prime hp.seed
 proj:=pane_proj directions_slotsS
 drop:=seeds_right
 both:=fun _=>rfl
 pair:=fun _=>rfl
def secondPane:Pane where
 e:=slotsT
 o:=orderT
 h:=alignT
 u:=T
 v:=S
 m:=3612000
 pos:=by decide
 lim:=rfl
 gu:=T_good
 gv:=S_good
 frame:=right_face
 ind:=fun hp hi=>independent_slotsT hp (seed_other hi)
 line:=fun hp=>independent_slotsT hp.prime hp.other
 proj:=pane_proj directions_slotsT
 drop:=by
  intro J hp hd hi
  rw[mixed_perm (I:=J) ((repeat_pair T_good S_good).cons S_good) hd.le
   ((List.Perm.swap S T []).cons S),seeds_left hp hd hi]
 both:=fun hd=>mixed_perm ((repeat_pair T_good S_good).cons jet_good) hd.le
  ((List.Perm.swap S T []).cons «Y»)
 pair:=fun hd=>mixed_perm (repeat_pair T_good S_good) hd.le (List.Perm.swap S T [])
end
end Iris71.Geo
end
end
end
section
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual
/- IrisGeoDirectReverse -/
section
variable{C Z₀:Ideal R}{A:System}{F Q N D:R}{d:ℕ}
local notation "U" => axisU
local notation "B₁" => frame 1 1
local notation "B₂" => frame 2 2
theorem reverse_zero(hp:Parent Z₀ false)(ha:Good A):mixed Z₀ [T,A,T]=0:=by
 let:Infinite (Generic 1):=Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
 have hs:=seed_other hp.seeds
 have hm:=generic_dimension slotsT hp.prime (independent_slotsT hp.prime hs)
 rw[hp.size,Fintype.card_fin] at hm
 have hj:dim (Z₀.map (generic slotsT Ω))≤2:=by omega
 have h₁:=ha.change_system (Generic 1) (generic slotsT Ω)
 have he:=mixed_pow (l:=[liftSystem (Generic 1) (generic slotsT Ω) A])
  (by simpa[ProperList] using h₁) hj (standard_good (Fin 4) (Generic 1)) 0
 rw[pow_zero,Nat.cast_zero,zero_mul] at he
 rw[rotate3 hp.size.le T_good ha T_good,rotate3 hp.size.le ha T_good T_good,
  mixed_slotsT hp.prime hs ((proper1 ha).cons T_good)
   (by simp[hp.size]),List.map_cons,List.map_cons,List.map_nil,T_image,he]
def reverseX(Z₀:Ideal R):=mixed Z₀ [B₂,U,T]
def reverseY(Z₀:Ideal R):=mixed Z₀ [B₂,B₂,T]/2-reverseX Z₀
theorem reverse_nn (hd : dim Z₀ = 3) : 0 ≤ reverseX Z₀ ∧ 0 ≤ reverseY Z₀ := by
  have hm := mixed_mono ((proper1 T_good).cons (frame_good 2 2)) hd.le
    axisU_good (frame_good 1 1) (jet_pencil (by decide : (0:Fin 5) ≤ 1))
  rw [three_swap hd axisU_good (frame_good 2 2) T_good] at hm
  exact ⟨mixed_nonneg (((proper1 T_good).cons axisU_good).cons (frame_good ..)) hd.le,
    by unfold reverseY reverseX
       linarith only [hm,jet_index ((proper1 T_good).cons (frame_good 2 2)) hd.le]⟩
theorem reverse_price(hd:dim Z₀=3):
  Link.c θ*reverseY Z₀+Plane.a θ*reverseX Z₀≤degreeJ Z₀:=by
 have hh:=jet_mixed ((proper1 T_good).cons jet_good) hd.le
 rw[three_swap hd axisU_good jet_good T_good,three_swap hd (frame_good 2 2) jet_good T_good,
  jet_mixed ((proper1 T_good).cons axisU_good) hd.le,
  jet_mixed ((proper1 T_good).cons (frame_good 2 2)) hd.le,
  three_swap hd axisU_good (frame_good 2 2) T_good] at hh
 rw[degreeJ,hh]
 unfold Link.c Plane.a θ reverseY reverseX
 linarith only[mixed_nonneg (((proper1 T_good).cons axisU_good).cons axisU_good) hd.le]
theorem Probe.reverse(p:Probe Z₀ F Q N D)(q:PlaneLaw Z₀ F d)
  (h:Parent Z₀ false)(hv:dim (planeIdeal Z₀)=3):
  mixed Z₀ [varied Ω Q,B₁,T]≤reverseY Z₀+planeX F*reverseX Z₀:=by
 have hd:=h.size
 have hw:=(plane_widths h.prime hd hv).2
 have hh:=p.polar.estimate ((proper1 T_good).cons (frame_good 1 1)) hd.le
 rw[reverse_zero h (frame_good ..),hw,three_swap hd S_good (frame_good 1 1) T_good,q.total] at hh
 have h₁:=jet_index ((proper1 T_good).cons (frame_good 2 2)) hd.le
 rw[three_swap hd (frame_good 1 1) (frame_good 2 2) T_good] at h₁
 have h₂:=jet_index ((proper1 T_good).cons axisU_good) hd.le
 rw[three_swap hd (frame_good 1 1) axisU_good T_good,hw] at h₂
 rw[q.second] at h₂ hh
 have hx:(1:ℚ)≤planeX F:=by exact_mod_cast p.polar.vertical.trans_le p.polar.xy
 unfold reverseY reverseX
 linarith only[hh,h₁,mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hx)]
end
/- IrisGeoDirectProper -/
section
variable{C Z₀:Ideal R}{F Q N D:R}{d:ℕ}
local notation "B₁" => frame 1 1
theorem reverse_limit(hd:dim Z₀=3)(hj:degreeJ Z₀≤300000)
  (hx:(planeX F:ℚ)*degreeJ Z₀≤570000000):
  reverseY Z₀+planeX F*reverseX Z₀<p7000:=by
 obtain⟨h₁,h₂⟩:=reverse_nn hd
 have h₃:=reverse_price hd
 have h₄:=(le_add_of_nonneg_right (mul_nonneg Dual.slope.ap.le h₁)).trans h₃
 have h₅:=(le_add_of_nonneg_left (mul_nonneg (Link.c_pos Dual.slope).le h₂)).trans h₃
 have h₆:=(mul_le_mul_of_nonneg_left h₅ (Nat.cast_nonneg (planeX F))).trans hx
 norm_num[Link.c,Plane.a,θ,p7000] at h₄ h₆ ⊢
 linarith only[h₄,h₆,hj]
theorem Probe.remains(p:Probe Z₀ F Q N D)(q:PlaneLaw Z₀ F d)(hn:Q∉Z₀)
  (h:Parent Z₀ false)(hv:dim (planeIdeal Z₀)=3)
  (hj:degreeJ Z₀≤300000)(hx:(planeX F:ℚ)*degreeJ Z₀≤570000000)
  (hc:C.IsPrime)(hd:dim C=2)(hs:Nonconstant C 3)(hl:Z₀≤C)
  (hi:PairFull C)(he:pEquation∈C):Q∉C:=by
 obtain⟨H,b⟩:=branch hc hd hi
 have ht:=b.lower hc hd hs
  (show MvPolynomial.X 3^p7000-MvPolynomial.X 4∈C from he) (by decide)
 intro hm
 have hu:=component_cut h.prime h.size hn hc hd hl hm ((proper1 T_good).cons (frame_good 1 1))
  rfl (varied_good _) (varied_var _)
 exact(reverse_limit h.size hj hx).not_ge ((ht.trans hu).trans (p.reverse q h hv))
theorem regular_choice(q:PlaneLaw Z₀ F d)
  (h:Parent Z₀ false)(hv:dim (planeIdeal Z₀)=3)
  (hj:degreeJ Z₀≤300000)(hx:(planeX F:ℚ)*degreeJ Z₀≤570000000)
  (hc:C.IsPrime)(hd:dim C=2)(hs:Nonconstant C 3)(hl:Z₀≤C)
  (hi:PairFull C)(he:pEquation∈C)
  (hp:0<planeY F→ ∃Q N D,Probe Z₀ F Q N D∧Q∉Z₀):
  Adequate Z₀ C F:=by
 intro hy
 obtain⟨Q,N,D,p,hn⟩:=hp hy
 exact⟨Q,N,D,p,p.remains q hn h hv hj hx hc hd hs hl hi he⟩
end
end Iris71.Geo.Flow
end
end
/- AtlasMarginalHigh71 -/
section
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Module MvPolynomial
open scoped Classical Pointwise
variable{K E L ι σ:Type} [Field K][Field E][Field L][Algebra K E][Algebra K L]
 [Algebra E L][IsScalarTower K E L][Fintype ι]
variable{A B:Submodule K L}{d e:G ι}
variable{V:ι→ Submodule K L}{θ:MvPolynomial ι K →ₐ[K] E}{x y:L}
variable{κ:Type} [Fintype κ]{U:κ→ Submodule K (MvPolynomial ι K)}
variable{l:List κ}{a b:ℤ}
theorem high_transfer[Infinite K](hm:Ratios θ)(hu:Valid U)
  [Module.Finite K A] [Module.Finite K B] (h : «over» E B = «over» E A)
  (hh:High (fun d=>steps l (size (pull θ L U) B) d=a)):
  High (fun d=>steps l (size (pull θ L U) A) d=a):=by
 have:∀i,Module.Finite K (pull θ L U i):=by
  intro i;have:=(hu.1 i).2;unfold pull;infer_instance
 obtain⟨e,c,hc,ht⟩:=pull_clear hm hu h.ge
 obtain⟨e',c',hc',ht'⟩:=pull_clear hm hu h.le
 obtain⟨r,hr⟩:=(hh.both (size_le hc ht l)).both (size_le hc' ht' l)
 refine⟨r+e',fun d hd=> ?_⟩
 have hd':r≤d:=fun i=>(Nat.le_add_right _ _).trans (hd i)
 have h₀:r≤d-e':=fun i=>Nat.le_sub_of_add_le (hd i)
 have h₁:=(hr d hd').1.2
 have h₂:=(hr (d-e') h₀).2
 rw[(hr (d+e) (fun i=>(hd' i).trans (Nat.le_add_right _ _))).1.1] at h₁
 rw[(hr (d-e') h₀).1.1,show d-e'+e'=d from funext fun i=>
  Nat.sub_add_cancel ((Nat.le_add_left _ _).trans (hd i))] at h₂
 exact le_antisymm h₁ h₂
theorem marginal_high[Infinite K](hm:Ratios θ)(hu:Valid U)[Module.Finite K A]
  (hb:High (fun d=>steps l (fun d=>col (RingHom.ker θ) (piece U d)) d=b)):
  High (fun d => steps l (size (pull θ L U) A) d = (finrank E («over» E A):ℤ) * b) := by
 let v := Module.finBasis E («over» E A)
 let y:=fun i=>(v i).val
 let B:=Submodule.span K (Set.range y)
 have hB:Module.Finite K B:=Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range _))
 have hs : «over» E B = «over» E A := by
  unfold B
  rw [«over»,Submodule.span_span_of_tower]
  exact basis_span («over» E A) v
 have hy:LinearIndependent E y:=v.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr
  («over» E A).injective_subtype)
 have hh:High (fun d=>steps l (size (pull θ L U) B) d =
   (finrank E («over» E A):ℤ) * b) := by
  refine hb.mp (fun d hd=> ?_)
  unfold B
  rw[sample_tensor hu hy,Fintype.card_fin,steps_scale,hd]
 exact high_transfer hm hu hs hh
end Atlas71.Multi
end
end
section
set_option maxRecDepth 11000
noncomputable section
namespace Atlas71.Multi
open Module Finset MvPolynomial Koala73.Geometry
open scoped Classical Pointwise
/- AtlasJump71 -/
section
variable{K E L ι σ κ:Type} [Field K][Field E][Field L][Algebra K E][Algebra K L]
 [Algebra E L][IsScalarTower K E L][Fintype ι][Fintype κ][Finite σ]
local notation "R" => MvPolynomial ι K
local notation "S" => MvPolynomial σ K
variable{A:Submodule K (MvPolynomial ι K)}{U:κ→ Submodule K (MvPolynomial ι K)}
variable{l:List (Submodule K (MvPolynomial ι K))}
variable{θ:MvPolynomial ι K →ₐ[K] E}{δ:MvPolynomial σ K →ₐ[K] L}
variable{π:MvPolynomial ι K →ₐ[K] MvPolynomial σ K}
variable{I:Ideal (MvPolynomial ι K)}{J:Ideal (MvPolynomial σ K)}
variable{D B:Submodule K (MvPolynomial σ K)}
theorem jump_rank[Infinite K](hm:Ratios θ)(h:δ.comp π=castTo θ L)
  (hl:ProperList l)(hq:dim (RingHom.ker θ)≤l.length)
  (B:Submodule K S)[Module.Finite K B]:
  High (fun d=>moves (l.map (carry π)) (col (RingHom.ker δ))
   (sheet (carry π ∘ canon l) B d) =
   (finrank E («over» E (B.map δ.toLinearMap)):ℤ)*symbol (RingHom.ker θ) l) := by
 let U:=canon l
 have hu:=canon_valid hl
 obtain⟨t,ht⟩:=list_at (W:=U) (t:=l) (fun _ h=>canon_mem h)
 have hb:High (fun d=>steps t (fun d=>col (RingHom.ker θ) (piece U d)) d =
   symbol (RingHom.ker θ) l):=by
  rw[moves_piece,ht]
  exact symbol_fixed hu (fun _ h=>canon_mem h) hq
 have he:=marginal_high (A:=B.map δ.toLinearMap) hm hu hb
 rw[←carried_size h hu,moves_steps,←List.map_map,ht] at he
 exact he
def growthRank(E:Type)[Field E][Algebra E L](δ:S →ₐ[K] L)
  (B D:Submodule K S):=
 finrank E («over» E ((B * D).map δ.toLinearMap)) - finrank E («over» E (B.map δ.toLinearMap))
theorem jump_eq
  (hB:Good B)(hD:Good D)(δ:S →ₐ[K] L):
  (growthRank E δ B D:ℤ) =
  (finrank E («over» E ((B*D).map δ.toLinearMap)):ℤ) - finrank E («over» E (B.map δ.toLinearMap)) := by
 have:=(hB.mul hD).2
 have he:B≤B*D:=by
  intro x hx;simpa using Submodule.mul_mem_mul hx hD.1
 exact Int.ofNat_sub (Submodule.finrank_mono (Submodule.span_mono (Submodule.map_mono he)))
theorem rank_stage(hD:Good D)(hu:Valid U)(π:R →ₐ[K] S):
  Valid (extend (extend (carry π ∘ U) D) (standard σ K)):=by
 have hh:∀i,Good (extend (extend (carry π ∘ U) D) (standard σ K) i):=by
  rintro (_|(_|i))
  · exact standard_good _ _
  · exact hD
  exact carry_good _ (hu.1 i)
 exact⟨hh,(standard_ample σ K).inc (product_le (fun i=>(hh i).1) none)⟩
def stageBox(D:Submodule K S)(m:ℕ):=D^m*standard σ K^m
theorem jump_high[Infinite K](hD:Good D)(hl:ProperList l)
  (hd:dim J≤l.length+1)(π:R →ₐ[K] S):
  ∃a:ℕ, ∀m≥a,High (fun d=>
   moves (D::l.map (carry π)) (col J) (sheet (carry π ∘ canon l) (stageBox D m) d) =
    symbol J (D::l.map (carry π))):=by
 let U:=canon l
 let W:=extend (extend (carry π ∘ U) D) (standard σ K)
 have hv:∀A∈D :: l.map (carry π), ∃i,W i=A:=by
  intro A hA
  rcases List.mem_cons.mp hA with rfl|ha
  · exact⟨some none,rfl⟩
  obtain⟨B,hB,rfl⟩:=List.mem_map.mp ha
  obtain⟨i,hi⟩:=canon_mem hB
  exact⟨some (some i),congrArg (carry π) hi⟩
 obtain⟨a,ha⟩:=High.uniform (symbol_fixed (rank_stage hD (canon_valid hl) π) hv
  (I:=J) (by simpa using hd))
 refine⟨a,fun m hm=>⟨fun _=>a,fun d hd'=> ?_⟩⟩
 let e:G (Option (Option (Option (Fin l.length)))):=fun o=>o.elim m fun z=>z.elim m d
 have he:=ha e (by rintro (_|(_|i));exact hm;exact hm;exact hd' i)
 rw[piece_extend,piece_extend,mul_assoc] at he
 exact he
end
/- AtlasIncrement71 -/
section
variable{K E L ι σ κ:Type} [Field K][Field E][Field L][Algebra K E][Algebra K L]
 [Algebra E L][IsScalarTower K E L][Fintype ι][Fintype κ][Fintype σ]
local notation "R" => MvPolynomial ι K
local notation "S" => MvPolynomial σ K
variable{A:Submodule K (MvPolynomial ι K)}{U:κ→ Submodule K (MvPolynomial ι K)}
variable{l:List (Submodule K (MvPolynomial ι K))}
variable{θ:MvPolynomial ι K →ₐ[K] E}{δ:MvPolynomial σ K →ₐ[K] L}
variable{π:MvPolynomial ι K →ₐ[K] MvPolynomial σ K}
variable{I:Ideal (MvPolynomial ι K)}{J:Ideal (MvPolynomial σ K)}
variable{D B:Submodule K (MvPolynomial σ K)}
variable[Infinite K]
theorem jump_calc(hm:Ratios θ)(h:δ.comp π=castTo θ L)
  (hD:Good D)(hl:ProperList l)(hq:dim (RingHom.ker θ)≤l.length)
  (hd:dim (RingHom.ker δ)≤l.length+1):
  ∃k:ℕ, ∀m≥k,mixed (RingHom.ker δ) (D::l.map (carry π)) =
   (growthRank E δ (stageBox D m) D:ℚ)*mixed (RingHom.ker θ) l:=by
 obtain⟨a,ha⟩:=jump_high hD hl hd π
 refine⟨a,fun m hm'=> ?_⟩
 let B:=stageBox D m
 have hB:Good B:=(hD.pow _).mul ((standard_good σ K).pow _)
 have:=hB.2
 have:=(hB.mul hD).2
 obtain⟨d,h₁,h₂,h₃⟩:=((ha m hm').both
  ((jump_rank hm h hl hq B).both (jump_rank hm h hl hq (B*D)))).use
 rw[moves_cons,sheet,mul_assoc] at h₁
 have he:symbol (RingHom.ker δ) (D::l.map (carry π)) =
   (growthRank E δ B D:ℤ)*symbol (RingHom.ker θ) l:=by
  rw[←h₁,jump_eq hB hD,sub_mul,←h₂,←h₃];rfl
 rw[mixed,mixed,he,Int.cast_mul,Int.cast_natCast]
theorem jump_projection(hm:Ratios θ)(h:δ.comp π=castTo θ L)
  (hd:dim (RingHom.ker δ)≤dim (RingHom.ker θ)+1)(hD:Good D):
  ∃d:ℕ, ∀l:List (Submodule K R),ProperList l →
   dim (RingHom.ker θ)≤l.length →
   mixed (RingHom.ker δ) (D::l.map (carry π))=d*mixed (RingHom.ker θ) l:=by
 let I:=RingHom.ker θ
 let p:=List.replicate (dim I) (standard ι K)
 have hp:ProperList p:=ProperList.replicate (standard_good _ _) _
 have hq:dim (RingHom.ker θ)≤p.length:=(List.length_replicate ..).ge
 have hpos:0< mixed I p:=deg_positive (RingHom.ker_isPrime θ).ne_top
  (standard_good _ _) (standard_ample _ _)
 obtain⟨r,hr⟩:=jump_calc hm h hD hp hq (hd.trans (Nat.add_le_add_right hq _))
 refine⟨growthRank E δ (stageBox D r) D,fun l hl hd'=> ?_⟩
 obtain⟨s,hs⟩:=jump_calc hm h hD hl hd' (hd.trans (Nat.add_le_add_right hd' _))
 have he:=(hr (r+s) (by omega)).symm.trans (hr r le_rfl)
 rw[hs (r+s) (by omega),mul_right_cancel₀ hpos.ne' he]
theorem growth_projection(hj:J.IsPrime)(π:R →ₐ[K] S)
  (hd:dim J≤dim (J.comap π)+1)(hD:Good D):
  ∃d:ℕ, ∀l:List (Submodule K R),ProperList l→dim (J.comap π)≤l.length →
   mixed J (D::l.map (carry π))=d*mixed (J.comap π) l:=by
 let I:=J.comap π
 let:I.IsPrime:=hj.comap π
 let L:=FractionRing (S ⧸ J)
 let E:=FractionRing (R ⧸ I)
 let ψ:=(geomPoint J).comp π
 have he:RingHom.ker ψ=I:=congrArg (fun Q:Ideal S=>Q.comap π) (ker_geomPoint J)
 let g:=Ideal.Quotient.liftₐ I ψ (fun x hx=>show x∈RingHom.ker ψ by rw[he];exact hx)
 have hg:Function.Injective g:=by
  apply(injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain⟨a,rfl⟩:=Ideal.Quotient.mk_surjective x
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (by rw[←he];exact hx)
 let u:E →ₐ[K] L:=IsFractionRing.liftAlgHom hg
 let:Algebra E L:=u.toRingHom.toAlgebra
 let:IsScalarTower K E L:=IsScalarTower.of_algebraMap_eq fun x=>(u.commutes x).symm
 have h:(geomPoint J).comp π=castTo (geomPoint I) L:=by
  apply AlgHom.ext
  intro x
  change ψ x=u (algebraMap (R ⧸ I) E (Ideal.Quotient.mk I x))
  rw[show u=IsFractionRing.liftAlgHom hg from rfl,IsFractionRing.liftAlgHom_apply,
   IsFractionRing.lift_algebraMap]
  rfl
 have hh:=jump_projection (geom_ratios I) h (by rw[ker_geomPoint,ker_geomPoint];exact hd) hD
 rw[ker_geomPoint,ker_geomPoint] at hh
 exact hh
end
end Atlas71.Multi
end
end
/- AtlasPaneDegree71 -/
section
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable{J P:Ideal R}{L:List System}{U V:System}
variable{n i j G C:ℕ}{N:Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable{axis:Bool}{d:ℕ}
namespace Pane
variable(p:Pane)
abbrev π:=generic p.e Ω
abbrev image(P:Ideal R):=P.map p.π
abbrev D:=paddedBox fourSlots (Generic 1) (rest p.o limits)
abbrev jet := liftSystem (Generic 1) p.π «Y»
def β:ℚ:=p.m/88024
def I (P : Ideal R) := mixed P [«Y»,«Y»,p.u] / 88024^2
def H(P:Ideal R):=degreeG P/2+p.I P/(4*p.β)
def surf (P : Ideal R) := mixed P [«Y»,p.u] / 88024
def count(P:Ideal R):=mixed P [p.u]
def W:ℕ:=spaceMass 4 (rest p.o limits)
theorem β_pos:0<p.β:=div_pos (Nat.cast_pos.mpr p.pos) (by norm_num)
theorem W_expr:(p.W:ℚ)=4*p.β*Dual.V*88024^4:=by
 rw[W,spaceMass,Fin.prod_univ_one,p.lim,β,Dual.V]
 norm_num[Nat.factorial]
 ring
theorem dimension(hp:P.IsPrime)(hi:independent p.e P):
  dim (p.image P)+1=dim P:=by
 rw[generic_dimension p.e hp hi,Fintype.card_fin,Nat.add_comm]
theorem center(hp:P.IsPrime)(hi:independent p.e P):
  (p.image P).comap p.π=P:=(generic_prime p.e hp hi).2
theorem prime(hp:P.IsPrime)(hi:independent p.e P):
  (p.image P).IsPrime:=(generic_prime p.e hp hi).1
theorem degree_parent(hp:Parent P axis):
  deg (p.image P) p.D=88024^2*(p.I P+2*p.β*degreeG P):=by
 have hi:=p.ind hp.prime hp.seeds
 have hd:=p.dimension hp.prime hi
 rw[hp.size] at hd
 have he:dim (p.image P)=2:=by omega
 have hf:=jet_good.mul (p.gv.pow p.m)
 have hh:=p.proj hp.prime hi (repeat_pair hf hf) hp.size.le
 rw[deg,he]
 simp only[D,p.frame,List.replicate_succ,List.replicate_zero]
 simp only[List.map_cons,List.map_nil] at hh
 rw[show p.image P=P.map (generic p.e Ω) from rfl,←hh,full_seed p.gu jet_good p.gv hp.size,
  p.drop hp.prime hp.size hp.seeds,p.both hp.size,degreeG,I,β]
 ring
theorem degree_H(hp:Parent P axis):
  deg (p.image P) p.D=88024^2*(4*p.β*p.H P):=by
 rw[p.degree_parent hp,H]
 have:=p.β_pos
 field_simp
 ring
theorem cross_parent(hp:Parent P axis):
  mixed (p.image P) [p.D,p.jet]=88024^2*(p.I P+p.β*degreeG P):=by
 have hi:=p.ind hp.prime hp.seeds
 have hf:=jet_good.mul (p.gv.pow p.m)
 have hh:=p.proj hp.prime hi (repeat_pair hf jet_good) hp.size.le
 simp only[List.map_cons,List.map_nil] at hh
 rw[D,p.frame]
 exact hh.symm.trans (by rw[cross_seed p.gu jet_good p.gv hp.size,p.both hp.size,degreeG,I,β];ring)
theorem degree_surf(hp:Surface P):
  deg (p.image P) p.D=88024*(p.surf P+p.β*surfaceN P):=by
 have hi:=p.ind hp.prime hp.seeds
 have hd:=p.dimension hp.prime hi
 rw[hp.size] at hd
 have he:dim (p.image P)=1:=by omega
 have hf:=jet_good.mul (p.gv.pow p.m)
 have hh := p.proj hp.prime hi (L:=[«Y» * p.v^p.m]) (by simpa [ProperList] using hf) hp.size.le
 rw[deg,he,D,p.frame,List.replicate_succ,List.replicate_zero]
 exact hh.symm.trans (by rw[single_seed p.gu jet_good p.gv hp.size,p.pair hp.size,surf,surfaceN,β];ring)
theorem surf_jet(hp:Surface P):deg (p.image P) p.jet=88024*p.surf P:=by
 have hi:=p.ind hp.prime hp.seeds
 have hd:=p.dimension hp.prime hi
 rw[hp.size] at hd
 have he:dim (p.image P)=1:=by omega
 have hh := p.proj hp.prime hi (L:=[«Y»]) (by simpa [ProperList] using jet_good) hp.size.le
 rw[deg,he,List.replicate_succ,List.replicate_zero]
 exact hh.symm.trans (by rw[mixed_perm (I:=P) (repeat_pair p.gu jet_good) hp.size.le
  (List.Perm.swap «Y» p.u []),surf];ring)
theorem degree_line(hp:Line P):deg (p.image P) p.D=p.count P:=by
 have hd:=p.dimension hp.prime (p.line hp)
 rw[hp.size] at hd
 rw[deg,show dim (p.image P)=0 by omega,List.replicate_zero]
 exact(p.proj hp.prime (p.line hp) (L:=[]) (by simp[ProperList]) hp.size.le).symm
end Pane
end Iris71.Geo
end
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
/- AtlasPart71 -/
noncomputable section
namespace Atlas71.Multi
open Module Finset MvPolynomial Koala73.Geometry Filter
open scoped Classical
variable{σ k:Type} [Field k][Fintype σ]
local notation "R" => MvPolynomial σ k
local notation "M" => idealOfVars σ k
variable{I J:Ideal (MvPolynomial σ k)}{f:MvPolynomial σ k}{m n:ℕ}
variable{i:σ}{w:σ→ℕ}{a b:ℕ}{g:MvPolynomial σ k}{d:σ →₀ ℕ}
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
def partAt(i:σ)(a b:ℕ)(f:R):R:=
 AddMonoidAlgebra.ofCoeff (Finsupp.filter (fun d=>d i%b=0)
  (Finsupp.comapDomain (fun d=>d+Finsupp.single i a) f.coeff
   (fun _ _ _ _ h=>add_right_cancel h)))
theorem partAt_coeff(i:σ)(a b:ℕ)(f:R)(d:σ →₀ ℕ):
  (partAt i a b f).coeff d =
   if d i%b=0 then f.coeff (d+Finsupp.single i a) else 0:=by
 simp only[partAt,AddMonoidAlgebra.coeff_ofCoeff,Finsupp.filter_apply]
 rfl
theorem partAt_add(i:σ)(a b:ℕ)(f g:R):
  partAt i a b (f+g)=partAt i a b f+partAt i a b g:=by
 ext d
 simp only[partAt_coeff,AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
 split<;>simp
def partLinear(i:σ)(a b:ℕ):R →ₗ[k] R where
 toFun:=partAt i a b
 map_add':=partAt_add i a b
 map_smul':=by
  intro c f
  ext d
  simp only[RingHom.id_apply,partAt_coeff,MvPolynomial.coeff_smul]
  split<;>simp
theorem partAt_zero(i:σ)(a b:ℕ):partAt i a b (0:R)=0:=
 map_zero (partLinear i a b)
theorem partAt_take(hd:d i%b=0)(a:ℕ)(x:k):
  partAt i a b (monomial (d+Finsupp.single i a) x)=monomial d x:=by
 ext u
 rw[partAt_coeff,coeff_monomial,coeff_monomial]
 simp only[add_left_inj]
 by_cases hu:d=u
 · subst u;simp[hd]
 · simp[hu,Ne.symm hu]
theorem partAt_skip(ha:a<b)(hd:d i%b≠a)(x:k):
  partAt i a b (monomial d x)=0:=by
 ext u
 rw[partAt_coeff,coeff_monomial,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply]
 split
 next hu=>
  split
  · next he=>
    subst d
    rw[Finsupp.add_apply,Finsupp.single_eq_same,Nat.add_mod,hu,zero_add,
     Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt ha] at hd
    contradiction
  · rfl
 next=>rfl
theorem partAt_mul(ha:a<w i)(f g:R):
  partAt i a (w i) (spread w k f*g)=spread w k f*partAt i a (w i) g:=by
 induction f using MvPolynomial.induction_on' with
 | add f h hf hh=>rw[map_add,add_mul,partAt_add,hf,hh,add_mul]
 | monomial u x=>
  rw[spread_monomial]
  induction g using MvPolynomial.induction_on' with
  | add f h hf hh=>rw[mul_add,partAt_add,hf,hh,partAt_add,mul_add]
  | monomial d y=>
   have he (v:σ →₀ ℕ):(grow w u+v) i%w i=v i%w i:=by
    rw[Finsupp.add_apply,grow_apply,mul_comm (u i),Nat.mul_add_mod]
   by_cases h:d i%w i=a
   · have hm:Finsupp.single i a≤d:=
      Finsupp.single_le_iff.mpr (h.ge.trans (Nat.mod_le _ _))
     let v:=d-Finsupp.single i a
     have hv:v i%w i=0:=by
      have hh:d i-a=w i*(d i/w i):=by
       have:=Nat.mod_add_div (d i) (w i);omega
      rw[show v i=d i-a by simp[v],hh,Nat.mul_mod_right]
     conv=>lhs;rw[←tsub_add_cancel_of_le hm]
     conv=>rhs;rw[←tsub_add_cancel_of_le hm]
     rw[monomial_mul_monomial,←add_assoc,partAt_take ((he v).trans hv),
      partAt_take hv,monomial_mul_monomial]
   rw[monomial_mul_monomial,partAt_skip ha (by rwa[he]),partAt_skip ha h,mul_zero]
theorem partAt_mem(ha:a<w i)(hf:f∈I.map (spread w k)):
  partAt i a (w i) f∈I.map (spread w k):=by
 let Q:=I.map (spread w k)
 suffices ∀g,partAt i a (w i) (g*f)∈Q by simpa[Q] using this 1
 induction hf using Submodule.span_induction with
 | mem f hf=>
  obtain⟨x,hx,rfl⟩:=hf
  intro g
  rw[mul_comm,partAt_mul ha]
  exact Q.mul_mem_right _ (Ideal.mem_map_of_mem _ hx)
 | zero=>intro g;rw[mul_zero,partAt_zero];exact Q.zero_mem
 | add x y _ _ hx hy=>
  intro g
  rw[mul_add,partAt_add];exact Q.add_mem (hx g) (hy g)
 | smul r x _ h=>
  intro g
  rw[smul_eq_mul,←mul_assoc];exact h _
theorem partAt_pow(hf:f∈M^(n+a)):partAt i a b f∈M^n:=by
 apply(mem_pow_idealOfVars_iff' _ _).mpr
 intro d hd
 rw[partAt_coeff]
 split
 · exact(mem_pow_idealOfVars_iff' _ _).mp hf _ (by rw[map_add,Finsupp.degree_single];omega)
 rfl
theorem partAt_hom(i:σ)(a b n:ℕ)(f:R):
  partAt i a b (homogeneousComponent (n+a) f) =
   homogeneousComponent n (partAt i a b f):=by
 ext d
 rw[partAt_coeff,coeff_homogeneousComponent,coeff_homogeneousComponent,partAt_coeff,
  map_add,Finsupp.degree_single]
 simp only[add_left_inj]
 split_ifs<;>simp_all
theorem partAt_tangent(ha:a<w i)(hf:f∈tangent (I.map (spread w k))):
  partAt i a (w i) f∈tangent (I.map (spread w k)):=by
 intro n
 have h:homogeneousComponent (n+a) f∈I.map (spread w k)⊔M^(n+a+1):=hf _
 rw[←partAt_hom]
 obtain⟨x,hx,y,hy,he⟩:=Submodule.mem_sup.mp h
 rw[←he,partAt_add]
 exact Submodule.add_mem_sup (partAt_mem ha hx) (partAt_pow (by rwa[show n+1+a=n+a+1 by omega]))
end Atlas71.Multi
end
/- AtlasCoords71 -/
noncomputable section
namespace Atlas71.Multi
set_option backward.isDefEq.respectTransparency false
open Module Finset MvPolynomial Koala73.Geometry Filter
open scoped Classical
variable{σ k:Type} [Field k][Finite σ]
local notation "Poly" => MvPolynomial σ k
local notation "M" => idealOfVars σ k
variable{I J:Ideal (MvPolynomial σ k)}{f:MvPolynomial σ k}{m n:ℕ}
open Algebra
open scoped nonZeroDivisors
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
theorem large_prime(h:I≠ ⊤):
  ∃P:Ideal Poly,P.IsPrime∧I≤P∧dim P=dim I:=by
 haveI:Nontrivial (Poly ⧸ I):=Ideal.Quotient.nontrivial_iff.mpr h
 obtain⟨d,g,hg,hfin⟩:=exists_finite_inj_algHom_of_fg k (Poly ⧸ I)
 have hd:dim I=d:=by
  simpa[dim,Nat.card_fin] using
   natDegree_affineHilbertPolynomial_eq_card_of_finite_of_injective g hfin hg
 let U:=(MvPolynomial (Fin d) k)⁰.map g
 have hud:Disjoint (↑(⊥ : Ideal (Poly ⧸ I)):Set (Poly ⧸ I)) ↑U:=by
  apply Set.disjoint_left.mpr
  rintro _ hx ⟨y,hy,rfl⟩
  exact mem_nonZeroDivisors_iff_ne_zero.mp hy ((map_eq_zero_iff g hg).mp hx)
 obtain⟨Q,hq,_,hQ⟩:=Ideal.exists_le_prime_disjoint ⊥ U hud
 let P:=Q.comap (Ideal.Quotient.mkₐ k I)
 have hP:P.IsPrime:=hq.comap _
 have he:I≤P:=fun x hx=>
  show Ideal.Quotient.mk I x∈Q from (Ideal.Quotient.eq_zero_iff_mem.mpr hx).symm ▸ Q.zero_mem
 let ψ:=(Ideal.Quotient.mkₐ k Q).comp g
 have hψ:Function.Injective ψ:=by
  apply(injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra hz
  exact Set.disjoint_left.mp hQ (show g x∈Q from Ideal.Quotient.eq_zero_iff_mem.mp hx)
   ⟨x,mem_nonZeroDivisors_iff_ne_zero.mpr hz,rfl⟩
 let φ:=(Ideal.Quotient.mkₐ k Q).comp (Ideal.Quotient.mkₐ k I)
 have hs:Function.Surjective φ:=Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
 let ξ:=Ideal.Quotient.liftₐ P φ (fun _ hx=>Ideal.Quotient.eq_zero_iff_mem.mpr hx)
 have hξ:Function.Surjective ξ:=by
  intro x
  obtain⟨y,rfl⟩:=hs x
  exact⟨Ideal.Quotient.mk P y,rfl⟩
 have ht₁:=trdeg_le_of_injective (R:=k) (A:=MvPolynomial (Fin d) k) (A':=(Poly ⧸ I) ⧸ Q) ψ hψ
 have ht₂:=trdeg_le_of_surjective (R:=k) (A:=Poly ⧸ P) (A':=(Poly ⧸ I) ⧸ Q) ξ hξ
 have ht:=ht₁.trans ht₂
 rw[quotient_dimension hP] at ht
 exact⟨P,hP,he,le_antisymm (dim_anti he) (by rw[hd];simpa[Cardinal.mk_fin] using ht)⟩
theorem independent_vars(hp:I.IsPrime)(hn:dim I=n):
  ∃v:Fin n→σ,Function.Injective v ∧
   Function.Injective ((Ideal.Quotient.mkₐ k I).comp (rename v)):=by
 let q:=Ideal.Quotient.mkₐ k I
 let x : σ → Poly ⧸ I := fun i => q («X» i)
 let U:=Algebra.adjoin k (Set.range x)
 have hu:∀z:Poly ⧸ I,z∈U:=by
  intro z
  obtain⟨f,rfl⟩:=Ideal.Quotient.mk_surjective z
  change q f∈U
  induction f using MvPolynomial.induction_on with
  | C a=>exact U.algebraMap_mem a
  | add f g hf hg=>rw[map_add];exact U.add_mem hf hg
  | mul_X f i hf=>
   rw[map_mul];exact U.mul_mem hf (Algebra.subset_adjoin ⟨i,rfl⟩)
 haveI:Algebra.IsAlgebraic U (Poly ⧸ I):=by
  constructor
  intro z
  exact(show IsIntegral U (algebraMap U (Poly ⧸ I) ⟨z,hu z⟩) from isIntegral_algebraMap).isAlgebraic
 obtain⟨s,hs,hb⟩:=exists_isTranscendenceBasis_subset (R:=k) (Set.range x)
 have hc:=hb.cardinalMk_eq_trdeg
 rw[quotient_dimension hp,hn] at hc
 let e:Fin n ≃ s:=Classical.choice (Cardinal.eq.mp (by rw[Cardinal.mk_fin,hc]))
 choose v hv using fun i=>show ∃j,x j=(e i).val from hs (e i).property
 have h:AlgebraicIndependent k (x ∘ v):=by
  rw[show x ∘ v=(fun u:s=>u.val) ∘ e by funext i;exact hv i]
  exact hb.1.comp e e.injective
 refine⟨v,h.injective.of_comp,?_⟩
 have he:q.comp (rename v)=aeval (x ∘ v):=by ext i;simp[x]
 rw[show Ideal.Quotient.mkₐ k I=q from rfl,he]
 exact algebraicIndependent_iff_injective_aeval.mp h
end Atlas71.Multi
end
section
set_option maxHeartbeats 1250000
section
set_option maxRecDepth 10000
noncomputable section
namespace Atlas71.Multi
open Module Finset MvPolynomial Koala73.Geometry Filter
open scoped Classical
variable{σ k:Type} [Field k][Fintype σ]
local notation "R" => MvPolynomial σ k
local notation "M" => idealOfVars σ k
variable{I J:Ideal (MvPolynomial σ k)}{f:MvPolynomial σ k}{m n:ℕ}
variable{i:σ}{w:σ→ℕ}{a b:ℕ}{g:MvPolynomial σ k}{d:σ →₀ ℕ}
variable{v:Fin n→σ}{j:σ}
/- AtlasTags71 -/
section
theorem partAt_extract(hf:i∉f.vars)(u a:Fin b):
  partAt i a b (f*MvPolynomial.X i^(u:ℕ))=if u=a then f else 0:=by
 change partLinear i a b _=_
 rw[as_sum f,Finset.sum_mul,map_sum]
 by_cases he:u=a
 · subst u
   rw[if_pos rfl]
   refine sum_congr rfl fun d hd=> ?_
   rw[←monomial_add_single]
   exact partAt_take (by rw[mem_support_notMem_vars_zero hd hf,Nat.zero_mod]) _ _
 rw[if_neg he]
 refine sum_eq_zero fun d hd=> ?_
 rw[←monomial_add_single]
 apply partAt_skip a.isLt
 simp only[Finsupp.add_apply,mem_support_notMem_vars_zero hd hf,zero_add,Finsupp.single_eq_same,
  Nat.mod_eq_of_lt u.isLt]
 exact fun h=>he (Fin.ext h)
theorem no_var(h:∀t,v t≠i)(f:MvPolynomial (Fin n) k):
  i∉(rename v f).vars:=by
 intro he
 obtain⟨t,_,ht⟩:=mem_vars_rename _ _ he
 exact h _ ht
theorem partAt_independent(he:i≠j)(hi:∀t,v t≠i)(hj:∀t,v t≠j)
  (hq:Function.Injective ((Ideal.Quotient.mkₐ k (tangent (I.map (spread w k)))).comp (rename v)))
  (z:Fin (w i)×Fin (w j)→MvPolynomial (Fin n) k)
  (hz:(∑u,rename v (z u)*MvPolynomial.X j^(u.2:ℕ)*MvPolynomial.X i^(u.1:ℕ)) ∈
   tangent (I.map (spread w k))):∀u,z u=0:=by
 intro a
 have ht:=partAt_tangent a.1.isLt hz
 have ht':=partAt_tangent a.2.isLt ht
 change partLinear j a.2 (w j) (partLinear i a.1 (w i) _)∈_ at ht'
 rw[map_sum,map_sum] at ht'
 have hf (u:Fin (w i)×Fin (w j)):
   i∉(rename v (z u)*MvPolynomial.X j^(u.2:ℕ)).vars:=by
  rw[mem_vars_iff_degreeOf_ne_zero,degreeOf_mul_X_pow_of_ne _ he,
   ←mem_vars_iff_degreeOf_ne_zero]
  exact no_var hi _
 have hh (u:Fin (w i)×Fin (w j)):
   partLinear j a.2 (w j) (partLinear i a.1 (w i)
    (rename v (z u)*MvPolynomial.X j^(u.2:ℕ)*MvPolynomial.X i^(u.1:ℕ))) =
   if u=a then rename v (z u) else 0:=by
  change partAt j _ _ (partAt i _ _ _)=_
  rw[partAt_extract (hf u)]
  by_cases h:u.1=a.1
  · rw[if_pos h,partAt_extract (no_var hj _)]
    simp only[Prod.ext_iff,h,true_and]
  rw[if_neg h,partAt_zero,if_neg (fun h'=>h (congrArg Prod.fst h'))]
 simp only[hh,sum_ite_eq',mem_univ,ite_true] at ht'
 exact(map_eq_zero_iff _ hq).mp (Ideal.Quotient.eq_zero_iff_mem.mpr ht')
def tagSpace(v:Fin n→σ)(i j:σ)(w:σ→ℕ)(k:Type)[Field k](m:ℕ):
  (Fin (w i)×Fin (w j)→ restrictTotalDegree (Fin n) k m) →ₗ[k] MvPolynomial σ k where
 toFun z:= ∑u,rename v (z u).val*MvPolynomial.X j^(u.2:ℕ)*MvPolynomial.X i^(u.1:ℕ)
 map_add':=by
  intro z r
  simp only[Pi.add_apply,Submodule.coe_add,map_add,add_mul,sum_add_distrib]
 map_smul':=by
  intro c z
  simp only[Pi.smul_apply,SetLike.val_smul,map_smul,smul_mul_assoc,Finset.smul_sum,RingHom.id_apply]
theorem tag_rank(he:i≠j)(hi:∀t,v t≠i)(hj:∀t,v t≠j)
  (hq:Function.Injective ((Ideal.Quotient.mkₐ k (tangent (I.map (spread w k)))).comp (rename v)))
  (m:ℕ):
  w i*w j*affineHilbertFunction (⊥ : Ideal (MvPolynomial (Fin n) k)) m ≤
   affineHilbertFunction (tangent (I.map (spread w k))) (m+(w i+w j)):=by
 let J:=tangent (I.map (spread w k))
 let F:=(Ideal.Quotient.mkₐ k J).toLinearMap.comp (tagSpace v i j w k m)
 have ht:Function.Injective F:=by
  apply(injective_iff_map_eq_zero F).mpr
  intro z hz
  have hh:=partAt_independent he hi hj hq (fun u=>(z u).val)
   (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  exact funext fun u=>Subtype.ext (hh u)
 have hl:LinearMap.range F≤quotientDegreeLE J (m+(w i+w j)):=by
  rintro _ ⟨z,rfl⟩
  apply mk_mem_quotientDegreeLE
  apply totalDegree_finsetSum_le
  intro u _
  refine(totalDegree_mul _ _).trans ?_
  refine(add_le_add (totalDegree_mul _ _) le_rfl).trans ?_
  rw[totalDegree_X_pow,totalDegree_X_pow]
  have h0:=(z u).property
  rw[mem_restrictTotalDegree] at h0
  have hh:=(totalDegree_rename_le v (z u).val).trans h0
  omega
 have hh:=Submodule.finrank_mono hl
 rw[LinearMap.finrank_range_of_inj ht,Module.finrank_pi_fintype,sum_const,card_univ,smul_eq_mul,Fintype.card_prod,
  Fintype.card_fin,Fintype.card_fin] at hh
 refine(Nat.mul_le_mul_left _ ?_).trans hh
 exact Submodule.finrank_map_le _ _
end
/- AtlasTagCost71 -/
section
theorem lower_cost(I:Ideal R)(hI:dim I≤n)(a b:ℕ)
  (h:∀m,b*affineHilbertFunction (⊥ : Ideal (MvPolynomial (Fin n) k)) m ≤
   affineHilbertFunction I (m+a)):(b:ℚ)≤cost I n:=by
 let J:=(⊥ : Ideal (MvPolynomial (Fin n) k))
 let P:=Polynomial.C (b:ℚ)*affineHilbertPolynomial J
 let Q:=Polynomial.taylor (a:ℚ) (affineHilbertPolynomial I)
 have hj:dim J=n:=(dim_zero_ideal _ _).trans (Fintype.card_fin _)
 have hp:P.natDegree≤n:=(Polynomial.natDegree_C_mul_le _ _).trans hj.le
 have hq:Q.natDegree≤n:=by unfold Q;rw[Polynomial.natDegree_taylor];exact hI
 have ht:∀ᶠ m:ℕ in atTop,P.eval (m:ℚ)≤Q.eval (m:ℚ):=by
  obtain⟨s,hs⟩:=eventually_atTop.mp (eventually_eval_affineHilbertPolynomial I)
  filter_upwards [eventually_eval_affineHilbertPolynomial J,eventually_ge_atTop s] with m hm hn
  unfold P Q
  rw[Polynomial.eval_mul,Polynomial.eval_C,hm,Polynomial.taylor_eval,←Nat.cast_add,hs _ (by omega)]
  exact_mod_cast h m
 have hc:=Polynomial.coeff_le_of_natDegree_le_of_eventually_eval_natCast_le hp hq ht
 unfold P Q at hc
 rw[Polynomial.coeff_taylor_of_natDegree_le _ hI,Polynomial.coeff_C_mul] at hc
 have he:cost J n=1:=by
  have hh:=cost_at_dim J
  rw[hj] at hh
  exact hh.trans affineDegree_bot
 have hh:=mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α:=ℚ) n.factorial)
 rw[mul_left_comm] at hh
 unfold cost at he ⊢
 rwa[he,mul_one] at hh
theorem tag_cost(he:i≠j)(hi:∀t,v t≠i)(hj:∀t,v t≠j)
  (hd:dim (tangent (I.map (spread w k)))=n)
  (hq:Function.Injective ((Ideal.Quotient.mkₐ k (tangent (I.map (spread w k)))).comp (rename v))):
  ((w i*w j:ℕ):ℚ)≤localCost (I.map (spread w k)) n:=
 lower_cost _ hd.le _ _ (tag_rank he hi hj hq)
end
end Atlas71.Multi
end
end
section
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry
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
variable[Fintype σ]{N:Net K σ}
/- AtlasMissing71 -/
section
variable  {n b r:ℕ}
variable{c p:ℕ}{u:Finset σ}
variable{i j:σ}
variable{v:Fin n→σ}
omit [Fintype σ] in
theorem branch_vars(δ:A →ₐ[K] L)(w:σ→ℕ)(v:Fin n→σ)
  (f:MvPolynomial (Fin n) K):
  branch δ w (rename v f) =
   rename v (branch (δ.comp (rename v)) (w ∘ v) f):=by
 induction f using MvPolynomial.induction_on with
 | C a=>rw[rename_C,branch_C,branch_C,rename_C]
 | add f g hf hg=>rw[map_add,map_add,hf,hg,map_add,map_add]
 | mul_X f i hf=>
  rw[map_mul,map_mul,hf,rename_X,branch_X,map_mul,map_mul,branch_X,map_add,map_pow,
   rename_C,rename_X,AlgHom.comp_apply,rename_X];rfl
theorem branch_lead(δ:A →ₐ[K] L)(hw:∀i,0<w i)(hf:f≠0)(hi:f∈I):
  ∃a:ℕ,homogeneousComponent a (branch δ w f)∈tangent (I.map (branch δ w)) ∧
   homogeneousComponent a (branch δ w f)≠0:=by
 let d:=orderAt δ w f
 have he:=(branch_cost (δ:=δ) (t:=d) hw hf).mpr le_rfl
 rw[thick_at_zero] at he
 have hx:=symbol_lift he
 refine⟨d,front_symbol ?_,?_⟩
 · have hy:=(I.map (branch δ w)⊔idealOfVars σ L^(d+1)).sub_mem
    (Ideal.mem_sup_left (Ideal.mem_map_of_mem (branch δ w) hi)) (Ideal.mem_sup_right hx)
   simpa using hy
 · intro h
   rw[h,sub_zero,←thick_at_zero,branch_cost hw hf] at hx
   exact(Nat.not_succ_le_self d) hx
theorem branch_indep(hw:∀i,0<w i)(hv:Function.Injective v)
  (h:Function.Injective ((Ideal.Quotient.mkₐ L (tangent (I.map (branch δ w)))).comp (rename v))):
  Function.Injective ((Ideal.Quotient.mkₐ K I).comp (rename v)):=by
 apply(injective_iff_map_eq_zero _).mpr
 intro g hg
 have hh:rename v g∈I:=Ideal.Quotient.eq_zero_iff_mem.mp hg
 by_contra hn
 obtain⟨a,ha,hn'⟩:=branch_lead δ hw ((map_ne_zero_iff _ (rename_injective v hv)).mpr hn) hh
 rw[branch_vars,←rename_homogeneousComponent] at ha hn'
 have hz:=(injective_iff_map_eq_zero _).mp h _ (Ideal.Quotient.eq_zero_iff_mem.mpr ha)
 exact hn' (by rw[hz,map_zero])
def NormalFloor(I:Ideal A)(w:σ→ℕ)(n b:ℕ):=
 ∀v:Fin n→σ,Function.Injective v →
  Function.Injective ((Ideal.Quotient.mkₐ K I).comp (rename v)) →
   ∃i j,i≠j∧(∀a,v a≠i)∧(∀a,v a≠j)∧b≤w i*w j
theorem NormalFloor.bound[IsAlgClosed K](hw:∀i,0<w i)(hp:I.IsPrime)
  (hi:I≤RingHom.ker δ)(hd:dim I=n)(hn:0<n)
  (hs:dim (tangent (I.map (branch δ w)))≤n)(h:NormalFloor I w n b):
  (b:ℚ)≤localCost (I.map (branch δ w)) n:=by
 have he:=le_antisymm hs (hd.ge.trans (weighted_dim hw hp hi))
 have ht:tangent (I.map (branch δ w))≠ ⊤ := by
  intro hx
  rw[hx,dim,affineHilbertPolynomial_top,Polynomial.natDegree_zero] at he
  omega
 obtain⟨P,hp',hP,hk⟩:=large_prime ht
 obtain⟨v,hv,hq⟩:=independent_vars hp' (hk.trans he)
 have hv':Function.Injective ((Ideal.Quotient.mkₐ L (tangent (I.map (branch δ w)))).comp
   (rename v)):=by
  apply(injective_iff_map_eq_zero _).mpr
  intro g hg
  exact(injective_iff_map_eq_zero _).mp hq g (Ideal.Quotient.eq_zero_iff_mem.mpr
   (hP (Ideal.Quotient.eq_zero_iff_mem.mp hg)))
 obtain⟨i,j,hij,hi',hj',he'⟩:=h v hv (branch_indep hw hv hv')
 rw[weighted_image] at he hv' ⊢
 exact(Nat.cast_le.mpr he').trans (tag_cost hij hi' hj' he hv')
theorem fresh_slot(v:Fin n→σ)(hn:n<Fintype.card σ):
  ∃i, ∀a,v a≠i:=by
 by_contra! h
 exact hn.not_ge (by simpa using Fintype.card_le_of_surjective v h)
theorem fresh_second(v:Fin n→σ)(hn:n+2≤Fintype.card σ)(i:σ):
  ∃j,i≠j∧ ∀a,v a≠j:=by
 obtain⟨j,hj⟩:=fresh_slot (Fin.cons i v) (by omega)
 exact⟨j,by simpa using hj 0,fun a=>by simpa using hj a.succ⟩
theorem NormalFloor.base(I:Ideal A)(hw:∀j,c≤w j)
  (hn:n+2≤Fintype.card σ):NormalFloor I w n (c*c):=by
 intro v _ _
 obtain⟨i,hi⟩:=fresh_slot v (by omega)
 obtain⟨j,hij,hj⟩:=fresh_second v hn i
 exact⟨i,j,hij,hi,hj,Nat.mul_le_mul (hw i) (hw j)⟩
theorem NormalFloor.relation(hw:∀j,c≤w j)
  (hn:n+2≤Fintype.card σ){l:Type}{s:l→σ}
  (hs:Function.Injective s)(hh:∀i,b≤w (s i))
  (hr:I.comap (rename s:MvPolynomial l K →ₐ[K] A)≠ ⊥):
  NormalFloor I w n (b*c):=by
 intro v _ hv
 have ht:∃t, ∀a,v a≠s t:=by
  by_contra! h
  choose y hy using h
  have he:v ∘ y=s:=funext hy
  obtain⟨f,hf,h₀⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hr
  have h₁:rename v (rename y f)∈I:=by rw[rename_rename,he];exact hf
  have h₂:=(injective_iff_map_eq_zero _).mp hv _ (Ideal.Quotient.eq_zero_iff_mem.mpr h₁)
  have hy':Function.Injective y:=Function.Injective.of_comp
   (show Function.Injective (v ∘ y) from he.symm ▸ hs)
  exact h₀ ((injective_iff_map_eq_zero _).mp (rename_injective y hy') f h₂)
 obtain⟨t,ht⟩:=ht
 obtain⟨j,hij,hj⟩:=fresh_second v hn (s t)
 exact⟨s t,j,hij,ht,hj,Nat.mul_le_mul (hh t) (hw j)⟩
end
/- AtlasLedger71 -/
section
variable[Finite τ]{n b r:ℕ}
variable{c p:ℕ}{u:Finset σ}
def Accounts(Q:Probe N π J n b)(r:ℕ):=
 ∀P:Ideal B,P.IsPrime→ P≤J→dim (P.comap π)=dim P+r→0<dim P+r →
  ∀a,NormalFloor (P.comap π) N.w (dim P+r) a→(a:ℚ)≤Q.T.mass (dim P) P
theorem get_exact_probe[IsAlgClosed K][Fact p.Prime][CharP K p]
  (hπ:Restriction π)(hj:J.IsPrime)(ha:N.Valid p)
  (hs:letI:=hj.comap π;Solves (geomPoint (J.comap π)) N.w u)
  (hb:∀i∈u,N.w i≤c)(hd:dim (J.comap π)≤u.card)
  (hn:dim J+r=dim (J.comap π))(hn':Fintype.card σ=n+r)
  (hm:normalProduct N.w u*c^(u.card-dim (J.comap π))≤b):
  ∃Q:Probe N π J n b,Accounts Q r:=by
 letI:=hj.comap π
 let δ:=geomPoint (J.comap π)
 have he:RingHom.ker δ=J.comap π:=ker_geomPoint _
 have hc:=hπ.chart N.bound hj he
 obtain⟨v,hv,hvd,hvb⟩:=Solves.complete p hs N.bound hb (by rw[ker_geomPoint];exact hd)
 have hu:=hv.limit N.bound
 rw[ker_geomPoint] at hvd hvb
 rw[ker_geomPoint,hvd,←hn] at hu
 obtain⟨h₁,h₂⟩:=local_cmp _ hu
 have hx:dim (tangent (chartIdeal π.toRingHom (branch δ N.w) J))≤dim J+r:=h₁
 letI:=through_char K (FractionRing (A ⧸ J.comap π)) p
 refine⟨⟨hc.test hj r hx,rfl,test_initial hc hj hx hπ.1 hn',?_,?_,?_,?_,?_⟩,?_⟩
 · rw[test_formula];exact h₂.trans (Nat.cast_le.mpr (hvb.trans hm))
 · intro f hf
   rw[van_eq N (hj.comap π)]
   exact chart_direct π.toRingHom ((branch_cost N.bound hf).mpr le_rfl)
 · intro x t h ht
   exact chart_above hc hj h ht
 · intro t ht x hx'
   have hh:=N.branch_hull hc ha ht (Ideal.subset_span hx')
   rw[he] at hh
   exact hh
 · intro t ht x y f he' hf g hg
   rw[van_eq N (hj.comap π)]
   have hh:=N.branch_discount hπ hc ha ht hf he' (Ideal.subset_span hg)
   rw[he] at hh
   exact hh
 · intro P hp h' hd' hh a ha
   have hs':dim (tangent (chartIdeal π.toRingHom (branch δ N.w) P))≤dim P+r:=
    (hc.test hj r hx).dimension P
   exact NormalFloor.bound (δ:=δ) N.bound (hp.comap π) (by rw[he];exact Ideal.comap_mono h')
    hd' hh hs' ha
end
end Atlas71.Multi
end
/- AtlasWeigh71 -/
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical
open Atlas71.Multi Koala73.Geometry MvPolynomial Finset
open Iris71.Geo
open scoped Classical
variable{h a b G C n r d l:ℕ}{N:Net Ω (Fin 5)}{P:Ideal R}
variable{τ F:Type} [Field F][Algebra Ω F][Finite τ]
variable{π:R →ₐ[Ω] MvPolynomial τ F}{J:Ideal (MvPolynomial τ F)}
variable{axis:Bool}
structure Weigh(N:Net Ω (Fin 5)) (G C:ℕ):Prop where
 valid:N.Valid p7000
 high:∀i,N.w i≤G
 low:∀i,C≤N.w i
 jet:∀j,N.w (xSlot slots j)=G
 first:N.w 3=C
 second:N.w 4=C
theorem Scale.weigh(s:Scale h a b) (g w t):
  Weigh (s.net g w t) (3*h*a) (3*h*b):=by
 refine⟨s.valid,?_,s.le,?_,rfl,rfl⟩
 · intro i
   change weights h a b i≤_
   fin_cases i<;>simp[weights,loadWeights]<;>exact Nat.mul_le_mul_left _ s.heavy.le
 · intro i;fin_cases i<;>rfl
def normal2(axis:Bool)(G C:ℕ):=if axis then C*C else G*C
theorem Weigh.pos(q:Weigh N G C):0<C:=q.first ▸ N.bound 3
theorem Weigh.floor(q:Weigh N G C)(hp:Parent P axis):
  NormalFloor P N.w 3 (normal2 axis G C):=by
 cases axis with
 | true=>exact NormalFloor.base _ q.low (by decide)
 | false=>
  apply NormalFloor.relation (s:=xSlot slots) q.low (by decide)
   (fun _ _ h=>Sum.inl.inj (slots.injective h)) (fun i=>(q.jet i).ge)
  intro he
  have hj:dim (jetIdeal P)=2:=hp.jets
  rw[jetIdeal,he,dim_zero_ideal,Fintype.card_fin] at hj
  omega
section
variable{σ K L:Type} [Field K][Field L][Algebra K L][Fintype σ] [deq:DecidableEq σ]
variable{i j:σ}{w:σ→ℕ}{u:Finset σ}
variable{f g:MvPolynomial σ K}{δ:MvPolynomial σ K →ₐ[K] L}
theorem exp_erase(w:σ→ℕ)(hi:i∈u):
  normalProduct w (u.erase i)=normalProduct w u*w i:=by
 have he:deq=(fun _ _=>Classical.propDecidable _):=Subsingleton.elim _ _
 rw[he];exact normalProduct_erase w hi
theorem exp_one(hw:∀i,0<w i)
  (hf:f∈RingHom.ker δ)(h₁:pderiv i f∉RingHom.ker δ):
  Solves δ w (univ.erase i):=by
 have he:deq=(fun _ _=>Classical.propDecidable _):=Subsingleton.elim _ _
 rw[he];exact solves_one hw hf h₁
theorem exp_two(hw:∀i,0<w i)(hf:f∈RingHom.ker δ)(hg:g∈RingHom.ker δ)
  (hne:i≠j)(hdet:pderiv i f*pderiv j g-pderiv j f*pderiv i g∉RingHom.ker δ):
  Solves δ w ((univ.erase i).erase j):=by
 have he:deq=(fun _ _=>Classical.propDecidable _):=Subsingleton.elim _ _
 rw[he];exact solves_two hw hf hg hne hdet
end
def jetPlaces:Finset (Fin 5):=(univ.erase 3).erase 4
theorem Weigh.solves(q:Weigh N G C)(hp:P.IsPrime)(h:TwoLight P):
  letI:=hp;Solves (geomPoint P) N.w jetPlaces:=by
 let:=hp
 obtain⟨f,hf,g,hg,hfg⟩:=h
 exact exp_two (δ:=geomPoint P) (i:=3) (j:=4) (f:=f) (g:=g) N.bound (by rw[ker_geomPoint];exact hf)
  (by rw[ker_geomPoint];exact hg) (by norm_num) (by rw[ker_geomPoint];exact hfg)
theorem Weigh.outside(q:Weigh N G C):∀k∉jetPlaces,N.w k≤C:=by
 intro k hk
 fin_cases k<;>first | exact q.first.le | exact q.second.le | exact False.elim (hk (by simp[jetPlaces]))
theorem Weigh.two(q:Weigh N G C)(hπ:Restriction π)(hj:J.IsPrime)
  (h:TwoLight (J.comap π))(hd:dim (J.comap π)≤3)
  (hn:dim J+r=dim (J.comap π))(hn':5=n+r):
  ∃Q:Probe N π J n (C*C*G^(3-dim (J.comap π))),Accounts Q r:=by
 have hc:jetPlaces.card=3:=by simp[jetPlaces]
 apply get_exact_probe hπ hj q.valid (q.solves (hj.comap π) h) (fun i _=>q.high i)
  (hd.trans hc.ge) hn ((Fintype.card_fin _).trans hn')
 rw[hc,jetPlaces]
 erw [exp_erase N.w (show(4:Fin 5)∈univ.erase 3 by simp),
  exp_erase N.w (mem_univ (3:Fin 5))]
 rw[q.first,q.second,show normalProduct N.w univ=1 by simp[normalProduct],one_mul]
theorem Weigh.one(q:Weigh N G C)(hπ:Restriction π)(hj:J.IsPrime)
  (h:OneLight (J.comap π))(hd:dim (J.comap π)=3)
  (hn:dim J+r=dim (J.comap π))(hn':5=n+r):
  ∃Q:Probe N π J n (G*C),Accounts Q r:=by
 obtain⟨f,hf,hg⟩:=h
 obtain⟨i,hi,hw⟩:∃i,pderiv i f∉J.comap π∧N.w i=C:=by
  rcases hg with ht|ht
  · exact⟨3,ht,q.first⟩
  · exact⟨4,ht,q.second⟩
 have he:(univ.erase i).card=4:=by simp
 refine get_exact_probe (u:=univ.erase i) hπ hj q.valid ?_ (fun j _=>q.high j)
  (by omega) hn ((Fintype.card_fin _).trans hn') ?_
 · let:=hj.comap π
   apply exp_one (f:=f) N.bound
   · rwa[ker_geomPoint]
   · rwa[ker_geomPoint]
 · erw [exp_erase N.w (mem_univ i)]
   rw[he,hd,hw,show normalProduct N.w univ=1 by simp[normalProduct],one_mul,
    show 4-3=1 by decide,pow_one,mul_comm]
theorem Weigh.parent(q:Weigh N G C)(hπ:Restriction π)
  (hj:J.IsPrime)(hp:Parent (J.comap π) axis)
  (hn:dim J+r=dim (J.comap π))(hn':5=n+r):
  ∃Q:Probe N π J n (normal2 axis G C),Accounts Q r:=by
 cases axis with
 | false=>exact q.one hπ hj hp.light hp.size hn hn'
 | true=>
  have hu:=q.two hπ hj hp.light hp.size.le hn hn'
  rw[hp.size,Nat.sub_self,pow_zero,mul_one] at hu
  exact hu
end Atlas71.Physical
end
end
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable{σ K L:Type} [Field K][Field L][Algebra K L]
local notation "A" => MvPolynomial σ K
section
local notation "B" => MvPolynomial σ L
variable{w:σ→ℕ}{s t n b p q:ℕ}{x:σ→K}
variable{f g:MvPolynomial σ K}{d a:σ →₀ ℕ}
variable{I:Ideal (MvPolynomial σ K)}{δ:MvPolynomial σ K →ₐ[K] L}
variable{u v:Finset σ}{i:σ}
/- AtlasIsle71 -/
section
def stays(u:Finset σ)(q:ℕ)(d:σ →₀ ℕ):= ∀i∈u,q∣d i
def isle(u:Finset σ)(q:ℕ):A →ₗ[K] A where
 toFun f:=AddMonoidAlgebra.ofCoeff (Finsupp.filter (stays u q) f.coeff)
 map_add' f g:=by
  ext d
  simp only[Finsupp.filter_apply,
   AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
  split<;>simp
 map_smul' c f:=by
  ext d
  simp only[RingHom.id_apply,Finsupp.filter_apply,
   AddMonoidAlgebra.coeff_smul,Finsupp.smul_apply]
  split<;>simp
theorem isle_coeff(u:Finset σ)(q:ℕ)(f:A)(d:σ →₀ ℕ):
  (isle u q f).coeff d=if stays u q d then f.coeff d else 0:=by
 simp[isle,Finsupp.filter_apply]
theorem isle_monomial(u:Finset σ)(q:ℕ)(d:σ →₀ ℕ)(c:K):
  isle u q (monomial d c)=if stays u q d then monomial d c else 0:=by
 ext a
 rw[isle_coeff]
 by_cases h:d=a
 · subst a;split<;>simp
 · split_ifs<;>simp[coeff_monomial,h]
theorem isle_fix(h:∀d∈f.support,stays u q d):isle u q f=f:=by
 ext d;rw[isle_coeff]
 split
 · rfl
 next hd=>exact(not_ne_iff.mp (mt mem_support_iff.mpr (mt (h d) hd))).symm
theorem isle_mem(h:d∈(isle u q f).support):d∈f.support∧stays u q d:=by
 rw[mem_support_iff,isle_coeff] at h
 split at h
 next hy=>exact⟨mem_support_iff.mpr h,hy⟩
 contradiction
theorem isle_sub(h:v⊆u)(hd:b∣q)(f:A):
  isle u q (isle v b f)=isle u q f:=by
 ext d;rw[isle_coeff,isle_coeff,isle_coeff]
 by_cases he:stays u q d
 · have hh:stays v b d:=fun j hj=>hd.trans (he _ (h hj))
   simp[he,hh]
 simp[he]
theorem isle_swap(u v:Finset σ)(q b:ℕ)(f:A):
  isle u q (isle v b f)=isle v b (isle u q f):=by
 ext d;simp only[isle_coeff];split_ifs<;>rfl
theorem isle_join(u v:Finset σ)(q:ℕ)(f:A):
  isle (u ∪ v) q f=isle u q (isle v q f):=by
 ext d;simp only[isle_coeff]
 have he:stays (u ∪ v) q d↔stays u q d∧stays v q d:=by simp[stays];grind
 rw[he];split_ifs<;>tauto
omit [Algebra K L] in
theorem isle_map(φ:K →+* L)(u:Finset σ)(q:ℕ)(f:A):
  isle u q (MvPolynomial.map φ f)=MvPolynomial.map φ (isle u q f):=by
 ext d;rw[isle_coeff,coeff_map,coeff_map,isle_coeff]
 split<;>simp
theorem isle_mul(h:stays u q a)(c:K)(f:A):
  isle u q (monomial a c*f)=monomial a c*isle u q f:=by
 induction f using MvPolynomial.induction_on' with
 | add f g hf hg=>rw[mul_add,map_add,hf,hg,map_add,mul_add]
 | monomial d y=>
  have he:stays u q (a+d)↔stays u q d:=by
   simp only[stays,Finsupp.add_apply]
   exact forall_congr' fun j=>forall_congr' fun hj=>⟨fun ho=>by simpa using Nat.dvd_sub ho (h _ hj),fun ho=>Nat.dvd_add (h _ hj) ho⟩
  rw[monomial_mul_monomial,isle_monomial,isle_monomial,he]
  split<;>simp[monomial_mul_monomial]
theorem isle_C(u:Finset σ)(q:ℕ)(c:K)(f:A):
  isle u q (C c*f)=C c*isle u q f:=isle_mul (a:=0) (by simp[stays]) c f
theorem isle_pow(hp:0<p)[Fact p.Prime][CharP K p]
  (u:Finset σ)(q:ℕ)(f:A):
  isle u (p*q) (f^p)=(isle u q f)^p:=by
 induction f using MvPolynomial.induction_on' with
 | add f g hf hg=>rw[add_pow_char,map_add,hf,hg,map_add,add_pow_char]
 | monomial d c=>
  have he:stays u (p*q) (p•d)↔stays u q d:=by
   simp[stays,Finsupp.smul_apply,smul_eq_mul,mul_dvd_mul_iff_left hp.ne']
  rw[monomial_pow,isle_monomial,isle_monomial,he]
  split<;>simp[monomial_pow,zero_pow hp.ne']
end
/- AtlasReturn71 -/
section
theorem isle_step(h:stays u q (Finsupp.single i b))(f:A):
  isle u q («X» i ^ b * f) = «X» i ^ b * isle u q f := by
 rw[ X_pow_eq_monomial,isle_mul h]
theorem isle_upper[Fact p.Prime][CharP K p]
  (x:σ→K)(u:Finset σ)(n:ℕ)(i:σ)(f:A):
  let b:=if i∈u then p^n else 1
  isle u (p^n) ((around (-x) («X» i))^b * f) = (around (-x) («X» i))^b * isle u (p^n) f := by
 simp only[around,aeval_X,Pi.neg_apply]
 split
 next h=>
  have hs:stays u (p^n) (Finsupp.single i (p^n)):=by
   intro j _
   by_cases hh:i=j
   · subst j;simp
   simp[hh]
  rw[add_pow_char_pow,←map_pow,add_mul,map_add,isle_C,isle_step hs,add_mul]
 next h=>
  have hs:stays u (p^n) (Finsupp.single i 1):=by
   intro j hj
   have hh:i≠j:=by rintro rfl;contradiction
   simp[hh]
  have he:=isle_step hs f
  rw[pow_one] at he
  rw[pow_one,add_mul,map_add,isle_C,he,add_mul]
theorem isle_upper_mono[Fact p.Prime][CharP K p](x:σ→K)(c:K)
  (hi:(if i∈u then p^n else 1)≤d i):
  aeval x (isle u (p^n) (around (-x) (monomial d c)))=0:=by
 let b:=if i∈u then p^n else 1
 have hp:0<b:=by
  dsimp[b];split;exact pow_pos (Fact.out:Nat.Prime p).pos _;exact Nat.zero_lt_one
 have hd:Finsupp.single i b≤d:=Finsupp.single_le_iff.mpr hi
 have he : monomial d c = «X» i^b*monomial (d - Finsupp.single i b) c := by
  rw[ X_pow_eq_monomial,monomial_mul_monomial,add_tsub_cancel_of_le hd,one_mul]
 rw[he,map_mul,map_pow,isle_upper x u n i,map_mul,map_pow]
 have hv : aeval x (around (-x) («X» i)) = 0 := by simp [around]
 rw[hv,zero_pow hp.ne',zero_mul]
variable[Fintype σ]
theorem breaks_bound(h:(q-1) * ∑i∈v,w i<Finsupp.weight w d):
  ∃i,(if i∈v then q else 1)≤d i:=by
 by_contra! hn
 rw[Finsupp.weight_apply,Finsupp.sum_fintype d _ (by simp)] at h
 apply h.not_ge
 rw[Finset.mul_sum]
 calc
  _= ∑j∈v,d j*w j:=by
   symm
   apply sum_subset (subset_univ _)
   intro i _ hi
   have hu:=hn i
   simp[hi] at hu
   simp[hu]
  _≤_:=sum_le_sum fun i hi=>Nat.mul_le_mul_right _ (by have:=hn i;rw[ite_eq_left hi] at this;omega)
theorem WOrd.isle_zero[Fact p.Prime][CharP K p](h:WOrd w x f t)
  (hl:(p^n-1) * ∑i∈v,w i<t):
  aeval x (isle v (p^n) f)=0:=by
 have he:around (-x) (around x f)=f:=by simpa using around_around (-x) f
 rw[←he]
 rw[as_sum (around x f),map_sum,map_sum,map_sum]
 apply sum_eq_zero
 intro d hd
 obtain⟨i,hi⟩:=breaks_bound (hl.trans_le (h d hd))
 exact isle_upper_mono x _ hi
theorem isle_high[Fact p.Prime][CharP K p]
  (h:WOrd w (atImage δ) (original L f) t)
  (hl:(p^n-1) * ∑i∈v,w i<t):
  isle v (p^n) f∈RingHom.ker δ:=by
 let:CharP L p:=charP_of_injective_algebraMap (algebraMap K L).injective p
 have hh:=WOrd.isle_zero h hl
 unfold original at hh
 rw[isle_map] at hh
 exact(image_eval δ _).symm.trans hh
end
/- AtlasScrub71 -/
section
def scrub(i:σ)(f:A):ℕ→ A
| 0=>f
| n+1=>MvPolynomial.X i*pderiv i (scrub i f n)
theorem scrub_coeff(i:σ)(f:A)(n:ℕ)(d:σ →₀ ℕ):
  (scrub i f n).coeff d=f.coeff d*(d i:K)^n:=by
 induction n with
 | zero=>simp[scrub]
 | succ n ih=>rw[scrub,x_partial,ih,pow_succ,mul_assoc]
theorem scrub_keep(h:∀d∈f.support,stays v p d)(i:σ)(n:ℕ):
  ∀d∈(scrub i f n).support,stays v p d:=by
 intro d hd
 rw[mem_support_iff,scrub_coeff] at hd
 exact h _ (mem_support_iff.mpr (left_ne_zero_of_mul hd))
theorem scrub_isle[Fact p.Prime][CharP K p](i:σ)(f:A):
  isle {i} p f=f-scrub i f (p-1):=by
 ext d
 rw[isle_coeff,coeff_sub,scrub_coeff]
 simp only[stays,mem_singleton,forall_eq]
 have hp:=(Fact.out:Nat.Prime p)
 split
 next h=>
  rw[(CharP.cast_eq_zero_iff K p _).mpr h,zero_pow (show p-1≠0 by have:=hp.one_lt;omega),mul_zero,sub_zero]
 next h=>
  have hc:=mt (CharP.cast_eq_zero_iff K p _).mp h
  have he:(d i:K)^(p-1)=1:=by
   apply mul_right_cancel₀ hc
   rw[←pow_succ,Nat.sub_add_cancel hp.pos,one_mul,←frobenius_def,map_natCast]
  rw[he,mul_one,sub_self]
theorem stays_diff[CharP K p](h:∀d∈f.support,stays v p d)(hi:i∈v):
  pderiv i f=0:=by
 have he:MvPolynomial.X i*pderiv i f=0:=by
  ext d
  rw[x_partial]
  by_cases hd:d∈f.support
  · simp[(CharP.cast_eq_zero_iff K p _).mpr (h d hd i hi)]
  simp[not_ne_iff.mp (mt mem_support_iff.mpr hd)]
 exact(mul_eq_zero.mp he).resolve_left (X_ne_zero _)
variable[Fintype σ][IsAlgClosed K]
variable[Fact p.Prime][CharP K p]
omit [Fact p.Prime] in
theorem Solves.scrub_mem(hw:∀j,0<w j)(h:Solves δ w u)
  (hd:u.card=dim (RingHom.ker δ))(hf:f∈RingHom.ker δ)
  (hs:∀d∈f.support,stays uᶜ p d)(i:σ)(n:ℕ):
  scrub i f n∈RingHom.ker δ:=by
 induction n with
 | zero=>exact hf
 | succ n ih=>
  exact Ideal.mul_mem_left _ _ (h.rigid hw hd ih
   (fun j hj=>by rw[stays_diff (scrub_keep hs i n) (mem_compl.mpr hj)];exact Ideal.zero_mem _) i)
theorem Solves.isle_mem(hw:∀j,0<w j)(h:Solves δ w u)
  (hd:u.card=dim (RingHom.ker δ))(hf:f∈RingHom.ker δ)
  (hs:∀d∈f.support,stays uᶜ p d)(v:Finset σ):
  isle v p f∈RingHom.ker δ:=by
 induction v using Finset.induction_on with
 | empty=>
  rw[isle_fix (by simp[stays])]
  exact hf
 | @insert i v hi ih=>
  rw[←singleton_union,isle_join,scrub_isle]
  exact Ideal.sub_mem _ ih (h.scrub_mem hw hd ih
   (fun d hd=>hs d (Atlas71.Multi.isle_mem hd).1) i (p-1) (p:=p))
theorem Solves.isle_all(hw:∀j,0<w j)(h:Solves δ w u)
  (hd:u.card=dim (RingHom.ker δ))(hf:isle uᶜ (p^n) f∈RingHom.ker δ):
  isle univ (p^n) f∈RingHom.ker δ:=by
 induction n generalizing f with
 | zero=>
  rw[pow_zero,isle_fix (by simp[stays])] at hf ⊢
  exact hf
 | succ n ih=>
  rw[pow_succ'] at hf ⊢
  let g:=isle univ p (isle uᶜ (p*p^n) f)
  have hs:∀d∈(isle uᶜ (p*p^n) f).support,stays uᶜ p d:=
   fun d hd j hj=>dvd_trans (dvd_mul_right _ _) ((Atlas71.Multi.isle_mem hd).2 j hj)
  have hg:g∈RingHom.ker δ:=h.isle_mem hw hd hf hs univ
  obtain⟨z,hz⟩:=extract_power (p:=p) (f:=g) (fun i=>
   stays_diff (fun _ hd=>(Atlas71.Multi.isle_mem hd).2) (mem_univ i))
  have h₁:isle uᶜ (p*p^n) (z^p)=g:=by
   rw[hz]
   apply isle_fix
   exact fun d hd=>(Atlas71.Multi.isle_mem (Atlas71.Multi.isle_mem hd).1).2
  have he:isle univ (p*p^n) (z^p)=isle univ (p*p^n) f:=by
   rw[hz]
   dsimp[g]
   rw[isle_sub (le_refl _) (dvd_mul_right _ _),isle_sub (subset_univ _) (dvd_refl _)]
  rw[isle_pow (Fact.out:Nat.Prime p).pos] at h₁
  have hu:=ih (f:=z) ((RingHom.ker_isPrime δ).mem_of_pow_mem p (h₁.symm ▸ hg))
  rw[←he,isle_pow (Fact.out:Nat.Prime p).pos]
  exact Ideal.pow_mem_of_mem _ hu _ (Fact.out:Nat.Prime p).pos
end
/- AtlasPin71 -/
section
variable[Finite σ]{J:Ideal (MvPolynomial σ K)}
theorem pin_pow(hp:J.IsPrime)(hd:dim J=0)
  (h:∀P:Ideal A,P.IsPrime→I≤P→ P≤J→J≤P):
  ∃m:ℕ,0< m∧ ∀t:ℕ,J^m≤I⊔J^t:=by
 induction I using WellFounded.induction (wellFounded_gt (α:=Ideal A)) with
 | h I ih=>
  by_cases hl:I≤J
  · by_cases hi:I.IsPrime
    · exact⟨1,by decide,fun _=>by rw[pow_one];exact le_sup_of_le_left (h I hi le_rfl hl)⟩
    obtain⟨g,hg,hf⟩:=split_ideal (ne_top_of_le_ne_top hp.ne_top hl) hi
    obtain⟨a,ha,hu⟩:=ih _ hg (fun P hp hv=>h P hp (hg.le.trans hv))
    obtain⟨b,hb,hv⟩:=ih _ hf (fun P hp hw=>h P hp (hf.le.trans hw))
    refine⟨a+b,by omega,fun t=> ?_⟩
    rw[pow_add]
    apply le_trans (mul_le_mul' (hu t) (hv t))
    rw[Ideal.sup_mul,Ideal.mul_sup,Ideal.sup_mul]
    refine sup_le (sup_le (sup_le (Ideal.mul_le_left.trans le_sup_left)
     (le_sup_of_le_left ?_)) (Ideal.mul_le_right.trans le_sup_right)) (Ideal.mul_le_left.trans le_sup_right)
    apply Ideal.span_singleton_mul_le_iff.mpr
    exact fun z hz=>(mul_comm g z).symm ▸ Submodule.mem_colon_singleton.mp hz
  · have he:I⊔J= ⊤ := by
     by_contra ht
     have he:=dim_strict hp (lt_of_le_not_ge le_sup_right (fun hh=>hl (le_trans le_sup_left hh))) ht
     omega
    exact⟨1,by decide,fun _=>by rw[Ideal.sup_pow_eq_top he];exact le_top⟩
theorem pin_finite(hd:dim J=0)(n:ℕ):
  Module.Finite K (A ⧸ (J^n)):=by
 let:Module.Finite K (A ⧸ J):=moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero hd
 let:Algebra.IsIntegral K (A ⧸ J):=Algebra.IsIntegral.of_finite K _
 apply Algebra.finite_iff_isIntegral_and_finiteType.mpr
 refine⟨⟨fun x=> ?_⟩,inferInstance⟩
 obtain⟨y,rfl⟩:=Ideal.Quotient.mk_surjective x
 obtain⟨P,hm,he⟩:=Algebra.IsIntegral.isIntegral (R:=K) (Ideal.Quotient.mkₐ K J y)
 change Polynomial.aeval (Ideal.Quotient.mkₐ K J y) P=0 at he
 rw[Polynomial.aeval_algHom_apply,Ideal.Quotient.mkₐ_eq_mk,Ideal.Quotient.eq_zero_iff_mem] at he
 refine⟨P^n,hm.pow _,?_⟩
 change Polynomial.aeval (Ideal.Quotient.mkₐ K (J^n) y) (P^n)=0
 rw[Polynomial.aeval_algHom_apply,map_pow,Ideal.Quotient.mkₐ_eq_mk,Ideal.Quotient.eq_zero_iff_mem]
 exact Ideal.pow_mem_pow he _
omit [Finite σ] in
theorem pin_bound[Module.Finite K (A ⧸ I)](α β:(σ →₀ ℕ)→ℕ):
  ∃m:ℕ, ∀f:A, ∃g:A,f-g∈I∧wt α g≤ m∧wt β g≤ m:=by
 let φ:=(Ideal.Quotient.mkₐ K I).toLinearMap
 obtain⟨l,hl⟩:=LinearMap.exists_rightInverse_of_surjective φ
  (LinearMap.range_eq_top.mpr (show Function.Surjective φ from Ideal.Quotient.mk_surjective))
 obtain⟨a,_,ha⟩:=wt_max (LinearMap.range l) α
 obtain⟨b,_,hb⟩:=wt_max (LinearMap.range l) β
 refine⟨max (wt α a) (wt β b),fun f=>⟨l (φ f),?_,(ha _ ⟨_,rfl⟩).trans (le_max_left _ _),
  (hb _ ⟨_,rfl⟩).trans (le_max_right _ _)⟩⟩
 apply Ideal.Quotient.eq_zero_iff_mem.mp
 change φ (f-_)=0
 rw[map_sub,←LinearMap.comp_apply,hl,LinearMap.id_apply,sub_self]
end
section
variable{J H:Ideal (MvPolynomial σ K)}{α β:(σ →₀ ℕ)→ℕ}{D W k m:ℕ}
/- AtlasExtend71 -/
section
theorem wt_sum(hf:wt α f≤n)(hg:wt α g≤n):wt α (f+g)≤n:=by
 unfold wt at *
 rw[Finset.sup_le_iff] at hf hg ⊢
 intro d hd
 rcases mem_union.mp (support_add hd) with h|h
 · exact hf d h
 exact hg d h
theorem wt_product(h:∀a b,α (a+b)=α a+α b)(hf:wt α f≤n)(hg:wt α g≤ m):
  wt α (f*g)≤n+m:=by
 unfold wt at *
 rw[Finset.sup_le_iff] at hf hg ⊢
 intro d hd
 obtain⟨a,ha,b,hb,rfl⟩:=Finset.mem_add.mp (support_mul _ _ hd)
 rw[h];exact Nat.add_le_add (hf _ ha) (hg _ hb)
def covered(α β:(σ →₀ ℕ)→ℕ)(D W:ℕ)(I:Ideal A)(f:A):=
 ∃g:A,f-g∈I∧wt α g≤D∧wt β g≤W
theorem covered.free(h:f∈I):covered α β D W I f:=⟨0,by simpa,by simp[wt],by simp[wt]⟩
theorem covered.add(h:covered α β D W I f)(h':covered α β D W I g):
  covered α β D W I (f+g):=by
 obtain⟨x,hx,h₁,h₂⟩:=h
 obtain⟨y,hy,h₃,h₄⟩:=h'
 exact⟨x+y,by rw[add_sub_add_comm];exact I.add_mem hx hy,wt_sum h₁ h₃,wt_sum h₂ h₄⟩
variable{S:Set (MvPolynomial σ K)}
theorem covered.step(ha:∀a b,α (a+b)=α a+α b)(hb:∀a b,β (a+b)=β a+β b)
  (hs:∀f∈S,wt α f≤D∧wt β f≤W)
  (h:∀g:A,covered α β n m (I⊔H) g)(hf:f∈Ideal.span S):
  ∀a:A,covered α β (D+n) (W+m) (Ideal.span S*I⊔H) (a*f):=by
 induction hf using Submodule.span_induction with
 | mem f hf=>
  intro a
  obtain⟨g,hg,h₁,h₂⟩:=h a
  obtain⟨x,hx,y,hy,he⟩:=Submodule.mem_sup.mp hg
  refine⟨f*g,?_,wt_product ha (hs f hf).1 h₁,wt_product hb (hs f hf).2 h₂⟩
  rw[mul_comm a,←mul_sub,←he,mul_add]
  exact Submodule.add_mem_sup (Ideal.mul_mem_mul (Ideal.subset_span hf) hx) (H.mul_mem_left _ hy)
 | zero=>intro a;rw[mul_zero];exact covered.free (Ideal.zero_mem _)
 | add f g _ _ hf hg=>
  intro a
  rw[mul_add];exact(hf a).add (hg a)
 | smul a f _ hf=>
  intro b
  rw[smul_eq_mul,←mul_assoc];exact hf _
theorem lift_pin[Finite σ](ha:∀a b,α (a+b)=α a+α b)
  (hb:∀a b,β (a+b)=β a+β b)
  (hs:∀f∈S,wt α f≤D∧wt β f≤W)
  (hp:J.IsPrime)(hd:dim J=0)(h:∀P:Ideal A,P.IsPrime→Ideal.span S≤P→ P≤J→J≤P):
  ∃m:ℕ, ∀k n:ℕ, ∀f:A,
   covered α β (k*D+m) (k*W+m) ((Ideal.span S)^k⊔J^n) f:=by
 obtain⟨t,_,ht⟩:=pin_pow hp hd h
 let:=pin_finite hd t
 obtain⟨m,hm⟩:=pin_bound (I:=J^t) α β
 refine⟨m,?_⟩
 intro k n
 induction k with
 | zero=>
  intro f
  apply covered.free
  simp
 | succ k ih=>
  intro f
  obtain⟨g,hg,h₁,h₂⟩:=hm f
  obtain⟨x,hx,y,hy,he⟩:=Submodule.mem_sup.mp (ht n hg)
  have hx':=covered.step (I:=(Ideal.span S)^k) (H:=J^n) ha hb hs ih hx 1
  rw[one_mul,←pow_succ',show D+(k*D+m)=(k+1)*D+m by ring,show W+(k*W+m)=(k+1)*W+m by ring] at hx'
  have hg':covered α β ((k+1)*D+m) ((k+1)*W+m) ((Ideal.span S)^(k+1)⊔J^n) g:=
   ⟨g,by simp,by omega,by omega⟩
  rw[show f=x+y+g by rw[he,sub_add_cancel]]
  exact(hx'.add (covered.free (Ideal.mem_sup_right hy))).add hg'
end
/- AtlasBundle71 -/
section
variable[Fintype σ]
theorem root_isle[IsAlgClosed K][Fact p.Prime][CharP K p]
  (n:ℕ)(f:A):∃z:A,z^(p^n)=isle univ (p^n) f:=by
 let q:=p^n
 have hq:0<q:=pow_pos (Fact.out:Nat.Prime p).pos _
 induction f using MvPolynomial.induction_on' with
 | add f g hf hg=>
  obtain⟨x,hx⟩:=hf
  obtain⟨y,hy⟩:=hg
  exact⟨x+y,by rw[add_pow_char_pow,hx,hy,map_add]⟩
 | monomial d c=>
  rw[isle_monomial]
  split
  next h=>
   obtain⟨x,hx⟩:=IsAlgClosed.exists_pow_nat_eq c hq
   let a:σ →₀ ℕ:=Finsupp.equivFunOnFinite.symm fun j=>d j/q
   have ha:q•a=d:=by
    ext i
    rw[Finsupp.smul_apply,smul_eq_mul];exact Nat.mul_div_cancel' (h i (mem_univ i))
   exact⟨monomial a x,by rw[monomial_pow,show p^n=q from rfl,ha,hx]⟩
  exact⟨0,zero_pow hq.ne'⟩
theorem isle_root[Fact p.Prime][CharP K p](n:ℕ)(f:A):
  isle univ (p^n) (f^(p^n))=f^(p^n):=by
 induction n with
 | zero=>rw[pow_zero,isle_fix (by simp[stays])]
 | succ n ih=>
  have he:=isle_pow (Fact.out:Nat.Prime p).pos univ (p^n) (f^(p^n))
  rw[ih,←pow_mul,←pow_succ,←pow_succ'] at he
  exact he
theorem wt_isle_le(hf:wt α f<q*(D+1))(ha:∀a b,α (a+b)=α a+α b)
  (h:g^q=isle univ q f):wt α g≤D:=by
 by_cases hg:g=0
 · simp[hg,wt]
 have hv:wt α (isle univ q f)≤wt α f:=by
  exact Finset.sup_le (fun d hd=>Finset.le_sup (f:=α) (isle_mem hd).1)
 rw[←h,wt_pow ha hg] at hv
 exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (hv.trans_lt hf))
theorem Solves.extract[IsAlgClosed K][Fact p.Prime][CharP K p]
  (hw:∀j,0<w j)(h:Solves δ w u)
  (hd:u.card=dim (RingHom.ker δ))
  (ha:∀a b,α (a+b)=α a+α b)(hb:∀a b,β (a+b)=β a+β b)
  (hf:WOrd w (atImage δ) (original L (f^(p^n)-g)) t)
  (hl:(p^n-1) * ∑i∈uᶜ,w i<t)
  (hα:wt α g<p^n*(D+1))(hβ:wt β g<p^n*(W+1)):
  covered α β D W (RingHom.ker δ) f:=by
 obtain⟨z,hz⟩:=root_isle (p:=p) n g
 refine⟨z,?_,wt_isle_le hα ha hz,wt_isle_le hβ hb hz⟩
 have hh:=h.isle_all hw hd (isle_high hf hl)
 rw[map_sub,isle_root,←hz,←sub_pow_char_pow] at hh
 exact(RingHom.ker_isPrime δ).mem_of_pow_mem _ hh
end
end
end
/- AtlasBridgeOrder71 -/
section
local notation "Gm" => MvPolynomial σ L
variable{w:σ→ℕ}{s t n b p q:ℕ}{x:σ→K}
variable{f g:MvPolynomial σ K}{d a:σ →₀ ℕ}
variable{I:Ideal (MvPolynomial σ K)}{δ:MvPolynomial σ K →ₐ[K] L}
variable{u v:Finset σ}{i:σ}
variable{J H:Ideal (MvPolynomial σ K)}{α β:(σ →₀ ℕ)→ℕ}{D W k m:ℕ}
variable{τ F:Type} [Field F][Algebra K F]
local notation "B" => MvPolynomial τ F
variable{π:MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable{P Q:Ideal (MvPolynomial τ F)}
variable{ρ:MvPolynomial σ K →+* MvPolynomial σ L}
variable{y z:MvPolynomial τ F}
theorem order_product(hc:ChartAt π.toRingHom ρ P)(s t:ℕ):
  orderIdeal π.toRingHom ρ hc s*orderIdeal π.toRingHom ρ hc t ≤
  orderIdeal π.toRingHom ρ hc (s+t):=by
 apply Ideal.mul_le.mpr
 rintro x ⟨a,b,⟨ha,hb⟩,hx⟩ y ⟨c,d,⟨hc',hd⟩,hy⟩
 refine⟨a*c,b*d,⟨?_,rep_mul hb hd⟩,?_⟩
 · rw[map_mul,ha,hc',map_mul];ring
 rw[thick_at_zero] at hx hy ⊢
 rw[map_mul,pow_add]
 exact Ideal.mul_mem_mul hx hy
theorem order_power(hc:ChartAt π.toRingHom ρ P)
  (h:Q≤orderIdeal π.toRingHom ρ hc t)(k:ℕ):
  Q^k≤orderIdeal π.toRingHom ρ hc (k*t):=by
 induction k with
 | zero=>
  intro x _
  obtain⟨a,b,hb⟩:=hc.cover x
  exact⟨a,b,hb,by rw[zero_mul,thick_at_zero,pow_zero,Ideal.one_eq_top];trivial⟩
 | succ k ih=>
  rw[Nat.succ_mul,pow_succ]
  exact le_trans (mul_le_mul' ih h) (order_product hc _ _)
theorem order_depth(hc:ChartAt π.toRingHom ρ P)(k:ℕ):
  P^k≤orderIdeal π.toRingHom ρ hc k:=by
 suffices P≤orderIdeal π.toRingHom ρ hc 1 by simpa using order_power hc this k
 intro x hx
 obtain⟨a,b,hb⟩:=hc.cover x
 exact⟨a,b,hb,(hc.atPoint _).mp (by rw[hb.1];exact P.mul_mem_right _ hx)⟩
variable[Fintype σ]
theorem order_back(hπ:Restriction π)(hw:∀i,0<w i)
  (hc:ChartAt π.toRingHom (branch δ w) P)
  (h:π f∈orderIdeal π.toRingHom (branch δ w) hc t):
  WOrd w (atImage δ) (original L f) t:=by
 by_cases hf:f=0
 · rw[hf,map_zero];exact WOrd.zero _ _ _
 obtain⟨a,b,⟨ha,hb⟩,hh⟩:=h
 have he:a=f*b:=hπ.1 (by rw[map_mul];exact ha)
 have hu:=(branch_first hw).not.mp hb
 have hv:b≠0:=by rintro rfl;exact hu (map_zero _)
 rw[he,branch_cost hw (mul_ne_zero hf hv),orderAt_mul _ _ hf hv,orderAt_off w hu,add_zero] at hh
 exact(orderAt_iff hf).mp hh
variable{N:Net K σ}
theorem Net.order_image(N:Net K σ)[CharP L p](hc:ChartAt π.toRingHom (branch δ N.w) P)
  (hv:N.Valid p)(ht:t≤N.T):
  Ideal.span (π '' (N.V t:Set A))≤orderIdeal π.toRingHom (branch δ N.w) hc
   (t-N.top (RingHom.ker δ)):=by
 apply Ideal.span_le.mpr
 rintro _ ⟨x,hx,rfl⟩
 exact chart_direct π.toRingHom ((branch_thick N.bound).mpr (N.order δ hv ht hx))
omit [Fintype σ] in
theorem Restriction.eq_le(hπ:Restriction π)(h:P.comap π≤Q.comap π):P≤Q:=by
 intro x hx
 obtain⟨a,b,he,hu⟩:=hπ.2 x
 apply(Ideal.unit_mul_mem_iff_mem _ hu).mp
 rw[mul_comm,←he]
 exact h (show π a∈P from he.symm ▸ P.mul_mem_right _ hx)
theorem Net.pinned(N:Net K σ)(hπ:Restriction π)
  (hi:∀M:Ideal A,M.IsPrime→M<P.comap π→t≤N.top M)
  (Q:Ideal B)(hq:Q.IsPrime)(hx:Ideal.span (π '' (N.V t:Set A))≤Q)
  (hy:Q≤P):P≤Q:=by
 apply hπ.eq_le
 by_contra hn
 have hh:=hi _ (hq.comap π) (lt_of_le_not_ge (Ideal.comap_mono hy) hn)
 obtain⟨x,hx',hh'⟩:=N.witness hq hh
 exact hh' (hx (Ideal.subset_span ⟨_,hx',rfl⟩))
end
end Atlas71.Multi
end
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
/- AtlasPaneWeight71 -/
section
set_option maxHeartbeats 1250000
section
set_option maxRecDepth 12000
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable{J P:Ideal R}{L:List System}{U V:System}
variable{n i j G C:ℕ}{N:Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable{axis:Bool}{d:ℕ}
variable{E z s r b a x:ℚ}
variable{μ:ℚ}{rows:Layers μ}
section
def multiplier(axis:Bool)(E:ℚ):ℚ:=if axis then E else 1
structure ScaleEq(G C:ℕ) (E:ℚ):Prop where
 pos:0<C
 large:0<E
 ratio:(G:ℚ)=E*C
theorem ScaleEq.fac(hs:ScaleEq G C E):0<Atlas71.Physical.factor C:=
 mul_pos (Nat.cast_pos.mpr hs.pos) (by norm_num)
theorem ScaleEq.mass(hs:ScaleEq G C E)(axis:Bool):
  multiplier axis E*(normal2 axis G C:ℚ)=E*C^2:=by
 cases axis<;>simp[multiplier,normal2,hs.ratio,pow_two,mul_assoc]
theorem ScaleEq.norm(hs:ScaleEq G C E)(axis:Bool)(m x:ℚ):
  multiplier axis E*x/(E*Dual.V)*m/(Atlas71.Physical.factor C)^2*normal2 axis G C =
   x*m/(Dual.V*88024^2):=by
 have hc:(0:ℚ)<C:=Nat.cast_pos.mpr hs.pos
 have:=hs.large
 calc
  _=multiplier axis E*(normal2 axis G C:ℚ)*x*m/(E*Dual.V*(Atlas71.Physical.factor C)^2):=by ring
  _=_:=by rw[hs.mass,Atlas71.Physical.factor];field_simp
theorem base_mass:(spaceMass 3 (rest orderBoth limits):ℚ)=Dual.V*88024^3:=by
 norm_num[spaceMass,Dual.V,Nat.factorial]
theorem degree_jet(hs:ScaleEq G C E)(hp:Parent P axis):
  multiplier axis E*degreeG P/(E*Dual.V)*(spaceMass 3 (rest orderBoth limits):ℚ) /
   (Atlas71.Physical.factor C)^2*normal2 axis G C=deg (P.map (generic slots Ω)) baseBox:=by
 rw[hs.norm,base_mass,degree_base hp,Dual.V]
 ring
theorem degreeG_nn(hp:Parent P axis):0≤degreeG P:=
 div_nonneg (mixed_nonneg (seeds_proper.cons jet_good) hp.size.le) (by norm_num)
theorem mult_pos(he:0<E)(axis:Bool):0< multiplier axis E:=by
 cases axis<;>simp[multiplier,he]
namespace Pane
variable(p:Pane)
def surfQ(E:ℚ)(P:Ideal R):=(p.surf P+p.β*surfaceN P)/(4*p.β*Dual.V*E)
def lineQ(E:ℚ)(P:Ideal R):=p.count P/(4*p.β*Dual.V*E^2)
def actual(E:ℚ)(axis:Bool)(P:Ideal R):=multiplier axis E*p.H P
theorem actual_nn(he:0<E)(hp:Parent P axis):0≤p.actual E axis P:=by
 have hI:0≤p.I P:=div_nonneg
  (mixed_nonneg ((repeat_pair jet_good p.gu).cons jet_good) hp.size.le) (by norm_num)
 exact mul_nonneg (mult_pos he axis).le (add_nonneg (div_nonneg (degreeG_nn hp) (by norm_num))
  (div_nonneg hI (mul_pos (by norm_num) p.β_pos).le))
theorem surf_nn(hp:Surface P):0≤p.surf P:=
 div_nonneg (mixed_nonneg (repeat_pair jet_good p.gu) hp.size.le) (by norm_num)
theorem surfQ_nn(he:0<E)(hp:Surface P):0≤p.surfQ E P:=by
 have hn:0≤ surfaceN P:=mixed_nonneg seeds_proper hp.size.le
 have:=p.β_pos
 have:=Dual.V_pos
 exact div_nonneg (add_nonneg (p.surf_nn hp) (mul_nonneg p.β_pos.le hn)) (by positivity)
theorem lineQ_nn(he:0<E)(hp:Line P):0≤p.lineQ E P:=by
 have:=p.β_pos
 have:=Dual.V_pos
 exact div_nonneg (mixed_nonneg (l:=[p.u]) (by simpa[ProperList] using p.gu) hp.size.le) (by positivity)
theorem weight_parent(hs:ScaleEq G C E)(hp:Parent P axis):
  p.actual E axis P/(E*Dual.V)*p.W/(Atlas71.Physical.factor C)^2*normal2 axis G C =
   deg (p.image P) p.D:=by
 rw[actual,hs.norm,p.W_expr,p.degree_H hp,Dual.V]
 ring
theorem weight_surf(hs:ScaleEq G C E)(hp:Surface P):
  p.surfQ E P*p.W/(Atlas71.Physical.factor C)^3*(C*C*G:ℕ)=deg (p.image P) p.D:=by
 rw[surfQ,p.W_expr,p.degree_surf hp,Atlas71.Physical.factor]
 push_cast
 rw[hs.ratio]
 have hc:(0:ℚ)<C:=Nat.cast_pos.mpr hs.pos
 have:=hs.large
 have:=p.β_pos
 have:=Dual.V_pos
 field_simp
theorem weight_line(hs:ScaleEq G C E)(hp:Line P):
  p.lineQ E P*p.W/(Atlas71.Physical.factor C)^4*(C*C*G^2:ℕ)=deg (p.image P) p.D:=by
 rw[lineQ,p.W_expr,p.degree_line hp,Atlas71.Physical.factor]
 push_cast
 rw[hs.ratio]
 have hc:(0:ℚ)<C:=Nat.cast_pos.mpr hs.pos
 have:=hs.large
 have:=p.β_pos
 have:=Dual.V_pos
 field_simp
end Pane
end
section
variable{k l:ℕ}
local notation "unitC" => Atlas71.Physical.factor
/- AtlasTicks71 -/
section
def age(N:Net Ω (Fin 5))(C:ℕ)(P:Ideal R):=(N.top P:ℚ)/unitC C
def Over(N:Net Ω (Fin 5))(C:ℕ)(P:Ideal R)(d:ℕ)(t:ℚ):Prop:=
 ∀J:Ideal R,J.IsPrime→J<P→dim J=d→t≤age N C J
def Early(N:Net Ω (Fin 5))(C:ℕ)(P:Ideal R)(z s x:ℚ):=
 age N C P≤x∧Over N C P 4 (z+s)
def Later(N:Net Ω (Fin 5))(C:ℕ)(P:Ideal R)(k:ℕ)(z s b r:ℚ):=
 age N C P≤baseTime z b k∧Over N C P 4 (z+s)∧Over N C P 3 (z+r)∧Over N C P 2 z
def Child(P:Ideal R)(k:ℕ):=(k=0∧Line P)∨(k=1∧Surface P)
theorem Child.prime(h:Child P k):P.IsPrime:=h.elim (fun hl=>hl.2.prime) (fun hs=>hs.2.prime)
theorem Child.size(h:Child P k):dim P=k+1:=by
 rcases h with ⟨rfl,hl⟩|⟨rfl,hs⟩
 · exact hl.size
 · exact hs.size
theorem Child.small(h:Child P k):k≤1:=by
 rcases h with ⟨rfl,hl⟩|⟨rfl,hs⟩<;>decide
theorem Child.light(h:Child P k):TwoLight P:=h.elim (fun hl=>hl.2.light) (fun hs=>hs.2.light)
namespace Pane
variable(p:Pane){M:Ideal (MvPolynomial (Fin 4) (Generic 1))}
theorem direct:Restriction p.π:=restricted p.e Ω
theorem child_ind(h:Child P k):independent p.e P:=
 h.elim (fun hl=>p.line hl.2) (fun hs=>p.ind hs.2.prime hs.2.seeds)
theorem shift(hm:M.IsPrime):dim (M.comap p.π)=dim M+1:=by
 have h:=project_dimension (fraction_model Ω (Fin 1)) (generic_right p.e Ω)
  (fun i=>⟨p.e (.inl i),generic_left p.e Ω i⟩) hm (parameter_trdeg Ω (Fin 1))
 rw[Fintype.card_fin,Nat.add_comm] at h
 exact h
theorem compare(hp:P.IsPrime)(hi:independent p.e P)(hj:J.IsPrime)
  (hj':independent p.e J)(h:p.image P≤p.image J):P≤J:=by
 have he:=Ideal.comap_mono (f:=p.π) h
 rwa[p.center hp hi,p.center hj hj'] at he
theorem lift_strict(hp:P.IsPrime)(hi:independent p.e P)(h:M<p.image P):
  M.comap p.π<P:=by
 conv_rhs=>rw[←p.center hp hi]
 exact lt_of_le_not_ge (Ideal.comap_mono h.le) (fun he=>h.not_ge (p.direct.eq_le he))
theorem height_eq(hp:P.IsPrime)(hi:independent p.e P):
  height N p.π (unitC C) (p.image P)=age N C P:=by
 rw[height,p.center hp hi];rfl
theorem depth_parent(hp:Parent P axis)(ht:Early N C P z s x)
  (a:ℚ)(hm:M.IsPrime)(h:M<p.image P)(hd:dim M<4):
  parentFloor a z s (dim M)≤height N p.π (unitC C) M:=by
 have hl:=p.lift_strict hp.prime (p.ind hp.prime hp.seeds) h
 have hh:=dim_strict (hm.comap p.π) hl hp.prime.ne_top
 rw[hp.size,p.shift hm] at hh
 have he:dim M=3:=by omega
 rw[he]
 exact ht.2 _ (hm.comap _) hl (by rw[p.shift hm,he])
theorem depth_child(hp:Child P k)(ht:Later N C P k z s b r)
  (a:ℚ)(hm:M.IsPrime)(h:M<p.image P)(hd:dim M<4):
  childFloor a z s r (dim M)≤height N p.π (unitC C) M:=by
 have hl:=p.lift_strict hp.prime (p.child_ind hp) h
 have hh:=dim_strict (hm.comap p.π) hl hp.prime.ne_top
 rw[hp.size,p.shift hm] at hh
 have h₀:1≤dim M:=by omega
 interval_cases he:dim M
 · exact ht.2.2.2 _ (hm.comap _) hl (by rw[p.shift hm,he])
 · exact ht.2.2.1 _ (hm.comap _) hl (by rw[p.shift hm,he])
 · exact ht.2.1 _ (hm.comap _) hl (by rw[p.shift hm,he])
end Pane
end
/- AtlasPaneSites71 -/
section
namespace Pane
variable(p:Pane)
def cost(E:ℚ)(P:Ideal R)(k:ℕ):=if k=0 then p.lineQ E P else p.surfQ E P
def scaleChild(G C k:ℕ):=C*C*G^(2-k)
theorem parent_probe(q:Weigh N G C)(hp:Parent P axis):
  ∃Q:Probe N p.π (p.image P) 4 (normal2 axis G C),Accounts Q 1:=by
 have hi:=p.ind hp.prime hp.seeds
 apply q.parent p.direct (p.prime hp.prime hi) _ _ rfl
 · rw[p.center hp.prime hi];exact hp
 · rw[p.center hp.prime hi];exact p.dimension hp.prime hi
theorem child_probe(q:Weigh N G C)(hp:Child P k):
  ∃Q:Probe N p.π (p.image P) 4 (scaleChild G C k),Accounts Q 1:=by
 have hi:=p.child_ind hp
 have hc:=p.center hp.prime hi
 have h:=q.two p.direct (p.prime hp.prime hi) (by rw[hc];exact hp.light)
  (by rw[hc,hp.size];have:=hp.small;omega)
  (r:=1) (by rw[hc];exact p.dimension hp.prime hi) (n:=4) rfl
 rw[hc,hp.size,show 3-(k+1)=2-k by omega] at h
 exact h
theorem child_nonneg(hs:0<E)(hp:Child P k):0≤p.cost E P k:=by
 rcases hp with ⟨rfl,h⟩|⟨rfl,h⟩
 · exact p.lineQ_nn hs h
 · exact p.surfQ_nn hs h
theorem weight_child(hs:ScaleEq G C E)(hp:Child P k):
  p.cost E P k*p.W/(unitC C)^(4-k)*scaleChild G C k=deg (p.image P) p.D:=by
 rcases hp with ⟨rfl,h⟩|⟨rfl,h⟩
 · exact p.weight_line hs h
 · rw[scaleChild,show 2-1=1 by decide,pow_one]
   exact p.weight_surf hs h
theorem site_parent(q:Weigh N G C)(hs:ScaleEq G C E)(hp:Parent P axis)
  (ht:Early N C P z s x)(a:ℚ):
  Site N p.π p.D (unitC C) p.W 4 (p.image P) x (p.actual E axis P/(E*Dual.V)) 2
   (parentFloor a z s):=by
 have hi:=p.ind hp.prime hp.seeds
 obtain⟨Q,hQ⟩:=p.parent_probe q hp
 exact⟨Nat.succ.inj ((p.dimension hp.prime hi).trans hp.size),
  div_nonneg (p.actual_nn hs.large hp) (mul_pos hs.large Dual.V_pos).le,
  ⟨_,⟨Q⟩,(p.weight_parent hs hp).le⟩,
  (p.height_eq hp.prime hi).le.trans ht.1,fun _=>p.depth_parent hp ht a⟩
theorem site_child(q:Weigh N G C)(hs:ScaleEq G C E)(hp:Child P k)
  (ht:Later N C P k z s b r)(a:ℚ):
  Site N p.π p.D (unitC C) p.W 4 (p.image P) (baseTime z b k) (p.cost E P k) k
   (childFloor a z s r):=by
 have hi:=p.child_ind hp
 obtain⟨Q,hQ⟩:=p.child_probe q hp
 exact⟨Nat.succ.inj ((p.dimension hp.prime hi).trans hp.size),p.child_nonneg hs.large hp,
  ⟨_,⟨Q⟩,(p.weight_child hs hp).le⟩,
  (p.height_eq hp.prime hi).le.trans ht.1,fun _=>p.depth_child hp ht a⟩
theorem parent_mass(q:Weigh N G C)(hp:Parent P axis)(hj:Child J k)(h:P≤J)
  {Q:Probe N p.π (p.image J) 4 l}(hq:Accounts Q 1):
  (normal2 axis G C:ℚ)≤Q.T.mass 2 (p.image P):=by
 have hi:=p.ind hp.prime hp.seeds
 have hc:=p.center hp.prime hi
 have hd:=Nat.succ.inj ((p.dimension hp.prime hi).trans hp.size)
 change dim (p.image P)=2 at hd
 have hr:=hq (p.image P) (p.prime hp.prime hi) (Ideal.map_mono h)
  (by rw[hc,hd,hp.size]) (by omega)
 rw[hc,hd] at hr
 exact hr _ (q.floor hp)
end Pane
end
end
end Iris71.Geo
end
end
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry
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
variable[Fintype σ]{N:Net K σ}
variable{n b r:ℕ}
variable{c p:ℕ}{u:Finset σ}
variable[Fintype τ][Infinite F]{κ:Type} [Fintype κ]
/- AtlasFactors71 -/
section
variable(E:(Fin 3 ⊕ κ) ≃ τ){D:Submodule F (MvPolynomial τ F)}
theorem van_unit(N:Net K σ)(I:Ideal A)(hu:IsUnit f):van N I f=0:=by
 by_cases hp:I.IsPrime
 · exact Nat.eq_zero_of_not_pos fun hh=>
    hp.ne_top (Ideal.eq_top_of_isUnit_mem _ ((van_pos N hp hu.ne_zero).mp hh) hu)
 simp[van,hp]
theorem make_factors(N:Net K σ)(hp:Restriction π)(hD:Good D)
  (hd:dim (⊥ : Ideal B)≤n+1)(hf:f≠0):
  ∃(k:ℕ) (q:ℕ→ A),(∀i<k,Prime (q i)∧q i∣f) ∧
   (∑i∈range k,price E D n (π (q i)))≤price E D n (π f) ∧
   ∀I,(∑i∈range k,van N I (q i))=van N I f:=by
 induction f using UniqueFactorizationMonoid.induction_on_prime with
 | h₁=>exact(hf rfl).elim
 | h₂ a ha=>
  exact⟨0,fun _=>1,by simp,by rw[sum_range_zero];exact price_nonneg E hD hd _,
   fun I=>by rw[sum_range_zero,van_unit _ _ ha]⟩
 | h₃ a p ha hpr ih=>
  obtain⟨k,q,hq,hm,hv⟩:=ih ha
  let g:=Function.update q k p
  have he:g k=p:=Function.update_self _ _ _
  have hl {i:ℕ} (hi:i<k):g i=q i:=Function.update_of_ne hi.ne _ _
  refine⟨k+1,g,?_,?_,?_⟩
  · intro i hi
    rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with rfl | hu
    · rw[he];exact⟨hpr,dvd_mul_right _ _⟩
    rw[hl hu]
    exact⟨(hq i hu).1,(hq i hu).2.trans (dvd_mul_left _ _)⟩
  · rw[sum_range_succ,he,map_mul,add_comm]
    refine(add_le_add le_rfl (le_trans (le_of_eq ?_) hm)).trans
     (price_add E D hD hd ((map_ne_zero_iff π hp.1).mpr hpr.ne_zero)
      ((map_ne_zero_iff π hp.1).mpr ha))
    exact sum_congr rfl fun i hi=>by rw[hl (mem_range.mp hi)]
  intro I
  rw[sum_range_succ,he,van_mul _ _ hpr.ne_zero ha,add_comm,←hv I]
  congr 1
  exact sum_congr rfl fun i hi=>by rw[hl (mem_range.mp hi)]
theorem price_dvd(hD:Good D)(hd:dim (⊥ : Ideal B)≤n+1)(hx:x≠0)(hy:y∣x):
  price E D n y≤price E D n x:=
 mixed_mono (ProperList.replicate hD n) (by simpa using hd) (envelope_good E _)
  (envelope_good E _) (envelope_dvd E hy hx)
theorem Restriction.clear(hp:Restriction π)(hx:x≠0):
  ∃(f:A) (y:B),f≠0∧π f=x*y∧π f∣x:=by
 obtain⟨f,g,he,hg⟩:=hp.2 x
 refine⟨f,π g,?_,he,?_⟩
 · exact(map_ne_zero_iff π hp.1).mp (by rw[he];exact mul_ne_zero hx hg.ne_zero)
 rw[he]
 exact(mul_dvd_mul_left x (hg.dvd:π g∣1)).trans (by rw[mul_one])
end
section
variable{E:(Fin 3 ⊕ κ) ≃ τ}{D:Submodule F (MvPolynomial τ F)}
variable{ι:Type}{U:Finset ι}{J':ι→Ideal (MvPolynomial τ F)}
variable {m : ι → ℕ} {W «Z» count : ι → ℚ} {C : ℕ} {P : Iris71.Motion}
variable{d:ℕ→ℕ}{R v:ℚ}{lim:κ→ℕ}
/- AtlasLayer71 -/
section
def orders(N:Net K σ)(π:A →ₐ[K] B)(J':ι→Ideal B)(C:ℕ)(f:A)(i:ι):=
 (van N ((J' i).comap π) f:ℚ)/C
def rate(E:(Fin 3 ⊕ κ) ≃ τ)(D:Submodule F B)(n:ℕ)(D₀:ℕ)(x:B):=
 normalized (price E D (n+1) x) D₀
theorem LayerData.profile
  (p:LayerData E lim (liftSystem F π (N.V t)) (n+2) R d)
  (hd:P.dim=n+2)(h:0<R):Iris71.Profile P.dim R (ratio d 1) (ratio d 2):=by
 rw[hd]
 have he:=P.good
 unfold Iris71.GoodDim at he
 rcases he with he|he
 · have hn:n=1:=by omega
   subst n
   exact p.three.profile h
 · have hn:n=2:=by omega
   subst n
   exact p.four.profile h
structure Targets(N:Net K σ) (π:A →ₐ[K] B) (J':ι→Ideal B)
  (U:Finset ι)(P:Iris71.Motion)(n C:ℕ)(D:Submodule F B)(D₀:ℕ)
  (W:ι→ℚ)(m:ι→ℕ) where
 direct:Restriction π
 positive:0<C
 size:P.dim=n+2
 probe:∀i,Probe N π (J' i) (n+2) (m i)
 dim_eq:∀i∈U,dim (J' i)=n
 distinct:Set.InjOn J' U
 nonneg:∀i∈U,0≤W i
 weight:∀i∈U,charge P.E P.V D₀ C (W i)*m i≤deg (J' i) D
theorem layer_motion(p:LayerData E lim (liftSystem F π (N.V t)) (n+2) R d)
  (hh:Targets N π J' U P n C (paddedBox E F lim) (d 0) W m)
  (hr:0<R)(ht:t≤N.T)(hv:v≤t/((C:ℚ)*88024))
  (hz : ∀ i ∈ U, (N.top ((J' i).comap π):ℚ)/((C:ℚ)*88024) ≤ «Z» i)
  (hf:∀f:A,Prime f→(∀x∈enlarge (liftSystem F π (N.V t)),π f∣x) →
   P.Factor U W count (orders N π J' C f) (rate E (paddedBox E F lim) n (d 0) (π f))):
  P.Layer ℕ U W «Z» count R v := by
 let D:=paddedBox E F lim
 have hD:Good D:=p.stage.good
 have hd:=p.stage.dim_le
 have h₀:(0:ℚ)<d 0:=Nat.cast_pos.mpr (p.stage.positive 0 (by omega))
 have hc:(0:ℚ)<C:=Nat.cast_pos.mpr hh.positive
 have hg:0<P.E:=lt_trans zero_lt_one P.heavy
 have hV:=P.volume
 have hi:IndexTwo D n:=p.second
 obtain⟨x,hx,hdiv,hprice,S,hS,hfee⟩:=separated E (m:=14448) (D:=88024) (by decide)
  p.stage p.pos p.sub hi
 obtain⟨g,y,hg',he,hy⟩:=hh.direct.clear hx
 obtain⟨k,q,hq,hm,ho⟩:=make_factors E N hh.direct hD hd hg'
 refine⟨ratio d 1,ratio d 2,p.profile hh.size hr,range k,fun _=>1/88024,
  fun i=>rate E D n (d 0) (π (q i)),fun i=>orders N π J' C (q i),?_,?_,?_⟩
 · intro i h
   obtain⟨hq₁,hq₂⟩:=hq i (mem_range.mp h)
   exact⟨by norm_num,hf _ hq₁ (fun a ha=>(map_dvd π hq₂).trans (hy.trans (hdiv a ha)))⟩
 · have h:=hm.trans (price_dvd E hD hd hx hy)
   exact price_normal (q:=fun i=>price E D (n+1) (π (q i))) h₀
    ((add_le_add h le_rfl).trans hprice)
 · have h:=paid_squares hD hh.dim_eq hh.distinct hh.probe
    (fun i h=>charge_positive hg hV h₀ hc (hh.nonneg i h)) hh.weight hS ht hg' he
   exact square_normal hg hV h₀ hc hh.nonneg
    (fun i h=>cost_le_normal hc (ho ((J' i).comap π)) hv (hz i h))
    (fun _ _=>le_max_left _ _) h hfee
end
/- AtlasMoving71 -/
section
def Touch(N:Net K σ)(π:A →ₐ[K] B)(J:Ideal B)(C:ℕ):=
 ∃g∈J.comap π, ∃j,N.w j=C∧pderiv j g∉J.comap π
theorem Targets.moving(p:ℕ)[IsAlgClosed K][Fact p.Prime][CharP K p]
  (h:Targets N π J' U P n C D (d 0) W m)
  (q:Stage D (enlarge (liftSystem F π (N.V t))) ⊥ (n+2) d)(hi:IndexTwo D n)
  (hd:Fintype.card σ=n+2+r)
  (hc:∀i∈U,dim ((J' i).comap π)=n+r)
  {j:σ}(hf:f≠0)(hf':pderiv j f≠0)(hw:N.w j=C)
  (hy:NZ (Ideal.span {π f}) (π (pderiv j f)))
  (hx:π (pderiv j f)∈envelope E (π f))
  (hz:P.Y≤rate E D n (d 0) (π f))
  (hl:∀i∈U,orders N π J' C f i≤rate E D n (d 0) (π f)/P.Y ∨
   (Touch N π (J' i) C∧(m i:ℚ)=P.E*C*C)):
  P.Factor U W count (orders N π J' C f) (rate E D n (d 0) (π f)):=by
 let B₀:=envelope E (π f)
 have hB:Good B₀:=envelope_good E _
 obtain⟨S,hS,hs⟩:=pair_total q.good hB q.dim_le
  ((map_ne_zero_iff π h.direct.1).mpr hf) hy (envelope_self E _) hx
 have hm:=hi _ hB
 have hv:=q.dim_deg.2
 rw[deg,q.dim_deg.1] at hv
 rw[hv] at hm
 have hD:(0:ℚ)<d 0:=Nat.cast_pos.mpr (q.positive _ (Nat.zero_le _))
 have h₁:(d 0:ℚ)*(∑i∈U,copies S (J' i)*deg (J' i) D) ≤
   price E D (n+1) (π f)^2:=
  (mul_le_mul_of_nonneg_left ((copies_collect q.good h.distinct).trans hs) hD.le).trans hm
 refine Or.inr (Or.inl ⟨_,factor_normal
  (cost:=fun i=>van N ((J' i).comap π) f)
  (b:=fun i=>m i) (a:=fun i=>copies S (J' i)) (val:=fun i=>deg (J' i) D)
  (lt_trans zero_lt_one P.heavy) P.volume hD (Nat.cast_pos.mpr h.positive)
  h.weight (fun i _=>copies_nonneg _ _) h₁ hz ?_ ?_⟩)
 · intro i hq
   have ht:=(h.probe i).pair h.direct (h.dim_eq _ hq) q.dim_le hS hf hf' hy
   rw[hw] at ht
   exact partial_cost ht
 · intro i hq
   rcases hl i hq with ha|⟨⟨g,hg,k,hk,hk'⟩,he⟩
   · exact Or.inl ha
   right
   have hh:=light_pair (N:=N) (r:=r) p h.direct (h.probe i).prime
    (h.dim_eq i hq) q.dim_le hS hf hf' hy hg hk' (hk.trans hw.symm)
    (by rw[hc i hq,hd];omega) (by rw[hc i hq,h.dim_eq i hq])
   rw[hw] at hh
   rw[he]
   have hE:=P.heavy
   refine(mul_le_mul_of_nonneg_left hh (mul_nonneg (zero_le_one.trans hE.le) (Nat.cast_nonneg _))).trans_eq ?_
   ring
end
end
end Atlas71.Multi
end
end
/- AtlasRateJet71 -/
section
set_option maxRecDepth 11000
noncomputable section
namespace Atlas71.Multi
open MvPolynomial Finset Koala73.Geometry
open scoped Classical
variable{σ τ ι κ ν K:Type} [Field K][Fintype σ][Fintype τ][Fintype κ][Fintype ν][Fintype ι]
variable{E:(Fin 3 ⊕ ι) ≃ σ}{F:(Fin 3 ⊕ κ) ≃ τ}{e:(τ ⊕ ν) ≃ σ}
variable{j:(κ ⊕ ν) ≃ ι}{A:ι→ℕ}{D w:ℕ}
variable{f:MvPolynomial σ K}
def staticFee(E:(Fin 3 ⊕ ι) ≃ σ)(f:MvPolynomial σ K):=
 jetArea (wt (jetF E) f) (wt (idxF E) f)
theorem Aligned.jet_wt(h:Aligned E F e j)(f:MvPolynomial σ K):
  wt (jetF F) (generic e K f)=wt (jetF E) f:=by
 rw[wt_generic]
 simp only[jetF,keep_at,h.jet]
 rfl
theorem Aligned.idx_wt(h:Aligned E F e j)(f:MvPolynomial σ K):
  wt (idxF F) (generic e K f)=wt (idxF E) f:=by
 rw[wt_generic]
 simp only[idxF,keep_at,h.jet]
 rfl
theorem Aligned.seed_wt(h:Aligned E F e j)(f:MvPolynomial σ K)(i:κ):
  wt (seedF F i) (generic e K f)=wt (seedF E (j (.inl i))) f:=by
 rw[wt_generic]
 simp only[seedF,keep_at,h.seed]
 rfl
def faceRate(F:(Fin 3 ⊕ κ) ≃ τ)(e:(τ ⊕ ν) ≃ σ)(B:κ→ℕ)
  (f:MvPolynomial σ K):=
 rate F (paddedBox F (Param K ν) B) (Fintype.card τ-2)
  (spaceMass (Fintype.card τ) B) (generic e K f)
variable[Infinite K]
theorem Aligned.first_rate{F:(Fin 3 ⊕ Fin 0) ≃ τ}{j:(Fin 0 ⊕ ν) ≃ ι}
  (h:Aligned E F e j)(B:Fin 0→ℕ)(hf:f≠0):
  faceRate F e B f=staticFee E f/spaceVolume:=by
 letI:Infinite (Param K ν):=Infinite.of_injective (algebraMap K (Param K ν))
  (algebraMap K _).injective
 have ht:Fintype.card τ=3:=by rw[←Fintype.card_congr F];simp
 rw[faceRate,rate,ht,show 3-2+1=2 by decide,
  unit3 B ((map_ne_zero_iff _ (generic_injective e K)).mpr hf),h.jet_wt,h.idx_wt]
 rfl
theorem Aligned.other_rate{F:(Fin 3 ⊕ Fin 1) ≃ τ}{j:(Fin 1 ⊕ ν) ≃ ι}
  (h:Aligned E F e j)(B:Fin 1→ℕ)(hf:f≠0):
  faceRate F e B f=3/4*(staticFee E f/spaceVolume) +
   (wt (seedF E (j (.inl 0))) f:ℚ)*88024/(4*((B 0:ℚ)+1)):=by
 letI:Infinite (Param K ν):=Infinite.of_injective (algebraMap K (Param K ν))
  (algebraMap K _).injective
 have ht:Fintype.card τ=4:=by rw[←Fintype.card_congr F];simp
 rw[faceRate,rate,ht,show 4-2+1=3 by decide,
  unit4 B ((map_ne_zero_iff _ (generic_injective e K)).mpr hf),h.jet_wt,h.idx_wt,h.seed_wt]
 rfl
end Atlas71.Multi
end
end
section
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable{J P:Ideal R}{L:List System}{U V:System}
variable{n i j G C:ℕ}{N:Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable{axis:Bool}{d:ℕ}
variable{E z s r b a x:ℚ}
variable{μ:ℚ}{rows:Layers μ}
variable{k l:ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable{F H:R}{i₀:Fin 5}
/- AtlasSmallFactor71 -/
section
theorem wt_divisor{u:(Fin 5 →₀ ℕ)→ℕ}(hu:∀a b,u (a+b)=u a+u b)
  (hd:F∣H)(hn:H≠0):wt u F≤wt u H:=by
 obtain⟨g,rfl⟩:=hd
 unfold wt
 rw[sup_weight_mul_field u hu (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)]
 exact Nat.le_add_right _ _
theorem factorBox{m w:ℕ}{A₀:Fin 2→ℕ}
  (hd:F∣H)(hn:H≠0)(hb:H∈boxSpace slots Ω m w A₀):
  F∈boxSpace slots Ω m w A₀:=by
 rw[box_mem slots] at hb ⊢
 exact⟨(wt_divisor (jetF_add slots) hd hn).trans hb.1,
  (wt_divisor (idxF_add slots) hd hn).trans hb.2.1,
  fun i=>(wt_divisor (seedF_add slots i) hd hn).trans (hb.2.2 i)⟩
def SmallFactor(F:R):=F∈boxSpace slots Ω 88021 28892 limits
theorem small_var(h:SmallFactor F)(i:Fin 5):degreeOf i F<p7000:=by
 obtain⟨hx,_,hs⟩:=(box_mem slots).mp h
 have h₁:=hs 0
 have h₂:=hs 1
 rw[seed_wt] at h₁ h₂
 change degreeOf 3 F≤3611999 at h₁
 change degreeOf 4 F≤277199 at h₂
 apply Nat.lt_of_le_of_lt _ (show 3611999<p7000 by decide)
 apply MvPolynomial.degreeOf_le_iff.mpr
 intro d hd
 have he:=(Finset.le_sup (f:=jetF slots) hd).trans hx
 change d 0+d 1+d 2≤88021 at he
 have hv:=MvPolynomial.degreeOf_le_iff.mp h₁ d hd
 have hw:=MvPolynomial.degreeOf_le_iff.mp h₂ d hd
 fin_cases i
 · change d 0≤_;omega
 · change d 1≤_;omega
 · change d 2≤_;omega
 · exact hv
 · exact hw.trans (by decide)
theorem small_deriv(h:SmallFactor F)(hi:degreeOf i₀ F≠0):pderiv i₀ F≠0:=by
 apply MvPolynomial.pderiv_ne_zero_of_natCast_ne_zero
 rw[Ne,CharP.cast_eq_zero_iff Ω p7000]
 exact fun hd=>(small_var h i₀).not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hi) hd)
theorem factor_deriv(h:SmallFactor F)(hp:Prime F):∃i,pderiv i F≠0:=by
 by_contra! hh
 have hzero:F.vars= ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  exact small_deriv h (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hi) (hh i)
 have he:=MvPolynomial.vars_eq_empty_iff_eq_C.mp hzero
 have hn:F.coeff 0≠0:=fun h=>hp.ne_zero (by rw[he,h,map_zero])
 apply hp.not_unit
 rw[he]
 exact(isUnit_iff_ne_zero.mpr hn).map MvPolynomial.C
def Fixed(F:R):=degreeOf 3 F=0∧degreeOf 4 F=0
theorem Fixed.deriv(h:Fixed F)(i:Fin 5):Fixed (pderiv i F):=
 ⟨Nat.eq_zero_of_le_zero ((deriv_degree 3 i F).trans h.1.le),
  Nat.eq_zero_of_le_zero ((deriv_degree 4 i F).trans h.2.le)⟩
theorem moving_deriv(q:Weigh N G C)(h:SmallFactor F)(hn:¬ Fixed F):
  ∃i,pderiv i F≠0∧N.w i=C:=by
 by_cases h₃:degreeOf 3 F=0
 · exact⟨4,small_deriv h (fun h₄=>hn ⟨h₃,h₄⟩),q.second⟩
 exact⟨3,small_deriv h h₃,q.first⟩
end
/- AtlasFixed71 -/
section
local notation "BaseJet" => MvPolynomial (Fin 3) Ω
local notation "embed" => (rename (xSlot slots) : MvPolynomial (Fin 3) Ω →ₐ[Ω] R)
theorem jet_inj:Function.Injective (xSlot slots):=
 fun _ _ he=>Sum.inl.inj (slots.injective he)
theorem Fixed.of_jet(h:Fixed F):∃f:BaseJet,embed f=F:=by
 apply MvPolynomial.exists_rename_eq_of_vars_subset_range _ _ jet_inj
 intro i hi
 have hh:=MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hi
 fin_cases i
 · exact⟨0,rfl⟩
 · exact⟨1,rfl⟩
 · exact⟨2,rfl⟩
 · exact(hh h.1).elim
 · exact(hh h.2).elim
theorem fixed_jet(f:BaseJet):Fixed (embed f):=by
 have he (i:Fin 5) (hi:∀j,xSlot slots j≠i):degreeOf i (embed f)=0:=by
  by_contra hn
  obtain⟨j,_,h⟩:=MvPolynomial.mem_vars_rename _ _
   (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mpr hn)
  exact hi j h
 exact⟨he 3 (by intro j;fin_cases j<;>decide),he 4 (by intro j;fin_cases j<;>decide)⟩
theorem jet_axis(hp:Parent P true):jetIdeal P= ⊥ := by
 have hd:dim (jetIdeal P)=3:=hp.jets
 exact(prime_eq_of_dim (show(⊥ : Ideal BaseJet).IsPrime from inferInstance)
  (hp.prime.comap embed).ne_top bot_le (by rw[dim_zero_ideal,Fintype.card_fin];exact hd.ge)).symm
theorem Fixed.linked(hf:Fixed F)(h₀:F≠0)(hp:Parent P axis)
  (hm:F∈P):axis=false:=by
 cases axis
 · rfl
 obtain⟨f,rfl⟩:=hf.of_jet
 have he:f∈jetIdeal P:=hm
 rw[jet_axis hp,Ideal.mem_bot] at he
 exact False.elim (h₀ (by rw[he,map_zero]))
theorem Fixed.dvd(hf:Fixed F)(hF:Prime F)(hp:Parent P axis)
  (hm:F∈P)(h:Fixed H)(hh:H∈P):F∣H:=by
 obtain rfl:=hf.linked hF.ne_zero hp hm
 have hd:dim (jetIdeal P)=2:=hp.jets
 obtain⟨g,hg,he⟩:=prime_view hp.prime jet_inj
  (show dim (jetIdeal P)+1=Fintype.card (Fin 3) by rw[hd,Fintype.card_fin])
 have hx (y:R) (hy:Fixed y) (hi:y∈P):embed g∣y:=by
  obtain⟨f,rfl⟩:=hy.of_jet
  have hf':f∈P.comap embed:=hi
  rw[he,Ideal.mem_span_singleton] at hf'
  exact map_dvd embed hf'
 exact((hF.irreducible.dvd_iff.mp (hx F hf hm)).resolve_left hg.not_isUnit).dvd.trans (hx H h hh)
theorem Fixed.bound(q:Weigh N G C)(hf:Fixed F)(hF:Prime F)
  (hs:SmallFactor F)(hp:Parent P axis):van N P F≤G:=by
 by_contra! ht
 have hm:=(van_pos N hp.prime hF.ne_zero).mp ((Nat.zero_le _).trans_lt ht)
 obtain⟨i,hi⟩:=factor_deriv hs hF
 have hd:=(van_pos N hp.prime hi).mp
  ((Nat.sub_pos_of_lt ((q.high i).trans_lt ht)).trans_le (van_partial N hp.prime hF.ne_zero hi))
 have hu:=hf.dvd hF hp hm (hf.deriv i) hd
 exact(partial_smaller hi).not_ge (MvPolynomial.totalDegree_le_of_dvd_of_isDomain hu hi)
end
section
open MvPolynomial (support_rename_of_injective)
variable{f:MvPolynomial (Fin 3) Ω}
variable{u v:Submodule Ω (MvPolynomial (Fin 3) Ω)}
/- AtlasFixedJet71 -/
section
abbrev JetRing:=MvPolynomial (Fin 3) Ω
abbrev fromJet:JetRing →ₐ[Ω] R:=rename (xSlot slots)
abbrev jetCarry:=carry fromJet
structure JetLaw(P:Ideal R) (f:JetRing) (b a:ℕ):Prop where
 prime:Prime (fromJet f)
 equation:jetIdeal P=Ideal.span {f}
 first:∀u v,Good u→Good v →
  mixed P [jetCarry u,jetCarry v,S]=b*mixed (jetIdeal P) [u,v]
 second:∀u v,Good u→Good v →
  mixed P [jetCarry u,jetCarry v,T]=a*mixed (jetIdeal P) [u,v]
theorem JetLaw.mem{m n:ℕ}(q:JetLaw P f m n):fromJet f∈P:=by
 change f∈jetIdeal P
 rw[q.equation];exact Ideal.mem_span_singleton_self _
theorem JetLaw.test{m n:ℕ}(q:JetLaw P f m n)(hp:Parent P false)
  (h:Fixed F):F∈P↔fromJet f∣F:=by
 exact⟨(fixed_jet f).dvd q.prime hp q.mem h,fun hd=>P.mem_of_dvd hd q.mem⟩
theorem mixed_fibre(hp:P.IsPrime)(hd:dim P=3)(hi:dim (jetIdeal P)=2)
  (hU:Good U):∃b:ℕ, ∀u v,Good u→Good v →
  mixed P [jetCarry u,jetCarry v,U]=b*mixed (jetIdeal P) [u,v]:=by
 obtain⟨b,hb⟩:=growth_projection hp fromJet (by change dim P≤dim (jetIdeal P)+1;rw[hd,hi]) hU
 refine⟨b,fun u v hu hv=> ?_⟩
 have hl:ProperList [u,v]:=
  ((show ProperList [] by simp[ProperList]).cons hv).cons hu
 have hx:=hb _ hl (show dim (jetIdeal P)≤2 from hi.le)
 have h₁:Good (jetCarry u):=carry_good fromJet hu
 have h₂:Good (jetCarry v):=carry_good fromJet hv
 rw[mixed_perm (I:=P) ((repeat_pair h₂ hU).cons h₁) hd.le
  (((List.Perm.swap U (jetCarry v) []).cons (jetCarry u)).trans
   (List.Perm.swap U (jetCarry u) [jetCarry v]))]
 exact hx
theorem jet_law(hp:Parent P false):∃f b a,JetLaw P f b a:=by
 have hd:dim (jetIdeal P)=2:=hp.jets
 obtain⟨f,hf,he⟩:=prime_view hp.prime jet_inj
  (show dim (jetIdeal P)+1=Fintype.card (Fin 3) by rw[hd,Fintype.card_fin])
 obtain⟨b,hb⟩:=mixed_fibre hp.prime hp.size hd S_good
 obtain⟨a,ha⟩:=mixed_fibre hp.prime hp.size hd T_good
 exact⟨f,b,a,hf,he,hb,ha⟩
end
/- AtlasJetCarry71 -/
section
abbrev jetBox:Submodule Ω JetRing:=paddedBox threeSlots Ω (rest orderBoth limits)
theorem jet_weight(f:JetRing):wt (jetF slots) (fromJet f)=wt (jetF threeSlots) f:=by
 rw[fromJet,wt,support_rename_of_injective jet_inj,Finset.sup_image]
 apply Finset.sup_congr rfl
 intro a ha
 simp only[jetF,Function.comp_apply,Finsupp.mapDomain_apply_of_injective jet_inj]
 rfl
theorem jet_index_weight(f:JetRing):wt (idxF slots) (fromJet f)=wt (idxF threeSlots) f:=by
 rw[fromJet,wt,support_rename_of_injective jet_inj,Finset.sup_image]
 apply Finset.sup_congr rfl
 intro a ha
 simp only[idxF,Function.comp_apply,Finsupp.mapDomain_apply_of_injective jet_inj]
 rfl
theorem fromJet_mem(f:JetRing)(m w:ℕ):
  fromJet f∈boxSpace slots Ω m w ![0,0]↔
  f∈boxSpace threeSlots Ω m w (fun _=>0):=by
 rw[box_mem slots,box_mem threeSlots,jet_weight,jet_index_weight]
 have hx:∀i:Fin 2,wt (seedF slots i) (fromJet f)≤ ![0,0] i:=by
  intro i
  rw[seed_wt]
  fin_cases i
  · exact(fixed_jet f).1.le
  · exact(fixed_jet f).2.le
 simp[hx]
theorem zero_seeds(h:F∈boxSpace slots Ω i j ![0,0]):Fixed F:=by
 have hs:=((box_mem slots).mp h).2.2
 have h₃:=hs 0
 have h₄:=hs 1
 rw[seed_wt] at h₃ h₄
 exact⟨Nat.eq_zero_of_le_zero h₃,Nat.eq_zero_of_le_zero h₄⟩
theorem carry_box(m w:ℕ):jetCarry (boxSpace threeSlots Ω m w (fun _=>0)) =
  boxSpace slots Ω m w ![0,0]:=by
 ext F
 constructor
 · rintro ⟨f,hf,rfl⟩
   exact(fromJet_mem f m w).mpr hf
 intro hF
 obtain⟨f,rfl⟩:=(zero_seeds hF).of_jet
 exact⟨f,(fromJet_mem f m w).mp hF,rfl⟩
theorem jet_box_eq : jetCarry jetBox = «Y» := by
 rw [«Y»,← carry_box]
 congr 1
 unfold jetBox paddedBox
 congr 1
 funext i
 exact Fin.elim0 i
end
/- AtlasFixedArea71 -/
section
variable{m:ℕ}
theorem jet_box_good:Good jetBox:=padded_good ..
theorem jet_area_eq(hf:f≠0):
  mixed (Ideal.span {f}) [jetBox,jetBox]=88024^2*staticFee slots (fromJet f):=by
 have hs:Sharp jetBox (envelope threeSlots f) f:=
  box_sharp threeSlots (D:=88024) (m:=14448) (by decide) _ hf
 have he:price threeSlots jetBox 2 f=mixed (Ideal.span {f}) [jetBox,jetBox]:=by
  unfold price mixed
  rw[hs.symbol (n:=2) (padded_ample threeSlots Ω (rest orderBoth limits)) jet_box_good (envelope_good ..) (by rw[dim_zero_ideal];decide)]
  rfl
 rw[←he,staticFee,jet_weight,jet_index_weight]
 have hu:=unit3 (E:=threeSlots) (rest orderBoth limits) hf
 rw[Multi.normalized,base_mass,Dual.V,spaceVolume] at hu
 unfold jetBox
 linarith only[hu]
theorem JetLaw.degreeI_eq(q:JetLaw P f m n):
  degreeI P=(m:ℚ)*staticFee slots (fromJet f):=by
 have hf:f≠0:=fun h=>q.prime.ne_zero (by rw[h,map_zero])
 have h:=q.first _ _ jet_box_good jet_box_good
 rw[jet_box_eq,q.equation,jet_area_eq hf] at h
 rw[degreeI,h]
 ring
theorem JetLaw.degreeJ_eq(q:JetLaw P f m n):
  degreeJ P=(n:ℚ)*staticFee slots (fromJet f):=by
 have hf:f≠0:=fun h=>q.prime.ne_zero (by rw[h,map_zero])
 have h:=q.second _ _ jet_box_good jet_box_good
 rw[jet_box_eq,q.equation,jet_area_eq hf] at h
 rw[degreeJ,h]
 ring
end
end
end Iris71.Geo
end
end
section
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height MvPolynomial
/- IrisGeoDirectFixed -/
section
variable{C Z₀ J:Ideal R}{F:R}{d:ℕ}
local notation "v" => MvPolynomial.X
abbrev PairRing:=MvPolynomial (Fin 2) Ω
abbrev fromPair:PairRing →ₐ[Ω] R:=rename pairVar
theorem pair_inj:Function.Injective pairVar:=by intro i j;fin_cases i<;>fin_cases j<;>decide
theorem pair_excludes(f:PairRing)(i:Fin 5)(hi:2≤ i):
  degreeOf i (fromPair f)=0:=by
 by_contra h
 obtain⟨j,_,he⟩:=mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.mpr h)
 subst i
 fin_cases j<;>revert hi<;>decide
theorem moving_full(q:PlaneLaw Z₀ F d)(hb:1≤planeB F):PairFull Z₀:=by
 apply bot_unique
 intro f hf
 rw[Ideal.mem_bot]
 by_contra hn
 have h₁:=(q.test (fromPair f) (pair_excludes f 2 le_rfl)).mp hf
 have h₂:=var_dvd 4 h₁ ((map_ne_zero_iff _ (rename_injective _ pair_inj)).mpr hn)
 rw[pair_excludes f 4 (by decide)] at h₂
 exact(not_le_of_gt hb) h₂
theorem fixed_dimension(hp:C.IsPrime)(he:pEquation∈C)(hs:¬ Nonconstant C 3):
  dim (jetIdeal C)=dim C:=by
 obtain⟨c,hc⟩:=not_forall_not.mp hs
 obtain⟨d,hd⟩:=not_forall_not.mp (graph_fourth he hs)
 let e:R →ₐ[Ω] JetRing:=aeval ![v 0,v 1,v 2,MvPolynomial.C c,MvPolynomial.C d]
 let f:=geomPoint C
 have hf (g:R):g∈C↔f g=0:=by
  rw[←RingHom.mem_ker]
  exact Iff.of_eq (congrArg (fun I=>g∈I) (ker_geomPoint C).symm)
 have hh:(f.comp fromJet).comp e=f:=by
  ext i
  unfold e
  rw[AlgHom.comp_apply,AlgHom.comp_apply,aeval_X]
  fin_cases i
  · exact congrArg f (rename_X _ _)
  · exact congrArg f (rename_X _ _)
  · exact congrArg f (rename_X _ _)
  · rw[hf,map_sub,sub_eq_zero] at hc
    exact(congrArg f (rename_C _ _)).trans hc.symm
  rw[hf,map_sub,sub_eq_zero] at hd
  exact(congrArg f (rename_C _ _)).trans hd.symm
 have heq:(jetIdeal C).comap e=C:=by
  ext g
  change fromJet (e g)∈C↔_
  rw[hf,hf]
  exact iff_of_eq (congrArg (· = 0) (DFunLike.congr_fun hh g))
 have hv:=dim_pullback e (hp.comap fromJet)
 rw[show(C.comap fromJet).comap e=C from heq] at hv
 exact(dim_pullback fromJet hp).antisymm hv
theorem pair_transfer(h:jetIdeal J=jetIdeal C):J.comap fromPair=C.comap fromPair:=by
 let e:=rename (![0,1]:Fin 2→Fin 3) (R:=Ω)
 have he:fromJet.comp e=fromPair:=by
  ext i
  unfold e
  rw[AlgHom.comp_apply,rename_X,fromJet,rename_X,fromPair,rename_X]
  fin_cases i<;>rfl
 rw[←he]
 exact congrArg (fun I:Ideal JetRing=>I.comap e) h
theorem static_drop(h:Parent Z₀ false)(h₀:PairFull Z₀)(hp:C.IsPrime)(hl:Z₀≤C)
  (hs:¬ PairFull C):dim (jetIdeal C)≤1:=by
 have ht:jetIdeal Z₀<jetIdeal C:=by
  refine lt_of_le_of_ne (fun _ hx=>hl hx) ?_
  intro he
  exact hs ((pair_transfer he).symm.trans h₀)
 have he:=dim_strict (h.prime.comap fromJet) ht (hp.comap fromJet).ne_top
 change dim (jetIdeal C)<dim (jetIdeal Z₀) at he
 have hd:dim (jetIdeal Z₀)=2:=h.jets
 omega
theorem static_slice(h:Parent Z₀ false)(h₀:PairFull Z₀)(hp:C.IsPrime)(hl:Z₀≤C)
  (hs:¬ PairFull C)(hv:J.IsPrime)(hd:dim J=1)(hj:C≤J)
  (he:pEquation∈J)(hs':¬ Nonconstant J 3):
  C.comap fromPair=J.comap fromPair:=by
 apply pair_transfer
 refine prime_eq_of_dim (hp.comap fromJet) (hv.comap fromJet).ne_top (fun _ hx=>hj hx) ?_
 rw[show dim (jetIdeal J)=1 from (fixed_dimension hv he hs').trans hd]
 exact static_drop h h₀ hp hl hs
end
/- IrisGeoStaticPlane -/
section
variable{J:Ideal R}{i:Fin 2}
local notation "v" => MvPolynomial.X
local notation "B₁" => frame 1 1
theorem pair_width(f:PairRing):planeX (fromPair f)=f.totalDegree:=by
 rw[planeX,fromPair,wt,support_rename_of_injective pair_inj,Finset.sup_image,totalDegree]
 apply Finset.sup_congr rfl
 intro m hm
 have hh:Finsupp.mapDomain pairVar m 2=0:=by
  apply Nat.eq_zero_of_le_zero
  apply degreeOf_le_iff.mp (pair_excludes f 2 le_rfl).le
  rw[fromPair,support_rename_of_injective pair_inj]
  exact Finset.mem_image_of_mem _ hm
 change Finsupp.mapDomain pairVar m (pairVar 0)+Finsupp.mapDomain pairVar m (pairVar 1)+
  Finsupp.mapDomain pairVar m 2=m.degree
 rw[Finsupp.mapDomain_apply_of_injective pair_inj,Finsupp.mapDomain_apply_of_injective pair_inj,
   hh,Finsupp.degree_eq_sum,Fin.sum_univ_two,add_zero]
theorem pair_frame:carry fromPair (standard (Fin 2) Ω)≤B₁:=by
 rintro _ ⟨f,hf,rfl⟩
 change fromPair f∈B₁
 rw[frame,box_mem]
 have hh:planeX (fromPair f)≤1:=by
  rw[pair_width];simpa[standard,mem_restrictTotalDegree] using hf
 refine⟨hh,?_,?_⟩
 · apply Finset.sup_le
   intro m hm
   have hu:=(Finset.le_sup (f:=jetF slots) hm).trans hh
   have hv:=degreeOf_le_iff.mp (pair_excludes f 2 le_rfl).le _ hm
   change m 0+m 1+m 2≤1 at hu
   change m 1+2*m 2≤1
   omega
 intro j
 rw[seed_wt]
 fin_cases j
 · exact(pair_excludes f 3 (by decide)).le
 exact(pair_excludes f 4 (by decide)).le
theorem pair_dim(h:J.IsPrime)(hd:dim J=1)(hv:Nonconstant J (pairVar i)):
  dim (J.comap fromPair)=1:=by
 have hm:=(dim_pullback fromPair h).trans hd.le
 by_contra hn
 have hz:dim (J.comap fromPair)=0:=by omega
 let T:=PairRing ⧸ J.comap fromPair
 let:(J.comap fromPair).IsPrime:=h.comap _
 let:Module.Finite Ω T:=moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero hz
 let f:=Ideal.Quotient.mkₐ Ω (J.comap fromPair)
 obtain⟨a,ha⟩:=closed_const (IsIntegral.of_finite Ω (f (v i))).isAlgebraic
 have hh:v i-MvPolynomial.C a∈J.comap fromPair:=by
  rw[←Ideal.Quotient.eq_zero_iff_mem,map_sub,sub_eq_zero]
  exact ha
 apply hv a
 rwa[Ideal.mem_comap,fromPair,map_sub,rename_X,rename_C] at hh
theorem pair_equation(h:J.IsPrime)(hd:dim J=1)
  (hv:Nonconstant J 0∨Nonconstant J 1):
  ∃f:PairRing,fromPair f≠0∧f∈J.comap fromPair ∧
   (planeX (fromPair f):ℚ)≤ mixed J [B₁]:=by
 have hi:dim (J.comap fromPair)=1:=by
  rcases hv with hv|hv
  · exact pair_dim (i:=0) h hd hv
  exact pair_dim (i:=1) h hd hv
 obtain⟨f,hf,he⟩:=prime_view h pair_inj
  (show dim (J.comap fromPair)+1=Fintype.card (Fin 2) by rw[hi];decide)
 have hh:J.comap fromPair=Ideal.span {f}:=he
 have hn:f≠0:=fun hz=>hf.ne_zero (by simp[hz])
 refine⟨f,hf.ne_zero,by rw[hh];exact Ideal.mem_span_singleton_self _,?_⟩
 have hu:=ordinary_deg (J.comap fromPair)
 rw[deg,hi,List.replicate_succ,List.replicate_zero,hh,affineDegree_span_singleton hn] at hu
 obtain⟨d,hp,hm⟩:=projection_degree h fromPair (hd.trans hi.symm)
 have hb:=hm [standard (Fin 2) Ω] (by simpa[ProperList] using standard_good (Fin 2) Ω) (by simp[hi])
 rw[List.map_cons,List.map_nil,hh,hu] at hb
 rw[pair_width]
 apply le_trans _ (mixed_mono (by simp[ProperList]) hd.le
  (carry_good fromPair (standard_good _ _)) (frame_good ..) pair_frame)
 rw[hb]
 exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast hp)
end
end Iris71.Geo.Flow
end
end
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
/- Removing the common divisor before restricting seed variables keeps the
   first mixed degree and allows the surviving seed width to be counted. -/
noncomputable section
namespace Atlas71.Multi
section
open Module Finset MvPolynomial Koala73.Geometry
open scoped Classical Pointwise
variable{σ τ ι κ ν K:Type} [Field K][Fintype σ][Fintype τ]
 [Fintype ι][Fintype κ][Fintype ν]
variable{V:Submodule K (MvPolynomial σ K)}{c f:MvPolynomial σ K}
variable{E:(Fin 3 ⊕ ι) ≃ σ}{F:(Fin 3 ⊕ κ) ≃ τ}
variable{e:(τ ⊕ ν) ≃ σ}{j:(κ ⊕ ν) ≃ ι}
section
theorem Primitive.projected[Infinite K](h:Primitive V)(e:(τ ⊕ ν) ≃ σ):
  Primitive (enlarge (liftSystem (Param K ν) (generic e K) V)):=by
 intro x hx
 letI:Infinite (Param K ν):=Infinite.of_injective (algebraMap K (Param K ν))
  (algebraMap K _).injective
 let π:=generic e K
 obtain⟨a,y,ha,he,hd⟩:=(restricted e K).clear hx.ne_zero
 have aux (g:MvPolynomial σ K) (hg:g≠0) (hu:x∣π g):
   ∃p:MvPolynomial σ K,Prime p∧x∣π p∧p∣g:=by
  induction g using UniqueFactorizationMonoid.induction_on_prime with
  | h₁=>exact(hg rfl).elim
  | h₂ u hh=>exact(hx.not_isUnit (isUnit_of_dvd_unit hu (hh.map π))).elim
  | h₃ u p h0 hp ih=>
   rw[map_mul] at hu
   rcases hx.dvd_or_dvd hu with he|he
   · exact⟨p,hp,he,dvd_mul_right _ _⟩
   obtain⟨b,hb,hb',hb''⟩:=ih h0 he
   exact⟨b,hb,hb',hb''.trans (dvd_mul_left _ _)⟩
 obtain⟨p,hp,hx',hp'⟩:=aux a ha (show x∣π a from ⟨y,he⟩)
 obtain⟨g,hg,hn⟩:=h p hp
 refine⟨π g,change_enlarged _ hg,?_⟩
 intro hd'
 have ht:Ideal.span {x}≠ ⊤ := (Ideal.isPrime_span_singleton_of_prime hx).ne_top
 exact hn (incident_dvd e hp ht (Ideal.mem_span_singleton.mpr hx')
  (((map_dvd π hp').trans hd).trans hd'))
theorem lift_multiple{L:Type} [Field L][Algebra K L]
  (π:MvPolynomial σ K →ₐ[K] MvPolynomial τ L):
  liftSystem L π (multiple c V)=multiple (π c) (liftSystem L π V):=by
 apply le_antisymm
 · apply Submodule.span_le.mpr
   rintro _ ⟨_,⟨g,hg,rfl⟩,rfl⟩
   exact⟨π g,change_mem L π hg,(map_mul π c g).symm⟩
 · rintro _ ⟨x,hx,rfl⟩
   have hm:liftSystem L π V≤discount (liftSystem L π (multiple c V)) (π c):=by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,hg,rfl⟩
    change π c*π g∈liftSystem L π (multiple c V)
    rw[←map_mul]
    exact change_mem L π (show c*g∈multiple c V from ⟨g,hg,rfl⟩)
   exact hm hx
theorem enlarge_multiple:
  enlarge (multiple c V)=multiple c (enlarge V):=by
 apply le_antisymm
 · apply enlarge_le
   rintro _ ⟨g,hg,rfl⟩ u hu
   exact⟨g*monomial u 1,enlarged hg hu,(mul_assoc c g _).symm⟩
 · rintro _ ⟨x,hx,rfl⟩
   have hm:enlarge V≤discount (enlarge (multiple c V)) c:=by
    apply enlarge_le
    intro g hg u hu
    change c*(g*monomial u 1)∈enlarge (multiple c V)
    rw[←mul_assoc]
    exact enlarged (show c*g∈multiple c V from ⟨g,hg,rfl⟩) hu
   exact hm hx
theorem Stage.first_primitive{A:ι→ℕ}{n:ℕ}{d:ℕ→ℕ}
  (p:Stage (paddedBox E K A) (multiple c V) ⊥ (n+2) d)
  (hc:c≠0)[Module.Finite K V](hpr:Primitive V)
  (hf:f∈V)(ht:Attains E V f)[Infinite K]:
  price E (paddedBox E K A) (n+1) f=(d 1:ℚ):=by
 have hn:V≠ ⊥ := by
  intro hz
  rw[hz,Submodule.mem_bot] at hf
  exact ht.1 hf
 have:=p.good.2
 have motion:Motion (paddedBox E K A) V ⊥ (n+2) d:=by
  unfold Motion
  rw[←ranks_multiple hc]
  exact p.motion
 have q:=Stage.initial p.good p.ample hn p.dim_le motion p.positive
 obtain⟨⟨g,hg⟩,htg,hz,hu⟩:=((general_attain E hn).and
  (general_filtered q.ample q.good q.free)).choose
 have hfree:=hpr.free htg.1
 have hstep:=hu.rank hz hg
 rw[bot_sup_eq] at hstep
 have hcap:=box_sharp E (m:=14448) (D:=88024) (by decide) (fun i=>A i+1) htg.1
 have hb:=hz.cut_dim q.dim_le
 rw[bot_sup_eq] at hb
 obtain⟨htd,hval⟩:=(q.advance hfree hb hstep).dim_deg
 rw[deg,htd,mixed] at hval
 rw[price,ht.eq hf htg hg,mixed,hcap.symbol q.ample q.good (envelope_good E _) q.dim_le]
 exact hval
end
section
def allOnce(τ:Type)[Fintype τ]:τ →₀ ℕ:=
 Finsupp.equivFunOnFinite.symm (fun _=>1)
theorem allOnce_val(i:τ):allOnce τ i=1:=rfl
theorem Aligned.padded_witness(h:Aligned E F e j)(hf:f∈V)
  (ht:Attains E V f):
  ∃g∈enlarge (liftSystem (Param K ν) (generic e K) V),
   Attains F (enlarge (liftSystem (Param K ν) (generic e K) V)) g ∧
   wt (jetF F) g=wt (jetF E) f+3 ∧
   wt (idxF F) g=wt (idxF E) f+3 ∧
   ∀i,wt (seedF F i) g=wt (seedF E (j (.inl i))) f+1:=by
 let a:=generic e K f
 let b:MvPolynomial τ (Param K ν):=monomial (allOnce τ) 1
 have ha:a≠0:=(map_ne_zero_iff _ (generic_injective e K)).mpr ht.1
 have hb:b≠0:=by
  apply support_nonempty.mp
  simp[b,support_monomial]
 have hj:wt (jetF F) (a*b)=wt (jetF E) f+3:=by
  rw[←h.jet_wt f]
  change wt _ (a*b)=wt _ a+_
  unfold wt
  rw[sup_weight_mul_field _ (jetF_add F) ha hb]
  simp[b,support_monomial,jetF,allOnce_val]
 have hi:wt (idxF F) (a*b)=wt (idxF E) f+3:=by
  rw[←h.idx_wt f]
  change wt _ (a*b)=wt _ a+_
  unfold wt
  rw[sup_weight_mul_field _ (idxF_add F) ha hb]
  simp[b,support_monomial,idxF,allOnce_val]
 have hs (i:κ):wt (seedF F i) (a*b)=wt (seedF E (j (.inl i))) f+1:=by
  rw[←h.seed_wt f i]
  change wt _ (a*b)=wt _ a+_
  unfold wt
  rw[sup_weight_mul_field _ (seedF_add F i) ha hb]
  simp[b,support_monomial,seedF,allOnce_val]
 refine⟨a*b,enlarged (change_mem _ _ hf) (fun i=>(allOnce_val i).le),
  ⟨mul_ne_zero ha hb,?_⟩,hj,hi,hs⟩
 unfold envelope
 rw[hj,hi]
 exact box_enlarge F (h.box_le ht.2) le_rfl le_rfl (fun i=>(hs i).symm.le)
theorem LayerData.first_width{A:κ→ℕ}{n:ℕ}{d:ℕ→ℕ}{R:ℚ}
  (h:Aligned E F e j)(hc:c≠0)(hpr:Primitive V)
  (hf:f∈V)(ht:Attains E V f)[Infinite K]
  (p:LayerData F A (liftSystem (Param K ν) (generic e K) (multiple c V)) (n+2) R d):
  ∃g:MvPolynomial τ (Param K ν),g≠0 ∧
   price F (paddedBox F (Param K ν) A) (n+1) g=(d 1:ℚ) ∧
   wt (jetF F) g=wt (jetF E) f+3 ∧
   wt (idxF F) g=wt (idxF E) f+3 ∧
   ∀i,wt (seedF F i) g=wt (seedF E (j (.inl i))) f+1:=by
 letI:Infinite (Param K ν):=Infinite.of_injective (algebraMap K (Param K ν))
  (algebraMap K _).injective
 obtain⟨g,hg,hg',hrest⟩:=h.padded_witness hf ht
 have:=(envelope_good F g).2
 have:Module.Finite (Param K ν) (enlarge (liftSystem (Param K ν) (generic e K) V)):=
  Submodule.finiteDimensional_of_le hg'.2
 have hs:=p.stage
 rw[lift_multiple,enlarge_multiple] at hs
 exact⟨g,hg'.1,hs.first_primitive ((map_ne_zero_iff _ (generic_injective e K)).mpr hc)
  (hpr.projected e) hg hg',hrest⟩
end
end
section
open Module MvPolynomial Koala73.Geometry
open scoped Classical
variable{σ ι K:Type} [Field K][Fintype σ][Fintype ι]
variable{V:Submodule K (MvPolynomial σ K)}{c:MvPolynomial σ K}
variable{E:(Fin 3 ⊕ ι) ≃ σ}{A:ι→ℕ}
theorem rank_multiple_eq(hc:c≠0):
  finrank K (multiple c V)=finrank K V:=by
 have hi:Function.Injective (LinearMap.mulLeft K c):=fun _ _ h=>mul_left_cancel₀ hc h
 exact(Submodule.equivMapOfInjective _ hi V).symm.finrank_eq
theorem LayerData.full_rank{n:ℕ}{d:ℕ→ℕ}{r:ℚ} [Infinite K]
  (h:LayerData E A V n r d)(ord:MonomialOrder σ)(hv:V≤boxSpace E K 88021 28892 A):
  6*(finrank K V:ℚ)/(92151602049024 * ∏i,((A i:ℚ)+1))≤ratio d n:=by
 have hn:V≠ ⊥ := by
  intro hz
  exact h.pos (bot_unique (enlarge_le (by
   intro f hf u _
   rw[hz,Submodule.mem_bot] at hf
   simp[hf])))
 obtain⟨e,he⟩:=data_exists ord h.size hv hn le_rfl
 obtain⟨a,ha⟩:=h.stage.motion 0 n (zero_add _)
 obtain⟨b,hb⟩:=he.stage.motion 0 n (zero_add _)
 have hn':d n=e n:=by
  exact_mod_cast (ha (a+b) (a+b) (by omega) (by omega)).symm.trans
   (hb (a+b) (a+b) (by omega) (by omega))
 rw[ratio,hn',h.volume,←he.volume]
 exact he.bound
end
end Atlas71.Multi
end
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
section
local instance crossInf1:Infinite (Generic 1):=Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
local instance crossInf2:Infinite (Generic 2):=Infinite.of_injective _ (algebraMap Ω (Generic 2)).injective
variable{U V:System}{c f:R}{r:ℚ}{d e:ℕ→ℕ}
theorem transverse_width(hc:c≠0)(hpr:Primitive V)
  (hf:f∈V)(ht:Attains slots V f)
  (q:LayerData threeSlots (rest orderBoth limits)
   (liftSystem (Generic 2) (generic slots Ω) (multiple c V)) 3 r d)
  (p:LayerData fourSlots (rest orderS limits)
   (liftSystem (Generic 1) (generic slotsS Ω) (multiple c V)) 4 r e):
  4*ratio e 1-3*ratio d 1=((wt (seedF slots 1) f:ℚ)+1)/277200:=by
 obtain⟨a,ha,ha',haj,hai,_⟩:=LayerData.first_width (n:=1) alignBoth hc hpr hf ht q
 obtain⟨b,hb,hb',hbj,hbi,hbs⟩:=LayerData.first_width (n:=2) alignS hc hpr hf ht p
 have ht₃:=unit3 (E:=threeSlots) (rest orderBoth limits) ha
 have ht₄:=unit4 (E:=fourSlots) (rest orderS limits) hb
 have hd:d 0=spaceMass 3 (rest orderBoth limits):=q.volume
 have he:e 0=spaceMass 4 (rest orderS limits):=p.volume
 have hi:orderS (.inl 0)=1:=rfl
 have hl:rest orderS limits 0=277199:=rfl
 rw[ha',haj,hai,←hd] at ht₃
 rw[hb',hbj,hbi,hbs 0,hi,hl,←he] at ht₄
 unfold Atlas71.Multi.normalized at ht₃ ht₄
 unfold ratio
 push_cast at ht₄
 rw[mul_div_right_comm] at ht₃ ht₄
 linarith only[ht₃,ht₄]
end
section
local instance crossInf3:Infinite (Generic 2):=Infinite.of_injective _ (algebraMap Ω (Generic 2)).injective
variable{U V:System}{c f:R}{r:ℚ}{d e:ℕ→ℕ}
theorem transverse_count(hc:c≠0)[Module.Finite Ω V]
  (hf:f∈V)(ht:Attains slots V f)
  (hv:V≤boxSpace slots Ω 88021 28892 limits):
  finrank Ω (multiple c V)≤3612000*(wt (seedF slots 1) f+1) *
   finrank (Generic 2) (liftSystem (Generic 2) (generic slots Ω) (multiple c V)):=by
 have h:=alignBoth.rank MonomialOrder.lex ht.2
 rw[rank_multiple_eq hc,lift_multiple,
  rank_multiple_eq ((map_ne_zero_iff _ (generic_injective slots Ω)).mpr hc)]
 refine h.trans (Nat.mul_le_mul_right _ ?_)
 rw[Fin.prod_univ_two]
 change (wt (seedF slots 0) f+1)*(wt (seedF slots 1) f+1)≤_
 have hs:wt (seedF slots 0) f≤3611999:=((box_mem slots).mp (hv hf)).2.2 0
 exact Nat.mul_le_mul_right _ (Nat.succ_le_succ hs)
theorem transverse_rank
  (hv:U≤boxSpace slots Ω 88021 28892 limits)
  (hr:r≤6*(finrank Ω U:ℚ)/(92151602049024 * ∏u,((limits u:ℚ)+1)))
  (q:LayerData threeSlots (rest orderBoth limits)
   (liftSystem (Generic 2) (generic slots Ω) U) 3 r d)
  (p:LayerData fourSlots (rest orderS limits)
   (liftSystem (Generic 1) (generic slotsS Ω) U) 4 r e):
  r≤ min 1 (4*p.four.r₁-3*q.three.r₁)*q.three.r₃:=by
 have hn:U≠ ⊥ := by
  intro hz
  have hh:liftSystem (Generic 2) (generic slots Ω) U= ⊥ := by simp[liftSystem,hz]
  apply q.pos
  rw[hh]
  exact bot_unique (enlarge_le (by intro f hf _ _;rw[Submodule.mem_bot] at hf;simp[hf]))
 obtain⟨c,hc,hdiv,hpr⟩:=split_content hn
 let V:=discount U c
 have hV:V≤boxSpace slots Ω 88021 28892 limits:=
  fun _ h=>divide_box slots hc (hv h)
 have:=(box_good slots Ω 88021 28892 limits).2
 have:Module.Finite Ω V:=Submodule.finiteDimensional_of_le hV
 obtain⟨⟨f,hf⟩,ht⟩:=(general_attain slots (show V≠ ⊥ from discount_ne hn hdiv)).choose
 have he:multiple c V=U:=multiple_discount U hdiv
 have hw:=transverse_width (d:=d) (e:=e) (r:=r) hc hpr hf ht
  (by rw[he];exact q) (by rw[he];exact p)
 have hc':=transverse_count hc hf ht hV
 rw[he] at hc'
 have hm:=q.full_rank MonomialOrder.lex (alignBoth.box_le hv)
 have ht':wt (seedF slots 1) f≤277199:=((box_mem slots).mp (hV hf)).2.2 1
 have hl:((wt (seedF slots 1) f:ℚ)+1)/277200≤1:=by
  have:(wt (seedF slots 1) f:ℚ)≤277199:=by exact_mod_cast ht'
  linarith
 change r≤ min 1 (4*ratio e 1-3*ratio d 1)*ratio d 3
 rw[hw,min_eq_right hl]
 refine hr.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hm (by positivity)))
 have hh:=Nat.cast_le (α:=ℚ) |>.mpr hc'
 norm_num[Fin.prod_univ_two,limits] at hh ⊢
 linarith only[hh]
end
end Iris71.Geo
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasStaticCount71 -/
namespace Atlas71.Static
open Polynomial MvPolynomial Finset
open K1 (I K node)
open K1_14 (L liftPoly)
open K1_14_1 (PoleData MarkResidues nodeL)
open Koala6971.Order2 (hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4)
open Koala7000.Bezout3Cap (nad8 na2x na5W toGeo5 proj54 na7J
 ext5 mem_ext5_iff affineHilbertFunction_ext5_eq LengthAt4 DimLE4 dimLE4_bot dimLE4_of_le
 dimLE4_after_section one_le_lengthAt4 pointKer4 pointKer4_injective)
open Koala7014.Bezout4Cap
open K1_13_6 (GeoField)
open scoped Polynomial BigOperators TensorProduct Pointwise
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
noncomputable section
open Koala7000.StaticDiff
section
abbrev T7000:ℕ:=178363
def Cstat(k:ℕ):ℕ:=
 max (4*k) (2+(2*k*(n7000-T7000)+(T7000-k)-1)/(T7000-k))
theorem Cstat_upper{k:ℕ}(hk:k≤136504):Cstat k≤546500:=by
 unfold Cstat
 apply max_le
 · omega
 have hd:0<T7000-k:=by unfold T7000;omega
 have hh:=(Nat.div_lt_iff_lt_mul hd).mpr (show 2*k*(n7000-T7000)+(T7000-k)-1 <
   546499*(T7000-k) by unfold T7000 n7000;omega)
 omega
structure Data71 where
 overhead:ℕ
 word:I→K
structure Decode(M:Data71) (Γ:Finset K) where
 scalar:K→ Polynomial K
 distinct:Set.InjOn scalar (Γ:Set K)
 degree:∀z∈Γ,(scalar z).natDegree≤b7000+M.overhead
 hits:∀z∈Γ,T7000≤(univ.filter fun i:I=>(scalar z).eval (node i)=M.word i).card
def staticJetPoint(M:Data71){Γ:Finset K}
  (F:Decode M Γ)(γ:K):Fin 4→BaseField:=
 let ι:=algebraMap (Polynomial L) BaseField
 let sL:=liftPoly (F.scalar γ)
 ![ι sL,ι sL.derivative,ι (hasse2 sL),0]
lemma staticJetPoint_injOn (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) : Set.InjOn (staticJetPoint M F) (Γ : Set K) := by
  intro a ha b hb heq
  have h0 := congrFun heq 0
  dsimp only [staticJetPoint, Matrix.cons_val_zero] at h0
  have hL : liftPoly (F.scalar a) = liftPoly (F.scalar b) :=
    IsFractionRing.injective (Polynomial L) BaseField h0
  exact F.distinct ha hb (Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective hL)
theorem curve_proper_cut_count(M:Data71){Γ:Finset K}
  (_F:Decode M Γ){C:Ideal Poly4}(hP:C.IsPrime)(hdim:DimLE4 C 1)
  {c:Class4}(_hc:Chamber4 c.1){D:Poly4}(hD:HasCap4 D c)(hprop:D∉C)
  (pt:K→Fin 4→BaseField)(hinj:Set.InjOn pt (Γ:Set K))
  {Γ_C:Finset K}(hsub:Γ_C⊆Γ)
  (honC:∀γ∈Γ_C,C≤pointKer4 (pt γ))
  (honD:∀γ∈Γ_C,MvPolynomial.eval (pt γ) D=0):
  (Γ_C.card:ℚ)≤curveDeg4 C c:=by
 classical
 let cs:Fin 4→ Class4:= ![c,unitClass4,unitClass4,unitClass4]
 have hcov:CoversCoords4 cs:=coversCoords4_of_unit (i:=1) (by simp[cs,leClass4,leCap4,unitClass4,unitCap4])
 have hdiv:=na2v hcov C ∅ 0 hP (by simp) (by simpa using hdim) D
  (by simpa[cs] using hD) hprop Γ_C (fun γ=>pointKer4 (pt γ)) (fun _=>1)
  (fun a ha b hb heq=>hinj (hsub ha) (hsub hb) (pointKer4_injective heq))
  (fun γ hγ=>nba9 hP hdim (honC γ hγ) hprop (honD γ hγ))
 have hsum: ∑γ∈Γ_C,((1:ℕ):ℚ)*mixedDeg4 cs (pointKer4 (pt γ)) ∅ = (Γ_C.card:ℚ):=by
  simp[na66]
 rw[hsum] at hdiv
 simpa[cs,curveDeg4] using hdiv
def lowerJetPoint(M:Data71){Γ:Finset K}
  (F:Decode M Γ)(γ:K):Fin 4→BaseField:=
 let ι:=algebraMap (Polynomial L) BaseField
 let sL:=liftPoly (F.scalar γ)
 ![ι sL,ι sL.derivative,0,0]
lemma lowerJetPoint_injOn (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) : Set.InjOn (lowerJetPoint M F) (Γ : Set K) := by
  intro a ha b hb heq
  have h0 := congrFun heq 0
  dsimp only [lowerJetPoint, Matrix.cons_val_zero] at h0
  have hL : liftPoly (F.scalar a) = liftPoly (F.scalar b) :=
    IsFractionRing.injective (Polynomial L) BaseField h0
  exact F.distinct ha hb (Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective hL)
lemma eval_lowerJetPoint_eq_static(M:Data71){Γ:Finset K}
  (F:Decode M Γ)(γ:K){f:Poly4}
  (hZ:IsZFree f)(hE:∀m∈f.support,m 2=0):
  MvPolynomial.eval (lowerJetPoint M F γ) f=MvPolynomial.eval (staticJetPoint M F γ) f:=by
 rw[MvPolynomial.eval_eq',MvPolynomial.eval_eq']
 refine Finset.sum_congr rfl fun m hm=> ?_
 congr 1
 refine Finset.prod_congr rfl fun i _=> ?_
 fin_cases i
 · rfl
 · rfl
 · change lowerJetPoint M F γ 2^m 2=staticJetPoint M F γ 2^m 2
   rw[hE m hm,pow_zero,pow_zero]
 · change lowerJetPoint M F γ 3^m 3=staticJetPoint M F γ 3^m 3
   rw[hZ m hm,pow_zero,pow_zero]
theorem static_curve_count_constY(M:Data71){Γ:Finset K}
  (F:Decode M Γ){C:Ideal Poly4}{c:BaseField}
  (hY:MvPolynomial.X 0-MvPolynomial.C c∈C)
  (pt:K→Fin 4→BaseField)
  (hpt0:∀γ∈Γ,pt γ 0=algebraMap (Polynomial L) BaseField (liftPoly (F.scalar γ)))
  {Γ_C:Finset K}(hsub:Γ_C⊆Γ)
  (honC:∀γ∈Γ_C,C≤pointKer4 (pt γ)):
  Γ_C.card≤1:=by
 refine Finset.card_le_one.mpr fun a ha b hb=> ?_
 have h1:=RingHom.mem_ker.mp (honC a ha hY)
 have h2:=RingHom.mem_ker.mp (honC b hb hY)
 simp only[map_sub,MvPolynomial.eval_X,MvPolynomial.eval_C,sub_eq_zero] at h1 h2
 rw[hpt0 a (hsub ha)] at h1
 rw[hpt0 b (hsub hb)] at h2
 have hL:liftPoly (F.scalar a)=liftPoly (F.scalar b):=
  IsFractionRing.injective (Polynomial L) BaseField (h1.trans h2.symm)
 exact F.distinct (hsub ha) (hsub hb)
  (Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective hL)
theorem static_curve_count_gen (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) (hlo : 980 ≤ M.overhead) (hhi : M.overhead ≤ 5433)
    {C : Ideal Poly4} (hP : C.IsPrime) (hdim : DimLE4 C 1)
    {P : Cap4} (hCh : Chamber4 P) (h : ℕ) (hh : h = 1 ∨ h = 2)
    (hact : (h = 1 → 1 ≤ P.2.1) ∧ (h = 2 → 1 ≤ P.2.2.1))
    {R : Poly4} (hRcap : HasCap4 R (P, 0)) (hRE : h = 1 → ∀ m ∈ R.support, m 2 = 0)
    (hRinC : R ∈ C) (hsep_nC : sepH h R ∉ C)
    (pt : K → Fin 4 → BaseField)
    (hinj : Set.InjOn pt (Γ : Set K))
    (heval_eq : ∀ γ ∈ Γ, ∀ f : Poly4, IsZFree f → (h = 1 → ∀ m ∈ f.support, m 2 = 0) →
      MvPolynomial.eval (pt γ) f = MvPolynomial.eval (staticJetPoint M F γ) f)
    (hdeg_pos : 1 ≤ curveDeg4 C (P, 0))
    {Γ_C : Finset K} (hsub : Γ_C ⊆ Γ)
    (honC : ∀ γ ∈ Γ_C, C ≤ pointKer4 (pt γ)) :
    (Γ_C.card : ℚ) ≤ (Cstat (b7000 + M.overhead) : ℚ) * curveDeg4 C (P, 0) := by
  classical
  set m := M.overhead
  set k := b7000 + m
  have hkT : k < T7000 := by dsimp only [k, m, b7000, T7000]; omega
  have hkp : k < p7000 := by dsimp only [k, m, b7000, p7000]; omega
  have hk3 : 3 ≤ k := by dsimp only [k, m, b7000]; omega
  have hRZ : IsZFree R := isZFree_of_hasCap4 hRcap
  have hsepCap : HasCap4 (sepH h R) (P, 0) := by
    rcases P with ⟨d, t, u, w⟩
    rcases hh with rfl | rfl
    · exact hasCap4_mono (leClass4_mk (by omega) (by omega) le_rfl (by omega) le_rfl) (na8G hRcap)
    · exact hasCap4_mono (leClass4_mk (by omega) (by omega) (by omega) (by omega) le_rfl) (na61 hRcap)
  have hsepZ : IsZFree (sepH h R) := isZFree_sepH h hRZ
  have hsepE : h = 1 → ∀ m ∈ (sepH h R).support, m 2 = 0 := fun h1 => by
    subst h1; simp only [sepH, ↓reduceIte]; exact EFree_pderiv (hRE rfl) 1
  let Γ_bad := Γ_C.filter fun γ => MvPolynomial.eval (pt γ) (sepH h R) = 0
  let Γ_good := Γ_C.filter fun γ => MvPolynomial.eval (pt γ) (sepH h R) ≠ 0
  have hcard_split : Γ_C.card = Γ_bad.card + Γ_good.card := by
    have := Finset.card_filter_add_card_filter_not
      (s := Γ_C) (p := fun γ => MvPolynomial.eval (pt γ) (sepH h R) = 0)
    simpa [Γ_bad, Γ_good] using this.symm
  have hbad_le : (Γ_bad.card : ℚ) ≤ curveDeg4 C (P, 0) :=
    curve_proper_cut_count M F hP hdim hCh hsepCap hsep_nC pt hinj
      ((Finset.filter_subset _ _).trans hsub)
      (fun γ hγ => honC γ (Finset.mem_filter.mp hγ).1)
      (fun γ hγ => (Finset.mem_filter.mp hγ).2)
  have hdeg_s : ∀ γ ∈ Γ, (F.scalar γ).natDegree ≤ k := F.degree
  have hhits_s := F.hits
  have hnn : 0 ≤ curveDeg4 C (P, 0) := le_trans (by norm_num) hdeg_pos
  rcases Finset.eq_empty_or_nonempty Γ_good with hge | ⟨γ_ex, hγ_ex⟩
  · rw [hcard_split, hge, Finset.card_empty, add_zero]
    have h1C : (1 : ℚ) ≤ (Cstat k : ℚ) := by
      have : 1 ≤ Cstat k := le_trans (by omega : 1 ≤ 4 * k) (le_max_left _ _)
      exact_mod_cast this
    calc (Γ_bad.card : ℚ) ≤ 1 * curveDeg4 C (P, 0) := by simpa using hbad_le
      _ ≤ (Cstat k : ℚ) * curveDeg4 C (P, 0) := mul_le_mul_of_nonneg_right h1C hnn
  · have hfib : ∀ i : I, (∃ γ ∈ Γ_good, (F.scalar γ).eval (node i) ≠ M.word i) →
        ((Γ_good.filter fun γ => (F.scalar γ).eval (node i) = M.word i).card : ℚ) ≤
          (2 * k : ℚ) * curveDeg4 C (P, 0) := by
      intro i ⟨γ0, hγ0, hmiss⟩
      let Q := taylorCut h R k (nodeL i) (algebraMap K L (M.word i))
      have hQ_cap : HasCap4 Q (scaleClass4 (2 * k) (P, 0)) :=
        hasCap4_taylorCut hCh h hh hact hRcap k hk3 _ _
      have hQZ : IsZFree Q := isZFree_taylorCut h hRZ k _ _
      have hQE : h = 1 → ∀ m ∈ Q.support, m 2 = 0 := by
        intro h1; subst h1
        have hQE_cd : ∀ r, ∀ m ∈ (clearedDeriv 1 R k r).support, m 2 = 0 := by
          intro r m hm
          have hE0 : ∀ n ∈ (MvPolynomial.X (0 : Fin 4) : Poly4).support, n 2 = 0 := by
            intro n hn; rw [MvPolynomial.support_X, Finset.mem_singleton] at hn; subst hn
            exact Finsupp.single_eq_of_ne (by decide)
          have hE1 : ∀ n ∈ (MvPolynomial.X (1 : Fin 4) : Poly4).support, n 2 = 0 := by
            intro n hn; rw [MvPolynomial.support_X, Finset.mem_singleton] at hn; subst hn
            exact Finsupp.single_eq_of_ne (by decide)
          have hEpow : ∀ e, ∀ n ∈ (sepH 1 R ^ e).support, n 2 = 0 := by
            intro e
            induction e with
            | zero =>
              intro n hn
              rw [pow_zero, show (1 : Poly4) = MvPolynomial.C 1 from (map_one MvPolynomial.C).symm] at hn
              have := MvPolynomial.support_C_subset hn; rw [Finset.mem_singleton] at this; subst this; rfl
            | succ e ihe =>
              intro n hn; rw [pow_succ] at hn
              obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hn)
              simp [ihe m1 hm1, hsepE rfl m2 hm2]
          unfold clearedDeriv at hm
          split_ifs at hm
          · obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
            simp [hEpow _ m1 hm1, hE0 m2 hm2]
          · obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
            simp [hEpow _ m1 hm1, hE1 m2 hm2]
          · exfalso; omega
          · obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
            simp [hEpow _ m1 hm1, EFree_num1 (hRE rfl) _ m2 hm2]
        intro m hm
        unfold Q taylorCut at hm
        rw [sub_eq_add_neg] at hm
        rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1' | h2'
        · have hsumE : ∀ (s : Finset ℕ) (f : ℕ → Poly4),
              (∀ r ∈ s, ∀ n ∈ (f r).support, n 2 = 0) → ∀ n ∈ (∑ r ∈ s, f r).support, n 2 = 0 := by
            intro s f hf
            induction s using Finset.induction_on with
            | empty => intro n hn; simp at hn
            | insert a s ha ihs =>
              intro n hn; rw [Finset.sum_insert ha] at hn
              rcases Finset.mem_union.mp (MvPolynomial.support_add hn) with ha' | hs'
              · exact hf a (Finset.mem_insert_self a s) n ha'
              · exact ihs (fun r hr => hf r (Finset.mem_insert_of_mem hr)) n hs'
          refine hsumE _ _ (fun r _ n hn => ?_) m h1'
          obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hn)
          have := MvPolynomial.support_C_subset hm1; rw [Finset.mem_singleton] at this; subst this
          simp [hQE_cd r m2 hm2]
        · rw [MvPolynomial.support_neg] at h2'
          obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ h2')
          have := MvPolynomial.support_C_subset hm1; rw [Finset.mem_singleton] at this; subst this
          have hEpow : ∀ e, ∀ n ∈ (sepH 1 R ^ e).support, n 2 = 0 := by
            intro e
            induction e with
            | zero =>
              intro n hn
              rw [pow_zero, show (1 : Poly4) = MvPolynomial.C 1 from (map_one MvPolynomial.C).symm] at hn
              have := MvPolynomial.support_C_subset hn; rw [Finset.mem_singleton] at this; subst this; rfl
            | succ e ihe =>
              intro n hn; rw [pow_succ] at hn
              obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hn)
              simp [ihe m1 hm1, hsepE rfl m2 hm2]
          simp [hEpow _ m2 hm2]
      have hQ_eval : ∀ γ ∈ Γ_good,
          MvPolynomial.eval (pt γ) Q =
            MvPolynomial.eval (pt γ) (sepH h R) ^ (2 * (k - h) - 1) *
              algebraMap (Polynomial L) BaseField
                (Polynomial.C ((liftPoly (F.scalar γ)).eval (nodeL i) - algebraMap K L (M.word i))) := by
        intro γ hγ
        have hγΓ : γ ∈ Γ := hsub (Finset.mem_filter.mp hγ).1
        rw [heval_eq γ hγΓ Q hQZ hQE, heval_eq γ hγΓ (sepH h R) hsepZ hsepE]
        have hR0 : MvPolynomial.eval (polyJetPoint (liftPoly (F.scalar γ))) R = 0 := by
          have := RingHom.mem_ker.mp (honC γ (Finset.mem_filter.mp hγ).1 hRinC)
          rw [heval_eq γ hγΓ R hRZ hRE] at this
          simpa [staticJetPoint, polyJetPoint] using this
        have hdegL : (liftPoly (F.scalar γ)).natDegree ≤ k := by
          rw [liftPoly, Polynomial.natDegree_map]; exact hdeg_s γ hγΓ
        simpa [staticJetPoint, polyJetPoint, Q] using
          eval_taylorCut h hh hRZ hRE (by omega) hkp (nodeL i) (algebraMap K L (M.word i))
            (liftPoly (F.scalar γ)) hdegL hR0
      have hQ_nC : Q ∉ C := by
        intro hQinC
        have h0 : MvPolynomial.eval (pt γ0) Q = 0 :=
          RingHom.mem_ker.mp (honC γ0 (Finset.mem_filter.mp hγ0).1 hQinC)
        rw [hQ_eval γ0 hγ0] at h0
        have hS0 : MvPolynomial.eval (pt γ0) (sepH h R) ≠ 0 :=
          (Finset.mem_filter.mp hγ0).2
        have hdiff0 := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hS0)
        have hC0 : Polynomial.C ((liftPoly (F.scalar γ0)).eval (nodeL i) - algebraMap K L (M.word i)) = 0 :=
          IsFractionRing.injective (Polynomial L) BaseField (by simpa using hdiff0)
        have hsub0 : (liftPoly (F.scalar γ0)).eval (nodeL i) - algebraMap K L (M.word i) = 0 :=
          Polynomial.C_eq_zero.mp hC0
        have hev : (liftPoly (F.scalar γ0)).eval (nodeL i) = algebraMap K L ((F.scalar γ0).eval (node i)) := by
          rw [liftPoly, nodeL, Polynomial.eval_map_apply]
        rw [hev, sub_eq_zero] at hsub0
        exact hmiss ((algebraMap K L).injective hsub0)
      have hcut := curve_proper_cut_count M F hP hdim (chamber4_scale hCh (2 * k)) hQ_cap hQ_nC
        pt hinj (Γ_C := Γ_good.filter fun γ => (F.scalar γ).eval (node i) = M.word i)
        ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans hsub))
        (fun γ hγ => honC γ (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1)
        (fun γ hγ => by
          have hγg := (Finset.mem_filter.mp hγ).1
          have hhit : (F.scalar γ).eval (node i) = M.word i := (Finset.mem_filter.mp hγ).2
          rw [hQ_eval γ hγg]
          have hev : (liftPoly (F.scalar γ)).eval (nodeL i) = algebraMap K L (M.word i) := by
            rw [liftPoly, nodeL, Polynomial.eval_map_apply, hhit]
          rw [hev, sub_self, map_zero, map_zero, mul_zero])
      simpa [Nat.cast_mul, Nat.cast_ofNat] using hcut.trans_eq (curveDeg4_scale hdim hCh (c := (P, 0)) (2 * k))
    let dNat : ℕ := ⌊(2 * k : ℚ) * curveDeg4 C (P, 0)⌋₊
    have hinc := incidence_bound hkT M.word F.scalar
      (F.distinct.mono ((Finset.filter_subset _ _).trans hsub))
      (fun γ hγ => hdeg_s γ (hsub (Finset.mem_filter.mp hγ).1))
      (fun γ hγ => hhits_s γ (hsub (Finset.mem_filter.mp hγ).1))
      dNat (fun i hi => Nat.le_floor (hfib i hi))
    have hincQ : ((T7000 - k : ℕ) : ℚ) * ((Γ_good.card - 1 : ℕ) : ℚ) ≤
        ((n7000 - T7000 : ℕ) : ℚ) * ((2 * k : ℚ) * curveDeg4 C (P, 0)) := by
      have h1 : (((T7000 - k) * (Γ_good.card - 1) : ℕ) : ℚ) ≤ (((n7000 - T7000) * dNat : ℕ) : ℚ) := by
        exact_mod_cast hinc
      push_cast at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        (Nat.floor_le (mul_nonneg (by positivity : (0 : ℚ) ≤ (2 * k : ℚ)) hnn)) (Nat.cast_nonneg _))
    have hpos_g : 1 ≤ Γ_good.card := Finset.card_pos.mpr ⟨γ_ex, hγ_ex⟩
    have hTpos : (0 : ℚ) < ((T7000 - k : ℕ) : ℚ) := by exact_mod_cast (show 0 < T7000 - k by omega)
    have hceil_le : ((2 * k * (n7000 - T7000) : ℕ) : ℚ) ≤
        (((2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) : ℕ) : ℚ) * ((T7000 - k : ℕ) : ℚ) := by
      have hnat : 2 * k * (n7000 - T7000) ≤
          (2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) * (T7000 - k) := by
        have hD : 0 < T7000 - k := by omega
        have hdm := Nat.div_add_mod (2 * k * (n7000 - T7000) + (T7000 - k) - 1) (T7000 - k)
        have hmod := Nat.mod_lt (2 * k * (n7000 - T7000) + (T7000 - k) - 1) hD
        rw [Nat.mul_comm] at hdm
        omega
      exact_mod_cast hnat
    have hCstat_ge : (2 : ℚ) + (((2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) : ℕ) : ℚ) ≤
        (Cstat k : ℚ) := by
      exact_mod_cast (le_max_right (4 * k) (2 + (2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k)))
    have hgood_le : ((Γ_good.card - 1 : ℕ) : ℚ) ≤
        (((2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) : ℕ) : ℚ) * curveDeg4 C (P, 0) := by
      have hmul : ((T7000 - k : ℕ) : ℚ) * ((Γ_good.card - 1 : ℕ) : ℚ) ≤
          ((T7000 - k : ℕ) : ℚ) *
            ((((2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) : ℕ) : ℚ) * curveDeg4 C (P, 0)) := by
        calc ((T7000 - k : ℕ) : ℚ) * ((Γ_good.card - 1 : ℕ) : ℚ)
            ≤ ((n7000 - T7000 : ℕ) : ℚ) * ((2 * k : ℚ) * curveDeg4 C (P, 0)) := hincQ
          _ = ((2 * k * (n7000 - T7000) : ℕ) : ℚ) * curveDeg4 C (P, 0) := by push_cast; ring
          _ ≤ ((((2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) : ℕ) : ℚ) *
                ((T7000 - k : ℕ) : ℚ)) * curveDeg4 C (P, 0) := mul_le_mul_of_nonneg_right hceil_le hnn
          _ = _ := by ring
      exact le_of_mul_le_mul_left hmul hTpos
    have hcardQ : (Γ_C.card : ℚ) = (Γ_bad.card : ℚ) + 1 + ((Γ_good.card - 1 : ℕ) : ℚ) := by
      have : Γ_C.card = Γ_bad.card + 1 + (Γ_good.card - 1) := by omega
      exact_mod_cast this
    rw [hcardQ]
    calc (Γ_bad.card : ℚ) + 1 + ((Γ_good.card - 1 : ℕ) : ℚ)
        ≤ curveDeg4 C (P, 0) + curveDeg4 C (P, 0) +
            (((2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) : ℕ) : ℚ) * curveDeg4 C (P, 0) := by
          linarith
      _ = (2 + (((2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) : ℕ) : ℚ)) * curveDeg4 C (P, 0) := by
          ring
      _ ≤ (Cstat k : ℚ) * curveDeg4 C (P, 0) := mul_le_mul_of_nonneg_right hCstat_ge hnn
theorem static_curve_count(M:Data71){Γ:Finset K}
  (F:Decode M Γ)(hlo:980≤M.overhead)(hhi:M.overhead≤5433)
  {C:Ideal Poly4}(hP:C.IsPrime)(hdim:DimLE4 C 1)
  {P:Cap4}(hCh:Chamber4 P)(h:ℕ)(hh:h=1∨h=2)
  (hact:(h=1→1≤P.2.1)∧(h=2→1≤P.2.2.1))
  {R:Poly4}(hRcap:HasCap4 R (P,0))(hRE:h=1→ ∀m∈R.support,m 2=0)
  (hRinC:R∈C)(hsep_nC:sepH h R∉C)
  (hdeg_pos:1≤curveDeg4 C (P,0))
  {Γ_C:Finset K}(hsub:Γ_C⊆Γ)
  (honC:∀γ∈Γ_C,C≤pointKer4 (staticJetPoint M F γ)):
  (Γ_C.card:ℚ)≤(Cstat (b7000+M.overhead):ℚ)*curveDeg4 C (P,0):=
 static_curve_count_gen M F hlo hhi hP hdim hCh h hh hact hRcap hRE hRinC hsep_nC
  (staticJetPoint M F) (staticJetPoint_injOn M F) (fun _ _ _ _ _=>rfl) hdeg_pos hsub honC
lemma one_le_curveDeg4_of_nonconstY(M:Data71){Γ:Finset K}
  (F:Decode M Γ){C:Ideal Poly4}(hP:C.IsPrime)(hdim:DimLE4 C 1)
  {P:Cap4}(hCh:Chamber4 P)(hd:1≤P.1)
  (pt:K→Fin 4→BaseField)(hinj:Set.InjOn pt (Γ:Set K))
  {γ:K}(hγ:γ∈Γ)(honC:C≤pointKer4 (pt γ))
  (hY:MvPolynomial.X 0-MvPolynomial.C (pt γ 0)∉C):
  1≤curveDeg4 C (P,0):=by
 have hcap:HasCap4 (MvPolynomial.X 0-MvPolynomial.C (pt γ 0)) (P,0):=
  hasCap4_sub (hasCap4_mono (leClass4_mk hd (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) le_rfl) na91) (hasCap4_C _ _)
 have hc:=curve_proper_cut_count M F hP hdim hCh hcap hY pt hinj (Γ_C:={γ})
  (Finset.singleton_subset_iff.mpr hγ)
  (fun a ha=>by rw[Finset.mem_singleton.mp ha];exact honC)
  (fun a ha=>by rw[Finset.mem_singleton.mp ha];simp)
 simpa using hc
end
/- AtlasStaticLower71 -/
section
theorem static_lower_irred_count(M:Data71){Γ:Finset K}
  (F:Decode M Γ)(hlo:980≤M.overhead)(hhi:M.overhead≤5433)
  {d:ℕ}(hd1:1≤d)(hdp:d<p7000)
  {R:Poly4}(hirr:Irreducible R)
  (hRcap:HasCap4 R ((d,d,0,d),0))
  {Γ_R:Finset K}(hsub:Γ_R⊆Γ)
  (honR:∀γ∈Γ_R,MvPolynomial.eval (staticJetPoint M F γ) R=0):
  (Γ_R.card:ℚ)≤(Cstat (b7000+M.overhead):ℚ)*(d:ℚ)^2:=by
 classical
 set k:=b7000+M.overhead
 have hRZ:IsZFree R:=isZFree_of_hasCap4 hRcap
 have hRE:∀m∈R.support,m 2=0:=fun m hm=>Nat.eq_zero_of_le_zero (hRcap m hm).2.1
 by_cases hsep0:MvPolynomial.pderiv 1 R=0
 ·
  have hZ0:∀m∈R.support,m 1=0:=by
   intro m hm
   by_contra hne
   have hpos:0< m 1:=Nat.pos_of_ne_zero hne
   have hlt:m 1<p7000:=by
    have hm_cap:=hRcap m hm
    simp only[Support4Cap,Set.mem_ofPred_eq] at hm_cap
    omega
   let m':=m-Finsupp.single 1 1
   have hm_eq:m'+Finsupp.single 1 1=m:=by
    ext i;simp only[m',Finsupp.add_apply,Finsupp.tsub_apply,Finsupp.single_apply]
    split_ifs with hi
    · subst hi;omega
    · omega
   have hc:=congrArg (fun p:Poly4=>p.coeff m') hsep0
   rw[MvPolynomial.coeff_pderiv,AddMonoidAlgebra.coeff_zero,hm_eq] at hc
   have hm'1:(m' 1+1:ℕ)=m 1:=by
    have:=congrFun (congrArg DFunLike.coe hm_eq) 1
    simp at this;omega
   change R.coeff m*((m' 1+1:ℕ):BaseField)=0 at hc
   rw[hm'1] at hc
   rcases mul_eq_zero.mp hc with h0 | h0
   · exact MvPolynomial.mem_support_iff.mp hm h0
   · exact natCast_ne_zero_baseField hpos hlt h0
  let r:Polynomial BaseField:= ∑m∈R.support,Polynomial.monomial (m 0) (R.coeff m)
  have hR_eq:R=Polynomial.aeval (MvPolynomial.X (0:Fin 4):Poly4) r:=by
   rw[R.as_sum,map_sum]
   refine Finset.sum_congr rfl fun m hm=> ?_
   rw[Polynomial.aeval_monomial,Algebra.algebraMap_eq_smul_one,MvPolynomial.smul_eq_C_mul,mul_one]
   rw[MvPolynomial.monomial_eq,Finsupp.prod_fintype _ _ (fun _=>pow_zero _),
    Fin.prod_univ_four,hZ0 m hm,hRE m hm,hRZ m hm,pow_zero,pow_zero,pow_zero,
    mul_one,mul_one,mul_one]
  have hr_irr:Irreducible r:=by
   have hne:r≠0:=fun h0=>hirr.ne_zero (by rw[hR_eq,h0,map_zero])
   let ret:Poly4 →+* Polynomial BaseField:=
    MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X,0,0,0]
   have hret:∀p:Polynomial BaseField,ret (Polynomial.aeval (MvPolynomial.X 0) p)=p:=by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq=>simp[map_add,hp,hq]
    | monomial n c=>simp[ret,Polynomial.C_mul_X_pow_eq_monomial]
   refine⟨fun hu=>hirr.not_isUnit (by rw[hR_eq];exact hu.map (Polynomial.aeval (MvPolynomial.X 0)).toRingHom),
    fun a b hab=> ?_⟩
   have hmul:R=Polynomial.aeval (MvPolynomial.X 0) a*Polynomial.aeval (MvPolynomial.X 0) b:=by
    rw[hR_eq,hab,map_mul]
   rcases hirr.isUnit_or_isUnit hmul with ha | hb
   · left
     have hu':IsUnit (ret (Polynomial.aeval (MvPolynomial.X 0) a)):=ha.map ret
     rwa[hret] at hu'
   · right
     have hu':IsUnit (ret (Polynomial.aeval (MvPolynomial.X 0) b)):=hb.map ret
     rwa[hret] at hu'
  have hcard1:Γ_R.card≤1:=by
   refine Finset.card_le_one.mpr fun a ha b hb=> ?_
   have hev:∀γ∈Γ_R,r.eval (staticJetPoint M F γ 0)=0:=by
    intro γ hγ
    have h0:=honR γ hγ
    rw[hR_eq] at h0
    have hcomp:∀p:Polynomial BaseField,
      MvPolynomial.eval (staticJetPoint M F γ) (Polynomial.aeval (MvPolynomial.X 0) p) =
       p.eval (staticJetPoint M F γ 0):=by
     intro p
     induction p using Polynomial.induction_on' with
     | add p q hp hq=>simp[map_add,hp,hq]
     | monomial n c=>simp[Polynomial.eval_monomial]
    rwa[hcomp] at h0
   obtain⟨q,hq⟩:=Polynomial.dvd_iff_isRoot.mpr (hev a ha)
   have hlin_nu:¬ IsUnit (Polynomial.X-Polynomial.C (staticJetPoint M F a 0)):=by
    intro hu
    have h0:=Polynomial.natDegree_eq_zero_of_isUnit hu
    rw[Polynomial.natDegree_X_sub_C] at h0
    exact one_ne_zero h0
   have hq_u:IsUnit q:=(hr_irr.isUnit_or_isUnit hq).resolve_left hlin_nu
   have hq_ne:q≠0:=hq_u.ne_zero
   have hq_C:q=Polynomial.C (q.coeff 0):=
    Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.natDegree_eq_zero_of_isUnit hq_u)
   have hq0_ne:q.coeff 0≠0:=fun h0=>hq_ne (by rw[hq_C,h0,map_zero])
   have hb0:=hev b hb
   rw[hq,hq_C,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,
    Polynomial.eval_C] at hb0
   have hab_eq:staticJetPoint M F a 0=staticJetPoint M F b 0:=
    (sub_eq_zero.mp ((mul_eq_zero.mp hb0).resolve_right hq0_ne)).symm
   exact staticJetPoint_injOn M F (hsub ha) (hsub hb) (by
    have hL:liftPoly (F.scalar a)=liftPoly (F.scalar b):=
     IsFractionRing.injective (Polynomial L) BaseField hab_eq
    have hs:F.scalar a=F.scalar b:=
     Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective hL
    funext i;simp[staticJetPoint,hs])
  have hC1:1≤Cstat k:=le_trans (by dsimp only[k,b7000];omega:1≤4*k) (le_max_left _ _)
  have hd2:1≤d^2:=by nlinarith
  have hnat:Γ_R.card≤Cstat k*d^2:=hcard1.trans (Nat.mul_le_mul hC1 hd2)
  exact_mod_cast hnat
 ·
  let π:Poly4 →ₐ[BaseField] MvPolynomial (Fin 2) BaseField:=
   MvPolynomial.aeval ![MvPolynomial.X 0,MvPolynomial.X 1,0,0]
  let ι2:MvPolynomial (Fin 2) BaseField →ₐ[BaseField] Poly4:=
   MvPolynomial.aeval ![MvPolynomial.X 0,MvPolynomial.X 1]
  have hπι:∀p:MvPolynomial (Fin 2) BaseField,π (ι2 p)=p:=by
   intro p
   induction p using MvPolynomial.induction_on with
   | C c=>simp[π,ι2]
   | add p q hp hq=>rw[map_add,map_add,hp,hq]
   | mul_X p i hp=>
    rw[map_mul,map_mul,hp]
    fin_cases i<;>simp[π,ι2]
  have hιπ_free:∀f:Poly4,IsZFree f→(∀m∈f.support,m 2=0)→ι2 (π f)=f:=by
   intro f hfZ hfE
   rw[f.as_sum,map_sum,map_sum]
   refine Finset.sum_congr rfl fun m hm=> ?_
   rw[MvPolynomial.monomial_eq,map_mul,map_mul,MvPolynomial.aeval_C,
    MvPolynomial.algebraMap_eq,MvPolynomial.aeval_C,MvPolynomial.algebraMap_eq]
   congr 1
   rw[Finsupp.prod_fintype _ _ (fun _=>pow_zero _),Fin.prod_univ_four,
    hfE m hm,hfZ m hm,pow_zero,pow_zero,mul_one,mul_one]
   simp[π,ι2]
  have hR_irr2:Irreducible (π R):=by
   refine⟨fun hu=>hirr.not_isUnit (by rw[←hιπ_free R hRZ hRE];exact hu.map ι2.toRingHom),fun a b hab=> ?_⟩
   have hmul:R=ι2 a*ι2 b:=by rw[←hιπ_free R hRZ hRE,hab,map_mul]
   rcases hirr.isUnit_or_isUnit hmul with ha | hb
   · left;simpa[hπι] using ha.map π.toRingHom
   · right;simpa[hπι] using hb.map π.toRingHom
  let C:Ideal Poly4:=Ideal.span {MvPolynomial.X 3,MvPolynomial.X 2,R}
  have hker_sub:∀p:Poly4,p-ι2 (π p)∈Ideal.span ({MvPolynomial.X 3,MvPolynomial.X 2}:Set Poly4):=by
   intro p
   induction p using MvPolynomial.induction_on with
   | C c=>simp[π,ι2]
   | add p q hp hq=>
    rw[map_add,map_add,show p+q-(ι2 (π p)+ι2 (π q))=(p-ι2 (π p))+(q-ι2 (π q)) by ring]
    exact Ideal.add_mem _ hp hq
   | mul_X p i hp=>
    rw[map_mul,map_mul]
    have hid:p*MvPolynomial.X i-ι2 (π p)*ι2 (π (MvPolynomial.X i)) =
      (p-ι2 (π p))*MvPolynomial.X i+ι2 (π p)*(MvPolynomial.X i-ι2 (π (MvPolynomial.X i))):=by
     ring
    rw[hid]
    refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ ?_)
    fin_cases i
    · simp[π,ι2]
    · simp[π,ι2]
    · change MvPolynomial.X 2-ι2 (π (MvPolynomial.X 2))∈_
      simp only[π,ι2,MvPolynomial.aeval_X,Matrix.cons_val_two,Matrix.head_cons,
       Matrix.tail_cons,map_zero,sub_zero]
      exact Ideal.subset_span (Or.inr rfl)
    · change MvPolynomial.X 3-ι2 (π (MvPolynomial.X 3))∈_
      simp only[π,ι2,MvPolynomial.aeval_X,Matrix.cons_val_three,Matrix.head_cons,
       Matrix.tail_cons,map_zero,sub_zero]
      exact Ideal.subset_span (Or.inl rfl)
  have hC_eq:C=(Ideal.span {π R}).comap π.toRingHom:=by
   apply le_antisymm
   · rw[Ideal.span_le]
     rintro f (rfl | rfl | rfl)
     · simp[π]
     · simp[π]
     · exact Ideal.subset_span rfl
   · intro f hf
     rw[Ideal.mem_comap,Ideal.mem_span_singleton] at hf
     obtain⟨q,hq⟩:=hf
     have hq':π f=π R*q:=hq
     have hspan_le:Ideal.span ({MvPolynomial.X 3,MvPolynomial.X 2}:Set Poly4)≤C:=
      Ideal.span_mono (by intro x hx;rcases hx with rfl | rfl<;>simp)
     have hιπ_mem:ι2 (π f)∈C:=by
      rw[hq',map_mul,hιπ_free R hRZ hRE]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
     have:=Ideal.add_mem C (hspan_le (hker_sub f)) hιπ_mem
     rwa[sub_add_cancel] at this
  have hC_prime:C.IsPrime:=by
   rw[hC_eq]
   have:(Ideal.span {π R}).IsPrime:=
    (Ideal.span_singleton_prime hR_irr2.ne_zero).mpr hR_irr2.prime
   exact Ideal.IsPrime.comap π.toRingHom
  have hsep_nC:sepH 1 R∉C:=by
   intro hmem
   rw[hC_eq,Ideal.mem_comap,Ideal.mem_span_singleton] at hmem
   obtain⟨q,hq⟩:=hmem
   have hq':π (sepH 1 R)=π R*q:=hq
   have hd1:(π (sepH 1 R)).degreeOf 1<(π R).degreeOf 1:=by
    have hEq:π (sepH 1 R)=MvPolynomial.pderiv 1 (π R):=by
     rw[show sepH 1 R=MvPolynomial.pderiv 1 R by simp[sepH]]
     rw[R.as_sum,map_sum,map_sum,map_sum,map_sum]
     refine Finset.sum_congr rfl fun m hm=> ?_
     have hmon:MvPolynomial.monomial m (R.coeff m) =
       MvPolynomial.C (R.coeff m)*MvPolynomial.X 0^m 0*MvPolynomial.X 1^m 1:=by
      rw[MvPolynomial.monomial_eq,Finsupp.prod_fintype _ _ (fun _=>pow_zero _),
       Fin.prod_univ_four,hRE m hm,hRZ m hm,pow_zero,pow_zero,mul_one,mul_one,mul_assoc]
     rw[hmon]
     simp[π,Derivation.leibniz,MvPolynomial.pderiv_X]
    rw[hEq]
    have hpos1:0<(π R).degreeOf 1:=by
     by_contra h0;push Not at h0
     have hz:MvPolynomial.pderiv 1 (π R)=0:=by
      ext e;rw[MvPolynomial.coeff_pderiv,AddMonoidAlgebra.coeff_zero]
      have:e+Finsupp.single 1 1∉(π R).support:=by
       intro hmem'
       have:=MvPolynomial.le_degreeOf_of_mem_support 1 hmem'
       simp at this;omega
      rw[MvPolynomial.notMem_support_iff.mp this];simp
     rw[←hEq] at hz
     have hsepZ:=isZFree_sepH 1 hRZ
     have hsepE:∀m∈(sepH 1 R).support,m 2=0:=by
      simp only[sepH, ↓reduceIte];exact EFree_pderiv hRE 1
     have:=hιπ_free (sepH 1 R) hsepZ hsepE
     rw[hz,map_zero] at this
     exact hsep0 (by simpa[sepH] using this.symm)
    rw[MvPolynomial.degreeOf_eq_sup,Finset.sup_lt_iff hpos1]
    intro e he
    rw[MvPolynomial.mem_support_iff,MvPolynomial.coeff_pderiv] at he
    have hne_c:(π R).coeff (e+Finsupp.single 1 1)≠0:=by
     intro h0;exact he (by simp[h0])
    have hle:=MvPolynomial.le_degreeOf_of_mem_support 1 (MvPolynomial.mem_support_iff.mpr hne_c)
    simp only[Finsupp.add_apply,Finsupp.single_eq_same] at hle
    omega
   have hne_s:π (sepH 1 R)≠0:=by
    intro h0
    have hsepZ:=isZFree_sepH 1 hRZ
    have hsepE:∀m∈(sepH 1 R).support,m 2=0:=by
     simp only[sepH, ↓reduceIte];exact EFree_pderiv hRE 1
    have:=hιπ_free (sepH 1 R) hsepZ hsepE
    rw[h0,map_zero] at this
    exact hsep0 (by simpa[sepH] using this.symm)
   have hq_ne:q≠0:=fun h0=>hne_s (by rw[hq',h0,mul_zero])
   have hdeg_mul:=MvPolynomial.degreeOf_mul_eq (n:=1) hR_irr2.ne_zero hq_ne
   rw[←hq'] at hdeg_mul
   omega
  let cs:Fin 4→ Class4:= ![((d,d,0,d),0),UClass4,nag9,((d,d,0,d),0)]
  have hChD:Chamber4 (d,d,0,d):=by unfold Chamber4;dsimp only;omega
  have hcov:CoversCoords4 cs:=
   ⟨⟨2,by simp[cs,nag9]⟩,⟨2,by simp[cs,nag9]⟩,
    ⟨2,by simp[cs,nag9]⟩,⟨1,by simp[cs,UClass4]⟩⟩
  have hP0_prime:(Ideal.span ({MvPolynomial.X 3}:Set Poly4)).IsPrime:=
   (Ideal.span_singleton_prime (MvPolynomial.X_ne_zero 3)).mpr MvPolynomial.prime_X
  have hX3_reg:IsLeftRegular (Ideal.Quotient.mk (⊥ : Ideal Poly4) (MvPolynomial.X 3)):=
   IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp (by
    simp[MvPolynomial.X_ne_zero]))
  have hdim3:DimLE4 (Ideal.span ({MvPolynomial.X 3}:Set Poly4)) 3:=by
   simpa using dimLE4_after_section hX3_reg dimLE4_bot
  have hX2_nP0:MvPolynomial.X 2∉Ideal.span ({MvPolynomial.X 3}:Set Poly4):=by
   rw[Ideal.mem_span_singleton]
   intro ⟨q,hq⟩
   have:=congrArg (MvPolynomial.eval ![0,0,1,0]) hq
   simp at this
  have hP1_prime:(Ideal.span ({MvPolynomial.X 3,MvPolynomial.X 2}:Set Poly4)).IsPrime:=by
   let π32:Poly4 →+* MvPolynomial (Fin 2) BaseField:=π.toRingHom
   have heq:Ideal.span ({MvPolynomial.X 3,MvPolynomial.X 2}:Set Poly4)=RingHom.ker π32:=by
    apply le_antisymm
    · rw[Ideal.span_le];rintro f (rfl | rfl)<;>simp[π32,π]
    · intro f hf
      have h0:π f=0:=RingHom.mem_ker.mp hf
      have hsub:=hker_sub f
      rw[h0,map_zero,sub_zero] at hsub
      exact hsub
   rw[heq];exact RingHom.ker_isPrime π32
  have hX2_reg:IsLeftRegular (Ideal.Quotient.mk (Ideal.span ({MvPolynomial.X 3}:Set Poly4)) (MvPolynomial.X 2)):=
   IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hX2_nP0)
  have hP1_eq:Ideal.span ({MvPolynomial.X 3}:Set Poly4)⊔Ideal.span {MvPolynomial.X 2} =
    Ideal.span ({MvPolynomial.X 3,MvPolynomial.X 2}:Set Poly4):=by
   rw[←Ideal.span_union];congr 1
  have hdim2:DimLE4 (Ideal.span ({MvPolynomial.X 3,MvPolynomial.X 2}:Set Poly4)) 2:=by
   rw[←hP1_eq];exact dimLE4_after_section hX2_reg hdim3
  have hR_nP1:R∉Ideal.span ({MvPolynomial.X 3,MvPolynomial.X 2}:Set Poly4):=by
   intro hmem
   have hker:π R=0:=by
    have hle:Ideal.span ({MvPolynomial.X 3,MvPolynomial.X 2}:Set Poly4)≤RingHom.ker π.toRingHom:=by
     rw[Ideal.span_le];rintro f (rfl | rfl)<;>simp[π]
    exact RingHom.mem_ker.mp (hle hmem)
   exact hR_irr2.ne_zero hker
  have hR_reg:IsLeftRegular (Ideal.Quotient.mk (Ideal.span ({MvPolynomial.X 3,MvPolynomial.X 2}:Set Poly4)) R):=
   IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hR_nP1)
  have hC_sup:Ideal.span ({MvPolynomial.X 3,MvPolynomial.X 2}:Set Poly4)⊔Ideal.span {R}=C:=by
   dsimp only[C];rw[←Ideal.span_union];congr 1;ext x;simp[or_assoc,or_comm]
  have hdim1:DimLE4 C 1:=by
   rw[←hC_sup];exact dimLE4_after_section hR_reg hdim2
  have hdegC_le:curveDeg4 C ((d,d,0,d),0)≤(d:ℚ)^2:=by
   have hstep0:=naZ1 cs ⊥ ({0,2,3}:Finset (Fin 4)) 1 (by decide) (by simpa using dimLE4_bot)
    (MvPolynomial.X 3) (by simpa[cs] using na8F) hX3_reg
   have hstep1:=naZ1 cs (Ideal.span {MvPolynomial.X 3}) ({0,3}:Finset (Fin 4)) 2 (by decide)
    (by simpa using hdim3) (MvPolynomial.X 2) (by simpa[cs,nag9] using na1i) hX2_reg
   have hstep2:=naZ1 cs (Ideal.span {MvPolynomial.X 3,MvPolynomial.X 2}) ({0}:Finset (Fin 4)) 3 (by decide)
    (by simpa using hdim2) R (by simpa[cs] using hRcap) hR_reg
   rw[bot_sup_eq] at hstep0
   rw[hP1_eq] at hstep1
   rw[hC_sup] at hstep2
   have hbot:=na65 cs (fun i=>by fin_cases i<;>[exact hChD;exact chamber4_U;exact naW6;exact hChD])
   have hfin:insert (1:Fin 4) ({0,2,3}:Finset (Fin 4))=Finset.univ:=by decide
   have hins1:insert (2:Fin 4) ({0,3}:Finset (Fin 4))=({0,2,3}:Finset (Fin 4)):=by decide
   have hins2:insert (3:Fin 4) ({0}:Finset (Fin 4))=({0,3}:Finset (Fin 4)):=by decide
   rw[hfin] at hstep0;rw[hins1] at hstep1;rw[hins2] at hstep2
   have hcur:=na2I hdim1 (cs:=cs)
    (fun i=>by fin_cases i<;>[exact hChD;exact chamber4_U;exact naW6;exact hChD])
    (by
     have h1:cs 1=UClass4:=rfl
     have h2:cs 2=nag9:=rfl
     have h3:cs 3=((d,d,0,d),0):=rfl
     rw[h1,h2,h3]
     simp only[leClass4,leCap4,addClass4,addCap4,UClass4,nag9,unitClass4,unitCap4]
     omega)
   have hI4:I4 (cs 0) (cs 1) (cs 2) (cs 3)=(d:ℤ)^2:=by
    simp only[cs,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
     Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,I4,UClass4,nag9,
     M4,M4Z,cap4Z]
    ring
   calc curveDeg4 C ((d,d,0,d),0)
     = mixedDeg4 cs C {0}:=hcur.symm
    _≤ mixedDeg4 cs (Ideal.span {MvPolynomial.X 3,MvPolynomial.X 2}) {0,3}:=hstep2
    _≤ mixedDeg4 cs (Ideal.span {MvPolynomial.X 3}) {0,2,3}:=hstep1
    _≤ mixedDeg4 cs ⊥ Finset.univ:=hstep0
    _=(I4 (cs 0) (cs 1) (cs 2) (cs 3):ℚ):=hbot
    _=(d:ℚ)^2:=by rw[hI4];push_cast;rfl
  have honC:∀γ∈Γ_R,C≤pointKer4 (lowerJetPoint M F γ):=by
   intro γ hγ
   rw[show C=Ideal.span {MvPolynomial.X 3,MvPolynomial.X 2,R} from rfl,Ideal.span_le]
   rintro f (rfl | rfl | rfl)
   · simp[pointKer4,RingHom.mem_ker,lowerJetPoint]
   · simp[pointKer4,RingHom.mem_ker,lowerJetPoint]
   · rw[SetLike.mem_coe,pointKer4,RingHom.mem_ker,eval_lowerJetPoint_eq_static M F γ hRZ hRE]
     exact honR γ hγ
  by_cases hconstY:∃c:BaseField,MvPolynomial.X 0-MvPolynomial.C c∈C
  · obtain⟨c,hc⟩:=hconstY
    have hc1:=static_curve_count_constY M F hc (lowerJetPoint M F) (fun _ _=>rfl) hsub honC
    have hC1:1≤Cstat k:=le_trans (by dsimp only[k,b7000];omega:1≤4*k) (le_max_left _ _)
    have hd2:1≤d^2:=by nlinarith
    exact_mod_cast (hc1.trans (Nat.mul_le_mul hC1 hd2))
  · push Not at hconstY
    rcases Finset.eq_empty_or_nonempty Γ_R with rfl | ⟨γ0,hγ0⟩
    · simp;positivity
    · have hdeg1:=one_le_curveDeg4_of_nonconstY M F hC_prime hdim1 hChD hd1
       (lowerJetPoint M F) (lowerJetPoint_injOn M F) (hsub hγ0) (honC γ0 hγ0)
       (hconstY (lowerJetPoint M F γ0 0))
      have hcnt:=static_curve_count_gen M F hlo hhi hC_prime hdim1 hChD 1 (Or.inl rfl)
       ⟨fun _=>hd1,fun h=>by omega⟩ hRcap (fun _=>hRE)
       (Ideal.subset_span (by simp)) hsep_nC
       (lowerJetPoint M F) (lowerJetPoint_injOn M F)
       (fun γ _ f hfZ hfE=>eval_lowerJetPoint_eq_static M F γ hfZ (hfE rfl))
       hdeg1 hsub honC
      exact hcnt.trans (mul_le_mul_of_nonneg_left hdegC_le (Nat.cast_nonneg _))
theorem static_lower_count(M:Data71){Γ:Finset K}
  (F:Decode M Γ)(hlo:980≤M.overhead)(hhi:M.overhead≤5433)
  {d0:ℕ}(hdp:d0<p7000)
  {R:Poly4}(hRne:R≠0)(hRcap:HasCap4 R ((d0,d0,0,d0),0))
  {Γ_R:Finset K}(hsub:Γ_R⊆Γ)
  (honR:∀γ∈Γ_R,MvPolynomial.eval (staticJetPoint M F γ) R=0):
  (Γ_R.card:ℚ)≤546500*(d0:ℚ)^2:=by
 classical
 set k:=b7000+M.overhead
 have hC_le_cp:(Cstat k:ℚ)≤546500:=by exact_mod_cast Cstat_upper (by unfold k b7000;omega)
 suffices hgen:∀(D:ℕ) (P:Poly4) (Γ_P:Finset K),
   P≠0→ P.totalDegree≤D→D<p7000 →
   IsZFree P→(∀m∈P.support,m 2=0) →
   Γ_P⊆Γ→(∀γ∈Γ_P,MvPolynomial.eval (staticJetPoint M F γ) P=0) →
   (Γ_P.card:ℚ)≤(Cstat k:ℚ)*(P.totalDegree:ℚ)^2 by
  have htd_le:R.totalDegree≤d0:=by
   refine Finset.sup_le fun m hm=> ?_
   have hm_cap:=hRcap m hm
   simp only[Support4Cap,Set.mem_ofPred_eq] at hm_cap
   rw[Finsupp.sum_fintype _ _ (fun _=>rfl),Fin.sum_univ_four];omega
  have hres:=hgen d0 R Γ_R hRne htd_le hdp (isZFree_of_hasCap4 hRcap)
   (fun m hm=>Nat.eq_zero_of_le_zero (hRcap m hm).2.1) hsub honR
  have htdQ:(R.totalDegree:ℚ)≤(d0:ℚ):=by exact_mod_cast htd_le
  calc (Γ_R.card:ℚ)≤(Cstat k:ℚ)*(R.totalDegree:ℚ)^2:=hres
   _≤(546500:ℚ)*(d0:ℚ)^2:=
     mul_le_mul hC_le_cp (sq_le_sq' (by linarith) htdQ) (sq_nonneg _) (by norm_num)
 intro D
 induction D using Nat.strong_induction_on with
 | ind D ih=>
  intro P Γ_P hPne hPtd hDp hPZ hPE hPsub honP
  by_cases htd0:P.totalDegree=0
  ·
   have hP_C:P=MvPolynomial.C (P.coeff 0):=MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd0
   have hc0:P.coeff 0≠0:=fun h0=>hPne (by rw[hP_C,h0,map_zero])
   have hempty:Γ_P= ∅ := by
    rw[Finset.eq_empty_iff_forall_notMem]
    intro γ hγ
    have h0:=honP γ hγ
    rw[hP_C,MvPolynomial.eval_C] at h0
    exact hc0 h0
   simp only[hempty,Finset.card_empty,Nat.cast_zero]
   positivity
  · by_cases hirr:Irreducible P
    · have hPcap:HasCap4 P ((P.totalDegree,P.totalDegree,0,P.totalDegree),0):=by
       intro m hm
       have hdeg:m.degree≤P.totalDegree:=MvPolynomial.le_totalDegree hm
       rw[Finsupp.degree_eq_sum,Fin.sum_univ_four] at hdeg
       simp only[Support4Cap,Set.mem_ofPred_eq]
       have h2:=hPE m hm;have h3:=hPZ m hm
       omega
      exact static_lower_irred_count M F hlo hhi (Nat.pos_of_ne_zero htd0) (lt_of_le_of_lt hPtd hDp)
       hirr hPcap hPsub honP
    ·
     have hnu:¬ IsUnit P:=by
      intro hu
      obtain⟨u,hu⟩:=hu
      have h1:(P*(u⁻¹:Poly4ˣ)).totalDegree=0:=by
       rw[←hu,Units.mul_inv];simp
      rw[MvPolynomial.totalDegree_mul_of_isDomain hPne (Units.ne_zero _)] at h1
      omega
     have hfac:∃A B:Poly4,P=A*B∧ ¬ IsUnit A∧ ¬ IsUnit B:=by
      rw[irreducible_iff] at hirr
      push Not at hirr
      exact hirr hnu
     obtain⟨A,B,hAB,hAnu,hBnu⟩:=hfac
     have hAne:A≠0:=fun h0=>hPne (by rw[hAB,h0,zero_mul])
     have hBne:B≠0:=fun h0=>hPne (by rw[hAB,h0,mul_zero])
     have hAtd_pos:0<A.totalDegree:=by
      by_contra h0;push Not at h0
      have hAC:=MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h0)
      exact hAnu (by rw[hAC];exact(isUnit_iff_ne_zero.mpr (fun h=>hAne (by rw[hAC,h,map_zero]))).map MvPolynomial.C)
     have hBtd_pos:0<B.totalDegree:=by
      by_contra h0;push Not at h0
      have hBC:=MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h0)
      exact hBnu (by rw[hBC];exact(isUnit_iff_ne_zero.mpr (fun h=>hBne (by rw[hBC,h,map_zero]))).map MvPolynomial.C)
     have htd_add:P.totalDegree=A.totalDegree+B.totalDegree:=by
      rw[hAB];exact MvPolynomial.totalDegree_mul_of_isDomain hAne hBne
     have hdeg_add_var:∀i:Fin 4,(A*B).degreeOf i=A.degreeOf i+B.degreeOf i:=
      fun i=>MvPolynomial.degreeOf_mul_eq hAne hBne
     have hP3:P.degreeOf 3=0:=by
      rw[MvPolynomial.degreeOf_eq_sup]
      exact Nat.eq_zero_of_le_zero (Finset.sup_le fun n hn=>le_of_eq (hPZ n hn))
     have hP2:P.degreeOf 2=0:=by
      rw[MvPolynomial.degreeOf_eq_sup]
      exact Nat.eq_zero_of_le_zero (Finset.sup_le fun n hn=>le_of_eq (hPE n hn))
     have hAZ:IsZFree A:=by
      intro m hm
      have hle:=MvPolynomial.le_degreeOf_of_mem_support 3 hm
      rw[hAB,hdeg_add_var 3] at hP3;omega
     have hBZ:IsZFree B:=by
      intro m hm
      have hle:=MvPolynomial.le_degreeOf_of_mem_support 3 hm
      rw[hAB,hdeg_add_var 3] at hP3;omega
     have hAE:∀m∈A.support,m 2=0:=by
      intro m hm
      have hle:=MvPolynomial.le_degreeOf_of_mem_support 2 hm
      rw[hAB,hdeg_add_var 2] at hP2;omega
     have hBE:∀m∈B.support,m 2=0:=by
      intro m hm
      have hle:=MvPolynomial.le_degreeOf_of_mem_support 2 hm
      rw[hAB,hdeg_add_var 2] at hP2;omega
     let Γ_A:=Γ_P.filter fun γ=>MvPolynomial.eval (staticJetPoint M F γ) A=0
     let Γ_B:=Γ_P.filter fun γ=>MvPolynomial.eval (staticJetPoint M F γ) B=0
     have hcov:Γ_P⊆Γ_A ∪ Γ_B:=by
      intro γ hγ
      have h0:=honP γ hγ
      rw[hAB,map_mul] at h0
      rcases mul_eq_zero.mp h0 with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγ,h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγ,h2⟩)
     have hcard_le:Γ_P.card≤Γ_A.card+Γ_B.card:=
      (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
     have hA_cnt:=ih A.totalDegree (by omega) A Γ_A hAne le_rfl (by omega) hAZ hAE
      ((Finset.filter_subset _ _).trans hPsub) (fun γ hγ=>(Finset.mem_filter.mp hγ).2)
     have hB_cnt:=ih B.totalDegree (by omega) B Γ_B hBne le_rfl (by omega) hBZ hBE
      ((Finset.filter_subset _ _).trans hPsub) (fun γ hγ=>(Finset.mem_filter.mp hγ).2)
     calc (Γ_P.card:ℚ)≤(Γ_A.card:ℚ)+(Γ_B.card:ℚ):=by exact_mod_cast hcard_le
      _≤(Cstat k:ℚ)*(A.totalDegree:ℚ)^2+(Cstat k:ℚ)*(B.totalDegree:ℚ)^2:=
        add_le_add hA_cnt hB_cnt
      _≤(Cstat k:ℚ)*((A.totalDegree:ℚ)+(B.totalDegree:ℚ))^2:=by
        have hnnC:(0:ℚ)≤(Cstat k:ℚ):=Nat.cast_nonneg _
        have hnnAB:(0:ℚ)≤2*(A.totalDegree:ℚ)*(B.totalDegree:ℚ):=by positivity
        nlinarith
      _=(Cstat k:ℚ)*(P.totalDegree:ℚ)^2:=by rw[htd_add];push_cast;rfl
end
end
end Atlas71.Static
section
set_option maxHeartbeats 1250000
/- AtlasActive71 -/
section
noncomputable section
namespace Iris71.Motion
open Finset
open scoped Classical
variable{ι κ:Type}{I J:Finset ι}{P:Motion}
variable{w N t:ι→ℚ}{x y v R:ℚ}
def liftZero(B:Finset ι)(f:B→ℚ)(i:ι):ℚ:=
 if h:i∈B then f ⟨i,h⟩ else 0
theorem liftZero_eq(f:J→ℚ)(i:J):liftZero J f i=f i:=by
 rw[liftZero,dif_pos i.property]
theorem sum_lift(h:J⊆I)(hw:∀i∈I,i∉J→w i=0)
  (f:ι→ℚ):(∑i∈I,w i*f i)= ∑i∈J.attach,w i*f i:=by
 rw[Finset.sum_attach J (fun i=>w i*f i)]
 exact(sum_subset h (by intro i hi hn;rw[hw i hi hn,zero_mul])).symm
theorem Factor.inclusion{a:J→ℚ}
  (h:J⊆I)(hw:∀i∈I,i∉J→w i=0)
  (ha:P.Factor J.attach (fun i=>w i) (fun i=>N i) a y):
  P.Factor I w N (liftZero J a) y:=by
 rcases ha with ⟨hy,hm⟩|⟨f,hf⟩|⟨S,hS,D,hD,h₁,h₂,h₃⟩
 · left
   refine⟨hy,?_⟩
   intro i hi
   unfold liftZero
   split
   next hj=>exact hm ⟨i,hj⟩ (mem_attach ..)
   exact le_rfl
 · right;left
   refine⟨liftZero J f,hf.degree,?_,?_,?_⟩
   · intro i hi
     by_cases hj:i∈J
     · simp only[liftZero,dif_pos hj];exact hf.quad ⟨i,hj⟩ (mem_attach ..)
     simp[liftZero,hj]
   · intro i hi
     by_cases hj:i∈J
     · simp only[liftZero,dif_pos hj];exact hf.alt ⟨i,hj⟩ (mem_attach ..)
     left
     simp only[liftZero,dif_neg hj]
     exact div_nonneg (P.degree.le.trans hf.degree) P.degree.le
   rw[sum_lift h hw]
   simp only[liftZero_eq];exact hf.bezout
 right;right
 refine⟨S.image Subtype.val,?_,D,hD,?_,h₂,?_⟩
 · intro i hi
   obtain⟨j,_,rfl⟩:=mem_image.mp hi
   exact h j.property
 · rw[sum_image (fun _ _ _ _ he=>Subtype.ext he)]
   exact h₁
 rw[sum_lift h hw,sum_image (fun _ _ _ _ he=>Subtype.ext he)]
 simp only[liftZero_eq];exact h₃
theorem Layer.inclusion(h:J⊆I)(hw:∀i∈I,i∉J→w i=0)
  (ha:P.Layer κ J.attach (fun i=>w i) (fun i=>t i) (fun i=>N i) R v):
  P.Layer κ I w t N R v:=by
 obtain⟨r₁,r₂,hp,S,m,y,a,hf,hz,hs⟩:=ha
 refine⟨r₁,r₂,hp,S,m,y,fun j=>liftZero J (a j),
  fun j hj=>⟨(hf j hj).1,Factor.inclusion h hw (hf j hj).2⟩,hz,?_⟩
 rw[sum_lift h hw]
 simp only[liftZero_eq]
 exact hs
end Iris71.Motion
end
end
/- AtlasLens71 -/
section
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable{J P:Ideal R}{L:List System}{U V:System}
variable{n i j G C:ℕ}{N:Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable{axis:Bool}{d:ℕ}
variable{E z s r b a x:ℚ}
variable{μ:ℚ}{rows:Layers μ}
variable{k l:ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable{F H:R}{i₀:Fin 5}
variable{τ ι ν:Type} [Fintype τ][Fintype ι][Fintype ν]
variable{Q:Motion}
def topRate:ℚ:=88024/21672
def intrinsic(F:R):=staticFee slots F/Dual.V
theorem intrinsic_nn(F:R):0≤ intrinsic F:=
 div_nonneg (area_pos ..) Dual.V_pos.le
theorem intrinsic_dvd(hd:F∣H)(hn:H≠0):intrinsic F≤ intrinsic H:=by
 apply div_le_div_of_nonneg_right _ Dual.V_pos.le
 unfold staticFee
 rw[area_formula,area_formula]
 exact add_le_add
  (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (wt_divisor (jetF_add slots) hd hn)) (by norm_num))
  (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (wt_divisor (idxF_add slots) hd hn)) (by norm_num))
theorem high_factor(F:R):topRate*degreeOf 2 F≤ intrinsic F:=by
 have h₁:degreeOf 2 F≤wt (jetF slots) F:=by
  apply MvPolynomial.degreeOf_le_iff.mpr
  intro d hd
  exact le_trans (Nat.le_add_left _ _) (Finset.le_sup (f:=jetF slots) hd)
 have h₂:2*degreeOf 2 F≤wt (idxF slots) F:=by
  rw[MvPolynomial.degreeOf_eq_sup]
  obtain h | h:=F.support.eq_empty_or_nonempty
  · simp[h]
  obtain⟨d,hd,he⟩:=F.support.exists_mem_eq_sup h (fun d=>d 2)
  rw[he]
  exact le_trans (Nat.le_add_left _ _) (Finset.le_sup (f:=idxF slots) hd)
 rw[intrinsic,staticFee,area_formula,topRate,Dual.V]
 have h₃:(degreeOf 2 F:ℚ)≤wt (jetF slots) F:=by exact_mod_cast h₁
 have h₄:2*(degreeOf 2 F:ℚ)≤wt (idxF slots) F:=by exact_mod_cast h₂
 linarith only[h₃,h₄]
structure Lens(τ ι ν:Type) [Fintype τ] [Fintype ι] [Fintype ν] where
 e:(τ ⊕ ν) ≃ Fin 5
 u:(Fin 3 ⊕ ι) ≃ τ
 lim:ι→ℕ
 n:ℕ
 card:Fintype.card τ=n+2
 add:n+Fintype.card ν=3
 coeff:ℚ
 positive:0<coeff
 magnitude:R→ℚ
 price:∀{F:R},F≠0→faceRate u e lim F=magnitude F
 rel:∀F:R,coeff*intrinsic F≤ magnitude F
 dvd:∀{F H:R},F∣H→H≠0→magnitude F≤ magnitude H
 primary:∀{P axis},Parent P axis→independent e P
 bill:ℚ→Bool→Ideal R→ℚ
 nn:∀{P axis E},0<E→ Parent P axis→0≤bill E axis P
 degree:∀{P axis E G C},ScaleEq G C E→ Parent P axis →
  bill E axis P/(E*Dual.V)*(spaceMass (n+2) lim:ℚ)/(unitC C)^2 *
   normal2 axis G C=deg (P.map (generic e Ω)) (paddedBox u (Param Ω ν) lim)
def baseLens:Lens (Fin 3) (Fin 0) (Fin 2) where
 e:=slots
 u:=threeSlots
 lim:=rest orderBoth limits
 n:=1
 card:=Fintype.card_fin _
 add:=by simp
 coeff:=1
 positive:=zero_lt_one
 magnitude:=intrinsic
 price:=alignBoth.first_rate _
 rel:=by intro F;rw[one_mul]
 dvd:=intrinsic_dvd
 primary:=fun hp=>independent_slots hp.seeds
 bill:=fun E axis P=>multiplier axis E*degreeG P
 nn:=fun he hp=>mul_nonneg (mult_pos he _).le (degreeG_nn hp)
 degree:=degree_jet
def Pane.rate(p:Pane)(F:R):=3/4*intrinsic F +
 (wt (seedF slots (p.o (.inl 0))) F:ℚ)*88024/(4*((rest p.o limits 0:ℚ)+1))
def Pane.lens(p:Pane):Lens (Fin 4) (Fin 1) (Fin 1) where
 e:=p.e
 u:=fourSlots
 lim:=rest p.o limits
 n:=2
 card:=Fintype.card_fin _
 add:=by simp
 coeff:=3/4
 positive:=by norm_num
 magnitude:=p.rate
 price:=p.h.other_rate _
 rel:=by intro F;unfold rate;exact le_add_of_nonneg_right (by positivity)
 dvd:=by
  intro F H hd hn
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (intrinsic_dvd hd hn) (by norm_num)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (wt_divisor (seedF_add slots _) hd hn)) (by norm_num)
 primary:=fun hp=>p.ind hp.prime hp.seeds
 bill:=p.actual
 nn:=p.actual_nn
 degree:=p.weight_parent
end Iris71.Geo
end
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
/- AtlasLensControl71 -/
noncomputable section
namespace Iris71.Geo
set_option backward.isDefEq.respectTransparency false
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable{J P:Ideal R}{L:List System}{U V:System}
variable{n i j G C:ℕ}{N:Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable{axis:Bool}{d:ℕ}
variable{E z s r b a x:ℚ}
variable{μ:ℚ}{rows:Layers μ}
variable{k l:ℕ}
local notation "unitC" => Atlas71.Physical.factor
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
section
open MvPolynomial (degreeOf pderiv rename)
variable{F H:R}{i₀:Fin 5}
variable{τ ι ν:Type} [Fintype τ][Fintype ι][Fintype ν]
variable{Q:Motion}
namespace Lens
variable(l₀:Lens τ ι ν)
local notation "Fν" => Param Ω ν
section
local instance:Infinite (Param Ω ν):=Infinite.of_injective _ (algebraMap Ω (Param Ω ν)).injective
abbrev π:=generic l₀.e Ω
abbrev image(P:Ideal R):=P.map l₀.π
abbrev D:=paddedBox l₀.u Fν l₀.lim
abbrev W:=spaceMass (l₀.n+2) l₀.lim
structure Compatible(Q:Motion) (E:ℚ):Prop where
 size:Q.dim=l₀.n+2
 heavy:Q.E=E
 volume:Q.V=Dual.V
 threshold:Q.Y≤l₀.coeff*topRate
 staticCost:E*Dual.V≤Q.C*l₀.coeff
def Screen(Q:Motion)(P:Ideal R):= ∃F d,PlaneLaw P F d∧Q.Y≤l₀.magnitude F
theorem direct:Restriction l₀.π:=restricted l₀.e Ω
theorem prime(hp:Parent P axis):(l₀.image P).IsPrime:=
 (generic_prime l₀.e hp.prime (l₀.primary hp)).1
theorem center(hp:Parent P axis):(l₀.image P).comap l₀.π=P:=
 (generic_prime l₀.e hp.prime (l₀.primary hp)).2
theorem dim_eq(hp:Parent P axis):dim (l₀.image P)=l₀.n:=by
 have he:=generic_dimension l₀.e hp.prime (l₀.primary hp)
 rw[hp.size] at he
 have:=l₀.add
 unfold image π
 omega
theorem probe(q:Weigh N G C)(hp:Parent P axis):
  Nonempty (Probe N l₀.π (l₀.image P) (l₀.n+2) (normal2 axis G C)):=by
 have ha:=l₀.add
 obtain⟨p,_⟩:=q.parent l₀.direct (l₀.prime hp) (n:=l₀.n+2)
  (r:=Fintype.card ν) (axis:=axis) (by rw[l₀.center hp];exact hp)
  (by rw[l₀.dim_eq hp,l₀.center hp,hp.size];exact ha) (by omega)
 exact⟨p⟩
theorem cost_nonneg(F:R):0≤l₀.magnitude F:=
 (mul_nonneg l₀.positive.le (intrinsic_nn F)).trans (l₀.rel F)
theorem price_eq(h:F≠0):
  rate l₀.u l₀.D l₀.n l₀.W (l₀.π F)=l₀.magnitude F:=by
 have he:=l₀.price h
 rw[faceRate,l₀.card,Nat.add_sub_cancel] at he
 exact he
theorem charge_eq(hs:ScaleEq G C E)(hm:l₀.Compatible Q E)(hp:Parent P axis):
  Atlas71.Multi.charge Q.E Q.V l₀.W C (l₀.bill E axis P)*normal2 axis G C=deg (l₀.image P) l₀.D:=by
 rw[Atlas71.Multi.charge,hm.heavy,hm.volume]
 refine Eq.trans ?_ (l₀.degree hs hp)
 unfold Atlas71.Physical.factor
 ring
theorem floor(hm:l₀.Compatible Q E)(h:l₀.Screen Q P)(hF:F≠0)(hP:F∈P):
  Q.Y≤l₀.magnitude F∧Q.Y*degreeOf 2 F≤l₀.magnitude F:=by
 have he:Q.Y*degreeOf 2 F≤l₀.magnitude F:=calc
  _≤l₀.coeff*topRate*degreeOf 2 F:=mul_le_mul_of_nonneg_right hm.threshold (Nat.cast_nonneg _)
  _≤l₀.coeff*intrinsic F:=by
   rw[mul_assoc]
   exact mul_le_mul_of_nonneg_left (high_factor _) l₀.positive.le
  _≤_:=l₀.rel F
 refine⟨?_,he⟩
 by_cases hd:degreeOf 2 F=0
 · obtain⟨f,d,hf,hc⟩:=h
   exact hc.trans (l₀.dvd ((hf.test F hd).mp hP) hF)
 exact(le_mul_of_one_le_right Q.degree.le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd)).trans he
theorem axis_control(hm:l₀.Compatible Q E)(h:l₀.Screen Q P)
  (q:Weigh N G C)(hp:Parent P true)(hf:Prime F)(hs:SmallFactor F):
  (van N P F:ℚ)/C≤l₀.magnitude F/Q.Y:=by
 by_cases ht:F∈P
 · have hc:=l₀.floor hm h hf.ne_zero ht
   obtain⟨f,d,hf',_⟩:=h
   obtain⟨i,hi⟩:=factor_deriv hs hf
   have hd:jetPlaces.card=dim P:=by rw[hp.size];decide
   have hu:=Polar.bound (p:=p7000) hp.prime (q.solves hp.prime hp.light)
    hd q.outside hf hi hf'.polar hf'.free hf'.prime.not_isUnit (small_var hs 2)
   apply le_trans (b:=((max (degreeOf 2 F) 1:ℕ):ℚ))
   · apply(div_le_iff₀ (Nat.cast_pos.mpr q.pos)).mpr
     rw[mul_comm]
     exact_mod_cast hu
   rw[le_div_iff₀ Q.degree,mul_comm,Nat.cast_max,Nat.cast_one,mul_max_of_nonneg _ _ Q.degree.le,mul_one]
   exact max_le hc.2 hc.1
 rw[Nat.eq_zero_of_not_pos (mt (van_pos N hp.prime hf.ne_zero).mp ht),Nat.cast_zero,zero_div]
 exact div_nonneg (l₀.cost_nonneg _) Q.degree.le
end
/- AtlasLensTargets71 -/
section
local instance:Infinite (Param Ω ν):=Infinite.of_injective _ (algebraMap Ω (Param Ω ν)).injective
variable{κ:Type}{U₀:Finset κ}{M:κ→Ideal R}{ax:κ→Bool}
variable{w t count:κ→ℚ}{j₀:ℕ}{d₀:ℕ→ℕ}
def Invoices(Q:Motion)(U₀:Finset κ)(M:κ→Ideal R)(count:κ→ℚ):Prop:=
 ∀F:R,Prime F→Fixed F→ SmallFactor F →
  staticFee slots F<Q.L→ ∀I⊆U₀,(∀i∈I,F∈M i) →
  (∑i∈I,count i)≤Q.A*staticFee slots F^3
theorem targets(q:Weigh N G C)(hs:ScaleEq G C E)(hm:l₀.Compatible Q E)
  (hn:Set.InjOn M U₀)(hp:∀i,Parent (M i) (ax i))
  (hw:∀i∈U₀,w i=l₀.bill E (ax i) (M i)):
  Nonempty (Targets N l₀.π (fun i=>l₀.image (M i)) U₀ Q l₀.n C l₀.D l₀.W
   w (fun i=>normal2 (ax i) G C)):=by
 refine⟨⟨l₀.direct,hs.pos,hm.size,fun i=>(l₀.probe q (hp i)).some,fun i _=>l₀.dim_eq (hp i),?_,?_,?_⟩⟩
 · intro i hi j hj he
   exact hn hi hj ((l₀.center (hp i)).symm.trans ((congrArg (Ideal.comap l₀.π) he).trans (l₀.center (hp j))))
 · intro i hi
   rw[hw i hi];exact l₀.nn hs.large (hp i)
 intro i hi
 rw[hw i hi]
 exact(l₀.charge_eq hs hm (hp i)).le
theorem static_bound(hm:l₀.Compatible Q E)(F:R):
  Q.E*staticFee slots F≤Q.C*l₀.magnitude F:=by
 rw[hm.heavy]
 calc
  _=E*Dual.V*intrinsic F:=by rw[intrinsic,Dual.V];ring
  _≤Q.C*l₀.coeff*intrinsic F:=mul_le_mul_of_nonneg_right hm.staticCost (intrinsic_nn _)
  _≤_:=by rw[mul_assoc];exact mul_le_mul_of_nonneg_left (l₀.rel _) Q.constant.le
theorem order_eq(q:Parent P axis)(F:R):
  (van N ((l₀.image P).comap l₀.π) F:ℚ)/C=(van N P F:ℚ)/C:=by rw[l₀.center q]
theorem fixed_bill(q:Weigh N G C)(hs:ScaleEq G C E)(hm:l₀.Compatible Q E)
  (hp:∀i,Parent (M i) (ax i))(hw:∀i∈U₀,0≤w i)(hc:Invoices Q U₀ M count)
  (hf:Prime F)(hh:Fixed F)(hb:SmallFactor F):
  Q.Factor U₀ w count (orders N l₀.π (fun i=>l₀.image (M i)) C F) (l₀.magnitude F):=by
 let I:=U₀.filter (fun i=>F∈M i)
 refine Or.inr (Or.inr ⟨I,filter_subset _ _,staticFee slots F,area_pos ..,
  fun ht=>hc F hf hh hb ht I (filter_subset _ _) (fun i h=>(mem_filter.mp h).2),
  l₀.static_bound hm F,?_⟩)
 rw[mul_sum,show I=U₀.filter (fun i=>F∈M i) from rfl,Finset.sum_filter]
 apply sum_le_sum
 intro i hi
 rw[Multi.orders,l₀.center (hp i)]
 split
 · rw[mul_comm Q.E]
   refine mul_le_mul_of_nonneg_left ?_ (hw i hi)
   rw[hm.heavy,div_le_iff₀ (Nat.cast_pos.mpr hs.pos),←hs.ratio]
   exact Nat.cast_le.mpr (hh.bound q hf hb (hp i))
 next he=>
  rw[Nat.eq_zero_of_not_pos (mt (van_pos N (hp i).prime hf.ne_zero).mp he),
   Nat.cast_zero,zero_div,mul_zero]
theorem touching(q:Weigh N G C)(hp:Parent P false):Touch N l₀.π (l₀.image P) C:=by
 obtain⟨f,hf,hd⟩:=(show OneLight P from hp.light)
 rw[Touch,l₀.center hp]
 rcases hd with hd|hd
 · exact⟨f,hf,3,q.first,hd⟩
 · exact⟨f,hf,4,q.second,hd⟩
end
/- AtlasLensFactor71 -/
section
local instance:Infinite (Param Ω ν):=Infinite.of_injective _ (algebraMap Ω (Param Ω ν)).injective
variable{κ:Type}{U₀:Finset κ}{M:κ→Ideal R}{ax:κ→Bool}
variable{w t count:κ→ℚ}{j₀:ℕ}{d₀:ℕ→ℕ}
theorem volume_eq(p:LayerData l₀.u l₀.lim (liftSystem Fν l₀.π (N.V j₀)) (l₀.n+2) x d₀):
  d₀ 0=l₀.W:=p.volume
theorem layer_ne(p:LayerData l₀.u l₀.lim (liftSystem Fν l₀.π (N.V j₀)) (l₀.n+2) x d₀):
  N.V j₀≠ ⊥ := by
 intro he
 have h:liftSystem Fν l₀.π (N.V j₀)= ⊥ := by simp[liftSystem,he]
 apply p.pos
 rw[h]
 exact bot_unique (enlarge_le (by intro f hf _ _;rw[Submodule.mem_bot] at hf;simp[hf]))
theorem per_factor(q:Weigh N G C)(hs:ScaleEq G C E)(hm:l₀.Compatible Q E)
  (p:LayerData l₀.u l₀.lim (liftSystem Fν l₀.π (N.V j₀)) (l₀.n+2) x d₀)
  (hbox:N.V j₀≤boxSpace slots Ω 88021 28892 limits)
  (hp:∀i,Parent (M i) (ax i))(hl:∀i∈U₀,l₀.Screen Q (M i))
  (hd:Targets N l₀.π (fun i=>l₀.image (M i)) U₀ Q l₀.n C l₀.D (d₀ 0) w
   (fun i=>normal2 (ax i) G C))
  (hc:Invoices Q U₀ M count)(hf:Prime F)
  (hdiv:∀f∈enlarge (liftSystem Fν l₀.π (N.V j₀)),l₀.π F∣f):
  Q.Factor U₀ w count (Multi.orders N l₀.π (fun i=>l₀.image (M i)) C F)
   (rate l₀.u l₀.D l₀.n (d₀ 0) (l₀.π F)):=by
 have he:rate l₀.u l₀.D l₀.n (d₀ 0) (l₀.π F)=l₀.magnitude F:=by
  rw[l₀.volume_eq p];exact l₀.price_eq hf.ne_zero
 by_cases ht:∃i∈U₀,F∈M i
 · obtain⟨i,hi,hh⟩:=ht
   have hu:l₀.π F∈l₀.image (M i):=by
    rw[←Ideal.mem_comap,l₀.center (hp i)]
    exact hh
   obtain⟨g,hg,hg',hg''⟩:=incident_factor l₀.e (l₀.layer_ne p) hf
    (l₀.prime (hp i)).ne_top hu hdiv
   have hb:SmallFactor F:=factorBox hg'' hg' (hbox hg)
   by_cases h:Fixed F
   · rw[he]
     exact l₀.fixed_bill q hs hm hp hd.nonneg hc hf h hb
   obtain⟨j,hj,hw⟩:=moving_deriv q hb h
   have hy:=incident_nz l₀.e hf (l₀.prime (hp i)).ne_top hu hj
   have hdim:Fintype.card (Fin 5)=l₀.n+2+Fintype.card ν:=by
    have:=l₀.add;rw[Fintype.card_fin];omega
   refine hd.moving (E:=l₀.u) p7000 p.stage p.second hdim ?_ hf.ne_zero hj hw hy
    (generic_deriv l₀.e l₀.u j F) ?_ ?_
   · intro i' _
     rw[l₀.center (hp i'),(hp i').size,l₀.add]
   · rw[he]
     exact(l₀.floor hm (hl i hi) hf.ne_zero hh).1
   intro k hk
   have hpk:=hp k
   cases hh':ax k with
   | true=>
    rw[hh'] at hpk
    left
    rw[Multi.orders,l₀.center hpk,he]
    exact l₀.axis_control hm (hl k hk) q hpk hf hb
   | false=>
    rw[hh'] at hpk
    right
    refine⟨l₀.touching q hpk,?_⟩
    simp[normal2,hs.ratio,hm.heavy]
 push Not at ht
 left
 rw[he]
 refine⟨l₀.cost_nonneg _,?_⟩
 intro i hi
 rw[Multi.orders,l₀.center (hp i),Nat.eq_zero_of_not_pos
  (mt (van_pos N (hp i).prime hf.ne_zero).mp (ht i hi)),Nat.cast_zero,zero_div]
end
/- AtlasLensSource71 -/
section
local instance:Infinite (Param Ω ν):=Infinite.of_injective _ (algebraMap Ω (Param Ω ν)).injective
variable{κ:Type}{U₀:Finset κ}{M:κ→Ideal R}{ax:κ→Bool}
variable{w t count:κ→ℚ}{j₀:ℕ}{d₀:ℕ→ℕ}
theorem layer(q:Weigh N G C)(hs:ScaleEq G C E)(hm:l₀.Compatible Q E)
  (p:LayerData l₀.u l₀.lim (liftSystem Fν l₀.π (N.V j₀)) (l₀.n+2) x d₀)
  (ht:j₀≤N.T)(hx:0<x)(hbox:N.V j₀≤boxSpace slots Ω 88021 28892 limits)
  (hn:Set.InjOn M U₀)(hp:∀i,Parent (M i) (ax i))
  (hw:∀i∈U₀,w i=l₀.bill E (ax i) (M i))
  (hl:∀i∈U₀,l₀.Screen Q (M i))(hc:Invoices Q U₀ M count)
  (hz:∀i∈U₀,age N C (M i)≤t i):
  Q.Layer ℕ U₀ w t count x (j₀/unitC C):=by
 have h:=l₀.targets q hs hm hn hp hw
 rw[←l₀.volume_eq p] at h
 exact layer_motion p h.some hx ht le_rfl
  (by intro i hi;rw[l₀.center (hp i)];exact hz i hi)
  (fun _=>l₀.per_factor q hs hm p hbox hp hl h.some hc)
theorem Invoices.lift(hc:Invoices Q U₀ M count){I:Finset κ}(hi:I⊆U₀):
  Invoices Q I.attach (fun j=>M j) (fun j=>count j):=by
 intro F hf hh hb hl S hS hs
 have h:=hc F hf hh hb hl (S.image Subtype.val)
  (by intro i h;obtain⟨k,_,rfl⟩:=mem_image.mp h;exact hi k.property)
  (by intro i h;obtain⟨k,hk,rfl⟩:=mem_image.mp h;exact hs k hk)
 rw[sum_image (fun _ _ _ _ he=>Subtype.ext he)] at h
 exact h
theorem source(q:Weigh N G C)(hs:ScaleEq G C E)(hm:l₀.Compatible Q E)
  (hF:Focus N l₀.π l₀.u l₀.lim (unitC C) (l₀.n+2) rows)
  (hbox:∀j,N.V j≤boxSpace slots Ω 88021 28892 limits)
  (hw:∀i∈U₀,0≤w i)(ht:∀i∈U₀,0≤t i)
  (hprice:∀i∈U₀,Q.f*w i≤count i)
  (hn:∀i∈U₀,w i≠0→ ∀j∈U₀,w j≠0→M i=M j→i=j)
  (hp:∀i∈U₀,w i≠0→ Parent (M i) (ax i)∧w i=l₀.bill E (ax i) (M i) ∧
   l₀.Screen Q (M i)∧age N C (M i)≤t i)
  (hc:Invoices Q U₀ M count):Q.Source ℕ rows U₀ w t count:=by
 refine⟨hw,ht,hprice,?_⟩
 intro I hI _ i hi hR
 obtain⟨j,d,hj,he,hd⟩:=hF.layer i hi hR
 let J:=I.filter (fun k=>w k≠0)
 have hj':J⊆I:=filter_subset _ _
 have hU:=hj'.trans hI
 have hne (k:J):w k≠0:=(mem_filter.mp k.property).2
 have hp' (k:J):=hp k (hU k.property) (hne k)
 rw[←he]
 apply Motion.Layer.inclusion hj' (fun k hk hn=>by
  by_contra h;exact hn (mem_filter.mpr ⟨hk,h⟩))
 exact l₀.layer (M:=fun k:J=>M k) (ax:=fun k=>ax k) q hs hm hd hj hR (hbox j)
  (fun k _ i _ h=>Subtype.ext (hn k (hU k.property) (hne k) i (hU i.property) (hne i) h))
  (fun k=>(hp' k).1) (fun k _=>(hp' k).2.1) (fun k _=>(hp' k).2.2.1)
  (hc.lift hU) (fun k _=>(hp' k).2.2.2)
end
end Lens
end
/- AtlasPaneSum71 -/
section
namespace Pane
variable(p:Pane)
variable{ι:Type}{U₀:Finset ι}{M:ι→Ideal R}
variable{f:ι→Bool}{t:ι→ℚ}{d₀:ι→ℕ}
local instance:Infinite (Generic 1):=Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
def payment(E b r:ℚ)(P:Ideal R)(k:ℕ):=share b k r (p.cost E P k)
theorem pay_nn(hs:0<E)(hb:0≤b)(hr:0≤r)(hp:Child P k):
  0≤p.payment E b r P k:=by
 have:=p.child_nonneg hs hp
 unfold payment share
 split<;>positivity
theorem coarse(q:Weigh N G C)(hs:ScaleEq G C E)(hz:0≤z)(hs':0<s)
  (hF:Focus N p.π fourSlots (rest p.o limits) (unitC C) 4 rows)
  (hn:Set.InjOn M U₀)(hp:∀i∈U₀,Parent (M i) (f i))
  (ht:∀i∈U₀,Early N C (M i) z s (t i))(hl:∀i∈U₀,z≤t i):
  CoarseSource rows z s (E*Dual.V) U₀ (fun i=>p.actual E (f i) (M i)) t:=by
 refine hF.coarse (L:=fun i=>p.image (M i)) hs' hz (mul_pos hs.large Dual.V_pos) ?_
  (fun i hi=>p.site_parent q hs (hp i hi) (ht i hi)) hl
 intro i hi j hj h
 have h₁:=hp i hi
 have h₂:=hp j hj
 have h₃:=p.compare h₁.prime (p.ind h₁.prime h₁.seeds) h₂.prime (p.ind h₂.prime h₂.seeds) h
 exact hn hi hj (prime_eq_of_dim h₁.prime h₂.prime.ne_top h₃ (by rw[h₁.size,h₂.size]))
theorem child_compare(hn:∀i∈U₀, ∀j∈U₀,M i≤M j→i=j)
  (hp:∀i∈U₀,Child (M i) (d₀ i)):
  ∀i∈U₀, ∀j∈U₀,p.image (M i)≤p.image (M j)→i=j:=by
 intro i hi j hj h
 exact hn i hi j hj (p.compare (hp i hi).prime (p.child_ind (hp i hi)) (hp j hj).prime
  (p.child_ind (hp j hj)) h)
theorem pressure(q:Weigh N G C)(hs:ScaleEq G C E)(hs':0<s)(hb:0≤b)
  (hF:Focus N p.π fourSlots (rest p.o limits) (unitC C) 4 rows)
  (hn:∀i∈U₀, ∀j∈U₀,M i≤M j→i=j)
  (hp:∀i∈U₀,Child (M i) (d₀ i))
  (ht:∀i∈U₀,Later N C (M i) (d₀ i) z s b (t i))
  (hl:∀i∈U₀,0≤t i)(hr:∀i∈U₀,t i≤childCap s):
  Pressure rows z s b (∑i∈U₀,p.payment E b (t i) (M i) (d₀ i)):=
 hF.pressure (L:=fun i=>p.image (M i)) (q:=fun i=>p.cost E (M i) (d₀ i)) (k:=d₀)
  hs' hb (p.child_compare hn hp) (fun i hi=>p.site_child q hs (hp i hi) (ht i hi))
  (fun i hi=>(hp i hi).small) hl hr
end Pane
end
end Iris71.Geo
end
namespace Iris71.Dual
/- IrisDualRoot -/
section
structure Step where
 g:ℕ
 v:ℕ
 y:ℕ
def Step.large(a:Step):Bool:=
 decide ((unit+timesUp 119700000 a.g)*unit≤a.v^2)
def Phase.recN(P:Phase)(g:ℕ):=reciprocalN (P.L₂*g)
def Phase.argument(P:Phase)(g h:ℕ):=
 overUp (timesUp (timesUp g g) h) (P.recN g)
def Step.root(a:Step)(P:Phase)(h:ℕ):Bool:=
 decide (P.recN a.g=0∨(P.argument a.g h)^3*unit≤a.y^4)
def Step.top(a:Step)(P:Phase)(h:ℕ):ℕ:=
 if P.recN a.g=0 then 265*unit else
  min (265*unit) (timesUp 649064 (timesUp a.g h)+timesUp 167182 a.y)
variable{a:Step}{P:Phase}{z:Entry}{h t y:ℕ}
theorem Step.large_bound(hv:a.large=true):
  1+val 119700000*val a.g≤(val a.v)^2:=by
 apply le_trans (add_le_add le_rfl (le_timesUp _ _))
 rw[←val_unit, ←val_add]
 have h':=Nat.cast_le (α:=ℚ) |>.mpr (of_decide_eq_true hv)
 push_cast at h'
 have:=unit_q
 unfold val Certificate.rat
 field_simp
 push_cast
 linarith only[h']
theorem root_bound(hv:t^3*unit≤y^4):(val t)^3≤(val y)^4:=by
 have h':=Nat.cast_le (α:=ℚ) |>.mpr hv
 push_cast at h'
 have:=unit_q
 unfold val Certificate.rat
 field_simp
 linarith only[h']
theorem Phase.recN_bound(P:Phase)(g:ℕ):
  val (P.recN g)≤reciprocal (P.L₂*val g):=
 reciprocalN_le (val_scale _ _).ge
theorem Phase.argument_bound(P:Phase)(g h:ℕ)(hu:0<P.recN g):
  val g ^2*val h/reciprocal (P.L₂*val g)≤val (P.argument g h):=by
 have hn:=P.recN_bound g
 apply(div_le_iff₀ ((val_pos hu).trans_le hn)).mpr
 apply le_trans _ (mul_le_mul_of_nonneg_left hn (val_nn _))
 apply le_trans _ (le_overUp _ hu)
 rw[sq]
 exact(mul_le_mul_of_nonneg_right (le_timesUp _ _) (val_nn _)).trans (le_timesUp _ _)
theorem Step.top_bound(hz:Charged P z)(hb:P.Sleeping z)
  (hg:z.G≤val a.g)(hh:z.J-z.G/2≤val h)
  (hu:a.root P h=true):z.N≤val (a.top P h):=by
 have hn:z.N≤val (265*unit):=by rw[val_whole];norm_num;exact hz.limit
 unfold top
 split
 · exact hn
 rename_i he
 rw[val_min,val_add]
 refine le_min hn ?_
 have hp:0<P.recN a.g:=Nat.pos_of_ne_zero he
 have hx:=(val_pos hp).trans_le (P.recN_bound _)
 have hy:=root_bound ((of_decide_eq_true hu).resolve_left he)
 have ht:(val a.g^2*val h/reciprocal (P.L₂*val a.g))^3≤val a.y^4:=
  (pow_le_pow_left₀ (div_nonneg (mul_nonneg (sq_nonneg _) (val_nn _)) hx.le)
   (P.argument_bound _ _ hp) _).trans hy
 apply le_trans (hb _ hg _ hh hx _ (val_nn a.y) ht)
 rw[mul_assoc]
 exact add_le_add (timesUp₂ _ _ _) (le_timesUp _ _)
theorem Step.sleeping_price(hz:Charged P z)(hb:P.Sleeping z)
  (hg:z.G≤val a.g)(hh:z.J-z.G/2≤val h)
  (hu:a.root P h=true):Price z (val 0) (val 0) (val (a.top P h)):=
 ⟨by simpa using hz.front,by simpa using hz.reverseHalf,top_bound hz hb hg hh hu⟩
end
/- IrisDualProjected -/
section
def Phase.projectN(P:Phase)(W:Window)(d c:ℕ):=
 P.payoutN W.r (P.directN W.r (timesUp 101000000 d) c)
variable{P:Phase}{W:Window}{z:Entry}{a:Step}{c d g:ℕ}{D:ℚ→ℚ}
theorem Phase.Projected.bound(hp:0<P.C)(hi:W.Inside z)(hz:z.Basic)
  (hc:0<c)(hh:z.H≤val c)(hq:P.Projected z D)
  (hd:Active z (val W.r)→0<D (val W.r)∧D (val W.r)≤val d):
  val (P.projectN W d c)*z.N≤z.Q:=by
 apply Phase.Paid.localBound hp (hq _ hh) hz hi
 intro ht
 obtain⟨hl,hr⟩:=hd ht
 exact P.directN_le W.r (mul_pos (val_pos (by decide)) hl)
  ((mul_le_mul_of_nonneg_left hr (val_nn _)).trans (le_timesUp _ _)) hc
theorem Phase.Projected.low(hp:0<P.C)(hi:W.Inside z)(hz:z.Basic)
  (hc:0<W.C)(hg:z.G≤val g)(hq:∀x≥z.G,P.Projected z (fun _=>lowDegree x)):
  val (P.projectN W (lowDegreeN g) W.C)*z.N≤z.Q:=
 (hq _ hg).bound hp hi hz hc hi.front (fun _=>⟨lowDegree_pos _,lowDegreeN_bound g⟩)
theorem Phase.Projected.high(hp:0<P.C)(hi:W.Inside z)(hz:z.Basic)
  (hc:0<W.H)(hh:z.H≤val W.H)
  (hg:z.G≤val g)(hx:0<val g)(hq:∀x≥z.G,P.Projected z (fun _=>jetDegree x)):
  val (P.projectN W (jetDegreeN g) W.H)*z.N≤z.Q:=
 (hq _ hg).bound hp hi hz hc hh (fun _=>⟨jetDegree_pos hx,jetDegreeN_bound g⟩)
theorem Phase.LargePaid.bound(hp:0<P.C)(hi:W.Inside z)(hz:z.Basic)
  (hc:0<W.H)(hh:z.H≤val W.H)(hg:z.G≤val a.g)(hx:0<val a.g)
  (hv:a.large=true)(hq:P.LargePaid z):
  val (P.projectN W (invDegreeN a.g W.r a.v) W.H)*z.N≤z.Q:=by
 apply(hq _ hg _ (val_nn _) (Step.large_bound hv)).bound hp hi hz hc hh
 intro ht
 have hr:0<W.r:=Nat.pos_of_ne_zero fun h=>
  ht.2.1.ne' (by rw[h,val_zero])
 exact⟨lt_of_lt_of_le (jetDegree_pos hx) (le_max_left _ _),invDegreeN_bound _ _ hr⟩
theorem floor_half{l b:ℕ}{x u:ℚ}(hl:val l≤x)
  (hv:x/2≤u)(hb:u≤val b):
  l≤2*b∧u-x/2≤val (b-l/2):=by
 constructor
 · apply val_le.mp
   rw[val_scale]
   norm_num
   linarith only[hl,hv,hb]
 · rw[val_ramp]
   apply le_max_of_le_right
   linarith only[hl,hb,val_half l]
end
section
open Certificate
/- IrisDualLow -/
section
def Score.low(s:Score)(P:Phase)(W:Window)(l g:ℕ):Bool:=
 let u:=P.lowRateN g
 let q:=P.projectN W (lowDegreeN g) W.C
 s.direct P .base l u W.C 364898893 0 q &&
  (if l≤W.g then s.direct P .weak l u (min W.C W.h) (265*unit) 0 q else true) &&
  (if l≤2*W.H then s.direct P .front l u W.H (265*unit) 0 q else true)
variable{P:Phase}{W:Window}{z:Entry}{p:Parameters}{w:Weights}
variable{l g n ρ:ℕ}
theorem Score.low_sound(hp:0<P.C)(hi:W.Inside z)(hz:Charged P z)
  (hc:0<W.C)(hl:val l≤z.G)(hg:z.G≤val g)(hcase:LowCase z.family n ρ)
  (hb:∀x≥z.G,Price z (P.lowRate x) (val ρ) (val n))
  (hq:∀x≥z.G,P.Projected z (fun _=>lowDegree x))
  (hs:(w.atTime p W.t).low P W l g=true):
  z.N≤w.charge p z:=by
 have hq':=Phase.Projected.low hp hi hz.toBasic hc hg hq
 have hb':=(hb _ hg).round hz.samples (P.lowRateN_bound _) le_rfl
 unfold low at hs
 dsimp only at hs
 obtain⟨h₀₁,h₂⟩:=Bool.and_eq_true_iff.mp hs
 obtain⟨h₀,h₁⟩:=Bool.and_eq_true_iff.mp h₀₁
 have side:=fun h:l≤2*W.H=>by
  rw[ite_eq_left h] at h₂
  exact h₂
 generalize hf:z.family=f at hcase
 cases hcase with
 | medium=>
  have hG:z.G≤val W.g:=by simpa[Entry.g,hf,Family.useG] using hi.g
  have hH:z.H≤val W.h:=by simpa[Entry.h,hf,Family.useH] using hi.h
  rw[ite_eq_left (val_le.mp (hl.trans hG))] at h₁
  exact direct_sound hb' hz hf (by rw[val_min];exact le_min hi.front hH) hl hq' hi.right h₁
 | front=>
  have hH:z.H≤val W.H:=by simpa[Entry.sH,hf,Family.strongH] using hi.H
  exact direct_sound hb' hz hf hH hl hq' hi.right (side (floor_half hl hz.front hH).1)
 | cheap=>exact direct_sound hb' hz hf hi.front hl hq' hi.right h₀
end
/- IrisDualHigh -/
section
def Score.high(s:Score)(P:Phase)(W:Window)(l:ℕ)(a:Step):Bool:=
 if l≤W.G∧l≤2*W.H then
  let h:=W.H-l/2
  let q:=P.projectN W (invDegreeN a.g W.r a.v) W.H
  a.large && a.root P h &&
   s.direct P .full l (P.properRateN a.g) W.H (265*unit) 0
    (P.projectN W (jetDegreeN a.g) W.H) &&
   s.direct P .full l («over» unit (graphCostN a.g h)) W.H (265*unit) 0 q &&
   s.direct P .full l 0 W.H (a.top P h) 0 q
 else true
def Step.check(a:Step)(s:Score)(P:Phase)(W:Window)(l:ℕ):=
 s.low P W l a.g && s.high P W l a
variable{P:Phase}{W:Window}{z:Entry}{p:Parameters}{w:Weights}
variable{a:Step}{l:ℕ}
theorem Price.round_zero{x:ℚ}{u:ℕ}(h:Price z x 0 265)
  (hn:0≤z.N)(hu:val u≤x):Price z (val u) (val 0) (val (265*unit)):=by
 have hr:Price z x 0 (val (265*unit)):=by rw[val_whole];norm_num;exact h
 exact hr.round hn hu val_zero.le
theorem Step.sound(hp:0<P.C)(hi:W.Inside z)(hz:Charged P z)
  (hc:0<W.C)(hd:0<W.H)(hl:val l≤z.G)
  (hx:0<z.G)(hg:z.G≤val a.g)(hr:Linked P z)
  (hs:a.check (w.atTime p W.t) P W l=true):
  z.N≤w.charge p z:=by
 have hx':=hx.trans_le hg
 obtain⟨h₀,h₁⟩:=Bool.and_eq_true_iff.mp hs
 have high:=fun hf:z.family= .full=>by
  have hG:z.G≤val W.G:=by simpa[Entry.sG,hf,Family.strongG] using hi.G
  have hH:z.H≤val W.H:=by simpa[Entry.sH,hf,Family.strongH] using hi.H
  have hJ:z.J≤val W.H:=by simpa[Entry.sJ,hf,Family.strongJ] using hi.J
  obtain⟨hlt,hh⟩:=floor_half hl hz.front hH
  have hj:=(floor_half hl hz.reverseHalf hJ).2
  have hlg:=val_le.mp (hl.trans hG)
  rw[Score.high,ite_eq_left (And.intro hlg hlt)] at h₁
  simp only[Bool.and_eq_true] at h₁
  exact And.intro hH (And.intro hh (And.intro hj h₁))
 cases hr with
 | low hf hb hq=>exact Score.low_sound hp hi hz hc hl hg hf hb hq h₀
 | proper hf hb hq=>
  obtain⟨hH,_,_,⟨⟨⟨_,hs⟩,_⟩,_⟩⟩:=high hf
  have hq':=Phase.Projected.high hp hi hz.toBasic hd hH hg hx' hq
  have hb':=(hb _ hg).round_zero hz.samples (P.properRateN_bound _)
  exact Score.direct_sound hb' hz hf hH hl hq' hi.right hs
 | graph hf hb hq=>
  obtain⟨hH,hh,_,⟨⟨⟨⟨hv,_⟩,_⟩,hs⟩,_⟩⟩:=high hf
  have hq':=Phase.LargePaid.bound hp hi hz.toBasic hd hH hg hx' hv hq
  have hb':=(hb _ hg _ hh).round_zero hz.samples (graphRateN_bound _ hx')
  exact Score.direct_sound hb' hz hf hH hl hq' hi.right hs
 | dormant hf hb hq=>
  obtain⟨hH,_,hj,⟨⟨⟨⟨hv,hu⟩,_⟩,_⟩,hs⟩⟩:=high hf
  have hq':=Phase.LargePaid.bound hp hi hz.toBasic hd hH hg hx' hv hq
  have hb':=Step.sleeping_price hz hb hg hj hu
  exact Score.direct_sound hb' hz hf hH hl hq' hi.right hs
end
end
section
open Certificate Finset
/- IrisDualPlan -/
section
structure Strip where
 size:ℕ
 step:ℕ→ Step
def Strip.left(S:Strip)(i:ℕ):=if i=0 then 15000000 else (S.step (i-1)).g
def Strip.check(S:Strip)(s:Score)(P:Phase)(W:Window):Bool:=
 decide (0<S.size∧2*W.C≤(S.step (S.size-1)).g) &&
  allN S.size fun i=>(S.step i).check s P W (S.left i)
structure Plan where
 atlas:Atlas
 row:ℕ→ℕ
 strip:ℕ→ Strip
 w:Weights
def Plan.check(A:Plan)(k:ℕ)(P:Phase)(p:Parameters)(D:Catalog):Bool:=
 decide (0<P.C) && A.w.free P &&
  allN A.atlas.size fun i=>
   let W:=A.atlas.window i
   let s:=A.w.atTime p W.t
   decide (0<W.C∧0<W.H) && s.small P W && D.axes k s P W && (A.strip i).check s P W
def Plan.fits(A:Plan)(b:Bin)(n:ℕ):Bool:=
 A.atlas.covers b.table A.row && A.w.check b n
structure Bound(P:Phase) (p:Parameters) (D:Catalog) (b:Bin) (n:ℕ):Prop where
 result:∀{ι:Type*} {I:Finset ι} {r:ι→Entry},
  b.table.Valid→Upper I r b.table→Totals p b r I →
  (∀i∈I,(r i).Basic)→(∀i∈I,Local P D (r i)) →
  (∑i∈I,(r i).N)≤val n
variable{P:Phase}{W:Window}{z:Entry}{p:Parameters}{w:Weights}
variable{S:Strip}{A:Plan}{D:Catalog}{b:Bin}{n:ℕ}
theorem Strip.cover(hs:0<S.size)(hl:val 15000000≤z.G)
  (hu:z.G≤val (S.step (S.size-1)).g):
  ∃i<S.size,val (S.left i)≤z.G∧z.G≤val (S.step i).g:=by
 by_contra! h
 have hh:∀i<S.size,val (S.step i).g<z.G:=by
  intro i
  induction i with
  | zero=>exact fun hi=>h _ hi hl
  | succ i ih=>
   intro hi
   exact h _ hi (by simpa[left] using (ih (Nat.lt_of_succ_lt hi)).le)
 exact(hh (S.size-1) (Nat.sub_lt hs (by decide))).not_ge hu
theorem Strip.sound(hp:0<P.C)(hi:W.Inside z)(hz:Charged P z)
  (hc:0<W.C)(hd:0<W.H)(hl:val 15000000≤z.G)(hr:Linked P z)
  (hs:S.check (w.atTime p W.t) P W=true):
  z.N≤w.charge p z:=by
 obtain⟨hu,hv⟩:=Bool.and_eq_true_iff.mp hs
 obtain⟨h₀,h₁⟩:=of_decide_eq_true hu
 have hh:z.G≤val (2*W.C):=by
  rw[val_scale]
  norm_num
  linarith only[hz.front,hi.front]
 obtain⟨i,hh',hl',hg⟩:=cover h₀ hl (hh.trans (val_le.mpr h₁))
 exact Step.sound hp hi hz hc hd hl' ((val_pos (by decide)).trans_le hl) hg hr
  (allN_eq.mp hv i hh')
theorem Plan.local_bound{k:ℕ}(hd:D.valid=true)(ha:A.check k P p D=true)
  {i:ℕ}(hi:i<A.atlas.size)(hw:(A.atlas.window i).Inside z)
  (hz:z.Basic)(hc:Local P D z)(hk:z.Q≤rat 200 k):
  z.N≤A.w.charge p z:=by
 obtain⟨h₀,h₁⟩:=Bool.and_eq_true_iff.mp ha
 obtain⟨hP,hF⟩:=Bool.and_eq_true_iff.mp h₀
 have hp:=of_decide_eq_true hP
 have hm:=allN_eq.mp h₁ i hi
 simp only[Bool.and_eq_true,decide_eq_true_eq] at hm
 obtain⟨⟨⟨⟨hh,hj⟩,hs⟩,hx⟩,hl⟩:=hm
 cases hc with
 | free ht hf hq=>exact Weights.free_sound hp hF ht hz hf hq
 | small hc hq=>exact Score.small_sound hp hw hz hc hq hs
 | axis hc ha=>exact Catalog.sound hp hd hw hc ha hk hx
 | linked hc hg ha=>exact Strip.sound hp hw hc hh hj hg ha hl
theorem Plan.sound{k:ℕ}(hd:D.valid=true)(ha:A.check k P p D=true)
  (hc:A.fits b n=true)(hk:b.upper≤k):Bound P p D b n:=by
 obtain⟨hc',hn⟩:=Bool.and_eq_true_iff.mp hc
 refine⟨?_⟩
 intro ι I r hv hu ht hz hl
 apply ht.bound (Weights.check.sound hn)
 intro z h
 obtain⟨i,hi,hw⟩:=Atlas.exists_window hc' hv hu hz h
 refine local_bound hd ha hi hw (hz z h) (hl z h) ?_
 have hq:=Finset.single_le_sum (f:=fun j=>(r j).Q)
  (fun j hj=>(hz j hj).charge) h
 exact hq.trans (ht.Q.trans ((rat_le (by decide:0<200)).mpr hk))
end
/- IrisDualSource -/
section
structure Sources(κ:Type*) {ι:Type*} (p:Parameters) (P:Phase) (D:Catalog)
  (I:Finset ι)(r:ι→Entry)(L:Layers (val p.mass))(Q:ℚ):Prop where
 basic:∀i∈I,(r i).Basic
 localBound:∀i∈I,Local P D (r i)
 total:(∑i∈I,(r i).Q)≤Q
 pressure:Pressure L (val 250000) (val p.gap) (val 205000) Q
 sG:Motion.Source κ p.G L I (fun i=>(r i).sG) (fun i=>(r i).t) (fun i=>(r i).N)
 sH:Motion.Source κ p.H L I (fun i=>(r i).sH) (fun i=>(r i).t) (fun i=>(r i).N)
 sJ:Motion.Source κ p.H L I (fun i=>(r i).sJ) (fun i=>(r i).t) (fun i=>(r i).N)
 g:Motion.Source κ p.g L I (fun i=>(r i).g) (fun i=>(r i).t) (fun i=>(r i).N)
 h:Motion.Source κ p.h L I (fun i=>(r i).h) (fun i=>(r i).t) (fun i=>(r i).N)
 H:CoarseSource L (val 250000) (val p.gap) (p.G.E*p.G.V) I
  (fun i=>(r i).H) (fun i=>(r i).t)
 J:CoarseSource L (val 250000) (val p.gap) (p.G.E*p.G.V) I
  (fun i=>(r i).J) (fun i=>(r i).t)
universe u v
variable{κ:Type v}{ι:Type u}{p:Parameters}{P:Phase}{D:Catalog}{I:Finset ι}
variable{r:ι→Entry}{L:Layers (val p.mass)}{Q:ℚ}{b:Bin}{n:ℕ}
theorem Sources.mass(h:Sources κ p P D I r L Q){f:ι→ℚ}(hf:∀i∈I,0≤f i):
  Mass I f (fun i=>(r i).t) (val 250000) (val 5310000):=
 ⟨hf,fun i hi=>(h.basic i hi).time,fun i hi=>(h.basic i hi).endTime⟩
theorem Sources.sum_bound(h:Sources κ p P D I r L Q)
  (hs:b.Selected L Q)(hv:Bin.Valid.{u,v,u,v,u,v,u,v,u} b p)(hd:Bound.{u} P p D b n):
  (∑i∈I,(r i).N)≤val n:=by
 have g:=hv.weakG hs.2 h.g (h.mass h.g.nonneg)
 have h':=hv.weakH hs.2 h.h (h.mass h.h.nonneg)
 have H:=hv.coarse hs.2 h.H (h.mass h.H.nonneg)
 have J:=hv.coarse hs.2 h.J (h.mass h.J.nonneg)
 apply hd.result hv.grid _ _ h.basic h.localBound
 · exact⟨hv.strongG hs.2 h.sG,hv.strongH hs.2 h.sH,hv.strongH hs.2 h.sJ,
    g.pref,h'.pref,H.pref,J.pref⟩
 · exact⟨h.total.trans hs.1,⟨g.moment₀,g.moment₁⟩,⟨h'.moment₀,h'.moment₁⟩,
    ⟨H.moment₀,H.moment₁⟩,⟨J.moment₀,J.moment₁⟩⟩
end
end
end Iris71.Dual
/- IrisConfig -/
namespace Iris71.Certificate.Data
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
def nc18:Motion:=
 ⟨3,(15803/1000),(92151602049024/682029720077824),(88024/21672),(355535099409357/166511162128375),11,
  (1266700866061/1000000000000000),(300/10000),Or.inl rfl,
  by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def nd8r:Rates:=⟨1000000000000000000000,4061646363971945367294,2135202798808468712164,2279444020102021958949,2228967857251052743192,1067553874214686212255,194109345346224428379,411026859625231792781⟩
theorem nED3:nd8r.Valid nc18:=by
 constructor<;>norm_num[nd8r,nc18,rat]
def nc19:Motion:=
 ⟨4,(15803/1000),(92151602049024/682029720077824),(88024/28896),(474046799212476/166511162128375),11,
  (1266700866061/1000000000000000),(303/10000),Or.inr rfl,
  by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def nd8s:Rates:=⟨1000000000000000000000,3046234772978959025470,2135202798808468712164,2279444020102021958949,1253794419703717168046,1067553874214686212255,258812460461632571172,964639494536664273485⟩
theorem nED4:nd8s.Valid nc19:=by
 constructor<;>norm_num[nd8s,nc19,rat]
def nc2a:Motion:=
 ⟨3,(15803/1000),(92151602049024/682029720077824),(95307986/24914673),(355535099409357/166511162128375),11,
  (1266700866061/1000000000000000),(300/10000),Or.inl rfl,
  by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def nd8t:Rates:=⟨1000000000000000000000,3825375753476676173915,2135202798808468712164,2279444020102021958949,1977187206247680438441,1067553874214686212255,194109345346224428379,411026859625231792781⟩
theorem nED5:nd8t.Valid nc2a:=by
 constructor<;>norm_num[nd8t,nc2a,rat]
def nc2b:Motion:=
 ⟨4,(15803/1000),(92151602049024/682029720077824),(23087077759/7830325800),(474046799212476/166511162128375),11,
  (1266700866061/1000000000000000),(303/10000),Or.inr rfl,
  by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def nd8u:Rates:=⟨1000000000000000000000,2948418539494231517161,2135202798808468712164,2279444020102021958949,1174567166823450313580,1067553874214686212255,258812460461632571172,964639494536664273485⟩
theorem nED6:nd8u.Valid nc2b:=by
 constructor<;>norm_num[nd8u,nc2b,rat]
def nc14:Motion:=
 ⟨3,(404/27),(92151602049024/682029720077824),(88024/21672),(2693087907104/1332089297027),11,
  (1541308001784/1000000000000000),(300/10000),Or.inl rfl,
  by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def nd8n:Rates:=⟨1000000000000000000000,4061646363971945367294,2021702233562360076296,2166492579202104697145,2228967857251052743192,1071618037135278514589,183791112142032734209,918769384299768172090⟩
theorem nEC7:nd8n.Valid nc14:=by
 constructor<;>norm_num[nd8n,nc14,rat]
def nc15:Motion:=
 ⟨4,(404/27),(92151602049024/682029720077824),(88024/28896),(10772351628416/3996267891081),11,
  (1541308001784/1000000000000000),(303/10000),Or.inr rfl,
  by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def nd8o:Rates:=⟨1000000000000000000000,3046234772978959025470,2021702233562360076296,2166492579202104697145,1253794419703717168046,1071618037135278514589,245054816189376978945,1222794468964840214463⟩
theorem nEC8:nd8o.Valid nc15:=by
 constructor<;>norm_num[nd8o,nc15,rat]
def nc16:Motion:=
 ⟨3,(404/27),(92151602049024/682029720077824),(95307986/24914673),(2693087907104/1332089297027),11,
  (1541308001784/1000000000000000),(300/10000),Or.inl rfl,
  by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def nd8p:Rates:=⟨1000000000000000000000,3825375753476676173915,2021702233562360076296,2166492579202104697145,1977187206247680438441,1071618037135278514589,183791112142032734209,918769384299768172090⟩
theorem nEC9:nd8p.Valid nc16:=by
 constructor<;>norm_num[nd8p,nc16,rat]
def nc17:Motion:=
 ⟨4,(404/27),(92151602049024/682029720077824),(23087077759/7830325800),(10772351628416/3996267891081),11,
  (1541308001784/1000000000000000),(303/10000),Or.inr rfl,
  by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def nd8q:Rates:=⟨1000000000000000000000,2948418539494231517161,2021702233562360076296,2166492579202104697145,1174567166823450313580,1071618037135278514589,245054816189376978945,1222794468964840214463⟩
theorem nED0:nd8q.Valid nc17:=by
 constructor<;>norm_num[nd8q,nc17,rat]
end Iris71.Certificate.Data
end

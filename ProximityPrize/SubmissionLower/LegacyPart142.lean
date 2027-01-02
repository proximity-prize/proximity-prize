-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart141
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
section Merged_Fast057
set_option autoImplicit true
section
set_option maxSynthPendingDepth 8
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace lNR
noncomputable section
open K1 a6C lER Polynomial
open scoped BigOperators Classical
def c1:Prop:=
 ∀(q:hEX) (P:Jet) (k:ℕ),Parent q→k<p →
  (∀a b:ℕ,a+b<k→lF7 1 b (lF7 0 a P)∈q.asIdeal) →
  dZZ q P k
end
end lNR
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
namespace lY6
noncomputable section
open a6C lER Polynomial
open scoped BigOperators RatFunc
section FunctionField
variable(k:Type){F:Type} [Field k][Field F][Algebra k F]
def lZe(t:F):Prop:=
 Transcendental k t ∧
  FiniteDimensional (IntermediateField.adjoin k ({t}:Set F)) F ∧
  Algebra.IsSeparable (IntermediateField.adjoin k ({t}:Set F)) F
def lSL(x:F):ℕ:=by
 classical
 exact if IsAlgebraic k x then 0 else
  Module.finrank (IntermediateField.adjoin k ({x}:Set F)) F
@[instance_reducible]
def l0D:Algebra (RatFunc k) (RatFunc F):=
 (RatFunc.mapRingHom (Polynomial.mapRingHom (algebraMap k F))
  (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
   (Polynomial.map_injective _ (algebraMap k F).injective))).toAlgebra
def l0l(y v:F):ℕ:=
 letI:=l0D k (F:=F)
 lSL (RatFunc k)
  (algebraMap F (RatFunc F) y+RatFunc.X*algebraMap F (RatFunc F) v)
end FunctionField
section AffineCurve
def toFunction{A:Type} [CommRing A][IsDomain A](a:A):FractionRing A:=
 algebraMap A (FractionRing A) a
variable(k A:Type)[Field k][CommRing A][IsDomain A][Algebra k A]
end AffineCurve
end
end lY6
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace lZa
noncomputable section
open scoped TensorProduct
variable{k E σ:Type} [Field k][Field E][Algebra k E]
def l07(I:Ideal (MvPolynomial σ k)):
  E ⊗[k] (MvPolynomial σ k ⧸ I) ≃ₐ[E]
   (MvPolynomial σ E ⧸ I.map (MvPolynomial.map (algebraMap k E))):=by
 let e:E ⊗[k] MvPolynomial σ k ≃ₐ[E] MvPolynomial σ E:=
  MvPolynomial.algebraTensorAlgEquiv k E
 let i:MvPolynomial σ k →+* E ⊗[k] MvPolynomial σ k:=
  (Algebra.TensorProduct.includeRight (A:=E) (R:=k)).toRingHom
 have hmap:e.toAlgHom.toRingHom.comp i=MvPolynomial.map (algebraMap k E):=by
  apply RingHom.ext
  intro p
  change e (1 ⊗ₜ[k] p)=MvPolynomial.map (algebraMap k E) p
  simpa only[e,one_smul] using MvPolynomial.algebraTensorAlgEquiv_tmul k E 1 p
 exact(Algebra.TensorProduct.tensorQuotientEquiv E (MvPolynomial σ k) E I).trans
  (Ideal.quotientEquivAlg (I.map i) _ e (by
   change _=(I.map i).map e.toAlgHom.toRingHom
   rw[Ideal.map_map,hmap]))
end
end lZa
end
section
namespace lY2
noncomputable section
open dHs lQp
open lY6 (lSL toFunction l0l)
abbrev coord{k:Type} [Field k] (H:Ideal (MvPolynomial (Fin 4) k))
  (i:Fin 4):CoordinateRing H:=
 Ideal.Quotient.mk H (MvPolynomial.X i)
abbrev lWk{k:Type} [Field k] (H:Ideal (MvPolynomial (Fin 4) k))
  (i:Fin 2):CoordinateRing H:=
 coord H (Fin.castLE (by decide:2≤4) i)
abbrev lZE{k:Type} [Field k] (H:Ideal (MvPolynomial (Fin 4) k))
  (G:Polynomial (MvPolynomial (Fin 2) k)):CoordinateRing H:=
 Ideal.Quotient.mk H (lRs G)
structure lZd(k A:Type) [Field k] [CommRing A] [IsDomain A] [Algebra k A]
  (x y:A) where
 l0N:ℕ
 weight:Fin l0N→ℕ
 order:Fin l0N→ A→ℕ
 scalar:∀p c,order p (algebraMap k A c)=0
 add:∀p f g,order p (f+g)≤ max (order p f) (order p g)
 mul:∀p f g,order p (f*g)≤order p f+order p g
 degree_eq:∀f,(∑p,weight p*order p f)=lSL k (toFunction f)
 l0H:(∑p,weight p*max (order p x) (order p y)) =
  l0l k (toFunction x) (toFunction y)
end
end lY2
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 600000
namespace lY2
noncomputable section
open Algebra Polynomial
open lY6 (lSL toFunction)
open scoped BigOperators Polynomial nonZeroDivisors IntermediateField.algebraAdjoinAdjoin
theorem l05{k A:Type} [Field k][CommRing A][IsDomain A]
  [Algebra k A][Algebra.FiniteType k A](hdim:ringKrullDim A=1){f:A}
  (hf:f≠0):Module.Finite k (A ⧸ Ideal.span {f}):=by
 let I:Ideal A:=Ideal.span {f}
 let:Algebra.FiniteType k (A ⧸ I):=Algebra.FiniteType.quotient k I
 apply(Module.finite_iff_krullDimLE_zero k (A ⧸ I)).mpr
 apply Ideal.krullDimLE_zero_quotient_iff_forall_minimalPrimes_isMaximal.mpr
 intro P hP
 let:P.IsPrime:=hP.isPrime
 have hfP:f∈P:=hP.le (Ideal.mem_span_singleton_self f)
 have hne:P≠ ⊥ := fun h=>hf (by simpa[h] using hfP)
 have hlow:1≤P.height:=
  Order.one_le_iff_ne_zero.mpr (Ideal.height_eq_zero_iff_eq_bot.not.mpr hne)
 have hu:(P.height:WithBot ℕ∞)≤1:=
  hdim ▸ Ideal.height_le_ringKrullDim_of_isPrime (I:=P)
 let:FiniteRingKrullDim A:=
  finiteRingKrullDim_iff_ne_bot_and_top.mpr (by rw[hdim];exact⟨by decide,by decide⟩)
 apply Ideal.isMaximal_of_height_eq_ringKrullDim
 rw[hdim]
 exact le_antisymm hu (WithBot.coe_le_coe.mpr hlow)
private theorem lXD{k A:Type} [Field k][CommRing A][IsDomain A][Algebra k A]
  [Algebra.FiniteType k A](hdim:ringKrullDim A=1):Algebra.trdeg k A≤1:=by
 obtain⟨d,f,hf,hfint⟩:=exists_finite_inj_algHom_of_fg k A
 let B:=MvPolynomial (Fin d) k
 let:Algebra B A:=f.toRingHom.toAlgebra
 let:IsScalarTower k B A:=IsScalarTower.of_algHom f
 let:Module.Finite B A:=hfint
 let:Algebra.IsIntegral B A:=Algebra.IsIntegral.of_finite B A
 let:FaithfulSMul B A:=(faithfulSMul_iff_algebraMap_injective B A).mpr hf
 have hdB:ringKrullDim B=(d:WithBot ℕ∞):=by
  simp[B,MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,ringKrullDim_eq_zero_of_field]
 obtain⟨l,hlen⟩:=Order.le_krullDim_iff.mp hdB.ge
 have:=l.head.isPrime
 have hle:(⊥ : Ideal A).under B≤l.head.asIdeal:=by
  change Ideal.comap (algebraMap B A) ⊥ ≤ l.head.asIdeal
  have hinj:=FaithfulSMul.algebraMap_injective B A
  rw[←RingHom.ker_eq_comap_bot,(RingHom.injective_iff_ker_eq_bot _).mp hinj]
  exact bot_le
 obtain⟨P,_,hP,hPhead⟩:=
  Ideal.exists_ideal_over_prime_of_isIntegral l.head.asIdeal (⊥ : Ideal A) hle
 let:P.IsPrime:=hP
 let:P.LiesOver l.head.asIdeal:=⟨hPhead.symm⟩
 obtain⟨L,hL,_,_⟩:=Ideal.exists_ltSeries_of_hasGoingUp l P
 have hle:(d:WithBot ℕ∞)≤ringKrullDim A:=
  Order.le_krullDim_iff.mpr ⟨L,hL.trans hlen⟩
 rw[hdim] at hle
 have hd:d≤1:=by exact_mod_cast hle
 have ht:=trdeg_add_eq k B (A:=A)
 rw[trdeg_eq_zero (R:=B) (A:=A),add_zero] at ht
 rw[←ht]
 change Algebra.trdeg k (MvPolynomial (Fin d) k)≤1
 rw[MvPolynomial.trdeg_of_isDomain]
 simpa using (Nat.cast_le.mpr hd:(d:Cardinal.{0})≤(1:ℕ))
theorem lZQ{k A:Type} [Field k][CommRing A][IsDomain A][Algebra k A]
  [Algebra.FiniteType k A](hdim:ringKrullDim A=1){z:FractionRing A}
  (hz:Transcendental k z):
  Module.Finite (IntermediateField.adjoin k ({z}:Set (FractionRing A))) (FractionRing A):=by
 let F:=FractionRing A
 let R:=Algebra.adjoin k ({z}:Set F)
 let B:=IntermediateField.adjoin k ({z}:Set F)
 have:Algebra.IsAlgebraic A F:=IsLocalization.isAlgebraic _ A⁰
 have ht:=trdeg_add_eq k A (A:=F)
 rw[trdeg_eq_zero (R:=A) (A:=F),add_zero] at ht
 have htr:Algebra.trdeg k F≤1:=ht.symm ▸ lXD hdim
 let x:Fin 1→F:=fun _=>z
 have hi:AlgebraicIndependent k x:=algebraicIndependent_unique_type_iff.mpr hz
 have hx:=hi.isTranscendenceBasis_of_trdeg_le_of_finite (by simpa using htr)
 have hrange:Set.range x={z}:=by simp[x]
 have hR:=hx.isAlgebraic
 rw[hrange] at hR
 let:Algebra.IsAlgebraic R F:=hR
 have:Algebra.IsAlgebraic B F:=
  Algebra.IsAlgebraic.extendScalars (IsFractionRing.injective R B)
 have:Algebra.EssFiniteType A F:=Algebra.EssFiniteType.of_isLocalization F A⁰
 have:Algebra.EssFiniteType k F:=Algebra.EssFiniteType.comp k A F
 have:Algebra.EssFiniteType B F:=Algebra.EssFiniteType.of_comp k B F
 exact Algebra.finite_of_essFiniteType_of_isAlgebraic
private theorem polynomial_relation{k A:Type} [Field k][CommRing A][IsDomain A][Algebra k A]
  {ι:Type} [Fintype ι]{f:A}(hf:f≠0)(b:ι→ A)
  (hb:LinearIndependent k (fun i=>Ideal.Quotient.mk (Ideal.span {f}) (b i)))
  (P:ι→(Polynomial k))(hP:(∑i,aeval f (P i)*b i)=0):∀i,P i=0:=by
 classical
 by_contra hn
 push Not at hn
 obtain⟨i,hi⟩:=hn
 have hex:∃n, ∃j,(P j).coeff n≠0:=
  ⟨(P i).natTrailingDegree,i,coeff_natTrailingDegree_ne_zero.mpr hi⟩
 let n:=Nat.find hex
 have hdiv (j:ι):(Polynomial.X (R:=k))^n∣P j:=
  X_pow_dvd_iff.mpr fun d hd=>by
   by_contra hc
   exact(Nat.find_min hex hd) ⟨j,hc⟩
 choose Q hQ using hdiv
 have hscaled:f^n*(∑i,aeval f (Q i)*b i)=0:=by
  simpa only[hQ,aeval_mul,aeval_X_pow,mul_assoc,Finset.mul_sum] using hP
 have hrel:=(mul_eq_zero.mp hscaled).resolve_left (pow_ne_zero n hf)
 let q:=Ideal.Quotient.mkₐ k (Ideal.span {f})
 have hqf:q f=0:=Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self f)
 have hred:=congrArg q hrel
 simp only[map_sum,map_mul, ←aeval_algHom_apply q,hqf, ←coeff_zero_eq_aeval_zero',
  map_zero, ←Algebra.smul_def] at hred
 have hzero:=Fintype.linearIndependent_iff.mp hb _ hred
 obtain⟨j,hj⟩:=Nat.find_spec hex
 apply hj
 have heq:(P j).coeff n=(Q j).coeff 0:=by
  rw[hQ j]
  simpa using (coeff_X_pow_mul (Q j) n 0)
 exact heq.trans (hzero j)
private theorem l0n{k A:Type} [Field k][CommRing A][IsDomain A][Algebra k A]
  {ι:Type} [Fintype ι]{f:A}(hf:f≠0)(hz:Transcendental k (toFunction f))
  (b:ι→ A)(hb:LinearIndependent k (fun i=>Ideal.Quotient.mk (Ideal.span {f}) (b i))):
  LinearIndependent (IntermediateField.adjoin k ({toFunction f}:Set (FractionRing A)))
   (fun i=>toFunction (b i)):=by
 let F:=FractionRing A
 let z:=toFunction f
 let R:=Algebra.adjoin k ({z}:Set F)
 let B:=IntermediateField.adjoin k ({z}:Set F)
 apply LinearIndependent.localization (R:=R) B R⁰
 rw[Fintype.linearIndependent_iff]
 intro c hc i
 let e:=Polynomial.algEquivOfTranscendental k z hz
 let P (j:ι):=e.symm (c j)
 let incl:A →ₐ[k] F:=IsScalarTower.toAlgHom k A F
 have he (j:ι):incl (aeval f (P j))=(c j:F):=by
  rw[←aeval_algHom_apply incl]
  change aeval z (P j)=(c j:F)
  rw[←aeval_subalgebra_coe (P j) R ⟨z,Algebra.self_mem_adjoin_singleton k z⟩]
  change (e (P j):F)=(c j:F)
  rw[show e (P j)=c j from e.apply_symm_apply (c j)]
 have hp:(∑j,aeval f (P j)*b j)=0:=by
  apply IsFractionRing.injective A F
  change incl (∑j,aeval f (P j)*b j)=incl 0
  change (∑j,(c j:F)*incl (b j))=0 at hc
  simpa only[map_sum,map_mul,map_zero,he] using hc
 exact e.symm.injective (by simpa[P] using polynomial_relation hf b hb P hp i)
theorem l06{k A:Type} [Field k][CommRing A][IsDomain A][Algebra k A]
  [Algebra.FiniteType k A](hdim:ringKrullDim A=1){f:A}(hf:f≠0):
  Module.finrank k (A ⧸ Ideal.span {f})≤lSL k (toFunction f):=by
 classical
 by_cases h:IsAlgebraic k (toFunction f)
 · have hfalg:IsAlgebraic k f:=
    (isAlgebraic_algebraMap_iff (IsFractionRing.injective A (FractionRing A))).mp h
   have htop:(Ideal.span {f}:Ideal A)= ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_span_singleton_self f) (hfalg.isIntegral.isUnit hf)
   rw[htop,Module.finrank_zero_of_subsingleton]
   exact Nat.zero_le _
 · unfold lSL
   rw[ite_eq_right h]
   let:Module.Finite k (A ⧸ Ideal.span {f}):=l05 hdim hf
   let:Module.Finite (IntermediateField.adjoin k ({toFunction f}:Set (FractionRing A)))
     (FractionRing A):=lZQ hdim h
   let b:=Module.finBasis k (A ⧸ Ideal.span {f})
   choose lift hlift using fun i=>Ideal.Quotient.mk_surjective (b i)
   have hlin:LinearIndependent k (fun i=>Ideal.Quotient.mk (Ideal.span {f}) (lift i)):=
    (funext hlift).symm ▸ b.linearIndependent
   simpa only[Fintype.card_fin] using (l0n hf h lift hlin).fintype_card_le_finrank
end
end lY2
end
section
set_option autoImplicit false
section
set_option maxHeartbeats 400000
set_option maxSynthPendingDepth 8
namespace lY5
noncomputable section
open dHs lQs lQv Polynomial
open scoped Polynomial WithZero
private theorem eval₂_value_one{k K:Type} [Field k][Field K]
  (v:Valuation K ℤᵐ⁰)(ι:k →+* K)(hι:∀c,v (ι c)≤1)
  {r t:K}(ht:v t≤1)(hrt:v (r-t)<1)
  (p:(Polynomial k))(hp:v (p.eval₂ ι t)=1):
  v (p.eval₂ ι r)=1:=by
 let O:=v.valuationSubring
 have hr:v r≤1:=by
  have h:=v.map_add_le hrt.le ht
  rwa[sub_add_cancel] at h
 let a:O:=⟨r,hr⟩
 let b:O:=⟨t,ht⟩
 let j:k →+* O:=ι.codRestrict O.toSubring hι
 let ρ:=IsLocalRing.residue O
 have hab:ρ a=ρ b:=by
  apply sub_eq_zero.mp
  rw[←map_sub,IsLocalRing.residue_eq_zero_iff,v.mem_maximalIdeal_iff]
  exact hrt
 let z (x:O):=p.eval₂ j x
 have hz (x:O):(z x:K)=p.eval₂ ι (x:K):=
  Polynomial.hom_eval₂ p j O.subtype x
 have hres:ρ (z a)=ρ (z b):=by
  dsimp only[z]
  simp only[Polynomial.hom_eval₂,hab]
 have hb:ρ (z b)≠0:=by
  rw[ne_eq,IsLocalRing.residue_eq_zero_iff,v.mem_maximalIdeal_iff,hz,show(b:K)=t from rfl,hp]
  exact lt_irrefl 1
 rw[←show(a:K)=r from rfl, ←hz]
 refine le_antisymm (z a).2 (le_of_not_gt fun hlt=>hb ?_)
 rw[←hres,IsLocalRing.residue_eq_zero_iff,v.mem_maximalIdeal_iff]
 exact hlt
private theorem l0s{k A:Type} [Field k][CommRing A]
  [IsDomain A][Algebra k A][Algebra.FiniteType k A]
  (hdim:ringKrullDim A=1)(v:Valuation (FractionRing A) ℤᵐ⁰)
  (r y:FractionRing A)(hpoly:∀p:(Polynomial k),p≠0→v (aeval r p)=1):
  v y≤1:=by
 have hr:Transcendental k r:=by
  rintro ⟨p,hp,hzero⟩
  have h:=hpoly p hp
  rw[hzero,map_zero] at h
  exact zero_ne_one h
 let E:=IntermediateField.adjoin k {r}
 let:Module.Finite E (FractionRing A):=
  lY2.lZQ hdim hr
 let:v.IsTrivialOn E:=⟨by
  intro x hx
  have hx':(x:FractionRing A)≠0:=fun h=>hx (Subtype.ext h)
  obtain⟨p,q,hpq⟩:=
   (IntermediateField.mem_adjoin_simple_iff k (x:FractionRing A)).mp x.2
  have hp:p≠0:=fun h=>hx' (by simp[hpq,h])
  have hq:q≠0:=fun h=>hx' (by simp[hpq,h])
  change v (x:FractionRing A)=1
  rw[hpq,v.map_div,hpoly p hp,hpoly q hq,div_self one_ne_zero]⟩
 by_contra! h
 have hy:y≠0:=by
  intro hy
  simp[hy] at h
 exact(v.transcendental_of_ne_one E y hy h.ne')
  (Algebra.IsAlgebraic.isAlgebraic y)
private theorem l0r{L K:Type} [Field L][Field K]
  (e:L →+* K)(x y:L)(t:K)(hy:e y≠0):
  e (-x/y)-t= -(e x+t*e y)/e y:=by
 rw[map_div₀,map_neg,neg_add, ←sub_eq_add_neg,sub_div,mul_div_cancel_right₀ _ hy]
variable{k:Type} [Field k](D:Ideal (lP1 k))
private theorem lZ9:lSQ k≠0:=
 (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial k) (dJ1 k))).mpr
  Polynomial.X_ne_zero
private theorem lWv:
  lWu D=lSv D (some 0) +
   algebraMap (dJ1 k) (lPZ D) (lSQ k)*lSv D (some 1):=by
 have hC (c:dJ1 k):
   algebraMap (lQ4 D) (lPZ D)
    (Ideal.Quotient.mk (lXa D) (MvPolynomial.C c)) =
    algebraMap (dJ1 k) (lPZ D) c:=
  (IsScalarTower.algebraMap_apply (dJ1 k) (lQ4 D) (lPZ D) c).symm
 let f:lP1 (dJ1 k) →+* lPZ D:=
  (algebraMap (lQ4 D) (lPZ D)).comp (Ideal.Quotient.mk (lXa D))
 have hX (i:Option (Fin 2)):lSv D i=f (MvPolynomial.X i):=by
  change f (MvPolynomial.map (algebraMap k (dJ1 k)) (MvPolynomial.X i))=_
  rw[MvPolynomial.map_X]
 change f (MvPolynomial.X (some 0)+MvPolynomial.C (lSQ k)*MvPolynomial.X (some 1))=_
 rw[hX,hX,f.map_add,f.map_mul]
 exact congrArg (fun c=>f (MvPolynomial.X (some 0))+c*f (MvPolynomial.X (some 1))) (hC _)
variable[IsDomain (lQ4 D)]
private theorem l1m(hprime:D.IsPrime)
  (hdim:ringKrullDim (CoordinateRing D)=1)
  (w:Place (dJ1 k) (lPZ D))
  (hy:1<w.val (lSv D (some 1))):
  w.val (lSv D (some 1))≤w.val (lWu D):=by
 by_contra! hcancel
 let:IsDomain (CoordinateRing D):=(Ideal.Quotient.isDomain_iff_prime D).mpr hprime
 let F:=dJ1 k
 let K:=lPZ D
 let A:=CoordinateRing D
 let L:=FractionRing A
 let ι:k →+* K:=(algebraMap F K).comp (algebraMap k F)
 let t:K:=algebraMap F K (lSQ k)
 let g:A →+* K:=Ideal.Quotient.lift D (lSw D) fun f hf=>by
  change algebraMap (lQ4 D) K (Ideal.Quotient.mk (lXa D) (lXb k f))=0
  have hf':lXb k f∈lXa D:=Ideal.mem_map_of_mem (lXb k) hf
  rw[Ideal.Quotient.eq_zero_iff_mem.mpr hf',map_zero]
 have hg:Function.Injective g:=(injective_iff_map_eq_zero g).mpr fun a ha=>by
  obtain⟨f,rfl⟩:=Ideal.Quotient.mk_surjective a
  change lSw D f=0 at ha
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Classical.byContradiction fun hf=>
   lSx hf ha)
 let e:L →+* K:=IsFractionRing.lift hg
 have he (f:lP1 k):
   e (algebraMap A L (Ideal.Quotient.mk D f))=lSw D f:=
  IsFractionRing.lift_algebraMap hg _
 have heC:e.comp (algebraMap k L)=ι:=by
  apply RingHom.ext
  intro c
  change e (algebraMap k L c)=ι c
  rw[IsScalarTower.algebraMap_apply k A L]
  change e (algebraMap A L (Ideal.Quotient.mk D (MvPolynomial.C c)))=ι c
  rw[he]
  simp only[lSw,lXb,RingHom.comp_apply,MvPolynomial.map_C]
  exact(IsScalarTower.algebraMap_apply F (lQ4 D) K (algebraMap k F c)).symm
 let x:=algebraMap A L (Ideal.Quotient.mk D (MvPolynomial.X (some 0)))
 let y:=algebraMap A L (Ideal.Quotient.mk D (MvPolynomial.X (some 1)))
 let r:= -x/y
 have hx':e x=lSv D (some 0):=he _
 have hy':e y=lSv D (some 1):=he _
 have hvy:1<w.val (e y):=by simpa only[hy'] using hy
 have hy0:e y≠0:=by
  intro hz
  simp[hz] at hvy
 have hdiff:e r-t= -lWu D/e y:=by
  rw[lWv, ←hx', ←hy']
  exact l0r e x y t hy0
 have hclose:w.val (e r-t)<1:=by
  rw[hdiff,w.val.map_div,w.val.map_neg,div_lt_one₀ (w.val.pos_iff.mpr hy0)]
  simpa only[hy'] using hcancel
 have htv:w.val t≤1:=(w.trivial _ lZ9).le
 have hι (c:k):w.val (ι c)≤1:=by
  change w.val (algebraMap F K (algebraMap k F c))≤1
  by_cases hc:algebraMap k F c=0
  · simp[hc]
  · exact(w.trivial _ hc).le
 have hTpoly (p:(Polynomial k)) (hp:p≠0):w.val (p.eval₂ ι t)=1:=by
  let j:Polynomial k →+* K:=
   (algebraMap F K).comp (algebraMap (Polynomial k) F)
  have hj:j.comp Polynomial.C=ι:=by
   apply RingHom.ext
   intro c
   change algebraMap F K (algebraMap (Polynomial k) F (Polynomial.C c)) =
    algebraMap F K (algebraMap k F c)
   rw[IsScalarTower.algebraMap_apply k (Polynomial k) F]
   rfl
  have heval:=Polynomial.hom_eval₂ p Polynomial.C j Polynomial.X
  rw[Polynomial.eval₂_C_X,hj] at heval
  change j p=p.eval₂ ι t at heval
  rw[←heval]
  exact w.trivial _ (fun hz=>hp ((IsFractionRing.injective (Polynomial k) F)
   (hz.trans (map_zero _).symm)))
 have hpoly (p:(Polynomial k)) (hp:p≠0):(w.val.comap e) (aeval r p)=1:=by
  change w.val (e (p.eval₂ (algebraMap k L) r))=1
  rw[Polynomial.hom_eval₂,heC]
  exact eval₂_value_one w.val ι hι htv hclose p (hTpoly p hp)
 exact(not_le_of_gt hvy) (l0s hdim (w.val.comap e) r y hpoly)
private theorem l0P{F K:Type} [Field F][Field K][Algebra F K]
  (w:Place F K){a b:K}(h:w.val a≤w.val b):lVn w a≤lVn w b:=by
 by_cases ha:w.val a=0
 · simp[lVn,ha]
 have hb:w.val b≠0:=ne_of_gt ((zero_lt_iff.mpr ha).trans_le h)
 exact Int.toNat_le_toNat ((WithZero.log_le_log ha hb).mpr h)
theorem proof:lQv.c4:=by
 intro k _ D _ hprime hdim w
 let x:=lSv D (some 0)
 let y:=lSv D (some 1)
 let t:=algebraMap (dJ1 k) (lPZ D) (lSQ k)
 have hty:w.val (t*y)=w.val y:=by
  rw[map_mul,w.trivial _ lZ9,one_mul]
 change max (lVn w x) (lVn w y)≤lVn w (lWu D)
 rcases lt_trichotomy (w.val x) (w.val y) with hlt | heq | hgt
 · have hs:w.val (lWu D)=w.val y:=by
    rw[lWv,show w.val (x+t*y)=w.val (t*y) from
     w.val.map_add_eq_of_lt_right (hty ▸ hlt),hty]
   exact max_le (l0P w (hs ▸ hlt.le)) (l0P w hs.ge)
 · by_cases hy:1<w.val y
   · have hs:=l1m D hprime hdim w hy
     exact max_le (l0P w (heq.trans_le hs)) (l0P w hs)
   · have hzero:lVn w y=0:=by
      by_cases hy0:w.val y=0
      · simp[lVn,hy0]
      · rw[lVn,Int.toNat_eq_zero]
        exact(WithZero.log_le_iff_le_exp hy0).mpr (by simpa using le_of_not_gt hy)
     have hxzero:=(l0P w heq.le).trans (le_of_eq hzero)
     exact(max_le hxzero (le_of_eq hzero)).trans (Nat.zero_le _)
 · have hs:w.val (lWu D)=w.val x:=by
    rw[lWv]
    exact w.val.map_add_eq_of_lt_left (hty ▸ hgt)
   exact max_le (l0P w hs.ge) (l0P w (hs ▸ hgt.le))
end
end lY5
end
section
namespace lY7
noncomputable section
open lYi (lYf lVn)
open scoped BigOperators Polynomial WithZero nonZeroDivisors
variable{k F:Type} [Field k][Field F][Algebra k F]
abbrev lx5(p:lYf k F):=IsLocalRing.ResidueField p.value.valuationSubring
def l0J(p:lYf k F):k →+* p.value.valuationSubring:=
 (algebraMap k F).codRestrict p.value.valuationSubring.toSubring (fun a=>by
  change p.value (algebraMap k F a)≤1
  obtain rfl | ha:=eq_or_ne a 0
  · simp
  · rw[p.lYD _ ha])
instance l0K (p:lYf k F):Algebra k (lx5 p):=
 ((IsLocalRing.residue _).comp (l0J p)).toAlgebra
def l0L(p:lYf k F):ℕ:=
 Module.finrank k (lx5 p)
@[instance_reducible]
def lZk(u:F):Algebra (Polynomial k) F:=
 (Polynomial.aeval u).toRingHom.toAlgebra
abbrev l0j(x:F):=
 letI:=lZk (k:=k) x⁻¹
 integralClosure (Polynomial k) F
def l1M(x:F):ℕ:=
 ∑ᶠ p:lYf k F,l0L p*lVn p.value x
theorem l0F(P:(Polynomial k)):
  letI:=lY6.l0D k (F:=F)
  algebraMap (RatFunc k) (RatFunc F) (algebraMap (Polynomial k) (RatFunc k) P) =
   algebraMap (Polynomial F) (RatFunc F) (P.map (algebraMap k F)):=by
 let f:=Polynomial.mapRingHom (algebraMap k F)
 let hf:(Polynomial k)⁰≤(Polynomial F)⁰.comap f:=
  nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
   (Polynomial.map_injective _ (algebraMap k F).injective)
 change RatFunc.map f hf (algebraMap (Polynomial k) _ P)=algebraMap (Polynomial F) _ (f P)
 simpa only[map_one,div_one] using RatFunc.map_apply_div f hf P 1
def lYU[Algebra (RatFunc k) (RatFunc F)]
  (p:lYf k F)(q:lYf (RatFunc k) (RatFunc F)):Prop:=
 ∀P:(Polynomial F),q.value (algebraMap (Polynomial F) (RatFunc F) P) =
  P.support.sup (fun i=>p.value (P.coeff i))
end
end lY7
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
namespace lY8
noncomputable section
open Polynomial IntermediateField
open scoped nonZeroDivisors
variable{k F:Type} [Field k][Field F][Algebra k F]
abbrev origin(k:Type) [Field k]:Ideal (Polynomial k):=Ideal.span {Polynomial.X}
instance l0A:(origin k).IsMaximal:=
 PrincipalIdealRing.isMaximal_of_irreducible irreducible_X
def l0z:((Polynomial k) ⧸ origin k) ≃ₐ[k] k:=by
 rw[show origin k=Ideal.span {Polynomial.X-C (0:k)} by simp]
 exact quotientSpanXSubCAlgEquiv 0
abbrev lZl(u:F):=IntermediateField.adjoin k ({u}:Set F)
theorem lZo(x:F):lZl (k:=k) x⁻¹=lZl (k:=k) x:=by
 apply le_antisymm<;>apply IntermediateField.adjoin_le_iff.mpr
 · exact Set.singleton_subset_iff.mpr (IntermediateField.inv_mem _ (mem_adjoin_simple_self k x))
 · apply Set.singleton_subset_iff.mpr
   change x∈lZl (k:=k) x⁻¹
   simpa only[inv_inv] using
    (lZl (k:=k) x⁻¹).inv_mem (mem_adjoin_simple_self k x⁻¹)
section Chart
variable[Algebra (Polynomial k) F][IsScalarTower k (Polynomial k) F]
def coordinate(k:Type)[Field k](F:Type)[Field F][Algebra (Polynomial k) F]:F:=
 algebraMap (Polynomial k) F Polynomial.X
abbrev Normalization(k:Type) [Field k] (F:Type) [Field F] [Algebra (Polynomial k) F]:=
 integralClosure (Polynomial k) F
private theorem lZq(f:(Polynomial k)):algebraMap (Polynomial k) F f=aeval (coordinate k F) f:=by
 have h:IsScalarTower.toAlgHom k (Polynomial k) F=aeval (coordinate k F):=
  Polynomial.algHom_ext (by simp[coordinate])
 exact DFunLike.congr_fun h f
private theorem lZr(h:Transcendental k (coordinate k F)):
  Function.Injective (algebraMap (Polynomial k) F):=by
 intro p q hpq
 apply(transcendental_iff_injective.mp h)
 rwa[←lZq (F:=F) p, ←lZq (F:=F) q]
theorem l0x(h:Transcendental k (coordinate k F)):
  Module.IsTorsionFree (Polynomial k) (Normalization k F):=by
 have:Module.IsTorsionFree (Polynomial k) F:=
  Module.isTorsionFree_iff_algebraMap_injective.mpr (lZr h)
 exact IsIntegralClosure.isTorsionFree (Polynomial k) F
local instance lZm:Algebra (Polynomial k) (lZl (k:=k) (coordinate k F)):=
 (aeval (AdjoinSimple.gen k (coordinate k F))).toRingHom.toAlgebra
local instance lZn:IsScalarTower (Polynomial k) (lZl (k:=k) (coordinate k F)) F:=
 IsScalarTower.of_algebraMap_eq fun f=>by
  rw[lZq (F:=F) f]
  exact aeval_algHom_apply (lZl (k:=k) (coordinate k F)).val
   (AdjoinSimple.gen k (coordinate k F)) f
private theorem lZp(h:Transcendental k (coordinate k F)):
  IsFractionRing (Polynomial k) (lZl (k:=k) (coordinate k F)):=by
 let K:=lZl (k:=k) (coordinate k F)
 have:FaithfulSMul (Polynomial k) K:=(faithfulSMul_iff_algebraMap_injective (Polynomial k) K).mpr
  (fun _ _ e=>lZr h (by
   rw[IsScalarTower.algebraMap_eq (Polynomial k) K F]
   exact congrArg (algebraMap K F) e))
 apply IsFractionRing.of_field
 intro z
 obtain⟨p,q,hpq⟩:=(mem_adjoin_simple_iff k (z:F)).mp z.property
 refine⟨p,q,(algebraMap K F).injective ?_⟩
 rw[map_div₀, ←IsScalarTower.algebraMap_apply (Polynomial k) K F,
  ←IsScalarTower.algebraMap_apply (Polynomial k) K F,lZq (F:=F) p,lZq (F:=F) q]
 exact hpq
theorem l0v(h:Transcendental k (coordinate k F))
  [FiniteDimensional (lZl (k:=k) (coordinate k F)) F]:
  IsFractionRing (Normalization k F) F:=by
 have:=lZp h
 exact integralClosure.isFractionRing_of_finite_extension
  (lZl (k:=k) (coordinate k F)) F
theorem l0u(h:Transcendental k (coordinate k F))
  [FiniteDimensional (lZl (k:=k) (coordinate k F)) F]
  [Module.Finite (Polynomial k) (Normalization k F)]:
  IsDedekindDomain (Normalization k F):=by
 let B:=Normalization k F
 have:=lZp h
 exact
  { isNoetherianRing_iff.mpr (isNoetherian_of_tower (Polynomial k) (show IsNoetherian (Polynomial k) B from inferInstance)),
    Ring.DimensionLEOne.of_isIntegral (Polynomial k) B,
    integralClosure.isIntegrallyClosedOfFiniteExtension
     (lZl (k:=k) (coordinate k F)) with }
theorem l0w(h:Transcendental k (coordinate k F))
  [FiniteDimensional (lZl (k:=k) (coordinate k F)) F]
  [Module.Finite (Polynomial k) (Normalization k F)]:
  Module.finrank (Polynomial k) (Normalization k F) =
   Module.finrank (lZl (k:=k) (coordinate k F)) F:=by
 let K:=lZl (k:=k) (coordinate k F)
 let B:=Normalization k F
 have:IsFractionRing (Polynomial k) K:=lZp h
 have:Module.IsTorsionFree (Polynomial k) B:=l0x h
 have:IsLocalization (Algebra.algebraMapSubmonoid B (Polynomial k)⁰) F:=
  IsIntegralClosure.isLocalization (Polynomial k) K F B
 let b:=Module.Basis.localizationLocalization K (Polynomial k)⁰ F (Module.Free.chooseBasis (Polynomial k) B)
 rw[Module.finrank_eq_card_chooseBasisIndex,Module.finrank_eq_card_basis b]
end Chart
end
end lY8
end
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 600000
namespace lY2
noncomputable section
open dHs lQp
open lY6 (lSL toFunction l0l)
open scoped BigOperators
def c1:Prop:=
 ∀(k A:Type) [Field k] [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A],ringKrullDim A=1 →
  ∀(x y:A),Nonempty (lZd k A x y)
def c2:Prop:=
 ∀(k:Type) [Field k] (H:Ideal (MvPolynomial (Fin 4) k)) [H.IsPrime],
  ringKrullDim (CoordinateRing H)=1 →
  Module.Finite (lQP k) (lQZ H) →
  Module.Finite (lQP k) (lQ7 H) →
  Module.finrank (lQP k) (lQZ H) =
   l0l k (toFunction (coord H 0)) (toFunction (coord H 1)) ∧
  Module.finrank (lQP k) (lQ7 H) =
   lSL k (toFunction (coord H 3))
section Estimates
variable{k A:Type} [Field k][CommRing A][IsDomain A][Algebra k A]
 {x y:A}(D:lZd k A x y)(p:Fin D.l0N)
private theorem l0V{ι:Type}(S:Finset ι)(f:ι→ A)(d:ℕ)
  (h:∀i∈S,D.order p (f i)≤d):D.order p (∑i∈S,f i)≤d:=by
 classical
 induction S using Finset.induction_on with
 | empty=>
  simpa using (D.scalar p 0).le.trans (Nat.zero_le d)
 | @insert i S hi ih=>
  rw[Finset.sum_insert hi]
  exact(D.add p _ _).trans (max_le (h i (Finset.mem_insert_self _ _))
   (ih (fun j hj=>h j (Finset.mem_insert_of_mem hj))))
private theorem l0T(f:A)(n:ℕ):D.order p (f^n)≤n*D.order p f:=by
 induction n with
 | zero=>simpa using (D.scalar p 1).le
 | succ n ih=>
  rw[pow_succ,Nat.succ_mul]
  exact(D.mul p _ _).trans (Nat.add_le_add_right ih _)
private theorem l1r(z:Fin 2→ A)(f:MvPolynomial (Fin 2) k):
  D.order p (MvPolynomial.eval₂ (algebraMap k A) z f) ≤
   f.totalDegree*max (D.order p (z 0)) (D.order p (z 1)):=by
 classical
 rw[MvPolynomial.eval₂_eq']
 apply l0V D p
 intro e he
 have hdeg:=MvPolynomial.le_totalDegree he
 rw[Finsupp.sum_fintype _ _ (fun _=>rfl),Fin.sum_univ_two] at hdeg
 rw[Fin.prod_univ_two]
 apply(D.mul p _ _).trans
 rw[D.scalar,zero_add]
 apply(D.mul p _ _).trans
 calc
  _≤e 0*max (D.order p (z 0)) (D.order p (z 1)) +
    e 1*max (D.order p (z 0)) (D.order p (z 1)):=
   Nat.add_le_add
    ((l0T D p _ _).trans (Nat.mul_le_mul_left _ (le_max_left _ _)))
    ((l0T D p _ _).trans (Nat.mul_le_mul_left _ (le_max_right _ _)))
  _≤_:=by rw[←Nat.add_mul];exact Nat.mul_le_mul_right _ hdeg
end Estimates
private theorem lZG{k:Type} [Field k](H:Ideal (MvPolynomial (Fin 4) k))
  (G:Polynomial (MvPolynomial (Fin 2) k)):
  lZE H G =
   ∑j∈G.support,MvPolynomial.eval₂ (algebraMap k (CoordinateRing H)) (lWk H)
    (G.coeff j)*coord H 3^j:=by
 let q:=Ideal.Quotient.mk H
 let r:MvPolynomial (Fin 2) k →+* MvPolynomial (Fin 4) k:=
  (MvPolynomial.rename (Fin.castLE (by decide:2≤4))).toRingHom
 have heval:q.comp r=MvPolynomial.eval₂Hom (algebraMap k (CoordinateRing H)) (lWk H):=by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only[RingHom.comp_apply,r,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
     MvPolynomial.rename_C,MvPolynomial.eval₂Hom_C]
    exact(Ideal.Quotient.mk_algebraMap (R₁:=k) H a).symm
  · intro i
    simp[q,r,lWk,coord]
 change q (G.eval₂ r (MvPolynomial.X 3))=_
 rw[Polynomial.hom_eval₂,heval,Polynomial.eval₂_eq_sum]
 rfl
private theorem lZF{k:Type} [Field k](H:Ideal (MvPolynomial (Fin 4) k))
  [H.IsPrime](D:lZd k (CoordinateRing H) (coord H 0) (coord H 1))
  {G:Polynomial (MvPolynomial (Fin 2) k)}{U J:ℕ}(hJ:G.natDegree≤J)
  (hU:∀j,(G.coeff j).totalDegree≤U):
  lSL k (toFunction (lZE H G)) ≤
   U*l0l k (toFunction (coord H 0)) (toFunction (coord H 1)) +
   J*lSL k (toFunction (coord H 3)):=by
 classical
 have hbound (p:Fin D.l0N):
   D.order p (lZE H G) ≤
    U*max (D.order p (coord H 0)) (D.order p (coord H 1)) +
    J*D.order p (coord H 3):=by
  rw[lZG]
  apply l0V D p
  intro j hj
  have hdeg:=(Polynomial.le_natDegree_of_mem_supp j hj).trans hJ
  apply(D.mul p _ _).trans
  apply Nat.add_le_add
  · exact(l1r D p (lWk H) (G.coeff j)).trans
     (Nat.mul_le_mul_right _ (hU j))
  · exact(l0T D p _ j).trans (Nat.mul_le_mul_right _ hdeg)
 rw[←D.degree_eq (lZE H G), ←D.l0H, ←D.degree_eq (coord H 3)]
 calc
  _≤ ∑p,D.weight p *
    (U*max (D.order p (coord H 0)) (D.order p (coord H 1)) +
     J*D.order p (coord H 3)):=
   Finset.sum_le_sum fun p _=>Nat.mul_le_mul_left _ (hbound p)
  _=_:=by
   simp only[Nat.mul_add,Finset.sum_add_distrib,Finset.mul_sum,Nat.mul_left_comm]
private def lOa{k:Type} [Field k](H:Ideal (MvPolynomial (Fin 4) k))
  (G:Polynomial (MvPolynomial (Fin 2) k)):
  (CoordinateRing H ⧸ Ideal.span {lZE H G}) ≃ₐ[k]
   CoordinateRing (H⊔Ideal.span {lRs G}):=by
 let I:Ideal (MvPolynomial (Fin 4) k):=Ideal.span {lRs G}
 have hmap:I.map (Ideal.Quotient.mkₐ k H)=Ideal.span {lZE H G}:=by
  dsimp only[I]
  rw[Ideal.map_span,Set.image_singleton]
  rfl
 exact(Ideal.quotientEquivAlgOfEq k hmap.symm).trans (DoubleQuot.quotQuotEquivQuotSupₐ k H I)
theorem dIQ(h1:c1)(h2:c2):lQp.c3:=by
 intro k _ H U J G hprime hdim hseed hv hJ hU hG
 let:H.IsPrime:=hprime
 let:Algebra.FiniteType k (CoordinateRing H):=Algebra.FiniteType.quotient k H
 have hne:lZE H G≠0:=
  fun hz=>hG (Ideal.Quotient.eq_zero_iff_mem.mp hz)
 have hfin:=l05 (k:=k) hdim hne
 obtain⟨D⟩:=h1 k (CoordinateRing H) hdim (coord H 0) (coord H 1)
 obtain⟨hseedDegree,hvDegree⟩:=h2 k H hdim hseed hv
 have hlength:=(l06 (k:=k) hdim hne).trans (lZF H D hJ hU)
 let e:=(lOa H G).toLinearEquiv
 let:=hfin
 exact⟨Module.Finite.equiv e,by rwa[←e.finrank_eq,hseedDegree,hvDegree]⟩
end
end lY2
end
section
set_option autoImplicit false
section
set_option backward.isDefEq.respectTransparency false
section
namespace lY7
noncomputable section
open lYi (lYf)
open lY6 (l0D)
open scoped Polynomial WithZero nonZeroDivisors
variable{k F:Type} [Field k][Field F][Algebra k F]
private def lZ0(w:Valuation F ℤᵐ⁰)(P:(Polynomial F)):ℤᵐ⁰:=
 P.support.sup (fun n=>w (P.coeff n))
private theorem lZt(w:Valuation F ℤᵐ⁰)(P:(Polynomial F))(n:ℕ):
  w (P.coeff n)≤lZ0 w P:=by
 by_cases hn:P.coeff n=0
 · simp[hn]
 · exact Finset.le_sup (f:=fun i=>w (P.coeff i))
    (Polynomial.mem_support_iff.mpr hn)
private theorem lZ1(w:Valuation F ℤᵐ⁰)(a:F):
  lZ0 w (Polynomial.C a)=w a:=by
 by_cases ha:a=0
 · simp[ha,lZ0]
 · simp[lZ0,Polynomial.support_C ha]
private theorem lZ4(w:Valuation F ℤᵐ⁰){P:(Polynomial F)}(hp:P≠0):
  lZ0 w P≠0:=by
 obtain⟨n,hn⟩:=Polynomial.support_nonempty.mpr hp
 have hv:0<w (P.coeff n):=
  WithZero.pos_iff_ne_zero.mpr (w.zero_iff.not.mpr (Polynomial.mem_support_iff.mp hn))
 exact(hv.trans_le (lZt w P n)).ne'
private theorem lZM(w:Valuation F ℤᵐ⁰)(P:(Polynomial F))(hp:P≠0):
  ∃i,w (P.coeff i)=lZ0 w P ∧
   ∀n< i,w (P.coeff n)<lZ0 w P:=by
 classical
 have hs:=Polynomial.support_nonempty.mpr hp
 obtain⟨i,_,hi⟩:=Finset.exists_mem_eq_sup' hs (fun n=>w (P.coeff n))
 rw[Finset.sup'_eq_sup] at hi
 have hex:∃n,w (P.coeff n)=lZ0 w P:=⟨i,hi.symm⟩
 exact⟨Nat.find hex,Nat.find_spec hex,fun n hn=>
  lt_of_le_of_ne (lZt w P n) (Nat.find_min hex hn)⟩
private theorem lZ3(w:Valuation F ℤᵐ⁰)(P Q:(Polynomial F)):
  lZ0 w (P*Q)=lZ0 w P*lZ0 w Q:=by
 apply le_antisymm
 · apply Finset.sup_le
   intro n _
   rw[Polynomial.coeff_mul]
   apply w.map_sum_le
   intro a _
   rw[map_mul]
   exact mul_le_mul' (lZt w P a.1) (lZt w Q a.2)
 obtain rfl | hp:=eq_or_ne P 0
 · simp[lZ0]
 obtain rfl | hq:=eq_or_ne Q 0
 · simp[lZ0]
 obtain⟨i,hi,hi_min⟩:=lZM w P hp
 obtain⟨j,hj,hj_min⟩:=lZM w Q hq
 have hvp:=WithZero.pos_iff_ne_zero.mpr (lZ4 w hp)
 have hvq:=WithZero.pos_iff_ne_zero.mpr (lZ4 w hq)
 have hdominant:w ((P*Q).coeff (i+j))=lZ0 w P*lZ0 w Q:=by
  rw[Polynomial.coeff_mul]
  rw[w.map_sum_eq_of_lt (j:=(i,j)) (by simp)]
  · simp only[map_mul,hi,hj]
  intro a ha
  obtain⟨hamem,hane⟩:=Finset.mem_sdiff.mp ha
  have hsum:a.1+a.2=i+j:=Finset.HasAntidiagonal.mem_antidiagonal.mp hamem
  simp only[map_mul,hi,hj]
  have hindex:a.1< i∨a.2<j:=by
   by_contra! h
   apply hane
   apply Finset.mem_singleton.mpr
   exact Prod.ext (by omega) (by omega)
  rcases hindex with h | h
  · exact(mul_le_mul' le_rfl (lZt w Q a.2)).trans_lt
     (mul_lt_mul_of_pos_right (hi_min _ h) hvq)
  · exact(mul_le_mul' (lZt w P a.1) le_rfl).trans_lt
     (mul_lt_mul_of_pos_left (hj_min _ h) hvp)
 rw[←hdominant]
 exact lZt w (P*Q) (i+j)
private def lZX(w:Valuation F ℤᵐ⁰):Valuation (Polynomial F) ℤᵐ⁰ where
 toFun:=lZ0 w
 map_zero':=by simp[lZ0]
 map_one':=by simpa using lZ1 w 1
 map_mul':=lZ3 w
 map_add_le_max' P Q:=by
  apply Finset.sup_le
  intro n _
  rw[Polynomial.coeff_add]
  exact(w.map_add _ _).trans (max_le_max (lZt w P n) (lZt w Q n))
private def lZY(w:Valuation F ℤᵐ⁰):Valuation (RatFunc F) ℤᵐ⁰:=
 (lZX w).extendToLocalization (S:=(Polynomial F)⁰)
  (fun _ h=>lZ4 w (nonZeroDivisors.ne_zero h)) (RatFunc F)
private theorem lZZ(w:Valuation F ℤᵐ⁰)(P:(Polynomial F)):
  lZY w (algebraMap (Polynomial F) (RatFunc F) P)=lZ0 w P:=
 Valuation.extendToLocalization_apply_map_apply _ _ _ _
private theorem lZ2(p:lYf k F)(P:(Polynomial k))(hp:P≠0):
  lZ0 p.value (P.map (algebraMap k F))=1:=by
 have hmap:P.map (algebraMap k F)≠0:=fun h=>
  hp ((Polynomial.map_injective _ (algebraMap k F).injective) (by simpa using h))
 unfold lZ0
 rw[←Finset.sup'_eq_sup (Polynomial.support_nonempty.mpr hmap)]
 apply Finset.sup'_eq_of_forall
 intro i hi
 rw[Polynomial.coeff_map]
 apply p.lYD
 intro hc
 exact(Polynomial.mem_support_iff.mp hi) (by simp[hc])
theorem lZL(p:lYf k F):
  letI:=l0D k (F:=F)
  ∃q:lYf (RatFunc k) (RatFunc F),lYU p q:=by
 let _:Algebra (RatFunc k) (RatFunc F):=l0D k (F:=F)
 let q:lYf (RatFunc k) (RatFunc F):={
  value:=lZY p.value
  normalized:=by
   intro a
   obtain⟨x,hx⟩:=p.normalized a
   exact⟨RatFunc.C x,(lZZ p.value (Polynomial.C x)).trans
    ((lZ1 p.value x).trans hx)⟩
  lYD:=by
   intro a
   induction a using RatFunc.induction_on with
   | _ P Q hQ=>
    intro ha
    have hP:P≠0:=by
     intro h
     exact ha (by simp[h])
    rw[map_div₀,(lZY p.value).map_div,l0F,
     l0F,lZZ,lZZ,
     lZ2 p P hP,lZ2 p Q hQ,div_one] }
 exact⟨q,lZZ p.value⟩
end
end lY7
end
section
set_option maxHeartbeats 750000
namespace lY8
noncomputable section
open lYi (lYf lVn)
open lY7 (l0J)
open Polynomial WithZero IsDedekindDomain
open scoped WithZero nonZeroDivisors
variable{k F:Type} [Field k][Field F][Algebra k F]
private theorem l0R{v:Valuation F ℤᵐ⁰}{x:F}(hx:x≠0):
  lVn v x≠0↔v x⁻¹<1:=by
 have hv:v x≠0:=(v.ne_zero_iff).mpr hx
 have hlog:0<log (v x)↔1<v x:=by
  simpa only[log_one] using (log_lt_log (x:=1) one_ne_zero hv)
 rw[map_inv₀,inv_lt_one₀ (zero_lt_iff.mpr hv), ←hlog,lVn]
 omega
private theorem l0m{v:ℤᵐ⁰}(h:1<v):exp (1:ℤ)≤v:=by
 apply le_log_iff_exp_le (zero_lt_one.trans h).ne' |>.mp
 have:0<log v:=by
  simpa only[log_one] using (log_lt_log one_ne_zero (zero_lt_one.trans h).ne').mpr h
 omega
private theorem aCs{v w:Valuation F ℤᵐ⁰}
  (hv:Function.Surjective v)(hw:Function.Surjective w)(h:v.IsEquiv w):v=w:=by
 obtain⟨a,ha⟩:=hv (exp 1)
 obtain⟨b,hb⟩:=hw (exp 1)
 have hap:1<w a:=h.one_lt_iff_one_lt.mp (by simp[ha])
 have hbp:1<v b:=h.one_lt_iff_one_lt.mpr (by simp[hb])
 have haw:w a=exp 1:=
  le_antisymm (hb ▸ (h a b).mp (ha ▸ l0m hbp)) (l0m hap)
 ext z
 obtain rfl | hz:=eq_or_ne z 0
 · simp
 let n:=log (v z)
 have he (t:Valuation F ℤᵐ⁰) (ht:t a=exp 1):t (a^n)=exp n:=by
  rw[map_zpow₀,ht, ←exp_zsmul]
  simp
 have hvz:v z=v (a^n):=by
  rw[he v ha,exp_log ((v.ne_zero_iff).mpr hz)]
 exact hvz.trans ((he v ha).trans ((he w haw).symm.trans (h.eq_iff.mp hvz).symm))
section Fibre
variable[Algebra (Polynomial k) F][IsScalarTower k (Polynomial k) F]
abbrev lZb(k F:Type) [Field k] [Field F] [Algebra (Polynomial k) F]:=
 (origin k).primesOver (Normalization k F)
abbrev lZc(k F:Type) [Field k] [Field F] [Algebra k F] (x:F):=
 {p:lYf k F // lVn p.value x≠0}
private theorem lZs(p:lYf k F)(hu:p.value (coordinate k F)<1)
  (f:(Polynomial k)):algebraMap (Polynomial k) F f∈p.value.valuationSubring:=by
 let u:p.value.valuationSubring:=⟨coordinate k F,hu.le⟩
 let g:(Polynomial k) →+* p.value.valuationSubring:=eval₂RingHom (l0J p) u
 have hg:p.value.valuationSubring.toSubring.subtype.comp g=algebraMap (Polynomial k) F:=by
  apply Polynomial.ringHom_ext
  · intro a
    change ((g (C a):p.value.valuationSubring):F)=algebraMap (Polynomial k) F (C a)
    rw[show g (C a)=l0J p a from eval₂_C _ _]
    exact IsScalarTower.algebraMap_apply k (Polynomial k) F a
  · change ((g Polynomial.X:p.value.valuationSubring):F)=coordinate k F
    rw[show g Polynomial.X=u from eval₂_X _ _]
 rw[←hg]
 exact(g f).property
private def l0t(p:lYf k F)(hu:p.value (coordinate k F)<1):
  Normalization k F →+* p.value.valuationSubring:=
 let V:=p.value.valuationSubring.toSubring
 have:IsFractionRing V F:=inferInstanceAs (IsFractionRing p.value.valuationSubring F)
 have:IsIntegrallyClosedIn V F:=
  (isIntegrallyClosed_iff_isIntegrallyClosedIn F).mp
   (inferInstanceAs (IsIntegrallyClosed p.value.valuationSubring))
 let h:=Subring.integralClosure_le_iff.mpr (lZs p hu)
 (integralClosure (Polynomial k) F).val.toRingHom.codRestrict V (fun b=>h b.property)
private def center(p:lYf k F)(hu:p.value (coordinate k F)<1):
  Ideal (Normalization k F):=
 (IsLocalRing.maximalIdeal p.value.valuationSubring).comap (l0t p hu)
private theorem lUj(p:lYf k F)(hu:p.value (coordinate k F)<1)
  (b:Normalization k F):b∈center p hu↔p.value (b:F)<1:=
 p.value.mem_maximalIdeal_iff (a:=l0t p hu b)
private def lZi(p:lYf k F)(hu:p.value (coordinate k F)<1):
  lZb k F:=by
 let Q:=center p hu
 have hQ:Q.IsPrime:=Ideal.IsPrime.comap _
 have hX:algebraMap (Polynomial k) (Normalization k F) Polynomial.X∈Q:=
  (lUj p hu _).mpr hu
 have hle:origin k≤Q.under (Polynomial k):=(Ideal.span_singleton_le_iff_mem _).mpr hX
 have hproper:Q.under (Polynomial k)≠ ⊤ := (Ideal.IsPrime.comap (algebraMap (Polynomial k) _) (K:=Q)).ne_top
 exact⟨Q,hQ,⟨(l0A (k:=k)).eq_of_le hproper hle⟩⟩
variable[IsDedekindDomain (Normalization k F)][IsFractionRing (Normalization k F) F]
def l0Z(hcoord:coordinate k F≠0)(P:lZb k F):
  HeightOneSpectrum (Normalization k F) where
 asIdeal:=P.val
 isPrime:=P.property.1
 ne_bot:=by
  have:P.val.LiesOver (origin k):=P.property.2
  have hX:=(P.val.mem_of_liesOver (origin k) Polynomial.X).mp (Ideal.subset_span (by simp))
  intro h
  rw[h,Ideal.mem_bot] at hX
  apply hcoord
  rw[coordinate,IsScalarTower.algebraMap_apply (Polynomial k) (Normalization k F) F,hX,map_zero]
private def l00(hcoord:coordinate k F≠0)(P:lZb k F):lYf k F where
 value:=(l0Z hcoord P).valuation F
 normalized:=(l0Z hcoord P).valuation_surjective F
 lYD a ha:=by
  let B:=Normalization k F
  rw[IsScalarTower.algebraMap_apply k (Polynomial k) F,
   IsScalarTower.algebraMap_apply (Polynomial k) B F]
  apply(l0Z hcoord P).valuation_eq_one_iff_notMem.mpr
  have:P.val.IsPrime:=P.property.1
  exact P.val.notMem_of_isUnit
   (((isUnit_iff_ne_zero.mpr ha).map (algebraMap k (Polynomial k))).map (algebraMap (Polynomial k) B))
private theorem l01(hcoord:coordinate k F≠0)(P:lZb k F):
  (l00 hcoord P).value (coordinate k F)<1:=by
 have:P.val.LiesOver (origin k):=P.property.2
 change (l0Z hcoord P).valuation F (algebraMap (Polynomial k) F Polynomial.X)<1
 rw[IsScalarTower.algebraMap_apply (Polynomial k) (Normalization k F) F]
 exact((l0Z hcoord P).valuation_lt_one_iff_mem _).mpr
  ((P.val.mem_of_liesOver (origin k) Polynomial.X).mp (Ideal.subset_span (by simp)))
private theorem lZj(hcoord:coordinate k F≠0)(p:lYf k F)
  (hu:p.value (coordinate k F)<1):
  (l00 hcoord (lZi p hu)).value=p.value:=by
 let Q:=l0Z hcoord (lZi p hu)
 have hle:Q.valuationSubringAtPrime F≤p.value.valuationSubring:=by
  rintro z ⟨a,b,hb,rfl⟩
  change p.value ((a:F)*(b:F)⁻¹)≤1
  have hb':¬ p.value (b:F)<1:=fun h=>hb ((lUj p hu b).mpr h)
  have hbound (c:Normalization k F):p.value (c:F)≤1:=
   (l0t p hu c).property
  have hval:p.value (b:F)=1:=le_antisymm (hbound b) (not_lt.mp hb')
  rw[map_mul,map_inv₀,hval,inv_one,mul_one]
  exact hbound a
 have hproper:p.value.valuationSubring≠ ⊤ := by
  intro ht
  obtain⟨a,ha⟩:=p.normalized (exp 1)
  have hm:a∈p.value.valuationSubring:=by rw[ht];trivial
  exact(not_le_of_gt (show 1<p.value a by simp[ha])) hm
 have h:=ValuationSubring.eq_of_le_of_ne_top _ hle hproper
 rw[Q.valuationSubringAtPrime_eq_valuationSubring] at h
 exact aCs (Q.valuation_surjective F) p.normalized
  ((Valuation.isEquiv_iff_valuationSubring _ _).mpr h)
def l02(x:F)(hx:x≠0)(hu:coordinate k F=x⁻¹)
  (P:lZb k F):lZc k F x:=
 let hcoord:coordinate k F≠0:=hu ▸ inv_ne_zero hx
 ⟨l00 hcoord P,(l0R hx).mpr (hu ▸ l01 hcoord P)⟩
theorem l03(x:F)(hx:x≠0)(hu:coordinate k F=x⁻¹):
  Function.Bijective (l02 x hx hu):=by
 let hcoord:coordinate k F≠0:=hu ▸ inv_ne_zero hx
 constructor
 · intro P Q h
   apply Subtype.ext
   have hv:(l0Z hcoord P).valuation F=(l0Z hcoord Q).valuation F:=
    congrArg (fun p:lZc k F x=>p.val.value) h
   exact congrArg HeightOneSpectrum.asIdeal (HeightOneSpectrum.valuation_injective F hv)
 · rintro ⟨p,hp⟩
   have hsmall:p.value (coordinate k F)<1:=hu.symm ▸ (l0R hx).mp hp
   refine⟨lZi p hsmall,Subtype.ext ?_⟩
   have h:=lZj hcoord p hsmall
   change l00 hcoord (lZi p hsmall)=p
   generalize l00 hcoord (lZi p hsmall)=q at h ⊢
   cases q
   cases p
   cases h
   rfl
theorem l04(x:F)(hx:x≠0)(hu:coordinate k F=x⁻¹)
  (P:lZb k F):
  lVn (l02 x hx hu P).val.value x=P.val.ramificationIdx (Polynomial k):=by
 let hcoord:coordinate k F≠0:=hu ▸ inv_ne_zero hx
 let Q:=l0Z hcoord P
 let B:=Normalization k F
 let b:=algebraMap (Polynomial k) B Polynomial.X
 have hb:b≠0:=by
  intro hb
  apply hcoord
  rw[coordinate,IsScalarTower.algebraMap_apply (Polynomial k) B F]
  change algebraMap B F b=0
  rw[hb,map_zero]
 have hspan:(origin k).map (algebraMap (Polynomial k) B)=Ideal.span {b}:=by
  rw[origin,Ideal.map_span,Set.image_singleton]
 have:P.val.IsPrime:=P.property.1
 have:P.val.LiesOver (origin k):=P.property.2
 have he:=Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (origin k) P.val (by
  rw[hspan,Ne,Ideal.span_singleton_eq_bot]
  exact hb)
 rw[hspan] at he
 change lVn (Q.valuation F) x=_
 have hx':x=(algebraMap B F b)⁻¹:=by
  rw[←IsScalarTower.algebraMap_apply (Polynomial k) B F, ←coordinate,hu,inv_inv]
 rw[hx',lVn,map_inv₀,Q.valuation_of_algebraMap,Q.intValuation_eq_exp_neg_multiplicity hb]
 simp only[log_inv,log_exp,neg_neg,Int.toNat_natCast]
 change multiplicity P.val (Ideal.span {b})=_
 exact he.symm
end Fibre
end
end lY8
end
section
namespace lY3
noncomputable section
open Algebra
open lYi (lPZ)
open lY2 (lZQ)
open lY6 (l0D toFunction)
open lY7 (l0F)
open scoped Polynomial nonZeroDivisors IntermediateField.algebraAdjoinAdjoin
theorem lZg{k A:Type} [Field k][CommRing A][IsDomain A]
  [Algebra k A][Algebra.FiniteType k A](hdim:ringKrullDim A=1):
  lPZ k (FractionRing A):=by
 have h:Algebra.Transcendental k A:=by
  rw[Algebra.transcendental_iff_not_isAlgebraic]
  intro h
  let:Algebra.IsIntegral k A:=⟨fun a=>(h.1 a).isIntegral⟩
  have hf:IsField A:=isField_of_isIntegral_of_isField' (Field.toIsField k)
  exact zero_ne_one ((ringKrullDim_eq_zero_of_isField hf).symm.trans hdim)
 obtain⟨a,ha⟩:=h.transcendental
 have ht:Transcendental k (toFunction a):=
  (transcendental_algebraMap_iff (IsFractionRing.injective A (FractionRing A))).2 ha
 exact⟨toFunction a,ht,lZQ hdim ht⟩
variable{k F:Type} [Field k][Field F][Algebra k F]
private theorem lZA(h:lPZ k F):trdeg k F=1:=by
 obtain⟨t,ht,hfin⟩:=h
 let B:=Algebra.adjoin k ({t}:Set F)
 let T:=IntermediateField.adjoin k ({t}:Set F)
 let:Module.Finite T F:=hfin
 have hB:Algebra.IsAlgebraic B F:=Algebra.IsAlgebraic.trans B T F
 have hi:AlgebraicIndependent k (fun _:Unit=>t):=
  (algebraicIndependent_singleton_iff ()).2 ht
 have hb:=hi.isTranscendenceBasis_iff_isAlgebraic.mpr
  (show Algebra.IsAlgebraic (Algebra.adjoin k (Set.range (fun _:Unit=>t))) F by
   rwa[Set.range_const])
 simpa using hb.cardinalMk_eq_trdeg.symm
private theorem lZz[Algebra.EssFiniteType k F](h:trdeg k F=1):
  lPZ k F:=by
 have htrans:Algebra.Transcendental k F:=
  trdeg_ne_zero_iff.mp (h.trans_ne one_ne_zero)
 obtain⟨t,ht⟩:=htrans.transcendental
 have hi:AlgebraicIndependent k (fun _:Unit=>t):=
  (algebraicIndependent_singleton_iff ()).2 ht
 have hb:=hi.isTranscendenceBasis_of_trdeg_le_of_finite (by simp[h])
 let E:=IntermediateField.adjoin k ({t}:Set F)
 have hrange:Set.range (fun _:Unit=>t)={t}:=Set.range_const
 let:Algebra.IsAlgebraic E F:=Eq.mp
  (congrArg (fun s=>Algebra.IsAlgebraic (IntermediateField.adjoin k s) F) hrange)
  hb.isAlgebraic_field
 have:Algebra.EssFiniteType E F:=Algebra.EssFiniteType.of_comp k E F
 exact⟨t,ht,Algebra.finite_of_essFiniteType_of_isAlgebraic⟩
private theorem l09(E:Type)[Field E]:trdeg E (RatFunc E)=1:=by
 have:Algebra.IsAlgebraic (Polynomial E) (RatFunc E):=
  IsLocalization.isAlgebraic _ (Polynomial E)⁰
 have:FaithfulSMul (Polynomial E) (RatFunc E):=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr (IsFractionRing.injective _ _)
 simpa[Polynomial.trdeg_of_isDomain,trdeg_eq_zero (R:=(Polynomial E)) (A:=RatFunc E)] using
  (trdeg_add_eq (A:=RatFunc E) E (Polynomial E)).symm
private theorem l08(E:Type)[Field E]:
  Algebra.EssFiniteType E (RatFunc E):=by
 let:Algebra.EssFiniteType (Polynomial E) (RatFunc E):=
  Algebra.EssFiniteType.of_isLocalization (RatFunc E) (Polynomial E)⁰
 exact Algebra.EssFiniteType.comp E (Polynomial E) (RatFunc E)
attribute [local instance] Polynomial.algebra
theorem l0G(h:lPZ k F):
  letI:=l0D k (F:=F)
  lPZ (RatFunc k) (RatFunc F):=by
 let:Algebra (RatFunc k) (RatFunc F):=l0D k (F:=F)
 have:IsScalarTower k (RatFunc k) (RatFunc F):=
  IsScalarTower.of_algebraMap_eq fun a=>by
   simp only[IsScalarTower.algebraMap_apply k (Polynomial k) (RatFunc k),
    IsScalarTower.algebraMap_apply k F (RatFunc F),
    IsScalarTower.algebraMap_apply F (Polynomial F) (RatFunc F),
    l0F]
   change algebraMap (Polynomial F) (RatFunc F) (Polynomial.C (algebraMap k F a)) =
    algebraMap (Polynomial F) (RatFunc F) ((Polynomial.C a).map (algebraMap k F))
   rw[Polynomial.map_C]
 have htr:=lZA h
 obtain⟨t,_,hfin⟩:=h
 let T:=IntermediateField.adjoin k ({t}:Set F)
 let:Module.Finite T F:=hfin
 have:Algebra.EssFiniteType k T:=IntermediateField.essFiniteType_iff.mpr
  (IntermediateField.fg_adjoin_of_finite (Set.finite_singleton t))
 have:Algebra.EssFiniteType k F:=Algebra.EssFiniteType.comp k T F
 have:=l08 F
 have:Algebra.EssFiniteType k (RatFunc F):=Algebra.EssFiniteType.comp k F (RatFunc F)
 have:Algebra.EssFiniteType (RatFunc k) (RatFunc F):=
  Algebra.EssFiniteType.of_comp k (RatFunc k) (RatFunc F)
 have hrank:trdeg k (RatFunc F)=(1:Cardinal)+1:=by
  rw[←trdeg_add_eq (A:=RatFunc F) k F,htr,l09 F]
 apply lZz
 apply Cardinal.add_one_inj.mp
 rw[add_comm (trdeg (RatFunc k) (RatFunc F)), ←l09 k,
  trdeg_add_eq (A:=RatFunc F) k (RatFunc k),hrank,l09 k]
end
end lY3
end
section
set_option maxHeartbeats 700000
namespace lY7
noncomputable section
open lY6 (lZe lSL l0l l0D toFunction)
open lYi (lYf lVn)
open scoped BigOperators Polynomial WithZero
def c1:Prop:=
 ∀(k F:Type) [Field k] [Field F] [Algebra k F] (t x:F),
  lZe k t→Transcendental k x →
  FiniteDimensional (IntermediateField.adjoin k {x}) F ∧
   Module.Finite (Polynomial k) (l0j (k:=k) x)
def c2:Prop:=
 ∀(k F:Type) [Field k] [Field F] [Algebra k F] (x:F),
  Transcendental k x→FiniteDimensional (IntermediateField.adjoin k {x}) F →
  Module.Finite (Polynomial k) (l0j (k:=k) x) →
  (fun p:lYf k F=>lVn p.value x).HasFiniteSupport ∧
   (∀p:lYf k F,lVn p.value x≠0 →
    FiniteDimensional k (lx5 p)) ∧
   l1M (k:=k) x=lSL k x
def c3:Prop:=
 ∀(k F:Type) [Field k] [Field F] [Algebra k F] (t:F),
  lZe k t →
  letI:=l0D k (F:=F)
  lZe (RatFunc k) (RatFunc.C t)
def c4:Prop:=
 ∀(k F:Type) [Field k] [Field F] [Algebra k F] (p:lYf k F),
  FiniteDimensional k (lx5 p) →
  letI:=l0D k (F:=F)
  ∀q:lYf (RatFunc k) (RatFunc F),lYU p q →
   l0L q=l0L p
def c5:Prop:=
 ∀(k F:Type) [Field k] [Field F] [Algebra k F],
  (∀p:lYf k F,FiniteDimensional k (lx5 p)) →
  letI:=l0D k (F:=F)
  ∀q:lYf (RatFunc k) (RatFunc F),
   (∀x:F,q.value (RatFunc.C x)≤1)∨ ∃p:lYf k F,lYU p q
end
end lY7
end
section
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 800000
namespace lY4
noncomputable section
open dHs lQp
open scoped nonZeroDivisors
abbrev Parameters(k:Type) [Field k]:=MvPolynomial (Fin 2) k
abbrev dJB(R:Type) [CommRing R]:=MvPolynomial (Fin 4) R
variable{k:Type} [Field k]
def kXI(H:Ideal (dJB k))(g h:dJB k):Polynomial (CoordinateRing H):=
 Polynomial.C (Ideal.Quotient.mk H g)+Polynomial.X*Polynomial.C (Ideal.Quotient.mk H h)
def dK3(H:Ideal (dJB k))(g h:dJB k):
  Parameters k →+* Polynomial (CoordinateRing H):=
 MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap k (CoordinateRing H)))
  ![Polynomial.X,kXI H g h]
@[simp] theorem lUO (H:Ideal (dJB k)) (g h:dJB k) (a:k):
  dK3 H g h (MvPolynomial.C a)=Polynomial.C (algebraMap k (CoordinateRing H) a):=by
 simp[dK3]
@[simp] theorem lUP (H:Ideal (dJB k)) (g h:dJB k):
  dK3 H g h (MvPolynomial.X 0)=Polynomial.X:=by simp[dK3]
@[simp] theorem lUQ (H:Ideal (dJB k)) (g h:dJB k):
  dK3 H g h (MvPolynomial.X 1)=kXI H g h:=by simp[dK3]
def lZN{R:Type} [CommRing R](f:k →+* R)(s t:R)(g h:dJB k):
  dJB R:=
 MvPolynomial.map f g+MvPolynomial.C s*MvPolynomial.map f h-MvPolynomial.C t
def lZO(H:Ideal (dJB k))(g h:dJB k):Ideal (dJB (lQP k)):=
 H.map (lSN k)⊔Ideal.span
  {lZN (algebraMap k (lQP k)) (lVj k 0) (lVj k 1) g h}
private def lRl:dJB k →+* dJB (Parameters k):=
 MvPolynomial.map MvPolynomial.C
private def lRp(H:Ideal (dJB k))(g h:dJB k):
  Ideal (dJB (Parameters k)):=
 H.map lRl⊔Ideal.span
  {lZN MvPolynomial.C (MvPolynomial.X 0) (MvPolynomial.X 1) g h}
private def lRm(H:Ideal (dJB k))(g h:dJB k):
  dJB (Parameters k) →+* Polynomial (CoordinateRing H):=
 MvPolynomial.eval₂Hom (dK3 H g h)
  (fun i=>Polynomial.C (Ideal.Quotient.mk H (MvPolynomial.X i)))
private theorem lRn(H:Ideal (dJB k))(g h:dJB k):
  (lRm H g h).comp lRl=Polynomial.C.comp (Ideal.Quotient.mk H):=by
 apply MvPolynomial.ringHom_ext
 · intro a
   simp[lRl,lRm]
   rfl
 · intro i
   simp[lRl,lRm]
private theorem lRo(H:Ideal (dJB k))(g h:dJB k):
  Function.Surjective (lRm H g h):=by
 intro p
 induction p using Polynomial.induction_on' with
 | add p q hp hq=>
  obtain⟨p',rfl⟩:=hp
  obtain⟨q',rfl⟩:=hq
  exact⟨p'+q',map_add _ _ _⟩
 | monomial n a=>
  obtain⟨b,rfl⟩:=Ideal.Quotient.mk_surjective (I:=H) a
  refine⟨lRl b*MvPolynomial.C (MvPolynomial.X 0)^n, ?_⟩
  rw[map_mul,map_pow, ←RingHom.comp_apply,lRn,RingHom.comp_apply]
  rw[show lRm H g h (MvPolynomial.C (MvPolynomial.X 0))=Polynomial.X by
   simp[lRm],Polynomial.C_mul_X_pow_eq_monomial]
private theorem lRq(H:Ideal (dJB k))(g h:dJB k):
  lRp H g h=RingHom.ker (lRm H g h):=by
 let D:=lRp H g h
 let q:=Ideal.Quotient.mk D
 have hD:D≤RingHom.ker (lRm H g h):=by
  apply sup_le
  · rw[Ideal.map_le_iff_le_comap,RingHom.comap_ker,lRn]
    intro p hp
    exact RingHom.mem_ker.mpr (by simp[Ideal.Quotient.eq_zero_iff_mem.mpr hp])
  · apply(Ideal.span_singleton_le_iff_mem _).mpr
    apply RingHom.mem_ker.mpr
    have he (p:dJB k):lRm H g h (lRl p) =
      Polynomial.C (Ideal.Quotient.mk H p):=RingHom.congr_fun (lRn H g h) p
    simp only[lZN,map_sub,map_add,map_mul, ←show lRl=MvPolynomial.map
     (MvPolynomial.C:k →+* Parameters k) from rfl,he]
    rw[show lRm H g h (MvPolynomial.C (MvPolynomial.X 0))=Polynomial.X by
      simp[lRm],
     show lRm H g h (MvPolynomial.C (MvPolynomial.X 1))=kXI H g h by
      simp[lRm],kXI,sub_self]
 let u:CoordinateRing H →+* dJB (Parameters k) ⧸ D:=
  Ideal.Quotient.lift H (q.comp lRl)
   (fun a ha=>Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_sup_left (Ideal.mem_map_of_mem lRl ha)))
 let v:Polynomial (CoordinateRing H) →+* dJB (Parameters k) ⧸ D:=
  Polynomial.eval₂RingHom u (q (MvPolynomial.C (MvPolynomial.X 0)))
 have hrel:
   q (lRl g)+q (MvPolynomial.C (MvPolynomial.X 0))*q (lRl h) =
    q (MvPolynomial.C (MvPolynomial.X 1)):=by
  apply sub_eq_zero.mp
  simp only[←map_mul, ←map_add, ←map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
   (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
 have he:v.comp (lRm H g h)=q:=by
  apply MvPolynomial.ringHom_ext
  · have hC:(v.comp (lRm H g h)).comp MvPolynomial.C=q.comp MvPolynomial.C:=by
     apply MvPolynomial.ringHom_ext
     · intro a
       simp only[RingHom.comp_apply,lRm,MvPolynomial.eval₂Hom_C,lUO,
        v,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C]
       rw[←Ideal.Quotient.mk_algebraMap (R₁:=k) H a]
       simp only[u,Ideal.Quotient.lift_mk,RingHom.comp_apply,lRl,
        MvPolynomial.algebraMap_eq,MvPolynomial.map_C]
     · intro i
       simp only[RingHom.comp_apply,lRm,MvPolynomial.eval₂Hom_C]
       fin_cases i
       · change v (dK3 H g h (MvPolynomial.X 0))=_
         simp[v]
       · change v (dK3 H g h (MvPolynomial.X 1))=_
         simp only[lUQ,kXI,map_add,map_mul,v,
          Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,Polynomial.eval₂_X,u,
          Ideal.Quotient.lift_mk,RingHom.comp_apply]
         exact hrel
    exact RingHom.congr_fun hC
  · intro i
    simp only[RingHom.comp_apply,lRm,MvPolynomial.eval₂Hom_X',v,
     Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,u,Ideal.Quotient.lift_mk,
     lRl,MvPolynomial.map_X]
 refine le_antisymm hD fun a ha=>Ideal.Quotient.eq_zero_iff_mem.mp ?_
 have ha':=RingHom.congr_fun he a
 rw[RingHom.comp_apply,RingHom.mem_ker.mp ha,map_zero] at ha'
 exact ha'.symm
attribute [local instance] MvPolynomial.algebraMvPolynomial in
private theorem lUb(H:Ideal (dJB k))(g h:dJB k):
  (lRp H g h).map
    (algebraMap (dJB (Parameters k)) (dJB (lQP k)))=lZO H g h:=by
 rw[lRp,Ideal.map_sup,Ideal.map_map,Ideal.map_span,Set.image_singleton]
 change H.map ((MvPolynomial.map (algebraMap (Parameters k) (lQP k))).comp lRl) ⊔
   Ideal.span {(MvPolynomial.map (algebraMap (Parameters k) (lQP k))
    (lZN MvPolynomial.C (MvPolynomial.X 0) (MvPolynomial.X 1) g h))}=_
 rw[lZO]
 have hcomp:(MvPolynomial.map (algebraMap (Parameters k) (lQP k))).comp lRl =
   lSN k:=by
  apply MvPolynomial.ringHom_ext<;>intro a<;>simp[lRl,lSN]
  rfl
 rw[hcomp]
 simp only[lZN,map_sub,map_add,map_mul,MvPolynomial.map_C,lVj,
  MvPolynomial.map_map]
 rfl
abbrev l0C(H:Ideal (dJB k)) (g h:dJB k):ℕ:=
 @Module.finrank (Parameters k) (Polynomial (CoordinateRing H)) _ _
  (dK3 H g h).toAlgebra.toModule
set_option backward.isDefEq.respectTransparency true in
theorem lZP(H:Ideal (dJB k))(g h:dJB k):
  Module.finrank (lQP k) (CoordinateRing (lZO H g h)) =
   l0C H g h:=by
 let R:=Parameters k
 let S:=lQP k
 let D:=Polynomial (CoordinateRing H)
 let B:=CoordinateRing (lZO H g h)
 let f:=lRm H g h
 let q:=Ideal.Quotient.mk (lZO H g h)
 let:Algebra (dJB R) (dJB S):=MvPolynomial.algebraMvPolynomial
 let M:Submonoid (dJB R):=R⁰.map MvPolynomial.C
 let:IsLocalization M (dJB S):=MvPolynomial.isLocalization R⁰ S
 let aRD:Algebra R D:=(dK3 H g h).toAlgebra
 let:Module R D:=aRD.toModule
 let:SMul R D:=aRD.toSMul
 have hk:RingHom.ker q=(RingHom.ker f).map (algebraMap (dJB R) (dJB S)):=by
  rw[Ideal.mk_ker, ←lRq H g h,lUb]
 let q':{ p:dJB R →+* B // RingHom.ker f≤RingHom.ker p }:=
  ⟨q.comp (algebraMap (dJB R) (dJB S)),by
   rw[←RingHom.comap_ker,hk]
   exact Ideal.le_comap_map⟩
 let φ:D →+* B:=f.liftOfSurjective (lRo H g h) q'
 have hφ:φ.comp f=q.comp (algebraMap (dJB R) (dJB S)):=
  f.liftOfSurjective_comp (lRo H g h) q'
 let aDB:Algebra D B:=φ.toAlgebra
 let:SMul D B:=aDB.toSMul
 let aRB:Algebra R B:=((algebraMap S B).comp (algebraMap R S)).toAlgebra
 let:Module R B:=aRB.toModule
 let:SMul R B:=aRB.toSMul
 let:IsScalarTower R S B:=IsScalarTower.of_algebraMap_eq fun _=>rfl
 let:IsScalarTower R D B:=IsScalarTower.of_algebraMap_eq fun a=>by
  change q (MvPolynomial.C (algebraMap R S a))=φ (dK3 H g h a)
  have ht:=RingHom.congr_fun hφ (MvPolynomial.C a)
  change φ (lRm H g h (MvPolynomial.C a)) =
   q (MvPolynomial.map (algebraMap R S) (MvPolynomial.C a)) at ht
  simpa only[lRm,MvPolynomial.eval₂Hom_C,MvPolynomial.map_C] using ht.symm
 have hloc:IsLocalization (M.map f) B:=
  IsLocalization.of_surjective M (dJB S) f (lRo H g h) q
   Ideal.Quotient.mk_surjective hφ.symm hk.le
 have hparams:(M.map f)=Algebra.algebraMapSubmonoid D R⁰:=by
  change (R⁰.map (MvPolynomial.C (σ:=Fin 4)).toMonoidHom).map f.toMonoidHom =
   R⁰.map (dK3 H g h).toMonoidHom
  rw[Submonoid.map_map]
  congr 1
  apply MonoidHom.ext
  intro a
  exact MvPolynomial.eval₂Hom_C _ _ _
 let:IsLocalization (Algebra.algebraMapSubmonoid D R⁰) B:=hparams ▸ hloc
 exact(IsFractionRing.finrank_right_eq R S B).trans
  (IsLocalizedModule.finrank_eq R⁰ (IsScalarTower.toAlgHom R D B).toLinearMap le_rfl)
end
end lY4
end
section
set_option maxHeartbeats 1200000
namespace lY0
open a6C dHs lQj lQk MvPolynomial
open scoped Polynomial RatFunc TensorProduct
noncomputable section
attribute [local instance] Polynomial.algebra
private abbrev E:=RatFunc SeedField
private abbrev D:=MvPolynomial (Fin 2) E
private abbrev B:=Polynomial SeedField
private def cutSeed₀:E:=RatFunc.C (dIt 1)-RatFunc.C (dIt 0)*RatFunc.X
private def l1p:Seeds →+* Polynomial Seeds:=
 eval₂Hom (Polynomial.C.comp C)
  ![Polynomial.C (MvPolynomial.X 1)-Polynomial.C (MvPolynomial.X 0)*Polynomial.X,Polynomial.X]
private def l1w:Polynomial Seeds →+* Seeds:=
 Polynomial.eval₂RingHom (eval₂Hom C ![0,MvPolynomial.X 0]) (MvPolynomial.X 1)
private theorem l1q:Function.Injective l1p:=by
 have h:l1w.comp l1p=RingHom.id Seeds:=by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp[l1p,l1w]
  · intro i
    fin_cases i<;>simp[l1p,l1w]
 exact Function.LeftInverse.injective (g:=l1w) (fun x=>RingHom.congr_fun h x)
private def l1s:Seeds →+* E:=
 (algebraMap B E).comp ((Polynomial.mapRingHom (algebraMap Seeds SeedField)).comp l1p)
private def lWh:SeedField →+* E:=
 IsFractionRing.lift (g:=l1s) ((IsFractionRing.injective B E).comp
  ((Polynomial.map_injective _ (IsFractionRing.injective Seeds SeedField)).comp
   l1q))
private theorem lWj(c:FX):
  lWh (algebraMap FX SeedField c)=RatFunc.C (algebraMap FX SeedField c):=by
 change lWh (algebraMap Seeds SeedField (C c))=_
 rw[lWh,IsFractionRing.lift_algebraMap]
 simp[l1s,l1p,RatFunc.algebraMap_C]
 rfl
private theorem l1o:lWh (dIt 0)=cutSeed₀:=by
 rw[dIt,lWh,IsFractionRing.lift_algebraMap]
 simp[l1s,l1p,cutSeed₀,dIt,RatFunc.algebraMap_C,
  RatFunc.algebraMap_X]
private theorem l1n:lWh (dIt 1)=RatFunc.X:=by
 rw[dIt,lWh,IsFractionRing.lift_algebraMap]
 simp[l1s,l1p,RatFunc.algebraMap_X]
private def lZW:dJB →+* D:=(MvPolynomial.map lWh).comp lFP
private def lZB:lQY →+* D:=
 eval₂Hom (C.comp RatFunc.C) ![C cutSeed₀,C RatFunc.X,MvPolynomial.X 0,MvPolynomial.X 1]
private theorem lZC:lZB.comp lWd=lZW:=by
 apply MvPolynomial.ringHom_ext
 · intro c
   simp[lZB,lWd,lZW,lFP,lWj]
 · intro i
   fin_cases i<;>simp[lZB,lWd,lZW,lFP,
    l1o,l1n]
private theorem lZD:lZB (lF8 0 1)=0:=by
 simp[lZB,lF8,cutSeed₀,map_sub,map_mul,map_add,sub_add_cancel]
private abbrev lZO(I:Ideal dJB):Ideal D:=I.map lZW
private abbrev CutRing(I:Ideal dJB):=D ⧸ lZO I
private abbrev F(I:Ideal dJB):=dHq SeedField (dJM I) (lWk I 1)
private local instance l0B (I:Ideal dJB):Algebra B (dJM I):=
 (Polynomial.aeval (lWk I 1):B →ₐ[SeedField] dJM I).toRingHom.toAlgebra
private local instance l1B (I:Ideal dJB):Algebra B (CutRing I):=
 Algebra.compHom (CutRing I) (algebraMap B E)
private local instance l1C (I:Ideal dJB):
  @IsScalarTower B E (CutRing I) (show Algebra B E from inferInstance).toSMul
   (show Algebra E (CutRing I) from inferInstance).toSMul (l1B I).toSMul:=
 IsScalarTower.of_algebraMap_eq' rfl
private def toCutRing(I:Ideal dJB):dJM I →+* CutRing I:=
 Ideal.Quotient.lift (lWr I) ((Ideal.Quotient.mk (lZO I)).comp lZB) <| by
  change lWr I≤RingHom.ker _
  apply sup_le
  · rw[Ideal.map_le_iff_le_comap]
    intro a ha
    change Ideal.Quotient.mk (lZO I) ((lZB.comp lWd) a)=0
    rw[RingHom.congr_fun lZC a]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha)
  · rw[Ideal.span_singleton_le_iff_mem]
    change Ideal.Quotient.mk (lZO I) (lZB (lF8 0 1))=0
    rw[lZD,map_zero]
private theorem toCutRing_mk(I:Ideal dJB)(p:lQY):
  toCutRing I (Ideal.Quotient.mk (lWr I) p)=Ideal.Quotient.mk (lZO I) (lZB p):=
 rfl
private def toCutRingAlg(I:Ideal dJB):dJM I →ₐ[B] CutRing I:=
 { toCutRing I with
   commutes':=by
    have h:(toCutRing I).comp (algebraMap B (dJM I))=algebraMap B (CutRing I):=by
     apply Polynomial.ringHom_ext
     · intro c
       change toCutRing I (Polynomial.aeval (lWk I 1) (Polynomial.C c)) =
        algebraMap E (CutRing I) (algebraMap B E (Polynomial.C c))
       rw[Polynomial.aeval_C,RatFunc.algebraMap_C]
       change toCutRing I (Ideal.Quotient.mk (lWr I) (C c))=_
       rw[toCutRing_mk]
       simp only[lZB,eval₂Hom_C,RingHom.comp_apply]
       rfl
     · change toCutRing I (Polynomial.aeval (lWk I 1) Polynomial.X) =
        algebraMap E (CutRing I) (algebraMap B E Polynomial.X)
       rw[Polynomial.aeval_X,RatFunc.algebraMap_X,lWk,toCutRing_mk]
       simp only[lZB,eval₂Hom_X']
       rfl
    exact RingHom.congr_fun h }
private def toCut(I:Ideal dJB):F I →ₐ[E] CutRing I:=
 AlgHom.liftEquiv B E (dJM I) (CutRing I) (toCutRingAlg I)
private def inc(I:Ideal dJB):lQY →+* F I:=
 (Algebra.TensorProduct.includeRight (R:=B) (A:=E) (B:=dJM I)).toRingHom.comp
  (Ideal.Quotient.mk (lWr I))
private theorem l0e(I:Ideal dJB)(p:lQY)(hp:p∈lWr I):
  inc I p=0:=by
 let right:=Algebra.TensorProduct.includeRight (R:=B) (A:=E) (B:=dJM I)
 change right (Ideal.Quotient.mk (lWr I) p)=0
 rw[Ideal.Quotient.eq_zero_iff_mem.mpr hp,map_zero]
private theorem l0d(I:Ideal dJB)(c:SeedField):
  inc I (C c)=algebraMap E (F I) (RatFunc.C c):=by
 let right:=Algebra.TensorProduct.includeRight (R:=B) (A:=E) (B:=dJM I)
 have h:=right.commutes (Polynomial.C c)
 change right (Polynomial.aeval (lWk I 1) (Polynomial.C c)) =
  algebraMap E (F I) (algebraMap B E (Polynomial.C c)) at h
 rw[Polynomial.aeval_C,RatFunc.algebraMap_C] at h
 exact h
private theorem inc_X₁(I:Ideal dJB):inc I (MvPolynomial.X 1)=algebraMap E (F I) RatFunc.X:=by
 let right:=Algebra.TensorProduct.includeRight (R:=B) (A:=E) (B:=dJM I)
 have h:=right.commutes (Polynomial.X:B)
 change right (Polynomial.aeval (lWk I 1) Polynomial.X) =
  algebraMap E (F I) (algebraMap B E Polynomial.X) at h
 rw[Polynomial.aeval_X,RatFunc.algebraMap_X] at h
 exact h
private theorem inc_X₀(I:Ideal dJB):inc I (MvPolynomial.X 0)=algebraMap E (F I) cutSeed₀:=by
 have hle:Ideal.span {lF8 0 1}≤lWr I:=le_sup_right
 have h:=l0e I (lF8 0 1) (hle (Ideal.subset_span (by simp)))
 simp only[lF8,map_sub,map_add,map_mul,l0d,inc_X₁] at h
 rw[cutSeed₀,map_sub,map_mul,eq_sub_iff_add_eq, ←sub_eq_zero]
 exact h
private def lTk(I:Ideal dJB):D →ₐ[E] F I:=
 aeval ![inc I (MvPolynomial.X 2),inc I (MvPolynomial.X 3)]
private theorem l0k(I:Ideal dJB):
  (lTk I).toRingHom.comp lZB=inc I:=by
 apply MvPolynomial.ringHom_ext
 · intro c
   simp[lZB,lTk,l0d]
 · intro i
   fin_cases i <;>
    simp[lZB,lTk,inc_X₀,inc_X₁]
private def lZU(I:Ideal dJB):CutRing I →ₐ[E] F I:=
 { Ideal.Quotient.lift (lZO I) (lTk I).toRingHom (by
    change I.map lZW≤RingHom.ker (lTk I).toRingHom
    rw[Ideal.map_le_iff_le_comap]
    intro p hp
    change lTk I (lZW p)=0
    rw[←RingHom.congr_fun lZC p]
    change ((lTk I).toRingHom.comp lZB) (lWd p)=0
    rw[l0k]
    have hle:I.map lWd≤lWr I:=le_sup_left
    exact l0e I (lWd p) (hle (Ideal.mem_map_of_mem _ hp))) with
   commutes':=fun c=>(lTk I).commutes c }
private theorem lZV(I:Ideal dJB)(p:D):
  lZU I (Ideal.Quotient.mk (lZO I) p)=lTk I p:=
 rfl
private theorem toCut_inc(I:Ideal dJB)(p:lQY):
  toCut I (inc I p)=Ideal.Quotient.mk (lZO I) (lZB p):=by
 have h:=AlgHom.congr_fun
  ((AlgHom.liftEquiv B E (dJM I) (CutRing I)).left_inv (toCutRingAlg I))
  (Ideal.Quotient.mk (lWr I) p)
 exact h.trans (toCutRing_mk I p)
private def lSr(I:Ideal dJB):F I ≃ₐ[E] CutRing I:=
 AlgEquiv.ofAlgHom (toCut I) (lZU I) (by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro j
  fin_cases j <;>
   simp[lZV,lTk,toCut_inc,lZB]) (by
  apply AlgHom.coe_ringHom_injective
  apply Algebra.TensorProduct.ringHom_ext (R:=B) (A:=E) (B:=dJM I)
  · apply RingHom.ext
    intro c
    exact((lZU I).comp (toCut I)).commutes c
  · apply Ideal.Quotient.ringHom_ext
    apply RingHom.ext
    intro p
    change lZU I (toCut I (inc I p))=inc I p
    rw[toCut_inc,lZV]
    exact RingHom.congr_fun (l0k I) p)
theorem proof:lQk.c1:=by
 intro I
 let:Algebra SeedField E:=lWh.toAlgebra
 let e:E ⊗[SeedField] lE1 I ≃ₐ[E] CutRing I:=
  (lZa.l07 (E:=E) (I.map lFP)).trans
   (Ideal.quotientEquivAlgOfEq E (Ideal.map_map _ _))
 exact(lSr I).toLinearEquiv.finrank_eq.trans
  (e.toLinearEquiv.finrank_eq.symm.trans Module.finrank_baseChange)
end
end lY0
end
section
set_option maxHeartbeats 1100000
namespace lY1
noncomputable section
open lQj (lP0 lQS lRZ lTO)
open lY6 (lZe l0l l0D)
open lY7 (c1 c2 c3 c4 c5 lYU lx5 lZL l0L l1M l0F)
open lYi (lYf lVn)
open scoped BigOperators Polynomial RatFunc WithZero
attribute [local instance] Polynomial.algebra
section Degrees
variable{k F:Type} [Field k][Field F][Algebra k F]
private theorem lZH(a:F):
  lQj.lSL k F a=lY6.lSL k a:=by
 classical
 by_cases h:IsAlgebraic k a <;>
  simp[lQj.lSL,lY6.lSL,Transcendental,h]
private theorem l1t(ell:ℕ)[CharP k ell](a:F)
  (hpos:0<lQj.lSL k F a)
  (hsmall:lQj.lSL k F a<ell):
  lZe k a:=by
 classical
 have htr:Transcendental k a:=by
  by_contra h
  simp[lQj.lSL,h] at hpos
 rw[lQj.lSL,ite_eq_left htr] at hpos hsmall
 let E:=IntermediateField.adjoin k ({a}:Set F)
 let:FiniteDimensional E F:=Module.finite_of_finrank_pos hpos
 let:CharP E ell:=charP_of_injective_ringHom (algebraMap k E).injective ell
 have hell:0<ell:=hpos.trans hsmall
 let:Fact ell.Prime:=⟨(CharP.char_is_prime_or_zero E ell).resolve_right hell.ne'⟩
 refine⟨htr,inferInstanceAs (FiniteDimensional E F), ?_⟩
 obtain⟨n,hn⟩:=finInsepDegree_eq_pow E F ell
 apply(isSeparable_iff_finInsepDegree_eq_one E F).mpr
 cases n with
 | zero=>simpa using hn
 | succ n=>
  have hle:ell≤ell^(n+1):=by
   rw[pow_succ']
   exact Nat.le_mul_of_pos_right _ (pow_pos hell _)
  have hdvd:ell^(n+1)∣Module.finrank E F:=by
   rw[←hn, ←Field.finSepDegree_mul_finInsepDegree E F]
   exact dvd_mul_left _ _
  exact(not_lt_of_ge (hle.trans (Nat.le_of_dvd hpos hdvd)) hsmall).elim
private theorem l1K:Monotone (fun a:ℤᵐ⁰=>(WithZero.log a).toNat):=by
 intro a b hab
 by_cases ha:a=0
 · simp[ha]
 · exact Int.toNat_le_toNat ((WithZero.log_le_log ha
    (ne_of_gt ((WithZero.pos_iff_ne_zero.mpr ha).trans_le hab))).mpr hab)
private theorem l0Q(p:lYf k F)(a b:F):
  lVn p.value (a+b)≤ max (lVn p.value a) (lVn p.value b):=by
 unfold lVn
 exact(l1K (p.value.map_add a b)).trans l1K.map_max.le
private theorem aID(p:lYf k F)(a b:F):
  lVn p.value (a*b)≤lVn p.value a+lVn p.value b:=by
 unfold lVn
 obtain rfl | ha:=eq_or_ne a 0
 · simp
 obtain rfl | hb:=eq_or_ne b 0
 · simp
 rw[map_mul,WithZero.log_mul (by simpa using ha) (by simpa using hb)]
 omega
private theorem l0U(p:lYf k F)(c:k):
  lVn p.value (algebraMap k F c)=0:=by
 obtain rfl | hc:=eq_or_ne c 0
 · simp[lVn]
 · simp[lVn,p.lYD c hc]
private theorem l0S(p:lYf k F){a:F}(ha:p.value a≤1):
  lVn p.value a=0:=
 Nat.eq_zero_of_le_zero (by simpa[lVn] using l1K ha)
private theorem l0W(h1:c1)(h2:c2)(t:F)
  (ht:lZe k t)(a:F):
  (fun p:lYf k F=>lVn p.value a).HasFiniteSupport ∧
   (∀p:lYf k F,lVn p.value a≠0→FiniteDimensional k (lx5 p)) ∧
   l1M (k:=k) a=lY6.lSL k a:=by
 by_cases ha:IsAlgebraic k a
 · have hp (p:lYf k F):lVn p.value a=0:=by
    let:p.value.IsTrivialOn k:=⟨p.lYD⟩
    obtain rfl | hne:=eq_or_ne a 0
    · simp[lVn]
    · have hv:p.value a=1:=by
       by_contra h
       exact(Valuation.transcendental_of_ne_one k a hne h) ha
      simp[lVn,hv]
   refine⟨?_,fun p h=>(h (hp p)).elim, ?_⟩
   · simp[Function.HasFiniteSupport,Function.support,hp]
   · simp[l1M,lY6.lSL,ha,hp]
 · obtain⟨hfinite,hchart⟩:=h1 k F t a ht ha
   exact h2 k F a ha hfinite hchart
private theorem l1k(h1:c1)(h2:c2)(t:F)
  (ht:lZe k t)(p:lYf k F):
  FiniteDimensional k (lx5 p):=by
 obtain⟨a,ha⟩:=p.normalized (WithZero.exp 1)
 exact(l0W h1 h2 t ht a).2.1 p (by simp[lVn,ha])
end Degrees
section Pencil
variable{k F:Type} [Field k][Field F][Algebra k F]
private theorem l0E:
  l0D k (F:=F)=(inferInstance:Algebra (RatFunc k) (RatFunc F)):=by
 apply Algebra.algebra_ext
 intro f
 have hpoly (P:(Polynomial k)):
   @algebraMap (RatFunc k) (RatFunc F) _ _ (l0D k (F:=F))
    (algebraMap (Polynomial k) (RatFunc k) P) =
   algebraMap (RatFunc k) (RatFunc F) (algebraMap (Polynomial k) (RatFunc k) P):=by
  rw[l0F, ←IsScalarTower.algebraMap_apply (Polynomial k) (RatFunc k)
   (RatFunc F),IsScalarTower.algebraMap_apply (Polynomial k) (Polynomial F) (RatFunc F)]
  rfl
 induction f using RatFunc.induction_on with
 | _ P Q hQ=>
  change @algebraMap (RatFunc k) (RatFunc F) _ _ (l0D k (F:=F)) _ =
   algebraMap (RatFunc k) (RatFunc F) _
  rw[map_div₀,map_div₀,hpoly,hpoly]
private theorem l0o{A:Type} [CommRing A][IsDomain A][Algebra k A](y v:A):
  lTO k A y v =
   l0l k (algebraMap A (FractionRing A) y) (algebraMap A (FractionRing A) v):=by
 unfold lTO l0l
 rw[l0E]
 exact lZH _
local instance:Algebra (RatFunc k) (RatFunc F):=l0D k (F:=F)
private theorem lZ6{p:lYf k F}{q:lYf (RatFunc k) (RatFunc F)}
  (h:lYU p q)(a:F):q.value (RatFunc.C a)=p.value a:=by
 obtain rfl | ha:=eq_or_ne a 0
 · simp
 · simpa[Polynomial.support_C ha] using h (Polynomial.C a)
private theorem l0M{p q:lYf k F}(h:p.value=q.value):p=q:=by
 cases p
 cases q
 cases h
 rfl
private theorem lZ8{p:lYf k F}{q r:lYf (RatFunc k) (RatFunc F)}
  (hq:lYU p q)(hr:lYU p r):q=r:=by
 apply l0M
 apply Valuation.ext
 intro a
 induction a using RatFunc.induction_on with
 | _ P Q hQ=>rw[q.value.map_div,r.value.map_div,hq P,hq Q,hr P,hr Q]
private def a6w(y v:F):RatFunc F:=RatFunc.C y+RatFunc.X*RatFunc.C v
private theorem lZ7{p:lYf k F}{q:lYf (RatFunc k) (RatFunc F)}
  (h:lYU p q)(y v:F):
  lVn q.value (a6w y v)=max (lVn p.value y) (lVn p.value v):=by
 let P:(Polynomial F):=Polynomial.C y+Polynomial.X*Polynomial.C v
 have hP:algebraMap (Polynomial F) (RatFunc F) P=a6w y v:=by
  simp only[P,a6w,map_add,map_mul,RatFunc.algebraMap_C,RatFunc.algebraMap_X]
 have hc0:P.coeff 0=y:=by simp[P]
 have hc1:P.coeff 1=v:=by simp[P]
 have hrest (i:ℕ) (hi:2≤ i):P.coeff i=0:=by
  obtain⟨j,rfl⟩:=Nat.exists_eq_add_of_le hi
  simp[P,add_comm]
 have hmax:P.support.sup (fun i=>p.value (P.coeff i))=max (p.value y) (p.value v):=by
  apply le_antisymm
  · apply Finset.sup_le
    intro i hi
    by_cases h0:i=0
    · simp[h0,hc0]
    by_cases h1:i=1
    · simp[h1,hc1]
    · simp[hrest i (by omega)]
  · apply max_le
    · by_cases hy:y=0
      · simp[hy]
      · exact hc0 ▸ (Finset.le_sup (f:=fun i=>p.value (P.coeff i))
         (Polynomial.mem_support_iff.mpr (hc0.symm ▸ hy)))
    · by_cases hv:v=0
      · simp[hv]
      · exact hc1 ▸ (Finset.le_sup (f:=fun i=>p.value (P.coeff i))
         (Polynomial.mem_support_iff.mpr (hc1.symm ▸ hv)))
 unfold lVn
 rw[←hP,h P,hmax,l1K.map_max]
private theorem l0I(h1:c1)(h2:c2)(h3:c3)(h4:c4)(h5:c5)
  (t:F)(ht:lZe k t)(y v:F):
  (∑ᶠ p:lYf k F,l0L p*max (lVn p.value y) (lVn p.value v)) =
   l0l k y v:=by
 classical
 let lift (p:lYf k F):=(lZL p).choose
 have hlift (p:lYf k F):lYU p (lift p):=(lZL p).choose_spec
 have hinj:Function.Injective lift:=by
  intro p r he
  apply l0M
  apply Valuation.ext
  intro a
  rw[←lZ6 (hlift p), ←lZ6 (hlift r),he]
 let g (q:lYf (RatFunc k) (RatFunc F)):=l0L q*lVn q.value (a6w y v)
 have hoff (q:lYf (RatFunc k) (RatFunc F)) (hq:q∉Set.range lift):g q=0:=by
  rcases h5 k F (l1k h1 h2 t ht) q with htriv | ⟨p,hp⟩
  · have hX:q.value (RatFunc.X:RatFunc F)=1:=by
     have halg:algebraMap (RatFunc k) (RatFunc F) RatFunc.X=RatFunc.X:=by
      simpa only[Polynomial.map_X,RatFunc.algebraMap_X] using
       (l0F (k:=k) (F:=F) Polynomial.X)
     rw[←halg]
     exact q.lYD _ RatFunc.X_ne_zero
    have hle:q.value (a6w y v)≤1:=by
     unfold a6w
     apply(q.value.map_add _ _).trans
     rw[map_mul,hX,one_mul]
     exact max_le (htriv y) (htriv v)
    simp[g,l0S q hle]
  · exact(hq ⟨p,lZ8 (hlift p) hp⟩).elim
 have hsupp:Function.support g⊆Set.range lift:=by
  intro q hq
  by_contra h
  exact hq (hoff q h)
 have hsum:(∑ᶠ q,g q)= ∑ᶠ q∈Set.range lift,g q:=by
  rw[←finsum_mem_support g]
  apply finsum_mem_inter_support_eq'
  intro q hq
  simp[hq,hsupp hq]
 calc
  _= ∑ᶠ p,g (lift p):=by
   apply finsum_congr
   intro p
   simp only[g,lZ7 (hlift p),h4 k F p (l1k h1 h2 t ht p) _ (hlift p)]
  _= ∑ᶠ q∈Set.range lift,g q:=(finsum_mem_range hinj).symm
  _=l1M (k:=RatFunc k) (a6w y v):=hsum.symm
  _=l0l k y v:=(l0W h1 h2 _ (h3 k F t ht) _).2.2
end Pencil
theorem l0y(h1:c1)(h2:c2)(h3:c3)(h4:c4)(h5:c5):
  lQj.c3:=by
 classical
 intro ell k A _ _ _ _ _ hfinite _ x y v hx hsmall
 let F:=FractionRing A
 let f:A →+* F:=algebraMap A F
 let t:=f x
 have ht:lZe k t:=l1t ell t hx hsmall
 have hdegree (a:A):=l0W h1 h2 t ht (f a)
 let order (p:lYf k F) (a:A):=lVn p.value (f a)
 obtain⟨generators,hgen⟩:=hfinite.out
 let S:=generators.biUnion (fun a=>(hdegree a).1.toFinset)
 have hz (p:lYf k F) (hp:p∉S) (a:A):order p a=0:=by
  have ha:a∈Algebra.adjoin k (↑generators:Set A):=by
   rw[hgen]
   trivial
  induction ha using Algebra.adjoin_induction with
  | mem b hb=>
   have h:p∉(hdegree b).1.toFinset:=fun h=>
    hp (Finset.mem_biUnion.mpr ⟨b,hb,h⟩)
   simpa[order,Function.mem_support] using h
  | algebraMap c=>
   simpa[order,f,IsScalarTower.algebraMap_apply k A F] using l0U (F:=F) p c
  | add a b _ _ ha hb=>
   have hab:order p (a+b)≤ max (order p a) (order p b):=by
    simpa only[order,map_add] using l0Q p (f a) (f b)
   exact Nat.eq_zero_of_le_zero (by simpa[ha,hb] using hab)
  | mul a b _ _ ha hb=>
   have hab:order p (a*b)≤order p a+order p b:=by
    simpa only[order,map_mul] using aID p (f a) (f b)
   exact Nat.eq_zero_of_le_zero (by simpa[ha,hb] using hab)
 let e:=S.equivFin.symm
 have hsum (g:lYf k F→ℕ) (hg:∀p∉S,g p=0):
   (∑i,g (e i))= ∑ᶠ p,g p:=by
  rw[e.sum_comp (fun p:S=>g p),Finset.sum_coe_sort]
  exact(finsum_eq_finsetSum_of_support_subset _ (fun p hp=>by
   by_contra h
   exact hp (hg p h))).symm
 let orders (p:lYf k F):lQS k A:=
  { order:=order p
    constant:=fun c=>by
     simpa[order,f,IsScalarTower.algebraMap_apply k A F] using l0U (F:=F) p c
    add_le:=fun a b=>by simpa only[order,map_add] using l0Q p (f a) (f b)
    mul_le:=fun a b=>by simpa only[order,map_mul] using aID p (f a) (f b) }
 refine⟨{
  count:=S.card
  place:=fun i=>orders (e i)
  residueDegree:=fun i=>l0L (e i:lYf k F)
  degree_eq:=fun a=> ?_
  aij:= ?_ }⟩
 · change lRZ k A a= ∑i,order (e i) a*l0L (e i:lYf k F)
   calc
    _=l1M (k:=k) (f a):=by
     exact(lZH (f a)).trans (hdegree a).2.2.symm
    _= ∑i,l0L (e i:lYf k F)*order (e i) a:=
     (hsum (fun p=>l0L p*order p a) (fun p hp=>by
      rw[hz p hp a,Nat.mul_zero])).symm
    _=_:=Finset.sum_congr rfl (fun _ _=>Nat.mul_comm _ _)
 · change lTO k A y v =
    ∑i,max (order (e i) y) (order (e i) v)*l0L (e i:lYf k F)
   calc
    _= ∑ᶠ p:lYf k F,l0L p*max (order p y) (order p v):=
     (l0o y v).trans (l0I h1 h2 h3 h4 h5 t ht (f y) (f v)).symm
    _= ∑i,l0L (e i:lYf k F)*max (order (e i) y) (order (e i) v):=
     (hsum (fun p=>l0L p*max (order p y) (order p v))
      (fun p hp=>by rw[hz p hp y,hz p hp v,max_self,Nat.mul_zero])).symm
    _=_:=Finset.sum_congr rfl (fun _ _=>Nat.mul_comm _ _)
end
end lY1
end
section
namespace lY9
noncomputable section
open lYi (lYf)
open lY6 (l0D)
open lY7
open Polynomial
open scoped Polynomial WithZero
attribute [local instance] Polynomial.algebra
open scoped RatFunc in
private theorem lZR{K E G:Type}
  [Field K][Field E][Field G][Algebra K E][Algebra (RatFunc K) G]
  [FiniteDimensional K E](f:RatFunc E →+* G)(hf:Function.Surjective f)
  (h:∀P:(Polynomial K),f (algebraMap (Polynomial E) (RatFunc E) (P.map (algebraMap K E))) =
   algebraMap (RatFunc K) G (algebraMap (Polynomial K) (RatFunc K) P)):
  Module.finrank (RatFunc K) G=Module.finrank K E:=by
 have hP (P:(Polynomial K)):
   f (algebraMap (RatFunc K) (RatFunc E) (algebraMap (Polynomial K) (RatFunc K) P)) =
    algebraMap (RatFunc K) G (algebraMap (Polynomial K) (RatFunc K) P):=by
  rw[←IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (RatFunc E),
   IsScalarTower.algebraMap_apply (Polynomial K) (Polynomial E) (RatFunc E)]
  exact h P
 have hcomm (a:RatFunc K):
   f (algebraMap (RatFunc K) (RatFunc E) a)=algebraMap (RatFunc K) G a:=by
  induction a using RatFunc.induction_on with
  | _ P Q _=>simp only[map_div₀,hP]
 let e:RatFunc E →ₐ[RatFunc K] G:={ f with commutes':=hcomm }
 let E':=AlgEquiv.ofBijective e ⟨f.injective,hf⟩
 exact E'.toLinearEquiv.finrank_eq.symm.trans (RatFunc.finrank_ratFunc_ratFunc K E)
variable{k F:Type} [Field k][Field F][Algebra k F]
variable{p:lYf k F}
local notation "Oₚ" => p.value.valuationSubring
local notation "ι" => p.value.valuationSubring.toSubring.subtype
local notation "j" => algebraMap (Polynomial F) (RatFunc F)
section ResidueMap
variable[Algebra (RatFunc k) (RatFunc F)]
variable{q:lYf (RatFunc k) (RatFunc F)}
local notation "O_q" => q.value.valuationSubring
private theorem lZ5(h:lYU p q)(a:F):
  q.value (RatFunc.C a)=p.value a:=by
 obtain rfl | ha:=eq_or_ne a 0
 · simp
 · simpa[Polynomial.support_C ha] using h (Polynomial.C a)
private theorem l0i(h:lYU p q)(P:(Polynomial F)):
  q.value (j P)≤1↔ ∀n,p.value (P.coeff n)≤1:=by
 rw[h P,Finset.sup_le_iff]
 refine⟨fun hP n=> ?_,fun hP n _=>hP n⟩
 by_cases hn:P.coeff n=0
 · simp[hn]
 · exact hP n (Polynomial.mem_support_iff.mpr hn)
private theorem small_iff(h:lYU p q)(P:(Polynomial F)):
  q.value (j P)<1↔ ∀n,p.value (P.coeff n)<1:=by
 rw[h P,Finset.sup_lt_iff (show(⊥ : ℤᵐ⁰)<1 from zero_lt_one)]
 refine⟨fun hP n=> ?_,fun hP n _=>hP n⟩
 by_cases hn:P.coeff n=0
 · simp[hn]
 · exact hP n (Polynomial.mem_support_iff.mpr hn)
private def l0f(h:lYU p q):(Polynomial Oₚ) →+* O_q:=
 ((j).comp (Polynomial.mapRingHom ι)).codRestrict (O_q).toSubring
  (fun P=>by
   change q.value (j (P.map ι))≤1
   apply(l0i h _).mpr
   intro n
   rw[Polynomial.coeff_map]
   exact(P.coeff n).property)
private theorem l0h(h:lYU p q)(P:(Polynomial Oₚ)):
  (l0f h P:RatFunc F)=j (P.map ι):=rfl
private theorem l1l(h:lYU p q)(P:(Polynomial Oₚ)):
  IsLocalRing.residue O_q (l0f h P)=0↔
   P.map (IsLocalRing.residue Oₚ)=0:=by
 rw[IsLocalRing.residue_eq_zero_iff,q.value.mem_maximalIdeal_iff,
  l0h,small_iff h,Polynomial.ext_iff]
 simp only[Polynomial.coeff_map,Polynomial.coeff_zero,IsLocalRing.residue_eq_zero_iff,
  p.value.mem_maximalIdeal_iff]
 rfl
private def l1b(h:lYU p q):lx5 p →+* lx5 q:=
 Ideal.Quotient.lift (IsLocalRing.maximalIdeal Oₚ)
  ((IsLocalRing.residue O_q).comp ((l0f h).comp Polynomial.C))
  (fun a ha=>by
   change IsLocalRing.residue O_q (l0f h (Polynomial.C a))=0
   apply(l1l h _).mpr
   rw[Polynomial.map_C,(IsLocalRing.residue_eq_zero_iff a).mpr ha,Polynomial.C_0])
private theorem l1c(h:lYU p q)(a:Oₚ):
  l1b h (IsLocalRing.residue Oₚ a) =
   IsLocalRing.residue O_q (l0f h (Polynomial.C a)):=rfl
private def l1d(h:lYU p q):(Polynomial (lx5 p)) →+* lx5 q:=
 Polynomial.eval₂RingHom (l1b h)
  (IsLocalRing.residue O_q (l0f h Polynomial.X))
private theorem l1e(h:lYU p q)(P:(Polynomial Oₚ)):
  l1d h (P.map (IsLocalRing.residue Oₚ)) =
   IsLocalRing.residue O_q (l0f h P):=by
 have heq:(l1d h).comp (Polynomial.mapRingHom (IsLocalRing.residue Oₚ)) =
   (IsLocalRing.residue O_q).comp (l0f h):=by
  apply Polynomial.ringHom_ext
  · intro a
    simp only[RingHom.comp_apply,Polynomial.coe_mapRingHom,Polynomial.map_C,
     l1d,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C]
    exact l1c h a
  · simp[l1d]
 exact RingHom.congr_fun heq P
private theorem l1f(h:lYU p q):
  Function.Injective (l1d h):=by
 apply(injective_iff_map_eq_zero (l1d h)).mpr
 intro P hP
 obtain⟨P,rfl⟩:=Polynomial.map_surjective (IsLocalRing.residue Oₚ)
  IsLocalRing.residue_surjective P
 rw[l1e] at hP
 exact(l1l h P).mp hP
private def l1g(h:lYU p q):RatFunc (lx5 p) →+* lx5 q:=
 IsFractionRing.lift (l1f h)
private theorem l1i(h:lYU p q)(P:(Polynomial Oₚ)):
  l1g h
   (algebraMap (Polynomial (lx5 p)) (RatFunc (lx5 p))
    (P.map (IsLocalRing.residue Oₚ))) =
   IsLocalRing.residue O_q (l0f h P):=
 (IsFractionRing.lift_algebraMap (l1f h) _).trans
  (l1e h P)
private theorem l0g(h:lYU p q){P:(Polynomial F)}
  (hP:q.value (j P)≤1):
  ∃A:(Polynomial Oₚ),(l0f h A:RatFunc F)=j P:=by
 have hrange:P∈(Polynomial.mapRingHom ι).range:=by
  apply(Polynomial.mem_map_range _).mpr
  intro n
  exact⟨⟨P.coeff n,(l0i h P).mp hP n⟩,rfl⟩
 obtain⟨A,hA⟩:=hrange
 exact⟨A,congrArg j hA⟩
private theorem l1j(h:lYU p q):
  Function.Surjective (l1g h):=by
 intro z
 obtain⟨z,rfl⟩:=IsLocalRing.residue_surjective z
 obtain⟨P,Q,hQ,hz⟩:∃P Q:(Polynomial F),Q≠0∧(z:RatFunc F)=j P/j Q:=by
  induction (z:RatFunc F) using RatFunc.induction_on with
  | _ P Q hQ=>exact⟨P,Q,hQ,rfl⟩
 have hjQ:j Q≠0:=RatFunc.algebraMap_ne_zero hQ
 have hvQ:q.value (j Q)≠0:=q.value.zero_iff.not.mpr hjQ
 obtain⟨a,ha⟩:=p.normalized (q.value (j Q))
 let D:(Polynomial F):=Polynomial.C a⁻¹
 have hvD:q.value (j D)=(q.value (j Q))⁻¹:=by
  rw[show j D=RatFunc.C a⁻¹ from RatFunc.algebraMap_C _,lZ5 h,map_inv₀,ha]
 have hQ':q.value (j (D*Q))=1:=by
  rw[map_mul,map_mul,hvD,inv_mul_cancel₀ hvQ]
 have hprod:(z:RatFunc F)*j (D*Q)=j (D*P):=by
  rw[map_mul,map_mul,mul_left_comm,(eq_div_iff hjQ).mp hz]
 have hP':q.value (j (D*P))≤1:=by
  rw[←hprod,map_mul,hQ',mul_one]
  exact z.property
 obtain⟨A,hA⟩:=l0g h hP'
 obtain⟨B,hB⟩:=l0g h hQ'.le
 have hmul:z*l0f h B=l0f h A:=by
  apply Subtype.ext
  change (z:RatFunc F)*(l0f h B:RatFunc F)=_
  rw[hA,hB,hprod]
 have hden:IsLocalRing.residue O_q (l0f h B)≠0:=by
  rw[ne_eq,IsLocalRing.residue_eq_zero_iff,q.value.mem_maximalIdeal_iff,hB,hQ']
  exact lt_irrefl 1
 refine⟨algebraMap (Polynomial (lx5 p)) (RatFunc (lx5 p))
   (A.map (IsLocalRing.residue Oₚ)) /
  algebraMap (Polynomial (lx5 p)) (RatFunc (lx5 p))
   (B.map (IsLocalRing.residue Oₚ)), ?_⟩
 rw[map_div₀,l1i,l1i,div_eq_iff hden]
 exact(congrArg (IsLocalRing.residue O_q) hmul).symm.trans (map_mul _ _ _)
end ResidueMap
private theorem l1h(P:(Polynomial k)):
  letI:=l0D k (F:=F)
  ∀(q:lYf (RatFunc k) (RatFunc F)) (h:lYU p q),
   l1g h (algebraMap (Polynomial (lx5 p)) (RatFunc (lx5 p))
    (P.map (algebraMap k (lx5 p)))) =
    algebraMap (RatFunc k) (lx5 q) (algebraMap (Polynomial k) (RatFunc k) P):=by
 let:=l0D k (F:=F)
 intro q h
 have hred:P.map (algebraMap k (lx5 p)) =
   (P.map (l0J p)).map (IsLocalRing.residue Oₚ):=
  (Polynomial.map_map _ _ _).symm
 rw[hred,l1i]
 change IsLocalRing.residue q.value.valuationSubring
  (l0f h (P.map (l0J p))) =
  IsLocalRing.residue q.value.valuationSubring
   (l0J q (algebraMap (Polynomial k) (RatFunc k) P))
 congr 1
 apply Subtype.ext
 change j ((P.map (l0J p)).map ι) =
  algebraMap (RatFunc k) (RatFunc F) (algebraMap (Polynomial k) (RatFunc k) P)
 rw[Polynomial.map_map,l0F]
 rfl
theorem proof:lY7.c4:=by
 intro k F _ _ _ p hp
 let:FiniteDimensional k (lx5 p):=hp
 let:=l0D k (F:=F)
 change ∀q:lYf (RatFunc k) (RatFunc F),lYU p q →
  l0L q=l0L p
 intro q h
 exact lZR (l1g h) (l1j h)
  (fun P=>l1h P q h)
end
end lY9
end
end
namespace kXa
section
open IntermediateField
open lY7 (lZk)
open scoped Polynomial algebraAdjoinAdjoin
variable{k F:Type} [Field k][Field F][Algebra k F]
theorem lSB{t x:F}(ht:Transcendental k t)
  (hfin:Module.Finite (IntermediateField.adjoin k {t}) F)
  (hx:Transcendental k x):Module.Finite (IntermediateField.adjoin k {x}) F:=by
 let:=hfin
 have ht':IsAlgebraic (IntermediateField.adjoin k {x}) t:=
  isAlgebraic_adjoin_iff.mpr (.adjoin_singleton ht hx
   (isAlgebraic_adjoin_iff.mp (Algebra.IsAlgebraic.isAlgebraic x)))
 let Kxt:=restrictScalars k (IntermediateField.adjoin (IntermediateField.adjoin k {x}) {t})
 let Ktx:=restrictScalars k (IntermediateField.adjoin (IntermediateField.adjoin k {t}) {x})
 let:Algebra (IntermediateField.adjoin k {x}) Kxt:=
  (IntermediateField.adjoin (IntermediateField.adjoin k {x}) {t}).algebra
 let:Module (IntermediateField.adjoin k {x}) Kxt:=Algebra.toModule
 let:SMul (IntermediateField.adjoin k {x}) Kxt:=Algebra.toSMul
 let:Algebra (IntermediateField.adjoin k {t}) Ktx:=
  (IntermediateField.adjoin (IntermediateField.adjoin k {t}) {x}).algebra
 let:Module (IntermediateField.adjoin k {t}) Ktx:=Algebra.toModule
 let:SMul (IntermediateField.adjoin k {t}) Ktx:=Algebra.toSMul
 have:Module.Finite (IntermediateField.adjoin k {x}) Kxt:=
  IntermediateField.adjoin.finiteDimensional ht'.isIntegral
 have:Module.Finite Kxt F:=by
  unfold Kxt
  rw[adjoin_simple_comm]
  have:IsScalarTower (IntermediateField.adjoin k {t}) Ktx F:=isScalarTower_mid' _
  exact .right (IntermediateField.adjoin k {t}) Ktx F
 have:IsScalarTower (IntermediateField.adjoin k {x}) Kxt F:=isScalarTower_mid' _
 exact Module.Finite.trans Kxt F
theorem adjoin_inv(x:F):
  IntermediateField.adjoin k ({x⁻¹}:Set F)=IntermediateField.adjoin k {x}:=by
 apply le_antisymm<;>apply IntermediateField.adjoin_le_iff.mpr
 · exact Set.singleton_subset_iff.mpr (IntermediateField.inv_mem _ (mem_adjoin_simple_self k x))
 · apply Set.singleton_subset_iff.mpr
   change x∈IntermediateField.adjoin k ({x⁻¹}:Set F)
   simpa only[inv_inv] using
    (IntermediateField.adjoin k ({x⁻¹}:Set F)).inv_mem (mem_adjoin_simple_self k x⁻¹)
@[instance_reducible]
noncomputable def lZS(u:F)(hu:Transcendental k u):
  Algebra (Polynomial k) (IntermediateField.adjoin k {u}):=
 ((algebraMap (Algebra.adjoin k {u}) (IntermediateField.adjoin k {u})).comp
  (Polynomial.algEquivOfTranscendental k u hu).toRingHom).toAlgebra
theorem lZT{u:F}(hu:Transcendental k u):
  let K:=IntermediateField.adjoin k {u}
  letI:Algebra (Polynomial k) F:=lZk u
  letI:Algebra (Polynomial k) K:=lZS u hu
  IsFractionRing (Polynomial k) K∧IsScalarTower (Polynomial k) K F:=by
 let R:=Algebra.adjoin k ({u}:Set F)
 let K:=IntermediateField.adjoin k ({u}:Set F)
 let e:=Polynomial.algEquivOfTranscendental k u hu
 let:Algebra (Polynomial k) F:=lZk u
 let:Algebra (Polynomial k) K:=lZS u hu
 constructor
 · exact(IsFractionRing.isFractionRing_iff_of_base_ringEquiv (S:=K) e.symm.toRingEquiv).mp
    (inferInstance:IsFractionRing R K)
 · apply IsScalarTower.of_algebraMap_eq
   intro P
   change Polynomial.aeval u P=((e P:R):F)
   rw[Polynomial.algEquivOfTranscendental_apply,Polynomial.aeval_subalgebra_coe]
end
section
open lY7 (lZk)
open scoped Polynomial
theorem proof:lY7.c1:=by
 intro k F _ _ _ t x ht hx
 have hfin:=lSB ht.1 ht.2.1 hx
 refine⟨hfin, ?_⟩
 have hxi:Transcendental k x⁻¹:=fun h=>hx (IsAlgebraic.inv_iff.mp h)
 let K:=IntermediateField.adjoin k ({x⁻¹}:Set F)
 let:Algebra (Polynomial k) F:=lZk x⁻¹
 let:Algebra (Polynomial k) K:=lZS x⁻¹ hxi
 have:IsFractionRing (Polynomial k) K:=(lZT hxi).1
 have:IsScalarTower (Polynomial k) K F:=(lZT hxi).2
 have:FiniteDimensional K F:=by
  change Module.Finite (IntermediateField.adjoin k ({x⁻¹}:Set F)) F
  rw[adjoin_inv]
  exact hfin
 exact kXs (Polynomial k) K F (kXR k)
end
end kXa
end
end Merged_Fast057
section Merged_Fast054
set_option autoImplicit true
section
namespace lYW
noncomputable section
open Polynomial K1 dZV lEO
open scoped BigOperators
abbrev lYV:=MvPolynomial (Fin 5) lEJ
end
end lYW
end
namespace lYX
noncomputable section
section
open dZV lEO lYW
open scoped BigOperators
abbrev Exponent:=Fin 5 →₀ ℕ
def lYT(P:Ideal lYV)(d:ℕ):Prop:=
 ringKrullDim (lYV ⧸ P)≤((d:ℕ∞):WithBot ℕ∞)
def dLq(P:Ideal lYV)(D:lYV):Ideal lYV:=
 P⊔Ideal.span {D}
def l0O(z:Fin 5→lEJ):Ideal lYV:=
 RingHom.ker (MvPolynomial.eval z)
end
section
open Polynomial dZV lEO lYW
open scoped BigOperators
theorem lZh:lYT (⊥ : Ideal lYV) 5:=by
 unfold lYT
 rw[(RingEquiv.quotientBot lYV).ringKrullDim]
 change ringKrullDim (MvPolynomial (Fin 5) lEJ)≤_
 rw[MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,ringKrullDim_eq_zero_of_field,
  zero_add,Nat.card_eq_fintype_card,Fintype.card_fin,WithBot.coe_natCast]
end
section
open dZV lEO lYW
open scoped BigOperators nonZeroDivisors
theorem lZI{P:Ideal lYV}{D:lYV}{d:ℕ}
  (hr:IsLeftRegular (Ideal.Quotient.mk P D))(h:lYT P (d+1)):
  lYT (dLq P D) d:=by
 have hle:P≤dLq P D:=le_sup_left
 let π:=Ideal.Quotient.factor hle
 have hπ:π (Ideal.Quotient.mk P D)=0:=by
  rw[Ideal.Quotient.factor_mk,Ideal.Quotient.eq_zero_iff_mem]
  exact(le_sup_right:Ideal.span {D}≤dLq P D) (Ideal.subset_span (by simp))
 have hnd:Ideal.Quotient.mk P D∈(lYV ⧸ P)⁰:=
  mem_nonZeroDivisors_iff_left.mpr fun a ha=>hr (ha.trans (mul_zero _).symm)
 have hd:=ringKrullDim_succ_le_of_surjective π (Ideal.Quotient.factor_surjective hle) hnd hπ
 unfold lYT at h ⊢
 apply ENat.WithBot.add_le_add_one_right_iff.mp
 exact hd.trans (by simpa only[Nat.cast_add,Nat.cast_one,WithBot.coe_add,WithBot.coe_one] using h)
end
end
end lYX
section
set_option autoImplicit false
section
namespace lYZ
noncomputable section
open dZV lEO lYW lYX MvPolynomial
open scoped BigOperators
private theorem lZJ{R S:Type*} [CommRing R][CommRing S]
  (f:R →+* S)(hf:f.IsIntegral)(hinj:Function.Injective f):
  ringKrullDim R≤ringKrullDim S:=by
 let:Algebra R S:=f.toAlgebra
 have:Algebra.IsIntegral R S:=⟨hf⟩
 unfold ringKrullDim Order.krullDim
 refine iSup_le fun chain=> ?_
 obtain⟨q,hq⟩:=hf.comap_surjective hinj chain.head
 have:q.asIdeal.LiesOver chain.head.asIdeal:=⟨congrArg PrimeSpectrum.asIdeal hq.symm⟩
 obtain⟨afd,hlen,_,_⟩:=Ideal.exists_ltSeries_of_hasGoingUp chain q.asIdeal
 exact le_iSup_of_le afd (by rw[hlen])
theorem l0b{σ:Type*} [Finite σ]{P:Ideal (MvPolynomial σ lEJ)}{d:ℕ}
  (hd:ringKrullDim (MvPolynomial σ lEJ ⧸ P)≤((d:ℕ∞):WithBot ℕ∞)):
  (affineHilbertPolynomial P).natDegree≤d:=by
 by_cases hP:P= ⊤
 · simp[hP,affineHilbertPolynomial_top]
 have:=Ideal.Quotient.nontrivial_iff.mpr hP
 obtain⟨s,g,hinj,hfin⟩:=exists_finite_inj_algHom_of_fg lEJ (MvPolynomial σ lEJ ⧸ P)
 rw[natDegree_affineHilbertPolynomial_eq_card_of_finite_of_injective g hfin hinj,Nat.card_fin]
 have hdim:=(lZJ g.toRingHom hfin.to_isIntegral hinj).trans hd
 simpa[MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,ringKrullDim_eq_zero_of_field] using hdim
end
end lYZ
end
namespace lYY
noncomputable section
section
open lEO lYW lYX MvPolynomial
open scoped Polynomial
abbrev Grade:=Exponent
abbrev ahI:=MvPolynomial (Fin 5) ℚ
def l1L(i:Fin 5):Grade:=Finsupp.single i 1
def squarefree(I:Finset (Fin 5)):Grade:= ∑i∈I,l1L i
def l1v{σ:Type}(anp:σ→Fin 5)(v:σ):Grade:=l1L (anp v)
abbrev d4m{σ:Type} (anp:σ→Fin 5):=
 weightedHomogeneousSubmodule lEJ (l1v anp)
attribute [local instance] MvPolynomial.weightedGradedAlgebra
def l0a{σ:Type}(anp:σ→Fin 5)(J:Ideal (MvPolynomial σ lEJ))
  (t:Grade):ℕ:=
 Module.finrank lEJ ((d4m anp t).map (Ideal.Quotient.mkₐ lEJ J).toLinearMap)
def aCv{σ:Type}(A:Finset (σ →₀ ℕ)):Set (σ →₀ ℕ):=
 {a | ∀b∈A, ¬ b≤a}
def l1u{σ:Type}(s:σ→Fin 5)(A:Finset (σ →₀ ℕ))(t:Grade):ℕ:=
 {a∈aCv A | Finsupp.weight (l1v s) a=t}.ncard
def Represents(p:ahI)(h:Grade→ℚ):Prop:=
 ∃N:ℕ, ∀t:Grade,(∀j,N≤t j)→eval (fun j=>(t j:ℚ)) p=h t
def lZf(p:ahI):Prop:=
 ∀a:Grade,p.totalDegree≤a.degree→0≤p.coeff a
def line(t:Grade):ahI →+* (Polynomial ℚ):=
 eval₂Hom Polynomial.C (fun j=>Polynomial.C (t j:ℚ)*Polynomial.X)
def l0X(J:Finset (Fin 5)):Grade:=
 Finsupp.equivFunOnFinite.symm fun i=>if i∈J then 2 else 1
end
section
open dZV lEO lYW lYX MvPolynomial
open scoped Pointwise
attribute [local instance] MvPolynomial.weightedGradedAlgebra
theorem lZu{σ:Type}(s:σ→Fin 5)
  {g:MvPolynomial σ lEJ}{e:Grade}(hg:g∈d4m s e)
  (a:MvPolynomial σ lEJ)(t:Grade):
  weightedHomogeneousComponent (l1v s) (t+e) (a*g) =
   weightedHomogeneousComponent (l1v s) t a*g:=by
 induction a using MvPolynomial.induction_on' with
 | monomial b r=>
  have hb:=isWeightedHomogeneous_monomial (l1v s) b r rfl
  have hg':g.IsWeightedHomogeneous (l1v s) e:=hg
  simp only[weightedHomogeneousComponent_of_mem (hb.mul hg'),
   weightedHomogeneousComponent_of_mem hb,add_right_cancel_iff]
  split<;>simp_all
 | add a b ha hb=>simp[add_mul,ha,hb]
theorem l0c{σ:Type}(s:σ→Fin 5)
  {J:Ideal (MvPolynomial σ lEJ)}(hJ:J.IsHomogeneous (d4m s))
  {g:MvPolynomial σ lEJ}{e:Grade}(hg:g∈d4m s e):
  (J.colon {g}).IsHomogeneous (d4m s):=by
 intro t a ha
 rw[Submodule.mem_colon_singleton,smul_eq_mul] at ha ⊢
 have hp:(DirectSum.decompose (d4m s) a t:MvPolynomial σ lEJ) =
   weightedHomogeneousComponent (l1v s) t a:=
  weightedDecomposition.decompose'_apply lEJ (l1v s) a t
 rw[hp, ←lZu s hg a t]
 exact weightedHomogeneousComponent_mem_of_mem _ _ hJ ha _
theorem l1a{P:Ideal lYV}{D:lYV}
  (h:IsLeftRegular (Ideal.Quotient.mk P D))(a:lYV):
  a*D∈P↔a∈P:=by
 constructor
 · intro ha
   rw[←Ideal.Quotient.eq_zero_iff_mem] at ha ⊢
   apply h
   change Ideal.Quotient.mk P D*Ideal.Quotient.mk P a=Ideal.Quotient.mk P D*0
   rw[mul_zero,mul_comm, ←map_mul,ha]
 · exact P.mul_mem_right D
theorem l1x{P:Ideal lYV}{D:lYV}
  (h:IsLeftRegular (Ideal.Quotient.mk P D))(a:lYV):
  a*D∈dLq P (D^2)↔a∈dLq P D:=by
 constructor
 · intro ha
   obtain⟨x,hx,y,hy,hxy⟩:=Submodule.mem_sup.mp ha
   obtain⟨c,hc⟩:=Ideal.mem_span_singleton'.mp hy
   have he:(a-c*D)*D=x:=by
    rw[sub_mul, ←hxy, ←hc]
    ring
   have hm:a-c*D∈P:=(l1a h _).mp (by rw[he];exact hx)
   exact Submodule.mem_sup.mpr
    ⟨a-c*D,hm,c*D,Ideal.mem_span_singleton'.mpr ⟨c,rfl⟩,sub_add_cancel _ _⟩
 · intro ha
   obtain⟨x,hx,y,hy,hxy⟩:=Submodule.mem_sup.mp ha
   obtain⟨c,rfl⟩:=Ideal.mem_span_singleton'.mp hy
   exact Submodule.mem_sup.mpr ⟨x*D,P.mul_mem_right D hx,c*D*D,
    Ideal.mem_span_singleton'.mpr ⟨c,by ring⟩,by rw[←add_mul,hxy]⟩
end
section
open lEO lYW lYX MvPolynomial
theorem lZK{p q:ahI}{N:ℕ}
  (h:∀t:Grade,(∀j,N≤t j) →
    eval (fun j=>(t j:ℚ)) p=eval (fun j=>(t j:ℚ)) q):p=q:=by
 let s:Fin 5→ Set ℚ:=fun _=>Set.range fun n:ℕ=>((N+n:ℕ):ℚ)
 refine MvPolynomial.funext_set s (fun _=>Set.infinite_range_of_injective ?_) ?_
 · intro a b hab
   exact Nat.add_left_cancel (Nat.cast_injective hab)
 · intro x hx
   choose n hn using fun j=>hx j (Set.mem_univ j)
   let t:Grade:=Finsupp.equivFunOnFinite.symm fun j=>N+n j
   have hx':(fun j=>(t j:ℚ))=x:=funext hn
   rw[←hx']
   exact h t (fun j=>Nat.le_add_right N (n j))
theorem l1y(I:Finset (Fin 5))(i:Fin 5):
  squarefree I i=if i∈I then 1 else 0:=by
 classical
 simp[squarefree,l1L,Finsupp.finsetSum_apply,Finsupp.single_apply,eq_comm]
theorem l1z(I:Finset (Fin 5)):(squarefree I).degree=I.card:=by
 classical
 simp[Finsupp.degree_eq_sum,l1y]
theorem l1A{I:Finset (Fin 5)}{i:Fin 5}(hi:i∉I):
  squarefree (insert i I)=squarefree I+l1L i:=by
 simp[squarefree,Finset.sum_insert hi,add_comm]
theorem l0p(p:ahI)(t:Grade)(N:ℕ):
  (line t p).eval (N:ℚ)=eval (fun j=>((N•t) j:ℚ)) p:=by
 let L:=(Polynomial.evalRingHom (N:ℚ)).comp (line t)
 let R:=eval (fun j=>((N•t) j:ℚ))
 have h:L=R:=by
  ext j
  · simp[L,R,line]
  · simp[L,R,line,Finsupp.smul_apply,Nat.cast_mul,mul_comm]
 exact DFunLike.congr_fun h p
theorem l0q(t a:Grade)(r:ℚ):
  line t (monomial a r) =
   Polynomial.C (eval (fun j=>(t j:ℚ)) (monomial a r))*Polynomial.X^a.degree:=by
 simp only[line,eval₂Hom_monomial,eval_monomial,Finsupp.prod,mul_pow,
  Finset.prod_mul_distrib, ←map_pow, ←map_prod,Finset.prod_pow_eq_pow_sum,
  Finsupp.degree_apply]
 rw[←mul_assoc, ←map_mul]
theorem aIm(p:ahI)(t:Grade)(d:ℕ):
  (line t p).coeff d=eval (fun j=>(t j:ℚ)) (homogeneousComponent d p):=by
 induction p using MvPolynomial.induction_on' with
 | monomial a r=>
  rw[l0q,Polynomial.coeff_C_mul_X_pow]
  by_cases h:a.degree=d
  · subst d
    simp[homogeneousComponent_eq_self (isHomogeneous_monomial r rfl)]
  · simp[Ne.symm h,homogeneousComponent_of_mem (isHomogeneous_monomial r rfl)]
 | add p q hp hq=>simp[map_add,Polynomial.coeff_add,hp,hq]
theorem l1J{p:ahI}{d:ℕ}
  (h:∀t:Grade,(∀j,0<t j)→(line t p).natDegree≤d):
  p.totalDegree≤d:=by
 refine Finset.sup_le fun a ha=> ?_
 by_contra! hda
 have hh:homogeneousComponent a.degree p=0:=by
  refine lZK (N:=1) fun t ht=> ?_
  rw[map_zero, ←aIm]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt ((h t ht).trans_lt hda)
 have hcoeff:=congrArg (fun q:ahI=>q.coeff a) hh
 simp[coeff_homogeneousComponent,Finsupp.degree_apply] at hcoeff
 exact(mem_support_iff.mp ha) hcoeff
theorem l0Y(J:Finset (Fin 5))(j:Fin 5):
  l0X J j=if j∈J then 2 else 1:=rfl
private theorem lZy(I:Finset (Fin 5))(f:Fin 5→ℚ):
  (∑J∈I.powerset,(-1:ℚ)^(I.card-J.card) * ∏j∈J,f j) =
   ∏j∈I,(f j-1):=by
 classical
 rw[Finset.prod_sub f (fun _=>(1:ℚ))]
 refine Finset.sum_bij (fun J _=>I \ J) ?_ ?_ ?_ ?_
 · intro J hJ
   exact Finset.mem_powerset.mpr Finset.sdiff_subset
 · intro J hJ K hK h
   simpa[Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hJ),
    Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hK)] using
    congrArg (fun U=>I \ U) h
 · intro J hJ
   exact⟨I \ J,Finset.mem_powerset.mpr Finset.sdiff_subset,
    Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hJ)⟩
 · intro J hJ
   simp[Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hJ),
    Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hJ)]
private theorem lZw(I:Finset (Fin 5))(a:Grade)(r:ℚ):
  (∑J∈I.powerset,(-1:ℚ)^(I.card-J.card) *
   eval (fun j=>(l0X J j:ℚ)) (monomial a r)) =
   r * ∏j∈I,((2:ℚ)^a j-1):=by
 rw[←lZy,Finset.mul_sum]
 refine Finset.sum_congr rfl fun J _=> ?_
 rw[eval_monomial,Finsupp.prod_pow]
 have he (j:Fin 5):((l0X J j:ℕ):ℚ)^a j =
   if j∈J then (2:ℚ)^a j else 1:=by
  by_cases h:j∈J<;>simp[l0Y,h]
 simp_rw [he]
 rw[Finset.prod_ite_mem,Finset.univ_inter]
 ring
private theorem lZx(I:Finset (Fin 5)){a:Grade}(ha:a.degree=I.card)
  (r:ℚ):
  (∑J∈I.powerset,(-1:ℚ)^(I.card-J.card) *
   eval (fun j=>(l0X J j:ℚ)) (monomial a r)) =
   (monomial a r).coeff (squarefree I):=by
 classical
 rw[lZw]
 by_cases h:squarefree I≤a
 · have he:squarefree I=a:=by
    obtain⟨b,hab⟩:=le_iff_exists_add.mp h
    have hd:=congrArg Finsupp.degree hab
    rw[ha,map_add,l1z] at hd
    have hb:b.degree=0:=by omega
    rw[hab,(Finsupp.degree_eq_zero_iff _).mp hb,add_zero]
   subst a
   rw[show(∏j∈I,((2:ℚ)^squarefree I j-1))=1 from
    Finset.prod_eq_one (fun j hj=>by norm_num[l1y,hj])]
   simp
 · obtain⟨j,hj⟩:=not_forall.mp h
   have hm:j∈I∧a j=0:=by
    by_cases hi:j∈I<;>simp[l1y,hi] at hj ⊢
    exact hj
   rw[Finset.prod_eq_zero hm.1 (by simp[hm.2]),mul_zero,coeff_monomial]
   exact(ite_eq_right (fun he=>h he.ge)).symm
theorem lZv(I:Finset (Fin 5))(p:ahI):
  (∑J∈I.powerset,(-1:ℚ)^(I.card-J.card) *
   (line (l0X J) p).coeff I.card)=p.coeff (squarefree I):=by
 classical
 induction p using MvPolynomial.induction_on' with
 | monomial a r=>
  simp_rw [aIm,homogeneousComponent_of_mem (isHomogeneous_monomial r rfl)]
  by_cases h:I.card=a.degree
  · simpa only[ite_eq_left h] using lZx I h.symm r
  · have hne:a≠squarefree I:=fun h'=>h (by rw[h',l1z])
    simp[h,coeff_monomial,Finsupp.single_apply,hne]
 | add p q hp hq=>
  simp[map_add,Polynomial.coeff_add,mul_add,Finset.sum_add_distrib,hp,hq]
end
end
end lYY
end
end Merged_Fast054
end

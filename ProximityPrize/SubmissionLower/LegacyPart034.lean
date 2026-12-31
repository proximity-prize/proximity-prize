import Mathlib.Tactic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.FieldTheory.RatFunc.Valuation
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.NumberTheory.FunctionField
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Ideal.Norm.RelNorm
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.OrderOfVanishing.Noetherian
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.Regular.Free
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.RingTheory.Finiteness.Basic
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace LocalSurface2D7000
open IsLocalRing Module Ideal
open scoped nonZeroDivisors Pointwise
section NormalS2
attribute [-instance] instAlgebraAtPrimeFractionRing in
theorem mem_span_of_mem_localization_height_one
  {B:Type*} [CommRing B][IsNoetherianRing B][IsDomain B][IsIntegrallyClosed B]
  {x y:B}(hy:y≠0)
  (hloc:∀(P:Ideal B)[P.IsPrime],P.height=1→ ∃s∉P,s*x∈Ideal.span ({y}:Set B)):
  x∈Ideal.span ({y}:Set B):=by
 by_contra hx_not
 let I:Ideal B:=(Ideal.span ({y}:Set B)).colon ({x}:Set B)
 have h1_not:(1:B)∉I:=by
  intro h1
  have:=Submodule.mem_colon_singleton.mp h1
  rw[one_smul] at this
  exact hx_not this
 have hI_ne_top:I≠ ⊤ := fun htop=>h1_not (htop ▸ Submodule.mem_top)
 have:Nontrivial (B ⧸ I):=Ideal.Quotient.nontrivial_iff.mpr hI_ne_top
 obtain⟨P,hP_ass⟩:=associatedPrimes.nonempty B (B ⧸ I)
 obtain⟨hP_prime,q,hP_eq⟩:=(Submodule.isAssociatedPrime_iff (N:=(⊥ : Submodule B (B ⧸ I)))).mp hP_ass
 obtain⟨z,rfl⟩:=Ideal.Quotient.mk_surjective q
 let w:B:=z*x
 have hP_iff:∀b:B,b∈P↔b*w∈Ideal.span ({y}:Set B):=by
  intro b
  rw[hP_eq,Submodule.mem_colon_singleton,Submodule.mem_bot]
  change b•Ideal.Quotient.mk I z=0↔b*(z*x)∈Ideal.span ({y}:Set B)
  rw[Algebra.smul_def,Ideal.Quotient.algebraMap_eq, ←map_mul,Ideal.Quotient.eq_zero_iff_mem,
   Submodule.mem_colon_singleton,smul_eq_mul,mul_assoc]
 have hyP:y∈P:=(hP_iff y).mpr (by rw[mul_comm];exact Ideal.mul_mem_left _ w (Ideal.subset_span (Set.mem_singleton y)))
 have hP_ne_bot:P≠ ⊥ := fun hbot=>hy (by simpa[hbot] using hyP)
 have hw_not:w∉Ideal.span ({y}:Set B):=by
  intro hw
  have h1P:(1:B)∈P:=(hP_iff 1).mpr (by simpa using hw)
  exact hP_prime.ne_top (Ideal.eq_top_of_isUnit_mem P h1P isUnit_one)
 have hw_ne:w≠0:=fun h0=>hw_not (by simp[h0])
 let BP:=Localization.AtPrime P
 have:IsIntegrallyClosed BP:=
  isIntegrallyClosed_of_isLocalization (R:=B) (S:=BP) P.primeCompl P.primeCompl_le_nonZeroDivisors
 have:IsNoetherianRing BP:=IsLocalization.isNoetherianRing P.primeCompl BP inferInstance
 have hmap_inj:Function.Injective (algebraMap B BP):=
  IsLocalization.injective BP P.primeCompl_le_nonZeroDivisors
 have hyBP:algebraMap B BP y≠0:=(map_ne_zero_iff _ hmap_inj).mpr hy
 have hwBP:algebraMap B BP w≠0:=(map_ne_zero_iff _ hmap_inj).mpr hw_ne
 have hm_mul:∀b∈maximalIdeal BP, ∃c:BP,b*algebraMap B BP w=c*algebraMap B BP y:=by
  intro b hb
  rw[←Localization.AtPrime.map_eq_maximalIdeal] at hb
  obtain⟨⟨⟨a,haP⟩,s⟩,hs⟩:=(IsLocalization.mem_map_algebraMap_iff P.primeCompl BP).mp hb
  obtain⟨r,hr⟩:=Ideal.mem_span_singleton.mp ((hP_iff a).mp haP)
  refine⟨IsLocalization.mk' BP r s, ?_⟩
  have h1:b*algebraMap B BP s.1=algebraMap B BP a:=hs
  apply mul_right_cancel₀ ((map_ne_zero_iff _ hmap_inj).mpr (nonZeroDivisors.ne_zero (P.primeCompl_le_nonZeroDivisors s.2)))
  calc b*algebraMap B BP w*algebraMap B BP s.1
    = (b*algebraMap B BP s.1)*algebraMap B BP w:=by ring
   _=algebraMap B BP (a*w):=by rw[h1, ←map_mul]
   _=algebraMap B BP (y*r):=by rw[hr]
   _=algebraMap B BP r*algebraMap B BP y:=by rw[map_mul,mul_comm]
   _=IsLocalization.mk' BP r s*algebraMap B BP s.1*algebraMap B BP y:=by
      rw[IsLocalization.mk'_spec]
   _=IsLocalization.mk' BP r s*algebraMap B BP y*algebraMap B BP s.1:=by ring
 let J:Ideal BP:=
  { carrier:={ c:BP | ∃b∈maximalIdeal BP,b*algebraMap B BP w=c*algebraMap B BP y }
    zero_mem':=⟨0,zero_mem _,by simp⟩
    add_mem':=by
     rintro c₁ c₂ ⟨b₁,hb₁,h₁⟩ ⟨b₂,hb₂,h₂⟩
     exact⟨b₁+b₂,add_mem hb₁ hb₂,by rw[add_mul,h₁,h₂,add_mul]⟩
    smul_mem':=by
     rintro r c ⟨b,hb,h⟩
     refine⟨r*b,Ideal.mul_mem_left _ r hb, ?_⟩
     rw[smul_eq_mul,mul_assoc,h,mul_assoc] }
 by_cases h1J:(1:BP)∈J
 · obtain⟨b,hb_max,hbw⟩:=h1J
   rw[one_mul] at hbw
   have hm_princ:maximalIdeal BP=Ideal.span ({b}:Set BP):=by
    apply le_antisymm
    · intro p' hp'
      obtain⟨c,hc⟩:=hm_mul p' hp'
      rw[Ideal.mem_span_singleton]
      refine⟨c, ?_⟩
      apply mul_right_cancel₀ hwBP
      rw[hc, ←hbw]
      ring
    · rw[Ideal.span_singleton_le_iff_mem];exact hb_max
   have hnot_field:¬ IsField BP:=by
    intro hf
    have hbot:maximalIdeal BP= ⊥ := IsLocalRing.isField_iff_maximalIdeal_eq.mp hf
    have hy_max:algebraMap B BP y∈maximalIdeal BP:=by
     rw[←Localization.AtPrime.map_eq_maximalIdeal]
     exact Ideal.mem_map_of_mem _ hyP
    rw[hbot,Ideal.mem_bot] at hy_max
    exact hyBP hy_max
   have hpr_bp:(maximalIdeal BP).IsPrincipal:=⟨⟨b,hm_princ⟩⟩
   have:IsDiscreteValuationRing BP:=
    ((IsDiscreteValuationRing.TFAE BP hnot_field).out 5 1).mp hpr_bp
   have hdimBP:ringKrullDim BP=1:=IsDiscreteValuationRing.ringKrullDim_eq_one BP
   have hhtP:P.height=1:=by
    have h1:P.height=(maximalIdeal BP).height:=by
     have h:=IsLocalization.height_under P.primeCompl (maximalIdeal BP)
     rwa[IsLocalization.AtPrime.under_maximalIdeal BP P] at h
    rw[h1]
    have h2:((maximalIdeal BP).height:WithBot ℕ∞)=ringKrullDim BP:=
     IsLocalRing.maximalIdeal_height_eq_ringKrullDim
    rw[hdimBP] at h2
    exact WithBot.coe_injective h2
   obtain⟨s,hsP,hsx⟩:=hloc P hhtP
   have hsw:s*w∈Ideal.span ({y}:Set B):=by
    have:s*w=z*(s*x):=by ring
    rw[this];exact Ideal.mul_mem_left _ z hsx
   exact hsP ((hP_iff s).mpr hsw)
 · have hJ_le:J≤ maximalIdeal BP:=
    IsLocalRing.le_maximalIdeal (fun htop=>h1J (htop ▸ Submodule.mem_top))
   let K:=FractionRing BP
   let u_frac:K:=algebraMap BP K (algebraMap B BP w)/algebraMap BP K (algebraMap B BP y)
   have hyK:algebraMap BP K (algebraMap B BP y)≠0:=
    (map_ne_zero_iff _ (IsFractionRing.injective BP K)).mpr hyBP
   let M:Submodule BP K:=Submodule.map (Algebra.linearMap BP K) (maximalIdeal BP)
   have hM_fg:M.FG:=Submodule.FG.map (Algebra.linearMap BP K) ((maximalIdeal BP).fg_of_isNoetherianRing)
   have hM_ne:M≠ ⊥ := by
    intro hbot
    have hy_max:algebraMap B BP y∈maximalIdeal BP:=by
     rw[←Localization.AtPrime.map_eq_maximalIdeal]
     exact Ideal.mem_map_of_mem _ hyP
    have hmem:algebraMap BP K (algebraMap B BP y)∈M:=
     Submodule.mem_map_of_mem hy_max
    rw[hbot,Submodule.mem_bot] at hmem
    exact hyK hmem
   have hM_stable:∀m∈M,u_frac*m∈M:=by
    rintro _ ⟨b,hb,rfl⟩
    obtain⟨c,hc⟩:=hm_mul b hb
    have hc_max:c∈maximalIdeal BP:=hJ_le ⟨b,hb,hc⟩
    have heq:u_frac*algebraMap BP K b=algebraMap BP K c:=by
     simp only[u_frac]
     rw[div_mul_eq_mul_div,div_eq_iff hyK,mul_comm (algebraMap BP K (algebraMap B BP w)),
      ←map_mul, ←map_mul,hc]
    rw[Algebra.linearMap_apply,heq]
    exact⟨c,hc_max,rfl⟩
   have hint:IsIntegral BP u_frac:=
    isIntegral_of_smul_mem_submodule M hM_ne hM_fg u_frac hM_stable
   obtain⟨c,hc⟩:=IsIntegrallyClosed.isIntegral_iff.mp hint
   have hcw:algebraMap B BP w=c*algebraMap B BP y:=by
    apply IsFractionRing.injective BP K
    rw[map_mul (algebraMap BP K) c,hc]
    simp only[u_frac,div_mul_cancel₀ _ hyK]
   obtain⟨⟨r,s⟩,hcs⟩:=IsLocalization.surj P.primeCompl c
   have hsw:s.1*w=r*y:=by
    apply hmap_inj
    calc algebraMap B BP (s.1*w)
      = algebraMap B BP s.1*algebraMap B BP w:=map_mul _ _ _
     _=(c*algebraMap B BP s.1)*algebraMap B BP y:=by rw[hcw];ring
     _=algebraMap B BP r*algebraMap B BP y:=by rw[hcs]
     _=algebraMap B BP (r*y):=(map_mul _ _ _).symm
   have hsP:s.1∈P:=(hP_iff s.1).mpr (by rw[hsw];exact Ideal.mul_mem_left _ r (Ideal.subset_span (Set.mem_singleton y)))
   exact s.2 hsP
end NormalS2
class IsSmoothLocal2D (R:Type*) [CommRing R]:Prop extends
  IsLocalRing R,IsNoetherianRing R,IsDomain R where
 exists_regular_params:∃u v:R,u≠0 ∧
  IsLocalRing.maximalIdeal R=Ideal.span ({u,v}:Set R) ∧
  ∃(_:IsDomain (R ⧸ Ideal.span ({u}:Set R))),
   IsDiscreteValuationRing (R ⧸ Ideal.span ({u}:Set R))
namespace IsSmoothLocal2D
variable{R:Type*} [CommRing R]
lemma dvr_of_ringEquiv{A B:Type*} [CommRing A][IsDomain A][IsDiscreteValuationRing A]
  [CommRing B][IsDomain B](e:A ≃+* B):IsDiscreteValuationRing B:=by
 have:IsLocalRing B:=e.isLocalRing
 have:IsNoetherianRing B:=isNoetherianRing_of_ringEquiv A e
 have hnot_field:¬ IsField B:=fun hf=>
  IsDiscreteValuationRing.not_isField A (e.toMulEquiv.isField hf)
 obtain⟨π,hπ⟩:=IsPrincipalIdealRing.principal (maximalIdeal A)
 have hmaxB:maximalIdeal B=Ideal.span ({e π}:Set B):=by
  rw[←IsLocalRing.map_ringEquiv_maximalIdeal e]
  have hπ':maximalIdeal A=Ideal.span ({π}:Set A):=by
   simpa[Ideal.submodule_span_eq] using hπ
  rw[hπ',Ideal.map_span,Set.image_singleton]
 have hprB:(maximalIdeal B).IsPrincipal:=⟨⟨e π,hmaxB⟩⟩
 exact((IsDiscreteValuationRing.TFAE B hnot_field).out 5 1).mp hprB
lemma of_ringEquiv[IsSmoothLocal2D R]{R':Type*} [CommRing R'](e:R ≃+* R'):
  IsSmoothLocal2D R':=by
 have:IsLocalRing R':=e.isLocalRing
 have:IsNoetherianRing R':=isNoetherianRing_of_ringEquiv R e
 have:IsDomain R':=e.symm.toMulEquiv.isDomain R
 obtain⟨u,v,hu0,hmax,hdom,hdvr⟩:=IsSmoothLocal2D.exists_regular_params (R:=R)
 have hmap:(Ideal.span ({u}:Set R)).map e.toRingHom=Ideal.span ({e u}:Set R'):=by
  rw[Ideal.map_span,Set.image_singleton];rfl
 let eQ:(R ⧸ Ideal.span ({u}:Set R)) ≃+* (R' ⧸ Ideal.span ({e u}:Set R')):=
  Ideal.quotientEquiv (Ideal.span ({u}:Set R)) (Ideal.span ({e u}:Set R')) e hmap.symm
 have hdom':IsDomain (R' ⧸ Ideal.span ({e u}:Set R')):=eQ.symm.toMulEquiv.isDomain _
 refine⟨⟨e u,e v,(map_ne_zero_iff e e.injective).mpr hu0, ?_,hdom',dvr_of_ringEquiv eQ⟩⟩
 rw[←IsLocalRing.map_ringEquiv_maximalIdeal e,hmax,Ideal.map_span]
 simp
lemma prime_span_u{u:R} [IsDomain (R ⧸ Ideal.span ({u}:Set R))]:
  (Ideal.span ({u}:Set R)).IsPrime:=
 (Ideal.Quotient.isDomain_iff_prime _).mp inferInstance
lemma span_u_lt_maximalIdeal[IsLocalRing R][IsNoetherianRing R][IsDomain R]
  {u v:R}(hmax:maximalIdeal R=Ideal.span ({u,v}:Set R))
  [IsDomain (R ⧸ Ideal.span ({u}:Set R))]
  [IsDiscreteValuationRing (R ⧸ Ideal.span ({u}:Set R))]:
  Ideal.span ({u}:Set R)< maximalIdeal R:=by
 have hle:Ideal.span ({u}:Set R)≤ maximalIdeal R:=by
  rw[hmax];exact Ideal.span_mono (by simp)
 refine lt_of_le_of_ne hle fun heq=> ?_
 have:(Ideal.span ({u}:Set R)).IsMaximal:=heq ▸ maximalIdeal.isMaximal R
 have hf:IsField (R ⧸ Ideal.span ({u}:Set R)):=
  (Ideal.Quotient.field (Ideal.span ({u}:Set R))).toIsField
 exact IsDiscreteValuationRing.not_isField (R ⧸ Ideal.span ({u}:Set R)) hf
theorem ringKrullDim_eq_two[IsSmoothLocal2D R]:ringKrullDim R=2:=by
 obtain⟨u,v,hu0,hmax,hdom,hdvr⟩:=IsSmoothLocal2D.exists_regular_params (R:=R)
 have hprime_u:(Ideal.span ({u}:Set R)).IsPrime:=prime_span_u
 have hlt1:(⊥ : Ideal R)<Ideal.span ({u}:Set R):=by
  rw[bot_lt_iff_ne_bot]
  intro hbot
  exact hu0 (by simpa[Ideal.span_singleton_eq_bot] using hbot)
 have hlt2:Ideal.span ({u}:Set R)< maximalIdeal R:=span_u_lt_maximalIdeal hmax
 have hge2:(2:WithBot ℕ∞)≤ringKrullDim R:=by
  let p0:PrimeSpectrum R:=⟨⊥,Ideal.isPrime_bot⟩
  let p1:PrimeSpectrum R:=⟨Ideal.span ({u}:Set R),hprime_u⟩
  let p2:PrimeSpectrum R:=⟨maximalIdeal R,(maximalIdeal.isMaximal R).isPrime⟩
  let s:LTSeries (PrimeSpectrum R):=
   { length:=2
     toFun:= ![p0,p1,p2]
     step:=fun i=>by fin_cases i<;>assumption }
  have hle:=Order.LTSeries.length_le_krullDim s
  simpa[s,ringKrullDim] using hle
 have hle2:ringKrullDim R≤2:=by
  have h1:=ringKrullDim_le_spanFinrank_maximalIdeal R
  have h2:(maximalIdeal R).spanFinrank≤2:=by
   rw[hmax]
   calc (Ideal.span ({u,v}:Set R)).spanFinrank
     ≤ ({u,v}:Set R).ncard:=Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite _)
    _≤2:=by
      have:=Set.ncard_insert_le u ({v}:Set R)
      rw[Set.ncard_singleton] at this
      exact this
  exact h1.trans (by exact_mod_cast h2)
 exact le_antisymm hle2 hge2
instance toIsRegularLocalRing [IsSmoothLocal2D R]:IsRegularLocalRing R:=by
 obtain⟨u,v,_,hmax,_,_⟩:=IsSmoothLocal2D.exists_regular_params (R:=R)
 apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
 rw[ringKrullDim_eq_two (R:=R),hmax]
 have h2:(Ideal.span ({u,v}:Set R)).spanFinrank≤2:=by
  calc (Ideal.span ({u,v}:Set R)).spanFinrank
    ≤ ({u,v}:Set R).ncard:=Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite _)
   _≤2:=by
     have:=Set.ncard_insert_le u ({v}:Set R)
     rw[Set.ncard_singleton] at this
     exact this
 exact_mod_cast h2
lemma eq_of_prime_lt_prime[IsSmoothLocal2D R]{p q:Ideal R} [p.IsPrime] [q.IsPrime]
  (hp0:p≠ ⊥)(hq_lt:q< maximalIdeal R)(hpq:p≤q):p=q:=by
 by_contra hne
 have hlt1:(⊥ : Ideal R)<p:=bot_lt_iff_ne_bot.mpr hp0
 have hlt2:p<q:=lt_of_le_of_ne hpq hne
 let s:LTSeries (PrimeSpectrum R):=
  { length:=3
    toFun:= ![⟨⊥,Ideal.isPrime_bot⟩,⟨p,inferInstance⟩,⟨q,inferInstance⟩,
     ⟨maximalIdeal R,(maximalIdeal.isMaximal R).isPrime⟩]
    step:=fun i=>by fin_cases i<;>assumption }
 have h3:(3:WithBot ℕ∞)≤ringKrullDim R:=by
  simpa[s,ringKrullDim] using Order.LTSeries.length_le_krullDim s
 rw[ringKrullDim_eq_two (R:=R)] at h3
 exact absurd h3 (by decide)
lemma height_eq_one_iff[IsSmoothLocal2D R](p:Ideal R) [p.IsPrime]:
  p.height=1↔p≠ ⊥ ∧ p≠maximalIdeal R:=by
 constructor
 · intro hht
   refine⟨?_, ?_⟩
   · intro hbot
     subst hbot
     have h0:(⊥ : Ideal R).height=0:=
      Ideal.height_eq_zero_iff.mpr ⟨⟨Ideal.isPrime_bot,le_rfl⟩,fun _ _ _=>bot_le⟩
     rw[h0] at hht
     exact zero_ne_one hht
   · intro hmax
     subst hmax
     have h2:((maximalIdeal R).height:WithBot ℕ∞)=ringKrullDim R:=
      IsLocalRing.maximalIdeal_height_eq_ringKrullDim
     rw[hht,ringKrullDim_eq_two (R:=R)] at h2
     exact absurd h2 (by decide)
 · rintro ⟨hp0,hpmax⟩
   have hlt_max:p< maximalIdeal R:=
    lt_of_le_of_ne (IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top inferInstance)) hpmax
   have hge1:1≤p.height:=by
    have hne0:p.height≠0:=by
     intro h0
     have hmin:p∈minimalPrimes R:=Ideal.height_eq_zero_iff.mp h0
     have heq:p= ⊥ := le_bot_iff.mp (hmin.2 ⟨Ideal.isPrime_bot,le_rfl⟩ bot_le)
     exact hp0 heq
    exact Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hne0)
   have hle1:p.height≤1:=by
    by_contra hgt
    push Not at hgt
    have h2:(2:ℕ∞)≤p.height:=by
     rcases eq_or_ne p.height ⊤ with htop | hne
     · rw[htop];exact le_top
     · lift p.height to ℕ using hne with n
       norm_cast at hgt ⊢
    have h3:(3:ℕ∞)≤(maximalIdeal R).height:=by
     have hstep:=Ideal.height_add_one_le_of_lt_of_isPrime hlt_max
     have:(2:ℕ∞)+1≤p.height+1:=add_le_add h2 le_rfl
     exact this.trans hstep
    have hdim:((maximalIdeal R).height:WithBot ℕ∞)=ringKrullDim R:=
     IsLocalRing.maximalIdeal_height_eq_ringKrullDim
    rw[ringKrullDim_eq_two (R:=R)] at hdim
    have hmax2:(maximalIdeal R).height=2:=WithBot.coe_injective hdim
    rw[hmax2] at h3
    exact absurd h3 (by decide)
   exact le_antisymm hle1 hge1
theorem free_of_regular_seq[IsSmoothLocal2D R]
  {u v:R}(_hu0:u≠0)(hmax:maximalIdeal R=Ideal.span ({u,v}:Set R))
  [IsDomain (R ⧸ Ideal.span ({u}:Set R))]
  [IsDiscreteValuationRing (R ⧸ Ideal.span ({u}:Set R))]
  (M:Type*)[AddCommGroup M][Module R M][Module.Finite R M]
  (hreg:IsSMulRegular M u)
  (htf:Module.IsTorsionFree (R ⧸ Ideal.span ({u}:Set R)) (QuotSMulTop u M)):
  Module.Free R M:=by
 have:Module.FinitePresentation R M:=Module.finitePresentation_of_finite R M
 have:Module.Finite (R ⧸ Ideal.span ({u}:Set R)) (QuotSMulTop u M):=
  Module.Finite.of_restrictScalars_finite R _ _
 have:Module.Free (R ⧸ Ideal.span ({u}:Set R)) (QuotSMulTop u M):=
  Module.free_of_finite_type_torsion_free'
 have hu_jac:u∈Ring.jacobson R:=by
  rw[IsLocalRing.ringJacobson_eq_maximalIdeal,hmax]
  exact Ideal.subset_span (by simp)
 exact(Module.free_quotSMulTop_iff_free R M hu_jac hreg).mp inferInstance
theorem height_one_prime_principal[IsSmoothLocal2D R]
  (p:Ideal R) [p.IsPrime](hp0:p≠ ⊥)(hpmax:p≠maximalIdeal R):
  p.IsPrincipal:=by
 obtain⟨u,v,hu0,hmax,hdom,hdvr⟩:=IsSmoothLocal2D.exists_regular_params (R:=R)
 have:(Ideal.span ({u}:Set R)).IsPrime:=prime_span_u
 have hlt_max:p< maximalIdeal R:=
  lt_of_le_of_ne (IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top inferInstance)) hpmax
 by_cases hup:u∈p
 · have hle:Ideal.span ({u}:Set R)≤p:=(Ideal.span_singleton_le_iff_mem _).mpr hup
   have hu_ne_bot:Ideal.span ({u}:Set R)≠ ⊥ := by
    intro h;exact hu0 (by simpa[Ideal.span_singleton_eq_bot] using h)
   have heq:=eq_of_prime_lt_prime hu_ne_bot hlt_max hle
   exact⟨u,heq.symm⟩
 · have:Module.Finite R p:=Module.Finite.iff_fg.mpr (IsNoetherian.noetherian p)
   have hreg:IsSMulRegular p u:=by
    intro a b hab
    apply Subtype.ext
    have:u*a.1=u*b.1:=congr_arg Subtype.val hab
    exact mul_left_cancel₀ hu0 this
   have htf:Module.IsTorsionFree (R ⧸ Ideal.span ({u}:Set R)) (QuotSMulTop u p):=by
    rw[Module.isTorsionFree_iff_smul_eq_zero]
    intro r q hrq
    induction r using Quotient.inductionOn' with
    | h a=>
     induction q using Submodule.Quotient.induction_on with
     | _ x=>
      by_cases ha:a∈Ideal.span ({u}:Set R)
      · left;exact Ideal.Quotient.eq_zero_iff_mem.mpr ha
      · right
        have hmem:a•x∈(u•(⊤ : Submodule R p)):=by
         have hmk:Submodule.Quotient.mk (p:=u•(⊤ : Submodule R p)) (a•x)=0:=hrq
         exact(Submodule.Quotient.mk_eq_zero _).mp hmk
        obtain⟨y,_,hy⟩:=(Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hmem
        have hax:a*x.1=u*y.1:=(congr_arg Subtype.val hy).symm
        have hux:x.1∈Ideal.span ({u}:Set R):=by
         have hprod:a*x.1∈Ideal.span ({u}:Set R):=by
          rw[hax];exact Ideal.mul_mem_right y.1 _ (Ideal.subset_span (Set.mem_singleton u))
         exact((prime_span_u (u:=u)).mem_or_mem hprod).resolve_left ha
        obtain⟨z,hz⟩:=Ideal.mem_span_singleton.mp hux
        have hzp:z∈p:=by
         have hmem_uz:u*z∈p:=hz ▸ x.2
         exact(‹p.IsPrime›.mem_or_mem hmem_uz).resolve_left hup
        have hx_eq:x=u•(⟨z,hzp⟩:p):=Subtype.ext hz
        change Submodule.Quotient.mk (p:=u•(⊤ : Submodule R p)) x=0
        rw[Submodule.Quotient.mk_eq_zero,hx_eq]
        exact Submodule.smul_mem_pointwise_smul (⟨z,hzp⟩:p) u _ Submodule.mem_top
   have hfree:Module.Free R p:=free_of_regular_seq hu0 hmax p hreg htf
   let b:=Module.Free.chooseBasis R p
   let:Fintype (Module.Free.ChooseBasisIndex R p):=Fintype.ofFinite _
   have hcard_pos:0<Fintype.card (Module.Free.ChooseBasisIndex R p):=by
    by_contra h0
    have hcard0:Fintype.card (Module.Free.ChooseBasisIndex R p)=0:=by omega
    have:IsEmpty (Module.Free.ChooseBasisIndex R p):=Fintype.card_eq_zero_iff.mp hcard0
    have hp_bot:p= ⊥ := by
     rw[eq_bot_iff]
     intro a ha
     have hrepr:=b.sum_repr ⟨a,ha⟩
     simp only[Finset.univ_eq_empty,Finset.sum_empty] at hrepr
     exact congr_arg Subtype.val hrepr.symm
    exact hp0 hp_bot
   have hcard_le:Fintype.card (Module.Free.ChooseBasisIndex R p)≤1:=by
    by_contra hgt
    have h2:1<Fintype.card (Module.Free.ChooseBasisIndex R p):=by omega
    obtain⟨i,j,hij⟩:=Fintype.exists_pair_of_one_lt_card h2
    have hrel:(b j).1•(b i)-(b i).1•(b j)=0:=by
     apply Subtype.ext
     change (b j).1*(b i).1-(b i).1*(b j).1=0
     ring
    have hcoeff:=congr_arg (fun z=>b.repr z i) hrel
    simp only[map_sub,map_smul,map_zero,Finsupp.sub_apply,Finsupp.smul_apply,
     Basis.repr_self,Finsupp.single_eq_same,Finsupp.single_eq_of_ne hij,
     Finsupp.zero_apply,smul_eq_mul,mul_one,mul_zero,sub_zero] at hcoeff
    have hbj0:b j=0:=Subtype.ext hcoeff
    exact b.ne_zero j hbj0
   obtain⟨i₀⟩:=Fintype.card_pos_iff.mp hcard_pos
   have hall:∀i,i=i₀:=fun i=>Fintype.card_le_one_iff.mp hcard_le i i₀
   refine⟨(b i₀).1,le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr (b i₀).2)⟩
   intro a ha
   have hrepr:=b.sum_repr ⟨a,ha⟩
   have huniq:Finset.univ=({i₀}:Finset (Module.Free.ChooseBasisIndex R p)):=by
    ext i;simp[hall i]
   rw[huniq,Finset.sum_singleton] at hrepr
   rw[Ideal.mem_span_singleton]
   exact⟨b.repr ⟨a,ha⟩ i₀,by rw[mul_comm];exact(congr_arg Subtype.val hrepr).symm⟩
theorem ufd_of_smoothLocal2D[IsSmoothLocal2D R]:UniqueFactorizationMonoid R:=by
 have:WfDvdMonoid R:=IsNoetherianRing.wfDvdMonoid
 rw[UniqueFactorizationMonoid.iff_exists_prime_factors]
 intro a ha0
 by_cases ha_unit:IsUnit a
 · exact⟨0,fun _ h=>absurd h (Multiset.notMem_zero _),
    by simpa using (associated_one_iff_isUnit.mpr ha_unit).symm⟩
 have hirr_prime:∀x:R,Irreducible x→ Prime x:=by
  intro x hx
  have hx_ne:x≠0:=hx.ne_zero
  have hx_ne_top:Ideal.span ({x}:Set R)≠ ⊤ := fun htop=>
   hx.not_isUnit (Ideal.span_singleton_eq_top.mp htop)
  have hx_le_max:Ideal.span ({x}:Set R)≤ maximalIdeal R:=
   IsLocalRing.le_maximalIdeal hx_ne_top
  obtain⟨p,hp_min,_⟩:=Ideal.exists_minimalPrimes_le hx_le_max
  have hp_prime:p.IsPrime:=hp_min.1.1
  have hxp:x∈p:=hp_min.1.2 (Ideal.subset_span (Set.mem_singleton x))
  have hp0:p≠ ⊥ := fun hbot=>hx_ne (by simpa[hbot] using hxp)
  have hht_le:p.height≤1:=by
   have h:=Ideal.height_le_spanRank_toENat_of_mem_minimalPrimes (I:=Ideal.span ({x}:Set R)) p hp_min
   have hsr:(Ideal.span ({x}:Set R)).spanRank≤1:=by
    calc (Ideal.span ({x}:Set R)).spanRank
      ≤ Cardinal.mk ({x}:Set R):=Submodule.spanRank_span_le_card _
     _=1:=Cardinal.mk_singleton x
   exact h.trans (by simpa using OrderHomClass.mono Cardinal.toENat hsr)
  have hp_ne_max:p≠maximalIdeal R:=by
   intro heq
   subst heq
   have hdim:((maximalIdeal R).height:WithBot ℕ∞)=ringKrullDim R:=
    IsLocalRing.maximalIdeal_height_eq_ringKrullDim
   rw[ringKrullDim_eq_two (R:=R)] at hdim
   have h2:(maximalIdeal R).height=2:=WithBot.coe_injective hdim
   rw[h2] at hht_le
   exact absurd hht_le (by decide)
  obtain⟨π,hπ⟩:=height_one_prime_principal p hp0 hp_ne_max
  change p=Ideal.span ({π}:Set R) at hπ
  have hπx:π∣x:=Ideal.mem_span_singleton.mp (hπ ▸ hxp)
  have hπ_not_unit:¬ IsUnit π:=fun hu=>
   hp_prime.ne_top (by rw[hπ];exact Ideal.span_singleton_eq_top.mpr hu)
  obtain⟨c,rfl⟩:=hπx
  have hc_unit:IsUnit c:=(hx.isUnit_or_isUnit rfl).resolve_left hπ_not_unit
  have hπ_prime:Prime π:=by
   rw[←Ideal.span_singleton_prime (fun h0=>hp0 (by rw[hπ,h0,Ideal.span_singleton_zero])), ←hπ]
   exact hp_prime
  exact Associated.prime (⟨hc_unit.unit,rfl⟩:Associated π (π*c)) hπ_prime
 obtain⟨f,hf_irr,hf_ass⟩:=WfDvdMonoid.exists_factors a ha0
 exact⟨f,fun x hx=>hirr_prime x (hf_irr x hx),hf_ass⟩
theorem free_of_finite_normal_over_smoothLocal2D[IsSmoothLocal2D R]
  {B:Type*} [CommRing B][IsDomain B][IsIntegrallyClosed B]
  [Algebra R B][Module.Finite R B][Module.IsTorsionFree R B]:
  Module.Free R B:=by
 have:IsNoetherianRing B:=isNoetherian_of_tower R (inferInstance:IsNoetherian R B)
 obtain⟨u,v,hu0,hmax,hdom,hdvr⟩:=IsSmoothLocal2D.exists_regular_params (R:=R)
 have hreg:IsSMulRegular B u:=by
  intro a b hab
  change u•a=u•b at hab
  have h0:u•(a-b)=0:=by rw[smul_sub,hab,sub_self]
  have:=(Module.isTorsionFree_iff_smul_eq_zero.mp inferInstance) u (a-b) h0
  exact sub_eq_zero.mp (this.resolve_left hu0)
 have htf:Module.IsTorsionFree (R ⧸ Ideal.span ({u}:Set R)) (QuotSMulTop u B):=by
  rw[Module.isTorsionFree_iff_smul_eq_zero]
  intro r q hrq
  induction r using Quotient.inductionOn' with
  | h a=>
   induction q using Submodule.Quotient.induction_on with
   | _ x=>
    by_cases ha:a∈Ideal.span ({u}:Set R)
    · left;exact Ideal.Quotient.eq_zero_iff_mem.mpr ha
    · right
      have hmem:a•x∈(u•(⊤ : Submodule R B)):=by
       have hmk:Submodule.Quotient.mk (p:=u•(⊤ : Submodule R B)) (a•x)=0:=hrq
       exact(Submodule.Quotient.mk_eq_zero _).mp hmk
      obtain⟨y,_,hy⟩:=(Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hmem
      have hax:algebraMap R B a*x=algebraMap R B u*y:=by
       simpa[Algebra.smul_def] using hy.symm
      have huB0:algebraMap R B u≠0:=
       (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R B)).mpr hu0
      have hx_in:x∈Ideal.span ({algebraMap R B u}:Set B):=by
       apply mem_span_of_mem_localization_height_one huB0
       intro P hP hhtP
       by_cases huP:algebraMap R B u∈P
       · have haP_not:algebraMap R B a∉P:=by
          intro haP
          let pR:Ideal R:=P.under R
          have:pR.IsPrime:=Ideal.IsPrime.under R P
          have hu_pR:u∈pR:=huP
          have ha_pR:a∈pR:=haP
          have hpR_max:pR=maximalIdeal R:=by
           have hlt:Ideal.span ({u}:Set R)<pR:=
            lt_of_le_of_ne ((Ideal.span_singleton_le_iff_mem _).mpr hu_pR)
             (fun heq=>ha (heq ▸ ha_pR))
           have:(Ideal.span ({u}:Set R)).IsPrime:=prime_span_u
           have hu_ne_bot:Ideal.span ({u}:Set R)≠ ⊥ := by
            intro h;exact hu0 (by simpa[Ideal.span_singleton_eq_bot] using h)
           by_contra hne_max
           have hpR_lt:pR< maximalIdeal R:=
            lt_of_le_of_ne (IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top inferInstance)) hne_max
           exact hlt.ne (eq_of_prime_lt_prime hu_ne_bot hpR_lt hlt.le)
          have:Algebra.IsIntegral R B:=Algebra.IsIntegral.of_finite R B
          have:UniqueFactorizationMonoid R:=ufd_of_smoothLocal2D
          have:IsIntegrallyClosed R:=inferInstance
          have:(Ideal.span ({u}:Set R)).IsPrime:=prime_span_u
          have:P.LiesOver (maximalIdeal R):=⟨hpR_max.symm⟩
          have hlt_u:Ideal.span ({u}:Set R)< maximalIdeal R:=span_u_lt_maximalIdeal hmax
          obtain⟨Q,hQ_lt,hQ_prime,hQ_over⟩:=
           Ideal.exists_ideal_lt_liesOver_of_lt (S:=B) P hlt_u
          have hQ_ne_bot:Q≠ ⊥ := by
           intro hbot
           have huQ:algebraMap R B u∈Q:=by
            have hunder:Q.under R=Ideal.span ({u}:Set R):=hQ_over.over.symm
            have:u∈Q.under R:=hunder ▸ Ideal.subset_span (Set.mem_singleton u)
            exact this
           rw[hbot,Ideal.mem_bot] at huQ
           exact huB0 huQ
          have hQ_ht1:1≤Q.height:=by
           have hne0:Q.height≠0:=fun h0=>
            hQ_ne_bot (le_bot_iff.mp ((Ideal.height_eq_zero_iff.mp h0).2 ⟨Ideal.isPrime_bot,le_rfl⟩ bot_le))
           exact Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hne0)
          have hP_ge2:(2:ℕ∞)≤P.height:=by
           have hstep:=Ideal.height_add_one_le_of_lt_of_isPrime hQ_lt
           have:(1:ℕ∞)+1≤Q.height+1:=add_le_add hQ_ht1 le_rfl
           exact this.trans hstep
          rw[hhtP] at hP_ge2
          exact absurd hP_ge2 (by decide)
         refine⟨algebraMap R B a,haP_not, ?_⟩
         rw[hax,mul_comm];exact Ideal.mul_mem_left _ y (Ideal.subset_span (Set.mem_singleton _))
       · refine⟨algebraMap R B u,huP, ?_⟩
         rw[mul_comm];exact Ideal.mul_mem_left _ x (Ideal.subset_span (Set.mem_singleton _))
      obtain⟨z,hz⟩:=Ideal.mem_span_singleton.mp hx_in
      change Submodule.Quotient.mk (p:=u•(⊤ : Submodule R B)) x=0
      rw[Submodule.Quotient.mk_eq_zero,hz, ←Algebra.smul_def]
      exact Submodule.smul_mem_pointwise_smul z u _ Submodule.mem_top
 exact free_of_regular_seq hu0 hmax B hreg htf
instance isSmoothLocal2D_powerSeries (C:Type*) [Field C]:
  IsSmoothLocal2D (PowerSeries (PowerSeries C)) where
 exists_regular_params:=by
  let u:PowerSeries (PowerSeries C):=PowerSeries.C (PowerSeries.X:PowerSeries C)
  let v:PowerSeries (PowerSeries C):=PowerSeries.X
  have hu0:u≠0:=by
   intro h0
   have:=congr_arg (PowerSeries.constantCoeff (R:=PowerSeries C)) h0
   simp[u] at this
  have hmax:maximalIdeal (PowerSeries (PowerSeries C))=Ideal.span ({u,v}:Set _):=by
   apply le_antisymm
   · intro f hf
     rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff,PowerSeries.isUnit_iff_constantCoeff,
      PowerSeries.isUnit_iff_constantCoeff,isUnit_iff_ne_zero,not_not] at hf
     have h1:f-PowerSeries.C (PowerSeries.constantCoeff (R:=PowerSeries C) f) ∈
       Ideal.span ({v}:Set _):=by
      rw[Ideal.mem_span_singleton,PowerSeries.X_dvd_iff]
      simp
     have h2:PowerSeries.constantCoeff (R:=PowerSeries C) f ∈
       Ideal.span ({(PowerSeries.X:PowerSeries C)}:Set _):=by
      rw[Ideal.mem_span_singleton,PowerSeries.X_dvd_iff]
      exact hf
     obtain⟨h,hh⟩:=Ideal.mem_span_singleton.mp h2
     have hC:PowerSeries.C (PowerSeries.constantCoeff (R:=PowerSeries C) f) ∈
       Ideal.span ({u}:Set _):=by
      rw[hh,map_mul,Ideal.mem_span_singleton]
      exact⟨PowerSeries.C h,rfl⟩
     have hf_eq:f=PowerSeries.C (PowerSeries.constantCoeff (R:=PowerSeries C) f) +
       (f-PowerSeries.C (PowerSeries.constantCoeff (R:=PowerSeries C) f)):=by ring
     rw[hf_eq]
     exact add_mem
      (Ideal.span_mono (by simp:({u}:Set _)⊆{u,v}) hC)
      (Ideal.span_mono (by simp:({v}:Set _)⊆{u,v}) h1)
   · rw[Ideal.span_le]
     rintro _ (rfl | rfl)
     · simp only[SetLike.mem_coe,IsLocalRing.mem_maximalIdeal,mem_nonunits_iff,
        PowerSeries.isUnit_iff_constantCoeff,PowerSeries.constantCoeff_C,u]
       simp
     · simp only[SetLike.mem_coe,IsLocalRing.mem_maximalIdeal,mem_nonunits_iff,
        PowerSeries.isUnit_iff_constantCoeff,PowerSeries.constantCoeff_X,v]
       simp
  let φ:PowerSeries (PowerSeries C) →+* PowerSeries C:=
   PowerSeries.map (PowerSeries.constantCoeff (R:=C))
  have hφ_surj:Function.Surjective φ:=by
   intro g
   refine⟨PowerSeries.map PowerSeries.C g, ?_⟩
   ext n
   simp[φ]
  have hφ_ker:RingHom.ker φ=Ideal.span ({u}:Set _):=by
   ext f
   simp only[RingHom.mem_ker,Ideal.mem_span_singleton,u]
   constructor
   · intro h0
     have hcoeff:∀n:ℕ,PowerSeries.constantCoeff (R:=C) (PowerSeries.coeff n f)=0:=fun n=>by
      have:=congr_arg (PowerSeries.coeff n) h0
      simpa[φ] using this
     have hdvd:∀n:ℕ,(PowerSeries.X:PowerSeries C)∣PowerSeries.coeff n f:=fun n=>
      PowerSeries.X_dvd_iff.mpr (hcoeff n)
     choose q hq using hdvd
     refine⟨PowerSeries.mk q, ?_⟩
     ext n
     simp[hq n]
   · rintro ⟨g,rfl⟩
     ext n
     simp[φ]
  let eQ:(PowerSeries (PowerSeries C) ⧸ Ideal.span ({u}:Set _)) ≃+* PowerSeries C:=
   (Ideal.quotEquivOfEq hφ_ker.symm).trans (RingHom.quotientKerEquivOfSurjective hφ_surj)
  have hdom:IsDomain (PowerSeries (PowerSeries C) ⧸ Ideal.span ({u}:Set _)):=
   eQ.toMulEquiv.isDomain (PowerSeries C)
  exact⟨u,v,hu0,hmax,hdom,dvr_of_ringEquiv eQ.symm⟩
end IsSmoothLocal2D
section ZariskiNagataPurity
theorem finite_normal_unramified_codim1_eq_self
  {C R B:Type*} [Field C][IsAlgClosed C]
  [CommRing R][IsSmoothLocal2D R][Algebra C R]
  (hres:Function.Surjective (algebraMap C (ResidueField R)))
  [CommRing B][IsDomain B][IsLocalRing B][IsIntegrallyClosed B]
  [Algebra R B][Algebra C B][IsScalarTower C R B]
  [Module.Finite R B][Module.IsTorsionFree R B]
  (hunram:∀(p:Ideal R) [p.IsPrime],p.height=1 →
   ∀{n:ℕ} (b:Basis (Fin n) R B),Algebra.discr R b∉p):
  Function.Bijective (algebraMap R B):=by
 have:Module.Free R B:=IsSmoothLocal2D.free_of_finite_normal_over_smoothLocal2D
 let ι:=Module.Free.ChooseBasisIndex R B
 let:Fintype ι:=Fintype.ofFinite ι
 let n:ℕ:=Fintype.card ι
 let b:Basis (Fin n) R B:=(Module.Free.chooseBasis R B).reindex (Fintype.equivFin ι)
 let d:R:=Algebra.discr R b
 have hd_unit:IsUnit d:=by
  by_contra hnu
  have hdm:d∈maximalIdeal R:=(IsLocalRing.mem_maximalIdeal d).mpr (mem_nonunits_iff.mpr hnu)
  have hd0:d≠0:=by
   intro h0
   obtain⟨u,v,hu0,hmax,hdom,hdvr⟩:=IsSmoothLocal2D.exists_regular_params (R:=R)
   have:(Ideal.span ({u}:Set R)).IsPrime:=IsSmoothLocal2D.prime_span_u
   have hht:(Ideal.span ({u}:Set R)).height=1:=
    (IsSmoothLocal2D.height_eq_one_iff _).mpr ⟨fun h=>hu0 (by simpa[Ideal.span_singleton_eq_bot] using h),
     (IsSmoothLocal2D.span_u_lt_maximalIdeal hmax).ne⟩
   have h0':Algebra.discr R b=0:=h0
   exact hunram (Ideal.span ({u}:Set R)) hht b (h0' ▸ zero_mem _)
  have:UniqueFactorizationMonoid R:=IsSmoothLocal2D.ufd_of_smoothLocal2D
  obtain⟨f,hf_prime,hf_ass⟩:=UniqueFactorizationMonoid.exists_prime_factors d hd0
  have hf_ne:f≠0:=by
   intro h0
   subst h0
   simp only[Multiset.prod_zero] at hf_ass
   exact hnu (hf_ass.isUnit_iff.mp isUnit_one)
  obtain⟨π,hπ_mem⟩:=Multiset.exists_mem_of_ne_zero hf_ne
  have hπ_pr:Prime π:=hf_prime π hπ_mem
  have hπ_dvd:π∣d:=(Multiset.dvd_prod hπ_mem).trans hf_ass.dvd
  have hspan_pr:(Ideal.span ({π}:Set R)).IsPrime:=
   (Ideal.span_singleton_prime hπ_pr.ne_zero).mpr hπ_pr
  have hspan_ne_bot:Ideal.span ({π}:Set R)≠ ⊥ := by
   intro h;exact hπ_pr.ne_zero (by simpa[Ideal.span_singleton_eq_bot] using h)
  have hspan_ne_max:Ideal.span ({π}:Set R)≠maximalIdeal R:=by
   intro hmax
   have hnot_field:¬ IsField R:=by
    intro hf
    have hdim:ringKrullDim R=0:=ringKrullDim_eq_zero_of_isField hf
    rw[IsSmoothLocal2D.ringKrullDim_eq_two (R:=R)] at hdim
    exact absurd hdim (by decide)
   have hprR:(maximalIdeal R).IsPrincipal:=⟨⟨π,hmax.symm⟩⟩
   have:IsDiscreteValuationRing R:=
    ((IsDiscreteValuationRing.TFAE R hnot_field).out 5 1).mp hprR
   have h1:=IsDiscreteValuationRing.ringKrullDim_eq_one R
   rw[IsSmoothLocal2D.ringKrullDim_eq_two (R:=R)] at h1
   exact absurd h1 (by decide)
  have hht:(Ideal.span ({π}:Set R)).height=1:=
   (IsSmoothLocal2D.height_eq_one_iff _).mpr ⟨hspan_ne_bot,hspan_ne_max⟩
  exact hunram (Ideal.span ({π}:Set R)) hht b (Ideal.mem_span_singleton.mpr hπ_dvd)
 let mB:Ideal B:=(maximalIdeal R).map (algebraMap R B)
 have hmB_le:mB≤ maximalIdeal B:=by
  rw[Ideal.map_le_iff_le_comap]
  intro r hr
  rw[Ideal.mem_comap]
  by_contra hnot
  have hunitB:IsUnit (algebraMap R B r):=IsLocalRing.notMem_maximalIdeal.mp hnot
  have:Algebra.IsIntegral R B:=Algebra.IsIntegral.of_finite R B
  obtain⟨uB,huB⟩:=hunitB
  have hinv_int:IsIntegral R ((uB⁻¹:Bˣ):B):=Algebra.IsIntegral.isIntegral _
  obtain⟨p,hp_monic,hp_eval⟩:=hinv_int
  have hunitR:IsUnit r:=by

   have hdeg_pos:1≤p.natDegree:=by
    by_contra h0
    have hd0:p.natDegree=0:=by omega
    have hp1:p=1:=Polynomial.eq_one_of_monic_natDegree_zero hp_monic hd0
    rw[hp1,Polynomial.eval₂_one] at hp_eval
    exact one_ne_zero hp_eval
   let c:R:= -(∑k∈Finset.range p.natDegree,p.coeff k*r^(p.natDegree-1-k))
   have hrc:r*c=1:=by
    apply FaithfulSMul.algebraMap_injective R B
    have hmul:=congr_arg (· * algebraMap R B r^p.natDegree) hp_eval
    rw[zero_mul,Polynomial.eval₂_eq_sum_range,Finset.sum_mul,Finset.sum_range_succ,
     hp_monic.coeff_natDegree,map_one,one_mul, ←mul_pow, ←huB,Units.inv_mul,one_pow] at hmul
    have hsum_eq: ∑k∈Finset.range p.natDegree,
       algebraMap R B (p.coeff k)*((uB⁻¹:Bˣ):B)^k*(uB:B)^p.natDegree =
      algebraMap R B (r*(-c)):=by
     simp only[c,neg_neg,map_mul,map_sum,map_pow,Finset.mul_sum]
     refine Finset.sum_congr rfl fun k hk=> ?_
     have hkle:k<p.natDegree:=Finset.mem_range.mp hk
     have hpow:((uB⁻¹:Bˣ):B)^k*(uB:B)^p.natDegree =
       algebraMap R B r*algebraMap R B r^(p.natDegree-1-k):=by
      have hexp:p.natDegree=k+(1+(p.natDegree-1-k)):=by omega
      conv_lhs=>rw[hexp]
      rw[pow_add, ←mul_assoc, ←mul_pow,Units.inv_mul,one_pow,one_mul,
       pow_add,pow_one,huB]
     rw[mul_assoc,hpow]
     ring
    rw[hsum_eq,map_mul,map_neg,mul_neg] at hmul
    have h1:algebraMap R B (r*c)=1:=by
     rw[map_mul];linear_combination -hmul
    simpa using h1
   exact isUnit_iff_exists_inv.mpr ⟨c,hrc⟩
  exact(mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal r).mp hr)) hunitR
 have hmB_ne_top:mB≠ ⊤ := fun htop=>
  (maximalIdeal.isMaximal B).ne_top (top_le_iff.mp (htop ▸ hmB_le))
 let Bbar:=B ⧸ mB
 have:Nontrivial Bbar:=Ideal.Quotient.nontrivial_iff.mpr hmB_ne_top
 have:IsLocalRing Bbar:=IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun q=>by
  obtain⟨x,rfl⟩:=Ideal.Quotient.mk_surjective q
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self x with hx | h1x
  · exact Or.inl (hx.map (Ideal.Quotient.mk mB))
  · exact Or.inr (by simpa using h1x.map (Ideal.Quotient.mk mB))
 let:Algebra (ResidueField R) Bbar:=
  Ideal.Quotient.algebraQuotientOfLEComap (Ideal.map_le_iff_le_comap.mp (le_refl mB))
 have:IsScalarTower R (ResidueField R) Bbar:= .of_algebraMap_eq' rfl
 let eC:C ≃+* ResidueField R:=RingEquiv.ofBijective (algebraMap C (ResidueField R))
  ⟨(algebraMap C (ResidueField R)).injective,hres⟩
 have hφ_ker_aux:∀x:B,(∀i:Fin n,b.repr x i∈maximalIdeal R)↔x∈mB:=by
  intro x
  constructor
  · intro hx
    rw[←b.sum_repr x]
    refine sum_mem fun i _=> ?_
    rw[Algebra.smul_def]
    exact Ideal.mul_mem_right (b i) _ (Ideal.mem_map_of_mem _ (hx i))
  · intro hx
    have hx':x∈(maximalIdeal R)•(⊤ : Submodule R B):=by
     rwa[Ideal.smul_top_eq_map]
    refine Submodule.smul_induction_on (p:=fun y=> ∀i,b.repr y i∈maximalIdeal R) hx' ?_ ?_
    · intro r hr y _ i
      rw[map_smul,Finsupp.smul_apply,smul_eq_mul]
      exact Ideal.mul_mem_right _ _ hr
    · intro y₁ y₂ h₁ h₂ i
      rw[map_add,Finsupp.add_apply]
      exact add_mem (h₁ i) (h₂ i)
 let bbar:Basis (Fin n) (ResidueField R) Bbar:=by
  let φ:Bbar →ₗ[ResidueField R] (Fin n→ResidueField R):=
   { toFun:=fun q=>Quotient.liftOn' q (fun x i=>residue R (b.repr x i)) (fun x₁ x₂ h=>by
      have hsub:x₁-x₂∈mB:=(Submodule.quotientRel_def mB).mp h
      funext i
      rw[←sub_eq_zero, ←map_sub, ←Finsupp.sub_apply, ←map_sub,
       IsLocalRing.residue_eq_zero_iff]
      exact(hφ_ker_aux (x₁-x₂)).mpr hsub i)
     map_add':=fun q₁ q₂=>Quotient.inductionOn' q₁ fun x₁=>Quotient.inductionOn' q₂ fun x₂=>by
      funext i;change residue R (b.repr (x₁+x₂) i)=residue R (b.repr x₁ i)+residue R (b.repr x₂ i)
      rw[map_add,Finsupp.add_apply,map_add]
     map_smul':=fun c q=>by
      obtain⟨r,rfl⟩:=Ideal.Quotient.mk_surjective c
      obtain⟨x,rfl⟩:=Ideal.Quotient.mk_surjective q
      have hsc:(Ideal.Quotient.mk (maximalIdeal R) r:ResidueField R)•Ideal.Quotient.mk mB x =
        Ideal.Quotient.mk mB (r•x):=by
       rw[Algebra.smul_def,Algebra.smul_def]
       change algebraMap (ResidueField R) Bbar (algebraMap R (ResidueField R) r) *
         algebraMap B Bbar x=algebraMap B Bbar (algebraMap R B r*x)
       rw[←IsScalarTower.algebraMap_apply R (ResidueField R) Bbar,
        IsScalarTower.algebraMap_apply R B Bbar,map_mul]
      change Quotient.liftOn' ((Ideal.Quotient.mk (maximalIdeal R) r:ResidueField R)•Ideal.Quotient.mk mB x) _ _=_
      rw[hsc]
      funext i
      change residue R (b.repr (r•x) i)=residue R r*residue R (b.repr x i)
      rw[map_smul,Finsupp.smul_apply,smul_eq_mul,map_mul] }
  have hφ_inj:Function.Injective φ:=by
   rw[injective_iff_map_eq_zero]
   intro q hq
   induction q using Quotient.inductionOn' with
   | h x=>
    change Ideal.Quotient.mk mB x=0
    rw[Ideal.Quotient.eq_zero_iff_mem, ←hφ_ker_aux]
    intro i
    exact(IsLocalRing.residue_eq_zero_iff _).mp (congr_fun hq i)
  have hφ_surj:Function.Surjective φ:=by
   intro f
   choose r hr using fun i=>residue_surjective (f i)
   refine⟨Ideal.Quotient.mk mB (∑i,r i•b i), ?_⟩
   funext i
   change residue R ((Finsupp.lapply i:(Fin n →₀ R) →ₗ[R] R) (b.repr (∑j,r j•b j)))=f i
   rw[map_sum,map_sum,Finset.sum_eq_single i]
   · simp[hr i]
   · intro j _ hji;simp[Finsupp.single_eq_of_ne hji.symm]
   · intro hnot;exact absurd (Finset.mem_univ i) hnot
  exact Basis.ofEquivFun (LinearEquiv.ofBijective φ ⟨hφ_inj,hφ_surj⟩)
 have hbbar_apply:∀i:Fin n,bbar i=Ideal.Quotient.mk mB (b i):=by
  intro i
  apply(bbar.repr).injective
  ext j
  simp only[Basis.repr_self,bbar,Basis.ofEquivFun_repr_apply]
  change Finsupp.single i (1:ResidueField R) j=residue R (b.repr (b i) j)
  rw[Basis.repr_self]
  by_cases hji:j=i
  · subst hji;simp
  · simp[Finsupp.single_eq_of_ne hji]
 have htr_red:∀x:B,
   Algebra.trace (ResidueField R) Bbar (Ideal.Quotient.mk mB x) =
    residue R (Algebra.trace R B x):=by
  intro x
  rw[Algebra.trace_eq_matrix_trace bbar,Algebra.trace_eq_matrix_trace b]
  simp only[Matrix.trace,Matrix.diag,map_sum]
  refine Finset.sum_congr rfl fun i _=> ?_
  rw[Algebra.leftMulMatrix_apply,Algebra.leftMulMatrix_apply,
   LinearMap.toMatrix_apply,LinearMap.toMatrix_apply]
  change bbar.repr (Ideal.Quotient.mk mB x*bbar i) i=residue R (b.repr (x*b i) i)
  rw[hbbar_apply i, ←map_mul]
  rfl
 have hdiscr_ne:Algebra.discr (ResidueField R) bbar≠0:=by
  have heq:Algebra.discr (ResidueField R) bbar=residue R d:=by
   simp only[Algebra.discr_def,d,Algebra.traceMatrix,Matrix.det_apply,Matrix.of_apply,map_sum]
   refine Finset.sum_congr rfl fun σ _=> ?_
   rw[Units.smul_def,Units.smul_def,map_zsmul,map_prod]
   congr 1
   refine Finset.prod_congr rfl fun i _=> ?_
   change Algebra.trace (ResidueField R) Bbar (bbar (σ i)*bbar i) =
    residue R (Algebra.trace R B (b (σ i)*b i))
   rw[hbbar_apply,hbbar_apply, ←map_mul,htr_red]
  rw[heq]
  intro h0
  exact(mem_nonunits_iff.mp ((IsLocalRing.residue_eq_zero_iff d).mp h0)) hd_unit
 have:FiniteDimensional (ResidueField R) Bbar:=Module.Finite.of_basis bbar
 have hmax_bot:maximalIdeal Bbar= ⊥ := by
  rw[eq_bot_iff]
  intro z hz
  have hz_nilp:IsNilpotent z:=by
   let f:ℕ→ Submodule (ResidueField R) Bbar:=fun k=>
    (Ideal.span ({z^k}:Set Bbar)).restrictScalars (ResidueField R)
   have hanti:∀k:ℕ,f (k+1)≤f k:=fun k x hx=>by
    obtain⟨a,rfl⟩:=Ideal.mem_span_singleton.mp hx
    exact Ideal.mem_span_singleton.mpr ⟨z*a,by rw[pow_succ];ring⟩
   have hex:∃k:ℕ,Module.finrank (ResidueField R) (f (k+1)) =
     Module.finrank (ResidueField R) (f k):=by
    by_contra hall
    push Not at hall
    have hdrop:∀k:ℕ,Module.finrank (ResidueField R) (f k)+k ≤
      Module.finrank (ResidueField R) (f 0):=by
     intro k
     induction k with
     | zero=>simp
     | succ k ih=>
      have hle:Module.finrank (ResidueField R) (f (k+1)) ≤
        Module.finrank (ResidueField R) (f k):=
       Submodule.finrank_mono (hanti k)
      have hne:=hall k
      omega
    have:=hdrop (Module.finrank (ResidueField R) (f 0)+1)
    omega
   obtain⟨k,hk⟩:=hex
   have heq:f (k+1)=f k:=Submodule.eq_of_le_of_finrank_eq (hanti k) hk
   have hmem:z^k∈f (k+1):=by
    rw[heq];exact Ideal.subset_span (Set.mem_singleton _)
   obtain⟨w,hw⟩:=Ideal.mem_span_singleton.mp hmem
   have hmul:z^k*(1-z*w)=0:=by
    calc z^k*(1-z*w)=z^k-z^(k+1)*w:=by rw[pow_succ];ring
     _=0:=sub_eq_zero.mpr hw
   have hunit:IsUnit (1-z*w):=by
    rw[←IsLocalRing.notMem_maximalIdeal]
    intro h1zw
    have hzw:z*w∈maximalIdeal Bbar:=Ideal.mul_mem_right w _ hz
    have h1:(1:Bbar)∈maximalIdeal Bbar:=by
     have:(1:Bbar)=(1-z*w)+z*w:=by ring
     rw[this];exact add_mem h1zw hzw
    exact(maximalIdeal.isMaximal Bbar).ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
   exact⟨k,hunit.mul_left_eq_zero.mp hmul⟩
  have htr0:∀i:Fin n,Algebra.trace (ResidueField R) Bbar (z*bbar i)=0:=by
   intro i
   have hnilp_i:IsNilpotent (z*bbar i):=Commute.isNilpotent_mul_right (Commute.all z _) hz_nilp
   exact isNilpotent_iff_eq_zero.mp (Algebra.isNilpotent_trace_of_isNilpotent hnilp_i)
  have hmulVec0:(Algebra.traceMatrix (ResidueField R) bbar).mulVec (fun j=>bbar.repr z j)=0:=by
   funext i
   simp only[Matrix.mulVec,dotProduct,Pi.zero_apply]
   have hsum: ∑j:Fin n,Algebra.traceMatrix (ResidueField R) bbar i j*bbar.repr z j =
     Algebra.trace (ResidueField R) Bbar (z*bbar i):=by
    conv_rhs=>rw[←bbar.sum_repr z,Finset.sum_mul,map_sum]
    refine Finset.sum_congr rfl fun j _=> ?_
    rw[smul_mul_assoc,LinearMap.map_smul,smul_eq_mul,mul_comm (bbar.repr z j)]
    change Algebra.trace (ResidueField R) Bbar (bbar i*bbar j)*bbar.repr z j =
     Algebra.trace (ResidueField R) Bbar (bbar j*bbar i)*bbar.repr z j
    rw[mul_comm (bbar i)]
   rw[hsum,htr0 i]
  have hdet_u:IsUnit (Algebra.traceMatrix (ResidueField R) bbar).det:=
   IsUnit.mk0 _ hdiscr_ne
  have hrepr0:(fun j=>bbar.repr z j)=0:=by
   have hmul:=congr_arg ((Algebra.traceMatrix (ResidueField R) bbar)⁻¹.mulVec) hmulVec0
   rw[Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hdet_u,Matrix.one_mulVec,
    Matrix.mulVec_zero] at hmul
   exact hmul
  rw[←bbar.sum_repr z]
  exact Finset.sum_eq_zero fun j _=>by rw[congr_fun hrepr0 j,Pi.zero_apply,zero_smul]
 let:Field Bbar:=(IsLocalRing.isField_iff_maximalIdeal_eq.mpr hmax_bot).toField
 have hfin1:Module.finrank (ResidueField R) Bbar=1:=by
  have hsurj_C:Function.Surjective (algebraMap (ResidueField R) Bbar):=by
   intro x
   have hint_res:IsIntegral (ResidueField R) x:=Algebra.IsIntegral.isIntegral x
   have halgC:(algebraMap (ResidueField R) Bbar).comp eC.toRingHom=algebraMap C Bbar:=by
    ext c
    change algebraMap (ResidueField R) Bbar (algebraMap R (ResidueField R) (algebraMap C R c)) =
     algebraMap B Bbar (algebraMap C B c)
    rw[←IsScalarTower.algebraMap_apply R (ResidueField R) Bbar,
     IsScalarTower.algebraMap_apply R B Bbar, ←IsScalarTower.algebraMap_apply C R B]
   have hint_C:IsIntegral C x:=by
    obtain⟨p,hp_monic,hp_eval⟩:=hint_res
    refine⟨p.map eC.symm.toRingHom,hp_monic.map _, ?_⟩
    rw[Polynomial.eval₂_map]
    have hcomp:(algebraMap C Bbar).comp eC.symm.toRingHom=algebraMap (ResidueField R) Bbar:=by
     rw[←halgC,RingHom.comp_assoc,RingEquiv.toRingHom_eq_coe,RingEquiv.toRingHom_eq_coe,
      RingEquiv.comp_symm,RingHom.comp_id]
    rw[hcomp]
    exact hp_eval
   have hdeg1:(minpoly C x).degree=1:=
    IsAlgClosed.degree_eq_one_of_irreducible C (minpoly.irreducible hint_C)
   have haeval:Polynomial.aeval x (minpoly C x)=0:=minpoly.aeval C x
   rw[Polynomial.eq_X_add_C_of_degree_eq_one hdeg1,(minpoly.monic hint_C).leadingCoeff,
    map_one,one_mul,map_add,Polynomial.aeval_X,Polynomial.aeval_C,
    add_eq_zero_iff_eq_neg] at haeval
   exact⟨eC (-(minpoly C x).coeff 0),by
    have h:=RingHom.congr_fun halgC (-(minpoly C x).coeff 0)
    simpa[map_neg, ←haeval] using h⟩
  have hle:Module.finrank (ResidueField R) Bbar≤Module.finrank (ResidueField R) (ResidueField R):=by
   have h:=LinearMap.finrank_range_add_finrank_ker (Algebra.linearMap (ResidueField R) Bbar)
   rw[LinearMap.range_eq_top.mpr hsurj_C,finrank_top] at h
   omega
  have hpos:1≤Module.finrank (ResidueField R) Bbar:=Module.finrank_pos
  rw[Module.finrank_self] at hle
  omega
 have hn1:n=1:=by
  have hcard:=Module.finrank_eq_card_basis bbar
  rw[Fintype.card_fin,hfin1] at hcard
  exact hcard.symm
 let i₀:Fin n:=⟨0,by omega⟩
 have hall:∀i:Fin n,i=i₀:=fun i=>Fin.ext (by omega)
 have huniq:(Finset.univ:Finset (Fin n))={i₀}:=by ext i;simp[hall i]
 have h1_repr:(1:B)=b.repr 1 i₀•b i₀:=by
  have h:=b.sum_repr 1
  rw[huniq,Finset.sum_singleton] at h
  exact h.symm
 have hc_unit:IsUnit (b.repr 1 i₀):=by
  rw[←IsLocalRing.notMem_maximalIdeal]
  intro hcm
  have h1_mB:(1:B)∈mB:=by
   rw[h1_repr,Algebra.smul_def]
   exact Ideal.mul_mem_right (b i₀) _ (Ideal.mem_map_of_mem _ hcm)
  exact hmB_ne_top (Ideal.eq_top_of_isUnit_mem mB h1_mB isUnit_one)
 refine⟨FaithfulSMul.algebraMap_injective R B,fun x=> ?_⟩
 have hx_repr:x=b.repr x i₀•b i₀:=by
  have h:=b.sum_repr x
  rw[huniq,Finset.sum_singleton] at h
  exact h.symm
 obtain⟨u_c,hu_c⟩:=hc_unit
 refine⟨b.repr x i₀*(u_c⁻¹:Rˣ), ?_⟩
 have hbi0:b i₀=((u_c⁻¹:Rˣ):R)•(1:B):=by
  calc b i₀=((u_c⁻¹:Rˣ):R)•((u_c:R)•b i₀):=by rw[smul_smul];simp
   _=((u_c⁻¹:Rˣ):R)•(1:B):=by rw[hu_c, ←h1_repr]
 have hx_eq:x=(b.repr x i₀*(u_c⁻¹:Rˣ))•(1:B):=by
  calc x=b.repr x i₀•b i₀:=hx_repr
   _=b.repr x i₀•(((u_c⁻¹:Rˣ):R)•(1:B)):=by rw[hbi0]
   _=(b.repr x i₀*(u_c⁻¹:Rˣ))•(1:B):=by rw[smul_smul]
 rw[Algebra.smul_def,mul_one] at hx_eq
 exact hx_eq.symm
end ZariskiNagataPurity
section LocalIntersectionLength
theorem IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair
  {R:Type*} [CommRing R][IsSmoothLocal2D R]{u v:R}
  (hmax:maximalIdeal R=Ideal.span ({u,v}:Set R)):
  u≠0∧Prime u∧v∉Ideal.span ({u}:Set R) ∧
   ∃(_:IsDomain (R ⧸ Ideal.span ({u}:Set R))),
    IsDiscreteValuationRing (R ⧸ Ideal.span ({u}:Set R)):=by
 have hsf2:(maximalIdeal R).spanFinrank=2:=by
  have h:=IsRegularLocalRing.spanFinrank_maximalIdeal (R:=R)
  rw[IsSmoothLocal2D.ringKrullDim_eq_two (R:=R)] at h
  exact_mod_cast h
 have hu_not_sq:u∉maximalIdeal R^2:=by
  intro hu_sq
  have hle:maximalIdeal R≤Ideal.span ({v}:Set R)⊔maximalIdeal R•maximalIdeal R:=by
   conv_lhs=>rw[hmax]
   rw[Ideal.span_le]
   rintro x (hx | hx)
   · rw[hx];exact Submodule.mem_sup_right (by simpa[pow_two,smul_eq_mul] using hu_sq)
   · rw[hx];exact Submodule.mem_sup_left (Ideal.subset_span (Set.mem_singleton v))
  have hnak:maximalIdeal R≤Ideal.span ({v}:Set R):=
   Submodule.le_of_le_smul_of_le_jacobson ((maximalIdeal R).fg_of_isNoetherianRing)
    (IsLocalRing.ringJacobson_eq_maximalIdeal R).ge hle
  have hspan_v:maximalIdeal R=Ideal.span ({v}:Set R):=
   le_antisymm hnak (by rw[hmax];exact Ideal.span_mono (by simp))
  have hsf1:(maximalIdeal R).spanFinrank≤1:=by
   rw[hspan_v]
   calc (Ideal.span ({v}:Set R)).spanFinrank
     ≤ ({v}:Set R).ncard:=Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_singleton v)
    _=1:=Set.ncard_singleton v
  omega
 have hu0:u≠0:=fun h0=>hu_not_sq (h0 ▸ zero_mem _)
 have hu_max:u∈maximalIdeal R:=by rw[hmax];exact Ideal.subset_span (by simp)
 have hu_irr:Irreducible u:=by
  refine⟨mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal u).mp hu_max), ?_⟩
  intro a b hab
  by_contra hneither
  push Not at hneither
  have ha:a∈maximalIdeal R:=(IsLocalRing.mem_maximalIdeal a).mpr (mem_nonunits_iff.mpr hneither.1)
  have hb:b∈maximalIdeal R:=(IsLocalRing.mem_maximalIdeal b).mpr (mem_nonunits_iff.mpr hneither.2)
  have:u∈maximalIdeal R^2:=by
   rw[hab,pow_two];exact Ideal.mul_mem_mul ha hb
  exact hu_not_sq this
 have:UniqueFactorizationMonoid R:=IsSmoothLocal2D.ufd_of_smoothLocal2D
 have hu_prime:Prime u:=UniqueFactorizationMonoid.irreducible_iff_prime.mp hu_irr
 have hspan_prime:(Ideal.span ({u}:Set R)).IsPrime:=
  (Ideal.span_singleton_prime hu0).mpr hu_prime
 have hdom:IsDomain (R ⧸ Ideal.span ({u}:Set R)):=
  (Ideal.Quotient.isDomain_iff_prime _).mpr hspan_prime
 have hv_not:v∉Ideal.span ({u}:Set R):=by
  intro hv
  have hspan_u:maximalIdeal R=Ideal.span ({u}:Set R):=by
   apply le_antisymm
   · rw[hmax,Ideal.span_le]
     rintro x (hx | hx)
     · rw[hx];exact Ideal.subset_span (Set.mem_singleton u)
     · rw[hx];exact hv
   · rw[hmax];exact Ideal.span_mono (by simp)
  have hsf1:(maximalIdeal R).spanFinrank≤1:=by
   rw[hspan_u]
   calc (Ideal.span ({u}:Set R)).spanFinrank
     ≤ ({u}:Set R).ncard:=Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_singleton u)
    _=1:=Set.ncard_singleton u
  omega
 have:IsLocalRing (R ⧸ Ideal.span ({u}:Set R)):=
  IsLocalRing.of_surjective' (Ideal.Quotient.mk (Ideal.span ({u}:Set R))) Ideal.Quotient.mk_surjective
 have:IsNoetherianRing (R ⧸ Ideal.span ({u}:Set R)):=isNoetherianRing_of_surjective R _ _ Ideal.Quotient.mk_surjective
 have hmaxQ:maximalIdeal (R ⧸ Ideal.span ({u}:Set R)) =
   Ideal.span ({Ideal.Quotient.mk (Ideal.span ({u}:Set R)) v}:Set _):=by
  apply le_antisymm
  · intro q hq
    obtain⟨x,rfl⟩:=Ideal.Quotient.mk_surjective q
    have hx_max:x∈maximalIdeal R:=by
     by_contra hnot
     have hx_unit:IsUnit x:=IsLocalRing.notMem_maximalIdeal.mp hnot
     exact(mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal _).mp hq))
      (hx_unit.map (Ideal.Quotient.mk (Ideal.span ({u}:Set R))))
    rw[hmax,Ideal.mem_span_pair] at hx_max
    obtain⟨a,b,hab⟩:=hx_max
    rw[Ideal.mem_span_singleton]
    refine⟨Ideal.Quotient.mk _ b, ?_⟩
    have hu_mk:Ideal.Quotient.mk (Ideal.span ({u}:Set R)) u=0:=
     Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton u))
    rw[←hab,map_add,map_mul,map_mul,hu_mk,mul_zero,zero_add,mul_comm]
  · rw[Ideal.span_singleton_le_iff_mem]
    have hv_max:v∈maximalIdeal R:=by rw[hmax];exact Ideal.subset_span (by simp)
    by_contra hnot
    have hunitQ:IsUnit (Ideal.Quotient.mk (Ideal.span ({u}:Set R)) v):=
     IsLocalRing.notMem_maximalIdeal.mp hnot
    obtain⟨wQ,hwQ⟩:=isUnit_iff_exists_inv.mp hunitQ
    obtain⟨w,rfl⟩:=Ideal.Quotient.mk_surjective wQ
    rw[←map_mul, ←map_one (Ideal.Quotient.mk (Ideal.span ({u}:Set R))),
     Ideal.Quotient.eq] at hwQ
    have hsub:v*w-1∈maximalIdeal R:=
     (by rw[hmax];exact Ideal.span_mono (by simp):Ideal.span ({u}:Set R)≤ maximalIdeal R) hwQ
    have h1:(1:R)∈maximalIdeal R:=by
     have:(1:R)=v*w-(v*w-1):=by ring
     rw[this];exact sub_mem (Ideal.mul_mem_right w _ hv_max) hsub
    exact(maximalIdeal.isMaximal R).ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
 have hnot_field:¬ IsField (R ⧸ Ideal.span ({u}:Set R)):=by
  intro hf
  have hbot:maximalIdeal (R ⧸ Ideal.span ({u}:Set R))= ⊥ :=
   IsLocalRing.isField_iff_maximalIdeal_eq.mp hf
  have hv_zero:Ideal.Quotient.mk (Ideal.span ({u}:Set R)) v=0:=by
   have:Ideal.Quotient.mk (Ideal.span ({u}:Set R)) v∈maximalIdeal (R ⧸ Ideal.span ({u}:Set R)):=by
    rw[hmaxQ];exact Ideal.subset_span (Set.mem_singleton _)
   rwa[hbot,Ideal.mem_bot] at this
  exact hv_not (Ideal.Quotient.eq_zero_iff_mem.mp hv_zero)
 have hprQ:(maximalIdeal (R ⧸ Ideal.span ({u}:Set R))).IsPrincipal:=⟨⟨Ideal.Quotient.mk _ v,hmaxQ⟩⟩
 have hdvr:IsDiscreteValuationRing (R ⧸ Ideal.span ({u}:Set R)):=
  ((IsDiscreteValuationRing.TFAE _ hnot_field).out 5 1).mp hprQ
 exact⟨hu0,hu_prime,hv_not,hdom,hdvr⟩
theorem isSmoothLocal2D_of_adicCompletion
  {R:Type*} [CommRing R][IsLocalRing R][IsNoetherianRing R][IsDomain R]
  (hhat:IsSmoothLocal2D (AdicCompletion (maximalIdeal R) R)):
  IsSmoothLocal2D R:=by
 classical
 let Rhat:=AdicCompletion (maximalIdeal R) R
 have hsfR:(maximalIdeal R).spanFinrank=2:=by
  rw[←AdicCompletion.spanFinrank_maximalIdeal_eq (R:=R)]
  have h:=IsRegularLocalRing.spanFinrank_maximalIdeal (R:=Rhat)
  rw[IsSmoothLocal2D.ringKrullDim_eq_two (R:=Rhat)] at h
  exact_mod_cast h
 obtain⟨s,hs_card,hs_span⟩:=
  Submodule.FG.exists_span_finset_card_eq_spanFinrank ((maximalIdeal R).fg_of_isNoetherianRing)
 rw[hsfR] at hs_card
 obtain⟨u,v,_,hs_eq⟩:=Finset.card_eq_two.mp hs_card
 have hmaxR:maximalIdeal R=Ideal.span ({u,v}:Set R):=by
  rw[hs_eq] at hs_span
  simpa[Finset.coe_pair] using hs_span.symm
 have hmaxHat:maximalIdeal Rhat=Ideal.span ({algebraMap R Rhat u,algebraMap R Rhat v}:Set Rhat):=by
  have h1:=congr_arg (Ideal.map (algebraMap R Rhat)) hmaxR
  rw[←AdicCompletion.maximalIdeal_eq_map (R:=R)] at h1
  rw[h1,Ideal.map_span]
  simp
 obtain⟨huhat0,huhat_prime,hvhat_not,_,_⟩:=
  IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair hmaxHat
 have hu0:u≠0:=fun h0=>huhat0 (by rw[h0,map_zero])
 have:Module.Flat R Rhat:=AdicCompletion.flat_of_isNoetherian (maximalIdeal R)
 have:Module.FaithfullyFlat R Rhat:=Module.FaithfullyFlat.of_flat_of_isLocalHom
 have hmap_u:(Ideal.span ({u}:Set R)).map (algebraMap R Rhat) =
   Ideal.span ({algebraMap R Rhat u}:Set Rhat):=by
  rw[Ideal.map_span,Set.image_singleton]
 have hcomap_u:(Ideal.span ({algebraMap R Rhat u}:Set Rhat)).comap (algebraMap R Rhat) =
   Ideal.span ({u}:Set R):=by
  rw[←hmap_u,Ideal.comap_map_eq_self_of_faithfullyFlat]
 have hspan_hat_prime:(Ideal.span ({algebraMap R Rhat u}:Set Rhat)).IsPrime:=
  (Ideal.span_singleton_prime huhat0).mpr huhat_prime
 have hspan_u_prime:(Ideal.span ({u}:Set R)).IsPrime:=by
  rw[←hcomap_u]
  exact Ideal.IsPrime.comap (algebraMap R Rhat)
 have hdom:IsDomain (R ⧸ Ideal.span ({u}:Set R)):=
  (Ideal.Quotient.isDomain_iff_prime _).mpr hspan_u_prime
 have hv_not:v∉Ideal.span ({u}:Set R):=fun hv=>
  hvhat_not (by rw[←hcomap_u,Ideal.mem_comap] at hv;exact hv)
 have:IsLocalRing (R ⧸ Ideal.span ({u}:Set R)):=
  IsLocalRing.of_surjective' (Ideal.Quotient.mk (Ideal.span ({u}:Set R))) Ideal.Quotient.mk_surjective
 have:IsNoetherianRing (R ⧸ Ideal.span ({u}:Set R)):=
  isNoetherianRing_of_surjective R _ _ Ideal.Quotient.mk_surjective
 have hmaxQ:maximalIdeal (R ⧸ Ideal.span ({u}:Set R)) =
   Ideal.span ({Ideal.Quotient.mk (Ideal.span ({u}:Set R)) v}:Set _):=by
  apply le_antisymm
  · intro q hq
    obtain⟨x,rfl⟩:=Ideal.Quotient.mk_surjective q
    have hx_max:x∈maximalIdeal R:=by
     by_contra hnot
     exact(mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal _).mp hq))
      ((IsLocalRing.notMem_maximalIdeal.mp hnot).map (Ideal.Quotient.mk _))
    rw[hmaxR,Ideal.mem_span_pair] at hx_max
    obtain⟨a,b,hab⟩:=hx_max
    rw[Ideal.mem_span_singleton]
    refine⟨Ideal.Quotient.mk _ b, ?_⟩
    have hu_mk:Ideal.Quotient.mk (Ideal.span ({u}:Set R)) u=0:=
     Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton u))
    rw[←hab,map_add,map_mul,map_mul,hu_mk,mul_zero,zero_add,mul_comm]
  · rw[Ideal.span_singleton_le_iff_mem]
    have hv_max:v∈maximalIdeal R:=by rw[hmaxR];exact Ideal.subset_span (by simp)
    by_contra hnot
    obtain⟨wQ,hwQ⟩:=isUnit_iff_exists_inv.mp (IsLocalRing.notMem_maximalIdeal.mp hnot)
    obtain⟨w,rfl⟩:=Ideal.Quotient.mk_surjective wQ
    rw[←map_mul, ←map_one (Ideal.Quotient.mk (Ideal.span ({u}:Set R))),
     Ideal.Quotient.eq] at hwQ
    have hsub:v*w-1∈maximalIdeal R:=
     (by rw[hmaxR];exact Ideal.span_mono (by simp):Ideal.span ({u}:Set R)≤ maximalIdeal R) hwQ
    have h1:(1:R)∈maximalIdeal R:=by
     have:(1:R)=v*w-(v*w-1):=by ring
     rw[this];exact sub_mem (Ideal.mul_mem_right w _ hv_max) hsub
    exact(maximalIdeal.isMaximal R).ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
 have hnot_field:¬ IsField (R ⧸ Ideal.span ({u}:Set R)):=by
  intro hf
  have hbot:maximalIdeal (R ⧸ Ideal.span ({u}:Set R))= ⊥ :=
   IsLocalRing.isField_iff_maximalIdeal_eq.mp hf
  have hv_zero:Ideal.Quotient.mk (Ideal.span ({u}:Set R)) v=0:=by
   have:Ideal.Quotient.mk (Ideal.span ({u}:Set R)) v∈maximalIdeal (R ⧸ Ideal.span ({u}:Set R)):=by
    rw[hmaxQ];exact Ideal.subset_span (Set.mem_singleton _)
   rwa[hbot,Ideal.mem_bot] at this
  exact hv_not (Ideal.Quotient.eq_zero_iff_mem.mp hv_zero)
 have hprQ:(maximalIdeal (R ⧸ Ideal.span ({u}:Set R))).IsPrincipal:=⟨⟨Ideal.Quotient.mk _ v,hmaxQ⟩⟩
 have hdvr:IsDiscreteValuationRing (R ⧸ Ideal.span ({u}:Set R)):=
  ((IsDiscreteValuationRing.TFAE _ hnot_field).out 5 1).mp hprQ
 exact⟨⟨u,v,hu0,hmaxR,hdom,hdvr⟩⟩
noncomputable def localInterLength(R:Type*)[CommRing R](f g:R):ℕ:=
 (Module.length R (R ⧸ Ideal.span ({f,g}:Set R))).toNat
lemma localInterLength_comm(R:Type*)[CommRing R](f g:R):
  localInterLength R f g=localInterLength R g f:=by
 unfold localInterLength
 rw[Set.pair_comm f g]
lemma localInterLength_unit_left(R:Type*)[CommRing R]{f:R}(hf:IsUnit f)(g:R):
  localInterLength R f g=0:=by
 have htop:Ideal.span ({f,g}:Set R)= ⊤ :=
  Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) hf
 have:Subsingleton (R ⧸ Ideal.span ({f,g}:Set R)):=by
  rw[htop];exact Submodule.Quotient.subsingleton_iff.mpr rfl
 simp[localInterLength,Module.length_eq_zero]
lemma localInterLength_params{R:Type*} [CommRing R][IsLocalRing R]{u v:R}
  (hmax:maximalIdeal R=Ideal.span ({u,v}:Set R)):
  localInterLength R u v=1:=by
 have h1:Module.length R (R ⧸ Ideal.span ({u,v}:Set R))=1:=by
  rw[←hmax]
  change Module.length R (ResidueField R)=1
  rw[Module.length_eq_one_iff]
  rw[isSimpleModule_iff_isSimpleModule_of_algebraMap_surjective
   (S:=ResidueField R) Ideal.Quotient.mk_surjective]
  exact instIsSimpleModule _
 simp[localInterLength,h1]
theorem length_quotient_span_pair_ne_top
  {R:Type*} [CommRing R][IsSmoothLocal2D R]{f g:R}(hf:f≠0)
  (hcop:∀(p:Ideal R) [p.IsPrime],p.height=1→ ¬ (f∈p∧g∈p)):
  Module.length R (R ⧸ Ideal.span ({f,g}:Set R))≠ ⊤ := by
 let I:Ideal R:=Ideal.span ({f,g}:Set R)
 by_cases hI:I= ⊤
 · have:Subsingleton (R ⧸ I):=Submodule.Quotient.subsingleton_iff.mpr hI
   simp[Module.length_eq_zero]
 have:IsNoetherianRing (R ⧸ I):=isNoetherianRing_of_surjective R _ _ Ideal.Quotient.mk_surjective
 have hdim0:Ring.KrullDimLE 0 (R ⧸ I):=by
  rw[Ring.KrullDimLE,Order.krullDimLE_iff,Order.krullDim,iSup_le_iff]
  intro s
  by_contra hgt
  have hpos:0<s.length:=by
   have:¬ (s.length≤0):=fun h=>hgt (by exact_mod_cast h)
   omega
  let p0:Ideal (R ⧸ I):=(s ⟨0,by omega⟩).asIdeal
  let p1:Ideal (R ⧸ I):=(s ⟨1,by omega⟩).asIdeal
  have hp0_lt:p0<p1:=s.step ⟨0,hpos⟩
  have hP0_eq:p0.comap (Ideal.Quotient.mk I)=maximalIdeal R:=by
   let P0:=p0.comap (Ideal.Quotient.mk I)
   have hP0_prime:P0.IsPrime:=Ideal.IsPrime.comap _
   have hI_le:I≤P0:=by
    intro x hx
    rw[Ideal.mem_comap,Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact zero_mem _
   have hfP0:f∈P0:=hI_le (Ideal.subset_span (by simp))
   have hgP0:g∈P0:=hI_le (Ideal.subset_span (by simp))
   have hP0_ne_bot:P0≠ ⊥ := fun hbot=>hf (by simpa[hbot] using hfP0)
   by_contra hne_max
   have hht1:P0.height=1:=
    (IsSmoothLocal2D.height_eq_one_iff P0).mpr ⟨hP0_ne_bot,hne_max⟩
   exact hcop P0 hht1 ⟨hfP0,hgP0⟩
  have hP1_eq:p1.comap (Ideal.Quotient.mk I)=maximalIdeal R:=by
   let P1:=p1.comap (Ideal.Quotient.mk I)
   have hP1_prime:P1.IsPrime:=Ideal.IsPrime.comap _
   have hI_le:I≤P1:=by
    intro x hx
    rw[Ideal.mem_comap,Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact zero_mem _
   have hfP1:f∈P1:=hI_le (Ideal.subset_span (by simp))
   have hgP1:g∈P1:=hI_le (Ideal.subset_span (by simp))
   have hP1_ne_bot:P1≠ ⊥ := fun hbot=>hf (by simpa[hbot] using hfP1)
   by_contra hne_max
   have hht1:P1.height=1:=
    (IsSmoothLocal2D.height_eq_one_iff P1).mpr ⟨hP1_ne_bot,hne_max⟩
   exact hcop P1 hht1 ⟨hfP1,hgP1⟩
  have hpeq:p0=p1:=by
   ext q
   obtain⟨x,rfl⟩:=Ideal.Quotient.mk_surjective q
   change x∈p0.comap (Ideal.Quotient.mk I)↔x∈p1.comap (Ideal.Quotient.mk I)
   rw[hP0_eq,hP1_eq]
  exact hp0_lt.ne hpeq
 have:IsArtinianRing (R ⧸ I):=isArtinianRing_iff_krullDimLE_zero.mpr hdim0
 have:IsArtinian R (R ⧸ I):=
  isArtinian_of_surjective_algebraMap (Ideal.Quotient.mk_surjective (I:=I))
 have:IsNoetherian R (R ⧸ I):=isNoetherian_quotient I
 exact Module.length_ne_top
lemma quotient_mk_mem_nonZeroDivisors_of_coprime
  {R:Type*} [CommRing R][IsSmoothLocal2D R]{f g:R}(hg:g≠0)
  (hcop:∀(p:Ideal R) [p.IsPrime],p.height=1→ ¬ (f∈p∧g∈p)):
  Ideal.Quotient.mk (Ideal.span ({g}:Set R)) f ∈
   nonZeroDivisors (R ⧸ Ideal.span ({g}:Set R)):=by
 have:UniqueFactorizationMonoid R:=IsSmoothLocal2D.ufd_of_smoothLocal2D
 rw[mem_nonZeroDivisors_iff_right]
 intro q hq
 obtain⟨x,rfl⟩:=Ideal.Quotient.mk_surjective q
 rw[←map_mul,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton] at hq
 rw[Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
 have hrel:∀(m:Multiset R) (x:R),(∀π∈m,Prime π)→(∀π∈m, ¬ (π∣f)) →
   m.prod∣x*f→m.prod∣x:=by
  intro m
  induction m using Multiset.induction_on with
  | empty=>intro x _ _ _;simp
  | cons π m ih=>
   intro x hpr hnot hdvd
   rw[Multiset.prod_cons] at hdvd ⊢
   have hπ_pr:Prime π:=hpr π (Multiset.mem_cons_self _ _)
   have hπ_not:¬ (π∣f):=hnot π (Multiset.mem_cons_self _ _)
   have hπ_dvd_xf:π∣x*f:=dvd_trans (dvd_mul_right π m.prod) hdvd
   have hπ_dvd_x:π∣x:=(hπ_pr.dvd_or_dvd hπ_dvd_xf).resolve_right hπ_not
   obtain⟨y,rfl⟩:=hπ_dvd_x
   have hm_dvd_yf:m.prod∣y*f:=by
    obtain⟨k,hk⟩:=hdvd
    refine⟨k,mul_left_cancel₀ hπ_pr.ne_zero ?_⟩
    calc π*(y*f)=π*y*f:=by ring
     _=π*m.prod*k:=hk
     _=π*(m.prod*k):=by ring
   have hm_dvd_y:m.prod∣y:=
    ih y (fun q hq=>hpr q (Multiset.mem_cons_of_mem hq))
     (fun q hq=>hnot q (Multiset.mem_cons_of_mem hq)) hm_dvd_yf
   exact mul_dvd_mul_left π hm_dvd_y
 obtain⟨m,hm_pr,hm_ass⟩:=UniqueFactorizationMonoid.exists_prime_factors g hg
 have hm_not:∀π∈m, ¬ (π∣f):=by
  intro π hπm hπf
  have hπ_pr:Prime π:=hm_pr π hπm
  have hπg:π∣g:=(Multiset.dvd_prod hπm).trans hm_ass.dvd
  have hspan_pr:(Ideal.span ({π}:Set R)).IsPrime:=
   (Ideal.span_singleton_prime hπ_pr.ne_zero).mpr hπ_pr
  have hspan_ne_bot:Ideal.span ({π}:Set R)≠ ⊥ := fun h=>
   hπ_pr.ne_zero (by simpa[Ideal.span_singleton_eq_bot] using h)
  have hspan_ne_max:Ideal.span ({π}:Set R)≠maximalIdeal R:=by
   intro hmax
   have hnot_field:¬ IsField R:=fun hf=>by
    have h0:=ringKrullDim_eq_zero_of_isField hf
    rw[IsSmoothLocal2D.ringKrullDim_eq_two (R:=R)] at h0
    exact absurd h0 (by decide)
   have hprR:(maximalIdeal R).IsPrincipal:=⟨⟨π,hmax.symm⟩⟩
   have:IsDiscreteValuationRing R:=
    ((IsDiscreteValuationRing.TFAE R hnot_field).out 5 1).mp hprR
   have h1:=IsDiscreteValuationRing.ringKrullDim_eq_one R
   rw[IsSmoothLocal2D.ringKrullDim_eq_two (R:=R)] at h1
   exact absurd h1 (by decide)
  have hht1:(Ideal.span ({π}:Set R)).height=1:=
   (IsSmoothLocal2D.height_eq_one_iff _).mpr ⟨hspan_ne_bot,hspan_ne_max⟩
  exact hcop (Ideal.span ({π}:Set R)) hht1
   ⟨Ideal.mem_span_singleton.mpr hπf,Ideal.mem_span_singleton.mpr hπg⟩
 have hm_dvd_x:m.prod∣x:=hrel m x hm_pr hm_not (hm_ass.dvd.trans hq)
 exact hm_ass.symm.dvd.trans hm_dvd_x
theorem localInterLength_mul_left
  {R:Type*} [CommRing R][IsSmoothLocal2D R]{f₁ f₂ g:R}
  (hf₁:f₁≠0)(hf₂:f₂≠0)(hg:g≠0)
  (hcop₁:∀(p:Ideal R) [p.IsPrime],p.height=1→ ¬ (f₁∈p∧g∈p))
  (hcop₂:∀(p:Ideal R) [p.IsPrime],p.height=1→ ¬ (f₂∈p∧g∈p)):
  localInterLength R (f₁*f₂) g=localInterLength R f₁ g+localInterLength R f₂ g:=by
 let Q:=R ⧸ Ideal.span ({g}:Set R)
 have hlen_eq:∀f:R,
   Module.length R (R ⧸ Ideal.span ({f,g}:Set R)) =
    Ring.ord Q (Ideal.Quotient.mk (Ideal.span ({g}:Set R)) f):=by
  intro f
  have hle:Ideal.span ({g}:Set R)≤Ideal.span ({f,g}:Set R):=
   Ideal.span_mono (by simp)
  have hmap:(Ideal.span ({f,g}:Set R)).map (Ideal.Quotient.mk (Ideal.span ({g}:Set R))) =
    Ideal.span ({Ideal.Quotient.mk (Ideal.span ({g}:Set R)) f}:Set Q):=by
   rw[Ideal.map_span]
   apply le_antisymm
   · rw[Ideal.span_le]
     rintro _ ⟨x,hx | hx,rfl⟩
     · rw[hx];exact Ideal.subset_span (Set.mem_singleton _)
     · rw[hx]
       have:Ideal.Quotient.mk (Ideal.span ({g}:Set R)) g=0:=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton g))
       rw[this];exact zero_mem _
   · rw[Ideal.span_singleton_le_iff_mem]
     exact Ideal.subset_span ⟨f,by simp,rfl⟩
  let eRing:(R ⧸ Ideal.span ({f,g}:Set R)) ≃+*
    (Q ⧸ Ideal.span ({Ideal.Quotient.mk (Ideal.span ({g}:Set R)) f}:Set Q)):=
   (DoubleQuot.quotQuotEquivQuotOfLE hle).symm.trans (Ideal.quotEquivOfEq hmap)
  let e:(R ⧸ Ideal.span ({f,g}:Set R)) ≃ₗ[R]
    (Q ⧸ Ideal.span ({Ideal.Quotient.mk (Ideal.span ({g}:Set R)) f}:Set Q)):=
   { toEquiv:=eRing.toEquiv
     map_add':=eRing.map_add
     map_smul':=fun r q=>by
      obtain⟨x,rfl⟩:=Ideal.Quotient.mk_surjective q
      have hsc:r•Ideal.Quotient.mk (Ideal.span ({f,g}:Set R)) x =
        Ideal.Quotient.mk (Ideal.span ({f,g}:Set R)) (r*x):=by
       rw[Algebra.smul_def,Ideal.Quotient.algebraMap_eq, ←map_mul]
      rw[hsc]
      have h1:eRing (Ideal.Quotient.mk (Ideal.span ({f,g}:Set R)) (r*x)) =
        eRing (Ideal.Quotient.mk (Ideal.span ({f,g}:Set R)) r) *
         eRing (Ideal.Quotient.mk (Ideal.span ({f,g}:Set R)) x):=by
       rw[map_mul,map_mul]
      change eRing (Ideal.Quotient.mk (Ideal.span ({f,g}:Set R)) (r*x)) =
       r•eRing (Ideal.Quotient.mk (Ideal.span ({f,g}:Set R)) x)
      rw[h1]
      change eRing (Ideal.Quotient.mk (Ideal.span ({f,g}:Set R)) r) *
        eRing (Ideal.Quotient.mk (Ideal.span ({f,g}:Set R)) x) =
       Ideal.Quotient.mk (Ideal.span ({Ideal.Quotient.mk (Ideal.span ({g}:Set R)) f}:Set Q))
        (Ideal.Quotient.mk (Ideal.span ({g}:Set R)) r) *
        eRing (Ideal.Quotient.mk (Ideal.span ({f,g}:Set R)) x)
      congr 1 }
  rw[e.length_eq,Module.length_eq_of_surjective (S:=R) (R:=Q) Ideal.Quotient.mk_surjective]
  rfl
 have hfin₁:=length_quotient_span_pair_ne_top hf₁ hcop₁
 have hfin₂:=length_quotient_span_pair_ne_top hf₂ hcop₂
 have hnz₁:=quotient_mk_mem_nonZeroDivisors_of_coprime hg hcop₁
 have hmul:Module.length R (R ⧸ Ideal.span ({f₁*f₂,g}:Set R)) =
   Module.length R (R ⧸ Ideal.span ({f₁,g}:Set R)) +
    Module.length R (R ⧸ Ideal.span ({f₂,g}:Set R)):=by
  rw[hlen_eq (f₁*f₂),hlen_eq f₁,hlen_eq f₂,map_mul,Ring.ord_mul' Q hnz₁]
 simp only[localInterLength,hmul,ENat.toNat_add hfin₁ hfin₂]
theorem length_quotient_eq_length_overring
  {A Ã:Type*} [CommRing A][IsDomain A][IsNoetherianRing A][Ring.KrullDimLE 1 A]
  [CommRing Ã][IsDomain Ã][Algebra A Ã][Module.Finite A Ã][Module.IsTorsionFree A Ã]
  (hcond:∃c:A,c≠0∧ ∀b:Ã, ∃r:A,c•b=algebraMap A Ã r)
  {a:A}(ha:a≠0):
  Module.length A (A ⧸ Ideal.span ({a}:Set A)) =
   Module.length A (Ã ⧸ Ideal.span ({algebraMap A Ã a}:Set Ã)):=by
 let M_A:Submodule A Ã:=LinearMap.range (Algebra.linearMap A Ã)
 have hQ_fin:Module.length A (Ã ⧸ M_A)≠ ⊤ := by
  obtain⟨c,hc0,hc⟩:=hcond
  have:IsFiniteLength A (A ⧸ Ideal.span ({c}:Set A)):=
   isFiniteLength_quotient_span_singleton A (mem_nonZeroDivisors_of_ne_zero hc0)
  have:IsArtinian A (A ⧸ Ideal.span ({c}:Set A)):=
   (isFiniteLength_iff_isNoetherian_isArtinian.mp this).2
  have hkill:∀q:Ã ⧸ M_A,c•q=0:=fun q=>by
   induction q using Submodule.Quotient.induction_on with
   | _ b=>
    obtain⟨r,hr⟩:=hc b
    change Submodule.Quotient.mk (p:=M_A) (c•b)=0
    rw[Submodule.Quotient.mk_eq_zero,hr]
    exact⟨r,rfl⟩
  obtain⟨s,hs⟩:=Module.Finite.fg_top (R:=A) (M:=Ã)
  let f:(s→ A ⧸ Ideal.span ({c}:Set A)) →ₗ[A] (Ã ⧸ M_A):=
   { toFun:=fun v=> ∑x:s,Quotient.liftOn' (v x)
       (fun r=>r•Submodule.Quotient.mk (p:=M_A) x.1) (fun r₁ r₂ hr=>by
        have hsub:r₁-r₂∈Ideal.span ({c}:Set A):=(Submodule.quotientRel_def _).mp hr
        obtain⟨k,hk⟩:=Ideal.mem_span_singleton.mp hsub
        rw[←sub_eq_zero, ←sub_smul,hk,mul_smul]
        exact hkill _)
     map_add':=fun v w=>by
      rw[←Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _=> ?_
      obtain⟨r₁,hr₁⟩:=Ideal.Quotient.mk_surjective (v x)
      obtain⟨r₂,hr₂⟩:=Ideal.Quotient.mk_surjective (w x)
      rw[Pi.add_apply, ←hr₁, ←hr₂, ←map_add]
      change (r₁+r₂)•Submodule.Quotient.mk (p:=M_A) x.1 =
       r₁•Submodule.Quotient.mk (p:=M_A) x.1+r₂•Submodule.Quotient.mk (p:=M_A) x.1
      rw[add_smul]
     map_smul':=fun t v=>by
      simp only[RingHom.id_apply,Finset.smul_sum]
      refine Finset.sum_congr rfl fun x _=> ?_
      obtain⟨r,hr⟩:=Ideal.Quotient.mk_surjective (v x)
      have hsc:t•Ideal.Quotient.mk (Ideal.span ({c}:Set A)) r =
        Ideal.Quotient.mk (Ideal.span ({c}:Set A)) (t*r):=by
       rw[Algebra.smul_def,Ideal.Quotient.algebraMap_eq, ←map_mul]
      rw[Pi.smul_apply, ←hr,hsc]
      change (t*r)•Submodule.Quotient.mk (p:=M_A) x.1 =
       t•(r•Submodule.Quotient.mk (p:=M_A) x.1)
      rw[mul_smul] }
  have hf_surj:Function.Surjective f:=by
   intro q
   induction q using Submodule.Quotient.induction_on with
   | _ b=>
    have hb:b∈Submodule.span A (s:Set Ã):=by rw[hs];exact Submodule.mem_top
    rw[Submodule.mem_span_finset] at hb
    obtain⟨coeff,_,hcoeff⟩:=hb
    refine⟨fun x=>Ideal.Quotient.mk (Ideal.span ({c}:Set A)) (coeff x.1), ?_⟩
    change ∑x:s,coeff x.1•M_A.mkQ x.1=M_A.mkQ b
    rw[←hcoeff,map_sum, ←Finset.sum_coe_sort s]
    refine Finset.sum_congr rfl fun x _=>by rw[map_smul]
  have hle:=Module.length_le_of_surjective f hf_surj
  have hdom_fin:Module.length A (s→ A ⧸ Ideal.span ({c}:Set A))≠ ⊤ := by
   rw[Module.length_pi_of_fintype]
   have h1:Module.length A (A ⧸ Ideal.span ({c}:Set A))≠ ⊤ :=
    Ring.ord_ne_top (mem_nonZeroDivisors_of_ne_zero hc0)
   have hsum:∀t:Finset s, ∑_∈t,Module.length A (A ⧸ Ideal.span ({c}:Set A))≠ ⊤ := by
    classical
    intro t
    induction t using Finset.induction_on with
    | empty=>simp
    | insert x t hx ih=>
     rw[Finset.sum_insert hx]
     exact WithTop.add_ne_top.mpr ⟨h1,ih⟩
   exact hsum Finset.univ
  exact ne_top_of_le_ne_top hdom_fin hle



 let aMA:Submodule A Ã:=a•M_A
 let aAt:Submodule A Ã:=a•(⊤ : Submodule A Ã)
 have haMA_le_MA:aMA≤M_A:=fun _ hx=>by
  obtain⟨y,hy,rfl⟩:=(Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  exact M_A.smul_mem a hy
 have haMA_le_aAt:aMA≤aAt:=fun _ hx=>by
  obtain⟨y,_,rfl⟩:=(Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  exact Submodule.smul_mem_pointwise_smul y a ⊤ Submodule.mem_top

 let f1:(M_A ⧸ aMA.comap M_A.subtype) →ₗ[A] (Ã ⧸ aMA):=
  Submodule.mapQ _ _ M_A.subtype (le_refl _)
 let g1:(Ã ⧸ aMA) →ₗ[A] (Ã ⧸ M_A):=Submodule.factor haMA_le_MA
 have hf1_inj:Function.Injective f1:=by
  rw[←LinearMap.ker_eq_bot,Submodule.ker_mapQ]
  simp
 have hg1_surj:Function.Surjective g1:=Submodule.factor_surjective haMA_le_MA
 have hex1:Function.Exact f1 g1:=by
  rw[LinearMap.exact_iff]
  ext q
  induction q using Submodule.Quotient.induction_on with
  | _ x=>
   simp only[LinearMap.mem_ker,LinearMap.mem_range,f1,g1,Submodule.factor,
    Submodule.mapQ_apply,Submodule.Quotient.mk_eq_zero]
   change x∈M_A↔ ∃y:M_A ⧸ aMA.comap M_A.subtype,f1 y=Submodule.Quotient.mk (p:=aMA) x
   constructor
   · intro hx;exact⟨Submodule.Quotient.mk ⟨x,hx⟩,rfl⟩
   · rintro ⟨y,hy⟩
     induction y using Submodule.Quotient.induction_on with
     | _ z=>
      have hsub:z.1-x∈aMA:=(Submodule.Quotient.eq aMA).mp hy
      have:x=z.1-(z.1-x):=by ring
      rw[this];exact sub_mem z.2 (haMA_le_MA hsub)
 have heq1:=Module.length_eq_add_of_exact f1 g1 hf1_inj hg1_surj hex1

 let f2:(aAt ⧸ aMA.comap aAt.subtype) →ₗ[A] (Ã ⧸ aMA):=
  Submodule.mapQ _ _ aAt.subtype (le_refl _)
 let g2:(Ã ⧸ aMA) →ₗ[A] (Ã ⧸ aAt):=Submodule.factor haMA_le_aAt
 have hf2_inj:Function.Injective f2:=by
  rw[←LinearMap.ker_eq_bot,Submodule.ker_mapQ]
  simp
 have hg2_surj:Function.Surjective g2:=Submodule.factor_surjective haMA_le_aAt
 have hex2:Function.Exact f2 g2:=by
  rw[LinearMap.exact_iff]
  ext q
  induction q using Submodule.Quotient.induction_on with
  | _ x=>
   simp only[LinearMap.mem_ker,LinearMap.mem_range,f2,g2,Submodule.factor,
    Submodule.mapQ_apply,Submodule.Quotient.mk_eq_zero]
   change x∈aAt↔ ∃y:aAt ⧸ aMA.comap aAt.subtype,f2 y=Submodule.Quotient.mk (p:=aMA) x
   constructor
   · intro hx;exact⟨Submodule.Quotient.mk ⟨x,hx⟩,rfl⟩
   · rintro ⟨y,hy⟩
     induction y using Submodule.Quotient.induction_on with
     | _ z=>
      have hsub:z.1-x∈aMA:=(Submodule.Quotient.eq aMA).mp hy
      have:x=z.1-(z.1-x):=by ring
      rw[this];exact sub_mem z.2 (haMA_le_aAt hsub)
 have heq2:=Module.length_eq_add_of_exact f2 g2 hf2_inj hg2_surj hex2

 have halg_inj:Function.Injective (Algebra.linearMap A Ã):=
  FaithfulSMul.algebraMap_injective A Ã
 let e1:(A ⧸ Ideal.span ({a}:Set A)) ≃ₗ[A] (M_A ⧸ aMA.comap M_A.subtype):=by
  let φ:A →ₗ[A] M_A:=(Algebra.linearMap A Ã).rangeRestrict
  have hφ_bij:Function.Bijective φ:=
   ⟨fun x y h=>halg_inj (congr_arg Subtype.val h),LinearMap.surjective_rangeRestrict _⟩
  have hle_map:Ideal.span ({a}:Set A)≤(aMA.comap M_A.subtype).comap φ:=by
   intro x hx
   obtain⟨k,rfl⟩:=Ideal.mem_span_singleton.mp hx
   refine⟨algebraMap A Ã k,⟨k,rfl⟩, ?_⟩
   change a•algebraMap A Ã k=algebraMap A Ã (a*k)
   rw[Algebra.smul_def,map_mul]
  let qmap:(A ⧸ Ideal.span ({a}:Set A)) →ₗ[A] (M_A ⧸ aMA.comap M_A.subtype):=
   Submodule.mapQ _ _ φ hle_map
  refine LinearEquiv.ofBijective qmap ⟨?_, ?_⟩
  · rw[injective_iff_map_eq_zero]
    intro q hq
    induction q using Submodule.Quotient.induction_on with
    | _ x=>
     change Submodule.Quotient.mk (p:=aMA.comap M_A.subtype) (φ x)=0 at hq
     rw[Submodule.Quotient.mk_eq_zero] at hq
     obtain⟨_,⟨k,rfl⟩,h⟩:=(Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hq
     have hval:algebraMap A Ã (a*k)=algebraMap A Ã x:=by
      rw[map_mul, ←Algebra.smul_def];exact h
     have hxk:x=a*k:=(halg_inj hval).symm
     exact(Submodule.Quotient.mk_eq_zero _).mpr (Ideal.mem_span_singleton.mpr ⟨k,hxk⟩)
  · intro q
    induction q using Submodule.Quotient.induction_on with
    | _ z=>
     obtain⟨x,rfl⟩:=hφ_bij.2 z
     exact⟨Submodule.Quotient.mk x,rfl⟩

 let e2:(Ã ⧸ M_A) ≃ₗ[A] (aAt ⧸ aMA.comap aAt.subtype):=by
  have hmul_a_inj:Function.Injective (fun x:Ã=>a•x):=fun x y h=>by
   dsimp only at h
   have h0:a•(x-y)=0:=by rw[smul_sub,h,sub_self]
   exact sub_eq_zero.mp ((Module.isTorsionFree_iff_smul_eq_zero.mp inferInstance a (x-y) h0).resolve_left ha)
  let ψ:Ã →ₗ[A] aAt:=
   { toFun:=fun x=>⟨a•x,Submodule.smul_mem_pointwise_smul x a ⊤ Submodule.mem_top⟩
     map_add':=fun x y=>Subtype.ext (smul_add a x y)
     map_smul':=fun r x=>Subtype.ext (smul_comm a r x) }
  have hψ_bij:Function.Bijective ψ:=
   ⟨fun x y h=>hmul_a_inj (congr_arg Subtype.val h),by
    rintro ⟨y,hy⟩
    obtain⟨x,_,rfl⟩:=(Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
    exact⟨x,rfl⟩⟩
  have hle_map:M_A≤(aMA.comap aAt.subtype).comap ψ:=fun x hx=>
   Submodule.smul_mem_pointwise_smul x a M_A hx
  let qmap:(Ã ⧸ M_A) →ₗ[A] (aAt ⧸ aMA.comap aAt.subtype):=
   Submodule.mapQ _ _ ψ hle_map
  refine LinearEquiv.ofBijective qmap ⟨?_, ?_⟩
  · rw[injective_iff_map_eq_zero]
    intro q hq
    induction q using Submodule.Quotient.induction_on with
    | _ x=>
     change Submodule.Quotient.mk (p:=aMA.comap aAt.subtype) (ψ x)=0 at hq
     rw[Submodule.Quotient.mk_eq_zero] at hq
     obtain⟨y,hy,hxy⟩:=(Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hq
     have:y=x:=hmul_a_inj hxy
     exact(Submodule.Quotient.mk_eq_zero _).mpr (this ▸ hy)
  · intro q
    induction q using Submodule.Quotient.induction_on with
    | _ z=>
     obtain⟨x,rfl⟩:=hψ_bij.2 z
     exact⟨Submodule.Quotient.mk x,rfl⟩

 have haAt_eq:aAt=(Ideal.span ({algebraMap A Ã a}:Set Ã)).restrictScalars A:=by
  ext x
  simp only[aAt,Submodule.mem_smul_pointwise_iff_exists,Submodule.mem_top,true_and,
   Submodule.restrictScalars_mem,Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y,rfl⟩;exact⟨y,Algebra.smul_def a y⟩
  · rintro ⟨y,rfl⟩;exact⟨y,Algebra.smul_def a y⟩
 let e3:(Ã ⧸ aAt) ≃ₗ[A] (Ã ⧸ Ideal.span ({algebraMap A Ã a}:Set Ã)):=
  Submodule.quotEquivOfEq aAt ((Ideal.span ({algebraMap A Ã a}:Set Ã)).restrictScalars A) haAt_eq
 rw[e1.length_eq, ←e3.length_eq]
 rw[←e2.length_eq] at heq2
 have hsum:Module.length A (M_A ⧸ aMA.comap M_A.subtype)+Module.length A (Ã ⧸ M_A) =
   Module.length A (Ã ⧸ M_A)+Module.length A (Ã ⧸ aAt):=heq1.symm.trans heq2
 rw[add_comm (Module.length A (Ã ⧸ M_A))] at hsum
 exact WithTop.add_right_cancel hQ_fin hsum
theorem length_dedekind_quotient_eq_sum_count
  {C A Ã:Type*} [Field C][IsAlgClosed C]
  [CommRing A][IsLocalRing A][Algebra C A]
  (hres:Function.Surjective (algebraMap C (ResidueField A)))
  [CommRing Ã][IsDedekindDomain Ã]
  [Algebra A Ã][Algebra C Ã][IsScalarTower C A Ã][Module.Finite A Ã]
  {b:Ã}(hb:b≠0):
  Module.length A (Ã ⧸ Ideal.span ({b}:Set Ã)) =
   ∑p∈(UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({b}:Set Ã))).toFinset,
    (Multiset.count p (UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({b}:Set Ã))):ℕ∞):=by
 let I:Ideal Ã:=Ideal.span ({b}:Set Ã)
 have hI0:I≠ ⊥ := fun h=>hb (by simpa[I,Ideal.span_singleton_eq_bot] using h)
 let F:Multiset (Ideal Ã):=UniqueFactorizationMonoid.normalizedFactors I
 let S:Finset (Ideal Ã):=F.toFinset
 have hF_pr:∀p∈F,Prime p:=fun p hp=>UniqueFactorizationMonoid.prime_of_normalized_factor p hp
 have hF_prod:F.prod=I:=Ideal.prod_normalizedFactors_eq_self hI0
 have hS_max:∀p∈S,p.IsMaximal:=fun p hp=>by
  have hpr:Prime p:=hF_pr p (Multiset.mem_toFinset.mp hp)
  exact(Ideal.isPrime_of_prime hpr).isMaximal hpr.ne_zero
 have hI_eq_inf:I= ⨅ p:S,p.1^Multiset.count p.1 F:=by
  have hprod_fin:F.prod= ∏p:S,p.1^Multiset.count p.1 F:=by
   have h1:F.prod= ∏p∈S,p^Multiset.count p F:=by
    simpa[S] using Finset.prod_multiset_count F
   rw[h1, ←Finset.prod_coe_sort S (fun p=>p^Multiset.count p F)]
  rw[←hF_prod,hprod_fin]
  have hcop:Pairwise fun i j:S=>
    IsCoprime (i.1^Multiset.count i.1 F) (j.1^Multiset.count j.1 F):=
   fun i j hij=>
    (Ideal.isCoprime_iff_sup_eq.mpr ((hS_max i.1 i.2).coprime_of_ne (hS_max j.1 j.2)
     (fun h=>hij (Subtype.ext h)))).pow
  simpa using Ideal.prod_eq_iInf_of_pairwise_isCoprime (s:=Finset.univ) (fun i _ j _ hij=>hcop hij)

 let eCRT_ring:(Ã ⧸ I) ≃+* Π p:S,Ã ⧸ (p.1^Multiset.count p.1 F):=
  (Ideal.quotEquivOfEq hI_eq_inf).trans
   (Ideal.quotientInfRingEquivPiQuotient (fun p:S=>p.1^Multiset.count p.1 F)
    fun i j hij=>
     (Ideal.isCoprime_iff_sup_eq.mpr ((hS_max i.1 i.2).coprime_of_ne (hS_max j.1 j.2)
      (fun h=>hij (Subtype.ext h)))).pow)
 let eCRT:(Ã ⧸ I) ≃ₗ[A] Π p:S,Ã ⧸ (p.1^Multiset.count p.1 F):=
  { toEquiv:=eCRT_ring.toEquiv
    map_add':=eCRT_ring.map_add
    map_smul':=fun r q=>by
     obtain⟨x,rfl⟩:=Ideal.Quotient.mk_surjective q
     have hsc:r•Ideal.Quotient.mk I x=Ideal.Quotient.mk I (algebraMap A Ã r*x):=by
      rw[Algebra.smul_def,IsScalarTower.algebraMap_apply A Ã (Ã ⧸ I),
       Ideal.Quotient.algebraMap_eq, ←map_mul]
     rw[hsc]
     funext p
     have h1:eCRT_ring (Ideal.Quotient.mk I (algebraMap A Ã r*x)) p =
       eCRT_ring (Ideal.Quotient.mk I (algebraMap A Ã r)) p *
        eCRT_ring (Ideal.Quotient.mk I x) p:=by
      rw[map_mul,map_mul];rfl
     change eCRT_ring (Ideal.Quotient.mk I (algebraMap A Ã r*x)) p =
      r•eCRT_ring (Ideal.Quotient.mk I x) p
     rw[h1,Algebra.smul_def]
     congr 1 }
 rw[eCRT.length_eq,Module.length_pi_of_fintype, ←Finset.sum_coe_sort S]
 refine Finset.sum_congr rfl fun p hp=> ?_
 have hp_max:p.1.IsMaximal:=hS_max p.1 p.2
 have hp_ne0:p.1≠ ⊥ := (hF_pr p.1 (Multiset.mem_toFinset.mp p.2)).ne_zero

 have hlen_p:Module.length A (Ã ⧸ p.1)=1:=by
  let:Field (Ã ⧸ p.1):=Ideal.Quotient.field p.1
  have hsurj_C:Function.Surjective (algebraMap C (Ã ⧸ p.1)):=by
   intro x
   have:Algebra.IsIntegral A Ã:=Algebra.IsIntegral.of_finite A Ã
   have hpA_max:(p.1.under A).IsMaximal:=
    Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R:=A) (S:=Ã) p.1
   have hpA_eq:p.1.under A=maximalIdeal A:=IsLocalRing.eq_maximalIdeal hpA_max
   let:Algebra (ResidueField A) (Ã ⧸ p.1):=
    Ideal.Quotient.algebraQuotientOfLEComap (le_of_eq hpA_eq.symm)
   have:IsScalarTower A (ResidueField A) (Ã ⧸ p.1):=
    IsScalarTower.of_algebraMap_eq fun r=>by
     change Ideal.Quotient.mk p.1 (algebraMap A Ã r) =
      Ideal.quotientMap p.1 (algebraMap A Ã) _ (Ideal.Quotient.mk (maximalIdeal A) r)
     rw[Ideal.quotientMap_mk]
   have:Module.Finite (ResidueField A) (Ã ⧸ p.1):=
    Module.Finite.of_restrictScalars_finite A _ _
   have hint_res:IsIntegral (ResidueField A) x:=Algebra.IsIntegral.isIntegral x
   let eC:C ≃+* ResidueField A:=
    RingEquiv.ofBijective (algebraMap C (ResidueField A))
     ⟨(algebraMap C (ResidueField A)).injective,hres⟩
   have halgC:(algebraMap (ResidueField A) (Ã ⧸ p.1)).comp eC.toRingHom =
     algebraMap C (Ã ⧸ p.1):=by
    ext c
    change algebraMap (ResidueField A) (Ã ⧸ p.1) (algebraMap A (ResidueField A) (algebraMap C A c)) =
     algebraMap Ã (Ã ⧸ p.1) (algebraMap C Ã c)
    rw[←IsScalarTower.algebraMap_apply A (ResidueField A) (Ã ⧸ p.1),
     IsScalarTower.algebraMap_apply A Ã (Ã ⧸ p.1), ←IsScalarTower.algebraMap_apply C A Ã]
   have hint_C:IsIntegral C x:=by
    obtain⟨q,hq_monic,hq_eval⟩:=hint_res
    refine⟨q.map eC.symm.toRingHom,hq_monic.map _, ?_⟩
    rw[Polynomial.eval₂_map]
    have hcomp:(algebraMap C (Ã ⧸ p.1)).comp eC.symm.toRingHom =
      algebraMap (ResidueField A) (Ã ⧸ p.1):=by
     rw[←halgC,RingHom.comp_assoc,RingEquiv.toRingHom_eq_coe,RingEquiv.toRingHom_eq_coe,
      RingEquiv.comp_symm,RingHom.comp_id]
    rw[hcomp];exact hq_eval
   have hdeg1:(minpoly C x).degree=1:=
    IsAlgClosed.degree_eq_one_of_irreducible C (minpoly.irreducible hint_C)
   have haeval:Polynomial.aeval x (minpoly C x)=0:=minpoly.aeval C x
   rw[Polynomial.eq_X_add_C_of_degree_eq_one hdeg1,(minpoly.monic hint_C).leadingCoeff,
    map_one,one_mul,map_add,Polynomial.aeval_X,Polynomial.aeval_C,
    add_eq_zero_iff_eq_neg] at haeval
   exact⟨-(minpoly C x).coeff 0,by simpa[map_neg] using haeval.symm⟩
  have hsurj_A:Function.Surjective (algebraMap A (Ã ⧸ p.1)):=fun x=>by
   obtain⟨c,rfl⟩:=hsurj_C x
   exact⟨algebraMap C A c,by rw[←IsScalarTower.algebraMap_apply C A (Ã ⧸ p.1)]⟩
  rw[Module.length_eq_of_surjective hsurj_A,Module.length_eq_one_iff]
  exact instIsSimpleModule _

 have hpow_len:∀e:ℕ,Module.length A (Ã ⧸ p.1^e)=e:=by
  intro e
  induction e with
  | zero=>
   have:Subsingleton (Ã ⧸ p.1^0):=by
    rw[pow_zero,Ideal.one_eq_top];exact Submodule.Quotient.subsingleton_iff.mpr rfl
   simp[Module.length_eq_zero]
  | succ e ih=>
   have hle:p.1^(e+1)≤p.1^e:=Ideal.pow_le_pow_right (Nat.le_succ e)
   have hcov:p.1^(e+1) ⋖ p.1^e:=by
    refine⟨lt_of_le_of_ne hle fun heq=> ?_,fun J hlt1 hlt2=> ?_⟩
    · have hne0:p.1^e≠ ⊥ := pow_ne_zero e hp_ne0
      have h1:p.1^e*p.1=p.1^e*1:=by rw[←pow_succ,heq,mul_one]
      have hp1:p.1=1:=mul_left_cancel₀ hne0 h1
      exact hp_max.ne_top (hp1.trans Ideal.one_eq_top)
    · have hJ_ne0:J≠ ⊥ := fun h0=>by
       rw[h0] at hlt1;exact not_lt_bot hlt1
      have hJ_dvd:J∣p.1^(e+1):=Ideal.dvd_iff_le.mpr hlt1.le
      have hp_dvd:p.1^e∣J:=Ideal.dvd_iff_le.mpr hlt2.le
      obtain⟨K,hK⟩:=hp_dvd
      have hK_dvd:K∣p.1:=by
       obtain⟨L,hL⟩:=hJ_dvd
       refine⟨L,mul_left_cancel₀ (pow_ne_zero e hp_ne0) ?_⟩
       rw[←pow_succ,hL,hK,mul_assoc]
      have hK_pr:Prime p.1:=hF_pr p.1 (Multiset.mem_toFinset.mp p.2)
      obtain⟨L,hL_p⟩:=hK_dvd
      rcases hK_pr.irreducible.isUnit_or_isUnit hL_p with hKu | hLu
      · have hK1:K=1:=(Ideal.isUnit_iff.mp hKu).trans Ideal.one_eq_top.symm
        rw[hK1,mul_one] at hK
        exact hlt2.ne hK
      · have hL1:L=1:=(Ideal.isUnit_iff.mp hLu).trans Ideal.one_eq_top.symm
        rw[hL1,mul_one] at hL_p
        rw[←hL_p, ←pow_succ] at hK
        exact hlt1.ne hK.symm

   let pe:Submodule Ã Ã:=p.1^e
   let pe1:Submodule Ã Ã:=p.1^(e+1)
   let f:(pe ⧸ pe1.comap pe.subtype) →ₗ[Ã] (Ã ⧸ p.1^(e+1)):=
    Submodule.mapQ _ _ pe.subtype (le_refl _)
   let g:(Ã ⧸ p.1^(e+1)) →ₗ[Ã] (Ã ⧸ p.1^e):=Submodule.factor hle
   have hf_inj:Function.Injective f:=by
    rw[injective_iff_map_eq_zero]
    intro q hq
    induction q using Submodule.Quotient.induction_on with
    | _ z=>
     change Submodule.Quotient.mk (p:=p.1^(e+1)) z.1=0 at hq
     rw[Submodule.Quotient.mk_eq_zero] at hq
     exact(Submodule.Quotient.mk_eq_zero _).mpr hq
   have hg_surj:Function.Surjective g:=Submodule.factor_surjective hle
   have hex:Function.Exact f g:=by
    rw[LinearMap.exact_iff]
    ext q
    induction q using Submodule.Quotient.induction_on with
    | _ x=>
     simp only[LinearMap.mem_ker,LinearMap.mem_range,f,g,Submodule.factor,
      Submodule.mapQ_apply,Submodule.Quotient.mk_eq_zero]
     change x∈p.1^e↔ ∃y:pe ⧸ pe1.comap pe.subtype,f y=Submodule.Quotient.mk (p:=p.1^(e+1)) x
     constructor
     · intro hx;exact⟨Submodule.Quotient.mk ⟨x,hx⟩,rfl⟩
     · rintro ⟨y,hy⟩
       induction y using Submodule.Quotient.induction_on with
       | _ z=>
        have hsub:z.1-x∈p.1^(e+1):=(Submodule.Quotient.eq (p.1^(e+1))).mp hy
        have:x=z.1-(z.1-x):=by ring
        rw[this];exact sub_mem z.2 (hle hsub)
   have hsimple:IsSimpleModule Ã (pe ⧸ pe1.comap pe.subtype):=by
    have hlt_sub:pe1.comap pe.subtype ⋖ (⊤ : Submodule Ã pe):=by
     refine⟨lt_of_le_of_ne le_top fun htop=> ?_,fun N hN1 hN2=> ?_⟩
     · have:p.1^e≤p.1^(e+1):=fun x hx=>by
        have:(⟨x,hx⟩:pe)∈pe1.comap pe.subtype:=
         htop ▸ Submodule.mem_top
        exact this
       exact hcov.1.not_ge this
     · let J:Ideal Ã:=N.map pe.subtype
       have hJ1:p.1^(e+1)<J:=by
        refine lt_of_le_of_ne (fun x hx=> ?_) fun heq=> ?_
        · exact⟨⟨x,hle hx⟩,hN1.le hx,rfl⟩
        · apply hN1.ne
          ext ⟨x,hx⟩
          exact⟨fun h=>hN1.le h,fun h=>by
           have:x∈J:=⟨⟨x,hx⟩,h,rfl⟩
           rwa[←heq] at this⟩
       have hJ2:J<p.1^e:=by
        refine lt_of_le_of_ne (by rintro _ ⟨⟨x,hx⟩,_,rfl⟩;exact hx) fun heq=> ?_
        apply hN2.ne
        rw[eq_top_iff]
        rintro ⟨x,hx⟩ _
        change x∈p.1^e at hx
        rw[←heq] at hx
        obtain⟨⟨y,hy⟩,hyN,hxy⟩:=hx
        have:(⟨x,hx⟩:pe)=⟨y,hy⟩:=Subtype.ext hxy.symm
        rwa[this]
       exact hcov.2 hJ1 hJ2
    have:Nontrivial (pe ⧸ pe1.comap pe.subtype):=
     Submodule.Quotient.nontrivial_iff.mpr hlt_sub.1.ne
    have:Nontrivial (Submodule Ã (pe ⧸ pe1.comap pe.subtype)):=
     ⟨⟨⊥, ⊤,bot_ne_top⟩⟩
    rw[isSimpleModule_iff]
    exact IsSimpleOrder.mk fun (N:Submodule Ã (pe ⧸ pe1.comap pe.subtype))=>by
     let M:Submodule Ã pe:=N.comap (pe1.comap pe.subtype).mkQ
     have hM_ge:pe1.comap pe.subtype≤M:=by
      intro x hx
      change Submodule.Quotient.mk (p:=pe1.comap pe.subtype) x∈N
      rw[(Submodule.Quotient.mk_eq_zero _).mpr hx];exact zero_mem _
     by_cases hM_eq:M=pe1.comap pe.subtype
     · left
       rw[eq_bot_iff]
       intro q hq
       induction q using Submodule.Quotient.induction_on with
       | _ z=>
        have hz:z∈pe1.comap pe.subtype:=hM_eq ▸ hq
        exact(Submodule.Quotient.mk_eq_zero _).mpr hz
     · right
       have hM_gt:pe1.comap pe.subtype<M:=lt_of_le_of_ne hM_ge (Ne.symm hM_eq)
       have hM_top:M= ⊤ := by
        by_contra hne_top
        exact hlt_sub.2 hM_gt (lt_of_le_of_ne le_top hne_top)
       rw[eq_top_iff]
       intro q _
       induction q using Submodule.Quotient.induction_on with
       | _ z=>
        change z∈M
        rw[hM_top]
        exact Submodule.mem_top
   obtain⟨m,hm_max,⟨em⟩⟩:=isSimpleModule_iff_quot_maximal.mp hsimple
   have hm_eq:m=p.1:=by
    symm
    apply hp_max.eq_of_le hm_max.ne_top
    intro x hx
    have hann:∀y:pe ⧸ pe1.comap pe.subtype,x•y=0:=fun y=>by
     induction y using Submodule.Quotient.induction_on with
     | _ z=>
      change Submodule.Quotient.mk (p:=pe1.comap pe.subtype) (x•z)=0
      rw[Submodule.Quotient.mk_eq_zero,Submodule.mem_comap,Submodule.coe_subtype]
      change x*z.1∈p.1^(e+1)
      rw[pow_succ,mul_comm x z.1]
      exact Ideal.mul_mem_mul (z.2:z.1∈p.1^e) hx
    have h1:x•(1:Ã ⧸ m)=0:=by
     have:=congr_arg em (hann (em.symm 1))
     simpa[map_smul] using this
    rw[Algebra.smul_def,mul_one,Ideal.Quotient.algebraMap_eq] at h1
    exact Ideal.Quotient.eq_zero_iff_mem.mp h1
   subst hm_eq
   have hstep:=Module.length_eq_add_of_exact (f.restrictScalars A) (g.restrictScalars A)
    hf_inj hg_surj hex
   rw[hstep,ih,(em.restrictScalars A).length_eq,hlen_p,add_comm,Nat.cast_succ]
 exact hpow_len (Multiset.count p.1 F)
end LocalIntersectionLength
end LocalSurface2D7000
end
end
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 100000

namespace HirzebruchJung7000
set_option autoImplicit false
set_option linter.unusedSectionVars false
open IsLocalRing LocalSurface2D7000
def dot2(m w:ℤ×ℤ):ℤ:=m.1*w.1+m.2*w.2
structure HJFan(n q:ℕ) where
 r:ℕ
 hr_pos:1≤r
 ray:Fin (r+2)→ℕ×ℕ
 b:Fin r→ℕ
 hb_ge:∀k:Fin r,2≤b k
 hray0:ray ⟨0,by omega⟩=(0,n)
 hray1:ray ⟨1,by omega⟩=(1,q)
 hray_last:ray ⟨r+1,by omega⟩=(n,0)
 hx_strict:∀j:Fin (r+1),(ray j.castSucc).1<(ray j.succ).1
 hy_strict:∀j:Fin (r+1),(ray j.succ).2<(ray j.castSucc).2
 hdet:∀j:Fin (r+1),
  ((ray j.castSucc).1:ℤ)*(ray j.succ).2-((ray j.castSucc).2:ℤ)*(ray j.succ).1= -(n:ℤ)
 hcong:∀k:Fin (r+2),(n:ℤ)∣((ray k).2:ℤ)-(q:ℤ)*(ray k).1
 hrec1:∀k:Fin r,
  (ray ⟨k.1,by omega⟩).1+(ray ⟨k.1+2,by omega⟩).1=b k*(ray ⟨k.1+1,by omega⟩).1
 hrec2:∀k:Fin r,
  (ray ⟨k.1,by omega⟩).2+(ray ⟨k.1+2,by omega⟩).2=b k*(ray ⟨k.1+1,by omega⟩).2
namespace HJFan
def buildTail(x₀ y₀ x₁ y₁:ℕ)(hy₁:0<y₁)(hy:y₁<y₀):
  List (ℕ×ℕ)×List ℕ:=
 let b:ℕ:=(y₀+y₁-1)/y₁
 let x₂:ℕ:=b*x₁-x₀
 let y₂:ℕ:=b*y₁-y₀
 if h0:y₂=0 then
  ([(x₁,y₁),(x₂,0)],[b])
 else
  have hy₂_pos:0<y₂:=Nat.pos_of_ne_zero h0
  have hy₂_lt:y₂<y₁:=by
   have hdiv:y₀+y₁-1=y₁*b+(y₀+y₁-1)%y₁:=(Nat.div_add_mod _ _).symm
   have hmod:(y₀+y₁-1)%y₁<y₁:=Nat.mod_lt _ hy₁
   have hcomm:y₁*b=b*y₁:=mul_comm y₁ b
   dsimp only[y₂,b] at *
   omega
  let recRes:=buildTail x₁ y₁ x₂ y₂ hy₂_pos hy₂_lt
  ((x₁,y₁) :: recRes.1,b :: recRes.2)
termination_by y₁
private def BuildTailSpec(n q x₀ y₀ x₁ y₁:ℕ)(res:List (ℕ×ℕ)×List ℕ):Prop:=
 let rays:=(x₀,y₀) :: res.1
 let bs:=res.2
 1≤bs.length ∧
 rays.length=bs.length+2 ∧
 rays[0]? = some (x₀,y₀) ∧
 rays[1]? = some (x₁,y₁) ∧
 rays.getLast? = some (n,0) ∧
 (∀k (hk:k<bs.length),2≤bs[k]) ∧
 (∀j (hj:j+1<rays.length),rays[j].1<rays[j+1].1) ∧
 (∀j (hj:j+1<rays.length),rays[j+1].2<rays[j].2) ∧
 (∀j (hj:j+1<rays.length),
  (rays[j].1:ℤ)*rays[j+1].2-(rays[j].2:ℤ)*rays[j+1].1= -(n:ℤ)) ∧
 (∀k (hk:k<rays.length),(n:ℤ)∣(rays[k].2:ℤ)-(q:ℤ)*rays[k].1) ∧
 (∀k (hk:k+2<rays.length)(hkb:k<bs.length),
  rays[k].1+rays[k+2].1=bs[k]*rays[k+1].1 ∧
  rays[k].2+rays[k+2].2=bs[k]*rays[k+1].2)
private lemma buildTail_spec(n q:ℕ)(_hn:2≤n)(_hq1:1≤q)(_hqn:q<n)
  (hcop:Nat.Coprime n q):
  ∀(y₁ x₀ y₀ x₁:ℕ) (hy₁:0<y₁) (hy:y₁<y₀)
   (_hx:x₀<x₁)
   (_hdet:(x₀:ℤ)*y₁-(y₀:ℤ)*x₁= -(n:ℤ))
   (_hcong0:(n:ℤ)∣(y₀:ℤ)-(q:ℤ)*x₀)
   (_hcong1:(n:ℤ)∣(y₁:ℤ)-(q:ℤ)*x₁),
  BuildTailSpec n q x₀ y₀ x₁ y₁ (buildTail x₀ y₀ x₁ y₁ hy₁ hy):=by
 intro y₁
 induction y₁ using Nat.strong_induction_on with
 | ind y₁ ih=>
  intro x₀ y₀ x₁ hy₁ hy hx hdet hcong0 hcong1
  let b:ℕ:=(y₀+y₁-1)/y₁
  have hb_ge2:2≤b:=by
   have:2*y₁≤y₀+y₁-1:=by omega
   exact(Nat.le_div_iff_mul_le hy₁).mpr this
  have hby1_ge:y₀≤b*y₁:=by
   have hdiv:y₀+y₁-1=y₁*b+(y₀+y₁-1)%y₁:=(Nat.div_add_mod _ _).symm
   have hmod:(y₀+y₁-1)%y₁<y₁:=Nat.mod_lt _ hy₁
   have:y₁*b=b*y₁:=mul_comm y₁ b
   omega
  have hby1_lt:b*y₁-y₀<y₁:=by
   have hdiv:y₀+y₁-1=y₁*b+(y₀+y₁-1)%y₁:=(Nat.div_add_mod _ _).symm
   have:y₁*b=b*y₁:=mul_comm y₁ b
   omega
  let x₂:ℕ:=b*x₁-x₀
  let y₂:ℕ:=b*y₁-y₀
  have hbx1_ge:x₀+x₁<b*x₁:=by
   have h2x:2*x₁≤b*x₁:=Nat.mul_le_mul_right x₁ hb_ge2
   omega
  have hx1_lt:x₁<x₂:=by dsimp only[x₂];omega
  have hx_rec:x₀+x₂=b*x₁:=by dsimp only[x₂];omega
  have hy_rec:y₀+y₂=b*y₁:=by dsimp only[y₂];omega
  have hdet2:(x₁:ℤ)*y₂-(y₁:ℤ)*x₂= -(n:ℤ):=by
   have hx_z:(x₂:ℤ)=(b:ℤ)*x₁-x₀:=by omega
   have hy_z:(y₂:ℤ)=(b:ℤ)*y₁-y₀:=by omega
   rw[hx_z,hy_z]
   linear_combination hdet
  have hcong2:(n:ℤ)∣(y₂:ℤ)-(q:ℤ)*x₂:=by
   have hx_z:(x₂:ℤ)=(b:ℤ)*x₁-x₀:=by omega
   have hy_z:(y₂:ℤ)=(b:ℤ)*y₁-y₀:=by omega
   rw[hx_z,hy_z]
   have hcomb:(b:ℤ)*y₁-y₀-q*(b*x₁-x₀) =
     (b:ℤ)*(y₁-q*x₁)-(y₀-q*x₀):=by ring
   rw[hcomb]
   exact dvd_sub (dvd_mul_of_dvd_right hcong1 _) hcong0
  by_cases h0:y₂=0
  · have hx2_eq:x₂=n:=by
     rw[h0,Nat.cast_zero,mul_zero,zero_sub] at hdet2
     rw[h0,Nat.cast_zero,zero_sub] at hcong2
     have hmul:(y₁:ℤ)*x₂=n:=by linarith
     have hdvd_qx:(n:ℤ)∣(q:ℤ)*x₂:=by
      obtain⟨t,ht⟩:=hcong2
      exact⟨-t,by linarith⟩
     have hcop_z:IsCoprime (n:ℤ) (q:ℤ):=Nat.isCoprime_iff_coprime.mpr hcop
     have hdvd_x:(n:ℤ)∣(x₂:ℤ):=hcop_z.dvd_of_dvd_mul_left hdvd_qx
     have hx2_pos:0<x₂:=by omega
     have hn_le:(n:ℤ)≤(x₂:ℤ):=Int.le_of_dvd (by omega) hdvd_x
     have hx2_le:(x₂:ℤ)≤(n:ℤ):=by
      have:(1:ℤ)*x₂≤(y₁:ℤ)*x₂:=
       mul_le_mul_of_nonneg_right (by omega) (by omega)
      linarith
     omega
    have hres:buildTail x₀ y₀ x₁ y₁ hy₁ hy=([(x₁,y₁),(x₂,0)],[b]):=by
     rw[buildTail]
     simp only[b,x₂,y₂,h0, ↓reduceDIte]
    rw[hres]
    refine⟨by simp,by simp,rfl,rfl,by simp[hx2_eq], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk
      have hk0:k=0:=by simp at hk;omega
      subst hk0;exact hb_ge2
    · intro j hj
      have hj':j=0∨j=1:=by simp at hj;omega
      rcases hj' with rfl | rfl
      · exact hx
      · exact hx1_lt
    · intro j hj
      have hj':j=0∨j=1:=by simp at hj;omega
      rcases hj' with rfl | rfl
      · exact hy
      · exact hy₁
    · intro j hj
      have hj':j=0∨j=1:=by simp at hj;omega
      rcases hj' with rfl | rfl
      · exact hdet
      · simpa[h0] using hdet2
    · intro k hk
      have hk':k=0∨k=1∨k=2:=by simp at hk;omega
      rcases hk' with rfl | rfl | rfl
      · exact hcong0
      · exact hcong1
      · simpa[h0] using hcong2
    · intro k hk hkb
      have hk0:k=0:=by simp at hkb;omega
      subst hk0
      exact⟨hx_rec,by simpa[h0] using hy_rec⟩
  · have hy₂_pos:0<y₂:=Nat.pos_of_ne_zero h0
    have hres:buildTail x₀ y₀ x₁ y₁ hy₁ hy =
      ((x₁,y₁) :: (buildTail x₁ y₁ x₂ y₂ hy₂_pos hby1_lt).1,
       b :: (buildTail x₁ y₁ x₂ y₂ hy₂_pos hby1_lt).2):=by
     rw[buildTail]
     simp only[b,x₂,y₂,h0, ↓reduceDIte]
    have hih:=ih y₂ hby1_lt x₁ y₁ x₂ hy₂_pos hby1_lt hx1_lt hdet2 hcong1 hcong2
    rw[hres]
    unfold BuildTailSpec at hih ⊢
    dsimp only at hih ⊢
    rcases hih with ⟨hbs_pos,hlen,hr0,hr1,hlast,hb_ge,hx_st,hy_st,hdet_i,hcong_i,hrec_i⟩
    set tail:=buildTail x₁ y₁ x₂ y₂ hy₂_pos hby1_lt
    have hlen':tail.1.length=tail.2.length+1:=by
     simp only[List.length_cons] at hlen;omega
    have htail1_ne:tail.1≠[]:=by
     intro hnil
     have:tail.1.length=0:=by simp[hnil]
     omega
    refine⟨by simp,by simp[hlen'],rfl,rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h1:((x₀,y₀) :: (x₁,y₁) :: tail.1).getLast? = ((x₁,y₁) :: tail.1).getLast? := by
       simp
      rw[h1];exact hlast
    · intro k hk
      cases k with
      | zero=>exact hb_ge2
      | succ k=>exact hb_ge k (by simp at hk;omega)
    · intro j hj
      cases j with
      | zero=>exact hx
      | succ j=>exact hx_st j (by simp only[List.length_cons] at hj ⊢;omega)
    · intro j hj
      cases j with
      | zero=>exact hy
      | succ j=>exact hy_st j (by simp only[List.length_cons] at hj ⊢;omega)
    · intro j hj
      cases j with
      | zero=>exact hdet
      | succ j=>exact hdet_i j (by simp only[List.length_cons] at hj ⊢;omega)
    · intro k hk
      cases k with
      | zero=>exact hcong0
      | succ k=>exact hcong_i k (by simp only[List.length_cons] at hk ⊢;omega)
    · intro k hk hkb
      cases k with
      | zero=>
       have ht0:tail.1[0]'(by omega)=(x₂,y₂):=by
        have h1:((x₁,y₁) :: tail.1)[1]? = some (x₂,y₂):=hr1
        simp only[List.getElem?_cons_succ] at h1
        have hlt:0<tail.1.length:=by omega
        rw[List.getElem?_eq_getElem hlt] at h1
        exact Option.some.inj h1
       simp only[List.getElem_cons_zero,List.getElem_cons_succ,ht0]
       exact⟨hx_rec,hy_rec⟩
      | succ k=>
       exact hrec_i k (by simp only[List.length_cons] at hk ⊢;omega) (by simp only[List.length_cons] at hkb ⊢;omega)
def ofCoprime(n q:ℕ)(hn:2≤n)(hq1:1≤q)(hqn:q<n)(hcop:Nat.Coprime n q):
  HJFan n q:=by
 have hspec:=buildTail_spec n q hn hq1 hqn hcop q 0 n 1 (by omega) hqn (by omega)
  (by simp) (by simp) (by simp)
 unfold BuildTailSpec at hspec
 dsimp only at hspec
 set res:=buildTail 0 n 1 q (by omega) hqn
 set rays:=(0,n) :: res.1
 set bs:=res.2
 rcases hspec with ⟨hbs_pos,hlen,hr0,hr1,hlast,hb_ge,hx_st,hy_st,hdet_i,hcong_i,hrec_i⟩
 have hbs_pos':1≤bs.length:=hbs_pos
 have hlen':rays.length=bs.length+2:=hlen
 refine
  { r:=bs.length
    hr_pos:=hbs_pos'
    ray:=fun k=>rays[k.1]'(by omega)
    b:=fun k=>bs[k.1]'k.2
    hb_ge:=fun k=>hb_ge k.1 k.2
    hray0:=by rfl
    hray1:=by
     have hlt:1<rays.length:=by omega
     have h1:rays[1]? = some (1,q):=hr1
     rw[List.getElem?_eq_getElem hlt] at h1
     exact Option.some.inj h1
    hray_last:=by
     have hlt:rays.length-1<rays.length:=by omega
     have h1:rays.getLast? = some (rays[rays.length-1]'hlt):=
      (List.getLast?_eq_getElem? (l:=rays)).trans (List.getElem?_eq_getElem hlt)
     rw[hlast] at h1
     have hidx:bs.length+1=rays.length-1:=by omega
     simpa[hidx] using (Option.some.inj h1).symm
    hx_strict:=fun j=>hx_st j.1 (by omega)
    hy_strict:=fun j=>hy_st j.1 (by omega)
    hdet:=fun j=>hdet_i j.1 (by omega)
    hcong:=fun k=>hcong_i k.1 (by omega)
    hrec1:=fun k=>(hrec_i k.1 (by omega) k.2).1
    hrec2:=fun k=>(hrec_i k.1 (by omega) k.2).2 }
variable{n q:ℕ}(F:HJFan n q)
lemma ray_x_le(k:Fin (F.r+2)):(F.ray k).1≤n:=by
 have hmono:∀a b:Fin (F.r+2),a≤b→(F.ray a).1≤(F.ray b).1:=by
  intro a b hab
  have hstep:∀d:ℕ, ∀i (hi:i+d<F.r+2),
    (F.ray ⟨i,by omega⟩).1≤(F.ray ⟨i+d,hi⟩).1:=by
   intro d
   induction d with
   | zero=>intro i hi;exact le_rfl
   | succ d ih=>
    intro i hi
    have h1:=ih i (by omega)
    have h2:=F.hx_strict ⟨i+d,by omega⟩
    exact le_trans h1 (le_of_lt h2)
  have hd:a.1+(b.1-a.1)=b.1:=Nat.add_sub_of_le hab
  have h:=hstep (b.1-a.1) a.1 (by omega)
  simpa[hd] using h
 have hle:=hmono k ⟨F.r+1,by omega⟩ (Fin.le_iff_val_le_val.mpr (by dsimp only;omega))
 simpa[F.hray_last] using hle
lemma ray_y_le(k:Fin (F.r+2)):(F.ray k).2≤n:=by
 have hanti:∀a b:Fin (F.r+2),a≤b→(F.ray b).2≤(F.ray a).2:=by
  intro a b hab
  have hstep:∀d:ℕ, ∀i (hi:i+d<F.r+2),
    (F.ray ⟨i+d,hi⟩).2≤(F.ray ⟨i,by omega⟩).2:=by
   intro d
   induction d with
   | zero=>intro i hi;exact le_rfl
   | succ d ih=>
    intro i hi
    have h1:=ih i (by omega)
    have h2:=F.hy_strict ⟨i+d,by omega⟩
    exact le_trans (le_of_lt h2) h1
  have hd:a.1+(b.1-a.1)=b.1:=Nat.add_sub_of_le hab
  have h:=hstep (b.1-a.1) a.1 (by omega)
  simpa[hd] using h
 have hle:=hanti ⟨0,by omega⟩ k (Fin.le_iff_val_le_val.mpr (by dsimp only;omega))
 rw[F.hray0] at hle
 exact hle
lemma ray_y_pos_of_lt{k:Fin (F.r+2)}(hk:k.1<F.r+1):1≤(F.ray k).2:=by
 have hanti:∀d:ℕ, ∀i (hi:i+d<F.r+2),
   (F.ray ⟨i+d,hi⟩).2≤(F.ray ⟨i,by omega⟩).2:=by
  intro d;induction d with
  | zero=>intro i _;exact le_rfl
  | succ d ih=>
   intro i hi
   exact le_trans (le_of_lt (F.hy_strict ⟨i+d,by omega⟩)) (ih i (by omega))
 have hlt:(F.ray ⟨F.r+1,by omega⟩).2<(F.ray k).2:=by
  have hstep:=F.hy_strict ⟨k.1,hk⟩
  have hle:(F.ray ⟨F.r+1,by omega⟩).2≤(F.ray ⟨k.1+1,by omega⟩).2:=by
   have hd:(k.1+1)+(F.r-k.1)=F.r+1:=by omega
   simpa[hd] using hanti (F.r-k.1) (k.1+1) (by omega)
  exact lt_of_le_of_lt hle hstep
 simp[F.hray_last] at hlt
 omega
def rayZ(k:Fin (F.r+2)):ℤ×ℤ:=
 ((F.ray k).1,(F.ray k).2)
def dualX(j:Fin (F.r+1)):ℤ×ℤ:=
 (-((F.ray j.succ).2:ℤ),((F.ray j.succ).1:ℤ))
def dualY(j:Fin (F.r+1)):ℤ×ℤ:=
 (((F.ray j.castSucc).2:ℤ), -((F.ray j.castSucc).1:ℤ))
def InDualLattice(n q:ℕ)(m:ℤ×ℤ):Prop:=
 (n:ℤ)∣m.1+(q:ℤ)*m.2
lemma dualX_mem(j:Fin (F.r+1)):InDualLattice n q (F.dualX j):=by
 have h:=F.hcong j.succ
 obtain⟨t,ht⟩:=h
 refine⟨-t, ?_⟩
 dsimp only[dualX]
 linarith
lemma dualY_mem(j:Fin (F.r+1)):InDualLattice n q (F.dualY j):=by
 have h:=F.hcong j.castSucc
 obtain⟨t,ht⟩:=h
 refine⟨t, ?_⟩
 dsimp only[dualY]
 linarith
lemma dvd_dot_rayZ{m:ℤ×ℤ}(hm:InDualLattice n q m)(k:Fin (F.r+2)):
  (n:ℤ)∣dot2 m (F.rayZ k):=by
 obtain⟨t₁,ht₁⟩:=hm
 obtain⟨t₂,ht₂⟩:=F.hcong k
 refine⟨t₁*(F.ray k).1+m.2*t₂, ?_⟩
 dsimp only[dot2,rayZ]
 linear_combination (F.ray k).1*ht₁+m.2*ht₂
def pair(m:ℤ×ℤ)(k:Fin (F.r+2)):ℤ:=
 dot2 m (F.rayZ k)/(n:ℤ)
lemma mul_pair{m:ℤ×ℤ}(hm:InDualLattice n q m)(k:Fin (F.r+2)):
  (n:ℤ)*F.pair m k=dot2 m (F.rayZ k):=by
 unfold pair
 exact Int.mul_ediv_cancel' (F.dvd_dot_rayZ hm k)
lemma pair_add(hn:0<n){m₁ m₂:ℤ×ℤ}
  (h₁:InDualLattice n q m₁)(h₂:InDualLattice n q m₂)(k:Fin (F.r+2)):
  F.pair (m₁.1+m₂.1,m₁.2+m₂.2) k=F.pair m₁ k+F.pair m₂ k:=by
 have hsum:InDualLattice n q (m₁.1+m₂.1,m₁.2+m₂.2):=by
  obtain⟨t₁,ht₁⟩:=h₁;obtain⟨t₂,ht₂⟩:=h₂
  exact⟨t₁+t₂,by dsimp only;linear_combination ht₁+ht₂⟩
 have hn0:(n:ℤ)≠0:=by omega
 apply mul_left_cancel₀ hn0
 rw[mul_add,F.mul_pair hsum,F.mul_pair h₁,F.mul_pair h₂]
 dsimp only[dot2,rayZ]
 ring
lemma pair_smul(hn:0<n)(c:ℤ){m:ℤ×ℤ}(hm:InDualLattice n q m)(k:Fin (F.r+2)):
  F.pair (c*m.1,c*m.2) k=c*F.pair m k:=by
 have hsc:InDualLattice n q (c*m.1,c*m.2):=by
  obtain⟨t,ht⟩:=hm;exact⟨c*t,by dsimp only;linear_combination c*ht⟩
 have hn0:(n:ℤ)≠0:=by omega
 apply mul_left_cancel₀ hn0
 rw[F.mul_pair hsc,mul_left_comm,F.mul_pair hm]
 dsimp only[dot2,rayZ]
 ring
lemma pair_dualX_left(hn:0<n)(j:Fin (F.r+1)):F.pair (F.dualX j) j.castSucc=1:=by
 have hn0:(n:ℤ)≠0:=by omega
 apply mul_left_cancel₀ hn0
 rw[F.mul_pair (F.dualX_mem j),mul_one]
 dsimp only[dot2,dualX,rayZ]
 linear_combination -(F.hdet j)
lemma pair_dualX_right(hn:0<n)(j:Fin (F.r+1)):F.pair (F.dualX j) j.succ=0:=by
 have hn0:(n:ℤ)≠0:=by omega
 apply mul_left_cancel₀ hn0
 rw[F.mul_pair (F.dualX_mem j),mul_zero]
 dsimp only[dot2,dualX,rayZ]
 ring
lemma pair_dualY_left(hn:0<n)(j:Fin (F.r+1)):F.pair (F.dualY j) j.castSucc=0:=by
 have hn0:(n:ℤ)≠0:=by omega
 apply mul_left_cancel₀ hn0
 rw[F.mul_pair (F.dualY_mem j),mul_zero]
 dsimp only[dot2,dualY,rayZ]
 ring
lemma pair_dualY_right(hn:0<n)(j:Fin (F.r+1)):F.pair (F.dualY j) j.succ=1:=by
 have hn0:(n:ℤ)≠0:=by omega
 apply mul_left_cancel₀ hn0
 rw[F.mul_pair (F.dualY_mem j),mul_one]
 dsimp only[dot2,dualY,rayZ]
 linear_combination -(F.hdet j)
lemma pair_zero_eq_snd(hn:0<n){m:ℤ×ℤ}(hm:InDualLattice n q m):
  F.pair m ⟨0,by omega⟩=m.2:=by
 have hn0:(n:ℤ)≠0:=by omega
 apply mul_left_cancel₀ hn0
 rw[F.mul_pair hm]
 dsimp only[dot2,rayZ]
 rw[F.hray0]
 simp[mul_comm]
lemma pair_last_eq_fst(hn:0<n){m:ℤ×ℤ}(hm:InDualLattice n q m):
  F.pair m ⟨F.r+1,by omega⟩=m.1:=by
 have hn0:(n:ℤ)≠0:=by omega
 apply mul_left_cancel₀ hn0
 rw[F.mul_pair hm]
 simp[dot2,rayZ,F.hray_last,mul_comm]
lemma expand_in_chart(hn:0<n){m:ℤ×ℤ}(hm:InDualLattice n q m)(j:Fin (F.r+1)):
  m=(F.pair m j.castSucc*(F.dualX j).1+F.pair m j.succ*(F.dualY j).1,
     F.pair m j.castSucc*(F.dualX j).2+F.pair m j.succ*(F.dualY j).2):=by
 have hn0:(n:ℤ)≠0:=by omega
 have hp1:=F.mul_pair hm j.castSucc
 have hp2:=F.mul_pair hm j.succ
 have hd:=F.hdet j
 dsimp only[dot2,rayZ] at hp1 hp2
 ext
 · apply mul_left_cancel₀ hn0
   dsimp only[dualX,dualY]
   linear_combination ((F.ray j.succ).2:ℤ)*hp1-((F.ray j.castSucc).2:ℤ)*hp2+m.1*hd
 · apply mul_left_cancel₀ hn0
   dsimp only[dualX,dualY]
   linear_combination -((F.ray j.succ).1:ℤ)*hp1+((F.ray j.castSucc).1:ℤ)*hp2+m.2*hd
lemma pair_rec(hn:0<n){m:ℤ×ℤ}(hm:InDualLattice n q m)(k:Fin F.r):
  F.pair m ⟨k.1,by omega⟩+F.pair m ⟨k.1+2,by omega⟩ =
   (F.b k:ℤ)*F.pair m ⟨k.1+1,by omega⟩:=by
 have hn0:(n:ℤ)≠0:=by omega
 apply mul_left_cancel₀ hn0
 rw[mul_add,F.mul_pair hm,F.mul_pair hm,mul_left_comm,F.mul_pair hm]
 dsimp only[dot2,rayZ]
 have h1z:((F.ray ⟨k.1,by omega⟩).1:ℤ)+((F.ray ⟨k.1+2,by omega⟩).1:ℤ) =
   (F.b k:ℤ)*((F.ray ⟨k.1+1,by omega⟩).1:ℤ):=by exact_mod_cast F.hrec1 k
 have h2z:((F.ray ⟨k.1,by omega⟩).2:ℤ)+((F.ray ⟨k.1+2,by omega⟩).2:ℤ) =
   (F.b k:ℤ)*((F.ray ⟨k.1+1,by omega⟩).2:ℤ):=by exact_mod_cast F.hrec2 k
 linear_combination m.1*h1z+m.2*h2z
lemma abs_pair_dualX_le(hn:0<n)(j:Fin (F.r+1))(k:Fin (F.r+2)):
  |F.pair (F.dualX j) k| ≤ (n:ℤ):=by
 have hn0:(0:ℤ)<n:=by omega
 have hmul:(n:ℤ)*F.pair (F.dualX j) k =
   -((F.ray j.succ).2:ℤ)*(F.ray k).1+((F.ray j.succ).1:ℤ)*(F.ray k).2:=
  F.mul_pair (F.dualX_mem j) k
 have h1:((F.ray j.succ).2:ℤ)≤n:=by exact_mod_cast F.ray_y_le j.succ
 have h2:((F.ray j.succ).1:ℤ)≤n:=by exact_mod_cast F.ray_x_le j.succ
 have h3:((F.ray k).1:ℤ)≤n:=by exact_mod_cast F.ray_x_le k
 have h4:((F.ray k).2:ℤ)≤n:=by exact_mod_cast F.ray_y_le k
 have hprod1:((F.ray j.succ).2:ℤ)*(F.ray k).1≤(n:ℤ)*n:=
  mul_le_mul h1 h3 (by omega) (by omega)
 have hprod2:((F.ray j.succ).1:ℤ)*(F.ray k).2≤(n:ℤ)*n:=
  mul_le_mul h2 h4 (by omega) (by omega)
 have hprod1_nn:0≤((F.ray j.succ).2:ℤ)*(F.ray k).1:=by positivity
 have hprod2_nn:0≤((F.ray j.succ).1:ℤ)*(F.ray k).2:=by positivity
 rw[abs_le]
 constructor
 · nlinarith
 · nlinarith
lemma abs_pair_dualY_le(hn:0<n)(j:Fin (F.r+1))(k:Fin (F.r+2)):
  |F.pair (F.dualY j) k| ≤ (n:ℤ):=by
 have hn0:(0:ℤ)<n:=by omega
 have hmul:(n:ℤ)*F.pair (F.dualY j) k =
   ((F.ray j.castSucc).2:ℤ)*(F.ray k).1-((F.ray j.castSucc).1:ℤ)*(F.ray k).2:=by
  rw[F.mul_pair (F.dualY_mem j)]
  dsimp only[dot2,dualY,rayZ]
  ring
 have h1:((F.ray j.castSucc).2:ℤ)≤n:=by exact_mod_cast F.ray_y_le j.castSucc
 have h2:((F.ray j.castSucc).1:ℤ)≤n:=by exact_mod_cast F.ray_x_le j.castSucc
 have h3:((F.ray k).1:ℤ)≤n:=by exact_mod_cast F.ray_x_le k
 have h4:((F.ray k).2:ℤ)≤n:=by exact_mod_cast F.ray_y_le k
 have hprod1:((F.ray j.castSucc).2:ℤ)*(F.ray k).1≤(n:ℤ)*n:=
  mul_le_mul h1 h3 (by omega) (by omega)
 have hprod2:((F.ray j.castSucc).1:ℤ)*(F.ray k).2≤(n:ℤ)*n:=
  mul_le_mul h2 h4 (by omega) (by omega)
 have hprod1_nn:0≤((F.ray j.castSucc).2:ℤ)*(F.ray k).1:=by positivity
 have hprod2_nn:0≤((F.ray j.castSucc).1:ℤ)*(F.ray k).2:=by positivity
 rw[abs_le]
 constructor
 · nlinarith
 · nlinarith
def weight(k:Fin (F.r+2)):ℤ:=
 (n:ℤ)*(k.1:ℤ)*((F.r+1-k.1:ℕ):ℤ)
lemma weight_zero:F.weight ⟨0,by omega⟩=0:=by simp[weight]
lemma weight_last:F.weight ⟨F.r+1,by omega⟩=0:=by simp[weight]
lemma weight_nonneg(k:Fin (F.r+2)):0≤F.weight k:=by
 unfold weight;positivity
lemma weight_strict_concave(k:Fin F.r):
  2*(n:ℤ) ≤
   (F.b k:ℤ)*F.weight ⟨k.1+1,by omega⟩ -
    F.weight ⟨k.1,by omega⟩-F.weight ⟨k.1+2,by omega⟩:=by
 have hb:(2:ℤ)≤F.b k:=by exact_mod_cast F.hb_ge k
 have hw_nn:0≤F.weight ⟨k.1+1,by omega⟩:=F.weight_nonneg _
 have h1:2*F.weight ⟨k.1+1,by omega⟩≤(F.b k:ℤ)*F.weight ⟨k.1+1,by omega⟩:=
  mul_le_mul_of_nonneg_right hb hw_nn
 have h2:2*F.weight ⟨k.1+1,by omega⟩-F.weight ⟨k.1,by omega⟩-F.weight ⟨k.1+2,by omega⟩ =
   2*(n:ℤ):=by
  unfold weight
  have ha:((F.r+1-k.1:ℕ):ℤ)=(F.r:ℤ)+1-k.1:=by omega
  have hb':((F.r+1-(k.1+1):ℕ):ℤ)=(F.r:ℤ)-k.1:=by omega
  have hc:((F.r+1-(k.1+2):ℕ):ℤ)=(F.r:ℤ)-1-k.1:=by omega
  simp only[Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  rw[ha,hb',hc]
  ring
 linarith
def vertex(j:Fin (F.r+1)):ℤ×ℤ:=
 (F.weight j.castSucc*(F.dualX j).1+F.weight j.succ*(F.dualY j).1,
  F.weight j.castSucc*(F.dualX j).2+F.weight j.succ*(F.dualY j).2)
lemma vertex_mem(j:Fin (F.r+1)):InDualLattice n q (F.vertex j):=by
 obtain⟨tx,htx⟩:=F.dualX_mem j
 obtain⟨ty,hty⟩:=F.dualY_mem j
 refine⟨F.weight j.castSucc*tx+F.weight j.succ*ty, ?_⟩
 dsimp only[vertex]
 linear_combination F.weight j.castSucc*htx+F.weight j.succ*hty
lemma pair_vertex_left(hn:0<n)(j:Fin (F.r+1)):
  F.pair (F.vertex j) j.castSucc=F.weight j.castSucc:=by
 have hx_sc:InDualLattice n q (F.weight j.castSucc*(F.dualX j).1,F.weight j.castSucc*(F.dualX j).2):=by
  obtain⟨t,ht⟩:=F.dualX_mem j
  exact⟨F.weight j.castSucc*t,by linear_combination F.weight j.castSucc*ht⟩
 have hy_sc:InDualLattice n q (F.weight j.succ*(F.dualY j).1,F.weight j.succ*(F.dualY j).2):=by
  obtain⟨t,ht⟩:=F.dualY_mem j
  exact⟨F.weight j.succ*t,by linear_combination F.weight j.succ*ht⟩
 have h1:=F.pair_add hn hx_sc hy_sc j.castSucc
 change F.pair (F.weight j.castSucc*(F.dualX j).1+F.weight j.succ*(F.dualY j).1,
  F.weight j.castSucc*(F.dualX j).2+F.weight j.succ*(F.dualY j).2) j.castSucc=_
 rw[h1,F.pair_smul hn _ (F.dualX_mem j),F.pair_smul hn _ (F.dualY_mem j),
  F.pair_dualX_left hn,F.pair_dualY_left hn]
 ring
lemma pair_vertex_right(hn:0<n)(j:Fin (F.r+1)):
  F.pair (F.vertex j) j.succ=F.weight j.succ:=by
 have hx_sc:InDualLattice n q (F.weight j.castSucc*(F.dualX j).1,F.weight j.castSucc*(F.dualX j).2):=by
  obtain⟨t,ht⟩:=F.dualX_mem j
  exact⟨F.weight j.castSucc*t,by linear_combination F.weight j.castSucc*ht⟩
 have hy_sc:InDualLattice n q (F.weight j.succ*(F.dualY j).1,F.weight j.succ*(F.dualY j).2):=by
  obtain⟨t,ht⟩:=F.dualY_mem j
  exact⟨F.weight j.succ*t,by linear_combination F.weight j.succ*ht⟩
 have h1:=F.pair_add hn hx_sc hy_sc j.succ
 change F.pair (F.weight j.castSucc*(F.dualX j).1+F.weight j.succ*(F.dualY j).1,
  F.weight j.castSucc*(F.dualX j).2+F.weight j.succ*(F.dualY j).2) j.succ=_
 rw[h1,F.pair_smul hn _ (F.dualX_mem j),F.pair_smul hn _ (F.dualY_mem j),
  F.pair_dualX_right hn,F.pair_dualY_right hn]
 ring
lemma pair_vertex_ge_add_two_n(hn:0<n)(j:Fin (F.r+1))(k:Fin (F.r+2))
  (hk1:k≠j.castSucc)(hk2:k≠j.succ):
  F.weight k+2*(n:ℤ)≤F.pair (F.vertex j) k:=by
 let g:ℕ→ℤ:=fun t=>if ht:t<F.r+2 then F.pair (F.vertex j) ⟨t,ht⟩-F.weight ⟨t,ht⟩ else 0
 have hg_val:∀(t:Fin (F.r+2)),g t.1=F.pair (F.vertex j) t-F.weight t:=fun t=>by
  simp only[g,dite_eq_left t.2]
 have hg_j:g j.1=0:=by
  have:=hg_val j.castSucc
  simp[F.pair_vertex_left hn] at this
  exact this
 have hg_j1:g (j.1+1)=0:=by
  have:=hg_val j.succ
  simp[F.pair_vertex_right hn] at this
  exact this
 have hstep:∀(t:ℕ) (ht:t<F.r),
   g t+g (t+2)≥(F.b ⟨t,ht⟩:ℤ)*g (t+1)+2*(n:ℤ):=by
  intro t ht
  have h0:=hg_val ⟨t,by omega⟩
  have h1:=hg_val ⟨t+1,by omega⟩
  have h2:=hg_val ⟨t+2,by omega⟩
  have hpr:=F.pair_rec hn (F.vertex_mem j) ⟨t,ht⟩
  have hcv:=F.weight_strict_concave ⟨t,ht⟩
  dsimp only at h0 h1 h2 hpr hcv
  rw[h0,h1,h2,mul_sub]
  linarith
 have hright:∀d:ℕ,j.1+1+d<F.r+2 →
   0≤g (j.1+1+d) ∧
   (1≤d→2*(n:ℤ)≤g (j.1+1+d)∧g (j.1+d)≤g (j.1+1+d)):=by
  intro d
  induction d with
  | zero=>
   intro _
   refine⟨by simp[hg_j1],fun h=>by omega⟩
  | succ d ih=>
   intro hd
   cases d with
   | zero=>
    have hst:=hstep j.1 (by omega)
    rw[hg_j,hg_j1,mul_zero,zero_add,zero_add] at hst
    have hge:2*(n:ℤ)≤g (j.1+2):=by linarith
    refine⟨by linarith,fun _=>⟨hge,by rw[hg_j1];linarith⟩⟩
   | succ d=>
    have ih_prev:=ih (by omega)
    have⟨h2n_prev,hmono_prev⟩:=ih_prev.2 (by omega)
    have hst:=hstep (j.1+d+1) (by omega)
    have hb:(2:ℤ)≤F.b ⟨j.1+d+1,by omega⟩:=by
     exact_mod_cast F.hb_ge ⟨j.1+d+1,by omega⟩
    have heq1:j.1+1+(d+1)=j.1+d+2:=by omega
    have heq2:j.1+(d+1)=j.1+d+1:=by omega
    have heq3:j.1+1+(d+1+1)=j.1+d+3:=by omega
    have heq4:j.1+(d+1+1)=j.1+d+2:=by omega
    rw[heq1] at ih_prev h2n_prev hmono_prev
    rw[heq2] at hmono_prev
    rw[heq3,heq4]
    have hmul:2*g (j.1+d+2)≤(F.b ⟨j.1+d+1,by omega⟩:ℤ)*g (j.1+d+2):=
     mul_le_mul_of_nonneg_right hb ih_prev.1
    have hst':g (j.1+d+1)+g (j.1+d+3) ≥
      (F.b ⟨j.1+d+1,by omega⟩:ℤ)*g (j.1+d+2)+2*(n:ℤ):=hst
    refine⟨by linarith,fun _=>⟨by linarith,by linarith⟩⟩
 have hleft:∀d:ℕ,d≤j.1 →
   0≤g (j.1-d) ∧
   (1≤d→2*(n:ℤ)≤g (j.1-d)∧g (j.1-d+1)≤g (j.1-d)):=by
  intro d
  induction d with
  | zero=>
   intro _
   refine⟨by simp[hg_j],fun h=>by omega⟩
  | succ d ih=>
   intro hd
   cases d with
   | zero=>
    have hst:=hstep (j.1-1) (by omega)
    have heq1:j.1-1+1=j.1:=by omega
    have heq2:j.1-1+2=j.1+1:=by omega
    rw[heq1,heq2,hg_j,hg_j1] at hst
    refine⟨by linarith,fun _=>⟨by linarith,by rw[heq1,hg_j];linarith⟩⟩
   | succ d=>
    have ih_prev:=ih (by omega)
    have⟨h2n_prev,hmono_prev⟩:=ih_prev.2 (by omega)
    have hst:=hstep (j.1-(d+2)) (by omega)
    have hb:(2:ℤ)≤F.b ⟨j.1-(d+2),by omega⟩:=by
     exact_mod_cast F.hb_ge ⟨j.1-(d+2),by omega⟩
    have heq1:j.1-(d+2)+1=j.1-(d+1):=by omega
    have heq2:j.1-(d+2)+2=j.1-(d+1)+1:=by omega
    rw[heq1,heq2] at hst
    have hmul:2*g (j.1-(d+1))≤(F.b ⟨j.1-(d+2),by omega⟩:ℤ)*g (j.1-(d+1)):=
     mul_le_mul_of_nonneg_right hb ih_prev.1
    refine⟨by linarith,fun _=>⟨by linarith,by rw[heq1];linarith⟩⟩
 have hcases:k.1<j.1∨j.1+1<k.1:=by
  have h1:k.1≠j.1:=fun h=>hk1 (Fin.ext h)
  have h2:k.1≠j.1+1:=fun h=>hk2 (Fin.ext h)
  omega
 rcases hcases with hlt | hgt
 · have h:=(hleft (j.1-k.1) (by omega)).2 (by omega)
   have heq:j.1-(j.1-k.1)=k.1:=by omega
   rw[heq,hg_val k] at h
   linarith
 · have h:=(hright (k.1-(j.1+1)) (by omega)).2 (by omega)
   have heq:j.1+1+(k.1-(j.1+1))=k.1:=by omega
   rw[heq,hg_val k] at h
   linarith
lemma pair_vertex_ge(hn:0<n)(j:Fin (F.r+1))(k:Fin (F.r+2)):
  F.weight k≤F.pair (F.vertex j) k:=by
 by_cases h1:k=j.castSucc
 · subst h1;exact le_of_eq (F.pair_vertex_left hn j).symm
 · by_cases h2:k=j.succ
   · subst h2;exact le_of_eq (F.pair_vertex_right hn j).symm
   · have:=F.pair_vertex_ge_add_two_n hn j k h1 h2
     linarith
lemma pair_vertex_add_dualX_ge(hn:0<n)(j:Fin (F.r+1))(k:Fin (F.r+2)):
  F.weight k≤F.pair ((F.vertex j).1+(F.dualX j).1,(F.vertex j).2+(F.dualX j).2) k:=by
 rw[F.pair_add hn (F.vertex_mem j) (F.dualX_mem j)]
 by_cases h1:k=j.castSucc
 · subst h1;rw[F.pair_vertex_left hn,F.pair_dualX_left hn];omega
 · by_cases h2:k=j.succ
   · subst h2;rw[F.pair_vertex_right hn,F.pair_dualX_right hn];omega
   · have hv:=F.pair_vertex_ge_add_two_n hn j k h1 h2
     have hx:=(abs_le.mp (F.abs_pair_dualX_le hn j k)).1
     linarith
lemma pair_vertex_add_dualY_ge(hn:0<n)(j:Fin (F.r+1))(k:Fin (F.r+2)):
  F.weight k≤F.pair ((F.vertex j).1+(F.dualY j).1,(F.vertex j).2+(F.dualY j).2) k:=by
 rw[F.pair_add hn (F.vertex_mem j) (F.dualY_mem j)]
 by_cases h1:k=j.castSucc
 · subst h1;rw[F.pair_vertex_left hn,F.pair_dualY_left hn];omega
 · by_cases h2:k=j.succ
   · subst h2;rw[F.pair_vertex_right hn,F.pair_dualY_right hn];omega
   · have hv:=F.pair_vertex_ge_add_two_n hn j k h1 h2
     have hy:=(abs_le.mp (F.abs_pair_dualY_le hn j k)).1
     linarith
lemma vertex_snd_zero:(F.vertex ⟨0,by omega⟩).2=0:=by
 dsimp only[vertex,dualX,dualY]
 have h0:(⟨0,by omega⟩:Fin (F.r+1)).castSucc=⟨0,by omega⟩:=rfl
 have h1:(⟨0,by omega⟩:Fin (F.r+1)).succ=⟨1,by omega⟩:=rfl
 rw[h0,h1,F.hray0,F.weight_zero]
 simp
lemma vertex_fst_last:(F.vertex ⟨F.r,by omega⟩).1=0:=by
 simp[vertex,dualX,dualY,F.hray_last,F.weight_last]
theorem exists_vertex_convex_dominance(hn:0<n){m:ℤ×ℤ}(hm:InDualLattice n q m)
  (hI:∀k:Fin (F.r+2),F.weight k≤F.pair m k):
  ∃(j₁ j₂:Fin (F.r+1)) (l₁ l₂:ℕ),0<l₂ ∧
   0≤((l₁+l₂:ℕ):ℤ)*m.1-(l₁:ℤ)*(F.vertex j₁).1-(l₂:ℤ)*(F.vertex j₂).1 ∧
   0≤((l₁+l₂:ℕ):ℤ)*m.2-(l₁:ℤ)*(F.vertex j₁).2-(l₂:ℤ)*(F.vertex j₂).2:=by
 have hm1_nn:0≤ m.1:=by
  rw[←F.pair_last_eq_fst hn hm];exact le_trans (F.weight_nonneg _) (hI _)
 have hm2_nn:0≤ m.2:=by
  rw[←F.pair_zero_eq_snd hn hm];exact le_trans (F.weight_nonneg _) (hI _)
 by_cases hbig:(F.vertex ⟨0,by omega⟩).1≤ m.1
 · refine⟨⟨0,by omega⟩,⟨0,by omega⟩,0,1,by omega, ?_, ?_⟩
   · have h0:(⟨0,by omega⟩:Fin (F.r+1))=0:=rfl
     simp only[zero_add,Nat.cast_one,one_mul,Nat.cast_zero,zero_mul,sub_zero]
     linarith
   · simp only[zero_add,Nat.cast_one,one_mul,Nat.cast_zero,zero_mul,sub_zero]
     rw[F.vertex_snd_zero]
     linarith
 · push Not at hbig

   have hex_j:∃j:Fin F.r,(F.vertex j.succ).1≤ m.1∧m.1<(F.vertex j.castSucc).1:=by
    have hind:∀s:ℕ,(hs:s≤F.r) →
      m.1<(F.vertex ⟨F.r-s,by omega⟩).1 →
      ∃j:Fin F.r,(F.vertex j.succ).1≤ m.1∧m.1<(F.vertex j.castSucc).1:=by
     intro s
     induction s with
     | zero=>
      intro _ hlt
      have h0:(F.vertex ⟨F.r-0,by omega⟩).1=0:=by simpa using F.vertex_fst_last
      omega
     | succ s ih=>
      intro hs hlt
      by_cases hnext:(F.vertex ⟨F.r-s,by omega⟩).1≤ m.1
      · refine⟨⟨F.r-(s+1),by omega⟩, ?_, ?_⟩
        · have hidx:(⟨F.r-(s+1),by omega⟩:Fin F.r).succ=⟨F.r-s,by omega⟩:=
           Fin.ext (by simp only[Fin.val_succ];omega)
          rw[hidx];exact hnext
        · exact hlt
      · push Not at hnext
        exact ih (by omega) hnext
    have h0:(⟨F.r-F.r,by omega⟩:Fin (F.r+1))=⟨0,by omega⟩:=
     Fin.ext (by dsimp only;omega)
    exact hind F.r (le_refl F.r) (by rw[h0];exact hbig)
   obtain⟨j,hj_lo,hj_hi⟩:=hex_j
   let l₁:ℕ:=Int.toNat (m.1-(F.vertex j.succ).1)
   let l₂:ℕ:=Int.toNat ((F.vertex j.castSucc).1-m.1)
   have hl₁:(l₁:ℤ)=m.1-(F.vertex j.succ).1:=Int.toNat_of_nonneg (by linarith)
   have hl₂:(l₂:ℤ)=(F.vertex j.castSucc).1-m.1:=Int.toNat_of_nonneg (by linarith)
   have hl₂_pos:0<l₂:=by omega
   refine⟨j.castSucc,j.succ,l₁,l₂,hl₂_pos, ?_, ?_⟩
   · have hsum_z:((l₁+l₂:ℕ):ℤ)=(F.vertex j.castSucc).1-(F.vertex j.succ).1:=by
      rw[Nat.cast_add,hl₁,hl₂];ring
     rw[hsum_z,hl₁,hl₂]
     linarith
   ·
    have hsum_z:((l₁+l₂:ℕ):ℤ)=(F.vertex j.castSucc).1-(F.vertex j.succ).1:=by
     rw[Nat.cast_add,hl₁,hl₂];ring
    have hfst0:((l₁+l₂:ℕ):ℤ)*m.1-(l₁:ℤ)*(F.vertex j.castSucc).1 -
      (l₂:ℤ)*(F.vertex j.succ).1=0:=by
     rw[hsum_z,hl₁,hl₂];ring
    have hdot_m:(n:ℤ)*F.weight ⟨j.1+1,by omega⟩ ≤
      dot2 m (F.rayZ ⟨j.1+1,by omega⟩):=by
     rw[←F.mul_pair hm]
     exact mul_le_mul_of_nonneg_left (hI _) (by omega)
    have hdot_j:dot2 (F.vertex j.castSucc) (F.rayZ ⟨j.1+1,by omega⟩) =
      (n:ℤ)*F.weight ⟨j.1+1,by omega⟩:=by
     rw[←F.mul_pair (F.vertex_mem j.castSucc)]
     exact congr_arg ((n:ℤ) * ·) (F.pair_vertex_right hn j.castSucc)
    have hdot_j1:dot2 (F.vertex j.succ) (F.rayZ ⟨j.1+1,by omega⟩) =
      (n:ℤ)*F.weight ⟨j.1+1,by omega⟩:=by
     rw[←F.mul_pair (F.vertex_mem j.succ)]
     exact congr_arg ((n:ℤ) * ·) (F.pair_vertex_left hn j.succ)
    have hcomb:(((l₁+l₂:ℕ):ℤ)*m.2-(l₁:ℤ)*(F.vertex j.castSucc).2 -
      (l₂:ℤ)*(F.vertex j.succ).2)*((F.ray ⟨j.1+1,by omega⟩).2:ℤ) =
      ((l₁+l₂:ℕ):ℤ)*dot2 m (F.rayZ ⟨j.1+1,by omega⟩) -
      (l₁:ℤ)*dot2 (F.vertex j.castSucc) (F.rayZ ⟨j.1+1,by omega⟩) -
      (l₂:ℤ)*dot2 (F.vertex j.succ) (F.rayZ ⟨j.1+1,by omega⟩):=by
     dsimp only[dot2,rayZ]
     linear_combination -((F.ray ⟨j.1+1,by omega⟩).1:ℤ)*hfst0
    have hcomb_nn:0≤(((l₁+l₂:ℕ):ℤ)*m.2-(l₁:ℤ)*(F.vertex j.castSucc).2 -
      (l₂:ℤ)*(F.vertex j.succ).2)*((F.ray ⟨j.1+1,by omega⟩).2:ℤ):=by
     rw[hcomb,hdot_j,hdot_j1]
     have h1:((l₁+l₂:ℕ):ℤ)*((n:ℤ)*F.weight ⟨j.1+1,by omega⟩) ≤
       ((l₁+l₂:ℕ):ℤ)*dot2 m (F.rayZ ⟨j.1+1,by omega⟩):=
      mul_le_mul_of_nonneg_left hdot_m (by positivity)
     rw[Nat.cast_add] at h1 ⊢
     linarith
    have hy_pos:(0:ℤ)<((F.ray ⟨j.1+1,by omega⟩).2:ℤ):=by
     have:=F.ray_y_pos_of_lt (k:=⟨j.1+1,by omega⟩) (by dsimp only;omega)
     omega
    exact nonneg_of_mul_nonneg_left hcomb_nn hy_pos
end HJFan
section FormalCyclicQuotient
def IsCyclicInvariant(C:Type*)[Field C](n q:ℕ)
  (f:PowerSeries (PowerSeries C)):Prop:=
 ∀a b:ℕ,PowerSeries.coeff a (PowerSeries.coeff b f)≠0→n∣a+q*b
def CyclicQuotientRing(C:Type*)[Field C](n q:ℕ):
  Subalgebra C (PowerSeries (PowerSeries C)) where
 carrier:={ f | IsCyclicInvariant C n q f }
 zero_mem':=fun a b h=>absurd (by simp) h
 one_mem':=fun a b h=>by
  by_cases hb:b=0
  · subst hb
    by_cases ha:a=0
    · subst ha;simp
    · exfalso;apply h;simp[PowerSeries.coeff_one,ha]
  · exfalso;apply h;simp[PowerSeries.coeff_one,hb]
 add_mem':=fun {f g} hf hg a b hab=>by
  rw[map_add,map_add] at hab
  by_cases h1:PowerSeries.coeff a (PowerSeries.coeff b f)=0
  · rw[h1,zero_add] at hab;exact hg a b hab
  · exact hf a b h1
 mul_mem':=fun {f g} hf hg a b hab=>by
  rw[PowerSeries.coeff_mul,map_sum] at hab
  have hex:∃p∈Finset.antidiagonal b,
    PowerSeries.coeff a (PowerSeries.coeff p.1 f*PowerSeries.coeff p.2 g)≠0:=by
   by_contra hall
   push Not at hall
   exact hab (Finset.sum_eq_zero hall)
  obtain⟨⟨b₁,b₂⟩,hb_mem,hb_ne⟩:=hex
  rw[Finset.mem_antidiagonal] at hb_mem
  rw[PowerSeries.coeff_mul] at hb_ne
  have hex2:∃p∈Finset.antidiagonal a,
    PowerSeries.coeff p.1 (PowerSeries.coeff b₁ f) *
     PowerSeries.coeff p.2 (PowerSeries.coeff b₂ g)≠0:=by
   by_contra hall
   push Not at hall
   exact hb_ne (Finset.sum_eq_zero hall)
  obtain⟨⟨a₁,a₂⟩,ha_mem,ha_ne⟩:=hex2
  rw[Finset.mem_antidiagonal] at ha_mem
  have h1:=hf a₁ b₁ (left_ne_zero_of_mul ha_ne)
  have h2:=hg a₂ b₂ (right_ne_zero_of_mul ha_ne)
  have hsum:a+q*b=(a₁+q*b₁)+(a₂+q*b₂):=by
   rw[←ha_mem, ←hb_mem];ring
  rw[hsum]
  exact dvd_add h1 h2
 algebraMap_mem':=fun c a b h=>by
  have hmap:algebraMap C (PowerSeries (PowerSeries C)) c =
    PowerSeries.C (PowerSeries.C c):=by
   simp[PowerSeries.algebraMap_apply,PowerSeries.C_eq_algebraMap]
  rw[hmap] at h
  by_cases hb:b=0
  · subst hb
    by_cases ha:a=0
    · subst ha;simp
    · exfalso;apply h;simp[PowerSeries.coeff_C,ha]
  · exfalso;apply h;simp[PowerSeries.coeff_C,hb]
noncomputable def mono2(C:Type*)[Field C](a b:ℕ):PowerSeries (PowerSeries C):=
 (PowerSeries.C (PowerSeries.X:PowerSeries C))^a*(PowerSeries.X:PowerSeries (PowerSeries C))^b
lemma coeff_mono2_eq(C:Type*)[Field C](a b i j:ℕ):
  PowerSeries.coeff i (PowerSeries.coeff j (mono2 C a b)) =
   if i=a∧j=b then (1:C) else 0:=by
 simp only[mono2, ←map_pow,PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow]
 by_cases hj:j=b
 · subst hj
   simp only[↓reduceIte,mul_one,PowerSeries.coeff_X_pow,and_true]
 · simp[hj]
lemma mono2_mem_cyclicQuotientRing{C:Type*} [Field C]{n q a b:ℕ}
  (hdvd:n∣a+q*b):
  mono2 C a b∈CyclicQuotientRing C n q:=by
 intro i j hij
 rw[coeff_mono2_eq] at hij
 split_ifs at hij with h
 · rcases h with ⟨rfl,rfl⟩;exact hdvd
 · exact absurd rfl hij
lemma mono2_ne_zero(C:Type*)[Field C](a b:ℕ):mono2 C a b≠0:=by
 intro h0
 have h:=congr_arg (fun f=>PowerSeries.coeff a (PowerSeries.coeff b f)) h0
 rw[coeff_mono2_eq] at h
 simp at h
noncomputable def weightedOrd{C:Type*} [Field C](w:ℕ×ℕ)
  (f:PowerSeries (PowerSeries C)):ℕ:=
  open Classical in
 if h:∃p:ℕ×ℕ,PowerSeries.coeff p.1 (PowerSeries.coeff p.2 f)≠0 then
  Nat.find (⟨(h.choose.1*w.1+h.choose.2*w.2),
   ⟨h.choose.1,h.choose.2,rfl,h.choose_spec⟩⟩:
    ∃d:ℕ, ∃a b:ℕ,a*w.1+b*w.2=d ∧
     PowerSeries.coeff a (PowerSeries.coeff b f)≠0)
 else 0
lemma exists_coeff_ne_zero_of_ne_zero{C:Type*} [Field C]
  {f:PowerSeries (PowerSeries C)}(hf:f≠0):
  ∃p:ℕ×ℕ,PowerSeries.coeff p.1 (PowerSeries.coeff p.2 f)≠0:=by
 by_contra hall
 push Not at hall
 apply hf
 ext b a
 exact hall (a,b)
lemma weightedOrd_le_of_coeff_ne_zero{C:Type*} [Field C](w:ℕ×ℕ)
  {f:PowerSeries (PowerSeries C)}{a b:ℕ}
  (h:PowerSeries.coeff a (PowerSeries.coeff b f)≠0):
  weightedOrd w f≤a*w.1+b*w.2:=by
 classical
 have hex:∃p:ℕ×ℕ,PowerSeries.coeff p.1 (PowerSeries.coeff p.2 f)≠0:=⟨(a,b),h⟩
 simp only[weightedOrd,dite_eq_left hex]
 exact Nat.find_min' _ ⟨a,b,rfl,h⟩
lemma exists_coeff_weightedOrd{C:Type*} [Field C](w:ℕ×ℕ)
  {f:PowerSeries (PowerSeries C)}(hf:f≠0):
  ∃a b:ℕ,a*w.1+b*w.2=weightedOrd w f ∧
   PowerSeries.coeff a (PowerSeries.coeff b f)≠0:=by
 classical
 have hex:=exists_coeff_ne_zero_of_ne_zero hf
 simp only[weightedOrd,dite_eq_left hex]
 exact Nat.find_spec (p:=fun d=> ∃a b:ℕ,a*w.1+b*w.2=d ∧
  PowerSeries.coeff a (PowerSeries.coeff b f)≠0) _
lemma weightedOrd_mono2{C:Type*} [Field C](w:ℕ×ℕ)(a b:ℕ):
  weightedOrd w (mono2 C a b)=a*w.1+b*w.2:=by
 apply le_antisymm
 · apply weightedOrd_le_of_coeff_ne_zero
   rw[coeff_mono2_eq];simp
 · obtain⟨i,j,hij,hne⟩:=exists_coeff_weightedOrd w (mono2_ne_zero C a b)
   rw[coeff_mono2_eq] at hne
   split_ifs at hne with h
   · rcases h with ⟨rfl,rfl⟩;omega
   · exact absurd rfl hne
theorem weightedOrd_mul{C:Type*} [Field C]{w:ℕ×ℕ}(_hw1:1≤w.1)(hw2:1≤w.2)
  {f g:PowerSeries (PowerSeries C)}(hf:f≠0)(hg:g≠0):
  weightedOrd w (f*g)=weightedOrd w f+weightedOrd w g:=by
 classical
 let df:=weightedOrd w f
 let dg:=weightedOrd w g
 have hge:df+dg≤weightedOrd w (f*g):=by
  obtain⟨a,b,hab,hne⟩:=exists_coeff_weightedOrd w (mul_ne_zero hf hg)
  rw[PowerSeries.coeff_mul,map_sum] at hne
  have hex1:∃p∈Finset.antidiagonal b,
    PowerSeries.coeff a (PowerSeries.coeff p.1 f*PowerSeries.coeff p.2 g)≠0:=by
   by_contra hall;push Not at hall;exact hne (Finset.sum_eq_zero hall)
  obtain⟨⟨b₁,b₂⟩,hb_mem,hb_ne⟩:=hex1
  rw[Finset.mem_antidiagonal] at hb_mem
  rw[PowerSeries.coeff_mul] at hb_ne
  have hex2:∃p∈Finset.antidiagonal a,
    PowerSeries.coeff p.1 (PowerSeries.coeff b₁ f) *
     PowerSeries.coeff p.2 (PowerSeries.coeff b₂ g)≠0:=by
   by_contra hall;push Not at hall;exact hb_ne (Finset.sum_eq_zero hall)
  obtain⟨⟨a₁,a₂⟩,ha_mem,ha_ne⟩:=hex2
  rw[Finset.mem_antidiagonal] at ha_mem
  have h1:df≤a₁*w.1+b₁*w.2:=weightedOrd_le_of_coeff_ne_zero w (left_ne_zero_of_mul ha_ne)
  have h2:dg≤a₂*w.1+b₂*w.2:=weightedOrd_le_of_coeff_ne_zero w (right_ne_zero_of_mul ha_ne)
  have hsum:a*w.1+b*w.2=(a₁*w.1+b₁*w.2)+(a₂*w.1+b₂*w.2):=by
   rw[←ha_mem, ←hb_mem];ring
  omega
 have hle:weightedOrd w (f*g)≤df+dg:=by

  have hex_f:∃a₁:ℕ, ∃b₁:ℕ,a₁*w.1+b₁*w.2=df ∧
    PowerSeries.coeff a₁ (PowerSeries.coeff b₁ f)≠0:=by
   obtain⟨a,b,hab,hne⟩:=exists_coeff_weightedOrd w hf
   exact⟨a,b,hab,hne⟩
  have hex_g:∃a₂:ℕ, ∃b₂:ℕ,a₂*w.1+b₂*w.2=dg ∧
    PowerSeries.coeff a₂ (PowerSeries.coeff b₂ g)≠0:=by
   obtain⟨a,b,hab,hne⟩:=exists_coeff_weightedOrd w hg
   exact⟨a,b,hab,hne⟩
  let a₁:=Nat.find hex_f
  obtain⟨b₁,hab₁,hf₁⟩:=Nat.find_spec hex_f
  change a₁*w.1+b₁*w.2=df at hab₁
  change PowerSeries.coeff a₁ (PowerSeries.coeff b₁ f)≠0 at hf₁
  let a₂:=Nat.find hex_g
  obtain⟨b₂,hab₂,hg₂⟩:=Nat.find_spec hex_g
  change a₂*w.1+b₂*w.2=dg at hab₂
  change PowerSeries.coeff a₂ (PowerSeries.coeff b₂ g)≠0 at hg₂
  have ha₁_min:∀a' b':ℕ,a'*w.1+b'*w.2=df →
    PowerSeries.coeff a' (PowerSeries.coeff b' f)≠0→a₁≤a':=fun a' b' h1 h2=>
   Nat.find_min' hex_f ⟨b',h1,h2⟩
  have ha₂_min:∀a' b':ℕ,a'*w.1+b'*w.2=dg →
    PowerSeries.coeff a' (PowerSeries.coeff b' g)≠0→a₂≤a':=fun a' b' h1 h2=>
   Nat.find_min' hex_g ⟨b',h1,h2⟩
  have hcoeff_ne:PowerSeries.coeff (a₁+a₂) (PowerSeries.coeff (b₁+b₂) (f*g))≠0:=by
   rw[PowerSeries.coeff_mul,map_sum]
   rw[Finset.sum_eq_single (b₁,b₂)]
   · rw[PowerSeries.coeff_mul,Finset.sum_eq_single (a₁,a₂)]
     · exact mul_ne_zero hf₁ hg₂
     · rintro ⟨i₁,i₂⟩ hi_mem hi_ne
       rw[Finset.mem_antidiagonal] at hi_mem
       by_contra hterm
       have hfi:=left_ne_zero_of_mul hterm
       have hgi:=right_ne_zero_of_mul hterm
       have h1:df≤ i₁*w.1+b₁*w.2:=weightedOrd_le_of_coeff_ne_zero w hfi
       have h2:dg≤ i₂*w.1+b₂*w.2:=weightedOrd_le_of_coeff_ne_zero w hgi
       have hsum:(i₁*w.1+b₁*w.2)+(i₂*w.1+b₂*w.2)=df+dg:=by
        have hmul:(i₁+i₂)*w.1=(a₁+a₂)*w.1:=congr_arg (· * w.1) hi_mem
        linarith
       have heq1:i₁*w.1+b₁*w.2=df:=by omega
       have heq2:i₂*w.1+b₂*w.2=dg:=by omega
       have hle1:=ha₁_min i₁ b₁ heq1 hfi
       have hle2:=ha₂_min i₂ b₂ heq2 hgi
       exact hi_ne (Prod.ext (by omega) (by omega))
     · intro hnot;exact absurd (Finset.mem_antidiagonal.mpr (rfl:a₁+a₂=a₁+a₂)) hnot
   · rintro ⟨j₁,j₂⟩ hj_mem hj_ne
     rw[Finset.mem_antidiagonal] at hj_mem
     rw[PowerSeries.coeff_mul]
     apply Finset.sum_eq_zero
     rintro ⟨i₁,i₂⟩ hi_mem
     rw[Finset.mem_antidiagonal] at hi_mem
     by_contra hterm
     have hfi:=left_ne_zero_of_mul hterm
     have hgi:=right_ne_zero_of_mul hterm
     have h1:df≤ i₁*w.1+j₁*w.2:=weightedOrd_le_of_coeff_ne_zero w hfi
     have h2:dg≤ i₂*w.1+j₂*w.2:=weightedOrd_le_of_coeff_ne_zero w hgi
     have hsum:(i₁*w.1+j₁*w.2)+(i₂*w.1+j₂*w.2)=df+dg:=by
      have h1':(i₁+i₂)*w.1=(a₁+a₂)*w.1:=congr_arg (· * w.1) hi_mem
      have h2':(j₁+j₂)*w.2=(b₁+b₂)*w.2:=congr_arg (· * w.2) hj_mem
      linarith
     have heq1:i₁*w.1+j₁*w.2=df:=by omega
     have heq2:i₂*w.1+j₂*w.2=dg:=by omega
     have hle1:=ha₁_min i₁ j₁ heq1 hfi
     have hle2:=ha₂_min i₂ j₂ heq2 hgi
     have hi1_eq:i₁=a₁:=by omega
     have hj1_eq:j₁=b₁:=by
      have:j₁*w.2=b₁*w.2:=by rw[hi1_eq] at heq1;omega
      exact Nat.eq_of_mul_eq_mul_right (by omega) this
     exact hj_ne (Prod.ext hj1_eq (by omega))
   · intro hnot;exact absurd (Finset.mem_antidiagonal.mpr (rfl:b₁+b₂=b₁+b₂)) hnot
  have hle':=weightedOrd_le_of_coeff_ne_zero w hcoeff_ne
  have hsum:(a₁+a₂)*w.1+(b₁+b₂)*w.2=df+dg:=by linarith
  omega
 exact le_antisymm hle hge
noncomputable def zmono2(C:Type*)[Field C](m:ℤ×ℤ):
  FractionRing (PowerSeries (PowerSeries C)):=
 (algebraMap (PowerSeries (PowerSeries C)) _ (PowerSeries.C (PowerSeries.X:PowerSeries C)))^m.1 *
  (algebraMap (PowerSeries (PowerSeries C)) _ (PowerSeries.X:PowerSeries (PowerSeries C)))^m.2
lemma zmono2_add(C:Type*)[Field C](m₁ m₂:ℤ×ℤ):
  zmono2 C (m₁.1+m₂.1,m₁.2+m₂.2)=zmono2 C m₁*zmono2 C m₂:=by
 have hu:algebraMap (PowerSeries (PowerSeries C)) (FractionRing (PowerSeries (PowerSeries C)))
   (PowerSeries.C (PowerSeries.X:PowerSeries C))≠0:=by
  refine(map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr ?_
  intro h0
  have:=congr_arg (PowerSeries.constantCoeff (R:=PowerSeries C)) h0
  simp at this
 have hv:algebraMap (PowerSeries (PowerSeries C)) (FractionRing (PowerSeries (PowerSeries C)))
   (PowerSeries.X:PowerSeries (PowerSeries C))≠0:=by
  refine(map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr PowerSeries.X_ne_zero
 simp only[zmono2,zpow_add₀ hu,zpow_add₀ hv]
 ring
lemma zmono2_neg(C:Type*)[Field C](m:ℤ×ℤ):
  zmono2 C (-m.1, -m.2)=(zmono2 C m)⁻¹:=by
 simp only[zmono2,zpow_neg,mul_inv]
lemma zmono2_natCast(C:Type*)[Field C](a b:ℕ):
  zmono2 C (a,b)=algebraMap (PowerSeries (PowerSeries C)) _ (mono2 C a b):=by
 simp[zmono2,mono2,map_mul,map_pow]
lemma zmono2_smul(C:Type*)[Field C](k:ℤ)(m:ℤ×ℤ):
  zmono2 C (k*m.1,k*m.2)=(zmono2 C m)^k:=by
 simp only[zmono2,mul_zpow, ←zpow_mul,mul_comm k]
noncomputable def hjChart(C:Type*)[Field C]{n q:ℕ}(F:HJFan n q)(j:Fin (F.r+1)):
  Subalgebra C (FractionRing (PowerSeries (PowerSeries C))):=
 Algebra.adjoin C
  ((algebraMap (PowerSeries (PowerSeries C)) _ '' (CyclicQuotientRing C n q:Set _)) ∪
   {zmono2 C (F.dualX j),zmono2 C (F.dualY j)})
def hjBlowupExps{n q:ℕ}(F:HJFan n q):Fin (F.r+1)×Fin 3→ℤ×ℤ
 | (j,⟨0,_⟩)=>F.vertex j
 | (j,⟨1,_⟩)=>((F.vertex j).1+(F.dualX j).1,(F.vertex j).2+(F.dualX j).2)
 | (j,⟨2,_⟩)=>((F.vertex j).1+(F.dualY j).1,(F.vertex j).2+(F.dualY j).2)
lemma hjBlowupExps_mem{n q:ℕ}(F:HJFan n q)(idx:Fin (F.r+1)×Fin 3):
  HJFan.InDualLattice n q (hjBlowupExps F idx):=by
 rcases idx with ⟨j,⟨k,hk⟩⟩
 match k,hk with
 | 0,_=>exact F.vertex_mem j
 | 1,_=>
  obtain⟨t1,h1⟩:=F.vertex_mem j;obtain⟨t2,h2⟩:=F.dualX_mem j
  exact⟨t1+t2,by dsimp[hjBlowupExps];linear_combination h1+h2⟩
 | 2,_=>
  obtain⟨t1,h1⟩:=F.vertex_mem j;obtain⟨t2,h2⟩:=F.dualY_mem j
  exact⟨t1+t2,by dsimp[hjBlowupExps];linear_combination h1+h2⟩
lemma hjBlowupExps_pair_ge{n q:ℕ}(F:HJFan n q)(hn:0<n)
  (idx:Fin (F.r+1)×Fin 3)(k:Fin (F.r+2)):
  F.weight k≤F.pair (hjBlowupExps F idx) k:=by
 rcases idx with ⟨j,⟨t,ht⟩⟩
 match t,ht with
 | 0,_=>exact F.pair_vertex_ge hn j k
 | 1,_=>exact F.pair_vertex_add_dualX_ge hn j k
 | 2,_=>exact F.pair_vertex_add_dualY_ge hn j k
lemma hjBlowupExps_nonneg{n q:ℕ}(F:HJFan n q)(hn:0<n)
  (idx:Fin (F.r+1)×Fin 3):
  0≤(hjBlowupExps F idx).1∧0≤(hjBlowupExps F idx).2:=by
 have hm:=hjBlowupExps_mem F idx
 constructor
 · rw[←F.pair_last_eq_fst hn hm]
   exact le_trans (F.weight_nonneg _) (hjBlowupExps_pair_ge F hn idx _)
 · rw[←F.pair_zero_eq_snd hn hm]
   exact le_trans (F.weight_nonneg _) (hjBlowupExps_pair_ge F hn idx _)
theorem blowupChart_vertex_eq_hjChart(C:Type*)[Field C]{n q:ℕ}(F:HJFan n q)(hn:0<n)
  (j:Fin (F.r+1)):
  Algebra.adjoin C
   ((algebraMap (PowerSeries (PowerSeries C)) _ '' (CyclicQuotientRing C n q:Set _)) ∪
    Set.range (fun idx:Fin (F.r+1)×Fin 3=>
     zmono2 C (hjBlowupExps F idx)*(zmono2 C (F.vertex j))⁻¹)) =
   hjChart C F j:=by
 apply le_antisymm
 · rw[Algebra.adjoin_le_iff]
   rintro x (hx | ⟨idx,rfl⟩)
   · exact Algebra.subset_adjoin (Or.inl hx)
   ·
    let m:=hjBlowupExps F idx
    let diff:ℤ×ℤ:=(m.1-(F.vertex j).1,m.2-(F.vertex j).2)
    have hdiff_mem:HJFan.InDualLattice n q diff:=by
     obtain⟨t1,h1⟩:=hjBlowupExps_mem F idx
     obtain⟨t2,h2⟩:=F.vertex_mem j
     exact⟨t1-t2,by dsimp[diff];linear_combination h1-h2⟩
    have hpair1:0≤F.pair diff j.castSucc:=by
     have hsum:(diff.1+(F.vertex j).1,diff.2+(F.vertex j).2)=m:=by
      ext<;>dsimp[diff]<;>ring
     have hadd:=F.pair_add hn hdiff_mem (F.vertex_mem j) j.castSucc
     rw[hsum,F.pair_vertex_left hn] at hadd
     have hge:=hjBlowupExps_pair_ge F hn idx j.castSucc
     linarith
    have hpair2:0≤F.pair diff j.succ:=by
     have hsum:(diff.1+(F.vertex j).1,diff.2+(F.vertex j).2)=m:=by
      ext<;>dsimp[diff]<;>ring
     have hadd:=F.pair_add hn hdiff_mem (F.vertex_mem j) j.succ
     rw[hsum,F.pair_vertex_right hn] at hadd
     have hge:=hjBlowupExps_pair_ge F hn idx j.succ
     linarith
    have hexp:=F.expand_in_chart hn hdiff_mem j
    let α:ℕ:=Int.toNat (F.pair diff j.castSucc)
    let β:ℕ:=Int.toNat (F.pair diff j.succ)
    have hα:(α:ℤ)=F.pair diff j.castSucc:=Int.toNat_of_nonneg hpair1
    have hβ:(β:ℤ)=F.pair diff j.succ:=Int.toNat_of_nonneg hpair2
    have hz_eq:zmono2 C m*(zmono2 C (F.vertex j))⁻¹ =
      (zmono2 C (F.dualX j))^α*(zmono2 C (F.dualY j))^β:=by
     rw[←zmono2_neg, ←zmono2_add]
     have heq1:(m.1 + -(F.vertex j).1,m.2 + -(F.vertex j).2)=diff:=by
      ext<;>dsimp[diff]<;>ring
     rw[heq1,hexp, ←hα, ←hβ]
     have hadd:=zmono2_add C ((α:ℤ)*(F.dualX j).1,(α:ℤ)*(F.dualX j).2)
      ((β:ℤ)*(F.dualY j).1,(β:ℤ)*(F.dualY j).2)
     dsimp only at hadd
     rw[hadd,zmono2_smul,zmono2_smul,zpow_natCast,zpow_natCast]
    dsimp only
    rw[hz_eq]
    exact mul_mem
     (pow_mem (Algebra.subset_adjoin (Or.inr (Set.mem_insert _ _))) α)
     (pow_mem (Algebra.subset_adjoin (Or.inr (Set.mem_insert_of_mem _ (Set.mem_singleton _)))) β)
 · rw[hjChart,Algebra.adjoin_le_iff]
   rintro x (hx | hx | hx)
   · exact Algebra.subset_adjoin (Or.inl hx)
   · rw[hx]
     have h1:zmono2 C (F.dualX j) =
       zmono2 C (hjBlowupExps F (j,⟨1,by omega⟩))*(zmono2 C (F.vertex j))⁻¹:=by
      rw[←zmono2_neg, ←zmono2_add]
      congr 1;ext<;>dsimp[hjBlowupExps]<;>ring
     rw[h1]
     exact Algebra.subset_adjoin (Or.inr ⟨(j,⟨1,by omega⟩),rfl⟩)
   · rw[Set.mem_singleton_iff.mp hx]
     have h1:zmono2 C (F.dualY j) =
       zmono2 C (hjBlowupExps F (j,⟨2,by omega⟩))*(zmono2 C (F.vertex j))⁻¹:=by
      rw[←zmono2_neg, ←zmono2_add]
      congr 1;ext<;>dsimp[hjBlowupExps]<;>ring
     rw[h1]
     exact Algebra.subset_adjoin (Or.inr ⟨(j,⟨2,by omega⟩),rfl⟩)
theorem blowupChart_eq_adjoin_inv_hjChart(C:Type*)[Field C]{n q:ℕ}(F:HJFan n q)(hn:0<n)
  (idx:Fin (F.r+1)×Fin 3):
  ∃j:Fin (F.r+1),
   let U_h:=Algebra.adjoin C
    ((algebraMap (PowerSeries (PowerSeries C)) _ '' (CyclicQuotientRing C n q:Set _)) ∪
     Set.range (fun idx':Fin (F.r+1)×Fin 3=>
      zmono2 C (hjBlowupExps F idx')*(zmono2 C (hjBlowupExps F idx))⁻¹))
   U_h=Algebra.adjoin C
    ((hjChart C F j:Set _) ∪
     {(zmono2 C (hjBlowupExps F idx)*(zmono2 C (F.vertex j))⁻¹)⁻¹}):=by
 obtain⟨j₁,j₂,l₁,l₂,hl₂_pos,hfst,hsnd⟩:=
  F.exists_vertex_convex_dominance hn (hjBlowupExps_mem F idx) (hjBlowupExps_pair_ge F hn idx)
 refine⟨j₂, ?_⟩
 let h:=hjBlowupExps F idx
 let U_h:=Algebra.adjoin C
  ((algebraMap (PowerSeries (PowerSeries C)) _ '' (CyclicQuotientRing C n q:Set _)) ∪
   Set.range (fun idx':Fin (F.r+1)×Fin 3=>
    zmono2 C (hjBlowupExps F idx')*(zmono2 C h)⁻¹))
 let U_v:=hjChart C F j₂
 let r₁:ℕ:=Int.toNat (((l₁+l₂:ℕ):ℤ)*h.1-(l₁:ℤ)*(F.vertex j₁).1-(l₂:ℤ)*(F.vertex j₂).1)
 let r₂:ℕ:=Int.toNat (((l₁+l₂:ℕ):ℤ)*h.2-(l₁:ℤ)*(F.vertex j₁).2-(l₂:ℤ)*(F.vertex j₂).2)
 have hr₁:(r₁:ℤ)=((l₁+l₂:ℕ):ℤ)*h.1-(l₁:ℤ)*(F.vertex j₁).1-(l₂:ℤ)*(F.vertex j₂).1:=
  Int.toNat_of_nonneg hfst
 have hr₂:(r₂:ℤ)=((l₁+l₂:ℕ):ℤ)*h.2-(l₁:ℤ)*(F.vertex j₁).2-(l₂:ℤ)*(F.vertex j₂).2:=
  Int.toNat_of_nonneg hsnd
 have hr_mem:mono2 C r₁ r₂∈CyclicQuotientRing C n q:=by
  apply mono2_mem_cyclicQuotientRing
  obtain⟨th,hth⟩:=hjBlowupExps_mem F idx
  obtain⟨t1,ht1⟩:=F.vertex_mem j₁
  obtain⟨t2,ht2⟩:=F.vertex_mem j₂
  have hzdvd:(n:ℤ)∣(r₁:ℤ)+(q:ℤ)*(r₂:ℤ):=by
   refine⟨((l₁+l₂:ℕ):ℤ)*th-(l₁:ℤ)*t1-(l₂:ℤ)*t2, ?_⟩
   rw[hr₁,hr₂]
   linear_combination ((l₁+l₂:ℕ):ℤ)*hth-(l₁:ℤ)*ht1-(l₂:ℤ)*ht2
  exact Int.ofNat_dvd.mp (by exact_mod_cast hzdvd)

 have hinv_mem_Uh:zmono2 C h*(zmono2 C (F.vertex j₂))⁻¹∈U_h:=by
  have h1:zmono2 C (F.vertex j₁)*(zmono2 C h)⁻¹∈U_h:=
   Algebra.subset_adjoin (Or.inr ⟨(j₁,⟨0,by omega⟩),rfl⟩)
  have h2:zmono2 C (F.vertex j₂)*(zmono2 C h)⁻¹∈U_h:=
   Algebra.subset_adjoin (Or.inr ⟨(j₂,⟨0,by omega⟩),rfl⟩)
  have h3:zmono2 C (r₁,r₂)∈U_h:=by
   rw[zmono2_natCast]
   exact Algebra.subset_adjoin (Or.inl ⟨mono2 C r₁ r₂,hr_mem,rfl⟩)
  have hid:zmono2 C h*(zmono2 C (F.vertex j₂))⁻¹ =
    (zmono2 C (F.vertex j₁)*(zmono2 C h)⁻¹)^l₁ *
    (zmono2 C (F.vertex j₂)*(zmono2 C h)⁻¹)^(l₂-1) *
    zmono2 C (r₁,r₂):=by
   have hexp_eq:(h.1 + -(F.vertex j₂).1,h.2 + -(F.vertex j₂).2) =
     (((l₁:ℤ)*(F.vertex j₁).1 + -((l₁:ℤ)*h.1)) +
      (((l₂-1:ℕ):ℤ)*(F.vertex j₂).1 + -(((l₂-1:ℕ):ℤ)*h.1))+(r₁:ℤ),
      ((l₁:ℤ)*(F.vertex j₁).2 + -((l₁:ℤ)*h.2)) +
      (((l₂-1:ℕ):ℤ)*(F.vertex j₂).2 + -(((l₂-1:ℕ):ℤ)*h.2))+(r₂:ℤ)):=by
    have hl₂':((l₂-1:ℕ):ℤ)=(l₂:ℤ)-1:=by omega
    ext<;>rw[hr₁,hr₂,hl₂',Nat.cast_add]<;>ring
   rw[←zmono2_neg, ←zmono2_add,hexp_eq]
   let p1:ℤ×ℤ:=((l₁:ℤ)*(F.vertex j₁).1 + -((l₁:ℤ)*h.1),
    (l₁:ℤ)*(F.vertex j₁).2 + -((l₁:ℤ)*h.2))
   let p2:ℤ×ℤ:=(((l₂-1:ℕ):ℤ)*(F.vertex j₂).1 + -(((l₂-1:ℕ):ℤ)*h.1),
    ((l₂-1:ℕ):ℤ)*(F.vertex j₂).2 + -(((l₂-1:ℕ):ℤ)*h.2))
   have ha1:=zmono2_add C (p1.1+p2.1,p1.2+p2.2) (r₁,r₂)
   have ha2:=zmono2_add C p1 p2
   have ha3:=zmono2_add C ((l₁:ℤ)*(F.vertex j₁).1,(l₁:ℤ)*(F.vertex j₁).2)
    (-((l₁:ℤ)*h.1), -((l₁:ℤ)*h.2))
   have ha4:=zmono2_add C (((l₂-1:ℕ):ℤ)*(F.vertex j₂).1,((l₂-1:ℕ):ℤ)*(F.vertex j₂).2)
    (-(((l₂-1:ℕ):ℤ)*h.1), -(((l₂-1:ℕ):ℤ)*h.2))
   dsimp only[p1,p2] at ha1 ha2 ha3 ha4
   rw[ha1,ha2,ha3,ha4]
   rw[zmono2_neg C ((l₁:ℤ)*h.1,(l₁:ℤ)*h.2),
    zmono2_neg C (((l₂-1:ℕ):ℤ)*h.1,((l₂-1:ℕ):ℤ)*h.2),
    zmono2_smul,zmono2_smul,zmono2_smul,zmono2_smul,
    zpow_natCast,zpow_natCast,zpow_natCast,zpow_natCast,
    mul_pow,mul_pow,inv_pow,inv_pow]
  rw[hid]
  exact mul_mem (mul_mem (pow_mem h1 l₁) (pow_mem h2 (l₂-1))) h3
 have hUj2_le:U_v≤U_h:=by
  dsimp only[U_v]
  rw[←blowupChart_vertex_eq_hjChart C F hn j₂,Algebra.adjoin_le_iff]
  rintro x (hx | ⟨idx',rfl⟩)
  · exact Algebra.subset_adjoin (Or.inl hx)
  · have hmul:zmono2 C (hjBlowupExps F idx')*(zmono2 C (F.vertex j₂))⁻¹ =
      (zmono2 C (hjBlowupExps F idx')*(zmono2 C h)⁻¹) *
       (zmono2 C h*(zmono2 C (F.vertex j₂))⁻¹):=by
     have hz0:zmono2 C h≠0:=by
      have hu:algebraMap (PowerSeries (PowerSeries C)) (FractionRing (PowerSeries (PowerSeries C)))
        (PowerSeries.C (PowerSeries.X:PowerSeries C))≠0:=by
       refine(map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr ?_
       intro h0;have:=congr_arg (PowerSeries.constantCoeff (R:=PowerSeries C)) h0;simp at this
      have hv:algebraMap (PowerSeries (PowerSeries C)) (FractionRing (PowerSeries (PowerSeries C)))
        (PowerSeries.X:PowerSeries (PowerSeries C))≠0:=
       (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr PowerSeries.X_ne_zero
      exact mul_ne_zero (zpow_ne_zero _ hu) (zpow_ne_zero _ hv)
     field_simp [hz0]
    dsimp only
    rw[hmul]
    exact mul_mem (Algebra.subset_adjoin (Or.inr ⟨idx',rfl⟩)) hinv_mem_Uh
 apply le_antisymm
 · rw[Algebra.adjoin_le_iff]
   rintro x (hx | ⟨idx',rfl⟩)
   · exact Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Or.inl hx)))
   · have hmul:zmono2 C (hjBlowupExps F idx')*(zmono2 C h)⁻¹ =
       (zmono2 C (hjBlowupExps F idx')*(zmono2 C (F.vertex j₂))⁻¹) *
        (zmono2 C h*(zmono2 C (F.vertex j₂))⁻¹)⁻¹:=by
      have hz0:zmono2 C (F.vertex j₂)≠0:=by
       have hu:algebraMap (PowerSeries (PowerSeries C)) (FractionRing (PowerSeries (PowerSeries C)))
         (PowerSeries.C (PowerSeries.X:PowerSeries C))≠0:=by
        refine(map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr ?_
        intro h0;have:=congr_arg (PowerSeries.constantCoeff (R:=PowerSeries C)) h0;simp at this
       have hv:algebraMap (PowerSeries (PowerSeries C)) (FractionRing (PowerSeries (PowerSeries C)))
         (PowerSeries.X:PowerSeries (PowerSeries C))≠0:=
        (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr PowerSeries.X_ne_zero
       exact mul_ne_zero (zpow_ne_zero _ hu) (zpow_ne_zero _ hv)
      field_simp [hz0]
     dsimp only
     rw[hmul]
     have h1:zmono2 C (hjBlowupExps F idx')*(zmono2 C (F.vertex j₂))⁻¹∈U_v:=by
      dsimp only[U_v]
      rw[←blowupChart_vertex_eq_hjChart C F hn j₂]
      exact Algebra.subset_adjoin (Or.inr ⟨idx',rfl⟩)
     exact mul_mem (Algebra.subset_adjoin (Or.inl h1)) (Algebra.subset_adjoin (Or.inr rfl))
 · rw[Algebra.adjoin_le_iff]
   rintro x (hx | hx)
   · exact hUj2_le hx
   · rw[Set.mem_singleton_iff.mp hx]
     have hinv_eq:(zmono2 C h*(zmono2 C (F.vertex j₂))⁻¹)⁻¹ =
       zmono2 C (F.vertex j₂)*(zmono2 C h)⁻¹:=by
      rw[mul_inv,inv_inv,mul_comm]
     rw[hinv_eq]
     exact Algebra.subset_adjoin (Or.inr ⟨(j₂,⟨0,by omega⟩),rfl⟩)
noncomputable def powN1(R:Type*)[CommRing R](n:ℕ)(hn:0<n):
  PowerSeries R →+* PowerSeries R where
 toFun f:=PowerSeries.mk fun k=>if n∣k then PowerSeries.coeff (k/n) f else 0
 map_zero':=by ext k;simp
 map_one':=by
  ext k
  simp only[PowerSeries.coeff_mk,PowerSeries.coeff_one]
  by_cases hk0:k=0
  · subst hk0;simp
  · simp only[hk0, ↓reduceIte]
    split_ifs with h1 h2
    · exfalso
      obtain⟨m,rfl⟩:=h1
      rw[Nat.mul_div_cancel_left _ hn] at h2
      subst h2;exact hk0 (mul_zero n)
    · rfl
    · rfl
 map_add' f g:=by
  ext k
  simp only[map_add,PowerSeries.coeff_mk]
  split_ifs<;>simp
 map_mul' f g:=by
  ext k
  simp only[PowerSeries.coeff_mk,PowerSeries.coeff_mul]
  by_cases hdiv:n∣k
  · obtain⟨m,rfl⟩:=hdiv
    simp only[dvd_mul_right, ↓reduceIte,Nat.mul_div_cancel_left _ hn]
    rw[←Finset.sum_filter_add_sum_filter_not (Finset.antidiagonal (n*m))
     (fun p:ℕ×ℕ=>n∣p.1∧n∣p.2)]
    have hzero: ∑p∈(Finset.antidiagonal (n*m)).filter
      (fun p:ℕ×ℕ=> ¬ (n∣p.1∧n∣p.2)),
      (if n∣p.1 then PowerSeries.coeff (p.1/n) f else 0) *
      (if n∣p.2 then PowerSeries.coeff (p.2/n) g else 0)=0:=by
     refine Finset.sum_eq_zero fun p hp=> ?_
     have hnot:=(Finset.mem_filter.mp hp).2
     by_cases h1:n∣p.1
     · have h2:¬ (n∣p.2):=fun h2=>hnot ⟨h1,h2⟩
       simp[h1,h2]
     · simp[h1]
    rw[hzero,add_zero]
    refine Finset.sum_nbij (fun p:ℕ×ℕ=>(n*p.1,n*p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      rw[Finset.mem_antidiagonal] at hp
      rw[Finset.mem_filter,Finset.mem_antidiagonal]
      exact⟨by rw[←mul_add,hp],dvd_mul_right n p.1,dvd_mul_right n p.2⟩
    · intro p₁ _ p₂ _ heq
      simp only[Prod.mk.injEq] at heq
      ext
      · exact Nat.eq_of_mul_eq_mul_left hn heq.1
      · exact Nat.eq_of_mul_eq_mul_left hn heq.2
    · intro p hp
      have hp':p∈(Finset.antidiagonal (n*m)).filter
        (fun p:ℕ×ℕ=>n∣p.1∧n∣p.2):=Finset.mem_coe.mp hp
      rw[Finset.mem_filter,Finset.mem_antidiagonal] at hp'
      obtain⟨hsum,⟨a,ha⟩,⟨b,hb⟩⟩:=hp'
      refine⟨(a,b), ?_,by ext<;>simp[ha,hb]⟩
      rw[Finset.mem_coe,Finset.mem_antidiagonal]
      apply Nat.eq_of_mul_eq_mul_left hn
      rw[mul_add, ←ha, ←hb,hsum]
    · intro p _
      simp[dvd_mul_right,Nat.mul_div_cancel_left _ hn]
  · simp only[hdiv, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun p hp=> ?_
    rw[Finset.mem_antidiagonal] at hp
    by_cases h1:n∣p.1
    · have h2:¬ (n∣p.2):=fun h2=>hdiv (hp ▸ dvd_add h1 h2)
      simp[h1,h2]
    · simp[h1]
lemma coeff_powN1(R:Type*)[CommRing R](n:ℕ)(hn:0<n)(f:PowerSeries R)(k:ℕ):
  PowerSeries.coeff k (powN1 R n hn f)=if n∣k then PowerSeries.coeff (k/n) f else 0:=by
 simp[powN1]
noncomputable def powN2(C:Type*)[Field C](n:ℕ)(hn:0<n):
  PowerSeries (PowerSeries C) →+* PowerSeries (PowerSeries C):=
 (powN1 (PowerSeries C) n hn).comp (PowerSeries.map (powN1 C n hn))
lemma coeff_powN2(C:Type*)[Field C](n:ℕ)(hn:0<n)
  (f:PowerSeries (PowerSeries C))(a b:ℕ):
  PowerSeries.coeff a (PowerSeries.coeff b (powN2 C n hn f)) =
   if n∣b then (if n∣a then PowerSeries.coeff (a/n) (PowerSeries.coeff (b/n) f) else 0)
   else 0:=by
 simp only[powN2,RingHom.comp_apply,coeff_powN1]
 split_ifs with hb ha
 · simp[PowerSeries.coeff_map,coeff_powN1,ha]
 · simp[PowerSeries.coeff_map,coeff_powN1,ha]
 · simp
lemma powN2_injective(C:Type*)[Field C](n:ℕ)(hn:0<n):
  Function.Injective (powN2 C n hn):=by
 intro f g hfg
 ext b a
 have h:=congr_arg (fun s=>PowerSeries.coeff (n*a) (PowerSeries.coeff (n*b) s)) hfg
 simp only[coeff_powN2,dvd_mul_right, ↓reduceIte,Nat.mul_div_cancel_left _ hn] at h
 exact h
lemma powN2_mem_cyclicQuotientRing(C:Type*)[Field C](n q:ℕ)(hn:0<n)
  (f:PowerSeries (PowerSeries C)):
  powN2 C n hn f∈CyclicQuotientRing C n q:=by
 intro a b hne
 rw[coeff_powN2] at hne
 by_cases hb:n∣b
 · simp only[hb, ↓reduceIte] at hne
   by_cases ha:n∣a
   · exact dvd_add ha (dvd_mul_of_dvd_right hb q)
   · simp only[ha, ↓reduceIte] at hne;exact absurd rfl hne
 · simp only[hb, ↓reduceIte] at hne;exact absurd rfl hne
lemma powN2_u(C:Type*)[Field C](n:ℕ)(hn:0<n):
  powN2 C n hn (PowerSeries.C (PowerSeries.X:PowerSeries C))=mono2 C n 0:=by
 ext b a
 rw[coeff_powN2,coeff_mono2_eq]
 by_cases hb:b=0
 · subst hb
   simp only[dvd_zero, ↓reduceIte,Nat.zero_div,PowerSeries.coeff_C,and_true]
   by_cases ha:a=n
   · subst ha;simp[Nat.div_self hn]
   · by_cases hda:n∣a
     · simp only[hda,ha, ↓reduceIte]
       rw[PowerSeries.coeff_X]
       have hne1:a/n≠1:=by
        intro h1
        obtain⟨k,rfl⟩:=hda
        rw[Nat.mul_div_cancel_left _ hn] at h1
        subst h1;exact ha (mul_one n)
       simp[hne1]
     · simp[hda,ha]
 · simp only[hb,and_false, ↓reduceIte]
   split_ifs with hdb hda
   · have hne0:b/n≠0:=by
      obtain⟨k,rfl⟩:=hdb
      rw[Nat.mul_div_cancel_left _ hn]
      intro hk;subst hk;exact hb (mul_zero n)
     simp[PowerSeries.coeff_C,hne0]
   · rfl
   · rfl
lemma powN2_v(C:Type*)[Field C](n:ℕ)(hn:0<n):
  powN2 C n hn (PowerSeries.X:PowerSeries (PowerSeries C))=mono2 C 0 n:=by
 ext b a
 rw[coeff_powN2,coeff_mono2_eq]
 by_cases hb:b=n
 · rw[hb]
   simp only[dvd_refl, ↓reduceIte,Nat.div_self hn,PowerSeries.coeff_X,and_true]
   by_cases ha:a=0
   · subst ha;simp
   · by_cases hda:n∣a
     · simp only[hda,ha, ↓reduceIte,PowerSeries.coeff_one]
       have hne0:a/n≠0:=by
        obtain⟨k,rfl⟩:=hda
        rw[Nat.mul_div_cancel_left _ hn]
        intro hk;subst hk;exact ha (mul_zero n)
       simp[hne0]
     · simp[hda,ha]
 · simp only[hb,and_false, ↓reduceIte]
   split_ifs with hdb hda
   · have hne1:b/n≠1:=by
      obtain⟨k,rfl⟩:=hdb
      rw[Nat.mul_div_cancel_left _ hn]
      intro hk;subst hk;exact hb (mul_one n)
     simp[PowerSeries.coeff_X,hne1]
   · rfl
   · rfl
noncomputable def slice2(C:Type*)[Field C](n:ℕ)
  (f:PowerSeries (PowerSeries C))(i j:ℕ):PowerSeries (PowerSeries C):=
 PowerSeries.mk fun b=>PowerSeries.mk fun a=>
  PowerSeries.coeff (i+n*a) (PowerSeries.coeff (j+n*b) f)
lemma coeff_slice2(C:Type*)[Field C](n:ℕ)(f:PowerSeries (PowerSeries C))
  (i j a b:ℕ):
  PowerSeries.coeff a (PowerSeries.coeff b (slice2 C n f i j)) =
   PowerSeries.coeff (i+n*a) (PowerSeries.coeff (j+n*b) f):=by
 simp[slice2]
lemma coeff_mono2_mul(C:Type*)[Field C](i j a b:ℕ)(g:PowerSeries (PowerSeries C)):
  PowerSeries.coeff a (PowerSeries.coeff b (mono2 C i j*g)) =
   if i≤a∧j≤b then PowerSeries.coeff (a-i) (PowerSeries.coeff (b-j) g) else 0:=by
 rw[mono2,mul_assoc, ←map_pow,PowerSeries.coeff_C_mul]
 rw[PowerSeries.coeff_X_pow_mul']
 by_cases hi:i≤a
 · simp only[hi, ↓reduceIte,PowerSeries.coeff_X_pow_mul']
   by_cases hj:j≤b
   · simp[hj]
   · simp[hj]
 · simp[hi]
lemma eq_sum_slice2(C:Type*)[Field C](n:ℕ)(hn:0<n)
  (f:PowerSeries (PowerSeries C)):
  f= ∑i∈Finset.range n, ∑j∈Finset.range n,
   mono2 C i j*powN2 C n hn (slice2 C n f i j):=by
 ext b a
 rw[map_sum,map_sum]
 simp only[map_sum,coeff_mono2_mul,coeff_powN2]
 have ha_lt:a%n<n:=Nat.mod_lt a hn
 have hb_lt:b%n<n:=Nat.mod_lt b hn
 rw[Finset.sum_eq_single (a%n)]
 · rw[Finset.sum_eq_single (b%n)]
   · have hle_a:a%n≤a:=Nat.mod_le a n
     have hle_b:b%n≤b:=Nat.mod_le b n
     have hd_a:n∣a-a%n:=by
      refine⟨a/n, ?_⟩
      have:=Nat.div_add_mod a n;omega
     have hd_b:n∣b-b%n:=by
      refine⟨b/n, ?_⟩
      have:=Nat.div_add_mod b n;omega
     have hqa:(a-a%n)/n=a/n:=by
      have:=Nat.div_add_mod a n
      have:a-a%n=n*(a/n):=by omega
      rw[this,Nat.mul_div_cancel_left _ hn]
     have hqb:(b-b%n)/n=b/n:=by
      have:=Nat.div_add_mod b n
      have:b-b%n=n*(b/n):=by omega
      rw[this,Nat.mul_div_cancel_left _ hn]
     simp only[hle_a,hle_b,and_self,hd_b,hd_a, ↓reduceIte,coeff_slice2,hqa,hqb]
     have h1:a%n+n*(a/n)=a:=by have:=Nat.div_add_mod a n;omega
     have h2:b%n+n*(b/n)=b:=by have:=Nat.div_add_mod b n;omega
     rw[h1,h2]
   · intro j hj hne
     have hj_lt:j<n:=Finset.mem_range.mp hj
     split_ifs with hle hd_b hd_a
     · exfalso
       obtain⟨k,hk⟩:=hd_b
       have hbmod:b%n=j:=by
        have hb_eq:b=j+n*k:=by omega
        rw[hb_eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj_lt]
       exact hne hbmod.symm
     · rfl
     · rfl
     · rfl
   · intro hmem;exact absurd (Finset.mem_range.mpr hb_lt) hmem
 · intro i hi hne
   have hi_lt:i<n:=Finset.mem_range.mp hi
   refine Finset.sum_eq_zero fun j _=> ?_
   split_ifs with hle hd_b hd_a
   · exfalso
     obtain⟨k,hk⟩:=hd_a
     have hamod:a%n=i:=by
      have ha_eq:a=i+n*k:=by omega
      rw[ha_eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi_lt]
     exact hne hamod.symm
   · rfl
   · rfl
   · rfl
 · intro hmem;exact absurd (Finset.mem_range.mpr ha_lt) hmem
lemma slice2_eq_zero_of_not_dvd(C:Type*)[Field C](n q:ℕ)
  {f:PowerSeries (PowerSeries C)}(hf:f∈CyclicQuotientRing C n q)
  {i j:ℕ}(hnd:¬ (n∣i+q*j)):
  slice2 C n f i j=0:=by
 ext b a
 rw[coeff_slice2,map_zero,map_zero]
 by_contra hne
 have hdvd:=hf (i+n*a) (j+n*b) hne
 have heq:(i+n*a)+q*(j+n*b)=(i+q*j)+n*(a+q*b):=by ring
 rw[heq] at hdvd
 exact hnd ((Nat.dvd_add_left (dvd_mul_right n (a+q*b))).mp hdvd)
lemma CyclicQuotientRing.isUnit_iff(C:Type*)[Field C](n q:ℕ)
  (x:CyclicQuotientRing C n q):
  IsUnit x↔PowerSeries.coeff 0 (PowerSeries.coeff 0 x.1)≠0:=by
 constructor
 · rintro ⟨u,rfl⟩ h0
   have h1:PowerSeries.coeff 0 (PowerSeries.coeff 0 (u.1.1*u.2.1))=1:=by
    have hm:u.1.1*u.2.1=1:=congr_arg Subtype.val u.val_inv
    rw[hm];simp
   rw[PowerSeries.coeff_zero_eq_constantCoeff,PowerSeries.coeff_zero_eq_constantCoeff,
    map_mul,map_mul] at h1
   rw[PowerSeries.coeff_zero_eq_constantCoeff,PowerSeries.coeff_zero_eq_constantCoeff] at h0
   rw[h0,zero_mul] at h1
   exact zero_ne_one h1
 · intro hne
   have hconst_unit:IsUnit (PowerSeries.constantCoeff x.1):=by
    rw[PowerSeries.isUnit_iff_constantCoeff]
    exact isUnit_iff_ne_zero.mpr (by simpa[PowerSeries.coeff_zero_eq_constantCoeff] using hne)
   have hunit_ps:IsUnit x.1:=PowerSeries.isUnit_iff_constantCoeff.mpr hconst_unit
   obtain⟨u,hu⟩:=hunit_ps
   have hinv_mem:(u⁻¹:(PowerSeries (PowerSeries C))ˣ).1∈CyclicQuotientRing C n q:=by
    let g:PowerSeries (PowerSeries C):=(u⁻¹:(PowerSeries (PowerSeries C))ˣ).1
    have hmul:x.1*g=1:=by rw[←hu];exact u.mul_inv

    suffices h:∀b a:ℕ, ¬ (n∣a+q*b) →
      PowerSeries.coeff a (PowerSeries.coeff b g)=0 by
     intro a b hne_g
     by_contra hnd
     exact hne_g (h b a hnd)
    intro b
    induction b using Nat.strong_induction_on with
    | ind b ihb=>
     intro a
     induction a using Nat.strong_induction_on with
     | ind a iha=>
      intro hnd
      have h00:PowerSeries.coeff a (PowerSeries.coeff b (x.1*g))=0:=by
       rw[hmul]
       by_cases hb0:b=0
       · subst hb0
         have ha0:a≠0:=fun ha=>hnd (by simp[ha])
         simp[PowerSeries.coeff_one,ha0]
       · simp[PowerSeries.coeff_one,hb0]
      rw[PowerSeries.coeff_mul,map_sum] at h00
      have hsplit: ∑p∈Finset.antidiagonal b,
        PowerSeries.coeff a (PowerSeries.coeff p.1 x.1*PowerSeries.coeff p.2 g) =
        PowerSeries.coeff a (PowerSeries.coeff 0 x.1*PowerSeries.coeff b g):=by
       refine Finset.sum_eq_single (0,b) ?_ ?_
       · intro p hp hpne
         rw[Finset.mem_antidiagonal] at hp
         have hp2_lt:p.2<b:=by
          by_contra hge
          have hp2_eq:p.2=b:=by omega
          have hp1_eq:p.1=0:=by omega
          exact hpne (Prod.ext hp1_eq hp2_eq)
         rw[PowerSeries.coeff_mul]
         refine Finset.sum_eq_zero fun r hr=> ?_
         rw[Finset.mem_antidiagonal] at hr
         by_cases hx0:PowerSeries.coeff r.1 (PowerSeries.coeff p.1 x.1)=0
         · rw[hx0,zero_mul]
         · have hx_dvd:n∣r.1+q*p.1:=x.2 r.1 p.1 hx0
           have hnd2:¬ (n∣r.2+q*p.2):=by
            intro hd2
            have hsum:a+q*b=(r.1+q*p.1)+(r.2+q*p.2):=by
             rw[←hr, ←hp];ring
            exact hnd (hsum ▸ dvd_add hx_dvd hd2)
           rw[ihb p.2 hp2_lt r.2 hnd2,mul_zero]
       · intro hnot
         exact absurd (Finset.mem_antidiagonal.mpr (zero_add b)) hnot
      rw[hsplit,PowerSeries.coeff_mul] at h00
      have hsplit2: ∑r∈Finset.antidiagonal a,
        PowerSeries.coeff r.1 (PowerSeries.coeff 0 x.1) *
         PowerSeries.coeff r.2 (PowerSeries.coeff b g) =
        PowerSeries.coeff 0 (PowerSeries.coeff 0 x.1) *
         PowerSeries.coeff a (PowerSeries.coeff b g):=by
       refine Finset.sum_eq_single (0,a) ?_ ?_
       · intro r hr hrne
         rw[Finset.mem_antidiagonal] at hr
         have hr2_lt:r.2<a:=by
          by_contra hge
          have hr2_eq:r.2=a:=by omega
          have hr1_eq:r.1=0:=by omega
          exact hrne (Prod.ext hr1_eq hr2_eq)
         by_cases hx0:PowerSeries.coeff r.1 (PowerSeries.coeff 0 x.1)=0
         · rw[hx0,zero_mul]
         · have hx_dvd:n∣r.1+q*0:=x.2 r.1 0 hx0
           have hnd2:¬ (n∣r.2+q*b):=by
            intro hd2
            have hsum:a+q*b=(r.1+q*0)+(r.2+q*b):=by
             rw[←hr];ring
            exact hnd (hsum ▸ dvd_add hx_dvd hd2)
           rw[iha r.2 hr2_lt hnd2,mul_zero]
       · intro hnot
         exact absurd (Finset.mem_antidiagonal.mpr (zero_add a)) hnot
      rw[hsplit2] at h00
      exact(mul_eq_zero.mp h00).resolve_left hne
   refine isUnit_iff_exists_inv.mpr ⟨⟨(u⁻¹:(PowerSeries (PowerSeries C))ˣ).1,hinv_mem⟩, ?_⟩
   apply Subtype.ext
   change x.1*(u⁻¹:(PowerSeries (PowerSeries C))ˣ).1=1
   rw[←hu];exact u.mul_inv
instance CyclicQuotientRing.instIsLocalRing (C:Type*) [Field C] (n q:ℕ):
  IsLocalRing (CyclicQuotientRing C n q):=by
 apply IsLocalRing.of_nonunits_add
 intro a b ha hb
 rw[mem_nonunits_iff,CyclicQuotientRing.isUnit_iff,not_not] at ha hb ⊢
 change PowerSeries.coeff 0 (PowerSeries.coeff 0 (a.1+b.1))=0
 rw[map_add,map_add,ha,hb,add_zero]
lemma CyclicQuotientRing.mem_maximalIdeal_iff(C:Type*)[Field C](n q:ℕ)
  (x:CyclicQuotientRing C n q):
  x∈IsLocalRing.maximalIdeal (CyclicQuotientRing C n q)↔
   PowerSeries.coeff 0 (PowerSeries.coeff 0 x.1)=0:=by
 rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff,CyclicQuotientRing.isUnit_iff,not_not]
lemma CyclicQuotientRing.isNoetherianRing(C:Type*)[Field C](n q:ℕ)(hn:0<n):
  IsNoetherianRing (CyclicQuotientRing C n q):=by


 let φ:PowerSeries (PowerSeries C) →+* CyclicQuotientRing C n q:=
  (powN2 C n hn).codRestrict (CyclicQuotientRing C n q).toSubring
   (fun f=>powN2_mem_cyclicQuotientRing C n q hn f)
 let:Algebra (PowerSeries (PowerSeries C)) (CyclicQuotientRing C n q):=φ.toAlgebra
 have hfin:Module.Finite (PowerSeries (PowerSeries C)) (CyclicQuotientRing C n q):=by
  classical
  rw[Module.finite_def]
  let T:=(Finset.range n ×ˢ Finset.range n).filter (fun p:ℕ×ℕ=>n∣p.1+q*p.2)
  have hTdvd:∀p:{ y // y∈T },n∣p.1.1+q*p.1.2:=
   fun p=>(Finset.mem_filter.mp p.2).2
  let gens:Finset (CyclicQuotientRing C n q):=
   T.attach.image fun p=>⟨mono2 C p.1.1 p.1.2,mono2_mem_cyclicQuotientRing (hTdvd p)⟩
  refine⟨gens, ?_⟩
  rw[eq_top_iff]
  intro x _
  have hdecomp:x= ∑p∈T.attach,
    (slice2 C n x.1 p.1.1 p.1.2) •
     (⟨mono2 C p.1.1 p.1.2,mono2_mem_cyclicQuotientRing (hTdvd p)⟩:
      CyclicQuotientRing C n q):=by
   apply Subtype.ext
   have heq:=eq_sum_slice2 C n hn x.1
   have hprod: ∑i∈Finset.range n, ∑j∈Finset.range n,
      mono2 C i j*powN2 C n hn (slice2 C n x.1 i j) =
     ∑p∈Finset.range n ×ˢ Finset.range n,
      mono2 C p.1 p.2*powN2 C n hn (slice2 C n x.1 p.1 p.2):=
    (Finset.sum_product (Finset.range n) (Finset.range n)
     (fun p:ℕ×ℕ=>mono2 C p.1 p.2*powN2 C n hn (slice2 C n x.1 p.1 p.2))).symm
   rw[hprod] at heq
   change x.1=(CyclicQuotientRing C n q).val (∑p∈T.attach,
    (slice2 C n x.1 p.1.1 p.1.2) •
     (⟨mono2 C p.1.1 p.1.2,mono2_mem_cyclicQuotientRing (hTdvd p)⟩:
      CyclicQuotientRing C n q))
   rw[map_sum]
   conv_lhs=>rw[heq]
   have hcoe:∀p:{ y // y∈T },
     ((CyclicQuotientRing C n q).val ((slice2 C n x.1 p.1.1 p.1.2) •
      (⟨mono2 C p.1.1 p.1.2,mono2_mem_cyclicQuotientRing (hTdvd p)⟩:
       CyclicQuotientRing C n q))) =
     mono2 C p.1.1 p.1.2*powN2 C n hn (slice2 C n x.1 p.1.1 p.1.2):=by
    intro p
    change (φ (slice2 C n x.1 p.1.1 p.1.2)).1*mono2 C p.1.1 p.1.2=_
    rw[mul_comm];rfl
   simp_rw [hcoe]
   rw[Finset.sum_attach (s:=T) (f:=fun p:ℕ×ℕ=>
    mono2 C p.1 p.2*powN2 C n hn (slice2 C n x.1 p.1 p.2))]
   rw[←Finset.sum_filter_add_sum_filter_not (Finset.range n ×ˢ Finset.range n)
    (fun p:ℕ×ℕ=>n∣p.1+q*p.2)]
   have hrest: ∑p∈(Finset.range n ×ˢ Finset.range n).filter
     (fun p:ℕ×ℕ=> ¬ (n∣p.1+q*p.2)),
     mono2 C p.1 p.2*powN2 C n hn (slice2 C n x.1 p.1 p.2)=0:=by
    refine Finset.sum_eq_zero fun p hp=> ?_
    rw[slice2_eq_zero_of_not_dvd C n q x.2 (Finset.mem_filter.mp hp).2,map_zero,mul_zero]
   rw[hrest,add_zero]
  rw[hdecomp]
  refine Submodule.sum_mem _ fun p _=>Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨p,Finset.mem_attach _ _,rfl⟩)
 have hnoeth_mod:IsNoetherian (PowerSeries (PowerSeries C)) (CyclicQuotientRing C n q):=
  isNoetherian_of_isNoetherianRing_of_finite (PowerSeries (PowerSeries C)) (CyclicQuotientRing C n q)
 rw[isNoetherianRing_iff_ideal_fg]
 intro I
 let M:Submodule (PowerSeries (PowerSeries C)) (CyclicQuotientRing C n q):=
  I.restrictScalars (PowerSeries (PowerSeries C))
 obtain⟨s,hs⟩:=hnoeth_mod.noetherian M
 refine⟨s,le_antisymm ?_ ?_⟩
 · rw[Ideal.span_le]
   intro y hy
   have:y∈M:=by rw[←hs];exact Submodule.subset_span hy
   exact this
 · intro y hy
   have hyM:y∈Submodule.span (PowerSeries (PowerSeries C)) (s:Set _):=by
    rw[hs];exact hy
   exact Submodule.span_induction
    (fun z hz=>Ideal.subset_span hz)
    (zero_mem _)
    (fun _ _ _ _ ha hb=>add_mem ha hb)
    (fun r _ _ ha=>Ideal.mul_mem_left _ (φ r) ha)
    hyM
lemma CyclicQuotientRing.maximalIdeal_le_span_monomials(C:Type*)[Field C](n q:ℕ)(hn:0<n):
  IsLocalRing.maximalIdeal (CyclicQuotientRing C n q) ≤
   Ideal.span { z:CyclicQuotientRing C n q |
    ∃a b:ℕ,0<a+b∧n∣a+q*b∧z.1=mono2 C a b }:=by
 intro x hx
 rw[CyclicQuotientRing.mem_maximalIdeal_iff] at hx
 let I:Ideal (CyclicQuotientRing C n q):=
  Ideal.span { z:CyclicQuotientRing C n q |
   ∃a b:ℕ,0<a+b∧n∣a+q*b∧z.1=mono2 C a b }
 let T:=(Finset.range n ×ˢ Finset.range n).filter (fun p:ℕ×ℕ=>n∣p.1+q*p.2)
 have hTdvd:∀p:{ y // y∈T },n∣p.1.1+q*p.1.2:=
  fun p=>(Finset.mem_filter.mp p.2).2
 have hdecomp:x= ∑p∈T.attach,
   (⟨mono2 C p.1.1 p.1.2,mono2_mem_cyclicQuotientRing (hTdvd p)⟩:
    CyclicQuotientRing C n q) *
   ⟨powN2 C n hn (slice2 C n x.1 p.1.1 p.1.2),
    powN2_mem_cyclicQuotientRing C n q hn _⟩:=by
  apply Subtype.ext
  have heq:=eq_sum_slice2 C n hn x.1
  have hprod: ∑i∈Finset.range n, ∑j∈Finset.range n,
     mono2 C i j*powN2 C n hn (slice2 C n x.1 i j) =
    ∑p∈Finset.range n ×ˢ Finset.range n,
     mono2 C p.1 p.2*powN2 C n hn (slice2 C n x.1 p.1 p.2):=
   (Finset.sum_product (Finset.range n) (Finset.range n)
    (fun p:ℕ×ℕ=>mono2 C p.1 p.2*powN2 C n hn (slice2 C n x.1 p.1 p.2))).symm
  rw[hprod] at heq
  change x.1=(CyclicQuotientRing C n q).val (∑p∈T.attach,
   (⟨mono2 C p.1.1 p.1.2,mono2_mem_cyclicQuotientRing (hTdvd p)⟩:
    CyclicQuotientRing C n q) *
   ⟨powN2 C n hn (slice2 C n x.1 p.1.1 p.1.2),
    powN2_mem_cyclicQuotientRing C n q hn _⟩)
  rw[map_sum]
  conv_lhs=>rw[heq]
  change _= ∑p∈T.attach,mono2 C p.1.1 p.1.2*powN2 C n hn (slice2 C n x.1 p.1.1 p.1.2)
  rw[Finset.sum_attach (s:=T) (f:=fun p:ℕ×ℕ=>
   mono2 C p.1 p.2*powN2 C n hn (slice2 C n x.1 p.1 p.2))]
  rw[←Finset.sum_filter_add_sum_filter_not (Finset.range n ×ˢ Finset.range n)
   (fun p:ℕ×ℕ=>n∣p.1+q*p.2)]
  have hrest: ∑p∈(Finset.range n ×ˢ Finset.range n).filter
    (fun p:ℕ×ℕ=> ¬ (n∣p.1+q*p.2)),
    mono2 C p.1 p.2*powN2 C n hn (slice2 C n x.1 p.1 p.2)=0:=by
   refine Finset.sum_eq_zero fun p hp=> ?_
   rw[slice2_eq_zero_of_not_dvd C n q x.2 (Finset.mem_filter.mp hp).2,map_zero,mul_zero]
  rw[hrest,add_zero]
 rw[hdecomp]
 refine Ideal.sum_mem I fun p _=> ?_
 by_cases hp0:p.1.1=0∧p.1.2=0
 · let g:=slice2 C n x.1 p.1.1 p.1.2
   have hg00:PowerSeries.coeff 0 (PowerSeries.coeff 0 g)=0:=by
    simp only[g,coeff_slice2,hp0.1,hp0.2,mul_zero,add_zero];exact hx
   let g₁:PowerSeries (PowerSeries C):=
    PowerSeries.C (PowerSeries.mk fun a=>PowerSeries.coeff (a+1) (PowerSeries.coeff 0 g))
   let g₂:PowerSeries (PowerSeries C):=
    PowerSeries.mk fun b=>PowerSeries.coeff (b+1) g
   have hg_eq:g=PowerSeries.C (PowerSeries.X:PowerSeries C)*g₁ +
     (PowerSeries.X:PowerSeries (PowerSeries C))*g₂:=by
    ext b a
    cases b with
    | zero=>
     simp only[map_add,PowerSeries.coeff_zero_eq_constantCoeff,map_mul,
      PowerSeries.constantCoeff_X,zero_mul,add_zero,PowerSeries.constantCoeff_C,g₁]
     rw[←PowerSeries.coeff_zero_eq_constantCoeff]
     cases a with
     | zero=>
      rw[PowerSeries.coeff_zero_eq_constantCoeff,map_mul,PowerSeries.constantCoeff_X,
       zero_mul, ←PowerSeries.coeff_zero_eq_constantCoeff,hg00]
     | succ a=>
      rw[PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_mk]
    | succ b=>
     simp only[map_add,PowerSeries.coeff_succ_X_mul,g₁,g₂, ←map_mul,
      PowerSeries.coeff_C,Nat.succ_ne_zero, ↓reduceIte,zero_add,PowerSeries.coeff_mk]
   have hpow_eq:(⟨mono2 C p.1.1 p.1.2,mono2_mem_cyclicQuotientRing (hTdvd p)⟩:
      CyclicQuotientRing C n q) *
     ⟨powN2 C n hn (slice2 C n x.1 p.1.1 p.1.2),
      powN2_mem_cyclicQuotientRing C n q hn _⟩ =
     ⟨mono2 C n 0,mono2_mem_cyclicQuotientRing (by simp)⟩ *
      ⟨powN2 C n hn g₁,powN2_mem_cyclicQuotientRing C n q hn g₁⟩ +
     ⟨mono2 C 0 n,mono2_mem_cyclicQuotientRing (by simp)⟩ *
      ⟨powN2 C n hn g₂,powN2_mem_cyclicQuotientRing C n q hn g₂⟩:=by
    apply Subtype.ext
    change mono2 C p.1.1 p.1.2*powN2 C n hn g =
     mono2 C n 0*powN2 C n hn g₁+mono2 C 0 n*powN2 C n hn g₂
    have hm00:mono2 C p.1.1 p.1.2=1:=by simp[mono2,hp0.1,hp0.2]
    rw[hm00,one_mul,hg_eq,map_add,map_mul,map_mul,powN2_u C n hn,powN2_v C n hn]
   rw[hpow_eq]
   refine Ideal.add_mem I ?_ ?_
   · exact Ideal.mul_mem_right _ I (Ideal.subset_span ⟨n,0,by omega,by simp,rfl⟩)
   · exact Ideal.mul_mem_right _ I (Ideal.subset_span ⟨0,n,by omega,by simp,rfl⟩)
 · have hpos:0<p.1.1+p.1.2:=by omega
   exact Ideal.mul_mem_right _ I (Ideal.subset_span ⟨p.1.1,p.1.2,hpos,hTdvd p,rfl⟩)
noncomputable def hjIdeal(C:Type*)[Field C]{n q:ℕ}(F:HJFan n q)(hn:0<n):
  Ideal (CyclicQuotientRing C n q):=
 Ideal.span (Set.range fun idx:Fin (F.r+1)×Fin 3=>
  (⟨mono2 C (hjBlowupExps F idx).1.toNat (hjBlowupExps F idx).2.toNat,by
   apply mono2_mem_cyclicQuotientRing
   obtain⟨h1,h2⟩:=hjBlowupExps_nonneg F hn idx
   obtain⟨t,ht⟩:=hjBlowupExps_mem F idx
   have hz:(n:ℤ)∣((hjBlowupExps F idx).1.toNat:ℤ) +
     (q:ℤ)*((hjBlowupExps F idx).2.toNat:ℤ):=by
    rw[Int.toNat_of_nonneg h1,Int.toNat_of_nonneg h2];exact⟨t,ht⟩
   exact Int.ofNat_dvd.mp (by exact_mod_cast hz)⟩:CyclicQuotientRing C n q))
theorem pow_maximalIdeal_le_hjIdeal(C:Type*)[Field C]{n q:ℕ}(F:HJFan n q)(hn:0<n):
  (IsLocalRing.maximalIdeal (CyclicQuotientRing C n q))^(2*n^2*F.r) ≤
   hjIdeal C F hn:=by
 have hv0:F.vertex ⟨0,by omega⟩=(((n^2*F.r:ℕ):ℤ),0):=by
  simp only[HJFan.vertex,HJFan.dualX,HJFan.dualY,HJFan.weight]
  have hray0:=F.hray0
  have h01:(F.ray ⟨0,by omega⟩).1=0:=by rw[hray0]
  have h02:(F.ray ⟨0,by omega⟩).2=n:=by rw[hray0]
  have hsub1:F.r+1-1=F.r:=by omega
  ext
  · simp only[Fin.castSucc_mk,Fin.succ_mk,zero_add,h02,hsub1]
    push_cast;ring
  · simp only[Fin.castSucc_mk,Fin.succ_mk,zero_add,h01,hsub1]
    push_cast;ring
 have hvr:F.vertex ⟨F.r,by omega⟩=(0,((n^2*F.r:ℕ):ℤ)):=by
  simp only[HJFan.vertex,HJFan.dualX,HJFan.dualY,HJFan.weight]
  have hrayr:=F.hray_last
  have hr1:(F.ray ⟨F.r+1,by omega⟩).1=n:=by rw[hrayr]
  have hr2:(F.ray ⟨F.r+1,by omega⟩).2=0:=by rw[hrayr]
  have hsub1:F.r+1-F.r=1:=by omega
  have hsub0:F.r+1-(F.r+1)=0:=by omega
  ext
  · simp only[Fin.castSucc_mk,Fin.succ_mk,hr2,hsub1,hsub0]
    push_cast;ring
  · simp only[Fin.castSucc_mk,Fin.succ_mk,hr1,hsub1,hsub0]
    push_cast;ring
 let M:ℕ:=n^2*F.r
 have huM_mem:(⟨mono2 C M 0,mono2_mem_cyclicQuotientRing
   ⟨n*F.r,by dsimp[M];ring⟩⟩:CyclicQuotientRing C n q)∈hjIdeal C F hn:=by
  apply Ideal.subset_span
  refine⟨(⟨0,by omega⟩,⟨0,by omega⟩), ?_⟩
  apply Subtype.ext
  change mono2 C (F.vertex ⟨0,by omega⟩).1.toNat (F.vertex ⟨0,by omega⟩).2.toNat=mono2 C M 0
  rw[hv0];simp only[Int.toNat_natCast,Int.toNat_zero];rfl
 have hvM_mem:(⟨mono2 C 0 M,mono2_mem_cyclicQuotientRing
   ⟨q*n*F.r,by dsimp[M];ring⟩⟩:CyclicQuotientRing C n q)∈hjIdeal C F hn:=by
  apply Ideal.subset_span
  refine⟨(⟨F.r,by omega⟩,⟨0,by omega⟩), ?_⟩
  apply Subtype.ext
  change mono2 C (F.vertex ⟨F.r,by omega⟩).1.toNat (F.vertex ⟨F.r,by omega⟩).2.toNat=mono2 C 0 M
  rw[hvr];simp only[Int.toNat_natCast,Int.toNat_zero];rfl

 have hdeg:∀k:ℕ, ∀f∈(IsLocalRing.maximalIdeal (CyclicQuotientRing C n q))^k,
   ∀a b:ℕ,PowerSeries.coeff a (PowerSeries.coeff b f.1)≠0→k≤a+b:=by
  intro k
  induction k with
  | zero=>intro _ _ _ _ _;omega
  | succ k ih=>
   rw[pow_succ]
   intro f hf
   refine Submodule.mul_induction_on hf ?_ ?_
   · intro x hx y hy a b hne
     rw[CyclicQuotientRing.mem_maximalIdeal_iff] at hy
     change PowerSeries.coeff a (PowerSeries.coeff b (x.1*y.1))≠0 at hne
     rw[PowerSeries.coeff_mul,map_sum] at hne
     have hex:∃p∈Finset.antidiagonal b,
       PowerSeries.coeff a (PowerSeries.coeff p.1 x.1*PowerSeries.coeff p.2 y.1)≠0:=by
      by_contra hall;push Not at hall;exact hne (Finset.sum_eq_zero hall)
     obtain⟨⟨b₁,b₂⟩,hb_mem,hb_ne⟩:=hex
     rw[Finset.mem_antidiagonal] at hb_mem
     rw[PowerSeries.coeff_mul] at hb_ne
     have hex2:∃r∈Finset.antidiagonal a,
       PowerSeries.coeff r.1 (PowerSeries.coeff b₁ x.1) *
        PowerSeries.coeff r.2 (PowerSeries.coeff b₂ y.1)≠0:=by
      by_contra hall;push Not at hall;exact hb_ne (Finset.sum_eq_zero hall)
     obtain⟨⟨a₁,a₂⟩,ha_mem,ha_ne⟩:=hex2
     rw[Finset.mem_antidiagonal] at ha_mem
     have h1:=ih x hx a₁ b₁ (left_ne_zero_of_mul ha_ne)
     have h2:1≤a₂+b₂:=by
      by_contra h0
      have ha2:a₂=0:=by omega
      have hb2:b₂=0:=by omega
      subst ha2;subst hb2
      exact right_ne_zero_of_mul ha_ne hy
     omega
   · intro x y hx hy a b hne
     change PowerSeries.coeff a (PowerSeries.coeff b (x.1+y.1))≠0 at hne
     rw[map_add,map_add] at hne
     by_cases hx0:PowerSeries.coeff a (PowerSeries.coeff b x.1)=0
     · rw[hx0,zero_add] at hne;exact hy a b hne
     · exact hx a b hx0

 intro f hf
 have hf_deg:=hdeg (2*n^2*F.r) f hf
 let g₁:PowerSeries (PowerSeries C):=
  PowerSeries.mk fun b=>PowerSeries.mk fun a=>
   PowerSeries.coeff (a+M) (PowerSeries.coeff b f.1)
 let g₂:PowerSeries (PowerSeries C):=
  PowerSeries.mk fun b=>PowerSeries.mk fun a=>
   if a<M then PowerSeries.coeff a (PowerSeries.coeff (b+M) f.1) else 0
 have hg₁_mem:g₁∈CyclicQuotientRing C n q:=by
  intro a b hne
  simp only[g₁,PowerSeries.coeff_mk] at hne
  have hd:=f.2 (a+M) b hne
  have hM_dvd:n∣M:=⟨n*F.r,by simp[M];ring⟩
  have heq:(a+M)+q*b=(a+q*b)+M:=by ring
  rw[heq] at hd
  exact(Nat.dvd_add_left hM_dvd).mp hd
 have hg₂_mem:g₂∈CyclicQuotientRing C n q:=by
  intro a b hne
  simp only[g₂,PowerSeries.coeff_mk] at hne
  split_ifs at hne with ha
  · have hd:=f.2 a (b+M) hne
    have hM_dvd:n∣q*M:=⟨q*n*F.r,by simp[M];ring⟩
    have heq:a+q*(b+M)=(a+q*b)+q*M:=by ring
    rw[heq] at hd
    exact(Nat.dvd_add_left hM_dvd).mp hd
  · exact absurd rfl hne
 have hf_eq:f =
   (⟨mono2 C M 0,mono2_mem_cyclicQuotientRing ⟨n*F.r,by dsimp[M];ring⟩⟩:
    CyclicQuotientRing C n q)*⟨g₁,hg₁_mem⟩ +
   (⟨mono2 C 0 M,mono2_mem_cyclicQuotientRing ⟨q*n*F.r,by dsimp[M];ring⟩⟩:
    CyclicQuotientRing C n q)*⟨g₂,hg₂_mem⟩:=by
  apply Subtype.ext
  change f.1=mono2 C M 0*g₁+mono2 C 0 M*g₂
  ext b a
  rw[map_add,map_add,coeff_mono2_mul,coeff_mono2_mul]
  simp only[Nat.zero_le,and_true,true_and,Nat.sub_zero,g₁,g₂,PowerSeries.coeff_mk]
  by_cases ha:M≤a
  · have hnotlt:¬ (a<M):=by omega
    simp only[ha, ↓reduceIte,Nat.sub_add_cancel ha,hnotlt]
    split_ifs<;>simp
  · simp only[ha, ↓reduceIte,zero_add]
    have halt:a<M:=by omega
    by_cases hb:M≤b
    · simp only[hb,halt, ↓reduceIte,Nat.sub_add_cancel hb]
    · simp only[hb, ↓reduceIte]
      by_contra hne
      have hge:=hf_deg a b hne
      have:2*n^2*F.r=2*M:=by simp[M];ring
      omega
 rw[hf_eq]
 exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ huM_mem) (Ideal.mul_mem_right _ _ hvM_mem)
theorem isSmoothLocal2D_atPrime_of_quotient_poly
  {C R:Type*} [Field C][CommRing R][IsDomain R][IsNoetherianRing R]
  (u₀:R)(hu₀:u₀≠0)(Q:Ideal R)[Q.IsMaximal](huQ:u₀∈Q)
  (e:(R ⧸ Ideal.span ({u₀}:Set R)) ≃+* Polynomial C):
  LocalSurface2D7000.IsSmoothLocal2D (Localization.AtPrime Q):=by
 let _:CommRing (Localization.AtPrime Q):=inferInstance
 have:IsNoetherianRing (Localization.AtPrime Q):=
  IsLocalization.isNoetherianRing Q.primeCompl (Localization.AtPrime Q) inferInstance
 let ψ:R →+* Polynomial C:=e.toRingHom.comp (Ideal.Quotient.mk (Ideal.span ({u₀}:Set R)))
 have hψ_surj:Function.Surjective ψ:=e.surjective.comp Ideal.Quotient.mk_surjective
 have hker_ψ:RingHom.ker ψ=Ideal.span ({u₀}:Set R):=by
  ext r
  simp only[RingHom.mem_ker,ψ,RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,
   RingEquiv.coe_toRingHom,map_eq_zero_iff e e.injective,Ideal.Quotient.eq_zero_iff_mem]

 let M:Ideal (Polynomial C):=Q.map ψ
 have hM_comap:M.comap ψ=Q:=by
  ext r
  simp only[Ideal.mem_comap,M]
  constructor
  · intro hr

    have hmem:∃q∈Q,ψ q=ψ r:=by
     have hker_le:RingHom.ker ψ≤Q:=by
      rw[hker_ψ,Ideal.span_le];exact Set.singleton_subset_iff.mpr huQ
     have himg:(Q.map ψ:Set (Polynomial C))=ψ '' (Q:Set R):=by
      ext y
      constructor
      · intro hy
        refine Submodule.span_induction ?_ ⟨0,zero_mem Q,map_zero ψ⟩ ?_ ?_ hy
        · rintro _ ⟨q,hq,rfl⟩;exact⟨q,hq,rfl⟩
        · rintro _ _ _ _ ⟨q₁,hq₁,rfl⟩ ⟨q₂,hq₂,rfl⟩
          exact⟨q₁+q₂,add_mem hq₁ hq₂,map_add ψ _ _⟩
        · rintro a _ _ ⟨q,hq,rfl⟩
          obtain⟨r',rfl⟩:=hψ_surj a
          exact⟨r'*q,Ideal.mul_mem_left Q r' hq,map_mul ψ _ _⟩
      · rintro ⟨q,hq,rfl⟩;exact Ideal.mem_map_of_mem ψ hq
     have:ψ r∈(Q.map ψ:Set (Polynomial C)):=hr
     rw[himg] at this
     exact this
    obtain⟨q,hq,hqr⟩:=hmem
    have hdiff:r-q∈RingHom.ker ψ:=by
     rw[RingHom.mem_ker,map_sub,hqr,sub_self]
    rw[hker_ψ] at hdiff
    have hle:Ideal.span ({u₀}:Set R)≤Q:=Ideal.span_le.mpr (Set.singleton_subset_iff.mpr huQ)
    have:r=q+(r-q):=by ring
    rw[this]
    exact add_mem hq (hle hdiff)
  · intro hr;exact Ideal.mem_map_of_mem ψ hr
 have hM_max:M.IsMaximal:=by
  rw[Ideal.isMaximal_iff]
  refine⟨?_,fun J y hMJ hyM hyJ=> ?_⟩
  · intro h1
    have:(1:R)∈M.comap ψ:=by rw[Ideal.mem_comap,map_one];exact h1
    rw[hM_comap] at this
    exact(Ideal.IsMaximal.ne_top inferInstance) (Ideal.eq_top_of_isUnit_mem Q this isUnit_one)
  · obtain⟨r,rfl⟩:=hψ_surj y
    have hrQ:r∉Q:=fun hr=>hyM (by rwa[←hM_comap] at hr)
    obtain⟨c,q,hq,hc⟩:=Ideal.IsMaximal.exists_inv inferInstance hrQ
    have h1:ψ (c*r+q)∈J:=by
     rw[map_add,map_mul]
     exact add_mem (Ideal.mul_mem_left J (ψ c) hyJ) (hMJ (Ideal.mem_map_of_mem ψ hq))
    rw[hc,map_one] at h1
    exact h1
 have:M.IsMaximal:=hM_max
 have hM_ne_bot:M≠ ⊥ := by
  intro hbot
  have hbot_max:(⊥ : Ideal (Polynomial C)).IsMaximal:=hbot ▸ hM_max
  have hX_not:(Polynomial.X:Polynomial C)∉(⊥ : Ideal (Polynomial C)):=by
   simp[Polynomial.X_ne_zero]
  obtain⟨c,q,hq,hc⟩:=Ideal.IsMaximal.exists_inv hbot_max hX_not
  rw[Ideal.mem_bot] at hq
  rw[hq,add_zero] at hc
  have hX_unit:IsUnit (Polynomial.X:Polynomial C):=
   isUnit_iff_exists_inv.mpr ⟨c,by rw[mul_comm,hc]⟩
  have hdeg:=Polynomial.natDegree_eq_zero_of_isUnit hX_unit
  simp at hdeg
 obtain⟨p,hp⟩:=IsPrincipalIdealRing.principal M
 have hp_eq:M=Ideal.span ({p}:Set (Polynomial C)):=by
  simpa[Ideal.submodule_span_eq] using hp
 obtain⟨v₀,hv₀⟩:=hψ_surj p
 have hQ_eq:Q=Ideal.span ({u₀,v₀}:Set R):=by
  apply le_antisymm
  · intro r hr
    have hψr:ψ r∈M:=Ideal.mem_map_of_mem ψ hr
    rw[hp_eq,Ideal.mem_span_singleton] at hψr
    obtain⟨t,ht⟩:=hψr
    obtain⟨s,hs⟩:=hψ_surj t
    have hdiff:r-v₀*s∈RingHom.ker ψ:=by
     rw[RingHom.mem_ker,map_sub,map_mul,hv₀,hs,ht,sub_self]
    rw[hker_ψ,Ideal.mem_span_singleton] at hdiff
    obtain⟨w,hw⟩:=hdiff
    have hr_eq:r=u₀*w+v₀*s:=by linear_combination hw
    rw[hr_eq]
    exact Ideal.add_mem _
     (Ideal.mul_mem_right w _ (Ideal.subset_span (by simp)))
     (Ideal.mul_mem_right s _ (Ideal.subset_span (by simp)))
  · rw[Ideal.span_le]
    rintro x (rfl | rfl)
    · exact huQ
    · change x∈Q
      rw[←hM_comap,Ideal.mem_comap,hv₀,hp_eq]
      exact Ideal.subset_span rfl

 let RM:=Localization.AtPrime M
 have:IsNoetherianRing RM:=IsLocalization.isNoetherianRing M.primeCompl RM inferInstance
 have hM_map:M.map (algebraMap (Polynomial C) RM)=Ideal.span ({algebraMap (Polynomial C) RM p}:Set RM):=by
  have h1:=congr_arg (Ideal.map (algebraMap (Polynomial C) RM)) hp_eq
  rw[h1,Ideal.map_span,Set.image_singleton]
 have hRM_not_field:¬ IsField RM:=by
  intro hf
  have hbot:IsLocalRing.maximalIdeal RM= ⊥ := IsLocalRing.isField_iff_maximalIdeal_eq.mp hf
  have hp_ne:p≠0:=fun h0=>hM_ne_bot (by rw[hp_eq,h0,Ideal.span_singleton_eq_bot])
  have hp_mem:algebraMap (Polynomial C) RM p∈IsLocalRing.maximalIdeal RM:=by
   rw[←Localization.AtPrime.map_eq_maximalIdeal,hM_map]
   exact Ideal.subset_span rfl
  rw[hbot,Ideal.mem_bot] at hp_mem
  exact hp_ne ((map_eq_zero_iff _ (IsLocalization.injective RM M.primeCompl_le_nonZeroDivisors)).mp hp_mem)
 have hRM_princ:(IsLocalRing.maximalIdeal RM).IsPrincipal:=by
  refine⟨⟨algebraMap (Polynomial C) RM p, ?_⟩⟩
  rw[←Localization.AtPrime.map_eq_maximalIdeal,hM_map]
 have:IsDiscreteValuationRing RM:=
  ((IsDiscreteValuationRing.TFAE RM hRM_not_field).out 5 1).mp hRM_princ

 have hcomap_pc:Q.primeCompl≤M.primeCompl.comap ψ:=by
  intro s hs hmem
  exact hs (hM_comap ▸ hmem)
 let φ:Localization.AtPrime Q →+* RM:=IsLocalization.map RM ψ hcomap_pc
 have hφ_surj:Function.Surjective φ:=by
  intro y
  obtain⟨⟨a,t⟩,hy⟩:=IsLocalization.surj M.primeCompl y
  obtain⟨f,rfl⟩:=hψ_surj a
  obtain⟨s,hs⟩:=hψ_surj t.1
  have hsQ:s∈Q.primeCompl:=fun hmem=>t.2 (hs ▸ Ideal.mem_map_of_mem ψ hmem)
  refine⟨IsLocalization.mk' (Localization.AtPrime Q) f ⟨s,hsQ⟩, ?_⟩
  apply mul_right_cancel₀
   ((map_ne_zero_iff _ (IsLocalization.injective RM M.primeCompl_le_nonZeroDivisors)).mpr
    (nonZeroDivisors.ne_zero (M.primeCompl_le_nonZeroDivisors t.2)))
  rw[hy]
  have hspec:=congr_arg φ (IsLocalization.mk'_spec (Localization.AtPrime Q) f ⟨s,hsQ⟩)
  rw[map_mul,IsLocalization.map_eq,IsLocalization.map_eq,hs] at hspec
  exact hspec
 have hker_φ:RingHom.ker φ =
   Ideal.span ({algebraMap R (Localization.AtPrime Q) u₀}:Set _):=by
  ext x
  simp only[RingHom.mem_ker,Ideal.mem_span_singleton]
  obtain⟨⟨f,s⟩,hx⟩:=IsLocalization.surj Q.primeCompl x
  have hs_unit:IsUnit (algebraMap R (Localization.AtPrime Q) s.1):=
   IsLocalization.map_units (Localization.AtPrime Q) s
  have hs_ne0:algebraMap R (Localization.AtPrime Q) s.1≠0:=
   (map_ne_zero_iff _ (IsLocalization.injective (Localization.AtPrime Q)
    Q.primeCompl_le_nonZeroDivisors)).mpr
    (nonZeroDivisors.ne_zero (Q.primeCompl_le_nonZeroDivisors s.2))
  constructor
  · intro hφ0
    have hψf0:algebraMap (Polynomial C) RM (ψ f)=0:=by
     have h:=congr_arg φ hx
     rw[map_mul,hφ0,zero_mul] at h
     simpa[φ,IsLocalization.map_eq] using h.symm
    have hψf:ψ f=0:=
     (map_eq_zero_iff _ (IsLocalization.injective RM M.primeCompl_le_nonZeroDivisors)).mp hψf0
    have hf_in:f∈Ideal.span ({u₀}:Set R):=by rwa[←hker_ψ]
    obtain⟨w,rfl⟩:=Ideal.mem_span_singleton.mp hf_in
    obtain⟨us,hus⟩:=hs_unit
    refine⟨algebraMap R (Localization.AtPrime Q) w *
     ((us⁻¹:(Localization.AtPrime Q)ˣ):_), ?_⟩
    apply mul_right_cancel₀ hs_ne0
    calc x*algebraMap R (Localization.AtPrime Q) s.1
      = algebraMap R (Localization.AtPrime Q) (u₀*w):=hx
     _=algebraMap R (Localization.AtPrime Q) u₀ *
       (algebraMap R (Localization.AtPrime Q) w *
        ((us⁻¹:(Localization.AtPrime Q)ˣ):_)) *
       algebraMap R (Localization.AtPrime Q) s.1:=by
       rw[map_mul, ←hus];ring_nf;rw[mul_assoc,Units.inv_mul,mul_one]
  · rintro ⟨w,rfl⟩
    rw[map_mul]
    have hu0_map:φ (algebraMap R (Localization.AtPrime Q) u₀)=0:=by
     rw[IsLocalization.map_eq]
     have:ψ u₀=0:=by rw[←RingHom.mem_ker,hker_ψ];exact Ideal.subset_span rfl
     rw[this,map_zero]
    rw[hu0_map,zero_mul]
 let eQ:((Localization.AtPrime Q) ⧸
   Ideal.span ({algebraMap R (Localization.AtPrime Q) u₀}:Set _)) ≃+* RM:=
  (Ideal.quotEquivOfEq hker_φ.symm).trans (RingHom.quotientKerEquivOfSurjective hφ_surj)
 have hdom:IsDomain ((Localization.AtPrime Q) ⧸
   Ideal.span ({algebraMap R (Localization.AtPrime Q) u₀}:Set _)):=
  eQ.toMulEquiv.isDomain RM
 have hdvr:IsDiscreteValuationRing ((Localization.AtPrime Q) ⧸
   Ideal.span ({algebraMap R (Localization.AtPrime Q) u₀}:Set _)):=
  LocalSurface2D7000.IsSmoothLocal2D.dvr_of_ringEquiv eQ.symm
 have hu_ne:algebraMap R (Localization.AtPrime Q) u₀≠0:=
  (map_ne_zero_iff _ (IsLocalization.injective (Localization.AtPrime Q)
   Q.primeCompl_le_nonZeroDivisors)).mpr hu₀
 have hmaxQ:IsLocalRing.maximalIdeal (Localization.AtPrime Q) =
   Ideal.span ({algebraMap R (Localization.AtPrime Q) u₀,
    algebraMap R (Localization.AtPrime Q) v₀}:Set _):=by
  have hQ_map:=congr_arg (Ideal.map (algebraMap R (Localization.AtPrime Q))) hQ_eq
  rw[←Localization.AtPrime.map_eq_maximalIdeal,hQ_map,Ideal.map_span]
  simp
 exact⟨⟨algebraMap R _ u₀,algebraMap R _ v₀,hu_ne,hmaxQ,hdom,hdvr⟩⟩
lemma hjChart_isNoetherianRing(C:Type*)[Field C]{n q:ℕ}(F:HJFan n q)(hn:0<n)
  (j:Fin (F.r+1)):IsNoetherianRing (hjChart C F j):=by
 have:IsNoetherianRing (CyclicQuotientRing C n q):=
  CyclicQuotientRing.isNoetherianRing C n q hn
 let ι:CyclicQuotientRing C n q →+* hjChart C F j:=
  { toFun:=fun x=>⟨algebraMap (PowerSeries (PowerSeries C)) _ x.1,
     Algebra.subset_adjoin (Or.inl ⟨x.1,x.2,rfl⟩)⟩
    map_one':=by apply Subtype.ext;exact map_one _
    map_mul':=fun x y=>by apply Subtype.ext;exact map_mul _ _ _
    map_zero':=by apply Subtype.ext;exact map_zero _
    map_add':=fun x y=>by apply Subtype.ext;exact map_add _ _ _ }
 let:Algebra (CyclicQuotientRing C n q) (hjChart C F j):=ι.toAlgebra
 have hft:Algebra.FiniteType (CyclicQuotientRing C n q) (hjChart C F j):=by
  classical
  refine⟨⟨{⟨zmono2 C (F.dualX j),Algebra.subset_adjoin (Or.inr (by simp))⟩,
       ⟨zmono2 C (F.dualY j),Algebra.subset_adjoin (Or.inr (by simp))⟩}, ?_⟩⟩
  rw[eq_top_iff]
  intro z _
  let S:Subalgebra (CyclicQuotientRing C n q) (hjChart C F j):=
   Algebra.adjoin (CyclicQuotientRing C n q)
    ({⟨zmono2 C (F.dualX j),Algebra.subset_adjoin (Or.inr (by simp))⟩,
     ⟨zmono2 C (F.dualY j),Algebra.subset_adjoin (Or.inr (by simp))⟩}:Set (hjChart C F j))
  suffices ∀(w:FractionRing (PowerSeries (PowerSeries C)))
    (hw:w∈hjChart C F j),(⟨w,hw⟩:hjChart C F j)∈S by
   simpa[S] using this z.1 z.2
  intro w hw
  induction hw using Algebra.adjoin_induction with
  | mem x hx=>
   rcases hx with ⟨f,hf,rfl⟩ | (rfl | rfl)
   · exact S.algebraMap_mem ⟨f,hf⟩
   · exact Algebra.subset_adjoin (by simp)
   · exact Algebra.subset_adjoin (by simp)
  | algebraMap c=>
   have hc:(⟨algebraMap C _ c,Subalgebra.algebraMap_mem _ c⟩:hjChart C F j) =
     algebraMap (CyclicQuotientRing C n q) (hjChart C F j) (algebraMap C _ c):=by
    apply Subtype.ext
    change algebraMap C (FractionRing (PowerSeries (PowerSeries C))) c =
     algebraMap (PowerSeries (PowerSeries C)) (FractionRing (PowerSeries (PowerSeries C)))
      (algebraMap C (PowerSeries (PowerSeries C)) c)
    rw[←IsScalarTower.algebraMap_apply]
   rw[hc]
   exact S.algebraMap_mem _
  | add x y hx hy ihx ihy=>exact add_mem ihx ihy
  | mul x y hx hy ihx ihy=>exact mul_mem ihx ihy
 exact Algebra.FiniteType.isNoetherianRing (CyclicQuotientRing C n q) (hjChart C F j)
noncomputable def weightedValSubalgebra(C:Type*)[Field C](w:ℕ×ℕ)
  (hw1:0<w.1)(hw2:0<w.2):
  Subalgebra C (FractionRing (PowerSeries (PowerSeries C))) where
 carrier:={ z | ∃f g:PowerSeries (PowerSeries C),g≠0 ∧
  z=algebraMap (PowerSeries (PowerSeries C)) _ f/algebraMap (PowerSeries (PowerSeries C)) _ g ∧
  (f=0∨weightedOrd w g≤weightedOrd w f) }
 zero_mem':=⟨0,1,one_ne_zero,by simp,Or.inl rfl⟩
 one_mem':=⟨1,1,one_ne_zero,by simp,Or.inr (le_refl _)⟩
 algebraMap_mem' c:=by
  refine⟨algebraMap C (PowerSeries (PowerSeries C)) c,1,one_ne_zero, ?_, ?_⟩
  · rw[map_one,div_one, ←IsScalarTower.algebraMap_apply]
  · by_cases hc:c=0
    · left;simp[hc]
    · right
      have h1:weightedOrd w (1:PowerSeries (PowerSeries C))=0:=by
       apply le_antisymm
       · have h00:PowerSeries.coeff 0 (PowerSeries.coeff 0 (1:PowerSeries (PowerSeries C)))≠0:=by
          simp
         simpa using weightedOrd_le_of_coeff_ne_zero w h00
       · exact Nat.zero_le _
      omega
 add_mem':=by
  rintro z₁ z₂ ⟨f₁,g₁,hg₁,rfl,h1⟩ ⟨f₂,g₂,hg₂,rfl,h2⟩
  refine⟨f₁*g₂+f₂*g₁,g₁*g₂,mul_ne_zero hg₁ hg₂, ?_, ?_⟩
  · have hg₁':algebraMap (PowerSeries (PowerSeries C))
      (FractionRing (PowerSeries (PowerSeries C))) g₁≠0:=
     (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hg₁
    have hg₂':algebraMap (PowerSeries (PowerSeries C))
      (FractionRing (PowerSeries (PowerSeries C))) g₂≠0:=
     (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hg₂
    rw[map_add,map_mul,map_mul,map_mul]
    field_simp [hg₁',hg₂']
  · by_cases hsum0:f₁*g₂+f₂*g₁=0
    · exact Or.inl hsum0
    · right
      rw[weightedOrd_mul (by omega:1≤w.1) (by omega:1≤w.2) hg₁ hg₂]
      obtain⟨a,b,hab_eq,hab_ne⟩:=exists_coeff_weightedOrd w hsum0
      rw[←hab_eq]
      rw[map_add,map_add] at hab_ne
      by_cases ht1:PowerSeries.coeff a (PowerSeries.coeff b (f₁*g₂))≠0
      · have hf₁_ne:f₁≠0:=fun h0=>ht1 (by simp[h0])
        have hle1:=weightedOrd_le_of_coeff_ne_zero w ht1
        rw[weightedOrd_mul (by omega:1≤w.1) (by omega:1≤w.2) hf₁_ne hg₂] at hle1
        rcases h1 with rfl | h1
        · exact absurd rfl hf₁_ne
        · omega
      · push Not at ht1
        rw[ht1,zero_add] at hab_ne
        have hf₂_ne:f₂≠0:=fun h0=>hab_ne (by simp[h0])
        have hle2:=weightedOrd_le_of_coeff_ne_zero w hab_ne
        rw[weightedOrd_mul (by omega:1≤w.1) (by omega:1≤w.2) hf₂_ne hg₁] at hle2
        rcases h2 with rfl | h2
        · exact absurd rfl hf₂_ne
        · omega
 mul_mem':=by
  rintro z₁ z₂ ⟨f₁,g₁,hg₁,rfl,h1⟩ ⟨f₂,g₂,hg₂,rfl,h2⟩
  refine⟨f₁*f₂,g₁*g₂,mul_ne_zero hg₁ hg₂, ?_, ?_⟩
  · rw[map_mul,map_mul,div_mul_div_comm]
  · by_cases hf₁:f₁=0
    · left;simp[hf₁]
    · by_cases hf₂:f₂=0
      · left;simp[hf₂]
      · right
        rw[weightedOrd_mul (by omega:1≤w.1) (by omega:1≤w.2) hg₁ hg₂,
         weightedOrd_mul (by omega:1≤w.1) (by omega:1≤w.2) hf₁ hf₂]
        rcases h1 with rfl | h1
        · exact absurd rfl hf₁
        · rcases h2 with rfl | h2
          · exact absurd rfl hf₂
          · omega
def HasPosWeightedVal(C:Type*)[Field C](w:ℕ×ℕ)
  (z:FractionRing (PowerSeries (PowerSeries C))):Prop:=
 ∃f g:PowerSeries (PowerSeries C),g≠0 ∧
  z=algebraMap (PowerSeries (PowerSeries C)) _ f/algebraMap (PowerSeries (PowerSeries C)) _ g ∧
  (f=0∨weightedOrd w g<weightedOrd w f)
lemma hasPosWeightedVal_mul_of_mem(C:Type*)[Field C](w:ℕ×ℕ)
  (hw1:0<w.1)(hw2:0<w.2){x y:FractionRing (PowerSeries (PowerSeries C))}
  (hx:HasPosWeightedVal C w x)(hy:y∈weightedValSubalgebra C w hw1 hw2):
  HasPosWeightedVal C w (x*y):=by
 rcases hx with ⟨f₁,g₁,hg₁,rfl,h1⟩
 rcases hy with ⟨f₂,g₂,hg₂,rfl,h2⟩
 refine⟨f₁*f₂,g₁*g₂,mul_ne_zero hg₁ hg₂,by rw[map_mul,map_mul,div_mul_div_comm], ?_⟩
 by_cases hf₁:f₁=0
 · left;simp[hf₁]
 · by_cases hf₂:f₂=0
   · left;simp[hf₂]
   · right
     rw[weightedOrd_mul (by omega:1≤w.1) (by omega:1≤w.2) hg₁ hg₂,
      weightedOrd_mul (by omega:1≤w.1) (by omega:1≤w.2) hf₁ hf₂]
     rcases h1 with rfl | h1
     · exact absurd rfl hf₁
     · rcases h2 with rfl | h2
       · exact absurd rfl hf₂
       · omega
lemma zmono2_eq_div_mono2(C:Type*)[Field C](m:ℤ×ℤ):
  ∃a₁ b₁ a₂ b₂:ℕ,
   (a₁:ℤ)-(a₂:ℤ)=m.1∧(b₁:ℤ)-(b₂:ℤ)=m.2 ∧
   zmono2 C m =
    algebraMap (PowerSeries (PowerSeries C)) _ (mono2 C a₁ b₁) /
    algebraMap (PowerSeries (PowerSeries C)) _ (mono2 C a₂ b₂):=by
 refine⟨m.1.toNat,m.2.toNat,(-m.1).toNat,(-m.2).toNat,by omega,by omega, ?_⟩
 rw[←zmono2_natCast, ←zmono2_natCast,div_eq_mul_inv, ←zmono2_neg, ←zmono2_add]
 congr 1
 ext<;>dsimp<;>omega
lemma zmono2_mem_weightedValSubalgebra(C:Type*)[Field C](w:ℕ×ℕ)
  (hw1:0<w.1)(hw2:0<w.2)(m:ℤ×ℤ)
  (hge:0≤ m.1*(w.1:ℤ)+m.2*(w.2:ℤ)):
  zmono2 C m∈weightedValSubalgebra C w hw1 hw2:=by
 obtain⟨a₁,b₁,a₂,b₂,ha,hb,heq⟩:=zmono2_eq_div_mono2 C m
 change ∃f g:PowerSeries (PowerSeries C),g≠0 ∧
  zmono2 C m=algebraMap (PowerSeries (PowerSeries C)) _ f/algebraMap (PowerSeries (PowerSeries C)) _ g ∧
  (f=0∨weightedOrd w g≤weightedOrd w f)
 refine⟨mono2 C a₁ b₁,mono2 C a₂ b₂,mono2_ne_zero C a₂ b₂,heq,Or.inr ?_⟩
 rw[weightedOrd_mono2,weightedOrd_mono2]
 have h:((a₂*w.1+b₂*w.2:ℕ):ℤ)≤((a₁*w.1+b₁*w.2:ℕ):ℤ):=by
  push_cast
  nlinarith
 exact_mod_cast h
lemma zmono2_hasPosWeightedVal(C:Type*)[Field C](w:ℕ×ℕ)(m:ℤ×ℤ)
  (hpos:0< m.1*(w.1:ℤ)+m.2*(w.2:ℤ)):
  HasPosWeightedVal C w (zmono2 C m):=by
 obtain⟨a₁,b₁,a₂,b₂,ha,hb,heq⟩:=zmono2_eq_div_mono2 C m
 refine⟨mono2 C a₁ b₁,mono2 C a₂ b₂,mono2_ne_zero C a₂ b₂,heq,Or.inr ?_⟩
 rw[weightedOrd_mono2,weightedOrd_mono2]
 have h:((a₂*w.1+b₂*w.2:ℕ):ℤ)<((a₁*w.1+b₁*w.2:ℕ):ℤ):=by
  push_cast
  nlinarith
 exact_mod_cast h
lemma HJFan.ray_fst_pos_of_pos{n q:ℕ}(F:HJFan n q)(k:Fin (F.r+2))(hk:0<k.1):
  0<(F.ray k).1:=by
 suffices ∀m:ℕ,(hm:m<F.r+2)→0< m→0<(F.ray ⟨m,hm⟩).1 from
  this k.1 k.2 hk
 intro m
 induction m with
 | zero=>intro _ h;omega
 | succ m ih=>
  intro hm _
  have hst:=F.hx_strict ⟨m,by omega⟩
  have hlt:(F.ray ⟨m,by omega⟩).1<(F.ray ⟨m+1,hm⟩).1:=hst
  omega
lemma HJFan.ray_snd_pos_of_lt{n q:ℕ}(F:HJFan n q)(k:Fin (F.r+2))(hk:k.1<F.r+1):
  0<(F.ray k).2:=by
 suffices ∀d:ℕ,(hd:d≤F.r+1)→0<d→0<(F.ray ⟨F.r+1-d,by omega⟩).2 by
  have heq:k=⟨F.r+1-(F.r+1-k.1),by omega⟩:=by ext;simp;omega
  rw[heq]
  exact this (F.r+1-k.1) (by omega) (by omega)
 intro d
 induction d with
 | zero=>intro _ h;omega
 | succ d ih=>
  intro hd _
  have hst:=F.hy_strict ⟨F.r-d,by omega⟩
  have h1:(⟨F.r-d,by omega⟩:Fin (F.r+1)).castSucc=⟨F.r+1-(d+1),by omega⟩:=by
   ext;simp
  have h2:(⟨F.r-d,by omega⟩:Fin (F.r+1)).succ=⟨F.r+1-d,by omega⟩:=by
   ext;simp;omega
  rw[h1,h2] at hst
  omega
theorem hjChart_quotient_y_equiv_poly(C:Type*)[Field C]{n q:ℕ}(F:HJFan n q)
  (hn:0<n)(j:Fin (F.r+1))(hjr:j.1<F.r):
  Nonempty ((hjChart C F j ⧸
   Ideal.span ({(⟨zmono2 C (F.dualY j),Algebra.subset_adjoin (Or.inr (by simp))⟩:
    hjChart C F j)}:Set (hjChart C F j))) ≃+* Polynomial C):=by
 let R:=hjChart C F j
 let xj:R:=⟨zmono2 C (F.dualX j),Algebra.subset_adjoin (Or.inr (by simp))⟩
 let yj:R:=⟨zmono2 C (F.dualY j),Algebra.subset_adjoin (Or.inr (by simp))⟩
 let w:ℕ×ℕ:=F.ray j.succ
 have hw1:0<w.1:=F.ray_fst_pos_of_pos j.succ (by simp)
 have hw2:0<w.2:=F.ray_snd_pos_of_lt j.succ (by simp;omega)

 let mk:R →+* R ⧸ Ideal.span ({yj}:Set R):=Ideal.Quotient.mk (Ideal.span ({yj}:Set R))
 let φ:Polynomial C →+* R ⧸ Ideal.span ({yj}:Set R):=
  mk.comp (Polynomial.aeval xj).toRingHom

 have hm_in_span:∀f:CyclicQuotientRing C n q,
   f∈IsLocalRing.maximalIdeal (CyclicQuotientRing C n q) →
   (⟨algebraMap (PowerSeries (PowerSeries C)) _ f.1,
    Algebra.subset_adjoin (Or.inl ⟨f.1,f.2,rfl⟩)⟩:R)∈Ideal.span ({yj}:Set R):=by
  let ιR:CyclicQuotientRing C n q →+* R:=
   { toFun:=fun x=>⟨algebraMap (PowerSeries (PowerSeries C)) _ x.1,
      Algebra.subset_adjoin (Or.inl ⟨x.1,x.2,rfl⟩)⟩
     map_one':=by apply Subtype.ext;exact map_one _
     map_mul':=fun x y=>by apply Subtype.ext;exact map_mul _ _ _
     map_zero':=by apply Subtype.ext;exact map_zero _
     map_add':=fun x y=>by apply Subtype.ext;exact map_add _ _ _ }
  intro f hf
  have hmem:=CyclicQuotientRing.maximalIdeal_le_span_monomials C n q hn hf
  have hle:Ideal.span { z:CyclicQuotientRing C n q |
     ∃a b:ℕ,0<a+b∧n∣a+q*b∧z.1=mono2 C a b } ≤
    (Ideal.span ({yj}:Set R)).comap ιR:=by
   rw[Ideal.span_le]
   rintro z ⟨a,b,hab_pos,hab_dvd,hz_eq⟩
   change z∈(Ideal.span ({yj}:Set R)).comap ιR
   rw[Ideal.mem_comap,Ideal.mem_span_singleton]
   have hm_lat:HJFan.InDualLattice n q ((a:ℤ),(b:ℤ)):=by
    obtain⟨t,ht⟩:=hab_dvd
    exact⟨(t:ℤ),by dsimp;exact_mod_cast ht⟩
   have hexp:=F.expand_in_chart hn hm_lat j
   have hp1_nn:0≤F.pair ((a:ℤ),(b:ℤ)) j.castSucc:=by
    have hmul:=F.mul_pair hm_lat j.castSucc
    dsimp only[dot2,HJFan.rayZ] at hmul
    have hnn:(0:ℤ)≤(a:ℤ)*((F.ray j.castSucc).1:ℤ) +
      (b:ℤ)*((F.ray j.castSucc).2:ℤ):=by positivity
    have hn0:(0:ℤ)<(n:ℤ):=by omega
    nlinarith
   have hp2_pos:0<F.pair ((a:ℤ),(b:ℤ)) j.succ:=by
    have hmul:=F.mul_pair hm_lat j.succ
    dsimp only[dot2,HJFan.rayZ] at hmul
    have hpos:(0:ℤ)<(a:ℤ)*(w.1:ℤ)+(b:ℤ)*(w.2:ℤ):=by
     have hw1z:(1:ℤ)≤(w.1:ℤ):=by omega
     have hw2z:(1:ℤ)≤(w.2:ℤ):=by omega
     have habz:(1:ℤ)≤(a:ℤ)+(b:ℤ):=by omega
     nlinarith
    have hn0:(0:ℤ)<(n:ℤ):=by omega
    nlinarith
   let k₁:ℕ:=(F.pair ((a:ℤ),(b:ℤ)) j.castSucc).toNat
   let k₂:ℕ:=(F.pair ((a:ℤ),(b:ℤ)) j.succ-1).toNat
   refine⟨xj^k₁*yj^k₂, ?_⟩
   apply Subtype.ext
   change algebraMap (PowerSeries (PowerSeries C)) _ z.1 =
    zmono2 C (F.dualY j)*(zmono2 C (F.dualX j)^k₁*zmono2 C (F.dualY j)^k₂)
   rw[hz_eq, ←zmono2_natCast,hexp,
    zmono2_add C (F.pair ((a:ℤ),(b:ℤ)) j.castSucc*(F.dualX j).1,
     F.pair ((a:ℤ),(b:ℤ)) j.castSucc*(F.dualX j).2)
     (F.pair ((a:ℤ),(b:ℤ)) j.succ*(F.dualY j).1,
     F.pair ((a:ℤ),(b:ℤ)) j.succ*(F.dualY j).2),
    zmono2_smul,zmono2_smul]
   have hk1:F.pair ((a:ℤ),(b:ℤ)) j.castSucc=(k₁:ℤ):=by omega
   have hk2:F.pair ((a:ℤ),(b:ℤ)) j.succ=1+(k₂:ℤ):=by omega
   rw[hk1,hk2,zpow_natCast,zpow_add₀ (by
    have hu:algebraMap (PowerSeries (PowerSeries C))
      (FractionRing (PowerSeries (PowerSeries C)))
      (PowerSeries.C (PowerSeries.X:PowerSeries C))≠0:=by
     refine(map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr ?_
     intro h0;have:=congr_arg (PowerSeries.constantCoeff (R:=PowerSeries C)) h0;simp at this
    have hv:algebraMap (PowerSeries (PowerSeries C))
      (FractionRing (PowerSeries (PowerSeries C)))
      (PowerSeries.X:PowerSeries (PowerSeries C))≠0:=
     (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr PowerSeries.X_ne_zero
    exact mul_ne_zero (zpow_ne_zero _ hu) (zpow_ne_zero _ hv)),zpow_one,zpow_natCast]
   ring
  exact hle hmem
 have hφ_surj:Function.Surjective φ:=by
  intro q
  obtain⟨z,rfl⟩:=Ideal.Quotient.mk_surjective q

  suffices ∀(v:FractionRing (PowerSeries (PowerSeries C)))
    (hv:v∈hjChart C F j), ∃P:Polynomial C,φ P=mk ⟨v,hv⟩ by
   exact this z.1 z.2
  intro v hv
  induction hv using Algebra.adjoin_induction with
  | mem x hx=>
   rcases hx with ⟨f,hf,rfl⟩ | (rfl | rfl)
   · let c:C:=PowerSeries.coeff 0 (PowerSeries.coeff 0 f)
     let f₀:CyclicQuotientRing C n q:=
      ⟨f,hf⟩-algebraMap C (CyclicQuotientRing C n q) c
     have hf₀_max:f₀∈IsLocalRing.maximalIdeal (CyclicQuotientRing C n q):=by
      rw[CyclicQuotientRing.mem_maximalIdeal_iff]
      change PowerSeries.coeff 0 (PowerSeries.coeff 0
       (f-algebraMap C (PowerSeries (PowerSeries C)) c))=0
      have hmap:algebraMap C (PowerSeries (PowerSeries C)) c =
        PowerSeries.C (PowerSeries.C c):=by
       simp[PowerSeries.algebraMap_apply,PowerSeries.C_eq_algebraMap]
      rw[hmap,map_sub,map_sub]
      simp[c]
     have hdiff:(⟨algebraMap (PowerSeries (PowerSeries C)) _ f,
       Algebra.subset_adjoin (Or.inl ⟨f,hf,rfl⟩)⟩:R) -
       algebraMap C R c∈Ideal.span ({yj}:Set R):=by
      have h1:=hm_in_span f₀ hf₀_max
      convert h1 using 1
      apply Subtype.ext
      change algebraMap (PowerSeries (PowerSeries C)) _ f -
       algebraMap C (FractionRing (PowerSeries (PowerSeries C))) c =
       algebraMap (PowerSeries (PowerSeries C)) _
        (f-algebraMap C (PowerSeries (PowerSeries C)) c)
      rw[map_sub, ←IsScalarTower.algebraMap_apply]
     refine⟨Polynomial.C c, ?_⟩
     simp only[φ,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,
      Polynomial.aeval_C]
     symm
     exact(Ideal.Quotient.eq (I:=Ideal.span ({yj}:Set R))).mpr hdiff
   · exact⟨Polynomial.X,by simp[φ,xj]⟩
   · refine⟨0, ?_⟩
     rw[map_zero]
     symm
     exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  | algebraMap c=>
   exact⟨Polynomial.C c,by
    simp only[φ,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,
     Polynomial.aeval_C];rfl⟩
  | add x y hx hy ihx ihy=>
   obtain⟨P₁,hP₁⟩:=ihx;obtain⟨P₂,hP₂⟩:=ihy
   refine⟨P₁+P₂, ?_⟩
   rw[map_add,hP₁,hP₂, ←map_add];rfl
  | mul x y hx hy ihx ihy=>
   obtain⟨P₁,hP₁⟩:=ihx;obtain⟨P₂,hP₂⟩:=ihy
   refine⟨P₁*P₂, ?_⟩
   rw[map_mul,hP₁,hP₂, ←map_mul];rfl

 have hR_le_val:hjChart C F j≤weightedValSubalgebra C w hw1 hw2:=by
  rw[hjChart,Algebra.adjoin_le_iff]
  rintro z (⟨f,_,rfl⟩ | (rfl | rfl))
  · change ∃f' g':PowerSeries (PowerSeries C),g'≠0 ∧
     algebraMap (PowerSeries (PowerSeries C)) _ f =
      algebraMap (PowerSeries (PowerSeries C)) _ f'/algebraMap (PowerSeries (PowerSeries C)) _ g' ∧
     (f'=0∨weightedOrd w g'≤weightedOrd w f')
    refine⟨f,1,one_ne_zero,by simp, ?_⟩
    by_cases hf:f=0
    · exact Or.inl hf
    · right
      have h1:weightedOrd w (1:PowerSeries (PowerSeries C))=0:=by
       apply le_antisymm
       · simpa using weightedOrd_le_of_coeff_ne_zero w (by simp:
          PowerSeries.coeff 0 (PowerSeries.coeff 0 (1:PowerSeries (PowerSeries C)))≠0)
       · exact Nat.zero_le _
      omega
  · apply zmono2_mem_weightedValSubalgebra C w hw1 hw2
    have hmp:=F.mul_pair (F.dualX_mem j) j.succ
    rw[F.pair_dualX_right hn j,mul_zero] at hmp
    change 0=(F.dualX j).1*(w.1:ℤ)+(F.dualX j).2*(w.2:ℤ) at hmp
    linarith
  · apply zmono2_mem_weightedValSubalgebra C w hw1 hw2
    have hmp:=F.mul_pair (F.dualY_mem j) j.succ
    rw[F.pair_dualY_right hn j,mul_one] at hmp
    change (n:ℤ)=(F.dualY j).1*(w.1:ℤ)+(F.dualY j).2*(w.2:ℤ) at hmp
    omega
 have hyj_pos:HasPosWeightedVal C w yj.1:=by
  apply zmono2_hasPosWeightedVal C w
  have hmp:=F.mul_pair (F.dualY_mem j) j.succ
  rw[F.pair_dualY_right hn j,mul_one] at hmp
  change (n:ℤ)=(F.dualY j).1*(w.1:ℤ)+(F.dualY j).2*(w.2:ℤ) at hmp
  omega
 have hφ_inj:Function.Injective φ:=by
  rw[injective_iff_map_eq_zero]
  intro P hP
  by_contra hP0
  simp only[φ,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,
   mk,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton] at hP
  obtain⟨r,hr⟩:=hP
  have hval_pos:HasPosWeightedVal C w ((Polynomial.aeval xj P:R).1):=by
   have heq:(Polynomial.aeval xj P:R).1=yj.1*r.1:=congr_arg Subtype.val hr
   rw[heq]
   exact hasPosWeightedVal_mul_of_mem C w hw1 hw2 hyj_pos (hR_le_val r.2)
  rcases hval_pos with ⟨f,g,hg0,hfg_eq,hord_lt⟩


  let D:ℕ:=P.natDegree
  let S:PowerSeries (PowerSeries C):=
   ∑d∈Finset.range (D+1),
    PowerSeries.C (PowerSeries.C (P.coeff d))*mono2 C ((D-d)*w.2) (d*w.1)
  have hS_eq:algebraMap (PowerSeries (PowerSeries C)) _ (mono2 C (D*w.2) 0) *
    (Polynomial.aeval xj P:R).1 =
    algebraMap (PowerSeries (PowerSeries C)) _ S:=by

   have haeval_val:(Polynomial.aeval xj P:R).1 =
     ∑d∈Finset.range (D+1),
      algebraMap C (FractionRing (PowerSeries (PowerSeries C))) (P.coeff d) *
       (zmono2 C (F.dualX j))^d:=by
    have h1:Polynomial.aeval xj P =
      ∑d∈Finset.range (D+1),
       algebraMap C R (P.coeff d)*xj^d:=by
     rw[Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self D)]
     refine Finset.sum_congr rfl fun d _=>by rw[Algebra.smul_def]
    rw[h1]
    change (hjChart C F j).val (∑d∈Finset.range (D+1),algebraMap C R (P.coeff d)*xj^d)=_
    rw[map_sum]
    refine Finset.sum_congr rfl fun d _=>rfl
   rw[haeval_val,Finset.mul_sum,map_sum]
   refine Finset.sum_congr rfl fun d hd=> ?_
   have hd_le:d≤D:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
   rw[map_mul]
   have hC_map:algebraMap (PowerSeries (PowerSeries C))
     (FractionRing (PowerSeries (PowerSeries C))) (PowerSeries.C (PowerSeries.C (P.coeff d))) =
     algebraMap C (FractionRing (PowerSeries (PowerSeries C))) (P.coeff d):=by
    have hc:PowerSeries.C (PowerSeries.C (P.coeff d)) =
      algebraMap C (PowerSeries (PowerSeries C)) (P.coeff d):=by
     simp[PowerSeries.algebraMap_apply,PowerSeries.C_eq_algebraMap]
    rw[hc, ←IsScalarTower.algebraMap_apply]
   rw[hC_map]
   rw[←mul_assoc,mul_comm (algebraMap (PowerSeries (PowerSeries C)) _ (mono2 C (D*w.2) 0)),
    mul_assoc]
   congr 1
   rw[←zmono2_natCast, ←zmono2_natCast, ←zpow_natCast, ←zmono2_smul, ←zmono2_add]
   congr 1
   dsimp only[HJFan.dualX]
   ext
   · change ((D*w.2:ℕ):ℤ)+(d:ℤ) * -((w.2:ℕ):ℤ)=(((D-d)*w.2:ℕ):ℤ)
     rw[Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hd_le];ring
   · change (0:ℤ)+(d:ℤ)*((w.1:ℕ):ℤ)=((d*w.1:ℕ):ℤ)
     push_cast;ring
  have hS_coeff:PowerSeries.coeff 0 (PowerSeries.coeff (D*w.1) S)=P.leadingCoeff:=by
   simp only[S,map_sum]
   rw[Finset.sum_eq_single D]
   · rw[Nat.sub_self,zero_mul]
     rw[PowerSeries.coeff_C_mul,PowerSeries.coeff_C_mul,coeff_mono2_eq]
     simp only[and_self, ↓reduceIte,mul_one];rfl
   · intro d hd hdne
     have hd_lt:d<D:=by have:=Finset.mem_range.mp hd;omega
     rw[PowerSeries.coeff_C_mul,PowerSeries.coeff_C_mul,coeff_mono2_eq]
     have hne_b:D*w.1≠d*w.1:=by nlinarith
     simp[hne_b]
   · intro hnot;exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self D)) hnot
  have hS_ne0:S≠0:=by
   intro h0
   have h:=congr_arg (fun s=>PowerSeries.coeff 0 (PowerSeries.coeff (D*w.1) s)) h0
   rw[hS_coeff,map_zero,map_zero] at h
   exact(Polynomial.leadingCoeff_ne_zero.mpr hP0) h
  have hS_ord:weightedOrd w S≤D*w.1*w.2:=by
   have hle:=weightedOrd_le_of_coeff_ne_zero w
    (by rw[hS_coeff];exact Polynomial.leadingCoeff_ne_zero.mpr hP0)
   simpa[mul_assoc,mul_comm] using hle

  have hSg_eq:S*g=mono2 C (D*w.2) 0*f:=by
   apply IsFractionRing.injective (PowerSeries (PowerSeries C))
    (FractionRing (PowerSeries (PowerSeries C)))
   rw[map_mul,map_mul, ←hS_eq,hfg_eq]
   have hg':algebraMap (PowerSeries (PowerSeries C))
     (FractionRing (PowerSeries (PowerSeries C))) g≠0:=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hg0
   field_simp [hg']
  rcases hord_lt with rfl | hord_lt
  · rw[mul_zero] at hSg_eq
    exact(mul_ne_zero hS_ne0 hg0) hSg_eq
  · have hf0:f≠0:=by
     intro hf0
     rw[hf0,mul_zero] at hSg_eq
     exact(mul_ne_zero hS_ne0 hg0) hSg_eq
    have hord_eq:=congr_arg (weightedOrd w) hSg_eq
    rw[weightedOrd_mul (by omega:1≤w.1) (by omega:1≤w.2) hS_ne0 hg0,
     weightedOrd_mul (by omega:1≤w.1) (by omega:1≤w.2) (mono2_ne_zero C (D*w.2) 0) hf0,
     weightedOrd_mono2] at hord_eq
    simp only[zero_mul,add_zero] at hord_eq
    have hmul_eq:D*w.2*w.1=D*w.1*w.2:=by ring
    omega
 exact⟨(RingEquiv.ofBijective φ ⟨hφ_inj,hφ_surj⟩).symm⟩
theorem hjChart_quotient_x_equiv_poly(C:Type*)[Field C]{n q:ℕ}(F:HJFan n q)
  (hn:0<n)(j:Fin (F.r+1))(hj0:0<j.1):
  Nonempty ((hjChart C F j ⧸
   Ideal.span ({(⟨zmono2 C (F.dualX j),Algebra.subset_adjoin (Or.inr (by simp))⟩:
    hjChart C F j)}:Set (hjChart C F j))) ≃+* Polynomial C):=by
 let R:=hjChart C F j
 let xj:R:=⟨zmono2 C (F.dualX j),Algebra.subset_adjoin (Or.inr (by simp))⟩
 let yj:R:=⟨zmono2 C (F.dualY j),Algebra.subset_adjoin (Or.inr (by simp))⟩
 let w:ℕ×ℕ:=F.ray j.castSucc
 have hw1:0<w.1:=F.ray_fst_pos_of_pos j.castSucc (by simp[hj0])
 have hw2:0<w.2:=F.ray_snd_pos_of_lt j.castSucc (by simp;have:=j.isLt;omega)
 let mk:R →+* R ⧸ Ideal.span ({xj}:Set R):=Ideal.Quotient.mk (Ideal.span ({xj}:Set R))
 let φ:Polynomial C →+* R ⧸ Ideal.span ({xj}:Set R):=
  mk.comp (Polynomial.aeval yj).toRingHom
 have hm_in_span:∀f:CyclicQuotientRing C n q,
   f∈IsLocalRing.maximalIdeal (CyclicQuotientRing C n q) →
   (⟨algebraMap (PowerSeries (PowerSeries C)) _ f.1,
    Algebra.subset_adjoin (Or.inl ⟨f.1,f.2,rfl⟩)⟩:R)∈Ideal.span ({xj}:Set R):=by
  let ιR:CyclicQuotientRing C n q →+* R:=
   { toFun:=fun x=>⟨algebraMap (PowerSeries (PowerSeries C)) _ x.1,
      Algebra.subset_adjoin (Or.inl ⟨x.1,x.2,rfl⟩)⟩
     map_one':=by apply Subtype.ext;exact map_one _
     map_mul':=fun x y=>by apply Subtype.ext;exact map_mul _ _ _
     map_zero':=by apply Subtype.ext;exact map_zero _
     map_add':=fun x y=>by apply Subtype.ext;exact map_add _ _ _ }
  intro f hf
  have hmem:=CyclicQuotientRing.maximalIdeal_le_span_monomials C n q hn hf
  have hle:Ideal.span { z:CyclicQuotientRing C n q |
     ∃a b:ℕ,0<a+b∧n∣a+q*b∧z.1=mono2 C a b } ≤
    (Ideal.span ({xj}:Set R)).comap ιR:=by
   rw[Ideal.span_le]
   rintro z ⟨a,b,hab_pos,hab_dvd,hz_eq⟩
   change z∈(Ideal.span ({xj}:Set R)).comap ιR
   rw[Ideal.mem_comap,Ideal.mem_span_singleton]
   have hm_lat:HJFan.InDualLattice n q ((a:ℤ),(b:ℤ)):=by
    obtain⟨t,ht⟩:=hab_dvd
    exact⟨(t:ℤ),by dsimp;exact_mod_cast ht⟩
   have hexp:=F.expand_in_chart hn hm_lat j
   have hp1_pos:0<F.pair ((a:ℤ),(b:ℤ)) j.castSucc:=by
    have hmul:=F.mul_pair hm_lat j.castSucc
    dsimp only[dot2,HJFan.rayZ] at hmul
    have hpos:(0:ℤ)<(a:ℤ)*(w.1:ℤ)+(b:ℤ)*(w.2:ℤ):=by
     have hw1z:(1:ℤ)≤(w.1:ℤ):=by omega
     have hw2z:(1:ℤ)≤(w.2:ℤ):=by omega
     have habz:(1:ℤ)≤(a:ℤ)+(b:ℤ):=by omega
     nlinarith
    have hn0:(0:ℤ)<(n:ℤ):=by omega
    nlinarith
   have hp2_nn:0≤F.pair ((a:ℤ),(b:ℤ)) j.succ:=by
    have hmul:=F.mul_pair hm_lat j.succ
    dsimp only[dot2,HJFan.rayZ] at hmul
    have hnn:(0:ℤ)≤(a:ℤ)*((F.ray j.succ).1:ℤ) +
      (b:ℤ)*((F.ray j.succ).2:ℤ):=by positivity
    have hn0:(0:ℤ)<(n:ℤ):=by omega
    nlinarith
   let k₁:ℕ:=(F.pair ((a:ℤ),(b:ℤ)) j.castSucc-1).toNat
   let k₂:ℕ:=(F.pair ((a:ℤ),(b:ℤ)) j.succ).toNat
   refine⟨xj^k₁*yj^k₂, ?_⟩
   apply Subtype.ext
   change algebraMap (PowerSeries (PowerSeries C)) _ z.1 =
    zmono2 C (F.dualX j)*(zmono2 C (F.dualX j)^k₁*zmono2 C (F.dualY j)^k₂)
   rw[hz_eq, ←zmono2_natCast,hexp,
    zmono2_add C (F.pair ((a:ℤ),(b:ℤ)) j.castSucc*(F.dualX j).1,
     F.pair ((a:ℤ),(b:ℤ)) j.castSucc*(F.dualX j).2)
     (F.pair ((a:ℤ),(b:ℤ)) j.succ*(F.dualY j).1,
     F.pair ((a:ℤ),(b:ℤ)) j.succ*(F.dualY j).2),
    zmono2_smul,zmono2_smul]
   have hk1:F.pair ((a:ℤ),(b:ℤ)) j.castSucc=1+(k₁:ℤ):=by omega
   have hk2:F.pair ((a:ℤ),(b:ℤ)) j.succ=(k₂:ℤ):=by omega
   rw[hk1,hk2,zpow_natCast,zpow_add₀ (by
    have hu:algebraMap (PowerSeries (PowerSeries C))
      (FractionRing (PowerSeries (PowerSeries C)))
      (PowerSeries.C (PowerSeries.X:PowerSeries C))≠0:=by
     refine(map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr ?_
     intro h0;have:=congr_arg (PowerSeries.constantCoeff (R:=PowerSeries C)) h0;simp at this
    have hv:algebraMap (PowerSeries (PowerSeries C))
      (FractionRing (PowerSeries (PowerSeries C)))
      (PowerSeries.X:PowerSeries (PowerSeries C))≠0:=
     (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr PowerSeries.X_ne_zero
    exact mul_ne_zero (zpow_ne_zero _ hu) (zpow_ne_zero _ hv)),zpow_one,zpow_natCast]
   ring
  exact hle hmem
 have hφ_surj:Function.Surjective φ:=by
  intro q
  obtain⟨z,rfl⟩:=Ideal.Quotient.mk_surjective q
  suffices ∀(v:FractionRing (PowerSeries (PowerSeries C)))
    (hv:v∈hjChart C F j), ∃P:Polynomial C,φ P=mk ⟨v,hv⟩ by
   exact this z.1 z.2
  intro v hv
  induction hv using Algebra.adjoin_induction with
  | mem x hx=>
   rcases hx with ⟨f,hf,rfl⟩ | (rfl | rfl)
   · let c:C:=PowerSeries.coeff 0 (PowerSeries.coeff 0 f)
     let f₀:CyclicQuotientRing C n q:=
      ⟨f,hf⟩-algebraMap C (CyclicQuotientRing C n q) c
     have hf₀_max:f₀∈IsLocalRing.maximalIdeal (CyclicQuotientRing C n q):=by
      rw[CyclicQuotientRing.mem_maximalIdeal_iff]
      change PowerSeries.coeff 0 (PowerSeries.coeff 0
       (f-algebraMap C (PowerSeries (PowerSeries C)) c))=0
      have hmap:algebraMap C (PowerSeries (PowerSeries C)) c =
        PowerSeries.C (PowerSeries.C c):=by
       simp[PowerSeries.algebraMap_apply,PowerSeries.C_eq_algebraMap]
      rw[hmap,map_sub,map_sub]
      simp[c]
     have hdiff:(⟨algebraMap (PowerSeries (PowerSeries C)) _ f,
       Algebra.subset_adjoin (Or.inl ⟨f,hf,rfl⟩)⟩:R) -
       algebraMap C R c∈Ideal.span ({xj}:Set R):=by
      have h1:=hm_in_span f₀ hf₀_max
      convert h1 using 1
      apply Subtype.ext
      change algebraMap (PowerSeries (PowerSeries C)) _ f -
       algebraMap C (FractionRing (PowerSeries (PowerSeries C))) c =
       algebraMap (PowerSeries (PowerSeries C)) _
        (f-algebraMap C (PowerSeries (PowerSeries C)) c)
      rw[map_sub, ←IsScalarTower.algebraMap_apply]
     refine⟨Polynomial.C c, ?_⟩
     simp only[φ,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,
      Polynomial.aeval_C]
     symm
     exact(Ideal.Quotient.eq (I:=Ideal.span ({xj}:Set R))).mpr hdiff
   · refine⟨0, ?_⟩
     rw[map_zero]
     symm
     exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
   · exact⟨Polynomial.X,by simp[φ,yj]⟩
  | algebraMap c=>
   exact⟨Polynomial.C c,by
    simp only[φ,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,
     Polynomial.aeval_C];rfl⟩
  | add x y hx hy ihx ihy=>
   obtain⟨P₁,hP₁⟩:=ihx;obtain⟨P₂,hP₂⟩:=ihy
   refine⟨P₁+P₂, ?_⟩
   rw[map_add,hP₁,hP₂, ←map_add];rfl
  | mul x y hx hy ihx ihy=>
   obtain⟨P₁,hP₁⟩:=ihx;obtain⟨P₂,hP₂⟩:=ihy
   refine⟨P₁*P₂, ?_⟩
   rw[map_mul,hP₁,hP₂, ←map_mul];rfl
 have hR_le_val:hjChart C F j≤weightedValSubalgebra C w hw1 hw2:=by
  rw[hjChart,Algebra.adjoin_le_iff]
  rintro z (⟨f,_,rfl⟩ | (rfl | rfl))
  · change ∃f' g':PowerSeries (PowerSeries C),g'≠0 ∧
     algebraMap (PowerSeries (PowerSeries C)) _ f =
      algebraMap (PowerSeries (PowerSeries C)) _ f'/algebraMap (PowerSeries (PowerSeries C)) _ g' ∧
     (f'=0∨weightedOrd w g'≤weightedOrd w f')
    refine⟨f,1,one_ne_zero,by simp, ?_⟩
    by_cases hf:f=0
    · exact Or.inl hf
    · right
      have h1:weightedOrd w (1:PowerSeries (PowerSeries C))=0:=by
       apply le_antisymm
       · simpa using weightedOrd_le_of_coeff_ne_zero w (by simp:
          PowerSeries.coeff 0 (PowerSeries.coeff 0 (1:PowerSeries (PowerSeries C)))≠0)
       · exact Nat.zero_le _
      omega
  · apply zmono2_mem_weightedValSubalgebra C w hw1 hw2
    have hmp:=F.mul_pair (F.dualX_mem j) j.castSucc
    rw[F.pair_dualX_left hn j,mul_one] at hmp
    change (n:ℤ)=(F.dualX j).1*(w.1:ℤ)+(F.dualX j).2*(w.2:ℤ) at hmp
    omega
  · apply zmono2_mem_weightedValSubalgebra C w hw1 hw2
    have hmp:=F.mul_pair (F.dualY_mem j) j.castSucc
    rw[F.pair_dualY_left hn j,mul_zero] at hmp
    change 0=(F.dualY j).1*(w.1:ℤ)+(F.dualY j).2*(w.2:ℤ) at hmp
    linarith
 have hxj_pos:HasPosWeightedVal C w xj.1:=by
  apply zmono2_hasPosWeightedVal C w
  have hmp:=F.mul_pair (F.dualX_mem j) j.castSucc
  rw[F.pair_dualX_left hn j,mul_one] at hmp
  change (n:ℤ)=(F.dualX j).1*(w.1:ℤ)+(F.dualX j).2*(w.2:ℤ) at hmp
  omega
 have hφ_inj:Function.Injective φ:=by
  rw[injective_iff_map_eq_zero]
  intro P hP
  by_contra hP0
  simp only[φ,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,
   mk,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton] at hP
  obtain⟨r,hr⟩:=hP
  have hval_pos:HasPosWeightedVal C w ((Polynomial.aeval yj P:R).1):=by
   have heq:(Polynomial.aeval yj P:R).1=xj.1*r.1:=congr_arg Subtype.val hr
   rw[heq]
   exact hasPosWeightedVal_mul_of_mem C w hw1 hw2 hxj_pos (hR_le_val r.2)
  rcases hval_pos with ⟨f,g,hg0,hfg_eq,hord_lt⟩
  let D:ℕ:=P.natDegree
  let S:PowerSeries (PowerSeries C):=
   ∑d∈Finset.range (D+1),
    PowerSeries.C (PowerSeries.C (P.coeff d))*mono2 C (d*w.2) ((D-d)*w.1)
  have hS_eq:algebraMap (PowerSeries (PowerSeries C)) _ (mono2 C 0 (D*w.1)) *
    (Polynomial.aeval yj P:R).1 =
    algebraMap (PowerSeries (PowerSeries C)) _ S:=by
   have haeval_val:(Polynomial.aeval yj P:R).1 =
     ∑d∈Finset.range (D+1),
      algebraMap C (FractionRing (PowerSeries (PowerSeries C))) (P.coeff d) *
       (zmono2 C (F.dualY j))^d:=by
    have h1:Polynomial.aeval yj P =
      ∑d∈Finset.range (D+1),
       algebraMap C R (P.coeff d)*yj^d:=by
     rw[Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self D)]
     refine Finset.sum_congr rfl fun d _=>by rw[Algebra.smul_def]
    rw[h1]
    change (hjChart C F j).val (∑d∈Finset.range (D+1),algebraMap C R (P.coeff d)*yj^d)=_
    rw[map_sum]
    refine Finset.sum_congr rfl fun d _=>rfl
   rw[haeval_val,Finset.mul_sum,map_sum]
   refine Finset.sum_congr rfl fun d hd=> ?_
   have hd_le:d≤D:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
   rw[map_mul]
   have hC_map:algebraMap (PowerSeries (PowerSeries C))
     (FractionRing (PowerSeries (PowerSeries C))) (PowerSeries.C (PowerSeries.C (P.coeff d))) =
     algebraMap C (FractionRing (PowerSeries (PowerSeries C))) (P.coeff d):=by
    have hc:PowerSeries.C (PowerSeries.C (P.coeff d)) =
      algebraMap C (PowerSeries (PowerSeries C)) (P.coeff d):=by
     simp[PowerSeries.algebraMap_apply,PowerSeries.C_eq_algebraMap]
    rw[hc, ←IsScalarTower.algebraMap_apply]
   rw[hC_map]
   rw[←mul_assoc,mul_comm (algebraMap (PowerSeries (PowerSeries C)) _ (mono2 C 0 (D*w.1))),
    mul_assoc]
   congr 1
   rw[←zmono2_natCast, ←zmono2_natCast, ←zpow_natCast, ←zmono2_smul, ←zmono2_add]
   congr 1
   dsimp only[HJFan.dualY]
   ext
   · change (0:ℤ)+(d:ℤ)*((w.2:ℕ):ℤ)=((d*w.2:ℕ):ℤ)
     push_cast;ring
   · change ((D*w.1:ℕ):ℤ)+(d:ℤ) * -((w.1:ℕ):ℤ)=(((D-d)*w.1:ℕ):ℤ)
     rw[Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hd_le];ring
  have hS_coeff:PowerSeries.coeff (D*w.2) (PowerSeries.coeff 0 S)=P.leadingCoeff:=by
   simp only[S,map_sum]
   rw[Finset.sum_eq_single D]
   · rw[Nat.sub_self,zero_mul]
     rw[PowerSeries.coeff_C_mul,PowerSeries.coeff_C_mul,coeff_mono2_eq]
     simp only[and_self, ↓reduceIte,mul_one];rfl
   · intro d hd hdne
     have hd_lt:d<D:=by have:=Finset.mem_range.mp hd;omega
     rw[PowerSeries.coeff_C_mul,PowerSeries.coeff_C_mul,coeff_mono2_eq]
     have hne_a:D*w.2≠d*w.2:=by nlinarith
     simp[hne_a]
   · intro hnot;exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self D)) hnot
  have hS_ne0:S≠0:=by
   intro h0
   have h:=congr_arg (fun s=>PowerSeries.coeff (D*w.2) (PowerSeries.coeff 0 s)) h0
   rw[hS_coeff,map_zero,map_zero] at h
   exact(Polynomial.leadingCoeff_ne_zero.mpr hP0) h
  have hS_ord:weightedOrd w S≤D*w.1*w.2:=by
   have hle:=weightedOrd_le_of_coeff_ne_zero w
    (by rw[hS_coeff];exact Polynomial.leadingCoeff_ne_zero.mpr hP0)
   calc weightedOrd w S≤(D*w.2)*w.1+0*w.2:=hle
    _=D*w.1*w.2:=by ring
  have hSg_eq:S*g=mono2 C 0 (D*w.1)*f:=by
   apply IsFractionRing.injective (PowerSeries (PowerSeries C))
    (FractionRing (PowerSeries (PowerSeries C)))
   rw[map_mul,map_mul, ←hS_eq,hfg_eq]
   have hg':algebraMap (PowerSeries (PowerSeries C))
     (FractionRing (PowerSeries (PowerSeries C))) g≠0:=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hg0
   field_simp [hg']
  rcases hord_lt with rfl | hord_lt
  · rw[mul_zero] at hSg_eq
    exact(mul_ne_zero hS_ne0 hg0) hSg_eq
  · have hf0:f≠0:=by
     intro hf0
     rw[hf0,mul_zero] at hSg_eq
     exact(mul_ne_zero hS_ne0 hg0) hSg_eq
    have hord_eq:=congr_arg (weightedOrd w) hSg_eq
    rw[weightedOrd_mul (by omega:1≤w.1) (by omega:1≤w.2) hS_ne0 hg0,
     weightedOrd_mul (by omega:1≤w.1) (by omega:1≤w.2) (mono2_ne_zero C 0 (D*w.1)) hf0,
     weightedOrd_mono2] at hord_eq
    simp only[zero_mul,zero_add] at hord_eq
    omega
 exact⟨(RingEquiv.ofBijective φ ⟨hφ_inj,hφ_surj⟩).symm⟩
theorem hjChart_isSmoothLocal2D_over_maximalIdeal(C:Type*)[Field C]{n q:ℕ}
  (F:HJFan n q)(hn:0<n)(j:Fin (F.r+1))
  (Q:Ideal (hjChart C F j))[Q.IsMaximal]
  (hover:∀f:CyclicQuotientRing C n q,
   f∈IsLocalRing.maximalIdeal (CyclicQuotientRing C n q) →
   (⟨algebraMap (PowerSeries (PowerSeries C)) _ f.1,
    Algebra.subset_adjoin (Or.inl ⟨f.1,f.2,rfl⟩)⟩:hjChart C F j)∈Q):
  LocalSurface2D7000.IsSmoothLocal2D (Localization.AtPrime Q):=by
 have:IsNoetherianRing (hjChart C F j):=hjChart_isNoetherianRing C F hn j
 let xj:hjChart C F j:=⟨zmono2 C (F.dualX j),Algebra.subset_adjoin (Or.inr (by simp))⟩
 let yj:hjChart C F j:=⟨zmono2 C (F.dualY j),Algebra.subset_adjoin (Or.inr (by simp))⟩
 have hzmono_ne:∀m:ℤ×ℤ,zmono2 C m≠0:=fun m=>by
  have hu:algebraMap (PowerSeries (PowerSeries C))
    (FractionRing (PowerSeries (PowerSeries C)))
    (PowerSeries.C (PowerSeries.X:PowerSeries C))≠0:=by
   refine(map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr ?_
   intro h0;have:=congr_arg (PowerSeries.constantCoeff (R:=PowerSeries C)) h0;simp at this
  have hv:algebraMap (PowerSeries (PowerSeries C))
    (FractionRing (PowerSeries (PowerSeries C)))
    (PowerSeries.X:PowerSeries (PowerSeries C))≠0:=
   (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr PowerSeries.X_ne_zero
  exact mul_ne_zero (zpow_ne_zero _ hu) (zpow_ne_zero _ hv)
 have hxj_ne:xj≠0:=fun h=>hzmono_ne (F.dualX j) (congr_arg Subtype.val h)
 have hyj_ne:yj≠0:=fun h=>hzmono_ne (F.dualY j) (congr_arg Subtype.val h)
 have hun_Q:xj^(F.ray j.castSucc).1*yj^(F.ray j.succ).1∈Q:=by
  have hmem:=hover ⟨mono2 C n 0,mono2_mem_cyclicQuotientRing (by simp)⟩
   ((CyclicQuotientRing.mem_maximalIdeal_iff C n q _).mpr (by
    change PowerSeries.coeff 0 (PowerSeries.coeff 0 (mono2 C n 0))=0
    rw[coeff_mono2_eq];simp[show(0:ℕ)≠n by omega]))
  convert hmem using 1
  apply Subtype.ext
  change zmono2 C (F.dualX j)^(F.ray j.castSucc).1 *
    zmono2 C (F.dualY j)^(F.ray j.succ).1 =
   algebraMap (PowerSeries (PowerSeries C)) _ (mono2 C n 0)
  rw[←zmono2_natCast]
  simp only[Nat.cast_zero]
  have hm:HJFan.InDualLattice n q ((n:ℤ),0):=⟨1,by ring⟩
  have hexp:=F.expand_in_chart hn hm j
  have hp1:F.pair ((n:ℤ),0) j.castSucc=((F.ray j.castSucc).1:ℤ):=by
   apply mul_left_cancel₀ (show(n:ℤ)≠0 by omega)
   rw[F.mul_pair hm j.castSucc]
   simp[dot2,HJFan.rayZ]
  have hp2:F.pair ((n:ℤ),0) j.succ=((F.ray j.succ).1:ℤ):=by
   apply mul_left_cancel₀ (show(n:ℤ)≠0 by omega)
   rw[F.mul_pair hm j.succ]
   simp[dot2,HJFan.rayZ]
  rw[hexp,hp1,hp2,
   zmono2_add C (((F.ray j.castSucc).1:ℤ)*(F.dualX j).1,
    ((F.ray j.castSucc).1:ℤ)*(F.dualX j).2)
    (((F.ray j.succ).1:ℤ)*(F.dualY j).1,
    ((F.ray j.succ).1:ℤ)*(F.dualY j).2),
   zmono2_smul,zmono2_smul,zpow_natCast,zpow_natCast]
 have hvn_Q:xj^(F.ray j.castSucc).2*yj^(F.ray j.succ).2∈Q:=by
  have hmem:=hover ⟨mono2 C 0 n,mono2_mem_cyclicQuotientRing (by simp)⟩
   ((CyclicQuotientRing.mem_maximalIdeal_iff C n q _).mpr (by
    change PowerSeries.coeff 0 (PowerSeries.coeff 0 (mono2 C 0 n))=0
    rw[coeff_mono2_eq];simp[show(0:ℕ)≠n by omega]))
  convert hmem using 1
  apply Subtype.ext
  change zmono2 C (F.dualX j)^(F.ray j.castSucc).2 *
    zmono2 C (F.dualY j)^(F.ray j.succ).2 =
   algebraMap (PowerSeries (PowerSeries C)) _ (mono2 C 0 n)
  rw[←zmono2_natCast]
  simp only[Nat.cast_zero]
  have hm:HJFan.InDualLattice n q (0,(n:ℤ)):=⟨(q:ℤ),by ring⟩
  have hexp:=F.expand_in_chart hn hm j
  have hp1:F.pair (0,(n:ℤ)) j.castSucc=((F.ray j.castSucc).2:ℤ):=by
   apply mul_left_cancel₀ (show(n:ℤ)≠0 by omega)
   rw[F.mul_pair hm j.castSucc]
   simp[dot2,HJFan.rayZ]
  have hp2:F.pair (0,(n:ℤ)) j.succ=((F.ray j.succ).2:ℤ):=by
   apply mul_left_cancel₀ (show(n:ℤ)≠0 by omega)
   rw[F.mul_pair hm j.succ]
   simp[dot2,HJFan.rayZ]
  rw[hexp,hp1,hp2,
   zmono2_add C (((F.ray j.castSucc).2:ℤ)*(F.dualX j).1,
    ((F.ray j.castSucc).2:ℤ)*(F.dualX j).2)
    (((F.ray j.succ).2:ℤ)*(F.dualY j).1,
    ((F.ray j.succ).2:ℤ)*(F.dualY j).2),
   zmono2_smul,zmono2_smul,zpow_natCast,zpow_natCast]
 by_cases hjr:j.1<F.r
 · by_cases hyQ:yj∈Q
   · obtain⟨e⟩:=hjChart_quotient_y_equiv_poly C F hn j hjr
     exact isSmoothLocal2D_atPrime_of_quotient_poly yj hyj_ne Q hyQ e
   · have hx_pow:xj^(F.ray j.castSucc).1∈Q:=by
      rcases Ideal.IsPrime.mem_or_mem inferInstance hun_Q with h1 | h2
      · exact h1
      · exact absurd (Ideal.IsPrime.mem_of_pow_mem inferInstance _ h2) hyQ
     have hj0:0<j.1:=by
      by_contra h0
      have h01:(F.ray j.castSucc).1=0:=by
       have hidx:j.castSucc=⟨0,by omega⟩:=Fin.ext (by change j.1=0;omega)
       rw[hidx,F.hray0]
      rw[h01,pow_zero] at hx_pow
      exact Ideal.IsPrime.ne_top inferInstance (Ideal.eq_top_of_isUnit_mem Q hx_pow isUnit_one)
     have hxQ:xj∈Q:=Ideal.IsPrime.mem_of_pow_mem inferInstance _ hx_pow
     obtain⟨e⟩:=hjChart_quotient_x_equiv_poly C F hn j hj0
     exact isSmoothLocal2D_atPrime_of_quotient_poly xj hxj_ne Q hxQ e
 · have hj_eq:j.1=F.r:=by omega
   have hj0:0<j.1:=by have:=F.hr_pos;omega
   have hr2:(F.ray j.succ).2=0:=by
    have:j.succ=⟨F.r+1,by omega⟩:=by ext;simp[hj_eq]
    rw[this,F.hray_last]
   rw[hr2,pow_zero,mul_one] at hvn_Q
   have hxQ:xj∈Q:=Ideal.IsPrime.mem_of_pow_mem inferInstance _ hvn_Q
   obtain⟨e⟩:=hjChart_quotient_x_equiv_poly C F hn j hj0
   exact isSmoothLocal2D_atPrime_of_quotient_poly xj hxj_ne Q hxQ e
noncomputable def hjBlowupChart(C:Type*)[Field C]{n q:ℕ}(F:HJFan n q)
  (idx:Fin (F.r+1)×Fin 3):
  Subalgebra C (FractionRing (PowerSeries (PowerSeries C))):=
 Algebra.adjoin C
  ((algebraMap (PowerSeries (PowerSeries C)) (FractionRing (PowerSeries (PowerSeries C))) ''
    (CyclicQuotientRing C n q:Set _)) ∪
   Set.range (fun idx':Fin (F.r+1)×Fin 3=>
    zmono2 C (hjBlowupExps F idx')*(zmono2 C (hjBlowupExps F idx))⁻¹))
noncomputable def ringEquiv_localization_of_away
  {R U:Type*} [CommRing R][CommRing U]
  (ι:R →+* U)(hι_inj:Function.Injective ι)
  (sR:R)(hs_unit:IsUnit (ι sR))
  (hsurj_pow:∀z:U, ∃(r:R)(k:ℕ),z*(ι sR)^k=ι r)
  (Q:Ideal U)[Q.IsPrime]:
  Localization.AtPrime (Q.comap ι) ≃+* Localization.AtPrime Q:=by
 let Q':Ideal R:=Q.comap ι
 have hQ'_prime:Q'.IsPrime:=Ideal.IsPrime.comap ι
 have hsR_not_Q':sR∉Q':=fun hmem=>
  Ideal.IsPrime.ne_top inferInstance (Ideal.eq_top_of_isUnit_mem Q hmem hs_unit)
 have hpc:Q'.primeCompl≤Q.primeCompl.comap ι:=fun _ hs=>hs
 let φ:Localization.AtPrime Q' →+* Localization.AtPrime Q:=
  IsLocalization.map (Localization.AtPrime Q) ι hpc
 have hsR_unit_loc:IsUnit (algebraMap R (Localization.AtPrime Q') sR):=
  IsLocalization.map_units (Localization.AtPrime Q') (⟨sR,hsR_not_Q'⟩:Q'.primeCompl)
 have hψ₀_exists:∃ψ₀:U →+* Localization.AtPrime Q',
   ∀r:R,ψ₀ (ι r)=algebraMap R (Localization.AtPrime Q') r:=by
  let:Algebra R U:=ι.toAlgebra
  have hloc_away:IsLocalization (Submonoid.powers sR) U:=by
   refine⟨?_, ?_, ?_⟩
   · rintro ⟨_,k,rfl⟩
     change IsUnit (ι (sR^k))
     rw[map_pow]
     exact hs_unit.pow k
   · intro z
     obtain⟨r,k,hrk⟩:=hsurj_pow z
     exact⟨⟨r,⟨sR^k,k,rfl⟩⟩,by change z*ι (sR^k)=ι r;rw[map_pow];exact hrk⟩
   · intro x y hxy
     refine⟨1, ?_⟩
     simp only[Submonoid.coe_one,one_mul]
     exact hι_inj hxy
  have hmap_u:∀y:Submonoid.powers sR,
    IsUnit (algebraMap R (Localization.AtPrime Q') y.1):=by
   rintro ⟨_,k,rfl⟩
   rw[map_pow]
   exact hsR_unit_loc.pow k
  exact⟨IsLocalization.lift (M:=Submonoid.powers sR) (S:=U) hmap_u,
   fun r=>IsLocalization.lift_eq hmap_u r⟩
 let ψ₀:U →+* Localization.AtPrime Q':=hψ₀_exists.choose
 have hψ₀:∀r:R,ψ₀ (ι r)=algebraMap R (Localization.AtPrime Q') r:=hψ₀_exists.choose_spec
 have hψ₀_units:∀t:Q.primeCompl,IsUnit (ψ₀ t.1):=by
  intro t
  obtain⟨r,k,hrk⟩:=hsurj_pow t.1
  have hr_not_Q':r∉Q':=by
   intro hrQ'
   have hmul:t.1*(ι sR)^k∈Q:=by rw[hrk];exact hrQ'
   rcases Ideal.IsPrime.mem_or_mem inferInstance hmul with htQ | hsQ
   · exact t.2 htQ
   · exact hsR_not_Q' (Ideal.IsPrime.mem_of_pow_mem (inferInstance:Q.IsPrime) _ hsQ)
  have hr_unit:IsUnit (algebraMap R (Localization.AtPrime Q') r):=
   IsLocalization.map_units (Localization.AtPrime Q') (⟨r,hr_not_Q'⟩:Q'.primeCompl)
  have hmul_eq:ψ₀ t.1*(algebraMap R (Localization.AtPrime Q') sR)^k =
    algebraMap R (Localization.AtPrime Q') r:=by
   rw[←hψ₀ sR, ←map_pow, ←map_mul,hrk,hψ₀ r]
  exact isUnit_of_mul_isUnit_left (hmul_eq ▸ hr_unit)
 let ψ:Localization.AtPrime Q →+* Localization.AtPrime Q':=
  IsLocalization.lift (M:=Q.primeCompl) (S:=Localization.AtPrime Q) hψ₀_units
 have hφ_eq:∀r:R,φ (algebraMap R (Localization.AtPrime Q') r) =
   algebraMap U (Localization.AtPrime Q) (ι r):=
  fun r=>IsLocalization.map_eq hpc r
 have hψφ:∀x,ψ (φ x)=x:=by
  intro x
  obtain⟨⟨r,t⟩,hx⟩:=IsLocalization.surj Q'.primeCompl x
  have ht_unit:IsUnit (algebraMap R (Localization.AtPrime Q') t.1):=
   IsLocalization.map_units (Localization.AtPrime Q') t
  have hcalc:ψ (φ x)*algebraMap R (Localization.AtPrime Q') t.1 =
    x*algebraMap R (Localization.AtPrime Q') t.1:=by
   have h1:=congr_arg (fun z=>ψ (φ z)) hx
   rw[map_mul,map_mul,hφ_eq,hφ_eq,IsLocalization.lift_eq,IsLocalization.lift_eq,
    hψ₀,hψ₀] at h1
   rw[h1,hx]
  exact ht_unit.mul_right_cancel hcalc
 have hφψ₀:∀w:U,φ (ψ₀ w)=algebraMap U (Localization.AtPrime Q) w:=by
  intro w
  obtain⟨r,k,hrk⟩:=hsurj_pow w
  have hsk_unit:IsUnit (algebraMap U (Localization.AtPrime Q) ((ι sR)^k)):=
   (hs_unit.pow k).map _
  apply hsk_unit.mul_right_cancel
  have h1:φ (ψ₀ (w*(ι sR)^k)) =
    φ (ψ₀ w)*algebraMap U (Localization.AtPrime Q) ((ι sR)^k):=by
   rw[map_mul,map_mul,map_pow,map_pow,hψ₀,hφ_eq, ←map_pow]
  rw[←h1,hrk,hψ₀,hφ_eq, ←hrk,map_mul]
 have hφψ:∀y,φ (ψ y)=y:=by
  intro y
  obtain⟨⟨z,t⟩,hy⟩:=IsLocalization.surj Q.primeCompl y
  have ht_unit:IsUnit (algebraMap U (Localization.AtPrime Q) t.1):=
   IsLocalization.map_units (Localization.AtPrime Q) t
  apply ht_unit.mul_right_cancel
  have h1:=congr_arg (fun w=>φ (ψ w)) hy
  rw[map_mul,map_mul,IsLocalization.lift_eq,IsLocalization.lift_eq,hφψ₀,hφψ₀] at h1
  rw[h1,hy]
 exact
  { toFun:=φ
    invFun:=ψ
    left_inv:=hψφ
    right_inv:=hφψ
    map_mul':=map_mul φ
    map_add':=map_add φ }
theorem blowupChart_isSmoothLocal2D_over_maximalIdeal(C:Type*)[Field C]{n q:ℕ}
  (F:HJFan n q)(hn:0<n)(idx:Fin (F.r+1)×Fin 3)
  (Q:Ideal (hjBlowupChart C F idx))[Q.IsMaximal]
  (hover:∀f:CyclicQuotientRing C n q,
   f∈IsLocalRing.maximalIdeal (CyclicQuotientRing C n q) →
   (⟨algebraMap (PowerSeries (PowerSeries C)) _ f.1,
    Algebra.subset_adjoin (Or.inl ⟨f.1,f.2,rfl⟩)⟩:hjBlowupChart C F idx)∈Q):
  LocalSurface2D7000.IsSmoothLocal2D (Localization.AtPrime Q):=by
 obtain⟨j,hUh_eq⟩:=blowupChart_eq_adjoin_inv_hjChart C F hn idx
 let s:FractionRing (PowerSeries (PowerSeries C)):=
  zmono2 C (hjBlowupExps F idx)*(zmono2 C (F.vertex j))⁻¹
 have hUh_eq':hjBlowupChart C F idx=Algebra.adjoin C ((hjChart C F j:Set _) ∪ {s⁻¹}):=hUh_eq
 have hs_mem_R:s∈hjChart C F j:=by
  rw[←blowupChart_vertex_eq_hjChart C F hn j]
  exact Algebra.subset_adjoin (Or.inr ⟨idx,rfl⟩)
 let sR:hjChart C F j:=⟨s,hs_mem_R⟩
 have hR_le:hjChart C F j≤hjBlowupChart C F idx:=by
  rw[hUh_eq']
  exact fun x hx=>Algebra.subset_adjoin (Or.inl hx)
 have hsinv_mem:s⁻¹∈hjBlowupChart C F idx:=by
  rw[hUh_eq']
  exact Algebra.subset_adjoin (Or.inr rfl)
 let ι:hjChart C F j →+* hjBlowupChart C F idx:=(Subalgebra.inclusion hR_le).toRingHom
 have hι_inj:Function.Injective ι:=fun _ _ h=>Subtype.ext (congr_arg (hjBlowupChart C F idx).val h)
 have hs_ne0:s≠0:=by
  have hz0:∀m:ℤ×ℤ,zmono2 C m≠0:=fun m=>by
   have hu:algebraMap (PowerSeries (PowerSeries C))
     (FractionRing (PowerSeries (PowerSeries C)))
     (PowerSeries.C (PowerSeries.X:PowerSeries C))≠0:=by
    refine(map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr ?_
    intro h0;have:=congr_arg (PowerSeries.constantCoeff (R:=PowerSeries C)) h0;simp at this
   have hv:algebraMap (PowerSeries (PowerSeries C))
     (FractionRing (PowerSeries (PowerSeries C)))
     (PowerSeries.X:PowerSeries (PowerSeries C))≠0:=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr PowerSeries.X_ne_zero
   exact mul_ne_zero (zpow_ne_zero _ hu) (zpow_ne_zero _ hv)
  exact mul_ne_zero (hz0 _) (inv_ne_zero (hz0 _))
 have hs_unit_Uh:IsUnit (ι sR):=by
  refine isUnit_iff_exists_inv.mpr ⟨⟨s⁻¹,hsinv_mem⟩, ?_⟩
  apply Subtype.ext
  exact mul_inv_cancel₀ hs_ne0
 have hsurj_pow:∀z:hjBlowupChart C F idx, ∃(r:hjChart C F j) (k:ℕ),z*(ι sR)^k=ι r:=by
  intro z
  have hz:z.1∈Algebra.adjoin C ((hjChart C F j:Set _) ∪ {s⁻¹}):=hUh_eq' ▸ z.2
  suffices ∀(w:FractionRing (PowerSeries (PowerSeries C)))
    (hw:w∈Algebra.adjoin C ((hjChart C F j:Set _) ∪ {s⁻¹})),
    ∃(r:hjChart C F j) (k:ℕ),w*s^k=r.1 by
   obtain⟨r,k,hrk⟩:=this z.1 hz
   refine⟨r,k, ?_⟩
   apply Subtype.ext
   exact hrk
  intro w hw
  induction hw using Algebra.adjoin_induction with
  | mem x hx=>
   rcases hx with hxR | rfl
   · exact⟨⟨x,hxR⟩,0,by simp⟩
   · exact⟨1,1,by simp[inv_mul_cancel₀ hs_ne0]⟩
  | algebraMap c=>
   exact⟨algebraMap C (hjChart C F j) c,0,by simp⟩
  | add x y _ _ ihx ihy=>
   obtain⟨r₁,k₁,h₁⟩:=ihx
   obtain⟨r₂,k₂,h₂⟩:=ihy
   refine⟨r₁*sR^k₂+r₂*sR^k₁,k₁+k₂, ?_⟩
   change (x+y)*s^(k₁+k₂)=r₁.1*s^k₂+r₂.1*s^k₁
   rw[add_mul,pow_add, ←mul_assoc,h₁,mul_comm (s^k₁), ←mul_assoc,h₂]
  | mul x y _ _ ihx ihy=>
   obtain⟨r₁,k₁,h₁⟩:=ihx
   obtain⟨r₂,k₂,h₂⟩:=ihy
   refine⟨r₁*r₂,k₁+k₂, ?_⟩
   change x*y*s^(k₁+k₂)=r₁.1*r₂.1
   rw[pow_add]
   calc x*y*(s^k₁*s^k₂)=(x*s^k₁)*(y*s^k₂):=by ring
    _=r₁.1*r₂.1:=by rw[h₁,h₂]
 let Q':Ideal (hjChart C F j):=Q.comap ι
 have hQ'_prime:Q'.IsPrime:=Ideal.IsPrime.comap ι
 have hsR_not_Q':sR∉Q':=by
  intro hmem
  exact(Ideal.IsMaximal.ne_top inferInstance) (Ideal.eq_top_of_isUnit_mem Q hmem hs_unit_Uh)
 have hover':∀f:CyclicQuotientRing C n q,
   f∈IsLocalRing.maximalIdeal (CyclicQuotientRing C n q) →
   (⟨algebraMap (PowerSeries (PowerSeries C)) _ f.1,
    Algebra.subset_adjoin (Or.inl ⟨f.1,f.2,rfl⟩)⟩:hjChart C F j)∈Q':=
  fun f hf=>hover f hf
 have hQ'_max:Q'.IsMaximal:=by
  let xj:hjChart C F j:=⟨zmono2 C (F.dualX j),Algebra.subset_adjoin (Or.inr (by simp))⟩
  let yj:hjChart C F j:=⟨zmono2 C (F.dualY j),Algebra.subset_adjoin (Or.inr (by simp))⟩
  have hun_Q':xj^(F.ray j.castSucc).1*yj^(F.ray j.succ).1∈Q':=by
   have hmem:=hover' ⟨mono2 C n 0,mono2_mem_cyclicQuotientRing (by simp)⟩
    ((CyclicQuotientRing.mem_maximalIdeal_iff C n q _).mpr (by
     change PowerSeries.coeff 0 (PowerSeries.coeff 0 (mono2 C n 0))=0
     rw[coeff_mono2_eq];simp[show(0:ℕ)≠n by omega]))
   convert hmem using 1
   apply Subtype.ext
   change zmono2 C (F.dualX j)^(F.ray j.castSucc).1 *
     zmono2 C (F.dualY j)^(F.ray j.succ).1 =
    algebraMap (PowerSeries (PowerSeries C)) _ (mono2 C n 0)
   rw[←zmono2_natCast];simp only[Nat.cast_zero]
   have hm:HJFan.InDualLattice n q ((n:ℤ),0):=⟨1,by ring⟩
   have hexp:=F.expand_in_chart hn hm j
   have hp1:F.pair ((n:ℤ),0) j.castSucc=((F.ray j.castSucc).1:ℤ):=by
    apply mul_left_cancel₀ (show(n:ℤ)≠0 by omega)
    rw[F.mul_pair hm j.castSucc];simp[dot2,HJFan.rayZ]
   have hp2:F.pair ((n:ℤ),0) j.succ=((F.ray j.succ).1:ℤ):=by
    apply mul_left_cancel₀ (show(n:ℤ)≠0 by omega)
    rw[F.mul_pair hm j.succ];simp[dot2,HJFan.rayZ]
   rw[hexp,hp1,hp2,
    zmono2_add C (((F.ray j.castSucc).1:ℤ)*(F.dualX j).1,
     ((F.ray j.castSucc).1:ℤ)*(F.dualX j).2)
     (((F.ray j.succ).1:ℤ)*(F.dualY j).1,
     ((F.ray j.succ).1:ℤ)*(F.dualY j).2),
    zmono2_smul,zmono2_smul,zpow_natCast,zpow_natCast]
  have hvn_Q':xj^(F.ray j.castSucc).2*yj^(F.ray j.succ).2∈Q':=by
   have hmem:=hover' ⟨mono2 C 0 n,mono2_mem_cyclicQuotientRing (by simp)⟩
    ((CyclicQuotientRing.mem_maximalIdeal_iff C n q _).mpr (by
     change PowerSeries.coeff 0 (PowerSeries.coeff 0 (mono2 C 0 n))=0
     rw[coeff_mono2_eq];simp[show(0:ℕ)≠n by omega]))
   convert hmem using 1
   apply Subtype.ext
   change zmono2 C (F.dualX j)^(F.ray j.castSucc).2 *
     zmono2 C (F.dualY j)^(F.ray j.succ).2 =
    algebraMap (PowerSeries (PowerSeries C)) _ (mono2 C 0 n)
   rw[←zmono2_natCast];simp only[Nat.cast_zero]
   have hm:HJFan.InDualLattice n q (0,(n:ℤ)):=⟨(q:ℤ),by ring⟩
   have hexp:=F.expand_in_chart hn hm j
   have hp1:F.pair (0,(n:ℤ)) j.castSucc=((F.ray j.castSucc).2:ℤ):=by
    apply mul_left_cancel₀ (show(n:ℤ)≠0 by omega)
    rw[F.mul_pair hm j.castSucc];simp[dot2,HJFan.rayZ]
   have hp2:F.pair (0,(n:ℤ)) j.succ=((F.ray j.succ).2:ℤ):=by
    apply mul_left_cancel₀ (show(n:ℤ)≠0 by omega)
    rw[F.mul_pair hm j.succ];simp[dot2,HJFan.rayZ]
   rw[hexp,hp1,hp2,
    zmono2_add C (((F.ray j.castSucc).2:ℤ)*(F.dualX j).1,
     ((F.ray j.castSucc).2:ℤ)*(F.dualX j).2)
     (((F.ray j.succ).2:ℤ)*(F.dualY j).1,
     ((F.ray j.succ).2:ℤ)*(F.dualY j).2),
    zmono2_smul,zmono2_smul,zpow_natCast,zpow_natCast]
  have hex_quot:∃u₀:hjChart C F j,u₀∈Q' ∧
    Nonempty ((hjChart C F j ⧸ Ideal.span ({u₀}:Set (hjChart C F j))) ≃+* Polynomial C):=by
   by_cases hjr:j.1<F.r
   · by_cases hyQ:yj∈Q'
     · exact⟨yj,hyQ,hjChart_quotient_y_equiv_poly C F hn j hjr⟩
     · have hx_pow:xj^(F.ray j.castSucc).1∈Q':=by
        rcases hQ'_prime.mem_or_mem hun_Q' with h1 | h2
        · exact h1
        · exact absurd (hQ'_prime.mem_of_pow_mem _ h2) hyQ
       have hj0:0<j.1:=by
        by_contra h0
        have h01:(F.ray j.castSucc).1=0:=by
         have hidx:j.castSucc=⟨0,by omega⟩:=Fin.ext (by change j.1=0;omega)
         rw[hidx,F.hray0]
        rw[h01,pow_zero] at hx_pow
        exact hQ'_prime.ne_top (Ideal.eq_top_of_isUnit_mem Q' hx_pow isUnit_one)
       exact⟨xj,hQ'_prime.mem_of_pow_mem _ hx_pow,hjChart_quotient_x_equiv_poly C F hn j hj0⟩
   · have hj_eq:j.1=F.r:=by omega
     have hj0:0<j.1:=by have:=F.hr_pos;omega
     have hr2:(F.ray j.succ).2=0:=by
      have:j.succ=⟨F.r+1,by omega⟩:=by ext;simp[hj_eq]
      rw[this,F.hray_last]
     rw[hr2,pow_zero,mul_one] at hvn_Q'
     exact⟨xj,hQ'_prime.mem_of_pow_mem _ hvn_Q',hjChart_quotient_x_equiv_poly C F hn j hj0⟩
  obtain⟨u₀,hu₀Q',⟨e⟩⟩:=hex_quot
  let π:hjChart C F j →+* Polynomial C:=
   e.toRingHom.comp (Ideal.Quotient.mk (Ideal.span ({u₀}:Set (hjChart C F j))))
  have hπ_surj:Function.Surjective π:=e.surjective.comp Ideal.Quotient.mk_surjective
  have hker_π:RingHom.ker π=Ideal.span ({u₀}:Set (hjChart C F j)):=by
   ext r
   simp only[RingHom.mem_ker,π,RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom,map_eq_zero_iff e e.injective,Ideal.Quotient.eq_zero_iff_mem]
  let M:Ideal (Polynomial C):=Q'.map π
  have hM_comap:M.comap π=Q':=by
   ext r
   simp only[Ideal.mem_comap,M]
   constructor
   · intro hr
     have himg:(Q'.map π:Set (Polynomial C))=π '' (Q':Set (hjChart C F j)):=by
      ext y
      constructor
      · intro hy
        refine Submodule.span_induction ?_ ⟨0,zero_mem Q',map_zero π⟩ ?_ ?_ hy
        · rintro _ ⟨q,hq,rfl⟩;exact⟨q,hq,rfl⟩
        · rintro _ _ _ _ ⟨q₁,hq₁,rfl⟩ ⟨q₂,hq₂,rfl⟩
          exact⟨q₁+q₂,add_mem hq₁ hq₂,map_add π _ _⟩
        · rintro a _ _ ⟨q,hq,rfl⟩
          obtain⟨r',rfl⟩:=hπ_surj a
          exact⟨r'*q,Ideal.mul_mem_left Q' r' hq,map_mul π _ _⟩
      · rintro ⟨q,hq,rfl⟩;exact Ideal.mem_map_of_mem π hq
     have:π r∈(Q'.map π:Set (Polynomial C)):=hr
     rw[himg] at this
     obtain⟨q,hq,hqr⟩:=this
     have hdiff:r-q∈RingHom.ker π:=by rw[RingHom.mem_ker,map_sub,hqr,sub_self]
     rw[hker_π] at hdiff
     have hle:Ideal.span ({u₀}:Set (hjChart C F j))≤Q':=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hu₀Q')
     have:r=q+(r-q):=by ring
     rw[this];exact add_mem hq (hle hdiff)
   · intro hr;exact Ideal.mem_map_of_mem π hr
  have hM_prime:M.IsPrime:=by
   rw[Ideal.isPrime_iff]
   refine⟨?_,fun {a b} hab=> ?_⟩
   · intro htop
     have h1:(1:hjChart C F j)∈M.comap π:=by rw[Ideal.mem_comap,map_one,htop];trivial
     rw[hM_comap] at h1
     exact hQ'_prime.ne_top (Ideal.eq_top_of_isUnit_mem Q' h1 isUnit_one)
   · obtain⟨x,rfl⟩:=hπ_surj a
     obtain⟨y,rfl⟩:=hπ_surj b
     have hxy:x*y∈M.comap π:=by rw[Ideal.mem_comap,map_mul];exact hab
     rw[hM_comap] at hxy
     rcases hQ'_prime.mem_or_mem hxy with hx | hy
     · exact Or.inl (Ideal.mem_map_of_mem π hx)
     · exact Or.inr (Ideal.mem_map_of_mem π hy)
  have hM_ne_bot:M≠ ⊥ := by
   intro hbot
   have hQ'_ker:Q'=RingHom.ker π:=by
    rw[←hM_comap,hbot];rfl
   let ps:Polynomial C:=π sR
   have hps_ne0:ps≠0:=fun h0=>hsR_not_Q' (by rw[hQ'_ker,RingHom.mem_ker];exact h0)
   obtain⟨w,hw⟩:=hπ_surj (1+Polynomial.X*ps)
   have hw_not_Q':w∉Q':=by
    intro hwQ
    rw[hQ'_ker,RingHom.mem_ker,hw] at hwQ
    have h0:=congr_arg (fun p:Polynomial C=>p.coeff 0) hwQ
    simp at h0
   have hιw_not_Q:ι w∉Q:=hw_not_Q'
   obtain⟨c,q_u,hq_u,hc⟩:=Ideal.IsMaximal.exists_inv inferInstance hιw_not_Q
   obtain⟨r,k,hrk⟩:=hsurj_pow c
   have hmemQ:ι (r*w-sR^k)∈Q:=by
    have heq:ι (r*w-sR^k)= - (q_u*(ι sR)^k):=by
     rw[map_sub,map_mul,map_pow, ←hrk]
     linear_combination ((ι sR)^k)*hc
    rw[heq]
    exact neg_mem (Ideal.mul_mem_right _ Q hq_u)
   have hmemQ':r*w-sR^k∈Q':=hmemQ
   rw[hQ'_ker,RingHom.mem_ker,map_sub,map_mul,map_pow,hw] at hmemQ'
   have hdiv:π r*(1+Polynomial.X*ps)=ps^k:=sub_eq_zero.mp hmemQ'
   have hcop:IsCoprime (1+Polynomial.X*ps) (ps^k):=
    IsCoprime.pow_right (⟨1, -Polynomial.X,by ring⟩:IsCoprime (1+Polynomial.X*ps) ps)
   obtain⟨a,b,hab⟩:=hcop
   have hunit:IsUnit (1+Polynomial.X*ps):=
    isUnit_iff_exists_inv.mpr ⟨a+b*π r,by linear_combination hab+b*hdiv⟩
   have hdeg0:=Polynomial.natDegree_eq_zero_of_isUnit hunit
   have hdeg_pos:1≤(1+Polynomial.X*ps).natDegree:=by
    have hXps:(Polynomial.X*ps).natDegree=ps.natDegree+1:=by
     rw[Polynomial.natDegree_mul Polynomial.X_ne_zero hps_ne0,Polynomial.natDegree_X];omega
    have hlt:(1:Polynomial C).natDegree<(Polynomial.X*ps).natDegree:=by
     rw[Polynomial.natDegree_one,hXps];omega
    rw[add_comm,Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt,hXps];omega
   omega
  have hM_max:M.IsMaximal:=hM_prime.isMaximal hM_ne_bot
  rw[←hM_comap]
  exact Ideal.comap_isMaximal_of_surjective π hπ_surj
 have:Q'.IsMaximal:=hQ'_max
 let eLoc:Localization.AtPrime Q' ≃+* Localization.AtPrime Q:=
  ringEquiv_localization_of_away ι hι_inj sR hs_unit_Uh hsurj_pow Q
 have:LocalSurface2D7000.IsSmoothLocal2D (Localization.AtPrime Q'):=
  hjChart_isSmoothLocal2D_over_maximalIdeal C F hn j Q' hover'
 exact LocalSurface2D7000.IsSmoothLocal2D.of_ringEquiv (R:=Localization.AtPrime Q')
  { toFun:=eLoc
    invFun:=eLoc.symm
    left_inv:=eLoc.left_inv
    right_inv:=eLoc.right_inv
    map_mul':=map_mul eLoc
    map_add':=map_add eLoc }
end FormalCyclicQuotient
end HirzebruchJung7000

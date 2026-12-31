import Mathlib.Tactic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Data.Finsupp.MonomialOrder
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.IsTrivialOn
import Mathlib.RingTheory.Valuation.Integers
import Mathlib.RingTheory.Localization.NumDen
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.RingTheory.Coprime.Lemmas
import ProximityPrize.SubmissionLower.AtlasMinimum
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Aster71.Factors.Gauss
open MvPolynomial Finset
open scoped Classical
local notation "Coord" => Fin 4
local notation "Idx" => Fin 4 →₀ ℕ
section
variable{L:Type} [Field L]
  {P Q:MvPolynomial Coord L}
  {Γ:Type} [LinearOrderedCommGroupWithZero Γ]
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
theorem top(v:Valuation L Γ)(hp:P≠0)(m:MonomialOrder Coord):
  ∃a,0<v (P.coeff a) ∧
   (∀t,v (P.coeff t)≤v (P.coeff a)) ∧
   ∀t,v (P.coeff t)=v (P.coeff a)→m.toSyn t≤ m.toSyn a:=by
 obtain⟨b,hb,hmax⟩:=P.support.exists_max_image (fun i=>v (P.coeff i))
  (support_nonempty.mpr hp)
 obtain⟨a,ha,hord⟩:=(P.support.filter (fun i=>v (P.coeff i)=v (P.coeff b))).exists_max_image
  m.toSyn ⟨b,mem_filter.mpr ⟨hb,rfl⟩⟩
 obtain⟨ha,he⟩:=mem_filter.mp ha
 have hv:0<v (P.coeff a):=v.pos_iff.mpr (mem_support_iff.mp ha)
 refine⟨a,hv,?_,?_⟩
 · intro t
   by_cases ht:P.coeff t=0
   · simpa[ht] using hv.le
   exact(hmax t (mem_support_iff.mpr ht)).trans_eq he.symm
 intro t ht
 exact hord t (mem_filter.mpr ⟨mem_support_iff.mpr (v.pos_iff.mp (ht.symm ▸ hv)),ht.trans he⟩)

theorem factors(v:Valuation L Γ)(hp:P≠0)(hq:Q≠0)
  (a b:Idx)(m:MonomialOrder Coord:=MonomialOrder.lex):
  ∃c,v (P.coeff a*Q.coeff b)≤v ((P*Q).coeff c):=by
 obtain⟨i,hi,hI,hI'⟩:=top v hp m
 obtain⟨j,hj,hJ,hJ'⟩:=top v hq m
 refine⟨i+j,?_⟩
 rw[coeff_mul,v.map_sum_eq_of_lt (j:=(i,j)) (mem_antidiagonal.mpr rfl)]
 · rw[map_mul,map_mul]
   exact mul_le_mul' (hI a) (hJ b)
 rintro ⟨x,y⟩ hxy
 obtain⟨he,hn⟩:=mem_sdiff.mp hxy
 have he:x+y=i+j:=mem_antidiagonal.mp he
 simp only[map_mul]
 rcases (hI x).lt_or_eq with hx|hx
 · exact(mul_le_mul' le_rfl (hJ y)).trans_lt (mul_lt_mul_of_pos_right hx hj)
 rcases (hJ y).lt_or_eq with hy|hy
 · rw[hx]
   exact mul_lt_mul_of_pos_left hy hi
 exfalso
 have h₁:=hI' x hx
 have h₂:=hJ' y hy
 have hx':x=i:=by
  apply m.toSyn.injective
  exact h₁.eq_or_lt.resolve_right (fun ht=>
   (add_lt_add_of_lt_of_le ht h₂).ne (by rw[←map_add,←map_add,he]))
 exact hn (mem_singleton.mpr (Prod.ext hx' (add_left_cancel (hx' ▸ he:i+y=i+j))))


theorem local_place{R:Type} [CommRing R](φ:R →+* L)
  (hi:Function.Injective φ){a:R}(ha:¬ IsUnit a):
  ∃V:ValuationSubring L,(∀p,V.valuation (φ p)≤1)∧V.valuation (φ a)<1:=by
 let w:=φ.rangeRestrict a
 have hn:Ideal.span {w}≠ ⊤ := by
  rw[Ne,Ideal.span_singleton_eq_top]
  intro hh
  obtain⟨b,hb⟩:=isUnit_iff_exists_inv.mp hh
  obtain⟨r,hr⟩:=b.property
  apply ha
  refine isUnit_iff_exists_inv.mpr ⟨r,hi ?_⟩
  rw[map_mul,hr,map_one]
  exact congrArg Subtype.val hb
 obtain⟨V,hV,hn'⟩:=Ideal.image_subset_nonunits_valuationSubring _ hn
 refine⟨V,fun p=>(V.valuation_le_one_iff _).mpr (hV (show φ p∈φ.range from ⟨p,rfl⟩)),?_⟩
 exact V.mem_nonunits_iff.mp (hn' ⟨w,Ideal.subset_span (by simp),rfl⟩)

variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]

theorem polynomial_of_place(ι:E →+* L){x:E}
  (hx:∀V:ValuationSubring L,
   (∀p,V.valuation (ι (algebraMap (Polynomial k) E p))≤1) →
    V.valuation (ι x)≤1):
  ∃p:Polynomial k,algebraMap (Polynomial k) E p=x:=by
 let φ:=ι.comp (algebraMap (Polynomial k) E)
 obtain⟨a,b,hcop,he⟩:=IsFractionRing.exists_reduced_fraction (Polynomial k) x
 have h:x*algebraMap (Polynomial k) E b.val=algebraMap (Polynomial k) E a:=by
  rw[←he,IsLocalization.mk'_spec]
 by_cases hu:IsUnit b.val
 · obtain⟨w,hw⟩:=isUnit_iff_exists_inv.mp hu
   exact⟨a*w,by rw[map_mul,←h,mul_assoc,←map_mul,hw,map_one,mul_one]⟩
 obtain⟨V,hV,hb⟩:=local_place φ (ι.injective.comp (IsFractionRing.injective ..)) hu
 have hv:V.valuation (φ a)<1:=by
  have h':φ a=ι x*φ b.val:=by
   simp only[φ,RingHom.comp_apply,←h,map_mul]
  rw[h',map_mul]
  exact mul_lt_of_le_one_of_lt (hx V hV) hb
 obtain⟨s,t,hs⟩:=hcop.isCoprime
 have ht:=V.valuation.map_add (φ s*φ a) (φ t*φ b.val)
 rw[←map_mul,←map_mul,←map_add,hs,map_one,map_one,map_mul,map_mul,map_mul,map_mul] at ht
 exact False.elim ((max_lt (mul_lt_of_le_one_of_lt (hV s) hv)
  (mul_lt_of_le_one_of_lt (hV t) hb)).not_ge ht)

theorem infinity_place(φ:Polynomial k →+* L)(hi:Function.Injective φ):
  ∃V:ValuationSubring L,1<V.valuation (φ Polynomial.X) ∧
   ∀p:Polynomial k,p≠0→V.valuation (φ p) =
    V.valuation (φ Polynomial.X)^p.natDegree:=by
 letI:Algebra k L:=(φ.comp Polynomial.C).toAlgebra
 let t:=φ Polynomial.X
 have ht:(Polynomial.aeval t:Polynomial k →ₐ[k] L).toRingHom=φ:=by
  ext a
  · exact Polynomial.aeval_C t a
  exact Polynomial.aeval_X t
 have hv:Transcendental k t:=transcendental_iff_injective.mpr
  (show Function.Injective (Polynomial.aeval t:Polynomial k →ₐ[k] L).toRingHom by rwa[ht])
 have hw:Transcendental k t⁻¹:=by rwa[Transcendental,IsAlgebraic.inv_iff]
 obtain⟨V,hV,hx⟩:=local_place
  (Polynomial.aeval t⁻¹:Polynomial k →ₐ[k] L).toRingHom
  (transcendental_iff_injective.mp hw) Polynomial.not_isUnit_X
 have hn:t≠0:=(map_ne_zero_iff φ hi).mpr Polynomial.X_ne_zero
 have hp:1<V.valuation t:=by
  change V.valuation (Polynomial.aeval t⁻¹ Polynomial.X)<1 at hx
  rw[Polynomial.aeval_X,map_inv₀,inv_lt_one₀ (V.valuation.pos_iff.mpr hn)] at hx
  exact hx
 letI:V.valuation.IsTrivialOn k:=Valuation.IsTrivialOn.of_le_one _ (fun c=>by
  have:V.valuation (Polynomial.aeval t⁻¹ (Polynomial.C c))≤1:=hV (Polynomial.C c)
  rwa[Polynomial.aeval_C] at this)
 refine⟨V,hp,fun p hp'=> ?_⟩
 have he:Polynomial.aeval t p=φ p:=DFunLike.congr_fun ht p
 rw[←he]
 exact Polynomial.valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X t hp hp'

theorem below(ι:E →+* L){x:E}(h:ℕ)
  (hx:∀V:ValuationSubring L, ∃p:Polynomial k,p.natDegree≤h ∧
   V.valuation (ι x)≤V.valuation (ι (algebraMap (Polynomial k) E p))):
  ∃p:Polynomial k,algebraMap (Polynomial k) E p=x∧p.natDegree≤h:=by
 obtain⟨p,rfl⟩:=polynomial_of_place (k:=k) ι (x:=x) (fun V hV=>by
  obtain⟨p,_,hp⟩:=hx V
  exact hp.trans (hV p))
 refine⟨p,rfl,?_⟩
 by_cases hp:p=0
 · simp[hp]
 let φ:=ι.comp (algebraMap (Polynomial k) E)
 obtain⟨V,ht,hV⟩:=infinity_place φ (ι.injective.comp (IsFractionRing.injective ..))
 obtain⟨q,hq,he⟩:=hx V
 change V.valuation (φ p)≤V.valuation (φ q) at he
 have hn:q≠0:=by
  intro hz
  rw[hz,map_zero,map_zero] at he
  exact(V.valuation.pos_iff.mpr ((map_ne_zero_iff φ (ι.injective.comp
   (IsFractionRing.injective ..))).mpr hp)).not_ge he
 rw[hV p hp,hV q hn] at he
 exact((pow_le_pow_iff_right₀ ht).mp he).trans hq

end
section
variable{L:Type} [Field L]
  {P Q F:MvPolynomial Coord L}{a:Idx}
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
theorem uniq(hp:P.coeff a=1)(hq:Q.coeff a=1)
  (h:Associated P Q):P=Q:=by
 obtain⟨v,rfl⟩:=h
 obtain⟨c,_,hc⟩:=isUnit_iff_eq_C_of_isReduced.mp v.isUnit
 rw[hc,mul_comm,coeff_C_mul,hp,mul_one] at hq
 rw[hc,hq,map_one,mul_one]

theorem size(h:F≠0)(S:Finset (MvPolynomial Coord L))
  (hp:∀R∈S,Prime R∧R∣F∧R.coeff a=1):
  S.card≤F.totalDegree:=by
 have hd:(∏R∈S,R)∣F:=by
  apply prod_dvd_of_isRelPrime (s:=id) (t:=S)
  · intro R hr Q hq hn
    obtain⟨hR,_,hR'⟩:=hp R hr
    exact hR.irreducible.isRelPrime_iff_not_dvd.mpr
     (fun he=>hn (uniq hR' (hp Q hq).2.2 (hR.associated_of_dvd (hp Q hq).1 he)))
  exact fun R hr=>(hp R hr).2.1
 have hs:S.card≤(∏R∈S,R).totalDegree:=by
  clear hd
  induction S using Finset.induction_on with
  | empty=>simp
  | @insert R S hr ih=>
   have hp' (Q) (hq:Q∈S):=hp Q (mem_insert_of_mem hq)
   have hn:=(hp R (mem_insert_self ..)).1
   have hdeg:0<R.totalDegree:=Nat.pos_of_ne_zero fun he=>
    hn.not_isUnit (isUnit_iff_totalDegree_of_isReduced.mpr ⟨isUnit_iff_ne_zero.mpr (fun h₀=>
     hn.ne_zero ((totalDegree_eq_zero_iff_eq_C.mp he).trans (by rw[h₀,map_zero]))),he⟩)
   rw[card_insert_of_notMem hr,prod_insert hr,totalDegree_mul_of_isDomain hn.ne_zero
    (prod_ne_zero_iff.mpr fun Q hq=>(hp' Q hq).1.ne_zero)]
   have:=ih hp'
   omega
 exact hs.trans (totalDegree_le_of_dvd_of_isDomain hd h)

variable{E:Type} [Field E][Algebra E L][IsGalois E L]
 {H:MvPolynomial Coord E}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
local notation "Aut" => L ≃ₐ[E] L
def switch(g:Aut):=MvPolynomial.mapEquiv Coord g.toRingEquiv

theorem switch_base(g:Aut)(H:MvPolynomial Coord E):switch g (ρ H)=ρ H:=by
 ext a
 unfold switch
 rw[mapEquiv_apply,coeff_map,coeff_map]
 exact g.commutes _

theorem switch_comp(g h:Aut)(P:MvPolynomial Coord L):
  switch g (switch h P)=switch (h.trans g) P:=by
 ext a
 simp only[switch,mapEquiv_apply,coeff_map]
 rfl

theorem orbit(hh:H≠0)(hp:Prime P)(hdiv:P∣ρ H)(ha:P.coeff a=1):
  ∃S:Finset (MvPolynomial Coord L),S.Nonempty∧S.card≤H.totalDegree ∧
   ∀R,R∈S↔ ∃g:Aut,switch g P=R:=by
 let «X»:=Set.range fun g:Aut=>switch g P
 have hn:=(map_ne_zero_iff ρ (MvPolynomial.map_injective _ (algebraMap E L).injective)).mpr hh
 have hbound (s:Finset (MvPolynomial Coord L)) (hs: ↑s⊆«X»):s.card≤H.totalDegree:=by
  have hd:(ρ H).totalDegree=H.totalDegree:=by
   rw[totalDegree,totalDegree,support_map_of_injective _ (algebraMap E L).injective]
  rw[←hd]
  refine size (a:=a) hn s ?_
  intro R hr
  obtain⟨g,rfl⟩:=hs hr
  refine⟨(MulEquiv.prime_iff _).mpr hp,?_,?_⟩
  · simpa only[switch_base] using map_dvd (switch g) hdiv
  change (switch g P).coeff a=1
  rw[switch,mapEquiv_apply,coeff_map,ha,map_one]
 have hfin:«X».Finite:=by
  by_contra hi
  obtain⟨s,hs,hn'⟩:=Set.Infinite.exists_subset_card_eq hi (H.totalDegree+1)
  have:=hbound s hs
  omega
 refine⟨hfin.toFinset,?_,hbound _ (by rw[hfin.coe_toFinset]),fun R=>hfin.mem_toFinset⟩
 exact⟨_,hfin.mem_toFinset.mpr ⟨AlgEquiv.refl,rfl⟩⟩


theorem fixed_sum{S:Finset (MvPolynomial Coord L)}
  (hs:∀R,R∈S↔ ∃g:Aut,switch g P=R):
  ∃D:MvPolynomial Coord E,ρ D= ∑R∈S,R:=by
 have h (g:Aut):switch g (∑R∈S,R)= ∑R∈S,R:=by
  have he:S.image (switch g)=S:=by
   ext R
   constructor
   · intro hr
     obtain⟨F,hf,rfl⟩:=mem_image.mp hr
     obtain⟨h,rfl⟩:=(hs _).mp hf
     exact(hs _).mpr ⟨h.trans g,(switch_comp ..).symm⟩
   intro hr
   obtain⟨h,rfl⟩:=(hs _).mp hr
   refine mem_image.mpr ⟨_,(hs _).mpr ⟨h.trans g.symm,rfl⟩,?_⟩
   rw[switch_comp,show(h.trans g.symm).trans g=h by ext x;simp]
  rw[map_sum]
  exact(sum_image (f:=id) (s:=S) (switch g).injective.injOn).symm.trans
   (by rw[he];rfl)
 rw[←Set.mem_range,mem_range_map_iff_coeffs_subset]
 intro c hc
 obtain⟨i,_,rfl⟩:=mem_coeffs_iff.mp hc
 apply(InfiniteGalois.mem_range_algebraMap_iff_fixed (k:=E) _).mpr
 intro g
 have ht:=congrArg (fun F:MvPolynomial Coord L=>F.coeff i) (h g)
 simp only[switch,mapEquiv_apply,coeff_map] at ht
 exact ht


theorem monic_factor(hp:Prime P)(hd:P∣ρ H)(m:MonomialOrder Coord):
  ∃G Q:MvPolynomial Coord L, ∃i:Idx,G.coeff i=1 ∧
   Prime G∧G.support⊆P.support∧ρ H=G*Q ∧
   Q.coeff (m.degree Q)=algebraMap E L (H.coeff (m.degree (ρ H))) ∧
   ∀x,eval x P=0→eval x G=0:=by
 let G:=MvPolynomial.C (m.leadingCoeff P)⁻¹*P
 have hc:m.leadingCoeff P≠0:=m.leadingCoeff_ne_zero_iff.mpr hp.ne_zero
 have hu:IsUnit (MvPolynomial.C (σ:=Coord) (m.leadingCoeff P)⁻¹):=
  (isUnit_iff_ne_zero.mpr (inv_ne_zero hc)).map _
 have ha:Associated P G:=⟨hu.unit,mul_comm ..⟩
 have hm:m.leadingCoeff G=1:=by
  unfold G
  rw[m.leadingCoeff_mul,m.leadingCoeff_C,inv_mul_cancel₀ hc]
 obtain⟨Q,hQ⟩:=ha.dvd'.trans hd
 refine⟨G,Q,m.degree G,hm,ha.prime hp,?_,hQ,?_,?_⟩
 · intro i hi
   by_contra h
   have hz:=notMem_support_iff.mp h
   apply mem_support_iff.mp hi
   unfold G
   rw[coeff_C_mul,hz,mul_zero]
 · rw[←coeff_map]
   change m.leadingCoeff Q=m.leadingCoeff (ρ H)
   rw[hQ,m.leadingCoeff_mul,hm,one_mul]
 intro x hx
 simp[G,hx]

variable{k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]

theorem sum_height(S:Finset (MvPolynomial Coord L))
  (hs:∀R,R∈S↔ ∃g:Aut,switch g P=R)
  {w:ℕ}{c:E}{b:Idx}{D:MvPolynomial Coord E}
  (hh:H≠0)(hQ:ρ H=P*Q)(hb:Q.coeff b=algebraMap E L c)
  (he:ρ D= ∑R∈S,R)
  (hc:∀i,∃p:Polynomial k,p.natDegree≤w∧algebraMap (Polynomial k) E p=H.coeff i)
  (i:Idx):
  ∃p:Polynomial k,p.natDegree≤w ∧
   algebraMap (Polynomial k) E p=(MvPolynomial.C c*D).coeff i:=by
 rw[coeff_C_mul,mul_comm]
 let ι:=algebraMap E L
 have hn:ρ H≠0:=(map_ne_zero_iff ρ (MvPolynomial.map_injective _ ι.injective)).mpr hh
 obtain⟨p,hp,hbound⟩:=below (k:=k) ι (x:=D.coeff i*c) w (by
  intro V
  let v:=V.valuation
  obtain⟨j,hj,hmax⟩:=(ρ H).support.exists_max_image
   (fun j=>v ((ρ H).coeff j)) (support_nonempty.mpr hn)
  obtain⟨p,hp,hp'⟩:=hc j
  refine⟨p,hp,?_⟩
  change v (algebraMap E L (D.coeff i*c))≤v (algebraMap E L _)
  rw[hp',map_mul,←coeff_map,←coeff_map,he,coeff_sum,sum_mul]
  refine v.map_sum_le ?_
  intro R hR
  obtain⟨g,rfl⟩:=(hs _).mp hR
  have h₁:=congrArg (switch g) hQ
  rw[switch_base,map_mul] at h₁
  have h₂:(switch g Q).coeff b=algebraMap E L c:=by
   rw[switch,mapEquiv_apply,coeff_map,hb]
   exact g.commutes c
  rw[←h₂]
  obtain⟨l,hl⟩:=factors v (left_ne_zero_of_mul (h₁ ▸ hn))
   (right_ne_zero_of_mul (h₁ ▸ hn)) i b
  rw[←h₁] at hl
  refine hl.trans ?_
  by_cases hm:l∈(ρ H).support
  · exact hmax _ hm
  rw[notMem_support_iff.mp hm,map_zero]
  exact zero_le)
 exact⟨p,hbound,hp⟩


theorem trace_form{w p:ℕ} [CharP E p](hh:H≠0)(hp:Prime P)
  (hd:P∣ρ H)(hl:H.totalDegree<p)
  (hc:∀i,∃r:Polynomial k,r.natDegree≤w∧algebraMap (Polynomial k) E r=H.coeff i):
  ∃D:MvPolynomial Coord E,D≠0∧D.support⊆P.support ∧
   (∀i,∃r:Polynomial k,r.natDegree≤w∧algebraMap (Polynomial k) E r=D.coeff i) ∧
   ∀x:Coord→E,eval (algebraMap E L ∘ x) P=0→eval x D=0:=by
 let m:MonomialOrder Coord:=MonomialOrder.lex
 obtain⟨G,Q,i,hg,hp',hm,hQ,hb,hv⟩:=monic_factor hp hd m
 obtain⟨S,hs,hcard,he⟩:=orbit hh hp' (show G∣ρ H from ⟨_,hQ⟩) hg
 obtain⟨D,hD⟩:=fixed_sum he
 let c:=H.coeff (m.degree (ρ H))
 have hn:ρ H≠0:=
  (map_ne_zero_iff ρ (MvPolynomial.map_injective _ (algebraMap E L).injective)).mpr hh
 have hn':c≠0:=by
  have hh':algebraMap E L c≠0:=by
   unfold c
   rw[←coeff_map]
   exact m.leadingCoeff_ne_zero_iff.mpr hn
  exact fun hz=>hh' (by rw[hz,map_zero])
 have hmap (a:Idx):algebraMap E L (D.coeff a)= ∑R∈S,R.coeff a:=by
  rw[←coeff_map,hD,coeff_sum]
 refine⟨MvPolynomial.C c*D,?_,?_,sum_height S he hh hQ hb hD hc,?_⟩
 · refine mul_ne_zero ((map_ne_zero_iff _ (MvPolynomial.C_injective Coord E)).mpr hn') ?_
   have hs':(S.card:E)≠0:=by
    rw[Ne,CharP.cast_eq_zero_iff E p]
    exact fun h=>(hcard.trans_lt hl).not_ge (Nat.le_of_dvd (card_pos.mpr hs) h)
   have he':D.coeff i=S.card:=by
    apply(algebraMap E L).injective
    rw[hmap,map_natCast]
    have hf (R) (hR:R∈S):R.coeff i=1:=by
     obtain⟨g,rfl⟩:=(he R).mp hR
     rw[switch,mapEquiv_apply,coeff_map,hg,map_one]
    rw[sum_congr rfl hf,sum_const,nsmul_eq_mul,mul_one]
   intro hzero
   exact hs' (he'.symm.trans (by simp[hzero]))

 · intro a ha
   apply hm
   by_contra hz
   have hz':D.coeff a=0:=by
    apply(algebraMap E L).injective
    rw[hmap,map_zero]
    refine sum_eq_zero ?_
    intro R hR
    obtain⟨g,rfl⟩:=(he R).mp hR
    rw[switch,mapEquiv_apply,coeff_map,notMem_support_iff.mp hz,map_zero]
   exact mem_support_iff.mp ha (by rw[coeff_C_mul,hz',mul_zero])
 intro x hx
 rw[eval_mul]
 suffices h:eval x D=0 by rw[h,mul_zero]
 apply(algebraMap E L).injective
 rw[map_eval,hD,map_sum,map_zero]
 refine sum_eq_zero ?_
 intro R hR
 obtain⟨g,rfl⟩:=(he R).mp hR
 have eg:g.toRingEquiv.toRingHom ∘ (algebraMap E L ∘ x)=algebraMap E L ∘ x:=
  funext (fun i=>g.commutes _)
 have h:=map_eval g.toRingEquiv.toRingHom (algebraMap E L ∘ x) G
 rw[eg,hv _ hx,map_zero] at h
 exact h.symm

end
end Aster71.Factors.Gauss
end
noncomputable section
namespace Aster71.Contact.Entry
set_option backward.isDefEq.respectTransparency false
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open ProximityPrize.Benchmark Aster71.Raw Aster71.Layers Aster71.Factors
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][CharP k 2130706433][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{ρ:K →+* k}
 {F H:Form k}{b u m c:ℕ}{f:Family}{T:Finset K}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
theorem trace_down{R:MvPolynomial Coord E}
  (hr:TypeCap R b u)(hb:b≤292)(hi:3∈R.vars)
  (hbox:PolyBox k m R)(hn:¬ Accessible (Ideal.span {R})):
  ∃G:Form k,G≠0∧2*G.totalDegree≤b∧2*Raw.index G≤u ∧
   altitude 0 G≤ m∧ ∀x:Coord→E,eval x R=0→eval x (toE G)=0:=by
 let L:=SeparableClosure E
 let _:Infinite L:=Infinite.of_injective (algebraMap E L) (algebraMap E L).injective
 have hdp:pderiv 3 R≠0:=active_partial
  (hr.degree.le.trans_lt (hb.trans_lt (by decide:292<2130706433))) hi
 have hn':¬ Prime (MvPolynomial.map (algebraMap E L) R):=
  fun hp=>hn (Accessible.of_map (L:=L) hr.prime hp hdp)
 obtain⟨P,hp,hdiv⟩:=first_factor (L:=L) hr
 have ht:TypeCap P P.totalDegree (idx P):=⟨hp,rfl,rfl⟩
 obtain⟨h₁,h₂,_⟩:=paired hr ht hdiv hn'
 obtain⟨D,hd,hs,hpD,he⟩:=Gauss.trace_form hr.prime.ne_zero hp hdiv
  (hr.degree.le.trans_lt (hb.trans_lt (by decide:292<2130706433))) hbox
 have box:PolyBox k m D:=hpD
 obtain⟨G,hG,hg⟩:=box.descent
 have hs':G.support⊆P.support:=by
  rw[←base_support (E:=E) G,hG]
  exact hs

 have hg₁:G.totalDegree≤P.totalDegree:=Finset.sup_mono hs'
 have hg₂:Raw.index G≤ idx P:=Finset.sup_mono hs'
 refine⟨G,fun hz=>hd (by rw[←hG,hz,map_zero]),by omega,by omega,?_,?_⟩
 · exact altitude_iff.mpr (fun i _=>by simpa using hg i)
 intro x hx
 rw[hG]
 exact he x (through hr.prime hp hdiv hx)

theorem Leading.compress(a:Leading ρ f E F H c)
  (hn:¬ Accessible (Ideal.span {toE H})):
  ∃G:Form k,G≠0∧2*G.totalDegree≤H.totalDegree ∧
   2*Raw.index G≤Raw.index H∧altitude 0 G≤1100000000 ∧
   hits f jets H⊆hits f jets G:=by
 obtain⟨G,hg,hd,hw,ha,he⟩:=trace_down a.incidence.toTypeCap a.degree a.active a.box hn
 refine⟨G,hg,hd,hw,ha,fun z hz=> ?_⟩
 obtain⟨hz,hz'⟩:=mem_filter.mp hz
 exact mem_filter.mpr ⟨hz,he _ hz'⟩


end Aster71.Contact.Entry
end
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

noncomputable section
namespace Aster71.Contact.Entry
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open ProximityPrize.Benchmark Aster71.Raw Aster71.Layers Aster71.Factors
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][CharP k 2130706433][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{ρ:K →+* k}
 {F H:Form k}{b u m c:ℕ}{f:Family}{T:Finset K}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f
private theorem projected_trace_cap{u c:ℕ}(hu:u≤128)(hc:1740≤c):
  mid_projectedCost 292 u (2*(292-1)) (2*u-1)≤((c*u*1000000000000:ℕ):ℚ):=by
 let w:ℚ:=((2*u-1:ℕ):ℚ)
 have hw:w≤2*(u:ℚ):=by
  unfold w
  exact_mod_cast (show 2*u-1≤2*u by omega)
 have hu':(u:ℚ)≤128:=by exact_mod_cast hu
 have hc':(1740:ℚ)≤c:=by exact_mod_cast hc
 have wn:0≤w:=by unfold w;positivity
 have he:0≤2*(582:ℚ)-w:=by linarith
 have hn:0≤2*(292:ℚ)-u:=by linarith
 unfold mid_projectedCost mid_planeFee
 simp only[show 2*(292-1:ℕ)=582 from rfl,Nat.cast_mul,Nat.cast_ofNat]
 change (7729500000:ℚ)*((2*292-u)*w^2+2*u*w*(2*582-w))/4≤c*u*1000000000000
 calc
  _≤(7729500000:ℚ)*((2*292)*(2*u)^2+2*u*(2*u)*(2*582))/4:=by
   gcongr<;>linarith
  _=(7729500000:ℚ)*1748*u*u:=by ring
  _≤7729500000*1748*128*(u:ℚ):=by gcongr
  _≤1740*(u:ℚ)*1000000000000:=by linarith [Nat.cast_nonneg (α:=ℚ) u]
  _≤_:=by gcongr

variable{G J:Form k}

private theorem traced_lead(g:MidConcrete k f jets)
  (hn:G≠0)(hb:G.totalDegree≤146)(hu:Raw.index G≤64)
  (hh:altitude 0 G≤1100000000)(a:Atom G J)
  (hi:4137*Raw.index J*1000000000000<(hits f jets J).card):
  Leading ρ f E G J 4137:=by
 have deg:=(degree_factor hn a.divides).trans hb
 have wt:=(index_factor hn a.divides).trans hu
 have ic:Incidence f jets (toE J) J.totalDegree (Raw.index J) (hits f jets J):=
  ⟨a.typeCap,filter_subset _ _,card_pos.mp ((Nat.zero_le _).trans_lt hi),
   fun _ hz=>(mem_filter.mp hz).2⟩
 have box:PolyBox k 1100000000 (toE J):=
  polyBox_map (altitude_iff.mp ((altitude_factors _ hn a.divides).trans hh))
 refine⟨a,ic,by omega,by omega,box,?_,box.mid_short le_rfl (ic.degree.le.trans (by omega)),hi⟩
 by_contra hs
 have bound:=ic.mid_projected g box le_rfl a.positive hs
  (show J.totalDegree≤292 by omega) (by decide) (by omega)
 exact hi.not_ge ((Nat.cast_le (α:=ℚ)).mp
  (bound.trans (projected_trace_cap (by omega) (by decide))))

private theorem slice_trace(hb:b≤146)(hu:3≤u)(hw:u≤18):
  mid_slice b u 146 64≤4137*(u:ℚ)*1000000000000:=by
 have ht:mid_slice 146 u 146 64≤4137*(u:ℚ)*1000000000000:=by
  interval_cases u<;>decide+kernel
 have hr:(originRate b u:ℚ)≤originRate 146 u:=by
  apply Nat.cast_le.mpr
  unfold originRate
  gcongr
 refine le_trans ?_ ht
 unfold mid_slice costM
 dsimp only
 gcongr

theorem Leading.cross_bound(a:Leading ρ f E F H 2069)
  (hn:¬ Accessible (Ideal.span {toE H}))
  (g:MidConcrete k f jets)(h:Full f jets (toE J) J.totalDegree (Raw.index J) T)
  (hb:2*J.totalDegree≤H.totalDegree)(hu:Raw.index J≤18)
  (ht:T⊆hits f jets H):
  T.card≤4137*Raw.index J*1000000000000:=by
 let L:=SeparableClosure E
 let _:Infinite L:=Infinite.of_injective (algebraMap E L) (algebraMap E L).injective
 let _:CharP L 2130706433:=charP_of_injective_ringHom (algebraMap E L).injective _
 let σ:=MvPolynomial.map (σ:=Coord) (algebraMap E L)
 have hdp:pderiv 3 (toE H)≠0:=active_partial (a.incidence.degree.le.trans_lt
  (a.degree.trans_lt (by decide:292<2130706433))) a.active
 have hn':¬ Prime (σ (toE H)):=
  fun hp=>hn (Accessible.of_map (L:=L) a.incidence.prime hp hdp)
 obtain⟨P,hp,hdiv⟩:=first_factor (L:=L) a.incidence.toTypeCap
 have hp':TypeCap P P.totalDegree (idx P):=⟨hp,rfl,rfl⟩
 obtain⟨hp₁,hp₂,_⟩:=paired a.incidence.toTypeCap hp' hdiv hn'
 obtain⟨Q,hq,hq'⟩:=first_factor (L:=L) h.toTypeCap
 have hdeg:Q.totalDegree≤J.totalDegree:=
  (totalDegree_le_of_dvd_of_isDomain hq'
   ((map_ne_zero_iff σ (MvPolynomial.map_injective _ (algebraMap E L).injective)).mpr
    h.prime.ne_zero)).trans_eq ((mapped_degree ..).trans h.degree)

 have hidx:idx Q≤Raw.index J:=by
  obtain⟨R,he⟩:=hq'
  have he':=(mapped_index (algebraMap E L) (toE J)).trans h.index
  have hnQ:Q*R≠0:=he ▸
   (map_ne_zero_iff σ (MvPolynomial.map_injective _ (algebraMap E L).injective)).mpr h.prime.ne_zero
  rw[he,idx,weight_mul _ hq.ne_zero (right_ne_zero_of_mul hnQ),←idx,←idx] at he'
  omega
 have h₁:=a.degree
 have h₂:=a.weight
 have hj:Full f (extended L jets) Q Q.totalDegree (idx Q) T:=
  ⟨⟨⟨hq,rfl,rfl⟩,h.inside,h.nonempty,
    fun z hz=>through h.prime hq hq' (h.vanishes z hz)⟩,
   Factors.active h.prime hq hq' h.derivative,by omega⟩
 have hnot:¬ Q∣P:=by
  intro hd
  have hcom:=hq.associated_of_dvd hp hd
  have hm:=all_conjugates a.incidence.prime hp hdiv
   (Covers.base (hcom.dvd'.trans hq'))
  have hsub:=reflect_dvd hm
  have he:=(totalDegree_le_of_dvd_of_isDomain hsub h.prime.ne_zero)
  rw[h.degree,a.incidence.degree] at he
  have:=h.degree_pos
  omega
 obtain⟨D,hD⟩:=extend_jets L g.jets
 let g':MidSetup f (extended L jets):=
  ⟨g.basis,g.rate,g.rates,_,_,D,hD,long_lift L g.supply⟩
 have fee:=hj.mid_intersection g' (flat_mem.mpr
  ⟨show P.totalDegree≤146 by omega,show idx P≤64 by omega⟩) hnot
  (fun z hz=>through a.incidence.prime hp hdiv (a.incidence.vanishes _ (ht hz)))
 have hs:=fee.trans (slice_trace (by omega) hj.low (by omega))
 have hs':T.card≤4137*idx Q*1000000000000:=by exact_mod_cast hs
 exact hs'.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hidx))


/-- Every over-budget geometric factor is accessible. The small trace equation
covers all of its samples and the original split factor bounds each intersection. -/
theorem Leading.access_all(a:Leading ρ f E F H 2069)
  (g:MidConcrete k f jets)(fit:Aster71.Contact.Fits f 132125):
  Accessible (Ideal.span {toE H}):=by
 by_contra hn
 obtain⟨G,hG,hb,hu,ht,hs⟩:=a.compress hn
 let T:=hits f jets H
 let W:Trial:=⟨4137,0,0,0,[]⟩
 have sub:T⊆f.labels:=a.incidence.inside
 have hs':locus jets T G=T:=filter_true_of_mem
  (fun z hz=>(mem_filter.mp (hs hz)).2)
 have hd:=a.degree
 have hw:=a.weight
 have hp:=a.positive
 have hpay:G.totalDegree+W.price (Raw.index G)<(locus jets T G).card:=by
  rw[hs']
  have hc:=a.many
  unfold T W Trial.price
  dsimp
  omega
 refine hpay.not_ge (Raw.spread W hG (g.jets.values.mono sub) ?_)
 intro J hj
 change (locus jets T J).card≤4137*Raw.index J*1000000000000
 by_contra! high
 have hh:locus jets T J⊆hits f jets J:=fun z hz=>
  mem_filter.mpr ⟨sub (mem_filter.mp hz).1,(mem_filter.mp hz).2⟩
 have hJ:=traced_lead g hG (by omega) (by omega) ht hj
  (high.trans_le (card_le_card hh))
 have hdJ:=degree_factor hG hj.divides
 have huJ:=index_factor hG hj.divides
 have hl:=hJ.low g fit (by decide) (by omega) (by omega)
 have hf:Full f jets (toE J) J.totalDegree (Raw.index J) (locus jets T J):=
  ⟨hJ.incidence.restrict hh (card_pos.mp ((Nat.zero_le _).trans_lt high)),hJ.active,by omega⟩
 exact high.not_ge (a.cross_bound hn g hf (by omega) hl (filter_subset _ _))

end Aster71.Contact.Entry
end

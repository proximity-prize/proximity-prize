import ProximityPrize.SubmissionLower.Port79_26
import ProximityPrize.SubmissionLower.Port79_25
import ProximityPrize.SubmissionLower.Jet4_Bezout5D
import ProximityPrize.SubmissionLower.Jet4_SymbolicPower

/-! Local algebra for the low window of allocation 01. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

namespace Koala6979.Join14

noncomputable section
open K1_13 K1_13_6 MvPolynomial Part26
open Koala6978.Jet4.AlgGeo (cycleLength_pos coefficient_budget_any cycleWeight)

section Length

/-- Extension of an interval of ideals preserves strict inclusions.
In particular we need no hypothesis about the length of the closed fibre. -/
theorem length_map_ge {A B:Type*} [CommRing A] [CommRing B]
    [Algebra A B] [Module.FaithfullyFlat A B] (I:Ideal A) :
    Module.length A (A ⧸ I) ≤ Module.length B (B ⧸ I.map (algebraMap A B)):=by
  let j:=algebraMap A B
  let F:Set.Ici I → Set.Ici (I.map j):=fun J => ⟨J.1.map j,Ideal.map_mono J.2⟩
  rw [← WithBot.coe_le_coe,Module.length_quotient,Module.length_quotient,
    Order.coheight_eq_krullDim_Ici,Order.coheight_eq_krullDim_Ici]
  apply Order.krullDim_le_of_strictMono F
  intro J K h
  change J.1.map j < K.1.map j
  refine lt_of_le_of_ne (Ideal.map_mono h.le) (fun e => h.ne (Subtype.ext ?_))
  exact (Ideal.comap_map_eq_self_of_faithfullyFlat (B:=B) J.1).symm.trans
    ((congrArg (Ideal.comap j) e).trans
      (Ideal.comap_map_eq_self_of_faithfullyFlat (B:=B) K.1))

abbrev lengthAt (I P:Ideal NativeJets) (hp:P.IsPrime):=
  @Koala6978.Jet4.AlgGeo.cycleLength NativeJets _ I P hp

variable {I P:Ideal NativeJets} {«Z» :Ideal GeoJets} {g q:NativeJets}

attribute [local instance] MvPolynomial.algebraMvPolynomial

theorem flat_extend:extendJets.Flat:=by
  change (algebraMap NativeJets GeoJets).Flat
  have hb:Algebra.IsPushout GenericField NativeJets GeoField GeoJets:=inferInstance
  exact RingHom.flat_algebraMap_iff.mpr
    (Module.Flat.isBaseChange GenericField NativeJets GeoField GeoJets hb.out)

/-- Works for every ideal and every prime above P, including any further cut
of a nonsplit surface by its membership equation. -/
theorem native_length_le (I:Ideal NativeJets) (hp:P.IsPrime)
    (hz: «Z».IsPrime) (over: «Z».comap extendJets = P) :
    lengthAt I P hp ≤ cycleLength (I.map extendJets) «Z» hz:=by
  subst P
  let P:= «Z».comap extendJets
  have:P.IsPrime:=Ideal.comap_isPrime extendJets «Z»
  let A:=Localization.AtPrime P
  let B:=Localization.AtPrime «Z»
  let e:A →+* B:=Localization.localRingHom P «Z» extendJets rfl
  letI:Algebra A B:=e.toAlgebra
  have:Module.Flat A B:=flat_extend.localRingHom «Z» P rfl
  have:IsLocalHom (algebraMap A B):=
    Localization.isLocalHom_localRingHom P «Z» extendJets rfl
  have:Module.FaithfullyFlat A B:=Module.FaithfullyFlat.of_flat_of_isLocalHom
  have he (a:NativeJets):e (algebraMap NativeJets A a) = algebraMap GeoJets B (extendJets a):=
    Localization.localRingHom_to_map P «Z» extendJets rfl a
  have hj: (I.map (algebraMap NativeJets A)).map (algebraMap A B) =
      (I.map extendJets).map (algebraMap GeoJets B):=by
    rw [Ideal.map_map,Ideal.map_map]
    exact congrArg (fun f => I.map f) (RingHom.ext he)
  have h:=length_map_ge (A:=A) (B:=B) (I.map (algebraMap NativeJets A))
  rw [hj] at h
  exact h

theorem native_length_one (hp:P.IsPrime)
    (hz: «Z».IsPrime) (over: «Z».comap extendJets = P) (hi:I.map extendJets ≤ «Z»)
    (hlen:cycleLength (I.map extendJets) «Z» hz = 1) :
    lengthAt I P hp = 1:=by
  refine le_antisymm ((native_length_le I hp hz over).trans_eq hlen) ?_
  exact cycleLength_pos ((Ideal.map_le_iff_le_comap.mp hi).trans_eq over)

/-- The surface equality here is the nonsplit conclusion of Part26. -/
theorem simple_cut_native {J:Ideal NativeJets} {«X» :Ideal GeoJets} (eq:J.map extendJets = «X»)
    (hp:P.IsPrime) (hz: «Z».IsPrime) (over: «Z».comap extendJets = P)
    (incl: «X» ⊔ Ideal.span {extendJets q} ≤ «Z»)
    (hlen:cycleLength («X» ⊔ Ideal.span {extendJets q}) «Z» hz = 1) :
    lengthAt (J ⊔ Ideal.span {q}) P hp = 1:=by
  apply native_length_one hp hz over
  · rwa [Ideal.map_sup,eq,Ideal.map_span,Set.image_singleton]
  · rwa [Ideal.map_sup,eq,Ideal.map_span,Set.image_singleton]

theorem pair_length_le (hp:P.IsPrime) (hz: «Z».IsPrime) (over: «Z».comap extendJets = P) :
    pairLength P hp g q ≤ cycleLength (Ideal.span {extendJets g,extendJets q}) «Z» hz:=by
  have h:=native_length_le (Ideal.span {g,q}) hp hz over
  rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton] at h
  exact h

end Length

open Koala6978.Jet4.AlgGeo (frobeniusIdeal pow_mem_frobeniusIdeal
  frobeniusIdeal_isPrimary frobeniusIdeal_map_eq_of_charP k1_p_prime
  FrobSpace frobCoord frobCoord_mem_of_mem_frobeniusIdeal
  mem_frobeniusIdeal_of_forall_frobCoord_mem frobCoord_mul_pow)
open IsLocalRing

local instance primeChar:Fact (Nat.Prime K1.p):= ⟨k1_p_prime⟩
local instance jetChar:CharP GeoJets K1.p:=
  charP_of_injective_ringHom (MvPolynomial.C_injective (σ:=Fin 4) (R:=GeoField)) K1.p

section Taylor

local instance lineChar:CharP (Polynomial GeoJets) K1.p:=
  charP_of_injective_ringHom (Polynomial.C_injective (R:=GeoJets)) K1.p

private def line:GeoJets →+* Polynomial GeoJets:=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C) fun j =>
    Polynomial.C (MvPolynomial.X j) + if j = 3 then Polynomial.X else 0

private theorem line_zero (F:GeoJets): (line F).coeff 0 = F:=by
  let ev:= (Polynomial.constantCoeff (R:=GeoJets)).comp line
  change ev F = (RingHom.id GeoJets) F
  have he:ev = RingHom.id _:=by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [ev,line]
    · intro j
      by_cases h:j = 3 <;> simp [ev,line,h]
  rw [he]

private theorem line_one (F:GeoJets): (line F).coeff 1 = pderiv 3 F:=by
  induction F using MvPolynomial.induction_on with
  | C c => simp [line]
  | add P Q hp hq => simp [hp,hq]
  | mul_X P j hp =>
    have ht:line (MvPolynomial.X j) = Polynomial.C (MvPolynomial.X j) +
        (if j = 3 then Polynomial.X else 0):=
      MvPolynomial.eval₂Hom_X' _ _ _
    rw [map_mul,ht,mul_comm (line P),add_mul,Polynomial.coeff_add,
      Polynomial.coeff_C_mul,hp,MvPolynomial.pderiv_mul,
      mul_comm (MvPolynomial.X j:GeoJets) (pderiv 3 P)]
    by_cases h:j = 3
    · rw [ite_eq_left h]
      subst j
      have h1: (Polynomial.X * line P).coeff 1 = P:=
        (Polynomial.coeff_X_mul (line P) 0).trans (line_zero P)
      rw [h1,MvPolynomial.pderiv_X_self,mul_one]
    · rw [ite_eq_right h,zero_mul,Polynomial.coeff_zero,MvPolynomial.pderiv_X_of_ne h,
        mul_zero]

/-- The coefficient of the first surviving term of the translated product.
The test ideal is arbitrary and may have nilpotents in its quotient. -/
private theorem peel_frobenius (I:Ideal GeoJets) (e:ℕ) (f z:GeoJets)
    (h:f ^ (K1.p ^ e - 1) * z ∈ frobeniusIdeal I (K1.p ^ e)) :
    (pderiv 3 f) ^ (K1.p ^ e - 1) * z ∈
      frobeniusIdeal I (K1.p ^ e) ⊔ Ideal.span {f}:=by
  let q:=K1.p ^ e
  let J:=frobeniusIdeal I q ⊔ Ideal.span {f}
  let π:=Ideal.Quotient.mk J
  let T:= (Polynomial.mapRingHom π).comp line
  have coeff (a:GeoJets) (n:ℕ): (T a).coeff n = π ((line a).coeff n):=
    Polynomial.coeff_map _ _
  have val0 (a:GeoJets): (T a).coeff 0 = π a:=by rw [coeff,line_zero]
  have div (x:GeoJets) (hx:x ∈ frobeniusIdeal I q) :
      Polynomial.X ^ q ∣ T x:=by
    refine Submodule.span_induction
      (p:=fun a _ => Polynomial.X ^ q ∣ T a) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨a,ha,rfl⟩
      obtain ⟨v,hv⟩:=Polynomial.X_dvd_iff.mpr
        (show (line a - Polynomial.C a).coeff 0 = 0 by simp [line_zero])
      have he:line a = Polynomial.X * v + Polynomial.C a:=sub_eq_iff_eq_add.mp hv
      have ha0:π (a ^ q) = 0:=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left (pow_mem_frobeniusIdeal ha q))
      change Polynomial.X ^ q ∣ (line (a ^ q)).map π
      rw [map_pow,he,show (Polynomial.X * v + Polynomial.C a) ^ q =
        (Polynomial.X * v) ^ q + (Polynomial.C a) ^ q from by unfold q; rw [add_pow_char_pow],
        mul_pow,← map_pow Polynomial.C a q,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
        Polynomial.map_X,Polynomial.map_C,ha0,map_zero,add_zero]
      exact dvd_mul_right _ _
    · rw [map_zero]
      exact dvd_zero _
    · intro a b _ _ ha hb
      rw [map_add]
      exact dvd_add ha hb
    · intro a b _ hb
      rw [smul_eq_mul,map_mul]
      exact hb.trans (dvd_mul_left _ _)
  have hf:π f = 0:=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  obtain ⟨v,hv⟩:=Polynomial.X_dvd_iff.mpr
    (show (T f).coeff 0 = 0 by rw [val0,hf])
  have hv0:v.coeff 0 = π (pderiv 3 f):=by
    rw [← line_one,← coeff,hv]
    exact (Polynomial.coeff_X_mul v 0).symm
  let r:=q - 1
  obtain ⟨u,hu⟩:=div (f ^ r * z) h
  have hq:r < q:=Nat.sub_lt (pow_pos k1_p_prime.pos e) Nat.one_pos
  have hz: (T (f ^ r * z)).coeff r = 0:=by
    rw [hu,Polynomial.coeff_X_pow_mul',if_neg (not_le.mpr hq)]
  rw [map_mul,map_pow,hv,mul_pow,mul_assoc] at hz
  have hcoeff:=Polynomial.coeff_X_pow_mul (v ^ r * T z) r 0
  rw [zero_add] at hcoeff
  rw [hcoeff] at hz
  change Polynomial.constantCoeff (v ^ r * T z) = 0 at hz
  rw [map_mul,map_pow] at hz
  change v.coeff 0 ^ r * (T z).coeff 0 = 0 at hz
  rw [hv0,val0] at hz
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change π ((pderiv 3 f) ^ r * z) = 0
  rw [map_mul,map_pow]
  exact hz

/-- A coordinate outside M supplies a unit modulo the mark. -/
private theorem frobenius_colon (M I:Ideal GeoJets) (e:ℕ) (x z:GeoJets)
    (hx: ∀ a,x * a ∈ I → a ∈ M)
    (h:x ^ (K1.p ^ e) * z ∈ frobeniusIdeal I (K1.p ^ e)) :
    z ∈ frobeniusIdeal M (K1.p ^ e):=by
  let b:=Module.Basis.ofVectorSpace GeoField (FrobSpace GeoField K1.p e)
  refine mem_frobeniusIdeal_of_forall_frobCoord_mem K1.p e b M fun j a => ?_
  have hc:=frobCoord_mem_of_mem_frobeniusIdeal K1.p e b j a I h
  rw [frobCoord_mul_pow] at hc
  exact hx _ hc

end Taylor

section Charts
variable (M:Ideal GeoJets) [M.IsPrime] (f:GeoJets)

private theorem chart_unit {s:GeoJets} (hs:s ∉ M):IsUnit (chartMap M f s):=
  ((IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime M) M s).mpr hs).map
    (Ideal.Quotient.mk ((Ideal.span {f}).map (algebraMap GeoJets (Localization.AtPrime M))))

private theorem chart_fraction (x:ChartRing M f) :
    ∃ a b:GeoJets,b ∉ M ∧ x * chartMap M f b = chartMap M f a:=by
  let L:=Localization.AtPrime M
  let j:=algebraMap GeoJets L
  let π:=Ideal.Quotient.mk ((Ideal.span {f}).map j)
  obtain ⟨u,hu⟩:= (show Function.Surjective π from Ideal.Quotient.mk_surjective) x
  obtain ⟨⟨a,b⟩,he⟩:=IsLocalization.surj M.primeCompl u
  refine ⟨a,b.val,b.property,?_⟩
  change u * j b.val = j a at he
  change x * π (j b.val) = π (j a)
  rw [← hu,← map_mul,he]

private theorem chart_map_comap (J:Ideal (ChartRing M f)) :
    (J.comap (chartMap M f)).map (chartMap M f) = J:=by
  refine le_antisymm Ideal.map_comap_le ?_
  intro x hx
  obtain ⟨a,b,hb,he⟩:=chart_fraction M f x
  apply (Ideal.unit_mul_mem_iff_mem _ (chart_unit M f hb)).mp
  rw [mul_comm,he]
  exact Ideal.mem_map_of_mem _ (show a ∈ J.comap (chartMap M f) from
    show chartMap M f a ∈ J by rw [← he]; exact J.mul_mem_right _ hx)

/-- Clear both the point denominator and the chart equation. -/
private theorem chart_clear (I:Ideal GeoJets) (z:GeoJets)
    (h:chartMap M f z ∈ I.map (chartMap M f)) :
    ∃ s ∉ M,s * z ∈ I ⊔ Ideal.span {f}:=by
  let L:=Localization.AtPrime M
  let j:=algebraMap GeoJets L
  let π:=Ideal.Quotient.mk ((Ideal.span {f}).map j)
  change π (j z) ∈ I.map (π.comp j) at h
  rw [← Ideal.map_map,← Ideal.mem_comap,Ideal.comap_map_of_surjective π
    Ideal.Quotient.mk_surjective,← RingHom.ker_eq_comap_bot,Ideal.mk_ker,
    ← Ideal.map_sup] at h
  exact (IsLocalization.algebraMap_mem_map_algebraMap_iff M.primeCompl L _ z).mp h

private theorem chart_char [Nontrivial (ChartRing M f)]:CharP (ChartRing M f) K1.p:=
  charP_of_injective_ringHom ((chartMap M f).comp (C:GeoField →+* GeoJets)).injective K1.p

private theorem frob_le_pow {A:Type*} [CommRing A] (J:Ideal A) (q:ℕ) :
    frobeniusIdeal J q ≤ J ^ q:=by
  apply Ideal.span_le.mpr
  rintro _ ⟨x,hx,rfl⟩
  exact Ideal.pow_mem_pow hx q

-- Keep the target ring fixed even when it is itself defined using the span of f.
private theorem map_mem_of_killed_generator {R S:Type*} [CommRing R] [CommRing S]
    (φ:R →+* S) {f z:R} {I:Ideal R} (hf:φ f = 0)
    (hz:z ∈ I ⊔ Ideal.span {f}):φ z ∈ I.map φ:=by
  obtain ⟨a,ha,b,hb,he⟩:=Submodule.mem_sup.mp hz
  obtain ⟨v,rfl⟩:=Ideal.mem_span_singleton.mp hb
  rw [← he,map_add,map_mul,hf,zero_mul,add_zero]
  exact Ideal.mem_map_of_mem _ ha

private theorem chart_bound [Nontrivial (ChartRing M f)]
    (hs:pderiv 3 f ∉ M) (J:Ideal (ChartRing M f)) (e:ℕ) (x z:GeoJets)
    (hx:chartMap M f x ∉ J)
    (h: (chartMap M f x) ^ (K1.p ^ e) * chartMap M f z ∈ frobeniusIdeal J (K1.p ^ e)) :
    chartMap M f z ∈ (M.map (chartMap M f)) ^ (K1.p ^ e):=by
  let φ:=chartMap M f
  let q:=K1.p ^ e
  let I:=J.comap φ
  have hq:0 < q:=pow_pos k1_p_prime.pos e
  have:CharP (ChartRing M f) K1.p:=chart_char M f
  have hm:φ (x ^ q * z) ∈ (frobeniusIdeal I q).map φ:=by
    rw [map_mul,map_pow,← frobeniusIdeal_map_eq_of_charP K1.p φ I e,
      show I.map φ = J from chart_map_comap M f J]
    exact h
  obtain ⟨s,hsm,hsz⟩:=chart_clear M f _ _ hm
  have hf:f ∈ I:=by
    change φ f ∈ J
    rw [show φ f = 0 from chart_zero M f]
    exact J.zero_mem
  have hprod:x ^ q * (f ^ (q-1) * (s*z)) ∈ frobeniusIdeal I q:=by
    rw [show x ^ q * (f ^ (q-1) * (s*z)) = f ^ (q-1) * (s * (x ^ q * z)) by ring]
    obtain ⟨a,ha,b,hb,he⟩:=Submodule.mem_sup.mp hsz
    obtain ⟨v,rfl⟩:=Ideal.mem_span_singleton.mp hb
    rw [← he,mul_add,← mul_assoc _ f v,← pow_succ,Nat.sub_add_cancel hq]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ ha)
      (Ideal.mul_mem_right _ _ (pow_mem_frobeniusIdeal hf q))
  have hcol (a:GeoJets) (ha:x * a ∈ I):a ∈ M:=by
    by_contra hna
    apply hx
    apply (Ideal.unit_mul_mem_iff_mem J (chart_unit M f hna)).mp
    rw [← map_mul,mul_comm]
    exact ha
  have hsub:=peel_frobenius M e f (s*z) (frobenius_colon M I e x _ hcol hprod)
  have hmap:=map_mem_of_killed_generator φ (chart_zero M f) hsub
  rw [map_mul,map_pow,map_mul] at hmap
  have hle: (frobeniusIdeal M q).map φ ≤ (M.map φ) ^ q:=by
    rw [← Ideal.map_pow]
    exact Ideal.map_mono (frob_le_pow M q)
  exact (Ideal.unit_mul_mem_iff_mem _ (chart_unit M f hsm)).mp
    ((Ideal.unit_mul_mem_iff_mem _ ((chart_unit M f hs).pow (q-1))).mp (hle hmap))

/-- A fixed nonzero multiplier cannot put all high Frobenius powers of an
element into the Frobenius powers of an ideal unless that ideal contains it. -/
theorem chart_closed [IsDomain (ChartRing M f)] (hs:pderiv 3 f ∉ M)
    (J:Ideal (ChartRing M f)) (x c:ChartRing M f) (hc:c ≠ 0)
    (h: ∀ e:ℕ,x ^ (K1.p ^ e) * c ∈ frobeniusIdeal J (K1.p ^ e)):x ∈ J:=by
  let A:=ChartRing M f
  let φ:=chartMap M f
  let L:=Localization.AtPrime M
  let j:=algebraMap GeoJets L
  let π:L →+* A:=Ideal.Quotient.mk ((Ideal.span {f}).map j)
  have:IsLocalRing A:= .of_surjective' π Ideal.Quotient.mk_surjective
  have:IsLocalHom π:= .of_surjective π Ideal.Quotient.mk_surjective
  have hm:M.map φ = maximalIdeal A:=by
    change M.map (π.comp j) = maximalIdeal A
    rw [← Ideal.map_map,show M.map j = maximalIdeal L from
      IsLocalization.AtPrime.map_eq_maximalIdeal M L,map_maximalIdeal_of_surjective π
        Ideal.Quotient.mk_surjective]
  by_contra hx
  obtain ⟨u,a,ha,eu⟩:=chart_fraction M f x
  obtain ⟨v,b,hb,ev⟩:=chart_fraction M f c
  have hu:φ u ∉ J:=by
    intro hmem
    apply hx
    apply (Ideal.unit_mul_mem_iff_mem J (chart_unit M f ha)).mp
    rw [mul_comm,eu]
    exact hmem
  apply hc
  apply Ideal.mem_bot.mp
  rw [← Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal A)
    (maximalIdeal.isMaximal A).ne_top,Ideal.mem_iInf]
  intro e
  have hq:e < K1.p ^ e:=Nat.lt_pow_self k1_p_prime.one_lt
  apply Ideal.pow_le_pow_right hq.le
  rw [← hm]
  apply (Ideal.unit_mul_mem_iff_mem _ (chart_unit M f hb)).mp
  rw [mul_comm,ev]
  apply chart_bound M f hs J e u v hu
  rw [← eu,← ev,mul_pow,mul_mul_mul_comm]
  exact Ideal.mul_mem_right _ _ (h e)

end Charts

section Reduction
variable {A:Type*} [CommRing A] [IsLocalRing A]

/-- A relation between q+1 elements of an ideal with at most q generators,
modulo the maximal ideal times the ideal. -/
private theorem relation {ι:Type*} [Fintype ι] {q:ℕ} (hcard:Fintype.card ι ≤ q)
    (I:Ideal A) (a:ι → A) (hgen:Ideal.span (Set.range a) = I)
    (v:Fin (q+1) → A) (hv: ∀ i,v i ∈ I) :
    ∃ c:Fin (q+1) → A,(∃ i,residue A (c i) ≠ 0) ∧
      (∑ i,c i * v i) ∈ maximalIdeal A * I:=by
  classical
  let k:=ResidueField A
  have hrep (i): ∃ b:ι → A,∑ j,b j * a j = v i:=by
    apply Ideal.mem_span_range_iff_exists_fun.mp
    rw [hgen]
    exact hv i
  choose b hb using hrep
  let B:Fin (q+1) → ι → k:=fun i j => residue A (b i j)
  have hlin: ¬ LinearIndependent k B:=by
    intro h
    have hc:q + 1 ≤ Fintype.card ι:=by
      simpa only [Fintype.card_fin,Module.finrank_pi] using h.fintype_card_le_finrank
    omega
  rw [Fintype.linearIndependent_iff] at hlin
  push Not at hlin
  obtain ⟨r,hr,i,hi⟩:=hlin
  choose c hc using fun j => residue_surjective (R:=A) (r j)
  refine ⟨c,⟨i,by rw [hc]; exact hi⟩,?_⟩
  have he: ∑ i,c i * v i = ∑ j,(∑ i,c i * b i j) * a j:=by
    simp_rw [← hb,Finset.mul_sum,Finset.sum_mul,mul_assoc]
    exact Finset.sum_comm
  rw [he]
  refine Ideal.sum_mem _ fun j _ => Ideal.mul_mem_mul ?_ ?_
  · rw [← residue_eq_zero_iff,map_sum]
    have h:=congrFun hr j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at h
    simp only [map_mul,hc]
    exact h
  · rw [← hgen]
    exact Ideal.subset_span (Set.mem_range_self j)

private theorem unit_value [Infinite (ResidueField A)] {q:ℕ}
    (c:Fin (q+1) → A) (hc: ∃ i,residue A (c i) ≠ 0) :
    ∃ t:A,IsUnit (∑ i,c i * t ^ i.val):=by
  classical
  let P:=FrobeniusLocator.Principal.assemble (fun i => residue A (c i))
  obtain ⟨i,hi⟩:=hc
  have hP:P ≠ 0:=by
    intro he
    have h:P.coeff i.val = residue A (c i):=
      FrobeniusLocator.Principal.assemble_coeff _ i
    rw [he,Polynomial.coeff_zero] at h
    exact hi h.symm
  obtain ⟨u,hu⟩:=Infinite.exists_notMem_finset P.roots.toFinset
  obtain ⟨t,ht⟩:=residue_surjective (R:=A) u
  refine ⟨t,?_⟩
  by_contra hnu
  have hz:= (residue_eq_zero_iff _).mpr
    (show (∑ j,c j * t ^ j.val) ∈ maximalIdeal A from hnu)
  apply hu
  rw [Multiset.mem_toFinset,Polynomial.mem_roots hP,Polynomial.IsRoot.def]
  simp only [map_sum,map_mul,map_pow,ht] at hz
  simpa only [P,FrobeniusLocator.Principal.assemble,Polynomial.eval_finsetSum,
    Polynomial.eval_monomial,mul_comm] using hz

/-- A homogeneous substitution modulo the line x - t y keeps the other
q-1 factors inside I. -/
private theorem line_error {I:Ideal A} {x y:A} (hx:x ∈ I) (hy:y ∈ I)
    (t:A) (n:ℕ) :
    ∃ a ∈ I ^ n,x ^ (n+1) - (t*y) ^ (n+1) = (x-t*y)*a:=by
  induction n with
  | zero => exact ⟨1,by simp [Ideal.one_eq_top],by simp⟩
  | succ n ih =>
    obtain ⟨a,ha,he⟩:=ih
    refine ⟨x ^ (n+1) + a * (t*y),Ideal.add_mem _ (Ideal.pow_mem_pow hx _) ?_,?_⟩
    · rw [pow_succ]
      exact Ideal.mul_mem_mul ha (I.mul_mem_left _ hy)
    · rw [pow_succ x (n+1),pow_succ (t*y) (n+1),mul_add,← mul_assoc _ a,← he]
      ring

private theorem line_relation [Infinite (ResidueField A)]
    {ι:Type*} [Fintype ι] {q:ℕ} (hcard:Fintype.card ι ≤ q) (I:Ideal A)
    (a:ι → A) (hgen:Ideal.span (Set.range a) = I ^ q)
    (x y:A) (hx:x ∈ I) (hy:y ∈ I) :
    ∃ t:A,y ^ q ∈ Ideal.span {x-t*y} * I ^ (q-1) ⊔ maximalIdeal A * I ^ q:=by
  let v:Fin (q+1) → A:=fun i => x ^ i.val * y ^ (q-i.val)
  have hv (i):v i ∈ I ^ q:=by
    have h:=Ideal.mul_mem_mul (Ideal.pow_mem_pow hx i.val)
      (Ideal.pow_mem_pow hy (q-i.val))
    rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)] at h
    exact h
  obtain ⟨c,hc,hs⟩:=relation hcard (I ^ q) a hgen v hv
  obtain ⟨t,ht⟩:=unit_value c hc
  let J:=Ideal.span {x-t*y} * I ^ (q-1)
  have hdiff (i:Fin (q+1)):v i - t ^ i.val * y ^ q ∈ J:=by
    have hi:i.val ≤ q:=Nat.le_of_lt_succ i.isLt
    have eq:v i - t ^ i.val * y ^ q =
        (x ^ i.val - (t*y) ^ i.val) * y ^ (q-i.val):=by
      dsimp only [v]
      rw [sub_mul,mul_pow,mul_assoc (t ^ i.val),← pow_add,Nat.add_sub_of_le hi]
    rw [eq]
    cases h:i.val with
    | zero => simp
    | succ n =>
      obtain ⟨b,hb,he⟩:=line_error hx hy t n
      rw [he,mul_assoc]
      apply Ideal.mem_span_singleton_mul.mpr
      refine ⟨_,?_,rfl⟩
      have hmul:=Ideal.mul_mem_mul hb (Ideal.pow_mem_pow hy (q-(n+1)))
      rw [← pow_add,show n + (q-(n+1)) = q-1 by omega] at hmul
      exact hmul
  have herr: (∑ i,c i * v i) - (∑ i,c i * t ^ i.val) * y ^ q ∈ J:=by
    rw [Finset.sum_mul,← Finset.sum_sub_distrib]
    apply J.sum_mem
    intro i _
    rw [mul_assoc,← mul_sub]
    exact J.mul_mem_left _ (hdiff i)
  refine ⟨t,(Ideal.unit_mul_mem_iff_mem _ ht).mp ?_⟩
  exact (Submodule.sub_mem_iff_right _ (Ideal.mem_sup_right hs)).mp (Ideal.mem_sup_left herr)

/-- For one large Frobenius exponent the number of generators of I^q is
bounded by the number of generators of I. -/
private theorem line_reduction [Infinite (ResidueField A)] [IsNoetherianRing A]
    [CharP A K1.p] (I:Ideal A)
    (hf: ∀ e:ℕ,I ^ (K1.p ^ e) ≤ frobeniusIdeal I (K1.p ^ e)) :
    ∃ q:ℕ,0 < q ∧ ∀ x ∈ I,∀ y ∈ I,
      ∃ t:A,y ^ q ∈ Ideal.span {x-t*y} * I ^ (q-1) ⊔ maximalIdeal A * I ^ q:=by
  classical
  obtain ⟨s,hs⟩:= (IsNoetherian.noetherian I: (I:Submodule A A).FG)
  let u:s → A:=fun i => i.val
  have hspan:Ideal.span (Set.range u) = I:=by
    have he:Set.range u = (s:Set A):=by
      ext a
      exact ⟨by rintro ⟨b,rfl⟩; exact b.property,fun h => ⟨⟨a,h⟩,rfl⟩⟩
    rw [he]
    exact hs
  let e:=Fintype.card s
  let q:=K1.p ^ e
  let a:s → A:=fun i => (u i) ^ q
  let J:=Ideal.span (Set.range a)
  have hq:0 < q:=pow_pos k1_p_prime.pos e
  have hJI:J = I ^ q:=by
    refine le_antisymm (Ideal.span_le.mpr ?_) ((hf e).trans (Ideal.span_le.mpr ?_))
    · rintro _ ⟨i,rfl⟩
      change (u i)^q ∈ I ^ q
      apply Ideal.pow_mem_pow
      rw [← hspan]
      exact Ideal.subset_span (Set.mem_range_self i)
    · rintro _ ⟨z,hz,rfl⟩
      rw [← hspan] at hz
      refine Submodule.span_induction (p:=fun x _ => x ^ q ∈ J) ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨i,rfl⟩
        exact Ideal.subset_span (show a i ∈ Set.range a from ⟨i,rfl⟩)
      · rw [zero_pow hq.ne']
        exact J.zero_mem
      · intro x y _ _ hx hy
        unfold q
        rw [add_pow_char_pow]
        exact J.add_mem hx hy
      · intro x y _ hy
        rw [smul_eq_mul,mul_pow]
        exact J.mul_mem_left _ hy
  have hcard:Fintype.card s ≤ q:= (Nat.lt_pow_self k1_p_prime.one_lt:e < K1.p ^ e).le
  exact ⟨q,hq,fun x hx y hy => line_relation hcard I a hJI x y hx hy⟩

private theorem spread {I J «Y» :Ideal A} {n:ℕ}
    (hr:I ^ (n+1) ≤ (J ⊔ «Y») * I ^ n) (hy: «Y» ≤ I) (k:ℕ) :
    I ^ (n+k+1) ≤ J * I ^ (n+k) ⊔ «Y» ^ (k+1) * I ^ n:=by
  induction k with
  | zero =>
    change I ^ (n+1) ≤ J * I ^ n ⊔ «Y» ^ 1 * I ^ n
    rw [pow_one,← Ideal.sup_mul]
    exact hr
  | succ k ih =>
    have hnext:I ^ (n+(k+1)+1) ≤ (J ⊔ «Y») * I ^ (n+(k+1)):=by
      rw [show n+(k+1)+1 = (n+1)+(k+1) by omega,pow_add,pow_add I n (k+1),
        ← mul_assoc]
      exact Ideal.mul_mono hr le_rfl
    refine hnext.trans ?_
    rw [Ideal.sup_mul]
    refine sup_le le_sup_left ((Ideal.mul_mono le_rfl ih).trans ?_)
    rw [Ideal.mul_sup,mul_left_comm «Y» J,← mul_assoc «Y» («Y» ^ (k+1)),← pow_succ']
    refine sup_le_sup (Ideal.mul_mono le_rfl ?_) le_rfl
    change «Y» * I ^ (n+k) ≤ I ^ (n+k+1)
    rw [pow_succ' I (n+k)]
    exact Ideal.mul_mono hy le_rfl

private theorem drop_generator [IsNoetherianRing A] {I J:Ideal A} {n k:ℕ} {y:A}
    (hy:y ∈ I) (hr:I ^ (n+1) ≤ (J ⊔ Ideal.span {y}) * I ^ n)
    (h:y ^ (k+1) ∈ J * I ^ k ⊔ maximalIdeal A * I ^ (k+1)) :
    I ^ (n+k+1) ≤ J * I ^ (n+k):=by
  apply Submodule.le_of_le_smul_of_le_jacobson_bot (I:=maximalIdeal A)
    (IsNoetherian.noetherian _)
  · exact (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge
  change I ^ (n+k+1) ≤ J * I ^ (n+k) ⊔ maximalIdeal A • I ^ (n+k+1)
  rw [smul_eq_mul]
  have hle:Ideal.span {y} ^ (k+1) ≤ J * I ^ k ⊔ maximalIdeal A * I ^ (k+1):=by
    rw [Ideal.span_singleton_pow]
    exact (Ideal.span_singleton_le_iff_mem _).mpr h
  refine (spread hr ((Ideal.span_singleton_le_iff_mem _).mpr hy) k).trans ?_
  refine sup_le le_sup_left ((Ideal.mul_mono hle le_rfl).trans ?_)
  rw [Ideal.sup_mul,mul_assoc J,mul_assoc (maximalIdeal A),← pow_add,← pow_add,
    Nat.add_comm k n,show k + 1 + n = n + k + 1 by omega]

/-- Repeatedly replace two members of a reduction by one. The relation
modulo the maximal ideal suffices by Nakayama. -/
private theorem one_generator [IsNoetherianRing A] (I:Ideal A) (k:ℕ)
    (h: ∀ x ∈ I,∀ y ∈ I,
      ∃ t:A,y ^ (k+1) ∈ Ideal.span {x-t*y} * I ^ k ⊔ maximalIdeal A * I ^ (k+1)) :
    ∃ a ∈ I,∃ n:ℕ,I ^ (n+1) ≤ Ideal.span {a} * I ^ n:=by
  classical
  suffices aux: ∀ (s:Finset A) (x:A) (n:ℕ),x ∈ I → (∀ y ∈ s,y ∈ I) →
      I ^ (n+1) ≤ (Ideal.span {x} ⊔ Ideal.span (s:Set A)) * I ^ n →
      ∃ a ∈ I,∃ d:ℕ,I ^ (d+1) ≤ Ideal.span {a} * I ^ d by
    obtain ⟨s,hs⟩:= (IsNoetherian.noetherian I: (I:Submodule A A).FG)
    have he:Ideal.span (s:Set A) = I:=hs
    apply aux s 0 0 I.zero_mem
    · intro a ha
      rw [← he]
      exact Ideal.subset_span ha
    · simp [he]
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro x n hx _ hr
    exact ⟨x,hx,n,by simpa using hr⟩
  | @insert y s _ ih =>
    intro x n hx hs hr
    have hy:=hs y (Finset.mem_insert_self _ _)
    obtain ⟨t,ht⟩:=h x hx y hy
    let J:=Ideal.span {x-t*y} ⊔ Ideal.span (s:Set A)
    have hj:Ideal.span {x} ⊔ Ideal.span (↑(insert y s):Set A) ≤ J ⊔ Ideal.span {y}:=by
      rw [Finset.coe_insert,Ideal.span_insert]
      have hy' :y ∈ J ⊔ Ideal.span {y}:=Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
      have hz:x - t*y ∈ J ⊔ Ideal.span {y}:=
        Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
      refine sup_le ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
        (sup_le le_sup_right (le_sup_right.trans le_sup_left))
      exact (Submodule.sub_mem_iff_left _ (Ideal.mul_mem_left _ t hy')).mp hz
    have hnext:I ^ (n+k+1) ≤ J * I ^ (n+k):=
      drop_generator hy (hr.trans (Ideal.mul_mono hj le_rfl))
        ((sup_le_sup (Ideal.mul_mono (show Ideal.span {x-t*y} ≤ J from le_sup_left)
          le_rfl) le_rfl) ht)
    exact ih (x-t*y) (n+k) (I.sub_mem hx (I.mul_mem_left t hy))
      (fun a ha => hs a (Finset.mem_insert_of_mem ha)) hnext

theorem principal_of_frobenius [IsDomain A] [IsNoetherianRing A]
    [Infinite (ResidueField A)] [CharP A K1.p] (I:Ideal A) (hi:I ≠ ⊥)
    (hf: ∀ e:ℕ,I ^ (K1.p ^ e) ≤ frobeniusIdeal I (K1.p ^ e))
    (hclosed: ∀ (J:Ideal A) (x c:A),c ≠ 0 →
      (∀ e:ℕ,x ^ (K1.p ^ e) * c ∈ frobeniusIdeal J (K1.p ^ e)) → x ∈ J) :
    ∃ a:A,I = Ideal.span {a}:=by
  obtain ⟨q,hq,h⟩:=line_reduction I hf
  cases q with
  | zero => exact (lt_irrefl _ hq).elim
  | succ k =>
    obtain ⟨a,ha,n,hn⟩:=one_generator I k h
    let J:=Ideal.span {a}
    have allPow (r:ℕ):I ^ (r+n) ≤ J ^ r * I ^ n:=by
      induction r with
      | zero => simp
      | succ r ih =>
        calc
          I ^ (r+1+n) = I ^ (r+n) * I:=by rw [Nat.add_right_comm,pow_succ]
          _ ≤ (J ^ r * I ^ n) * I:=Ideal.mul_mono ih le_rfl
          _ = J ^ r * I ^ (n+1):=by rw [mul_assoc,pow_succ]
          _ ≤ J ^ r * (J * I ^ n):=Ideal.mul_mono le_rfl hn
          _ = J ^ (r+1) * I ^ n:=by rw [pow_succ,mul_assoc]
    obtain ⟨b,hb,hne⟩: ∃ b ∈ I,b ≠ (0:A):=by
      by_contra! he
      exact hi (le_antisymm (fun x hx => Ideal.mem_bot.mpr (he x hx)) bot_le)
    refine ⟨a,le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr ha)⟩
    intro x hx
    apply hclosed J x (b ^ n) (pow_ne_zero n hne)
    intro e
    let q:=K1.p ^ e
    have hu:x ^ q * b ^ n ∈ I ^ (q+n):=by
      rw [pow_add]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hx q) (Ideal.pow_mem_pow hb n)
    have hj:x ^ q * b ^ n ∈ J ^ q:= (allPow q |>.trans Ideal.mul_le_left) hu
    change x ^ q * b ^ n ∈ Ideal.span {a} ^ q at hj
    rw [Ideal.span_singleton_pow] at hj
    exact ((Ideal.span_singleton_le_iff_mem _).mpr
      (pow_mem_frobeniusIdeal (I:=J) (Ideal.mem_span_singleton_self a) q)) hj

end Reduction

section Factorial

/-- The strict pigeonhole threshold is 2(q-1)+1. This saves exactly
one copy of the chart equation for the Taylor coefficient calculation. -/
private theorem sharp_power {R:Type*} [CommRing R] {m:Ideal R}
    {d q:ℕ} (hd:d ≤ 2) (hq:0 < q)
    {u:Fin d → R} (hu:Ideal.span (Set.range u) = m) :
    m ^ (q-1+q) ≤ frobeniusIdeal m q:=by
  classical
  have hspan (n:ℕ):m ^ n ≤
      Ideal.span {z:R | ∃ w:Fin n → Fin d,z = ∏ i,u (w i)}:=by
    induction n with
    | zero =>
      rw [pow_zero,Ideal.one_eq_top,top_le_iff,Ideal.eq_top_iff_one]
      exact Ideal.subset_span ⟨Fin.elim0,by simp⟩
    | succ n ih =>
      rw [pow_succ]
      refine (Ideal.mul_mono ih hu.ge).trans ?_
      rw [Ideal.span_mul_span,Ideal.span_le]
      rintro _ ⟨_,⟨w,rfl⟩,_,⟨j,rfl⟩,rfl⟩
      refine Ideal.subset_span ⟨Fin.snoc w j,?_⟩
      dsimp only
      rw [Fin.prod_univ_castSucc]
      simp [Fin.snoc]
  let N:=q-1+q
  refine (hspan N).trans (Ideal.span_le.mpr ?_)
  rintro _ ⟨w,rfl⟩
  have hsum: ∑ i:Fin d,(Finset.univ.filter fun j:Fin N => w j = i).card = N:=by
    have hcard:=Finset.card_eq_sum_card_fiberwise (f:=w) (s:=Finset.univ)
      (t:=Finset.univ) (fun j _ => Finset.mem_univ (w j))
    simpa using hcard.symm
  have hlt: ∑ _i:Fin d,(q-1) <
      ∑ i:Fin d,(Finset.univ.filter fun j:Fin N => w j = i).card:=by
    rw [hsum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    exact (Nat.mul_le_mul_right (q-1) hd).trans_lt (by unfold N; omega)
  obtain ⟨j,_,hj⟩:=Finset.exists_lt_of_sum_lt hlt
  let T:=Finset.univ.filter fun i:Fin N => w i = j
  have hT:q ≤ T.card:=by dsimp only [T]; omega
  obtain ⟨U,hUT,hU⟩:=Finset.exists_subset_card_eq hT
  have he: (∏ i ∈ U,u (w i)) = (u j) ^ q:=by
    have he' : (∏ i ∈ U,u (w i)) = ∏ _i ∈ U,u j:=
      Finset.prod_congr rfl fun i hi => congrArg u (Finset.mem_filter.mp (hUT hi)).2
    rw [he',Finset.prod_const,hU]
  have hprod: (∏ i:Fin N,u (w i)) =
      (∏ i ∈ U,u (w i)) * (∏ i ∈ Uᶜ,u (w i)):=by
    rw [← Finset.prod_union disjoint_compl_right,Finset.union_compl]
  have hmem:u j ∈ m:=hu.le (Ideal.subset_span (Set.mem_range_self j))
  rw [hprod,he]
  exact Ideal.mul_mem_right _ _ (pow_mem_frobeniusIdeal hmem q)

private theorem ambient_power {P:Ideal GeoJets} (hp:P.IsPrime) (hd:P.height ≤ 2)
    (e:ℕ) {f z:GeoJets} (hf:f ∈ P) (hz:z ∈ P ^ (K1.p ^ e)) :
    f ^ (K1.p ^ e - 1) * z ∈ frobeniusIdeal P (K1.p ^ e):=by
  let L:=Localization.AtPrime P
  let j:=algebraMap GeoJets L
  let q:=K1.p ^ e
  have hinj:Function.Injective j:=IsLocalization.injective L
    (le_nonZeroDivisors_of_noZeroDivisors fun h0 =>
      (Ideal.mem_primeCompl_iff.mp h0) P.zero_mem)
  have:CharP L K1.p:=charP_of_injective_ringHom hinj K1.p
  have hl:j (f ^ (q-1) * z) ∈ maximalIdeal L ^ (q-1+q):=by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P L,← Ideal.map_pow]
    apply Ideal.mem_map_of_mem
    rw [pow_add]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hf _) hz
  obtain ⟨d,hd',u,hu⟩:=Koala6978.Jet4.AlgGeo.exists_generators_maximalIdeal_of_height_le
    P (h:=2) (by simpa using hd)
  have ht:j (f ^ (q-1) * z) ∈ frobeniusIdeal (maximalIdeal L) (K1.p ^ e):=
    sharp_power hd' (pow_pos k1_p_prime.pos e) hu hl
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P L,
    frobeniusIdeal_map_eq_of_charP K1.p (algebraMap GeoJets L) P e] at ht
  obtain ⟨s,hs,hh⟩:= (IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl L
    (frobeniusIdeal P (K1.p ^ e)) _).mp ht
  exact frobeniusIdeal_isPrimary K1.p e hs hh

variable (M:Ideal GeoJets) [M.IsPrime] (f:GeoJets)

/-- At a height-two ambient prime, all products of q factors in the branch
ideal are generated on the chart by qth powers of individual factors. -/
theorem chart_power (hs:pderiv 3 f ∉ M) {P:Ideal GeoJets}
    (hp:P.IsPrime) (hf:f ∈ P) (hd:P.height ≤ 2) (e:ℕ) :
    (P.map (chartMap M f)) ^ (K1.p ^ e) ≤
      frobeniusIdeal (P.map (chartMap M f)) (K1.p ^ e):=by
  let φ:=chartMap M f
  let q:=K1.p ^ e
  rw [← Ideal.map_pow]
  apply Ideal.map_le_iff_le_comap.mpr
  intro z hz
  have h:=peel_frobenius P e f z (ambient_power hp hd e hf hz)
  have hm:=map_mem_of_killed_generator φ (chart_zero M f) h
  rw [map_mul,map_pow] at hm
  change φ z ∈ frobeniusIdeal (P.map φ) q
  apply (Ideal.unit_mul_mem_iff_mem _ ((chart_unit M f hs).pow (q-1))).mp
  exact Koala6978.Jet4.AlgGeo.map_frobeniusIdeal_le φ P q hm

/-- Principality at the mark. No regularity hypothesis is needed on the
branch itself. -/
theorem chart_principal [IsDomain (ChartRing M f)] (hs:pderiv 3 f ∉ M)
    {P:Ideal GeoJets} (hp:P.IsPrime) (hf:f ∈ P) (hd:P.height ≤ 2) :
    ∃ a,P.map (chartMap M f) = Ideal.span {a}:=by
  let A:=ChartRing M f
  let φ:=chartMap M f
  let L:=Localization.AtPrime M
  let π:L →+* A:=Ideal.Quotient.mk ((Ideal.span {f}).map (algebraMap GeoJets L))
  have:IsLocalRing A:= .of_surjective' π Ideal.Quotient.mk_surjective
  have:CharP A K1.p:=chart_char M f
  have:Infinite GenericField:=
    Infinite.of_injective _ (IsFractionRing.injective (Polynomial Geom) GenericField)
  have:Infinite GeoField:=
    Infinite.of_injective _ (algebraMap GenericField GeoField).injective
  let kmap:GeoField →+* ResidueField A:= (residue A).comp (φ.comp C)
  have:Infinite (ResidueField A):=Infinite.of_injective kmap kmap.injective
  by_cases h:P.map φ = ⊥
  · exact ⟨0,h.trans Ideal.span_singleton_zero.symm⟩
  exact principal_of_frobenius (P.map φ) h (chart_power M f hs hp hf hd)
    (chart_closed M f hs)

/-- A prime minimal over an irreducible element in the chart is obtained
by mapping a prime minimal over two equations in the ambient space. -/
private theorem chart_irreducible [IsDomain (ChartRing M f)] (hs:pderiv 3 f ∉ M)
    {x:ChartRing M f} (hx:Irreducible x):Prime x:=by
  let A:=ChartRing M f
  let φ:=chartMap M f
  let L:=Localization.AtPrime M
  let π:L →+* A:=Ideal.Quotient.mk ((Ideal.span {f}).map (algebraMap GeoJets L))
  have:IsLocalRing A:= .of_surjective' π Ideal.Quotient.mk_surjective
  let B:= (maximalIdeal A).comap φ
  have:B.IsPrime:=Ideal.comap_isPrime φ _
  obtain ⟨u,b,hb,hu⟩:=chart_fraction M f x
  have hle:Ideal.span {f,u} ≤ B:=by
    rw [Ideal.span_insert]
    apply sup_le
    · apply (Ideal.span_singleton_le_iff_mem B).mpr
      change φ f ∈ maximalIdeal A
      rw [show φ f = 0 from chart_zero M f]
      exact Ideal.zero_mem _
    · apply (Ideal.span_singleton_le_iff_mem B).mpr
      change chartMap M f u ∈ maximalIdeal A
      rw [← hu]
      exact Ideal.mul_mem_right _ _ (show x ∈ maximalIdeal A from hx.not_isUnit)
  obtain ⟨P,hP,hPB⟩:=Ideal.exists_minimalPrimes_le hle
  have hPM:P ≤ M:=by
    intro z hz
    by_contra hn
    exact (show φ z ∈ maximalIdeal A from hPB hz) (chart_unit M f hn)
  have hf:f ∈ P:=hP.le (Ideal.subset_span (by simp))
  have hd:P.height ≤ 2:=by
    have hcount: ({f,u}:Set GeoJets).ncard ≤ 2:=
      (Set.ncard_insert_le _ _).trans (by simp)
    exact (Ideal.height_le_ncard_of_mem_minimalPrimes_span (by simp) hP).trans
      (by exact_mod_cast hcount)
  obtain ⟨a,ha⟩:=chart_principal M f hs hP.isPrime hf hd
  have hp: (P.map φ).IsPrime:= (chart_prime M f hP.isPrime hPM hf).1
  have hxa:x ∈ P.map φ:=by
    apply (Ideal.unit_mul_mem_iff_mem _ (chart_unit M f hb)).mp
    rw [mul_comm,hu]
    exact Ideal.mem_map_of_mem _ (hP.le (Ideal.subset_span (by simp)))
  rw [ha,Ideal.mem_span_singleton] at hxa
  obtain ⟨y,hy⟩:=hxa
  have hna: ¬ IsUnit a:=fun h => hp.ne_top
    (Ideal.eq_top_of_isUnit_mem _ (ha.ge (Ideal.mem_span_singleton_self a)) h)
  have hunit:= (hx.isUnit_or_isUnit hy).resolve_left hna
  apply (Ideal.span_singleton_prime hx.ne_zero).mp
  rw [hy,Ideal.span_singleton_mul_right_unit hunit,← ha]
  exact hp

theorem chart_factorial [IsDomain (ChartRing M f)] (hs:pderiv 3 f ∉ M) :
    UniqueFactorizationMonoid (ChartRing M f):=by
  have hi {x:ChartRing M f}:Irreducible x ↔ Prime x:=
    ⟨chart_irreducible M f hs,fun h => h.irreducible⟩
  constructor <;> first | infer_instance | (intro x; exact hi)

end Factorial

/-- The exact domain and factorization instances required by Part26. -/
theorem mark_factorial {g:NativeJets} {S:Polynomial Geom}
    (hg:extendJets g ∈ markIdeal S) (hs:pderiv 3 (extendJets g) ∉ markIdeal S) :
    letI:=mark_domain hg hs
    UniqueFactorizationMonoid (MarkChart g S):=by
  letI: (markIdeal S).IsPrime:=RingHom.ker_isPrime (evalGeneric S)
  letI:IsDomain (MarkChart g S):=mark_domain hg hs
  exact chart_factorial (markIdeal S) (extendJets g) hs


section Degree

private theorem pow_le_of_length_ne_top {A:Type*} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] (J:Ideal A) (h:Module.length A (A ⧸ J) ≠ ⊤) :
    ∃ n:ℕ,maximalIdeal A ^ n ≤ J:=by
  have hl:IsFiniteLength A (A ⧸ J):=Module.length_ne_top_iff.mp h
  have:IsArtinianRing (A ⧸ J):=
    isArtinian_of_tower A (isFiniteLength_iff_isNoetherian_isArtinian.mp hl).2
  exact exists_maximalIdeal_pow_le_of_isArtinianRing_quotient J

private theorem minimal_of_finite_general {A:Type} [CommRing A] [IsNoetherianRing A]
    {I P:Ideal A} (hp:P.IsPrime) (hle:I ≤ P)
    (hfin: @Koala6978.Jet4.AlgGeo.cycleLength A _ I P hp ≠ ⊤) :
    I.IsMinimalPrime P:=by
  let L:=Localization.AtPrime P
  let j:=algebraMap A L
  let J:=I.map j
  obtain ⟨n,hn⟩:=pow_le_of_length_ne_top J hfin
  refine ⟨⟨hp,hle⟩,?_⟩
  intro Q hQ hQP x hx
  have h:j (x^n) ∈ J:=by
    rw [map_pow]
    exact hn (Ideal.pow_mem_pow
      ((IsLocalization.AtPrime.to_map_mem_maximal_iff L P _).mpr hx) n)
  obtain ⟨s,hs,hm⟩:= (IsLocalization.algebraMap_mem_map_algebraMap_iff
    P.primeCompl L I (x^n)).mp h
  exact hQ.1.mem_of_pow_mem n ((hQ.1.mem_or_mem (hQ.2 hm)).resolve_left (fun h => hs (hQP h)))

/-- Finite localized length and incidence recover minimality. This also
works for a cut pulled back from a single geometric branch. -/
theorem minimal_of_finite {I P:Ideal NativeJets} (hp:P.IsPrime) (hle:I ≤ P)
    (hfin:lengthAt I P hp ≠ ⊤):I.IsMinimalPrime P:=by
  exact minimal_of_finite_general hp hle hfin

/-- A length-one geometric test cuts the contracted surface properly at
the contracted prime, with exactly the same local length. -/
theorem simple_cut_minimal {J P:Ideal NativeJets} {«X» B:Ideal GeoJets}
    {q:NativeJets} (eq:J.map extendJets = «X») (hp:P.IsPrime)
    (hz:B.IsPrime) (over:B.comap extendJets = P) (incl: «X» ⊔ Ideal.span {extendJets q} ≤ B)
    (hlen:cycleLength («X» ⊔ Ideal.span {extendJets q}) B hz = 1) :
    (J ⊔ Ideal.span {q}).IsMinimalPrime P ∧ lengthAt (J ⊔ Ideal.span {q}) P hp = 1:=by
  have h:=simple_cut_native eq hp hz over incl hlen
  refine ⟨minimal_of_finite hp ?_ (h.trans_ne (by simp)),h⟩
  refine le_trans ?_ over.le
  rw [← Ideal.map_le_iff_le_comap,Ideal.map_sup,eq,Ideal.map_span,Set.image_singleton]
  exact incl

/-- Two successive first differences of the eventual Hilbert function
give the surface degree as a positive integer. -/
private theorem surface_coeff {P:Ideal GeoJets} (hp:P ≠ ⊤)
    (hd: (affineHilbertPolynomial P).natDegree = 2) :
    1 ≤ 2 * (affineHilbertPolynomial P).coeff 2:=by
  let H:=affineHilbertPolynomial P
  change H.natDegree = 2 at hd
  have evalH (x:ℚ):H.eval x = H.coeff 0 + H.coeff 1 * x + H.coeff 2 * x ^ 2:=by
    rw [Polynomial.eval_eq_sum_range,hd]
    norm_num [Finset.sum_range_succ]
  obtain ⟨n,hn⟩:=exists_eval_affineHilbertPolynomial P
  have h (i:ℕ):H.eval ((n+i:ℕ):ℚ) = affineHilbertFunction P (n+i):=
    hn _ (Nat.le_add_right ..)
  have hdiff:2 * H.coeff 2 =
      (affineHilbertFunction P (n+2):ℚ) - 2 * (affineHilbertFunction P (n+1):ℚ) +
      (affineHilbertFunction P (n+0):ℚ):=by
    rw [← h 0,← h 1,← h 2,evalH,evalH,evalH]
    push_cast
    ring
  let z:ℤ:= (affineHilbertFunction P (n+2):ℤ) -
    2 * (affineHilbertFunction P (n+1):ℤ) + (affineHilbertFunction P (n+0):ℤ)
  have hz: (z:ℚ) = 2 * H.coeff 2:=by
    rw [hdiff]
    push_cast [z] <;> rfl
  have hpos: (0:ℚ) < (z:ℚ):=by
    rw [hz]
    have hdeg:affineDegree P = 2 * H.coeff 2:=by
      change (H.natDegree.factorial:ℚ) * H.leadingCoeff = 2 * H.coeff 2
      rw [Polynomial.leadingCoeff,hd]
      norm_num
    rw [← hdeg]
    exact affineDegree_pos hp
  have hpz: (0:ℤ) < z:=by exact_mod_cast hpos
  change 1 ≤ 2 * H.coeff 2
  rw [← hz]
  exact_mod_cast (show (1:ℤ) ≤ z by omega)

private theorem regular_quotient {f u:GeoJets} (hrel:IsRelPrime f u) :
    IsLeftRegular (Ideal.Quotient.mk (Ideal.span {f}) u):=by
  apply isLeftRegular_iff_right_eq_zero_of_mul.mpr
  intro x hx
  obtain ⟨b,rfl⟩:=Ideal.Quotient.mk_surjective x
  rw [← map_mul,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton] at hx
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_span_singleton.mpr (hrel.dvd_of_dvd_mul_left hx))

private theorem surface_dim {f u:GeoJets} {P:Ideal GeoJets}
    (hf:f ≠ 0) (hrel:IsRelPrime f u)
    (hp: (Ideal.span {f} ⊔ Ideal.span {u}).IsMinimalPrime P) :
    (affineHilbertPolynomial P).natDegree = 2:=by
  have:P.IsPrime:=hp.isPrime
  let F:=Ideal.span {f}
  obtain ⟨B,hb,hbp⟩:=Ideal.exists_minimalPrimes_le (show F ≤ P from le_sup_left.trans hp.le)
  have:B.IsPrime:=hb.isPrime
  have hnu:u ∉ B:=by
    intro hu
    obtain ⟨y,hy,huy⟩:=Ideal.exists_mul_mem_of_mem_minimalPrimes hb hu
    apply hy
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply regular_quotient hrel
    change Ideal.Quotient.mk F u * Ideal.Quotient.mk F y = Ideal.Quotient.mk F u * 0
    rw [← map_mul,Ideal.Quotient.eq_zero_iff_mem.mpr huy,mul_zero]
  have hmin: (B ⊔ Ideal.span {u}).IsMinimalPrime P:=by
    refine ⟨⟨hp.isPrime,sup_le hbp (le_sup_right.trans hp.le)⟩,fun T hT ht => ?_⟩
    exact hp.2 ⟨hT.1,sup_le (hb.le.trans (le_sup_left.trans hT.2))
      (le_sup_right.trans hT.2)⟩ ht
  have h1:=natDegree_affineHilbertPolynomial_add_one_of_mem_minimalPrimes_span_singleton hf hb
  rw [Nat.card_fin] at h1
  have h2:=principalCut_natDegree_affineHilbertPolynomial_add_one hnu hmin
  omega

/-- The Bézout calculation bounds the *whole* local length. Both equations
may factor after scalar extension. -/
theorem geometric_length_bound {f u:GeoJets} {P:Ideal GeoJets}
    (hf:f ≠ 0) (hrel:IsRelPrime f u) (hp: (Ideal.span {f,u}).IsMinimalPrime P) :
    cycleLength (Ideal.span {f,u}) P hp.isPrime ≤ (↑(f.totalDegree * u.totalDegree):ℕ∞):=by
  classical
  have hp0:P.IsPrime:=hp.isPrime
  change cycleLength (Ideal.span {f,u}) P hp0 ≤ _
  rw [Ideal.span_insert] at hp ⊢
  let F:=Ideal.span {f}
  let J:=F ⊔ Ideal.span {u}
  have hF:F ≠ ⊤ :=ne_top_of_le_ne_top hp.isPrime.ne_top (le_sup_left.trans hp.le)
  have hd:=natDegree_affineHilbertPolynomial_span_singleton_add_one hf hF
  rw [Nat.card_fin] at hd
  change (affineHilbertPolynomial F).natDegree + 1 = 4 at hd
  have h3: (affineHilbertPolynomial F).natDegree = 3:=by omega
  have hcoeff:6 * (affineHilbertPolynomial F).leadingCoeff = (f.totalDegree:ℚ):=by
    have h:affineDegree F = (f.totalDegree:ℚ):=affineDegree_span_singleton hf
    unfold affineDegree at h
    rw [h3] at h
    norm_num at h
    exact h
  have hc:=principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le
    (I:=F) (regular_quotient hrel) (b:=u.totalDegree) le_rfl
  rw [h3] at hc
  norm_num at hc
  have hu:2 * (affineHilbertPolynomial J).coeff 2 ≤ (f.totalDegree:ℚ) * u.totalDegree:=by
    change 2 * (affineHilbertPolynomial (F ⊔ Ideal.span {u})).coeff 2 ≤ _
    nlinarith only [hc.2,congrArg (fun x:ℚ => x * u.totalDegree) hcoeff]
  obtain ⟨fin,budget⟩:=coefficient_budget_any 2 J hc.1
  have hlocal: (cycleWeight J P:ℚ) * (affineHilbertPolynomial P).coeff 2 ≤
      (affineHilbertPolynomial J).coeff 2:=by
    refine le_trans ?_ budget
    have hmem:P ∈ J.minimalPrimesFinset:=Ideal.mem_minimalPrimesFinset.mpr hp
    refine Finset.single_le_sum
      (f:=fun V => (cycleWeight J V:ℚ) * (affineHilbertPolynomial V).coeff 2) ?_ hmem
    intro V hv
    have hvd:= (natDegree_affineHilbertPolynomial_le_of_le
      (Ideal.mem_minimalPrimesFinset.mp hv).le).trans hc.1
    exact mul_nonneg (Nat.cast_nonneg _)
      (Polynomial.coeff_nonneg_of_natDegree_le_of_eventually_eval_natCast_nonneg
        hvd (eventually_eval_affineHilbertPolynomial_nonneg V))
  have hdeg:=surface_coeff hp.isPrime.ne_top (surface_dim hf hrel hp)
  have hl:=le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℚ) (cycleWeight J P)) hdeg
  have hw:cycleWeight J P ≤ f.totalDegree * u.totalDegree:=by
    exact_mod_cast (show (cycleWeight J P:ℚ) ≤ (f.totalDegree:ℚ) * u.totalDegree by
      linarith only [hl,hlocal,hu])
  have he: (↑(cycleWeight J P):ℕ∞) = cycleLength J P hp.isPrime:=by
    simp only [cycleWeight,dite_eq_left hp.isPrime]
    exact ENat.natCast_toNat (fin P hp)
  change cycleLength J P hp.isPrime ≤ _
  rw [← he]
  exact_mod_cast hw

end Degree

section Extension

open RingTheory.Sequence
open scoped Pointwise

private theorem top_dvd {R:Type*} [CommRing R] (f x:R) :
    x ∈ f • (⊤ :Submodule R R) ↔ f ∣ x:=by
  simp only [Submodule.mem_smul_pointwise_iff_exists,Submodule.mem_top,true_and,smul_eq_mul]
  exact exists_congr fun _ => eq_comm

/-- Flat transport of coprimality, including when both polynomials split. -/
private theorem rel_map {R S:Type*} [CommRing R] [CommRing S] [IsDomain R]
    [UniqueFactorizationMonoid R] [IsDomain S] [Algebra R S] [Module.Flat R S]
    {f u:R} (hf:algebraMap R S f ≠ 0) (hrel:IsRelPrime f u) :
    IsRelPrime (algebraMap R S f) (algebraMap R S u):=by
  let j:=algebraMap R S
  have hf0:f ≠ 0:=fun e => hf (by rw [e,map_zero])
  have hreg:IsWeaklyRegular R [f,u]:=by
    rw [isWeaklyRegular_cons_iff,isWeaklyRegular_singleton_iff]
    refine ⟨mul_right_injective₀ hf0,?_⟩
    apply (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mpr
    intro x hx
    exact (top_dvd f x).mpr (hrel.dvd_of_dvd_mul_left ((top_dvd f (u*x)).mp hx))
  have h:=hreg.of_flat (S:=S)
  change IsWeaklyRegular S [j f,j u] at h
  rw [isWeaklyRegular_cons_iff,isWeaklyRegular_singleton_iff] at h
  rintro a ⟨b,hb⟩ ⟨c,hc⟩
  have hprod:j u * b = j f * c:=by
    change algebraMap R S u * b = algebraMap R S f * c
    rw [hc,hb]
    ring
  have hdiv:j f ∣ b:= (top_dvd _ _).mp
    (mem_of_isSMulRegular_quotient_of_smul_mem h.2
      ((top_dvd _ _).mpr ⟨c,hprod⟩))
  obtain ⟨v,hv⟩:=hdiv
  have hb0:b ≠ 0:=right_ne_zero_of_mul (hb ▸ hf)
  have hu:a * v = 1:=mul_left_cancel₀ hb0 (by
    calc
      b * (a * v) = (a * b) * v:=by ring
      _ = b:=by rw [← hb]; exact hv.symm
      _ = b * 1:= (mul_one _).symm)
  exact ⟨⟨a,v,hu,by rw [mul_comm,hu]⟩,rfl⟩

theorem extend_injective:Function.Injective extendJets:=
  MvPolynomial.map_injective _ (algebraMap GenericField GeoField).injective

attribute [local instance] MvPolynomial.algebraMvPolynomial

theorem extend_rel {g q:NativeJets} (hg:g ≠ 0) (hrel:IsRelPrime g q) :
    IsRelPrime (extendJets g) (extendJets q):=by
  have:Module.Flat NativeJets GeoJets:=RingHom.flat_algebraMap_iff.mp flat_extend
  exact rel_map (R:=NativeJets) (S:=GeoJets) (f:=g) (u:=q)
    (fun e => hg (extend_injective (e.trans (map_zero _).symm))) hrel

theorem extend_degree (f:NativeJets): (extendJets f).totalDegree ≤ f.totalDegree:=
  Finset.sup_mono (support_map_subset _ _)

theorem extend_span (g q:NativeJets): (Ideal.span {g,q}).map extendJets =
    Ideal.span {extendJets g,extendJets q}:=by
  rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton]

theorem degree_bound {P:Ideal NativeJets} {B:Ideal GeoJets} {g q:NativeJets}
    (hp: (Ideal.span {g,q}).IsMinimalPrime P) (hg:g ≠ 0) (hrel:IsRelPrime g q)
    (hb:B.IsPrime) (over:B.comap extendJets = P) :
    cycleLength ((Ideal.span {g,q}).map extendJets) B hb ≤
      (↑(g.totalDegree * q.totalDegree):ℕ∞):=by
  have hm:=lift_minimal hp hb over
  rw [extend_span] at hm ⊢
  have h0:extendJets g ≠ 0:=fun e => hg (extend_injective (e.trans (map_zero _).symm))
  exact (geometric_length_bound h0 (extend_rel hg hrel) hm).trans
    (by exact_mod_cast Nat.mul_le_mul (extend_degree g) (extend_degree q))

/-- The native length is strictly positive and bounded by the product of
the original degrees, without requiring perfection of GenericField. -/
theorem native_length {P:Ideal NativeJets} {B:Ideal GeoJets} {g q:NativeJets}
    (hp: (Ideal.span {g,q}).IsMinimalPrime P) (hg:g ≠ 0) (hrel:IsRelPrime g q)
    (hb:B.IsPrime) (over:B.comap extendJets = P) :
    ∃ n:ℕ,pairLength P hp.isPrime g q = (n:ℕ∞) ∧
      0 < n ∧ n ≤ g.totalDegree * q.totalDegree:=by
  have hpos:1 ≤ pairLength P hp.isPrime g q:= @cycleLength_pos _ _ _ _ hp.isPrime hp.le
  have hle:pairLength P hp.isPrime g q ≤ (↑(g.totalDegree * q.totalDegree):ℕ∞):=
    (native_length_le _ hp.isPrime hb over).trans (degree_bound hp hg hrel hb over)
  let n:= (pairLength P hp.isPrime g q).toNat
  have he:pairLength P hp.isPrime g q = (n:ℕ∞):=
    (ENat.natCast_toNat (ne_of_lt (hle.trans_lt (ENat.natCast_lt_top _)))).symm
  rw [he] at hpos hle
  have pos:1 ≤ n:=by exact_mod_cast hpos
  exact ⟨n,he,pos,by exact_mod_cast hle⟩

end Extension

section Direction
open Koala6978.Jet4.AlgGeo (hasseDeriv hasseDeriv_zero coeff_hasseDeriv
  mem_maximalIdeal_pow_of_vanishesTo)

private theorem hasse_one (i:Fin 4) (f:GeoJets) :
    hasseDeriv (Finsupp.single i 1) f = pderiv i f:=by
  ext m
  rw [coeff_hasseDeriv,MvPolynomial.coeff_pderiv]
  have h: (∏ j:Fin 4,(m j + (Finsupp.single i 1) j).choose ((Finsupp.single i 1) j)) =
      m i + 1:=by
    rw [Finset.prod_eq_single i]
    · simp only [Finsupp.single_eq_same,Nat.choose_one_right]
    · intro j _ hji
      simp [Finsupp.single_eq_of_ne hji]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  simp only [h,Nat.cast_add,Nat.cast_one,mul_comm]

private theorem geometric_square (B:Ideal GeoJets) [B.IsPrime]
    {y:GeoJets} (hy:y ∈ B) (hd: ∀ i,pderiv i y ∈ B) :
    algebraMap GeoJets (Localization.AtPrime B) y ∈
      maximalIdeal (Localization.AtPrime B) ^ 2:=by
  apply mem_maximalIdeal_pow_of_vanishesTo
  intro a ha
  by_cases h:a = 0
  · rw [h,hasseDeriv_zero]
    exact hy
  obtain ⟨i,hi⟩: ∃ i,a i ≠ 0:=by
    by_contra! hall
    exact h (Finsupp.ext hall)
  change Koala6978.Jet4.AlgGeo.multiOrder a < 2 at ha
  rw [Koala6978.Jet4.AlgGeo.multiOrder_eq_sum_univ] at ha
  have hrest: ∑ j ∈ Finset.univ.erase i,a j = 0 ∧ a i = 1:=by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at ha
    omega
  have he:a = Finsupp.single i 1:=by
    ext j
    by_cases hj:j = i
    · rw [hj,Finsupp.single_eq_same,hrest.2]
    · rw [Finsupp.single_eq_of_ne hj]
      have hle:a j ≤ ∑ k ∈ Finset.univ.erase i,a k:=
        Finset.single_le_sum (f:=fun k => a k) (fun _ _ => Nat.zero_le _)
          (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩)
      exact Nat.eq_zero_of_le_zero (hle.trans_eq hrest.1)
  rw [he,hasse_one]
  exact hd i

private def geoDiff (f:GeoJets) (i:Fin 4):Derivation GeoField GeoJets GeoJets:=
  pderiv 3 f • (pderiv i:Derivation GeoField GeoJets GeoJets) -
  pderiv i f • (pderiv 3:Derivation GeoField GeoJets GeoJets)

private theorem geometric_direction {B:Ideal GeoJets} (hb:B.IsPrime)
    {f u:GeoJets} (hf:f ∈ B) (hu:u ∈ B)
    (hrel:IsRelPrime f u) (hs:pderiv 3 f ∉ B) :
    ∃ i:Fin 4,∃ x ∈ B,geoDiff f i x ∉ B:=by
  by_contra! hall
  let L:=Localization.AtPrime B
  let m:=maximalIdeal L
  let j:=algebraMap GeoJets L
  let I:=Ideal.span {j f}
  have hle:m ≤ I ⊔ m ^ 2:=by
    have hm:B.map j = m:=IsLocalization.AtPrime.map_eq_maximalIdeal B L
    refine hm.symm.trans_le (Ideal.map_le_iff_le_comap.mpr ?_)
    intro x hx
    let y:=pderiv 3 f * x - pderiv 3 x * f
    have hy:y ∈ B:=B.sub_mem (B.mul_mem_left _ hx) (B.mul_mem_left _ hf)
    have hdy (i:Fin 4):pderiv i y ∈ B:=by
      have e:pderiv i y =
          pderiv i (pderiv 3 f) * x - pderiv i (pderiv 3 x) * f + geoDiff f i x:=by
        dsimp only [y]
        rw [map_sub,pderiv_mul,pderiv_mul]
        simp only [geoDiff,_root_.sub_apply,_root_.smul_apply,smul_eq_mul]
        ring
      rw [e]
      exact B.add_mem (B.sub_mem (B.mul_mem_left _ hx) (B.mul_mem_left _ hf)) (hall i x hx)
    have hy2:j y ∈ m ^ 2:=geometric_square B hy hdy
    change j x ∈ I ⊔ m ^ 2
    apply (Ideal.unit_mul_mem_iff_mem _ ((IsLocalization.AtPrime.isUnit_to_map_iff L B _).mpr hs)).mp
    have hf' :j (pderiv 3 x * f) ∈ I:=by
      rw [map_mul]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    have hh:j y + j (pderiv 3 x * f) ∈ I ⊔ m ^ 2:=
      Ideal.add_mem _ (Ideal.mem_sup_right hy2) (Ideal.mem_sup_left hf')
    rw [← map_add,show y + pderiv 3 x * f = pderiv 3 f * x from sub_add_cancel _ _,map_mul] at hh
    exact hh
  have nak:m ≤ I:=by
    apply Submodule.le_of_le_smul_of_le_jacobson_bot (I:=m) (IsNoetherian.noetherian _)
    · exact (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge
    · change m ≤ I ⊔ m • m
      rw [smul_eq_mul,← pow_two]
      exact hle
  have hm:j u ∈ (Ideal.span {f}).map j:=by
    rw [Ideal.map_span,Set.image_singleton]
    exact nak ((IsLocalization.AtPrime.to_map_mem_maximal_iff L B u).mpr hu)
  obtain ⟨d,hd,hdu⟩:= (IsLocalization.algebraMap_mem_map_algebraMap_iff B.primeCompl L
    (Ideal.span {f}) u).mp hm
  exact hd (B.mem_of_dvd (hrel.dvd_of_dvd_mul_right (Ideal.mem_span_singleton.mp hdu)) hf)

private theorem geo_cast (B:Ideal GeoJets) [B.IsPrime] {n:ℕ}
    (hn:0 < n) (hlt:n < K1.p): (n:GeoJets) ∉ B:=by
  let ρ:= (Ideal.Quotient.mk B).comp (C:GeoField →+* GeoJets)
  intro h
  have he:ρ (n:GeoField) = ρ 0:=by
    rw [map_zero,map_natCast]
    simpa only [map_natCast] using
      (show Ideal.Quotient.mk B (n:GeoJets) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr h)
  exact (not_le_of_gt hlt) (Nat.le_of_dvd hn
    ((CharP.cast_eq_zero_iff GeoField K1.p n).mp (ρ.injective he)))

/-- At an invariant ideal any direction transverse to its radical forces
a chain of at least p strict steps. The induction uses only orders below p. -/
private theorem stable_length {I B:Ideal GeoJets} (hb:B.IsPrime) (hle:I ≤ B)
    (D:Derivation GeoField GeoJets GeoJets) (stable: ∀ y ∈ I,D y ∈ I)
    {x:GeoJets} (hx:x ∈ B) (hd:D x ∉ B) :
    (K1.p:ℕ∞) ≤ cycleLength I B hb:=by
  let L:=Localization.AtPrime B
  let j:=algebraMap GeoJets L
  let J:=I.map j
  let m:=maximalIdeal L
  let «Y» :=Ideal.span {j x}
  have out (n:ℕ) (hn:n < K1.p): ∀ s ∉ B,s * x ^ n ∉ I:=by
    induction n with
    | zero =>
      intro s hs
      rw [pow_zero,mul_one]
      exact fun h => hs (hle h)
    | succ n ih =>
      intro s hs h
      let t:=s * ((n+1:ℕ):GeoJets) * D x + x * D s
      have ht:t ∉ B:=by
        intro htB
        have hh:s * ((n+1:ℕ):GeoJets) * D x ∈ B:=
          (B.add_mem_iff_left (B.mul_mem_right (D s) hx)).mp htB
        have hh' := (hb.mem_or_mem hh).resolve_right hd
        exact geo_cast B (Nat.succ_pos n) hn ((hb.mem_or_mem hh').resolve_left hs)
      apply ih (Nat.lt_of_succ_lt hn) t ht
      have eq:D (s * x ^ (n+1)) = t * x ^ n:=by
        rw [D.leibniz,D.leibniz_pow]
        simp only [smul_eq_mul,nsmul_eq_mul,Nat.add_sub_cancel,pow_succ x n,t]
        ring
      rw [← eq]
      exact stable _ h
  have hno (n:ℕ) (hn:n < K1.p): ¬ «Y» ^ n ≤ J:=by
    intro h
    have hmem:j (x^n) ∈ I.map j:=by
      rw [map_pow]
      exact h (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self (j x)) n)
    obtain ⟨s,hs,hprod⟩:= (IsLocalization.algebraMap_mem_map_algebraMap_iff
      B.primeCompl L I (x^n)).mp hmem
    exact out n hn s hs hprod
  have hYm: «Y» ≤ m:= (Ideal.span_singleton_le_iff_mem _).mpr
    ((IsLocalization.AtPrime.to_map_mem_maximal_iff L B _).mpr hx)
  have step (n:ℕ) (hn:n < K1.p):J ⊔ «Y» ^ (n+1) < J ⊔ «Y» ^ n:=by
    refine lt_of_le_of_ne (sup_le_sup le_rfl (Ideal.pow_le_pow_right (Nat.le_succ n))) ?_
    intro he
    apply hno n hn
    apply Submodule.le_of_le_smul_of_le_jacobson_bot (I:=m) (IsNoetherian.noetherian _)
    · exact (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge
    · change «Y» ^ n ≤ J ⊔ m • «Y» ^ n
      rw [smul_eq_mul]
      have h' : «Y» ^ n ≤ J ⊔ «Y» ^ (n+1):=by rw [he]; exact le_sup_right
      rw [pow_succ'] at h'
      exact h'.trans (sup_le_sup le_rfl (Ideal.mul_mono hYm le_rfl))
  have chain (n:ℕ) (hn:n ≤ K1.p): (n:ℕ∞) ≤ Order.coheight (J ⊔ «Y» ^ n):=by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      exact (add_le_add_left (ih (Nat.le_of_succ_le hn)) 1).trans
        (Order.coheight_add_one_le (step n hn))
  unfold cycleLength
  rw [Module.length_quotient]
  exact (chain K1.p le_rfl).trans (Order.coheight_anti le_sup_left)

theorem native_direction {P:Ideal NativeJets} {B:Ideal GeoJets} {g q:NativeJets}
    (hp: (Ideal.span {g,q}).IsMinimalPrime P) (hrel:IsRelPrime g q)
    (hs:pderiv 3 g ∉ P) (hb:B.IsPrime) (over:B.comap extendJets = P)
    (hlt:cycleLength ((Ideal.span {g,q}).map extendJets) B hb < (K1.p:ℕ∞)) :
    ∃ i:Fin 4,∃ x ∈ P,tangent g i x ∉ P:=by
  have hg0:g ≠ 0:=fun e => hs (by rw [e,map_zero]; exact P.zero_mem)
  have hpre (x:NativeJets):extendJets x ∈ B ↔ x ∈ P:=by
    rw [← Ideal.mem_comap,over]
  have hsg:pderiv 3 (extendJets g) ∉ B:=by
    change pderiv 3 (MvPolynomial.map (algebraMap GenericField GeoField) g) ∉ B
    rw [pderiv_map]
    exact mt (hpre _).mp hs
  have hg:extendJets g ∈ B:= (hpre _).mpr (hp.le (Ideal.subset_span (by simp)))
  have hq:extendJets q ∈ B:= (hpre _).mpr (hp.le (Ideal.subset_span (by simp)))
  obtain ⟨i,x,hx,hd⟩:=geometric_direction hb hg hq (extend_rel hg0 hrel) hsg
  let D:=geoDiff (extendJets g) i
  let I:=P.map extendJets
  by_contra! hall
  have hD (z:NativeJets):D (extendJets z) = extendJets (tangent g i z):=by
    simp only [D,geoDiff,tangent_apply,_root_.sub_apply,_root_.smul_apply,
      smul_eq_mul,extendJets,pderiv_map,map_sub,map_mul]
  have stable (z:GeoJets) (hz:z ∈ I):D z ∈ I:=by
    refine Submodule.span_induction (p:=fun y _ => D y ∈ I) ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨a,ha,rfl⟩
      rw [hD]
      exact Ideal.mem_map_of_mem _ (hall i a ha)
    · rw [map_zero]
      exact I.zero_mem
    · intro a b _ _ ha hb'
      rw [map_add]
      exact I.add_mem ha hb'
    · intro a b hb' hdb
      rw [smul_eq_mul,D.leibniz,smul_eq_mul,smul_eq_mul]
      exact I.add_mem (I.mul_mem_left _ hdb) (I.mul_mem_right _ hb')
  have hin:I ≤ B:=Ideal.map_le_iff_le_comap.mpr over.ge
  have hbig:=stable_length hb hin D stable hx hd
  have hle:cycleLength I B hb ≤ cycleLength ((Ideal.span {g,q}).map extendJets) B hb:=by
    let L:=Localization.AtPrime B
    let j:=algebraMap GeoJets L
    have hsub: ((Ideal.span {g,q}).map extendJets).map j ≤ I.map j:=
      Ideal.map_mono (Ideal.map_mono hp.le)
    exact Module.length_le_of_surjective (Submodule.factor hsub) (Submodule.factor_surjective hsub)
  exact hlt.not_ge (hbig.trans hle)

end Direction

section Unramified

open Koala6978.Jet4.AlgGeo (cycleLength_step cycleLength_eq_zero_of_not_le
  cycleLength_self exists_prime_colon)

private theorem map_colon_le (J:Ideal NativeJets) (u:NativeJets) :
    (J.colon {u}).map extendJets ≤ (J.map extendJets).colon {extendJets u}:=by
  apply Ideal.map_le_iff_le_comap.mpr
  intro x hx
  change extendJets x ∈ (J.map extendJets).colon {extendJets u}
  rw [Submodule.mem_colon_singleton,smul_eq_mul,← map_mul]
  rw [Submodule.mem_colon_singleton,smul_eq_mul] at hx
  exact Ideal.mem_map_of_mem _ hx

private theorem length_anti {J K B:Ideal GeoJets} (hb:B.IsPrime) (hle:J ≤ K) :
    cycleLength K B hb ≤ cycleLength J B hb:=by
  let L:=Localization.AtPrime B
  let j:=algebraMap GeoJets L
  have he:J.map j ≤ K.map j:=Ideal.map_mono hle
  exact Module.length_le_of_surjective (Submodule.factor he) (Submodule.factor_surjective he)

/-- Recover equality as soon as the closed fibre has length one. A prime
filtration gives the reverse inequality to the flat interval embedding. -/
theorem length_eq_of_fibre_one {I P:Ideal NativeJets} {B:Ideal GeoJets}
    (hp:I.IsMinimalPrime P) (hb:B.IsPrime) (over:B.comap extendJets = P)
    (hone:cycleLength (P.map extendJets) B hb = 1) :
    lengthAt I P hp.isPrime = cycleLength (I.map extendJets) B hb:=by
  have:P.IsPrime:=hp.isPrime
  refine le_antisymm (native_length_le I hp.isPrime hb over) ?_
  suffices aux: ∀ J:Ideal NativeJets,I ≤ J →
      cycleLength (J.map extendJets) B hb ≤ lengthAt J P hp.isPrime from aux I le_rfl
  intro J
  induction J using WellFounded.induction (wellFounded_gt (α:=Ideal NativeJets)) with
  | h J ih =>
    intro hIJ
    by_cases hJ:J = ⊤
    · have hn: ¬ J.map extendJets ≤ B:=fun h =>
        hp.isPrime.ne_top (top_le_iff.mp (hJ.ge.trans ((Ideal.map_le_iff_le_comap.mp h).trans_eq over)))
      have hz:cycleLength (J.map extendJets) B hb = 0:=cycleLength_eq_zero_of_not_le hn
      rw [hz]
      exact bot_le
    obtain ⟨u,hu,hprime⟩:=exists_prime_colon J hJ
    let C₀:=J.colon {u}
    let K:=J ⊔ Ideal.span {u}
    have hJK:J < K:=lt_of_le_not_ge le_sup_left
      (fun h => hu (h (Ideal.mem_sup_right (Ideal.mem_span_singleton_self u))))
    have hC:cycleLength (C₀.map extendJets) B hb ≤ lengthAt C₀ P hp.isPrime:=by
      by_cases h:C₀ ≤ P
      · have he:C₀ = P:=le_antisymm h
          (hp.2 ⟨hprime,hIJ.trans Ideal.le_colon⟩ h)
        have hself:lengthAt P P hp.isPrime = 1:=cycleLength_self P
        rw [he,hself,hone]
      · have hn: ¬ C₀.map extendJets ≤ B:=fun e =>
          h ((Ideal.map_le_iff_le_comap.mp e).trans_eq over)
        have hz:cycleLength (C₀.map extendJets) B hb = 0:=cycleLength_eq_zero_of_not_le hn
        rw [hz]
        exact bot_le
    have hn:lengthAt J P hp.isPrime = lengthAt C₀ P hp.isPrime + lengthAt K P hp.isPrime:=
      cycleLength_step J P u
    have hg:cycleLength (J.map extendJets) B hb =
        cycleLength ((J.map extendJets).colon {extendJets u}) B hb +
        cycleLength (K.map extendJets) B hb:=by
      dsimp only [K]
      rw [Ideal.map_sup,Ideal.map_span,Set.image_singleton]
      exact cycleLength_step _ B (extendJets u)
    rw [hg,hn]
    exact add_le_add ((length_anti hb (map_colon_le J u)).trans hC) (ih K hJK (hIJ.trans hJK.le))

theorem fibre_one {P:Ideal NativeJets} {B:Ideal GeoJets}
    (hb:B.IsPrime) (over:B.comap extendJets = P)
    (he: ∀ y ∈ B,∃ s ∉ B,s*y ∈ P.map extendJets) :
    cycleLength (P.map extendJets) B hb = 1:=by
  let L:=Localization.AtPrime B
  let j:=algebraMap GeoJets L
  have eq: (P.map extendJets).map j = B.map j:=by
    refine le_antisymm (Ideal.map_mono (Ideal.map_le_iff_le_comap.mpr over.ge)) ?_
    apply Ideal.map_le_iff_le_comap.mpr
    intro y hy
    exact (IsLocalization.algebraMap_mem_map_algebraMap_iff B.primeCompl L
      (P.map extendJets) y).mpr (he y hy)
  change Module.length L (L ⧸ (P.map extendJets).map j) = 1
  rw [eq]
  exact cycleLength_self B

theorem pair_length_exact {P:Ideal NativeJets} {B:Ideal GeoJets} {g q:NativeJets}
    (hp: (Ideal.span {g,q}).IsMinimalPrime P) (hrel:IsRelPrime g q)
    (hs:pderiv 3 g ∉ P) (hb:B.IsPrime) (over:B.comap extendJets = P)
    (i:Fin 4) (hd: ∃ x ∈ P,tangent g i x ∉ P) :
    pairLength P hp.isPrime g q = cycleLength ((Ideal.span {g,q}).map extendJets) B hb:=
  length_eq_of_fibre_one hp hb over
    (fibre_one hb over (branch_local_eq hp hrel hs i hd hb over))

end Unramified

section Low

/-- Use a split cut at any assigned regular mark. In particular the caller
does not supply local factorization or even a local domain instance. -/
theorem cut_at_mark {P:Ideal NativeJets} {B:Ideal GeoJets} {g q r:NativeJets}
    {n:ℕ} (h:SplitCut P B g q n r) (over:B.comap extendJets = P) (hg:g ∈ P)
    {S:Polynomial Geom} (hm:P ≤ nativeMark S) (hs:pderiv 3 (extendJets g) ∉ markIdeal S) :
    r ∈ contact (nativeMark S) g n ∧ extendJets r ∉ B ∧ extendJets r ∈ markIdeal S ^ n ⊔ B:=by
  have hB:B ≤ markIdeal S:=branch_through_mark (over.trans_le hm)
  have hfB:extendJets g ∈ B:=show g ∈ B.comap extendJets from over.ge hg
  letI:IsDomain (MarkChart g S):=mark_domain (hB hfB) hs
  letI:UniqueFactorizationMonoid (MarkChart g S):=mark_factorial (hB hfB) hs
  exact ⟨h.assigned S hB,h.geometric over hg hB⟩

/-- Start with the actual geometric component. Contracting it gives the
native component, the correct multiplicity and a native direction. -/
theorem low_pair_data {P:Ideal NativeJets} {B:Ideal GeoJets} {g q:NativeJets}
    (hb: (Ideal.span {extendJets g,extendJets q}).IsMinimalPrime B)
    (over:B.comap extendJets = P) (hrel:IsRelPrime g q) (hs:pderiv 3 g ∉ P)
    (hg:g.totalDegree ≤ 346) (hq:q.totalDegree ≤ 32160) :
    ∃ (hp: (Ideal.span {g,q}).IsMinimalPrime P) (n:ℕ) (i:Fin 4),
      pairLength P hp.isPrime g q = (n:ℕ∞) ∧
      cycleLength (Ideal.span {extendJets g,extendJets q}) B hb.isPrime = (n:ℕ∞) ∧
      0 < n ∧ n ≤ g.totalDegree * q.totalDegree ∧ n < K1.p ∧
      ∃ x ∈ P,tangent g i x ∉ P:=by
  have hp0:P.IsPrime:=by rw [← over]; exact hb.isPrime.comap extendJets
  have h0:g ≠ 0:=fun e => hs (by rw [e,map_zero]; exact P.zero_mem)
  have h0' :extendJets g ≠ 0:=fun e => h0 (extend_injective (e.trans (map_zero _).symm))
  have hle: (Ideal.span {g,q}).map extendJets ≤ B:=by rw [extend_span]; exact hb.le
  have hbound:cycleLength ((Ideal.span {g,q}).map extendJets) B hb.isPrime ≤
      (↑(g.totalDegree * q.totalDegree):ℕ∞):=by
    rw [extend_span]
    exact (geometric_length_bound h0' (extend_rel h0 hrel) hb).trans
      (by exact_mod_cast Nat.mul_le_mul (extend_degree g) (extend_degree q))
  have hlt:=hbound.trans_lt (show (↑(g.totalDegree * q.totalDegree):ℕ∞) < (K1.p:ℕ∞) by
    exact_mod_cast length_guard (Nat.mul_le_mul hg hq))
  have hp:=minimal_of_finite hp0 ((Ideal.map_le_iff_le_comap.mp hle).trans_eq over)
    (ne_of_lt (((native_length_le _ hp0 hb.isPrime over).trans hbound).trans_lt
      (ENat.natCast_lt_top _)))
  obtain ⟨n,he,pos,le⟩:=native_length hp h0 hrel hb.isPrime over
  obtain ⟨i,hi⟩:=native_direction hp hrel hs hb.isPrime over hlt
  have eq:=pair_length_exact hp hrel hs hb.isPrime over i hi
  rw [extend_span] at eq
  exact ⟨hp,n,i,he,eq.symm.trans he,pos,le,
    length_guard (le.trans (Nat.mul_le_mul hg hq)),hi⟩

/-- In the split case the input divisor has twice its generic order at
every regular mark. The same direction works simultaneously at all marks. -/
theorem low_split {P:Ideal NativeJets} {B W:Ideal GeoJets} {g q:NativeJets}
    (hb: (Ideal.span {extendJets g,extendJets q}).IsMinimalPrime B)
    (hw:W.IsPrime) (over:B.comap extendJets = P) (over' :W.comap extendJets = P)
    (hne:B ≠ W) (hrel:IsRelPrime g q) (hs:pderiv 3 g ∉ P)
    (hg:g.totalDegree ≤ 346) (hq:q.totalDegree ≤ 32160) :
    ∃ (hp: (Ideal.span {g,q}).IsMinimalPrime P) (n:ℕ) (i:Fin 4),
      pairLength P hp.isPrime g q = (n:ℕ∞) ∧
      cycleLength (Ideal.span {extendJets g,extendJets q}) B hb.isPrime = (n:ℕ∞) ∧
      0 < n ∧ n < K1.p ∧ SplitCut P B g q n ((tangent g i)^[n] q) ∧
      ∀ S:Polynomial Geom,P ≤ nativeMark S → pderiv 3 (extendJets g) ∉ markIdeal S →
        q ∈ contact (nativeMark S) g (n+n) ∧
        (tangent g i)^[n] q ∈ contact (nativeMark S) g n:=by
  obtain ⟨hp,n,i,he,he',pos,_,hn,hd⟩:=low_pair_data hb over hrel hs hg hq
  have hcut:=split_cut hp hrel hs he hn i hd hb.isPrime hw over over' hne
  have hgp:g ∈ P:=hp.le (Ideal.subset_span (by simp))
  have hqp:q ∈ P:=hp.le (Ideal.subset_span (by simp))
  obtain ⟨t,ht,_,form⟩:=parameter_of_length hp.isPrime hgp hqp hrel hs he
    (tangent g i) (tangent_chart g i) hd
  refine ⟨hp,n,i,he,he',pos,hn,hcut,?_⟩
  intro S hm hreg
  have hB:B ≤ markIdeal S:=branch_through_mark (over.trans_le hm)
  have hgm:extendJets g ∈ markIdeal S:=hB (hb.le (Ideal.subset_span (by simp)))
  letI:IsDomain (MarkChart g S):=mark_domain hgm hreg
  letI:UniqueFactorizationMonoid (MarkChart g S):=mark_factorial hgm hreg
  exact ⟨split_order (S:=S) (g:=g) (q:=q) (n:=n) hp hb.isPrime hw over over'
    hne hB (form.order ht),hcut.assigned S hB⟩

/-- Allocation 01. Either the surface is already the whole extended
prime, or the iterated native tangent gives the prescribed weighted cut
at every regular mark assigned to the contraction. -/
theorem low_dichotomy {P:Ideal NativeJets} {B:Ideal GeoJets} {g q:NativeJets}
    (hb: (Ideal.span {extendJets g,extendJets q}).IsMinimalPrime B)
    (over:B.comap extendJets = P) (hrel:IsRelPrime g q) (hs:pderiv 3 g ∉ P)
    (hg:g.totalDegree ≤ 346) (hq:q.totalDegree ≤ 32160) :
    ∃ (hp: (Ideal.span {g,q}).IsMinimalPrime P) (n:ℕ) (i:Fin 4),
      pairLength P hp.isPrime g q = (n:ℕ∞) ∧
      cycleLength (Ideal.span {extendJets g,extendJets q}) B hb.isPrime = (n:ℕ∞) ∧
      0 < n ∧ n ≤ g.totalDegree * q.totalDegree ∧ n < K1.p ∧
      (P.map extendJets = B ∨
        (let r:= (tangent g i)^[n] q
         SplitCut P B g q n r ∧ ∀ S:Polynomial Geom,P ≤ nativeMark S →
           pderiv 3 (extendJets g) ∉ markIdeal S →
           r ∈ contact (nativeMark S) g n ∧ extendJets r ∉ B ∧ extendJets r ∈ markIdeal S ^ n ⊔ B)):=by
  obtain ⟨hp,n,i,he,he',pos,le,hn,hd⟩:=low_pair_data hb over hrel hs hg hq
  refine ⟨hp,n,i,he,he',pos,le,hn,?_⟩
  rcases assigned_dichotomy hp hrel hs he hn i hd hb.isPrime over with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h,fun _ hm hreg =>
      cut_at_mark h over (hp.le (Ideal.subset_span (by simp))) hm hreg⟩

end Low

section Rows
open Part25 (nativeRow)

/-- The same local property with Part25's convention of taking the span
after localizing. -/
theorem factorialAt {g:NativeJets} {S:Polynomial Geom}
    (hg:extendJets g ∈ markIdeal S) (hs:pderiv 3 (extendJets g) ∉ markIdeal S) :
    Part25.FactorialAt S (extendJets g):=by
  letI: (markIdeal S).IsPrime:=RingHom.ker_isPrime (evalGeneric S)
  let L:=Localization.AtPrime (markIdeal S)
  let j:=algebraMap GeoJets L
  let Good (I:Ideal L):Prop:= ∃ h:IsDomain (L ⧸ I),
    letI:=h
    UniqueFactorizationMonoid (L ⧸ I)
  have good:Good ((Ideal.span {extendJets g}).map j):=
    ⟨mark_domain hg hs,mark_factorial hg hs⟩
  rw [Ideal.map_span,Set.image_singleton] at good
  exact good

theorem extend_row (f:Row 4):extendJets (nativeRow f) = toGeneric f:=
  Part25.base_row f

theorem native_row_degree (f:Row 4): (nativeRow f).totalDegree ≤ f.totalDegree:=
  Finset.sup_mono (support_map_subset _ _)

theorem native_row_rel {f Q:Row 4} (hi:Irreducible f) (hnd: ¬ f ∣ Q) :
    IsRelPrime (nativeRow f) (nativeRow Q):=by
  intro d hf hQ
  have hrel:=K1_13_7_1.proper_generic f Q hi hnd
  rw [← Part25.base_row f,← Part25.base_row Q] at hrel
  have hu:IsUnit (Part25.base d):=
    hrel (map_dvd Part25.base hf) (map_dvd Part25.base hQ)
  -- Descend membership of 1 in the ideal generated by the common divisor.
  apply isUnit_iff_dvd_one.mpr
  apply Ideal.mem_span_singleton.mp
  apply Part25.mem_of_base_mem
  rw [map_one,Ideal.map_span,Set.image_singleton,Ideal.mem_span_singleton]
  exact isUnit_iff_dvd_one.mp hu

theorem regular_row {f:Row 4} {S:Polynomial Geom}
    (h:atJet (separant f) S ≠ 0) :
    pderiv 3 (Part25.base (nativeRow f)) ∉ markIdeal S:=by
  rw [Part25.base_row,toGeneric,MvPolynomial.pderiv_map]
  intro hx
  have he:=RingHom.mem_ker.mp hx
  change MvPolynomial.eval _ (MvPolynomial.map genericCoeffs (separant f)) = 0 at he
  rw [MvPolynomial.eval_map] at he
  change MvPolynomial.eval₂ genericCoeffs (⇑genericCoeffs ∘ jet S) (separant f) = 0 at he
  rw [← MvPolynomial.eval₂_comp] at he
  exact h ((map_eq_zero_iff _ K1_13_7_1.genericCoeffs_injective).mp he)

/-- The physical two-branch form. The degree caps supply the small length,
the length supplies the direction, and the separant supplies factoriality. -/
theorem physical_split {P:Ideal NativeJets} [P.IsPrime] {B C:Ideal GeoJets}
    {f Q:Row 4} {Γ:Finset K1.K} {s:K1.K → Polynomial K1.K}
    (hb: (intersectionIdeal f Q).IsMinimalPrime B)
    (hc: (intersectionIdeal f Q).IsMinimalPrime C)
    (hB:B.comap Part25.base = P) (hC:C.comap Part25.base = P) (hne:B ≠ C)
    (hirr:Irreducible f) (hnd: ¬ f ∣ Q)
    (hf:f.totalDegree ≤ 346) (hq:Q.totalDegree ≤ 32160)
    (hneΓ:Γ.Nonempty) (hm: ∀ γ ∈ Γ,Part25.Assigned P (extend (s γ)))
    (hreg: ∀ γ ∈ Γ,atJet (separant f) (extend (s γ)) ≠ 0) :
    ∃ (n:ℕ) (i:Fin 4),
      Part25.nativeLength P (nativeRow f) (nativeRow Q) = (n:ℕ∞) ∧
      cycleLength (intersectionIdeal f Q) B hb.isPrime = (n:ℕ∞) ∧
      0 < n ∧ n ≤ f.totalDegree * Q.totalDegree ∧ n < K1.p ∧
      Part25.AssignedCut P (nativeRow f) (nativeRow Q) n Γ s
        ((Part25.implicitPartial (nativeRow f) i)^[n] (nativeRow Q)):=by
  have hs:pderiv 3 (nativeRow f) ∉ P:=by
    obtain ⟨γ,hγ⟩:=hneΓ
    intro h
    have hmem:= (hm γ hγ).native h
    apply regular_row (hreg γ hγ)
    rw [Part25.base,MvPolynomial.pderiv_map]
    exact hmem
  have hI:Ideal.span {extendJets (nativeRow f),extendJets (nativeRow Q)} =
      intersectionIdeal f Q:=by
    unfold intersectionIdeal
    rw [extend_row,extend_row]
  have hh: (Ideal.span {extendJets (nativeRow f),extendJets (nativeRow Q)}).IsMinimalPrime B:=by
    rw [hI]
    exact hb
  have hrel:=native_row_rel hirr hnd
  obtain ⟨hp,n,i,he,he',pos,le,hn,x,hx,hd⟩:=low_pair_data hh hB hrel hs
    ((native_row_degree f).trans hf) ((native_row_degree Q).trans hq)
  have len:Part25.nativeLength P (nativeRow f) (nativeRow Q) = (n:ℕ∞):=
    (Part25.nativeLength_eq_length _ _ _).trans he
  have hfP:nativeRow f ∈ P:=hp.le (Ideal.subset_span (by simp))
  have hqP:nativeRow Q ∈ P:=hp.le (Ideal.subset_span (by simp))
  have hproper (d:NativeJets) (hd' :d ∉ P) (hdv:nativeRow f ∣ d * nativeRow Q) :
      False:=hd' (P.mem_of_dvd (hrel.dvd_of_dvd_mul_right hdv) hfP)
  have hminor: ∃ j:Fin 4,∃ a ∈ P,Part25.implicitPartial (nativeRow f) j a ∉ P:=by
    refine ⟨i,x,hx,?_⟩
    rw [Part25.implicit_apply,← tangent_apply]
    exact hd
  have hfac (γ) (hγ:γ ∈ Γ):Part25.FactorialAt (extend (s γ)) (Part25.base (nativeRow f)):=
    factorialAt (g:=nativeRow f) ((hm γ hγ).native hfP) (regular_row (hreg γ hγ))
  have hgen (γ) (hγ:γ ∈ Γ) :
      Part25.PrincipalAt (extend (s γ)) (Part25.base (nativeRow f)) B ∧
      Part25.PrincipalAt (extend (s γ)) (Part25.base (nativeRow f)) C:=by
    have hfact:=hfac γ hγ
    rw [Part25.base_row] at hfact ⊢
    have hmark:= (hm γ hγ).native
    exact ⟨Part25.principal_of_factorial hb (Part25.branch_le_mark hB hmark) hfact,
      Part25.principal_of_factorial hc (Part25.branch_le_mark hC hmark) hfact⟩
  obtain ⟨j,hcut⟩:=Part25.assigned_split_cut (Γ:=Γ) (s:=s)
    hb.isPrime hc.isPrime hB hC hne hfP hqP hs
    hproper len hn hminor (fun γ hγ => (hm γ hγ).native) (fun γ hγ => regular_row (hreg γ hγ)) hgen
  have hgeo:cycleLength (intersectionIdeal f Q) B hb.isPrime = (n:ℕ∞):=
    (congrArg (fun I => cycleLength I B hb.isPrime) hI.symm).trans he'
  exact ⟨n,j,len,hgeo,pos,le.trans (Nat.mul_le_mul (native_row_degree f) (native_row_degree Q)),
    hn,hcut⟩

/-- Transfer the four facts used for a simple divisor to the native ring.
The equations can in particular be the membership and next rows. -/
theorem row_simple_cut {J:Ideal NativeJets} {«X» B:Ideal GeoJets} {Q E:Row 4}
    (eq:J.map extendJets = «X») (hproper:toGeneric Q ∉ «X»)
    (hmin: (divisorIdeal «X» Q).IsMinimalPrime B)
    (hone:cycleLength (divisorIdeal «X» Q) B hmin.isPrime = 1) (hnext:toGeneric E ∈ B) :
    let P:=B.comap extendJets
    let I:=J ⊔ Ideal.span {nativeRow Q}
    nativeRow Q ∉ J ∧ I.IsMinimalPrime P ∧
      lengthAt I P (hmin.isPrime.comap extendJets) = 1 ∧ nativeRow E ∈ P:=by
  have hin: «X» ⊔ Ideal.span {extendJets (nativeRow Q)} ≤ B:=by
    rw [extend_row]
    exact hmin.le
  have he:cycleLength («X» ⊔ Ideal.span {extendJets (nativeRow Q)}) B hmin.isPrime = 1:=by
    rw [extend_row]
    exact hone
  obtain ⟨hm,hl⟩:=simple_cut_minimal eq (hmin.isPrime.comap extendJets) hmin.isPrime rfl hin he
  refine ⟨fun h => hproper ?_,hm,hl,?_⟩
  · rw [← extend_row,← eq]
    exact Ideal.mem_map_of_mem _ h
  · change extendJets (nativeRow E) ∈ B
    rwa [extend_row]

end Rows

section Simple
open Part25 (nativeRow)

theorem saturated_of_one {P I:Ideal NativeJets} (hp:P.IsPrime)
    (hone:lengthAt I P hp = 1) :
    ∀ x ∈ P,∃ d ∉ P,d*x ∈ I:=by
  let L:=Localization.AtPrime P
  let j:=algebraMap NativeJets L
  unfold lengthAt Koala6978.Jet4.AlgGeo.cycleLength at hone
  rw [Module.length_eq_one_iff,isSimpleModule_iff_isCoatom,← Ideal.isMaximal_def,
    IsLocalRing.isMaximal_iff] at hone
  change I.map j = maximalIdeal L at hone
  intro x hx
  apply (IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl L I x).mp
  rw [hone]
  exact (IsLocalization.AtPrime.to_map_mem_maximal_iff L P x).mpr hx

private theorem row_fraction (x:NativeJets) :
    ∃ a b:Row 4,IsUnit (nativeRow b) ∧ x * nativeRow b = nativeRow a:=by
  induction x using MvPolynomial.induction_on with
  | C c =>
    obtain ⟨u,v,hv,rfl⟩:=IsFractionRing.div_surjective (Polynomial Geom) c
    let j:=algebraMap (Polynomial Geom) GenericField
    have h0:j v ≠ 0:= (map_ne_zero_iff j
      (IsFractionRing.injective (Polynomial Geom) GenericField)).mpr (nonZeroDivisors.ne_zero hv)
    refine ⟨C u,C v,?_,?_⟩
    · rw [nativeRow,MvPolynomial.map_C]
      exact (isUnit_iff_ne_zero.mpr h0).map MvPolynomial.C
    · rw [nativeRow,MvPolynomial.map_C,MvPolynomial.map_C,← map_mul,div_mul_cancel₀ _ h0]
  | add x y hx hy =>
    obtain ⟨a,b,hb,he⟩:=hx
    obtain ⟨c,d,hd,hf⟩:=hy
    refine ⟨a*d+c*b,b*d,by rw [map_mul]; exact hb.mul hd,?_⟩
    rw [map_mul,map_add,map_mul,map_mul,← he,← hf]
    ring
  | mul_X x i hx =>
    obtain ⟨a,b,hb,he⟩:=hx
    refine ⟨a * MvPolynomial.X i,b,hb,?_⟩
    rw [map_mul,← he,mul_right_comm]
    rw [nativeRow,MvPolynomial.map_X]

/-- Clearing coefficients while still in the native ring transfers the
simple-cut equality to the physical row ring. -/
theorem row_saturation {J:Ideal NativeJets} {«X» B:Ideal GeoJets} {Q:Row 4}
    (eq:J.map extendJets = «X») (hmin: (divisorIdeal «X» Q).IsMinimalPrime B)
    (hone:cycleLength (divisorIdeal «X» Q) B hmin.isPrime = 1) :
    ∀ x:Row 4,toGeneric x ∈ B →
      ∃ a b:Row 4,toGeneric a ∉ B ∧ toGeneric (a*x - Q*b) ∈ «X» :=by
  let P:=B.comap extendJets
  have hp:P.IsPrime:=hmin.isPrime.comap extendJets
  have hlen:lengthAt (J ⊔ Ideal.span {nativeRow Q}) P hp = 1:=by
    apply simple_cut_native eq hp hmin.isPrime rfl
    · rw [extend_row]; exact hmin.le
    · rw [extend_row]; exact hone
  intro x hx
  have hxp:nativeRow x ∈ P:=by
    change extendJets (nativeRow x) ∈ B
    rwa [extend_row]
  obtain ⟨d,hd,h⟩:=saturated_of_one hp hlen _ hxp
  obtain ⟨u,hu,v,hv,he⟩:=Submodule.mem_sup.mp h
  obtain ⟨z,rfl⟩:=Ideal.mem_span_singleton.mp hv
  obtain ⟨a,b,hb,ha⟩:=row_fraction d
  obtain ⟨c,r,hr,hc⟩:=row_fraction z
  refine ⟨a*r,c*b,?_,?_⟩
  · rw [← extend_row,map_mul,← ha]
    change d * nativeRow b * nativeRow r ∉ P
    intro hh
    have nonunit (t:NativeJets) (ht:IsUnit t):t ∉ P:=
      fun hm => hp.ne_top (P.eq_top_of_isUnit_mem hm ht)
    exact hd ((hp.mem_or_mem ((hp.mem_or_mem hh).resolve_right (nonunit _ hr))).resolve_right
      (nonunit _ hb))
  · rw [← eq,← extend_row]
    apply Ideal.mem_map_of_mem
    have hid:nativeRow (a*r*x - Q*(c*b)) = u * (nativeRow b * nativeRow r):=by
      simp only [map_sub,map_mul,← ha,← hc]
      linear_combination -(nativeRow b * nativeRow r) * he
    rw [hid]
    exact J.mul_mem_right _ hu

private theorem coeff_flow (P:Row 4) (m:Fin 4 →₀ ℕ) :
    (coefficientDerivative P).coeff m = Polynomial.derivative (P.coeff m):=by
  classical
  rw [coefficientDerivative,MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial,Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp hm,map_zero]

private theorem row_flow_add (g P Q:Row 4) :
    flowNumerator g (P+Q) = flowNumerator g P + flowNumerator g Q:=by
  have h:coefficientDerivative (P+Q) = coefficientDerivative P + coefficientDerivative Q:=by
    ext m
    simp [coeff_flow]
  simp only [flowNumerator,partialFlow,separant,h,map_add,mul_add,Finset.sum_add_distrib]
  ring

private theorem row_flow_mul (g P Q:Row 4) :
    flowNumerator g (P*Q) = P * flowNumerator g Q + Q * flowNumerator g P:=by
  have h:coefficientDerivative (P*Q) =
      P * coefficientDerivative Q + Q * coefficientDerivative P:=by
    classical
    apply MvPolynomial.ext
    intro m
    rw [mul_comm Q,coeff_flow,coeff_mul]
    change _ = lcoeff (Polynomial Geom) m (_ + _)
    rw [map_add]
    simp only [lcoeff_apply,coeff_mul,map_sum,Polynomial.derivative_mul,
      coeff_flow,Finset.sum_add_distrib]
    exact add_comm _ _
  have hflow:partialFlow (P*Q) = P * partialFlow Q + Q * partialFlow P:=by
    let c (i:Fin 3):Row 4:=C (Polynomial.C ((i.val + 1:ℕ):Geom)) * MvPolynomial.X i.succ
    have he: (∑ i:Fin 3,c i * pderiv i.castSucc (P*Q)) =
        P * (∑ i:Fin 3,c i * pderiv i.castSucc Q) +
        Q * (∑ i:Fin 3,c i * pderiv i.castSucc P):=by
      rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pderiv_mul]
      ring
    unfold partialFlow
    dsimp only [c] at he
    rw [h,he,mul_add,mul_add]
    exact add_add_add_comm _ _ _ _
  simp only [flowNumerator,hflow,separant,pderiv_mul]
  ring

private theorem sep_square (g:Row 4) (n:ℕ) (hn:0 < n) :
    separant g ^ 2 ∣ jetNumerator g n:=by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      have hz:separant (MvPolynomial.X (0:Fin 4):Row 4) = 0:=by
        simp [separant,MvPolynomial.pderiv_X]
      refine ⟨partialFlow (MvPolynomial.X 0),?_⟩
      rw [jetNumerator,jetNumerator,clearedStep,flowNumerator,hz]
      simp [pow_two,mul_assoc]
    | succ n =>
      obtain ⟨w,hw⟩:=ih (Nat.succ_pos _)
      rw [jetNumerator,clearedStep,hw]
      refine ⟨separant g * flowNumerator g w + 2 * flowNumerator g (separant g) * w -
        (↑(2*(n+1):ℕ):Row 4) * flowNumerator g (separant g) * w,?_⟩
      simp only [pow_two,row_flow_mul]
      ring

/-- The successor test gives stability for an arbitrary positive jet index.
Only the flow on physical polynomials is differentiated. -/
theorem simple_curve_invariant {J:Ideal NativeJets} {«X» B:Ideal GeoJets} {g:Row 4}
    (n:ℕ) (hn:0 < n) (eq:J.map extendJets = «X») (hx: «X».IsPrime)
    (hs:toGeneric (separant g) ∉ «X») (stable:Invariant g «X»)
    (hmin: (divisorIdeal «X» (jetNumerator g n)).IsMinimalPrime B)
    (hone:cycleLength (divisorIdeal «X» (jetNumerator g n)) B hmin.isPrime = 1)
    (hnext:toGeneric (jetNumerator g (n+1)) ∈ B) :
    toGeneric (separant g) ∉ B ∧ Invariant g B:=by
  let φ:Row 4 →+* GeoJets:=MvPolynomial.map genericCoeffs
  let T:= «X».comap φ
  let P:=B.comap φ
  let s:=separant g
  let q:=jetNumerator g n
  have ht:T.IsPrime:=hx.comap φ
  have hp:P.IsPrime:=hmin.isPrime.comap φ
  have hle:T ≤ P:=Ideal.comap_mono (show «X» ≤ B from le_sup_left.trans hmin.le)
  have hq:q ∈ P:=hmin.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  have sat: ∀ x ∈ P,∃ a b:Row 4,a ∉ P ∧ a*x - q*b ∈ T:=row_saturation eq hmin hone
  have hsep:s ∉ P:=by
    intro h
    obtain ⟨a,b,ha,hb⟩:=sat s h
    obtain ⟨w,hw⟩:=sep_square g n hn
    have he:a*s - q*b = s * (a - s * (w*b)):=by
      change a*s - jetNumerator g n*b = _
      rw [hw]
      unfold s
      ring
    rw [he] at hb
    have hmem:= (ht.mem_or_mem hb).resolve_left (show s ∉ T from hs)
    exact ha ((P.sub_mem_iff_left (P.mul_mem_right (w*b) h)).mp (hle hmem))
  have hdq:flowNumerator g q ∈ P:=by
    change jetNumerator g (n+1) ∈ P at hnext
    rw [jetNumerator,clearedStep] at hnext
    exact (hp.mem_or_mem ((P.sub_mem_iff_left (P.mul_mem_left _ hq)).mp hnext)).resolve_left hsep
  refine ⟨hsep,?_⟩
  intro x h
  have hxp:x ∈ P:=h
  obtain ⟨a,b,ha,hab⟩:=sat x hxp
  have hd:flowNumerator g (a*x - q*b) ∈ T:=stable (a*x - q*b) hab
  have hsum:flowNumerator g (a*x - q*b) + flowNumerator g (q*b) ∈ P:=
    P.add_mem (hle hd) (by
      rw [row_flow_mul]
      exact P.add_mem (P.mul_mem_right _ hq) (P.mul_mem_left _ hdq))
  rw [← row_flow_add,sub_add_cancel,row_flow_mul] at hsum
  exact (hp.mem_or_mem ((P.add_mem_iff_left (P.mul_mem_right _ hxp)).mp hsum)).resolve_left ha

end Simple


end
end Koala6979.Join14

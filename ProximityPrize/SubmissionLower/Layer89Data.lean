import ProximityPrize.SubmissionLower.Aux88
import ProximityPrize.SubmissionLower.Oct86Base
import ProximityPrize.SubmissionLower.R6966ProofHelperWeightCap
import ProximityPrize.SubmissionLower.Oct86Cover

set_option autoImplicit false
section
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Layer89
open K1_14_2_2_4_4 IsLocalRing

private theorem tri (a b:ℕ) : triangle (a+b)=a*b+(triangle b+triangle a) := by
  induction b with
  | zero=>simp [triangle]
  | succ b ih=>rw [←Nat.add_assoc,triangle,triangle,ih];ring

theorem cross_length {R:Type*} [CommRing R] (m:Ideal R)
    (hh:∀ i,Module.length R (R ⧸ m^i)=(triangle i:ℕ∞))
    {f g:R} {a b:ℕ} (hf:f ∈ m^a) (hg:g∈m^b) :
    (↑(a*b:ℕ):ℕ∞)≤Module.length R (R ⧸ Ideal.span {f,g}) := by
  let T:=m^(a+b)
  let J:Ideal R:=Ideal.span {f,g}
  let F:=multiplyToQuotient (m^b) T f (by
    intro x hx
    dsimp only [T]
    rw [add_comm]
    exact pow_add m b a ▸ Ideal.mul_mem_mul hx hf)
  let G:=multiplyToQuotient (m^a) T g (by
    intro x hx
    dsimp only [T]
    rw [pow_add]
    exact Ideal.mul_mem_mul hx hg)
  let H := LinearMap.coprod F G
  let q := Submodule.factor (show (T : Submodule R R) ≤ T ⊔ J from le_sup_left)
  have hker : LinearMap.ker q = LinearMap.range H := by
    ext z
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    change Ideal.Quotient.mk (T ⊔ J) z = 0 ↔ Ideal.Quotient.mk T z ∈ LinearMap.range H
    rw [Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · rintro hz
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hz
      obtain ⟨c, d, rfl⟩ := Ideal.mem_span_pair.mp hb
      refine ⟨(Ideal.Quotient.mk _ c, Ideal.Quotient.mk _ d), ?_⟩
      simp [H, F, G, multiplyToQuotient_mk, map_add,
        Ideal.Quotient.eq_zero_iff_mem.mpr ha]
    · rintro ⟨⟨c, d⟩, he⟩
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
      obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective d
      have he' : Ideal.Quotient.mk T (c * f + d * g) = Ideal.Quotient.mk T z := by
        simpa [H, F, G, multiplyToQuotient_mk, map_add] using he
      rw [Ideal.Quotient.eq] at he'
      have hz : z = (-(c * f + d * g - z)) + (c * f + d * g) := by ring
      rw [hz]
      exact (T ⊔ J).add_mem (Ideal.mem_sup_left (T.neg_mem he'))
        (Ideal.mem_sup_right (Ideal.mem_span_pair.mpr ⟨c, d, rfl⟩))
  have hq := Module.length_eq_add_of_exact (LinearMap.ker q).subtype q
    (Submodule.subtype_injective _) (Submodule.factor_surjective _)
    (LinearMap.exact_subtype_ker_map q)
  have hsmall := Module.length_le_of_surjective H.rangeRestrict H.surjective_rangeRestrict
  rw [← hker, Module.length_prod, hh, hh] at hsmall
  have hsum : (↑(a * b : ℕ) : ℕ∞) + ((triangle b : ℕ∞) + triangle a) ≤
      Module.length R (R ⧸ (T ⊔ J : Ideal R)) + ((triangle b : ℕ∞) + triangle a) := by
    rw [← Nat.cast_add, ← Nat.cast_add, ← tri a b, ← hh]
    change Module.length R (R ⧸ T) ≤ _
    rw [hq, Nat.cast_add, add_comm (Module.length R ↥(LinearMap.ker q))]
    exact add_le_add_right hsmall _
  exact ((ENat.add_le_add_iff_right (by rw [← Nat.cast_add]; exact ENat.natCast_ne_top _)).mp hsum).trans
    (Module.length_le_of_surjective (Submodule.factor (show J ≤ T ⊔ J from le_sup_right))
      (Submodule.factor_surjective _))

open K1 K1_14 K1_14_2 K1_14_2_2 K1_14_2_2_4
theorem cross_loc {P Q:Jet} {I:Ideal Ambient} (hI:Active I) (hD:dual I)
    {a b:ℕ} (hP:orderOn I P a) (hQ:orderOn I Q b):
    (↑(a*b:ℕ):ℕ∞)≤localLength P Q I hI.prime:=by
  classical
  let : I.IsPrime := hI.prime
  let R := Localization.AtPrime I
  let : CommRing R := inferInstanceAs (CommRing (Localization.AtPrime I))
  let φ := algebraMap Ambient R
  have hdim : ringKrullDim R = 2 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height I R, active_height hI]
    rfl
  change (↑(a*b : ℕ) : ℕ∞) ≤
    Module.length R (R ⧸ ((Ideal.span {toJet P, toJet Q}).map φ : Submodule R R))
  rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
  ·
    rw [orderOn, ite_eq_left hD] at hP hQ
    have hp := local_mem_of_order hP
    have hq := local_mem_of_order hQ
    have hbase : IsRegularRing FX := inferInstance
    have hambient : IsRegularRing Ambient := MvPolynomial.isRegularRing_of_isRegularRing FX
    have hregular : IsRegularLocalRing R :=
      IsRegularRing.isRegularLocalRing_localization (R := Ambient) I
    have hfactor : UniqueFactorizationMonoid Ambient :=
      MvPolynomial.uniqueFactorizationMonoid (Fin 4)
    have hlocalFactor : UniqueFactorizationMonoid R :=
      UniqueFactorizationMonoid.of_isLocalization I.primeCompl R
    have hdomain : IsDomain R := inferInstanceAs (IsDomain (Localization.AtPrime I))
    exact cross_length (maximalIdeal R) (regular_surface_hilbert (R := R) hdim)
      (by simpa only [Ideal.map_bot, sup_bot_eq] using hp)
      (by simpa only [Ideal.map_bot, sup_bot_eq] using hq)


end Layer89
end
end

section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Layer89
open K1_14 K1_14_2 K1_14_2_2 K1_14_2_2_4 K1_14_2_2_4_5
open scoped BigOperators
private theorem minimal_of_section {F : Type} [Field F] {φ : Ambient →+* Plane F}
    {k : Fin 4} (chart : SectionChart F φ k) {J I : Ideal Ambient}
    [Module.Finite F (PlaneSection φ J)] (hI : I.IsPrime) (hIJ : J ≤ I)
    (hsurv : I.map φ ≠ ⊤) : I ∈ J.minimalPrimes := by
  refine ⟨⟨hI, hIJ⟩, ?_⟩
  intro H hH hHI
  have hmap : H.map φ ≤ I.map φ := Ideal.map_mono hHI
  have hHsurv : H.map φ ≠ ⊤ := ne_top_of_le_ne_top hsurv hmap
  obtain ⟨hHprime, hHcomap⟩ := chart.prime_over H hH.1 hHsurv
  have hIcomap := (chart.prime_over I hI hsurv).2
  have hle : J.map φ ≤ H.map φ := Ideal.map_mono hH.2
  let : Module.Finite F (PlaneSection φ H) :=
    Module.Finite.of_surjective (Ideal.Quotient.factorₐ F hle).toLinearMap
      (Ideal.Quotient.factor_surjective hle)
  let : (H.map φ).IsPrime := hHprime
  let : IsArtinianRing (PlaneSection φ H) := IsArtinianRing.of_finite F _
  have hmax : (H.map φ).IsMaximal :=
    Ideal.Quotient.maximal_of_isField _ (IsArtinianRing.isField_of_isDomain _)
  have heq : H.map φ = I.map φ := hmax.eq_of_le hsurv hmap
  exact ((hIcomap.symm.trans (congrArg (Ideal.comap φ) heq.symm)).trans hHcomap).le
private theorem pass : ∀ (F : Type) [Field F] (φ : Ambient →+* Plane F) (k : Fin 4),
    SectionChart F φ k →
    ∀ (P Q : Jet) (S : Finset (Ideal Ambient)) (d : Ideal Ambient → ℕ),
      Module.Finite F (PlaneSection φ (RowIdeal P Q)) → (∀I∈S,0<d I) →
      (∀ I ∈ S, ∃ hI : Active I,
        sectionDegree I k ≠ 0 → (d I : ℕ∞) ≤ localLength P Q I hI.prime) →
      (∑ I∈S,d I *sectionDegree I k) ≤ Module.finrank F (PlaneSection φ (RowIdeal P Q)):=by
  classical
  intro F _ φ k chart P Q S d hfin hd hlocal
  let : Algebra Ambient (Plane F) := φ.toAlgebra
  let : Module.Flat Ambient (Plane F) := chart.flat
  let J := RowIdeal P Q
  let : Module.Finite F (PlaneSection φ J) := hfin
  let T := S.filter fun I => sectionDegree I k ≠ 0
  have active (I : T) : Active (I : Ideal Ambient) :=
    (hlocal I (Finset.mem_filter.mp I.property).1).choose
  let point : T ↪ PrimeSpectrum Ambient :=
    ⟨fun I => ⟨I, (active I).prime⟩, fun _ _ h => Subtype.ext (congrArg PrimeSpectrum.asIdeal h)⟩
  have rank_eq (I : T) : Module.finrank F (PlaneSection φ I) = sectionDegree I k :=
    (chart.finite_rank I (active I)).2
  have length_ge (I : T) : (d I : ℕ∞) ≤ K1_14_3_4_4.localColength (point I) J := by
    exact (hlocal I (Finset.mem_filter.mp I.property).1).choose_spec
      (Finset.mem_filter.mp I.property).2
  have survives (I : T) : (I : Ideal Ambient).map φ ≠ ⊤ := by
    intro htop
    let : Subsingleton (PlaneSection φ I) := Ideal.Quotient.subsingleton_iff.mpr htop
    exact (Finset.mem_filter.mp I.property).2
      ((rank_eq I).symm.trans (Module.finrank_eq_zero_of_subsingleton F _))
  have minimal (I : T) : (point I).asIdeal ∈ J.minimalPrimes := by
    have hle : J ≤ (point I).asIdeal := by
      by_contra hn
      have h := length_ge I
      rw [K1_14_3_4_4.localColength_eq_zero_of_not_le hn] at h
      exact (hd I (Finset.mem_filter.mp I.property).1).not_ge (ENat.natCast_le_natCast.mp (show (d I : ℕ∞) ≤ (0 : ℕ) from h))
    exact minimal_of_section chart (active I).prime hle (survives I)
  let qs := T.attach.map point
  have hmin (q : PrimeSpectrum Ambient) (hq : q ∈ qs) : q.asIdeal ∈ J.minimalPrimes := by
    obtain ⟨I, _, rfl⟩ := Finset.mem_map.mp hq
    exact minimal I
  have hweighted := K1_14_3_4_4.weighted_lengths
    (S := Plane F) (k := F) J qs hmin J le_rfl
  change (∑ q ∈ qs, K1_14_3_4_4.localColength q J *
    Module.length F (PlaneSection φ q.asIdeal)) ≤ Module.length F (PlaneSection φ J)
    at hweighted
  rw [Module.length_eq_finrank F (PlaneSection φ J),
    show qs = T.attach.map point from rfl, Finset.sum_map] at hweighted
  have hsum : (∑ I ∈ T.attach, (d I : ℕ∞) * (sectionDegree (I : Ideal Ambient) k : ℕ∞)) ≤
      (Module.finrank F (PlaneSection φ J) : ℕ∞) := by
    refine (Finset.sum_le_sum fun I _ => ?_).trans hweighted
    change _ ≤ K1_14_3_4_4.localColength (point I) J * Module.length F (PlaneSection φ I)
    let : Module.Finite F (PlaneSection φ I) := (chart.finite_rank I (active I)).1
    rw [Module.length_eq_finrank, rank_eq I]
    exact mul_le_mul_left (length_ge I) _
  rw [Finset.sum_attach T (fun I => (d I:ℕ∞) * (sectionDegree I k:ℕ∞))] at hsum
  simp only [← Nat.cast_mul, ← Nat.cast_sum] at hsum
  apply ENat.natCast_le_natCast.mp at hsum
  refine le_trans (le_of_eq ?_) hsum
  dsimp only [T]
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun I _=> by by_cases h:sectionDegree I k=0 <;>simp [h]

private theorem map_rowIdeal {F : Type} [Field F] (φ : Ambient →+* Plane F) (P Q : Jet) :
    (RowIdeal P Q).map φ = Ideal.span {φ (toJet P), φ (toJet Q)} := by
  rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton]

theorem sections {P Q:Jet} {s t:Shape} (S:Finset (Ideal Ambient)) (k:Fin 4)
    (d : Ideal Ambient → ℕ) (hrel:IsRelPrime (toJet P) (toJet Q))
    (hs:s.J≤s.B) (ht:t.J≤t.B) (hP:RowCaps P s) (hQ:RowCaps Q t)
    (hd:∀I∈S,0<d I)
    (hlocal:∀ I ∈ S, ∃ hI : Active I,sectionDegree I k ≠ 0 → (d I:ℕ∞) ≤ localLength P Q I hI.prime):
    (∑ I∈S,d I*sectionDegree I k) ≤ pairCap s t k := by
  have h2:=K1_14_2_2_4_5_2.proof
  have h3:=K1_14_2_2_4_5_3.proof
  have h4:=K1_14_2_2_4_5_4.proof
  have h5:=K1_14_2_2_4_5_5.proof
  have apply_cap {F : Type} [Field F] (φ : Ambient →+* Plane F) (k : Fin 4)
      (chart : SectionChart F φ k)
      (cap : Module.Finite F (PlaneIntersection (φ (toJet P)) (φ (toJet Q))) ∧
        Module.finrank F (PlaneIntersection (φ (toJet P)) (φ (toJet Q))) ≤ pairCap s t k)
      (hlocal : ∀ I ∈ S, ∃ hI : Active I,
        sectionDegree I k ≠ 0 → (d I : ℕ∞) ≤ localLength P Q I hI.prime) :
      (∑ I∈S,d I*sectionDegree I k) ≤ pairCap s t k := by
    obtain ⟨hfinite, hdim⟩ := cap
    have hmap := map_rowIdeal φ P Q
    have hfinite' : Module.Finite F (PlaneSection φ (RowIdeal P Q)) := by
      change Module.Finite F (Plane F ⧸ (RowIdeal P Q).map φ)
      rwa [hmap]
    refine (pass F φ k chart P Q S d hfinite' hd hlocal).trans ?_
    change Module.finrank F (Plane F ⧸ (RowIdeal P Q).map φ) ≤ pairCap s t k
    rwa [hmap]
  fin_cases k
  · apply apply_cap mapGenericSeed 0 h2.1 _ hlocal
    exact h5 SeedField _ _ s.B s.J t.B t.J (h2.1.relPrime _ _ hrel) hs ht
      (seedSlice_total hP) (seedSlice_derivative hP) (seedSlice_total hQ) (seedSlice_derivative hQ)
  · apply apply_cap (lineMap false) 1 h3.1 _ hlocal
    exact h4 SectionField _ _ s.U s.J t.U t.J (h3.1.relPrime _ _ hrel)
      (lineSlice_seed false hP) (ordinateSlice_derivative hP)
      (lineSlice_seed false hQ) (ordinateSlice_derivative hQ)
  · apply apply_cap (lineMap true) 2 h3.2 _ hlocal
    exact h4 SectionField _ _ s.U s.B t.U t.B (h3.2.relPrime _ _ hrel)
      (lineSlice_seed true hP) (mixedSlice_jet hP) (lineSlice_seed true hQ) (mixedSlice_jet hQ)
  · apply apply_cap mapGenericJets 3 h2.2 _ hlocal
    have htotalP := jetSlice_total hP
    have htotalQ := jetSlice_total hQ
    obtain ⟨hfinite, hdim⟩ := h5 SeedField _ _ s.U s.U t.U t.U (h2.2.relPrime _ _ hrel)
      le_rfl le_rfl htotalP ((MvPolynomial.degreeOf_le_totalDegree _ 1).trans htotalP)
      htotalQ ((MvPolynomial.degreeOf_le_totalDegree _ 1).trans htotalQ)
    refine ⟨hfinite, ?_⟩
    change _ ≤ s.U * t.U
    simpa [Nat.mul_comm t.U s.U] using hdim


end Layer89
end
end

section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Layer89
open Finset Polynomial
open K1_14 (Shape Jet Seeds FX Equation)
open K1_14_2 (Ambient toJet UsesSeed)
open K1_14_2_2 (RowCaps Active dual orderOn FixedPart fixedOn mass sectionDegree)
open K1_14_2_2R (chainCompatible)
open K1_14_3 (NoMovingCommon)
open P1_7_4_1 (factorDegree own_J_le_B own_caps irreducible_cut caps_iff factorDegree_add ownShape)
open K1_14_2_2_4 (pairCap)
open K1_14_2_2_2_1 (divisor_caps jetDegree seedDegree)
open scoped Classical
variable {I:Ideal Ambient} {P Q f:Jet} {s t b:Shape} {S:Finset (Ideal Ambient)} {k:Fin 4} {q:ℕ}
theorem on_mem (act:Active I) (du:dual I) {n:ℕ} (hn:0<n)
    (h:orderOn I P n) : toJet P ∈ I := by
  simp only [orderOn,ite_eq_left du,sup_bot_eq] at h
  obtain ⟨a,ha,hs⟩:=h
  exact (act.prime.mem_or_mem ((Ideal.pow_le_self hn.ne' : I^n≤I) hs)).resolve_left ha


def Live (S:Finset (Ideal Ambient)) := ∀ I∈S, Active I ∧ dual I

def Paid (S:Finset (Ideal Ambient)) (t:Shape) (k:Fin 4) (q:ℕ) (f:Jet) : Prop :=
  ∀ a:Ideal Ambient → ℕ, (∀ I∈S,orderOn I f (a I)) →
    (∑ I∈S, q*a I*sectionDegree I k) ≤ pairCap (ownShape f) t k

theorem paid_of_cut (liv:Live S) (jt:t.J≤t.B) (ir:Irreducible f)
    (div:¬f∣Q) (ct:RowCaps Q t) (pq:0<q)
    (hQ:∀I∈S,toJet f ∈ I → orderOn I Q q) : Paid S t k q f := by
  intro a ha
  have cop:K1_14_3_2.ProperPair f Q:=by
    refine ⟨ir.ne_zero,fun h=>div (h ▸ dvd_zero _),?_⟩
    intro D d df dq
    exact div ((d.dvd_symm ir df).trans dq)
  let W:=S.filter fun I=>0<a I
  have restring : (∑ I∈S, q*a I*sectionDegree I k)=(∑ I∈W,q*a I*sectionDegree I k):=by
    unfold W
    rw [sum_filter]
    refine sum_congr rfl fun I _=>?_
    split <;>simp_all only [Nat.not_lt, Nat.le_zero, mul_zero,zero_mul]
  rw [restring]
  refine sections W k (fun I=>q*a I) (K1_14_2_2R.toJet_relPrime_of_properPair cop)
    (own_J_le_B ir.ne_zero) jt (own_caps f) ct (fun I h=>Nat.mul_pos pq (mem_filter.mp h).2) ?_
  intro I h
  obtain ⟨hi,pos⟩:=mem_filter.mp h
  obtain ⟨act,du⟩:=liv I hi
  refine ⟨act,fun _=>?_⟩
  have hin:=on_mem act du pos (ha I hi)
  rw [mul_comm]
  exact cross_loc act du (ha I hi) (hQ I hi hin)

open K1_14_2_2_4_3 (ordinaryIncl ordinary_contraction)
theorem paid_chain (liv:Live S) (comp:∀I∈S,chainCompatible P P I)
    (ir:Irreducible f) (dvd:f∣P) (z:f.natDegree=0) (sm:(ownShape f).B<K1.p)
    (hj:q≤t.J) (hb:(ownShape f).B*q≤t.B) (hu:(ownShape f).U*q≤t.U):
    Paid S t k q f:=by
  intro a ha
  by_cases pos:∃ I∈S,0<a I
  · obtain ⟨I,hi,pa⟩:=pos
    obtain ⟨act,du⟩:=liv I hi
    have h:=ha I hi
    let e:=f.coeff 0
    have eq:(C e:Jet)=f:=(eq_C_of_natDegree_eq_zero z).symm
    have ei:Irreducible e:=by
      have hc:Irreducible (C e:Jet):=eq.symm ▸ ir
      refine ⟨fun hh=>hc.not_isUnit (hh.map C),?_⟩
      intro x y he
      exact (hc.isUnit_or_isUnit (show C e=C x*C y by rw [he,map_mul])).imp isUnit_C.mp isUnit_C.mp
    have he:ordinaryIncl e ∈ I := by rw [K1_14_2_2_4_3.ordinaryIncl_apply,eq];exact on_mem act du pa h
    have ep:0<e.natDegree:=by
      have hmem:e∈I.comap ordinaryIncl:=he
      have hn:I.comap ordinaryIncl ≠ ⊥:=fun hz=>ei.ne_zero (by simpa [hz] using hmem)
      obtain ⟨g,_,gp,hg⟩:=ordinary_contraction act hn
      rw [hg,Ideal.mem_span_singleton] at hmem
      exact gp.trans_le (natDegree_le_of_dvd hmem ei.ne_zero)
    have be:(ownShape f).B=e.natDegree:=by
      rw [←eq];exact K1_14_2_2_2_1.jetDegree_C e
    have bd:0<(ownShape f).B:=be.symm ▸ ep
    have jz:(ownShape f).J=0:=z
    obtain ⟨g,u,clr,hpair,_⟩:=K1_14_3R.ordinary_graph e ei ep (be ▸ sm)
    let u1:Shape:={ownShape f with J:=1}
    have c1:RowCaps f u1:=by
      intro v y hy
      obtain ⟨hb,hj,hu⟩:=own_caps f v y hy
      exact ⟨hb,hj.trans (show (ownShape f).J≤1 by omega),hu⟩
    have ed:C e ∣ P:=eq.symm ▸ dvd
  
    have hq (L:Ideal Ambient) (hl:L∈S) (on:toJet f∈L) :
        orderOn L (K1_14_3R.chainCutter g) 1:=by
      have hx:=comp L hl e ei ep ed ed ((congrArg (fun u:Jet=> toJet u ∈ L) eq).mpr on) g u clr
      refine ⟨1,(liv L hl).1.prime.one_notMem,?_⟩
      rw [one_mul,pow_one]
      exact Ideal.mem_sup_left hx
    have ct:=K1_14_3R.chainCutter_caps_of_dvd ir.ne_zero c1 (by exact le_rfl) (dvd_of_eq eq) clr
    rw [eq] at hpair
    have lt:=paid_of_cut (k:=k) liv (show u1.J≤u1.B from bd) ir
      (hpair.no_common f ir (dvd_refl f)) ct (Nat.zero_lt_succ 0) hq a ha
    simp only [Nat.succ_eq_add_one,Nat.zero_add,one_mul] at lt
    simp only [mul_assoc,← Finset.mul_sum]
    apply (Nat.mul_le_mul_left q lt).trans
    have z':(ownShape f).J=0:=z
    clear lt
    fin_cases k <;> simp only [pairCap,u1,z',Nat.mul_zero,zero_mul,Nat.add_zero,zero_add,Nat.sub_zero,mul_one,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Fin.zero_eta,Fin.reduceFinMk]
    · simpa [mul_comm] using Nat.mul_le_mul_left (ownShape f).B hj
    · simpa [mul_comm] using Nat.mul_le_mul_left (ownShape f).U hj
    · exact (show q*((ownShape f).U*(ownShape f).B+(ownShape f).U*(ownShape f).B) ≤
          (ownShape f).U*_+_*(ownShape f).B from by
        exact (show q*((ownShape f).U*(ownShape f).B+(ownShape f).U*(ownShape f).B)=
          (ownShape f).U*((ownShape f).B*q)+((ownShape f).U*q)*(ownShape f).B by ring).trans_le
          (Nat.add_le_add (Nat.mul_le_mul_left _ hb) (Nat.mul_le_mul_right _ hu)))
    · simpa [mul_left_comm,mul_comm,mul_assoc] using Nat.mul_le_mul_left (ownShape f).U hu
  · push Not at pos
    apply le_trans (le_of_eq ?_) (Nat.zero_le _)
    exact sum_eq_zero fun I hi=>by rw [Nat.eq_zero_of_le_zero (pos I hi),mul_zero,zero_mul]

end Layer89
end
end

section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Layer89
open Finset Polynomial
open K1_14 (Shape Jet Seeds FX Equation)
open K1_14_2 (Ambient toJet UsesSeed)
open K1_14_2_2 (RowCaps Active dual orderOn FixedPart fixedOn mass sectionDegree)
open K1_14_2_2R (chainCompatible)
open K1_14_3 (NoMovingCommon)
open P1_7_4_1 (factorDegree own_J_le_B own_caps irreducible_cut caps_iff factorDegree_add ownShape)
open K1_14_2_2_4 (pairCap)
open K1_14_2_2_2_1 (divisor_caps jetDegree seedDegree)
open scoped Classical
variable {I:Ideal Ambient} {P Q f:Jet} {s t b:Shape} {S:Finset (Ideal Ambient)} {k:Fin 4} {q:ℕ}
noncomputable def fee (t:Shape) (k:Fin 4) (f:Jet):ℕ:=pairCap (ownShape f) t k

theorem fee_add (jt:t.J≤t.B) (nz:P≠0) (nz':Q≠0):
    fee t k (P*Q)=fee t k P+fee t k Q:=by
  have eq (s:Shape):pairCap s t 0=s.B*t.J+(t.B-t.J)*s.J := by
    change s.B*t.J+t.B*s.J-s.J*t.J=_
    rw [Nat.sub_mul,mul_comm s.J t.J,Nat.add_sub_assoc (Nat.mul_le_mul_right _ jt)]
  fin_cases k
  · change pairCap _ _ 0=fee t 0 P+fee t 0 Q
    rw [eq,show fee t 0 P= _ from eq _,show fee t 0 Q=_ from eq _]
    simp only [ownShape,factorDegree_add nz nz'];ring
  · change (ownShape (P*Q)).U*t.J + t.U*(ownShape (P*Q)).J = 
      ((ownShape P).U*t.J + t.U*(ownShape P).J) + ((ownShape Q).U*t.J + t.U*(ownShape Q).J)
    simp only [ownShape,factorDegree_add nz nz'];ring
  · change (ownShape (P*Q)).U*t.B + t.U*(ownShape (P*Q)).B = 
      ((ownShape P).U*t.B + t.U*(ownShape P).B) + ((ownShape Q).U*t.B + t.U*(ownShape Q).B)
    simp only [ownShape,factorDegree_add nz nz'];ring
  · change (ownShape (P*Q)).U*t.U=(ownShape P).U*t.U+(ownShape Q).U*t.U
    simp only [ownShape,factorDegree_add nz nz',add_mul]

theorem fee_le (jt:t.J≤t.B) (cap:RowCaps P s) :
    fee t k P ≤ pairCap s t k:=by
  have hb:(ownShape P).B≤s.B:=(caps_iff ..).mp cap 0
  have hj:(ownShape P).J≤s.J:=(caps_iff ..).mp cap 1
  have hu:(ownShape P).U≤s.U:=(caps_iff ..).mp cap 2
  have eq (s:Shape):pairCap s t 0=s.B*t.J+(t.B-t.J)*s.J := by
    change s.B*t.J+t.B*s.J-s.J*t.J=_
    rw [Nat.sub_mul,mul_comm s.J t.J,Nat.add_sub_assoc (Nat.mul_le_mul_right _ jt)]
  unfold fee
  fin_cases k
  · change pairCap _ _ 0 ≤ pairCap _ _ 0
    rw [eq,eq]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hb) (Nat.mul_le_mul_left _ hj)
  · exact Nat.add_le_add (Nat.mul_le_mul_right _ hu) (Nat.mul_le_mul_left _ hj)
  · exact Nat.add_le_add (Nat.mul_le_mul_right _ hu) (Nat.mul_le_mul_left _ hb)
  · exact Nat.mul_le_mul_right _ hu

def AllPaid (S:Finset (Ideal Ambient)) (t:Shape) (k:Fin 4) (P:Jet) (I:Ideal Ambient) (q:ℕ):Prop :=
  ∀ f:Jet, Irreducible f → f∣P → toJet f∈I → Paid S t k q f

theorem aggregate (liv:Live S) (jt:t.J≤t.B) (nz:P≠0) (w:Ideal Ambient→ℕ)
    (pay:∀I∈S,AllPaid S t k P I (w I))
    (a:Ideal Ambient→ℕ) (sm:∀I∈S,a I<K1.p) (on:∀I∈S,orderOn I P (a I)):
    (∑ I∈S, w I*a I*sectionDegree I k)≤fee t k P:=by
  let :UniqueFactorizationMonoid Seeds:=MvPolynomial.uniqueFactorizationMonoid (Fin 2)
  let :UniqueFactorizationMonoid Equation:=Polynomial.uniqueFactorizationMonoid (D:=Seeds)
  let :UniqueFactorizationMonoid Jet:=Polynomial.uniqueFactorizationMonoid (D:=Equation)
  have leaf (f:Jet) (ir:Irreducible f) (dvd:f∣P) (m:Ideal Ambient→ℕ)
      (ord:∀I∈S,orderOn I f (m I)):
      (∑ I∈S,w I*m I*sectionDegree I k)≤fee t k f:=by
    let T:=S.filter fun I=>0<m I
    by_cases ne:T.Nonempty
    · obtain ⟨J,hJ,hmax⟩:=exists_max_image T w ne
      obtain ⟨hj,pj⟩:=mem_filter.mp hJ
      obtain ⟨act,du⟩:=liv J hj
      have price:=pay J hj f ir dvd (on_mem act du pj (ord J hj)) m ord
      refine le_trans (sum_le_sum ?_) price
      intro I hi
      by_cases mm:0<m I
      · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hmax I (mem_filter.mpr ⟨hi,mm⟩)))
      · simp [Nat.eq_zero_of_not_pos mm]
    · refine le_trans (le_of_eq ?_) (Nat.zero_le _)
      refine sum_eq_zero fun I hi=>?_
      have z:m I=0:=Nat.eq_zero_of_not_pos fun p=>ne ⟨I,mem_filter.mpr ⟨hi,p⟩⟩
      simp [z]
  have claim (Q:Jet) (dvd:Q∣P) (m:Ideal Ambient→ℕ) (hm:∀I∈S,m I<K1.p)
      (ord:∀I∈S,orderOn I Q (m I)):
      (∑ I∈S,w I*m I*sectionDegree I k)≤fee t k Q:=by
    induction Q using UniqueFactorizationMonoid.induction_on_prime generalizing m with
    | h₁=>exact False.elim (nz (zero_dvd_iff.mp dvd))
    | h₂ v hu=>
      refine le_trans (le_of_eq ?_) (Nat.zero_le _)
      refine sum_eq_zero fun I hi=>?_
      have z:m I=0:=by
        obtain ⟨act,du⟩:=liv I hi
        by_contra! h
        have hx:=on_mem act du (Nat.pos_of_ne_zero h) (ord I hi)
        exact act.prime.ne_top (Ideal.eq_top_of_isUnit_mem _ hx (hu.map toJet))
      simp [z]
    | h₃ Q f nq pf ih=>
      have spl (I:Ideal Ambient) : ∃ b c:ℕ, I∈S→b+c=m I∧orderOn I f b∧orderOn I Q c:=by
        by_cases hi:I∈S
        · obtain ⟨act,du⟩:=liv I hi
          let _:=act.prime
          obtain ⟨b,c,h⟩:=Aux88.distribute act du f Q (m I) (hm I hi) (ord I hi)
          exact ⟨b,c,fun _=>h⟩
        · exact ⟨0,0,fun h=>False.elim (hi h)⟩
      choose b c h using spl
      have pr:=leaf f pf.irreducible ((dvd_mul_right f Q).trans dvd) b (fun I hi=>(h I hi).2.1)
      have recu:=ih ((dvd_mul_left Q f).trans dvd) c
        (fun I hi=>by have:=hm I hi;have:=(h I hi).1;omega) (fun I hi=>(h I hi).2.2)
      rw [fee_add jt pf.ne_zero nq]
      refine le_trans (le_of_eq ?_) (Nat.add_le_add pr recu)
      rw [←sum_add_distrib]
      exact sum_congr rfl fun I hi=>by rw [←(h I hi).1,mul_add,add_mul]
  exact claim P (dvd_refl _) a sm on

end Layer89
end
end

section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Layer89
open Finset Polynomial
open K1_14 (Shape Jet Seeds FX Equation)
open K1_14_2 (Ambient toJet UsesSeed)
open K1_14_2_2 (RowCaps Active dual orderOn FixedPart fixedOn mass sectionDegree)
open K1_14_2_2R (chainCompatible)
open K1_14_3 (NoMovingCommon)
open P1_7_4_1 (factorDegree own_J_le_B own_caps irreducible_cut caps_iff factorDegree_add ownShape)
open K1_14_2_2_4 (pairCap)
open K1_14_2_2_2_1 (divisor_caps jetDegree seedDegree)
open scoped Classical
variable {I:Ideal Ambient} {P Q f:Jet} {s t b:Shape} {S:Finset (Ideal Ambient)} {k:Fin 4} {q:ℕ}
abbrev Rate := ℕ × ℕ × ℕ
abbrev Scale := ℕ × ℕ × List Rate

def bill (m direct:ℕ) (c:ℕ) : List Rate → ℕ
  | [] => c*direct
  | (_,d,L)::tail => m*((c-d)*L) + bill m direct d tail

def Costed (m r direct N:ℕ) (T:Scale) : Prop :=
  T.1≤T.2.1*r ∧ bill m direct T.2.1 T.2.2 < m*T.1*(N+1)

instance (m r direct N:ℕ) (T:Scale):Decidable (Costed m r direct N T):=by
  unfold Costed
  infer_instance

abbrev Fees := Ideal Ambient → ℕ

private def vol (S:Finset (Ideal Ambient)) (μ w:Fees)
    (E d:ℕ) : ℕ:=∑I∈S,min E (d*w I)*μ I

private theorem recurse (μ w:Fees) (E c m D:ℕ) (l:List Rate)
    (sum:(∑ I∈S, w I*m*μ I)≤D)
    (adm:∀h∈l,E≤h.2.1*h.1 ∧ (∑ I∈S, if w I<h.1 then w I*μ I else 0)≤h.2.2) :
    m * vol S μ w E c ≤ bill m D c l:=by
  induction l generalizing c with
  | nil=>
    rw [bill]
    apply le_trans _ (Nat.mul_le_mul_left c sum)
    unfold vol
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun I hi=>?_
    apply le_trans (Nat.mul_le_mul_left m (Nat.mul_le_mul_right _ (min_le_right E (c*w I))))
    exact le_of_eq (by ring)
  | cons h l ih=>
    obtain ⟨q,d,L⟩:=h
    obtain ⟨ed,sl⟩:=adm (q,d,L) (List.mem_cons_self ..)
    change E≤d*q at ed
    have mem:=fun h hh=>adm h (List.mem_cons_of_mem _ hh)
    have step:vol S μ w E c ≤ (c-d)*L + vol S μ w E d:=by
      apply le_trans _ (Nat.add_le_add_right (Nat.mul_le_mul_left (c-d) sl) _)
      unfold vol
      rw [mul_sum,←sum_add_distrib]
      refine sum_le_sum fun I hi=>?_
      dsimp only
      split
      · rw [←mul_assoc,←add_mul]
        apply Nat.mul_le_mul_right
        rw [Nat.sub_mul]
        omega
      · have : E≤d*w I:=ed.trans (Nat.mul_le_mul_left d (by omega))
        rw [mul_zero,zero_add,min_eq_left this]
        exact Nat.mul_le_mul_right _ (min_le_left ..)
    rw [bill]
    apply le_trans (Nat.mul_le_mul_left m step)
    rw [mul_add]
    exact Nat.add_le_add_left (ih d mem) _

theorem telescope (μ w:Fees) (m r N D:ℕ) (T:Scale) (lower:∀I∈S,r≤w I)
    (main:(∑ I∈S, w I*m*μ I)≤D)
    (side:∀h∈T.2.2,T.1≤h.2.1*h.1 ∧ (∑ I∈S, if w I<h.1 then w I*μ I else 0)≤h.2.2)
    (cheap:Costed m r D N T): (∑I∈S,μ I)≤N:=by
  have bd:=(recurse μ w T.1 T.2.1 m D T.2.2 main side).trans_lt cheap.2
  have exactV:vol S μ w T.1 T.2.1=T.1*∑I∈S,μ I:=by
    unfold vol
    rw [mul_sum]
    exact sum_congr rfl fun I hi=>by rw [min_eq_left (cheap.1.trans (Nat.mul_le_mul_left _ (lower I hi)))]
  rw [exactV,←mul_assoc] at bd
  exact Nat.le_of_lt_succ (lt_of_mul_lt_mul_left bd (Nat.zero_le _))

def Bound (S:Finset (Ideal Ambient)) (P:Jet) (t:Shape) (k:Fin 4) (q L:ℕ):Prop :=
  ∃ G:Jet,G∣P ∧ fee t k G≤L ∧ ∀ I∈S, ¬AllPaid S t k P I q → toJet G∈I
theorem priced (liv:Live S) (jt:t.J≤t.B) (nz:P≠0) (cap:RowCaps P s)
    (m r N:ℕ) (T:Scale) (sm:m<K1.p)
    (on:∀I∈S,orderOn I P m)
    (first:∀I∈S,AllPaid S t k P I r)
    (bounds:∀h∈T.2.2,T.1≤h.2.1*h.1 ∧ Bound S P t k h.1 h.2.2)
    (cheap:Costed m r (pairCap s t k) N T):mass S k ≤ N:=by
  let C:=insert r (T.2.2.map Prod.fst).toFinset
  let d (I:Ideal Ambient):=C.filter (AllPaid S t k P I)
  have ex (I:Ideal Ambient):∃ w:ℕ, I∈S→ r≤w ∧ AllPaid S t k P I w ∧
      ∀h∈T.2.2,w<h.1→¬AllPaid S t k P I h.1:=by
    by_cases hi:I∈S
    · have h:(d I).Nonempty:=⟨r,mem_filter.mpr ⟨mem_insert_self ..,first I hi⟩⟩
      refine ⟨(d I).max' h,fun _=>⟨le_max' _ _ (mem_filter.mpr ⟨mem_insert_self ..,first I hi⟩),
        (mem_filter.mp (max'_mem _ h)).2,?_⟩⟩
      intro v hv gt hv'
      exact gt.not_ge (le_max' _ _ (mem_filter.mpr
        ⟨mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map.mpr ⟨v,hv,rfl⟩)),hv'⟩))
    · exact ⟨0,fun h=>False.elim (hi h)⟩
  choose w hw using ex
  have pay:=fun I hi=>(hw I hi).2.1
  have main:=(aggregate liv jt nz w pay (fun _=>m) (fun _ _=>sm) on).trans (fee_le jt cap)
  have side (h:Rate) (hh:h∈T.2.2):
      T.1≤h.2.1*h.1∧(∑I∈S,if w I<h.1 then w I*sectionDegree I k else 0)≤h.2.2:=by
    obtain ⟨eq,G,dvd,fee',sub⟩:=bounds h hh
    have gn:=ne_zero_of_dvd_ne_zero nz dvd
    let a (I:Ideal Ambient):ℕ:=if w I<h.1 then 1 else 0
    have cut:∀ I∈S,orderOn I G (a I):=by
      intro I hi
      obtain ⟨act,du⟩:=liv I hi
      refine ⟨1,act.prime.one_notMem,Ideal.mem_sup_left ?_⟩
      rw [one_mul]
      unfold a
      split
      next small=>rw [pow_one];exact sub I hi ((hw I hi).2.2 h hh small)
      next=>simp
    have ag:=aggregate liv jt gn w
      (k:=k) (fun I hi f ir d on'=>pay I hi f ir (d.trans dvd) on') a
      (fun I _=>by unfold a;split <;>decide) cut
    refine ⟨eq,le_trans (le_of_eq ?_) (ag.trans fee')⟩
    refine sum_congr rfl fun I _=>?_
    simp only [a]
    split <;>simp
  exact telescope (fun I=>sectionDegree I k) w m r N _ T (fun I hi=>(hw I hi).1) main side cheap

end Layer89
end
end

section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Layer89
open Finset Polynomial
open K1_14 (Shape Jet Seeds FX Equation)
open K1_14_2 (Ambient toJet UsesSeed)
open K1_14_2_2 (RowCaps Active dual orderOn FixedPart fixedOn mass sectionDegree)
open K1_14_2_2R (chainCompatible)
open K1_14_3 (NoMovingCommon)
open P1_7_4_1 (factorDegree own_J_le_B own_caps irreducible_cut caps_iff factorDegree_add ownShape)
open K1_14_2_2_4 (pairCap)
open K1_14_2_2_2_1 (divisor_caps jetDegree seedDegree)
open scoped Classical
variable {I:Ideal Ambient} {P Q f:Jet} {s t b:Shape} {S:Finset (Ideal Ambient)} {k:Fin 4} {q:ℕ}
/-- A common divisor condition that is closed under adjoining a new prime. -/
structure Stock (P:Jet) where
  forced:Jet→Prop
  unit:forced 1
  join:∀ {G f:Jet},G∣P → f∣P → Irreducible f → ¬f∣G →
    forced G → forced f → forced (G*f)

def Stock.Below (bag:Stock P) (t:Shape) (k:Fin 4) (L:ℕ):Prop :=
  ∀ G:Jet,G∣P → bag.forced G → fee t k G ≤ L

theorem Stock.maximal (bag:Stock P) (nz:P≠0) :
    ∃ G:Jet,G∣P ∧ bag.forced G ∧
      ∀ f:Jet,Irreducible f→f∣P→0<jetDegree f→bag.forced f→f∣G:=by
  let :UniqueFactorizationMonoid Seeds:=MvPolynomial.uniqueFactorizationMonoid (Fin 2)
  let :UniqueFactorizationMonoid Equation:=Polynomial.uniqueFactorizationMonoid (D:=Seeds)
  let :UniqueFactorizationMonoid Jet:=Polynomial.uniqueFactorizationMonoid (D:=Equation)
  let c (n:ℕ):Prop:=∃ G:Jet,G∣P ∧ bag.forced G ∧ jetDegree G=n
  let T:=(range (jetDegree P+1)).filter c
  have bound {G:Jet} (dv:G∣P) (z:bag.forced G):jetDegree G∈T:=by
    have le:jetDegree G≤jetDegree P:=(caps_iff ..).mp (divisor_caps nz (own_caps P) dv) 0
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le le),⟨G,dv,z,rfl⟩⟩
  have n:T.Nonempty:=⟨_,bound (one_dvd _) bag.unit⟩
  obtain ⟨G,dv,z,eq⟩:= (mem_filter.mp (max'_mem T n)).2
  refine ⟨G,dv,z,?_⟩
  intro f ir fd pos fo
  by_contra nf
  have gp:G*f∣P:=by
    obtain ⟨d,rfl⟩:=dv
    exact mul_dvd_mul_left G ((ir.prime.dvd_or_dvd fd).resolve_left nf)
  have le:=le_max' _ _ (bound gp (bag.join dv fd ir nf z fo))
  rw [←eq,K1_14_2_2_2_1.jetDegree_mul (ne_zero_of_dvd_ne_zero nz dv) ir.ne_zero] at le
  omega

variable {V:Jet→Prop} {m r:ℕ}

/-- The factor, numeric limits and helper bank are separate so a single
   stock can pay for many different projections. -/
structure Stage (S:Finset (Ideal Ambient)) (P:Jet) (t:Shape) : Prop where
  live:Live S
  narrow:t.J≤t.B
  compat:∀I∈S,chainCompatible P P I
  small:jetDegree P<K1.p
  seed:∀f:Jet,Irreducible f→f∣P→∀I∈S,toJet f∈I→UsesSeed f

def Stage.Pass (S:Finset (Ideal Ambient)) (t:Shape) (q:ℕ) (V:Jet→Prop) : Prop:=
  ∀Q:Jet,V Q→RowCaps Q t∧∀I∈S,orderOn I Q q

def Stage.Ordinary (P:Jet) (t:Shape) (q:ℕ) (V:Jet→Prop):Prop:=
  ∀f:Jet,Irreducible f→f∣P→UsesSeed f→0<jetDegree f→f.natDegree=0→
    (∀Q:Jet,V Q→f∣Q)→jetDegree f*q≤t.B∧seedDegree f*q≤t.U

def Stage.Test (P:Jet) (bag:Stock P) (V:Jet→Prop):Prop:=
  ∀f:Jet,Irreducible f→f∣P→UsesSeed f→0<f.natDegree→(∀Q:Jet,V Q→f∣Q)→bag.forced f

theorem ordinary_pos (act:Active I) (ir:Irreducible f) (on:toJet f∈I) :
    0<jetDegree f:=by
  have h:=own_J_le_B ir.ne_zero
  by_cases z:0<f.natDegree
  · exact z.trans_le h
  have z':f.natDegree=0:=by omega
  let e:=f.coeff 0
  have eq:(C e:Jet)=f:=(eq_C_of_natDegree_eq_zero z').symm
  have he:K1_14_2_2_4_3.ordinaryIncl e ∈ I := by
    rw [K1_14_2_2_4_3.ordinaryIncl_apply,eq];exact on
  have hn:I.comap K1_14_2_2_4_3.ordinaryIncl ≠ ⊥:=by
    intro hz
    have mem:e∈I.comap K1_14_2_2_4_3.ordinaryIncl:=he
    have ep:e=0:=by simpa [hz] using mem
    exact ir.ne_zero (by rw [←eq,ep,map_zero])
  obtain ⟨g,_,gp,hg⟩:=K1_14_2_2_4_3.ordinary_contraction act hn
  have mem:e∈I.comap K1_14_2_2_4_3.ordinaryIncl:=he
  rw [hg,Ideal.mem_span_singleton] at mem
  rw [←eq,K1_14_2_2_2_1.jetDegree_C]
  exact gp.trans_le (natDegree_le_of_dvd mem (fun hz=>ir.ne_zero (by rw [←eq,hz,map_zero])))
theorem Stage.test_paid (st:Stage S P t) (nz:P≠0) (pos:0<q) (small:q≤t.J)
    (test:Pass S t q V) (ord:Ordinary P t q V)
    (ir:Irreducible f) (dvd:f∣P) (hit:∃I∈S,toJet f∈I) (neg:¬Paid S t k q f):
    UsesSeed f∧0<f.natDegree∧∀Q:Jet,V Q→f∣Q:=by
  obtain ⟨I,hi,on⟩:=hit
  obtain ⟨act,du⟩:=st.live I hi
  have us:=st.seed f ir dvd I hi on
  have jd:=ordinary_pos act ir on
  have all:∀Q:Jet,V Q→f∣Q:=by
    intro Q v
    by_contra nf
    exact neg (paid_of_cut st.live st.narrow ir nf (test Q v).1 pos (fun I hi _=>(test Q v).2 I hi))
  refine ⟨us,?_,all⟩
  by_contra! hz
  have z:=Nat.eq_zero_of_le_zero hz
  obtain ⟨hb,hu⟩:=ord f ir dvd us jd z all
  have ls:(ownShape f).B<K1.p:=
    Nat.lt_of_le_of_lt ((caps_iff ..).mp (divisor_caps nz (own_caps P) dvd) 0) st.small
  exact neg (paid_chain st.live st.compat ir dvd z ls small hb hu)

theorem Stage.first (st:Stage S P t) (nz:P≠0) (pos:0<q) (small:q≤t.J)
    (test:Pass S t q V) (ord:Ordinary P t q V)
    (base:∀ f:Jet,Irreducible f→f∣P→UsesSeed f→0<f.natDegree→∃Q:Jet,V Q∧¬f∣Q):
    ∀I∈S, AllPaid S t k P I q:=by
  intro I hi f ir dvd on
  by_contra neg
  obtain ⟨us,hp,all⟩:=st.test_paid nz pos small test ord ir dvd ⟨I,hi,on⟩ neg
  obtain ⟨Q,hQ,nQ⟩:=base f ir dvd us hp
  exact nQ (all Q hQ)

theorem Stage.step (st:Stage S P t) (nz:P≠0) (pos:0<q) (small:q≤t.J)
    (test:Pass S t q V) (ord:Ordinary P t q V)
    {bag:Stock P} (src:Test P bag V) {L:ℕ} (limit:bag.Below t k L):
    Bound S P t k q L:=by
  obtain ⟨G,dv,fg,maxi⟩:=bag.maximal nz
  refine ⟨G,dv,limit G dv fg,?_⟩
  intro I hi fail
  unfold AllPaid at fail
  push Not at fail
  obtain ⟨f,ir,dvd,on,neg⟩:=fail
  obtain ⟨us,hp,all⟩:=st.test_paid nz pos small test ord ir dvd ⟨I,hi,on⟩ neg
  have fd:=maxi f ir dvd (ordinary_pos (st.live I hi).1 ir on) (src f ir dvd us hp all)
  exact I.mem_of_dvd (map_dvd toJet fd) on

theorem makeStage (liv:Live S) (jt:t.J≤t.B) (nz:P≠0) (cap:RowCaps P s)
    (sm:s.B<K1.p) (clean:FixedPart P s) (hcl:∀I∈S,¬fixedOn clean.equation I)
    (comp:∀I∈S,chainCompatible P P I):Stage S P t:=by
  refine ⟨liv,jt,comp,lt_of_le_of_lt ((caps_iff ..).mp cap 0) sm,?_⟩
  let :UniqueFactorizationMonoid Seeds:=MvPolynomial.uniqueFactorizationMonoid (Fin 2)
  let :UniqueFactorizationMonoid Equation:=Polynomial.uniqueFactorizationMonoid (D:=Seeds)
  let :UniqueFactorizationMonoid Jet:=Polynomial.uniqueFactorizationMonoid (D:=Equation)
  intro f ir dvd I hi on
  by_contra hf
  obtain ⟨g,hg⟩:=K1_14_3R.fixed_of_no_seed f hf
  rw [clean.factorization] at dvd
  rcases ir.prime.dvd_or_dvd dvd with dl | dr
  · exact hcl I hi (I.mem_of_dvd (map_dvd toJet dl) on)
  · rw [←hg] at ir dr
    exact clean.stripped g ir dr

end Layer89
end
end

section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Layer89
open Finset Polynomial
open K1_14 (Shape Jet Seeds FX Equation)
open K1_14_2 (Ambient toJet UsesSeed)
open K1_14_2_2 (RowCaps Active dual orderOn FixedPart fixedOn mass sectionDegree)
open K1_14_2_2R (chainCompatible)
open K1_14_3 (NoMovingCommon)
open P1_7_4_1 (factorDegree own_J_le_B own_caps irreducible_cut caps_iff factorDegree_add ownShape)
open K1_14_2_2_4 (pairCap)
open K1_14_2_2_2_1 (divisor_caps jetDegree seedDegree)
open scoped Classical
variable {I:Ideal Ambient} {P Q f:Jet} {s t b:Shape} {S:Finset (Ideal Ambient)} {k:Fin 4} {q:ℕ}
open Research6966 Oct86
open Research6966.HelperBankRank (cells)
open KoalaRect (rectEvaluated rectComplete)
open Module
open K1_14 (L)
open K1_14_1 (PoleData CRTLift centerEval evaluated_shape evaluated_mono)
open K1_14_2_2_2_1 (jetDegree_le seedDegree_le jetDegree_mul seedDegree_mul)
open scoped Polynomial
open K1_14_1_4 (doubleMap specialized evalRaw)
open Pade (totalJet)
open PadeRank (Plane box)
private theorem chart_total {K:Type*} [Field K] (a b u d:K) (an:a≠0) {Q:Plane K} (qn:Q≠0) :
    totalJet (PadeChart.chart a b u d Q)=totalJet Q := by
  let T:=PadeChart.chart a b u d
  have inj:Function.Injective T:=(PadeChart.chart_equiv a b u d an).1
  have after:T Q≠0:=(map_ne_zero_iff _ inj).mpr qn
  let j:=Q.natDegree+(T Q).natDegree+1
  have source:Q.natDegree<j:=by dsimp only [j];omega
  have target:(T Q).natDegree<j:=by dsimp only [j];omega
  have rel (c:ℕ):totalJet Q<c ↔ totalJet (T Q)<c := by
    let V:=box K c j
    let r:↥V→ₗ[K]V:=T.toLinearMap.restrict (fun _ q=>PadeChart.chart_box a b u d _ _ q)
    have ri:Function.Injective r:=fun _ _ eq=>Subtype.ext (inj (congrArg Subtype.val eq))
    have onto:Function.Surjective r:=LinearMap.surjective_of_injective (K:=K) (V:=↥V) (f:=r) ri
    constructor
    · intro low
      exact ((PadeRank.mem_box after).mp (PadeChart.chart_box a b u d _ _ ((PadeRank.mem_box qn).mpr ⟨low,source⟩))).1
    · intro low
      obtain ⟨R,eq⟩:=onto ⟨T Q,(PadeRank.mem_box after).mpr ⟨low,target⟩⟩
      have id:R.val=Q:=inj (congrArg Subtype.val eq)
      exact ((PadeRank.mem_box qn).mp (id ▸ R.property)).1
  exact le_antisymm (Nat.le_of_lt_succ ((rel _).mp (Nat.lt_succ_self _)))
    (Nat.le_of_lt_succ ((rel _).mpr (Nat.lt_succ_self _)))

theorem evaluated_weight {h W} {D:PoleData h} {Crt:CRTLift D} {N:Jet} {word} {s}
    (hp:0<h) (hl:h≤131070) (nn:N≠0) (ev:N∈K1_14_1.evaluated Crt word s W) :
    (131071-h)*jetDegree N≤W+N.natDegree := by
  let f:=algebraMap Seeds K1_14_3.SeedField
  obtain ⟨a,b,u,d,an,form⟩:=K1_14_1_4.specialized_affine_form Crt
  have chart:specialized Crt N=PadeChart.chart a b u d (doubleMap f N) := by
    have id:=RingHom.congr_fun form N;change specialized Crt N=_ at id
    rw [id]
    change _=(K1_14_1_4.substitute (RingHom.id _) _ _).comp (doubleMap f) N
    rw [K1_14_1_4.substitute_map,RingHom.id_comp]
  have fi:=IsFractionRing.injective Seeds K1_14_3.SeedField
  have nz:doubleMap f N≠0:=(map_ne_zero_iff (doubleMap f) (map_injective _ (map_injective _ fi))).mpr nn

  have spec:=K1_14_1_4.specialized_leading Crt nn
  have total:totalJet (specialized Crt N)=jetDegree N:=by
    rw [chart,chart_total a b u d an nz,HelperWeightCap.native_total f fi]
  by_contra! no
  have pos:0<jetDegree N:=by by_contra! z;rw [Nat.eq_zero_of_le_zero z,mul_zero] at no;omega
  have reduced:totalJet (specialized Crt N)≤jetDegree N-1 := (Pade.totalJet_le ..).mpr (by
    intro j i ne
    have slope:j≤N.natDegree := by
      rw [←spec.1]
      exact le_natDegree_of_ne_zero (show (specialized Crt N).coeff j≠0 from
        fun z=>ne (by rw [z,coeff_zero]))
    by_contra! lt
    have ge:=Nat.mul_le_mul_left (131071-h) (show jetDegree N ≤ i+j by omega)
    rw [mul_add] at ge
    have eq:131071-h=(131071-h-1)+1:=by omega
    have eq':(131071-h)*j=(131071-h-1)*j+j:=by nth_rw 1 [eq];ring
    exact ne (P0_10_1.rawPosition_zero hp hl Crt word ev j i (by omega)))
  omega
private theorem read_positions (P : Finset (ℕ×ℕ)) (V : Submodule FX Jet)
    (u : ℕ) (U : Fin 2 → ℕ)
    (fits : ∀ Q∈V, Q≠0 → seedDegree Q ≤ u ∧ ∀ z, PadeNativeQuotient.axis Q z ≤ U z)
    (lead : ∀ Q∈V, Q≠0 → (Q.natDegree,Q.leadingCoeff.natDegree)∈P) :
    finrank FX V ≤ P.card*area u U := by
  let coord (t:P):↥V→ₗ[FX]Seeds:=(((lcoeff Seeds t.val.2).restrictScalars FX).comp
    ((lcoeff Equation t.val.1).restrictScalars FX)).comp V.subtype
  let read:↥V→ₗ[FX](P→Index u U → FX):=LinearMap.pi fun t =>
    LinearMap.pi fun i => (MvPolynomial.lcoeff FX (expo i)).comp (coord t)
  have inj:Function.Injective read:=by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro q h
    apply Subtype.ext
    by_contra ne
    have nz:q.val≠0:=ne
    obtain ⟨tot,axes⟩ := fits q.val q.property nz
    let j := q.val.natDegree
    let i := q.val.leadingCoeff.natDegree
    let t:P:=⟨(j,i),lead q.val q.property nz⟩
    have test : (q.val.coeff j).coeff i = 0 := by
      apply MvPolynomial.ext
      intro e
      simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      by_contra hn
      have ht : K1_14_1.seedWeight e ≤ u :=
        (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hn)).trans ((seedDegree_le ..).mp tot j i)
      rw [K1_14_1_5.seedWeight_eq] at ht
      have he (z : Fin 2) : e z ≤ U z :=
        (MvPolynomial.le_degreeOf_of_mem_support z (MvPolynomial.mem_support_iff.mpr hn)).trans
          ((PadeNativeQuotient.axis_le ..).mp (axes z) j i)
      obtain ⟨a,ha⟩ := exists_idx e he ht
      have hr := congrFun (congrFun (LinearMap.mem_ker.mp h) t) a
      change ((q.val.coeff j).coeff i).coeff (expo a) = 0 at hr
      rw [ha] at hr
      exact hn hr
    dsimp only [j,i] at test
    rw [coeff_natDegree,coeff_natDegree] at test
    exact (leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr nz)) test
  have out:=LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_pi_fintype] at out
  simpa only [Module.finrank_pi, idx_card, sum_const, card_univ, Fintype.card_coe, smul_eq_mul] using out

private theorem power_jet {N:Jet} (nz:N≠0) (t:ℕ) : jetDegree (N^t)=t*jetDegree N := by
  induction t with
  | zero=>simp [jetDegree]
  | succ t ih=>rw [pow_succ,jetDegree_mul (pow_ne_zero _ nz) nz,ih,Nat.succ_mul]

private theorem power_seed {N:Jet} (nz:N≠0) (t:ℕ) : seedDegree (N^t)=t*seedDegree N := by
  induction t with
  | zero=>simp [seedDegree]
  | succ t ih=>rw [pow_succ,seedDegree_mul (pow_ne_zero _ nz) nz,ih,Nat.succ_mul]

theorem bank_rank {h W t:ℕ} (hp:0<h) (hl:h≤131070) {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    (s:Shape) (U:Fin 2→ℕ) {N:Jet} (nn:N≠0)
    {d : ℕ} {w : Fin 2 → ℕ}
    (htot : d ≤ seedDegree N) (haxes : ∀ z, w z ≤ PadeNativeQuotient.axis N z)
    (force:∀ P∈rectComplete Crt word s W U,N^t∣centerEval P) :
    let wt:=(131071-h-1)*jetDegree N
    let count:=(cells s h W t (jetDegree N) N.natDegree wt).card
    finrank FX (rectEvaluated Crt word s W U)≤count*
      slots s.U U d w t := by
  classical
  dsimp only
  let step:=131071-h
  let wt:=(step-1)*jetDegree N
  let V:=PadeResidualBank.residual Crt word s W U N t
  let pts:=cells s h W t (jetDegree N) N.natDegree wt
  have restored:=PadeResidualBank.restore Crt word s W U N t force
  let Lmul:=Algebra.lmul FX Jet (N^t)
  have inj:Function.Injective Lmul:=fun _ _ eq=>mul_left_cancel₀ (pow_ne_zero t nn) eq
  have same:finrank FX (rectEvaluated Crt word s W U)=finrank FX V := by
    rw [←restored]
    exact (Submodule.equivMapOfInjective Lmul inj V).finrank_eq.symm
  have src {q:Jet} (mem:q∈V):N^t*q∈rectEvaluated Crt word s W U:=restored ▸ (show
    Lmul q∈V.map Lmul from ⟨q,mem,rfl⟩)
  have totals {Q:Jet} (mem:Q∈V) (nz:Q≠0):t*seedDegree N+seedDegree Q≤s.U := by
    have source:=KoalaRect.rectEvaluated_le Crt word s W U (src mem)
    have deg:seedDegree (N^t*Q)≤s.U:= (seedDegree_le ..).mpr (by
      intro j i
      by_cases z:((N^t*Q).coeff j).coeff i=0
      · simp [z]
      · exact (evaluated_shape Crt word source j i z).2.2)
    rwa [seedDegree_mul (pow_ne_zero _ nn) nz,power_seed nn] at deg
  have axes {Q:Jet} (mem:Q∈V) (nz:Q≠0) (z:Fin 2):
      t*PadeNativeQuotient.axis N z+PadeNativeQuotient.axis Q z≤U z := by
    have cap: PadeNativeQuotient.axis (N^t*Q) z≤U z:=(PadeNativeQuotient.axis_le ..).mpr
      (fun j i=>KoalaRect.rectEvaluated_axis Crt word (src mem) j i z)
    rwa [PadeNativeQuotient.axis_mul (pow_ne_zero _ nn) nz,PadeNativeQuotient.axis_pow nn] at cap
  have leading (Q:Jet) (mem:Q∈V) (nz:Q≠0):(Q.natDegree,Q.leadingCoeff.natDegree)∈pts := by
    let j:=Q.natDegree
    let i:=Q.leadingCoeff.natDegree
    have a:=KoalaRect.rectEvaluated_le Crt word s W U (src mem)
    have jc:jetDegree (N^t*Q)≤s.B:=(jetDegree_le ..).mpr (fun j i ne=>(evaluated_shape Crt word a j i ne).1)
    have sn:=mul_ne_zero (pow_ne_zero t nn) nz
    have top:((N^t*Q).coeff (N^t*Q).natDegree).coeff (N^t*Q).leadingCoeff.natDegree≠0 := by
      rw [coeff_natDegree,coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr sn)
    have lim: (N^t*Q).natDegree≤s.J := (evaluated_shape Crt word a _ _ top).2.1
    rw [jetDegree_mul (pow_ne_zero _ nn) nz,power_jet nn] at jc
    rw [natDegree_mul (pow_ne_zero _ nn) nz,natDegree_pow] at lim
    have total:i+j≤jetDegree Q:=(jetDegree_le ..).mp le_rfl j i (by
      dsimp only [i,j];rw [coeff_natDegree,coeff_natDegree];exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr nz))
    have bnd:=evaluated_weight hp hl sn a
    rw [jetDegree_mul (pow_ne_zero _ nn) nz,power_jet nn,natDegree_mul (pow_ne_zero _ nn) nz,natDegree_pow] at bnd
    have snat:N.natDegree≤jetDegree N:=P1_7_4_1.own_J_le_B nn
    have paid:step*i+(step-1)*j+t*wt≤W:=by
      have ep:step=step-1+1:=by unfold step;omega
      have xx:step*(t*jetDegree N) = t*wt+t*jetDegree N:=by
        unfold wt
        nth_rw 1 [ep]
        ring
      have yy:step*j=(step-1)*j+j:=by nth_rw 1 [ep];ring
      change step*(t*jetDegree N+jetDegree Q)≤W+(t*N.natDegree+j) at bnd
      rw [mul_add,xx] at bnd
      have z:=Nat.mul_le_mul_left step total
      rw [mul_add,yy] at z
      have h:=Nat.mul_le_mul_left t snat
      omega
    change (j,i)∈cells s h W t (jetDegree N) N.natDegree wt
    rw [cells,ite_eq_left (by omega)]
    apply Finset.mem_filter.mpr
    refine ⟨?_,?_⟩
    · change (j,i)∈PadeRank.positions (s.B-t*jetDegree N+1) (s.J-t*N.natDegree+1)
      change t*N.natDegree+j≤s.J at lim
      simp [PadeRank.positions];omega
    · exact Nat.le_sub_of_add_le paid
  rw [same]
  have asum {Q : Jet} (mem:Q∈V) (nz:Q≠0) (z : Fin 2) :
      t*w z + PadeNativeQuotient.axis Q z ≤ U z :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left t (haxes z)) _).trans (axes mem nz z)
  have tsum {Q : Jet} (mem:Q∈V) (nz:Q≠0) : t*d + seedDegree Q ≤ s.U :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left t htot) _).trans (totals mem nz)
  unfold slots
  split
  · apply read_positions pts V _ _ _ leading
    intro Q mem nz
    refine ⟨by have := tsum mem nz; omega, ?_⟩
    intro z
    have := asum mem nz z
    omega
  · rename_i no
    have bot:V=⊥:=le_antisymm (by
      intro Q mem
      by_contra nz
      apply no
      have := tsum mem nz
      have := asum mem nz 0
      have := asum mem nz 1
      omega) bot_le
    rw [bot,finrank_bot,mul_zero]

end Layer89
end
end

section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Layer89
open Finset Polynomial
open K1_14 (Shape Jet Seeds FX Equation)
open K1_14_2 (Ambient toJet UsesSeed)
open K1_14_2_2 (RowCaps Active dual orderOn FixedPart fixedOn mass sectionDegree)
open K1_14_2_2R (chainCompatible)
open K1_14_3 (NoMovingCommon)
open P1_7_4_1 (factorDegree own_J_le_B own_caps irreducible_cut caps_iff factorDegree_add ownShape)
open K1_14_2_2_4 (pairCap)
open K1_14_2_2_2_1 (divisor_caps jetDegree seedDegree)
open scoped Classical
variable {I:Ideal Ambient} {P Q f:Jet} {s t b:Shape} {S:Finset (Ideal Ambient)} {k:Fin 4} {q:ℕ}
set_option maxSynthPendingDepth 24
open K1
open K1_14 (L seedHasse)
open K1_14 (seedEmbedding)
open K1_14_1 (PoleData CRTLift centerEval)
open K1_14_2_1_1
open K1_14_2_2_2_1 (jetDegree_le seedDegree_le seedDegree_mul)
open Research6966 Research6966.RectangularHelperShift
open Research6966.HelperAvoidance (power)
open KoalaRect (rectEvaluated rectComplete)
variable {h W top x:ℕ} {D:PoleData h} {Crt:CRTLift D} {word:K1.I→L}

theorem shift_root (G P R : Jet) (U e:ℕ)
    (hG:Irreducible G) (hmove:UsesSeed G) (hP:P≠0) (hGP:G∣P) (hsmall:U<K1.p)
    (hcaps:∀j i,((P.coeff j).coeff i).totalDegree≤U)
    (hhasse:∀i r,r<e→G∣seedHasse i r R):G^e∣R:=by
  obtain ⟨i, hpos⟩ := exists_view_degree_pos G hmove
  have hbound : (view i G).natDegree < p :=
    ((natDegree_le_of_dvd ((map_dvd_iff (view i)).mpr hGP)
      ((view i).map_ne_zero_iff.mpr hP)).trans (view_degree_le i P U hcaps)).trans_lt hsmall
  let : CharP FX p := charP_of_injective_ringHom seedEmbedding.injective p
  let : CharP OtherSeed p := charP_of_injective_ringHom (MvPolynomial.C_injective (Fin 1) FX) p
  have hirr : Irreducible (view i G) := (MulEquiv.irreducible_iff (view i)).mpr hG
  have hprime : Prime (view i G) := UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
  apply (map_dvd_iff (view i)).mp
  rw [map_pow]
  apply dvd_pow_of_dvd_hasse hprime (derivative_not_dvd _ hpos hbound)
  intro r hr
  rw [← view_seedHasse]
  exact (map_dvd_iff (view i)).mpr (hhasse i r hr)

theorem forced_power {h N W U : ℕ} (hh : 0<h) (hw : W<N) {G P R : Jet}
    (irr : Irreducible G) (seeded : UsesSeed G)
    (np : P≠0) (div : G∣P) (small : U<K1.p)
    (caps : ∀ j i, ((P.coeff j).coeff i).totalDegree≤U)
    (shifts : ∀ (i : Fin 2) a, W+2*h*a≤N-1 → G∣K1_14.seedHasse i a R) :
    G^(1+(N-1-W)/(2*h))∣R := by
  apply shift_root G P R U _ irr seeded np div small caps
  intro i a ha
  apply shifts i a
  have le : a≤(N-1-W)/(2*h) := by omega
  have := (Nat.le_div_iff_mul_le (by omega : 0<2*h)).mp le
  rw [Nat.mul_comm a] at this
  omega


theorem power_prime {h W top:ℕ} (hp:0<h) (lt:W<top) {D:PoleData h} (Crt:CRTLift D)
    (word:K1.I→L) (s:Shape) (U:Fin 2→ℕ) {G:Jet} (irr:Irreducible G)
    (uses:K1_14_2.UsesSeed G) (small:s.U<K1.p)
    (common:∀ Q∈rectEvaluated Crt word s (top-1) U,G∣Q) :
    ∀ P∈rectComplete Crt word s W U,G^(1+(top-1-W)/(2*h))∣centerEval P := by
  intro P mem
  have row:centerEval P∈rectEvaluated Crt word s W U:=Submodule.subset_span ⟨P,mem,rfl⟩
  by_cases zero:centerEval P=0
  · rw [zero];exact dvd_zero _
  apply forced_power hp lt irr uses zero
    (common _ (mono Crt word s U (by omega) row)) small
  · intro j i
    by_cases z:((centerEval P).coeff j).coeff i=0
    · simp [z]
    · exact (K1_14_1.evaluated_shape Crt word (KoalaRect.rectEvaluated_le Crt word s W U row) j i z).2.2
  · intro i r cap
    exact common _ (mono Crt word s U cap (shifted Crt word row i r))


def band (Crt:CRTLift D) (word:K1.I→L) (s:Shape) (top x:ℕ) (Q:Jet):Prop:=
  Q∈rectEvaluated Crt word s (top-1) (fun _=>x)

def Force (Crt:CRTLift D) (word:K1.I→L) (s:Shape) (top x:ℕ) (G:Jet):Prop:=
  ∀ (U:Fin 2→ℕ), (∀i,U i≤x)→ ∀ W, W<top→∀P∈rectComplete Crt word s W U,
    G^power top h W ∣ centerEval P

theorem forced (hp:0<h) (small:s.U<K1.p) (ir:Irreducible f) (us:UsesSeed f)
    (all:∀Q:Jet,band Crt word s top x Q→f∣Q):Force Crt word s top x f:=by
  intro U lim W lt
  apply power_prime hp lt Crt word s U ir us small
  intro Q mem
  apply all
  unfold band
  have sl:rectEvaluated Crt word s (top-1) U≤rectEvaluated Crt word s (top-1) (fun _=>x):=by
    apply Submodule.span_mono
    apply Set.image_mono
    intro R hr
    exact ⟨hr.1,fun j u a e nz i=>(hr.2 j u a e nz i).trans (lim i)⟩
  exact sl mem

theorem Force.mul {A B:Jet} (left:Force Crt word s top x A)
    (right:Force Crt word s top x B) (rel:IsRelPrime A B):Force Crt word s top x (A*B):=by
  intro U lim W lt P mem
  rw [mul_pow]
  exact rel.pow_left.pow_right.mul_dvd (left U lim W lt P mem) (right U lim W lt P mem)

def moving (P:Jet) (Crt:CRTLift D) (word:K1.I→L) (s:Shape) (top x:ℕ):Stock P where
  forced G:=Force Crt word s top x G ∧ (G=1∨(G≠0 ∧ 0<G.natDegree ∧ 0<seedDegree G))
  unit:=⟨fun _ _ _ _ _ _=>by simp,Or.inl rfl⟩
  join:=by
    let :UniqueFactorizationMonoid Seeds:=MvPolynomial.uniqueFactorizationMonoid (Fin 2)
    let :UniqueFactorizationMonoid Equation:=Polynomial.uniqueFactorizationMonoid (D:=Seeds)
    let :UniqueFactorizationMonoid Jet:=Polynomial.uniqueFactorizationMonoid (D:=Equation)
    intro G f gd fd ir nf gf ff
    have cp:IsRelPrime G f:=(ir.isRelPrime_iff_not_dvd.mpr nf).symm
    refine ⟨gf.1.mul ff.1 cp,Or.inr ?_⟩
    obtain ⟨fn,sl,sd⟩:=ff.2.resolve_left (fun e=>ir.not_isUnit (e ▸ isUnit_one))
    have gn:G≠0:=fun e=>nf (e ▸ dvd_zero _)
    rw [natDegree_mul gn fn,seedDegree_mul gn fn]
    exact ⟨mul_ne_zero gn fn,by omega,by omega⟩

theorem moving_test (hp:0<h) (small:s.U<K1.p):
    Stage.Test P (moving P Crt word s top x) (band Crt word s top x):=by
  intro f ir fd us sl all
  refine ⟨forced hp small ir us all,Or.inr ⟨ir.ne_zero,sl,?_⟩⟩
  obtain ⟨j,i,ne⟩:=us
  exact ne.trans_le ((seedDegree_le ..).mp le_rfl j i)

end Layer89
end
end

section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Layer89
open Finset Polynomial
open K1_14 (Shape Jet Seeds FX Equation)
open K1_14_2 (Ambient toJet UsesSeed)
open K1_14_2_2 (RowCaps Active dual orderOn FixedPart fixedOn mass sectionDegree)
open K1_14_2_2R (chainCompatible)
open K1_14_3 (NoMovingCommon)
open P1_7_4_1 (factorDegree own_J_le_B own_caps irreducible_cut caps_iff factorDegree_add ownShape)
open K1_14_2_2_4 (pairCap)
open K1_14_2_2_2_1 (divisor_caps jetDegree seedDegree)
open scoped Classical
variable {I:Ideal Ambient} {P Q f:Jet} {s t b:Shape} {S:Finset (Ideal Ambient)} {k:Fin 4} {q:ℕ}
open Oct86 Research6966
open K1_14 (triangle L shapeSum)
open K1_14_1 (PoleData CRTLift centerEval evaluated)
open Research6966.HelperBankRank (cells)
open KoalaRect (rectEvaluated rectComplete)
open Module
open HelperAvoidance (debitAt triSlots power)
open HelperWindowIntervals (bound cutoff slotLimit)
open HelperWindowPrefix (volume)
open Research6969.PhysicalWindow (Request agreement Cover covered)
open scoped Polynomial

def Tail (b:Request) : Prop:= 0<b.slope ∨ b.shape.B < b.shape.J*b.jet ∨ b.shape.U<b.shape.J*b.seed

instance (b:Request):Decidable (Tail b):=by unfold Tail;infer_instance
theorem positive (b:Request) (x y:ℕ) {lo hi h:ℕ} (hh:0<h) (low:lo≤h) (high:h≤hi)
    (narrow:b.shape.J<131071-hi) (extend:Tail b) (checked:Check b x y lo hi) :
    Margin b x y h := by
  apply HelperWindowIntervals.positive b.shape agreement b.reserve lo hi h b.jet b.slope b.weight
    (b.limit b.shape.U) _ _ b.bank.nodeRows b.bank.poleMoment _ hh low high narrow _ checked
  intro k hk
  rcases HelperWindowIntervals.triangle_tail b.shape b.jet b.shape.U b.seed k hk with h | h | h
  · left
    unfold triSlots at h
    split at h
    · unfold triangle at h
      have m := Nat.mul_le_mul (Nat.le_add_left 1 (b.shape.U - k*b.seed))
        (Nat.le_add_left 2 (b.shape.U - k*b.seed))
      omega
    · rename_i hn
      simp [short,hn]
  · exact Or.inr (Or.inl h)
  · have hh:b.shape.J < k:=by simpa using h
    rcases extend with slope|bnd|u
    · exact Or.inr (Or.inr (h.trans_le (Nat.mul_le_mul_left k slope)))
    · exact Or.inr (Or.inl (bnd.trans_le (Nat.mul_le_mul_right _ hh.le)))
    · have bad:=u.trans_le (Nat.mul_le_mul_right _ hh.le)
      left
      simp [short,bad.not_ge]

private theorem cells_mono (s:Shape) (h W k:ℕ) {a A b B L L':ℕ} (aa:a≤A) (bb:b≤B) (ll:L≤L') :
    cells s h W k A B L' ⊆cells s h W k a b L := by
  intro t ht
  have ax:=Nat.mul_le_mul_left k aa
  have bx:=Nat.mul_le_mul_left k bb
  have lx:=Nat.mul_le_mul_left k ll
  unfold cells at ht ⊢
  split at ht
  · rename_i room
    rw [ite_eq_left (by omega)]
    obtain ⟨pos,weight⟩:=mem_filter.mp ht
    apply mem_filter.mpr
    constructor
    · simp [PadeRank.positions] at pos ⊢;omega
    · exact weight.trans (Nat.sub_le_sub_left lx W)
  · simp at ht

private theorem width {h N:ℕ} {s:Shape} (nz:0<N) (wide:s.B*(131071-h)≤N) :
    K1_14_1.rawWidthCond h s (N-1) := by
  intro q hq j _
  rw [Nat.sub_add_cancel nz]
  exact (Nat.mul_le_mul_right _ hq).trans (wide.trans (Nat.le_add_right N j))

theorem contradiction (b:Request) (x y:ℕ) (xy:x≤y) (yu:y≤b.shape.U)
    {h:ℕ} (hp:0<h) (hl:h≤131070) {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    {F:Jet} (fn:F≠0)
    (htot:b.seed≤seedDegree F) (aCap:b.jet≤jetDegree F) (bCap:b.slope≤F.natDegree)
    (lCap:b.weight≤(131071-h-1)*jetDegree F)
    (small:b.shape.B<K1.p) (nz:0<b.top h) (wide:b.shape.B*(131071-h)≤b.top h)
    (num:P1_7_1.nodeRows b.shape≤b.bank.nodeRows)
    (pole:P1_7_1.groupedPoleMoment b.shape.B b.shape.J≤b.bank.poleMoment)
    (pos:Margin b x y h)
    (force:∀ i W,W<b.top h→∀ P∈rectComplete Crt word b.shape W (byAxis i x y),
      F^(power (b.top h) h W)∣centerEval P) : False := by
  obtain ⟨i,p,q,hpq,hlarge,haxes⟩ :=
    orient b.seed (PadeNativeQuotient.axis F) (htot.trans (seedDegree_le_axis_sum F))
  have box : ∀ z, byAxis i x y z ≤ b.shape.U := by
    intro z; unfold byAxis; split <;> omega
  have floor := rectRankFloor hp hl (hl.trans_lt (by decide)) Crt word b.shape (b.top h-1)
    (byAxis i x y) box small (width nz wide) num pole
  rw [Nat.sub_add_cancel nz, area_axis, debit_axis] at floor
  have cost (W:ℕ) (hw:W∈range (b.top h)) :
      finrank FX (rectEvaluated Crt word b.shape W (byAxis i x y)) ≤
      debitAt b.shape h (b.top h) W b.jet b.slope b.weight (short b.shape.U x y b.seed) := by
    have rank := Layer89.bank_rank hp hl Crt word b.shape (byAxis i x y) fn htot haxes
      (force i W (mem_range.mp hw))
    exact rank.trans (Nat.mul_le_mul (card_le_card (cells_mono b.shape h W _ aCap bCap lCap))
      (slots_le _ _ _ _ _ _ _ _ xy hpq hlarge))
  exact (Nat.not_lt_of_ge (floor.trans (Nat.add_le_add_left (sum_le_sum cost) _))) pos


end Layer89
end
end

section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Layer89
open Finset Polynomial
open K1_14 (Shape Jet Seeds FX Equation)
open K1_14_2 (Ambient toJet UsesSeed)
open K1_14_2_2 (RowCaps Active dual orderOn FixedPart fixedOn mass sectionDegree)
open K1_14_2_2R (chainCompatible)
open K1_14_3 (NoMovingCommon)
open P1_7_4_1 (factorDegree own_J_le_B own_caps irreducible_cut caps_iff factorDegree_add ownShape)
open K1_14_2_2_4 (pairCap)
open K1_14_2_2_2_1 (divisor_caps jetDegree seedDegree)
open scoped Classical
variable {I:Ideal Ambient} {P Q f:Jet} {s t b:Shape} {S:Finset (Ideal Ambient)} {k:Fin 4} {q:ℕ}
open K1_14 (L)
open K1_14_1 (PoleData CRTLift)
open Research6969.PhysicalWindow (Request agreement Cover covered)
open Lower6960.HelperSource (cutoffCount WidthGuard)
open Research6966
open Oct86
variable {h:ℕ} {D:PoleData h} {Crt:CRTLift D} {word:K1.I→L}

structure Point where
  b:ℕ
  j:ℕ
  u:ℕ

structure Probe where
  dir:Point
  x:ℕ
  y:ℕ
  ends:List ℕ

abbrev charge (b:P1_7.Bank) (q:ℕ) (g:Point):Request :=
  ⟨b,q-1,g.b,g.j,128451*g.b,g.u⟩

abbrev ceiling (t:Shape) (q h:ℕ):ℕ:=cutoffCount t agreement h (q-1)

structure Bank where
  base:P1_7.Bank
  side:ℕ

abbrev Bank.shape (u:Bank):Shape:=u.base.shape

abbrev Bank.value (u:Bank) (q:ℕ) (Crt:CRTLift D) (word:K1.I→L) : Jet→Prop :=
  band Crt word u.shape (ceiling u.shape q h) u.side

abbrev Bank.push (u:Bank) (q:ℕ) (Crt:CRTLift D) (word:K1.I→L):Jet→Prop:=
  Force Crt word u.shape (ceiling u.shape q h) u.side

def Bank.Fit (u:Bank) (q:ℕ):Prop :=
  u.shape.J<128452 ∧ u.shape.U<K1.p ∧ q≤u.shape.J ∧
  2*(q-1)≤u.shape.B ∧ WidthGuard u.base agreement 2407 (q-1)

instance (u:Bank) (q:ℕ):Decidable (u.Fit q):=by unfold Bank.Fit WidthGuard;infer_instance

def fits (u:Bank) (q:ℕ) (p:Probe):Prop :=
  p.x≤p.y ∧ p.y≤u.side ∧ p.y≤u.shape.U ∧ Tail (charge u.base q p.dir) ∧
    Oct86.test (charge u.base q p.dir) p.x p.y 2599 2407 p.ends=true

instance (u:Bank) (q:ℕ) (p:Probe):Decidable (fits u q p):=by unfold fits;infer_instance

def Above (x y:Point):Prop:=x.b≤y.b∧x.j≤y.j∧x.u≤y.u
instance (x y:Point):Decidable (Above x y):=by unfold Above;infer_instance

def grade (P:Jet):Point:=⟨jetDegree P,P.natDegree,seedDegree P⟩

theorem grade_mul (p:P≠0) (q:Q≠0):grade (P*Q)=
    ⟨jetDegree P+jetDegree Q,P.natDegree+Q.natDegree,seedDegree P+seedDegree Q⟩:=by
  simp only [grade,K1_14_2_2_2_1.jetDegree_mul p q,natDegree_mul p q,K1_14_2_2_2_1.seedDegree_mul p q]

theorem exclude {u:Bank} {p:Probe} (good:P3_7_1.BankOK u.base)
    (lo:2407≤h) (hi:h≤2599) (fit:u.Fit q) (hit:fits u q p)
    (nz:P≠0) (push:u.push q Crt word P) (ge:Above p.dir (grade P)):False:=by
  let row:=charge u.base q p.dir
  obtain ⟨xy,ys,yu,sl,tf⟩:=hit
  obtain ⟨l,r,lh,hr,rl,ck⟩:=covered (Oct86.cover tf) lo hi
  have narrow:u.shape.J<131071-r:=fit.1.trans_le (by omega)
  have mar:Margin row p.x p.y h:=Layer89.positive row p.x p.y (by omega) lh hr narrow sl ck
  have hw:=Lower6960.HelperSource.width_at_height u.base agreement 2407 h (q-1)
    lo (by omega) fit.2.2.2.1 fit.2.2.2.2
  have hwt:row.weight≤(131071-h-1)*jetDegree P:=by
    exact Nat.mul_le_mul (by omega:128451≤131071-h-1) ge.1
  apply Layer89.contradiction row p.x p.y xy yu (by omega) (by omega) Crt word nz
    ge.2.2 ge.1 ge.2.1 hwt good.moment.2 ((Nat.zero_le _).trans_lt hw)
    hw.le good.nodes.le good.moment.1 mar
  intro i W hW
  exact push _ (fun j=>by unfold byAxis;split <;>omega) W hW

theorem extract {u:Bank} {p:Probe} (good:P3_7_1.BankOK u.base)
    (lo:2407≤h) (hi:h≤2599) (fit:u.Fit q) (hit:fits u q p)
    (ir:Irreducible f) (us:UsesSeed f) (ge:Above p.dir (grade f)):
    ∃Q:Jet,u.value q Crt word Q∧¬f∣Q:=by
  by_contra! no
  exact exclude good lo hi fit hit ir.ne_zero (forced (by omega) fit.2.1 ir us no) ge

def OrdinaryOK (u:Bank) (q:ℕ) (a c:Probe):Prop:=
  fits u q a ∧ fits u q c ∧
  Above a.dir ⟨u.shape.B/q+1,0,1⟩ ∧ Above c.dir ⟨1,0,u.shape.U/q+1⟩
instance (u:Bank) (q:ℕ) (a c:Probe):Decidable (OrdinaryOK u q a c):=by unfold OrdinaryOK;infer_instance

theorem ordinary {u:Bank} {a c:Probe} (good:P3_7_1.BankOK u.base)
    (lo:2407≤h) (hi:h≤2599) (fit:u.Fit q)
    (proof:OrdinaryOK u q a c) :
    Stage.Ordinary P u.shape q (u.value q Crt word):=by
  intro f ir _ us jp _ no
  have up:0<seedDegree f:=by
    obtain ⟨j,i,e⟩:=us
    exact e.trans_le ((K1_14_2_2_2_1.seedDegree_le ..).mp le_rfl j i)
  constructor
  · by_contra! bad
    have le:=Nat.div_lt_of_lt_mul (bad.trans_eq (Nat.mul_comm ..))
    have test:Above a.dir (grade f):=by
      obtain ⟨e,g,h'⟩:=proof.2.2.1
      exact ⟨e.trans le,g.trans (Nat.zero_le _),h'.trans up⟩
    obtain ⟨Q,on,hq⟩:=extract good lo hi fit proof.1 ir us test
    exact hq (no _ on)
  · by_contra! bad
    have le:=Nat.div_lt_of_lt_mul (bad.trans_eq (Nat.mul_comm ..))
    have test:Above c.dir (grade f):=by
      obtain ⟨e,g,h'⟩:=proof.2.2.2
      exact ⟨e.trans jp,g.trans (Nat.zero_le _),h'.trans le⟩
    obtain ⟨Q,on,hq⟩:=extract good lo hi fit proof.2.1 ir us test
    exact hq (no _ on)

end Layer89
end
end

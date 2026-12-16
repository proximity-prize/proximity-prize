import ProximityPrize.SubmissionLower.Aux88
set_option autoImplicit false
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

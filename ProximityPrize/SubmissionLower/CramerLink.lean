import ProximityPrize.SubmissionLower.CramerRowsOde
import ProximityPrize.SubmissionLower.Sky056
import ProximityPrize.SubmissionLower.Rows

section PackCramerOde
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1800000
noncomputable section
namespace Koala29.Cramer
open Finset Polynomial
open scoped Classical
variable {F E α ι : Type*} [Field F] [Field E] [Algebra F E]
  [CharP F 2130706433] {I : Finset ι} {U : Finset α} {e : ℕ}
theorem ode_card (φ : F[X] →ₐ[F] E) (hφ : Function.Injective φ)
    (A B C D : E[X]) (f : α → F[X]) (pt : α → F) (pin msg : ι → F)
    (hn : I.card = 262144) (hpt : Set.InjOn pt ↑U) (hpin : Set.InjOn pin ↑I)
    (hdist : Set.InjOn f ↑U) (hd : ∀ z ∈ U, (f z).natDegree ≤ 132300)
    (he : 0 < e) (ha : A.natDegree ≤ e) (hb : B.natDegree ≤ e)
    (hc : C.natDegree ≤ e) (hd' : D.natDegree ≤ e)
    (hA : ∀ z ∈ U, A.eval (algebraMap F E (pt z)) ≠ 0)
    (hode : ∀ z ∈ U,
      A.eval (algebraMap F E (pt z)) * φ (hasseDeriv 2 (f z)) +
      B.eval (algebraMap F E (pt z)) * φ ((f z).derivative) +
      C.eval (algebraMap F E (pt z)) * φ (f z) + D.eval (algebraMap F E (pt z)) = 0)
    (hm : ∀ z ∈ U, 178305 ≤ (I.filter fun i => (f z).eval (pin i) = msg i).card) :
    U.card ≤ 432302*e := by
  let p : α → Poly F := fun z =>
    if hz : z ∈ U then
      ⟨f z, mem_degreeLE.mpr (natDegree_le_iff_degree_le.mp (hd z hz))⟩ else 0
  have hp (z : α) (hz : z ∈ U) : (p z).val = f z := by simp only [p, dif_pos hz]
  have hinj : Set.InjOn (fun z => (p z).val) ↑U := by
    intro x hx y hy h
    exact hdist hx hy ((hp x hx).symm.trans (h.trans (hp y hy)))
  have hpol (ℓ : Rows F →ₗ[F] F) (w : Module.Dual F E) :
      ∃ P : F[X], P.natDegree ≤ e ∧ ∀ z ∈ U,
        ℓ (odeRows φ A B C D pt z w) = P.eval (pt z) := by
    obtain ⟨P, hP, hp'⟩ := odeRows_poly φ A B C D pt ha hb hc hd' ℓ w
    exact ⟨P, hP, fun z _ => hp' z⟩
  have horig (z : α) (hz : z ∈ U) (w : Module.Dual F E) :
      odeRows φ A B C D pt z w (p z,1) = 0 := by
    change w (A.eval (algebraMap F E (pt z))*φ (hasseDeriv 2 (p z).val) +
      B.eval (algebraMap F E (pt z))*φ (p z).val.derivative +
      C.eval (algebraMap F E (pt z))*φ (p z).val +
      D.eval (algebraMap F E (pt z))*algebraMap F E 1) = 0
    rw [map_one, mul_one, hp z hz, hode z hz, map_zero]
  have h := polynomial_rule (odeRows φ A B C D pt) p pt pin msg hpt hpin hinj hpol horig
  apply h.card hn he
  · intro z hz
    simpa only [hp z hz] using hm z hz
  intro z hz
  rw [rowRank_empty]
  exact odeAt_rank φ hφ (b := B.eval (algebraMap F E (pt z)))
    (c := C.eval (algebraMap F E (pt z))) (d := D.eval (algebraMap F E (pt z))) (hA z hz)
end Koala29.Cramer
end
end PackCramerOde

section PackCramerLink
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open scoped Classical


private theorem seed_point_power (g : Decoders) (w z : K) :
    point g w z 4 = (point g w z 3)^2130706433 := by
  rw [fourth,third,← map_sub,← map_sub,← map_sub]
  exact map_pow label (z-w) 2130706433

theorem linear_card (Γ : Finset K) (r : I → K) (g : Decoders) (w : K) (H : R) (a b : ℕ)
    (ha : wt (seedF slots 0) H ≤ a) (hb : wt (seedF slots 1) H ≤ b)
    (hap : a < 2130706433) (he : 0 < a+2130706433*b)
    (hx : wt (jetF slots) H ≤ 1) (hy : wt (idxF slots) H = 2)
    (hh : ∀ z ∈ Γ, MvPolynomial.aeval (point g w z) H = 0)
    (hi : Set.InjOn g (Γ : Set K)) (hd : ∀ z ∈ Γ, (g z).natDegree ≤ 132300)
    (hm : ∀ z ∈ Γ, 178305 ≤ (marks r (g z)).card) :
    Γ.card ≤ 500000*a + 1000000000000000*b := by
  have hs (d : Fin 5 →₀ ℕ) (h : d ∈ H.support) :
      d 0 + d 1 + d 2 ≤ 1 ∧ d 3 ≤ a ∧ d 4 ≤ b :=
    ⟨(le_sup (f:=jetF slots) h).trans hx,
      (le_sup (f:=seedF slots 0) h).trans ha,(le_sup (f:=seedF slots 1) h).trans hb⟩
  have hw : ∃ d ∈ H.support, d 2 = 1 := by
    by_contra! hv
    have hl : wt (idxF slots) H ≤ 1 := by
      refine Finset.sup_le fun d h => ?_
      change d 1 + 2*d 2 ≤ 1
      have := (hs d h).1
      have := hv d h
      omega
    omega
  obtain ⟨A,B,C,D,hA,h₀,h₁,h₂,h₃,h₄⟩ :=
    Koala29.Cramer.linear_form H hap hs hw
  letI : Algebra K Ω := label.toAlgebra
  let m := (algebraMap BaseField Ω).comp ((algebraMap (Polynomial L) BaseField).comp
    (Polynomial.mapRingHom (algebraMap K L)))
  let φ : Polynomial K →ₐ[K] Ω := {
    m with
    commutes' := by
      intro x
      change algebraMap BaseField Ω (algebraMap (Polynomial L) BaseField
        ((Polynomial.C x).map (algebraMap K L))) = label x
      rw [Polynomial.map_C];rfl }
  have hφ : Function.Injective φ :=
    (algebraMap BaseField Ω).injective.comp
      ((IsFractionRing.injective (Polynomial L) BaseField).comp
        (Polynomial.map_injective _ (algebraMap K L).injective))
  let pt : K → K := fun z => z-w
  have hp : Function.Injective pt := fun _ _ h => sub_left_inj.mp h
  let U := Γ.filter fun z => A.eval (label (pt z)) ≠ 0
  have hu : U ⊆ Γ := filter_subset _ _
  have hexc : (Γ \ U).card ≤ a+2130706433*b := by
    have hn := label.injective.comp hp
    rw [← card_image_of_injective (Γ \ U) hn]
    apply le_trans _ h₀
    apply Polynomial.card_le_degree_of_subset_roots
    intro y hy'
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy'
    apply (Polynomial.mem_roots hA).mpr
    by_contra hn'
    exact (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,hn'⟩)
  have hcar : (univ : Finset I).card = 262144 := card_univ.trans IRSProfile.card_index
  have hgood : U.card ≤ 432302*(a+2130706433*b) := by
    apply Koala29.Cramer.ode_card φ hφ A B C D g pt P1.node r hcar hp.injOn
      P1.node.injective.injOn (hi.mono (show U ⊆ Γ from hu)) (fun z hz => hd z (hu hz))
      he h₀ h₁ h₂ h₃
    · exact fun z hz => (mem_filter.mp hz).2
    · intro z hz
      have hpower : point g w z 4 = (point g w z 3)^2130706433 :=
        seed_point_power g w z
      have h := hh z (hu hz)
      rw [h₄ _ hpower] at h
      have hW : point g w z 2 = φ (Polynomial.hasseDeriv 2 (g z)) := by
        change algebraMap BaseField Ω (algebraMap (Polynomial L) BaseField
          (Polynomial.hasseDeriv 2 ((g z).map (algebraMap K L)))) = _
        rw [Polynomial.hasseDeriv_map];rfl
      have hZ : point g w z 1 = φ (g z).derivative := by
        change algebraMap BaseField Ω (algebraMap (Polynomial L) BaseField
          (((g z).map (algebraMap K L)).derivative)) = _
        rw [Polynomial.derivative_map];rfl
      rw [hW,hZ] at h
      exact h
    · intro z hz
      apply (hm z (hu hz)).trans
      apply Finset.card_le_card
      intro i hi'
      unfold marks at hi'
      exact (@Finset.mem_filter I _ (fun _ => Classical.propDecidable _) _ i).mpr
        ⟨Finset.mem_univ i,(Finset.mem_filter.mp hi').2⟩
  have hc := card_sdiff_add_card_eq_card hu
  omega

end Iris71.Geo
end
end PackCramerLink

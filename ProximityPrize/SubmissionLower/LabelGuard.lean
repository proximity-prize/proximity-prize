import ProximityPrize.SubmissionLower.P16Arc029
import ProximityPrize.SubmissionLower.LabelBand
import ProximityPrize.SubmissionLower.P16LabelFleet

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Banner
open Deck Gauge Pool Plane Module MvPolynomial Koala73.Geometry
open scoped Classical Polynomial
variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {φ : MvPolynomial (Fin 4) E →ₐ[E] Φ} {H : MvPolynomial (Fin 4) E}
  {δ : Derivation ℤ Φ Φ} {d₀ : Derivation ℤ E E}
  {S : Submodule E (Polynomial Φ)} {A B : Submodule E Φ} {i j a w n k v : ℕ}

open UniqueFactorizationMonoid

private theorem higherCopies {f Q : Polynomial Φ} (hf : Irreducible f) (hm : f.Monic)
    (hq : Q ≠ 0) (h : f^(k+1) ∣ Q) : f ∈ parts Q ∧ k < copies Q f := by
  classical
  constructor
  · exact Multiset.mem_toFinset.mpr ((Polynomial.mem_normalizedFactors_iff hq).mpr
      ⟨hf,hm,dvd_trans (dvd_pow_self _ (by omega)) h⟩)
  · have hle := Multiset.le_iff_count.mp
      ((dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero _ hf.ne_zero) hq).mp h) f
    rw [normalizedFactors_pow,normalizedFactors_irreducible hf,hm.normalize_eq_self] at hle
    change k+1 ≤ Multiset.count f (normalizedFactors Q)
    simpa using hle

variable [CharP E 2130706433] [Infinite E] [CharP Φ 2130706433]

private theorem manyConstants (δ : Derivation ℤ Φ Φ) :
    Set.Infinite {x : E | coeffDer δ (Polynomial.C (algebraMap E Φ x)) = 0} := by
  let _ := CharP.char_is_prime_of_pos E 2130706433
  apply (Set.infinite_range_of_injective (frobenius_inj E 2130706433)).mono
  rintro _ ⟨x,rfl⟩
  change coeffDer δ (Polynomial.C (algebraMap E Φ (frobenius E 2130706433 x))) = 0
  rw [coeffDer_C,frobenius_def,map_pow,Derivation.leibniz_pow,nsmul_eq_mul,
    CharP.cast_eq_zero Φ 2130706433,zero_mul,map_zero]

omit [CharP E 2130706433] [Infinite E] [CharP Φ 2130706433] in
private theorem someVariable (hn : φ (pderiv 3 H) ≠ 0)
    (hd : Follows φ H d₀ δ) (hd₀ : ∃ x, d₀ x ≠ 0) :
    ∃ x : E, coeffDer δ (Polynomial.C (algebraMap E Φ x)) ≠ 0 := by
  obtain ⟨x,hx⟩ := hd₀
  refine ⟨x,?_⟩
  rw [coeffDer_C,Polynomial.C_ne_zero,←φ.commutes,
      show algebraMap E (MvPolynomial (Fin 4) E) x = MvPolynomial.C x by rfl,
      hd,Deck.shift,Implicit.delta,dr_C,map_mul]
  rw [show MvPolynomial.C (d₀ x) = algebraMap E (MvPolynomial (Fin 4) E) (d₀ x) by rfl,φ.commutes]
  exact mul_ne_zero hn (show algebraMap E Φ (d₀ x) ≠ 0 from
    (map_ne_zero_iff _ (algebraMap E Φ).injective).mpr hx)

theorem Escape.chooseGuarded {L : Submodule E Φ} (esc : Escape S A B i i) (hij : i ≤ j)
    (hA : A ≤ tailView φ a w (w+1)) (hB : B ≤ L)
    (hn : φ (pderiv 3 H) ≠ 0) (hd : Follows φ H d₀ δ) (hd₀ : ∃ x, d₀ x ≠ 0)
    (hguard : ∀ Q : Polynomial Φ, Q ≠ 0 → Q ∈ palette Q.natDegree L → Guarded E δ Q k) :
    ∃ h ∈ S, h ≠ 0 ∧ h ∈ roof φ j a w (w+1) ∧ Guarded E δ h k := by
  classical
  obtain ⟨U,V,hU,hAf,hUS,hUA,hVU,hlo,hBA,hdim⟩ := esc
  by_contra h
  refine hdim.not_ge (LabelBand.bound U V A B (coeffDer δ) i i k _ hVU hlo
    (fun P hP => (mem_palette.mp (hUA hP)).1) (fun P hP => (mem_palette.mp (hUA hP)).2)
    hBA (by omega) (manyConstants δ) (someVariable hn hd hd₀) ?_)
  intro P hP hp
  have hg : ¬Guarded E δ P k := fun g =>
    h ⟨P,hUS hP,hp,palette_mono hij hA (hUA hP),g⟩
  unfold Guarded at hg
  push Not at hg
  obtain ⟨f,hf,hδ,hk,t,ht⟩ := hg
  obtain ⟨hir,hm,_⟩ := Pool.good hp hf
  refine ⟨f,hir,hm,hδ,dvd_trans (pow_dvd_pow f hk) (dvd_of_mul_right_eq _ (Pool.join hf)),?_⟩
  intro Q hQ hQB hdiv
  obtain ⟨hfQ,hkQ⟩ := higherCopies hir hm hQ hdiv
  exact ht (hguard Q hQ (mem_palette.mpr ⟨le_rfl,fun t => hB (hQB t)⟩) f hfQ hδ hkQ t)

theorem Escape.guarded (esc : Escape S A B i i) (hij : i ≤ j)
    (hA : A ≤ tailView φ a w (w+1)) (hB : B ≤ tailView φ a w (n+1))
    (hp : principal φ H) (hf : Fractions φ.toRingHom) (hn : φ (pderiv 3 H)≠0)
    (hd : Follows φ H d₀ δ) (hd₀ : ∃ x, d₀ x ≠ 0)
    (hv : H.totalDegree<2130706433) (ht : H.totalDegree*a<2130706433)
    (hm : Plane.Multiplicity φ δ v) (hu : width H*n < 6*v*(k+1)) :
    ∃ h ∈ S, h ≠ 0 ∧ h ∈ roof φ j a w (w+1) ∧ Gauge.Guarded E δ h k :=
  esc.chooseGuarded hij hA hB hn hd hd₀ fun _ hQ hroof =>
    Plane.guarded hp hf hn hd hv ht hm hu hQ hroof

end Pine71.Banner
end

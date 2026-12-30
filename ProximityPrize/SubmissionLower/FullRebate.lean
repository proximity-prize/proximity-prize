import ProximityPrize.SubmissionLower.CramerUnique
import ProximityPrize.SubmissionLower.CramerMinor
import ProximityPrize.SubmissionLower.CramerRowsOde
import ProximityPrize.SubmissionLower.CramerForm
import ProximityPrize.SubmissionLower.RevisedInvoice
set_option Elab.async false
set_option linter.all false

section
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Koala29.Cramer
open Finset Polynomial
open scoped Classical
variable {F α κ ι : Type*} [Field F] {U : Finset α} {I : Finset ι} {e : ℕ}

/-- Evaluate an augmented row at the solution with last coordinate one. -/
def solutionTest (p : α → Poly F) (z : α) : Rows F →ₗ[F] F where
  toFun r := r (p z, 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem solutionTest_ne (p : α → Poly F) (z : α) : solutionTest p z ≠ 0 := by
  intro h
  have ha := DFunLike.congr_fun h (LinearMap.snd F (Poly F) F)
  exact one_ne_zero (show (1:F) = 0 from ha)

theorem polynomial_rule
    (original : α → κ → Rows F) (p : α → Poly F) (pt : α → F) (pin msg : ι → F)
    (hpt : Set.InjOn pt ↑U) (hpin : Set.InjOn pin ↑I)
    (hdist : Set.InjOn (fun z => (p z).val) ↑U)
    (hpol : ∀ ℓ : Rows F →ₗ[F] F, ∀ w, ∃ P : Polynomial F, P.natDegree ≤ e ∧
      ∀ z ∈ U, ℓ (original z w) = P.eval (pt z))
    (horig : ∀ z ∈ U, ∀ w, original z w (p z,1) = 0) :
    Rule (fun z i => (p z).val.eval (pin i) = msg i) I e (Module.finrank F (Rows F))
      (rowRank F original (hitRow pin msg)) U := by
  apply row_rule original (hitRow pin msg) (solutionTest p) (fun z _ => solutionTest_ne p z) horig
  · intro z _ i _
    change ((p z).val.eval (pin i) = msg i) ↔ hitRow pin msg i (p z,1) = 0
    rw [hitRow_apply,one_mul,sub_eq_zero]
  · have hdeg (z : α) (_ : z ∈ U) : (p z).val.natDegree ≤ 132300 :=
      natDegree_le_iff_degree_le.mpr (mem_degreeLE.mp (p z).property)
    exact unique_hits (fun z => (p z).val) pin msg hdeg hdist hpin (fun _ _ _ _ h => h)
  · intro S hs hn z hz B hb hdrop
    have hi : Set.InjOn pin ↑S := fun _ ha _ hb => hpin (hs ha) (hs hb)
    have h := rowRank_minor F original (hitRow pin msg) pt U e hpt hpol S
      (hitRow_independent pin msg S hi hn) z hz B hb hdrop
    rw [rows_dim] at h
    exact h

end Koala29.Cramer
end
end

section
set_option autoImplicit false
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
end

section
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
end

section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling.Tuned
open MvPolynomial (degreeOf)
open scoped Classical
variable {N : Net Ω (Fin 5)} {C h : ℕ} {g : Decoders} {w : K}
variable {Γ Δ : Finset K} {cut : K → Ideal R} {i j : Bin} {F : R} {Q : Motion}

private theorem linear_shape (hy : Q.Y = halfTop) (hg : Q.gain ≤ 1039/1000)
    (h₂ : degreeOf 2 F ≠ 0) (hs : firstProjection.lens.magnitude F / Q.Y < Q.gain) :
    wt (jetF slots) F ≤ 1 ∧ wt (idxF slots) F = 2 ∧ wt (seedF slots 1) F ≤ 1 := by
  have h := (div_lt_iff₀ Q.degree).mp (hs.trans_le hg)
  rw [hy] at h
  change 3/4 * intrinsic F +
    (wt (seedF slots 1) F:ℚ)*88024/(4*((276799:ℕ)+1:ℚ)) < 1039/1000 * halfTop at h
  norm_num [halfTop] at h
  have ht := (mul_le_mul_of_nonneg_left
    (show (1:ℚ) ≤ degreeOf 2 F by exact_mod_cast Nat.pos_of_ne_zero h₂)
    (show (0:ℚ) ≤ topRate by norm_num [topRate])).trans (high_factor F)
  unfold topRate at ht
  have hb : (0:ℚ) ≤ wt (seedF slots 1) F := Nat.cast_nonneg _
  have hx := Lens.linear_jet h₂ (show intrinsic F < 109/100 * topRate by
    unfold topRate
    linarith only [hb,h])
  refine ⟨hx, le_antisymm ?_ ?_, ?_⟩
  · apply Finset.sup_le
    intro d hd
    have hu := (Finset.le_sup (f:=jetF slots) hd).trans hx
    change d 0 + d 1 + d 2 ≤ 1 at hu
    change d 1 + 2*d 2 ≤ 2
    omega
  · have ha := Nat.pos_of_ne_zero h₂
    obtain ⟨d,hd,he⟩ := Finset.exists_mem_eq_sup F.support
      (show F.support.Nonempty from by
        by_contra hz
        rw [Finset.not_nonempty_iff_eq_empty] at hz
        simp [MvPolynomial.degreeOf_eq_sup,hz] at h₂) (fun d => d 2)
    rw [MvPolynomial.degreeOf_eq_sup,he] at ha
    refine le_trans ?_ (Finset.le_sup (f:=idxF slots) hd)
    change 2 ≤ d 1 + 2*d 2
    omega
  · by_contra! hc
    have hf : (2:ℚ) ≤ wt (seedF slots 1) F := by exact_mod_cast Nat.succ_le_of_lt hc
    linarith only [ht,hf,h]

private theorem linear_size (p : Agreement g w Γ h) (hu : h ≤ 1229)
    (hm : ¬ Fixed F) (hf : SmallFactor F)
    (hx : wt (jetF slots) F ≤ 1) (hy : wt (idxF slots) F = 2)
    (hb : wt (seedF slots 1) F ≤ 1) (hsub : Δ ⊆ Γ)
    (hz : ∀ z ∈ Δ, MvPolynomial.aeval (point g w z) F = 0) :
    Δ.card ≤ 1002000000000000 := by
  obtain ⟨r,U,V,F₀,a,hc,hw,hd⟩ := p
  have ha := ((box_mem slots).mp hf).2.2 0
  change wt (seedF slots 0) F ≤ 3611999 at ha
  have he : 0 < wt (seedF slots 0) F + 2130706433 * wt (seedF slots 1) F := by
    rw [seed_wt,seed_wt]
    change 0 < degreeOf 3 F + 2130706433*degreeOf 4 F
    unfold Iris71.Geo.Fixed at hm
    omega
  have hg : ∀ z ∈ Δ, (g z).natDegree ≤ 132300 := by
    intro z h
    have := hc.degree z (hsub h)
    omega
  have hs := Iris71.Geo.linear_card Δ r g w F (wt (seedF slots 0) F)
    (wt (seedF slots 1) F) le_rfl le_rfl (by omega) he hx hy hz
    (hc.inj.mono (show (Δ : Set K) ⊆ Γ from fun _ h => hsub h))
    hg (fun z h => by have := hw z (hsub h); omega)
  omega

/-- Sponsors sharing a linear equation are charged once for the union of their labels. -/
theorem Regular.linear_rebate (q : Regular N C i j g w Γ Δ cut)
    (p : Agreement g w Γ h) (hu : h ≤ 1229)
    (hy : Q.Y = halfTop) (hg : Q.gain ≤ 1039/1000)
    (he : 15 ≤ Q.E) (hv : Q.V = Dual.V)
    (E : ℚ) (pick : Ideal R → Dual.Family) (weights : Ideal R → ℚ)
    (U : Finset (Ideal R)) (hU : U ⊆ sponsors N C i Δ cut)
    (cost : ∀ P ∈ U, 303/10000 * weights P ≤ (registerRow N C i E Δ cut pick P).N) :
    ∀ F : R, Prime F → ¬Fixed F → SmallFactor F → degreeOf 2 F ≠ 0 →
      Q.Y ≤ firstProjection.lens.magnitude F →
      firstProjection.lens.magnitude F / Q.Y < Q.gain →
      firstProjection.lens.magnitude F / Q.Y < firstProjection.lens.cutoff Q →
      ∀ I ⊆ U, (∀ P ∈ I, F ∈ id P ∧ weights P ≠ 0) →
      (∑ P ∈ I, weights P) ≤ 2 * Q.E * Q.V * Q.Y ^ 2 := by
  intro F _ hm hf h₂ _ hq _ I hI hi
  obtain ⟨hx,ho,ht⟩ := linear_shape hy hg h₂ hq
  let map₀ := home N C i cut
  let B := I.biUnion (fiber Δ map₀)
  have hb : B ⊆ Γ := by
    intro x hx
    obtain ⟨_,_,he⟩ := mem_biUnion.mp hx
    exact q.sub (fiber_mem.mp he).1
  have hz : ∀ x ∈ B, MvPolynomial.aeval (point g w x) F = 0 := by
    intro x hx
    obtain ⟨P,hP,he⟩ := mem_biUnion.mp hx
    exact q.sponsors_on (P:=P) x he F (hi P hP).1
  have hsize := linear_size p hu hm hf hx ho ht hb hz
  have size : (∑ P ∈ I, (registerRow N C i E Δ cut pick P).N) ≤ (B.card:ℚ)/Settlement.scale := by
    unfold B map₀
    rw [card_biUnion (fiber_disjoint _ _ _),Nat.cast_sum,Finset.sum_div]
    exact sum_le_sum fun _ _ => netSamples_le _ _
  have lower : (303/10000:ℚ)*(∑ P ∈ I, weights P) ≤ (B.card:ℚ)/Settlement.scale := by
    rw [Finset.mul_sum]
    exact le_trans (sum_le_sum fun P hp => cost P (hI hp)) size
  have upper : (B.card:ℚ) ≤ 1002000000000000 := by exact_mod_cast hsize
  rw [hv,hy]
  unfold Dual.V halfTop
  unfold Settlement.scale at lower
  linarith only [he,lower,upper]

end Iris71.Certificate.Corridor.Section
end

set_option maxHeartbeats 4500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry
open MvPolynomial (degreeOf)
open scoped Classical
variable {P : Ideal R} {F : R} {d : ℕ}

/-- The admissible plane widths leave a gap above the full threshold. -/
theorem PlaneLaw.full_margin (q : PlaneLaw P F d) (ha : topRate ≤ intrinsic F) :
    (1039:ℚ)/1000 * topRate ≤ intrinsic F := by
  rw [q.intrinsic_eq,topRate,Dual.V] at ha ⊢
  have hx : (planeY F:ℚ) ≤ planeX F := by exact_mod_cast q.xy
  by_cases hy : 2 ≤ planeY F
  · have hu : (2:ℚ) ≤ planeY F := by exact_mod_cast hy
    linarith only [hu,hx]
  rcases (show planeY F = 0 ∨ planeY F = 1 by omega) with he | he
  · rw [he,Nat.cast_zero] at ha ⊢
    by_cases hn : planeX F ≤ 10
    · have hv : (planeX F:ℚ) ≤ 10 := by exact_mod_cast hn
      linarith only [ha,hv]
    have hv : (11:ℚ) ≤ planeX F := by exact_mod_cast (show 11 ≤ planeX F by omega)
    linarith only [hv]
  rw [he,Nat.cast_one] at ha ⊢
  by_cases hn : planeX F ≤ 5
  · have hv : (planeX F:ℚ) ≤ 5 := by exact_mod_cast hn
    linarith only [ha,hv]
  have hv : (6:ℚ) ≤ planeX F := by exact_mod_cast (show 6 ≤ planeX F by omega)
  linarith only [hv]

theorem full_magnitude (h : Classified .full P) (hf : F ≠ 0)
    (hmem : F ∈ P) (h₂ : degreeOf 2 F = 0) :
    (1039:ℚ)/1000 * halfTop ≤ firstProjection.lens.magnitude F := by
  rcases h with he|⟨f,d,q,hq⟩
  · contradiction
  have h₀ := q.full_margin hq
  have hl := h₀.trans (intrinsic_dvd ((q.test F h₂).mp hmem) hf)
  have hh := firstProjection.lens.rel F
  change 3/4 * intrinsic F ≤ _ at hh
  have hc : halfTop = 3/4 * topRate := by norm_num [halfTop,topRate]
  rw [hc]
  linarith only [hl,hh]
end Iris71.Geo
end


noncomputable section

namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling.Tuned
open MvPolynomial (degreeOf)
open scoped Classical
variable {N : Net Ω (Fin 5)} {C h : ℕ} {g : Decoders} {w : K}
variable {Γ Δ : Finset K} {cut : K → Ideal R} {i j : Bin} {P : Ideal R} {Q : Motion}
theorem Regular.full_rebate (q : Regular N C i j g w Γ Δ cut)
    (p : Agreement g w Γ h) (hu : h ≤ 1229)
    (hy : Q.Y = halfTop) (hg : Q.gain ≤ 1039/1000)
    (he : 15 ≤ Q.E) (hv : Q.V = Dual.V)
    (E : ℚ) (pick : Ideal R → Dual.Family) (weights : Ideal R → ℚ)
    (hp : P ∈ sponsors N C i Δ cut)
    (cost : 303/10000 * weights P ≤ (registerRow N C i E Δ cut pick P).N)
    (cls : Iris71.Geo.Classified .full P) :
    firstProjection.lens.Rebates Q {P} id weights := by
  intro F prime hm hb hlo hq hc I hI hi
  by_cases h₂ : degreeOf 2 F = 0
  · rcases I.eq_empty_or_nonempty with h | ⟨A,ha⟩
    · rw [h,sum_empty]
      have h₁ := zero_lt_one.trans Q.heavy
      have h₂ := Q.volume
      positivity
    have ha' : A = P := mem_singleton.mp (hI ha)
    subst A
    have lower := full_magnitude cls prime.ne_zero (hi P ha).1 h₂
    exact (((div_lt_iff₀ Q.degree).mp (hq.trans_le hg)).not_ge (by rw [hy];exact lower)).elim
  exact q.linear_rebate p hu hy hg he hv E pick weights {P}
    (singleton_subset_iff.mpr hp) (by intro P' hp'; rw [Finset.mem_singleton] at hp'; subst P'; exact cost)
    F prime hm hb h₂ hlo hq hc I hI hi
end Iris71.Certificate.Corridor.Section
end
end

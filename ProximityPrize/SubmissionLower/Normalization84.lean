import ProximityPrize.SubmissionLower.Link09Pole

section MergedRaw85

/-! The zeroth-jet shift leaves both positive jet exponents unchanged.
For weights above a fixed threshold, we can pay for Taylor tests on the
physical polynomial directly. These tests need no denominator padding. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
namespace Koala6985.Raw
open K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_3 K1_13_4_2_3_1
open K1_13_4_2_3_2 (seedMap support_bounds cleared cleared_apply map_cleared grade_sub)
open scoped Polynomial BigOperators
noncomputable section

def thresh (_ : Shape) (_ t : ℕ) := t
abbrev Free (a : Shape) (q t : ℕ) :=
  Σ s : Slot a q, Fin (weight (exponent a q s) - thresh a q t)

def rawTest (a : Shape) (α : Geom) (q t C : ℕ)
    (x : Free a q t) (u : Fin (C+1)) : PhysicalRow →ₗ[Geom] Geom :=
  ((Polynomial.lcoeff Geom x.2.val).comp (Polynomial.taylor α)).comp
    ((MvPolynomial.lcoeff (Polynomial Geom) ((exponent a q x.1).optionElim u.val)).restrictScalars Geom)

private theorem slot_grade (a : Shape) (q : ℕ) (s : Slot a q) :
    grade (exponent a q s) = q := by
  have h₂ := s.1.isLt
  have h₁ := s.2.isLt
  simp only [Nat.lt_succ_iff, le_min_iff] at h₂ h₁
  simp [grade, exponent]
  omega
private theorem slot_of_exp (a : Shape) (q : ℕ) (e : Exp) (h : grade e = q)
    (hw : weight e ≤ a.j) (ht : e 2 ≤ a.t) : ∃ s : Slot a q, exponent a q s = e := by
  unfold grade at h
  unfold weight at hw
  let e₂ : Fin (min q (min a.t (a.j / 2)) + 1) := ⟨e 2, by
    apply Nat.lt_succ_of_le
    simp only [le_min_iff]
    omega⟩
  let e₁ : Fin (min (q - e₂.val) (a.j - 2 * e₂.val) + 1) := ⟨e 1, by
    apply Nat.lt_succ_of_le
    simp only [le_min_iff, e₂]
    omega⟩
  refine ⟨⟨e₂, e₁⟩, ?_⟩
  ext i
  fin_cases i <;> simp [exponent, e₂, e₁]
  omega

theorem transport {a : Shape} {α : Geom} {t C : ℕ} {F : PhysicalRow} {N D : Polynomial Geom}
    (hD : D ≠ 0) (hF : Caps a F) (hs : seedDegree F ≤ C)
    (hf : ∀ q : Fin (a.b+1), ∀ x : Free a q.val t, ∀ u : Fin (C+1), rawTest a α q.val t C x u F = 0)
    (q : Fin (a.b+1)) (s : Slot a q.val) (i : ℕ)
    (hi : i < weight (exponent a q.val s) - thresh a q.val t) (hi' : i < a.b+a.j) :
    localCoeff a α q.val (⟨i,hi'⟩,s) (centered (seedMap N / seedMap D) F) = 0 := by
  classical
  have hd : seedMap D ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericSeed)).2 hD
  unfold thresh at hi
  apply (mul_eq_zero.mp (show seedMap D ^ (a.b - q.val) *
      localCoeff a α q.val (⟨i,hi'⟩,s) (centered (seedMap N / seedMap D) F) = 0 from ?_)).resolve_left
    (pow_ne_zero _ hd)
  rw [← map_cleared hd hF q (⟨i,hi'⟩,s)]
  suffices h : cleared a α N D q F (⟨i,hi'⟩,s) = 0 by rw [h, map_zero]
  rw [cleared_apply]
  refine Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun k hk => ?_
  split
  next he =>
    obtain ⟨hb,hj,ht,_⟩ := support_bounds hF hm
    have hk' := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hq := grade_sub hb hk' he
    let r : Fin (a.b+1) := ⟨K1_13_4_2_3_2.grade m, by omega⟩
    have hqr : q.val ≤ r.val := by dsimp [r]; omega
    let u : Fin (C+1) := ⟨m none, Nat.lt_succ_of_le ((MvPolynomial.le_degreeOf_of_mem_support none hm).trans hs)⟩
    obtain ⟨s',hs'⟩ := slot_of_exp a r.val m.some rfl hj ht
    have hw : weight (exponent a q.val s) = weight (exponent a r.val s') := by
      change Finsupp.single 0 k + Finsupp.single 1 (m (some 1)) + Finsupp.single 2 (m (some 2)) =
        exponent a q.val s at he
      rw [← he,hs']
      simp [weight, Finsupp.add_apply]
    have hi'' : i < weight (exponent a r.val s') - thresh a r.val t := by
      rw [thresh, ← hw]
      exact hi
    have hf' := hf r ⟨s',⟨i,hi''⟩⟩ u
    change ((F.coeff ((exponent a r.val s').optionElim (m none))).taylor α).coeff i = 0 at hf'
    rw [hs'] at hf'
    have hopt : m.some.optionElim (m none) = m := by simp
    rw [hopt] at hf'
    simp [hf']
  · rfl
end
end Koala6985.Raw

end MergedRaw85

section MergedNormalization84
/-! Strengthen Fast050's pole normalization by retaining the exact
zero and unit conditions of the moving residue at seed zero. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
section
namespace Koala6984.Normalize
open K1_13_4_2_3
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
noncomputable section
open K1 (K)
open K1_13 K1_13_4 K1_13_4_2
open scoped Polynomial BigOperators
private abbrev Jets (R : Type*) [CommRing R] := MvPolynomial (Fin 3) R
private def affineJet {R : Type*} [CommRing R] (u v : Fin 3 → R) (i : Fin 3) : Jets R :=
  ![MvPolynomial.C (v 0) + MvPolynomial.C (u 0) * MvPolynomial.X 0,
    MvPolynomial.C (v 1) + MvPolynomial.C (u 1) * MvPolynomial.X 0 +
      MvPolynomial.C (u 0) * MvPolynomial.X 1,
    MvPolynomial.C (v 2) + MvPolynomial.C (u 2) * MvPolynomial.X 0 +
      MvPolynomial.C (u 1) * MvPolynomial.X 1 + MvPolynomial.C (u 0) * MvPolynomial.X 2] i
private def affine {R : Type*} [CommRing R] (u v : Fin 3 → R) : Jets R →+* Jets R :=
  MvPolynomial.eval₂Hom MvPolynomial.C (affineJet u v)
private theorem recover_jet {R : Type*} [CommRing R] {u r : R} (hr : r * u = 1)
    (x p : Jets R) :
    p + MvPolynomial.C u * (MvPolynomial.C r * (x - p)) = x := by
  rw [← mul_assoc (MvPolynomial.C u) (MvPolynomial.C r), ← map_mul, mul_comm u r,
    hr, map_one, one_mul]
  ring
private theorem affine_injective {R : Type*} [CommRing R] (u v : Fin 3 → R)
    (hu : IsUnit (u 0)) : Function.Injective (affine u v) := by
  obtain ⟨r, hr⟩ := isUnit_iff_exists_inv'.mp hu
  let k₀ : Jets R := MvPolynomial.C (v 0)
  let x₀ := MvPolynomial.C r * (MvPolynomial.X (0 : Fin 3) - k₀)
  let k₁ := MvPolynomial.C (v 1) + MvPolynomial.C (u 1) * x₀
  let x₁ := MvPolynomial.C r * (MvPolynomial.X (1 : Fin 3) - k₁)
  let k₂ := MvPolynomial.C (v 2) + MvPolynomial.C (u 2) * x₀ + MvPolynomial.C (u 1) * x₁
  let x₂ := MvPolynomial.C r * (MvPolynomial.X (2 : Fin 3) - k₂)
  let ψ : Jets R →+* Jets R := MvPolynomial.eval₂Hom MvPolynomial.C ![x₀, x₁, x₂]
  have h : ψ.comp (affine u v) = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [ψ, affine]
    · intro i
      fin_cases i
      · simpa [ψ, affine, affineJet] using recover_jet hr (MvPolynomial.X 0) k₀
      · simpa [ψ, affine, affineJet] using recover_jet hr (MvPolynomial.X 1) k₁
      · simpa [ψ, affine, affineJet] using recover_jet hr (MvPolynomial.X 2) k₂
  have hleft : Function.LeftInverse ψ (affine u v) := fun p => DFunLike.congr_fun h p
  exact hleft.injective
private theorem map_affine {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (u v : Fin 3 → R) :
    (MvPolynomial.map f).comp (affine u v) =
      (affine (f ∘ u) (f ∘ v)).comp (MvPolynomial.map f) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [affine]
  · intro i
    fin_cases i <;> simp [affine, affineJet]
private theorem affine_dvd_iff {R : Type*} [CommRing R] (t : R) (n : ℕ)
    (u v : Fin 3 → R) (hu : IsCoprime t (u 0)) (G : Jets R) :
    MvPolynomial.C t ^ n ∣ affine u v G ↔ MvPolynomial.C t ^ n ∣ G := by
  let I : Ideal R := Ideal.span {t ^ n}
  let f := Ideal.Quotient.mk I
  have hf (x : R) : f x = 0 ↔ t ^ n ∣ x :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have hu' : IsUnit (f (u 0)) := by
    obtain ⟨c, d, h⟩ := hu.pow_left (m := n)
    refine isUnit_iff_exists_inv'.mpr ⟨f d, ?_⟩
    have hm := congrArg f h
    simpa only [map_add, map_mul, map_one, (hf (t ^ n)).mpr dvd_rfl, mul_zero, zero_add] using hm
  have hmap := DFunLike.congr_fun (map_affine f u v) G
  simp only [RingHom.comp_apply] at hmap
  simp only [← map_pow, MvPolynomial.C_dvd_iff_map_hom_eq_zero f _ hf, hmap]
  exact (injective_iff_map_eq_zero' _).mp (affine_injective (f ∘ u) (f ∘ v) hu') _
private theorem hasse_two_mul_linear {R : Type*} [CommRing R] (x : R) (u : (Polynomial R)) :
    Polynomial.hasseDeriv 2 ((Polynomial.X - Polynomial.C x) * u) =
      Polynomial.hasseDeriv 1 u + (Polynomial.X - Polynomial.C x) * Polynomial.hasseDeriv 2 u := by
  rw [Polynomial.hasseDeriv_mul]
  simp [show 2 = 1 + 1 from rfl, Finset.Nat.antidiagonal_succ,
    Polynomial.hasseDeriv_X, Polynomial.hasseDeriv_C, Polynomial.hasseDeriv_one,
    add_comm]
private def jetCoeffs (u : (Polynomial GenericSeed)) (i : Fin 3) : (Polynomial GenericSeed) :=
  Polynomial.hasseDeriv i.val u
private theorem restore_eq_canonical {Γ s} (P : PoleData Γ s) (L : ResidueChart P)
    (α : Geom) (z₀ : GenericSeed) (u v : (Polynomial GenericSeed))
    (hH : liftX P.H = localPole α * u)
    (hres : genericResidue L.numerator L.denominator = Polynomial.C z₀ + localPole α * v)
    (F : PhysicalRow) :
    restore P L F =
      affine (jetCoeffs u) (jetCoeffs v) (canonical (localPole α) (centered z₀ F)) := by
  let f : PhysicalRow →+* RawRow :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Polynomial.mapRingHom (algebraMap Geom GenericSeed)))
      (fun i : SeedVar => i.elim
        (MvPolynomial.C (Polynomial.C (algebraMap (Polynomial Geom) GenericSeed Polynomial.X)))
        (restoredJet P L))
  let g := (affine (jetCoeffs u) (jetCoeffs v)).comp
    ((canonical (localPole α)).comp (centered z₀))
  have h : f = g := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [f, g, affine, canonical, centered]
    · intro i
      cases i with
      | none => simp [f, g, affine, canonical, centered]
      | some i =>
        fin_cases i <;>
          simp [f, g, affine, affineJet, canonical, canonicalJet, centered, jetCoeffs, restoredJet,
            Fin.sum_univ_three, hH, hres, localPole, Polynomial.hasseDeriv_zero,
            Polynomial.hasseDeriv_C, hasse_two_mul_linear] <;> ring
  exact DFunLike.congr_fun h F
private theorem eval_lift (p : (Polynomial Geom)) (α : Geom) :
    (liftX p).eval (algebraMap Geom GenericSeed α) = algebraMap Geom GenericSeed (p.eval α) := by
  exact Polynomial.eval_map_apply (algebraMap Geom GenericSeed) α
private theorem eval_ne_of_coprime {p H : (Polynomial Geom)} {α : Geom} (hc : IsCoprime p H)
    (hroot : H.IsRoot α) : p.eval α ≠ 0 := by
  obtain ⟨u, v, hu⟩ := hc
  intro hp
  have h := congrArg (Polynomial.evalRingHom α) hu
  simp [hp, show H.eval α = 0 from hroot] at h
private theorem fractional_center {Γ s} (P : PoleData Γ s) (L : ResidueChart P) (α : Geom)
    (hroot : P.H.IsRoot α) :
    ∃ N D : (Polynomial Geom), D ≠ 0 ∧ N.natDegree ≤ 1 ∧ D.natDegree ≤ 1 ∧
      Polynomial.X ∣ N ∧ N ≠ 0 ∧ D.eval 0 ≠ 0 ∧
      (genericResidue L.numerator L.denominator).eval (algebraMap Geom GenericSeed α) =
        algebraMap (Polynomial Geom) GenericSeed N / algebraMap (Polynomial Geom) GenericSeed D := by
  let N : (Polynomial Geom) := -Polynomial.X * Polynomial.C (P.q.eval α)
  let D : (Polynomial Geom) := Polynomial.C (P.c.eval α) *
    (Polynomial.C (P.a₀.eval α) + Polynomial.X * Polynomial.C (P.a₁.eval α))
  have hD : D ≠ 0 := by
    intro h
    have he := congrArg (Polynomial.evalRingHom 0) h
    simp [D, eval_ne_of_coprime P.c_unit hroot, eval_ne_of_coprime P.a₀_unit hroot] at he
  have hNdeg : N.natDegree ≤ 1 := by
    simpa [N, neg_mul] using Polynomial.natDegree_mul_C_le (Polynomial.X : (Polynomial Geom)) (P.q.eval α)
  have hDdeg : D.natDegree ≤ 1 := by
    refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_))
    · simp
    · exact (Polynomial.natDegree_mul_C_le _ _).trans (by simp)
  have hx : Polynomial.X ∣ N := by
    exact Polynomial.X_dvd_iff.mpr (by simp [N])
  have hn : N ≠ 0 := by
    simp [N, eval_ne_of_coprime P.q_unit hroot]
  have hd : D.eval 0 ≠ 0 := by
    simp [D, eval_ne_of_coprime P.c_unit hroot, eval_ne_of_coprime P.a₀_unit hroot]
  refine ⟨N, D, hD, hNdeg, hDdeg, hx, hn, hd, (eq_div_iff ?_).mpr ?_⟩
  · exact (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericSeed)).mpr hD
  have h := Polynomial.eval_dvd (x := algebraMap Geom GenericSeed α) L.generic_congruence
  have hz : P.H.eval α = 0 := hroot
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, eval_lift,
    hz, map_zero, zero_dvd_iff] at h
  have hC (a : Geom) : algebraMap (Polynomial Geom) GenericSeed (Polynomial.C a) =
      algebraMap Geom GenericSeed a := by
    rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
  simp only [N, D, map_mul, map_add, map_neg, hC]
  linear_combination h
theorem normalization {Γ s} (P : PoleData Γ s) (L : ResidueChart P) (α : Geom)
    (hroot : P.H.IsRoot α) (hsimple : P.H.derivative.eval α ≠ 0) :
    ∃ N D : (Polynomial Geom), D ≠ 0 ∧ N.natDegree ≤ 1 ∧ D.natDegree ≤ 1 ∧
      Polynomial.X ∣ N ∧ N ≠ 0 ∧ D.eval 0 ≠ 0 ∧
      ∀ (a : Shape) (F : PhysicalRow),
        F ∈ poleCondition P L a (localPole α) ↔
          (MvPolynomial.C (localPole α) : RawRow) ^ (a.b + a.j) ∣
            canonical (localPole α)
              (centered (algebraMap (Polynomial Geom) GenericSeed N / algebraMap (Polynomial Geom) GenericSeed D) F) := by
  obtain ⟨N, D, hD, hNdeg, hDdeg, hx, hn, hd, hcent⟩ := fractional_center P L α hroot
  refine ⟨N, D, hD, hNdeg, hDdeg, hx, hn, hd, fun a F => ?_⟩
  let u₀ := P.H /ₘ (Polynomial.X - Polynomial.C α)
  have hu₀ : (Polynomial.X - Polynomial.C α) * u₀ = P.H :=
    Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hroot
  have hH : liftX P.H = localPole α * liftX u₀ := by
    have h := congrArg (Polynomial.mapRingHom (algebraMap Geom GenericSeed)) hu₀.symm
    simpa [liftX, localPole] using h
  have hcop : IsCoprime (localPole α) (liftX u₀) := by
    have h := Polynomial.isCoprime_of_is_root_of_eval_derivative_ne_zero P.H α hsimple
    simpa [localPole, liftX, u₀] using h.map (Polynomial.mapRingHom (algebraMap Geom GenericSeed))
  let z₀ := algebraMap (Polynomial Geom) GenericSeed N / algebraMap (Polynomial Geom) GenericSeed D
  have hres : localPole α ∣ genericResidue L.numerator L.denominator - Polynomial.C z₀ :=
    Polynomial.dvd_iff_isRoot.mpr (by simp [Polynomial.IsRoot, hcent, z₀])
  obtain ⟨v, hv⟩ := hres
  have hres' : genericResidue L.numerator L.denominator = Polynomial.C z₀ + localPole α * v := by
    linear_combination hv
  rw [mem_poleCondition, restore_eq_canonical P L α z₀ (liftX u₀) v hH hres' F]
  exact affine_dvd_iff (localPole α) (a.b + a.j) (jetCoeffs (liftX u₀)) (jetCoeffs v)
    (by simpa [jetCoeffs, Polynomial.hasseDeriv_zero] using hcop) _
end
end Koala6984.Normalize
end

end MergedNormalization84

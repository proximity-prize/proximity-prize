import ProximityPrize.SubmissionLower.Jet4_Step1Cut
import ProximityPrize.SubmissionLower.Fast068
import ProximityPrize.SubmissionLower.Fast074

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 25000

/-!
# Step 2/3 Complete-Intersection Multiplicity (`local_length_4`), Filtered 5D Bézout, & Alg-Closed Taylor Chart (`Jet4_Step2Descent`)

Module Group 4, File 2 (`Koala6978.Jet4.Descent`).

Provides:
1. `local_length_3_5D` & `local_length_4_5D`: `∏ i, a i ≤ cycleLength (Ideal.span (Set.range F)) P`
   for any height-3 or height-4 minimal prime `P` of `Ideal.span (Set.range F)` in `GeoJets5Alg`,
   generalizing `Fast063`/`Fast068`/`Fast074` (`n = 2, 3`) to `n = 4` via `ext_after_regular`
   and inductive regular sequences in `MvPolynomial (Fin d) E`.
2. `unmixed_pair_atPrime` & `unmixed_triple_atPrime`: regular sequences of length 2 and 3 in
   a 4D regular local ring `Localization.AtPrime C` have no embedded primes of height `≥ 3` / `≥ 4`.
3. `filterMinimalPrimes` + `hilbert_nzd_cut` + `bezout_4cut_filtered`: multi-step 5D Bézout
   through filtered minimal primes `(F) → I₁ → J₁ → I₂ → J₂ → I₃` preserving localizations
   at every height-4 curve `C` avoiding `V_bad` and `S_bad`.
4. `curve_taylor_chart_bound_5D_alg` & `zeroDim_card_le_alg5`: lifting `Jet4_TaylorChart5`
   and 0D point counting cleanly to `GeoJets5Alg`.
-/

namespace Koala6978.Jet4.Descent

/-! ## Section 1: `n = 4` Growth Bound, Jet Surjection, & Regular Sequences in `MvPolynomial` -/

section LocalLength4

noncomputable section

open Ideal IsLocalRing MvPolynomial RingTheory.Sequence
open CategoryTheory Abelian
open K1_13_6 K1_13_7_4_2
open Koala6978.Jet4 Koala6978.Jet4.AlgGeo
open scoped BigOperators Pointwise Pointwise

private theorem ascFactorial_le_4 {t : ℕ} (ht : 0 < t) :
    t.ascFactorial 4 ≤ t ^ 4 + 23 * t ^ 3 := by
  have h1 : t ≤ t ^ 3 := by
    have : t * 1 ≤ t * t ^ 2 := Nat.mul_le_mul_left t (Nat.one_le_pow 2 t ht)
    simpa [pow_succ'] using this
  have h2 : t ^ 2 ≤ t ^ 3 := by
    have : t ^ 2 * 1 ≤ t ^ 2 * t := Nat.mul_le_mul_left (t ^ 2) ht
    simpa [pow_succ] using this
  have hexp : t.ascFactorial 4 = t ^ 4 + 6 * t ^ 3 + 11 * t ^ 2 + 6 * t := by
    simp only [Nat.ascFactorial_succ, Nat.ascFactorial_zero]
    ring
  rw [hexp]
  nlinarith

private theorem power_le_of_growth_4 (M C : ℕ)
    (h : ∀ t : ℕ, 0 < t → (M * t + 3).choose 4 ≤ (t + 3).choose 4 * C) :
    M ^ 4 ≤ C := by
  by_contra! hc
  let t := 23 * C + 1
  have ht : 0 < t := Nat.succ_pos _
  have hpow : 0 < t ^ 3 := Nat.pow_pos ht
  have hnat : (M * t).ascFactorial 4 ≤ C * t.ascFactorial 4 := by
    simp only [Nat.ascFactorial_eq_factorial_mul_choose']
    exact (Nat.mul_le_mul_left _ (h t ht)).trans_eq (by ac_rfl)
  have hsmall : C * t.ascFactorial 4 < (C + 1) * t ^ 4 := calc
    C * t.ascFactorial 4 ≤ C * (t ^ 4 + 23 * t ^ 3) :=
      Nat.mul_le_mul_left _ (ascFactorial_le_4 ht)
    _ = C * t ^ 4 + (23 * C) * t ^ 3 := by ring
    _ < C * t ^ 4 + t * t ^ 3 :=
      Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hpow) _
    _ = (C + 1) * t ^ 4 := by ring
  have hlarge : (C + 1) * t ^ 4 ≤ (M * t).ascFactorial 4 := calc
    (C + 1) * t ^ 4 ≤ M ^ 4 * t ^ 4 := Nat.mul_le_mul_right _ hc
    _ = (M * t) ^ 4 := (mul_pow _ _ _).symm
    _ ≤ (M * t).ascFactorial 4 := Nat.pow_succ_le_ascFactorial _ _
  exact (not_lt_of_ge (hlarge.trans hnat)) hsmall

theorem colength_ge_of_growth_4 {R : Type*} [CommRing R] {M : ℕ}
    (m : Ideal R) (f : Fin 4 → R)
    (hcontain : Ideal.span (Set.range f) ≤ m ^ M)
    (hgrow : ∀ t : ℕ, 0 < t → ((t + 3).choose 4 : ℕ∞) ≤ colength (m ^ t)) :
    (↑(M ^ 4) : ℕ∞) ≤ colength (Ideal.span (Set.range f)) := by
  let I := Ideal.span (Set.range f)
  change (↑(M ^ 4) : ℕ∞) ≤ colength I
  by_cases htop : colength I = ⊤
  · simp [htop]
  let C := (colength I).toNat
  have hC : (C : ℕ∞) = colength I := ENat.natCast_toNat htop
  rw [← hC, ENat.natCast_le_natCast]
  by_cases hM : M = 0
  · simp [hM]
  have hMpos := Nat.pos_of_ne_zero hM
  apply power_le_of_growth_4 M C
  intro t ht
  have hp : I ^ t ≤ m ^ (M * t) :=
    (Ideal.pow_right_mono hcontain t).trans_eq (pow_mul m M t).symm
  have h := (hgrow (M * t) (Nat.mul_pos hMpos ht)).trans
    ((colength_le_of_le hp).trans (colength_pow_le f ht))
  change (↑((M * t + 3).choose 4) : ℕ∞) ≤
    ↑((t + 3).choose 4) * colength I at h
  rw [← hC, ← ENat.natCast_mul] at h
  exact ENat.natCast_le_natCast.mp h

private theorem length_le_of_ring_surjection' {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : Function.Surjective f) :
    Module.length B B ≤ Module.length A A := by
  letI : Algebra A B := f.toAlgebra
  rw [← Module.length_eq_of_surjective (M := B) hf]
  exact Module.length_le_of_surjective (Algebra.linearMap A B) hf

/-- Length lower bound `((t + n - 1).choose n) ≤ colength (m_P^t)` for ANY prime `P` of
    height `n` in `GeoJets5Alg` (`MvPolynomial (Fin 5) GeoField`). -/
theorem length_maximalIdeal_pow_ge_5D {P : Ideal GeoJets5Alg} (hP : P.IsPrime)
    {n : ℕ} (hht : P.height = n) {t : ℕ} (ht : 0 < t) :
    ((t + n - 1).choose n : ℕ∞) ≤
      colength ((IsLocalRing.maximalIdeal (Localization.AtPrime P)) ^ t) := by
  let R := Localization.AtPrime P
  let K := ResidueField R
  let m := maximalIdeal R
  have hd : Module.finrank K (CotangentSpace R) = n := by
    have h := (IsRegularLocalRing.iff_finrank_cotangentSpace R).mp inferInstance
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height P R, hht] at h
    exact_mod_cast h
  by_cases h : 2 ≤ t
  · have _ : Algebra.FormallySmooth GeoJets5Alg R :=
      Algebra.FormallySmooth.of_isLocalization P.primeCompl
    have _ : Algebra.FormallySmooth K1_13_6.GeoField R :=
      Algebra.FormallySmooth.comp K1_13_6.GeoField GeoJets5Alg R
    have _ : Algebra.EssFiniteType GeoJets5Alg R :=
      Algebra.EssFiniteType.of_isLocalization R P.primeCompl
    have _ : Algebra.EssFiniteType K1_13_6.GeoField R :=
      Algebra.EssFiniteType.comp K1_13_6.GeoField GeoJets5Alg R
    have _ : Algebra.EssFiniteType K1_13_6.GeoField K :=
      Algebra.EssFiniteType.of_surjective (IsScalarTower.toAlgHom K1_13_6.GeoField R K)
        (residue_surjective (R := R))
    obtain ⟨f, hf⟩ := K1_13_7_4_2_2.exists_jet_surjection (k := K1_13_6.GeoField) h
      (Module.finBasisOfFinrankEq K (CotangentSpace R) hd)
    change _ ≤ Module.length R (R ⧸ m ^ t)
    rw [Module.length_eq_of_surjective (R := R ⧸ m ^ t) Ideal.Quotient.mk_surjective]
    exact (K1_13_7_4_2_2.length_jets K n t ht).trans (length_le_of_ring_surjection' f hf)
  · have ht' : t = 1 := by omega
    subst t
    rw [pow_one, show 1 + n - 1 = n by omega, Nat.choose_self, Nat.cast_one]
    change (1 : ℕ∞) ≤ Module.length R K
    rw [Module.length_eq_of_surjective (residue_surjective (R := R)), Module.length_eq_one]

/-- Every maximal ideal `M` of `MvPolynomial (Fin d) E` (over any field `E`) contains a
    weakly regular sequence of length `d`. Proof by induction on `d` peeling off `X 0` via
    `finSuccEquiv` and quotienting by an irreducible polynomial in `E[X 0]`. -/
theorem exists_weaklyRegular_of_isMaximal :
    ∀ (d : ℕ) (E : Type) [Field E] (M : Ideal (MvPolynomial (Fin d) E)),
      M.IsMaximal →
      ∃ rs : List (MvPolynomial (Fin d) E), rs.length = d ∧
        (∀ x ∈ rs, x ∈ M) ∧ IsWeaklyRegular (MvPolynomial (Fin d) E) rs
  | 0, E, _, M, _ => by
    refine ⟨[], rfl, by simp, ?_⟩
    constructor
    intro i hi
    exact (Nat.not_lt_zero i hi).elim
  | d + 1, E, _, M, hM => by
    classical
    -- Embed `Polynomial E →+* MvPolynomial (Fin (d + 1)) E` via `X 0`
    let emb0 : Polynomial E →+* MvPolynomial (Fin (d + 1)) E :=
      Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)
    -- `M` is maximal in a finitely generated `E`-algebra, so `MvPolynomial / M` is finite over `E` (Zariski lemma)
    let : Field (MvPolynomial (Fin (d + 1)) E ⧸ M) := Ideal.Quotient.field M
    have hfin : Module.Finite E (MvPolynomial (Fin (d + 1)) E ⧸ M) :=
      finite_of_finite_type_of_isJacobsonRing E (MvPolynomial (Fin (d + 1)) E ⧸ M)
    -- Therefore `Ideal.Quotient.mk M (X 0)` is integral over `E`, so `emb0⁻¹(M) ≠ ⊥`
    have hint : IsIntegral E (Ideal.Quotient.mk M (MvPolynomial.X 0)) :=
      Algebra.IsIntegral.isIntegral _
    let p : Polynomial E := minpoly E (Ideal.Quotient.mk M (MvPolynomial.X 0))
    have hp_irr : Irreducible p := minpoly.irreducible hint
    have hp_ne : p ≠ 0 := hp_irr.ne_zero
    have hp_mem : emb0 p ∈ M := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have hev : Ideal.Quotient.mk M (emb0 p) = Polynomial.aeval (Ideal.Quotient.mk M (MvPolynomial.X 0)) p := by
        have hcomp : (Ideal.Quotient.mk M).comp emb0 =
            (Polynomial.aeval (Ideal.Quotient.mk M (MvPolynomial.X 0))).toRingHom := by
          apply Polynomial.ringHom_ext
          · intro a
            simp only [RingHom.comp_apply, emb0, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
              AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_C]
            rfl
          · simp [emb0]
        exact RingHom.congr_fun hcomp p
      rw [hev, minpoly.aeval]
    -- Let `F := Polynomial E ⧸ Ideal.span {p}` (a field!)
    have : (Ideal.span ({p} : Set (Polynomial E))).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible hp_irr
    let F := Polynomial E ⧸ Ideal.span ({p} : Set (Polynomial E))
    let _ : Field F := Ideal.Quotient.field _
    -- Build the ring isomorphism `(MvPolynomial (Fin (d + 1)) E ⧸ span {emb0 p}) ≃+* MvPolynomial (Fin d) F`
    -- via `finSuccEquiv` or directly via `eval₂Hom`!
    let toQ : MvPolynomial (Fin (d + 1)) E →+* MvPolynomial (Fin d) F :=
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp ((Ideal.Quotient.mk _).comp Polynomial.C))
        (Fin.cons (MvPolynomial.C (Ideal.Quotient.mk _ Polynomial.X)) (fun j => MvPolynomial.X j))
    have htoQ_emb0 (q : Polynomial E) : toQ (emb0 q) = MvPolynomial.C (Ideal.Quotient.mk _ q) := by
      have hcomp : toQ.comp emb0 = MvPolynomial.C.comp (Ideal.Quotient.mk _) := by
        apply Polynomial.ringHom_ext
        · intro a; simp [toQ, emb0]
        · simp [toQ, emb0]
      exact RingHom.congr_fun hcomp q
    have htoQ_surj : Function.Surjective toQ := by
      intro g
      induction g using MvPolynomial.induction_on with
      | C a =>
        obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
        exact ⟨emb0 q, htoQ_emb0 q⟩
      | add g₁ g₂ ih₁ ih₂ =>
        obtain ⟨u₁, rfl⟩ := ih₁; obtain ⟨u₂, rfl⟩ := ih₂
        exact ⟨u₁ + u₂, map_add toQ u₁ u₂⟩
      | mul_X g j ih =>
        obtain ⟨u, rfl⟩ := ih
        exact ⟨u * MvPolynomial.X j.succ, by simp [toQ]⟩
    -- Compute `RingHom.ker toQ = Ideal.span {emb0 p}` via `MvPolynomial.finSuccEquiv`!
    have htoQ_ker : RingHom.ker toQ = Ideal.span ({emb0 p} : Set (MvPolynomial (Fin (d + 1)) E)) := by
      apply le_antisymm
      · intro g hg
        rw [RingHom.mem_ker] at hg
        -- Expand `g` in `MvPolynomial (Fin d) (Polynomial E)` using `optionEquivLeft` / `finSuccEquiv`
        -- Even simpler: map `g` to `MvPolynomial (Fin d) (Polynomial E)` by `toPoly : MvPolynomial (Fin (d+1)) E ≃+* MvPolynomial (Fin d) (Polynomial E)`
        let toPoly : MvPolynomial (Fin (d + 1)) E →+* MvPolynomial (Fin d) (Polynomial E) :=
          MvPolynomial.eval₂Hom (MvPolynomial.C.comp Polynomial.C)
            (Fin.cons (MvPolynomial.C Polynomial.X) (fun j => MvPolynomial.X j))
        let fromPoly : MvPolynomial (Fin d) (Polynomial E) →+* MvPolynomial (Fin (d + 1)) E :=
          MvPolynomial.eval₂Hom emb0 (fun j => MvPolynomial.X j.succ)
        have hleft : fromPoly.comp toPoly = RingHom.id _ := by
          apply MvPolynomial.ringHom_ext
          · intro a; simp [fromPoly, toPoly, emb0]
          · intro i; refine Fin.cases ?_ ?_ i <;> simp [fromPoly, toPoly, emb0]
        have hfact : (MvPolynomial.map (Ideal.Quotient.mk (Ideal.span ({p} : Set (Polynomial E))))).comp toPoly = toQ := by
          apply MvPolynomial.ringHom_ext
          · intro a; simp [toPoly, toQ]
          · intro i; refine Fin.cases ?_ ?_ i <;> simp [toPoly, toQ]
        have hmap0 : MvPolynomial.map (Ideal.Quotient.mk (Ideal.span ({p} : Set (Polynomial E)))) (toPoly g) = 0 := by
          rw [← RingHom.comp_apply, hfact, hg]
        have hcoeff_dvd (m : Fin d →₀ ℕ) : p ∣ (toPoly g).coeff m := by
          have hm := congrArg (fun h => h.coeff m) hmap0
          rw [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero] at hm
          exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hm)
        choose c hc using hcoeff_dvd
        let hpoly : MvPolynomial (Fin d) (Polynomial E) :=
          ∑ m ∈ (toPoly g).support, MvPolynomial.monomial m (c m)
        have htoPoly_eq : toPoly g = MvPolynomial.C p * hpoly := by
          apply MvPolynomial.ext; intro m
          rw [MvPolynomial.coeff_C_mul]
          change (toPoly g).coeff m = p * (∑ n ∈ (toPoly g).support, MvPolynomial.monomial n (c n)).coeff m
          rw [MvPolynomial.coeff_sum]
          by_cases hm : m ∈ (toPoly g).support
          · rw [Finset.sum_eq_single m]
            · simp [hc m]
            · intro n _ hnm; simp [MvPolynomial.coeff_monomial, hnm]
            · intro h'; exact (h' hm).elim
          · rw [Finset.sum_eq_zero (fun n hn => by
              have hnm : n ≠ m := fun e => hm (e ▸ hn)
              simp [MvPolynomial.coeff_monomial, hnm]), mul_zero]
            exact MvPolynomial.notMem_support_iff.mp hm
        have hg_eq : g = emb0 p * fromPoly hpoly := by
          have := congrArg fromPoly htoPoly_eq
          have hid : fromPoly (toPoly g) = g := RingHom.congr_fun hleft g
          rw [hid, map_mul] at this
          simpa [fromPoly] using this
        exact Ideal.mem_span_singleton.mpr ⟨fromPoly hpoly, hg_eq⟩
      · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, htoQ_emb0]
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl), map_zero]
    -- Push `M` forward along `toQ` to a maximal ideal `M'` of `MvPolynomial (Fin d) F`!
    let M' : Ideal (MvPolynomial (Fin d) F) := M.map toQ
    have hker_le_M : RingHom.ker toQ ≤ M := by
      rw [htoQ_ker, Ideal.span_singleton_le_iff_mem]; exact hp_mem
    have hM'_comap : M'.comap toQ = M :=
      Ideal.comap_map_of_surjective toQ htoQ_surj M |>.trans (sup_eq_left.mpr hker_le_M)
    have hM'_max : M'.IsMaximal := by
      have hne : M' ≠ ⊤ := by
        intro htop
        have : M = ⊤ := by rw [← hM'_comap, htop, Ideal.comap_top]
        exact hM.ne_top this
      refine ⟨hne, fun J hJ => ?_⟩
      have hlt : M < J.comap toQ := by
        refine lt_of_le_of_ne (hM'_comap ▸ Ideal.comap_mono hJ.le) ?_
        intro heq
        apply hJ.ne
        have hmap := Ideal.map_comap_of_surjective toQ htoQ_surj J
        rw [← heq] at hmap
        exact hmap
      have htop_c : J.comap toQ = ⊤ := by
        by_contra hnt
        exact hlt.ne (hM.eq_of_le hnt hlt.le)
      rw [← Ideal.map_comap_of_surjective toQ htoQ_surj J, htop_c, Ideal.map_top toQ]
    -- Apply IH to `(d, F, M')`!
    obtain ⟨rs', hlen', hmem', hreg'⟩ := exists_weaklyRegular_of_isMaximal d F M' hM'_max
    -- Lift each element of `rs'` along surjective `toQ`
    have hlift : ∀ x ∈ rs', ∃ y : MvPolynomial (Fin (d + 1)) E, toQ y = x ∧ y ∈ M := by
      intro x hx
      obtain ⟨y, rfl⟩ := htoQ_surj x
      refine ⟨y, rfl, ?_⟩
      rw [← hM'_comap]
      exact hmem' _ hx
    let liftEl (x : MvPolynomial (Fin d) F) : MvPolynomial (Fin (d + 1)) E :=
      Classical.choose (htoQ_surj x)
    have hlift_spec (x : MvPolynomial (Fin d) F) : toQ (liftEl x) = x :=
      Classical.choose_spec (htoQ_surj x)
    let rs : List (MvPolynomial (Fin (d + 1)) E) := emb0 p :: rs'.map liftEl
    refine ⟨rs, by simp [rs, hlen'], ?_, ?_⟩
    · intro x hx
      simp only [rs, List.mem_cons, List.mem_map] at hx
      rcases hx with rfl | ⟨z, hz, rfl⟩
      · exact hp_mem
      · rw [← hM'_comap, Ideal.mem_comap, hlift_spec]
        exact hmem' z hz
    · -- `IsWeaklyRegular` of `emb0 p :: rs'.map liftEl`:
      -- `emb0 p` is nonzero in the domain `MvPolynomial (Fin (d+1)) E`, and quotienting by `emb0 p`
      -- is isomorphic via `toQ` to `MvPolynomial (Fin d) F` where `rs'` is weakly regular!
      have hemb0_ne : emb0 p ≠ 0 := by
        intro h0
        have hinj : Function.Injective emb0 := by
          let toP : MvPolynomial (Fin (d + 1)) E →+* Polynomial E :=
            MvPolynomial.eval₂Hom Polynomial.C (Fin.cons Polynomial.X (fun _ => 0))
          have hleft : toP.comp emb0 = RingHom.id (Polynomial E) := by
            apply Polynomial.ringHom_ext
            · intro c; simp [toP, emb0]
            · simp [toP, emb0]
          intro a b hab
          calc a = toP (emb0 a) := (RingHom.congr_fun hleft a).symm
            _ = toP (emb0 b) := congrArg toP hab
            _ = b := RingHom.congr_fun hleft b
        exact hp_ne (hinj (h0.trans (map_zero emb0).symm))
      have hreg0 : IsSMulRegular (MvPolynomial (Fin (d + 1)) E) (emb0 p) :=
        (IsLeftCancelMulZero.mul_left_cancel_of_ne_zero hemb0_ne).isSMulRegular
      rw [RingTheory.Sequence.isWeaklyRegular_cons_iff]
      refine ⟨hreg0, ?_⟩
      -- Transfer `IsWeaklyRegular (MvPolynomial (Fin d) F) rs'` along the quotient ring equiv!
      let eQ : QuotSMulTop (emb0 p) (MvPolynomial (Fin (d + 1)) E) ≃+* MvPolynomial (Fin d) F :=
        (Ideal.quotEquivOfEq (by
          rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top, ← htoQ_ker])).trans
          (RingHom.quotientKerEquivOfSurjective htoQ_surj)
      have hcongr : List.Forall₂
          (fun (r : MvPolynomial (Fin (d + 1)) E) (s : MvPolynomial (Fin d) F) =>
            ∀ x : QuotSMulTop (emb0 p) (MvPolynomial (Fin (d + 1)) E), eQ (r • x) = s • eQ x)
          (rs'.map liftEl) rs' := by
        rw [List.forall₂_map_left_iff]
        refine List.forall₂_same.mpr fun s _ x => ?_
        obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        change eQ (Submodule.Quotient.mk (liftEl s * u)) = s * eQ (Submodule.Quotient.mk u)
        have hval (v : MvPolynomial (Fin (d + 1)) E) : eQ (Submodule.Quotient.mk v) = toQ v := rfl
        rw [hval, hval, map_mul, hlift_spec]
      exact (eQ.toAddEquiv.isWeaklyRegular_congr hcongr).mpr hreg'

/-- Helper: every maximal ideal in `MvPolynomial (Fin d) E` has height at least `d`. -/
private theorem mvPoly_maximal_height_ge :
    ∀ (d : ℕ) (E : Type) [Field E] (M : Ideal (MvPolynomial (Fin d) E)),
      M.IsMaximal → (d : ℕ∞) ≤ M.height
  | 0, _, _, _, _ => bot_le
  | d + 1, E, _, M, hM => by
    classical
    let emb0 : Polynomial E →+* MvPolynomial (Fin (d + 1)) E :=
      Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)
    let _ : Field (MvPolynomial (Fin (d + 1)) E ⧸ M) := Ideal.Quotient.field M
    have hfin : Module.Finite E (MvPolynomial (Fin (d + 1)) E ⧸ M) :=
      finite_of_finite_type_of_isJacobsonRing E (MvPolynomial (Fin (d + 1)) E ⧸ M)
    have hint : IsIntegral E (Ideal.Quotient.mk M (MvPolynomial.X 0)) :=
      Algebra.IsIntegral.isIntegral _
    let p : Polynomial E := minpoly E (Ideal.Quotient.mk M (MvPolynomial.X 0))
    have hp_irr : Irreducible p := minpoly.irreducible hint
    have hp_ne : p ≠ 0 := hp_irr.ne_zero
    have hp_mem : emb0 p ∈ M := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have hcomp : (Ideal.Quotient.mk M).comp emb0 =
          (Polynomial.aeval (Ideal.Quotient.mk M (MvPolynomial.X 0))).toRingHom := by
        apply Polynomial.ringHom_ext
        · intro a
          simp only [RingHom.comp_apply, emb0, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
            AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_C]
          rfl
        · simp [emb0]
      have hev : Ideal.Quotient.mk M (emb0 p) = Polynomial.aeval (Ideal.Quotient.mk M (MvPolynomial.X 0)) p :=
        RingHom.congr_fun hcomp p
      rw [hev, minpoly.aeval]
    have : (Ideal.span ({p} : Set (Polynomial E))).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible hp_irr
    let F := Polynomial E ⧸ Ideal.span ({p} : Set (Polynomial E))
    let _ : Field F := Ideal.Quotient.field _
    let toQ : MvPolynomial (Fin (d + 1)) E →+* MvPolynomial (Fin d) F :=
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp ((Ideal.Quotient.mk _).comp Polynomial.C))
        (Fin.cons (MvPolynomial.C (Ideal.Quotient.mk _ Polynomial.X)) (fun j => MvPolynomial.X j))
    have htoQ_emb0 (q : Polynomial E) : toQ (emb0 q) = MvPolynomial.C (Ideal.Quotient.mk _ q) := by
      have hcomp : toQ.comp emb0 = MvPolynomial.C.comp (Ideal.Quotient.mk _) := by
        apply Polynomial.ringHom_ext
        · intro a; simp [toQ, emb0]
        · simp [toQ, emb0]
      exact RingHom.congr_fun hcomp q
    have htoQ_surj : Function.Surjective toQ := by
      intro g
      induction g using MvPolynomial.induction_on with
      | C a =>
        obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
        exact ⟨emb0 q, htoQ_emb0 q⟩
      | add g₁ g₂ ih₁ ih₂ =>
        obtain ⟨u₁, rfl⟩ := ih₁; obtain ⟨u₂, rfl⟩ := ih₂
        exact ⟨u₁ + u₂, map_add toQ u₁ u₂⟩
      | mul_X g j ih =>
        obtain ⟨u, rfl⟩ := ih
        exact ⟨u * MvPolynomial.X j.succ, by simp [toQ]⟩
    have hker_ne_bot : RingHom.ker toQ ≠ ⊥ := by
      intro hbot
      have h0 : emb0 p = 0 := Ideal.mem_bot.mp (hbot ▸ (by
        rw [RingHom.mem_ker, htoQ_emb0, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl),
          map_zero]))
      have hinj : Function.Injective emb0 := by
        let toP : MvPolynomial (Fin (d + 1)) E →+* Polynomial E :=
          MvPolynomial.eval₂Hom Polynomial.C (Fin.cons Polynomial.X (fun _ => 0))
        have hleft : toP.comp emb0 = RingHom.id (Polynomial E) := by
          apply Polynomial.ringHom_ext
          · intro c; simp [toP, emb0]
          · simp [toP, emb0]
        intro a b hab
        calc a = toP (emb0 a) := (RingHom.congr_fun hleft a).symm
          _ = toP (emb0 b) := congrArg toP hab
          _ = b := RingHom.congr_fun hleft b
      exact hp_ne (hinj (h0.trans (map_zero emb0).symm))
    have hker_le_M : RingHom.ker toQ ≤ M := by
      intro g hg
      have h0 : toQ g = 0 := RingHom.mem_ker.mp hg
      -- Pull `toQ g = 0` back: `g` maps to `0` under `toQ`, and `M = ker(mk M)` contains `ker toQ`?
      -- Wait: prove `ker toQ = span {emb0 p}` via `toPoly` (same 10 lines as above)!
      let toPoly : MvPolynomial (Fin (d + 1)) E →+* MvPolynomial (Fin d) (Polynomial E) :=
        MvPolynomial.eval₂Hom (MvPolynomial.C.comp Polynomial.C)
          (Fin.cons (MvPolynomial.C Polynomial.X) (fun j => MvPolynomial.X j))
      let fromPoly : MvPolynomial (Fin d) (Polynomial E) →+* MvPolynomial (Fin (d + 1)) E :=
        MvPolynomial.eval₂Hom emb0 (fun j => MvPolynomial.X j.succ)
      have hleft : fromPoly.comp toPoly = RingHom.id _ := by
        apply MvPolynomial.ringHom_ext
        · intro a; simp [fromPoly, toPoly, emb0]
        · intro i; refine Fin.cases ?_ ?_ i <;> simp [fromPoly, toPoly, emb0]
      have hfact : (MvPolynomial.map (Ideal.Quotient.mk (Ideal.span ({p} : Set (Polynomial E))))).comp toPoly = toQ := by
        apply MvPolynomial.ringHom_ext
        · intro a; simp [toPoly, toQ]
        · intro i; refine Fin.cases ?_ ?_ i <;> simp [toPoly, toQ]
      have hmap0 : MvPolynomial.map (Ideal.Quotient.mk (Ideal.span ({p} : Set (Polynomial E)))) (toPoly g) = 0 := by
        rw [← RingHom.comp_apply, hfact, h0]
      have hcoeff_dvd (m : Fin d →₀ ℕ) : p ∣ (toPoly g).coeff m := by
        have hm := congrArg (fun h => h.coeff m) hmap0
        rw [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero] at hm
        exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hm)
      choose c hc using hcoeff_dvd
      let hpoly : MvPolynomial (Fin d) (Polynomial E) :=
        ∑ m ∈ (toPoly g).support, MvPolynomial.monomial m (c m)
      have htoPoly_eq : toPoly g = MvPolynomial.C p * hpoly := by
        apply MvPolynomial.ext; intro m
        rw [MvPolynomial.coeff_C_mul]
        change (toPoly g).coeff m = p * (∑ n ∈ (toPoly g).support, MvPolynomial.monomial n (c n)).coeff m
        rw [MvPolynomial.coeff_sum]
        by_cases hm : m ∈ (toPoly g).support
        · rw [Finset.sum_eq_single m]
          · simp [hc m]
          · intro n _ hnm; simp [MvPolynomial.coeff_monomial, hnm]
          · intro h'; exact (h' hm).elim
        · rw [Finset.sum_eq_zero (fun n hn => by
            have hnm : n ≠ m := fun e => hm (e ▸ hn)
            simp [MvPolynomial.coeff_monomial, hnm]), mul_zero]
          exact MvPolynomial.notMem_support_iff.mp hm
      have hg_eq : g = emb0 p * fromPoly hpoly := by
        have := congrArg fromPoly htoPoly_eq
        have hid : fromPoly (toPoly g) = g := RingHom.congr_fun hleft g
        rw [hid, map_mul] at this
        simpa [fromPoly] using this
      rw [hg_eq]
      exact Ideal.mul_mem_right _ M hp_mem
    let M' : Ideal (MvPolynomial (Fin d) F) := M.map toQ
    have hM'_comap : M'.comap toQ = M :=
      (Ideal.comap_map_of_surjective toQ htoQ_surj M).trans (sup_eq_left.mpr hker_le_M)
    have hM'_max : M'.IsMaximal := by
      have hne : M' ≠ ⊤ := fun htop => hM.ne_top (by rw [← hM'_comap, htop, Ideal.comap_top])
      refine ⟨hne, fun J hJ => ?_⟩
      have hlt : M < J.comap toQ := by
        refine lt_of_le_of_ne (hM'_comap ▸ Ideal.comap_mono hJ.le) fun heq => hJ.ne ?_
        have hmap := Ideal.map_comap_of_surjective toQ htoQ_surj J
        rw [← heq] at hmap; exact hmap
      have htop_c : J.comap toQ = ⊤ := by
        by_contra hnt; exact hlt.ne (hM.eq_of_le hnt hlt.le)
      rw [← Ideal.map_comap_of_surjective toQ htoQ_surj J, htop_c, Ideal.map_top toQ]
    have hIH : (d : ℕ∞) ≤ M'.height := mvPoly_maximal_height_ge d F M' hM'_max
    obtain ⟨s, hs_last, hs_len⟩ := Ideal.exists_ltSeries_length_eq_height M'
    have hlen_ge : d ≤ s.length := by
      have h' : (d : ℕ∞) ≤ (s.length : ℕ∞) := hs_len ▸ hIH
      exact ENat.natCast_le_natCast.mp h'
    -- Lift `s` along `toQ` and prepend `⊥ < (s 0).comap toQ` directly as an `LTSeries`!
    have hmap_strict : ∀ {x y : PrimeSpectrum (MvPolynomial (Fin d) F)},
        x < y → PrimeSpectrum.comap toQ x < PrimeSpectrum.comap toQ y := by
      intro x y hxy
      change x.asIdeal.comap toQ < y.asIdeal.comap toQ
      exact lt_of_le_of_ne (Ideal.comap_mono hxy.le) fun heq => hxy.ne (PrimeSpectrum.ext (by
        have h1 := Ideal.map_comap_of_surjective toQ htoQ_surj x.asIdeal
        have h2 := Ideal.map_comap_of_surjective toQ htoQ_surj y.asIdeal
        rw [← h1, ← h2, heq]))
    have hbot_lt : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (MvPolynomial (Fin (d + 1)) E)) <
        PrimeSpectrum.comap toQ (s 0) := by
      change (⊥ : Ideal _) < (s 0).asIdeal.comap toQ
      refine lt_of_le_of_ne bot_le fun heq => hker_ne_bot ?_
      apply le_antisymm _ bot_le
      intro g hg
      rw [heq, Ideal.mem_comap, RingHom.mem_ker.mp hg]
      exact Ideal.zero_mem _
    let s' : LTSeries (PrimeSpectrum (MvPolynomial (Fin (d + 1)) E)) :=
      { length := s.length + 1
        toFun := Fin.cons ⟨⊥, Ideal.isPrime_bot⟩ (fun i => PrimeSpectrum.comap toQ (s i))
        step := fun i => by
          refine Fin.cases ?_ ?_ i
          · simpa using hbot_lt
          · intro j
            simpa using hmap_strict (s.step j) }
    have hs'_last : s'.last = ⟨M, hM.isPrime⟩ := PrimeSpectrum.ext (by
      change (s.last.asIdeal).comap toQ = M
      rw [hs_last]; exact hM'_comap)
    have hM_ge : (s'.length : ℕ∞) ≤ M.height := by
      have hord : M.height = Order.height (⟨M, hM.isPrime⟩ : PrimeSpectrum (MvPolynomial (Fin (d + 1)) E)) :=
        PrimeSpectrum.height_eq_orderHeight ⟨M, hM.isPrime⟩
      rw [hord]
      exact Order.length_le_height (p := s') (x := (⟨M, hM.isPrime⟩ : PrimeSpectrum _)) (by rw [hs'_last])
    have hs'_len : s'.length = s.length + 1 := rfl
    calc ((d + 1 : ℕ) : ℕ∞) ≤ ((s.length + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.add_le_add_right hlen_ge 1
      _ = (s'.length : ℕ∞) := by rw [hs'_len]
      _ ≤ M.height := hM_ge

private theorem height_le_map_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B]
    (f : A ≃+* B) (Q : Ideal A) [Q.IsPrime] :
    Q.height ≤ (Q.map f.toRingHom).height := by
  have : (Q.map f.toRingHom).IsPrime := Ideal.map_isPrime_of_equiv f
  have hord1 : Q.height = Order.height (⟨Q, inferInstance⟩ : PrimeSpectrum A) :=
    PrimeSpectrum.height_eq_orderHeight ⟨Q, inferInstance⟩
  have hord2 : (Q.map f.toRingHom).height =
      Order.height (⟨Q.map f.toRingHom, inferInstance⟩ : PrimeSpectrum B) :=
    PrimeSpectrum.height_eq_orderHeight ⟨Q.map f.toRingHom, inferInstance⟩
  rw [hord1, hord2]
  apply iSup_le; intro s
  apply iSup_le; intro hs
  let s' : LTSeries (PrimeSpectrum B) := s.map (PrimeSpectrum.comap f.symm.toRingHom) (by
    intro x y hxy
    exact lt_of_le_of_ne (Ideal.comap_mono hxy.le) fun heq => hxy.ne (PrimeSpectrum.ext (by
      have h3 : x.asIdeal.comap f.symm.toRingHom = y.asIdeal.comap f.symm.toRingHom :=
        congrArg PrimeSpectrum.asIdeal heq
      ext z
      have := SetLike.ext_iff.mp h3 (f z)
      simpa [Ideal.mem_comap] using this)))
  have hs' : s'.last ≤ ⟨Q.map f.toRingHom, inferInstance⟩ := by
    change (s.last.asIdeal).comap f.symm.toRingHom ≤ Q.map f.toRingHom
    intro b hb
    rw [Ideal.mem_comap] at hb
    have hQ : f.symm b ∈ Q := hs hb
    simpa using Ideal.mem_map_of_mem f.toRingHom hQ
  exact Order.length_le_height hs'

/-- Helper: ring equivalences preserve prime ideal height. -/
private theorem height_map_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (P : Ideal R) [P.IsPrime] : (P.map e.toRingHom).height = P.height := by
  have : (P.map e.toRingHom).IsPrime := Ideal.map_isPrime_of_equiv e
  apply le_antisymm
  · have h := height_le_map_of_ringEquiv e.symm (P.map e.toRingHom)
    have hback : (P.map e.toRingHom).map e.symm.toRingHom = P := by
      rw [Ideal.map_map]
      have hcomp : e.symm.toRingHom.comp e.toRingHom = RingHom.id R := by
        ext x; exact e.symm_apply_apply x
      rw [hcomp, Ideal.map_id]
    rwa [hback] at h
  · exact height_le_map_of_ringEquiv e P

/-- Helper: `(P.comap algebraMap).map algebraMap = P` in a localization. -/
private theorem map_comap_loc {R : Type*} [CommRing R] (M : Submonoid R)
    (S : Type*) [CommRing S] [Algebra R S] [IsLocalization M S] (I : Ideal S) :
    (I.comap (algebraMap R S)).map (algebraMap R S) = I := by
  apply le_antisymm Ideal.map_comap_le
  intro x hx
  obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj M x
  dsimp only at has
  have ha : a ∈ I.comap (algebraMap R S) := by
    rw [Ideal.mem_comap, ← has]
    exact Ideal.mul_mem_right _ I hx
  have hu : IsUnit (algebraMap R S s.1) := IsLocalization.map_units S s
  have hmem : algebraMap R S a ∈ (I.comap (algebraMap R S)).map (algebraMap R S) :=
    Ideal.mem_map_of_mem _ ha
  have h2 := Ideal.mul_mem_right (↑hu.unit⁻¹ : S) _ hmem
  rw [← has, mul_assoc, hu.mul_val_inv, mul_one] at h2
  exact h2

/-- Helper: `(P.map algebraMap).comap algebraMap = P` for prime `P` disjoint from `M`. -/
private theorem comap_map_of_isPrime_disjoint_loc {R : Type*} [CommRing R] (M : Submonoid R)
    (S : Type*) [CommRing S] [Algebra R S] [IsLocalization M S]
    {P : Ideal R} (hP : P.IsPrime) (hd : Disjoint (M : Set R) (P : Set R)) :
    (P.map (algebraMap R S)).comap (algebraMap R S) = P := by
  apply le_antisymm _ Ideal.le_comap_map
  intro x hx
  rw [Ideal.mem_comap] at hx
  obtain ⟨⟨a, s⟩, hxs⟩ := (IsLocalization.mem_map_algebraMap_iff M S).mp hx
  dsimp only at hxs
  rw [← map_mul] at hxs
  obtain ⟨⟨c, hc⟩, heq⟩ := IsLocalization.exists_of_eq (M := M) hxs.symm
  have hcx : c * (x * s.1) ∈ P := by
    rw [← heq]; exact Ideal.mul_mem_left P c a.2
  rw [mul_comm x s.1, ← mul_assoc] at hcx
  rcases hP.mem_or_mem hcx with hcs | hxP
  · exact (Set.disjoint_left.mp hd (M.mul_mem hc s.2) hcs).elim
  · exact hxP

/-- Helper: contracting the maximal ideal of `Localization.AtPrime P` recovers `P`. -/
private theorem comap_maximalIdeal_atPrime {R : Type*} [CommRing R] (P : Ideal R) [P.IsPrime] :
    (maximalIdeal (Localization.AtPrime P)).comap (algebraMap R (Localization.AtPrime P)) = P := by
  ext x
  exact IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P) P x

/-- Helper: transfer a regular sequence in the maximal ideal across a ring isomorphism of local rings. -/
private theorem transfer_regular_seq_ringEquiv {A B : Type*} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] (e : A ≃+* B) {rs : List A}
    (hmem : ∀ x ∈ rs, x ∈ maximalIdeal A) (hreg : IsRegular A rs) :
    (rs.map e).length = rs.length ∧
      (∀ x ∈ rs.map e, x ∈ maximalIdeal B) ∧ IsRegular B (rs.map e) := by
  have hcongr : List.Forall₂ (fun (r : A) (s : B) => ∀ x : A, e (r • x) = s • e x) rs (rs.map e) :=
    List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun r _ x => e.map_mul r x)
  have hwr : IsWeaklyRegular B (rs.map e) := (e.toAddEquiv.isWeaklyRegular_congr hcongr).mp hreg.1
  have hmem_B : ∀ x ∈ rs.map e, x ∈ maximalIdeal B := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
    have hnu : ¬ IsUnit w := (IsLocalRing.mem_maximalIdeal w).mp (hmem w hw)
    exact (IsLocalRing.mem_maximalIdeal (e w)).mpr fun hu => hnu (by
      have h1 : IsUnit (e.symm (e w)) := hu.map e.symm.toRingHom
      simpa using h1)
  have htop_B : Ideal.ofList (rs.map e) • (⊤ : Submodule B B) ≠ ⊤ := by
    intro htop
    rw [Ideal.smul_eq_mul, Ideal.mul_top] at htop
    have hle : Ideal.ofList (rs.map e) ≤ maximalIdeal B :=
      Ideal.span_le.mpr fun x hx => hmem_B x (by simpa using hx)
    exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top (top_le_iff.mp (htop ▸ hle))
  exact ⟨List.length_map e, hmem_B, ⟨hwr, htop_B.symm⟩⟩

/-- Every prime ideal `P` of height `d` in `MvPolynomial (Fin n) E` (over any field `E`)
    has a regular sequence of length `d` inside `maximalIdeal (Localization.AtPrime P)`.
    Proved by induction on `n - d`: if `d < n`, some coordinate `X i` is transcendental mod `P`,
    so localizing at `E[X i] \ {0}` reduces `n` by `1` while keeping `d` and `Localization.AtPrime P`! -/
theorem exists_regular_seq_atPrime_mvPoly :
    ∀ (k : ℕ) (n : ℕ) (E : Type) [Field E] (P : Ideal (MvPolynomial (Fin n) E))
      [P.IsPrime], P.height + k = n →
      ∃ rs : List (Localization.AtPrime P), rs.length = P.height.toNat ∧
        (∀ x ∈ rs, x ∈ maximalIdeal (Localization.AtPrime P)) ∧
        IsRegular (Localization.AtPrime P) rs
  | 0, n, E, _, P, hP, hht => by
    have hhd : ringKrullDim (MvPolynomial (Fin n) E) = n := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite]
      simp
    have hPht : P.height = n := by simpa using hht
    have : FiniteRingKrullDim (MvPolynomial (Fin n) E) :=
      finiteRingKrullDim_iff_ne_bot_and_top.mpr (by
        rw [hhd]; exact ⟨WithBot.coe_ne_bot, by
          rw [← WithBot.coe_top]; exact fun h => ENat.natCast_ne_top n (WithBot.coe_inj.mp h)⟩)
    have hPmax : P.IsMaximal :=
      Ideal.isMaximal_of_height_eq_ringKrullDim (by rw [hhd, hPht]; rfl)
    obtain ⟨rs, hlen, hmem, hwr⟩ := exists_weaklyRegular_of_isMaximal n E P hPmax
    have hreg := hwr.isRegular_of_isLocalization_of_mem (Localization.AtPrime P) P hmem
    refine ⟨rs.map (algebraMap _ _), by simp [hlen, hPht], ?_, hreg⟩
    intro x hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P) P w).mpr (hmem w hw)
  | k + 1, 0, E, _, P, hP, hht => by
    exfalso
    have h0 : P.height + ((k + 1 : ℕ) : ℕ∞) = (0 : ℕ∞) := by simp at hht
    have hle : ((k + 1 : ℕ) : ℕ∞) ≤ (0 : ℕ∞) := h0 ▸ le_add_self
    have hnat : k + 1 ≤ 0 := ENat.natCast_le_natCast.mp (by simp at hle)
    omega
  | k + 1, n + 1, E, _, P, hP, hht => by
    classical
    have hPnotMax : ¬ P.IsMaximal := by
      intro hm
      have hge : ((n + 1 : ℕ) : ℕ∞) ≤ P.height := mvPoly_maximal_height_ge (n + 1) E P hm
      have hle : ((n + 1 : ℕ) : ℕ∞) + ((k + 1 : ℕ) : ℕ∞) ≤ ((n + 1 : ℕ) : ℕ∞) := by
        calc ((n + 1 : ℕ) : ℕ∞) + ((k + 1 : ℕ) : ℕ∞)
            ≤ P.height + ((k + 1 : ℕ) : ℕ∞) := add_le_add_left hge _
          _ = ((n + 1 : ℕ) : ℕ∞) := by simpa using hht
      have hnat : (n + 1) + (k + 1) ≤ n + 1 := ENat.natCast_le_natCast.mp (by exact_mod_cast hle)
      omega
    -- Therefore there exists `i₀ : Fin (n + 1)` transcendental mod `P`!
    have hex_i : ∃ i₀ : Fin (n + 1), ∀ q : Polynomial E, q ≠ 0 →
        Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X i₀) q ∉ P := by
      by_contra hall
      push Not at hall
      have hgen_int (i : Fin (n + 1)) : IsIntegral E (Ideal.Quotient.mk P (MvPolynomial.X i)) := by
        obtain ⟨q, hqne, hqmem⟩ := hall i
        refine ⟨q * Polynomial.C q.leadingCoeff⁻¹, Polynomial.monic_mul_leadingCoeff_inv hqne, ?_⟩
        change Polynomial.aeval (Ideal.Quotient.mk P (MvPolynomial.X i)) (q * Polynomial.C q.leadingCoeff⁻¹) = 0
        rw [map_mul]
        have hcomp : (Ideal.Quotient.mk P).comp
            (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X i)) =
            (Polynomial.aeval (Ideal.Quotient.mk P (MvPolynomial.X i))).toRingHom := by
          apply Polynomial.ringHom_ext
          · intro a
            simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
              AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_C]
            rfl
          · simp
        have h0 : Polynomial.aeval (Ideal.Quotient.mk P (MvPolynomial.X i)) q = 0 := by
          change (Polynomial.aeval (Ideal.Quotient.mk P (MvPolynomial.X i))).toRingHom q = 0
          rw [← RingHom.congr_fun hcomp q]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr hqmem
        rw [h0, zero_mul]
      have hint : Algebra.IsIntegral E (MvPolynomial (Fin (n + 1)) E ⧸ P) := ⟨fun z => by
        obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective z
        induction g using MvPolynomial.induction_on with
        | C a => exact isIntegral_algebraMap
        | add g₁ g₂ ih₁ ih₂ => rw [map_add]; exact ih₁.add ih₂
        | mul_X g i ih => rw [map_mul]; exact ih.mul (hgen_int i)⟩
      have : IsDomain (MvPolynomial (Fin (n + 1)) E ⧸ P) := Ideal.Quotient.isDomain P
      have hfield : IsField (MvPolynomial (Fin (n + 1)) E ⧸ P) :=
        (Algebra.IsIntegral.isField_iff_isField (R := E) (S := MvPolynomial (Fin (n + 1)) E ⧸ P)
          (algebraMap E _).injective).mp (Field.toIsField E)
      exact hPnotMax ((Ideal.Quotient.maximal_ideal_iff_isField_quotient P).mpr hfield)
    obtain ⟨i₀, hi₀⟩ := hex_i
    -- Permute `i₀` to `0`, then pass to `MvPolynomial (Fin n) (RatFunc E)`!
    let σ : Fin (n + 1) ≃ Fin (n + 1) := Equiv.swap i₀ 0
    let ePerm : MvPolynomial (Fin (n + 1)) E ≃+* MvPolynomial (Fin (n + 1)) E :=
      (MvPolynomial.renameEquiv E σ).toRingEquiv
    let P₀ : Ideal (MvPolynomial (Fin (n + 1)) E) := P.map ePerm.toRingHom
    have hP₀_prime : P₀.IsPrime := Ideal.map_isPrime_of_equiv ePerm
    have hP₀_ht : P₀.height = P.height := height_map_of_ringEquiv ePerm P
    have h0_trans : ∀ q : Polynomial E, q ≠ 0 →
        Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0) q ∉ P₀ := by
      intro q hqne hmem
      have hpre : Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X i₀) q ∈ P := by
        have heq : ePerm (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X i₀) q) =
            Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0) q := by
          have hcomp : ePerm.toRingHom.comp (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X i₀)) =
              Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0) := by
            apply Polynomial.ringHom_ext
            · intro a; simp [ePerm]
            · simp [ePerm, σ]
          exact RingHom.congr_fun hcomp q
        rw [← heq] at hmem
        exact (Ideal.mem_map_iff_of_surjective _ ePerm.surjective).mp hmem |> fun ⟨y, hy, hyx⟩ =>
          ePerm.injective hyx ▸ hy
      exact hi₀ q hqne hpre
    -- Embed `MvPolynomial (Fin (n + 1)) E →+* MvPolynomial (Fin n) (RatFunc E)` sending `X 0 ↦ C (RatFunc.X)`
    let emb : MvPolynomial (Fin (n + 1)) E →+* MvPolynomial (Fin n) (RatFunc E) :=
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap E (RatFunc E)))
        (Fin.cons (MvPolynomial.C RatFunc.X) (fun j => MvPolynomial.X j))
    let S : Submonoid (MvPolynomial (Fin (n + 1)) E) :=
      (nonZeroDivisors (Polynomial E)).map (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))
    have hS_disj : S ≤ P₀.primeCompl := by
      rintro _ ⟨q, hq, rfl⟩
      exact h0_trans q (mem_nonZeroDivisors_iff_ne_zero.mp hq)
    -- `MvPolynomial (Fin n) (RatFunc E)` is the localization of `MvPolynomial (Fin (n + 1)) E` at `S`!
    let _ : Algebra (MvPolynomial (Fin (n + 1)) E) (MvPolynomial (Fin n) (RatFunc E)) := emb.toAlgebra
    have hloc : IsLocalization S (MvPolynomial (Fin n) (RatFunc E)) := by
      rw [isLocalization_iff]
      refine ⟨?_, ?_, ?_⟩
      · rintro ⟨_, q, hq, rfl⟩
        have hqne : q ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hq
        have heq : emb (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0) q) =
            MvPolynomial.C (algebraMap (Polynomial E) (RatFunc E) q) := by
          have hcomp : emb.comp (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) =
              MvPolynomial.C.comp (algebraMap (Polynomial E) (RatFunc E)) := by
            apply Polynomial.ringHom_ext
            · intro a; simp [emb]
            · simp [emb, RatFunc.algebraMap_X]
          exact RingHom.congr_fun hcomp q
        change IsUnit (emb _)
        rw [heq]
        have hne : algebraMap (Polynomial E) (RatFunc E) q ≠ 0 := fun hc =>
          hqne (IsFractionRing.injective (Polynomial E) (RatFunc E) (hc.trans (map_zero _).symm))
        exact (IsUnit.mk0 _ hne).map MvPolynomial.C
      · intro z
        have hex_den (m : Fin n →₀ ℕ) : ∃ d : Polynomial E, d ≠ 0 ∧
            ∃ num : Polynomial E, algebraMap (Polynomial E) (RatFunc E) d * z.coeff m =
              algebraMap (Polynomial E) (RatFunc E) num := by
          obtain ⟨⟨num, d⟩, hd⟩ := IsLocalization.surj (nonZeroDivisors (Polynomial E)) (z.coeff m)
          exact ⟨d.1, mem_nonZeroDivisors_iff_ne_zero.mp d.2, num, by simpa [mul_comm] using hd⟩
        choose d hd_ne num hnum using hex_den
        let D : Polynomial E := ∏ m ∈ z.support, d m
        have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ => hd_ne m
        have hD_mem : D ∈ nonZeroDivisors (Polynomial E) := mem_nonZeroDivisors_iff_ne_zero.mpr hD_ne
        let s : S := ⟨Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0) D, D, hD_mem, rfl⟩
        let a : MvPolynomial (Fin (n + 1)) E :=
          ∑ m ∈ z.support,
            Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)
              ((∏ m' ∈ z.support.erase m, d m') * num m) *
            (∏ j : Fin n, MvPolynomial.X j.succ ^ m j)
        refine ⟨⟨a, s⟩, ?_⟩
        have hemb_poly (q : Polynomial E) :
            emb (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0) q) =
              MvPolynomial.C (algebraMap (Polynomial E) (RatFunc E) q) := by
          have hcomp : emb.comp (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) =
              MvPolynomial.C.comp (algebraMap (Polynomial E) (RatFunc E)) := by
            apply Polynomial.ringHom_ext
            · intro c; simp [emb]
            · simp [emb, RatFunc.algebraMap_X]
          exact RingHom.congr_fun hcomp q
        change z * emb s.1 = emb a
        rw [hemb_poly D]
        unfold a
        rw [map_sum]
        conv_lhs => rw [MvPolynomial.as_sum z, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [map_mul, hemb_poly, map_prod emb]
        have hprodX : (∏ j : Fin n, emb (MvPolynomial.X j.succ ^ m j)) =
            MvPolynomial.monomial m (1 : RatFunc E) := by
          rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype]
          · refine Finset.prod_congr rfl fun j _ => ?_
            simp [emb]
          · intro j; simp
        rw [hprodX, MvPolynomial.C_mul_monomial, mul_one, mul_comm (MvPolynomial.monomial m _),
          MvPolynomial.C_mul_monomial]
        congr 1
        have hD_eq : D = (∏ m' ∈ z.support.erase m, d m') * d m := by
          rw [mul_comm, Finset.mul_prod_erase z.support d hm]
        rw [hD_eq, map_mul, mul_assoc, hnum m, ← map_mul]
      · intro x y hxy
        have hemb_inj : Function.Injective emb := by
          intro u v huv
          let toPoly : MvPolynomial (Fin (n + 1)) E →+* MvPolynomial (Fin n) (Polynomial E) :=
            MvPolynomial.eval₂Hom (MvPolynomial.C.comp Polynomial.C)
              (Fin.cons (MvPolynomial.C Polynomial.X) (fun j => MvPolynomial.X j))
          let fromPoly : MvPolynomial (Fin n) (Polynomial E) →+* MvPolynomial (Fin (n + 1)) E :=
            MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))
              (fun j => MvPolynomial.X j.succ)
          have hleft : fromPoly.comp toPoly = RingHom.id _ := by
            apply MvPolynomial.ringHom_ext
            · intro c; simp [fromPoly, toPoly]
            · intro i; refine Fin.cases ?_ ?_ i <;> simp [fromPoly, toPoly]
          have hfact : (MvPolynomial.map (algebraMap (Polynomial E) (RatFunc E))).comp toPoly = emb := by
            apply MvPolynomial.ringHom_ext
            · intro c; simp [toPoly, emb]
            · intro i; refine Fin.cases ?_ ?_ i <;> simp [toPoly, emb, RatFunc.algebraMap_X]
          have hmap : MvPolynomial.map (algebraMap (Polynomial E) (RatFunc E)) (toPoly u) =
              MvPolynomial.map (algebraMap (Polynomial E) (RatFunc E)) (toPoly v) := by
            rw [← RingHom.comp_apply, ← RingHom.comp_apply, hfact, huv]
          have ht : toPoly u = toPoly v :=
            MvPolynomial.map_injective _ (IsFractionRing.injective (Polynomial E) (RatFunc E)) hmap
          calc u = fromPoly (toPoly u) := (RingHom.congr_fun hleft u).symm
            _ = fromPoly (toPoly v) := congrArg fromPoly ht
            _ = v := RingHom.congr_fun hleft v
        exact ⟨1, by simp [hemb_inj hxy]⟩
    -- Push `P₀` to `P₁ := P₀.map emb` in `MvPolynomial (Fin n) (RatFunc E)`!
    let P₁ : Ideal (MvPolynomial (Fin n) (RatFunc E)) := P₀.map emb
    have hP₁_prime : P₁.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint S _ P₀ hP₀_prime
      (Set.disjoint_left.mpr fun s hs hsP => hS_disj hs hsP)
    have hP₁_ht : P₁.height = P₀.height :=
      IsLocalization.height_map_of_disjoint S P₀ (Set.disjoint_left.mpr fun s hs hsP => hS_disj hs hsP)
    have hht₁ : P₁.height + k = n := by
      rw [hP₁_ht, hP₀_ht]
      have h1 : P.height + ((k + 1 : ℕ) : ℕ∞) = ((n + 1 : ℕ) : ℕ∞) := by simpa using hht
      have hne : P.height ≠ ⊤ := by
        intro ht; rw [ht] at h1; exact ENat.top_ne_natCast (n + 1) (by simpa using h1)
      have hadd : ((P.height.toNat + (k + 1) : ℕ) : ℕ∞) = ((n + 1 : ℕ) : ℕ∞) := by
        rw [Nat.cast_add, ENat.natCast_toNat hne]; exact h1
      have hnat : P.height.toNat + k = n := by
        have := ENat.natCast_inj.mp hadd; omega
      rw [← ENat.natCast_toNat hne]
      exact_mod_cast hnat
    obtain ⟨rs₁, hlen₁, hmem₁, hreg₁⟩ := exists_regular_seq_atPrime_mvPoly k n (RatFunc E) P₁ hht₁
    have hP₁_comap : P₁.comap emb = P₀ :=
      comap_map_of_isPrime_disjoint_loc S _ hP₀_prime
        (Set.disjoint_left.mpr fun s hs hsP => hS_disj hs hsP)
    let toLoc0 : MvPolynomial (Fin n) (RatFunc E) →+* Localization.AtPrime P₀ :=
      IsLocalization.lift (M := S) (g := algebraMap (MvPolynomial (Fin (n + 1)) E) (Localization.AtPrime P₀))
        (fun s => IsLocalization.map_units (Localization.AtPrime P₀) (⟨s.1, hS_disj s.2⟩ : P₀.primeCompl))
    have hemb_alg : algebraMap (MvPolynomial (Fin (n + 1)) E) (MvPolynomial (Fin n) (RatFunc E)) = emb := rfl
    have htoLoc0_comp (x : MvPolynomial (Fin (n + 1)) E) :
        toLoc0 (emb x) = algebraMap (MvPolynomial (Fin (n + 1)) E) (Localization.AtPrime P₀) x :=
      IsLocalization.lift_eq _ x
    let _ : Algebra (MvPolynomial (Fin n) (RatFunc E)) (Localization.AtPrime P₀) := toLoc0.toAlgebra
    have htoLoc0_alg : algebraMap (MvPolynomial (Fin n) (RatFunc E)) (Localization.AtPrime P₀) = toLoc0 := rfl
    have hloc10 : IsLocalization.AtPrime (Localization.AtPrime P₀) P₁ := by
      change IsLocalization P₁.primeCompl (Localization.AtPrime P₀)
      rw [isLocalization_iff]
      refine ⟨?_, ?_, ?_⟩
      · rintro ⟨z, hz⟩
        obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj S z
        dsimp only at has
        rw [hemb_alg] at has
        have ha : a ∉ P₀ := by
          intro haP
          apply hz
          have hmem_z : z * emb s.1 ∈ P₁ := by
            rw [has]; exact Ideal.mem_map_of_mem emb haP
          rcases hP₁_prime.mem_or_mem hmem_z with hzP | hsP
          · exact hzP
          · exfalso; exact hS_disj s.2 ((SetLike.ext_iff.mp hP₁_comap s.1).mp hsP)
        have hmul : toLoc0 z * algebraMap _ (Localization.AtPrime P₀) s.1 =
            algebraMap _ (Localization.AtPrime P₀) a := by
          have := congrArg toLoc0 has
          rw [map_mul, htoLoc0_comp, htoLoc0_comp] at this
          exact this
        have hu_a : IsUnit (algebraMap _ (Localization.AtPrime P₀) a) :=
          IsLocalization.map_units _ (⟨a, ha⟩ : P₀.primeCompl)
        exact isUnit_of_mul_isUnit_left (hmul.symm ▸ hu_a)
      · intro w
        obtain ⟨⟨a, t⟩, hat⟩ := IsLocalization.surj P₀.primeCompl w
        dsimp only at hat
        refine ⟨⟨emb a, ⟨emb t.1, fun ht => t.2 ((SetLike.ext_iff.mp hP₁_comap t.1).mp ht)⟩⟩, ?_⟩
        change w * toLoc0 (emb t.1) = toLoc0 (emb a)
        rw [htoLoc0_comp, htoLoc0_comp]
        exact hat
      · intro z₁ z₂ hz
        rw [htoLoc0_alg] at hz
        obtain ⟨⟨a₁, s₁⟩, h₁⟩ := IsLocalization.surj S z₁
        obtain ⟨⟨a₂, s₂⟩, h₂⟩ := IsLocalization.surj S z₂
        dsimp only at h₁ h₂
        rw [hemb_alg] at h₁ h₂
        have hloc_eq : algebraMap _ (Localization.AtPrime P₀) (a₁ * s₂.1) =
            algebraMap _ (Localization.AtPrime P₀) (a₂ * s₁.1) := by
          have hz1 : toLoc0 z₁ * algebraMap _ (Localization.AtPrime P₀) s₁.1 =
              algebraMap _ (Localization.AtPrime P₀) a₁ := by
            have := congrArg toLoc0 h₁; rw [map_mul, htoLoc0_comp, htoLoc0_comp] at this; exact this
          have hz2 : toLoc0 z₂ * algebraMap _ (Localization.AtPrime P₀) s₂.1 =
              algebraMap _ (Localization.AtPrime P₀) a₂ := by
            have := congrArg toLoc0 h₂; rw [map_mul, htoLoc0_comp, htoLoc0_comp] at this; exact this
          rw [map_mul, map_mul, ← hz1, ← hz2, hz]
          ring
        obtain ⟨⟨c, hc⟩, hc_eq⟩ := IsLocalization.exists_of_eq (M := P₀.primeCompl) hloc_eq
        refine ⟨⟨emb c, fun h => hc ((SetLike.ext_iff.mp hP₁_comap c).mp h)⟩, ?_⟩
        have hsc : emb c * (z₁ * emb s₁.1) * emb s₂.1 = emb c * (z₂ * emb s₂.1) * emb s₁.1 := by
          rw [h₁, h₂, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
          exact congrArg emb (by simpa [mul_assoc, mul_left_comm, mul_comm] using hc_eq)
        have hunit1 : IsUnit (emb s₁.1) := IsLocalization.map_units _ s₁
        have hunit2 : IsUnit (emb s₂.1) := IsLocalization.map_units _ s₂
        have h1' : emb c * z₁ * (emb s₁.1 * emb s₂.1) = emb c * z₂ * (emb s₁.1 * emb s₂.1) := by
          linear_combination hsc
        exact (hunit1.mul hunit2).mul_right_cancel h1'
    have he_ex : Nonempty (Localization.AtPrime P₁ ≃+* Localization.AtPrime P) := by
      let e10 : Localization.AtPrime P₁ ≃+* Localization.AtPrime P₀ :=
        (IsLocalization.algEquiv P₁.primeCompl (Localization.AtPrime P₁) (Localization.AtPrime P₀)).toRingEquiv
      let e0P : Localization.AtPrime P₀ ≃+* Localization.AtPrime P :=
        IsLocalization.ringEquivOfRingEquiv (M := P₀.primeCompl) (T := P.primeCompl)
          (Localization.AtPrime P₀) (Localization.AtPrime P) ePerm.symm (by
          refine Submonoid.ext fun x => ?_
          rw [Submonoid.mem_map]
          constructor
          · rintro ⟨y, hy, rfl⟩ hmem
            apply hy
            have : ePerm (ePerm.symm y) ∈ P₀ := Ideal.mem_map_of_mem ePerm.toRingHom hmem
            simpa using this
          · intro hx
            refine ⟨ePerm x, fun hmap => hx ?_, ePerm.symm_apply_apply x⟩
            obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective _ ePerm.surjective).mp hmap
            exact ePerm.injective hyx ▸ hy)
      exact ⟨e10.trans e0P⟩
    obtain ⟨e⟩ := he_ex
    obtain ⟨hlen_e, hmem_e, hreg_e⟩ := transfer_regular_seq_ringEquiv e hmem₁ hreg₁
    exact ⟨rs₁.map e, by rw [hlen_e, hlen₁, hP₁_ht, hP₀_ht], hmem_e, hreg_e⟩

end
end LocalLength4

/-! ## Section 2: `regular_on_triple_quotient`, `cancel_quad_5D`, & `local_length_3_5D` / `local_length_4_5D` -/

section CancelAndLength

noncomputable section

open Ideal IsLocalRing MvPolynomial RingTheory.Sequence
open CategoryTheory Abelian
open K1_13_6 K1_13_7_4_2
open Koala6978.Jet4 Koala6978.Jet4.AlgGeo
open scoped BigOperators Pointwise Pointwise

universe u

private theorem ext_after_regular' {R : Type u} [CommRing R] (N M : ModuleCat.{u} R)
    {a : R} (ha : IsSMulRegular M a) {n : ℕ}
    (h : ∀ i < n + 1, Subsingleton (Ext N M i)) :
    ∀ i < n, Subsingleton (Ext N (ModuleCat.of R (QuotSMulTop a M)) i) := by
  intro i hi
  have h₀ := AddCommGrpCat.isZero_of_iff_subsingleton.mpr (h i (by omega))
  have h₁ := AddCommGrpCat.isZero_of_iff_subsingleton.mpr (h (i + 1) (by omega))
  exact AddCommGrpCat.subsingleton_of_isZero <| ShortComplex.Exact.isZero_of_both_zeros
    (Ext.covariant_sequence_exact₃' N ha.smulShortComplex_shortExact i (i + 1) rfl)
    (h₀.eq_zero_of_src _) (h₁.eq_zero_of_tgt _)

private theorem regular_on_triple_quotient {R : Type u} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R]
    {a b c : R} (ha : IsSMulRegular R a) (hb : IsSMulRegular (QuotSMulTop a R) b)
    (hc : IsSMulRegular (QuotSMulTop b (QuotSMulTop a R)) c)
    (rs : List R) (hlen : rs.length = 4) (hmem : ∀ x ∈ rs, x ∈ maximalIdeal R)
    (hreg : IsRegular R rs) :
    ∃ r ∈ maximalIdeal R, IsSMulRegular (R ⧸ span ({a, b, c} : Set R)) r := by
  let N := ModuleCat.of R (R ⧸ maximalIdeal R)
  let M := ModuleCat.of R R
  let M₁ := ModuleCat.of R (QuotSMulTop a R)
  let M₂ := ModuleCat.of R (QuotSMulTop b (QuotSMulTop a R))
  let M₃ := ModuleCat.of R (QuotSMulTop c (QuotSMulTop b (QuotSMulTop a R)))
  have hAnn : Module.annihilator R N = maximalIdeal R := Ideal.annihilator_quotient
  have hSupp : Module.support R N ⊆ PrimeSpectrum.zeroLocus (maximalIdeal R) := by
    rw [Module.support_eq_zeroLocus, hAnn]
  have hlt : maximalIdeal R • (⊤ : Submodule R M) < ⊤ := by
    change maximalIdeal R • (⊤ : Ideal R) < ⊤
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top.lt_top
  have h₀ : ∀ i < 4, Subsingleton (Ext N M i) := by
    rw [← hlen]
    exact ModuleCat.subsingleton_ext_of_exists_isRegular _ N hSupp M hlt rs hmem hreg
  have h₁ : ∀ i < 3, Subsingleton (Ext N M₁ i) := ext_after_regular' N M ha h₀
  have h₂ : ∀ i < 2, Subsingleton (Ext N M₂ i) := ext_after_regular' N M₁ hb h₁
  have h₃ : ∀ i < 1, Subsingleton (Ext N M₃ i) := ext_after_regular' N M₂ hc h₂
  have hHom : Subsingleton (N →ₗ[R] M₃) :=
    (Ext.addEquiv₀.trans ModuleCat.homAddEquiv).subsingleton_congr.mp (h₃ 0 (by decide))
  obtain ⟨r, hr, hreg₃⟩ := IsSMulRegular.subsingleton_linearMap_iff.mp hHom
  -- Show `(R ⧸ span {a, b, c}) ≃ₗ[R] M₃`
  have e : (R ⧸ span ({a, b, c} : Set R)) ≃ₗ[R] QuotSMulTop c (QuotSMulTop b (QuotSMulTop a R)) := by
    have hlist : (Ideal.ofList [a, b, c] • (⊤ : Submodule R R)) = span ({a, b, c} : Set R) := by
      rw [Ideal.smul_eq_mul, Ideal.mul_top, Ideal.ofList_cons, Ideal.ofList_cons,
        Ideal.ofList_singleton, Ideal.span_insert, Ideal.span_insert]
    have e1 := Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner R a [b, c]
    have e2 := Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner (QuotSMulTop a R) b [c]
    have hlast : (Ideal.ofList [c] • (⊤ : Submodule R (QuotSMulTop b (QuotSMulTop a R)))) =
        c • (⊤ : Submodule R (QuotSMulTop b (QuotSMulTop a R))) := by
      rw [Ideal.ofList_singleton, Submodule.ideal_span_singleton_smul]
    let e3 : ((QuotSMulTop b (QuotSMulTop a R)) ⧸
        (Ideal.ofList [c] • (⊤ : Submodule R (QuotSMulTop b (QuotSMulTop a R))))) ≃ₗ[R]
        QuotSMulTop c (QuotSMulTop b (QuotSMulTop a R)) :=
      Submodule.quotEquivOfEq _ _ hlast
    exact (Submodule.quotEquivOfEq _ _ hlist.symm).trans (e1.trans (e2.trans e3))
  exact ⟨r, hAnn ▸ hr, (e.isSMulRegular_congr r).mpr hreg₃⟩

private theorem height_bound' {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    {I : Ideal R} (hI : I.radical = maximalIdeal R)
    (s : Finset R) (hs : (↑s : Set R) ⊆ maximalIdeal R) (hle : I ≤ span (↑s : Set R)) :
    (maximalIdeal R).height ≤ s.card := by
  apply Ideal.height_le_card_of_mem_minimalPrimes_span_finset
  refine ⟨⟨inferInstance, span_le.mpr hs⟩, ?_⟩
  intro p hp _
  exact hI ▸ hp.1.radical_le_iff.mpr (hle.trans hp.2)

private theorem parameter_pair' {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [IsDomain R] [UniqueFactorizationMonoid R] {a b : R}
    (s : Finset R) (hrad : (span (insert a (insert b (↑s : Set R)))).radical = maximalIdeal R)
    (hheight : (↑(s.card + 1) : ℕ∞) < (maximalIdeal R).height) :
    IsSMulRegular R a ∧ IsSMulRegular (QuotSMulTop a R) b := by
  classical
  let I := span (insert a (insert b (↑s : Set R)))
  have hm : (insert a (insert b (↑s : Set R))) ⊆ maximalIdeal R := fun _ hx =>
    hrad ▸ I.le_radical (subset_span hx)
  have hsmall (x : R) (hx : x ∈ maximalIdeal R) (hle : I ≤ span (↑(insert x s) : Set R)) :
      False := by
    have hs : (↑(insert x s) : Set R) ⊆ maximalIdeal R := by
      intro z hz
      simp only [Finset.coe_insert, Set.mem_insert_iff] at hz
      rcases hz with rfl | hz
      · exact hx
      · exact hm (by simp [hz])
    exact hheight.not_ge ((height_bound' hrad (insert x s) hs hle).trans
      (by exact_mod_cast Finset.card_insert_le x s))
  have ha : a ≠ 0 := by
    intro hzero; apply hsmall b (hm (by simp)); simp [I, hzero]
  have hab : IsRelPrime a b := by
    apply (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors ha).mpr
    intro d hda hdb hd
    apply hsmall d ((IsLocalRing.mem_maximalIdeal d).mpr hd.not_isUnit)
    apply span_le.mpr
    intro z hz
    simp only [Set.mem_insert_iff] at hz
    have hdmem : d ∈ span (↑(insert d s) : Set R) := subset_span (by simp)
    rcases hz with rfl | rfl | hz
    · exact Ideal.mem_of_dvd _ hda hdmem
    · exact Ideal.mem_of_dvd _ hdb hdmem
    · exact subset_span (by simp [hz])
  have hpa : a • (⊤ : Submodule R R) = (span {a} : Ideal R) := by
    rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top]
  refine ⟨(IsLeftCancelMulZero.mul_left_cancel_of_ne_zero ha).isSMulRegular, ?_⟩
  apply ((Submodule.quotEquivOfEq _ _ hpa).isSMulRegular_congr b).mpr
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
  intro x hx
  exact mem_span_singleton.mpr (hab.dvd_of_dvd_mul_left (mem_span_singleton.mp hx))

private theorem cancel_triple_gen {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [IsDomain R] [UniqueFactorizationMonoid R] {a b c x : R}
    (hh : (maximalIdeal R).height = 3)
    (hrad : (span ({a, b, c} : Set R)).radical = maximalIdeal R)
    (href : ∃ rs : List R, rs.length = 3 ∧ (∀ z ∈ rs, z ∈ maximalIdeal R) ∧ IsRegular R rs)
    (hx : c * x ∈ span ({a, b} : Set R)) : x ∈ span ({a, b} : Set R) := by
  classical
  obtain ⟨ha, hb⟩ := parameter_pair' (a := a) (b := b) {c} (by simpa using hrad) (by rw [hh]; norm_num)
  obtain ⟨rs, hlen, hmem, hreg⟩ := href
  obtain ⟨r, hr, hregular⟩ := K1_13_7_4_2_1.regular_on_pair_quotient ha hb rs hlen hmem hreg
  have hrad' : (span (insert c ({a, b} : Set R))).radical = maximalIdeal R := by
    rw [Set.insert_comm c a, Set.pair_comm c b]; exact hrad
  have hr' : r ∈ (span (insert c ({a, b} : Set R))).radical := hrad'.symm ▸ hr
  obtain ⟨k, hk⟩ := Ideal.mem_radical_iff.mp hr'
  rw [Ideal.span_insert] at hk
  obtain ⟨v, hv, w, hw, hsum⟩ := Submodule.mem_sup.mp hk
  obtain ⟨t, rfl⟩ := mem_span_singleton.mp hv
  apply mem_of_isSMulRegular_quotient_of_smul_mem (hregular.pow k)
  change r ^ k * x ∈ span ({a, b} : Set R)
  rw [← hsum, add_mul, mul_comm c t, mul_assoc]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hx) (Ideal.mul_mem_right _ _ hw)

/-- If `(a, b)` is a regular sequence in `R = Localization.AtPrime C` (`C` height-4 prime in `GeoJets5Alg`),
    then `R ⧸ span {a, b}` has NO associated primes of height `≥ 3` (hence `c` is regular on `R / (a, b)`
    whenever `(a, b, c, d)` is `m_C`-primary!). -/
theorem unmixed_pair_atPrime {C : Ideal GeoJets5Alg} (hC : C.IsPrime) (hCht : C.height = 4)
    {a b : Localization.AtPrime C}
    (ha : IsSMulRegular (Localization.AtPrime C) a)
    (hb : IsSMulRegular (QuotSMulTop a (Localization.AtPrime C)) b)
    {P : Ideal (Localization.AtPrime C)} (hPass : P ∈ associatedPrimes (Localization.AtPrime C)
      (Localization.AtPrime C ⧸ span ({a, b} : Set (Localization.AtPrime C)))) :
    P.height ≤ 2 := by
  classical
  let R := Localization.AtPrime C
  have hPprime : P.IsPrime := hPass.1
  by_contra! hPgt
  -- Pull `P` back to `Q := P.comap (algebraMap GeoJets5Alg R) : Ideal GeoJets5Alg` (`Q ≤ C`, `Q.height = P.height ≥ 3`)
  let Q : Ideal GeoJets5Alg := P.comap (algebraMap GeoJets5Alg R)
  have hQprime : Q.IsPrime := hPprime.comap _
  have hQle : Q ≤ C := by
    intro g hg
    by_contra hgC
    have hu : IsUnit (algebraMap GeoJets5Alg R g) := IsLocalization.map_units R (⟨g, hgC⟩ : C.primeCompl)
    exact hPprime.ne_top (Ideal.eq_top_of_isUnit_mem P hg hu)
  have hQP_map : Q.map (algebraMap GeoJets5Alg R) = P :=
    map_comap_loc C.primeCompl R P
  have hQht : Q.height = P.height := by
    rw [← hQP_map]
    exact (IsLocalization.height_map_of_disjoint C.primeCompl Q
      (Set.disjoint_left.mpr fun s hs hsQ => hs (hQle hsQ))).symm
  -- Since `3 ≤ P.height ≤ 4`, `Q.height = 3` or `Q.height = 4`
  have hQle4 : Q.height ≤ 4 := hCht ▸ Ideal.height_mono hQle
  have hQ34 : Q.height = 3 ∨ Q.height = 4 := by
    have hne : Q.height ≠ ⊤ := by
      intro ht; rw [ht] at hQle4; exact absurd hQle4 (by decide)
    have hnat : 3 ≤ Q.height.toNat ∧ Q.height.toNat ≤ 4 := by
      constructor
      · have : (3 : ℕ∞) ≤ Q.height := by rw [hQht]; exact Order.add_one_le_of_lt hPgt
        exact ENat.natCast_le_natCast.mp (ENat.natCast_toNat hne ▸ this)
      · exact ENat.natCast_le_natCast.mp (ENat.natCast_toNat hne ▸ hQle4)
    rcases (by omega : Q.height.toNat = 3 ∨ Q.height.toNat = 4) with h3 | h4
    · left; rw [← ENat.natCast_toNat hne, h3]; rfl
    · right; rw [← ENat.natCast_toNat hne, h4]; rfl
  -- Obtain a regular sequence of length `≥ 3` in `Localization.AtPrime Q` (hence length 3!)
  have hreg3_Q : ∃ rs : List (Localization.AtPrime Q), rs.length = 3 ∧
      (∀ z ∈ rs, z ∈ maximalIdeal (Localization.AtPrime Q)) ∧ IsRegular (Localization.AtPrime Q) rs := by
    rcases hQ34 with h3 | h4
    · obtain ⟨rs, hlen, hmem, hreg⟩ :=
        exists_regular_seq_atPrime_mvPoly 2 5 K1_13_6.GeoField Q (by rw [h3]; decide)
      exact ⟨rs, by rw [hlen, h3]; rfl, hmem, hreg⟩
    · obtain ⟨rs, hlen, hmem, hreg⟩ :=
        exists_regular_seq_atPrime_mvPoly 1 5 K1_13_6.GeoField Q (by rw [h4]; decide)
      -- Take the prefix `[r0, r1, r2]` of length 3 (still regular!)
      have hlen4 : rs.length = 4 := by rw [hlen, h4]; rfl
      match rs, hlen4, hmem, hreg with
      | [r0, r1, r2, r3], _, hmem4, hreg4 =>
        refine ⟨[r0, r1, r2], rfl, fun z hz => hmem4 z (by simp only [List.mem_cons] at hz ⊢; tauto), ?_⟩
        have hwr4 := hreg4.1
        rw [RingTheory.Sequence.isWeaklyRegular_cons_iff] at hwr4
        obtain ⟨hr0, hwr3⟩ := hwr4
        rw [RingTheory.Sequence.isWeaklyRegular_cons_iff] at hwr3
        obtain ⟨hr1, hwr2⟩ := hwr3
        rw [RingTheory.Sequence.isWeaklyRegular_cons_iff] at hwr2
        obtain ⟨hr2, _⟩ := hwr2
        have hwr : IsWeaklyRegular (Localization.AtPrime Q) [r0, r1, r2] := by
          rw [RingTheory.Sequence.isWeaklyRegular_cons_iff]
          refine ⟨hr0, ?_⟩
          rw [RingTheory.Sequence.isWeaklyRegular_cons_iff]
          refine ⟨hr1, ?_⟩
          rw [RingTheory.Sequence.isWeaklyRegular_cons_iff]
          exact ⟨hr2, by simp [RingTheory.Sequence.IsWeaklyRegular]⟩
        refine ⟨hwr, ?_⟩
        intro htop
        rw [Ideal.smul_eq_mul, Ideal.mul_top] at htop
        have hle : Ideal.ofList [r0, r1, r2] ≤ maximalIdeal (Localization.AtPrime Q) :=
          Ideal.span_le.mpr fun z hz => hmem4 z (by simp only [List.mem_cons, Set.mem_ofPred_eq] at hz ⊢; tauto)
        exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top (top_le_iff.mp (htop ▸ hle))
  -- Build the localization map `φ : R →+* Localization.AtPrime Q` (since `C.primeCompl ≤ Q.primeCompl`)
  let φ : R →+* Localization.AtPrime Q :=
    IsLocalization.lift (M := C.primeCompl) (g := algebraMap GeoJets5Alg (Localization.AtPrime Q))
      (fun s => IsLocalization.map_units (Localization.AtPrime Q) (⟨s.1, fun h => s.2 (hQle h)⟩ : Q.primeCompl))
  have hφ_comp (x : GeoJets5Alg) : φ (algebraMap GeoJets5Alg R x) =
      algebraMap GeoJets5Alg (Localization.AtPrime Q) x :=
    IsLocalization.lift_eq _ x
  let _ : Algebra R (Localization.AtPrime Q) := φ.toAlgebra
  have hφ_alg : algebraMap R (Localization.AtPrime Q) = φ := rfl
  have hlocRP : IsLocalization.AtPrime (Localization.AtPrime Q) P := by
    change IsLocalization P.primeCompl (Localization.AtPrime Q)
    rw [isLocalization_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨x, hx⟩
      obtain ⟨⟨u, s⟩, hus⟩ := IsLocalization.surj C.primeCompl x
      dsimp only at hus
      have hu : u ∉ Q := by
        intro huQ
        apply hx
        have hxs : x * algebraMap GeoJets5Alg R s.1 ∈ P := by
          rw [hus]; exact hQP_map ▸ Ideal.mem_map_of_mem _ huQ
        rcases hPprime.mem_or_mem hxs with hxP | hsP
        · exact hxP
        · exact absurd (Ideal.eq_top_of_isUnit_mem P hsP (IsLocalization.map_units R s)) hPprime.ne_top
      have hmul : φ x * algebraMap GeoJets5Alg (Localization.AtPrime Q) s.1 =
          algebraMap GeoJets5Alg (Localization.AtPrime Q) u := by
        have h1 := congrArg φ hus
        rw [map_mul, hφ_comp, hφ_comp] at h1
        exact h1
      have huQ : IsUnit (algebraMap GeoJets5Alg (Localization.AtPrime Q) u) :=
        IsLocalization.map_units (Localization.AtPrime Q) (⟨u, hu⟩ : Q.primeCompl)
      exact isUnit_of_mul_isUnit_left (hmul.symm ▸ huQ)
    · intro w
      obtain ⟨⟨u, t⟩, hut⟩ := IsLocalization.surj Q.primeCompl w
      dsimp only at hut
      refine ⟨⟨algebraMap GeoJets5Alg R u, ⟨algebraMap GeoJets5Alg R t.1, fun ht => t.2 ht⟩⟩, ?_⟩
      change w * φ (algebraMap GeoJets5Alg R t.1) = φ (algebraMap GeoJets5Alg R u)
      rw [hφ_comp, hφ_comp]
      exact hut
    · intro x₁ x₂ hx
      rw [hφ_alg] at hx
      obtain ⟨⟨u₁, s₁⟩, h₁⟩ := IsLocalization.surj C.primeCompl x₁
      obtain ⟨⟨u₂, s₂⟩, h₂⟩ := IsLocalization.surj C.primeCompl x₂
      dsimp only at h₁ h₂
      have heq : algebraMap GeoJets5Alg (Localization.AtPrime Q) (u₁ * s₂.1) =
          algebraMap GeoJets5Alg (Localization.AtPrime Q) (u₂ * s₁.1) := by
        have hx1 : φ x₁ * algebraMap GeoJets5Alg (Localization.AtPrime Q) s₁.1 =
            algebraMap GeoJets5Alg (Localization.AtPrime Q) u₁ := by
          have := congrArg φ h₁; rw [map_mul, hφ_comp, hφ_comp] at this; exact this
        have hx2 : φ x₂ * algebraMap GeoJets5Alg (Localization.AtPrime Q) s₂.1 =
            algebraMap GeoJets5Alg (Localization.AtPrime Q) u₂ := by
          have := congrArg φ h₂; rw [map_mul, hφ_comp, hφ_comp] at this; exact this
        rw [map_mul, map_mul, ← hx1, ← hx2, hx]; ring
      obtain ⟨⟨c, hc⟩, hc_eq⟩ := IsLocalization.exists_of_eq (M := Q.primeCompl) heq
      refine ⟨⟨algebraMap GeoJets5Alg R c, fun h => hc h⟩, ?_⟩
      have hsc : algebraMap GeoJets5Alg R c * (x₁ * algebraMap GeoJets5Alg R s₁.1) *
          algebraMap GeoJets5Alg R s₂.1 =
          algebraMap GeoJets5Alg R c * (x₂ * algebraMap GeoJets5Alg R s₂.1) *
          algebraMap GeoJets5Alg R s₁.1 := by
        rw [h₁, h₂, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
        exact congrArg (algebraMap GeoJets5Alg R) (by simpa [mul_assoc, mul_left_comm, mul_comm] using hc_eq)
      have hu1 := IsLocalization.map_units R s₁
      have hu2 := IsLocalization.map_units R s₂
      exact (hu1.mul hu2).mul_left_cancel (by linear_combination hsc)
  -- `φ` is flat, so `φ a` is regular on `Localization.AtPrime Q` and `φ b` is regular on `QuotSMulTop (φ a) _`!
  have hfa : IsSMulRegular (Localization.AtPrime Q) (φ a) :=
    (IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (by
      intro h0
      have ha0 : a ≠ 0 := fun hz => by
        have h10 : (1 : R) = 0 := ha (by
          change a • (1 : R) = a • (0 : R)
          rw [hz]; simp)
        exact one_ne_zero h10
      exact ha0 (IsLocalization.injective (M := P.primeCompl) (Localization.AtPrime Q)
        (fun _ hs => mem_nonZeroDivisors_of_ne_zero fun h => hs (h ▸ P.zero_mem))
        (h0.trans (map_zero φ).symm)))).isSMulRegular
  have hfb : IsSMulRegular (QuotSMulTop (φ a) (Localization.AtPrime Q)) (φ b) := by
    have hpa : a • (⊤ : Submodule R R) = (span {a} : Ideal R) := by
      rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top]
    have hpb : φ a • (⊤ : Submodule (Localization.AtPrime Q) (Localization.AtPrime Q)) =
        (span {φ a} : Ideal (Localization.AtPrime Q)) := by
      rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top]
    have hb_quot : ∀ x : R, b * x ∈ span ({a} : Set R) → x ∈ span ({a} : Set R) :=
      (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mp
        (((Submodule.quotEquivOfEq _ _ hpa).isSMulRegular_congr b).mp hb)
    apply ((Submodule.quotEquivOfEq _ _ hpb).isSMulRegular_congr (φ b)).mpr
    rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
    intro y hy
    obtain ⟨⟨u, s⟩, hus⟩ := IsLocalization.surj P.primeCompl y
    dsimp only at hus
    rw [hφ_alg] at hus
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hy
    obtain ⟨⟨v, t⟩, hvt⟩ := IsLocalization.surj P.primeCompl w
    dsimp only at hvt
    rw [hφ_alg] at hvt
    have hmul : φ (b * u * t.1) = φ (a * v * s.1) := by
      rw [map_mul, map_mul, map_mul, map_mul, ← hus, ← hvt]
      calc φ b * (y * φ s.1) * φ t.1 = (φ b • y) * φ s.1 * φ t.1 := by rw [smul_eq_mul]; ring
        _ = (φ a * w) * φ s.1 * φ t.1 := by rw [hw]
        _ = φ a * (w * φ t.1) * φ s.1 := by ring
    obtain ⟨⟨c, hc⟩, hceq⟩ := IsLocalization.exists_of_eq (M := P.primeCompl) hmul
    have hbc : b * (c * u * t.1) ∈ span ({a} : Set R) :=
      Ideal.mem_span_singleton.mpr ⟨c * v * s.1, by linear_combination hceq⟩
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (hb_quot _ hbc)
    have hunit_c : IsUnit (φ c) := IsLocalization.map_units _ (⟨c, hc⟩ : P.primeCompl)
    have hunit_s : IsUnit (φ s.1) := IsLocalization.map_units _ s
    have hunit_t : IsUnit (φ t.1) := IsLocalization.map_units _ t
    refine Ideal.mem_span_singleton.mpr ⟨φ q * ↑(hunit_c.mul (hunit_s.mul hunit_t)).unit⁻¹, ?_⟩
    have heq2 : φ c * (y * φ s.1) * φ t.1 = φ a * φ q := by
      rw [hus, ← map_mul, ← map_mul, ← map_mul]
      exact congrArg φ hq
    have hunit_all := hunit_c.mul (hunit_s.mul hunit_t)
    apply hunit_all.mul_right_cancel
    calc y * (φ c * (φ s.1 * φ t.1)) = φ c * (y * φ s.1) * φ t.1 := by ring
      _ = φ a * φ q := heq2
      _ = φ a * (φ q * ↑hunit_all.unit⁻¹) * (φ c * (φ s.1 * φ t.1)) := by
          rw [mul_assoc, mul_assoc, hunit_all.val_inv_mul, mul_one]
  -- By `regular_on_pair_quotient` in `Localization.AtPrime Q`, there is `r ∈ maximalIdeal (Localization.AtPrime Q)` regular on `Q-loc / (φ a, φ b)`!
  obtain ⟨rs, hlen, hmem, hreg⟩ := hreg3_Q
  obtain ⟨r, hr, hreg_r⟩ := K1_13_7_4_2_1.regular_on_pair_quotient hfa hfb rs hlen hmem hreg
  -- On the other hand, since `P ∈ associatedPrimes R (R ⧸ span {a, b})`, `P = ann(x)` for some `x ∈ R ⧸ span {a, b}`!
  obtain ⟨_, x0, hx0⟩ := isAssociatedPrime_iff.mp hPass
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective x0
  -- Write `r = φ r₀ / φ s₀` with `r₀ ∈ P`!
  obtain ⟨⟨r₀, s₀⟩, hr₀⟩ := IsLocalization.surj P.primeCompl r
  dsimp only at hr₀
  rw [hφ_alg] at hr₀
  have hr₀P : r₀ ∈ P := by
    have hmem' : φ r₀ ∈ maximalIdeal (Localization.AtPrime Q) := by
      rw [← hr₀]; exact Ideal.mul_mem_right _ _ hr
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime Q) P r₀).mp hmem'
  -- Since `r₀ ∈ P = colon ⊥ {mk u}`, `r₀ * u ∈ span {a, b}`!
  have hr₀u : r₀ * u ∈ span ({a, b} : Set R) := by
    have : r₀ • (Ideal.Quotient.mk (span ({a, b} : Set R)) u) = 0 := by
      have hmem : r₀ ∈ Submodule.colon (⊥ : Submodule R (R ⧸ span ({a, b} : Set R)))
          {Ideal.Quotient.mk (span ({a, b} : Set R)) u} := hx0 ▸ hr₀P
      exact (Submodule.mem_colon_singleton.mp hmem)
    change Ideal.Quotient.mk (span ({a, b} : Set R)) (r₀ * u) = 0 at this
    exact Ideal.Quotient.eq_zero_iff_mem.mp this
  -- Map to `Localization.AtPrime Q`: `r * (φ s₀ * φ u) = φ (r₀ * u) ∈ span {φ a, φ b}`!
  have hruQ : r * (φ s₀.1 * φ u) ∈ span ({φ a, φ b} : Set (Localization.AtPrime Q)) := by
    have h1 : r * (φ s₀.1 * φ u) = φ (r₀ * u) := by
      rw [map_mul, ← mul_assoc, hr₀]
    rw [h1]
    have hsub : (span ({a, b} : Set R)).map φ = span ({φ a, φ b} : Set (Localization.AtPrime Q)) := by
      rw [Ideal.map_span, Set.image_pair]
    rw [← hsub]
    exact Ideal.mem_map_of_mem φ hr₀u
  -- Since `r` is regular on `Localization.AtPrime Q ⧸ span {φ a, φ b}`, `φ s₀ * φ u ∈ span {φ a, φ b}`!
  have hsuQ : φ s₀.1 * φ u ∈ span ({φ a, φ b} : Set (Localization.AtPrime Q)) :=
    mem_of_isSMulRegular_quotient_of_smul_mem hreg_r hruQ
  -- Hence `φ u ∈ span {φ a, φ b} = (span {a, b}).map φ`!
  have huQ : φ u ∈ (span ({a, b} : Set R)).map φ := by
    rw [Ideal.map_span, Set.image_pair]
    have hu_s : IsUnit (φ s₀.1) := IsLocalization.map_units (Localization.AtPrime Q) s₀
    have h2 := Ideal.mul_mem_left _ (↑hu_s.unit⁻¹ : Localization.AtPrime Q) hsuQ
    rw [← mul_assoc, hu_s.val_inv_mul, one_mul] at h2
    exact h2
  -- By `IsLocalization.mem_map_algebraMap_iff`, `∃ c ∈ P.primeCompl, c * u ∈ span {a, b}`!
  obtain ⟨⟨z, c⟩, hcz⟩ := (IsLocalization.mem_map_algebraMap_iff P.primeCompl (Localization.AtPrime Q)).mp huQ
  dsimp only at hcz
  rw [hφ_alg] at hcz
  have heq : φ (c.1 * u) = φ z.1 := by
    rw [map_mul, mul_comm (φ c.1), hcz]
  obtain ⟨⟨d, hd⟩, hdeq⟩ := IsLocalization.exists_of_eq (M := P.primeCompl) heq
  have hdc_mem : d * c.1 ∈ P := by
    rw [SetLike.ext_iff.mp hx0, Submodule.mem_colon_singleton]
    change Ideal.Quotient.mk (span ({a, b} : Set R)) (d * c.1 * u) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, mul_assoc, hdeq]
    exact Ideal.mul_mem_left _ d z.2
  exact (P.primeCompl.mul_mem hd c.2) hdc_mem

/-- Exact dimension-height relation in `GeoJets5Alg = MvPolynomial (Fin 5) GeoField`:
    `(affineHilbertPolynomial P).natDegree + P.height.toNat = 5` for every prime ideal `P`. -/
theorem prime_natDegree_add_height_eq_five :
    ∀ (d : ℕ) (P : Ideal GeoJets5Alg) [P.IsPrime], P.height = d →
      (MvPolynomial.affineHilbertPolynomial P).natDegree + d = 5
  | 0, P, hP, hht => by
    have hPbot : P = ⊥ := Ideal.height_eq_zero_iff_eq_bot.mp hht
    rw [hPbot, MvPolynomial.natDegree_affineHilbertPolynomial_bot, Nat.card_fin]
  | d + 1, P, hP, hht => by
    obtain ⟨s, hs_last, hs_len⟩ := Ideal.exists_ltSeries_length_eq_height P
    have hlen : s.length = d + 1 := ENat.natCast_inj.mp (hs_len.trans hht)
    let Q : Ideal GeoJets5Alg := (s.eraseLast).last.asIdeal
    have hQprime : Q.IsPrime := (s.eraseLast).last.isPrime
    have hQltP : Q < P := by
      have hne : s.length ≠ 0 := by omega
      have hlast : s.last = ⟨P, hP⟩ := hs_last
      have hlt : (s.eraseLast).last < s.last := by
        change s ⟨s.length - 1, by omega⟩ < s ⟨s.length, Nat.lt_succ_self _⟩
        exact s.strictMono (by exact Fin.mk_lt_mk.mpr (by omega))
      rw [hlast] at hlt
      exact hlt
    have hQht_ge : (d : ℕ∞) ≤ Q.height := by
      have hord : Q.height = Order.height (⟨Q, hQprime⟩ : PrimeSpectrum GeoJets5Alg) :=
        PrimeSpectrum.height_eq_orderHeight ⟨Q, hQprime⟩
      rw [hord]
      have hlen' : (s.eraseLast).length = d := by
        simp [RelSeries.eraseLast_length, hlen]
      rw [← hlen']
      exact Order.length_le_height (p := s.eraseLast) (x := (s.eraseLast).last) le_rfl
    have hQht_le : Q.height ≤ d := by
      have hadd := Ideal.height_add_one_le_of_lt_of_isPrime hQltP
      rw [hht] at hadd
      have hne : Q.height ≠ ⊤ := fun ht => by
        rw [ht] at hadd; exact absurd hadd (by simp)
      rw [← ENat.natCast_toNat hne] at hadd ⊢
      have hnat : Q.height.toNat + 1 ≤ d + 1 := ENat.natCast_le_natCast.mp (by exact_mod_cast hadd)
      exact_mod_cast (by omega : Q.height.toNat ≤ d)
    have hQht : Q.height = d := le_antisymm hQht_le hQht_ge
    obtain ⟨g, hgP, hgQ⟩ := IsConcreteLE.exists_of_lt hQltP
    obtain ⟨E, hE, hEP⟩ := Ideal.exists_minimalPrimes_le
      (sup_le hQltP.le ((Ideal.span_singleton_le_iff_mem P).mpr hgP))
    have : E.IsPrime := hE.1.1
    have hQltE : Q < E := lt_of_le_of_ne (le_sup_left.trans hE.1.2) fun heq =>
      hgQ (heq ▸ hE.1.2 (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton g))))
    have hEht := Ideal.height_add_one_le_of_lt_of_isPrime hQltE
    rw [hQht] at hEht
    have hEP_eq : E = P := Ideal.eq_of_le_of_height_le E hEP (by rw [hht]; exact_mod_cast hEht)
    have hdrop := MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hgQ (hEP_eq ▸ hE)
    have hIH := prime_natDegree_add_height_eq_five d Q hQht
    omega

/-- Helper: every prime ideal of `GeoJets5Alg` has finite height (`≤ 5`). -/
theorem prime_height_ne_top_5D (P : Ideal GeoJets5Alg) [P.IsPrime] : P.height ≠ ⊤ := by
  have hord : P.height = Order.height (⟨P, inferInstance⟩ : PrimeSpectrum GeoJets5Alg) :=
    PrimeSpectrum.height_eq_orderHeight ⟨P, inferInstance⟩
  have hle : (P.height : WithBot ℕ∞) ≤ ringKrullDim GeoJets5Alg := by
    rw [hord]; exact Order.height_le_krullDim (a := (⟨P, inferInstance⟩ : PrimeSpectrum GeoJets5Alg))
  have hdim : ringKrullDim GeoJets5Alg = ((5 : ℕ) : WithBot ℕ∞) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite]; simp
  rw [hdim] at hle
  intro ht
  rw [ht] at hle
  exact ENat.top_ne_natCast 5 (le_antisymm (WithBot.coe_le_coe.mp hle) le_top)

/-- Convenient wrapper for `prime_natDegree_add_height_eq_five`. -/
theorem prime_natDegree_add_height_toNat_eq_five (P : Ideal GeoJets5Alg) [P.IsPrime] :
    (MvPolynomial.affineHilbertPolynomial P).natDegree + P.height.toNat = 5 :=
  prime_natDegree_add_height_eq_five P.height.toNat P (ENat.natCast_toNat (prime_height_ne_top_5D P)).symm

/-- Quad-cancellation in `R = Localization.AtPrime C` for any height-4 prime `C` in `GeoJets5Alg`. -/
theorem cancel_quad_5D {C : Ideal GeoJets5Alg} (hC : C.IsPrime) (hCht : C.height = 4)
    {a b c d x : Localization.AtPrime C}
    (hrad : (span ({a, b, c, d} : Set (Localization.AtPrime C))).radical =
      maximalIdeal (Localization.AtPrime C))
    (hx : d * x ∈ span ({a, b, c} : Set (Localization.AtPrime C))) :
    x ∈ span ({a, b, c} : Set (Localization.AtPrime C)) := by
  classical
  let R := Localization.AtPrime C
  have hh : (maximalIdeal R).height = 4 := by
    apply WithBot.coe_inj.mp
    rw [IsLocalRing.maximalIdeal_height_eq_ringKrullDim,
      IsLocalization.AtPrime.ringKrullDim_eq_height C R, hCht]
  have hcard_cd : (({c, d} : Finset R).card : ℕ∞) + 1 < (maximalIdeal R).height := by
    rw [hh]
    have hle2 : ({c, d} : Finset R).card ≤ 2 := Finset.card_le_two
    have hle3 : (({c, d} : Finset R).card + 1 : ℕ) < 4 := by omega
    exact_mod_cast hle3
  have hrad_pair : (span (insert a (insert b (({c, d} : Finset R) : Set R)))).radical = maximalIdeal R := by
    have hset : insert a (insert b (({c, d} : Finset R) : Set R)) = ({a, b, c, d} : Set R) := by simp
    rw [hset]
    exact hrad
  obtain ⟨ha, hb⟩ := parameter_pair' (a := a) (b := b) ({c, d} : Finset R) hrad_pair hcard_cd
  -- Show `c` is regular on `R / (a, b)`: if not, `c ∈ P` for some `P ∈ associatedPrimes R (R / (a, b))`!
  have hc_quot : IsSMulRegular (R ⧸ span ({a, b} : Set R)) c := by
    by_contra hnot
    have hmem_un : c ∈ ⋃ P ∈ associatedPrimes R (R ⧸ span ({a, b} : Set R)), (P : Set R) := by
      rw [biUnion_associatedPrimes_eq_compl_regular R (R ⧸ span ({a, b} : Set R))]
      exact hnot
    simp only [Set.mem_iUnion, SetLike.mem_coe] at hmem_un
    obtain ⟨P, hPass, hcP⟩ := hmem_un
    have hPprime : P.IsPrime := hPass.1
    have hPht2 : P.height ≤ 2 := unmixed_pair_atPrime hC hCht ha hb hPass
    obtain ⟨_, x0, hx0⟩ := isAssociatedPrime_iff.mp hPass
    have hab_le_P : span ({a, b} : Set R) ≤ P := by
      intro z hz
      rw [hx0, Submodule.mem_colon_singleton]
      obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective x0
      change Ideal.Quotient.mk (span ({a, b} : Set R)) (z * u) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right u _ hz)
    have hrad_Pd : (P ⊔ span ({d} : Set R)).radical = maximalIdeal R := by
      apply le_antisymm
      · exact (IsLocalRing.maximalIdeal.isMaximal R).isPrime.radical_le_iff.mpr
          (sup_le (IsLocalRing.le_maximalIdeal hPprime.ne_top)
            ((Ideal.span_singleton_le_iff_mem _).mpr (hrad ▸ Ideal.le_radical (subset_span (by simp)))))
      · rw [← hrad]
        apply Ideal.radical_mono
        apply Ideal.span_le.mpr
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact Ideal.mem_sup_left (hab_le_P (subset_span (by simp)))
        · exact Ideal.mem_sup_left (hab_le_P (subset_span (by simp)))
        · exact Ideal.mem_sup_left hcP
        · exact Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton z))
    let Q : Ideal GeoJets5Alg := P.comap (algebraMap GeoJets5Alg R)
    have hQprime : Q.IsPrime := hPprime.comap _
    have hQleC : Q ≤ C := fun g hg => by
      by_contra hgC
      exact hPprime.ne_top (Ideal.eq_top_of_isUnit_mem P hg
        (IsLocalization.map_units R (⟨g, hgC⟩ : C.primeCompl)))
    have hQP : Q.map (algebraMap GeoJets5Alg R) = P := map_comap_loc C.primeCompl R P
    have hQht : Q.height ≤ 2 := by
      have heq : Q.height = P.height := by
        rw [← hQP]
        exact (IsLocalization.height_map_of_disjoint C.primeCompl Q
          (Set.disjoint_left.mpr fun s hs hsQ => hs (hQleC hsQ))).symm
      exact heq ▸ hPht2
    -- Write `d = d_num / s_d` in `R = Localization.AtPrime C`; then `C ∈ (Q ⊔ span {d_num}).minimalPrimes`!
    obtain ⟨⟨d_num, s_d⟩, hds⟩ := IsLocalization.surj C.primeCompl d
    dsimp only at hds
    have hd_not_Q : d_num ∉ Q := by
      intro hdQ
      have hdP : d ∈ P := by
        have hmul : d * algebraMap GeoJets5Alg R s_d.1 ∈ P := by
          rw [hds]; exact hQP ▸ Ideal.mem_map_of_mem _ hdQ
        rcases hPprime.mem_or_mem hmul with h1 | h2
        · exact h1
        · exact absurd (Ideal.eq_top_of_isUnit_mem P h2 (IsLocalization.map_units R s_d)) hPprime.ne_top
      have hPmax : P = maximalIdeal R := by
        rw [← hrad_Pd, sup_eq_left.mpr ((Ideal.span_singleton_le_iff_mem P).mpr hdP)]
        exact hPprime.radical.symm
      rw [hPmax, hh] at hPht2
      exact absurd hPht2 (by decide)
    have hCminQd : C ∈ (Q ⊔ Ideal.span ({d_num} : Set GeoJets5Alg)).minimalPrimes := by
      have hd_in_C : d_num ∈ C := by
        have hd_m : d ∈ maximalIdeal R := hrad ▸ Ideal.le_radical (subset_span (by simp))
        have hmul : algebraMap GeoJets5Alg R d_num ∈ maximalIdeal R := by
          rw [← hds]; exact Ideal.mul_mem_right _ _ hd_m
        exact (IsLocalization.AtPrime.to_map_mem_maximal_iff R C d_num).mp hmul
      refine ⟨⟨hC, sup_le hQleC ((Ideal.span_singleton_le_iff_mem C).mpr hd_in_C)⟩, fun W hW hWC => ?_⟩
      have hWmap_p : (W.map (algebraMap GeoJets5Alg R)).IsPrime :=
        IsLocalization.isPrime_of_isPrime_disjoint C.primeCompl R W hW.1
          (Set.disjoint_left.mpr fun s hs hsW => hs (hWC hsW))
      have hPd_le_W : P ⊔ span ({d} : Set R) ≤ W.map (algebraMap GeoJets5Alg R) := by
        refine sup_le (hQP ▸ Ideal.map_mono (le_sup_left.trans hW.2)) ?_
        rw [Ideal.span_singleton_le_iff_mem]
        have hmul : d * algebraMap GeoJets5Alg R s_d.1 ∈ W.map (algebraMap GeoJets5Alg R) := by
          rw [hds]; exact Ideal.mem_map_of_mem _ (hW.2 (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton d_num))))
        have hu := IsLocalization.map_units R s_d
        have h2 := Ideal.mul_mem_right (↑hu.unit⁻¹ : R) _ hmul
        rwa [mul_assoc, hu.mul_val_inv, mul_one] at h2
      have hm_le_W : maximalIdeal R ≤ W.map (algebraMap GeoJets5Alg R) := by
        rw [← hrad_Pd]; exact hWmap_p.radical_le_iff.mpr hPd_le_W
      have hWcom := comap_map_of_isPrime_disjoint_loc C.primeCompl R hW.1
        (Set.disjoint_left.mpr fun s hs hsW => hs (hWC hsW))
      have hCleW : C ≤ W := by
        rw [← comap_maximalIdeal_atPrime C, ← hWcom]
        exact Ideal.comap_mono hm_le_W
      exact hCleW
    have hdrop := MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hd_not_Q hCminQd
    have hQdim := prime_natDegree_add_height_toNat_eq_five Q
    have hCdim := prime_natDegree_add_height_toNat_eq_five C
    have hQht_nat : Q.height.toNat ≤ 2 := by
      have hne : Q.height ≠ ⊤ := fun ht => absurd (ht ▸ hQht) (by decide)
      exact ENat.natCast_le_natCast.mp (ENat.natCast_toNat hne ▸ hQht)
    have h4 : (4 : ℕ∞).toNat = 4 := rfl
    rw [hCht, h4] at hCdim
    omega
  -- Convert `hc_quot` to `IsSMulRegular (QuotSMulTop b (QuotSMulTop a R)) c`!
  have e2 : (R ⧸ span ({a, b} : Set R)) ≃ₗ[R] QuotSMulTop b (QuotSMulTop a R) := by
    have hfirst : (Ideal.ofList [a, b] • (⊤ : Submodule R R)) = span ({a, b} : Set R) := by
      rw [Ideal.smul_eq_mul, Ideal.mul_top, Ideal.ofList_cons, Ideal.ofList_singleton, Ideal.span_insert]
    have hsecond : (Ideal.ofList [b] • (⊤ : Submodule R (QuotSMulTop a R))) = b • ⊤ := by
      rw [Ideal.ofList_singleton, Submodule.ideal_span_singleton_smul]
    have e' := Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner R a [b]
    rwa [hfirst, hsecond] at e'
  have hc : IsSMulRegular (QuotSMulTop b (QuotSMulTop a R)) c :=
    (e2.isSMulRegular_congr c).mp hc_quot
  -- Now get regular sequence of length 4 in `R = Localization.AtPrime C` and apply `regular_on_triple_quotient`!
  obtain ⟨rs, hlen, hmem, hreg⟩ :=
    exists_regular_seq_atPrime_mvPoly 1 5 K1_13_6.GeoField C (by rw [hCht]; decide)
  have hlen4 : rs.length = 4 := by rw [hlen, hCht]; rfl
  obtain ⟨r, hr, hregular⟩ := regular_on_triple_quotient ha hb hc rs hlen4 hmem hreg
  have hrad' : (span (insert d ({a, b, c} : Set R))).radical = maximalIdeal R := by
    have hset : insert d ({a, b, c} : Set R) = {a, b, c, d} := by
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hset]; exact hrad
  have hr' : r ∈ (span (insert d ({a, b, c} : Set R))).radical := hrad'.symm ▸ hr
  obtain ⟨k, hk⟩ := Ideal.mem_radical_iff.mp hr'
  rw [Ideal.span_insert] at hk
  obtain ⟨v, hv, w, hw, hsum⟩ := Submodule.mem_sup.mp hk
  obtain ⟨t, rfl⟩ := mem_span_singleton.mp hv
  apply mem_of_isSMulRegular_quotient_of_smul_mem (hregular.pow k)
  change r ^ k * x ∈ span ({a, b, c} : Set R)
  rw [← hsum, add_mul, mul_comm d t, mul_assoc]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hx) (Ideal.mul_mem_right _ _ hw)

private theorem remaining_zero' {R : Type*} [CommRing R] {n : ℕ} (g : Fin (n + 1) → R) :
    remainingIdeal g 0 = span (Set.range (Fin.tail g)) := by
  unfold remainingIdeal
  congr 1; ext z; simp [Set.mem_image, Set.mem_range, Fin.exists_fin_succ, Fin.tail]

private theorem reindex_remaining' {R ι : Type*} [CommRing R] (f : ι → R)
    (e : ι ≃ ι) (j : ι) : remainingIdeal (f ∘ e) j = remainingIdeal f (e j) := by
  unfold remainingIdeal
  congr 1; ext x
  constructor
  · rintro ⟨k, hk, rfl⟩; exact ⟨e k, fun he => hk (e.injective he), rfl⟩
  · rintro ⟨k, hk, rfl⟩; obtain ⟨l, rfl⟩ := e.surjective k
    exact ⟨l, fun he => hk (congrArg e he), rfl⟩

private theorem indexed_cancel' {R : Type*} [CommRing R] [IsLocalRing R] {n : ℕ}
    (h : ∀ (g : Fin (n + 1) → R), (span (Set.range g)).radical = maximalIdeal R →
      ∀ x, g 0 * x ∈ remainingIdeal g 0 → x ∈ remainingIdeal g 0)
    (f : Fin (n + 1) → R) (hf : (span (Set.range f)).radical = maximalIdeal R)
    (i : Fin (n + 1)) (x : R) (hx : f i * x ∈ remainingIdeal f i) :
    x ∈ remainingIdeal f i := by
  classical
  let e := Equiv.swap (0 : Fin (n + 1)) i
  have he : e 0 = i := Equiv.swap_apply_left _ _
  have hrem : remainingIdeal (f ∘ e) 0 = remainingIdeal f i := by rw [reindex_remaining', he]
  rw [← hrem] at hx ⊢
  exact h (f ∘ e) (by rw [EquivLike.range_comp]; exact hf) x (by simpa only [Function.comp_apply, he] using hx)

/-- **4-Generator Complete-Intersection Local Length Lower Bound in `GeoJets5Alg`:**
    For any height-4 minimal prime `C` of `Ideal.span (Set.range F)` (`F : Fin 4 → GeoJets5Alg`),
    if `F i ∈ m_C ^ (a i)` (`a i > 0`), then `∏ i, a i ≤ cycleLength (Ideal.span (Set.range F)) C`. -/
theorem local_length_4_5D {C : Ideal GeoJets5Alg} (hC : C.IsPrime) (hCht : C.height = 4)
    (F : Fin 4 → GeoJets5Alg) (a : Fin 4 → ℕ)
    (hmin : C ∈ (Ideal.span (Set.range F)).minimalPrimes)
    (ha : ∀ i, 0 < a i)
    (hv : ∀ i, algebraMap GeoJets5Alg (Localization.AtPrime C) (F i) ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime C) ^ (a i)) :
    ((∏ i, a i : ℕ) : ℕ∞) ≤ Koala6978.Jet4.AlgGeo.cycleLength (Ideal.span (Set.range F)) C := by
  classical
  let R := Localization.AtPrime C
  let m := maximalIdeal R
  let f : Fin 4 → R := fun i => algebraMap GeoJets5Alg R (F i)
  let I := Ideal.span (Set.range f)
  have hmap : (Ideal.span (Set.range F)).map (algebraMap GeoJets5Alg R) = I := by
    rw [Ideal.map_span, ← Set.range_comp]; rfl
  have hrad : I.radical = m := by
    rw [← hmap, IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes R C _ hmin]
    exact Localization.AtPrime.map_eq_maximalIdeal
  have hcancel (e : Fin 4 → ℕ) (he : ∀ j, 0 < e j) (i : Fin 4) (y : R)
      (hy : f i * y ∈ remainingIdeal (fun j => f j ^ e j) i) :
      y ∈ remainingIdeal (fun j => f j ^ e j) i := by
    let d (j : Fin 4) : ℕ := if j = i then 1 else e j
    let g (j : Fin 4) : R := f j ^ d j
    have hd (j : Fin 4) : 0 < d j := by by_cases hj : j = i <;> simp [d, hj, he j]
    have hg : (Ideal.span (Set.range g)).radical = m := (radical_span_powers f d hd).trans hrad
    have hgi : g i = f i := by simp [g, d]
    have hremain : remainingIdeal g i = remainingIdeal (fun j => f j ^ e j) i := by
      unfold remainingIdeal; congr 1
      exact Set.image_congr fun j hj => by simp [g, d, show j ≠ i from hj]
    rw [← hremain] at hy ⊢
    refine indexed_cancel' (n := 3) (fun g' hg' z hz => ?_) g hg i y (by simpa only [hgi] using hy)
    rw [remaining_zero'] at hz ⊢
    have hset3 : Set.range (Fin.tail g') = ({g' 1, g' 2, g' 3} : Set R) := by
      ext w
      constructor
      · rintro ⟨j, rfl⟩; fin_cases j <;> simp [Fin.tail]
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
    have hset4 : Set.range g' = ({g' 1, g' 2, g' 3, g' 0} : Set R) := by
      ext w
      constructor
      · rintro ⟨j, rfl⟩; fin_cases j <;> simp
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
        · exact ⟨0, rfl⟩
    rw [hset3] at hz ⊢
    rw [hset4] at hg'
    exact cancel_quad_5D hC hCht hg' hz
  let M := ∏ i, a i
  let b (i : Fin 4) := ∏ j ∈ Finset.univ.erase i, a j
  have hb (i : Fin 4) : 0 < b i := Finset.prod_pos fun j _ => ha j
  have hab (i : Fin 4) : b i * a i = M := Finset.prod_erase_mul Finset.univ a (Finset.mem_univ i)
  let g (i : Fin 4) := f i ^ b i
  have hcontain : Ideal.span (Set.range g) ≤ m ^ M := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change f i ^ b i ∈ m ^ M
    have hp := Ideal.pow_mem_pow (hv i) (b i)
    rw [← pow_mul, mul_comm (a i) (b i), hab i] at hp
    exact hp
  have hlength := colength_ge_of_growth_4 m g hcontain
    (fun t ht => length_maximalIdeal_pow_ge_5D hC hCht ht)
  have hscale := power_colength f b hb hcancel
  change (↑(M ^ 4) : ℕ∞) ≤ colength (Ideal.span (Set.range g)) at hlength
  rw [hscale] at hlength
  have hprod : (∏ i, b i) * M = M ^ 4 := by
    change (∏ i, b i) * (∏ i, a i) = M ^ 4
    rw [← Finset.prod_mul_distrib]
    simp only [hab, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hbprod : 0 < ∏ i, b i := Finset.prod_pos fun i _ => hb i
  have hb0 : (↑(∏ i, b i) : ℕ∞) ≠ 0 := by exact_mod_cast hbprod.ne'
  rw [← hprod, ENat.natCast_mul] at hlength
  have hbound := (ENat.mul_le_mul_left_iff hb0 (ENat.natCast_ne_top _)).mp hlength
  unfold Koala6978.Jet4.AlgGeo.cycleLength
  change (M : ℕ∞) ≤ colength ((Ideal.span (Set.range F)).map (algebraMap GeoJets5Alg R))
  rw [hmap]
  exact hbound

/-- **3-Generator Complete-Intersection Local Length Lower Bound in `GeoJets5Alg`:**
    Same for any height-3 minimal prime `S` of `Ideal.span (Set.range F)` (`F : Fin 3 → GeoJets5Alg`). -/
theorem local_length_3_5D {S : Ideal GeoJets5Alg} (hS : S.IsPrime) (hSht : S.height = 3)
    (F : Fin 3 → GeoJets5Alg) (a : Fin 3 → ℕ)
    (hmin : S ∈ (Ideal.span (Set.range F)).minimalPrimes)
    (ha : ∀ i, 0 < a i)
    (hv : ∀ i, algebraMap GeoJets5Alg (Localization.AtPrime S) (F i) ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime S) ^ (a i)) :
    ((∏ i, a i : ℕ) : ℕ∞) ≤ Koala6978.Jet4.AlgGeo.cycleLength (Ideal.span (Set.range F)) S := by
  classical
  let R := Localization.AtPrime S
  let m := maximalIdeal R
  let f : Fin 3 → R := fun i => algebraMap GeoJets5Alg R (F i)
  let I := Ideal.span (Set.range f)
  have hmap : (Ideal.span (Set.range F)).map (algebraMap GeoJets5Alg R) = I := by
    rw [Ideal.map_span, ← Set.range_comp]; rfl
  have hrad : I.radical = m := by
    rw [← hmap, IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes R S _ hmin]
    exact Localization.AtPrime.map_eq_maximalIdeal
  have hh : m.height = 3 := by
    apply WithBot.coe_inj.mp
    rw [IsLocalRing.maximalIdeal_height_eq_ringKrullDim,
      IsLocalization.AtPrime.ringKrullDim_eq_height S R, hSht]
  have href : ∃ rs : List R, rs.length = 3 ∧ (∀ z ∈ rs, z ∈ m) ∧ IsRegular R rs := by
    obtain ⟨rs, hlen, hmem, hreg⟩ :=
      exists_regular_seq_atPrime_mvPoly 2 5 K1_13_6.GeoField S (by rw [hSht]; decide)
    exact ⟨rs, by rw [hlen, hSht]; rfl, hmem, hreg⟩
  have hcancel (e : Fin 3 → ℕ) (he : ∀ j, 0 < e j) (i : Fin 3) (y : R)
      (hy : f i * y ∈ remainingIdeal (fun j => f j ^ e j) i) :
      y ∈ remainingIdeal (fun j => f j ^ e j) i := by
    let d (j : Fin 3) : ℕ := if j = i then 1 else e j
    let g (j : Fin 3) : R := f j ^ d j
    have hd (j : Fin 3) : 0 < d j := by by_cases hj : j = i <;> simp [d, hj, he j]
    have hg : (Ideal.span (Set.range g)).radical = m := (radical_span_powers f d hd).trans hrad
    have hgi : g i = f i := by simp [g, d]
    have hremain : remainingIdeal g i = remainingIdeal (fun j => f j ^ e j) i := by
      unfold remainingIdeal; congr 1
      exact Set.image_congr fun j hj => by simp [g, d, show j ≠ i from hj]
    rw [← hremain] at hy ⊢
    refine indexed_cancel' (n := 2) (fun g' hg' z hz => ?_) g hg i y (by simpa only [hgi] using hy)
    rw [remaining_zero'] at hz ⊢
    have hset2 : Set.range (Fin.tail g') = ({g' 1, g' 2} : Set R) := by
      ext w
      constructor
      · rintro ⟨j, rfl⟩; fin_cases j <;> simp [Fin.tail]
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    have hset3 : Set.range g' = ({g' 1, g' 2, g' 0} : Set R) := by
      ext w
      constructor
      · rintro ⟨j, rfl⟩; fin_cases j <;> simp
      · rintro (rfl | rfl | rfl)
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨0, rfl⟩
    rw [hset2] at hz ⊢
    rw [hset3] at hg'
    exact cancel_triple_gen hh hg' href hz
  let M := ∏ i, a i
  let b (i : Fin 3) := ∏ j ∈ Finset.univ.erase i, a j
  have hb (i : Fin 3) : 0 < b i := Finset.prod_pos fun j _ => ha j
  have hab (i : Fin 3) : b i * a i = M := Finset.prod_erase_mul Finset.univ a (Finset.mem_univ i)
  let g (i : Fin 3) := f i ^ b i
  have hcontain : Ideal.span (Set.range g) ≤ m ^ M := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change f i ^ b i ∈ m ^ M
    have hp := Ideal.pow_mem_pow (hv i) (b i)
    rw [← pow_mul, mul_comm (a i) (b i), hab i] at hp
    exact hp
  have hlength := colength_ge_of_growth (Or.inr rfl) m g hcontain
    (fun t ht => length_maximalIdeal_pow_ge_5D hS hSht ht)
  have hscale := power_colength f b hb hcancel
  change (↑(M ^ 3) : ℕ∞) ≤ colength (Ideal.span (Set.range g)) at hlength
  rw [hscale] at hlength
  have hprod : (∏ i, b i) * M = M ^ 3 := by
    change (∏ i, b i) * (∏ i, a i) = M ^ 3
    rw [← Finset.prod_mul_distrib]
    simp only [hab, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hbprod : 0 < ∏ i, b i := Finset.prod_pos fun i _ => hb i
  have hb0 : (↑(∏ i, b i) : ℕ∞) ≠ 0 := by exact_mod_cast hbprod.ne'
  rw [← hprod, ENat.natCast_mul] at hlength
  have hbound := (ENat.mul_le_mul_left_iff hb0 (ENat.natCast_ne_top _)).mp hlength
  unfold Koala6978.Jet4.AlgGeo.cycleLength
  change (M : ℕ∞) ≤ colength ((Ideal.span (Set.range F)).map (algebraMap GeoJets5Alg R))
  rw [hmap]
  exact hbound

end
end CancelAndLength

/-! ## Section 3: Filtered Multi-Step Bézout (`filterMinimalPrimes`, `hilbert_nzd_cut`, `exists_avoiding_alg5`) -/

section FilteredBezout5D

noncomputable section

open Ideal MvPolynomial Finset Filter
open K1_13_6
open Koala6978.Jet4 Koala6978.Jet4.AlgGeo
open scoped BigOperators Pointwise

/-- Prime avoidance for a `GeoField`-subspace `V` avoiding finitely many ideals `P ∈ bad`. -/
theorem exists_avoiding_alg5 (V : Submodule K1_13_6.GeoField GeoJets5Alg)
    (bad : Finset (Ideal GeoJets5Alg))
    (hw : ∀ P ∈ bad, ∃ Q ∈ V, Q ∉ P) :
    ∃ Q ∈ V, ∀ P ∈ bad, Q ∉ P := by
  let W (P : bad) : Submodule K1_13_6.GeoField V :=
    (P.1.restrictScalars K1_13_6.GeoField).comap V.subtype
  have hW (P : bad) : W P ≠ ⊤ := by
    obtain ⟨Q, hQV, hQP⟩ := hw P.1 P.2
    intro h
    apply hQP
    have : (⟨Q, hQV⟩ : V) ∈ W P := by rw [h]; trivial
    exact this
  obtain ⟨Q, hQ⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (ι := bad) (K := K1_13_6.GeoField) (M := V) W hW
  exact ⟨Q.1, Q.2, fun P hP => hQ ⟨P, hP⟩⟩

/-- Intersection of the `P`-primary components of `I` over a subset `good` of primes. -/
def filterMinimalPrimes (I : Ideal GeoJets5Alg) (good : Finset (Ideal GeoJets5Alg)) :
    Ideal GeoJets5Alg :=
  ⨅ P ∈ good, ⨅ (_ : P.IsPrime),
    (I.map (algebraMap GeoJets5Alg (Localization.AtPrime P))).comap
      (algebraMap GeoJets5Alg (Localization.AtPrime P))

theorem le_filterMinimalPrimes (I : Ideal GeoJets5Alg) (good : Finset (Ideal GeoJets5Alg)) :
    I ≤ filterMinimalPrimes I good := by
  intro x hx
  simp only [filterMinimalPrimes, Ideal.mem_iInf, Ideal.mem_comap]
  intro P _ _
  exact Ideal.mem_map_of_mem _ hx

/-- Any `Q` avoiding every `P ∈ good` is a non-zero-divisor modulo `filterMinimalPrimes I good`. -/
theorem colon_filterMinimalPrimes_eq_self {I : Ideal GeoJets5Alg}
    {good : Finset (Ideal GeoJets5Alg)} {Q : GeoJets5Alg}
    (havoid : ∀ P ∈ good, Q ∉ P) :
    (filterMinimalPrimes I good).colon {Q} = filterMinimalPrimes I good := by
  apply le_antisymm _ Ideal.le_colon
  intro x hx
  rw [Submodule.mem_colon_singleton] at hx
  simp only [filterMinimalPrimes, Ideal.mem_iInf, Ideal.mem_comap] at hx ⊢
  intro P hP hPprime
  have hQnot : Q ∉ P := havoid P hP
  have hQx := hx P hP hPprime
  rw [smul_eq_mul, map_mul] at hQx
  have hu : IsUnit (algebraMap GeoJets5Alg (Localization.AtPrime P) Q) :=
    IsLocalization.map_units (Localization.AtPrime P) (⟨Q, hQnot⟩ : P.primeCompl)
  have h2 := Ideal.mul_mem_right (↑hu.unit⁻¹ : Localization.AtPrime P) _ hQx
  rw [mul_assoc, hu.mul_val_inv, mul_one] at h2
  exact h2

/-- Monotonicity of `affineHilbertFunction` under `I ≤ J`. -/
theorem affineHilbertFunction_le_of_le' {I J : Ideal GeoJets5Alg} (hle : I ≤ J) (N : ℕ) :
    MvPolynomial.affineHilbertFunction J N ≤ MvPolynomial.affineHilbertFunction I N := by
  let q := Ideal.Quotient.factorₐ K1_13_6.GeoField hle
  let cut : MvPolynomial.quotientDegreeLE I N →ₗ[K1_13_6.GeoField]
      MvPolynomial.quotientDegreeLE J N :=
    (q.toLinearMap.domRestrict _).codRestrict _ fun y => by
      obtain ⟨p, hp, hpy⟩ := MvPolynomial.mem_quotientDegreeLE.mp y.property
      change q y.val ∈ _
      rw [← hpy]
      exact MvPolynomial.mk_mem_quotientDegreeLE hp
  have hsurj : Function.Surjective cut := by
    intro y
    obtain ⟨p, hp, hpy⟩ := MvPolynomial.mem_quotientDegreeLE.mp y.property
    exact ⟨⟨Ideal.Quotient.mk I p, MvPolynomial.mk_mem_quotientDegreeLE hp⟩, Subtype.ext hpy⟩
  have hr := LinearMap.finrank_range_le cut
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hr
  exact hr

/-- Monotonicity of leading coefficient of `affineHilbertPolynomial` under `I ≤ J`. -/
theorem hilbert_le_of_ideal_le {I J : Ideal GeoJets5Alg} (hle : I ≤ J) {d : ℕ}
    (hI : (MvPolynomial.affineHilbertPolynomial I).natDegree ≤ d) :
    (MvPolynomial.affineHilbertPolynomial J).natDegree ≤ d ∧
      (MvPolynomial.affineHilbertPolynomial J).coeff d ≤
        (MvPolynomial.affineHilbertPolynomial I).coeff d := by
  have hJ : (MvPolynomial.affineHilbertPolynomial J).natDegree ≤ d :=
    (MvPolynomial.natDegree_affineHilbertPolynomial_le_of_le hle).trans hI
  refine ⟨hJ, ?_⟩
  refine Polynomial.coeff_le_of_natDegree_le_of_eventually_eval_natCast_le hJ hI ?_
  filter_upwards [MvPolynomial.eventually_eval_affineHilbertPolynomial J,
    MvPolynomial.eventually_eval_affineHilbertPolynomial I] with N h1 h2
  rw [h1, h2]
  exact_mod_cast affineHilbertFunction_le_of_le' hle N

/-- Short-exact-sequence Hilbert function bound for any ideal `I` and polynomial `g`. -/
private theorem hilbert_step_any' (I : Ideal GeoJets5Alg) (g : GeoJets5Alg) (N : ℕ)
    (hN : g.totalDegree ≤ N) :
    MvPolynomial.affineHilbertFunction (I ⊔ Ideal.span {g}) N +
      MvPolynomial.affineHilbertFunction (I.colon {g}) (N - g.totalDegree) ≤
    MvPolynomial.affineHilbertFunction I N := by
  let J := I ⊔ Ideal.span {g}
  let A := I.colon {g}
  let q := Ideal.Quotient.factorₐ K1_13_6.GeoField (show I ≤ J from le_sup_left)
  let cut : MvPolynomial.quotientDegreeLE I N →ₗ[K1_13_6.GeoField]
      MvPolynomial.quotientDegreeLE J N :=
    (q.toLinearMap.domRestrict _).codRestrict _ fun y => by
      obtain ⟨p, hp, hpy⟩ := MvPolynomial.mem_quotientDegreeLE.mp y.property
      change q y.val ∈ _
      rw [← hpy]
      exact MvPolynomial.mk_mem_quotientDegreeLE hp
  have hcut : Function.Surjective cut := by
    intro y
    obtain ⟨p, hp, hpy⟩ := MvPolynomial.mem_quotientDegreeLE.mp y.property
    exact ⟨⟨Ideal.Quotient.mk I p, MvPolynomial.mk_mem_quotientDegreeLE hp⟩, Subtype.ext hpy⟩
  let mul := (K1_13_6_3_6.quotientMul I g).restrictScalars K1_13_6.GeoField
  let emb : MvPolynomial.quotientDegreeLE A (N - g.totalDegree) →ₗ[K1_13_6.GeoField]
      MvPolynomial.quotientDegreeLE I N :=
    (mul.domRestrict _).codRestrict _ fun y => by
      obtain ⟨p, hp, hpy⟩ := MvPolynomial.mem_quotientDegreeLE.mp y.property
      change K1_13_6_3_6.quotientMul I g y.val ∈ _
      rw [← hpy, K1_13_6_3_6.quotientMul_mk]
      exact MvPolynomial.mk_mem_quotientDegreeLE ((MvPolynomial.totalDegree_mul p g).trans (by omega))
  have hemb (y : MvPolynomial.quotientDegreeLE A (N - g.totalDegree)) :
      emb y ∈ LinearMap.ker cut := by
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    change q (K1_13_6_3_6.quotientMul I g y.val) = 0
    have hex := LinearMap.exact_iff.mp (K1_13_6_3_6.quotientMul_exact I g)
    have hm : K1_13_6_3_6.quotientMul I g y.val ∈ LinearMap.range (K1_13_6_3_6.quotientMul I g) :=
      LinearMap.mem_range_self _ _
    rw [← hex] at hm
    exact hm
  have hinj : Function.Injective (emb.codRestrict (LinearMap.ker cut) hemb) := by
    intro x y he
    exact Subtype.ext (K1_13_6_3_6.quotientMul_injective I g (congrArg (fun z => z.val.val) he))
  have hker := LinearMap.finrank_le_finrank_of_injective hinj
  have hrank := cut.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hcut, finrank_top] at hrank
  change MvPolynomial.affineHilbertFunction J N +
      MvPolynomial.affineHilbertFunction A (N - g.totalDegree) ≤ _
  unfold MvPolynomial.affineHilbertFunction
  omega

/-- **Non-Zero-Divisor Hilbert Cut (`dim d → d - 1` for ANY ideal `J`):**
    If `(affineHilbertPolynomial J).natDegree ≤ d` (`1 ≤ d`) and `J.colon {Q} = J`, then
    `(affineHilbertPolynomial (J ⊔ span {Q})).natDegree ≤ d - 1` and
    `coeff (d - 1) ≤ deg(Q) * d * coeff d`. -/
theorem hilbert_nzd_cut {J : Ideal GeoJets5Alg} {d : ℕ} (hd : 1 ≤ d)
    (hJ : (MvPolynomial.affineHilbertPolynomial J).natDegree ≤ d)
    {Q : GeoJets5Alg} (hnzd : J.colon {Q} = J) :
    (MvPolynomial.affineHilbertPolynomial (J ⊔ Ideal.span {Q})).natDegree ≤ d - 1 ∧
      (MvPolynomial.affineHilbertPolynomial (J ⊔ Ideal.span {Q})).coeff (d - 1) ≤
        (Q.totalDegree : ℚ) * (d : ℚ) * (MvPolynomial.affineHilbertPolynomial J).coeff d := by
  let b := Q.totalDegree
  let P_J := MvPolynomial.affineHilbertPolynomial J
  let P_cut := MvPolynomial.affineHilbertPolynomial (J ⊔ Ideal.span {Q})
  let D : Polynomial ℚ := P_J - Polynomial.taylor (-(b : ℚ)) P_J
  have hev : ∀ᶠ N : ℕ in atTop, P_cut.eval (N : ℚ) ≤ D.eval (N : ℚ) := by
    obtain ⟨N₀, h₀⟩ := MvPolynomial.exists_eval_affineHilbertPolynomial J
    filter_upwards [MvPolynomial.eventually_eval_affineHilbertPolynomial (J ⊔ Ideal.span {Q}),
      MvPolynomial.eventually_eval_affineHilbertPolynomial J,
      eventually_ge_atTop (N₀ + b)] with N hcut hJev hN
    have hstep : MvPolynomial.affineHilbertFunction (J ⊔ Ideal.span {Q}) N +
        MvPolynomial.affineHilbertFunction J (N - b) ≤
        MvPolynomial.affineHilbertFunction J N := by
      have hsub := hilbert_step_any' J Q N (by omega)
      rwa [hnzd] at hsub
    have hNb : P_J.eval ((N - b : ℕ) : ℚ) = (MvPolynomial.affineHilbertFunction J (N - b) : ℚ) :=
      h₀ (N - b) (by omega)
    have htay : (Polynomial.taylor (-(b : ℚ)) P_J).eval (N : ℚ) = P_J.eval ((N - b : ℕ) : ℚ) := by
      rw [Polynomial.taylor_eval, Nat.cast_sub (by omega)]
      ring_nf
    rw [hcut, Polynomial.eval_sub, hJev, htay, hNb]
    have hq : (MvPolynomial.affineHilbertFunction (J ⊔ Ideal.span {Q}) N : ℚ) +
        (MvPolynomial.affineHilbertFunction J (N - b) : ℚ) ≤
        (MvPolynomial.affineHilbertFunction J N : ℚ) := by exact_mod_cast hstep
    linarith
  -- Compute degree and `(d-1)`-coefficient of `D = P_J - taylor (-b) P_J` using `taylor_coeff` + `hasseDeriv`!
  have htay_coeff_eq (k : ℕ) :
      (Polynomial.taylor (-(b : ℚ)) P_J).coeff k =
        ∑ i ∈ Finset.range (d + 1), (i.choose k : ℚ) * P_J.coeff i * (-(b : ℚ)) ^ (i - k) := by
    rw [Polynomial.taylor_coeff, Polynomial.hasseDeriv_apply]
    change Polynomial.evalRingHom (-(b : ℚ)) (∑ i ∈ P_J.support, _) = _
    rw [map_sum]
    have hsub : P_J.support ⊆ Finset.range (d + 1) := by
      intro i hi
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Polynomial.le_natDegree_of_mem_supp i hi).trans hJ))
    rw [Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun i _ => ?_
      change Polynomial.eval (-(b : ℚ)) _ = _
      simp [Polynomial.eval_monomial]
    · intro i _ hi
      have hc0 : P_J.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
      simp [hc0]
  have hD_deg : D.natDegree ≤ d - 1 := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    by_cases hkd : k = d
    · rw [hkd, Polynomial.coeff_sub, htay_coeff_eq d]
      rw [Finset.sum_eq_single d]
      · simp
      · intro i hi hne
        have hlt : i < d := by have := Finset.mem_range.mp hi; omega
        rw [Nat.choose_eq_zero_of_lt hlt]; simp
      · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_self d))).elim
    · have hgt : d < k := by omega
      rw [Polynomial.coeff_sub, Polynomial.coeff_eq_zero_of_natDegree_lt (hJ.trans_lt hgt),
        Polynomial.coeff_eq_zero_of_natDegree_lt ((by rwa [Polynomial.natDegree_taylor] :
          (Polynomial.taylor (-(b : ℚ)) P_J).natDegree ≤ d).trans_lt hgt), sub_self]
  have hD_coeff : D.coeff (d - 1) = (b : ℚ) * (d : ℚ) * P_J.coeff d := by
    rw [Polynomial.coeff_sub, htay_coeff_eq (d - 1)]
    have hsum : ∑ i ∈ Finset.range (d + 1),
        (i.choose (d - 1) : ℚ) * P_J.coeff i * (-(b : ℚ)) ^ (i - (d - 1)) =
        P_J.coeff (d - 1) - (b : ℚ) * (d : ℚ) * P_J.coeff d := by
      rw [Finset.sum_range_succ, Finset.sum_eq_single (d - 1)]
      · have hsub1 : d - (d - 1) = 1 := by omega
        have hch : d.choose (d - 1) = d := by
          rw [Nat.choose_symm (by omega), Nat.choose_one_right]
        rw [Nat.choose_self, Nat.sub_self, pow_zero, hsub1, pow_one, hch]
        push_cast; ring
      · intro i hi hne
        have hlt : i < d - 1 := by have := Finset.mem_range.mp hi; omega
        rw [Nat.choose_eq_zero_of_lt hlt]; simp
      · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
    linarith
  have hcut_deg : P_cut.natDegree ≤ d - 1 := by
    by_contra! hgt
    have hne_top : J ⊔ Ideal.span {Q} ≠ ⊤ := by
      intro htop
      have h0 : P_cut = 0 := by simp [P_cut, htop]
      rw [h0, Polynomial.natDegree_zero] at hgt
      omega
    have hlc : 0 < P_cut.leadingCoeff := MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos hne_top
    have hle_c := Polynomial.coeff_le_of_natDegree_le_of_eventually_eval_natCast_le le_rfl
      (hD_deg.trans hgt.le) hev
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hD_deg.trans_lt hgt)] at hle_c
    exact (not_le_of_gt hlc) hle_c
  refine ⟨hcut_deg, ?_⟩
  rw [← hD_coeff]
  exact Polynomial.coeff_le_of_natDegree_le_of_eventually_eval_natCast_le hcut_deg hD_deg hev

/-- **Multi-Step Filtered 4-Cut 5D Bézout Budget (`F → I₁ → J₁ → I₂ → J₂ → I₃`):**
    Combines 3 proper cuts (`Q₁`, `Q₂`, `Q₃`) with minimal-prime filtering (`J₁`, `J₂`),
    yielding `∑ C ∈ I₃.minimalPrimesFinset, cycleWeight I₃ C * (affineHilbertPolynomial C).coeff 1 ≤
    F.totalDegree * Q₁.totalDegree * Q₂.totalDegree * Q₃.totalDegree`. -/
theorem bezout_4cut_filtered {F : GeoJets5Alg} (hFirr : Irreducible F)
    {Q₁ Q₂ Q₃ : GeoJets5Alg}
    (hQ₁ : Q₁ ∉ Ideal.span ({F} : Set GeoJets5Alg))
    (V_good : Finset (Ideal GeoJets5Alg))
    (hQ₂ : ∀ V ∈ V_good, Q₂ ∉ V)
    (S_good : Finset (Ideal GeoJets5Alg))
    (hQ₃ : ∀ S ∈ S_good, Q₃ ∉ S) :
    let I₁ := Ideal.span ({F} : Set GeoJets5Alg) ⊔ Ideal.span {Q₁}
    let J₁ := filterMinimalPrimes I₁ V_good
    let I₂ := J₁ ⊔ Ideal.span {Q₂}
    let J₂ := filterMinimalPrimes I₂ S_good
    let I₃ := J₂ ⊔ Ideal.span {Q₃}
    (MvPolynomial.affineHilbertPolynomial I₃).natDegree ≤ 1 ∧
      (∑ C ∈ I₃.minimalPrimesFinset,
        (Koala6978.Jet4.AlgGeo.cycleWeight I₃ C : ℚ) *
          (MvPolynomial.affineHilbertPolynomial C).coeff 1) ≤
      (F.totalDegree : ℚ) * (Q₁.totalDegree : ℚ) * (Q₂.totalDegree : ℚ) * (Q₃.totalDegree : ℚ) := by
  intro I₁ J₁ I₂ J₂ I₃
  have hFprime : Prime F := UniqueFactorizationMonoid.irreducible_iff_prime.mp hFirr
  have hPprime : (Ideal.span ({F} : Set GeoJets5Alg)).IsPrime :=
    (Ideal.span_singleton_prime hFirr.ne_zero).mpr hFprime
  -- Step 0: `(F)` has `natDegree ≤ 4` and `4! * coeff 4 ≤ F.totalDegree`!
  have hF0_not : F ∉ (⊥ : Ideal GeoJets5Alg) := fun h => hFirr.ne_zero (Ideal.mem_bot.mp h)
  have hbot_nzd : (⊥ : Ideal GeoJets5Alg).colon {F} = ⊥ := by
    apply le_antisymm _ Ideal.le_colon
    intro x hx
    rw [Submodule.mem_colon_singleton, smul_eq_mul, Ideal.mem_bot, mul_eq_zero] at hx
    rcases hx with rfl | h0
    · exact Ideal.mem_bot.mpr rfl
    · exact (hFirr.ne_zero h0).elim
  have hbot_hp : (MvPolynomial.affineHilbertPolynomial (⊥ : Ideal GeoJets5Alg)).natDegree ≤ 5 ∧
      (MvPolynomial.affineHilbertPolynomial (⊥ : Ideal GeoJets5Alg)).coeff 5 = 1 / 120 := by
    have hdeg5 : (MvPolynomial.affineHilbertPolynomial (⊥ : Ideal GeoJets5Alg)).natDegree = 5 := by
      rw [MvPolynomial.natDegree_affineHilbertPolynomial_bot, Nat.card_fin]
    have hdeg1 : MvPolynomial.affineDegree (⊥ : Ideal GeoJets5Alg) = 1 := MvPolynomial.affineDegree_bot
    rw [MvPolynomial.affineDegree, hdeg5, Polynomial.leadingCoeff, hdeg5] at hdeg1
    refine ⟨hdeg5.le, ?_⟩
    have hfac : ((Nat.factorial 5 : ℕ) : ℚ) = 120 := by norm_num
    rw [hfac] at hdeg1
    linarith
  have hI0 := hilbert_nzd_cut (by decide : 1 ≤ 5) hbot_hp.1 hbot_nzd
  rw [bot_sup_eq] at hI0
  have hI0_deg : (MvPolynomial.affineHilbertPolynomial (Ideal.span ({F} : Set GeoJets5Alg))).natDegree ≤ 4 :=
    hI0.1
  have hI0_c4 : (MvPolynomial.affineHilbertPolynomial (Ideal.span ({F} : Set GeoJets5Alg))).coeff 4 ≤
      (F.totalDegree : ℚ) / 24 := by
    have h := hI0.2
    rw [hbot_hp.2] at h
    linarith
  -- Step 1: cut by `Q₁`
  have hI0_nzd : (Ideal.span ({F} : Set GeoJets5Alg)).colon {Q₁} = Ideal.span ({F} : Set GeoJets5Alg) := by
    apply le_antisymm _ Ideal.le_colon
    intro x hx
    rw [Submodule.mem_colon_singleton, smul_eq_mul] at hx
    exact (hPprime.mem_or_mem hx).resolve_right hQ₁
  have hI1 := hilbert_nzd_cut (by decide : 1 ≤ 4) hI0_deg hI0_nzd
  have hJ1 := hilbert_le_of_ideal_le (le_filterMinimalPrimes I₁ V_good) hI1.1
  -- Step 2: cut by `Q₂`
  have hJ1_nzd := colon_filterMinimalPrimes_eq_self (I := I₁) hQ₂
  have hI2 := hilbert_nzd_cut (by decide : 1 ≤ 3) hJ1.1 hJ1_nzd
  have hJ2 := hilbert_le_of_ideal_le (le_filterMinimalPrimes I₂ S_good) hI2.1
  -- Step 3: cut by `Q₃`
  have hJ2_nzd := colon_filterMinimalPrimes_eq_self (I := I₂) hQ₃
  have hI3 := hilbert_nzd_cut (by decide : 1 ≤ 2) hJ2.1 hJ2_nzd
  have hbud := (Koala6978.Jet4.AlgGeo.coefficient_budget_any 1 I₃ hI3.1).2
  refine ⟨hI3.1, ?_⟩
  have h1 : (MvPolynomial.affineHilbertPolynomial I₁).coeff 3 ≤
      (Q₁.totalDegree : ℚ) * 4 * ((F.totalDegree : ℚ) / 24) :=
    hI1.2.trans (mul_le_mul_of_nonneg_left hI0_c4 (by positivity))
  have h2 : (MvPolynomial.affineHilbertPolynomial I₂).coeff 2 ≤
      (Q₂.totalDegree : ℚ) * 3 * ((Q₁.totalDegree : ℚ) * 4 * ((F.totalDegree : ℚ) / 24)) :=
    hI2.2.trans (mul_le_mul_of_nonneg_left (hJ1.2.trans h1) (by positivity))
  have h3 : (MvPolynomial.affineHilbertPolynomial I₃).coeff 1 ≤
      (Q₃.totalDegree : ℚ) * 2 *
        ((Q₂.totalDegree : ℚ) * 3 * ((Q₁.totalDegree : ℚ) * 4 * ((F.totalDegree : ℚ) / 24))) :=
    hI3.2.trans (mul_le_mul_of_nonneg_left (hJ2.2.trans h2) (by positivity))
  calc
    ∑ C ∈ I₃.minimalPrimesFinset,
        (Koala6978.Jet4.AlgGeo.cycleWeight I₃ C : ℚ) *
          (MvPolynomial.affineHilbertPolynomial C).coeff 1
      ≤ (MvPolynomial.affineHilbertPolynomial I₃).coeff 1 := hbud
    _ ≤ (Q₃.totalDegree : ℚ) * 2 *
          ((Q₂.totalDegree : ℚ) * 3 * ((Q₁.totalDegree : ℚ) * 4 * ((F.totalDegree : ℚ) / 24))) := h3
    _ = (F.totalDegree : ℚ) * (Q₁.totalDegree : ℚ) * (Q₂.totalDegree : ℚ) * (Q₃.totalDegree : ℚ) := by
        ring

end
end FilteredBezout5D

/-! ## Section 4: 0D Point Counting & 1D Curve Taylor Chart Bound in `GeoJets5Alg` -/

section CurveTaylorAlg5

noncomputable section

open Polynomial MvPolynomial Finset
open K1 K1_13 K1_13_6
open Koala6978.Jet4 Koala6978.Jet4.AlgGeo
open scoped BigOperators Pointwise

theorem jetPoint5Alg_injOn {w Γ s} (hm : Messages6978 w Γ s) :
    Set.InjOn (fun γ => jetPoint5Alg (K1_13.extend (s γ))) (Γ : Set K1.K) := by
  intro γ₁ hγ₁ γ₂ hγ₂ heq
  have h0 : jetPoint5Alg (K1_13.extend (s γ₁)) 0 = jetPoint5Alg (K1_13.extend (s γ₂)) 0 :=
    congrFun heq 0
  have h1 : K1_13.extend (s γ₁) = K1_13.extend (s γ₂) := by
    have h2 : polyToGeneric (K1_13.extend (s γ₁)) = polyToGeneric (K1_13.extend (s γ₂)) :=
      genericToAlg_injective (by simpa [jetPoint5Alg, jetPoint5, K1_13.jet] using h0)
    exact polyToGeneric_injective h2
  exact hm.distinct hγ₁ hγ₂ (Polynomial.map_injective K1_13.embed K1_13.embed.injective h1)

/-- 0D point counting bound in `GeoJets5Alg`: if `P` is a prime of dimension `≤ 1` and `Q ∉ P`,
    then `|Γ|` on `zeroLocus GeoField (P ⊔ span {Q})` is at most `affineDegree P * Q.totalDegree`. -/
theorem zeroDim_cut_card_le_alg5 {w Γ s} (hm : Messages6978 w Γ s)
    {P : Ideal GeoJets5Alg} (hP : P.IsPrime)
    (hdim : (MvPolynomial.affineHilbertPolynomial P).natDegree ≤ 1)
    {Q : GeoJets5Alg} (hQ : Q ∉ P)
    (honP : ∀ γ ∈ Γ, jetPoint5Alg (K1_13.extend (s γ)) ∈ MvPolynomial.zeroLocus K1_13_6.GeoField P)
    (honQ : ∀ γ ∈ Γ, evalAlg5 (K1_13.extend (s γ)) Q = 0) :
    (Γ.card : ℚ) ≤ MvPolynomial.affineDegree P * (Q.totalDegree : ℚ) := by
  classical
  let J := P ⊔ Ideal.span {Q}
  have hinj := jetPoint5Alg_injOn hm
  have hJdim0 : (MvPolynomial.affineHilbertPolynomial J).natDegree = 0 := by
    have hP_nzd : P.colon {Q} = P := by
      apply le_antisymm ?_ Ideal.le_colon
      intro x hx
      rw [Submodule.mem_colon_singleton, smul_eq_mul] at hx
      exact (hP.mem_or_mem hx).resolve_right hQ
    have h0 := (hilbert_nzd_cut (d := 1) le_rfl hdim hP_nzd).1
    exact Nat.eq_zero_of_le_zero h0
  let Ps := J.minimalPrimesFinset
  let part (W : Ideal GeoJets5Alg) :=
    Γ.filter fun γ => jetPoint5Alg (K1_13.extend (s γ)) ∈ MvPolynomial.zeroLocus K1_13_6.GeoField W
  have hcover : Γ ⊆ Ps.biUnion part := by
    intro γ hγ
    have hp : jetPoint5Alg (K1_13.extend (s γ)) ∈ MvPolynomial.zeroLocus K1_13_6.GeoField J :=
      MvPolynomial.mem_zeroLocus_sup_span_singleton_iff.mpr ⟨honP γ hγ, honQ γ hγ⟩
    let M := RingHom.ker (evalAlg5 (K1_13.extend (s γ)))
    have _ : M.IsPrime := RingHom.ker_isPrime _
    have hJM : J ≤ M := fun g hg => hp g hg
    obtain ⟨W, hW, hWM⟩ := Ideal.exists_minimalPrimes_le hJM
    have hγW : jetPoint5Alg (K1_13.extend (s γ)) ∈ MvPolynomial.zeroLocus K1_13_6.GeoField W :=
      fun g hg => hWM hg
    exact Finset.mem_biUnion.mpr ⟨W, Ideal.mem_minimalPrimesFinset.mpr hW,
      Finset.mem_filter.mpr ⟨hγ, hγW⟩⟩
  have hpart (W : Ideal GeoJets5Alg) (hW : W ∈ Ps) :
      ((part W).card : ℚ) ≤
        (Koala6978.Jet4.AlgGeo.cycleWeight J W : ℚ) * MvPolynomial.affineDegree W := by
    have hWmin := Ideal.mem_minimalPrimesFinset.mp hW
    have hW0 : (MvPolynomial.affineHilbertPolynomial W).natDegree = 0 := by
      have := MvPolynomial.natDegree_affineHilbertPolynomial_le_of_le hWmin.1.2
      omega
    have hbound := MvPolynomial.finite_zeroLocus_and_ncard_le_affineDegree
      (K := K1_13_6.GeoField) W hW0
    have hsub : (↑((part W).image fun γ => jetPoint5Alg (K1_13.extend (s γ))) :
        Set (Fin 5 → K1_13_6.GeoField)) ⊆ MvPolynomial.zeroLocus K1_13_6.GeoField W := by
      intro x hx
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      exact (Finset.mem_filter.mp hγ).2
    have hcard := Set.ncard_le_ncard hsub hbound.1
    rw [Set.ncard_coe_finset, Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))] at hcard
    have hle_deg : ((part W).card : ℚ) ≤ MvPolynomial.affineDegree W :=
      (Nat.cast_le.mpr hcard).trans hbound.2
    have hcw1 : (1 : ℚ) ≤ (Koala6978.Jet4.AlgGeo.cycleWeight J W : ℚ) := by
      have _ : W.IsPrime := hWmin.1.1
      have hfin := (bezout_proper_cut hP hQ).1 W hWmin
      have hpos : (1 : ℕ∞) ≤ Koala6978.Jet4.AlgGeo.cycleLength J W := by
        unfold Koala6978.Jet4.AlgGeo.cycleLength
        have hle_m : J.map (algebraMap GeoJets5Alg (Localization.AtPrime W)) ≤
            IsLocalRing.maximalIdeal (Localization.AtPrime W) := by
          rw [← Localization.AtPrime.map_eq_maximalIdeal]
          exact Ideal.map_mono hWmin.1.2
        have h1 : (1 : ℕ∞) = Module.length (Localization.AtPrime W)
            (IsLocalRing.ResidueField (Localization.AtPrime W)) := by
          rw [Module.length_eq_of_surjective IsLocalRing.residue_surjective, Module.length_eq_one]
        rw [h1]
        exact Module.length_le_of_surjective (Submodule.factor hle_m) (Submodule.factor_surjective hle_m)
      have hnat : 1 ≤ Koala6978.Jet4.AlgGeo.cycleWeight J W := by
        unfold Koala6978.Jet4.AlgGeo.cycleWeight
        rw [dite_eq_left hWmin.1.1]
        have := ENat.toNat_le_toNat hpos hfin
        simpa using this
      exact_mod_cast hnat
    calc
      ((part W).card : ℚ) ≤ 1 * MvPolynomial.affineDegree W := by simpa using hle_deg
      _ ≤ (Koala6978.Jet4.AlgGeo.cycleWeight J W : ℚ) * MvPolynomial.affineDegree W :=
          mul_le_mul_of_nonneg_right hcw1 (MvPolynomial.affineDegree_nonneg W)
  calc
    (Γ.card : ℚ) ≤ ((∑ W ∈ Ps, (part W).card : ℕ) : ℚ) := by
        exact_mod_cast ((Finset.card_le_card hcover).trans Finset.card_biUnion_le)
    _ = ∑ W ∈ Ps, ((part W).card : ℚ) := by push_cast; rfl
    _ ≤ ∑ W ∈ Ps, (Koala6978.Jet4.AlgGeo.cycleWeight J W : ℚ) * MvPolynomial.affineDegree W :=
        Finset.sum_le_sum hpart
    _ ≤ MvPolynomial.affineDegree P * (Q.totalDegree : ℚ) := bezout_proper_cut_5D_alg hP hQ

/-- **1D Curve Taylor Chart Bound in `GeoJets5Alg`:**
    Exact lift of `Jet4_TaylorChart5.curve_taylor_chart_bound_5D` to `C : Finset (Ideal GeoJets5Alg)`. -/
theorem single_curve_taylor_chart_bound_5D_alg {w Γ s} (hm : Messages6978 w Γ s)
    (f : Row5) (hon : ∀ γ ∈ Γ, K1_13.atJet f (K1_13.extend (s γ)) = 0)
    (hreg : ∀ γ ∈ Γ, RegularAt5 f (K1_13.extend (s γ)))
    (P : Ideal GeoJets5Alg) (hP : P.IsPrime)
    (hdim : (MvPolynomial.affineHilbertPolynomial P).natDegree ≤ 1)
    (hcov : ∀ γ ∈ Γ, jetPoint5Alg (K1_13.extend (s γ)) ∈ MvPolynomial.zeroLocus K1_13_6.GeoField P) :
    (179652 - 133458) * Γ.card ≤
      (262144 - 179652) * (2 * 133459 * f.totalDegree *
        (MvPolynomial.affineDegree P).ceil.toNat) + (179652 - 133458) := by
  classical
  by_cases hf0 : f.totalDegree = 0
  · -- If `f.totalDegree = 0`, `separant5 f = 0`, contradicting `hreg` if `Γ` is nonempty!
    by_cases hemp : Γ = ∅
    · simp [hemp]
    · obtain ⟨γ, hγ⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      exfalso
      have hdeg4 : f.degreeOf 4 = 0 := Nat.eq_zero_of_le_zero ((f.degreeOf_le_totalDegree 4).trans hf0.le)
      have hsep0 : separant5 f = 0 := MvPolynomial.pderiv_eq_zero_of_degreeOf_eq_zero hdeg4
      exact hreg γ hγ (by simp [hsep0, K1_13.atJet])
  have hf1 : 1 ≤ f.totalDegree := Nat.pos_of_ne_zero hf0
  have hcap := section_capacity_6978 hm (2 * 133459 * f.totalDegree * (MvPolynomial.affineDegree P).ceil.toNat)
  apply hcap
  intro i ⟨γ₀, hγ₀, hmiss⟩
  let Γ_i := Γ.filter fun γ => (s γ).eval (K1.node i) = w i
  have hsub : Γ_i ⊆ Γ := Finset.filter_subset _ _
  obtain ⟨D, hDdeg, hDiff⟩ := exists_value_cut_5 (L := 133459) (by decide) (by decide) f hf1 (K1.node i) (w i)
  let Q : GeoJets5Alg := toAlg5 D
  have hQdeg : Q.totalDegree ≤ 2 * 133459 * f.totalDegree := by
    rw [totalDegree_toAlg5]; exact hDdeg
  have hQnotP : Q ∉ P := by
    intro hQP
    have hev0 : evalAlg5 (K1_13.extend (s γ₀)) Q = 0 := hcov γ₀ hγ₀ Q hQP
    have hev0' : evalGeneric5 (K1_13.extend (s γ₀)) D = 0 :=
      genericToAlg_injective (by rw [← evalAlg5_toAlg5, hev0, map_zero])
    have hiff := hDiff (s γ₀) (Nat.lt_succ_of_le (hm.degree γ₀ hγ₀)) (hon γ₀ hγ₀) (hreg γ₀ hγ₀)
    exact hmiss (hiff.mp hev0')
  have hQon : ∀ γ ∈ Γ_i, evalAlg5 (K1_13.extend (s γ)) Q = 0 := by
    intro γ hγ
    have hmem := Finset.mem_filter.mp hγ
    have hiff := hDiff (s γ) (Nat.lt_succ_of_le (hm.degree γ hmem.1)) (hon γ hmem.1) (hreg γ hmem.1)
    rw [evalAlg5_toAlg5, hiff.mpr hmem.2, map_zero]
  have hcard_q := zeroDim_cut_card_le_alg5 (hm.mono hsub) hP hdim hQnotP
    (fun γ hγ => hcov γ (hsub hγ)) hQon
  have hle_ceil : MvPolynomial.affineDegree P ≤ ((MvPolynomial.affineDegree P).ceil.toNat : ℚ) := by
    have hnn : 0 ≤ MvPolynomial.affineDegree P := MvPolynomial.affineDegree_nonneg P
    have h1 : MvPolynomial.affineDegree P ≤ ((MvPolynomial.affineDegree P).ceil : ℚ) := Rat.le_ceil
    have h2 : (0 : ℤ) ≤ (MvPolynomial.affineDegree P).ceil := by
      exact_mod_cast (hnn.trans h1)
    have h3 : (((MvPolynomial.affineDegree P).ceil.toNat : ℕ) : ℚ) = ((MvPolynomial.affineDegree P).ceil : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg h2
    linarith
  have hbound_q : (Γ_i.card : ℚ) ≤
      ((2 * 133459 * f.totalDegree * (MvPolynomial.affineDegree P).ceil.toNat : ℕ) : ℚ) := by
    calc
      (Γ_i.card : ℚ) ≤ MvPolynomial.affineDegree P * (Q.totalDegree : ℚ) := hcard_q
      _ ≤ ((MvPolynomial.affineDegree P).ceil.toNat : ℚ) * ((2 * 133459 * f.totalDegree : ℕ) : ℚ) :=
          mul_le_mul hle_ceil (by exact_mod_cast hQdeg) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      _ = ((2 * 133459 * f.totalDegree * (MvPolynomial.affineDegree P).ceil.toNat : ℕ) : ℚ) := by
          push_cast; ring
  exact_mod_cast hbound_q

theorem curve_taylor_chart_bound_5D_alg {w Γ s} (hm : Messages6978 w Γ s)
    (f : Row5) (hon : ∀ γ ∈ Γ, K1_13.atJet f (K1_13.extend (s γ)) = 0)
    (hreg : ∀ γ ∈ Γ, RegularAt5 f (K1_13.extend (s γ)))
    (C : Finset (Ideal GeoJets5Alg))
    (hC : ∀ P ∈ C, P.IsPrime ∧ (MvPolynomial.affineHilbertPolynomial P).natDegree ≤ 1)
    (hcov : ∀ γ ∈ Γ, ∃ P ∈ C, jetPoint5Alg (K1_13.extend (s γ)) ∈ MvPolynomial.zeroLocus K1_13_6.GeoField P) :
    (179652 - 133458) * Γ.card ≤
      (262144 - 179652) * (2 * 133459 * f.totalDegree *
        (∑ P ∈ C, (MvPolynomial.affineDegree P).ceil.toNat)) + (179652 - 133458) * C.card := by
  classical
  let part (P : Ideal GeoJets5Alg) :=
    Γ.filter fun γ => jetPoint5Alg (K1_13.extend (s γ)) ∈ MvPolynomial.zeroLocus K1_13_6.GeoField P
  have hcover : Γ ⊆ C.biUnion part := by
    intro γ hγ
    obtain ⟨P, hPC, hγP⟩ := hcov γ hγ
    exact Finset.mem_biUnion.mpr ⟨P, hPC, Finset.mem_filter.mpr ⟨hγ, hγP⟩⟩
  calc
    (179652 - 133458) * Γ.card
      ≤ (179652 - 133458) * ∑ P ∈ C, (part P).card :=
        Nat.mul_le_mul_left _ ((Finset.card_le_card hcover).trans Finset.card_biUnion_le)
    _ = ∑ P ∈ C, (179652 - 133458) * (part P).card := Finset.mul_sum _ _ _
    _ ≤ ∑ P ∈ C, ((262144 - 179652) *
          (2 * 133459 * f.totalDegree * (MvPolynomial.affineDegree P).ceil.toNat) +
          (179652 - 133458)) := by
        refine Finset.sum_le_sum fun P hP => ?_
        have hsub : part P ⊆ Γ := Finset.filter_subset _ _
        exact single_curve_taylor_chart_bound_5D_alg (hm.mono hsub) f
          (fun γ hγ => hon γ (hsub hγ)) (fun γ hγ => hreg γ (hsub hγ))
          P (hC P hP).1 (hC P hP).2 (fun γ hγ => (Finset.mem_filter.mp hγ).2)
    _ = (262144 - 179652) * (2 * 133459 * f.totalDegree *
          ∑ P ∈ C, (MvPolynomial.affineDegree P).ceil.toNat) +
        (179652 - 133458) * C.card := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm C.card,
          ← Finset.mul_sum, ← Finset.mul_sum]

end
end CurveTaylorAlg5

/-! ## Section 5: Unmixedness of Filtered Intersections & Complete-Intersection 4-Cut Bound -/

section UnmixedFilterAndCompleteIntersection

noncomputable section

open Ideal MvPolynomial Finset Filter IsLocalRing RingTheory.Sequence
open K1 K1_13 K1_13_6
open Koala6978.Jet4 Koala6978.Jet4.AlgGeo
open scoped BigOperators Pointwise

/-- For any 1D prime `P ⊂ GeoJets5Alg` (`natDegree = 1`), `affineDegree P` is a positive integer
    and `(affineDegree P).ceil.toNat = affineDegree P`. -/
theorem affineDegree_curve_nat_ge_one {P : Ideal GeoJets5Alg} (hP : P.IsPrime)
    (hdim : (MvPolynomial.affineHilbertPolynomial P).natDegree = 1) :
    ∃ d : ℕ, 1 ≤ d ∧ MvPolynomial.affineDegree P = (d : ℚ) ∧
      (MvPolynomial.affineDegree P).ceil.toNat = d := by
  let H := MvPolynomial.affineHilbertPolynomial P
  have hdeg1 : H.natDegree = 1 := hdim
  obtain ⟨N₀, h₀⟩ := MvPolynomial.exists_eval_affineHilbertPolynomial P
  have hN : H.eval (N₀ : ℚ) = (MvPolynomial.affineHilbertFunction P N₀ : ℚ) := h₀ N₀ le_rfl
  have hN1 : H.eval ((N₀ + 1 : ℕ) : ℚ) = (MvPolynomial.affineHilbertFunction P (N₀ + 1) : ℚ) :=
    h₀ (N₀ + 1) (Nat.le_succ N₀)
  have hlin (x : ℚ) : H.eval x = H.coeff 1 * x + H.coeff 0 := by
    rw [Polynomial.eval_eq_sum_range' (n := 2) (by omega)]
    simp [Finset.sum_range_succ]; ring
  have hdiff : H.coeff 1 =
      (MvPolynomial.affineHilbertFunction P (N₀ + 1) : ℚ) -
      (MvPolynomial.affineHilbertFunction P N₀ : ℚ) := by
    have e1 := hlin (N₀ : ℚ)
    have e2 := hlin ((N₀ + 1 : ℕ) : ℚ)
    rw [hN] at e1; rw [hN1] at e2; push_cast at e2; linarith
  have hpos : 0 < H.coeff 1 := by
    have := MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos hP.ne_top
    simpa [H, Polynomial.leadingCoeff, hdeg1] using this
  have hlt : MvPolynomial.affineHilbertFunction P N₀ < MvPolynomial.affineHilbertFunction P (N₀ + 1) := by
    by_contra hge
    have : (MvPolynomial.affineHilbertFunction P (N₀ + 1) : ℚ) ≤
        (MvPolynomial.affineHilbertFunction P N₀ : ℚ) := by exact_mod_cast le_of_not_gt hge
    linarith
  let d := MvPolynomial.affineHilbertFunction P (N₀ + 1) - MvPolynomial.affineHilbertFunction P N₀
  have hd1 : 1 ≤ d := by omega
  have hc1 : H.coeff 1 = (d : ℚ) := by
    rw [hdiff, Nat.cast_sub hlt.le]
  have had : MvPolynomial.affineDegree P = (d : ℚ) := by
    rw [MvPolynomial.affineDegree, hdeg1, Polynomial.leadingCoeff, hdeg1, hc1]
    simp
  refine ⟨d, hd1, had, ?_⟩
  rw [had]
  have hceil : ((d : ℚ)).ceil = (d : ℤ) := by
    have : (d : ℚ) = ((d : ℤ) : ℚ) := by norm_cast
    rw [this]; exact Rat.ceil_intCast (d : ℤ)
  rw [hceil]; exact Int.toNat_natCast d

/-- **Unmixedness of a 3-element regular sequence at a height-4 prime `C` in `GeoJets5Alg`:**
    Every associated prime `P` of `R / (a, b, c)` in `R = Localization.AtPrime C` has `P.height ≤ 3`. -/
theorem unmixed_triple_atPrime {C : Ideal GeoJets5Alg} (hC : C.IsPrime) (hCht : C.height = 4)
    {a b c : Localization.AtPrime C}
    (ha : IsSMulRegular (Localization.AtPrime C) a)
    (hb : IsSMulRegular (QuotSMulTop a (Localization.AtPrime C)) b)
    (hc : IsSMulRegular (QuotSMulTop b (QuotSMulTop a (Localization.AtPrime C))) c)
    {P : Ideal (Localization.AtPrime C)}
    (hPass : P ∈ associatedPrimes (Localization.AtPrime C)
      (Localization.AtPrime C ⧸ span ({a, b, c} : Set (Localization.AtPrime C)))) :
    P.height ≤ 3 := by
  let R := Localization.AtPrime C
  have hPprime : P.IsPrime := hPass.1
  by_contra! hPgt
  have hh : (maximalIdeal R).height = 4 := by
    apply WithBot.coe_inj.mp
    rw [IsLocalRing.maximalIdeal_height_eq_ringKrullDim,
      IsLocalization.AtPrime.ringKrullDim_eq_height C R, hCht]
  have hPeq : P = maximalIdeal R :=
    Ideal.eq_of_le_of_height_le P (IsLocalRing.le_maximalIdeal hPprime.ne_top)
      (by rw [hh]; exact Order.add_one_le_of_lt hPgt)
  obtain ⟨rs, hlen, hmem, hreg⟩ :=
    exists_regular_seq_atPrime_mvPoly 1 5 K1_13_6.GeoField C (by rw [hCht]; decide)
  have hlen4 : rs.length = 4 := by rw [hlen, hCht]; rfl
  obtain ⟨r, hr, hregular⟩ := regular_on_triple_quotient ha hb hc rs hlen4 hmem hreg
  obtain ⟨_, x0, hx0⟩ := isAssociatedPrime_iff.mp hPass
  have hrP : r ∈ P := hPeq.symm ▸ hr
  have hrx : r • x0 = 0 := Submodule.mem_colon_singleton.mp (hx0 ▸ hrP)
  have hx0_ne : x0 ≠ 0 := by
    intro h0
    have htop : P = ⊤ := by
      rw [hx0, h0, eq_top_iff]; intro z _; rw [Submodule.mem_colon_singleton, smul_zero]
      exact Submodule.zero_mem _
    exact hPprime.ne_top htop
  exact hx0_ne (hregular (hrx.trans (smul_zero r).symm))

/-- **Localization of `filterMinimalPrimes` equals localization of `I` whenever `I_C` is unmixed
    and every minimal prime of `I` inside `C` belongs to `good`.** -/
theorem localize_filterMinimalPrimes_eq {I : Ideal GeoJets5Alg}
    {good : Finset (Ideal GeoJets5Alg)} {C : Ideal GeoJets5Alg} [C.IsPrime]
    (hcover : ∀ P ∈ I.minimalPrimes, P ≤ C → P ∈ good)
    (hunmixed : ∀ P_loc ∈ associatedPrimes (Localization.AtPrime C)
      (Localization.AtPrime C ⧸ I.map (algebraMap GeoJets5Alg (Localization.AtPrime C))),
      P_loc ∈ (I.map (algebraMap GeoJets5Alg (Localization.AtPrime C))).minimalPrimes) :
    (filterMinimalPrimes I good).map (algebraMap GeoJets5Alg (Localization.AtPrime C)) =
      I.map (algebraMap GeoJets5Alg (Localization.AtPrime C)) := by
  classical
  let R := Localization.AtPrime C
  let φ := algebraMap GeoJets5Alg R
  let J := filterMinimalPrimes I good
  apply le_antisymm _ (Ideal.map_mono (le_filterMinimalPrimes I good))
  -- Show `M := (J.map φ) / (I.map φ)` is trivial; otherwise it has an associated prime `P_loc`!
  let I_C : Ideal R := I.map φ
  let J_C : Ideal R := J.map φ
  let M : Submodule R (R ⧸ I_C) := Submodule.map (Ideal.Quotient.mkₐ R I_C).toLinearMap (J_C : Submodule R R)
  by_contra hnot
  have hMne : Nontrivial M := by
    obtain ⟨x, hxJ, hxI⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
    refine ⟨⟨⟨Ideal.Quotient.mk I_C x, Submodule.mem_map_of_mem (f := (Ideal.Quotient.mkₐ R I_C).toLinearMap) hxJ⟩, 0, ?_⟩⟩
    intro heq
    have h0 : Ideal.Quotient.mk I_C x = 0 := congrArg Subtype.val heq
    exact hxI (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  obtain ⟨P_loc, hPassM⟩ := associatedPrimes.nonempty R M
  have hPass : P_loc ∈ associatedPrimes R (R ⧸ I_C) := by
    obtain ⟨hPp, ⟨m, hm⟩, hcolon⟩ := isAssociatedPrime_iff.mp hPassM
    refine isAssociatedPrime_iff.mpr ⟨hPp, m, ?_⟩
    rw [hcolon]; ext r
    simp only [Submodule.mem_colon_singleton, Submodule.mem_bot]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  have hPmin : P_loc ∈ I_C.minimalPrimes := hunmixed P_loc hPass
  let P : Ideal GeoJets5Alg := P_loc.comap φ
  have hPprime : P.IsPrime := hPmin.1.1.comap φ
  have hPleC : P ≤ C := fun g hg => by
    by_contra hgC
    exact hPmin.1.1.ne_top (Ideal.eq_top_of_isUnit_mem P_loc hg
      (IsLocalization.map_units R (⟨g, hgC⟩ : C.primeCompl)))
  have hPmin_global : P ∈ I.minimalPrimes := by
    refine ⟨⟨hPprime, Ideal.le_comap_map.trans (Ideal.comap_mono hPmin.1.2)⟩, fun Q hQ hQP => ?_⟩
    have hQleC : Q ≤ C := hQP.trans hPleC
    have hQmap_prime : (Q.map φ).IsPrime := IsLocalization.isPrime_of_isPrime_disjoint C.primeCompl R Q hQ.1
      (Set.disjoint_left.mpr fun s hs hsQ => hs (hQleC hsQ))
    have hQmap_le : Q.map φ ≤ P_loc := by
      rw [← map_comap_loc C.primeCompl R P_loc]; exact Ideal.map_mono hQP
    have hP_le_Qmap : P_loc ≤ Q.map φ := hPmin.2 ⟨hQmap_prime, Ideal.map_mono hQ.2⟩ hQmap_le
    have hQcomap : (Q.map φ).comap φ = Q := comap_map_of_isPrime_disjoint_loc C.primeCompl R hQ.1
      (Set.disjoint_left.mpr fun s hs hsQ => hs (hQleC hsQ))
    exact hQcomap ▸ Ideal.comap_mono hP_le_Qmap
  have hPgood : P ∈ good := hcover P hPmin_global hPleC
  obtain ⟨_, ⟨m, hmM⟩, hcolon⟩ := isAssociatedPrime_iff.mp hPassM
  obtain ⟨x, hxJ, rfl⟩ := Submodule.mem_map.mp hmM
  -- Write `x = φ y / φ s` with `y ∈ J` and `s ∉ C`!
  obtain ⟨⟨y, s⟩, hxs⟩ := (IsLocalization.mem_map_algebraMap_iff C.primeCompl R).mp hxJ
  dsimp only at hxs
  have hy_P : algebraMap GeoJets5Alg (Localization.AtPrime P) y.1 ∈
      I.map (algebraMap GeoJets5Alg (Localization.AtPrime P)) := by
    have := y.2
    simp only [J, filterMinimalPrimes, Ideal.mem_iInf, Ideal.mem_comap] at this
    exact this P hPgood hPprime
  obtain ⟨⟨z, t⟩, hty⟩ := (IsLocalization.mem_map_algebraMap_iff P.primeCompl (Localization.AtPrime P)).mp hy_P
  dsimp only at hty
  rw [← map_mul] at hty
  obtain ⟨⟨c, hcP⟩, hceq⟩ := IsLocalization.exists_of_eq (M := P.primeCompl) hty.symm
  -- `c * t * y = c * z ∈ I`, so `φ (c * t) * (φ s * x) = φ (c * t * y) ∈ I_C`, so `φ (c * t) ∈ P_loc`!
  have hct_mem : φ (c * t.1) ∈ P_loc := by
    have hzero : φ (c * t.1) • (⟨Ideal.Quotient.mk I_C x, hmM⟩ : M) = 0 := by
      apply Subtype.ext
      change Ideal.Quotient.mk I_C (φ (c * t.1) * x) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      have hu : IsUnit (φ s.1) := IsLocalization.map_units R s
      have hmul : φ (c * t.1) * (x * φ s.1) ∈ I_C := by
        have hx_eq : x * φ s.1 = φ y.1 := hxs
        rw [hx_eq, ← map_mul]
        have hcty : c * t.1 * y.1 ∈ I := by
          rw [mul_assoc, mul_comm t.1 y.1, ← hceq]; exact Ideal.mul_mem_left I c z.2
        exact Ideal.mem_map_of_mem φ hcty
      have h2 := Ideal.mul_mem_right (↑hu.unit⁻¹ : R) I_C hmul
      rw [← mul_assoc, mul_assoc (φ (c * t.1) * x), hu.mul_val_inv, mul_one] at h2
      exact h2
    rw [hcolon, Submodule.mem_colon_singleton]
    exact hzero
  exact (P.primeCompl.mul_mem hcP t.2) hct_mem

/-- Exact localization equality `(I₃)_C = (F, Q₁, Q₂, Q₃)_C` at any height-4 prime `C ∈ I₃.minimalPrimes`
    avoiding all bad 3-folds `V ∉ V_good` and bad surfaces `S ∉ S_good`. -/
theorem localize_I3_eq_span_four {F : GeoJets5Alg} (hFirr : Irreducible F)
    {Q₁ Q₂ Q₃ : GeoJets5Alg} (hQ₁ : Q₁ ∉ Ideal.span ({F} : Set GeoJets5Alg))
    (V_good : Finset (Ideal GeoJets5Alg))
    (_hVsub : ∀ V ∈ V_good, V ∈ (Ideal.span ({F} : Set GeoJets5Alg) ⊔ Ideal.span {Q₁}).minimalPrimes)
    (hQ₂ : ∀ V ∈ V_good, Q₂ ∉ V)
    (S_good : Finset (Ideal GeoJets5Alg))
    (_hSsub : ∀ S ∈ S_good,
      S ∈ (filterMinimalPrimes (Ideal.span ({F} : Set GeoJets5Alg) ⊔ Ideal.span {Q₁}) V_good ⊔
        Ideal.span {Q₂}).minimalPrimes)
    (_hQ₃ : ∀ S ∈ S_good, Q₃ ∉ S)
    {C : Ideal GeoJets5Alg} (hC : C.IsPrime) (hCht : C.height = 4)
    (_hCmin : C ∈ (filterMinimalPrimes
      (filterMinimalPrimes (Ideal.span ({F} : Set GeoJets5Alg) ⊔ Ideal.span {Q₁}) V_good ⊔
        Ideal.span {Q₂}) S_good ⊔ Ideal.span {Q₃}).minimalPrimes)
    (hC_V : ∀ V ∈ (Ideal.span ({F} : Set GeoJets5Alg) ⊔ Ideal.span {Q₁}).minimalPrimes, V ≤ C → V ∈ V_good)
    (hC_S : ∀ S ∈ (filterMinimalPrimes (Ideal.span ({F} : Set GeoJets5Alg) ⊔ Ideal.span {Q₁}) V_good ⊔
      Ideal.span {Q₂}).minimalPrimes, S ≤ C → S ∈ S_good) :
    let I₁ := Ideal.span ({F} : Set GeoJets5Alg) ⊔ Ideal.span {Q₁}
    let J₁ := filterMinimalPrimes I₁ V_good
    let I₂ := J₁ ⊔ Ideal.span {Q₂}
    let J₂ := filterMinimalPrimes I₂ S_good
    let I₃ := J₂ ⊔ Ideal.span {Q₃}
    I₃.map (algebraMap GeoJets5Alg (Localization.AtPrime C)) =
      (Ideal.span (Set.range ![F, Q₁, Q₂, Q₃])).map (algebraMap GeoJets5Alg (Localization.AtPrime C)) := by
  intro I₁ J₁ I₂ J₂ I₃
  let R := Localization.AtPrime C
  let φ := algebraMap GeoJets5Alg R
  have hFprime : Prime F := UniqueFactorizationMonoid.irreducible_iff_prime.mp hFirr
  have hFspan_prime : (Ideal.span ({F} : Set GeoJets5Alg)).IsPrime :=
    (Ideal.span_singleton_prime hFirr.ne_zero).mpr hFprime
  -- Step 1: `(φ F, φ Q₁)` is a regular sequence in `R`, so `(I₁)_C` is unmixed of height 2, hence `(J₁)_C = (I₁)_C`!
  have hI₁_eq : I₁.map φ = span ({φ F, φ Q₁} : Set R) := by
    rw [Ideal.map_sup, Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton,
      ← Ideal.span_union, Set.singleton_union]
  have hφF_reg : IsSMulRegular R (φ F) :=
    (IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (by
      intro h0
      exact hFirr.ne_zero (IsLocalization.injective (M := C.primeCompl) R (fun _ hs =>
        mem_nonZeroDivisors_of_ne_zero fun h => hs (h ▸ C.zero_mem)) (h0.trans (map_zero φ).symm)))).isSMulRegular
  have hφQ₁_reg : IsSMulRegular (QuotSMulTop (φ F) R) (φ Q₁) := by
    have hpF : (φ F • (⊤ : Submodule R R) : Submodule R R) = span ({φ F} : Set R) := by
      rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top]
    apply ((Submodule.quotEquivOfEq _ _ hpF).isSMulRegular_congr (φ Q₁)).mpr
    rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
    intro y hy
    obtain ⟨⟨u, s⟩, hus⟩ := IsLocalization.surj C.primeCompl y
    dsimp only at hus
    change y * φ s.1 = φ u at hus
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hy
    obtain ⟨⟨v, t⟩, hvt⟩ := IsLocalization.surj C.primeCompl w
    dsimp only at hvt
    change w * φ t.1 = φ v at hvt
    have hmul : φ (Q₁ * u * t.1) = φ (F * v * s.1) := by
      rw [map_mul, map_mul, map_mul, map_mul, ← hus, ← hvt]
      calc φ Q₁ * (y * φ s.1) * φ t.1 = (φ Q₁ • y) * φ s.1 * φ t.1 := by rw [smul_eq_mul]; ring
        _ = (φ F * w) * φ s.1 * φ t.1 := by rw [hw]
        _ = φ F * (w * φ t.1) * φ s.1 := by ring
    obtain ⟨⟨c, hc⟩, hceq⟩ := IsLocalization.exists_of_eq (M := C.primeCompl) hmul
    have hF_dvd : Q₁ * (c * u * t.1) ∈ Ideal.span ({F} : Set GeoJets5Alg) :=
      Ideal.mem_span_singleton.mpr ⟨c * v * s.1, by linear_combination hceq⟩
    have hmemF := (hFspan_prime.mem_or_mem hF_dvd).resolve_left hQ₁
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmemF
    have hunit_all := (IsLocalization.map_units R (⟨c, hc⟩ : C.primeCompl)).mul
      ((IsLocalization.map_units R s).mul (IsLocalization.map_units R t))
    refine Ideal.mem_span_singleton.mpr ⟨φ q * ↑hunit_all.unit⁻¹, ?_⟩
    have heq2 : φ c * (y * φ s.1) * φ t.1 = φ F * φ q := by
      rw [hus, ← map_mul, ← map_mul, ← map_mul]; exact congrArg φ hq
    apply hunit_all.mul_right_cancel
    calc y * (φ c * (φ s.1 * φ t.1)) = φ c * (y * φ s.1) * φ t.1 := by ring
      _ = φ F * φ q := heq2
      _ = φ F * (φ q * ↑hunit_all.unit⁻¹) * (φ c * (φ s.1 * φ t.1)) := by
          rw [mul_assoc, mul_assoc, hunit_all.val_inv_mul, mul_one]
  have hI₁_ht_ge2 : ∀ P_loc : Ideal R, P_loc.IsPrime → I₁.map φ ≤ P_loc → 2 ≤ P_loc.height := by
    intro P_loc hPp hle
    let V := P_loc.comap φ
    have hVprime : V.IsPrime := hPp.comap φ
    have hVleC : V ≤ C := fun g hg => by
      by_contra hgC
      exact hPp.ne_top (Ideal.eq_top_of_isUnit_mem P_loc hg
        (IsLocalization.map_units R (⟨g, hgC⟩ : C.primeCompl)))
    have hI₁V : I₁ ≤ V := Ideal.le_comap_map.trans (Ideal.comap_mono hle)
    have hF_lt_V : Ideal.span ({F} : Set GeoJets5Alg) < V :=
      lt_of_le_of_ne (le_sup_left.trans hI₁V) fun heq =>
        hQ₁ (heq ▸ hI₁V (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton Q₁))))
    have hbot_lt_F : (⊥ : Ideal GeoJets5Alg) < Ideal.span ({F} : Set GeoJets5Alg) :=
      bot_lt_iff_ne_bot.mpr fun h => hFirr.ne_zero (Ideal.mem_bot.mp (h ▸ Ideal.subset_span (Set.mem_singleton F)))
    have h1 : (1 : ℕ∞) ≤ (Ideal.span ({F} : Set GeoJets5Alg)).height := by
      simpa [Ideal.height_bot] using Ideal.height_add_one_le_of_lt_of_isPrime hbot_lt_F
    have h2 : (2 : ℕ∞) ≤ V.height :=
      (add_le_add_left h1 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime hF_lt_V)
    have hVP : V.height = P_loc.height := by
      rw [← map_comap_loc C.primeCompl R P_loc]
      exact (IsLocalization.height_map_of_disjoint C.primeCompl V
        (Set.disjoint_left.mpr fun s hs hsV => hs (hVleC hsV))).symm
    exact hVP ▸ h2
  have hJ₁_loc : J₁.map φ = I₁.map φ := by
    refine localize_filterMinimalPrimes_eq hC_V fun P_loc hPass => ?_
    have hPprime : P_loc.IsPrime := hPass.1
    have hPass' : P_loc ∈ associatedPrimes R (R ⧸ span ({φ F, φ Q₁} : Set R)) := by
      rwa [← hI₁_eq]
    have hht2 : P_loc.height ≤ 2 := unmixed_pair_atPrime hC hCht hφF_reg hφQ₁_reg hPass'
    obtain ⟨_, x0, hx0⟩ := isAssociatedPrime_iff.mp hPass
    have hI₁_le : I₁.map φ ≤ P_loc := by
      intro z hz; rw [hx0, Submodule.mem_colon_singleton]
      obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective x0
      change Ideal.Quotient.mk (I₁.map φ) (z * u) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right u _ hz)
    refine ⟨⟨hPprime, hI₁_le⟩, fun Q hQ hQP => ?_⟩
    have : Q.IsPrime := hQ.1
    exact (Ideal.eq_of_le_of_height_le Q hQP (hht2.trans (hI₁_ht_ge2 Q hQ.1 hQ.2))).symm.le
  -- Step 2: `(I₂)_C = (F, Q₁, Q₂)_C`, and `φ Q₂` is regular on `R / (φ F, φ Q₁)`!
  have hI₂_eq : I₂.map φ = span ({φ F, φ Q₁, φ Q₂} : Set R) := by
    change (J₁ ⊔ Ideal.span {Q₂}).map φ = _
    rw [Ideal.map_sup, hJ₁_loc, hI₁_eq, Ideal.map_span, Set.image_singleton, ← Ideal.span_union]
    congr 1; ext z
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hφQ₂_quot : IsSMulRegular (R ⧸ span ({φ F, φ Q₁} : Set R)) (φ Q₂) := by
    by_contra hnot
    have hmem_un : φ Q₂ ∈ ⋃ P_loc ∈ associatedPrimes R (R ⧸ span ({φ F, φ Q₁} : Set R)), (P_loc : Set R) := by
      rw [biUnion_associatedPrimes_eq_compl_regular R (R ⧸ span ({φ F, φ Q₁} : Set R))]; exact hnot
    simp only [Set.mem_iUnion, SetLike.mem_coe] at hmem_un
    obtain ⟨P_loc, hPass', hQ₂P⟩ := hmem_un
    have hPass : P_loc ∈ associatedPrimes R (R ⧸ I₁.map φ) := by rwa [hI₁_eq]
    have hPprime : P_loc.IsPrime := hPass.1
    have hht2 : P_loc.height ≤ 2 := unmixed_pair_atPrime hC hCht hφF_reg hφQ₁_reg hPass'
    obtain ⟨_, x0, hx0⟩ := isAssociatedPrime_iff.mp hPass
    have hI₁_le : I₁.map φ ≤ P_loc := by
      intro z hz; rw [hx0, Submodule.mem_colon_singleton]
      obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective x0
      change Ideal.Quotient.mk (I₁.map φ) (z * u) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right u _ hz)
    have hPmin : P_loc ∈ (I₁.map φ).minimalPrimes :=
      ⟨⟨hPprime, hI₁_le⟩, fun Q hQ hQP => by
        have : Q.IsPrime := hQ.1
        exact (Ideal.eq_of_le_of_height_le Q hQP (hht2.trans (hI₁_ht_ge2 Q hQ.1 hQ.2))).symm.le⟩
    let V := P_loc.comap φ
    have hVprime : V.IsPrime := hPprime.comap φ
    have hVleC : V ≤ C := fun g hg => by
      by_contra hgC
      exact hPprime.ne_top (Ideal.eq_top_of_isUnit_mem P_loc hg
        (IsLocalization.map_units R (⟨g, hgC⟩ : C.primeCompl)))
    have hVmin : V ∈ I₁.minimalPrimes := by
      refine ⟨⟨hVprime, Ideal.le_comap_map.trans (Ideal.comap_mono hI₁_le)⟩, fun W hW hWV => ?_⟩
      have hWleC : W ≤ C := hWV.trans hVleC
      have hWmap_p : (W.map φ).IsPrime := IsLocalization.isPrime_of_isPrime_disjoint C.primeCompl R W hW.1
        (Set.disjoint_left.mpr fun s hs hsW => hs (hWleC hsW))
      have hWmap_le : W.map φ ≤ P_loc := by
        rw [← map_comap_loc C.primeCompl R P_loc]; exact Ideal.map_mono hWV
      have hPleW : P_loc ≤ W.map φ := hPmin.2 ⟨hWmap_p, Ideal.map_mono hW.2⟩ hWmap_le
      have hWcom : (W.map φ).comap φ = W := comap_map_of_isPrime_disjoint_loc C.primeCompl R hW.1
        (Set.disjoint_left.mpr fun s hs hsW => hs (hWleC hsW))
      exact hWcom ▸ Ideal.comap_mono hPleW
    exact hQ₂ V (hC_V V hVmin hVleC) hQ₂P
  have e2 : (R ⧸ span ({φ F, φ Q₁} : Set R)) ≃ₗ[R] QuotSMulTop (φ Q₁) (QuotSMulTop (φ F) R) := by
    have hfirst : (Ideal.ofList [φ F, φ Q₁] • (⊤ : Submodule R R)) = span ({φ F, φ Q₁} : Set R) := by
      rw [Ideal.smul_eq_mul, Ideal.mul_top, Ideal.ofList_cons, Ideal.ofList_singleton, Ideal.span_insert]
    have hsecond : (Ideal.ofList [φ Q₁] • (⊤ : Submodule R (QuotSMulTop (φ F) R))) = φ Q₁ • ⊤ := by
      rw [Ideal.ofList_singleton, Submodule.ideal_span_singleton_smul]
    have e' := Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner R (φ F) [φ Q₁]
    rwa [hfirst, hsecond] at e'
  have hφQ₂_reg : IsSMulRegular (QuotSMulTop (φ Q₁) (QuotSMulTop (φ F) R)) (φ Q₂) :=
    (e2.isSMulRegular_congr (φ Q₂)).mp hφQ₂_quot
  -- Step 3: Every prime containing `(I₂)_C` has height `≥ 3`, so by `unmixed_triple_atPrime`, `(I₂)_C` is unmixed, hence `(J₂)_C = (I₂)_C`!
  have hI₂_ht_ge3 : ∀ P_loc : Ideal R, P_loc.IsPrime → I₂.map φ ≤ P_loc → 3 ≤ P_loc.height := by
    intro P_loc hPp hle
    have hI₁_le : I₁.map φ ≤ P_loc := (hJ₁_loc ▸ Ideal.map_mono (le_sup_left : J₁ ≤ I₂)).trans hle
    obtain ⟨V_loc, hVmin, hVleP⟩ := Ideal.exists_minimalPrimes_le hI₁_le
    have hVprime : V_loc.IsPrime := hVmin.1.1
    let V := V_loc.comap φ
    have hV_prime : V.IsPrime := hVprime.comap φ
    have hVleC : V ≤ C := fun g hg => by
      by_contra hgC
      exact hVprime.ne_top (Ideal.eq_top_of_isUnit_mem V_loc hg
        (IsLocalization.map_units R (⟨g, hgC⟩ : C.primeCompl)))
    have hVmin_g : V ∈ I₁.minimalPrimes := by
      refine ⟨⟨hV_prime, Ideal.le_comap_map.trans (Ideal.comap_mono hVmin.1.2)⟩, fun W hW hWV => ?_⟩
      have hWleC : W ≤ C := hWV.trans hVleC
      have hWmap_p : (W.map φ).IsPrime := IsLocalization.isPrime_of_isPrime_disjoint C.primeCompl R W hW.1
        (Set.disjoint_left.mpr fun s hs hsW => hs (hWleC hsW))
      have hWmap_le : W.map φ ≤ V_loc := by
        rw [← map_comap_loc C.primeCompl R V_loc]; exact Ideal.map_mono hWV
      have hVleW : V_loc ≤ W.map φ := hVmin.2 ⟨hWmap_p, Ideal.map_mono hW.2⟩ hWmap_le
      have hWcom : (W.map φ).comap φ = W := comap_map_of_isPrime_disjoint_loc C.primeCompl R hW.1
        (Set.disjoint_left.mpr fun s hs hsW => hs (hWleC hsW))
      exact hWcom ▸ Ideal.comap_mono hVleW
    have hVltP : V_loc < P_loc := lt_of_le_of_ne hVleP fun heq =>
      hQ₂ V (hC_V V hVmin_g hVleC) (by
        change φ Q₂ ∈ V_loc
        rw [heq]
        exact hle (Ideal.mem_map_of_mem φ (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton Q₂)))))
    have hVht : 2 ≤ V_loc.height := hI₁_ht_ge2 V_loc hVprime hVmin.1.2
    exact (add_le_add_left hVht 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime hVltP)
  have hJ₂_loc : J₂.map φ = I₂.map φ := by
    refine localize_filterMinimalPrimes_eq hC_S fun P_loc hPass => ?_
    have hPprime : P_loc.IsPrime := hPass.1
    have hPass' : P_loc ∈ associatedPrimes R (R ⧸ span ({φ F, φ Q₁, φ Q₂} : Set R)) := by
      rwa [← hI₂_eq]
    have hht3 : P_loc.height ≤ 3 := unmixed_triple_atPrime hC hCht hφF_reg hφQ₁_reg hφQ₂_reg hPass'
    obtain ⟨_, x0, hx0⟩ := isAssociatedPrime_iff.mp hPass
    have hI₂_le : I₂.map φ ≤ P_loc := by
      intro z hz; rw [hx0, Submodule.mem_colon_singleton]
      obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective x0
      change Ideal.Quotient.mk (I₂.map φ) (z * u) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right u _ hz)
    refine ⟨⟨hPprime, hI₂_le⟩, fun Q hQ hQP => ?_⟩
    have : Q.IsPrime := hQ.1
    exact (Ideal.eq_of_le_of_height_le Q hQP (hht3.trans (hI₂_ht_ge3 Q hQ.1 hQ.2))).symm.le
  -- Step 4: `(I₃)_C = (J₂ ⊔ (Q₃))_C = (F, Q₁, Q₂, Q₃)_C`!
  change (J₂ ⊔ Ideal.span {Q₃}).map φ = _
  rw [Ideal.map_sup, hJ₂_loc, hI₂_eq, Ideal.map_span, Ideal.map_span, Set.image_singleton,
    ← Ideal.span_union]
  congr 1
  ext z
  constructor
  · rintro ((rfl | rfl | rfl) | rfl)
    · exact ⟨F, ⟨0, rfl⟩, rfl⟩
    · exact ⟨Q₁, ⟨1, rfl⟩, rfl⟩
    · exact ⟨Q₂, ⟨2, rfl⟩, rfl⟩
    · exact ⟨Q₃, ⟨3, rfl⟩, rfl⟩
  · rintro ⟨w, ⟨i, rfl⟩, rfl⟩
    fin_cases i <;> simp [φ, R]

/-- **Master Complete-Intersection 4-Cut Bound (`Jet4` Step 1 + Step 2 + Step 3 combined):**
    Given a regular anchor factor `F ∣ row5ToAlg f`, three proper cuts `Q₁, Q₂, Q₃` with vanishing
    orders `L₁, L₂, L₃ ≥ 1` on `Γ`, and filtered good 3-folds `V_good` and good surfaces `S_good`
    such that every `γ ∈ Γ` avoids all bad 3-folds `V ∉ V_good` and all bad surfaces `S ∉ S_good`,
    bounds `Γ.card` cleanly as `Set A` (0D Hasse cuts) `+ Set B` (1D Taylor chart with `L₁*L₂*L₃`
    multiplicity deflation via `local_length_4_5D`)! -/
theorem complete_intersection_4_bound
    {w : K1.I → K1.K} {Γ : Finset K1.K} {s : K1.K → Polynomial K1.K}
    (hm : Messages6978 w Γ s)
    (f : Row5) (F : GeoJets5Alg) (hFirr : Irreducible F)
    (hon_f : ∀ γ ∈ Γ, K1_13.atJet f (K1_13.extend (s γ)) = 0)
    (hreg_f : ∀ γ ∈ Γ, RegularAt5 f (K1_13.extend (s γ)))
    (hon_F : ∀ γ ∈ Γ, evalAlg5 (K1_13.extend (s γ)) F = 0)
    (Q₁ Q₂ Q₃ : GeoJets5Alg) (hQ₁ : Q₁ ∉ Ideal.span ({F} : Set GeoJets5Alg))
    (L₁ L₂ L₃ : ℕ) (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂) (hL₃ : 1 ≤ L₃)
    (hord₁ : ∀ γ ∈ Γ, OrderAtAlg5 Q₁ (K1_13.extend (s γ)) L₁)
    (hord₂ : ∀ γ ∈ Γ, OrderAtAlg5 Q₂ (K1_13.extend (s γ)) L₂)
    (hord₃ : ∀ γ ∈ Γ, OrderAtAlg5 Q₃ (K1_13.extend (s γ)) L₃)
    (V_good : Finset (Ideal GeoJets5Alg))
    (hVsub : ∀ V ∈ V_good, V ∈ (Ideal.span ({F} : Set GeoJets5Alg) ⊔ Ideal.span {Q₁}).minimalPrimes)
    (hQ₂ : ∀ V ∈ V_good, Q₂ ∉ V)
    (S_good : Finset (Ideal GeoJets5Alg))
    (hSsub : ∀ S ∈ S_good,
      S ∈ (filterMinimalPrimes (Ideal.span ({F} : Set GeoJets5Alg) ⊔ Ideal.span {Q₁}) V_good ⊔
        Ideal.span {Q₂}).minimalPrimes)
    (hQ₃ : ∀ S ∈ S_good, Q₃ ∉ S)
    (havoidV : ∀ γ ∈ Γ, ∀ V ∈ (Ideal.span ({F} : Set GeoJets5Alg) ⊔ Ideal.span {Q₁}).minimalPrimes,
      V ∉ V_good → jetPoint5Alg (K1_13.extend (s γ)) ∉ MvPolynomial.zeroLocus K1_13_6.GeoField V)
    (havoidS : ∀ γ ∈ Γ,
      ∀ S ∈ (filterMinimalPrimes (Ideal.span ({F} : Set GeoJets5Alg) ⊔ Ideal.span {Q₁}) V_good ⊔
        Ideal.span {Q₂}).minimalPrimes,
      S ∉ S_good → jetPoint5Alg (K1_13.extend (s γ)) ∉ MvPolynomial.zeroLocus K1_13_6.GeoField S) :
    let B := F.totalDegree * Q₁.totalDegree * Q₂.totalDegree * Q₃.totalDegree
    let Mmax := max Q₁.totalDegree (max Q₂.totalDegree Q₃.totalDegree)
    let D_B := B / (L₁ * L₂ * L₃)
    Γ.card ≤ B * Mmax + (82492 * (2 * 133459 * f.totalDegree * D_B) + 46194 * D_B) / 46194 := by
  classical
  intro B Mmax D_B
  let I₁ := Ideal.span ({F} : Set GeoJets5Alg) ⊔ Ideal.span {Q₁}
  let J₁ := filterMinimalPrimes I₁ V_good
  let I₂ := J₁ ⊔ Ideal.span {Q₂}
  let J₂ := filterMinimalPrimes I₂ S_good
  let I₃ := J₂ ⊔ Ideal.span {Q₃}
  have hbez := bezout_4cut_filtered hFirr hQ₁ V_good hQ₂ S_good hQ₃
  -- Every `γ ∈ Γ` lies on some minimal prime `C ∈ I₃.minimalPrimesFinset`!
  have hord_eval {Q : GeoJets5Alg} {S : Polynomial K1_13.Geom} {L : ℕ}
      (hord : OrderAtAlg5 Q S L) (α : Fin 5 →₀ ℕ) (hα : multiOrder α < L) :
      evalAlg5 S (hasseDeriv α Q) = 0 := by
    have h0 : (0 : Fin 5 →₀ ℕ) ∉ (shiftPoly (jetPoint5Alg S) (hasseDeriv α Q)).support := by
      intro hm
      rw [shiftPoly_hasseDeriv] at hm
      have hma := mem_support_hasseDeriv hm
      have hle := hord (0 + α) hma
      rw [zero_add] at hle
      omega
    have hc0 : (shiftPoly (jetPoint5Alg S) (hasseDeriv α Q)).coeff 0 = 0 :=
      MvPolynomial.notMem_support_iff.mp h0
    have heval : evalAlg5 S (hasseDeriv α Q) = (shiftPoly (jetPoint5Alg S) (hasseDeriv α Q)).coeff 0 := by
      rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]
      have hc : (MvPolynomial.eval (0 : Fin 5 → K1_13_6.GeoField)).comp
          (shiftPoly (jetPoint5Alg S)).toRingHom = evalAlg5 S := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [shiftPoly, evalAlg5]
        · intro i; simp [shiftPoly, evalAlg5]
      exact (RingHom.congr_fun hc (hasseDeriv α Q)).symm
    exact heval.trans hc0
  have hγ_on_I₃ (γ : K1.K) (hγ : γ ∈ Γ) :
      jetPoint5Alg (K1_13.extend (s γ)) ∈ MvPolynomial.zeroLocus K1_13_6.GeoField I₃ := by
    let M_γ := RingHom.ker (evalAlg5 (K1_13.extend (s γ)))
    have hMprime : M_γ.IsPrime := RingHom.ker_isPrime _
    have hQ₁0 : evalAlg5 (K1_13.extend (s γ)) Q₁ = 0 := by
      simpa [hasseDeriv_zero] using hord_eval (hord₁ γ hγ) 0 (by simp [multiOrder_zero]; omega)
    have hQ₂0 : evalAlg5 (K1_13.extend (s γ)) Q₂ = 0 := by
      simpa [hasseDeriv_zero] using hord_eval (hord₂ γ hγ) 0 (by simp [multiOrder_zero]; omega)
    have hQ₃0 : evalAlg5 (K1_13.extend (s γ)) Q₃ = 0 := by
      simpa [hasseDeriv_zero] using hord_eval (hord₃ γ hγ) 0 (by simp [multiOrder_zero]; omega)
    have hI₁M : I₁ ≤ M_γ := sup_le
      ((Ideal.span_singleton_le_iff_mem _).mpr (hon_F γ hγ))
      ((Ideal.span_singleton_le_iff_mem _).mpr hQ₁0)
    obtain ⟨V, hVmin, hVM⟩ := Ideal.exists_minimalPrimes_le hI₁M
    have : V.IsPrime := hVmin.1.1
    have hVgood : V ∈ V_good := by
      by_contra hnot
      exact havoidV γ hγ V hVmin hnot (fun g hg => hVM hg)
    have hJ₁M : J₁ ≤ M_γ := by
      intro g hg
      have hgV : g ∈ (I₁.map (algebraMap GeoJets5Alg (Localization.AtPrime V))).comap
          (algebraMap GeoJets5Alg (Localization.AtPrime V)) := by
        simp only [J₁, filterMinimalPrimes, Ideal.mem_iInf] at hg
        exact hg V hVgood hVmin.1.1
      have hIV_le_V : (I₁.map (algebraMap GeoJets5Alg (Localization.AtPrime V))).comap
          (algebraMap GeoJets5Alg (Localization.AtPrime V)) ≤ V := by
        have hle_m : I₁.map (algebraMap GeoJets5Alg (Localization.AtPrime V)) ≤
            maximalIdeal (Localization.AtPrime V) := by
          rw [← Localization.AtPrime.map_eq_maximalIdeal]; exact Ideal.map_mono hVmin.1.2
        exact (Ideal.comap_mono hle_m).trans (by rw [comap_maximalIdeal_atPrime])
      exact hVM (hIV_le_V hgV)
    have hI₂M : I₂ ≤ M_γ := sup_le hJ₁M ((Ideal.span_singleton_le_iff_mem _).mpr hQ₂0)
    obtain ⟨S, hSmin, hSM⟩ := Ideal.exists_minimalPrimes_le hI₂M
    have : S.IsPrime := hSmin.1.1
    have hSgood : S ∈ S_good := by
      by_contra hnot
      exact havoidS γ hγ S hSmin hnot (fun g hg => hSM hg)
    have hJ₂M : J₂ ≤ M_γ := by
      intro g hg
      have hgS : g ∈ (I₂.map (algebraMap GeoJets5Alg (Localization.AtPrime S))).comap
          (algebraMap GeoJets5Alg (Localization.AtPrime S)) := by
        simp only [J₂, filterMinimalPrimes, Ideal.mem_iInf] at hg
        exact hg S hSgood hSmin.1.1
      have hIS_le_S : (I₂.map (algebraMap GeoJets5Alg (Localization.AtPrime S))).comap
          (algebraMap GeoJets5Alg (Localization.AtPrime S)) ≤ S := by
        have hle_m : I₂.map (algebraMap GeoJets5Alg (Localization.AtPrime S)) ≤
            maximalIdeal (Localization.AtPrime S) := by
          rw [← Localization.AtPrime.map_eq_maximalIdeal]; exact Ideal.map_mono hSmin.1.2
        exact (Ideal.comap_mono hle_m).trans (by rw [comap_maximalIdeal_atPrime])
      exact hSM (hIS_le_S hgS)
    have hI₃M : I₃ ≤ M_γ := sup_le hJ₂M ((Ideal.span_singleton_le_iff_mem _).mpr hQ₃0)
    exact fun g hg => hI₃M hg
  -- Active minimal primes `C_all ⊆ I₃.minimalPrimesFinset` that hit at least one `γ ∈ Γ`!
  let hit (C : Ideal GeoJets5Alg) : Finset K1.K :=
    Γ.filter fun γ => jetPoint5Alg (K1_13.extend (s γ)) ∈ MvPolynomial.zeroLocus K1_13_6.GeoField C
  let C_all : Finset (Ideal GeoJets5Alg) :=
    I₃.minimalPrimesFinset.filter fun C => (hit C).Nonempty
  have hcover_all : Γ ⊆ C_all.biUnion hit := by
    intro γ hγ
    let M_γ := RingHom.ker (evalAlg5 (K1_13.extend (s γ)))
    have : M_γ.IsPrime := RingHom.ker_isPrime _
    have hI₃M : I₃ ≤ M_γ := fun g hg => hγ_on_I₃ γ hγ g hg
    obtain ⟨C, hCmin, hCM⟩ := Ideal.exists_minimalPrimes_le hI₃M
    have hγC : γ ∈ hit C := Finset.mem_filter.mpr ⟨hγ, fun g hg => hCM hg⟩
    exact Finset.mem_biUnion.mpr ⟨C, Finset.mem_filter.mpr
      ⟨Ideal.mem_minimalPrimesFinset.mpr hCmin, ⟨γ, hγC⟩⟩, hγC⟩
  -- Every `C ∈ C_all` has `C.height = 4`, `(affineHilbertPolynomial C).natDegree = 1`, `cycleWeight I₃ C ≥ 1`,
  -- AND avoids all `V ∉ V_good` and `S ∉ S_good`!
  have hC_props (C : Ideal GeoJets5Alg) (hC : C ∈ C_all) :
      C ∈ I₃.minimalPrimes ∧ C.height = 4 ∧ (MvPolynomial.affineHilbertPolynomial C).natDegree = 1 ∧
      1 ≤ Koala6978.Jet4.AlgGeo.cycleWeight I₃ C ∧
      (∀ V ∈ I₁.minimalPrimes, V ≤ C → V ∈ V_good) ∧
      (∀ S ∈ I₂.minimalPrimes, S ≤ C → S ∈ S_good) := by
    have hCf := Finset.mem_filter.mp hC
    have hCmin := Ideal.mem_minimalPrimesFinset.mp hCf.1
    have hCp : C.IsPrime := hCmin.1.1
    obtain ⟨γ₀, hγ₀⟩ := hCf.2
    have hγ₀f := Finset.mem_filter.mp hγ₀
    have hCV : ∀ V ∈ I₁.minimalPrimes, V ≤ C → V ∈ V_good := by
      intro V hVmin hVC
      by_contra hnot
      exact havoidV γ₀ hγ₀f.1 V hVmin hnot (fun g hg => hγ₀f.2 g (hVC hg))
    have hCS : ∀ S ∈ I₂.minimalPrimes, S ≤ C → S ∈ S_good := by
      intro S hSmin hSC
      by_contra hnot
      exact havoidS γ₀ hγ₀f.1 S hSmin hnot (fun g hg => hγ₀f.2 g (hSC hg))
    have hFprime : Prime F := UniqueFactorizationMonoid.irreducible_iff_prime.mp hFirr
    have hFsp : (Ideal.span ({F} : Set GeoJets5Alg)).IsPrime :=
      (Ideal.span_singleton_prime hFirr.ne_zero).mpr hFprime
    have hFdim : (MvPolynomial.affineHilbertPolynomial (Ideal.span ({F} : Set GeoJets5Alg))).natDegree = 4 := by
      have hminF : Ideal.span ({F} : Set GeoJets5Alg) ∈ (Ideal.span ({F} : Set GeoJets5Alg)).minimalPrimes :=
        ⟨⟨hFsp, le_rfl⟩, fun _ h _ => h.2⟩
      have h1 := MvPolynomial.natDegree_affineHilbertPolynomial_add_one_of_mem_minimalPrimes_span_singleton
        hFirr.ne_zero hminF
      rw [Nat.card_fin] at h1; omega
    have hJ₂C : J₂ ≤ C := le_sup_left.trans hCmin.1.2
    have hI₂C : I₂ ≤ C := (le_filterMinimalPrimes I₂ S_good).trans hJ₂C
    obtain ⟨S, hSmin, hSC⟩ := Ideal.exists_minimalPrimes_le hI₂C
    have : S.IsPrime := hSmin.1.1
    have hSgood : S ∈ S_good := hCS S hSmin hSC
    have hS_dim : (MvPolynomial.affineHilbertPolynomial S).natDegree = 2 := by
      have hI₁S : I₁ ≤ S := (le_filterMinimalPrimes I₁ V_good).trans (le_sup_left.trans hSmin.1.2)
      obtain ⟨V, hVmin, hVS⟩ := Ideal.exists_minimalPrimes_le hI₁S
      have : V.IsPrime := hVmin.1.1
      have hVgood : V ∈ V_good := hCV V hVmin (hVS.trans hSC)
      have hVdim : (MvPolynomial.affineHilbertPolynomial V).natDegree = 3 := by
        have hdrop := MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hQ₁ hVmin
        omega
      have hJ₁leV : J₁ ≤ V := by
        intro g hg
        simp only [J₁, filterMinimalPrimes, Ideal.mem_iInf] at hg
        have hgV := hg V hVgood hVmin.1.1
        have hle_m : I₁.map (algebraMap GeoJets5Alg (Localization.AtPrime V)) ≤
            maximalIdeal (Localization.AtPrime V) := by
          rw [← Localization.AtPrime.map_eq_maximalIdeal]; exact Ideal.map_mono hVmin.1.2
        exact (comap_maximalIdeal_atPrime V) ▸ (Ideal.comap_mono hle_m hgV)
      have hSminVQ₂ : S ∈ (V ⊔ Ideal.span {Q₂}).minimalPrimes := by
        refine ⟨⟨hSmin.1.1, sup_le hVS (le_sup_right.trans hSmin.1.2)⟩, fun Q hQ hQS => ?_⟩
        exact hSmin.2 ⟨hQ.1, sup_le (hJ₁leV.trans (le_sup_left.trans hQ.2)) (le_sup_right.trans hQ.2)⟩ hQS
      have hdrop2 := MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one (hQ₂ V hVgood) hSminVQ₂
      omega
    have hJ₂leS : J₂ ≤ S := by
      intro g hg
      simp only [J₂, filterMinimalPrimes, Ideal.mem_iInf] at hg
      have hgS := hg S hSgood hSmin.1.1
      have hle_m : I₂.map (algebraMap GeoJets5Alg (Localization.AtPrime S)) ≤
          maximalIdeal (Localization.AtPrime S) := by
        rw [← Localization.AtPrime.map_eq_maximalIdeal]; exact Ideal.map_mono hSmin.1.2
      exact (comap_maximalIdeal_atPrime S) ▸ (Ideal.comap_mono hle_m hgS)
    have hCminSQ₃ : C ∈ (S ⊔ Ideal.span {Q₃}).minimalPrimes := by
      refine ⟨⟨hCp, sup_le hSC (le_sup_right.trans hCmin.1.2)⟩, fun Q hQ hQC => ?_⟩
      exact hCmin.2 ⟨hQ.1, sup_le (hJ₂leS.trans (le_sup_left.trans hQ.2)) (le_sup_right.trans hQ.2)⟩ hQC
    have hCdim : (MvPolynomial.affineHilbertPolynomial C).natDegree = 1 := by
      have hdrop3 := MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one (hQ₃ S hSgood) hCminSQ₃
      omega
    have hCht4 : C.height = 4 := by
      have h5 := prime_natDegree_add_height_toNat_eq_five C
      have hne := prime_height_ne_top_5D C
      rw [← ENat.natCast_toNat hne]; exact_mod_cast (by omega : C.height.toNat = 4)
    have hcw1 : 1 ≤ Koala6978.Jet4.AlgGeo.cycleWeight I₃ C := by
      have hfin : Koala6978.Jet4.AlgGeo.cycleLength I₃ C ≠ ⊤ :=
        (Koala6978.Jet4.AlgGeo.coefficient_budget_any 1 I₃ hbez.1).1 C hCmin
      have hpos : (1 : ℕ∞) ≤ Koala6978.Jet4.AlgGeo.cycleLength I₃ C := by
        unfold Koala6978.Jet4.AlgGeo.cycleLength
        have hle_m : I₃.map (algebraMap GeoJets5Alg (Localization.AtPrime C)) ≤
            maximalIdeal (Localization.AtPrime C) := by
          rw [← Localization.AtPrime.map_eq_maximalIdeal]; exact Ideal.map_mono hCmin.1.2
        have h1 : (1 : ℕ∞) = Module.length (Localization.AtPrime C)
            (IsLocalRing.ResidueField (Localization.AtPrime C)) := by
          rw [Module.length_eq_of_surjective IsLocalRing.residue_surjective, Module.length_eq_one]
        rw [h1]
        exact Module.length_le_of_surjective (Submodule.factor hle_m) (Submodule.factor_surjective hle_m)
      unfold Koala6978.Jet4.AlgGeo.cycleWeight
      rw [dite_eq_left hCp]
      simpa using ENat.toNat_le_toNat hpos hfin
    exact ⟨hCmin, hCht4, hCdim, hcw1, hCV, hCS⟩
  -- Split `C_all` into `Set B` (all 3 `VanishesTo C Q_i L_i`) and `Set A` (at least one fails `VanishesTo`)!
  let C_B := C_all.filter fun C => VanishesTo C Q₁ L₁ ∧ VanishesTo C Q₂ L₂ ∧ VanishesTo C Q₃ L₃
  let C_A := C_all.filter fun C => ¬ (VanishesTo C Q₁ L₁ ∧ VanishesTo C Q₂ L₂ ∧ VanishesTo C Q₃ L₃)
  let Γ_A := C_A.biUnion hit
  let Γ_B := C_B.biUnion hit
  have hcovAB : Γ ⊆ Γ_A ∪ Γ_B := by
    intro γ hγ
    obtain ⟨C, hCC, hγC⟩ := Finset.mem_biUnion.mp (hcover_all hγ)
    by_cases hv : VanishesTo C Q₁ L₁ ∧ VanishesTo C Q₂ L₂ ∧ VanishesTo C Q₃ L₃
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨C, Finset.mem_filter.mpr ⟨hCC, hv⟩, hγC⟩)
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨C, Finset.mem_filter.mpr ⟨hCC, hv⟩, hγC⟩)
  -- Bound `Γ_A.card ≤ B * Mmax`!
  have hΓA : Γ_A.card ≤ B * Mmax := by
    have hpartA (C : Ideal GeoJets5Alg) (hC : C ∈ C_A) :
        ((hit C).card : ℚ) ≤ (Koala6978.Jet4.AlgGeo.cycleWeight I₃ C : ℚ) *
          (MvPolynomial.affineHilbertPolynomial C).coeff 1 * (Mmax : ℚ) := by
      have hCf := Finset.mem_filter.mp hC
      obtain ⟨hCmin, _, hCdim, hcw1, _, _⟩ := hC_props C hCf.1
      have hCp : C.IsPrime := hCmin.1.1
      have hsub : hit C ⊆ Γ := Finset.filter_subset _ _
      -- Extract a proper Hasse derivative `Q_cut ∉ C` of one of `Q₁, Q₂, Q₃` vanishing on `hit C`!
      have hex_cut : ∃ Q_cut : GeoJets5Alg, Q_cut ∉ C ∧ Q_cut.totalDegree ≤ Mmax ∧
          ∀ γ ∈ hit C, evalAlg5 (K1_13.extend (s γ)) Q_cut = 0 := by
        have hfail := hCf.2
        by_cases h1 : VanishesTo C Q₁ L₁
        · by_cases h2 : VanishesTo C Q₂ L₂
          · have h3 : ¬ VanishesTo C Q₃ L₃ := fun h3 => hfail ⟨h1, h2, h3⟩
            obtain ⟨α, hαlt, hαnot, _⟩ := exists_proper_hasse_cut hCp h3
            exact ⟨hasseDeriv α Q₃, hαnot, (hasseDeriv_totalDegree_le α Q₃).trans
              ((le_max_right _ _).trans (le_max_right _ _)),
              fun γ hγ => hord_eval (hord₃ γ (hsub hγ)) α hαlt⟩
          · obtain ⟨α, hαlt, hαnot, _⟩ := exists_proper_hasse_cut hCp h2
            exact ⟨hasseDeriv α Q₂, hαnot, (hasseDeriv_totalDegree_le α Q₂).trans
              ((le_max_left _ _).trans (le_max_right _ _)),
              fun γ hγ => hord_eval (hord₂ γ (hsub hγ)) α hαlt⟩
        · obtain ⟨α, hαlt, hαnot, _⟩ := exists_proper_hasse_cut hCp h1
          exact ⟨hasseDeriv α Q₁, hαnot, (hasseDeriv_totalDegree_le α Q₁).trans (le_max_left _ _),
            fun γ hγ => hord_eval (hord₁ γ (hsub hγ)) α hαlt⟩
      obtain ⟨Q_cut, hQnot, hQdeg, hQon⟩ := hex_cut
      have hzero := zeroDim_cut_card_le_alg5 (hm.mono hsub) hCp hCdim.le hQnot
        (fun γ hγ => (Finset.mem_filter.mp hγ).2) hQon
      have hc1_eq : (MvPolynomial.affineHilbertPolynomial C).coeff 1 = MvPolynomial.affineDegree C := by
        rw [MvPolynomial.affineDegree, hCdim, Polynomial.leadingCoeff, hCdim]; simp
      have hcw1q : (1 : ℚ) ≤ (Koala6978.Jet4.AlgGeo.cycleWeight I₃ C : ℚ) := by exact_mod_cast hcw1
      calc ((hit C).card : ℚ)
          ≤ MvPolynomial.affineDegree C * (Q_cut.totalDegree : ℚ) := hzero
        _ ≤ MvPolynomial.affineDegree C * (Mmax : ℚ) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hQdeg) (MvPolynomial.affineDegree_nonneg C)
        _ = 1 * (MvPolynomial.affineHilbertPolynomial C).coeff 1 * (Mmax : ℚ) := by rw [hc1_eq]; ring
        _ ≤ (Koala6978.Jet4.AlgGeo.cycleWeight I₃ C : ℚ) *
              (MvPolynomial.affineHilbertPolynomial C).coeff 1 * (Mmax : ℚ) := by
            have hnn : 0 ≤ (MvPolynomial.affineHilbertPolynomial C).coeff 1 := by
              rw [hc1_eq]; exact MvPolynomial.affineDegree_nonneg C
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcw1q hnn) (Nat.cast_nonneg _)
    have hq : (Γ_A.card : ℚ) ≤ ((B * Mmax : ℕ) : ℚ) := by
      calc (Γ_A.card : ℚ)
          ≤ ((∑ C ∈ C_A, (hit C).card : ℕ) : ℚ) := by exact_mod_cast Finset.card_biUnion_le
        _ = ∑ C ∈ C_A, ((hit C).card : ℚ) := by push_cast; rfl
        _ ≤ ∑ C ∈ C_A, (Koala6978.Jet4.AlgGeo.cycleWeight I₃ C : ℚ) *
              (MvPolynomial.affineHilbertPolynomial C).coeff 1 * (Mmax : ℚ) := Finset.sum_le_sum hpartA
        _ = (∑ C ∈ C_A, (Koala6978.Jet4.AlgGeo.cycleWeight I₃ C : ℚ) *
              (MvPolynomial.affineHilbertPolynomial C).coeff 1) * (Mmax : ℚ) := (Finset.sum_mul ..).symm
        _ ≤ (∑ C ∈ I₃.minimalPrimesFinset, (Koala6978.Jet4.AlgGeo.cycleWeight I₃ C : ℚ) *
              (MvPolynomial.affineHilbertPolynomial C).coeff 1) * (Mmax : ℚ) := by
            refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) (Nat.cast_nonneg _)
            · intro C hC; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).1
            · intro C hC _
              have hCm := Ideal.mem_minimalPrimesFinset.mp hC
              have hc1_nn : 0 ≤ (MvPolynomial.affineHilbertPolynomial C).coeff 1 := by
                have hle1 : (MvPolynomial.affineHilbertPolynomial C).natDegree ≤ 1 :=
                  (MvPolynomial.natDegree_affineHilbertPolynomial_le_of_le hCm.1.2).trans hbez.1
                by_cases hd1 : (MvPolynomial.affineHilbertPolynomial C).natDegree = 1
                · have := MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos hCm.1.1.ne_top
                  simpa [Polynomial.leadingCoeff, hd1] using this.le
                · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
              exact mul_nonneg (Nat.cast_nonneg _) hc1_nn
        _ ≤ ((F.totalDegree : ℚ) * (Q₁.totalDegree : ℚ) * (Q₂.totalDegree : ℚ) * (Q₃.totalDegree : ℚ)) *
              (Mmax : ℚ) := mul_le_mul_of_nonneg_right hbez.2 (Nat.cast_nonneg _)
        _ = ((B * Mmax : ℕ) : ℚ) := by simp only [B]; push_cast; ring
    exact_mod_cast hq
  -- Bound `∑_{C ∈ C_B} deg(C) ≤ D_B = B / (L₁ * L₂ * L₃)` using `local_length_4_5D`!
  have hsumB : (∑ C ∈ C_B, (MvPolynomial.affineDegree C).ceil.toNat) ≤ D_B ∧ C_B.card ≤ D_B := by
    have hmult (C : Ideal GeoJets5Alg) (hC : C ∈ C_B) :
        L₁ * L₂ * L₃ ≤ Koala6978.Jet4.AlgGeo.cycleWeight I₃ C ∧
        1 ≤ (MvPolynomial.affineDegree C).ceil.toNat ∧
        ((MvPolynomial.affineDegree C).ceil.toNat : ℚ) =
          (MvPolynomial.affineHilbertPolynomial C).coeff 1 := by
      have hCf := Finset.mem_filter.mp hC
      obtain ⟨hCmin, hCht4, hCdim, _, hCV, hCS⟩ := hC_props C hCf.1
      have hCp : C.IsPrime := hCmin.1.1
      obtain ⟨hV₁, hV₂, hV₃⟩ := hCf.2
      have hloc_eq := localize_I3_eq_span_four hFirr hQ₁ V_good hVsub hQ₂ S_good hSsub hQ₃
        hCp hCht4 hCmin hCV hCS
      let Fvec : Fin 4 → GeoJets5Alg := ![F, Q₁, Q₂, Q₃]
      let avec : Fin 4 → ℕ := ![1, L₁, L₂, L₃]
      have hminFvec : C ∈ (Ideal.span (Set.range Fvec)).minimalPrimes := by
        -- Since `(I₃)_C = (span Fvec)_C`, `C` is minimal over `span Fvec`!
        have hle_C : Ideal.span (Set.range Fvec) ≤ C := by
          apply Ideal.span_le.mpr
          rintro _ ⟨i, rfl⟩
          have hmem_loc : algebraMap GeoJets5Alg (Localization.AtPrime C) (Fvec i) ∈
              maximalIdeal (Localization.AtPrime C) := by
            have h1 : algebraMap GeoJets5Alg (Localization.AtPrime C) (Fvec i) ∈
                (Ideal.span (Set.range Fvec)).map (algebraMap GeoJets5Alg (Localization.AtPrime C)) :=
              Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨i, rfl⟩)
            rw [← hloc_eq] at h1
            have h2 : I₃.map (algebraMap GeoJets5Alg (Localization.AtPrime C)) ≤
                maximalIdeal (Localization.AtPrime C) := by
              rw [← Localization.AtPrime.map_eq_maximalIdeal]; exact Ideal.map_mono hCmin.1.2
            exact h2 h1
          exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime C) C _).mp hmem_loc
        refine ⟨⟨hCp, hle_C⟩, fun Q hQ hQC => ?_⟩
        -- Map `Q ≤ C` to `R_C`: `(I₃)_C = (span Fvec)_C ≤ Q_C ≤ m_C`, so since `C ∈ I₃.minimalPrimes`, `Q_C = m_C`, hence `Q = C`!
        have hQmap_p : (Q.map (algebraMap GeoJets5Alg (Localization.AtPrime C))).IsPrime :=
          IsLocalization.isPrime_of_isPrime_disjoint C.primeCompl _ Q hQ.1
            (Set.disjoint_left.mpr fun s hs hsQ => hs (hQC hsQ))
        have hQmap_ge : I₃.map (algebraMap GeoJets5Alg (Localization.AtPrime C)) ≤
            Q.map (algebraMap GeoJets5Alg (Localization.AtPrime C)) := by
          rw [hloc_eq]; exact Ideal.map_mono hQ.2
        have hQcom : (Q.map (algebraMap GeoJets5Alg (Localization.AtPrime C))).comap
            (algebraMap GeoJets5Alg (Localization.AtPrime C)) = Q :=
          comap_map_of_isPrime_disjoint_loc C.primeCompl _ hQ.1
            (Set.disjoint_left.mpr fun s hs hsQ => hs (hQC hsQ))
        have hI₃leQ : I₃ ≤ Q := hQcom ▸ (Ideal.le_comap_map.trans (Ideal.comap_mono hQmap_ge))
        exact hCmin.2 ⟨hQ.1, hI₃leQ⟩ hQC
      have ha_pos : ∀ i : Fin 4, 0 < avec i := by intro i; fin_cases i <;> simp [avec] <;> omega
      have hv_pow : ∀ i : Fin 4, algebraMap GeoJets5Alg (Localization.AtPrime C) (Fvec i) ∈
          maximalIdeal (Localization.AtPrime C) ^ (avec i) := by
        intro i; fin_cases i
        · change algebraMap GeoJets5Alg (Localization.AtPrime C) F ∈
            maximalIdeal (Localization.AtPrime C) ^ 1
          rw [pow_one]
          have hF_in_C : F ∈ C := (le_sup_left : Ideal.span ({F} : Set GeoJets5Alg) ≤ I₁).trans
            ((le_filterMinimalPrimes I₁ V_good).trans ((le_sup_left : J₁ ≤ I₂).trans
              ((le_filterMinimalPrimes I₂ S_good).trans (le_sup_left.trans hCmin.1.2))))
            (Ideal.subset_span (Set.mem_singleton F))
          exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime C) C F).mpr hF_in_C
        · exact mem_maximalIdeal_pow_of_vanishesTo hV₁
        · exact mem_maximalIdeal_pow_of_vanishesTo hV₂
        · exact mem_maximalIdeal_pow_of_vanishesTo hV₃
      have hlen4 := local_length_4_5D hCp hCht4 Fvec avec hminFvec ha_pos hv_pow
      have hprod_eq : ∏ i : Fin 4, avec i = L₁ * L₂ * L₃ := by
        simp [avec, Fin.prod_univ_four, mul_assoc]
      rw [hprod_eq] at hlen4
      have hcl_eq : Koala6978.Jet4.AlgGeo.cycleLength I₃ C =
          Koala6978.Jet4.AlgGeo.cycleLength (Ideal.span (Set.range Fvec)) C := by
        unfold Koala6978.Jet4.AlgGeo.cycleLength
        rw [hloc_eq]
      have hfin : Koala6978.Jet4.AlgGeo.cycleLength I₃ C ≠ ⊤ :=
        (Koala6978.Jet4.AlgGeo.coefficient_budget_any 1 I₃ hbez.1).1 C hCmin
      have hcw_ge : L₁ * L₂ * L₃ ≤ Koala6978.Jet4.AlgGeo.cycleWeight I₃ C := by
        unfold Koala6978.Jet4.AlgGeo.cycleWeight
        rw [dite_eq_left hCp]
        have h1 : ((L₁ * L₂ * L₃ : ℕ) : ℕ∞) ≤ Koala6978.Jet4.AlgGeo.cycleLength I₃ C := hcl_eq ▸ hlen4
        simpa using ENat.toNat_le_toNat h1 hfin
      obtain ⟨d, hd1, had, hceil⟩ := affineDegree_curve_nat_ge_one hCp hCdim
      have hc1_eq : (MvPolynomial.affineHilbertPolynomial C).coeff 1 = MvPolynomial.affineDegree C := by
        rw [MvPolynomial.affineDegree, hCdim, Polynomial.leadingCoeff, hCdim]; simp
      exact ⟨hcw_ge, hceil ▸ hd1, by rw [hceil, hc1_eq, had]⟩
    have hmul_le : (L₁ * L₂ * L₃) * (∑ C ∈ C_B, (MvPolynomial.affineDegree C).ceil.toNat) ≤ B := by
      have hq : (((L₁ * L₂ * L₃) * (∑ C ∈ C_B, (MvPolynomial.affineDegree C).ceil.toNat) : ℕ) : ℚ) ≤ (B : ℚ) := by
        calc (((L₁ * L₂ * L₃) * (∑ C ∈ C_B, (MvPolynomial.affineDegree C).ceil.toNat) : ℕ) : ℚ)
            = ∑ C ∈ C_B, ((L₁ * L₂ * L₃ : ℕ) : ℚ) * ((MvPolynomial.affineDegree C).ceil.toNat : ℚ) := by
              push_cast; rw [Finset.mul_sum]
          _ ≤ ∑ C ∈ C_B, (Koala6978.Jet4.AlgGeo.cycleWeight I₃ C : ℚ) *
                (MvPolynomial.affineHilbertPolynomial C).coeff 1 := by
              refine Finset.sum_le_sum fun C hC => ?_
              obtain ⟨hcw, _, hdeg⟩ := hmult C hC
              rw [hdeg]
              have hnn : 0 ≤ (MvPolynomial.affineHilbertPolynomial C).coeff 1 := by
                rw [← hdeg]; exact Nat.cast_nonneg _
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcw) hnn
          _ ≤ ∑ C ∈ I₃.minimalPrimesFinset, (Koala6978.Jet4.AlgGeo.cycleWeight I₃ C : ℚ) *
                (MvPolynomial.affineHilbertPolynomial C).coeff 1 := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
              · intro C hC; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).1
              · intro C hC _
                have hCm := Ideal.mem_minimalPrimesFinset.mp hC
                have hle1 : (MvPolynomial.affineHilbertPolynomial C).natDegree ≤ 1 :=
                  (MvPolynomial.natDegree_affineHilbertPolynomial_le_of_le hCm.1.2).trans hbez.1
                have hc1_nn : 0 ≤ (MvPolynomial.affineHilbertPolynomial C).coeff 1 := by
                  by_cases hd1 : (MvPolynomial.affineHilbertPolynomial C).natDegree = 1
                  · have := MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos hCm.1.1.ne_top
                    simpa [Polynomial.leadingCoeff, hd1] using this.le
                  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
                exact mul_nonneg (Nat.cast_nonneg _) hc1_nn
          _ ≤ (F.totalDegree : ℚ) * (Q₁.totalDegree : ℚ) * (Q₂.totalDegree : ℚ) * (Q₃.totalDegree : ℚ) := hbez.2
          _ = (B : ℚ) := by simp only [B]; push_cast; ring
      exact_mod_cast hq
    have hLpos : 0 < L₁ * L₂ * L₃ := by positivity
    have hsum_le : (∑ C ∈ C_B, (MvPolynomial.affineDegree C).ceil.toNat) ≤ D_B :=
      (Nat.le_div_iff_mul_le hLpos).mpr (by simpa [mul_comm] using hmul_le)
    have hcard_le : C_B.card ≤ ∑ C ∈ C_B, (MvPolynomial.affineDegree C).ceil.toNat := by
      calc C_B.card = ∑ _ ∈ C_B, 1 := by simp
        _ ≤ ∑ C ∈ C_B, (MvPolynomial.affineDegree C).ceil.toNat :=
            Finset.sum_le_sum fun C hC => (hmult C hC).2.1
    exact ⟨hsum_le, hcard_le.trans hsum_le⟩
  -- Bound `Γ_B.card` via `curve_taylor_chart_bound_5D_alg`!
  have hΓB_sub : Γ_B ⊆ Γ := Finset.biUnion_subset.mpr fun C _ => Finset.filter_subset _ _
  have hΓB_tay := curve_taylor_chart_bound_5D_alg (hm.mono hΓB_sub) f
    (fun γ hγ => hon_f γ (hΓB_sub hγ)) (fun γ hγ => hreg_f γ (hΓB_sub hγ))
    C_B (fun C hC => by
      obtain ⟨hCm, _, hCd, _, _, _⟩ := hC_props C (Finset.mem_filter.mp hC).1
      exact ⟨hCm.1.1, hCd.le⟩)
    (fun γ hγ => by
      obtain ⟨C, hCB, hγC⟩ := Finset.mem_biUnion.mp hγ
      exact ⟨C, hCB, (Finset.mem_filter.mp hγC).2⟩)
  have hΓB : Γ_B.card ≤ (82492 * (2 * 133459 * f.totalDegree * D_B) + 46194 * D_B) / 46194 := by
    have h1 : 46194 * Γ_B.card ≤ 82492 * (2 * 133459 * f.totalDegree * D_B) + 46194 * D_B := by
      have hmul1 := Nat.mul_le_mul_left (82492 * (2 * 133459 * f.totalDegree)) hsumB.1
      have hmul2 := Nat.mul_le_mul_left 46194 hsumB.2
      have h2 : 46194 * Γ_B.card ≤
          82492 * (2 * 133459 * f.totalDegree * ∑ P ∈ C_B, (MvPolynomial.affineDegree P).ceil.toNat) +
            46194 * C_B.card := hΓB_tay
      calc 46194 * Γ_B.card
          ≤ 82492 * (2 * 133459 * f.totalDegree * ∑ P ∈ C_B, (MvPolynomial.affineDegree P).ceil.toNat) +
              46194 * C_B.card := h2
        _ ≤ 82492 * (2 * 133459 * f.totalDegree * D_B) + 46194 * D_B := by
              have ha : 82492 * (2 * 133459 * f.totalDegree * ∑ P ∈ C_B, (MvPolynomial.affineDegree P).ceil.toNat) ≤
                  82492 * (2 * 133459 * f.totalDegree * D_B) := by
                simpa [mul_assoc] using hmul1
              omega
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 46194)).mpr (by simpa [mul_comm] using h1)
  have htot := (Finset.card_le_card hcovAB).trans (Finset.card_union_le Γ_A Γ_B)
  omega

end
end UnmixedFilterAndCompleteIntersection

end Koala6978.Jet4.Descent

-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart041
import ProximityPrize.SubmissionLower.LegacyPart043
import Mathlib.RingTheory.AdicCompletion.Basic
set_option linter.all false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
namespace SurfaceSing7000
open IsLocalRing
open LocalSurface2D7000
open HirzebruchJung7000
open TameAbhyankar7000
open SurfaceAtlas7000
open SurfaceBlowup7000
open PointBlowup7000
open SurfaceInter7000
open EmbeddedSNC7000
open SurfaceCover7000
private local instance instIsLocalRingLocSubalgebra {C K : Type*} [Field C] [Field K] [Algebra C K]
    (A : Subalgebra C K) (p : Ideal A) [p.IsPrime] : IsLocalRing (locSubalgebra A p) :=
  locSubalgebra_isLocalRing A p
private lemma finsupp_sum_apply {α M ι : Type*} [AddCommMonoid M] (s : Finset ι)
    (f : ι → α →₀ M) (a : α) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a :=
  map_sum (Finsupp.applyAddHom a) f s
private lemma subalgebra_val_sum {R A ι : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (S : Subalgebra R A) (s : Finset ι) (f : ι → S) :
    (∑ i ∈ s, f i : S).1 = ∑ i ∈ s, (f i).1 :=
  map_sum S.val f s
private lemma det_blockDiagonal_sigma {R ι : Type*} [CommRing R] [DecidableEq ι]
    {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (M : ∀ i : ι, Matrix (m i) (m i) R) (s : Finset ι) :
    (Matrix.blockDiagonal' (fun i : s => M i.1)).det = ∏ i ∈ s, (M i).det := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have : IsEmpty (Σ i : (∅ : Finset ι), m i.1) := ⟨fun x => (Finset.notMem_empty x.1.1) x.1.2⟩
    rw [Finset.prod_empty, Matrix.det_isEmpty]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ← ih]
    let e : (Σ i : (insert a s : Finset ι), m i.1) ≃ (m a ⊕ Σ i : s, m i.1) :=
      { toFun := fun x =>
          if h : x.1.1 = a then Sum.inl (h ▸ x.2)
          else Sum.inr ⟨⟨x.1.1, (Finset.mem_insert.mp x.1.2).resolve_left h⟩, x.2⟩
        invFun := fun
          | Sum.inl y => ⟨⟨a, Finset.mem_insert_self a s⟩, y⟩
          | Sum.inr ⟨⟨i, hi⟩, y⟩ => ⟨⟨i, Finset.mem_insert_of_mem hi⟩, y⟩
        left_inv := fun ⟨⟨i, hi⟩, y⟩ => by
          by_cases h : i = a
          · subst h; simp
          · simp [h]
        right_inv := fun
          | Sum.inl y => by simp
          | Sum.inr ⟨⟨i, hi⟩, y⟩ => by
            have hne : i ≠ a := fun h => ha (h ▸ hi)
            simp [hne] }
    rw [← Matrix.det_reindex_self e]
    have hblk : Matrix.reindex e e (Matrix.blockDiagonal' fun i : (insert a s : Finset ι) => M i.1) =
        Matrix.fromBlocks (M a) 0 0 (Matrix.blockDiagonal' fun i : s => M i.1) := by
      ext x y
      cases x with
      | inl x =>
        cases y with
        | inl y => simp [e, Matrix.reindex_apply, Matrix.blockDiagonal'_apply]
        | inr y =>
          have hne : a ≠ y.1.1 := fun h => ha (h ▸ y.1.2)
          simp [e, Matrix.reindex_apply, Matrix.blockDiagonal'_apply, hne]
      | inr x =>
        cases y with
        | inl y =>
          have hne : x.1.1 ≠ a := fun h => ha (h ▸ x.1.2)
          simp [e, Matrix.reindex_apply, Matrix.blockDiagonal'_apply, hne]
        | inr y =>
          rcases x with ⟨⟨ix, hix⟩, vx⟩
          rcases y with ⟨⟨iy, hiy⟩, vy⟩
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂,
            Matrix.blockDiagonal'_apply, e, Equiv.coe_fn_symm_mk]
          by_cases hxy : ix = iy
          · subst hxy; simp
          · have hne1 : (⟨ix, Finset.mem_insert_of_mem hix⟩ : (insert a s : Finset ι)) ≠
                ⟨iy, Finset.mem_insert_of_mem hiy⟩ :=
              fun h => hxy (congr_arg (fun z : (insert a s : Finset ι) => z.1) h)
            have hne2 : (⟨ix, hix⟩ : s) ≠ ⟨iy, hiy⟩ :=
              fun h => hxy (congr_arg (fun z : s => z.1) h)
            simp [hne1, hne2]
    rw [hblk, Matrix.det_fromBlocks_zero₁₂]
private lemma alg_basis_transport_ringEquiv {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R B] (e : R ≃+* A) {d : ℕ} (b : Module.Basis (Fin d) R B) :
    letI : Algebra A B := ((algebraMap R B).comp e.symm.toRingHom).toAlgebra
    ∃ b_A : Module.Basis (Fin d) A B,
      (∀ i : Fin d, b_A i = b i) ∧
      Algebra.discr A b_A = e (Algebra.discr R b) := by
  let : Algebra A B := ((algebraMap R B).comp e.symm.toRingHom).toAlgebra
  let b_A : Module.Basis (Fin d) A B :=
    { repr :=
        { toFun := fun z => (b.repr z).mapRange e (map_zero e)
          map_add' := fun z₁ z₂ => by ext i; simp [map_add]
          map_smul' := fun r z => by
            ext i
            have hsm : r • z = (e.symm r) • z := by rw [Algebra.smul_def, Algebra.smul_def]; rfl
            rw [hsm, map_smul]
            simp only [Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply,
              map_mul, RingEquiv.apply_symm_apply]
          invFun := fun f => b.repr.symm (f.mapRange e.symm (map_zero e.symm))
          left_inv := fun z => by
            have : ((b.repr z).mapRange e (map_zero e)).mapRange e.symm (map_zero e.symm) = b.repr z := by
              ext i; simp
            dsimp only; rw [this, LinearEquiv.symm_apply_apply]
          right_inv := fun f => by
            ext i; simp only [LinearEquiv.apply_symm_apply, Finsupp.mapRange_apply, RingEquiv.apply_symm_apply] } }
  have hb_A_apply : ∀ i : Fin d, b_A i = b i := fun i => by
    change b.repr.symm ((Finsupp.single i (1 : A)).mapRange e.symm (map_zero e.symm)) = b i
    have h1 : (Finsupp.single i (1 : A)).mapRange e.symm (map_zero e.symm) = Finsupp.single i (1 : R) := by
      ext j; by_cases h : j = i <;> simp [h]
    rw [h1]
    exact b.repr.injective (by simp)
  have htr : ∀ z : B, Algebra.trace A B z = e (Algebra.trace R B z) := fun z => by
    rw [Algebra.trace_eq_matrix_trace b_A, Algebra.trace_eq_matrix_trace b]
    simp only [Matrix.trace, Matrix.diag, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.leftMulMatrix_apply, Algebra.leftMulMatrix_apply,
      LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, hb_A_apply]
    rfl
  have hdiscr : Algebra.discr A b_A = e (Algebra.discr R b) := by
    simp only [Algebra.discr_def, Algebra.traceMatrix, Matrix.det_apply, Matrix.of_apply, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, Units.smul_def, map_zsmul, map_prod]
    congr 1; refine Finset.prod_congr rfl fun i _ => ?_
    change Algebra.trace A B (b_A (σ i) * b_A i) = e (Algebra.trace R B (b (σ i) * b i))
    rw [hb_A_apply, hb_A_apply, htr]
  exact ⟨b_A, hb_A_apply, hdiscr⟩
section FiniteAlgHelpers
theorem dvr_of_isNoetherian_isLocal_maximalIdeal_span_nzd
    {T : Type*} [CommRing T] [IsNoetherianRing T] [IsLocalRing T]
    {π : T} (hπ0 : π ≠ 0) (hπ_nzd : ∀ x : T, π * x = 0 → x = 0)
    (hmax : maximalIdeal T = Ideal.span ({π} : Set T)) :
    IsDomain T ∧ ∀ [IsDomain T], IsDiscreteValuationRing T := by
  have hπ_mem : π ∈ maximalIdeal T := hmax.symm ▸ Ideal.subset_span rfl
  have hπ_not_unit : ¬ IsUnit π := (IsLocalRing.mem_maximalIdeal π).mp hπ_mem
  have hkrull : ⨅ n : ℕ, maximalIdeal T ^ n = ⊥ :=
    Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal T) (maximalIdeal.isMaximal T).ne_top
  have hpow_span : ∀ n : ℕ, maximalIdeal T ^ n = Ideal.span ({π ^ n} : Set T) := fun n => by
    rw [hmax, Ideal.span_singleton_pow]
  have hpow_nzd : ∀ (n : ℕ) (x : T), π ^ n * x = 0 → x = 0 := fun n => by
    induction n with
    | zero => intro x hx; simpa using hx
    | succ k ih =>
      intro x hx
      rw [pow_succ, mul_assoc] at hx
      exact hπ_nzd x (ih (π * x) hx)

  have hfac : ∀ x : T, x ≠ 0 → ∃ (n : ℕ) (u : T), IsUnit u ∧ x = u * π ^ n := by
    intro x hx0
    have hex_not : ∃ n : ℕ, x ∉ maximalIdeal T ^ n := by
      by_contra hall
      push Not at hall
      have hmem : x ∈ ⨅ n : ℕ, maximalIdeal T ^ n := Ideal.mem_iInf.mpr hall
      rw [hkrull, Ideal.mem_bot] at hmem
      exact hx0 hmem
    classical
    let k := Nat.find hex_not
    have hk_not : x ∉ maximalIdeal T ^ k := Nat.find_spec hex_not
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      apply hk_not
      rw [hk0, pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    have hprev : x ∈ maximalIdeal T ^ (k - 1) := by
      have hlt : k - 1 < k := by omega
      by_contra hnot
      exact Nat.find_min hex_not hlt hnot
    rw [hpow_span, Ideal.mem_span_singleton] at hprev
    obtain ⟨u, hu⟩ := hprev
    have hu_unit : IsUnit u := by
      by_contra hnu
      have hu_m : u ∈ maximalIdeal T := (IsLocalRing.mem_maximalIdeal u).mpr hnu
      rw [hmax, Ideal.mem_span_singleton] at hu_m
      obtain ⟨v, hv⟩ := hu_m
      apply hk_not
      rw [hpow_span, Ideal.mem_span_singleton]
      refine ⟨v, ?_⟩
      rw [hu, hv]
      have hk_eq : k = (k - 1) + 1 := by omega
      conv_rhs => rw [hk_eq, pow_succ]
      ring
    exact ⟨k - 1, u, hu_unit, by rw [hu, mul_comm]⟩
  have hdom : IsDomain T := by
    have hnt : Nontrivial T := inferInstance
    have : NoZeroDivisors T := ⟨fun {a b} hab => by
      by_contra hne
      push Not at hne
      obtain ⟨n, u, hu, rfl⟩ := hfac a hne.1
      obtain ⟨m, v, hv, rfl⟩ := hfac b hne.2
      have h1 : π ^ (n + m) * (u * v) = 0 := by
        rw [pow_add]
        linear_combination hab
      have huv0 : u * v = 0 := hpow_nzd (n + m) (u * v) h1
      exact (hu.mul hv).ne_zero huv0⟩
    exact NoZeroDivisors.to_isDomain T
  refine ⟨hdom, ?_⟩
  intro _
  rw [IsDiscreteValuationRing.iff_pid_with_one_nonzero_prime]
  refine ⟨⟨fun I => ?_⟩, maximalIdeal T, ⟨?_, (maximalIdeal.isMaximal T).isPrime⟩, ?_⟩
  · by_cases hI : I = ⊥
    · exact ⟨0, by rw [hI]; simp⟩
    · have hex : ∃ n : ℕ, π ^ n ∈ I := by
        obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
        obtain ⟨n, u, hu, rfl⟩ := hfac x hx0
        obtain ⟨u', rfl⟩ := hu
        refine ⟨n, ?_⟩
        have hmul : (u'⁻¹ : Tˣ).1 * ((u' : T) * π ^ n) ∈ I := I.mul_mem_left _ hxI
        rwa [← mul_assoc, Units.inv_mul, one_mul] at hmul
      classical
      let n := Nat.find hex
      have hn_mem : π ^ n ∈ I := Nat.find_spec hex
      refine ⟨π ^ n, le_antisymm ?_ (Ideal.span_singleton_le_iff_mem I |>.mpr hn_mem)⟩
      intro x hxI
      by_cases hx0 : x = 0
      · rw [hx0]; exact Submodule.zero_mem _
      · obtain ⟨m, u, hu, rfl⟩ := hfac x hx0
        have hm_mem : π ^ m ∈ I := by
          obtain ⟨u', rfl⟩ := hu
          have h1 := I.mul_mem_left (u'⁻¹ : Tˣ).1 hxI
          rwa [← mul_assoc, Units.inv_mul, one_mul] at h1
        have hnm : n ≤ m := Nat.find_min' hex hm_mem
        rw [Ideal.mem_span_singleton]
        refine ⟨u * π ^ (m - n), ?_⟩
        calc u * π ^ m = u * (π ^ n * π ^ (m - n)) := by rw [← pow_add, Nat.add_sub_of_le hnm]
          _ = π ^ n * (u * π ^ (m - n)) := by ring
  · intro hbot; exact hπ0 (Ideal.mem_bot.mp (hbot ▸ hπ_mem))
  · intro P ⟨hP0, hPpr⟩
    obtain ⟨x, hxP, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
    obtain ⟨n, u, hu, rfl⟩ := hfac x hx0
    have hπn : π ^ n ∈ P := by
      rcases hPpr.mem_or_mem hxP with huP | hπP
      · exact absurd (Ideal.eq_top_of_isUnit_mem P huP hu) hPpr.ne_top
      · exact hπP
    have hπP : π ∈ P := hPpr.mem_of_pow_mem n hπn
    exact le_antisymm (IsLocalRing.le_maximalIdeal hPpr.ne_top)
      (by rw [hmax, Ideal.span_singleton_le_iff_mem]; exact hπP)
lemma isReduced_of_discr_ne_zero {K₀ E : Type*} [Field K₀] [CommRing E] [Algebra K₀ E]
    {d : ℕ} (b : Module.Basis (Fin d) K₀ E) (hdiscr : Algebra.discr K₀ b ≠ 0) :
    IsReduced E := by
  refine ⟨fun x hx => ?_⟩
  have htr : ∀ i : Fin d, Algebra.trace K₀ E (x * b i) = 0 := fun i =>
    (Algebra.isNilpotent_trace_of_isNilpotent ((Commute.all x (b i)).isNilpotent_mul_right hx)).eq_zero

  let v : Fin d → K₀ := fun j => b.repr x j
  have hmulVec : (Algebra.traceMatrix K₀ b).mulVec v = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Algebra.traceMatrix_apply, Algebra.traceForm_apply,
      Pi.zero_apply, v]
    have hx_eq : x = ∑ j : Fin d, b.repr x j • b j := (b.sum_repr x).symm
    have hsum : ∑ j : Fin d, Algebra.trace K₀ E (b i * b j) * b.repr x j =
        Algebra.trace K₀ E (x * b i) := by
      conv_rhs => rw [hx_eq, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_mul_assoc, map_smul, smul_eq_mul, mul_comm (b.repr x j), mul_comm (b j) (b i)]
    rw [hsum, htr i]
  have hdet_u : IsUnit (Algebra.traceMatrix K₀ b).det := isUnit_iff_ne_zero.mpr (by
    change Algebra.discr K₀ b ≠ 0; exact hdiscr)
  have hv0 : v = 0 := by
    have h1 := congr_arg ((Algebra.traceMatrix K₀ b)⁻¹.mulVec) hmulVec
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet_u, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact h1
  rw [← b.sum_repr x]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hj : b.repr x j = 0 := congr_fun hv0 j
  rw [hj, zero_smul]
lemma isMaximal_of_isPrime_of_finiteDimensional {K₀ E : Type*} [Field K₀] [CommRing E] [Algebra K₀ E]
    [FiniteDimensional K₀ E] (P : Ideal E) [P.IsPrime] : P.IsMaximal := by
  have : IsDomain (E ⧸ P) := Ideal.Quotient.isDomain P
  have : FiniteDimensional K₀ (E ⧸ P) := Module.Finite.of_surjective
    (Ideal.Quotient.mkₐ K₀ P).toLinearMap Ideal.Quotient.mk_surjective
  have hfield : IsField (E ⧸ P) :=
    (Algebra.IsIntegral.of_finite K₀ (E ⧸ P)).isField_iff_isField (RingHom.injective (algebraMap K₀ (E ⧸ P)))
      |>.mp (Field.toIsField K₀)
  exact Ideal.Quotient.maximal_ideal_iff_isField_quotient P |>.mpr hfield
private lemma finite_maximal_ideals_of_finiteDimensional {K₀ E : Type*} [Field K₀] [CommRing E]
    [Algebra K₀ E] [FiniteDimensional K₀ E] :
    Set.Finite { P : Ideal E | P.IsMaximal } := by
  classical
  by_contra hinf
  obtain ⟨T, hT_sub, hT_card⟩ :=
    Set.Infinite.exists_subset_card_eq hinf (Module.finrank K₀ E + 1)
  have hle : T.card ≤ Module.finrank K₀ E := by
    let projM : ∀ M : T, E →+* (E ⧸ M.1) := fun M => Ideal.Quotient.mk M.1
    have hsurj : ∀ M : T, ∃ q : E,
        projM M q = 1 ∧ ∀ M' : T, M' ≠ M → projM M' q = 0 := fun M => by
      have hcop : Pairwise fun (M₁ M₂ : T) => IsCoprime M₁.1 M₂.1 := fun M₁ M₂ hne =>
        Ideal.isCoprime_iff_sup_eq.mpr ((hT_sub M₁.2).coprime_of_ne (hT_sub M₂.2)
          (fun h => hne (Subtype.ext h)))
      let v : ∀ M' : T, E ⧸ M'.1 := fun M' => if M' = M then 1 else 0
      obtain ⟨q0, hq0⟩ := (Ideal.quotientInfRingEquivPiQuotient (fun M' : T => M'.1) hcop).surjective v
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q0
      exact ⟨b, by simpa [projM, v] using congr_fun hq0 M,
        fun M' hne => by simpa [projM, v, hne] using congr_fun hq0 M'⟩
    choose e_vec he_one he_zero using hsurj
    have hli : LinearIndependent K₀ e_vec := by
      rw [Fintype.linearIndependent_iff]
      intro g hg M
      have hmap : projM M (∑ M' : T, g M' • e_vec M') = 0 := by rw [hg, map_zero]
      rw [map_sum] at hmap
      have hterm : ∀ M' : T, projM M (g M' • e_vec M') =
          algebraMap K₀ (E ⧸ M.1) (g M') * projM M (e_vec M') := fun M' => by
        rw [Algebra.smul_def, map_mul]; rfl
      simp_rw [hterm] at hmap
      rw [Finset.sum_eq_single M] at hmap
      · rw [he_one M, mul_one] at hmap
        have : Nontrivial (E ⧸ M.1) := Ideal.Quotient.nontrivial_iff.mpr (hT_sub M.2).ne_top
        exact RingHom.injective (algebraMap K₀ (E ⧸ M.1)) (hmap.trans (map_zero _).symm)
      · intro M' _ hne; rw [he_zero M' M hne.symm, mul_zero]
      · intro h; exact absurd (Finset.mem_univ M) h
    simpa [Fintype.card_coe] using hli.fintype_card_le_finrank
  omega
theorem reduced_finite_commAlgebra_equiv_pi_fields {K₀ E : Type*} [Field K₀] [CommRing E]
    [Algebra K₀ E] [FiniteDimensional K₀ E] [IsReduced E] :
    Set.Finite { P : Ideal E | P.IsMaximal } ∧
    ∀ [Fintype { P : Ideal E // P.IsMaximal }],
      Nonempty (E ≃ₐ[K₀] ∀ P : { P : Ideal E // P.IsMaximal }, E ⧸ P.1) := by
  classical
  have hfin_max : Set.Finite { P : Ideal E | P.IsMaximal } :=
    finite_maximal_ideals_of_finiteDimensional (K₀ := K₀) (E := E)
  refine ⟨hfin_max, ?_⟩
  intro _
  have hinf_bot : (⨅ P : { P : Ideal E // P.IsMaximal }, P.1) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Ideal.mem_iInf] at hx
    have hnil : x ∈ nilradical E := by
      rw [nilradical_eq_sInf, Ideal.mem_sInf]
      intro P hP
      have : P.IsPrime := hP
      have hmax : P.IsMaximal := isMaximal_of_isPrime_of_finiteDimensional (K₀ := K₀) P
      exact hx ⟨P, hmax⟩
    exact Ideal.mem_bot.mpr (IsNilpotent.eq_zero hnil)
  have hcop : Pairwise fun (P₁ P₂ : { P : Ideal E // P.IsMaximal }) => IsCoprime P₁.1 P₂.1 :=
    fun P₁ P₂ hne => Ideal.isCoprime_iff_sup_eq.mpr (P₁.2.coprime_of_ne P₂.2 (fun h => hne (Subtype.ext h)))
  let eBot : E ≃+* (E ⧸ (⊥ : Ideal E)) :=
    RingEquiv.ofBijective (Ideal.Quotient.mk ⊥)
      ⟨fun a b h => sub_eq_zero.mp (Ideal.mem_bot.mp (Ideal.Quotient.eq.mp h)), Ideal.Quotient.mk_surjective⟩
  let eRing : E ≃+* ∀ P : { P : Ideal E // P.IsMaximal }, E ⧸ P.1 :=
    (eBot.trans (Ideal.quotEquivOfEq hinf_bot.symm)).trans
      (Ideal.quotientInfRingEquivPiQuotient (fun P : { P : Ideal E // P.IsMaximal } => P.1) hcop)
  refine ⟨{ eRing with commutes' := fun c => funext fun P => rfl }⟩
theorem trace_mem_of_isIntegral_of_discr_ne_zero
    {A K₀ E : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Field K₀] [Algebra A K₀] [IsFractionRing A K₀]
    [CommRing E] [Algebra K₀ E] [Algebra A E] [IsScalarTower A K₀ E]
    {d : ℕ} (b : Module.Basis (Fin d) K₀ E) (hdiscr : Algebra.discr K₀ b ≠ 0)
    {z : E} (hz : IsIntegral A z) :
    Algebra.trace K₀ E z ∈ Set.range (algebraMap A K₀) := by
  classical
  have : FiniteDimensional K₀ E := Module.Finite.of_basis b
  have : IsReduced E := isReduced_of_discr_ne_zero b hdiscr
  obtain ⟨hfin, he⟩ := reduced_finite_commAlgebra_equiv_pi_fields (K₀ := K₀) (E := E)
  let : Fintype { P : Ideal E // P.IsMaximal } := hfin.fintype
  obtain ⟨e⟩ := he
  have htr_sum : Algebra.trace K₀ E z =
      ∑ P : { P : Ideal E // P.IsMaximal }, Algebra.trace K₀ (E ⧸ P.1) (e z P) := by
    rw [← Algebra.trace_eq_of_algEquiv e z]

    have hfin_P : ∀ P : { P : Ideal E // P.IsMaximal }, FiniteDimensional K₀ (E ⧸ P.1) := fun P =>
      Module.Finite.of_surjective (Ideal.Quotient.mkₐ K₀ P.1).toLinearMap Ideal.Quotient.mk_surjective
    let bP : ∀ P : { P : Ideal E // P.IsMaximal }, Module.Basis _ K₀ (E ⧸ P.1) := fun P =>
      Module.Free.chooseBasis K₀ (E ⧸ P.1)
    let : ∀ P : { P : Ideal E // P.IsMaximal },
        Fintype (Module.Free.ChooseBasisIndex K₀ (E ⧸ P.1)) := fun _ => Fintype.ofFinite _
    let bPi : Module.Basis (Σ P : { P : Ideal E // P.IsMaximal },
        Module.Free.ChooseBasisIndex K₀ (E ⧸ P.1)) K₀
        (∀ P : { P : Ideal E // P.IsMaximal }, E ⧸ P.1) :=
      Pi.basis bP
    rw [Algebra.trace_eq_matrix_trace bPi]
    simp only [Matrix.trace, Matrix.diag, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [Algebra.trace_eq_matrix_trace (bP P)]
    simp only [Matrix.trace, Matrix.diag]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.leftMulMatrix_apply, Algebra.leftMulMatrix_apply,
      LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
    change (bPi.repr (e z * bPi ⟨P, i⟩)) ⟨P, i⟩ = ((bP P).repr (e z P * bP P i)) i
    have hmul : e z * bPi ⟨P, i⟩ = Pi.single P (e z P * bP P i) := by
      ext Q
      simp only [Pi.mul_apply, bPi, Pi.basis_apply]
      by_cases hQP : Q = P
      · subst hQP; simp
      · simp [Pi.single_eq_of_ne hQP]
    rw [hmul]
    simp [bPi]
  have hint_tr : IsIntegral A (Algebra.trace K₀ E z) := by
    rw [htr_sum]
    have hterm_int : ∀ P : { P : Ideal E // P.IsMaximal }, IsIntegral A (Algebra.trace K₀ (E ⧸ P.1) (e z P)) := fun P => by
      have : P.1.IsMaximal := P.2
      let : Field (E ⧸ P.1) := Ideal.Quotient.field P.1
      have : FiniteDimensional K₀ (E ⧸ P.1) :=
        Module.Finite.of_surjective (Ideal.Quotient.mkₐ K₀ P.1).toLinearMap Ideal.Quotient.mk_surjective
      have hzP : IsIntegral A (e z P) := by
        obtain ⟨p, hp_mon, hp_eval⟩ := hz
        refine ⟨p, hp_mon, ?_⟩
        let φP : E →+* (E ⧸ P.1) := (Pi.evalRingHom _ P).comp e.toRingHom
        have hcomp : φP.comp (algebraMap A E) = algebraMap A (E ⧸ P.1) := by
          ext a
          change e (algebraMap A E a) P = algebraMap A (E ⧸ P.1) a
          rw [IsScalarTower.algebraMap_apply A K₀ E, e.commutes, IsScalarTower.algebraMap_apply A K₀ (E ⧸ P.1)]
          rfl
        have h1 := congr_arg φP hp_eval
        rw [map_zero, Polynomial.hom_eval₂, hcomp] at h1
        exact h1
      exact Algebra.isIntegral_trace hzP
    have hsum_int : ∀ s : Finset { P : Ideal E // P.IsMaximal },
        IsIntegral A (∑ P ∈ s, Algebra.trace K₀ (E ⧸ P.1) (e z P)) := fun s => by
      induction s using Finset.induction_on with
      | empty => rw [Finset.sum_empty]; exact isIntegral_zero
      | insert P s hPs ih => rw [Finset.sum_insert hPs]; exact (hterm_int P).add ih
    exact hsum_int Finset.univ
  exact IsIntegrallyClosed.isIntegral_iff.mp hint_tr
theorem isField_and_domain_of_local_idempotent_closed
    {K₀ E Q : Type*} [Field K₀] [CommRing E] [Algebra K₀ E] [FiniteDimensional K₀ E] [IsReduced E]
    [CommRing Q] [IsLocalRing Q] (ι : Q →+* E) (hι : Function.Injective ι)
    (hidem : ∀ e : E, e * e = e → e ∈ Set.range ι) :
    IsField E ∧ IsDomain Q := by
  classical
  obtain ⟨hfin, he⟩ := reduced_finite_commAlgebra_equiv_pi_fields (K₀ := K₀) (E := E)
  let : Fintype { P : Ideal E // P.IsMaximal } := hfin.fintype
  obtain ⟨eSplit⟩ := he
  have hntE : Nontrivial E := Function.Injective.nontrivial hι
  have hcard_pos : 0 < Fintype.card { P : Ideal E // P.IsMaximal } := by
    obtain ⟨P, hP⟩ := Ideal.exists_maximal E
    exact Fintype.card_pos_iff.mpr ⟨⟨P, hP⟩⟩
  have hcard_le : Fintype.card { P : Ideal E // P.IsMaximal } ≤ 1 := by
    by_contra hgt
    push Not at hgt
    obtain ⟨P₁, P₂, hne⟩ := Fintype.one_lt_card_iff.mp hgt
    let idemp : E := eSplit.symm (Pi.single P₁ (1 : E ⧸ P₁.1))
    have hid_sq : idemp * idemp = idemp := by
      apply eSplit.injective
      rw [map_mul, AlgEquiv.apply_symm_apply]
      ext P
      by_cases hP : P = P₁
      · subst hP; simp
      · simp [Pi.single_eq_of_ne hP]
    obtain ⟨q, hq⟩ := hidem idemp hid_sq
    have hq_sq : q * q = q := hι (by rw [map_mul, hq, hid_sq])
    have hq_01 : q = 0 ∨ q = 1 := by
      have hmul : q * (1 - q) = 0 := by linear_combination -hq_sq
      by_cases hqu : IsUnit q
      · right
        have h1 : 1 - q = 0 := hqu.mul_right_eq_zero.mp hmul
        exact (sub_eq_zero.mp h1).symm
      · left
        have h1u : IsUnit (1 - q) := by
          have := IsLocalRing.isUnit_or_isUnit_of_add_one (a := q) (b := 1 - q) (by ring)
          exact this.resolve_left hqu
        exact h1u.mul_left_eq_zero.mp hmul
    rcases hq_01 with rfl | rfl
    · rw [map_zero] at hq
      have h1 := congr_fun (congr_arg eSplit hq) P₁
      rw [map_zero, AlgEquiv.apply_symm_apply] at h1
      have : Nontrivial (E ⧸ P₁.1) := Ideal.Quotient.nontrivial_iff.mpr P₁.2.ne_top
      simp at h1
    · rw [map_one] at hq
      have h2 := congr_fun (congr_arg eSplit hq) P₂
      rw [map_one, AlgEquiv.apply_symm_apply] at h2
      have : Nontrivial (E ⧸ P₂.1) := Ideal.Quotient.nontrivial_iff.mpr P₂.2.ne_top
      simp [Pi.single_eq_of_ne hne.symm] at h2
  have hcard_eq : Fintype.card { P : Ideal E // P.IsMaximal } = 1 := by omega
  obtain ⟨P₀⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp hcard_eq
  let : Unique { P : Ideal E // P.IsMaximal } := P₀
  have : (default : { P : Ideal E // P.IsMaximal }).1.IsMaximal :=
    (default : { P : Ideal E // P.IsMaximal }).2
  let : Field (E ⧸ (default : { P : Ideal E // P.IsMaximal }).1) := Ideal.Quotient.field _
  let eF : E ≃+* (E ⧸ (default : { P : Ideal E // P.IsMaximal }).1) :=
    eSplit.toRingEquiv.trans (RingEquiv.piUnique _)
  have hfieldE : IsField E := eF.toMulEquiv.isField (Field.toIsField _)
  have hdomQ : IsDomain Q := by
    let : Field E := hfieldE.toField
    exact Function.Injective.isDomain ι hι
  exact ⟨hfieldE, hdomQ⟩
theorem free_split_of_pi_over_local
    {A B_hat ι : Type*} [CommRing A] [IsLocalRing A] [CommRing B_hat] [Algebra A B_hat]
    {d : ℕ} (b_A : Module.Basis (Fin d) A B_hat)
    [Fintype ι] [DecidableEq ι] (Q : ι → Type*) [∀ i, CommRing (Q i)] [∀ i, Nontrivial (Q i)]
    (e : B_hat ≃+* ∀ i : ι, Q i) :
    letI : ∀ i, Algebra A (Q i) := fun i => ((Pi.evalRingHom Q i).comp (e.toRingHom.comp (algebraMap A B_hat))).toAlgebra
    ∃ (r : ι → ℕ) (b : ∀ i : ι, Module.Basis (Fin (r i)) A (Q i)),
      (∀ i, 1 ≤ r i) ∧ (∑ i : ι, r i = d) ∧
      ∃ u : Aˣ, ∏ i : ι, Algebra.discr A (b i) = (u : A) * Algebra.discr A b_A := by
  classical
  let : ∀ i, Algebra A (Q i) := fun i => ((Pi.evalRingHom Q i).comp (e.toRingHom.comp (algebraMap A B_hat))).toAlgebra
  let eAlg : B_hat ≃ₐ[A] (∀ i : ι, Q i) := { e with commutes' := fun _ => rfl }
  let k := ResidueField A

  have hfin_Q : ∀ i : ι, Module.Finite A (Q i) := fun i => by
    have : Module.Finite A B_hat := Module.Finite.of_basis b_A
    let π_i : B_hat →ₗ[A] Q i :=
      { toFun := fun x => eAlg x i
        map_add' := fun x y => by simp [map_add]
        map_smul' := fun a x => by
          simp only [RingHom.id_apply, Algebra.smul_def, map_mul]
          congr 1 }
    exact Module.Finite.of_surjective π_i fun y =>
      ⟨eAlg.symm (Pi.single i y), by simp [π_i, AlgEquiv.apply_symm_apply]⟩

  let mQ : ∀ i : ι, Submodule A (Q i) := fun i => maximalIdeal A • (⊤ : Submodule A (Q i))
  let Qbar : ι → Type _ := fun i => Q i ⧸ mQ i
  let : ∀ i, Module k (Qbar i) := fun i =>
    { smul := fun c q => Quotient.liftOn' c
        (fun a => a • q)
        (fun a₁ a₂ h => by
          obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
          change Submodule.Quotient.mk (a₁ • y) = Submodule.Quotient.mk (a₂ • y)
          rw [Submodule.Quotient.eq]
          have hsub : a₁ - a₂ ∈ maximalIdeal A := Ideal.Quotient.eq.mp (Quotient.sound h)
          rw [← sub_smul]
          exact Submodule.smul_mem_smul hsub Submodule.mem_top)
      one_smul := fun q => one_smul A q
      mul_smul := fun c₁ c₂ q => by
        induction c₁ using Quotient.inductionOn' with | h a₁ =>
        induction c₂ using Quotient.inductionOn' with | h a₂ =>
        exact mul_smul a₁ a₂ q
      smul_zero := fun c => by
        induction c using Quotient.inductionOn' with | h a => exact smul_zero a
      smul_add := fun c q₁ q₂ => by
        induction c using Quotient.inductionOn' with | h a => exact smul_add a q₁ q₂
      add_smul := fun c₁ c₂ q => by
        induction c₁ using Quotient.inductionOn' with | h a₁ =>
        induction c₂ using Quotient.inductionOn' with | h a₂ =>
        exact add_smul a₁ a₂ q
      zero_smul := fun q => zero_smul A q }
  have hQbar_fin : ∀ i : ι, FiniteDimensional k (Qbar i) := fun i => by
    obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := A) (M := Q i)
    refine Module.Finite.of_fg_top ⟨S.image (Submodule.Quotient.mk (p := mQ i)), ?_⟩
    rw [eq_top_iff]; intro q _
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hy : y ∈ Submodule.span A (S : Set (Q i)) := hS ▸ Submodule.mem_top
    refine Submodule.span_induction
      (p := fun w _ => Submodule.Quotient.mk (p := mQ i) w ∈
        Submodule.span k (S.image (Submodule.Quotient.mk (p := mQ i)) : Set (Qbar i)))
      (fun w hw => Submodule.subset_span (Finset.mem_image_of_mem _ hw))
      (by rw [Submodule.Quotient.mk_zero]; exact Submodule.zero_mem _)
      (fun w₁ w₂ _ _ h₁ h₂ => by rw [Submodule.Quotient.mk_add]; exact Submodule.add_mem _ h₁ h₂)
      (fun a w _ hw => by
        change Submodule.Quotient.mk (p := mQ i) (a • w) ∈ _
        have : Submodule.Quotient.mk (p := mQ i) (a • w) =
            (IsLocalRing.residue A a) • Submodule.Quotient.mk (p := mQ i) w := rfl
        rw [this]; exact Submodule.smul_mem _ _ hw) hy
  have hQbar_nt : ∀ i : ι, Nontrivial (Qbar i) := fun i => by
    rw [Submodule.Quotient.nontrivial_iff]
    intro htop
    have hfg : (⊤ : Submodule A (Q i)).FG := Module.Finite.fg_top
    have hbot : (⊤ : Submodule A (Q i)) = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson (maximalIdeal A) (⊤ : Submodule A (Q i)) hfg
        htop.symm.le (IsLocalRing.ringJacobson_eq_maximalIdeal A).ge
    have h1 : (1 : Q i) ∈ (⊥ : Submodule A (Q i)) := hbot ▸ Submodule.mem_top
    simp at h1

  let r : ι → ℕ := fun i => Module.finrank k (Qbar i)
  have hr_pos : ∀ i : ι, 1 ≤ r i := fun i => by
    have : FiniteDimensional k (Qbar i) := hQbar_fin i
    have : Nontrivial (Qbar i) := hQbar_nt i
    exact Module.finrank_pos
  have hex_lift : ∀ i : ι, ∃ (b_bar : Module.Basis (Fin (r i)) k (Qbar i)) (v : Fin (r i) → Q i),
      ∀ j, Submodule.Quotient.mk (p := mQ i) (v j) = b_bar j := fun i => by
    have : FiniteDimensional k (Qbar i) := hQbar_fin i
    let b_raw := Module.Free.chooseBasis k (Qbar i)
    let : Fintype (Module.Free.ChooseBasisIndex k (Qbar i)) := Fintype.ofFinite _
    have hcard : Fintype.card (Module.Free.ChooseBasisIndex k (Qbar i)) = r i := by
      dsimp only [r]; rw [Module.finrank_eq_card_basis b_raw]
    let b_bar : Module.Basis (Fin (r i)) k (Qbar i) := b_raw.reindex (Fintype.equivFinOfCardEq hcard)
    choose v hv using fun j : Fin (r i) => Submodule.Quotient.mk_surjective (mQ i) (b_bar j)
    exact ⟨b_bar, v, hv⟩
  choose b_bar v hv using hex_lift

  let mB : Submodule A B_hat := maximalIdeal A • (⊤ : Submodule A B_hat)
  let Bbar := B_hat ⧸ mB
  let : Module k Bbar :=
    { smul := fun c q => Quotient.liftOn' c (fun a => a • q) (fun a₁ a₂ h => by
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        change Submodule.Quotient.mk (a₁ • y) = Submodule.Quotient.mk (a₂ • y)
        rw [Submodule.Quotient.eq, ← sub_smul]
        exact Submodule.smul_mem_smul (Ideal.Quotient.eq.mp (Quotient.sound h)) Submodule.mem_top)
      one_smul := fun q => one_smul A q
      mul_smul := fun c₁ c₂ q => by
        induction c₁ using Quotient.inductionOn' with | h a₁ =>
        induction c₂ using Quotient.inductionOn' with | h a₂ => exact mul_smul a₁ a₂ q
      smul_zero := fun c => by induction c using Quotient.inductionOn' with | h a => exact smul_zero a
      smul_add := fun c q₁ q₂ => by induction c using Quotient.inductionOn' with | h a => exact smul_add a q₁ q₂
      add_smul := fun c₁ c₂ q => by
        induction c₁ using Quotient.inductionOn' with | h a₁ =>
        induction c₂ using Quotient.inductionOn' with | h a₂ => exact add_smul a₁ a₂ q
      zero_smul := fun q => zero_smul A q }

  let eBk : Bbar ≃ₗ[k] (Fin d → k) :=
    { toFun := Submodule.liftQ mB
        ({ toFun := fun x j => IsLocalRing.residue A (b_A.repr x j)
           map_add' := fun x y => by ext j; simp [map_add]
           map_smul' := fun a x => by ext j; simp [map_mul] } : B_hat →ₛₗ[IsLocalRing.residue A] (Fin d → k))
        (fun x hx => by
          rw [LinearMap.mem_ker]
          ext j
          change IsLocalRing.residue A (b_A.repr x j) = 0
          rw [IsLocalRing.residue_eq_zero_iff]
          refine Submodule.smul_induction_on hx
            (fun a ha y _ => by
              rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
              exact Ideal.mul_mem_right _ _ ha)
            (fun y₁ y₂ h₁ h₂ => by rw [map_add, Finsupp.add_apply]; exact add_mem h₁ h₂))
      invFun := fun f => Submodule.Quotient.mk
        (∑ j : Fin d, (IsLocalRing.residue_surjective (f j)).choose • b_A j)
      left_inv := fun q => by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        change Submodule.Quotient.mk (∑ j : Fin d,
          (IsLocalRing.residue_surjective (IsLocalRing.residue A (b_A.repr x j))).choose • b_A j) =
          Submodule.Quotient.mk x
        rw [Submodule.Quotient.eq]
        have hdiff : (∑ j : Fin d, (IsLocalRing.residue_surjective (IsLocalRing.residue A (b_A.repr x j))).choose • b_A j) - x =
            ∑ j : Fin d, ((IsLocalRing.residue_surjective (IsLocalRing.residue A (b_A.repr x j))).choose - b_A.repr x j) • b_A j := by
          conv_lhs => arg 2; rw [← b_A.sum_repr x]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => (sub_smul _ _ _).symm
        rw [hdiff]
        refine Submodule.sum_mem _ fun j _ => ?_
        have hmem : (IsLocalRing.residue_surjective (IsLocalRing.residue A (b_A.repr x j))).choose -
            b_A.repr x j ∈ maximalIdeal A := by
          rw [← IsLocalRing.residue_eq_zero_iff, map_sub,
            (IsLocalRing.residue_surjective (IsLocalRing.residue A (b_A.repr x j))).choose_spec, sub_self]
        exact Submodule.smul_mem_smul hmem (Submodule.mem_top : b_A j ∈ (⊤ : Submodule A B_hat))
      right_inv := fun f => by
        ext j
        change IsLocalRing.residue A (b_A.repr (∑ l : Fin d,
          (IsLocalRing.residue_surjective (f l)).choose • b_A l) j) = f j
        rw [map_sum, finsupp_sum_apply, Finset.sum_eq_single j]
        · rw [map_smul, Finsupp.smul_apply, b_A.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
          exact (IsLocalRing.residue_surjective (f j)).choose_spec
        · intro l _ hlj
          rw [map_smul, Finsupp.smul_apply, b_A.repr_self, Finsupp.single_eq_of_ne hlj.symm, smul_zero]
        · intro h; exact absurd (Finset.mem_univ j) h
      map_add' := fun q₁ q₂ => map_add _ q₁ q₂
      map_smul' := fun c q => by
        induction c using Quotient.inductionOn' with | h a =>
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        ext j
        change IsLocalRing.residue A (b_A.repr (a • x) j) =
          IsLocalRing.residue A a * IsLocalRing.residue A (b_A.repr x j)
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul] }

  let eB_pi : Bbar ≃ₗ[k] (∀ i : ι, Qbar i) :=
    { toFun := Submodule.liftQ mB
        ({ toFun := fun x i => Submodule.Quotient.mk (p := mQ i) (eAlg x i)
           map_add' := fun x y => by ext i; simp [map_add]
           map_smul' := fun a x => by
             ext i
             change Submodule.Quotient.mk (p := mQ i) (eAlg (a • x) i) =
               a • Submodule.Quotient.mk (p := mQ i) (eAlg x i)
             rw [map_smul]; rfl } : B_hat →ₗ[A] (∀ i : ι, Qbar i))
        (fun x hx => by
          rw [LinearMap.mem_ker]
          ext i
          refine Submodule.smul_induction_on hx
            (fun a ha y _ => by
              change Submodule.Quotient.mk (p := mQ i) (eAlg (a • y) i) = 0
              rw [map_smul, Submodule.Quotient.mk_eq_zero]
              exact Submodule.smul_mem_smul ha Submodule.mem_top)
            (fun y₁ y₂ h₁ h₂ => by
              change Submodule.Quotient.mk (p := mQ i) (eAlg y₁ i) = 0 at h₁
              change Submodule.Quotient.mk (p := mQ i) (eAlg y₂ i) = 0 at h₂
              change Submodule.Quotient.mk (p := mQ i) (eAlg (y₁ + y₂) i) = 0
              rw [map_add, Pi.add_apply, Submodule.Quotient.mk_add, h₁, h₂, add_zero]))
      invFun := fun f => Submodule.Quotient.mk (p := mB)
        (eAlg.symm fun i => (Submodule.Quotient.mk_surjective (mQ i) (f i)).choose)
      left_inv := fun q => by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        change Submodule.Quotient.mk (p := mB)
          (eAlg.symm fun i => (Submodule.Quotient.mk_surjective (mQ i)
            (Submodule.Quotient.mk (p := mQ i) (eAlg x i))).choose) = Submodule.Quotient.mk x
        rw [Submodule.Quotient.eq]
        have hdiff_i : ∀ i : ι,
            (Submodule.Quotient.mk_surjective (mQ i) (Submodule.Quotient.mk (p := mQ i) (eAlg x i))).choose -
              eAlg x i ∈ mQ i := fun i =>
          (Submodule.Quotient.eq (mQ i)).mp
            (Submodule.Quotient.mk_surjective (mQ i) (Submodule.Quotient.mk (p := mQ i) (eAlg x i))).choose_spec
        have hsum_eq : eAlg.symm (fun i => (Submodule.Quotient.mk_surjective (mQ i)
              (Submodule.Quotient.mk (p := mQ i) (eAlg x i))).choose) - x =
            ∑ i : ι, eAlg.symm (Pi.single i
              ((Submodule.Quotient.mk_surjective (mQ i)
                (Submodule.Quotient.mk (p := mQ i) (eAlg x i))).choose - eAlg x i)) := by
          apply eAlg.injective
          rw [map_sub, AlgEquiv.apply_symm_apply, map_sum]
          ext j
          simp only [Pi.sub_apply, Finset.sum_apply, AlgEquiv.apply_symm_apply]
          rw [Finset.sum_eq_single j]
          · simp
          · intro i _ hij; simp [Pi.single_eq_of_ne hij.symm]
          · intro h; exact absurd (Finset.mem_univ j) h
        rw [hsum_eq]
        refine Submodule.sum_mem _ fun i _ => ?_
        refine Submodule.smul_induction_on (hdiff_i i)
          (fun a ha y _ => by
            have h1 : eAlg.symm (Pi.single i (a • y)) = a • eAlg.symm (Pi.single i y) := by
              apply eAlg.injective; rw [map_smul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
              ext j; by_cases hji : j = i
              · subst hji; simp
              · simp [Pi.single_eq_of_ne hji]
            rw [h1]; exact Submodule.smul_mem_smul ha Submodule.mem_top)
          (fun y₁ y₂ h₁ h₂ => by
            have h1 : eAlg.symm (Pi.single i (y₁ + y₂)) =
                eAlg.symm (Pi.single i y₁) + eAlg.symm (Pi.single i y₂) := by
              apply eAlg.injective; rw [map_add, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply,
                AlgEquiv.apply_symm_apply]; ext j; by_cases hji : j = i
              · subst hji; simp
              · simp [Pi.single_eq_of_ne hji]
            rw [h1]; exact add_mem h₁ h₂)
      right_inv := fun f => by
        ext i
        change Submodule.Quotient.mk (p := mQ i)
          (eAlg (eAlg.symm fun j => (Submodule.Quotient.mk_surjective (mQ j) (f j)).choose) i) = f i
        rw [AlgEquiv.apply_symm_apply]
        exact (Submodule.Quotient.mk_surjective (mQ i) (f i)).choose_spec
      map_add' := fun q₁ q₂ => map_add _ q₁ q₂
      map_smul' := fun c q => by
        induction c using Quotient.inductionOn' with | h a =>
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        ext i
        change Submodule.Quotient.mk (p := mQ i) (eAlg (a • x) i) =
          a • Submodule.Quotient.mk (p := mQ i) (eAlg x i)
        rw [map_smul]; rfl }

  have hsum_r : ∑ i : ι, r i = d := by
    have h1 : Module.finrank k Bbar = d := by
      rw [eBk.finrank_eq, Module.finrank_fin_fun]
    have h2 : Module.finrank k Bbar = Module.finrank k (∀ i : ι, Qbar i) := eB_pi.finrank_eq
    have : ∀ i : ι, FiniteDimensional k (Qbar i) := hQbar_fin
    have : ∀ i : ι, Module.Free k (Qbar i) := fun i => Module.Free.of_divisionRing k (Qbar i)
    rw [Module.finrank_pi_fintype] at h2
    exact h2.symm.trans h1

  let eIdx : (Σ i : ι, Fin (r i)) ≃ Fin d :=
    Fintype.equivFinOfCardEq (by simp only [Fintype.card_sigma, Fintype.card_fin]; exact hsum_r)

  let w : (Σ i : ι, Fin (r i)) → B_hat := fun s => eAlg.symm (Pi.single s.1 (v s.1 s.2))
  let wFin : Fin d → B_hat := fun l => w (eIdx.symm l)

  let P : Matrix (Fin d) (Fin d) A := Matrix.of fun k l => b_A.repr (wFin l) k

  have hP_det_unit : IsUnit P.det := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff]
    have hdet_map : IsLocalRing.residue A P.det = (P.map (IsLocalRing.residue A)).det :=
      RingHom.map_det (IsLocalRing.residue A) P
    rw [hdet_map]

    intro hdet0
    have hker : ∃ c : Fin d → k, c ≠ 0 ∧ (P.map (IsLocalRing.residue A)).mulVec c = 0 := by
      by_contra hall
      push Not at hall
      have hinj : Function.Injective (Matrix.toLin' (P.map (IsLocalRing.residue A))) :=
        (injective_iff_map_eq_zero _).mpr fun c hc => by
          by_contra hc0; exact hall c hc0 hc
      have hbij : Function.Bijective (Matrix.toLin' (P.map (IsLocalRing.residue A))) :=
        ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
      let eLin : (Fin d → k) ≃ₗ[k] (Fin d → k) := LinearEquiv.ofBijective _ hbij
      have h1 : LinearMap.det eLin.toLinearMap * LinearMap.det eLin.symm.toLinearMap = 1 := by
        have hcomp : eLin.toLinearMap.comp eLin.symm.toLinearMap = LinearMap.id := by ext v; simp
        rw [← LinearMap.det_comp, hcomp, LinearMap.det_id]
      have h0' : LinearMap.det eLin.toLinearMap = 0 := by
        change LinearMap.det (Matrix.toLin' (P.map (IsLocalRing.residue A))) = 0
        rw [LinearMap.det_toLin']; exact hdet0
      rw [h0', zero_mul] at h1
      exact zero_ne_one h1
    obtain ⟨c, hc0, hc_mul⟩ := hker

    let cA : Fin d → A := fun l => (IsLocalRing.residue_surjective (c l)).choose
    have hcA : ∀ l, IsLocalRing.residue A (cA l) = c l := fun l =>
      (IsLocalRing.residue_surjective (c l)).choose_spec
    have hBk0 : eBk (Submodule.Quotient.mk (p := mB) (∑ l : Fin d, cA l • wFin l)) = 0 := by
      ext j
      change IsLocalRing.residue A (b_A.repr (∑ l : Fin d, cA l • wFin l) j) = 0
      rw [map_sum, finsupp_sum_apply, map_sum]
      have h1 : (∑ l : Fin d, IsLocalRing.residue A ((b_A.repr (cA l • wFin l)) j)) =
          ((P.map (IsLocalRing.residue A)).mulVec c) j := by
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, P, Matrix.of_apply,
          map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, hcA]
        refine Finset.sum_congr rfl fun l _ => mul_comm _ _
      rw [h1, hc_mul, Pi.zero_apply]
    have hmk0 : Submodule.Quotient.mk (p := mB) (∑ l : Fin d, cA l • wFin l) = 0 :=
      eBk.injective (hBk0.trans (map_zero eBk).symm)
    have hpi0 : eB_pi (Submodule.Quotient.mk (p := mB) (∑ l : Fin d, cA l • wFin l)) = 0 := by
      rw [hmk0, map_zero]

    apply hc0
    ext l
    set s := eIdx.symm l
    have hl : l = eIdx s := (eIdx.apply_symm_apply l).symm
    rw [hl]
    have hi0 := congr_fun hpi0 s.1
    rw [Pi.zero_apply] at hi0
    have hlin : ∑ j : Fin (r s.1), c (eIdx ⟨s.1, j⟩) • b_bar s.1 j = 0 := by
      rw [← hi0]
      change _ = Submodule.mkQ (mQ s.1) (eAlg (∑ l' : Fin d, cA l' • wFin l') s.1)
      rw [map_sum, Finset.sum_apply, map_sum]
      rw [← Fintype.sum_equiv eIdx _ _ (fun _ => rfl), Fintype.sum_sigma]
      rw [Finset.sum_eq_single s.1]
      · refine Finset.sum_congr rfl fun j _ => ?_
        have h1 : eAlg (cA (eIdx ⟨s.1, j⟩) • wFin (eIdx ⟨s.1, j⟩)) s.1 =
            cA (eIdx ⟨s.1, j⟩) • v s.1 j := by
          rw [map_smul, Pi.smul_apply]
          congr 1
          dsimp only [wFin, w]
          rw [eIdx.symm_apply_apply, AlgEquiv.apply_symm_apply]
          simp
        rw [h1]
        change c (eIdx ⟨s.1, j⟩) • b_bar s.1 j = Submodule.Quotient.mk (p := mQ s.1) (cA (eIdx ⟨s.1, j⟩) • v s.1 j)
        rw [← hcA (eIdx ⟨s.1, j⟩), ← hv s.1 j]
        rfl
      · intro i' _ hi'
        refine Finset.sum_eq_zero fun j _ => ?_
        have h1 : eAlg (cA (eIdx ⟨i', j⟩) • wFin (eIdx ⟨i', j⟩)) s.1 = 0 := by
          rw [map_smul, Pi.smul_apply]
          dsimp only [wFin, w]
          rw [eIdx.symm_apply_apply, AlgEquiv.apply_symm_apply, Pi.single_eq_of_ne (Ne.symm hi'), smul_zero]
        rw [h1]; exact Submodule.Quotient.mk_zero _
      · intro h; exact absurd (Finset.mem_univ s.1) h
    have h0 := Fintype.linearIndependent_iff.mp (b_bar s.1).linearIndependent
      (fun j => c (eIdx ⟨s.1, j⟩)) hlin s.2
    exact h0

  have hwFin_eq : wFin = Matrix.vecMul b_A (P.map (algebraMap A B_hat)) := by
    ext l
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, P, Matrix.of_apply]
    conv_lhs => rw [← b_A.sum_repr (wFin l)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, mul_comm]
  let P_inv : Matrix (Fin d) (Fin d) A := P⁻¹
  have hPP_inv : P * P_inv = 1 := Matrix.mul_nonsing_inv P hP_det_unit
  have hP_invP : P_inv * P = 1 := Matrix.nonsing_inv_mul P hP_det_unit

  let bW : Module.Basis (Fin d) A B_hat :=
    Module.Basis.mk (v := wFin)
      (by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have hvec : P.mulVec g = 0 := by
          ext j
          have h0 := congr_arg (fun x => b_A.repr x j) hg
          rw [map_zero, Finsupp.zero_apply, map_sum, finsupp_sum_apply] at h0
          simpa only [Matrix.mulVec, dotProduct, P, Matrix.of_apply, map_smul, Finsupp.smul_apply,
            smul_eq_mul, Pi.zero_apply, mul_comm] using h0
        have hg0 : g = 0 := by
          have h1 := congr_arg P_inv.mulVec hvec
          rwa [Matrix.mulVec_mulVec, hP_invP, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
        intro l; exact congr_fun hg0 l)
      (by
        rw [top_le_iff, eq_top_iff]
        intro x _
        let g : Fin d → A := P_inv.mulVec (fun j => b_A.repr x j)
        have hx : x = ∑ l : Fin d, g l • wFin l := by
          apply b_A.repr.injective
          ext j
          rw [map_sum, finsupp_sum_apply]
          have h1 : (∑ l : Fin d, (b_A.repr (g l • wFin l)) j) = (P.mulVec g) j := by
            simp only [Matrix.mulVec, dotProduct, P, Matrix.of_apply, map_smul, Finsupp.smul_apply,
              smul_eq_mul, mul_comm]
          rw [h1]
          have h2 : P.mulVec g = fun j => b_A.repr x j := by
            dsimp only [g]; rw [Matrix.mulVec_mulVec, hPP_inv, Matrix.one_mulVec]
          exact (congr_fun h2 j).symm
        rw [hx]
        exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩))
  have hbW_apply : ∀ l : Fin d, bW l = wFin l := fun l => Module.Basis.mk_apply _ _ l

  let b : ∀ i : ι, Module.Basis (Fin (r i)) A (Q i) := fun i =>
    Module.Basis.mk (v := v i)
      (by
        rw [Fintype.linearIndependent_iff]
        intro g hg j
        let gFull : Fin d → A := fun l =>
          if h : (eIdx.symm l).1 = i then g (h ▸ (eIdx.symm l).2) else 0
        have hgFull : ∑ l : Fin d, gFull l • bW l = 0 := by
          apply eAlg.injective
          rw [map_zero, map_sum]
          ext i'
          simp only [Finset.sum_apply, Pi.zero_apply]
          rw [← Fintype.sum_equiv eIdx _ _ (fun _ => rfl), Fintype.sum_sigma]
          by_cases hi' : i' = i
          · subst hi'
            rw [Finset.sum_eq_single i']
            · rw [← hg]
              refine Finset.sum_congr rfl fun j' _ => ?_
              have h1 : gFull (eIdx ⟨i', j'⟩) = g j' := by
                dsimp only [gFull]; rw [eIdx.symm_apply_apply]; simp
              rw [h1, hbW_apply, map_smul, Pi.smul_apply]
              congr 1; dsimp only [wFin, w]; rw [eIdx.symm_apply_apply, AlgEquiv.apply_symm_apply]; simp
            · intro i₂ _ hi₂
              refine Finset.sum_eq_zero fun j' _ => ?_
              have h1 : gFull (eIdx ⟨i₂, j'⟩) = 0 := by
                dsimp only [gFull]; rw [eIdx.symm_apply_apply]; simp [hi₂]
              rw [h1, zero_smul, map_zero, Pi.zero_apply]
            · intro h; exact absurd (Finset.mem_univ i') h
          · refine Finset.sum_eq_zero fun i₂ _ => Finset.sum_eq_zero fun j' _ => ?_
            rw [hbW_apply, map_smul, Pi.smul_apply]
            by_cases h2 : i₂ = i
            · subst h2
              dsimp only [wFin, w]; rw [eIdx.symm_apply_apply, AlgEquiv.apply_symm_apply,
                Pi.single_eq_of_ne hi', smul_zero]
            · have h1 : gFull (eIdx ⟨i₂, j'⟩) = 0 := by
                dsimp only [gFull]; rw [eIdx.symm_apply_apply]; simp [h2]
              rw [h1, zero_smul]
        have h0 := Fintype.linearIndependent_iff.mp bW.linearIndependent gFull hgFull (eIdx ⟨i, j⟩)
        dsimp only [gFull] at h0; rw [eIdx.symm_apply_apply] at h0; simpa using h0)
      (by
        rw [top_le_iff, eq_top_iff]
        intro y _
        let x : B_hat := eAlg.symm (Pi.single i y)
        have hx := (bW.sum_repr x).symm
        have hy : y = ∑ j : Fin (r i), bW.repr x (eIdx ⟨i, j⟩) • v i j := by
          have h1 := congr_fun (congr_arg eAlg hx) i
          rw [AlgEquiv.apply_symm_apply, Pi.single_eq_same, map_sum, Finset.sum_apply] at h1
          rw [h1, ← Fintype.sum_equiv eIdx _ _ (fun _ => rfl), Fintype.sum_sigma]
          rw [Finset.sum_eq_single i]
          · refine Finset.sum_congr rfl fun j _ => ?_
            rw [hbW_apply, map_smul, Pi.smul_apply]
            congr 1; dsimp only [wFin, w]; rw [eIdx.symm_apply_apply, AlgEquiv.apply_symm_apply]; simp
          · intro i' _ hi'
            refine Finset.sum_eq_zero fun j _ => ?_
            rw [hbW_apply, map_smul, Pi.smul_apply]
            dsimp only [wFin, w]; rw [eIdx.symm_apply_apply, AlgEquiv.apply_symm_apply,
              Pi.single_eq_of_ne (Ne.symm hi'), smul_zero]
          · intro h; exact absurd (Finset.mem_univ i) h
        rw [hy]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  have hb_apply : ∀ (i : ι) (j : Fin (r i)), b i j = v i j := fun i j => Module.Basis.mk_apply _ _ j

  let bSigma : Module.Basis (Σ i : ι, Fin (r i)) A B_hat := bW.reindex eIdx.symm
  have hbSigma_apply : ∀ s, bSigma s = w s := fun s => by
    simp only [bSigma, Module.Basis.reindex_apply, Equiv.symm_symm, hbW_apply, wFin, eIdx.symm_apply_apply]
  have htr_block : ∀ (s t : Σ i : ι, Fin (r i)),
      Algebra.trace A B_hat (bSigma s * bSigma t) =
        if h : s.1 = t.1 then Algebra.trace A (Q s.1) (b s.1 s.2 * b s.1 (h ▸ t.2)) else 0 := by
    intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    by_cases h12 : i₁ = i₂
    · subst h12
      simp only [↓reduceDIte]
      rw [Algebra.trace_eq_matrix_trace bSigma, Algebra.trace_eq_matrix_trace (b i₁)]
      simp only [Matrix.trace, Matrix.diag, Fintype.sum_sigma]
      rw [Finset.sum_eq_single i₁]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [Algebra.leftMulMatrix_apply, Algebra.leftMulMatrix_apply,
          LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
        have hprod : bSigma ⟨i₁, j₁⟩ * bSigma ⟨i₁, j₂⟩ * bSigma ⟨i₁, j⟩ =
            eAlg.symm (Pi.single i₁ (b i₁ j₁ * b i₁ j₂ * b i₁ j)) := by
          apply eAlg.injective
          rw [map_mul, map_mul, AlgEquiv.apply_symm_apply]
          ext i'
          simp only [Pi.mul_apply, hbSigma_apply, w, AlgEquiv.apply_symm_apply, hb_apply]
          by_cases hi' : i' = i₁
          · subst hi'; simp
          · simp [Pi.single_eq_of_ne hi']
        have hrepr : ∀ y : Q i₁, bSigma.repr (eAlg.symm (Pi.single i₁ y)) ⟨i₁, j⟩ = (b i₁).repr y j := fun y => by
          have hy := ((b i₁).sum_repr y).symm
          have hx : eAlg.symm (Pi.single i₁ y) = ∑ j' : Fin (r i₁), (b i₁).repr y j' • bSigma ⟨i₁, j'⟩ := by
            apply eAlg.injective
            rw [AlgEquiv.apply_symm_apply, map_sum]
            ext i'
            simp only [Finset.sum_apply]
            by_cases hi' : i' = i₁
            · subst hi'
              conv_lhs => rw [Pi.single_eq_same, hy]
              refine Finset.sum_congr rfl fun j' _ => ?_
              rw [map_smul, Pi.smul_apply, hbSigma_apply]
              dsimp only [w]
              rw [AlgEquiv.apply_symm_apply, Pi.single_eq_same, hb_apply]
            · rw [Pi.single_eq_of_ne hi']
              symm; refine Finset.sum_eq_zero fun j' _ => ?_
              rw [map_smul, Pi.smul_apply, hbSigma_apply]
              dsimp only [w]
              rw [AlgEquiv.apply_symm_apply, Pi.single_eq_of_ne hi', smul_zero]
          rw [hx, map_sum, finsupp_sum_apply, Finset.sum_eq_single j]
          · rw [map_smul, Finsupp.smul_apply, bSigma.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
          · intro j' _ hj'
            rw [map_smul, Finsupp.smul_apply, bSigma.repr_self,
              Finsupp.single_eq_of_ne (fun h => hj' (by cases h; rfl)), smul_zero]
          · intro h; exact absurd (Finset.mem_univ j) h
        change bSigma.repr (bSigma ⟨i₁, j₁⟩ * bSigma ⟨i₁, j₂⟩ * bSigma ⟨i₁, j⟩) ⟨i₁, j⟩ =
          (b i₁).repr (b i₁ j₁ * b i₁ j₂ * b i₁ j) j
        rw [hprod, hrepr]
      · intro i' _ hi'
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
        have h0 : bSigma ⟨i₁, j₁⟩ * bSigma ⟨i₁, j₂⟩ * bSigma ⟨i', j⟩ = 0 := by
          apply eAlg.injective
          rw [map_mul, map_mul, map_zero]
          ext i₀
          simp only [Pi.mul_apply, Pi.zero_apply, hbSigma_apply, w, AlgEquiv.apply_symm_apply]
          by_cases h01 : i₀ = i₁
          · subst h01; simp [Pi.single_eq_of_ne (Ne.symm hi')]
          · simp [Pi.single_eq_of_ne h01]
        change bSigma.repr (bSigma ⟨i₁, j₁⟩ * bSigma ⟨i₁, j₂⟩ * bSigma ⟨i', j⟩) ⟨i', j⟩ = 0
        rw [h0, map_zero, Finsupp.zero_apply]
      · intro h; exact absurd (Finset.mem_univ i₁) h
    · simp only [h12, ↓reduceDIte]
      have h0 : bSigma ⟨i₁, j₁⟩ * bSigma ⟨i₂, j₂⟩ = 0 := by
        apply eAlg.injective
        rw [map_mul, map_zero]
        ext i₀
        simp only [Pi.mul_apply, Pi.zero_apply, hbSigma_apply, w, AlgEquiv.apply_symm_apply]
        by_cases h01 : i₀ = i₁
        · subst h01; simp [Pi.single_eq_of_ne h12]
        · simp [Pi.single_eq_of_ne h01]
      rw [h0, map_zero]
  have hdiscr_prod : ∏ i : ι, Algebra.discr A (b i) = Algebra.discr A bSigma := by
    change ∏ i : ι, (Algebra.traceMatrix A (b i)).det = (Algebra.traceMatrix A bSigma).det
    rw [← det_blockDiagonal_sigma (fun i : ι => Algebra.traceMatrix A (b i)) Finset.univ]
    let eUniv : (Σ i : (Finset.univ : Finset ι), Fin (r i.1)) ≃ (Σ i : ι, Fin (r i)) :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun x => ⟨⟨x.1, Finset.mem_univ x.1⟩, x.2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [← Matrix.det_reindex_self eUniv]
    congr 1
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.blockDiagonal'_apply,
      Algebra.traceMatrix_apply, Algebra.traceForm_apply, eUniv, Equiv.coe_fn_symm_mk]
    rw [htr_block ⟨i₁, j₁⟩ ⟨i₂, j₂⟩]
    by_cases h12 : i₁ = i₂
    · subst h12; simp
    · have hne : (⟨i₁, Finset.mem_univ i₁⟩ : (Finset.univ : Finset ι)) ≠ ⟨i₂, Finset.mem_univ i₂⟩ :=
        fun h => h12 (congr_arg Subtype.val h)
      simp [h12, hne]
  have hdiscr_reindex : Algebra.discr A bSigma = Algebra.discr A bW := by
    have hfun : (bSigma : (Σ i : ι, Fin (r i)) → B_hat) = (bW : Fin d → B_hat) ∘ eIdx.symm.symm := by
      ext s; exact Module.Basis.reindex_apply bW eIdx.symm s
    change Algebra.discr A (bSigma : (Σ i : ι, Fin (r i)) → B_hat) = Algebra.discr A (bW : Fin d → B_hat)
    rw [hfun]
    exact Algebra.discr_reindex A bW eIdx.symm
  have hdiscr_bW : Algebra.discr A bW = P.det ^ 2 * Algebra.discr A b_A := by
    have hfun : (bW : Fin d → B_hat) = Matrix.vecMul b_A (P.map (algebraMap A B_hat)) := by
      ext l; rw [hbW_apply]; exact congr_fun hwFin_eq l
    change Algebra.discr A (bW : Fin d → B_hat) = _
    rw [hfun]
    exact Algebra.discr_of_matrix_vecMul (b_A : Fin d → B_hat) P
  refine ⟨r, b, hr_pos, hsum_r, (hP_det_unit.pow 2).unit, ?_⟩
  rw [hdiscr_prod, hdiscr_reindex, hdiscr_bW]
  rfl
theorem adicCompletion_basis_of_free
    {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    (m : Ideal R) {d : ℕ} (b : Module.Basis (Fin d) R B) :
    let I_B : Ideal B := m.map (algebraMap R B)
    ∃ (alg : Algebra (AdicCompletion m R) (AdicCompletion I_B B)),
      letI := alg
      (∀ r : R, algebraMap (AdicCompletion m R) (AdicCompletion I_B B) (AdicCompletion.of m R r) =
        AdicCompletion.of I_B B (algebraMap R B r)) ∧
      ∃ b_hat : Module.Basis (Fin d) (AdicCompletion m R) (AdicCompletion I_B B),
        (∀ i : Fin d, b_hat i = AdicCompletion.of I_B B (b i)) ∧
        Algebra.discr (AdicCompletion m R) b_hat = AdicCompletion.of m R (Algebra.discr R b) := by
  classical
  let I_B : Ideal B := m.map (algebraMap R B)
  let R_hat := AdicCompletion m R
  let B_hat := AdicCompletion I_B B
  have hle_pow : ∀ n : ℕ, m ^ n ≤ (I_B ^ n).comap (algebraMap R B) := fun n => by
    have h1 : (m ^ n).map (algebraMap R B) = I_B ^ n := Ideal.map_pow (algebraMap R B) m n
    exact Ideal.map_le_iff_le_comap.mp h1.le

  have hcompat_φ : ∀ {n₁ n₂ : ℕ} (h : n₁ ≤ n₂),
      (Ideal.Quotient.factorPow I_B h).comp
        ((Ideal.quotientMap (I_B ^ n₂) (algebraMap R B) (hle_pow n₂)).comp
          (AdicCompletion.evalₐ m n₂).toRingHom) =
        (Ideal.quotientMap (I_B ^ n₁) (algebraMap R B) (hle_pow n₁)).comp
          (AdicCompletion.evalₐ m n₁).toRingHom := fun {n₁ n₂} h => by
    apply RingHom.ext; intro x
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ m n₂ x)
    have hcomp : Ideal.Quotient.factorPow m h (AdicCompletion.evalₐ m n₂ x) = AdicCompletion.evalₐ m n₁ x := by
      induction x using AdicCompletion.induction_on with
      | h y => rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk]; exact AdicCompletion.Ideal.mk_eq_mk m h y
    rw [← hcomp, ← hr]; rfl
  let φ : R_hat →+* B_hat := AdicCompletion.liftRingHom I_B _ hcompat_φ
  let alg : Algebra R_hat B_hat := φ.toAlgebra
  let : Algebra R_hat B_hat := alg
  have hφ_of : ∀ r : R, algebraMap R_hat B_hat (AdicCompletion.of m R r) =
      AdicCompletion.of I_B B (algebraMap R B r) := fun r => by
    apply AdicCompletion.ext_evalₐ; intro n
    change AdicCompletion.evalₐ I_B n (φ (AdicCompletion.of m R r)) = _
    dsimp only [φ]
    rw [AdicCompletion.evalₐ_liftRingHom I_B _ hcompat_φ n, AdicCompletion.evalₐ_of]
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AdicCompletion.evalₐ_of]
    rfl

  have hmem_pow_iff : ∀ (n : ℕ) (x : B), x ∈ I_B ^ n ↔ ∀ i : Fin d, b.repr x i ∈ m ^ n := fun n x => by
    have hpow : I_B ^ n = (m ^ n).map (algebraMap R B) := (Ideal.map_pow (algebraMap R B) m n).symm
    rw [hpow]
    constructor
    · intro hx
      refine Submodule.span_induction (p := fun y _ => ∀ i : Fin d, b.repr y i ∈ m ^ n)
        (fun y hy i => by
          obtain ⟨a, ha, rfl⟩ := hy
          have h1 : algebraMap R B a = a • (1 : B) := by rw [Algebra.smul_def, mul_one]
          rw [h1, map_smul, Finsupp.smul_apply, smul_eq_mul]
          exact Ideal.mul_mem_right _ _ ha)
        (fun i => by rw [map_zero, Finsupp.zero_apply]; exact Submodule.zero_mem _)
        (fun y₁ y₂ _ _ h₁ h₂ i => by rw [map_add, Finsupp.add_apply]; exact add_mem (h₁ i) (h₂ i))
        (fun c y _ hy i => by
          have hy_sum : c * y = ∑ k : Fin d, b.repr y k • (c * b k) := by
            conv_lhs => rw [← b.sum_repr y]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => Algebra.mul_smul_comm _ _ _
          change b.repr (c * y) i ∈ m ^ n
          rw [hy_sum, map_sum, finsupp_sum_apply]
          refine Submodule.sum_mem _ fun k _ => ?_
          rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
          exact Ideal.mul_mem_right _ _ (hy k)) hx
    · intro hall
      rw [← b.sum_repr x]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [Algebra.smul_def]
      exact Ideal.mul_mem_right (b i) _ (Ideal.mem_map_of_mem (algebraMap R B) (hall i))

  let coord_n : ∀ (i : Fin d) (n : ℕ), (B ⧸ I_B ^ n) →+ (R ⧸ m ^ n) := fun i n =>
    QuotientAddGroup.lift (I_B ^ n).toAddSubgroup
      ((Ideal.Quotient.mk (m ^ n)).toAddMonoidHom.comp ((Finsupp.applyAddHom i).comp b.repr.toAddMonoidHom))
      (fun x hx => by
        change Ideal.Quotient.mk (m ^ n) (b.repr x i) = 0
        exact (Ideal.Quotient.eq_zero_iff_mem).mpr ((hmem_pow_iff n x).mp hx i))
  have hcoord_mk : ∀ (i : Fin d) (n : ℕ) (x : B),
      coord_n i n (Ideal.Quotient.mk (I_B ^ n) x) = Ideal.Quotient.mk (m ^ n) (b.repr x i) := fun _ _ _ => rfl
  let coord : ∀ i : Fin d, B_hat → R_hat := fun i z =>
    let f : ℕ → R := fun n => (Ideal.Quotient.mk_surjective (coord_n i n (AdicCompletion.evalₐ I_B n z))).choose
    AdicCompletion.mk m R
      ⟨f, fun {n₁ n₂} h => by
          rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq]
          have h1 : Ideal.Quotient.mk (m ^ n₁) (f n₁) = coord_n i n₁ (AdicCompletion.evalₐ I_B n₁ z) :=
            (Ideal.Quotient.mk_surjective (coord_n i n₁ (AdicCompletion.evalₐ I_B n₁ z))).choose_spec
          have h2 : Ideal.Quotient.mk (m ^ n₂) (f n₂) = coord_n i n₂ (AdicCompletion.evalₐ I_B n₂ z) :=
            (Ideal.Quotient.mk_surjective (coord_n i n₂ (AdicCompletion.evalₐ I_B n₂ z))).choose_spec
          have hcomp : Ideal.Quotient.factorPow I_B h (AdicCompletion.evalₐ I_B n₂ z) = AdicCompletion.evalₐ I_B n₁ z := by
            induction z using AdicCompletion.induction_on with
            | h y => rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk]; exact AdicCompletion.Ideal.mk_eq_mk I_B h y
          obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I_B n₂ z)
          have hx1 : AdicCompletion.evalₐ I_B n₁ z = Ideal.Quotient.mk (I_B ^ n₁) x := by
            rw [← hcomp, ← hx]; rfl
          rw [hx1, hcoord_mk] at h1
          rw [← hx, hcoord_mk] at h2
          have h2' : Ideal.Quotient.mk (m ^ n₁) (f n₂) = Ideal.Quotient.mk (m ^ n₁) (b.repr x i) :=
            congr_arg (Ideal.Quotient.factorPow m h) h2
          exact h1.trans h2'.symm⟩
  have hcoord_eval : ∀ (i : Fin d) (n : ℕ) (z : B_hat),
      AdicCompletion.evalₐ m n (coord i z) = coord_n i n (AdicCompletion.evalₐ I_B n z) := fun i n z =>
    (AdicCompletion.evalₐ_mk m n _).trans
      (Ideal.Quotient.mk_surjective (coord_n i n (AdicCompletion.evalₐ I_B n z))).choose_spec
  let eCoord : B_hat ≃ₗ[R_hat] (Fin d → R_hat) :=
    { toFun := fun z i => coord i z
      invFun := fun f => ∑ i : Fin d, f i • AdicCompletion.of I_B B (b i)
      map_add' := fun z₁ z₂ => by
        funext i; apply AdicCompletion.ext_evalₐ; intro n
        rw [Pi.add_apply, map_add, hcoord_eval, hcoord_eval, hcoord_eval, map_add, map_add]
      map_smul' := fun c z => by
        funext i; apply AdicCompletion.ext_evalₐ; intro n
        rw [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, map_mul, hcoord_eval, hcoord_eval]
        obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ m n c)
        obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I_B n z)
        have hφc : AdicCompletion.evalₐ I_B n (φ c) = Ideal.Quotient.mk (I_B ^ n) (algebraMap R B r) := by
          dsimp only [φ]
          rw [AdicCompletion.evalₐ_liftRingHom I_B _ hcompat_φ n c]
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← hr]
          rfl
        have hcz : AdicCompletion.evalₐ I_B n (c • z) = Ideal.Quotient.mk (I_B ^ n) (r • x) := by
          rw [Algebra.smul_def, map_mul]
          change AdicCompletion.evalₐ I_B n (φ c) * AdicCompletion.evalₐ I_B n z = _
          rw [hφc, ← hx, ← map_mul, ← Algebra.smul_def]
        rw [hcz, hcoord_mk, ← hx, hcoord_mk, ← hr, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul]
      left_inv := fun z => by
        apply AdicCompletion.ext_evalₐ; intro n
        obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I_B n z)
        rw [map_sum]
        have hterm : ∀ i : Fin d, AdicCompletion.evalₐ I_B n (coord i z • AdicCompletion.of I_B B (b i)) =
            Ideal.Quotient.mk (I_B ^ n) (b.repr x i • b i) := fun i => by
          rw [Algebra.smul_def, map_mul, AdicCompletion.evalₐ_of]
          have hφi : AdicCompletion.evalₐ I_B n (φ (coord i z)) =
              Ideal.Quotient.mk (I_B ^ n) (algebraMap R B (b.repr x i)) := by
            dsimp only [φ]
            rw [AdicCompletion.evalₐ_liftRingHom I_B _ hcompat_φ n (coord i z)]
            simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
              hcoord_eval, ← hx, hcoord_mk]
            rfl
          change AdicCompletion.evalₐ I_B n (φ (coord i z)) * Ideal.Quotient.mk (I_B ^ n) (b i) = _
          rw [hφi, ← map_mul, ← Algebra.smul_def]
        simp_rw [hterm]
        rw [← map_sum, b.sum_repr x, hx]
      right_inv := fun f => by
        funext i; apply AdicCompletion.ext_evalₐ; intro n
        rw [hcoord_eval, map_sum, map_sum]
        choose r hr using fun j : Fin d => Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ m n (f j))
        have hterm : ∀ j : Fin d, coord_n i n (AdicCompletion.evalₐ I_B n (f j • AdicCompletion.of I_B B (b j))) =
            if j = i then AdicCompletion.evalₐ m n (f i) else 0 := fun j => by
          rw [Algebra.smul_def, map_mul, AdicCompletion.evalₐ_of]
          have hφj : AdicCompletion.evalₐ I_B n (φ (f j)) = Ideal.Quotient.mk (I_B ^ n) (algebraMap R B (r j)) := by
            dsimp only [φ]
            rw [AdicCompletion.evalₐ_liftRingHom I_B _ hcompat_φ n (f j)]
            simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← hr j]
            rfl
          change coord_n i n (AdicCompletion.evalₐ I_B n (φ (f j)) * Ideal.Quotient.mk (I_B ^ n) (b j)) = _
          rw [hφj, ← map_mul, ← Algebra.smul_def, hcoord_mk, map_smul, Finsupp.smul_apply,
            b.repr_self, smul_eq_mul]
          by_cases hji : j = i
          · subst hji; rw [Finsupp.single_eq_same, mul_one, hr j]; simp
          · rw [Finsupp.single_eq_of_ne (Ne.symm hji), mul_zero, map_zero]; simp [hji]
        simp_rw [hterm]
        simp }
  let b_hat : Module.Basis (Fin d) R_hat B_hat :=
    Module.Basis.ofEquivFun eCoord
  have hb_hat_apply : ∀ i : Fin d, b_hat i = AdicCompletion.of I_B B (b i) := fun i => by
    have h1 : b_hat i = eCoord.symm (Pi.single (M := fun _ : Fin d => R_hat) i (1 : R_hat)) :=
      congr_fun (Module.Basis.coe_ofEquivFun eCoord) i
    rw [h1]
    change ∑ j : Fin d, (Pi.single (M := fun _ : Fin d => R_hat) i (1 : R_hat) j) • AdicCompletion.of I_B B (b j) = _
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hof_mul_B : ∀ x y : B, AdicCompletion.of I_B B (x * y) =
      AdicCompletion.of I_B B x * AdicCompletion.of I_B B y := fun x y => by
    apply AdicCompletion.ext_evalₐ; intro n
    rw [AdicCompletion.evalₐ_of, map_mul, map_mul, AdicCompletion.evalₐ_of, AdicCompletion.evalₐ_of]
  have hof_mul_R : ∀ x y : R, AdicCompletion.of m R (x * y) =
      AdicCompletion.of m R x * AdicCompletion.of m R y := fun x y => by
    apply AdicCompletion.ext_evalₐ; intro n
    rw [AdicCompletion.evalₐ_of, map_mul, map_mul, AdicCompletion.evalₐ_of, AdicCompletion.evalₐ_of]
  have hof_one_R : AdicCompletion.of m R 1 = 1 := by
    apply AdicCompletion.ext_evalₐ; intro n
    rw [AdicCompletion.evalₐ_of, map_one, map_one]
  let ofRing_R : R →+* R_hat :=
    { toFun := AdicCompletion.of m R
      map_one' := hof_one_R
      map_mul' := hof_mul_R
      map_zero' := map_zero _
      map_add' := map_add _ }
  have htr : ∀ x : B, Algebra.trace R_hat B_hat (AdicCompletion.of I_B B x) =
      AdicCompletion.of m R (Algebra.trace R B x) := fun x => by
    rw [Algebra.trace_eq_matrix_trace b_hat, Algebra.trace_eq_matrix_trace b]
    simp only [Matrix.trace, Matrix.diag, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.leftMulMatrix_apply, Algebra.leftMulMatrix_apply,
      LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
    change b_hat.repr (AdicCompletion.of I_B B x * b_hat i) i = AdicCompletion.of m R (b.repr (x * b i) i)
    rw [hb_hat_apply, ← hof_mul_B, Module.Basis.ofEquivFun_repr_apply]
    change coord i (AdicCompletion.of I_B B (x * b i)) = AdicCompletion.of m R (b.repr (x * b i) i)
    apply AdicCompletion.ext_evalₐ; intro n
    rw [hcoord_eval, AdicCompletion.evalₐ_of, AdicCompletion.evalₐ_of, hcoord_mk]
  have hdiscr : Algebra.discr R_hat b_hat = AdicCompletion.of m R (Algebra.discr R b) := by
    change Algebra.discr R_hat b_hat = ofRing_R (Algebra.discr R b)
    simp only [Algebra.discr_def, Algebra.traceMatrix, Matrix.det_apply, Matrix.of_apply, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, Units.smul_def, map_zsmul, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    change Algebra.trace R_hat B_hat (b_hat (σ i) * b_hat i) =
      AdicCompletion.of m R (Algebra.trace R B (b (σ i) * b i))
    rw [hb_hat_apply, hb_hat_apply, ← hof_mul_B, htr]
  exact ⟨alg, hφ_of, b_hat, hb_hat_apply, hdiscr⟩
end FiniteAlgHelpers
section BranchDivisorAndSNC
variable {C K : Type*} [Field C] [IsAlgClosed C] [Field K] [Algebra C K]
variable [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
variable [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K]
open scoped Classical in
private lemma snc_local_params_refined (Y : SmoothProjSurface C (K0Field C))
    (Γ_Y : Finset Y.toProjModel.PrimeDiv) (hsnc : IsSNCDivisor Y Γ_Y)
    (P : Y.toProjModel.ClosedPt) :
    ∃ (u v : P.1),
      maximalIdeal P.1 = Ideal.span ({u, v} : Set P.1) ∧
      (∀ D ∈ Γ_Y, P.onDiv D →
        Ideal.span ({localEq Y P D} : Set P.1) = Ideal.span ({u} : Set P.1) ∨
        Ideal.span ({localEq Y P D} : Set P.1) = Ideal.span ({v} : Set P.1)) ∧
      ((Γ_Y.filter fun D => P.onDiv D).card ≤ 1 →
        ∀ D ∈ Γ_Y, P.onDiv D →
          Ideal.span ({localEq Y P D} : Set P.1) = Ideal.span ({u} : Set P.1)) := by
  classical
  let F := Γ_Y.filter fun D => P.onDiv D
  obtain ⟨u, v, hmax, hspan⟩ := snc_local_params Y Γ_Y hsnc P
  by_cases h0 : F.card = 0
  · refine ⟨u, v, hmax, hspan, fun _ D hD hPD => ?_⟩
    have : 0 < F.card := Finset.card_pos.mpr ⟨D, Finset.mem_filter.mpr ⟨hD, hPD⟩⟩
    omega
  · by_cases h1 : F.card = 1
    · obtain ⟨D₁, hF1⟩ := Finset.card_eq_one.mp h1
      have hD₁_mem : D₁ ∈ F := hF1.symm ▸ Finset.mem_singleton_self D₁
      have hD₁_Γ : D₁ ∈ Γ_Y := (Finset.mem_filter.mp hD₁_mem).1
      have hD₁_P : P.onDiv D₁ := (Finset.mem_filter.mp hD₁_mem).2
      rcases hspan D₁ hD₁_Γ hD₁_P with hD₁_u | hD₁_v
      · refine ⟨u, v, hmax, hspan, fun _ D hD hPD => ?_⟩
        have hEq : D = D₁ := Finset.mem_singleton.mp (hF1 ▸ Finset.mem_filter.mpr ⟨hD, hPD⟩)
        subst hEq; exact hD₁_u
      · refine ⟨v, u, by rw [hmax, Set.pair_comm], fun D hD hPD => (hspan D hD hPD).symm,
          fun _ D hD hPD => ?_⟩
        have hEq : D = D₁ := Finset.mem_singleton.mp (hF1 ▸ Finset.mem_filter.mpr ⟨hD, hPD⟩)
        subst hEq; exact hD₁_v
    · exact ⟨u, v, hmax, hspan, fun hle => by dsimp only [F] at h0 h1; omega⟩
private lemma ufd_eq_unit_mul_pow_pair {R : Type*} [CommRing R] [IsSmoothLocal2D R]
    {u v δ : R} (_hu_pr : Prime u) (_hv_pr : Prime v) (hδ0 : δ ≠ 0)
    (havoid : ∀ (q : Ideal R) [q.IsPrime], q.height = 1 →
      q ≠ Ideal.span ({u} : Set R) → q ≠ Ideal.span ({v} : Set R) → δ ∉ q) :
    ∃ (unit : Rˣ) (a c : ℕ), δ = (unit : R) * u ^ a * v ^ c := by
  have : UniqueFactorizationMonoid R := IsSmoothLocal2D.ufd_of_smoothLocal2D
  obtain ⟨f, hf_pr, hf_ass⟩ := UniqueFactorizationMonoid.exists_prime_factors δ hδ0

  have hfac_uv : ∀ p ∈ f, Associated p u ∨ Associated p v := fun p hp => by
    have hp_pr : Prime p := hf_pr p hp
    let q : Ideal R := Ideal.span ({p} : Set R)
    have hq_pr : q.IsPrime := (Ideal.span_singleton_prime hp_pr.ne_zero).mpr hp_pr
    have hq_ht : q.height = 1 := (IsSmoothLocal2D.height_eq_one_iff q).mpr
      ⟨mt Ideal.span_singleton_eq_bot.mp hp_pr.ne_zero, fun hmax => by
        have hsf := IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)
        rw [IsSmoothLocal2D.ringKrullDim_eq_two (R := R)] at hsf
        have hle1 : q.spanFinrank ≤ 1 := by
          calc q.spanFinrank ≤ ({p} : Set R).ncard :=
                Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_singleton p)
            _ = 1 := Set.ncard_singleton p
        have hsf_nat : (maximalIdeal R).spanFinrank = 2 := by exact_mod_cast hsf
        rw [hmax] at hle1; omega⟩
    have hδ_q : δ ∈ q := by
      rw [Ideal.mem_span_singleton]
      exact (Multiset.dvd_prod hp).trans hf_ass.dvd
    by_cases hqu : q = Ideal.span ({u} : Set R)
    · left; exact Ideal.span_singleton_eq_span_singleton.mp hqu
    · by_cases hqv : q = Ideal.span ({v} : Set R)
      · right; exact Ideal.span_singleton_eq_span_singleton.mp hqv
      · exact absurd hδ_q (havoid q hq_ht hqu hqv)
  have hind : ∀ (m : Multiset R), (∀ p ∈ m, Associated p u ∨ Associated p v) →
      ∃ (w : Rˣ) (a c : ℕ), m.prod = (w : R) * u ^ a * v ^ c := fun m => by
    induction m using Multiset.induction_on with
    | empty => intro _; exact ⟨1, 0, 0, by simp⟩
    | cons p s ih =>
      intro hps
      obtain ⟨w, a, c, hs⟩ := ih fun q hq => hps q (Multiset.mem_cons_of_mem hq)
      rw [Multiset.prod_cons, hs]
      rcases hps p (Multiset.mem_cons_self p s) with ⟨u', hu'⟩ | ⟨v', hv'⟩
      · refine ⟨u'⁻¹ * w, a + 1, c, ?_⟩
        have hp : p = (u'⁻¹ : Rˣ).1 * u := by
          have := congr_arg (fun z => (u'⁻¹ : Rˣ).1 * z) hu'
          simpa [mul_left_comm] using this
        rw [hp, pow_succ, Units.val_mul]; ring
      · refine ⟨v'⁻¹ * w, a, c + 1, ?_⟩
        have hp : p = (v'⁻¹ : Rˣ).1 * v := by
          have := congr_arg (fun z => (v'⁻¹ : Rˣ).1 * z) hv'
          simpa [mul_left_comm] using this
        rw [hp, pow_succ, Units.val_mul]; ring
  obtain ⟨w, a, c, hprod⟩ := hind f hfac_uv
  obtain ⟨u₀, hu₀⟩ := hf_ass
  refine ⟨u₀ * w, a, c, ?_⟩
  rw [← hu₀, hprod, Units.val_mul]; ring
private lemma ufd_eq_unit_mul_pow_single {R : Type*} [CommRing R] [IsSmoothLocal2D R]
    {u δ : R} (hu_pr : Prime u) (hδ0 : δ ≠ 0)
    (havoid : ∀ (q : Ideal R) [q.IsPrime], q.height = 1 →
      q ≠ Ideal.span ({u} : Set R) → δ ∉ q) :
    ∃ (unit : Rˣ) (a : ℕ), δ = (unit : R) * u ^ a := by
  obtain ⟨unit, a, c, hEq⟩ := ufd_eq_unit_mul_pow_pair hu_pr hu_pr hδ0
    (fun q _ hht hne _ => havoid q hht hne)
  exact ⟨unit, a + c, by rw [hEq, pow_add]; ring⟩
open scoped Classical in
theorem exists_snc_branch_base :
    ∃ (Y : SmoothProjSurface C (K0Field C))
      (_hdom : Dominates Y.toProjModel (P1xP1 C).toProjModel)
      (Γ_Y : Finset Y.toProjModel.PrimeDiv),
      IsSNCDivisor Y Γ_Y ∧
      ∀ (P : Y.toProjModel.ClosedPt),
        letI : Algebra P.1 K := ((algebraMap (K0Field C) K).comp P.1.val.toRingHom).toAlgebra
        letI : Algebra P.1 (normAtPt (K := K) Y P) :=
          (RingHom.codRestrict (algebraMap P.1 K) (normAtPt (K := K) Y P)
            (fun a => isIntegral_algebraMap (x := a))).toAlgebra
        ∃ (u v : P.1) (b : Module.Basis (Fin (Module.finrank (K0Field C) K)) P.1 (normAtPt (K := K) Y P))
          (unit : (P.1)ˣ) (a c : ℕ),
          maximalIdeal P.1 = Ideal.span ({u, v} : Set P.1) ∧
          Algebra.discr P.1 b = (unit : P.1) * u ^ a * v ^ c ∧
          ((Γ_Y.filter fun D => P.onDiv D).card ≤ 1 → c = 0) := by
  classical
  let d := Module.finrank (K0Field C) K
  let bK_raw := Module.Free.chooseBasis (K0Field C) K
  let : Fintype (Module.Free.ChooseBasisIndex (K0Field C) K) := Fintype.ofFinite _
  have hcardK : Fintype.card (Module.Free.ChooseBasisIndex (K0Field C) K) = d := by
    dsimp only [d]; rw [Module.finrank_eq_card_basis bK_raw]
  let bK : Module.Basis (Fin d) (K0Field C) K := bK_raw.reindex (Fintype.equivFinOfCardEq hcardK)
  let δK : K0Field C := Algebra.discr (K0Field C) bK
  have hδK0 : δK ≠ 0 := Algebra.discr_not_zero_of_basis (K0Field C) bK

  let Γ₀ : Finset (P1xP1 C).toProjModel.PrimeDiv :=
    ((P1xP1 C).principalDiv δK).support ∪
      Finset.univ.biUnion fun i : Fin d =>
        (Finset.range ((minpoly (K0Field C) (bK i)).natDegree + 1)).biUnion fun k =>
          ((P1xP1 C).principalDiv ((minpoly (K0Field C) (bK i)).coeff k)).support
  obtain ⟨Y, hdom, Γ_Y, hst, hcontr, hsnc⟩ := exists_snc_resolution (P1xP1 C) Γ₀
  refine ⟨Y, hdom, Γ_Y, hsnc, fun P => ?_⟩
  let : Algebra P.1 K := ((algebraMap (K0Field C) K).comp P.1.val.toRingHom).toAlgebra
  let : Algebra P.1 (normAtPt (K := K) Y P) :=
    (RingHom.codRestrict (algebraMap P.1 K) (normAtPt (K := K) Y P)
      (fun a => isIntegral_algebraMap (x := a))).toAlgebra
  have : IsSmoothLocal2D P.1 := Y.smooth_at P
  have : IsIntegrallyClosed (normAtPt (K := K) Y P) := normAtPt_isIntegrallyClosed Y P
  have : Module.Finite P.1 (normAtPt (K := K) Y P) := normAtPt_finite Y P
  have hP_K_inj : Function.Injective (algebraMap P.1 K) :=
    (algebraMap (K0Field C) K).injective.comp Subtype.val_injective
  have : Module.IsTorsionFree P.1 (normAtPt (K := K) Y P) :=
    Module.isTorsionFree_iff_smul_eq_zero.mpr fun a x h => by
      have hv : algebraMap P.1 K a * x.1 = 0 := by
        have h1 : (a • x).1 = (0 : normAtPt (K := K) Y P).1 := congr_arg Subtype.val h
        change algebraMap P.1 K a * x.1 = 0 at h1
        exact h1
      exact (mul_eq_zero.mp hv).imp (fun h0 => hP_K_inj (h0.trans (map_zero _).symm)) Subtype.ext
  have : Module.Free P.1 (normAtPt (K := K) Y P) :=
    IsSmoothLocal2D.free_of_finite_normal_over_smoothLocal2D
  have := IsScalarTower.of_algebraMap_eq (R := P.1) (S := K0Field C) (A := K) fun _ => rfl
  have := IsScalarTower.of_algebraMap_eq (R := P.1) (S := normAtPt (K := K) Y P) (A := K) fun _ => rfl
  have : IsFractionRing P.1 (K0Field C) := ProjModel.ClosedPt.instIsFractionRing P
  have hfracB : IsFractionRing (normAtPt (K := K) Y P) K := by
    have h1 : IsFractionRing (integralClosure P.1 K) K :=
      IsIntegralClosure.isFractionRing_of_finite_extension P.1 (K0Field C) K _
    refine ⟨⟨fun s => isUnit_iff_ne_zero.mpr fun h0 => nonZeroDivisors.ne_zero s.2 (Subtype.ext h0),
      fun z => ?_, fun h => ⟨1, by simp [Subtype.ext h]⟩⟩⟩
    obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj (nonZeroDivisors (integralClosure P.1 K)) z
    have hs_nzd : (⟨s.1.1, s.1.2⟩ : normAtPt (K := K) Y P) ∈ nonZeroDivisors (normAtPt (K := K) Y P) :=
      mem_nonZeroDivisors_of_ne_zero fun h0 => nonZeroDivisors.ne_zero s.2 (Subtype.ext (congr_arg Subtype.val h0))
    exact ⟨(⟨a.1, a.2⟩, ⟨⟨s.1.1, s.1.2⟩, hs_nzd⟩), has⟩
  have hloc_K : IsLocalization (Algebra.algebraMapSubmonoid (normAtPt (K := K) Y P) (nonZeroDivisors P.1)) K :=
    isLocalization_fractionRing_of_finite_integral
  let bB_raw := Module.Free.chooseBasis P.1 (normAtPt (K := K) Y P)
  let : Fintype (Module.Free.ChooseBasisIndex P.1 (normAtPt (K := K) Y P)) := Fintype.ofFinite _
  let bB_K_raw := bB_raw.localizationLocalization (K0Field C) (nonZeroDivisors P.1) K
  have hcardB : Fintype.card (Module.Free.ChooseBasisIndex P.1 (normAtPt (K := K) Y P)) = d := by
    dsimp only [d]; rw [Module.finrank_eq_card_basis bB_K_raw]
  let b : Module.Basis (Fin d) P.1 (normAtPt (K := K) Y P) := bB_raw.reindex (Fintype.equivFinOfCardEq hcardB)
  let b_K : Module.Basis (Fin d) (K0Field C) K := b.localizationLocalization (K0Field C) (nonZeroDivisors P.1) K
  have hb_K_apply : ∀ i : Fin d, b_K i = (b i).1 := fun i =>
    Module.Basis.localizationLocalization_apply (K0Field C) (nonZeroDivisors P.1) K b i

  have hdiscr_K_eq : Algebra.discr (K0Field C) b_K = (Algebra.discr P.1 b).1 := by
    have htr : ∀ x : normAtPt (K := K) Y P,
        Algebra.trace (K0Field C) K x.1 = (Algebra.trace P.1 (normAtPt (K := K) Y P) x).1 := fun x => by
      rw [Algebra.trace_eq_matrix_trace b_K, Algebra.trace_eq_matrix_trace b]
      simp only [Matrix.trace, Matrix.diag]
      change _ = (∑ i : Fin d, (Algebra.leftMulMatrix b x) i i : P.1).1
      rw [subalgebra_val_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.leftMulMatrix_apply, Algebra.leftMulMatrix_apply,
        LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, hb_K_apply]
      change b_K.repr (x.1 * (b i).1) i = (b.repr (x * b i) i).1
      have hrepr := Module.Basis.localizationLocalization_repr_algebraMap (K0Field C) (nonZeroDivisors P.1) K b (x * b i) i
      exact hrepr
    simp only [Algebra.discr_def, Algebra.traceMatrix, Matrix.det_apply, Matrix.of_apply]
    change _ = (∑ σ : Equiv.Perm (Fin d), Equiv.Perm.sign σ • ∏ i : Fin d,
      Algebra.trace P.1 (normAtPt (K := K) Y P) (b (σ i) * b i) : P.1).1
    rw [subalgebra_val_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, Units.smul_def]
    change _ = (P.1.val ((Equiv.Perm.sign σ : ℤ) • (∏ i : Fin d,
      Algebra.trace P.1 (normAtPt (K := K) Y P) (b (σ i) * b i) : P.1)))
    rw [map_zsmul]
    congr 1
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hb_K_apply, hb_K_apply]
    exact htr (b (σ i) * b i)
  have hdiscr_ne0 : Algebra.discr P.1 b ≠ 0 := fun h0 =>
    Algebra.discr_not_zero_of_basis (K0Field C) b_K (by rw [hdiscr_K_eq, h0]; rfl)

  have hdiscr_avoid : ∀ (q : Ideal P.1) [q.IsPrime], q.height = 1 →
      (∀ D ∈ Γ_Y, P.onDiv D → q ≠ Ideal.span ({localEq Y P D} : Set P.1)) →
      Algebra.discr P.1 b ∉ q := by
    intro q hq_pr hq_ht hnotΓ hmem_q
    obtain ⟨hq_bot, hq_max⟩ := (IsSmoothLocal2D.height_eq_one_iff q).mp hq_ht
    obtain ⟨D, hPD, hDq⟩ := primeDiv_of_height_one_prime_at_closedPt Y P q hq_bot hq_max
    have hD_notΓ : D ∉ Γ_Y := fun hDΓ => by
      apply hnotΓ D hDΓ hPD
      rw [← localEq_span_of_onDiv Y P D hPD]
      ext a
      change a ∈ q ↔ (⟨a.1, hPD a.2⟩ : D.1) ∈ maximalIdeal D.1
      have ha_loc : (⟨a.1, hPD a.2⟩ : D.1) ∈ maximalIdeal D.1 ↔
          (⟨a.1, le_locSubalgebra P.1 q a.2⟩ : locSubalgebra P.1 q) ∈ maximalIdeal (locSubalgebra P.1 q) := by
        have hEq : ∀ (R₁ R₂ : Subalgebra C (K0Field C)) [IsLocalRing R₁] [IsLocalRing R₂]
            (hR : R₁ = R₂) (x : K0Field C) (hx₁ : x ∈ R₁) (hx₂ : x ∈ R₂),
            (⟨x, hx₁⟩ : R₁) ∈ maximalIdeal R₁ ↔ (⟨x, hx₂⟩ : R₂) ∈ maximalIdeal R₂ := by
          intro R₁ R₂ _ _ hR x hx₁ hx₂; subst hR; rfl
        exact hEq D.1 (locSubalgebra P.1 q) hDq a.1 (hPD a.2) (le_locSubalgebra P.1 q a.2)
      rw [ha_loc]
      exact ((mem_maximalIdeal_locSubalgebra_iff P.1 q ⟨a.1, le_locSubalgebra P.1 q a.2⟩).trans
        (by
          constructor
          · rintro ⟨a', s', ha'_mem, hs', hEq⟩
            have hs0 : s'.1 ≠ 0 := fun h0 => hs' (by have : s' = 0 := Subtype.ext h0; rw [this]; exact q.zero_mem)
            have hmul : a * s' = a' := Subtype.ext (by
              change a.1 * s'.1 = a'.1; rw [hEq, div_mul_cancel₀ _ hs0])
            have ha_mem : a * s' ∈ q := by rw [hmul]; exact ha'_mem
            exact (hq_pr.mem_or_mem ha_mem).resolve_right hs'
          · intro haq; exact ⟨a, 1, haq, q.one_notMem, by simp⟩)).symm


    have hexD₀ : ∃ D₀ : (P1xP1 C).toProjModel.PrimeDiv, D.1 = D₀.1 := by
      by_contra hnone; push Not at hnone; exact hD_notΓ (hcontr D hnone)
    obtain ⟨D₀, hDD₀⟩ := hexD₀
    have hD₀_notΓ₀ : D₀ ∉ Γ₀ := fun h0 => by
      have hst_eq : D = strictTransform Y (P1xP1 C) hdom D₀ :=
        Subtype.ext (hDD₀.trans (strictTransform_val Y (P1xP1 C) hdom D₀).symm)
      exact hD_notΓ (hst_eq ▸ hst D₀ h0)

    have hδK_unit_D : δK ∈ D.1 ∧ IsUnit (⟨δK, by
        have hnot_supp : D₀ ∉ ((P1xP1 C).principalDiv δK).support := fun h => hD₀_notΓ₀ (Finset.mem_union_left _ h)
        have hord0 : (P1xP1 C).ordVal D₀ δK = 0 := by
          have := Finsupp.notMem_support_iff.mp hnot_supp
          rwa [(P1xP1 C).principalDiv_apply hδK0] at this
        rw [hDD₀]
        exact (dvrOrd_nonneg_iff D₀.1 hδK0).mp (by change 0 ≤ (P1xP1 C).ordVal D₀ δK; omega)⟩ : D.1) := by
      have hnot_supp : D₀ ∉ ((P1xP1 C).principalDiv δK).support := fun h => hD₀_notΓ₀ (Finset.mem_union_left _ h)
      have hord0 : dvrOrd D₀.1 δK = 0 := by
        have := Finsupp.notMem_support_iff.mp hnot_supp
        rwa [(P1xP1 C).principalDiv_apply hδK0] at this
      obtain ⟨hmem₀, hu₀⟩ := (dvrOrd_eq_zero_iff_unit D₀.1 hδK0).mp hord0
      have htrans : ∀ (R₁ R₂ : Subalgebra C (K0Field C)) (hR : R₁ = R₂) (x : K0Field C) (hx : x ∈ R₁),
          IsUnit (⟨x, hx⟩ : R₁) → x ∈ R₂ ∧ IsUnit (⟨x, hR ▸ hx⟩ : R₂) := by
        intro R₁ R₂ hR x hx hu; subst hR; exact ⟨hx, hu⟩
      exact htrans D₀.1 D.1 hDD₀.symm δK hmem₀ hu₀


    have hbK_clear : ∀ i : Fin d, ∃ s : P.1, s ∉ q ∧ algebraMap P.1 K s * bK i ∈ normAtPt (K := K) Y P := fun i => by
      let f := minpoly (K0Field C) (bK i)
      have hf_mon : f.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral (bK i))
      have hf_coeff : ∀ k : ℕ, f.coeff k ∈ locSubalgebra P.1 q := fun k => by
        by_cases hk : f.coeff k = 0
        · rw [hk]; exact (locSubalgebra P.1 q).zero_mem
        · have hk_le : k ≤ f.natDegree := Polynomial.le_natDegree_of_ne_zero hk
          have hnot_s : D₀ ∉ ((P1xP1 C).principalDiv (f.coeff k)).support := fun h =>
            hD₀_notΓ₀ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨i, Finset.mem_univ i, Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (by dsimp only [f] at hk_le ⊢; omega), h⟩⟩))
          have hord0 : dvrOrd D₀.1 (f.coeff k) = 0 := by
            have := Finsupp.notMem_support_iff.mp hnot_s
            rwa [(P1xP1 C).principalDiv_apply hk] at this
          have hmem₀ : f.coeff k ∈ D₀.1 := (dvrOrd_nonneg_iff D₀.1 hk).mp (by omega)
          exact hDq ▸ (hDD₀.symm ▸ hmem₀)
      choose num den hden_not hcoeff_eq using fun k : Fin f.natDegree => hf_coeff k.1
      let s : P.1 := ∏ k : Fin f.natDegree, den k
      have hs_not : s ∉ q := by
        dsimp only [s]
        have hprod : ∀ (t : Finset (Fin f.natDegree)), (∏ k ∈ t, den k) ∉ q := fun t => by
          induction t using Finset.induction_on with
          | empty => rw [Finset.prod_empty]; exact hq_pr.one_notMem
          | insert k t hkt ih => rw [Finset.prod_insert hkt]; exact hq_pr.mul_notMem (hden_not k) ih
        exact hprod Finset.univ
      have hs_mul_coeff : ∀ k : Fin f.natDegree, ∃ c : P.1, c.1 = s.1 * f.coeff k.1 := fun k => by
        let s_rest : P.1 := ∏ j ∈ Finset.univ.erase k, den j
        refine ⟨num k * s_rest, ?_⟩
        have hden0 : (den k).1 ≠ 0 := fun h0 => hden_not k (by have : den k = 0 := Subtype.ext h0; rw [this]; exact q.zero_mem)
        have hs_eq : s.1 = (den k).1 * s_rest.1 := by
          have := (Finset.mul_prod_erase Finset.univ den (Finset.mem_univ k)).symm
          exact congr_arg Subtype.val this
        change (num k).1 * s_rest.1 = s.1 * f.coeff k.1
        rw [hs_eq, hcoeff_eq k]; field_simp [hden0]
      choose c_coeff hc_coeff using hs_mul_coeff
      refine ⟨s, hs_not, ?_⟩

      let m_deg := f.natDegree
      let g_poly : Polynomial P.1 :=
        Polynomial.X ^ m_deg + ∑ k : Fin m_deg, Polynomial.C (c_coeff k * s ^ (m_deg - 1 - k.1)) * Polynomial.X ^ k.1
      refine ⟨g_poly, ?_, ?_⟩
      · refine Polynomial.monic_X_pow_add ?_
        calc (∑ k : Fin m_deg, Polynomial.C (c_coeff k * s ^ (m_deg - 1 - k.1)) * Polynomial.X ^ k.1).degree
            ≤ Finset.univ.sup (fun k : Fin m_deg =>
                (Polynomial.C (c_coeff k * s ^ (m_deg - 1 - k.1)) * Polynomial.X ^ k.1).degree) :=
              Polynomial.degree_sum_le _ _
          _ < (m_deg : WithBot ℕ) :=
              (Finset.sup_lt_iff (WithBot.bot_lt_coe m_deg)).mpr fun k _ => by
                calc (Polynomial.C (c_coeff k * s ^ (m_deg - 1 - k.1)) * Polynomial.X ^ k.1).degree
                    ≤ (Polynomial.C (c_coeff k * s ^ (m_deg - 1 - k.1))).degree + (Polynomial.X ^ k.1).degree :=
                      Polynomial.degree_mul_le _ _
                  _ ≤ 0 + (k.1 : WithBot ℕ) := add_le_add Polynomial.degree_C_le (by simp)
                  _ < (m_deg : WithBot ℕ) := by rw [zero_add]; exact WithBot.coe_lt_coe.mpr k.2
      · rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow]
        change (algebraMap P.1 K s * bK i) ^ m_deg +
            Polynomial.eval₂RingHom (algebraMap P.1 K) (algebraMap P.1 K s * bK i)
              (∑ k : Fin m_deg, Polynomial.C (c_coeff k * s ^ (m_deg - 1 - k.1)) * Polynomial.X ^ k.1) = 0
        rw [map_sum]
        have hf0 : Polynomial.aeval (bK i) f = 0 := minpoly.aeval (K0Field C) (bK i)
        rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hf_mon.coeff_natDegree, one_smul] at hf0
        have hsum_eq : (∑ k : Fin m_deg, Polynomial.eval₂ (algebraMap P.1 K) (algebraMap P.1 K s * bK i)
              (Polynomial.C (c_coeff k * s ^ (m_deg - 1 - k.1)) * Polynomial.X ^ k.1)) =
            (algebraMap P.1 K s) ^ m_deg * ∑ k ∈ Finset.range m_deg,
              algebraMap (K0Field C) K (f.coeff k) * (bK i) ^ k := by
          rw [Finset.mul_sum, ← Finset.sum_coe_sort (Finset.range m_deg)]
          refine Finset.sum_bij (fun (k : Fin m_deg) _ => (⟨k.1, Finset.mem_range.mpr k.2⟩ : Finset.range m_deg))
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (congr_arg Subtype.val h))
            (fun j _ => ⟨⟨j.1, Finset.mem_range.mp j.2⟩, Finset.mem_univ _, rfl⟩) fun k _ => ?_
          rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, map_mul, map_pow, mul_pow]
          have hcK : algebraMap P.1 K (c_coeff k) = algebraMap P.1 K s * algebraMap (K0Field C) K (f.coeff k.1) := by
            change algebraMap (K0Field C) K (c_coeff k).1 = algebraMap (K0Field C) K s.1 * algebraMap (K0Field C) K (f.coeff k.1)
            rw [hc_coeff k, map_mul]
          rw [hcK]
          have hexp : 1 + (m_deg - 1 - k.1) + k.1 = m_deg := by omega
          calc algebraMap P.1 K s * algebraMap (K0Field C) K (f.coeff k.1) * algebraMap P.1 K s ^ (m_deg - 1 - k.1) *
                (algebraMap P.1 K s ^ k.1 * bK i ^ k.1)
              = algebraMap P.1 K s ^ (1 + (m_deg - 1 - k.1) + k.1) *
                (algebraMap (K0Field C) K (f.coeff k.1) * bK i ^ k.1) := by
                  rw [pow_add, pow_add, pow_one]; ring
            _ = algebraMap P.1 K s ^ m_deg * (algebraMap (K0Field C) K (f.coeff k.1) * bK i ^ k.1) := by
                  rw [hexp]
        change (algebraMap P.1 K s * bK i) ^ m_deg +
            ∑ k : Fin m_deg, Polynomial.eval₂ (algebraMap P.1 K) (algebraMap P.1 K s * bK i)
              (Polynomial.C (c_coeff k * s ^ (m_deg - 1 - k.1)) * Polynomial.X ^ k.1) = 0
        rw [hsum_eq, mul_pow]
        have hf0' : ∑ k ∈ Finset.range m_deg, algebraMap (K0Field C) K (f.coeff k) * (bK i) ^ k + (bK i) ^ m_deg = 0 := by
          simpa [Algebra.smul_def] using hf0
        linear_combination (algebraMap P.1 K s) ^ m_deg * hf0'
    choose s_bK hs_bK_not hs_bK_mem using hbK_clear

    let M_D : Matrix (Fin d) (Fin d) D.1 := Matrix.of fun j i =>
      ⟨(b.repr ⟨algebraMap P.1 K (s_bK i) * bK i, hs_bK_mem i⟩ j).1 / (s_bK i).1,
        hDq.symm ▸ ⟨b.repr ⟨algebraMap P.1 K (s_bK i) * bK i, hs_bK_mem i⟩ j, s_bK i, hs_bK_not i, rfl⟩⟩
    let M : Matrix (Fin d) (Fin d) (K0Field C) := M_D.map Subtype.val
    have hbK_vecMul : (bK : Fin d → K) = Matrix.vecMul (b_K : Fin d → K) (M.map (algebraMap (K0Field C) K)) := by
      ext i
      simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, M, M_D, Matrix.of_apply]
      have hs0 : (s_bK i).1 ≠ 0 := fun h0 => hs_bK_not i (by have : s_bK i = 0 := Subtype.ext h0; rw [this]; exact q.zero_mem)
      have hsK0 : algebraMap (K0Field C) K (s_bK i).1 ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap (K0Field C) K).injective).mpr hs0
      apply mul_left_cancel₀ hsK0
      rw [Finset.mul_sum]
      have hrepr := (b.sum_repr ⟨algebraMap P.1 K (s_bK i) * bK i, hs_bK_mem i⟩).symm
      have hval := congr_arg Subtype.val hrepr
      change algebraMap (K0Field C) K (s_bK i).1 * bK i =
        (∑ j : Fin d, b.repr ⟨algebraMap P.1 K (s_bK i) * bK i, hs_bK_mem i⟩ j • b j : normAtPt (K := K) Y P).1 at hval
      rw [subalgebra_val_sum] at hval
      rw [hval]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hb_K_apply]
      change algebraMap (K0Field C) K (b.repr ⟨algebraMap P.1 K (s_bK i) * bK i, hs_bK_mem i⟩ j).1 * (b j).1 =
        algebraMap (K0Field C) K (s_bK i).1 *
          ((b j).1 * algebraMap (K0Field C) K ((b.repr ⟨algebraMap P.1 K (s_bK i) * bK i, hs_bK_mem i⟩ j).1 / (s_bK i).1))
      rw [map_div₀]; field_simp [hsK0]
    have hdiscr_rel : δK = M.det ^ 2 * (Algebra.discr P.1 b).1 := by
      dsimp only [δK]
      rw [hbK_vecMul, Algebra.discr_of_matrix_vecMul (b_K : Fin d → K) M, hdiscr_K_eq]
    have hMdet : M.det = (M_D.det).1 := by
      change (M_D.map D.1.val.toRingHom).det = D.1.val.toRingHom M_D.det
      exact (RingHom.map_det D.1.val.toRingHom M_D).symm

    have hdiscr_mD : (⟨(Algebra.discr P.1 b).1, hPD (Algebra.discr P.1 b).2⟩ : D.1) ∈ maximalIdeal D.1 := by
      have hEq : ∀ (R₁ R₂ : Subalgebra C (K0Field C)) [IsLocalRing R₁] [IsLocalRing R₂]
          (hR : R₁ = R₂) (x : K0Field C) (hx₁ : x ∈ R₁),
          (⟨x, hR ▸ hx₁⟩ : R₂) ∈ maximalIdeal R₂ → (⟨x, hx₁⟩ : R₁) ∈ maximalIdeal R₁ := by
        intro R₁ R₂ _ _ hR x hx₁ h; subst hR; exact h
      apply hEq D.1 (locSubalgebra P.1 q) hDq (Algebra.discr P.1 b).1 (hPD (Algebra.discr P.1 b).2)
      exact (mem_maximalIdeal_locSubalgebra_iff P.1 q
        ⟨(Algebra.discr P.1 b).1, le_locSubalgebra P.1 q (Algebra.discr P.1 b).2⟩).mpr
        ⟨Algebra.discr P.1 b, 1, hmem_q, hq_pr.one_notMem, by simp⟩
    have hδ_mD : (⟨δK, hδK_unit_D.1⟩ : D.1) ∈ maximalIdeal D.1 := by
      have heq_D : (⟨δK, hδK_unit_D.1⟩ : D.1) = M_D.det ^ 2 * ⟨(Algebra.discr P.1 b).1, hPD (Algebra.discr P.1 b).2⟩ := by
        apply Subtype.ext; change δK = (M_D.det).1 ^ 2 * (Algebra.discr P.1 b).1
        rw [← hMdet, hdiscr_rel]
      rw [heq_D]
      exact Ideal.mul_mem_left _ _ hdiscr_mD
    exact (IsLocalRing.mem_maximalIdeal _).mp hδ_mD hδK_unit_D.2

  obtain ⟨u, v, hmax, hspan2, hspan1⟩ := snc_local_params_refined Y Γ_Y hsnc P
  have ⟨hu0, hu_pr, _, _, _⟩ := IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair hmax
  have hmax' : maximalIdeal P.1 = Ideal.span ({v, u} : Set P.1) := by rw [hmax, Set.pair_comm]
  have ⟨hv0, hv_pr, _, _, _⟩ := IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair hmax'
  by_cases hle1 : (Γ_Y.filter fun D => P.onDiv D).card ≤ 1
  · obtain ⟨unit, a, hEq⟩ := ufd_eq_unit_mul_pow_single hu_pr hdiscr_ne0 fun q _ hht hnu =>
      hdiscr_avoid q hht fun D hD hPD => by rw [hspan1 hle1 D hD hPD]; exact hnu
    exact ⟨u, v, b, unit, a, 0, hmax, by simpa using hEq, fun _ => rfl⟩
  · obtain ⟨unit, a, c, hEq⟩ := ufd_eq_unit_mul_pow_pair hu_pr hv_pr hdiscr_ne0 fun q _ hht hnu hnv =>
      hdiscr_avoid q hht fun D hD hPD => by
        rcases hspan2 D hD hPD with h1 | h2
        · rw [h1]; exact hnu
        · rw [h2]; exact hnv
    exact ⟨u, v, b, unit, a, c, hmax, hEq, fun h => absurd h hle1⟩
end BranchDivisorAndSNC
section CompletionNormalityAtSNC
variable {C K : Type*} [Field C] [IsAlgClosed C] [Field K] [Algebra C K]
variable [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
variable [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K]
omit [IsAlgClosed C] [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
  [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
private lemma quot_pow_bijective_locSubalgebra {B : Subalgebra C K} (M : Ideal B) [M.IsMaximal]
    (n : ℕ) :
    let Q := locSubalgebra B M
    let ι : B →+* Q := (Subalgebra.inclusion (le_locSubalgebra B M)).toRingHom
    have hM_le : M.map ι ≤ maximalIdeal Q :=
      Ideal.map_le_iff_le_comap.mpr fun a ha => by
        change (⟨a.1, le_locSubalgebra B M a.2⟩ : Q) ∈ maximalIdeal Q
        exact (mem_maximalIdeal_locSubalgebra_iff B M ⟨a.1, le_locSubalgebra B M a.2⟩).mpr
          ⟨a, 1, ha, M.one_notMem, by simp⟩
    have hpow_le : M ^ n ≤ ((maximalIdeal Q) ^ n).comap ι := by
      rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
      have hmono : ∀ k : ℕ, (M.map ι) ^ k ≤ (maximalIdeal Q) ^ k := fun k => by
        induction k with
        | zero => simp
        | succ j ih => rw [pow_succ, pow_succ]; exact Ideal.mul_mono ih hM_le
      exact hmono n
    Function.Bijective (Ideal.quotientMap ((maximalIdeal Q) ^ n) ι hpow_le) := by
  let Q := locSubalgebra B M
  let ι : B →+* Q := (Subalgebra.inclusion (le_locSubalgebra B M)).toRingHom
  have hpow_max : (maximalIdeal Q) ^ n = (M ^ n).map ι := by
    have h1 : maximalIdeal Q = M.map ι := by
      apply le_antisymm
      · intro x hx
        obtain ⟨a, s, haM, hs, hxe⟩ := (mem_maximalIdeal_locSubalgebra_iff B M x).mp hx
        have hs_inv : s.1⁻¹ ∈ Q := ⟨1, s, hs, by simp [one_div]⟩
        have hx_eq : x = ι a * ⟨s.1⁻¹, hs_inv⟩ := Subtype.ext (by
          change x.1 = a.1 * s.1⁻¹; rw [hxe, div_eq_mul_inv])
        rw [hx_eq]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem ι haM)
      · refine Ideal.map_le_iff_le_comap.mpr fun a ha => ?_
        exact (mem_maximalIdeal_locSubalgebra_iff B M (ι a)).mpr
          ⟨a, 1, ha, M.one_notMem, by change (ι a).1 = a.1 / 1; simp [ι]⟩
    rw [h1, Ideal.map_pow]

  have hunit_mod : ∀ s : B, s ∉ M → ∃ t : B, t * s - 1 ∈ M ^ n := fun s hs => by
    have hcop : IsCoprime (Ideal.span ({s} : Set B)) M := by
      rw [Ideal.isCoprime_iff_sup_eq]
      by_contra hne
      have hEq : M = Ideal.span ({s} : Set B) ⊔ M := ‹M.IsMaximal›.eq_of_le hne le_sup_right
      exact hs (hEq ▸ Ideal.mem_sup_left (Ideal.subset_span rfl))
    have hcop_n : IsCoprime (Ideal.span ({s} : Set B)) (M ^ n) := hcop.pow_right
    have h1 : (1 : B) ∈ Ideal.span ({s} : Set B) ⊔ M ^ n := by
      rw [Ideal.isCoprime_iff_sup_eq.mp hcop_n]; exact Submodule.mem_top
    rw [Submodule.mem_sup] at h1
    obtain ⟨a, ha, b, hb, hab⟩ := h1
    rw [Ideal.mem_span_singleton] at ha
    obtain ⟨t, rfl⟩ := ha
    refine ⟨t, ?_⟩
    have hsub : t * s - 1 = -b := by linear_combination hab
    rw [hsub]; exact neg_mem hb

  have hmap_clear : ∀ y : Q, y ∈ (M ^ n).map ι → ∃ (a : B) (s : B), a ∈ M ^ n ∧ s ∉ M ∧ y * ι s = ι a := by
    intro y hy
    refine Submodule.span_induction (p := fun z _ => ∃ a s : B, a ∈ M ^ n ∧ s ∉ M ∧ z * ι s = ι a)
      (fun z hz => by
        obtain ⟨a, ha, rfl⟩ := hz
        exact ⟨a, 1, ha, M.one_notMem, by simp⟩)
      ⟨0, 1, (M ^ n).zero_mem, M.one_notMem, by simp⟩
      (fun z₁ z₂ _ _ ⟨a₁, s₁, ha₁, hs₁, h₁⟩ ⟨a₂, s₂, ha₂, hs₂, h₂⟩ =>
        ⟨a₁ * s₂ + a₂ * s₁, s₁ * s₂,
          add_mem (Ideal.mul_mem_right _ _ ha₁) (Ideal.mul_mem_right _ _ ha₂),
          ‹M.IsMaximal›.isPrime.mul_notMem hs₁ hs₂,
          by rw [add_mul, map_mul, ← mul_assoc, h₁, mul_comm (ι s₁) (ι s₂), ← mul_assoc, h₂, map_add, map_mul, map_mul]⟩)
      (fun c z _ ⟨a, s, ha, hs, hz⟩ => by
        obtain ⟨b_c, s_c, hs_c, hce⟩ := c.2
        have hsc0 : s_c.1 ≠ 0 := fun h0 => hs_c (by have : s_c = 0 := Subtype.ext h0; rw [this]; exact M.zero_mem)
        refine ⟨b_c * a, s_c * s, Ideal.mul_mem_left _ _ ha, ‹M.IsMaximal›.isPrime.mul_notMem hs_c hs, ?_⟩
        apply Subtype.ext
        change (c.1 * z.1) * (s_c.1 * s.1) = b_c.1 * a.1
        have hz' : z.1 * s.1 = a.1 := congr_arg Subtype.val hz
        calc (c.1 * z.1) * (s_c.1 * s.1) = (c.1 * s_c.1) * (z.1 * s.1) := by ring
          _ = b_c.1 * a.1 := by rw [hce, div_mul_cancel₀ _ hsc0, hz']) hy
  constructor
  · intro q₁ q₂ hEq
    obtain ⟨a₁, rfl⟩ := Ideal.Quotient.mk_surjective q₁
    obtain ⟨a₂, rfl⟩ := Ideal.Quotient.mk_surjective q₂
    apply Ideal.Quotient.eq.mpr
    have hdiff : ι (a₁ - a₂) ∈ (maximalIdeal Q) ^ n := by
      rw [map_sub]; exact Ideal.Quotient.eq.mp hEq
    rw [hpow_max] at hdiff
    obtain ⟨a, s, ha, hs, hmul⟩ := hmap_clear (ι (a₁ - a₂)) hdiff
    have hmul_B : (a₁ - a₂) * s = a := Subtype.ext (by simpa [ι] using congr_arg Subtype.val hmul)
    obtain ⟨t, ht⟩ := hunit_mod s hs
    have heq : a₁ - a₂ = t * a - (a₁ - a₂) * (t * s - 1) := by rw [← hmul_B]; ring
    rw [heq]
    exact sub_mem (Ideal.mul_mem_left _ _ ha) (Ideal.mul_mem_left _ _ ht)
  · intro q
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨a, s, hs, hxe⟩ := x.2
    have hs0 : s.1 ≠ 0 := fun h0 => hs (by have : s = 0 := Subtype.ext h0; rw [this]; exact M.zero_mem)
    obtain ⟨t, ht⟩ := hunit_mod s hs
    refine ⟨Ideal.Quotient.mk (M ^ n) (a * t), Ideal.Quotient.eq.mpr ?_⟩
    rw [hpow_max]
    have hsub : ι (a * t) - x = x * ι (t * s - 1) := by
      apply Subtype.ext
      change a.1 * t.1 - x.1 = x.1 * (t.1 * s.1 - 1)
      rw [hxe]; field_simp [hs0]
    rw [hsub]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem ι ht)
private theorem adicCompletion_normAtPt_split (Y : SmoothProjSurface C (K0Field C))
    (P : Y.toProjModel.ClosedPt) :
    let B := normAtPt (K := K) Y P
    letI : Algebra P.1 K := ((algebraMap (K0Field C) K).comp P.1.val.toRingHom).toAlgebra
    letI : Algebra P.1 B :=
      (RingHom.codRestrict (algebraMap P.1 K) B (fun a => isIntegral_algebraMap (x := a))).toAlgebra
    let I_B : Ideal B := (maximalIdeal P.1).map (algebraMap P.1 B)
    Set.Finite { M : Ideal B | M.IsMaximal } ∧
    ∀ [Fintype { M : Ideal B // M.IsMaximal }],
      Nonempty (AdicCompletion I_B B ≃+*
        ∀ M : { M : Ideal B // M.IsMaximal },
          letI : M.1.IsPrime := M.2.isPrime
          AdicCompletion (maximalIdeal (locSubalgebra B M.1)) (locSubalgebra B M.1)) := by
  classical
  let B := normAtPt (K := K) Y P
  let : Algebra P.1 K := ((algebraMap (K0Field C) K).comp P.1.val.toRingHom).toAlgebra
  let : Algebra P.1 B :=
    (RingHom.codRestrict (algebraMap P.1 K) B (fun a => isIntegral_algebraMap (x := a))).toAlgebra
  have hfin : Module.Finite P.1 B := normAtPt_finite Y P
  have hInt : Algebra.IsIntegral P.1 B := Algebra.IsIntegral.of_finite P.1 B
  have : IsSmoothLocal2D P.1 := Y.smooth_at P
  have : IsNoetherianRing B := isNoetherian_of_tower P.1 (inferInstance : IsNoetherian P.1 B)
  let I_B : Ideal B := (maximalIdeal P.1).map (algebraMap P.1 B)

  have hfin_C : FiniteDimensional C (B ⧸ I_B) := by
    obtain ⟨S_gen, hS_gen⟩ := Module.Finite.fg_top (R := P.1) (M := B)
    refine Module.Finite.of_fg_top ⟨S_gen.image (Ideal.Quotient.mk I_B), ?_⟩
    rw [eq_top_iff]; intro q _
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hx : x ∈ Submodule.span P.1 (S_gen : Set B) := hS_gen ▸ Submodule.mem_top
    refine Submodule.span_induction
      (p := fun y _ => Ideal.Quotient.mk I_B y ∈ Submodule.span C (S_gen.image (Ideal.Quotient.mk I_B) : Set (B ⧸ I_B)))
      (fun y hy => Submodule.subset_span (Finset.mem_image_of_mem _ hy))
      (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun y₁ y₂ _ _ h₁ h₂ => by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
      (fun r y _ hy => by
        have hsub : r - algebraMap C P.1 (P.ev r) ∈ maximalIdeal P.1 := P.sub_ev_mem_maximalIdeal r
        have hEq : Ideal.Quotient.mk I_B (r • y) = (P.ev r) • Ideal.Quotient.mk I_B y := by
          rw [← sub_eq_zero]
          have hsmul : (P.ev r) • Ideal.Quotient.mk I_B y = Ideal.Quotient.mk I_B ((algebraMap C P.1 (P.ev r)) • y) := by
            change Ideal.Quotient.mk I_B ((P.ev r) • y) = Ideal.Quotient.mk I_B ((algebraMap C P.1 (P.ev r)) • y)
            congr 1; apply Subtype.ext; rw [Algebra.smul_def, Algebra.smul_def]
            change algebraMap C K (P.ev r) * y.1 = algebraMap (K0Field C) K (algebraMap C (K0Field C) (P.ev r)) * y.1
            rw [← IsScalarTower.algebraMap_apply C (K0Field C) K]
          rw [hsmul, ← map_sub, ← sub_smul, Ideal.Quotient.eq_zero_iff_mem, Algebra.smul_def]
          exact I_B.mul_mem_right y (Ideal.mem_map_of_mem _ hsub)
        rw [hEq]; exact Submodule.smul_mem _ _ hy) hx
  have hI_le_max : ∀ (M : Ideal B), M.IsMaximal → I_B ≤ M := fun M hM => by
    have : M.IsMaximal := hM
    have hc : M.comap (algebraMap P.1 B) = maximalIdeal P.1 :=
      IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := P.1) (S := B) M)
    exact Ideal.map_le_iff_le_comap.mpr hc.symm.le

  have hprime_ge_I_max : ∀ (Q : Ideal B) [Q.IsPrime], I_B ≤ Q → Q.IsMaximal := fun Q hQ hIQ => by
    let Qbar : Ideal (B ⧸ I_B) := Q.map (Ideal.Quotient.mk I_B)
    have hcomap : Qbar.comap (Ideal.Quotient.mk I_B) = Q :=
      (Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective Q).trans
        (by rw [Ideal.mk_ker]; exact sup_eq_left.mpr hIQ)
    have hQbar_pr : Qbar.IsPrime := by
      rw [Ideal.isPrime_iff]
      refine ⟨fun htop => hQ.ne_top (by
        have h1 : (1 : B) ∈ Qbar.comap (Ideal.Quotient.mk I_B) := by rw [Ideal.mem_comap, map_one, htop]; trivial
        rw [hcomap] at h1
        exact Ideal.eq_top_of_isUnit_mem Q h1 isUnit_one), fun {a b} hab => ?_⟩
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
      have hxy : x * y ∈ Q := by rw [← hcomap]; exact hab
      exact (hQ.mem_or_mem hxy).imp (Ideal.mem_map_of_mem _) (Ideal.mem_map_of_mem _)
    have hQbar_max : Qbar.IsMaximal := isMaximal_of_isPrime_of_finiteDimensional (K₀ := C) Qbar
    rw [← hcomap]
    exact Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective

  have hmax_fin : Set.Finite { M : Ideal B | M.IsMaximal } := by
    have hfin_quot : Set.Finite { M : Ideal (B ⧸ I_B) | M.IsMaximal } :=
      finite_maximal_ideals_of_finiteDimensional (K₀ := C) (E := B ⧸ I_B)
    refine Set.Finite.of_finite_image (f := fun M : Ideal B => M.map (Ideal.Quotient.mk I_B)) ?_ ?_
    · refine hfin_quot.subset ?_
      rintro _ ⟨M, hM, rfl⟩
      have : M.IsMaximal := hM
      exact Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
        (by rw [Ideal.mk_ker]; exact hI_le_max M hM)
    · intro M₁ hM₁ M₂ hM₂ hEq
      have h1 : (M₁.map (Ideal.Quotient.mk I_B)).comap (Ideal.Quotient.mk I_B) = M₁ :=
        (Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective M₁).trans
          (by rw [Ideal.mk_ker]; exact sup_eq_left.mpr (hI_le_max M₁ hM₁))
      have h2 : (M₂.map (Ideal.Quotient.mk I_B)).comap (Ideal.Quotient.mk I_B) = M₂ :=
        (Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective M₂).trans
          (by rw [Ideal.mk_ker]; exact sup_eq_left.mpr (hI_le_max M₂ hM₂))
      dsimp only at hEq
      rw [← h1, hEq, h2]
  refine ⟨hmax_fin, ?_⟩
  intro _
  let J : Ideal B := ∏ M : { M : Ideal B // M.IsMaximal }, M.1
  have hcop : Pairwise fun (M₁ M₂ : { M : Ideal B // M.IsMaximal }) => IsCoprime M₁.1 M₂.1 :=
    fun M₁ M₂ hne => Ideal.isCoprime_iff_sup_eq.mpr (M₁.2.coprime_of_ne M₂.2 (fun h => hne (Subtype.ext h)))
  have hJ_eq_inf : J = ⨅ M : { M : Ideal B // M.IsMaximal }, M.1 := by
    simpa [J] using Ideal.prod_eq_iInf_of_pairwise_isCoprime (s := Finset.univ)
      (fun M₁ _ M₂ _ hne => hcop hne)
  have hI_le_J : I_B ≤ J := by
    rw [hJ_eq_inf, le_iInf_iff]
    intro M; exact hI_le_max M.1 M.2
  have hJ_le_rad : J ≤ I_B.radical := by
    rw [Ideal.radical_eq_sInf, le_sInf_iff]
    intro Q ⟨hIQ, hQpr⟩
    have : Q.IsPrime := hQpr
    have hQmax : Q.IsMaximal := hprime_ge_I_max Q hIQ
    rw [hJ_eq_inf]
    exact iInf_le (fun M : { M : Ideal B // M.IsMaximal } => M.1) ⟨Q, hQmax⟩
  obtain ⟨N₀, hN₀⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hJ_le_rad (IsNoetherian.noetherian J)
  let N := max 1 N₀
  have hN_pos : 1 ≤ N := le_max_left 1 N₀
  have hJN : J ^ N ≤ I_B := (Ideal.pow_le_pow_right (le_max_right 1 N₀)).trans hN₀

  let e1 : AdicCompletion J B ≃+* AdicCompletion I_B B :=
    adicCompletion_equiv_of_pow_sandwich hN_pos hJN hI_le_J
  let e2 : AdicCompletion J B ≃+* ∀ M : { M : Ideal B // M.IsMaximal }, AdicCompletion M.1 B :=
    adicCompletion_equiv_pi_of_pairwise_coprime (fun M : { M : Ideal B // M.IsMaximal } => M.1) hcop
  let e3 : ∀ M : { M : Ideal B // M.IsMaximal },
      letI : M.1.IsPrime := M.2.isPrime
      AdicCompletion M.1 B ≃+* AdicCompletion (maximalIdeal (locSubalgebra B M.1)) (locSubalgebra B M.1) := fun M =>
    haveI : M.1.IsMaximal := M.2
    adicCompletion_ringEquiv_of_quot M.1 (maximalIdeal (locSubalgebra B M.1))
      (Subalgebra.inclusion (le_locSubalgebra B M.1)).toRingHom
      (Ideal.map_le_iff_le_comap.mpr fun a ha =>
        (mem_maximalIdeal_locSubalgebra_iff B M.1 ⟨a.1, le_locSubalgebra B M.1 a.2⟩).mpr
          ⟨a, 1, ha, M.1.one_notMem, by simp⟩)
      (quot_pow_bijective_locSubalgebra M.1)
  let e : AdicCompletion I_B B ≃+*
      ∀ M : { M : Ideal B // M.IsMaximal },
        letI : M.1.IsPrime := M.2.isPrime
        AdicCompletion (maximalIdeal (locSubalgebra B M.1)) (locSubalgebra B M.1) :=
    (e1.symm.trans e2).trans (RingEquiv.piCongrRight e3)
  exact ⟨e⟩
private lemma notMem_span_eR_of_notMem_span {R A : Type*} [CommRing R] [IsSmoothLocal2D R]
    [CommRing A] {u : R} (hu_pr : Prime u)
    (eR : AdicCompletion (maximalIdeal R) R ≃+* A)
    {s : R} (hs : s ∉ Ideal.span ({u} : Set R)) :
    eR (AdicCompletion.of (maximalIdeal R) R s) ∉
      Ideal.span ({eR (AdicCompletion.of (maximalIdeal R) R u)} : Set A) := by
  intro hmem
  let q_u : Ideal R := Ideal.span ({u} : Set R)
  have hqu_pr : q_u.IsPrime := (Ideal.span_singleton_prime hu_pr.ne_zero).mpr hu_pr
  rw [Ideal.mem_span_singleton] at hmem
  obtain ⟨w_A, hw_A⟩ := hmem
  have hmem_add : ∀ n : ℕ, s ∈ q_u ⊔ maximalIdeal R ^ n := fun n => by
    have hw_hat := congr_arg eR.symm hw_A
    rw [RingEquiv.symm_apply_apply, map_mul, RingEquiv.symm_apply_apply] at hw_hat
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (maximalIdeal R) n (eR.symm w_A))
    have hev := congr_arg (AdicCompletion.evalₐ (maximalIdeal R) n) hw_hat
    rw [AdicCompletion.evalₐ_of, map_mul, AdicCompletion.evalₐ_of, ← hr, ← map_mul] at hev
    have hdiff : s - u * r ∈ maximalIdeal R ^ n := Ideal.Quotient.eq.mp hev
    have hdecomp : s = u * r + (s - u * r) := by ring
    rw [hdecomp]
    exact Submodule.add_mem_sup (Ideal.mem_span_singleton.mpr ⟨r, rfl⟩) hdiff
  let Rbar := R ⧸ q_u
  have : IsLocalRing Rbar :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk q_u) Ideal.Quotient.mk_surjective
  have hkrull : ⨅ n : ℕ, (maximalIdeal Rbar) ^ n = ⊥ :=
    Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal Rbar) (maximalIdeal.isMaximal Rbar).ne_top
  have hle_m : (maximalIdeal R).map (Ideal.Quotient.mk q_u) ≤ maximalIdeal Rbar :=
    Ideal.map_le_iff_le_comap.mpr fun z hz => by
      rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      obtain ⟨v, hv⟩ := hu
      obtain ⟨w', hw'⟩ := Ideal.Quotient.mk_surjective (v⁻¹ : Rbarˣ).1
      have h1 : Ideal.Quotient.mk q_u (z * w' - 1) = 0 := by
        rw [map_sub, map_mul, map_one, hw', ← hv, Units.mul_inv, sub_self]
      have hmem_q : z * w' - 1 ∈ q_u := (Ideal.Quotient.eq_zero_iff_mem).mp h1
      have hq_le_m : q_u ≤ maximalIdeal R := IsLocalRing.le_maximalIdeal hqu_pr.ne_top
      have h1_m : (1 : R) ∈ maximalIdeal R := by
        have : (1 : R) = z * w' - (z * w' - 1) := by ring
        rw [this]; exact sub_mem (Ideal.mul_mem_right _ _ hz) (hq_le_m hmem_q)
      exact (maximalIdeal.isMaximal R).ne_top (Ideal.eq_top_of_isUnit_mem _ h1_m isUnit_one)
  have hpow_le : ∀ n : ℕ, (maximalIdeal R ^ n).map (Ideal.Quotient.mk q_u) ≤ maximalIdeal Rbar ^ n := fun n => by
    rw [Ideal.map_pow]
    induction n with
    | zero => rw [pow_zero, pow_zero]
    | succ j ih => rw [pow_succ, pow_succ]; exact Ideal.mul_mono ih hle_m
  have hs_in_inf : Ideal.Quotient.mk q_u s ∈ ⨅ n : ℕ, (maximalIdeal Rbar) ^ n := by
    rw [Ideal.mem_iInf]; intro n
    obtain ⟨a, ha, b_m, hb_m, hab⟩ := Submodule.mem_sup.mp (hmem_add n)
    have hmk : Ideal.Quotient.mk q_u s = Ideal.Quotient.mk q_u b_m := by
      rw [← hab, map_add, (Ideal.Quotient.eq_zero_iff_mem).mpr ha, zero_add]
    rw [hmk]
    exact hpow_le n (Ideal.mem_map_of_mem _ hb_m)
  rw [hkrull, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hs_in_inf
  exact hs hs_in_inf
private lemma mem_range_of_ufd_codim1_clear {A K_A B_hat : Type*}
    [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    [Field K_A] [Algebra A K_A] [IsFractionRing A K_A]
    [CommRing B_hat] [Algebra A B_hat] {d : ℕ} (b_A : Module.Basis (Fin d) A B_hat)
    {E : Type*} [CommRing E] [Algebra A E] [Algebra B_hat E] [IsScalarTower A B_hat E]
    [IsLocalization (Algebra.algebraMapSubmonoid B_hat (nonZeroDivisors A)) E]
    [Algebra K_A E] [IsScalarTower A K_A E]
    {w : E}
    (hclear : ∀ π : A, Prime π →
      ∃ t : A, ¬ π ∣ t ∧ algebraMap A E t * w ∈ Set.range (algebraMap B_hat E)) :
    w ∈ Set.range (algebraMap B_hat E) := by
  classical
  let b_E : Module.Basis (Fin d) K_A E := b_A.localizationLocalization K_A (nonZeroDivisors A) E
  have hb_E_apply : ∀ i : Fin d, b_E i = algebraMap B_hat E (b_A i) := fun i =>
    Module.Basis.localizationLocalization_apply K_A (nonZeroDivisors A) E b_A i
  have hcoord_mem_A : ∀ i : Fin d, b_E.repr w i ∈ Set.range (algebraMap A K_A) := by
    intro i
    let I_c : Ideal A :=
      { carrier := { t : A | algebraMap A K_A t * b_E.repr w i ∈ Set.range (algebraMap A K_A) }
        add_mem' := fun {t₁ t₂} ⟨a₁, h₁⟩ ⟨a₂, h₂⟩ => ⟨a₁ + a₂, by rw [map_add, map_add, add_mul, h₁, h₂]⟩
        zero_mem' := ⟨0, by simp⟩
        smul_mem' := fun c {t} ⟨a₁, h₁⟩ => ⟨c * a₁, by
          rw [smul_eq_mul, map_mul, map_mul, mul_assoc, ← h₁]⟩ }
    have hIc_ne0 : ∃ s : A, s ≠ 0 ∧ s ∈ I_c := by
      obtain ⟨⟨a_c, s_c⟩, has⟩ := IsLocalization.surj (nonZeroDivisors A) (b_E.repr w i)
      exact ⟨s_c.1, nonZeroDivisors.ne_zero s_c.2, a_c, by rw [mul_comm]; exact has.symm⟩
    have hno_prime : ∀ π : A, Prime π → ∃ t ∈ I_c, ¬ π ∣ t := fun π hπ => by
      obtain ⟨t, ht_ndvd, zB, hzB⟩ := hclear π hπ
      refine ⟨t, ⟨b_A.repr zB i, ?_⟩, ht_ndvd⟩
      have h1 := congr_arg (fun v => b_E.repr v i) hzB
      rw [Module.Basis.localizationLocalization_repr_algebraMap K_A (nonZeroDivisors A) E b_A zB i] at h1
      have h2 : algebraMap A E t * w = (algebraMap A K_A t) • w := by
        rw [Algebra.smul_def, ← IsScalarTower.algebraMap_apply A K_A E]
      rw [h2, map_smul, Finsupp.smul_apply, smul_eq_mul] at h1
      exact h1
    obtain ⟨s0, hs0_ne0, hs0_mem⟩ := hIc_ne0
    obtain ⟨f0, hf0_pr, hf0_ass⟩ := UniqueFactorizationMonoid.exists_prime_factors s0 hs0_ne0
    have hs0_range : ∀ (n : ℕ) (s : A) (f : Multiset A),
        (∀ p ∈ f, Prime p) → Associated f.prod s → s ∈ I_c → f.card ≤ n → (1 : A) ∈ I_c := fun n => by
      induction n with
      | zero =>
        intro s f _ hf_ass hsI hcard0
        have hf0 : f = 0 := Multiset.card_eq_zero.mp (Nat.le_zero.mp hcard0)
        rw [hf0, Multiset.prod_zero] at hf_ass
        obtain ⟨u_s, hu_s⟩ := hf_ass
        have hsu : s = (u_s : A) := by simpa using hu_s.symm
        rw [hsu] at hsI
        have h1 := I_c.mul_mem_left (u_s⁻¹ : Aˣ).1 hsI
        rwa [Units.inv_mul] at h1
      | succ m ih =>
        intro s f hf_pr hf_ass hsI hcard
        induction f using Multiset.induction_on with
        | empty =>
          rw [Multiset.prod_zero] at hf_ass
          obtain ⟨u_s, hu_s⟩ := hf_ass
          have hsu : s = (u_s : A) := by simpa using hu_s.symm
          rw [hsu] at hsI
          have h1 := I_c.mul_mem_left (u_s⁻¹ : Aˣ).1 hsI
          rwa [Units.inv_mul] at h1
        | cons π f' _ =>
          have hπ_pr : Prime π := hf_pr π (Multiset.mem_cons_self π f')
          obtain ⟨t, htI, hπ_ndvd_t⟩ := hno_prime π hπ_pr
          obtain ⟨a_s, ha_s⟩ := hsI
          obtain ⟨a_t, ha_t⟩ := htI
          have hcross : a_s * t = a_t * s := IsFractionRing.injective A K_A (by
            rw [map_mul, map_mul, ha_s, ha_t]; ring)
          obtain ⟨u_f, hu_f⟩ := hf_ass
          have hs_eq : s = π * (f'.prod * (u_f : A)) := by
            rw [Multiset.prod_cons] at hu_f
            rw [← hu_f]; ring
          have hπ_dvd_s : π ∣ s := ⟨f'.prod * (u_f : A), hs_eq⟩
          have hπ_dvd_as : π ∣ a_s := by
            have h1 : π ∣ a_s * t := by rw [hcross]; exact dvd_mul_of_dvd_right hπ_dvd_s a_t
            exact (hπ_pr.dvd_or_dvd h1).resolve_right hπ_ndvd_t
          obtain ⟨a', ha'⟩ := hπ_dvd_as
          let s' : A := f'.prod * (u_f : A)
          have hs'_I : s' ∈ I_c := by
            refine ⟨a', ?_⟩
            have hπK0 : algebraMap A K_A π ≠ 0 :=
              (map_ne_zero_iff _ (IsFractionRing.injective A K_A)).mpr hπ_pr.ne_zero
            apply mul_left_cancel₀ hπK0
            rw [← map_mul, ← ha', ha_s, hs_eq, map_mul, mul_assoc]
          have hcard' : f'.card ≤ m := by
            rw [Multiset.card_cons] at hcard; omega
          exact ih s' f' (fun p hp => hf_pr p (Multiset.mem_cons_of_mem hp)) ⟨u_f, rfl⟩ hs'_I hcard'
    obtain ⟨a_1, ha_1⟩ := hs0_range f0.card s0 f0 hf0_pr hf0_ass hs0_mem le_rfl
    exact ⟨a_1, by simpa using ha_1⟩
  choose c_i hc_i using hcoord_mem_A
  refine ⟨∑ i : Fin d, c_i i • b_A i, ?_⟩
  rw [map_sum]
  conv_rhs => rw [← b_E.sum_repr w]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, map_mul, ← hb_E_apply, ← IsScalarTower.algebraMap_apply A B_hat E]
  change algebraMap A E (c_i i) * b_E i = b_E.repr w i • b_E i
  rw [Algebra.smul_def, ← hc_i i, ← IsScalarTower.algebraMap_apply A K_A E]
private lemma local_factor_normal_domain_of_split
    {A K_A B_hat ι : Type*} [CommRing A] [IsDomain A] [IsLocalRing A]
    [Field K_A] [Algebra A K_A] [IsFractionRing A K_A]
    [CommRing B_hat] [Algebra A B_hat] {d : ℕ} (b_A : Module.Basis (Fin d) A B_hat)
    (hdiscr_ne0 : Algebra.discr A b_A ≠ 0)
    (hBhat_ic : ∀ w : Localization (Algebra.algebraMapSubmonoid B_hat (nonZeroDivisors A)),
      IsIntegral A w → w ∈ Set.range (algebraMap B_hat _))
    [Fintype ι] [DecidableEq ι] (Q : ι → Type*) [∀ i, CommRing (Q i)] [∀ i, Nontrivial (Q i)]
    (eSplit : B_hat ≃+* ∀ i : ι, Q i) (i₀ : ι) [IsLocalRing (Q i₀)] :
    letI : Algebra A (Q i₀) :=
      ((Pi.evalRingHom Q i₀).comp (eSplit.toRingHom.comp (algebraMap A B_hat))).toAlgebra
    IsDomain (Q i₀) ∧
    ∀ [IsDomain (Q i₀)],
      IsIntegrallyClosed (Q i₀) ∧
      Module.Finite A (Q i₀) ∧ Module.Free A (Q i₀) ∧
      Module.finrank A (Q i₀) ≤ d ∧
      ∀ {r' : ℕ} (b' : Module.Basis (Fin r') A (Q i₀)) (P₀ : Ideal A) [P₀.IsPrime],
        Algebra.discr A b_A ∉ P₀ → Algebra.discr A b' ∉ P₀ := by
  classical
  let E := Localization (Algebra.algebraMapSubmonoid B_hat (nonZeroDivisors A))
  obtain ⟨r_M, b_M, hr_M_pos, hsum_r, u_split, hdiscr_split⟩ :=
    free_split_of_pi_over_local b_A Q eSplit
  let : ∀ i, Algebra A (Q i) := fun i =>
    ((Pi.evalRingHom Q i).comp (eSplit.toRingHom.comp (algebraMap A B_hat))).toAlgebra
  have hQ_fin : Module.Finite A (Q i₀) := Module.Finite.of_basis (b_M i₀)
  have hQ_free : Module.Free A (Q i₀) := Module.Free.of_basis (b_M i₀)
  have hr_le_d : r_M i₀ ≤ d := by
    rw [← hsum_r]; exact Finset.single_le_sum (f := r_M) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)
  have hdiscr_i0_dvd : Algebra.discr A (b_M i₀) ∣ Algebra.discr A b_A := by
    have h1 : Algebra.discr A (b_M i₀) ∣ ∏ i, Algebra.discr A (b_M i) :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ i₀)
    rw [hdiscr_split] at h1
    exact h1.trans ⟨(u_split⁻¹ : Aˣ).1, by rw [mul_comm, ← mul_assoc, Units.inv_mul, one_mul]⟩
  have hdiscr_i0_ne0 : Algebra.discr A (b_M i₀) ≠ 0 := fun h0 => hdiscr_ne0 (by
    obtain ⟨w, hw⟩ := hdiscr_i0_dvd; rw [hw, h0, zero_mul])
  let E_Q := Localization (Algebra.algebraMapSubmonoid (Q i₀) (nonZeroDivisors A))
  let φ_KA_EQ : K_A →+* E_Q :=
    IsLocalization.lift (M := nonZeroDivisors A) (g := algebraMap A E_Q)
      (fun s => by
        rw [IsScalarTower.algebraMap_apply A (Q i₀) E_Q]
        exact IsLocalization.map_units (M := Algebra.algebraMapSubmonoid (Q i₀) (nonZeroDivisors A)) E_Q
          ⟨algebraMap A (Q i₀) s.1, s.1, s.2, rfl⟩)
  let : Algebra K_A E_Q := φ_KA_EQ.toAlgebra
  have : IsScalarTower A K_A E_Q := ⟨fun a c z => by
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]
    congr 1; change φ_KA_EQ (algebraMap A K_A a) = algebraMap A E_Q a; exact IsLocalization.lift_eq _ a⟩
  let b_EQ : Module.Basis (Fin (r_M i₀)) K_A E_Q := (b_M i₀).localizationLocalization K_A (nonZeroDivisors A) E_Q
  have : FiniteDimensional K_A E_Q := Module.Finite.of_basis b_EQ
  have hdiscr_EQ_ne0 : Algebra.discr K_A b_EQ ≠ 0 := by
    have htr : ∀ z : Q i₀, Algebra.trace K_A E_Q (algebraMap (Q i₀) E_Q z) =
        algebraMap A K_A (Algebra.trace A (Q i₀) z) := fun z => by
      rw [Algebra.trace_eq_matrix_trace b_EQ, Algebra.trace_eq_matrix_trace (b_M i₀)]
      simp only [Matrix.trace, Matrix.diag, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.leftMulMatrix_apply, Algebra.leftMulMatrix_apply,
        LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
        Module.Basis.localizationLocalization_apply]
      change b_EQ.repr (algebraMap (Q i₀) E_Q z * algebraMap (Q i₀) E_Q (b_M i₀ i)) i =
        algebraMap A K_A ((b_M i₀).repr (z * b_M i₀ i) i)
      rw [← map_mul]
      exact Module.Basis.localizationLocalization_repr_algebraMap K_A (nonZeroDivisors A) E_Q (b_M i₀)
        (z * b_M i₀ i) i
    have h1 : Algebra.discr K_A b_EQ = algebraMap A K_A (Algebra.discr A (b_M i₀)) := by
      simp only [Algebra.discr_def, Algebra.traceMatrix, Matrix.det_apply, Matrix.of_apply, map_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Units.smul_def, Units.smul_def, map_zsmul, map_prod]
      congr 1; refine Finset.prod_congr rfl fun i _ => ?_
      change Algebra.trace K_A E_Q (b_EQ (σ i) * b_EQ i) = algebraMap A K_A (Algebra.trace A (Q i₀) (b_M i₀ (σ i) * b_M i₀ i))
      rw [Module.Basis.localizationLocalization_apply, Module.Basis.localizationLocalization_apply, ← map_mul, htr]
    rw [h1]; exact (map_ne_zero_iff _ (IsFractionRing.injective A K_A)).mpr hdiscr_i0_ne0
  have : IsReduced E_Q := isReduced_of_discr_ne_zero b_EQ hdiscr_EQ_ne0
  have hQi_inj : ∀ i : ι, Function.Injective (algebraMap (Q i)
      (Localization (Algebra.algebraMapSubmonoid (Q i) (nonZeroDivisors A)))) := fun i => by
    rw [injective_iff_map_eq_zero]; intro z hz
    obtain ⟨sM, hsz⟩ :=
      (IsLocalization.map_eq_zero_iff (Algebra.algebraMapSubmonoid (Q i) (nonZeroDivisors A)) _ z).mp hz
    obtain ⟨s, hs_nzd, hs_eq⟩ := sM.2
    apply (b_M i).repr.injective; apply Finsupp.ext; intro j
    rw [map_zero, Finsupp.zero_apply]
    have h0 := congr_arg (fun v => (b_M i).repr v j) (show (algebraMap A (Q i) s) * z = 0 by rw [hs_eq]; exact hsz)
    rw [map_zero, Finsupp.zero_apply, ← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left (nonZeroDivisors.ne_zero hs_nzd)
  let proj_i : ∀ i : ι, E →+* Localization (Algebra.algebraMapSubmonoid (Q i) (nonZeroDivisors A)) := fun i =>
    IsLocalization.lift (M := Algebra.algebraMapSubmonoid B_hat (nonZeroDivisors A))
      (g := (algebraMap (Q i) _).comp ((Pi.evalRingHom Q i).comp eSplit.toRingHom))
      (fun ⟨_, s, hs, hs_eq⟩ => hs_eq ▸ IsLocalization.map_units
        (M := Algebra.algebraMapSubmonoid (Q i) (nonZeroDivisors A)) _ ⟨algebraMap A (Q i) s, s, hs, rfl⟩)
  have hQ_ic : ∀ w_Q : E_Q, IsIntegral A w_Q → w_Q ∈ Set.range (algebraMap (Q i₀) E_Q) := by
    intro w_Q hw_Q
    obtain ⟨⟨z_Q, sM⟩, hzw⟩ :=
      IsLocalization.surj (Algebra.algebraMapSubmonoid (Q i₀) (nonZeroDivisors A)) w_Q
    obtain ⟨s, hs_nzd, hs_eq⟩ := sM.2
    have hzw' : w_Q * algebraMap (Q i₀) E_Q (algebraMap A (Q i₀) s) = algebraMap (Q i₀) E_Q z_Q := by
      rw [hs_eq]; exact hzw
    let sB : Algebra.algebraMapSubmonoid B_hat (nonZeroDivisors A) := ⟨algebraMap A B_hat s, s, hs_nzd, rfl⟩
    let w_full : E := IsLocalization.mk' (M := Algebra.algebraMapSubmonoid B_hat (nonZeroDivisors A)) E
      (eSplit.symm (Pi.single i₀ z_Q)) sB
    have hmul_E : w_full * algebraMap B_hat E (algebraMap A B_hat s) =
        algebraMap B_hat E (eSplit.symm (Pi.single i₀ z_Q)) := by
      rw [mul_comm]
      exact IsLocalization.mk'_spec' (M := Algebra.algebraMapSubmonoid B_hat (nonZeroDivisors A)) E _ sB
    have hproj_w : proj_i i₀ w_full = w_Q := by
      have hs_u : IsUnit (algebraMap (Q i₀) E_Q (algebraMap A (Q i₀) s)) :=
        IsLocalization.map_units (M := Algebra.algebraMapSubmonoid (Q i₀) (nonZeroDivisors A)) E_Q
          ⟨algebraMap A (Q i₀) s, s, hs_nzd, rfl⟩
      apply hs_u.mul_right_cancel
      rw [hzw']
      have hmap_s : proj_i i₀ (algebraMap B_hat E (algebraMap A B_hat s)) =
          algebraMap (Q i₀) E_Q (algebraMap A (Q i₀) s) := by
        dsimp only [proj_i]; rw [IsLocalization.lift_eq]; rfl
      rw [← hmap_s, ← map_mul, hmul_E]
      dsimp only [proj_i, E_Q]; rw [IsLocalization.lift_eq]
      simp [RingEquiv.apply_symm_apply]
    have hw_full_int : IsIntegral A w_full := by
      obtain ⟨p, hp_mon, hp_eval⟩ := hw_Q
      refine ⟨Polynomial.X * p, Polynomial.monic_X.mul hp_mon, ?_⟩
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_X]
      let N_deg := p.natDegree + 1
      have hs_uE : IsUnit (algebraMap A E s ^ N_deg) := by
        rw [IsScalarTower.algebraMap_apply A B_hat E]
        exact (IsLocalization.map_units (M := Algebra.algebraMapSubmonoid B_hat (nonZeroDivisors A)) E sB).pow N_deg
      apply hs_uE.mul_left_cancel; rw [mul_zero]
      have h1 : algebraMap A E s * w_full = algebraMap B_hat E (eSplit.symm (Pi.single i₀ z_Q)) := by
        rw [IsScalarTower.algebraMap_apply A B_hat E, mul_comm]; exact hmul_E
      let z_res : B_hat := eSplit.symm (Pi.single i₀ z_Q) * ∑ j ∈ Finset.range (p.natDegree + 1),
        algebraMap A B_hat (p.coeff j * s ^ (p.natDegree - j)) * (eSplit.symm (Pi.single i₀ z_Q)) ^ j
      have hz_res : algebraMap B_hat E z_res =
          algebraMap A E s ^ N_deg * (w_full * Polynomial.eval₂ (algebraMap A E) w_full p) := by
        dsimp only [z_res]
        rw [map_mul, map_sum, Polynomial.eval₂_eq_sum_range, ← mul_assoc,
          show algebraMap A E s ^ N_deg * w_full = algebraMap A E s ^ p.natDegree * (algebraMap A E s * w_full) by
            dsimp only [N_deg]; rw [pow_succ]; ring,
          h1, mul_comm (algebraMap A E s ^ p.natDegree), mul_assoc]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj_le : j ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [map_mul, map_pow, ← h1, mul_pow, ← IsScalarTower.algebraMap_apply A B_hat E, map_mul, map_pow]
        have hexp : p.natDegree - j + j = p.natDegree := Nat.sub_add_cancel hj_le
        calc algebraMap A E (p.coeff j) * algebraMap A E s ^ (p.natDegree - j) * (algebraMap A E s ^ j * w_full ^ j)
            = algebraMap A E s ^ (p.natDegree - j + j) * (algebraMap A E (p.coeff j) * w_full ^ j) := by
                rw [pow_add]; ring
          _ = algebraMap A E s ^ p.natDegree * (algebraMap A E (p.coeff j) * w_full ^ j) := by rw [hexp]
      rw [← hz_res]
      have hz_res0 : z_res = 0 := by
        apply eSplit.injective; rw [map_zero]; ext i
        by_cases hi : i = i₀
        · subst i
          apply hQi_inj i₀; rw [Pi.zero_apply, map_zero]
          have h1' : algebraMap (Q i₀) E_Q (eSplit z_res i₀) = proj_i i₀ (algebraMap B_hat E z_res) := by
            dsimp only [proj_i]; rw [IsLocalization.lift_eq]; rfl
          rw [h1', hz_res, map_mul, map_mul, Polynomial.hom_eval₂]
          have hcomp : (proj_i i₀).comp (algebraMap A E) = algebraMap A E_Q := by
            ext a
            rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply A B_hat E,
              IsScalarTower.algebraMap_apply A (Q i₀) E_Q]
            dsimp only [proj_i]; exact IsLocalization.lift_eq _ _
          rw [hcomp, hproj_w, hp_eval, mul_zero, mul_zero]
        · apply hQi_inj i; rw [Pi.zero_apply, map_zero]
          have h1' : algebraMap (Q i) _ (eSplit z_res i) = proj_i i (algebraMap B_hat E z_res) := by
            dsimp only [proj_i]; rw [IsLocalization.lift_eq]; rfl
          rw [h1', hz_res, map_mul, map_mul]
          have hwM0 : proj_i i w_full = 0 := by
            have hs_uM : IsUnit (proj_i i (algebraMap B_hat E (algebraMap A B_hat s))) := by
              have hle : proj_i i (algebraMap B_hat E (algebraMap A B_hat s)) = algebraMap (Q i) _ (algebraMap A (Q i) s) := by
                dsimp only [proj_i]; exact IsLocalization.lift_eq _ _
              rw [hle]
              exact IsLocalization.map_units (M := Algebra.algebraMapSubmonoid (Q i) (nonZeroDivisors A)) _
                ⟨algebraMap A (Q i) s, s, hs_nzd, rfl⟩
            apply hs_uM.mul_right_cancel; rw [zero_mul, ← map_mul, hmul_E]
            dsimp only [proj_i]; rw [IsLocalization.lift_eq]
            simp [RingEquiv.apply_symm_apply, Pi.single_eq_of_ne hi]
          rw [hwM0, zero_mul, mul_zero]
      rw [hz_res0, map_zero]
    obtain ⟨zB, hzB⟩ := hBhat_ic w_full hw_full_int
    refine ⟨eSplit zB i₀, ?_⟩
    have h1 : algebraMap (Q i₀) E_Q (eSplit zB i₀) = proj_i i₀ (algebraMap B_hat E zB) := by
      dsimp only [proj_i]; rw [IsLocalization.lift_eq]; rfl
    rw [h1, hzB, hproj_w]
  obtain ⟨hfield_EQ, hdom_Q⟩ := isField_and_domain_of_local_idempotent_closed (K₀ := K_A)
    (algebraMap (Q i₀) E_Q) (hQi_inj i₀) fun e_id he_sq =>
      hQ_ic e_id ⟨Polynomial.X ^ 2 - Polynomial.X,
        by
          have h1 : (Polynomial.X ^ 2 - Polynomial.X : Polynomial A) = Polynomial.X ^ 2 + (-Polynomial.X) := sub_eq_add_neg _ _
          rw [h1]; exact Polynomial.monic_X_pow_add (by simp),
        by simp [sq, he_sq]⟩
  refine ⟨hdom_Q, ?_⟩
  intro _
  let : Field E_Q := hfield_EQ.toField
  have hfrac_Q : IsFractionRing (Q i₀) E_Q := by
    refine ⟨⟨fun s => isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (hQi_inj i₀)).mpr (nonZeroDivisors.ne_zero s.2)),
      fun z => ?_, fun h => ⟨1, by simp [hQi_inj i₀ h]⟩⟩⟩
    obtain ⟨⟨a_q, sM⟩, has⟩ :=
      IsLocalization.surj (Algebra.algebraMapSubmonoid (Q i₀) (nonZeroDivisors A)) z
    obtain ⟨s, hs_nzd, hs_eq⟩ := sM.2
    have hs_Q_nzd : algebraMap A (Q i₀) s ∈ nonZeroDivisors (Q i₀) :=
      mem_nonZeroDivisors_of_ne_zero fun h0 => nonZeroDivisors.ne_zero hs_nzd (by
        have h2 := congr_arg (fun v => (b_M i₀).repr v ⟨0, hr_M_pos i₀⟩) (show s • b_M i₀ ⟨0, hr_M_pos i₀⟩ = 0 by
          rw [Algebra.smul_def, h0, zero_mul])
        rw [map_smul, Finsupp.smul_apply, (b_M i₀).repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one,
          map_zero, Finsupp.zero_apply] at h2
        exact h2)
    exact ⟨(a_q, ⟨algebraMap A (Q i₀) s, hs_Q_nzd⟩), by dsimp only; rw [hs_eq]; exact has⟩
  have hQ_IC : IsIntegrallyClosed (Q i₀) := by
    rw [isIntegrallyClosed_iff E_Q]
    intro z hz
    have : Algebra.IsIntegral A (Q i₀) := Algebra.IsIntegral.of_finite A (Q i₀)
    exact hQ_ic z (isIntegral_trans (R := A) (A := Q i₀) (x := z) hz)
  have hfinrank_le : Module.finrank A (Q i₀) ≤ d := by
    rw [Module.finrank_eq_card_basis (b_M i₀), Fintype.card_fin]; exact hr_le_d
  have hdiscr_any : ∀ {r' : ℕ} (b' : Module.Basis (Fin r') A (Q i₀)) (P₀ : Ideal A) [P₀.IsPrime],
      Algebra.discr A b_A ∉ P₀ → Algebra.discr A b' ∉ P₀ := by
    intro r' b' P₀ hP₀ hnot hmem
    have hr'_eq : r' = r_M i₀ := by
      have h1 := Module.finrank_eq_card_basis b'
      have h2 := Module.finrank_eq_card_basis (b_M i₀)
      simp only [Fintype.card_fin] at h1 h2; omega
    subst hr'_eq
    let T : Matrix (Fin (r_M i₀)) (Fin (r_M i₀)) A := (b_M i₀).toMatrix b'
    have hT_det : IsUnit T.det := by
      have hmul : T * (b'.toMatrix (b_M i₀)) = 1 := Module.Basis.toMatrix_mul_toMatrix_flip (b_M i₀) b'
      exact isUnit_iff_exists_inv.mpr ⟨(b'.toMatrix (b_M i₀)).det, by rw [← Matrix.det_mul, hmul, Matrix.det_one]⟩
    have hb'_vec : (b' : Fin (r_M i₀) → Q i₀) =
        Matrix.vecMul (b_M i₀ : Fin (r_M i₀) → Q i₀) (T.map (algebraMap A (Q i₀))) := by
      ext j
      simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, T]
      conv_lhs => rw [← (b_M i₀).sum_repr (b' j)]
      refine Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, mul_comm]; rfl
    have hdiscr_eq : Algebra.discr A b' = T.det ^ 2 * Algebra.discr A (b_M i₀) := by
      rw [hb'_vec]
      exact Algebra.discr_of_matrix_vecMul (b_M i₀ : Fin (r_M i₀) → Q i₀) T
    rw [hdiscr_eq] at hmem
    have hi0_P₀ : Algebra.discr A (b_M i₀) ∈ P₀ :=
      (hP₀.mem_or_mem hmem).resolve_left fun hT_P₀ =>
        hP₀.ne_top (Ideal.eq_top_of_isUnit_mem P₀ hT_P₀ (hT_det.pow 2))
    obtain ⟨w, hw⟩ := hdiscr_i0_dvd
    exact hnot (hw ▸ Ideal.mul_mem_right w P₀ hi0_P₀)
  exact ⟨hQ_IC, hQ_fin, hQ_free, hfinrank_le, hdiscr_any⟩
private lemma discr_mul_mem_range_of_isIntegral {A K_A B_hat : Type*}
    [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Field K_A] [Algebra A K_A] [IsFractionRing A K_A]
    [CommRing B_hat] [Algebra A B_hat] {d : ℕ} (b_A : Module.Basis (Fin d) A B_hat)
    (hdiscr_ne0 : Algebra.discr A b_A ≠ 0)
    {w : Localization (Algebra.algebraMapSubmonoid B_hat (nonZeroDivisors A))}
    (hw_int : IsIntegral A w) :
    let E := Localization (Algebra.algebraMapSubmonoid B_hat (nonZeroDivisors A))
    algebraMap A E (Algebra.discr A b_A) * w ∈ Set.range (algebraMap B_hat E) := by
  classical
  let E := Localization (Algebra.algebraMapSubmonoid B_hat (nonZeroDivisors A))
  let φ_KA_E : K_A →+* E :=
    IsLocalization.lift (M := nonZeroDivisors A) (g := algebraMap A E)
      (fun s => by
        rw [IsScalarTower.algebraMap_apply A B_hat E]
        exact IsLocalization.map_units (M := Algebra.algebraMapSubmonoid B_hat (nonZeroDivisors A)) E
          ⟨algebraMap A B_hat s.1, s.1, s.2, rfl⟩)
  let : Algebra K_A E := φ_KA_E.toAlgebra
  have : IsScalarTower A K_A E := ⟨fun a c z => by
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]
    congr 1; change φ_KA_E (algebraMap A K_A a) = algebraMap A E a
    dsimp only [φ_KA_E]; exact IsLocalization.lift_eq _ a⟩
  let b_E : Module.Basis (Fin d) K_A E := b_A.localizationLocalization K_A (nonZeroDivisors A) E
  have hb_E_apply : ∀ i : Fin d, b_E i = algebraMap B_hat E (b_A i) := fun i =>
    Module.Basis.localizationLocalization_apply K_A (nonZeroDivisors A) E b_A i
  have htr_B : ∀ z : B_hat, Algebra.trace K_A E (algebraMap B_hat E z) =
      algebraMap A K_A (Algebra.trace A B_hat z) := fun z => by
    rw [Algebra.trace_eq_matrix_trace b_E, Algebra.trace_eq_matrix_trace b_A]
    simp only [Matrix.trace, Matrix.diag, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.leftMulMatrix_apply, Algebra.leftMulMatrix_apply,
      LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, hb_E_apply]
    change b_E.repr (algebraMap B_hat E z * algebraMap B_hat E (b_A i)) i =
      algebraMap A K_A (b_A.repr (z * b_A i) i)
    rw [← map_mul]
    exact Module.Basis.localizationLocalization_repr_algebraMap K_A (nonZeroDivisors A) E b_A (z * b_A i) i
  have hdiscr_E : Algebra.discr K_A b_E = algebraMap A K_A (Algebra.discr A b_A) := by
    simp only [Algebra.discr_def, Algebra.traceMatrix, Matrix.det_apply, Matrix.of_apply, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, Units.smul_def, map_zsmul, map_prod]
    congr 1; refine Finset.prod_congr rfl fun i _ => ?_
    change Algebra.trace K_A E (b_E (σ i) * b_E i) = algebraMap A K_A (Algebra.trace A B_hat (b_A (σ i) * b_A i))
    rw [hb_E_apply, hb_E_apply, ← map_mul, htr_B]
  have hdiscr_E_ne0 : Algebra.discr K_A b_E ≠ 0 := by
    rw [hdiscr_E]; exact (map_ne_zero_iff _ (IsFractionRing.injective A K_A)).mpr hdiscr_ne0
  have htr_mem : ∀ j : Fin d, Algebra.trace K_A E (w * b_E j) ∈ Set.range (algebraMap A K_A) := fun j => by
    have hbj_int : IsIntegral A (b_E j) := by
      rw [hb_E_apply]
      have : Module.Finite A B_hat := Module.Finite.of_basis b_A
      obtain ⟨p, hp_mon, hp_eval⟩ := (Algebra.IsIntegral.of_finite A B_hat).isIntegral (b_A j)
      refine ⟨p, hp_mon, ?_⟩
      have h2 := congr_arg (algebraMap B_hat E) hp_eval
      rw [map_zero, Polynomial.hom_eval₂] at h2
      have hcomp : (algebraMap B_hat E).comp (algebraMap A B_hat) = algebraMap A E := by
        ext a; exact (IsScalarTower.algebraMap_apply A B_hat E a).symm
      rwa [hcomp] at h2
    exact trace_mem_of_isIntegral_of_discr_ne_zero b_E hdiscr_E_ne0 (hw_int.mul hbj_int)
  choose tr_a htr_a using htr_mem
  let T_A : Matrix (Fin d) (Fin d) A := Algebra.traceMatrix A b_A
  have hvec_eq : (T_A.map (algebraMap A K_A)).mulVec (fun j => b_E.repr w j) =
      fun j => algebraMap A K_A (tr_a j) := by
    ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, T_A, Algebra.traceMatrix_apply,
      Algebra.traceForm_apply]
    rw [htr_a j]
    conv_rhs => rw [← b_E.sum_repr w, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Algebra.smul_mul_assoc, map_smul, smul_eq_mul, mul_comm (b_E.repr w l),
      hb_E_apply, hb_E_apply, ← map_mul (algebraMap B_hat E), htr_B, mul_comm (b_A l) (b_A j)]
  let c_A : Fin d → A := T_A.adjugate.mulVec tr_a
  have hc_A_eq : ∀ j : Fin d, algebraMap A K_A (c_A j) =
      algebraMap A K_A (Algebra.discr A b_A) * b_E.repr w j := fun j => by
    have h1 := congr_fun (congr_arg (T_A.adjugate.map (algebraMap A K_A)).mulVec hvec_eq) j
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, Matrix.adjugate_mul] at h1
    change algebraMap A K_A ((T_A.adjugate.mulVec tr_a) j) = algebraMap A K_A T_A.det * b_E.repr w j
    have h_lhs : ((T_A.det • (1 : Matrix (Fin d) (Fin d) A)).map (algebraMap A K_A)).mulVec
        (fun l => b_E.repr w l) j = algebraMap A K_A T_A.det * b_E.repr w j := by
      simp [Matrix.mulVec, dotProduct, Matrix.one_apply, apply_ite (algebraMap A K_A)]
    rw [← h_lhs, h1]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul]
  refine ⟨∑ j : Fin d, c_A j • b_A j, ?_⟩
  rw [map_sum]
  conv_rhs => rw [← b_E.sum_repr w, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Algebra.smul_def, map_mul, ← hb_E_apply, ← IsScalarTower.algebraMap_apply A B_hat E]
  have hsc : algebraMap A E (c_A j) = algebraMap A E (Algebra.discr A b_A) * algebraMap K_A E (b_E.repr w j) := by
    rw [IsScalarTower.algebraMap_apply A K_A E (c_A j), hc_A_eq j, map_mul,
      ← IsScalarTower.algebraMap_apply A K_A E]
  rw [hsc, Algebra.smul_def, mul_assoc]
private lemma dvr_of_tame_branch_loc_max
    {D_u B_u A_x S : Type*}
    [CommRing D_u] [IsDomain D_u] [IsDiscreteValuationRing D_u]
    [CommRing B_u] [IsDedekindDomain B_u]
    [Algebra D_u B_u] [Module.Finite D_u B_u]
    [CommRing A_x] [IsDomain A_x] [IsDiscreteValuationRing A_x]
    [CommRing S] [Algebra A_x S] [IsNoetherianRing S]
    (ι_Du_Ax : D_u →+* A_x) (ι_Bu_S : B_u →+* S)
    (hcomm : ∀ z : D_u, ι_Bu_S (algebraMap D_u B_u z) = algebraMap A_x S (ι_Du_Ax z))
    {d : ℕ} (b_S : Module.Basis (Fin d) A_x S) (b_Bu : Fin d → B_u)
    (hb_compat : ∀ i : Fin d, ι_Bu_S (b_Bu i) = b_S i)
    (hspan_Bu : ∀ z : B_u, ∃ c : Fin d → D_u, z = ∑ i, c i • b_Bu i)
    (u_Du : D_u)
    (hu_max : maximalIdeal D_u = Ideal.span ({u_Du} : Set D_u))
    (hx_Ax : maximalIdeal A_x = Ideal.span ({ι_Du_Ax u_Du} : Set A_x))
    (hx_nzd : ∀ y : S, algebraMap A_x S (ι_Du_Ax u_Du) * y = 0 → y = 0)
    (hu_Bu_ne0 : algebraMap D_u B_u u_Du ≠ 0)
    (htame : ringChar (D_u ⧸ maximalIdeal D_u) = 0 ∨ d < ringChar (D_u ⧸ maximalIdeal D_u))
    (M : Ideal S) [hM_max : M.IsMaximal] :
    IsDomain (Localization.AtPrime M) ∧
    ∀ [IsDomain (Localization.AtPrime M)], IsDiscreteValuationRing (Localization.AtPrime M) := by
  classical
  let S_M := Localization.AtPrime M
  have : Module.Finite A_x S := Module.Finite.of_basis b_S
  have : IsNoetherianRing S_M := IsLocalization.isNoetherianRing M.primeCompl S_M inferInstance
  have hInt_Ax : Algebra.IsIntegral A_x S := Algebra.IsIntegral.of_finite A_x S
  have hM_under : M.comap (algebraMap A_x S) = maximalIdeal A_x :=
    IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := A_x) (S := S) M)
  have hx_M : algebraMap A_x S (ι_Du_Ax u_Du) ∈ M := by
    have hx_m : ι_Du_Ax u_Du ∈ maximalIdeal A_x := hx_Ax.symm ▸ Ideal.subset_span rfl
    rw [← hM_under] at hx_m
    exact hx_m
  let p : Ideal B_u := M.comap ι_Bu_S
  have hp_pr : p.IsPrime := Ideal.IsPrime.comap ι_Bu_S
  have hu_Bu_p : algebraMap D_u B_u u_Du ∈ p := by
    change ι_Bu_S (algebraMap D_u B_u u_Du) ∈ M
    rw [hcomm u_Du]; exact hx_M
  have hp_ne0 : p ≠ ⊥ := fun h0 => hu_Bu_ne0 (Ideal.mem_bot.mp (h0 ▸ hu_Bu_p))
  have hp_max : p.IsMaximal := hp_pr.isMaximal hp_ne0
  have hBup_dvr : IsDiscreteValuationRing (Localization.AtPrime p) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B_u hp_ne0 (Localization.AtPrime p)
  obtain ⟨ϖ, hϖ_irr⟩ := IsDiscreteValuationRing.exists_irreducible (R := Localization.AtPrime p)
  obtain ⟨⟨π, t_π⟩, hπ_eq⟩ := IsLocalization.surj p.primeCompl ϖ
  have hπ_p : π ∈ p := by
    have hϖ_m : ϖ ∈ maximalIdeal (Localization.AtPrime p) :=
      (IsLocalRing.mem_maximalIdeal ϖ).mpr hϖ_irr.not_isUnit
    have hmul_m : algebraMap B_u (Localization.AtPrime p) π ∈ maximalIdeal (Localization.AtPrime p) := by
      rw [← hπ_eq]; exact Ideal.mul_mem_right _ _ hϖ_m
    have hc : (maximalIdeal (Localization.AtPrime p)).comap (algebraMap B_u (Localization.AtPrime p)) = p :=
      Localization.AtPrime.under_maximalIdeal
    rw [← hc]; exact hmul_m
  have hϖ_span : maximalIdeal (Localization.AtPrime p) = Ideal.span ({algebraMap B_u (Localization.AtPrime p) π} : Set _) := by
    have h1 : maximalIdeal (Localization.AtPrime p) = Ideal.span ({ϖ} : Set _) :=
      (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ_irr
    rw [h1, ← hπ_eq]
    have ht_u : IsUnit (algebraMap B_u (Localization.AtPrime p) t_π.1) :=
      IsLocalization.map_units (Localization.AtPrime p) t_π
    apply le_antisymm
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      obtain ⟨u', hu'⟩ := ht_u
      exact ⟨(u'⁻¹ : _ˣ).1, by rw [mul_assoc, ← hu', Units.mul_inv, mul_one]⟩
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      exact ⟨algebraMap B_u (Localization.AtPrime p) t_π.1, rfl⟩
  obtain ⟨G_p, hG_p⟩ := (IsNoetherian.noetherian p : p.FG)
  have hclear_gen : ∀ g : G_p, ∃ (a : B_u) (t : B_u), t ∉ p ∧ t * g.1 = a * π := fun g => by
    have hg_m : algebraMap B_u (Localization.AtPrime p) g.1 ∈ maximalIdeal (Localization.AtPrime p) := by
      have hc : (maximalIdeal (Localization.AtPrime p)).comap (algebraMap B_u (Localization.AtPrime p)) = p :=
        Localization.AtPrime.under_maximalIdeal
      change g.1 ∈ (maximalIdeal (Localization.AtPrime p)).comap (algebraMap B_u (Localization.AtPrime p))
      rw [hc]
      exact hG_p ▸ Submodule.subset_span g.2
    rw [hϖ_span, Ideal.mem_span_singleton] at hg_m
    obtain ⟨q_loc, hq_loc⟩ := hg_m
    obtain ⟨⟨a_q, s_q⟩, hsq⟩ := IsLocalization.surj p.primeCompl q_loc
    have hEq_loc : algebraMap B_u (Localization.AtPrime p) (s_q.1 * g.1) =
        algebraMap B_u (Localization.AtPrime p) (a_q * π) := by
      rw [map_mul, map_mul, hq_loc, mul_left_comm, mul_comm (algebraMap _ _ s_q.1), hsq, mul_comm]
    obtain ⟨t_q, ht_q⟩ := (IsLocalization.eq_iff_exists p.primeCompl (Localization.AtPrime p)).mp hEq_loc
    exact ⟨t_q.1 * a_q, t_q.1 * s_q.1, hp_pr.mul_notMem t_q.2 s_q.2, by
      have h1 : t_q.1 * (s_q.1 * g.1) = t_q.1 * (a_q * π) := ht_q
      linear_combination h1⟩
  choose a_gen t_gen ht_gen_not hgen_eq using hclear_gen
  let t₀ : B_u := ∏ g : G_p, t_gen g
  have ht₀_not : t₀ ∉ p := by
    dsimp only [t₀]
    have hprod : ∀ (s : Finset G_p), (∏ g ∈ s, t_gen g) ∉ p := fun s => by
      induction s using Finset.induction_on with
      | empty => rw [Finset.prod_empty]; exact hp_pr.one_notMem
      | insert g s hgs ih => rw [Finset.prod_insert hgs]; exact hp_pr.mul_notMem (ht_gen_not g) ih
    exact hprod Finset.univ
  have ht₀_p : ∀ z ∈ p, t₀ * z ∈ Ideal.span ({π} : Set B_u) := fun z hz => by
    have hz' : z ∈ Submodule.span B_u (G_p : Set B_u) := hG_p ▸ hz
    refine Submodule.span_induction (p := fun y _ => t₀ * y ∈ Ideal.span ({π} : Set B_u))
      (fun y hy => by
        rw [Ideal.mem_span_singleton]
        let g : G_p := ⟨y, hy⟩
        let t_rest : B_u := ∏ g' ∈ Finset.univ.erase g, t_gen g'
        refine ⟨t_rest * a_gen g, ?_⟩
        have ht_eq : t₀ = t_gen g * t_rest :=
          (Finset.mul_prod_erase Finset.univ t_gen (Finset.mem_univ g)).symm
        calc t₀ * y = t_rest * (t_gen g * g.1) := by rw [ht_eq]; ring
          _ = π * (t_rest * a_gen g) := by rw [hgen_eq g]; ring)
      (by rw [mul_zero]; exact Ideal.zero_mem _)
      (fun y₁ y₂ _ _ h₁ h₂ => by rw [mul_add]; exact add_mem h₁ h₂)
      (fun c y _ hy => by
        change t₀ * (c * y) ∈ Ideal.span ({π} : Set B_u)
        rw [mul_left_comm]; exact Ideal.mul_mem_left _ c hy) hz'
  let π_M : S_M := algebraMap S S_M (ι_Bu_S π)
  have ht₀_u : IsUnit (algebraMap S S_M (ι_Bu_S t₀)) :=
    IsLocalization.map_units (M := M.primeCompl) S_M ⟨ι_Bu_S t₀, ht₀_not⟩
  have hx_SM_nzd : ∀ z : S_M, algebraMap S S_M (algebraMap A_x S (ι_Du_Ax u_Du)) * z = 0 → z = 0 := fun z hz => by
    obtain ⟨⟨y, s⟩, hys⟩ := IsLocalization.surj M.primeCompl z
    have hmul0 : algebraMap S S_M (algebraMap A_x S (ι_Du_Ax u_Du) * y) = 0 := by
      rw [map_mul, ← hys, ← mul_assoc, hz, zero_mul]
    obtain ⟨t, ht⟩ := (IsLocalization.map_eq_zero_iff M.primeCompl S_M _).mp hmul0
    have hty0 : t.1 * y = 0 := hx_nzd (t.1 * y) (by linear_combination ht)
    have hy_SM0 : algebraMap S S_M y = 0 :=
      (IsLocalization.map_eq_zero_iff M.primeCompl S_M y).mpr ⟨t, hty0⟩
    have hzs0 : z * algebraMap S S_M s.1 = 0 := by rw [hys, hy_SM0]
    exact (IsLocalization.map_units S_M s).mul_left_eq_zero.mp hzs0
  have hπM_dvd_x : ∃ b₀ : S_M, π_M * b₀ = algebraMap S S_M (algebraMap A_x S (ι_Du_Ax u_Du)) := by
    obtain ⟨a₀, ha₀⟩ := Ideal.mem_span_singleton.mp (ht₀_p (algebraMap D_u B_u u_Du) hu_Bu_p)
    obtain ⟨u', hu'⟩ := ht₀_u
    refine ⟨(u'⁻¹ : S_Mˣ).1 * algebraMap S S_M (ι_Bu_S a₀), ?_⟩
    have h1 : algebraMap S S_M (ι_Bu_S (t₀ * algebraMap D_u B_u u_Du)) =
        algebraMap S S_M (ι_Bu_S (π * a₀)) := congr_arg (fun v => algebraMap S S_M (ι_Bu_S v)) ha₀
    rw [map_mul, map_mul, map_mul, map_mul, hcomm u_Du] at h1
    have h2 : (u' : S_M) * algebraMap S S_M (algebraMap A_x S (ι_Du_Ax u_Du)) = π_M * algebraMap S S_M (ι_Bu_S a₀) := by
      rw [hu']; exact h1
    calc π_M * ((u'⁻¹ : S_Mˣ).1 * algebraMap S S_M (ι_Bu_S a₀))
        = (u'⁻¹ : S_Mˣ).1 * (π_M * algebraMap S S_M (ι_Bu_S a₀)) := by ring
      _ = (u'⁻¹ : S_Mˣ).1 * ((u' : S_M) * algebraMap S S_M (algebraMap A_x S (ι_Du_Ax u_Du))) := by rw [h2]
      _ = algebraMap S S_M (algebraMap A_x S (ι_Du_Ax u_Du)) := by rw [← mul_assoc, Units.inv_mul, one_mul]
  have hπM_nzd : ∀ z : S_M, π_M * z = 0 → z = 0 := fun z hz => by
    obtain ⟨b₀, hb₀⟩ := hπM_dvd_x
    exact hx_SM_nzd z (by rw [← hb₀]; linear_combination b₀ * hz)
  have hπM_ne0 : π_M ≠ 0 := fun h0 => one_ne_zero (hπM_nzd 1 (by rw [h0, zero_mul]))
  have hπM_mem_mSM : π_M ∈ maximalIdeal S_M := by
    have hc : (maximalIdeal S_M).comap (algebraMap S S_M) = M := Localization.AtPrime.under_maximalIdeal
    exact (Ideal.mem_comap (f := algebraMap S S_M)).mp (hc.symm ▸ hπ_p)
  have hmax_SM : maximalIdeal S_M = Ideal.span ({π_M} : Set S_M) := by
    apply le_antisymm _ (Ideal.span_singleton_le_iff_mem _ |>.mpr hπM_mem_mSM)
    let k₀ := D_u ⧸ maximalIdeal D_u
    let : Field k₀ := Ideal.Quotient.field (maximalIdeal D_u)
    let L_p := B_u ⧸ p
    let : Field L_p := Ideal.Quotient.field p
    let k_hat := A_x ⧸ maximalIdeal A_x
    let : Field k_hat := Ideal.Quotient.field (maximalIdeal A_x)
    have hp_comap_Du : p.comap (algebraMap D_u B_u) = maximalIdeal D_u := by
      have : Algebra.IsIntegral D_u B_u := Algebra.IsIntegral.of_finite D_u B_u
      exact IsLocalRing.eq_maximalIdeal
        (Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := D_u) (S := B_u) p)
    let : Algebra k₀ L_p := Ideal.Quotient.algebraQuotientOfLEComap (le_of_eq hp_comap_Du.symm)
    have : IsScalarTower D_u k₀ L_p := IsScalarTower.of_algebraMap_eq fun r => by
      change Ideal.Quotient.mk p (algebraMap D_u B_u r) =
        Ideal.quotientMap p (algebraMap D_u B_u) _ (Ideal.Quotient.mk (maximalIdeal D_u) r)
      rw [Ideal.quotientMap_mk]
    have hspan_Lp : Submodule.span k₀ (Set.range fun i => Ideal.Quotient.mk p (b_Bu i)) = ⊤ := by
      rw [eq_top_iff]; intro q _
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
      obtain ⟨c, rfl⟩ := hspan_Bu z
      rw [map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      have hsm : Ideal.Quotient.mk p (c i • b_Bu i) =
          (Ideal.Quotient.mk (maximalIdeal D_u) (c i)) • Ideal.Quotient.mk p (b_Bu i) := by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul]; congr 1
      rw [hsm]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have : FiniteDimensional k₀ L_p :=
      Module.Finite.of_fg_top ⟨Finset.univ.image fun i => Ideal.Quotient.mk p (b_Bu i), by
        simpa [Finset.coe_image, Finset.coe_univ, Set.image_univ] using hspan_Lp⟩
    have hfinrank_Lp : Module.finrank k₀ L_p ≤ d := by
      let f : (Fin d → k₀) →ₗ[k₀] L_p :=
        { toFun := fun v => ∑ i, v i • Ideal.Quotient.mk p (b_Bu i)
          map_add' := fun v w => by simp [Pi.add_apply, add_smul, Finset.sum_add_distrib]
          map_smul' := fun c v => by simp [Pi.smul_apply, Finset.smul_sum, smul_smul] }
      have hsurj : Function.Surjective f := fun q =>
        (Submodule.mem_span_range_iff_exists_fun k₀).mp (hspan_Lp ▸ Submodule.mem_top)
      have h1 := LinearMap.finrank_range_add_finrank_ker f
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun] at h1
      omega
    have : Algebra.IsSeparable k₀ L_p := by
      refine isSeparable_of_finrank_lt_ringChar ?_
      rcases htame with hc0 | hlt
      · exact Or.inl hc0
      · exact Or.inr (lt_of_le_of_lt hfinrank_Lp hlt)
    obtain ⟨α_bar, hα_bar⟩ := Field.exists_primitive_element k₀ L_p
    obtain ⟨α, hα⟩ := Ideal.Quotient.mk_surjective α_bar
    let g : Polynomial k₀ := minpoly k₀ α_bar
    have hg_sep : g.Separable := Algebra.IsSeparable.isSeparable k₀ α_bar
    have hg_mon : g.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral α_bar)
    let liftK₀ : k₀ → D_u := fun c => (Ideal.Quotient.mk_surjective c).choose
    have hliftK₀ : ∀ c : k₀, Ideal.Quotient.mk (maximalIdeal D_u) (liftK₀ c) = c := fun c =>
      (Ideal.Quotient.mk_surjective c).choose_spec
    let G : Polynomial D_u := ∑ k ∈ Finset.range (g.natDegree + 1),
      Polynomial.C (liftK₀ (g.coeff k)) * Polynomial.X ^ k
    have hG_map : G.map (Ideal.Quotient.mk (maximalIdeal D_u)) = g := by
      ext k
      rw [Polynomial.coeff_map, ← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply]
      by_cases hk : k ≤ g.natDegree
      · rw [Finset.sum_eq_single k]
        · simp [hliftK₀]
        · intro j _ hjk; simp [hjk.symm]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      · rw [Finset.sum_eq_zero fun j hj => by
          have hjk : k ≠ j := by have := Finset.mem_range.mp hj; omega
          simp [hjk], map_zero,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    have hG_α_p : Polynomial.eval₂ (algebraMap D_u B_u) α G ∈ p := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have hcomp : (Ideal.Quotient.mk p).comp (algebraMap D_u B_u) =
          (algebraMap k₀ L_p).comp (Ideal.Quotient.mk (maximalIdeal D_u)) := by
        ext r; change Ideal.Quotient.mk p (algebraMap D_u B_u r) =
          Ideal.quotientMap p (algebraMap D_u B_u) (le_of_eq hp_comap_Du.symm)
            (Ideal.Quotient.mk (maximalIdeal D_u) r)
        rw [Ideal.quotientMap_mk]
      rw [Polynomial.hom_eval₂, hcomp, ← Polynomial.eval₂_map, hG_map, hα]
      exact minpoly.aeval k₀ α_bar
    have hb_poly : ∀ i : Fin d,
        ∃ P_i : Polynomial D_u, b_Bu i - Polynomial.eval₂ (algebraMap D_u B_u) α P_i ∈ p := fun i => by
      have hmem : Ideal.Quotient.mk p (b_Bu i) ∈ IntermediateField.adjoin k₀ ({α_bar} : Set L_p) :=
        hα_bar.symm ▸ IntermediateField.mem_top
      have halg_eq : (IntermediateField.adjoin k₀ ({α_bar} : Set L_p)).toSubalgebra =
          Algebra.adjoin k₀ ({α_bar} : Set L_p) :=
        IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
          (Algebra.IsIntegral.isIntegral α_bar).isAlgebraic
      have hmem' : Ideal.Quotient.mk p (b_Bu i) ∈ Algebra.adjoin k₀ ({α_bar} : Set L_p) := by
        rw [← halg_eq]; exact hmem
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem'
      obtain ⟨q_poly, hq_poly⟩ := hmem'
      let P_i : Polynomial D_u := ∑ k ∈ Finset.range (q_poly.natDegree + 1),
        Polynomial.C (liftK₀ (q_poly.coeff k)) * Polynomial.X ^ k
      have hPi_map : P_i.map (Ideal.Quotient.mk (maximalIdeal D_u)) = q_poly := by
        ext k
        rw [Polynomial.coeff_map, ← Polynomial.lcoeff_apply, map_sum]
        simp only [Polynomial.lcoeff_apply]
        by_cases hk : k ≤ q_poly.natDegree
        · rw [Finset.sum_eq_single k]
          · simp [hliftK₀]
          · intro j _ hjk; simp [hjk.symm]
          · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
        · rw [Finset.sum_eq_zero fun j hj => by
            have hjk : k ≠ j := by have := Finset.mem_range.mp hj; omega
            simp [hjk], map_zero,
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      refine ⟨P_i, ?_⟩
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
      have hcomp : (Ideal.Quotient.mk p).comp (algebraMap D_u B_u) =
          (algebraMap k₀ L_p).comp (Ideal.Quotient.mk (maximalIdeal D_u)) := by
        ext r; change Ideal.Quotient.mk p (algebraMap D_u B_u r) =
          Ideal.quotientMap p (algebraMap D_u B_u) (le_of_eq hp_comap_Du.symm)
            (Ideal.Quotient.mk (maximalIdeal D_u) r)
        rw [Ideal.quotientMap_mk]
      rw [Polynomial.hom_eval₂, hcomp, ← Polynomial.eval₂_map, hPi_map, hα]
      exact hq_poly.symm
    choose P_b hP_b using hb_poly
    let Q_M := S_M ⧸ Ideal.span ({π_M} : Set S_M)
    have hAx_to_QM_ker : maximalIdeal A_x ≤ RingHom.ker ((Ideal.Quotient.mk (Ideal.span ({π_M} : Set S_M))).comp
        ((algebraMap S S_M).comp (algebraMap A_x S))) := by
      rw [hx_Ax, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, RingHom.comp_apply, RingHom.comp_apply,
        Ideal.Quotient.eq_zero_iff_mem]
      obtain ⟨b₀, hb₀⟩ := hπM_dvd_x
      rw [← hb₀]; exact Ideal.mem_span_singleton.mpr ⟨b₀, rfl⟩
    let ι_khat_QM : k_hat →+* Q_M :=
      Ideal.Quotient.lift (maximalIdeal A_x)
        ((Ideal.Quotient.mk (Ideal.span ({π_M} : Set S_M))).comp ((algebraMap S S_M).comp (algebraMap A_x S)))
        (fun a ha => hAx_to_QM_ker ha)
    let ψ : Polynomial k_hat →+* Q_M :=
      Polynomial.eval₂RingHom ι_khat_QM (Ideal.Quotient.mk (Ideal.span ({π_M} : Set S_M)) (algebraMap S S_M (ι_Bu_S α)))
    have hDu_m_le : maximalIdeal D_u ≤ (maximalIdeal A_x).comap ι_Du_Ax := by
      rw [hu_max, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
      exact hx_Ax.symm ▸ Ideal.subset_span rfl
    let ι_k0_khat : k₀ →+* k_hat := Ideal.quotientMap (maximalIdeal A_x) ι_Du_Ax hDu_m_le
    have hcomm_Du : ∀ d₀ : D_u,
        ι_khat_QM (ι_k0_khat (Ideal.Quotient.mk (maximalIdeal D_u) d₀)) =
          Ideal.Quotient.mk (Ideal.span ({π_M} : Set S_M)) (algebraMap S S_M (ι_Bu_S (algebraMap D_u B_u d₀))) := fun d₀ => by
      rw [hcomm d₀]
      change ι_khat_QM (Ideal.Quotient.mk (maximalIdeal A_x) (ι_Du_Ax d₀)) = _
      rfl
    let g_hat : Polynomial k_hat := g.map ι_k0_khat
    have hψ_ghat : ψ g_hat = 0 := by
      dsimp only [g_hat]
      rw [← hG_map, Polynomial.map_map]
      change Polynomial.eval₂ ι_khat_QM _ (G.map (ι_k0_khat.comp (Ideal.Quotient.mk (maximalIdeal D_u)))) = 0
      rw [Polynomial.eval₂_map]
      let g_hom : B_u →+* Q_M :=
        (Ideal.Quotient.mk (Ideal.span ({π_M} : Set S_M))).comp ((algebraMap S S_M).comp ι_Bu_S)
      have hcomp : ι_khat_QM.comp (ι_k0_khat.comp (Ideal.Quotient.mk (maximalIdeal D_u))) =
          g_hom.comp (algebraMap D_u B_u) := by
        ext d₀; exact hcomm_Du d₀
      rw [hcomp]
      change Polynomial.eval₂ (g_hom.comp (algebraMap D_u B_u)) (g_hom α) G = 0
      rw [← Polynomial.hom_eval₂]
      change Ideal.Quotient.mk (Ideal.span ({π_M} : Set S_M))
          (algebraMap S S_M (ι_Bu_S (Polynomial.eval₂ (algebraMap D_u B_u) α G))) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      obtain ⟨a_g, ha_g⟩ := Ideal.mem_span_singleton.mp (ht₀_p _ hG_α_p)
      obtain ⟨u', hu'⟩ := ht₀_u
      have h1 := congr_arg (fun v => algebraMap S S_M (ι_Bu_S v)) ha_g
      rw [map_mul, map_mul, map_mul, map_mul] at h1
      rw [Ideal.mem_span_singleton]
      refine ⟨(u'⁻¹ : S_Mˣ).1 * algebraMap S S_M (ι_Bu_S a_g), ?_⟩
      calc algebraMap S S_M (ι_Bu_S (Polynomial.eval₂ (algebraMap D_u B_u) α G))
          = (u'⁻¹ : S_Mˣ).1 * ((u' : S_M) * algebraMap S S_M (ι_Bu_S (Polynomial.eval₂ (algebraMap D_u B_u) α G))) := by
              rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = (u'⁻¹ : S_Mˣ).1 * (π_M * algebraMap S S_M (ι_Bu_S a_g)) := by rw [hu', h1]
        _ = π_M * ((u'⁻¹ : S_Mˣ).1 * algebraMap S S_M (ι_Bu_S a_g)) := by ring
    have hS_in_range : ∀ y : S, Ideal.Quotient.mk (Ideal.span ({π_M} : Set S_M)) (algebraMap S S_M y) ∈ Set.range ψ := by
      intro y
      rw [← b_S.sum_repr y, map_sum, map_sum]
      suffices ∀ i, Ideal.Quotient.mk (Ideal.span ({π_M} : Set S_M)) (algebraMap S S_M (b_S.repr y i • b_S i)) ∈ Set.range ψ by
        choose f_i hf_i using this
        exact ⟨∑ i, f_i i, by rw [map_sum]; exact Finset.sum_congr rfl fun i _ => hf_i i⟩
      intro i
      have hbi_eq : Ideal.Quotient.mk (Ideal.span ({π_M} : Set S_M)) (algebraMap S S_M (b_S i)) =
          ψ ((P_b i).map (ι_k0_khat.comp (Ideal.Quotient.mk (maximalIdeal D_u)))) := by
        change _ = Polynomial.eval₂ ι_khat_QM _ ((P_b i).map (ι_k0_khat.comp (Ideal.Quotient.mk (maximalIdeal D_u))))
        rw [Polynomial.eval₂_map]
        let g_hom : B_u →+* Q_M :=
          (Ideal.Quotient.mk (Ideal.span ({π_M} : Set S_M))).comp ((algebraMap S S_M).comp ι_Bu_S)
        have hcomp : ι_khat_QM.comp (ι_k0_khat.comp (Ideal.Quotient.mk (maximalIdeal D_u))) =
            g_hom.comp (algebraMap D_u B_u) := by ext d₀; exact hcomm_Du d₀
        rw [hcomp]
        change _ = Polynomial.eval₂ (g_hom.comp (algebraMap D_u B_u)) (g_hom α) (P_b i)
        rw [← Polynomial.hom_eval₂]
        change Ideal.Quotient.mk (Ideal.span ({π_M} : Set S_M)) (algebraMap S S_M (b_S i)) =
          Ideal.Quotient.mk (Ideal.span ({π_M} : Set S_M))
            (algebraMap S S_M (ι_Bu_S (Polynomial.eval₂ (algebraMap D_u B_u) α (P_b i))))
        rw [← hb_compat i]
        apply Ideal.Quotient.eq.mpr
        rw [← map_sub, ← map_sub]
        obtain ⟨a_i, ha_i⟩ := Ideal.mem_span_singleton.mp (ht₀_p _ (hP_b i))
        obtain ⟨u', hu'⟩ := ht₀_u
        have h1 := congr_arg (fun v => algebraMap S S_M (ι_Bu_S v)) ha_i
        rw [map_mul, map_mul, map_mul, map_mul] at h1
        rw [Ideal.mem_span_singleton]
        refine ⟨(u'⁻¹ : S_Mˣ).1 * algebraMap S S_M (ι_Bu_S a_i), ?_⟩
        calc algebraMap S S_M (ι_Bu_S (b_Bu i - Polynomial.eval₂ (algebraMap D_u B_u) α (P_b i)))
            = (u'⁻¹ : S_Mˣ).1 * ((u' : S_M) *
                algebraMap S S_M (ι_Bu_S (b_Bu i - Polynomial.eval₂ (algebraMap D_u B_u) α (P_b i)))) := by
                  rw [← mul_assoc, Units.inv_mul, one_mul]
          _ = (u'⁻¹ : S_Mˣ).1 * (π_M * algebraMap S S_M (ι_Bu_S a_i)) := by rw [hu', h1]
          _ = π_M * ((u'⁻¹ : S_Mˣ).1 * algebraMap S S_M (ι_Bu_S a_i)) := by ring
      refine ⟨Polynomial.C (Ideal.Quotient.mk (maximalIdeal A_x) (b_S.repr y i)) *
          (P_b i).map (ι_k0_khat.comp (Ideal.Quotient.mk (maximalIdeal D_u))), ?_⟩
      rw [map_mul, ← hbi_eq, Algebra.smul_def, map_mul, map_mul]
      congr 1
      change Polynomial.eval₂ ι_khat_QM _ (Polynomial.C _) = _
      rw [Polynomial.eval₂_C]; rfl
    have hπ_le_mSM : Ideal.span ({π_M} : Set S_M) ≤ maximalIdeal S_M :=
      (Ideal.span_singleton_le_iff_mem _).mpr hπM_mem_mSM
    have : Nontrivial Q_M := Ideal.Quotient.nontrivial_iff.mpr
      (ne_top_of_le_ne_top (maximalIdeal.isMaximal S_M).ne_top hπ_le_mSM)
    have : IsLocalRing Q_M := IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
    let Q₀ : Ideal (Polynomial k_hat) := (maximalIdeal Q_M).comap ψ
    have hQ₀_pr : Q₀.IsPrime := Ideal.IsPrime.comap ψ
    have hghat_Q₀ : g_hat ∈ Q₀ := by change ψ g_hat ∈ maximalIdeal Q_M; rw [hψ_ghat]; exact Ideal.zero_mem _
    have hghat_ne0 : g_hat ≠ 0 := by
      dsimp only [g_hat]
      exact (hg_mon.map ι_k0_khat).ne_zero
    have hQ₀_ne0 : Q₀ ≠ ⊥ := fun h0 => hghat_ne0 (Ideal.mem_bot.mp (h0 ▸ hghat_Q₀))
    obtain ⟨q₀, hq₀_span⟩ := IsPrincipalIdealRing.principal Q₀
    have hq₀_ne0 : q₀ ≠ 0 := fun h0 => hQ₀_ne0 (by rw [hq₀_span, h0, Ideal.span_singleton_eq_bot])
    have hq₀_span' : Ideal.span ({q₀} : Set (Polynomial k_hat)) = Q₀ := hq₀_span.symm
    have hq₀_pr : Prime q₀ := (Ideal.span_singleton_prime hq₀_ne0).mp (hq₀_span' ▸ hQ₀_pr)
    obtain ⟨r₀, hr₀⟩ := Ideal.mem_span_singleton.mp (hq₀_span ▸ hghat_Q₀)
    have hghat_sep : g_hat.Separable := hg_sep.map
    have hr₀_not_Q₀ : r₀ ∉ Q₀ := by
      intro hr₀_mem
      rw [hq₀_span, Ideal.mem_span_singleton] at hr₀_mem
      obtain ⟨w₀, hw₀⟩ := hr₀_mem
      have hq₀_dvd_g : q₀ ∣ g_hat := ⟨r₀, hr₀⟩
      have hq₀_dvd_der : q₀ ∣ Polynomial.derivative g_hat := by
        rw [hr₀, hw₀, ← mul_assoc, ← sq, Polynomial.derivative_mul, Polynomial.derivative_pow]
        refine ⟨2 * Polynomial.derivative q₀ * w₀ + q₀ * Polynomial.derivative w₀, ?_⟩
        simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, map_ofNat]; ring
      have h1 := hghat_sep
      rw [Polynomial.separable_def] at h1
      obtain ⟨a_s, b_s, hab_s⟩ := h1
      have hq₀_dvd_1 : q₀ ∣ 1 := by
        rw [← hab_s]
        exact dvd_add (dvd_mul_of_dvd_right hq₀_dvd_g a_s) (dvd_mul_of_dvd_right hq₀_dvd_der b_s)
      exact hq₀_pr.not_isUnit (isUnit_of_dvd_one hq₀_dvd_1)
    have hψr₀_u : IsUnit (ψ r₀) := by
      by_contra hnu
      exact hr₀_not_Q₀ ((IsLocalRing.mem_maximalIdeal (ψ r₀)).mpr hnu)
    intro z hz
    obtain ⟨⟨y, s⟩, hys⟩ := IsLocalization.surj M.primeCompl z
    have hy_mSM : algebraMap S S_M y ∈ maximalIdeal S_M := by
      rw [← hys]; exact Ideal.mul_mem_right _ _ hz
    have hy_mem_π : algebraMap S S_M y ∈ Ideal.span ({π_M} : Set S_M) := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      obtain ⟨p_y, hp_y⟩ := hS_in_range y
      have hpy_Q₀ : p_y ∈ Q₀ := by
        change ψ p_y ∈ maximalIdeal Q_M
        rw [hp_y]
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        intro hu
        obtain ⟨v, hv⟩ := hu
        obtain ⟨w_M, hw_M⟩ := Ideal.Quotient.mk_surjective (v⁻¹ : Q_Mˣ).1
        have h1 : algebraMap S S_M y * w_M - 1 ∈ Ideal.span ({π_M} : Set S_M) :=
          Ideal.Quotient.eq.mp (by rw [map_mul, map_one, hw_M, ← hv, Units.mul_inv])
        have h1_m : (1 : S_M) ∈ maximalIdeal S_M := by
          have : (1 : S_M) = algebraMap S S_M y * w_M - (algebraMap S S_M y * w_M - 1) := by ring
          rw [this]; exact sub_mem (Ideal.mul_mem_right _ _ hy_mSM) (hπ_le_mSM h1)
        exact (maximalIdeal.isMaximal S_M).ne_top (Ideal.eq_top_of_isUnit_mem _ h1_m isUnit_one)
      rw [hq₀_span, Ideal.mem_span_singleton] at hpy_Q₀
      obtain ⟨p', hp'⟩ := hpy_Q₀
      have hmul0 : ψ r₀ * Ideal.Quotient.mk (Ideal.span ({π_M} : Set S_M)) (algebraMap S S_M y) = 0 := by
        rw [← hp_y, hp', ← map_mul, mul_left_comm, ← mul_assoc, ← hr₀, map_mul, hψ_ghat, zero_mul]
      exact hψr₀_u.mul_right_eq_zero.mp hmul0
    obtain ⟨u_s, hu_s⟩ := IsLocalization.map_units S_M s
    have hz_eq : z = (u_s⁻¹ : S_Mˣ).1 * algebraMap S S_M y := by
      rw [← hys, ← hu_s, mul_comm z, ← mul_assoc, Units.inv_mul, one_mul]
    rw [hz_eq]; exact Ideal.mul_mem_left _ _ hy_mem_π
  exact dvr_of_isNoetherian_isLocal_maximalIdeal_span_nzd hπM_ne0 hπM_nzd hmax_SM
omit [IsAlgClosed C] [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
private lemma exists_clear_den_normAtPt_dvr
    (Y : SmoothProjSurface C (K0Field C)) (P : Y.toProjModel.ClosedPt)
    (q_u : Ideal P.1) (hqu_pr : q_u.IsPrime) (D_u : Y.toProjModel.PrimeDiv)
    (hDu_eq : D_u.1 = locSubalgebra P.1 q_u) :
    letI : Algebra D_u.1 K := ((algebraMap (K0Field C) K).comp D_u.1.val.toRingHom).toAlgebra
    ∀ z : integralClosure D_u.1 K,
      ∃ (a : normAtPt (K := K) Y P) (s : P.1),
        s ∉ q_u ∧ algebraMap (K0Field C) K s.1 * z.1 = a.1 := by
  classical
  let : Algebra P.1 K := ((algebraMap (K0Field C) K).comp P.1.val.toRingHom).toAlgebra
  let : Algebra D_u.1 K := ((algebraMap (K0Field C) K).comp D_u.1.val.toRingHom).toAlgebra
  have hDu_mem : ∀ z : D_u.1, ∃ a s : P.1, s ∉ q_u ∧ z.1 = a.1 / s.1 := fun z => by
    have hz : z.1 ∈ locSubalgebra P.1 q_u := hDu_eq ▸ z.2
    exact hz
  choose du_num du_den hdu_den_not hdu_eq using hDu_mem
  intro z
  obtain ⟨f, hf_mon, hf_eval⟩ := z.2
  let m_deg := f.natDegree
  let num : Fin m_deg → P.1 := fun k => du_num (f.coeff k.1)
  let den : Fin m_deg → P.1 := fun k => du_den (f.coeff k.1)
  have hden_not : ∀ k : Fin m_deg, den k ∉ q_u := fun k => hdu_den_not (f.coeff k.1)
  have hcoeff_eq : ∀ k : Fin m_deg, (f.coeff k.1).1 = (num k).1 / (den k).1 := fun k => hdu_eq (f.coeff k.1)
  let s : P.1 := ∏ k : Fin m_deg, den k
  have hs_not : s ∉ q_u := by
    dsimp only [s]
    have hprod : ∀ (t : Finset (Fin m_deg)), (∏ k ∈ t, den k) ∉ q_u := fun t => by
      induction t using Finset.induction_on with
      | empty => rw [Finset.prod_empty]; exact hqu_pr.one_notMem
      | insert k t hkt ih => rw [Finset.prod_insert hkt]; exact hqu_pr.mul_notMem (hden_not k) ih
    exact hprod Finset.univ
  have hs_mul_coeff : ∀ k : Fin m_deg, ∃ c : P.1, c.1 = s.1 * (f.coeff k.1).1 := fun k => by
    let s_rest : P.1 := ∏ j ∈ Finset.univ.erase k, den j
    refine ⟨num k * s_rest, ?_⟩
    have hden0 : (den k).1 ≠ 0 := fun h0 => hden_not k (by have : den k = 0 := Subtype.ext h0; rw [this]; exact q_u.zero_mem)
    have hs_eq : s.1 = (den k).1 * s_rest.1 :=
      congr_arg Subtype.val (Finset.mul_prod_erase Finset.univ den (Finset.mem_univ k)).symm
    change (num k).1 * s_rest.1 = s.1 * (f.coeff k.1).1
    rw [hs_eq, hcoeff_eq k]; field_simp [hden0]
  choose c_coeff hc_coeff using hs_mul_coeff
  have hmem_B : algebraMap (K0Field C) K s.1 * z.1 ∈ normAtPt (K := K) Y P := by
    let g_poly : Polynomial P.1 :=
      Polynomial.X ^ m_deg + ∑ k : Fin m_deg, Polynomial.C (c_coeff k * s ^ (m_deg - 1 - k.1)) * Polynomial.X ^ k.1
    refine ⟨g_poly, ?_, ?_⟩
    · refine Polynomial.monic_X_pow_add ?_
      calc (∑ k : Fin m_deg, Polynomial.C (c_coeff k * s ^ (m_deg - 1 - k.1)) * Polynomial.X ^ k.1).degree
          ≤ Finset.univ.sup (fun k : Fin m_deg =>
              (Polynomial.C (c_coeff k * s ^ (m_deg - 1 - k.1)) * Polynomial.X ^ k.1).degree) :=
            Polynomial.degree_sum_le _ _
        _ < (m_deg : WithBot ℕ) :=
            (Finset.sup_lt_iff (WithBot.bot_lt_coe m_deg)).mpr fun k _ => by
              calc (Polynomial.C (c_coeff k * s ^ (m_deg - 1 - k.1)) * Polynomial.X ^ k.1).degree
                  ≤ (Polynomial.C (c_coeff k * s ^ (m_deg - 1 - k.1))).degree + (Polynomial.X ^ k.1).degree :=
                    Polynomial.degree_mul_le _ _
                _ ≤ 0 + (k.1 : WithBot ℕ) := add_le_add Polynomial.degree_C_le (by simp)
                _ < (m_deg : WithBot ℕ) := by rw [zero_add]; exact WithBot.coe_lt_coe.mpr k.2
    · rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow]
      change (algebraMap (K0Field C) K s.1 * z.1) ^ m_deg +
          Polynomial.eval₂RingHom (algebraMap P.1 K) (algebraMap (K0Field C) K s.1 * z.1)
            (∑ k : Fin m_deg, Polynomial.C (c_coeff k * s ^ (m_deg - 1 - k.1)) * Polynomial.X ^ k.1) = 0
      rw [map_sum]
      have hf0 : ∑ k ∈ Finset.range m_deg, algebraMap (K0Field C) K (f.coeff k).1 * z.1 ^ k + z.1 ^ m_deg = 0 := by
        have h1 := hf_eval
        rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hf_mon.coeff_natDegree, map_one, one_mul] at h1
        exact h1
      have hsum_eq : (∑ k : Fin m_deg, Polynomial.eval₂ (algebraMap P.1 K) (algebraMap (K0Field C) K s.1 * z.1)
            (Polynomial.C (c_coeff k * s ^ (m_deg - 1 - k.1)) * Polynomial.X ^ k.1)) =
          (algebraMap (K0Field C) K s.1) ^ m_deg * ∑ k ∈ Finset.range m_deg,
            algebraMap (K0Field C) K (f.coeff k).1 * z.1 ^ k := by
        rw [Finset.mul_sum, ← Finset.sum_coe_sort (Finset.range m_deg)]
        refine Finset.sum_bij (fun (k : Fin m_deg) _ => (⟨k.1, Finset.mem_range.mpr k.2⟩ : Finset.range m_deg))
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (congr_arg Subtype.val h))
          (fun j _ => ⟨⟨j.1, Finset.mem_range.mp j.2⟩, Finset.mem_univ _, rfl⟩) fun k _ => ?_
        rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, map_mul, map_pow, mul_pow]
        have hcK : algebraMap P.1 K (c_coeff k) =
            algebraMap (K0Field C) K s.1 * algebraMap (K0Field C) K (f.coeff k.1).1 := by
          change algebraMap (K0Field C) K (c_coeff k).1 = _
          rw [hc_coeff k, (algebraMap (K0Field C) K).map_mul]
        rw [hcK]
        have hexp : 1 + (m_deg - 1 - k.1) + k.1 = m_deg := by omega
        calc algebraMap (K0Field C) K s.1 * algebraMap (K0Field C) K (f.coeff k.1).1 *
              algebraMap (K0Field C) K s.1 ^ (m_deg - 1 - k.1) *
              (algebraMap (K0Field C) K s.1 ^ k.1 * z.1 ^ k.1)
            = algebraMap (K0Field C) K s.1 ^ (1 + (m_deg - 1 - k.1) + k.1) *
              (algebraMap (K0Field C) K (f.coeff k.1).1 * z.1 ^ k.1) := by
                rw [pow_add, pow_add, pow_one]; ring
          _ = algebraMap (K0Field C) K s.1 ^ m_deg * (algebraMap (K0Field C) K (f.coeff k.1).1 * z.1 ^ k.1) := by
                rw [hexp]
      change (algebraMap (K0Field C) K s.1 * z.1) ^ m_deg +
          ∑ k : Fin m_deg, Polynomial.eval₂ (algebraMap P.1 K) (algebraMap (K0Field C) K s.1 * z.1)
            (Polynomial.C (c_coeff k * s ^ (m_deg - 1 - k.1)) * Polynomial.X ^ k.1) = 0
      rw [hsum_eq, mul_pow]
      linear_combination (algebraMap (K0Field C) K s.1) ^ m_deg * hf0
  exact ⟨⟨algebraMap (K0Field C) K s.1 * z.1, hmem_B⟩, s, hs_not, rfl⟩
omit [IsAlgClosed C] [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
private lemma exists_branch_ringHoms_of_prime_param
    (Y : SmoothProjSurface C (K0Field C)) (P : Y.toProjModel.ClosedPt)
    {u : P.1} (hu_pr : Prime u)
    (q_u : Ideal P.1) (hq_u : q_u = Ideal.span ({u} : Set P.1)) [hqu_pr : q_u.IsPrime]
    (eR : AdicCompletion (maximalIdeal P.1) P.1 ≃+* PowerSeries (PowerSeries C))
    (q_x : Ideal (PowerSeries (PowerSeries C)))
    (hq_x : q_x = Ideal.span ({eR (AdicCompletion.of (maximalIdeal P.1) P.1 u)} : Set (PowerSeries (PowerSeries C))))
    [hqx_pr : q_x.IsPrime]
    (B_hat : Type*) [CommRing B_hat] [Algebra (PowerSeries (PowerSeries C)) B_hat]
    (ιB : normAtPt (K := K) Y P →+* B_hat)
    (hι_compat : ∀ r : P.1, ιB ⟨algebraMap (K0Field C) K r.1, by
      let : Algebra P.1 K := ((algebraMap (K0Field C) K).comp P.1.val.toRingHom).toAlgebra
      exact isIntegral_algebraMap (x := r)⟩ =
        algebraMap (PowerSeries (PowerSeries C)) B_hat (eR (AdicCompletion.of (maximalIdeal P.1) P.1 r)))
    (D_u : Y.toProjModel.PrimeDiv) (hPD_u : P.onDiv D_u)
    (hDu_eq : D_u.1 = locSubalgebra P.1 q_u)
    (φ_Ax_S : Localization.AtPrime q_x →+* Localization (Algebra.algebraMapSubmonoid B_hat q_x.primeCompl))
    (hφ_Ax_S_A : ∀ a : PowerSeries (PowerSeries C),
      φ_Ax_S (algebraMap (PowerSeries (PowerSeries C)) (Localization.AtPrime q_x) a) =
        algebraMap B_hat (Localization (Algebra.algebraMapSubmonoid B_hat q_x.primeCompl))
          (algebraMap (PowerSeries (PowerSeries C)) B_hat a)) :
    letI : Algebra D_u.1 K := ((algebraMap (K0Field C) K).comp D_u.1.val.toRingHom).toAlgebra
    ∃ (ι_Du_Ax : D_u.1 →+* Localization.AtPrime q_x)
      (ι_Bu_S : integralClosure D_u.1 K →+* Localization (Algebra.algebraMapSubmonoid B_hat q_x.primeCompl)),
      (∀ r : P.1, ι_Du_Ax ⟨r.1, hPD_u r.2⟩ =
        algebraMap (PowerSeries (PowerSeries C)) (Localization.AtPrime q_x)
          (eR (AdicCompletion.of (maximalIdeal P.1) P.1 r))) ∧
      (∀ (a : normAtPt (K := K) Y P) (ha : IsIntegral D_u.1 a.1),
        ι_Bu_S ⟨a.1, ha⟩ =
          algebraMap B_hat (Localization (Algebra.algebraMapSubmonoid B_hat q_x.primeCompl)) (ιB a)) ∧
      (∀ z : D_u.1,
        ι_Bu_S (algebraMap D_u.1 (integralClosure D_u.1 K) z) = φ_Ax_S (ι_Du_Ax z)) := by
  classical
  let A := PowerSeries (PowerSeries C)
  let A_x := Localization.AtPrime q_x
  let S := Localization (Algebra.algebraMapSubmonoid B_hat q_x.primeCompl)
  have : IsSmoothLocal2D P.1 := Y.smooth_at P
  let : Algebra P.1 K := ((algebraMap (K0Field C) K).comp P.1.val.toRingHom).toAlgebra
  let : Algebra D_u.1 K := ((algebraMap (K0Field C) K).comp D_u.1.val.toRingHom).toAlgebra
  let B_u := integralClosure D_u.1 K
  have hmap_not_qx : ∀ s : P.1, s ∉ q_u → eR (AdicCompletion.of (maximalIdeal P.1) P.1 s) ∉ q_x := fun s hs => by
    rw [hq_x]; rw [hq_u] at hs
    exact notMem_span_eR_of_notMem_span hu_pr eR hs
  let φ_P_A : P.1 →+* A := eR.toRingHom.comp (algebraMap P.1 (AdicCompletion (maximalIdeal P.1) P.1))
  have hDu_mem : ∀ z : D_u.1, ∃ a s : P.1, s ∉ q_u ∧ z.1 = a.1 / s.1 := fun z => by
    have hz : z.1 ∈ locSubalgebra P.1 q_u := hDu_eq ▸ z.2
    exact hz
  choose du_num du_den hdu_den_not hdu_eq using hDu_mem
  have hDu_map_well : ∀ (z : D_u.1) (a s : P.1) (hs : s ∉ q_u), z.1 = a.1 / s.1 →
      IsLocalization.mk' (M := q_x.primeCompl) A_x (φ_P_A a) ⟨φ_P_A s, hmap_not_qx s hs⟩ =
      IsLocalization.mk' (M := q_x.primeCompl) A_x (φ_P_A (du_num z))
        ⟨φ_P_A (du_den z), hmap_not_qx (du_den z) (hdu_den_not z)⟩ := by
    intro z a s hs hze
    rw [IsLocalization.mk'_eq_iff_eq]
    have hs0 : s.1 ≠ 0 := fun h0 => hs (by have : s = 0 := Subtype.ext h0; rw [this]; exact q_u.zero_mem)
    have hd0 : (du_den z).1 ≠ 0 := fun h0 => hdu_den_not z (by have : du_den z = 0 := Subtype.ext h0; rw [this]; exact q_u.zero_mem)
    have hmul : a * du_den z = du_num z * s := Subtype.ext (by
      change a.1 * (du_den z).1 = (du_num z).1 * s.1
      have h1 : a.1 / s.1 = (du_num z).1 / (du_den z).1 := hze.symm.trans (hdu_eq z)
      field_simp [hs0, hd0] at h1; linear_combination h1)
    have h2 : φ_P_A (du_den z) * φ_P_A a = φ_P_A s * φ_P_A (du_num z) := by
      have h2' := congr_arg φ_P_A hmul
      rw [φ_P_A.map_mul, φ_P_A.map_mul] at h2'
      linear_combination h2'
    exact congr_arg (algebraMap A A_x) h2
  have h1_qx : (⟨φ_P_A 1, hmap_not_qx 1 hqu_pr.one_notMem⟩ : q_x.primeCompl) = 1 := Subtype.ext φ_P_A.map_one
  let ι_Du_Ax : D_u.1 →+* A_x :=
    { toFun := fun z => IsLocalization.mk' (M := q_x.primeCompl) A_x (φ_P_A (du_num z))
        ⟨φ_P_A (du_den z), hmap_not_qx (du_den z) (hdu_den_not z)⟩
      map_one' := by
        rw [← hDu_map_well 1 1 1 hqu_pr.one_notMem (by simp), h1_qx, φ_P_A.map_one, IsLocalization.mk'_one,
          (algebraMap A A_x).map_one]
      map_zero' := by
        rw [← hDu_map_well 0 0 1 hqu_pr.one_notMem (by simp), φ_P_A.map_zero, IsLocalization.mk'_zero]
      map_mul' := fun z₁ z₂ => by
        rw [← hDu_map_well (z₁ * z₂) (du_num z₁ * du_num z₂) (du_den z₁ * du_den z₂)
          (hqu_pr.mul_notMem (hdu_den_not z₁) (hdu_den_not z₂))
          (by change z₁.1 * z₂.1 = (du_num z₁).1 * (du_num z₂).1 / ((du_den z₁).1 * (du_den z₂).1)
              rw [hdu_eq z₁, hdu_eq z₂, div_mul_div_comm])]
        rw [← IsLocalization.mk'_mul]; congr 1
        · exact φ_P_A.map_mul _ _
        · apply Subtype.ext; exact φ_P_A.map_mul _ _
      map_add' := fun z₁ z₂ => by
        have hd1 : (du_den z₁).1 ≠ 0 := fun h0 => hdu_den_not z₁ (by have : du_den z₁ = 0 := Subtype.ext h0; rw [this]; exact q_u.zero_mem)
        have hd2 : (du_den z₂).1 ≠ 0 := fun h0 => hdu_den_not z₂ (by have : du_den z₂ = 0 := Subtype.ext h0; rw [this]; exact q_u.zero_mem)
        rw [← hDu_map_well (z₁ + z₂) (du_num z₁ * du_den z₂ + du_num z₂ * du_den z₁) (du_den z₁ * du_den z₂)
          (hqu_pr.mul_notMem (hdu_den_not z₁) (hdu_den_not z₂))
          (by change z₁.1 + z₂.1 = ((du_num z₁).1 * (du_den z₂).1 + (du_num z₂).1 * (du_den z₁).1) / ((du_den z₁).1 * (du_den z₂).1)
              rw [hdu_eq z₁, hdu_eq z₂]; field_simp [hd1, hd2])]
        rw [← IsLocalization.mk'_add]; congr 1
        · rw [φ_P_A.map_add, φ_P_A.map_mul, φ_P_A.map_mul]
        · apply Subtype.ext; exact φ_P_A.map_mul _ _ }
  have hι_Du_Ax_P : ∀ r : P.1, ι_Du_Ax ⟨r.1, hPD_u r.2⟩ = algebraMap A A_x (eR (AdicCompletion.of (maximalIdeal P.1) P.1 r)) := fun r => by
    change IsLocalization.mk' (M := q_x.primeCompl) A_x _ _ = _
    rw [← hDu_map_well ⟨r.1, hPD_u r.2⟩ r 1 hqu_pr.one_notMem (by simp), h1_qx, IsLocalization.mk'_one]; rfl
  have hBu_clear := exists_clear_den_normAtPt_dvr (K := K) Y P q_u hqu_pr D_u hDu_eq
  choose bu_num bu_den hbu_den_not hbu_eq using hBu_clear
  have hBu_map_well : ∀ (z : B_u) (a : normAtPt (K := K) Y P) (s : P.1) (hs : s ∉ q_u),
      algebraMap (K0Field C) K s.1 * z.1 = a.1 →
      IsLocalization.mk' (M := Algebra.algebraMapSubmonoid B_hat q_x.primeCompl) S (ιB a)
        ⟨algebraMap A B_hat (φ_P_A s), φ_P_A s, hmap_not_qx s hs, rfl⟩ =
      IsLocalization.mk' (M := Algebra.algebraMapSubmonoid B_hat q_x.primeCompl) S (ιB (bu_num z))
        ⟨algebraMap A B_hat (φ_P_A (bu_den z)), φ_P_A (bu_den z),
          hmap_not_qx (bu_den z) (hbu_den_not z), rfl⟩ := by
    intro z a s hs ha
    rw [IsLocalization.mk'_eq_iff_eq]
    have hmul_B : a * ⟨algebraMap (K0Field C) K (bu_den z).1, isIntegral_algebraMap (x := bu_den z)⟩ =
        bu_num z * ⟨algebraMap (K0Field C) K s.1, isIntegral_algebraMap (x := s)⟩ := by
      apply Subtype.ext
      change a.1 * algebraMap (K0Field C) K (bu_den z).1 = (bu_num z).1 * algebraMap (K0Field C) K s.1
      rw [← ha, ← hbu_eq z]; ring
    have h2 : algebraMap A B_hat (φ_P_A (bu_den z)) * ιB a = algebraMap A B_hat (φ_P_A s) * ιB (bu_num z) := by
      have h2' := congr_arg ιB hmul_B
      rw [ιB.map_mul, ιB.map_mul, hι_compat (bu_den z), hι_compat s] at h2'
      change ιB a * algebraMap A B_hat (φ_P_A (bu_den z)) = ιB (bu_num z) * algebraMap A B_hat (φ_P_A s) at h2'
      linear_combination h2'
    exact congr_arg (algebraMap B_hat S) h2
  have h1_S : (⟨algebraMap A B_hat (φ_P_A 1), φ_P_A 1, hmap_not_qx 1 hqu_pr.one_notMem, rfl⟩ :
      Algebra.algebraMapSubmonoid B_hat q_x.primeCompl) = 1 :=
    Subtype.ext (by change algebraMap A B_hat (φ_P_A 1) = 1; rw [φ_P_A.map_one, (algebraMap A B_hat).map_one])
  let ι_Bu_S : B_u →+* S :=
    { toFun := fun z => IsLocalization.mk' (M := Algebra.algebraMapSubmonoid B_hat q_x.primeCompl) S (ιB (bu_num z))
        ⟨algebraMap A B_hat (φ_P_A (bu_den z)), φ_P_A (bu_den z),
          hmap_not_qx (bu_den z) (hbu_den_not z), rfl⟩
      map_one' := by
        rw [← hBu_map_well 1 1 1 hqu_pr.one_notMem (by simp), h1_S, ιB.map_one, IsLocalization.mk'_one,
          (algebraMap B_hat S).map_one]
      map_zero' := by
        rw [← hBu_map_well 0 0 1 hqu_pr.one_notMem (by simp), ιB.map_zero, IsLocalization.mk'_zero]
      map_mul' := fun z₁ z₂ => by
        rw [← hBu_map_well (z₁ * z₂) (bu_num z₁ * bu_num z₂) (bu_den z₁ * bu_den z₂)
          (hqu_pr.mul_notMem (hbu_den_not z₁) (hbu_den_not z₂))
          (by change algebraMap (K0Field C) K ((bu_den z₁).1 * (bu_den z₂).1) * (z₁.1 * z₂.1) =
                (bu_num z₁).1 * (bu_num z₂).1
              rw [(algebraMap (K0Field C) K).map_mul, ← hbu_eq z₁, ← hbu_eq z₂]; ring)]
        rw [← IsLocalization.mk'_mul]; congr 1
        · exact ιB.map_mul _ _
        · apply Subtype.ext
          change algebraMap A B_hat (φ_P_A (bu_den z₁ * bu_den z₂)) =
            algebraMap A B_hat (φ_P_A (bu_den z₁)) * algebraMap A B_hat (φ_P_A (bu_den z₂))
          rw [φ_P_A.map_mul, (algebraMap A B_hat).map_mul]
      map_add' := fun z₁ z₂ => by
        let a₁ : normAtPt (K := K) Y P :=
          bu_num z₁ * ⟨algebraMap (K0Field C) K (bu_den z₂).1, isIntegral_algebraMap (x := bu_den z₂)⟩ +
          bu_num z₂ * ⟨algebraMap (K0Field C) K (bu_den z₁).1, isIntegral_algebraMap (x := bu_den z₁)⟩
        rw [← hBu_map_well (z₁ + z₂) a₁ (bu_den z₁ * bu_den z₂)
          (hqu_pr.mul_notMem (hbu_den_not z₁) (hbu_den_not z₂))
          (by change algebraMap (K0Field C) K ((bu_den z₁).1 * (bu_den z₂).1) * (z₁.1 + z₂.1) = a₁.1
              dsimp only [a₁]
              change _ = (bu_num z₁).1 * algebraMap (K0Field C) K (bu_den z₂).1 +
                (bu_num z₂).1 * algebraMap (K0Field C) K (bu_den z₁).1
              rw [(algebraMap (K0Field C) K).map_mul, ← hbu_eq z₁, ← hbu_eq z₂]; ring)]
        rw [← IsLocalization.mk'_add]; congr 1
        · dsimp only [a₁]
          rw [ιB.map_add, ιB.map_mul, ιB.map_mul, hι_compat (bu_den z₂), hι_compat (bu_den z₁)]
          rfl
        · apply Subtype.ext
          change algebraMap A B_hat (φ_P_A (bu_den z₁ * bu_den z₂)) =
            algebraMap A B_hat (φ_P_A (bu_den z₁)) * algebraMap A B_hat (φ_P_A (bu_den z₂))
          rw [φ_P_A.map_mul, (algebraMap A B_hat).map_mul] }
  refine ⟨ι_Du_Ax, ι_Bu_S, hι_Du_Ax_P, fun a ha => by
    change IsLocalization.mk' (M := Algebra.algebraMapSubmonoid B_hat q_x.primeCompl) S _ _ = _
    rw [← hBu_map_well ⟨a.1, ha⟩ a 1 hqu_pr.one_notMem (by simp), h1_S, IsLocalization.mk'_one], fun z => by
    have h1 : algebraMap (K0Field C) K (du_den z).1 * (algebraMap D_u.1 B_u z).1 =
        (⟨algebraMap (K0Field C) K (du_num z).1, isIntegral_algebraMap (x := du_num z)⟩ : normAtPt (K := K) Y P).1 := by
      have hd0 : (du_den z).1 ≠ 0 := fun h0 => hdu_den_not z (by have : du_den z = 0 := Subtype.ext h0; rw [this]; exact q_u.zero_mem)
      change algebraMap (K0Field C) K (du_den z).1 * algebraMap (K0Field C) K z.1 = algebraMap (K0Field C) K (du_num z).1
      rw [← (algebraMap (K0Field C) K).map_mul, hdu_eq z, mul_div_cancel₀ _ hd0]
    have hstep : ι_Bu_S (algebraMap D_u.1 B_u z) =
        IsLocalization.mk' (M := Algebra.algebraMapSubmonoid B_hat q_x.primeCompl) S
          (ιB ⟨algebraMap (K0Field C) K (du_num z).1, isIntegral_algebraMap (x := du_num z)⟩)
          ⟨algebraMap A B_hat (φ_P_A (du_den z)), φ_P_A (du_den z),
            hmap_not_qx (du_den z) (hdu_den_not z), rfl⟩ :=
      (hBu_map_well (algebraMap D_u.1 B_u z)
        ⟨algebraMap (K0Field C) K (du_num z).1, isIntegral_algebraMap (x := du_num z)⟩
        (du_den z) (hdu_den_not z) h1).symm
    have hnum_eq : ιB ⟨algebraMap (K0Field C) K (du_num z).1, isIntegral_algebraMap (x := du_num z)⟩ =
        algebraMap A B_hat (φ_P_A (du_num z)) := hι_compat (du_num z)
    have hmul : algebraMap B_hat S (algebraMap A B_hat (φ_P_A (du_num z))) =
        φ_Ax_S (ι_Du_Ax z) * algebraMap B_hat S (algebraMap A B_hat (φ_P_A (du_den z))) := by
      have hι_def : ι_Du_Ax z = IsLocalization.mk' (M := q_x.primeCompl) A_x (φ_P_A (du_num z))
          ⟨φ_P_A (du_den z), hmap_not_qx _ (hdu_den_not z)⟩ := rfl
      rw [← hφ_Ax_S_A (φ_P_A (du_den z)), ← hφ_Ax_S_A (φ_P_A (du_num z)), hι_def, ← φ_Ax_S.map_mul,
        IsLocalization.mk'_spec]
    have hrhs : IsLocalization.mk' (M := Algebra.algebraMapSubmonoid B_hat q_x.primeCompl) S
          (algebraMap A B_hat (φ_P_A (du_num z)))
          ⟨algebraMap A B_hat (φ_P_A (du_den z)), φ_P_A (du_den z),
            hmap_not_qx (du_den z) (hdu_den_not z), rfl⟩ = φ_Ax_S (ι_Du_Ax z) :=
      (IsLocalization.mk'_eq_iff_eq_mul (M := Algebra.algebraMapSubmonoid B_hat q_x.primeCompl) (S := S)).mpr hmul
    exact hstep.trans (by rw [hnum_eq]; exact hrhs)⟩
private lemma all_max_dvr_of_tame_branch
    (Y : SmoothProjSurface C (K0Field C)) (P : Y.toProjModel.ClosedPt)
    (htame : ringChar C = 0 ∨ Module.finrank (K0Field C) K < ringChar C)
    {u : P.1} (hu_pr : Prime u)
    (eR : AdicCompletion (maximalIdeal P.1) P.1 ≃+* PowerSeries (PowerSeries C))
    (q_x : Ideal (PowerSeries (PowerSeries C)))
    (hq_x : q_x = Ideal.span ({eR (AdicCompletion.of (maximalIdeal P.1) P.1 u)} : Set (PowerSeries (PowerSeries C))))
    [hqx_pr : q_x.IsPrime]
    [IsDiscreteValuationRing (Localization.AtPrime q_x)]
    (hAx_max : maximalIdeal (Localization.AtPrime q_x) =
      Ideal.span ({(algebraMap (PowerSeries (PowerSeries C)) (Localization.AtPrime q_x)
        (eR (AdicCompletion.of (maximalIdeal P.1) P.1 u)))} : Set (Localization.AtPrime q_x)))
    (B_hat : Type*) [CommRing B_hat] [Algebra (PowerSeries (PowerSeries C)) B_hat]
    (ιB : normAtPt (K := K) Y P →+* B_hat)
    (hι_compat : ∀ r : P.1, ιB ⟨algebraMap (K0Field C) K r.1, by
      let : Algebra P.1 K := ((algebraMap (K0Field C) K).comp P.1.val.toRingHom).toAlgebra
      exact isIntegral_algebraMap (x := r)⟩ =
        algebraMap (PowerSeries (PowerSeries C)) B_hat (eR (AdicCompletion.of (maximalIdeal P.1) P.1 r)))
    (b : letI : Algebra P.1 K := ((algebraMap (K0Field C) K).comp P.1.val.toRingHom).toAlgebra
      letI : Algebra P.1 (normAtPt (K := K) Y P) :=
        (RingHom.codRestrict (algebraMap P.1 K) (normAtPt (K := K) Y P)
          (fun a => isIntegral_algebraMap (x := a))).toAlgebra
      Module.Basis (Fin (Module.finrank (K0Field C) K)) P.1 (normAtPt (K := K) Y P))
    (b_A : Module.Basis (Fin (Module.finrank (K0Field C) K)) (PowerSeries (PowerSeries C)) B_hat)
    (hb_compat : ∀ i, b_A i = ιB (b i))
    [Algebra (Localization.AtPrime q_x) (Localization (Algebra.algebraMapSubmonoid B_hat q_x.primeCompl))]
    [IsScalarTower (PowerSeries (PowerSeries C)) (Localization.AtPrime q_x)
      (Localization (Algebra.algebraMapSubmonoid B_hat q_x.primeCompl))]
    (hφ_Ax_S_A : ∀ a : PowerSeries (PowerSeries C),
      algebraMap (Localization.AtPrime q_x) (Localization (Algebra.algebraMapSubmonoid B_hat q_x.primeCompl))
        (algebraMap (PowerSeries (PowerSeries C)) (Localization.AtPrime q_x) a) =
        algebraMap B_hat (Localization (Algebra.algebraMapSubmonoid B_hat q_x.primeCompl))
          (algebraMap (PowerSeries (PowerSeries C)) B_hat a))
    (b_S : Module.Basis (Fin (Module.finrank (K0Field C) K)) (Localization.AtPrime q_x)
      (Localization (Algebra.algebraMapSubmonoid B_hat q_x.primeCompl)))
    (hb_S_apply : ∀ i, b_S i =
      algebraMap B_hat (Localization (Algebra.algebraMapSubmonoid B_hat q_x.primeCompl)) (b_A i))
    (hS_x_nzd : ∀ y : Localization (Algebra.algebraMapSubmonoid B_hat q_x.primeCompl),
      algebraMap (PowerSeries (PowerSeries C)) (Localization (Algebra.algebraMapSubmonoid B_hat q_x.primeCompl))
        (eR (AdicCompletion.of (maximalIdeal P.1) P.1 u)) * y = 0 → y = 0) :
    ∀ (M : Ideal (Localization (Algebra.algebraMapSubmonoid B_hat q_x.primeCompl))) [M.IsMaximal],
      IsDomain (Localization.AtPrime M) ∧
      ∀ [IsDomain (Localization.AtPrime M)], IsDiscreteValuationRing (Localization.AtPrime M) := by
  classical
  let A := PowerSeries (PowerSeries C)
  let A_x := Localization.AtPrime q_x
  let S := Localization (Algebra.algebraMapSubmonoid B_hat q_x.primeCompl)
  have : Module.Finite A_x S := Module.Finite.of_basis b_S
  have : IsNoetherianRing S := isNoetherian_of_tower A_x (inferInstance : IsNoetherian A_x S)
  have : IsSmoothLocal2D P.1 := Y.smooth_at P
  let q_u : Ideal P.1 := Ideal.span ({u} : Set P.1)
  have hqu_pr : q_u.IsPrime := (Ideal.span_singleton_prime hu_pr.ne_zero).mpr hu_pr
  have hqu_ht : q_u.height = 1 := (IsSmoothLocal2D.height_eq_one_iff q_u).mpr
    ⟨mt Ideal.span_singleton_eq_bot.mp hu_pr.ne_zero, fun hmax => by
      have hsf := IsRegularLocalRing.spanFinrank_maximalIdeal (R := P.1)
      rw [IsSmoothLocal2D.ringKrullDim_eq_two (R := P.1)] at hsf
      have hsf_nat : (maximalIdeal P.1).spanFinrank = 2 := by exact_mod_cast hsf
      have hle1 : q_u.spanFinrank ≤ 1 := by
        calc q_u.spanFinrank ≤ ({u} : Set P.1).ncard :=
              Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_singleton u)
          _ = 1 := Set.ncard_singleton u
      rw [hmax] at hle1; omega⟩
  obtain ⟨hqu_bot, hqu_max⟩ := (IsSmoothLocal2D.height_eq_one_iff q_u).mp hqu_ht
  obtain ⟨D_u, hPD_u, hDu_eq⟩ := primeDiv_of_height_one_prime_at_closedPt Y P q_u hqu_bot hqu_max
  let : Algebra P.1 K := ((algebraMap (K0Field C) K).comp P.1.val.toRingHom).toAlgebra
  let : Algebra P.1 (normAtPt (K := K) Y P) :=
    (RingHom.codRestrict (algebraMap P.1 K) (normAtPt (K := K) Y P)
      (fun a => isIntegral_algebraMap (x := a))).toAlgebra
  let : Algebra D_u.1 K := ((algebraMap (K0Field C) K).comp D_u.1.val.toRingHom).toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := D_u.1) (S := K0Field C) (A := K) fun _ => rfl
  have : IsFractionRing D_u.1 (K0Field C) := ProjModel.PrimeDiv.instIsFractionRing D_u
  have : IsDiscreteValuationRing D_u.1 := inferInstance
  have : IsDedekindDomain D_u.1 := inferInstance
  let B_u := integralClosure D_u.1 K
  have : IsDedekindDomain B_u := IsIntegralClosure.isDedekindDomain D_u.1 (K0Field C) K B_u
  have : Module.Finite D_u.1 B_u := IsIntegralClosure.finite D_u.1 (K0Field C) K B_u
  obtain ⟨ι_Du_Ax, ι_Bu_S, hι_Du_Ax_P, hι_Bu_S_B, hι_Bu_S_Du⟩ :=
    exists_branch_ringHoms_of_prime_param Y P hu_pr q_u rfl eR q_x hq_x B_hat ιB hι_compat D_u hPD_u hDu_eq
      (algebraMap A_x S) hφ_Ax_S_A
  have hBu_clear := exists_clear_den_normAtPt_dvr (K := K) Y P q_u hqu_pr D_u hDu_eq
  choose bu_num bu_den hbu_den_not hbu_eq using hBu_clear
  let u_Du : D_u.1 := ⟨u.1, hPD_u u.2⟩
  let b_Bu : Fin (Module.finrank (K0Field C) K) → B_u := fun i =>
    ⟨(b i).1, by
      obtain ⟨f_i, hf_mon, hf_eval⟩ := (b i).2
      exact ⟨f_i.map (Subalgebra.inclusion hPD_u).toRingHom, hf_mon.map _, by rw [Polynomial.eval₂_map]; exact hf_eval⟩⟩
  have hb_Bu_compat : ∀ i : Fin (Module.finrank (K0Field C) K), ι_Bu_S (b_Bu i) = b_S i := fun i => by
    rw [hι_Bu_S_B (b i) (b_Bu i).2, ← hb_compat i, hb_S_apply]
  have hspan_Bu : ∀ z : B_u, ∃ c : Fin (Module.finrank (K0Field C) K) → D_u.1, z = ∑ i, c i • b_Bu i := fun z => by
    have hrepr := (b.sum_repr (bu_num z)).symm
    have hs_inv_Du : (bu_den z).1⁻¹ ∈ D_u.1 := hDu_eq.symm ▸ ⟨1, bu_den z, hbu_den_not z, by simp [one_div]⟩
    have hs0 : (bu_den z).1 ≠ 0 := fun h0 => hbu_den_not z (by have : bu_den z = 0 := Subtype.ext h0; rw [this]; exact q_u.zero_mem)
    refine ⟨fun i => ⟨(b.repr (bu_num z) i).1 * (bu_den z).1⁻¹, D_u.1.mul_mem (hPD_u (b.repr (bu_num z) i).2) hs_inv_Du⟩, ?_⟩
    apply Subtype.ext
    have hsK0 : algebraMap (K0Field C) K (bu_den z).1 ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap (K0Field C) K).injective).mpr hs0
    apply mul_left_cancel₀ hsK0
    rw [hbu_eq z]
    have h1 := congr_arg Subtype.val hrepr
    change (bu_num z).1 = (∑ i, b.repr (bu_num z) i • b i : normAtPt (K := K) Y P).1 at h1
    rw [subalgebra_val_sum] at h1
    rw [h1]
    change _ = algebraMap (K0Field C) K (bu_den z).1 * (∑ i, _ : B_u).1
    rw [subalgebra_val_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change algebraMap (K0Field C) K (b.repr (bu_num z) i).1 * (b i).1 =
      algebraMap (K0Field C) K (bu_den z).1 *
        (algebraMap (K0Field C) K ((b.repr (bu_num z) i).1 * (bu_den z).1⁻¹) * (b i).1)
    rw [(algebraMap (K0Field C) K).map_mul, map_inv₀]; field_simp [hsK0]
  have hu_max : maximalIdeal D_u.1 = Ideal.span ({u_Du} : Set D_u.1) := by
    apply le_antisymm
    · intro z hz
      have hEq : ∀ (R₁ R₂ : Subalgebra C (K0Field C)) [IsLocalRing R₁] [IsLocalRing R₂]
          (hR : R₁ = R₂) (w : K0Field C) (hw₁ : w ∈ R₁),
          (⟨w, hw₁⟩ : R₁) ∈ maximalIdeal R₁ → (⟨w, hR ▸ hw₁⟩ : R₂) ∈ maximalIdeal R₂ := by
        intro R₁ R₂ _ _ hR w hw₁ h; subst hR; exact h
      have hz_loc := hEq D_u.1 (locSubalgebra P.1 q_u) hDu_eq z.1 z.2 hz
      obtain ⟨a, s, ha_qu, hs, hze⟩ := (mem_maximalIdeal_locSubalgebra_iff P.1 q_u ⟨z.1, hDu_eq ▸ z.2⟩).mp hz_loc
      rw [Ideal.mem_span_singleton] at ha_qu ⊢
      obtain ⟨c, hc⟩ := ha_qu
      have hs_inv : s.1⁻¹ ∈ D_u.1 := hDu_eq.symm ▸ ⟨1, s, hs, by simp [one_div]⟩
      refine ⟨⟨c.1 * s.1⁻¹, D_u.1.mul_mem (hPD_u c.2) hs_inv⟩, Subtype.ext ?_⟩
      change z.1 = u.1 * (c.1 * s.1⁻¹)
      rw [hze, hc, Subalgebra.coe_mul, div_eq_mul_inv, mul_assoc]
    · rw [Ideal.span_singleton_le_iff_mem]
      have hEq : ∀ (R₁ R₂ : Subalgebra C (K0Field C)) [IsLocalRing R₁] [IsLocalRing R₂]
          (hR : R₁ = R₂) (w : K0Field C) (hw₁ : w ∈ R₁),
          (⟨w, hR ▸ hw₁⟩ : R₂) ∈ maximalIdeal R₂ → (⟨w, hw₁⟩ : R₁) ∈ maximalIdeal R₁ := by
        intro R₁ R₂ _ _ hR w hw₁ h; subst hR; exact h
      apply hEq D_u.1 (locSubalgebra P.1 q_u) hDu_eq u.1 (hPD_u u.2)
      exact (mem_maximalIdeal_locSubalgebra_iff P.1 q_u ⟨u.1, le_locSubalgebra P.1 q_u u.2⟩).mpr
        ⟨u, 1, Ideal.subset_span rfl, hqu_pr.one_notMem, by simp⟩
  have hx_Ax' : maximalIdeal A_x = Ideal.span ({ι_Du_Ax u_Du} : Set A_x) := by
    rw [hι_Du_Ax_P u]; exact hAx_max
  have hx_nzd' : ∀ y : S, algebraMap A_x S (ι_Du_Ax u_Du) * y = 0 → y = 0 := fun y hy =>
    hS_x_nzd y (by rw [IsScalarTower.algebraMap_apply A A_x S, ← hι_Du_Ax_P u]; exact hy)
  have hu_Bu_ne0 : algebraMap D_u.1 B_u u_Du ≠ 0 := fun h0 =>
    hu_pr.ne_zero (Subtype.ext ((algebraMap (K0Field C) K).injective ((congr_arg Subtype.val h0).trans (map_zero _).symm)))
  have htame_Du : ringChar (D_u.1 ⧸ maximalIdeal D_u.1) = 0 ∨
      Module.finrank (K0Field C) K < ringChar (D_u.1 ⧸ maximalIdeal D_u.1) := by
    let : Field (D_u.1 ⧸ maximalIdeal D_u.1) := Ideal.Quotient.field (maximalIdeal D_u.1)
    have hchar : ringChar (D_u.1 ⧸ maximalIdeal D_u.1) = ringChar C := by
      let φC : C →+* (D_u.1 ⧸ maximalIdeal D_u.1) := (Ideal.Quotient.mk (maximalIdeal D_u.1)).comp (algebraMap C D_u.1)
      exact ringChar_eq_of_ringHom φC
    rwa [hchar]
  intro M _
  exact dvr_of_tame_branch_loc_max ι_Du_Ax ι_Bu_S hι_Bu_S_Du b_S b_Bu hb_Bu_compat hspan_Bu u_Du
    hu_max hx_Ax' hx_nzd' hu_Bu_ne0 htame_Du M
private lemma mem_range_of_all_max_dvr
    {A S E : Type*} [CommRing A] [CommRing S] [Algebra A S] [CommRing E] [Algebra A E]
    (φ_S_E : S →+* E) (hφ_S_E_A : ∀ a : A, φ_S_E (algebraMap A S a) = algebraMap A E a)
    (hφ_S_E_inj : Function.Injective φ_S_E)
    (x : A) (hx_E_u : IsUnit (φ_S_E (algebraMap A S x)))
    (hS_x_nzd : ∀ y : S, algebraMap A S x * y = 0 → y = 0)
    (hSM_dvr : ∀ (M : Ideal S) [M.IsMaximal],
      IsDomain (Localization.AtPrime M) ∧
      ∀ [IsDomain (Localization.AtPrime M)], IsDiscreteValuationRing (Localization.AtPrime M))
    {w : E} (hw_int : IsIntegral A w) {k : ℕ} {y_w : S}
    (hy_w : φ_S_E (algebraMap A S x) ^ k * w = φ_S_E y_w) :
    w ∈ Set.range φ_S_E := by
  classical
  let I_w : Ideal S :=
    { carrier := { s : S | φ_S_E s * w ∈ Set.range φ_S_E }
      add_mem' := fun {a b} ⟨x₁, h₁⟩ ⟨x₂, h₂⟩ => ⟨x₁ + x₂, by rw [map_add, map_add, add_mul, h₁, h₂]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := fun c {a} ⟨x₁, h₁⟩ => ⟨c * x₁, by
        rw [smul_eq_mul, map_mul, map_mul, mul_assoc, h₁]⟩ }
  have hIw_top : I_w = ⊤ := by
    by_contra hne
    obtain ⟨M, hM_max, hIw_M⟩ := Ideal.exists_le_maximal I_w hne
    have : M.IsMaximal := hM_max
    let S_M := Localization.AtPrime M
    obtain ⟨hdom_SM, hDVR_fn⟩ := hSM_dvr M
    have : IsDomain S_M := hdom_SM
    have : IsDiscreteValuationRing S_M := hDVR_fn
    have : IsIntegrallyClosed S_M := inferInstance
    let K_SM := FractionRing S_M
    have hx_SM_ne0 : algebraMap S S_M (algebraMap A S x) ≠ 0 := fun h0 => by
      obtain ⟨t, ht⟩ := (IsLocalization.map_eq_zero_iff M.primeCompl S_M _).mp h0
      have ht0 : t.1 = 0 := hS_x_nzd t.1 (by rw [mul_comm]; exact ht)
      exact t.2 (ht0.symm ▸ M.zero_mem)
    have hx_KSM_ne0 : algebraMap S_M K_SM (algebraMap S S_M (algebraMap A S x)) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective S_M K_SM)).mpr hx_SM_ne0
    let w_M : K_SM := algebraMap S_M K_SM (algebraMap S S_M y_w) /
      (algebraMap S_M K_SM (algebraMap S S_M (algebraMap A S x))) ^ k
    have hwM_int : IsIntegral S_M w_M := by
      obtain ⟨f, hf_mon, hf_eval⟩ := hw_int
      let φ_A_SM : A →+* S_M := (algebraMap S S_M).comp (algebraMap A S)
      refine ⟨f.map φ_A_SM, hf_mon.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      let m_deg := f.natDegree
      apply mul_left_cancel₀ (pow_ne_zero (k * m_deg) hx_KSM_ne0)
      rw [mul_zero]
      have heval_eq : (algebraMap S_M K_SM (algebraMap S S_M (algebraMap A S x))) ^ (k * m_deg) *
          Polynomial.eval₂ ((algebraMap S_M K_SM).comp φ_A_SM) w_M f =
          algebraMap S_M K_SM (algebraMap S S_M (∑ j ∈ Finset.range (m_deg + 1),
            algebraMap A S (f.coeff j) * (algebraMap A S x) ^ (k * (m_deg - j)) * y_w ^ j)) := by
        rw [Polynomial.eval₂_eq_sum_range, Finset.mul_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj_le : j ≤ m_deg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow]
        dsimp only [w_M, φ_A_SM]
        rw [div_pow, ← pow_mul]
        have hexp : k * m_deg = k * (m_deg - j) + k * j := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hj_le]
        let xK : K_SM := algebraMap S_M K_SM (algebraMap S S_M (algebraMap A S x))
        let aK : K_SM := algebraMap S_M K_SM (algebraMap S S_M (algebraMap A S (f.coeff j)))
        let yK : K_SM := algebraMap S_M K_SM (algebraMap S S_M y_w)
        change xK ^ (k * m_deg) * (aK * (yK ^ j / xK ^ (k * j))) = aK * xK ^ (k * (m_deg - j)) * yK ^ j
        have hcancel : xK ^ (k * j) * (yK ^ j / xK ^ (k * j)) = yK ^ j :=
          mul_div_cancel₀ _ (pow_ne_zero (k * j) hx_KSM_ne0)
        calc xK ^ (k * m_deg) * (aK * (yK ^ j / xK ^ (k * j)))
            = aK * xK ^ (k * (m_deg - j)) * (xK ^ (k * j) * (yK ^ j / xK ^ (k * j))) := by
                rw [hexp, pow_add]; ring
          _ = aK * xK ^ (k * (m_deg - j)) * yK ^ j := by rw [hcancel]
      rw [heval_eq]
      have hsum0 : (∑ j ∈ Finset.range (m_deg + 1),
          algebraMap A S (f.coeff j) * (algebraMap A S x) ^ (k * (m_deg - j)) * y_w ^ j) = 0 := by
        apply hφ_S_E_inj
        rw [map_zero, map_sum]
        have h1 : (∑ j ∈ Finset.range (m_deg + 1),
              φ_S_E (algebraMap A S (f.coeff j) * (algebraMap A S x) ^ (k * (m_deg - j)) * y_w ^ j)) =
            (φ_S_E (algebraMap A S x)) ^ (k * m_deg) * Polynomial.eval₂ (algebraMap A E) w f := by
          rw [Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj_le : j ≤ m_deg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [map_mul, map_mul, map_pow, map_pow, ← hy_w, mul_pow, hφ_S_E_A]
          have hexp : k * m_deg = k * (m_deg - j) + k * j := by
            rw [← Nat.mul_add, Nat.sub_add_cancel hj_le]
          calc algebraMap A E (f.coeff j) * φ_S_E (algebraMap A S x) ^ (k * (m_deg - j)) *
                ((φ_S_E (algebraMap A S x) ^ k) ^ j * w ^ j)
              = φ_S_E (algebraMap A S x) ^ (k * (m_deg - j) + k * j) *
                (algebraMap A E (f.coeff j) * w ^ j) := by rw [← pow_mul, pow_add]; ring
            _ = φ_S_E (algebraMap A S x) ^ (k * m_deg) * (algebraMap A E (f.coeff j) * w ^ j) := by rw [← hexp]
        rw [h1, hf_eval, mul_zero]
      rw [hsum0, map_zero, map_zero]
    obtain ⟨z_M, hz_M⟩ := IsIntegrallyClosed.isIntegral_iff.mp hwM_int
    obtain ⟨⟨a_M, s_M⟩, ha_M⟩ := IsLocalization.surj M.primeCompl z_M
    have hEq_SM : algebraMap S S_M (s_M.1 * y_w) = algebraMap S S_M (a_M * (algebraMap A S x) ^ k) := by
      apply IsFractionRing.injective S_M K_SM
      rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_pow]
      have h1 : algebraMap S_M K_SM (algebraMap S S_M y_w) =
          w_M * algebraMap S_M K_SM (algebraMap S S_M (algebraMap A S x)) ^ k := by
        dsimp only [w_M]; exact (div_mul_cancel₀ _ (pow_ne_zero k hx_KSM_ne0)).symm
      have h2 : algebraMap S_M K_SM (algebraMap S S_M a_M) =
          w_M * algebraMap S_M K_SM (algebraMap S S_M s_M.1) := by
        rw [← hz_M, ← map_mul, ha_M]
      rw [h1, h2]; ring
    obtain ⟨t_M, ht_M⟩ := (IsLocalization.eq_iff_exists M.primeCompl S_M).mp hEq_SM
    have hts_in_Iw : t_M.1 * s_M.1 ∈ I_w := by
      refine ⟨t_M.1 * a_M, ?_⟩
      apply (hx_E_u.pow k).mul_left_cancel
      have h1 := congr_arg φ_S_E ht_M
      rw [φ_S_E.map_mul, φ_S_E.map_mul, φ_S_E.map_mul, φ_S_E.map_mul, φ_S_E.map_pow, ← hy_w] at h1
      rw [φ_S_E.map_mul, φ_S_E.map_mul]
      linear_combination -h1
    exact (hM_max.isPrime.mul_notMem t_M.2 s_M.2) (hIw_M hts_in_Iw)
  obtain ⟨y_S, hy_S⟩ : (1 : S) ∈ I_w := hIw_top ▸ Submodule.mem_top
  rw [map_one, one_mul] at hy_S
  exact ⟨y_S, hy_S⟩
private theorem mem_loc_prime_of_isIntegral_tame_branch
    (Y : SmoothProjSurface C (K0Field C)) (P : Y.toProjModel.ClosedPt)
    (htame : ringChar C = 0 ∨ Module.finrank (K0Field C) K < ringChar C)
    {u : P.1} (hu_pr : Prime u)
    (eR : AdicCompletion (maximalIdeal P.1) P.1 ≃+* PowerSeries (PowerSeries C))
    (hx_pr : Prime (eR (AdicCompletion.of (maximalIdeal P.1) P.1 u)))
    (B_hat : Type*) [CommRing B_hat] [Algebra (PowerSeries (PowerSeries C)) B_hat]
    (ιB : normAtPt (K := K) Y P →+* B_hat)
    (hι_compat : ∀ r : P.1, ιB ⟨algebraMap (K0Field C) K r.1, by
      let : Algebra P.1 K := ((algebraMap (K0Field C) K).comp P.1.val.toRingHom).toAlgebra
      exact isIntegral_algebraMap (x := r)⟩ =
        algebraMap (PowerSeries (PowerSeries C)) B_hat (eR (AdicCompletion.of (maximalIdeal P.1) P.1 r)))
    (b : letI : Algebra P.1 K := ((algebraMap (K0Field C) K).comp P.1.val.toRingHom).toAlgebra
      letI : Algebra P.1 (normAtPt (K := K) Y P) :=
        (RingHom.codRestrict (algebraMap P.1 K) (normAtPt (K := K) Y P)
          (fun a => isIntegral_algebraMap (x := a))).toAlgebra
      Module.Basis (Fin (Module.finrank (K0Field C) K)) P.1 (normAtPt (K := K) Y P))
    (b_A : Module.Basis (Fin (Module.finrank (K0Field C) K)) (PowerSeries (PowerSeries C)) B_hat)
    (hb_compat : ∀ i, b_A i = ιB (b i))
    {w : Localization (Algebra.algebraMapSubmonoid B_hat (nonZeroDivisors (PowerSeries (PowerSeries C))))}
    (hw_int : IsIntegral (PowerSeries (PowerSeries C)) w) :
    let A := PowerSeries (PowerSeries C)
    let x := eR (AdicCompletion.of (maximalIdeal P.1) P.1 u)
    let q_x : Ideal A := Ideal.span ({x} : Set A)
    let E := Localization (Algebra.algebraMapSubmonoid B_hat (nonZeroDivisors A))
    ∃ t : A, t ∉ q_x ∧ algebraMap A E t * w ∈ Set.range (algebraMap B_hat E) := by
  classical
  let A := PowerSeries (PowerSeries C)
  let x : A := eR (AdicCompletion.of (maximalIdeal P.1) P.1 u)
  let q_x : Ideal A := Ideal.span ({x} : Set A)
  have : q_x.IsPrime := (Ideal.span_singleton_prime hx_pr.ne_zero).mpr hx_pr
  let E := Localization (Algebra.algebraMapSubmonoid B_hat (nonZeroDivisors A))
  let A_x := Localization.AtPrime q_x
  have : IsSmoothLocal2D A := IsSmoothLocal2D.isSmoothLocal2D_powerSeries C
  have hqx_ht : q_x.height = 1 := (IsSmoothLocal2D.height_eq_one_iff q_x).mpr
    ⟨mt Ideal.span_singleton_eq_bot.mp hx_pr.ne_zero, fun hmax => by
      have hsf := IsRegularLocalRing.spanFinrank_maximalIdeal (R := A)
      rw [IsSmoothLocal2D.ringKrullDim_eq_two (R := A)] at hsf
      have hsf_nat : (maximalIdeal A).spanFinrank = 2 := by exact_mod_cast hsf
      have hle1 : q_x.spanFinrank ≤ 1 := by
        calc q_x.spanFinrank ≤ ({x} : Set A).ncard :=
              Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_singleton x)
          _ = 1 := Set.ncard_singleton x
      rw [hmax] at hle1; omega⟩
  have : IsDiscreteValuationRing A_x := (localization_at_height_one_isDVR q_x hqx_ht).1
  have hAx_max : maximalIdeal A_x = Ideal.span ({algebraMap A A_x x} : Set A_x) := by
    rw [Localization.AtPrime.map_eq_maximalIdeal.symm, Ideal.map_span, Set.image_singleton]

  let S := Localization (Algebra.algebraMapSubmonoid B_hat q_x.primeCompl)

  let φ_Ax_S : A_x →+* S :=
    IsLocalization.lift (M := q_x.primeCompl) (g := (algebraMap B_hat S).comp (algebraMap A B_hat))
      (fun s => IsLocalization.map_units (M := Algebra.algebraMapSubmonoid B_hat q_x.primeCompl) S
        ⟨algebraMap A B_hat s.1, s.1, s.2, rfl⟩)
  have hφ_Ax_S_A : ∀ a : A, φ_Ax_S (algebraMap A A_x a) = algebraMap B_hat S (algebraMap A B_hat a) := fun a =>
    IsLocalization.lift_eq (M := q_x.primeCompl) _ a
  let : Algebra A_x S := φ_Ax_S.toAlgebra
  have : IsScalarTower A A_x S := ⟨fun a c z => by
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]
    congr 1
    change φ_Ax_S (algebraMap A A_x a) = algebraMap A S a
    rw [IsLocalization.lift_eq, RingHom.comp_apply, IsScalarTower.algebraMap_apply A B_hat S]⟩
  let b_S : Module.Basis (Fin (Module.finrank (K0Field C) K)) A_x S :=
    b_A.localizationLocalization A_x q_x.primeCompl S
  have hb_S_apply : ∀ i, b_S i = algebraMap B_hat S (b_A i) := fun i =>
    Module.Basis.localizationLocalization_apply A_x q_x.primeCompl S b_A i
  have : Module.Finite A_x S := Module.Finite.of_basis b_S
  have : Module.Free A_x S := Module.Free.of_basis b_S
  have : IsNoetherianRing S := isNoetherian_of_tower A_x (inferInstance : IsNoetherian A_x S)

  let φ_S_E : S →+* E :=
    IsLocalization.lift (M := Algebra.algebraMapSubmonoid B_hat q_x.primeCompl) (g := algebraMap B_hat E)
      (fun ⟨_, a, ha, ha_eq⟩ => ha_eq ▸ IsLocalization.map_units
        (M := Algebra.algebraMapSubmonoid B_hat (nonZeroDivisors A)) E
        ⟨algebraMap A B_hat a, a, mem_nonZeroDivisors_of_ne_zero fun h0 => ha (h0 ▸ q_x.zero_mem), rfl⟩)
  have hφ_S_E_compat : ∀ z : B_hat, φ_S_E (algebraMap B_hat S z) = algebraMap B_hat E z :=
    fun z => IsLocalization.lift_eq _ z
  have hφ_S_E_A : ∀ a : A, φ_S_E (algebraMap A S a) = algebraMap A E a := fun a => by
    rw [IsScalarTower.algebraMap_apply A B_hat S, hφ_S_E_compat, ← IsScalarTower.algebraMap_apply A B_hat E]

  have hE_clear_x : ∀ z : E, ∃ (k : ℕ) (y : S), φ_S_E (algebraMap A S x) ^ k * z = φ_S_E y := by
    intro z
    obtain ⟨⟨zB, sM⟩, hzs⟩ :=
      IsLocalization.surj (Algebra.algebraMapSubmonoid B_hat (nonZeroDivisors A)) z
    obtain ⟨s, hs_nzd, hs_eq⟩ := sM.2
    have hzs' : z * algebraMap B_hat E (algebraMap A B_hat s) = algebraMap B_hat E zB := by
      rw [hs_eq]; exact hzs
    have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs_nzd
    have hAx_inj : Function.Injective (algebraMap A A_x) :=
      IsLocalization.injective (M := q_x.primeCompl) A_x
        (fun a ha => mem_nonZeroDivisors_of_ne_zero fun h0 => ha (h0 ▸ q_x.zero_mem))
    have hs_Ax0 : algebraMap A A_x s ≠ 0 := (map_ne_zero_iff _ hAx_inj).mpr hs0
    have hx_Ax_irr : Irreducible (algebraMap A A_x x) :=
      (IsDiscreteValuationRing.irreducible_iff_uniformizer (algebraMap A A_x x)).mpr (by rw [hAx_max])
    obtain ⟨k, u_Ax, hu_Ax⟩ := IsDiscreteValuationRing.associated_pow_irreducible hs_Ax0 hx_Ax_irr

    refine ⟨k, algebraMap A_x S (u_Ax : A_x) * algebraMap B_hat S zB, ?_⟩
    have hmul_E : φ_S_E (algebraMap A S x) ^ k * z = φ_S_E (algebraMap A_x S (u_Ax : A_x) * algebraMap B_hat S zB) := by
      rw [map_mul, hφ_S_E_compat, ← hzs', ← map_pow]
      have hEq_Ax : (algebraMap A A_x x) ^ k = (u_Ax : A_x) * algebraMap A A_x s := by
        rw [← hu_Ax, mul_comm]
      have hEq_S : (algebraMap A S x) ^ k = algebraMap A_x S (u_Ax : A_x) * algebraMap A S s := by
        rw [IsScalarTower.algebraMap_apply A A_x S x, ← map_pow, hEq_Ax, map_mul,
          ← IsScalarTower.algebraMap_apply A A_x S s]
      rw [hEq_S, map_mul, mul_assoc, hφ_S_E_A, IsScalarTower.algebraMap_apply A B_hat E]
      ring
    exact hmul_E

  have hS_x_nzd : ∀ y : S, algebraMap A S x * y = 0 → y = 0 := fun y hy => by
    have hAx_inj : Function.Injective (algebraMap A A_x) :=
      IsLocalization.injective (M := q_x.primeCompl) A_x
        (fun a ha => mem_nonZeroDivisors_of_ne_zero fun h0 => ha (h0 ▸ q_x.zero_mem))
    have hx_Ax0 : algebraMap A A_x x ≠ 0 := (map_ne_zero_iff _ hAx_inj).mpr hx_pr.ne_zero
    apply b_S.repr.injective
    apply Finsupp.ext; intro i
    rw [map_zero, Finsupp.zero_apply]
    have h0 := congr_arg (fun z => b_S.repr z i) hy
    rw [map_zero, Finsupp.zero_apply] at h0
    have hsmul : algebraMap A S x * y = (algebraMap A A_x x) • y := by
      rw [Algebra.smul_def, ← IsScalarTower.algebraMap_apply A A_x S]
    rw [hsmul, map_smul, Finsupp.smul_apply, smul_eq_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left hx_Ax0
  have hφ_S_E_inj : Function.Injective φ_S_E := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨⟨zB, sM⟩, hys⟩ :=
      IsLocalization.surj (Algebra.algebraMapSubmonoid B_hat q_x.primeCompl) y
    obtain ⟨s, hs, hs_eq⟩ := sM.2
    have hmap_zB : algebraMap B_hat E zB = 0 := by
      have h1 := congr_arg φ_S_E hys
      rw [map_mul, hy, zero_mul, hφ_S_E_compat] at h1
      exact h1.symm
    obtain ⟨tM, htz⟩ :=
      (IsLocalization.map_eq_zero_iff (Algebra.algebraMapSubmonoid B_hat (nonZeroDivisors A)) E zB).mp hmap_zB
    obtain ⟨t, ht_nzd, ht_eq⟩ := tM.2
    have htz0 : (algebraMap A B_hat t) * zB = 0 := by rw [ht_eq]; exact htz

    have hzB0 : zB = 0 := by
      apply b_A.repr.injective
      apply Finsupp.ext; intro i
      rw [map_zero, Finsupp.zero_apply]
      have h0 := congr_arg (fun v => b_A.repr v i) htz0
      rw [map_zero, Finsupp.zero_apply, ← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul] at h0
      exact (mul_eq_zero.mp h0).resolve_left (nonZeroDivisors.ne_zero ht_nzd)
    have hys0 : y * algebraMap B_hat S (algebraMap A B_hat s) = 0 := by
      rw [hs_eq, hys, hzB0, map_zero]
    have hs_u : IsUnit (algebraMap B_hat S (algebraMap A B_hat s)) :=
      IsLocalization.map_units (M := Algebra.algebraMapSubmonoid B_hat q_x.primeCompl) S
        ⟨algebraMap A B_hat s, s, hs, rfl⟩
    exact hs_u.mul_left_eq_zero.mp hys0

  have hSM_dvr : ∀ (M : Ideal S) [M.IsMaximal],
      IsDomain (Localization.AtPrime M) ∧ ∀ [IsDomain (Localization.AtPrime M)], IsDiscreteValuationRing (Localization.AtPrime M) :=
    all_max_dvr_of_tame_branch Y P htame hu_pr eR q_x rfl hAx_max B_hat ιB hι_compat b b_A hb_compat
      hφ_Ax_S_A b_S hb_S_apply hS_x_nzd

  obtain ⟨k, y_w, hy_w⟩ := hE_clear_x w
  have hx_E_u : IsUnit (φ_S_E (algebraMap A S x)) := by
    rw [hφ_S_E_A, IsScalarTower.algebraMap_apply A B_hat E]
    exact IsLocalization.map_units (M := Algebra.algebraMapSubmonoid B_hat (nonZeroDivisors A)) E
      ⟨algebraMap A B_hat x, x, mem_nonZeroDivisors_of_ne_zero hx_pr.ne_zero, rfl⟩
  obtain ⟨y_S, hy_S⟩ := mem_range_of_all_max_dvr φ_S_E hφ_S_E_A hφ_S_E_inj x hx_E_u hS_x_nzd hSM_dvr hw_int hy_w
  obtain ⟨⟨a_B, s_B⟩, hy_surj⟩ :=
    IsLocalization.surj (Algebra.algebraMapSubmonoid B_hat q_x.primeCompl) y_S
  obtain ⟨t, ht_not, ht_eq⟩ := s_B.2
  refine ⟨t, ht_not, a_B, ?_⟩
  have h1 := congr_arg φ_S_E hy_surj
  rw [φ_S_E.map_mul, hy_S, hφ_S_E_compat, hφ_S_E_compat, ← ht_eq, ← IsScalarTower.algebraMap_apply A B_hat E] at h1
  rw [mul_comm]; exact h1.symm
private lemma maximalIdeal_powerSeries2_eq_span (C : Type*) [Field C] :
    maximalIdeal (PowerSeries (PowerSeries C)) =
      Ideal.span ({mono2 C 1 0, mono2 C 0 1} : Set (PowerSeries (PowerSeries C))) := by
  let A := PowerSeries (PowerSeries C)
  apply le_antisymm
  · intro f hf
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff,
      PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not] at hf
    let g : A := PowerSeries.C (PowerSeries.mk fun k => PowerSeries.coeff (k + 1) (PowerSeries.constantCoeff f))
    let h : A := PowerSeries.mk fun j => PowerSeries.coeff (j + 1) f
    have hEq : f = g * mono2 C 1 0 + h * mono2 C 0 1 := by
      ext j i
      rw [map_add, map_add, mul_comm g, mul_comm h, coeff_mono2_mul, coeff_mono2_mul]
      cases j with
      | zero =>
        simp only [Nat.zero_le, and_true, Nat.sub_zero]
        cases i with
        | zero => simp [hf, PowerSeries.coeff_zero_eq_constantCoeff]
        | succ i' => simp [g, PowerSeries.coeff_zero_eq_constantCoeff]
      | succ j' =>
        simp only [Nat.zero_le, Nat.succ_le_succ_iff, and_self, ↓reduceIte, Nat.sub_zero,
          Nat.add_sub_cancel, h, PowerSeries.coeff_mk]
        have hg0 : PowerSeries.coeff (i - 1) (PowerSeries.coeff (j' + 1) g) = 0 := by simp [g]
        split_ifs <;> simp [hg0]
    rw [hEq]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
  · rw [Ideal.span_le]
    rintro x (rfl | rfl)
    · rw [SetLike.mem_coe, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
        PowerSeries.isUnit_iff_constantCoeff, PowerSeries.isUnit_iff_constantCoeff,
        ← PowerSeries.coeff_zero_eq_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
        coeff_mono2_eq]
      simp
    · rw [SetLike.mem_coe, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
        PowerSeries.isUnit_iff_constantCoeff, PowerSeries.isUnit_iff_constantCoeff,
        ← PowerSeries.coeff_zero_eq_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
        coeff_mono2_eq]
      simp
private lemma abhyankar_classify_of_discr_mono2
    {C R : Type*} [Field C] [IsAlgClosed C]
    [CommRing R] [IsDomain R] [IsLocalRing R] [IsIntegrallyClosed R]
    [Algebra (PowerSeries (PowerSeries C)) R]
    [Module.Finite (PowerSeries (PowerSeries C)) R]
    [Module.Free (PowerSeries (PowerSeries C)) R]
    (htame_R : ringChar C = 0 ∨ Module.finrank (PowerSeries (PowerSeries C)) R < ringChar C)
    {uA : PowerSeries (PowerSeries C)} (huA_unit : IsUnit uA) (a_exp c_exp : ℕ)
    (hdiscr_any : ∀ {r' : ℕ} (b' : Module.Basis (Fin r') (PowerSeries (PowerSeries C)) R)
      (P₀ : Ideal (PowerSeries (PowerSeries C))) [P₀.IsPrime],
      uA * mono2 C a_exp 0 * mono2 C 0 c_exp ∉ P₀ →
      Algebra.discr (PowerSeries (PowerSeries C)) b' ∉ P₀) :
    (c_exp = 0 → Nonempty (R ≃+* PowerSeries (PowerSeries C))) ∧
    (Nonempty (R ≃+* PowerSeries (PowerSeries C)) ∨
      ∃ n q : ℕ, 2 ≤ n ∧ 1 ≤ q ∧ q < n ∧ Nat.Coprime n q ∧
        Nonempty (R ≃+* CyclicQuotientRing C n q)) := by
  let A := PowerSeries (PowerSeries C)
  have : IsSmoothLocal2D A := IsSmoothLocal2D.isSmoothLocal2D_powerSeries C
  have hmaxA_eq : maximalIdeal A = Ideal.span ({mono2 C 1 0, mono2 C 0 1} : Set A) :=
    maximalIdeal_powerSeries2_eq_span C
  have hx_pr : Prime (mono2 C 1 0) :=
    (IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair hmaxA_eq).2.1
  have hy_pr : Prime (mono2 C 0 1) := by
    have hmaxA' : maximalIdeal A = Ideal.span ({mono2 C 0 1, mono2 C 1 0} : Set A) := by
      rw [hmaxA_eq, Set.pair_comm]
    exact (IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair hmaxA').2.1
  have : Module.IsTorsionFree A R := inferInstance
  have hbranch2 : ∀ (P₀ : Ideal A) [P₀.IsPrime], P₀.height = 1 →
      P₀ ≠ Ideal.span ({mono2 C 1 0} : Set A) → P₀ ≠ Ideal.span ({mono2 C 0 1} : Set A) →
      ∀ {r' : ℕ} (b' : Module.Basis (Fin r') A R), Algebra.discr A b' ∉ P₀ := by
    intro P₀ hP₀ hht hnx hny r' b'
    apply hdiscr_any b' P₀
    intro hmem
    rcases hP₀.mem_or_mem hmem with h1 | h2
    · rcases hP₀.mem_or_mem h1 with hu | hx
      · exact hP₀.ne_top (Ideal.eq_top_of_isUnit_mem P₀ hu huA_unit)
      · have hx' : mono2 C 1 0 ^ a_exp ∈ P₀ := by
          have : mono2 C a_exp 0 = mono2 C 1 0 ^ a_exp := by simp [mono2]
          rwa [← this]
        have hx1 : mono2 C 1 0 ∈ P₀ := hP₀.mem_of_pow_mem a_exp hx'
        have hP₀_lt : P₀ < maximalIdeal A :=
          lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hP₀.ne_top) ((IsSmoothLocal2D.height_eq_one_iff P₀).mp hht).2
        have hx_ne0 : Ideal.span ({mono2 C 1 0} : Set A) ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hx_pr.ne_zero
        have : (Ideal.span ({mono2 C 1 0} : Set A)).IsPrime := (Ideal.span_singleton_prime hx_pr.ne_zero).mpr hx_pr
        exact hnx (IsSmoothLocal2D.eq_of_prime_lt_prime hx_ne0 hP₀_lt
          ((Ideal.span_singleton_le_iff_mem P₀).mpr hx1)).symm
    · have hy' : mono2 C 0 1 ^ c_exp ∈ P₀ := by
        have : mono2 C 0 c_exp = mono2 C 0 1 ^ c_exp := by simp [mono2]
        rwa [← this]
      have hy1 : mono2 C 0 1 ∈ P₀ := hP₀.mem_of_pow_mem c_exp hy'
      have hP₀_lt : P₀ < maximalIdeal A :=
        lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hP₀.ne_top) ((IsSmoothLocal2D.height_eq_one_iff P₀).mp hht).2
      have hy_ne0 : Ideal.span ({mono2 C 0 1} : Set A) ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hy_pr.ne_zero
      have : (Ideal.span ({mono2 C 0 1} : Set A)).IsPrime := (Ideal.span_singleton_prime hy_pr.ne_zero).mpr hy_pr
      exact hny (IsSmoothLocal2D.eq_of_prime_lt_prime hy_ne0 hP₀_lt
        ((Ideal.span_singleton_le_iff_mem P₀).mpr hy1)).symm
  constructor
  · intro hc0
    have hbranch1 : ∀ (P₀ : Ideal A) [P₀.IsPrime], P₀.height = 1 →
        P₀ ≠ Ideal.span ({mono2 C 1 0} : Set A) →
        ∀ {r' : ℕ} (b' : Module.Basis (Fin r') A R), Algebra.discr A b' ∉ P₀ := by
      intro P₀ hP₀ hht hnx r' b'
      apply hdiscr_any b' P₀
      rw [hc0, show mono2 C 0 0 = 1 by simp [mono2], mul_one]
      intro hmem
      rcases hP₀.mem_or_mem hmem with hu | hx
      · exact hP₀.ne_top (Ideal.eq_top_of_isUnit_mem P₀ hu huA_unit)
      · have hx' : mono2 C 1 0 ^ a_exp ∈ P₀ := by
          have : mono2 C a_exp 0 = mono2 C 1 0 ^ a_exp := by simp [mono2]
          rwa [← this]
        have hx1 : mono2 C 1 0 ∈ P₀ := hP₀.mem_of_pow_mem a_exp hx'
        have hP₀_lt : P₀ < maximalIdeal A :=
          lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hP₀.ne_top) ((IsSmoothLocal2D.height_eq_one_iff P₀).mp hht).2
        have hx_ne0 : Ideal.span ({mono2 C 1 0} : Set A) ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hx_pr.ne_zero
        have : (Ideal.span ({mono2 C 1 0} : Set A)).IsPrime := (Ideal.span_singleton_prime hx_pr.ne_zero).mpr hx_pr
        exact hnx (IsSmoothLocal2D.eq_of_prime_lt_prime hx_ne0 hP₀_lt
          ((Ideal.span_singleton_le_iff_mem P₀).mpr hx1)).symm
    exact tame_abhyankar_smooth_of_one_branch htame_R hbranch1
  · exact tame_abhyankar_cyclic_quotient htame_R hbranch2
private lemma bhat_integrally_closed_at_snc
    (Y : SmoothProjSurface C (K0Field C)) (P : Y.toProjModel.ClosedPt)
    (htame : ringChar C = 0 ∨ Module.finrank (K0Field C) K < ringChar C)
    {u v : P.1} (hu_pr : Prime u) (hv_pr : Prime v)
    (eR : AdicCompletion (maximalIdeal P.1) P.1 ≃+* PowerSeries (PowerSeries C))
    (heR_u : eR (AdicCompletion.of (maximalIdeal P.1) P.1 u) = mono2 C 1 0)
    (heR_v : eR (AdicCompletion.of (maximalIdeal P.1) P.1 v) = mono2 C 0 1)
    (B_hat : Type*) [CommRing B_hat] [Algebra (PowerSeries (PowerSeries C)) B_hat]
    (ιB : normAtPt (K := K) Y P →+* B_hat)
    (hι_compat : ∀ r : P.1, ιB ⟨algebraMap (K0Field C) K r.1, by
      let : Algebra P.1 K := ((algebraMap (K0Field C) K).comp P.1.val.toRingHom).toAlgebra
      exact isIntegral_algebraMap (x := r)⟩ =
        algebraMap (PowerSeries (PowerSeries C)) B_hat (eR (AdicCompletion.of (maximalIdeal P.1) P.1 r)))
    (b : letI : Algebra P.1 K := ((algebraMap (K0Field C) K).comp P.1.val.toRingHom).toAlgebra
      letI : Algebra P.1 (normAtPt (K := K) Y P) :=
        (RingHom.codRestrict (algebraMap P.1 K) (normAtPt (K := K) Y P)
          (fun a => isIntegral_algebraMap (x := a))).toAlgebra
      Module.Basis (Fin (Module.finrank (K0Field C) K)) P.1 (normAtPt (K := K) Y P))
    (b_A : Module.Basis (Fin (Module.finrank (K0Field C) K)) (PowerSeries (PowerSeries C)) B_hat)
    (hb_compat : ∀ i, b_A i = ιB (b i))
    {uA : PowerSeries (PowerSeries C)} (huA_unit : IsUnit uA) (a_exp c_exp : ℕ)
    (hdiscr_A : Algebra.discr (PowerSeries (PowerSeries C)) b_A = uA * mono2 C a_exp 0 * mono2 C 0 c_exp) :
    ∀ w : Localization (Algebra.algebraMapSubmonoid B_hat (nonZeroDivisors (PowerSeries (PowerSeries C)))),
      IsIntegral (PowerSeries (PowerSeries C)) w → w ∈ Set.range (algebraMap B_hat _) := by
  let A := PowerSeries (PowerSeries C)
  have : IsSmoothLocal2D A := IsSmoothLocal2D.isSmoothLocal2D_powerSeries C
  have : UniqueFactorizationMonoid A := IsSmoothLocal2D.ufd_of_smoothLocal2D
  have : IsIntegrallyClosed A := inferInstance
  have hmaxA_eq : maximalIdeal A = Ideal.span ({mono2 C 1 0, mono2 C 0 1} : Set A) :=
    maximalIdeal_powerSeries2_eq_span C
  have hx_pr : Prime (mono2 C 1 0) :=
    (IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair hmaxA_eq).2.1
  have hy_pr : Prime (mono2 C 0 1) := by
    have hmaxA' : maximalIdeal A = Ideal.span ({mono2 C 0 1, mono2 C 1 0} : Set A) := by
      rw [hmaxA_eq, Set.pair_comm]
    exact (IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair hmaxA').2.1
  have hdiscr_A_ne0 : Algebra.discr A b_A ≠ 0 := by
    rw [hdiscr_A]
    exact mul_ne_zero (mul_ne_zero huA_unit.ne_zero (by
      have : mono2 C a_exp 0 = mono2 C 1 0 ^ a_exp := by simp [mono2]
      rw [this]; exact pow_ne_zero a_exp hx_pr.ne_zero)) (by
      have : mono2 C 0 c_exp = mono2 C 0 1 ^ c_exp := by simp [mono2]
      rw [this]; exact pow_ne_zero c_exp hy_pr.ne_zero)
  let K_A := FractionRing A
  intro w hw_int
  refine mem_range_of_ufd_codim1_clear b_A (K_A := K_A) fun π hπ => ?_
  by_cases hπx : Associated π (mono2 C 1 0)
  · obtain ⟨t, ht, htw⟩ := mem_loc_prime_of_isIntegral_tame_branch Y P htame hu_pr eR
      (by rw [heR_u]; exact hx_pr) B_hat ιB hι_compat b b_A hb_compat hw_int
    exact ⟨t, fun hdvd => ht (Ideal.mem_span_singleton.mpr (by rw [heR_u]; exact hπx.symm.dvd.trans hdvd)), htw⟩
  · by_cases hπy : Associated π (mono2 C 0 1)
    · obtain ⟨t, ht, htw⟩ := mem_loc_prime_of_isIntegral_tame_branch Y P htame hv_pr eR
        (by rw [heR_v]; exact hy_pr) B_hat ιB hι_compat b b_A hb_compat hw_int
      exact ⟨t, fun hdvd => ht (Ideal.mem_span_singleton.mpr (by rw [heR_v]; exact hπy.symm.dvd.trans hdvd)), htw⟩
    · have hndvd : ¬ π ∣ Algebra.discr A b_A := by
        rw [hdiscr_A]
        intro hdvd
        rcases hπ.dvd_or_dvd hdvd with h1 | h2
        · rcases hπ.dvd_or_dvd h1 with hu | hx
          · exact hπ.not_isUnit (isUnit_of_dvd_unit hu huA_unit)
          · have hx' : π ∣ mono2 C 1 0 ^ a_exp := by
              have : mono2 C a_exp 0 = mono2 C 1 0 ^ a_exp := by simp [mono2]
              rwa [← this]
            obtain ⟨c, hc⟩ := hπ.dvd_of_dvd_pow hx'
            exact hπx (associated_of_dvd_dvd ⟨c, hc⟩ (by
              rcases hx_pr.irreducible.isUnit_or_isUnit hc with hpu | hcu
              · exact absurd hpu hπ.not_isUnit
              · obtain ⟨u', hu'⟩ := hcu
                exact ⟨(u'⁻¹ : Aˣ).1, by rw [hc, mul_assoc, ← hu', Units.mul_inv, mul_one]⟩))
        · have hy' : π ∣ mono2 C 0 1 ^ c_exp := by
            have : mono2 C 0 c_exp = mono2 C 0 1 ^ c_exp := by simp [mono2]
            rwa [← this]
          obtain ⟨c, hc⟩ := hπ.dvd_of_dvd_pow hy'
          exact hπy (associated_of_dvd_dvd ⟨c, hc⟩ (by
            rcases hy_pr.irreducible.isUnit_or_isUnit hc with hpu | hcu
            · exact absurd hpu hπ.not_isUnit
            · obtain ⟨u', hu'⟩ := hcu
              exact ⟨(u'⁻¹ : Aˣ).1, by rw [hc, mul_assoc, ← hu', Units.mul_inv, mul_one]⟩))
      exact ⟨Algebra.discr A b_A, hndvd, discr_mul_mem_range_of_isIntegral (K_A := K_A) b_A hdiscr_A_ne0 hw_int⟩
private lemma classify_factor_of_snc_split
    (Y : SmoothProjSurface C (K0Field C)) (P : Y.toProjModel.ClosedPt)
    (htame : ringChar C = 0 ∨ Module.finrank (K0Field C) K < ringChar C)
    {u v : P.1} (hu_pr : Prime u) (hv_pr : Prime v)
    (eR : AdicCompletion (maximalIdeal P.1) P.1 ≃+* PowerSeries (PowerSeries C))
    (heR_u : eR (AdicCompletion.of (maximalIdeal P.1) P.1 u) = mono2 C 1 0)
    (heR_v : eR (AdicCompletion.of (maximalIdeal P.1) P.1 v) = mono2 C 0 1)
    (B_hat : Type*) [CommRing B_hat] [Algebra (PowerSeries (PowerSeries C)) B_hat]
    (ιB : normAtPt (K := K) Y P →+* B_hat)
    (hι_compat : ∀ r : P.1, ιB ⟨algebraMap (K0Field C) K r.1, by
      let : Algebra P.1 K := ((algebraMap (K0Field C) K).comp P.1.val.toRingHom).toAlgebra
      exact isIntegral_algebraMap (x := r)⟩ =
        algebraMap (PowerSeries (PowerSeries C)) B_hat (eR (AdicCompletion.of (maximalIdeal P.1) P.1 r)))
    (b : letI : Algebra P.1 K := ((algebraMap (K0Field C) K).comp P.1.val.toRingHom).toAlgebra
      letI : Algebra P.1 (normAtPt (K := K) Y P) :=
        (RingHom.codRestrict (algebraMap P.1 K) (normAtPt (K := K) Y P)
          (fun a => isIntegral_algebraMap (x := a))).toAlgebra
      Module.Basis (Fin (Module.finrank (K0Field C) K)) P.1 (normAtPt (K := K) Y P))
    (b_A : Module.Basis (Fin (Module.finrank (K0Field C) K)) (PowerSeries (PowerSeries C)) B_hat)
    (hb_compat : ∀ i, b_A i = ιB (b i))
    {uA : PowerSeries (PowerSeries C)} (huA_unit : IsUnit uA) (a_exp c_exp : ℕ)
    (hdiscr_A : Algebra.discr (PowerSeries (PowerSeries C)) b_A = uA * mono2 C a_exp 0 * mono2 C 0 c_exp)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : ι → Type*) [∀ i, CommRing (Q i)] [∀ i, Nontrivial (Q i)]
    (eSplit : B_hat ≃+* ∀ i : ι, Q i) (i₀ : ι) [IsLocalRing (Q i₀)] :
    (c_exp = 0 → Nonempty (Q i₀ ≃+* PowerSeries (PowerSeries C))) ∧
    (Nonempty (Q i₀ ≃+* PowerSeries (PowerSeries C)) ∨
      ∃ n q : ℕ, 2 ≤ n ∧ 1 ≤ q ∧ q < n ∧ Nat.Coprime n q ∧
        Nonempty (Q i₀ ≃+* CyclicQuotientRing C n q)) := by
  let A := PowerSeries (PowerSeries C)
  have : IsSmoothLocal2D A := IsSmoothLocal2D.isSmoothLocal2D_powerSeries C
  have hmaxA_eq : maximalIdeal A = Ideal.span ({mono2 C 1 0, mono2 C 0 1} : Set A) :=
    maximalIdeal_powerSeries2_eq_span C
  have hx_pr : Prime (mono2 C 1 0) :=
    (IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair hmaxA_eq).2.1
  have hy_pr : Prime (mono2 C 0 1) := by
    have hmaxA' : maximalIdeal A = Ideal.span ({mono2 C 0 1, mono2 C 1 0} : Set A) := by
      rw [hmaxA_eq, Set.pair_comm]
    exact (IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair hmaxA').2.1
  have hdiscr_A_ne0 : Algebra.discr A b_A ≠ 0 := by
    rw [hdiscr_A]
    exact mul_ne_zero (mul_ne_zero huA_unit.ne_zero (by
      have : mono2 C a_exp 0 = mono2 C 1 0 ^ a_exp := by simp [mono2]
      rw [this]; exact pow_ne_zero a_exp hx_pr.ne_zero)) (by
      have : mono2 C 0 c_exp = mono2 C 0 1 ^ c_exp := by simp [mono2]
      rw [this]; exact pow_ne_zero c_exp hy_pr.ne_zero)
  have hBhat_ic := bhat_integrally_closed_at_snc Y P htame hu_pr hv_pr eR heR_u heR_v B_hat ιB hι_compat
    b b_A hb_compat huA_unit a_exp c_exp hdiscr_A
  let K_A := FractionRing A
  obtain ⟨hdom_Q, hprop_Q⟩ :=
    local_factor_normal_domain_of_split (K_A := K_A) b_A hdiscr_A_ne0 hBhat_ic Q eSplit i₀
  let : Algebra A (Q i₀) :=
    ((Pi.evalRingHom Q i₀).comp (eSplit.toRingHom.comp (algebraMap A B_hat))).toAlgebra
  have : IsDomain (Q i₀) := hdom_Q
  obtain ⟨hQ_IC, hQ_fin, hQ_free, hfinrank_le, hdiscr_any_basis⟩ := hprop_Q
  have : IsIntegrallyClosed (Q i₀) := hQ_IC
  have : Module.Finite A (Q i₀) := hQ_fin
  have : Module.Free A (Q i₀) := hQ_free
  have htame_Q : ringChar C = 0 ∨ Module.finrank A (Q i₀) < ringChar C := by
    rcases htame with h0 | hlt
    · exact Or.inl h0
    · exact Or.inr (lt_of_le_of_lt hfinrank_le hlt)
  exact abhyankar_classify_of_discr_mono2 htame_Q huA_unit a_exp c_exp
    (fun b' P₀ _ hnot => hdiscr_any_basis b' P₀ (hdiscr_A.symm ▸ hnot))
open scoped Classical in
theorem normCover_classify_closedPt
    (Y : SmoothProjSurface C (K0Field C)) (Γ_Y : Finset Y.toProjModel.PrimeDiv)
    (htame : ringChar C = 0 ∨ Module.finrank (K0Field C) K < ringChar C)
    (hbranch_base : ∀ (P : Y.toProjModel.ClosedPt),
      letI : Algebra P.1 K := ((algebraMap (K0Field C) K).comp P.1.val.toRingHom).toAlgebra
      letI : Algebra P.1 (normAtPt (K := K) Y P) :=
        (RingHom.codRestrict (algebraMap P.1 K) (normAtPt (K := K) Y P)
          (fun a => isIntegral_algebraMap (x := a))).toAlgebra
      ∃ (u v : P.1) (b : Module.Basis (Fin (Module.finrank (K0Field C) K)) P.1 (normAtPt (K := K) Y P))
        (unit : (P.1)ˣ) (a c : ℕ),
        maximalIdeal P.1 = Ideal.span ({u, v} : Set P.1) ∧
        Algebra.discr P.1 b = (unit : P.1) * u ^ a * v ^ c ∧
        ((Γ_Y.filter fun D => P.onDiv D).card ≤ 1 → c = 0))
    (Q : (normCover (K := K) Y).ClosedPt) :
    ((Γ_Y.filter fun D => (normCoverMapPt (K := K) Y Q).onDiv D).card ≤ 1 → IsSmoothLocal2D Q.1) ∧
    (IsSmoothLocal2D Q.1 ∨
      ∃ n q : ℕ, 2 ≤ n ∧ 1 ≤ q ∧ q < n ∧ Nat.Coprime n q ∧
        Nonempty (AdicCompletion (maximalIdeal Q.1) Q.1 ≃+* CyclicQuotientRing C n q)) := by
  classical
  suffices hmain : ∀ (P : Y.toProjModel.ClosedPt), P = normCoverMapPt (K := K) Y Q →
      ((Γ_Y.filter fun D => P.onDiv D).card ≤ 1 → IsSmoothLocal2D Q.1) ∧
      (IsSmoothLocal2D Q.1 ∨
        ∃ n q : ℕ, 2 ≤ n ∧ 1 ≤ q ∧ q < n ∧ Nat.Coprime n q ∧
          Nonempty (AdicCompletion (maximalIdeal Q.1) Q.1 ≃+* CyclicQuotientRing C n q)) from
    hmain (normCoverMapPt (K := K) Y Q) rfl
  intro P hP_eq
  let B := normAtPt (K := K) Y P
  let : Algebra P.1 K := ((algebraMap (K0Field C) K).comp P.1.val.toRingHom).toAlgebra
  let : Algebra P.1 B :=
    (RingHom.codRestrict (algebraMap P.1 K) B (fun a => isIntegral_algebraMap (x := a))).toAlgebra
  have : IsSmoothLocal2D P.1 := Y.smooth_at P
  let d := Module.finrank (K0Field C) K
  obtain ⟨u, v, b, unit, a_exp, c_exp, hmax, hdiscr_P, hc_one⟩ := hbranch_base P
  have ⟨hu0, hu_pr, _, _, _⟩ := IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair hmax
  have hmax' : maximalIdeal P.1 = Ideal.span ({v, u} : Set P.1) := by rw [hmax, Set.pair_comm]
  have ⟨hv0, hv_pr, _, _, _⟩ := IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair hmax'

  let A := PowerSeries (PowerSeries C)
  have hres_P : Function.Surjective (algebraMap C (ResidueField P.1)) := fun q => by
    obtain ⟨r, rfl⟩ := residue_surjective q
    refine ⟨P.ev r, ?_⟩
    rw [← sub_eq_zero]
    change residue P.1 (algebraMap C P.1 (P.ev r)) - residue P.1 r = 0
    rw [← (residue P.1).map_sub, IsLocalRing.residue_eq_zero_iff]
    exact neg_mem_iff.mp (by simpa using P.sub_ev_mem_maximalIdeal r)
  obtain ⟨eR, heR_u, heR_v, _⟩ := adicCompletion_equiv_powerSeries2 hres_P hmax

  let I_B : Ideal B := (maximalIdeal P.1).map (algebraMap P.1 B)
  let B_hat := AdicCompletion I_B B
  obtain ⟨alg_Rhat, hφ_of, b_hat, hb_hat_apply, hdiscr_hat⟩ := adicCompletion_basis_of_free (maximalIdeal P.1) b
  let : Algebra (AdicCompletion (maximalIdeal P.1) P.1) B_hat := alg_Rhat
  let : Algebra A B_hat := ((algebraMap (AdicCompletion (maximalIdeal P.1) P.1) B_hat).comp eR.symm.toRingHom).toAlgebra
  obtain ⟨b_A, hb_A_eq, hdiscr_A_raw⟩ := alg_basis_transport_ringEquiv eR b_hat
  have hb_A_apply : ∀ i : Fin d, b_A i = AdicCompletion.of I_B B (b i) := fun i =>
    (hb_A_eq i).trans (hb_hat_apply i)
  have hdiscr_A : Algebra.discr A b_A =
      (eR (AdicCompletion.of (maximalIdeal P.1) P.1 unit)) * mono2 C a_exp 0 * mono2 C 0 c_exp := by
    let φ_PA : P.1 →+* A := eR.toRingHom.comp (algebraMap P.1 (AdicCompletion (maximalIdeal P.1) P.1))
    have hφ_PA : ∀ r : P.1, eR (AdicCompletion.of (maximalIdeal P.1) P.1 r) = φ_PA r := fun _ => rfl
    rw [hdiscr_A_raw, hdiscr_hat, hdiscr_P, hφ_PA, φ_PA.map_mul, φ_PA.map_mul, φ_PA.map_pow, φ_PA.map_pow,
      ← hφ_PA, ← hφ_PA, ← hφ_PA, heR_u, heR_v]
    have hpow_x : mono2 C 1 0 ^ a_exp = mono2 C a_exp 0 := by simp [mono2]
    have hpow_y : mono2 C 0 1 ^ c_exp = mono2 C 0 c_exp := by simp [mono2]
    rw [hpow_x, hpow_y]
  have huA_unit : IsUnit (eR (AdicCompletion.of (maximalIdeal P.1) P.1 unit)) :=
    (unit.isUnit.map (algebraMap P.1 (AdicCompletion (maximalIdeal P.1) P.1))).map eR.toRingHom

  have hsplit := adicCompletion_normAtPt_split (K := K) Y P
  let : Fintype { M : Ideal B // M.IsMaximal } := hsplit.1.fintype
  obtain ⟨eSplit⟩ := hsplit.2
  let Qhat : { M : Ideal B // M.IsMaximal } → Type _ := fun M =>
    letI : M.1.IsPrime := M.2.isPrime
    AdicCompletion (maximalIdeal (locSubalgebra B M.1)) (locSubalgebra B M.1)
  have : IsNoetherianRing B := by
    have : Module.Finite P.1 B := normAtPt_finite Y P
    exact isNoetherian_of_tower P.1 (inferInstance : IsNoetherian P.1 B)
  have : ∀ M : { M : Ideal B // M.IsMaximal }, Nontrivial (Qhat M) := fun M => by
    have : M.1.IsMaximal := M.2
    have : IsNoetherianRing (locSubalgebra B M.1) := locSubalgebra_isNoetherianRing B M.1
    have : IsLocalRing (Qhat M) := inferInstance
    exact inferInstance
  obtain ⟨hle_B, hMQ_max, hQ_loc⟩ := hP_eq.symm ▸ normCover_closedPt_eq_locSubalgebra_normAtPt Y Q
  let M_Q : { M : Ideal B // M.IsMaximal } :=
    ⟨(maximalIdeal Q.1).comap (Subalgebra.inclusion hle_B).toRingHom, hMQ_max⟩
  have hQ_eq_Qhat : Nonempty (AdicCompletion (maximalIdeal Q.1) Q.1 ≃+* Qhat M_Q) := by
    have : M_Q.1.IsPrime := M_Q.2.isPrime
    have htrans : ∀ (R₁ R₂ : Subalgebra C K) [IsLocalRing R₁] [IsLocalRing R₂],
        R₁ = R₂ → Nonempty (AdicCompletion (maximalIdeal R₁) R₁ ≃+* AdicCompletion (maximalIdeal R₂) R₂) := by
      intro R₁ R₂ _ _ h; subst h; exact ⟨RingEquiv.refl _⟩
    exact htrans Q.1 (locSubalgebra B M_Q.1) hQ_loc
  have hMQ_noeth : IsNoetherianRing (locSubalgebra B M_Q.1) := by
    have : M_Q.1.IsMaximal := M_Q.2
    exact locSubalgebra_isNoetherianRing B M_Q.1
  have : IsLocalRing (Qhat M_Q) := by
    have : M_Q.1.IsPrime := M_Q.2.isPrime
    have : IsNoetherianRing (locSubalgebra B M_Q.1) := hMQ_noeth
    exact inferInstance
  have hQ_noeth : IsNoetherianRing Q.1 := by
    have htrans : ∀ (R₁ R₂ : Subalgebra C K), R₁ = R₂ → IsNoetherianRing R₂ → IsNoetherianRing R₁ := by
      intro R₁ R₂ h; subst h; exact id
    exact htrans Q.1 (locSubalgebra B M_Q.1) hQ_loc hMQ_noeth
  have hsmooth_of_equiv : Nonempty (Qhat M_Q ≃+* A) → IsSmoothLocal2D Q.1 := fun ⟨eSm⟩ => by
    obtain ⟨eQ⟩ := hQ_eq_Qhat
    have hhat_sm : IsSmoothLocal2D (AdicCompletion (maximalIdeal Q.1) Q.1) :=
      IsSmoothLocal2D.of_ringEquiv (eQ.trans eSm).symm
    exact isSmoothLocal2D_of_adicCompletion hhat_sm
  obtain ⟨h1_cls, h2_cls⟩ := classify_factor_of_snc_split Y P htame hu_pr hv_pr eR heR_u heR_v
    B_hat (algebraMap B B_hat)
    (fun r => by
      change AdicCompletion.of I_B B (algebraMap P.1 B r) =
        algebraMap (AdicCompletion (maximalIdeal P.1) P.1) B_hat
          (eR.symm (eR (AdicCompletion.of (maximalIdeal P.1) P.1 r)))
      rw [RingEquiv.symm_apply_apply, hφ_of])
    b b_A hb_A_apply huA_unit a_exp c_exp hdiscr_A Qhat eSplit M_Q
  constructor
  · intro hle1
    exact hsmooth_of_equiv (h1_cls (hc_one hle1))
  · rcases h2_cls with hSm | ⟨n, q, hn2, hq1, hq_lt, hcop, ⟨eCyc⟩⟩
    · exact Or.inl (hsmooth_of_equiv hSm)
    · obtain ⟨eQ⟩ := hQ_eq_Qhat
      exact Or.inr ⟨n, q, hn2, hq1, hq_lt, hcop, ⟨eQ.trans eCyc⟩⟩
end CompletionNormalityAtSNC
section SingularityClassification
variable {C K : Type*} [Field C] [IsAlgClosed C] [Field K] [Algebra C K]
variable [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
variable [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K]
open scoped Classical in
private lemma finite_double_pts (Y : SmoothProjSurface C (K0Field C))
    (Γ_Y : Finset Y.toProjModel.PrimeDiv) :
    Set.Finite { P : Y.toProjModel.ClosedPt | 2 ≤ (Γ_Y.filter fun D => P.onDiv D).card } := by
  classical
  let pairs : Finset (Y.toProjModel.PrimeDiv × Y.toProjModel.PrimeDiv) :=
    (Γ_Y ×ˢ Γ_Y).filter fun p => p.1 ≠ p.2
  have hsub : { P : Y.toProjModel.ClosedPt | 2 ≤ (Γ_Y.filter fun D => P.onDiv D).card } ⊆
      ⋃ p ∈ (pairs : Set (Y.toProjModel.PrimeDiv × Y.toProjModel.PrimeDiv)),
        { P : Y.toProjModel.ClosedPt | P.onDiv p.1 ∧ P.onDiv p.2 } := by
    intro P hP
    have hgt : 1 < (Γ_Y.filter fun D => P.onDiv D).card := by
      have : 2 ≤ (Γ_Y.filter fun D => P.onDiv D).card := hP; omega
    obtain ⟨D₁, hD₁, D₂, hD₂, hne⟩ := Finset.one_lt_card.mp hgt
    obtain ⟨hD₁Γ, hD₁P⟩ := Finset.mem_filter.mp hD₁
    obtain ⟨hD₂Γ, hD₂P⟩ := Finset.mem_filter.mp hD₂
    exact Set.mem_biUnion (x := (D₁, D₂)) (Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hD₁Γ, hD₂Γ⟩, hne⟩)) ⟨hD₁P, hD₂P⟩
  refine Set.Finite.subset (Set.Finite.biUnion pairs.finite_toSet fun p hp => ?_) hsub
  exact finite_common_closedPt Y (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
theorem exists_snc_base_with_cyclic_quotient_cover
    (htame : ringChar C = 0 ∨ Module.finrank (K0Field C) K < ringChar C) :
    ∃ (Y : SmoothProjSurface C (K0Field C))
      (_hdom : Dominates Y.toProjModel (P1xP1 C).toProjModel),
      (∀ Q : (normCover (K := K) Y).ClosedPt,
        IsSmoothLocal2D Q.1 ∨
          ∃ n q : ℕ, 2 ≤ n ∧ 1 ≤ q ∧ q < n ∧ Nat.Coprime n q ∧
            Nonempty (AdicCompletion (maximalIdeal Q.1) Q.1 ≃+* CyclicQuotientRing C n q)) ∧
      Set.Finite { Q : (normCover (K := K) Y).ClosedPt | ¬ IsSmoothLocal2D Q.1 } := by
  classical
  obtain ⟨Y, hdom, Γ_Y, _hsnc, hbranch_base⟩ := exists_snc_branch_base (C := C) (K := K)
  refine ⟨Y, hdom, fun Q => (normCover_classify_closedPt Y Γ_Y htame hbranch_base Q).2, ?_⟩
  let S_bad : Set Y.toProjModel.ClosedPt :=
    { P : Y.toProjModel.ClosedPt | 2 ≤ (Γ_Y.filter fun D => P.onDiv D).card }
  have hS_fin : S_bad.Finite := finite_double_pts Y Γ_Y
  have hsub : { Q : (normCover (K := K) Y).ClosedPt | ¬ IsSmoothLocal2D Q.1 } ⊆
      ⋃ P ∈ S_bad, { Q : (normCover (K := K) Y).ClosedPt | normCoverMapPt (K := K) Y Q = P } := by
    intro Q hQ_nsm
    refine Set.mem_biUnion ?_ rfl
    change 2 ≤ (Γ_Y.filter fun D => (normCoverMapPt (K := K) Y Q).onDiv D).card
    by_contra hlt
    exact hQ_nsm ((normCover_classify_closedPt Y Γ_Y htame hbranch_base Q).1 (by omega))
  exact Set.Finite.subset (Set.Finite.biUnion hS_fin fun P _ => normCover_fiber_finite (K := K) Y P) hsub
end SingularityClassification
end SurfaceSing7000
end

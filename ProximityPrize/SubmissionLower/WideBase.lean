import ProximityPrize.SubmissionLower.Iris7112
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Polynomial.FieldDivision
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false

section
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1100000
set_option autoImplicit false

namespace Koala29.Vertical
open Polynomial
open scoped Polynomial Classical

variable {K : Type*} [Field K] {L T den : (Polynomial K)} {d w j : ℕ}

/-- Divide in one variable and use the exact top degree on the first factor. -/
private lemma tight_split {u v N : ℕ} {A B P : (Polynomial K)} (ha : A ≠ 0)
    (hc : IsCoprime A B) (hu : A.natDegree = u) (hv : B.natDegree ≤ v)
    (hm : u + v ≤ N) (hp : P.natDegree ≤ N) :
    ∃ U V : (Polynomial K), U.natDegree + u ≤ N ∧ V.natDegree + v ≤ N ∧ P = A*U+B*V := by
  obtain ⟨a,b,hab⟩ := hc
  let V := (P*b) % A
  let U := P*a + B * ((P*b)/A)
  have heq : P = A*U+B*V := by
    dsimp only [U,V]
    linear_combination -P * hab - B * (EuclideanDomain.mod_add_div (P*b) A)
  have hV : V.natDegree ≤ u := by
    rw [←hu]
    exact natDegree_le_natDegree (Polynomial.degree_mod_lt (P*b) ha).le
  refine ⟨U,V,?_,by omega,heq⟩
  by_cases hU : U = 0
  · rw [hU,natDegree_zero]; omega
  have hprod : (B*V).natDegree ≤ N :=
    natDegree_mul_le.trans ((Nat.add_le_add hv hV).trans (by omega))
  have hA : (A*U).natDegree ≤ N := by
    rw [show A*U = P - B*V by linear_combination -heq]
    exact natDegree_sub_le _ _ |>.trans (max_le hp hprod)
  rw [natDegree_mul ha hU,hu] at hA
  omega

private lemma projection_split (hl : L≠0) (ht : T≠0) (hc : IsCoprime L T)
    (hl4 : L.natDegree ≤ 4) (ht5 : T.natDegree ≤ 5)
    (hu : L.natDegree = 4 ∨ T.natDegree = 5) (hd : w+1+4 ≤ d)
    {P : (Polynomial K)} (hp : P.natDegree ≤ d+4*(w+1)) :
    ∃ U V : (Polynomial K), U.natDegree ≤ d+4*w ∧ V.natDegree ≤ d-1+4*w ∧ P = L*U+T*V := by
  rcases hu with h|h
  · obtain ⟨U,V,h₁,h₂,h₃⟩ := tight_split hl hc h ht5 (by omega) hp
    exact ⟨U,V,by omega,by omega,h₃⟩
  obtain ⟨V,U,h₁,h₂,h₃⟩ := tight_split ht hc.symm h hl4 (by omega) hp
  exact ⟨U,V,by omega,by omega,h₃.trans (add_comm ..)⟩

/-- The Y-polynomials at any fixed vertical level include the whole degree
interval. The statement permits applying a linear map before taking the span. -/
theorem projection_mem {V : Type*} [AddCommGroup V] [Module K V]
    (hl : L≠0) (ht : T≠0) (hc : IsCoprime L T)
    (hl4 : L.natDegree ≤ 4) (ht5 : T.natDegree ≤ 5)
    (hu : L.natDegree = 4 ∨ T.natDegree = 5) (hd : w+4 ≤ d)
    (q : (Polynomial K) →ₗ[K] V) (S : Submodule K V)
    (hgen : ∀ m n : ℕ, n ≤ w → m+n ≤ d → q (Polynomial.X^m*T^n*L^(w-n)) ∈ S)
    (P : (Polynomial K)) (hp : P.natDegree ≤ d+4*w) : q P ∈ S := by
  induction w generalizing d q P with
  | zero =>
    rw [P.as_sum_range_C_mul_X_pow]
    rw [map_sum]
    refine Submodule.sum_mem _ fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    have hx : q (Polynomial.X^i) ∈ S := by simpa using hgen i 0 le_rfl (by omega)
    rw [C_mul',map_smul]
    exact S.smul_mem _ hx
  | succ w ih =>
    obtain ⟨U,V,hU,hV,rfl⟩ := projection_split hl ht hc hl4 ht5 hu hd hp
    rw [map_add]
    apply S.add_mem
    · apply ih (d:=d) (by omega) (q.comp (Algebra.lmul K (Polynomial K) L)) _ U hU
      intro m n hn hmn
      change q (L * (Polynomial.X^m*T^n*L^(w-n))) ∈ S
      have h := hgen m n (by omega) hmn
      rwa [show w+1-n=w-n+1 by omega,pow_succ,←mul_assoc,
        mul_comm _ L] at h
    · apply ih (d:=d-1) (by omega) (q.comp (Algebra.lmul K (Polynomial K) T)) _ V hV
      intro m n hn hmn
      change q (T * (Polynomial.X^m*T^n*L^(w-n))) ∈ S
      have h := hgen m (n+1) (by omega) (by omega)
      rw [show w+1-(n+1)=w-n by omega,pow_succ] at h
      convert h using 2
      ring

/-- At vertical level w we attain the entire degree bound. -/
theorem projection_span (hl : L ≠ 0) (ht : T ≠ 0) (hc : IsCoprime L T)
    (hl4 : L.natDegree ≤ 4) (ht5 : T.natDegree ≤ 5)
    (hu : L.natDegree = 4 ∨ T.natDegree = 5) (hd : w+4 ≤ d) :
    Submodule.span K {P : (Polynomial K) | ∃ m n : ℕ, n ≤ w ∧ m+n ≤ d ∧ P = Polynomial.X^m*T^n*L^(w-n)} =
      degreeLE K (↑(d+4*w) : WithBot ℕ) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨m,n,hn,hmn,rfl⟩
    apply mem_degreeLE.mpr
    apply natDegree_le_iff_degree_le.mp
    refine natDegree_mul_le.trans ?_
    have h₁ := natDegree_mul_le (p := (Polynomial.X:(Polynomial K))^m) (q := T^n)
    rw [natDegree_pow,natDegree_pow,natDegree_X,mul_one] at h₁
    rw [natDegree_pow]
    have h₂ := Nat.mul_le_mul_left n ht5
    have h₃ := Nat.mul_le_mul_left (w-n) hl4
    omega
  · intro P hp
    apply projection_mem hl ht hc hl4 ht5 hu hd (LinearMap.id : (Polynomial K) →ₗ[K] (Polynomial K)) _ _ P
    · exact natDegree_le_iff_degree_le.mpr (mem_degreeLE.mp hp)
    · exact fun m n hn hmn => Submodule.subset_span ⟨m,n,hn,hmn,rfl⟩

/-- Select exactly the desired number of original indices. -/
private lemma select_indices {ι V : Type*} [AddCommGroup V] [Module K V]
    (A : Finset ι) (f : ι → V) {n : ℕ}
    (hr : n ≤ Module.finrank K (Submodule.span K (Set.range fun z : A => f z.val))) :
    ∃ I : Finset ι, I.card = n ∧ I ⊆ A ∧ LinearIndependent K (fun z : I => f z.val) := by
  obtain ⟨κ,a,ha,he,hli⟩ := exists_linearIndependent' K (fun z : A => f z.val)
  letI : Finite κ := Finite.of_injective _ ha
  letI : Fintype κ := Fintype.ofFinite _
  rw [←he,finrank_span_eq_card hli] at hr
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n) ≤ Fintype.card κ by simpa using hr)
  let g : Fin n ↪ ι :=
    ⟨fun i => (a (e i)).val,Subtype.val_injective.comp (ha.comp e.injective)⟩
  let I := Finset.univ.map g
  have hx : ∀ z : I, ∃ i : Fin n, g i = z.val := by
    intro z
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp z.property
    exact ⟨i,hi⟩
  choose b hb using hx
  have hinj : Function.Injective b := by
    intro i j hij
    exact Subtype.ext ((hb i).symm.trans ((congrArg g hij).trans (hb j)))
  refine ⟨I,by simp [I],?_,?_⟩
  · intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hz
    exact (a (e i)).property
  · have h := (hli.comp e e.injective).comp b hinj
    change LinearIndependent K (fun z : I => f (g (b z))) at h
    simpa only [hb] using h

theorem projection_independent (hl : L≠0) (ht : T≠0) (hc : IsCoprime L T)
    (hl4 : L.natDegree ≤ 4) (ht5 : T.natDegree ≤ 5)
    (hu : L.natDegree = 4 ∨ T.natDegree = 5) (hd : w+4 ≤ d)
    (hden : 3 ≤ den.natDegree) :
    ∃ I : Finset (ℕ × ℕ), I.card = min (3*j) (d+4*w+1) ∧
      (∀ z ∈ I, z.2 ≤ w ∧ z.1+z.2 ≤ d) ∧
      LinearIndependent K (fun z : I => Ideal.Quotient.mk (Ideal.span {den^j})
        (Polynomial.X^z.val.1*T^z.val.2*L^(w-z.val.2))) := by
  let n := min (3*j) (d+4*w+1)
  let J := Ideal.span ({den^j} : Set (Polynomial K))
  let q : (Polynomial K) →ₗ[K] ((Polynomial K) ⧸ J) := (Ideal.Quotient.mkₐ K J).toLinearMap
  let f := fun z : ℕ × ℕ => q (Polynomial.X^z.1*T^z.2*L^(w-z.2))
  let A := ((Finset.range (d+1)).product (Finset.range (w+1))).filter
    (fun z => z.1+z.2 ≤ d)
  have hA (z : ℕ × ℕ) : z ∈ A ↔ z.2 ≤ w ∧ z.1+z.2 ≤ d := by
    constructor
    · intro hz
      obtain ⟨hzl,hzg⟩ := Finset.mem_filter.mp hz
      have hzr := Finset.mem_range.mp (Finset.mem_product.mp hzl).2
      exact ⟨Nat.le_of_lt_succ hzr,hzg⟩
    · rintro ⟨ht,h⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩,h⟩
  let S := Submodule.span K (Set.range fun z : A => f z.val)
  have hgen : ∀ m t : ℕ, t ≤ w → m+t ≤ d → q (Polynomial.X^m*T^t*L^(w-t)) ∈ S := by
    intro m t ht hm
    exact Submodule.subset_span ⟨⟨(m,t),(hA _).mpr ⟨ht,hm⟩⟩,rfl⟩
  have hmem : ∀ p : degreeLT K n, q p.val ∈ S := by
    intro p
    apply projection_mem hl ht hc hl4 ht5 hu hd q S hgen
    by_cases hp : p.val = 0
    · rw [hp,natDegree_zero]; omega
    have hu := (natDegree_lt_iff_degree_lt hp).mpr (mem_degreeLT.mp p.property)
    unfold n at hu
    omega
  let φ : degreeLT K n →ₗ[K] S := (q.comp (degreeLT K n).subtype).codRestrict S hmem
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro P hP
    apply Subtype.ext
    change P.val = 0
    by_contra hne
    have hv : Ideal.Quotient.mk J P.val = 0 := congrArg Subtype.val hP
    have hdvd : den^j ∣ P.val := Ideal.mem_span_singleton.mp
      ((Ideal.Quotient.eq_zero_iff_mem).mp hv)
    have he := natDegree_le_of_dvd hdvd hne
    rw [natDegree_pow] at he
    have hm := Nat.mul_le_mul_left j hden
    rw [Nat.mul_comm j 3] at hm
    have hp := (natDegree_lt_iff_degree_lt hne).mpr (mem_degreeLT.mp P.property)
    unfold n at hp
    omega
  haveI : FiniteDimensional K S := Module.Finite.span_of_finite K (Set.finite_range _)
  have hr := LinearMap.finrank_le_finrank_of_injective hinj
  rw [(degreeLTEquiv K n).finrank_eq, Module.finrank_pi_fintype] at hr
  have hn : n ≤ Module.finrank K S := by simpa using hr
  obtain ⟨I,hI,hsub,hind⟩ := select_indices A f hn
  exact ⟨I,hI,fun z hz => (hA z).mp (hsub hz),hind⟩

end Koala29.Vertical
end

section
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1200000
set_option Elab.async false
noncomputable section
namespace Koala29.Vertical

section
open Polynomial IsLocalization
open scoped nonZeroDivisors Polynomial

private theorem coprime_of_common_degree_zero {R K : Type*} [CommRing R] [IsDomain R]
    [NormalizedGCDMonoid R] [Field K] [Algebra R K] [IsFractionRing R K] {L T : (Polynomial R)}
    (hl : L ≠ 0) (hcop : ∀ D, D ∣ L → D ∣ T → D.natDegree = 0) :
    IsCoprime (L.map (algebraMap R K)) (T.map (algebraMap R K)) := by
  have inj := IsFractionRing.injective R K
  apply IsRelPrime.isCoprime
  intro p hp hq
  have hp₀ : p ≠ 0 := by
    intro hz
    rw [hz,zero_dvd_iff] at hp
    apply hl
    apply Polynomial.map_injective _ inj
    rw [Polynomial.map_zero]
    exact hp
  let q := integerNormalization R⁰ p
  obtain ⟨c,hc,(he : q.map _ = _)⟩ := integerNormalization_spec R⁰ p
  rw [Algebra.smul_def,Polynomial.algebraMap_apply] at he
  have hc₀ : algebraMap R K c ≠ 0 := by
    intro h
    exact nonZeroDivisors.ne_zero hc (inj (h.trans (map_zero _).symm))
  have hc₁ : IsUnit (C (algebraMap R K c)) := (isUnit_iff_ne_zero.mpr hc₀).map _
  have hd : q.primPart.map (algebraMap R K) ∣ p := by
    apply hc₁.dvd_mul_left.mp
    rw [← he]
    conv_rhs => rw [q.eq_C_content_mul_primPart,Polynomial.map_mul]
    exact dvd_mul_left _ _
  have hq₀ := hcop _ ((q.isPrimitive_primPart.dvd_iff_fraction_map_dvd_fraction_map K).mpr
      (hd.trans hp)) ((q.isPrimitive_primPart.dvd_iff_fraction_map_dvd_fraction_map K).mpr
      (hd.trans hq))
  rw [natDegree_primPart] at hq₀
  apply Polynomial.isUnit_or_eq_zero_of_isUnit_integerNormalization_primPart (R:=R) hp₀
  change IsUnit q.primPart
  rw [eq_C_of_natDegree_eq_zero hq₀]
  exact isUnit_primPart_C _
end

open MvPolynomial
private def seedSum {Ω : Type*} [Field Ω] {A B : ℕ} (f : Fin A → Fin B → Ω) :
    MvPolynomial (Fin 2) Ω :=
  ∑ a, ∑ b, C (f a b) * (MvPolynomial.X 0 ^ a.val * MvPolynomial.X 1 ^ b.val)

private theorem seedSum_zero {Ω : Type*} [Field Ω] {A B : ℕ} (f : Fin A → Fin B → Ω)
    (h : seedSum f = 0) : ∀ a b, f a b = 0 := by
  classical
  let M (a : Fin A) (b : Fin B) : Fin 2 →₀ ℕ :=
    Finsupp.single 0 a.val + Finsupp.single 1 b.val
  intro a b
  have hi (u : Fin A) (v : Fin B) : M u v = M a b ↔ u = a ∧ v = b := by
    constructor
    · intro he
      have h₀ := DFunLike.congr_fun he 0
      have h₁ := DFunLike.congr_fun he 1
      simp [M,Finsupp.single_apply] at h₀ h₁
      exact ⟨Fin.ext h₀,Fin.ext h₁⟩
    · rintro ⟨rfl,rfl⟩
      rfl
  have hc := congrArg (fun (P : MvPolynomial (Fin 2) Ω) => P.coeff (M a b)) h
  simp only [seedSum, coeff_sum,coeff_C_mul,X_pow_eq_monomial,monomial_mul,one_mul,
    coeff_monomial] at hc
  change (∑ u, ∑ v, f u v * if M u v = M a b then 1 else 0) = 0 at hc
  simpa [hi,ite_and] using hc

private theorem image_seedSum {Ω K : Type*} [Field Ω] [Field K] {A B : ℕ}
    (κ : MvPolynomial (Fin 2) Ω →+* K)
    (L T : MvPolynomial (Fin 3) Ω) (f : Fin A → Fin B → Ω) (m n w : ℕ) :
    let ρ := (Polynomial.mapRingHom κ).comp (MvPolynomial.finSuccEquiv Ω 2).toRingHom
    ρ (∑ a, ∑ b, C (f a b) *
      (MvPolynomial.X 0 ^ m * T ^ n * MvPolynomial.X 1 ^ a.val * MvPolynomial.X 2 ^ b.val * L ^ (w-n))) =
      κ (seedSum f) • (Polynomial.X ^ m * ρ T ^ n * ρ L ^ (w-n)) := by
  intro ρ
  have h₀ : ρ (MvPolynomial.X 0) = Polynomial.X := by
    change ((MvPolynomial.finSuccEquiv Ω 2 (MvPolynomial.X 0)).map κ) = _
    rw [finSuccEquiv_X_zero,Polynomial.map_X]
  have h₁ (i : Fin 2) : ρ (MvPolynomial.X i.succ) = Polynomial.C (κ (MvPolynomial.X i)) := by
    change ((MvPolynomial.finSuccEquiv Ω 2 (MvPolynomial.X i.succ)).map κ) = _
    rw [finSuccEquiv_X_succ,Polynomial.map_C]
  have hc (c : Ω) : ρ (C c) = Polynomial.C (κ (C c)) := by
    change ((MvPolynomial.finSuccEquiv Ω 2 (C c)).map κ) = _
    rw [finSuccEquiv_apply, eval₂Hom_C, RingHom.comp_apply, Polynomial.map_C]
  rw [Polynomial.smul_eq_C_mul]
  simp only [seedSum,map_sum,Finset.sum_mul,map_mul,map_pow,hc,h₀]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl,
      show (2 : Fin 3) = (1 : Fin 2).succ from rfl,h₁,h₁]
  ring

section
open scoped Polynomial
private theorem quotient_coefficients {K ι : Type*} [Field K] [Fintype ι]
    {M : ι → (Polynomial K)} {q : (Polynomial K)}
    (hi : LinearIndependent K (fun i => Ideal.Quotient.mk (Ideal.span {q}) (M i)))
    (f : ι → K) (hd : q ∣ ∑ i, f i • M i) : ∀ i, f i = 0 := by
  apply Fintype.linearIndependent_iff.mp hi
  have hz : Ideal.Quotient.mkₐ K (Ideal.span {q}) (∑ i, f i • M i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hd)
  simpa only [map_sum,map_smul,Ideal.Quotient.mkₐ_eq_mk] using hz
end
theorem lift_independent {Ω : Type*} [Field Ω] {L T den : MvPolynomial (Fin 3) Ω}
    {d w j : ℕ} (hl : L ≠ 0) (ht : T ≠ 0)
    (hcop : ∀ D, D ∣ L → D ∣ T → degreeOf 0 D = 0)
    (hl4 : degreeOf 0 L ≤ 4) (ht5 : degreeOf 0 T ≤ 5)
    (hu : degreeOf 0 L = 4 ∨ degreeOf 0 T = 5) (hd : w+4 ≤ d)
    (hden : 3 ≤ degreeOf 0 den) :
    ∃ I : Fin (min (3*j) (d+4*w+1)) → ℕ × ℕ,
      (∀ i, (I i).2 ≤ w ∧ (I i).1 + (I i).2 ≤ d) ∧
      ∀ A B : ℕ, ∀ f : Fin (min (3*j) (d+4*w+1)) → Fin A → Fin B → Ω,
        den^j ∣ ∑ i, ∑ a, ∑ b, C (f i a b) *
          (MvPolynomial.X 0 ^ (I i).1 * T ^ (I i).2 * MvPolynomial.X 1 ^ a.val * MvPolynomial.X 2 ^ b.val * L ^ (w-(I i).2)) →
        ∀ i a b, f i a b = 0 := by
  classical
  let R := MvPolynomial (Fin 2) Ω
  let K := FractionRing R
  let κ := algebraMap R K
  have inj : Function.Injective κ := IsFractionRing.injective _ _
  let E := MvPolynomial.finSuccEquiv Ω 2
  let ρ := (Polynomial.mapRingHom κ).comp E.toRingHom
  have deg (P : MvPolynomial (Fin 3) Ω) : (ρ P).natDegree = degreeOf 0 P := by
    change ((E P).map κ).natDegree = _
    rw [Polynomial.natDegree_map_eq_of_injective inj]
    exact MvPolynomial.natDegree_finSuccEquiv P
  have nonzero (P : MvPolynomial (Fin 3) Ω) (hp : P ≠ 0) : ρ P ≠ 0 := by
    intro h
    apply hp
    apply E.injective
    apply Polynomial.map_injective κ inj
    change ρ P = ρ 0
    rw [map_zero,h]
  have hc : IsCoprime (ρ L) (ρ T) := by
    letI : NormalizedGCDMonoid R := Classical.choice inferInstance
    apply coprime_of_common_degree_zero (show E L ≠ 0 from (map_ne_zero_iff _ E.injective).mpr hl)
    intro D hL hT
    have hd (P : MvPolynomial (Fin 3) Ω) (h : D ∣ E P) : E.symm D ∣ P := by
      simpa using map_dvd E.symm h
    have h := hcop _ (hd L hL) (hd T hT)
    rw [← MvPolynomial.natDegree_finSuccEquiv] at h
    exact (congrArg Polynomial.natDegree (E.apply_symm_apply D)).symm.trans h
  obtain ⟨S,hS,hb,hi⟩ :=
    projection_independent (K:=K) (L:=ρ L) (T:=ρ T) (d:=d) (w:=w) (j:=j) (den:=ρ den)
      (nonzero L hl) (nonzero T ht) hc
      (by rw [deg]; exact hl4) (by rw [deg]; exact ht5)
      (by rw [deg,deg]; exact hu) hd (by rw [deg]; exact hden)
  let e := (Finset.equivFinOfCardEq hS).symm
  let I := fun i => (e i).val
  refine ⟨I,fun i => hb _ (e i).property,?_⟩
  intro A B f hf
  have hf' := map_dvd ρ hf
  rw [map_pow,map_sum] at hf'
  have hrel : ρ den ^ j ∣ ∑ i, κ (seedSum (f i)) •
      (Polynomial.X ^ (I i).1 * ρ T ^ (I i).2 * ρ L ^ (w-(I i).2)) := by
    convert hf' using 1
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (image_seedSum κ L T (f i) _ _ _).symm
  have hzero := quotient_coefficients (hi.comp e e.injective) _ hrel
  intro i
  exact seedSum_zero _ (inj ((hzero i).trans (map_zero κ).symm))

end Koala29.Vertical
end

end

section
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open MvPolynomial
open scoped Classical

/-- A rational presentation over the three base coordinates must retain the full
plane width. Cancelling a common divisor cannot decrease that width. -/
private theorem free_core_of_width {k E : Type} [Field k] [Field E]
    (b : Fin 3 → Fin 5) (hb : Function.Injective b) (hzero : b 0 = 0)
    (hskip : ∀ i, b i ≠ 1 ∧ b i ≠ 2)
    (p : MvPolynomial (Fin 5) k →+* E)
    (hbase : ∀ A : MvPolynomial (Fin 3) k, A ≠ 0 → p (rename b A) ≠ 0)
    (hwidth : ∀ Q, degreeOf 2 Q = 0 → Q ≠ 0 → p Q = 0 →
      5 ≤ Q.support.sup (fun m => m 0 + m 1 + m 2))
    {L T : MvPolynomial (Fin 3) k}
    (hL : L ≠ 0)
    (hr : p (rename b L) * p (MvPolynomial.X 1) = p (rename b T))
    (hl : degreeOf 0 L ≤ 4) (ht : degreeOf 0 T ≤ 5) :
    T ≠ 0 ∧ (∀ D, D ∣ L → D ∣ T → degreeOf 0 D = 0) ∧
      (degreeOf 0 L = 4 ∨ degreeOf 0 T = 5) := by
  have missing (A : MvPolynomial (Fin 3) k) (j : Fin 5) (hj : j = 1 ∨ j = 2) :
      degreeOf j (rename b A) = 0 := by
    by_contra hn
    obtain ⟨i,_,hi⟩ := mem_vars_rename b A (mem_vars_iff_degreeOf_ne_zero.mpr hn)
    rcases hj with rfl | rfl
    · exact (hskip i).1 hi
    exact (hskip i).2 hi
  have d₀ (A : MvPolynomial (Fin 3) k) :
      degreeOf 0 (rename b A) = degreeOf 0 A :=
    hzero ▸ degreeOf_rename_of_injective (p:=A) hb 0
  have d₁ (A : MvPolynomial (Fin 3) k) := missing A 1 (Or.inl rfl)
  have d₂ (A : MvPolynomial (Fin 3) k) := missing A 2 (Or.inr rfl)
  have lower (A B : MvPolynomial (Fin 3) k) (ha : A ≠ 0)
      (he : p (rename b A) * p (MvPolynomial.X 1) = p (rename b B)) :
      5 ≤ max (degreeOf 0 A + 1) (degreeOf 0 B) := by
    let U := rename b A * MvPolynomial.X 1
    have hA : rename b A ≠ 0 := (map_ne_zero_iff _ (rename_injective _ hb)).mpr ha
    have degree (j : Fin 5) :
        degreeOf j U = degreeOf j (rename b A) + (if j = 1 then 1 else 0) := by
      unfold U
      rw [degreeOf_mul_eq hA (X_ne_zero _),degreeOf_X]
    have hu₀ : degreeOf 0 U = degreeOf 0 A := by rw [degree,d₀,if_neg (by decide),add_zero]
    have hu₁ : degreeOf 1 U = 1 := by rw [degree,d₁,if_pos rfl,zero_add]
    have hu₂ : degreeOf 2 U = 0 := by rw [degree,d₂,if_neg (by decide)]
    have hn : U - rename b B ≠ 0 := by
      intro h
      rw [sub_eq_zero.mp h,d₁] at hu₁
      contradiction
    have hfree : degreeOf 2 (U - rename b B) = 0 := by
      apply Nat.eq_zero_of_le_zero
      exact (degreeOf_sub_le _ _ _).trans (max_le hu₂.le (d₂ B).le)
    have hz : p (U - rename b B) = 0 := by
      change p (rename b A * MvPolynomial.X 1 - rename b B) = 0
      rw [map_sub,map_mul,he,sub_self]
    refine (hwidth _ hfree hn hz).trans (Finset.sup_le ?_)
    intro m hm
    rcases Finset.mem_union.mp (MvPolynomial.support_sub _ _ _ hm) with hm | hm
    · have h₀ := (monomial_le_degreeOf 0 hm).trans hu₀.le
      have h₁ := (monomial_le_degreeOf 1 hm).trans hu₁.le
      have h₂ := (monomial_le_degreeOf 2 hm).trans hu₂.le
      exact le_max_of_le_left (by omega)
    have h₀ := (monomial_le_degreeOf 0 hm).trans (d₀ B).le
    have h₁ := (monomial_le_degreeOf 1 hm).trans (d₁ B).le
    have h₂ := (monomial_le_degreeOf 2 hm).trans (d₂ B).le
    exact le_max_of_le_right (by omega)
  have hT : T ≠ 0 := by
    intro h
    rw [h,map_zero,map_zero] at hr
    have hu := (mul_eq_zero.mp hr).resolve_left (hbase L hL)
    have hw := lower 1 0 one_ne_zero (by rw [hu,mul_zero,map_zero,map_zero])
    rw [degreeOf_one,degreeOf_zero] at hw
    omega
  refine ⟨hT,?_,?_⟩
  · rintro D ⟨A,rfl⟩ ⟨B,rfl⟩
    have hd := left_ne_zero_of_mul hL
    have ha := right_ne_zero_of_mul hL
    have hb' := right_ne_zero_of_mul hT
    simp only [map_mul,mul_assoc] at hr
    have hw := lower A B ha (mul_left_cancel₀ (hbase D hd) hr)
    rw [degreeOf_mul_eq hd ha] at hl
    rw [degreeOf_mul_eq hd hb'] at ht
    omega
  have hw := lower L T hL hr
  omega
end Iris71.Geo.Radial.Quintic
end
end

section
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
variable {P : Ideal R} {F : R} {H : Flow.Raw} {G : Root F}
  [Fact (Irreducible (plane F))] {L T den num : V₃} {d : ℕ}

/-- The two coefficients are coprime in the horizontal variable, and one
of them attains its full degree. Seed-only common factors are allowed. -/
theorem Data.free_core (g : Data F H G (planeA F) (planeB F) L T den num)
    (l : PlaneLaw P F d) (hx : planeX F = 5) (hy : planeY F = 1) :
    T ≠ 0 ∧ (∀ D, D ∣ L → D ∣ T → degreeOf 0 D = 0) ∧
      (degreeOf 0 L = 4 ∨ degreeOf 0 T = 5) := by
  refine free_core_of_width baseSlots base_inj rfl (by decide) (residue F) ?_ ?_
    g.lead ?_ (g.lead_bound 0) (g.top_bound 0)
  · intro A ha
    rw [residue_base]
    exact inject_ne ha
  · intro Q hfree hn hz
    change 5 ≤ planeX Q
    have hf := residue_dvd l.prime l.free (by omega : 0 < planeY F) hfree hz
    exact hx.ge.trans (Flow.width_dvd hf hn)
  · have he : residue F (MvPolynomial.X 1) = AdjoinRoot.root (plane F) := by
      change AdjoinRoot.mk (plane F) (plane (MvPolynomial.X 1)) = _
      rw [plane_X]
      rfl
    rw [residue_base,residue_base,he]
    exact g.root
end Iris71.Geo.Radial.Quintic
end
end
end

section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace JetVolume7111.Graph
open Polynomial Module Finset
open scoped Polynomial
section Filtration
variable {k R V : Type} [Field k] [CommRing R] [IsDomain R] [IsGCDMonoid R] [Algebra k R]
variable [AddCommGroup V] [Module k V] [Module.Finite k V]
local notation "F" => FractionRing R
local notation "ι" => algebraMap R F

theorem finish_partial_jet {h : ℕ} {P : R[X]} {D N : R}
    (hd : P.natDegree ≤ h) (hz : ∀ i < h+1, jet D N i P = 0) : P = 0 := by
  have hzero : taylor (ι N / ι D) (P.map ι) = 0 := by
    ext i
    rw [coeff_zero]
    by_cases hi : i < h+1
    · exact hz i hi
    apply coeff_eq_zero_of_natDegree_lt
    rw [natDegree_taylor]
    exact (natDegree_map_le.trans hd).trans_lt (by omega)
  exact (Polynomial.map_eq_zero_iff (IsFractionRing.injective R F)).mp
    ((taylor_eq_zero _ _).mp hzero)

/-- Summing the bounds for the successive kernels does not charge the
ambient system again. Only the dimension of its polynomial image enters. -/
theorem filtered_prefix {D N : R} (hD : D ≠ 0) (hc : IsRelPrime D N)
    (P : V →ₗ[k] R[X]) {h H : ℕ} (hh : h ≤ H) (hd : ∀ z, (P z).natDegree ≤ H)
    (hend : ∀ z, (∀ i < h+1, jet D N i (P z) = 0) → P z = 0)
    (L : ℕ → ℚ) (step : ∀ j ≤ h, ∀ (U : Type) [AddCommGroup U] [Module k U] [Module.Finite k U]
      (G : U →ₗ[k] R[X]), (∀ z, G z ∈ LinearMap.range P) →
      (∀ z, ∀ i < j, jet D N i (G z) = 0) →
      ∀ (W : Submodule k U), (∀ z, z ∈ W ↔ ∀ i < j+1, jet D N i (G z) = 0) →
      (finrank k U:ℚ) ≤ finrank k W + L j) :
    (finrank k (LinearMap.range P):ℚ) ≤ ∑ j ∈ range (h+1), L j := by
  have go (a : ℕ) : ∀ j, j+a = h+1 →
      ∀ (U : Type) [AddCommGroup U] [Module k U] [Module.Finite k U]
        (G : U →ₗ[k] R[X]), Function.Injective G →
        (∀ z, G z ∈ LinearMap.range P) → (∀ z, ∀ i < j, jet D N i (G z) = 0) →
        (finrank k U:ℚ) ≤ ∑ i ∈ range a, L (h-i) := by
    induction a with
    | zero =>
      intro j hj U _ _ _ G hi hp hz
      have he (z : U) : G z = 0 := by
        obtain ⟨y,hy⟩ := hp z
        rw [← hy]
        apply hend
        intro i hi
        rw [hy]
        exact hz z i (by omega)
      letI : Subsingleton U := ⟨fun z w => hi ((he z).trans (he w).symm)⟩
      simp [Module.finrank_zero_of_subsingleton]
    | succ a ih =>
      intro j hj U _ _ _ G hi hp hz
      have he (z : U) : (G z).natDegree ≤ j+(H-j) := by
        obtain ⟨y,hy⟩ := hp z
        rw [←hy]
        exact (hd y).trans (by omega)
      obtain ⟨Q,_,hk⟩ := project hD hc G he hz
      let W := LinearMap.ker Q
      have hw : ∀ z, z ∈ W ↔ ∀ i < j+1, jet D N i (G z) = 0 := hk
      have ht := step j (by omega) U G hp hz W hw
      rw [sum_range_succ,show h-a=j by omega]
      refine ht.trans (add_le_add_left ?_ _)
      exact ih (j+1) (by omega) W (G.comp W.subtype) (hi.comp W.subtype_injective)
        (fun z => hp z.val) (fun z => (hw _).mp z.property)
  rw [← Finset.sum_range_reflect]
  simp only [Nat.add_sub_cancel]
  exact go (h+1) 0 (by omega) _ (LinearMap.range P).subtype
    (LinearMap.range P).subtype_injective (fun z => z.property) (fun _ _ h => by omega)
end Filtration
end JetVolume7111.Graph
end

noncomputable section
namespace Iris71.Geo.Radial
open MvPolynomial Koala73.Geometry Module JetVolume7111.Graph
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
theorem joint_slice_prefix {V : Type} [AddCommGroup V] [Module Ω V] [Module.Finite Ω V]
    {D N : V₃} {k K₀ p : ℕ} {μ : ℚ} {m : ℕ → ℕ} {u s : ℕ → ℚ}
    {Δ : Finset K} {Z₅ : K → Fin 5 → Ω} {Y₂ : K → Fin 2 → Ω}
    (hD : D ≠ 0) (hc : IsRelPrime D N)
    (P : V →ₗ[Ω] Polynomial V₃) (hp : ∀ z, (P z).natDegree ≤ K₀)
    (hh : k ≤ K₀) (hend : ∀ z, (∀ i < k+1, JetVolume7111.Graph.jet D N i (P z) = 0) → P z = 0)
    (a b w : Fin 3 → ℕ) (r : ℕ → Fin 3 → ℕ)
    (hd : ∀ x, degreeOf x D ≤ w x)
    (hn : ∀ x, degreeOf x N ≤ degreeOf x D + a x)
    (hb : ∀ z x i, (P z).coeff i ≠ 0 → degreeOf x ((P z).coeff i) + i*a x ≤ b x)
    (hr : ∀ j ≤ k, ∀ x, b x-j*a x+(K₀-j-j)*w x ≤ r j x)
    (ha : ∀ j ≤ k, r j 1 < p)
    (he : ∀ t ∈ Δ, Z₅ t 4 = Z₅ t 3^p) (hy : ∀ t ∈ Δ, Y₂ t = ![Z₅ t 3,Z₅ t 0])
    (hreg : ∀ t ∈ Δ, aeval (basePoint (Z₅ t)) D ≠ 0)
    (hvan : ∀ j ≤ k, ∀ z, (∀ i < j, JetVolume7111.Graph.jet D N i (P z) = 0) → ∀ t ∈ Δ,
      JetVolume7111.Graph.clear D N (K₀-j) (Polynomial.hasseDeriv j (P z)) ∈
        thick (basePoint (Z₅ t)) (m j))
    (hi : Set.InjOn Y₂ (Δ:Set K)) (hprice : PointPrice Y₂ Δ μ)
    (hm : 0 ≤ μ) (hm' : ∀ j ≤ k, 0 < m j)
    (hu : ∀ j ≤ k, 0 ≤ u j) (hl : ∀ j ≤ k, u j < 1)
    (hs : ∀ j ≤ k, μ*((1-(s j)^2)*r j 0) ≤ u j*m j)
    (hcut : ∀ j ≤ k, JetVolume7111.Enhanced (r j 0) ↑(r j 1+p*r j 2) (m j) (s j) (cost (u j)) Δ.card (u j)) :
    (finrank Ω (LinearMap.range P):ℚ) ≤ ∑ j ∈ Finset.range (k+1),
      ticket (r j 0) (r j 1+p*r j 2) (s j) := by
  refine JetVolume7111.Graph.filtered_prefix hD hc P hh hp hend _ ?_
  intro j hj U _ _ _ G hG hz W hW
  refine joint_layer (δ:=K₀-j) (p:=p) (m:=m j) (s:=s j) (u:=u j) hD hc G W ?_ hz hW a b w (r j) hd hn ?_
    (hr j hj) (ha j hj) he hy hreg ?_ hi hprice hm (hm' j hj) (hu j hj) (hl j hj)
    (hs j hj) (hcut j hj)
  · intro y
    obtain ⟨z,he'⟩ := hG y
    rw [← he',Nat.add_sub_of_le (hj.trans hh)]
    exact hp z
  · intro y x i _
    obtain ⟨z,he'⟩ := hG y
    rw [← he']
    exact hb _ _ _
  · intro y t ht
    obtain ⟨z,he'⟩ := hG y
    rw [← he']
    exact hvan j hj z (by rw [he'];exact hz y) t ht

end Iris71.Geo.Radial
end
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Gauss MvPolynomial Koala73.Geometry Atlas71 Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
local notation "V₃" => MvPolynomial (Fin 3) Ω
def wideCharge (d w A B a b K₀ k p : ℕ) (s : ℕ → ℚ) :=
  ∑ j ∈ Finset.range (k+1), let r := dims d w A B a b K₀ j;
                             ticket (r 0) (r 1+p*r 2) (s j)

theorem Data.slice_prefix {V : Type} [AddCommGroup V] [Module Ω V] [Module.Finite Ω V]
    {F : R} {H : Flow.Raw} {G : Root F} [Fact (Irreducible (plane F))]
    {den num L T : V₃} {p i τ t c n k K₀ d w A B a b : ℕ} {μ : ℚ}
    {m : ℕ → ℕ} {u s : ℕ → ℚ} {Δ : Finset K} {Z₅ : K → Fin 5 → Ω} {Y₂ : K → Fin 2 → Ω}
    (g : Data F H G a b L T den num)
    (law : Law F (jetH H) (topH H) (botH H) G)
    (reg : ∀ z ∈ Δ, Regular F (jetH H) (botH H) (Z₅ z))
    (tag : ∀ z ∈ Δ, aeval (Z₅ z) (pderiv 3 F) ≠ 0)
    (ht : t ≤ c) (hc : c ≤ τ) (hm : ∀ j ≤ k, t*i+c*j+τ*(m j-1) < n)
    (hcap : k ≤ K₀) (hd : K₀ ≤ d) (hw : 2*K₀ ≤ w)
    (hfact : ∀ j ≤ k, (j.factorial : Ω) ≠ 0)
    (Q : V →ₗ[Ω] R) (hq : ∀ v, Dims (Q v) d w A B) (hk : ∀ v, degreeOf 2 (Q v) ≤ K₀)
    (hon : ∀ v, ∃ q, vertical F q = vertical F (Q v) ∧
      ∀ z ∈ Δ, WOrd (jetWeights τ t c) (Z₅ z) (F^i*q) n)
    (ha : ∀ j ≤ k, A + a*width d w j (K₀-j) < p)
    (he : ∀ z ∈ Δ, Z₅ z 4 = Z₅ z 3^p)
    (hy : ∀ z ∈ Δ, Y₂ z = ![Z₅ z 3,Z₅ z 0])
    (hi : Set.InjOn Y₂ (Δ:Set K)) (hprice : PointPrice Y₂ Δ μ)
    (hμ : 0 ≤ μ) (hm' : ∀ j ≤ k, 0 < m j)
    (hu : ∀ j ≤ k, 0 ≤ u j) (hl : ∀ j ≤ k, u j < 1)
    (hs : ∀ j ≤ k, μ*((1-(s j)^2)*(dims d w A B a b K₀ j 0)) ≤ u j*m j)
    (hend : ∀ v, (∀ i < k+1, JetVolume7111.Graph.jet den num i (project L T (min w (d+K₀)) (Q v)) = 0) → project L T (min w (d+K₀)) (Q v) = 0)
    (hcut : ∀ j ≤ k, let r := dims d w A B a b K₀ j;
                      JetVolume7111.Enhanced (r 0) ↑(r 1+p*r 2) (m j) (s j) (cost (u j)) Δ.card (u j)) :
    let P := (project L T (min w (d+K₀))).comp Q
    (finrank Ω (LinearMap.range P):ℚ) ≤ wideCharge d w A B a b K₀ k p s := by
  let P := (project L T (min w (d+K₀))).comp Q
  have hp (v) : (P v).natDegree ≤ K₀ := (project_degree _ _ _ (Q v)).trans (hk v)
  refine joint_slice_prefix (p:=p) (s:=s) (u:=u) (m:=m) g.live g.cop P hp hcap hend (increment a b)
    (ceiling d (min w (d+K₀)) A B a b) (divisor a b) (dims d w A B a b K₀)
    g.den_bound g.num_bound ?_ ?_ ha he hy (fun z hz => g.regular _ (reg z hz)) ?_
    hi hprice hμ hm' hu hl hs hcut
  · intro v x l
    simpa only [P,LinearMap.comp_apply,clearing,Nat.add_zero,Nat.zero_add] using
      project_bound (j:=0) (δ:=K₀) (hq v) (by simpa using hk v) g.lead_bound g.top_bound x l
  · intro j hj x
    have h := size (δ:=K₀-j) ((hj.trans hcap).trans hd) (by omega : 2*j ≤ w) A B a b x
    rw [clearing,add_assoc d j _,Nat.add_sub_of_le (hj.trans hcap)] at h
    exact h
  intro j hj v hjets z hz
  have hk' : degreeOf 2 (Q v) ≤ 0+K₀ := by simpa using hk v
  obtain ⟨M,hM⟩ := g.divides (j:=0) (δ:=K₀) (k:=j) (hq v) hk'
    (by simpa only [P,LinearMap.comp_apply,clearing,Nat.add_zero] using hjets)
  have hscale := project_eq (j:=0) (δ:=K₀) (hq v) hk' g.lead g.root
  simp only [clearing,Nat.add_zero] at hscale
  obtain ⟨q,heq,hwq⟩ := hon v
  rw [←heq] at hscale hM
  exact law.scaled_order (reg z hz) (tag z hz) ht hc (hwq z hz) (hm j hj)
    (le_max_left (degreeOf 2 q) K₀) hM ((hj.trans hcap).trans (le_max_right _ _))
    (hfact j hj) g.live g.lead ((hp v).trans (Nat.add_sub_of_le (hj.trans hcap)).symm.le)
    (le_min (by omega) (by omega) : 2*j ≤ min w (d+K₀)) g.graph hscale


end Iris71.Geo.Radial.Quintic
end
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Gauss MvPolynomial Koala73.Geometry Atlas71 Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
local notation "V₃" => MvPolynomial (Fin 3) Ω
structure WideRow (q : Tray) (i τ t c n p M : ℕ) (μ : ℚ) where
  k : ℕ
  m : ℕ → ℕ
  u : ℕ → ℚ
  s : ℕ → ℚ
  hd : k ≤ q.depth i
  hw : 2*k ≤ q.room i
  hx : ∀ j ≤ k, (j.factorial : Ω) ≠ 0
  ht : ∀ j ≤ k, t*i+c*j+τ*(m j-1) < n
  ha : ∀ j ≤ k, q.sizes i (limit q i) j 1 < p
  hm : ∀ j ≤ k, 0 < m j
  hu : ∀ j ≤ k, 0 ≤ u j
  hl : ∀ j ≤ k, u j < 1
  hs : ∀ j ≤ k, μ*((1-(s j)^2)*(q.sizes i (limit q i) j 0)) ≤ u j*m j
  cut : ∀ j ≤ k, let r := q.sizes i (limit q i) j;
    JetVolume7111.Enhanced (r 0) ↑(r 1+p*r 2) (m j) (s j) (cost (u j)) M (u j)

variable {F : R} {H : Flow.Raw} {G : Root F} [Fact (Irreducible (plane F))]
variable {L T den num : V₃} {d A B i τ t c n p M d₀ w₀ k : ℕ}
variable {μ : ℚ} {q : Tray} {U : System} {P : Ideal R}
variable {Δ : Finset K} {Z₅ : K → Fin 5 → Ω} {Y₂ : K → Fin 2 → Ω}

def WideRow.pay (r : WideRow q i τ t c n p M μ) :=
  wideCharge (q.depth i) (q.room i) (q.left i) (q.right i) q.a q.b (limit q i) r.k p r.s


end Iris71.Geo.Radial.Quintic
end
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Gauss MvPolynomial Koala73.Geometry Atlas71 Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
local notation "V₃" => MvPolynomial (Fin 3) Ω
structure WidePricing (q : Tray) (i τ t c cut p M R₀ : ℕ) (μ : ℚ) (B : ℕ → ℕ → ℚ) : Prop where
  nonneg : ∀ j ≤ limit q i, ∀ m < R₀, 0 ≤ B j m
  rows : ∀ n, start i τ t cut ≤ n → ∃ r : WideRow q i τ t c (n+1) p M μ,
    r.k = min (limit q i) ((n-start i τ t cut)/c) ∧ r.pay ≤ residual q i τ t c cut R₀ n B


end Iris71.Geo.Radial.Quintic
end
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Gauss MvPolynomial Koala73.Geometry Atlas71 Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
local notation "V₃" => MvPolynomial (Fin 3) Ω
def cutWeight (q : Tray) (i j k : ℕ) : ℕ :=
  if j ≤ k ∧ q.room i - 2*k + 4 ≤ q.depth i - k then
    min (3*j) (q.depth i - k + 4*(q.room i - 2*k) + 1) * (q.A - q.a*i) * (q.B - q.b*i)
  else 0

def discount (q : Tray) (i j : ℕ) : ℕ :=
  ∑ k ∈ range (limit q i+1), cutWeight q i j k

def saving (q : Tray) (I₀ : ℕ) : ℕ :=
  ∑ i ∈ range I₀, ∑ j ∈ range (limit q 0), discount q i (j+1)

def Pivots (L T den : V₃) : Prop :=
  ∀ {d w j : ℕ}, w+4 ≤ d →
    ∃ I : Fin (min (3*j) (d+4*w+1)) → ℕ × ℕ,
      (∀ i, (I i).2 ≤ w ∧ (I i).1 + (I i).2 ≤ d) ∧
      ∀ A B : ℕ, ∀ f : Fin (min (3*j) (d+4*w+1)) → Fin A → Fin B → Ω,
        den^j ∣ ∑ i, ∑ a, ∑ b, C (f i a b) *
          (MvPolynomial.X 0 ^ (I i).1 * T ^ (I i).2 * MvPolynomial.X 1 ^ a.val * MvPolynomial.X 2 ^ b.val * L ^ (w-(I i).2)) →
        ∀ i a b, f i a b = 0

variable {q : Tray} {i j k m A B : ℕ} {L T den num : V₃}

def sizeCap (q : Tray) (i : ℕ) := min (q.room i) (q.depth i + limit q i)

def powers (I : Fin m → ℕ × ℕ) (k : ℕ) (z : Fin m) (a : Fin A) (b : Fin B) : Vector5 :=
  Finsupp.equivFunOnFinite.symm ![(I z).1, (I z).2, k, a.val, b.val]

def block (I : Fin m → ℕ × ℕ) (k A B : ℕ) :
    (Fin m → Fin A → Fin B → Ω) →ₗ[Ω] R where
  toFun f := ∑ z, ∑ a, ∑ b, monomial (powers I k z a b) (f z a b)
  map_add' := by
    intro f g
    simp only [Pi.add_apply,map_add,sum_add_distrib]
  map_smul' := by
    intro c f
    simp only [RingHom.id_apply,Pi.smul_apply,smul_sum,smul_monomial]

theorem block_coeff (L T : V₃) (I : Fin m → ℕ × ℕ) (k U : ℕ)
    (f : Fin m → Fin A → Fin B → Ω) :
    (project L T U (block I k A B f)).coeff k =
      ∑ z, ∑ a, ∑ b, C (f z a b) * (MvPolynomial.X 0 ^ (I z).1 * T ^ (I z).2 * MvPolynomial.X 1 ^ a.val *
        MvPolynomial.X 2 ^ b.val * L ^ (U-2*k-(I z).2)) := by
  change (project L T U (∑ z, ∑ a, ∑ b, monomial (powers I k z a b) (f z a b))).coeff k = _
  simp only [map_sum,Polynomial.finsetSum_coeff]
  refine sum_congr rfl fun z _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [monomial_project]
  change (Polynomial.C (C (f z a b) * (MvPolynomial.X 0 ^ (I z).1 * T ^ (I z).2 * MvPolynomial.X 1 ^ a.val *
        MvPolynomial.X 2 ^ b.val * L ^ (U-((I z).2+2*k)))) * Polynomial.X ^ k).coeff k = _
  rw [Polynomial.coeff_C_mul_X_pow,if_pos rfl,add_comm (I z).2, ← Nat.sub_sub]

theorem block_mem (I : Fin m → ℕ × ℕ) (k : ℕ)
    (hI : ∀ z, (I z).2 + 2*k + q.y*i ≤ q.capW ∧ (I z).1 + (I z).2 + k + q.x*i ≤ q.capD)
    (f : Fin m → Fin (q.A-q.a*i) → Fin (q.B-q.b*i) → Ω) :
    block I k _ _ f ∈ fringe q i (k+1) := by
  change (∑ z, ∑ a, ∑ b, monomial (powers I k z a b) (f z a b)) ∈ fringe q i (k+1)
  apply Submodule.sum_mem
  intro z _
  apply Submodule.sum_mem
  intro a _
  apply Submodule.sum_mem
  intro b _
  constructor
  · apply mono_bin
    change (I z).1 + (I z).2 + k + q.x*i + 0 ≤ q.capD ∧
      (I z).2+2*k+q.y*i+2*0 ≤ q.capW ∧ a.val + q.a*i < q.A ∧ b.val + q.b*i < q.B
    have := hI z
    omega
  apply (mem_restrictSupport_iff Ω).mpr
  intro e he
  rw [mem_singleton.mp (support_monomial_subset he)]
  exact Nat.lt_succ_self k

theorem block_exists (hp : Pivots L T den) (q : Tray) (i j k : ℕ) (hj : 0 < j) (hk : k ≤ limit q i) :
    ∃ V : System, V ≤ fringe q i (k+1) ∧ cutWeight q i j k ≤ finrank Ω V ∧
      (∀ v ∈ V, den^j ∣ (project L T (sizeCap q i) v).coeff k → v = 0) := by
  by_cases h : j ≤ k ∧ q.room i - 2*k + 4 ≤ q.depth i - k
  · obtain ⟨I,hI,hf⟩ := hp (j:=j) h.2
    let Φ := block I k (q.A-q.a*i) (q.B-q.b*i)
    have hsize : sizeCap q i = q.room i := by unfold sizeCap; omega
    have elim : ∀ f, den^j ∣ (project L T (sizeCap q i) (Φ f)).coeff k → f = 0 := by
      intro f hdiv
      rw [hsize,show Φ f = block I k _ _ f from rfl,block_coeff] at hdiv
      funext z a b
      exact hf _ _ f hdiv z a b
    have hinj : Function.Injective Φ := by
      apply (injective_iff_map_eq_zero Φ).mpr
      intro f he
      exact elim f (by rw [he,map_zero,Polynomial.coeff_zero];exact dvd_zero _)
    refine ⟨LinearMap.range Φ,?_,?_,?_⟩
    · rintro _ ⟨f,rfl⟩
      apply block_mem
      intro z
      have := hI z
      unfold limit Tray.depth Tray.room at *
      omega
    · rw [cutWeight,if_pos h,LinearMap.finrank_range_of_inj hinj]
      rw [Module.finrank_pi_fintype,Module.finrank_pi_fintype,Module.finrank_pi]
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
      exact le_of_eq (by ring)
    · rintro _ ⟨f,rfl⟩ hd
      rw [elim f hd,map_zero]
  refine ⟨⊥,bot_le,by simp [cutWeight,h],?_⟩
  intro v hv _
  simpa only [Submodule.mem_bot] using hv

theorem project_below {v : R} (hv : v ∈ fringe q i k) (L T : V₃) (U : ℕ) :
    (project L T U v).coeff k = 0 := by
  by_cases h : v = 0
  · rw [h,map_zero,Polynomial.coeff_zero]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt
    ((project_degree ..).trans_lt (low_degree h hv))

theorem fringe_mono (q : Tray) (i : ℕ) (h : j ≤ k) : fringe q i j ≤ fringe q i k := by
  intro v hv
  refine ⟨hv.1,(mem_restrictSupport_iff Ω).mpr ?_⟩
  intro e he
  exact lt_of_lt_of_le ((mem_restrictSupport_iff Ω).mp hv.2 he) h


abbrev divisorLine (den num : V₃) :=
  Polynomial.C den * Polynomial.X - Polynomial.C num

theorem top_divisible {P : Polynomial V₃} (hn : den ≠ 0)
    (hp : P.natDegree ≤ k) (hv : divisorLine den num ^ j ∣ P) :
    den^j ∣ P.coeff k := by
  rcases lt_or_eq_of_le hp with h|h
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h]
    exact dvd_zero _
  rw [← h]
  change den^j ∣ P.leadingCoeff
  obtain ⟨Q,rfl⟩ := hv
  rw [Polynomial.leadingCoeff_mul,Polynomial.leadingCoeff_pow,
    divisorLine,Polynomial.leadingCoeff_sub_of_degree_lt
      (Polynomial.degree_C_lt_degree_C_mul_X hn),Polynomial.leadingCoeff_C_mul_X]
  exact dvd_mul_right _ _

lemma full_space (v : R) (hv : v ∈ bin q i 0) : v ∈ fringe q i (limit q i+1) := by
  refine ⟨hv,(mem_restrictSupport_iff Ω).mpr ?_⟩
  intro e he
  have ha := mem_bin.mp hv e he
  change e 2 < limit q i + 1
  unfold limit Tray.depth Tray.room
  unfold allowed at ha
  omega

lemma selected_space_partial (hp : Pivots L T den) (hn : den ≠ 0)
    (num : V₃) (q : Tray) (i j : ℕ) (hj : 0 < j)
    (N : ℕ) (hN : N ≤ limit q i+1) :
    ∃ E : System, E ≤ fringe q i (max j N) ∧ fringe q i j ≤ E ∧
      finrank Ω (fringe q i j) + ∑ k ∈ range N, cutWeight q i j k ≤ finrank Ω E ∧
      (∀ v ∈ E, divisorLine den num ^ j ∣ project L T (sizeCap q i) v → v ∈ fringe q i j) := by
  induction N with
  | zero =>
    refine ⟨fringe q i j, fringe_mono q i (le_max_left ..), le_rfl, ?_, fun v hv _ => hv⟩
    simp
  | succ k ih =>
    obtain ⟨E,hE,hsmall,hsize,hh⟩ := ih (by omega)
    rw [sum_range_succ]
    by_cases h : k < j
    · refine ⟨E, hE.trans (fringe_mono q i (by omega)), hsmall, ?_, hh⟩
      simpa [cutWeight,not_le.mpr h] using hsize
    have hlow : E ≤ fringe q i k := by rwa [max_eq_right (by omega : j ≤ k)] at hE
    obtain ⟨V,hV,hgain,helim⟩ := block_exists hp q i j k hj (by omega)
    have hEV : E ⊔ V ≤ fringe q i (k+1) :=
      sup_le (hlow.trans (fringe_mono q i (Nat.le_succ k))) hV
    have finE := Submodule.finiteDimensional_of_le hlow
    have finV := Submodule.finiteDimensional_of_le hV
    have hd : E ⊓ V = ⊥ := by
      apply le_bot_iff.mp
      intro v hv
      rw [Submodule.mem_bot]
      exact helim v hv.2 (by rw [project_below (hlow hv.1)];exact dvd_zero _)
    refine ⟨E ⊔ V,hEV.trans (fringe_mono q i (le_max_right ..)),hsmall.trans le_sup_left,?_,?_⟩
    · have hr := Submodule.finrank_sup_add_finrank_inf_eq E V
      rw [hd,finrank_bot,add_zero] at hr
      omega
    intro v hv hdiv
    have hdeg : degreeOf 2 v ≤ k := (fringe_size (hEV hv)).2
    have ht := top_divisible hn ((project_degree ..).trans hdeg) hdiv
    obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp hv
    rw [map_add,Polynomial.coeff_add,project_below (hlow hu),zero_add] at ht
    have hz := helim w hw ht
    rw [hz,add_zero] at hdiv ⊢
    exact hh u hu hdiv

lemma selected_space (hp : Pivots L T den) (hn : den ≠ 0)
    (num : V₃) (q : Tray) (i j : ℕ) (hj : 0 < j) :
    ∃ E : System, E ≤ bin q i 0 ∧ fringe q i j ≤ E ∧
      finrank Ω (fringe q i j) + discount q i j ≤ finrank Ω E ∧
      (∀ v ∈ E, divisorLine den num ^ j ∣ project L T (sizeCap q i) v → v ∈ fringe q i j) := by
  obtain ⟨E,hE,hsmall,hsize,hh⟩ := selected_space_partial hp hn num q i j hj (limit q i+1) le_rfl
  exact ⟨E,hE.trans inf_le_left,hsmall,hsize,hh⟩


end Iris71.Geo.Radial.Quintic
end
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Gauss MvPolynomial Koala73.Geometry Atlas71 Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
local notation "V₃" => MvPolynomial (Fin 3) Ω
variable {F : R} {H : Flow.Raw} {G : Root F} [Fact (Irreducible (plane F))]
variable {P : Ideal R} {L T den num : V₃} {A B d₀ w₀ d : ℕ} {U : System}

def netStrip (q : Tray) (i j : ℕ) : ℚ := strip q i j - discount q i j

theorem Data.project_ann (g : Data F H G (planeA F) (planeB F) L T den num)
    (law : Law F (jetH H) (topH H) (botH H) G)
    {q : Tray} {i : ℕ} {v : R} (hv : v ∈ bin q i 0) (hf : F ∣ v) :
    project L T (sizeCap q i) v = 0 := by
  have hq := fringe_size (full_space _ hv)
  have eq := project_eq (j:=0) (δ:=limit q i) hq.1 (by simpa using hq.2) g.lead g.root
  have hz : vertical F v = 0 := by
    obtain ⟨u,rfl⟩ := hf
    have hzero : residue F F = 0 := AdjoinRoot.mk_eq_zero.mpr (dvd_refl _)
    rw [map_mul,vertical_free _ law.free,hzero,map_zero,zero_mul]
  rw [hz, Polynomial.zero_comp, mul_zero] at eq
  simp only [clearing,Nat.add_zero] at eq
  exact (Polynomial.map_eq_zero_iff (IsFractionRing.injective V₃ Scalar)).mp
    ((Polynomial.map_eq_zero_iff (AdjoinRoot.of (plane F)).injective).mp eq)

theorem Data.room (g : Data F H G (planeA F) (planeB F) L T den num)
    (law : Law F (jetH H) (topH H) (botH H) G) (l : PlaneLaw P F d)
    (hp : Pivots L T den) (A B d₀ w₀ i j : ℕ) (hj : 0 < j) :
    let q := tray F A B d₀ w₀
    let V := times (MvPolynomial.X 2 ^ j) (bin q (i+1) j)
    ∃ E : System, E ≤ bin q i 0 ∧
      (∀ v ∈ E, divisorLine den num ^ j ∣ project L T (sizeCap q i) v → v ∈ fringe q i j) ∧
      E ⊓ times F V = ⊥ ∧ E ⊔ times F V ≤ bin q i 0 ∧
      (finrank Ω (bin q i 0):ℚ) ≤ finrank Ω ↥(E ⊔ times F V) + netStrip q i j := by
  let q := tray F A B d₀ w₀
  let V := times (MvPolynomial.X 2 ^ j) (bin q (i+1) j)
  obtain ⟨E,hE,_,hsize,hh⟩ := selected_space hp g.live num q i j hj
  have finE := Submodule.finiteDimensional_of_le hE
  have h₀ : times F V ≤ times (MvPolynomial.X 2 ^ j) (bin q i j) := by
    rintro _ ⟨_,⟨Q,hQ,rfl⟩,rfl⟩
    exact ⟨F*Q,(mul_bin l).mpr hQ,mul_left_comm ..⟩
  have h₁ : E ⊔ times F V ≤ bin q i 0 :=
    sup_le hE (h₀.trans (le_sup_right.trans_eq (split_jet q i j)))
  have h₇ : E ⊓ times F V = ⊥ := by
    apply le_bot_iff.mp
    intro v hv
    have hF : F ∣ v := by
      obtain ⟨w,_,hw⟩ := hv.2
      exact ⟨w,hw.symm⟩
    have hlow := hh v hv.1 (by rw [g.project_ann law (hE hv.1) hF];exact dvd_zero _)
    exact (le_of_eq (cut_disjoint q i j (bin q i j))) (show v ∈ _ from ⟨hlow,h₀ hv.2⟩)
  refine ⟨E,hE,hh,h₇,h₁,?_⟩
  have h₅ := Submodule.finrank_sup_add_finrank_inf_eq E (times F V)
  have h₆ := Submodule.finrank_sup_add_finrank_inf_eq (fringe q i j)
    (times (MvPolynomial.X 2 ^ j) (bin q i j))
  have hw : (MvPolynomial.X 2 : R)^j ≠ 0 := pow_ne_zero _ (X_ne_zero _)
  rw [h₇,finrank_bot,add_zero,rank_times law.prime.ne_zero] at h₅
  rw [cut_disjoint,finrank_bot,add_zero,split_jet,rank_times hw] at h₆
  have h₈ : finrank Ω V = finrank Ω (bin q (i+1) j) := rank_times hw _
  have hdim : finrank Ω (bin q i 0) + finrank Ω (bin q (i+1) j) + discount q i j ≤
      finrank Ω ↥(E ⊔ times F V) + finrank Ω (bin q i j) := by omega
  have hr := Nat.cast_le (α:=ℚ) |>.mpr hdim
  simp only [Nat.cast_add] at hr
  change (finrank Ω (bin q i 0):ℚ) ≤ finrank Ω ↥(E ⊔ times F V) + netStrip q i j
  unfold netStrip strip
  linarith only [hr]

theorem Data.net_nonneg (g : Data F H G (planeA F) (planeB F) L T den num)
    (law : Law F (jetH H) (topH H) (botH H) G) (l : PlaneLaw P F d)
    (hp : Pivots L T den) (A B d₀ w₀ i k : ℕ) :
    0 ≤ netStrip (tray F A B d₀ w₀) i (k+1) := by
  obtain ⟨E,_,_,_,h₁,hr⟩ := g.room law l hp A B d₀ w₀ i (k+1) (by omega)
  have hf := Submodule.finiteDimensional_of_le h₁
  have h₂ := Nat.cast_le (α:=ℚ) |>.mpr (Submodule.finrank_mono h₁)
  exact nonneg_of_le_add_right (h₂.trans hr)

theorem Data.wide_bound (g : Data F H G (planeA F) (planeB F) L T den num)
    (law : Law F (jetH H) (topH H) (botH H) G) (l : PlaneLaw P F d)
    (hp : Pivots L T den)
    (hu : U ≤ bin (tray F A B d₀ w₀) 0 0) (i k : ℕ) (M : ℚ)
    (hcost : ∀ (S : System) [Module.Finite Ω S], S ≤ successive U F i →
      ∀ Q : S →ₗ[Ω] R, (∀ v, Q v ∈ fringe (tray F A B d₀ w₀) i (limit (tray F A B d₀ w₀) i+1)) →
      (∀ v : S, vertical F (v:R) = vertical F (Q v)) →
      (∀ v : S, (∀ j < k+1, JetVolume7111.Graph.jet den num j
          (project L T (sizeCap (tray F A B d₀ w₀) i) (Q v)) = 0) →
        project L T (sizeCap (tray F A B d₀ w₀) i) (Q v) = 0) →
      (finrank Ω S:ℚ) ≤ finrank Ω (successive U F (i+1)) + M) :
    (finrank Ω (successive U F i):ℚ) - finrank Ω (successive U F (i+1)) ≤
      netStrip (tray F A B d₀ w₀) i (k+1) + M := by
  let q := tray F A B d₀ w₀
  let V := times (MvPolynomial.X 2 ^ (k+1)) (bin q (i+1) (k+1))
  obtain ⟨E,hE,hred,hd,hsub,hr⟩ := g.room law l hp A B d₀ w₀ i (k+1) (by omega)
  let S := (E ⊔ times F V) ⊓ successive U F i
  have hi := success_le l hu i
  have hu₀ := Submodule.finiteDimensional_of_le hi
  have hu₁ := Submodule.finiteDimensional_of_le (success_le l hu (i+1))
  have finE := Submodule.finiteDimensional_of_le hE
  have h₁ : (E ⊔ times F V) ⊔ successive U F i ≤ bin q i 0 := sup_le hsub hi
  have h₂ := Submodule.finrank_mono h₁
  have h₄ := Submodule.finrank_sup_add_finrank_inf_eq (E ⊔ times F V) (successive U F i)
  obtain ⟨Q,hQ⟩ := take_left _ _ S hd inf_le_left
  have h₃ := hcost S inf_le_right Q (fun v => full_space _ (hE (hQ v).1))
    (fun v => vertical_sub law (hQ v).2) (by
      intro v hz
      have hdiv := JetVolume7111.Graph.factor (P:=project L T (sizeCap q i) (Q v))
        (j:=k+1) g.live g.cop hz
      have hsmall := hred _ (hQ v).1 hdiv
      exact JetVolume7111.Graph.finish_partial_jet
        ((project_degree ..).trans (fringe_size hsmall).2) hz)
  have hdim : finrank Ω ↥(E ⊔ times F V) + finrank Ω (successive U F i) ≤
      finrank Ω (bin q i 0) + finrank Ω S := by
    dsimp only [S]
    omega
  have hc := Nat.cast_le (α:=ℚ) |>.mpr hdim
  simp only [Nat.cast_add] at hc
  change (finrank Ω (bin q i 0):ℚ) ≤ finrank Ω ↥(E ⊔ times F V) + netStrip q i (k+1) at hr
  change (finrank Ω (successive U F i):ℚ) - finrank Ω (successive U F (i+1)) ≤
      netStrip q i (k+1) + M
  linarith only [hr,hc,h₃]


end Iris71.Geo.Radial.Quintic
end
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Gauss MvPolynomial Koala73.Geometry Atlas71 Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
local notation "V₃" => MvPolynomial (Fin 3) Ω
variable {F : R} {H : Flow.Raw} {G : Root F} [Fact (Irreducible (plane F))]
variable {L T den num : V₃} {d A B i τ t c n p M d₀ w₀ k : ℕ}
variable {μ : ℚ} {q : Tray} {U : System} {P : Ideal R}
variable {Δ : Finset K} {Z₅ : K → Fin 5 → Ω} {Y₂ : K → Fin 2 → Ω}

theorem Data.wide_step (g : Data F H G (planeA F) (planeB F) L T den num)
    (law : Law F (jetH H) (topH H) (botH H) G) (l : PlaneLaw P F d)
    (hp : Pivots L T den) (reg : ∀ z ∈ Δ, Regular F (jetH H) (botH H) (Z₅ z))
    (tag : ∀ z ∈ Δ, aeval (Z₅ z) (pderiv 3 F) ≠ 0)
    (ht : t ≤ c) (hc : c ≤ τ) (he : ∀ z ∈ Δ, Z₅ z 4 = Z₅ z 3^p)
    (hy : ∀ z ∈ Δ, Y₂ z = ![Z₅ z 3,Z₅ z 0]) (hi : Set.InjOn Y₂ (Δ:Set K))
    (hprice : PointPrice Y₂ Δ μ) (hμ : 0 ≤ μ)
    (hU : U ≤ bin (tray F A B d₀ w₀) 0 0)
    (hon : ∀ v ∈ U, ∀ z ∈ Δ, WOrd (jetWeights τ t c) (Z₅ z) v n)
    (r : WideRow (tray F A B d₀ w₀) i τ t c n p Δ.card μ) :
    (finrank Ω (successive U F i):ℚ) - finrank Ω (successive U F (i+1)) ≤
      netStrip (tray F A B d₀ w₀) i (r.k+1) + r.pay := by
  have hfin := Submodule.finiteDimensional_of_le (success_le l hU (i+1))
  refine g.wide_bound law l hp hU i r.k r.pay ?_
  intro S inst hs Q hq hv hdone
  have hd := fun v => (fringe_size (hq v)).1
  have hk := fun v => (fringe_size (hq v)).2
  let q := tray F A B d₀ w₀
  have hlim : r.k ≤ limit q i := le_min r.hd (by have := r.hw; change 2*r.k ≤ q.room i at this;omega)
  have hcap : 2*limit q i ≤ q.room i := by unfold limit; omega
  have hproj := g.slice_prefix law reg tag ht hc r.ht hlim (min_le_left ..) hcap r.hx Q hd hk
    (fun v => ⟨(v:R),hv v,hon _ (hs v.property)⟩) r.ha he hy hi hprice hμ r.hm r.hu r.hl r.hs hdone r.cut
  have hker := Nat.cast_le (α:=ℚ) |>.mpr (g.kernel_bound law S hs Q hd hk hv)
  rw [Nat.cast_add] at hker
  exact hker.trans (add_le_add (le_refl _) hproj)


end Iris71.Geo.Radial.Quintic
end
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Gauss MvPolynomial Koala73.Geometry Atlas71 Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
local notation "V₃" => MvPolynomial (Fin 3) Ω
def netUpfront (q : Tray) (i a c n : ℕ) :=
  pulse 0 a n 0 (strip q i 0) + course a c (limit q i) n (fun j => netStrip q i (j+1))

lemma net_early {q : Tray} {i a c n : ℕ} (hpos : ∀ j, 0 ≤ netStrip q i (j+1)) (h : n < a) :
    strip q i 0 ≤ netUpfront q i a c n := by
  unfold netUpfront
  have h₁ := course_nn (N:=limit q i) (x:=fun j => netStrip q i (j+1))
    (fun j _ => hpos j) a c n
  exact le_add_of_le_of_nonneg (by simp [pulse,h]) h₁

lemma net_late {q : Tray} {i a c n : ℕ} (hpos : ∀ j, 0 ≤ netStrip q i (j+1)) (hc : 0 < c) (h : a ≤ n) :
    netStrip q i (min (limit q i) ((n-a)/c)+1) ≤ netUpfront q i a c n := by
  unfold netUpfront
  refine le_add_of_nonneg_of_le (pulse_nn (strip_nn ..) ..) ?_
  by_cases h₀ : limit q i ≤ (n-a)/c
  · rw [min_eq_left h₀,netStrip,strip_end q i _ le_rfl]
    refine le_trans (sub_le_self _ (Nat.cast_nonneg _)) ?_
    exact course_nn (fun j _ => hpos j) _ _ _
  rw [min_eq_right (le_of_not_ge h₀)]
  refine course_le (fun j _ => hpos j) (lt_of_not_ge h₀) ?_ ?_
  · have := Nat.mul_div_le (n-a) c
    omega
  have ha := Nat.mod_add_div (n-a) c
  have hb := Nat.mod_lt (n-a) hc
  rw [Nat.mul_succ]
  omega


end Iris71.Geo.Radial.Quintic
end
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Gauss MvPolynomial Koala73.Geometry Atlas71 Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
local notation "V₃" => MvPolynomial (Fin 3) Ω
variable {F : R} {H : Flow.Raw} {G : Root F} [Fact (Irreducible (plane F))]
variable {L T den num : V₃} {d A B i τ t c n p M d₀ w₀ k cut R₀ I₀ : ℕ}
variable {μ : ℚ} {q : Tray} {U : System} {P : Ideal R}
variable {Δ : Finset K} {Z₅ : K → Fin 5 → Ω} {Y₂ : K → Fin 2 → Ω}

def netAmount (q : Tray) (i τ t c cut R₀ n : ℕ) (B : ℕ → ℕ → ℚ) :=
  netUpfront q i (start i τ t cut) c n + residual q i τ t c cut R₀ n B

theorem Data.wide_level (g : Data F H G (planeA F) (planeB F) L T den num)
    (law : Law F (jetH H) (topH H) (botH H) G) (l : PlaneLaw P F d)
    (hp : Pivots L T den) (reg : ∀ z ∈ Δ, Regular F (jetH H) (botH H) (Z₅ z))
    (tag : ∀ z ∈ Δ, aeval (Z₅ z) (pderiv 3 F) ≠ 0)
    (hc₀ : 0 < c) (ht : t ≤ c) (hc : c ≤ τ) (he : ∀ z ∈ Δ, Z₅ z 4 = Z₅ z 3^p)
    (hy : ∀ z ∈ Δ, Y₂ z = ![Z₅ z 3,Z₅ z 0]) (hi : Set.InjOn Y₂ (Δ:Set K))
    (hprice : PointPrice Y₂ Δ μ) (hμ : 0 ≤ μ)
    (hU : U ≤ bin (tray F A B d₀ w₀) 0 0)
    (hon : ∀ v ∈ U, ∀ z ∈ Δ, WOrd (jetWeights τ t c) (Z₅ z) v (n+1))
    (hend : bin (tray F A B d₀ w₀) I₀ 0 = ⊥)
    (b : ℕ → ℕ → ℕ → ℚ)
    (hpay : ∀ i < I₀, WidePricing (tray F A B d₀ w₀) i τ t c cut p Δ.card R₀ μ (b i)) :
    (finrank Ω U:ℚ) ≤ ∑ i ∈ range I₀, netAmount (tray F A B d₀ w₀) i τ t c cut R₀ n (b i) := by
  have hs := le_bot_iff.mp ((success_le l hU I₀).trans_eq hend)
  let rank := fun i => (finrank Ω (successive U F i):ℚ)
  have ht₀ : (finrank Ω U:ℚ) = ∑ i ∈ range I₀, (rank i - rank (i+1)) := by
    rw [sum_range_sub']
    unfold rank
    rw [success_zero,hs,finrank_bot,Nat.cast_zero,sub_zero]
  rw [ht₀]
  apply sum_le_sum
  intro i hi'
  have pr := hpay i (mem_range.mp hi')
  unfold netAmount
  by_cases h : n < start i τ t cut
  · refine (empty_step law l hU i).trans (le_add_of_le_of_nonneg (net_early (g.net_nonneg law l hp A B d₀ w₀ i) h) ?_)
    exact sum_nonneg fun j hj =>
      course_nn (pr.nonneg j (Nat.le_of_lt_succ (mem_range.mp hj))) _ _ _
  obtain ⟨r,hk',hr⟩ := pr.rows n (le_of_not_gt h)
  refine (g.wide_step law l hp reg tag ht hc he hy hi hprice hμ hU hon r).trans (add_le_add ?_ hr)
  rw [hk']
  exact net_late (g.net_nonneg law l hp A B d₀ w₀ i) hc₀ (le_of_not_gt h)


end Iris71.Geo.Radial.Quintic
end
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Gauss MvPolynomial Koala73.Geometry Atlas71 Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
local notation "V₃" => MvPolynomial (Fin 3) Ω
lemma net_amount_sum {q : Tray} {i τ t c cut p M R₀ : ℕ} {μ : ℚ} {b : ℕ → ℕ → ℚ}
    (hpos : ∀ j, 0 ≤ netStrip q i (j+1))
    (pr : WidePricing q i τ t c cut p M R₀ μ b) (H₀ : ℕ) :
    (∑ n ∈ range H₀, netAmount q i τ t c cut R₀ n b) ≤
      (start i τ t cut:ℚ) * strip q i 0 +
      c * (∑ j ∈ range (limit q 0), netStrip q i (j+1)) + τ * volume q i R₀ b := by
  have hlim : limit q i ≤ limit q 0 := by unfold limit Tray.depth Tray.room; omega
  unfold netAmount netUpfront residual volume
  rw [sum_add_distrib,sum_add_distrib]
  refine add_le_add (add_le_add (pulse_sum (strip_nn ..) ..) ?_) ?_
  · refine (course_sum (x:=fun j => netStrip q i (j+1)) (N:=limit q i)
      (fun j _ => hpos j) _ _ _).trans ?_
    exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
      (range_mono hlim) (fun j _ _ => hpos j)) (Nat.cast_nonneg _)
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun j hj =>
    course_sum (pr.nonneg j (Nat.le_of_lt_succ (mem_range.mp hj))) _ _ _


end Iris71.Geo.Radial.Quintic
end
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Gauss MvPolynomial Koala73.Geometry Atlas71 Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
local notation "V₃" => MvPolynomial (Fin 3) Ω
lemma net_charges_sum {q : Tray} {τ t c cut p M I₀ R₀ : ℕ} {μ : ℚ} {b : ℕ → ℕ → ℕ → ℚ}
    (hpos : ∀ i j, 0 ≤ netStrip q i (j+1))
    (pr : ∀ i < I₀, WidePricing q i τ t c cut p M R₀ μ (b i)) (H₀ : ℕ) :
    (∑ n ∈ range H₀, ∑ i ∈ range I₀, netAmount q i τ t c cut R₀ n (b i)) ≤
      bill q τ t c cut I₀ R₀ b - (c:ℚ) * saving q I₀ := by
  rw [sum_comm]
  refine (sum_le_sum (fun i hi => net_amount_sum (hpos i) (pr i (mem_range.mp hi)) H₀)).trans ?_
  unfold bill start saving
  simp only [netStrip,Nat.cast_add,Nat.cast_mul,Nat.cast_sum,add_mul,sum_sub_distrib,
    sum_add_distrib,mul_assoc,←mul_sum]
  rw [mul_sub, ← add_sub_assoc, sub_add_eq_add_sub]
  apply sub_le_sub_right
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) le_rfl
  · exact mul_le_mul_of_nonneg_left (weighted_tail ..) (Nat.cast_nonneg _)
  · exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (tail_sum ..) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  rw [sum_comm]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => tail_sum ..) (Nat.cast_nonneg _)

theorem total_pivots {F : R} {H : Flow.Raw} {G : Root F} [Fact (Irreducible (plane F))]
    {d A B τ t c p d₀ w₀ cut R₀ I₀ : ℕ} {μ : ℚ} {P : Ideal R}
    {Δ : Finset K} {Z₅ : K → Fin 5 → Ω} {Y₂ : K → Fin 2 → Ω}
    (law : Law F (jetH H) (topH H) (botH H) G) (l : PlaneLaw P F d) {L T den num : V₃}
    (g : Data F H G (planeA F) (planeB F) L T den num) (hp : Pivots L T den)
    
    (reg : ∀ z ∈ Δ, Regular F (jetH H) (botH H) (Z₅ z))
    (tag : ∀ z ∈ Δ, aeval (Z₅ z) (pderiv 3 F) ≠ 0)
    (hc₀ : 0 < c) (ht : t ≤ c) (hc : c ≤ τ) (he : ∀ z ∈ Δ, Z₅ z 4 = Z₅ z 3^p)
    (hY : ∀ z ∈ Δ, Y₂ z = ![Z₅ z 3,Z₅ z 0]) (hi : Set.InjOn Y₂ (Δ:Set K))
    (hprice : PointPrice Y₂ Δ μ) (hμ : 0 ≤ μ)
    (U : ℕ → System) (hU : ∀ n, U n ≤ bin (tray F A B d₀ w₀) 0 0)
    (hon : ∀ n, ∀ v ∈ U n, ∀ z ∈ Δ, WOrd (jetWeights τ t c) (Z₅ z) v (n+1))
    (hend : bin (tray F A B d₀ w₀) I₀ 0 = ⊥)
    (b : ℕ → ℕ → ℕ → ℚ)
    (hpay : ∀ i < I₀, WidePricing (tray F A B d₀ w₀) i τ t c cut p Δ.card R₀ μ (b i)) (H₀ : ℕ) :
    (∑ n ∈ range H₀, (finrank Ω (U n):ℚ)) ≤ bill (tray F A B d₀ w₀) τ t c cut I₀ R₀ b - (c:ℚ) * saving (tray F A B d₀ w₀) I₀ := by
  refine le_trans (sum_le_sum ?_) (net_charges_sum (g.net_nonneg law l hp A B d₀ w₀) hpay H₀)
  intro n _
  exact g.wide_level law l hp reg tag hc₀ ht hc he hY hi hprice hμ (hU n) (hon n) hend b hpay

end Iris71.Geo.Radial.Quintic
end
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Gauss MvPolynomial Koala73.Geometry Atlas71 Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
local notation "V₃" => MvPolynomial (Fin 3) Ω
theorem total_orthogonal {F : R} {H : Flow.Raw} {G : Root F} [Fact (Irreducible (plane F))]
    {d A B τ t c p d₀ w₀ cut R₀ I₀ : ℕ} {μ : ℚ} {P : Ideal R}
    {Δ : Finset K} {Z₅ : K → Fin 5 → Ω} {Y₂ : K → Fin 2 → Ω}
    (law : Law F (jetH H) (topH H) (botH H) G) (l : PlaneLaw P F d) {L T den num : V₃}
    (g : Data F H G (planeA F) (planeB F) L T den num) (hx : planeX F = 5) (hy : planeY F = 1) (hden : 3 ≤ degreeOf 0 den)
    
    (reg : ∀ z ∈ Δ, Regular F (jetH H) (botH H) (Z₅ z))
    (tag : ∀ z ∈ Δ, aeval (Z₅ z) (pderiv 3 F) ≠ 0)
    (hc₀ : 0 < c) (ht : t ≤ c) (hc : c ≤ τ) (he : ∀ z ∈ Δ, Z₅ z 4 = Z₅ z 3^p)
    (hY : ∀ z ∈ Δ, Y₂ z = ![Z₅ z 3,Z₅ z 0]) (hi : Set.InjOn Y₂ (Δ:Set K))
    (hprice : PointPrice Y₂ Δ μ) (hμ : 0 ≤ μ)
    (U : ℕ → System) (hU : ∀ n, U n ≤ bin (tray F A B d₀ w₀) 0 0)
    (hon : ∀ n, ∀ v ∈ U n, ∀ z ∈ Δ, WOrd (jetWeights τ t c) (Z₅ z) v (n+1))
    (hend : bin (tray F A B d₀ w₀) I₀ 0 = ⊥)
    (b : ℕ → ℕ → ℕ → ℚ)
    (hpay : ∀ i < I₀, WidePricing (tray F A B d₀ w₀) i τ t c cut p Δ.card R₀ μ (b i)) (H₀ : ℕ) :
    (∑ n ∈ range H₀, (finrank Ω (U n):ℚ)) ≤ bill (tray F A B d₀ w₀) τ t c cut I₀ R₀ b - (c:ℚ) * saving (tray F A B d₀ w₀) I₀ := by
  obtain ⟨htop,hcop,hfull⟩ := g.free_core l hx hy
  have hp : Pivots L T den := by
    intro d w j hd
    exact Koala29.Vertical.lift_independent (d:=d) (w:=w) (j:=j) (den:=den) g.lead htop hcop
      (g.lead_bound 0) (g.top_bound 0) hfull hd hden
  exact total_pivots law l g hp reg tag hc₀ ht hc he hY hi hprice hμ U hU hon hend b hpay H₀

end Iris71.Geo.Radial.Quintic

end
end

section
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical.Mixed
open Atlas71.Crop Atlas71.Crop.Diag Koala7000.Plucker


end Atlas71.Physical.Mixed
end
end

section
set_option maxHeartbeats 2300000
set_option maxRecDepth 19000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical.Mixed
open Iris71.Geo
open Koala6971.Order2 (Source2)
open K1 (I K p)
open K1_14 (L)
open Koala73.Slices Koala73.Slices.Orbit
open Module Finset
open scoped Classical
variable {A B h D₀ W₀ H₀ τ C₀ C₁ : ℕ} {U : Submodule L Source2} {R₀ : ℤ}
variable {g : Decoders} {w : K} {t : Finset K}
theorem Donor.sum_rank_upper (s : Donor D₀ W₀ H₀ (A-1) (B-1) g w t h τ C₀ C₁ R₀ U)
    {H₁ : ℕ} (hu : H₀ ≤ H₁) :
    (R₀:ℚ) ≤ 36 * ∑ n ∈ range H₁, (finrank Ω (bundle g w t A B D₀ W₀ τ C₀ C₁ n):ℚ) := by
  refine s.sum_rank.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hu)
    (fun _ _ _ => Nat.cast_nonneg _)


end Atlas71.Physical.Mixed
end
end


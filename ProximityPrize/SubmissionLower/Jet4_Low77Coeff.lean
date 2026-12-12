import ArkLib.ToMathlib.MvPolynomial.RootContraction
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic
import ProximityPrize.SubmissionLower.Jet4_Subcase2bCore

set_option Elab.async false

set_option autoImplicit false

namespace Koala6977.Low.Contraction

open Polynomial
open scoped Polynomial

variable {A R : Type*} [CommRing A] [CommRing R]

/-- Cylinders over distinct base primes give a strict-order embedding,
including after a change of polynomial presentation. -/
theorem height_le_cylinder (e : A ≃+* Polynomial R) (Q : Ideal R) [Q.IsPrime] :
    Q.height ≤ ((Q.map C).comap e.toRingHom).height := by
  let lift (I : PrimeSpectrum R) : PrimeSpectrum A :=
    ⟨(I.asIdeal.map C).comap e.toRingHom, Ideal.comap_isPrime _ _⟩
  have recover {I : Ideal R} {x : R} :
      e.symm (C x) ∈ (I.map C).comap e.toRingHom ↔ x ∈ I := by
    change e (e.symm (C x)) ∈ I.map C ↔ _
    rw [e.apply_symm_apply]
    exact ⟨fun h => by simpa using Ideal.mem_map_C_iff.mp h 0, fun h => Ideal.mem_map_of_mem _ h⟩
  have hmono : StrictMono lift := by
    intro I J h
    apply lt_of_le_of_ne
    · exact Ideal.comap_mono (Ideal.map_mono (show I.asIdeal ≤ J.asIdeal from h.le))
    · intro he
      apply h.not_ge
      intro x hx
      apply recover.mp
      have hm := @recover J.asIdeal x |>.mpr hx
      have heI := congrArg PrimeSpectrum.asIdeal he
      change (I.asIdeal.map C).comap e.toRingHom = (J.asIdeal.map C).comap e.toRingHom at heI
      rwa [heI]
  let p : PrimeSpectrum R := ⟨Q, inferInstance⟩
  change p.asIdeal.height ≤ (lift p).asIdeal.height
  rw [p.height_eq_orderHeight, (lift p).height_eq_orderHeight]
  exact Order.height_le_height_apply_of_strictMono lift hmono p

/-- A nonzero derivative modulo a height-two prime excludes the cylindrical
case, so the prime of coefficients has height at most one. -/
theorem height_contraction_le_one [IsNoetherianRing A]
    (e : A ≃+* Polynomial R) (P : Ideal A) [P.IsPrime] (hh : P.height ≤ 2)
    {F : A} (hF : F ∈ P) (hder : e.symm (e F).derivative ∉ P) :
    ((P.comap e.symm.toRingHom).comap C).height ≤ 1 := by
  let Q := (P.comap e.symm.toRingHom).comap C
  let L := (Q.map C).comap e.toRingHom
  let : Q.IsPrime := Ideal.comap_isPrime _ _
  let : L.IsPrime := Ideal.comap_isPrime _ _
  have hle : L ≤ P := by
    intro x hx
    have h : e x ∈ P.comap e.symm.toRingHom := Ideal.map_comap_le hx
    simpa only [Ideal.mem_comap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      RingEquiv.symm_apply_apply] using h
  have hlt : L < P := by
    apply lt_of_le_of_ne hle
    intro he
    have hF' : e F ∈ Q.map C := show F ∈ L from he.symm ▸ hF
    have hd : (e F).derivative ∈ Q.map C := by
      apply Ideal.mem_map_C_iff.mpr
      intro n
      rw [Polynomial.coeff_derivative]
      exact Q.mul_mem_right _ (Ideal.mem_map_C_iff.mp hF' (n+1))
    apply hder
    apply hle
    change e (e.symm (e F).derivative) ∈ Q.map C
    simpa only [e.apply_symm_apply] using hd
  have hheight : L.height < 1+1 := (Ideal.height_strict_mono_of_isPrime hlt).trans_le hh
  exact (height_le_cylinder e Q).trans ((ENat.lt_add_one_iff (by decide : (1 : ℕ∞) ≠ ⊤)).mp hheight)

/-- Every nonzero coefficient prime in this family has an irreducible generator. -/
theorem exists_generator [IsDomain R] [UniqueFactorizationMonoid R]
    (Q : Ideal R) [Q.IsPrime] (hQ : Q ≠ ⊥) (hh : Q.height ≤ 1) :
    ∃ π : R, Prime π ∧ Q = Ideal.span {π} := by
  obtain ⟨π,hπ,hprime⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot ‹Q.IsPrime› hQ
  have hone : 1 ≤ Q.height := Order.one_le_iff_ne_zero.mpr (Ideal.height_eq_zero_iff_eq_bot.not.mpr hQ)
  exact ⟨π,hprime,Q.eq_span_singleton_of_height_eq_one (le_antisymm hh hone) hπ hprime⟩


/-- The last derivative leaves precisely the factorial times the leading coefficient. -/
theorem derivative_top (f : Polynomial R) :
    derivative^[f.natDegree] f = C ((f.natDegree.factorial : R) * f.leadingCoeff) := by
  ext m
  rw [coeff_iterate_derivative]
  cases m with
  | zero => simp [Nat.descFactorial_self, nsmul_eq_mul]
  | succ m =>
    rw [coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < m+1+f.natDegree)]
    simp

/-- Propagate a one-step derivative estimate as long as the endpoint survives. -/
theorem order_iterate_derivative (v : Polynomial R → ℕ)
    (step : ∀ f : Polynomial R, f ≠ 0 → derivative f ≠ 0 → v f - 1 ≤ v (derivative f))
    (f : Polynomial R) (t : ℕ) (hend : derivative^[t] f ≠ 0) :
    v f - t ≤ v (derivative^[t] f) := by
  induction t generalizing f with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply] at hend ⊢
    have hd : derivative f ≠ 0 := by
      intro h
      apply hend
      rw [h]
      exact Function.iterate_fixed (f := derivative) derivative_zero t
    have hf : f ≠ 0 := fun h => hd (by rw [h, derivative_zero])
    have := ih (derivative f) hend
    have := step f hf hd
    omega

-- Domain assumptions are introduced with the order-on-products theorem.

/-- In a principal contraction, the valuation of a constant coefficient is
bounded by its ordinary generator multiplicity. -/
theorem generator_power_dvd (Q : Ideal R) {π : R} (hq : Q = Ideal.span {π})
    (v : R → ℕ) (hzero : ∀ a ∉ Q, v a = 0)
    (hmul : ∀ a b, a ≠ 0 → b ≠ 0 → v (a*b) = v a + v b)
    (hπ : v π ≤ 1) (s : ℕ) {a : R} (ha : a ≠ 0) (hs : s ≤ v a) : π^s ∣ a := by
  induction s generalizing a with
  | zero => simp
  | succ s ih =>
    have haQ : a ∈ Q := by by_contra h; have := hzero a h; omega
    obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp (hq ▸ haQ)
    have hb0 : b ≠ 0 := fun h => ha (by simp [hb,h])
    have hπ0 : π ≠ 0 := fun h => ha (by simp [hb,h])
    have hm := hmul π b hπ0 hb0
    rw [hb] at hs ⊢
    rw [pow_succ']
    exact mul_dvd_mul_left π (ih hb0 (by omega))

theorem leading_order [IsDomain R] (Q : Ideal R) [Q.IsPrime] (v : Polynomial R → ℕ)
    (hzero : ∀ a ∉ Q, v (C a) = 0)
    (hmul : ∀ a b, a ≠ 0 → b ≠ 0 → v (a*b) = v a + v b)
    (step : ∀ f : Polynomial R, f ≠ 0 → derivative f ≠ 0 → v f - 1 ≤ v (derivative f))
    (f : Polynomial R) (hf : f ≠ 0) (hu : IsUnit (f.natDegree.factorial : R)) :
    v f - f.natDegree ≤ v (C f.leadingCoeff) := by
  have htop := derivative_top f
  have hlead := leadingCoeff_ne_zero.mpr hf
  have hC := C_ne_zero.mpr hlead
  have hfc := C_ne_zero.mpr hu.ne_zero
  rw [map_mul] at htop
  have hi := order_iterate_derivative v step f f.natDegree
    (htop ▸ mul_ne_zero hfc hC)
  rw [htop, hmul _ _ hfc hC, hzero _ (fun h => ‹Q.IsPrime›.ne_top (Ideal.eq_top_of_isUnit_mem Q h hu)), zero_add] at hi
  exact hi

/-- Combine the powers only once per distinct coefficient ideal. -/
theorem distinct_generator_product_dvd [IsDomain R] [UniqueFactorizationMonoid R]
    (qs : Finset (Ideal R)) (gen : Ideal R → R)
    (hp : ∀ Q ∈ qs, Prime (gen Q)) (hg : ∀ Q ∈ qs, Q = Ideal.span {gen Q})
    (s : ℕ) (a : R) (hd : ∀ Q ∈ qs, (gen Q)^s ∣ a) :
    (∏ Q ∈ qs, gen Q)^s ∣ a := by
  rw [← Finset.prod_pow]
  apply Finset.prod_dvd_of_isRelPrime _ hd
  intro Q hQ L hL hdiff
  apply IsRelPrime.pow_left
  apply IsRelPrime.pow_right
  apply (hp Q hQ).irreducible.isRelPrime_iff_not_dvd.mpr
  intro hdiv
  have hassoc := (hp Q hQ).associated_of_dvd (hp L hL) hdiv
  exact hdiff ((hg Q hQ).trans ((Ideal.span_singleton_eq_span_singleton.mpr hassoc).trans (hg L hL).symm))

end Koala6977.Low.Contraction

set_option autoImplicit false

namespace Koala6977.Low.Last

open MvPolynomial
open scoped Polynomial

variable {k : Type*} [Field k]

abbrev Coeff (k : Type*) [Field k] := MvPolynomial (Fin 3) k
abbrev Row (k : Type*) [Field k] := MvPolynomial (Fin 4) k

noncomputable def pres : Row k ≃ₐ[k] Polynomial (Coeff k) :=
  (renameEquiv k (finSuccEquivLast (n := 3))).trans (optionEquivLeft k (Fin 3))

noncomputable def incl : Coeff k →ₐ[k] Row k := rename Fin.castSucc

@[simp] theorem pres_incl (a : Coeff k) : pres (incl a) = Polynomial.C a := by
  unfold pres incl
  rw [AlgEquiv.trans_apply, renameEquiv_apply, rename_rename]
  have hc : (finSuccEquivLast (n := 3)) ∘ Fin.castSucc = Option.some :=
    funext finSuccEquivLast_castSucc
  rw [hc]
  induction a using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C]
  | add a b ha hb => simp [ha,hb]
  | mul_X a i ha => simp [ha,optionEquivLeft_X_some]

@[simp] theorem symm_C (a : Coeff k) : pres.symm (Polynomial.C a) = incl a :=
  pres.injective (by simp)

@[simp] theorem pres_derivative (f : Row k) :
    pres (pderiv (3 : Fin 4) f) = (pres f).derivative := by
  unfold pres
  rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, renameEquiv_apply, renameEquiv_apply,
    ← pderiv_rename (finSuccEquivLast (n := 3)).injective]
  change optionEquivLeft k (Fin 3) (pderiv (finSuccEquivLast (Fin.last 3)) _) = _
  rw [finSuccEquivLast_last]
  exact optionEquivLeft_pderiv_none _

@[simp] theorem pres_degree (f : Row k) : (pres f).natDegree = f.degreeOf 3 := by
  unfold pres
  rw [AlgEquiv.trans_apply, natDegree_optionEquivLeft, renameEquiv_apply]
  have h := degreeOf_rename_of_injective (p := f) (finSuccEquivLast (n := 3)).injective (Fin.last 3)
  rw [finSuccEquivLast_last, show Fin.last 3 = (3 : Fin 4) by decide] at h
  exact h

@[simp] theorem incl_last (a : Coeff k) : (incl a).degreeOf 3 = 0 := by
  rw [← pres_degree, pres_incl, Polynomial.natDegree_C]

theorem factorial_unit (p : ℕ) [Fact p.Prime] [CharP k p] {t : ℕ} (ht : t < p) :
    IsUnit (t.factorial : Coeff k) := by
  have hn : (t.factorial : k) ≠ 0 := by
    intro hz
    exact ht.not_ge ((Fact.out : p.Prime).dvd_factorial.mp ((CharP.cast_eq_zero_iff k p _).mp hz))
  simpa using (isUnit_iff_ne_zero.mpr hn).map (MvPolynomial.C : k →+* Coeff k)

end Koala6977.Low.Last
namespace Koala6977.Low.Projection

open Koala6977.Low.Last Koala6977.Low.Contraction
open scoped Polynomial

variable {k : Type*} [Field k]

theorem contraction_height (P : Ideal (Row k)) [P.IsPrime] (hh : P.height ≤ 2)
    {F : Row k} (hF : F ∈ P) (hsep : MvPolynomial.pderiv 3 F ∉ P) :
    (P.comap incl.toRingHom).height ≤ 1 := by
  let e := (pres (k := k)).toRingEquiv
  have hder : e.symm (e F).derivative ∉ P := by
    change pres.symm (pres F).derivative ∉ P
    rwa [← pres_derivative, AlgEquiv.symm_apply_apply]
  have hm := height_contraction_le_one e P hh hF hder
  have he : (P.comap e.symm.toRingHom).comap Polynomial.C = P.comap incl.toRingHom := by
    ext a
    change pres.symm (Polynomial.C a) ∈ P ↔ incl a ∈ P
    rw [symm_C]
  rwa [he] at hm

theorem incl_irreducible {a : Coeff k} (ha : Prime a) : Irreducible (incl a) := by
  apply Prime.irreducible
  rw [← symm_C]
  apply (MulEquiv.prime_iff pres.symm).mpr
  exact Polynomial.prime_C_iff.mpr ha

/-- The factor ledger is indexed by the image of the coefficient contraction.
Its product is common to every input prime. The vanishing case includes any
cylinder whose coefficient contraction is zero. -/
theorem projection_witness {ι : Type*} (U : Finset ι) (P : ι → Ideal (Row k))
    (v : ι → Row k → ℕ) (hprime : ∀ i ∈ U, (P i).IsPrime)
    (hht : ∀ i ∈ U, ((P i).comap incl.toRingHom).height ≤ 1)
    (hz : ∀ i ∈ U, ∀ f ∉ P i, v i f = 0)
    (hm : ∀ i ∈ U, ∀ f g, f ≠ 0 → g ≠ 0 → v i (f*g) = v i f + v i g)
    (hrow : ∀ i ∈ U, ∀ q, Irreducible q → q.degreeOf 3 = 0 → v i q ≤ 1)
    (hder : ∀ i ∈ U, ∀ f, f ≠ 0 → MvPolynomial.pderiv 3 f ≠ 0 →
      v i f - 1 ≤ v i (MvPolynomial.pderiv 3 f))
    (p : ℕ) [Fact p.Prime] [CharP k p] :
    let Q := fun i => (P i).comap incl.toRingHom
    (∀ f : Row k, f ≠ 0 → f.degreeOf 3 < p → ∀ r, (∀ i ∈ U, r ≤ v i f) → r ≤ f.degreeOf 3) ∨
    ∃ gen : Ideal (Coeff k) → Coeff k,
      (∀ q ∈ U.image Q, Prime (gen q) ∧ q = Ideal.span {gen q}) ∧
      (∀ i ∈ U, incl (∏ q ∈ U.image Q, gen q) ∈ P i) ∧
      (∀ f : Row k, f ≠ 0 → f.degreeOf 3 < p → ∀ r, (∀ i ∈ U, r ≤ v i f) →
        (∏ q ∈ U.image Q, gen q)^(r-f.degreeOf 3) ∣ (pres f).leadingCoeff) := by
  classical
  let Q := fun i => (P i).comap incl.toRingHom
  let qs := U.image Q
  have hqp i (hi : i ∈ U) : (Q i).IsPrime := by
    let := hprime i hi
    exact Ideal.comap_isPrime _ _
  have h0 i (hi : i ∈ U) : ∀ a ∉ Q i, v i (incl a) = 0 :=
    fun a ha => hz i hi _ ha
  have hmul i (hi : i ∈ U) : ∀ a b : Coeff k, a ≠ 0 → b ≠ 0 →
      v i (incl (a*b)) = v i (incl a) + v i (incl b) := by
    intro a b ha hb
    have inj : Function.Injective (incl (k := k)) := MvPolynomial.rename_injective _ (Fin.castSucc_injective 3)
    exact (congrArg (v i) (map_mul incl a b)).trans
      (hm i hi _ _ ((map_ne_zero_iff _ inj).mpr ha) ((map_ne_zero_iff _ inj).mpr hb))
  have hlead i (hi : i ∈ U) (f : Row k) (hf : f ≠ 0) (ht : f.degreeOf 3 < p) :
      v i f - f.degreeOf 3 ≤ v i (incl (pres f).leadingCoeff) := by
    let := hqp i hi
    let vv := fun x : Polynomial (Coeff k) => v i (pres.symm x)
    have hz' : ∀ a ∉ Q i, vv (Polynomial.C a) = 0 := by simpa [vv] using h0 i hi
    have hm' : ∀ a b, a ≠ 0 → b ≠ 0 → vv (a*b) = vv a + vv b := by
      intro a b ha hb
      simpa [vv] using hm i hi (pres.symm a) (pres.symm b) (by simpa using ha) (by simpa using hb)
    have hder' : ∀ x : Polynomial (Coeff k), x ≠ 0 → x.derivative ≠ 0 → vv x - 1 ≤ vv x.derivative := by
      intro x hx hd
      have he : MvPolynomial.pderiv (3 : Fin 4) (pres.symm x) = pres.symm x.derivative :=
        pres.injective (by simp)
      simpa [vv, he] using hder i hi (pres.symm x) (by simpa using hx) (by simpa [he] using hd)
    have res := leading_order (Q i) vv hz' hm' hder' (pres f) (by simpa using hf)
      (factorial_unit p (by simpa using ht))
    simpa [vv] using res
  by_cases hbot : ∃ i ∈ U, Q i = ⊥
  · left
    obtain ⟨i,hi,hQ⟩ := hbot
    intro f hf ht r hr
    have hc : (pres f).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by simpa using hf)
    have hnm : (pres f).leadingCoeff ∉ Q i := by simpa [hQ] using hc
    have h := hlead i hi f hf ht
    rw [h0 i hi _ hnm] at h
    have := hr i hi
    omega
  · right
    have hx : ∀ q ∈ qs, ∃ a, Prime a ∧ q = Ideal.span {a} := by
      intro q hq
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hq
      let := hqp i hi
      exact exists_generator _ (fun he => hbot ⟨i,hi,he⟩) (hht i hi)
    let gen (q : Ideal (Coeff k)) := if h : q ∈ qs then (hx q h).choose else 1
    have hgen (q : Ideal (Coeff k)) (hq : q ∈ qs) : Prime (gen q) ∧ q = Ideal.span {gen q} := by
      simpa [gen,hq] using (hx q hq).choose_spec
    refine ⟨gen,hgen,?_,?_⟩
    · intro i hi
      have hmQ : Q i ∈ qs := Finset.mem_image_of_mem _ hi
      change (∏ q ∈ qs, gen q) ∈ Q i
      rw [(hgen _ hmQ).2, Ideal.mem_span_singleton]
      exact Finset.dvd_prod_of_mem _ hmQ
    · intro f hf ht r hr
      apply distinct_generator_product_dvd qs gen (fun q hq => (hgen q hq).1) (fun q hq => (hgen q hq).2)
      intro q hq
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hp,hspan⟩ := hgen (Q i) (Finset.mem_image_of_mem _ hi)
      apply generator_power_dvd (Q i) hspan (fun a => v i (incl a)) (h0 i hi) (hmul i hi)
        (hrow i hi _ (incl_irreducible hp) (incl_last _)) _ (Polynomial.leadingCoeff_ne_zero.mpr (by simpa using hf))
      exact (Nat.sub_le_sub_right (hr i hi) _).trans (hlead i hi f hf ht)

end Koala6977.Low.Projection
namespace Koala6977.Low.Projection

open Finset MvPolynomial Koala6977.Low.Last
open Koala6978.Jet4.Subcase2bCore

theorem incl_bj {k : Type*} [Field k] (a : Coeff k) :
    (shape4 (incl a)).b = a.weightedTotalDegree (fun _ => 1) ∧
    (shape4 (incl a)).j = a.weightedTotalDegree (fun i : Fin 3 => i.val) := by
  rw [shape4_b_eq,shape4_j_eq]
  constructor <;> exact weightedTotalDegree_rename_of_injective (Fin.castSucc_injective 3)

theorem weighted_prod {k : Type*} [Field k] {n : ℕ} {ι : Type*}
    (u : Fin n → ℕ) (s : Finset ι) (a : ι → MvPolynomial (Fin n) k) (h : ∀ i ∈ s, a i ≠ 0) :
    (∏ i ∈ s, a i).weightedTotalDegree u = ∑ i ∈ s, (a i).weightedTotalDegree u := by
  classical
  induction s using Finset.induction with
  | empty => simp [weightedTotalDegree]
  | insert x s hx ih =>
    have hp : (∏ i ∈ s, a i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i hi => h _ (mem_insert_of_mem hi))
    rw [prod_insert hx,sum_insert hx,weightedTotalDegree_mul_eq u (h _ (mem_insert_self _ _)) hp,
      ih (fun i hi => h _ (mem_insert_of_mem hi))]

/-- A scalar price certificate for all individual contracted factors implies
the same price for their product. Prices and costs are integer-scaled. -/
theorem total_shape_cut {k : Type*} [Field k] {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (Q : ι → α) (gen : α → Coeff k) (weight : ι → ℕ)
    (hgen : ∀ q ∈ s.image Q, gen q ≠ 0) (u v target scale price : ℕ)
    (hlarge : target*price < scale*(∑ i ∈ s, weight i))
    (hatom : ∀ q ∈ s.image Q,
      let b := (shape4 (incl (gen q))).b
      let j := (shape4 (incl (gen q))).j
      u*b+v*j ≤ target →
        scale*(∑ i ∈ s.filter (fun i => Q i = q), weight i) ≤ price*(u*b+v*j)) :
    target < u*(∏ q ∈ s.image Q, gen q).weightedTotalDegree (fun _ => 1) +
      v*(∏ q ∈ s.image Q, gen q).weightedTotalDegree (fun i : Fin 3 => i.val) := by
  classical
  by_contra! hle
  let b q := (shape4 (incl (gen q))).b
  let j q := (shape4 (incl (gen q))).j
  let cost q := u*b q+v*j q
  have hcost : (∑ q ∈ s.image Q, cost q) ≤ target := by
    simp only [weighted_prod _ _ _ hgen] at hle
    simpa [cost,b,j,(incl_bj _).1,(incl_bj _).2,mul_sum,sum_add_distrib] using hle
  have h := Finset.sum_le_sum (s := s.image Q) fun q hq =>
    hatom q hq ((Finset.single_le_sum (f := cost) (fun _ _ => Nat.zero_le _) hq).trans hcost)
  simp only [← Finset.mul_sum,Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem Q hi)] at h
  have he : price*(∑ q ∈ s.image Q, cost q) ≤ price*target := Nat.mul_le_mul_left _ hcost
  change scale*(∑ i ∈ s, weight i) ≤ price*(∑ q ∈ s.image Q, cost q) at h
  rw [Nat.mul_comm target] at hlarge
  omega

/-- Bellman envelope for a finite collection of distinct, indivisible factors. -/
theorem aggregate_envelope {α : Type*} (s : Finset α) (cost mass : α → ℕ)
    (price : ℕ → ℕ) (target : ℕ)
    (hadd : ∀ i j, i+j ≤ target → price i + price j ≤ price (i+j))
    (hatom : ∀ q ∈ s, cost q ≤ target → mass q ≤ price (cost q))
    (hcost : (∑ q ∈ s, cost q) ≤ target) :
    (∑ q ∈ s, mass q) ≤ price (∑ q ∈ s, cost q) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih =>
    rw [sum_insert hx] at hcost
    rw [sum_insert hx,sum_insert hx]
    have hx' := hatom x (mem_insert_self x s) (by omega)
    have hs := ih (fun q hq => hatom q (mem_insert_of_mem hq)) (by omega)
    exact (Nat.add_le_add hx' hs).trans (hadd _ _ hcost)

end Koala6977.Low.Projection

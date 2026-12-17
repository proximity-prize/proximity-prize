import ProximityPrize.SubmissionLower.Port79_09
import ProximityPrize.SubmissionLower.Port79_25
import ProximityPrize.SubmissionLower.Port79_26
import ProximityPrize.SubmissionLower.Port79_27
import ProximityPrize.SubmissionLower.Port79_41
import ProximityPrize.SubmissionLower.Jet4_Bezout5D
import ProximityPrize.SubmissionLower.Double90Debit
import ProximityPrize.SubmissionLower.Jet4_Subcase2bRoute
import ProximityPrize.SubmissionLower.Merge03Singular
import ProximityPrize.SubmissionLower.Merge03Deriv
import ProximityPrize.SubmissionLower.Merge03Pair
open Koala6971.Order2.Seal83

/-!
Low window, allocation 01. The indices of the retained layers are native
ideals. Lengths of native pairs and lengths after extending scalars are
bounded separately. No equality of those lengths is used.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

namespace Koala6979.Proof06
noncomputable section
open Finset MvPolynomial
open K1_13 (Geom Shape InBox Row OrderAt extend embed)
open K1_13_6 (GenericField GeoField GeoJets markIdeal toGeneric cycleLength)
open Part26
open Koala6978.Jet4.AlgGeo (cycleWeight cycleLength_pos bezout_proper_cut
  k1_p_prime VanishesTo hasseDeriv multiOrder hasseDeriv_map
  mem_support_hasseDeriv orderAt_hasseDeriv)
open Koala6978.Jet4.Subcase2bCore (MemSymbolicPower shape4)
open Koala6978.Jet4.Subcase2b (genToGeo genToGeo_injective support_genToGeo
  isRelPrime_genToGeo height_comap_genToGeo_eq orderAtPrimeGen0
  orderAtPrimeGen0_of_isPrime orderAtPrimeGen_zero_of_not_mem
  orderAtPrimeGen_ge_of_mem_symPow orderAtPrimeGen_mul toGen shape4_toGen
  genToGeo_comp_toGen)
open Koala6978.Jet4.Subcase2bRoute (exists_sep_pair_of_height_two
  formallySmooth_residueField_of_height_two mem_symPow_comap_of_vanishesTo)
open Koala6977.HigherDetect (PrimeCases)
open scoped BigOperators Classical

local instance : Fact (Nat.Prime K1.p) := ⟨k1_p_prime⟩
local instance : CharP Geom K1.p := charP_of_injective_ringHom embed.injective K1.p
local instance : CharP (Polynomial Geom) K1.p :=
  charP_of_injective_ringHom (Polynomial.C_injective (R := Geom)) K1.p
local instance : CharP GenericField K1.p :=
  charP_of_injective_ringHom (IsFractionRing.injective (Polynomial Geom) GenericField) K1.p
local instance : Infinite GenericField :=
  Infinite.of_injective (algebraMap (Polynomial Geom) GenericField)
    (IsFractionRing.injective (Polynomial Geom) GenericField)

abbrev Surface := Ideal NativeJets
abbrev components (g q : NativeJets) := (Ideal.span {g,q}).minimalPrimesFinset
abbrev mult (g q : NativeJets) (P : Surface) := cycleWeight (Ideal.span {g,q}) P

variable {g q : NativeJets} {P : Surface} {«Z» : Ideal GeoJets}

/-- These hypotheses are on the two equations, before any prime is selected. -/
structure Pair (g q : NativeJets) : Prop where
  irred : Irreducible g
  proper : IsRelPrime g q
  small : g.totalDegree * q.totalDegree ≤ 386 * 32160

theorem Pair.right_ne (h : Pair g q) : q ≠ 0 := by
  intro hz
  exact h.irred.not_isUnit (h.proper (dvd_refl g) (by rw [hz]; exact dvd_zero _))

private theorem pair_eq (g q : NativeJets) :
    Ideal.span {g,q} = Ideal.span {g} ⊔ Ideal.span {q} := by
  rw [Ideal.span_insert]

private theorem first_prime (h : Pair g q) : (Ideal.span {g}).IsPrime :=
  (Ideal.span_singleton_prime h.irred.ne_zero).mpr h.irred.prime

private theorem second_outside (h : Pair g q) : q ∉ Ideal.span {g} :=
  fun hq => h.irred.not_isUnit (h.proper (dvd_refl g) (Ideal.mem_span_singleton.mp hq))

/-- The order-two Hilbert coefficient is half a positive integer. This
uses a finite difference over the native field, before scalar extension. -/
private theorem degree_one_le (hp : P.IsPrime)
    (hd : (affineHilbertPolynomial P).natDegree = 2) : 1 ≤ affineDegree P := by
  let H := affineHilbertPolynomial P
  let d := affineHilbertFunction P
  have expand (x : ℚ) : H.eval x = H.coeff 0 + H.coeff 1*x + H.coeff 2*x^2 := by
    change H.natDegree = 2 at hd
    rw [Polynomial.eval_eq_sum_range, hd]
    norm_num [Finset.sum_range_succ]
  obtain ⟨n, hn⟩ := exists_eval_affineHilbertPolynomial P
  have atN (i : ℕ) : H.eval ((n+i : ℕ) : ℚ) = d (n+i) := hn _ (Nat.le_add_right ..)
  let z := (d (n+2) : ℤ) - 2*(d (n+1) : ℤ) + (d (n+0) : ℤ)
  have hz : (z : ℚ) = affineDegree P := by
    have e : affineDegree P = 2*H.coeff 2 := by
      rw [affineDegree, Polynomial.leadingCoeff, hd]
      norm_num [H]
    have diff : 2*H.coeff 2 =
        (d (n+2) : ℚ) - 2*(d (n+1) : ℚ) + (d (n+0) : ℚ) := by
      rw [← atN 2, ← atN 1, ← atN 0, expand, expand, expand]
      push_cast
      ring
    rw [e,diff]
    simp [z]
  have hpos : (0 : ℚ) < (z : ℚ) := by
    rw [hz]
    exact affineDegree_pos hp.ne_top
  have hi : (0 : ℤ) < z := by exact_mod_cast hpos
  rw [← hz]
  exact_mod_cast (show (1 : ℤ) ≤ z by omega)

theorem Pair.dim (h : Pair g q) (hm : (Ideal.span {g,q}).IsMinimalPrime P) :
    (affineHilbertPolynomial P).natDegree = 2 := by
  haveI hp : (Ideal.span {g}).IsPrime := first_prime h
  rw [pair_eq] at hm
  have h₁ := natDegree_affineHilbertPolynomial_span_singleton_add_one
    h.irred.ne_zero hp.ne_top
  rw [Nat.card_fin] at h₁
  have h₂ := principalCut_natDegree_affineHilbertPolynomial_add_one (second_outside h) hm
  omega

/-- The entire native divisor, including its actual multiplicities. -/
theorem Pair.divisor (h : Pair g q) :
    (∀ P (hm : (Ideal.span {g,q}).IsMinimalPrime P),
      pairLength P hm.isPrime g q ≠ ⊤) ∧
    (∑ P ∈ components g q, (mult g q P : ℚ) * affineDegree P) ≤
      (g.totalDegree : ℚ) * q.totalDegree := by
  have hb := bezout_proper_cut (first_prime h) (second_outside h)
  rw [← pair_eq, affineDegree_span_singleton h.irred.ne_zero] at hb
  exact hb

theorem Pair.length_eq (h : Pair g q) (hm : (Ideal.span {g,q}).IsMinimalPrime P) :
    pairLength P hm.isPrime g q = (mult g q P : ℕ∞) := by
  unfold mult cycleWeight
  rw [dite_eq_left hm.isPrime]
  exact (ENat.natCast_toNat (h.divisor.1 P hm)).symm

theorem Pair.positive (h : Pair g q) (hm : (Ideal.span {g,q}).IsMinimalPrime P) :
    1 ≤ mult g q P := by
  letI := hm.isPrime
  have hp : 1 ≤ pairLength P hm.isPrime g q := cycleLength_pos hm.le
  rw [h.length_eq hm] at hp
  exact_mod_cast hp

theorem Pair.length_sum (h : Pair g q) :
    (∑ P ∈ components g q, mult g q P) ≤ g.totalDegree * q.totalDegree := by
  have hsum : ∑ P ∈ components g q, (mult g q P : ℚ) ≤
      (g.totalDegree : ℚ) * q.totalDegree := by
    refine le_trans (Finset.sum_le_sum ?_) h.divisor.2
    intro P hP
    have hm := Ideal.mem_minimalPrimesFinset.mp hP
    exact le_mul_of_one_le_right (Nat.cast_nonneg _)
      (degree_one_le hm.isPrime (h.dim hm))
  exact_mod_cast hsum

theorem Pair.count (h : Pair g q) :
    (components g q).card ≤ g.totalDegree * q.totalDegree := by
  calc
    _ = ∑ _P ∈ components g q, 1 := by simp
    _ ≤ ∑ P ∈ components g q, mult g q P :=
      Finset.sum_le_sum fun _ hP => h.positive (Ideal.mem_minimalPrimesFinset.mp hP)
    _ ≤ _ := h.length_sum

theorem Pair.bounded (h : Pair g q) (hm : (Ideal.span {g,q}).IsMinimalPrime P) :
    mult g q P ≤ g.totalDegree * q.totalDegree :=
  (Finset.single_le_sum (f := mult g q) (fun _ _ => Nat.zero_le _)
    (show P ∈ components g q from Ideal.mem_minimalPrimesFinset.mpr hm)).trans h.length_sum

section Lifting
attribute [local instance] MvPolynomial.algebraMvPolynomial

/-- A geometric lift exists even before imposing a marked incidence. -/
theorem exists_lift (hp : P.IsPrime) :
    ∃ «Z» : Ideal GeoJets, «Z».IsPrime ∧ «Z».comap extendJets = P := by
  letI := hp
  haveI hInt : Algebra.IsIntegral NativeJets GeoJets := by
    constructor
    intro x
    induction x using MvPolynomial.induction_on with
    | C a =>
      obtain ⟨f, hf, he⟩ := Algebra.IsIntegral.isIntegral (R := GenericField) a
      refine ⟨f.map (C : GenericField →+* NativeJets), hf.map _, ?_⟩
      have hc : (algebraMap NativeJets GeoJets).comp (C : GenericField →+* NativeJets) =
          (C : GeoField →+* GeoJets).comp (algebraMap GenericField GeoField) := by
        apply RingHom.ext
        intro t
        exact MvPolynomial.map_C _ _
      rw [Polynomial.eval₂_map, hc, ← Polynomial.hom_eval₂, he, map_zero]
    | add _ _ ha hb => exact ha.add hb
    | mul_X a i ha =>
      apply ha.mul
      have hi : (MvPolynomial.X i : GeoJets) = algebraMap NativeJets GeoJets (MvPolynomial.X i) := by
        rw [MvPolynomial.algebraMap_def, MvPolynomial.map_X]
      rw [hi]
      exact isIntegral_algebraMap
  have hpre : (P.map extendJets).under NativeJets ≤ P :=
    fun _ hx => Part25.mem_of_base_mem (I := P) hx
  obtain ⟨«Z», _, hz, he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P (P.map extendJets) hpre
  exact ⟨«Z»,hz,he⟩

end Lifting

/-- This is the length test for the closed fibre, not the native divisor. -/
structure Lift (P : Surface) («Z» : Ideal GeoJets) : Prop where
  prime : «Z».IsPrime
  «over» : «Z».comap extendJets = P
  height : «Z».height = 2
  fibre : cycleLength ((«Z».comap genToGeo).map genToGeo) «Z» prime < (K1.p : ℕ∞)

theorem Pair.lift (h : Pair g q) (hm : (Ideal.span {g,q}).IsMinimalPrime P)
    (hz : «Z».IsPrime) (he : «Z».comap extendJets = P) : Lift P «Z» := by
  have mz := lift_minimal hm hz he
  rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton] at mz
  have hn : extendJets g ≠ 0 := fun hx =>
    h.irred.ne_zero (genToGeo_injective (hx.trans (map_zero genToGeo).symm))
  have hr : IsRelPrime (extendJets g) (extendJets q) :=
    isRelPrime_genToGeo h.irred.ne_zero h.right_ne h.proper
  refine ⟨hz, he, K1_13_6_1_2.pair_height hn hr mz, ?_⟩
  have hgeo := K1_13_6_1_2_1.proof (extendJets g) (extendJets q) «Z» mz hn hr
  have deg (a : NativeJets) : (extendJets a).totalDegree = a.totalDegree := by
    change (genToGeo a).totalDegree = a.totalDegree
    simp only [MvPolynomial.totalDegree, support_genToGeo]
  rw [deg, deg] at hgeo
  have hi : Ideal.span {extendJets g, extendJets q} ≤ («Z».comap genToGeo).map genToGeo := by
    have hle := Ideal.map_mono (f := extendJets) hm.le
    rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton, ← he] at hle
    exact hle
  haveI := hz
  let L := Localization.AtPrime «Z»
  have hloc := Ideal.map_mono (f := algebraMap GeoJets L) hi
  have hl : cycleLength ((«Z».comap genToGeo).map genToGeo) «Z» hz ≤
      cycleLength (Ideal.span {extendJets g, extendJets q}) «Z» hz :=
    Module.length_le_of_surjective (Submodule.factor hloc) (Submodule.factor_surjective hloc)
  exact (hl.trans hgeo).trans_lt (by exact_mod_cast length_guard h.small)

theorem Lift.native_prime (a : Lift P «Z») : P.IsPrime :=
  a.over ▸ a.prime.comap extendJets

theorem Lift.native_height (a : Lift P «Z») : P.height = 2 := by
  rw [← a.over]
  exact (height_comap_genToGeo_eq a.prime).trans a.height

theorem Lift.smooth (a : Lift P «Z») [P.IsPrime] :
    Algebra.FormallySmooth GenericField (IsLocalRing.ResidueField (Localization.AtPrime P)) := by
  have he := a.over
  subst P
  letI : («Z».comap genToGeo).IsPrime := a.prime.comap genToGeo
  exact formallySmooth_residueField_of_height_two (q := K1.p) a.prime a.height a.fibre

theorem Lift.cases (a : Lift P «Z») [P.IsPrime] : PrimeCases P := by
  have he := a.over
  subst P
  letI : («Z».comap genToGeo).IsPrime := a.prime.comap genToGeo
  obtain ⟨i,f,j,k,hf,hdf,hk,hdk,_⟩ :=
    exists_sep_pair_of_height_two (q := K1.p) a.prime a.height a.fibre
  exact Or.inl ⟨a.smooth, Koala6977.Shadow.minor_of_sep_pair _ i f j k hf hdf hk hdk⟩

theorem Lift.symbolic (a : Lift P «Z») [P.IsPrime] {r : ℕ} {x : NativeJets}
    (hv : VanishesTo «Z» (extendJets x) r) : MemSymbolicPower P r x := by
  have he := a.over
  subst P
  exact mem_symPow_comap_of_vanishesTo a.prime a.height a.fibre (Q := x) hv

/-- The direction follows from the arbitrary regular chart and the proper
intersection. It need not be one of the pivots used to prove smoothness. -/
theorem Pair.direction (h : Pair g q) (hm : (Ideal.span {g,q}).IsMinimalPrime P)
    (a : Lift P «Z») (hs : pderiv 3 g ∉ P) :
    ∃ i : Fin 4, ∃ x ∈ P, tangent g i x ∉ P := by
  letI := hm.isPrime
  have hg : g ∈ P := hm.le (Ideal.subset_span (by simp))
  have hq : q ∈ P := hm.le (Ideal.subset_span (by simp))
  have proper (d : NativeJets) (hd : d ∉ P) : ¬ g ∣ d*q :=
    fun hv => hd (P.mem_of_dvd (h.proper.dvd_of_dvd_mul_right hv) hg)
  obtain ⟨i,x,hx,hd⟩ := Part25.exists_direction hg hq hs proper a.smooth
  exact ⟨i,x,hx,by rwa [tangent_apply, ← Part25.implicit_apply]⟩

/-- Both the parameter calculation and the split test use the very same
native length. The latter does not change if one chooses another lift. -/
theorem Pair.actual_dichotomy (h : Pair g q)
    (hm : (Ideal.span {g,q}).IsMinimalPrime P) (hs : pderiv 3 g ∉ P) :
    ∃ («Z» : Ideal GeoJets) (i : Fin 4), Lift P «Z» ∧
      pairLength P hm.isPrime g q = (mult g q P : ℕ∞) ∧
      1 ≤ mult g q P ∧ mult g q P < K1.p ∧
      ((tangent g i)^[mult g q P] q) ∉ P ∧
      (P.map extendJets = «Z» ∨
        SplitCut P «Z» g q (mult g q P) ((tangent g i)^[mult g q P] q)) := by
  obtain ⟨«Z»,hz,he⟩ := exists_lift hm.isPrime
  have a := h.lift hm hz he
  obtain ⟨i,hi⟩ := h.direction hm a hs
  have hn := length_guard ((h.bounded hm).trans h.small)
  have hl := h.length_eq hm
  have hg : g ∈ P := hm.le (Ideal.subset_span (by simp))
  have hq : q ∈ P := hm.le (Ideal.subset_span (by simp))
  obtain ⟨t,ht,hdt,form⟩ := parameter_of_length hm.isPrime hg hq h.proper hs hl
    (tangent g i) (tangent_chart g i) hi
  exact ⟨«Z»,i,a,hl,h.positive hm,hn,
    form.proper hm.isPrime hn (tangent g i) (tangent_chart g i) hg ht hdt,
    assigned_dichotomy hm h.proper hs hl hn i hi hz he⟩

#print axioms Pair.length_sum
#print axioms Pair.count
#print axioms Pair.actual_dichotomy

section Differentiation

/-- A length-n local quotient kills the nth power of its maximal ideal.
The argument only uses Nakayama and the chain of images of the powers. -/
theorem pow_le_of_length {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (J : Ideal R) {n : ℕ} (hlen : Module.length R (R ⧸ J) = (n : ℕ∞)) :
    IsLocalRing.maximalIdeal R ^ n ≤ J := by
  let m := IsLocalRing.maximalIdeal R
  let V (i : ℕ) := J ⊔ m ^ i
  by_contra hn
  have drop (i : ℕ) (hi : i ≤ n) : V (i+1) < V i := by
    refine lt_of_le_of_ne (sup_le_sup_left (Ideal.pow_le_pow_right (Nat.le_succ i)) _) ?_
    intro he
    apply hn
    refine (Ideal.pow_le_pow_right hi).trans ?_
    apply Submodule.le_of_le_smul_of_le_jacobson_bot (I := m) (IsNoetherian.noetherian _)
    · exact (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge
    · change m ^ i ≤ J ⊔ m • m ^ i
      rw [smul_eq_mul, ← pow_succ']
      change m ^ i ≤ V (i+1)
      rw [he]
      exact le_sup_right
  have chain (i : ℕ) (hi : i ≤ n+1) :
      (i : ℕ∞) ≤ Order.coheight (V i : Submodule R R) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ]
      exact (add_le_add_left (ih (by omega)) 1).trans
        (Order.coheight_add_one_le (show (V (i+1) : Submodule R R) < V i from
          drop i (by omega)))
  have too : ((n+1 : ℕ) : ℕ∞) ≤ Module.length R (R ⧸ J) := by
    rw [Module.length_quotient]
    exact (chain (n+1) le_rfl).trans (Order.coheight_anti (show J ≤ V (n+1) from le_sup_left))
  rw [hlen] at too
  exact (Nat.not_succ_le_self n) (ENat.natCast_le_natCast.mp too)

private theorem clear_pow_of_length {R : Type*} [CommRing R] [IsNoetherianRing R]
    (I P : Ideal R) [P.IsPrime] {n : ℕ} (hl : Koala6978.Jet4.AlgGeo.cycleLength I P = (n : ℕ∞))
    {x : R} (hx : x ∈ P) : ∃ s ∉ P, s*x^n ∈ I := by
  let L := Localization.AtPrime P
  letI : IsNoetherianRing L := IsLocalization.isNoetherianRing P.primeCompl L inferInstance
  unfold Koala6978.Jet4.AlgGeo.cycleLength at hl
  have h := pow_le_of_length (I.map (algebraMap R L)) (n := n) hl
  apply (IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl L I (x^n)).mp
  rw [map_pow]
  exact h (Ideal.pow_mem_pow ((IsLocalization.AtPrime.to_map_mem_maximal_iff L P x).mpr hx) n)

abbrev Diff := NativeJets →+ NativeJets

def ProductRule (D : Diff) : Prop :=
  ∀ x y, D (x*y) = D x*y + x*D y

def Stable (D : Diff) (P : Surface) : Prop := ∀ x ∈ P, D x ∈ P

variable {D : Diff}

theorem stable_power (hd : ProductRule D) (h : Stable D P) (r : ℕ) : Stable D (P^r) := by
  induction r with
  | zero => simp [Stable, Ideal.one_eq_top]
  | succ r ih =>
    intro z hz
    rw [pow_succ] at hz ⊢
    refine Submodule.mul_induction_on hz ?_ ?_
    · intro x hx y hy
      rw [hd x y]
      exact Ideal.add_mem _ (Ideal.mul_mem_mul (ih x hx) hy) (Ideal.mul_mem_mul hx (h y hy))
    · intro x y hx hy
      rw [map_add]
      exact Ideal.add_mem _ hx hy

theorem stable_iterate (hd : ProductRule D) (h : Stable D P) {r : ℕ}
    (hx : q ∈ P^r) (k : ℕ) : D^[k] q ∈ P^r := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact stable_power hd h r _ ih

private theorem through_add (D : Diff) (P : Surface) {n : ℕ} {x y : NativeJets}
    (hx : ∀ k ≤ n, D^[k] x ∈ P) (hy : ∀ k ≤ n, D^[k] y ∈ P) :
    ∀ k ≤ n, D^[k] (x+y) ∈ P := by
  intro k hk
  have e : D^[k] (x+y) = D^[k] x + D^[k] y := by
    clear hk
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, map_add,
        Function.iterate_succ_apply', Function.iterate_succ_apply']
  rw [e]
  exact P.add_mem (hx k hk) (hy k hk)

private theorem through_mul (hd : ProductRule D) (P : Surface) {n : ℕ} {x : NativeJets}
    (hx : ∀ k ≤ n, D^[k] x ∈ P) (y : NativeJets) :
    ∀ k ≤ n, D^[k] (y*x) ∈ P := by
  induction n generalizing x y with
  | zero =>
    intro k hk
    have : k = 0 := by omega
    subst k
    exact P.mul_mem_left y (hx 0 le_rfl)
  | succ n ih =>
    intro k hk
    cases k with
    | zero => exact P.mul_mem_left y (hx 0 (Nat.zero_le _))
    | succ k =>
      rw [Function.iterate_succ_apply, hd y x]
      have hx' : ∀ j ≤ n, D^[j] (D x) ∈ P := by
        intro j hj
        rw [← Function.iterate_succ_apply]
        exact hx _ (by omega)
      exact through_add D P (ih (x := x) (fun j hj => hx j (by omega)) (D y))
        (ih hx' y) k (by omega)

/-- For an arbitrary differential operator on the coefficients as well as
on the jets, a nonstable prime gives a proper cut through the actual length.
Neither a smooth chart nor a separability assumption is needed here. -/
theorem nonstable_pair (hp : P.IsPrime) {n : ℕ}
    (hl : pairLength P hp g q = (n : ℕ∞)) (hn : n < K1.p)
    (hd : ProductRule D) (bad : ¬ Stable D P) :
    ∃ k ≤ n, D^[k] g ∉ P ∨ D^[k] q ∉ P := by
  letI := hp
  unfold Stable at bad
  push Not at bad
  obtain ⟨x,hx,hDx⟩ := bad
  obtain ⟨s,hs,hprod⟩ := clear_pow_of_length (Ideal.span {g,q}) P (n := n) hl hx
  have hform : Part25.Leading P 0 (s*x^n) x n := ⟨1,s,0,hp.one_notMem,hs,by simp⟩
  by_contra! h
  apply hform.proper D hd P.zero_mem (map_zero D) hx hDx hn
  obtain ⟨a,b,he⟩ := Ideal.mem_span_pair.mp hprod
  rw [← he]
  exact through_add D P
    (through_mul hd P (x := g) (n := n) (fun k hk => (h k hk).1) a)
    (through_mul hd P (x := q) (n := n) (fun k hk => (h k hk).2) b) n le_rfl

theorem Pair.nonstable (h : Pair g q) (hm : (Ideal.span {g,q}).IsMinimalPrime P)
    (hd : ProductRule D) (hg : D g = 0) (bad : ¬ Stable D P) :
    ∃ k, 1 ≤ k ∧ k ≤ mult g q P ∧ D^[k] q ∉ P := by
  obtain ⟨k,hk,cut⟩ := nonstable_pair hm.isPrime (h.length_eq hm)
    (length_guard ((h.bounded hm).trans h.small)) hd bad
  have mg : g ∈ P := hm.le (Ideal.subset_span (by simp))
  have mq : q ∈ P := hm.le (Ideal.subset_span (by simp))
  have kill (i : ℕ) : D^[i] (0 : NativeJets) = 0 := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', ih, map_zero]
  cases k with
  | zero => exact (cut.elim (fun h => h mg) (fun h => h mq)).elim
  | succ k =>
    have mem : D^[k+1] g ∈ P := by
      rw [Function.iterate_succ_apply, hg, kill]
      exact P.zero_mem
    exact ⟨k+1, Nat.succ_pos _, hk, cut.resolve_left (not_not.mpr mem)⟩

end Differentiation

#print axioms pow_le_of_length
#print axioms nonstable_pair
#print axioms Pair.nonstable

section Marks

open Koala6978.Jet4.AlgGeo (shiftPoly shiftPoly_hasseDeriv multiOrder_add
  exists_minimal_proper_hasse_cut)
open Koala6978.Jet4.Subcase2bCore (Box4Submodule mem_box4Submodule_iff)
open Koala6978.Jet4.Subcase2b (orderAtPrimeGen_mem_symPow orderAtPrimeGen)

abbrev Labels := Finset K1.K
abbrev Messages := K1.K → Polynomial K1.K
abbrev Rows := ℕ → Submodule GenericField NativeJets
abbrev point (s : Messages) (γ : K1.K) := nativeMark (extend (s γ))

/-- The support condition of the rational contact spans. -/
def AtMark (x : NativeJets) (S : Polynomial Geom) (r : ℕ) : Prop :=
  ∀ m ∈ (shiftPoly (nativePoint S) x).support, r ≤ multiOrder m

theorem AtMark.hasse {S : Polynomial Geom} {r : ℕ} (h : AtMark q S r)
    (α : Fin 4 →₀ ℕ) : AtMark (hasseDeriv α q) S (r - multiOrder α) := by
  intro m hm
  rw [shiftPoly_hasseDeriv] at hm
  have hma := h _ (mem_support_hasseDeriv hm)
  rw [multiOrder_add] at hma
  omega

/-- Invert the translation by the native evaluation point. A term whose
total exponent is at least r belongs to the ordinary rth ideal power. -/
theorem AtMark.power {S : Polynomial Geom} {r : ℕ} (h : AtMark q S r) :
    q ∈ nativeMark S ^ r := by
  let v : Fin 4 → NativeJets := fun i => MvPolynomial.X i - C (nativePoint S i)
  let ev : NativeJets →+* NativeJets := MvPolynomial.eval₂Hom C v
  have back : ev.comp (shiftPoly (nativePoint S)).toRingHom = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro t
      simp [ev,shiftPoly]
    · intro i
      simp [ev,shiftPoly,v]
  have hv (i : Fin 4) : v i ∈ nativeMark S := by
    apply RingHom.mem_ker.mpr
    simp [v]
  have he : ev (shiftPoly (nativePoint S) q) = q := RingHom.congr_fun back q
  rw [← he, MvPolynomial.as_sum (shiftPoly (nativePoint S) q), map_sum]
  refine Ideal.sum_mem _ fun m hm => ?_
  rw [show ev (monomial m ((shiftPoly (nativePoint S) q).coeff m)) =
      C ((shiftPoly (nativePoint S) q).coeff m) * (m.prod fun i a => v i ^ a)
      from MvPolynomial.eval₂Hom_monomial _ _ _ _]
  apply Ideal.mul_mem_left
  apply Ideal.pow_le_pow_right (h m hm)
  have prod := Ideal.prod_mem_prod (s := m.support)
    (I := fun i => nativeMark S ^ m i) (x := fun i => v i ^ m i)
    (fun i _ => Ideal.pow_mem_pow (hv i) (m i))
  rw [Finset.prod_pow_eq_pow_sum] at prod
  exact prod

variable {Γ : Labels} {s : Messages} {U : Rows} {J : Part41.Columns}

/-- Source information precedes any choice of primes. The sum and the
point orders refer to the same family U. -/
structure Source (J : Part41.Columns) (U : Rows) (Γ : Labels) (s : Messages) : Prop where
  down : Part41.Down J
  box : Part41.BankColumns J
  card : J.card = Part41.supportSize
  support : ∀ i, ∀ x ∈ U i, x.support ⊆ J
  order : ∀ i, ∀ x ∈ U i, ∀ γ ∈ Γ, AtMark x (extend (s γ)) i
  supply : ∃ t, Part41.sourceMass ≤ Part41.prefixMass
    (fun i => Module.finrank GenericField (U i)) t

theorem in_bank (hb : Part41.BankColumns J) (hs : q.support ⊆ J) :
    InBox (shape4 q) Part41.bank := by
  have h : q ∈ Box4Submodule GenericField 32160 13920 4320 := by
    rw [Box4Submodule, MvPolynomial.mem_restrictSupport_iff]
    exact fun x hx => hb _ (hs hx)
  exact mem_box4Submodule_iff.mp h

def Retains (U : Rows) (P : Surface) [P.IsPrime] : Prop :=
  ∀ i, ∀ x ∈ U i, MemSymbolicPower P (i-3) x

/-- For a smooth lift, the native and geometric tests agree on every
polynomial, including zero. No perfection of the native field is required. -/
theorem Lift.iff_vanishes (a : Lift P «Z») [hp : P.IsPrime] (x : NativeJets) (r : ℕ) :
    MemSymbolicPower P r x ↔ VanishesTo «Z» (extendJets x) r := by
  refine ⟨fun hx => ?_, a.symbolic⟩
  obtain ⟨d,hd,hm⟩ := (Koala6977.HigherDetect.sym_iff (P := P) (r := r) (f := x)).mp hx
  have hv := Part27.hasse_of_local hp (Q := x) (r := r) ⟨d,hd,hm⟩
  intro α hα
  change hasseDeriv α (MvPolynomial.map (algebraMap GenericField GeoField) x) ∈ «Z»
  rw [← hasseDeriv_map]
  exact a.over.ge (hv α hα)

theorem Lift.exact_hasse (a : Lift P «Z») [hp : P.IsPrime] {x : NativeJets}
    {r : ℕ} (hbad : ¬ MemSymbolicPower P r x) :
    ∃ α : Fin 4 →₀ ℕ, multiOrder α = orderAtPrimeGen0 P x ∧ multiOrder α < r ∧
      hasseDeriv α x ∉ P := by
  have hv : ¬ VanishesTo «Z» (extendJets x) r := mt a.symbolic hbad
  obtain ⟨α,hα,hout,hprev,_⟩ := exists_minimal_proper_hasse_cut hv
  have hn : x ≠ 0 := by
    rintro rfl
    exact hbad (by unfold MemSymbolicPower; rw [map_zero]; exact Ideal.zero_mem _)
  have hlow := orderAtPrimeGen_ge_of_mem_symPow P _ x hn (a.symbolic hprev)
  have hhigh : orderAtPrimeGen P x ≤ multiOrder α := by
    by_contra! hlt
    exact hout (((a.iff_vanishes x _).mp (orderAtPrimeGen_mem_symPow P x)) α hlt)
  refine ⟨α, by rw [orderAtPrimeGen0_of_isPrime]; exact le_antisymm hlow hhigh, hα, ?_⟩
  intro h
  apply hout
  change hasseDeriv α (MvPolynomial.map (algebraMap GenericField GeoField) x) ∈ «Z»
  rw [← hasseDeriv_map]
  exact a.over.ge h

/-- A single proper cutter for every marked point, even if a failure
was first observed on a linear combination of generators. -/
theorem Source.failed (H : Source J U Γ s) (a : Lift P «Z») [P.IsPrime]
    (bad : ¬ Retains U P) :
    ∃ x : NativeJets, x ∉ P ∧ x.support ⊆ J ∧ InBox (shape4 x) Part41.bank ∧
      (∀ γ ∈ Γ, x ∈ point s γ ^ 4) ∧
      ∃ i, ∃ W ∈ U i, ∃ α : Fin 4 →₀ ℕ, x = hasseDeriv α W ∧
        multiOrder α = orderAtPrimeGen0 P W ∧ multiOrder α < i-3 := by
  unfold Retains at bad
  push Not at bad
  obtain ⟨i,W,hW,hbad⟩ := bad
  obtain ⟨α,he,hα,hout⟩ := a.exact_hasse hbad
  have hs : (hasseDeriv α W).support ⊆ J :=
    fun _ hm => H.down _ (H.support i W hW (mem_support_hasseDeriv hm)) _ le_self_add
  refine ⟨_,hout,hs,in_bank H.box hs,?_,i,W,hW,α,rfl,he,hα⟩
  intro γ hγ
  exact Ideal.pow_le_pow_right (show 4 ≤ i - multiOrder α by omega)
    (((H.order i W hW γ hγ).hasse α).power)

/-- A lifted branch is a witness associated to the ideal. The ideal,
rather than the branch, indexes the retained family. -/
def Survivor (U : Rows) (P : Surface) : Prop :=
  ∃ («Z» : Ideal GeoJets) (a : Lift P «Z»), P.map extendJets = «Z» ∧
    @Retains U P a.native_prime

theorem Survivor.prime (h : Survivor U P) : P.IsPrime := by
  obtain ⟨_,a,_⟩ := h
  exact a.native_prime

theorem Survivor.height (h : Survivor U P) : P.height = 2 := by
  obtain ⟨_,a,_⟩ := h
  exact a.native_height

theorem Survivor.cases (h : Survivor U P) [P.IsPrime] : PrimeCases P := by
  obtain ⟨_,a,_⟩ := h
  exact a.cases

theorem Survivor.orders (h : Survivor U P) [P.IsPrime] : Retains U P := by
  obtain ⟨_,_,_,hs⟩ := h
  exact hs

theorem Survivor.generator_test (h : Survivor U P) :
    ∃ («Z» : Ideal GeoJets) (hz : «Z».IsPrime), «Z».comap genToGeo = P ∧ «Z».height = 2 ∧
      cycleLength ((«Z».comap genToGeo).map genToGeo) «Z» hz < (K1.p : ℕ∞) ∧
      ∀ i, ∀ W : Row 4, toGen W ∈ U i → VanishesTo «Z» (toGeneric W) (i-3) := by
  obtain ⟨«Z»,a,_,hr⟩ := h
  letI := a.native_prime
  refine ⟨«Z»,a.prime,a.over,a.height,a.fibre,?_⟩
  intro i W hW
  rw [← genToGeo_comp_toGen]
  exact (a.iff_vanishes _ _).mp (hr i _ hW)

variable {T : Finset Surface}

/-- Use the actual m-adic order from the local polynomial ring. -/
def family (wt : Surface → ℕ) (hT : ∀ P ∈ T, Survivor U P) :
    Part41.Surfaces GenericField Surface where
  T := T
  P := id
  prime := fun P hP => (hT P hP).prime
  w := wt
  v := orderAtPrimeGen0
  outside := by
    intro P hP x hx
    letI := (hT P hP).prime
    rw [orderAtPrimeGen0_of_isPrime]
    exact orderAtPrimeGen_zero_of_not_mem P hx
  order := by
    intro P hP r x hx hr
    letI := (hT P hP).prime
    rw [orderAtPrimeGen0_of_isPrime]
    exact orderAtPrimeGen_ge_of_mem_symPow P r x hx hr

theorem family_additive (wt : Surface → ℕ) (hT : ∀ P ∈ T, Survivor U P) :
    Part41.AdditiveOrders (family wt hT) := by
  intro P hP f k hf hk
  letI := (hT P hP).prime
  change orderAtPrimeGen0 P (f*k) = orderAtPrimeGen0 P f + orderAtPrimeGen0 P k
  simp only [orderAtPrimeGen0_of_isPrime]
  exact orderAtPrimeGen_mul P (hT P hP).height hf hk

theorem Source.layers (H : Source J U Γ s) (wt : Surface → ℕ)
    (hT : ∀ P ∈ T, Survivor U P) :
    ∀ i, U i ≤ Part41.layer (family wt hT) J (i-3) := by
  intro i x hx
  refine (Part41.mem_layer _).mpr ⟨H.support i x hx, ?_⟩
  intro P hP
  letI := (hT P hP).prime
  exact (hT P hP).orders i x hx

theorem Source.shifted (H : Source J U Γ s) (wt : Surface → ℕ)
    (hT : ∀ P ∈ T, Survivor U P) :
    ∃ t, Part41.sourceMass - 3 * Part41.supportSize ≤
      Part41.prefixMass (Part41.ranks (family wt hT) J) t :=
  Part41.supply_from_rows _ H.card U 3
    (fun i _ hx => (Part41.mem_layer _).mp (H.layers wt hT i hx)) H.supply

theorem Source.blocks (H : Source J U Γ s) (wt : Surface → ℕ)
    (hT : ∀ P ∈ T, Survivor U P) :
    ∃ W G : NativeJets, W ≠ 0 ∧ InBox (shape4 W) Part41.bank ∧
      Part41.OnAll (family wt hT) 399 W ∧ G ≠ 0 ∧ InBox (shape4 G) ⟨161,69,21⟩ ∧
      ∀ P ∈ T, G ∈ P := by
  refine Part41.full_equation_and_block (family wt hT) H.down H.box H.card
    (fun P hP => (hT P hP).height) ?_ (H.shifted wt hT)
  intro P hP
  letI := (hT P hP).prime
  exact (hT P hP).cases

#print axioms Source.failed
#print axioms Survivor.generator_test
#print axioms Source.layers
#print axioms Source.blocks

end Marks

section Flow

open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg)
open Koala6978.Jet4.Subcase2b (clear_denom_gen)
open K1_13_7_1 (weight_le_of_support_subset weight_X_le weight_const_mul_le)

private def polyD : RingDeriv (Polynomial Geom) where
  toFun := Polynomial.derivative
  map_add' := fun _ _ => Polynomial.derivative_add
  map_mul' := fun _ _ => by rw [Polynomial.derivative_mul]; ring

/-- Differentiate the native coefficients over the constants. There is
no analogous definition here on the algebraic closure. -/
def baseD : RingDeriv GenericField := liftDerivFrac polyD

private def coeffD (x : NativeJets) : NativeJets :=
  ∑ m ∈ x.support, monomial m (baseD (x.coeff m))

private theorem coeff_coeffD (x : NativeJets) (m : Fin 4 →₀ ℕ) :
    (coeffD x).coeff m = baseD (x.coeff m) := by
  rw [coeffD, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp hm, baseD.map_zero]

private theorem coeffD_add (x y : NativeJets) : coeffD (x+y) = coeffD x + coeffD y := by
  ext m
  rw [coeff_coeffD, MvPolynomial.coeff_add, MvPolynomial.coeff_add, coeff_coeffD, coeff_coeffD, baseD.map_add]

private theorem coeffD_mul (x y : NativeJets) :
    coeffD (x*y) = coeffD x*y + x*coeffD y := by
  ext m
  rw [coeff_coeffD, MvPolynomial.coeff_add, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, baseD.map_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro t _
  rw [baseD.leibniz, coeff_coeffD, coeff_coeffD, add_comm, mul_comm (y.coeff t.2) (baseD _)]

private def raw (x : NativeJets) : NativeJets :=
  coeffD x + ∑ i : Fin 3, C (((i.val+1 : ℕ) : GenericField)) * MvPolynomial.X i.succ *
    pderiv i.castSucc x

private theorem raw_add (x y : NativeJets) : raw (x+y) = raw x + raw y := by
  simp only [raw, coeffD_add, map_add, mul_add, Finset.sum_add_distrib]
  abel

private theorem raw_mul (x y : NativeJets) : raw (x*y) = raw x*y + x*raw y := by
  let a (i : Fin 3) : NativeJets := C ((i.val+1 : ℕ) : GenericField) * MvPolynomial.X i.succ
  have e : (∑ i : Fin 3, a i * pderiv i.castSucc (x*y)) =
      (∑ i : Fin 3, a i * pderiv i.castSucc x)*y +
      x*(∑ i : Fin 3, a i * pderiv i.castSucc y) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MvPolynomial.pderiv_mul]
    ring
  change coeffD (x*y) + (∑ i : Fin 3, a i * pderiv i.castSucc (x*y)) = _
  rw [coeffD_mul, e]
  dsimp only [raw,a]
  ring

/-- Numerator of direct implicit time differentiation on a chart. -/
def flow (g : NativeJets) : Diff where
  toFun x := pderiv 3 g * raw x - raw g * pderiv 3 x
  map_add' := by
    intro x y
    rw [raw_add, map_add]
    ring
  map_zero' := by
    have hz : raw (0 : NativeJets) = 0 := by
      have h := raw_add 0 0
      rw [add_zero] at h
      exact add_left_cancel (show raw 0 + raw 0 = raw 0 + 0 by rw [← h,add_zero])
    rw [hz, map_zero, mul_zero, mul_zero, sub_zero]

theorem flow_apply (g x : NativeJets) :
    flow g x = pderiv 3 g * raw x - raw g * pderiv 3 x := rfl

theorem flow_mul (g : NativeJets) : ProductRule (flow g) := by
  intro x y
  simp only [flow_apply, raw_mul, MvPolynomial.pderiv_mul]
  ring

theorem flow_self (g : NativeJets) : flow g g = 0 := by
  rw [flow_apply, mul_comm, sub_self]

private theorem coeffD_toGen (x : Row 4) :
    coeffD (toGen x) = toGen (K1_13_6.coefficientDerivative x) := by
  have hd (m : Fin 4 →₀ ℕ) :
      (K1_13_6.coefficientDerivative x).coeff m = Polynomial.derivative (x.coeff m) := by
    rw [K1_13_6.coefficientDerivative, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
    split_ifs with hm
    · rfl
    · rw [MvPolynomial.notMem_support_iff.mp hm, map_zero]
  ext m
  rw [coeff_coeffD, toGen, MvPolynomial.coeff_map, MvPolynomial.coeff_map, hd]
  exact liftDerivFrac_alg polyD _

private theorem raw_toGen (x : Row 4) : raw (toGen x) = toGen (K1_13_6.partialFlow x) := by
  rw [raw, coeffD_toGen, K1_13_6.partialFlow, map_add]
  simp only [toGen, map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X,
    MvPolynomial.pderiv_map, map_natCast]

theorem flow_toGen (f x : Row 4) :
    flow (toGen f) (toGen x) = toGen (K1_13_6.flowNumerator f x) := by
  rw [flow_apply, raw_toGen, raw_toGen]
  simp only [K1_13_6.flowNumerator, K1_13_6.separant, toGen, MvPolynomial.pderiv_map,
    map_mul, map_sub]

theorem flow_scaled (u g x : NativeJets) :
    flow (u*g) x = u * flow g x + g * flow u x := by
  simp only [flow_apply, raw_mul, MvPolynomial.pderiv_mul]
  ring

theorem clear_unit (x : NativeJets) :
    ∃ (u : NativeJets) (f : Row 4), IsUnit u ∧ toGen f = u*x ∧ K1_13.shape f = shape4 x := by
  by_cases hz : x = 0
  · subst x
    refine ⟨1,0,isUnit_one,by simp,?_⟩
    rw [← shape4_toGen, map_zero]
  obtain ⟨c,f,hc,_,he,_,hb⟩ := clear_denom_gen x hz
  have hn := (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericField)).mpr hc
  exact ⟨_,f,(isUnit_iff_ne_zero.mpr hn).map C,he,hb⟩

/-- Clearing the input and the chart introduces only multiples of these
two equations. Both vanish at a marked point. -/
theorem stable_of_cleared (hg : g ∈ P)
    (hc : ∀ f x : Row 4, ∀ u : NativeJets, IsUnit u → toGen f = u*g → toGen x ∈ P →
      toGen (K1_13_6.flowNumerator f x) ∈ P) :
    Stable (flow g) P := by
  intro x hx
  obtain ⟨u,f,hu,hf,_⟩ := clear_unit g
  obtain ⟨v,y,hv,hy,_⟩ := clear_unit x
  have h := hc f y u hu hf (by rw [hy]; exact P.mul_mem_left v hx)
  rw [← flow_toGen, hf, hy, flow_scaled] at h
  have h' := (P.add_mem_iff_left (P.mul_mem_right _ hg)).mp h
  have h'' := (Ideal.unit_mul_mem_iff_mem P hu).mp h'
  rw [flow_mul g v x] at h''
  exact (Ideal.unit_mul_mem_iff_mem P hv).mp
    ((P.add_mem_iff_right (P.mul_mem_left _ hx)).mp h'')

theorem native_mark_row (x : Row 4) (S : Polynomial Geom) :
    toGen x ∈ nativeMark S ↔ K1_13.atJet x S = 0 := by
  rw [← mark_comap, Ideal.mem_comap]
  change genToGeo (toGen x) ∈ markIdeal S ↔ _
  rw [genToGeo_comp_toGen]
  exact K1_13_6_1.mem_markIdeal

theorem flow_mark {S : Polynomial Geom} (hg : g ∈ nativeMark S) :
    Stable (flow g) (nativeMark S) := by
  apply stable_of_cleared hg
  intro f x u _ he hx
  have hf := (native_mark_row f S).mp (by rw [he]; exact Ideal.mul_mem_left _ _ hg)
  exact (native_mark_row _ S).mpr (by
    rw [K1_13_6.eval_flowNumerator f x S hf, (native_mark_row x S).mp hx, map_zero, mul_zero])

theorem stable_chart (a : Lift P «Z») (hg : g ∈ P) (h : Stable (flow g) P)
    {f : Row 4} {u : NativeJets} (hf : toGen f = u*g) : K1_13_6.Invariant f «Z» := by
  have row (x : Row 4) : toGeneric x ∈ «Z» ↔ toGen x ∈ P := by
    rw [← genToGeo_comp_toGen, ← Ideal.mem_comap, ← a.over] <;> rfl
  intro x hx
  apply (row _).mpr
  rw [← flow_toGen, hf, flow_scaled]
  exact P.add_mem (P.mul_mem_left _ (h _ ((row _).mp hx))) (P.mul_mem_right _ hg)

private theorem raw_weight (w : Fin 4 → ℕ) {b : ℕ} (hw : ∀ i, w i ≤ b) (x : NativeJets) :
    weightedTotalDegree w (raw x) ≤ weightedTotalDegree w x + b := by
  apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
  unfold raw
  apply Submodule.add_mem
  · apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr
    refine le_trans (weight_le_of_support_subset w (Q := x) ?_) (Nat.le_add_right _ _)
    intro m hm
    rw [mem_support_iff, coeff_coeffD] at hm
    by_contra hn
    exact hm (by rw [notMem_support_iff.mp hn, baseD.map_zero])
  · apply Submodule.sum_mem
    intro i _
    apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr
    rw [mul_assoc]
    apply (weight_const_mul_le w _ _).trans
    refine (weightedTotalDegree_mul_le w _ _).trans ?_
    rw [Nat.add_comm (weightedTotalDegree w (MvPolynomial.X i.succ : NativeJets))]
    exact Nat.add_le_add (weightedTotalDegree_pderiv_le w _ _) ((weight_X_le w _).trans (hw _))

theorem flow_weight (w : Fin 4 → ℕ) {b : ℕ} (hw : ∀ i, w i ≤ b)
    (hg : weightedTotalDegree w g ≤ b) (x : NativeJets) (k : ℕ) :
    weightedTotalDegree w ((flow g)^[k] x) ≤ weightedTotalDegree w x + 2*k*b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', flow_apply, Nat.mul_succ, Nat.add_mul]
    apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
    apply Submodule.sub_mem
    · apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr
      exact (weightedTotalDegree_mul_le w _ _).trans
        ((Nat.add_le_add ((weightedTotalDegree_pderiv_le w _ _).trans hg)
          (raw_weight w hw _)).trans (by omega))
    · apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr
      exact (weightedTotalDegree_mul_le w _ _).trans
        ((Nat.add_le_add (raw_weight w hw _) (weightedTotalDegree_pderiv_le w _ _)).trans
          (by omega))

end Flow

#print axioms flow_toGen
#print axioms flow_mark
#print axioms stable_chart
#print axioms flow_weight

section Removal

variable {Γ Δ : Labels} {s : Messages} {U : Rows} {J : Part41.Columns}
    {b j e n : ℕ} {t u : ℚ}

/-- Precisely the local input to the split estimate. It is used after
the length dichotomy, only at regular assigned incidences. -/
def FactorialAt (g : NativeJets) (S : Polynomial Geom) : Prop :=
  ∃ h : IsDomain (MarkChart g S), letI := h; UniqueFactorizationMonoid (MarkChart g S)

theorem factorialAt_of_regular {S : Polynomial Geom}
    (hg : g ∈ nativeMark S) (hs : pderiv 3 g ∉ nativeMark S)
    (fac : ∀ (h : extendJets g ∈ markIdeal S) (h' : pderiv 3 (extendJets g) ∉ markIdeal S),
      letI := mark_domain h h'; UniqueFactorizationMonoid (MarkChart g S)) :
    FactorialAt g S := by
  rw [← mark_comap, Ideal.mem_comap] at hg hs
  have hd : pderiv 3 (extendJets g) ∉ markIdeal S := by
    simpa only [extendJets, MvPolynomial.pderiv_map] using hs
  exact ⟨mark_domain hg hd, fac hg hd⟩

/-- A single cutter with price at most t/u per unit of surface size,
before multiplying by twice the low-window site factor. -/
def Cut (g : NativeJets) (P : Surface) (Γ : Labels) (s : Messages)
    (b j : ℕ) (t u : ℚ) : Prop :=
  ∃ (x : NativeJets) (r : ℕ) (c : ℚ), x ∉ P ∧ 0 < r ∧ 0 ≤ c ∧
    Part25.FitsSlope x b j c ∧ u*c ≤ t*r ∧
    ∀ γ ∈ Γ, P ≤ point s γ → FactorialAt g (extend (s γ)) →
      x ∈ point s γ ^ r ⊔ P

theorem Cut.charge (h : Cut g P Γ s b j t u) (hu : 0 < u)
    (hΔ : Δ ⊆ Γ) (hi : ∀ γ ∈ Δ, P ≤ point s γ)
    (hf : ∀ γ ∈ Δ, FactorialAt g (extend (s γ)))
    {mass : ℚ} (hm : 0 ≤ mass) (site : Part25.SectionEstimate P Δ s b j mass) :
    (Δ.card : ℚ) ≤ 2*Part25.lowLambda*t*mass / u := by
  obtain ⟨x,r,c,hx,hr,hc,hw,rate,contact⟩ := h
  have hp := site x hx r hr (by
    intro γ hγ
    change x ∈ ((markIdeal (extend (s γ))).comap extendJets)^r ⊔ P
    rw [mark_comap]
    exact contact γ (hΔ hγ) (hi γ hγ) (hf γ hγ)) c hc hw
  have hlam : 0 ≤ Part25.lowLambda := by unfold Part25.lowLambda; positivity
  apply (le_div_iff₀ hu).mpr
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.mpr hr : (0 : ℚ) < r)
  calc
    _ = u * ((r : ℚ)*Δ.card) := by ring
    _ ≤ u * (2*Part25.lowLambda*c*mass) := mul_le_mul_of_nonneg_left hp hu.le
    _ = (2*Part25.lowLambda*mass) * (u*c) := by ring
    _ ≤ (2*Part25.lowLambda*mass) * (t*r) :=
      mul_le_mul_of_nonneg_left rate (by positivity)
    _ = _ := by ring

theorem small_comparison {c : ℚ} (hc : 4 ≤ c) (he : 5 ≤ e) (hn : 1 ≤ n)
    (hs : 2*n ≤ e) :
    ((e : ℚ)-1)*(c+2*n) ≤ (c+2)*n*((e-n : ℕ) : ℚ) := by
  rw [Nat.cast_sub (by omega : n ≤ e)]
  have hn' : (1 : ℚ) ≤ n := by exact_mod_cast hn
  have hs' : 2*(n : ℚ) ≤ e := by exact_mod_cast hs
  have he' : (5 : ℚ) ≤ e := by exact_mod_cast he
  have bound : 2*(n : ℚ) ≤ c*((e : ℚ)-1-n) := by
    have h := mul_le_mul_of_nonneg_right hc (show 0 ≤ (e : ℚ)-1-n by linarith)
    linarith
  apply sub_nonneg.mp
  calc
    0 ≤ ((n : ℚ)-1)*(c*((e : ℚ)-1-n)-2*n) :=
      mul_nonneg (sub_nonneg.mpr hn') (sub_nonneg.mpr bound)
    _ = _ := by ring

theorem flow_comparison {c : ℚ} (hc : 0 ≤ c) (hn : 1 ≤ n) (e : ℕ) :
    ((e : ℚ)-1)*(c+2*n) ≤ (c+2)*n*(e : ℚ) := by
  have hn' : (1 : ℚ) ≤ n := by exact_mod_cast hn
  have m := mul_nonneg (mul_nonneg hc (sub_nonneg.mpr hn')) (Nat.cast_nonneg (α := ℚ) e)
  linarith only [m,hc,hn']

theorem failure_comparison {c : ℚ} (hc : 0 ≤ c) (hs : e < 2*n) :
    ((e : ℚ)-1)*c ≤ (c+2)*n*(4 : ℚ) := by
  have h : (e : ℚ) < 2*n := by exact_mod_cast hs
  have m := mul_le_mul_of_nonneg_left h.le hc
  have hn : (0 : ℚ) ≤ n := Nat.cast_nonneg _
  linarith only [m, hc, hn, mul_nonneg hc hn]

structure Slope (g : NativeJets) (b j : ℕ) : Prop where
  pos : 0 < b
  cap : b ≤ 386
  top : 3 ≤ j+1
  total : weightedTotalDegree 1 g ≤ b
  index : weightedTotalDegree Fin.val g ≤ j+1

private theorem fits_bank (hb : 0 < b) (j : ℕ) (hq : InBox (shape4 q) Part41.bank) :
    Part25.FitsSlope q b (j+1) (q0 b j) :=
  Part25.fits_regular hb (by rw [weightedTotalDegree_one]; exact hq.1) hq.2.1

private theorem fits_step {x y : NativeJets} {c : ℚ} (h : Part25.FitsSlope x b j c)
    (h₁ : weightedTotalDegree 1 y ≤ weightedTotalDegree 1 x + 2*n*b)
    (h₂ : weightedTotalDegree Fin.val y ≤ weightedTotalDegree Fin.val x + 2*n*j) :
    Part25.FitsSlope y b j (c + 2*n) := by
  have aux {a d r : ℕ} (hd : (d : ℚ) ≤ c*r) (ha : a ≤ d + 2*n*r) :
      (a : ℚ) ≤ (c+2*n)*r := by
    have h' : (a : ℚ) ≤ d + 2*(n : ℚ)*r := by exact_mod_cast ha
    linarith only [hd,h']
  exact ⟨aux h.1 h₁, aux h.2 h₂⟩

theorem Slope.tangent (h : Slope g b j) (hq : InBox (shape4 q) Part41.bank)
    (i : Fin 4) (n : ℕ) :
    Part25.FitsSlope ((Part26.tangent g i)^[n] q) b (j+1) (q0 b j + 2*n) := by
  apply fits_step (fits_bank h.pos j hq)
  · exact (tangent_weight g q i n 1).trans
      (Nat.add_le_add_left (Nat.mul_le_mul (by omega) h.total) _)
  · exact (tangent_weight g q i n Fin.val).trans
      (Nat.add_le_add_left (Nat.mul_le_mul (by omega) h.index) _)

theorem Slope.direct (h : Slope g b j) (hq : InBox (shape4 q) Part41.bank)
    {k : ℕ} (hk : k ≤ n) :
    Part25.FitsSlope ((flow g)^[k] q) b (j+1) (q0 b j + 2*n) := by
  apply fits_step (fits_bank h.pos j hq)
  · exact (flow_weight 1 (fun _ => h.pos) h.total q k).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk)) _)
  · exact (flow_weight Fin.val (fun i => (Nat.le_of_lt_succ i.isLt).trans h.top)
      h.index q k).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk)) _)

private theorem from_contact {M : Surface} {x : NativeJets}
    (hg : g ∈ P) (hx : x ∈ contact M g n) : x ∈ M^n ⊔ P :=
  (show contact M g n ≤ M^n ⊔ P from
    sup_le_sup le_rfl ((Ideal.span_singleton_le_iff_mem P).mpr hg)) hx

theorem split_contact {x : NativeJets} {S : Polynomial Geom}
    (a : Lift P «Z») (hg : g ∈ P) (cut : SplitCut P «Z» g q n x)
    (hm : P ≤ nativeMark S) (hf : FactorialAt g S) :
    x ∈ nativeMark S ^ n ⊔ P := by
  obtain ⟨dom,fac⟩ := hf
  letI : IsDomain (MarkChart g S) := dom
  letI : UniqueFactorizationMonoid (MarkChart g S) := fac
  exact from_contact hg (cut.assigned S (branch_through_mark (a.over.le.trans hm)))

/-- Regular positive-top factors. The derivative and split tests are
made at an arbitrary minimal prime, before labels are assigned. -/
theorem Source.regular (H : Source J U Γ s) (h : Pair g q) (w : Slope g b j)
    (hq : InBox (shape4 q) Part41.bank) (he : 5 ≤ e)
    (hqM : ∀ γ ∈ Γ, q ∈ point s γ ^ e)
    (hm : (Ideal.span {g,q}).IsMinimalPrime P) (hs : pderiv 3 g ∉ P) :
    Cut g P Γ s b (j+1) ((q0 b j+2)*mult g q P) ((e : ℚ)-1) ∨
      (e < 2*mult g q P ∧ 3 ≤ mult g q P ∧ Stable (flow g) P ∧ Survivor U P) := by
  letI := hm.isPrime
  have hg : g ∈ P := hm.le (Ideal.subset_span (by simp))
  obtain ⟨«Z»,i,a,_,hn,_,hout,hsplit⟩ := h.actual_dichotomy hm hs
  have hc := q0_lower w.pos w.cap j
  have hc0 : 0 ≤ q0 b j := by linarith only [hc]
  by_cases small : 2*mult g q P ≤ e
  · left
    refine ⟨_,e-mult g q P,_,hout,by omega,?_,w.tangent hq i (mult g q P),
      small_comparison (by linarith only [hc]) he hn small,?_⟩
    · positivity
    intro γ hγ _ _
    apply from_contact hg
    apply iterate_contact (tangent g i) (tangent_chart g i)
    rw [Nat.sub_add_cancel (by omega : mult g q P ≤ e)]
    exact Ideal.mem_sup_left (hqM γ hγ)
  have large := lt_of_not_ge small
  by_cases stable : Stable (flow g) P
  · rcases hsplit with nonsplit | split
    · by_cases retain : Retains U P
      · exact Or.inr ⟨large,by omega,stable,«Z»,a,nonsplit,retain⟩
      obtain ⟨x,hx,_,hb,hmk,_⟩ := H.failed a retain
      exact Or.inl ⟨x,4,_,hx,by decide,hc0,fits_bank w.pos j hb,
        by push_cast; exact failure_comparison hc0 large,
        fun γ hγ _ _ => Ideal.mem_sup_left (hmk γ hγ)⟩
    left
    refine ⟨_,mult g q P,_,hout,hn,?_,w.tangent hq i (mult g q P),?_,?_⟩
    · positivity
    · have cmp := Part25.regular_comparison (show 2 ≤ q0 b j by linarith only [hc]) large
      exact cmp.trans (le_of_eq (by ring))
    · exact fun γ _ hp hf => split_contact a hg split hp hf
  obtain ⟨k,_,hk,proper⟩ := h.nonstable hm (flow_mul g) (flow_self g) stable
  left
  refine ⟨_,e,_,proper,by omega,?_,w.direct hq hk,flow_comparison hc0 hn e,?_⟩
  · positivity
  intro γ hγ hp _
  exact Ideal.mem_sup_left (stable_iterate (flow_mul g) (flow_mark (hp hg)) (hqM γ hγ) k)

#print axioms Cut.charge
#print axioms small_comparison
#print axioms Source.regular

end Removal

section PointFactors

open Koala6978.Jet4.Row4Bank24000
open Koala6978.Jet4.Subcase2bCore (one_le_totalDegree_of_irreducible totalDegree_mul_eq)
open K1_13_2_2 (gradeWeight oldWeight)

variable {Γ : Labels} {s : Messages} {U : Rows} {J : Part41.Columns}
    {e b j : ℕ}

theorem bank_down : Part41.Down jetColumns24000 := by
  intro x hx y hy
  have hx' := jetExponents24000_finite.mem_toFinset.mp hx
  apply jetExponents24000_finite.mem_toFinset.mpr
  let z := x-y
  have h : y+z ∈ jetExponents24000 := by
    rw [show y+z = x from add_tsub_cancel_of_le hy]
    exact hx'
  change (y+z).weight gradeWeight ≤ 32160 ∧ (y+z).weight oldWeight ≤ 13920 ∧
    (y+z) 3 ≤ 4320 ∧ (y+z) 1 + (y+z) 2 + (y+z) 3 ≤ cap24000 ((y+z).weight gradeWeight) at h
  simp only [map_add, Finsupp.add_apply] at h
  have ha := cap24000_antitone (Nat.le_add_right (y.weight gradeWeight) (z.weight gradeWeight))
  change y.weight gradeWeight ≤ 32160 ∧ y.weight oldWeight ≤ 13920 ∧
    y 3 ≤ 4320 ∧ y 1 + y 2 + y 3 ≤ cap24000 (y.weight gradeWeight)
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem bank_box : Part41.BankColumns jetColumns24000 := by
  intro m hm
  have h := jetExponents24000_finite.mem_toFinset.mp hm
  have hb : m.weight gradeWeight ≤ 32160 := h.1
  have hj : m.weight oldWeight ≤ 13920 := h.2.1
  rw [P0_9_2.weight_eq_sum m gradeWeight] at hb
  rw [P0_9_2.weight_eq_sum m oldWeight] at hj
  refine ⟨?_, hj, h.2.2.1⟩
  simpa only [gradeWeight, one_mul] using hb

/-- Adapter for either low rank calculation, using only the two outputs
that enter the simultaneous filtration. -/
theorem source_of_rows
    (mass : 512981794743002842 ≤
      ∑ i ∈ Icc 1 93607, Module.finrank GenericField (U i))
    (rows : ∀ i, ∀ x ∈ U i, x.support ⊆ jetColumns24000 ∧
      ∀ γ ∈ Γ, Part09.TranslatedOrder x (nativePoint (extend (s γ))) i) :
    Source jetColumns24000 U Γ s := by
  refine ⟨bank_down,bank_box,jetColumns24000_card,
    fun i x hx => (rows i x hx).1,?_,93607,?_⟩
  · intro i x hx γ hγ
    exact (rows i x hx).2 γ hγ
  · apply le_trans mass
    unfold Part41.prefixMass
    apply le_of_eq
    symm
    refine Finset.sum_bij (fun i _ => i+1) ?_ ?_ ?_ ?_
    · intro i hi
      have := mem_range.mp hi
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    · intro i _ j _ hij
      omega
    · intro j hj
      obtain ⟨hl,hu⟩ := mem_Icc.mp hj
      exact ⟨j-1,mem_range.mpr (by omega),by omega⟩
    · intro i _
      rfl

private theorem exact_exponent {x : NativeJets} {a : ℕ} (h : ¬ g ^ a ∣ x) :
    ∃ r < a, ∃ y, x = g ^ r * y ∧ ¬ g ∣ y := by
  induction a with
  | zero => exact (h (by rw [pow_zero]; exact one_dvd _)).elim
  | succ a ih =>
    by_cases hd : g ^ a ∣ x
    · obtain ⟨y,hy⟩ := hd
      refine ⟨a, Nat.lt_succ_self _, y, hy, ?_⟩
      rintro ⟨z,hz⟩
      exact h ⟨z,by rw [hy,hz,pow_succ,mul_assoc]⟩
    obtain ⟨r,hr,hrest⟩ := ih hd
    exact ⟨r,Nat.lt_succ_of_lt hr,hrest⟩

private theorem exponent_bound (hg : Irreducible g) {x : NativeJets} (hx : x ≠ 0)
    (a : ℕ) : a ≤ (g^a*x).totalDegree := by
  induction a with
  | zero => exact Nat.zero_le _
  | succ a ih =>
    rw [pow_succ', mul_assoc, totalDegree_mul_eq hg.ne_zero
      (mul_ne_zero (pow_ne_zero a hg.ne_zero) hx)]
    have := one_le_totalDegree_of_irreducible hg
    omega

theorem partial_weight {W : Row 4} {d : ℕ} (h : K1_13.TrueWeightLE W d) (a : ℕ) :
    K1_13.TrueWeightLE ((pderiv 3)^[a] W) d := by
  induction a with
  | zero => exact h
  | succ a ih =>
    rw [Function.iterate_succ_apply']
    intro m hm
    have hp : m + Finsupp.single 3 1 ∈ ((pderiv 3)^[a] W).support := by
      rw [mem_support_iff,coeff_pderiv] at hm
      exact mem_support_iff.mpr fun hz => hm (by rw [hz,zero_mul])
    refine le_trans (Nat.add_le_add ?_ ?_) (ih _ hp)
    · rw [coeff_pderiv]
      refine Polynomial.natDegree_mul_le.trans ?_
      rw [← Nat.cast_succ, Polynomial.natDegree_natCast, Nat.add_zero]
    · rw [Finsupp.sum_add_index' (fun _ => Nat.mul_zero _) (fun _ _ _ => Nat.mul_add _ _ _)]
      exact Nat.le_add_right _ _

theorem partial_native (W : Row 4) (a : ℕ) :
    toGen ((pderiv 3)^[a] W) = (pderiv 3)^[a] (toGen W) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    simp only [toGen, MvPolynomial.pderiv_map]

theorem partial_support (hd : Part41.Down J) (hq : q.support ⊆ J) (a : ℕ) :
    ((pderiv 3)^[a] q).support ⊆ J := by
  induction a with
  | zero => exact hq
  | succ a ih =>
    rw [Function.iterate_succ_apply']
    intro m hm
    have h : m + Finsupp.single 3 1 ∈ ((pderiv 3)^[a] q).support := by
      rw [mem_support_iff,coeff_pderiv] at hm
      exact mem_support_iff.mpr fun hz => hm (by rw [hz,zero_mul])
    exact hd _ (ih h) _ le_self_add

theorem partial_order {a i : ℕ} (hle : e+a ≤ i) (hq : q ∈ P^i) :
    (pderiv 3)^[a] q ∈ P^e := by
  have hm : q ∈ contact P 0 (e+a) :=
    Ideal.mem_sup_left (Ideal.pow_le_pow_right hle hq)
  have h := iterate_contact (pderiv 3) (map_zero _) a e hm
  simpa [contact] using h

/-- Here q is supplied with a bounded physical representative. No weight
bound is imposed on an arbitrary linear combination in U. -/
structure RegularPair (g q : NativeJets) (Γ : Labels) (s : Messages) (e : ℕ) : Prop
    extends Pair g q where
  box : InBox (shape4 q) Part41.bank
  contact : ∀ γ ∈ Γ, q ∈ point s γ ^ e
  physical : ∃ Q : Row 4, toGen Q = q ∧ K1_13.TrueWeightLE Q 4314359999

theorem RegularPair.weight {Γ : Labels} {s : Messages} {e : ℕ}
    (h : RegularPair g q Γ s e) :
    ∃ Q : Row 4, toGen Q = q ∧ K1_13.TrueWeightLE Q (3*K1.p-1) := by
  obtain ⟨Q,he,hb⟩ := h.physical
  exact ⟨Q,he,fun m hm => le_trans (hb m hm) (by decide)⟩

/-- A witness against delay at most e-1 suffices. This also works if the
witness occurs at an index above the characteristic. -/
theorem Source.from_generator (H : Source J U Γ s) (hg : Irreducible g)
    (hb : g.totalDegree ≤ 386) (ht : 0 < g.degreeOf 3)
    {i : ℕ} {W : Row 4} (hW : toGen W ∈ U i) (hw : K1_13.TrueWeightLE W 4314359999)
    (he : 1 ≤ e) (hd : ¬ g^(i-(e-1)) ∣ toGen W) :
    ∃ a, a + e ≤ i ∧ a < K1.p ∧
      RegularPair g (toGen ((pderiv 3)^[a] W)) Γ s e := by
  obtain ⟨a,ha,x,hx,hn⟩ := exact_exponent hd
  have hs := H.support i _ hW
  have hdeg : (toGen W).totalDegree ≤ 32160 := (in_bank H.box hs).1
  have hne : x ≠ 0 := fun h => hn (by rw [h]; exact dvd_zero _)
  have hsmall := exponent_bound hg hne a
  rw [← hx] at hsmall
  have hp : 32160 < K1.p := by decide
  have hap : a < K1.p := (hsmall.trans hdeg).trans_lt hp
  have hgp := (degreeOf_le_totalDegree g 3).trans_lt (hb.trans_lt (by decide : 386 < K1.p))
  have hnd : ¬ g ∣ (pderiv 3)^[a] (toGen W) := by
    rw [hx]
    exact Part41.exact_partial hg 3 (Part41.proper_partial hg.ne_zero 3 ht hgp) hap hn
  have hbq := in_bank H.box (partial_support H.down hs a)
  refine ⟨a, by omega,hap,?_⟩
  rw [partial_native]
  refine ⟨⟨hg, hg.isRelPrime_iff_not_dvd.mpr hnd, Nat.mul_le_mul hb hbq.1⟩,
    hbq,?_,_,partial_native W a,partial_weight hw a⟩
  intro γ hγ
  exact partial_order (by omega) (H.order i _ hW γ hγ).power

theorem RegularPair.select (h : RegularPair g q Γ s e) (he : 1 ≤ e)
    {γ : K1.K} (hγ : γ ∈ Γ) (hg : g ∈ point s γ) (hs : pderiv 3 g ∉ point s γ) :
    ∃ P ∈ components g q, P ≤ point s γ ∧ pderiv 3 g ∉ P := by
  letI : (point s γ).IsMaximal := nativeMark_maximal _
  have hq : q ∈ point s γ := (Ideal.pow_le_self (by omega : e ≠ 0)) (h.contact γ hγ)
  have inc : Ideal.span {g,q} ≤ point s γ := by
    rw [pair_eq]
    exact sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hg)
      ((Ideal.span_singleton_le_iff_mem _).mpr hq)
  obtain ⟨P,hP,hPM⟩ := Ideal.exists_minimalPrimes_le inc
  exact ⟨P,Ideal.mem_minimalPrimesFinset.mpr hP,hPM,fun h => hs (hPM h)⟩

#print axioms source_of_rows
#print axioms Source.from_generator
#print axioms RegularPair.select

end PointFactors

section Singular

open Koala6978.Jet4.Subcase2bCore (weightedTotalDegree_mul_eq totalDegree_mul_eq)
variable {Γ : Labels} {s : Messages} {U : Rows} {J : Part41.Columns}
    {b j n : ℕ} {f x y : NativeJets}

/-- Once a chart has been found on a prime of the original divisor,
the new proper pair is also minimal at this prime. -/
theorem Pair.rechart (h : Pair g q) (hm : (Ideal.span {g,q}).IsMinimalPrime P)
    (h' : Pair x y) (hx : x ∈ P) (hy : y ∈ P) : (Ideal.span {x,y}).IsMinimalPrime P := by
  letI := hm.isPrime
  have hi : Ideal.span {x,y} ≤ P := by
    rw [pair_eq]
    exact sup_le ((Ideal.span_singleton_le_iff_mem P).mpr hx)
      ((Ideal.span_singleton_le_iff_mem P).mpr hy)
  obtain ⟨A,ha,hAP⟩ := Ideal.exists_minimalPrimes_le hi
  letI := ha.isPrime
  obtain ⟨«Z»,hz,he⟩ := exists_lift hm.isPrime
  obtain ⟨B,hb,ho⟩ := exists_lift ha.isPrime
  have eq := Ideal.eq_of_le_of_height_le A hAP
    ((h.lift hm hz he).native_height.le.trans (h'.lift ha hb ho).native_height.ge)
  exact eq ▸ ha

theorem Slope.pair_derivative (w : Slope g b j) (hg : Irreducible g)
    (ht : 0 < g.degreeOf 3) :
    Pair g (pderiv 3 g) ∧ (pderiv 3 g).totalDegree ≤ b-1 ∧
      weightedTotalDegree Fin.val (pderiv 3 g) ≤ weightedTotalDegree Fin.val g - 3 := by
  have hdeg := w.total
  rw [weightedTotalDegree_one] at hdeg
  have h₁ := weightedTotalDegree_pderiv_le_sub (1 : Fin 4 → ℕ) 3 g
  rw [weightedTotalDegree_one, weightedTotalDegree_one, Pi.one_apply] at h₁
  have hp := (degreeOf_le_totalDegree g 3).trans_lt
    ((hdeg.trans w.cap).trans_lt (by decide : 386 < K1.p))
  exact ⟨⟨hg,hg.isRelPrime_iff_not_dvd.mpr (Part41.proper_partial hg.ne_zero 3 ht hp),
    Nat.mul_le_mul (hdeg.trans w.cap) (by have := w.cap; omega)⟩,
    h₁.trans (Nat.sub_le_sub_right hdeg 1),weightedTotalDegree_pderiv_le_sub Fin.val 3 g⟩

private theorem inside_factor (hp : P.IsPrime) (x : NativeJets) (hx : x ≠ 0) (h : x ∈ P) :
    ∃ f : NativeJets, Irreducible f ∧ f ∣ x ∧ f ∈ P := by
  induction x using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hx rfl).elim
  | h₂ x hu => exact (hp.ne_top (P.eq_top_of_isUnit_mem h hu)).elim
  | h₃ a b ha hb ih =>
    rcases hp.mem_or_mem h with hl | hr
    · exact ⟨b,hb.irreducible,dvd_mul_right b a,hl⟩
    obtain ⟨v,hv,hd,hm⟩ := ih ha hr
    exact ⟨v,hv,hd.trans (dvd_mul_left a b),hm⟩

private theorem iter_weight (w : Fin 4 → ℕ) (x : NativeJets) (n : ℕ) :
    weightedTotalDegree w ((pderiv 3)^[n] x) ≤ weightedTotalDegree w x := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (weightedTotalDegree_pderiv_le w _ _).trans ih

/-- The predecessor is chosen on the prime. Its factor stays regular
at every specialization avoiding the first nonvanishing derivative. -/
theorem predecessor (hp : P.IsPrime) (hx : x ∈ P) (hd : pderiv 3 x ∉ P) :
    ∃ f v : NativeJets, Irreducible f ∧ x = f*v ∧ f ∈ P ∧ v ∉ P ∧
      ∀ M : Surface, P ≤ M → pderiv 3 x ∉ M → pderiv 3 f ∉ M ∧ v ∉ M := by
  have hn : x ≠ 0 := fun h => hd (by rw [h,map_zero]; exact P.zero_mem)
  obtain ⟨f,hf,⟨v,he⟩,hfp⟩ := inside_factor hp x hn hx
  have aux (M : Surface) (hm : P ≤ M) (hs : pderiv 3 x ∉ M) :
      pderiv 3 f ∉ M ∧ v ∉ M := by
    rw [he, MvPolynomial.pderiv_mul] at hs
    have h₁ : pderiv 3 f * v ∉ M := by
      intro h
      apply hs
      have h' := M.mul_mem_right (pderiv 3 v) (hm hfp)
      convert M.add_mem h h' using 1 <;> ring
    exact ⟨fun h => h₁ (M.mul_mem_right _ h), fun h => h₁ (M.mul_mem_left _ h)⟩
  exact ⟨f,v,hf,he,hfp,(aux P le_rfl hd).2,aux⟩

/-- Either the whole top derivative string vanishes, or the result gives
the exact boundary equation and the regular predecessor chart. -/
theorem singular_charts (w : Slope g b j) (hg : Irreducible g)
    (ht : 0 < g.degreeOf 3)
    (hm : (Ideal.span {g,pderiv 3 g}).IsMinimalPrime P) :
    (∀ r : ℕ, (pderiv 3)^[r] g ∈ P) ∨
    ∃ (r : ℕ) (f v : NativeJets), 1 ≤ r ∧
      (∀ k ≤ r, (pderiv 3)^[k] g ∈ P) ∧
      (pderiv 3)^[r] g = f*v ∧ f ∈ P ∧ v ∉ P ∧
      (pderiv 3)^[r+1] g ∉ P ∧ pderiv 3 f ∉ P ∧
      (∀ M : Surface, P ≤ M → (pderiv 3)^[r+1] g ∉ M → pderiv 3 f ∉ M ∧ v ∉ M) ∧
      Slope f b j ∧ Pair f g ∧ (Ideal.span {f,g}).IsMinimalPrime P := by
  by_cases all : ∀ r : ℕ, (pderiv 3)^[r] g ∈ P
  · exact Or.inl all
  right
  push Not at all
  have h0 : g ∈ P := hm.le (Ideal.subset_span (by simp))
  have h1 : pderiv 3 g ∈ P := hm.le (Ideal.subset_span (by simp))
  have first : ∃ k : ℕ, (pderiv 3)^[k] g ∉ P ∧ ∀ l < k, (pderiv 3)^[l] g ∈ P := by
    refine ⟨Nat.find all, Nat.find_spec all, fun l hl => ?_⟩
    exact not_not.mp (Nat.find_min all hl)
  obtain ⟨k,hk,hprev⟩ := first
  cases k with
  | zero => exact (hk h0).elim
  | succ r =>
    have hr : 1 ≤ r := by
      by_contra! h
      have hz : r = 0 := by omega
      subst r
      exact hk h1
    rw [Function.iterate_succ_apply'] at hk
    obtain ⟨f,v,hf,he,hfp,hvp,reg⟩ :=
      predecessor hm.isPrime (hprev r (Nat.lt_succ_self _)) hk
    have hfn := (reg P le_rfl hk).1
    have hv0 : v ≠ 0 := fun hz => hvp (hz.symm ▸ P.zero_mem)
    have bound (u : Fin 4 → ℕ) :
        weightedTotalDegree u f ≤ weightedTotalDegree u g := by
      have h := iter_weight u g r
      rw [he,weightedTotalDegree_mul_eq u hf.ne_zero hv0] at h
      exact (Nat.le_add_right _ _).trans h
    have wf : Slope f b j := ⟨w.pos,w.cap,w.top,(bound 1).trans w.total,
      (bound Fin.val).trans w.index⟩
    have dg := w.total
    have df := wf.total
    rw [weightedTotalDegree_one] at dg df
    have rel : IsRelPrime f g := by
      apply hf.isRelPrime_iff_not_dvd.mpr
      rintro ⟨u,hu⟩
      have un : IsUnit u := (hg.isUnit_or_isUnit hu).resolve_left hf.not_isUnit
      rw [hu, MvPolynomial.pderiv_mul] at h1
      apply hfn
      apply (Ideal.unit_mul_mem_iff_mem P un).mp
      have h' := P.mul_mem_right (pderiv 3 u) hfp
      convert (P.sub_mem h1 h') using 1 <;> ring
    have alt : Pair f g := ⟨hf,rel,Nat.mul_le_mul (df.trans w.cap)
      ((dg.trans w.cap).trans (by decide))⟩
    have hpair := (w.pair_derivative hg ht).1
    refine ⟨r,f,v,hr,fun l hl => hprev l (by omega),he,hfp,hvp,?_,hfn,?_,wf,alt,
      hpair.rechart hm alt hfp h0⟩
    · rwa [Function.iterate_succ_apply']
    · rw [Function.iterate_succ_apply']
      exact reg

private theorem cost_one (hn : 1 ≤ n) {c : ℚ} (hc : 83 ≤ c) :
    4*(1 + 2*(n : ℚ)) ≤ c*n := by
  have ht : (1 : ℚ) ≤ n := by exact_mod_cast hn
  linarith only [ht,mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg n)]

private theorem Slope.flow_one (w : Slope f b j) (wx : Slope x b j)
    {k : ℕ} (hk : k ≤ n) : Part25.FitsSlope ((flow f)^[k] x) b (j+1) (1 + 2*n) := by
  have h : Part25.FitsSlope x b (j+1) 1 := by
    unfold Part25.FitsSlope
    rw [one_mul,one_mul]
    exact ⟨Nat.cast_le.mpr wx.total,Nat.cast_le.mpr wx.index⟩
  apply fits_step h
  · exact (flow_weight 1 (fun _ => w.pos) w.total x k).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk)) _)
  · exact (flow_weight Fin.val (fun i => (Nat.le_of_lt_succ i.isLt).trans w.top)
      w.index x k).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk)) _)

private theorem direct_cut (w : Slope f b j) (wx : Slope x b j) (hf : f ∈ P)
    (hx : x ∈ P) {k : ℕ} (hk : k ≤ n) (hn : 1 ≤ n) (hout : (flow f)^[k] x ∉ P) :
    Cut f P Γ s b (j+1) (q0 b j*n) 4 := by
  refine ⟨_,1,_,hout,by decide,?_,w.flow_one wx hk,?_,?_⟩
  · positivity
  · rw [Nat.cast_one, mul_one]
    exact cost_one hn (q0_lower w.pos w.cap j)
  · intro γ _ hp _
    exact Ideal.mem_sup_left (stable_iterate (flow_mul f) (flow_mark (hp hf))
      (by rw [pow_one]; exact hp hx) k)

/-- Singular payment at the original length n. The derivative used for
a split has order n' from the different pair (f,g). In particular the
proof does not multiply n and n' in the cost of the cutter. -/
theorem Source.singular (H : Source J U Γ s) (w : Slope g b j) (wf : Slope f b j)
    (hg : Irreducible g) (ht : 0 < g.degreeOf 3)
    (hm : (Ideal.span {g,pderiv 3 g}).IsMinimalPrime P)
    (alt : Pair f g) (ha : (Ideal.span {f,g}).IsMinimalPrime P) (hs : pderiv 3 f ∉ P) :
    Cut f P Γ s b (j+1) (q0 b j * mult g (pderiv 3 g) P) 4 ∨
      (Stable (flow f) P ∧ Survivor U P) := by
  letI := hm.isPrime
  have pair := (w.pair_derivative hg ht).1
  have hn := pair.positive hm
  have hf : f ∈ P := ha.le (Ideal.subset_span (by simp))
  have h0 : g ∈ P := hm.le (Ideal.subset_span (by simp))
  have h1 : pderiv 3 g ∈ P := hm.le (Ideal.subset_span (by simp))
  by_cases stable : Stable (flow f) P
  · obtain ⟨«Z»,i,a,_,hn',_,hout,br⟩ := alt.actual_dichotomy ha hs
    have hc := q0_lower w.pos w.cap j
    have hc0 : 0 ≤ q0 b j := by linarith only [hc]
    have hnq : (1 : ℚ) ≤ mult g (pderiv 3 g) P := by exact_mod_cast hn
    have big := le_mul_of_one_le_right hc0 hnq
    rcases br with nonsplit | split
    · by_cases keep : Retains U P
      · exact Or.inr ⟨stable,«Z»,a,nonsplit,keep⟩
      obtain ⟨x,hx,_,hb,hM,_⟩ := H.failed a keep
      exact Or.inl ⟨x,4,_,hx,by decide,hc0,fits_bank w.pos j hb,
        by push_cast; linarith only [big],fun γ hγ _ _ => Ideal.mem_sup_left (hM γ hγ)⟩
    left
    have hw : Part25.FitsSlope g b (j+1) 1 := by
      unfold Part25.FitsSlope
      rw [one_mul,one_mul]
      exact ⟨Nat.cast_le.mpr w.total,Nat.cast_le.mpr w.index⟩
    refine ⟨_,mult f g P,1+2*(mult f g P : ℚ),hout,hn',by positivity,?_,
      (cost_one hn' hc).trans (mul_le_mul_of_nonneg_right big (Nat.cast_nonneg _)),
      fun γ _ hp hfac => split_contact a hf split hp hfac⟩
    apply fits_step hw
    · exact (split.weight 1).trans
        (Nat.add_le_add_left (Nat.mul_le_mul (by omega) wf.total) _)
    · exact (split.weight Fin.val).trans
        (Nat.add_le_add_left (Nat.mul_le_mul (by omega) wf.index) _)
  obtain ⟨k,hk,cut⟩ := nonstable_pair hm.isPrime (pair.length_eq hm)
    (length_guard ((pair.bounded hm).trans pair.small)) (flow_mul f) stable
  left
  rcases cut with cut | cut
  · exact direct_cut wf w hf h0 hk hn cut
  · have wd : Slope (pderiv 3 g) b j := ⟨w.pos,w.cap,w.top,
      (weightedTotalDegree_pderiv_le 1 3 g).trans w.total,
      (weightedTotalDegree_pderiv_le Fin.val 3 g).trans w.index⟩
    exact direct_cut wf wd hf h1 hk hn cut

#print axioms singular_charts
#print axioms Source.singular

end Singular

section Merge

open Koala6978.Jet4.Subcase2bCore (Box4Submodule mem_box4Submodule_iff
  exists_notMem_biUnion_proper_submodules_infinite shape4_mul_eq)
open Koala6978.Jet4.Subcase2b (toGen_injective)
open K1_13_6 (separant Invariant)

variable {Γ Δ : Labels} {s : Messages} {U : Rows} {J : Part41.Columns}
    {γ : K1.K} {f : NativeJets}

def chartBox : Shape := ⟨386,168,51⟩

def Incidence (U : Rows) (s : Messages) (γ : K1.K) (P : Surface) : Prop :=
  Survivor U P ∧ P ≤ point s γ ∧
    ∃ g : NativeJets, g ∈ P ∧ InBox (shape4 g) chartBox ∧
      pderiv 3 g ∉ point s γ ∧ Stable (flow g) P

theorem transfer_stable (hp : P.IsPrime) (h : Stable (flow g) P)
    (hs : pderiv 3 g ∉ P) (hf : f ∈ P) : Stable (flow f) P := by
  intro x hx
  have e : pderiv 3 g * flow f x =
      pderiv 3 f * flow g x - pderiv 3 x * flow g f := by
    simp only [flow_apply]
    ring
  have m : pderiv 3 g * flow f x ∈ P := by
    rw [e]
    exact P.sub_mem (P.mul_mem_left _ (h _ hx)) (P.mul_mem_left _ (h _ hf))
  exact (hp.mem_or_mem m).resolve_left hs

private theorem commute_coeff99 (x : NativeJets) (i : Fin 4) :
    pderiv i (coeffD x) = coeffD (pderiv i x) := by
  have one : baseD 1 = 0 := by
    have e := baseD.leibniz 1 1
    simp only [one_mul,mul_one] at e
    exact (add_left_cancel (show baseD 1 + baseD 1 = baseD 1 + 0 from e.symm.trans (add_zero _).symm))
  have nat (n : ℕ) : baseD (n : GenericField) = 0 := by
    induction n with
    | zero => rw [Nat.cast_zero,baseD.map_zero]
    | succ n ih => rw [Nat.cast_succ,baseD.map_add,ih,one,zero_add]
  ext m
  rw [coeff_pderiv,coeff_coeffD,coeff_coeffD,coeff_pderiv,baseD.leibniz,
      baseD.map_add,nat,one]
  ring

private theorem commute_raw99 (x : NativeJets) (i : Fin 3) :
    pderiv i.succ (raw x) = raw (pderiv i.succ x) +
      C (((i.val+1 : ℕ) : GenericField)) * pderiv i.castSucc x := by
  unfold raw
  rw [map_add, commute_coeff99, map_sum]
  have eq (j : Fin 3) :
      pderiv i.succ (C (((j.val+1 : ℕ) : GenericField)) * MvPolynomial.X j.succ *
        pderiv j.castSucc x) =
      C (((j.val+1 : ℕ) : GenericField)) * MvPolynomial.X j.succ *
        pderiv j.castSucc (pderiv i.succ x) +
      if j = i then C (((j.val+1 : ℕ) : GenericField)) * pderiv j.castSucc x else 0 := by
    rw [pderiv_mul,pderiv_C_mul,pderiv_comm i.succ j.castSucc]
    by_cases h : j = i
    · subst j
      rw [ite_eq_left rfl,pderiv_X_self]
      ring
    · rw [ite_eq_right h,pderiv_X_of_ne (by exact fun e => h (Fin.succ_injective _ e))]
      ring
  simp_rw [eq]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' _ i]
  simp [add_assoc]

private theorem commute_flow99 (x g : NativeJets) (i : Fin 3) :
    pderiv i.succ (flow g x) = flow g (pderiv i.succ x) +
      (pderiv i.succ (pderiv 3 g) * raw x - pderiv i.succ (raw g) * pderiv 3 x) +
      pderiv 3 g * (C (((i.val+1 : ℕ) : GenericField)) * pderiv i.castSucc x) := by
  rw [flow_apply,map_sub,pderiv_mul,pderiv_mul,commute_raw99 x,
    pderiv_comm i.succ 3 x,flow_apply]
  ring

theorem transverse99 {P : Surface} {g : NativeJets} (hp : P.IsPrime)
    (h : Stable (flow g) P) (hs : pderiv 3 g ∉ P) (hg : g ∈ P)
    (sm : ∃ f f' : NativeJets, f ∈ P ∧ f' ∈ P ∧ ∃ j l : Fin 4,
      pderiv j f * pderiv l f' - pderiv l f * pderiv j f' ∉ P) :
    ∃ f f' : NativeJets, f ∈ P ∧ f' ∈ P ∧
      pderiv 2 f * pderiv 3 f' - pderiv 3 f * pderiv 2 f' ∉ P := by
  classical
  by_contra neg
  have two (x : NativeJets) (hx : x ∈ P) (h3 : pderiv 3 x ∈ P) : pderiv 2 x ∈ P := by
    have e : pderiv 2 x * pderiv 3 g - pderiv 3 x * pderiv 2 g ∈ P :=
      by_contra fun nt => neg ⟨x,g,hx,hg,nt⟩
    exact (hp.mem_or_mem ((P.sub_mem_iff_left (P.mul_mem_right _ h3)).mp e)).resolve_right hs
  have iff99 (x : NativeJets) (hx : x ∈ P) (h3 : pderiv 3 x ∈ P)
      (i : Fin 3) (hi : pderiv i.succ x ∈ P) :
      pderiv i.succ (flow g x) ∈ P ↔ pderiv i.castSucc x ∈ P := by
    have ha : raw x ∈ P := by
      have hh := h x hx
      rw [flow_apply] at hh
      exact (hp.mem_or_mem ((P.sub_mem_iff_left (P.mul_mem_left _ h3)).mp hh)).resolve_left hs
    let n := i.val + 1
    have hn : (n : GenericField) ≠ 0 := by
      intro he
      have hle : n < K1.p := by change i.val + 1 < 2130706433; omega
      exact hle.not_ge (Nat.le_of_dvd (show 0 < n by unfold n;omega)
        ((CharP.cast_eq_zero_iff GenericField K1.p n).mp he))
    have hc : (C (n : GenericField) : NativeJets) ∉ P := by
      intro hm
      exact hp.ne_top (P.eq_top_of_isUnit_mem hm ((isUnit_iff_ne_zero.mpr hn).map C))
    rw [commute_flow99, P.add_mem_iff_right (P.add_mem (h _ hi)
      (P.sub_mem (P.mul_mem_left _ ha) (P.mul_mem_left _ h3)))]
    exact ⟨fun hm => (hp.mem_or_mem ((hp.mem_or_mem hm).resolve_left hs)).resolve_left hc,
      fun hm => P.mul_mem_left _ (P.mul_mem_left _ hm)⟩
  have three99 (x : NativeJets) (hx : x ∈ P) (h3 : pderiv 3 x ∈ P) :
      pderiv 3 (flow g x) ∈ P := (iff99 x hx h3 2 h3).mpr (two x hx h3)
  have one99 (x : NativeJets) (hx : x ∈ P) (h3 : pderiv 3 x ∈ P) : pderiv 1 x ∈ P :=
    (iff99 x hx h3 1 (two x hx h3)).mp (two _ (h _ hx) (three99 x hx h3))
  have all (x : NativeJets) (hx : x ∈ P) (h3 : pderiv 3 x ∈ P) :
      ∀ j : Fin 4, pderiv j x ∈ P := by
    have h2 := two x hx h3
    have h1 := one99 x hx h3
    have e3 := three99 x hx h3
    have h0 : pderiv 0 x ∈ P := (iff99 x hx h3 0 h1).mp (one99 _ (h x hx) e3)
    intro j
    fin_cases j
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  have elim (f : NativeJets) (hf : f ∈ P) (i : Fin 4) :
      pderiv 3 g * pderiv i f - pderiv 3 f * pderiv i g ∈ P := by
    let x := pderiv 3 g * f - pderiv 3 f * g
    have hx : x ∈ P := P.sub_mem (P.mul_mem_left _ hf) (P.mul_mem_left _ hg)
    have calcx (j : Fin 4) : pderiv j x =
        (pderiv j (pderiv 3 g) * f - pderiv j (pderiv 3 f) * g) +
        (pderiv 3 g * pderiv j f - pderiv 3 f * pderiv j g) := by
      unfold x
      rw [map_sub,pderiv_mul,pderiv_mul]
      ring
    have ha (j : Fin 4) := P.sub_mem (P.mul_mem_left (pderiv j (pderiv 3 g)) hf)
      (P.mul_mem_left (pderiv j (pderiv 3 f)) hg)
    have hx3 : pderiv 3 x ∈ P := by
      rw [calcx, mul_comm (pderiv 3 f) (pderiv 3 g), sub_self, add_zero]
      exact ha _
    have hi := all x hx hx3 i
    rw [calcx] at hi
    exact (P.add_mem_iff_right (ha _)).mp hi
  obtain ⟨x,y,hx,hy,j,l,notin⟩ := sm
  apply notin
  have hxy : pderiv 3 g * (pderiv 3 g * (pderiv j x * pderiv l y - pderiv l x * pderiv j y)) ∈ P := by
    have a := P.sub_mem (P.mul_mem_left (pderiv 3 g * pderiv l y) (elim x hx j))
      (P.mul_mem_left (pderiv 3 g * pderiv j y) (elim x hx l))
    have b := P.sub_mem (P.mul_mem_left (pderiv 3 x * pderiv j g) (elim y hy l))
      (P.mul_mem_left (pderiv 3 x * pderiv l g) (elim y hy j))
    convert P.add_mem a b using 1
    ring
  exact (hp.mem_or_mem ((hp.mem_or_mem hxy).resolve_left hs)).resolve_left hs


private theorem combine_charts (inc : ∀ γ ∈ Δ, Incidence U s γ P) :
    ∃ x : NativeJets, x ∈ P ∧ InBox (shape4 x) chartBox ∧
      ∀ γ ∈ Δ, pderiv 3 x ∉ point s γ := by
  let V : Submodule GenericField NativeJets :=
    P.restrictScalars GenericField ⊓ Box4Submodule GenericField 386 168 51
  let d : V →ₗ[GenericField] NativeJets := (pderiv 3 : JetDerivation).toLinearMap.comp V.subtype
  let bad (γ : K1.K) := ((point s γ).restrictScalars GenericField).comap d
  have proper : ∀ γ ∈ Δ, bad γ ≠ ⊤ := by
    intro γ hγ ht
    obtain ⟨_,_,g,hg,hb,hs,_⟩ := inc γ hγ
    have hv : g ∈ V := ⟨hg,mem_box4Submodule_iff.mpr hb⟩
    have h : (⟨g,hv⟩ : V) ∈ bad γ := by rw [ht]; trivial
    exact hs h
  obtain ⟨x,hx⟩ := exists_notMem_biUnion_proper_submodules_infinite (k := GenericField) (V := ↥V) (ι := K1.K) Δ bad proper
  exact ⟨x.val,x.property.1,mem_box4Submodule_iff.mp x.property.2,hx⟩

private theorem row_factor (hp : P.IsPrime) (W : Row 4) (hn : W ≠ 0) (hm : toGen W ∈ P) :
    ∃ F : Row 4, Irreducible F ∧ F ∣ W ∧ toGen F ∈ P := by
  induction W using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hn rfl).elim
  | h₂ W hu => exact (hp.ne_top (P.eq_top_of_isUnit_mem hm (hu.map toGen))).elim
  | h₃ x y hx hy ih =>
    rw [map_mul] at hm
    rcases hp.mem_or_mem hm with hl | hr
    · exact ⟨y,hy.irreducible,dvd_mul_right y x,hl⟩
    obtain ⟨F,hF,hd,hP⟩ := ih hx hr
    exact ⟨F,hF,hd.trans (dvd_mul_left x y),hP⟩

theorem sep_native (F : Row 4) : toGen (separant F) = pderiv 3 (toGen F) := by
  simp only [toGen,separant,MvPolynomial.pderiv_map]

theorem Lift.row_mem (a : Lift P «Z») (F : Row 4) :
    toGeneric F ∈ «Z» ↔ toGen F ∈ P := by
  rw [← genToGeo_comp_toGen, ← Ideal.mem_comap, ← a.over] <;> rfl

/-- Clearing and factoring come after simultaneous avoidance. The same
physical factor is regular at every label, even for different input charts. -/
theorem joint_chart (ne : Δ.Nonempty) (inc : ∀ γ ∈ Δ, Incidence U s γ P) :
    ∃ F : Row 4, Irreducible F ∧ 1 ≤ (K1_13.shape F).t ∧
      InBox (K1_13.shape F) chartBox ∧ toGen F ∈ P ∧ toGen (separant F) ∉ P ∧
      Stable (flow (toGen F)) P ∧ ∀ γ ∈ Δ, K1_13.atJet (separant F) (extend (s γ)) ≠ 0 := by
  obtain ⟨γ,hγ⟩ := ne
  obtain ⟨keep,hpm,g,_,_,hs,stab⟩ := inc γ hγ
  obtain ⟨x,hx,hbox,hreg⟩ := combine_charts inc
  obtain ⟨u,W,hu,hW,hshape⟩ := clear_unit x
  have mem : toGen W ∈ P := by rw [hW]; exact P.mul_mem_left _ hx
  have reg (δ : K1.K) (hδ : δ ∈ Δ) : pderiv 3 (toGen W) ∉ point s δ := by
    have hi := (inc δ hδ).2.1
    rw [hW, MvPolynomial.pderiv_mul]
    intro bad
    have h : u * pderiv 3 x ∈ point s δ := by
      have hh := (point s δ).mul_mem_left (pderiv 3 u) (hi hx)
      convert (point s δ).sub_mem bad hh using 1 <;> ring
    exact hreg δ hδ ((Ideal.unit_mul_mem_iff_mem _ hu).mp h)
  have hW0 : W ≠ 0 := fun hz => reg γ hγ
    (by rw [hz,map_zero,map_zero]; exact (point s γ).zero_mem)
  obtain ⟨F,hF,⟨V,he⟩,hfp⟩ := row_factor keep.prime W hW0 mem
  have hv : V ≠ 0 := fun hz => hW0 (by rw [he,hz,mul_zero])
  have regF (δ : K1.K) (hδ : δ ∈ Δ) : toGen (separant F) ∉ point s δ := by
    rw [sep_native]
    intro bad
    apply reg δ hδ
    rw [he,map_mul,MvPolynomial.pderiv_mul]
    have ha := (point s δ).mul_mem_right (toGen V) bad
    have hb := (point s δ).mul_mem_right (pderiv 3 (toGen V)) ((inc δ hδ).2.1 hfp)
    convert (point s δ).add_mem ha hb using 1 <;> ring
  have ho : toGen (separant F) ∉ P := fun h => regF γ hγ (hpm h)
  have top : 1 ≤ (K1_13.shape F).t := by
    change 1 ≤ F.degreeOf 3
    by_contra! h
    have h₀ : 3 ∉ F.vars := fun h' =>
      (mem_vars_iff_degreeOf_ne_zero.mp h') (by omega)
    apply ho
    rw [separant,pderiv_eq_zero_of_notMem_vars h₀,map_zero]
    exact P.zero_mem
  have box : InBox (K1_13.shape F) chartBox := by
    rw [← hshape, he] at hbox
    have hsum := shape4_mul_eq
      ((map_ne_zero_iff _ toGen_injective).mpr hF.ne_zero)
      ((map_ne_zero_iff _ toGen_injective).mpr hv)
    rw [← map_mul,shape4_toGen,shape4_toGen,shape4_toGen] at hsum
    unfold InBox at hbox ⊢
    exact ⟨by omega,by omega,by omega⟩
  refine ⟨F,hF,top,box,hfp,ho,
    transfer_stable keep.prime stab (fun h => hs (hpm h)) hfp,?_⟩
  intro δ hδ h
  exact regF δ hδ ((native_mark_row _ _).mpr h)

/-- This is the part of the geometric surface data obtained before
continuation and the secondary curve exclusions. -/
theorem joint_geometric (ne : Δ.Nonempty) (inc : ∀ γ ∈ Δ, Incidence U s γ P) :
    ∃ (F : Row 4) («Z» : Ideal GeoJets), Lift P «Z» ∧ P.map extendJets = «Z» ∧
      (∀ γ ∈ Δ, «Z» ≤ markIdeal (extend (s γ))) ∧
      Irreducible F ∧ 1 ≤ (K1_13.shape F).t ∧ InBox (K1_13.shape F) chartBox ∧
      toGeneric F ∈ «Z» ∧ toGeneric (separant F) ∉ «Z» ∧ Invariant F «Z» ∧
      ∀ γ ∈ Δ, K1_13.atJet (separant F) (extend (s γ)) ≠ 0 := by
  obtain ⟨F,hf,ht,hb,hp,hs,stable,reg⟩ := joint_chart ne inc
  obtain ⟨γ,hγ⟩ := ne
  obtain ⟨«Z»,a,he,_⟩ := (inc γ hγ).1
  refine ⟨F,«Z»,a,he,?_,hf,ht,hb,(a.row_mem F).mpr hp,
    fun h => hs ((a.row_mem _).mp h),?_,reg⟩
  · intro δ hδ
    exact branch_through_mark (a.over.le.trans (inc δ hδ).2.1)
  · exact stable_chart a hp stable (u := 1) (one_mul _).symm

variable {ι : Type*} {I : Finset ι}

/-- The three lists can respectively come from a regular pair, a singular
pair and a lower graph. Their union is taken in the type of native ideals. -/
def groups (I : Finset ι) (A B C : ι → Finset Surface) : Finset Surface :=
  I.biUnion fun i => A i ∪ B i ∪ C i

theorem groups_bound (A B C : ι → Finset Surface) (b : ι → ℕ)
    (hA : ∀ i ∈ I, (A i).card ≤ b i*32160)
    (hB : ∀ i ∈ I, (B i).card ≤ b i * (b i - 1))
    (hC : ∀ i ∈ I, (C i).card ≤ b i * (b i + 1))
    (either : ∀ i ∈ I, B i = ∅ ∨ C i = ∅) :
    (groups I A B C).card ≤ ∑ i ∈ I, b i * (Part27.totalCap + b i + 1) := by
  unfold groups
  refine Finset.card_biUnion_le.trans (Finset.sum_le_sum ?_)
  intro i hi
  have h : (B i).card + (C i).card ≤ b i * (b i + 1) := by
    rcases either i hi with he | he
    · rw [he,card_empty,zero_add]
      exact hC i hi
    rw [he,card_empty,add_zero]
    exact (hB i hi).trans (Nat.mul_le_mul_left _ (by omega))
  refine (card_union_le _ _).trans ((Nat.add_le_add_right (card_union_le _ _) _).trans ?_)
  rw [Nat.add_assoc, Nat.add_assoc Part27.totalCap, Nat.mul_add]
  exact Nat.add_le_add (hA i hi) h

/-- A family of proper native pairs automatically gives the degree
condition in any of the three slots, even with repeated primes. -/
theorem components_bound (g q : ι → NativeJets) (b d : ι → ℕ)
    (h : ∀ i ∈ I, Pair (g i) (q i)) (hg : ∀ i ∈ I, (g i).totalDegree ≤ b i)
    (hq : ∀ i ∈ I, (q i).totalDegree ≤ d i) :
    ∀ i ∈ I, (components (g i) (q i)).card ≤ b i * d i :=
  fun i hi => (h i hi).count.trans (Nat.mul_le_mul (hg i hi) (hq i hi))

theorem Source.assign (H : Source J U Γ s) (A : Finset Surface)
    (cover : ∀ γ ∈ Δ, ∃ P ∈ A, Incidence U s γ P) :
    ∃ (T : Finset Surface) (bin : Surface → Labels) (keep : ∀ P ∈ T, Survivor U P),
      T ⊆ A ∧ Δ.card ≤ A.card + ∑ P ∈ T, (bin P).card ∧
      (∀ P ∈ T, 2 ≤ (bin P).card ∧ ∀ γ ∈ bin P, γ ∈ Δ ∧ Incidence U s γ P) ∧
      (∀ P Q, P ≠ Q → Disjoint (bin P) (bin Q)) ∧
      Part41.AdditiveOrders (family (fun P => (bin P).card) keep) ∧
      (∀ i, U i ≤ Part41.layer (family (fun P => (bin P).card) keep) J (i-3)) ∧
      ∃ W G : NativeJets, W ≠ 0 ∧ InBox (shape4 W) Part41.bank ∧
        Part41.OnAll (family (fun P => (bin P).card) keep) 399 W ∧
        G ≠ 0 ∧ InBox (shape4 G) ⟨161,69,21⟩ ∧ ∀ P ∈ T, G ∈ P := by
  obtain ⟨T,bin,sub,card,assigned,dis⟩ := Part27.retained_assignment Δ A (Incidence U s) cover
  have keep : ∀ P ∈ T, Survivor U P := by
    intro P hp
    obtain ⟨hc,hb⟩ := assigned P hp
    obtain ⟨γ,hγ⟩ := Finset.card_pos.mp (by omega : 0 < (bin P).card)
    exact (hb γ hγ).2.1
  exact ⟨T,bin,keep,sub,card,assigned,dis,family_additive _ keep,
    H.layers _ keep,H.blocks _ keep⟩

#print axioms joint_geometric
#print axioms groups_bound
#print axioms Source.assign

end Merge

section RegularPartition

variable {Γ Δ : Labels} {s : Messages} {U : Rows} {J : Part41.Columns}
    {b j e : ℕ}

/-- All labels on a removable component are deleted, including labels
also lying on other components. No order of the primes is needed. -/
def removed (g q : NativeJets) (Γ Δ : Labels) (s : Messages) (b j e : ℕ) : Labels :=
  (components g q).biUnion fun P =>
    Δ.filter fun γ => P ≤ point s γ ∧
      Cut g P Γ s b (j+1) ((q0 b j+2)*mult g q P) ((e : ℚ)-1)

theorem RegularPair.remaining (h : RegularPair g q Γ s e) (H : Source J U Γ s)
    (w : Slope g b j) (hb : InBox (shape4 g) chartBox) (he : 5 ≤ e)
    (sub : Δ ⊆ Γ) (reg : ∀ γ ∈ Δ, g ∈ point s γ ∧ pderiv 3 g ∉ point s γ) :
    ∀ γ ∈ Δ \ removed g q Γ Δ s b j e,
      ∃ P ∈ components g q, Incidence U s γ P ∧
        3 ≤ mult g q P ∧ e < 2*mult g q P ∧ Stable (flow g) P := by
  intro γ hγ
  obtain ⟨hin,hout⟩ := mem_sdiff.mp hγ
  obtain ⟨hg,hs⟩ := reg γ hin
  obtain ⟨P,hp,hpm,hsp⟩ := h.select (by omega) (sub hin) hg hs
  have hm := Ideal.mem_minimalPrimesFinset.mp hp
  rcases H.regular h.toPair w h.box he h.contact hm hsp with cut | ⟨hl,hn,st,keep⟩
  · exact (hout (mem_biUnion.mpr ⟨P,hp,mem_filter.mpr ⟨hin,hpm,cut⟩⟩)).elim
  exact ⟨P,hp,⟨keep,hpm,g,hm.le (Ideal.subset_span (by simp)),hb,hs,st⟩,hn,hl,st⟩

/-- The mixed size is left symbolic here. The section hypothesis is the
ordinary proper-section estimate at a selected prime and a subfamily.
The total uses native multiplicity exactly once. -/
theorem removed_bound (w : Slope g b j) (he : 5 ≤ e) (sub : Δ ⊆ Γ)
    (fac : ∀ γ ∈ Δ, FactorialAt g (extend (s γ)))
    (mass : Surface → ℚ) (hm : ∀ P ∈ components g q, 0 ≤ mass P)
    (site : ∀ P ∈ components g q, ∀ L ⊆ Δ, (∀ γ ∈ L, P ≤ point s γ) →
      Part25.SectionEstimate P L s b (j+1) (mass P)) :
    ((removed g q Γ Δ s b j e).card : ℚ) ≤
      2*Part25.lowLambda*(q0 b j+2) / ((e : ℚ)-1) *
        ∑ P ∈ components g q, (mult g q P : ℚ) * mass P := by
  let piece (P : Surface) := Δ.filter fun γ => P ≤ point s γ ∧
    Cut g P Γ s b (j+1) ((q0 b j+2)*mult g q P) ((e : ℚ)-1)
  have hu : 0 < (e : ℚ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < e by omega))
  have hc : 0 ≤ q0 b j := le_trans (by norm_num : (0 : ℚ) ≤ 83) (q0_lower w.pos w.cap j)
  have hl : 0 ≤ Part25.lowLambda := by unfold Part25.lowLambda; positivity
  have sum : (removed g q Γ Δ s b j e).card ≤ ∑ P ∈ components g q, (piece P).card :=
    Finset.card_biUnion_le
  have sum' := (Nat.cast_le (α := ℚ)).mpr sum
  rw [Nat.cast_sum] at sum'
  rw [Finset.mul_sum]
  refine sum'.trans (sum_le_sum ?_)
  intro P hP
  have hm' := hm P hP
  rcases (piece P).eq_empty_or_nonempty with empty | ne
  · rw [empty,card_empty,Nat.cast_zero]
    positivity
  obtain ⟨γ,hγ⟩ := ne
  have cut := (mem_filter.mp hγ).2.2
  have hsub : piece P ⊆ Δ := filter_subset _ _
  have hit : ∀ δ ∈ piece P, P ≤ point s δ := fun _ h => (mem_filter.mp h).2.1
  refine (cut.charge hu (hsub.trans sub) hit (fun δ h => fac δ (hsub h))
    hm' (site P hP _ hsub hit)).trans_eq ?_
  ring

/-- From a row witnessing the delay to the simultaneous filtration on
the actual remaining primes of this factor. Stable integration can
discard further labels by taking a subset L before assignment. -/
theorem Source.regular_factor (H : Source J U Γ s) (w : Slope g b j) (hg : Irreducible g)
    (hb : InBox (shape4 g) chartBox) (ht : 0 < g.degreeOf 3) (he : 5 ≤ e)
    {i : ℕ} {W : Row 4} (hW : toGen W ∈ U i) (hw : K1_13.TrueWeightLE W 4314359999)
    (hd : ¬ g^(i-(e-1)) ∣ toGen W) (sub : Δ ⊆ Γ)
    (reg : ∀ γ ∈ Δ, g ∈ point s γ ∧ pderiv 3 g ∉ point s γ) :
    ∃ q : NativeJets, RegularPair g q Γ s e ∧ (components g q).card ≤ b*32160 ∧
      ∀ L ⊆ Δ \ removed g q Γ Δ s b j e,
        ∃ (T : Finset Surface) (bin : Surface → Labels) (keep : ∀ P ∈ T, Survivor U P),
          T ⊆ components g q ∧ L.card ≤ b*32160 + ∑ P ∈ T, (bin P).card ∧
          (∀ P ∈ T, 2 ≤ (bin P).card ∧ ∀ γ ∈ bin P, γ ∈ L ∧ Incidence U s γ P) ∧
          (∀ P Q, P ≠ Q → Disjoint (bin P) (bin Q)) ∧
          ∃ W G : NativeJets, W ≠ 0 ∧ InBox (shape4 W) Part41.bank ∧
            Part41.OnAll (family (fun P => (bin P).card) keep) 399 W ∧
            G ≠ 0 ∧ InBox (shape4 G) ⟨161,69,21⟩ ∧ ∀ P ∈ T, G ∈ P := by
  have hdeg := w.total
  rw [weightedTotalDegree_one] at hdeg
  obtain ⟨a,_,_,h⟩ := H.from_generator hg (hdeg.trans w.cap) ht hW hw (by omega) hd
  let q := toGen ((pderiv 3)^[a] W)
  have bound : (components g q).card ≤ b * 32160 :=
    h.toPair.count.trans (Nat.mul_le_mul hdeg h.box.1)
  refine ⟨q,h,bound,?_⟩
  intro L hl
  have cov : ∀ γ ∈ L, ∃ P ∈ components g q, Incidence U s γ P := by
    intro γ hγ
    obtain ⟨P,hP,inc,_⟩ := h.remaining H w hb he sub reg γ (hl hγ)
    exact ⟨P,hP,inc⟩
  obtain ⟨T,bin,keep,sub',card,assigned,dis,_,_,block⟩ := H.assign _ cov
  exact ⟨T,bin,keep,sub',card.trans (Nat.add_le_add_right bound _),assigned,dis,block⟩

#print axioms RegularPair.remaining
#print axioms removed_bound
#print axioms Source.regular_factor

end RegularPartition

section SimpleLength

variable {D : Diff} {A : Surface}

abbrev localLength (A P : Surface) (hp : P.IsPrime) :=
  @Koala6978.Jet4.AlgGeo.cycleLength NativeJets _ A P hp

/-- The local saturation at a simple component is its prime. -/
theorem simple_saturates (hp : P.IsPrime) (hl : localLength A P hp = 1) :
    ∀ x ∈ P, ∃ d ∉ P, d*x ∈ A := by
  letI := hp
  intro x hx
  obtain ⟨s,hs,hm⟩ := clear_pow_of_length A P (n := 1) (by rw [Nat.cast_one]; exact hl) hx
  exact ⟨s,hs,by simpa only [pow_one] using hm⟩

theorem simple_stable (hp : P.IsPrime) (hl : localLength A P hp = 1)
    (hd : ProductRule D) (h : ∀ x ∈ A, D x ∈ P) : Stable D P := by
  intro x hx
  obtain ⟨d,hdp,hm⟩ := simple_saturates hp hl x hx
  have m := h _ hm
  rw [hd d x] at m
  exact (hp.mem_or_mem ((P.add_mem_iff_right (P.mul_mem_left _ hx)).mp m)).resolve_left hdp

/-- Transverse intersection at P forces one unit of native length.
The second entry is the chart and can be reducible. -/
theorem Pair.transverse (h : Pair g q) (hm : (Ideal.span {g,q}).IsMinimalPrime P)
    (hs : pderiv 3 q ∉ P) (i : Fin 4) (hd : tangent q i g ∉ P) :
    mult g q P = 1 := by
  have hg : g ∈ P := hm.le (Ideal.subset_span (by simp))
  have hq : q ∈ P := hm.le (Ideal.subset_span (by simp))
  have hl : pairLength P hm.isPrime q g = (mult g q P : ℕ∞) := by
    change localLength (Ideal.span {q,g}) P hm.isPrime = _
    rw [Set.pair_comm]
    exact h.length_eq hm
  obtain ⟨t,ht,_,form⟩ := parameter_of_length hm.isPrime hq hg h.proper.symm hs hl
    (tangent q i) (tangent_chart q i) ⟨g,hg,hd⟩
  refine le_antisymm ?_ (h.positive hm)
  by_contra! hlarge
  obtain ⟨d,hdp,hprod⟩ := form.order ht
  have h₂ : d*g ∈ contact P q (1+1) :=
    (show contact P q (mult g q P) ≤ contact P q (1+1) from
      sup_le_sup (Ideal.pow_le_pow_right hlarge) le_rfl) hprod
  have h₁ := deriv_contact (tangent q i) (tangent_chart q i) h₂
  have hmem : tangent q i (d*g) ∈ P :=
    (show contact P q 1 ≤ P from
      sup_le (by rw [pow_one]) ((Ideal.span_singleton_le_iff_mem P).mpr hq)) h₁
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul] at hmem
  exact hd ((hm.isPrime.mem_or_mem
    ((P.add_mem_iff_left (P.mul_mem_right _ hg)).mp hmem)).resolve_left hdp)

/-- At a transverse mark the assigned split cutter would have to be
both a unit and an element of the marked maximal ideal. -/
theorem Pair.transverse_nonsplit (h : Pair g q) (hm : (Ideal.span {g,q}).IsMinimalPrime P)
    {S : Polynomial Geom} (hi : P ≤ nativeMark S) (hs : pderiv 3 q ∉ nativeMark S)
    (i : Fin 4) (hd : tangent q i g ∉ nativeMark S) (fac : FactorialAt q S) :
    ∃ «Z», Lift P «Z» ∧ P.map extendJets = «Z» := by
  have hg : g ∈ P := hm.le (Ideal.subset_span (by simp))
  have hq : q ∈ P := hm.le (Ideal.subset_span (by simp))
  have hs' : pderiv 3 q ∉ P := fun h => hs (hi h)
  have hd' : tangent q i g ∉ P := fun h => hd (hi h)
  obtain ⟨«Z»,hz,ho⟩ := exists_lift hm.isPrime
  have a := h.lift hm hz ho
  have hm' : (Ideal.span {q,g}).IsMinimalPrime P := by rw [Set.pair_comm]; exact hm
  have hl : pairLength P hm'.isPrime q g = ((1 : ℕ) : ℕ∞) := by
    change localLength (Ideal.span {q,g}) P hm.isPrime = _
    rw [Set.pair_comm, ← h.transverse hm hs' i hd']
    exact h.length_eq hm
  refine ⟨«Z»,a,?_⟩
  rcases assigned_dichotomy hm' h.proper.symm hs' hl (by decide) i ⟨g,hg,hd'⟩ hz ho with e | cut
  · exact e
  have bad := split_contact a hq cut hi fac
  rw [pow_one, sup_eq_left.mpr hi] at bad
  exact (hd bad).elim

theorem Pair.graph_stable (h : Pair g q) (hm : (Ideal.span {g,q}).IsMinimalPrime P)
    (hs : pderiv 3 q ∉ P) (hd : pderiv 2 g ∉ P)
    (h₃ : pderiv 3 g = 0) (hq : q = raw g) :
    mult g q P = 1 ∧ Stable (flow q) P := by
  have ht : tangent q 2 g ∉ P := by
    rw [tangent_apply,h₃,mul_zero,sub_zero]
    exact hm.isPrime.mul_notMem hs hd
  have one := h.transverse hm hs 2 ht
  have hl : localLength (Ideal.span {g,q}) P hm.isPrime = 1 := by
    have hh := h.length_eq hm
    rw [one,Nat.cast_one] at hh
    exact hh
  refine ⟨one,simple_stable hm.isPrime hl (flow_mul q) ?_⟩
  have mg : g ∈ P := hm.le (Ideal.subset_span (by simp))
  have mq : q ∈ P := hm.le (Ideal.subset_span (by simp))
  have hfg : flow q g ∈ P := by
    rw [flow_apply,h₃,mul_zero,sub_zero,← hq]
    exact P.mul_mem_left _ mq
  intro x hx
  obtain ⟨u,v,he⟩ := Ideal.mem_span_pair.mp hx
  rw [← he,map_add,flow_mul q u g,flow_mul q v q,flow_self,mul_zero,add_zero]
  exact P.add_mem (P.add_mem (P.mul_mem_left _ mg) (P.mul_mem_left _ hfg))
    (P.mul_mem_left _ mq)

#print axioms simple_stable
#print axioms Pair.transverse
#print axioms Pair.transverse_nonsplit
#print axioms Pair.graph_stable

end SimpleLength

section LowerGraph

open Koala6978.Jet4.Subcase2bSing (shape_lowerFlow_le separant_lowerFlow_mem_iff)
open K1_13_7_2 (liftLower lowerFlow eval_liftLower)
open K1_13_6 (separant partialFlow)

variable {Γ : Labels} {s : Messages} {U : Rows} {J : Part41.Columns} {b j : ℕ}

private theorem unpadded (hb : 0 < b) (hj : 1 ≤ j) (hx : InBox (shape4 g) Part41.bank) :
    Part25.FitsSlope g b j (q0 b j) := by
  refine ⟨(fits_bank hb j hx).1, ?_⟩
  have hi : ((weightedTotalDegree Fin.val g : ℕ) : ℚ) ≤ 13920 := by
    exact_mod_cast (show weightedTotalDegree Fin.val g ≤ 13920 from hx.2.1)
  have hq : 13920 / (j : ℚ) ≤ q0 b j := by
    unfold q0
    rw [max_eq_right hj]
    exact le_max_right _ _
  exact hi.trans ((div_le_iff₀ (Nat.cast_pos.mpr hj : (0 : ℚ) < j)).mp hq)

/-- A regular lower graph has no nonstable or split alternative. The
failure cutter fits the original index cap j with no increase. -/
theorem Source.graph (H : Source J U Γ s) (h : Pair g q)
    (hm : (Ideal.span {g,q}).IsMinimalPrime P) {γ : K1.K} (hi : P ≤ point s γ)
    (h₃ : pderiv 3 g = 0) (hq : q = raw g) (hbox : InBox (shape4 q) chartBox)
    (hd : pderiv 2 g ∉ point s γ) (hs : pderiv 3 q ∉ point s γ)
    (fac : FactorialAt q (extend (s γ))) (hb : 0 < b) (hc : b ≤ 386) (hj : 1 ≤ j) :
    mult g q P = 1 ∧
      (Cut q P Γ s b j (q0 b j) 4 ∨ Incidence U s γ P) := by
  letI := hm.isPrime
  have ht : tangent q 2 g ∉ point s γ := by
    rw [tangent_apply,h₃,mul_zero,sub_zero]
    exact (nativeMark_maximal _).isPrime.mul_notMem hs hd
  obtain ⟨one,st⟩ := h.graph_stable hm (fun h => hs (hi h)) (fun h => hd (hi h)) h₃ hq
  obtain ⟨«Z»,a,eq⟩ := h.transverse_nonsplit hm hi hs 2 ht fac
  refine ⟨one,?_⟩
  by_cases hr : Retains U P
  · exact Or.inr ⟨⟨«Z»,a,eq,hr⟩,hi,q,hm.le (Ideal.subset_span (by simp)),hbox,hs,st⟩
  obtain ⟨x,hx,_,hw,hM,_⟩ := H.failed a hr
  exact Or.inl ⟨x,4,q0 b j,hx,by decide,
    (show (0 : ℚ) ≤ 83 by norm_num).trans (q0_lower hb hc j),
    unpadded hb hj hw,by push_cast; exact (mul_comm _ _).le,
    fun δ hδ _ _ => Ideal.mem_sup_left (hM δ hδ)⟩

theorem lower_row {F : Row 3} {S : Polynomial Geom}
    (hf : K1_13.atJet F S = 0) (hd : K1_13.atJet (pderiv 2 F) S ≠ 0) :
    toGen (liftLower F) ∈ nativeMark S ∧
    toGen (lowerFlow F) ∈ nativeMark S ∧
    pderiv 3 (toGen (liftLower F)) = 0 ∧
    pderiv 2 (toGen (liftLower F)) ∉ nativeMark S ∧
    pderiv 3 (toGen (lowerFlow F)) ∉ nativeMark S ∧
    toGen (lowerFlow F) = raw (toGen (liftLower F)) := by
  have h₃ : separant (liftLower F) = 0 := by
    apply MvPolynomial.pderiv_eq_zero_of_notMem_vars
    intro hv
    obtain ⟨i,_,hi⟩ := MvPolynomial.mem_vars_rename Fin.castSucc F hv
    exact Fin.castSucc_ne_last i hi
  have h₀ : K1_13.atJet (liftLower F) S = 0 := by rw [eval_liftLower,hf]
  have h₁ : K1_13.atJet (lowerFlow F) S = 0 := by
    let t : Row 4 := MvPolynomial.X 3 - C (Polynomial.hasseDeriv 3 S)
    have ht : K1_13.atJet t S = 0 := by simp [t,K1_13.atJet,K1_13.jet]
    have hr : K1_13_7.RegularAt t S := by
      unfold K1_13_7.RegularAt
      have eq : pderiv (3 : Fin 4) t = 1 := by simp [t,MvPolynomial.pderiv_X]
      rw [eq]
      simp [K1_13.atJet]
    exact K1_13_7_2.eval_lowerFlow ht hr hf
  have h₂ : pderiv (2 : Fin 4) (liftLower F) = liftLower (pderiv 2 F) := by
    exact pderiv_rename (Fin.castSucc_injective 3) (2 : Fin 3) F
  refine ⟨(native_mark_row _ _).mpr h₀,(native_mark_row _ _).mpr h₁,
    by rw [← sep_native,h₃,map_zero],?_,?_,(raw_toGen _).symm⟩
  · have eq : pderiv 2 (toGen (liftLower F)) = toGen (liftLower (pderiv 2 F)) := by
      rw [← h₂]
      simp only [toGen,MvPolynomial.pderiv_map]
    rw [eq,native_mark_row,eval_liftLower]
    exact hd
  · rw [← sep_native,native_mark_row,← K1_13_6_1.mem_markIdeal,
      separant_lowerFlow_mem_iff (P := markIdeal S) (RingHom.ker_isPrime (K1_13_6.evalGeneric S)) F,
      K1_13_6_1.mem_markIdeal,eval_liftLower]
    exact hd

/-- Select the actual component on the differentiated graph row. -/
theorem Source.lower_row_selection (H : Source J U Γ s) {F : Row 3}
    (hb : 1 ≤ b) (hc : b ≤ 386) (hj : 2 ≤ j) (hj' : j ≤ 167)
    (hFb : F.totalDegree ≤ b) (hFj : K1_13.indexDegree F ≤ j)
    (hir : Irreducible (toGen (liftLower F))) {γ : K1.K}
    (hf : K1_13.atJet F (extend (s γ)) = 0) (hd : K1_13.atJet (pderiv 2 F) (extend (s γ)) ≠ 0)
    (fac : FactorialAt (toGen (lowerFlow F)) (extend (s γ))) :
    let g := toGen (liftLower F)
    let q := toGen (lowerFlow F)
    Pair g q ∧ (components g q).card ≤ b*(b+1) ∧
      ∃ P ∈ components g q, P ≤ point s γ ∧ mult g q P = 1 ∧
        (Cut q P Γ s b j (q0 b j) 4 ∨ Incidence U s γ P) := by
  let g := toGen (liftLower F)
  let q := toGen (lowerFlow F)
  obtain ⟨hg,hq,h₃,h₂,hs,eq⟩ := lower_row hf hd
  have box : InBox (shape4 q) ⟨b,j+1,1⟩ := by
    rw [show q = toGen (lowerFlow F) from rfl,shape4_toGen]
    exact shape_lowerFlow_le hb hj hFb hFj
  have bg : g.totalDegree ≤ b := by
    change (shape4 (toGen (liftLower F))).b ≤ b
    rw [shape4_toGen]
    change (rename Fin.castSucc F).totalDegree ≤ b
    exact (MvPolynomial.totalDegree_rename_le _ _).trans hFb
  have bq : q.totalDegree ≤ b := box.1
  have rel : IsRelPrime g q := by
    apply hir.isRelPrime_iff_not_dvd.mpr
    rintro ⟨x,hx⟩
    apply hs
    change pderiv 3 q ∈ point s γ
    rw [hx,MvPolynomial.pderiv_mul,h₃]
    convert (point s γ).mul_mem_right (pderiv 3 x) hg using 1 <;> ring
  have pair : Pair g q := ⟨hir,rel,Nat.mul_le_mul (bg.trans hc)
    ((bq.trans hc).trans (by decide))⟩
  letI : (point s γ).IsMaximal := nativeMark_maximal _
  have hi : Ideal.span {g,q} ≤ point s γ := by
    rw [pair_eq]
    exact sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hg)
      ((Ideal.span_singleton_le_iff_mem _).mpr hq)
  obtain ⟨P,hm,hPM⟩ := Ideal.exists_minimalPrimes_le hi
  exact ⟨pair,pair.count.trans (Nat.mul_le_mul bg (bq.trans (Nat.le_succ _))),
    P,Ideal.mem_minimalPrimesFinset.mpr hm,hPM,
    H.graph pair hm hPM h₃ eq ⟨bq.trans hc,box.2.1.trans (by change j+1 ≤ 168; omega),
      box.2.2.trans (by decide : 1 ≤ 51)⟩ h₂ hs fac hb hc (by omega)⟩

#print axioms Source.graph
#print axioms Source.lower_row_selection

end LowerGraph

section Secondary

open K1_13_6 (Invariant separant membershipTest nextTest jetNumerator divisorIdeal)
open K1_13_6_3 (SimpleCut)
open Koala6978.Jet4.Subcase2b (invariant_and_jet_transfer_2b)

variable {A B : Surface} {«Y» : Ideal GeoJets} {F G : Row 4}
    {U : Rows} {s : Messages} {γ : K1.K}

section Descent

attribute [local instance] MvPolynomial.algebraMvPolynomial

/-- Faithful flatness at the chosen prime reflects the maximal-ideal
equality. Only the case of length one is needed for this descent. -/
theorem descend_one (hy : «Y».IsPrime) (hi : A.map extendJets ≤ «Y»)
    (hone : cycleLength (A.map extendJets) «Y» hy = 1) :
    localLength A («Y».comap extendJets) (hy.comap extendJets) = 1 := by
  letI := hy
  let B := «Y».comap extendJets
  letI : B.IsPrime := hy.comap extendJets
  let L := Localization.AtPrime B
  let R := Localization.AtPrime «Y»
  let j := algebraMap NativeJets L
  let k := algebraMap GeoJets R
  let f := Localization.localRingHom B «Y» extendJets rfl
  letI : Algebra L R := f.toAlgebra
  have flat : extendJets.Flat := by
    change (algebraMap NativeJets GeoJets).Flat
    have h : Algebra.IsPushout GenericField NativeJets GeoField GeoJets := inferInstance
    exact RingHom.flat_algebraMap_iff.mpr
      (Module.Flat.isBaseChange GenericField NativeJets GeoField GeoJets h.out)
  letI : Module.Flat L R := flat.localRingHom «Y» B rfl
  letI : IsLocalHom (algebraMap L R) := Localization.isLocalHom_localRingHom B «Y» extendJets rfl
  letI : Module.FaithfullyFlat L R := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hf (x : NativeJets) : f (j x) = k (extendJets x) :=
    Localization.localRingHom_to_map B «Y» extendJets rfl x
  have eq : (A.map j).map f = (A.map extendJets).map k := by
    rw [Ideal.map_map,Ideal.map_map]
    exact congrArg (fun φ => A.map φ) (RingHom.ext hf)
  have hc : Module.length R (R ⧸ (A.map extendJets).map k) = ((1 : ℕ) : ℕ∞) := by
    rw [Nat.cast_one]
    exact hone
  have hmax := pow_le_of_length _ hc
  rw [pow_one] at hmax
  have hlocal : A.map j = B.map j := by
    refine le_antisymm (Ideal.map_mono (Ideal.map_le_iff_le_comap.mp hi)) ?_
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    change j x ∈ A.map j
    rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := R) (A.map j)]
    change f (j x) ∈ (A.map j).map f
    rw [hf,eq]
    exact hmax ((IsLocalization.AtPrime.to_map_mem_maximal_iff R «Y» _).mpr hx)
  change localLength A B _ = 1
  unfold localLength Koala6978.Jet4.AlgGeo.cycleLength
  rw [show A.map (algebraMap NativeJets (Localization.AtPrime B)) =
    B.map (algebraMap NativeJets (Localization.AtPrime B)) from hlocal]
  exact Koala6978.Jet4.AlgGeo.cycleLength_self B

end Descent

theorem minimal_one (hp : P.IsPrime) (hi : A ≤ P) (hl : localLength A P hp = 1) :
    A.IsMinimalPrime P := by
  refine ⟨⟨hp,hi⟩,?_⟩
  intro Q hQ hQP x hx
  obtain ⟨d,hd,h⟩ := simple_saturates hp hl x hx
  exact (hQ.1.mem_or_mem (hQ.2 h)).resolve_left (fun m => hd (hQP m))

/-- On a prime curve cut out at a simple component, any other proper
equation of the surface vanishing there has that curve as a component. -/
theorem replace_equation {x y : NativeJets} (hp : P.IsPrime)
    (hx : x ∉ P) (hy : y ∉ P) (hm : (P ⊔ Ideal.span {x}).IsMinimalPrime B)
    (hyb : y ∈ B) : (P ⊔ Ideal.span {y}).IsMinimalPrime B := by
  letI := hp
  letI := hm.isPrime
  have hpb : P ≤ B := le_sup_left.trans hm.le
  have ib : P ⊔ Ideal.span {y} ≤ B :=
    sup_le hpb ((Ideal.span_singleton_le_iff_mem B).mpr hyb)
  obtain ⟨Q,hq,hqb⟩ := Ideal.exists_minimalPrimes_le ib
  letI := hq.isPrime
  have dx := principalCut_natDegree_affineHilbertPolynomial_add_one hx hm
  have dy := principalCut_natDegree_affineHilbertPolynomial_add_one hy hq
  have eq : Q = B := by
    by_contra hne
    obtain ⟨z,hzb,hzq⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hqb hne)
    have iz : Q ⊔ Ideal.span {z} ≤ B :=
      sup_le hqb ((Ideal.span_singleton_le_iff_mem B).mpr hzb)
    obtain ⟨T,ht,htb⟩ := Ideal.exists_minimalPrimes_le iz
    have dz := principalCut_natDegree_affineHilbertPolynomial_add_one hzq ht
    have dt := natDegree_affineHilbertPolynomial_le_of_le htb
    omega
  exact eq ▸ hq

abbrev test (F : Row 4) := toGen (membershipTest F)

theorem successor_derivative (hp : P.IsPrime) (hs : toGen (separant F) ∉ P)
    (hx : test F ∈ P) (hn : toGen (nextTest F) ∈ P) :
    flow (toGen F) (test F) ∈ P := by
  have step : nextTest F = K1_13_6.clearedStep F (2*K1_13.taylorLength) (membershipTest F) :=
    by rw [nextTest,jetNumerator] <;> rfl
  simp only [step,K1_13_6.clearedStep,map_sub,map_mul] at hn
  rw [← flow_toGen] at hn
  have hterm : toGen ((2*K1_13.taylorLength : ℕ) : Row 4) *
      toGen (K1_13_6.flowNumerator F (separant F)) * test F ∈ P :=
    P.mul_mem_left _ hx
  exact (hp.mem_or_mem ((P.sub_mem_iff_left hterm).mp hn)).resolve_left hs

/-- Contract the geometric simple curve. The successor makes the
contracted prime stable under the native derivation. -/
theorem simple_native (a : Lift P «Z») (eq : P.map extendJets = «Z»)
    (stable : Stable (flow (toGen F)) P) (cut : SimpleCut F «Z» «Y»)
    (hs : toGeneric (separant F) ∉ «Y») :
    let B := «Y».comap extendJets
    (P ⊔ Ideal.span {test F}).IsMinimalPrime B ∧
      localLength (P ⊔ Ideal.span {test F}) B (cut.minimal.isPrime.comap extendJets) = 1 ∧
      Stable (flow (toGen F)) B := by
  let B := «Y».comap extendJets
  have hp : B.IsPrime := cut.minimal.isPrime.comap extendJets
  have row (x : Row 4) : toGen x ∈ B ↔ toGeneric x ∈ «Y» := by
    change genToGeo (toGen x) ∈ «Y» ↔ _
    rw [genToGeo_comp_toGen]
  have im : (P ⊔ Ideal.span {test F}).map extendJets = divisorIdeal «Z» (membershipTest F) := by
    rw [Ideal.map_sup,eq,Ideal.map_span,Set.image_singleton]
    change «Z» ⊔ Ideal.span {genToGeo (toGen (membershipTest F))} = _
    rw [genToGeo_comp_toGen] <;> rfl
  have inc : (P ⊔ Ideal.span {test F}).map extendJets ≤ «Y» := im.le.trans cut.minimal.le
  have hi : P ⊔ Ideal.span {test F} ≤ B := Ideal.map_le_iff_le_comap.mp inc
  have hl : localLength (P ⊔ Ideal.span {test F}) B hp = 1 :=
    descend_one cut.minimal.isPrime inc (by rw [im]; exact cut.one)
  have hx : test F ∈ B := hi (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  have hd := successor_derivative hp (fun h => hs ((row _).mp h)) hx ((row _).mpr cut.next)
  refine ⟨minimal_one hp hi hl,hl,simple_stable hp hl (flow_mul _) ?_⟩
  intro x h
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp h
  obtain ⟨z,rfl⟩ := Ideal.mem_span_singleton.mp hv
  rw [map_add,flow_mul _ _ _]
  exact B.add_mem (hi (Ideal.mem_sup_left (stable u hu)))
    (B.add_mem (B.mul_mem_right _ hd) (B.mul_mem_right _ hx))

/-- Two native regular charts agree on the vanishing of the membership
numerator. A lift for the argument may be any prime above P. -/
theorem test_transfer (hp : P.IsPrime) (hf : toGen F ∈ P) (hg : toGen G ∈ P)
    (sf : toGen (separant F) ∉ P) (sg : toGen (separant G) ∉ P)
    (stable : Stable (flow (toGen F)) P) : test G ∈ P ↔ test F ∈ P := by
  obtain ⟨«Z»,hz,ho⟩ := exists_lift hp
  have row (x : Row 4) : toGeneric x ∈ «Z» ↔ toGen x ∈ P := by
    rw [← genToGeo_comp_toGen,← Ideal.mem_comap,← ho] <;> rfl
  have inv : Invariant F «Z» := by
    intro x hx
    apply (row _).mpr
    rw [← flow_toGen]
    exact stable _ ((row _).mp hx)
  have jets := (invariant_and_jet_transfer_2b hz ((row _).mpr hf)
    (fun h => sf ((row _).mp h)) inv ((row _).mpr hg)
    (fun h => sg ((row _).mp h))).2 K1_13.taylorLength
  exact (row _).symm.trans (jets.trans (row _))

/-- This is a set of actual incidences, defined without quantifying
over geometric simple curves. -/
def secondary (P : Surface) (F : Row 4) (s : Messages) (γ : K1.K) : Prop :=
  test F ∈ P ∨ ∃ B : Surface, (P ⊔ Ideal.span {test F}).IsMinimalPrime B ∧
    Stable (flow (toGen F)) B ∧ B ≤ point s γ

theorem secondary_transfer (a : Lift P «Z») (eq : P.map extendJets = «Z»)
    (hf : toGen F ∈ P) (hg : toGen G ∈ P) (hi : P ≤ point s γ)
    (sf : toGen (separant F) ∉ point s γ) (sg : toGen (separant G) ∉ point s γ)
    (stable : Stable (flow (toGen G)) P) (cut : SimpleCut G «Z» «Y»)
    (hit : «Y» ≤ markIdeal (extend (s γ))) : secondary P F s γ := by
  have hy : toGeneric (separant G) ∉ «Y» :=
    fun h => sg ((native_mark_row _ _).mpr (K1_13_6_1.mem_markIdeal.mp (hit h)))
  obtain ⟨hm,_,st⟩ := simple_native a eq stable cut hy
  let B := «Y».comap extendJets
  have hbm : B ≤ point s γ := by
    unfold point
    rw [← mark_comap]
    exact Ideal.comap_mono hit
  have hpb : P ≤ B := le_sup_left.trans hm.le
  have he := test_transfer hm.isPrime (hpb hg) (hpb hf) (fun h => sg (hbm h))
    (fun h => sf (hbm h)) st
  have hg' : test G ∉ P := fun h => cut.proper ((a.row_mem _).mpr h)
  have hf' : test F ∉ P := fun h => hg' ((test_transfer a.native_prime hg hf
    (fun m => sg (hi m)) (fun m => sf (hi m)) stable).mp h)
  have hfb : test F ∈ B := he.mpr (hm.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
  refine Or.inr ⟨B,replace_equation a.native_prime hg' hf' hm hfb,?_,hbm⟩
  exact transfer_stable hm.isPrime st (by rw [← sep_native]; exact fun h => sg (hbm h)) (hpb hf)

#print axioms descend_one
#print axioms replace_equation
#print axioms simple_native
#print axioms secondary_transfer

end Secondary

section FinalAssignment

open K1_13_6 (separant Invariant membershipTest)
open K1_13_6_3 (SimpleCut)
variable {U : Rows} {J : Part41.Columns} {s : Messages} {γ : K1.K} {Γ Δ : Labels}

/-- The original physical chart can depend on the label. Only its
membership, regularity and exclusion of the secondary set are needed. -/
def Fresh (U : Rows) (s : Messages) (γ : K1.K) (P : Surface) : Prop :=
  Incidence U s γ P ∧ ∃ F : Row 4, toGen F ∈ P ∧ toGen (separant F) ∉ point s γ ∧
    ¬ secondary P F s γ

/-- The two removed sets are explicit. This construction does not
impose noncontinuation on the chart chosen for the merged group. -/
def secondarySet (Δ : Labels) (P : Surface) (F : Row 4) (s : Messages) : Labels :=
  Δ.filter (secondary P F s)

theorem fresh_after_removal (h : Incidence U s γ P) {F : Row 4}
    (hf : toGen F ∈ P) (hs : toGen (separant F) ∉ point s γ)
    (hγ : γ ∈ Δ \ secondarySet Δ P F s) : Fresh U s γ P := by
  obtain ⟨hin,hout⟩ := mem_sdiff.mp hγ
  exact ⟨h,F,hf,hs,fun bad => hout (mem_filter.mpr ⟨hin,bad⟩)⟩

/-- Native indexing, including the geometric curve quantifier. The
message map and set of labels are arbitrary, with no old-score premise. -/
def Good (P : Surface) (s : Messages) (Δ : Labels) : Prop :=
  ∃ («Z» : Ideal GeoJets) (G : Row 4), Lift P «Z» ∧ P.map extendJets = «Z» ∧
    (∀ γ ∈ Δ, «Z» ≤ markIdeal (extend (s γ))) ∧
    Irreducible G ∧ 1 ≤ (K1_13.shape G).t ∧ InBox (K1_13.shape G) chartBox ∧
    toGeneric G ∈ «Z» ∧ toGeneric (separant G) ∉ «Z» ∧ Invariant G «Z» ∧
    toGeneric (membershipTest G) ∉ «Z» ∧
    (∀ γ ∈ Δ, K1_13.atJet (separant G) (extend (s γ)) ≠ 0) ∧
    ∀ γ ∈ Δ, ∀ «Y» : Ideal GeoJets, SimpleCut G «Z» «Y» → ¬ «Y» ≤ markIdeal (extend (s γ))

theorem fresh_good (ne : Δ.Nonempty) (h : ∀ γ ∈ Δ, Fresh U s γ P) : Good P s Δ := by
  have inc : ∀ γ ∈ Δ, Incidence U s γ P := fun γ hγ => (h γ hγ).1
  obtain ⟨G,hir,ht,hbox,hg,sg,st,reg⟩ := joint_chart ne inc
  obtain ⟨γ,hγ⟩ := ne
  obtain ⟨«Z»,a,eq,_⟩ := (inc γ hγ).1
  refine ⟨«Z»,G,a,eq,?_,hir,ht,hbox,(a.row_mem _).mpr hg,
    fun m => sg ((a.row_mem _).mp m),stable_chart a hg st (u := 1) (one_mul _).symm,?_,reg,?_⟩
  · intro δ hδ
    exact branch_through_mark (a.over.le.trans (inc δ hδ).2.1)
  · intro hm
    obtain ⟨F,hf,sf,clean⟩ := (h γ hγ).2
    have sf' := fun m => sf ((inc γ hγ).2.1 m)
    exact clean (Or.inl ((test_transfer a.native_prime hg hf sg sf' st).mpr
      ((a.row_mem _).mp hm)))
  · intro δ hδ «Y» cut hit
    obtain ⟨F,hf,sf,clean⟩ := (h δ hδ).2
    have sg' : toGen (separant G) ∉ point s δ :=
      fun m => reg δ hδ ((native_mark_row _ _).mp m)
    exact clean (secondary_transfer a eq hf hg (inc δ hδ).2.1 sf sg' st cut hit)

theorem Source.final_assignment (H : Source J U Γ s) (A : Finset Surface)
    (cover : ∀ γ ∈ Δ, ∃ P ∈ A, Fresh U s γ P) :
    ∃ (T : Finset Surface) (bin : Surface → Labels) (keep : ∀ P ∈ T, Survivor U P),
      T ⊆ A ∧ Δ.card ≤ A.card + ∑ P ∈ T, (bin P).card ∧
      (∀ P ∈ T, 2 ≤ (bin P).card ∧ bin P ⊆ Δ ∧ Good P s (bin P)) ∧
      (∀ P Q, P ≠ Q → Disjoint (bin P) (bin Q)) ∧
      Part41.AdditiveOrders (family (fun P => (bin P).card) keep) ∧
      (∀ i, U i ≤ Part41.layer (family (fun P => (bin P).card) keep) J (i-3)) ∧
      ∃ W G : NativeJets, W ≠ 0 ∧ InBox (shape4 W) Part41.bank ∧
        Part41.OnAll (family (fun P => (bin P).card) keep) 399 W ∧
        G ≠ 0 ∧ InBox (shape4 G) ⟨161,69,21⟩ ∧ ∀ P ∈ T, G ∈ P := by
  obtain ⟨T,bin,sub,card,assigned,dis⟩ := Part27.retained_assignment Δ A (Fresh U s) cover
  have ne (P) (hp : P ∈ T) : (bin P).Nonempty :=
    Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (assigned P hp).1)
  have keep : ∀ P ∈ T, Survivor U P := by
    intro P hp
    obtain ⟨γ,hγ⟩ := ne P hp
    exact ((assigned P hp).2 γ hγ).2.1.1
  refine ⟨T,bin,keep,sub,card,?_,dis,family_additive _ keep,H.layers _ keep,H.blocks _ keep⟩
  intro P hp
  have h := (assigned P hp).2
  exact ⟨(assigned P hp).1,fun _ hγ => (h _ hγ).1,
    fresh_good (ne P hp) (fun γ hγ => (h γ hγ).2)⟩

#print axioms fresh_good
#print axioms Source.final_assignment

end FinalAssignment

section Free

open Koala6978.Jet4.Subcase2b (height_ge_three_of_two_linear)

private theorem pd_zero {x : NativeJets} {i : Fin 4} (h : x.degreeOf i = 0) :
    pderiv i x = 0 := by
  apply pderiv_eq_zero_of_notMem_vars
  exact fun hi => (mem_vars_iff_degreeOf_ne_zero.mp hi) h

private theorem cd_degree {x : NativeJets} {i : Fin 4} (h : x.degreeOf i = 0) :
    (coeffD x).degreeOf i = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply degreeOf_le_iff.mpr
  intro m hm
  have hx : m ∈ x.support := by
    rw [mem_support_iff,coeff_coeffD] at hm
    by_contra he
    exact hm (by rw [notMem_support_iff.mp he,baseD.map_zero])
  exact degreeOf_le_iff.mp h.le m hx

private def first (x : NativeJets) := coeffD x + MvPolynomial.X 1 * pderiv 0 x
private def second (x : NativeJets) := first x + C (2 : GenericField)*MvPolynomial.X 2*pderiv 1 x

private theorem first_deg {x : NativeJets} {i : Fin 4} (hi : i ≠ 1)
    (h : x.degreeOf i = 0) : (first x).degreeOf i = 0 := by
  refine Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le (cd_degree h).le ?_))
  have hx : (MvPolynomial.X 1 : NativeJets).degreeOf i = 0 := by
    rw [degreeOf_X]
    simp [hi,Ne.symm hi]
  refine (degreeOf_mul_le _ _ _).trans ?_
  rw [hx,zero_add]
  exact (degreeOf_pderiv_le _ _ _).trans h.le

private theorem second_deg {x : NativeJets} (h : x.degreeOf 3 = 0) :
    (second x).degreeOf 3 = 0 := by
  have hf := first_deg (by decide : (3 : Fin 4) ≠ 1) h
  refine Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le hf.le ?_))
  have hx : (C (2 : GenericField)*MvPolynomial.X 2 : NativeJets).degreeOf 3 = 0 := by
    refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans ?_)
    rw [degreeOf_C,degreeOf_X]
    decide
  refine (degreeOf_mul_le _ _ _).trans ?_
  rw [hx,zero_add]
  exact (degreeOf_pderiv_le _ _ _).trans h.le

private theorem raw_eq (x : NativeJets) :
    raw x = second x + C (3 : GenericField)*MvPolynomial.X 3*pderiv 2 x := by
  unfold raw second first
  rw [Fin.sum_univ_three]
  have h₂ : (2 : Fin 3).castSucc = (2 : Fin 4) := rfl
  have h₃ : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  simp only [h₂,h₃,Fin.val_zero,Fin.val_one,Fin.val_two,Fin.castSucc_zero,
    Fin.castSucc_one,Fin.succ_zero_eq_one,Fin.succ_one_eq_two,
    Nat.zero_add,Nat.reduceAdd,Nat.cast_one,Nat.cast_ofNat,map_one,one_mul]
  ring

private theorem raw_mem (hp : P.IsPrime) (st : Stable (flow g) P)
    (hs : pderiv 3 g ∉ P) {x : NativeJets} (hx : x ∈ P) (h3 : x.degreeOf 3 = 0) :
    raw x ∈ P := by
  have h := st _ hx
  rw [flow_apply,pd_zero h3,mul_zero,sub_zero] at h
  exact (hp.mem_or_mem h).resolve_left hs

/-- Two differentiations give triangular equations in the missing two
variables. Their coefficients are units modulo the chosen prime. -/
theorem low_derivative_inside (hp : P.IsPrime) (ht : P.height = 2)
    (st : Stable (flow g) P) (hs : pderiv 3 g ∉ P)
    {x : NativeJets} (hx : x ∈ P) (h2 : x.degreeOf 2 = 0) (h3 : x.degreeOf 3 = 0) :
    pderiv 1 x ∈ P := by
  letI := hp
  by_contra bad
  have nx : x ≠ 0 := fun he => bad (by rw [he,map_zero]; exact P.zero_mem)
  have r1 := raw_mem hp st hs hx h3
  rw [raw_eq,pd_zero h2,mul_zero,add_zero] at r1
  have r2 := raw_mem hp st hs r1 (second_deg h3)
  have da : (pderiv 1 x).degreeOf 2 = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le _ _ _).trans h2.le)
  have db : (pderiv 1 x).degreeOf 3 = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le _ _ _).trans h3.le)
  have fa := first_deg (by decide : (2 : Fin 4) ≠ 1) h2
  have fb := first_deg (by decide : (3 : Fin 4) ≠ 1) h3
  have de : pderiv 2 (second x) = C (2 : GenericField) * pderiv 1 x := by
    rw [second,map_add,pd_zero fa,pderiv_mul,pd_zero da,pderiv_mul]
    simp [MvPolynomial.pderiv_X]
  have c6 : C (3 : GenericField)*C 2 = (C 6 : NativeJets) := by
    rw [← map_mul]
    norm_num
  have eq : C (3 : GenericField)*MvPolynomial.X 3*pderiv 2 (second x) =
      C (6 : GenericField)*MvPolynomial.X 3*pderiv 1 x := by
    rw [de,← c6]
    ring
  rw [raw_eq,eq] at r2
  have small (n : ℕ) (hn : 0 < n) (hle : n < K1.p) : (n : GenericField) ≠ 0 := by
    intro he
    exact hle.not_ge (Nat.le_of_dvd hn ((CharP.cast_eq_zero_iff GenericField K1.p n).mp he))
  have two : (2 : GenericField) ≠ 0 := by simpa using small 2 (by decide) (by decide)
  have six : (6 : GenericField) ≠ 0 := by simpa using small 6 (by decide) (by decide)
  have h := height_ge_three_of_two_linear two six P x (first x) (second (second x))
    (pderiv 1 x) nx hx h2 h3 bad da db fa fb (second_deg (second_deg h3)) r1 r2
  rw [ht] at h
  exact (by decide : ¬ (3 : ℕ∞) ≤ 2) h

private def inZero : Polynomial GenericField →+* NativeJets :=
  Polynomial.eval₂RingHom C (MvPolynomial.X 0)

private theorem zero_lift {x : NativeJets}
    (h1 : x.degreeOf 1 = 0) (h2 : x.degreeOf 2 = 0) (h3 : x.degreeOf 3 = 0) :
    ∃ r : Polynomial GenericField, inZero r = x := by
  let e : NativeJets →+* Polynomial GenericField :=
    MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X,0,0,0]
  refine ⟨e x,?_⟩
  unfold inZero e
  conv_rhs => rw [x.as_sum]
  conv_lhs => rw [x.as_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have a := Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp h1.le m hm)
  have b := Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp h2.le m hm)
  have c := Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp h3.le m hm)
  rw [MvPolynomial.eval₂Hom_monomial,Finsupp.prod_fintype _ _ (fun _ => by simp),
    Fin.prod_univ_four]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val,
    a,b,c,pow_zero,mul_one]
  rw [Polynomial.coe_eval₂RingHom,Polynomial.eval₂_mul,Polynomial.eval₂_C,
    Polynomial.eval₂_X_pow]
  rw [MvPolynomial.monomial_eq,Finsupp.prod_fintype _ _ (fun _ => by simp),Fin.prod_univ_four]
  simp [a,b,c]

private theorem inZero_eval (S : Polynomial Geom) (r : Polynomial GenericField) :
    MvPolynomial.eval (nativePoint S) (inZero r) = r.eval (nativePoint S 0) := by
  induction r using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,hp,hq,Polynomial.eval_add]
  | monomial i a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp [inZero]

/-- A univariate relation on a prime below a rational point forces the
first coordinate to be constant there. -/
private theorem coord_unique {S T : Polynomial Geom} (hp : P.IsPrime)
    (hS : P ≤ nativeMark S) (hT : P ≤ nativeMark T) (r : Polynomial GenericField)
    (hr : r ≠ 0) (hm : inZero r ∈ P) : nativePoint S 0 = nativePoint T 0 := by
  have aux (n : ℕ) (p : Polynomial GenericField) (hn : p.natDegree ≤ n)
      (hne : p ≠ 0) (h : inZero p ∈ P) : nativePoint S 0 = nativePoint T 0 := by
    induction n generalizing p with
    | zero =>
      have hc := Polynomial.eq_C_of_natDegree_le_zero hn
      have ha : p.coeff 0 ≠ 0 := fun hz => hne (by rw [hc,hz,map_zero])
      have z : p.eval (nativePoint S 0) = 0 := (inZero_eval S p).symm.trans (hS h)
      rw [hc,Polynomial.eval_C] at z
      exact (ha z).elim
    | succ n ih =>
      have z : p.IsRoot (nativePoint S 0) := (inZero_eval S p).symm.trans (hS h)
      obtain ⟨v,hv⟩ := Polynomial.dvd_iff_isRoot.mpr z
      have nv : v ≠ 0 := fun he => hne (by rw [hv,he,mul_zero])
      have d : p.natDegree = 1 + v.natDegree := by
        rw [hv,Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) nv,
          Polynomial.natDegree_X_sub_C]
      rw [hv,map_mul] at h
      rcases hp.mem_or_mem h with hl | hr'
      · have he := (inZero_eval T _).symm.trans (show MvPolynomial.eval (nativePoint T)
            (inZero (Polynomial.X - Polynomial.C (nativePoint S 0))) = 0 from hT hl)
        rw [Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C] at he
        exact (sub_eq_zero.mp he).symm
      · exact ih v (by omega) nv hr'
  exact aux _ r le_rfl hr hm

theorem free_pair {S T : Polynomial Geom} (hp : P.IsPrime) (ht : P.height = 2)
    (st : Stable (flow g) P) (hs : pderiv 3 g ∉ P)
    (hS : P ≤ nativeMark S) (hT : P ≤ nativeMark T)
    (hne : nativePoint S 0 ≠ nativePoint T 0) :
    Part27.FreePair P Part27.primeSize := by
  have aux (d : ℕ) (hd : d < K1.p) (x : NativeJets) (hx : x ∈ P)
      (h1 : x.degreeOf 1 ≤ d) (h2 : x.degreeOf 2 = 0) (h3 : x.degreeOf 3 = 0) : x = 0 := by
    induction d generalizing x with
    | zero =>
      obtain ⟨r,hr⟩ := zero_lift (Nat.eq_zero_of_le_zero h1) h2 h3
      by_contra hn
      have nz : r ≠ 0 := fun he => hn (by rw [← hr,he,map_zero])
      exact hne (coord_unique hp hS hT r nz (hr.symm ▸ hx))
    | succ d ih =>
      by_cases hl : x.degreeOf 1 ≤ d
      · exact ih (by omega) x hx hl h2 h3
      have nz : (x.degreeOf 1 : GenericField) ≠ 0 := by
        intro z
        have h := Nat.le_of_dvd (show 0 < x.degreeOf 1 by omega)
          ((CharP.cast_eq_zero_iff GenericField K1.p _).mp z)
        omega
      have hx' := low_derivative_inside hp ht st hs hx h2 h3
      exact (pderiv_ne_zero_of_natCast_ne_zero 1 x nz
        (ih (by omega) _ hx' (by have := degreeOf_pderiv_le_sub_one 1 x; omega)
          (Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le _ _ _).trans h2.le))
          (Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le _ _ _).trans h3.le)))).elim
  intro x hx h
  refine aux (K1.p-1) (by decide) x hx (degreeOf_le_iff.mpr ?_)
    (Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr ?_))
    (Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr ?_))
  · intro m hm
    have hlt : m 1 < K1.p := (h m hm).2.2
    omega
  · exact fun m hm => (h m hm).1.le
  · exact fun m hm => (h m hm).2.1.le

#print axioms low_derivative_inside
#print axioms free_pair

end Free

section Divided

open Koala6978.Jet4.Row4Bank24000 (jetColumns24000)
open K1_13_2_2 (gradeWeight oldWeight)
variable {U : Rows} {s : Messages} {Γ Δ : Labels} {T : Finset Surface}

theorem Good.free (h : Good P s Δ) (many : 2 ≤ Δ.card)
    (inj : Set.InjOn s (Δ : Set K1.K)) : Part27.FreePair P Part27.primeSize := by
  obtain ⟨«Z»,F,a,_,onMarks,_,_,_,_,hsep,inv,_⟩ := h
  have st : Stable (flow (toGen F)) P := by
    intro x hx
    obtain ⟨v,y,hv,hy,_⟩ := clear_unit x
    have hyZ := (a.row_mem y).mpr (by rw [hy]; exact P.mul_mem_left _ hx)
    have hd := (a.row_mem _).mp (inv y hyZ)
    rw [← flow_toGen,hy,flow_mul _ _ _] at hd
    exact (Ideal.unit_mul_mem_iff_mem _ hv).mp
      ((P.add_mem_iff_right (P.mul_mem_left _ hx)).mp hd)
  have hs : pderiv 3 (toGen F) ∉ P := by
    rw [← sep_native]
    exact fun hm => hsep ((a.row_mem _).mpr hm)
  have onP (γ : K1.K) (hγ : γ ∈ Δ) : P ≤ point s γ := by
    unfold point
    rw [← mark_comap,← a.over]
    exact Ideal.comap_mono (onMarks γ hγ)
  obtain ⟨γ,hγ,δ,hδ,ne⟩ := Finset.one_lt_card.mp many
  refine free_pair a.native_prime a.native_height st hs (onP γ hγ) (onP δ hδ) ?_
  intro he
  apply ne
  apply inj hγ hδ
  apply Polynomial.map_injective embed embed.injective
  apply IsFractionRing.injective (Polynomial Geom) GenericField
  simpa only [nativePoint,K1_13.jet,Fin.val_zero,Polynomial.hasseDeriv_zero'] using he

theorem fits_columns {x : NativeJets} (hx : x.support ⊆ jetColumns24000) :
    Part27.Fits 32160 13920 4320 x := by
  intro m hm
  have h := Koala6978.Jet4.Row4Bank24000.jetExponents24000_finite.mem_toFinset.mp (hx hm)
  have hb : m.weight gradeWeight ≤ 32160 := h.1
  have hj : m.weight oldWeight ≤ 13920 := h.2.1
  refine ⟨?_,?_,h.2.2.1⟩
  · simpa [Finsupp.weight_eq_sum,Fin.sum_univ_four,gradeWeight,smul_eq_mul] using hb
  · simpa [Finsupp.weight_eq_sum,Fin.sum_univ_four,oldWeight,smul_eq_mul,Nat.mul_comm] using hj

/-- The same retained family also supplies the ten-layer shift, with
the precise t+7 order required by the divided method. -/
def divided (H : Source jetColumns24000 U Γ s) (nested : Antitone U)
    (keep : ∀ P ∈ T, Survivor U P) {E : NativeJets}
    (hn : E ≠ 0) (ht : 1 ≤ Part27.wd Part27.topExp E)
    (early : ∀ i, ∀ x ∈ U i, E^(i-10) ∣ x)
    (ha : ∀ P ∈ T, E ∉ P) :
    Part27.Layers E (Part27.wd Part27.grade E) (Part27.wd Part27.idx E) T := by
  let D := family (fun _ => 0) keep
  have size (i : ℕ) : Module.finrank GenericField (U i) ≤ Part27.sourceSize := by
    have _ := Part41.layer_finite D jetColumns24000 (i-3)
    have hd : U i ≤ Part41.layer D jetColumns24000 (i-3) := H.layers _ keep i
    exact ((Submodule.finrank_mono hd).trans
      (Part41.ranks_anti D jetColumns24000 (Nat.zero_le _))).trans
        (le_of_eq ((Part41.ranks_zero D jetColumns24000).trans H.card))
  refine { row := fun k => U (10+k+1)
           nested := fun i j hij => nested (show 10+i+1 ≤ 10+j+1 by omega)
           size := fun k => size _
           supply := ?_
           divisible := ?_
           debit := ?_
           prime := fun P hP => (keep P hP).prime
           avoids := ha
           orders := ?_ }
  · obtain ⟨t,hs⟩ := H.supply
    refine ⟨t,?_⟩
    have hmono : Monotone (Part41.prefixMass (fun i => Module.finrank GenericField (U i))) :=
      fun _ _ hab => Finset.sum_le_sum_of_subset (Finset.range_mono hab)
    have h := hs.trans (hmono (Nat.le_add_left t 10))
    unfold Part41.prefixMass at h
    rw [sum_range_add] at h
    refine h.trans (Nat.add_le_add_right ?_ _)
    exact (Finset.sum_le_sum (s := range 10) (fun k _ => size (k+1))).trans
      (by rw [sum_const,card_range,smul_eq_mul]; exact Nat.mul_le_mul_right _ (by decide))
  · intro k x hx
    simpa only [show 10+k+1-10 = k+1 by omega] using early (10+k+1) x hx
  · intro k Q hQ hne
    exact Part27.debit_of_product hn hne ht (i := k+1)
      (fits_columns (H.support (10+k+1) _ hQ))
  · intro P hp k x hx
    letI := (keep P hp).prime
    have h := (keep P hp).orders (10+k+1) x hx
    rw [show 10+k+1-3 = k+1+7 by omega] at h
    exact (Koala6977.HigherDetect.sym_iff (P := P) (f := x) (r := k+1+7)).mp h

#print axioms Good.free
#print axioms divided

end Divided

section SingularSelection

open Koala6978.Jet4.Subcase2bCore (weightedTotalDegree_mul_eq)

private theorem predecessor_box {f v : NativeJets} {r : ℕ}
    (hb : InBox (shape4 g) chartBox) (he : (pderiv 3)^[r] g = f*v)
    (hf : f ≠ 0) (hv : v ≠ 0) : InBox (shape4 f) chartBox := by
  have aux (w : Fin 4 → ℕ) : weightedTotalDegree w f ≤ weightedTotalDegree w g := by
    have h := iter_weight w g r
    rw [he,weightedTotalDegree_mul_eq w hf hv] at h
    exact (Nat.le_add_right _ _).trans h
  have ht := aux (Pi.single (3 : Fin 4) 1)
  rw [weightedTotalDegree_piSingle,weightedTotalDegree_piSingle] at ht
  have hd := aux 1
  rw [weightedTotalDegree_one,weightedTotalDegree_one] at hd
  exact ⟨hd.trans hb.1,(aux Fin.val).trans hb.2.1,ht.trans hb.2.2⟩

variable {Γ : Labels} {s : Messages} {U : Rows} {J : Part41.Columns}
    {b j : ℕ} {γ : K1.K}

/-- The boundary alternatives are recorded as equations, so the generic
predecessor need not be regular on an entire component. -/
theorem Source.singular_selection (H : Source J U Γ s) (w : Slope g b j)
    (hb : InBox (shape4 g) chartBox) (hg : Irreducible g) (ht : 0 < g.degreeOf 3)
    (hm : g ∈ point s γ) (hd : pderiv 3 g ∈ point s γ) :
    (components g (pderiv 3 g)).card ≤ b * (b-1) ∧
      ∃ P ∈ components g (pderiv 3 g), P ≤ point s γ ∧
        ((∀ k : ℕ, (pderiv 3)^[k] g ∈ P) ∨
        ∃ (r : ℕ) (f : NativeJets), 1 ≤ r ∧ (∀ k ≤ r, (pderiv 3)^[k] g ∈ P) ∧
          (pderiv 3)^[r+1] g ∉ P ∧ f ∣ (pderiv 3)^[r] g ∧
          Pair f g ∧ (Ideal.span {f,g}).IsMinimalPrime P ∧
          ((pderiv 3)^[r+1] g ∈ point s γ ∨
            (pderiv 3 f ∉ point s γ ∧
              (Cut f P Γ s b (j+1) (q0 b j * mult g (pderiv 3 g) P) 4 ∨
               Incidence U s γ P)))) := by
  letI : (point s γ).IsMaximal := nativeMark_maximal _
  have hdeg := w.total
  rw [weightedTotalDegree_one] at hdeg
  obtain ⟨pair,hdg,_⟩ := w.pair_derivative hg ht
  have hi : Ideal.span {g,pderiv 3 g} ≤ point s γ := by
    rw [pair_eq]
    exact sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hm)
      ((Ideal.span_singleton_le_iff_mem _).mpr hd)
  obtain ⟨P,hP,hPM⟩ := Ideal.exists_minimalPrimes_le hi
  refine ⟨pair.count.trans (Nat.mul_le_mul hdeg hdg),P,
    Ideal.mem_minimalPrimesFinset.mpr hP,hPM,?_⟩
  rcases singular_charts w hg ht hP with all | ⟨r,f,v,hr,prev,he,hf,hv,hout,hs,reg,wf,alt,ha⟩
  · exact Or.inl all
  refine Or.inr ⟨r,f,hr,prev,hout,⟨v,he⟩,alt,ha,?_⟩
  by_cases boundary : (pderiv 3)^[r+1] g ∈ point s γ
  · exact Or.inl boundary
  have hsf := (reg _ hPM boundary).1
  refine Or.inr ⟨hsf,?_⟩
  rcases H.singular w wf hg ht hP alt ha hs with cut | ⟨st,keep⟩
  · exact Or.inl cut
  have vn : v ≠ 0 := fun hz => hv (by rw [hz]; exact P.zero_mem)
  exact Or.inr ⟨keep,hPM,f,hf,predecessor_box hb he alt.irred.ne_zero vn,hsf,st⟩

#print axioms Source.singular_selection

end SingularSelection

end
end Koala6979.Proof06

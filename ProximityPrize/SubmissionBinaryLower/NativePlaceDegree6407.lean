import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.FieldTheory.IsAlgClosed.Basic
set_option Elab.async false

-- merged module NativePlaceOrder6407
section Merged_NativePlaceOrder6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial
open scoped BigOperators

set_option autoImplicit false

variable {F : Type*} [Field F]

noncomputable section

/-- The rational function field viewed in its reduced numerator/denominator model. -/
abbrev ratModel : FractionRing F[X] ≃ₐ[F[X]] RatFunc F :=
  FractionRing.algEquiv F[X] (RatFunc F)

private theorem ratModel_ne_zero {v : FractionRing F[X]} (hv : v ≠ 0) : ratModel v ≠ 0 :=
  (_root_.map_ne_zero ratModel).mpr hv

private theorem one_mult (x : F) : (1 : F[X]).rootMultiplicity x = 0 := by
  rw [← C_1, rootMultiplicity_C]

/-- Signed finite order on nonzero rational functions, with an auxiliary value of zero at zero. -/
def ord (x : F) (v : FractionRing F[X]) : ℤ :=
  ((ratModel v).num.rootMultiplicity x : ℤ) - (ratModel v).denom.rootMultiplicity x

theorem ord_eq_of_fraction {x : F} {v : FractionRing F[X]} {p q : F[X]}
    (hp : p ≠ 0) (hq : q ≠ 0)
    (hv : v = algebraMap F[X] _ p / algebraMap F[X] _ q) :
    ord x v = (p.rootMultiplicity x : ℤ) - q.rootMultiplicity x := by
  let R := ratModel v
  have e : R = algebraMap F[X] _ p / algebraMap F[X] _ q := by
    rw [show R = ratModel v from rfl, hv, map_div₀]
    simp
  have rn : R ≠ 0 := by
    rw [e]
    exact div_ne_zero (RatFunc.algebraMap_ne_zero hp) (RatFunc.algebraMap_ne_zero hq)
  have h := congrArg (Polynomial.rootMultiplicity x)
    ((RatFunc.num_mul_eq_mul_denom_iff hq).mpr e)
  rw [rootMultiplicity_mul (mul_ne_zero (RatFunc.num_ne_zero rn) hq),
    rootMultiplicity_mul (mul_ne_zero hp R.denom_ne_zero)] at h
  change (R.num.rootMultiplicity x : ℤ) - R.denom.rootMultiplicity x = _
  omega

theorem ord_fraction (x : F) {p q : F[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    ord x (algebraMap F[X] _ p / algebraMap F[X] _ q) =
      (p.rootMultiplicity x : ℤ) - q.rootMultiplicity x :=
  ord_eq_of_fraction hp hq rfl

@[simp] theorem ord_algebraMap (x : F) (p : F[X]) :
    ord x (algebraMap F[X] _ p) = p.rootMultiplicity x := by
  unfold ord
  rw [AlgEquiv.commutes, RatFunc.num_algebraMap, RatFunc.denom_algebraMap, one_mult]
  simp

@[simp] theorem ord_one (x : F) : ord x (1 : FractionRing F[X]) = 0 := by
  rw [← map_one (algebraMap F[X] (FractionRing F[X])), ord_algebraMap]
  rw [one_mult, Nat.cast_zero]

theorem ord_mul (x : F) {v w : FractionRing F[X]} (hv : v ≠ 0) (hw : w ≠ 0) :
    ord x (v * w) = ord x v + ord x w := by
  let V := ratModel v
  let W := ratModel w
  have vn := RatFunc.num_ne_zero (ratModel_ne_zero hv)
  have wn := RatFunc.num_ne_zero (ratModel_ne_zero hw)
  have vwn := RatFunc.num_ne_zero (ratModel_ne_zero (mul_ne_zero hv hw))
  have e := congrArg (Polynomial.rootMultiplicity x) (RatFunc.num_denom_mul V W)
  have evw : ratModel (v * w) = V * W := map_mul ratModel v w
  rw [evw] at vwn
  rw [rootMultiplicity_mul (mul_ne_zero vwn (mul_ne_zero V.denom_ne_zero W.denom_ne_zero)),
    rootMultiplicity_mul (mul_ne_zero V.denom_ne_zero W.denom_ne_zero),
    rootMultiplicity_mul (mul_ne_zero (mul_ne_zero vn wn) (V * W).denom_ne_zero),
    rootMultiplicity_mul (mul_ne_zero vn wn)] at e
  unfold ord
  rw [evw]
  change ((V * W).num.rootMultiplicity x : ℤ) - (V * W).denom.rootMultiplicity x =
    ((V.num.rootMultiplicity x : ℤ) - V.denom.rootMultiplicity x) +
    ((W.num.rootMultiplicity x : ℤ) - W.denom.rootMultiplicity x)
  dsimp only [V, W] at e ⊢
  omega

theorem ord_pow (x : F) {v : FractionRing F[X]} (hv : v ≠ 0) (n : ℕ) :
    ord x (v ^ n) = n * ord x v := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, ord_mul x (pow_ne_zero n hv) hv, ih, Nat.cast_succ, add_mul, one_mul]

theorem ord_div (x : F) {v w : FractionRing F[X]} (hv : v ≠ 0) (hw : w ≠ 0) :
    ord x (v / w) = ord x v - ord x w := by
  have e := ord_mul x (div_ne_zero hv hw) hw
  rw [div_mul_cancel₀ v hw] at e
  omega

theorem min_le_ord_add (x : F) {v w : FractionRing F[X]}
    (hv : v ≠ 0) (hw : w ≠ 0) (hs : v + w ≠ 0) :
    min (ord x v) (ord x w) ≤ ord x (v + w) := by
  let V := ratModel v
  let W := ratModel w
  have vn := RatFunc.num_ne_zero (ratModel_ne_zero hv)
  have wn := RatFunc.num_ne_zero (ratModel_ne_zero hw)
  have evw : ratModel (v + w) = V + W := map_add ratModel v w
  have vsn : V + W ≠ 0 := evw ▸ ratModel_ne_zero hs
  let p := V.num * W.denom
  let q := V.denom * W.num
  have hp : p ≠ 0 := mul_ne_zero vn W.denom_ne_zero
  have hq : q ≠ 0 := mul_ne_zero V.denom_ne_zero wn
  have h := rootMultiplicity_add x (RatFunc.num_mul_denom_add_denom_mul_num_ne_zero vsn)
  have e := congrArg (Polynomial.rootMultiplicity x) (RatFunc.num_denom_add V W)
  rw [rootMultiplicity_mul (mul_ne_zero (RatFunc.num_ne_zero vsn)
      (mul_ne_zero V.denom_ne_zero W.denom_ne_zero)),
    rootMultiplicity_mul (mul_ne_zero V.denom_ne_zero W.denom_ne_zero),
    rootMultiplicity_mul (mul_ne_zero (RatFunc.num_mul_denom_add_denom_mul_num_ne_zero vsn)
      (V + W).denom_ne_zero)] at e
  rw [rootMultiplicity_mul hp, rootMultiplicity_mul hq] at h
  unfold ord
  rw [evw]
  change min ((V.num.rootMultiplicity x : ℤ) - V.denom.rootMultiplicity x)
    ((W.num.rootMultiplicity x : ℤ) - W.denom.rootMultiplicity x) ≤
    ((V + W).num.rootMultiplicity x : ℤ) - (V + W).denom.rootMultiplicity x
  omega

theorem ord_neg (x : F) {v : FractionRing F[X]} (hv : v ≠ 0) :
    ord x (-v) = ord x v := by
  obtain ⟨p, q, hq, hvq⟩ := IsFractionRing.div_surjective F[X] v
  have hp : p ≠ 0 := fun z => hv (by rw [← hvq, z, map_zero, zero_div])
  have hn := nonZeroDivisors.ne_zero hq
  have e : -v = algebraMap F[X] (FractionRing F[X]) (-p) / algebraMap F[X] _ q := by
    rw [← hvq, map_neg, neg_div]
  have un : C (-1 : F) ≠ 0 := C_ne_zero.mpr (neg_ne_zero.mpr one_ne_zero)
  rw [ord_eq_of_fraction (neg_ne_zero.mpr hp) hn e, ord_eq_of_fraction hp hn hvq.symm,
    show -p = C (-1 : F) * p by simp, rootMultiplicity_mul (mul_ne_zero un hp),
    rootMultiplicity_C, zero_add]

theorem ord_add_of_lt (x : F) {v w : FractionRing F[X]}
    (hv : v ≠ 0) (hw : w ≠ 0) (h : ord x v < ord x w) :
    v + w ≠ 0 ∧ ord x (v + w) = ord x v := by
  have hn : v + w ≠ 0 := by
    intro hz
    have e := eq_neg_of_add_eq_zero_left hz
    rw [e, ord_neg x hw] at h
    exact (lt_irrefl _ h)
  refine ⟨hn, le_antisymm ?_ (by simpa [min_eq_left h.le] using min_le_ord_add x hv hw hn)⟩
  have e := min_le_ord_add x hn (neg_ne_zero.mpr hw)
    (show v + w + -w ≠ 0 by simpa using hv)
  rw [ord_neg x hw, add_neg_cancel_right] at e
  omega

theorem ord_triangle_of_add (x : F) {u v w : FractionRing F[X]}
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (e : u+v = w) :
    min (ord x u) (ord x v) ≤ ord x w ∧ min (ord x u) (ord x w) ≤ ord x v ∧
      min (ord x v) (ord x w) ≤ ord x u := by
  have e₁ : w + -u = v := by rw [← e]; ring
  have e₂ : w + -v = u := by rw [← e]; ring
  refine ⟨?_, ?_, ?_⟩
  · simpa only [e] using min_le_ord_add x hu hv (e.symm ▸ hw)
  · simpa only [e₁, ord_neg x hu, min_comm] using
      min_le_ord_add x hw (neg_ne_zero.mpr hu) (e₁.symm ▸ hv)
  · simpa only [e₂, ord_neg x hv, min_comm] using
      min_le_ord_add x hw (neg_ne_zero.mpr hv) (e₂.symm ▸ hu)

section Extension

variable {L : Type*} [Field L] (f : F →+* L)

/-- Extend the coefficient field while retaining the same spatial variable. -/
def extend : FractionRing F[X] →+* FractionRing L[X] :=
  IsFractionRing.lift (g := (algebraMap L[X] (FractionRing L[X])).comp (mapRingHom f))
    ((IsFractionRing.injective L[X] (FractionRing L[X])).comp
    (Polynomial.map_injective f f.injective))

@[simp] theorem extend_algebraMap (p : F[X]) :
    extend f (algebraMap F[X] _ p) = algebraMap L[X] _ (p.map f) := by
  unfold extend
  rw [IsFractionRing.lift_algebraMap]
  rfl

@[simp] theorem ord_extend_algebraMap (x : F) (p : F[X]) :
    ord (f x) (extend f (algebraMap F[X] _ p)) = p.rootMultiplicity x := by
  rw [extend_algebraMap, ord_algebraMap, ← eq_rootMultiplicity_map f.injective]

theorem ord_extend (x : F) (v : FractionRing F[X]) (hv : v ≠ 0) :
    ord (f x) (extend f v) = ord x v := by
  obtain ⟨p, q, hq, hvq⟩ := IsFractionRing.div_surjective F[X] v
  have hp : p ≠ 0 := fun z => hv (by rw [← hvq, z, map_zero, zero_div])
  have hn := nonZeroDivisors.ne_zero hq
  have pL : p.map f ≠ 0 := (Polynomial.map_ne_zero_iff f.injective).mpr hp
  have qL : q.map f ≠ 0 := (Polynomial.map_ne_zero_iff f.injective).mpr hn
  rw [← hvq, map_div₀, extend_algebraMap, extend_algebraMap, ord_fraction _ pL qL,
    ord_fraction _ hp hn, ← eq_rootMultiplicity_map f.injective, ← eq_rootMultiplicity_map f.injective]

end Extension

open scoped Classical in
theorem sum_multiplicities_le_degree (p : F[X]) (s : Finset F) :
    (∑ x ∈ s, p.rootMultiplicity x) ≤ p.natDegree := by
  calc
    (∑ x ∈ s, p.rootMultiplicity x) ≤ ∑ x ∈ s ∪ p.roots.toFinset, p.rootMultiplicity x :=
      Finset.sum_le_sum_of_subset Finset.subset_union_left
    _ = p.roots.card := by
      simp only [← count_roots]
      exact Multiset.sum_count_eq_card (fun x hx =>
        Finset.mem_union_right _ (Multiset.mem_toFinset.mpr hx))
    _ ≤ p.natDegree := card_roots' p

open scoped Classical in
theorem sum_multiplicities_eq_degree [IsAlgClosed F] (p : F[X]) (s : Finset F)
    (hs : p.roots.toFinset ⊆ s) : (∑ x ∈ s, p.rootMultiplicity x) = p.natDegree := by
  simp only [← count_roots]
  rw [Multiset.sum_count_eq_card (fun x hx => hs (Multiset.mem_toFinset.mpr hx)),
    IsAlgClosed.card_roots_eq_natDegree]

open scoped Classical in
/-- Any set containing the zeros and poles accounts for the whole finite divisor. -/
theorem sum_ord_eq_intDegree [IsAlgClosed F] (v : FractionRing F[X]) (s : Finset F)
    (hn : (ratModel v).num.roots.toFinset ⊆ s)
    (hd : (ratModel v).denom.roots.toFinset ⊆ s) :
    (∑ x ∈ s, ord x v) = (ratModel v).intDegree := by
  simp only [ord, Finset.sum_sub_distrib, ← Nat.cast_sum,
    sum_multiplicities_eq_degree _ _ hn, sum_multiplicities_eq_degree _ _ hd, RatFunc.intDegree]

theorem sum_pos_ord_le_num_degree (v : FractionRing F[X]) (s : Finset F) :
    (∑ x ∈ s, (ord x v).toNat) ≤ (ratModel v).num.natDegree := by
  refine (Finset.sum_le_sum ?_).trans (sum_multiplicities_le_degree _ _)
  intro x _
  unfold ord
  omega

theorem sum_neg_ord_le_denom_degree (v : FractionRing F[X]) (s : Finset F) :
    (∑ x ∈ s, (-ord x v).toNat) ≤ (ratModel v).denom.natDegree := by
  refine (Finset.sum_le_sum ?_).trans (sum_multiplicities_le_degree _ _)
  intro x _
  unfold ord
  omega

private theorem reduced_orders (x : F) (v : FractionRing F[X]) :
    (ratModel v).num.rootMultiplicity x = 0 ∨ (ratModel v).denom.rootMultiplicity x = 0 := by
  by_cases h : v = 0
  · left
    simp [h]
  let R := ratModel v
  by_contra! pos
  have hn : X - C x ∣ R.num := by
    rw [← pow_one (X - C x), ← le_rootMultiplicity_iff (RatFunc.num_ne_zero (ratModel_ne_zero h))]
    exact Nat.pos_of_ne_zero pos.1
  have hd : X - C x ∣ R.denom := by
    rw [← pow_one (X - C x), ← le_rootMultiplicity_iff R.denom_ne_zero]
    exact Nat.pos_of_ne_zero pos.2
  exact (irreducible_X_sub_C x).not_isUnit (R.isCoprime_num_denom.isUnit_of_dvd' hn hd)

theorem pos_ord_eq_num_mult (x : F) (v : FractionRing F[X]) :
    (ord x v).toNat = (ratModel v).num.rootMultiplicity x := by
  have h := reduced_orders x v
  unfold ord
  omega

theorem neg_ord_eq_denom_mult (x : F) (v : FractionRing F[X]) :
    (-ord x v).toNat = (ratModel v).denom.rootMultiplicity x := by
  have h := reduced_orders x v
  unfold ord
  omega


open scoped Classical in
theorem sum_neg_ord_eq_denom_degree [IsAlgClosed F] (v : FractionRing F[X]) (s : Finset F)
    (hd : (ratModel v).denom.roots.toFinset ⊆ s) :
    (∑ x ∈ s, (-ord x v).toNat) = (ratModel v).denom.natDegree := by
  simpa only [neg_ord_eq_denom_mult] using sum_multiplicities_eq_degree (ratModel v).denom s hd

/-- A function with no finite pole over an algebraically closed field is polynomial. -/
theorem exists_polynomial_of_no_poles [IsAlgClosed F] (v : FractionRing F[X])
    (h : ∀ x, 0 ≤ ord x v) : ∃ p : F[X], algebraMap F[X] _ p = v := by
  classical
  let R := ratModel v
  have e := sum_neg_ord_eq_denom_degree v R.denom.roots.toFinset Finset.Subset.rfl
  have z : ∀ x ∈ R.denom.roots.toFinset, (-ord x v).toNat = 0 := fun x _ => by
    have hx := h x
    omega
  rw [Finset.sum_eq_zero z] at e
  have u : R.denom = 1 := R.monic_denom.natDegree_eq_zero.mp e.symm
  refine ⟨R.num, ratModel.injective ?_⟩
  rw [AlgEquiv.commutes]
  have t := R.num_div_denom
  rw [u, map_one, div_one] at t
  exact t



end

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace

end Merged_NativePlaceOrder6407

-- merged module NativePlaceDegree6407
section Merged_NativePlaceDegree6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial
open scoped BigOperators

set_option autoImplicit false

variable {F : Type*} [Field F]

local notation "E" => FractionRing F[X]
local notation "ι" => algebraMap F[X] E

/-- Degree at infinity with the same sign as numerator degree minus
denominator degree. The finite signed orders sum to this degree. -/
noncomputable abbrev spatialDegree (v : E) : ℤ := (ratModel v).intDegree

@[simp] theorem spatialDegree_algebraMap (p : F[X]) : spatialDegree (ι p) = p.natDegree := by
  rw [spatialDegree, AlgEquiv.commutes, RatFunc.intDegree_polynomial]

theorem spatialDegree_mul {u v : E} (un : u≠0) (vn : v≠0) :
    spatialDegree (u*v)=spatialDegree u+spatialDegree v := by
  rw [spatialDegree,map_mul,RatFunc.intDegree_mul ((_root_.map_ne_zero ratModel).mpr un)
    ((_root_.map_ne_zero ratModel).mpr vn)]

theorem spatialDegree_div {u v : E} (un : u≠0) (vn : v≠0) :
    spatialDegree (u/v)=spatialDegree u-spatialDegree v := by
  rw [spatialDegree,map_div₀,RatFunc.intDegree_div ((_root_.map_ne_zero ratModel).mpr un)
    ((_root_.map_ne_zero ratModel).mpr vn)]

theorem spatialDegree_pow {u : E} (un : u≠0) (n : ℕ) :
    spatialDegree (u^n)=n*spatialDegree u := by
  induction n with
  | zero => simp [spatialDegree]
  | succ n ih =>
      rw [pow_succ,spatialDegree_mul (pow_ne_zero n un) un,ih,Nat.cast_succ,add_mul,one_mul]

theorem spatialDegree_add_le {u v : E} (hn : u+v ≠ 0) :
    spatialDegree (u+v)≤max (spatialDegree u) (spatialDegree v) := by
  have h := (_root_.map_ne_zero ratModel).mpr hn
  rw [map_add] at h
  simpa only [spatialDegree,map_add] using RatFunc.intDegree_add_le h

/-- At infinity the strictly larger degree cannot cancel. -/
theorem spatialDegree_add_of_lt {u v : E} (_un : u≠0) (vn : v≠0)
    (h : spatialDegree u < spatialDegree v) :
    u+v ≠ 0 ∧ spatialDegree (u+v)=spatialDegree v := by
  have neg (z : E) : spatialDegree (-z)=spatialDegree z := by simp [spatialDegree]
  have hn : u+v≠0 := by
    intro e
    rw [eq_neg_of_add_eq_zero_left e,neg] at h
    exact (lt_irrefl _ h)
  refine ⟨hn,le_antisymm ?_ ?_⟩
  · simpa only [max_eq_right h.le] using spatialDegree_add_le hn
  · have e : u+v+-u=v := by ring
    have m := spatialDegree_add_le (e.symm ▸ vn)
    rw [e,neg] at m
    omega

theorem spatialDegree_extend {L : Type*} [Field L] (f : F →+* L) (u : E) (un : u≠0) :
    spatialDegree (extend f u)=spatialDegree u := by
  obtain ⟨p,q,qn,repr⟩ := IsFractionRing.div_surjective F[X] u
  have qne := nonZeroDivisors.ne_zero qn
  have pne : p≠0 := fun z => un (by rw [←repr,z,map_zero,zero_div])
  have pn' := (Polynomial.map_ne_zero_iff f.injective).mpr pne
  have qn' := (Polynomial.map_ne_zero_iff f.injective).mpr qne
  have nz₁ (p : F[X]) (pn : p≠0) : ι p≠0 :=
    fun z => pn ((IsFractionRing.injective F[X] E) (by simpa using z))
  have nz₂ (p : L[X]) (pn : p≠0) : (algebraMap L[X] (FractionRing L[X])) p≠0 :=
    fun z => pn ((IsFractionRing.injective L[X] (FractionRing L[X])) (by simpa using z))
  rw [←repr,map_div₀,extend_algebraMap,extend_algebraMap,
    spatialDegree_div (nz₂ _ pn') (nz₂ _ qn'),spatialDegree_div (nz₁ _ pne) (nz₁ _ qne),
    spatialDegree_algebraMap,spatialDegree_algebraMap,spatialDegree_algebraMap,spatialDegree_algebraMap,
    natDegree_map_eq_of_injective f.injective,natDegree_map_eq_of_injective f.injective]



end ProximityPrize.SubmissionBinaryLower.B6407NativePlace

end Merged_NativePlaceDegree6407

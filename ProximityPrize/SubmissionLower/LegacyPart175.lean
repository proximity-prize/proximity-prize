-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart168
import ArkLib.ToMathlib.RingTheory.MvPolynomial.AffineDegree
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.TrivSqZeroExt.Basic
import ArkLib.Data.MvPolynomial.WeightAtMost
import Mathlib.Algebra.MvPolynomial.Polynomial
set_option linter.all false

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000
set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency false
namespace Koala6971.Order2.Seal83
noncomputable section
open K1 (I K p)
open K1_14 (L FX Seeds Equation Jet triangle)
open K1_14_1 (PoleData CRTLift SeedPoly)
open K1_14_2_2_2_1 (jetDegree seedDegree jetDegree_le seedDegree_le)
open scoped Polynomial BigOperators Differential nonZeroDivisors
structure RingDeriv (R : Type*) [CommRing R] where
  toFun : R → R
  map_add' : ∀ x y, toFun (x + y) = toFun x + toFun y
  map_mul' : ∀ x y, toFun (x * y) = x * toFun y + y * toFun x
instance {R : Type*} [CommRing R] : FunLike (RingDeriv R) R R where
  coe := RingDeriv.toFun
  coe_injective f g h := by cases f; cases g; congr
namespace RingDeriv
variable {R : Type*} [CommRing R] (δ : RingDeriv R)
@[simp] theorem map_add (x y : R) : δ (x + y) = δ x + δ y := δ.map_add' x y
theorem leibniz (x y : R) : δ (x * y) = x * δ y + y * δ x := δ.map_mul' x y
@[simp] theorem map_zero : δ 0 = 0 := by
  have h := δ.map_add 0 0; rw [add_zero] at h
  exact add_left_cancel (a := δ 0) (by rw [add_zero]; exact h.symm)
@[simp] theorem map_one : δ 1 = 0 := by
  have h := δ.leibniz 1 1; rw [one_mul, one_mul] at h
  exact add_left_cancel (a := δ 1) (by rw [add_zero]; exact h.symm)
theorem map_sum {ι : Type*} (S : Finset ι) (f : ι → R) :
    δ (∑ i ∈ S, f i) = ∑ i ∈ S, δ (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [δ.map_zero]
  | insert a S ha ih => rw [Finset.sum_insert ha, δ.map_add, ih, Finset.sum_insert ha]
theorem map_pow (x : R) (n : ℕ) : δ (x ^ n) = (n : R) * x ^ (n - 1) * δ x := by
  induction n with
  | zero => simp [δ.map_one]
  | succ n ih =>
    rw [pow_succ, δ.leibniz, ih]
    cases n with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; rw [pow_succ]; ring
end RingDeriv
private def liftDerivFracJet {R : Type*} [CommRing R] [IsDomain R] (δ : RingDeriv R) :
    FractionRing R →+* TrivSqZeroExt (FractionRing R) (FractionRing R) :=
  let inc := algebraMap R (FractionRing R)
  let jetR : R →+* TrivSqZeroExt (FractionRing R) (FractionRing R) :=
    { toFun := fun a => (inc a, inc (δ a))
      map_zero' := by apply TrivSqZeroExt.ext <;> simp [inc]
      map_one' := by apply TrivSqZeroExt.ext <;> simp [inc]
      map_add' := fun a b => by
        apply TrivSqZeroExt.ext
        · exact map_add inc a b
        · change inc (δ (a + b)) = inc (δ a) + inc (δ b)
          rw [δ.map_add, map_add]
      map_mul' := fun a b => by
        apply TrivSqZeroExt.ext
        · exact map_mul inc a b
        · change inc (δ (a * b)) = inc a * inc (δ b) + inc (δ a) * inc b
          rw [δ.leibniz, map_add, map_mul, map_mul, mul_comm (inc b)] }
  IsLocalization.lift (M := nonZeroDivisors R) (g := jetR) fun d =>
    TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (show IsUnit (inc d.val) from
      ((map_ne_zero_iff inc (IsFractionRing.injective R (FractionRing R))).mpr
        (nonZeroDivisors.ne_zero d.property)).isUnit)
def liftDerivFrac {R : Type*} [CommRing R] [IsDomain R]
    (δ : RingDeriv R) : RingDeriv (FractionRing R) := by
  let jetF := liftDerivFracJet δ
  have hfst : ∀ x : FractionRing R, (jetF x).fst = x := by
    let fst : TrivSqZeroExt (FractionRing R) (FractionRing R) →+* FractionRing R :=
      (TrivSqZeroExt.fstHom (FractionRing R) (FractionRing R) (FractionRing R)).toRingHom
    have heq : fst.comp jetF = RingHom.id _ := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors R)
      apply RingHom.ext; intro a
      change (liftDerivFracJet δ (algebraMap R (FractionRing R) a)).fst = algebraMap R (FractionRing R) a
      rw [liftDerivFracJet, IsLocalization.lift_eq]; rfl
    exact RingHom.congr_fun heq
  exact
    { toFun := fun x => (jetF x).snd
      map_add' := fun x y => by rw [map_add]; rfl
      map_mul' := fun x y => by
        rw [map_mul]
        change (jetF x).fst * (jetF y).snd + (jetF x).snd * (jetF y).fst = _
        rw [hfst x, hfst y, mul_comm (jetF x).snd y] }
theorem liftDerivFrac_alg {R : Type*} [CommRing R] [IsDomain R]
    (δ : RingDeriv R) (a : R) :
    liftDerivFrac δ (algebraMap R (FractionRing R) a) = algebraMap R (FractionRing R) (δ a) := by
  change (liftDerivFracJet δ (algebraMap R (FractionRing R) a)).snd = _
  rw [liftDerivFracJet, IsLocalization.lift_eq]
  rfl
def polyCoeffDeriv {R : Type*} [CommRing R] (δ : RingDeriv R) : RingDeriv (Polynomial R) where
  toFun P := P.sum fun n c => Polynomial.monomial n (δ c)
  map_add' P Q := by
    apply Polynomial.ext; intro n
    have hS : ∀ (T : Polynomial R),
        (T.sum fun m c => Polynomial.monomial m (δ c)).coeff n = δ (T.coeff n) := by
      intro T
      rw [Polynomial.sum_def, Polynomial.finsetSum_coeff]
      by_cases hn : n ∈ T.support
      · rw [Finset.sum_eq_single n]
        · simp
        · intro b _ hne; simp [Polynomial.coeff_monomial, hne]
        · intro h; exact (h hn).elim
      · rw [Polynomial.notMem_support_iff.mp hn, δ.map_zero]
        apply Finset.sum_eq_zero; intro b hb
        have hne : b ≠ n := fun h => hn (h ▸ hb)
        simp [Polynomial.coeff_monomial, hne]
    rw [Polynomial.coeff_add, hS (P + Q), hS P, hS Q, Polynomial.coeff_add, δ.map_add]
  map_mul' P Q := by
    apply Polynomial.ext; intro n
    have hS : ∀ (T : Polynomial R) (k : ℕ),
        (T.sum fun m c => Polynomial.monomial m (δ c)).coeff k = δ (T.coeff k) := by
      intro T k
      rw [Polynomial.sum_def, Polynomial.finsetSum_coeff]
      by_cases hk : k ∈ T.support
      · rw [Finset.sum_eq_single k]
        · simp
        · intro b _ hne; simp [Polynomial.coeff_monomial, hne]
        · intro h; exact (h hk).elim
      · rw [Polynomial.notMem_support_iff.mp hk, δ.map_zero]
        apply Finset.sum_eq_zero; intro b hb
        have hne : b ≠ k := fun h => hk (h ▸ hb)
        simp [Polynomial.coeff_monomial, hne]
    rw [hS (P * Q) n, Polynomial.coeff_add, mul_comm Q (P.sum _), Polynomial.coeff_mul,
      Polynomial.coeff_mul, Polynomial.coeff_mul, δ.map_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro uv _
    simp only [hS, δ.leibniz]
    ring
theorem polyCoeffDeriv_coeff {R : Type*} [CommRing R] (δ : RingDeriv R)
    (P : Polynomial R) (n : ℕ) : (polyCoeffDeriv δ P).coeff n = δ (P.coeff n) := by
  change (P.sum fun m c => Polynomial.monomial m (δ c)).coeff n = _
  rw [Polynomial.sum_def, Polynomial.finsetSum_coeff]
  by_cases hn : n ∈ P.support
  · rw [Finset.sum_eq_single n]
    · simp
    · intro b _ hne; simp [Polynomial.coeff_monomial, hne]
    · intro h; exact (h hn).elim
  · rw [Polynomial.notMem_support_iff.mp hn, δ.map_zero]
    apply Finset.sum_eq_zero; intro b hb
    have hne : b ≠ n := fun h => hn (h ▸ hb)
    simp [Polynomial.coeff_monomial, hne]
end
end Koala6971.Order2.Seal83
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000
set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency false
end

section
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
namespace Koala7054.Contact
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv polyCoeffDeriv_coeff)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X hasse2_add hasse2_mul hasse2_map grade2 jetOrder2 coeffAt2 atPhysical2 physical2 evalSeedAt evalAt2 sourceHasse2 coeffAt2_sourceHasse2 seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators
variable {R : Type} [CommRing R] {ι : Type}
variable (δ : RingDeriv R)
def vary (f : MvPolynomial ι R) : MvPolynomial ι R :=
  ∑ a ∈ f.support, MvPolynomial.monomial a (δ (f.coeff a))
lemma vary_coeff (f : MvPolynomial ι R) (a : ι →₀ ℕ) :
    (vary δ f).coeff a = δ (f.coeff a) := by
  classical
  rw [vary,MvPolynomial.coeff_sum]
  by_cases ha : a ∈ f.support
  · rw [Finset.sum_eq_single_of_mem a ha]
    · simp
    · intro b _ hne
      simp [MvPolynomial.coeff_monomial,hne,Ne.symm hne]
  · rw [MvPolynomial.notMem_support_iff.mp ha,δ.map_zero]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hne : b ≠ a := fun e => ha (e ▸ hb)
    simp [MvPolynomial.coeff_monomial,hne,Ne.symm hne]
def varyD (δ : RingDeriv R) : RingDeriv (MvPolynomial ι R) where
  toFun := vary δ
  map_add' f g := by
    ext a
    rw [MvPolynomial.coeff_add,vary_coeff,vary_coeff,vary_coeff,MvPolynomial.coeff_add,δ.map_add]
  map_mul' f g := by
    classical
    ext a
    rw [MvPolynomial.coeff_add,vary_coeff,MvPolynomial.coeff_mul,
      δ.map_sum,MvPolynomial.coeff_mul,mul_comm g,MvPolynomial.coeff_mul,←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [δ.leibniz,vary_coeff,vary_coeff,mul_comm (g.coeff e.2)]
end
end Koala7054.Contact
end

section
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
namespace Koala7054.Contact
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv polyCoeffDeriv_coeff)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X hasse2_add hasse2_mul hasse2_map grade2 jetOrder2 coeffAt2 atPhysical2 physical2 evalSeedAt evalAt2 sourceHasse2 coeffAt2_sourceHasse2 seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators
variable {R : Type} [CommRing R] {ι : Type}
variable (δ : RingDeriv R)
lemma varyD_coeff (f : MvPolynomial ι R) (a : ι →₀ ℕ) :
    (varyD δ f).coeff a = δ (f.coeff a) := vary_coeff _ _ _
lemma varyD_C (x : R) :
    varyD δ (MvPolynomial.C x : MvPolynomial ι R) = MvPolynomial.C (δ x) := by
  classical
  ext a
  rw [varyD_coeff,MvPolynomial.coeff_C,MvPolynomial.coeff_C]
  split_ifs <;> simp
def partialD (i : ι) : RingDeriv (MvPolynomial ι R) where
  toFun := MvPolynomial.pderiv i
  map_add' := fun a b => map_add _ _ _
  map_mul' a b := by rw [Derivation.leibniz];rfl
abbrev seedD (i : Fin 2) : RingDeriv SeedPoly := partialD i
abbrev src (i : Fin 2) : RingDeriv Source2 := varyD (polyCoeffDeriv (seedD i))
abbrev outD (i : Fin 2) : RingDeriv RawSource2 :=
  varyD (polyCoeffDeriv (liftDerivFrac (seedD i)))
lemma varyD_map {R' : Type} [CommRing R'] {δ' : RingDeriv R'}
    (φ : R →+* R') (h : ∀ a, δ' (φ a) = φ (δ a)) (f : Polynomial R) :
    polyCoeffDeriv δ' (Polynomial.map φ f) = Polynomial.map φ (polyCoeffDeriv δ f) := by
  ext a
  rw [polyCoeffDeriv_coeff,Polynomial.coeff_map, Polynomial.coeff_map,polyCoeffDeriv_coeff,h]
lemma seedD_const (i : Fin 2) (x : L) : seedD i (MvPolynomial.C x) = 0 := by
  exact MvPolynomial.pderiv_C
end
end Koala7054.Contact
end

section
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
namespace Koala7054.Contact
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv polyCoeffDeriv_coeff)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X hasse2_add hasse2_mul hasse2_map grade2 jetOrder2 coeffAt2 atPhysical2 physical2 evalSeedAt evalAt2 sourceHasse2 coeffAt2_sourceHasse2 seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators
variable {R : Type} [CommRing R] {ι : Type}
variable {B : Type} [CommRing B]
def linD (a : R) (D : RingDeriv R) : RingDeriv R where
  toFun x := a * D x
  map_add' x y := by rw [D.map_add,mul_add]
  map_mul' x y := by rw [D.leibniz];ring
def plusD (D E : RingDeriv R) : RingDeriv R where
  toFun x := D x + E x
  map_add' x y := by rw [D.map_add,E.map_add];ring
  map_mul' x y := by rw [D.leibniz,E.leibniz];ring
lemma linD_eq (a : R) (D : RingDeriv R) (x : R) : linD a D x = a * D x := rfl
lemma plusD_eq (D E : RingDeriv R) (x : R) : plusD D E x = D x + E x := rfl
theorem transfer (φ : MvPolynomial ι R →+* B)
    (D : RingDeriv (MvPolynomial ι R)) (E : RingDeriv B) (a : B)
    (hC : ∀ c, a * φ (D (MvPolynomial.C c)) = E (φ (MvPolynomial.C c)))
    (hX : ∀ i, a * φ (D (MvPolynomial.X i)) = E (φ (MvPolynomial.X i)))
    (P : MvPolynomial ι R) :
    a * φ (D P) = E (φ P) := by
  induction P using MvPolynomial.induction_on with
  | C k => exact hC _
  | add x y hx hy =>
    rw [D.map_add,map_add,mul_add,hx,hy,map_add,E.map_add]
  | mul_X x i hx =>
    rw [D.leibniz,map_add,map_mul,map_mul,map_mul,E.leibniz,←hx,←hX]
    ring
lemma dvd_diff (D : RingDeriv R) {H f : R} {n : ℕ}
    (hz : D H = 0) (h : H^n ∣ f) : H^n ∣ D f := by
  obtain ⟨g,rfl⟩ := h
  rw [D.leibniz,D.map_pow,hz,mul_zero,mul_zero,add_zero]
  exact dvd_mul_right _ _
lemma dvd_transfer (φ : MvPolynomial ι R →+* B)
    (D : RingDeriv (MvPolynomial ι R)) (E : RingDeriv B) {H : B}
    (hD : ∀ P, H^3 * φ (D P) = E (φ P))
    (hz : E H = 0) (hne : H ≠ 0) [IsDomain B]
    {P : MvPolynomial ι R} {n : ℕ} (h : H^n ∣ φ P) :
    H^(n-3) ∣ φ (D P) := by
  by_cases ht : 3 ≤ n
  · rw [←mul_dvd_mul_iff_left (pow_ne_zero 3 hne)]
    rw [hD,←pow_add,Nat.add_sub_of_le ht]
    exact dvd_diff E hz h
  · simp [Nat.sub_eq_zero_of_le (le_of_not_ge ht)]
end
end Koala7054.Contact
end

section
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
namespace Koala7054.Contact
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv polyCoeffDeriv_coeff)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X hasse2_add hasse2_mul hasse2_map grade2 jetOrder2 coeffAt2 atPhysical2 physical2 evalSeedAt evalAt2 sourceHasse2 coeffAt2_sourceHasse2 seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators
variable {R : Type} [CommRing R] {ι : Type}
abbrev Triple (R : Type) [CommRing R] := MvPolynomial (Fin 3) R
def corner (a b c : Triple R) (i : Fin 3) : RingDeriv (Triple R) :=
  ![plusD (linD (a^2) (partialD 0))
      (plusD (linD (-(a*b)) (partialD 1)) (linD (b^2-a*c) (partialD 2))),
    plusD (linD (a^2) (partialD 1)) (linD (-(a*b)) (partialD 2)),
    linD (a^2) (partialD 2)] i
lemma partialD_val (i : ι) (f : MvPolynomial ι R) : partialD i f = pderiv i f := rfl
lemma corner_C (a b c : Triple R) (i : Fin 3) (x : R) :
    corner a b c i (MvPolynomial.C x) = 0 := by
  fin_cases i <;> simp [corner,plusD_eq,linD_eq,partialD_val]
def triMap (a b c l m n : R) (j : Fin 3) : Triple R :=
  ![MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C l,
    MvPolynomial.C a * MvPolynomial.X 1 + MvPolynomial.C b * MvPolynomial.X 0 + MvPolynomial.C m,
    MvPolynomial.C a * MvPolynomial.X 2 + MvPolynomial.C b * MvPolynomial.X 1 +
     MvPolynomial.C c * MvPolynomial.X 0 + MvPolynomial.C n] j
lemma corner_X (a b c l m n : R) (i j : Fin 3) :
    corner (MvPolynomial.C a) (MvPolynomial.C b) (MvPolynomial.C c) i
      (triMap a b c l m n j) = if j = i then MvPolynomial.C a ^ 3 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [corner,plusD_eq,linD_eq,partialD_val,triMap,Derivation.leibniz,
      smul_eq_mul,MvPolynomial.pderiv_X,Pi.single_apply] <;> ring
end
end Koala7054.Contact
end

section
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
namespace Koala7054.Contact
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv polyCoeffDeriv_coeff)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X hasse2_add hasse2_mul hasse2_map grade2 jetOrder2 coeffAt2 atPhysical2 physical2 evalSeedAt evalAt2 sourceHasse2 coeffAt2_sourceHasse2 seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators
variable {R : Type} [CommRing R] {ι : Type}
def repair (a b c : R) (t : Fin 3 → Triple R) : RingDeriv (Triple R) :=
  let D := corner (MvPolynomial.C a) (MvPolynomial.C b) (MvPolynomial.C c)
  plusD (linD (t 0) (D 0)) (plusD (linD (t 1) (D 1)) (linD (t 2) (D 2)))
lemma repair_C (a b c : R) (t : Fin 3 → Triple R) (x : R) :
    repair a b c t (MvPolynomial.C x) = 0 := by simp [repair,plusD_eq,linD_eq,corner_C]
lemma repair_X (a b c l m n : R) (t : Fin 3 → Triple R) (j : Fin 3) :
    repair a b c t (triMap a b c l m n j) = MvPolynomial.C a ^ 3 * t j := by
  fin_cases j <;> simp [repair,plusD_eq,linD_eq,corner_X,mul_comm]
variable {B : Type} [CommRing B] [IsDomain R]
lemma tri_dvd (φ : Triple B →+* Triple R)
    (D : RingDeriv (Triple B)) (E : RingDeriv (Triple R)) (a b c l m n : R)
    (ha : a ≠ 0) (hz : E (MvPolynomial.C a) = 0)
    (hC : ∀ x, φ (D (MvPolynomial.C x)) = E (φ (MvPolynomial.C x)))
    (hφ : ∀ x, ∃ r, φ (MvPolynomial.C x) = MvPolynomial.C r)
    (hX : ∀ j, φ (MvPolynomial.X j) = triMap a b c l m n j)
    {P : Triple B} {s : ℕ} (hp : MvPolynomial.C a ^ s ∣ φ P) :
    MvPolynomial.C a ^ (s-3) ∣ φ (D P) := by
  let t : Fin 3 → Triple R := fun j => φ (D (MvPolynomial.X j)) - E (φ (MvPolynomial.X j))
  let V := plusD (linD (MvPolynomial.C a ^ 3) E) (repair a b c t)
  refine dvd_transfer φ D V (transfer φ D V _ ?_ ?_) ?_
    (MvPolynomial.C_ne_zero.mpr ha) hp
  · intro x
    obtain ⟨r,hr⟩ := hφ x
    rw [hC,hr]
    simp [V,plusD_eq,linD_eq,repair_C]
  · intro j
    rw [plusD_eq,linD_eq,hX,repair_X]
    dsimp [t]
    rw [hX]
    ring
  · simp [V,plusD_eq,linD_eq,hz,repair_C]
end
end Koala7054.Contact
end

section
set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
namespace Koala7054.Contact
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv polyCoeffDeriv_coeff)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X hasse2_add hasse2_mul hasse2_map grade2 jetOrder2 coeffAt2 atPhysical2 physical2 evalSeedAt evalAt2 sourceHasse2 coeffAt2_sourceHasse2 seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators
variable {R : Type} [CommRing R] {ι : Type}
variable {H : Polynomial L} {l : Polynomial SeedField} {P : Source2} {n : ℕ}
abbrev block (H : Polynomial L) := H.map (algebraMap L SeedField)
abbrev shift (H : Polynomial L) (l : Polynomial SeedField) : Source2 →+* RawSource2 :=
  (forward2Gen H l).toRingHom
lemma shift_C (H : Polynomial L) (l : Polynomial SeedField) (x : Polynomial SeedPoly) :
    shift H l (MvPolynomial.C x) = MvPolynomial.C (x.map (algebraMap SeedPoly SeedField)) := by
  unfold shift forward2Gen; exact MvPolynomial.eval₂Hom_C _ _ x
lemma shift_X (H : Polynomial L) (l : Polynomial SeedField) (j : Fin 3) :
    shift H l (MvPolynomial.X j) =
      triMap (block H) (block H).derivative (hasse2 (block H)) l l.derivative (hasse2 l) j := by
  unfold shift forward2Gen; exact MvPolynomial.eval₂Hom_X' _ _ j
lemma block_ne (ha : H ≠ 0) : block H ≠ 0 :=
  Polynomial.map_ne_zero ha
lemma outD_block (i : Fin 2) (H : Polynomial L) :
    outD i (MvPolynomial.C (block H)) = 0 := by
  rw [outD,varyD_C]
  suffices polyCoeffDeriv (liftDerivFrac (seedD i)) (block H) = 0 by rw [this,map_zero]
  ext a
  rw [polyCoeffDeriv_coeff,block,Polynomial.coeff_map,Polynomial.coeff_zero,
    IsScalarTower.algebraMap_apply L SeedPoly SeedField,liftDerivFrac_alg,
    MvPolynomial.algebraMap_eq,seedD_const,map_zero]
def validAt (H : Polynomial L) (l : Polynomial SeedField) (n : ℕ) (P : Source2) :=
  MvPolynomial.C (block H) ^ n ∣ shift H l P
theorem validAt.seed (h : validAt H l n P) (ha : H ≠ 0) (i : Fin 2) :
    validAt H l (n-3) (src i P) := by
  apply tri_dvd (shift H l) (src i) (outD i) _ _ _ _ _ _ (block_ne ha)
    (outD_block i H) _ _ (shift_X H l) h
  · intro x
    rw [src,varyD_C,shift_C,shift_C,outD,varyD_C,
      varyD_map (seedD i) _ (liftDerivFrac_alg (seedD i))]
  · exact fun x => ⟨_,shift_C H l x⟩
end
end Koala7054.Contact
end

section
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
namespace Koala7054.Contact
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv polyCoeffDeriv_coeff)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X hasse2_add hasse2_mul hasse2_map grade2 jetOrder2 coeffAt2 atPhysical2 physical2 evalSeedAt evalAt2 sourceHasse2 coeffAt2_sourceHasse2 seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators
variable {R : Type} [CommRing R] {ι : Type}
variable {H : Polynomial L} {l : Polynomial SeedField} {P : Source2} {n : ℕ}
variable {h g : ℕ} {D : PoleData h} {Crt : CRTLift D} {i : Fin 2}
lemma hasse_seed (i : Fin 2) (P : Source2) :
    sourceHasse2 i 1 P = src i P := by
  apply MvPolynomial.ext; intro e
  apply Polynomial.ext; intro a
  rw [src,varyD_coeff,polyCoeffDeriv_coeff]
  apply MvPolynomial.ext; intro s
  change coeffAt2 (sourceHasse2 i 1 P) e a s = (MvPolynomial.pderiv i ((P.coeff e).coeff a)).coeff s
  rw [coeffAt2_sourceHasse2,seedCoeff_coeff_eq,MvPolynomial.coeff_pderiv,Nat.choose_one_right,
    Nat.cast_add,Nat.cast_one,mul_comm]
lemma hasse_id (i : Fin 2) (P : Source2) :
    sourceHasse2 i 0 P = P := by
  apply MvPolynomial.ext; intro e
  apply Polynomial.ext; intro a
  apply MvPolynomial.ext; intro s
  change coeffAt2 (sourceHasse2 i 0 P) e a s = _
  rw [coeffAt2_sourceHasse2,seedCoeff_coeff_eq]
  simp
lemma keep_slice (hv : P ∈ singleBlockPoleSliceSpace Crt i n g) (a : ℕ) :
    (src (otherBlock i))^[a] P ∈ singleBlockPoleSliceSpace Crt i n g := by
  induction a with
  | zero => exact hv
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← hasse_seed]
    exact sourceHasse2_other_mem_singleBlockPoleSliceSpace Crt i n g 1 ih
lemma seed_comm (i j : Fin 2) : Function.Commute (src i) (src j) := by
  intro P
  simpa only [hasse_seed] using sourceHasse2_comm i j 1 1 P
end
end Koala7054.Contact
end

section
set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
namespace Koala7054.Contact
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv polyCoeffDeriv_coeff)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X hasse2_add hasse2_mul hasse2_map grade2 jetOrder2 coeffAt2 atPhysical2 physical2 evalSeedAt evalAt2 sourceHasse2 coeffAt2_sourceHasse2 seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators
variable {R : Type} [CommRing R] {ι : Type}
variable {H : Polynomial L} {l : Polynomial SeedField} {P : Source2} {n : ℕ}
variable {h g : ℕ} {D : PoleData h} {Crt : CRTLift D} {i : Fin 2}
lemma validAt.seed_pow (hv : validAt H l n P) (ha : H ≠ 0) (i : Fin 2) (a : ℕ) :
    validAt H l (n-3*a) ((src i)^[a] P) := by
  induction a with
  | zero => simpa only [mul_zero,Nat.sub_zero,Function.iterate_zero_apply] using hv
  | succ a ih =>
    rw [Function.iterate_succ_apply',Nat.mul_succ,← Nat.sub_sub]
    exact ih.seed ha i
abbrev mixed (a b : ℕ) (P : Source2) := (src 1)^[b] ((src 0)^[a] P)
end
end Koala7054.Contact
end

import ProximityPrize.SubmissionLower.PluckerCentered
import ArkLib.ToMathlib.RingTheory.MvPolynomial.AffineDegree
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.TrivSqZeroExt.Basic
import ArkLib.Data.MvPolynomial.WeightAtMost
import Mathlib.Algebra.MvPolynomial.Polynomial
import ProximityPrize.SubmissionLower.Query7108
import ProximityPrize.SubmissionLower.Tiny7101
import ProximityPrize.SubmissionLower.Sky005

set_option linter.all false
set_option Elab.async false

section UnitLegacyPart175
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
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
end UnitLegacyPart175

section UnitLegacyPart176
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 510000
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
variable {h g n : ℕ} {D : PoleData h} {Crt : CRTLift D} {i : Fin 2} {P : Source2}
lemma step_seed (i : Fin 2) (a : ℕ) (P : Source2) :
    src i (sourceHasse2 i a P) = (a+1) • sourceHasse2 i (a+1) P := by
  rw [← hasse_seed]
  apply MvPolynomial.ext; intro e
  apply Polynomial.ext; intro b
  apply MvPolynomial.ext; intro s
  change coeffAt2 (sourceHasse2 i 1 (sourceHasse2 i a P)) e b s =
    coeffAt2 ((a+1) • sourceHasse2 i (a+1) P) e b s
  rw [← Nat.cast_smul_eq_nsmul L,Koala6971.Order2.coeffAt2_smul,
    coeffAt2_sourceHasse2,seedCoeff_coeff_eq,Nat.choose_one_right]
  change _ * coeffAt2 (sourceHasse2 i a P) e b (s + Finsupp.single i 1) = _
  rw [coeffAt2_sourceHasse2,seedCoeff_coeff_eq,coeffAt2_sourceHasse2,seedCoeff_coeff_eq,
    Finsupp.add_apply,Finsupp.single_eq_same,add_assoc s,← Finsupp.single_add,
    add_comm 1 a,← add_assoc,← mul_assoc,← mul_assoc,← Nat.cast_mul,← Nat.cast_mul]
  have hk := Nat.choose_mul_succ_eq (s i+a) a
  rw [show s i+a+1-a = s i+1 by omega,mul_comm _ (s i+a+1),
    Nat.add_one_mul_choose_eq] at hk
  rw [show s i+1+a = s i+a+1 by omega,mul_comm (s i+1),← hk,mul_comm _ (a+1)]
lemma nsmul_src (i : Fin 2) (a : ℕ) (P : Source2) :
    src i (a • P) = a • src i P := by
  induction a with
  | zero => simp
  | succ a ih => rw [succ_nsmul,(src i).map_add,ih,succ_nsmul]
lemma iter_seed (i : Fin 2) (a : ℕ) (P : Source2) :
    (src i)^[a] P = a.factorial • sourceHasse2 i a P := by
  induction a with
  | zero => simp [hasse_id]
  | succ a ih =>
    rw [Function.iterate_succ_apply',ih,nsmul_src,step_seed,smul_smul,
      Nat.factorial_succ,mul_comm]
lemma validAt.of_high (hv : P ∈ singleBlockPoleSliceSpace Crt i n g)
    {a : ℕ} (ha : a ≤ g) :
    validAt (D.block i) (singleLift i Crt) n ((src i)^[a] P) := by
  have hq := mem_singleBlockPoleSpace_of_sliceSpace Crt i n g hv
  have h0 : MvPolynomial.C ((block (D.block i))^n) ∣ shift (D.block i)
      (singleLift i Crt) (sourceHasse2 i a P) := hq a ha
  rw [map_pow] at h0
  rw [validAt,iter_seed,map_nsmul,nsmul_eq_mul]
  exact dvd_mul_of_dvd_right h0 _
lemma first_high (hv : P ∈ singleBlockPoleSliceSpace Crt 0 n g)
    {a : ℕ} (ha : a ≤ g) (b l j : ℕ) :
    validAt (D.block 0) (singleLift 0 Crt) (n-3*l) (mixed l j (mixed a b P)) := by
  rw [mixed,(seed_comm 1 0).iterate_iterate j l,mixed,← Function.iterate_add_apply,
    (seed_comm 1 0).iterate_iterate (j+b) a P]
  exact (validAt.of_high (keep_slice hv (j+b)) ha).seed_pow (D.monic 0).ne_zero 0 l
lemma second_high (hv : P ∈ singleBlockPoleSliceSpace Crt 1 n g)
    {b : ℕ} (hb : b ≤ g) (a l j : ℕ) :
    validAt (D.block 1) (singleLift 1 Crt) (n-3*j) (mixed l j (mixed a b P)) := by
  rw [mixed,mixed,(seed_comm 0 1).iterate_iterate l b,← Function.iterate_add_apply (src 0) l a P]
  exact (validAt.of_high (keep_slice hv (l+a)) hb).seed_pow (D.monic 1).ne_zero 1 j
end
end Koala7054.Contact
end

section
set_option autoImplicit false
set_option maxHeartbeats 1380000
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
open Koala6971.Order2 (cubic_remainder_dvd)
abbrev atL (P : Source2) (z : K) (sℓ : Polynomial L) : Polynomial L :=
  MvPolynomial.eval₂Hom (Polynomial.mapRingHom (evalSeedAt z)) ![sℓ, sℓ.derivative, hasse2 sℓ] P
theorem contact_lift {word : I → L} {m : ℕ} {P : Source2} (hP : P ∈ physical2 word m)
    (z : K) (S : Polynomial L) (k : I) (hhit : (S).eval (nodeL k) = word k) :
    (Polynomial.X - Polynomial.C (nodeL k)) ^ m ∣ atL P z S := by
  let x := nodeL k
  let r := word k
  let sL := S
  let t : Polynomial L := Polynomial.X - Polynomial.C x
  let η : Polynomial L := sL - Polynomial.C r - t * sL.derivative + t ^ 2 * hasse2 sL
  have hη : t ^ 3 ∣ η := cubic_remainder_dvd sL x r hhit
  let baseEv : Polynomial SeedPoly →+* Polynomial L :=
    Polynomial.eval₂RingHom (Polynomial.C.comp (evalSeedAt z)) t
  let evPhys : Source2 →+* Polynomial L :=
    MvPolynomial.eval₂Hom baseEv ![η, sL.derivative, hasse2 sL]
  have hcomp : evPhys (atPhysical2 x r P) = atL P z S := by
    have hbase_comp : ∀ q : Polynomial SeedPoly,
        baseEv (Polynomial.eval₂AlgHom (IsScalarTower.toAlgHom L SeedPoly (Polynomial SeedPoly))
          (Polynomial.X (R := SeedPoly) + Polynomial.C (MvPolynomial.C x))
          (fun _ => Commute.all _ _) q) = q.map (evalSeedAt z) := by
      intro q
      induction q using Polynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ => simp only [map_add, Polynomial.map_add, hp₁, hp₂]
      | monomial n c =>
        rw [Polynomial.eval₂AlgHom_apply, Polynomial.eval₂_monomial]
        change baseEv (Polynomial.C c * (Polynomial.X + Polynomial.C (MvPolynomial.C x)) ^ n) =
          (Polynomial.monomial n c).map (evalSeedAt z)
        simp only [map_mul, map_pow, map_add, baseEv, Polynomial.coe_eval₂RingHom,
          Polynomial.eval₂_C, Polynomial.eval₂_X, RingHom.comp_apply, Polynomial.map_monomial, t]
        have hce : evalSeedAt z (MvPolynomial.C x) = x := by simp [evalSeedAt]
        rw [hce, sub_add_cancel, Polynomial.C_mul_X_pow_eq_monomial]
    have hhom : evPhys.comp (atPhysical2 x r).toRingHom =
        MvPolynomial.eval₂Hom (Polynomial.mapRingHom (evalSeedAt z))
          ![sL, sL.derivative, hasse2 sL] := by
      apply MvPolynomial.ringHom_ext
      · intro q
        have h1 : atPhysical2 x r (MvPolynomial.C q) =
            MvPolynomial.C (Polynomial.eval₂AlgHom (IsScalarTower.toAlgHom L SeedPoly (Polynomial SeedPoly))
              (Polynomial.X (R := SeedPoly) + Polynomial.C (MvPolynomial.C x))
              (fun _ => Commute.all _ _) q) := by
          simp only [atPhysical2, AlgHom.coe_comp, Function.comp_apply, MvPolynomial.mapAlgHom_apply,
            MvPolynomial.map_C, AlgHom.coe_restrictScalars', MvPolynomial.aeval_C,
            Algebra.algebraMap_eq_smul_one, MvPolynomial.smul_eq_C_mul, mul_one]
          rfl
        change evPhys (atPhysical2 x r (MvPolynomial.C q)) = _
        rw [h1]
        simp only [evPhys, MvPolynomial.eval₂Hom_C, Polynomial.coe_mapRingHom]
        exact hbase_comp q
      · intro j
        fin_cases j
        · have h1 : atPhysical2 x r (MvPolynomial.X 0) =
              MvPolynomial.C (Polynomial.C (MvPolynomial.C r)) + MvPolynomial.X 0 +
                MvPolynomial.C (Polynomial.X (R := SeedPoly)) * MvPolynomial.X 1 -
                MvPolynomial.C ((Polynomial.X (R := SeedPoly)) ^ 2) * MvPolynomial.X 2 := by
            simp [atPhysical2]
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, MvPolynomial.eval₂Hom_X',
            Matrix.cons_val_zero]
          change evPhys (atPhysical2 x r (MvPolynomial.X 0)) = sL
          rw [h1]
          simp only [evPhys, map_sub, map_add, map_mul, map_pow, MvPolynomial.eval₂Hom_C,
            MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            Matrix.cons_val_two, Matrix.tail_cons, baseEv, Polynomial.coe_eval₂RingHom,
            Polynomial.eval₂_C, Polynomial.eval₂_X, RingHom.comp_apply, η]
          have hcr : evalSeedAt z (MvPolynomial.C r) = r := by simp [evalSeedAt]
          rw [hcr]; ring
        · simp [atPhysical2, evPhys]
        · simp [atPhysical2, evPhys]
    exact RingHom.congr_fun hhom P
  rw [← hcomp]
  let Q := atPhysical2 x r P
  change t ^ m ∣ evPhys Q
  rw [Q.as_sum, map_sum]
  apply Finset.dvd_sum
  intro e _
  change t ^ m ∣ MvPolynomial.eval₂Hom baseEv ![η, sL.derivative, hasse2 sL] (MvPolynomial.monomial e (Q.coeff e))
  rw [MvPolynomial.eval₂Hom_monomial]
  have he : baseEv (Q.coeff e) = ∑ a ∈ (Q.coeff e).support,
      Polynomial.C (evalSeedAt z ((Q.coeff e).coeff a)) * t ^ a := by
    dsimp only [baseEv]
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum]
    rfl
  rw [he, Finset.sum_mul]
  apply Finset.dvd_sum
  intro a _
  by_cases hlt : a + 3 * e 0 < m
  · have hzero : (Q.coeff e).coeff a = 0 := by
      apply MvPolynomial.ext
      intro u
      simpa [coeffAt2, Q] using hP k e a u hlt
    simp [hzero]
  · have hge : m ≤ a + 3 * e 0 := by omega
    have hprod : t ^ (3 * e 0) ∣ e.prod (fun j n => (![η, sL.derivative, hasse2 sL] j) ^ n) := by
      rw [Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons]
      rw [pow_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hη (e 0)) _) _
    have hmul : t ^ (a + 3 * e 0) ∣
        Polynomial.C (evalSeedAt z ((Q.coeff e).coeff a)) * t ^ a *
          e.prod (fun j n => (![η, sL.derivative, hasse2 sL] j) ^ n) := by
      rw [pow_add, mul_assoc]
      exact dvd_mul_of_dvd_right (mul_dvd_mul_left (t ^ a) hprod) _
    exact (pow_dvd_pow t hge).trans hmul
end
end Koala7054.Contact
end

section
set_option autoImplicit false
set_option maxHeartbeats 590000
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
open K1_13 (Geom Row jet OrderAt atJet)
open P0_9_4 (line eval_line coeff_contact order_of_locator_lines)
variable {τ : ℕ}
private def LineBound (τ : ℕ) (F:Polynomial (Polynomial Geom)) (b:ℕ):Prop:=
  ∀ j,(F.coeff j).natDegree ≤ b + τ * j
private theorem lineBound_mul {F G:Polynomial (Polynomial Geom)} {a b:ℕ}
    (hF:LineBound τ F a) (hG:LineBound τ G b):LineBound τ (F * G) (a + b):=by
  intro j
  rw [Polynomial.coeff_mul]
  apply natDegree_sum_le_of_forall_le
  intro ij hij
  have hsum:=Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  refine natDegree_mul_le.trans ((Nat.add_le_add (hF ij.1) (hG ij.2)).trans ?_)
  rw [← hsum,Nat.mul_add]
  omega
private theorem lineBound_C (f:Polynomial Geom) {a:ℕ} (hf:f.natDegree ≤ a) :
    LineBound τ (Polynomial.C f) a:=by
  intro j
  by_cases h:j = 0
  · simpa [h] using hf
  · simp [Polynomial.coeff_C,h]
private theorem lineBound_prod {ι:Type*} (A:Finset ι)
    (f:ι → Polynomial (Polynomial Geom)) (b:ι → ℕ) (hf: ∀ i ∈ A,LineBound τ (f i) (b i)) :
    LineBound τ (∏ i ∈ A,f i) (∑ i ∈ A,b i):=by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using lineBound_C (τ:=τ) (1:Polynomial Geom) (a:=0) (by simp)
  | insert i A hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    exact lineBound_mul (hf i (Finset.mem_insert_self _ _))
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))
private theorem lineBound_pow {f:Polynomial (Polynomial Geom)} {b:ℕ}
    (hf:LineBound τ f b) (n:ℕ):LineBound τ (f ^ n) (b * n):=by
  induction n with
  | zero => simpa using lineBound_C (τ:=τ) (1:Polynomial Geom) (a:=0) (by simp)
  | succ n ih =>
    rw [pow_succ,Nat.mul_succ]
    exact lineBound_mul ih hf
theorem line_degree {k : ℕ} (hk : 2 ≤ k) (Q:Row 3) (T U:Polynomial Geom) (t:ℕ)
    (hQ : ∀ a ∈ Q.support, (Q.coeff a).natDegree + ∑ i ∈ a.support, (k - i.val) * a i ≤ t) (hT:T.natDegree ≤ k) (hU:U.natDegree ≤ k + τ)
    (j:ℕ): ((line Q T U).coeff j).natDegree ≤ t + τ * j:=by
  let b (i:Fin 3):ℕ:=k - i.val
  let F (i:Fin 3):Polynomial (Polynomial Geom):=
    Polynomial.C (K1_13.jet T i) + Polynomial.C (K1_13.jet U i) * Polynomial.X
  have hF (i:Fin 3):LineBound τ (F i) (b i):=by
    intro j0
    have ht: (K1_13.jet T i).natDegree ≤ b i:=
      (natDegree_hasseDeriv_le T i.val).trans (Nat.sub_le_sub_right hT _)
    have hu: (K1_13.jet U i).natDegree ≤ b i + τ:=by
      refine (natDegree_hasseDeriv_le U i.val).trans ((Nat.sub_le_sub_right hU _).trans ?_)
      have hi:=i.isLt
      change k + τ - i.val ≤ (k - i.val) + τ
      omega
    change ((F i).coeff j0).natDegree ≤ b i + τ * j0
    rw [show F i = _ from rfl,Polynomial.coeff_add,Polynomial.coeff_C,Polynomial.coeff_C_mul_X]
    by_cases h0:j0 = 0
    · simpa [h0] using ht
    · by_cases h1:j0 = 1
      · simpa [h1] using hu
      · simp [h0,h1]
  unfold line
  rw [MvPolynomial.eval₂_eq,Polynomial.finsetSum_coeff]
  apply natDegree_sum_le_of_forall_le
  intro a ha
  have hterm:=lineBound_mul (lineBound_C (Q.coeff a) le_rfl)
    (lineBound_prod a.support (fun i => F i ^ a i) (fun i => b i * a i)
      (fun i _ => lineBound_pow (hF i) (a i))) j
  exact hterm.trans (Nat.add_le_add_right (hQ a ha) _)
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
open K1_13 (Geom Row jet OrderAt atJet)
open P0_9_4 (line eval_line coeff_contact order_of_locator_lines)
lemma coeff_dvd (F : Polynomial (Polynomial L)) {q : Polynomial L} (hq : q ≠ 0)
    (h : ∀ c : L, q ∣ F.eval (Polynomial.C c)) (j : ℕ) : q ∣ F.coeff j := by
  by_cases h0 : F.coeff j = 0
  · rw [h0];exact dvd_zero _
  rw [IsAlgClosed.dvd_iff_roots_le_roots hq h0,Multiset.le_iff_count]
  intro x
  rw [Polynomial.count_roots,Polynomial.count_roots,Polynomial.le_rootMultiplicity_iff h0]
  exact coeff_contact F x _ (fun c => (Polynomial.pow_rootMultiplicity_dvd q x).trans (h c)) j
abbrev specialize (P : Source2) (z : K) : Row 3 :=
  MvPolynomial.map (Polynomial.mapRingHom (evalSeedAt z)) P
lemma atJet_eq (P : Source2) (z : K) (T : Polynomial L) :
    atJet (specialize P z) T = atL P z T := by
  change MvPolynomial.eval (jet T) (MvPolynomial.map _ P) = _
  rw [MvPolynomial.eval_map]
  have jets : jet T (n:=3) = ![T,T.derivative,hasse2 T] := by
    funext i
    fin_cases i <;> simp [jet,hasse2,Polynomial.hasseDeriv_one]
  rw [jets]
  rfl
lemma spread (k : ℕ) (hk : 2 ≤ k) (e : Fin 3 →₀ ℕ) :
    (∑ i ∈ e.support, (k-i.val)*e i) + jetOrder2 e = grade2 e * k := by
  change e.sum (fun i a => (k-i.val)*a) + _ = _
  rw [Finsupp.sum_fintype _ _ (by intro i; simp),Fin.sum_univ_three]
  simp only [Fin.val_zero,Fin.val_one,Fin.val_two,Nat.sub_zero,jetOrder2,grade2]
  have h1 := Nat.sub_add_cancel (show 1 ≤ k by omega)
  have h2 := Nat.sub_add_cancel hk
  nlinarith [congrArg (fun x => x * e 1) h1,congrArg (fun x => x * e 2) h2]
end
end Koala7054.Contact
end

section
set_option autoImplicit false
set_option maxHeartbeats 530000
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
open K1_13 (Geom Row jet OrderAt atJet)
open P0_9_4 (line eval_line coeff_contact order_of_locator_lines)
variable {D w t u A₀ A₁ k W m τ : ℕ} {P : Source2}
lemma degree_row (hP : P ∈ TriWeightedAmbient D w t u A₀ A₁ k W) (hk : 2 ≤ k)
    (z : K) (e : Fin 3 →₀ ℕ) (he : e ∈ (specialize P z).support) :
    ((specialize P z).coeff e).natDegree + ∑ i ∈ e.support, (k-i.val)*e i ≤ W-1 := by
  rw [MvPolynomial.mem_support_iff,specialize,MvPolynomial.coeff_map,Polynomial.coe_mapRingHom] at he
  rw [specialize,MvPolynomial.coeff_map,Polynomial.coe_mapRingHom]
  set d0 := ((P.coeff e).map (evalSeedAt z)).natDegree
  have hnz : ((P.coeff e).map (evalSeedAt z)).coeff d0 ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr he
  rw [Polynomial.coeff_map] at hnz
  have hne : (P.coeff e).coeff d0 ≠ 0 := fun h => hnz (by rw [h, map_zero])
  have hmem_s : ((P.coeff e).coeff d0).support.Nonempty := MvPolynomial.support_nonempty.mpr hne
  obtain ⟨s, hs⟩ := hmem_s
  have hel : triWeightedEligible D w t u A₀ A₁ k W e d0 s := by
    by_contra hnot; exact MvPolynomial.mem_support_iff.mp hs (hP e d0 s hnot)

  have hb := hel.2.2
  have hs := spread k hk e
  omega
lemma loss_degree (hP : P ∈ TriWeightedAmbient D w t u A₀ A₁ k W) (hk : 2 ≤ k)
    (hW : 0 < W) (z : K) {T U : Polynomial L} (hT : T.natDegree ≤ k)
    (hU : U.natDegree ≤ k + τ) (j : ℕ) :
    ((line (specialize P z) T U).coeff j).natDegree < W + τ*j := by
  have hq := line_degree hk _ T U (W-1) (degree_row hP hk z) hT hU j
  omega
lemma mixed_amb (hP : P ∈ TriWeightedAmbient D w t u A₀ A₁ k W) (a b : ℕ) :
    mixed a b P ∈ TriWeightedAmbient D w t u A₀ A₁ k W := by
  have each (i : Fin 2) (m : ℕ) (Q : Source2)
      (hq : Q ∈ TriWeightedAmbient D w t u A₀ A₁ k W) :
      (src i)^[m] Q ∈ TriWeightedAmbient D w t u A₀ A₁ k W := by
    induction m with
    | zero => exact hq
    | succ m ih =>
      rw [Function.iterate_succ_apply', ← hasse_seed]
      exact sourceHasse2_mem_triWeightedAmbient _ _ ih
  exact each 1 b _ (each 0 a _ hP)
lemma mixed_phys {word : I → L} (hP : P ∈ physical2 word m) (a b : ℕ) :
    mixed a b P ∈ physical2 word m := by
  have each (i : Fin 2) (r : ℕ) (Q : Source2) (hq : Q ∈ physical2 word m) :
      (src i)^[r] Q ∈ physical2 word m := by
    induction r with
    | zero => exact hq
    | succ m ih =>
      rw [Function.iterate_succ_apply', ← hasse_seed]
      exact mem_physical2_sourceHasse2 _ _ _ _ ih
  exact each 1 b _ (each 0 a _ hP)
end
end Koala7054.Contact
end

section
set_option autoImplicit false
set_option maxHeartbeats 650000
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
open K1_13 (Geom Row jet OrderAt atJet)
open P0_9_4 (line eval_line coeff_contact order_of_locator_lines)
variable {D w t u A₀ A₁ k W m τ : ℕ} {P : Source2}
open FrobeniusLocator (locator locator_natDegree locator_monic locator_eval_zero)
variable {word : I → L} {S T : ℕ} {z : K} {f : Polynomial K}
theorem along (hP : P ∈ TriWeightedAmbient D w t u A₀ A₁ k W) (hk : 2 ≤ k)
    (hW : 0 < W) (hp : P ∈ physical2 word S) (hdeg : (liftPoly f).natDegree ≤ k)
    (hits : Finset I) (hcard : T ≤ hits.card)
    (hhits : ∀ j ∈ hits, (liftPoly f).eval (nodeL j) = word j)
    {H B : Polynomial L} (hH : H ≠ 0) (hB : B ≠ 0) (hnode : ∀ j, B.eval (nodeL j) ≠ 0)
    (hPole : ∀ F, H ∣ F - liftPoly f → B ∣ atL P z F)
    (hsize : T + H.natDegree + 2 ≤ k + τ)
    (hcost : W + τ*m ≤ S*T + B.natDegree) :
    OrderAt (specialize P z) (liftPoly f) (m+1) := by
  obtain ⟨A,hsub,hcardA⟩ := Finset.exists_subset_card_eq hcard
  let R := locator nodeL A
  have hR : R ≠ 0 := (locator_monic nodeL A).ne_zero
  apply order_of_locator_lines _ _ (R*H) (mul_ne_zero hR hH)
  intro V hV j hj
  let U := R * H * V
  let F := line (specialize P z) (liftPoly f) U
  have hU : U.natDegree ≤ k+τ := by
    have hlen : R.natDegree = T := (locator_natDegree _ _).trans hcardA
    exact Polynomial.natDegree_mul_le.trans (by
      rw [Polynomial.natDegree_mul hR hH,hlen]
      omega)
  have hA (i : I) (hi : i ∈ A) :
      (Polynomial.X - Polynomial.C (nodeL i)) ^ S ∣ F.coeff j := by
    apply coeff_contact F _ _
    intro c
    rw [show F = _ from rfl,eval_line,atJet_eq]
    apply contact_lift hp
    have hzero : R.eval (nodeL i) = 0 := locator_eval_zero nodeL A i hi
    simp only [Polynomial.eval_add,Polynomial.eval_smul,U,Polynomial.eval_mul,hzero,zero_mul,
      smul_zero,add_zero]
    exact hhits i (hsub hi)
  have hpole : B ∣ F.coeff j := by
    apply coeff_dvd F hB
    intro c
    rw [show F = _ from rfl,eval_line,atJet_eq]
    apply hPole
    rw [add_sub_cancel_left,Algebra.smul_def]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  change F.coeff j = 0
  by_contra hne
  have hjm : j ≤ m := Nat.le_of_lt_succ hj
  have hlt : (F.coeff j).natDegree < S*T + B.natDegree :=
    (loss_degree hP hk hW z hdeg hU j).trans_le
      ((Nat.add_le_add_left (Nat.mul_le_mul_left τ hjm) W).trans hcost)
  obtain ⟨q,hq⟩ := hpole
  have hnq : q ≠ 0 := fun e => hne (by rw [hq,e,mul_zero])
  rw [hq,Polynomial.natDegree_mul hB hnq] at hlt
  have hinj : Function.Injective nodeL := (algebraMap K L).injective.comp node.injective
  apply hnq
  apply K1_11.eq_zero_of_many_contacts A nodeL hinj S
  · intro i hi
    have cop : IsCoprime (Polynomial.X - Polynomial.C (nodeL i)) B :=
      (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr (by
        rw [Polynomial.dvd_iff_isRoot];exact hnode i)
    exact cop.pow_left.dvd_of_dvd_mul_left (hq ▸ hA i hi)
  · rw [hcardA];omega
end
end Koala7054.Contact
end
end UnitLegacyPart176

section UnitLegacyPart177
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 1950000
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
theorem shifted_pole {h Lpole : ℕ} {D : PoleData h} (Crt : CRTLift D)
    (i : Fin 2) {P0 : Source2} (hP : validAt (D.block i) (singleLift i Crt) Lpole P0)
    {z : K} {S : Polynomial K} (hres : MarkResidues D z S) (F : Polynomial L)
    (hF : D.block i ∣ F - liftPoly S) :
    (D.block i) ^ Lpole ∣ atL P0 z F := by
  have hP0 : (MvPolynomial.C (((D.block i).map (algebraMap L SeedField)) ^ Lpole) : RawSource2) ∣
      forward2Gen (D.block i) (singleLift i Crt) P0 := by rw [map_pow]; exact hP
  have hdvd : (Crt.denominator i).eval (seedPair z i) ≠ 0 :=
    Crt.regular i (seedPair z i) (hres i).1
  let evSingle : Polynomial L :=
    ((Crt.denominator i).eval (seedPair z i))⁻¹ •
      (Crt.numerator i).map (Polynomial.evalRingHom (seedPair z i))
  have hcong : D.block i ∣ liftPoly S - evSingle := by
    have hi := (hres i).2
    have hcop := (hres i).1
    have hcr : D.block i ∣ residueAt D i (seedPair z i) *
        (Crt.numerator i).map (Polynomial.evalRingHom (seedPair z i)) +
        Polynomial.C ((Crt.denominator i).eval (seedPair z i) * seedPair z i) * D.offset i := by
      obtain ⟨q, hq⟩ := Crt.congruence i
      refine ⟨q.map (Polynomial.evalRingHom (seedPair z i)), ?_⟩
      have h1 := congrArg (Polynomial.map (Polynomial.evalRingHom (seedPair z i))) hq
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_map, Polynomial.map_C] at h1
      have hfix : (Polynomial.evalRingHom (seedPair z i)).comp Polynomial.C = RingHom.id L := by
        ext a; simp
      simpa [residueAt, hfix] using h1
    have hscaled : D.block i ∣ residueAt D i (seedPair z i) *
        (Polynomial.C ((Crt.denominator i).eval (seedPair z i)) * liftPoly S -
          (Crt.numerator i).map (Polynomial.evalRingHom (seedPair z i))) := by
      have hmul := dvd_mul_of_dvd_right hi (Polynomial.C ((Crt.denominator i).eval (seedPair z i)))
      have hsub := dvd_sub hmul hcr
      have hring : residueAt D i (seedPair z i) *
          (Polynomial.C ((Crt.denominator i).eval (seedPair z i)) * liftPoly S -
            (Crt.numerator i).map (Polynomial.evalRingHom (seedPair z i))) =
          Polynomial.C ((Crt.denominator i).eval (seedPair z i)) *
            (residueAt D i (seedPair z i) * liftPoly S + Polynomial.C (seedPair z i) * D.offset i) -
          (residueAt D i (seedPair z i) * (Crt.numerator i).map (Polynomial.evalRingHom (seedPair z i)) +
            Polynomial.C ((Crt.denominator i).eval (seedPair z i) * seedPair z i) * D.offset i) := by
        rw [map_mul]; ring
      rw [hring]; exact hsub
    have hmuli := hcop.symm.dvd_of_dvd_mul_left hscaled
    have hinv := dvd_mul_of_dvd_right hmuli (Polynomial.C ((Crt.denominator i).eval (seedPair z i))⁻¹)
    have heq : liftPoly S - evSingle =
        Polynomial.C ((Crt.denominator i).eval (seedPair z i))⁻¹ *
          (Polynomial.C ((Crt.denominator i).eval (seedPair z i)) * liftPoly S -
            (Crt.numerator i).map (Polynomial.evalRingHom (seedPair z i))) := by
      dsimp only [evSingle]
      rw [Polynomial.smul_eq_C_mul, mul_sub, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hdvd,
        map_one, one_mul]
    rw [heq]; exact hinv

  have hcong' : D.block i ∣ F - evSingle := by
    simpa only [sub_add_sub_cancel] using dvd_add hF hcong
  obtain ⟨Q, hQ⟩ := hcong'
  have hsL : F = D.block i * Q + evSingle := by rw [← hQ, sub_add_cancel]

  let Rz : Subring SeedField :=
    { carrier := {x | ∃ a b : SeedPoly, evalSeedAt z b ≠ 0 ∧
        x = algebraMap SeedPoly SeedField a / algebraMap SeedPoly SeedField b}
      mul_mem' := by
        rintro _ _ ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
        exact ⟨a₁ * a₂, b₁ * b₂, by rw [map_mul]; exact mul_ne_zero hb₁ hb₂,
          by rw [map_mul, map_mul]; ring⟩
      one_mem' := ⟨1, 1, by simp, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
        have hb₁' : algebraMap SeedPoly SeedField b₁ ≠ 0 := fun h =>
          hb₁ (by have := IsFractionRing.injective SeedPoly SeedField (h.trans (map_zero _).symm); simp [this])
        have hb₂' : algebraMap SeedPoly SeedField b₂ ≠ 0 := fun h =>
          hb₂ (by have := IsFractionRing.injective SeedPoly SeedField (h.trans (map_zero _).symm); simp [this])
        refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, by rw [map_mul]; exact mul_ne_zero hb₁ hb₂, ?_⟩
        rw [map_add, map_mul, map_mul, map_mul]; field_simp [hb₁', hb₂']
      zero_mem' := ⟨0, 1, by simp, by simp⟩
      neg_mem' := by
        rintro _ ⟨a, b, hb, rfl⟩
        exact ⟨-a, b, hb, by rw [map_neg, neg_div]⟩ }
  have hspec_wd (a₁ b₁ a₂ b₂ : SeedPoly) (hb₁ : evalSeedAt z b₁ ≠ 0) (hb₂ : evalSeedAt z b₂ ≠ 0)
      (heq : algebraMap SeedPoly SeedField a₁ / algebraMap SeedPoly SeedField b₁ =
        algebraMap SeedPoly SeedField a₂ / algebraMap SeedPoly SeedField b₂) :
      evalSeedAt z a₁ / evalSeedAt z b₁ = evalSeedAt z a₂ / evalSeedAt z b₂ := by
    have hb₁' : algebraMap SeedPoly SeedField b₁ ≠ 0 := fun h =>
      hb₁ (by have := IsFractionRing.injective SeedPoly SeedField (h.trans (map_zero _).symm); simp [this])
    have hb₂' : algebraMap SeedPoly SeedField b₂ ≠ 0 := fun h =>
      hb₂ (by have := IsFractionRing.injective SeedPoly SeedField (h.trans (map_zero _).symm); simp [this])
    have hmul : algebraMap SeedPoly SeedField (a₁ * b₂) = algebraMap SeedPoly SeedField (a₂ * b₁) := by
      rw [map_mul, map_mul]; exact (div_eq_div_iff hb₁' hb₂').mp heq
    have hpoly : a₁ * b₂ = a₂ * b₁ := IsFractionRing.injective SeedPoly SeedField hmul
    have hev : evalSeedAt z a₁ * evalSeedAt z b₂ = evalSeedAt z a₂ * evalSeedAt z b₁ := by
      simpa [map_mul] using congrArg (evalSeedAt z) hpoly
    exact (div_eq_div_iff hb₁ hb₂).mpr hev
  let specZ : Rz →+* L :=
    { toFun := fun x => evalSeedAt z x.2.choose / evalSeedAt z x.2.choose_spec.choose
      map_one' := by
        have h := hspec_wd _ _ 1 1 (one_mem Rz).choose_spec.choose_spec.1 (by simp)
          ((one_mem Rz).choose_spec.choose_spec.2.symm.trans (by simp))
        simpa using h
      map_mul' := fun x y => by
        have h := hspec_wd _ _ (x.2.choose * y.2.choose)
          (x.2.choose_spec.choose * y.2.choose_spec.choose)
          (mul_mem x.2 y.2).choose_spec.choose_spec.1
          (by rw [map_mul]; exact mul_ne_zero x.2.choose_spec.choose_spec.1 y.2.choose_spec.choose_spec.1)
          ((mul_mem x.2 y.2).choose_spec.choose_spec.2.symm.trans (by
            have hx := x.2.choose_spec.choose_spec.2
            have hy := y.2.choose_spec.choose_spec.2
            calc (x : SeedField) * (y : SeedField)
                = (algebraMap SeedPoly SeedField x.2.choose / algebraMap SeedPoly SeedField x.2.choose_spec.choose) *
                  (algebraMap SeedPoly SeedField y.2.choose / algebraMap SeedPoly SeedField y.2.choose_spec.choose) :=
                    congrArg₂ (· * ·) hx hy
              _ = _ := by rw [map_mul, map_mul]; ring))
        simpa [map_mul, div_mul_div_comm] using h
      map_zero' := by
        have h := hspec_wd _ _ 0 1 (zero_mem Rz).choose_spec.choose_spec.1 (by simp)
          ((zero_mem Rz).choose_spec.choose_spec.2.symm.trans (by simp))
        simpa using h
      map_add' := fun x y => by
        have hb₁ := x.2.choose_spec.choose_spec.1
        have hb₂ := y.2.choose_spec.choose_spec.1
        have hb₁' : algebraMap SeedPoly SeedField x.2.choose_spec.choose ≠ 0 := fun h =>
          hb₁ (by have := IsFractionRing.injective SeedPoly SeedField (h.trans (map_zero _).symm); simp [this])
        have hb₂' : algebraMap SeedPoly SeedField y.2.choose_spec.choose ≠ 0 := fun h =>
          hb₂ (by have := IsFractionRing.injective SeedPoly SeedField (h.trans (map_zero _).symm); simp [this])
        have h := hspec_wd _ _
          (x.2.choose * y.2.choose_spec.choose + y.2.choose * x.2.choose_spec.choose)
          (x.2.choose_spec.choose * y.2.choose_spec.choose)
          (add_mem x.2 y.2).choose_spec.choose_spec.1
          (by rw [map_mul]; exact mul_ne_zero hb₁ hb₂)
          ((add_mem x.2 y.2).choose_spec.choose_spec.2.symm.trans (by
            have hx := x.2.choose_spec.choose_spec.2
            have hy := y.2.choose_spec.choose_spec.2
            calc (x : SeedField) + (y : SeedField)
                = (algebraMap SeedPoly SeedField x.2.choose / algebraMap SeedPoly SeedField x.2.choose_spec.choose) +
                  (algebraMap SeedPoly SeedField y.2.choose / algebraMap SeedPoly SeedField y.2.choose_spec.choose) :=
                    congrArg₂ (· + ·) hx hy
              _ = _ := by rw [map_add, map_mul, map_mul, map_mul]; field_simp [hb₁', hb₂']))
        rw [h, map_add, map_mul, map_mul, map_mul]; field_simp [hb₁, hb₂] }
  let toRzSeed : SeedPoly →+* Rz :=
    { toFun := fun a => ⟨algebraMap SeedPoly SeedField a, ⟨a, 1, by simp, by simp⟩⟩
      map_one' := by apply Subtype.ext; simp
      map_mul' := fun _ _ => by apply Subtype.ext; simp
      map_zero' := by apply Subtype.ext; simp
      map_add' := fun _ _ => by apply Subtype.ext; simp }
  let toRzL : L →+* Rz := toRzSeed.comp MvPolynomial.C
  have hspec_alg (a : SeedPoly) : specZ (toRzSeed a) = evalSeedAt z a := by
    have h := hspec_wd _ _ a 1 (toRzSeed a).2.choose_spec.choose_spec.1 (by simp)
      ((toRzSeed a).2.choose_spec.choose_spec.2.symm.trans (by simp [toRzSeed]))
    change evalSeedAt z _ / evalSeedAt z _ = evalSeedAt z a
    simpa using h
  have hspec_L (c : L) : specZ (toRzL c) = c := by
    simpa [toRzL, evalSeedAt] using hspec_alg (MvPolynomial.C c)
  have hden_mem : (seedInField i (Crt.denominator i))⁻¹ ∈ Rz := by
    refine ⟨1, (Crt.denominator i).eval₂ MvPolynomial.C (MvPolynomial.X i), ?_, ?_⟩
    · rw [evalSeedAt, Polynomial.hom_eval₂]
      have h1 : (MvPolynomial.aeval (seedPair z)).toRingHom.comp MvPolynomial.C = RingHom.id L := by
        ext c; simp
      have h2 : (MvPolynomial.aeval (seedPair z)).toRingHom (MvPolynomial.X i : SeedPoly) = seedPair z i := by
        simp
      rw [h1, h2]; exact hdvd
    · rw [map_one, one_div]; congr 1
      rw [seedInField, Polynomial.aeval_def, Polynomial.hom_eval₂]
      have hcomp : (algebraMap SeedPoly SeedField).comp MvPolynomial.C = algebraMap L SeedField := by
        ext c; exact (IsScalarTower.algebraMap_apply L SeedPoly SeedField c).symm
      rw [hcomp]
  let HRz : Polynomial Rz := (D.block i).map toRzL
  let liftRz : Polynomial Rz :=
    (⟨(seedInField i (Crt.denominator i))⁻¹, hden_mem⟩ : Rz) •
      (Crt.numerator i).map (Polynomial.eval₂RingHom toRzL (toRzSeed (MvPolynomial.X i)))
  have hHRz_map : HRz.map Rz.subtype = (D.block i).map (algebraMap L SeedField) := by
    rw [Polynomial.map_map]
    apply congrArg (fun φ : L →+* SeedField => (D.block i).map φ)
    ext c; exact (IsScalarTower.algebraMap_apply L SeedPoly SeedField c).symm
  have hHRz_spec : HRz.map specZ = D.block i := by
    rw [Polynomial.map_map, show specZ.comp toRzL = RingHom.id L from RingHom.ext hspec_L, Polynomial.map_id]
  have hliftRz_map : liftRz.map Rz.subtype = singleLift i Crt := by
    simp only [liftRz, singleLift, Polynomial.map_smul, Polynomial.map_map]
    congr 1
    exact congrArg (fun φ : Polynomial L →+* SeedField => (Crt.numerator i).map φ) (RingHom.ext fun f => by
      change Rz.subtype (f.eval₂ toRzL (toRzSeed (MvPolynomial.X i))) = seedInField i f
      rw [Polynomial.hom_eval₂, seedInField, Polynomial.aeval_def]; rfl)
  have hliftRz_spec : liftRz.map specZ = evSingle := by
    simp only [liftRz, evSingle, Polynomial.map_smul, Polynomial.map_map]
    congr 1
    · have hsf : seedInField i (Crt.denominator i) =
          algebraMap SeedPoly SeedField ((Crt.denominator i).eval₂ MvPolynomial.C (MvPolynomial.X i)) := by
        rw [seedInField, Polynomial.aeval_def, Polynomial.hom_eval₂]
        have hcomp : (algebraMap SeedPoly SeedField).comp MvPolynomial.C = algebraMap L SeedField := by
          ext c; exact (IsScalarTower.algebraMap_apply L SeedPoly SeedField c).symm
        rw [hcomp]
      have hev : evalSeedAt z ((Crt.denominator i).eval₂ MvPolynomial.C (MvPolynomial.X i)) =
          (Crt.denominator i).eval (seedPair z i) := by
        rw [evalSeedAt, Polynomial.hom_eval₂]
        have h1 : (MvPolynomial.aeval (seedPair z)).toRingHom.comp MvPolynomial.C = RingHom.id L := by
          ext c; simp
        have h2 : (MvPolynomial.aeval (seedPair z)).toRingHom (MvPolynomial.X i : SeedPoly) = seedPair z i := by
          simp
        rw [h1, h2]; rfl
      have h1 := hspec_wd _ _ 1 ((Crt.denominator i).eval₂ MvPolynomial.C (MvPolynomial.X i))
        hden_mem.choose_spec.choose_spec.1 (by rw [hev]; exact hdvd)
        (hden_mem.choose_spec.choose_spec.2.symm.trans (by rw [hsf, map_one, one_div]))
      change evalSeedAt z _ / evalSeedAt z _ = _
      simpa [hev] using h1
    · exact congrArg (fun φ : Polynomial L →+* L => (Crt.numerator i).map φ) (RingHom.ext fun f => by
        change specZ (f.eval₂ toRzL (toRzSeed (MvPolynomial.X i))) = f.eval (seedPair z i)
        rw [Polynomial.hom_eval₂]
        have h1 : specZ.comp toRzL = RingHom.id L := RingHom.ext hspec_L
        have h2 : specZ (toRzSeed (MvPolynomial.X i)) = seedPair z i := by
          simpa [toRzSeed, evalSeedAt] using hspec_alg (MvPolynomial.X i)
        rw [h1, h2]; rfl)
  let PRz : MvPolynomial (Fin 3) (Polynomial Rz) :=
    forward2Raw HRz liftRz (MvPolynomial.map (Polynomial.mapRingHom toRzSeed) P0)
  have hPRz_map : MvPolynomial.map (Polynomial.mapRingHom Rz.subtype) PRz =
      forward2Gen (D.block i) (singleLift i Crt) P0 := by
    have hhom : ((MvPolynomial.map (Polynomial.mapRingHom Rz.subtype)).comp
          ((forward2Raw HRz liftRz).toRingHom.comp (MvPolynomial.map (Polynomial.mapRingHom toRzSeed)))) =
        (forward2Gen (D.block i) (singleLift i Crt)).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro p
        rw [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.map_C]
        change MvPolynomial.map (Polynomial.mapRingHom Rz.subtype)
            (forward2Raw HRz liftRz (MvPolynomial.C ((Polynomial.mapRingHom toRzSeed) p))) =
          forward2Gen (D.block i) (singleLift i Crt) (MvPolynomial.C p)
        have h1 : forward2Raw HRz liftRz (MvPolynomial.C ((Polynomial.mapRingHom toRzSeed) p)) =
            MvPolynomial.C ((Polynomial.mapRingHom toRzSeed) p) := by
          unfold forward2Raw; rw [MvPolynomial.aeval_C]; rfl
        have h2 : forward2Gen (D.block i) (singleLift i Crt) (MvPolynomial.C p) =
            MvPolynomial.C (p.map (algebraMap SeedPoly SeedField)) := by
          change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C p) = _; rw [MvPolynomial.eval₂Hom_C]; rfl
        rw [h1, h2, MvPolynomial.map_C]
        -- Compare just the coefficient maps before applying the constant embedding.
        refine congrArg (MvPolynomial.C (σ := Fin 3) (R := Polynomial SeedField)) ?_
        rw [Polynomial.coe_mapRingHom, Polynomial.coe_mapRingHom, Polynomial.map_map]
        rfl
      · intro j
        rw [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.map_X]
        change MvPolynomial.map (Polynomial.mapRingHom Rz.subtype)
            (forward2Raw HRz liftRz (MvPolynomial.X j)) =
          forward2Gen (D.block i) (singleLift i Crt) (MvPolynomial.X j)
        fin_cases j
        · change MvPolynomial.map (Polynomial.mapRingHom Rz.subtype) (forward2Raw HRz liftRz (MvPolynomial.X 0)) =
            forward2Gen (D.block i) (singleLift i Crt) (MvPolynomial.X 0)
          have h1 : forward2Raw HRz liftRz (MvPolynomial.X 0) =
              MvPolynomial.C HRz * MvPolynomial.X 0 + MvPolynomial.C liftRz := by
            unfold forward2Raw; rw [MvPolynomial.aeval_X]; rfl
          have h2 : forward2Gen (D.block i) (singleLift i Crt) (MvPolynomial.X 0) =
              MvPolynomial.C ((D.block i).map (algebraMap L SeedField)) * MvPolynomial.X 0 +
                MvPolynomial.C (singleLift i Crt) := by
            change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 0) = _; rw [MvPolynomial.eval₂Hom_X']; rfl
          rw [h1, h2, map_add, map_mul, MvPolynomial.map_C, MvPolynomial.map_C, MvPolynomial.map_X,
            Polynomial.coe_mapRingHom, hHRz_map, hliftRz_map]
        · change MvPolynomial.map (Polynomial.mapRingHom Rz.subtype) (forward2Raw HRz liftRz (MvPolynomial.X 1)) =
            forward2Gen (D.block i) (singleLift i Crt) (MvPolynomial.X 1)
          have h1 : forward2Raw HRz liftRz (MvPolynomial.X 1) =
              MvPolynomial.C HRz * MvPolynomial.X 1 + MvPolynomial.C HRz.derivative * MvPolynomial.X 0 +
                MvPolynomial.C liftRz.derivative := by
            unfold forward2Raw; rw [MvPolynomial.aeval_X]; rfl
          have h2 : forward2Gen (D.block i) (singleLift i Crt) (MvPolynomial.X 1) =
              MvPolynomial.C ((D.block i).map (algebraMap L SeedField)) * MvPolynomial.X 1 +
                MvPolynomial.C ((D.block i).map (algebraMap L SeedField)).derivative * MvPolynomial.X 0 +
                MvPolynomial.C (singleLift i Crt).derivative := by
            change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 1) = _; rw [MvPolynomial.eval₂Hom_X']; rfl
          rw [h1, h2, map_add, map_add, map_mul, map_mul, MvPolynomial.map_C, MvPolynomial.map_C,
            MvPolynomial.map_C, MvPolynomial.map_X, MvPolynomial.map_X, Polynomial.coe_mapRingHom,
            ← Polynomial.derivative_map, ← Polynomial.derivative_map, hHRz_map, hliftRz_map]
        · change MvPolynomial.map (Polynomial.mapRingHom Rz.subtype) (forward2Raw HRz liftRz (MvPolynomial.X 2)) =
            forward2Gen (D.block i) (singleLift i Crt) (MvPolynomial.X 2)
          have h1 : forward2Raw HRz liftRz (MvPolynomial.X 2) =
              MvPolynomial.C HRz * MvPolynomial.X 2 + MvPolynomial.C HRz.derivative * MvPolynomial.X 1 +
                MvPolynomial.C (hasse2 HRz) * MvPolynomial.X 0 + MvPolynomial.C (hasse2 liftRz) := by
            unfold forward2Raw; rw [MvPolynomial.aeval_X]; rfl
          have h2 : forward2Gen (D.block i) (singleLift i Crt) (MvPolynomial.X 2) =
              MvPolynomial.C ((D.block i).map (algebraMap L SeedField)) * MvPolynomial.X 2 +
                MvPolynomial.C ((D.block i).map (algebraMap L SeedField)).derivative * MvPolynomial.X 1 +
                MvPolynomial.C (hasse2 ((D.block i).map (algebraMap L SeedField))) * MvPolynomial.X 0 +
                MvPolynomial.C (hasse2 (singleLift i Crt)) := by
            change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 2) = _; rw [MvPolynomial.eval₂Hom_X']; rfl
          rw [h1, h2, map_add, map_add, map_add, map_mul, map_mul, map_mul, MvPolynomial.map_C,
            MvPolynomial.map_C, MvPolynomial.map_C, MvPolynomial.map_C, MvPolynomial.map_X,
            MvPolynomial.map_X, MvPolynomial.map_X, Polynomial.coe_mapRingHom,
            ← Polynomial.derivative_map, ← hasse2_map, ← hasse2_map, hHRz_map, hliftRz_map]
    exact RingHom.congr_fun hhom P0
  have hHRz_monic : (HRz ^ Lpole).Monic := ((D.monic i).map toRzL).pow Lpole
  have hdvd_Rz : MvPolynomial.C (HRz ^ Lpole) ∣ PRz := by
    have hcoeff : ∀ e, HRz ^ Lpole ∣ PRz.coeff e := by
      intro e
      obtain ⟨W0, hW0⟩ := hP0
      have hsf : ((D.block i).map (algebraMap L SeedField)) ^ Lpole ∣ (forward2Gen (D.block i) (singleLift i Crt) P0).coeff e := by
        rw [hW0, MvPolynomial.coeff_C_mul]; exact dvd_mul_right _ _
      rw [← hPRz_map, MvPolynomial.coeff_map] at hsf
      have hrem : (PRz.coeff e) %ₘ (HRz ^ Lpole) = 0 := by
        apply Polynomial.map_injective Rz.subtype Subtype.val_injective
        rw [Polynomial.map_zero, Polynomial.map_modByMonic _ hHRz_monic, Polynomial.map_pow, hHRz_map]
        exact (Polynomial.modByMonic_eq_zero_iff_dvd (((D.monic i).map (algebraMap L SeedField)).pow Lpole)).mpr hsf
      exact (Polynomial.modByMonic_eq_zero_iff_dvd hHRz_monic).mp hrem
    refine ⟨∑ e ∈ PRz.support, MvPolynomial.monomial e ((PRz.coeff e) /ₘ (HRz ^ Lpole)), ?_⟩
    apply MvPolynomial.ext; intro e
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
    split_ifs with he
    · have hd := (Polynomial.modByMonic_eq_zero_iff_dvd hHRz_monic).mpr (hcoeff e)
      have hdiv := Polynomial.modByMonic_add_div (PRz.coeff e) (HRz ^ Lpole)
      rw [hd, zero_add] at hdiv; exact hdiv.symm
    · simp [show PRz.coeff e = 0 by simpa using he]
  let evQ : MvPolynomial (Fin 3) (Polynomial Rz) →+* Polynomial L :=
    MvPolynomial.eval₂Hom (Polynomial.mapRingHom specZ) ![Q, Q.derivative, hasse2 Q]
  have hevQ_PRz : evQ PRz = atL P0 z F := by
    have hhom : evQ.comp ((forward2Raw HRz liftRz).toRingHom.comp
          (MvPolynomial.map (Polynomial.mapRingHom toRzSeed))) =
        MvPolynomial.eval₂Hom (Polynomial.mapRingHom (evalSeedAt z))
          ![F, (F).derivative, hasse2 (F)] := by
      apply MvPolynomial.ringHom_ext
      · intro f
        rw [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.map_C]
        have h1 : forward2Raw HRz liftRz (MvPolynomial.C ((Polynomial.mapRingHom toRzSeed) f)) =
            MvPolynomial.C ((Polynomial.mapRingHom toRzSeed) f) := by
          unfold forward2Raw; rw [MvPolynomial.aeval_C]; rfl
        change evQ (forward2Raw HRz liftRz (MvPolynomial.C ((Polynomial.mapRingHom toRzSeed) f))) =
          MvPolynomial.eval₂Hom (Polynomial.mapRingHom (evalSeedAt z))
            ![F, (F).derivative, hasse2 (F)] (MvPolynomial.C f)
        rw [h1, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C, Polynomial.coe_mapRingHom,
          Polynomial.coe_mapRingHom, Polynomial.coe_mapRingHom, Polynomial.map_map]
        exact congrArg (fun φ : SeedPoly →+* L => f.map φ) (RingHom.ext fun a => hspec_alg a)
      · intro j
        fin_cases j
        · simp [forward2Raw, evQ, hHRz_spec, hliftRz_spec, hsL]
        · simp [forward2Raw, evQ, ← Polynomial.derivative_map, hHRz_spec, hliftRz_spec, hsL,
            Polynomial.derivative_add, Polynomial.derivative_mul]; ring
        · simp [forward2Raw, evQ, ← Polynomial.derivative_map, ← hasse2_map, hHRz_spec,
            hliftRz_spec, hsL, hasse2_add, hasse2_mul]
    exact RingHom.congr_fun hhom P0
  rw [← hevQ_PRz]
  have hd := map_dvd evQ hdvd_Rz
  simpa [evQ, Polynomial.map_pow, hHRz_spec] using hd
end
end Koala7054.Contact
end

section
set_option autoImplicit false
set_option maxHeartbeats 700000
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
open K1_13 (Geom Row jet OrderAt atJet)
open P0_9_4 (line eval_line coeff_contact order_of_locator_lines)
variable {D w t u A₀ A₁ k W m τ : ℕ} {P : Source2}
open FrobeniusLocator (locator locator_natDegree locator_monic locator_eval_zero)
variable {word : I → L} {S T : ℕ} {z : K} {f : Polynomial K}
variable {h a b g n v : ℕ} {Dpole : PoleData h} {Crt : CRTLift Dpole}
theorem two_cost (n h a b : ℕ) :
    2*h*n ≤ (n-3*a)*h + (n-3*b)*h + 3*h*(a+b) := by
  have h₀ := Nat.mul_le_mul_right h (show n ≤ (n-3*a)+3*a by omega)
  have h₁ := Nat.mul_le_mul_right h (show n ≤ (n-3*b)+3*b by omega)
  nlinarith
theorem two_order {r l G : ℕ}
    (hP : P ∈ TriWeightedAmbient D w t u A₀ A₁ k W) (hk : 2 ≤ k)
    (hW : 0 < W) (hp : P ∈ physical2 word S) (hdeg : (liftPoly f).natDegree ≤ k)
    (hits : Finset I) (hcard : T ≤ hits.card)
    (hhits : ∀ j ∈ hits, (liftPoly f).eval (nodeL j) = word j)
    (hres : MarkResidues Dpole z f) (hnode : ∀ i j, (Dpole.block i).eval (nodeL j) ≠ 0)
    (h0 : P ∈ singleBlockPoleSliceSpace Crt 0 n g)
    (h1 : P ∈ singleBlockPoleSliceSpace Crt 1 n G)
    (hr : r ≤ g) (hl : l ≤ G)
    (hsize : T+2*h+2 ≤ k+τ)
    (hbase : W+v ≤ S*T + 2*h*n)
    (hcost : τ*m + 3*h*(a+b) ≤ v) :
    OrderAt (specialize (mixed a b (mixed r l P)) z) (liftPoly f) (m+1) := by
  let H := poleProduct Dpole
  let B := Dpole.block 0 ^ (n-3*a) * Dpole.block 1 ^ (n-3*b)
  have m0 := (Dpole.monic 0).ne_zero
  have m1 := (Dpole.monic 1).ne_zero
  have hH : H ≠ 0 := mul_ne_zero m0 m1
  have hB : B ≠ 0 := mul_ne_zero (pow_ne_zero _ m0) (pow_ne_zero _ m1)
  apply along (τ:=τ) (mixed_amb (mixed_amb hP r l) a b) hk hW (mixed_phys (mixed_phys hp r l) a b) hdeg hits hcard hhits hH hB
  · intro j
    rw [show B = _ from rfl,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_pow]
    exact mul_ne_zero (pow_ne_zero _ (hnode 0 j)) (pow_ne_zero _ (hnode 1 j))
  · intro F hF
    apply (Dpole.coprime.pow (m:=n-3*a) (n:=n-3*b)).mul_dvd
    · exact shifted_pole Crt 0 (first_high h0 hr l a b) hres F ((dvd_mul_right _ _).trans hF)
    · exact shifted_pole Crt 1 (second_high h1 hl r a b) hres F ((dvd_mul_left _ _).trans hF)
  · change T + (Dpole.block 0 * Dpole.block 1).natDegree + 2 ≤ k + τ
    rw [Polynomial.natDegree_mul m0 m1,
      Dpole.degree 0,Dpole.degree 1];omega
  · rw [show B = _ from rfl,Polynomial.natDegree_mul (pow_ne_zero _ m0) (pow_ne_zero _ m1),
      Polynomial.natDegree_pow,Polynomial.natDegree_pow,Dpole.degree 0,Dpole.degree 1]
    have := two_cost n h a b
    omega
end
end Koala7054.Contact
end
end UnitLegacyPart177

section UnitLiftJet
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false

namespace Atlas71.Lift
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv polyCoeffDeriv_coeff)
open K1 (I K p)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift nodeL seedPair MarkResidues residueAt)
open Koala6971.Order2 (Source2 RawSource2 hasse2 hasse2_add hasse2_mul hasse2_C hasse2_map evalSeedAt)
open Koala7000.Plucker Koala7054.Contact
open scoped Classical

variable {R : Type} [CommRing R]

def JetD (x y z : R) : RingDeriv (Triple R) :=
  plusD (linD (MvPolynomial.C x) (partialD 0))
    (plusD (linD (MvPolynomial.C y) (partialD 1)) (linD (MvPolynomial.C z) (partialD 2)))

lemma jetD_C (x y z c : R) : JetD x y z (MvPolynomial.C c) = 0 := by
  simp [JetD,plusD_eq,linD_eq,partialD_val]

lemma jetD_X (x y z : R) (i : Fin 3) :
    JetD x y z (MvPolynomial.X i) = MvPolynomial.C (![x,y,z] i) := by
  fin_cases i <;> simp [JetD,plusD_eq,linD_eq,partialD_val,MvPolynomial.pderiv_X,Pi.single_apply]

lemma jetD_tri (x y z a b c l m n : R) (i : Fin 3) :
    JetD x y z (triMap a b c l m n i) = MvPolynomial.C
      (![a*x,a*y+b*x,a*z+b*y+c*x] i) := by
  fin_cases i <;> simp [triMap,RingDeriv.leibniz,jetD_X,jetD_C]

lemma coeffDeriv_C (D : RingDeriv R) (a : R) :
    polyCoeffDeriv D (Polynomial.C a) = Polynomial.C (D a) := by
  ext i
  simp only [polyCoeffDeriv_coeff,Polynomial.coeff_C]
  split_ifs <;> simp

lemma coeffDeriv_hasse (D : RingDeriv R) (i : ℕ) (f : Polynomial R) :
    polyCoeffDeriv D (Polynomial.hasseDeriv i f) = Polynomial.hasseDeriv i (polyCoeffDeriv D f) := by
  have hnat (n : ℕ) : D (n : R) = 0 := by
    induction n with
    | zero => simp
    | succ n ih => simp [ih]
  ext j
  simp only [polyCoeffDeriv_coeff,Polynomial.hasseDeriv_coeff,D.leibniz,hnat,mul_zero,add_zero]

abbrev ambient (U : Polynomial L) := U.map (algebraMap L SeedPoly)
abbrev tangent (U : Polynomial L) : RingDeriv Source2 :=
  JetD (ambient U) (ambient U.derivative) (ambient (hasse2 U))

def seed (a : SeedPoly) : Source2 := MvPolynomial.C (Polynomial.C a)
def adjust (i : Fin 2) (a : SeedPoly) (U : Polynomial L) : RingDeriv Source2 :=
  plusD (tangent U) (linD (seed a) (src i))

abbrev dS (i : Fin 2) : RingDeriv (Polynomial SeedField) :=
  polyCoeffDeriv (liftDerivFrac (seedD i))

lemma dS_block (i : Fin 2) (H : Polynomial L) : dS i (block H) = 0 := by
  ext n
  rw [polyCoeffDeriv_coeff,block,Polynomial.coeff_map,Polynomial.coeff_zero,
    IsScalarTower.algebraMap_apply L SeedPoly SeedField,liftDerivFrac_alg,
    MvPolynomial.algebraMap_eq,seedD_const,map_zero]

lemma varyD_X {ι : Type} (D : RingDeriv R) (i : ι) :
    varyD D (MvPolynomial.X i) = 0 := by
  ext d
  rw [varyD_coeff,MvPolynomial.coeff_X,MvPolynomial.coeff_zero]
  split_ifs <;> simp

abbrev scalar (a : SeedPoly) : Polynomial SeedField := Polynomial.C (algebraMap SeedPoly SeedField a)

lemma shift_ambient (H : Polynomial L) (G : Polynomial SeedField) (U : Polynomial L) :
    shift H G (MvPolynomial.C (ambient U)) = MvPolynomial.C (block U) := by
  rw [shift_C,ambient,Polynomial.map_map]
  have he : (algebraMap SeedPoly SeedField).comp (algebraMap L SeedPoly) = algebraMap L SeedField :=
    RingHom.ext fun a => (IsScalarTower.algebraMap_apply L SeedPoly SeedField a).symm
  rw [he]

lemma shift_seed (H : Polynomial L) (G : Polynomial SeedField) (a : SeedPoly) :
    shift H G (seed a) = MvPolynomial.C (scalar a) := by
  rw [seed,shift_C,Polynomial.map_C]

lemma outD_tri (i : Fin 2) (H : Polynomial L) (G : Polynomial SeedField) (j : Fin 3) :
    outD i (shift H G (MvPolynomial.X j)) = MvPolynomial.C
      (![dS i G, (dS i G).derivative, hasse2 (dS i G)] j) := by
  have hd (P : Polynomial SeedField) : dS i P.derivative = (dS i P).derivative := by
    simpa only [Polynomial.hasseDeriv_one] using coeffDeriv_hasse (liftDerivFrac (seedD i)) 1 P
  have hh (P : Polynomial SeedField) : dS i (hasse2 P) = hasse2 (dS i P) :=
    coeffDeriv_hasse _ 2 P
  have hc (P : Polynomial SeedField) : outD i (MvPolynomial.C P) = MvPolynomial.C (dS i P) :=
    varyD_C _ _
  have hx (k : Fin 3) : outD i (MvPolynomial.X k) = 0 := varyD_X _ _
  have hz : hasse2 (0 : Polynomial SeedField) = 0 := map_zero (Polynomial.hasseDeriv 2)
  rw [shift_X]
  fin_cases j <;> simp [triMap,RingDeriv.leibniz,hc,hx,hd,hh,dS_block,hz]

lemma adjust_transfer (i : Fin 2) (a : SeedPoly) (H U T : Polynomial L) (G : Polynomial SeedField)
    (x y z : Polynomial SeedField)
    (he : block H*x = block T*(block U - scalar a*dS i G))
    (hf : block H*y+(block H).derivative*x =
      block T*(block U.derivative - scalar a*(dS i G).derivative))
    (hg : block H*z+(block H).derivative*y+hasse2 (block H)*x =
      block T*(block (hasse2 U) - scalar a*hasse2 (dS i G))) :
    ∃ E : RingDeriv RawSource2,
      (∀ K : Polynomial L, E (MvPolynomial.C (block K)) = 0) ∧
      ∀ P, MvPolynomial.C (block T) * shift H G (adjust i a U P) = E (shift H G P) := by
  let E := plusD (JetD x y z) (linD (MvPolynomial.C (block T)*MvPolynomial.C (scalar a)) (outD i))
  refine ⟨E,fun K => by simp [E,plusD_eq,linD_eq,jetD_C,outD_block],?_⟩
  refine transfer (shift H G) (adjust i a U) E (MvPolynomial.C (block T)) ?_ ?_
  · intro c
    have hs : shift H G (src i (MvPolynomial.C c)) = outD i (shift H G (MvPolynomial.C c)) := by
      rw [src,varyD_C,shift_C,shift_C,outD,varyD_C,
        varyD_map (seedD i) _ (liftDerivFrac_alg (seedD i))]
    rw [adjust,plusD_eq,linD_eq,tangent,jetD_C,zero_add,map_mul,hs,shift_seed,shift_C]
    simp [E,plusD_eq,linD_eq,jetD_C,mul_assoc]
  · intro j
    have hi : src i (MvPolynomial.X j) = 0 := varyD_X _ _
    unfold E
    rw [adjust,plusD_eq,linD_eq,hi,mul_zero,add_zero,tangent,jetD_X,
      plusD_eq,linD_eq,outD_tri,shift_X,jetD_tri]
    have hz {A : Type} (x y z : A) : ![x,y,z] ⟨0, by decide⟩ = x := rfl
    have ho {A : Type} (x y z : A) : ![x,y,z] ⟨1, by decide⟩ = y := rfl
    have ht {A : Type} (x y z : A) : ![x,y,z] ⟨2, by decide⟩ = z := rfl
    fin_cases j <;> simp only [hz,ho,ht] <;>
      rw [shift_ambient] <;> first | rw [he] | rw [hf] | rw [hg]
    all_goals simp only [map_mul,map_sub]; ring

def protectedAt (H : Polynomial L) (G : Polynomial SeedField) (n : ℕ)
    (T : Polynomial L) (P : Source2) :=
  MvPolynomial.C (block H) ^ n ∣ MvPolynomial.C (block T) * shift H G P

lemma protectedAt.start {H : Polynomial L} {G : Polynomial SeedField} {n : ℕ} {P : Source2}
    (h : validAt H G n P) : protectedAt H G n 1 P := by
  unfold protectedAt
  simpa [block,validAt] using h

lemma protectedAt.iter {H T K : Polynomial L} {G : Polynomial SeedField} {n : ℕ}
    {P : Source2} (h : protectedAt H G n K P)
    {D : RingDeriv Source2} {E : RingDeriv RawSource2}
    (hf : ∀ R : Polynomial L, E (MvPolynomial.C (block R)) = 0)
    (he : ∀ P, MvPolynomial.C (block T) * shift H G (D P) = E (shift H G P)) (m : ℕ) :
    protectedAt H G n (K*T^m) (D^[m] P) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    have hh := dvd_diff E (hf H) ih
    rw [E.leibniz,hf,← he,mul_zero,add_zero,← mul_assoc] at hh
    rw [Function.iterate_succ_apply',protectedAt]
    simpa only [pow_succ,← mul_assoc,block,Polynomial.map_mul,map_mul] using hh

end
end Atlas71.Lift
end UnitLiftJet

section UnitLiftStep
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false

namespace Atlas71.Lift
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv polyCoeffDeriv_coeff)
open K1 (I K p)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift nodeL seedPair MarkResidues residueAt)
open Koala6971.Order2 (Source2 RawSource2 hasse2 hasse2_add hasse2_mul hasse2_C hasse2_map evalSeedAt)
open Koala7000.Plucker Koala7054.Contact
open scoped Classical

variable {H K₀ M U T R D : Polynomial L} {G : Polynomial SeedField} {n : ℕ}
variable {P : Source2} {i : Fin 2} {a : SeedPoly}

/-- Preserve the factor M of H when the seed and the jet agree there. -/
lemma protectedAt.move (h : protectedAt H G n T P)
    (hH : H=M*K₀) (ha : block M ∣ block U - scalar a*dS i G) (j : ℕ) :
    protectedAt H G n (T*(K₀^3)^j) ((adjust i a U)^[j] P) := by
  obtain ⟨N,hN⟩ := ha
  have hN₁ : block U.derivative - scalar a*(dS i G).derivative =
      block M*N.derivative + (block M).derivative*N := by
    have he := congrArg Polynomial.derivative hN
    rw [map_sub,Polynomial.derivative_mul,scalar,Polynomial.derivative_C,
      zero_mul,zero_add,Polynomial.derivative_mul,block,Polynomial.derivative_map] at he
    exact he.trans (add_comm _ _)
  have hN₂ : block (hasse2 U) - scalar a*hasse2 (dS i G) =
      block M*hasse2 N+(block M).derivative*N.derivative + hasse2 (block M)*N := by
    have he := congrArg hasse2 hN
    rw [show ∀ x y : Polynomial SeedField, hasse2 (x-y) = hasse2 x - hasse2 y
      from fun x y => map_sub (Polynomial.hasseDeriv 2) x y,hasse2_mul,scalar,
      Polynomial.derivative_C,hasse2_C,zero_mul,add_zero,zero_mul,add_zero,hasse2_mul,
      block,hasse2_map] at he
    exact he
  let k := block K₀
  let x := k^2*N
  let y := k^2*N.derivative-k*k.derivative*N
  let z := k^2*hasse2 N-k*k.derivative*N.derivative+(k.derivative^2-k*hasse2 k)*N
  have hd : block H = block M*k := by rw [hH]; exact Polynomial.map_mul _
  have ht : block (K₀^3) = k^3 := Polynomial.map_pow _ _
  have hh : block H*x = block (K₀^3)*(block U - scalar a*dS i G) := by
    rw [hd,ht,hN]
    unfold x
    ring
  have hh₁ : block H*y+(block H).derivative*x =
      block (K₀^3)*(block U.derivative - scalar a*(dS i G).derivative) := by
    rw [hd,ht,hN₁,Polynomial.derivative_mul]
    unfold x y
    ring
  have hh₂ : block H*z+(block H).derivative*y+hasse2 (block H)*x =
      block (K₀^3)*(block (hasse2 U) - scalar a*hasse2 (dS i G)) := by
    rw [hd,ht,hN₂,Polynomial.derivative_mul,hasse2_mul]
    unfold x y z
    ring
  obtain ⟨_,he,hf⟩ := adjust_transfer i a H U (K₀^3) G x y z hh hh₁ hh₂
  exact h.iter he hf j

/-- R clears the logarithmic derivatives. Its degree controls the seed cost. -/
structure Clears (H R : Polynomial L) : Prop where
  regular : H ≠ 0
  first : H ∣ R*H.derivative
  second : H ∣ R^2*hasse2 H

lemma protectedAt.seed_step (h : protectedAt H G n T P)
    (hc : Clears H R) (i : Fin 2) (j : ℕ) :
    protectedAt H G n (T*(H*R^2)^j) ((src i)^[j] P) := by
  obtain ⟨B,hB⟩ := hc.first
  obtain ⟨C,hC⟩ := hc.second
  let r := block R
  let b := block B
  let c := block C
  have h₁ : r*(block H).derivative = block H*b := by
    rw [block,Polynomial.derivative_map]
    simpa only [r,b,block,Polynomial.map_mul] using congrArg block hB
  have h₂ : r^2*hasse2 (block H) = block H*c := by
    rw [block,hasse2_map]
    simpa only [r,c,block,Polynomial.map_mul,Polynomial.map_pow] using congrArg block hC
  have ht : block (H*R^2) = block H*r^2 := by simp [block,r,Polynomial.map_mul,Polynomial.map_pow]
  let F := dS i G
  let x := -(r^2*F)
  let y := -(r^2*F.derivative-r*b*F)
  let z := -(r^2*hasse2 F-r*b*F.derivative+(b^2-c)*F)
  have hs : scalar 1 = 1 := by simp [scalar]
  have hz : block 0 = 0 := by simp [block]
  have hz' : hasse2 (0 : Polynomial L) = 0 := map_zero (Polynomial.hasseDeriv 2)
  have ha : block H*x = block (H*R^2)*(block 0 - scalar 1*dS i G) := by
    rw [ht,hz,hs]
    unfold x F
    ring
  have hb : block H*y+(block H).derivative*x =
      block (H*R^2)*(block (0:Polynomial L).derivative - scalar 1*(dS i G).derivative) := by
    rw [ht,map_zero,hz,hs]
    unfold x y F
    linear_combination -(r * dS i G) * h₁
  have hd : block H*z+(block H).derivative*y+hasse2 (block H)*x =
      block (H*R^2)*(block (hasse2 0) - scalar 1*hasse2 (dS i G)) := by
    rw [ht,hz',hz,hs]
    unfold x y z F
    linear_combination (b*dS i G-r*(dS i G).derivative)*h₁ - dS i G*h₂
  obtain ⟨E,he,hf⟩ := adjust_transfer i 1 H 0 (H*R^2) G x y z ha hb hd
  have hsame (Q : Source2) : adjust i 1 0 Q = src i Q := by
    simp [adjust,seed,tangent,ambient,JetD,plusD_eq,linD_eq,hz']
  simp_rw [hsame] at hf
  exact h.iter he hf j

lemma atL.mul_ambient (P : Source2) (z : K) (S U : Polynomial L) :
    atL (MvPolynomial.C (ambient U)*P) z S = U*atL P z S := by
  rw [atL,map_mul,MvPolynomial.eval₂Hom_C,Polynomial.coe_mapRingHom,ambient,
    Polynomial.map_map]
  have he : (evalSeedAt z).comp (algebraMap L SeedPoly) = RingHom.id L := by
    ext x
    simp [evalSeedAt,MvPolynomial.algebraMap_eq]
  rw [he,Polynomial.map_id]

lemma protectedAt.atValue {h : ℕ} {D : PoleData h} {Crt : CRTLift D} {z : K}
    {f : Polynomial K} (hp : protectedAt (D.block i) (singleLift i Crt) n T P)
    (hr : MarkResidues D z f) :
    (D.block i)^n ∣ T*atL P z (liftPoly f) := by
  have hv : validAt (D.block i) (singleLift i Crt) n (MvPolynomial.C (ambient T)*P) := by
    rw [validAt,map_mul,shift_ambient]
    exact hp
  rw [← atL.mul_ambient]
  exact shifted_pole Crt i hv hr _ (by simp)

def SplitAt (H : Polynomial L) (C b : ℕ) : Prop :=
  ∃ R K : Polynomial L, ∃ S : Finset L, Clears H R ∧ R ≠ 0 ∧
    H.natDegree + 2*R.natDegree ≤ C ∧ K.natDegree ≤ b ∧
    H = K * ∏ x ∈ S, (Polynomial.X - Polynomial.C x) ∧ ∀ x ∈ S, K.eval x ≠ 0

end
end Atlas71.Lift
end UnitLiftStep

section UnitLiftPrereq
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Atlas71.Lift
open Polynomial Finset K1_14 K1_14_1
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Koala6971.Order2 (hasse2 hasse2_mul)
open scoped Classical

/-- A single copy of a factor clears the first two logarithmic derivatives
    of every positive power, with one copy per order. -/
private theorem clear_pow (P : Polynomial L) (hp : P ≠ 0) (n : ℕ) : Clears (P^n) P := by
  induction n with
  | zero => rw [pow_zero]; exact ⟨one_ne_zero,one_dvd _,one_dvd _⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih.first
    obtain ⟨b,hb⟩ := ih.second
    rw [pow_succ]
    refine ⟨mul_ne_zero ih.regular hp, ⟨a + P.derivative,?_⟩, ⟨b + a*P.derivative + P*hasse2 P,?_⟩⟩
    · rw [derivative_mul]
      linear_combination P*ha
    · rw [hasse2_mul]
      linear_combination P*hb + P*P.derivative*ha

private theorem clear_join {P Q R T : Polynomial L} (p : Clears P R) (q : Clears Q T) :
    Clears (P*Q) (R*T) := by
  obtain ⟨a,ha⟩ := p.first
  obtain ⟨b,hb⟩ := p.second
  obtain ⟨c,hc⟩ := q.first
  obtain ⟨d,hd⟩ := q.second
  refine ⟨mul_ne_zero p.regular q.regular, ⟨T*a+R*c,?_⟩, ⟨T^2*b+R*T*a*c+R^2*d,?_⟩⟩
  · rw [derivative_mul]
    linear_combination T*Q*ha+R*P*hc
  · rw [hasse2_mul]
    linear_combination T^2*Q*hb + R^2*P*hd + R*T^2*Q.derivative*ha + R*T*P*a*hc

private theorem clear_prod (S : Finset L) (f : L → L) (e : L → ℕ) :
    Clears (∏ x ∈ S, (Polynomial.X - Polynomial.C (f x))^e x) (∏ x ∈ S, (Polynomial.X - Polynomial.C (f x))) := by
  induction S using Finset.induction_on with
  | empty => simp only [prod_empty]; exact ⟨one_ne_zero,one_dvd _,one_dvd _⟩
  | @insert a s ha ih =>
    rw [prod_insert ha,prod_insert ha]
    exact clear_join (clear_pow _ (X_sub_C_ne_zero _) _) ih

private theorem split_from_roots (s : Finset L) (e : L → ℕ) (f : L → L)
    (hf : Function.Injective f) {b C₀ : ℕ} {H : Polynomial L}
    (hprod : H = ∏ x ∈ s, (Polynomial.X - Polynomial.C (f x))^e x)
    (hc : H.natDegree+2*s.card ≤ C₀)
    (hb : H.natDegree ≤ b + (s.filter fun x => e x = 1).card) : SplitAt H C₀ b := by
  let s₁ := s.filter fun x => e x = 1
  let s₂ := s.filter fun x => ¬e x = 1
  let K₀ := ∏ x ∈ s₂, (Polynomial.X - Polynomial.C (f x))^e x
  have hK : H = K₀ * ∏ y ∈ s₁.image f, (Polynomial.X - Polynomial.C y) := by
    rw [prod_image hf.injOn,mul_comm,hprod]
    symm
    refine Eq.trans ?_ (prod_filter_mul_prod_filter_not s (fun x => e x = 1)
      (fun x => (Polynomial.X - Polynomial.C (f x))^e x))
    apply congrArg (· * K₀)
    refine prod_congr rfl fun x hx => ?_
    rw [(mem_filter.mp hx).2,pow_one]
  have hclr : Clears H (∏ x ∈ s, (Polynomial.X - Polynomial.C (f x))) := hprod.symm ▸ clear_prod s f e
  refine ⟨_,K₀,s₁.image f,hclr,(monic_prod_X_sub_C f s).ne_zero,?_,?_,hK,?_⟩
  · rw [natDegree_prod_of_monic _ _ (fun x _ => monic_X_sub_C (f x))]
    simpa only [natDegree_X_sub_C,sum_const,smul_eq_mul,mul_one] using hc
  · have hne : K₀ ≠ 0 := by
      intro h
      exact hclr.regular (by rw [hK,h,zero_mul])
    have ht := congrArg natDegree hK
    rw [natDegree_mul hne (monic_prod_X_sub_C (fun y : L => y) (s₁.image f)).ne_zero,
        natDegree_prod_of_monic (s₁.image f) (fun y => Polynomial.X - Polynomial.C y) (fun y _ => monic_X_sub_C y)] at ht
    simp only [natDegree_X_sub_C,sum_const,smul_eq_mul,mul_one,card_image_of_injective _ hf] at ht
    change H.natDegree ≤ b + s₁.card at hb
    omega
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    unfold K₀
    rw [eval_prod]
    refine prod_ne_zero_iff.mpr fun z hz => ?_
    have hne : x ≠ z := fun he => (mem_filter.mp hz).2 (he ▸ (mem_filter.mp hx).2)
    rw [eval_pow,eval_sub,eval_X,eval_C]
    exact pow_ne_zero _ (sub_ne_zero.mpr (hf.ne hne))

private theorem both_splits (H : Polynomial L) (hm : H.Monic) (m : ℕ) :
    (∀ φ : L →+* L, SplitAt (H.map φ) (3*H.natDegree) (H.natDegree-m)) ∨
    (∀ φ : L →+* L, SplitAt (H.map φ) (2*H.natDegree+m) H.natDegree) := by
  let s := H.roots.toFinset
  let e := fun x => H.roots.count x
  let t := s.filter fun x => e x = 1
  have hd : ∑ x ∈ s, e x = H.natDegree :=
    (Multiset.toFinset_sum_count_eq H.roots).trans (IsAlgClosed.splits H).natDegree_eq_card_roots.symm
  have hP : ∀ (φ : L →+* L), H.map φ = ∏ x ∈ s, (Polynomial.X - Polynomial.C (φ x))^e x := by
    intro φ
    have h := (IsAlgClosed.splits H).eq_prod_roots
    rw [hm.leadingCoeff,map_one,one_mul,Finset.prod_multiset_map_count] at h
    conv_lhs => rw [h]
    rw [Polynomial.map_prod]
    simp only [Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
    rfl
  have he (x : L) (hx : x ∈ s) : 0 < e x := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hx)
  have hsmall : s.card ≤ H.natDegree := by
    rw [←hd]
    simpa only [sum_const,smul_eq_mul,mul_one] using (sum_le_sum (s:=s) (f:=fun _ => (1:ℕ)) he)
  by_cases ht : m ≤ t.card
  · left
    intro φ
    refine split_from_roots s e φ φ.injective (hP φ) ?_ ?_
    · rw [natDegree_map_eq_of_injective φ.injective]; omega
    · rw [natDegree_map_eq_of_injective φ.injective]
      change H.natDegree ≤ H.natDegree-m + t.card
      omega
  · have hlow : 2*s.card ≤ H.natDegree + t.card := by
      have he' : ∑ _x ∈ s, (2:ℕ) ≤ ∑ x ∈ s, (e x + if e x = 1 then 1 else 0) := by
        exact sum_le_sum fun x hx => by have := he x hx; split <;> omega
      rw [sum_add_distrib,←sum_filter,hd] at he'
      simpa [t,mul_comm] using he'
    right
    intro φ
    refine split_from_roots s e φ φ.injective (hP φ) ?_ ?_ <;>
      rw [natDegree_map_eq_of_injective φ.injective] <;> omega

open Paired7101
open Koala73.Slices.Soft.Twist (σ)

variable {r : I → K} {g F : Decoders} {t : Finset K} {B V : Polynomial K} {a h : ℕ} {w : K}

set_option maxHeartbeats 210000
def splitMap (i : Fin 2) : L →+* L := if i=0 then RingHom.id L else frobenius L K1.p
theorem twist_map_eq : (frobenius L K1.p).comp (algebraMap K L) =
    (algebraMap K L).comp σ := by
  apply RingHom.ext
  intro z
  change (algebraMap K L z)^K1.p = algebraMap K L (z^K1.p)
  exact (_root_.map_pow _ _ _).symm

theorem extAt_lift (i : Fin 2) : (extAt 0 B).map (splitMap i) = extAt i B := by
  fin_cases i
  · exact Polynomial.map_id
  · change (B.map (algebraMap K L)).map (frobenius L K1.p) =
      (B.map σ).map (algebraMap K L)
    rw [Polynomial.map_map,Polynomial.map_map,twist_map_eq]

/-- Both trims use the same roots transported by the action on coefficients. -/
theorem lift_charts (c : Chord r g t B V F a w) (hc : h ≤ B.natDegree) (m : ℕ) :
    ∃ D : PoleData h, Nonempty (CRTLift D) ∧ (∀ j i, (D.block j).eval (nodeL i) ≠ 0) ∧
      (∀ z ∈ t, MarkResidues D (z-w) (g z)) ∧
      ((∀ i, SplitAt (D.block i) (3*h) (h-m)) ∨ (∀ i, SplitAt (D.block i) (2*h+m) h)) := by
  let D := poles c
  obtain ⟨H,hm,hd,hv⟩ := K1_14.trim (extAt 0 B) h (hc.trans_eq (extdeg 0 B).symm)
  let φ := splitMap
  let T : Fin 2 → Polynomial L := fun i => H.map (φ i)
  have hv' (i) : T i ∣ D.block i := by
    change H.map (φ i) ∣ normalize (extAt i B)
    rw [dvd_normalize_iff,←extAt_lift i]
    exact Polynomial.map_dvd (φ i) hv
  let Q : PoleData h := {
    block := T, offset := D.offset, constant := D.constant, slope := D.slope
    monic := fun i => hm.map (φ i)
    degree := fun i => (natDegree_map_eq_of_injective (φ i).injective H).trans hd
    coprime := (D.coprime.of_isCoprime_of_dvd_left (hv' 0)).of_isCoprime_of_dvd_right (hv' 1)
    determinant := fun i => (D.determinant i).of_isCoprime_of_dvd_right (hv' i) }
  refine ⟨Q,P0_10_1.crt_lift Q,?_,?_,?_⟩
  · exact fun j i ht => nodes c j i (eval_eq_zero_of_dvd_of_eval_eq_zero (hv' j) ht)
  · intro z hz j
    obtain ⟨ha,hb⟩ := pair c hz j
    exact ⟨ha.of_isCoprime_of_dvd_right (hv' j),(hv' j).trans hb⟩
  · have hs := both_splits H hm m
    rw [hd] at hs
    exact hs.imp (fun l i => l (φ i)) (fun l i => l (φ i))

end Atlas71.Lift
end

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Atlas71.Lift
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14_1 (PoleData CRTLift nodeL MarkResidues)

def HasLift (g : Decoders) (w : K) (t : Finset K) (h τ C : ℕ) : Prop :=
  6 ≤ C ∧ C ≤ τ ∧
    ∃ D : PoleData h, Nonempty (CRTLift D) ∧ (∀ j i, (D.block j).eval (nodeL i) ≠ 0) ∧
      (∀ z ∈ t, MarkResidues D (z-w) (g z)) ∧
      ∃ b, 178363+2*b+2 ≤ 131071+h+τ ∧ ∀ i, SplitAt (D.block i) C b

end Atlas71.Lift
end
end UnitLiftPrereq

section UnitLiftGate
set_option autoImplicit false
namespace GoalPacket7101
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit

def ExcludeSea (budget lower upper : ℕ) : Prop :=
  ∀ {r : I → K} {g : Decoders} {t : Finset K} {B V : Polynomial K}
    {F : Decoders} {a : ℕ} {w : K},
    Chord r g t B V F a w →
    budget = t.card →
    (∀ z ∈ t, 178363 ≤ (marks r (g z)).card) →
    a + lower ≤ B.natDegree →
    B.natDegree ≤ a + upper →
    Atlas71.Lift.HasLift g w t (B.natDegree-a) (45478+(B.natDegree-a)) (3*(B.natDegree-a)) → False

def ExcludeHill (budget lower upper : ℕ) : Prop :=
  ∀ {r : I → K} {g : Decoders} {t : Finset K} {B V : Polynomial K}
    {F : Decoders} {a : ℕ} {w : K},
    Chord r g t B V F a w →
    budget = t.card →
    (∀ z ∈ t, 178363 ≤ (marks r (g z)).card) →
    a + lower ≤ B.natDegree →
    B.natDegree ≤ a + upper →
    Atlas71.Lift.HasLift g w t (B.natDegree-a) (47294+(B.natDegree-a)) (3*((B.natDegree-a)-19)) → False

end GoalPacket7101
end UnitLiftGate

section UnitSky006
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasDelta71 -/
section
set_option maxHeartbeats 1250000
noncomputable section
namespace Atlas71
abbrev Table := ℕ → ℕ → ℤ
def row (F : Table) : Table := fun i j => F (i+1) j - F i j
def col (F : Table) : Table := fun i j => F i (j+1) - F i j
def delta (u v : ℕ) (F : Table) : Table := row^[u] (col^[v] F)
theorem commute : Function.Commute row col := by
  intro F
  funext i j
  simp only [row,col]
  omega
theorem delta_row (u v : ℕ) (F : Table) : delta (u+1) v F = delta u v (row F) := by
  unfold delta
  rw [Function.iterate_succ_apply,commute.iterate_right v F]
theorem delta_col (u v : ℕ) (F : Table) : delta u (v+1) F = delta u v (col F) := rfl
theorem delta_succ (u v : ℕ) (F : Table) : delta (u+1) v F = row (delta u v F) := by
  unfold delta
  rw [Function.iterate_succ_apply']
theorem delta_zero_succ (v : ℕ) (F : Table) : delta 0 (v+1) F = col (delta 0 v F) := by
  unfold delta
  rw [Function.iterate_succ_apply' col]
  rfl
theorem delta_shift {F G : Table} {a b c d : ℕ}
    (h : ∀ i j, a ≤ i → b ≤ j → F i j = G (i+c) (j+d))
    (u v : ℕ) (i j : ℕ) (hi : a ≤ i) (hj : b ≤ j) :
    delta u v F i j = delta u v G (i+c) (j+d) := by
  induction u generalizing i j with
  | zero =>
    induction v generalizing j with
    | zero => exact h i j hi hj
    | succ v ih =>
      rw [delta_zero_succ,delta_zero_succ, col,col,ih (j+1) (by omega),ih j hj,
        show j+1+d = j+d+1 by omega]
  | succ u ih =>
    rw [delta_succ,delta_succ,row,row,ih (i+1) j (by omega) hj,ih i j hi hj,
      show i+1+c = i+c+1 by omega]
def Degree (F : Table) (u v r : ℕ) : Prop :=
  ∃ k, ∀ i j : ℕ, k ≤ i+j → (0 < u → k ≤ i) → (0 < v → k ≤ j) → delta u v F i j = r
variable {F G : Table} {u v r s : ℕ}
theorem Degree.unique (h : Degree F u v r) (h' : Degree F u v s) : r = s := by
  obtain ⟨k,h⟩ := h
  obtain ⟨l,h'⟩ := h'
  have h1 := h (k+l) (k+l) (by omega) (by omega) (by omega)
  have h2 := h' (k+l) (k+l) (by omega) (by omega) (by omega)
  omega
theorem Degree.up_left {t : ℕ} (h : Degree G u v r)
    (step : ∀ i j, t ≤ i → row F i j = G (i+1) j) :
    Degree F (u+1) v r := by
  obtain ⟨k,h⟩ := h
  refine ⟨k+t,?_⟩
  intro i j _ hi hj
  specialize hi (Nat.succ_pos u)
  rw [delta_row]
  exact (delta_shift (a:=t) (b:=0) (c:=1) (d:=0)
    (fun i j h _ => step i j h) u v i j (by omega) (Nat.zero_le _)).trans
    (h _ _ (by omega) (by omega) (by omega))
theorem Degree.up_right {t : ℕ} (h : Degree G u v r)
    (step : ∀ i j, t ≤ j → col F i j = G i (j+1)) :
    Degree F u (v+1) r := by
  obtain ⟨k,h⟩ := h
  refine ⟨k+t,?_⟩
  intro i j _ hi hj
  specialize hj (Nat.succ_pos v)
  rw [delta_col]
  exact (delta_shift (a:=0) (b:=t) (c:=0) (d:=1)
    (fun i j _ h => step i j h) u v i j (Nat.zero_le _) (by omega)).trans
    (h _ _ (by omega) (by omega) (by omega))
universe uK
variable {K L : Type uK} [Field K] [Field L] [Algebra K L]
def H (A B : Submodule K L) : Table := fun i j => Hilb A B i j
variable {A B : Submodule K L} [Module.Finite K A] [Module.Finite K B]
variable {z : L} {t : ℕ}
theorem SectionAt.left (sec : SectionAt B A z t) (ha : (1:L) ∈ A)
    (h : Degree (H («over» (IntermediateField.adjoin K {z}) A)
      («over» (IntermediateField.adjoin K {z}) B)) u v r) :
    Degree (H A B) (u+1) v r := by
  apply h.up_left (t:=t)
  intro i j hi
  have h' := sec.step ha j i hi
  rw [hilb_swap,hilb_swap B A j i,hilb_swap B A j (i+1)] at h'
  simp only [row,H]
  omega
theorem SectionAt.right (sec : SectionAt A B z t) (hb : (1:L) ∈ B)
    (h : Degree (H («over» (IntermediateField.adjoin K {z}) A)
      («over» (IntermediateField.adjoin K {z}) B)) u v r) :
    Degree (H A B) u (v+1) r := by
  apply h.up_right (t:=t)
  intro i j hj
  have h' := sec.step hb i j hj
  simp only [col,H]
  omega
theorem degree_exists [Infinite K] (ha : (1:L) ∈ A) (hb : (1:L) ∈ B)
    (ca : Cover A) (cb : Cover B) (u v : ℕ)
    (h : Growth (Rk A) (u+v)) : ∃ r, 0 < r ∧ Degree (H A B) u v r := by
  induction u generalizing K with
  | zero =>
    induction v generalizing K with
    | zero =>
      obtain ⟨r,k,hr,hs⟩ := constant_cells ha hb ca cb h
      refine ⟨r,hr,k,fun i j hij _ _ => ?_⟩
      change (Hilb A B i j : ℤ) = _
      rw [hs i j hij]
    | succ v ih =>
      rw [zero_add] at h
      have hB := h.transport ha hb ca cb
      obtain ⟨g,_,t,sec⟩ := has_section A B hB.transcendent
        (fun i : Empty => nomatch i) (fun i => nomatch i)
      let E := IntermediateField.adjoin K {g.val}
      have : Infinite E := Infinite.of_injective (algebraMap K E) (algebraMap K E).injective
      have h' := (hB.section hb sec).transport (over_mem E hb) (over_mem E ha)
        (cb.extend E) (ca.extend E)
      obtain ⟨r,hr,hd⟩ := ih (K:=↥E) (A:=«over» E A) (B:=«over» E B) (over_mem E ha) (over_mem E hb) (ca.extend E) (cb.extend E)
        (by rw [zero_add]; exact h')
      exact ⟨r,hr,sec.right hb hd⟩
  | succ u ih =>
    rw [Nat.succ_add] at h
    obtain ⟨g,_,t,sec⟩ := has_section B A h.transcendent
      (fun i : Empty => nomatch i) (fun i => nomatch i)
    let E := IntermediateField.adjoin K {g.val}
    have : Infinite E := Infinite.of_injective (algebraMap K E) (algebraMap K E).injective
    obtain ⟨r,hr,hd⟩ := ih (K:=↥E) (A:=«over» E A) (B:=«over» E B) (over_mem E ha) (over_mem E hb) (ca.extend E) (cb.extend E)
      (h.section ha sec)
    exact ⟨r,hr,sec.left ha hd⟩
end Atlas71
end
end

/- AtlasDegrees71 -/
section
set_option maxHeartbeats 1250000
noncomputable section
namespace Atlas71
open Module
universe uK
variable {K L : Type uK} [Field K] [Field L] [Algebra K L]
variable {A B : Submodule K L} {r s t : ℕ}
theorem degree_curve (p : Degree (H A B) 1 0 s)
    (q : Degree (H A B) 0 1 t) : Curve A B s t := by
  obtain ⟨k,h⟩ := p
  obtain ⟨l,u⟩ := q
  refine ⟨k+l,?_⟩
  intro a b ha hb m n
  have hp (i : ℕ) (hi : k ≤ i) : Hilb A B (i+1) b = Hilb A B i b + s := by
    have he := h i b (by omega) (by omega) (by omega)
    change (Hilb A B (i+1) b : ℤ) - Hilb A B i b = _ at he
    omega
  have hq (j : ℕ) (hj : l ≤ j) : Hilb A B a (j+1) = Hilb A B a j + t := by
    have he := u a j (by omega) (by omega) (by omega)
    change (Hilb A B a (j+1) : ℤ) - Hilb A B a j = _ at he
    omega
  have hm : Hilb A B (m+a) b = Hilb A B a b + m*s := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_add,Nat.succ_mul,hp _ (by omega),ih]
      omega
  have hn : Hilb A B a (b+n) = Hilb A B a b + n*t := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← Nat.add_assoc, Nat.succ_mul,hq _ (by omega),ih]
      omega
  omega
theorem quadratic_sum (f : ℕ → ℕ) (k r : ℕ) (h0 : f k ≤ f (k+1))
    (hr : ∀ i ≥ k, (f (i+1+1) : ℤ) - f (i+1) - (f (i+1) - f i) = r) :
    ∀ m ≥ k, r*m^2 ≤ 2*f m + ((2*k+1)*r)*(m+1) := by
  have step (x : ℕ) : r*x + f (k+x) ≤ f (k+x+1) := by
    induction x with
    | zero => simpa using h0
    | succ x ih =>
      have := hr (k+x) (by omega)
      rw [← Nat.add_assoc k, Nat.mul_succ]
      omega
  have sq (x : ℕ) : r*x^2 ≤ 2*f (k+x) + r*x := by
    induction x with
    | zero => simp
    | succ x ih =>
      rw [← Nat.add_assoc k]
      nlinarith only [ih,step x]
  intro m hm
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hm
  nlinarith [sq x, Nat.zero_le (k*k*r),Nat.zero_le (k*r)]
theorem degree_quad [Module.Finite K A] (ha : (1:L) ∈ A) (p : Degree (H A B) 2 0 r) :
    Quadratic A B r := by
  obtain ⟨k,h⟩ := p
  refine ⟨(2*k+1)*r,k,quadratic_sum _ k r ?_ ?_⟩
  · rw [hilb_zero_right,hilb_zero_right]
    exact rk_inc ha (Nat.le_succ _)
  · intro i hi
    exact h i 0 (by omega) (by omega) (by omega)
variable [Infinite K] [Module.Finite K A] [Module.Finite K B] {z : L} {k u v : ℕ}
theorem SectionAt.restrict_left (sec : SectionAt B A z k)
    (ha : (1:L) ∈ A) (hb : (1:L) ∈ B) (ca : Cover A) (cb : Cover B)
    (h : Growth (Rk A) (u+v+1)) (p : Degree (H A B) (u+1) v r) :
    Degree (H («over» (IntermediateField.adjoin K {z}) A)
      («over» (IntermediateField.adjoin K {z}) B)) u v r := by
  let E := IntermediateField.adjoin K {z}
  have : Infinite E := Infinite.of_injective (algebraMap K E) (algebraMap K E).injective
  obtain ⟨m,_,d⟩ := degree_exists (over_mem E ha) (over_mem E hb)
    (ca.extend E) (cb.extend E) u v (h.section ha sec)
  rw [p.unique (sec.left ha d)]
  exact d
omit [Infinite K] in
theorem SectionAt.right_growth (sec : SectionAt A B z k)
    (ha : (1:L) ∈ A) (hb : (1:L) ∈ B) (ca : Cover A) (cb : Cover B)
    {n : ℕ} (h : Growth (Rk A) (n+1)) :
    Growth (Rk («over» (IntermediateField.adjoin K {z}) A)) n := by
  let E := IntermediateField.adjoin K {z}
  exact ((h.transport ha hb ca cb).section hb sec).transport (over_mem E hb) (over_mem E ha)
    (cb.extend E) (ca.extend E)
theorem SectionAt.restrict_right (sec : SectionAt A B z k)
    (ha : (1:L) ∈ A) (hb : (1:L) ∈ B) (ca : Cover A) (cb : Cover B)
    (h : Growth (Rk A) (u+v+1)) (p : Degree (H A B) u (v+1) r) :
    Degree (H («over» (IntermediateField.adjoin K {z}) A)
      («over» (IntermediateField.adjoin K {z}) B)) u v r := by
  let E := IntermediateField.adjoin K {z}
  have : Infinite E := Infinite.of_injective (algebraMap K E) (algebraMap K E).injective
  obtain ⟨m,_,d⟩ := degree_exists (over_mem E ha) (over_mem E hb)
    (ca.extend E) (cb.extend E) u v (sec.right_growth ha hb ca cb h)
  rw [p.unique (sec.right hb d)]
  exact d
theorem index_two (ha : (1:L) ∈ A) (hb : (1:L) ∈ B) (ca : Cover A) (cb : Cover B)
    (h : Growth (Rk A) 2) (p : Degree (H A B) 2 0 r)
    (q : Degree (H A B) 1 1 s) (w : Degree (H A B) 0 2 t) :
    r*t ≤ s^2 := by
  obtain ⟨g,_,k,sec⟩ := has_section A B (h.transport ha hb ca cb).transcendent
    (fun i : Empty => nomatch i) (fun i => nomatch i)
  let E := IntermediateField.adjoin K {g.val}
  have h' := sec.right_growth ha hb ca cb h
  obtain ⟨e,he⟩ := h'.constants (over_mem E ha) (ca.extend E)
  exact affine_index ha hb sec he (degree_quad ha p)
    (degree_curve (sec.restrict_right ha hb ca cb h q) (sec.restrict_right ha hb ca cb h w))
theorem mixed_index (ha : (1:L) ∈ A) (hb : (1:L) ∈ B) (ca : Cover A) (cb : Cover B)
    (u v : ℕ) (h : Growth (Rk A) (u+v+2)) (p : Degree (H A B) (u+2) v r)
    (q : Degree (H A B) (u+1) (v+1) s) (w : Degree (H A B) u (v+2) t) :
    r*t ≤ s^2 := by
  induction u generalizing K with
  | zero =>
    induction v generalizing K with
    | zero => exact index_two ha hb ca cb h p q w
    | succ v ih =>
      obtain ⟨g,_,k,sec⟩ := has_section A B (h.transport ha hb ca cb).transcendent
        (fun i : Empty => nomatch i) (fun i => nomatch i)
      let E := IntermediateField.adjoin K {g.val}
      have : Infinite E := Infinite.of_injective (algebraMap K E) (algebraMap K E).injective
      apply ih (K:=↥E) (A:=«over» E A) (B:=«over» E B) (over_mem E ha) (over_mem E hb)
        (ca.extend E) (cb.extend E) (sec.right_growth ha hb ca cb h)
      · exact sec.restrict_right ha hb ca cb (by convert h using 1; omega) p
      · exact sec.restrict_right ha hb ca cb (by convert h using 1; omega) q
      · exact sec.restrict_right ha hb ca cb h w
  | succ u ih =>
    obtain ⟨g,_,k,sec⟩ := has_section B A h.transcendent
      (fun i : Empty => nomatch i) (fun i => nomatch i)
    let E := IntermediateField.adjoin K {g.val}
    have : Infinite E := Infinite.of_injective (algebraMap K E) (algebraMap K E).injective
    apply ih (K:=↥E) (A:=«over» E A) (B:=«over» E B) (over_mem E ha) (over_mem E hb)
      (ca.extend E) (cb.extend E) (by simpa only [Nat.succ_add] using h.section ha sec)
    · exact sec.restrict_left ha hb ca cb (by convert h using 1; omega) p
    · exact sec.restrict_left ha hb ca cb h q
    · exact sec.restrict_left ha hb ca cb (by convert h using 1; omega) w
end Atlas71
end
end

/- AtlasContain71 -/
section
set_option maxHeartbeats 1250000
noncomputable section
namespace Atlas71
universe uK
variable {K L : Type uK} [Field K] [Field L] [Algebra K L]
def Dominates (A B : Submodule K L) : Prop := ∃ c : L, c ≠ 0 ∧ ∀ b ∈ B, c*b ∈ A
variable {A B : Submodule K L}
theorem Dominates.extend (h : Dominates A B) (E : Type uK) [Field E] [Algebra E L] :
    Dominates («over» E A) («over» E B) := by
  obtain ⟨c,hc,hs⟩ := h
  refine ⟨c,hc,?_⟩
  have le : «over» E B ≤ («over» E A).comap (LinearMap.mulLeft E c) := by
    apply Submodule.span_le.mpr
    exact fun x hx => over_mem E (hs x hx)
  exact fun x hx => le hx
theorem Dominates.rk_le [Module.Finite K A] (h : Dominates A B) (n : ℕ) :
    Rk B n ≤ Rk A n := by
  obtain ⟨c,hc,hs⟩ := h
  have le : (B^n : Submodule K L).map (LinearMap.mulLeft K (c^n)) ≤ A^n := by
    rintro _ ⟨x,hx,rfl⟩
    change c^n*x ∈ A^n
    refine Submodule.pow_induction_on_left' B
      (C:=fun j y _ => c^j*y ∈ A^j) ?_ ?_ ?_ hx
    · intro r
      simp
    · intro x y i _ _ h1 h2
      rw [mul_add]
      exact Submodule.add_mem _ h1 h2
    · intro x h1 i y _ h2
      rw [pow_succ' c i,pow_succ' A i,mul_mul_mul_comm]
      exact Submodule.mul_mem_mul (hs x h1) h2
  have := finite_pow A n
  have bound := Submodule.finrank_mono le
  rw [scale_rank _ (pow_ne_zero _ hc)] at bound
  exact bound
def diff (f : ℕ → ℤ) (m : ℕ) := f (m+1)-f m
def term (A : Submodule K L) (m : ℕ) : ℤ := Rk A m
def Coeff (f : ℕ → ℤ) (d : ℕ) (c : ℤ) : Prop := ∃ k : ℕ, ∀ m ≥ k, (diff^[d] f) m = c
theorem Degree.pure_left {d c : ℕ} (h : Degree (H A B) d 0 c) : Coeff (term A) d c := by
  obtain ⟨k,h⟩ := h
  have eq (n i : ℕ) : diff^[n] (term A) i = delta n 0 (H A B) i 0 := by
    induction n generalizing i with
    | zero => simp [delta,term,H,hilb_zero_right]
    | succ n ih =>
      rw [delta_succ,Function.iterate_succ_apply' diff]
      simp only [row,diff,ih]
  refine ⟨k,?_⟩
  intro m hm
  rw [eq]
  exact h _ _ (by omega) (by omega) (by omega)
theorem Degree.pure_right {d c : ℕ} (h : Degree (H A B) 0 d c) : Coeff (term B) d c := by
  obtain ⟨k,h⟩ := h
  have eq (n i : ℕ) : diff^[n] (term B) i = delta 0 n (H A B) 0 i := by
    induction n generalizing i with
    | zero => simp [delta,term,H,hilb_zero_left]
    | succ n ih =>
      rw [delta_zero_succ,Function.iterate_succ_apply' diff]
      simp only [col,diff,ih]
  refine ⟨k,?_⟩
  intro m hm
  rw [eq]
  exact h _ _ (by omega) (by omega) (by omega)
theorem eventually_positive {f : ℕ → ℤ} {d : ℕ} (h : ∃ k : ℕ, ∀ n ≥ k, 0 < diff^[d] f n) :
    ∃ k : ℕ, ∀ n ≥ k, 0 < f n := by
  induction d with
  | zero => exact h
  | succ d ih =>
    apply ih
    obtain ⟨k,h⟩ := h
    let g := diff^[d] f
    have aux (n : ℕ) : g k + n ≤ g (k+n) := by
      induction n with
      | zero => simp
      | succ n ih =>
        have hn := h (k+n) (by omega)
        rw [Function.iterate_succ_apply'] at hn
        change 0 < g (k+n+1) - g (k+n) at hn
        rw [← Nat.add_assoc]
        omega
    refine ⟨k+(g k).natAbs+1,?_⟩
    intro n hn
    change 0 < g n
    have h' := aux (n-k)
    rw [Nat.add_sub_of_le (by omega)] at h'
    omega
theorem Coeff.compare {f g : ℕ → ℤ} {d : ℕ} {r s : ℤ}
    (p : Coeff f d r) (q : Coeff g d s) (h : ∃ k : ℕ, ∀ n ≥ k, f n ≤ g n) : r ≤ s := by
  by_contra! hn
  obtain ⟨a,p⟩ := p
  obtain ⟨b,q⟩ := q
  obtain ⟨c,h⟩ := h
  have he (m n : ℕ) : diff^[m] (fun i => f i - g i) n = diff^[m] f n - diff^[m] g n := by
    induction m generalizing n with
    | zero => rfl
    | succ m ih =>
      simp only [Function.iterate_succ_apply',diff,ih]
      omega
  have hp : ∃ k : ℕ, ∀ n ≥ k, 0 < diff^[d] (fun i => f i - g i) n := by
    refine ⟨a+b,?_⟩
    intro n hn'
    rw [he,p _ (by omega),q _ (by omega)]
    omega
  obtain ⟨k,hk⟩ := eventually_positive hp
  specialize hk (k+c) (by omega)
  specialize h (k+c) (by omega)
  omega
theorem degree_step_one [Infinite K] [Module.Finite K A] [Module.Finite K B]
    (ha : (1:L) ∈ A) (hb : (1:L) ∈ B) (ca : Cover A) (cb : Cover B)
    (inc : Dominates A B) (n : ℕ) (h : Growth (Rk A) (n+1))
    {r s : ℕ} (p : Degree (H A B) (n+1) 0 r) (q : Degree (H A B) n 1 s) : s ≤ r := by
  induction n generalizing K with
  | zero =>
    have hn := q.pure_right.compare p.pure_left
      ⟨0,fun i _ => Int.ofNat_le.mpr (inc.rk_le i)⟩
    exact Int.ofNat_le.mp hn
  | succ n ih =>
    obtain ⟨g,_,k,sec⟩ := has_section B A h.transcendent
      (fun i : Empty => nomatch i) (fun i => nomatch i)
    let E := IntermediateField.adjoin K {g.val}
    have : Infinite E := Infinite.of_injective (algebraMap K E) (algebraMap K E).injective
    exact ih (K:=↥E) (A:=«over» E A) (B:=«over» E B) (over_mem E ha) (over_mem E hb)
      (ca.extend E) (cb.extend E) (inc.extend E) (h.section ha sec)
      (sec.restrict_left ha hb ca cb h p) (sec.restrict_left ha hb ca cb h q)
end Atlas71
end
end

/- AtlasProfile71 -/
section
set_option maxHeartbeats 1250000
noncomputable section
namespace Atlas71
open Module
universe uK
variable {K L : Type uK} [Field K] [Field L] [Algebra K L]
structure Systems (A B : Submodule K L) (n : ℕ) : Prop where
  oneA : (1:L) ∈ A
  oneB : (1:L) ∈ B
  covA : Cover A
  covB : Cover B
  inc : Dominates A B
  growth : Growth (Rk A) n
structure Profile (A B : Submodule K L) (n : ℕ) where
  sys : Systems A B n
  d : ℕ → ℕ
  pos : ∀ i ≤ n, 0 < d i
  degree : ∀ i j, i+j = n → Degree (H A B) i j (d j)
variable {A B : Submodule K L} {n : ℕ}
def Profile.val (p : Profile A B n) (i : ℕ) : ℚ := (p.d i : ℚ) / (p.d 0 : ℚ)
theorem Profile.val_zero (p : Profile A B n) : p.val 0 = 1 :=
  div_self (by exact_mod_cast (p.pos 0 (Nat.zero_le _)).ne')
theorem Profile.val_pos (p : Profile A B n) {i : ℕ} (hi : i ≤ n) : 0 < p.val i :=
  div_pos (by exact_mod_cast p.pos i hi) (by exact_mod_cast p.pos 0 (Nat.zero_le _))
theorem Profile.left (p : Profile A B n) : Coeff (term A) n (p.d 0) :=
  (p.degree n 0 rfl).pure_left
theorem Profile.right (p : Profile A B n) : Coeff (term B) n (p.d n) :=
  (p.degree 0 n (Nat.zero_add n)).pure_right
variable [Infinite K] [Module.Finite K A] [Module.Finite K B]
def Systems.profile (sys : Systems A B n) : Profile A B n := by
  classical
  have ex (i : ℕ) (hi : i ≤ n) : ∃ r, 0 < r ∧ Degree (H A B) (n-i) i r := by
    exact degree_exists sys.oneA sys.oneB sys.covA sys.covB _ _
      (by rw [Nat.sub_add_cancel hi]; exact sys.growth)
  choose! d hd he using ex
  refine ⟨sys,d,hd,?_⟩
  intro i j hij
  simpa only [show n-j = i by omega] using he j (by omega)
theorem Profile.index (p : Profile A B n) (i : ℕ) (hi : i+2 ≤ n) :
    p.d i * p.d (i+2) ≤ p.d (i+1)^2 := by
  let s := p.sys
  let j := n - (i+2)
  exact mixed_index s.oneA s.oneB s.covA s.covB j i
    (by rw [show j+i+2=n by unfold j; omega]; exact s.growth)
    (p.degree _ _ (by unfold j; omega)) (p.degree _ _ (by unfold j; omega))
    (p.degree _ _ (by unfold j; omega))
theorem Profile.norm_index (p : Profile A B n) (i : ℕ) (hi : i+2 ≤ n) :
    p.val i * p.val (i+2) ≤ p.val (i+1)^2 := by
  unfold val
  rw [div_mul_div_comm,div_pow,pow_two (p.d 0 : ℚ)]
  exact div_le_div_of_nonneg_right (by exact_mod_cast p.index i hi) (by positivity)
theorem Profile.step (p : Profile A B n) (i : ℕ) (hi : i+1 ≤ n) :
    p.val (i+1) ≤ p.val i := by
  induction i with
  | zero =>
    let s := p.sys
    have aux := degree_step_one s.oneA s.oneB s.covA s.covB s.inc (n-1)
      (by rw [Nat.sub_add_cancel hi]; exact s.growth)
      (p.degree _ _ (by omega)) (p.degree _ _ (by omega))
    exact div_le_div_of_nonneg_right (by exact_mod_cast aux) (by positivity)
  | succ i ih =>
    have hx := p.norm_index i hi
    have hy := ih (by omega)
    apply le_of_mul_le_mul_left _ (p.val_pos (i:=i) (by omega))
    exact hx.trans (by rw [pow_two]; exact mul_le_mul_of_nonneg_right hy (p.val_pos (by omega)).le)
def Profile.three (p : Profile A B n) (hn : 3 ≤ n) {R : ℚ}
    (hR : R ≤ p.val 3) : Iris71.Residual3 R where
  r₁ := p.val 1
  r₂ := p.val 2
  r₃ := p.val 3
  bound := (p.step 0 (by omega)).trans_eq p.val_zero
  step₂ := p.step 1 (by omega)
  step₃ := p.step 2 hn
  rank := hR
  hodge₁ := by simpa [p.val_zero] using p.norm_index 0 (by omega)
  hodge₂ := p.norm_index 1 hn
def Profile.four (p : Profile A B 4) {R : ℚ} (hR : R ≤ p.val 4) : Iris71.Residual4 R where
  toResidual3 := p.three (by decide) (hR.trans (p.step 3 le_rfl))
  r₄ := p.val 4
  step₄ := p.step 3 le_rfl
  rank₄ := hR
  hodge₃ := p.norm_index 2 le_rfl
omit [Infinite K] [Module.Finite K A] [Module.Finite K B] in
theorem Profile.rank_bound (p : Profile A B n) {N : ℕ} {f : ℕ → ℤ}
    (hf : Coeff f n N) (le : ∀ m : ℕ, f m ≤ term B m) :
    (N : ℚ)/(p.d 0 : ℚ) ≤ p.val n := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (Int.ofNat_le.mp (hf.compare p.right ⟨0,fun i _ => le i⟩))
theorem cubic_monomial (a : ℕ) :
    Coeff (fun m => (a:ℤ) * m^3) 3 (6*(a:ℤ)) := by
  refine ⟨0,fun m _ => ?_⟩
  simp only [Function.iterate_succ_apply',Function.iterate_zero_apply,diff,Nat.cast_add,Nat.cast_one]
  ring
theorem quartic_monomial (a : ℕ) :
    Coeff (fun m => (a:ℤ) * m^4) 4 (24*(a:ℤ)) := by
  refine ⟨0,fun m _ => ?_⟩
  simp only [Function.iterate_succ_apply',Function.iterate_zero_apply,diff,Nat.cast_add,Nat.cast_one]
  ring
omit [Infinite K] [Module.Finite K A] [Module.Finite K B] in
theorem Profile.rank_three (p : Profile A B 3) {a : ℕ} (h : ∀ m : ℕ, a*m^3 ≤ Rk B m) :
    6*(a:ℚ)/p.d 0 ≤ p.val 3 := by
  have hc : Coeff (fun m => (a:ℤ)*m^3) 3 ((6*a:ℕ):ℤ) := by
    push_cast
    exact cubic_monomial a
  simpa using p.rank_bound hc (fun m => by unfold term; exact_mod_cast h m)
omit [Infinite K] [Module.Finite K A] [Module.Finite K B] in
theorem Profile.rank_four (p : Profile A B 4) {a : ℕ} (h : ∀ m : ℕ, a*m^4 ≤ Rk B m) :
    24*(a:ℚ)/p.d 0 ≤ p.val 4 := by
  have hc : Coeff (fun m => (a:ℤ)*m^4) 4 ((24*a:ℕ):ℤ) := by
    push_cast
    exact quartic_monomial a
  simpa using p.rank_bound hc (fun m => by unfold term; exact_mod_cast h m)
end Atlas71
end
end

/- AtlasPolynomial71 -/
section
set_option maxHeartbeats 1250000
noncomputable section
namespace Atlas71
open Module MvPolynomial
universe uK
variable {σ K L : Type uK} [Field K] [Field L] [Algebra K L]
variable {A B : Submodule K L} {φ : MvPolynomial σ K →ₐ[K] L}
structure RationalModel (φ : MvPolynomial σ K →ₐ[K] L) : Prop where
  injective : Function.Injective φ
  generate : ∀ x : L, ∃ p q, φ q ≠ 0 ∧ φ p / φ q = x
theorem fraction_model (K σ : Type uK) [Field K] :
    RationalModel (IsScalarTower.toAlgHom K (MvPolynomial σ K)
      (FractionRing (MvPolynomial σ K))) := by
  let R := MvPolynomial σ K
  constructor
  · exact IsFractionRing.injective R _
  · intro x
    obtain ⟨p,q,hq,he⟩ := IsFractionRing.div_surjective R x
    exact ⟨p,q,(map_ne_zero_iff _ (IsFractionRing.injective R _)).mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp hq),he⟩
theorem RationalModel.cover (h : RationalModel φ)
    (hA : (1:L) ∈ A) (vars : ∀ i, φ («X» i) ∈ A) : Cover A := by
  have hp (f : MvPolynomial σ K) : ∃ m : ℕ, φ f ∈ A^m := by
    induction f using MvPolynomial.induction_on with
    | C a =>
      refine ⟨0,?_⟩
      rw [show C a = algebraMap K (MvPolynomial σ K) a from rfl, φ.commutes]
      simp
    | add p q h1 h2 =>
      obtain ⟨m,hm⟩ := h1
      obtain ⟨n,hn⟩ := h2
      refine ⟨max m n,?_⟩
      rw [map_add]
      exact Submodule.add_mem _ (pow_inc hA (le_max_left _ _) hm) (pow_inc hA (le_max_right _ _) hn)
    | mul_X p i h1 =>
      obtain ⟨m,hm⟩ := h1
      refine ⟨m+1,?_⟩
      rw [map_mul,pow_succ]
      exact Submodule.mul_mem_mul hm (vars i)
  apply cover_from_ratios
  intro x
  obtain ⟨p,q,hq,rfl⟩ := h.generate x
  obtain ⟨m,hm⟩ := hp p
  obtain ⟨n,hn⟩ := hp q
  refine ⟨max m n,φ q,hq,pow_inc hA (le_max_right _ _) hn,?_⟩
  rw [mul_div_cancel₀ _ hq]
  exact pow_inc hA (le_max_left _ _) hm
def scaled (φ : MvPolynomial σ K →ₐ[K] L) (V : Submodule K (MvPolynomial σ K))
    (c : L) : Submodule K L :=
  (V.map φ.toLinearMap).map (LinearMap.mulLeft K c)
theorem scaled_rank (hφ : Function.Injective φ) (V : Submodule K (MvPolynomial σ K))
    {c : L} (hc : c ≠ 0) :
    finrank K (scaled φ V c) = finrank K V := by
  unfold scaled
  rw [scale_rank _ hc]
  exact (Submodule.equivMapOfInjective φ.toLinearMap hφ V).symm.finrank_eq
theorem scaled_mem {V : Submodule K (MvPolynomial σ K)} {f : MvPolynomial σ K}
    (hf : f ∈ V) (c : L) : c * φ f ∈ scaled φ V c := ⟨_,⟨_,hf,rfl⟩,rfl⟩
theorem scaled_dominates {M V : Submodule K (MvPolynomial σ K)} {c : L}
    (hc : c ≠ 0) (h : V ≤ M) : Dominates (M.map φ.toLinearMap) (scaled φ V c) := by
  refine ⟨c⁻¹,inv_ne_zero hc,?_⟩
  rintro _ ⟨_,⟨f,hf,rfl⟩,rfl⟩
  change c⁻¹ * (c * φ f) ∈ _
  rw [inv_mul_cancel_left₀ hc]
  exact Submodule.mem_map_of_mem (h hf)
theorem map_rank (hφ : Function.Injective φ) (V : Submodule K (MvPolynomial σ K)) (m : ℕ) :
    Rk (V.map φ.toLinearMap) m = finrank K (V^m : Submodule K (MvPolynomial σ K)) := by
  unfold Rk
  rw [← Submodule.map_pow]
  exact (Submodule.equivMapOfInjective φ.toLinearMap hφ _).symm.finrank_eq
def enlarge (V : Submodule K (MvPolynomial σ K)) : Submodule K (MvPolynomial σ K) :=
  Submodule.span K {p | ∃ f ∈ V, ∃ e : σ →₀ ℕ, (∀ i, e i ≤ 1) ∧ p = f * monomial e 1}
theorem enlarged {V : Submodule K (MvPolynomial σ K)} {f : MvPolynomial σ K}
    (hf : f ∈ V) {e : σ →₀ ℕ} (he : ∀ i, e i ≤ 1) :
    f * monomial e 1 ∈ enlarge V := Submodule.subset_span ⟨f,hf,e,he,rfl⟩
theorem enlarge_le {V M : Submodule K (MvPolynomial σ K)}
    (h : ∀ f ∈ V, ∀ e : σ →₀ ℕ, (∀ i, e i ≤ 1) → f * monomial e 1 ∈ M) :
    enlarge V ≤ M := by
  apply Submodule.span_le.mpr
  rintro _ ⟨f,hf,e,he,rfl⟩
  exact h f hf e he
theorem normalized {V : Submodule K (MvPolynomial σ K)}
    (mod : RationalModel φ) {f : MvPolynomial σ K} (hf : f ∈ V) (hn : f ≠ 0) :
    1 ∈ scaled φ (enlarge V) (φ f)⁻¹ ∧ Cover (scaled φ (enlarge V) (φ f)⁻¹) := by
  classical
  have hφ := (map_ne_zero_iff _ mod.injective).mpr hn
  have padded (e : σ →₀ ℕ) (he : ∀ i, e i ≤ 1) :
      φ (monomial e 1) ∈ scaled φ (enlarge V) (φ f)⁻¹ := by
    have hh := scaled_mem (φ:=φ) (enlarged hf he) (φ f)⁻¹
    rwa [map_mul, inv_mul_cancel_left₀ hφ] at hh
  have h0 := padded 0 (by simp)
  rw [monomial_zero',map_one,map_one] at h0
  refine ⟨h0,mod.cover h0 ?_⟩
  intro i
  apply padded (Finsupp.single i 1)
  intro j
  by_cases h : i = j <;> simp [h]
variable [Infinite K] [Fintype σ]
theorem polynomial_profile (ord : MonomialOrder σ) (mod : RationalModel φ)
    (M V : Submodule K (MvPolynomial σ K)) [Module.Finite K M] [Module.Finite K V]
    (one : (1:MvPolynomial σ K) ∈ M) (vars : ∀ i, «X» i ∈ M)
    (hv : V ≠ ⊥) (en : enlarge V ≤ M)
    (growth : Growth (Rk (M.map φ.toLinearMap)) (Fintype.card σ)) :
    ∃ (c : L) (p : Profile (M.map φ.toLinearMap) (scaled φ (enlarge V) c) (Fintype.card σ)),
      c ≠ 0 ∧ (∀ q : ℕ, finrank K V * q ^ Fintype.card σ ≤ Rk (scaled φ (enlarge V) c) q) ∧
      (∀ q : ℕ, Rk (M.map φ.toLinearMap) q = finrank K (M^q : Submodule K (MvPolynomial σ K))) ∧
      (∀ i ≤ Fintype.card σ, 0 < p.val i) := by
  obtain ⟨f,hf,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hv
  let c := (φ f)⁻¹
  have hc : c ≠ 0 := inv_ne_zero ((map_ne_zero_iff _ mod.injective).mpr hn)
  have h1 : (1:L) ∈ M.map φ.toLinearMap := ⟨1,one,map_one φ⟩
  have cv := mod.cover h1 (fun i => Submodule.mem_map_of_mem (vars i))
  obtain ⟨h2,hc2⟩ := normalized mod hf hn
  have : Module.Finite K (enlarge V) :=
    Submodule.finiteDimensional_of_le (K:=K) (V:=MvPolynomial σ K) en
  have : Module.Finite K (scaled φ (enlarge V) c) := by unfold scaled; infer_instance
  let s : Systems (M.map φ.toLinearMap) (scaled φ (enlarge V) c) (Fintype.card σ) :=
    ⟨h1,h2,cv,hc2,scaled_dominates hc en,growth⟩
  refine ⟨c,s.profile,hc,?_,map_rank mod.injective M,fun _ hi => s.profile.val_pos hi⟩
  exact rank_padding ord mod.injective hc V
    (fun _ h e he => scaled_mem (enlarged h he) _)
end Atlas71
end
end

/- AtlasBox71 -/
section
set_option maxHeartbeats 1250000
noncomputable section
namespace Atlas71
open Finset MvPolynomial
open scoped Pointwise
def Triangle (D m : ℕ) :=
  Σ z : Fin (m+1), Σ y : Fin (2*(m-z.val)+1), Fin (D-z.val-y.val+1)
instance (D m : ℕ) : Fintype (Triangle D m) := by unfold Triangle; infer_instance
theorem triangle_row {D m z : ℕ} (hd : 2*m ≤ D) (hz : z ≤ m) :
    ∑ y ∈ range (2*(m-z)+1), (D-z-y+1) = (2*(m-z)+1)*(D-m+1) := by
  let n := 2*(m-z)+1
  have hsum : ∑ y ∈ range n, (D-z-y+1) + ∑ y ∈ range n, y = n*(D-z+1) := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _ ∈ range n, (D-z+1) := by
        apply sum_congr rfl
        intro y hy
        have hy' := mem_range.mp hy
        unfold n at hy'
        omega
      _ = _ := by simp
  have hlast : ∑ y ∈ range n, y = n*(m-z) := by
    apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2)
    rw [sum_range_id_mul_two,mul_assoc]
    congr 1
    unfold n
    omega
  rw [hlast,show D-z+1 = D-m+1+(m-z) by omega,mul_add] at hsum
  exact Nat.add_right_cancel hsum
theorem triangle_sum (m : ℕ) :
    ∑ z ∈ range (m+1), (2*(m-z)+1) = (m+1)^2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,ih]
    ring
theorem triangle_card {D m : ℕ} (hd : 2*m ≤ D) :
    Fintype.card (Triangle D m) = (m+1)^2*(D-m+1) := by
  unfold Triangle
  simp only [Fintype.card_sigma,Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun z => ∑ y : Fin (2*(m-z)+1), (D-z-y.val+1))]
  calc
    _ = ∑ z ∈ range (m+1), (2*(m-z)+1)*(D-m+1) := by
      apply sum_congr rfl
      intro z hz
      rw [Fin.sum_univ_eq_sum_range (fun y => D-z-y+1)]
      exact triangle_row hd (by simpa using hz)
    _ = _ := by rw [← sum_mul,triangle_sum]
variable {σ ι : Type*} [Fintype σ] (E : (Fin 3 ⊕ ι) ≃ σ)
def xSlot (i : Fin 3) := E (.inl i)
def seedSlot (i : ι) := E (.inr i)
def packExp (x y z : ℕ) (a : ι → ℕ) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => Sum.elim ![x,y,z] a (E.symm i)
@[simp] theorem pack_jet (x y z : ℕ) (a : ι → ℕ) (i : Fin 3) :
    packExp E x y z a (xSlot E i) = ![x,y,z] i := by
  change Sum.elim ![x,y,z] a (E.symm (E _)) = _
  simp
@[simp] theorem pack_seed (x y z : ℕ) (a : ι → ℕ) (i : ι) :
    packExp E x y z a (seedSlot E i) = a i := by
  change Sum.elim ![x,y,z] a (E.symm (E _)) = _
  simp
omit [Fintype σ] in
theorem exp_ext {p q : σ →₀ ℕ} (h : ∀ i, p (xSlot E i) = q (xSlot E i))
    (k : ∀ i, p (seedSlot E i) = q (seedSlot E i)) : p = q := by
  ext j
  obtain ⟨i,rfl⟩ := E.surjective j
  cases i with
  | inl i => exact h i
  | inr i => exact k i
def box (D w : ℕ) (A : ι → ℕ) : Set (σ →₀ ℕ) :=
  {e | e (xSlot E 0) + e (xSlot E 1) + e (xSlot E 2) ≤ D ∧
    e (xSlot E 1) + 2*e (xSlot E 2) ≤ w ∧ ∀ i, e (seedSlot E i) ≤ A i}
def depack {D m : ℕ} {A : ι → ℕ} (e : box E D (2*m) A) :
    Triangle D m × (∀ i, Fin (A i+1)) := by
  let a := e.val (xSlot E 0)
  let b := e.val (xSlot E 1)
  let c := e.val (xSlot E 2)
  have h : a+b+c ≤ D ∧ b+2*c ≤ 2*m := ⟨e.property.1,e.property.2.1⟩
  exact ⟨⟨⟨c,by omega⟩,⟨b,by dsimp; omega⟩,⟨a,by dsimp; omega⟩⟩,
    fun i => ⟨_,Nat.lt_succ_of_le (e.property.2.2 i)⟩⟩
theorem tri_ext {D m : ℕ} {a b : Triangle D m} (hz : a.fst.val = b.fst.val)
    (hy : a.snd.fst.val = b.snd.fst.val) (hx : a.snd.snd.val = b.snd.snd.val) : a = b := by
  rcases a with ⟨⟨z,_⟩,⟨y,_⟩,⟨x,_⟩⟩
  rcases b with ⟨⟨z',_⟩,⟨y',_⟩,⟨x',_⟩⟩
  dsimp only at hz hy hx
  subst z' y' x'
  rfl
def boxEquiv {D m : ℕ} (hd : 2*m ≤ D) (A : ι → ℕ) :
    ↥(box E D (2*m) A) ≃ (Triangle D m × (∀ i, Fin (A i+1))) where
  toFun := depack E
  invFun := by
    rintro ⟨⟨z,y,x⟩,a⟩
    refine ⟨packExp E x.val y.val z.val (fun i => (a i).val),?_⟩
    have hz := z.isLt
    have hy := y.isLt
    have hx := x.isLt
    simp only [box,Set.mem_ofPred_eq,pack_jet,pack_seed,Matrix.cons_val_zero,Matrix.cons_val_one]
    change x.val+y.val+z.val ≤ D ∧ y.val+2*z.val ≤ 2*m ∧ ∀ i, (a i).val ≤ A i
    exact ⟨by omega,by omega,fun i => Nat.le_of_lt_succ (a i).isLt⟩
  left_inv := by
    intro e
    apply Subtype.ext
    apply exp_ext E
    · intro i
      fin_cases i <;> simp [depack]
    · intro i
      simp [depack]
  right_inv := by
    rintro ⟨⟨⟨z,hz⟩,⟨y,hy⟩,⟨x,hx⟩⟩,a⟩
    apply Prod.ext
    · apply tri_ext <;> simp [depack]
    · funext i
      simp [depack]
section
variable [Fintype ι] [DecidableEq ι]
theorem box_card {D m : ℕ} (hd : 2*m ≤ D) (A : ι → ℕ)
    [Fintype (box E D (2*m) A)] :
    Fintype.card (box E D (2*m) A) = (m+1)^2*(D-m+1) * ∏ i, (A i+1) := by
  rw [Fintype.card_congr (boxEquiv E hd A),Fintype.card_prod,triangle_card hd,Fintype.card_pi]
  simp
end
omit [Fintype σ] in
theorem box_zero :
    box E 0 0 (fun _ => 0) = 0 := by
  ext p
  rw [Set.mem_zero]
  constructor
  · rintro ⟨h,_,k⟩
    apply exp_ext E
    · intro i
      fin_cases i <;> simp <;> omega
    · intro i
      simpa using k i
  · rintro rfl
    simp [box]
theorem split_cap {q x y z m D : ℕ} (hd : 2*m ≤ D)
    (ht : x+y+z ≤ q*D+D) (hw : y+2*z ≤ 2*(q*m+m)) :
    ∃ x' y' z' : ℕ, x' ≤ x ∧ y' ≤ y ∧ z' ≤ z ∧
      x'+y'+z' ≤ D ∧ y'+2*z' ≤ 2*m ∧
      (x-x')+(y-y')+(z-z') ≤ q*D ∧ y-y'+2*(z-z') ≤ 2*(q*m) := by
  have hD := Nat.mul_le_mul_left q hd
  rw [← mul_assoc,mul_comm q 2,mul_assoc] at hD
  let a := min z m
  let b := min y (2*(m-a))
  have ha : a ≤ z ∧ a ≤ m ∧ z-a ≤ q*m := by unfold a; omega
  have hb : b ≤ y ∧ b+2*a ≤ 2*m ∧ y-b+2*(z-a) ≤ 2*(q*m) := by
    unfold b a; omega
  refine ⟨min x (D-b-a),b,a,?_⟩
  omega
theorem box_powers {D m : ℕ} (hd : 2*m ≤ D) (A : ι → ℕ) (q : ℕ) :
    q • box E D (2*m) A = box E (q*D) (2*(q*m)) (fun i => q*A i) := by
  induction q with
  | zero => simp [box_zero]
  | succ q ih =>
    rw [succ_nsmul,ih]
    simp only [Nat.succ_mul q]
    ext e
    rw [Set.mem_add]
    constructor
    · rintro ⟨a,⟨ha,hb,hc⟩,b,⟨hd,he,hf⟩,rfl⟩
      simp only [box,Set.mem_ofPred_eq,Finsupp.add_apply]
      exact ⟨by omega,by omega,fun i => Nat.add_le_add (hc i) (hf i)⟩
    · rintro ⟨ht,hw,hseed⟩
      obtain ⟨x,y,z,hx,hy,hz,hm,hn,hu,hv⟩ := split_cap hd ht hw
      let b := packExp E x y z (fun i => min (e (seedSlot E i)) (A i))
      have hb : b ≤ e := by
        intro j
        obtain ⟨i,rfl⟩ := E.surjective j
        cases i with
        | inl i =>
          change b (xSlot E i) ≤ e (xSlot E i)
          fin_cases i <;> simp [b] <;> assumption
        | inr i =>
          change b (seedSlot E i) ≤ e (seedSlot E i)
          simp [b]
      refine ⟨e-b,?_,b,?_,tsub_add_cancel_of_le hb⟩
      · simp only [b,box,Set.mem_ofPred_eq,Finsupp.tsub_apply,pack_jet,pack_seed]
        refine ⟨hu,hv,?_⟩
        intro i
        have : e (seedSlot E i) ≤ q*A i + A i := hseed i
        omega
      · simp only [b,box,Set.mem_ofPred_eq,pack_jet,pack_seed]
        exact ⟨hm,hn,fun i => min_le_right _ _⟩
def boxSpace (K : Type*) [Field K] (D w : ℕ) (A : ι → ℕ) :=
  restrictSupport K (box E D w A)
variable (K : Type*) [Field K] [Fintype ι]
theorem finite_boxSpace {D m : ℕ} (hd : 2*m ≤ D) (A : ι → ℕ) :
    Module.Finite K (boxSpace E K D (2*m) A) := by
  classical
  letI := Fintype.ofEquiv _ (boxEquiv E hd A).symm
  exact Module.Finite.of_basis (basisRestrictSupport K _)
theorem boxSpace_rank {D m : ℕ} (hd : 2*m ≤ D) (A : ι → ℕ) (q : ℕ) :
    Module.finrank K ((boxSpace E K D (2*m) A)^q : Submodule K (MvPolynomial σ K)) =
      (q*m+1)^2 * (q*(D-m)+1) * ∏ i, (q*A i+1) := by
  classical
  unfold boxSpace
  rw [← restrictSupport_nsmul,box_powers E hd]
  have hD := Nat.mul_le_mul_left q hd
  rw [← mul_assoc,mul_comm q 2,mul_assoc] at hD
  letI := Fintype.ofEquiv _ (boxEquiv E hD (fun i => q*A i)).symm
  rw [Module.finrank_eq_card_basis (basisRestrictSupport K _),box_card E hD,Nat.mul_sub]
end Atlas71
end
end

/- AtlasVolume71 -/
section
set_option maxHeartbeats 1250000
noncomputable section
namespace Atlas71
open Finset MvPolynomial Module
theorem diff_mul_linear (f : ℕ → ℤ) (a : ℤ) (d m : ℕ) :
    (diff^[d+1] fun i : ℕ => ((i:ℤ)*a+1)*f i) m =
      ((m:ℤ)*a+1)*(diff^[d+1] f m) + (d+1:ℤ)*a*(diff^[d] f (m+1)) := by
  induction d generalizing m with
  | zero =>
    simp only [Function.iterate_succ_apply',Function.iterate_zero_apply,diff,Nat.cast_add,Nat.cast_one]
    ring
  | succ d ih =>
    rw [Function.iterate_succ_apply',diff,ih,ih]
    simp only [Function.iterate_succ_apply',diff,Nat.cast_succ]
    ring
structure VolumeLaw (f : ℕ → ℕ) (d c : ℕ) : Prop where
  lower : ∀ q, q^d ≤ f q
  upper : Upper f d
  lead : Coeff (fun q => (f q:ℤ)) d ((d.factorial*c : ℕ) : ℤ)
variable {f : ℕ → ℕ} {d c : ℕ}
theorem VolumeLaw.growth (h : VolumeLaw f d c) : Growth f d := by
  refine ⟨h.upper,?_⟩
  rintro j rfl ⟨k,b,hb⟩
  let n := k+b+1
  have hn : b < n := by unfold n; omega
  have hp : 0 < n := by omega
  have h1 := (h.lower n).trans (hb n (by unfold n; omega))
  rw [pow_succ,mul_comm (n^j)] at h1
  exact (Nat.not_le_of_gt hn) (Nat.le_of_mul_le_mul_right h1 (pow_pos hp j))
theorem VolumeLaw.one : VolumeLaw (fun _ => 1) 0 1 := by
  exact ⟨by simp,⟨0,1,by simp⟩,⟨0,by simp⟩⟩
theorem VolumeLaw.mul (h : VolumeLaw f d c) {a : ℕ} (ha : 0 < a) :
    VolumeLaw (fun q => (q*a+1)*f q) (d+1) (a*c) := by
  constructor
  · intro q
    rw [pow_succ',← one_mul q]
    apply Nat.mul_le_mul _ (by simpa using h.lower q)
    simp only [one_mul]
    exact le_trans (Nat.le_mul_of_pos_right q ha) (Nat.le_succ _)
  · obtain ⟨k,b,hb⟩ := h.upper
    refine ⟨k+1,(a+1)*b,?_⟩
    intro q hq
    have h0 : q*a+1 ≤ (a+1)*q := by rw [add_mul,one_mul,mul_comm a q]; omega
    exact (Nat.mul_le_mul h0 (hb _ (by omega))).trans (by rw [pow_succ]; exact le_of_eq (by ring))
  · obtain ⟨k,hk⟩ := h.lead
    refine ⟨k,?_⟩
    intro q hq
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.factorial_succ]
    rw [diff_mul_linear,Function.iterate_succ_apply',diff,hk _ (by omega),hk q hq]
    push_cast
    ring
theorem VolumeLaw.prod {ι : Type*} (A : ι → ℕ) (ha : ∀ i, 0 < A i) (s : Finset ι) :
    VolumeLaw (fun q => ∏ i ∈ s, (q*A i+1)) s.card (∏ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using VolumeLaw.one
  | @insert i s hi ih =>
    simpa only [Finset.prod_insert hi,Finset.card_insert_of_notMem hi] using ih.mul (ha i)
theorem VolumeLaw.box {ι : Type*} [Fintype ι] {D m : ℕ} (A : ι → ℕ)
    (ha : ∀ i, 0 < A i) (hd : 2*m ≤ D) (hm : 0 < m) :
    VolumeLaw (fun q => (q*m+1)^2 * (q*(D-m)+1) * ∏ i, (q*A i+1))
      (3 + Fintype.card ι) (m^2*(D-m)*∏ i, A i) := by
  have h : 0 < D-m := by omega
  have hh := (((VolumeLaw.prod A ha univ).mul h).mul hm).mul hm
  rw [add_comm 3]
  simpa only [pow_two,mul_assoc,Finset.card_univ,show 3 = 1+1+1 from rfl,← Nat.add_assoc] using hh
theorem Coeff.unique {f : ℕ → ℤ} {r s : ℤ} (h : Coeff f d r) (h' : Coeff f d s) : r = s := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨l,hl⟩ := h'
  exact (hk (k+l) (by omega)).symm.trans (hl _ (by omega))
theorem quintic_monomial (a : ℕ) :
    Coeff (fun m => (a:ℤ) * m^5) 5 (120*(a:ℤ)) := by
  refine ⟨0,fun m _ => ?_⟩
  simp only [Function.iterate_succ_apply',Function.iterate_zero_apply,diff,Nat.cast_add,Nat.cast_one]
  ring
universe uK
variable {σ ι K L : Type uK} [Field K] [Field L] [Algebra K L]
variable {A B : Submodule K L}
theorem Profile.rank_five (p : Profile A B 5) {a : ℕ} (h : ∀ m : ℕ, a*m^5 ≤ Rk B m) :
    120*(a:ℚ)/p.d 0 ≤ p.val 5 := by
  have hc : Coeff (fun m => (a:ℤ)*m^5) 5 ((120*a:ℕ):ℤ) := by
    push_cast
    exact quintic_monomial a
  simpa using p.rank_bound hc (fun m => by unfold term; exact_mod_cast h m)
variable [Fintype σ] [Fintype ι] {φ : MvPolynomial σ K →ₐ[K] L}
theorem box_law (E : (Fin 3 ⊕ ι) ≃ σ)
    (hp : Function.Injective φ) {D m : ℕ} (A : ι → ℕ)
    (ha : ∀ i, 0 < A i) (hd : 2*m ≤ D) (hm : 0 < m) :
    VolumeLaw (Rk ((boxSpace E K D (2*m) A).map φ.toLinearMap))
      (Fintype.card σ) (m^2*(D-m)*∏ i, A i) := by
  have he : Fintype.card σ = 3 + Fintype.card ι := by
    rw [← Fintype.card_congr E,Fintype.card_sum,Fintype.card_fin]
  rw [he,show Rk ((boxSpace E K D (2*m) A).map φ.toLinearMap) = _ from
    funext fun q => (map_rank hp _ q).trans (boxSpace_rank E K hd A q)]
  exact VolumeLaw.box A ha hd hm
end Atlas71
end
end

/- AtlasOrdinary71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable {K L ι : Type*} [Field K] [CommRing L] [Algebra K L] [Fintype ι]
variable {V : ι → Submodule K L} {A B : Submodule K L}
open MvPolynomial Koala73.Geometry
variable {σ : Type*} [Finite σ]
local notation "R" => MvPolynomial σ K
variable {U : ι → Submodule K (MvPolynomial σ K)} {I J : Ideal (MvPolynomial σ K)}
variable {D E : Submodule K (MvPolynomial σ K)} {l r : List (Submodule K (MvPolynomial σ K))}
variable {n : ℕ}
def standard (σ K : Type*) [Field K] := restrictTotalDegree σ K 1
theorem standard_good (σ K : Type*) [Field K] [Finite σ] : Good (standard σ K) :=
  ⟨by simp [standard,mem_restrictTotalDegree],by unfold standard;infer_instance⟩
omit [Finite σ] in
theorem standard_monomial (d : σ →₀ ℕ) (a : K) (h : d.degree ≤ n) :
    monomial d a ∈ (standard σ K)^n := by
  have hu : (1:R) ∈ standard σ K := by simp [standard,mem_restrictTotalDegree]
  induction n generalizing d with
  | zero =>
    have he := (Finsupp.degree_eq_zero_iff d).mp (Nat.eq_zero_of_le_zero h)
    rw [he,monomial_zero',pow_zero]
    exact Submodule.mem_one.mpr ⟨a,rfl⟩
  | succ n ih =>
    by_cases hx : d = 0
    · rw [hx,monomial_zero']
      exact power_inc hu (Nat.zero_le _) (by change C a ∈ standard σ K ^ 0
                                             rw [pow_zero]
                                             exact Submodule.mem_one.mpr ⟨a,rfl⟩)
    obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr hx
    have hl : Finsupp.single i 1 ≤ d := Finsupp.single_le_iff.mpr
      (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
    have hg := congrArg Finsupp.degree (tsub_add_cancel_of_le hl)
    rw [map_add,Finsupp.degree_single] at hg
    have hp := ih (d-Finsupp.single i 1) (by omega)
    have hm := Submodule.mul_mem_mul hp
      (show MvPolynomial.X i ∈ standard σ K by simp [standard,mem_restrictTotalDegree])
    rw [pow_succ]
    simpa only [MvPolynomial.X,monomial_mul_monomial,mul_one,tsub_add_cancel_of_le hl] using hm
omit [Finite σ] in
theorem standard_pow (σ K : Type*) [Field K] (n : ℕ) :
    (standard σ K)^n = restrictTotalDegree σ K n := by
  refine le_antisymm ?_ ?_
  · simpa using power_cap (A:=standard σ K) (n:=1) le_rfl n
  · intro p hp
    rw [mem_restrictTotalDegree] at hp
    rw [as_sum p]
    apply Submodule.sum_mem
    intro d hd
    exact standard_monomial _ _ ((le_totalDegree hd).trans hp)
theorem pure_moves (I : Ideal L) (B : Submodule K L) (n m : ℕ) :
    moves (List.replicate n B) (col I) (B^m) =
      diff^[n] (fun m : ℕ => col I (B^m)) m := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,moves_cons,← pow_succ,ih,ih,Function.iterate_succ_apply',diff]
variable [Infinite K]
theorem pure_symbol (I : Ideal R) (hD : Good D) (ha : Ample D) (hd : dim I ≤ n) :
    Coeff (fun m => col I (D^m)) n (symbol I (List.replicate n D)) := by
  let V : Unit → Submodule K R := fun _ => D
  have hv : Valid V := by
    refine ⟨fun _ => hD,?_⟩
    simpa [product,piece,V] using ha
  have he : ∀ A ∈ List.replicate n D, ∃ i, V i = A := by
    intro A hA
    exact ⟨(),(List.mem_replicate.mp hA).2.symm⟩
  obtain ⟨t,ht⟩ := High.uniform (symbol_fixed hv he (I:=I) (by simpa using hd))
  refine ⟨t,fun m hm => ?_⟩
  rw [← pure_moves]
  simpa [piece,V] using ht (fun _ => m) (fun _ => hm)
end Atlas71.Multi
end
end

/- AtlasAgreement71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable {K L ι : Type*} [Field K] [CommRing L] [Algebra K L] [Fintype ι]
variable {V : ι → Submodule K L} {A B : Submodule K L}
open MvPolynomial Koala73.Geometry
variable {σ : Type*} [Finite σ]
local notation "R" => MvPolynomial σ K
variable {U : ι → Submodule K (MvPolynomial σ K)} {I J : Ideal (MvPolynomial σ K)}
variable {D E : Submodule K (MvPolynomial σ K)} {l r : List (Submodule K (MvPolynomial σ K))}
variable {n : ℕ}
open Filter
theorem difference_coeff {P : Polynomial ℚ} (hd : P.natDegree ≤ n+1) :
    (Polynomial.backwardDifference 1 P).coeff n = (n+1:ℚ)*P.coeff (n+1) := by
  rcases hd.lt_or_eq with hl|he
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hl,mul_zero]
    by_cases hn : n = 0
    · rw [hn] at hl
      rw [Polynomial.eq_C_of_natDegree_eq_zero (show P.natDegree = 0 by omega),
        Polynomial.backwardDifference_C,Polynomial.coeff_zero]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt
      ((Polynomial.natDegree_backwardDifference_le _ _).trans_lt (by omega))
  · have h := Polynomial.coeff_backwardDifference_natDegree_sub_one 1 P
    rwa [Polynomial.leadingCoeff,he,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,one_mul] at h
theorem coeff_agree {f : ℕ → ℤ} {P : Polynomial ℚ} {v : ℤ} (hd : P.natDegree ≤ n)
    (he : ∀ᶠ m : ℕ in atTop, P.eval (m:ℚ) = (f m:ℚ)) (hc : Coeff f n v) :
    (v:ℚ) = n.factorial * P.coeff n := by
  induction n generalizing P f with
  | zero =>
    obtain ⟨t,ht⟩ := hc
    obtain ⟨m,hm,h⟩ := (he.and (eventually_ge_atTop t)).exists
    have hx : f m = v := ht _ h
    rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd),Polynomial.eval_C,hx] at hm
    simpa using hm.symm
  | succ n ih =>
    let Q := Polynomial.backwardDifference 1 P
    have hq : Q.natDegree ≤ n :=
      (Polynomial.natDegree_backwardDifference_le _ _).trans (by omega)
    have hd' : (Polynomial.taylor 1 Q).natDegree ≤ n := by rwa [Polynomial.natDegree_taylor]
    have he' : ∀ᶠ m : ℕ in atTop, (Polynomial.taylor 1 Q).eval (m:ℚ) = (diff f m:ℚ) := by
      obtain ⟨s,hs⟩ := eventually_atTop.mp he
      filter_upwards [eventually_ge_atTop s] with m hm
      rw [Polynomial.taylor_eval,Polynomial.eval_backwardDifference,add_sub_cancel_right,
        ← Nat.cast_succ,hs _ (by omega),hs m hm,diff,Int.cast_sub]
    have hv : Coeff (diff f) n v := by
      obtain ⟨k,hk⟩ := hc
      refine ⟨k,fun m hm => ?_⟩
      exact (Function.iterate_succ_apply diff n f) ▸ hk m hm
    rw [ih hd' he' hv,Polynomial.coeff_taylor_of_natDegree_le _ hq,
      show Q.coeff n = _ from difference_coeff hd,Nat.factorial_succ]
    push_cast
    ring
theorem standard_ample (σ K : Type*) [Field K] [Finite σ] :
    Ample (standard σ K) := ample_coords (standard_good _ _).1
      (fun i => by simp [standard,mem_restrictTotalDegree])
variable [Infinite K]
theorem ordinary (I : Ideal R) (hd : dim I ≤ n) :
    mixed I (List.replicate n (standard σ K)) = cost I n := by
  have h := pure_symbol I (standard_good σ K) (standard_ample σ K) hd
  apply coeff_agree hd _ h
  filter_upwards [eventually_eval_affineHilbertPolynomial I] with m hm
  rw [standard_pow,hm]
  unfold col
  rw [Int.cast_natCast]
  rfl
theorem ordinary_deg (I : Ideal R) : deg I (standard σ K) = affineDegree I :=
  (ordinary I le_rfl).trans (cost_at_dim I)
theorem replicate_mono (hl : ProperList l) (hd : dim I ≤ n + l.length)
    (hD : Good D) (hE : Good E) (hle : D ≤ E) :
    mixed I (List.replicate n D ++ l) ≤ mixed I (List.replicate n E ++ l) := by
  induction n generalizing l with
  | zero => simp
  | succ n ih =>
    have hh : ProperList (List.replicate n D ++ l) := by
      intro «X» h
      exact (List.mem_append.mp h).elim (ProperList.replicate hD n «X») (hl «X»)
    simp only [List.replicate_succ,List.cons_append]
    refine (mixed_mono hh (by simp;omega) hD hE hle).trans ?_
    have h' : ProperList (List.replicate n E ++ l) := by
      intro «X» h
      exact (List.mem_append.mp h).elim (ProperList.replicate hE n «X») (hl «X»)
    rw [mixed_perm (hh.cons hE) (by simp;omega) List.perm_middle.symm,
      mixed_perm (h'.cons hE) (by simp;omega) List.perm_middle.symm]
    exact ih (hl.cons hE) (by simp;omega)
theorem deg_mono (I : Ideal R) (hD : Good D) (hE : Good E) (hle : D ≤ E) :
    deg I D ≤ deg I E := by
  simpa only [deg,List.append_nil] using replicate_mono (l:=[]) (I:=I) (n:=dim I)
    (by simp [ProperList]) (by simp) hD hE hle
theorem deg_positive (hI : I ≠ ⊤) (hD : Good D) (ha : Ample D) : 0 < deg I D := by
  obtain ⟨m,hm⟩ := ha _ (standard_good σ K).2
  have h := deg_mono I (standard_good σ K) (hD.pow m) hm
  rw [ordinary_deg,deg_pow hD] at h
  by_contra! hh
  exact (not_le_of_gt (affineDegree_pos hI))
    (h.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hh))
theorem coeff_up {f : ℕ → ℤ} {v : ℤ} {a : ℕ} (h : Coeff f n v) (ha : n < a) :
    Coeff f a 0 := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le ha
  rw [hr]
  clear hr
  obtain ⟨k,hk⟩ := h
  refine ⟨k,?_⟩
  induction r with
  | zero =>
    intro m hm
    rw [Nat.add_zero,Function.iterate_succ_apply',diff,hk m hm,hk _ (by omega),sub_self]
  | succ r ih =>
    intro m hm
    rw [← Nat.add_assoc,Function.iterate_succ_apply',diff,ih m hm,ih _ (by omega),sub_self]
theorem pure_identify (hI : I ≠ ⊤) (hD : Good D) (ha : Ample D)
    {r : ℕ} (hr : 0 < r) (hc : Coeff (fun m => col I (D^m)) n r) :
    dim I = n ∧ deg I D = r := by
  rcases lt_trichotomy (dim I) n with hl|he|hg
  · have h := hc.unique (pure_symbol I hD ha hl.le)
    rw [symbol_drop (ProperList.replicate hD n) (by simpa using hl)] at h
    omega
  · refine ⟨he,?_⟩
    rw [deg,he,mixed,← hc.unique (pure_symbol I hD ha he.le),Int.cast_natCast]
  · have he := (pure_symbol I hD ha le_rfl).unique (coeff_up hc hg)
    have hp := deg_positive hI hD ha
    rw [deg,mixed,he,Int.cast_zero] at hp
    exact (lt_irrefl _ hp).elim
end Atlas71.Multi
end
end

/- IrisGeo -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry
open MvPolynomial (rename pderiv aeval)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
abbrev BaseField := FractionRing (Polynomial L)
abbrev p7000 : ℕ := 2130706433
abbrev Ω := AlgebraicClosure BaseField
abbrev R := MvPolynomial (Fin 5) Ω
abbrev System := Submodule Ω R
def physicalPoint (g : Decoders) (w z : K) : Fin 5 → BaseField :=
  let ι := algebraMap (Polynomial L) BaseField
  let U := liftPoly (g z)
  let s := ι (Polynomial.C (algebraMap K L (z-w)))
  ![ι U,ι U.derivative,ι (Polynomial.hasseDeriv 2 U),s,s^p7000]
def point (g : Decoders) (w z : K) : Fin 5 → Ω :=
  fun i => algebraMap BaseField Ω (physicalPoint g w z i)
def On (g : Decoders) (w : K) (P : Ideal R) (U : Finset K) : Prop :=
  ∀ z ∈ U, ∀ f ∈ P, aeval (point g w z) f = 0
def Packet (g : Decoders) (w : K) (U : Finset K) (h : ℕ) : Prop :=
  ∃ (r : I → K) (B V : Polynomial K) (F : Decoders) (a : ℕ),
    Chord r g U B V F a w ∧ (∀ z ∈ U, 178363 ≤ (marks r (g z)).card) ∧
    a+h = B.natDegree ∧ 250500000000000000 = U.card ∧
    Atlas71.Lift.HasLift g w U h (45478+h) (3*h)
theorem Packet.lift {g : Decoders} {w : K} {U : Finset K} {h : ℕ}
    (p : Packet g w U h) : Atlas71.Lift.HasLift g w U h (45478+h) (3*h) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hl⟩ := p
  exact hl
def slots : (Fin 3 ⊕ Fin 2) ≃ Fin 5 := finSumFinEquiv
abbrev Generic (d : ℕ) := FractionRing (MvPolynomial (Fin d) Ω)
def slotsT : (Fin 4 ⊕ Fin 1) ≃ Fin 5 := finSumFinEquiv
def slotsS : (Fin 4 ⊕ Fin 1) ≃ Fin 5 := slotsT.trans (Equiv.swap 3 4)
def «Y» : System := boxSpace slots Ω 88024 28896 ![0,0]
def S : System := boxSpace slots Ω 0 0 ![1,0]
def T : System := boxSpace slots Ω 0 0 ![0,1]
def jetIdeal (P : Ideal R) : Ideal (MvPolynomial (Fin 3) Ω) :=
  P.comap (rename (xSlot slots) : MvPolynomial (Fin 3) Ω →ₐ[Ω] R)
def seedIdeal (P : Ideal R) : Ideal (MvPolynomial (Fin 2) Ω) :=
  P.comap (rename (seedSlot slots) : MvPolynomial (Fin 2) Ω →ₐ[Ω] R)
def Nonconstant (P : Ideal R) (i : Fin 5) : Prop := ∀ a : Ω, MvPolynomial.X i - MvPolynomial.C a ∉ P
def OneLight (P : Ideal R) : Prop :=
  ∃ f ∈ P, pderiv 3 f ∉ P ∨ pderiv 4 f ∉ P
def TwoLight (P : Ideal R) : Prop :=
  ∃ f ∈ P, ∃ g ∈ P, pderiv 3 f*pderiv 4 g-pderiv 4 f*pderiv 3 g ∉ P
structure Parent (P : Ideal R) (axis : Bool) : Prop where
  prime : P.IsPrime
  size : dim P = 3
  seeds : seedIdeal P = ⊥
  value : Nonconstant P 0
  jets : dim (jetIdeal P) = if axis then 3 else 2
  light : if axis then TwoLight P else OneLight P
structure Surface (C : Ideal R) : Prop where
  prime : C.IsPrime
  size : dim C = 2
  seeds : seedIdeal C = ⊥
  value : Nonconstant C 0
  light : TwoLight C
structure Line (L : Ideal R) : Prop where
  prime : L.IsPrime
  size : dim L = 1
  value : Nonconstant L 0
  seed : Nonconstant L 3
  other : Nonconstant L 4
  light : TwoLight L
def degreeG (P : Ideal R) := mixed P [«Y»,S,T] / 88024
def degreeI (P : Ideal R) := mixed P [«Y»,«Y»,S] / 88024^2
def degreeJ (P : Ideal R) := mixed P [«Y»,«Y»,T] / 88024^2
def surfaceN (C : Ideal R) := mixed C [S,T]
def surfaceH (C : Ideal R) := mixed C [«Y»,S] / 88024
def surfaceJ (C : Ideal R) := mixed C [«Y»,T] / 88024
def lineN (L : Ideal R) := mixed L [S]
def lineR (L : Ideal R) := mixed L [T]
def lineH (L : Ideal R) := mixed L [«Y»] / 88024
end Iris71.Geo
end
end
end UnitSky006

section UnitSky007
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasGeneral71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable {K L ι : Type*} [Field K] [CommRing L] [Algebra K L] [Fintype ι]
variable {V : ι → Submodule K L} {A B : Submodule K L}
variable {W : Type*} [AddCommGroup W] [Module K W]
def General (K : Type*) [Field K] {W : Type*} [AddCommGroup W] [Module K W] (p : W → Prop) :=
  ∃ s : Set (Submodule K W), s.Finite ∧ (∀ t ∈ s, t ≠ ⊤) ∧ ∀ x, (∀ t ∈ s, x ∉ t) → p x
variable {p q : W → Prop}
theorem General.and (hp : General K p) (hq : General K q) : General K (fun x => p x ∧ q x) := by
  obtain ⟨s,hs,hu,h⟩ := hp
  obtain ⟨t,ht,hv,g⟩ := hq
  refine ⟨s∪t,hs.union ht,fun a ha => ha.elim (hu _) (hv _),fun x hx => ?_⟩
  exact ⟨h x (fun t ht => hx t (.inl ht)),g x (fun t ht => hx t (.inr ht))⟩
theorem General.imp (hp : General K p) (h : ∀ x, p x → q x) : General K q := by
  obtain ⟨s,hs,hu,g⟩ := hp
  exact ⟨s,hs,hu,fun x hx => h x (g x hx)⟩
theorem General.choose [Infinite K] (hp : General K p) : ∃ x, p x := by
  obtain ⟨s,hs,hu,g⟩ := hp
  have : Finite s := hs.to_subtype
  obtain ⟨x,hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun a : s => a.val) (fun a => hu _ a.property)
  exact ⟨x,g x (fun t ht => hx ⟨t,ht⟩)⟩
theorem General.avoid (U : Submodule K W) (hu : U ≠ ⊤) :
    General K (fun x => x ∉ U) :=
  ⟨{U},Set.finite_singleton _,by simpa,fun x hx => hx _ rfl⟩
section
variable {R M : Type*} [CommRing R] [IsNoetherianRing R] [Algebra K R]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
theorem general_avoid (ρ : W →ₗ[K] R) (h : ∀ m : M, (∀ b, ρ b • m = 0) → m = 0) :
    General K (fun b => ∀ m : M, ρ b • m = 0 → m = 0) := by
  let T := associatedPrimes R M
  have : Finite T := (associatedPrimes.finite R M).to_subtype
  let bad : T → Submodule K W := fun P => (P.val.restrictScalars K).comap ρ
  refine ⟨Set.range bad,Set.finite_range _,?_,?_⟩
  · rintro _ ⟨P,rfl⟩ hp
    obtain ⟨prime,x,hx⟩ := isAssociatedPrime_iff.mp P.property
    have hx0 : x = 0 := by
      apply h
      intro b
      have h1 : ρ b ∈ P.val := show b ∈ bad P by simp [hp]
      simpa [hx,Submodule.mem_colon_singleton] using h1
    exact prime.ne_top (by simp [hx,hx0])
  · intro b hb m hm
    by_contra hne
    have h1 : ρ b ∈ ⋃ P ∈ associatedPrimes R M, (P : Set R) := by
      rw [biUnion_associatedPrimes_eq_zero_divisors]
      exact ⟨m,hne,hm⟩
    obtain ⟨P,hP,h'⟩ := Set.mem_iUnion₂.mp h1
    exact hb _ ⟨⟨P,hP⟩,rfl⟩ h'
theorem general_sub (ρ : W →ₗ[K] R) (S : Submodule R M)
    (h : ∀ m : M, (∀ b, ρ b • m ∈ S) → m ∈ S) :
    General K (fun b => ∀ m : M, ρ b • m ∈ S → m ∈ S) := by
  have ht : ∀ m : M ⧸ S, (∀ b, ρ b • m = 0) → m = 0 := by
    intro m hm
    obtain ⟨f,rfl⟩ := S.mkQ_surjective m
    simp only [Submodule.mkQ_apply,← Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_eq_zero] at hm ⊢
    exact h f hm
  apply (general_avoid ρ ht).imp
  intro b reg m hm
  have h0 := reg (Submodule.Quotient.mk m)
  simpa only [Submodule.Quotient.mk_eq_zero] using
    h0 (by rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]; exact hm)
theorem general_inside {K R W M : Type*} [Field K]
    [CommRing R] [IsNoetherianRing R] [Algebra K R]
    [AddCommGroup W] [Module K W] [AddCommGroup M] [Module R M] [IsNoetherian R M]
    (ρ : W →ₗ[K] R) (T S : Submodule R M)
    (h : ∀ m ∈ T, (∀ b, ρ b • m ∈ S) → m ∈ S) :
    General K (fun b : W => ∀ m ∈ T, ρ b • m ∈ S → m ∈ S) := by
  let U := S.submoduleOf T
  have ht : ∀ m : T, (∀ b, ρ b • m ∈ U) → m ∈ U := fun m => h m.val m.property
  exact (general_sub ρ U ht).imp (fun _ reg m hm => reg ⟨m,hm⟩)
set_option backward.isDefEq.respectTransparency false in
theorem Family.general (S : Family V B) [∀ i, Module.Finite K (V i)] [Module.Finite K B] (i : ι) :
    General K (fun b : V i => ∃ n : ℕ, ∀ d : G ι, n ≤ d i → ∀ x ∈ sheet V B d,
      b.val*x ∈ S.sub (d+unitAt i) → x ∈ S.sub d) := by
  have := noetherian_rees V
  have := moduleM_finite V B
  have := isNoetherian_of_fg_of_noetherian (moduleM V B) (Submodule.FG.of_finite)
  obtain ⟨n,hc⟩ := S.saturation i
  let T := high V B i (n+1)
  have ht : ∀ m ∈ T, (∀ b, lin V i b • m ∈ S.lift) → m ∈ S.lift := by
    intro f hf h d
    by_cases hd : d i < n+1
    · have hz : f.val.coeff d ∈ tailSpace K L i (n+1) d := hf d
      simp [tailSpace,hd] at hz
      rw [hz]
      exact Submodule.zero_mem _
    apply hc d (by omega) _ (sheet_coeff f d)
    intro b hb
    have H : (lin V i ⟨b,hb⟩ • f).val.coeff (unitAt i+d) ∈ S.sub (unitAt i+d) :=
      h ⟨b,hb⟩ (unitAt i+d)
    rw [lin_at,mul_comm,add_comm] at H
    exact H
  apply (general_inside (M:=↥(moduleM V B)) (lin V i) T S.lift ht).imp
  intro b reg
  refine ⟨n+1,?_⟩
  intro d hd x hx hbx
  let f : moduleM V B := ⟨single d x,sheet_mem hx⟩
  have hf : f ∈ T := by
    apply single_system (U:=tailSpace K L i (n+1))
    simp [tailSpace,not_lt_of_ge hd]
  have h0 : lin V i b • f ∈ S.lift := by
    change ∀ u, (single (unitAt i) b.val * single d x : RingM ι L).coeff u ∈ S.sub u
    rw [single_mul_single]
    apply single_system
    rwa [add_comm]
  have h1 := reg f hf h0
  have h2 : (single d x : RingM ι L).coeff d ∈ S.sub d := h1 d
  rwa [coeff_single,Finsupp.single_eq_same] at h2
end
end Atlas71.Multi
end
end

/- AtlasPencil71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable {K L ι : Type*} [Field K] [CommRing L] [Algebra K L] [Fintype ι]
variable {V : ι → Submodule K L} {A B : Submodule K L}
variable {I J H : Ideal L} {x y b : L} {i j m n : ℕ}
def pencil (A B : Submodule K L) (t : Bool) := if t then B else A
def pair (i j : ℕ) (t : Bool) := if t then j else i
def cell (A B : Submodule K L) (i j : ℕ) := A^i * B^j
instance (A B : Submodule K L) [hA : Module.Finite K A] [hB : Module.Finite K B] (t : Bool) :
    Module.Finite K (pencil A B t) := by cases t; exact hA; exact hB
instance (A B : Submodule K L) [hA : Module.Finite K A] [hB : Module.Finite K B] (i j : ℕ) :
    Module.Finite K (cell A B i j) := by
  exact Module.Finite.iff_fg.mpr (((Module.Finite.iff_fg.mp hA).pow i).mul
    ((Module.Finite.iff_fg.mp hB).pow j))
theorem piece_pair (A B : Submodule K L) (d : G Bool) :
    piece (pencil A B) d = cell A B (d false) (d true) := by
  simp [piece,pencil,cell,mul_comm]
theorem cell_inc (ha : 1 ∈ A) (h : i ≤ n) : cell A B i j ≤ cell A B n j := by
  apply Submodule.mul_le.mpr
  exact fun _ hx _ hy => Submodule.mul_mem_mul (power_inc ha h hx) hy
theorem cell_mul_left (hx : x ∈ A^n) (hy : y ∈ cell A B i j) :
    x*y ∈ cell A B (n+i) j := by
  rw [cell,pow_add,mul_assoc]
  exact Submodule.mul_mem_mul hx hy
theorem cell_mul_right (hx : x ∈ B) (hy : y ∈ cell A B i j) :
    x*y ∈ cell A B i (j+1) := by
  rw [cell,pow_succ,← mul_assoc,mul_comm x]
  exact Submodule.mul_mem_mul hy hx
theorem sheet_pair (A B : Submodule K L) (d : G Bool) :
    sheet (pencil A B) A d = cell A B (d false+1) (d true) := by
  rw [sheet,piece_pair,cell,cell,pow_succ,mul_right_comm]
def hull (B : Submodule K L) := Ideal.span (B : Set L)
theorem hull_prod (A B : Submodule K L) : hull (A*B) = hull A * hull B := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    change A*B ≤ (hull A * hull B).restrictScalars K
    exact Submodule.mul_le.mpr fun _ hx _ hy =>
      Ideal.mul_mem_mul (Ideal.subset_span hx) (Ideal.subset_span hy)
  · rw [hull,hull,Ideal.span_mul_span]
    apply Ideal.span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact Ideal.subset_span (Submodule.mul_mem_mul hx hy : x*y ∈ A*B)
theorem hull_pow (B : Submodule K L) (j : ℕ) : hull (B^j) = hull B ^ j := by
  induction j with
  | zero =>
    rw [pow_zero,pow_zero,Ideal.one_eq_top,Ideal.eq_top_iff_one]
    exact Ideal.subset_span (Submodule.one_le.mp (le_refl (1:Submodule K L)))
  | succ j ih => rw [pow_succ,pow_succ,hull_prod,ih]
theorem cell_mem (hx : x ∈ cell A B i j) : x ∈ hull B ^ j := by
  have hs : x ∈ hull (A^i * B^j) := Ideal.subset_span hx
  rw [hull_prod,hull_pow B] at hs
  exact Ideal.mul_le_right hs
theorem Ample.elem (ha : Ample A) (x : L) : ∃ i : ℕ, x ∈ A^i := by
  obtain ⟨i,hi⟩ := ha (Submodule.span K {x}) (Module.Finite.iff_fg.mpr ⟨{x},by simp⟩)
  exact ⟨i,hi (Submodule.subset_span rfl)⟩
theorem cell_all (ha : Ample A) (hu : 1 ∈ A) (hx : x ∈ hull B ^ j) :
    ∃ i : ℕ, x ∈ cell A B i j := by
  rw [← hull_pow] at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact ⟨0,by rw [cell,pow_zero,one_mul];exact hx⟩
  | zero => exact ⟨0,Submodule.zero_mem _⟩
  | add x y _ _ h g =>
    obtain ⟨i,hi⟩ := h
    obtain ⟨k,hk⟩ := g
    exact ⟨max i k,Submodule.add_mem _ (cell_inc hu (le_max_left _ _) hi)
      (cell_inc hu (le_max_right _ _) hk)⟩
  | smul a x _ h =>
    obtain ⟨i,hi⟩ := h
    obtain ⟨k,hk⟩ := ha.elem a
    exact ⟨k+i,cell_mul_left hk hi⟩
end Atlas71.Multi
end
end

/- AtlasSuperficial71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable {K L ι : Type*} [Field K] [CommRing L] [Algebra K L] [Fintype ι]
variable {V : ι → Submodule K L} {A B : Submodule K L}
variable {I J H : Ideal L} {x y b : L} {i j m n : ℕ}
def NZ (I : Ideal L) (b : L) := ∀ x, b*x ∈ I → x ∈ I
theorem NZ.colon (hb : NZ I b) : I.colon {b} = I := by
  refine le_antisymm (fun x hx => hb x ?_) Ideal.le_colon
  rw [mul_comm]
  exact Submodule.mem_colon_singleton.mp hx
theorem NZ.pow (hb : NZ I b) (n : ℕ) : NZ I (b^n) := by
  induction n with
  | zero => intro x hx;simpa using hx
  | succ n ih =>
    intro x hx
    rw [pow_succ',mul_assoc] at hx
    exact ih _ (hb _ hx)
theorem general_NZ [IsNoetherianRing L] (h : ∃ b ∈ B, NZ I b) :
    General K (fun b : B => NZ I b.val) := by
  obtain ⟨x,hx,h⟩ := h
  exact general_sub B.subtype I (fun m hm => h _ (hm ⟨x,hx⟩))
def adic (A B : Submodule K L) (I : Ideal L) : Family (pencil A B) 1 where
  sub := fun d => sheet (pencil A B) 1 d ⊓ (I ⊔ hull B ^ (d true + 1)).restrictScalars K
  le := fun _ => inf_le_left
  mul := by
    intro d e x y hx hy
    refine ⟨sheet_mul hx hy.1,?_⟩
    have hh : y ∈ I ⊔ hull B ^ (e true + 1) := hy.2
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hh
    rw [mul_add]
    apply Submodule.add_mem_sup (Ideal.mul_mem_left I x hu)
    rw [piece_pair] at hx
    rw [Pi.add_apply,add_assoc,pow_add]
    exact Ideal.mul_mem_mul (cell_mem hx) hv
def border (A B : Submodule K L) (I : Ideal L) : Family (pencil A B) A where
  sub := fun d => sheet (pencil A B) A d ⊓ (I.restrictScalars K ⊔ piece (pencil A B) d)
  le := fun _ => inf_le_left
  mul := by
    intro d e x y hx hy
    refine ⟨sheet_mul hx hy.1,?_⟩
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hy.2
    rw [mul_add]
    exact Submodule.add_mem_sup (Ideal.mul_mem_left I x hu) (cell_mul hx hv)
def TailAdic (I H : Ideal L) (b : L) :=
  ∃ n : ℕ, ∀ j ≥ n, ∀ x ∈ H ^ j, b*x ∈ I ⊔ H ^ (j+2) → x ∈ I ⊔ H ^ (j+1)
def TailBorder (A B : Submodule K L) (I : Ideal L) (b : L) :=
  ∃ n : ℕ, ∀ j ≥ n, ∀ i : ℕ, ∀ x ∈ cell A B (i+1) j,
    b*x ∈ I.restrictScalars K ⊔ cell A B i (j+1) → x ∈ I.restrictScalars K ⊔ cell A B i j
theorem pair_succ (i j : ℕ) : pair i j + unitAt true = pair i (j+1) := by
  funext t;cases t <;> simp [pair,unitAt]
variable [Module.Finite K A] [Module.Finite K B]
theorem general_adic (I : Ideal L) (ha : Ample A) (hu : 1 ∈ A) :
    General K (fun b : B => TailAdic I (hull B) b.val) := by
  have := (Good.one (K:=K) (L:=L)).2
  apply ((adic A B I).general true).imp
  rintro b ⟨n,hn⟩
  refine ⟨n,?_⟩
  intro j hj x hx hb
  obtain ⟨i,hi⟩ := cell_all ha hu hx
  have hm : x ∈ sheet (pencil A B) 1 (pair i j) := by
    rw [sheet,mul_one,piece_pair];exact hi
  have hc : b.val*x ∈ (adic A B I).sub (pair i j + unitAt true) := by
    rw [pair_succ]
    constructor
    · rw [sheet,mul_one,piece_pair]
      exact cell_mul_right (A:=A) (B:=B) (i:=i) (j:=j) b.property hi
    · change b.val*x ∈ I ⊔ hull B ^ (j+1+1)
      exact hb
  exact (hn (pair i j) hj x hm hc).2
theorem general_border (I : Ideal L) (A B : Submodule K L)
    [Module.Finite K A] [Module.Finite K B] :
    General K (fun b : B => TailBorder A B I b.val) := by
  apply ((border A B I).general true).imp
  rintro b ⟨n,hn⟩
  refine ⟨n,?_⟩
  intro j hj i x hx hb
  have hm : x ∈ sheet (pencil A B) A (pair i j) := by rw [sheet_pair];exact hx
  have hc : b.val*x ∈ (border A B I).sub (pair i j + unitAt true) := by
    rw [pair_succ]
    constructor
    · rw [sheet_pair]
      exact cell_mul_right (A:=A) (B:=B) (i:=i+1) (j:=j) b.property hx
    · rw [piece_pair]
      exact hb
  have hh := (hn (pair i j) hj x hm hc).2
  rw [piece_pair] at hh
  exact hh
end Atlas71.Multi
end
end

/- AtlasAdic71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable {K L ι : Type*} [Field K] [CommRing L] [Algebra K L] [Fintype ι]
variable {V : ι → Submodule K L} {A B : Submodule K L}
variable {I J H : Ideal L} {x y b : L} {i j m n : ℕ}
theorem NZ.artin [IsNoetherianRing L] (hb : NZ I b) (H : Ideal L) :
    ∃ c : ℕ, ∀ m ≥ c, ∀ x, b*x ∈ I ⊔ H^m → x ∈ I ⊔ H^(m-c) := by
  let J := I ⊔ Ideal.span {b}
  obtain ⟨c,hc⟩ := Ideal.exists_pow_inf_eq_pow_smul H J
  refine ⟨c,?_⟩
  intro m hm x hx
  obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp hx
  have h₁ : v ∈ J := by
    rw [show v = b*x-u by rw [← he,add_sub_cancel_left]]
    exact J.sub_mem (Ideal.mem_sup_right (Ideal.mem_span_singleton'.mpr ⟨x,mul_comm _ _⟩))
      (Ideal.mem_sup_left hu)
  have h₂ : v ∈ H^m ⊓ J := ⟨hv,h₁⟩
  have hc' := hc m hm
  simp only [Ideal.smul_eq_mul,Ideal.mul_top] at hc'
  rw [hc'] at h₂
  have h₃ : v ∈ H^(m-c)*J := by
    apply (Ideal.mul_le (I:=H^(m-c)) (J:=H^c ⊓ J)).mpr
      (fun a ha y hy => Ideal.mul_mem_mul ha hy.2)
    exact h₂
  rw [show J = I ⊔ Ideal.span {b} from rfl,Ideal.mul_sup] at h₃
  obtain ⟨w,hw,t,ht,rfl⟩ := Submodule.mem_sup.mp h₃
  obtain ⟨y,hy,rfl⟩ := Ideal.mem_mul_span_singleton.mp ht
  have h₄ : b*(x-y) ∈ I := by
    rw [mul_sub,← he,← add_assoc,mul_comm y b,add_sub_cancel_right]
    exact I.add_mem hu (Ideal.mul_le_right hw)
  simpa only [sub_add_cancel] using Submodule.add_mem_sup (hb _ h₄) hy
theorem NZ.lift_adic [IsNoetherianRing L] (hb : NZ I b) (h : TailAdic I H b) :
    ∃ n : ℕ, ∀ j ≥ n, ∀ x, b*x ∈ I ⊔ H^(j+1) → x ∈ I ⊔ H^j := by
  obtain ⟨c,hc⟩ := hb.artin H
  obtain ⟨n,hn⟩ := h
  refine ⟨n+c,?_⟩
  intro j hj x hx
  have h₀ := hc (j+1) (by omega) x hx
  suffices ∀ k, n ≤ k → k ≤ j → x ∈ I ⊔ H^k → x ∈ I ⊔ H^j from
    this n le_rfl (by omega) ((sup_le_sup_left (Ideal.pow_le_pow_right (by omega : n ≤ j+1-c)) I) h₀)
  intro k hk hkj
  induction hkj using Nat.decreasingInduction with
  | self => exact id
  | of_succ k hkj ih =>
    intro hh
    apply ih (by omega)
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hh
    have h₁ : b*v ∈ I ⊔ H^(k+2) := by
      rw [mul_add] at hx
      rw [show b*v = (b*u+b*v) - b*u by rw [add_sub_cancel_left]]
      exact Submodule.sub_mem _ ((sup_le_sup_left (Ideal.pow_le_pow_right (by omega : k+2 ≤ j+1)) I) hx)
        (Ideal.mem_sup_left (I.mul_mem_left _ hu))
    exact Submodule.add_mem _ (Ideal.mem_sup_left hu) (hn k hk v hv h₁)
def Filtered (A B : Submodule K L) (I : Ideal L) (b : L) :=
  ∃ n : ℕ, ∀ j ≥ n, ∀ i : ℕ, ∀ x, b*x ∈ I.restrictScalars K ⊔ cell A B i (j+1) →
    x ∈ I.restrictScalars K ⊔ cell A B i j
theorem NZ.filtered [IsNoetherianRing L] (ha : Ample A) (hu : 1 ∈ A)
    (hb : NZ I b) (h : TailAdic I (hull B) b) (ht : TailBorder A B I b) : Filtered A B I b := by
  obtain ⟨n,hn⟩ := hb.lift_adic h
  obtain ⟨r,hr⟩ := ht
  refine ⟨max n r,?_⟩
  intro j hj i x hx
  have h₀ : b*x ∈ I ⊔ hull B ^ (j+1) := by
    obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp hx
    exact Submodule.mem_sup.mpr ⟨u,hu,v,cell_mem hv,he⟩
  obtain ⟨u,hui,v,hv,rfl⟩ := Submodule.mem_sup.mp (hn j (by omega) x h₀)
  obtain ⟨k,hk⟩ := cell_all ha hu hv
  have hh : u+v ∈ I.restrictScalars K ⊔ cell A B (max i k) j :=
    Submodule.add_mem_sup hui (cell_inc hu (le_max_right _ _) hk)
  generalize he : max i k = m at hh
  have hle : i ≤ m := by omega
  clear he hk hv
  induction m,hle using Nat.le_induction with
  | base => exact hh
  | succ k hk ih =>
    apply ih
    obtain ⟨z,hz,w,hw,he⟩ := Submodule.mem_sup.mp hh
    rw [← he] at hx ⊢
    rw [mul_add] at hx
    have ht' : b*w ∈ I.restrictScalars K ⊔ cell A B k (j+1) := by
      rw [show b*w = (b*z+b*w) - b*z by rw [add_sub_cancel_left]]
      exact Submodule.sub_mem _ ((sup_le_sup_left (cell_inc hu hk) (I.restrictScalars K)) hx)
        (Submodule.mem_sup_left (I.mul_mem_left _ hz))
    exact Submodule.add_mem _ (Submodule.mem_sup_left hz) (hr j (by omega) k w hw ht')
theorem general_filtered [IsNoetherianRing L] (ha : Ample A) (hA : Good A)
    [Module.Finite K B] (h : ∃ b ∈ B, NZ I b) :
    General K (fun b : B => NZ I b.val ∧ Filtered A B I b.val) := by
  have := hA.2
  apply ((general_NZ h).and ((general_adic (B:=B) I ha hA.1).and (general_border I A B))).imp
  exact fun _ hh => ⟨hh.1,hh.1.filtered ha hA.1 hh.2.1 hh.2.2⟩
end Atlas71.Multi
end
end

/- AtlasResidualRank71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable {K L ι : Type*} [Field K] [CommRing L] [Algebra K L] [Fintype ι]
variable {V : ι → Submodule K L} {A B : Submodule K L}
variable {I J H : Ideal L} {x y b : L} {i j m n : ℕ}
theorem col_inj [Module.Finite K A] [Module.Finite K B]
    (hb : NZ I b) (h : ∀ x ∈ A, b*x ∈ B) :
    col I A ≤ col I B := by
  let C := B ⊓ I.restrictScalars K
  let f := LinearMap.mulLeft K b
  have he : A ⊓ C.comap f = A ⊓ I.restrictScalars K := by
    ext x
    exact ⟨fun hh => ⟨hh.1,hb x hh.2.2⟩,fun hh => ⟨hh.1,h _ hh.1,I.mul_mem_left _ hh.2⟩⟩
  have h0 := add_rank A _ C f he
  have h1 : C ⊔ A.map f ≤ B := sup_le inf_le_left (by rintro _ ⟨x,hx,rfl⟩;exact h _ hx)
  have h2 := Submodule.finrank_mono h1
  rw [col_eq,col_eq]
  unfold C at *
  omega
theorem col_diff [Module.Finite K A] [Module.Finite K B] (hb : NZ I b)
    (h : ∀ x ∈ A, b*x ∈ B) (hn : ∀ x, b*x ∈ I.restrictScalars K ⊔ B →
      x ∈ I.restrictScalars K ⊔ A) :
    col (I ⊔ Ideal.span {b}) B = col I B - col I A := by
  let C := B ⊓ I.restrictScalars K
  let f := LinearMap.mulLeft K b
  have he : A ⊓ C.comap f = A ⊓ I.restrictScalars K := by
    ext x
    exact ⟨fun hh => ⟨hh.1,hb x hh.2.2⟩,fun hh => ⟨hh.1,h _ hh.1,I.mul_mem_left _ hh.2⟩⟩
  have hq : B ⊓ (I ⊔ Ideal.span {b}).restrictScalars K = C ⊔ A.map f := by
    refine le_antisymm ?_ (sup_le (fun x hx => ⟨hx.1,Ideal.mem_sup_left hx.2⟩) ?_)
    · intro x hx
      have ht : x ∈ I ⊔ Ideal.span {b} := hx.2
      obtain ⟨u,hu,v,hv,eq⟩ := Submodule.mem_sup.mp ht
      obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton'.mp hv
      rw [mul_comm] at eq
      have hy : b*y ∈ I.restrictScalars K ⊔ B :=
        Submodule.mem_sup.mpr ⟨-u,I.neg_mem hu,x,hx.1,by rw [← eq,neg_add_cancel_left]⟩
      obtain ⟨w,hw,z,hz,rfl⟩ := Submodule.mem_sup.mp (hn y hy)
      rw [mul_add,← add_assoc] at eq
      refine Submodule.mem_sup.mpr ⟨u+b*w,⟨?_,I.add_mem hu (I.mul_mem_left _ hw)⟩,b*z,⟨z,hz,rfl⟩,eq⟩
      rw [show u+b*w = x-b*z by rw [← eq,add_sub_cancel_right]]
      exact B.sub_mem hx.1 (h _ hz)
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨h _ hx,Ideal.mem_sup_right (Ideal.mem_span_singleton'.mpr ⟨x,mul_comm x b⟩)⟩
  have h0 := add_rank A _ C f he
  rw [col_eq,hq,h0,col_eq,col_eq]
  unfold C
  omega
def RankStep (A B : Submodule K L) (I J : Ideal L) :=
  ∃ n : ℕ, ∀ j ≥ n, ∀ i, col J (cell A B i (j+1)) =
    col I (cell A B i (j+1)) - col I (cell A B i j)
theorem Filtered.rank [Module.Finite K A] [Module.Finite K B]
    (h : Filtered A B I b) (hb : NZ I b) (hm : b ∈ B) :
    RankStep A B I (I ⊔ Ideal.span {b}) := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n,fun j hj i => col_diff hb (fun _ hx => cell_mul_right hm hx) (hn j hj i)⟩
end Atlas71.Multi
end
end

/- AtlasSaturation71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable {K L ι : Type*} [Field K] [CommRing L] [Algebra K L] [Fintype ι]
variable {V : ι → Submodule K L} {A B : Submodule K L}
variable {I J H : Ideal L} {x y b : L} {i j m n : ℕ}
def satChain (J : Ideal L) (b : L) : ℕ →o Ideal L where
  toFun := fun n => J.colon {b^n}
  monotone' := by
    rintro n m h x hx
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    change x ∈ J.colon {b^(n+k)}
    rw [pow_add]
    apply Submodule.mem_colon_singleton.mpr
    change x*(b^n*b^k) ∈ J
    rw [← mul_assoc]
    exact J.mul_mem_right _ (Submodule.mem_colon_singleton.mp hx : x*b^n ∈ J)
theorem sat_nz [IsNoetherianRing L] (J : Ideal L) (b : L) :
    ∃ n : ℕ, NZ (J.colon {b^n}) b := by
  obtain ⟨n,hn⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian L L) (satChain J b)
  refine ⟨n,?_⟩
  intro x hx
  change x ∈ satChain J b n
  rw [hn (n+1) (by omega)]
  change x ∈ J.colon {b^(n+1)}
  apply Submodule.mem_colon_singleton.mpr
  change x*b^(n+1) ∈ J
  rw [pow_succ',← mul_assoc,mul_comm x]
  exact Submodule.mem_colon_singleton.mp hx
def HighAgree (A B : Submodule K L) (J I : Ideal L) : Prop :=
  ∃ n : ℕ, ∀ j ≥ n, ∀ i, ∀ x ∈ cell A B i j, x ∈ I → x ∈ J
theorem HighAgree.col_eqn (h : HighAgree A B J I) (hj : J ≤ I)
    [Module.Finite K A] [Module.Finite K B] :
    ∃ n : ℕ, ∀ j ≥ n, ∀ i, col I (cell A B i j) = col J (cell A B i j) := by
  obtain ⟨n,hn⟩ := h
  refine ⟨n,?_⟩
  intro j h i
  have he : cell A B i j ⊓ I.restrictScalars K = cell A B i j ⊓ J.restrictScalars K := by
    ext x
    exact ⟨fun hx => ⟨hx.1,hn j h i _ hx.1 hx.2⟩,fun hx => ⟨hx.1,hj hx.2⟩⟩
  rw [col_eq,col_eq,he]
theorem HighAgree.avoid (h : HighAgree A B J I) (ha : Ample A)
    (hJ : J ≤ H) (hp : H.IsPrime) (hb : b ∈ B) (hn : b ∉ H) : I ≤ H := by
  obtain ⟨n,hr⟩ := h
  intro x hx
  obtain ⟨i,hi⟩ := ha.elem x
  have h₀ := hJ (hr n le_rfl i _ (Submodule.mul_mem_mul hi (B.pow_mem_pow hb n))
    (I.mul_mem_right _ hx))
  exact (hp.mem_or_mem h₀).resolve_right (fun h => hn (hp.mem_of_pow_mem n h))
theorem saturation [Infinite K] [IsNoetherianRing L] (J : Ideal L) (A B : Submodule K L)
    [Module.Finite K A] [Module.Finite K B] :
    ∃ b ∈ B, ∃ n : ℕ, NZ (J.colon {b^n}) b ∧ HighAgree A B J (J.colon {b^n}) := by
  have := (Good.one (K:=K) (L:=L)).2
  obtain ⟨b,hb,r,hr⟩ := (kernel (pencil A B) 1 J).regular true
  have hb' : b ∈ B := hb
  obtain ⟨n,hn⟩ := sat_nz J b
  refine ⟨b,hb',n,hn,r,?_⟩
  intro j hj i x hx hh
  have hm : x*b^n ∈ J := Submodule.mem_colon_singleton.mp hh
  clear hh hn
  induction n generalizing x j with
  | zero => simpa using hm
  | succ n ih =>
    have hc : b*x ∈ cell A B i (j+1) := cell_mul_right hb' hx
    have ht := ih (j+1) (by omega : r ≤ j+1) (b*x) hc (by
      rw [pow_succ',← mul_assoc,mul_comm x] at hm
      exact hm)
    have h₁ : x ∈ sheet (pencil A B) 1 (pair i j) := by
      rw [sheet,mul_one,piece_pair];exact hx
    have h₂ : b*x ∈ (kernel (pencil A B) 1 J).sub (pair i j + unitAt true) := by
      rw [pair_succ]
      refine ⟨?_,ht⟩
      rw [sheet,mul_one,piece_pair];exact hc
    exact (hr (pair i j) hj x h₁ h₂).2
end Atlas71.Multi
end
end

/- AtlasRegularCut71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable {K L ι : Type*} [Field K] [CommRing L] [Algebra K L] [Fintype ι]
variable {V : ι → Submodule K L} {A B : Submodule K L}
open MvPolynomial Koala73.Geometry
variable {σ : Type*} [Finite σ]
local notation "R" => MvPolynomial σ K
variable {U : ι → Submodule K (MvPolynomial σ K)} {I J : Ideal (MvPolynomial σ K)}
variable {D E : Submodule K (MvPolynomial σ K)} {l r : List (Submodule K (MvPolynomial σ K))}
variable {n : ℕ}
variable [Infinite K] {g : MvPolynomial σ K}
theorem NZ.dim_lt (hg : NZ I g) (hi : I ≤ J) (h : g ∈ J) (hp : J ≠ ⊤) : dim J < dim I := by
  let A := standard σ K
  let P := I ⊔ Ideal.span {g}
  have hj : P ≤ J := sup_le hi (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h))
  have hd := dim_anti (show I ≤ P from le_sup_left)
  suffices dim P < dim I from (dim_anti hj).trans_lt this
  by_contra! hh
  have hD : Good A := standard_good σ K
  have hs := symbol_split (ProperList.replicate hD (dim P)) (I:=I) (by simpa using hh) g
  rw [hg.colon] at hs
  have h₀ : symbol P (List.replicate (dim P) A) ≤ 0 := by unfold P at *;omega
  have hu := deg_positive (ne_top_of_le_ne_top hp hj) hD (standard_ample σ K)
  unfold deg mixed at hu
  exact (not_le_of_gt hu) (by exact_mod_cast h₀)
theorem NZ.cut_dim (hg : NZ I g) (hd : dim I ≤ n+1) : dim (I ⊔ Ideal.span {g}) ≤ n := by
  by_cases he : I ⊔ Ideal.span {g} = ⊤
  · rw [he];simp [dim]
  · have h := hg.dim_lt le_sup_left (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)) he
    omega
theorem NZ.symbol_cut (hl : ProperList l) (hd : dim I ≤ l.length+1)
    (hD : Good D) (hn : NZ I g) (hg : g ∈ D) :
    symbol (I ⊔ Ideal.span {g}) l ≤ symbol I (D::l) := by
  have hv := canon_valid (hl.cons hD)
  have he : ∀ A ∈ D::l, ∃ i, canon (D::l) i = A := fun _ h => canon_mem h
  have hf : ∀ A ∈ l, ∃ i, canon (D::l) i = A := fun A h => he A (by simp [h])
  let J := I ⊔ Ideal.span {g}
  have hj : I ≤ J := le_sup_left
  have h₀ := gap_moves hv hf hD hj (Ideal.mem_sup_right (Ideal.mem_span_singleton_self g)) hg
  have hh : dim J ≤ l.length := hn.cut_dim hd
  have h₁ := eval_symbol hv hf hh hD
  have h₂ := symbol_fixed hv he (I:=I) hd
  obtain ⟨d,ha,hb,hc⟩ := (h₀.both (h₁.both h₂)).use
  rw [hn.colon,hb] at ha
  rw [moves_cons] at hc
  rw [← hc]
  exact le_sub_iff_add_le.mpr ha
theorem NZ.mixed_cut (hn : NZ I g) (hl : ProperList l) (hd : dim I ≤ l.length+1)
    (hD : Good D) (hg : g ∈ D) : mixed (I ⊔ Ideal.span {g}) l ≤ mixed I (D::l) := by
  simp only [mixed]
  exact_mod_cast hn.symbol_cut hl hd hD hg
theorem NZ.mass_zero (hn : NZ I g) (T : JetTest σ K) (hg : g ∈ T.center)
    (hi : dim I ≤ n) (ht : n ≤ dim T.center) : T.mass n I = 0 :=
  T.away (fun he => not_le_of_gt (hn.dim_lt he hg T.prime.ne_top) (hi.trans ht))
end Atlas71.Multi
end
end

/- AtlasOrbit71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable {K L ι : Type*} [Field K] [CommRing L] [Algebra K L] [Fintype ι]
variable {V : ι → Submodule K L} {A B : Submodule K L}
open MvPolynomial Koala73.Geometry
variable {σ : Type*} [Finite σ]
local notation "R" => MvPolynomial σ K
variable {U : ι → Submodule K (MvPolynomial σ K)} {I J : Ideal (MvPolynomial σ K)}
variable {D E : Submodule K (MvPolynomial σ K)} {l r : List (Submodule K (MvPolynomial σ K))}
variable {n : ℕ}
variable [Infinite K] {g : MvPolynomial σ K}
structure OrbitStep (A B : Submodule K R) (I J : Ideal R) (n : ℕ) (S : List (Ideal R)) : Prop where
  dim_le : dim J ≤ n
  free : ∃ z ∈ B, NZ J z
  mono : I ≤ J
  rank : RankStep A B I J
  has : ∀ P ∈ S, P.IsPrime ∧ I ≤ P ∧ hull B ≤ P ∧ dim P = n
  globals : ∀ l : List (Submodule K R), ProperList l → l.length = n →
    ∀ D : Submodule K R, Good D → B ≤ D →
    (S.map (fun P => mixed P l)).sum + mixed J l ≤ mixed I (D::l)
  germs : ∀ (T : JetTest σ K) (t : ℕ), (∀ b ∈ B, T.order b t) →
    t * T.mass (n+1) I ≤ (S.map (T.mass n)).sum + T.mass n J
theorem orbit_step (hD : Good D) (ha : Ample D) [Module.Finite K E]
    (hd : dim I ≤ n+1) (hf : ∃ z ∈ E, NZ I z) :
    ∃ J S, OrbitStep D E I J n S := by
  have := hD.2
  obtain ⟨⟨b,hb⟩,hn,ht⟩ := (general_filtered ha hD hf).choose
  let P := I ⊔ Ideal.span {b}
  have hp : dim P ≤ n := hn.cut_dim hd
  obtain ⟨z,hz,m,hnz,hq⟩ := saturation P D E
  let J := P.colon {z^m}
  have hpj : P ≤ J := Ideal.le_colon
  have hj := (dim_anti hpj).trans hp
  let Q := P ⊔ Ideal.span {z^m}
  have hpq : P ≤ Q := le_sup_left
  obtain ⟨S,hS⟩ := weighted_cycle Q ((dim_anti hpq).trans hp)
  refine ⟨J,S,hj,⟨z,hz,hnz⟩,le_trans le_sup_left hpj,?_,?_,?_,?_⟩
  · obtain ⟨u,hu⟩ := ht.rank hn hb
    obtain ⟨v,hv⟩ := hq.col_eqn hpj
    refine ⟨u+v,fun j h i => ?_⟩
    rw [hv (j+1) (by omega),hu j (by omega)]
  · intro L hL
    obtain ⟨prime,hle,he⟩ := hS.has L hL
    have hl := hpq.trans hle
    refine ⟨prime,le_trans le_sup_left hl,Ideal.span_le.mpr ?_,he⟩
    intro x hx
    by_contra h
    have h₁ := hq.avoid ha hl prime hx h
    have h₂ : z^m ∈ L := hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    have h₃ := (hnz.pow m).dim_lt h₁ h₂ prime.ne_top
    exact (not_lt.mpr (hj.trans he.ge)) h₃
  · intro l hl he A hA hle
    rw [mixed_list,mixed,mixed,← Int.cast_add]
    apply Int.cast_le.mpr
    exact (add_le_add_left (hS.budget l hl he) _).trans
      ((symbol_split hl (I:=P) (by omega) (z^m)).trans
        (hn.symbol_cut hl (by omega) hA (hle hb)))
  · intro T t ho
    exact (T.cut_mass (ho b hb) hd hp).trans
      ((T.split_mass (z^m) hp).trans (add_le_add_left (hS.germs T) _))
theorem OrbitStep.end_germ {S : List (Ideal R)} (h : OrbitStep D E I J n S)
    (T : JetTest σ K) (he : hull E ≤ T.center) (ht : n ≤ dim T.center) :
    T.mass n J = 0 := by
  obtain ⟨b,hb,hn⟩ := h.free
  exact hn.mass_zero T (he (Ideal.subset_span hb)) h.dim_le ht
end Atlas71.Multi
end
end

/- AtlasMotion71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable {K L ι : Type*} [Field K] [CommRing L] [Algebra K L] [Fintype ι]
variable {V : ι → Submodule K L} {A B : Submodule K L}
variable {I J H : Ideal L} {x y b : L} {i j m n : ℕ}
def ranks (A B : Submodule K L) (I : Ideal L) : Table := fun i j => col I (cell A B i j)
def Motion (A B : Submodule K L) (I : Ideal L) (n : ℕ) (d : ℕ → ℕ) : Prop :=
  ∀ u v : ℕ, u+v=n → ∃ k : ℕ, ∀ i j, k ≤ i → k ≤ j → delta u v (ranks A B I) i j = d v
variable {d : ℕ → ℕ}
theorem Motion.step (h : Motion A B I (n+1) d) (s : RankStep A B I J) :
    Motion A B J n (fun i => d (i+1)) := by
  intro u v he
  obtain ⟨k,hk⟩ := h u (v+1) (by omega)
  obtain ⟨r,hr⟩ := s
  have hm : ∀ i j, 0 ≤ i → r ≤ j → Atlas71.col (ranks A B I) i j = ranks A B J (i+0) (j+1) :=
    fun i j _ h => (hr j h i).symm
  refine ⟨k+r+1,?_⟩
  intro i j hi hj
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ j by omega)
  rw [Nat.add_comm 1 t]
  exact (delta_shift hm u v i t (Nat.zero_le _) (by omega)).symm.trans (hk i t (by omega) (by omega))
theorem Coeff_shift {f : ℕ → ℤ} {c : ℤ} (h : Coeff f n c) (a : ℕ) :
    Coeff (fun m => f (m+a)) n c := by
  obtain ⟨k,hk⟩ := h
  have hh (r m : ℕ) : diff^[r] (fun m => f (m+a)) m = diff^[r] f (m+a) := by
    induction r generalizing m with
    | zero => rfl
    | succ r ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',diff,diff,
        ih,ih,show m+1+a=m+a+1 by omega]
  exact ⟨k,fun m hm => (hh n m).trans (hk _ (by omega))⟩
theorem Motion.pure (h : Motion A B I n d) :
    ∃ j : ℕ, Coeff (fun m => col I (cell A B m j)) n (d 0) := by
  obtain ⟨k,hk⟩ := h n 0 rfl
  have hh (r m : ℕ) : diff^[r] (fun m => col I (cell A B m k)) m =
      delta r 0 (ranks A B I) m k := by
    induction r generalizing m with
    | zero => rfl
    | succ r ih =>
      rw [Function.iterate_succ_apply',diff,delta_succ,row,ih,ih]
  exact ⟨k,k,fun m hm => (hh n m).trans (hk _ _ hm le_rfl)⟩
theorem Motion.coefficient (h : Motion A B I n d)
    (hA : Good A) (ha : Ample A) [Module.Finite K B] (hf : ∃ z ∈ B, NZ I z)
    {r : ℤ} (hc : Coeff (fun m => col I (A^m)) n r) : r = d 0 := by
  obtain ⟨j,hj⟩ := h.pure
  obtain ⟨z,hz,hn⟩ := hf
  have := hA.2
  refine le_antisymm (hc.compare hj ⟨0,?_⟩) ?_
  · intro m _
    have := (hA.pow m).2
    exact col_inj (hn.pow j) (fun x hx => by rw [mul_comm]; exact Submodule.mul_mem_mul hx (B.pow_mem_pow hz j))
  · obtain ⟨a,ha'⟩ := ha (B^j) (Module.Finite.iff_fg.mpr ((Submodule.FG.of_finite (N:=B)).pow _))
    refine hj.compare (Coeff_shift hc a) ⟨0,?_⟩
    intro m _
    have := (hA.pow (m+a)).2
    have ht : cell A B m j ≤ A^(m+a) := by
      rw [pow_add]
      exact Submodule.mul_le.mpr fun _ hx _ hy => Submodule.mul_mem_mul hx (ha' hy)
    unfold col
    exact_mod_cast Submodule.finrank_mono
      (Submodule.map_mono (f:=(Ideal.Quotient.mkₐ K I).toLinearMap) ht)
open MvPolynomial Koala73.Geometry
variable {σ : Type*} [Finite σ]
local notation "R" => MvPolynomial σ K
variable {U : ι → Submodule K (MvPolynomial σ K)} {I J : Ideal (MvPolynomial σ K)}
variable {D E : Submodule K (MvPolynomial σ K)} {l r : List (Submodule K (MvPolynomial σ K))}
variable {n : ℕ}
variable [Infinite K] {g : MvPolynomial σ K}
theorem Motion.identity (h : Motion D E I n d)
    (hD : Good D) (ha : Ample D) [Module.Finite K E] (hf : ∃ z ∈ E, NZ I z)
    (hd : dim I ≤ n) (hp : 0 < d 0) : dim I = n ∧ deg I D = d 0 := by
  have hc := pure_symbol I hD ha hd
  have he := h.coefficient hD ha hf hc
  rw [he] at hc
  have hi : I ≠ ⊤ := by
    rintro rfl
    have he' : Coeff (fun m => col (⊤ : Ideal R) (D^m)) n 0 := by
      have h0 (m : ℕ) : col (⊤ : Ideal R) (D^m) = 0 := by
        have := (hD.pow m).2
        rw [col_eq,Submodule.restrictScalars_top,inf_top_eq,sub_self]
      have hh (r m : ℕ) : diff^[r] (fun m => col (⊤ : Ideal R) (D^m)) m = 0 := by
        induction r generalizing m with
        | zero => exact h0 m
        | succ r ih => rw [Function.iterate_succ_apply',diff,ih,ih,sub_self]
      exact ⟨0,fun m _ => hh n m⟩
    have := hc.unique he'
    omega
  exact pure_identify hi hD ha hp hc
end Atlas71.Multi
end
end

/- AtlasInitial71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Module MvPolynomial Koala73.Geometry
open scoped Classical
universe uK
variable {σ K L : Type uK} [Field K] [Field L] [Algebra K L]
local notation "R" => MvPolynomial σ K
variable {A B : Submodule K (MvPolynomial σ K)} {φ : MvPolynomial σ K →ₐ[K] L} {c : L} {n : ℕ}
theorem scaled_prod (A B : Submodule K R) (φ : R →ₐ[K] L) (a b : L) :
    scaled φ A a * scaled φ B b = scaled φ (A*B) (a*b) := by
  apply le_antisymm
  · apply Submodule.mul_le.mpr
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩ _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
    change a*φ x*(b*φ y) ∈ _
    rw [mul_mul_mul_comm,← map_mul]
    exact scaled_mem (Submodule.mul_mem_mul hx hy) _
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    apply Submodule.mul_induction_on (C:=fun x => a*b*φ x ∈ scaled φ A a * scaled φ B b) hx
    · intro x hx y hy
      change a*b*φ (x*y) ∈ _
      rw [map_mul,mul_mul_mul_comm]
      exact Submodule.mul_mem_mul (scaled_mem hx _) (scaled_mem hy _)
    · intro x y hx hy
      rw [map_add,mul_add]; exact Submodule.add_mem _ hx hy
theorem scaled_zero (φ : R →ₐ[K] L) : scaled φ 1 1 = 1 := by
  refine le_antisymm ?_ (Submodule.one_le.mpr ?_)
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    obtain ⟨a,rfl⟩ := Submodule.mem_one.mp hx
    change 1*φ (algebraMap K R a) ∈ _
    rw [one_mul,AlgHom.commutes]
    exact Submodule.mem_one.mpr ⟨_,rfl⟩
  · simpa only [map_one,one_mul] using
      (scaled_mem (φ:=φ) (Submodule.one_le.mp (le_refl (1:Submodule K R))) 1)
theorem scaled_pow (φ : R →ₐ[K] L) (A : Submodule K R) (c : L) (m : ℕ) :
    (scaled φ A c)^m = scaled φ (A^m) (c^m) := by
  induction m with
  | zero => simp only [pow_zero,scaled_zero]
  | succ m ih => rw [pow_succ,ih,scaled_prod,pow_succ,pow_succ]
theorem scaled_plain (φ : R →ₐ[K] L) (A : Submodule K R) :
    scaled φ A 1 = A.map φ.toLinearMap := by simp [scaled]
theorem scaled_table (hm : RationalModel φ) (hc : c ≠ 0)
    (A B : Submodule K R) [Module.Finite K A] [Module.Finite K B] :
    H (A.map φ.toLinearMap) (scaled φ B c) = ranks A B ⊥ := by
  funext i j
  have he : Atlas71.cell (A.map φ.toLinearMap) (scaled φ B c) (i,j) =
      scaled φ (cell A B i j) (c^j) := by
    change (A.map φ.toLinearMap)^i * (scaled φ B c)^j = _
    rw [← scaled_plain,scaled_pow,scaled_pow,scaled_prod,one_pow,one_mul,cell]
  rw [H,Hilb,he,scaled_rank hm.injective _ (pow_ne_zero _ hc),ranks,col_eq,
    Submodule.restrictScalars_bot,inf_bot_eq]
  simp
theorem scaled_motion (hm : RationalModel φ) (hc : c ≠ 0)
    [Module.Finite K A] [Module.Finite K B]
    (p : Atlas71.Profile (A.map φ.toLinearMap) (scaled φ B c) n) : Motion A B ⊥ n p.d := by
  intro u v h
  obtain ⟨k,hk⟩ := p.degree u v h
  rw [scaled_table hm hc A B] at hk
  exact ⟨k,fun i j hi hj => hk i j (by omega) (fun _ => hi) (fun _ => hj)⟩
end Atlas71.Multi
end
end

/- AtlasPowerCol71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable {K L ι : Type*} [Field K] [CommRing L] [Algebra K L] [Fintype ι]
variable {V : ι → Submodule K L} {A B : Submodule K L}
variable {I J H : Ideal L} {x y b : L} {i j m n : ℕ}
theorem col_div [Module.Finite K A] [Module.Finite K B]
    (h : ∀ x ∈ A, b*x ∈ B) (hn : ∀ x, b*x ∈ I.restrictScalars K ⊔ B →
      x ∈ (I.colon {b}).restrictScalars K ⊔ A) :
    col (I ⊔ Ideal.span {b}) B = col I B - col (I.colon {b}) A := by
  let C := B ⊓ I.restrictScalars K
  let f := LinearMap.mulLeft K b
  have hiff (x : L) : b*x ∈ I ↔ x ∈ I.colon {b} := by
    rw [mul_comm,Submodule.mem_colon_singleton];rfl
  have he : A ⊓ C.comap f = A ⊓ (I.colon {b}).restrictScalars K := by
    ext x
    exact ⟨fun hh => ⟨hh.1,(hiff x).mp hh.2.2⟩,fun hh => ⟨hh.1,h _ hh.1,(hiff x).mpr hh.2⟩⟩
  have hq : B ⊓ (I ⊔ Ideal.span {b}).restrictScalars K = C ⊔ A.map f := by
    refine le_antisymm ?_ (sup_le (fun x hx => ⟨hx.1,Ideal.mem_sup_left hx.2⟩) ?_)
    · intro x hx
      have ht : x ∈ I ⊔ Ideal.span {b} := hx.2
      obtain ⟨u,hu,v,hv,eq⟩ := Submodule.mem_sup.mp ht
      obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton'.mp hv
      rw [mul_comm] at eq
      have hy : b*y ∈ I.restrictScalars K ⊔ B :=
        Submodule.mem_sup.mpr ⟨-u,I.neg_mem hu,x,hx.1,by rw [← eq,neg_add_cancel_left]⟩
      obtain ⟨w,hw,z,hz,rfl⟩ := Submodule.mem_sup.mp (hn y hy)
      rw [mul_add,← add_assoc] at eq
      refine Submodule.mem_sup.mpr ⟨u+b*w,⟨?_,I.add_mem hu ((hiff w).mpr hw)⟩,b*z,⟨z,hz,rfl⟩,eq⟩
      rw [show u+b*w = x-b*z by rw [← eq,add_sub_cancel_right]]
      exact B.sub_mem hx.1 (h _ hz)
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨h _ hx,Ideal.mem_sup_right (Ideal.mem_span_singleton'.mpr ⟨x,mul_comm x b⟩)⟩
  have h0 := add_rank A _ C f he
  rw [col_eq,hq,h0,col_eq,col_eq]
  unfold C
  omega
theorem col_mono [Module.Finite K B] (I : Ideal L) (h : A ≤ B) :
    col I A ≤ col I B := by
  unfold col
  exact_mod_cast Submodule.finrank_mono
    (Submodule.map_mono (f:=(Ideal.Quotient.mkₐ K I).toLinearMap) h)
theorem col_le [Module.Finite K A] (h : I ≤ J) : col J A ≤ col I A := by
  rw [col_eq,col_eq]
  have hp : A ⊓ I.restrictScalars K ≤ A ⊓ J.restrictScalars K :=
    inf_le_inf_left _ (fun _ hx => h hx)
  have := Submodule.finrank_mono hp
  omega
theorem col_power [Module.Finite K A] (b : L) (h : ∀ x, b*x ∈ A → x ∈ A) (r : ℕ) :
    col (Ideal.span {b^r}) A ≤ (r:ℤ) * col (Ideal.span {b}) A := by
  induction r with
  | zero =>
    rw [pow_zero,Ideal.span_singleton_one,col_eq,Submodule.restrictScalars_top,inf_top_eq]
    simp
  | succ r ih =>
    let I := Ideal.span {b^(r+1)}
    let D := A.comap (LinearMap.mulLeft K b)
    have hd : D ≤ A := fun x hx => h x hx
    have : Module.Finite K D := Submodule.finiteDimensional_of_le hd
    have hl : Ideal.span {b^r} ≤ I.colon {b} := by
      apply Ideal.span_le.mpr
      apply Set.singleton_subset_iff.mpr
      apply Submodule.mem_colon_singleton.mpr
      change b^r*b ∈ I
      rw [← pow_succ]
      exact Ideal.mem_span_singleton_self _
    have hi : I ≤ Ideal.span {b} := by
      apply Ideal.span_le.mpr
      exact Set.singleton_subset_iff.mpr (Ideal.mem_span_singleton'.mpr ⟨b^r,(pow_succ _ _).symm⟩)
    have hn : ∀ x, b*x ∈ I.restrictScalars K ⊔ A → x ∈ (I.colon {b}).restrictScalars K ⊔ D := by
      intro x hx
      obtain ⟨u,hu,v,hv,eq⟩ := Submodule.mem_sup.mp hx
      obtain ⟨y,hy⟩ := Ideal.mem_span_singleton'.mp (hi hu)
      refine Submodule.mem_sup.mpr ⟨y,Submodule.mem_colon_singleton.mpr (hy.symm ▸ hu : y*b ∈ I),
        x-y,?_,add_sub_cancel _ _⟩
      change b*(x-y) ∈ A
      rw [mul_sub,mul_comm b y,hy,← eq,add_sub_cancel_left]
      exact hv
    have he := col_div (b:=b) (I:=I) (B:=A) (A:=D) (fun _ hx => hx) hn
    rw [sup_eq_right.mpr hi] at he
    have hh := ((col_mono (I.colon {b}) hd).trans (col_le hl)).trans ih
    rw [Nat.cast_succ,add_mul,one_mul]
    change col I A ≤ _
    omega
end Atlas71.Multi
end
end

/- AtlasTower71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable {K L ι : Type*} [Field K] [CommRing L] [Algebra K L] [Fintype ι]
variable {V : ι → Submodule K L} {A B : Submodule K L}
variable {I J H : Ideal L} {x y b : L} {i j m n : ℕ}
theorem Ample.inc (ha : Ample A) (h : A ≤ B) : Ample B := by
  intro D hd
  obtain ⟨n,hn⟩ := ha D hd
  refine ⟨n,hn.trans ?_⟩
  clear hn
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact Submodule.mul_le.mpr fun _ hx _ hy => Submodule.mul_mem_mul (ih hx) (h hy)
theorem le_prod (hB : 1 ∈ B) : A ≤ A*B := fun _ hx => by
  simpa only [mul_one] using Submodule.mul_mem_mul hx hB
theorem pencil_good (ha : Ample A) (hA : Good A) (hB : Good B) : Valid (pencil A B) := by
  refine ⟨?_,ha.inc ?_⟩
  · intro t;cases t; exact hA;exact hB
  · rw [product,piece_pair,cell,pow_one,pow_one]
    exact le_prod hB.1
theorem cell_moves (A B : Submodule K L) (I : Ideal L) (u v i j : ℕ) :
    moves (List.replicate v B ++ List.replicate u A) (col I) (cell A B i j) =
    delta u v (ranks A B I) i j := by
  induction v generalizing i j with
  | zero =>
    simp only [List.replicate_zero,List.nil_append]
    induction u generalizing i with
    | zero => rfl
    | succ u ih =>
      rw [List.replicate_succ,moves_cons,show cell A B i j * A = cell A B (i+1) j
        by rw [cell,cell,pow_succ,mul_right_comm],ih,ih,delta_succ,row]
  | succ v ih =>
    rw [List.replicate_succ,List.cons_append,moves_cons,
      show cell A B i j * B = cell A B i (j+1) by rw [cell,cell,pow_succ,mul_assoc],ih,ih]
    unfold delta
    rw [Function.iterate_succ_apply' Atlas71.col,commute.iterate_left u]
    rfl
theorem diff_cell (A B : Submodule K L) (I : Ideal L) (n i j : ℕ) :
    moves (List.replicate n A) (col I) (cell A B i j) =
    diff^[n] (fun m => col I (cell A B m j)) i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,moves_cons,show cell A B i j * A = cell A B (i+1) j
      by rw [cell,cell,pow_succ,mul_right_comm],ih,ih,Function.iterate_succ_apply',diff]
open MvPolynomial Koala73.Geometry
variable {σ : Type*} [Finite σ]
local notation "R" => MvPolynomial σ K
variable {U : ι → Submodule K (MvPolynomial σ K)} {I J : Ideal (MvPolynomial σ K)}
variable {D E : Submodule K (MvPolynomial σ K)} {l r : List (Submodule K (MvPolynomial σ K))}
variable {n : ℕ}
variable [Infinite K] {g : MvPolynomial σ K}
theorem on_pair (ha : Ample D) (hD : Good D) (hE : Good E)
    (hl : ∀ A ∈ l, A = D ∨ A = E) (hd : dim I ≤ l.length) :
    ∃ k : ℕ, ∀ i j, k ≤ i → k ≤ j → moves l (col I) (cell D E i j) = symbol I l := by
  have he : ∀ A ∈ l, ∃ t, pencil D E t = A := by
    intro A h
    exact (hl _ h).elim (fun h' => ⟨false,h'.symm⟩) (fun h' => ⟨true,h'.symm⟩)
  obtain ⟨k,hk⟩ := High.uniform (symbol_fixed (pencil_good ha hD hE) he hd)
  refine ⟨k,fun i j hi hj => ?_⟩
  have hh := hk (pair i j) (by intro t;cases t;exact hi;exact hj)
  rw [piece_pair] at hh
  exact hh
theorem symbol_pair (ha : Ample D) (hD : Good D) (hE : Good E)
    {u v : ℕ} (hd : dim I ≤ u+v) :
    ∃ k : ℕ, ∀ i j, k ≤ i → k ≤ j →
      delta u v (ranks D E I) i j =
      symbol I (List.replicate v E ++ List.replicate u D) := by
  simp_rw [← cell_moves]
  apply on_pair ha hD hE _ (by simp;omega)
  intro A h
  rcases List.mem_append.mp h with hl|hr
  · exact .inr (List.mem_replicate.mp hl).2
  · exact .inl (List.mem_replicate.mp hr).2
end Atlas71.Multi
end
end

/- AtlasCapSymbol71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable {K L ι : Type*} [Field K] [CommRing L] [Algebra K L] [Fintype ι]
variable {V : ι → Submodule K L} {A B : Submodule K L}
variable {I J H : Ideal L} {x y b : L} {i j m n : ℕ}
def Sharp (A B : Submodule K L) (b : L) :=
  b ∈ B ∧ b ≠ 0 ∧ ∀ i j x, b^j*x ∈ cell A B i j → x ∈ A^i
theorem Sharp.trim (hs : Sharp A B b) (hu : 1 ∈ B) (i : ℕ)
    (x : L) (hx : b*x ∈ A^i) : x ∈ A^i := by
  apply hs.2.2 i 1 x
  rw [pow_one,cell,pow_one]
  exact le_prod hu hx
theorem Sharp.cap (hs : Sharp A B b) [IsDomain L] (ha : Ample A) (hA : Good A)
    (hB : Good B) (j : ℕ) :
    ∃ c : ℕ, ∀ i, col (⊥ : Ideal L) (cell A B i j) - col ⊥ (A^i) ≤
      (j:ℤ)*col (Ideal.span {b}) (A^(i+c)) := by
  have := hA.2
  have := hB.2
  obtain ⟨c,hc⟩ := ha _ (hB.pow j).2
  refine ⟨c,fun i => ?_⟩
  have := (hA.pow i).2
  have := (hA.pow (i+c)).2
  have hn : NZ ⊥ (b^j) := fun x h => (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hs.2.1)
  have ht : ∀ x ∈ A^i, b^j*x ∈ cell A B i j := by
    intro x hx;rw [mul_comm]
    exact Submodule.mul_mem_mul hx (B.pow_mem_pow hs.1 j)
  have he := col_diff hn ht (by
    simp only [Submodule.restrictScalars_bot,bot_sup_eq]
    exact hs.2.2 i j)
  rw [bot_sup_eq] at he
  rw [← he]
  refine (col_mono _ ?_).trans (col_power b (hs.trim hB.1 (i+c)) j)
  rw [pow_add]
  exact Submodule.mul_le.mpr fun _ hx _ hy => Submodule.mul_mem_mul hx (hc hy)
theorem scale_coeff {f : ℕ → ℤ} {r : ℤ} (h : Coeff f n r) (a : ℤ) :
    Coeff (fun m => a*f m) n (a*r) := by
  obtain ⟨k,hk⟩ := h
  have he (u m : ℕ) : diff^[u] (fun m => a*f m) m = a*diff^[u] f m := by
    induction u generalizing m with
    | zero => rfl
    | succ u ih => rw [Function.iterate_succ_apply',diff,ih,ih,
        Function.iterate_succ_apply',diff,mul_sub]
  exact ⟨k,fun m hm => (he _ _).trans (congrArg _ (hk _ hm))⟩
theorem cell_jump (A B : Submodule K L) (I : Ideal L) (n k r : ℕ) {s : ℤ}
    (h : ∀ i j, k ≤ i → k ≤ j → moves (B::List.replicate n A) (col I) (cell A B i j) = s) :
    Coeff (fun m => col I (cell A B m (k+r)) - col I (cell A B m k)) n (r*s) := by
  have aux (a u i : ℕ) : diff^[u] (fun m => col I (cell A B m a) - col I (cell A B m k)) i =
      moves (List.replicate u A) (col I) (cell A B i a) -
      moves (List.replicate u A) (col I) (cell A B i k) := by
    rw [diff_cell,diff_cell]
    induction u generalizing i with
    | zero => rfl
    | succ u ih => simp only [Function.iterate_succ_apply',diff,ih];omega
  refine ⟨k,?_⟩
  intro i hi
  rw [aux]
  induction r with
  | zero => simp
  | succ r ih =>
    have hr := h i (k+r) hi (by omega)
    rw [moves_cons,show cell A B i (k+r) * B = cell A B i (k+r+1)
      by rw [cell,cell,pow_succ,mul_assoc]] at hr
    rw [← add_assoc,Nat.cast_succ,add_mul,one_mul]
    omega
theorem NZ.bot [IsDomain L] (h : b ≠ 0) : NZ ⊥ b :=
  fun _ hx => (mul_eq_zero.mp hx).resolve_left h
open MvPolynomial Koala73.Geometry
variable {σ : Type*} [Finite σ]
local notation "R" => MvPolynomial σ K
variable {U : ι → Submodule K (MvPolynomial σ K)} {I J : Ideal (MvPolynomial σ K)}
variable {D E : Submodule K (MvPolynomial σ K)} {l r : List (Submodule K (MvPolynomial σ K))}
variable {n : ℕ}
variable [Infinite K] {g : MvPolynomial σ K}
theorem Sharp.symbol (hs : Sharp D E g) (ha : Ample D) (hD : Good D) (hE : Good E)
    (hd : dim (⊥ : Ideal R) ≤ n+1) :
    symbol ⊥ (E::List.replicate n D) = symbol (Ideal.span {g}) (List.replicate n D) := by
  have hz := NZ.bot hs.2.1
  have hp := hz.cut_dim hd
  rw [bot_sup_eq] at hp
  refine le_antisymm ?_ ?_
  · let s := Multi.symbol (⊥ : Ideal R) (E::List.replicate n D)
    let t := Multi.symbol (Ideal.span {g}) (List.replicate n D)
    obtain ⟨k,hk⟩ := on_pair (I:=⊥) (l:=E::List.replicate n D) ha hD hE (by
      intro A h;rcases List.mem_cons.mp h with h|h
      · exact .inr h
      · exact .inl (List.mem_replicate.mp h).2) (by simpa using hd)
    have h (r : ℕ) : (r:ℤ)*s ≤ ((k+r : ℕ):ℤ)*t := by
      obtain ⟨a,ha'⟩ := hs.cap ha hD hE (k+r)
      have h₀ := cell_jump D E ⊥ n k r hk
      have h₁ := scale_coeff (Coeff_shift (pure_symbol _ hD ha hp) a) ((k+r : ℕ):ℤ)
      refine h₀.compare h₁ ⟨0,fun i _ => ?_⟩
      have := hD.2
      have := hE.2
      have hi : D^i ≤ cell D E i k := le_prod (hE.pow k).1
      exact (sub_le_sub_left (col_mono ⊥ hi) _).trans (ha' i)
    suffices s ≤ t from this
    have hq := h (((k:ℤ)*t).toNat+1)
    rw [Nat.cast_add k,add_mul (k:ℤ)] at hq
    by_contra! ht
    have h₂ := mul_le_mul_of_nonneg_left (show t+1 ≤ s by omega)
      (Nat.cast_nonneg (α:=ℤ) (((k:ℤ)*t).toNat+1))
    rw [mul_add,mul_one] at h₂
    omega
  · have hc := hz.symbol_cut (ProperList.replicate hD n) (by simpa using hd) hE hs.1
    simpa only [bot_sup_eq] using hc
end Atlas71.Multi
end
end

/- AtlasMonge71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Module MvPolynomial Koala73.Geometry
open scoped Classical
universe uK
variable {σ K L : Type uK} [Field K] [Field L] [Algebra K L]
local notation "R" => MvPolynomial σ K
variable {A B : Submodule K (MvPolynomial σ K)} {φ : MvPolynomial σ K →ₐ[K] L} {c : L} {n : ℕ}
variable [Finite σ] [Infinite K]
theorem pair_degree (hm : RationalModel φ) (ha : Ample A) (hA : Good A)
    (hB : Good B) (hx : ∀ i, MvPolynomial.X i ∈ A) (hy : ∀ i, MvPolynomial.X i ∈ B)
    {u v : ℕ} (hg : Growth (Rk (A.map φ.toLinearMap)) (u+v))
    (hd : dim (⊥ : Ideal R) ≤ u+v) :
    ∃ r : ℕ, Degree (H (A.map φ.toLinearMap) (B.map φ.toLinearMap)) u v r ∧
      mixed (⊥ : Ideal R) (List.replicate v B ++ List.replicate u A) = r := by
  have h₁ : (1:L) ∈ A.map φ.toLinearMap := ⟨1,hA.1,map_one φ⟩
  have h₂ : (1:L) ∈ B.map φ.toLinearMap := ⟨1,hB.1,map_one φ⟩
  have := hA.2
  have := hB.2
  obtain ⟨r,_,hr⟩ := degree_exists h₁ h₂
    (hm.cover h₁ (fun i => Submodule.mem_map_of_mem (hx i)))
    (hm.cover h₂ (fun i => Submodule.mem_map_of_mem (hy i))) u v hg
  refine ⟨r,hr,?_⟩
  obtain ⟨k,hk⟩ := symbol_pair ha hA hB hd
  obtain ⟨t,ht⟩ := hr
  have he := scaled_table hm one_ne_zero A B
  rw [scaled_plain] at he
  rw [he] at ht
  have h := (hk (t+k) (t+k) (by omega) (by omega)).symm.trans
    (ht _ _ (by omega) (fun _ => by omega) (fun _ => by omega))
  rw [mixed,h,Int.cast_natCast]
theorem mixed_index_gen (hm : RationalModel φ) (hA : Good A) (hB : Good B)
    (hx : ∀ i, MvPolynomial.X i ∈ A) (hy : ∀ i, MvPolynomial.X i ∈ B)
    (hg : Growth (Rk (A.map φ.toLinearMap)) (n+2))
    (hd : dim (⊥ : Ideal R) ≤ n+2) :
    mixed (⊥ : Ideal R) (List.replicate (n+2) A) *
      mixed (⊥ : Ideal R) (B::B::List.replicate n A) ≤
      mixed (⊥ : Ideal R) (B::List.replicate (n+1) A) ^ 2 := by
  have h₁ : (1:L) ∈ A.map φ.toLinearMap := ⟨1,hA.1,map_one φ⟩
  have h₂ : (1:L) ∈ B.map φ.toLinearMap := ⟨1,hB.1,map_one φ⟩
  have := hA.2
  have := hB.2
  have hf (u v : ℕ) := pair_degree hm (ample_coords hA.1 hx) hA hB hx hy (u:=u) (v:=v)
  obtain ⟨r,hr,pr⟩ := hf (u:=n+2) (v:=0) hg hd
  obtain ⟨s,hs,ps⟩ := hf (u:=n+1) (v:=1) hg hd
  obtain ⟨t,ht,pt⟩ := hf (u:=n) (v:=2) hg hd
  have he := mixed_index h₁ h₂
    (hm.cover h₁ (fun i => Submodule.mem_map_of_mem (hx i)))
    (hm.cover h₂ (fun i => Submodule.mem_map_of_mem (hy i))) n 0 hg hr hs ht
  simp only [List.replicate_succ,List.replicate_zero,List.nil_append,List.cons_append] at pr ps pt ⊢
  rw [pr,pt,ps]
  exact_mod_cast he
theorem mixed_index_any (hm : RationalModel φ) (hA : Good A) (hB : Good B)
    (hx : ∀ i, MvPolynomial.X i ∈ A) (hg : Growth (Rk (A.map φ.toLinearMap)) (n+2))
    (hd : dim (⊥ : Ideal R) ≤ n+2) :
    mixed (⊥ : Ideal R) (List.replicate (n+2) A) *
      mixed (⊥ : Ideal R) (B::B::List.replicate n A) ≤
      mixed (⊥ : Ideal R) (B::List.replicate (n+1) A) ^ 2 := by
  have hy : ∀ i, MvPolynomial.X i ∈ A*B := fun i => le_prod hB.1 (hx i)
  have h := mixed_index_gen hm hA (hA.mul hB) hx hy hg hd
  have hl := ProperList.replicate hA n
  have hs : dim (⊥ : Ideal R) ≤ (A::List.replicate n A).length+1 := by simpa using hd
  have hb : dim (⊥ : Ideal R) ≤ (B::List.replicate n A).length+1 := by simpa using hd
  have ht : dim (⊥ : Ideal R) ≤ (A*B::List.replicate n A).length+1 := by simpa using hd
  simp only [List.replicate_succ] at h ⊢
  rw [mixed_mul (hl.cons (hA.mul hB)) ht hA hB,
    mixed_perm ((hl.cons (hA.mul hB)).cons hA) (by simpa using hd) (List.Perm.swap _ _ _),
    mixed_perm ((hl.cons (hA.mul hB)).cons hB) (by simpa using hd) (List.Perm.swap _ _ _),
    mixed_mul (hl.cons hA) hs hA hB,mixed_mul (hl.cons hB) hb hA hB,
    mixed_perm ((hl.cons hB).cons hA) (by simpa using hd) (List.Perm.swap _ _ _)] at h
  linarith only [h]
end Atlas71.Multi
end
end

/- AtlasBill71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable {K L ι : Type*} [Field K] [CommRing L] [Algebra K L] [Fintype ι]
variable {V : ι → Submodule K L} {A B : Submodule K L}
open MvPolynomial Koala73.Geometry
variable {σ : Type*} [Finite σ]
local notation "R" => MvPolynomial σ K
variable {U : ι → Submodule K (MvPolynomial σ K)} {I J : Ideal (MvPolynomial σ K)}
variable {D E : Submodule K (MvPolynomial σ K)} {l r : List (Submodule K (MvPolynomial σ K))}
variable {n : ℕ}
variable [Infinite K] {g : MvPolynomial σ K}
def fee (A : Submodule K R) (S : List (Ideal R)) := (S.map (fun P => deg P A)).sum
omit [Infinite K] in
theorem fee_eq {S : List (Ideal R)} (h : ∀ P ∈ S, dim P = n) (D : Submodule K R) :
    fee D S = (S.map (fun P => mixed P (List.replicate n D))).sum := by
  unfold fee
  congr 1
  apply List.map_congr_left
  intro P hP
  rw [deg,h P hP]
structure Stage (A B : Submodule K R) (I : Ideal R) (n : ℕ) (d : ℕ → ℕ) : Prop where
  good : Good A
  ample : Ample A
  finite : Module.Finite K B
  free : ∃ z ∈ B, NZ I z
  dim_le : dim I ≤ n
  motion : Motion A B I n d
  positive : ∀ i ≤ n, 0 < d i
variable {d : ℕ → ℕ}
theorem Stage.dim_deg (p : Stage D E I n d) : dim I = n ∧ deg I D = d 0 :=
  have := p.finite
  p.motion.identity p.good p.ample p.free p.dim_le (p.positive _ (Nat.zero_le _))
omit [Infinite K] in
theorem Stage.advance (p : Stage D E I (n+1) d) (hf : ∃ z ∈ E, NZ J z)
    (hd : dim J ≤ n) (h : RankStep D E I J) :
    Stage D E J n (fun i => d (i+1)) :=
  ⟨p.good,p.ample,p.finite,hf,hd,p.motion.step h,fun i hi => p.positive _ (by omega)⟩
theorem Stage.next (p : Stage D E I (n+1) d) :
    ∃ J S, OrbitStep D E I J n S ∧ Stage D E J n (fun i => d (i+1)) := by
  have := p.finite
  obtain ⟨J,S,h⟩ := orbit_step p.good p.ample p.dim_le p.free
  exact ⟨J,S,h,p.advance h.free h.dim_le h.rank⟩
theorem Stage.bill (p : Stage D E I (n+1) d) {S : List (Ideal R)}
    (q : OrbitStep D E I J n S) {M : Submodule K R} (hM : Good M) (hE : E ≤ M) :
    fee D S + (d 1:ℚ) ≤ mixed I (M::List.replicate n D) := by
  have h := q.globals _ (ProperList.replicate p.good n) (by simp) _ hM hE
  obtain ⟨hd,hj⟩ := (p.advance q.free q.dim_le q.rank).dim_deg
  rw [deg,hd] at hj
  rw [fee_eq (fun P hP => (q.has P hP).2.2.2) D,← hj]
  exact h
theorem Stage.budget (p : Stage D E I (n+1) d) {S : List (Ideal R)}
    (q : OrbitStep D E I J n S) (hE : E ≤ D) :
    fee D S ≤ (d 0:ℚ) - (d 1:ℚ) := by
  obtain ⟨hd,hu⟩ := p.dim_deg
  rw [deg,hd,List.replicate_succ] at hu
  exact le_sub_iff_add_le.mpr ((p.bill q p.good hE).trans_eq hu)
theorem Stage.initial (hD : Good D) (ha : Ample D) (he : E ≠ ⊥) [Module.Finite K E]
    (hd : dim (⊥ : Ideal R) ≤ n) (h : Motion D E ⊥ n d)
    (hp : ∀ i ≤ n, 0 < d i) : Stage D E ⊥ n d := by
  obtain ⟨b,hb,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot he
  exact ⟨hD,ha,inferInstance,⟨b,hb,NZ.bot hn⟩,hd,h,hp⟩
end Atlas71.Multi
end
end
end UnitSky007

section UnitLiftLine
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false

namespace Atlas71.Lift
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv polyCoeffDeriv_coeff)
open K1 (I K p)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift nodeL seedPair MarkResidues residueAt)
open Koala6971.Order2 (Source2 RawSource2 hasse2 hasse2_add hasse2_mul hasse2_C hasse2_map evalSeedAt)
open Koala7000.Plucker Koala7054.Contact
open scoped Classical

open K1_13 (jet)
open P0_9_4 (line eval_line)

abbrev traceAt (z : K) (F U : Polynomial L) :
    Source2 →+* Polynomial (Polynomial L) :=
  (MvPolynomial.eval₂Hom Polynomial.C (fun i : Fin 3 =>
    Polynomial.C (jet F i)+Polynomial.C (jet U i)*Polynomial.X)).comp
      (MvPolynomial.map (Polynomial.mapRingHom (evalSeedAt z)))

lemma traceAt_C (z : K) (F U : Polynomial L) (A : Polynomial SeedPoly) :
    traceAt z F U (MvPolynomial.C A) = Polynomial.C (A.map (evalSeedAt z)) := by
  rw [traceAt,RingHom.comp_apply,MvPolynomial.map_C,MvPolynomial.eval₂Hom_C]
  rfl

lemma traceAt_ambient (z : K) (F U V : Polynomial L) :
    traceAt z F U (MvPolynomial.C (ambient V)) = Polynomial.C V := by
  rw [traceAt_C,ambient,Polynomial.map_map]
  have he : (evalSeedAt z).comp (algebraMap L SeedPoly) = RingHom.id L := by
    ext x
    simp [evalSeedAt,MvPolynomial.algebraMap_eq]
  rw [he,Polynomial.map_id]

lemma traceAt_X (z : K) (F U : Polynomial L) (j : Fin 3) :
    traceAt z F U (MvPolynomial.X j) =
      Polynomial.C (jet F j)+Polynomial.C (jet U j)*Polynomial.X := by
  rw [traceAt,RingHom.comp_apply,MvPolynomial.map_X,MvPolynomial.eval₂Hom_X']

def derivD : RingDeriv (Polynomial (Polynomial L)) where
  toFun := Polynomial.derivative
  map_add' := fun _ _ => map_add _ _ _
  map_mul' A B := by rw [Polynomial.derivative_mul]; ring

lemma tangent_line (z : K) (F U : Polynomial L) (P : Source2) :
    P0_9_4.line (specialize (tangent U P) z) F U = (P0_9_4.line (specialize P z) F U).derivative := by
  have hc (A : Polynomial SeedPoly) :
      1 * traceAt z F U (tangent U (MvPolynomial.C A)) =
        derivD (traceAt z F U (MvPolynomial.C A)) := by
    rw [tangent,jetD_C,map_zero,mul_zero,traceAt_C]
    exact (Polynomial.derivative_C).symm
  have hx (j : Fin 3) :
      1 * traceAt z F U (tangent U (MvPolynomial.X j)) =
        derivD (traceAt z F U (MvPolynomial.X j)) := by
    rw [tangent,jetD_X,one_mul,traceAt_X]
    have he (A : Polynomial (Polynomial L)) : derivD A = A.derivative := rfl
    rw [he,map_add,Polynomial.derivative_C,Polynomial.derivative_mul,Polynomial.derivative_C,
      zero_mul,zero_add,zero_add,Polynomial.derivative_X,mul_one]
    have hs : ![ambient U,ambient U.derivative,ambient (hasse2 U)] j =
        ambient (jet U j) := by fin_cases j <;> simp [jet,hasse2,Polynomial.hasseDeriv_one]
    rw [hs,traceAt_ambient]
  have h := transfer (traceAt z F U) (tangent U) derivD 1 hc hx P
  rw [one_mul] at h
  exact h

lemma tangent_value (z : K) (F U : Polynomial L) (P : Source2) (j : ℕ) :
    atL ((tangent U)^[j] P) z F =
      Polynomial.C (j.factorial:L) * (P0_9_4.line (specialize P z) F U).coeff j := by
  have ht (n : ℕ) : P0_9_4.line (specialize ((tangent U)^[n] P) z) F U =
      Polynomial.derivative^[n] (P0_9_4.line (specialize P z) F U) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',tangent_line,ih,Function.iterate_succ_apply']
  have h0 := eval_line (specialize ((tangent U)^[j] P) z) F U 0
  rw [zero_smul,add_zero,atJet_eq,ht,map_zero,← Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.coeff_iterate_derivative,Nat.zero_add,Nat.descFactorial_self,nsmul_eq_mul] at h0
  rw [← h0,map_natCast]

lemma factorial_regular {j : ℕ} (hj : j < p) : IsUnit (Polynomial.C (j.factorial:L)) := by
  let : CharP L p := charP_of_injective_ringHom (algebraMap K L).injective p
  have hp := CharP.char_is_prime_of_two_le K p (by decide)
  have hn : (j.factorial:L) ≠ 0 := fun hz => (not_le_of_gt hj)
    (hp.dvd_factorial.mp ((CharP.cast_eq_zero_iff L p _).mp hz))
  exact (isUnit_iff_ne_zero.mpr hn).map Polynomial.C

end
end Atlas71.Lift
end UnitLiftLine

section UnitLiftRoot
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false

namespace Atlas71.Lift
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv polyCoeffDeriv_coeff)
open K1 (I K p)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift nodeL seedPair MarkResidues residueAt)
open Koala6971.Order2 (Source2 RawSource2 hasse2 hasse2_add hasse2_mul hasse2_C hasse2_map evalSeedAt)
open Koala7000.Plucker Koala7054.Contact
open scoped Classical

open K1_14_1 (seedInField)
variable {h : ℕ} {D : PoleData h} {z : K} {f : Polynomial K}

lemma seed_ne_zero (i : Fin 2) (Crt : CRTLift D) (hr : MarkResidues D z f) :
    seedInField i (Crt.denominator i) ≠ 0 := by
  let e : Polynomial L →+* SeedPoly := Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X i)
  have he : (algebraMap SeedPoly SeedField).comp e = (seedInField i).toRingHom := by
    apply Polynomial.ringHom_ext <;> simp [e,seedInField,Polynomial.aeval_def,
      RingHom.comp_apply,MvPolynomial.algebraMap_eq,IsScalarTower.algebraMap_apply L SeedPoly SeedField]
  have hev : (MvPolynomial.eval (seedPair z)).comp e = Polynomial.evalRingHom (seedPair z i) := by
    apply Polynomial.ringHom_ext <;> simp [e,RingHom.comp_apply]
  intro hn
  have hz : e (Crt.denominator i) = 0 := by
    apply IsFractionRing.injective SeedPoly SeedField
    rw [map_zero,← RingHom.comp_apply,he]
    exact hn
  apply Crt.regular i (seedPair z i) (hr i).1
  change Polynomial.evalRingHom (seedPair z i) (Crt.denominator i) = 0
  rw [← hev,RingHom.comp_apply,hz,map_zero]

abbrev vSeed (i : Fin 2) := scalar (MvPolynomial.X i)
lemma seed_relation (i : Fin 2) (Crt : CRTLift D) (hr : MarkResidues D z f) :
    block (D.block i) ∣
      (block (D.constant i)+vSeed i*block (D.slope i))*singleLift i Crt+
        vSeed i*block (D.offset i) := by
  let N := (Crt.numerator i).map (seedInField i).toRingHom
  let d := seedInField i (Crt.denominator i)
  let B := block (D.constant i)+vSeed i*block (D.slope i)
  have he : (seedInField i).toRingHom.comp Polynomial.C = algebraMap L SeedField :=
    RingHom.ext fun x => (seedInField i).commutes x
  have heX : (seedInField i).toRingHom Polynomial.X = algebraMap SeedPoly SeedField (MvPolynomial.X i) := by
    change seedInField i Polynomial.X = _
    simp [seedInField]
  have hc : block (D.block i) ∣ B*N+Polynomial.C d*vSeed i*block (D.offset i) := by
    obtain ⟨q,hq⟩ := Crt.congruence i
    refine ⟨q.map (seedInField i).toRingHom,?_⟩
    have hm := congrArg (Polynomial.map (seedInField i).toRingHom) hq
    simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_map,Polynomial.map_C,he,
      map_mul,heX] at hm
    exact hm
  have hd : d ≠ 0 := seed_ne_zero i Crt hr
  rw [singleLift,Polynomial.smul_eq_C_mul]
  have hm : B*(Polynomial.C d⁻¹*N)+vSeed i*block (D.offset i) =
      Polynomial.C d⁻¹*(B*N+Polynomial.C d*vSeed i*block (D.offset i)) := by
    rw [mul_add,← mul_assoc,← mul_assoc (Polynomial.C d⁻¹) _ (block (D.offset i)),
      ← mul_assoc (Polynomial.C d⁻¹) _ (vSeed i),← map_mul,inv_mul_cancel₀ hd,map_one]
    ring
  change block (D.block i) ∣ B*(Polynomial.C d⁻¹*N)+vSeed i*block (D.offset i)
  rw [hm]
  exact hc.mul_left _

lemma seed_diff (i : Fin 2) (Crt : CRTLift D) (hr : MarkResidues D z f) :
    block (D.block i) ∣
      (block (D.constant i)+vSeed i*block (D.slope i))^2*dS i (singleLift i Crt)+
        block (D.offset i)*block (D.constant i) := by
  have hc := seed_relation i Crt hr
  have hd : block (D.block i) ∣ dS i
      ((block (D.constant i)+vSeed i*block (D.slope i))*singleLift i Crt+
        vSeed i*block (D.offset i)) := by
    obtain ⟨q,hq⟩ := hc
    rw [hq,RingDeriv.leibniz,dS_block,mul_zero,add_zero]
    exact dvd_mul_right _ _
  have hv : dS i (vSeed i) = 1 := by
    rw [vSeed,scalar,dS,coeffDeriv_C,liftDerivFrac_alg]
    simp [seedD,partialD_val,MvPolynomial.pderiv_X]
  simp only [RingDeriv.map_add,RingDeriv.leibniz,dS_block,hv,mul_zero,mul_one,zero_add,add_zero] at hd
  let B := block (D.constant i)+vSeed i*block (D.slope i)
  convert dvd_sub (hd.mul_left B) (hc.mul_left (block (D.slope i))) using 1
  unfold B
  ring

lemma simple_match (i : Fin 2) (Crt : CRTLift D) (hr : MarkResidues D z f)
    (x : L) (hx : (D.block i).eval x = 0) (U : Polynomial L) :
    ∃ a : SeedPoly, block (Polynomial.X - Polynomial.C x) ∣
        block U - scalar a*dS i (singleLift i Crt) := by
  let J := algebraMap L SeedField
  let C := (D.constant i).eval x
  let O := (D.offset i).eval x
  let d := (D.slope i).eval x
  let B : SeedPoly := MvPolynomial.C C + MvPolynomial.X i*MvPolynomial.C d
  have hn : O*C ≠ 0 := by
    intro hn
    obtain ⟨q,r,hq⟩ := D.determinant i
    have he := congrArg (Polynomial.eval x) hq
    simp only [Polynomial.eval_add,Polynomial.eval_mul,hx,Polynomial.eval_one] at he
    change q.eval x*(O*C)+r.eval x*0=1 at he
    simp [hn] at he
  have hd := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (seed_diff i Crt hr)
    (show (block (D.block i)).eval (J x) = 0 by
      rw [block,Polynomial.eval_map_apply,hx,map_zero])
  let g := (dS i (singleLift i Crt)).eval (J x)
  have hb : (algebraMap SeedPoly SeedField B)^2*g = -(J (O*C)) := by
    apply eq_neg_of_add_eq_zero_left
    have hj (y : L) : algebraMap SeedPoly SeedField (MvPolynomial.C y) = J y := by
      rw [show J y = algebraMap L SeedField y by rfl,
        IsScalarTower.algebraMap_apply L SeedPoly SeedField,MvPolynomial.algebraMap_eq]
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,vSeed,scalar,
      Polynomial.eval_C,block,J,Polynomial.eval_map_apply] at hd
    simp only [B,map_add,map_mul,hj]
    exact hd
  refine ⟨MvPolynomial.C (-(U.eval x)/(O*C))*B^2,?_⟩
  rw [block,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,Polynomial.dvd_iff_isRoot,
    Polynomial.IsRoot.def,Polynomial.eval_sub,Polynomial.eval_mul,scalar,Polynomial.eval_C,
    block,Polynomial.eval_map_apply,map_mul,map_pow]
  have hj (y : L) : algebraMap SeedPoly SeedField (MvPolynomial.C y) = J y := by
    rw [show J y = algebraMap L SeedField y by rfl,
      IsScalarTower.algebraMap_apply L SeedPoly SeedField,MvPolynomial.algebraMap_eq]
  rw [hj,mul_assoc,hb,← map_neg,← map_mul,div_mul_eq_mul_div,neg_mul_neg,
    mul_div_cancel_right₀ _ hn,sub_self]

end
end Atlas71.Lift
end UnitLiftRoot

section UnitLiftLower
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false

namespace Atlas71.Lift
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv polyCoeffDeriv_coeff)
open K1 (I K p)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift nodeL seedPair MarkResidues residueAt)
open Koala6971.Order2 (Source2 RawSource2 hasse2 hasse2_add hasse2_mul hasse2_C hasse2_map evalSeedAt)
open Koala7000.Plucker Koala7054.Contact
open scoped Classical

variable {i : Fin 2} {U : Polynomial L} {a : SeedPoly}

lemma src_ambient (i : Fin 2) (U : Polynomial L) : src i (MvPolynomial.C (ambient U)) = 0 := by
  rw [src,varyD_C]
  have h : polyCoeffDeriv (seedD i) (ambient U) = 0 := by
    ext n
    rw [polyCoeffDeriv_coeff,ambient,Polynomial.coeff_map,MvPolynomial.algebraMap_eq,
      seedD_const,Polynomial.coeff_zero]
  rw [h,map_zero]

lemma src_comm (i : Fin 2) (U : Polynomial L) : Function.Commute (src i) (tangent U) := by
  intro Q
  induction Q using MvPolynomial.induction_on with
  | C c =>
    rw [tangent,jetD_C,RingDeriv.map_zero,src,varyD_C,jetD_C]
  | add A B ha hb =>
    simp only [RingDeriv.map_add,ha,hb]
  | mul_X A j ha =>
    have hc : src i (tangent U (MvPolynomial.X j)) = 0 := by
      rw [tangent,jetD_X]
      fin_cases j <;> exact src_ambient i _
    have hx : src i (MvPolynomial.X j) = 0 := varyD_X _ _
    simp only [RingDeriv.leibniz,RingDeriv.map_add,hc,hx,mul_zero,zero_mul,zero_add,
      add_zero,ha]
    ring

lemma iter_add (D : RingDeriv Source2) (n : ℕ) (A B : Source2) :
    D^[n] (A+B) = D^[n] A + D^[n] B := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply',ih,RingDeriv.map_add]

lemma adjust_seed (i : Fin 2) (a b : SeedPoly) (U : Polynomial L) (Q : Source2) :
    adjust i a U (seed b*Q) =
      seed b*tangent U Q + seed (a*seedD i b)*Q + seed (a*b)*src i Q := by
  have ht : tangent U (seed b) = 0 := jetD_C _ _ _ _
  have hs : src i (seed b) = seed (seedD i b) := by
    rw [seed,src,varyD_C,coeffDeriv_C]
    rfl
  have hm (u v : SeedPoly) : seed (u*v) = seed u*seed v := by simp [seed]
  rw [adjust,plusD_eq,linD_eq,RingDeriv.leibniz,RingDeriv.leibniz,ht,hs,hm,hm]
  ring

def Lower (z : K) (F U : Polynomial L) (i : Fin 2) (j : ℕ) (Q : Source2) :=
  ∀ u v : ℕ, u < j → u+v ≤ j → atL ((tangent U)^[u] ((src i)^[v] Q)) z F = 0

lemma adjusted_eval {z : K} {F : Polynomial L} {j : ℕ} {Q : Source2}
    (hl : Lower z F U i j Q) (a b : SeedPoly) :
    atL ((adjust i a U)^[j] (seed b * Q)) z F = atL (seed b) z F * atL ((tangent U)^[j] Q) z F := by
  induction j generalizing Q b with
  | zero => exact map_mul (MvPolynomial.eval₂Hom _ _) _ _
  | succ j ih =>
    have hq : Lower z F U i j Q := fun u v hu hv => hl u v (by omega) (by omega)
    have ht : Lower z F U i j (tangent U Q) := by
      intro u v hu hv
      rw [(src_comm i U).iterate_left v,← Function.iterate_succ_apply]
      exact hl _ _ (by omega) (by omega)
    have hs : Lower z F U i j (src i Q) := by
      intro u v hu hv
      rw [← Function.iterate_succ_apply]
      exact hl _ _ (by omega) (by omega)
    have hz : atL ((tangent U)^[j] Q) z F = 0 := hl j 0 (by omega) (by omega)
    have hs' : atL ((tangent U)^[j] (src i Q)) z F = 0 := hl j 1 (by omega) (by omega)
    have ha (A B : Source2) : atL (A+B) z F = atL A z F + atL B z F := by
      rw [atL,map_add]
    rw [Function.iterate_succ_apply,adjust_seed,iter_add,iter_add,ha,ha,
      ih ht,ih hq,ih hs,hz,hs',mul_zero,mul_zero,add_zero,add_zero,Function.iterate_succ_apply]

lemma Lower.eq {z : K} {F : Polynomial L} {j : ℕ} {Q : Source2}
    (hl : Lower z F U i j Q) (a : SeedPoly) :
    atL ((adjust i a U)^[j] Q) z F = atL ((tangent U)^[j] Q) z F := by
  simpa only [seed,map_one,one_mul,atL] using adjusted_eval hl a 1

end
end Atlas71.Lift
end UnitLiftLower

section UnitLiftMotion
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false

namespace Atlas71.Lift
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv polyCoeffDeriv_coeff)
open K1 (I K p)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift nodeL seedPair MarkResidues residueAt)
open Koala6971.Order2 (Source2 RawSource2 hasse2 hasse2_add hasse2_mul hasse2_C hasse2_map evalSeedAt)
open Koala7000.Plucker Koala7054.Contact
open scoped Classical

variable {h n C b : ℕ} {D : PoleData h} {Crt : CRTLift D} {i : Fin 2}
variable {z : K} {f : Polynomial K} {P : Source2} {T U : Polynomial L} {j : ℕ}

lemma protectedAt.atMovingFactor
    (hp : protectedAt (D.block i) (singleLift i Crt) n T P)
    (hr : MarkResidues D z f) (hl : Lower z (liftPoly f) U i j P)
    {M N : Polynomial L} (he : D.block i = M*N) (hc : IsCoprime M N)
    {a : SeedPoly} (ha : block M ∣ block U - scalar a*dS i (singleLift i Crt)) :
    M^n ∣ T*atL ((tangent U)^[j] P) z (liftPoly f) := by
  have hv := (hp.move he ha j).atValue hr
  rw [hl.eq,he,mul_pow,mul_right_comm T] at hv
  exact (hc.pow_right.pow).dvd_of_dvd_mul_right ((dvd_mul_right _ _).trans hv)

abbrev pt (x : L) := Polynomial.X - Polynomial.C x

lemma protectedAt.atMoving
    (hp : protectedAt (D.block i) (singleLift i Crt) n T P)
    (hr : MarkResidues D z f) (hl : Lower z (liftPoly f) U i j P)
    {M : Polynomial L} {S : Finset L} (he : D.block i = M*∏ x ∈ S, pt x)
    (hc : ∀ x ∈ S, M.eval x ≠ 0) (hu : M ∣ U) :
    (D.block i)^n ∣ T*atL ((tangent U)^[j] P) z (liftPoly f) := by
  have hcop (x : L) (hx : x ∈ S) : IsCoprime (pt x) M :=
    (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr (by
      rw [Polynomial.dvd_iff_isRoot];exact hc x hx)
  have hcop' (x y : L) (hne : x ≠ y) : IsCoprime (pt x) (pt y) :=
    Polynomial.pairwise_coprime_X_sub_C (Function.injective_id (α:=L)) hne
  rw [he,mul_pow]
  apply (IsCoprime.prod_left hcop).symm.pow.mul_dvd
  · apply hp.atMovingFactor hr hl he (IsCoprime.prod_left hcop).symm (a:=0)
    simpa [scalar,block] using map_dvd (Polynomial.mapRingHom (algebraMap L SeedField)) hu
  rw [← Finset.prod_pow]
  apply Finset.prod_dvd_of_coprime (fun x _ y _ hxy => (hcop' x y hxy).pow)
  intro x hx
  have hx' : D.block i = pt x * (M * ∏ y ∈ S.erase x, pt y) := by
    rw [he,← Finset.mul_prod_erase _ _ hx,mul_left_comm]
  have hxx : (D.block i).eval x = 0 := by rw [hx',Polynomial.eval_mul];simp [pt]
  obtain ⟨a,ha⟩ := simple_match i Crt hr x hxx U
  apply hp.atMovingFactor hr hl hx' _ ha
  exact (hcop x hx).mul_right (IsCoprime.prod_right
    (fun y hy => hcop' x y (Finset.mem_erase.mp hy).1.symm))

structure Motion (H : Polynomial L) (C b : ℕ) where
  R : Polynomial L
  M : Polynomial L
  S : Finset L
  clear : Clears H R
  rne : R ≠ 0
  cost : H.natDegree + 2*R.natDegree ≤ C
  size : M.natDegree ≤ b
  split : H = M * ∏ x ∈ S, pt x
  regular : ∀ x ∈ S, M.eval x ≠ 0

lemma SplitAt.motion {H : Polynomial L} (hs : SplitAt H C b) : Nonempty (Motion H C b) := by
  obtain ⟨R,M,S,hc,hr,hd,hm,he,hx⟩ := hs
  exact ⟨⟨R,M,S,hc,hr,hd,hm,he,hx⟩⟩

variable {H : Polynomial L}

lemma Motion.ne (m : Motion H C b) : m.M ≠ 0 :=
  fun e => m.clear.regular (by rw [m.split,e,zero_mul])

def Motion.weight (m : Motion H C b) (a : ℕ) := (H*m.R^2)^a

lemma Motion.weight_ne (m : Motion H C b) (a : ℕ) : m.weight a ≠ 0 :=
  pow_ne_zero _ (mul_ne_zero m.clear.regular (pow_ne_zero _ m.rne))

lemma Motion.weight_cost (m : Motion H C b) (a : ℕ) : (m.weight a).natDegree ≤ C*a := by
  rw [weight,Polynomial.natDegree_pow,Polynomial.natDegree_mul m.clear.regular (pow_ne_zero _ m.rne),
    Polynomial.natDegree_pow,mul_comm C]
  exact Nat.mul_le_mul_left _ m.cost

lemma Motion.controls (m : Motion (D.block i) C b)
    (hv : validAt (D.block i) (singleLift i Crt) n P)
    (a : ℕ) (hr : MarkResidues D z f) (hu : m.M ∣ U)
    (hl : Lower z (liftPoly f) U i j ((src i)^[a] P)) :
    (D.block i)^n ∣ m.weight a*atL ((tangent U)^[j] ((src i)^[a] P)) z (liftPoly f) := by
  have hp := (protectedAt.start hv).seed_step m.clear i a
  rw [one_mul] at hp
  exact hp.atMoving hr hl m.split m.regular hu

end
end Atlas71.Lift
end UnitLiftMotion

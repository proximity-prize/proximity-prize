import ProximityPrize.SubmissionLower.Asymmetric7029
import ProximityPrize.SubmissionLower.Seal10Escape
import ProximityPrize.SubmissionLower.FrontBranch3

set_option autoImplicit false
set_option Elab.async false

section FullDeriv7054

set_option maxHeartbeats 480000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Contact
noncomputable section

open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv
  polyCoeffDeriv_coeff polyCoeffDeriv_C polyCoeffDeriv_X)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues
  residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X
  hasse2_add hasse2_mul hasse2_map hasse2_natDegree_le grade2 jetOrder2 coeffAt2 atPhysical2
  physical2 evalSeedAt evalAt2 evalAt2_contact sourceHasse2 coeffAt2_sourceHasse2
  seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum
  triIndexSum triPhysical_codim_le)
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

end FullDeriv7054

section FullRules7054

set_option maxHeartbeats 480000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Contact
noncomputable section

open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv
  polyCoeffDeriv_coeff polyCoeffDeriv_C polyCoeffDeriv_X)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues
  residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X
  hasse2_add hasse2_mul hasse2_map hasse2_natDegree_le grade2 jetOrder2 coeffAt2 atPhysical2
  physical2 evalSeedAt evalAt2 evalAt2_contact sourceHasse2 coeffAt2_sourceHasse2
  seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum
  triIndexSum triPhysical_codim_le)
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

lemma varyD_X (i : ι) : varyD δ (MvPolynomial.X i : MvPolynomial ι R) = 0 := by
  classical
  ext a
  rw [varyD_coeff,MvPolynomial.coeff_X,MvPolynomial.coeff_zero]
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

end FullRules7054

section FullTrace7054

set_option maxHeartbeats 480000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Contact
noncomputable section

open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv
  polyCoeffDeriv_coeff polyCoeffDeriv_C polyCoeffDeriv_X)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues
  residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X
  hasse2_add hasse2_mul hasse2_map hasse2_natDegree_le grade2 jetOrder2 coeffAt2 atPhysical2
  physical2 evalSeedAt evalAt2 evalAt2_contact sourceHasse2 coeffAt2_sourceHasse2
  seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum
  triIndexSum triPhysical_codim_le)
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

end FullTrace7054

section FullMinor7054

set_option maxHeartbeats 480000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Contact
noncomputable section

open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv
  polyCoeffDeriv_coeff polyCoeffDeriv_C polyCoeffDeriv_X)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues
  residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X
  hasse2_add hasse2_mul hasse2_map hasse2_natDegree_le grade2 jetOrder2 coeffAt2 atPhysical2
  physical2 evalSeedAt evalAt2 evalAt2_contact sourceHasse2 coeffAt2_sourceHasse2
  seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum
  triIndexSum triPhysical_codim_le)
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

end FullMinor7054

section FullCorrect7054

set_option maxHeartbeats 480000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Contact
noncomputable section

open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv
  polyCoeffDeriv_coeff polyCoeffDeriv_C polyCoeffDeriv_X)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues
  residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X
  hasse2_add hasse2_mul hasse2_map hasse2_natDegree_le grade2 jetOrder2 coeffAt2 atPhysical2
  physical2 evalSeedAt evalAt2 evalAt2_contact sourceHasse2 coeffAt2_sourceHasse2
  seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum
  triIndexSum triPhysical_codim_le)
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

end FullCorrect7054

section FullMotion7054

set_option maxHeartbeats 390000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Contact
noncomputable section

open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv
  polyCoeffDeriv_coeff polyCoeffDeriv_C polyCoeffDeriv_X)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues
  residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X
  hasse2_add hasse2_mul hasse2_map hasse2_natDegree_le grade2 jetOrder2 coeffAt2 atPhysical2
  physical2 evalSeedAt evalAt2 evalAt2_contact sourceHasse2 coeffAt2_sourceHasse2
  seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum
  triIndexSum triPhysical_codim_le)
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

end FullMotion7054

section FullSlices7054

set_option maxHeartbeats 340000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Contact
noncomputable section

open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv
  polyCoeffDeriv_coeff polyCoeffDeriv_C polyCoeffDeriv_X)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues
  residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X
  hasse2_add hasse2_mul hasse2_map hasse2_natDegree_le grade2 jetOrder2 coeffAt2 atPhysical2
  physical2 evalSeedAt evalAt2 evalAt2_contact sourceHasse2 coeffAt2_sourceHasse2
  seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum
  triIndexSum triPhysical_codim_le)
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

end FullSlices7054

section FullSeeds7054

set_option maxHeartbeats 490000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Contact
noncomputable section

open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv
  polyCoeffDeriv_coeff polyCoeffDeriv_C polyCoeffDeriv_X)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues
  residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X
  hasse2_add hasse2_mul hasse2_map hasse2_natDegree_le grade2 jetOrder2 coeffAt2 atPhysical2
  physical2 evalSeedAt evalAt2 evalAt2_contact sourceHasse2 coeffAt2_sourceHasse2
  seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum
  triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators

variable {R : Type} [CommRing R] {ι : Type}

variable {H : Polynomial L} {l : Polynomial SeedField} {P : Source2} {n : ℕ}


variable {h g : ℕ} {D : PoleData h} {Crt : CRTLift D} {i : Fin 2}

lemma validAt.of_slice (hv : P ∈ singleBlockPoleSliceSpace Crt i n g) :
    validAt (D.block i) (singleLift i Crt) n P := by
  have hq := mem_singleBlockPoleSpace_of_sliceSpace Crt i n g hv
  have h0 : MvPolynomial.C ((block (D.block i))^n) ∣ shift (D.block i)
      (singleLift i Crt) (sourceHasse2 i 0 P) := hq 0 (Nat.zero_le _)
  rw [hasse_id,map_pow] at h0
  exact h0

lemma validAt.to_pole (hv : validAt (D.block i) (singleLift i Crt) n P)
    {z : K} {f : Polynomial K} (hres : MarkResidues D z f) :
    (D.block i)^n ∣ evalAt2 P z f := by
  have hm : P ∈ singleBlockPoleSpace Crt i n 0 := by
    intro r hr
    change MvPolynomial.C ((block (D.block i))^n) ∣ shift (D.block i)
      (singleLift i Crt) (sourceHasse2 i r P)
    rw [Nat.eq_zero_of_le_zero hr,hasse_id,map_pow]
    exact hv
  simpa only [hasse_id] using evalAt2_single_pole Crt i hm hres 0 le_rfl

lemma validAt.seed_pow (hv : validAt H l n P) (ha : H ≠ 0) (i : Fin 2) (a : ℕ) :
    validAt H l (n-3*a) ((src i)^[a] P) := by
  induction a with
  | zero => simpa only [mul_zero,Nat.sub_zero,Function.iterate_zero_apply] using hv
  | succ a ih =>
    rw [Function.iterate_succ_apply',Nat.mul_succ,← Nat.sub_sub]
    exact ih.seed ha i

abbrev mixed (a b : ℕ) (P : Source2) := (src 1)^[b] ((src 0)^[a] P)

lemma first_pole (hv : P ∈ singleBlockPoleSliceSpace Crt 0 n g) (a b : ℕ) :
    validAt (D.block 0) (singleLift 0 Crt) (n-3*a) (mixed a b P) := by
  rw [mixed,(seed_comm 1 0).iterate_iterate b a P]
  exact (validAt.of_slice (keep_slice hv b)).seed_pow (D.monic 0).ne_zero 0 a

lemma second_pole (hv : P ∈ singleBlockPoleSliceSpace Crt 1 n g) (a b : ℕ) :
    validAt (D.block 1) (singleLift 1 Crt) (n-3*b) (mixed a b P) := by
  exact (validAt.of_slice (keep_slice hv a)).seed_pow (D.monic 1).ne_zero 1 b


end
end Koala7054.Contact

end FullSeeds7054

section FullNodes7054

set_option maxHeartbeats 1380000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Contact
noncomputable section

open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv
  polyCoeffDeriv_coeff polyCoeffDeriv_C polyCoeffDeriv_X)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues
  residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X
  hasse2_add hasse2_mul hasse2_map hasse2_natDegree_le grade2 jetOrder2 coeffAt2 atPhysical2
  physical2 evalSeedAt evalAt2 evalAt2_contact sourceHasse2 coeffAt2_sourceHasse2
  seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum
  triIndexSum triPhysical_codim_le)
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

end FullNodes7054

section FullLines7054

set_option maxHeartbeats 590000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Contact
noncomputable section

open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv
  polyCoeffDeriv_coeff polyCoeffDeriv_C polyCoeffDeriv_X)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues
  residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X
  hasse2_add hasse2_mul hasse2_map hasse2_natDegree_le grade2 jetOrder2 coeffAt2 atPhysical2
  physical2 evalSeedAt evalAt2 evalAt2_contact sourceHasse2 coeffAt2_sourceHasse2
  seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum
  triIndexSum triPhysical_codim_le)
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

end FullLines7054

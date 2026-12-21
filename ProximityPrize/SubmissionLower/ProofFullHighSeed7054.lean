import ProximityPrize.SubmissionLower.ProofFullDeriv7054
import ProximityPrize.SubmissionLower.ProofFullResidue7054
import ProximityPrize.SubmissionLower.ProofFullShift7054

set_option autoImplicit false
set_option Elab.async false

section FullHighSeed7054

set_option maxHeartbeats 510000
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

end FullHighSeed7054

section FullDouble7054

set_option maxHeartbeats 700000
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

end FullDouble7054

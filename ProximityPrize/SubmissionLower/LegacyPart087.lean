-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart086

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
universe u
open IsLocalRing
variable {F K L : Type u} [Field F] [Field K] [Field L]
    [Algebra F[X] K] [IsFractionRing F[X] K]
    [Algebra K L] [Algebra F[X] L] [IsScalarTower F[X] K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Algebra.EssFiniteType ℤ F[X]] {p : ℕ}
local notation "ρ" => algebraMap F[X] L
variable {S : Finset F} {U G : F[X]} {q : Polynomial (F[X])} {m : ℕ}
variable [CharP F p] {d : Derivation ℤ F F}
def response (m : ℕ) (l U : F[X]) (q : Polynomial (F[X])) (d : Derivation ℤ F F) :=
  probe m m l U q (derivative q) (byCoeff (speed F) q) (byCoeff (byCoeff d) q)
def bare (m : ℕ) (l U : F[X]) (q : Polynomial (F[X])) :=
  probe m m l U q (derivative q) (byCoeff (speed F) q) 0
def steady (d : Derivation ℤ F F) (S : Finset F) (U : F[X]) : Prop :=
  ∀ i ∈ S, d i = 0 ∧ d (U.eval i) = 0
theorem constant_d (d : Derivation ℤ F F) (x : F) :
    byCoeff d (C x) = C (d x) := by
  letI : Differential F := ⟨d⟩
  exact Differential.mapCoeffs_C x
include K in
theorem common_factor (h : SmallSplit K L p) (hs : (q.map ρ).Splits)
    (he : q.natDegree = m) (hm : 0 < m) (hst : steady d S U)
    (hn : G ≠ 0) (hd : G.natDegree < p)
    (hv : ∀ j, G ∣ (bare m (nodes S) U q).coeff j) (i : ℕ) :
    G ∣ (response m (nodes S) U q d).coeff i := by
  letI : Differential F := ⟨d⟩
  obtain ⟨D,R,fr,hD,hR⟩ := build_frame (F:=F) (K:=K) (L:=L)
  have hR' (a : F[X]) : R (ρ a) = ρ (byCoeff d a) := by
    rw [hR,Differential.implicitDeriv,add_apply,smul_apply,smul_eq_mul,zero_mul,add_zero]
    rfl
  have hst' : fixedSites R S U := by
    intro t ht
    rw [hR',hR',constant_d,constant_d,(hst t ht).1,(hst t ht).2,map_zero,map_zero]
    exact ⟨rfl,rfl⟩
  let j := derivative q
  let b := byCoeff (speed F) q
  let c := byCoeff (byCoeff d) q
  let read (p : Polynomial (F[X])) (y : L) := eval y (p.map ρ)
  have hj : j.natDegree < m := (natDegree_derivative_lt
    (show q.natDegree ≠ 0 by omega)).trans_eq he
  have hb : b.natDegree ≤ m := (byCoeff_le _ _).trans_eq he
  have hc : c.natDegree ≤ m := (byCoeff_le _ _).trans_eq he
  refine polar h hn hd fr hst' (q.map ρ).roots ((q.map ρ).leadingCoeff ^ m)
    (read j) (read b) (read c) ?_ ?_ ?_ ?_ hv i
  · intro y hy
    exact rule_root (d:=speed F) hD (isRoot_of_mem_roots hy)
  · intro y hy
    exact rule_root hR' (isRoot_of_mem_roots hy)
  · have hu := probe_product (nodes S) U he (inj_base K) hj hb
      (show (0 : Polynomial (F[X])).natDegree ≤ m by simp) hs
    simp only [Polynomial.map_zero,eval_zero,arrow_zero] at hu
    exact hu
  · exact probe_product (nodes S) U he (inj_base K) hj hb hc hs
end Koala73.Polar
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
universe u
variable {F : Type u} [Field F] [Algebra.EssFiniteType ℤ F[X]]
variable {S : Finset F} {U G : F[X]} {q : Polynomial (F[X])} {m p : ℕ}
variable [CharP F p] {d : Derivation ℤ F F}
local notation "κ" => FractionRing (F[X])
local notation "η" => algebraMap F[X] (FractionRing (F[X]))
theorem universal (hh : m < p)
    (hq : (q.map η).Separable) (he : q.natDegree = m) (hm : 0 < m) (hst : steady d S U)
    (hn : G ≠ 0) (hd : G.natDegree < p)
    (hv : ∀ j, G ∣ (bare m (nodes S) U q).coeff j) (i : ℕ) :
    G ∣ (response m (nodes S) U q d).coeff i := by
  let L := (q.map η).SplittingField
  have : IsScalarTower F[X] κ L := by infer_instance
  have : IsGalois κ L := IsGalois.of_separable_splitting_field hq
  have hs : (q.map (algebraMap F[X] L)).Splits := by
    rw [IsScalarTower.algebraMap_eq F[X] κ L,← Polynomial.map_map]
    exact SplittingField.splits _
  have hl : SmallSplit κ L p := by
    refine ⟨q.map η,?_,inferInstance⟩
    rw [natDegree_map_eq_of_injective (IsFractionRing.injective F[X] κ),he]
    exact hh
  exact common_factor hl hs he hm hst hn hd hv i
end Koala73.Polar
end
end

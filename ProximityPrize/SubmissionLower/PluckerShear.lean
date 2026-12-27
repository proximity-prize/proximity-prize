-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.PluckerSources
set_option linter.all false

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
namespace Koala7000.Plucker
noncomputable section
open Polynomial MvPolynomial Finset
open Koala7000.TriNodeRank (TriSupport triCount LocalJet localShear localTrunc coeff_localTrunc)
open Koala6971.Order2 (TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X hasse2_add hasse2_mul)
open K1_14_1 (otherBlock)
open K1_14_1_7 (Seed SeedFrac Exponent residue)
open scoped Polynomial BigOperators
section SimplePoleKerSec
variable {F : Type} [Field F]
def shearToFwd (R : Type*) [CommRing R] :
    MvPolynomial (Fin 3) (Polynomial R) →ₐ[Polynomial R] MvPolynomial (Fin 3) (Polynomial R) :=
  MvPolynomial.aeval
    ![MvPolynomial.X 2,
      MvPolynomial.X 0 + MvPolynomial.C Polynomial.X * MvPolynomial.X 1,
      MvPolynomial.X 1 + MvPolynomial.C Polynomial.X * MvPolynomial.X 2]
lemma fwdX_C_dvd_of_localTrunc_zero {R : Type*} [CommRing R] (φ : F →+* R) (L : ℕ)
    (Q : LocalJet F) (hQ : localTrunc F L (localShear F Q) = 0) :
    (MvPolynomial.C (Polynomial.X ^ L) : MvPolynomial (Fin 3) (Polynomial R)) ∣
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Polynomial.mapRingHom φ))
        ![MvPolynomial.C Polynomial.X * MvPolynomial.X 0,
          MvPolynomial.X 0 + MvPolynomial.C Polynomial.X * MvPolynomial.X 1,
          MvPolynomial.X 1 + MvPolynomial.C Polynomial.X * MvPolynomial.X 2] Q := by

  have hdvd_loc : (MvPolynomial.C (Polynomial.X ^ L) : LocalJet F) ∣ localShear F Q := by
    rw [MvPolynomial.C_dvd_iff_dvd_coeff]
    intro e
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    have hc := congrArg (fun H : LocalJet F => (H.coeff e).coeff d) hQ
    rw [coeff_localTrunc, if_pos hd] at hc
    simpa using hc

  let mapφ : LocalJet F →+* MvPolynomial (Fin 3) (Polynomial R) :=
    MvPolynomial.map (Polynomial.mapRingHom φ)
  have hdvd_map : (MvPolynomial.C (Polynomial.X ^ L) : MvPolynomial (Fin 3) (Polynomial R)) ∣
      shearToFwd R (mapφ (localShear F Q)) := by
    obtain ⟨U, hU⟩ := hdvd_loc
    refine ⟨shearToFwd R (mapφ U), ?_⟩
    rw [hU, map_mul, map_mul]
    congr 1
    simp [mapφ, shearToFwd]

  have hcomp : (shearToFwd R).toRingHom.comp (mapφ.comp (localShear F).toRingHom) =
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Polynomial.mapRingHom φ))
        ![MvPolynomial.C Polynomial.X * MvPolynomial.X 0,
          MvPolynomial.X 0 + MvPolynomial.C Polynomial.X * MvPolynomial.X 1,
          MvPolynomial.X 1 + MvPolynomial.C Polynomial.X * MvPolynomial.X 2] := by
    apply MvPolynomial.ringHom_ext
    · intro p
      simp [shearToFwd, mapφ, localShear]
    · intro j
      fin_cases j
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          MvPolynomial.eval₂Hom_X', Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
          localShear, mapφ, shearToFwd, MvPolynomial.aeval_X,
          map_add, map_sub, map_mul, map_pow, MvPolynomial.map_C, MvPolynomial.map_X,
          Polynomial.coe_mapRingHom, Polynomial.map_X, Polynomial.map_pow,
          MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        ring
      · simp [localShear, mapφ, shearToFwd]
      · simp [localShear, mapφ, shearToFwd]
  rw [← RingHom.congr_fun hcomp Q]
  exact hdvd_map
def embedUnivarSeed (i : Fin 2) (p : Polynomial F) : Seed F :=
  Polynomial.aeval (MvPolynomial.X i) p
lemma embedUnivarSeed_coeff (i : Fin 2) (p : Polynomial F) (s : Fin 2 →₀ ℕ) :
    (embedUnivarSeed i p).coeff s = if s (otherBlock i) = 0 then p.coeff (s i) else 0 := by
  classical
  have hoth_ne : otherBlock i ≠ i := by fin_cases i <;> decide
  have hfin2_cases : ∀ j : Fin 2, j ≠ i → j = otherBlock i := by
    intro j hj; fin_cases i <;> fin_cases j <;> simp_all [otherBlock]
  induction p using Polynomial.induction_on' with
  | add p1 p2 h1 h2 =>
    simp only [embedUnivarSeed, map_add, MvPolynomial.coeff_add, Polynomial.coeff_add]
    rw [← embedUnivarSeed, ← embedUnivarSeed, h1, h2]
    split_ifs <;> simp
  | monomial k c =>
    rw [embedUnivarSeed, Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
      MvPolynomial.coeff_monomial, Polynomial.coeff_monomial, Finsupp.single_apply]
    by_cases ho : s (otherBlock i) = 0
    · rw [if_pos ho]
      by_cases hk : k = s i
      · have hseq : Finsupp.single i k = s := by
          ext j; by_cases hji : j = i
          · rw [hji, Finsupp.single_eq_same, hk]
          · rw [hfin2_cases j hji, Finsupp.single_eq_of_ne hoth_ne, ho]
        rw [if_pos hseq, if_pos hk]
      · have hsne : Finsupp.single i k ≠ s := fun h => hk (by simpa using congrArg (fun f => f i) h)
        rw [if_neg hsne, if_neg hk]
    · rw [if_neg ho]
      have hsne : Finsupp.single i k ≠ s := by
        intro h; apply ho
        have := congrArg (fun f : Fin 2 →₀ ℕ => f (otherBlock i)) h
        rw [Finsupp.single_eq_of_ne hoth_ne] at this; exact this.symm
      rw [if_neg hsne]
lemma embedUnivarSeed_injective (i : Fin 2) : Function.Injective (embedUnivarSeed (F := F) i) := by
  intro p q h
  apply Polynomial.ext; intro k
  have hc := congrArg (fun f : Seed F => f.coeff (Finsupp.single i k)) h
  rw [embedUnivarSeed_coeff, embedUnivarSeed_coeff] at hc
  have hne : otherBlock i ≠ i := by fin_cases i <;> decide
  simpa [Finsupp.single_eq_of_ne hne] using hc

/-- Factor the monomial calculation before applying the coefficient expansion. -/
theorem forward_constant_monomial (t : SeedFrac F) (e : Fin 3 →₀ ℕ)
    (p : Polynomial (Seed F)) :
    forward2Gen Polynomial.X (Polynomial.C t) (MvPolynomial.monomial e p) =
      MvPolynomial.C (p.map (algebraMap (Seed F) (SeedFrac F))) *
        (MvPolynomial.C Polynomial.X * MvPolynomial.X 0 + MvPolynomial.C (Polynomial.C t)) ^ e 0 *
        (MvPolynomial.C Polynomial.X * MvPolynomial.X 1 + MvPolynomial.X 0) ^ e 1 *
        (MvPolynomial.C Polynomial.X * MvPolynomial.X 2 + MvPolynomial.X 1) ^ e 2 := by
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_three]
  simp only [map_mul, map_pow]
  have hC : forward2Gen Polynomial.X (Polynomial.C t) (MvPolynomial.C p) =
      MvPolynomial.C (p.map (algebraMap (Seed F) (SeedFrac F))) := by
    change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C p) = _
    rw [MvPolynomial.eval₂Hom_C]
    rfl
  let h := Polynomial.X.map (algebraMap F (SeedFrac F))
  have hx : h = Polynomial.X := Polynomial.map_X _
  have hX0 : forward2Gen Polynomial.X (Polynomial.C t) (MvPolynomial.X 0) =
      MvPolynomial.C Polynomial.X * MvPolynomial.X 0 + MvPolynomial.C (Polynomial.C t) := by
    change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 0) = _
    rw [MvPolynomial.eval₂Hom_X']
    change MvPolynomial.C h * MvPolynomial.X 0 + MvPolynomial.C (Polynomial.C t) = _
    rw [hx]
  have hX1 : forward2Gen Polynomial.X (Polynomial.C t) (MvPolynomial.X 1) =
      MvPolynomial.C Polynomial.X * MvPolynomial.X 1 + MvPolynomial.X 0 := by
    change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 1) = _
    rw [MvPolynomial.eval₂Hom_X']
    change MvPolynomial.C h * MvPolynomial.X 1 +
      MvPolynomial.C h.derivative * MvPolynomial.X 0 + MvPolynomial.C (Polynomial.C t).derivative = _
    rw [hx, Polynomial.derivative_X, Polynomial.derivative_C, map_one, map_zero, one_mul, add_zero]
  have hX2 : forward2Gen Polynomial.X (Polynomial.C t) (MvPolynomial.X 2) =
      MvPolynomial.C Polynomial.X * MvPolynomial.X 2 + MvPolynomial.X 1 := by
    change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 2) = _
    rw [MvPolynomial.eval₂Hom_X']
    change MvPolynomial.C h * MvPolynomial.X 2 +
      MvPolynomial.C h.derivative * MvPolynomial.X 1 +
      MvPolynomial.C (hasse2 h) * MvPolynomial.X 0 + MvPolynomial.C (hasse2 (Polynomial.C t)) = _
    rw [hx, Polynomial.derivative_X, hasse2_X, hasse2_C, map_one, map_zero,
      one_mul, zero_mul, add_zero, add_zero]
  rw [hC, hX0, hX1, hX2]
  simp only [mul_assoc]

end SimplePoleKerSec
end
end Koala7000.Plucker
end

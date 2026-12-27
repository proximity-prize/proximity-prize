import ProximityPrize.SubmissionLower.LiftJet
set_option Elab.async false
set_option linter.all false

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
    line (specialize (tangent U P) z) F U = (line (specialize P z) F U).derivative := by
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
      Polynomial.C (j.factorial:L) * (line (specialize P z) F U).coeff j := by
  have ht (n : ℕ) : line (specialize ((tangent U)^[n] P) z) F U =
      Polynomial.derivative^[n] (line (specialize P z) F U) := by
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

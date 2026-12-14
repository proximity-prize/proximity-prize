import ProximityPrize.SubmissionBinaryLower.B6401Params
import ProximityPrize.SubmissionBinaryLower.B6401QuotInterp

/-! The first scalar interpolant from the 64.19 scalar assembly, specialized
to agreement 1,480,504 and weight 14A − 1. -/

namespace ProximityPrize.SubmissionBinaryLower.B6430ScalarFirst

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp
open scoped Classical BigOperators

set_option maxHeartbeats 3000000
set_option maxRecDepth 6500

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

abbrev agreement : ℕ := 1479222
abbrev weight : ℕ := 20709107

def Agrees (u : I → K) (P : K[X]) : Prop :=
  P.natDegree ≤ wY ∧
    agreement ≤ (Finset.univ.filter fun i : I => P.eval (BinaryIRSProfile.domain i) = u i).card

def ScalarListBound (cap : ℕ) : Prop :=
  ∀ (u : I → K) (T : Finset (K[X])), (∀ P ∈ T, Agrees u P) → T.card ≤ cap

theorem scalar_first_surplus :
    2097152 * rankKerD 7 3 < varsKerDExact wY weight 3 := by
  have hr : rankKerD 7 3 = 158 := by
    unfold rankKerD
    rw [show min (3 + 1) 7 = 4 by rfl]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have hv : varsKerDExact wY weight 3 = 333176569 := by
    unfold varsKerDExact wY weight
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, show (2 : ℕ) = 1 + 1 by rfl]
    norm_num
  rw [hr, hv]
  norm_num

theorem scalar_first (u : I → K) :
    ∃ Q : ContactPoly K, Q ≠ 0 ∧ contactDeriv Q = 0 ∧ Q.natDegree ≤ 3 ∧ wdeg wY Q ≤ weight ∧
      ∀ P : K[X], Agrees u P → evalContact Q P = 0 := by
  classical
  have hsurp : Fintype.card I * rankKerD 7 3 * (0 + 1) + 0 * yWeightSum wY weight 3 <
      varsKerDExact wY weight 3 * (0 + 1) := by
    have hcard : Fintype.card I = 2097152 := BinaryIRSProfile.card_index
    have h0 : 0 * yWeightSum wY weight 3 = 0 := Nat.zero_mul _
    have h1 : (0 : ℕ) + 1 = 1 := rfl
    rw [hcard, h0, h1, Nat.add_zero, Nat.mul_one, Nat.mul_one]
    exact scalar_first_surplus
  obtain ⟨Qz, q_coord, hQz_eq, hQz_ne, _, hQz_deg, hQz_wdeg, hQz_wYZ, _, hQz_van⟩ :=
    exists_global_contact_interpolant_wtd BinaryIRSProfile.domain (fun i => Polynomial.C (u i))
      (dy := 0) (wY := wY) (W0 := weight) (s0 := 3) (m0 := 7) (D_ZF := 0)
      (by norm_num [wY]) (fun _ => by simp) (by simp) hsurp
  let Q0 : ContactPoly K := evalZContact Qz 0
  have hQ0_ne : Q0 ≠ 0 := by
    intro h0; apply hQz_ne
    apply Polynomial.ext; intro k; apply Polynomial.ext; intro j; apply Polynomial.ext; intro i
    have hdeg0 : (((Qz.coeff k).coeff j).coeff i).natDegree = 0 :=
      Nat.eq_zero_of_le_zero (natDegree_Z_le_of_wYZ hQz_wYZ k j i)
    have hC := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hev0 : (((Qz.coeff k).coeff j).coeff i).eval 0 = 0 := by
      have h1 := congrArg (fun Q : ContactPoly K => ((Q.coeff k).coeff j).coeff i) h0
      simpa [Q0, evalZContact] using h1
    rw [hC, Polynomial.eval_C] at hev0
    rw [hC, hev0, map_zero, Polynomial.coeff_zero, Polynomial.coeff_zero, Polynomial.coeff_zero]
  have hQ0_deg : Q0.natDegree ≤ 3 := Polynomial.natDegree_map_le.trans hQz_deg
  have hQ0_wdeg : wdeg wY Q0 ≤ weight := by
    rw [wdeg_le_iff]
    intro k j i hnz
    have hnz' : ((Qz.coeff k).coeff j).coeff i ≠ 0 :=
      fun h => hnz (by simp [Q0, evalZContact, h])
    exact (wdeg_le_iff wY weight Qz).mp hQz_wdeg k j i hnz'
  let term (e : KerDIdx wY weight 3) : ContactPoly K :=
    cC ((q_coord e).eval 0) * kerDBasisPoly e.1
  have hsum : Q0 = ∑ e, term e := by
    dsimp only [Q0]
    rw [hQz_eq]
    unfold evalZContact
    rw [Polynomial.map_sum]
    apply Finset.sum_congr rfl
    intro e _
    rw [Polynomial.map_mul]
    exact congrArg₂ (· * ·) (evalZContact_cC (q_coord e) 0)
      (evalZContact_kerDBasisPoly e.1 0)
  have hQ0_deriv : contactDeriv Q0 = 0 := by
    have hz (U : Finset (KerDIdx wY weight 3)) : contactDeriv (∑ e ∈ U, term e) = 0 := by
      induction U using Finset.induction_on with
      | empty => ext k j i; simp [coeff_contactDeriv, coeff_dXBi]
      | insert e U he ih =>
        rw [Finset.sum_insert he, contactDeriv_add, ih]
        simp [term, contactDeriv_mul, contactDeriv_cC, contactDeriv_kerDBasisPoly]
    rw [hsum]
    exact hz Finset.univ
  refine ⟨Q0, hQ0_ne, hQ0_deriv, hQ0_deg, hQ0_wdeg, ?_⟩
  intro P hP
  obtain ⟨hPdeg, hPcard⟩ := hP
  dsimp only [Q0]
  rw [hQz_eq]
  refine evalContact_eq_zero_of_global_coords BinaryIRSProfile.domain (fun i => Polynomial.C (u i))
    (A := agreement)
    (by norm_num [wY]) (by norm_num [weight, agreement]) q_coord hQz_van 0 P hPdeg
    (Finset.univ.filter fun i : I => P.eval (BinaryIRSProfile.domain i) = u i) hPcard ?_
  intro i hi
  simpa [Polynomial.eval_C] using (Finset.mem_filter.mp hi).2

end ProximityPrize.SubmissionBinaryLower.B6430ScalarFirst

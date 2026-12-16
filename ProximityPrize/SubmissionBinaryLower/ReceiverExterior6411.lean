import ProximityPrize.SubmissionBinaryLower.NativeReceiverGlobal6411
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open B6401FactorBound B6402HardFactor B6401Params B6407Table4Common B6407NativeLabelAssembly B6407ZeroMiddle
open B6407ExteriorNative ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
local notation (priority := high) "X" => Polynomial.X
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000

/-- At a fixed cubic divisor of the slope leading form, the native syzygy makes both free
coefficients above degree one vanish modulo the square after clearing its spatial denominator. -/
theorem free_quartic_square_cost (D : KerD45Data) (S : KerD45Syzygy D) (mid : D.gj 1=0)
    (d : L[X]) (multi : d^3 ∣ (D.gj 2).map jK) :
    ∀ j : ℕ, 2≤j → d^2∣(S.p.comp (X^2)).map jK*(D.f0.coeff j).map jK := by
  classical
  obtain ⟨e,ae⟩ := multi
  have ad : d^2∣((D.gj 2).map jK).derivative := by
    rw [ae,derivative_mul,derivative_pow]
    refine ⟨C (3:L)*d.derivative*e+d*e.derivative,?_⟩
    ring
  have aq : d^2∣(D.gj 2).map jK := ⟨d*e,by rw [ae]; ring⟩
  obtain ⟨c,b⟩ := (even_odd_pair_eq_zero_iff (D.Cj 1) (D.Bj 1)).mp mid
  have hsyz := S.hsyz 1
  rw [c,b,mul_zero,mul_zero,add_zero,add_zero] at hsyz
  have p1 := (mul_eq_zero.mp hsyz).resolve_left S.hp
  intro j hj
  by_cases upper : 5<j
  · rw [coeff_eq_zero_of_natDegree_lt (D.f0_natDegree_le.trans_lt upper),Polynomial.map_zero,mul_zero]
    exact dvd_zero _
  interval_cases j <;> try omega
  · have hc : D.f0.coeff 2=(D.Pj 1).comp (X^2) := D.f0_coeff_even 1
    rw [hc,p1,zero_comp,Polynomial.map_zero,mul_zero]
    exact dvd_zero _
  · have hc : D.f0.coeff 3=(D.Bj 1).comp (X^2) := D.f0_coeff_odd 1
    rw [hc,b,zero_comp,Polynomial.map_zero,mul_zero]
    exact dvd_zero _
  · have hc : D.f0.coeff 4=(D.Pj 2).comp (X^2) := D.f0_coeff_even 2
    have prod := congrArg (Polynomial.map jK) (syzygy_derivative S 2)
    simp only [derivative_mul,Polynomial.map_add,Polynomial.map_mul,←derivative_map] at prod
    rw [hc,←prod]
    exact dvd_add (dvd_mul_of_dvd_left ad _) (dvd_mul_of_dvd_left aq _)
  · have hc : D.f0.coeff 5=(D.Bj 2).comp (X^2) := D.f0_coeff_odd 2
    rw [hc,←gj_derivative,←derivative_map]
    exact dvd_mul_of_dvd_right ad _

#print axioms free_quartic_square_cost
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace

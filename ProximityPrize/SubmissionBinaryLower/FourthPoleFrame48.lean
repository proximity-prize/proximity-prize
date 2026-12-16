import ProximityPrize.SubmissionBinaryLower.FourthPoleColumn48
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Pole48
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open P64Found P64LineOrder
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5200
local notation (priority := high) "X" => Polynomial.X
variable {K : Type} [Field K] [CharP K 2]
noncomputable section
open B6407MixedGradedShear B6402ExceptionalSystem B6407TotalDegree P64Caps.Weighted
open B6402MissedFibres
structure Frame (r A μ:K[X]) (F:ContactPoly K) where
  H : K[X][X]
  J : K[X][X]
  L : K[X][X]
  rn : r≠0
  dr : r.derivative=0
  hd : (F.coeff 1).natDegree≤4
  fd : (F.coeff 0).natDegree≤5
  cp : IsCoprime r ((F.coeff 1).coeff 4)
  flat : ((F.coeff 1).coeff 4*A).derivative=0
  slope : (F.coeff 0).coeff 5=((F.coeff 1).coeff 4).derivative
  cop : IsCoprime H.leadingCoeff r
  deg : H.natDegree=4
  h : pull μ r (F.coeff 1)=C r^4*H
  f : pull μ r (F.coeff 0)=C r^4*(C r*J+H*L)

namespace Frame
variable {r A μ:K[X]} {F:ContactPoly K} (x:Frame r A μ F)
theorem cone (G:ContactPoly K) (s:ℕ) :
    Cone s μ r x.H (F.resultant G 1 s) :=
  from_shape _ _ _ _ _ _ _ _ x.rn x.cop x.deg x.h x.f

include x
theorem pay (Q:K[X][X]) (p k:ℕ)
    (fl:flow (F.coeff 0) (F.coeff 1) Q=0)
    (hi:∀i,k < i → r^p∣Q.coeff i) :
    r^p∣(A^(k%2)*Q.coeff k).derivative := by
  apply transport_flat _ _ _ _ _ x.cp.pow_left x.flat
  rw [←x.slope]
  exact div_flow _ _ _ _ _ fl x.hd x.fd (by rw [derivative_pow,x.dr,mul_zero]) hi
end Frame

def specialize (Q:BiPoly (Polynomial K)) (z:K) : BiPoly K :=
  Q.map (Polynomial.mapRingHom (evalRingHom z))

theorem spec_coeff (Q:BiPoly (Polynomial K)) (z:K) (k:ℕ) :
    (specialize Q z).coeff k=(Q.coeff k).map (evalRingHom z) := by
  rw [specialize,coeff_map];rfl

theorem spec_res (F G:ContactPoly (Polynomial K)) (s:ℕ) (z:K) :
    specialize (F.resultant G 1 s) z =
      (evalZContact F z).resultant (evalZContact G z) 1 s := by
  rw [resultant_deg1_char2,resultant_deg1_char2]
  unfold specialize evalZContact
  rw [Polynomial.map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Polynomial.map_mul,Polynomial.map_pow,coeff_map]
  rfl

theorem pole_down (Q:BiPoly (Polynomial K)) (J:ℕ) (Qd:Q.natDegree≤ J)
    (r:K→ K[X]) (S:Finset K) (p:ℕ)
    (step:∀k≤ J,(∀i,k < i → ∀z∈S,r z^p∣(specialize Q z).coeff i) →
      ∀z∈S,r z^p∣(specialize Q z).coeff k) :
    ∀z∈S,∀k,r z^p∣(specialize Q z).coeff k := by
  have H (n k:ℕ) (hn:J+1≤ k+n) : ∀z∈S,r z^p∣(specialize Q z).coeff k := by
    induction n generalizing k with
    | zero =>
      intro z _
      rw [spec_coeff,coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree< k),Polynomial.map_zero]
      exact dvd_zero _
    | succ n ih =>
      by_cases h : k≤ J
      · exact step k h (fun i hi=>ih i (by omega))
      exact ih k (by omega)
  exact fun z hz k => H (J+1) k (by omega) z hz


end
end ProximityPrize.SubmissionBinaryLower.Pole48

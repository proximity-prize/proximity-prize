import ProximityPrize.SubmissionBinaryLower.FourthPoleHits48
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Pole48
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open P64Found P64LineOrder
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 5200
local notation (priority := high) "X" => Polynomial.X
variable {K : Type} [Field K] [CharP K 2]
noncomputable section
open B6407MixedGradedShear B6402ExceptionalSystem B6407TotalDegree P64Caps.Weighted
open B6402MissedFibres Tangent47
namespace Mandatory
theorem joint_cancel (D I t L H V W:K[X]) (s b:ℕ)
    (it:I∣t) (cop:IsCoprime D I) (hn:H≠0)
    (eq:t^(4*s)*V = H^s*W)
    (fac:H=D*I*L) (free:IsCoprime t L)
    (dD:D^s∣V) (dI:I^(s+2*b)∣V) :
    t^(4*s)*I^(2*b)∣W := by
  obtain ⟨P,hP⟩:=cop.pow.mul_dvd dD dI
  have E: (D*I)^s*(t^(4*s)*I^(2*b)*P)=(D*I)^s*(L^s*W) := by
    rw [fac,hP,mul_pow (D*I),pow_add] at eq
    rw [mul_pow D I] at eq ⊢
    linear_combination eq
  have nd:D*I≠0:=left_ne_zero_of_mul (fac ▸ hn)
  have lift:IsCoprime (t^(4*s)*I^(2*b)) (L^s):= free.pow.mul_left (free.of_isCoprime_of_dvd_left it).pow
  exact lift.dvd_of_dvd_mul_left ⟨P,(mul_left_cancel₀ (pow_ne_zero _ nd) E).symm⟩

theorem raw_pay (z:K) (P D I t L:K[X]) (F G:ContactPoly (Polynomial K)) (s b:ℕ) (Q:Tri K)
    (fd:F.natDegree≤1) (gd:G.natDegree≤ s)
    (onF:evalContact (evalZContact F z) P=0)
    (it:I∣t) (cop:IsCoprime D I) (hn:((evalZContact F z).coeff 1).eval P≠0)
    (eq:F.resultant G 1 s=C ((t^(4*s)).map C)*Q)
    (fac:((evalZContact F z).coeff 1).eval P=D*I*L) (free:IsCoprime t L)
    (dD:Order D (taylor P (specialize Q z)) s)
    (dI:Order I (taylor P (specialize Q z)) (s+2*b)) :
    t^(4*s)*I^(2*b)∣evalContact (evalZContact G z) P := by
  have e:=resultant_on_witness _ (evalZContact G z) P s (natDegree_map_le.trans fd)
      (natDegree_map_le.trans gd) onF
  change ((evalZContact F z).resultant _ 1 s).eval P=_ at e
  rw [←spec_res,spec_multiple _ _ _ _ eq,eval_mul,eval_C] at e
  exact joint_cancel D I t L _ _ _ s b it cop hn e fac free
    (Order.dvd _ _ _ _ dD) (Order.dvd _ _ _ _ dI)
end Mandatory

theorem shift_cap (Q R M:Tri K) (x:K) (y:K[X]) {q h:ℕ}
    (hy:y.natDegree≤ q) (hp:WtLE 0 q 1 h Q)
    (qn:Q≠0) (eq:Q=M*R) :
    ∀j i,(((lineShiftHom x y R).coeff j).coeff i).natDegree≤ h := by
  apply B6402LocatorDivision.quotient_seed (lineShiftHom x y Q) (lineShiftHom x y M)
  · exact (lineShift_eq_zero_iff Q x y).not.mpr qn
  · rw [eq,map_mul]
  intro j i
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro l hl
  by_contra hn
  have hh:=P64C6Weights.lineShift_weight Q x y q h hp hy i j l hn
  simp only [zero_mul,zero_add,one_mul] at hh
  omega


end
end ProximityPrize.SubmissionBinaryLower.Pole48

import ProximityPrize.SubmissionBinaryLower.FourthPoleSummary48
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
open B6402MissedFibres B6402LocatorDivision BCHKSSubstitutionVanish Tangent47
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {F:ContactPoly (Polynomial K)} {x:ι↪K} {y:ι→ K[X]} {k:ι→ℕ} {U:Finset ι}
    {S:Finset K} {P:K→ K[X]} {t:K[X]} {H:ℕ}
namespace FixedData
variable (p:FixedData F x y k U S P t H)

include p
theorem prize [Fintype K] (s J top d b q:ℕ) (G:ContactPoly (Polynomial K)) (Q:Tri K)
    (lf:F.natDegree≤1) (df:contactDeriv F=0) (lg:G.natDegree≤ s)
    (hy:∀i,(y i).natDegree≤ q) (hf:mixed q F≤ H)
    (eq:F.resultant G 1 s=C ((t^(4*s)).map C)*Q)
    (zd:∀i j,((Q.coeff i).coeff j).natDegree≤ top)
    (zz:∀i j l,(((lineShiftHom (x i) (y i) Q).coeff j).coeff l).natDegree≤ top)
    (qd:Q.natDegree≤ J) (room:top+H< Fintype.card K)
    (fl:∀z:K,flow ((evalZContact F z).coeff 0) ((evalZContact F z).coeff 1) (specialize Q z)=0)
    (z:Fin (top+J*H+1)↪K) (zs:∀i,z i∈S) (qh:q≤ H)
    (dD:∀z∈S,Mandatory.Order p.D (taylor (P z) (specialize Q z)) s)
    (dE:∀z∈S,Mandatory.Order p.E (taylor (P z) (specialize Q z)) (s+2*b))
    (sh:∀i,k i=0 → Tangent.Sheared F (x i) (y i) Q d) :
    FixedPrize F G x y k U S P t s d b := by
  refine ⟨?_,?_,?_⟩
  · intro i hi hn
    exact Mandatory.multiple_order _ _ _ _ _ _ eq
      (Tangent.lift F Q (x i) (y i) q H top d lf df (sh i hi) (hy i) hf (zz i) fl room hn)
  · intro i hi
    apply Mandatory.multiple_order _ _ _ _ _ _ eq
    refine Mandatory.hit_mixed z Q p.E (fun j=>P (z j)) (x i) (y i) (s+2*b) top J q
      (p.te i hi) (fun j=>p.force i hi _ (zs j)) (fun j=>dE _ (zs j)) ?_ qd (hy i) zd
    rw [Fintype.card_fin,mul_comm q J]
    exact Nat.lt_succ_of_le (Nat.add_le_add_left (Nat.mul_le_mul_left J qh) top)
  intro w hw onF
  obtain ⟨L,fac,free⟩:=p.fac w hw
  obtain ⟨V,hV⟩:=Mandatory.raw_pay w (P w) p.D p.E t L F G s b Q lf lg onF p.it p.cop (p.hn w hw)
    eq fac free (dD w hw) (dE w hw)
  rw [mul_assoc] at hV
  refine ⟨p.E^(2*b)*V,hV,?_,?_⟩
  · intro i hi fit unit
    exact Tangent.fitted F G Q (x i) (y i) w s d (P w) _ t lf lg df (sh i hi) (fl w)
      eq p.tm.ne_zero hV fit unit onF
  · intro i hi
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (p.te i hi) _) _
end FixedData


end
end ProximityPrize.SubmissionBinaryLower.Pole48

import ProximityPrize.SubmissionBinaryLower.FourthPoleTravel48
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Pole48
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open P64Found P64LineOrder
open scoped BigOperators Classical
set_option maxHeartbeats 520000
set_option maxRecDepth 5200
local notation (priority := high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open B6407MixedGradedShear B6402ExceptionalSystem B6407TotalDegree P64Caps.Weighted
open B6402MissedFibres B6402LocatorDivision BCHKSSubstitutionVanish Tangent47
variable {ι:Type} [Fintype ι] [DecidableEq ι]
variable {F:ContactPoly (Polynomial K)} {x:ι↪K} {y:ι→ K[X]} {k:ι→ℕ} {U:Finset ι}
  {S:Finset K} {P:K→ K[X]} {t:K[X]} {H:ℕ}
open B6402QuotientSpace
def raw (F:ContactPoly (Polynomial K)) (w W s q T:ℕ):Global K w W s q T →ₗ[K] Tri K where
 toFun u:=F.resultant (source q T u) 1 s
 map_add' u v:=by
  simp only [source_add,resultant_deg1_char2,coeff_add,add_mul,Finset.sum_add_distrib]
 map_smul' c u:=by
  simp only [source_smul,resultant_deg1_char2,cC,coeff_C_mul,mul_assoc,← Finset.mul_sum]
  rw [RingHom.id_apply,Algebra.smul_def];rfl
namespace FixedData
variable (p:FixedData F x y k U S P t H)
end FixedData
end
end ProximityPrize.SubmissionBinaryLower.Pole48

import ProximityPrize.SubmissionBinaryLower.GroupOfFourthTangentCoeff47
set_option Elab.async false

section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Tangent47
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open P64Found P64LineOrder
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200
local notation (priority := high) "X" => Polynomial.X
variable {K : Type} [Field K] [CharP K 2]
section
noncomputable section
private theorem slice_weight {F : ContactPoly (Polynomial K)} {q h : ℕ}
    (hf : mixed q F≤ h) (k : ℕ) : WtLE 0 q 1 h (F.coeff k) := by
  intro a b l hc
  let p := ((F.coeff k).coeff b).coeff a
  have hcoeff : p.coeff l ≠ 0 := hc
  have hp : p≠0 := fun e => hcoeff (by simp [e])
  have lo := le_natDegree_of_ne_zero hcoeff
  have hi := (mixed_le_iff q h F).mp hf k b a hp
  change p.natDegree + q*(b+k) ≤ _ at hi
  simp only [zero_mul,zero_add,one_mul]; rw [Nat.mul_add] at hi; omega


def fibre (F:ContactPoly (Polynomial K)) (x:K) (y:K[X]) (k:ℕ) : K[X] :=
  ((lineShiftHom x y (F.coeff k)).coeff 0).coeff 0

private theorem seedW {P:BiPoly (Polynomial K)} {q h:ℕ} (x:K) (y:K[X])
    (hy:y.natDegree≤ q) (hp:WtLE 0 q 1 h P) (i j:ℕ) :
    (((lineShiftHom x y P).coeff j).coeff i).natDegree≤ h := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro l hl
  by_contra hn
  have hh:=P64C6Weights.lineShift_weight P x y q h hp hy i j l hn
  simp only [zero_mul,zero_add,one_mul] at hh
  omega

theorem fibre_cap {F:ContactPoly (Polynomial K)} {q h:ℕ} (x:K) (y:K[X])
    (hy:y.natDegree≤ q) (hf:mixed q F≤ h) (k:ℕ) : (fibre F x y k).natDegree≤ h :=
  seedW x y hy (slice_weight hf k) 0 0

variable {w W s q T H : ℕ}


end
end
section
noncomputable section

variable {w W s q T H : ℕ}

abbrev Box (d cap : ℕ) := (Σ p : Fin d, Fin (p.val+1)) × Fin (cap+1)

theorem box_card (d cap:ℕ) : Fintype.card (Box d cap)=d*(d+1)/2*(cap+1) := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_sigma]
  congr 1
  simp only [Fintype.card_fin,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    smul_eq_mul,mul_one]
  rw [Fin.sum_univ_eq_sum_range (fun i:ℕ=>i),Finset.sum_range_id]
  cases d
  · decide
  rename_i n
  rw [Nat.add_sub_cancel]
  have h : (n+1)*(n+1+1)=(n+1)*n+2*(n+1) := by ring
  omega




end
end
end ProximityPrize.SubmissionBinaryLower.Tangent47
end

section
namespace ProximityPrize.SubmissionBinaryLower.Tangent47
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem B6402FibreSlice
open B6402ExceptionalSystem B6402ExceptionalFibres P64LineOrder BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 5500
set_option Elab.async false
local notation (priority := high) "X" => Polynomial.X

open B6407MixedGradedShear P64Caps.Weighted B6402LocatorDivision B6402LocatorOrder
variable {K : Type} [Field K] [CharP K 2] {I R E : Type*} [Fintype I] [DecidableEq I] [Fintype R]




section
def fitOrder (m k d:ℕ) : ℕ := if k=0 then d else m
end
end ProximityPrize.SubmissionBinaryLower.Tangent47
end

section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Tangent47
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open P64Found P64LineOrder
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200
local notation (priority := high) "X" => Polynomial.X
variable {K : Type} [Field K] [CharP K 2]
section
noncomputable section
open B6407MixedGradedShear B6402ExceptionalSystem B6407TotalDegree P64Caps.Weighted

end
end
end ProximityPrize.SubmissionBinaryLower.Tangent47
end

import ProximityPrize.SubmissionBinaryLower.PackOfFourthWeightedSlack47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthProjectiveGrid47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401KerDOrders B6401ContactKerD B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47 B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
noncomputable section
variable {D:KerD45Data}

open B6401KerD2 (wdegBi natDegree_resultant_le_wdegBi)

/-- Evaluating the native equation rules out a sole top term of ordinate degree zero. -/
theorem native_top51 (D:KerD45Data)
    (tail:WeightedCap 1048575 (D.W_F-1048576) D.f0.divX)
    (slope:WeightedCap 1048575 (D.W_F-1048575) D.f1):
    (D.f0.coeff 0).natDegree < D.W_F:=by
  have hp:D.P.natDegree≤1048575:=D.hPdeg
  have low:5242875≤ D.W_F+1:=D.hWF_lo
  have a:=eval_degree_le_of_cap _ _ _ _ hp tail
  have b:=eval_degree_le_of_cap _ _ _ _ hp slope
  have c:=natDegree_derivative_le D.P
  have e:D.f0.coeff 0=(D.f0.divX.eval D.P)*D.P+D.P.derivative*(D.f1.eval D.P):=by
    have top:=Projective47.at_real47 D
    have q:=congrArg (fun p:K[X][X]=>p.eval D.P) (divX_mul_X_add D.f0)
    simp only [eval_add,eval_mul,eval_C,eval_X] at q
    rw [←q] at top
    linear_combination CharTwo.add_self_eq_zero (D.f0.coeff 0) - top
  rw [e]
  apply lt_of_le_of_lt (natDegree_add_le _ _)
  have f:=natDegree_mul_le (p:=D.f0.divX.eval D.P) (q:=D.P)
  have h:=natDegree_mul_le (p:=D.P.derivative) (q:=D.f1.eval D.P)
  omega

theorem weighted_slack51 (ct:ChartNative47 D) (u:K[X]) (un:u≠0) (ix v:ℕ)
    (wf:v+wdegBi (1048575+ix+u.natDegree) (F47 D u)≤ D.W_F+5*(ix+u.natDegree))
    (wh:v+wdegBi (1048575+ix+u.natDegree) (H47 D u)≤ H D+4*(ix+u.natDegree)):
    v≤4*ix:=by
  unfold F47 at wf
  unfold H47 at wh
  by_contra! hi
  have low:5242875≤ D.W_F+1:=D.hWF_lo
  have cap:WeightedCap 1048575 (D.W_F-1048575) D.f1:=by
    intro j jn
    have n:(D.f1.map (mapRingHom ι)).coeff j≠0:=by
      rw [coeff_map]
      exact map_ne_zero jn
    have lw:=large_lower47 u D.f1_natDegree_eq.le un ix 1048575 j n
    rw [coeff_map,show mapRingHom ι (D.f1.coeff j)=(D.f1.coeff j).map ι from rfl,natDegree_map] at lw
    unfold N47.H at wh
    omega
  have tail:WeightedCap 1048575 (D.W_F-1048576) D.f0.divX:=by
    intro j jn
    rw [coeff_divX] at jn ⊢
    have n:(D.f0.map (mapRingHom ι)).coeff (j+1)≠0:=by
      rw [coeff_map]
      exact map_ne_zero jn
    have lw:=large_lower47 u D.f0_natDegree_le un ix 1048575 _ n
    rw [coeff_map,show mapRingHom ι (D.f0.coeff (j+1))=(D.f0.coeff (j+1)).map ι from rfl,natDegree_map,
      add_mul,add_mul,one_mul,one_mul] at lw
    omega
  rcases ct.inf with t|t
  · obtain ⟨j,jn,eq⟩:=primitive_weight47 _ _ ct.fw t
    have lw:=large_lower47 u D.f0_natDegree_le un ix 1048575 j jn
    unfold f at eq
    by_cases h:j=0
    · subst j
      have:=native_top51 D tail cap
      rw [coeff_map,show mapRingHom ι (D.f0.coeff 0)=(D.f0.coeff 0).map ι from rfl,natDegree_map] at eq
      omega
    have b:ix≤ j*ix:=by simpa using Nat.mul_le_mul_right ix (show 1≤ j by omega)
    omega
  · obtain ⟨j,jn,eq⟩:=primitive_weight47 _ _ ct.hw t
    have lw:=large_lower47 u D.f1_natDegree_eq.le un ix 1048575 j jn
    unfold h at eq
    omega

end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47

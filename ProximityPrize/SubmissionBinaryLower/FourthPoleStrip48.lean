import ProximityPrize.SubmissionBinaryLower.FourthPolePoint48
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthMoveLoss47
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
namespace Fixed
open Tangent47
theorem gate [Fintype K] (t:K[X]) (F:ContactPoly (Polynomial K)) (s J top:ℕ)
    (mon:Monic t) (room:t.natDegree< Fintype.card K)
    (z:Fin (top+1)↪K) (shape:∀i,Shape t (evalZContact F (z i))) :
    ∃T:BiPoly (Polynomial K) →ₗ[K] (Fin (top+1)×Col s J t.natDegree→ K),
      ∀G:ContactPoly (Polynomial K),
      s≤ J → s%2=0 → F.natDegree≤1 → G.natDegree≤ s → contactDeriv F=0 → contactDeriv G=0 →
      totalDegree G≤ J →
      ∀Q:BiPoly (Polynomial K), Q=F.resultant G 1 s →
      Q.natDegree≤ J+4*s → (∀k i,((Q.coeff k).coeff i).natDegree≤ top) →
      T Q=0 → C ((t^(4*s)).map C)∣Q := by
  have plan:=fun i:Fin (top+1)=>point t (evalZContact F (z i)) s J mon room (shape i)
  refine ⟨LinearMap.pi (fun i:Fin (top+1)×Col s J t.natDegree =>
    (LinearMap.proj i.2).comp ((plan i.1).choose.comp (specL (z i.1)))),?_⟩
  intro G sj even fd gd df dg td Q eq cap zm zero
  refine interpolate z Q _ (fun k i=>by rw [Fintype.card_fin];exact Nat.lt_succ_of_le (zm k i)) ?_
  intro i
  refine (plan i).choose_spec (evalZContact G (z i)) sj even
    (natDegree_map_le.trans fd) (natDegree_map_le.trans gd) (sd_d _ _ df) (sd_d _ _ dg)
    ?_ (specialize Q (z i)) (by rw [eq,spec_res]) (natDegree_map_le.trans cap) ?_
  · intro j
    rw [evalZContact,coeff_map,Polynomial.coe_mapRingHom]
    refine natDegree_map_le.trans ?_
    by_cases h:G.coeff j=0
    · simp [h]
    have := totalCap_coeff (totalDegree_le.mp td) j h
    omega
  · ext v
    exact congrFun zero (i,v)

theorem col_count (s J d:ℕ) : Fintype.card (Col s J d)=
    (2*s*(J+1)+4*s*s)*d := by
  unfold Col
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin,←Finset.sum_mul]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun n=>2*s-(n-J)/2)]
  rw [show J+4*s+1=J+1+4*s by omega,Finset.sum_range_add]
  have first : (∑k∈Finset.range (J+1), (2*s-(k-J)/2))=2*s*(J+1) := by
    calc
      _ = ∑_∈Finset.range (J+1), 2*s := Finset.sum_congr rfl fun k hk=>by
        replace hk:=Finset.mem_range.mp hk
        omega
      _ = _ := by simp [mul_comm]
  rw [first]
  congr 1
  simp only [show ∀k,J+1+k-J=k+1 by intro k;omega]
  let f:=fun k:ℕ=>2*s-(k+1)/2
  have refl:(∑k∈Finset.range (4*s),f (4*s-1-k))=∑k∈Finset.range (4*s),f k :=
    Finset.sum_range_reflect f (4*s)
  have both : (∑k∈Finset.range (4*s),(f k+f (4*s-1-k)))=4*s*(2*s) := by
    calc
      _ = ∑_∈Finset.range (4*s),2*s := Finset.sum_congr rfl fun k hk=>by
        replace hk:=Finset.mem_range.mp hk
        unfold f;omega
      _ = _ := by simp
  rw [Finset.sum_add_distrib,refl,show 4*s*(2*s)=4*s*s+4*s*s by ring] at both
  change (∑k∈Finset.range (4*s),f k)=_
  omega
end Fixed


end
end ProximityPrize.SubmissionBinaryLower.Pole48

import ProximityPrize.SubmissionBinaryLower.FourthPolePoint48
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthMoveLoss47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Pole48
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open P64Found P64LineOrder
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5200
local notation (priority := high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open B6407MixedGradedShear B6402ExceptionalSystem B6407TotalDegree P64Caps.Weighted
namespace Fixed
open Tangent47
theorem gate [Fintype K] (t:K[X]) (F:ContactPoly (Polynomial K)) (s J top:ℕ)
    (mon:Monic t) (room:t.natDegree< Fintype.card K)
    (z:Fin (top+1)↪K) (shape:∀i,Shape t (evalZContact F (z i))):
    ∃T:BiPoly (Polynomial K) →ₗ[K] (Fin (top+1)×Col50 s J t.natDegree→ K),
      ∀G:ContactPoly (Polynomial K),
      s≤ J→s%2=0→F.natDegree≤1→G.natDegree≤ s→ contactDeriv F=0→ contactDeriv G=0 →
      totalDegree G≤ J →
      ∀Q:BiPoly (Polynomial K),Q=F.resultant G 1 s →
      Q.natDegree≤ J+4*s→(∀k i,((Q.coeff k).coeff i).natDegree≤ top) →
      T Q=0→ C ((t^(4*s)).map C)∣Q:=by
  have plan:=fun i:Fin (top+1)=>point t (evalZContact F (z i)) s J mon room (shape i)
  refine ⟨LinearMap.pi (fun i:Fin (top+1)×Col50 s J t.natDegree=>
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
    have:=totalCap_coeff (totalDegree_le.mp td) j h
    omega
  · ext v
    exact congrFun zero (i,v)

theorem twos50 (n:ℕ):(∑k∈Finset.range (2*n),(k+1)/2)=n*n:=by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [show 2*(n+1)=2*n+2 by omega,Finset.sum_range_add,ih]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
    rw [show (2*n+0+1)/2=n by omega,show (2*n+1+1)/2=n+1 by omega]
    ring
theorem eights50 (n:ℕ):(∑k∈Finset.range (8*n),(k+1)/8)+3*n=4*n*n:=by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [show 8*(n+1)=8*n+8 by omega,Finset.sum_range_add]
    have v:(∑k∈Finset.range 8,(8*n+k+1)/8)=8*n+1:=by
      simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
      omega
    rw [v]
    nlinarith only [ih]

theorem col_count (d:ℕ):Fintype.card (Col50 2072 13537 d)=71354068*d:=by
  unfold Col50
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin,←Finset.sum_mul]
  apply congrArg (·*d)
  let f:=fun k:ℕ=>2*2072-steps50 2072 13537 k
  rw [Fin.sum_univ_eq_sum_range f]
  change (∑k∈Finset.range (13538+(7048+1240)),f k)=_
  rw [Finset.sum_range_add,Finset.sum_range_add]
  have first:(∑k∈Finset.range 13538,f k)=13538*4144:=by
    calc
      _ = ∑_∈Finset.range 13538,4144:=Finset.sum_congr rfl fun k hk=>by
        replace hk:=Finset.mem_range.mp hk
        unfold f steps50 bonus50;omega
      _=_:=by simp
  have last:(∑k∈Finset.range 1240,f (13538+(7048+k)))=0:=by
    apply Finset.sum_eq_zero
    intro k hk
    unfold f steps50 bonus50;omega
  have rest:(∑k∈Finset.range 7048,(f (13538+k)+(k+1)/2+(k+1-2088)/8))=7048*4144:=by
    calc
      _ = ∑_∈Finset.range 7048,4144:=Finset.sum_congr rfl fun k hk=>by
        replace hk:=Finset.mem_range.mp hk
        unfold f steps50 bonus50;omega
      _=_:=by simp
  have ee:(∑k∈Finset.range 7048,(k+1-2088)/8)+3*620=4*620*620:=by
    rw [show 7048=2088+8*620 by decide,Finset.sum_range_add,Finset.sum_eq_zero (s:=Finset.range 2088)
      (by intro k hk;replace hk:=Finset.mem_range.mp hk;omega),zero_add]
    simp only [show ∀k,2088+k+1-2088=k+1 by intro k;omega]
    exact eights50 620
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at rest
  have tt:(∑k∈Finset.range 7048,(k+1)/2)=3524*3524:=twos50 3524
  omega
end Fixed
end
end ProximityPrize.SubmissionBinaryLower.Pole48

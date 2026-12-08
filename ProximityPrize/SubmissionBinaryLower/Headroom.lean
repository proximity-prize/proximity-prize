import ProximityPrize.SubmissionBinaryLower.BucketBudget
import ProximityPrize.SubmissionBinaryLower.OrderProfile
set_option Elab.async false

-- merged module GroupCharge
section Merged_GroupCharge
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6402GroupCharge
open B6402BucketBudget
open scoped BigOperators
set_option autoImplicit false

theorem group_sum {K : Type*} (S : Finset K) (slot : K → Fin 5) (q extra : ℕ)
    (one : ∀ z∈S,S.card≤singleBudget q+extra ∨
        (S.filter fun w => slot w=slot z).card≤groupBudget (slot z) q+extra) :
    S.card≤singleBudget q+(∑ r : Fin 5,groupBudget r q)+5*extra := by
  classical
  by_cases single : S.card≤singleBudget q+extra
  · omega
  have each (r : Fin 5) : (S.filter fun w => slot w=r).card≤groupBudget r q+extra := by
    by_cases h : (S.filter fun w => slot w=r).Nonempty
    · obtain ⟨z,hz⟩ := h
      obtain ⟨hs,hslot⟩ := Finset.mem_filter.mp hz
      simpa only [hslot] using (one z hs).resolve_left single
    · rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.card_empty]; omega
  have cover : S ⊆ (Finset.univ.biUnion fun r : Fin 5 => S.filter fun w => slot w=r) := by
    intro z hz
    exact Finset.mem_biUnion.mpr ⟨slot z,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hz,rfl⟩⟩
  have h := (Finset.card_le_card cover).trans (Finset.card_biUnion_le.trans
    (Finset.sum_le_sum (fun r (_ : r ∈ (Finset.univ : Finset (Fin 5))) => each r)))
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at h
  omega

end ProximityPrize.SubmissionBinaryLower.B6402GroupCharge

end Merged_GroupCharge

-- merged module Headroom
section Merged_Headroom
set_option Elab.async false

/-! Reusable bounds for the next binary score. -/
namespace ProximityPrize.SubmissionBinaryLower.BinaryHeadroom
open Polynomial B6401ContactKerD B6401QuotInterp B6402MixedDegree B6402SeedCoordinates
open B6402QuotientSpace B6402PrimarySystem B6402DimensionBudget B6402BucketBudget
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000


/-- Use the submitted mixed global and local coordinate maps for the first interpolation. -/
theorem mixed_first {K I : Type*} [Field K] [CharP K 2] [Fintype I]
    (x : I ↪ K) (y : I → K[X]) (hy : ∀ i, (y i).natDegree≤1)
    (w W m s A T : ℕ) (hw : 1<w) (load : W<2*A*m)
    (capG : 1*(W/(w-1))≤T+1) (capL : 1*(s+2*m)≤T+1)
    (budget : (Fintype.card I:ℤ)*localSize m s 1 T < sourceSize w W s 1 T) :
    ∃ Q : ContactPoly (Polynomial K), Q ≠ 0 ∧ contactDeriv Q=0 ∧
      Q.natDegree≤s ∧ wdeg w Q≤W ∧ wYZ 1 Q≤T ∧
      ∀ (z : K) (P : K[X]) (S : Finset I), P.natDegree≤w → A≤S.card →
        (∀ i∈S, P.eval (x i)=(y i).eval z) → evalContact (evalZContact Q z) P=0 := by
  classical
  let mI (_ : I) := m
  let kI (_ : I) := 0
  let f : KerDIdx w 0 0 → K[X] := 0
  let sys := primary (W:=W) (s:=s) (q:=1) (T:=T) (H:=0) mI kI x y f
  let rows := I × Seeds m s 1 T
  let mat : Global K w W s 1 T →ₗ[K] (rows → K) :=
    LinearMap.pi fun i => (LinearMap.proj i.2).comp ((LinearMap.proj i.1).comp
      (sys.comp (LinearMap.inl K _ _)))
  have dim : Fintype.card rows < Fintype.card (Slots w W s 1 T) := by
    change Fintype.card (I × Seeds m s 1 T) < _
    rw [Fintype.card_prod]
    rw [←localSize_eq m s 1 T capL,←sourceSize_eq w W s 1 T hw capG] at budget
    exact_mod_cast budget
  obtain ⟨u,hu,hrows⟩ := exists_ne_zero_ker_linearMap mat dim
  have zero : sys (u,0)=0 := by funext i r; exact congrFun hrows (i,r)
  have hf : mixed 1 (∑ e, cC (f e)*kerDBasisPoly e.1)≤0 := by
    rw [mixed_le_iff]; simp [f,cC]
  let G := source 1 T u
  obtain ⟨dg,gs,gw,gh⟩ := source_bounds (by omega : 0<w) u
  have ne : G≠0 := by
    intro hz; apply hu
    rw [←read_source (by omega : 0<w) u]
    change B6402QuotientSpace.read w W s 1 T G=0
    rw [hz]; funext j; simp [B6402QuotientSpace.read,coord]
  have ord (i : I) : twOrdGE (localized (x i) (y i) (decode (width 1 T) u)) m := by
    have h := kernel_contact mI kI x y f (by omega : 0<w) (Nat.zero_le s) (Nat.zero_le T) hy hf (u,0) zero i
    have hf0 : localized (x i) (y i) f = 0 := by simp [localized,f,locC]
    rw [hf0,zero_mul,sub_zero (G := LocalPoly (Polynomial K))] at h
    exact h
  have seed : wYZ 1 G≤T := by
    rw [wYZ_le_iff]
    intro k j i hn
    have h := (mixed_le_iff _ _ G).mp gh k j i hn
    omega
  refine ⟨G,ne,dg,gs,gw,seed,?_⟩
  intro z P S hP hS fit
  exact evalContact_eq_zero_of_global_coords x y (by omega) load (decode (width 1 T) u) ord z P hP S hS fit

theorem first_6407 {K I : Type*} [Field K] [CharP K 2] [Fintype I]
    (n : Fintype.card I=2097152) (x : I ↪ K) (y : I → K[X]) (hy : ∀ i,(y i).natDegree≤1) :
    ∃ Q : ContactPoly (Polynomial K), Q≠0 ∧ contactDeriv Q=0 ∧ Q.natDegree≤2 ∧
      wdeg 1048575 Q≤26680841 ∧ wYZ 1 Q≤1902 ∧
      ∀ (z : K) (P : K[X]) (S : Finset I), P.natDegree≤1048575 → 1482269≤S.card →
      (∀ i∈S, P.eval (x i)=(y i).eval z) → evalContact (evalZContact Q z) P=0 := by
  exact mixed_first x y hy 1048575 26680841 9 2 1482269 1902 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by rw [n]; decide +kernel)

end ProximityPrize.SubmissionBinaryLower.BinaryHeadroom

end Merged_Headroom

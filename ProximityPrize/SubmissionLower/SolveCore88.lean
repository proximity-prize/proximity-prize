import ProximityPrize.SubmissionLower.ShiftedGuard
import ProximityPrize.SubmissionLower.ShiftedChecks
import ProximityPrize.SubmissionLower.Solve12Profile
import ProximityPrize.SubmissionLower.Conclusion88

/-! The h = 2393 source pays the full 413-layer and 430-layer
pressure estimates. Keep the stronger panel budgets from the 402-layer
calculation, using monotonicity of the rent term. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace Koala6979.Solve12
noncomputable section
open Finset Join03
open P1 (K)
open Part41 (bank)
open Proof07.Retained (Verified88)
open Koala6978.Jet4.Subcase2bCore (shape4)
open Koala6978.Jet4.Row4Bank24000 (jetColumns24000)
open scoped Classical BigOperators
variable {w : Word} {Γ : Finset K} {s : Messages} {hm : Part19.Messages6979 w Γ s}
  {H : Head w}

open K1_13 (Geom embed)
open K1_13_6 (GenericField)
open Koala6978.Jet4.Row4Bank24000 (jetColumns24000)


local instance:Fact (Nat.Prime K1.p):= ⟨Koala6978.Jet4.AlgGeo.k1_p_prime⟩
local instance:CharP Geom K1.p:=charP_of_injective_ringHom embed.injective K1.p
local instance:CharP (Polynomial Geom) K1.p:=
  charP_of_injective_ringHom (Polynomial.C_injective (R:=Geom)) K1.p
local instance:CharP GenericField K1.p:=
  charP_of_injective_ringHom (IsFractionRing.injective (Polynomial Geom) GenericField) K1.p



local instance:Infinite GenericField:=
  Infinite.of_injective (algebraMap (Polynomial Geom) GenericField)
    (IsFractionRing.injective (Polynomial Geom) GenericField)



theorem oldBudget {b j cap : ℕ} (fee : PanelFee b j cap) :
    Budget88 b j 413 cap :=
  Nat.le_trans fee (Nat.add_le_add le_rfl
    (Nat.mul_le_mul_right (rent88 b j) (by decide : 402 ≤ 413)))

private theorem pressure_entry (D : Proof07.Retained hm) (H : Head w)
    (branches : ∀ P ∈ D.T, Branch w P)
    (ready : Verified88 0 422) : MeterEntry D H := by
  constructor
  · intro _ src modest
    have losses := Part41.losses_of_prime_cases D.data src.down src.box D.height src.cases
      (show 765 < 766 by decide)
    have one : (shape4 (1 : Jets)).b = 0 ∧ (shape4 (1 : Jets)).j = 0 := by
      simp [shape4,MvPolynomial.weightedTotalDegree,MvPolynomial.support_one]
    refine Proof07.Retained.Pressure.finish (D:=D) (J:=jetColumns24000)
      (cap:=261000000000000000) ⟨src,D.data,1,430,3,Or.inl ⟨rfl,rfl⟩,fun i hi => losses i (by omega),
        losses,src.supply,fun _ => le_rfl,one_ne_zero,?_,?_,?_,?_,modest⟩ ready
    · intro P hP
      exact (D.prime P hP).one_notMem
    · simp [Part41.weight,one.1,one.2]
    · simp
    rw [one.1,one.2]
    unfold Budget88
    decide
  intro cap src modest _ _ avoid hsize fee
  obtain ⟨E,hl,hs,sub,pow⟩ := augMore88 (fun P => (D.bin P).card) branches H
  exact Proof07.Retained.Pressure.finish (D:=D) (J:=jetColumns24000)
    (cap:=cap) ⟨src,E,H.product,413,14,Or.inr ⟨rfl,rfl⟩,fun i hi => hl i (by omega),hl,
      hs,sub,H.ne,avoid,hsize.trans_lt (by decide : 74 < 335),pow,oldBudget fee,modest⟩ ready

theorem accountAll88 (D : Proof07.Retained hm) (full : H.Full)
    (branches : ∀ P ∈ D.T, Branch w P) (avoid : ∀ P ∈ D.T, H.product ∉ P)
    (ready : Verified88 0 422) :
    charge H + D.paid.card ≤ 261000000000000000 :=
  accountGuarded D full branches avoid (head_state H) (pressure_entry D H branches ready)
    duoFacts (duoData w) (fun h => h.checked)

end
end Koala6979.Solve12
#print axioms Koala6979.Solve12.accountAll88

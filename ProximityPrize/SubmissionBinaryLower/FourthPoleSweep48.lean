import ProximityPrize.SubmissionBinaryLower.FourthPoleTravel48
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

open B6402QuotientSpace
def raw (F:ContactPoly (Polynomial K)) (w W s q T:ℕ) : Global K w W s q T →ₗ[K] Tri K where
  toFun u:=F.resultant (source q T u) 1 s
  map_add' u v:= by
    simp only [source_add,resultant_deg1_char2,coeff_add,add_mul,Finset.sum_add_distrib]
  map_smul' c u:=by
    simp only [source_smul,resultant_deg1_char2,cC,coeff_C_mul,mul_assoc,← Finset.mul_sum]
    rw [RingHom.id_apply,Algebra.smul_def]; rfl

namespace FixedData
variable (p:FixedData F x y k U S P t H)
set_option maxHeartbeats 1300000 in
theorem sweep [Fintype K] {E:Type} (w W WF s q T J d b:ℕ) (bonus:K→ℕ) (h:ℕ)
    (R:Finset ι) (mov:Travel E F x y R S P t s (J+4*s) w (W+s*(WF-(w-1))) (T+s*H) h bonus)
    (hw:1< w) (lf:F.natDegree≤1) (df:contactDeriv F=0)
    (fweight:wdeg w F≤ WF) (hwf:w-1≤ WF)
    (hy:∀i,(y i).natDegree≤ q) (hf:mixed q F≤ H)
    (room:T+s*H+H< Fintype.card K) (tr:t.natDegree< Fintype.card K)
    (size:T+s*H+(J+4*s)*H< S.card) (qh:q≤ H) (sj:s≤ J) (even:s%2=0) :
    ∃A:Global K w W s q T →ₗ[K] (E⊕p.Charge s J (T+s*H) d b→ K),
      ∀u:Global K w W s q T,totalDegree (source q T u)≤ J →
      F.resultant (source q T u) 1 s≠0 → (F.resultant (source q T u) 1 s).natDegree≤ J+4*s →
      (∀i∈R,OrdGE (F.resultant (source q T u) 1 s) (x i) (y i) h) →
      A u=0 → FixedPrize F (source q T u) x y k U S P t s d b ∧ Moved x S P t bonus F (source q T u) := by
  obtain ⟨av,lv⟩:=mov
  obtain ⟨at₁,lt⟩:=p.gate s J (T+s*H) d b q lf df hy hf room tr size qh sj even
  refine ⟨(stack av at₁).comp (raw F w W s q T),?_⟩
  intro u td qn qd ord tests
  let G:=source q T u
  let Q:=F.resultant G 1 s
  obtain ⟨tv,tt⟩:=stack_zero av at₁ Q tests
  obtain ⟨dg,gs,gw,gz⟩:=source_bounds (show 0< w by omega) u
  have wt:=B6402RegularSystem.resultant_weight F G q H T s hf gz
  have zz (i j:ℕ) : ((Q.coeff i).coeff j).natDegree≤ T+s*H := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro l hl
    by_contra hn
    have hh:=wt j i l hn
    simp only [zero_mul,zero_add,one_mul] at hh
    omega
  refine ⟨lt G gs dg td Q rfl qn qd zz wt tt,lv G gs dg Q rfl qd zz ?_ ord tv⟩
  intro j
  by_cases hj:Q.coeff j=0
  · simp [hj]
  have h : weightedSupportDegree Q w≤ W+s*(WF-(w-1)):=by
    simpa only [one_mul] using weightedSupportDegree_resultant_le F G w WF W 1 s fweight gw (by simpa using hwf)
  exact Nat.le_sub_of_add_le ((coeffWeight_le_of_ne Q w j hj).trans h)
end FixedData


end
end ProximityPrize.SubmissionBinaryLower.Pole48

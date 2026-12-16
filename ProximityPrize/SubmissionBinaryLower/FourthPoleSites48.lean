import ProximityPrize.SubmissionBinaryLower.FourthPoleShift48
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
variable {I:Type*}
def siteLoc (x:I↪K) (U:Finset I) (h k:ℕ) : K[X] :=
  (∏i∈U,(X-C (x i)))^(h-k)

theorem siteLoc_nz (x:I↪K) (U:Finset I) (h k:ℕ) :
    siteLoc x U h k≠0 :=
  pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr (fun i _=>X_sub_C_ne_zero _))

theorem siteLoc_deg (x:I↪K) (U:Finset I) (h k:ℕ) :
    (siteLoc x U h k).natDegree=(h-k)*U.card := by
  rw [siteLoc,natDegree_pow,natDegree_prod _ _ (fun i _=> X_sub_C_ne_zero _)]
  simp

namespace Graph
variable {q d:ℕ} (g : Graph K q d)
theorem site_clip (Q:BiPoly (Polynomial K)) (D J W top h k j u:ℕ)
    (x:I↪K) (y:I→ K[X]) (U:Finset I)
    (ord:∀i∈U,OrdGE Q (x i) (y i) h) (yd:∀i,(y i).natDegree≤ q)
    (qd:Q.natDegree≤ J) (bd:∀i,(Q.coeff i).natDegree≤ W)
    (zz:∀i l,((Q.coeff i).coeff l).natDegree≤ top)
    (dt:top+q*J≤ q*D) (size:d+2*(W+D*d)< g.S.card*d) (hd:j≤ D) (hu:u< q)
    (hi:∀i,k < i → ∀z∈g.S,g.r z^(j+1)∣(specialize Q z).coeff i) :
    siteLoc x U h k∣g.jet D j u (Q.coeff k) := by
  unfold siteLoc
  rw [←Finset.prod_pow]
  apply Finset.prod_dvd_of_coprime
  · intro l _ i _ e
    exact (isCoprime_X_sub_C_of_isUnit_sub
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (x.injective.ne e)))).pow
  intro i hi'
  obtain ⟨qm,hQ⟩:=shiftBounds Q (y i) k W top J q qd (yd i) bd zz
  refine g.jet_via_shift D j W (Q.coeff k) (shiftCol Q (y i) k) _
    (fun l=>(zz k l).trans (by omega)) (fun l=>(hQ l).trans dt)
    (bd k) qm size hd ?_ (shiftClip Q _ _ _ _ (ord i hi')) u hu
  intro z hz
  rw [shiftSpec,←spec_coeff]
  exact dvd_sub_comm.mp (tail_change (specialize Q z) _ _ _ (fun l hl=>hi l hl z hz))
end Graph


end
end ProximityPrize.SubmissionBinaryLower.Pole48

import ProximityPrize.SubmissionBinaryLower.FourthPoleMandatory48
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
open B6402MissedFibres Tangent47
namespace Mandatory
theorem hit (Q:Tri K) (R:K[X]) (P:K[X]) (x z:K) (y:K[X]) (n:ℕ)
    (xr:X-C x∣R) (fit:P.eval x=y.eval z)
    (ord:Order R (taylor P (specialize Q z)) n) :
    ∀k,(X-C x)^(n-k)∣(shiftCol Q y k).map (evalRingHom z) := by
  have div:X-C x∣C (y.eval z)-P:=dvd_iff_isRoot.mpr (by simp [IsRoot,fit])
  have e:=translate (taylor P (specialize Q z)) _ _ n div (fun k=>
    (pow_dvd_pow_of_dvd xr _).trans (ord k))
  rw [taylor_taylor,sub_add_cancel] at e
  intro k
  rw [shiftSpec]
  exact e k

theorem clip_ord (Q:Tri K) (x:K) (y:K[X]) (n:ℕ)
    (div:∀k,((X-C x)^(n-k)).map C∣shiftCol Q y k) : OrdGE Q x y n := by
  intro i k hi
  rw [←lineShiftHom_apply]
  unfold lineShiftHom
  rw [RingHom.comp_apply,Polynomial.coe_mapRingHom,coeff_map]
  change ((shiftCol Q y k).comp (X+C (C x))).coeff i=0
  apply X_pow_dvd_iff.mp _ i (show i< n-k by omega)
  obtain ⟨U,hu⟩:=div k
  rw [hu,Polynomial.map_pow,Polynomial.map_sub,map_X,map_C,mul_comp,pow_comp,sub_comp,X_comp,C_comp,
    add_sub_cancel_right]
  exact dvd_mul_right _ _

theorem hit_mixed {ι:Type*} [Fintype ι] (z:ι↪K) (Q:Tri K) (R:K[X]) (P:ι→ K[X])
    (x:K) (y:K[X]) (n top J q:ℕ)
    (xr:X-C x∣R) (fit:∀i,(P i).eval x=y.eval (z i))
    (ord:∀i,Order R (taylor (P i) (specialize Q (z i))) n)
    (size:top+q*J< Fintype.card ι) (qd:Q.natDegree≤ J) (yd:y.natDegree≤ q)
    (zz:∀k l,((Q.coeff k).coeff l).natDegree≤ top) :
    OrdGE Q x y n := by
  apply clip_ord
  intro k
  let m:=(Q.coeff k).natDegree + (Q.support.sup (fun i=>(Q.coeff i).natDegree))
  have bd:∀i,(Q.coeff i).natDegree≤ m:=by
    intro i
    by_cases h:Q.coeff i=0
    · simp [h]
    exact (Finset.le_sup (f:=fun i=>(Q.coeff i).natDegree) (mem_support_iff.mpr h)).trans
      (Nat.le_add_left _ _)
  have qc:=(shiftBounds Q y k m top J q qd yd bd zz).2
  rw [Fixed.reconstruction z _ (fun j=>(qc j).trans_lt size)]
  refine Finset.dvd_sum fun i _=>dvd_mul_of_dvd_left ?_ _
  obtain ⟨V,h⟩:=hit Q R (P i) x (z i) y n xr (fit i) (ord i) k
  rw [h,Polynomial.map_mul]
  exact dvd_mul_right _ _

theorem multiple_order (Q R:Tri K) (L:K[X][X]) (x:K) (y:K[X]) (n:ℕ)
    (eq:Q=C L*R) (ord:OrdGE R x y n) : OrdGE Q x y n := by
  apply clip_ord
  intro k
  rw [eq,shiftCol,taylor_mul,taylor_C,coeff_C_mul]
  exact dvd_mul_of_dvd_right (shiftClip _ x y k n ord) _
end Mandatory


end
end ProximityPrize.SubmissionBinaryLower.Pole48

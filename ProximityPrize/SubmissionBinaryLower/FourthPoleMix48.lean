import ProximityPrize.SubmissionBinaryLower.FourthPoleScale48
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
namespace Mandatory
def Cap (P:K[X][X]) (n:ℕ) := ∀i,(P.coeff i).natDegree≤ n
theorem Cap.iff (P:K[X][X]) (n:ℕ) :
    Cap P n ↔ (Bivariate.swap P).natDegree≤ n := by
  refine ⟨Graph.swap_bd P n,?_⟩
  intro h i
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [←Graph.swap_coeff,coeff_eq_zero_of_natDegree_lt (h.trans_lt hj),coeff_zero]
theorem Cap.mul {P Q:K[X][X]} {m n:ℕ} (p:Cap P m) (q:Cap Q n) : Cap (P*Q) (m+n) := by
  rw [Cap.iff,map_mul]
  exact natDegree_mul_le.trans (Nat.add_le_add ((Cap.iff _ _).mp p) ((Cap.iff _ _).mp q))
theorem Cap.pow {P:K[X][X]} {m:ℕ} (p:Cap P m) (n:ℕ) : Cap (P^n) (n*m) := by
  rw [Cap.iff,map_pow,natDegree_pow]
  exact Nat.mul_le_mul_left _ ((Cap.iff _ _).mp p)

def twist (Q:BiPoly (Polynomial K)) (A B:K[X][X]) (J k:ℕ) :=
  ∑i∈Finset.range (J+1), (i.choose k:K[X][X])*
    (Q.coeff i*B^(J-i))*A^(i-k)

theorem twist_cap (Q:BiPoly (Polynomial K)) (A B:K[X][X]) (J k top H:ℕ)
    (qc:∀i,Cap (Q.coeff i) top) (ac:Cap A H) (bc:Cap B H) :
    Cap (twist Q A B J k) (top+J*H) := by
  intro l
  rw [twist,finset_sum_coeff]
  apply natDegree_sum_le_of_forall_le
  intro i hi
  replace hi:=Finset.mem_range.mp hi
  have ncap:Cap (i.choose k:K[X][X]) 0:=by rw [Cap.iff,map_natCast,natDegree_natCast]
  have e:=(ncap.mul ((qc i).mul (bc.pow (J-i)))).mul (ac.pow (i-k)) l
  apply e.trans
  rw [zero_add,add_assoc,←Nat.add_mul]
  exact Nat.add_le_add (le_refl _) (Nat.mul_le_mul_right _ (by omega))

theorem twist_eval (Q:BiPoly (Polynomial K)) (A B:K[X][X]) (J k:ℕ) (z:K)
    (qd:Q.natDegree≤ J) :
    (twist Q A B J k).map (evalRingHom z) =
      (taylor (A.map (evalRingHom z)) (scale (specialize Q z) (B.map (evalRingHom z)) J)).coeff k := by
  have qs:(specialize Q z).natDegree≤ J:=natDegree_map_le.trans qd
  have h:(scale (specialize Q z) (B.map (evalRingHom z)) J).natDegree≤ J :=
    (natDegree_C_mul_le _ _).trans (by rw [natDegree_scaleRoots];exact qs)
  rw [twist,Polynomial.map_sum,translate_sum _ _ J _ h]
  apply Finset.sum_congr rfl
  intro i _
  rw [scale_coeff _ _ _ _ qs,spec_coeff]
  simp only [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_natCast]

theorem mix {ι:Type*} [Fintype ι] (z:ι↪K) (Q:BiPoly (Polynomial K)) (A B:K[X][X]) (J n top H:ℕ)
    (qc:∀i,Cap (Q.coeff i) top) (ac:Cap A H) (bc:Cap B H)
    (qd:Q.natDegree≤ J) (size:top+J*H< Fintype.card ι)
    (R:K[X]) (P:ι→ K[X])
    (cop:∀i,IsCoprime R (B.map (evalRingHom (z i))))
    (center:∀i,R∣A.map (evalRingHom (z i))-B.map (evalRingHom (z i))*P i)
    (ord:∀i,Order R (taylor (P i) (specialize Q (z i))) n) :
    ∀w:K,∀p:K[X],IsCoprime R (B.map (evalRingHom w)) →
      R∣A.map (evalRingHom w)-B.map (evalRingHom w)*p →
      Order R (taylor p (specialize Q w)) n := by
  intro w p hc eq
  apply (transport (specialize Q w) _ _ _ _ J _ (natDegree_map_le.trans qd) hc eq).mpr
  intro k
  rw [←twist_eval _ _ _ _ _ _ qd]
  have tdiv:(R^(n-k)).map C∣twist Q A B J k:=by
    rw [Fixed.reconstruction z _ (fun j=>(twist_cap Q A B J k top H qc ac bc j).trans_lt size)]
    apply Finset.dvd_sum
    intro i _
    apply dvd_mul_of_dvd_left
    have d:=(transport (specialize Q (z i)) _ _ _ _ J n (natDegree_map_le.trans qd) (cop i) (center i)).mp (ord i) k
    rw [←twist_eval _ _ _ _ _ _ qd] at d
    obtain ⟨V,h⟩:=d
    rw [h,Polynomial.map_mul]
    exact dvd_mul_right _ _
  obtain ⟨V,v⟩:=tdiv
  rw [v,Polynomial.map_mul,Polynomial.map_map]
  have e:(evalRingHom w).comp C=RingHom.id K:=by ext x; simp
  rw [e,Polynomial.map_id]
  exact dvd_mul_right _ _
end Mandatory


end
end ProximityPrize.SubmissionBinaryLower.Pole48

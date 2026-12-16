import ProximityPrize.SubmissionBinaryLower.FourthPoleHead48
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Pole48
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open P64Found P64LineOrder
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5200
local notation (priority := high) "X" => Polynomial.X
variable {K : Type} [Field K] [CharP K 2]
noncomputable section
open B6407MixedGradedShear B6402ExceptionalSystem B6407TotalDegree P64Caps.Weighted
namespace Graph
variable {q d : ℕ} (g : Graph K q d)
theorem jet_step (D j m:ℕ) (P:K[X][X]) (hP:∀i,(P.coeff i).natDegree≤ q*D)
    (pm:P.natDegree≤ m) (size:d+2*(m+D*d)< g.S.card*d) (hd:j≤ D)
    (div:∀z∈g.S,g.r z^j∣P.map (evalRingHom z)) (z:K) :
    ∃R:K[X], g.B^D*P.map (evalRingHom z) =
      g.r z^j*(g.layer D j P z)+g.r z^(j+1)*R :=
  g.layer_head D j P hP hd (fun k hk =>
    g.jet_zero D k m P hP pm size (by omega)
      (fun y hy => (pow_dvd_pow _ (by omega : k+1≤ j)).trans (div y hy))) z

theorem jet_flat (D j m:ℕ) (P:K[X][X]) (hP:∀i,(P.coeff i).natDegree≤ q*D)
    (pm:P.natDegree≤ m) (a:K[X]) (size:d+2*(a.natDegree+(m+D*d))< g.S.card*d) (hd:j≤ D)
    (div:∀z∈g.S,g.r z^j∣P.map (evalRingHom z))
    (ddiv:∀z∈g.S,g.r z^(j+1)∣(a*P.map (evalRingHom z)).derivative) :
    ∀u< q,(a*g.jet D j u P).derivative=0 := by
  refine g.range_zero (fun u => (a*g.jet D j u P).derivative) size ?_ ?_
  · intro u _
    refine (natDegree_derivative_le _).trans (Nat.sub_le _ _ |>.trans
      (natDegree_mul_le.trans (Nat.add_le_add (le_refl _) ?_)))
    exact (g.jet_degree D j u m P pm).trans (Nat.add_le_add_left (Nat.mul_le_mul_right d (Nat.sub_le _ _)) _)
  intro z hz
  obtain ⟨R,eq⟩:=g.jet_step D j m P hP pm (by omega) hd div z
  have H : g.B^D*(a*P.map (evalRingHom z)) =
      g.r z^j*(a*g.layer D j P z)+g.r z^(j+1)*(a*R) := by
    linear_combination a*eq
  apply_fun derivative at H
  rw [derivative_mul,derivative_pow,g.db,mul_zero,zero_mul,zero_add,derivative_add,
    derivative_mul (f:=g.r z^j),derivative_pow,g.dr,mul_zero,zero_mul,zero_add,
    derivative_mul (f:=g.r z^(j+1)),derivative_pow,g.dr,mul_zero,zero_mul,zero_add] at H
  have dh := dvd_mul_of_dvd_right (ddiv z hz) (g.B^D)
  rw [H] at dh
  have e := (dvd_add_left (dvd_mul_right _ _)).mp dh
  rw [pow_succ] at e
  have e' := (mul_dvd_mul_iff_left (pow_ne_zero _ (g.nz z hz))).mp e
  have h : (a*g.layer D j P z).derivative =
      ∑u∈Finset.range q,(a*g.jet D j u P).derivative*C z^u := by
    rw [layer,Finset.mul_sum,map_sum]
    apply Finset.sum_congr rfl
    intro u _
    rw [←mul_assoc,derivative_mul,←map_pow,derivative_C,mul_zero,add_zero]
  rwa [h] at e'

theorem jet_lift (D j m:ℕ) (P:K[X][X]) (hP:∀i,(P.coeff i).natDegree≤ q*D)
    (pm:P.natDegree≤ m) (size:d+2*(m+D*d)< g.S.card*d) (hd:j≤ D)
    (div:∀z∈g.S,g.r z^j∣P.map (evalRingHom z)) (zero:∀u< q,g.jet D j u P=0) :
    ∀z∈g.S,g.r z^(j+1)∣P.map (evalRingHom z) := by
  intro z hz
  obtain ⟨R,eq⟩:=g.jet_step D j m P hP pm size hd div z
  have e : g.layer D j P z=0 := by
    refine Finset.sum_eq_zero fun u hu => ?_
    rw [zero u (Finset.mem_range.mp hu),zero_mul]
  rw [e,mul_zero,zero_add] at eq
  have cp : IsCoprime (g.r z^(j+1)) (g.B^D) := (g.pr z hz).pow_left.pow_right
  exact cp.dvd_of_dvd_mul_left ⟨R,eq⟩
end Graph


end
end ProximityPrize.SubmissionBinaryLower.Pole48

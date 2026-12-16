import ProximityPrize.SubmissionBinaryLower.FourthPoleBonus48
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
open B6402MissedFibres
theorem head_dvd (P Q:K[X][X]) (d k:ℕ) (r:K[X]) (pd:P.natDegree≤ d)
    (hi:∀i,k < i → r∣Q.coeff i) :
    r∣(P*Q).coeff (d+k)-P.coeff d*Q.coeff k := by
  have mem : (d,k)∈_root_.Finset.HasAntidiagonal.antidiagonal (d+k) := _root_.Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
  rw [coeff_mul,←Finset.sum_erase_eq_sub (f:=fun i:ℕ×ℕ => P.coeff i.1*Q.coeff i.2) mem]
  apply Finset.dvd_sum
  intro i e
  obtain ⟨ne,en⟩:=Finset.mem_erase.mp e
  have eq:=_root_.Finset.HasAntidiagonal.mem_antidiagonal.mp en
  by_cases h : d < i.1
  · rw [coeff_eq_zero_of_natDegree_lt (pd.trans_lt h),zero_mul]
    exact dvd_zero _
  apply dvd_mul_of_dvd_right
  apply hi
  by_contra! h2
  exact ne (Prod.ext (by omega) (by omega))

theorem euler_Y (Q:K[X][X]) (k:ℕ) :
    (X*Q.derivative).coeff k=Q.coeff k*k := by
  cases k with
  | zero => simp
  | succ k => rw [coeff_X_mul,coeff_derivative,Nat.cast_succ]

theorem div_flow (f h Q:K[X][X]) (r:K[X]) (k:ℕ) (flow0:flow f h Q=0)
    (hd:h.natDegree≤4) (fd:f.natDegree≤5) (dr:r.derivative=0)
    (hi:∀i,k < i → r∣Q.coeff i) :
    r∣h.coeff 4*(Q.coeff k).derivative+f.coeff 5*(Q.coeff k*k) := by
  have hh := head_dvd h (dXBi Q) 4 k r hd (fun i ei => by
    obtain ⟨U,eq⟩:=hi i ei
    rw [coeff_dXBi,eq,derivative_mul,dr,zero_mul,zero_add]
    exact dvd_mul_right _ _)
  have ff := head_dvd f (X*Q.derivative) 5 k r fd (fun i ei => by
    rw [euler_Y]
    exact dvd_mul_of_dvd_left (hi i ei) _)
  rw [coeff_dXBi] at hh
  rw [show f*(X*Q.derivative)=X*(f*Q.derivative) by ring,
    show 5+k=4+k+1 by omega,coeff_X_mul,euler_Y] at ff
  have e:=dvd_add hh ff
  rw [sub_add_sub_comm,←coeff_add,show h*dXBi Q+f*Q.derivative=0 from flow0,
    coeff_zero,zero_sub,CharTwo.neg_eq] at e
  exact e

theorem transport_flat (A a V r:K[X]) (k:ℕ) (cp:IsCoprime r a)
    (da:(a*A).derivative=0)
    (div:r∣a*V.derivative+a.derivative*(V*k)) :
    r∣(A^(k%2)*V).derivative := by
  rw [CharTwo.natCast_eq_mod k] at div
  rcases (show k%2=0 ∨ k%2=1 by omega) with e|e
  · rw [e,pow_zero,one_mul]
    rw [e,Nat.cast_zero,mul_zero,mul_zero,add_zero] at div
    exact cp.dvd_of_dvd_mul_left div
  rw [e,pow_one]
  rw [e,Nat.cast_one,mul_one] at div
  have h := dvd_mul_of_dvd_left div A
  rw [derivative_mul] at da
  apply cp.dvd_of_dvd_mul_left
  rw [derivative_mul,show a*(A.derivative*V + A*V.derivative)=
    (a*V.derivative+a.derivative*V)*A by
      linear_combination V*da-(A*a.derivative*V)*(CharTwo.two_eq_zero (R:=K[X]))]
  exact h

theorem even_flow (F G:K[X][X][X]) (s:ℕ) (hF:F.natDegree≤1)
    (hG:G.natDegree≤ s) (dF:contactDeriv F=0) (dG:contactDeriv G=0) (even:s%2=0) :
    flow (F.coeff 0) (F.coeff 1) (F.resultant G 1 s)=0 := by
  rw [resultant_flow _ _ s hF hG dF dG,CharTwo.natCast_eq_mod,even,Nat.cast_zero,zero_mul,zero_mul]


end
end ProximityPrize.SubmissionBinaryLower.Pole48

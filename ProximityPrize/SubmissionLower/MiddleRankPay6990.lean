import ProximityPrize.SubmissionLower.MiddleSchedule6990

/- Rank stationary tariff at d = 133690. The tangent argument is adapted
   from gunjoh001 Price80 (Apache-2.0, 8991a39f-a753-47cb-aeb3-6ecbe7f1583e). -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000

namespace Koala6978.Band78A1.MiddleTickets6990
noncomputable section

open Finset Polynomial
open K1 (I K p)
open K1_14_2 (Ambient fixedAt)
open K1_14_1 (CRTLift PoleData)
open K1_14_2_2 (Active dual mass dot sectionDegree ODECaps)
open _root_.Band78A1.Early80 (Vec add dom)
open Lower6960.Far6978RescueGeometry (Model Family)
open WideRows6990 (Rows Initial fixed_count6990 fixedPrice fixedTop fixedTotal)
open P1_7_4 (ODEGuard)
open scoped Classical

def rankLimit (c : Fin 6) (k : Fin 4) :=
  if c.val < 2 ∧ (k = 1 ∨ k = 2) then min (sectionCap c k) (rankCap k) else sectionCap c k

def rankMenu (c : Fin 6) : Vec :=
  if c.val < 2 then add (menu c) rankCredit else menu c

def Tangent (cap W : Vec) (piv a h : ℕ) : Prop :=
  1200000 ≤ W 0 ∧ a+780863 ≤ W 1 ∧ h+780864+cap 2 ≤ W 2 ∧
  390430*piv^2 ≤ h*cap 2 ∧
  780860*cap 2*cap 1 + 390430*piv^2 ≤ a*cap 1 + h*cap 2 + 780860*piv*cap 1

private theorem tangent_bound {cap W : Vec} {piv a h : ℕ} (ok : Tangent cap W piv a h)
    {x y : ℕ} (hx : x ≤ cap 1) (hy : y ≤ cap 2) (xy : x ≤ y) :
    fixedPrice (y+2) (min (x+1) (y+2)) ≤ 1200000 + W 1*x + W 2*y := by
  obtain ⟨_,ca,ch,lo,up⟩ := ok
  have bd : 780860*y*x ≤ a*x+h*y+390430*x^2 := by
    have line : 780860*cap 2*x + 390430*piv^2 ≤ a*x+h*cap 2+780860*piv*x := by
      by_cases side : 780860*cap 2 ≤ a+780860*piv
      · nlinarith only [Nat.mul_le_mul_right x side,lo]
      · nlinarith only [Nat.mul_le_mul_right (cap 1 - x) (le_of_not_ge side),up,
          Nat.sub_add_cancel hx,congrArg (fun n => (a+780860*piv)*n) (Nat.sub_add_cancel hx),
          congrArg (fun n => (780860*cap 2)*n) (Nat.sub_add_cancel hx)]
    have sqr : 2*piv*x ≤ piv^2+x^2 := by nlinarith [sq_nonneg ((piv:ℤ)-x)]
    by_cases side : 780860*x ≤ h
    · nlinarith only [Nat.mul_le_mul_right y side]
    · nlinarith only [line,sqr,Nat.mul_le_mul_right (cap 2-y) (le_of_not_ge side),
        congrArg (fun n => h*n) (Nat.sub_add_cancel hy),
        congrArg (fun n => 780860*x*n) (Nat.sub_add_cancel hy)]
  have yh := Nat.mul_le_mul_right y hy
  have ax := Nat.mul_le_mul_right x ca
  have ay := Nat.mul_le_mul_right y ch
  have le : x+1 ≤ y+2 := by omega
  rw [min_eq_left le]
  unfold fixedPrice fixedTotal fixedTop WideRows6990.siteCeil WideRows6990.densityCeil
  refine le_trans (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (min_le_right _ _)) _) _) ?_
  rw [show y+2-1 = y+1 by omega, show 2*(x+1)-1 = 2*x+1 by omega]
  zify [le] at *
  nlinarith only [bd,yh,ax,ay,show (0:ℤ) ≤ x by positivity,show (0:ℤ) ≤ y by positivity]

private def pivot (c : Fin 6) : ℕ × ℕ × ℕ :=
  ![⟨68898,53564648339,35833080764⟩,⟨68898,53564648339,35823723369⟩,
    ⟨28108,150247741336,14934293902⟩,⟨31776,146826784535,15077876241⟩,
    ⟨37143,149830661127,14648389644⟩,⟨45407,150856180358,14648360792⟩] c

private theorem tangent_ticket (c : Fin 6) :
    Tangent (rankLimit c) (rankMenu c) (pivot c).1 (pivot c).2.1 (pivot c).2.2 := by
  fin_cases c <;> unfold Tangent <;> decide +kernel

theorem rank_pay {u : P1.Words} {del : Finset I} {M : Model u del} {Γ : Finset K}
    {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt}
    (ini : Initial R) (hi : M.overhead.toNat ≤ 2619) {J : Ideal Ambient} (rank : J ∈ ini.rank)
    (c : Fin 6) (fit : dom (sectionDegree J) (rankLimit c)) :
    (R.atParent J).card ≤ dot (rankMenu c) (sectionDegree J) := by
  have g := ini.rank_geom J rank
  have geo : ∀ Q ∈ ({J} : Finset (Ideal Ambient)), Active Q ∧ ¬ dual Q := by simp [g.1,g.2.1]
  let x := sectionDegree J 1
  let y := sectionDegree J 2
  let B := y+2
  let S := min (x+1) B
  obtain ⟨Eq, caps, fixed⟩ := P1_7_4.rank_equation {J} geo le_rfl le_rfl
  have roots : ∀ z ∈ R.atParent J, fixedAt Eq (F.scalar z) = 0 := by
    intro z hz
    simpa only [K1_14_2_2.eval_fixed] using RingHom.mem_ker.mp
      ((mem_filter.mp hz).2 (fixed J (mem_singleton_self J)))
  have capY : ∀ j i, (Eq.coeff j).coeff i ≠ 0 → i+j ≤ B := by
    intro j i hj
    have h : i+j ≤ y := by simpa only [y,mass,sum_singleton] using caps.2.2 j i hj
    exact h.trans (Nat.le_add_right _ _)
  have deg : Eq.natDegree ≤ B := by
    have head : Eq.coeff Eq.natDegree ≠ 0 := by
      rw [coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr caps.1
    have hn : (Eq.coeff Eq.natDegree).coeff (Eq.coeff Eq.natDegree).natDegree ≠ 0 := by
      rw [coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr head
    exact (Nat.le_add_left _ _).trans (capY _ _ hn)
  have ocaps : ODECaps Eq B S :=
    ⟨caps.1,le_min
      ((show Eq.natDegree ≤ x by simpa only [x,mass,sum_singleton] using caps.2.1).trans
        (Nat.le_add_right _ _)) deg,capY⟩
  have small : rankLimit c 2 + 2 < p := by fin_cases c <;> decide +kernel
  have guard : ODEGuard B S :=
    ⟨by dsimp [B]; omega, by dsimp [S,B]; omega, min_le_right _ _,
      (Nat.add_le_add_right (fit 2) 2).trans_lt small⟩
  have sub : R.atParent J ⊆ Γ := (filter_subset _ _).trans (filter_subset _ _)
  have fee := fixed_count6990 F hi guard Eq ocaps sub roots
  have xy : x ≤ y := by
    simpa [mass,x,y] using Research6969.MixedSectionCredit.mass_le {J} (fun Q h => (geo Q h).1)
  have ok := tangent_ticket c
  have paid := fee.trans (tangent_bound ok (fit 1) (fit 2) xy)
  have h0 : 0 < sectionDegree J 0 := g.1.seed_size.1
  have cover := ok.1.trans (Nat.le_mul_of_pos_right (rankMenu c 0) h0)
  simp only [dot,Fin.sum_univ_four]
  change (R.atParent J).card ≤ rankMenu c 0 * sectionDegree J 0 +
    rankMenu c 1 * x + rankMenu c 2 * y + rankMenu c 3 * sectionDegree J 3
  omega

#print axioms rank_pay

end
end Koala6978.Band78A1.MiddleTickets6990

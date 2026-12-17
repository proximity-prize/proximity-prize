/- Adapted for Koala6993 (A = 179506, window 2412..2669) from the 69.92
   middle-window suffix proof (Codex GPT-6 math/integration lanes) and
   gunjoh001's Apache-2.0 sources (8991a39f, d4cc60c3, e02d44a6, c11d6c77). -/
import ProximityPrize.SubmissionLower.MiddleRates93

/-!
Rank-stationary tariff for the 69.92 suffix. The tangent bound is adapted
from the private MiddleRankPay6990 and gunjoh001's Price80
(submission 8991a39f-a753-47cb-aeb3-6ecbe7f1583e, Apache-2.0).
Codex GPT-6 integration lane.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 15000

namespace Koala6978.Band78A1.SuffixRank93
noncomputable section

open Finset
open K1 (I K p)
open K1_14_2 (Ambient fixedAt)
open K1_14_2_2 (Active Fits ODECaps dot dual fixedOn mass sectionDegree)
open _root_.Band78A1.Early80 (Vec add)
open Koala6993.MidRescue (Model Family OnMark)
open Koala6993.MiddleRates93 (fixedPrice fixedTop fixedTotal fixed_count93)
open P1_7_4 (ODEGuard)
open scoped Classical

/-- Ordinate and mixed-degree limits of the six initial classes, with
the aggregate rank limits applied to the first two classes. -/
def limit (c : Fin 6) : ℕ × ℕ :=
  ![(69031,308996),(69031,308996),(29800,129580),(32600,136644),(38502,166992),(59866,256158)] c

/-- The opening menu with its existing rank credit on classes zero and one. -/
def prior (c : Fin 6) : Vec :=
  ![![462335655246,176352236495,8484555989,379170316],
    ![416591482087,176352236495,8484555989,379170328],
    ![3193696381739,155626466630,17921084495,1985525650],
    ![2937738224570,158833688545,19293104313,897053875],
    ![2842672115390,160240461604,15985851803,764500852],
    ![3282423544850,154696766801,18418966691,767512048]] c

def extra : Vec := ![0, 400, 24590071, 0]

abbrev menu (c : Fin 6) : Vec := add (prior c) extra

private def Tangent (xMax yMax : ℕ) (W : Vec) (pivot ordinate mixed : ℕ) : Prop :=
  1200000 ≤ W 0 ∧ ordinate + 781243 ≤ W 1 ∧ mixed + 781244 + yMax ≤ W 2 ∧
  390620 * pivot^2 ≤ mixed * yMax ∧
  781240 * yMax * xMax + 390620 * pivot^2 ≤ ordinate * xMax + mixed * yMax + 781240 * pivot * xMax

private theorem tangent_bound {xMax yMax : ℕ} {W : Vec} {pivot a h : ℕ}
    (ok : Tangent xMax yMax W pivot a h) {x y : ℕ} (hx : x ≤ xMax) (hy : y ≤ yMax) (xy : x ≤ y) :
    fixedPrice (y+2) (min (x+1) (y+2)) ≤ 1200000 + W 1*x + W 2*y := by
  obtain ⟨_,ca,ch,lo,up⟩ := ok
  have bd : 781240*y*x ≤ a*x+h*y+390620*x^2 := by
    have line : 781240*yMax*x + 390620*pivot^2 ≤ a*x+h*yMax+781240*pivot*x := by
      by_cases side : 781240*yMax ≤ a+781240*pivot
      · nlinarith only [Nat.mul_le_mul_right x side,lo]
      · nlinarith only [Nat.mul_le_mul_right (xMax-x) (le_of_not_ge side),up,
          Nat.sub_add_cancel hx,congrArg (fun n => (a+781240*pivot)*n) (Nat.sub_add_cancel hx),
          congrArg (fun n => (781240*yMax)*n) (Nat.sub_add_cancel hx)]
    have sqr : 2*pivot*x ≤ pivot^2+x^2 := by nlinarith [sq_nonneg ((pivot:ℤ)-x)]
    by_cases side : 781240*x ≤ h
    · nlinarith only [Nat.mul_le_mul_right y side]
    · nlinarith only [line,sqr,Nat.mul_le_mul_right (yMax-y) (le_of_not_ge side),
        congrArg (fun n => h*n) (Nat.sub_add_cancel hy),
        congrArg (fun n => 781240*x*n) (Nat.sub_add_cancel hy)]
  have yh := Nat.mul_le_mul_right y hy
  have ax := Nat.mul_le_mul_right x ca
  have ay := Nat.mul_le_mul_right y ch
  have le : x+1 ≤ y+2 := by omega
  rw [min_eq_left le]
  unfold fixedPrice fixedTotal fixedTop Koala6993.MiddleRates93.siteCeil Koala6993.MiddleRates93.densityCeil
  refine le_trans (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (min_le_right _ _)) _) _) ?_
  rw [show y+2-1 = y+1 by omega, show 2*(x+1)-1 = 2*x+1 by omega]
  zify [le] at *
  nlinarith only [bd,yh,ax,ay,show (0:ℤ) ≤ x by positivity,show (0:ℤ) ≤ y by positivity]

private def witness (c : Fin 6) : ℕ × ℕ × ℕ :=
  ⟨(limit c).1, menu c 1 - 781243, menu c 2 - 781244 - (limit c).2⟩

private theorem ticket (c : Fin 6) :
    Tangent (limit c).1 (limit c).2 (menu c) (witness c).1 (witness c).2.1 (witness c).2.2 := by
  fin_cases c <;> unfold Tangent <;> decide +kernel

theorem pay {u : P1.Words} {del : Finset I} {M : Model u del} {Γ T : Finset K}
    (F : Family M Γ) (hi : M.overhead.toNat ≤ 2669) (sub : T ⊆ Γ)
    {J : Ideal Ambient} (act : Active J) (rank : ¬ dual J)
    (on : ∀ z ∈ T, OnMark F J z) (c : Fin 6)
    (ord : sectionDegree J 1 ≤ (limit c).1) (mix : sectionDegree J 2 ≤ (limit c).2) :
    T.card ≤ dot (menu c) (sectionDegree J) := by
  let x := sectionDegree J 1
  let y := sectionDegree J 2
  have geo : ∀ Q ∈ ({J} : Finset (Ideal Ambient)), Active Q ∧ ¬ dual Q := by simp [act,rank]
  have xy : x ≤ y := by
    simpa [mass,x,y] using Research6969.MixedSectionCredit.mass_le {J} (fun Q h => (geo Q h).1)
  obtain ⟨Eq,caps,vanishes⟩ := P1_7_4.rank_equation {J} geo
    (B := y) (J := x) (by simp [mass,x]) (by simp [mass,y])
  have roots (z : K) (mem : z ∈ T) : fixedAt Eq (F.scalar z) = 0 := by
    simpa only [K1_14_2_2.eval_fixed] using RingHom.mem_ker.mp
      (on z mem (vanishes J (mem_singleton_self J)))
  let B := y+2
  let S := min (x+1) B
  have ocaps : ODECaps Eq B S :=
    ⟨caps.1,caps.2.1.trans (by dsimp [B,S]; omega),
      fun j i coeff => (caps.2.2 j i coeff).trans (Nat.le_add_right _ _)⟩
  have small : (limit c).2 + 2 < p := by fin_cases c <;> decide +kernel
  have guard : ODEGuard B S :=
    ⟨by dsimp [B]; omega,by dsimp [B,S]; omega,min_le_right _ _,
      (Nat.add_le_add_right mix 2).trans_lt small⟩
  have ok := ticket c
  have paid := (fixed_count93 F hi guard Eq ocaps sub roots).trans (tangent_bound ok ord mix xy)
  have h0 : 0 < sectionDegree J 0 := act.seed_size.1
  have cover := ok.1.trans (Nat.le_mul_of_pos_right (menu c 0) h0)
  simp only [dot,Fin.sum_univ_four]
  change T.card ≤ menu c 0 * sectionDegree J 0 + menu c 1*x + menu c 2*y +
    menu c 3 * sectionDegree J 3
  omega

/-- Charge the increased density once on the entire rank family, even when
different menus supply the individual rank sections. -/
theorem surcharge {S : Finset (Ideal Ambient)} (fit : Fits S (![20797,299417,1349844,8762913] : Vec)) :
    dot extra (mass S) ≤ 33192879565724 := by
  have hor : mass S 1 ≤ 299417 := fit 1
  have hmix : mass S 2 ≤ 1349844 := fit 2
  simp only [dot,Fin.sum_univ_four]
  change 0 * mass S 0 + 400 * mass S 1 + 24590071 * mass S 2 + 0 * mass S 3 ≤ _
  omega

#print axioms pay
#print axioms surcharge

end
end Koala6978.Band78A1.SuffixRank93

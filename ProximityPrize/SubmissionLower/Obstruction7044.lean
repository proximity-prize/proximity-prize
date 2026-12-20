import ProximityPrize.SubmissionLower.Joint7044

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace Koala7039.Projection
open MvPolynomial Finset
open Koala7000.IsolatedJet22J (BaseField Poly4 p7000 jetPoint)
open K1 (K)
open Koala7000.Cascade26A
open Koala7000.FloorBeforeFrob
open Koala7000.StaticDiff (IsZFree zCoeff isZFree_zCoeff)
open Koala7014.Bezout4Cap
open Koala7034
open scoped Classical BigOperators
noncomputable section

variable {p R : Poly4} {d a D w A n B : ℕ}

theorem WidePole.joint_block (h : WidePole p d a) (ha : 1 ≤ p.degreeOf 3) (hab : p.degreeOf 3 < p7000)
    (hR : Irreducible R) (hr : 1 ≤ (box R).r) (hb : 1 ≤ (box R).a)
    {u t m g : ℕ} (hu : u ≤ n) (hp : n < p7000) (ht : u ≤ t)
    (hm : u ≤ m) (hg : u ≤ g) (hw : w ≤ m+g) (hs : m+g < p7000)
    (hnz : ¬R ∣ pderiv 0 R) (Q : ℕ → ℕ → Poly4)
    (hc : ∀ i j, HasCap4 (Q i j) ((D,t,u,w),A))
    (hz : ∀ j, B < j → Q 0 j = 0) (hn : ∃ j, Q 0 j ≠ 0)
    (hstep : ∀ i j, pderiv 3 (Q i j) = (↑(i+1 : ℕ) : Poly4) * Q (i+1) j)
    (hfull : ∀ i ≤ m, R^(g+1) ∣ bundle p n B (Q i)) : False := by
  induction u using Nat.strong_induction_on generalizing w t m g Q with
  | ind u ih =>
    by_cases h0 : ∀ j, pderiv 2 (Q 0 j) = 0
    · have hf := e_free_tower Q (by omega : m < p7000)
        (fun i j => ((deg_cap (hc i j)).trans hu).trans_lt hp) h0 hstep
      exact h.joint_exit hR hr hb hnz Q hc hz hn hf hstep hs hw hfull
    push Not at h0
    obtain ⟨j,hj⟩ := h0
    have hp0 : 0 < u := by
      have hne : (Q 0 j).degreeOf 2 ≠ 0 := fun he => hj (pderiv_eq_zero_of_degreeOf_eq_zero he)
      exact (Nat.pos_of_ne_zero hne).trans_le (deg_cap (hc 0 j))
    let F := fun i j => pderiv 2 (Q i j)
    have he (i j : ℕ) : HasCap4 (F i j) ((D,t-1,u-1,w-2),A) := e_fall (hc i j)
    have hd (i j : ℕ) : (Q i j).degreeOf 2 ≤ n := (deg_cap (hc i j)).trans hu
    have hf (i j : ℕ) : (F i j).degreeOf 2 ≤ n := (deg_cap (he i j)).trans ((Nat.sub_le u 1).trans hu)
    refine @ih (u-1) (by omega) (w-2) (t-1) (m-1) (g-1) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) F he (fun i hi => by simp [F,hz i hi]) ⟨j,hj⟩ ?_ ?_
    · intro i l
      unfold F
      rw [pderiv_comm,hstep,pderiv_mul, (pderiv (R:=BaseField) (2:Fin 4)).map_natCast,
        zero_mul,zero_add]
    · intro i hi
      rw [Nat.sub_add_cancel (show 1 ≤ g by omega)]
      exact h.lower ha hab hR hb (hd i) (hd (i+1)) (hf i) (hstep i)
        (hfull i (by omega)) (hfull (i+1) (by omega))

end
end Koala7039.Projection

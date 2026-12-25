import ProximityPrize.SubmissionLower.SixthIndex

/-! Evaluate the clipped and mixed sums by consecutive intervals of rows. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e i j l q r u w x z : ℕ} {xs : List Node}

def rowSeries (f : ℕ → ℕ) (w u q r i x : ℕ) : List Node → ℕ
  | [] => Contact.loop (fun n => f (r+n)*x) (w+1-r)
  | ⟨j,y⟩ :: xs =>
    let s := max r (stop w u q j)
    Contact.loop (fun n =>
      let t := r+n
      f t * (x+(q*t/(6*radius u)-i)*(y-x)/(j-i))) (s-r) +
      rowSeries f w u q s j y xs

theorem rowSeries_eq (f : ℕ → ℕ) (hq : 0<q) (hr : r≤w+1) (i x : ℕ) (xs : List Node) :
    rowSeries f w u q r i x xs =
      ∑ t ∈ Ico r (w+1),f t*bdr u q i x xs t := by
  induction xs generalizing r i x with
  | nil =>
    rw [rowSeries,Contact.loop_eq,sum_Ico_eq_sum_range]
    rfl
  | cons p xs ih =>
    rcases p with ⟨j,y⟩
    have hi : r≤max r (stop w u q j) := le_max_left _ _
    have he : stop w u q j≤w+1 := min_le_left ..
    have hs : max r (stop w u q j)≤w+1 := max_le hr he
    rw [rowSeries,←sum_Ico_consecutive _ hi hs,ih hs,Contact.loop_eq]
    refine congrArg₂ (·+·) ?_ ?_
    · rw [sum_Ico_eq_sum_range]
      refine sum_congr rfl fun n hn => ?_
      have ht : r+n<stop w u q j := by rw [mem_range] at hn; omega
      rw [bdr,march,ite_eq_left ((stop_iff hq (ht.trans_le he)).mp ht)]
    · refine sum_congr rfl fun t ht => ?_
      obtain ⟨hb,ht⟩ := mem_Ico.mp ht
      have hj := (le_max_right r (stop w u q j)).trans hb
      simp only [bdr,march,ite_eq_right (mt (stop_iff hq ht).mpr (not_lt.mpr hj))]

theorem pageGroupedM (h : mixedPageTest b u a w l e i x xs=true)
    (hs : ∀ q,3≤q → q≤3 → rowSeries (LinearRows.count a w b u q) w 5 9 0 i x xs≤c) :
    PageM b u a w l e c := by
  refine pageM h fun q hi hq => ?_
  have hv := hs q hi hq
  rw [rowSeries_eq _ (by decide) (Nat.zero_le _),←range_eq_Ico] at hv
  rw [sumMixed,Contact.loop_eq]
  have he : bdr 5 9 i x xs = bdrLin i x xs := by
    funext t
    unfold bdr bdrLin
    rw [show 6*radius 5 = 12 by decide,show 9*t/12=3*t/4 by omega]
  rw [he] at hv
  exact hv

theorem pageGroupedC (h : pageTest b u a w l e i x xs=true)
    (hf₁ : fitsTest a w z=true) (hf₂ : fitsTest (a-b) (w-u) (z-2)=true)
    (hs : rowSeries (countC a w z b u u) w u u 0 i x xs≤c) (hu : 0<u) :
    PageC b u a w z l e c := by
  refine pageC h hf₁ hf₂ ?_
  rw [rowSeries_eq _ hu (Nat.zero_le _),←range_eq_Ico] at hs
  rw [totalC,Contact.loop_eq]
  exact hs

theorem pageGroupedD {q₀ r₀ : ℕ} (h : pageTest b u a w l e i x xs=true)
    (hf₁ : fitD a w z q₀=true) (hf₂ : fitD (a-b) (w-u) (z-2) (q₀-r₀)=true)
    (hr : r₀=2 ∨ r₀=3)
    (hs : rowSeries (countD a w z q₀ r₀ b u) w u u 0 i x xs≤c) (hu : 0<u) :
    PageD b u a w z q₀ r₀ l e c := by
  refine pageD h hf₁ hf₂ hr ?_
  rw [rowSeries_eq _ hu (Nat.zero_le _),←range_eq_Ico] at hs
  rw [totalD,Contact.loop_eq]
  exact hs

theorem pageGroupedF {q₀ r₀ : ℕ} (h : pageTestF b u a w l e i x xs=true)
    (hf₁ : fitD a w z q₀=true) (hf₂ : fitD (a-b) (w-u) (z-2) (q₀-r₀)=true)
    (hr : r₀=2 ∨ r₀=3)
    (hs : rowSeries (countD a w z q₀ r₀ b u) w u u 0 i x xs≤c) (hu : 0<u) :
    PageD b u a w z q₀ r₀ l e c := by
  refine pageF h hf₁ hf₂ hr ?_
  rw [rowSeries_eq _ hu (Nat.zero_le _),←range_eq_Ico] at hs
  rw [totalD,Contact.loop_eq]
  exact hs

end Aster71.Swell
end

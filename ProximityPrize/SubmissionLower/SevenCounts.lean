import ProximityPrize.SubmissionLower.SevenBox
import ProximityPrize.SubmissionLower.SevenPair
import ProximityPrize.SubmissionLower.PairLin
set_option Elab.async false

set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.SevenBox
open Finset Contact SlopeTrim
open scoped Classical
variable {a b c d i j n p q r s t u w x y z : ℕ}

def grows (n : ℕ) : Prop := n=0 ∨ 3*(n-1)/7 < 3*n/7
instance (n : ℕ) : Decidable (grows n) := by unfold grows;infer_instance

theorem eq_first (hg : grows n) :
    level (i+j) (i+2*j) = n ↔ i+j=3*n/7 ∧ j≤n-3*n/7-3*n/7 := by
  have hh := level_le (s:=i+j) (t:=i+2*j) (n:=n)
  have ht := level_le (s:=i+j) (t:=i+2*j) (n:=n-1)
  unfold grows at hg
  omega

theorem eq_second (hg : ¬grows n) :
    level (i+j) (i+2*j) = n ↔ i+2*j=n-3*n/7 ∧ i+j≤3*n/7 := by
  have hh := level_le (s:=i+j) (t:=i+2*j) (n:=n)
  have ht := level_le (s:=i+j) (t:=i+2*j) (n:=n-1)
  unfold grows at hg
  omega

def cells (a w z p n : ℕ) :=
  let c := 3*n/7
  let d := n-c
  if grows n then DoubleCut.vol2 a w (min z (d-c)) p (2*c)
  else pairedPlain a w z (min p c) d

theorem cells_eq (ha : w≤a) :
    (rowC a w z p 0 n).card = cells a w z p n := by
  unfold cells
  by_cases hg : grows n
  · have h₁ : rowC a w z p 0 n =
        DoubleCut.rowC a w (min z (n-3*n/7-3*n/7)) p 2 0 (2*(3*n/7)) := by
      ext v
      simp only [rowC,DoubleCut.rowC,mem_filter,Hinge.inside,mark,Nat.add_zero,eq_first hg,
        DoubleCut.mark_eq,ite_true]
      omega
    rw [h₁,DoubleCut.row_eq,if_pos (by omega),Nat.sub_zero,DoubleCut.two_closed ha,if_pos hg]
  have h₂ : rowC a w z p 0 n =
      bareRow a w z (min p (3*n/7)) Banner.scaleLin 0 (n-3*n/7) := by
    ext v
    simp only [rowC,bareRow,mem_filter,Hinge.inside,mark,Nat.add_zero,eq_second hg,
      show Finsupp.weight Banner.scaleLin v = v 2+2*v 3 from Banner.tail_eqLin v]
    omega
  rw [h₂,paired_bare ha,if_pos (by omega),Nat.sub_zero,if_neg hg]

def net (a w z p b u n : ℕ) :=
  cells a w z p n - if 7≤n then cells (a-b) (w-u) (z-2) (p-3) (n-7) else 0

theorem net_eq (ha : w≤a) (hr : w-u≤a-b) :
    incrementC a w z p b u 7 = net a w z p b u := by
  funext n
  rw [incrementC,cells_eq ha,net]
  by_cases hn : 7≤n
  · have he : rowC (a-b) (w-u) (z-2) (p-3) 7 n =
        rowC (a-b) (w-u) (z-2) (p-3) 0 (n-7) := by
      ext v
      simp only [rowC,mem_filter,Hinge.inside]
      omega
    rw [he,cells_eq hr,if_pos hn]
  have he : rowC (a-b) (w-u) (z-2) (p-3) 7 n = ∅ :=
    eq_empty_of_forall_notMem fun v hv => by
      have := (mem_filter.mp hv).2
      omega
  rw [he,card_empty,if_neg hn]

end Aster71.SevenBox
namespace Aster71.Swell.Affine
open Finset Banner SevenBox
variable {a b c d e i j k l n p q r s t u w x y z χ : ℕ} {xs : List Node}

structure CardSeven (χ b u a w z p l e c : ℕ) : Prop extends Basics (lane χ) b u a w l e where
  cap : 2*p+1≤w
  endCap : 3*z+3≤w
  supply : ∃ r : ℕ → ℕ,
    (∑ t ∈ range (7*w/6+1),SevenBox.incrementC a w z p b u 7 t*r t) ≤ c ∧
      ∀ t≤7*w/6,Mixed (lane χ) b u a w l e 6 t (r t)

theorem cardSeven (h : pageMix (lane χ) b 7 a w l e i x xs=true)
    (hp : 2*p+1≤w) (hz : 3*z+3≤w)
    (hs : rowSeries (net a w z p b 7) (7*w/6) 7 6 0 i x xs≤c) :
    CardSeven χ b 7 a w z p l e c := by
  obtain ⟨hb,hc⟩ := page_basic h
  refine ⟨hb,hp,hz,bdr 7 6 i x xs,?_,?_⟩
  · rw [net_eq hb.large hb.residual,range_eq_Ico]
    rw [rowSeries_eq _ (by decide) (Nat.zero_le _)] at hs
    exact hs
  intro t ht
  obtain ⟨s,y,hk,hy,ho⟩ := march_mix (k:=t) hb.positive (by rw [laneStride];exact ht) hc
  have ht' : 6*t<6*stride (lane χ)*(s+1) := by rw [laneStride];omega
  have hy' : y<(bdr 7 6 i x xs t:ℚ)+1 := by
    rw [bdr,show 6*t/(6*radius 7)=t by unfold radius;norm_num]
    exact hy
  exact ho.imp (fun h => ⟨s,y,ht',hy',h⟩) (fun h => ⟨s,y,ht',hy',h⟩)

end Aster71.Swell.Affine
end

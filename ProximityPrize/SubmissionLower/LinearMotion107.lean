import ProximityPrize.SubmissionLower.PairLin
import ProximityPrize.SubmissionLower.PairOrder107
import ProximityPrize.SubmissionLower.OrdinaryGrid
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.SlopeTrim
open Contact Bevel Banner MvPolynomial Finset Module Swell
open Layers Raw Census Koala73.Geometry Koala73.Loom
open scoped Classical
variable {a b w z p q r i j t l y g s L₀ : ℕ}
variable {E L : Type} [Field E] [Field L] [Algebra E L]
  {φ : MvPolynomial (Fin 4) E →ₐ[E] L} {H : MvPolynomial (Fin 4) E}

theorem widen_tag :
    roof φ l ⟨a,w,w,w,L₀⟩ DoubleCut.tag (t+1) ≤ DoubleCut.roofC φ l a w w w 2 (2*t+1) := by
  refine palette_mono le_rfl (Submodule.map_mono ?_)
  intro F hF
  refine DoubleCut.tail_memC.mpr fun x hx => ?_
  obtain ⟨ha,hw,hz,hp,_,ht⟩ := mem_strip.mp (mem_box.mp hF x hx)
  apply DoubleCut.strip_memC.mpr
  refine ⟨ha,hw,(Clipped.tag_eq x).symm.le.trans hz,(DoubleCut.tag_eq x).symm.le.trans hp,?_⟩
  rw [DoubleCut.tag_eq] at ht
  rw [DoubleCut.mark_eq,if_pos rfl]
  omega

theorem tag_ord (x : Shape) : Finsupp.weight DoubleCut.tag x≤ord x := by
  rw [DoubleCut.tag_eq,ord_eq]
  omega

namespace Bare
open Swell.PairCalc
def zone (a w z p : ℕ) := w≤a ∧ w≤2*min p (w/2)+min z (w/3)
instance : Decidable (zone a w z p) := by unfold zone;infer_instance

theorem raw (ha : w≤a) (hL : a+w≤L₀) (z p q t : ℕ) :
    whole a w (min z (w/3)) (min p (w/2)) q t =
      12*((row ⟨a,w,z,p,L₀⟩ Banner.scaleLin q t).card:ℤ) := by
  have he : row ⟨a,w,z,p,L₀⟩ Banner.scaleLin q t =
      bareRow a w (min z (w/3)) (min p (w/2)) Banner.scaleLin q t := by
    ext x
    simp only [row,FrameBounds.cells,Bevel.tiles,bareRow,mem_filter,Hinge.inside,Bevel.slope_eq,ord_eq]
    constructor
    · rintro ⟨⟨⟨h₁,h₂,h₃,h₄⟩,h₅⟩,h₆⟩
      exact ⟨⟨h₁,h₂,by omega,by omega⟩,h₆⟩
    · rintro ⟨⟨h₁,h₂,h₃,h₄⟩,h₆⟩
      exact ⟨⟨⟨h₁,h₂,by omega,by omega⟩,by omega⟩,h₆⟩
  rw [he,paired_bare ha]
  rfl

def plan (a w z p b r : ℕ) : RowPlan :=
  let Z₁ := min z (w/3)
  let P₁ := min p (w/2)
  let Z₂ := min (z-1) ((w-6)/3)
  let P₂ := min (p-r) ((w-6)/2)
  { eval := fun t => whole a w Z₁ P₁ 0 t - whole (a-b) (w-6) Z₂ P₂ 3 t
    stride := 2
    valid := fun i j => gate w Z₁ P₁ 0 i j && gate (w-6) Z₂ P₂ 3 i j
    breaks := sorted (edges w Z₁ P₁ 0 ++ edges (w-6) Z₂ P₂ 3) }

theorem sound (ha : zone a w z p) (hb : zone (a-b) (w-6) (z-1) (p-r))
    (hs : a-b+(w-6)≤L₀)
    (h : ∀ t,(row ⟨a-b,w-6,z-1,p-r,L₀⟩ Banner.scaleLin 3 t).card ≤
      (row ⟨a,w,z,p,a+w⟩ Banner.scaleLin 0 t).card) :
    (plan a w z p b r).Sound
      (fun t => 2*increment ⟨a,w,z,p,a+w⟩ ⟨a-b,w-6,z-1,p-r,L₀⟩ Banner.scaleLin 3 t) := by
  refine ⟨by change 0<2;decide,?_,?_⟩
  · intro t
    dsimp only [plan]
    rw [raw ha.1 le_rfl,raw hb.1 hs,increment,Nat.cast_mul,Nat.cast_sub (h t)]
    norm_num
    ring
  intro i j hj
  dsimp only [plan] at hj
  rw [Bool.and_eq_true] at hj
  exact (phase ha.1 (by omega) (by omega) ha.2 hj.1).sub (phase hb.1 (by omega) (by omega) hb.2 hj.2)

theorem direct (ha : zone a w z p) (hb : zone (a-b) (w-6) (z-1) (p-r))
    (hw : 6≤w) (hd : b≤a) (hg : g≤6) (hp : principal φ H) (hh : H≠0)
    (hf : FrameBounds.allows ⟨a,w,z,p,a+w⟩ H)
    (hdg : H.totalDegree=b) (hind : idx H=6) (hZ : Clipped.endWeight H=1)
    (hP : Bevel.topPair H=r) (hS : Bevel.topSlope H=b+g) (hT : Banner.widthLin H=3) :
    (plan a w z p b r).Sound (fun t => 2*increment ⟨a,w,z,p,a+w⟩
      (FrameBounds.residual ⟨a,w,z,p,a+w⟩ H) Banner.scaleLin (Banner.widthLin H) t) := by
  have hm := row_order (ω:=Banner.scaleLin) hp hh hf
  change ∀ t,(row _ _ (Banner.widthLin H) t).card ≤ _ at hm
  simp only [FrameBounds.residual,hdg,hind,hZ,hP,hS,hT] at hm ⊢
  exact sound ha hb (by omega) hm

end Bare

namespace PairOrder
theorem direct (ha : w≤a) (hy : y≤a-w) (hY : 2*y≤w)
    (ha' : w-6≤a-b) (hy' : y+g-6≤a-b-(w-6)) (hY' : 2*(y+g-6)≤w-6)
    (hw : 6≤w) (hd : b≤a) (hg : 6≤y+g) (hp : principal φ H) (hh : H≠0)
    (hf : FrameBounds.allows ⟨a,w,w,w,a+w-y⟩ H)
    (hdg : H.totalDegree=b) (hind : idx H=6) (hZ : Clipped.endWeight H=1)
    (hP : Bevel.topPair H=2) (hS : Bevel.topSlope H=b+g) :
    (plan a w b y g).Sound (increment ⟨a,w,w,w,a+w-y⟩
      (FrameBounds.residual ⟨a,w,w,w,a+w-y⟩ H) DoubleCut.tag (Bevel.topPair H)) := by
  have hm := row_order (ω:=DoubleCut.tag) hp hh hf
  change ∀ t,(row _ _ (Bevel.topPair H) t).card ≤ _ at hm
  have hs : a+w-y-(b+g)=a-b+(w-6)-(y+g-6) := by omega
  simp only [FrameBounds.residual,hdg,hind,hZ,hP,hS,hs] at hm ⊢
  exact sound ha hy hY le_rfl le_rfl ha' hy' hY' (by omega) (by omega) hm

end PairOrder
end Aster71.SlopeTrim
end

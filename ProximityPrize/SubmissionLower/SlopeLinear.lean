import ProximityPrize.SubmissionLower.LinearCrop
import ProximityPrize.SubmissionLower.Slateord8_12
import ProximityPrize.SubmissionLower.SlopeGeometry
set_option Elab.async false
set_option linter.all false

set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Aster71.SlopeTrim
open Aster71.Contact Aster71.Biv Finset Koala73.Geometry.Halyard71
open scoped Classical
variable {a w z p q t y : ℕ}

def linearMark (c d : ℕ) := c+2*d

theorem source_linear (hp : w≤p) (hq : q≤t) :
    sourceCells w z p linearMark q t = ClipLinRows.tails w z (t-q) := by
  ext x
  obtain ⟨i,c,d,s⟩ := x
  rw [sourceCells_mem,ClipLinRows.tails_mem]
  unfold linearMark
  constructor <;> intro h <;> omega

theorem loss_linear_sum (w z t y : ℕ) :
    ∑ x ∈ ClipLinRows.tails w z t,cellLoss y x =
      ∑ i ∈ range (ClipLinRows.length w z t), omitted (ClipLinRows.rem w z t-i) (y-t) := by
  simp_rw [←omit_eq]
  symm
  rw [sum_sigma']
  refine sum_bij' (fun x _ => ClipLinRows.plot w z t x) (fun y _ => ⟨ClipLinRows.bound z t-y.2.2.1,y.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ hij
    simp only [mem_sigma,mem_range,ClipLinRows.length,ClipLinRows.rem] at hij
    rw [ClipLinRows.plot,ClipLinRows.tails_mem]
    unfold ClipLinRows.rem
    dsimp only
    have hz := ClipLinRows.bound_le z t
    have ht := ClipLinRows.bound_mul z t
    omega
  · rintro ⟨b,c,d,s⟩ h
    rw [ClipLinRows.tails_mem] at h
    simp only [mem_sigma,mem_range,ClipLinRows.length,ClipLinRows.rem]
    obtain ⟨h₀,h₁,h₂⟩ := h
    have h₃ := ClipLinRows.le_bound h₁ (by omega : 2*d≤t)
    omega
  · rintro ⟨i,j⟩ hij
    simp only [mem_sigma,mem_range,ClipLinRows.length] at hij
    change (⟨ClipLinRows.bound z t-(ClipLinRows.bound z t-i),j⟩ : Σ _ : ℕ,ℕ)=⟨i,j⟩
    rw [show ClipLinRows.bound z t-(ClipLinRows.bound z t-i)=i by omega]
  · rintro ⟨b,c,d,s⟩ h
    rw [ClipLinRows.tails_mem] at h
    simp only [ClipLinRows.plot,ClipLinRows.rem,Prod.mk.injEq,true_and]
    obtain ⟨h₀,h₁,h₂⟩ := h
    have h₃ := ClipLinRows.le_bound h₁ (by omega : 2*d≤t)
    omega
  · rintro ⟨i,j⟩ hij
    simp only [mem_sigma,mem_range,ClipLinRows.length] at hij
    unfold cellLoss ClipLinRows.plot
    dsimp only
    have ht := ClipLinRows.bound_mul z t
    omega

def linearLoss (w z q t y : ℕ) :=
  if q≤t then
    let m := ClipLinRows.rem w z (t-q)
    let n := ClipLinRows.length w z (t-q)
    lossInterval (m+1-n) (m+1) (y-(t-q))
  else 0

theorem linear_loss_eq (hp : w≤p) :
    ∑ x ∈ sourceCells w z p linearMark q t,cellLoss y x = linearLoss w z q t y := by
  unfold linearLoss
  split
  · rename_i hq
    rw [source_linear hp hq,loss_linear_sum]
    let m := ClipLinRows.rem w z (t-q)
    let n := ClipLinRows.length w z (t-q)
    let yy := y-(t-q)
    change ∑ i ∈ range n,omitted (m-i) yy=lossInterval (m+1-n) (m+1) yy
    have hn : n≤m+1 := by unfold n m ClipLinRows.length ClipLinRows.rem;omega
    rw [←loss_interval (m+1-n) (m+1) yy (by omega),sum_Ico_eq_sum_range]
    rw [show m+1-(m+1-n)=n by omega]
    rw [←sum_range_reflect (fun i => omitted (m-i) yy) n]
    refine sum_congr rfl fun i hi => ?_
    rw [show m-(n-1-i)=m+1-n+i by have := mem_range.mp hi; omega]
  · rename_i hq
    apply sum_eq_zero
    rintro ⟨j,c,d,s⟩ hx
    rw [sourceCells_mem] at hx
    omega

theorem row_linear_eq (ha : w≤a) (hy : y≤a-w) (hp : w≤p) :
    (row ⟨a,w,z,p,a+w-y⟩ Banner.scaleLin q t).card =
      (if q≤t then ClipLinRows.vol a w z (t-q) else 0)-linearLoss w z q t y := by
  have hmark (i j c d : ℕ) : Finsupp.weight Banner.scaleLin (vec i j c d)=linearMark c d := by
    change Banner.tailLin (vec i j c d)=_
    rw [Banner.tail_eqLin]
    rfl
  rw [row_slope_sub ha hy hmark,linear_loss_eq hp]
  have hb : bareRow a w z p Banner.scaleLin q t=ClipLin.rowC a w z q t := by
    ext x
    rw [bareRow,ClipLin.rowC,mem_filter,mem_filter,Hinge.inside,entry]
    constructor
    · rintro ⟨⟨ha,hw,hz,_⟩,ht⟩
      exact ⟨⟨ha,hw,hz⟩,ht⟩
    · rintro ⟨⟨ha,hw,hz⟩,ht⟩
      refine ⟨⟨ha,hw,hz,?_⟩,ht⟩
      rw [ord_eq] at hw
      omega
  rw [hb,ClipLinRows.slices]
  split
  · rw [ClipLinRows.volume ha]
  · rfl

end Aster71.SlopeTrim
end

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1900000
noncomputable section
namespace Aster71.SlopeTrim

open Aster71.Contact Aster71.Banner Finset Module MvPolynomial Koala73.Geometry Koala73.Loom
open Layers Raw Census
open Aster71.Swell
open scoped Classical
local notation "Coord" => Fin 4
variable {a w z p l d c b g Ycap t i x χ : ℕ} {xs : List Node}

def clippedRank (a w z b g Ycap t : ℕ) :=
  (ClipLinRows.plain a w z t-linearLoss w z 0 t Ycap)-
    ((if 3≤t then ClipLinRows.plain (a-b) (w-6) (z-1) (t-3) else 0)-
      linearLoss (w-6) (z-1) 3 t (Ycap+g-6))

theorem normalize_row (a w z p L : ℕ) (ω : Coord → ℕ) (q t : ℕ) :
    row ⟨a,w,z,p,L⟩ ω q t=row ⟨a,w,z,p,min L (a+w)⟩ ω q t := by
  ext x
  simp only [row,FrameBounds.cells,Bevel.tiles,mem_filter]
  constructor
  · rintro ⟨⟨hx,hL⟩,hr⟩
    refine ⟨⟨hx,le_min hL ?_⟩,hr⟩
    obtain ⟨ha,hw,_,_⟩ := Hinge.inside.mp hx
    rw [Bevel.slope_eq,ord_eq] at *
    omega
  · rintro ⟨⟨hx,hL⟩,hr⟩
    exact ⟨⟨hx,hL.trans (min_le_left ..)⟩,hr⟩

theorem clipped_rank_eq {E : Type} [Field E] {H : MvPolynomial Coord E}
    (ha : w≤a) (hY : Ycap≤a-w) (hb : b≤a) (hw : 6≤w)
    (hr : w-6≤a-b) (hY' : Ycap+g-6≤(a-b)-(w-6)) (hg : g≤6)
    (hdg : H.totalDegree=b) (hind : idx H=6) (hZ : Clipped.endWeight H=1)
    (hP : Bevel.topPair H≤6) (hS : Bevel.topSlope H=b+g) (hT : widthLin H=3) :
    increment ⟨a,w,z,w,a+w-Ycap⟩ (FrameBounds.residual ⟨a,w,z,w,a+w-Ycap⟩ H)
      Banner.scaleLin (widthLin H) t=clippedRank a w z b g Ycap t := by
  have hmin : min (a+w-Ycap-(b+g)) ((a-b)+(w-6)) = (a-b)+(w-6)-(Ycap+g-6) := by omega
  unfold increment clippedRank FrameBounds.residual
  simp only [hdg,hind,hZ,hS,hT]
  rw [normalize_row (a-b) (w-6) (z-1) (w-Bevel.topPair H) (a+w-Ycap-(b+g)),hmin]
  rw [row_linear_eq ha hY le_rfl,row_linear_eq hr hY' (Nat.sub_le_sub_left hP _)]
  simp only [if_pos (Nat.zero_le _),Nat.sub_zero,ClipLinRows.plain_eq ha,ClipLinRows.plain_eq hr]

theorem cropRank (i x : ℕ) (xs : List Node) (a w z b g Ycap : ℕ) :
    rowSeries (clippedRank a w z b g Ycap) w 5 9 0 i x xs =
    rowSeries (clippedRank a w z b g Ycap) (min w ((w+z)/2)) 5 9 0 i x xs := by
  rw [rowSeries_eq _ (by decide) (Nat.zero_le _),rowSeries_eq _ (by decide) (Nat.zero_le _)]
  symm
  refine sum_subset (fun t ht => ?_) ?_
  · simp only [mem_Ico] at ht ⊢
    omega
  intro t ht hn
  simp only [mem_Ico] at ht hn
  have h₀ : w+ClipLinRows.bound z t+1-2*t = 0 := by have hb := ClipLinRows.bound_le z t; omega
  have hz : ClipLinRows.plain a w z t = 0 := by
    simp only [ClipLinRows.plain,ClipLinRows.length,h₀,Nat.min_zero,Nat.zero_mul,Nat.zero_div]
  simp only [clippedRank,hz,Nat.zero_sub,zero_mul]

structure ClipCard (χ b a w z Ycap g l e c : ℕ) extends Affine.Basics (Affine.ClipLin.lane χ) b 6 a w l e where
  sizeB : b≤a
  width6 : 6≤w
  allowY : Ycap≤a-w
  allowResidual : Ycap+g-6≤(a-b)-(w-6)
  supply : ∃ P : ℕ, LinearPermit b 6 a w P ∧ ∃ r : ℕ → ℕ,
    (∑ t ∈ range (w+1),clippedRank a w z b g Ycap t*r t)≤c ∧
    ∀ t≤w,Affine.ClipLin.MixedLin χ b 6 P 0 l e t (r t)

theorem clipCard (h : Affine.ClipLin.linearPage χ b 6 a w l d p i x xs=true)
    (hb : b≤a) (hw : 6≤w) (hy : Ycap≤a-w) (hr : Ycap+g-6≤(a-b)-(w-6))
    (hc : rowSeries (clippedRank a w z b g Ycap) (min w ((w+z)/2)) 5 9 0 i x xs≤c) :
    ClipCard χ b a w z Ycap g l d c := by
  obtain ⟨ha,hp,hx⟩ := Affine.ClipLin.linearPage_basic h
  refine ⟨ha,hb,hw,hy,hr,p,hp,bdr 5 9 i x xs,?_,?_⟩
  · rw [←cropRank,rowSeries_eq _ (by decide) (Nat.zero_le _),←range_eq_Ico] at hc
    exact hc
  intro t ht
  have hk : 3*t/4≤6*w/(6*radius 6) := by rw [show 6*radius 6=6 by decide];omega
  obtain ⟨s,y,hs,hy,hO⟩ := Affine.ClipLin.line_march ha.positive hk hx
  rw [bdr,show 6*radius 5=12 by decide,show 9*t/12=3*t/4 by omega]
  exact ⟨s,y,by omega,hy,hO⟩

end Aster71.SlopeTrim
end

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Aster71.Bevel.Tilt
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


open Swell Biv
variable {χ : ℕ}
variable {L₀ L₁ t₀ δ Ycap₀₀ Ycap₀₁ X₀ : ℕ}

open Banner
variable {g g₀ g₁ Ycap : ℕ}


def TrimFunds (b u a w z q₀ t₀ r₀ l d c χ Ycap g L h : ℕ) :=
  ∃ L₀ m e δ ξ,L₀≤a+w-Ycap ∧ d+5*ξ≤e ∧
    (ξ=0 ∨ (9≤b ∧ b≤14 ∧ (χ%100=10 ∨ χ%100=20))) ∧
    allowed (131071+h) L m e ∧ Flexible χ ξ b u L h l a w z q₀ L₀ t₀ r₀ (b+g) m e δ c

def TrimCoverage (b u a w z q₀ t₀ r₀ l d c χ Ycap i j g : ℕ) :=
  ∀ h L,h≤1007 → (131071+h)*b≤L → i≤L → L<j →
    TrimFunds b u a w z q₀ t₀ r₀ l d c χ Ycap g L h
theorem Ticket.soundTrim (x : Ticket) (htrim : Ycap≤x.trim)
    (hx : x.check b u a w z q₀ t₀ r₀ l d c χ g g i=true)
    (hh : h≤1007) (hl : i≤L) (hr : L≤x.top) (hd : (131071+h)*b≤L) :
    TrimFunds b u a w z q₀ t₀ r₀ l d c χ Ycap g L h := by
  rcases x with ⟨m,e,j,δ,Ycap₀,M,V,C,B,R,Z₁⟩
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hx
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨ht,hA⟩,hB⟩,he,hopt,hi,hj,hk⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩ := hx
  obtain ⟨hM,hF⟩ := ready_sound hA
  obtain ⟨hN,hG⟩ := ready_sound hB
  obtain ⟨hL,hL₀,hL₁,hg₁⟩ := ht
  change L≤j at hr
  have ha : allowed 131071 j m e := ⟨by decide,(Nat.le_add_right ..).trans hk⟩
  have hw : L+131071*(a-b)≤limitAt (131071+h) L m e := by
    have hv := Nat.mul_le_mul_left e (show L+178324-(131071+h)≤j+178324-131071 by omega)
    unfold limitAt
    omega
  exact ⟨a+w-Ycap₀,m,e,δ+(1007-h)*Z₁,R,Nat.sub_le_sub_left htrim _,he,hopt,tilt_down ha hr hh,
    slide_sound hm hr hh,hL,hL₀,hL₁,hw,
    by exact (changing (δ:=δ) (R:=Z₁) ha hi hj (Spot.corner_soundB hM hN hF hG h₀)
      (Spot.corner_soundB hM hN hF hG h₁) (Spot.corner_soundB hM hN hF hG h₂)
      (Spot.corner_soundB hM hN hF hG h₃) hh hl hr hd)⟩

variable {i' : ℕ}

theorem agreeTrim {xs : List Ticket}
    (hx : pack b u a w z q₀ t₀ r₀ l d c χ g g j i xs=true)
    (hy : xs.all (fun x => decide (Ycap≤x.trim))=true) :
    TrimCoverage b u a w z q₀ t₀ r₀ l d c χ Ycap i j g := by
  induction xs generalizing i with
  | nil =>
    rw [pack,decide_eq_true_eq] at hx
    intro h L hh hd hl hr
    omega
  | cons x xs ih =>
    rw [pack,Bool.and_eq_true] at hx
    rw [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hy
    intro h L hh hd hl hr
    by_cases he : L≤x.top
    · exact x.soundTrim hy.1 hx.1 hh hl he hd
    exact ih hx.2 hy.2 h L hh hd (by omega) hr

theorem TrimCoverage.join
    (h₀ : TrimCoverage b u a w z q₀ t₀ r₀ l d c χ Ycap i j g)
    (h₁ : TrimCoverage b u a w z q₀ t₀ r₀ l d c χ Ycap j i' g) :
    TrimCoverage b u a w z q₀ t₀ r₀ l d c χ Ycap i i' g := by
  intro h L hh hd hl hr
  rcases lt_or_ge L j with hj | hj
  · exact h₀ h L hh hd hl hj
  · exact h₁ h L hh hd hj hr

end Aster71.Bevel.Tilt
end

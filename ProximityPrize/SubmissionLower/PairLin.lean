import ProximityPrize.SubmissionLower.SlopeLinear
set_option Elab.async false

set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace Aster71.SlopeTrim

open Contact Biv Finset Koala73.Geometry.Halyard71 Koala73.Geometry MvPolynomial
open scoped Classical
variable {a w z p q t y : ℕ}

def pairedTails (w z p t : ℕ) := (ClipLinRows.tails w z t).filter (fun x => x.2.1+x.2.2.1≤p)
def pairLength (w z p t : ℕ) :=
  min (ClipLinRows.length w z t) (p+ClipLinRows.bound z t+1-t)

theorem pairedTails_mem {b c d s : ℕ} :
    (b,c,d,s) ∈ pairedTails w z p t ↔ b+2*c+3*d+s=w ∧ d≤z ∧ c+2*d=t ∧ c+d≤p := by
  rw [pairedTails,mem_filter,ClipLinRows.tails_mem]
  simp only [and_assoc]

theorem source_paired (hq : q≤t) :
    sourceCells w z p linearMark q t = pairedTails w z p (t-q) := by
  ext x
  obtain ⟨i,c,d,s⟩ := x
  rw [sourceCells_mem,pairedTails_mem]
  unfold linearMark
  constructor <;> intro h <;> omega

theorem sum_paired (f : Cell → ℕ) :
    ∑ x ∈ pairedTails w z p t,f x =
      ∑ i ∈ range (pairLength w z p t),
        ∑ j ∈ range (ClipLinRows.rem w z t-i+1),f (ClipLinRows.plot w z t ⟨i,j⟩) := by
  symm
  rw [sum_sigma']
  refine sum_bij' (fun x _ => ClipLinRows.plot w z t x)
    (fun y _ => ⟨ClipLinRows.bound z t-y.2.2.1,y.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ hij
    simp only [mem_sigma,mem_range,pairLength,ClipLinRows.length,ClipLinRows.rem] at hij
    rw [ClipLinRows.plot,pairedTails_mem]
    unfold ClipLinRows.rem
    dsimp only
    have hz := ClipLinRows.bound_le z t
    have ht := ClipLinRows.bound_mul z t
    omega
  · rintro ⟨b,c,d,s⟩ h
    rw [pairedTails_mem] at h
    simp only [mem_sigma,mem_range,pairLength,ClipLinRows.length,ClipLinRows.rem]
    obtain ⟨h₀,h₁,h₂,hp⟩ := h
    have h₃ := ClipLinRows.le_bound h₁ (by omega : 2*d≤t)
    omega
  · rintro ⟨i,j⟩ hij
    simp only [mem_sigma,mem_range,pairLength,ClipLinRows.length] at hij
    change (⟨ClipLinRows.bound z t-(ClipLinRows.bound z t-i),j⟩ : Σ _ : ℕ,ℕ)=⟨i,j⟩
    rw [show ClipLinRows.bound z t-(ClipLinRows.bound z t-i)=i by omega]
  · rintro ⟨b,c,d,s⟩ h
    rw [pairedTails_mem] at h
    simp only [ClipLinRows.plot,ClipLinRows.rem,Prod.mk.injEq,true_and]
    obtain ⟨h₀,h₁,h₂,_⟩ := h
    have h₃ := ClipLinRows.le_bound h₁ (by omega : 2*d≤t)
    omega
  · intros
    rfl

def pairedLoss (w z p q t y : ℕ) :=
  if q≤t then
    let m := ClipLinRows.rem w z (t-q)
    let n := pairLength w z p (t-q)
    lossInterval (m+1-n) (m+1) (y-(t-q))
  else 0

theorem paired_loss_eq :
    ∑ x ∈ sourceCells w z p linearMark q t,cellLoss y x = pairedLoss w z p q t y := by
  unfold pairedLoss
  split
  · rename_i hq
    rw [source_paired hq,sum_paired]
    let m := ClipLinRows.rem w z (t-q)
    let n := pairLength w z p (t-q)
    let yy := y-(t-q)
    have hn : n≤m+1 := by unfold n m pairLength ClipLinRows.length ClipLinRows.rem; omega
    have hn' : n≤ClipLinRows.length w z (t-q) := min_le_left ..
    have hinner (i : ℕ) (hi : i∈range n) :
        (∑ j ∈ range (m-i+1),
          cellLoss y (ClipLinRows.plot w z (t-q) ⟨i,j⟩)) = omitted (m-i) yy := by
      have hi' := mem_range.mp hi
      rw [←omit_eq]
      refine sum_congr rfl fun j hj => ?_
      unfold cellLoss ClipLinRows.plot
      dsimp only
      have ht := ClipLinRows.bound_mul z (t-q)
      change y-((t-q-2*(ClipLinRows.bound z (t-q)-i))+2*(ClipLinRows.bound z (t-q)-i)+(m-i-j)) = _
      unfold yy
      omega
    change (∑ i ∈ range n,∑ j ∈ range (m-i+1),
      cellLoss y (ClipLinRows.plot w z (t-q) ⟨i,j⟩)) = _
    rw [sum_congr rfl hinner,←loss_interval (m+1-n) (m+1) yy (by omega),
      sum_Ico_eq_sum_range,show m+1-(m+1-n)=n by omega,
      ←sum_range_reflect (fun i => omitted (m-i) yy) n]
    refine sum_congr rfl fun i hi => ?_
    rw [show m-(n-1-i)=m+1-n+i by have := mem_range.mp hi; omega]
  · rename_i hq
    apply sum_eq_zero
    rintro ⟨j,c,d,s⟩ hx
    rw [sourceCells_mem] at hx
    omega


def pairedPlain (a w z p t : ℕ) :=
  let m := ClipLinRows.rem w z t
  let n := pairLength w z p t
  let h := 2*(a-ClipLinRows.cut z t)+2
  n*(6*(m+1)*(h-m)+(n-1)*(2*n-1)-3*(h+1)*(n-1))/12

theorem paired_volume (ha : w≤a) :
    ∑ x ∈ pairedTails w z p t,(a+1-prefixDegree x)=pairedPlain a w z p t := by
  rw [sum_paired]
  have hm (i : ℕ) (hi : i ∈ range (pairLength w z p t)) :
      (∑ j ∈ range (ClipLinRows.rem w z t-i+1),
        (a+1-prefixDegree (ClipLinRows.plot w z t ⟨i,j⟩))) =
      ∑ j ∈ range (ClipLinRows.rem w z t-i+1),(a+1-(j+ClipLinRows.cut z t+i)) := by
    refine sum_congr rfl fun j hj => ?_
    have hb := ClipLinRows.bound_mul z t
    have hp := (mem_range.mp hi).trans_le (min_le_left .. : pairLength w z p t≤ClipLinRows.length w z t)
    unfold prefixDegree ClipLinRows.plot ClipLinRows.cut
    dsimp only
    unfold ClipLinRows.length at hp
    omega
  rw [sum_congr rfl hm]
  let m := ClipLinRows.rem w z t
  let n := pairLength w z p t
  let h := 2*(a-ClipLinRows.cut z t)+2
  have hbound : n≤ClipLinRows.length w z t := min_le_left ..
  have hz : m≤h := by
    have hb := ClipLinRows.bound_mul z t
    unfold h m ClipLinRows.rem ClipLinRows.cut
    omega
  let L := 6*(m+1)*(h-m)+(n-1)*(2*n-1)
  let R := 3*(h+1)*(n-1)
  have hh : (2:ℤ)*(a-ClipLinRows.cut z t:ℕ)+2-(m:ℤ) = ↑(h-m) := by unfold h at *;omega
  have he : ClipLinRows.integrated m (↑(h-m:ℕ)) n = (↑(n*L):ℤ)-↑(n*R) := by
    unfold ClipLinRows.integrated L R
    by_cases hn : n=0
    · simp [hn]
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,
      Nat.cast_sub hz,Nat.cast_sub (show 1≤n by omega),
      Nat.cast_sub (show 1≤2*n by omega)]
    ring
  have hEq := ClipLinRows.families ha hbound
  rw [hh,he] at hEq
  let B := ∑ i ∈ range n,∑ j ∈ range (m-i+1),(a+1-(j+ClipLinRows.cut z t+i))
  change 12*(B:ℤ) = (↑(n*L):ℤ)-↑(n*R) at hEq
  have hpos : (0:ℤ)≤12*B := by positivity
  have hnon : n*R≤n*L := by
    exact_mod_cast (show (↑(n*R):ℤ)≤↑(n*L) by linarith only [hEq,hpos])
  rw [←Int.ofNat_sub hnon] at hEq
  have hout : 12*B=n*L-n*R := by exact_mod_cast hEq
  change B=n*(L-R)/12
  rw [Nat.mul_sub,←hout]
  omega

theorem paired_bare (ha : w≤a) :
    (bareRow a w z p Banner.scaleLin q t).card =
      if q≤t then pairedPlain a w z p (t-q) else 0 := by
  by_cases hq : q≤t
  · rw [ite_eq_left hq,←paired_volume ha]
    let f (x : Shape) := if x 3≤z ∧ x 2+x 3≤p ∧ Banner.tailLin x+q=t then 1 else 0
    have he : bareRow a w z p Banner.scaleLin q t =
        (Contact.entries a w w).filter (fun x => x 3≤z ∧ x 2+x 3≤p ∧ Banner.tailLin x+q=t) := by
      ext x
      simp only [bareRow,mem_filter,Hinge.inside,entry,ord_eq]
      change (x.degree≤a ∧ x 1+2*(x 2)+3*(x 3)≤w ∧ x 3≤z ∧ x 2+x 3≤p) ∧
        Banner.tailLin x+q=t ↔ _
      constructor <;> intro h <;> omega
    rw [he,card_filter]
    simp only [pairedTails,ClipLinRows.tails,←Finset.filter_filter,sum_filter]
    change ∑ x ∈ Contact.entries a w w,f x = _
    refine sheet_transfer a w _ _ fun b c d s _ => ?_
    simp_rw [f,Banner.tail_eqLin]
    change ∑ _ ∈ range (a+1-(b+c+d)),(if d≤z ∧ c+d≤p ∧ c+2*d+q=t then 1 else 0) = _
    simp [show (c+2*d+q=t)=(c+2*d=t-q) from propext (by omega),and_left_comm, and_assoc, and_comm]
    by_cases hz : d≤z <;> by_cases hc : c+2*d=t-q <;> by_cases hp : c+d≤p <;> simp [hz,hc,hp,prefixDegree]
  · rw [ite_eq_right hq,card_eq_zero]
    refine eq_empty_of_forall_notMem fun x hx => hq ?_
    unfold bareRow at hx
    exact (mem_filter.mp hx).2 ▸ Nat.le_add_left _ _

theorem row_paired_eq (ha : w≤a) (hy : y≤a-w) :
    (row ⟨a,w,z,p,a+w-y⟩ Banner.scaleLin q t).card =
      (if q≤t then pairedPlain a w z p (t-q) else 0)-pairedLoss w z p q t y := by
  have hmark (i j c d : ℕ) : Finsupp.weight Banner.scaleLin (vec i j c d)=linearMark c d := by
    change Banner.tailLin (vec i j c d)=_
    rw [Banner.tail_eqLin]
    rfl
  rw [row_slope_sub ha hy hmark,paired_loss_eq,paired_bare ha]


def pairedRank (a w z p b r g Ycap t : ℕ) :=
  (pairedPlain a w z p t-pairedLoss w z p 0 t Ycap)-
    ((if 3≤t then pairedPlain (a-b) (w-6) (z-1) (p-r) (t-3) else 0)-
      pairedLoss (w-6) (z-1) (p-r) 3 t (Ycap+g-6))

theorem paired_rank_eq {E : Type} [Field E] {H : MvPolynomial (Fin 4) E}
    {b r g Ycap : ℕ}
    (ha : w≤a) (hY : Ycap≤a-w) (hb : b≤a) (hw : 6≤w)
    (hr : w-6≤a-b) (hY' : Ycap+g-6≤(a-b)-(w-6)) (hg : g≤6)
    (hdg : H.totalDegree=b) (hind : Census.idx H=6) (hZ : Clipped.endWeight H=1)
    (hP : Bevel.topPair H=r) (hS : Bevel.topSlope H=b+g) (hT : Banner.widthLin H=3) :
    increment ⟨a,w,z,p,a+w-Ycap⟩ (FrameBounds.residual ⟨a,w,z,p,a+w-Ycap⟩ H)
      Banner.scaleLin (Banner.widthLin H) t=pairedRank a w z p b r g Ycap t := by
  have hmin : min (a+w-Ycap-(b+g)) ((a-b)+(w-6)) = (a-b)+(w-6)-(Ycap+g-6) := by omega
  unfold increment pairedRank FrameBounds.residual
  simp only [hdg,hind,hZ,hP,hS,hT]
  rw [normalize_row (a-b) (w-6) (z-1) (p-r) (a+w-Ycap-(b+g)),hmin]
  rw [row_paired_eq ha hY,row_paired_eq hr hY']
  simp only [if_pos (Nat.zero_le _),Nat.sub_zero]


open Swell

theorem cropPairRank (i x : ℕ) (xs : List Node) (a w z p b r g Ycap : ℕ) :
    rowSeries (pairedRank a w z p b r g Ycap) w 5 9 0 i x xs =
    rowSeries (pairedRank a w z p b r g Ycap) (min w ((w+z)/2)) 5 9 0 i x xs := by
  rw [rowSeries_eq _ (by decide) (Nat.zero_le _),rowSeries_eq _ (by decide) (Nat.zero_le _)]
  symm
  refine sum_subset (fun t ht => ?_) ?_
  · simp only [mem_Ico] at ht ⊢
    omega
  intro t ht hn
  simp only [mem_Ico] at ht hn
  have h₀ : w+ClipLinRows.bound z t+1-2*t = 0 := by have hz := ClipLinRows.bound_le z t; omega
  have hz : pairedPlain a w z p t=0 := by
    simp only [pairedPlain,pairLength,ClipLinRows.length,h₀,Nat.min_zero,Nat.zero_min,
      Nat.zero_mul,Nat.zero_div]
  simp only [pairedRank,hz,Nat.zero_sub,zero_mul]

structure PairCard (χ b a w z p r Ycap g l d c : ℕ)
    : Prop extends Affine.Basics (Affine.ClipLin.lane χ) b 6 a w l d where
  sizeB : b≤a
  width6 : 6≤w
  allowY : Ycap≤a-w
  allowResidual : Ycap+g-6≤(a-b)-(w-6)
  supply : ∃ P,LinearPermit b 6 a w P ∧ ∃ cost : ℕ→ℕ,
    (∑ t ∈ range (w+1),pairedRank a w z p b r g Ycap t*cost t)≤c ∧
    ∀ t≤w,Affine.ClipLin.MixedLin χ b 6 P 0 l d t (cost t)

theorem pairCard {χ b r Ycap g l d c P i x : ℕ} {xs : List Node}
    (h : Affine.ClipLin.linearPage χ b 6 a w l d P i x xs=true)
    (hb : b≤a) (hw : 6≤w) (hy : Ycap≤a-w) (hr : Ycap+g-6≤(a-b)-(w-6))
    (hc : rowSeries (pairedRank a w z p b r g Ycap) (min w ((w+z)/2)) 5 9 0 i x xs≤c) :
    PairCard χ b a w z p r Ycap g l d c := by
  obtain ⟨ha,hp,hx⟩ := Affine.ClipLin.linearPage_basic h
  refine ⟨ha,hb,hw,hy,hr,P,hp,bdr 5 9 i x xs,?_,?_⟩
  · rw [←cropPairRank,rowSeries_eq _ (by decide) (Nat.zero_le _),←range_eq_Ico] at hc
    exact hc
  intro t ht
  have hk : 3*t/4≤6*w/(6*radius 6) := by rw [show 6*radius 6=6 by decide];omega
  obtain ⟨s,y,hs,hy,hO⟩ := Affine.ClipLin.line_march ha.positive hk hx
  rw [bdr,show 6*radius 5=12 by decide,show 9*t/12=3*t/4 by omega]
  exact ⟨s,y,by omega,hy,hO⟩


theorem PairCard.zero_grade {χ b a w z p r g g' l d c : ℕ}
    (h : PairCard χ b a w z p r 0 g l d c) (hg : g≤6) (hg' : g'≤6) :
    PairCard χ b a w z p r 0 g' l d c := by
  obtain ⟨P,hP,cost,hprice,hunit⟩ := h.supply
  have he (t : ℕ) : pairedRank a w z p b r g' 0 t=pairedRank a w z p b r g 0 t := by
    simp [pairedRank,Nat.sub_eq_zero_of_le hg,Nat.sub_eq_zero_of_le hg']
  refine ⟨h.toBasics,h.sizeB,h.width6,h.allowY,?_,P,hP,cost,?_,hunit⟩
  · simp [Nat.sub_eq_zero_of_le hg']
  · simpa only [he] using hprice

end Aster71.SlopeTrim

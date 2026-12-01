import ProximityPrize.SubmissionLower.Z6970H2307SlopeShape
import ProximityPrize.SubmissionLower.Z6970ExpandedRankCombine
import ProximityPrize.SubmissionLower.Z6970ExpandedRemainderData
import ProximityPrize.SubmissionLower.Wide50EulerPrimaryBlock
import ProximityPrize.SubmissionLower.Z6970ExpandedPivotContact
set_option Elab.async false

-- merged module Z6970ExpandedHceilH2307
section Merged_Z6970ExpandedHceilH2307

set_option Elab.async false
set_option autoImplicit false

namespace ExpandedOrderH2307
open ExpandedTaper6970
open scoped BigOperators

theorem hceil_of_plateau
    (hp : (∑ z : ExpandedPivotOpt6970.Column, triangle z) ≤ 277161303086208) :
    layerWidth * (21230822871131 - 1) < sourceRank :=
  certified_hceil (rank_budget_of_certificates hp exact_remainder_le)

end ExpandedOrderH2307

end Merged_Z6970ExpandedHceilH2307

-- merged module Z6970PlateauIntegral
section Merged_Z6970PlateauIntegral

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace ExpandedPlateauIntegral6970
open Finset KoalaPiecewiseTriangle KoalaLinearWindow
open scoped BigOperators

def poly (a d : ℤ) (n : ℕ) : ℤ :=
  let k : ℤ := n
  6*k*a*(a+1) + 3*d*(2*a+1)*k*(k-1) + d*d*k*(k-1)*(2*k-1)

theorem poly_eq (a d : ℤ) (n : ℕ) :
    6 * (∑ i ∈ range n, (a+d*(i:ℤ))*(a+d*(i:ℤ)+1)) = poly a d n := by
  induction n with
  | zero => simp [poly]
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    simp only [poly, Nat.cast_succ]
    ring

def clipped (s : Span) (l : Line) : ℤ :=
  let pos := s.keep l
  poly (l.at pos.lo) l.d pos.size / 6

theorem clipped_eq (s : Span) (l : Line) :
    clipped s l = ∑ x ∈ s.finset, Low48PrimaryPivot.twiceTri (l.at x) := by
  rw [split_sum s l (fun x => Low48PrimaryPivot.twiceTri (l.at x))]
  have hn : (∑ x ∈ (s.split l).2.finset, Low48PrimaryPivot.twiceTri (l.at x)) = 0 := by
    apply sum_eq_zero
    intro x hx
    have ht := ((mem_keep _ _ _).mp hx).2
    change 0 ≤ -l.a-1 + (-l.d)*x at ht
    simp only [neg_mul] at ht
    simp [Low48PrimaryPivot.twiceTri, max_eq_left (show l.at x ≤ 0 by unfold Line.at; omega)]
  rw [hn,add_zero]
  change _ = ∑ x ∈ (s.keep l).finset, _
  rw [sum_congr rfl (g := fun x => l.at x * (l.at x + 1)) (by
    intro x hx
    exact congrArg (fun z : ℤ => z*(z+1)) (max_eq_right ((mem_keep _ _ _).mp hx).2))]
  rw [Span.sum_eq_range]
  let pos := s.keep l
  have hv (i : ℕ) : l.at (pos.lo + (i:ℤ)) = l.at pos.lo + l.d*(i:ℤ) := by
    simp [Line.at,mul_add,add_assoc]
  change poly (l.at pos.lo) l.d pos.size / 6 = ∑ i ∈ range pos.size, l.at (pos.lo+(i:ℤ))*(l.at (pos.lo+(i:ℤ))+1)
  simp_rw [hv]
  have h := poly_eq (l.at pos.lo) l.d pos.size
  omega

def delta (z : ℤ) : ℤ :=
  Low48PrimaryPivot.twiceTri z - Low48PrimaryPivot.twiceTri (z-1835)

def bill (s : Span) (l : Line) : ℤ :=
  clipped s l - clipped s ⟨l.a-1835,l.d⟩

theorem bill_eq (s : Span) (l : Line) :
    bill s l = ∑ x ∈ s.finset, delta (l.at x) := by
  unfold bill delta
  rw [clipped_eq,clipped_eq,sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro x _
  congr 1
  simp [Line.at]
  ring

def value (v x : ℤ) : List Line → ℤ
  | [] => v
  | k :: ks => value (max v (k.at x)) x ks

def receipt (s : Span) (l : Line) : List Line → ℤ
  | [] => bill s l
  | k :: ks =>
    if s.hi ≤ s.lo then 0 else
      let cut := s.split (l.sub k)
      receipt cut.1 l ks + receipt cut.2 k ks

theorem receipt_eq (s : Span) (l : Line) (ls : List Line) :
    receipt s l ls = ∑ x ∈ s.finset, delta (value (l.at x) x ls) := by
  induction ls generalizing s l with
  | nil => exact bill_eq s l
  | cons k ks ih =>
    by_cases he : s.hi ≤ s.lo
    · have hz : s.finset = ∅ := Finset.Ico_eq_empty_of_le he
      simp [receipt,he,hz]
    simp only [receipt,if_neg he]
    rw [ih,ih,split_sum s (l.sub k) (fun x => delta (value (l.at x) x (k::ks)))]
    congr 1
    · apply sum_congr rfl
      intro x hx
      have ht := ((mem_keep _ _ _).mp hx).2
      change 0 ≤ (l.a-k.a)+(l.d-k.d)*x at ht
      rw [sub_mul] at ht
      have hk : k.at x ≤ l.at x := by unfold Line.at; omega
      simp [value,max_eq_left hk]
    · apply sum_congr rfl
      intro x hx
      have ht := ((mem_keep _ _ _).mp hx).2
      change 0 ≤ -(l.a-k.a)-1 + (-(l.d-k.d))*x at ht
      rw [neg_mul,sub_mul] at ht
      have hk : l.at x ≤ k.at x := by unfold Line.at; omega
      simp [value,max_eq_right hk]

end ExpandedPlateauIntegral6970

end Merged_Z6970PlateauIntegral

-- merged module Z6970PlateauLines
section Merged_Z6970PlateauLines

set_option Elab.async false
set_option autoImplicit false

namespace ExpandedPlateauSum6970
open KoalaPiecewiseTriangle (Line)
open KoalaLinearWindow (Span)
open ExpandedPlateauIntegral6970 (receipt)

def lines (c f r : ℤ) : Line × List Line :=
  let w := 1679-2*c-3*f
  let u := 500-f
  let base := 1321+2*r+c+f-w
  (⟨base-r-min c u,3⟩, [⟨base-(w+c)/2,6⟩, ⟨base-(2*w-r+u)/3,7⟩,
    ⟨base-w+r,8⟩, ⟨base-w+r-u,9⟩, ⟨base-2*w+2*r,12⟩])

def spanLength (c f r : ℕ) : ℕ := (1682 - (r+2*c+3*f))/3

def strip (f c r : ℕ) : ℤ :=
  let n := spanLength c f r
  if n = 0 then 0 else
    let l := lines c f r
    receipt (⟨0,n⟩ : Span) l.1 l.2

def sumN (k : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | m+1 => sumN k m + k m

theorem sumN_eq (k : ℕ → ℤ) (n : ℕ) : sumN k n = ∑ i ∈ Finset.range n, k i := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => rw [sumN,Finset.sum_range_succ,ih]

def column (f c : ℕ) : ℤ := strip f c 0 + strip f c 1 + strip f c 2
def row (f : ℕ) : ℤ := sumN (column f) ((1681-3*f)/2)
def chunk (f len : ℕ) : ℤ := sumN (fun i => row (f+i)) len

theorem chunk_add (f a b : ℕ) : chunk f (a+b) = chunk f a + chunk (f+a) b := by
  simp only [chunk,sumN_eq,Finset.sum_range_add,Nat.add_assoc]

end ExpandedPlateauSum6970

end Merged_Z6970PlateauLines

-- merged module Z6970PlateauGain
section Merged_Z6970PlateauGain

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3500000

namespace ExpandedPlateauSum6970
open ExpandedPivotOpt6970 (Triple)
open KoalaPiecewiseTriangle (Line)

private theorem nat_from_lower {a b : ℕ} (h : ∀ n, n ≤ a ↔ n ≤ b) : a=b :=
  le_antisymm ((h a).mp le_rfl) ((h b).mpr le_rfl)

private theorem gain_closed (w k p q : ℕ) :
    let u := min k (min ((p-w)/2) ((q-w)/3))
    min (w+u) (min (p-u) (q-2*u)) =
      min (w+k) (min p (min q (min ((w+p)/2) ((2*w+q)/3)))) := by
  dsimp only
  apply nat_from_lower
  intro n
  let u := min k (min ((p-w)/2) ((q-w)/3))
  change n ≤ min (w+u) (min (p-u) (q-2*u)) ↔ _
  simp only [le_min_iff]
  have hcup : u ≤ k := min_le_left _ _
  have hp0 : u ≤ (p-w)/2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hq0 : u ≤ (q-w)/3 := le_trans (min_le_right _ _) (min_le_right _ _)
  by_cases hp : p < w
  · have hz : u=0 := by omega
    rw [hz]
    omega
  by_cases hq : q < w
  · have hz : u=0 := by omega
    rw [hz]
    omega
  constructor
  · rintro ⟨ha,hb,hc⟩
    omega
  · rintro ⟨hk,hp',hq',hpq,hqq⟩
    have hcap : n-w ≤ u := by
      apply le_min (by omega) (le_min (by omega) (by omega))
    omega

theorem contact_gain (p : Triple) :
    p.contact = p.c+2*p.f+p.room +
      min (p.room + min (min (p.b/3) p.room) (500-p.f))
        (min (p.b+p.c) (min (p.b+(500-p.f))
          (min ((p.room+(p.b+p.c))/2) ((2*p.room+(p.b+(500-p.f)))/3)))) := by
  rw [ExpandedPivotOpt6970.contact_eq_gain]
  exact congrArg (fun z : ℕ => p.c+2*p.f+p.room+z)
    (gain_closed p.room p.fourthCap (p.b+p.c) (p.b+(500-p.f)))

private theorem amin (a b c : ℕ) : a+min b c = min (a+b) (a+c) := by omega
private theorem dmin (a : ℤ) (b c : ℕ) : a-((min b c : ℕ):ℤ) = max (a-b) (a-c) := by omega

theorem exact_argument (c f r x : ℕ) (hr : r < 3) (hf : f ≤ 500)
    (hi : 3*x+r+2*c+3*f ≤ 1679) :
    let p : Triple := ⟨3*x+r,c,f⟩
    let L := lines c f r
    3000+(p.index : ℤ)-(p.contact : ℤ)-1679 = ExpandedPlateauIntegral6970.value (L.1.at x) x L.2 := by
  let p : Triple := ⟨3*x+r,c,f⟩
  let a : ℤ := 1321+(p.index:ℤ)-((p.c+2*p.f+p.room:ℕ):ℤ)
  let w : ℤ := 1679-2*(c:ℤ)-3*(f:ℤ)
  let u : ℤ := 500-(f:ℤ)
  let z : ℤ := 1321+2*(r:ℤ)+c+f-w
  let b := p.b
  let v := p.room
  let C := 500-f
  let pr := fun n : ℕ => a-(n:ℤ)
  let A := pr (v+b/3)
  let B := pr (v+v)
  let D := pr (v+C)
  let E := pr (b+c)
  let F := pr (b+C)
  let G := pr ((v+(b+c))/2)
  let H := pr ((2*v+(b+C))/3)
  change 3000+(p.index:ℤ)-(p.contact:ℤ)-1679 = _
  have form : 3000+(p.index:ℤ)-(p.contact:ℤ)-1679 =
      max (max (max (max (max (max E F) G) H) A) D) B := by
    rw [contact_gain]
    push_cast only [Nat.cast_add]
    have h (t : ℕ) : 3000+(p.index:ℤ)-
        (((p.c:ℤ)+((2*p.f:ℕ):ℤ))+(p.room:ℤ)+(t:ℤ))-1679 = pr t := by
      dsimp [pr,a]
      push_cast
      ring
    rw [h]
    dsimp only [A,B,D,E,F,G,H,pr,b,v,C]
    simp only [amin,dmin]
    simp only [show p.c = c from rfl, show p.f = f from rfl]
    ac_rfl
  have cg : (p.room:ℤ) = w-(3*x+r:ℕ) := by dsimp [p,w,Triple.room,Triple.index];omega
  have ci : (p.index:ℤ) = 3*(x:ℤ)+r+2*c+3*f := by simp [p,Triple.index]
  have hA : A = z-w+r+8*(x:ℤ) := by dsimp [A,pr,a,z,b,v,w,p,Triple.room,Triple.index]; omega
  have hB : B = z-2*w+2*r+12*(x:ℤ) := by dsimp [B,pr,a,z,v,w,p,Triple.room,Triple.index]; omega
  have hD : D = z-w+r-u+9*(x:ℤ) := by dsimp [D,pr,a,z,b,v,u,w,p,C,Triple.room,Triple.index]; omega
  have hEF : max E F = z-r-min (c:ℤ) u+3*(x:ℤ) := by
    dsimp [E,F,pr,a,z,b,v,u,w,p,C,Triple.room,Triple.index]
    omega
  have hG : G = z-(w+c)/2+6*(x:ℤ) := by dsimp [G,pr,a,z,b,v,w,p,Triple.room,Triple.index]; omega
  have hH : H = z-(2*w-r+u)/3+7*(x:ℤ) := by dsimp [H,pr,a,z,b,v,w,u,C,p,Triple.room,Triple.index]; omega
  rw [form,hEF,hG,hH,hA,hD,hB]
  rfl

end ExpandedPlateauSum6970

end Merged_Z6970PlateauGain

-- merged module Z6970PlateauBridge
section Merged_Z6970PlateauBridge

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace ExpandedPlateauSum6970
open ExpandedPivotOpt6970 (Column Triple columnPoint)
open ExpandedTaper6970 (triangle)
open ExpandedPlateauIntegral6970 (value delta receipt_eq)
open KoalaLinearWindow (Span)
open Finset
open scoped BigOperators

private def splitIndex : Fin 3 × Fin 560 ≃ Fin 1680 where
  toFun q := ⟨3*q.2.val+q.1.val,by have := q.1.isLt; have := q.2.isLt; omega⟩
  invFun b := ⟨⟨b.val%3,by omega⟩,⟨b.val/3,by have := b.isLt; omega⟩⟩
  left_inv q := by
    obtain ⟨r,t⟩ := q
    apply Prod.ext <;> apply Fin.ext <;> dsimp <;> have := r.isLt <;> omega
  right_inv b := by apply Fin.ext; dsimp; omega

private theorem span_ok (c f r x : ℕ) :
    x < spanLength c f r ↔ 3*x+r+2*c+3*f ≤ 1679 := by
  unfold spanLength
  omega

private theorem cut_sum (n cap : ℕ) (g : ℕ → ℤ) (hn : n ≤ cap) :
    (∑ x : Fin cap, if x.val < n then g x.val else 0) = ∑ x ∈ range n, g x := by
  rw [Fin.sum_univ_eq_sum_range (fun x => if x < n then g x else 0)]
  have hcut : (range cap).filter (fun i => i < n) = range n := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [← sum_filter, hcut]

private theorem residue_eq (f : Fin 501) (c : Fin 840) (r : Fin 3) :
    (∑ x : Fin 560, triangle (f,c,splitIndex (r,x))) = strip f.val c.val r.val := by
  let n := spanLength c.val f.val r.val
  let L := lines c.val f.val r.val
  let g (x : ℕ) := delta (value (L.1.at x) x L.2)
  have hn : n ≤ 560 := by dsimp [n,spanLength]; omega
  have atx (x : Fin 560) : triangle (f,c,splitIndex (r,x)) =
      if x.val < n then g x.val else 0 := by
    have hidx : (columnPoint (f,c,splitIndex (r,x))).index = 3*x.val+r.val+2*c.val+3*f.val := rfl
    by_cases h : x.val < n
    · have bound := (span_ok c.val f.val r.val x.val).mp h
      have fee := exact_argument c.val f.val r.val x.val r.isLt (by have := f.isLt;omega) bound
      let P : Triple := columnPoint (f,c,splitIndex (r,x))
      change 3000+(P.index : ℤ)-(P.contact : ℤ)-1679 = _ at fee
      rw [if_pos h]
      unfold triangle
      dsimp only
      rw [if_pos (hidx.trans_le bound)]
      change Low48PrimaryPivot.twiceTri (3000+(P.index:ℤ)-(P.contact:ℤ)-1679) -
        Low48PrimaryPivot.twiceTri (3000+(P.index:ℤ)-(P.contact:ℤ)-3514) = _
      have he : 3000+(P.index:ℤ)-(P.contact:ℤ)-3514 =
          (3000+(P.index:ℤ)-(P.contact:ℤ)-1679)-1835 := by ring
      rw [he,fee]
      rfl
    · have high : ¬ (columnPoint (f,c,splitIndex (r,x))).index ≤ 1679 := by
        rw [hidx,←span_ok]
        exact h
      simp [triangle,high,h]
  rw [sum_congr rfl (fun x _ => atx x), cut_sum n 560 g hn]
  unfold strip
  by_cases hz : n = 0
  · simp only [show spanLength c.val f.val r.val = 0 from hz,ite_true]
    simp [hz]
  · rw [if_neg hz,receipt_eq,Span.sum_eq_range]
    simp [n,L,g,Span.size]

private theorem inner_eq (f : Fin 501) (c : Fin 840) :
    (∑ b : Fin 1680, triangle (f,c,b)) = column f.val c.val := by
  rw [←splitIndex.sum_comp (fun b => triangle (f,c,b)),Fintype.sum_prod_type]
  simp_rw [residue_eq]
  simp [Fin.sum_univ_succ,column,add_assoc]

theorem global_sum : (∑ q : Column, triangle q) = chunk 0 501 := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type,inner_eq]
  have outer (f : Fin 501) : (∑ c : Fin 840, column f.val c.val) = row f.val := by
    let n := (1681-3*f.val)/2
    have hn : n ≤ 840 := by dsimp [n]; omega
    have elem (c : Fin 840) : column f.val c.val = if c.val < n then column f.val c.val else 0 := by
      split
      · rfl
      · rename_i h
        have zero (r : ℕ) : spanLength c.val f.val r = 0 := by
          dsimp [n] at h
          unfold spanLength
          omega
        simp [column,strip,zero]
    rw [sum_congr rfl (fun c _ => elem c),cut_sum n 840 (column f.val) hn]
    exact (sumN_eq (column f.val) n).symm
  simp_rw [outer]
  rw [Fin.sum_univ_eq_sum_range (fun x => row x)]
  simp [chunk,sumN_eq]

end ExpandedPlateauSum6970

end Merged_Z6970PlateauBridge

-- merged module Z6970PlateauChunk
section Merged_Z6970PlateauChunk

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem chunk_one (f : ℕ) : chunk f 1 = row f := by simp [chunk,sumN]

theorem join_chunk {f a b : ℕ} {u v : ℤ} (left : chunk f a = u) (right : chunk (f+a) b = v) :
    chunk f (a+b) = u+v := by rw [chunk_add,left,right]

end ExpandedPlateauSum6970

end Merged_Z6970PlateauChunk

-- merged module Z6970PlateauColumnChunk
section Merged_Z6970PlateauColumnChunk
set_option Elab.async false
set_option autoImplicit false

namespace ExpandedPlateauSum6970

def columnChunk (f start len : ℕ) : ℤ := sumN (fun i => column f (start+i)) len


theorem one_from_columns (f : ℕ) : chunk f 1 = columnChunk f 0 ((1681-3*f)/2) := by
  rw [chunk_one]
  simp [row,columnChunk]

end ExpandedPlateauSum6970

end Merged_Z6970PlateauColumnChunk

-- merged module Z6970PlateauEnvelope
section Merged_Z6970PlateauEnvelope

set_option Elab.async false
set_option autoImplicit false

namespace ExpandedPlateauEnvelope6970
open KoalaPiecewiseTriangle (Line)
open KoalaLinearWindow (Span)
open ExpandedPlateauIntegral6970 (poly clipped bill delta)
open ExpandedPlateauSum6970 (sumN spanLength lines)

def cross (l k : Line) : ℤ := -((k.a-l.a)/(k.d-l.d))

def switchAt (bound : ℤ) (l : Line) : List Line → ℤ
  | [] => bound
  | k :: ks => min (cross l k) (switchAt bound l ks)

def clippedFast (lo hi : ℤ) (l : Line) : ℤ :=
  let start := max lo (-(l.a/l.d))
  if hi ≤ start then 0 else poly (l.a + l.d*start) l.d (hi-start).toNat / 6

def billFast (lo hi : ℤ) (l : Line) : ℤ :=
  if hi ≤ lo then 0 else
    clippedFast lo hi l - clippedFast lo hi ⟨l.a-1835,l.d⟩

def integrate (lo hi : ℤ) (l : Line) : List Line → ℤ
  | [] => billFast lo hi l
  | k :: ks =>
    if hi ≤ lo then 0 else
      let t := switchAt hi l (k :: ks)
      billFast lo t l + integrate (max lo t) hi k ks

def strip (f c r : ℕ) : ℤ :=
  let n := spanLength c f r
  if n = 0 then 0 else
    let l := lines c f r
    integrate 0 n l.1 l.2

def column (f c : ℕ) : ℤ := strip f c 0 + strip f c 1 + strip f c 2

def columns (f start len : ℕ) : ℤ := sumN (fun i => column f (start+i)) len

end ExpandedPlateauEnvelope6970

end Merged_Z6970PlateauEnvelope

-- merged module Z6970PlateauNatural
section Merged_Z6970PlateauNatural
set_option Elab.async false

set_option autoImplicit false
namespace ExpandedPlateauNatural6970

structure Ray where
  base : ℕ
  slope : ℕ

def ceiling (n d : ℕ) : ℕ := (n + (d - 1)) / d

def stop (hi : ℕ) (l : Ray) : List Ray → ℕ
  | [] => hi
  | k :: ks => min (ceiling (l.base-k.base) (k.slope-l.slope)) (stop hi l ks)

def polynomial (a d n : ℕ) : ℕ :=
  6*n*a*(a+1) + 3*d*(2*a+1)*n*(n-1) + d*d*n*(n-1)*(2*n-1)

def clipped (offset lo hi : ℕ) (l : Ray) : ℕ :=
  let start := max lo (ceiling (offset-l.base) l.slope)
  if hi ≤ start then 0 else
    polynomial (l.base+l.slope*start-offset) l.slope (hi-start) / 6

def bill (lo hi : ℕ) (l : Ray) : ℕ :=
  if hi ≤ lo then 0 else clipped 10000 lo hi l - clipped 11835 lo hi l

def integrate (lo hi : ℕ) (l : Ray) : List Ray → ℕ
  | [] => bill lo hi l
  | k :: ks => if hi ≤ lo then 0 else
      let t := stop hi l (k::ks)
      bill lo t l + integrate (max lo t) hi k ks

def strip (f c r : ℕ) : ℕ :=
  let n := ExpandedPlateauSum6970.spanLength c f r
  if n = 0 then 0 else
    let w := 1679-2*c-3*f
    let u := 500-f
    let base := 11321+2*r+c+f-w
    integrate 0 n ⟨base-r-min c u,3⟩ [⟨base-(w+c)/2,6⟩, ⟨base-(2*w+u-r)/3,7⟩,
      ⟨base+r-w,8⟩, ⟨base+r-w-u,9⟩, ⟨base+2*r-2*w,12⟩]

def column (f c : ℕ) : ℕ := strip f c 0 + strip f c 1 + strip f c 2

def columns (f start : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => columns f start n + column f (start+n)

end ExpandedPlateauNatural6970

end Merged_Z6970PlateauNatural

-- merged module Z6970PlateauEnvelopeFacts
section Merged_Z6970PlateauEnvelopeFacts

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ExpandedPlateauEnvelope6970
open KoalaPiecewiseTriangle (Line)
open KoalaLinearWindow (Span)
open ExpandedPlateauIntegral6970 (poly clipped bill delta value)
open Finset
open scoped BigOperators

theorem crosses (l k : Line) (x : ℤ) (h : l.d < k.d) :
    cross l k ≤ x ↔ l.at x ≤ k.at x := by
  unfold cross
  rw [neg_le, Int.le_ediv_iff_mul_le (show 0 < k.d-l.d by omega), neg_mul,
    mul_sub, mul_comm x k.d, mul_comm x l.d]
  unfold Line.at
  omega

theorem switch_le (hi : ℤ) (l : Line) (ls : List Line) : switchAt hi l ls ≤ hi := by
  induction ls with
  | nil => exact le_rfl
  | cons k ks ih => exact (min_le_right _ _).trans ih

theorem switch_iff (hi x : ℤ) (l : Line) (ls : List Line)
    (hd : ∀ k ∈ ls, l.d < k.d) :
    switchAt hi l ls ≤ x ↔ hi ≤ x ∨ ∃ k ∈ ls, l.at x ≤ k.at x := by
  induction ls with
  | nil => simp [switchAt]
  | cons k ks ih =>
    have h := ih (fun t ht => hd t (List.mem_cons_of_mem _ ht))
    rw [switchAt, min_le_iff, crosses _ _ _ (hd k (by simp)), h]
    constructor
    · rintro (hk | hb | ⟨a,ha,ht⟩)
      · exact Or.inr ⟨k,by simp,hk⟩
      · exact Or.inl hb
      · exact Or.inr ⟨a,List.mem_cons_of_mem _ ha,ht⟩
    · rintro (hb | ⟨a,ha,ht⟩)
      · exact Or.inr (Or.inl hb)
      · rcases List.mem_cons.mp ha with rfl | ha
        · exact Or.inl ht
        · exact Or.inr (Or.inr ⟨a,ha,ht⟩)

def top (x : ℤ) (l : Line) : List Line → ℤ
  | [] => l.at x
  | k :: ks => max (l.at x) (top x k ks)

theorem value_top (v x : ℤ) (l : Line) (ls : List Line) :
    value v x (l :: ls) = max v (top x l ls) := by
  induction ls generalizing v l with
  | nil => rfl
  | cons k ks ih =>
    change value (max v (l.at x)) x (k :: ks) = max v (max (l.at x) (top x k ks))
    rw [ih, max_assoc]

theorem top_le (x v : ℤ) (l : Line) (ls : List Line)
    (h : ∀ a ∈ l :: ls, a.at x ≤ v) : top x l ls ≤ v := by
  induction ls generalizing l with
  | nil => exact h l (by simp)
  | cons k ks ih =>
    exact max_le (h l (by simp)) (ih k (fun a ha => h a (List.mem_cons_of_mem _ ha)))

theorem le_top (x : ℤ) (l a : Line) (ls : List Line) (ha : a ∈ l :: ls) :
    a.at x ≤ top x l ls := by
  induction ls generalizing l with
  | nil => simp only [List.mem_singleton] at ha; subst a; exact le_rfl
  | cons k ks ih =>
    rcases List.mem_cons.mp ha with h | h
    · subst a; exact le_max_left _ _
    · exact (ih k h).trans (le_max_right _ _)

theorem clipped_fast_eq (lo hi : ℤ) (l : Line) (hd : 0 < l.d) :
    clippedFast lo hi l = clipped (⟨lo,hi⟩ : Span) l := by
  simp only [clippedFast,clipped,Span.keep,if_pos hd,Span.size,Line.at]
  split
  · rename_i h
    have hz : (hi - max lo (-(l.a/l.d))).toNat = 0 := Int.toNat_of_nonpos (by omega)
    simp [hz,poly]
  · rfl

theorem bill_sum (lo hi : ℤ) (l : Line) (hd : 0 < l.d) :
    billFast lo hi l = ∑ x ∈ (⟨lo,hi⟩ : Span).finset, delta (l.at x) := by
  unfold billFast
  split
  · rename_i h
    simp [Span.finset,Ico_eq_empty_of_le h]
  · rw [clipped_fast_eq lo hi l hd, clipped_fast_eq lo hi (⟨l.a-1835,l.d⟩ : Line) hd]
    exact ExpandedPlateauIntegral6970.bill_eq _ _

theorem cut_sum (lo hi t : ℤ) (g : ℤ → ℤ) (h : t ≤ hi) :
    (∑ x ∈ (⟨lo,hi⟩ : Span).finset, g x) =
      (∑ x ∈ (⟨lo,t⟩ : Span).finset, g x) +
      ∑ x ∈ (⟨max lo t,hi⟩ : Span).finset, g x := by
  have hu : Ico lo t ∪ Ico (max lo t) hi = Ico lo hi := by
    ext x
    simp only [mem_union,mem_Ico,max_le_iff]
    omega
  have hd : Disjoint (Ico lo t) (Ico (max lo t) hi) := by
    apply disjoint_left.mpr
    intro x hx hy
    simp only [mem_Ico,max_le_iff] at hx hy
    omega
  unfold Span.finset
  rw [← hu, sum_union hd]

end ExpandedPlateauEnvelope6970

end Merged_Z6970PlateauEnvelopeFacts

-- merged module Z6970PlateauEnvelopeSound
section Merged_Z6970PlateauEnvelopeSound

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace ExpandedPlateauEnvelope6970
open KoalaPiecewiseTriangle (Line)
open KoalaLinearWindow (Span)
open ExpandedPlateauIntegral6970 (delta value receipt_eq)
open ExpandedPlateauSum6970 (lines sumN spanLength)
open Finset
open scoped BigOperators

theorem integrate_sum (lo hi : ℤ) (l : Line) (ls : List Line)
    (pos : ∀ k ∈ l::ls, 0 < k.d) (ord : (l::ls).Pairwise (fun a b => a.d < b.d)) :
    integrate lo hi l ls = ∑ x ∈ (⟨lo,hi⟩ : Span).finset, delta (top x l ls) := by
  induction ls generalizing lo hi l with
  | nil => exact bill_sum lo hi l (pos l (by simp))
  | cons k ks ih =>
    by_cases empty : hi ≤ lo
    · simp [integrate,empty,Span.finset,Ico_eq_empty_of_le empty]
    let t := switchAt hi l (k::ks)
    obtain ⟨higher,sorted⟩ := List.pairwise_cons.mp ord
    have boundary (x : ℤ) := switch_iff hi x l (k::ks) higher
    have left (x : ℤ) (hx : x ∈ (⟨lo,t⟩ : Span).finset) :
        top x l (k::ks) = l.at x := by
      apply max_eq_left
      apply top_le
      intro a ha
      by_contra! h
      have passed : t ≤ x := (boundary x).mpr (Or.inr ⟨a,ha,h.le⟩)
      have before : x < t := (mem_Ico.mp hx).2
      exact (not_lt_of_ge passed) before
    have right (x : ℤ) (hx : x ∈ (⟨max lo t,hi⟩ : Span).finset) :
        top x l (k::ks) = top x k ks := by
      apply max_eq_right
      obtain ⟨lb,ub⟩ := mem_Ico.mp hx
      obtain h | ⟨a,ha,ht⟩ := (boundary x).mp ((le_max_right lo t).trans lb)
      · exact False.elim ((not_lt_of_ge h) (show x < hi from ub))
      · exact ht.trans (le_top x k a ks ha)
    simp only [integrate,if_neg empty]
    change billFast lo t l + integrate (max lo t) hi k ks = _
    rw [bill_sum lo t l (pos l (by simp)),
      ih (max lo t) hi k (fun a ha => pos a (List.mem_cons_of_mem _ ha)) sorted,
      cut_sum lo hi t (fun x => delta (top x l (k::ks))) (switch_le hi l (k::ks))]
    congr 1
    · exact sum_congr rfl (fun x hx => congrArg delta (left x hx).symm)
    · exact sum_congr rfl (fun x hx => congrArg delta (right x hx).symm)

theorem equivalent_strip (f c r : ℕ) : strip f c r = ExpandedPlateauSum6970.strip f c r := by
  by_cases h : spanLength c f r = 0
  · simp [strip,ExpandedPlateauSum6970.strip,h]
  · simp only [strip,ExpandedPlateauSum6970.strip,h,ite_false]
    let ls := lines (c:ℤ) (f:ℤ) (r:ℤ)
    have pos : ∀ k ∈ ls.1::ls.2, 0 < k.d := by
      simp [ls,lines]
    have ord : (ls.1::ls.2).Pairwise (fun a b => a.d < b.d) := by
      simp [ls,lines]
    change integrate 0 _ ls.1 ls.2 = ExpandedPlateauIntegral6970.receipt _ ls.1 ls.2
    rw [integrate_sum _ _ _ _ pos ord, receipt_eq]
    apply sum_congr rfl
    intro x _
    congr 1
    cases ht : ls.2 with
    | nil => rfl
    | cons k ks => exact (value_top (ls.1.at x) x k ks).symm

theorem equivalent_columns (f start len : ℕ) :
    ExpandedPlateauSum6970.columnChunk f start len = columns f start len := by
  unfold ExpandedPlateauSum6970.columnChunk columns
  congr 1
  funext i
  simp only [column,ExpandedPlateauSum6970.column,equivalent_strip]

end ExpandedPlateauEnvelope6970

end Merged_Z6970PlateauEnvelopeSound

-- merged module Z6970PlateauNaturalModel
section Merged_Z6970PlateauNaturalModel
set_option Elab.async false

set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace ExpandedPlateauNatural6970
open KoalaPiecewiseTriangle (Line)

def toLine (l : Ray) : Line := ⟨(l.base:ℤ)-10000, l.slope⟩

def rays (f c r : ℕ) : Ray × List Ray :=
  let w := 1679-2*c-3*f
  let u := 500-f
  let base := 11321+2*r+c+f-w
  (⟨base-r-min c u,3⟩, [⟨base-(w+c)/2,6⟩, ⟨base-(2*w+u-r)/3,7⟩,
      ⟨base+r-w,8⟩, ⟨base+r-w-u,9⟩, ⟨base+2*r-2*w,12⟩])

theorem mapped_rays (f c r : ℕ) (hf : f ≤ 500) (hr : r ≤ 2)
    (h : ExpandedPlateauSum6970.spanLength c f r ≠ 0) :
    (toLine (rays f c r).1, (rays f c r).2.map toLine) =
      ExpandedPlateauSum6970.lines (c:ℤ) (f:ℤ) (r:ℤ) := by
  have hc : r+2*c+3*f ≤ 1679 := by unfold ExpandedPlateauSum6970.spanLength at h; omega
  simp only [rays, toLine, ExpandedPlateauSum6970.lines, List.map_cons, List.map_nil,
    Prod.mk.injEq, List.cons.injEq, Line.mk.injEq, Nat.cast_ofNat, and_true]
  repeat' constructor
  all_goals omega

theorem natural_integral
    (hb : ∀ (a b : ℕ) (k : Ray), 0 < k.slope → (bill a b k : ℤ) = ExpandedPlateauEnvelope6970.billFast a b (toLine k))
    (hs : ∀ (h : ℕ) (l : Ray) (ks : List Ray), (∀ k ∈ ks, l.slope < k.slope) → stop h l ks = (ExpandedPlateauEnvelope6970.switchAt (h:ℤ) (toLine l) (ks.map toLine)).toNat)
    (lo hi : ℕ) (l : Ray) (ls : List Ray) (pos : ∀ k ∈ l :: ls, 0 < k.slope)
    (ord : (l::ls).Pairwise (fun a b => a.slope < b.slope)) :
    (integrate lo hi l ls : ℤ) = ExpandedPlateauEnvelope6970.integrate lo hi (toLine l) (ls.map toLine) := by
  induction ls generalizing lo hi l with
  | nil => exact hb lo hi l (pos l (by simp))
  | cons k ks ih =>
    by_cases empty : hi ≤ lo
    · have h : (hi:ℤ) ≤ lo := by exact_mod_cast empty
      simp [integrate, ExpandedPlateauEnvelope6970.integrate, empty, h]
    · have h : ¬(hi:ℤ) ≤ lo := by exact_mod_cast empty
      have left := pos l (by simp)
      have right : ∀ j ∈ k::ks, 0 < j.slope := fun j hj => pos j (List.mem_cons_of_mem _ hj)
      obtain ⟨higher,sorted⟩ := List.pairwise_cons.mp ord
      let t := ExpandedPlateauEnvelope6970.switchAt (hi:ℤ) (toLine l) ((k::ks).map toLine)
      have ht : stop hi l (k::ks) = t.toNat := hs hi l (k::ks) higher
      have hm : ((max lo t.toNat : ℕ) : ℤ) = max (lo:ℤ) t := by omega
      simp only [integrate, if_neg empty, Nat.cast_add, List.map_cons, ExpandedPlateauEnvelope6970.integrate, if_neg h]
      rw [ht, hb lo t.toNat l left, ih (max lo t.toNat) hi k right sorted, hm]
      suffices same : ExpandedPlateauEnvelope6970.billFast (lo:ℤ) (t.toNat:ℤ) (toLine l) = ExpandedPlateauEnvelope6970.billFast (lo:ℤ) t (toLine l) from
        congrArg (fun z : ℤ => z + ExpandedPlateauEnvelope6970.integrate (max (lo:ℤ) t) hi (toLine k) (ks.map toLine)) same
      by_cases ht0 : 0 ≤ t
      · rw [Int.toNat_of_nonneg ht0]
      · have ht1 : t ≤ lo := by omega
        have ht2 : ((t.toNat:ℕ):ℤ) ≤ lo := by omega
        simp [ExpandedPlateauEnvelope6970.billFast,ht1,ht2]

end ExpandedPlateauNatural6970

end Merged_Z6970PlateauNaturalModel

-- merged module Z6970PlateauNaturalBill
section Merged_Z6970PlateauNaturalBill

set_option Elab.async false
set_option autoImplicit false

namespace ExpandedPlateauNatural6970

open KoalaPiecewiseTriangle (Line)
open ExpandedPlateauEnvelope6970 (clippedFast billFast clipped_fast_eq)

private theorem ceiling_cast (offset base d : ℕ) (hd : 0 < d) :
    (ceiling (offset - base) d : ℤ) = max 0 (-(((base : ℤ) - offset) / d)) := by
  have pos : (0 : ℤ) < d := by exact_mod_cast hd
  by_cases h : base ≤ offset
  · have hb : (base : ℤ) ≤ offset := by exact_mod_cast h
    have nonneg : 0 ≤ -(((base : ℤ) - offset) / d) := by
      have q : ((base : ℤ) - offset) / d < 1 :=
        (Int.ediv_lt_iff_lt_mul pos).mpr (by simp; omega)
      omega
    rw [max_eq_right nonneg]
    have cast : (ceiling (offset - base) d : ℤ) =
        ((offset : ℤ) - base + ((d : ℤ) - 1)) / d := by
      simp only [ceiling, Int.natCast_ediv, Nat.cast_add, Nat.cast_sub h,
        Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one]
    rw [cast]
    apply le_antisymm
    · rw [Int.ediv_le_iff_le_mul pos]
      have q := Int.ediv_mul_le ((base : ℤ) - offset) (by omega : (d : ℤ) ≠ 0)
      rw [neg_mul]
      omega
    · apply Int.le_of_lt_add_one
      rw [Int.lt_add_one_iff, neg_le, Int.le_ediv_iff_mul_le pos]
      have q := (Int.ediv_le_iff_le_mul pos).mp
        (le_rfl : ((offset : ℤ) - base + ((d : ℤ) - 1)) / d ≤ _)
      rw [neg_mul]
      omega
  · have hb : (offset : ℤ) ≤ base := by exact_mod_cast (Nat.le_of_not_ge h)
    have gn : 0 ≤ ((base : ℤ) - offset) / d := Int.ediv_nonneg (by omega) (by omega)
    rw [max_eq_left (by omega), Nat.sub_eq_zero_of_le (Nat.le_of_not_ge h)]
    have zero : ceiling 0 d = 0 := by
      simpa only [ceiling, Nat.zero_add] using Nat.div_eq_of_lt (show d - 1 < d by omega)
    simp only [zero, Nat.cast_zero]

private theorem clipped_cast (offset lo hi : ℕ) (l : Ray) (hd : 0 < l.slope) :
    (clipped offset lo hi l : ℤ) =
      clippedFast lo hi (⟨(l.base : ℤ) - offset, (l.slope : ℤ)⟩ : Line) := by
  let start := max lo (ceiling (offset - l.base) l.slope)
  have start_cast : (start : ℤ) = max (lo : ℤ) (-(((l.base : ℤ) - offset) / l.slope)) := by
    change ((max lo (ceiling (offset - l.base) l.slope) : ℕ) : ℤ) = _
    rw [Nat.cast_max, ceiling_cast _ _ _ hd, ← max_assoc, max_eq_left (by omega : (0 : ℤ) ≤ lo)]
  have slope_pos : (0 : ℤ) < l.slope := by exact_mod_cast hd
  have start_pos : (offset : ℤ) ≤ l.base + (l.slope : ℤ) * start := by
    have cutoff : -(((l.base : ℤ) - offset) / l.slope) ≤ (start : ℤ) := by
      rw [start_cast]
      exact le_max_right _ _
    rw [neg_le, Int.le_ediv_iff_mul_le slope_pos, neg_mul] at cutoff
    rw [mul_comm (l.slope : ℤ)]
    omega
  simp only [clipped, clippedFast]
  rw [← start_cast]
  change (↑(if hi ≤ start then 0 else polynomial (l.base + l.slope * start - offset) l.slope (hi - start) / 6) : ℤ) =
    if (hi : ℤ) ≤ start then 0 else
      ExpandedPlateauIntegral6970.poly ((l.base : ℤ) - offset + l.slope * start) l.slope
        ((hi : ℤ) - start).toNat / 6
  by_cases h : hi ≤ start
  · have ht : (hi : ℤ) ≤ start := by exact_mod_cast h
    simp [h, ht]
  · have ht : ¬ (hi : ℤ) ≤ start := by exact_mod_cast h
    have hr : ((hi : ℤ) - start).toNat = hi - start := by
      rw [← Nat.cast_sub (show start ≤ hi by omega)]
      simp
    have ho : offset ≤ l.base + l.slope * start := by exact_mod_cast start_pos
    have h₁ : 1 ≤ hi - start := by omega
    have h₂ : 1 ≤ 2 * (hi - start) := by omega
    simp only [h, ht, ite_false, hr, Int.natCast_ediv, polynomial, ExpandedPlateauIntegral6970.poly]
    push_cast [Nat.cast_sub ho, Nat.cast_sub h₁, Nat.cast_sub h₂]
    congr 1
    ring

private theorem clipped_mono (lo hi : ℕ) (l : Ray) (hd : 0 < l.slope) :
    clipped 11835 lo hi l ≤ clipped 10000 lo hi l := by
  have hp : (0 : ℤ) < l.slope := by exact_mod_cast hd
  suffices h : (clipped 11835 lo hi l : ℤ) ≤ clipped 10000 lo hi l by exact_mod_cast h
  rw [clipped_cast _ _ _ _ hd, clipped_cast _ _ _ _ hd,
    clipped_fast_eq _ _ _ hp, clipped_fast_eq _ _ _ hp,
    ExpandedPlateauIntegral6970.clipped_eq, ExpandedPlateauIntegral6970.clipped_eq]
  apply Finset.sum_le_sum
  intro x _
  simp only [Low48PrimaryPivot.twiceTri, Line.at]
  have h : max (0 : ℤ) ((l.base : ℤ) - 11835 + l.slope * x) ≤
      max 0 ((l.base : ℤ) - 10000 + l.slope * x) := max_le_max le_rfl (by omega)
  exact mul_le_mul h (by omega) (by positivity) (le_max_left _ _)

theorem bill_eq (lo hi : ℕ) (l : Ray) (hd : 0 < l.slope) :
    (bill lo hi l : ℤ) = billFast lo hi (⟨(l.base : ℤ) - 10000, (l.slope : ℤ)⟩ : Line) := by
  by_cases h : hi ≤ lo
  · have ht : (hi : ℤ) ≤ lo := by exact_mod_cast h
    simp [bill, billFast, h, ht]
  · have ht : ¬ (hi : ℤ) ≤ lo := by exact_mod_cast h
    simp only [bill, billFast, h, ht, ite_false]
    rw [Nat.cast_sub (clipped_mono lo hi l hd), clipped_cast _ _ _ _ hd, clipped_cast _ _ _ _ hd]
    have off : (l.base : ℤ) - 11835 = (l.base : ℤ) - 10000 - 1835 := by ring
    simpa only [Nat.cast_ofNat, off]

end ExpandedPlateauNatural6970

end Merged_Z6970PlateauNaturalBill

-- merged module Z6970PlateauNaturalSwitch
section Merged_Z6970PlateauNaturalSwitch

set_option Elab.async false
set_option autoImplicit false

namespace ExpandedPlateauNatural6970

def signed (l : Ray) : KoalaPiecewiseTriangle.Line :=
  ⟨(l.base : ℤ) - 10000, (l.slope : ℤ)⟩

/-- Integer ceiling followed by truncation at zero equals the natural ceiling
of the truncated numerator. -/
theorem ceiling_eq (a b d : ℕ) (hd : 0 < d) :
    ceiling (a - b) d = (-(((b : ℤ) - a) / (d : ℤ))).toNat := by
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  by_cases hab : a ≤ b
  · have hn : (0 : ℤ) ≤ (b : ℤ) - a := by omega
    have hq := Int.ediv_nonneg hn hd'.le
    rw [Int.toNat_of_nonpos (neg_nonpos.mpr hq)]
    simp only [ceiling, Nat.sub_eq_zero_of_le hab, zero_add]
    exact Nat.div_eq_of_lt (by omega)
  · have ba : b ≤ a := by omega
    have one : 1 ≤ d := by omega
    let q : ℤ := ((b : ℤ) - a) / (d : ℤ)
    have bounds : q * (d : ℤ) ≤ (b : ℤ) - a ∧
        (b : ℤ) - a < q * (d : ℤ) + d :=
      (Int.ediv_eq_iff_of_pos hd').mp rfl
    have inv : (((a : ℤ) - b) + ((d : ℤ) - 1)) / (d : ℤ) = -q := by
      apply (Int.ediv_eq_iff_of_pos hd').mpr
      rw [neg_mul]
      omega
    have cast : (ceiling (a - b) d : ℤ) = -q := by
      unfold ceiling
      rw [Int.natCast_ediv, Nat.cast_add, Nat.cast_sub ba, Nat.cast_sub one, Nat.cast_one]
      exact inv
    simpa only [Int.toNat_natCast] using congrArg Int.toNat cast

private theorem cross_eq (l k : Ray) (ord : l.slope < k.slope) :
    ceiling (l.base - k.base) (k.slope - l.slope) =
      (ExpandedPlateauEnvelope6970.cross (signed l) (signed k)).toNat := by
  have base : ((k.base : ℤ) - 10000) - ((l.base : ℤ) - 10000) = (k.base : ℤ) - l.base := by ring
  unfold ExpandedPlateauEnvelope6970.cross signed
  dsimp only
  rw [base, ← Nat.cast_sub ord.le]
  exact ceiling_eq l.base k.base _ (by omega)

private theorem min_toNat (a b : ℤ) :
    (min a b).toNat = min a.toNat b.toNat := by
  by_cases h : a ≤ b
  · rw [min_eq_left h, min_eq_left (Int.toNat_le_toNat h)]
  · have h' : b ≤ a := le_of_not_ge h
    rw [min_eq_right h', min_eq_right (Int.toNat_le_toNat h')]

theorem stop_eq (hi : ℕ) (l : Ray) (ls : List Ray)
    (ord : ∀ k ∈ ls, l.slope < k.slope) :
    stop hi l ls =
      (ExpandedPlateauEnvelope6970.switchAt (hi : ℤ) (signed l) (ls.map signed)).toNat := by
  induction ls with
  | nil => simp [stop, ExpandedPlateauEnvelope6970.switchAt]
  | cons k ks ih =>
    have first := ord k List.mem_cons_self
    have later := ih (fun j hj => ord j (List.mem_cons_of_mem k hj))
    simp only [stop, List.map_cons, ExpandedPlateauEnvelope6970.switchAt, min_toNat]
    rw [cross_eq l k first, later]

end ExpandedPlateauNatural6970

end Merged_Z6970PlateauNaturalSwitch

-- merged module Z6970PlateauNaturalSound
section Merged_Z6970PlateauNaturalSound
set_option Elab.async false

set_option autoImplicit false
namespace ExpandedPlateauNatural6970
open ExpandedPlateauSum6970 (spanLength)

theorem strip_eq (f c r : ℕ) (hf : f ≤ 500) (hr : r ≤ 2) :
    (strip f c r : ℤ) = ExpandedPlateauEnvelope6970.strip f c r := by
  by_cases empty : spanLength c f r = 0
  · simp [strip, ExpandedPlateauEnvelope6970.strip,empty]
  · simp only [strip, ExpandedPlateauEnvelope6970.strip, empty, ite_false]
    let pair := rays f c r
    change (integrate 0 (spanLength c f r) pair.1 pair.2 : ℤ) = _
    have mapped := mapped_rays f c r hf hr empty
    have m1 : toLine pair.1 = (ExpandedPlateauSum6970.lines (c:ℤ) f r).1 := congrArg Prod.fst mapped
    have m2 : pair.2.map toLine = (ExpandedPlateauSum6970.lines (c:ℤ) f r).2 := congrArg Prod.snd mapped
    rw [natural_integral bill_eq stop_eq 0 (spanLength c f r) pair.1 pair.2 (by simp [pair,rays]) (by simp [pair,rays]),m1,m2]
    rfl

theorem column_eq (f c : ℕ) (hf : f ≤ 500) :
    (column f c : ℤ) = ExpandedPlateauEnvelope6970.column f c := by
  simp only [column, ExpandedPlateauEnvelope6970.column, Nat.cast_add, strip_eq f c 0 hf (by decide),
    strip_eq f c 1 hf (by decide), strip_eq f c 2 hf (by decide)]

theorem total_eq (f start n : ℕ) (hf : f ≤ 500) :
    (columns f start n : ℤ) = ExpandedPlateauEnvelope6970.columns f start n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((columns f start n + column f (start+n) : ℕ) : ℤ) =
      ExpandedPlateauEnvelope6970.columns f start n + ExpandedPlateauEnvelope6970.column f (start+n)
    rw [Nat.cast_add, ih, column_eq f (start+n) hf]

theorem equivalent_columns (f start n : ℕ) (hf : f ≤ 500) :
    ExpandedPlateauSum6970.columnChunk f start n = (columns f start n : ℤ) :=
  (ExpandedPlateauEnvelope6970.equivalent_columns f start n).trans (total_eq f start n hf).symm

end ExpandedPlateauNatural6970

end Merged_Z6970PlateauNaturalSound

-- merged module Z6970PlateauNaturalRows
section Merged_Z6970PlateauNaturalRows
set_option Elab.async false

set_option autoImplicit false
namespace ExpandedPlateauNatural6970

theorem row_of_total (f v : ℕ) (hf : f ≤ 500)
    (h : columns f 0 ((1681-3*f)/2) = v) : ExpandedPlateauSum6970.chunk f 1 = (v:ℤ) :=
  (ExpandedPlateauSum6970.one_from_columns f).trans ((equivalent_columns f 0 _ hf).trans
    (congrArg (fun k : ℕ => (k:ℤ)) h))

end ExpandedPlateauNatural6970

end Merged_Z6970PlateauNaturalRows

-- merged module Z6970PlateauFastPath
section Merged_Z6970PlateauFastPath

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000

namespace ExpandedPlateauNatural6970

private theorem ceiling_le {a d x : ℕ} (hd : 0 < d) (h : a ≤ d*x) :
    ceiling a d ≤ x := by
  unfold ceiling
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul hd).mpr
  rw [Nat.succ_mul, Nat.mul_comm x d]
  omega

private def fastClip (offset lo hi : ℕ) (l : Ray) : ℕ :=
  let y := l.base + l.slope * lo
  if offset ≤ y then polynomial (y-offset) l.slope (hi-lo) / 6
  else clipped offset lo hi l

private theorem fastClip_eq (offset lo hi : ℕ) (l : Ray) (hd : 0 < l.slope) :
    fastClip offset lo hi l = clipped offset lo hi l := by
  by_cases good : offset ≤ l.base + l.slope * lo
  · simp only [fastClip, ite_eq_left good]
    have hc : ceiling (offset-l.base) l.slope ≤ lo :=
      ceiling_le hd (by omega)
    unfold clipped
    simp only [max_eq_left hc]
    by_cases hz : hi ≤ lo
    · simp [hz, Nat.sub_eq_zero_of_le hz, polynomial]
    · simp [hz]
  · simp only [fastClip, ite_eq_right good]

private def fastBill (lo hi : ℕ) (l : Ray) : ℕ :=
  if hi ≤ lo then 0 else fastClip 10000 lo hi l - fastClip 11835 lo hi l

private theorem fastBill_eq (lo hi : ℕ) (l : Ray) (hd : 0 < l.slope) :
    fastBill lo hi l = bill lo hi l := by
  simp only [fastBill, bill, fastClip_eq _ _ _ _ hd]

private def fastStop (lo hi : ℕ) (l : Ray) : List Ray → ℕ
  | [] => max lo hi
  | k :: ks =>
      if l.base + l.slope*lo ≤ k.base + k.slope*lo then lo
      else min (ceiling (l.base-k.base) (k.slope-l.slope)) (fastStop lo hi l ks)

private theorem fastStop_eq (lo hi : ℕ) (l : Ray) (ls : List Ray)
    (ord : ∀ k ∈ ls, l.slope < k.slope) :
    fastStop lo hi l ls = max lo (stop hi l ls) := by
  induction ls with
  | nil => rfl
  | cons k ks ih =>
    have hk := ord k (by simp)
    have hd : 0 < k.slope-l.slope := by omega
    specialize ih (fun a ha => ord a (List.mem_cons_of_mem _ ha))
    simp only [fastStop, stop]
    by_cases done : l.base + l.slope*lo ≤ k.base + k.slope*lo
    · rw [ite_eq_left done]
      have hcross : (l.base-k.base) ≤ (k.slope-l.slope)*lo := by
        rw [Nat.sub_mul]
        omega
      exact (max_eq_left ((min_le_left _ _).trans (ceiling_le hd hcross))).symm
    · rw [ite_eq_right done, ih]
      have hcross : lo < ceiling (l.base-k.base) (k.slope-l.slope) := by
        unfold ceiling
        have hdiff : (k.slope-l.slope)*lo < l.base-k.base := by
          have hmul := Nat.mul_le_mul_right lo (Nat.le_of_lt hk)
          rw [Nat.sub_mul]
          omega
        have next : (lo+1)*(k.slope-l.slope) ≤ l.base-k.base + (k.slope-l.slope-1) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm lo]
          omega
        exact (Nat.le_div_iff_mul_le hd).mpr next
      omega

def fastIntegrate (lo hi : ℕ) (l : Ray) : List Ray → ℕ
  | [] => fastBill lo hi l
  | k :: ks => if hi ≤ lo then 0 else
      let t := fastStop lo hi l (k::ks)
      fastBill lo t l + fastIntegrate t hi k ks

theorem fast_integrate_eq (lo hi : ℕ) (l : Ray) (ls : List Ray)
    (pos : ∀ k ∈ l::ls, 0 < k.slope)
    (ord : (l::ls).Pairwise (fun a b => a.slope < b.slope)) :
    fastIntegrate lo hi l ls = integrate lo hi l ls := by
  induction ls generalizing lo hi l with
  | nil => exact fastBill_eq _ _ _ (pos l (by simp))
  | cons k ks ih =>
    have hpos := pos l (by simp)
    obtain ⟨higher,sorted⟩ := List.pairwise_cons.mp ord
    simp only [fastIntegrate, integrate, fastStop_eq _ _ _ _ higher]
    split
    · rfl
    · rw [fastBill_eq _ _ l hpos, ih _ _ k (fun a ha => pos a (List.mem_cons_of_mem _ ha)) sorted]
      have same : bill lo (max lo (stop hi l (k::ks))) l = bill lo (stop hi l (k::ks)) l := by
        rcases le_total lo (stop hi l (k::ks)) with h|h
        · rw [max_eq_right h]
        · simp [max_eq_left h, bill, h]
      rw [same]

def fastStrip (f c r : ℕ) : ℕ :=
  let n := ExpandedPlateauSum6970.spanLength c f r
  if n = 0 then 0 else
    let pair := rays f c r
    fastIntegrate 0 n pair.1 pair.2

def fastColumn (f c : ℕ) : ℕ :=
  fastStrip f c 0 + fastStrip f c 1 + fastStrip f c 2

def fastColumns (f start : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => fastColumns f start n + fastColumn f (start+n)

theorem fast_strip_eq (f c r : ℕ) : fastStrip f c r = strip f c r := by
  by_cases h : ExpandedPlateauSum6970.spanLength c f r = 0
  · simp only [fastStrip, strip, ite_eq_left h]
  · simp only [fastStrip, strip, ite_eq_right h]
    exact fast_integrate_eq _ _ _ _ (by simp [rays]) (by simp [rays])

theorem fast_columns_eq (f start n : ℕ) : fastColumns f start n = columns f start n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [fastColumns, columns, ih, fastColumn, column, fast_strip_eq]

theorem row_of_fast_total (f v : ℕ) (hf : f ≤ 500)
    (h : fastColumns f 0 ((1681-3*f)/2) = v) : ExpandedPlateauSum6970.chunk f 1 = (v:ℤ) :=
  row_of_total f v hf ((fast_columns_eq f 0 _).symm.trans h)


/-! Kernel evaluator: the same computation as `fastColumns`, written with explicit `Nat`
primitives (`Nat.add`, `Nat.mul`, `Nat.ble`, `cond`) and recursors, so that kernel
evaluation does not unfold typeclass instances. `kColumns_eq` proves it equal. -/

def kMin (a b : ℕ) : ℕ := cond (Nat.ble a b) a b
def kMax (a b : ℕ) : ℕ := cond (Nat.ble a b) b a
def kCeil (n d : ℕ) : ℕ := Nat.div (Nat.add n (Nat.sub d 1)) d
def kPoly (a d n : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.mul (Nat.mul (Nat.mul 6 n) a) (Nat.add a 1))
    (Nat.mul (Nat.mul (Nat.mul (Nat.mul 3 d) (Nat.add (Nat.mul 2 a) 1)) n) (Nat.sub n 1)))
    (Nat.mul (Nat.mul (Nat.mul (Nat.mul d d) n) (Nat.sub n 1)) (Nat.sub (Nat.mul 2 n) 1))

def kClipFrom (offset lo hi : ℕ) (l : Ray) (start : ℕ) : ℕ :=
  cond (Nat.ble hi start) 0
    (Nat.div (kPoly (Nat.sub (Nat.add l.base (Nat.mul l.slope start)) offset) l.slope
      (Nat.sub hi start)) 6)

def kClipY (offset lo hi : ℕ) (l : Ray) (y : ℕ) : ℕ :=
  cond (Nat.ble offset y) (Nat.div (kPoly (Nat.sub y offset) l.slope (Nat.sub hi lo)) 6)
    (kClipFrom offset lo hi l (kMax lo (kCeil (Nat.sub offset l.base) l.slope)))

def kClip (offset lo hi : ℕ) (l : Ray) : ℕ :=
  kClipY offset lo hi l (Nat.add l.base (Nat.mul l.slope lo))

def kBill (lo hi : ℕ) (l : Ray) : ℕ :=
  cond (Nat.ble hi lo) 0 (Nat.sub (kClip 10000 lo hi l) (kClip 11835 lo hi l))

noncomputable def kStop (lo hi : ℕ) (l : Ray) (ls : List Ray) : ℕ :=
  List.rec (motive := fun _ => ℕ) (kMax lo hi)
    (fun k _ ih => cond (Nat.ble (Nat.add l.base (Nat.mul l.slope lo))
        (Nat.add k.base (Nat.mul k.slope lo))) lo
      (kMin (kCeil (Nat.sub l.base k.base) (Nat.sub k.slope l.slope)) ih)) ls

noncomputable def kIntegrate (ls : List Ray) : ℕ → ℕ → Ray → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ → Ray → ℕ) (fun lo hi l => kBill lo hi l)
    (fun k ks ih lo hi l => cond (Nat.ble hi lo) 0
      (Nat.add (kBill lo (kStop lo hi l (k::ks)) l) (ih (kStop lo hi l (k::ks)) hi k))) ls

def kRays (f c r : ℕ) : Ray × List Ray :=
  kRaysW f c r (Nat.sub (Nat.sub 1679 (Nat.mul 2 c)) (Nat.mul 3 f)) (Nat.sub 500 f)
where
  kRaysW (f c r w u : ℕ) : Ray × List Ray :=
    kRaysB r c w u (Nat.sub (Nat.add (Nat.add (Nat.add 11321 (Nat.mul 2 r)) c) f) w)
  kRaysB (r c w u base : ℕ) : Ray × List Ray :=
    (⟨Nat.sub (Nat.sub base r) (kMin c u), 3⟩,
      [⟨Nat.sub base (Nat.div (Nat.add w c) 2), 6⟩,
       ⟨Nat.sub base (Nat.div (Nat.sub (Nat.add (Nat.mul 2 w) u) r) 3), 7⟩,
       ⟨Nat.sub (Nat.add base r) w, 8⟩, ⟨Nat.sub (Nat.sub (Nat.add base r) w) u, 9⟩,
       ⟨Nat.sub (Nat.add base (Nat.mul 2 r)) (Nat.mul 2 w), 12⟩])

noncomputable def kStripN (f c r n : ℕ) : ℕ :=
  cond (Nat.beq n 0) 0 (kIntegrate (kRays f c r).2 0 n (kRays f c r).1)

noncomputable def kStrip (f c r : ℕ) : ℕ :=
  kStripN f c r (Nat.div (Nat.sub 1682 (Nat.add (Nat.add r (Nat.mul 2 c)) (Nat.mul 3 f))) 3)

noncomputable def kColumn (f c : ℕ) : ℕ :=
  Nat.add (Nat.add (kStrip f c 0) (kStrip f c 1)) (kStrip f c 2)

noncomputable def kColumns (f start n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i acc => Nat.add acc (kColumn f (Nat.add start i))) n

private theorem nadd (a b : ℕ) : Nat.add a b = a + b := rfl
private theorem nsub (a b : ℕ) : Nat.sub a b = a - b := rfl
private theorem nmul (a b : ℕ) : Nat.mul a b = a * b := rfl
private theorem ndiv (a b : ℕ) : Nat.div a b = a / b := rfl

private theorem cond_ble {α : Type} (a b : ℕ) (x y : α) :
    cond (Nat.ble a b) x y = if a ≤ b then x else y := by
  by_cases h : a ≤ b
  · simp [Nat.ble_eq_true_of_le h, h]
  · have hf : Nat.ble a b = false :=
      Bool.eq_false_iff.mpr (fun h' => h (Nat.le_of_ble_eq_true h'))
    simp [hf, h]

private theorem kMin_eq (a b : ℕ) : kMin a b = min a b := by
  simp only [kMin, cond_ble, Nat.min_def]
private theorem kMax_eq (a b : ℕ) : kMax a b = max a b := by
  simp only [kMax, cond_ble, Nat.max_def]

private theorem kClip_eq (offset lo hi : ℕ) (l : Ray) :
    kClip offset lo hi l = fastClip offset lo hi l := by
  unfold kClip kClipY kClipFrom
  rw [cond_ble, cond_ble, kMax_eq]
  rfl

private theorem kBill_eq (lo hi : ℕ) (l : Ray) : kBill lo hi l = fastBill lo hi l := by
  simp only [kBill, fastBill, cond_ble, kClip_eq, nsub]

private theorem kStop_nil (lo hi : ℕ) (l : Ray) : kStop lo hi l [] = kMax lo hi := rfl
private theorem kStop_cons (lo hi : ℕ) (l k : Ray) (ks : List Ray) :
    kStop lo hi l (k::ks) = cond (Nat.ble (Nat.add l.base (Nat.mul l.slope lo))
        (Nat.add k.base (Nat.mul k.slope lo))) lo
      (kMin (kCeil (Nat.sub l.base k.base) (Nat.sub k.slope l.slope)) (kStop lo hi l ks)) := rfl

private theorem kStop_eq (lo hi : ℕ) (l : Ray) (ls : List Ray) :
    kStop lo hi l ls = fastStop lo hi l ls := by
  induction ls with
  | nil => rw [kStop_nil, kMax_eq]; rfl
  | cons k ks ih =>
    rw [kStop_cons, ih]
    simp only [fastStop, cond_ble, kMin_eq, kCeil, ceiling, nadd, nsub, nmul, ndiv]

private theorem kIntegrate_nil (lo hi : ℕ) (l : Ray) : kIntegrate [] lo hi l = kBill lo hi l := rfl
private theorem kIntegrate_cons (k : Ray) (ks : List Ray) (lo hi : ℕ) (l : Ray) :
    kIntegrate (k::ks) lo hi l = cond (Nat.ble hi lo) 0
      (Nat.add (kBill lo (kStop lo hi l (k::ks)) l) (kIntegrate ks (kStop lo hi l (k::ks)) hi k)) :=
  rfl

private theorem kIntegrate_eq (ls : List Ray) (lo hi : ℕ) (l : Ray) :
    kIntegrate ls lo hi l = fastIntegrate lo hi l ls := by
  induction ls generalizing lo hi l with
  | nil => rw [kIntegrate_nil, kBill_eq]; rfl
  | cons k ks ih =>
    rw [kIntegrate_cons, ih, kStop_eq, kBill_eq]
    simp only [fastIntegrate, cond_ble, nadd]

private theorem kRays_eq (f c r : ℕ) : kRays f c r = rays f c r := by
  simp only [kRays, kRays.kRaysW, kRays.kRaysB, rays, kMin_eq, nadd, nsub,
    nmul, ndiv]

private theorem kStrip_eq (f c r : ℕ) : kStrip f c r = fastStrip f c r := by
  simp only [kStrip, kStripN, fastStrip, ExpandedPlateauSum6970.spanLength, kRays_eq,
    kIntegrate_eq, nadd, nsub, nmul, ndiv]
  by_cases h : (1682 - (r + 2 * c + 3 * f)) / 3 = 0
  · simp [h]
  · have hb : Nat.beq ((1682 - (r + 2 * c + 3 * f)) / 3) 0 = false :=
      Bool.eq_false_iff.mpr (fun h' => h (Nat.eq_of_beq_eq_true h'))
    simp [hb, h]

private theorem kColumns_succ (f start n : ℕ) :
    kColumns f start (n+1) = Nat.add (kColumns f start n) (kColumn f (Nat.add start n)) := rfl

theorem kColumns_eq (f start n : ℕ) : kColumns f start n = fastColumns f start n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [kColumns_succ, ih]
    simp only [fastColumns, fastColumn, kColumn, kStrip_eq, nadd]

theorem row_of_kernel_total (f v : ℕ) (hf : f ≤ 500)
    (h : kColumns f 0 ((1681-3*f)/2) = v) : ExpandedPlateauSum6970.chunk f 1 = (v:ℤ) :=
  row_of_fast_total f v hf ((kColumns_eq f 0 _).symm.trans h)

end ExpandedPlateauNatural6970

end Merged_Z6970PlateauFastPath

import ProximityPrize.SubmissionLower.JointRamp
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.JointSeed
open Finset Koala73.Geometry.Halyard71 Koala73.Geometry Koala73.Pivot7101
open scoped Classical

private theorem edge_arithmetic (m g i v j : ℕ)
    (h : 2*g+i+(2*(174+j)-263)+i=263) :
    m+2*g+i-(263+v) = m-(2*(174+j)-263)-(i+v) := by omega

/-- Above degree 173 the edge n + b + c + d = 263 cuts each row once. -/
def tailLen (g : ℕ) := min (209-173) (90-g)
def clipped (row : ℕ → ℕ → ℕ → ℕ) (b c d : ℕ) :=
  if c+d ≤ 39 then row b c d else 0

theorem count_rows (F : Shape → ℕ) (row : ℕ → ℕ → ℕ → ℕ)
    (hs : ∀ b c d, b+2*c+3*d ≤ 90 →
      row b c d = ∑ i ∈ range (174-(b+c+d)+tailLen (b+c+d)), F (vec i b c d)) :
    rows 90 25 (clipped row) = ∑ x ∈ tiles,F x := by
  rw [tiles,sum_filter]
  refine rows_eq fun b c d hw _ => ?_
  have h0 : ∀ a, (vec a b c d).degree = a+b+c+d := by intro a;rw [deg_eq];rfl
  have h1 : ∀ a, (vec a b c d) 1+(vec a b c d) 2+(vec a b c d) 3 = b+c+d := fun _ => rfl
  have h2 : ∀ a, (vec a b c d) 2+(vec a b c d) 3 = c+d := fun _ => rfl
  simp only [h0,h1,h2,clipped]
  by_cases hc : c+d ≤ 39
  · simp only [hc,true_and,ite_true,hs b c d hw]
    let t := 174-(b+c+d)+tailLen (b+c+d)
    have ht : t ≤ 209+1-(b+c+d) := by unfold t tailLen; omega
    have eq (i : ℕ) (hi : i < 209+1-(b+c+d)) :
        headroom (i+b+c+d) (b+c+d) ↔ i < t := by
      unfold t tailLen headroom topCap
      omega
    refine Eq.trans ?_ (sum_subset (range_mono ht) ?_)
    · refine sum_congr rfl fun i hi => ?_
      rw [ite_eq_left ((eq i ((mem_range.mp hi).trans_le ht)).mpr (mem_range.mp hi))]
    intro i hi hn
    rw [ite_eq_right (mt (eq i (mem_range.mp hi)).mp (mt mem_range.mpr hn))]
  simp only [hc,false_and,ite_false,sum_const_zero]

def rowArea (p q b c d : ℕ) :=
  ramp (q-(b+c+d)*p) p (174-(b+c+d)+tailLen (b+c+d))

theorem col_rows {p : ℕ} (hp : 0 < p) (q : ℕ) :
    rows 90 25 (clipped (rowArea p q)) = heightSum p q := by
  refine count_rows _ _ ?_
  intro b c d hw
  rw [rowArea,ramp_eq hp]
  refine sum_congr rfl fun i _ => ?_
  rw [deg_eq,←Nat.sub_add_eq]
  change q-((b+c+d)*p+i*p)=q-p*(i+b+c+d)
  rw [show (b+c+d)*p+i*p=p*(i+b+c+d) by ring]

/-- Sum a final interval by subtracting its complementary prefix. -/
theorem endSum (F : ℕ → ℕ) {t n : ℕ} (h : t ≤ n) :
    (∑ i ∈ range n,F i) - (∑ i ∈ range (n-t),F i) =
    ∑ i ∈ range t,F (n-1-i) := by
  conv_lhs => lhs; rw [show n=n-t+t by omega, sum_range_add]
  rw [Nat.add_sub_cancel_left]
  conv_lhs => rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [show n-t+(t-1-i) = n-1-i by omega]

def edgeFee (m b c d : ℕ) :=
  let g := b+c+d
  let s := 90-(b+2*c+3*d)
  let f := 39-(c+d)
  let r := min (25-d) f
  let u := min (Tickets.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
  reverseRamp (m+2*g) 263 (90-g) r f u -
    reverseRamp (m+2*g) 263 (90-g-tailLen g) r f u

theorem edge_eq (m b c d : ℕ) (hw : b+2*c+3*d ≤ 90) :
    edgeFee m b c d =
      ∑ j ∈ range (tailLen (b+c+d)), charge m (vec (174-(b+c+d)+j) b c d) := by
  let g := b+c+d
  let s := 90-(b+2*c+3*d)
  let f := 39-(c+d)
  let r := min (25-d) f
  let u := min (Tickets.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
  change reverseRamp (m+2*g) 263 (90-g) r f u - reverseRamp (m+2*g) 263 (90-g-tailLen g) r f u = _
  have hr : r ≤ f := min_le_right ..
  have hlen : tailLen g ≤ 90-g := min_le_right ..
  rw [reverse_eq _ _ _ _ _ _ hr, reverse_eq _ _ _ _ _ _ hr, endSum _ hlen]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j < tailLen g := mem_range.mp hj
  have hg : g ≤ 90 := by unfold g;omega
  let i := 90-g-1-j
  let a := 174-g+j
  have he : a+b+c+d=174+j := by unfold a g; omega
  have ho : offset (a+b+c+d) = 2*(174+j)-263 := by
    rw [offset,he,ite_eq_right (by omega),topCap]
    omega
  have hi : a - (2*(174+j)-263) = i := by unfold a i; omega
  have hg' : Tickets.pairedGain i b c s (25-d) f =
      min (min (3*i) (2*i+r)) (min (i+f+r) u) := by
    dsimp only [Tickets.pairedGain,Tickets.gain,r,u]
    rw [min_assoc, min_assoc (i+f+r), min_left_comm (Tickets.limit b c s r)]
  rw [charge,deg_eq]
  change m+2*g+i-(263+min (min (3*i) (2*i+r)) (min (i+f+r) u)) =
    Tickets.Joint.fee 90 25 39 (m-offset (a+b+c+d)) (a-offset (a+b+c+d)) b c d
  rw [ho,hi,Tickets.Joint.fee,Tickets.Joint.saved,← hg']
  have hrel : 2*g+i+(2*(174+j)-263)+i=263 := by unfold i; omega
  exact edge_arithmetic m g i _ j hrel

def rowBill (m b c d : ℕ) := baseFee m b c d + edgeFee m b c d

theorem fee_rows (m : ℕ) : rows 90 25 (clipped (rowBill m)) = bill m := by
  refine count_rows _ _ ?_
  intro b c d hw
  rw [rowBill,base_eq,edge_eq m b c d hw,sum_range_add]
  refine congrArg₂ Nat.add ?_ rfl
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [charge,deg_eq]
  change _ = Tickets.Joint.fee 90 25 39 (m-offset (i+b+c+d)) (i-offset (i+b+c+d)) b c d
  rw [offset,ite_eq_left (by omega),Nat.sub_zero,Nat.sub_zero]

/-- When the intercept of the descending pieces is nonpositive, the only
remaining part of the terminal interval is the last ordinary ramp. -/
private theorem shallow (g r f u : ℕ) (hr : r ≤ f) (hg : g ≤ 54) :
    clippedRamp 155 (174-g) r f u +
      (reverseRamp (155+2*g) 263 (90-g) r f u -
       reverseRamp (155+2*g) 263 (90-g-tailLen g) r f u) =
    clippedRamp 155 (210-g) r f u := by
  rw [clipped_eq _ _ _ _ _ hr, clipped_eq _ _ _ _ _ hr, reverse_eq _ _ _ _ _ _ hr,
    reverse_eq _ _ _ _ _ _ hr, endSum _ (show tailLen g ≤ 90-g from min_le_right ..)]
  conv_rhs => rw [show 210-g=174-g+tailLen g by unfold tailLen; omega, sum_range_add]
  refine congrArg (fun x : ℕ => _ + x) ?_
  refine sum_congr rfl (fun i hi => ?_)
  rw [mem_range] at hi
  have hh : tailLen g ≤ 90-g := min_le_right ..
  have view (j m p r f u : ℕ) (hm : m ≤ p+j) :
      m - (p + min (min (3*j) (2*j+r)) (min (j+f+r) u)) = m-(p+u) := by
    by_cases ht : u ≤ j
    · rw [min_eq_right (show u ≤ j+f+r by omega),min_eq_right (le_min (by omega) (by omega))]
    have hl : j ≤ min (min (3*j) (2*j+r)) (min (j+f+r) u) :=
      le_min (le_min (by omega) (by omega)) (le_min (by omega) (by omega))
    exact (Nat.sub_eq_zero_of_le (by omega)).trans (Nat.sub_eq_zero_of_le (by omega)).symm
  rw [view _ _ _ _ _ _ (by omega),view _ _ _ _ _ _ (by omega)]
  omega

def shortFee (b c d : ℕ) :=
  let g := b+c+d
  let s := 90-(b+2*c+3*d)
  let f := 39-(c+d)
  let r := min (25-d) f
  let u := min (Tickets.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
  if g ≤ 54 then clippedRamp 155 (210-g) r f u else
    clippedRamp 155 (174-g) r f u + reverseRamp (155+2*g) 263 (90-g) r f u

theorem shortFee_eq (b c d : ℕ) : shortFee b c d = rowBill 155 b c d := by
  dsimp only [shortFee, rowBill, baseFee, edgeFee]
  split
  · exact (shallow _ _ _ _ (min_le_right ..) (by assumption)).symm
  rw [show 90-(b+c+d)-tailLen (b+c+d) = 0 by unfold tailLen; omega]
  have ht (m r f u : ℕ) (hr : r ≤ f) : reverseRamp m 263 0 r f u = 0 := by
    rw [reverse_eq _ _ _ _ _ _ hr, range_zero, sum_empty]
  rw [ht _ _ _ _ (min_le_right ..),Nat.sub_zero]

/-- Express both truncations using natural subtraction. -/
def cutMin (x y : ℕ) : ℕ := Nat.sub x (Nat.sub x y)
def cutMax (x y : ℕ) : ℕ := Nat.add x (Nat.sub y x)
theorem cutMin_eq (x y : ℕ) : cutMin x y = min x y := by
  change x-(x-y) = _
  omega
theorem cutMax_eq (x y : ℕ) : cutMax x y = max x y := by
  change x+(y-x) = _
  omega

def countRamp (m s n : ℕ) :=
  let j := cutMin n (m/s+1)
  (2*j*m-j*(j-1)*s)/2

def countLimit (b c s e : ℕ) :=
  cutMin (cutMin (cutMin (3*s) (2*s+e)) (cutMin (s+b+c) (s+b+e)))
    (cutMin ((6*s+3*b)/4) ((4*s+2*b+e)/3))

def countDown (m n r f u : ℕ) :=
  let l := cutMin n (cutMin r (u/3)+1)
  let h := cutMin n (cutMax l (cutMin f ((u-r)/2)+1))
  let j := cutMin n (cutMax h (u-(f+r)+1))
  countRamp m 4 l + countRamp (m-r-3*l) 3 (h-l) +
    countRamp (m-(f+r)-2*h) 2 (j-h) + countRamp (m-u-j) 1 (n-j)

def countUp (m z n r f u : ℕ) :=
  let l := cutMin n (cutMin r (u/3)+1)
  let h := cutMin n (cutMax l (cutMin f ((u-r)/2)+1))
  let j := cutMin n (cutMax h (u-(f+r)+1))
  countRamp (m-z) 2 l + countRamp (m-z-r-l) 1 (h-l) +
    (j-h)*(m-z-(f+r)) + countRamp (m+n-1-z-u) 1 (n-j)

def countFee (b c d : ℕ) :=
  let g := b+c+d
  let s := 90-(b+2*c+3*d)
  let f := 39-(c+d)
  let r := cutMin (25-d) f
  let u := cutMin (countLimit b c s r) (cutMin (s+f+r) ((2*s+b+f+r)/2))
  if g ≤ 54 then countDown 155 (210-g) r f u else
    countDown 155 (174-g) r f u + countUp (155+2*g) 263 (90-g) r f u

theorem countFee_eq (b c d : ℕ) : countFee b c d = rowBill 155 b c d := by
  rw [← shortFee_eq]
  simp only [countFee,countLimit,countUp,countDown,countRamp,cutMin_eq,cutMax_eq]
  rfl

def subtotal (g : ℕ → ℕ → ℕ → ℕ) (d : ℕ) :=
  if d ≤ 25 then
    loop (fun c => loop (fun b => g b c d) (90-3*d-2*c+1)) ((90-3*d)/2+1) else 0
def capacity := clipped (rowArea 132029 (155*178392))
def demand := clipped countFee

end Aster71.Contact.JointSeed
end

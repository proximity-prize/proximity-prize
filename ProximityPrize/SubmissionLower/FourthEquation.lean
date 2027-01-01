import ProximityPrize.SubmissionLower.JointValuesD
import ProximityPrize.SubmissionLower.TowerReserve
import ProximityPrize.SubmissionLower.Dues
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.JointSeed.FourthLeft
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a b c d e f h i j l m n p q r t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
/-- Retain the exponents with n + b + c + d ≤ 249. Decreasing the first
exponent preserves this inequality, as required by translation. -/
def topCap (n : ℕ) := 249-n
def offset (n : ℕ) := if n ≤ 162 then 0 else n-topCap n
def headroom (n g : ℕ) : Prop := n ≤ 162 ∨ g ≤ topCap n
instance : Decidable (headroom n m) := by unfold headroom; infer_instance
def tiles := (entries 198 87 24).filter
  (fun x => x 2 + x 3 ≤ 38 ∧ headroom x.degree (x 1+x 2+x 3))
theorem tile : x ∈ tiles ↔ x.degree ≤ 198 ∧ ord x ≤ 87 ∧
    x 3 ≤ 24 ∧ x 2 + x 3 ≤ 38 ∧ headroom x.degree (x 1+x 2+x 3) := by
  rw [tiles,mem_filter,entry]
  tauto
def charge (m : ℕ) (x : Shape) :=
  let i := offset x.degree
  Tickets.Joint.fee 87 24 38 (m-i) (x 0-i) (x 1) (x 2) (x 3)
def bill (m : ℕ) := ∑ x ∈ tiles,charge m x
def keys (m : ℕ) := tiles.sigma (fun x => range (charge m x))
def targets (α : k) (m : ℕ) : Submodule k (Image α m) :=
  Submodule.span k (Set.range fun j : ↥(keys m) => col α m j.val.1 j.val.2)
instance finite_targets : Module.Finite k (targets α m) :=
  Module.Finite.span_of_finite _ (Set.finite_range _)
variable {ι : Type} {pin msg : ι → k}
def collect (k : Type) [Field k] (d n : ℕ) :=
  seriesSpace k tiles (fun x => n-d*x.degree)
instance collect_finite : Module.Finite k (collect k d n) := space_finite
end Aster71.Contact.JointSeed.FourthLeft
end
set_option autoImplicit false
section JointRamp
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed.FourthLeft
open Finset Koala73.Geometry.Halyard71 Koala73.Geometry Koala73.Pivot7101
open scoped Classical
def baseFee (m b c d : ℕ) :=
  let s := 87-(b+2*c+3*d)
  let f := 38-(c+d)
  let r := min (24-d) f
  let u := min (Tickets.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
  clippedRamp m (163-(b+c+d)) r f u
end Aster71.Contact.JointSeed.FourthLeft
end
end JointRamp
section JointRows
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.JointSeed.FourthLeft
open Finset Koala73.Geometry.Halyard71 Koala73.Geometry Koala73.Pivot7101
open scoped Classical
/-- Above degree 162 the edge n + b + c + d = 249 cuts each row once. -/
def tailLen (g : ℕ) := min (198-162) (87-g)
def clipped (row : ℕ → ℕ → ℕ → ℕ) (b c d : ℕ) :=
  if c+d ≤ 38 then row b c d else 0
def rowArea (p q b c d : ℕ) :=
  ramp (q-(b+c+d)*p) p (163-(b+c+d)+tailLen (b+c+d))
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
  let s := 87-(b+2*c+3*d)
  let f := 38-(c+d)
  let r := min (24-d) f
  let u := min (Tickets.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
  reverseRamp (m+2*g) 249 (87-g) r f u -
    reverseRamp (m+2*g) 249 (87-g-tailLen g) r f u
def rowBill (m b c d : ℕ) := baseFee m b c d + edgeFee m b c d
def subtotal (g : ℕ → ℕ → ℕ → ℕ) (d : ℕ) :=
  if d ≤ 24 then
    loop (fun c => loop (fun b => g b c d) (87-3*d-2*c+1)) ((87-3*d)/2+1) else 0
def capacity := clipped (rowArea 132023 (147*178295-0))
def demand (m : ℕ) := clipped (rowBill m)

namespace RowFast
private def low (x y : ℕ) := Nat.sub x (Nat.sub x y)
private def high (x y : ℕ) := Nat.add y (Nat.sub x y)
private theorem low_eq (x y : ℕ) : low x y = min x y := by
  change x - (x - y) = _
  omega
private theorem high_eq (x y : ℕ) : high x y = max x y := by
  change y + (x - y) = _
  omega
section
local infixl:65 (priority:=high) "+" => Nat.add
local infixl:65 (priority:=high) "-" => Nat.sub
local infixl:70 (priority:=high) "*" => Nat.mul
local infixl:70 (priority:=high) "/" => Nat.div
private def rampN (m s n : ℕ) :=
  let j := low n (m/s+1)
  (2*j*m-j*(j-1)*s)/2
private def front (m n r f u : ℕ) :=
  let l := low n (low r (u/3)+1)
  let h := low n (high l (low f ((u-r)/2)+1))
  let j := low n (high h (u-(f+r)+1))
  rampN m 4 l + rampN (m-r-3*l) 3 (h-l) +
    rampN (m-(f+r)-2*h) 2 (j-h) + rampN (m-u-j) 1 (n-j)
private def back (m z n r f u : ℕ) :=
  let l := low n (low r (u/3)+1)
  let h := low n (high l (low f ((u-r)/2)+1))
  let j := low n (high h (u-(f+r)+1))
  rampN (m-z) 2 l + rampN (m-z-r-l) 1 (h-l) +
    (j-h)*(m-z-(f+r)) + rampN (m+n-1-z-u) 1 (n-j)
private def limitN (b c s e : ℕ) :=
  low (low (low (3*s) (2*s+e)) (low (s+b+c) (s+b+e)))
    (low ((6*s+3*b)/4) ((4*s+2*b+e)/3))
def checkFast (m b c d : ℕ) :=
  if c+d ≤ 38 then
    let g := b+c+d
    let s := 87-(b+2*c+3*d)
    let f := 38-(c+d)
    let r := low (24-d) f
    let u := low (limitN b c s r) (low (s+f+r) ((2*s+b+f+r)/2))
    front m (163-g) r f u + (back (m+2*g) 249 (87-g) r f u -
      back (m+2*g) 249 (87-g-low 36 (87-g)) r f u)
  else 0
end
theorem checkFast_sound (m : ℕ) : checkFast m = demand m := by
  funext b c d
  simp only [checkFast, front, back, rampN, limitN, low_eq, high_eq]
  rfl
end RowFast
end Aster71.Contact.JointSeed.FourthLeft
end
end JointRows
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed.FourthLeft
open Finset
open scoped Classical
theorem sum0 : subtotal capacity 0 = 3146174813659 ∧ subtotal (demand 147) 0 = 10545096 := by
  rw [← RowFast.checkFast_sound 147]
  decide +kernel
theorem sum1 : subtotal capacity 1 = 2960290371517 ∧ subtotal (demand 147) 1 = 10077496 := by
  rw [← RowFast.checkFast_sound 147]
  decide +kernel
theorem sum2 : subtotal capacity 2 = 2778564077419 ∧ subtotal (demand 147) 2 = 9611807 := by
  rw [← RowFast.checkFast_sound 147]
  decide +kernel
theorem sum3 : subtotal capacity 3 = 2601106077740 ∧ subtotal (demand 147) 3 = 9147603 := by
  rw [← RowFast.checkFast_sound 147]
  decide +kernel
theorem sum4 : subtotal capacity 4 = 2428026518855 ∧ subtotal (demand 147) 4 = 8684578 := by
  rw [← RowFast.checkFast_sound 147]
  decide +kernel
theorem sum5 : subtotal capacity 5 = 2259435547139 ∧ subtotal (demand 147) 5 = 8222546 := by
  rw [← RowFast.checkFast_sound 147]
  decide +kernel
theorem sum6 : subtotal capacity 6 = 2095443308967 ∧ subtotal (demand 147) 6 = 7761441 := by
  rw [← RowFast.checkFast_sound 147]
  decide +kernel
theorem sum7 : subtotal capacity 7 = 1936159950714 ∧ subtotal (demand 147) 7 = 7301317 := by
  rw [← RowFast.checkFast_sound 147]
  decide +kernel
end Aster71.Contact.JointSeed.FourthLeft
end
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed.FourthLeft
open Finset
open scoped Classical
theorem sum8 : subtotal capacity 8 = 1781695618755 ∧ subtotal (demand 147) 8 = 6842348 := by
  rw [← RowFast.checkFast_sound 147]
  decide +kernel
theorem sum9 : subtotal capacity 9 = 1632160459465 ∧ subtotal (demand 147) 9 = 6384828 := by
  rw [← RowFast.checkFast_sound 147]
  decide +kernel
theorem sum10 : subtotal capacity 10 = 1487664619219 ∧ subtotal (demand 147) 10 = 5929171 := by
  rw [← RowFast.checkFast_sound 147]
  decide +kernel
theorem sum11 : subtotal capacity 11 = 1348318244392 ∧ subtotal (demand 147) 11 = 5475911 := by
  rw [← RowFast.checkFast_sound 147]
  decide +kernel
theorem sum12 : subtotal capacity 12 = 1214231481359 ∧ subtotal (demand 147) 12 = 5025702 := by
  rw [← RowFast.checkFast_sound 147]
  decide +kernel
theorem sum13 : subtotal capacity 13 = 1087247335820 ∧ subtotal (demand 147) 13 = 4587393 := by
  rw [← RowFast.checkFast_sound 147]
  decide +kernel
theorem sum14 : subtotal capacity 14 = 965764551362 ∧ subtotal (demand 147) 14 = 4154256 := by
  rw [← RowFast.checkFast_sound 147]
  decide +kernel
theorem sum15 : subtotal capacity 15 = 851647722245 ∧ subtotal (demand 147) 15 = 3735702 := by
  rw [← RowFast.checkFast_sound 147]
  decide +kernel
end Aster71.Contact.JointSeed.FourthLeft
end
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed.FourthLeft
open Finset
open scoped Classical
theorem sum16 : subtotal capacity 16 = 743274399565 ∧ subtotal (demand 147) 16 = 3324971 := by
  rw [← RowFast.checkFast_sound 147]
  decide +kernel
theorem sum17 : subtotal capacity 17 = 642530898165 ∧ subtotal (demand 147) 17 = 2932054 := by
  rw [← RowFast.checkFast_sound 147]
  decide +kernel
theorem sum18 : subtotal capacity 18 = 547773444627 ∧ subtotal (demand 147) 18 = 2550141 := by
  rw [← RowFast.checkFast_sound 147]
  decide +kernel
theorem sum19 : subtotal capacity 19 = 460910206400 ∧ subtotal (demand 147) 19 = 2189821 := by
  rw [← RowFast.checkFast_sound 147]
  decide +kernel
theorem sum20 : subtotal capacity 20 = 380276338400 ∧ subtotal (demand 147) 20 = 1844217 := by
  rw [← RowFast.checkFast_sound 147]
  decide +kernel
theorem sum21 : subtotal capacity 21 = 307804082677 ∧ subtotal (demand 147) 21 = 1524546 := by
  rw [← RowFast.checkFast_sound 147]
  decide +kernel
theorem sum22 : subtotal capacity 22 = 241810823056 ∧ subtotal (demand 147) 22 = 1223872 := by
  rw [← RowFast.checkFast_sound 147]
  decide +kernel
theorem sum23 : subtotal capacity 23 = 184255142975 ∧ subtotal (demand 147) 23 = 954078 := by
  rw [← RowFast.checkFast_sound 147]
  decide +kernel
end Aster71.Contact.JointSeed.FourthLeft
end
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed.FourthLeft
open Finset
open scoped Classical
theorem sum24 : subtotal capacity 24 = 133436930412 ∧ subtotal (demand 147) 24 = 708156 := by
  rw [← RowFast.checkFast_sound 147]
  decide +kernel
theorem sum25 : subtotal capacity 25 = 0 ∧ subtotal (demand 147) 25 = 0 := by decide +kernel
theorem sum26 : subtotal capacity 26 = 0 ∧ subtotal (demand 147) 26 = 0 := by decide +kernel
theorem sum27 : subtotal capacity 27 = 0 ∧ subtotal (demand 147) 27 = 0 := by decide +kernel
theorem sum28 : subtotal capacity 28 = 0 ∧ subtotal (demand 147) 28 = 0 := by decide +kernel
theorem sum29 : subtotal capacity 29 = 0 ∧ subtotal (demand 147) 29 = 0 := by decide +kernel
end Aster71.Contact.JointSeed.FourthLeft
end
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed.FourthLeft
open Finset
open scoped Classical
theorem table (g : ℕ → ℕ → ℕ → ℕ) (data : ℕ → ℕ) (h : ∀ i : ℕ,i<30 → subtotal g i = data i) :
    rows 87 24 g = loop data 30 := by
  unfold rows
  rw [show 87/3+1=30 by decide,loop_eq,loop_eq]
  exact sum_congr rfl fun i hi => h i (mem_range.mp hi)
def value0 (i : ℕ) := ([3146174813659, 2960290371517, 2778564077419, 2601106077740, 2428026518855, 2259435547139, 2095443308967, 1936159950714, 1781695618755, 1632160459465, 1487664619219, 1348318244392, 1214231481359, 1087247335820, 965764551362, 851647722245, 743274399565, 642530898165, 547773444627, 460910206400, 380276338400, 307804082677, 241810823056, 184255142975, 133436930412, 0, 0, 0, 0, 0] : List ℕ)[i]?.getD 0
def value1 (i : ℕ) := ([10545096, 10077496, 9611807, 9147603, 8684578, 8222546, 7761441, 7301317, 6842348, 6384828, 5929171, 5475911, 5025702, 4587393, 4154256, 3735702, 3324971, 2932054, 2550141, 2189821, 1844217, 1524546, 1223872, 954078, 708156, 0, 0, 0, 0, 0] : List ℕ)[i]?.getD 0
theorem values (i : ℕ) (hi : i<30) :
    subtotal capacity i = value0 i ∧ subtotal (demand 147) i = value1 i := by
  interval_cases i
  · exact sum0
  · exact sum1
  · exact sum2
  · exact sum3
  · exact sum4
  · exact sum5
  · exact sum6
  · exact sum7
  · exact sum8
  · exact sum9
  · exact sum10
  · exact sum11
  · exact sum12
  · exact sum13
  · exact sum14
  · exact sum15
  · exact sum16
  · exact sum17
  · exact sum18
  · exact sum19
  · exact sum20
  · exact sum21
  · exact sum22
  · exact sum23
  · exact sum24
  · exact sum25
  · exact sum26
  · exact sum27
  · exact sum28
  · exact sum29
end Aster71.Contact.JointSeed.FourthLeft
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.JointSeed.FourthRight
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a b c d e f h i j l m n p q r t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
/-- Retain the exponents with n + b + c + d ≤ 247. Decreasing the first
exponent preserves this inequality, as required by translation. -/
def topCap (n : ℕ) := 247-n
def offset (n : ℕ) := if n ≤ 163 then 0 else n-topCap n
def headroom (n g : ℕ) : Prop := n ≤ 163 ∨ g ≤ topCap n
instance : Decidable (headroom n m) := by unfold headroom; infer_instance
def tiles := (entries 197 84 23).filter
  (fun x => x 2 + x 3 ≤ 37 ∧ headroom x.degree (x 1+x 2+x 3))
theorem tile : x ∈ tiles ↔ x.degree ≤ 197 ∧ ord x ≤ 84 ∧
    x 3 ≤ 23 ∧ x 2 + x 3 ≤ 37 ∧ headroom x.degree (x 1+x 2+x 3) := by
  rw [tiles,mem_filter,entry]
  tauto
def charge (m : ℕ) (x : Shape) :=
  let i := offset x.degree
  Tickets.Joint.fee 84 23 37 (m-i) (x 0-i) (x 1) (x 2) (x 3)
def bill (m : ℕ) := ∑ x ∈ tiles,charge m x
def keys (m : ℕ) := tiles.sigma (fun x => range (charge m x))
def targets (α : k) (m : ℕ) : Submodule k (Image α m) :=
  Submodule.span k (Set.range fun j : ↥(keys m) => col α m j.val.1 j.val.2)
instance finite_targets : Module.Finite k (targets α m) :=
  Module.Finite.span_of_finite _ (Set.finite_range _)
variable {ι : Type} {pin msg : ι → k}
def collect (k : Type) [Field k] (d n : ℕ) :=
  seriesSpace k tiles (fun x => n-d*x.degree)
instance collect_finite : Module.Finite k (collect k d n) := space_finite
end Aster71.Contact.JointSeed.FourthRight
end
set_option autoImplicit false
section JointRamp
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed.FourthRight
open Finset Koala73.Geometry.Halyard71 Koala73.Geometry Koala73.Pivot7101
open scoped Classical
def baseFee (m b c d : ℕ) :=
  let s := 84-(b+2*c+3*d)
  let f := 37-(c+d)
  let r := min (23-d) f
  let u := min (Tickets.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
  clippedRamp m (164-(b+c+d)) r f u
end Aster71.Contact.JointSeed.FourthRight
end
end JointRamp
section JointRows
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.JointSeed.FourthRight
open Finset Koala73.Geometry.Halyard71 Koala73.Geometry Koala73.Pivot7101
open scoped Classical
/-- Above degree 163 the edge n + b + c + d = 247 cuts each row once. -/
def tailLen (g : ℕ) := min (197-163) (84-g)
def clipped (row : ℕ → ℕ → ℕ → ℕ) (b c d : ℕ) :=
  if c+d ≤ 37 then row b c d else 0
def rowArea (p q b c d : ℕ) :=
  ramp (q-(b+c+d)*p) p (164-(b+c+d)+tailLen (b+c+d))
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
  let s := 84-(b+2*c+3*d)
  let f := 37-(c+d)
  let r := min (23-d) f
  let u := min (Tickets.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
  reverseRamp (m+2*g) 247 (84-g) r f u -
    reverseRamp (m+2*g) 247 (84-g-tailLen g) r f u
def rowBill (m b c d : ℕ) := baseFee m b c d + edgeFee m b c d
def subtotal (g : ℕ → ℕ → ℕ → ℕ) (d : ℕ) :=
  if d ≤ 23 then
    loop (fun c => loop (fun b => g b c d) (84-3*d-2*c+1)) ((84-3*d)/2+1) else 0
def capacity := clipped (rowArea 132023 (147*178295-132023))
def demand (m : ℕ) := clipped (rowBill m)

namespace RowFast
private def low (x y : ℕ) := Nat.sub x (Nat.sub x y)
private def high (x y : ℕ) := Nat.add y (Nat.sub x y)
private theorem low_eq (x y : ℕ) : low x y = min x y := by
  change x - (x - y) = _
  omega
private theorem high_eq (x y : ℕ) : high x y = max x y := by
  change y + (x - y) = _
  omega
section
local infixl:65 (priority:=high) "+" => Nat.add
local infixl:65 (priority:=high) "-" => Nat.sub
local infixl:70 (priority:=high) "*" => Nat.mul
local infixl:70 (priority:=high) "/" => Nat.div
private def rampN (m s n : ℕ) :=
  let j := low n (m/s+1)
  (2*j*m-j*(j-1)*s)/2
private def front (m n r f u : ℕ) :=
  let l := low n (low r (u/3)+1)
  let h := low n (high l (low f ((u-r)/2)+1))
  let j := low n (high h (u-(f+r)+1))
  rampN m 4 l + rampN (m-r-3*l) 3 (h-l) +
    rampN (m-(f+r)-2*h) 2 (j-h) + rampN (m-u-j) 1 (n-j)
private def back (m z n r f u : ℕ) :=
  let l := low n (low r (u/3)+1)
  let h := low n (high l (low f ((u-r)/2)+1))
  let j := low n (high h (u-(f+r)+1))
  rampN (m-z) 2 l + rampN (m-z-r-l) 1 (h-l) +
    (j-h)*(m-z-(f+r)) + rampN (m+n-1-z-u) 1 (n-j)
private def limitN (b c s e : ℕ) :=
  low (low (low (3*s) (2*s+e)) (low (s+b+c) (s+b+e)))
    (low ((6*s+3*b)/4) ((4*s+2*b+e)/3))
def checkFast (m b c d : ℕ) :=
  if c+d ≤ 37 then
    let g := b+c+d
    let s := 84-(b+2*c+3*d)
    let f := 37-(c+d)
    let r := low (23-d) f
    let u := low (limitN b c s r) (low (s+f+r) ((2*s+b+f+r)/2))
    front m (164-g) r f u + (back (m+2*g) 247 (84-g) r f u -
      back (m+2*g) 247 (84-g-low 34 (84-g)) r f u)
  else 0
end
theorem checkFast_sound (m : ℕ) : checkFast m = demand m := by
  funext b c d
  simp only [checkFast, front, back, rampN, limitN, low_eq, high_eq]
  rfl
end RowFast
end Aster71.Contact.JointSeed.FourthRight
end
end JointRows
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed.FourthRight
open Finset
open scoped Classical
theorem sum0 : subtotal capacity 0 = 2960290371517 ∧ subtotal (demand 147) 0 = 10077496 ∧ subtotal (demand 143) 0 = 9402361 ∧ subtotal (demand 142) 0 = 9237844 := by
  rw [← RowFast.checkFast_sound 147, ← RowFast.checkFast_sound 143, ← RowFast.checkFast_sound 142]
  decide +kernel
theorem sum1 : subtotal capacity 1 = 2778564077419 ∧ subtotal (demand 147) 1 = 9611807 ∧ subtotal (demand 143) 1 = 8967915 ∧ subtotal (demand 142) 1 = 8810937 := by
  rw [← RowFast.checkFast_sound 147, ← RowFast.checkFast_sound 143, ← RowFast.checkFast_sound 142]
  decide +kernel
theorem sum2 : subtotal capacity 2 = 2601106077740 ∧ subtotal (demand 147) 2 = 9147603 ∧ subtotal (demand 143) 2 = 8535446 ∧ subtotal (demand 142) 2 = 8386138 := by
  rw [← RowFast.checkFast_sound 147, ← RowFast.checkFast_sound 143, ← RowFast.checkFast_sound 142]
  decide +kernel
theorem sum3 : subtotal capacity 3 = 2428026518855 ∧ subtotal (demand 147) 3 = 8684578 ∧ subtotal (demand 143) 3 = 8104544 ∧ subtotal (demand 142) 3 = 7963011 := by
  rw [← RowFast.checkFast_sound 147, ← RowFast.checkFast_sound 143, ← RowFast.checkFast_sound 142]
  decide +kernel
theorem sum4 : subtotal capacity 4 = 2259435547139 ∧ subtotal (demand 147) 4 = 8222546 ∧ subtotal (demand 143) 4 = 7674919 ∧ subtotal (demand 142) 4 = 7541240 := by
  rw [← RowFast.checkFast_sound 147, ← RowFast.checkFast_sound 143, ← RowFast.checkFast_sound 142]
  decide +kernel
theorem sum5 : subtotal capacity 5 = 2095443308967 ∧ subtotal (demand 147) 5 = 7761441 ∧ subtotal (demand 143) 5 = 7246401 ∧ subtotal (demand 142) 5 = 7120629 := by
  rw [← RowFast.checkFast_sound 147, ← RowFast.checkFast_sound 143, ← RowFast.checkFast_sound 142]
  decide +kernel
theorem sum6 : subtotal capacity 6 = 1936159950714 ∧ subtotal (demand 147) 6 = 7301317 ∧ subtotal (demand 143) 6 = 6818940 ∧ subtotal (demand 142) 6 = 6701102 := by
  rw [← RowFast.checkFast_sound 147, ← RowFast.checkFast_sound 143, ← RowFast.checkFast_sound 142]
  decide +kernel
theorem sum7 : subtotal capacity 7 = 1781695618755 ∧ subtotal (demand 147) 7 = 6842348 ∧ subtotal (demand 143) 7 = 6392606 ∧ subtotal (demand 142) 7 = 6282703 := by
  rw [← RowFast.checkFast_sound 147, ← RowFast.checkFast_sound 143, ← RowFast.checkFast_sound 142]
  decide +kernel
end Aster71.Contact.JointSeed.FourthRight
end
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed.FourthRight
open Finset
open scoped Classical
theorem sum8 : subtotal capacity 8 = 1632160459465 ∧ subtotal (demand 147) 8 = 6384828 ∧ subtotal (demand 143) 8 = 5967589 ∧ subtotal (demand 142) 8 = 5865596 := by
  rw [← RowFast.checkFast_sound 147, ← RowFast.checkFast_sound 143, ← RowFast.checkFast_sound 142]
  decide +kernel
theorem sum9 : subtotal capacity 9 = 1487664619219 ∧ subtotal (demand 147) 9 = 5929171 ∧ subtotal (demand 143) 9 = 5544199 ∧ subtotal (demand 142) 9 = 5450065 := by
  rw [← RowFast.checkFast_sound 147, ← RowFast.checkFast_sound 143, ← RowFast.checkFast_sound 142]
  decide +kernel
theorem sum10 : subtotal capacity 10 = 1348318244392 ∧ subtotal (demand 147) 10 = 5475911 ∧ subtotal (demand 143) 10 = 5122866 ∧ subtotal (demand 142) 10 = 5036514 := by
  rw [← RowFast.checkFast_sound 147, ← RowFast.checkFast_sound 143, ← RowFast.checkFast_sound 142]
  decide +kernel
theorem sum11 : subtotal capacity 11 = 1214231481359 ∧ subtotal (demand 147) 11 = 5025702 ∧ subtotal (demand 143) 11 = 4704140 ∧ subtotal (demand 142) 11 = 4625467 := by
  rw [← RowFast.checkFast_sound 147, ← RowFast.checkFast_sound 143, ← RowFast.checkFast_sound 142]
  decide +kernel
theorem sum12 : subtotal capacity 12 = 1087247335820 ∧ subtotal (demand 147) 12 = 4587393 ∧ subtotal (demand 143) 12 = 4296276 ∧ subtotal (demand 142) 12 = 4225033 := by
  rw [← RowFast.checkFast_sound 147, ← RowFast.checkFast_sound 143, ← RowFast.checkFast_sound 142]
  decide +kernel
theorem sum13 : subtotal capacity 13 = 965764551362 ∧ subtotal (demand 147) 13 = 4154256 ∧ subtotal (demand 143) 13 = 3892916 ∧ subtotal (demand 142) 13 = 3828944 := by
  rw [← RowFast.checkFast_sound 147, ← RowFast.checkFast_sound 143, ← RowFast.checkFast_sound 142]
  decide +kernel
theorem sum14 : subtotal capacity 14 = 851647722245 ∧ subtotal (demand 147) 14 = 3735702 ∧ subtotal (demand 143) 14 = 3502865 ∧ subtotal (demand 142) 14 = 3445856 := by
  rw [← RowFast.checkFast_sound 147, ← RowFast.checkFast_sound 143, ← RowFast.checkFast_sound 142]
  decide +kernel
theorem sum15 : subtotal capacity 15 = 743274399565 ∧ subtotal (demand 147) 15 = 3324971 ∧ subtotal (demand 143) 15 = 3119745 ∧ subtotal (demand 142) 15 = 3069484 := by
  rw [← RowFast.checkFast_sound 147, ← RowFast.checkFast_sound 143, ← RowFast.checkFast_sound 142]
  decide +kernel
end Aster71.Contact.JointSeed.FourthRight
end
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed.FourthRight
open Finset
open scoped Classical
theorem sum16 : subtotal capacity 16 = 642530898165 ∧ subtotal (demand 147) 16 = 2932054 ∧ subtotal (demand 143) 16 = 2752929 ∧ subtotal (demand 142) 16 = 2709049 := by
  rw [← RowFast.checkFast_sound 147, ← RowFast.checkFast_sound 143, ← RowFast.checkFast_sound 142]
  decide +kernel
theorem sum17 : subtotal capacity 17 = 547773444627 ∧ subtotal (demand 147) 17 = 2550141 ∧ subtotal (demand 143) 17 = 2396001 ∧ subtotal (demand 142) 17 = 2358231 := by
  rw [← RowFast.checkFast_sound 147, ← RowFast.checkFast_sound 143, ← RowFast.checkFast_sound 142]
  decide +kernel
theorem sum18 : subtotal capacity 18 = 460910206400 ∧ subtotal (demand 147) 18 = 2189821 ∧ subtotal (demand 143) 18 = 2058921 ∧ subtotal (demand 142) 18 = 2026836 := by
  rw [← RowFast.checkFast_sound 147, ← RowFast.checkFast_sound 143, ← RowFast.checkFast_sound 142]
  decide +kernel
theorem sum19 : subtotal capacity 19 = 380276338400 ∧ subtotal (demand 147) 19 = 1844217 ∧ subtotal (demand 143) 19 = 1735229 ∧ subtotal (demand 142) 19 = 1708507 := by
  rw [← RowFast.checkFast_sound 147, ← RowFast.checkFast_sound 143, ← RowFast.checkFast_sound 142]
  decide +kernel
theorem sum20 : subtotal capacity 20 = 307804082677 ∧ subtotal (demand 147) 20 = 1524546 ∧ subtotal (demand 143) 20 = 1435516 ∧ subtotal (demand 142) 20 = 1413681 := by
  rw [← RowFast.checkFast_sound 147, ← RowFast.checkFast_sound 143, ← RowFast.checkFast_sound 142]
  decide +kernel
theorem sum21 : subtotal capacity 21 = 241810823056 ∧ subtotal (demand 147) 21 = 1223872 ∧ subtotal (demand 143) 21 = 1153280 ∧ subtotal (demand 142) 21 = 1135962 := by
  rw [← RowFast.checkFast_sound 147, ← RowFast.checkFast_sound 143, ← RowFast.checkFast_sound 142]
  decide +kernel
theorem sum22 : subtotal capacity 22 = 184255142975 ∧ subtotal (demand 147) 22 = 954078 ∧ subtotal (demand 143) 22 = 899766 ∧ subtotal (demand 142) 22 = 886438 := by
  rw [← RowFast.checkFast_sound 147, ← RowFast.checkFast_sound 143, ← RowFast.checkFast_sound 142]
  decide +kernel
theorem sum23 : subtotal capacity 23 = 133436930412 ∧ subtotal (demand 147) 23 = 708156 ∧ subtotal (demand 143) 23 = 668412 ∧ subtotal (demand 142) 23 = 658656 := by
  rw [← RowFast.checkFast_sound 147, ← RowFast.checkFast_sound 143, ← RowFast.checkFast_sound 142]
  decide +kernel
end Aster71.Contact.JointSeed.FourthRight
end
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed.FourthRight
open Finset
open scoped Classical
theorem sum24 : subtotal capacity 24 = 0 ∧ subtotal (demand 147) 24 = 0 ∧ subtotal (demand 143) 24 = 0 ∧ subtotal (demand 142) 24 = 0 := by
  rw [← RowFast.checkFast_sound 147, ← RowFast.checkFast_sound 143, ← RowFast.checkFast_sound 142]
  decide +kernel
theorem sum25 : subtotal capacity 25 = 0 ∧ subtotal (demand 147) 25 = 0 ∧ subtotal (demand 143) 25 = 0 ∧ subtotal (demand 142) 25 = 0 := by decide +kernel
theorem sum26 : subtotal capacity 26 = 0 ∧ subtotal (demand 147) 26 = 0 ∧ subtotal (demand 143) 26 = 0 ∧ subtotal (demand 142) 26 = 0 := by decide +kernel
theorem sum27 : subtotal capacity 27 = 0 ∧ subtotal (demand 147) 27 = 0 ∧ subtotal (demand 143) 27 = 0 ∧ subtotal (demand 142) 27 = 0 := by decide +kernel
theorem sum28 : subtotal capacity 28 = 0 ∧ subtotal (demand 147) 28 = 0 ∧ subtotal (demand 143) 28 = 0 ∧ subtotal (demand 142) 28 = 0 := by decide +kernel
end Aster71.Contact.JointSeed.FourthRight
end
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed.FourthRight
open Finset
open scoped Classical
theorem table (g : ℕ → ℕ → ℕ → ℕ) (data : ℕ → ℕ) (h : ∀ i : ℕ,i<29 → subtotal g i = data i) :
    rows 84 23 g = loop data 29 := by
  unfold rows
  rw [show 84/3+1=29 by decide,loop_eq,loop_eq]
  exact sum_congr rfl fun i hi => h i (mem_range.mp hi)
def value0 (i : ℕ) := ([2960290371517, 2778564077419, 2601106077740, 2428026518855, 2259435547139, 2095443308967, 1936159950714, 1781695618755, 1632160459465, 1487664619219, 1348318244392, 1214231481359, 1087247335820, 965764551362, 851647722245, 743274399565, 642530898165, 547773444627, 460910206400, 380276338400, 307804082677, 241810823056, 184255142975, 133436930412, 0, 0, 0, 0, 0] : List ℕ)[i]?.getD 0
def value1 (i : ℕ) := ([10077496, 9611807, 9147603, 8684578, 8222546, 7761441, 7301317, 6842348, 6384828, 5929171, 5475911, 5025702, 4587393, 4154256, 3735702, 3324971, 2932054, 2550141, 2189821, 1844217, 1524546, 1223872, 954078, 708156, 0, 0, 0, 0, 0] : List ℕ)[i]?.getD 0
def value2 (i : ℕ) := ([9402361, 8967915, 8535446, 8104544, 7674919, 7246401, 6818940, 6392606, 5967589, 5544199, 5122866, 4704140, 4296276, 3892916, 3502865, 3119745, 2752929, 2396001, 2058921, 1735229, 1435516, 1153280, 899766, 668412, 0, 0, 0, 0, 0] : List ℕ)[i]?.getD 0
def value3 (i : ℕ) := ([9237844, 8810937, 8386138, 7963011, 7541240, 7120629, 6701102, 6282703, 5865596, 5450065, 5036514, 4625467, 4225033, 3828944, 3445856, 3069484, 2709049, 2358231, 2026836, 1708507, 1413681, 1135962, 886438, 658656, 0, 0, 0, 0, 0] : List ℕ)[i]?.getD 0
theorem values (i : ℕ) (hi : i<29) :
    subtotal capacity i = value0 i ∧ subtotal (demand 147) i = value1 i ∧ subtotal (demand 143) i = value2 i ∧ subtotal (demand 142) i = value3 i := by
  interval_cases i
  · exact sum0
  · exact sum1
  · exact sum2
  · exact sum3
  · exact sum4
  · exact sum5
  · exact sum6
  · exact sum7
  · exact sum8
  · exact sum9
  · exact sum10
  · exact sum11
  · exact sum12
  · exact sum13
  · exact sum14
  · exact sum15
  · exact sum16
  · exact sum17
  · exact sum18
  · exact sum19
  · exact sum20
  · exact sum21
  · exact sum22
  · exact sum23
  · exact sum24
  · exact sum25
  · exact sum26
  · exact sum27
  · exact sum28
end Aster71.Contact.JointSeed.FourthRight
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.JointSeed.FourthLow
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
abbrev Pair(α:k):=Image α 147×Image α 146
def rhs(α:k):Form k →ₗ[k] Pair α:=
 ((project α 147).comp (LinearMap.mulLeft k (xx 3))).prod (project α 146)
theorem rhs_val(α:k)(G:Form k):
  rhs α G=(project α 147 (xx 3*G),project α 146 G):=rfl
def descend(α:k):Image α 147 →ₗ[k] Pair α:=
 ((closed α 147).restrictScalars k).liftQ (rhs α) (by
  intro G hG
  have h:lineX α^147∣G:=Ideal.mem_span_singleton.mp hG
  rw[LinearMap.mem_ker,rhs_val,Prod.mk_eq_zero,project_zero,project_zero]
  exact⟨dvd_mul_of_dvd_right h _,(pow_dvd_pow _ (by decide:146≤147)).trans h⟩)
theorem descend_val(α:k)(G:Form k):descend α (project α 147 G)=rhs α G:=rfl
def up(α:k):Image α 142 →ₗ[k] Image α 146:=
 ((closed α 142).restrictScalars k).liftQ
  ((project α 146).comp (LinearMap.mulLeft k (lineX α^4))) (by
   intro G hG
   have h:lineX α^142∣G:=Ideal.mem_span_singleton.mp hG
   rw[LinearMap.mem_ker,LinearMap.comp_apply,LinearMap.mulLeft_apply,project_zero]
   rw[show 146=4+142 by decide,pow_add]
   exact mul_dvd_mul dvd_rfl h)
theorem up_val(α:k)(G:Form k):
  up α (project α 142 G)=project α 146 (lineX α^4*G):=rfl
def earlyKeys:=(Bevel.Tilt.Mix.tiles 197 84 Bevel.Tilt.Mix.cutRight 247).sigma fun x=>range (min 4 (Bevel.Tilt.Mix.charge 84 Bevel.Tilt.Mix.cutRight 247 147 x))
theorem early_count:earlyKeys.card+Bevel.Tilt.Mix.bill 197 84 Bevel.Tilt.Mix.cutRight 247 143=Bevel.Tilt.Mix.bill 197 84 Bevel.Tilt.Mix.cutRight 247 147:=by
 simp only[earlyKeys,card_sigma,card_range,Bevel.Tilt.Mix.bill,←sum_add_distrib]
 refine sum_congr rfl fun x _=> ?_
 unfold Bevel.Tilt.Mix.charge Bevel.Tilt.Mix.fee Tickets.Fourth.fee
 dsimp only
 split_ifs<;>omega
def early(α:k):Submodule k (Pair α):=
 Submodule.span k (Set.range fun j: ↥earlyKeys=>descend α (col α 147 j.val.1 j.val.2))
instance finite_early:Module.Finite k (early α):=
 Module.Finite.span_of_finite _ (Set.finite_range _)
theorem early_bound(α:k):finrank k (early α)≤earlyKeys.card:=by
 rw[early,←Fintype.card_coe]
 refine(finrank_span_le_card _).trans ?_
 rw[Set.toFinset_card]
 exact Fintype.card_range_le _
def together(α:k):Submodule k (Pair α):=
 ((Bevel.Tilt.Mix.targets α 198 87 Bevel.Tilt.Mix.cutLeft 249 147).map (LinearMap.inl k _ _) ⊔
  (Bevel.Tilt.Mix.targets α 197 84 Bevel.Tilt.Mix.cutRight 247 142).map ((LinearMap.inr k _ _).comp (up α)))⊔early α
instance finite_together:Module.Finite k (together α):=by
 unfold together
 infer_instance
private theorem sup_le_add{M:Type} [AddCommGroup M][Module k M](S T:Submodule k M)
  [Module.Finite k S][Module.Finite k T]:
  finrank k (S⊔T:Submodule k M)≤finrank k S+finrank k T:=
 (Nat.le_add_right ..).trans (Submodule.finrank_sup_add_finrank_inf_eq S T).le
theorem together_bound(α:k):
  finrank k (together α)≤Bevel.Tilt.Mix.bill 198 87 Bevel.Tilt.Mix.cutLeft 249 147+Bevel.Tilt.Mix.bill 197 84 Bevel.Tilt.Mix.cutRight 247 142+earlyKeys.card:=by
 unfold together
 refine(sup_le_add _ _).trans (Nat.add_le_add ?_ (early_bound _))
 refine(sup_le_add _ _).trans (Nat.add_le_add ?_ ?_)
 · exact(Submodule.finrank_map_le _ _).trans (Bevel.Tilt.Mix.targets_bound ..)
 · exact(Submodule.finrank_map_le _ _).trans (Bevel.Tilt.Mix.targets_bound ..)
theorem from_left{v:Image α 147}(h:v∈Bevel.Tilt.Mix.targets α 198 87 Bevel.Tilt.Mix.cutLeft 249 147):
  (v,(0:Image α 146))∈together α:=
 Submodule.mem_sup_left (Submodule.mem_sup_left ⟨v,h,rfl⟩)
theorem from_right{v:Image α 142}(h:v∈Bevel.Tilt.Mix.targets α 197 84 Bevel.Tilt.Mix.cutRight 247 142):
  ((0:Image α 147),up α v)∈together α:=
 Submodule.mem_sup_left (Submodule.mem_sup_right ⟨v,h,rfl⟩)
theorem spill(α:k)(h:ℕ)(ha:a+b+c+d≤197)(hw:b+2*c+3*d≤84)
  (hc:Bevel.Tilt.Mix.pass Bevel.Tilt.Mix.cutRight c d)(htop:a+b+c+d+(b+c+d)≤247):
  project α 147 (xx 3*(unitJet α).raw (h+4) a b c d)∈Bevel.Tilt.Mix.targets α 198 87 Bevel.Tilt.Mix.cutLeft 249 147:=by
 have hh:a+b+c+d+(b+c+d)≤247:=by
  omega
 have ok (i j:ℕ) (h₁:i+j≤c+d+1) (h₂:j≤d+1) (h₃:i+2*j≤c+2*d+2):
   Bevel.Tilt.Mix.pass Bevel.Tilt.Mix.cutLeft i j:=by
  simp only[Bevel.Tilt.Mix.pass,Bevel.Tilt.Mix.first,Bevel.Tilt.Mix.second,Bevel.Tilt.Mix.cutLeft,Bevel.Tilt.Mix.cutRight] at hc ⊢
  omega
 have M:=Bevel.Tilt.Mix.raw_tile (n:=198) (w:=87) (cutFrame:=Bevel.Tilt.Mix.cutLeft) (L:=249) α h 147 (a:=a+1) (b:=b) (c:=c) (d:=d)
  (by omega) (by omega) (ok _ _ (by omega) (by omega) (by omega)) (by omega)
 have N:=Bevel.Tilt.Mix.raw_tile (n:=198) (w:=87) (cutFrame:=Bevel.Tilt.Mix.cutLeft) (L:=249) α (h+1) 147 (a:=a) (b:=b+1) (c:=c) (d:=d)
  (by omega) (by omega) (ok _ _ (by omega) (by omega) (by omega)) (by omega)
 have P:=Bevel.Tilt.Mix.raw_tile (n:=198) (w:=87) (cutFrame:=Bevel.Tilt.Mix.cutLeft) (L:=249) α (h+2) 147 (a:=a) (b:=b) (c:=c+1) (d:=d)
  (by omega) (by omega) (ok _ _ (by omega) (by omega) (by omega)) (by omega)
 have S:=Bevel.Tilt.Mix.raw_tile (n:=198) (w:=87) (cutFrame:=Bevel.Tilt.Mix.cutLeft) (L:=249) α (h+3) 147 (a:=a) (b:=b) (c:=c) (d:=d+1)
  (by omega) (by omega) (ok _ _ (by omega) (by omega) (by omega)) (by omega)
 have L:=Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.sub_mem _ M N) P) S
 rw[←map_sub,←map_add,←map_sub] at L
 convert L using 2
 simp only[Jet.raw,unitJet,pow_add,pow_one]
 unfold lead
 ring
theorem late(α:k)(h:ℕ)(ha:a+b+c+d≤197)(hw:b+2*c+3*d≤84)
  (hc:Bevel.Tilt.Mix.pass Bevel.Tilt.Mix.cutRight c d)(htop:a+b+c+d+(b+c+d)≤247):
  rhs α ((unitJet α).raw (h+4) a b c d)∈together α:=by
 have H:=from_left (spill α h ha hw hc htop)
 have G:=from_right (Bevel.Tilt.Mix.raw_tile (n:=197) (w:=84) (cutFrame:=Bevel.Tilt.Mix.cutRight) (L:=247) α h 142 ha hw hc htop)
 rw[up_val] at G
 have HH:=Submodule.add_mem _ H G
 rw[Prod.mk_add_mk,add_zero,zero_add] at HH
 rw[rhs_val]
 convert HH using 3
 simp only[unitJet,Jet.raw,pow_add]
 ring
theorem descend_targets(α:k):
  Bevel.Tilt.Mix.targets α 197 84 Bevel.Tilt.Mix.cutRight 247 147≤(together α).comap (descend α):=by
 apply Submodule.span_le.mpr
 rintro _ ⟨⟨⟨x,h⟩,hx⟩,rfl⟩
 rw[Bevel.Tilt.Mix.keys,mem_sigma,mem_range] at hx
 change descend α (col α 147 x h)∈together α
 by_cases hh:h<4
 · have H:(⟨x,h⟩:Σ _:Shape,ℕ)∈earlyKeys:=
    mem_sigma.mpr ⟨hx.1,mem_range.mpr (lt_min hh hx.2)⟩
   exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_range.mpr ⟨⟨_,H⟩,rfl⟩))
 obtain⟨hl,hw,hc,ht⟩:=Bevel.Tilt.Mix.tile.mp hx.1
 rw[deg_eq] at hl ht
 rw[ord_eq] at hw
 rw[col,descend_val,←Nat.sub_add_cancel (Nat.le_of_not_gt hh)]
 exact late α (h-4) hl hw hc ht
def signal(α β:k):Form k×Form k →ₗ[k] Pair α:=
 ((LinearMap.inl k _ _).comp (channel α β 147)).coprod
  ((descend α).comp (channel α β 147))
theorem signal_val(α β:k)(F G:Form k):
  signal α β (F,G) =
   (project α 147 (tube α β F+xx 3*tube α β G),project α 146 (tube α β G)):=by
 rw[map_add]
 change (((project α 147 (tube α β F),0):Pair α)+rhs α (tube α β G))=_
 rw[rhs_val,Prod.mk_add_mk,zero_add]
abbrev Left(k:Type) [Field k]:=Bevel.Tilt.Mix.facetCollect k 198 87 Bevel.Tilt.Mix.cutLeft 249 132023 (147*178295-0)
abbrev Right(k:Type) [Field k]:=Bevel.Tilt.Mix.facetCollect k 197 84 Bevel.Tilt.Mix.cutRight 247 132023 (147*178295-132023)
abbrev Both(k:Type) [Field k]:= ↥(Left k) × ↥(Right k)
def send(α β:k):Both k →ₗ[k] Pair α:=
 (signal α β).comp ((Left k).subtype.prodMap (Right k).subtype)
theorem sent(α β:k):
  (⊤ : Submodule k (Both k)).map (send α β)≤together α:=by
 rintro _ ⟨⟨F,G⟩,_,rfl⟩
 have L:=Bevel.Tilt.Mix.facetMapped α β 198 87 Bevel.Tilt.Mix.cutLeft 249 147 132023 (147*178295-0) ⟨F.1,F.2,rfl⟩
 have H:=Bevel.Tilt.Mix.facetMapped α β 197 84 Bevel.Tilt.Mix.cutRight 247 147 132023 (147*178295-132023) ⟨G.1,G.2,rfl⟩
 exact Submodule.add_mem _ (from_left L) (descend_targets α H)
theorem sent_bound(α β:k):
  finrank k ↥((⊤ : Submodule k (Both k)).map (send α β)) ≤
   Bevel.Tilt.Mix.bill 198 87 Bevel.Tilt.Mix.cutLeft 249 147+Bevel.Tilt.Mix.bill 197 84 Bevel.Tilt.Mix.cutRight 247 142+earlyKeys.card:=
 (Submodule.finrank_mono (sent α β)).trans (together_bound _)
theorem combined_surplus:
  Bevel.Tilt.Mix.volume 198 87 Bevel.Tilt.Mix.cutLeft 249 132023 (147*178295-0) +
   Bevel.Tilt.Mix.volume 197 84 Bevel.Tilt.Mix.cutRight 247 132023 (147*178295-132023) =
   262144*(Bevel.Tilt.Mix.bill 198 87 Bevel.Tilt.Mix.cutLeft 249 147+Bevel.Tilt.Mix.bill 197 84 Bevel.Tilt.Mix.cutRight 247 142+earlyKeys.card)+12171989257:=by
 have he:=early_count
 rw[Bevel.Tilt.Mix.nf6k,Bevel.Tilt.Mix.nf6o] at he
 rw[Bevel.Tilt.Mix.LeftVolume,Bevel.Tilt.Mix.RightVolume,Bevel.Tilt.Mix.nf52,Bevel.Tilt.Mix.nf6g]
 omega
private theorem pair_dimension{U V:Type} [AddCommGroup U][AddCommGroup V]
  [Module k U][Module k V][Module.Finite k U][Module.Finite k V]:
  finrank k (U×V)=finrank k U+finrank k V:=Module.finrank_prod
theorem interpolate{ι:Type} [Fintype ι](pin msg:ι→k)
  (hn:Fintype.card ι=262144):
  ∃F∈Left k, ∃G∈Right k,(F≠0∨G≠0) ∧
   ∀i,lineX (pin i)^147∣tube (pin i) (msg i) F+xx 3*tube (pin i) (msg i) G ∧
    lineX (pin i)^146∣tube (pin i) (msg i) G:=by
 by_contra he
 have hk (x:Both k) (_:x∈(⊤ : Submodule k (Both k)))
   (hx:∀i,send (pin i) (msg i) x=0):x∈(⊥ : Submodule k (Both k)):=by
  refine(Submodule.mem_bot k).mpr ?_
  by_contra h₀
  apply he
  refine⟨x.1.1,x.1.2,x.2.1,x.2.2,?_,?_⟩
  · by_contra! h
    exact h₀ (Prod.ext (Subtype.ext h.1) (Subtype.ext h.2))
  intro i
  have H:=hx i
  change signal (pin i) (msg i) (x.1.val,x.2.val)=0 at H
  rwa[signal_val,Prod.mk_eq_zero,project_zero,project_zero] at H
 let:∀i:ι,Module k (Pair (pin i)):=fun i=>inferInstanceAs (Module k (Pair (pin i)))
 have H:=simultaneous (k:=k) (M:=Both k) (V:=⊤) (W:=⊥) (I:=ι) (P:=fun i=>Pair (pin i)) (fun i=>send (pin i) (msg i)) hk
 have h₀:finrank k (Both k) =
   Bevel.Tilt.Mix.volume 198 87 Bevel.Tilt.Mix.cutLeft 249 132023 (147*178295-0) +
   Bevel.Tilt.Mix.volume 197 84 Bevel.Tilt.Mix.cutRight 247 132023 (147*178295-132023):=by
  exact(pair_dimension (k:=k) (U:=↥(Left k)) (V:=↥(Right k))).trans
   (congrArg₂ Nat.add (series_dim k (Bevel.Tilt.Mix.tiles 198 87 Bevel.Tilt.Mix.cutLeft 249) (fun x=>147*178295-0-132023*x.degree))
    (series_dim k (Bevel.Tilt.Mix.tiles 197 84 Bevel.Tilt.Mix.cutRight 247) (fun x=>147*178295-132023-132023*x.degree)))
 rw[finrank_bot,Nat.add_zero,finrank_top,h₀,combined_surplus] at H
 have ht:=H.trans (sum_le_sum (fun i _=>sent_bound (pin i) (msg i)))
 rw[sum_const,card_univ,hn,smul_eq_mul] at ht
 omega
open ProximityPrize.Benchmark Koala73.Protocol
variable{fam:Family}{ρ:K →+* k}{z:K}
variable{P:Polynomial k}
def last(P:Polynomial k):=Polynomial.derivative (state P 3)
theorem higher(α:k)(P:Polynomial k):
  localX α^5∣4*defect (localX α) (Polynomial.C (P.eval α)) (state P)+localX α^4*last P:=by
 induction P using Polynomial.induction_on with
 | C x=>simp[last,defect,state]
 | add P Q hp hq=>
  convert dvd_add hp hq using 1
  simp only[last,Polynomial.eval_add,state_add,defect,map_add,Pi.add_apply]
  ring
 | monomial n x hp=>
  generalize he:Polynomial.C x*Polynomial.X^n=P at hp
  rw[pow_succ _ n,←mul_assoc,he,Polynomial.eval_mul,Polynomial.eval_X]
  have h:4*defect (localX α) (Polynomial.C (P.eval α*α)) (state (P*Polynomial.X)) +
    localX α^4*last (P*Polynomial.X)=Polynomial.C α *
    (4*defect (localX α) (Polynomial.C (P.eval α)) (state P)+localX α^4*last P) +
    localX α^5*last P:=by
   rw[last,last,state_mul]
   simp only[defect,tick,Matrix.cons_val,Pi.add_apply,localX,map_mul,
    Polynomial.derivative_add,Polynomial.derivative_mul,Polynomial.derivative_X,state,
    Polynomial.derivative_ofNat]
   ring
  rw[h]
  exact dvd_add (dvd_mul_of_dvd_right hp _) (dvd_mul_right ..)
variable[CharP k 2130706433]
theorem read_four(hp:P.eval α=β)
  (hF:lineX α^147∣tube α β F+xx 3*tube α β G)
  (hG:lineX α^146∣tube α β G):
  localX α^147∣24*eval (state P) F-last P*eval (state P) G:=by
 subst β
 obtain⟨y,h₁,h₂,h₃,h₄⟩:=
  (state_moves α P).output (six_unit (RingHom.id (Polynomial k)))
 have ht (U:Form k):eval y (tube α (P.eval α) U)=eval (state P) U:=by
  induction U using MvPolynomial.induction_on with
  | C p=>rw[tube_C,eval_C,eval_C]
  | add U V h k=>rw[map_add,map_add,map_add,h,k]
  | mul_X U i ih=>
   rw[map_mul,map_mul,map_mul,ih,tube_X,eval_X]
   congr 1
   fin_cases i<;>simp[lead,lineX,eval_C,eval_X,h₁,h₂,h₃,h₄]
 have h:=higher α P
 rw[defect,h₁,h₂,h₃,h₄,show localX α^5=localX α^4*localX α by ring] at h
 have he:localX α∣24*y 3+last P:=by
  apply(mul_dvd_mul_iff_left (pow_ne_zero 4 (show localX α≠0 from Polynomial.X_sub_C_ne_zero α))).mp
  convert h using 1
  ring
 have hy:=map_dvd (eval y) hF
 rw[map_pow,lineX,eval_C,map_add,map_mul,ht,ht,eval_X] at hy
 have hh:=mul_dvd_mul he (read_order (P:=P) rfl hG)
 rw[←pow_succ'] at hh
 convert dvd_sub (dvd_mul_of_dvd_right hy 24) hh using 1
 ring
theorem vanishing(ρ:K →+* k)(fam:Family)(fit:Fits fam 132023)
  (hF:altitude 132023 F<147*178295)
  (hG:altitude 132023 G<147*178295-132023)
  (h:∀i,lineX (grid ρ i)^147∣tube (grid ρ i) (word ρ fam i) F +
    xx 3*tube (grid ρ i) (word ρ fam i) G ∧
    lineX (grid ρ i)^146∣tube (grid ρ i) (word ρ fam i) G)
  {z:K}(hz:z∈fam.labels):
  let P:=(fam.g z).map ρ
  24*eval (state P) F=last P*eval (state P) G:=by
 intro P
 have hd:P.natDegree≤132023:=(Polynomial.natDegree_map_le ..).trans (fit z hz)
 have he:(last P).natDegree≤132023:=
  (Polynomial.natDegree_derivative_le ..).trans ((Nat.sub_le ..).trans (state_deg hd 3))
 by_contra ht
 obtain⟨s,hs,hq⟩:=chosen ρ fam hz
 have hb:=roots_bound (J:=s) (μ:=fun _=>147) (grid_inj ρ) (sub_ne_zero.mpr ht)
  (fun i hi=>read_four (hq i hi) (h i).1 (h i).2)
 rw[sum_const,hs,smul_eq_mul] at hb
 have ha:=Polynomial.natDegree_sub_le (24*eval (state P) F) (last P*eval (state P) G)
 have h1:=Polynomial.natDegree_mul_le (p:=(24:Polynomial k)) (q:=eval (state P) F)
 have h2:=Polynomial.natDegree_mul_le (p:=last P) (q:=eval (state P) G)
 have h3:=read_degree hd F
 have h4:=read_degree hd G
 have h₀:(24:Polynomial k).natDegree=0:=by
  rw[←map_ofNat (Polynomial.C (R:=k)),Polynomial.natDegree_C]
 omega
structure Result(ρ:K →+* k) (fam:Family) (F G:Form k):Prop where
 live:F≠0∨G≠0
 left:F.totalDegree≤198∧Raw.index F≤87
 right:G.totalDegree≤197∧Raw.index G≤84
 fh:altitude 132023 F<147*178295
 gh:altitude 132023 G<147*178295-132023
 hits:∀z∈fam.labels,let P:=(fam.g z).map ρ
  24*eval (state P) F=last P*eval (state P) G
theorem exists_equation(ρ:K →+* k)(fam:Family)(fit:Fits fam 132023):
  ∃F G,Result ρ fam F G:=by
 obtain⟨F,hF,G,hG,ne,hit⟩:=interpolate (grid ρ) (word ρ fam) IRSProfile.card_index
 obtain⟨hf,ha⟩:=(physical_iff (by decide:0<147*178295-0)).mp (Bevel.Tilt.Mix.facetPhysical (cutFrame:=Bevel.Tilt.Mix.cutLeft) (by decide:24≤24) hF)
 obtain⟨hg,hb⟩:=(physical_iff (by decide:0<147*178295-132023)).mp (Bevel.Tilt.Mix.facetPhysical (cutFrame:=Bevel.Tilt.Mix.cutRight) (by decide:23≤23) hG)
 exact⟨F,G,ne,full_box.mp (box_mono le_rfl le_rfl (by decide:24≤87) hf),
  full_box.mp (box_mono le_rfl le_rfl (by decide:23≤84) hg),
  ha,hb,fun _ hz=>vanishing ρ fam fit ha hb hit hz⟩
end Aster71.Contact.JointSeed.FourthLow
end
end

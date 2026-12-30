import ProximityPrize.SubmissionLower.PriceRead116
import ProximityPrize.SubmissionLower.CornerForest16
import ProximityPrize.SubmissionLower.FarePoint7112
import ProximityPrize.SubmissionLower.PeakCoupons7114
set_option Elab.async false
set_option linter.all false
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Iris71.Certificate.Corridor.Auction.Corner16
open Iris71.Dual Iris71.Certificate.Corridor.Auction.Peak Iris71.Certificate.Corridor.Auction.Corner16
set_option maxHeartbeats 50000000
set_option maxRecDepth 72000

def rootOf (k : ℕ) := if k=4 then 0 else if k=5 then 39 else if k=6 then 518 else 1175

structure Subflags (a b : ℕ) : Prop where
  back : a.testBit 1 = true → b.testBit 1 = true
  front : a.testBit 2 = true → b.testBit 2 = true
  pair : a.testBit 3 = true → b.testBit 3 = true

def nodeBelow (i j : ℕ) :=
  j < 9920 ∧ (boundsCorner i).coarser (boundsCorner j) ∧
  ((flagsCorner i).testBit 1 = true → (flagsCorner j).testBit 1 = true) ∧
  ((flagsCorner i).testBit 2 = true → (flagsCorner j).testBit 2 = true) ∧
  ((flagsCorner i).testBit 3 = true → (flagsCorner j).testBit 3 = true)

instance (i j : ℕ) : Decidable (nodeBelow i j) := by unfold nodeBelow; infer_instance
def orderly (i : ℕ) : Bool :=
  decide ((boundsCorner i).ready ∧ ((boundsCorner i).l ≠ 0 →
    nodeBelow i (boundsCorner i).l ∧ nodeBelow i (boundsCorner i).r))
private theorem sortedPeakjoin (p n : ℕ)
    (u : allN p orderly = true) (v : allN n (fun j => orderly (p+j)) = true) :
    allN (p+n) orderly = true := by
  refine allN_eq.mpr ?_
  intro j hj
  by_cases h : j < p
  · exact allN_eq.mp u j h
  have hx := allN_eq.mp v (j-p) (by omega)
  rwa [show p+(j-p) = j by omega] at hx
private theorem sortedPeakup0 : allN 0 orderly = true := by decide +kernel
private theorem sortedPeakup256 : allN 256 orderly = true := sortedPeakjoin 0 256 sortedPeakup0 (by decide +kernel)
private theorem sortedPeakup512 : allN 512 orderly = true := sortedPeakjoin 256 256 sortedPeakup256 (by decide +kernel)
private theorem sortedPeakup768 : allN 768 orderly = true := sortedPeakjoin 512 256 sortedPeakup512 (by decide +kernel)
private theorem sortedPeakup1024 : allN 1024 orderly = true := sortedPeakjoin 768 256 sortedPeakup768 (by decide +kernel)
private theorem sortedPeakup1280 : allN 1280 orderly = true := sortedPeakjoin 1024 256 sortedPeakup1024 (by decide +kernel)
private theorem sortedPeakup1536 : allN 1536 orderly = true := sortedPeakjoin 1280 256 sortedPeakup1280 (by decide +kernel)
private theorem sortedPeakup1792 : allN 1792 orderly = true := sortedPeakjoin 1536 256 sortedPeakup1536 (by decide +kernel)
private theorem sortedPeakup2048 : allN 2048 orderly = true := sortedPeakjoin 1792 256 sortedPeakup1792 (by decide +kernel)
private theorem sortedPeakup2304 : allN 2304 orderly = true := sortedPeakjoin 2048 256 sortedPeakup2048 (by decide +kernel)
private theorem sortedPeakup2560 : allN 2560 orderly = true := sortedPeakjoin 2304 256 sortedPeakup2304 (by decide +kernel)
private theorem sortedPeakup2816 : allN 2816 orderly = true := sortedPeakjoin 2560 256 sortedPeakup2560 (by decide +kernel)
private theorem sortedPeakup3072 : allN 3072 orderly = true := sortedPeakjoin 2816 256 sortedPeakup2816 (by decide +kernel)
private theorem sortedPeakup3328 : allN 3328 orderly = true := sortedPeakjoin 3072 256 sortedPeakup3072 (by decide +kernel)
private theorem sortedPeakup3584 : allN 3584 orderly = true := sortedPeakjoin 3328 256 sortedPeakup3328 (by decide +kernel)
private theorem sortedPeakup3840 : allN 3840 orderly = true := sortedPeakjoin 3584 256 sortedPeakup3584 (by decide +kernel)
private theorem sortedPeakup4096 : allN 4096 orderly = true := sortedPeakjoin 3840 256 sortedPeakup3840 (by decide +kernel)
private theorem sortedPeakup4352 : allN 4352 orderly = true := sortedPeakjoin 4096 256 sortedPeakup4096 (by decide +kernel)
private theorem sortedPeakup4608 : allN 4608 orderly = true := sortedPeakjoin 4352 256 sortedPeakup4352 (by decide +kernel)
private theorem sortedPeakup4864 : allN 4864 orderly = true := sortedPeakjoin 4608 256 sortedPeakup4608 (by decide +kernel)
private theorem sortedPeakup5120 : allN 5120 orderly = true := sortedPeakjoin 4864 256 sortedPeakup4864 (by decide +kernel)
private theorem sortedPeakup5376 : allN 5376 orderly = true := sortedPeakjoin 5120 256 sortedPeakup5120 (by decide +kernel)
private theorem sortedPeakup5632 : allN 5632 orderly = true := sortedPeakjoin 5376 256 sortedPeakup5376 (by decide +kernel)
private theorem sortedPeakup5888 : allN 5888 orderly = true := sortedPeakjoin 5632 256 sortedPeakup5632 (by decide +kernel)
private theorem sortedPeakup6144 : allN 6144 orderly = true := sortedPeakjoin 5888 256 sortedPeakup5888 (by decide +kernel)
private theorem sortedPeakup6400 : allN 6400 orderly = true := sortedPeakjoin 6144 256 sortedPeakup6144 (by decide +kernel)
private theorem sortedPeakup6656 : allN 6656 orderly = true := sortedPeakjoin 6400 256 sortedPeakup6400 (by decide +kernel)
private theorem sortedPeakup6912 : allN 6912 orderly = true := sortedPeakjoin 6656 256 sortedPeakup6656 (by decide +kernel)
private theorem sortedPeakup7168 : allN 7168 orderly = true := sortedPeakjoin 6912 256 sortedPeakup6912 (by decide +kernel)
private theorem sortedPeakup7424 : allN 7424 orderly = true := sortedPeakjoin 7168 256 sortedPeakup7168 (by decide +kernel)
private theorem sortedPeakup7680 : allN 7680 orderly = true := sortedPeakjoin 7424 256 sortedPeakup7424 (by decide +kernel)
private theorem sortedPeakup7936 : allN 7936 orderly = true := sortedPeakjoin 7680 256 sortedPeakup7680 (by decide +kernel)
private theorem sortedPeakup8192 : allN 8192 orderly = true := sortedPeakjoin 7936 256 sortedPeakup7936 (by decide +kernel)
private theorem sortedPeakup8448 : allN 8448 orderly = true := sortedPeakjoin 8192 256 sortedPeakup8192 (by decide +kernel)
private theorem sortedPeakup8704 : allN 8704 orderly = true := sortedPeakjoin 8448 256 sortedPeakup8448 (by decide +kernel)
private theorem sortedPeakup8960 : allN 8960 orderly = true := sortedPeakjoin 8704 256 sortedPeakup8704 (by decide +kernel)
private theorem sortedPeakup9216 : allN 9216 orderly = true := sortedPeakjoin 8960 256 sortedPeakup8960 (by decide +kernel)
private theorem sortedPeakup9472 : allN 9472 orderly = true := sortedPeakjoin 9216 256 sortedPeakup9216 (by decide +kernel)
private theorem sortedPeakup9728 : allN 9728 orderly = true := sortedPeakjoin 9472 256 sortedPeakup9472 (by decide +kernel)
private theorem sortedPeakup9920 : allN 9920 orderly = true := sortedPeakjoin 9728 192 sortedPeakup9728 (by decide +kernel)
theorem sortedPeak : allN 9920 orderly = true := sortedPeakup9920

theorem child {x y : ℕ} (h : Path boundsCorner x y) (hy : y < 9920) :
    (boundsCorner y).ready ∧ (boundsCorner y).coarser (boundsCorner x) ∧
    Subflags (flagsCorner y) (flagsCorner x) := by
  have sound (i : ℕ) (hi : i < 9920) := of_decide_eq_true (allN_eq.mp sortedPeak i hi)
  have step {a b : ℕ} (ha : a < 9920) (p : nodeBelow a b)
      (ih : b < 9920 → (boundsCorner b).ready ∧ (boundsCorner b).coarser (boundsCorner x) ∧
        Subflags (flagsCorner b) (flagsCorner x)) :
      (boundsCorner a).ready ∧ (boundsCorner a).coarser (boundsCorner x) ∧
        Subflags (flagsCorner a) (flagsCorner x) := by
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := p
    obtain ⟨_,u,v⟩ := ih h₁
    exact ⟨(sound a ha).1,h₂.trans u,v.back ∘ h₃,v.front ∘ h₄,v.pair ∘ h₅⟩
  induction h with
  | leaf _ => exact ⟨(sound x hy).1,by unfold Bounds.coarser; simp,fun h => h,fun h => h,fun h => h⟩
  | left hl _ ih => exact step hy (((sound _ hy).2 hl).1) ih
  | right hl _ ih => exact step hy (((sound _ hy).2 hl).2) ih
end Iris71.Certificate.Corridor.Auction.Corner16
end
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
noncomputable section
namespace Iris71.Certificate.Corridor.Auction.Port.Corner16
open Iris71.Certificate.Corridor.Auction.Corner16 Iris71.Certificate.Corridor.Auction.Port.Peak
open Iris71.Geo Iris71.Geo.Radial Iris71.Dual Iris71.Certificate.Corridor.Auction.Peak
set_option maxHeartbeats 50000000
set_option maxRecDepth 72000

def discount (r : Ticket) :=
  if r.x = 5 ∧ r.y = 1 ∧ r.ah ≤ 900 ∧ r.bh ≤ 2 then min r.rate 6000000000
  else if r.x = 4 ∧ r.y = 1 then min r.rate ((392000*(2130706433*r.bh+30100)+9999999)/10000000)
  else if r.x = 5 ∧ r.y = 1 ∧ r.bh ≤ 80 then
    min r.rate (Quintic.Catalog.charge true r.ah r.bh*10000000)
  else if r.x = 6 ∧ r.y = 1 ∧ r.bh ≤ 24 then
    min r.rate (Sextic.Catalog.charge r.ah*10000000)
  else if r.x = 4 ∧ r.y = 2 then min r.rate ((100000*(2130706433*r.bh+4011010)+826400000000000+9999999)/10000000)
  else if r.x = 5 ∧ r.y = 2 then min r.rate ((1800000*(2130706433*r.bh+4011010)+826400000000000+9999999)/10000000)
  else r.rate

def five (r : Ticket) := r.x = 5 ∧ r.y = 1 ∧ r.bl = 58 ∧ r.bh = 100
def six (r : Ticket) := r.x = 6 ∧ r.y = 1 ∧ r.bh ≤ 24 ∧ r.al = 81 ∧ r.ah = 8800
instance (r : Ticket) : Decidable (five r) := by unfold five; infer_instance
instance (r : Ticket) : Decidable (six r) := by unfold six; infer_instance

def traverse (ok : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0,_,_ => false
  | d+1,j,m =>
    let u := Iris71.Certificate.Corridor.Auction.Peak.boundsCorner j
    if u.l = 0 then ok j else
    traverse ok d (if m%2=0 then u.l else u.r) (m/2)

def visible (f : ℕ) (r : Ticket) :=
  (f.testBit 1 = true → 500 ≤ r.al) ∧
  (f.testBit 2 = true → 1 ≤ r.y ∧ (1 ≤ r.x ∧ 18 ≤ r.bl ∨ 2 ≤ r.x ∧ 14 ≤ r.bl ∨
    3 ≤ r.x ∧ 10 ≤ r.bl ∨ 4 ≤ r.x ∧ 6 ≤ r.bl)) ∧
  (f.testBit 3 = true → r.x = 4 ∧ r.y = 2)
instance (f : ℕ) (r : Ticket) : Decidable (visible f r) := by unfold visible; infer_instance
def takePath (r : Ticket) (m : ℕ) :=
  traverse (fun j => test (Iris71.Certificate.Corridor.Auction.Peak.boundsCorner j) {r with rate := discount r} 14974 &&
    decide (visible (flagsCorner j) r)) 16 (rootOf (4+m%4)) (m/4)

def alternative (r : Ticket) (m : ℕ) :=
  if five r then takePath {r with bh := 80} (m%65536) && takePath {r with bl := 81} (m/65536)
  else if six r then
    takePath {r with ah := 900} (m%65536) &&
    takePath {r with al := 901,ah := 3000} (m/65536%65536) &&
    takePath {r with al := 3001,ah := 6000} (m/65536/65536%65536) &&
    takePath {r with al := 6001} (m/65536/65536/65536)
  else takePath r m
def direction (i : ℕ) := (entry 15 B16.x1) i + 65536*(entry 47 B16.x3) i
def switch (i : ℕ) := alternative (offer i) (direction i)
private theorem trafficjoin (p n : ℕ)
    (u : allN p switch = true) (v : allN n (fun j => switch (p+j)) = true) :
    allN (p+n) switch = true := by
  refine allN_eq.mpr ?_
  intro j hj
  by_cases h : j < p
  · exact allN_eq.mp u j h
  have hx := allN_eq.mp v (j-p) (by omega)
  rwa [show p+(j-p) = j by omega] at hx
private theorem trafficup0 : allN 0 switch = true := by decide +kernel
private theorem trafficup96 : allN 96 switch = true := trafficjoin 0 96 trafficup0 (by decide +kernel)
private theorem trafficup192 : allN 192 switch = true := trafficjoin 96 96 trafficup96 (by decide +kernel)
private theorem trafficup288 : allN 288 switch = true := trafficjoin 192 96 trafficup192 (by decide +kernel)
private theorem trafficup384 : allN 384 switch = true := trafficjoin 288 96 trafficup288 (by decide +kernel)
private theorem trafficup480 : allN 480 switch = true := trafficjoin 384 96 trafficup384 (by decide +kernel)
private theorem trafficup576 : allN 576 switch = true := trafficjoin 480 96 trafficup480 (by decide +kernel)
private theorem trafficup672 : allN 672 switch = true := trafficjoin 576 96 trafficup576 (by decide +kernel)
private theorem trafficup768 : allN 768 switch = true := trafficjoin 672 96 trafficup672 (by decide +kernel)
private theorem trafficup864 : allN 864 switch = true := trafficjoin 768 96 trafficup768 (by decide +kernel)
private theorem trafficup960 : allN 960 switch = true := trafficjoin 864 96 trafficup864 (by decide +kernel)
private theorem trafficup1056 : allN 1056 switch = true := trafficjoin 960 96 trafficup960 (by decide +kernel)
private theorem trafficup1152 : allN 1152 switch = true := trafficjoin 1056 96 trafficup1056 (by decide +kernel)
private theorem trafficup1248 : allN 1248 switch = true := trafficjoin 1152 96 trafficup1152 (by decide +kernel)
private theorem trafficup1344 : allN 1344 switch = true := trafficjoin 1248 96 trafficup1248 (by decide +kernel)
private theorem trafficup1440 : allN 1440 switch = true := trafficjoin 1344 96 trafficup1344 (by decide +kernel)
private theorem trafficup1536 : allN 1536 switch = true := trafficjoin 1440 96 trafficup1440 (by decide +kernel)
private theorem trafficup1632 : allN 1632 switch = true := trafficjoin 1536 96 trafficup1536 (by decide +kernel)
private theorem trafficup1728 : allN 1728 switch = true := trafficjoin 1632 96 trafficup1632 (by decide +kernel)
private theorem trafficup1824 : allN 1824 switch = true := trafficjoin 1728 96 trafficup1728 (by decide +kernel)
private theorem trafficup1920 : allN 1920 switch = true := trafficjoin 1824 96 trafficup1824 (by decide +kernel)
private theorem trafficup2016 : allN 2016 switch = true := trafficjoin 1920 96 trafficup1920 (by decide +kernel)
private theorem trafficup2112 : allN 2112 switch = true := trafficjoin 2016 96 trafficup2016 (by decide +kernel)
private theorem trafficup2208 : allN 2208 switch = true := trafficjoin 2112 96 trafficup2112 (by decide +kernel)
private theorem trafficup2304 : allN 2304 switch = true := trafficjoin 2208 96 trafficup2208 (by decide +kernel)
private theorem trafficup2400 : allN 2400 switch = true := trafficjoin 2304 96 trafficup2304 (by decide +kernel)
private theorem trafficup2496 : allN 2496 switch = true := trafficjoin 2400 96 trafficup2400 (by decide +kernel)
private theorem trafficup2592 : allN 2592 switch = true := trafficjoin 2496 96 trafficup2496 (by decide +kernel)
private theorem trafficup2688 : allN 2688 switch = true := trafficjoin 2592 96 trafficup2592 (by decide +kernel)
private theorem trafficup2784 : allN 2784 switch = true := trafficjoin 2688 96 trafficup2688 (by decide +kernel)
private theorem trafficup2880 : allN 2880 switch = true := trafficjoin 2784 96 trafficup2784 (by decide +kernel)
private theorem trafficup2976 : allN 2976 switch = true := trafficjoin 2880 96 trafficup2880 (by decide +kernel)
private theorem trafficup3072 : allN 3072 switch = true := trafficjoin 2976 96 trafficup2976 (by decide +kernel)
private theorem trafficup3168 : allN 3168 switch = true := trafficjoin 3072 96 trafficup3072 (by decide +kernel)
private theorem trafficup3264 : allN 3264 switch = true := trafficjoin 3168 96 trafficup3168 (by decide +kernel)
private theorem trafficup3360 : allN 3360 switch = true := trafficjoin 3264 96 trafficup3264 (by decide +kernel)
private theorem trafficup3456 : allN 3456 switch = true := trafficjoin 3360 96 trafficup3360 (by decide +kernel)
private theorem trafficup3552 : allN 3552 switch = true := trafficjoin 3456 96 trafficup3456 (by decide +kernel)
private theorem trafficup3648 : allN 3648 switch = true := trafficjoin 3552 96 trafficup3552 (by decide +kernel)
private theorem trafficup3744 : allN 3744 switch = true := trafficjoin 3648 96 trafficup3648 (by decide +kernel)
private theorem trafficup3840 : allN 3840 switch = true := trafficjoin 3744 96 trafficup3744 (by decide +kernel)
private theorem trafficup3936 : allN 3936 switch = true := trafficjoin 3840 96 trafficup3840 (by decide +kernel)
private theorem trafficup4032 : allN 4032 switch = true := trafficjoin 3936 96 trafficup3936 (by decide +kernel)
private theorem trafficup4128 : allN 4128 switch = true := trafficjoin 4032 96 trafficup4032 (by decide +kernel)
private theorem trafficup4224 : allN 4224 switch = true := trafficjoin 4128 96 trafficup4128 (by decide +kernel)
private theorem trafficup4320 : allN 4320 switch = true := trafficjoin 4224 96 trafficup4224 (by decide +kernel)
private theorem trafficup4416 : allN 4416 switch = true := trafficjoin 4320 96 trafficup4320 (by decide +kernel)
private theorem trafficup4512 : allN 4512 switch = true := trafficjoin 4416 96 trafficup4416 (by decide +kernel)
private theorem trafficup4608 : allN 4608 switch = true := trafficjoin 4512 96 trafficup4512 (by decide +kernel)
private theorem trafficup4704 : allN 4704 switch = true := trafficjoin 4608 96 trafficup4608 (by decide +kernel)
private theorem trafficup4800 : allN 4800 switch = true := trafficjoin 4704 96 trafficup4704 (by decide +kernel)
private theorem trafficup4873 : allN 4873 switch = true := trafficjoin 4800 73 trafficup4800 (by decide +kernel)
theorem traffic : allN 4873 switch = true := trafficup4873
def cornerBand0 : Ticket := ⟨6,6,1,1,1,12,16332291022⟩
theorem edgeCorner0 : traverse (fun j => test (Iris71.Certificate.Corridor.Auction.Peak.boundsCorner j) cornerBand0 14974 &&
    decide (visible (flagsCorner j) cornerBand0)) 16 (rootOf 7) 8123 = true := by decide +kernel
def cornerBand1 : Ticket := ⟨6,6,1,1,13,24,19975565569⟩
theorem edgeCorner1 : traverse (fun j => test (Iris71.Certificate.Corridor.Auction.Peak.boundsCorner j) cornerBand1 14974 &&
    decide (visible (flagsCorner j) cornerBand1)) 16 (rootOf 7) 3315 = true := by decide +kernel
def cornerBand2 : Ticket := ⟨6,6,1,1,25,32,21807645304⟩
theorem edgeCorner2 : traverse (fun j => test (Iris71.Certificate.Corridor.Auction.Peak.boundsCorner j) cornerBand2 14974 &&
    decide (visible (flagsCorner j) cornerBand2)) 16 (rootOf 7) 7923 = true := by decide +kernel
def cornerBand3 : Ticket := ⟨6,6,1,1,33,46,22601100329⟩
theorem edgeCorner3 : traverse (fun j => test (Iris71.Certificate.Corridor.Auction.Peak.boundsCorner j) cornerBand3 14974 &&
    decide (visible (flagsCorner j) cornerBand3)) 16 (rootOf 7) 4083 = true := by decide +kernel
def cornerBand4 : Ticket := ⟨6,6,1,1,47,60,24893849058⟩
theorem edgeCorner4 : traverse (fun j => test (Iris71.Certificate.Corridor.Auction.Peak.boundsCorner j) cornerBand4 14974 &&
    decide (visible (flagsCorner j) cornerBand4)) 16 (rootOf 7) 1715 = true := by decide +kernel
def cornerBand5 : Ticket := ⟨6,6,1,1,61,61,26500000000⟩
theorem edgeCorner5 : traverse (fun j => test (Iris71.Certificate.Corridor.Auction.Peak.boundsCorner j) cornerBand5 14974 &&
    decide (visible (flagsCorner j) cornerBand5)) 16 (rootOf 7) 1577 = true := by decide +kernel
def band19 : Ticket := ⟨17,1,1,1,1,1,26500000000⟩
theorem edge19 : traverse (fun j => test (Iris71.Certificate.Corridor.Auction.Peak.boundsCorner j) band19 14974 &&
    decide (visible (flagsCorner j) band19 ∧ 21 ≤ (Iris71.Certificate.Corridor.Auction.Peak.boundsCorner j).tick)) 16 (rootOf 7) 361 = true := by decide +kernel
def band20 : Ticket := ⟨18,1,1,1,1,1,26500000000⟩
theorem edge20 : traverse (fun j => test (Iris71.Certificate.Corridor.Auction.Peak.boundsCorner j) band20 14974 &&
    decide (visible (flagsCorner j) band20 ∧ 22 ≤ (Iris71.Certificate.Corridor.Auction.Peak.boundsCorner j).tick)) 16 (rootOf 7) 713 = true := by decide +kernel
def band21 : Ticket := ⟨19,1,1,1,1,1,26500000000⟩
theorem edge21 : traverse (fun j => test (Iris71.Certificate.Corridor.Auction.Peak.boundsCorner j) band21 14974 &&
    decide (visible (flagsCorner j) band21 ∧ 23 ≤ (Iris71.Certificate.Corridor.Auction.Peak.boundsCorner j).tick)) 16 (rootOf 7) 51 = true := by decide +kernel
def band22 : Ticket := ⟨20,1,1,1,1,1,26500000000⟩
theorem edge22 : traverse (fun j => test (Iris71.Certificate.Corridor.Auction.Peak.boundsCorner j) band22 14974 &&
    decide (visible (flagsCorner j) band22 ∧ 24 ≤ (Iris71.Certificate.Corridor.Auction.Peak.boundsCorner j).tick)) 16 (rootOf 7) 3747 = true := by decide +kernel
def band23 : Ticket := ⟨21,1,1,1,1,1,26500000000⟩
theorem edge23 : traverse (fun j => test (Iris71.Certificate.Corridor.Auction.Peak.boundsCorner j) band23 14974 &&
    decide (visible (flagsCorner j) band23 ∧ 25 ≤ (Iris71.Certificate.Corridor.Auction.Peak.boundsCorner j).tick)) 16 (rootOf 7) 99 = true := by decide +kernel
def band24 : Ticket := ⟨22,1,1,1,1,1,26500000000⟩
theorem edge24 : traverse (fun j => test (Iris71.Certificate.Corridor.Auction.Peak.boundsCorner j) band24 14974 &&
    decide (visible (flagsCorner j) band24 ∧ 26 ≤ (Iris71.Certificate.Corridor.Auction.Peak.boundsCorner j).tick)) 16 (rootOf 7) 2547 = true := by decide +kernel
def band25 : Ticket := ⟨23,1,1,1,1,1,26500000000⟩
theorem edge25 : traverse (fun j => test (Iris71.Certificate.Corridor.Auction.Peak.boundsCorner j) band25 14974 &&
    decide (visible (flagsCorner j) band25 ∧ 27 ≤ (Iris71.Certificate.Corridor.Auction.Peak.boundsCorner j).tick)) 16 (rootOf 7) 577 = true := by decide +kernel
def band26 : Ticket := ⟨24,1,1,1,1,1,26500000000⟩
theorem edge26 : traverse (fun j => test (Iris71.Certificate.Corridor.Auction.Peak.boundsCorner j) band26 14974 &&
    decide (visible (flagsCorner j) band26 ∧ 28 ≤ (Iris71.Certificate.Corridor.Auction.Peak.boundsCorner j).tick)) 16 (rootOf 7) 8 = true := by decide +kernel
def outsideRow : Ticket := ⟨25,1,1,1,1,1,26500000000⟩
theorem outside : traverse (fun j => test (Iris71.Certificate.Corridor.Auction.Peak.boundsCorner j) (outsideRow) 14974 &&
    decide (visible (flagsCorner j) (outsideRow) ∧ (Iris71.Certificate.Corridor.Auction.Peak.boundsCorner j).z = 0)) 16 (rootOf 7) 0 = true := by decide +kernel
end Iris71.Certificate.Corridor.Auction.Port.Corner16
end
end
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Auction.Port.Corner16
open Iris71.Certificate.Corridor.Auction.Corner16 Iris71.Certificate.Corridor.Auction.Port.Peak
open Iris71.Geo Iris71.Geo.Radial Iris71.Dual Iris71.Certificate.Corridor.Auction.Peak
variable {x y a b c j d m : ℕ} {r : Ticket} {N : ℚ}
def OpenFlags (f x y a b : ℕ) : Prop :=
  (f.testBit 1 = true → 500 ≤ a) ∧
  (f.testBit 2 = true → 1 ≤ y ∧ (1 ≤ x ∧ 18 ≤ b ∨ 2 ≤ x ∧ 14 ≤ b ∨
    3 ≤ x ∧ 10 ≤ b ∨ 4 ≤ x ∧ 6 ≤ b)) ∧
  (f.testBit 3 = true → x = 4 ∧ y = 2)

def CoveredPeak (x y a b : ℕ) (N : ℚ) : Prop :=
  ∃ k i, 4 ≤ k ∧ k ≤ 7 ∧ Path Iris71.Certificate.Corridor.Auction.Peak.boundsCorner i (rootOf k) ∧
    Bid (Iris71.Certificate.Corridor.Auction.Peak.boundsCorner i) (14974/1000) x y a b N ∧ OpenFlags (flagsCorner i) x y a b

theorem traverse_ok {ok : ℕ → Bool} (q : traverse ok d j m = true) :
    ∃ i, Path Iris71.Certificate.Corridor.Auction.Peak.boundsCorner i j ∧ ok i = true := by
  induction d generalizing j m with
  | zero => contradiction
  | succ d ih =>
    simp only [traverse] at q
    split at q
    · exact ⟨j,Path.leaf (by assumption),q⟩
    rename_i h
    split at q
    · obtain ⟨i,p,he⟩ := ih q
      exact ⟨i,.left h p,he⟩
    obtain ⟨i,p,he⟩ := ih q
    exact ⟨i,.right h p,he⟩

theorem take_ok (h : takePath r m = true) (hc : r.covers x y a b)
    (hn : N ≤ val (discount r)) : CoveredPeak x y a b N := by
  obtain ⟨i,hp,ht⟩ := traverse_ok h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨u,he⟩ := test.sound ht.1
  have hf := hc.cls he
  obtain ⟨rfl,rfl,ha,_,hb,_⟩ := hc
  refine ⟨4+m%4,i,by omega,by omega,hp,?_,?_⟩
  · exact u.relax (by norm_num) (u.cls.trans hf.symm) le_rfl ha hb hn (.inr (.inl le_rfl))
  obtain ⟨v,w,t⟩ := ht.2
  refine ⟨fun h => (v h).trans ha,?_,t⟩
  intro h
  obtain ⟨s,k⟩ := w h
  exact ⟨s,by omega⟩

theorem choose_ok (h : alternative r m = true) (hc : r.covers x y a b) :
    ∃ t : Ticket, ∃ v : ℕ, takePath t v = true ∧ t.covers x y a b ∧ t.rate = r.rate := by
  obtain ⟨hx,hy,ha,ha',hb,hb'⟩ := hc
  unfold alternative at h
  split at h
  · rename_i p
    obtain ⟨_,_,hl,hu⟩ := p
    obtain ⟨c,d⟩ := Bool.and_eq_true_iff.mp h
    by_cases u : b ≤ 80
    · exact ⟨_,_,c,⟨hx,hy,ha,ha',hb,u⟩,rfl⟩
    exact ⟨_,_,d,⟨hx,hy,ha,ha',show 81 ≤ b by omega,hb'⟩,rfl⟩
  split at h
  · simp only [Bool.and_eq_true] at h
    by_cases u : a ≤ 900
    · exact ⟨_,_,h.1.1.1,⟨hx,hy,ha,u,hb,hb'⟩,rfl⟩
    by_cases v : a ≤ 3000
    · exact ⟨_,_,h.1.1.2,⟨hx,hy,show 901 ≤ a by omega,v,hb,hb'⟩,rfl⟩
    by_cases w : a ≤ 6000
    · exact ⟨_,_,h.1.2,⟨hx,hy,show 3001 ≤ a by omega,w,hb,hb'⟩,rfl⟩
    exact ⟨_,_,h.2,⟨hx,hy,show 6001 ≤ a by omega,ha',hb,hb'⟩,rfl⟩
  exact ⟨_,_,h,⟨hx,hy,ha,ha',hb,hb'⟩,rfl⟩

theorem transport (hj : j < desk0.book.size) (hc : (offer j).covers x y a b)
    (cost : ∀ r : Ticket, r.covers x y a b → r.rate = (offer j).rate → N ≤ val (discount r)) :
    CoveredPeak x y a b N := by
  have h : alternative (offer j) (direction j) = true := allN_eq.mp traffic j hj
  obtain ⟨r,m,hp,hr,hc⟩ := choose_ok h hc
  exact take_ok hp hr (cost _ hr hc)
end Iris71.Certificate.Corridor.Auction.Port.Corner16
end
end

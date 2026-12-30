import ProximityPrize.SubmissionLower.SummitJet7114
import ProximityPrize.SubmissionLower.Ribbon7112
import ProximityPrize.SubmissionLower.SummitKernel7114
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
noncomputable section
namespace Iris71.Certificate.Interval
open Iris71.Geo
def mGPeak : Motion :=
  ⟨3,(15058/1000),(179983597752/1332089297027),(88024/21672),(338774126868702/166511162128375),11,(1270500968659183/1000000000000000000),(3/100),Or.inl rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
def dGPeak : DualRate := ⟨1000000000000000000000,4061646363971945367294,2034543045273550709850,2179267973803466111035,23087332,10292183786498601,22587668,5981749139843208,1071133873950775359227,184958458661231882714,356659990800106885148⟩
theorem okGPeak : dGPeak.Valid mGPeak 100000000 (109/100) := by
  constructor <;> norm_num [dGPeak,mGPeak,rat]
def mHPeak : Motion :=
  ⟨4,(15058/1000),(179983597752/1332089297027),(88024/28896),(451698835824936/166511162128375),11,(1270500968659183/1000000000000000000),(303/10000),Or.inr rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
def dHPeak : DualRate := ⟨1000000000000000000000,3046234772978959025470,2034543045273550709850,2179267973803466111035,30783109,7719137839873951,30116891,4486311854882406,1071133873950775359227,246611278214975843619,837045816325883412154⟩
theorem okHPeak : dHPeak.Valid mHPeak 100000000 (109/100) := by
  constructor <;> norm_num [dHPeak,mHPeak,rat]
def strongPeak : Terms (15058/1000) where
  g := mGPeak
  h := mHPeak
  gl := dGPeak
  hl := dHPeak
  gc := by constructor <;> norm_num [mGPeak,baseProjection,topRate,Dual.V]
  hc := by constructor <;> norm_num [mHPeak,Projection.lens,topRate,Dual.V]
  gm := by norm_num [baseProjection,mGPeak]
  hm := by norm_num [Projection.lens,mHPeak]
  limits := rfl
  amount := rfl
  gv := by
    convert okGPeak using 1
    norm_num [Lens.cutoff,baseProjection,topRate,mGPeak]
  hv := by
    convert okHPeak using 1
    norm_num [Lens.cutoff,Projection.lens,topRate,mHPeak]
def mZPeak : Motion :=
  ⟨3,(15058/1000),(179983597752/1332089297027),(34265/10000),(338774126868702/166511162128375),11,(1270500968659183/1000000000000000000),(3/100),Or.inl rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
def dZPeak : DualRate := ⟨1000000000000000000000,3426500000000000000000,2034543045273550709850,2179267973803466111035,27366869,8682727294345276,22587668,5981749139843208,1071133873950775359227,184958458661231882714,356659990800106885148⟩
theorem okZPeak : dZPeak.Valid mZPeak 100000000 (baseProjection.cutoff mZPeak) := by
  constructor <;> norm_num [dZPeak,mZPeak,rat,Lens.cutoff,baseProjection,topRate]

def mGPeakB : MotionB := ⟨mGPeak, 1000/1000⟩
def dGPeakB : DualRateB := ⟨dGPeak, 1000⟩
theorem okGPeakB : dGPeakB.Valid mGPeakB 100000000 (109/100) := by
  constructor <;> norm_num [dGPeakB,dGPeak,mGPeakB,mGPeak,rat]

def mHPeakB : MotionB := ⟨mHPeak, 1000/1000⟩
def dHPeakB : DualRateB := ⟨dHPeak, 1000⟩
theorem okHPeakB : dHPeakB.Valid mHPeakB 100000000 (109/100) := by
  constructor <;> norm_num [dHPeakB,dHPeak,mHPeakB,mHPeak,rat]

def strongPeakB : TermsB (15058/1000) where
  g := mGPeakB
  h := mHPeakB
  gl := dGPeakB
  hl := dHPeakB
  gc := strongPeak.gc
  hc := strongPeak.hc
  gm := strongPeak.gm
  hm := strongPeak.hm
  limits := rfl
  amount := rfl
  gv := by
    convert okGPeakB using 1
    norm_num [Lens.cutoff,baseProjection,topRate,mGPeakB,mGPeak]
  hv := by
    convert okHPeakB using 1
    norm_num [Lens.cutoff,Projection.lens,topRate,mHPeakB,mHPeak]

def mZPeakB : MotionB := ⟨mZPeak, 1116/1000⟩
def dZPeakB : DualRateB := ⟨dZPeak, 1116⟩
theorem okZPeakB : dZPeakB.Valid mZPeakB 100000000 (baseProjection.cutoff mZPeakB.toMotion) := by
  constructor <;> norm_num [dZPeakB,dZPeak,mZPeakB,mZPeak,rat,Lens.cutoff,baseProjection,topRate]

end Iris71.Certificate.Interval
namespace Iris71.Certificate.Corridor.Auction.Peak
open Iris71.Geo Iris71.Certificate.Data Interval Ribbon.Store
structure Supply where
  n : ℕ
  z : ℕ → ℕ
  w : ℕ → ℕ
  token : ℕ → ℕ
  tick : ℕ → ℕ

def Supply.has (a : Supply) (z w factor j : ℕ) :=
  decide (j < a.n ∧ z ≤ a.z j ∧ factor*a.w j ≤ w)

def Supply.check (a : Supply) (i : Bin) (xx : ℕ → ℕ) :=
  allN a.n fun j =>
    Ribbon.SupplyFast.chargeOuterFast dgPeak i.gap 11372577 (a.z j) (a.w j) (a.token j) r4 p4 (maxClock i xx) u4 v4

theorem Supply.check_sound {a : Supply} {i : Bin} {xx : ℕ → ℕ}
    (h : a.check i xx = true) {j : ℕ} (hj : j < a.n) :
    chargeOuter dgPeak i.gap 11372577 (a.z j) (a.w j) (a.token j) r4 p4 (maxClock i xx) u4 v4 = true :=
  Ribbon.SupplyFast.chargeOuterFast_sound _ _ _ _ _ _ _ _ _ _ _ (allN_eq.mp h j hj)

def Supply.ticks (a : Supply) (p : Sheet) :=
  allN (p.n+1) fun j => a.has (p.tick j+1) (p.row j).C 1 (a.tick j)

structure Times where
  ranges : Rows
  dart : ℕ → ℕ

def Times.goalB (t : Times) (i : Bin) (s : Supply) (factor : ℕ) (c : Cards) (d : DualRateB) :=
  t.ranges.check 215000 i.stop fun j =>
    let z := t.ranges.z (j+1)
    let w := t.ranges.w j
    let m := t.dart j
    if factor*146000000000 < w then true
    else if m%2 = 0 then s.has z w factor (m/2)
    else c.supportsB d z w (m/2)

structure ManifestB where
  widths : ℕ → ℕ
  outer : Supply
  g_cards : Cards
  g0 : Trail
  h : Trail
  G : Trail
  H : Trail
  z : Cards
  base : Times
  front : Times
  side : Times
  fifth : Times

def ManifestB.choose (m : ManifestB) (slot : ℕ) : Times :=
  if slot=0 then m.base else if slot=1 then m.front else if slot=4 then m.fifth else m.side

def ManifestB.clock (m : ManifestB) (i : Bin) :=
  if i.lo = 0 then true else
  clockTable 1024 100000000 215000 i.gap (i.stop-215000) 170000 i.lo 200 fourthR twoThirds m.widths

def ManifestB.payable (m : ManifestB) (p : Sheet) :=
  p.rate.lots.all fun a => decide (a.slot ≤ 4) && a.affords (m.choose a.slot).ranges

structure StampedB (m : ManifestB) (i : Bin) (p : Sheet) : Prop where
  clock : m.clock i = true
  outer : m.outer.check i m.widths = true
  ticks : m.outer.ticks p = true
  baseCards : m.g_cards.okB (config i 2) 11372577 r3 p3 (maxClock i m.widths) = true
  baseTick : m.g0.testB i 11372577 2 Span.g 2 dg0PeakB r3 p3 m.widths p = true
  front : m.h.testB i 11372577 3 Span.h 1 dhPeakB r4 p4 m.widths p = true
  strong : m.G.testB i 11372577 2 Span.G 2 dGPeakB r3 p3 m.widths p = true
  high : m.H.testB i 11372577 3 Span.H 1 dHPeakB r4 p4 m.widths p = true
  fifth : m.z.okB (config i 2) 11372577 r3 p3 (maxClock i m.widths) = true
  fees : m.payable p = true
  g : m.base.goalB i m.outer 2 m.g_cards dgPeakB = true
  h : m.front.goalB i m.outer 1 m.h.cards dhPeakB = true
  side : m.side.goalB i m.outer 1 [] dgPeakB = true
  z : m.fifth.goalB i m.outer 2 m.z dZPeakB = true
end Iris71.Certificate.Corridor.Auction.Peak
end

noncomputable section
namespace Iris71.Certificate.Corridor.Auction.Peak.SwiftPeakBookB
open Ribbon.Store Iris71.Certificate.Corridor
set_option maxRecDepth 65536
def fastRead (bits packet i : Nat) : Nat :=
  Nat.mod (Nat.shiftRight packet (Nat.mul i bits)) (Nat.shiftLeft 1 bits)

def reStrip (sk w00 w01 w10 w11 : Nat) : Nat :=
  (sk % (Nat.shiftLeft 1 40)) + (Nat.shiftLeft w00 40) + (((Nat.shiftRight sk 40) % (Nat.shiftLeft 1 40)) <<< 59) + (Nat.shiftLeft w01 99) +
  (((Nat.shiftRight sk 80) % (Nat.shiftLeft 1 40)) <<< 118) + (Nat.shiftLeft w10 158) + (((Nat.shiftRight sk 120) % (Nat.shiftLeft 1 40)) <<< 177) +
  (Nat.shiftLeft w11 217) + ((Nat.shiftRight sk 160) <<< 236)

def decDW (base sw n : Nat) : Nat × Nat :=
  if Nat.mod n 2 = 0 then
    let z := (Nat.shiftRight n 1) % (Nat.shiftLeft 1 sw)
    let v := if Nat.mod z 2 = 0 then base + (Nat.shiftRight z 1) else base - ((Nat.shiftRight z 1) + 1)
    (v, n >>> (sw + 1))
  else
    ((Nat.shiftRight n 1) % 524288, Nat.shiftRight n 20)

def decStrips (sd : Nat) : Nat → Nat → List Nat × Nat
  | 0, n => ([], n)
  | k + 1, n =>
    let sid := Nat.mod n 2048; let n := Nat.shiftRight n 11
    let w00 := Nat.mod n 524288; let n := Nat.shiftRight n 19
    let (w10, n) := decDW w00 10 n
    let (w01, n) := decDW w00 14 n
    let (w11, n) := decDW w10 14 n
    let sk := fastRead 252 sd sid
    let (rest, n') := decStrips sd k n
    (reStrip sk w00 w01 w10 w11 :: rest, n')

def decCardsAux (sd : Nat) : Nat → Nat → List Ribbon.Store.Card
  | 0, _ => []
  | k + 1, n =>
    let isOne := Nat.mod n 2; let n := Nat.shiftRight n 1
    let hasTail := Nat.mod n 2; let n := Nat.shiftRight n 1
    let hasU := Nat.mod n 2; let n := Nat.shiftRight n 1
    let ns := Nat.mod n 256; let n := Nat.shiftRight n 8
    let z := Nat.mod n 8388608; let n := Nat.shiftRight n 23
    let a := Nat.mod n 67108864; let n := Nat.shiftRight n 26
    let t := Nat.mod n 33554432; let n := Nat.shiftRight n 25
    let (u, n) := if hasU = 1 then (Nat.mod n 1152921504606846976, Nat.shiftRight n 60) else (0, n)
    let c := Nat.mod n 134217728; let n := Nat.shiftRight n 27
    let d := Nat.mod n 33554432; let n := Nat.shiftRight n 25
    let cut := Nat.mod n 16384; let n := Nat.shiftRight n 14
    let (w, b, s, v, g, r, n) :=
      if isOne = 1 then (z, a, t, u, c, d, n)
      else
        let hasV := Nat.mod n 2; let n := Nat.shiftRight n 1
        let w := Nat.mod n 8388608; let n := Nat.shiftRight n 23
        let b := Nat.mod n 67108864; let n := Nat.shiftRight n 26
        let s := Nat.mod n 33554432; let n := Nat.shiftRight n 25
        let (v, n) := if hasV = 1 then (Nat.mod n 1152921504606846976, Nat.shiftRight n 60) else (0, n)
        let g := Nat.mod n 134217728; let n := Nat.shiftRight n 27
        let r := Nat.mod n 33554432; let n := Nat.shiftRight n 25
        (w, b, s, v, g, r, n)
    let (o, lo, hi, e, f, n) :=
      if hasTail = 1 then
        let o := Nat.mod n 1024; let n := Nat.shiftRight n 10
        let lo := Nat.mod n 8192; let n := Nat.shiftRight n 13
        let hi := Nat.mod n 8192; let n := Nat.shiftRight n 13
        let e := Nat.mod n 8192; let n := Nat.shiftRight n 13
        let f := Nat.mod n 16384; let n := Nat.shiftRight n 14
        (o, lo, hi, e, f, n)
      else (0, 0, 0, 0, 0, n)
    let (xs, n) := decStrips sd ns n
    let card : Ribbon.Store.Card := ⟨both ⟨z,a,t⟩ ⟨w,b,s⟩, both ⟨u,c,d,cut⟩ ⟨v,g,r,cut⟩, o, lo, hi, e, f, xs⟩
    card :: decCardsAux sd k n

def decChunk (sd n : Nat) : List Ribbon.Store.Card :=
  decCardsAux sd (Nat.mod n 64) (Nat.shiftRight n 6)

def decChunks (sd : Nat) : List Nat → List Ribbon.Store.Card
  | [] => []
  | c :: cs => decChunk sd c ++ decChunks sd cs

def entryLin (n w P sw ew pref blks res i : Nat) : Nat :=
  match Nat.ble n i with
  | true => 0
  | false =>
    match Nat.ble P i with
    | false => fastRead w pref i
    | true =>
      let k := Nat.sub i P
      let b := Nat.shiftRight k 4
      let r := Nat.mod k (Nat.shiftLeft 1 4)
      let bw := Nat.add (Nat.add w sw) 1
      let blk := fastRead bw blks b
      let base := Nat.mod blk (Nat.shiftLeft 1 w)
      let sl := Nat.mod (Nat.shiftRight blk w) (Nat.shiftLeft 1 sw)
      let neg := Nat.mod (Nat.shiftRight blk (Nat.add w sw)) 2
      let e := fastRead ew res k
      match Nat.beq neg 0 with
      | true => Nat.add (Nat.add base (Nat.mul sl r)) e
      | false => Nat.sub (Nat.add base e) (Nat.mul sl r)

def rleSearch (nr sb w data i : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => (fastRead (sb + w) data lo) >>> sb
  | f + 1, lo, hi =>
    if lo + 1 >= hi then (fastRead (sb + w) data lo) >>> sb
    else
      let mid := (lo + hi) >>> 1
      let st := (fastRead (sb + w) data mid) % (Nat.shiftLeft 1 sb)
      if st <= i then rleSearch nr sb w data i f mid hi
      else rleSearch nr sb w data i f lo mid

def entryRLE (n nr sb w data i : Nat) : Nat :=
  if i >= n then 0 else rleSearch nr sb w data i 12 0 nr

def joinTok20 (f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 : Nat → Nat) (i : Nat) : Nat :=
  let x := Nat.add (Nat.shiftLeft (f19 i) 18) (f18 i)
  let x := Nat.add (Nat.shiftLeft x 18) (f17 i)
  let x := Nat.add (Nat.shiftLeft x 18) (f16 i)
  let x := Nat.add (Nat.shiftLeft x 18) (f15 i)
  let x := Nat.add (Nat.shiftLeft x 18) (f14 i)
  let x := Nat.add (Nat.shiftLeft x 18) (f13 i)
  let x := Nat.add (Nat.shiftLeft x 18) (f12 i)
  let x := Nat.add (Nat.shiftLeft x 14) (f11 i)
  let x := Nat.add (Nat.shiftLeft x 10) (f10 i)
  let x := Nat.add (Nat.shiftLeft x 14) (f9 i)
  let x := Nat.add (Nat.shiftLeft x 14) (f8 i)
  let x := Nat.add (Nat.shiftLeft x 18) (f7 i)
  let x := Nat.add (Nat.shiftLeft x 18) (f6 i)
  let x := Nat.add (Nat.shiftLeft x 18) (f5 i)
  let x := Nat.add (Nat.shiftLeft x 18) (f4 i)
  let x := Nat.add (Nat.shiftLeft x 14) (f3 i)
  let x := Nat.add (Nat.shiftLeft x 14) (f2 i)
  let x := Nat.add (Nat.shiftLeft x 14) (f1 i)
  Nat.add (Nat.shiftLeft x 28) (f0 i)

end Iris71.Certificate.Corridor.Auction.Peak.SwiftPeakBookB
end

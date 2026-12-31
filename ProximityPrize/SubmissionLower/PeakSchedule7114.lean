import ProximityPrize.SubmissionLower.PeakJet7114
import ProximityPrize.SubmissionLower.Ribbon7112
import ProximityPrize.SubmissionLower.PeakKernel7114
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
noncomputable section
namespace Iris71.Certificate.Interval
open Iris71.Geo
def mGPeak : Motion :=
  ⟨3,(15480/1000),(179983597752/1332089297027),(88024/21672),(69653652330024/33302232425675),11,(1276147292694695/1000000000000000000),(3/100),Or.inl rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def dGPeak : DualRate := ⟨1000000000000000000000,4061646363971945367294,2091561053316148558141,2236005877440191966852,23126593,10309686101003480,22587668,5981749139843208,1069060773480662983426,190141913937831687104,389216450401150053800,1000⟩
theorem okGPeak : dGPeak.Valid mGPeak 100000000 (109/100) := by
  constructor <;> norm_num [dGPeak,mGPeak,rat]
def mHPeak : Motion :=
  ⟨4,(15480/1000),(179983597752/1332089297027),(88024/28896),(92871536440032/33302232425675),11,(1276147292694695/1000000000000000000),(303/10000),Or.inr rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1026/1000)⟩
def dHPeak : DualRate := ⟨1000000000000000000000,3046234772978959025470,2091561053316148558141,2236005877440191966852,30835457,7732264575752610,30116891,4486311854882406,1069060773480662983426,253522551917108916139,913452615536252418158,1026⟩
theorem okHPeak : dHPeak.Valid mHPeak 100000000 (109/100) := by
  constructor <;> norm_num [dHPeak,mHPeak,rat]
def mJPeak : Motion :=
  ⟨4,(15480/1000),(179983597752/1332089297027),(88024/28896),(92871536440032/33302232425675),11,(1276147292694695/1000000000000000000),(303/10000),Or.inr rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def dJPeak : DualRate := ⟨1000000000000000000000,3046234772978959025470,2091561053316148558141,2236005877440191966852,30835457,7732264575752610,30116891,4486311854882406,1069060773480662983426,253522551917108916139,913452615536252418158,1000⟩
theorem okJPeak : dJPeak.Valid mJPeak 100000000 (109/100) := by
  constructor <;> norm_num [dJPeak,mJPeak,rat]
def strongPeak : Terms (15480/1000) where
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
  ⟨3,(15480/1000),(179983597752/1332089297027),(34265/10000),(69653652330024/33302232425675),11,(1276147292694695/1000000000000000000),(3/100),Or.inl rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1111/1000)⟩
def dZPeak : DualRate := ⟨1000000000000000000000,3426500000000000000000,2091561053316148558141,2236005877440191966852,27413407,8697492656781291,22587668,5981749139843208,1069060773480662983426,190141913937831687104,389216450401150053800,1111⟩
theorem okZPeak : dZPeak.Valid mZPeak 100000000 (baseProjection.cutoff mZPeak) := by
  constructor <;> norm_num [dZPeak,mZPeak,rat,Lens.cutoff,baseProjection,topRate]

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
    chargeOuter dgPeak i.gap 11431922 (a.z j) (a.w j) (a.token j) r4 p4 (maxClock i xx) u4 v4

def Supply.ticks (a : Supply) (p : Sheet) :=
  allN (p.n+1) fun j => a.has (p.tick j+1) (p.row j).C 1 (a.tick j) &&
    decide (2*(p.row j).C ≤ (p.row j).g)

structure Times where
  ranges : Rows
  dart : ℕ → ℕ

def Times.goal (t : Times) (i : Bin) (s : Supply) (factor : ℕ) (c : Cards) (d : DualRate) :=
  t.ranges.check 215000 i.stop fun j =>
    let z := t.ranges.z (j+1)
    let w := t.ranges.w j
    let m := t.dart j
    if factor*153200000000 < w then true
    else if m%2 = 0 then s.has z w factor (m/2)
    else c.supports d z w (m/2)

structure Manifest where
  widths : ℕ → ℕ
  outer : Supply
  g : Trail
  h : Trail
  G : Trail
  H : Trail
  z : Cards
  base : Times
  front : Times
  side : Times
  fifth : Times
  J : Trail

def Manifest.choose (m : Manifest) (slot : ℕ) : Times :=
  if slot=0 then m.base else if slot=1 then m.front else if slot=4 then m.fifth else m.side

def Manifest.clock (m : Manifest) (i : Bin) :=
  if i.lo = 0 then true else
  clockTable 1024 100000000 215000 i.gap (i.stop-215000) 170000 i.lo 200 fastR fastZ m.widths

def Manifest.payable (m : Manifest) (p : Sheet) :=
  p.rate.lots.all fun a => decide (a.slot ≤ 4) && a.affords (m.choose a.slot).ranges

structure Stamped (m : Manifest) (i : Bin) (p : Sheet) : Prop where
  clock : m.clock i = true
  outer : m.outer.check i m.widths = true
  ticks : m.outer.ticks p = true
  base : m.g.test i 11431922 2 Span.g 2 dgPeak r3 p3 m.widths p = true
  front : m.h.test i 11431922 3 Span.h 1 dhPeak r4 p4 m.widths p = true
  strong : m.G.test i 11431922 2 Span.G 2 dGPeak r3 p3 m.widths p = true
  high : m.H.test i 11431922 3 Span.H 1 dHPeak r4 p4 m.widths p = true
  fifth : m.z.ok (config i 2) 11431922 r3 p3 (maxClock i m.widths) = true
  fees : m.payable p = true
  g : m.base.goal i m.outer 2 m.g.cards dgPeak = true
  h : m.front.goal i m.outer 1 m.h.cards dhPeak = true
  side : m.side.goal i m.outer 1 [] dgPeak = true
  z : m.fifth.goal i m.outer 2 m.z dZPeak = true
  reverse : m.J.test i 11431922 3 Span.J 1 dJPeak r4 p4 m.widths p = true
end Iris71.Certificate.Corridor.Auction.Peak
end

noncomputable section
namespace Iris71.Certificate.Corridor.Auction.Peak.SwiftPeakBook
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
    let sid := Nat.mod n 512; let n := Nat.shiftRight n 9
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

-- O(1) piecewise-linear fastRead table (B=16, exact prefix P, signed slope, unsigned residual)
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


-- O(1) constant-slice-stripped fastRead table for wide entries (e.g. w=171/175):
-- Drops [24..40) (if 0) and [144..w) (constant top), storing only 128 bits = [0..24) ++ [40..144)!

-- O(log R) binary-search RLE table: each run packs (start : sb bits) + (val : w bits) in (sb+w) bits.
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

def entryW128 (n topC data i : Nat) : Nat :=
  if i >= n then 0
  else
    let v := fastRead 128 data i
    (v % 16777216) + ((v >>> 24) <<< 40) + (Nat.shiftLeft topC 144)


end Iris71.Certificate.Corridor.Auction.Peak.SwiftPeakBook
end

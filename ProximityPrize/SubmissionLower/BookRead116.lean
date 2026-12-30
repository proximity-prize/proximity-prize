import ProximityPrize.SubmissionLower.Ribbon7112
import ProximityPrize.SubmissionLower.PeakKernel7114
set_option Elab.async false
set_option linter.all false

section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
noncomputable section
namespace Iris71.Certificate.Interval
open Iris71.Geo
def mGPeak : Motion :=
  ⟨3,(15480/1000),(179983597752/1332089297027),(88024/21672),(69653652330024/33302232425675),11,(1270500968659183/1000000000000000000),(3/100),Or.inl rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def dGPeak : DualRate := ⟨1000000000000000000000,4061646363971945367294,2091561053316148558141,2236005877440191966852,23126593,10309686101003480,22587668,5981749139843208,1069060773480662983426,190141913937831687104,387494359063028600089,1000⟩
theorem okGPeak : dGPeak.Valid mGPeak 100000000 (109/100) := by
  constructor <;> norm_num [dGPeak,mGPeak,rat]
def mHPeak : Motion :=
  ⟨4,(15480/1000),(179983597752/1332089297027),(88024/28896),(92871536440032/33302232425675),11,(1270500968659183/1000000000000000000),(303/10000),Or.inr rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1026/1000)⟩
def dHPeak : DualRate := ⟨1000000000000000000000,3046234772978959025470,2091561053316148558141,2236005877440191966852,30835457,7732264575752610,30116891,4486311854882406,1069060773480662983426,253522551917108916139,909411037038277609301,1026⟩
theorem okHPeak : dHPeak.Valid mHPeak 100000000 (109/100) := by
  constructor <;> norm_num [dHPeak,mHPeak,rat]
def mJPeak : Motion :=
  ⟨4,(15480/1000),(179983597752/1332089297027),(88024/28896),(92871536440032/33302232425675),11,(1270500968659183/1000000000000000000),(303/10000),Or.inr rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def dJPeak : DualRate := ⟨1000000000000000000000,3046234772978959025470,2091561053316148558141,2236005877440191966852,30835457,7732264575752610,30116891,4486311854882406,1069060773480662983426,253522551917108916139,909411037038277609301,1000⟩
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
  ⟨3,(15480/1000),(179983597752/1332089297027),(34265/10000),(69653652330024/33302232425675),11,(1270500968659183/1000000000000000000),(3/100),Or.inl rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1111/1000)⟩
def dZPeak : DualRate := ⟨1000000000000000000000,3426500000000000000000,2091561053316148558141,2236005877440191966852,27413407,8697492656781291,22587668,5981749139843208,1069060773480662983426,190141913937831687104,387494359063028600089,1111⟩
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
end

section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
noncomputable section
namespace Iris71.Certificate.Interval
open Iris71.Geo
def mgCorner : Motion :=
  ⟨3,(14974/1000),(179983597752/1332089297027),(95307986/24914673),(336884299092306/166511162128375),11,(1270500968659183/1000000000000000000),(3/100),Or.inl rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1061/1000)⟩
def dgCorner : DualRate := ⟨1000000000000000000000,3825375753476676173915,2023193489170284787442,2167976191987680292483,24504738,9690090544715017,22587668,5981749139843208,1071561471303850007157,183926680833662253404,350724417013690967759,1061⟩
theorem okgCorner : dgCorner.Valid mgCorner 100000000 (1002473/866200) := by
  constructor <;> norm_num [dgCorner,mgCorner,rat,Lens.cutoff,baseProjection,topRate]
def mgCorner0 : Motion :=
  ⟨3,(14974/1000),(179983597752/1332089297027),(95307986/24914673),(336884299092306/166511162128375),11,(1270500968659183/1000000000000000000),(3/100),Or.inl rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def dgCorner0 : DualRate := ⟨1000000000000000000000,3825375753476676173915,2023193489170284787442,2167976191987680292483,24504738,9690090544715017,22587668,5981749139843208,1071561471303850007157,183926680833662253404,350724417013690967759,1000⟩
theorem okgCorner0 : dgCorner0.Valid mgCorner0 100000000 (1002473/866200) := by
  constructor <;> norm_num [dgCorner0,mgCorner0,rat,Lens.cutoff,baseProjection,topRate]
def mhCorner : Motion :=
  ⟨4,(14974/1000),(179983597752/1332089297027),(3389035031273/1149396914400),(449179065456408/166511162128375),11,(1270500968659183/1000000000000000000),(303/10000),Or.inr rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def dhCorner : DualRate := ⟨1000000000000000000000,2948533260194212332748,2023193489170284787442,2167976191987680292483,31792020,7468953667994196,30116891,4486311854882406,1071561471303850007157,245235574444883004539,823115610153143452019,1000⟩
theorem okhCorner : dhCorner.Valid mhCorner 100000000 (346855658/308010091) := by
  constructor <;> norm_num [dhCorner,mhCorner,rat,Lens.cutoff,baseProjection,topRate]
def mGCorner : Motion :=
  ⟨3,(14974/1000),(179983597752/1332089297027),(11003/2709),(336884299092306/166511162128375),11,(1270500968659183/1000000000000000000),(3/100),Or.inl rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def dGCorner : DualRate := ⟨1000000000000000000000,4061646363971945367294,2023193489170284787442,2167976191987680292483,23079269,10288589556654815,22587668,5981749139843208,1071561471303850007157,183926680833662253404,350724417013690967759,1000⟩
theorem okGCorner : dGCorner.Valid mGCorner 100000000 (109/100) := by
  constructor <;> norm_num [dGCorner,mGCorner,rat,Lens.cutoff,baseProjection,topRate]
def mHCorner : Motion :=
  ⟨4,(14974/1000),(179983597752/1332089297027),(11003/3612),(449179065456408/166511162128375),11,(1270500968659183/1000000000000000000),(303/10000),Or.inr rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1026/1000)⟩
def dHCorner : DualRate := ⟨1000000000000000000000,3046234772978959025470,2023193489170284787442,2167976191987680292483,30772359,7716442167491112,30116891,4486311854882406,1071561471303850007157,245235574444883004539,823115610153143452019,1026⟩
theorem okHCorner : dHCorner.Valid mHCorner 100000000 (109/100) := by
  constructor <;> norm_num [dHCorner,mHCorner,rat,Lens.cutoff,baseProjection,topRate]
def mJCorner : Motion :=
  ⟨4,(14974/1000),(179983597752/1332089297027),(11003/3612),(449179065456408/166511162128375),11,(1270500968659183/1000000000000000000),(303/10000),Or.inr rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def dJCorner : DualRate := ⟨1000000000000000000000,3046234772978959025470,2023193489170284787442,2167976191987680292483,30772359,7716442167491112,30116891,4486311854882406,1071561471303850007157,245235574444883004539,823115610153143452019,1000⟩
theorem okJCorner : dJCorner.Valid mJCorner 100000000 (109/100) := by
  constructor <;> norm_num [dJCorner,mJCorner,rat,Lens.cutoff,baseProjection,topRate]
def mZCorner : Motion :=
  ⟨3,(14974/1000),(179983597752/1332089297027),(6853/2000),(336884299092306/166511162128375),11,(1270500968659183/1000000000000000000),(3/100),Or.inl rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1111/1000)⟩
def dZCorner : DualRate := ⟨1000000000000000000000,3426500000000000000000,2023193489170284787442,2167976191987680292483,27357312,8679695117869014,22587668,5981749139843208,1071561471303850007157,183926680833662253404,350724417013690967759,1111⟩
theorem okZCorner : dZCorner.Valid mZCorner 100000000 (baseProjection.cutoff mZCorner) := by
  constructor <;> norm_num [dZCorner,mZCorner,rat,Lens.cutoff,baseProjection,topRate]

def billCorner : Terms (14974/1000) where
  g := mgCorner
  h := mhCorner
  gl := dgCorner
  hl := dhCorner
  gc := by constructor <;> norm_num [mgCorner,baseProjection,topRate,Dual.V]
  hc := by constructor <;> norm_num [mhCorner,Projection.lens,topRate,Dual.V]
  gm := by norm_num [baseProjection,mgCorner]
  hm := by norm_num [Projection.lens,mhCorner]
  limits := rfl
  amount := rfl
  gv := by
    convert okgCorner using 1
    norm_num [Lens.cutoff,baseProjection,topRate,mgCorner]
  hv := by
    convert okhCorner using 1
    norm_num [Lens.cutoff,Projection.lens,topRate,mhCorner]

def billCorner0 : Terms (14974/1000) where
  g := mgCorner0
  h := mhCorner
  gl := dgCorner0
  hl := dhCorner
  gc := by constructor <;> norm_num [mgCorner0,baseProjection,topRate,Dual.V]
  hc := by constructor <;> norm_num [mhCorner,Projection.lens,topRate,Dual.V]
  gm := by norm_num [baseProjection,mgCorner0]
  hm := by norm_num [Projection.lens,mhCorner]
  limits := rfl
  amount := rfl
  gv := by
    convert okgCorner0 using 1
    norm_num [Lens.cutoff,baseProjection,topRate,mgCorner0]
  hv := by
    convert okhCorner using 1
    norm_num [Lens.cutoff,Projection.lens,topRate,mhCorner]

def strongCorner : Terms (14974/1000) where
  g := mGCorner
  h := mHCorner
  gl := dGCorner
  hl := dHCorner
  gc := by constructor <;> norm_num [mGCorner,baseProjection,topRate,Dual.V]
  hc := by constructor <;> norm_num [mHCorner,Projection.lens,topRate,Dual.V]
  gm := by norm_num [baseProjection,mGCorner]
  hm := by norm_num [Projection.lens,mHCorner]
  limits := rfl
  amount := rfl
  gv := by
    convert okGCorner using 1
    norm_num [Lens.cutoff,baseProjection,topRate,mGCorner]
  hv := by
    convert okHCorner using 1
    norm_num [Lens.cutoff,Projection.lens,topRate,mHCorner]
end Iris71.Certificate.Interval

namespace Iris71.Certificate.Corridor.Auction.Peak
open Iris71.Geo Iris71.Certificate.Data Interval Ribbon.Store

def Supply.checkCorner (a : Supply) (i : Bin) (xx : ℕ → ℕ) :=
  allN a.n fun j =>
    chargeOuter dgCorner i.gap 11360328 (a.z j) (a.w j) (a.token j) r4 p4 (maxClock i xx) u4 v4

def Supply.ticksCorner (a : Supply) (p : Sheet) :=
  allN (p.n+1) fun j => a.has (p.tick j+1) (p.row j).C 1 (a.tick j)

structure StampedCorner (m : Manifest) (g0 : Trail) (i : Bin) (p : Sheet) : Prop where
  clock : m.clock i = true
  outer : m.outer.checkCorner i m.widths = true
  ticks : m.outer.ticksCorner p = true
  base0 : g0.test i 11360328 2 Span.g 2 dgCorner0 r3 p3 m.widths p = true
  baseCards : m.g.cards.ok (config i 2) 11360328 r3 p3 (maxClock i m.widths) = true
  front : m.h.test i 11360328 3 Span.h 1 dhCorner r4 p4 m.widths p = true
  strong : m.G.test i 11360328 2 Span.G 2 dGCorner r3 p3 m.widths p = true
  high : m.H.test i 11360328 3 Span.H 1 dHCorner r4 p4 m.widths p = true
  fifth : m.z.ok (config i 2) 11360328 r3 p3 (maxClock i m.widths) = true
  fees : m.payable p = true
  g : m.base.goal i m.outer 2 m.g.cards dgCorner = true
  h : m.front.goal i m.outer 1 m.h.cards dhCorner = true
  side : m.side.goal i m.outer 1 [] dgCorner = true
  z : m.fifth.goal i m.outer 2 m.z dZCorner = true
  reverse : m.J.test i 11360328 3 Span.J 1 dJCorner r4 p4 m.widths p = true
end Iris71.Certificate.Corridor.Auction.Peak
end
end

section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
noncomputable section
namespace Iris71.Certificate.Corridor.Auction.Peak
open Ribbon.Store Iris71.Certificate.Corridor
namespace RouteRead116
def entryLinB (n w P Bshift sw ew pref blks res i : Nat) : Nat :=
  if i >= n then 0
  else if i < P then entry w pref i
  else
    let k := i - P
    let b := k >>> Bshift
    let r := k % (1 <<< Bshift)
    let bw := w + sw + 1
    let blk := entry bw blks b
    let base := blk % (1 <<< w)
    let sl := (blk >>> w) % (1 <<< sw)
    let neg := (blk >>> (w + sw)) % 2
    let e := entry ew res k
    if neg = 0 then base + sl * r + e else base + e - sl * r

def entryRLEAux (sb vb data i lo hi : Nat) : Nat → Nat
  | 0 => (entry (sb + vb) data lo) >>> sb
  | fuel+1 =>
    if lo + 1 >= hi then (entry (sb + vb) data lo) >>> sb
    else
      let mid := (lo + hi) >>> 1
      let st := (entry (sb + vb) data mid) % (1 <<< sb)
      if i < st then entryRLEAux sb vb data i lo mid fuel
      else entryRLEAux sb vb data i mid hi fuel

def entryRLE (n nr sb vb data i : Nat) : Nat :=
  if i >= n then 0 else entryRLEAux sb vb data i 0 nr 24

def decD2TAux (w sw sm lg : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, _, acc => acc
  | rem + 1, m, smi, lgi, bit, acc =>
    if (m >>> bit) % 2 = 1 then
      let v := entry w lg lgi
      decD2TAux w sw sm lg rem m smi (lgi + 1) (bit + 1) v
    else
      let z := entry sw sm smi
      let v := if z % 2 = 0 then acc + (z >>> 1) else acc - ((z >>> 1) + 1)
      decD2TAux w sw sm lg rem m (smi + 1) lgi (bit + 1) v

def entryDelta2T16 (n w sw masks offs sm lg i : Nat) : Nat :=
  if i >= n then 0
  else
    let b := i >>> 4
    let r := i % 16
    let m := entry 16 masks b
    let off := entry 14 offs b
    let base := entry w lg off
    if r = 0 then base
    else
      let smOff := b * 16 - off
      decD2TAux w sw sm lg r m smOff (off + 1) 1 base
end RouteRead116
namespace PeakTape116
def reStrip (sk w00 w01 w10 w11 : Nat) : Nat :=
  (sk % (1 <<< 40)) + (w00 <<< 40) + (((sk >>> 40) % (1 <<< 40)) <<< 59) + (w01 <<< 99) +
  (((sk >>> 80) % (1 <<< 40)) <<< 118) + (w10 <<< 158) + (((sk >>> 120) % (1 <<< 40)) <<< 177) +
  (w11 <<< 217) + ((sk >>> 160) <<< 236)

def decDW (base sw n : Nat) : Nat × Nat :=
  if n % 2 = 0 then
    let z := (n >>> 1) % (1 <<< sw)
    let v := if z % 2 = 0 then base + (z >>> 1) else base - ((z >>> 1) + 1)
    (v, n >>> (sw + 1))
  else
    ((n >>> 1) % 524288, n >>> 20)

def decStrips (sd : Nat) : Nat → Nat → List Nat × Nat
  | 0, n => ([], n)
  | k + 1, n =>
    let sid := n % 512; let n := n >>> 9
    let w00 := n % 524288; let n := n >>> 19
    let (w10, n) := decDW w00 10 n
    let (w01, n) := decDW w00 14 n
    let (w11, n) := decDW w10 14 n
    let sk := entry 252 sd sid
    let (rest, n') := decStrips sd k n
    (reStrip sk w00 w01 w10 w11 :: rest, n')

def decCardsAux (sd : Nat) : Nat → Nat → List Ribbon.Store.Card
  | 0, _ => []
  | k + 1, n =>
    let isOne := n % 2; let n := n >>> 1
    let hasTail := n % 2; let n := n >>> 1
    let hasU := n % 2; let n := n >>> 1
    let ns := n % 256; let n := n >>> 8
    let z := n % 8388608; let n := n >>> 23
    let a := n % 67108864; let n := n >>> 26
    let t := n % 33554432; let n := n >>> 25
    let (u, n) := if hasU = 1 then (n % 1152921504606846976, n >>> 60) else (0, n)
    let c := n % 134217728; let n := n >>> 27
    let d := n % 33554432; let n := n >>> 25
    let cut := n % 16384; let n := n >>> 14
    let (w, b, s, v, g, r, n) :=
      if isOne = 1 then (z, a, t, u, c, d, n)
      else
        let hasV := n % 2; let n := n >>> 1
        let w := n % 8388608; let n := n >>> 23
        let b := n % 67108864; let n := n >>> 26
        let s := n % 33554432; let n := n >>> 25
        let (v, n) := if hasV = 1 then (n % 1152921504606846976, n >>> 60) else (0, n)
        let g := n % 134217728; let n := n >>> 27
        let r := n % 33554432; let n := n >>> 25
        (w, b, s, v, g, r, n)
    let (o, lo, hi, e, f, n) :=
      if hasTail = 1 then
        let o := n % 1024; let n := n >>> 10
        let lo := n % 8192; let n := n >>> 13
        let hi := n % 8192; let n := n >>> 13
        let e := n % 8192; let n := n >>> 13
        let f := n % 16384; let n := n >>> 14
        (o, lo, hi, e, f, n)
      else (0, 0, 0, 0, 0, n)
    let (xs, n) := decStrips sd ns n
    let card : Ribbon.Store.Card := ⟨both ⟨z,a,t⟩ ⟨w,b,s⟩, both ⟨u,c,d,cut⟩ ⟨v,g,r,cut⟩, o, lo, hi, e, f, xs⟩
    card :: decCardsAux sd k n

def decChunk (sd n : Nat) : List Ribbon.Store.Card :=
  decCardsAux sd (n % 64) (n >>> 6)

def decChunks (sd : Nat) : List Nat → List Ribbon.Store.Card
  | [] => []
  | c :: cs => decChunk sd c ++ decChunks sd cs

-- O(1) piecewise-linear entry table (B=16, exact prefix P, signed slope, unsigned residual)
def entryLin (n w P sw ew pref blks res i : Nat) : Nat :=
  if i >= n then 0
  else if i < P then entry w pref i
  else
    let k := i - P
    let b := k >>> 4
    let r := k % 16
    let bw := w + sw + 1
    let blk := entry bw blks b
    let base := blk % (1 <<< w)
    let sl := (blk >>> w) % (1 <<< sw)
    let neg := (blk >>> (w + sw)) % 2
    let e := entry ew res k
    if neg = 0 then base + sl * r + e else base + e - sl * r

-- O(1) constant-slice-stripped entry table for wide entries (e.g. w=171/175):
-- Drops [24..40) (if 0) and [144..w) (constant top), storing only 128 bits = [0..24) ++ [40..144)!

-- O(log R) binary-search RLE table: each run packs (start : sb bits) + (val : w bits) in (sb+w) bits.
def rleSearch (nr sb w data i : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => (entry (sb + w) data lo) >>> sb
  | f + 1, lo, hi =>
    if lo + 1 >= hi then (entry (sb + w) data lo) >>> sb
    else
      let mid := (lo + hi) >>> 1
      let st := (entry (sb + w) data mid) % (1 <<< sb)
      if st <= i then rleSearch nr sb w data i f mid hi
      else rleSearch nr sb w data i f lo mid

def entryRLE (n nr sb w data i : Nat) : Nat :=
  if i >= n then 0 else rleSearch nr sb w data i 12 0 nr

def entryW128 (n topC data i : Nat) : Nat :=
  if i >= n then 0
  else
    let v := entry 128 data i
    (v % 16777216) + ((v >>> 24) <<< 40) + (topC <<< 144)
end PeakTape116
namespace CornerTape116
def mkStrip (g00 u00 w00 g01 u01 w01 g10 u10 w10 g11 u11 w11 k0 b0 k1 b1 rt : Nat) : Nat :=
  g00 + (u00 <<< 20) + (w00 <<< 40) + (g01 <<< 59) + (u01 <<< 79) + (w01 <<< 99) +
  (g10 <<< 118) + (u10 <<< 138) + (w10 <<< 158) + (g11 <<< 177) + (u11 <<< 197) + (w11 <<< 217) +
  (k0 <<< 236) + (b0 <<< 253) + (k1 <<< 275) + (b1 <<< 292) + (rt <<< 314)

def decDV (base sw rw n : Nat) : Nat × Nat :=
  if n % 2 = 0 then
    let z := (n >>> 1) % (1 <<< sw)
    let v := if z % 2 = 0 then base + (z >>> 1) else base - ((z >>> 1) + 1)
    (v, n >>> (sw + 1))
  else
    ((n >>> 1) % (1 <<< rw), n >>> (rw + 1))

def decChainStrips : Nat → Bool → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → List Nat × Nat
  | 0, _, _, _, _, _, _, _, _, _, _, n => ([], n)
  | k + 1, isFirst, pg01, pu01, pw01, pg11, pu11, pk0, pb0, prt, pdrop, n =>
    if isFirst then
      let g00 := n % 1048576; let n := n >>> 20
      let u00 := n % 1048576; let n := n >>> 20
      let w00 := n % 524288; let n := n >>> 19
      let kv := decDV g00 16 20 n
      let g01 := kv.1
      let n := kv.2
      let kv := decDV u00 17 20 n
      let u01 := kv.1
      let n := kv.2
      let kv := decDV w00 14 19 n
      let w01 := kv.1
      let n := kv.2
      let kv := decDV g00 13 20 n
      let g10 := kv.1
      let n := kv.2
      let kv := decDV u00 11 20 n
      let u10 := kv.1
      let n := kv.2
      let kv := decDV w00 10 19 n
      let w10 := kv.1
      let n := kv.2
      let kv := decDV g01 13 20 n
      let g11 := kv.1
      let n := kv.2
      let kv := decDV u01 11 20 n
      let u11 := kv.1
      let n := kv.2
      let kv := decDV (w01 + w10 - w00) 9 19 n
      let w11 := kv.1
      let n := kv.2
      let k0 := n % 131072; let n := n >>> 17
      let b0 := n % 4194304; let n := n >>> 22
      let kv := decDV k0 11 17 n
      let k1 := kv.1
      let n := kv.2
      let kv := decDV b0 11 22 n
      let b1 := kv.1
      let n := kv.2
      let rt := n % 16384; let n := n >>> 14
      let st := mkStrip g00 u00 w00 g01 u01 w01 g10 u10 w10 g11 u11 w11 k0 b0 k1 b1 rt
      let kv := decChainStrips k false g01 u01 w01 g11 u11 k0 b0 rt (w00 - w01) n
      let rest := kv.1
      let n' := kv.2
      (st :: rest, n')
    else
      let kv := decDV pw01 6 19 n
      let w00 := kv.1
      let n := kv.2
      let kv := decDV pg01 15 20 n
      let g01 := kv.1
      let n := kv.2
      let kv := decDV pu01 16 20 n
      let u01 := kv.1
      let n := kv.2
      let kv := decDV (w00 - pdrop) 11 19 n
      let w01 := kv.1
      let n := kv.2
      let kv := decDV w00 10 19 n
      let w10 := kv.1
      let n := kv.2
      let kv := decDV g01 13 20 n
      let g11 := kv.1
      let n := kv.2
      let kv := decDV u01 11 20 n
      let u11 := kv.1
      let n := kv.2
      let kv := decDV (w01 + w10 - w00) 9 19 n
      let w11 := kv.1
      let n := kv.2
      let kv := decDV pk0 13 17 n
      let k0 := kv.1
      let n := kv.2
      let kv := decDV pb0 12 22 n
      let b0 := kv.1
      let n := kv.2
      let kv := decDV k0 11 17 n
      let k1 := kv.1
      let n := kv.2
      let kv := decDV b0 11 22 n
      let b1 := kv.1
      let n := kv.2
      let kv := decDV prt 9 14 n
      let rt := kv.1
      let n := kv.2
      let st := mkStrip pg01 pu01 w00 g01 u01 w01 pg11 pu11 w10 g11 u11 w11 k0 b0 k1 b1 rt
      let kv := decChainStrips k false g01 u01 w01 g11 u11 k0 b0 rt (w00 - w01) n
      let rest := kv.1
      let n' := kv.2
      (st :: rest, n')

def decCardsAux : Nat → Nat → List Ribbon.Store.Card
  | 0, _ => []
  | k + 1, n =>
    let isOne := n % 2; let n := n >>> 1
    let hasTail := n % 2; let n := n >>> 1
    let bigU := n % 2; let n := n >>> 1
    let ns := n % 256; let n := n >>> 8
    let z := n % 8388608; let n := n >>> 23
    let a := n % 67108864; let n := n >>> 26
    let t := n % 33554432; let n := n >>> 25
    let kv := if bigU = 1 then (n % 1152921504606846976, n >>> 60) else (n % 134217728, n >>> 27)
    let u := kv.1
    let n := kv.2
    let c := n % 134217728; let n := n >>> 27
    let d := n % 67108864; let n := n >>> 26
    let cut0 := n % 16384; let n := n >>> 14
    let (w, b, s, v, g, r, cut1, n) :=
      if isOne = 1 then (z, a, t, u, c, d, cut0, n)
      else
        let bigV := n % 2; let n := n >>> 1
        let w := n % 8388608; let n := n >>> 23
        let b := n % 67108864; let n := n >>> 26
        let s := n % 33554432; let n := n >>> 25
        let kv := if bigV = 1 then (n % 1152921504606846976, n >>> 60) else (n % 134217728, n >>> 27)
        let v := kv.1
        let n := kv.2
        let g := n % 134217728; let n := n >>> 27
        let r := n % 67108864; let n := n >>> 26
        let cut1 := n % 16384; let n := n >>> 14
        (w, b, s, v, g, r, cut1, n)
    let (o, lo, hi, e, f, n) :=
      if hasTail = 1 then
        let o := n % 1024; let n := n >>> 10
        let lo := n % 8192; let n := n >>> 13
        let hi := n % 8192; let n := n >>> 13
        let e := n % 8192; let n := n >>> 13
        let f := n % 16384; let n := n >>> 14
        (o, lo, hi, e, f, n)
      else (0, 0, 0, 0, 0, n)
    let kv := decChainStrips ns true 0 0 0 0 0 0 0 0 0 n
    let xs := kv.1
    let n := kv.2
    let card : Ribbon.Store.Card := ⟨both ⟨z,a,t⟩ ⟨w,b,s⟩, both ⟨u,c,d,cut0⟩ ⟨v,g,r,cut1⟩, o, lo, hi, e, f, xs⟩
    card :: decCardsAux k n

def decChunk (n : Nat) : List Ribbon.Store.Card :=
  decCardsAux (n % 64) (n >>> 6)

def decChunks : List Nat → List Ribbon.Store.Card
  | [] => []
  | c :: cs => decChunk c ++ decChunks cs

def entryW128 (n topC data i : Nat) : Nat :=
  if i >= n then 0
  else
    let v := entry 128 data i
    (v % 16777216) + ((v >>> 24) <<< 40) + (topC <<< 144)
end CornerTape116
end Iris71.Certificate.Corridor.Auction.Peak
end
end

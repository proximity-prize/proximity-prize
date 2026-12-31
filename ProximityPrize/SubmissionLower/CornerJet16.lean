import ProximityPrize.SubmissionLower.RangeBand7117
import ProximityPrize.SubmissionLower.PeakSchedule7114
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
noncomputable section
namespace Iris71.Certificate.Interval
open Iris71.Geo
def mgCorner : Motion :=
  ⟨3,(14977/1000),(179983597752/1332089297027),(95307986/24914673),(336951792941463/166511162128375),11,(1276147292694695/1000000000000000000),(3/100),Or.inl rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1061/1000)⟩
def dgCorner : DualRate := ⟨1000000000000000000000,3825375753476676173915,2023598830459687141813,2168379457951973551044,24505045,9690212055835572,22587668,5981749139843208,1071546111468841668456,183963530041789740165,352494875720099269503,1061⟩
theorem okgCorner : dgCorner.Valid mgCorner 100000000 (1002473/866200) := by
  constructor <;> norm_num [dgCorner,mgCorner,rat,Lens.cutoff,baseProjection,topRate]
def mgCorner0 : Motion :=
  ⟨3,(14977/1000),(179983597752/1332089297027),(95307986/24914673),(336951792941463/166511162128375),11,(1276147292694695/1000000000000000000),(3/100),Or.inl rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def dgCorner0 : DualRate := ⟨1000000000000000000000,3825375753476676173915,2023598830459687141813,2168379457951973551044,24505045,9690212055835572,22587668,5981749139843208,1071546111468841668456,183963530041789740165,352494875720099269503,1000⟩
theorem okgCorner0 : dgCorner0.Valid mgCorner0 100000000 (1002473/866200) := by
  constructor <;> norm_num [dgCorner0,mgCorner0,rat,Lens.cutoff,baseProjection,topRate]
def mhCorner : Motion :=
  ⟨4,(14977/1000),(179983597752/1332089297027),(3389035031273/1149396914400),(449269057255284/166511162128375),11,(1276147292694695/1000000000000000000),(303/10000),Or.inr rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def dhCorner : DualRate := ⟨1000000000000000000000,2948533260194212332748,2023598830459687141813,2168379457951973551044,31792419,7469047326657692,30116891,4486311854882406,1071546111468841668456,245284706722386320220,827270702093375623329,1000⟩
theorem okhCorner : dhCorner.Valid mhCorner 100000000 (346855658/308010091) := by
  constructor <;> norm_num [dhCorner,mhCorner,rat,Lens.cutoff,baseProjection,topRate]
def mGCorner : Motion :=
  ⟨3,(14977/1000),(179983597752/1332089297027),(11003/2709),(336951792941463/166511162128375),11,(1276147292694695/1000000000000000000),(3/100),Or.inl rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def dGCorner : DualRate := ⟨1000000000000000000000,4061646363971945367294,2023598830459687141813,2168379457951973551044,23079558,10288718572791475,22587668,5981749139843208,1071546111468841668456,183963530041789740165,352494875720099269503,1000⟩
theorem okGCorner : dGCorner.Valid mGCorner 100000000 (109/100) := by
  constructor <;> norm_num [dGCorner,mGCorner,rat,Lens.cutoff,baseProjection,topRate]
def mHCorner : Motion :=
  ⟨4,(14977/1000),(179983597752/1332089297027),(11003/3612),(449269057255284/166511162128375),11,(1276147292694695/1000000000000000000),(303/10000),Or.inr rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1052/1000)⟩
def dHCorner : DualRate := ⟨1000000000000000000000,3046234772978959025470,2023598830459687141813,2168379457951973551044,30772744,7716538929593606,30116891,4486311854882406,1071546111468841668456,245284706722386320220,827270702093375623329,1052⟩
theorem okHCorner : dHCorner.Valid mHCorner 100000000 (109/100) := by
  constructor <;> norm_num [dHCorner,mHCorner,rat,Lens.cutoff,baseProjection,topRate]
def mJCorner : Motion :=
  ⟨4,(14977/1000),(179983597752/1332089297027),(11003/3612),(449269057255284/166511162128375),11,(1276147292694695/1000000000000000000),(303/10000),Or.inr rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def dJCorner : DualRate := ⟨1000000000000000000000,3046234772978959025470,2023598830459687141813,2168379457951973551044,30772744,7716538929593606,30116891,4486311854882406,1071546111468841668456,245284706722386320220,827270702093375623329,1000⟩
theorem okJCorner : dJCorner.Valid mJCorner 100000000 (109/100) := by
  constructor <;> norm_num [dJCorner,mJCorner,rat,Lens.cutoff,baseProjection,topRate]
def mZCorner : Motion :=
  ⟨3,(14977/1000),(179983597752/1332089297027),(6853/2000),(336951792941463/166511162128375),11,(1276147292694695/1000000000000000000),(3/100),Or.inl rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1116/1000)⟩
def dZCorner : DualRate := ⟨1000000000000000000000,3426500000000000000000,2023598830459687141813,2168379457951973551044,27357655,8679803958903572,22587668,5981749139843208,1071546111468841668456,183963530041789740165,352494875720099269503,1116⟩
theorem okZCorner : dZCorner.Valid mZCorner 100000000 (baseProjection.cutoff mZCorner) := by
  constructor <;> norm_num [dZCorner,mZCorner,rat,Lens.cutoff,baseProjection,topRate]

def mhCorner1085 : Motion :=
  ⟨4,(14977/1000),(179983597752/1332089297027),(3389035031273/1149396914400),(449269057255284/166511162128375),11,(1276147292694695/1000000000000000000),(303/10000),Or.inr rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1085/1000)⟩
def dhCorner1085 : DualRate := ⟨1000000000000000000000,2948533260194212332748,2023598830459687141813,2168379457951973551044,31792419,7469047326657692,30116891,4486311854882406,1071546111468841668456,245284706722386320220,827270702093375623329,1085⟩
theorem okhCorner1085 : dhCorner1085.Valid mhCorner1085 100000000 (346855658/308010091) := by
  constructor <;> norm_num [dhCorner1085,mhCorner1085,rat,Lens.cutoff,baseProjection,topRate]
def mhCorner1074 : Motion :=
  ⟨4,(14977/1000),(179983597752/1332089297027),(3389035031273/1149396914400),(449269057255284/166511162128375),11,(1276147292694695/1000000000000000000),(303/10000),Or.inr rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1074/1000)⟩
def dhCorner1074 : DualRate := ⟨1000000000000000000000,2948533260194212332748,2023598830459687141813,2168379457951973551044,31792419,7469047326657692,30116891,4486311854882406,1071546111468841668456,245284706722386320220,827270702093375623329,1074⟩
theorem okhCorner1074 : dhCorner1074.Valid mhCorner1074 100000000 (346855658/308010091) := by
  constructor <;> norm_num [dhCorner1074,mhCorner1074,rat,Lens.cutoff,baseProjection,topRate]
def mhCorner1066 : Motion :=
  ⟨4,(14977/1000),(179983597752/1332089297027),(3389035031273/1149396914400),(449269057255284/166511162128375),11,(1276147292694695/1000000000000000000),(303/10000),Or.inr rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1066/1000)⟩
def dhCorner1066 : DualRate := ⟨1000000000000000000000,2948533260194212332748,2023598830459687141813,2168379457951973551044,31792419,7469047326657692,30116891,4486311854882406,1071546111468841668456,245284706722386320220,827270702093375623329,1066⟩
theorem okhCorner1066 : dhCorner1066.Valid mhCorner1066 100000000 (346855658/308010091) := by
  constructor <;> norm_num [dhCorner1066,mhCorner1066,rat,Lens.cutoff,baseProjection,topRate]
def billCorner : Terms (14977/1000) where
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

def billCorner0 : Terms (14977/1000) where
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

def strongCorner : Terms (14977/1000) where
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
    chargeOuter dgCorner i.gap 11130545 (a.z j) (a.w j) (a.token j) r4 p4 (maxClock i xx) u4 v4

def Supply.ticksCorner (a : Supply) (p : Sheet) :=
  allN (p.n+1) fun j => a.has (p.tick j+1) (p.row j).C 1 (a.tick j)


structure MTrail where
  cards : MultiTable
  tick : ℕ → ℕ
  time : ℕ → ℕ

def MTrail.test (v : MTrail) (D : MultiBand) (i : Bin) (M d : ℕ) (u : Span → ℕ) (factor : ℕ)
    (C : DualRate) (R P xx : ℕ → ℕ) (p : Sheet) :=
  v.cards.validOn D (config i d) R P (maxClock i xx) &&
  allN (p.n+1) fun j =>
    if u (p.row j) < factor*(p.row j).C then
      v.cards.supports C (p.tick j+1) (u (p.row j)) (v.tick j)
    else true

def Times.goalM (t : Times) (i : Bin) (s : Supply) (factor : ℕ) (c : MultiTable) (d : DualRate) :=
  t.ranges.check 215000 i.stop fun j =>
    let z := t.ranges.z (j+1)
    let w := t.ranges.w j
    let m := t.dart j
    if factor*153200000000 < w then true
    else if m%2 = 0 then s.has z w factor (m/2)
    else c.supports d z w (m/2)

structure MManifest where
  widths : ℕ → ℕ
  outer : Supply
  g : MTrail
  h : MTrail
  G : MTrail
  H : MTrail
  z : MultiTable
  base : Times
  front : Times
  side : Times
  fifth : Times
  J : MTrail

def MManifest.choose (m : MManifest) (slot : ℕ) : Times :=
  if slot=0 then m.base else if slot=1 then m.front else if slot=4 then m.fifth else m.side

def MManifest.clock (m : MManifest) (i : Bin) :=
  if i.lo = 0 then true else
  clockTable 1024 100000000 215000 i.gap (i.stop-215000) 170000 i.lo 200 fastR fastZ m.widths

def MManifest.payable (m : MManifest) (p : Sheet) :=
  p.rate.lots.all fun a => decide (a.slot ≤ 4) && a.affords (m.choose a.slot).ranges

structure StampedCorner (D : MultiBand) (m : MManifest) (g0 : MTrail) (i : Bin) (p : Sheet) : Prop where
  clock : m.clock i = true
  outer : m.outer.checkCorner i m.widths = true
  ticks : m.outer.ticksCorner p = true
  base0 : g0.test D i 11130545 2 Span.g 2 dgCorner0 r3 p3 m.widths p = true
  baseCards : m.g.cards.validOn D (config i 2) r3 p3 (maxClock i m.widths) = true
  front : m.h.test D i 11130545 3 Span.h 1 dhCorner r4 p4 m.widths p = true
  strong : m.G.test D i 11130545 2 Span.G 2 dGCorner r3 p3 m.widths p = true
  high : m.H.test D i 11130545 3 Span.H 1 dHCorner r4 p4 m.widths p = true
  fifth : m.z.validOn D (config i 2) r3 p3 (maxClock i m.widths) = true
  fees : m.payable p = true
  g : m.base.goalM i m.outer 2 m.g.cards dgCorner = true
  h : m.front.goalM i m.outer 1 m.h.cards dhCorner = true
  side : m.side.goalM i m.outer 1 ⟨[]⟩ dgCorner = true
  z : m.fifth.goalM i m.outer 2 m.z dZCorner = true
  reverse : m.J.test D i 11130545 3 Span.J 1 dJCorner r4 p4 m.widths p = true
end Iris71.Certificate.Corridor.Auction.Peak
end

noncomputable section
namespace Iris71.Certificate.Corridor.Auction.Peak.SwiftCornerBook
open Ribbon.Store Iris71.Certificate.Corridor
set_option maxRecDepth 65536
def fastRead (bits packet i : Nat) : Nat :=
  Nat.mod (Nat.shiftRight packet (Nat.mul i bits)) (Nat.shiftLeft 1 bits)

-- Count set bits below the current offset in parallel, summing four bytes at once.
def pop32 (x : Nat) : Nat :=
  let a := Nat.sub x (Nat.land (Nat.shiftRight x 1) 0x55555555)
  let b := Nat.add (Nat.land a 0x33333333) (Nat.land (Nat.shiftRight a 2) 0x33333333)
  let c := Nat.land (Nat.add b (Nat.shiftRight b 4)) 0x0f0f0f0f
  Nat.mod (Nat.shiftRight (Nat.mul c 0x01010101) 24) 256

def entry2T32 (n w sw masks offs smalls larges i : Nat) : Nat :=
  match Nat.ble n i with
  | true => 0
  | false =>
    let b := Nat.shiftRight i 5
    let r := Nat.mod i 32
    let m := fastRead 32 masks b
    let rank := Nat.add (fastRead 14 offs b) (pop32 (Nat.mod m (Nat.shiftLeft 1 r)))
    match Nat.beq (Nat.mod (Nat.shiftRight m r) 2) 1 with
    | true => fastRead w larges rank
    | false => fastRead sw smalls (Nat.sub i rank)

def entryTopK32 (n w db dict masks offs idxs larges i : Nat) : Nat :=
  match Nat.ble n i with
  | true => 0
  | false =>
    let b := Nat.shiftRight i 5
    let r := Nat.mod i 32
    let m := fastRead 32 masks b
    let rank := Nat.add (fastRead 14 offs b) (pop32 (Nat.mod m (Nat.shiftLeft 1 r)))
    match Nat.beq (Nat.mod (Nat.shiftRight m r) 2) 1 with
    | true => fastRead w larges rank
    | false => fastRead w dict (fastRead db idxs (Nat.sub i rank))

def entryLinB (n w P Bshift sw ew pref blks res i : Nat) : Nat :=
  match Nat.ble n i with
  | true => 0
  | false =>
    match Nat.ble P i with
    | false => fastRead w pref i
    | true =>
      let k := Nat.sub i P
      let b := Nat.shiftRight k Bshift
      let r := Nat.mod k (Nat.shiftLeft 1 Bshift)
      let bw := Nat.add (Nat.add w sw) 1
      let blk := fastRead bw blks b
      let base := Nat.mod blk (Nat.shiftLeft 1 w)
      let sl := Nat.mod (Nat.shiftRight blk w) (Nat.shiftLeft 1 sw)
      let neg := Nat.mod (Nat.shiftRight blk (Nat.add w sw)) 2
      let e := fastRead ew res k
      match Nat.beq neg 0 with
      | true => Nat.add (Nat.add base (Nat.mul sl r)) e
      | false => Nat.sub (Nat.add base e) (Nat.mul sl r)


def entryRLEAux (sb vb data i lo hi : Nat) : Nat → Nat
  | 0 => (fastRead (sb + vb) data lo) >>> sb
  | fuel+1 =>
    if lo + 1 >= hi then (fastRead (sb + vb) data lo) >>> sb
    else
      let mid := (lo + hi) >>> 1
      let st := (fastRead (sb + vb) data mid) % (Nat.shiftLeft 1 sb)
      if i < st then entryRLEAux sb vb data i lo mid fuel
      else entryRLEAux sb vb data i mid hi fuel

def entryRLE (n nr sb vb data i : Nat) : Nat :=
  if i >= n then 0 else entryRLEAux sb vb data i 0 nr 24

def decD2TAux (w sw sm lg : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, _, acc => acc
  | rem + 1, m, smi, lgi, bit, acc =>
    if (m >>> bit) % 2 = 1 then
      let v := fastRead w lg lgi
      decD2TAux w sw sm lg rem m smi (lgi + 1) (bit + 1) v
    else
      let z := fastRead sw sm smi
      let v := if Nat.mod z 2 = 0 then acc + (Nat.shiftRight z 1) else acc - ((Nat.shiftRight z 1) + 1)
      decD2TAux w sw sm lg rem m (smi + 1) lgi (bit + 1) v

def entryDelta2T16 (n w sw masks offs sm lg i : Nat) : Nat :=
  if i >= n then 0
  else
    let b := i >>> 4
    let r := i % 16
    let m := fastRead 16 masks b
    let off := fastRead 14 offs b
    let base := fastRead w lg off
    if r = 0 then base
    else
      let smOff := b * 16 - off
      decD2TAux w sw sm lg r m smOff (off + 1) 1 base

def mkStrip (g00 u00 w00 g01 u01 w01 g10 u10 w10 g11 u11 w11 k0 b0 k1 b1 rt : Nat) : Nat :=
  g00 + (Nat.shiftLeft u00 20) + (Nat.shiftLeft w00 40) + (Nat.shiftLeft g01 59) + (Nat.shiftLeft u01 79) + (Nat.shiftLeft w01 99) +
  (Nat.shiftLeft g10 118) + (Nat.shiftLeft u10 138) + (Nat.shiftLeft w10 158) + (Nat.shiftLeft g11 177) + (Nat.shiftLeft u11 197) + (Nat.shiftLeft w11 217) +
  (Nat.shiftLeft k0 236) + (Nat.shiftLeft b0 253) + (Nat.shiftLeft k1 275) + (Nat.shiftLeft b1 292) + (Nat.shiftLeft rt 314)

def decDV (base sw rw n : Nat) : Nat × Nat :=
  if Nat.mod n 2 = 0 then
    let z := (Nat.shiftRight n 1) % (Nat.shiftLeft 1 sw)
    let v := if Nat.mod z 2 = 0 then base + (Nat.shiftRight z 1) else base - ((Nat.shiftRight z 1) + 1)
    (v, n >>> (sw + 1))
  else
    ((Nat.shiftRight n 1) % (Nat.shiftLeft 1 rw), n >>> (rw + 1))

def decChainStrips : Nat → Bool → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → List Nat × Nat
  | 0, _, _, _, _, _, _, _, _, _, _, n => ([], n)
  | k + 1, isFirst, pg01, pu01, pw01, pg11, pu11, pk0, pb0, prt, pdrop, n =>
    if isFirst then
      let g00 := Nat.mod n 1048576; let n := Nat.shiftRight n 20
      let u00 := Nat.mod n 1048576; let n := Nat.shiftRight n 20
      let w00 := Nat.mod n 524288; let n := Nat.shiftRight n 19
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
      let k0 := Nat.mod n 131072; let n := Nat.shiftRight n 17
      let b0 := Nat.mod n 4194304; let n := Nat.shiftRight n 22
      let kv := decDV k0 11 17 n
      let k1 := kv.1
      let n := kv.2
      let kv := decDV b0 11 22 n
      let b1 := kv.1
      let n := kv.2
      let rt := Nat.mod n 16384; let n := Nat.shiftRight n 14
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
    let isOne := Nat.mod n 2; let n := Nat.shiftRight n 1
    let hasTail := Nat.mod n 2; let n := Nat.shiftRight n 1
    let bigU := Nat.mod n 2; let n := Nat.shiftRight n 1
    let ns := Nat.mod n 256; let n := Nat.shiftRight n 8
    let z := Nat.mod n 8388608; let n := Nat.shiftRight n 23
    let a := Nat.mod n 67108864; let n := Nat.shiftRight n 26
    let t := Nat.mod n 33554432; let n := Nat.shiftRight n 25
    let kv := if bigU = 1 then (Nat.mod n 1152921504606846976, Nat.shiftRight n 60) else (Nat.mod n 134217728, Nat.shiftRight n 27)
    let u := kv.1
    let n := kv.2
    let c := Nat.mod n 134217728; let n := Nat.shiftRight n 27
    let d := Nat.mod n 67108864; let n := Nat.shiftRight n 26
    let cut0 := Nat.mod n 16384; let n := Nat.shiftRight n 14
    let (w, b, s, v, g, r, cut1, n) :=
      if isOne = 1 then (z, a, t, u, c, d, cut0, n)
      else
        let bigV := Nat.mod n 2; let n := Nat.shiftRight n 1
        let w := Nat.mod n 8388608; let n := Nat.shiftRight n 23
        let b := Nat.mod n 67108864; let n := Nat.shiftRight n 26
        let s := Nat.mod n 33554432; let n := Nat.shiftRight n 25
        let kv := if bigV = 1 then (Nat.mod n 1152921504606846976, Nat.shiftRight n 60) else (Nat.mod n 134217728, Nat.shiftRight n 27)
        let v := kv.1
        let n := kv.2
        let g := Nat.mod n 134217728; let n := Nat.shiftRight n 27
        let r := Nat.mod n 67108864; let n := Nat.shiftRight n 26
        let cut1 := Nat.mod n 16384; let n := Nat.shiftRight n 14
        (w, b, s, v, g, r, cut1, n)
    let (o, lo, hi, e, f, n) :=
      if hasTail = 1 then
        let o := Nat.mod n 1024; let n := Nat.shiftRight n 10
        let lo := Nat.mod n 8192; let n := Nat.shiftRight n 13
        let hi := Nat.mod n 8192; let n := Nat.shiftRight n 13
        let e := Nat.mod n 8192; let n := Nat.shiftRight n 13
        let f := Nat.mod n 16384; let n := Nat.shiftRight n 14
        (o, lo, hi, e, f, n)
      else (0, 0, 0, 0, 0, n)
    let kv := decChainStrips ns true 0 0 0 0 0 0 0 0 0 n
    let xs := kv.1
    let n := kv.2
    let card : Ribbon.Store.Card := ⟨both ⟨z,a,t⟩ ⟨w,b,s⟩, both ⟨u,c,d,cut0⟩ ⟨v,g,r,cut1⟩, o, lo, hi, e, f, xs⟩
    card :: decCardsAux k n

def decChunk (n : Nat) : List Ribbon.Store.Card :=
  decCardsAux (Nat.mod n 64) (Nat.shiftRight n 6)

def decChunks : List Nat → List Ribbon.Store.Card
  | [] => []
  | c :: cs => decChunk c ++ decChunks cs

def entryW128 (n topC data i : Nat) : Nat :=
  if i >= n then 0
  else
    let v := fastRead 128 data i
    (v % 16777216) + ((v >>> 24) <<< 40) + (Nat.shiftLeft topC 144)


end Iris71.Certificate.Corridor.Auction.Peak.SwiftCornerBook
end

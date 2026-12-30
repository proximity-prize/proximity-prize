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
  ⟨3,(15386/1000),(179983597752/1332089297027),(88024/21672),(346153454376534/166511162128375),11,(1270500968659183/1000000000000000000),(3/100),Or.inl rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
def dGPeak : DualRate := ⟨1000000000000000000000,4061646363971945367294,2078860359581541454493,2223366154074905937636,23118022,10305865520199901,22587668,5981749139843208,1069512025580425413597,188987305416503768591,380478131297543410409⟩
theorem okGPeak : dGPeak.Valid mGPeak 100000000 (109/100) := by
  constructor <;> norm_num [dGPeak,mGPeak,rat]
def mHPeak : Motion :=
  ⟨4,(15386/1000),(179983597752/1332089297027),(88024/28896),(461537939168712/166511162128375),11,(1270500968659183/1000000000000000000),(303/10000),Or.inr rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
def dHPeak : DualRate := ⟨1000000000000000000000,3046234772978959025470,2078860359581541454493,2223366154074905937636,30824030,7729399140149926,30116891,4486311854882406,1069512025580425413597,251983073888671691454,892944642575826119038⟩
theorem okHPeak : dHPeak.Valid mHPeak 100000000 (109/100) := by
  constructor <;> norm_num [dHPeak,mHPeak,rat]
def strongPeak : Terms (15386/1000) where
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
  ⟨3,(15386/1000),(179983597752/1332089297027),(34265/10000),(346153454376534/166511162128375),11,(1270500968659183/1000000000000000000),(3/100),Or.inl rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
def dZPeak : DualRate := ⟨1000000000000000000000,3426500000000000000000,2078860359581541454493,2223366154074905937636,27403249,8694269525334007,22587668,5981749139843208,1069512025580425413597,188987305416503768591,380478131297543410409⟩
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
    chargeOuter dgPeak i.gap 11673472 (a.z j) (a.w j) (a.token j) r4 p4 (maxClock i xx) u4 v4

def Supply.ticks (a : Supply) (p : Sheet) :=
  allN (p.n+1) fun j => a.has (p.tick j+1) (p.row j).C 1 (a.tick j)

structure Times where
  ranges : Rows
  dart : ℕ → ℕ

def Times.goal (t : Times) (i : Bin) (s : Supply) (factor : ℕ) (c : Cards) (d : DualRate) :=
  t.ranges.check 215000 i.stop fun j =>
    let z := t.ranges.z (j+1)
    let w := t.ranges.w j
    let m := t.dart j
    if factor*146000000000 < w then true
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

def Manifest.choose (m : Manifest) (slot : ℕ) : Times :=
  if slot=0 then m.base else if slot=1 then m.front else if slot=4 then m.fifth else m.side

def Manifest.clock (m : Manifest) (i : Bin) :=
  if i.lo = 0 then true else
  clockTable 1024 100000000 215000 i.gap (i.stop-215000) 170000 i.lo 200 fourthR twoThirds m.widths

def Manifest.payable (m : Manifest) (p : Sheet) :=
  p.rate.lots.all fun a => decide (a.slot ≤ 4) && a.affords (m.choose a.slot).ranges

structure Stamped (m : Manifest) (i : Bin) (p : Sheet) : Prop where
  clock : m.clock i = true
  outer : m.outer.check i m.widths = true
  ticks : m.outer.ticks p = true
  base : m.g.test i 11673472 2 Span.g 2 dgPeak r3 p3 m.widths p = true
  front : m.h.test i 11673472 3 Span.h 1 dhPeak r4 p4 m.widths p = true
  strong : m.G.test i 11673472 2 Span.G 2 dGPeak r3 p3 m.widths p = true
  high : m.H.test i 11673472 3 Span.H 1 dHPeak r4 p4 m.widths p = true
  fifth : m.z.ok (config i 2) 11673472 r3 p3 (maxClock i m.widths) = true
  fees : m.payable p = true
  g : m.base.goal i m.outer 2 m.g.cards dgPeak = true
  h : m.front.goal i m.outer 1 m.h.cards dhPeak = true
  side : m.side.goal i m.outer 1 [] dgPeak = true
  z : m.fifth.goal i m.outer 2 m.z dZPeak = true
end Iris71.Certificate.Corridor.Auction.Peak
end

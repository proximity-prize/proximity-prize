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

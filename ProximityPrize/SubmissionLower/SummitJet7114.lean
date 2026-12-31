import ProximityPrize.SubmissionLower.QuinticScene
import ProximityPrize.SubmissionLower.SummitBoost7114
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
noncomputable section
namespace Iris71.Certificate.Interval
open Iris71.Geo
def mgPeak : Motion :=
  ⟨3,(15058/1000),(179983597752/1332089297027),(95307986/24914673),(338774126868702/166511162128375),11,(1270500968659183/1000000000000000000),(3/100),Or.inl rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
def dgPeak : DualRate := ⟨1000000000000000000000,3825375753476676173915,2034543045273550709850,2179267973803466111035,24513298,9693475694101433,22587668,5981749139843208,1071133873950775359227,184958458661231882714,356659990800106885148⟩
theorem okgPeak : dgPeak.Valid mgPeak 100000000 (1002473/866200) := by
  constructor <;> norm_num [dgPeak,mgPeak,rat]

def mhPeak : Motion :=
  ⟨4,(15058/1000),(179983597752/1332089297027),(3389035031273/1149396914400),(451698835824936/166511162128375),11,(1270500968659183/1000000000000000000),(303/10000),Or.inr rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
def dhPeak : DualRate := ⟨1000000000000000000000,2948533260194212332748,2034543045273550709850,2179267973803466111035,31803126,7471562882408624,30116891,4486311854882406,1071133873950775359227,246611278214975843619,837045816325883412154⟩
theorem okhPeak : dhPeak.Valid mhPeak 100000000 (346855658/308010091) := by
  constructor <;> norm_num [dhPeak,mhPeak,rat]

def billPeak : Terms (15058/1000) where
  g := mgPeak
  h := mhPeak
  gl := dgPeak
  hl := dhPeak
  gc := by constructor <;> norm_num [mgPeak,baseProjection,topRate,Dual.V]
  hc := by constructor <;> norm_num [mhPeak,Projection.lens,topRate,Dual.V]
  gm := by norm_num [baseProjection,mgPeak]
  hm := by norm_num [Projection.lens,mhPeak]
  limits := rfl
  amount := rfl
  gv := by
    convert okgPeak using 1
    norm_num [Lens.cutoff,baseProjection,topRate,mgPeak]
  hv := by
    convert okhPeak using 1
    norm_num [Lens.cutoff,Projection.lens,topRate,mhPeak]

def mgPeakB : MotionB := ⟨mgPeak, 1061/1000⟩
def dgPeakB : DualRateB := ⟨dgPeak, 1061⟩
theorem okgPeakB : dgPeakB.Valid mgPeakB 100000000 (1002473/866200) := by
  constructor <;> norm_num [dgPeakB,dgPeak,mgPeakB,mgPeak,rat]

def mg0PeakB : MotionB := ⟨mgPeak, 1000/1000⟩
def dg0PeakB : DualRateB := ⟨dgPeak, 1000⟩
theorem okg0PeakB : dg0PeakB.Valid mg0PeakB 100000000 (1002473/866200) := by
  constructor <;> norm_num [dg0PeakB,dgPeak,mg0PeakB,mgPeak,rat]

def mhPeakB : MotionB := ⟨mhPeak, 1000/1000⟩
def dhPeakB : DualRateB := ⟨dhPeak, 1000⟩
theorem okhPeakB : dhPeakB.Valid mhPeakB 100000000 (346855658/308010091) := by
  constructor <;> norm_num [dhPeakB,dhPeak,mhPeakB,mhPeak,rat]

def billPeakB : TermsB (15058/1000) where
  g := mgPeakB
  h := mhPeakB
  gl := dgPeakB
  hl := dhPeakB
  gc := billPeak.gc
  hc := billPeak.hc
  gm := billPeak.gm
  hm := billPeak.hm
  limits := rfl
  amount := rfl
  gv := by
    convert okgPeakB using 1
    norm_num [Lens.cutoff,baseProjection,topRate,mgPeakB,mgPeak]
  hv := by
    convert okhPeakB using 1
    norm_num [Lens.cutoff,Projection.lens,topRate,mhPeakB,mhPeak]

def billPeak0B : TermsB (15058/1000) where
  g := mg0PeakB
  h := mhPeakB
  gl := dg0PeakB
  hl := dhPeakB
  gc := billPeak.gc
  hc := billPeak.hc
  gm := billPeak.gm
  hm := billPeak.hm
  limits := rfl
  amount := rfl
  gv := by
    convert okg0PeakB using 1
    norm_num [Lens.cutoff,baseProjection,topRate,mg0PeakB,mgPeak]
  hv := by
    convert okhPeakB using 1
    norm_num [Lens.cutoff,Projection.lens,topRate,mhPeakB,mhPeak]

end Iris71.Certificate.Interval
end

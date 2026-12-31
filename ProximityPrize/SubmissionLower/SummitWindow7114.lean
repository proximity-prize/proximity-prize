import ProximityPrize.SubmissionLower.QuinticScene
import ProximityPrize.SubmissionLower.SummitMeter7114
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
section
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Koala73.Geometry Koala6971.Order2 Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 Atlas71.Lift Iris71.Geo.Radial.Quintic

def peak7114 : Panel := ⟨x88021_64486,4817,1033,1165,827,0,11372577,15058⟩
theorem peak_valid : peak7114.Ready := ⟨valid88021_64486,by decide +kernel⟩
end Atlas71.Physical.Mixed.Numeric
end
end
namespace Iris71.Certificate.Corridor.Settlement
def peakCost (i : Bin) : ℕ :=
  if i.lo = 0 then 2562473332201923678 else
  if i.lo = 1250 then 2560121749549126507 else
  if i.lo = 2602 then 2557114715852416684 else
  if i.lo = 4072 then 2555155038532292834 else
  if i.lo = 4832 then 2554439170113942876 else
  if i.lo = 5067 then 2554029067669383896 else
  if i.lo = 5190 then 2553701720148975505 else
  if i.lo = 5294 then 2553289850497775728 else
  if i.lo = 5408 then 2552950985648564925 else
  if i.lo = 5504 then 2552812231323671354 else
  if i.lo = 5544 then 2552628517031500665 else
  if i.lo = 5591 then 2552429028097563451 else
  if i.lo = 5640 then 2552204965050490332 else
  if i.lo = 5693 then 2552012999301362008 else
  if i.lo = 5738 then 2551822632385720040 else
  if i.lo = 5788 then 2551630954448723014 else
  if i.lo = 5830 then 2551417760507356453 else
  if i.lo = 5878 then 2551139742601551740 else
  if i.lo = 5936 then 2550838342155216381 else
  if i.lo = 5997 then 2550510445950037079 else
  if i.lo = 6066 then 2550123282960559659 else
  if i.lo = 6137 then 2549701296560800822 else
  if i.lo = 6216 then 2549361741919246904 else
  if i.lo = 6270 then 2549175905923035356 else
  if i.lo = 6297 then 2549067679770984662 else
  if i.lo = 6313 then 2548996981396323829 else
  if i.lo = 6323 then 2548942255857934894 else
  if i.lo = 6331 then 2548812021080473261 else
  if i.lo = 6351 then 2548688650373774916 else
  if i.lo = 6369 then 2548639528766220615 else
  if i.lo = 6375 then 2548611231511364656 else
  if i.lo = 6379 then 2548523782083265248 else
  if i.lo = 6394 then 2548448024594534357 else
  if i.lo = 6404 then 2548409429074141908 else
  if i.lo = 6409 then 2548376992679454813 else
  if i.lo = 6415 then 2548327625227924755 else
  if i.lo = 6424 then 2548081603199503643 else
  if i.lo = 6463 then 2547406776958536302 else
  if i.lo = 6554 then 2546551123300853661 else
  if i.lo = 6658 then 2545495954013380140 else
  if i.lo = 6769 then 2544158843253105037 else
  if i.lo = 6883 then 2542464015359578812 else
  if i.lo = 6999 then 2540224896621656514 else
  if i.lo = 7115 then 2539935920128836864 else
  if i.lo = 7240 then 2539932087582192003 else
  if i.lo = 7293 then 2539902267134518955 else
  if i.lo = 7351 then 2539867929173883456 else
  if i.lo = 7411 then 2539864970677169879 else
  if i.lo = 7443 then 2539845850044511829 else
  if i.lo = 7478 then 2539834986932969555 else
  if i.lo = 7507 then 2539839926081343254 else
  if i.lo = 7519 then 2539833316134615448 else
  if i.lo = 7529 then 2539833930390780701 else
  if i.lo = 7537 then 2539825466360633461 else
  if i.lo = 7549 then 2539741649919281563 else
  if i.lo = 7645 then 2539649122194842064 else
  if i.lo = 7800 then 2539464140530137943 else
  0
theorem peakSafe : audit 11372577 15058 peakCost (bp0::peakLane) = true := by decide +kernel
end Iris71.Certificate.Corridor.Settlement
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Koala73.Geometry
open Koala6971.Order2 (Source2)
open K1_14 (L)
open K1 (K)
open Iris71 Iris71.Geo Iris71.Certificate.Corridor
open Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {h i m : ℕ} {U : Submodule L Source2} {p : Panel}
variable {g : Decoders} {t : Finset K} {w z : K}
open Module
namespace View
def PeakPicked (g : Decoders) (w : K) (t : Finset K) (h : ℕ) (p : Panel) :=
  ∃ (N : Net Ω (Fin 5)) (rows : Layers (Dual.val p.mass)) (i j : Bin),
    Selection N (p.cost h*p.slope) (p.cost h*1000) (p.slope/1000:ℚ) rows 5135242 (bp0::peakLane) i j ∧
    (Settlement.mkFrame p.mass p.slope i j).safe (Settlement.peakCost i) ∧
    (∀ z ∈ t, N.top (RingHom.ker (MvPolynomial.aeval (R:=Ω) (point g w z))) = 0) ∧
    (∀ {F : R}, DivisorBox.Force N (value (j.gap+215100)*Atlas71.Physical.factor (p.cost h*1000)) (p.cost h*1000) F → ¬ DivisorBox.Heavy F 4 1 0 6)

theorem selectPeak (r : View peak7114 h m) (u : peak7114.Works g w t h (bill h m) U) :
    PeakPicked g w t h peak7114 := by
  have hx := r.read u
  obtain ⟨i,j,hl,hb,hn⟩ := boundsPeak (r.meter u)
    ⟨g,w,t,peak7114.cost h*peak7114.slope,Atlas71.Physical.Revised.limits,
      (by change 2*(3*(h-0)*1000) ≤ 3*(h-0)*15058;omega),fun _ _ => Iff.rfl⟩ (G:=(peak7114.cost h*peak7114.slope))
    (by change 3*(h-0)*15058 ≤ 1000*(47*(h-0));omega)
    hx.weights hx.left hx.right
  exact ⟨_,_,i,j,⟨hx,hl,hb⟩,
    Settlement.audit.safe Settlement.peakSafe hl.row hl.chosen hl.adjacent,
    fun _ hz => r.sample hz, hn⟩

end View
end Atlas71.Physical.Mixed.Numeric
end

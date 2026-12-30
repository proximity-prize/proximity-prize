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

def peak7114 : Panel := ⟨x88021_64486,4817,1049,1124,883,0,11673472,15386⟩
theorem peak_valid : peak7114.Ready := ⟨valid88021_64486,by decide +kernel⟩
end Atlas71.Physical.Mixed.Numeric
end
end
namespace Iris71.Certificate.Corridor.Settlement
def peakCost (i : Bin) : ℕ :=
  if i.lo = 0 then 2386908114241700814 else
  if i.lo = 1250 then 2114929502608858031 else
  if i.lo = 2602 then 2412023533245112651 else
  if i.lo = 4072 then 2413799189449866721 else
  if i.lo = 4832 then 2399663132957201195 else
  if i.lo = 5067 then 2406248273574429488 else
  if i.lo = 5190 then 2410544660667447902 else
  if i.lo = 5294 then 2415511903326993746 else
  if i.lo = 5408 then 2415540864477909784 else
  if i.lo = 5504 then 2407150795617994098 else
  if i.lo = 5544 then 2413543546190551148 else
  if i.lo = 5591 then 2413032631908952582 else
  if i.lo = 5640 then 2414919818782316588 else
  if i.lo = 5693 then 2408246933025783371 else
  if i.lo = 5738 then 2410268191425737639 else
  if i.lo = 5788 then 2413325500464611591 else
  if i.lo = 5830 then 2408736925264600059 else
  if i.lo = 5878 then 2411948470339093483 else
  if i.lo = 5936 then 2410878535077477612 else
  if i.lo = 5997 then 2414671440471351789 else
  if i.lo = 6066 then 2405637157948459832 else
  if i.lo = 6137 then 2413413513837771067 else
  if i.lo = 6216 then 2414751857828288264 else
  if i.lo = 6270 then 2413010799897098554 else
  if i.lo = 6297 then 2413949472895590053 else
  if i.lo = 6313 then 2413876162718438250 else
  if i.lo = 6323 then 2414115706522618476 else
  if i.lo = 6331 then 2413570147720094481 else
  if i.lo = 6351 then 2413961393083482098 else
  if i.lo = 6369 then 2414019106489146072 else
  if i.lo = 6375 then 2414547168502911704 else
  if i.lo = 6379 then 2412681020417921561 else
  if i.lo = 6394 then 2413676886251537543 else
  if i.lo = 6404 then 2413735732546047099 else
  if i.lo = 6409 then 2412078485478830055 else
  if i.lo = 6415 then 2400410102227411094 else
  if i.lo = 6424 then 2407700610646442208 else
  if i.lo = 6463 then 2406573888965128586 else
  if i.lo = 6554 then 2408063821759315091 else
  if i.lo = 6658 then 2396496852650844166 else
  if i.lo = 6769 then 2394784772595792680 else
  if i.lo = 6883 then 2412536727376769079 else
  if i.lo = 6999 then 2405439430958864824 else
  if i.lo = 7115 then 2412149105777185798 else
  if i.lo = 7240 then 2411655323552370173 else
  if i.lo = 7293 then 2410307458854647887 else
  if i.lo = 7351 then 2407156052974733954 else
  if i.lo = 7411 then 2407898092860716860 else
  if i.lo = 7443 then 2409010461216309376 else
  if i.lo = 7478 then 2411029049252603300 else
  if i.lo = 7507 then 2410388336196408238 else
  if i.lo = 7519 then 2410226893847823039 else
  if i.lo = 7529 then 2409952955344736164 else
  if i.lo = 7537 then 2411346766260472500 else
  if i.lo = 7549 then 2362939215875326193 else
  if i.lo = 7645 then 2351498186044833612 else
  if i.lo = 7800 then 2387949786256007554 else
  if i.lo = 8100 then 2246209297010195414 else
  if i.lo = 8400 then 1347121039383018260 else
  0
theorem peakSafe : audit 11673472 15386 peakCost (bp0::peakLane) = true := by decide +kernel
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
    Selection N (p.cost h*p.slope) (p.cost h*1000) (p.slope/1000:ℚ) rows 6199157 (bp0::peakLane) i j ∧
    (Settlement.mkFrame p.mass p.slope i j).safe (Settlement.peakCost i) ∧
    ∀ z ∈ t, N.top (RingHom.ker (MvPolynomial.aeval (R:=Ω) (point g w z))) = 0

theorem selectPeak (r : View peak7114 h m) (u : peak7114.Works g w t h (bill h m) U) :
    PeakPicked g w t h peak7114 := by
  have hx := r.read u
  obtain ⟨i,j,hl,hb⟩ := boundsPeak (r.meter u) (G:=(peak7114.cost h*peak7114.slope))
    (by change 3*(h-0)*15386 ≤ 1000*(48*(h-0));omega)
    hx.weights hx.left hx.right
  exact ⟨_,_,i,j,⟨hx,hl,hb⟩,
    Settlement.audit.safe Settlement.peakSafe hl.row hl.chosen hl.adjacent,fun _ hz => r.sample hz⟩

end View
end Atlas71.Physical.Mixed.Numeric
end

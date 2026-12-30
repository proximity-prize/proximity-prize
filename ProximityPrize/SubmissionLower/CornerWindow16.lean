import ProximityPrize.SubmissionLower.TwoPane7112
import ProximityPrize.SubmissionLower.CornerLane16
import ProximityPrize.SubmissionLower.QuinticScene
set_option Elab.async false
set_option linter.all false

section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Iris71.Certificate.Corridor
theorem approvedCorner {L : Layers (value 11360328)} {s : ℕ}
    (h : Ticketed L (Iris71.Geo.Prices 5135242 (cb0::cornerLane)) s) :
    Ticketed L (available feesPeak) s :=
  from_prices (by decide +kernel) (by decide +kernel) h
end Iris71.Certificate.Corridor
noncomputable section
namespace Iris71.Certificate.Corridor
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open Iris71.Geo Iris71.Geo.DivisorBox
open scoped Classical
variable {N : Net Ω (Fin 5)} {G h b₀ : ℕ}
local notation "unitC" => Atlas71.Physical.factor
theorem boundsCorner {L : Layers (value 11360328)}
    (m : Meter N h b₀ L) (pr : Presented N (3*h*b₀)) (hd : G ≤ b₀*(47*h)) (q : Weigh N G (3*h*b₀))
    (hL : Focus N firstProjection.π fourSlots (rest firstProjection.o Atlas71.Physical.Revised.limits) (unitC (3*h*b₀)) 4 L)
    (hR : Focus N secondProjection.π fourSlots (rest secondProjection.o Atlas71.Physical.Revised.limits) (unitC (3*h*b₀)) 4 L) :
    ∃ i j, Located N (3*h*b₀) L (Prices 5135242 (cb0::cornerLane)) (cb0::cornerLane) i j ∧
      Bounded N (value (j.gap+215100)*unitC (3*h*b₀)) G (3*h*b₀) := by
  obtain ⟨i,j,a⟩ := locate firstCorner routeCorner hL hR
  exact ⟨i,j,a,m.enhanced_bounded pr (gate_of_chosen a.chosen (by decide +kernel))
    (approvedCorner a.good) hd chargesPeak q⟩
end Iris71.Certificate.Corridor
end
end

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Iris71.Certificate.Corridor.Settlement
def cornerCost (i : Bin) : ℕ :=
  if i.lo = 0 then 2097802848269439593 else
  if i.lo = 2200 then 2538095936947202487 else
  if i.lo = 3800 then 2542501896384968548 else
  if i.lo = 4600 then 2540481085522971562 else
  if i.lo = 5050 then 2541605309246924436 else
  if i.lo = 5350 then 2543705048970624946 else
  if i.lo = 5600 then 2544598855076583044 else
  if i.lo = 5800 then 2538495915588498719 else
  if i.lo = 5960 then 2538639915911939059 else
  if i.lo = 6120 then 2536789887532673944 else
  if i.lo = 6320 then 2540596649947829469 else
  if i.lo = 6540 then 2533170535285584497 else
  if i.lo = 6780 then 2532627678002666105 else
  if i.lo = 7050 then 2535168886083243252 else
  if i.lo = 7600 then 2531840203603883724 else
  0
theorem cornerSafe : audit 11360328 14974 cornerCost (cb0::cornerLane) = true := by decide +kernel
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
variable {h i m nh : ℕ} {U : Submodule L Source2} {p : Panel}
variable {g : Decoders} {t : Finset K} {w z : K}
open Module

def peakCorner16 : Panel := ⟨x88021_64474,4800,1031,1042,996,0,11360328,14974⟩

theorem peakCorner16_ok : peakCorner16.Conditions := by
  decide +kernel

namespace View
def CornerPicked (g : Decoders) (w : K) (t : Finset K) (c : ℕ) :=
  ∃ (N : Net Ω (Fin 5)) (rows : Layers (Dual.val 11360328)) (i j : Bin),
    Selection N (c*14974) (c*1000) (14974/1000:ℚ) rows 5135242 (cb0::cornerLane) i j ∧
    (Settlement.mkFrame 11360328 14974 i j).safe (Settlement.cornerCost i) ∧
    ∀ z ∈ t, N.top (RingHom.ker (MvPolynomial.aeval (R:=Ω) (point g w z))) = 0

theorem selectCorner (r : View peakCorner16 h m nh) (u : peakCorner16.Works g w t h (bill h m) nh U) :
    CornerPicked g w t (peakCorner16.cost h) := by
  have hx := r.read u
  obtain ⟨i,j,hl,hb⟩ := boundsCorner (r.meter u)
    ⟨g,w,t,peakCorner16.cost h*peakCorner16.slope,limits,
      (by change 2*(3*(h-0)*1000) ≤ 3*(h-0)*14974;omega),fun _ _ => Iff.rfl⟩ (G:=(peakCorner16.cost h*peakCorner16.slope))
    (by change 3*(h-0)*14974 ≤ 1000*(47*(h-0));omega)
    hx.weights hx.left hx.right
  exact ⟨_,_,i,j,⟨hx,hl,hb⟩,
    Settlement.audit.safe Settlement.cornerSafe hl.row hl.chosen hl.adjacent,fun _ hz => r.sample hz⟩
end View
end Atlas71.Physical.Mixed.Numeric
end

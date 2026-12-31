import ProximityPrize.SubmissionLower.QuinticScene
import ProximityPrize.SubmissionLower.PeakMeter7114
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Iris71.Certificate.Corridor.Settlement
def peakCost (i : Bin) : ℕ :=
  if i.lo = 0 then 2544445764874667297 else
  if i.lo = 1250 then 2542657127844286517 else
  if i.lo = 2602 then 2540330288724924798 else
  if i.lo = 4072 then 2538225407293513605 else
  if i.lo = 4832 then 2537225404245985218 else
  if i.lo = 5067 then 2536906105281557294 else
  if i.lo = 5190 then 2536617144418673686 else
  if i.lo = 5294 then 2536068762126561730 else
  if i.lo = 5408 then 2535859877230673565 else
  if i.lo = 5504 then 2535688973638883390 else
  if i.lo = 5544 then 2535482646753188899 else
  if i.lo = 5591 then 2535321263096749796 else
  if i.lo = 5640 then 2534272994153462865 else
  if i.lo = 5693 then 2533730093870941299 else
  if i.lo = 5738 then 2533876600423312891 else
  if i.lo = 5788 then 2534456031044617102 else
  if i.lo = 5830 then 2533503517287641281 else
  if i.lo = 5878 then 2533299990653293416 else
  if i.lo = 5936 then 2533045782413872501 else
  if i.lo = 5997 then 2532725269681416561 else
  if i.lo = 6066 then 2532766758522850138 else
  if i.lo = 6137 then 2532145459746799044 else
  if i.lo = 6216 then 2531713685021135370 else
  if i.lo = 6270 then 2531771170314908430 else
  if i.lo = 6297 then 2531471150339284990 else
  if i.lo = 6313 then 2531171749121450274 else
  if i.lo = 6323 then 2531438986909815307 else
  if i.lo = 6331 then 2531037241997928100 else
  if i.lo = 6351 then 2531186496399633138 else
  if i.lo = 6369 then 2530749067055694316 else
  if i.lo = 6375 then 2531137499842537040 else
  if i.lo = 6379 then 2530988408175409387 else
  if i.lo = 6394 then 2530831601992307972 else
  if i.lo = 6404 then 2530689696923539304 else
  if i.lo = 6409 then 2530576321092292947 else
  if i.lo = 6415 then 2530828621592639072 else
  if i.lo = 6424 then 2530517615971643194 else
  if i.lo = 6463 then 2529727779230789868 else
  if i.lo = 6554 then 2528687209166174094 else
  if i.lo = 6658 then 2527394328438196188 else
  if i.lo = 6769 then 2525578656216799285 else
  if i.lo = 6883 then 2523573643003560704 else
  if i.lo = 6999 then 2523468496843836263 else
  if i.lo = 7115 then 2523444758416917925 else
  if i.lo = 7240 then 2523373639080955581 else
  if i.lo = 7293 then 2523336099041245588 else
  if i.lo = 7351 then 2523334967947600296 else
  if i.lo = 7411 then 2523339053122966892 else
  if i.lo = 7443 then 2523286906190724471 else
  if i.lo = 7478 then 2523277547645942896 else
  if i.lo = 7507 then 2523337020119556664 else
  if i.lo = 7519 then 2523323411300170119 else
  if i.lo = 7529 then 2523258403850738842 else
  if i.lo = 7537 then 2523576908039126335 else
  if i.lo = 7549 then 2523147678052260178 else
  if i.lo = 7645 then 2523071828113542327 else
  if i.lo = 7800 then 2522857925299922896 else
  0
theorem peakSafe : audit 11431922 15480 peakCost (bp0::peakLane) = true := by decide +kernel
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
namespace View
def PeakPicked (g : Decoders) (w : K) (t : Finset K) (c : ℕ) :=
  ∃ (N : Net Ω (Fin 5)) (rows : Layers (Dual.val 11431922)) (i j : Bin),
    Selection N (c*15480) (c*1000) (15480/1000:ℚ) rows 5135242 (bp0::peakLane) i j ∧
    (Settlement.mkFrame 11431922 15480 i j).safe (Settlement.peakCost i) ∧
    ∀ z ∈ t, N.top (RingHom.ker (MvPolynomial.aeval (R:=Ω) (point g w z))) = 0

theorem selectPeak (r : View peak7114 h m nh) (u : peak7114.Works g w t h (bill h m) nh U) :
    PeakPicked g w t (peak7114.cost h) := by
  have hx := r.read u
  obtain ⟨i,j,hl,hb⟩ := boundsPeak (r.meter u)
    ⟨g,w,t,peak7114.cost h*peak7114.slope,limits,
      (by change 2*(3*(h-0)*1000) ≤ 3*(h-0)*15480;omega),fun _ _ => Iff.rfl⟩ (G:=(peak7114.cost h*peak7114.slope))
    (by change 3*(h-0)*15480 ≤ 1000*(47*(h-0));omega)
    hx.weights hx.left hx.right
  exact ⟨_,_,i,j,⟨hx,hl,hb⟩,
    Settlement.audit.safe Settlement.peakSafe hl.row hl.chosen hl.adjacent,fun _ hz => r.sample hz⟩

theorem selectPeakShift16 (r : View peakShift16 h m nh) (u : peakShift16.Works g w t h (bill h m) nh U) :
    PeakPicked g w t (peakShift16.cost h) := by
  have hx := r.read u
  obtain ⟨i,j,hl,hb⟩ := boundsPeak (r.meter u)
    ⟨g,w,t,peakShift16.cost h*peakShift16.slope,limits,
      (by change 2*(3*(h-22)*1000) ≤ 3*(h-22)*15480;omega),fun _ _ => Iff.rfl⟩ (G:=(peakShift16.cost h*peakShift16.slope))
    (by change 3*(h-22)*15480 ≤ 1000*(47*(h-22));omega)
    hx.weights hx.left hx.right
  exact ⟨_,_,i,j,⟨hx,hl,hb⟩,
    Settlement.audit.safe Settlement.peakSafe hl.row hl.chosen hl.adjacent,fun _ hz => r.sample hz⟩

end View
end Atlas71.Physical.Mixed.Numeric
end

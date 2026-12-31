import ProximityPrize.SubmissionLower.PeakJourney7114
import ProximityPrize.SubmissionLower.CornerLane16
import ProximityPrize.SubmissionLower.RevisedBoundary
import ProximityPrize.SubmissionLower.RevisedClosing
import ProximityPrize.SubmissionLower.CornerForest16
import ProximityPrize.SubmissionLower.RevisedService
import ProximityPrize.SubmissionLower.PeakAllocation7114
import ProximityPrize.SubmissionLower.PeakRedeem7114
import ProximityPrize.SubmissionLower.RevisedRetain
import ProximityPrize.SubmissionLower.CornerJet16

section PackCornerMeter16
set_option Elab.async false
set_option linter.all false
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
end PackCornerMeter16

section PackCornerWindow16
set_option Elab.async false
set_option linter.all false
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

def peakCorner16 : Panel := ⟨x88021_64474,4800,1070,1081,1035,0,11360328,14974⟩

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
end PackCornerWindow16

section PackCornerNarrow16
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Iris71.Certificate.Corridor

def feesNarrow : List (ℕ × ℕ) := [(1024, 5135242), (937, 5108571), (863, 5042260), (809, 4967350), (788, 4931963), (767, 4892990), (745, 4848252), (718, 4787780), (700, 4743995), (674, 4675753), (651, 4610366), (1, 17305)]
def shapeNarrow : Shape := ⟨4,1,0,6⟩
def partsNarrow : List Block := [⟨200,16071723519493131305415475200000⟩,⟨200,15629523127360789917332275200000⟩,⟨200,15196297252363875048289075200000⟩,⟨200,14771926729907768330285875200000⟩,⟨200,14356293168303220995322675200000⟩,⟨200,13949278948766353875399475200000⟩,⟨200,13550767225418657402516275200000⟩,⟨200,13160641925286991608673075200000⟩,⟨200,12778787748303586125869875200000⟩,⟨200,12405090167306040186106675200000⟩,⟨200,12039435428037322621383475200000⟩,⟨200,11681710549145771863700275200000⟩,⟨200,11331803322185095945057075200000⟩,⟨200,10989602311614372497453875200000⟩,⟨200,10654996854798048752890675200000⟩,⟨200,10327877062005941543367475200000⟩,⟨200,10008133816413237300884275200000⟩,⟨200,9695658774100492057441075200000⟩,⟨200,9390344364053631445037875200000⟩,⟨200,9092083788163950695674675200000⟩,⟨200,8800771021228114641351475200000⟩,⟨200,8516300810948157714068275200000⟩,⟨200,8238568677931483945825075200000⟩,⟨200,7967470915690866968621875200000⟩,⟨200,7702904590644450014458675200000⟩,⟨200,7444767542115745915335475200000⟩,⟨200,7192958382333637103252275200000⟩,⟨200,6947376496432375610209075200000⟩,⟨200,6707922042451583068205875200000⟩,⟨200,6474495951336250709242675200000⟩,⟨200,6246999926936739365319475200000⟩,⟨200,6025336446008779468436275200000⟩,⟨200,4261262275168763644064563200000⟩,⟨200,2547127482285449895424819200000⟩,⟨200,2363940117940527055975219200000⟩,⟨200,2190128279086235855565619200000⟩,⟨200,2025403024619455910196019200000⟩,⟨200,1869478946718756435866419200000⟩,⟨200,1722074170844396248576819200000⟩,⟨200,1582910355738323764327219200000⟩,⟨200,1451712693424176999117619200000⟩,⟨200,1328209909207283568948019200000⟩,⟨200,1212134261674660689818419200000⟩,⟨200,1103221542695015177728819200000⟩,⟨200,1001211077418743448679219200000⟩,⟨200,905845724277931518669619200000⟩,⟨200,816871874986355003700019200000⟩,⟨200,734039454539479119770419200000⟩,⟨200,657101921214458682880819200000⟩,⟨200,585816266570138109031219200000⟩,⟨200,519943015447051414221619200000⟩,⟨200,459246225967422214452019200000⟩,⟨200,403493489535163725722419200000⟩,⟨200,352455930835878764032819200000⟩,⟨200,305908207836859745383219200000⟩,⟨200,263628511787088685773619200000⟩,⟨200,225398567217237201204019200000⟩,⟨200,191003631939666507674419200000⟩,⟨200,160232497048427421184819200000⟩,⟨200,132877486919260357735219200000⟩,⟨200,108734459209595333325619200000⟩,⟨200,87602804858551963956019200000⟩,⟨200,69285448086939465626419200000⟩,⟨200,53588846397256654336819200000⟩,⟨200,40322990573691946087219200000⟩,⟨200,29301404682123356877619200000⟩,⟨200,20341146070118502708019200000⟩,⟨200,13262805366934599578419200000⟩,⟨200,7890506483518463488819200000⟩,⟨200,4051906612506510439219200000⟩,⟨200,1578196228224756429619200000⟩,⟨200,304099086688817460019200000⟩,⟨47,2075688699676820766720000⟩]
theorem readyNarrow : shapeNarrow.fastSound partsNarrow = true := by decide +kernel
theorem certifiedNarrow : EnhancedLicensed shapeNarrow 3 feesNarrow := fastLicense readyNarrow (by decide +kernel)
theorem approvedNarrow {L : Layers (value 11360328)} {s : ℕ}
    (h : Ticketed L (Iris71.Geo.Prices 5135242 (cb0::cornerLane)) s) :
    Ticketed L (available feesNarrow) s :=
  from_prices (by decide +kernel) (by decide +kernel) h
end Iris71.Certificate.Corridor

noncomputable section
namespace Iris71.Certificate.Corridor
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open Iris71.Geo Iris71.Geo.DivisorBox
open scoped Classical
local notation "unitC" => Atlas71.Physical.factor

def NarrowAt (N : Net Ω (Fin 5)) (C : ℕ) (z : ℚ) : Prop :=
  ∀ {H : R}, Force N (z*unitC C) C H → ¬ Heavy H 4 1 0 6

def Narrow (N : Net Ω (Fin 5)) (C : ℕ) (j : Bin) : Prop :=
  NarrowAt N C (value (j.gap+215100))

variable {N : Net Ω (Fin 5)} {G h b₀ : ℕ}
theorem narrowCorner {L : Layers (value 11360328)} {j : Bin}
    (m : Meter N h b₀ L) (pr : Presented N (3*h*b₀))
    (hj : j ∈ cb0::cornerLane)
    (ht : Ticketed L (Prices 5135242 (cb0::cornerLane)) j.gap) :
    Narrow N (3*h*b₀) j := by
  have hs := gate_of_chosen hj (by decide +kernel)
  intro F hf
  have cut := m.exclude (approvedCorner ht) (show 3*h*b₀ ≤ b₀*(3*h) by rw [Nat.mul_comm b₀]) hf certifiedPeak_16
  exact m.enhanced_exclude pr hs (approvedNarrow ht) hf certifiedNarrow cut (by decide) (by decide)

end Iris71.Certificate.Corridor
end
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
def CornerPickedNarrow (g : Decoders) (w : K) (t : Finset K) (c : ℕ) :=
  ∃ (N : Net Ω (Fin 5)) (rows : Layers (Dual.val 11360328)) (i j : Bin),
    Selection N (c*14974) (c*1000) (14974/1000:ℚ) rows 5135242 (cb0::cornerLane) i j ∧
    (Settlement.mkFrame 11360328 14974 i j).safe (Settlement.cornerCost i) ∧
    Narrow N (c*1000) j ∧
    ∀ z ∈ t, N.top (RingHom.ker (MvPolynomial.aeval (R:=Ω) (point g w z))) = 0

theorem selectCornerNarrow (r : View peakCorner16 h m nh) (u : peakCorner16.Works g w t h (bill h m) nh U) :
    CornerPickedNarrow g w t (peakCorner16.cost h) := by
  have hx := r.read u
  obtain ⟨i,j,hl,hb⟩ := boundsCorner (r.meter u)
    ⟨g,w,t,peakCorner16.cost h*peakCorner16.slope,limits,
      (by change 2*(3*(h-0)*1000) ≤ 3*(h-0)*14974;omega),fun _ _ => Iff.rfl⟩ (G:=(peakCorner16.cost h*peakCorner16.slope))
    (by change 3*(h-0)*14974 ≤ 1000*(47*(h-0));omega)
    hx.weights hx.left hx.right
  exact ⟨_,_,i,j,⟨hx,hl,hb⟩,
    Settlement.audit.safe Settlement.cornerSafe hl.row hl.chosen hl.adjacent,
    narrowCorner (r.meter u)
      ⟨g,w,t,peakCorner16.cost h*peakCorner16.slope,limits,
        (by change 2*(3*(h-0)*1000) ≤ 3*(h-0)*14974;omega),fun _ _ => Iff.rfl⟩ hl.chosen hl.good,
    fun _ hz => r.sample hz⟩
end View
end Atlas71.Physical.Mixed.Numeric
end

section
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.DivisorBox
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M d b₁ : ℕ} {E z b t : ℚ} {rows : Layers (value M)}
variable {g J : Decoders} {w : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R} {P : Ideal R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R
open Ruling.Tuned
variable {h : ℕ}
open Settlement
theorem charge_of_narrow (d : Settlement.Frame) (hp : 0 ≤ d.pay)
    (ss : WindowSurvey N G C E rows) (b : Bounded N (z*unitC C) G C)
    (hf : Force N (z*unitC C) C F)
    (hm : ∀ D : R, D ∣ F → Fixed D → IsUnit D)
    (u : Quartz72.Input r g Γ B₁ V₁ J a w) (hs : Δ ⊆ Γ)
    (hz : ∀ v ∈ Δ, MvPolynomial.aeval (point g w v) F = 0) (loss : ℚ)
    (hl : d.trim ≤ loss) (hw : NarrowAt N C z) :
    (Δ.card:ℚ)/Settlement.scale ≤ d.pay*movingFee F + loss := by
  have ha : Available F (d.pay*Settlement.scale) (loss*Settlement.scale) := by
    refine fee_valid d loss hp hl ?_
    intro hx hy h₆
    exact (hw hf ⟨hx,hy,Nat.zero_le _,h₆⟩).elim
  have h₁ := ha.bound u hs hf.1 hm (b.moving hf) hz
  apply (div_le_iff₀ (show 0 < Settlement.scale by norm_num [Settlement.scale])).mpr
  linarith only [h₁]

theorem charge_travelling_narrow (d : Settlement.Frame) (hp : 0 ≤ d.pay)
    (ss : WindowSurvey N G C E rows) (b : Bounded N (z*unitC C) G C)
    (u : Quartz72.Input r g Γ B₁ V₁ J a w) (sel : Assignment N C z g w Γ cut)
    (hs : Δ ⊆ Γ) (hc : ∀ v ∈ Δ, cut v ∈ A₀)
    (hr : Iris71.Geo.DivisorBox.Roots A₀ φ) (he : ∀ P ∈ A₀, DivisorBox.Early N (z*unitC C) P)
    (hm : ∀ P ∈ A₀, ¬ Fixed (φ P))
    (loss : ℚ) (hl : d.trim ≤ loss) (hw : NarrowAt N C z) :
    (Δ.card:ℚ)/Settlement.scale ≤ d.pay*movingFee (∏ P ∈ A₀, φ P) + loss := by
  have moving : ∀ D : R, D ∣ ∏ P ∈ A₀, φ P → Fixed D → IsUnit D :=
    Koala29.Bivariate.moving_only A₀ φ (fun P hp => hr.prime P hp) hm
  refine charge_of_narrow d hp ss b (hr.force ?_) moving u hs (sel.product hs hc hr) loss hl hw
  intro P hP
  have hx := hr.span P hP
  have hv := he P hP
  obtain ⟨i,hi,hi'⟩ := moving_deriv b.weights (early_small hv b hx) (hm _ hP)
  exact force_one b.weights.valid hv.1 (hr.prime P hP) hx hv.2.2 ⟨i,hi,hi'.le⟩
theorem divisor_total_narrow (ss : WindowSurvey N G C E rows) (b : Bounded N (z*unitC C) G C)
    (sel : Assignment N C z g w Γ cut) (u : Agreement g w Γ h) (hh : Span72 h)
    (hn : 264940000000000000 = Γ.card) (hu : E ≤ 20)
    (d : Settlement.Frame) (hp : 95/100 ≤ d.pay) (loss : ℚ)
    (hl : d.trim ≤ loss) (hw : NarrowAt N C z) :
    ((divisors Γ cut).card:ℚ)/Settlement.scale ≤ d.pay*loadFour Γ cut E + loss := by
  let D := divisors Γ cut
  let I₀ := D.image cut
  have hs : D ⊆ Γ := filter_subset _ _
  have he : ∀ P ∈ I₀, DivisorBox.Early N (z*unitC C) P := sel.divisors ss.scale
  obtain ⟨φ,hφ⟩ := early_roots he
  let A₁ := I₀.filter (fun P => Fixed (φ P))
  let A₂ := I₀.filter (fun P => ¬Fixed (φ P))
  have hs₁ : A₁ ⊆ I₀ := filter_subset _ _
  have hs₂ : A₂ ⊆ I₀ := filter_subset _ _
  let f := fun v => Fixed (φ (cut v))
  have h₁ := fixed_budget (hφ.sub hs₁) (fun _ h => he _ (hs₁ h)) b ss.scale.large hu sel
    ((filter_subset f D).trans hs) (fun v hv => mem_filter.mpr
      ⟨mem_image_of_mem cut (mem_filter.mp hv).1,(mem_filter.mp hv).2⟩)
    (fun _ h => (mem_filter.mp h).2) u hh hn d.pay hp
  obtain ⟨r,B,V,J,a,ch,hg,ha⟩ := u
  have hc : Quartz72.Input r g Γ B V J a w :=
    ⟨ch,hg,by have := hh.low;omega,by have := hh.high;omega⟩
  have hpay : 0 ≤ d.pay := by linarith only [hp]
  have h₂ := charge_travelling_narrow d hpay ss b hc sel ((filter_subset (fun v => ¬ f v) D).trans hs) (fun v hv => mem_filter.mpr
    ⟨mem_image_of_mem cut (mem_filter.mp hv).1,(mem_filter.mp hv).2⟩)
    (hφ.sub hs₂) (fun _ h => he _ (hs₂ h)) (fun _ h => (mem_filter.mp h).2) loss hl hw
  have hb := fee_budget (hφ.sub hs₂) (fun _ h => he _ (hs₂ h)) b ss.scale.large hu
    1 (by norm_num) le_rfl (fun _ _ h => (mem_filter.mp h).2)
  rw [one_mul] at hb
  have ht := add_le_add h₁ (h₂.trans (add_le_add (mul_le_mul_of_nonneg_left hb hpay) (le_refl loss)))
  rw [←add_div,←Nat.cast_add,card_filter_add_card_filter_not,←add_assoc,←mul_add] at ht
  have hw : (∑ P ∈ A₁, divWeight E P)+(∑ P ∈ A₂, divWeight E P) = loadFour Γ cut E :=
    sum_filter_add_sum_filter_not _ _ _
  rwa [hw] at ht

variable {k e f : ℕ} {i j : Bin} {L : Layers (value M)}
variable {ls : List Bin} {limit : ℕ}
theorem cost_bound_narrow (s : Selection N G C ((e:ℚ)/1000) L f ls i j)
    (hs : (mkFrame M e i j).safe limit) (ok : checkList ls M e = true)
    (sel : Assignment N C (gateTime j) g w Γ cut) {h : ℕ}
    (u : Ruling.Tuned.Agreement g w Γ h) (hh : Span72 h)
    (hn : 264940000000000000 = Γ.card) (loss : ℚ)
    (hl : (mkFrame M e i j).trim ≤ loss)
    (hw : Narrow N C j) :
    ((pointsOnly Γ cut).card+(drops N C i Γ cut).card+((divisors Γ cut).card:ℚ)+jobs N C i Γ cut)/scale ≤
      paid (mkFrame M e i j)+loss := by
  let d := mkFrame M e i j
  have hd : d.safe limit := hs
  have hwin := pay_interval s hs ok
  have hs₀ : median < value i.stop := by
    have h₀ := hd.2.2.1
    change mid < value i.stop at h₀
    exact lt_of_eq_of_lt (by norm_num [median,mid,value,rat]) h₀
  have hsg : value i.stop < gateTime j := hwin.order
  have hgd : gateTime j < d.mass := hd.2.2.2.2.1
  have hμ : d.mass < value M := Frame.mass_upper hs
  have h₀ : house*d.slope^3/(lastAt*beginAt*median*gateTime j) ≤ d.j*scale := by
    have hx : lastAt = Settlement.last := by norm_num [lastAt,Settlement.last]
    have hy : beginAt = Settlement.start := by norm_num [beginAt,Settlement.start,value,rat]
    have hz : median = Settlement.mid := by norm_num [median,Settlement.mid,value,rat]
    rw [hx,hy,hz]
    exact Frame.points_allow hd
  have h₁ : 2*(house*d.slope^2*710000000/(gateTime j-lastAt)) ≤ d.j*scale := by
    rw [show lastAt = Settlement.last by norm_num [lastAt,Settlement.last]]
    exact Frame.curves_allow hd
  have hx := (sel.keep hs₀).mixed_bill s.survey hsg h₀ h₁ hgd hμ
    (p₁:=d.firstPay) (by
      change d.firstPay*scale ≤ d.j*scale*((d.mass-d.gate)/d.mass)
      unfold Frame.firstPay
      exact le_of_eq (by ring)) (Frame.blend_first hd)
  obtain ⟨hₐ,hb,hc⟩ := Frame.reserve_allow hd
  have hy := sel.quick_bill s.survey hsg.le
    (fun _ hP ha _ ht hz => hP.others s.survey hwin u hh ht hz ha)
    hgd hμ hₐ hb hc (w:=d.secondPay) (by
      change d.secondPay ≤ d.reserve*((d.mass-d.gate)/(d.mass-d.stop))
      unfold Frame.secondPay
      exact le_of_eq (by ring)) (Frame.blend_second hd)
  have hz := divisor_total_narrow s.survey s.bounded sel u hh hn hd.2.1 d hd.2.2.2.2.2.1 loss hl hw
  rw [div_le_iff₀ Frame.scale_pos] at hz ⊢
  change ((pointsOnly Γ cut).card:ℚ)+jobs N C i Γ cut+d.firstPay*scale*loadFour Γ cut d.slope ≤
    d.j*d.blend 0*scale at hx
  change ((drops N C i Γ cut).card:ℚ)+d.secondPay*scale*loadFour Γ cut d.slope ≤
    d.reserve*d.blend d.stop*scale at hy
  change ((divisors Γ cut).card:ℚ) ≤ (d.pay*loadFour Γ cut d.slope+loss)*scale at hz
  change _ ≤ (paid d+loss)*scale
  unfold paid
  unfold Frame.pay at hz
  linarith only [hx,hy,hz]
variable {w₀ : K}
open Atlas71.Last Auction
theorem Assignment.balanceNarrow (sel : Assignment N C (gateTime j) g w₀ Γ cut)
    (s : Selection N G C ((e:ℚ)/1000) L f ls i j)
    (hs : (mkFrame M e i j).safe limit) (ok : checkList ls M e = true)
    (u : Ruling.Tuned.Agreement g w₀ Γ h) (hh : Span72 h) (hn : 264940000000000000 = Γ.card)
    {count price : ℚ} (short : remain price N C i Γ cut count)
    (hp : price ≤ (mkFrame M e i j).fixedCharge) (narrow : Narrow N C j) :
    (Γ.card:ℚ)/scale ≤ count + spill Γ cut (e/1000) + (mkFrame M e i j).bill := by
  let d := mkFrame M e i j
  have h₁ := sel.lines s.survey hs u hh
  have h₂ := sel.surfaces s hs ok u hh hn
  have charge := cost_bound_narrow s hs ok sel u hh hn d.trim le_rfl narrow
  have cover := sel.cover i
  change _ ≤ paid d+d.trim at charge
  rw [div_le_iff₀ Frame.scale_pos] at charge ⊢
  rw [add_mul,add_mul]
  unfold remain at short
  unfold paid at charge
  unfold Frame.bill
  change _ ≤ (spill Γ cut (e/1000) + d.irregular)*scale at h₂
  have hx : price*scale ≤ d.fixedCharge*scale := mul_le_mul_of_nonneg_right hp Frame.scale_pos.le
  linarith only [charge,short,cover,h₁,h₂,hx]
end Iris71.Certificate.Corridor.Section
end
end
end PackCornerNarrow16

section PackCornerSorted16
set_option Elab.async false
set_option linter.all false
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Iris71.Certificate.Corridor.Auction.Corner16
open Iris71.Dual Iris71.Certificate.Corridor.Auction.Peak Iris71.Certificate.Corridor.Auction.Corner16
set_option maxHeartbeats 50000000
set_option maxRecDepth 72000

def rootOf (k : ℕ) := if k=4 then 0 else if k=5 then 39 else if k=6 then 518 else 1175

structure Subflags (a b : ℕ) : Prop where
  back : a.testBit 1 = true → b.testBit 1 = true
  front : a.testBit 2 = true → b.testBit 2 = true
  pair : a.testBit 3 = true → b.testBit 3 = true

def nodeBelow (i j : ℕ) :=
  j < 9920 ∧ (Iris71.Certificate.Corridor.Auction.Peak.boundsCorner i).coarser (Iris71.Certificate.Corridor.Auction.Peak.boundsCorner j) ∧
  ((flagsCorner i).testBit 1 = true → (flagsCorner j).testBit 1 = true) ∧
  ((flagsCorner i).testBit 2 = true → (flagsCorner j).testBit 2 = true) ∧
  ((flagsCorner i).testBit 3 = true → (flagsCorner j).testBit 3 = true)

instance (i j : ℕ) : Decidable (nodeBelow i j) := by unfold nodeBelow; infer_instance
def orderly (i : ℕ) : Bool :=
  decide ((Iris71.Certificate.Corridor.Auction.Peak.boundsCorner i).ready ∧ ((Iris71.Certificate.Corridor.Auction.Peak.boundsCorner i).l ≠ 0 →
    nodeBelow i (Iris71.Certificate.Corridor.Auction.Peak.boundsCorner i).l ∧ nodeBelow i (Iris71.Certificate.Corridor.Auction.Peak.boundsCorner i).r))
private theorem sortedPeakjoin (p n : ℕ)
    (u : allN p orderly = true) (v : allN n (fun j => orderly (p+j)) = true) :
    allN (p+n) orderly = true := by
  refine allN_eq.mpr ?_
  intro j hj
  by_cases h : j < p
  · exact allN_eq.mp u j h
  have hx := allN_eq.mp v (j-p) (by omega)
  rwa [show p+(j-p) = j by omega] at hx
private theorem sortedPeakup0 : allN 0 orderly = true := by decide +kernel
private theorem sortedPeakup256 : allN 256 orderly = true := sortedPeakjoin 0 256 sortedPeakup0 (by decide +kernel)
private theorem sortedPeakup512 : allN 512 orderly = true := sortedPeakjoin 256 256 sortedPeakup256 (by decide +kernel)
private theorem sortedPeakup768 : allN 768 orderly = true := sortedPeakjoin 512 256 sortedPeakup512 (by decide +kernel)
private theorem sortedPeakup1024 : allN 1024 orderly = true := sortedPeakjoin 768 256 sortedPeakup768 (by decide +kernel)
private theorem sortedPeakup1280 : allN 1280 orderly = true := sortedPeakjoin 1024 256 sortedPeakup1024 (by decide +kernel)
private theorem sortedPeakup1536 : allN 1536 orderly = true := sortedPeakjoin 1280 256 sortedPeakup1280 (by decide +kernel)
private theorem sortedPeakup1792 : allN 1792 orderly = true := sortedPeakjoin 1536 256 sortedPeakup1536 (by decide +kernel)
private theorem sortedPeakup2048 : allN 2048 orderly = true := sortedPeakjoin 1792 256 sortedPeakup1792 (by decide +kernel)
private theorem sortedPeakup2304 : allN 2304 orderly = true := sortedPeakjoin 2048 256 sortedPeakup2048 (by decide +kernel)
private theorem sortedPeakup2560 : allN 2560 orderly = true := sortedPeakjoin 2304 256 sortedPeakup2304 (by decide +kernel)
private theorem sortedPeakup2816 : allN 2816 orderly = true := sortedPeakjoin 2560 256 sortedPeakup2560 (by decide +kernel)
private theorem sortedPeakup3072 : allN 3072 orderly = true := sortedPeakjoin 2816 256 sortedPeakup2816 (by decide +kernel)
private theorem sortedPeakup3328 : allN 3328 orderly = true := sortedPeakjoin 3072 256 sortedPeakup3072 (by decide +kernel)
private theorem sortedPeakup3584 : allN 3584 orderly = true := sortedPeakjoin 3328 256 sortedPeakup3328 (by decide +kernel)
private theorem sortedPeakup3840 : allN 3840 orderly = true := sortedPeakjoin 3584 256 sortedPeakup3584 (by decide +kernel)
private theorem sortedPeakup4096 : allN 4096 orderly = true := sortedPeakjoin 3840 256 sortedPeakup3840 (by decide +kernel)
private theorem sortedPeakup4352 : allN 4352 orderly = true := sortedPeakjoin 4096 256 sortedPeakup4096 (by decide +kernel)
private theorem sortedPeakup4608 : allN 4608 orderly = true := sortedPeakjoin 4352 256 sortedPeakup4352 (by decide +kernel)
private theorem sortedPeakup4864 : allN 4864 orderly = true := sortedPeakjoin 4608 256 sortedPeakup4608 (by decide +kernel)
private theorem sortedPeakup5120 : allN 5120 orderly = true := sortedPeakjoin 4864 256 sortedPeakup4864 (by decide +kernel)
private theorem sortedPeakup5376 : allN 5376 orderly = true := sortedPeakjoin 5120 256 sortedPeakup5120 (by decide +kernel)
private theorem sortedPeakup5632 : allN 5632 orderly = true := sortedPeakjoin 5376 256 sortedPeakup5376 (by decide +kernel)
private theorem sortedPeakup5888 : allN 5888 orderly = true := sortedPeakjoin 5632 256 sortedPeakup5632 (by decide +kernel)
private theorem sortedPeakup6144 : allN 6144 orderly = true := sortedPeakjoin 5888 256 sortedPeakup5888 (by decide +kernel)
private theorem sortedPeakup6400 : allN 6400 orderly = true := sortedPeakjoin 6144 256 sortedPeakup6144 (by decide +kernel)
private theorem sortedPeakup6656 : allN 6656 orderly = true := sortedPeakjoin 6400 256 sortedPeakup6400 (by decide +kernel)
private theorem sortedPeakup6912 : allN 6912 orderly = true := sortedPeakjoin 6656 256 sortedPeakup6656 (by decide +kernel)
private theorem sortedPeakup7168 : allN 7168 orderly = true := sortedPeakjoin 6912 256 sortedPeakup6912 (by decide +kernel)
private theorem sortedPeakup7424 : allN 7424 orderly = true := sortedPeakjoin 7168 256 sortedPeakup7168 (by decide +kernel)
private theorem sortedPeakup7680 : allN 7680 orderly = true := sortedPeakjoin 7424 256 sortedPeakup7424 (by decide +kernel)
private theorem sortedPeakup7936 : allN 7936 orderly = true := sortedPeakjoin 7680 256 sortedPeakup7680 (by decide +kernel)
private theorem sortedPeakup8192 : allN 8192 orderly = true := sortedPeakjoin 7936 256 sortedPeakup7936 (by decide +kernel)
private theorem sortedPeakup8448 : allN 8448 orderly = true := sortedPeakjoin 8192 256 sortedPeakup8192 (by decide +kernel)
private theorem sortedPeakup8704 : allN 8704 orderly = true := sortedPeakjoin 8448 256 sortedPeakup8448 (by decide +kernel)
private theorem sortedPeakup8960 : allN 8960 orderly = true := sortedPeakjoin 8704 256 sortedPeakup8704 (by decide +kernel)
private theorem sortedPeakup9216 : allN 9216 orderly = true := sortedPeakjoin 8960 256 sortedPeakup8960 (by decide +kernel)
private theorem sortedPeakup9472 : allN 9472 orderly = true := sortedPeakjoin 9216 256 sortedPeakup9216 (by decide +kernel)
private theorem sortedPeakup9728 : allN 9728 orderly = true := sortedPeakjoin 9472 256 sortedPeakup9472 (by decide +kernel)
private theorem sortedPeakup9920 : allN 9920 orderly = true := sortedPeakjoin 9728 192 sortedPeakup9728 (by decide +kernel)
theorem sortedPeak : allN 9920 orderly = true := sortedPeakup9920

theorem child {x y : ℕ} (h : Path Iris71.Certificate.Corridor.Auction.Peak.boundsCorner x y) (hy : y < 9920) :
    (Iris71.Certificate.Corridor.Auction.Peak.boundsCorner y).ready ∧ (Iris71.Certificate.Corridor.Auction.Peak.boundsCorner y).coarser (Iris71.Certificate.Corridor.Auction.Peak.boundsCorner x) ∧
    Subflags (flagsCorner y) (flagsCorner x) := by
  have sound (i : ℕ) (hi : i < 9920) := of_decide_eq_true (allN_eq.mp sortedPeak i hi)
  have step {a b : ℕ} (ha : a < 9920) (p : nodeBelow a b)
      (ih : b < 9920 → (Iris71.Certificate.Corridor.Auction.Peak.boundsCorner b).ready ∧ (Iris71.Certificate.Corridor.Auction.Peak.boundsCorner b).coarser (Iris71.Certificate.Corridor.Auction.Peak.boundsCorner x) ∧
        Subflags (flagsCorner b) (flagsCorner x)) :
      (Iris71.Certificate.Corridor.Auction.Peak.boundsCorner a).ready ∧ (Iris71.Certificate.Corridor.Auction.Peak.boundsCorner a).coarser (Iris71.Certificate.Corridor.Auction.Peak.boundsCorner x) ∧
        Subflags (flagsCorner a) (flagsCorner x) := by
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := p
    obtain ⟨_,u,v⟩ := ih h₁
    exact ⟨(sound a ha).1,h₂.trans u,v.back ∘ h₃,v.front ∘ h₄,v.pair ∘ h₅⟩
  induction h with
  | leaf _ => exact ⟨(sound x hy).1,by unfold Bounds.coarser; simp,fun h => h,fun h => h,fun h => h⟩
  | left hl _ ih => exact step hy (((sound _ hy).2 hl).1) ih
  | right hl _ ih => exact step hy (((sound _ hy).2 hl).2) ih
end Iris71.Certificate.Corridor.Auction.Corner16
end
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
noncomputable section
namespace Iris71.Certificate.Corridor.Auction.Port.Corner16
open Iris71.Certificate.Corridor.Auction.Corner16 Iris71.Certificate.Corridor.Auction.Port.Peak
open Iris71.Geo Iris71.Geo.Radial Iris71.Dual Iris71.Certificate.Corridor.Auction.Peak
set_option maxHeartbeats 50000000
set_option maxRecDepth 72000

def discount (r : Ticket) :=
  if r.x = 5 ∧ r.y = 1 ∧ r.ah ≤ 900 ∧ r.bh ≤ 2 then min r.rate 6000000000
  else if r.x = 4 ∧ r.y = 1 then min r.rate ((392000*(2130706433*r.bh+30100)+9999999)/10000000)
  else if r.x = 5 ∧ r.y = 1 ∧ r.bh ≤ 80 then
    min r.rate (Quintic.Catalog.charge true r.ah r.bh*10000000)
  else if r.x = 6 ∧ r.y = 1 ∧ r.bh ≤ 24 then
    min r.rate (Sextic.Catalog.charge r.ah*10000000)
  else if r.x = 4 ∧ r.y = 2 then min r.rate ((100000*(2130706433*r.bh+4011010)+826400000000000+9999999)/10000000)
  else if r.x = 5 ∧ r.y = 2 then min r.rate ((1800000*(2130706433*r.bh+4011010)+826400000000000+9999999)/10000000)
  else r.rate

def five (r : Ticket) := r.x = 5 ∧ r.y = 1 ∧ r.bl = 58 ∧ r.bh = 100
def six (r : Ticket) := r.x = 6 ∧ r.y = 1 ∧ r.bh ≤ 24 ∧ r.al = 81 ∧ r.ah = 8800
instance (r : Ticket) : Decidable (five r) := by unfold five; infer_instance
instance (r : Ticket) : Decidable (six r) := by unfold six; infer_instance

def traverse (ok : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0,_,_ => false
  | d+1,j,m =>
    let u := Iris71.Certificate.Corridor.Auction.Peak.boundsCorner j
    if u.l = 0 then ok j else
    traverse ok d (if m%2=0 then u.l else u.r) (m/2)

def visible (f : ℕ) (r : Ticket) :=
  (f.testBit 1 = true → 500 ≤ r.al) ∧
  (f.testBit 2 = true → 1 ≤ r.y ∧ (1 ≤ r.x ∧ 18 ≤ r.bl ∨ 2 ≤ r.x ∧ 14 ≤ r.bl ∨
    3 ≤ r.x ∧ 10 ≤ r.bl ∨ 4 ≤ r.x ∧ 6 ≤ r.bl)) ∧
  (f.testBit 3 = true → r.x = 4 ∧ r.y = 2)
instance (f : ℕ) (r : Ticket) : Decidable (visible f r) := by unfold visible; infer_instance
def takePath (r : Ticket) (m : ℕ) :=
  traverse (fun j => test (Iris71.Certificate.Corridor.Auction.Peak.boundsCorner j) {r with rate := discount r} 14974 &&
    decide (visible (flagsCorner j) r)) 16 (Iris71.Certificate.Corridor.Auction.Corner16.rootOf (4+m%4)) (m/4)

def alternative (r : Ticket) (m : ℕ) :=
  if five r then takePath {r with bh := 80} (m%65536) && takePath {r with bl := 81} (m/65536)
  else if six r then
    takePath {r with ah := 900} (m%65536) &&
    takePath {r with al := 901,ah := 3000} (m/65536%65536) &&
    takePath {r with al := 3001,ah := 6000} (m/65536/65536%65536) &&
    takePath {r with al := 6001} (m/65536/65536/65536)
  else takePath r m
def direction (i : ℕ) := (entry 15 0x35e30bc6678d0f19d7b70becf7ffef985f07be2f7d831fe335426dd2da09ac333866f0cfe1980636276c29c853bfa7789e7e9da27b8237c66e84d825a24b7516722cc45b68b6d4e669df73fc4f2d9e9b3cc11fe133426412c1259a8b7116222cb45fea7f94e7b9ff73bacf6d9e9b8dd71a9e325c68bcca7dac5f57be6f7ca2f9b3f3e7e708da318a1320c6504c619ac8b706644ec49da7a72f4ede9df93af27589e293d327bc2328c6784df09a213f826422c545b08b7916d29de538ca76dce3b9d773b6cf3dc63b8cd718ae365c6d3cc6bd82f310be317d42fbbdf267eccfd59fbb3f6a7ec88ca11846348c6a18c431841308660a2d2198a1b427600ed91387274e4e5c9dd93944f489ec93d511a4236846318c3098e130426f04c119a08b4c369a9d153ace715ce4b9cb73a6e7509ee13c1678a230846308fe1196136426484ce09ac130116246c35382a751ce639d573a2e70dcefc1ff838acf6f865f0d3e187c37786af0c5e1b3c347860f0fdf1bcf3f9e63bcd7799ef37de7fbcc1f98df35be677cdef9fdf336f6edec3bd977b6ef63dec57daafb35f6cbedd7d8efb5df617ecf7da5fb7df7fbecafd8dfb6bf6057db7d9a5f42be457d8afba5f54be997cb2f855f4abe557c7ef9fdf7bbeb0ffe1f873f7e7e34fce9ffd3f4a7e5afcf5faabf757e870d07190e361c6238cc71a8e344e6c9cc939ba7334e6f9cd7398e732ce629cd53986736ce699cd239947368e631cd6399c73f8e6f1cd29d953b6a76b4ec69d9d3b7a76a4efe9d993b72765cec39da73b06768cec99db33b76766cec59dab3bfc7601ed03dfe4f003e807c80fb01f103e047c48f991f723e147d28f951f6a3e4a7d54f8e9f5d3efa7ce61bf237cc6798c73196634cc6aa4df499e93752662cdc59a8b31166cccc9998333466602cdd99ab333667fccdf999f331e66bccfe9984736b96272d4e5ad4b70e6752cc39fd4b4e961d2dea5af4b6c96b92cf25bd8b3b16362d6c5a78b67164e2db8daa3b374eee9d5d387a71c4eb89cf13be27fc4e139ca739ce779ce313d827924f0c9e393cf27fc433886d10ca21984360866c8d5918f232e46dc8c891b1237c46b88cc49909341268a4d7c987930726f44d48989132b26964cf89af131e2654cc299a5333a66b4cc8e58d336296152d0a5a54b1a96d52da25ac4b5096392d525b58b2b16462c3c5a38b0716ae2cdc58b8b5d17fa2dd53a427384e189d31396276c4e039d07390e719cee49d593ab072e0edc1cc2792431886910d421904300860c8d1918b230e469c8c091a1233c46388d491a8931126c24dfc98f934f264e4c5c9ad131a26164d4c997136e261c4d389bb133626172c0e5a1cb2296052d4a5894b72965d2c325844b1096292dcc5998b5316262c0c5858b4316ca2c9458e8b154eaa9cd539427584ff09dc13ba274a4e549da9388e7324ea49cd83a7071e0ebc1cc31a3cbf896f66df25b24b7a37f46d08db11b506660cda45811b5f4ef69d7e79fcf6047ef2c5e5fe67fe36e46d933bea73d4e604c419a48b414eeb9cad3ffcf2046ef2cde5be675797f92c933aea71d4ea04d809848b514e6b9d0d3b6cf4c46f18db09b9cb7896fc6cd25924b2236804c019fc8b5437fc9cf938da7fd9e3f3c311ff93fa26ac4d9e583cbfe96e92d209b81318261a2d34596a7394e149dde7b6cf2447f18d631b9333c66e12c025aa8b2066d0cc645813b6e4ecc9d7679ecf7d9ff33c111b8933a26d4ccce5bf4b7696962ca19a28b7d16e86d113b2e7364eaf3c3e797cf66467c8d7918513fe26c72cfa59b4b6316946ddc59e8b3436529c17391cf7a4e2f3cde7b6cf1f86d70fde19bc34b864f0d1f1bbe307c7f78c5f1abe337c673cc3798cf359e6ebccb79b6f36be64bcd9798af355e66bcc4f985f32be697cd4f9a1f323e6c7cccf9b9f306f68dec5bd937b66f6adec17da2fb0df69becb7d8cfb59f673ede7d825f44be497d92f8a5f0cbe397d72fbe5f3cbe0cfd19f943f1e7ebcfc61f87df167e54fd661a4c31986130c629ac53f8a7fa4d531866314c62a4cd4992936526718d28995136a26e44d09999131c66b8cc0999133626664cc499a9337a66984d1199233646628cd51996336c6668cdd19a04b3096592fec58d1b5a36746c28d9f1b3236a46ca8db51b4076ca9c5d393a7674e8e9c1d3884f349ee93d727fd4f264ed33d667bccf399ed90d921bc437086a58d0b1a45338a6f14d029ac9319261a4d3499f932f26de4c04982934726ce4cdc9bb937e26464d8c98b330e665ccdb999dcb5b96572c889b11316268c4c319a6331896552ca25a64b46962d2d5a59f8b6f16fe2ffc5af1b4e363c6cb8d9b1b7636419dc33a867684ef09d4139827ff8e553daa7ad4f259e1b3ce9381cf079e4f3dd219a435886210c4b1816308a6514da29b05376a6f94cf298e535ca6b2cda558cab595672ade55fcab7156ae4c0c9a1931326664dcc9a7337b96372d2e5ae130226844c18993136626712cca5a44b1e960d2c9a5b34b1f165e2d7c5870b4e16dc2cb85871b6636ac6c033a06730ce4a9c6138827604ffe1ff439f477e8e8b3d9678d27719e873d1e799c31386370c9f19bf317e6afcc9f9b3f347e6fdec0fda1fb23f6c7ec4fda9fb47f667edcfdadfb3bf6f7efefdabfb06be357d6afa35f3abef57feaf935f66be2d7d5af9b5f0ebe9d7cbafb75f76bff77d11f923f047ec8fcd1fba3f0c7ea8fd31fb73f2e7e9cfde1f8a3f5a7ea4fde5ffcbf327edafc55f84bf0d7e6afd95ffcc32386f30c0e1b8e349c6538da71997372e6f5cceb985734ae655cd6b98d736ae7f9ccf3980f341e6bcec79d9f3b7e77fcedb9dbc7b38f631ed63d847b48f651eda3d887b50f661edc3d907b60f6087d10f841f483e507da0f8c1f583e707cc0fb81f783ff07d40f911f623e847d48f8d1f5a3e747de8ffd1f653e6a7dd4f9e9f153eab7cb6f8edf7dbe630d86190c34186d58d2b1ad634ea64d4c1a9a35325668acc15994b375666acd5598ab302e609cc75589ab3d569aacb55a4cb09967e6d7cd8f9b5736ce6c5cda59b2b36166d8cd919b5336866c0cd999b13369a6d21d843b307620ec81da83b607668ec91d8a3b3c76c19d5139a27144ede1c4a7a94f329ee53c8a7b14f7a9e753de8384cf499e333d0c7be434c86a90d12199231ea6ad4d4a9895372a6654d32996536ca6694dd29b4b3396686ac855b7cb6196432d0658aab3556eaace65fccb7996b32d365aecb2d96db2dd659acb2596cb2d785969b0d36ea6cd4daa9b65364a6d14db89b16364c6ff0dbe1b5c36109c813a0270c37f21cb438e875d0efa1c2a7a54f1a9e449cc67a8cf231e790c3218a430486248c3a98b5342a6054d8a9915370a6194d929925344a6f64dac981ab49561f2d3e597cb01964aac155a2ab3196e32d46588cb1d96332c3659ecb55962b2d16582cb1e17fc2df859f0b76166c2c54d849b31360a6d18d831b5136786c70db61b2c36ce1d3c3bc870d0e9a1db439e87350eea1d5438127419ec33c467b48371460c1dd419d431146e81d6f195e373c6c78d279857b4af7f5ed82f93df70c614efecdae675faef79fef3ade7669e004d019948bff4ee69c1cfa823feced99dfeb8fe76bce979dcf390131026a22c7d3b8a76d9ebb8cfbda77b5ef6257d4af94f36cbeff7debda45f6fbffafd611feab2796766c733ba671bcec0cd4f3934f339ea93d8d38ecf453e208dfcdad9b2cce799caf385e713cead3c4e799e7034eab3df77fee36dc6ab8d17181f36af6017cbefa83f7d7e888df55ffcb7476366da1d9a6754ce879c8f3b9cf469e029ce27964f3dde4c8cfa9fe536356bf2ca6bfecb0cce999cff3826703cea73c1a784a7fa4e7c1c7779dc35b86170def19de35af693eda7dfc5ff7be20fc75fb4c32986cd4d959bb5b5d56ff2fe1db59b2876e0ec5338e3b244ff39db27a327209ffa3cb2184437ea66d4dfd591ab1f96135df6583d77336899d23394677f8ffd1dc73bf87124e2c1d747a2c35186d28cab199635cc6d98c931916362c6014dd319a6301c6da4c749ae93096692cd05990b36167f2cfee59fcb2996d32db55839b47364e6c3cda79b2f36de6cdcdbb9b6d3630ed61dae3b38cef19fe33b76736ceed9d6b3bd673ace9f9cbf3bbe7f7cff71d6e3b1e71b8fef1d5c3bb87170e6e1c6e7adcf639eb63cec7bd8ffb1e0c9ce839e8f7286450d721bca32146628c65195236a46b48de91826364c7f24c24994932d26b64c429985354a6294de5994ab0156c2ac355aaab0b5656adad5922b6456a8ac74dae9bfd36fa6ca4d9c9b7ecebd9d3b3976726cead9d8b3b9670fcecf9d5f38be737ce771d5e3bdc7178eef1cde3b7c75f8e3f1cfe397875f0e573d9c7ab8f4f1e1e3c7c79f8f624ecc1fe4799430286390ce51fca36146148dc91a5231a46748fe91a2633926f24d249b4931b26414d42982533b27f64c65984ab415662ac455a8ab655696ac115a22b145668ac315a62b74567a6d24db49b3ece3d9c3b3836746cecd9c4b3996707ce4f9d1f399c7738ea71d8e393c7678e0f1d1e397c70f8e9f1c3c38f874b9e8e3c9c78b8f371eee3cbc7a127260e5a3d8c1a38315860e0d05185632d669acd0b9a9731756aeadbd59fab5a560d6d1ad935b66b69d6c3ad8f5b7937f26d64dbc3b3876c8ed11d963b6c76f8ed31dfe5716ce859c0b391676ace559d2b385671aceb19c633b6c7658eeb1cd63aac7158eb61fec3bd873b0ed61cac3a5870b0ebc3cf87bf0ffe1e663dcc7b18f044ee41de47b8834106550d251a2a31ac637ad2f5b3ab2f56beade95fd2b0e56ecacb95b72b5e56b8adaada55b2ab6f56feadb65b0dae9b5cc6bb8d751ae235d32bb6572caee55daab95574aae755c6ab9357f98ebb1c7639ec77d8ffb1dae395c7258e8b1c163a5c70b8e361dcc39987270ea61dd87838f2b1ed63c6c7aa8f351e441d483b28f3106c20c2a184a30d46a28c2d985eb47561eac7d5992b2a566cad595a72b1e567cacf15fe2b7c57f0aceadad5b2cb60b5d16b90d761ae835c06bfc5778ae715c32b995712aec55c8aba157398ef31d46388c7318ec31dc6389c7238e431d06380c7438e071d1c3b187230e0e1c4c3ab0f361e163d2c7898f531e2a3c013b107251e9e0c3c1b3832f06c70c271fd7311e6a3ccc79b8f321e613cd8799ebb7d77faec13da27b24f6c9ec53daa7b34f6e9ec33da67bf8f659edb3d8e7b5cf679edf3dfe7b0c3e987cb0fb61f1c3eb87cf0fbe1ffc3e287d50f9a1f743e487d90f831f463e4c7d98f8b1f563e6c7dd8f871f4e3edc7cb8f8f1f5e3e7c7df8fff1f0d3e9a7cb4fb69ffd3e637dc6f9adf75bedb7d76f9edf05be2b7ff6f99831306460c0c182c33ac6354c6d9adb33366a6cd8b9a9eb63d627accf598eb71d6d3ac1ed895b52b6656dcad915b62b6856c2adbe5bfcb612ed25d90bb3176c2ed45d88bb55762aed95d92bb45760aec35dbe573caeb95c72bba5734ae9b1c36396c75aaff91df239e47f88edd1cba3bc474e8e1d1d623b487290e921db87970f4e1e1c3c787fd0f7a1ff83df079e0f741e683df039907391e920c241908352865a8c15199d373a6974c6e9add32aa60fad0f591eb05d6c3ac475a8eb09d653ace958b2b66564cac715b42b2856296d52d9a5b74b6396d72d9e5b68b6996fe2dbc5b38b6a16d62d8c5b58ae315dc2b985750ae895c12b94c7198eb31c2abb6475c8e391ce23b447288e311d2238447648e6e5d5cbb30f261e8c3c1878b0f6a1eb43c6879d0f5c1e383d507920f1c0e841d14794831106f50c4a180a325460f4c2e9b5d33ba6f74d26991b303d603ad07590eb1256a4ac295a52b46560cac215a42b1856b0ade159c2b3056e0ad92d925b44b6096ca2da45b08b6216c32d8c9b60ae415d02b805710ae931c263b4c702ae991c3239647748e691d5238a47448e491c1239197172ece5c9cba397072eed1cda3950f4a1ed83cb07a60f0c1e283db038107051ec40db41aa837e86cd0ced1bda309a6981da81a10325064d0d5d19ba329a7f5acd0382034406180c08182834e862e8d9d186d366d62dadabbaa071bc6978c4f191e303c6417d1effe6340c6ed3ffa7fdcf75dedbbc4d3fda7fe46808ffeb9f4f7b9e6bbcb7788a76b4e5b8c7afb95f32be817da2fbd3ffc465f6fed5ff9bf9aedf5fff39de7594eb69dbe79623ff567d6cdeba7d71fae7f5cee7a4a74b4ed69df7186e305c655ede2faebf6bfe688d6d5ff5b47eef35cbebbfe7369efd3ce77b4ef55de1bbc8d3aeef1b3e528d7a9ff531b56f6ada6bbbf70faebf9d3ab975764367e1d377b99ffb86570d9fd83fb17f67d7d7afb55f5fbffcfd3efb93f397e9afd2ffb8c301869f6d4d5bf5b39aeaf5dbf38b4f61ded39dfc7ff8f7d1e667d8a1a043f7d676aff95a4d717aecd5c3ab90ef61cede3d7c78e8f533ee70d4e1b3e34de64befe7dfe5f38be40fcc1faac36586230dba9afebfd66e6ade5daf5b7176b35feb3b46749cff41d027be4ffa86850d35197531fd7f54ccd5bfdb7e56356c66ba96708ce219da83a3070e0ed60d4c19ea3fac6b54cea98eb35d667acdf59b6b34b6656cdad991733756eeacaf5b5eb73d66d6c5adab5b2eb6dd6c3eda3db17b6af6ca5db4bb1976b2ecd5dbabb6dae3b5d76b9ed77daffb5c9ebb3d70bae975caebb5d71baeb75ceebbdd7fbaeed5ffab9e6f1cdeb9bc337a66f2cded9bcd379b571e9ebd3c3a7a74f2e9edd3c537aa6f04ded73ca7784ef49de33bc977b2ef2f5edebc7d7bdaf3b5ff6bd4d7829f793ff03c027ac8351063a8d9518b6336c6474d8e9a1d30fa69f4cbe9a3d327a6cf4c9f5a3eb17d6f54daa983ab27569eadc95b52b49d633ad6759ceb79d7f3acdedbbdb15ae4b5d96baad735aeeb5cb6ba3d703ae875c8ebb1d713aea75ccebb9d71eaebd5cfabbf576eae765decbfd971f2ebe5cfcbbf97ff2ede5d0cbb197772e1e5cbcba7970b9e03bd07788ef51de2bbd17785af4b5e56bdad782ef1b5eb6bccd7b9affc0ed69cac193837587fa8deb1a9d3136634ac0ada0bb4d77f55c1aba3575e8e941c683ad07049ff20dda1ad437d46ea8c4e9fdd36256d8adc2db2577aaead5d0c39507f836086dc0dbc833686350d7519aa303a6574c895962b30b6d15d4ab8b57030e141c90dfe0b44368c0c2c19ac36b46cd8c67186b312e6416c05d96bb54ae295c2439c875c0e903ca47819f72062a0d5a1ada35546af4d2a9a12b50d6c16d22b9257612e425dc23a347780ef06df05b807491e640cd418b431b462a8c5e98553025621ad415945708ae825c04b9847068e701ce0d9e0b300e123c981ad832d86568c9b19ce30f665ecc7d99fb37f66c6cdfb99f731ee6ddccd75baeb27b6276d4ed99db73b6f76ceedaddb3b76f6ec6ddadbb4b7656edaddb0f721ee63ddc7b88f751eed3dd67bba775ceeba5ff4bbe973d2ef25fe4b9c97712ee65cccbb16f22de49bfe37bc6f38deb1bc637b06f70de61bd437886f415ec2bcc57b8af595e72bde57fcaf135e46bd8d7a1af001ea03d24fa9032d068d0d2d1b9a319a63b4cf69bed3fda7f34d7d993b367663bacf75beeb52d649ad5359a6b7cd7f9ade35fc6b1bb6d76caed85db4bb7f36de6daaf725ee83dd97b86f729ee73dd53b9a772ceed9dc73bba976d2e5a5d24bb4976b2e565d6cba99712de85bc0b7b46f28de91bfe17aaaf015ef0bd817906f40de01bd887910f721e643d487890f0a1e883d807900f450ed82d705b2071206ca0c1a185a33346d34cb69a6d35da6b34ce69bcd351a6e34c375a6eb5dd62bac135a26b64d6e9acf358c6b58d671ada35946b48d661adc6d9cdb15ee0bdc07ba2f749ee13dc67bb27724ee89dd33b8677652eaa5c54b9a97092e965c2cb8d97132ff8ddf1bb6372c6ea8ddd1b9a3708de7c5df8baf176e2ff45de8bb917322ea45c48b9117568e2d1fea393476a8e4a1d3058e0b240eb80d3019e030e062e0d3618f6346c69dcc3b9977316e64dcd9b9b96b14d6076d0edb1db23b68b6c86db1bb0b7646ed0dd81bb537626eccddb6bb7376baec75db47758ee31dce3bfc7778ee9a5c34b8e97292eb25c64ba897312e225cd17b42f285e90bc217ac2f385e30bc817a02f005e20bd417982f705e42bc457a8af195e12bd25794af695e323d647b80f101e623dc479a031406140c3418d835d86468c1b1bbb337662ecd5d9a3b326d68dac4b5996b4ad655adab58d6b0cd6cb6c16d92db61b6636d46dacdb69b6536dcbb997752ee25dd43b887708ee91dca3b827714eeb85ff0bbe173c2ed85cb0ba817f86ef0dc31bb237446eec5cd8bb3172e2e9c5d68bb517422ff05da0bad47328ea51c4a3a887610e421c103b407280e901cb059007000ec06d501b2034a069a0c7a189a36346068d96992d345a6634c1d9836b02d685ac8b5b16b0ad675ac735ae6b5ad699acb35b66b08d6236c66da4db09b6c5dc8bba17702ee81dc03b907760eee1dcc3ba297052e4a5c70ba6170c2ee05cc0bb437706e60dd41b8837562e2c5c78b87173a2e545c28bbc17382e105d8a39147428e051c443a087010eb01c6038407100e182d0038c1b2036b00ce01be035e06be0cfe197e36fc67fccffd8ffb5ff641fd83f847f0cfe66fd9dfacff23fe17fc45f83ff497ea2fcc5fb8bf5006300c581bd8337061b0c3b1ace303660dcd1b9a0db01b6816c02d8a17047618edca3810f041e843cc07808f411e423d847888f511e200d2018d033d061d0c76193a34ec6034c869a1b360d641ad815902b442e226d185950b5a16e82d439b41b2836906c20da01b60e641cca0184032406b40c741974307468e8d0d188d341a6c34d035806b105680ac10b802b0616142c6859a0b10e6e42cc85fc0b7816702d039807372c6b7adbedfbd757eff9bd6f7fbef37dedfbd9cfa79f3f3ffe7fecfa9a7594677afef5bbd737efefdd2f7abef17de5fbdff7879f6f3eb67cacfb5a776467f6d6fbb3f77cde37bfef79fef67de8e7ddcf8f9f7f3ef67dacf9da76c46d7dc5fbb7f70bde77bddf7ffef5fde6e7cbcfaf9f3b3e967dad3ba23fbee37dc9fb976f3edef7bc9f7a7ef1e4e113db51ffd36fa6f7ad7edfff707ee7fddfb795ef47de3fbd693b5a77b87fdefdf993fbf7f6fd7c27d845f0a7e4b0fff5af731fb7f2ecefbff6f4ede2dbd4f7b9ef0fde4e7d12794cffc867fad9f5bbeb2bee97dd7fbb5ef5ede87bd8f783efff5eec1dad3b54376c676cffedabeb3976f7ddbb7a7f71edff3bc4f799ef3f5ff27d5cf90cf6d1ffd0d2a1ab637fa6ffacdf5b2eb0beeffdcbfb8ff766de07bc8f7afaf7f5e2e7c543b5a77306860fed9bdb36fd6e7dfedda9f70edeadbc9b7bcef59de853c347a68f1906020cfe99bd34fd6c7dfdeda1f70feeedbd1b798ef71decd1ce07b5a73f06de0d7e187e30fe65fcc3fd97fbfebe38fc03fae3f7c7e58fda1f9c3f707ff60d2c1b6c35ec6bf4dcd997eb67b667dc4fb9b6f5deee9bc0cb814f781ed03ff419c833e87f68c7e9fbd30fd64bac8fb81f7fdeef3dfe7b8f47590e781cb039f031e063f8d7f1b7f31fe69fedbfdbbfbfc7e32fd65fa43f217ec0fd85fab030606be8dfb1b7b3ff668bafeedbef74dee7bdc1b7b26f44deb03d907940f691e740c8818fa37746ef4db75aaeb70d6dbddd7b8ef74aeff9dff8b8c87650e181d007b7031f067f8d3f9bbf337f681fcf1fb63f087e80fd05f803f017ecc0d5c1ff6379c7fdcff75a3bb07765bdd4b795777ceea11fe038c0f440e103ca81a28353466b4cb75ab6b7ad66bdcebb85773ceeac2c585a8075836c01fe01fe037e06fe0dfe1a7e37fe6bfcd6bf9d7f7afff5fc5bfab7f0efe9dfcbbfb77f3efe8bfc97fb2ff15feabfcd7fbaff0afe95fcabf817f42fe45fd8bfa97f10fea1fcc3fb87f68fe91ffe3fbc7f38feb1fc63ffe7f7cfe79fd73f8e7f05fec3fc87fa0ff01fe23fd4dfb9bf51fe63fd1df83bf277eaefdc7f84ff49fe53fda7f8cff39fef3ffe7f81ff43fec7fc4ffa9ff33fee7fc95fa2bf0ffed80dd819703fd87fe8cfb1a7b356e7feecdddbbbbf776aeec9ddb3bb0eee5dddbbb8f775eee7dddfbbff777aeff5dc2b7a56f2aded5bc6b7ad6f3adef5bfeb7996f72dffcbdf979f2f5e5e3cbd297b52f2a5ff4bde979d2f5a5e34bdc97992ffc5ef8bcf17ae2f1c5ea8bdd179aaf755e7abdf57feaf5d5e1ebd3d78baf575e6ebddd7fbaf393e327d64fb49f713e867c8cfb19f133e06bc24f859f7406f40df41af437f465e8db6982d35ed66daddb59adb75b6ab6c1bba37726eecddc5bbab7736eeeddd3bb8d775aee5addb5b8eb75d6e7addf5bfeb76b6e7eddfdbffb75f6e3eddbdb97b74f6e1eddb9b9737fe6efcdcf9baf371e6ff4dde9b9d37526ee4dcc9bae371c6e78dd31b8a37246e08dc98ba317062e345d28bb117022e505d20bbd473a8e351d2a385472a8ee21cc4382876416482c503a0037807fc0ffc1ffc37fc7ff8fff9bffbfff60dfd1bf937f66fe6dfddbf8f7f5efefdfffbf86ff4dfe5bfdb7f8eff5dfe7bfdf7ffeff1afed5fc4bf947f72fe65fdd3f9a7f54fe29fc93fb27f44fe09fdb3f967f4cfe57fc6ffadff3bfef7ffeff8bff57fe6ffd1ff93ff67feefffdffa7ff2ffed2fc3dfa7bf6ffe3ffd7ff9fff2f7edefc7dfafbf7ffffffcfdfbfbfff7ee3ecc7da8fb11f6e00c701a7037706fb0cbb1fce336e6edcd3dd87bb2f76deedfdd9fbb1f76beec5dd81b7436e46dd8db99b7736e26dd4dbadb7665e4cbd197832f165eacbdd979b2f6e5e5cbd397872f0a5ec4bc897a12f025ea4bc497b62f2c5e98bc317b22f245e08bd1178a2f155e8abc157b2af255e3abc357a6af2d5edabc1d7a3af275ecebca4f809f413e427d84f989f113ea27c00da81b1036606cc0196033606760cf61b7a36ec62b4fdd9ff6b7ed61b6d36d96db6db67b6df6dfedb616e12dd25b94b7696ff2dde5b9cb74d6ecadc95b95b70b6e36dfedbbdb73b6feeddddb9bb7576e2edd99bbb37366eacdc59bb5372a6e94dc49bb137586e30dce1bb037206ee85cd0baa17582e305c00bb047208e211c84d809b2616f42da85a90b1216842da05940b4816a82c505a80b0416c02c805b0032006d00fe81ae836e867e8c3d1a7a375a6ab4cfb58f6b0ed69dacbb5b76b1db6bb6c56d80b7416e42dc45ba8b7716e62dc65bacb70d6e8adc15baab7156eeadcd5ba5b7676e4edd1db83b74e6e1cdd19b8337266eb4dc69b8537226e84dc09ba437086e50dd01b8037642e485d80b9017402e205d02380476136826d985fd0b3a16942d885910b0216b02c605840b7016882cc05880b4016002c13f00fe05fc1bf81ff07fe077c1ef819f023e0fbc0f7836f01de0ebc0d780af025e00bc09b803f017e06fc1df80ff02be037c04f801f02de0f3c0e780cf071e01bc0c7814f009e006c01b80b7036e0edc07b81f707ee0f5c0eb80d707ce079c073816700ce043c007808f032a0fd405683ad077a0f641d4837702ee015c04b8117074e071c0d38387014e049c013809503ea04b41f681bd03b205641cd8077072e065c00b83c7018e051c0238187010e041c003811501ea00b40f6807d01b206e40cd83db06f604ec1d583cb03960fcc1b981b307c60e8c0d1801500ea053407680bd07320fa404d81db02b602ec0b580ab019607cc1d980b303c6038c0518105026a01340d6813d0332016408d80db00b600ec0d5814b01e605cc039813302c6048c0118005006a0434036803d023207a41fc83fb02f60fac035838b00960f4c0a9803300c6050c08183a5024a05141ea8375079a05b40be809901d207e40fd83bb03d604ac0c5810b03a60e4c08983c30086060c1f28025008a07540ba81cd073a0f741be816901f203ec03d80eb0056022c00580d300a6024c0e1838300060794052838501aa0ed4066819d03ba0ff40348379025206ec03883d1072202441f081930026030c1c0808301ca0f140628395036a0e3404e80dd003204e40bc80a906e20ec40e88151022207840308121078206040808165038a06140aa800d031a04740ae81fd007201e401480f1036204c4028819102c20e8401081c10282020403281a5010a015405a808d003a017407e80b9077206a40b880b10062034400880e10342028406080410002060a04140028085001a0434186828d011a06341c6804d049a05341a680cd059a07341e6802d065a02b409682ad035a0eb4136806d02da0db40f680ed05da0fb418e809d053a067408e839d05ba07741ee803d027a0cf405e82bd037a0ef400e80dd00fa09f40be837d01fa0bf40fe83fd001800b000e003c00f80d040a0804104820f04190816106c209841f08091052200c4098833103620ec417881f107e20aa405483e903d20ba4074826900d205a41b480d905b20f641428185070a01141228145018a0b140e283c504ca039417281e507ca0a5402a825502aa07541ea81b5076a05d40fa805d06ba00400380038004801d01c08281020203040e0812105420e8407081e102220644028835101620ac4038817106e203c416480c9079207241848329025200a40d483a902320c6402c825906b2076405c82b903720ee40bc8379068a009419282a500ca05941b28315012a0e541aa8035066a0ad413a837507ea057401000080030001001a01810102000418082c1004202840d0806105c20044188839104a2054406882d103a20f44138824900920d240a4800902120a2404481890712006404c829903320e640ac803902720ce403c827901f20be40fc83f9024a02940d283a5002a04540ca80d505aa04d405a807501ea0bd412e8000006000a003c0014) i + 65536*(entry 47 0xdf8eef806fa1bf2ddf20df637e1bbe61be46fc977c437ca5f82ef846f89bf15df28df0b7e6bbe09be96fc077c937cadf90ef8a6fb5bf11df34df1b7e63be19beb6fc277cb37cedf94ef8e6fbdbf19df3cdffb7e73bef9be2efc24fc8b7cddf809f896fbbbf213f32dff77e227e0dbe0afcc4fc9b7d87d9cbd98bd90fb197b117b41f652f642f603ec25ec05ec000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000055c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000079200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000490000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) i
def switch (i : ℕ) := alternative (offer i) (direction i)
private theorem trafficjoin (p n : ℕ)
    (u : allN p switch = true) (v : allN n (fun j => switch (p+j)) = true) :
    allN (p+n) switch = true := by
  refine allN_eq.mpr ?_
  intro j hj
  by_cases h : j < p
  · exact allN_eq.mp u j h
  have hx := allN_eq.mp v (j-p) (by omega)
  rwa [show p+(j-p) = j by omega] at hx
private theorem trafficup0 : allN 0 switch = true := by decide +kernel
private theorem trafficup96 : allN 96 switch = true := trafficjoin 0 96 trafficup0 (by decide +kernel)
private theorem trafficup192 : allN 192 switch = true := trafficjoin 96 96 trafficup96 (by decide +kernel)
private theorem trafficup288 : allN 288 switch = true := trafficjoin 192 96 trafficup192 (by decide +kernel)
private theorem trafficup384 : allN 384 switch = true := trafficjoin 288 96 trafficup288 (by decide +kernel)
private theorem trafficup480 : allN 480 switch = true := trafficjoin 384 96 trafficup384 (by decide +kernel)
private theorem trafficup576 : allN 576 switch = true := trafficjoin 480 96 trafficup480 (by decide +kernel)
private theorem trafficup672 : allN 672 switch = true := trafficjoin 576 96 trafficup576 (by decide +kernel)
private theorem trafficup768 : allN 768 switch = true := trafficjoin 672 96 trafficup672 (by decide +kernel)
private theorem trafficup864 : allN 864 switch = true := trafficjoin 768 96 trafficup768 (by decide +kernel)
private theorem trafficup960 : allN 960 switch = true := trafficjoin 864 96 trafficup864 (by decide +kernel)
private theorem trafficup1056 : allN 1056 switch = true := trafficjoin 960 96 trafficup960 (by decide +kernel)
private theorem trafficup1152 : allN 1152 switch = true := trafficjoin 1056 96 trafficup1056 (by decide +kernel)
private theorem trafficup1248 : allN 1248 switch = true := trafficjoin 1152 96 trafficup1152 (by decide +kernel)
private theorem trafficup1344 : allN 1344 switch = true := trafficjoin 1248 96 trafficup1248 (by decide +kernel)
private theorem trafficup1440 : allN 1440 switch = true := trafficjoin 1344 96 trafficup1344 (by decide +kernel)
private theorem trafficup1536 : allN 1536 switch = true := trafficjoin 1440 96 trafficup1440 (by decide +kernel)
private theorem trafficup1632 : allN 1632 switch = true := trafficjoin 1536 96 trafficup1536 (by decide +kernel)
private theorem trafficup1728 : allN 1728 switch = true := trafficjoin 1632 96 trafficup1632 (by decide +kernel)
private theorem trafficup1824 : allN 1824 switch = true := trafficjoin 1728 96 trafficup1728 (by decide +kernel)
private theorem trafficup1920 : allN 1920 switch = true := trafficjoin 1824 96 trafficup1824 (by decide +kernel)
private theorem trafficup2016 : allN 2016 switch = true := trafficjoin 1920 96 trafficup1920 (by decide +kernel)
private theorem trafficup2112 : allN 2112 switch = true := trafficjoin 2016 96 trafficup2016 (by decide +kernel)
private theorem trafficup2208 : allN 2208 switch = true := trafficjoin 2112 96 trafficup2112 (by decide +kernel)
private theorem trafficup2304 : allN 2304 switch = true := trafficjoin 2208 96 trafficup2208 (by decide +kernel)
private theorem trafficup2400 : allN 2400 switch = true := trafficjoin 2304 96 trafficup2304 (by decide +kernel)
private theorem trafficup2496 : allN 2496 switch = true := trafficjoin 2400 96 trafficup2400 (by decide +kernel)
private theorem trafficup2592 : allN 2592 switch = true := trafficjoin 2496 96 trafficup2496 (by decide +kernel)
private theorem trafficup2688 : allN 2688 switch = true := trafficjoin 2592 96 trafficup2592 (by decide +kernel)
private theorem trafficup2784 : allN 2784 switch = true := trafficjoin 2688 96 trafficup2688 (by decide +kernel)
private theorem trafficup2880 : allN 2880 switch = true := trafficjoin 2784 96 trafficup2784 (by decide +kernel)
private theorem trafficup2976 : allN 2976 switch = true := trafficjoin 2880 96 trafficup2880 (by decide +kernel)
private theorem trafficup3072 : allN 3072 switch = true := trafficjoin 2976 96 trafficup2976 (by decide +kernel)
private theorem trafficup3168 : allN 3168 switch = true := trafficjoin 3072 96 trafficup3072 (by decide +kernel)
private theorem trafficup3264 : allN 3264 switch = true := trafficjoin 3168 96 trafficup3168 (by decide +kernel)
private theorem trafficup3360 : allN 3360 switch = true := trafficjoin 3264 96 trafficup3264 (by decide +kernel)
private theorem trafficup3456 : allN 3456 switch = true := trafficjoin 3360 96 trafficup3360 (by decide +kernel)
private theorem trafficup3552 : allN 3552 switch = true := trafficjoin 3456 96 trafficup3456 (by decide +kernel)
private theorem trafficup3648 : allN 3648 switch = true := trafficjoin 3552 96 trafficup3552 (by decide +kernel)
private theorem trafficup3744 : allN 3744 switch = true := trafficjoin 3648 96 trafficup3648 (by decide +kernel)
private theorem trafficup3840 : allN 3840 switch = true := trafficjoin 3744 96 trafficup3744 (by decide +kernel)
private theorem trafficup3936 : allN 3936 switch = true := trafficjoin 3840 96 trafficup3840 (by decide +kernel)
private theorem trafficup4032 : allN 4032 switch = true := trafficjoin 3936 96 trafficup3936 (by decide +kernel)
private theorem trafficup4128 : allN 4128 switch = true := trafficjoin 4032 96 trafficup4032 (by decide +kernel)
private theorem trafficup4224 : allN 4224 switch = true := trafficjoin 4128 96 trafficup4128 (by decide +kernel)
private theorem trafficup4320 : allN 4320 switch = true := trafficjoin 4224 96 trafficup4224 (by decide +kernel)
private theorem trafficup4416 : allN 4416 switch = true := trafficjoin 4320 96 trafficup4320 (by decide +kernel)
private theorem trafficup4512 : allN 4512 switch = true := trafficjoin 4416 96 trafficup4416 (by decide +kernel)
private theorem trafficup4608 : allN 4608 switch = true := trafficjoin 4512 96 trafficup4512 (by decide +kernel)
private theorem trafficup4704 : allN 4704 switch = true := trafficjoin 4608 96 trafficup4608 (by decide +kernel)
private theorem trafficup4800 : allN 4800 switch = true := trafficjoin 4704 96 trafficup4704 (by decide +kernel)
private theorem trafficup4873 : allN 4873 switch = true := trafficjoin 4800 73 trafficup4800 (by decide +kernel)
theorem traffic : allN 4873 switch = true := trafficup4873
def cornerBand0 : Ticket := ⟨6,6,1,1,1,12,16332291022⟩
theorem edgeCorner0 : traverse (fun j => test (Iris71.Certificate.Corridor.Auction.Peak.boundsCorner j) cornerBand0 14974 &&
    decide (visible (flagsCorner j) cornerBand0)) 16 (Iris71.Certificate.Corridor.Auction.Corner16.rootOf 7) 8123 = true := by decide +kernel
def cornerBand1 : Ticket := ⟨6,6,1,1,13,24,19975565569⟩
theorem edgeCorner1 : traverse (fun j => test (Iris71.Certificate.Corridor.Auction.Peak.boundsCorner j) cornerBand1 14974 &&
    decide (visible (flagsCorner j) cornerBand1)) 16 (Iris71.Certificate.Corridor.Auction.Corner16.rootOf 7) 3315 = true := by decide +kernel
def cornerBand2 : Ticket := ⟨6,6,1,1,25,32,21807645304⟩
theorem edgeCorner2 : traverse (fun j => test (Iris71.Certificate.Corridor.Auction.Peak.boundsCorner j) cornerBand2 14974 &&
    decide (visible (flagsCorner j) cornerBand2)) 16 (Iris71.Certificate.Corridor.Auction.Corner16.rootOf 7) 7923 = true := by decide +kernel
def cornerBand3 : Ticket := ⟨6,6,1,1,33,46,22601100329⟩
theorem edgeCorner3 : traverse (fun j => test (Iris71.Certificate.Corridor.Auction.Peak.boundsCorner j) cornerBand3 14974 &&
    decide (visible (flagsCorner j) cornerBand3)) 16 (Iris71.Certificate.Corridor.Auction.Corner16.rootOf 7) 4083 = true := by decide +kernel
def cornerBand4 : Ticket := ⟨6,6,1,1,47,60,24893849058⟩
theorem edgeCorner4 : traverse (fun j => test (Iris71.Certificate.Corridor.Auction.Peak.boundsCorner j) cornerBand4 14974 &&
    decide (visible (flagsCorner j) cornerBand4)) 16 (Iris71.Certificate.Corridor.Auction.Corner16.rootOf 7) 1715 = true := by decide +kernel
def cornerBand5 : Ticket := ⟨6,6,1,1,61,61,26500000000⟩
theorem edgeCorner5 : traverse (fun j => test (Iris71.Certificate.Corridor.Auction.Peak.boundsCorner j) cornerBand5 14974 &&
    decide (visible (flagsCorner j) cornerBand5)) 16 (Iris71.Certificate.Corridor.Auction.Corner16.rootOf 7) 1577 = true := by decide +kernel
def band19 : Ticket := ⟨17,1,1,1,1,1,26500000000⟩
theorem edge19 : traverse (fun j => test (Iris71.Certificate.Corridor.Auction.Peak.boundsCorner j) band19 14974 &&
    decide (visible (flagsCorner j) band19 ∧ 21 ≤ (Iris71.Certificate.Corridor.Auction.Peak.boundsCorner j).tick)) 16 (Iris71.Certificate.Corridor.Auction.Corner16.rootOf 7) 361 = true := by decide +kernel
def band20 : Ticket := ⟨18,1,1,1,1,1,26500000000⟩
theorem edge20 : traverse (fun j => test (Iris71.Certificate.Corridor.Auction.Peak.boundsCorner j) band20 14974 &&
    decide (visible (flagsCorner j) band20 ∧ 22 ≤ (Iris71.Certificate.Corridor.Auction.Peak.boundsCorner j).tick)) 16 (Iris71.Certificate.Corridor.Auction.Corner16.rootOf 7) 713 = true := by decide +kernel
def band21 : Ticket := ⟨19,1,1,1,1,1,26500000000⟩
theorem edge21 : traverse (fun j => test (Iris71.Certificate.Corridor.Auction.Peak.boundsCorner j) band21 14974 &&
    decide (visible (flagsCorner j) band21 ∧ 23 ≤ (Iris71.Certificate.Corridor.Auction.Peak.boundsCorner j).tick)) 16 (Iris71.Certificate.Corridor.Auction.Corner16.rootOf 7) 51 = true := by decide +kernel
def band22 : Ticket := ⟨20,1,1,1,1,1,26500000000⟩
theorem edge22 : traverse (fun j => test (Iris71.Certificate.Corridor.Auction.Peak.boundsCorner j) band22 14974 &&
    decide (visible (flagsCorner j) band22 ∧ 24 ≤ (Iris71.Certificate.Corridor.Auction.Peak.boundsCorner j).tick)) 16 (Iris71.Certificate.Corridor.Auction.Corner16.rootOf 7) 3747 = true := by decide +kernel
def band23 : Ticket := ⟨21,1,1,1,1,1,26500000000⟩
theorem edge23 : traverse (fun j => test (Iris71.Certificate.Corridor.Auction.Peak.boundsCorner j) band23 14974 &&
    decide (visible (flagsCorner j) band23 ∧ 25 ≤ (Iris71.Certificate.Corridor.Auction.Peak.boundsCorner j).tick)) 16 (Iris71.Certificate.Corridor.Auction.Corner16.rootOf 7) 99 = true := by decide +kernel
def band24 : Ticket := ⟨22,1,1,1,1,1,26500000000⟩
theorem edge24 : traverse (fun j => test (Iris71.Certificate.Corridor.Auction.Peak.boundsCorner j) band24 14974 &&
    decide (visible (flagsCorner j) band24 ∧ 26 ≤ (Iris71.Certificate.Corridor.Auction.Peak.boundsCorner j).tick)) 16 (Iris71.Certificate.Corridor.Auction.Corner16.rootOf 7) 2547 = true := by decide +kernel
def band25 : Ticket := ⟨23,1,1,1,1,1,26500000000⟩
theorem edge25 : traverse (fun j => test (Iris71.Certificate.Corridor.Auction.Peak.boundsCorner j) band25 14974 &&
    decide (visible (flagsCorner j) band25 ∧ 27 ≤ (Iris71.Certificate.Corridor.Auction.Peak.boundsCorner j).tick)) 16 (Iris71.Certificate.Corridor.Auction.Corner16.rootOf 7) 577 = true := by decide +kernel
def band26 : Ticket := ⟨24,1,1,1,1,1,26500000000⟩
theorem edge26 : traverse (fun j => test (Iris71.Certificate.Corridor.Auction.Peak.boundsCorner j) band26 14974 &&
    decide (visible (flagsCorner j) band26 ∧ 28 ≤ (Iris71.Certificate.Corridor.Auction.Peak.boundsCorner j).tick)) 16 (Iris71.Certificate.Corridor.Auction.Corner16.rootOf 7) 8 = true := by decide +kernel
def outsideRow : Ticket := ⟨25,1,1,1,1,1,26500000000⟩
theorem outside : traverse (fun j => test (Iris71.Certificate.Corridor.Auction.Peak.boundsCorner j) (outsideRow) 14974 &&
    decide (visible (flagsCorner j) (outsideRow) ∧ (Iris71.Certificate.Corridor.Auction.Peak.boundsCorner j).z = 0)) 16 (Iris71.Certificate.Corridor.Auction.Corner16.rootOf 7) 0 = true := by decide +kernel
end Iris71.Certificate.Corridor.Auction.Port.Corner16
end
end
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Auction.Port.Corner16
open Iris71.Certificate.Corridor.Auction.Corner16 Iris71.Certificate.Corridor.Auction.Port.Peak
open Iris71.Geo Iris71.Geo.Radial Iris71.Dual Iris71.Certificate.Corridor.Auction.Peak
variable {x y a b c j d m : ℕ} {r : Ticket} {N : ℚ}
def OpenFlags (f x y a b : ℕ) : Prop :=
  (f.testBit 1 = true → 500 ≤ a) ∧
  (f.testBit 2 = true → 1 ≤ y ∧ (1 ≤ x ∧ 18 ≤ b ∨ 2 ≤ x ∧ 14 ≤ b ∨
    3 ≤ x ∧ 10 ≤ b ∨ 4 ≤ x ∧ 6 ≤ b)) ∧
  (f.testBit 3 = true → x = 4 ∧ y = 2)

def CoveredPeak (x y a b : ℕ) (N : ℚ) : Prop :=
  ∃ k i, 4 ≤ k ∧ k ≤ 7 ∧ Path Iris71.Certificate.Corridor.Auction.Peak.boundsCorner i (Iris71.Certificate.Corridor.Auction.Corner16.rootOf k) ∧
    Bid (Iris71.Certificate.Corridor.Auction.Peak.boundsCorner i) (14974/1000) x y a b N ∧ OpenFlags (flagsCorner i) x y a b

theorem traverse_ok {ok : ℕ → Bool} (q : traverse ok d j m = true) :
    ∃ i, Path Iris71.Certificate.Corridor.Auction.Peak.boundsCorner i j ∧ ok i = true := by
  induction d generalizing j m with
  | zero => contradiction
  | succ d ih =>
    simp only [traverse] at q
    split at q
    · exact ⟨j,Path.leaf (by assumption),q⟩
    rename_i h
    split at q
    · obtain ⟨i,p,he⟩ := ih q
      exact ⟨i,.left h p,he⟩
    obtain ⟨i,p,he⟩ := ih q
    exact ⟨i,.right h p,he⟩

theorem take_ok (h : takePath r m = true) (hc : r.covers x y a b)
    (hn : N ≤ val (discount r)) : CoveredPeak x y a b N := by
  obtain ⟨i,hp,ht⟩ := traverse_ok h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨u,he⟩ := test.sound ht.1
  have hf := hc.cls he
  obtain ⟨rfl,rfl,ha,_,hb,_⟩ := hc
  refine ⟨4+m%4,i,by omega,by omega,hp,?_,?_⟩
  · exact u.relax (by norm_num) (u.cls.trans hf.symm) le_rfl ha hb hn (.inr (.inl le_rfl))
  obtain ⟨v,w,t⟩ := ht.2
  refine ⟨fun h => (v h).trans ha,?_,t⟩
  intro h
  obtain ⟨s,k⟩ := w h
  exact ⟨s,by omega⟩

theorem choose_ok (h : alternative r m = true) (hc : r.covers x y a b) :
    ∃ t : Ticket, ∃ v : ℕ, takePath t v = true ∧ t.covers x y a b ∧ t.rate = r.rate := by
  obtain ⟨hx,hy,ha,ha',hb,hb'⟩ := hc
  unfold alternative at h
  split at h
  · rename_i p
    obtain ⟨_,_,hl,hu⟩ := p
    obtain ⟨c,d⟩ := Bool.and_eq_true_iff.mp h
    by_cases u : b ≤ 80
    · exact ⟨_,_,c,⟨hx,hy,ha,ha',hb,u⟩,rfl⟩
    exact ⟨_,_,d,⟨hx,hy,ha,ha',show 81 ≤ b by omega,hb'⟩,rfl⟩
  split at h
  · simp only [Bool.and_eq_true] at h
    by_cases u : a ≤ 900
    · exact ⟨_,_,h.1.1.1,⟨hx,hy,ha,u,hb,hb'⟩,rfl⟩
    by_cases v : a ≤ 3000
    · exact ⟨_,_,h.1.1.2,⟨hx,hy,show 901 ≤ a by omega,v,hb,hb'⟩,rfl⟩
    by_cases w : a ≤ 6000
    · exact ⟨_,_,h.1.2,⟨hx,hy,show 3001 ≤ a by omega,w,hb,hb'⟩,rfl⟩
    exact ⟨_,_,h.2,⟨hx,hy,show 6001 ≤ a by omega,ha',hb,hb'⟩,rfl⟩
  exact ⟨_,_,h,⟨hx,hy,ha,ha',hb,hb'⟩,rfl⟩

theorem transport (hj : j < desk0.book.size) (hc : (offer j).covers x y a b)
    (cost : ∀ r : Ticket, r.covers x y a b → r.rate = (offer j).rate → N ≤ val (discount r)) :
    CoveredPeak x y a b N := by
  have h : alternative (offer j) (direction j) = true := allN_eq.mp traffic j hj
  obtain ⟨r,m,hp,hr,hc⟩ := choose_ok h hc
  exact take_ok hp hr (cost _ hr hc)
end Iris71.Certificate.Corridor.Auction.Port.Corner16
end
end
end PackCornerSorted16

section PackCornerRedeem16
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
section
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Certificate.Corridor.Auction
open Finset Iris71.Geo Iris71.Certificate.Data
variable {ι : Type} {pool : Finset ι} {w t : ι → ℚ}
variable {M k : ℕ} {E : ℚ} {i : Bin} {L : Layers (value M)}
variable {a : Interval.Terms E}

def cornerLimitTest (M : ℕ) (i : Bin) (a : Interval.Terms E) (r : CoarseRows) : Bool :=
  decide (i.hi ≤ 8420 ∧ M ≤ 100000000 ∧ r.w r.last ≤ 149300000000) &&
    r.tight 1024 100000000 M 215000 i.stop i.gap a.gl fourthR fourthP
      (unbounded 1024 100000000) cumU cumV

def CornerLimits (M : ℕ) (a : Interval.Terms E) : Prop :=
  ∀ i ∈ (cb0 :: cornerLane), ∃ r, cornerLimitTest M i a r = true

theorem CornerLimits.prices (h : CornerLimits M a) (hi : i ∈ (cb0 :: cornerLane)) : rat 200 i.hi ≤ 421/10 := by
  obtain ⟨_,h⟩ := h i hi
  have u := (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1).1
  exact ((rat_le (by decide : 0<200)).mpr u).trans (by norm_num [rat])

theorem CornerLimits.bound1493 (h : CornerLimits M a) (hi : i ∈ (cb0 :: cornerLane))
    (h₀ : CoarseSource L (value 215000) (value i.gap) (E*Dual.V) pool w t)
    (ht : ∀ P ∈ pool, t P ≤ value i.stop) : (∑ P ∈ pool, w P) ≤ 1493 := by
  obtain ⟨r,hr⟩ := h i hi
  obtain ⟨hc,hh⟩ := Bool.and_eq_true_iff.mp hr
  obtain ⟨_,hm,hf⟩ := of_decide_eq_true hc
  have he : a.g.E*a.g.V = E*Dual.V := by rw [a.gc.heavy,a.gc.volume]
  rw [← he] at h₀
  have hl : value M ≤ 1 := (Dual.val_le.mpr hm).trans (by norm_num [Dual.val,Dual.unit,rat])
  have hg := CoarseRows.readyTight (J:=r) h₀ (PayTable.free (by decide) (by decide) hl L) commonQuad a.gv hh
  have hu := (Grid.row hg r.last le_rfl).prefix h₀.nonneg (rat_nonneg _ _) (Grid.last hg)
  rw [filter_true_of_mem ht] at hu
  exact hu.trans ((Dual.val_le.mpr hf).trans (by norm_num [Dual.val,Dual.unit,rat]))

theorem CornerLimits.bound (h : CornerLimits M a) (hi : i ∈ (cb0 :: cornerLane))
    (h₀ : CoarseSource L (value 215000) (value i.gap) (E*Dual.V) pool w t)
    (ht : ∀ P ∈ pool, t P ≤ value i.stop) : (∑ P ∈ pool, w P) ≤ 1532 := by
  exact (h.bound1493 hi h₀ ht).trans (by norm_num)

def cornerBand (i : Bin) (T r p : ℕ) : CoarseRows :=
  ⟨⟨0,fun _ => 149300000000,fun b => if b=0 then 215000 else i.stop+1⟩,
    fun _ => T,fun _ => r,fun _ => p⟩

def atCorner (i : Bin) : CoarseRows :=
  if i.lo = 0 then cornerBand i 3681195 9749070 10343263051558674 else
  if i.lo = 2200 then cornerBand i 3681195 9212241 10278007465946434 else
  if i.lo = 3800 then cornerBand i 3681195 8697822 10233524489661234 else
  if i.lo = 4600 then cornerBand i 3681195 8380461 10215499585661362 else
  if i.lo = 5050 then cornerBand i 3681195 8158462 10204676268075170 else
  if i.lo = 5350 then cornerBand i 3681195 7999531 10197927800711122 else
  if i.lo = 5600 then cornerBand i 3681195 7855771 10195791054481154 else
  if i.lo = 5800 then cornerBand i 3681195 7730294 10192259517621842 else
  if i.lo = 5960 then cornerBand i 3681195 7625889 10193376209118642 else
  if i.lo = 6120 then cornerBand i 3681195 7507593 10194969641985266 else
  if i.lo = 6320 then cornerBand i 3681195 7384853 10189140297622578 else
  if i.lo = 6540 then cornerBand i 3681195 7384853 10189140297622578 else
  if i.lo = 6780 then cornerBand i 3681195 7384853 10189140297622578 else
  if i.lo = 7050 then cornerBand i 3681195 7384853 10189140297622578 else
  if i.lo = 7600 then cornerBand i 3681195 7384853 10189140297622578 else
  cornerBand i 0 0 0

theorem corner_limits : CornerLimits 11360328 Interval.billCorner := by
  have h : (cb0::cornerLane).all (fun i => cornerLimitTest 11360328 i Interval.billCorner (atCorner i)) = true := by decide +kernel
  exact fun i hi => ⟨atCorner i,List.all_eq_true.mp h i hi⟩
end Iris71.Certificate.Corridor.Auction
end
section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Dual
open scoped Classical
variable {N : Net Ω (Fin 5)} {C : ℕ} {E : ℚ}
variable {g : Decoders} {w : K} {Γ Δ : Finset K} {cut : K → Ideal R} {i j : Bin}

open Auction
variable {τ : ℚ} {M G k f : ℕ} {L : Layers (value M)} {J P : Ideal R}
variable {a : Certificate.Interval.Terms E}

namespace Regular
variable (q : Regular N C i j g w Γ Δ cut)
include q

theorem corner_heights (s : Selection N G C E L f (cb0 :: cornerLane) i j)
    (h : CornerLimits M a) :
    (∑ P ∈ sponsors N C i Δ cut, posted firstProjection E P) ≤ 1493 ∧
    (∑ P ∈ sponsors N C i Δ cut, posted secondProjection E P) ≤ 1493 := by
  have reg := q.register E (fun _ => .base) s.located.gap
  exact ⟨h.bound1493 s.located.row (reg.outer s.survey s.located.valid firstProjection Entry.H
      s.survey.left reg.first (fun P hp he => (reg.idle P hp he).2.1)) reg.stop,
    h.bound1493 s.located.row (reg.outer s.survey s.located.valid secondProjection Entry.J
      s.survey.right reg.second (fun P hp he => (reg.idle P hp he).2.2)) reg.stop⟩

theorem corner_child_adjustments (s : Selection N G C E L f (cb0 :: cornerLane) i j)
    (h : CornerLimits M a) (hm : E ≤ 20) :
    (∑ A ∈ kids Δ cut, adjustment N C i A) ≤ 2105000000000 +
      lineBill (kids Δ cut) (fun A => closeTime i N C (seating N C i A)) := by
  let R := kids Δ cut
  have hx : q.children.due secondProjection E ≤ 421/10 := by
    let c := q.children
    have u : c.due secondProjection E < rat 200 i.hi :=
      s.located.payment (Or.inr rfl) s.survey.right s.survey.weights s.survey.scale
        c.separate c.valid c.later c.nonneg c.stop
    exact u.le.trans (h.prices s.located.row)
  have he := s.survey.scale.large
  have ht (A) (ha : A ∈ R) := (seated N C i A).low q.time (q.kid ha).1 (q.kid ha).2.2.1
  unfold lineBill curvePart
  rw [sum_filter]
  apply le_trans _ (add_le_add
    (show 50000000000 * q.children.due secondProjection E ≤ 2105000000000 by linarith only [hx]) le_rfl)
  unfold Children.due
  rw [mul_sum]
  change (∑ A ∈ R, adjustment N C i A) ≤
    (∑ A ∈ R, 50000000000 * secondProjection.payment E (value 170000)
      (closeTime i N C (seating N C i A)-value 215000) A (rankKid A)) + _
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro A ha
  have hc := (q.kid ha).2.2.2
  unfold adjustment
  by_cases hf : rankKid A = 1
  · rw [if_pos hf,if_neg (not_not.mpr hf),add_zero,hf]
    exact sheet_charge ((hc.resolve_left (fun z => by have := z.1; omega)).2) he hm (ht A ha)
  rw [if_neg hf,if_pos hf]
  exact le_add_of_nonneg_left (mul_nonneg (by norm_num)
    (secondProjection.pay_nn he (Dual.val_nn _) (q.children.nonneg A ha) hc))

theorem corner_sum_charged (s : Selection N G C E L f (cb0 :: cornerLane) i j)
    (h : CornerLimits M a) (hm : E ≤ 20) :
    (∑ P ∈ sponsors N C i Δ cut, chargedAt N C i E Δ cut P) ≤
      lineBill (kids Δ cut) (fun A => closeTime i N C (seating N C i A)) + 940/1000*Settlement.scale := by
  have seats : ∀ A ∈ kids Δ cut, seating N C i A ∈ sponsors N C i Δ cut := by
    intro A ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp (mem_filter.mp ha).1
    exact mem_insert_of_mem (mem_image_of_mem (home N C i cut) hz)
  unfold chargedAt reserveAt mine
  rw [sum_add_distrib,sum_fiberwise_of_maps_to seats,sum_add_distrib,←mul_sum,←mul_sum]
  obtain ⟨h₁,h₂⟩ := q.corner_heights s h
  unfold Settlement.scale
  linarith only [h₁,h₂,q.corner_child_adjustments s h hm]

theorem corner_net_total (s : Selection N G C E L f (cb0 :: cornerLane) i j)
    (h : CornerLimits M a) (hm : E ≤ 20) (pick : Ideal R → Family) :
    (Δ.card : ℚ) ≤
      (∑ P ∈ sponsors N C i Δ cut, (registerRow N C i E Δ cut pick P).N)*Settlement.scale +
      (lineBill (kids Δ cut) (fun A => closeTime i N C (seating N C i A)) + 940/1000*Settlement.scale) := by
  apply le_trans _ (add_le_add le_rfl (q.corner_sum_charged s h hm))
  rw [← q.count_bags,Finset.sum_mul,←sum_add_distrib]
  exact sum_le_sum fun P hp => netSamples_paid _ (q.charge_nn s.survey.scale.large P hp)
end Regular
end Iris71.Certificate.Corridor.Section
end
end

section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Auction.Peak
open Iris71.Geo Iris71.Motion Finset Iris71.Certificate.Data Interval
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry
open Ribbon.Store (Cards)
variable {G C k : ℕ} {E : ℚ} {L : Layers (value 11360328)} {i j : Bin}
variable {F : Motion} {mode d factor : ℕ} {rt pt : ℕ → ℕ} {cut : ℚ} {cfg : DualRate}
variable {ι : Type} {I : Finset ι} {w t N' u : ι → ℚ} {m : Manifest} {g0 : Trail} {a : Times} {c : Cards} {p : Sheet}
variable {W z h : ℕ}

theorem expandedCorner {N : Net Ω (Fin 5)} {cost : ℕ → ℕ → Prop} {l : List Bin}
    (sv : WindowSurvey N G C E L) (loc : Located N C L cost l i j)
    (hc : m.clock i = true) : PayTable L 8192 100000000 (maxClock i m.widths) := by
  have hq : ClockPressure L (value 215000) (value i.gap) (value (i.stop-215000))
      (value 170000) (rat 200 i.lo) :=
    fun a ha hr hz => EitherPane.row loc.lower sv.left sv.right a ha hr hz
  obtain ⟨hs,hδ,hδs⟩ := span_limits loc.valid
  unfold Manifest.clock at hc
  unfold maxClock
  by_cases hlo : i.lo = 0
  · rw [ite_eq_left hlo] at hc ⊢
    have ha : 11360328 ≤ 100000000 := by decide
    apply PayTable.free (by decide) (by decide)
    exact (Dual.val_le.mpr ha).trans (by norm_num [Dual.val,Dual.unit,rat])
  simp only [hlo,if_false] at hc ⊢
  have hc := unpackClock hc
  apply Ribbon.Store.stretch_table
  · simp only [clockTable,Bool.and_eq_true] at hc
    exact hc.1
  intro a ha
  have e := clockTable.sound fourthRoots twoThirdsValid hs hδ hδs
    (by decide) (by decide) hc ha
  have w := hq.width (rat_nonneg _ _) (rat_pos (by decide) hs)
    (rat_pos (by decide) hδ) ((rat_le (by decide)).mpr hδs) (rat_pos (by decide) (by decide))
    (rat_pos (by decide) (Nat.pos_of_ne_zero hlo)) le_rfl (strip_nonneg _ _) e
  rw [add_sub_cancel] at w
  exact w

theorem reduce_coarseCorner {s v : ℚ} (hc : CoarseSource L (value 215000) s v I u t)
    (hn : ∀ x ∈ I, 0 ≤ w x) (hu : ∀ x ∈ I, w x ≤ u x) :
    CoarseSource L (value 215000) s v I w t := by
  refine ⟨hn,hc.start,hc.gap,?_⟩
  intro J sub pos i hi hr ht
  obtain ⟨q,hq⟩ := hc.layer J sub (pos.trans_le (sum_le_sum fun x hx => hu x (sub hx))) i hi hr ht
  refine ⟨q,le_trans ?_ hq⟩
  unfold parentDebit
  exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_right (hu x (sub hx))
    (mul_nonneg (le_max_left ..) (le_max_left ..))

def OuterSourceCorner (L : Layers (value 11360328)) (i : Bin) (I : Finset ι) (w t : ι → ℚ) :=
  CoarseSource L (value 215000) (value i.gap) ((14974/1000)*Dual.V) I w t

theorem StampedCorner.boundary (ok : StampedCorner m g0 i p)
    (hx : PayTable L 8192 100000000 (maxClock i m.widths))
    (hc : OuterSourceCorner L i I w t) (hs : m.outer.has z W 1 h = true) :
    AtMass I w t (value W) (value z) := by
  obtain ⟨hl,hz,hw⟩ := of_decide_eq_true hs
  rw [one_mul] at hw
  unfold OuterSourceCorner at hc
  rw [←billCorner.hc.heavy,←billCorner.hc.volume] at hc
  have pay := Ribbon.Store.payOuter (F:=mgCorner) hc Ribbon.Store.average hx okgCorner
    (allN_eq.mp ok.outer h hl)
  exact pay.mono (Dual.val_le.mpr hw) (Dual.val_le.mpr hz)

theorem StampedCorner.wide (ok : StampedCorner m g0 i p)
    (hx : PayTable L 8192 100000000 (maxClock i m.widths))
    (hc : OuterSourceCorner L i I u t) (hf : 0 < factor)
    (hn : ∀ x ∈ I, 0 ≤ w x) (hu : ∀ x ∈ I, w x ≤ factor*u x)
    (hs : m.outer.has z W factor h = true) :
    AtMass I w t (value W) (value z) := by
  obtain ⟨hl,hz,hw⟩ := of_decide_eq_true hs
  have hf' : 0 < (factor:ℚ) := by exact_mod_cast hf
  apply scaled_limit hf hw
  refine ok.boundary hx (reduce_coarseCorner hc (fun x tx => div_nonneg (hn x tx) hf'.le)
    (fun x tx => (div_le_iff₀ hf').mpr (by rw [mul_comm]; exact hu x tx))) (h:=h) ?_
  simp only [Supply.has,one_mul,decide_eq_true_eq]
  exact ⟨hl,hz,le_rfl⟩

theorem issuedCorner (H : F.Timed cut mode L I w t N'
      (value 215000) (value i.gap) (value (i.stop-215000)) (value 170000) (rat 200 i.lo))
    (hd : d = if mode = 3 then 2 else 3)
    (hR : Roots 8192 100000000 (d+1) rt pt)
    (hX : PayTable L 8192 100000000 (maxClock i m.widths))
    (hi : i.check = true) (hC : cfg.Valid F 100000000 cut)
    (audit : c.ok (config i d) 11360328 rt pt (maxClock i m.widths) = true) :
    Charges c cfg I w t := by
  obtain ⟨hs,hδ,hδs⟩ := span_limits hi
  intro z W h hit
  exact Ribbon.Store.pay (m:=config i d) H hd hs hδ hδs hR hX hC audit hit

theorem StampedCorner.ranges (ok : StampedCorner m g0 i p)
    (hx : PayTable L 8192 100000000 (maxClock i m.widths))
    (hc : OuterSourceCorner L i I u t) (hf : 0 < factor)
    (hn : ∀ x ∈ I, 0 ≤ w x) (hu : ∀ x ∈ I, w x ≤ factor*u x)
    (cap : (∑ x ∈ I,u x) ≤ 1532)
    (made : Charges c cfg I w t) (go : a.goal i m.outer factor c cfg = true) :
    a.ranges.Ready 100000000 215000 i.stop I w t := by
  apply Rows.ready (by decide) go
  intro j hj hg
  dsimp only at hg
  split at hg
  · rename_i big
    intro J sub _ hw
    have ub : (∑ x ∈ J,w x) ≤ factor*1532 := by
      apply le_trans (sum_le_sum fun x tx => hu x (sub tx))
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((sum_le_sum_of_subset_of_nonneg sub (fun x tx _ => hc.nonneg x tx)).trans cap)
        (Nat.cast_nonneg _)
    have lt := rat_lt (by decide : 0 < 100000000) big
    have eq : rat 100000000 (factor*153200000000) = (factor:ℚ)*1532 := by
      norm_num [rat]; ring
    exact (lt.not_ge ((hw.trans ub).trans eq.ge)).elim
  split at hg
  · exact ok.wide hx hc hf hn hu hg
  exact made hg

variable {N : Net Ω (Fin 5)} {pool : Finset (Ideal R)} {r : Ideal R → Dual.Entry} {b : Ideal R → Bool}
variable {z : Ideal R → ℚ}

def FifthCorner (L : Layers (value 11360328)) (i : Bin) (pool : Finset (Ideal R))
    (r : Ideal R → Dual.Entry) (z : Ideal R → ℚ) :=
  mZCorner.Timed (baseProjection.cutoff mZCorner) 3 L pool z
    (fun P => (r P).t) (fun P => (r P).N)
    (value 215000) (value i.gap) (value (i.stop-215000)) (value 170000) (rat 200 i.lo)

theorem StampedCorner.receipt (ok : StampedCorner m g0 i p)
    (s : Selection N G C (14974/1000) L 5135242 (cb0::cornerLane) i j)
    (src : FourSources billCorner N C L i pool r) (reg : Register N C (14974/1000) i pool b r)
    (fifth : FifthCorner L i pool r z) (hz : ∀ P ∈ pool, z P ≤ 2*(r P).H)
    (a : Lot) (ha : a ∈ p.rate.lots) :
    GridBound pool (fun P => row (r P) (z P) a.slot) a := by
  have sv := s.survey
  have hx := expandedCorner sv s.located ok.clock
  have base := corner_limits.bound s.located.row src.B reg.stop
  have capJ := corner_limits.bound s.located.row src.J reg.stop
  have hg : ∀ P ∈ pool, (r P).g ≤ 2 * (r P).H := by
    intro P hp
    have h₀ : 0 ≤ (r P).H := src.B.nonneg P hp
    unfold Dual.Entry.g
    split
    · rename_i h
      by_cases he : P = ⊥
      · rw [(reg.idle P hp he).1] at h
        contradiction
      have hhalf := first_half P _ sv.scale.large (reg.parent P hp he)
      rw [reg.jet P hp he,reg.first P hp he]
      linarith only [hhalf]
    exact mul_nonneg (by norm_num) h₀
  have hh : ∀ P ∈ pool, (r P).h ≤ (r P).H := by
    intro P hp
    unfold Dual.Entry.h
    split
    · exact le_rfl
    exact src.B.nonneg P hp
  have cg : Charges m.g.cards dgCorner pool (fun P => (r P).g) (fun P => (r P).t) :=
    issuedCorner src.jet rfl Ribbon.Store.cubic hx s.located.valid billCorner.gv ok.baseCards
  have ch : Charges m.h.cards dhCorner pool (fun P => (r P).h) (fun P => (r P).t) :=
    issuedCorner src.plane rfl Ribbon.Store.quartic hx s.located.valid billCorner.hv
      (Bool.and_eq_true_iff.mp ok.front).1
  have cz : Charges m.z dZCorner pool z (fun P => (r P).t) :=
    issuedCorner fifth rfl Ribbon.Store.cubic hx s.located.valid okZCorner ok.fifth
  have rg := ok.ranges hx src.B (by decide : 0 < 2) src.jet.nonneg
    (by simpa only [Nat.cast_ofNat] using hg) base cg ok.g
  have rh := ok.ranges hx src.B (by decide : 0 < 1) src.plane.nonneg
    (by simpa only [Nat.cast_one,one_mul] using hh) base ch ok.h
  have rz := ok.ranges hx src.B (by decide : 0 < 2) fifth.nonneg
    (by simpa only [Nat.cast_ofNat] using hz) base cz ok.z
  have rb := ok.ranges hx src.B (by decide : 0 < 1) src.B.nonneg
    (by simp) base (c:=[]) (cfg:=dgCorner) (by intro _ _ _ h; simp [Ribbon.Store.Cards.supports] at h) ok.side
  have rj := ok.ranges hx src.J (by decide : 0 < 1) src.J.nonneg
    (by simp) capJ (c:=[]) (cfg:=dgCorner) (by intro _ _ _ h; simp [Ribbon.Store.Cards.supports] at h) ok.side
  obtain ⟨hs,good⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok.fees a ha)
  have lim : a.slot ≤ 4 := of_decide_eq_true hs
  let u := (m.choose a.slot).ranges
  refine ⟨u.last,fun j => value (u.w j), fun j => value (u.z j),
    value 215000,value i.stop,?_,⟨?_,reg.time,reg.stop⟩,Lot.cost good⟩
  · unfold u
    match he : a.slot with
    | 0 => exact rg
    | 1 => exact rh
    | 2 => exact rb
    | 3 => exact rj
    | 4 => exact rz
    | _+5 => omega
  match he : a.slot with
  | 0 => exact src.jet.nonneg
  | 1 => exact src.plane.nonneg
  | 2 => exact src.B.nonneg
  | 3 => exact src.J.nonneg
  | 4 => exact fifth.nonneg
  | _+5 => omega
end Iris71.Certificate.Corridor.Auction.Peak
end
end
end PackCornerRedeem16

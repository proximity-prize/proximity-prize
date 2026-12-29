import ProximityPrize.SubmissionLower.CornerWindow16
import ProximityPrize.SubmissionLower.RevisedClosing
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

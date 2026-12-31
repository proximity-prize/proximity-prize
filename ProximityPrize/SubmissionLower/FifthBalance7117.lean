import ProximityPrize.SubmissionLower.FifthTrim7117
import ProximityPrize.SubmissionLower.RevisedClosing
import ProximityPrize.SubmissionLower.QuinticScene
import ProximityPrize.SubmissionLower.RevisedPrincipal
set_option linter.all false
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace Iris71.Certificate.Corridor
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open Iris71.Geo Iris71.Geo.DivisorBox
open scoped Classical
local notation "unitC" => Atlas71.Physical.factor

def NarrowWhenAt (tight : Bool) (N : Net Ω (Fin 5)) (C : ℕ) (z : ℚ) : Prop :=
  ∀ {H : R}, Force N (z*unitC C) C H → ¬ Heavy H 4 1 0 (if tight then 5 else 6)

def NarrowWhen (tight : Bool) (N : Net Ω (Fin 5)) (C : ℕ) (j : Bin) : Prop :=
  NarrowWhenAt tight N C (value (j.gap+215100))

end Iris71.Certificate.Corridor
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
variable {tight : Bool}
theorem charge_of_conditional (d : Settlement.Frame) (hp : 0 ≤ d.pay)
    (ss : WindowSurvey N G C E rows) (b : Bounded N (z*unitC C) G C)
    (hf : Force N (z*unitC C) C F)
    (hm : ∀ D : R, D ∣ F → Fixed D → IsUnit D)
    (u : Quartz72.Input r g Γ B₁ V₁ J a w) (hs : Δ ⊆ Γ)
    (hz : ∀ v ∈ Δ, MvPolynomial.aeval (point g w v) F = 0) (loss : ℚ)
    (hl : d.trimFor tight ≤ loss) (hw : NarrowWhenAt tight N C z) :
    (Δ.card:ℚ)/Settlement.scale ≤ d.pay*movingFee F + loss := by
  have ha := fee_conditional d loss hp hl (hw hf)
  have h₁ := ha.bound u hs hf.1 hm (b.moving hf) hz
  apply (div_le_iff₀ (show 0 < Settlement.scale by norm_num [Settlement.scale])).mpr
  linarith only [h₁]

theorem charge_travelling_conditional (d : Settlement.Frame) (hp : 0 ≤ d.pay)
    (ss : WindowSurvey N G C E rows) (b : Bounded N (z*unitC C) G C)
    (u : Quartz72.Input r g Γ B₁ V₁ J a w) (sel : Assignment N C z g w Γ cut)
    (hs : Δ ⊆ Γ) (hc : ∀ v ∈ Δ, cut v ∈ A₀)
    (hr : Iris71.Geo.DivisorBox.Roots A₀ φ) (he : ∀ P ∈ A₀, DivisorBox.Early N (z*unitC C) P)
    (hm : ∀ P ∈ A₀, ¬ Fixed (φ P))
    (loss : ℚ) (hl : d.trimFor tight ≤ loss) (hw : NarrowWhenAt tight N C z) :
    (Δ.card:ℚ)/Settlement.scale ≤ d.pay*movingFee (∏ P ∈ A₀, φ P) + loss := by
  have moving : ∀ D : R, D ∣ ∏ P ∈ A₀, φ P → Fixed D → IsUnit D :=
    Koala29.Bivariate.moving_only A₀ φ (fun P hp => hr.prime P hp) hm
  refine charge_of_conditional d hp ss b (hr.force ?_) moving u hs (sel.product hs hc hr) loss hl hw
  intro P hP
  have hx := hr.span P hP
  have hv := he P hP
  obtain ⟨i,hi,hi'⟩ := moving_deriv b.weights (early_small hv b hx) (hm _ hP)
  exact force_one b.weights.valid hv.1 (hr.prime P hP) hx hv.2.2 ⟨i,hi,hi'.le⟩
theorem divisor_total_conditional (ss : WindowSurvey N G C E rows) (b : Bounded N (z*unitC C) G C)
    (sel : Assignment N C z g w Γ cut) (u : Agreement g w Γ h) (hh : Span72 h)
    (hn : 264940000000000000 = Γ.card) (hu : E ≤ 20)
    (d : Settlement.Frame) (hp : 95/100 ≤ d.pay) (loss : ℚ)
    (hl : d.trimFor tight ≤ loss) (hw : NarrowWhenAt tight N C z) :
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
  have h₂ := charge_travelling_conditional d hpay ss b hc sel ((filter_subset (fun v => ¬ f v) D).trans hs) (fun v hv => mem_filter.mpr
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
theorem cost_bound_conditional (s : Selection N G C ((e:ℚ)/1000) L f ls i j)
    (hs : (mkFrame M e i j).safe limit) (ok : checkList ls M e = true)
    (sel : Assignment N C (gateTime j) g w Γ cut) {h : ℕ}
    (u : Ruling.Tuned.Agreement g w Γ h) (hh : Span72 h)
    (hn : 264940000000000000 = Γ.card) (loss : ℚ)
    (hl : (mkFrame M e i j).trimFor tight ≤ loss)
    (hw : NarrowWhen tight N C j) :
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
  have hz := divisor_total_conditional s.survey s.bounded sel u hh hn hd.2.1 d hd.2.2.2.2.2.1 loss hl hw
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
theorem Assignment.balanceConditional (sel : Assignment N C (gateTime j) g w₀ Γ cut)
    (s : Selection N G C ((e:ℚ)/1000) L f ls i j)
    (hs : (mkFrame M e i j).safe limit) (ok : checkList ls M e = true)
    (u : Ruling.Tuned.Agreement g w₀ Γ h) (hh : Span72 h) (hn : 264940000000000000 = Γ.card)
    {count price : ℚ} (short : remain price N C i Γ cut count)
    (hp : price ≤ (mkFrame M e i j).fixedCharge) (narrow : NarrowWhen tight N C j) :
    (Γ.card:ℚ)/scale ≤ count + spill Γ cut (e/1000) + (mkFrame M e i j).billFor tight := by
  let d := mkFrame M e i j
  have h₁ := sel.lines s.survey hs u hh
  have h₂ := sel.surfaces s hs ok u hh hn
  have charge := cost_bound_conditional s hs ok sel u hh hn (d.trimFor tight) le_rfl narrow
  have cover := sel.cover i
  change _ ≤ paid d+d.trimFor tight at charge
  rw [div_le_iff₀ Frame.scale_pos] at charge ⊢
  rw [add_mul,add_mul]
  unfold remain at short
  unfold paid at charge
  unfold Frame.billFor
  change _ ≤ (spill Γ cut (e/1000) + d.irregular)*scale at h₂
  have hx : price*scale ≤ d.fixedCharge*scale := mul_le_mul_of_nonneg_right hp Frame.scale_pos.le
  linarith only [charge,short,cover,h₁,h₂,hx]
end Iris71.Certificate.Corridor.Section
end
end

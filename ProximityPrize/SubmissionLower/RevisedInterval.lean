import ProximityPrize.SubmissionLower.RevisedDropped
import ProximityPrize.SubmissionLower.RevisedCash
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M d b₁ : ℕ} {E z b t : ℚ} {rows : Layers (value M)}
variable {g J : Decoders} {w : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R} {P : Ideal R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R
open Settlement

def screen (d : Settlement.Frame) :=
  house*d.slope^2*(1673/10000) ≤
    40000000 * (d.mass-d.gate+1673/10000*(d.gate-d.stop)) * (d.gate-d.stop) ∧ d.surfaces < 11*Settlement.p
instance (d : Settlement.Frame) : Decidable (screen d) := by unfold screen;infer_instance
def checkList (ls : List Bin) (M e : ℕ) :=
  ls.all fun i => ls.all fun j =>
    if i.lo = j.lo ∨ i.hi = j.lo then decide (screen (mkFrame M e i j)) else true
set_option maxRecDepth 36000
set_option maxHeartbeats 4000000
def check (k M e : ℕ) := checkList (lane k) M e
theorem certified0 : check 0 11912438 15959 = true := by decide +kernel
theorem certified1 : check 1 12176043 16374 = true := by decide +kernel
theorem certified2 : check 2 12559854 17555 = true := by decide +kernel
theorem certified3 : check 3 12096628 16095 = true := by decide +kernel
theorem certified4 : check 4 13706000 10751 = true := by decide +kernel
open Atlas71.Physical.Mixed.Numeric (band panel)
theorem certified (h m : ℕ) : check (band h m) (panel h m).mass (panel h m).slope = true := by
  unfold Atlas71.Physical.Mixed.Numeric.band Atlas71.Physical.Mixed.Numeric.panel
  split_ifs
  · exact certified0
  · exact certified1
  · exact certified2
  · exact certified3
  · exact certified4
variable {k e f : ℕ} {i j : Bin} {L : Layers (value M)}
variable {ls : List Bin} {limit : ℕ}
theorem envelope (s : Selection N G C ((e:ℚ)/1000) L f ls i j)
    (hs : (mkFrame M e i j).safe limit) (ok : checkList ls M e = true) :
    (mkFrame M e i j).surfaces < 11*Settlement.p := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp ok i s.located.row) j s.located.chosen
  have he : i.lo = j.lo ∨ i.hi = j.lo := s.located.adjacent.imp (fun h => congrArg Bin.lo h) id
  have hw : screen (mkFrame M e i j) := by simpa only [ite_eq_left he,decide_eq_true_eq] using h
  exact hw.2

theorem pay_interval (s : Selection N G C ((e:ℚ)/1000) L f ls i j)
    (hs : (mkFrame M e i j).safe limit) (ok : checkList ls M e = true) :
    Interval (gateTime j) (value i.stop) (value M) ((e:ℚ)/1000) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp ok i s.located.row) j s.located.chosen
  have he : i.lo = j.lo ∨ i.hi = j.lo := s.located.adjacent.imp (fun h => congrArg Bin.lo h) id
  have hw : screen (mkFrame M e i j) := by simpa only [ite_eq_left he,decide_eq_true_eq] using h
  obtain ⟨_,_,h₀,h₁,_⟩ := Frame.ordered hs
  exact ⟨h₁.le,h₀,_,hs.2.2.2.2.1,Frame.mass_upper hs,hw.1⟩

def jobs (N : Net Ω (Fin 5)) (C : ℕ) (i : Bin) (Γ : Finset K) (cut : K → Ideal R) :=
  lineBill (kids (keepOnly N C i Γ cut) cut) (fun a => closeTime i N C (seating N C i a))

def paid (d : Settlement.Frame) := d.j*d.blend 0+d.reserve*d.blend d.stop

theorem cost_bound (s : Selection N G C ((e:ℚ)/1000) L f ls i j)
    (hs : (mkFrame M e i j).safe limit) (ok : checkList ls M e = true)
    (sel : Assignment N C (gateTime j) g w Γ cut) {h : ℕ}
    (u : Ruling.Tuned.Agreement g w Γ h) (hh : Span72 h)
    (hn : 264940000000000000 = Γ.card) (loss : ℚ)
    (hl : (mkFrame M e i j).trim ≤ loss)
    (hw : TagShadow N C (gateTime j) (304/100) → ceilingFee (mkFrame M e i j) ≤ loss) :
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
  have hz := divisor_total s.survey s.bounded sel u hh hn hd.2.1 d hd.2.2.2.2.2.1 loss hl hw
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
end Iris71.Certificate.Corridor.Section
end
end

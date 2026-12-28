import ProximityPrize.SubmissionLower.RevisedCash
import ProximityPrize.SubmissionLower.RevisedSurplus
import ProximityPrize.SubmissionLower.RevisedDuplex
set_option linter.all false
set_option Elab.async false

section AgMerge_RevisedInterval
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
def check (k M e : ℕ) :=
  (lane k).all fun i => (lane k).all fun j =>
    if i.lo = j.lo ∨ i.hi = j.lo then decide (screen (mkFrame M e i j)) else true
set_option maxRecDepth 36000
set_option maxHeartbeats 4000000
theorem certified0 : check 0 11912438 15959 = true := by decide +kernel
theorem certified1 : check 1 12176043 16374 = true := by decide +kernel
theorem certified2 : check 2 12559854 17484 = true := by decide +kernel
theorem certified3 : check 3 12087628 16095 = true := by decide +kernel
theorem certified4 : check 4 13895017 11070 = true := by decide +kernel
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
theorem envelope (s : Selection N G C ((e:ℚ)/1000) L f (lane k) i j)
    (hs : (mkFrame M e i j).safe (price k i)) (ok : check k M e = true) :
    (mkFrame M e i j).surfaces < 11*Settlement.p := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp ok i s.located.row) j s.located.chosen
  have he : i.lo = j.lo ∨ i.hi = j.lo := s.located.adjacent.imp (fun h => congrArg Bin.lo h) id
  have hw : screen (mkFrame M e i j) := by simpa only [ite_eq_left he,decide_eq_true_eq] using h
  exact hw.2

theorem pay_interval (s : Selection N G C ((e:ℚ)/1000) L f (lane k) i j)
    (hs : (mkFrame M e i j).safe (price k i)) (ok : check k M e = true) :
    Interval (gateTime j) (value i.stop) (value M) ((e:ℚ)/1000) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp ok i s.located.row) j s.located.chosen
  have he : i.lo = j.lo ∨ i.hi = j.lo := s.located.adjacent.imp (fun h => congrArg Bin.lo h) id
  have hw : screen (mkFrame M e i j) := by simpa only [ite_eq_left he,decide_eq_true_eq] using h
  obtain ⟨_,_,h₀,h₁,_⟩ := Frame.ordered hs
  exact ⟨h₁.le,h₀,_,hs.2.2.2.2.1,Frame.mass_upper hs,hw.1⟩

def jobs (N : Net Ω (Fin 5)) (C : ℕ) (i : Bin) (Γ : Finset K) (cut : K → Ideal R) :=
  lineBill (kids (keepOnly N C i Γ cut) cut) (fun a => closeTime i N C (seating N C i a))

def paid (d : Settlement.Frame) := d.j*d.blend 0+d.reserve*d.blend d.stop

theorem cost_bound (s : Selection N G C ((e:ℚ)/1000) L f (lane k) i j)
    (hs : (mkFrame M e i j).safe (price k i)) (ok : check k M e = true)
    (sel : Assignment N C (gateTime j) g w Γ cut) {h : ℕ}
    (u : Ruling.Tuned.Agreement g w Γ h) (hh : Span72 h)
    (hn : 250590000000000000 = Γ.card) (loss : ℚ)
    (hl : (mkFrame M e i j).trim ≤ loss)
    (hw : TagShadow N C (gateTime j) (304/100) → ceilingFee (mkFrame M e i j) ≤ loss) :
    ((pointsOnly Γ cut).card+(drops N C i Γ cut).card+((divisors Γ cut).card:ℚ)+jobs N C i Γ cut)/scale ≤
      paid (mkFrame M e i j)+loss := by
  let d := mkFrame M e i j
  have hd : d.safe (price k i) := hs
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
end AgMerge_RevisedInterval

set_option autoImplicit false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Atlas71.Last
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M d b₁ : ℕ} {E z b t : ℚ} {rows : Layers (value M)}
variable {g : Decoders} {w₀ : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R} {P : Ideal R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R

variable {τ : ℚ} {z₀ : K} {J : Ideal R}
variable {i j : Bin} {k f h e : ℕ} {L : Layers (value M)} {I₀ : Finset (Ideal R)} {box : Ideal R → Finset K}
def supplement (I₀ : Finset (Ideal R)) := I₀.filter includeSide
structure Irregular (N : Net Ω (Fin 5)) (C : ℕ) (j : Bin) (I₀ : Finset (Ideal R)) : Prop where
  pick : ∀ J ∈ I₀, Pick N C (gateTime j) J
  dimP : ∀ J ∈ I₀, dim J = 2
  non : ∀ J ∈ I₀, ¬ Surface J
namespace Irregular
variable (q₀ : Irregular N C j I₀)
include q₀
theorem left (h : J ∈ supplement I₀) : Side N C j firstProjection J := by
  obtain ⟨h,hs,hv,ht⟩ := mem_filter.mp h
  exact side_left (q₀.pick J h) (q₀.dimP J h) hs ht
theorem right (h : J ∈ supplement I₀) : Side N C j secondProjection J := by
  obtain ⟨h,hs,hv,ht⟩ := mem_filter.mp h
  exact side_right (q₀.pick J h) (q₀.dimP J h) hv ht
theorem late (sd : median < gateTime j) (h : J ∈ I₀) : Late N C (gateTime j) J 2 median := by
  have he := (q₀.pick J h).late sd (q₀.dimP J h).le
  rwa [q₀.dimP J h] at he
theorem toll (s : Selection N G C ((e:ℚ)/1000) L f (Settlement.lane k) i j)
    (hd : (Settlement.mkFrame M e i j).safe (Settlement.price k i)) (ok : check k M e = true)
    (pk : Ruling.Tuned.Agreement g w₀ Γ h) (ht : Span72 h) (hn : 250590000000000000 = Γ.card)
    (hs : ∀ J ∈ I₀, box J ⊆ Γ) (hz : ∀ J ∈ I₀, On g w₀ J (box J)) :
    (∑ J ∈ I₀, ((box J).card:ℚ)) ≤
      ((∑ i' ∈ supplement I₀, sideRent firstProjection ((e:ℚ)/1000) i') +
       (Settlement.mkFrame M e i j).irregular)*Settlement.scale := by
  let D := Settlement.mkFrame M e i j
  have hc := envelope s hd ok
  have hdt : D.safe (Settlement.price k i) := hd
  have h₀ : median = Settlement.mid := by norm_num [median,value,rat,Settlement.mid]
  have h₁ : beginAt = Settlement.start := by norm_num [beginAt,value,rat,Settlement.start]
  have h₂ : firstProjection.β = Settlement.B := by norm_num [firstProjection,Projection.β,Settlement.B]
  have h₃ : secondProjection.β = Settlement.A := by norm_num [secondProjection,Projection.β,Settlement.A]
  have h₄ : median < value i.stop := lt_of_eq_of_lt h₀ hd.2.2.1
  have h₅ : median < gateTime j := h₄.trans (Settlement.Frame.ordered hd).2.2.1
  have hx : (∑ i ∈ supplement I₀,edgeCost S i 1) ≤ D.left := by
    have hu := side_total (A₀:=supplement I₀) (p₁:=firstProjection) s h₄ (Or.inl rfl)
      s.survey.left (fun _ h => q₀.left h)
    rw [h₀,h₁,h₂,←mul_assoc,←mul_assoc,←mul_assoc] at hu
    exact hu
  have hy : (∑ i ∈ supplement I₀,edgeCost T i 1) ≤ D.right := by
    have hu := side_total (A₀:=supplement I₀) (p₁:=secondProjection) s h₄ (Or.inr rfl)
      s.survey.right (fun _ h => q₀.right h)
    rw [h₀,h₁,h₃,←mul_assoc,←mul_assoc,←mul_assoc] at hu
    exact hu
  have he : (∑ J ∈ I₀,area5 J 2) ≤ D.surfaces :=
    surface_limit s.survey hd (Settlement.Frame.mass_upper hd) (fun _ h => q₀.late h₅ h)
  obtain ⟨_,_,_,_,_,_,hl,hr,_⟩ := hdt
  have hs' (J) (hJ : J ∈ I₀) (hi : includeSide J) : J ∈ supplement I₀ := mem_filter.mpr ⟨hJ,hi⟩
  have hh : (∑ J ∈ I₀, ((box J).card:ℚ)) ≤ ∑ J ∈ I₀, budgetSide D J := by
    apply sum_le_sum
    intro a ha
    apply surplus (q₀.pick a ha).prime (q₀.dimP a ha) pk ht hn (hs a ha) (hz a ha) (q₀.non a ha)
      ((single_le_sum (f:=fun J => area5 J 2) (fun _ _ => area5_nn ..) ha).trans he) hc
    · exact fun h => (single_le_sum (f:=fun J => edgeCost S J 1)
        (fun _ hj => edge_nn S_good (q₀.left hj).size) (hs' a ha h)).trans (hx.trans hl)
    exact fun h => (single_le_sum (f:=fun J => edgeCost T J 1)
        (fun _ hj => edge_nn T_good (q₀.right hj).size) (hs' a ha h)).trans (hy.trans hr)
  have hy' := mul_le_mul_of_nonneg_left he (show 0 ≤ D.rate from
    (show (0:ℚ) ≤ 14175 by norm_num).trans (le_max_left ..))
  let coeff := (Settlement.mid-Settlement.start)*Settlement.scale/(4*Settlement.B*Settlement.V*D.slope^2)
  have hpay : (∑ a ∈ supplement I₀, sideRent firstProjection D.slope a)*Settlement.scale =
      coeff * ∑ a ∈ supplement I₀, edgeCost S a 1 := by
    simp only [sideRent,sideCost,←mul_sum,←sum_div,h₀,h₁,h₂]
    change (Settlement.mid-Settlement.start)*((∑ a ∈ supplement I₀,edgeCost S a 1)/
      (4*Settlement.B*Settlement.V*D.slope^2))*Settlement.scale = _
    unfold coeff;ring
  have hnon : 0 ≤ ∑ a ∈ supplement I₀, edgeCost S a 1 :=
    sum_nonneg fun a ha => edge_nn S_good (q₀.left ha).size
  have hex : (14860000000-coeff)*(∑ a ∈ supplement I₀, edgeCost S a 1) ≤ D.extra :=
    mul_le_mul (le_max_right ..) hx hnon (le_max_left ..)
  simp only [budgetSide,sum_add_distrib,←sum_filter,bothFees,←mul_sum] at hh
  change _ ≤ ((∑ a ∈ supplement I₀, sideRent firstProjection D.slope a)+D.irregular)*Settlement.scale
  rw [add_mul,hpay,Settlement.Frame.irregular,div_mul_cancel₀ _ Settlement.Frame.scale_pos.ne']
  unfold supplement at *
  linarith only [hh,hy',hex,hy]
end Irregular

def spill (Γ : Finset K) (cut : K → Ideal R) (E : ℚ) :=
  ∑ a ∈ supplement ((failsSurface Γ cut).image cut), sideRent firstProjection E a

theorem Assignment.irregular (sel : Assignment N C (gateTime j) g w₀ Γ cut) :
    Irregular N C j ((failsSurface Γ cut).image cut) := by
  have hh (P) (hP : P ∈ (failsSurface Γ cut).image cut) :
      Pick N C (gateTime j) P ∧ dim P = 2 ∧ ¬Surface P := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hP
    obtain ⟨hz,hd,hb⟩ := mem_filter.mp hz
    exact ⟨sel.has z hz,hd,hb⟩
  exact ⟨fun i h => (hh i h).1,fun i h => (hh i h).2.1,fun i h => (hh i h).2.2⟩

theorem Assignment.surfaces (sel : Assignment N C (gateTime j) g w₀ Γ cut)
    (s : Selection N G C ((e:ℚ)/1000) L f (Settlement.lane k) i j)
    (hd : (Settlement.mkFrame M e i j).safe (Settlement.price k i)) (ok : check k M e = true)
    (pk : Ruling.Tuned.Agreement g w₀ Γ h) (ht : Span72 h) (hn : 250590000000000000 = Γ.card) :
    ((failsSurface Γ cut).card:ℚ) ≤
      (spill Γ cut (e/1000) + (Settlement.mkFrame M e i j).irregular)*Settlement.scale := by
  let B₀ := failsSurface Γ cut
  have hs : B₀ ⊆ Γ := Finset.filter_subset ..
  rw [←fiber_sum (I₀:=B₀.image cut) B₀ cut (fun i hi => mem_image_of_mem _ hi)]
  exact sel.irregular.toll s hd ok pk ht hn (fun _ _ _ hz => hs (fiber_mem.mp hz).1)
    (fun _ _ => sel.fiber_on hs)

theorem Regular.net_credit (reg : Regular N C i j g w₀ Γ Δ cut)
    (s : Selection N G C E L f (Settlement.lane k) i j) :
    0 ≤ spill Γ cut E ∧ reg.children.due firstProjection E + spill Γ cut E < rat 200 i.hi := by
  have h := reg.toAssignment.irregular
  exact ⟨sum_nonneg (fun _ hx => (h.left hx).rent_nn s.survey.scale.large),
    reg.joined s (fun _ hx => h.left hx) (fun a hx => h.non a (mem_filter.mp hx).1)⟩
end Iris71.Certificate.Corridor.Section
end
end

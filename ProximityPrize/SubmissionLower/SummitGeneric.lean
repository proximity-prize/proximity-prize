import ProximityPrize.SubmissionLower.RevisedBases
set_option Elab.async false
set_option linter.all false
section UnitRevisedInterval
set_option autoImplicit false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
variable {ls : List Iris71.Certificate.Corridor.Bin} {limit : ℕ}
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

def checkList (ls : List Bin) (M e : ℕ) :=
  ls.all fun i => ls.all fun j =>
    if i.lo = j.lo ∨ i.hi = j.lo then decide (screen (mkFrame M e i j)) else true
set_option maxRecDepth 36000
set_option maxHeartbeats 4000000
variable {k e f : ℕ} {i j : Bin} {L : Layers (value M)}
theorem envelopePeak (s : Selection N G C ((e:ℚ)/1000) L f ls i j)
    (hs : (mkFrame M e i j).safe limit) (ok : checkList ls M e = true) :
    (mkFrame M e i j).surfaces < 11*Settlement.p := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp ok i s.located.row) j s.located.chosen
  have he : i.lo = j.lo ∨ i.hi = j.lo := s.located.adjacent.imp (fun h => congrArg Bin.lo h) id
  have hw : screen (mkFrame M e i j) := by simpa only [ite_eq_left he,decide_eq_true_eq] using h
  exact hw.2

theorem pay_intervalPeak (s : Selection N G C ((e:ℚ)/1000) L f ls i j)
    (hs : (mkFrame M e i j).safe limit) (ok : checkList ls M e = true) :
    Interval (gateTime j) (value i.stop) (value M) ((e:ℚ)/1000) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp ok i s.located.row) j s.located.chosen
  have he : i.lo = j.lo ∨ i.hi = j.lo := s.located.adjacent.imp (fun h => congrArg Bin.lo h) id
  have hw : screen (mkFrame M e i j) := by simpa only [ite_eq_left he,decide_eq_true_eq] using h
  obtain ⟨_,_,h₀,h₁,_⟩ := Frame.ordered hs
  exact ⟨h₁.le,h₀,_,hs.2.2.2.2.1,Frame.mass_upper hs,hw.1⟩

theorem cost_boundPeak (s : Selection N G C ((e:ℚ)/1000) L f ls i j)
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
  have hwin := pay_intervalPeak s hs ok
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
end UnitRevisedInterval
section UnitRevisedDuplex
set_option autoImplicit false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
variable {ls : List Iris71.Certificate.Corridor.Bin} {limit : ℕ}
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
variable {i j : Bin} {k f : ℕ} {p₁ : Projection} {L : Layers (value M)}
local instance : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective

theorem clock_controlPeak (s : Selection N G C E L f ls i j)
    (hp : p₁ = firstProjection ∨ p₁ = secondProjection)
    (hF : Focus N p₁.π fourSlots (rest p₁.o Atlas71.Physical.Revised.limits) (unitC C) 4 L)
    (I₀ : Finset (Ideal R)) (u ℓ : Ideal R → ℚ)
    (hn : ∀ a ∈ I₀, Pick N C (gateTime j) a ∧ independent p₁.e a ∧ rankKid a ≤ 1)
    (hq : ∀ a ∈ I₀, ∀ t : ℚ, Site N p₁.π p₁.D (unitC C) p₁.W 4 (p₁.image a)
      (baseTime beginAt (value 170000) (rankKid a)) (u a) (rankKid a) (childFloor t beginAt (value j.gap) (ℓ a)))
    (hh : ∀ a ∈ I₀, 0 ≤ ℓ a ∧ ℓ a ≤ value (i.stop-215000)) :
    (∑ a ∈ I₀, share (value 170000) (rankKid a) (ℓ a) (u a)) < rat 200 i.hi := by
  obtain ⟨hg,hc,h₁,h₂⟩ := clock_range s.located.valid'
  have hmon : value (i.stop-215000) ≤ value (j.stop-215000) :=
    Dual.val_le.mpr (Nat.sub_le_sub_right s.located.stop _)
  have hw : p₁.AtClock N C L beginAt (value j.gap) (value (j.stop-215000)) (value 170000)
      (∑ a ∈ I₀, share (value 170000) (rankKid a) (ℓ a) (u a)) := by
    intro i₀ hi hR j₀ d hj he hd hu
    refine hF.clock.child_layer_clock (L:=p₁.image) (U:=I₀) (q:=u) (k:=rankKid) (ℓ:=ℓ)
      hj hd he hu hg hc (h₁.trans h₂) (Dual.val_nn _)
      (fun a ha b hb h => (hn a ha).1.antichain (hn b hb).1
        (p₁.compare (hn a ha).1.prime (hn a ha).2.1 (hn b hb).1.prime (hn b hb).2.1 h))
      ?_ (fun a ha => (hn a ha).2.2) (fun a ha => (hh a ha).1) (fun a ha => (hh a ha).2.trans hmon)
    intro a ha
    rw [hd.volume]
    exact hq a ha _
  by_contra! hu
  apply s.located.upper
  have hw' := hw.weaken hg hc hu
  rcases hp with rfl|rfl
  · exact Or.inl hw'
  exact Or.inr hw'

theorem side_receiptPeak (s : Selection N G C E L f ls i j)
    (ht : median < value i.stop) (hp : p₁ = firstProjection ∨ p₁ = secondProjection)
    (hF : Focus N p₁.π fourSlots (rest p₁.o Atlas71.Physical.Revised.limits) (unitC C) 4 L)
    (hs : ∀ a ∈ A₀, Side N C j p₁ a) :
    (∑ a ∈ A₀, sideRent p₁ E a) < rat 200 i.hi := by
  have he (a) (ha : a ∈ A₀) : rankKid a = 1 := by rw [rankKid,(hs a ha).size]
  have hc := clock_controlPeak s hp hF A₀ (sideCost p₁ E) (fun _ => median-beginAt)
    (fun a ha => ⟨(hs a ha).pick,(hs a ha).free,(he a ha).le⟩)
    (fun a ha t => by rw [he a ha]; exact (hs a ha).site s.survey.weights s.survey.scale t)
    (fun _ _ => ⟨sub_nonneg.mpr begin_lt.le,span_stop ht⟩)
  apply lt_of_eq_of_lt _ hc
  apply sum_congr rfl
  intro a ha
  rw [he a ha]
  rfl

theorem side_totalPeak (s : Selection N G C E L f ls i j)
    (ht : median < value i.stop) (hp : p₁ = firstProjection ∨ p₁ = secondProjection)
    (hF : Focus N p₁.π fourSlots (rest p₁.o Atlas71.Physical.Revised.limits) (unitC C) 4 L)
    (hs : ∀ a ∈ A₀, Side N C j p₁ a) :
    (∑ a ∈ A₀, edgeCost p₁.u a 1) ≤ rat 200 i.hi*(4*p₁.β*Dual.V*E^2)/(median-beginAt) := by
  have hh := (side_receiptPeak s ht hp hF hs).le
  simp only [sideRent,sideCost,←mul_sum,←sum_div,←mul_div_assoc] at hh
  have hu := (div_le_iff₀ (mul_pos (mul_pos (mul_pos (by norm_num) p₁.β_pos) Dual.V_pos)
    (pow_pos s.survey.scale.large _))).mp hh
  rw [mul_comm] at hu
  exact (le_div_iff₀ (sub_pos.mpr begin_lt)).mpr hu

theorem Regular.joinedPeak (reg : Regular N C i j g w₀ Γ Δ cut) (s : Selection N G C E L f ls i j)
    (hs : ∀ a ∈ A₀, Side N C j firstProjection a) (hn : ∀ a ∈ A₀, ¬ Surface a) :
    reg.children.due firstProjection E + (∑ a ∈ A₀, sideRent firstProjection E a) < rat 200 i.hi := by
  let J₀ := kids Δ cut
  let R₀ := J₀ ∪ A₀
  let ℓ (a : Ideal R) := if a ∈ A₀ then median-beginAt else reg.children.hours a
  let y (a : Ideal R) := if a ∈ A₀ then sideCost firstProjection E a else firstProjection.cost E a (rankKid a)
  have he (a) (ha : a ∈ A₀) : rankKid a = 1 := by rw [rankKid,(hs a ha).size]
  have hdis : Disjoint J₀ A₀ := by
    apply Finset.disjoint_left.mpr
    intro a ha hx
    have h := (reg.kid ha).2.2.2
    rw [he a hx] at h
    exact hn a hx ((h.resolve_left (by omega)).2)
  have hq (a) (ha : a ∈ R₀) : Pick N C (gateTime j) a ∧ independent firstProjection.e a ∧ rankKid a ≤ 1 := by
    rcases mem_union.mp ha with h|h
    · have hh := (reg.kid h).2.2.2
      exact ⟨(reg.kid h).1,firstProjection.child_ind hh,hh.small⟩
    exact ⟨(hs a h).pick,(hs a h).free,(he a h).le⟩
  have hℓ (a) (ha : a ∈ R₀) : 0 ≤ ℓ a ∧ ℓ a ≤ value (i.stop-215000) := by
    unfold ℓ
    split <;> rename_i h
    · exact ⟨sub_nonneg.mpr begin_lt.le,span_stop reg.time⟩
    have ht := (mem_union.mp ha).resolve_right h
    exact ⟨reg.children.nonneg a ht,reg.children.stop a ht⟩
  have hh := clock_controlPeak s (p₁:=firstProjection) (Or.inl rfl) s.survey.left R₀ y ℓ hq (by
    intro a ha t
    by_cases h : a ∈ A₀
    · simp only [ℓ,y,if_pos h,he a h]
      exact (hs a h).site s.survey.weights s.survey.scale t
    simp only [ℓ,y,if_neg h]
    have ht := (mem_union.mp ha).resolve_right h
    exact firstProjection.site_child s.survey.weights s.survey.scale (reg.kid ht).2.2.2
      (reg.children.later a ht) t) hℓ
  apply lt_of_eq_of_lt _ hh
  rw [show R₀ = J₀ ∪ A₀ from rfl,sum_union hdis]
  congr 1
  · unfold Auction.Children.due
    apply sum_congr (show reg.children.nodes = J₀ from rfl)
    intro a ha
    have hn := Finset.disjoint_left.mp hdis ha
    simp only [ℓ,y,if_neg hn]
    rfl
  apply sum_congr rfl
  intro a ha
  simp only [ℓ,y,if_pos ha,he a ha]
  rfl
end Iris71.Certificate.Corridor.Section
end
end
end UnitRevisedDuplex
section UnitRevisedToll
set_option autoImplicit false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
variable {ls : List Iris71.Certificate.Corridor.Bin} {limit : ℕ}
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
namespace Irregular
variable (q₀ : Irregular N C j I₀)
include q₀
theorem tollPeak (s : Selection N G C ((e:ℚ)/1000) L f ls i j)
    (hd : (Settlement.mkFrame M e i j).safe limit) (ok : checkList ls M e = true)
    (pk : Ruling.Tuned.Agreement g w₀ Γ h) (ht : Span72 h) (hn : 264940000000000000 = Γ.card)
    (hs : ∀ J ∈ I₀, box J ⊆ Γ) (hz : ∀ J ∈ I₀, On g w₀ J (box J)) :
    (∑ J ∈ I₀, ((box J).card:ℚ)) ≤
      ((∑ i' ∈ supplement I₀, sideRent firstProjection ((e:ℚ)/1000) i') +
       (Settlement.mkFrame M e i j).irregular)*Settlement.scale := by
  let D := Settlement.mkFrame M e i j
  have hc := envelopePeak s hd ok
  have hdt : D.safe limit := hd
  have h₀ : median = Settlement.mid := by norm_num [median,value,rat,Settlement.mid]
  have h₁ : beginAt = Settlement.start := by norm_num [beginAt,value,rat,Settlement.start]
  have h₂ : firstProjection.β = Settlement.B := by norm_num [firstProjection,Projection.β,Settlement.B]
  have h₃ : secondProjection.β = Settlement.A := by norm_num [secondProjection,Projection.β,Settlement.A]
  have h₄ : median < value i.stop := lt_of_eq_of_lt h₀ hd.2.2.1
  have h₅ : median < gateTime j := h₄.trans (Settlement.Frame.ordered hd).2.2.1
  have hx : (∑ i ∈ supplement I₀,edgeCost S i 1) ≤ D.left := by
    have hu := side_totalPeak (A₀:=supplement I₀) (p₁:=firstProjection) s h₄ (Or.inl rfl)
      s.survey.left (fun _ h => q₀.left h)
    rw [h₀,h₁,h₂,←mul_assoc,←mul_assoc,←mul_assoc] at hu
    exact hu
  have hy : (∑ i ∈ supplement I₀,edgeCost T i 1) ≤ D.right := by
    have hu := side_totalPeak (A₀:=supplement I₀) (p₁:=secondProjection) s h₄ (Or.inr rfl)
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
theorem Assignment.surfacesPeak (sel : Assignment N C (gateTime j) g w₀ Γ cut)
    (s : Selection N G C ((e:ℚ)/1000) L f ls i j)
    (hd : (Settlement.mkFrame M e i j).safe limit) (ok : checkList ls M e = true)
    (pk : Ruling.Tuned.Agreement g w₀ Γ h) (ht : Span72 h) (hn : 264940000000000000 = Γ.card) :
    ((failsSurface Γ cut).card:ℚ) ≤
      (spill Γ cut (e/1000) + (Settlement.mkFrame M e i j).irregular)*Settlement.scale := by
  let B₀ := failsSurface Γ cut
  have hs : B₀ ⊆ Γ := Finset.filter_subset ..
  rw [←fiber_sum (I₀:=B₀.image cut) B₀ cut (fun i hi => mem_image_of_mem _ hi)]
  exact sel.irregular.tollPeak s hd ok pk ht hn (fun _ _ _ hz => hs (fiber_mem.mp hz).1)
    (fun _ _ => sel.fiber_on hs)

theorem Regular.net_creditPeak (reg : Regular N C i j g w₀ Γ Δ cut)
    (s : Selection N G C E L f ls i j) :
    0 ≤ spill Γ cut E ∧ reg.children.due firstProjection E + spill Γ cut E < rat 200 i.hi := by
  have h := reg.toAssignment.irregular
  exact ⟨sum_nonneg (fun _ hx => (h.left hx).rent_nn s.survey.scale.large),
    reg.joinedPeak s (fun _ hx => h.left hx) (fun a hx => h.non a (mem_filter.mp hx).1)⟩
end Iris71.Certificate.Corridor.Section
end
end
end UnitRevisedToll
section UnitRevisedClosing
set_option autoImplicit false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
variable {ls : List Iris71.Certificate.Corridor.Bin} {limit : ℕ}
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
open Settlement Auction
variable {i j : Bin} {h e f k : ℕ} {L : Layers (value M)}
theorem Assignment.balancePeak (sel : Assignment N C (gateTime j) g w₀ Γ cut)
    (s : Selection N G C ((e:ℚ)/1000) L f ls i j)
    (hs : (mkFrame M e i j).safe limit) (ok : checkList ls M e = true)
    (u : Ruling.Tuned.Agreement g w₀ Γ h) (hh : Span72 h) (hn : 264940000000000000 = Γ.card)
    {count : ℚ} (short : remain N C i Γ cut count) :
    (Γ.card:ℚ)/scale ≤ count + spill Γ cut (e/1000) + (mkFrame M e i j).bill ∨
      (TagShadow N C (gateTime j) (304/100) ∧
        (Γ.card:ℚ)/scale ≤ count + spill Γ cut (e/1000) + Auction.wide (mkFrame M e i j)) := by
  let d := mkFrame M e i j
  have h₁ := sel.lines s.survey hs u hh
  have h₂ := sel.surfacesPeak s hs ok u hh hn
  have summary (r : ℚ) (hr : d.trim ≤ r) (ht : TagShadow N C (gateTime j) (304/100) → ceilingFee d ≤ r) :
      (Γ.card:ℚ)/scale ≤ count + spill Γ cut (e/1000) + (d.bill - d.trim + r) := by
    have charge := cost_boundPeak s hs ok sel u hh hn r hr ht
    have cover := sel.cover i
    change _ ≤ paid d+r at charge
    rw [div_le_iff₀ Frame.scale_pos] at charge ⊢
    rw [add_mul,add_mul]
    unfold remain at short
    unfold paid at charge
    unfold Frame.bill
    change _ ≤ (spill Γ cut (e/1000) + d.irregular)*scale at h₂
    linarith only [charge,short,cover,h₁,h₂]
  by_cases h₀ : TagShadow N C (gateTime j) (304/100)
  · exact Or.inr ⟨h₀,summary _ (le_max_left _ _) (fun _ => le_rfl)⟩
  have hl := summary d.trim le_rfl (fun ht => (h₀ ht).elim)
  rw [sub_add_cancel] at hl
  exact Or.inl hl
end Iris71.Certificate.Corridor.Section
end
end
end UnitRevisedClosing

section UnitRevisedNarrow
set_option autoImplicit false
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
variable {ls : List Iris71.Certificate.Corridor.Bin} {limit : ℕ}
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.DivisorBox Iris71.Geo.Ruling.Tuned
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M d b₁ : ℕ} {E z b t : ℚ} {rows : Layers (value M)}
variable {g J : Decoders} {w w₀ : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R} {P : Ideal R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R
open Settlement Auction

theorem charge_of_narrow (d : Settlement.Frame) (hp : 0 ≤ d.pay)
    (b : Bounded N (z*unitC C) G C)
    (hnarrow : ∀ {F : R}, Force N (z*unitC C) C F → ¬ Heavy F 4 1 0 6)
    (hf : Force N (z*unitC C) C F)
    (hm : ∀ D : R, D ∣ F → Fixed D → IsUnit D)
    (u : Quartz72.Input r g Γ B₁ V₁ J a w) (hs : Δ ⊆ Γ)
    (hz : ∀ v ∈ Δ, MvPolynomial.aeval (point g w v) F = 0) :
    (Δ.card:ℚ)/Settlement.scale ≤ d.pay*movingFee F + d.trim := by
  have ha : Available F (d.pay*Settlement.scale) (d.trim*Settlement.scale) := by
    refine fee_valid d d.trim hp le_rfl ?_
    intro hx hy h₆
    exact (hnarrow hf ⟨hx, hy, Nat.zero_le _, h₆⟩).elim
  have h₁ := ha.bound u hs hf.1 hm (b.moving hf) hz
  apply (div_le_iff₀ (show 0 < Settlement.scale by norm_num [Settlement.scale])).mpr
  linarith only [h₁]

theorem charge_travelling_narrow (d : Settlement.Frame) (hp : 0 ≤ d.pay)
    (b : Bounded N (z*unitC C) G C)
    (hnarrow : ∀ {F : R}, Force N (z*unitC C) C F → ¬ Heavy F 4 1 0 6)
    (u : Quartz72.Input r g Γ B₁ V₁ J a w) (sel : Assignment N C z g w Γ cut)
    (hs : Δ ⊆ Γ) (hc : ∀ v ∈ Δ, cut v ∈ A₀)
    (hr : Iris71.Geo.DivisorBox.Roots A₀ φ) (he : ∀ P ∈ A₀, DivisorBox.Early N (z*unitC C) P)
    (hm : ∀ P ∈ A₀, ¬ Fixed (φ P)) :
    (Δ.card:ℚ)/Settlement.scale ≤ d.pay*movingFee (∏ P ∈ A₀, φ P) + d.trim := by
  have moving : ∀ D : R, D ∣ ∏ P ∈ A₀, φ P → Fixed D → IsUnit D :=
    Koala29.Bivariate.moving_only A₀ φ (fun P hp => hr.prime P hp) hm
  refine charge_of_narrow d hp b hnarrow (hr.force ?_) moving u hs (sel.product hs hc hr)
  intro P hP
  have hx := hr.span P hP
  have hv := he P hP
  obtain ⟨i,hi,hi'⟩ := moving_deriv b.weights (early_small hv b hx) (hm _ hP)
  exact force_one b.weights.valid hv.1 (hr.prime P hP) hx hv.2.2 ⟨i,hi,hi'.le⟩

theorem divisor_total_narrow (ss : WindowSurvey N G C E rows) (b : Bounded N (z*unitC C) G C)
    (hnarrow : ∀ {F : R}, Force N (z*unitC C) C F → ¬ Heavy F 4 1 0 6)
    (sel : Assignment N C z g w Γ cut) {h : ℕ} (u : Agreement g w Γ h) (hh : Span72 h)
    (hn : 264940000000000000 = Γ.card) (hu : E ≤ 20)
    (d : Settlement.Frame) (hp : 95/100 ≤ d.pay) :
    ((divisors Γ cut).card:ℚ)/Settlement.scale ≤ d.pay*loadFour Γ cut E + d.trim := by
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
  have h₂ := charge_travelling_narrow d hpay b hnarrow hc sel ((filter_subset (fun v => ¬ f v) D).trans hs)
    (fun v hv => mem_filter.mpr ⟨mem_image_of_mem cut (mem_filter.mp hv).1,(mem_filter.mp hv).2⟩)
    (hφ.sub hs₂) (fun _ h => he _ (hs₂ h)) (fun _ h => (mem_filter.mp h).2)
  have hb := fee_budget (hφ.sub hs₂) (fun _ h => he _ (hs₂ h)) b ss.scale.large hu
    1 (by norm_num) le_rfl (fun _ _ h => (mem_filter.mp h).2)
  rw [one_mul] at hb
  have ht := add_le_add h₁ (h₂.trans (add_le_add (mul_le_mul_of_nonneg_left hb hpay) (le_refl d.trim)))
  rw [←add_div,←Nat.cast_add,card_filter_add_card_filter_not,←add_assoc,←mul_add] at ht
  have hw : (∑ P ∈ A₁, divWeight E P)+(∑ P ∈ A₂, divWeight E P) = loadFour Γ cut E :=
    sum_filter_add_sum_filter_not _ _ _
  rwa [hw] at ht

variable {k e f : ℕ} {i j : Bin} {L : Layers (value M)}

theorem cost_boundPeak_narrow (s : Selection N G C ((e:ℚ)/1000) L f ls i j)
    (hs : (mkFrame M e i j).safe limit) (ok : checkList ls M e = true)
    (hnarrow : ∀ {F : R}, Force N (gateTime j*unitC C) C F → ¬ Heavy F 4 1 0 6)
    (sel : Assignment N C (gateTime j) g w Γ cut) {h : ℕ}
    (u : Ruling.Tuned.Agreement g w Γ h) (hh : Span72 h)
    (hn : 264940000000000000 = Γ.card) :
    ((pointsOnly Γ cut).card+(drops N C i Γ cut).card+((divisors Γ cut).card:ℚ)+jobs N C i Γ cut)/scale ≤
      paid (mkFrame M e i j)+(mkFrame M e i j).trim := by
  let d := mkFrame M e i j
  have hd : d.safe limit := hs
  have hwin := pay_intervalPeak s hs ok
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
  have hz := divisor_total_narrow s.survey s.bounded hnarrow sel u hh hn hd.2.1 d hd.2.2.2.2.2.1
  rw [div_le_iff₀ Frame.scale_pos] at hz ⊢
  change ((pointsOnly Γ cut).card:ℚ)+jobs N C i Γ cut+d.firstPay*scale*loadFour Γ cut d.slope ≤
    d.j*d.blend 0*scale at hx
  change ((drops N C i Γ cut).card:ℚ)+d.secondPay*scale*loadFour Γ cut d.slope ≤
    d.reserve*d.blend d.stop*scale at hy
  change ((divisors Γ cut).card:ℚ) ≤ (d.pay*loadFour Γ cut d.slope+d.trim)*scale at hz
  change _ ≤ (paid d+d.trim)*scale
  unfold paid
  unfold Frame.pay at hz
  linarith only [hx,hy,hz]

theorem Assignment.balancePeak_narrow (sel : Assignment N C (gateTime j) g w₀ Γ cut)
    (s : Selection N G C ((e:ℚ)/1000) L f ls i j)
    (hs : (mkFrame M e i j).safe limit) (ok : checkList ls M e = true)
    (hnarrow : ∀ {F : R}, Force N (gateTime j*unitC C) C F → ¬ Heavy F 4 1 0 6)
    {h : ℕ} (u : Ruling.Tuned.Agreement g w₀ Γ h) (hh : Span72 h) (hn : 264940000000000000 = Γ.card)
    {count : ℚ} (short : remain N C i Γ cut count) :
    (Γ.card:ℚ)/scale ≤ count + spill Γ cut (e/1000) + (mkFrame M e i j).bill := by
  let d := mkFrame M e i j
  have h₁ := sel.lines s.survey hs u hh
  have h₂ := sel.surfacesPeak s hs ok u hh hn
  have charge := cost_boundPeak_narrow s hs ok hnarrow sel u hh hn
  have cover := sel.cover i
  change _ ≤ paid d+d.trim at charge
  rw [div_le_iff₀ Frame.scale_pos] at charge ⊢
  rw [add_mul,add_mul]
  unfold remain at short
  unfold paid at charge
  unfold Frame.bill
  change _ ≤ (spill Γ cut (e/1000) + d.irregular)*scale at h₂
  linarith only [charge,short,cover,h₁,h₂]

end Iris71.Certificate.Corridor.Section
end
end
end UnitRevisedNarrow

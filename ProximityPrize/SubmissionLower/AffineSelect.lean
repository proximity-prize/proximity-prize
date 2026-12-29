import ProximityPrize.SubmissionLower.AffineCard
import ProximityPrize.SubmissionLower.AffineSurface
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option linter.unusedSectionVars false

section
/-! Every interpolated polynomial must exhaust the regular sample budget. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.Affine
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

open Koala73.Protocol
open Layers Census

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}

variable {family : Family} {J : K → Coord → E} {I₀ : Finset K} {ξ : K →+* E}
    {B₁ : Box Coord} {u₀ : E} {b₀ u₁ : ℕ} {r₁ : Rate} {basis : family.Basis}

open Tests
variable {k₀ : Type} [Field k₀] [Algebra (Polynomial k₀) E]
  [IsFractionRing (Polynomial k₀) E] [Infinite E] [CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)


variable {σ : Scheme}
open Plane

structure Path (σ : Scheme) (φ : MvPolynomial Coord E →ₐ[E] Φ) (δ : Derivation ℤ Φ Φ)
    (d₀ : Derivation ℤ E E) (H : MvPolynomial Coord E) (b : ℕ) : Prop where
  follows : Follows φ H d₀ δ
  mult : Plane.Multiplicity φ δ (stride σ)
  rapid : σ.2 = true → ∃ R V, Quick d₀ H R V
    (horizontalFast σ.1.1 σ.1.2.1 σ.1.2.2 b) (verticalFast σ.1.2.1 σ.1.2.2)
  low : 8 ≤ b
  high : b ≤ 17

theorem disc_degree (hh : DoubleCut.topPair H = 2) :
    (middle H^2-pderiv 3 (pderiv 3 H)*rootPart H).degreeOf 2 ≤ 2 := by
  have hw : WeightCap DoubleCut.tag 2 H := Finset.sup_le_iff.mp hh.le
  obtain ⟨ha,hb,hc⟩ := quad_ranges hw (by decide)
  have he : WeightCap DoubleCut.tag 2 (middle H^2-pderiv 3 (pderiv 3 H)*rootPart H) := by
    rw [sq]
    exact (hb.mul hb).sub (ha.mul hc)
  apply degreeOf_le_iff.mpr
  intro ν hν
  have hh := he ν hν
  rw [DoubleCut.tag_eq] at hh
  omega

theorem choice (χ : ℕ) (hχ : χ<30) {r₂ : ℕ} (htop : DoubleCut.topPair H = r₂) (hh : Full family J H b 6 I₀) (g : Concrete k₀ family J)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (hc : H.degreeOf 3=2) (hn : pderiv 3 (pderiv 3 H)≠0)
    (hl : 8 ≤ b) (hu : b ≤ 17)
    (hlow : r₂=2 → (χ=14 ∨ χ=15 ∨ χ=24) → b=12 → WeightCap Bevel.slope 15 H)
    (hlow13 : r₂=2 → χ=24 → b=13 → WeightCap Bevel.slope 16 H) :
    ∃ (q m : Bool) (δ : Derivation ℤ Φ Φ), Path ((χ,r₂,if q=true ∧ r₂=2 then m else false),q) φ δ g.d H b := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  by_cases hm : Plane.Multiplicity φ δ 2
  · exact ⟨false,false,δ,hd,by simpa [stride, Nat.not_le_of_lt hχ] using hm,fun h => by contradiction,hl,hu⟩
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨z,hz,ht,hs⟩ : ∃ z,δ z=0 ∧ Transcendental (base φ 2) z ∧
      Plane.axis φ 2 ∈ IntermediateField.adjoin (base φ 2) {z} := by
    by_contra! h
    exact hm (Plane.double h)
  obtain ⟨D₀,hflow,hhz⟩ := Plane.has_flow hd hsep
  have hw : WeightCap Fin.val 6 H := Finset.sup_le_iff.mp hh.index.le
  by_cases hr : r₂=2
  · rw [hr] at htop ⊢
    by_cases ht₀ : (χ=14 ∨ χ=15 ∨ χ=24) ∧ b=12
    · obtain ⟨R,V,s,t,hq,hw'⟩ := hflow.edge hφ hf hsep hc hn
        (hhz _ hz) ht hs hw hh.degree.le hl hu ht₀.2 (hlow hr ht₀.1 ht₀.2) (disc_degree htop)
      rcases hw' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · refine ⟨true,false,δ,hd,Plane.single φ δ,fun _ => ⟨R,V,?_⟩,hl,hu⟩
        rw [ht₀.2] at hq
        rcases ht₀.1 with hx|hx|hx <;> rw [hx,ht₀.2] <;> exact hq
      refine ⟨true,true,δ,hd,Plane.single φ δ,fun _ => ⟨R,V,?_⟩,hl,hu⟩
      rw [ht₀.2] at hq
      rcases ht₀.1 with hx|hx|hx <;> rw [hx,ht₀.2] <;> exact hq
    by_cases ht13 : χ=24 ∧ b=13
    · obtain ⟨R,V,s,t,hq,hw'⟩ := hflow.edge13 hφ hf hsep hc hn
        (hhz _ hz) ht hs hw hh.degree.le hl hu ht13.2 (hlow13 hr ht13.1 ht13.2) (disc_degree htop)
      rcases hw' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · refine ⟨true,false,δ,hd,Plane.single φ δ,fun _ => ⟨R,V,?_⟩,hl,hu⟩
        rw [ht13.2] at hq
        rw [ht13.1,ht13.2] <;> exact hq
      refine ⟨true,true,δ,hd,Plane.single φ δ,fun _ => ⟨R,V,?_⟩,hl,hu⟩
      rw [ht13.2] at hq
      rw [ht13.1,ht13.2] <;> exact hq
    obtain ⟨R,V,s,t,hq,hw'⟩ := hflow.quick hφ hf hsep hc hn
      (hhz _ hz) ht hs hw hh.degree.le hl hu (disc_degree htop)
    rcases hw' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · refine ⟨true,false,δ,hd,Plane.single φ δ,fun _ => ⟨R,V,?_⟩,hl,hu⟩
      simpa [horizontalFast,verticalFast,ht₀,ht13,max_eq_right (by omega : 3≤3*b-5)] using hq
    refine ⟨true,true,δ,hd,Plane.single φ δ,fun _ => ⟨R,V,?_⟩,hl,hu⟩
    simpa [horizontalFast,verticalFast,ht₀,ht13,max_eq_right (by omega : 3≤2*b-5)] using hq
  by_cases hp3 : r₂=3 ∧ 12≤b
  · obtain ⟨R,V,hq⟩ := hflow.cubic hφ hf hsep hc hn
      (hhz _ hz) ht hs hw hh.degree.le hl hu hp3.2 (htop.trans hp3.1)
    refine ⟨true,false,δ,hd,Plane.single φ δ,fun _ => ⟨R,V,?_⟩,hl,hu⟩
    simpa [horizontalFast,verticalFast,hp3.1,hp3.2,max_eq_right (by omega : 3≤3*b-10)] using hq
  by_cases hp9 : r₂=3 ∧ 9≤b
  · obtain ⟨R,V,hq⟩ := hflow.cubicLow hφ hf hsep hc hn
      (hhz _ hz) ht hs hw hh.degree.le hl hu hp9.2 (htop.trans hp9.1)
    refine ⟨true,false,δ,hd,Plane.single φ δ,fun _ => ⟨R,V,?_⟩,hl,hu⟩
    simpa [horizontalFast,verticalFast,hp9.1,hp9.2,show ¬12≤b by omega,max_eq_right (by omega : 3≤3*b-9)] using hq
  obtain ⟨R,V,hq⟩ := hflow.rapid hφ hf hsep hc hn
    (hhz _ hz) ht hs hw hh.degree.le hl hu
  refine ⟨true,false,δ,hd,Plane.single φ δ,fun _ => ⟨R,V,hq.lower,?_,?_,hq.regular,hq.contact⟩,hl,hu⟩
  · simpa [horizontalFast,hr,hp3,hp9,max_eq_right (by omega : 3≤3*b-5)] using hq.first
  simpa [verticalFast,hr] using hq.second

theorem rapid_rates {χ r₂ : ℕ} {m : Bool} {R V : MvPolynomial Coord E}
    (h : Full family J H b 6 I₀) (g : Concrete k₀ family J)
    (hx : Tile B₁ (horizontalFast χ r₂ m b) (verticalFast r₂ m))
    (ht : 60000000000000000 ≤ I₀.card) (hr : ShortEq k₀ H)
    (he : ∀ z∈I₀,eval (J z) (pderiv 3 H)≠0)
    (he₂ : ∀ z∈I₀,eval (J z) (pderiv 3 (pderiv 3 H))≠0)
    (hq : Quick g.d H R V (horizontalFast χ r₂ m b) (verticalFast r₂ m)) (hl : 8 ≤ b) (hu : b ≤ 17) :
    B₁.Scene H I₀ J (fun _ => 1) (((fastWage (b*horizontalFast χ r₂ m b):ℕ):ℚ)^2/(6:ℚ)^2) (117532/(6:ℚ)) := by
  have hl₀ : 2 ≤ verticalFast r₂ m := by unfold verticalFast;split_ifs <;> omega
  have hs₀ : verticalFast r₂ m ≤ horizontalFast χ r₂ m b := by unfold verticalFast horizontalFast;split_ifs <;> omega
  have hu₀ : horizontalFast χ r₂ m b ≤ 3*b-5 := by unfold horizontalFast;split_ifs <;> omega
  have hm := h.model hx.toRoom
  have h₁ : ∀ z∈I₀,H∈thick (J z) 1 := fun z hz => by
    rw [thick_one,aeval_eq_eval];exact h.vanishes z hz
  have h₂ : 0<∑ _z∈I₀,(1:ℕ) := by simpa using card_pos.mpr h.nonempty
  have hj := g.jets_at h.inside
  have h₂' := hj.rapid_surface g.properties g.rates ht h.prime hr h.vanishes he hx.speed hm.law
    hq hu he₂ hl₀ hs₀ hu₀
    (fastWage_bound _ ((Nat.mul_le_mul hu (show horizontalFast χ r₂ m b≤46 by omega)).trans (by decide)))
  have hw' := fastWage_pos (b*horizontalFast χ r₂ m b)
  refine ⟨h.prime,hx.toStandard,h₁,h₂,h₂',?_,by positivity,by positivity⟩
  have hquick := fun z hz => hq.samples (hj.aligned z hz) (h.vanishes z hz) (he z hz) (he₂ z hz)
  have hc' := (swift g.d R V).onCurve hquick hj.init hj.constant hj.unit hj.char hj.fresh
    hj.inside hj.inj hx.speed.pos (by rw [hx.speed.first];exact hq.first)
      (by rw [hx.speed.second];exact hq.second) hx.speed.horizontal hx.speed.vertical
  have hb := g.rates.bounds
  have hc : RateCap (B₁.chart E) (Ideal.span {H}) I₀ J (fun _ => 1) 1 ((g.rate.c:ℚ)/6) := by
    refine hc'.all g.rates (by omega) (by omega) ?_
    simpa only [Motion.flow,swift,eval_X] using hj.values
  have hn : g.rate.c≤117532 := by omega
  exact hc.mono (by gcongr; exact_mod_cast hn)
theorem fuel_le (hx : floorCash u₁≤fuel σ b u₁) :
    1000000*((fuel σ b u₁:ℚ)+18)+Layers.discard b u₁ ≤ budget σ b u₁ := by
  have h : 720*(1000000*(fuel σ b u₁+18))+Tests.fee b u₁ b u₁≤720*budget σ b u₁ := by
    unfold fuel at *
    unfold floorCash at hx
    split at hx <;> omega
  have h' : 720*(1000000*((fuel σ b u₁:ℚ)+18))+(Tests.fee b u₁ b u₁:ℚ)≤720*(budget σ b u₁:ℚ) := by
    exact_mod_cast h
  rw [fee_eq] at h'
  unfold Layers.discard
  linarith only [h']


theorem clear_price (h : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget σ b u₁<I₀.card) (hx : floorCash u₁≤fuel σ b u₁) :
    1000000*((fuel σ b u₁:ℚ)+18) < (clearSet H J I₀).card ∧
    60000000000000000 ≤ (clearSet H J I₀).card ∧
      (vertical u₁ ≤ 7 ∨ 90000000000000000 ≤ (clearSet H J I₀).card) := by
  have hs := h.singular g.toSetup
  have hc : ((I₀.filter (fun z => eval (J z) (pderiv 3 H)=0)).card:ℚ) +
      (clearSet H J I₀).card = I₀.card := by
    exact_mod_cast card_filter_add_card_filter_not (s:=I₀)
      (fun z => eval (J z) (pderiv 3 H)=0)
  have ht : 1000000*((fuel σ b u₁:ℚ)+18) < (clearSet H J I₀).card := by
    have hv : (budget σ b u₁:ℚ)<I₀.card := by exact_mod_cast hn
    linarith only [hs,hc,fuel_le hx,hv]
  refine ⟨ht,?_⟩
  have h₁ : 1000000*(fuel σ b u₁+18) < (clearSet H J I₀).card := by exact_mod_cast ht
  unfold floorCash at hx
  split at hx
  next he => exact ⟨by omega,Or.inl (by rw [he];decide)⟩
  exact ⟨by omega,Or.inr (by omega)⟩
theorem regular (h : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget σ b u₁<I₀.card) (hx : floorCash u₁≤fuel σ b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (h₆ : u₁=6) (hp₂ : Path σ φ δ g.d H b)
    (he₂ : ∀ z∈I₀,eval (J z) (pderiv 3 (pderiv 3 H))≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom) :
    ∃ (B₁ : Box Coord) (v₀ : K → Scale Φ),Tile B₁ (lengthX σ b u₁) (height σ u₁) ∧
      Setting B₁ H φ b u₁ 6 (clearSet H J I₀) J v₀ ((wage σ b u₁:ℚ)^2) (117532/6) := by
  have hs : clearSet H J I₀⊆I₀ := filter_subset _ _
  have ht := (clear_price h g hn hx).2
  have hh := h.restrict hs (card_pos.mp (by have := ht.1;omega))
  have he : ∀ z∈clearSet H J I₀,eval (J z) (pderiv 3 H)≠0 := fun z hz => (mem_filter.mp hz).2
  obtain ⟨_,_,_,_,hv,hs',_⟩ := bounds hp
  have had : 0<height σ u₁ ∧ height σ u₁<lengthX σ b u₁ := by
    unfold height lengthX
    have := hp₂.low
    unfold verticalFast horizontalFast
    split_ifs <;> omega
  obtain ⟨B,hB⟩ := tile had.1 had.2
  have hT : B.Scene H (clearSet H J I₀) J (fun _ => 1)
      (((wage σ b u₁:ℚ)^2)/(6:ℚ)^2) (117532/(6:ℚ)) := by
    unfold height lengthX at hB
    unfold wage lengthX
    split
    next ht' =>
      obtain ⟨R,V,hq⟩ := hp₂.rapid ht'
      subst u₁
      rw [if_pos ht',if_pos ht'] at hB
      exact rapid_rates (χ:=σ.1.1) hh g hB ht.1 hr he (fun z hz => he₂ z (hs hz)) hq hp₂.low hp₂.high
    next ht' =>
      rw [if_neg ht',if_neg ht'] at hB
      refine tile_rates hh g hp hB (by have := ht.1;omega) ?_ hr he
      have hb := hp₂.high
      rw [h₆]
      norm_num [vertical]
      omega
  obtain ⟨v,hv⟩ := has_setting (A₀:=((wage σ b u₁:ℚ)^2)) (l₀:=6) hφ hf
    (h.model hB.toRoom) (by decide) (by simpa only [Nat.cast_ofNat] using hT) he
  exact ⟨B,v,hB,hv⟩



theorem price_rule (hx : Tile B₁ (lengthX σ b u₁) (height σ u₁)) (a w : ℕ) :
    ticket B₁ 6 b u₁ ((wage σ b u₁:ℚ)^2) a w = cost σ b u₁ a w := by
  unfold ticket Aster71.Layers.charge cost
  rw [hx.x,hx.y]
  unfold Census.mixed
  push_cast
  ring

theorem selectD {z₀ p₀ r₂ : ℕ} (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget σ b u₁<I₀.card) (hx : floorCash u₁≤fuel σ b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (hpath : Path σ φ δ g.d H b)
    (he₂ : ∀ z∈I₀,eval (J z) (pderiv 3 (pderiv 3 H))≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈DoubleCut.roofC φ l a w z₀ p₀ r₂ (n+1))
    (hM : r₂=2 ∨ r₂=3) (hW : DoubleCut.spanIndex r₂ H = 2*r₂) (h₆ : u₁=6)
    (hsmall : b*a<2130706433) (hl : l<18000000)
    (hμ : 0<μ) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : u₁*n<6*stride σ*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((fuel σ b u₁:ℚ)+18) < shared l k μ τ (cost σ b u₁ a w)
      (cost σ b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  have hd := hpath.follows
  obtain ⟨B,v,hB,hSet⟩ := regular hh g hn hx hp hr h₆ hpath he₂ hφ hf
  have hv : Plane.Multiplicity φ δ (stride σ) := hpath.mult
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hu' : 6*n < 6*stride σ*(k+1) := by simpa only [h₆] using hu
  have hguard := Plane.pair_guarded hφ hf hsep hd hb hsmall hv hu' h₀ hroof hM hW
  have hfull : h∈Banner.roof φ l a w (w+1) := by
    refine (Banner.palette_mono le_rfl (Submodule.map_mono ?_)) hroof
    intro F hF
    refine Banner.tail_mem.mpr fun x hx => ?_
    obtain ⟨h1,h2,_,_,_⟩ := DoubleCut.strip_memC.mp (DoubleCut.tail_memC.mp hF x hx)
    refine Banner.strip_mem.mpr ⟨h1,h2,?_⟩
    rw [Banner.tail_eq]
    rw [Contact.ord_eq] at h2
    omega
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.combined hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hfull (hl.trans (by decide)) hμ hk hτ hguard
    hslant
  rw [price_rule hB,price_rule hB] at hsum
  exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum

theorem selectDF {z₀ p₀ r₂ : ℕ} (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget σ b u₁<I₀.card) (hx : floorCash u₁≤fuel σ b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (hpath : Path σ φ δ g.d H b)
    (he₂ : ∀ z∈I₀,eval (J z) (pderiv 3 (pderiv 3 H))≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈DoubleCut.roofC φ l a w z₀ p₀ r₂ (n+1))
    (hM : r₂=2 ∨ r₂=3) (hW : DoubleCut.spanIndex r₂ H = 2*r₂) (h₆ : u₁=6)
    (hsmall : b*a<2130706433) (hl : l<18000000)
    (hμ : 0<μ) (hk₀ : 0<k) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : u₁*n<6*stride σ*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((fuel σ b u₁:ℚ)+18) < sharpened l k μ τ (cost σ b u₁ a w)
      (cost σ b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  have hd := hpath.follows
  obtain ⟨B,v,hB,hSet⟩ := regular hh g hn hx hp hr h₆ hpath he₂ hφ hf
  have hv : Plane.Multiplicity φ δ (stride σ) := hpath.mult
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hu' : 6*n < 6*stride σ*(k+1) := by simpa only [h₆] using hu
  have hguard := Plane.pair_guarded hφ hf hsep hd hb hsmall hv hu' h₀ hroof hM hW
  have hfull : h∈Banner.roof φ l a w (w+1) := by
    refine (Banner.palette_mono le_rfl (Submodule.map_mono ?_)) hroof
    intro F hF
    refine Banner.tail_mem.mpr fun x hx => ?_
    obtain ⟨h1,h2,_,_,_⟩ := DoubleCut.strip_memC.mp (DoubleCut.tail_memC.mp hF x hx)
    refine Banner.strip_mem.mpr ⟨h1,h2,?_⟩
    rw [Banner.tail_eq]
    rw [Contact.ord_eq] at h2
    omega
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.facet hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hfull (hl.trans (by decide)) hμ hk₀ hk hτ hguard
    hslant
  rw [price_rule hB,price_rule hB] at hsum
  exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum

theorem rejectD {z₀ p₀ r₂ : ℕ} (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget σ b u₁<I₀.card) (hp : core b u₁) (hr : ShortEq k₀ H)
    (hpath : Path σ φ δ g.d H b)
    (he₂ : ∀ z∈I₀,eval (J z) (pderiv 3 (pderiv 3 H))≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈DoubleCut.roofC φ l a w z₀ p₀ r₂ (n+1))
    (hW : DoubleCut.spanIndex r₂ H = 2*r₂) (h₆ : u₁=6)
    (page : CardD σ b u₁ a w z₀ p₀ r₂ l e c)
    (hs : Mixed σ b u₁ a w l e u₁ n r)
    (hd : d≤1007) (he : e≤m)
    (ht : ∀z∈clearSet H J I₀,∀ i j : ℕ,47253*j+d*i≤r → hazard u₁*j≤m →
      h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)) :
    False := by
  rcases hs with hs | hs
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    refine (hcost.toll hp page.bound hμ hk).not_gt
      (selectD hh g hn page.floor hp hr hpath he₂ hφ hf ρ h₀ hroof page.rule hW h₆ page.small page.bound
        hμ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47253:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    have hk₀ : 0<k := by exact_mod_cast ho.step
    refine (hcost.toll hp page.bound hμ hk₀ hk).not_gt
      (selectDF hh g hn page.floor hp hr hpath he₂ hφ hf ρ h₀ hroof page.rule hW h₆ page.small page.bound
        hμ hk₀ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47253:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆


theorem choice7 (χ : ℕ) (hχ : χ<30) (hW : Banner.width H=7) (hh : Full family J H b 7 I₀) (g : Concrete k₀ family J)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (hc : H.degreeOf 3=2) (hn : pderiv 3 (pderiv 3 H)≠0)
    (hl : 8 ≤ b) (hu : b ≤ 17)
    : ∃ (q : Bool) (δ : Derivation ℤ Φ Φ), Path ((χ,4,true),q) φ δ g.d H b := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  by_cases hm : Plane.Multiplicity φ δ 2
  · exact ⟨false,δ,hd,by simpa [stride, Nat.not_le_of_lt hχ] using hm,fun h => by contradiction,hl,hu⟩
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨z,hz,ht,hs⟩ : ∃ z,δ z=0 ∧ Transcendental (base φ 2) z ∧
      Plane.axis φ 2 ∈ IntermediateField.adjoin (base φ 2) {z} := by
    by_contra! h
    exact hm (Plane.double h)
  obtain ⟨D₀,hflow,hhz⟩ := Plane.has_flow hd hsep
  have hw : WeightCap Fin.val 7 H := Finset.sup_le_iff.mp hh.index.le
  obtain ⟨R,V,hq⟩ := hflow.rapid7 hφ hf hsep hc hn
    (hhz _ hz) ht hs hw hh.degree.le hW hl hu
  refine ⟨true,δ,hd,Plane.single φ δ,fun _ => ⟨R,V,?_⟩,hl,hu⟩
  simpa [horizontalFast,verticalFast,max_eq_right (by omega : 4≤3*b-5)] using hq

theorem rapid_rates7 {χ r₂ : ℕ} {m : Bool} {R V : MvPolynomial Coord E}
    (h : Full family J H b 7 I₀) (g : Concrete k₀ family J)
    (hx : Tile B₁ (horizontalFast χ r₂ m b) (verticalFast r₂ m))
    (ht : 90000000000000000 ≤ I₀.card) (hr : ShortEq k₀ H)
    (he : ∀ z∈I₀,eval (J z) (pderiv 3 H)≠0)
    (he₂ : ∀ z∈I₀,eval (J z) (pderiv 3 (pderiv 3 H))≠0)
    (hq : Quick g.d H R V (horizontalFast χ r₂ m b) (verticalFast r₂ m)) (hl : 8 ≤ b) (hu : b ≤ 17) :
    B₁.Scene H I₀ J (fun _ => 1) (((fastWage (b*horizontalFast χ r₂ m b):ℕ):ℚ)^2/(6:ℚ)^2) (117532/(6:ℚ)) := by
  have hl₀ : 2 ≤ verticalFast r₂ m := by unfold verticalFast;split_ifs <;> omega
  have hs₀ : verticalFast r₂ m ≤ horizontalFast χ r₂ m b := by unfold verticalFast horizontalFast;split_ifs <;> omega
  have hu₀ : horizontalFast χ r₂ m b ≤ 3*b-5 := by unfold horizontalFast;split_ifs <;> omega
  have hm := h.model hx.toRoom
  have h₁ : ∀ z∈I₀,H∈thick (J z) 1 := fun z hz => by
    rw [thick_one,aeval_eq_eval];exact h.vanishes z hz
  have h₂ : 0<∑ _z∈I₀,(1:ℕ) := by simpa using card_pos.mpr h.nonempty
  have hj := g.jets_at h.inside
  have h₂' := hj.rapid_surface7 g.properties g.rates ht h.prime hr h.vanishes he hx.speed hm.law
    hq hu he₂ hl₀ hs₀ hu₀
    (fastWage_bound _ ((Nat.mul_le_mul hu (show horizontalFast χ r₂ m b≤46 by omega)).trans (by decide)))
  have hw' := fastWage_pos (b*horizontalFast χ r₂ m b)
  refine ⟨h.prime,hx.toStandard,h₁,h₂,h₂',?_,by positivity,by positivity⟩
  have hquick := fun z hz => hq.samples (hj.aligned z hz) (h.vanishes z hz) (he z hz) (he₂ z hz)
  have hc' := (swift g.d R V).onCurve hquick hj.init hj.constant hj.unit hj.char hj.fresh
    hj.inside hj.inj hx.speed.pos (by rw [hx.speed.first];exact hq.first)
      (by rw [hx.speed.second];exact hq.second) hx.speed.horizontal hx.speed.vertical
  have hb := g.rates.bounds
  have hc : RateCap (B₁.chart E) (Ideal.span {H}) I₀ J (fun _ => 1) 1 ((g.rate.c:ℚ)/6) := by
    refine hc'.all g.rates (by omega) (by omega) ?_
    simpa only [Motion.flow,swift,eval_X] using hj.values
  have hn : g.rate.c≤117532 := by omega
  exact hc.mono (by gcongr; exact_mod_cast hn)
theorem regular7 (h : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget σ b u₁<I₀.card) (hx : floorCash u₁≤fuel σ b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (h₇ : u₁=7) (hp₂ : Path σ φ δ g.d H b)
    (he₂ : ∀ z∈I₀,eval (J z) (pderiv 3 (pderiv 3 H))≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom) :
    ∃ (B₁ : Box Coord) (v₀ : K → Scale Φ),Tile B₁ (lengthX σ b u₁) (height σ u₁) ∧
      Setting B₁ H φ b u₁ 6 (clearSet H J I₀) J v₀ ((wage σ b u₁:ℚ)^2) (117532/6) := by
  have hs : clearSet H J I₀⊆I₀ := filter_subset _ _
  have ht := (clear_price h g hn hx).2
  have hh := h.restrict hs (card_pos.mp (by have := ht.1;omega))
  have he : ∀ z∈clearSet H J I₀,eval (J z) (pderiv 3 H)≠0 := fun z hz => (mem_filter.mp hz).2
  obtain ⟨_,_,_,_,hv,hs',_⟩ := bounds hp
  have had : 0<height σ u₁ ∧ height σ u₁<lengthX σ b u₁ := by
    unfold height lengthX
    have := hp₂.low
    unfold verticalFast horizontalFast
    split_ifs <;> omega
  obtain ⟨B,hB⟩ := tile had.1 had.2
  have hT : B.Scene H (clearSet H J I₀) J (fun _ => 1)
      (((wage σ b u₁:ℚ)^2)/(6:ℚ)^2) (117532/(6:ℚ)) := by
    unfold height lengthX at hB
    unfold wage lengthX
    split
    next ht' =>
      obtain ⟨R,V,hq⟩ := hp₂.rapid ht'
      subst u₁
      rw [if_pos ht',if_pos ht'] at hB
      exact rapid_rates7 (χ:=σ.1.1) hh g hB (ht.2.resolve_left (by decide)) hr he (fun z hz => he₂ z (hs hz)) hq hp₂.low hp₂.high
    next ht' =>
      rw [if_neg ht',if_neg ht'] at hB
      refine tile_rates hh g hp hB (by have := ht.1;omega) ?_ hr he
      have hb := hp₂.high
      rw [h₇]
      norm_num [vertical]
      omega
  obtain ⟨v,hv⟩ := has_setting (A₀:=((wage σ b u₁:ℚ)^2)) (l₀:=6) hφ hf
    (h.model hB.toRoom) (by decide) (by simpa only [Nat.cast_ofNat] using hT) he
  exact ⟨B,v,hB,hv⟩



theorem selectSeven (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget σ b u₁<I₀.card) (hx : floorCash u₁≤fuel σ b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (hpath : Path σ φ δ g.d H b)
    (he₂ : ∀ z∈I₀,eval (J z) (pderiv 3 (pderiv 3 H))≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (hW : Banner.width H=u₁) (h₇ : u₁=7)
    (hsmall : b*a<2130706433) (hl : l<18000000)
    (hμ : 0<μ) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : u₁*n<6*stride σ*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((fuel σ b u₁:ℚ)+18) < shared l k μ τ (cost σ b u₁ a w)
      (cost σ b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  have hd := hpath.follows
  obtain ⟨B,v,hB,hSet⟩ := regular7 hh g hn hx hp hr h₇ hpath he₂ hφ hf
  have hv : Plane.Multiplicity φ δ (stride σ) := hpath.mult
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hu₀' : Banner.width H*n < 6*stride σ*(k+1) := by rw [hW];exact hu
  have hguard := Plane.guarded hφ hf hsep hd hb hsmall hv hu₀' h₀ hroof
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.combined hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk hτ hguard
    hslant
  rw [price_rule hB,price_rule hB] at hsum
  exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum

theorem selectSevenF (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget σ b u₁<I₀.card) (hx : floorCash u₁≤fuel σ b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (hpath : Path σ φ δ g.d H b)
    (he₂ : ∀ z∈I₀,eval (J z) (pderiv 3 (pderiv 3 H))≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (hW : Banner.width H=u₁) (h₇ : u₁=7)
    (hsmall : b*a<2130706433) (hl : l<18000000)
    (hμ : 0<μ) (hk₀ : 0<k) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : u₁*n<6*stride σ*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((fuel σ b u₁:ℚ)+18) < sharpened l k μ τ (cost σ b u₁ a w)
      (cost σ b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  have hd := hpath.follows
  obtain ⟨B,v,hB,hSet⟩ := regular7 hh g hn hx hp hr h₇ hpath he₂ hφ hf
  have hv : Plane.Multiplicity φ δ (stride σ) := hpath.mult
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hu₀' : Banner.width H*n < 6*stride σ*(k+1) := by rw [hW];exact hu
  have hguard := Plane.guarded hφ hf hsep hd hb hsmall hv hu₀' h₀ hroof
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.facet hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk₀ hk hτ hguard
    hslant
  rw [price_rule hB,price_rule hB] at hsum
  exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum

end Aster71.Swell.Affine
end
end

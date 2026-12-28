import ProximityPrize.SubmissionLower.Arc037
import ProximityPrize.SubmissionLower.MixedTotal
import ProximityPrize.SubmissionLower.SixGraph
import ProximityPrize.SubmissionLower.Arc177
import ProximityPrize.SubmissionLower.Arc048
import ProximityPrize.SubmissionLower.CroppedInterpolation
import ProximityPrize.SubmissionLower.Slateord5_16
import ProximityPrize.SubmissionLower.BevelSelectD
import ProximityPrize.SubmissionLower.LTieU
import ProximityPrize.SubmissionLower.Slateord8_17
import ProximityPrize.SubmissionLower.AffineQuick
import ProximityPrize.SubmissionLower.Slateord7_14

set_option linter.all false
set_option Elab.async false

section UnitBevelSelectM
set_option autoImplicit false
set_option linter.unusedSectionVars false

section
/-! Every interpolated polynomial must exhaust the regular sample budget. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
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

theorem selectM (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hx : floorCash u₁≤cash b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    {z₀ : ℕ} (permit : LinearPermit b u₁ a w z₀)
    (htop : Clipped.endWeight H ≤ 1) (hm : pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roofLin φ l a w (n+1))
    (hsmall : b*a<2130706433) (hl : l<18000000)
    (hμ : 0<μ) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : Banner.widthLin H*n<2*2*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((cash b u₁:ℚ)+18) < shared l k μ τ (price b u₁ z₀ 0)
      (price b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := linearRegular hh g hn hx hp hr permit.1 htop hφ hf
  have hv : Plane.Multiplicity φ δ 2 := Plane.linear_multiplicity hφ hf hsep hd htop hm
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hguard := Plane.guardLin hφ hf hsep hd hb hsmall hv hu h₀ hroof
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.combined hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ (Plane.bend_full hroof) (hl.trans (by decide)) hμ hk hτ hguard
    hslant
  have hA := linearPrice hp hB permit.2.1
  have hC := linearPrice hp hB permit.2.2
  refine lt_of_lt_of_le (clear_price hh g hn hx).1 (hsum.trans ?_)
  have hτ₀ := lt_of_le_of_lt (Nat.cast_nonneg k) hk
  have hτ₁ := sub_pos.mpr hk
  unfold shared
  gcongr


theorem selectMF (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hx : floorCash u₁≤cash b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    {z₀ : ℕ} (permit : LinearPermit b u₁ a w z₀)
    (htop : Clipped.endWeight H ≤ 1) (hm : pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roofLin φ l a w (n+1))
    (hsmall : b*a<2130706433) (hl : l<18000000)
    (hμ : 0<μ) (hk₀ : 0<k) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : Banner.widthLin H*n<2*2*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((cash b u₁:ℚ)+18) < sharpened l k μ τ (price b u₁ z₀ 0)
      (price b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := linearRegular hh g hn hx hp hr permit.1 htop hφ hf
  have hv : Plane.Multiplicity φ δ 2 := Plane.linear_multiplicity hφ hf hsep hd htop hm
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hguard := Plane.guardLin hφ hf hsep hd hb hsmall hv hu h₀ hroof
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.facet hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ (Plane.bend_full hroof) (hl.trans (by decide)) hμ hk₀ hk hτ hguard
    hslant
  have hA := linearPrice hp hB permit.2.1
  have hC := linearPrice hp hB permit.2.2
  refine lt_of_lt_of_le (clear_price hh g hn hx).1 (hsum.trans ?_)
  have hτ₀ := lt_of_le_of_lt (Nat.cast_nonneg k) hk
  have hτ₁ := sub_pos.mpr hk
  have hW := shiftWidth_pos μ hτ₀ (by exact_mod_cast hk₀ : (0:ℚ)<k)
  unfold sharpened
  gcongr


theorem rejectM (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hp : core b u₁) (hr : ShortEq k₀ H)
    {z₀ : ℕ} (permit : LinearPermit b u₁ a w z₀)
    (htop : Clipped.endWeight H ≤ 1) (hm : pderiv 2 (pderiv 3 H)≠0) (hW : Banner.widthLin H=3)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roofLin φ l a w (n+1))
    (page : Basics b u₁ a w l e)
    (hs : MixedLin b u₁ z₀ 0 l e n r)
    (hd : d≤1007) (he : e≤m)
    (ht : ∀z∈clearSet H J I₀,∀ i j : ℕ,47273*j+d*i≤r → hazard u₁*j≤m →
      h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)) :
    False := by
  obtain ⟨k,y,hu,hy,ho|ho⟩ := hs
  · rw [←hW] at hu
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    refine (hcost.toll hp page.bound hμ hk).not_gt
      (selectM hh g hn page.floor hp hr permit htop hm hφ hf ρ h₀ hroof page.small page.bound
        hμ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47273:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆
  · rw [←hW] at hu
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    have hk₀ : 0<k := by exact_mod_cast ho.step
    refine (hcost.toll hp page.bound hμ hk₀ hk).not_gt
      (selectMF hh g hn page.floor hp hr permit htop hm hφ hf ρ h₀ hroof page.small page.bound
        hμ hk₀ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47273:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆


end Aster71.Swell
end
end
end UnitBevelSelectM

section UnitBevelHalt
section BevelHaltProof
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel

theorem cap₆ (hu : Raw.index H = 6) : endWeight H ≤ 2 := by
  refine Finset.sup_le fun x hx => ?_
  have hh : Contact.ord x ≤ 6 := (show Contact.ord x ≤ Raw.index H from
    Finset.le_sup (f:=Finsupp.weight Fin.val) hx).trans hu.le
  rw [tag_eq]
  rw [ord_eq] at hh
  omega
theorem topPair_cases (hu : Raw.index H = 6) (htop : endWeight H = 2) :
    DoubleCut.topPair H = 2 ∨ DoubleCut.topPair H = 3 := by
  have hlo : 2 ≤ DoubleCut.topPair H := by
    rw [←htop]
    refine Finset.sup_le fun x hx => ?_
    have hj : Finsupp.weight DoubleCut.tag x ≤ DoubleCut.topPair H :=
      Finset.le_sup (f:=Finsupp.weight DoubleCut.tag) hx
    rw [Clipped.tag_eq]
    rw [DoubleCut.tag_eq] at hj
    omega
  have hhi : DoubleCut.topPair H ≤ 3 := by
    refine Finset.sup_le fun x hx => ?_
    have hh : Contact.ord x ≤ 6 := (show Contact.ord x ≤ Raw.index H from
      Finset.le_sup (f:=Finsupp.weight Fin.val) hx).trans hu.le
    rw [DoubleCut.tag_eq]
    rw [ord_eq] at hh
    omega
  omega


def Options (b u : ℕ) : Prop :=
  PlanB b u ∨ u=6 ∧ 2≤b ∧ b≤16 ∧ (Bevel.PlanC b u ∨ PlanD b u 2 ∧ PlanD b u 3) ∧ PlanM b u

theorem Trace.haltB (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (hp : PlanB H.totalDegree (Raw.index H)) : False := by
  let d := 131071+D.natDegree
  have hd : d≤132078 := (Nat.add_le_add_left τ.short 131071).trans (by decide)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178344 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le hd τ.fits).le
  obtain ⟨a,w,l,d₀,c,p,hfund⟩ := hp
  obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := Bevel.choose_funds hfund
    τ.short (altitude_degree d hh.prime.ne_zero) hL H rfl rfl
  have hq := (Banner.width_bound (toE H)).trans hh.full.index.le
  obtain ⟨r,hr,hs⟩ := p.supply _ (full_width hh hu) hq
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateFull hh.toAtom τ.positive
    (Bevel.index_caps H).1 le_rfl (Bevel.index_caps H).2 le_rfl hS hS'
    (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr
  obtain ⟨table⟩ := g.table
  exact rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
    ρ h₀ hroof p.toBasics (hs n hn) τ.short he
    (fun z hz i j h₁ h₂ => τ.further hh hu hμ hφ hallow hy hz h₁ h₂)


theorem Trace.haltC (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (hu₆ : Raw.index H = 6) (htop : Clipped.endWeight H = 2)
    (hp : Bevel.PlanC H.totalDegree (Raw.index H)) : False := by
  let d := 131071+D.natDegree
  have hd : d≤132078 := (Nat.add_le_add_left τ.short 131071).trans (by decide)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178344 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le hd τ.fits).le
  obtain ⟨a,w,z₀,l,d₀,c,p,hfund⟩ := hp
  obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := Bevel.choose_funds hfund
    τ.short (altitude_degree d hh.prime.ne_zero) hL H rfl rfl
  obtain ⟨r,hr,hs⟩ := p.supply
  have hq : Banner.width (toE H)=Raw.index H := (top_width htop hu₆).trans hu₆.symm
  have hr' : ∑ t ∈ range (w+1), Clipped.incrementC a w z₀ H.totalDegree (Raw.index H) (Banner.width (toE H)) t*r t ≤ c := by
    rw [hq];exact hr
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateCrop hh.toAtom τ.positive htop (Bevel.index_caps H).2 le_rfl hS hS'
    (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr'
  obtain ⟨table⟩ := g.table
  exact rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
    ρ h₀ hroof p.toBasics (by rw [hq]; exact hs n hn) τ.short he
    (fun z hz i j h₁ h₂ => τ.further hh hu hμ hφ hallow hy hz h₁ h₂)


theorem Trace.haltD {r₂ : ℕ} (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (hu₆ : Raw.index H = 6) (htop : Clipped.endWeight H = 2)
    (hpair : DoubleCut.topPair H=r₂) (hp : PlanD H.totalDegree (Raw.index H) r₂) : False := by
  let d := 131071+D.natDegree
  have hd : d≤132078 := (Nat.add_le_add_left τ.short 131071).trans (by decide)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178344 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le hd τ.fits).le
  obtain ⟨a,w,z₀,p₀,l,d₀,c,p,hfund⟩ := hp
  obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := Bevel.choose_funds hfund
    τ.short (altitude_degree d hh.prime.ne_zero) hL H rfl rfl
  have hq := DoubleCut.span_width (E:=E) htop hu₆ hpair
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  have ho : OrderedD H.totalDegree a w z₀ p₀ r₂ := by
    intro t
    have hv := (DoubleCut.view_incrementC hφ (base_ne hh.prime.ne_zero)
      ((base_degree _).le.trans hF.meter.size) ((base_index _).le.trans hF.meter.width)
      ((DoubleCut.base_top H).trans htop) hF.meter.cap ((DoubleCut.base_pair H).trans hpair) hF.meter.joint t).2
    simpa only [base_degree,base_index,hu₆,hq] using hv
  obtain ⟨r,hr,hs⟩ := p.supply ho
  have hr' : ∑ t ∈ range (w+1), DoubleCut.incrementC a w z₀ p₀ r₂ H.totalDegree (Raw.index H) (DoubleCut.spanIndex r₂ (toE H)) t*r t ≤ c := by
    rw [hq];exact hr
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateDouble hh.toAtom τ.positive htop hpair hS hS'
    (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr'
  obtain ⟨table⟩ := g.table
  exact rejectD hh.full table hh.large hh.band (hh.toAtom.short g.seed) hφ hf
    ρ h₀ hroof hq hu₆ p (hs n hn) τ.short he
    (fun z hz i j h₁ h₂ => τ.further hh hu hμ hφ hallow hy hz h₁ h₂)


theorem Trace.haltM (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (hu₆ : Raw.index H = 6) (htop : Clipped.endWeight (toE H) ≤ 1)
    (hmix : pderiv 2 (pderiv 3 (toE H))≠0) (hp : PlanM H.totalDegree (Raw.index H)) : False := by
  let d := 131071+D.natDegree
  have hd : d≤132078 := (Nat.add_le_add_left τ.short 131071).trans (by decide)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178344 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le hd τ.fits).le
  obtain ⟨a,w,l,d₀,c,p,hfund⟩ := hp
  obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := Bevel.choose_funds hfund
    τ.short (altitude_degree d hh.prime.ne_zero) hL H rfl rfl
  have hq : Banner.widthLin (toE H) ≤ 3 := by
    refine Koala73.Loom.cap_equiv.mpr fun x hx => ?_
    have h₁ : Contact.ord x≤6 := (Koala73.Loom.highest Fin.val (toE H) _ hx).trans
      (hh.full.index.le.trans hu₆.le)
    have h₂ : Finsupp.weight Clipped.tag x≤1 := (Koala73.Loom.highest Clipped.tag (toE H) _ hx).trans htop
    rw [Clipped.tag_eq] at h₂
    rw [Contact.ord_eq] at h₁
    change Banner.tailLin x ≤ 3
    rw [Banner.tail_eqLin]
    omega
  have hw := le_antisymm hq (Plane.mixed_widthLin hmix)
  obtain ⟨z₀,pay,r,hr,hs⟩ := p.supply
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateLin hh.toAtom τ.positive
    (Bevel.index_caps H).1 le_rfl (Bevel.index_caps H).2 le_rfl hS hS'
    (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF (by rw [hw];exact hr)
  obtain ⟨table⟩ := g.table
  exact rejectM hh.full table hh.large hh.band (hh.toAtom.short g.seed) pay htop hmix hw hφ hf
    ρ h₀ hroof p.toBasics (hs n hn) τ.short he
    (fun z hz i j h₁ h₂ => τ.further hh hu hμ hφ hallow hy hz h₁ h₂)



theorem Trace.options (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (hp : Options H.totalDegree (Raw.index H)) : False := by
  rcases hp with h|⟨hi,hl,hr,hc,hm⟩
  · exact τ.haltB g hh hu h
  by_cases htop : endWeight H = 2
  · rcases hc with hc|⟨h₂,h₃⟩
    · exact τ.haltC g hh hu hi htop hc
    rcases topPair_cases hi htop with hh'|hh'
    · exact τ.haltD g hh hu hi htop hh' h₂
    · exact τ.haltD g hh hu hi htop hh' h₃
  have ht : endWeight (toE H) ≤ 1 := by
    rw [base_top];have := cap₆ hi;omega
  by_cases hd : pderiv 2 (pderiv 3 (toE H))=0
  · obtain ⟨table⟩ := g.table
    exact hh.close_sixteen table g.seed hi hl hr ht hd
  exact τ.haltM g hh hu hi ht hd hm

end Aster71.Swell
end
end BevelHaltProof
end UnitBevelHalt

section UnitGapRoll
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section
namespace Aster71.Swell.Affine
open Finset Banner
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z χ : ℕ} {xs : List Node}

def lane (χ : ℕ) : Scheme := ((if χ%2=1 then 31 else 30,0,false),false)
theorem laneStride (χ : ℕ) : stride (lane χ)=1 := by
  unfold stride lane
  split_ifs <;> simp_all

structure CardC (χ b u a w z l e c : ℕ) : Prop extends Basics (lane χ) b u a w l e where
  supply : ∃ r : ℕ → ℕ,
    (∑ t ∈ range (w+1),Clipped.incrementC a w z b u u t*r t)≤c ∧
      ∀ t≤w,Mixed (lane χ) b u a w l e u t (r t)

theorem cardC (h : pageMix (lane χ) b u a w l e i x xs=true) (hu : 0<u) (hn : u≠5)
    (hf₁ : fitsTest a w z=true) (hf₂ : fitsTest (a-b) (w-u) (z-2)=true)
    (hs : rowSeries (countC a w z b u u) w u u 0 i x xs≤c) :
    CardC χ b u a w z l e c := by
  obtain ⟨ha,hc⟩ := page_basic h
  refine ⟨ha,bdr u u i x xs,?_,?_⟩
  rw [rowSeries_eq _ hu (Nat.zero_le _),←range_eq_Ico] at hs
  rw [totalC_eq (fits_sound hf₁) (fits_sound hf₂),totalC,Contact.loop_eq]
  exact hs
  intro t ht
  simpa only [bdr,radius,if_neg hn,laneStride] using bdr_mix ha.positive le_rfl ht hc

def lineChain (χ b u a w l e i x : ℕ) : List Node → Bool
  | [] => decide (u*w/(6*radius u)≤ i) &&
      (nodeTest (lane χ) b u a 0 l e i x || nodeTestF (lane χ) b u a 0 l e i x)
  | ⟨j,y⟩ :: xs => decide (i<j ∧ x≤y) && pairTest (lane χ) b u a 0 l e i x j y &&
      lineChain χ b u a w l e j y xs

theorem line_march (he : 0<e) (hk : k≤u*w/(6*radius u))
    (h : lineChain χ b u a w l e i x xs=true) :
    ∃ (s:ℕ) (z:ℚ), k≤s ∧ z<(march k i x xs:ℚ)+1 ∧
      (Offer (lane χ) b u a 0 l e s z ∨ OfferF (lane χ) b u a 0 l e s z) := by
  induction xs generalizing i x with
  | nil =>
    rw [lineChain,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
    refine ⟨i,x,hk.trans h.1,by rw [march];linarith,?_⟩
    exact h.2.imp (node_sound he) (node_soundF he)
  | cons p xs ih =>
    rcases p with ⟨j,y⟩
    rw [lineChain,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨hi,hx⟩,hj⟩,hh⟩ := h
    rw [march]
    split
    next hkj =>
      rw [pairTest,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true] at hj
      rcases hj with h₀|h₁
      · obtain ⟨s,z,hk,hz,ho⟩ := Offer.segment he hi hx hkj (node_sound he h₀.1) (node_sound he h₀.2)
        exact ⟨s,z,hk,hz,Or.inl ho⟩
      obtain ⟨s,z,hk,hz,ho⟩ := OfferF.segment he hi hx hkj (node_soundF he h₁.1) (node_soundF he h₁.2)
      exact ⟨s,z,hk,hz,Or.inr ho⟩
    exact ih hh

def MixedLin (χ b u a w l e t r : ℕ) :=
  ∃ (k:ℕ) (y:ℚ), 3*t<4*(k+1) ∧ y<r+1 ∧ (Offer (lane χ) b u a w l e k y ∨ OfferF (lane χ) b u a w l e k y)

def linearPage (χ b u a w l e z i x : ℕ) (xs : List Node) :=
  decide (floorCash u≤fuel (lane χ) b u ∧ b*a<2130706433 ∧ a≤l ∧ l<18000000 ∧
    0<e ∧ w≤a ∧ w-u≤a-b ∧ LinearPermit b u a w z) && lineChain χ b u z w l e i x xs

theorem linearPage_basic (h : linearPage χ b u a w l e z i x xs=true) :
    Basics (lane χ) b u a w l e ∧ LinearPermit b u a w z ∧ lineChain χ b u z w l e i x xs=true := by
  rw [linearPage,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hf,hb,hl,hh,he,ha,ht,hp⟩,hn⟩ := h
  exact ⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hp,hn⟩

structure LineCardM (χ b u a w l e c : ℕ) : Prop extends Basics (lane χ) b u a w l e where
  supply : ∃ z : ℕ, LinearPermit b u a w z ∧ ∃ r : ℕ → ℕ,
    (∑ t ∈ range (w+1),incrementLin a w b u 3 t*r t)≤c ∧
      ∀ t≤w,MixedLin χ b u z 0 l e t (r t)

theorem lineCardM (h : linearPage χ b 6 a w l e z i x xs=true)
    (hs : rowSeries (LinearRows.simple a w b 6 3) (2*w/3) 5 9 0 i x xs≤c) :
    LineCardM χ b 6 a w l e c := by
  obtain ⟨ha,hp,hc⟩ := linearPage_basic h
  refine ⟨ha,z,hp,bdr 5 9 i x xs,?_,?_⟩
  · rw [←cropRow,LinearRows.simple_eq ha.large ha.residual,
      rowSeries_eq _ (by decide) (Nat.zero_le _),←range_eq_Ico] at hs
    simp_rw [LinearRows.count_eq ha.large ha.residual]
    exact hs
  intro t ht
  have hk : 3*t/4≤6*w/(6*radius 6) := by rw [show 6*radius 6=6 by decide];omega
  obtain ⟨s,y,hs,hy,hO⟩ := line_march ha.positive hk hc
  rw [bdr,show 6*radius 5=12 by decide,show 9*t/12=3*t/4 by omega]
  exact ⟨s,y,by omega,hy,hO⟩

end Aster71.Swell.Affine
end

namespace Aster71.Bevel
open Swell

def GapC (b u χ : ℕ) := ∃ a w z l d c, Affine.CardC χ b u a w z l d c ∧
  Tilt.MapReady b u a w z w 2 u l d c χ

def GapM (b u χ : ℕ) := ∃ a w l d c, Affine.LineCardM χ b u a w l d c ∧
  Tilt.MapReady b u a w w w u u l d c χ


def GapClipSpan (b u χ lo hi g : ℕ) :=
  ∀ h L,h≤1007 → (131071+h)*b≤L → lo≤L → L<hi →
    ∃ a w z l d c, Affine.ClipLin.LineCardM χ b u a w z l d c ∧
      Tilt.FundsB b u a w z w 1 u l d c χ g L h

theorem GapClipSpan.ofCoverage {χ i j g b u a w z l d c : ℕ}
    (card : Affine.ClipLin.LineCardM χ b u a w z l d c)
    (cover : Tilt.Coverage b u a w z w 1 u l d c χ i j g g) :
    GapClipSpan b u χ i j g := by
  intro h L hh hd hi hj
  exact ⟨a,w,z,l,d,c,card,cover h L g hh hd hi hj le_rfl le_rfl⟩

theorem GapClipSpan.join {χ i j k g b u : ℕ}
    (a : GapClipSpan b u χ i j g) (c : GapClipSpan b u χ j k g) :
    GapClipSpan b u χ i k g := by
  intro h L hh hd hi hk
  rcases lt_or_ge L j with hj | hj
  · exact a h L hh hd hi hj
  · exact c h L hh hd hj hk

def GapClipM (b u χ : ℕ) :=
  ∀ g≤u, GapClipSpan b u χ (131071*b) ((b+u)*178344+1) g
def GapLinSpan (b u χ lo hi g : ℕ) :=
  ∀ h L,h≤1007 → (131071+h)*b≤L → lo≤L → L<hi →
    ∃ a w l d c, Affine.LineCardM χ b u a w l d c ∧
      Tilt.FundsB b u a w w w u u l d c χ g L h

theorem GapLinSpan.ofCoverage {χ i j g b u a w l d c : ℕ}
    (card : Affine.LineCardM χ b u a w l d c)
    (cover : Tilt.Coverage b u a w w w u u l d c χ i j g g) :
    GapLinSpan b u χ i j g := by
  intro h L hh hd hi hj
  exact ⟨a,w,l,d,c,card,cover h L g hh hd hi hj le_rfl le_rfl⟩

theorem GapLinSpan.join {χ i j k g b u : ℕ}
    (a : GapLinSpan b u χ i j g) (c : GapLinSpan b u χ j k g) :
    GapLinSpan b u χ i k g := by
  intro h L hh hd hi hk
  rcases lt_or_ge L j with hj | hj
  · exact a h L hh hd hi hj
  · exact c h L hh hd hj hk

def GapLinChoice (b u χ : ℕ) :=
  ∀ g≤u, GapLinSpan b u χ (131071*b) ((b+u)*178344+1) g


end Aster71.Bevel

noncomputable section
namespace Aster71.Bevel
variable {ξ χ : ℕ}
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



variable {L₀ L₁ t₀ : ℕ}

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open Census Koala73.Geometry Koala73.Loom
variable {L : Type} [Field L] [Algebra E L] {φ : MvPolynomial Coord E →ₐ[E] L}

variable {bdr : ℕ → ℕ}


variable [Fintype ι] [CharP k 2130706433]
theorem extraCrop (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hZ : Clipped.endWeight H = 2) (hQ : topPair H≤r₀) (hp₀ : w-Raw.index H≤q₀-r₀) (hS : topSlope H≤L₁)
    (hs : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
    (hp : ∀ P ∈ shelf k l a w z q₀ L₀,π P ∈ shelf k l a w z q₀ L₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (bal : Savings χ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree L₁ (L₀-L₁) (a-H.totalDegree+(w-Raw.index H)) μ)
    (hφ : principal φ (toE H))
    (hM : Flexible χ ξ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree l a w z q₀ L₀ 2 r₀ L₁ m e δ c)
    (ht : ∑ t ∈ range (w+1),
      Clipped.incrementC a w z H.totalDegree (Raw.index H) (width (toE H)) t*bdr t ≤ c) :
    ∃ t≤w,∃ y ∈ towerSpace φ pin msg (fun i => payAt m e ξ (μ i)) H D π l a w
      (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
      (bdr t),y ∈ roof φ l a w (t+1) ∧ y≠0 := by
  have hh' := joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
    Raw.index H≤Raw.index H ∧ Clipped.endWeight H≤2 ∧ topPair H≤r₀ ∧ topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ.le,hQ,hS⟩)
  have h₁ := archive_sliding hh hD hM.labels hM.root hM.rest hh' hp hf hc hM.meter bal hM.whole hM.extra
  have hr (t : ℕ) := Clipped.roof_incrementC hφ (base_ne hh.prime.ne_zero)
    ((base_degree _).le.trans hM.meter.size) ((base_index _).le.trans hM.meter.width)
    ((Clipped.base_top H).trans hZ) hM.meter.cap l t
  simp_rw [base_degree,base_index] at hr
  obtain ⟨t,hw,y,hy,hs,hn⟩ := sieveC (project_faithful hφ hh) (Or.inl hZ) (Or.inr hp₀) hs store_le
    (Clipped.roof_startC φ l a w z) (Clipped.roof_monoC φ l a w z)
    (fun _ => Clipped.roof_finiteC) (fun t _ => hr t)
    (fun P hP => Clipped.project_capC φ (palette_mono le_rfl (fun _ h => (DoubleCut.caps.mp (caps.mp (stock_le h)).1).1) (store_le hP))) ht h₁
  refine ⟨t,hw,y,?_,Clipped.widen_roof φ hs,hn⟩
  refine Submodule.span_mono (Set.image_mono ?_) hy
  intro P h
  exact ⟨store_sub h.1,h.2⟩


theorem extraLin (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hZ : Clipped.endWeight H ≤ t₀) (hz₀ : w-Raw.index H≤z-t₀) (hQ : topPair H≤r₀) (hp₀ : w-Raw.index H≤q₀-r₀) (hS : topSlope H≤L₁)
    (hs : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
    (hp : ∀ P ∈ shelf k l a w z q₀ L₀,π P ∈ shelf k l a w z q₀ L₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (bal : Savings χ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree L₁ (L₀-L₁) (a-H.totalDegree+(w-Raw.index H)) μ)
    (hφ : principal φ (toE H))
    (hM : Flexible χ ξ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree l a w z q₀ L₀ t₀ r₀ L₁ m e δ c)
    (ht : ∑ t ∈ range (w+1),
      incrementLin a w H.totalDegree (Raw.index H) (widthLin (toE H)) t*bdr t ≤ c) :
    ∃ t≤w,∃ y ∈ towerSpace φ pin msg (fun i => payAt m e ξ (μ i)) H D π l a w
      (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
      (bdr t),y ∈ roofLin φ l a w (t+1) ∧ y≠0 := by
  have hh' := joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
    Raw.index H≤Raw.index H ∧ Clipped.endWeight H≤t₀ ∧ topPair H≤r₀ ∧ topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ,hQ,hS⟩)
  have h₁ := archive_sliding hh hD hM.labels hM.root hM.rest hh' hp hf hc hM.meter bal hM.whole hM.extra
  have hr (t : ℕ) := roof_incrementLin hφ (base_ne hh.prime.ne_zero)
    ((base_degree _).le.trans hM.meter.size) ((base_index _).le.trans hM.meter.width) l t
  simp_rw [base_degree,base_index] at hr
  obtain ⟨t,hw,y,hy,hs,hn⟩ := sieveC (project_faithful hφ hh) (Or.inr hz₀) (Or.inr hp₀) hs store_le
    (roof_startLin φ l a w) (roof_monoLin φ l a w)
    (fun _ => roof_finiteLin) (fun t _ => hr t)
    (fun P hP => project_capLin φ (shelf_full (palette_mono le_rfl stock_le (store_le hP)))) ht h₁
  refine ⟨t,hw,y,?_,hs,hn⟩
  refine Submodule.span_mono (Set.image_mono ?_) hy
  intro P h
  exact ⟨store_sub h.1,h.2⟩



end Aster71.Bevel
end

noncomputable section
namespace Aster71.Swell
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

variable {χ : ℕ}

theorem selectExtra (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hgate : floorCash u₁≤cash b u₁)
    (hinc : Affine.budget (Affine.lane χ) b u₁<I₀.card) (hx : floorCash u₁≤Affine.fuel (Affine.lane χ) b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (hm : u₁=5→ pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (hsmall : b*a<2130706433) (hl : l<18000000)
    (hμ : 0<μ) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : Banner.width H*n<6*Affine.stride (Affine.lane χ)*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((Affine.fuel (Affine.lane χ) b u₁:ℚ)+18) < shared l k μ τ (price b u₁ a w)
      (price b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := regular hh g hn hgate hp hr hφ hf
  have hv : Plane.Multiplicity φ δ (Affine.stride (Affine.lane χ)) := by
    rw [Affine.laneStride]
    exact Plane.single φ δ
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hguard := Plane.guarded hφ hf hsep hd hb hsmall hv hu h₀ hroof
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.combined hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk hτ hguard
    hslant
  rw [hB.price_eq,hB.price_eq] at hsum
  exact lt_of_lt_of_le (Affine.clear_price hh g hinc hx).1 hsum

theorem selectBFExtra (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hgate : floorCash u₁≤cash b u₁)
    (hinc : Affine.budget (Affine.lane χ) b u₁<I₀.card) (hx : floorCash u₁≤Affine.fuel (Affine.lane χ) b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (hm : u₁=5→ pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (hsmall : b*a<2130706433) (hl : l<18000000)
    (hμ : 0<μ) (hk₀ : 0<k) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : Banner.width H*n<6*Affine.stride (Affine.lane χ)*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((Affine.fuel (Affine.lane χ) b u₁:ℚ)+18) < sharpened l k μ τ (price b u₁ a w)
      (price b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := regular hh g hn hgate hp hr hφ hf
  have hv : Plane.Multiplicity φ δ (Affine.stride (Affine.lane χ)) := by
    rw [Affine.laneStride]
    exact Plane.single φ δ
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hguard := Plane.guarded hφ hf hsep hd hb hsmall hv hu h₀ hroof
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.facet hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk₀ hk hτ hguard
    hslant
  rw [hB.price_eq,hB.price_eq] at hsum
  exact lt_of_lt_of_le (Affine.clear_price hh g hinc hx).1 hsum

theorem rejectBExtra (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hgate : floorCash u₁≤cash b u₁)
    (hinc : Affine.budget (Affine.lane χ) b u₁<I₀.card) (hp : core b u₁) (hr : ShortEq k₀ H)
    (hm : u₁=5→ pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (page : Affine.Basics (Affine.lane χ) b u₁ a w l e)
    (hs : Affine.Mixed (Affine.lane χ) b u₁ a w l e (Banner.width H) n r)
    (hd : d≤1007) (he : e≤m)
    (ht : ∀z∈clearSet H J I₀,∀ i j : ℕ,47273*j+d*i≤r → hazard u₁*j≤m →
      h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)) :
    False := by
  rcases hs with hs | hs
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    refine (hcost.toll hp page.bound hμ hk).not_gt
      (selectExtra hh g hn hgate hinc page.floor hp hr hm hφ hf ρ h₀ hroof page.small page.bound
        hμ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47273:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    have hk₀ : 0<k := by exact_mod_cast ho.step
    refine (hcost.toll hp page.bound hμ hk₀ hk).not_gt
      (selectBFExtra hh g hn hgate hinc page.floor hp hr hm hφ hf ρ h₀ hroof page.small page.bound
        hμ hk₀ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47273:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆


theorem selectMExtra (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hgate : floorCash u₁≤cash b u₁)
    (hinc : Affine.budget (Affine.lane χ) b u₁<I₀.card) (hx : floorCash u₁≤Affine.fuel (Affine.lane χ) b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    {z₀ : ℕ} (permit : LinearPermit b u₁ a w z₀)
    (htop : Clipped.endWeight H ≤ 1) (hm : pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roofLin φ l a w (n+1))
    (hsmall : b*a<2130706433) (hl : l<18000000)
    (hμ : 0<μ) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : Banner.widthLin H*n<2*2*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((Affine.fuel (Affine.lane χ) b u₁:ℚ)+18) < shared l k μ τ (price b u₁ z₀ 0)
      (price b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := linearRegular hh g hn hgate hp hr permit.1 htop hφ hf
  have hv : Plane.Multiplicity φ δ 2 := Plane.linear_multiplicity hφ hf hsep hd htop hm
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hguard := Plane.guardLin hφ hf hsep hd hb hsmall hv hu h₀ hroof
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.combined hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ (Plane.bend_full hroof) (hl.trans (by decide)) hμ hk hτ hguard
    hslant
  have hA := linearPrice hp hB permit.2.1
  have hC := linearPrice hp hB permit.2.2
  refine lt_of_lt_of_le (Affine.clear_price hh g hinc hx).1 (hsum.trans ?_)
  have hτ₀ := lt_of_le_of_lt (Nat.cast_nonneg k) hk
  have hτ₁ := sub_pos.mpr hk
  unfold shared
  gcongr


theorem selectMFExtra (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hgate : floorCash u₁≤cash b u₁)
    (hinc : Affine.budget (Affine.lane χ) b u₁<I₀.card) (hx : floorCash u₁≤Affine.fuel (Affine.lane χ) b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    {z₀ : ℕ} (permit : LinearPermit b u₁ a w z₀)
    (htop : Clipped.endWeight H ≤ 1) (hm : pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roofLin φ l a w (n+1))
    (hsmall : b*a<2130706433) (hl : l<18000000)
    (hμ : 0<μ) (hk₀ : 0<k) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : Banner.widthLin H*n<2*2*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((Affine.fuel (Affine.lane χ) b u₁:ℚ)+18) < sharpened l k μ τ (price b u₁ z₀ 0)
      (price b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := linearRegular hh g hn hgate hp hr permit.1 htop hφ hf
  have hv : Plane.Multiplicity φ δ 2 := Plane.linear_multiplicity hφ hf hsep hd htop hm
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hguard := Plane.guardLin hφ hf hsep hd hb hsmall hv hu h₀ hroof
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.facet hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ (Plane.bend_full hroof) (hl.trans (by decide)) hμ hk₀ hk hτ hguard
    hslant
  have hA := linearPrice hp hB permit.2.1
  have hC := linearPrice hp hB permit.2.2
  refine lt_of_lt_of_le (Affine.clear_price hh g hinc hx).1 (hsum.trans ?_)
  have hτ₀ := lt_of_le_of_lt (Nat.cast_nonneg k) hk
  have hτ₁ := sub_pos.mpr hk
  have hW := shiftWidth_pos μ hτ₀ (by exact_mod_cast hk₀ : (0:ℚ)<k)
  unfold sharpened
  gcongr


theorem rejectMExtra (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hgate : floorCash u₁≤cash b u₁)
    (hinc : Affine.budget (Affine.lane χ) b u₁<I₀.card) (hp : core b u₁) (hr : ShortEq k₀ H)
    {z₀ : ℕ} (permit : LinearPermit b u₁ a w z₀)
    (htop : Clipped.endWeight H ≤ 1) (hm : pderiv 2 (pderiv 3 H)≠0) (hW : Banner.widthLin H=3)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roofLin φ l a w (n+1))
    (page : Affine.Basics (Affine.lane χ) b u₁ a w l e)
    (hs : Affine.MixedLin χ b u₁ z₀ 0 l e n r)
    (hd : d≤1007) (he : e≤m)
    (ht : ∀z∈clearSet H J I₀,∀ i j : ℕ,47273*j+d*i≤r → hazard u₁*j≤m →
      h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)) :
    False := by
  obtain ⟨k,y,hu,hy,ho|ho⟩ := hs
  · rw [←hW] at hu
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    refine (hcost.toll hp page.bound hμ hk).not_gt
      (selectMExtra hh g hn hgate hinc page.floor hp hr permit htop hm hφ hf ρ h₀ hroof page.small page.bound
        hμ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47273:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆
  · rw [←hW] at hu
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    have hk₀ : 0<k := by exact_mod_cast ho.step
    refine (hcost.toll hp page.bound hμ hk₀ hk).not_gt
      (selectMFExtra hh g hn hgate hinc page.floor hp hr permit htop hm hφ hf ρ h₀ hroof page.small page.bound
        hμ hk₀ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47273:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆


end Aster71.Swell
end

noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel

open Aster71.Contact.Triple
section
variable {ι : Type} {pin msg : ι → k} {μ : ι → ℕ} [Fintype ι]
theorem spill_crest (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hb : H.totalDegree=b) (hu : Raw.index H=u) (hs : b+j ≤ topSlope H)
    (hl : 1≤b) (hm : b < m+j) (d : ℕ) :
    262144 + (b+j-u)*d ≤ (∑ i,(m-μ i)) + altitude d H := by
  have hn : H ≠ 0 := by intro h;rw [h,totalDegree_zero] at hb;omega
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (fun y => Finsupp.weight slope y)
  have ht : Finsupp.weight slope x = topSlope H := he.symm
  have ha : x.degree ≤ b := (le_totalDegree hx).trans hb.le
  have hw : ord x ≤ Raw.index H := Finset.le_sup (f:=fun x : Shape => ord x) hx
  have hz := ht
  rw [slope_eq,deg_eq] at hz
  have he' := deg_eq x
  rw [ord_eq] at hw
  rw [Nat.mul_comm]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left d (by omega : b+j-u≤x.degree)) _).trans
    (crest_bound hi hc hp hx ht (by omega : x 0 < m) _)

end

theorem Trace.split_labels (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hi : Raw.index H=6 ∨ Raw.index H=7) :
    ∃ χ : ℕ, (χ=30+2*(Raw.index H-6) ∨ χ=31+2*(Raw.index H-6)) ∧
      Affine.budget (Affine.lane χ) H.totalDegree (Raw.index H)<(hits fam jets H).card ∧
      (χ%2=1 → ∃ z ∈ fam.labels, eval (jets z) (toE H) ≠ 0) := by
  by_cases hg : ∃ z ∈ fam.labels, eval (jets z) (toE H) ≠ 0
  · refine ⟨31+2*(Raw.index H-6),Or.inr rfl,?_,fun _ => hg⟩
    have he : (31+2*(Raw.index H-6))%2=1 := by omega
    simpa only [Affine.budget,Affine.lane,he,if_true,show 30≤31 by decide] using hh.large
  refine ⟨30+2*(Raw.index H-6),Or.inl rfl,?_,by omega⟩
  have he : (30+2*(Raw.index H-6))%2≠1 := by omega
  have hv : 250219999999999999 < (hits fam jets H).card := by
    push Not at hg
    refine lt_of_lt_of_le (show 250219999999999999 < fam.labels.card by
      rw [←g.seed.count];decide) (Finset.card_le_card ?_)
    intro z hz
    exact mem_filter.mpr ⟨hz,hg z hz⟩
  simpa only [Affine.budget,Affine.lane,if_neg he,show 30≤30 by decide,if_true,if_neg (show (30:ℕ)≠31 by decide)] using hv

theorem Trace.spill_reserve {χ L₀ L₁ y : ℕ} (τ : Trace ρ fam D S)
    (hi : Raw.index H=6 ∨ Raw.index H=7) (hb : 8≤H.totalDegree)
    (hm : χ=30+2*(Raw.index H-6) ∨ χ=31+2*(Raw.index H-6))
    (hg : χ%2=1 → ∃ z ∈ fam.labels, eval (jets z) (toE H) ≠ 0)
    (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hs : topSlope H=L₁ ∨ y≤L₀-L₁)
    (hlin : Raw.index H=6 → H.totalDegree≤11 → Clipped.endWeight H≤1 := by omega) :
    Savings χ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree L₁ (L₀-L₁) y μ := by
  refine ⟨?_,by
    intro hχ hb₁
    have hu : Raw.index H=6 := by omega
    have ht := hlin hu hb₁.le
    have hb' : H.totalDegree≤16 := by omega
    have hd : 131071≤131071+D.natDegree := by omega
    by_cases he : Aster71.Contact.Triple.LineEight.summit H%2=0
    · have a := Aster71.Contact.Triple.LineEight.plusReserve8 (grid_inj ρ) IRSProfile.card_index hp hu ht hb' he hd
      have b := Aster71.Contact.Triple.LineEight.reserve9 (grid_inj ρ) IRSProfile.card_index hp hu ht hb' hd
      simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using Nat.add_le_add b a
    have a := Aster71.Contact.Triple.LineEight.reserve8 (grid_inj ρ) IRSProfile.card_index hp hu ht hb' hd
    have ho : Aster71.Contact.Triple.LineEight.summit H%2=1 := by omega
    have b := Aster71.Contact.Triple.LineEight.plusReserve9 (grid_inj ρ) IRSProfile.card_index hp hu ht hb' ho hd
    simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using Nat.add_le_add b a⟩
  intro M
  have hu : (if χ≤31 then 6 else 7)=Raw.index H := by split <;> omega
  rw [Bevel.credit,if_pos (by omega : χ<100),Bevel.baseCredit,if_neg (show ¬χ<10 by omega),if_pos (show 30≤χ by omega),spill]
  try dsimp only
  rw [hu,max_le_iff,max_le_iff,max_le_iff]
  have hv : ∀ n : ℕ, 1≤n → n≤(if L₀-L₁<y then L₁-H.totalDegree else 0) →
      H.totalDegree+n≤topSlope H := by
    intro n hn hn'
    split at hn' <;> omega
  generalize (if L₀-L₁<y then L₁-H.totalDegree else 0)=G at hv ⊢
  refine ⟨?_,?_,?_,?_⟩
  · split
    next h =>
      obtain ⟨h₆,h₁⟩ := h
      split_ifs with h₇ h₈ h₉
      · subst M
        exact Aster71.Contact.Triple.LineEight.reserve7 (grid_inj ρ) IRSProfile.card_index hp h₆
          (hlin h₆ h₁) (by omega) (by omega)
      · subst M
        exact Aster71.Contact.Triple.LineEight.reserve8 (grid_inj ρ) IRSProfile.card_index hp h₆
          (hlin h₆ h₁) (by omega) (by omega)
      · subst M
        exact Aster71.Contact.Triple.LineEight.reserve9 (grid_inj ρ) IRSProfile.card_index hp h₆
          (hlin h₆ h₁) (by omega) (by omega)
      exact Nat.zero_le _
    exact Nat.zero_le _
  · split
    next ht =>
      obtain ⟨z,hz,hz'⟩ := hg ht
      obtain ⟨J,hc,hs'⟩ := chosen ρ fam hz
      exact Bevel.unmarked (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz))
        hs' hc hp (fun he => hz' (read_zero.mpr he)) M
    exact Nat.zero_le _
  · split
    next h =>
      have hin := spill_crest (m:=M) (j:=G) (grid_inj ρ) IRSProfile.card_index hp rfl rfl
        (hv G (by omega) le_rfl) (by omega) h.2 (131071+D.natDegree)
      exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_add_right ..)) _) hin
    exact Nat.zero_le _
  · split
    next h =>
      have hin := slope_four (m:=M) (grid_inj ρ) IRSProfile.card_index hp rfl h.1
        (hv 4 (by decide) h.2.1) hb h.2.2.1 h.2.2.2 (131071+D.natDegree) (by have := τ.tight;omega)
      rw [Nat.mul_comm (H.totalDegree-1)]
      exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_right ..)) _) hin
    exact Nat.zero_le _

theorem Trace.gapCrop {χ : ℕ} (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (hq : Banner.width (toE H)=Raw.index H) (htop : Clipped.endWeight H = 2)
    (hi : Raw.index H=6 ∨ Raw.index H=7) (hb : 8≤H.totalDegree)
    (hgate : floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H))
    (hm : χ=30+2*(Raw.index H-6) ∨ χ=31+2*(Raw.index H-6))
    (hinc : Affine.budget (Affine.lane χ) H.totalDegree (Raw.index H)<(hits fam jets H).card)
    (hg : χ%2=1 → ∃ z ∈ fam.labels, eval (jets z) (toE H) ≠ 0)
    (hp : Bevel.GapC H.totalDegree (Raw.index H) χ)
    (hbig : Raw.index H=6 → 12≤H.totalDegree := by omega) : False := by
  let d := 131071+D.natDegree
  have hd : d≤132078 := (Nat.add_le_add_left τ.tight 131071).trans (by decide)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178344 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le hd τ.fits).le
  obtain ⟨a,w,z₀,l,d₀,c,p,hfund⟩ := hp
  obtain ⟨L₀,L₁,m,e,δ,ξ,hS,hS',he,hopt,hallow,hF⟩ := Bevel.Tilt.choose_funds hfund
    τ.tight (altitude_degree d hh.prime.ne_zero) hL H rfl rfl
  have hξ : ξ=0 := by omega
  subst ξ
  simp only [Nat.mul_zero,Nat.add_zero] at he
  obtain ⟨r,hr,hs⟩ := p.supply
  have hr' : ∑ t ∈ range (w+1), Clipped.incrementC a w z₀ H.totalDegree (Raw.index H) (Banner.width (toE H)) t*r t ≤ c := by
    rw [hq];exact hr
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.extraCrop hh.toAtom τ.positive htop (Bevel.index_caps H).2 le_rfl hS hS'
    (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index
      (τ.spill_reserve hi hb hm hg hμ hS') hφ hF hr'
  have hoff : (fun i => payAt m e 0 (μ i)) = fun i => m-e*μ i := by
    funext i
    simp [payAt,Sprig.supplement]
  rw [hoff] at hy
  obtain ⟨table⟩ := g.table
  exact rejectBExtra (χ:=χ) hh.full table hh.large hgate hinc hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
    ρ h₀ hroof p.toBasics (by rw [hq]; exact hs n hn) τ.tight he
    (fun z hz i j h₁ h₂ => τ.further hh hu hμ hφ hallow hy hz h₁ h₂)


theorem Trace.gapLine {χ : ℕ} (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (hu₆ : Raw.index H = 6) (htop : Clipped.endWeight (toE H) ≤ 1)
    (hmix : pderiv 2 (pderiv 3 (toE H))≠0)
    (hi : Raw.index H=6 ∨ Raw.index H=7) (hb : 8≤H.totalDegree)
    (hgate : floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H))
    (hm : χ=30+2*(Raw.index H-6) ∨ χ=31+2*(Raw.index H-6))
    (hinc : Affine.budget (Affine.lane χ) H.totalDegree (Raw.index H)<(hits fam jets H).card)
    (hg : χ%2=1 → ∃ z ∈ fam.labels, eval (jets z) (toE H) ≠ 0)
    (hp : Bevel.GapM H.totalDegree (Raw.index H) χ) : False := by
  let d := 131071+D.natDegree
  have hd : d≤132078 := (Nat.add_le_add_left τ.tight 131071).trans (by decide)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178344 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le hd τ.fits).le
  obtain ⟨a,w,l,d₀,c,p,hfund⟩ := hp
  obtain ⟨L₀,L₁,m,e,δ,ξ,hS,hS',he,hopt,hallow,hF⟩ := Bevel.Tilt.choose_funds hfund
    τ.tight (altitude_degree d hh.prime.ne_zero) hL H rfl rfl
  have hξ : ξ=0 := by omega
  subst ξ
  simp only [Nat.mul_zero,Nat.add_zero] at he
  have hq : Banner.widthLin (toE H) ≤ 3 := by
    refine Koala73.Loom.cap_equiv.mpr fun x hx => ?_
    have h₁ : Contact.ord x≤6 := (Koala73.Loom.highest Fin.val (toE H) _ hx).trans
      (hh.full.index.le.trans hu₆.le)
    have h₂ : Finsupp.weight Clipped.tag x≤1 := (Koala73.Loom.highest Clipped.tag (toE H) _ hx).trans htop
    rw [Clipped.tag_eq] at h₂
    rw [Contact.ord_eq] at h₁
    change Banner.tailLin x ≤ 3
    rw [Banner.tail_eqLin]
    omega
  have hw := le_antisymm hq (Plane.mixed_widthLin hmix)
  obtain ⟨z₀,pay,r,hr,hs⟩ := p.supply
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.extraLin hh.toAtom τ.positive
    (Bevel.index_caps H).1 le_rfl (Bevel.index_caps H).2 le_rfl hS hS'
    (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index
      (τ.spill_reserve hi hb hm hg hμ hS' (fun _ _ => by rw [←Clipped.base_top (E:=E) H];exact htop)) hφ hF (by rw [hw];exact hr)
  have hoff : (fun i => payAt m e 0 (μ i)) = fun i => m-e*μ i := by
    funext i
    simp [payAt,Sprig.supplement]
  rw [hoff] at hy
  obtain ⟨table⟩ := g.table
  exact rejectMExtra (χ:=χ) hh.full table hh.large hgate hinc hh.band (hh.toAtom.short g.seed) pay htop hmix hw hφ hf
    ρ h₀ hroof p.toBasics (hs n hn) τ.tight he
    (fun z hz i j h₁ h₂ => τ.further hh hu hμ hφ hallow hy hz h₁ h₂)


theorem Trace.gapClipLine {χ : ℕ} (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (hu₆ : Raw.index H = 6) (htop : Clipped.endWeight (toE H) ≤ 1)
    (hmix : pderiv 2 (pderiv 3 (toE H))≠0)
    (hi : Raw.index H=6 ∨ Raw.index H=7) (hb : 8≤H.totalDegree)
    (hgate : floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H))
    (hm : χ=30+2*(Raw.index H-6) ∨ χ=31+2*(Raw.index H-6))
    (hinc : Affine.budget (Affine.lane χ) H.totalDegree (Raw.index H)<(hits fam jets H).card)
    (hg : χ%2=1 → ∃ z ∈ fam.labels, eval (jets z) (toE H) ≠ 0)
    (hp : Bevel.GapClipM H.totalDegree (Raw.index H) χ) : False := by
  let d := 131071+D.natDegree
  have hd : d≤132078 := (Nat.add_le_add_left τ.tight 131071).trans (by decide)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178344 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le hd τ.fits).le
  have hG := slope_range H
  have hfloor := altitude_degree d hh.prime.ne_zero
  have hleft : 131071*H.totalDegree≤altitude d H :=
    (Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hfloor
  obtain ⟨a,w,z,l,d₀,c,p,hfund⟩ :=
    hp (topSlope H-H.totalDegree) (by omega)
      D.natDegree (altitude d H) τ.tight hfloor hleft (Nat.lt_succ_of_le hL)
  obtain ⟨L₀,L₁,m,e,δ,ξ,hS,hS',he,hopt,hallow,hF⟩ := hfund
  rw [Nat.add_sub_of_le hG.1] at hS hS' 
  have hξ : ξ=0 := by omega
  subst ξ
  simp only [Nat.mul_zero,Nat.add_zero] at he
  have hq : Banner.widthLin (toE H) ≤ 3 := by
    refine Koala73.Loom.cap_equiv.mpr fun x hx => ?_
    have h₁ : Contact.ord x≤6 := (Koala73.Loom.highest Fin.val (toE H) _ hx).trans
      (hh.full.index.le.trans hu₆.le)
    have h₂ : Finsupp.weight Clipped.tag x≤1 := (Koala73.Loom.highest Clipped.tag (toE H) _ hx).trans htop
    rw [Clipped.tag_eq] at h₂
    rw [Contact.ord_eq] at h₁
    change Banner.tailLin x ≤ 3
    rw [Banner.tail_eqLin]
    omega
  have hw := le_antisymm hq (Plane.mixed_widthLin hmix)
  obtain ⟨z₀,pay,r,hr,hs⟩ := p.supply
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)

  have hZ : Clipped.endWeight H=1 := by
    have hsep : pderiv 3 (toE H)≠0 := fun hz => hmix (by rw [hz,map_zero])
    have hvar := mem_vars_iff_degreeOf_ne_zero.mpr (Plane.degree_if_partial hsep)
    obtain ⟨x,hx,hx₃⟩ := (mem_vars_iff_mem_support 3).mp hvar
    have h₁ := Koala73.Loom.highest Clipped.tag (toE H) _ hx
    rw [Clipped.tag_eq] at h₁
    change x 3 ≤ Clipped.endWeight (toE H) at h₁
    have h₂ := Finsupp.mem_support_iff.mp hx₃
    rw [←Clipped.base_top (E:=E) H]
    omega
  obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.extraClipLin hh.toAtom τ.positive
    hZ (Bevel.index_caps H).2 le_rfl hS hS'
    (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index
      (τ.spill_reserve hi hb hm hg hμ hS' (fun _ _ => by rw [←Clipped.base_top (E:=E) H];exact htop)) hφ hF (by rw [hw];exact hr)
  have hoff : (fun i => payAt m e 0 (μ i)) = fun i => m-e*μ i := by
    funext i
    simp [payAt,Sprig.supplement]
  rw [hoff] at hy
  obtain ⟨table⟩ := g.table
  exact rejectMExtra (χ:=χ) hh.full table hh.large hgate hinc hh.band (hh.toAtom.short g.seed) pay htop hmix hw hφ hf
    ρ h₀ hroof p.toBasics (hs n hn) τ.tight he
    (fun z hz i j h₁ h₂ => τ.further hh hu hμ hφ hallow hy hz h₁ h₂)


theorem Trace.gapLineChoice {χ : ℕ} (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (hu₆ : Raw.index H = 6) (htop : Clipped.endWeight (toE H) ≤ 1)
    (hmix : pderiv 2 (pderiv 3 (toE H))≠0)
    (hi : Raw.index H=6 ∨ Raw.index H=7) (hb : 8≤H.totalDegree)
    (hgate : floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H))
    (hm : χ=30+2*(Raw.index H-6) ∨ χ=31+2*(Raw.index H-6))
    (hinc : Affine.budget (Affine.lane χ) H.totalDegree (Raw.index H)<(hits fam jets H).card)
    (hg : χ%2=1 → ∃ z ∈ fam.labels, eval (jets z) (toE H) ≠ 0)
    (hp : Bevel.GapLinChoice H.totalDegree (Raw.index H) χ) : False := by
  let d := 131071+D.natDegree
  have hd : d≤132078 := (Nat.add_le_add_left τ.tight 131071).trans (by decide)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178344 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le hd τ.fits).le
  have hG := slope_range H
  have hfloor := altitude_degree d hh.prime.ne_zero
  have hleft : 131071*H.totalDegree≤altitude d H :=
    (Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hfloor
  obtain ⟨a,w,l,d₀,c,p,hfund⟩ :=
    hp (topSlope H-H.totalDegree) (by omega)
      D.natDegree (altitude d H) τ.tight hfloor hleft (Nat.lt_succ_of_le hL)
  obtain ⟨L₀,L₁,m,e,δ,ξ,hS,hS',he,hopt,hallow,hF⟩ := hfund
  rw [Nat.add_sub_of_le hG.1] at hS hS'
  have hξ : ξ=0 := by omega
  subst ξ
  simp only [Nat.mul_zero,Nat.add_zero] at he
  have hq : Banner.widthLin (toE H) ≤ 3 := by
    refine Koala73.Loom.cap_equiv.mpr fun x hx => ?_
    have h₁ : Contact.ord x≤6 := (Koala73.Loom.highest Fin.val (toE H) _ hx).trans
      (hh.full.index.le.trans hu₆.le)
    have h₂ : Finsupp.weight Clipped.tag x≤1 := (Koala73.Loom.highest Clipped.tag (toE H) _ hx).trans htop
    rw [Clipped.tag_eq] at h₂
    rw [Contact.ord_eq] at h₁
    change Banner.tailLin x ≤ 3
    rw [Banner.tail_eqLin]
    omega
  have hw := le_antisymm hq (Plane.mixed_widthLin hmix)
  obtain ⟨z₀,pay,r,hr,hs⟩ := p.supply
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.extraLin hh.toAtom τ.positive
    (Bevel.index_caps H).1 le_rfl (Bevel.index_caps H).2 le_rfl hS hS'
    (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index
      (τ.spill_reserve hi hb hm hg hμ hS' (fun _ _ => by rw [←Clipped.base_top (E:=E) H];exact htop)) hφ hF (by rw [hw];exact hr)
  have hoff : (fun i => payAt m e 0 (μ i)) = fun i => m-e*μ i := by
    funext i
    simp [payAt,Sprig.supplement]
  rw [hoff] at hy
  obtain ⟨table⟩ := g.table
  exact rejectMExtra (χ:=χ) hh.full table hh.large hgate hinc hh.band (hh.toAtom.short g.seed) pay htop hmix hw hφ hf
    ρ h₀ hroof p.toBasics (hs n hn) τ.tight he
    (fun z hz i j h₁ h₂ => τ.further hh hu hμ hφ hallow hy hz h₁ h₂)




end Aster71.Swell
end
end UnitGapRoll

section UnitJoint16Base
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace Aster71.Bevel
open Swell Finset

def JPlan (r χ : ℕ) := ∃ a w z p l d c,
  Tilt.Coverage 16 6 a w z p 2 r l d c χ (16*131071) (22*178344+1) 0 6 ∧ Affine.CardD (Affine.lane χ) 16 6 a w z p r l d c

abbrev Joint16Plan := JPlan 3
abbrev Joint16PlanTwo := JPlan 2

end Aster71.Bevel
end
end UnitJoint16Base

section UnitFlexibleHalt
section
set_option maxHeartbeats 6200000
set_option maxRecDepth 38000
set_option linter.style.longLine false
set_option autoImplicit false

namespace Aster71.Swell
open Finset
variable {a b c d e i l q u w x : ℕ} {xs : List Node}

/-- Count coefficients using the actual width. Charge a smaller root
multiplicity when a linear equation has full plane width seven. -/
structure Narrow (b u a w l e c : ℕ) : Prop extends Basics b u a w l e where
  supply : ∀ q, 3≤q → q≤u → ∃ r : ℕ → ℕ,
    (∑ t ∈ range (w+1),Banner.increment a w b u q t*r t)≤c ∧
      ∀ t≤w, Mixed b u a w l e (min 6 q) t (r t)

def narrowCheck (a w b u q i x c : ℕ) (xs : List Node) :=
  match (ordinaryPlan a w b u q).scaled w u (min 6 q) 0 i x xs with
  | none => false
  | some v => decide (v ≤ c)

theorem narrowCard (hp : pageMix b u a w l e i x xs=true)
    (hb : b ≤ a) (hu : u ≤ w) (hd : u ≤ 3*b)
    (hc : ∀ q, 3 ≤ q → q ≤ u → narrowCheck a w b u q i x c xs=true) :
    Narrow b u a w l e c := by
  obtain ⟨ha,hc'⟩ := page_basic hp
  refine ⟨ha,fun q hq hk => ⟨bdr u (min 6 q) i x xs,?_,fun t ht =>
    bdr_mix ha.positive ((min_le_right ..).trans hk) ht hc'⟩⟩
  have he : ∃ c d : ℕ, 2*c+3*d=q ∧ c+d ≤ b := by
    rcases (show q%3=0 ∨ q%3=1 ∨ q%3=2 by omega) with h|h|h
    · exact ⟨0,q/3,by omega⟩
    · exact ⟨2,q/3-1,by omega⟩
    exact ⟨1,q/3,by omega⟩
  have hh := hc q hq hk
  unfold narrowCheck at hh
  split at hh
  · contradiction
  rename_i v hv
  rw [decide_eq_true_eq] at hh
  rw [range_eq_Ico]
  exact (RowPlan.scaled_sound (ordinaryPlan_sound ha.large ha.residual hb hu hk he)
    (Nat.zero_le _) (by omega : 0<min 6 q) hv).trans hh

end Aster71.Swell

namespace Aster71.Bevel
open Swell

def PlanNarrow (b u : ℕ) :=
  ∃ a w l d c,Narrow b u a w l d c ∧ MapReady b u a w w w u u l d c


end Aster71.Bevel
end

section
set_option autoImplicit false
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
noncomputable section
namespace Aster71.Plane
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

variable {K : Type} [Field K] [Algebra K Φ]

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}


/-- In a linear equation of index seven, reaching width seven forces
the top coefficient to depend on the second derivative. -/
theorem full_seven [CharP E 2130706433] (hw : Banner.width H=7)
    (htop : Clipped.endWeight H ≤ 1) : pderiv 2 (pderiv 3 H)≠0 := by
  intro hd
  have ht : Banner.width H ≤ 6 := by
    refine Koala73.Loom.cap_equiv.mpr fun x hx => ?_
    have h₁ : Banner.tail x≤7 := (Koala73.Loom.highest Banner.scale H _ hx).trans hw.le
    have h₂ : Finsupp.weight Clipped.tag x≤1 := (Koala73.Loom.highest Clipped.tag H _ hx).trans htop
    rw [Clipped.tag_eq] at h₂
    change Banner.tail x ≤ 6
    rw [Banner.tail_eq] at h₁ ⊢
    by_contra! h
    obtain ⟨y,rfl⟩ := lower_term (show 0<x 3 by omega)
    simp only [Finsupp.add_apply,Finsupp.single_eq_same,Finsupp.single_eq_of_ne
      (show (2:Coord)≠3 by decide)] at h h₁ h₂
    obtain ⟨z,rfl⟩ := lower_term (show 0<y 2 by omega)
    simp only [Finsupp.add_apply,Finsupp.single_eq_same,Finsupp.single_eq_of_ne
      (show (3:Coord)≠2 by decide)] at h h₁ h₂
    have hz : z 2 = 1 := by omega
    have hz' : z 3 = 0 := by omega
    have hh := congrArg (fun f : MvPolynomial Coord E => f.coeff z) hd
    have htwo : (2:E)≠0 := by
      have hh' : (↑(2:ℕ) : E) ≠ 0 := by rw [Ne,CharP.cast_eq_zero_iff E 2130706433];decide
      simpa using hh'
    apply MvPolynomial.mem_support_iff.mp hx
    simpa [coeff_pderiv,Finsupp.single_apply,hz,hz',one_add_one_eq_two,htwo] using hh
  omega

theorem seven_axis (hp : Banner.principal φ H) (htop : Clipped.endWeight H≤1)
    (hn : φ (pderiv 3 H)≠0) : axis φ 3 ∈ roofField φ := by
  have he := (hp H).mpr (dvd_refl _)
  obtain ⟨ha,hb⟩ := split_linear htop
  have h₁ := floor_le (floor_active φ ha)
  have h₂ := floor_le (floor_active φ hb)
  rw [map_sub,map_mul,he,zero_sub] at h₂
  have hm := div_mem (neg_mem h₂) h₁
  rw [neg_neg,mul_div_cancel_left₀ _ hn] at hm
  exact hm

theorem seven_all (hp : Banner.principal φ H) (hφ : Fractions φ.toRingHom)
    (hn : φ (pderiv 3 H)≠0) (htop : Clipped.endWeight H≤1) (z : Φ) : z∈roofField φ := by
  have hi (i : Coord) : axis φ i∈roofField φ := by
    by_cases h : i=3
    · subst i
      exact seven_axis hp htop hn
    exact floor_le (floor_axis φ (by omega))
  have hv (P : MvPolynomial Coord E) : φ P∈roofField φ := by
    induction P using MvPolynomial.induction_on with
    | C e => exact floor_le (floor_active φ (kept_iff.mp (WeightCap.const _)))
    | add P Q hP hQ => rw [map_add];exact add_mem hP hQ
    | mul_X P i hP => rw [map_mul];exact mul_mem hP (hi i)
  obtain ⟨P,Q,hq,he⟩ := hφ z
  exact ((eq_div_iff hq).mpr he.symm).symm ▸ div_mem (hv P) (hv Q)

theorem seven_multiplicity [CharP E 2130706433] (hp : Banner.principal φ H)
    (hφ : Fractions φ.toRingHom) (hn : φ (pderiv 3 H)≠0) (hd : Follows φ H d₀ δ)
    (hw : Banner.width H=7) (htop : Clipped.endWeight H ≤ 1) :
    Multiplicity φ δ 2 := by
  obtain ⟨D,hD,hf⟩ := has_flow hd hn
  have hx : Transcendental (base φ 2) (axis φ 2) := axis_trans (independent hp hn) 2
  refine double (fun z hz ht h => ?_)
  have hh := polynomial_motion hx ht h (seven_all hp hφ hn htop z) hD.polynomial (hf z hz)
  rw [hD.next 2 (by decide)] at hh
  exact proper_pole hp (full_seven hw htop) hh

end Aster71.Plane
end
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false

section
/-! Every interpolated polynomial must exhaust the regular sample budget. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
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

theorem selectRegularSeven (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hx : floorCash u₁≤cash b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (h₇ : u₁=7) (hm : Banner.width H=7 → Clipped.endWeight H≤1)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (hsmall : b*a<2130706433) (hl : l<18000000)
    (hμ : 0<μ) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : min 6 (Banner.width H)*n<6*radius u₁*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((cash b u₁:ℚ)+18) < shared l k μ τ (price b u₁ a w)
      (price b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := regular hh g hn hx hp hr hφ hf
  have hW : Banner.width H ≤ 7 := (Banner.width_bound H).trans (hh.index.le.trans h₇.le)
  rw [h₇,show radius 7=1 by decide] at hu
  obtain ⟨r,hv,hv'⟩ : ∃ r, Plane.Multiplicity φ δ r ∧ Banner.width H*n<6*r*(k+1) := by
    by_cases hw : Banner.width H=7
    · refine ⟨2,Plane.seven_multiplicity hφ hf hsep hd hw (hm hw),?_⟩
      rw [hw] at hu ⊢
      change 6*n<6*1*(k+1) at hu
      omega
    · rw [min_eq_right (by omega : Banner.width H≤6)] at hu
      exact ⟨1,Plane.single φ δ,hu⟩
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hguard := Plane.guarded hφ hf hsep hd hb hsmall hv hv' h₀ hroof
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.combined hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk hτ hguard
    hslant
  rw [hB.price_eq,hB.price_eq] at hsum
  exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum

theorem selectFacetSeven (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hx : floorCash u₁≤cash b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (h₇ : u₁=7) (hm : Banner.width H=7 → Clipped.endWeight H≤1)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (hsmall : b*a<2130706433) (hl : l<18000000)
    (hμ : 0<μ) (hk₀ : 0<k) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : min 6 (Banner.width H)*n<6*radius u₁*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((cash b u₁:ℚ)+18) < sharpened l k μ τ (price b u₁ a w)
      (price b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := regular hh g hn hx hp hr hφ hf
  have hW : Banner.width H ≤ 7 := (Banner.width_bound H).trans (hh.index.le.trans h₇.le)
  rw [h₇,show radius 7=1 by decide] at hu
  obtain ⟨r,hv,hv'⟩ : ∃ r, Plane.Multiplicity φ δ r ∧ Banner.width H*n<6*r*(k+1) := by
    by_cases hw : Banner.width H=7
    · refine ⟨2,Plane.seven_multiplicity hφ hf hsep hd hw (hm hw),?_⟩
      rw [hw] at hu ⊢
      change 6*n<6*1*(k+1) at hu
      omega
    · rw [min_eq_right (by omega : Banner.width H≤6)] at hu
      exact ⟨1,Plane.single φ δ,hu⟩
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hguard := Plane.guarded hφ hf hsep hd hb hsmall hv hv' h₀ hroof
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.facet hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk₀ hk hτ hguard
    hslant
  rw [hB.price_eq,hB.price_eq] at hsum
  exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum

theorem rejectNarrow (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hp : core b u₁) (hr : ShortEq k₀ H)
    (h₇ : u₁=7) (hm : Banner.width H=7 → Clipped.endWeight H≤1)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (page : Basics b u₁ a w l e)
    (hs : Mixed b u₁ a w l e (min 6 (Banner.width H)) n r)
    (hd : d≤1007) (he : e≤m)
    (ht : ∀z∈clearSet H J I₀,∀ i j : ℕ,47273*j+d*i≤r → hazard u₁*j≤m →
      h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)) :
    False := by
  rcases hs with hs | hs
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    refine (hcost.toll hp page.bound hμ hk).not_gt
      (selectRegularSeven hh g hn page.floor hp hr h₇ hm hφ hf ρ h₀ hroof page.small page.bound
        hμ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47273:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    have hk₀ : 0<k := by exact_mod_cast ho.step
    refine (hcost.toll hp page.bound hμ hk₀ hk).not_gt
      (selectFacetSeven hh g hn page.floor hp hr h₇ hm hφ hf ρ h₀ hroof page.small page.bound
        hμ hk₀ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47273:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆


end Aster71.Swell
end
end
end

section
set_option autoImplicit false
/- AsterGraphLoad71 -/
section
/-! Reconstruction for either dimension on a singular invariant
component. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D : Ideal (MvPolynomial Coord E)} {G : Graph E} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  {i₀ : Coord} [Infinite E]

theorem graph_load_five_aux {c L C₀ : ℚ} (hv : 0 < v₀) (hv' : v₀ ≤ 5)
    (hl : 0 < L) (h₂ : m=1 ∨ m=2)
    (hC : L*((if v₀=1 then 1 else 2:ℕ):ℚ)^(m+1) ≤ C₀)
    (hc : 95000/2*(64000/2:ℚ)^m ≤ c) :
    ((5/4*L)*2^(m+1)*((51000*v₀:ℕ):ℚ)^m / ((m+1:ℕ):ℚ)) *
      ((7*(m+1)+1:ℕ):ℚ)^(m+1) < c*C₀*((m+1).factorial:ℚ) := by
  have h0 : 0 ≤ 95000/2*(64000/2:ℚ)^m := by positivity
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right
    (mul_le_mul hc hC (by positivity) (h0.trans hc)) (by positivity))
  rcases h₂ with rfl|rfl <;> interval_cases v₀ <;>
    norm_num [Nat.factorial] <;> linarith only [hl]

theorem graph_load_five (hb : PhysicalBase k d ι n)
    (g : Reconstruction φ b ι (ν Polynomial.X) (G.motion d) d n r.x)
    (h : JetData f ι (ν Polynomial.X) d j₀ T 2 n)
    (hreg : ∀ z ∈ T,(G.motion d).Regular d (j₀ z))
    (hr : r.Valid b.d) (hx : G.Bounded s v₀) (hv : v₀ ≤ 5)
    (hB : B₀.S = four s) (hV : B₀.T = three v₀) (ha : 2*s ≤ B₀.a) (hb' : 2*v₀ ≤ B₀.b)
    (hG : G.eqn ∈ RingHom.ker φ) (hG' : ShortEq k G.law)
    (hs : ∀ z ∈ T,j₀ z ∈ MvPolynomial.zeroLocus E (RingHom.ker φ))
    (hcut : ∀ I : Ideal (MvPolynomial Coord E), I.IsPrime → I ≤ RingHom.ker φ →
      G.eqn ∈ I → (G.motion d).check d b ι (ν Polynomial.X) n r.x ∈ I → dim I ≤ m+1)
    (hm : dim (RingHom.ker φ) = m+1) (h₂ : m=1 ∨ m=2)
    {c : ℚ} (hc : 95000/2*(64000/2:ℚ)^m ≤ c) :
    Cap (load (RingHom.ker φ) T j₀ (fun _ => 1)) (m+1)
      (c*coeff (B₀.chart E) (RingHom.ker φ) (m+1)) := by
  letI := ((baseMap φ).comp (lifted E : k →+* E)).toAlgebra
  have hbase : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c := fun _ => rfl
  have hseen : ∀ z ∈ T,Sees φ (G.motion d) g.deriv (j₀ z) :=
    fun z hz => Graph.sees g.orbit hG (hs z hz) (hreg z hz).unit
  have hn := hb.length
  have hx' := hr.bounds.2.2.1
  have hg := g.covered (lifted E) hbase h rfl hreg hseen hs hx' (by omega)
  let L := (MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
  have hp := RingHom.ker_isPrime φ
  have hl : 0 < L := MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos hp.ne_top
  obtain ⟨κ₀,hι⟩ := hb.inclusion
  have hv' := hx.pos
  have ht := hx.wide
  have hw (i : Coord) (hi : i ≠ 0) : 1 ≤ three v₀ i := by
    fin_cases i
    · contradiction
    · exact le_rfl
    · exact (by decide : 1 ≤ 2)
    · exact hv'
  have hk := g.graph_rank hbase hι hb.deriv h.fresh hb.char hr (by omega) hb.upper
    (hx.index d) hw hx.pos hG hG' hcut hm (e:=5/4*L) (by change L<5/4*L;linarith)
    (a:=(5/4*L)*2^(m+1)*((51000*v₀:ℕ):ℚ)^m / ((m+1:ℕ):ℚ))
    (by rw [mul_div_cancel₀ _ (by positivity)])
  apply hg.mass hp hm (by omega) _ hk
  · refine graph_load_five_aux hx.pos hv hl h₂ ?_ hc
    refine Box.grow_coeff (by split <;> decide) ?_ ?_ hm
    · intro i
      apply le_trans _ ha
      rw [hB]
      exact Nat.mul_le_mul (by split <;> decide) (by fin_cases i <;> simp [four] <;> omega)
    · intro i
      apply le_trans _ hb'
      rw [hV]
      fin_cases i <;> simp [three] <;> split_ifs <;> omega
  intro z hz
  have hsep : MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 G.eqn) ≠ 0 := by
    rw [G.pd_eqn]; exact (hreg z hz).unit
  rcases h₂ with rfl | rfl
  · exact regular_two hp hm (hs z hz) hG hsep
  exact ⟨0,regular_three (hs z hz) hG hsep⟩

end Aster71
end
end

/- AsterGraphBoard71 -/
section
/-! Two- and three-dimensional prices for the regular graph. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D : Ideal (MvPolynomial Coord E)} {G : Graph E} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  {i₀ : Coord} [Infinite E]

namespace Graph
open MvPolynomial

structure BoardFive (k : Type) [Field k] [Algebra (Polynomial k) E]
    {f : Family} (b : f.Basis) (ι : K →+* E) (d : Derivation ℤ E E)
    (j : K → Coord → E) (T : Finset K) (n : ℕ) (r : Rate) (G : Graph E)
    (B : Box Coord) (s v : ℕ) (R : MvPolynomial Coord E) : Prop where
  physical : PhysicalBase k d ι n
  jet : JetData f ι (algebraMap (Polynomial k) E Polynomial.X) d j T 2 n
  rate : r.Valid b.d
  bounds : G.Bounded s v
  deg : s ≤ 19
  index : v ≤ 5
  horiz : B.S = four s
  vert : B.T = three v
  left : 2*s ≤ B.a
  right : 2*v ≤ B.b
  regular : ∀ z ∈ T,(G.motion d).Regular d (j z)
  sites : ∀ z ∈ T,j z ∈ zeroLocus E (Ideal.span {R})
  prime : G.Component R
  short : ShortEq k G.law

namespace BoardFive
variable (h : BoardFive k b ι d j₀ T n r G B₀ s v₀ R)
include h

theorem first : (G.motion d).Small B₀.S s := by rw [h.horiz];exact h.bounds.ordinary d
theorem second : (G.motion d).Small B₀.T v₀ := by rw [h.vert];exact h.bounds.index d
theorem length : 2*r.x ≤ n := by
  have hn := h.physical.length
  have hx := h.rate.bounds.2.2.1
  omega

theorem curve :
    RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _ => 1) 1 ((r.c+1:ℚ)/2) := by
  have hJ := h.jet
  have H := (G.motion d).onCurve h.regular hJ.init hJ.constant hJ.unit hJ.char hJ.fresh
    hJ.inside hJ.inj (by decide : 0<2) h.first h.second h.left h.right
  have hh := h.rate.bounds
  have ht := h.physical.length
  have hv : Set.InjOn (fun z => eval (j₀ z) ((G.motion d).flow d 0)) (T : Set K) :=
    by simpa only [Motion.flow,eval_X,motion] using hJ.values
  have hr := H.all (I:=Ideal.span {R}) h.rate (by omega) (by omega) hv
  refine hr.mono ?_
  push_cast
  linarith

theorem singular {U : Finset K} (hu : U ⊆ T)
    (hD : Ideal.span {R} ≤ D) (hp : D.IsPrime) (hd : dim D = m+1)
    (hh : m=1 ∨ m=2) (ht : 1 < U.card)
    (hs : ∀ z ∈ U,j₀ z ∈ zeroLocus E D)
    (htan : Tangent ((G.motion d).differential d) D)
    (hch : (G.motion d).check d b ι (ν Polynomial.X) n r.x ∈ D)
    (hcut : ∀ I : Ideal (MvPolynomial Coord E), I.IsPrime → I ≤ D →
      G.eqn ∈ I → (G.motion d).check d b ι (ν Polynomial.X) n r.x ∈ I → dim I ≤ m+1) :
    Cap (load D U j₀ (fun _ => 1)) (m+1) (price r m*coeff (B₀.chart E) D (m+1)) := by
  have hG := hD (Ideal.mem_span_singleton.mpr h.prime.factor)
  have hJ := h.jet.sub hu (le_refl 2)
  have hr (z : K) (hz : z ∈ U) := h.regular z (hu hz)
  have hv : (G.motion d).differential d (G.motion d).D-
      (G.motion d).D*(G.motion d).R ∈ D := by
    rw [G.diff_denom,sub_right_comm,sub_self,zero_sub]
    exact D.neg_mem hG
  obtain ⟨F,inst,φ,rfl,⟨g⟩⟩ := hJ.assemble (M:=G.motion d) rfl hr h.rate h.length hp ht hs htan hv hch
  exact graph_load_five h.physical g hJ hr h.rate h.bounds h.index h.horiz h.vert h.left h.right
    hG h.short hs hcut hd hh (price_ge h.rate m)

theorem surface [CharP E 2130706433]
    (hf : (G.motion d).check d b ι (ν Polynomial.X) n r.x ∉ Ideal.span {R}) :
    RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _ => 1) 2 (price r 1) := by
  intro D hD hp hd
  rw [←load_incident]
  let U := incident D T j₀
  have hu : U ⊆ T := incident_sub
  have hs (z : K) (hz : z ∈ U) : j₀ z ∈ zeroLocus E D := (mem_incident.mp hz).2
  by_cases ht : U.card ≤ 1
  · exact load_unit hd (le_trans (by exact_mod_cast ht) (one_le_price h.rate 1))
  obtain ⟨z,hz⟩ := card_pos.mp (show 0<U.card by omega)
  have hA : G.A ∉ D := by
    intro hA
    have he := hs z hz _ hA
    rw [aeval_eq_eval] at he
    exact (h.regular z (hu hz)).unit he
  have hG := hD (Ideal.mem_span_singleton.mpr h.prime.factor)
  by_contra hh
  have hb : Heavy B₀ D U j₀ s v₀ 2 ((r.c+1:ℚ)/2) r.graph := by
    refine ⟨hp,hd,hs,by decide,h.left,h.right,by positivity,(h.curve.restrict hD).sub hu,?_⟩
    simpa [price,U] using hh
  obtain ⟨htan,hch⟩ := h.bounds.test h.horiz h.vert h.deg (p:=2130706433) (by decide)
    hb h.rate h.length (h.jet.sub hu (le_refl 2)) (fun z hz => h.regular z (hu hz)) hG hA
    ⟨_,Ideal.isPrime_span_singleton_of_prime h.prime.prime,hD,Ideal.mem_span_singleton.mpr h.prime.factor,hf⟩
  apply hh
  apply h.singular (m:=1) hu hD hp hd (Or.inl rfl) (by omega) hs htan hch
  intro I hi hi' hg hF
  exact prime_second h.prime.prime (h.prime.minimal I hi (fun e => hA (hi' e)) hg) hf hF

end BoardFive
end Graph
end Aster71
end
end

/- AsterGraphLimit71 -/
section
/-! A global sample bound for a linear regular graph. The remaining
coefficient is the ordinary Hilbert coefficient in the doubled tile. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D : Ideal (MvPolynomial Coord E)} {G : Graph E} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  {i₀ : Coord} [Infinite E]

namespace Graph
open MvPolynomial

namespace BoardFive
variable (h : BoardFive k b ι d j₀ T n r G B₀ s v₀ R)
include h

theorem dim_eq : dim (Ideal.span {R}) = 3 := by
  have hd := natDegree_affineHilbertPolynomial_span_singleton_add_one h.prime.prime.ne_zero
    (Ideal.isPrime_span_singleton_of_prime h.prime.prime).ne_top
  rw [Nat.card_eq_fintype_card,Fintype.card_fin] at hd
  exact Nat.succ.inj hd

theorem volume [CharP E 2130706433] :
    Cap (load (Ideal.span {R}) T j₀ (fun _ => 1)) 3
      (price r 2 * coeff (B₀.chart E) (Ideal.span {R}) 3) := by
  have hp := Ideal.isPrime_span_singleton_of_prime h.prime.prime
  by_cases ht : T.card ≤ 1
  · exact load_unit h.dim_eq (le_trans (by exact_mod_cast ht) (one_le_price h.rate 2))
  by_cases hf : (G.motion d).check d b ι (ν Polynomial.X) n r.x ∈ Ideal.span {R}
  · apply h.singular (m:=2) (Subset.refl T) le_rfl hp h.dim_eq (Or.inr rfl)
      (by omega) h.sites (h.prime.fixed d) hf
    intro I hi _ he _
    have hh : G.eqn ≠ 0 := by
      intro hh
      apply h.prime.unit
      rw [←G.pd_eqn,hh,map_zero];exact Ideal.zero_mem _
    exact prime_first hi hh he
  have hh := h.surface hf
  obtain ⟨hd,hx,_⟩ := h.rate.bounds
  have h' : b.d ≤ r.x := hd.trans (le_trans (by decide) hx)
  have hfee : Tariff B₀ s v₀ ((G.motion d).check d b ι (ν Polynomial.X) n r.x) (r.wt b.d) :=
    ⟨h.first.check _ _ _ _ h' h.length,h.second.check _ _ _ _ h' h.length⟩
  have hw : 18768 < r.x := by omega
  have hc := h.rate.charges.2.1
  generalize hδ : (18768:ℕ) = δ₁ at hw hc
  have hcheck := h.jet.check h.regular rfl b hδ hw.le h.length
  have hs : price r 1 * ((r.wt b.d:ℚ)/2) ≤ ↑(r.x-δ₁:ℕ)*price r 2 := by
    have h₀ : price r 2 = price r 1 * ((r.graph:ℚ)/2) := by unfold price;ring
    rw [h₀,mul_left_comm (↑(r.x-δ₁:ℕ):ℚ)]
    apply mul_le_mul_of_nonneg_left _ (le_trans zero_le_one (one_le_price h.rate 1))
    rw [←mul_div_assoc,←Nat.cast_mul]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by rw [mul_comm];omega))
      (by norm_num)
  exact hh.uniform (d:=3) (l:=r.x-δ₁) (le_trans zero_le_one (one_le_price h.rate 1)) (by decide)
    le_rfl hp h.dim_eq hf (hfee.allowed (by decide : 0<2) h.left h.right)
    (fun z hz => Ideal.mem_sup_right (hcheck _ hz)) (by omega) hs

theorem count [CharP E 2130706433] :
    (T.card:ℚ) ≤ 565000000000000/8 * coeff (B₀.chart E) (Ideal.span {R}) 3 * 6 := by
  apply le_trans (cap_points (d:=3) (by simp) h.sites h.volume)
  rw [show Nat.factorial 3 = 6 by decide,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (price_max h.rate) (coeff_nonneg h.dim_eq.le)) (by norm_num)

end BoardFive
end Graph
end Aster71
end
end

/- AsterGraphCount71 -/
section
/-! A regular graph sample bound using the two explicit numerical
degrees in the last coordinate. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D : Ideal (MvPolynomial Coord E)} {G : Graph E} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  {i₀ : Coord} [Infinite E]

namespace Graph
open MvPolynomial

open Census

theorem regular_count_five [CharP E 2130706433]
    (hp : PhysicalBase k d ι n)
    (hj : JetData f ι (ν Polynomial.X) d j₀ T 3 n)
    (hr : r.Valid b.d) (hb : G.Bounded s v₀) (hs : s ≤ 19) (hv : v₀ ≤ 5)
    (he : ∀ z ∈ T,eval (j₀ z) G.law = 0)
    (ha : ∀ z ∈ T,eval (j₀ z) G.A ≠ 0)
    (hshort : ShortEq k G.law)
    (h₁ : firstCost s v₀ ≤ e)
    (h₂ : G.a ≠ 0 → 3 ≤ v₀ → secondCost s v₀ ≤ e) :
    (T.card:ℚ) ≤ 565000000000000*e := by
  rcases T.eq_empty_or_nonempty with ht|⟨z,hz⟩
  · have h₀ : (v₀:ℚ) ≤ s := by exact_mod_cast hb.wide
    have hn : 0 ≤ e := le_trans (by
      unfold firstCost
      linarith only [mul_le_mul_of_nonneg_right h₀ (sq_nonneg (v₀:ℚ)),
        (show (0:ℚ) ≤ (v₀:ℚ)^3 by positivity)]) h₁
    rw [ht,card_empty,Nat.cast_zero]
    positivity
  have hd : ∀ y ∈ T,eval (G.point (j₀ y)) G.A ≠ 0 := by
    intro y hy
    rw [G.keep G.lower];exact ha y hy
  obtain ⟨R,hR⟩ := component (G.eval_eqn (he _ hz)) (hd _ hz)
  let B₀ := graphBox s v₀ hb.pos hb.wide
  have hh : Doubled B₀ s v₀ := ⟨hb.wide,hb.pos,rfl,rfl,rfl,rfl⟩
  have hc : BoardFive k b ι d (G.point ∘ j₀) T n r G B₀ s v₀ R :=
    ⟨hp,G.jet hj,hr,hb,hs,hv,rfl,rfl,le_rfl,le_rfl,
      fun y hy => G.regular (hj.aligned _ hy) (he _ hy) (ha _ hy),
      fun y hy => hR.sites (G.eval_eqn (he _ hy)) (hd _ hy),hR,hshort⟩
  have hl : coeff (B₀.chart E) (Ideal.span {R}) 3 * 6 / 8 ≤ e := by
    by_cases hx : G.a = 0
    · exact (hh.first_cost hR hx).trans h₁
    exact (hh.second_cost hR hb (hb.high hx)).trans (h₂ hx (hb.high hx))
  linarith only [hc.count,hl]

end Graph
end Aster71
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D : Ideal (MvPolynomial Coord E)} {G : Graph E} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  {i₀ : Coord} [Infinite E]

namespace Census.Model
open MvPolynomial
variable {a₀ c₀ : ℚ}

theorem graph_countC_five [CharP E 2130706433]
    (hm : Model B₀ R y (v₀+2))
    (hp : PhysicalBase k d ι n)
    (hj : JetData f ι (ν Polynomial.X) d j₀ T 3 n)
    (hr : r.Valid b.d) (hsc : B₀.Scene R T j₀ (fun _ => 1) a₀ c₀)
    (hs : s ≤ 17) (hv : 0 < v₀) (hv' : v₀ ≤ 5) (ht : Clipped.endWeight R ≤ 1) (hmix : pderiv 2 (pderiv 3 R)=0) (hy : y ≤ s+1) (hw : v₀ ≤ s)
    (hd : pderiv 3 R ≠ 0) (hshort : ShortEq k R)
    (h₁ : firstCost s v₀ ≤ e) :
    (T.card:ℚ) ≤ 565000000000000*e + a₀*mixed B₀.a B₀.b y (↑(v₀+2:ℕ)) y (↑(v₀+2:ℕ)) := by
  obtain ⟨G,rfl,hb⟩ := graph_decompC hm.law hv ht hmix hw hy
  let p := fun z => eval (j₀ z) (pderiv 3 G.law) = 0
  have hh : ∀ z ∈ T.filter (fun z => ¬p z),eval (j₀ z) G.law = 0 := by
    intro z hz
    simpa only [thick_one,aeval_eq_eval] using hsc.orders z (mem_filter.mp hz).1
  have ha : ∀ z ∈ T.filter (fun z => ¬p z),eval (j₀ z) G.A ≠ 0 := by
    intro z hz
    rw [←G.pd_law]
    exact (mem_filter.mp hz).2
  have hh' : G.a ≠ 0 → 3 ≤ v₀ → secondCost s v₀ ≤ e := by
    rw [G.pd_law] at hmix
    exact fun h _ => (h hmix).elim
  have hg := Graph.regular_count_five hp (hj.sub (filter_subset _ _) le_rfl)
    hr hb (hs.trans (by decide)) hv' hh ha hshort h₁ hh'
  have hc := hm.derivative_bound hsc hd
  rw [←card_filter_add_card_filter_not p,Nat.cast_add,add_comm]
  exact add_le_add hg hc

end Census.Model

end Aster71
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {E : Type} [Field E] [Infinite E] [CharP E 2130706433]
  {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {b u i j m n a w q r t z l v : ℕ}
  {f : Family} {T S : Finset K} {y : K → Coord → E} {e : K → ℕ}
  {A C₀ σ s : ℚ}

local notation "ν" => algebraMap (Polynomial k) E

namespace Full
variable (h : Full f y H b u T)
include h
theorem graph_countC_five (g : Concrete k f y) (hF : ShortEq k H) (hu : u = v+2)
    (hs : m ≤ 17) (hv : 0 < v) (hv' : v ≤ 5) (ht : Clipped.endWeight H ≤ 1) (hmix : pderiv 2 (pderiv 3 H)=0) (hy : b ≤ m+1) (hw : v ≤ m)
    (h₁ : firstCost m v ≤ A) :
    (T.card:ℚ) ≤ 565000000000000*A + discard b u := by
  subst u
  obtain ⟨B,l,hg⟩ := origin_gauge h.low h.small
  rw [discard,←hg.convert]
  exact (h.model hg.toRoom).graph_countC_five g.properties (g.jets_at h.inside)
    g.rates (h.unit g.toSetup hg) hs hv hv' ht hmix hy hw h.derivative hF h₁

end Full

end Aster71.Layers

end
end
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
noncomputable section

namespace Aster71.Tests
open Layers Raw Census

theorem priceSeventhGraph :
    565000000000000*firstCost 12 5 + discard 13 7 ≤ (202000000000000000 : ℚ) := by
  have h : 565000000000000*180*(6*12*5^2)+fee 13 7 13 7 ≤
      720*202000000000000000+565000000000000*180*(3*5^3) := by decide +kernel
  have hh := graph_cleared h
  push_cast at hh
  unfold firstCost
  norm_num at hh ⊢
  exact hh
end Aster71.Tests

namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Tests Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [CharP E 2130706433] [Infinite E]
  {fam : Family} {y : K → Coord → E} {R H : Form k}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

theorem PrimeCase.close_seventh_graph (hh : PrimeCase fam y R H)
    (table : Concrete k fam y) (seed : Seed fam y R)
    (hi : Raw.index H = 7) (hb : H.totalDegree = 13)
    (hincome : 202000000000000000 ≤ income 13 7)
    (ht : Clipped.endWeight (toE H) ≤ 1)
    (hd : pderiv 2 (pderiv 3 (toE H)) = 0) : False := by
  have hf := hh.full.graph_countC_five table (hh.toAtom.short seed)
    (show Raw.index H=5+2 from hi) (show 12≤17 by decide)
    (by decide) (by decide) ht hd (by omega) (by decide)
    (show firstCost 12 5 ≤ firstCost 12 5 from le_rfl)
  rw [hi,hb] at hf
  apply hh.large.not_ge
  rw [hi,hb]
  have he : (202000000000000000:ℚ) ≤ ↑(income 13 7) := by exact_mod_cast hincome
  exact_mod_cast hf.trans (priceSeventhGraph.trans he)

end Aster71.Contact
end
end

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section
namespace Aster71.Swell.Affine
open Finset Banner
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z χ : ℕ} {xs : List Node}

structure CardWidthC (χ b u q a w z l e c : ℕ) : Prop extends Basics (lane χ) b u a w l e where
  supply : ∃ r : ℕ → ℕ,
    (∑ t ∈ range (w+1),Clipped.incrementC a w z b u q t*r t)≤c ∧
      ∀ t≤w,Mixed (lane χ) b u a w l e q t (r t)

theorem cardWidthC (h : pageMix (lane χ) b u a w l e i x xs=true) (hq : 0<q) (hqu : q≤u) (hn : u≠5)
    (hf₁ : fitsTest a w z=true) (hf₂ : fitsTest (a-b) (w-u) (z-2)=true)
    (hs : rowSeries (countC a w z b u q) w u q 0 i x xs≤c) :
    CardWidthC χ b u q a w z l e c := by
  obtain ⟨ha,hc⟩ := page_basic h
  refine ⟨ha,bdr u q i x xs,?_,?_⟩
  rw [rowSeries_eq _ hq (Nat.zero_le _),←range_eq_Ico] at hs
  rw [totalC_eq (fits_sound hf₁) (fits_sound hf₂),totalC,Contact.loop_eq]
  exact hs
  intro t ht
  simpa only [bdr,radius,if_neg hn,laneStride] using bdr_mix ha.positive hqu ht hc

end Aster71.Swell.Affine
end

namespace Aster71.Bevel
open Swell

def GapWidthC (b u q χ : ℕ) := ∃ a w z l d c, Affine.CardWidthC χ b u q a w z l d c ∧
  Tilt.MapReady b u a w z w 2 u l d c χ

end Aster71.Bevel

namespace Aster71.Bevel
open Swell

def FlexibleCropCoverage (b u q χ i j g₀ g₁ : ℕ) :=
  ∀ h L g, h≤1007 → (131071+h)*b≤L → i≤L → L<j → g₀≤g → g≤g₁ →
    ∃ a w z l d c, Affine.CardWidthC χ b u q a w z l d c ∧
      Tilt.FundsB b u a w z w 2 u l d c χ g L h

theorem FlexibleCropCoverage.of_card {b u q χ a w z l d c i j g₀ g₁ : ℕ}
    (p : Affine.CardWidthC χ b u q a w z l d c)
    (h : Tilt.Coverage b u a w z w 2 u l d c χ i j g₀ g₁) :
    FlexibleCropCoverage b u q χ i j g₀ g₁ :=
  fun h₀ L g hh hd hi hj hg hk => ⟨a,w,z,l,d,c,p,h h₀ L g hh hd hi hj hg hk⟩

theorem FlexibleCropCoverage.join {b u q χ i j k g₀ g₁ : ℕ}
    (h₀ : FlexibleCropCoverage b u q χ i j g₀ g₁)
    (h₁ : FlexibleCropCoverage b u q χ j k g₀ g₁) : FlexibleCropCoverage b u q χ i k g₀ g₁ := by
  intro h L g hh hd hi hk hg ht
  by_cases hj : L<j
  · exact h₀ h L g hh hd hi hj hg ht
  exact h₁ h L g hh hd (by omega) hk hg ht

theorem FlexibleCropCoverage.stack {b u q χ i j g₀ g₁ g₂ : ℕ}
    (h₀ : FlexibleCropCoverage b u q χ i j g₀ g₁)
    (h₁ : FlexibleCropCoverage b u q χ i j (g₁+1) g₂) : FlexibleCropCoverage b u q χ i j g₀ g₂ := by
  intro h L g hh hd hi hj hg ht
  by_cases hk : g≤g₁
  · exact h₀ h L g hh hd hi hj hg hk
  exact h₁ h L g hh hd hi hj (by omega) ht

def FlexibleCrop (b u q χ : ℕ) := FlexibleCropCoverage b u q χ (131071*b) ((b+u)*178344+1) 0 u

theorem FlexibleCrop.of_fixed {b u q χ : ℕ} (p : GapWidthC b u q χ) : FlexibleCrop b u q χ := by
  obtain ⟨a,w,z,l,d,c,card,funding⟩ := p
  exact FlexibleCropCoverage.of_card card funding

end Aster71.Bevel

noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel

open Aster71.Contact.Triple
theorem Trace.gapWidthCrop {q χ : ℕ} (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (h1007 : D.natDegree ≤ 1007) (hq : Banner.width (toE H)=q) (htop : Clipped.endWeight H = 2)
    (hi : Raw.index H=6 ∨ Raw.index H=7) (hb : 8≤H.totalDegree)
    (hbig : Raw.index H=6 → 12≤H.totalDegree)
    (hgate : floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H))
    (hm : χ=30+2*(Raw.index H-6) ∨ χ=31+2*(Raw.index H-6))
    (hinc : Affine.budget (Affine.lane χ) H.totalDegree (Raw.index H)<(hits fam jets H).card)
    (hg : χ%2=1 → ∃ z ∈ fam.labels, eval (jets z) (toE H) ≠ 0)
    (hp : Bevel.GapWidthC H.totalDegree (Raw.index H) q χ) : False := by
  let d := 131071+D.natDegree
  have hd : d≤132078 := Nat.add_le_add_left h1007 131071
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178344 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le (by omega) τ.fits).le
  obtain ⟨a,w,z₀,l,d₀,c,p,hfund⟩ := hp
  obtain ⟨L₀,L₁,m,e,δ,ξ,hS,hS',he,hopt,hallow,hF⟩ := Bevel.Tilt.choose_funds hfund
    h1007 (altitude_degree d hh.prime.ne_zero) hL H rfl rfl
  have hξ : ξ=0 := by omega
  subst ξ
  simp only [Nat.mul_zero,Nat.add_zero] at he
  obtain ⟨r,hr,hs⟩ := p.supply
  have hr' : ∑ t ∈ range (w+1), Clipped.incrementC a w z₀ H.totalDegree (Raw.index H) (Banner.width (toE H)) t*r t ≤ c := by
    rw [hq];exact hr
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.extraCrop hh.toAtom τ.positive htop (Bevel.index_caps H).2 le_rfl hS hS'
    (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index
      (τ.spill_reserve hi hb hm hg hμ hS' (by omega)) hφ hF hr'
  have hoff : (fun i => payAt m e 0 (μ i)) = fun i => m-e*μ i := by
    funext i
    simp [payAt,Sprig.supplement]
  rw [hoff] at hy
  obtain ⟨table⟩ := g.table
  exact rejectBExtra (χ:=χ) hh.full table hh.large hgate hinc hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
    ρ h₀ hroof p.toBasics (by rw [hq]; exact hs n hn) (by omega) he
    (fun z hz i j h₁ h₂ => τ.further hh hu hμ hφ hallow hy hz h₁ h₂)


theorem Trace.gapFlexibleWidthCrop {q χ : ℕ} (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (h1007 : D.natDegree ≤ 1007) (hq : Banner.width (toE H)=q) (htop : Clipped.endWeight H = 2)
    (hi : Raw.index H=6 ∨ Raw.index H=7) (hb : 8≤H.totalDegree)
    (hbig : Raw.index H=6 → 12≤H.totalDegree)
    (hgate : floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H))
    (hm : χ=30+2*(Raw.index H-6) ∨ χ=31+2*(Raw.index H-6))
    (hinc : Affine.budget (Affine.lane χ) H.totalDegree (Raw.index H)<(hits fam jets H).card)
    (hg : χ%2=1 → ∃ z ∈ fam.labels, eval (jets z) (toE H) ≠ 0)
    (hp : Bevel.FlexibleCrop H.totalDegree (Raw.index H) q χ) : False := by
  let d := 131071+D.natDegree
  have hd : d≤132078 := Nat.add_le_add_left h1007 131071
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178344 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le (by omega) τ.fits).le
  have ⟨hlo,hhi⟩ := slope_range H
  have hlow := altitude_degree d hh.prime.ne_zero
  obtain ⟨a,w,z₀,l,d₀,c,p,L₀,L₁,m,e,δ,ξ,hS,hS',he,hopt,hallow,hF⟩ :=
    hp D.natDegree (altitude d H) (topSlope H-H.totalDegree) h1007 hlow
      ((Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hlow)
      (Nat.lt_succ_of_le hL) (Nat.zero_le _) (by omega)
  rw [Nat.add_sub_of_le hlo] at hS hS'
  have hξ : ξ=0 := by omega
  subst ξ
  simp only [Nat.mul_zero,Nat.add_zero] at he
  obtain ⟨r,hr,hs⟩ := p.supply
  have hr' : ∑ t ∈ range (w+1), Clipped.incrementC a w z₀ H.totalDegree (Raw.index H) (Banner.width (toE H)) t*r t ≤ c := by
    rw [hq];exact hr
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.extraCrop hh.toAtom τ.positive htop (Bevel.index_caps H).2 le_rfl hS hS'
    (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index
      (τ.spill_reserve hi hb hm hg hμ hS' (by omega)) hφ hF hr'
  have hoff : (fun i => payAt m e 0 (μ i)) = fun i => m-e*μ i := by
    funext i
    simp [payAt,Sprig.supplement]
  rw [hoff] at hy
  obtain ⟨table⟩ := g.table
  exact rejectBExtra (χ:=χ) hh.full table hh.large hgate hinc hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
    ρ h₀ hroof p.toBasics (by rw [hq]; exact hs n hn) (by omega) he
    (fun z hz i j h₁ h₂ => τ.further hh hu hμ hφ hallow hy hz h₁ h₂)


end Aster71.Swell
end

set_option autoImplicit false
namespace Aster71.Swell
open Finset
variable {a b c d e i l q u w x : ℕ} {xs : List Node}

/-- Count coefficients using the actual width. Charge a smaller root
multiplicity when a linear equation has full plane width seven. -/
structure NarrowFour (b u a w l e c : ℕ) : Prop extends Basics b u a w l e where
  supply : ∀ q, 3≤q → q≤u → ∃ r : ℕ → ℕ,
    (∑ t ∈ range (w+1),Banner.increment a w b u q t*r t)≤c ∧
      ∀ t≤w, Mixed b u a w l e (min 4 q) t (r t)

def narrowFourCheck (a w b u q i x c : ℕ) (xs : List Node) :=
  match (ordinaryPlan a w b u q).scaled w u (min 4 q) 0 i x xs with
  | none => false
  | some v => decide (v ≤ c)

theorem narrowFourCard (hp : pageMix b u a w l e i x xs=true)
    (hb : b ≤ a) (hu : u ≤ w) (hd : u ≤ 3*b)
    (hc : ∀ q, 3 ≤ q → q ≤ u → narrowFourCheck a w b u q i x c xs=true) :
    NarrowFour b u a w l e c := by
  obtain ⟨ha,hc'⟩ := page_basic hp
  refine ⟨ha,fun q hq hk => ⟨bdr u (min 4 q) i x xs,?_,fun t ht =>
    bdr_mix ha.positive ((min_le_right ..).trans hk) ht hc'⟩⟩
  have he : ∃ c d : ℕ, 2*c+3*d=q ∧ c+d ≤ b := by
    rcases (show q%3=0 ∨ q%3=1 ∨ q%3=2 by omega) with h|h|h
    · exact ⟨0,q/3,by omega⟩
    · exact ⟨2,q/3-1,by omega⟩
    exact ⟨1,q/3,by omega⟩
  have hh := hc q hq hk
  unfold narrowFourCheck at hh
  split at hh
  · contradiction
  rename_i v hv
  rw [decide_eq_true_eq] at hh
  rw [range_eq_Ico]
  exact (RowPlan.scaled_sound (ordinaryPlan_sound ha.large ha.residual hb hu hk he)
    (Nat.zero_le _) (by omega : 0<min 4 q) hv).trans hh

end Aster71.Swell

namespace Aster71.Swell
open Bevel

def FlexiblePlanNarrowFour (b u : ℕ) := ∀ h L g,h≤1007 → (131071+h)*b≤L →
    L≤(b+u)*178344 → g≤u →
    ∃ a w l d c,NarrowFour b u a w l d c ∧
      FundsB b u a w w w u u l d c g L h

def FlexibleNarrowFourCoverage (b u i j g₀ g₁ : ℕ) :=
    ∀ h L g,h≤1007 → (131071+h)*b≤L → i≤L → L<j → g₀≤g → g≤g₁ →
      ∃ a w l d c,NarrowFour b u a w l d c ∧ FundsB b u a w w w u u l d c g L h

theorem FlexibleNarrowFourCoverage.of_card {b u a w l d c i j g₀ g₁ : ℕ}
    (p : NarrowFour b u a w l d c) (h : Bevel.Coverage b u a w w w u u l d c i j g₀ g₁) :
    FlexibleNarrowFourCoverage b u i j g₀ g₁ :=
  fun h₀ L g hh hd hi hj hg hk => ⟨a,w,l,d,c,p,h h₀ L g hh hd hi hj hg hk⟩

theorem FlexibleNarrowFourCoverage.join {b u i j k g₀ g₁ : ℕ}
    (h₀ : FlexibleNarrowFourCoverage b u i j g₀ g₁) (h₁ : FlexibleNarrowFourCoverage b u j k g₀ g₁) :
    FlexibleNarrowFourCoverage b u i k g₀ g₁ := by
  intro h L g hh hd hi hk hg ht
  by_cases hj : L<j
  · exact h₀ h L g hh hd hi hj hg ht
  exact h₁ h L g hh hd (by omega) hk hg ht

theorem FlexibleNarrowFourCoverage.stack {b u i j g₀ g₁ g₂ : ℕ}
    (h₀ : FlexibleNarrowFourCoverage b u i j g₀ g₁) (h₁ : FlexibleNarrowFourCoverage b u i j (g₁+1) g₂) :
    FlexibleNarrowFourCoverage b u i j g₀ g₂ := by
  intro h L g hh hd hi hj hg ht
  by_cases hk : g≤g₁
  · exact h₀ h L g hh hd hi hj hg hk
  exact h₁ h L g hh hd hi hj (by omega) ht

theorem FlexibleNarrowFourCoverage.complete {b u : ℕ}
    (p : FlexibleNarrowFourCoverage b u (131071*b) ((b+u)*178344+1) 0 u) :
    FlexiblePlanNarrowFour b u := by
  intro h L g hh hd hL hg
  exact p h L g hh hd ((Nat.mul_le_mul_right b (Nat.le_add_right ..)).trans hd)
    (Nat.lt_succ_of_le hL) (Nat.zero_le g) hg

end Aster71.Swell
set_option autoImplicit false
set_option linter.unusedSectionVars false

section
/-! Every interpolated polynomial must exhaust the regular sample budget. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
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

theorem selectRegularFour (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hx : floorCash u₁≤cash b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (h₇ : u₁=6 ∨ u₁=7) (htop : Clipped.endWeight H≤1) (hmix : pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (hsmall : b*a<2130706433) (hl : l<18000000)
    (hμ : 0<μ) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : min 4 (Banner.width H)*n<6*radius u₁*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((cash b u₁:ℚ)+18) < shared l k μ τ (price b u₁ a w)
      (price b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := regular hh g hn hx hp hr hφ hf
  have hW : Banner.width H ≤ 7 := (Banner.width_bound H).trans (hh.index.le.trans (by omega))
  have hRadius : radius u₁=1 := by rcases h₇ with rfl|rfl <;> decide
  rw [hRadius] at hu
  have hv : Plane.Multiplicity φ δ 2 := Plane.linear_multiplicity hφ hf hsep hd htop hmix
  have hv' : Banner.width H*n<6*2*(k+1) := by
    by_cases hhW : Banner.width H≤4
    · rw [min_eq_right hhW] at hu
      omega
    · rw [min_eq_left (by omega : 4≤Banner.width H)] at hu
      exact (Nat.mul_le_mul_right n hW).trans_lt (by omega)
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hguard := Plane.guarded hφ hf hsep hd hb hsmall hv hv' h₀ hroof
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.combined hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk hτ hguard
    hslant
  rw [hB.price_eq,hB.price_eq] at hsum
  exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum

theorem selectFacetFour (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hx : floorCash u₁≤cash b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (h₇ : u₁=6 ∨ u₁=7) (htop : Clipped.endWeight H≤1) (hmix : pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (hsmall : b*a<2130706433) (hl : l<18000000)
    (hμ : 0<μ) (hk₀ : 0<k) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : min 4 (Banner.width H)*n<6*radius u₁*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((cash b u₁:ℚ)+18) < sharpened l k μ τ (price b u₁ a w)
      (price b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := regular hh g hn hx hp hr hφ hf
  have hW : Banner.width H ≤ 7 := (Banner.width_bound H).trans (hh.index.le.trans (by omega))
  have hRadius : radius u₁=1 := by rcases h₇ with rfl|rfl <;> decide
  rw [hRadius] at hu
  have hv : Plane.Multiplicity φ δ 2 := Plane.linear_multiplicity hφ hf hsep hd htop hmix
  have hv' : Banner.width H*n<6*2*(k+1) := by
    by_cases hhW : Banner.width H≤4
    · rw [min_eq_right hhW] at hu
      omega
    · rw [min_eq_left (by omega : 4≤Banner.width H)] at hu
      exact (Nat.mul_le_mul_right n hW).trans_lt (by omega)
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hguard := Plane.guarded hφ hf hsep hd hb hsmall hv hv' h₀ hroof
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.facet hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk₀ hk hτ hguard
    hslant
  rw [hB.price_eq,hB.price_eq] at hsum
  exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum

theorem rejectNarrowFour (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hp : core b u₁) (hr : ShortEq k₀ H)
    (h₇ : u₁=6 ∨ u₁=7) (htop : Clipped.endWeight H≤1) (hmix : pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (page : Basics b u₁ a w l e)
    (hs : Mixed b u₁ a w l e (min 4 (Banner.width H)) n r)
    (hd : d≤1007) (he : e≤m)
    (ht : ∀z∈clearSet H J I₀,∀ i j : ℕ,47273*j+d*i≤r → hazard u₁*j≤m →
      h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)) :
    False := by
  rcases hs with hs | hs
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    refine (hcost.toll hp page.bound hμ hk).not_gt
      (selectRegularFour hh g hn page.floor hp hr h₇ htop hmix hφ hf ρ h₀ hroof page.small page.bound
        hμ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47273:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    have hk₀ : 0<k := by exact_mod_cast ho.step
    refine (hcost.toll hp page.bound hμ hk₀ hk).not_gt
      (selectFacetFour hh g hn page.floor hp hr h₇ htop hmix hφ hf ρ h₀ hroof page.small page.bound
        hμ hk₀ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47273:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆


end Aster71.Swell
end
end
section SeventhHalt
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel

theorem Trace.haltFlexibleNarrowFour (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (h₇ : Raw.index H=6 ∨ Raw.index H=7)
    (htop : Clipped.endWeight (toE H) ≤ 1)
    (hmix : pderiv 2 (pderiv 3 (toE H))≠0)
    (h1007 : D.natDegree ≤ 1007)
    (hp : FlexiblePlanNarrowFour H.totalDegree (Raw.index H)) : False := by
  let d := 131071+D.natDegree
  have hd : d≤132078 := (Nat.add_le_add_left τ.short 131071).trans (by decide)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178344 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le (hd.trans (by decide)) τ.fits).le
  have ⟨hlo,hhi⟩ := slope_range H
  obtain ⟨a,w,l,d₀,c,p,L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ :=
    hp D.natDegree (altitude d H) (topSlope H-H.totalDegree) h1007
      (altitude_degree d hh.prime.ne_zero) hL (by omega)
  rw [Nat.add_sub_of_le hlo] at hS hS'
  have hq := (Banner.width_bound (toE H)).trans hh.full.index.le
  obtain ⟨r,hr,hs⟩ := p.supply _ (Plane.partial_width hh.full.derivative) hq
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateFull hh.toAtom τ.positive
    (Bevel.index_caps H).1 le_rfl (Bevel.index_caps H).2 le_rfl hS hS'
    (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr
  obtain ⟨table⟩ := g.table
  exact rejectNarrowFour hh.full table hh.large hh.band (hh.toAtom.short g.seed) h₇ htop hmix hφ hf
    ρ h₀ hroof p.toBasics (hs n hn) (h1007.trans (by decide)) he
    (fun z hz i j h₁ h₂ => τ.further hh hu hμ hφ hallow hy hz h₁ h₂)


end Aster71.Swell
end
end SeventhHalt

section
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
noncomputable section

namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Tests Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [CharP E 2130706433] [Infinite E]
  {fam : Family} {y : K → Coord → E} {R H : Form k} {b : ℕ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

theorem PrimeCase.close_seventh_graph_at (hh : PrimeCase fam y R H)
    (table : Concrete k fam y) (seed : Seed fam y R)
    (hi : Raw.index H = 7) (hb : H.totalDegree = b) (hl : 6≤b) (hu : b≤18)
    (hprice : 565000000000000*firstCost (↑(b-1:ℕ)) 5 + discard b 7 ≤ (income b 7:ℚ))
    (ht : Clipped.endWeight (toE H) ≤ 1)
    (hd : pderiv 2 (pderiv 3 (toE H)) = 0) : False := by
  have hf := hh.full.graph_countC_five table (hh.toAtom.short seed)
    (show Raw.index H=5+2 from hi) (show b-1≤17 by omega)
    (by decide) (by decide) ht hd (by omega) (by omega : 5≤b-1)
    (show firstCost (↑(b-1:ℕ)) 5 ≤ firstCost (↑(b-1:ℕ)) 5 from le_rfl)
  rw [hi,hb] at hf
  apply hh.large.not_ge
  rw [hi,hb]
  exact_mod_cast hf.trans hprice

end Aster71.Contact
end
end

noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel

open Aster71.Contact.Triple
theorem Trace.seventhIndexDispatch (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hi : Raw.index H = 7) (hb : H.totalDegree = b)
    (hbl : 8≤b) (hbu : b≤18)
    (hh1007 : D.natDegree ≤ 1007) (hGate : floorCash 7 ≤ cash b 7)
    (hPrice : 565000000000000*firstCost (↑(b-1:ℕ)) 5 + discard b 7 ≤ (income b 7:ℚ))
    (pLinear : FlexiblePlanNarrowFour b 7)
    (p6 : ∀ χ, χ=32 ∨ χ=33 → FlexibleCrop b 7 6 χ)
    (p7 : Banner.width (toE H)=7 → Clipped.endWeight H=2 → False) : False := by
  have hU : Banner.width (toE H) ≤ 7 := (Banner.width_bound _).trans (hh.full.index.le.trans hi.le)
  have hEnd : Clipped.endWeight (toE H) ≤ 2 := by
    rw [Clipped.base_top]
    refine Finset.sup_le fun x hx => ?_
    have hw : Contact.ord x ≤ Raw.index H := Finset.le_sup (f:=Finsupp.weight Fin.val) hx
    rw [hi,Contact.ord_eq] at hw
    rw [Clipped.tag_eq]
    omega
  by_cases hLin : Clipped.endWeight (toE H) ≤ 1
  · by_cases hMix : pderiv 2 (pderiv 3 (toE H)) = 0
    · obtain ⟨table⟩ := g.table
      exact hh.close_seventh_graph_at table g.seed hi hb (by omega) hbu hPrice hLin hMix
    exact τ.haltFlexibleNarrowFour g hh (by omega) (Or.inr hi) hLin hMix (by omega)
      (by rw [hi,hb];exact pLinear)
  have hEndEq : Clipped.endWeight (toE H)=2 := by omega
  have hN : toE H≠0 := by
    intro h
    rw [h] at hEndEq
    simp [Clipped.endWeight,weightedTotalDegree] at hEndEq
  obtain ⟨x,hx,hTop⟩ := (toE H).support.exists_mem_eq_sup (support_nonempty.mpr hN)
    (Finsupp.weight Clipped.tag)
  change Clipped.endWeight (toE H)=Finsupp.weight Clipped.tag x at hTop
  rw [hEndEq,Clipped.tag_eq] at hTop
  have hx' : Banner.tail x ≤ Banner.width (toE H) := Finset.le_sup (f:=Finsupp.weight Banner.scale) hx
  rw [Banner.tail_eq] at hx'
  have hEndRaw : Clipped.endWeight H=2 := (Clipped.base_top H).symm.trans hEndEq
  by_cases hW : Banner.width (toE H)=7
  · exact p7 hW hEndRaw
  have hq : Banner.width (toE H)=6 := by omega
  obtain ⟨χ,hχ,hinc,hg⟩ := τ.split_labels g hh (Or.inr hi)
  refine τ.gapFlexibleWidthCrop g hh (by omega) hh1007 hq hEndRaw
    (Or.inr hi) (by omega) (by omega) (by simpa only [hi,hb] using hGate) hχ hinc hg ?_
  rw [hi,hb]
  exact p6 _ (by omega)

end Aster71.Swell
end
end

section
set_option autoImplicit false
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 26000
noncomputable section
namespace Aster71.Swell
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {R H : Form k}
  {D : Polynomial k} {S : Axis k}
variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Clipped Bevel

theorem Trace.indexSix17 (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hi : Raw.index H=6) (hb : H.totalDegree=17)
    (hGate : floorCash 6≤cash 17 6) (hIncome : 200000000000000000 ≤ income 17 6)
    (pLinear : FlexiblePlanNarrowFour 17 6)
    (pCrop : ∀ χ, χ=30 ∨ χ=31 → FlexibleCrop 17 6 6 χ) : False := by
  have hEnd : Clipped.endWeight H ≤ 2 := by
    refine Finset.sup_le fun x hx => ?_
    have ho : Contact.ord x ≤ Raw.index H := Finset.le_sup (f:=Finsupp.weight Fin.val) hx
    rw [hi,Contact.ord_eq] at ho
    rw [Clipped.tag_eq]
    omega
  by_cases hLin : Clipped.endWeight (toE H)≤1
  · by_cases hMix : pderiv 2 (pderiv 3 (toE H))=0
    · obtain ⟨table⟩ := g.table
      have hf := hh.full.graph_countC table (hh.toAtom.short g.seed)
        (show Raw.index H=4+2 from hi) (show 16≤17 by decide)
        (by decide) (by decide) hLin hMix (by omega) (by decide)
        (show firstCost 16 4 ≤ firstCost 16 4 from le_rfl)
      have hCap : 565000000000000*firstCost 16 4 + discard 17 6≤(200000000000000000:ℚ) := by
        have h : 565000000000000*180*(6*16*4^2)+Tests.fee 17 6 17 6 ≤
            720*200000000000000000+565000000000000*180*(3*4^3) := by decide +kernel
        have hc := graph_cleared h
        push_cast at hc
        unfold firstCost
        norm_num at hc ⊢
        exact hc
      rw [hi,hb] at hf
      apply hh.large.not_ge
      rw [hi,hb]
      have hI : (200000000000000000:ℚ) ≤ (income 17 6:ℚ) := by exact_mod_cast hIncome
      exact_mod_cast hf.trans (hCap.trans hI)
    exact τ.haltFlexibleNarrowFour g hh (by omega) (Or.inl hi) hLin hMix τ.short
      (by rw [hi,hb];exact pLinear)
  have hTop : Clipped.endWeight H=2 := by rw [Clipped.base_top] at hLin; omega
  have hTopE : Clipped.endWeight (toE H)=2 := (Clipped.base_top H).trans hTop
  have hN : toE H≠0 := by
    intro h
    rw [h] at hTopE
    simp [Clipped.endWeight,weightedTotalDegree] at hTopE
  obtain ⟨x,hx,hMax⟩ := (toE H).support.exists_mem_eq_sup (support_nonempty.mpr hN)
    (Finsupp.weight Clipped.tag)
  change Clipped.endWeight (toE H)=Finsupp.weight Clipped.tag x at hMax
  rw [hTopE,Clipped.tag_eq] at hMax
  have hx' : Banner.tail x≤Banner.width (toE H) := Finset.le_sup (f:=Finsupp.weight Banner.scale) hx
  rw [Banner.tail_eq] at hx'
  have hUp : Banner.width (toE H)≤6 := (Banner.width_bound _).trans (hh.full.index.le.trans hi.le)
  obtain ⟨χ,hχ,hInc,hg⟩ := τ.split_labels g hh (Or.inl hi)
  refine τ.gapFlexibleWidthCrop g hh (by omega) τ.short (by omega : Banner.width (toE H)=6) hTop
    (Or.inl hi) (by omega) (by omega) (by simpa only [hi,hb] using hGate) hχ hInc hg ?_
  rw [hi,hb]
  exact pCrop _ (by omega)

end Aster71.Swell
end
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a w z b u l e c i x χ : ℕ} {xs : List Node}

private theorem cropOrder (hb : 2≤b) (hba : b≤a) (hu : 6≤u) (huw : u≤w)
    (hz : 2≤z) (t : ℕ) :
    (Clipped.rowC (a-b) (w-u) (z-2) 6 t).card≤(Clipped.rowC a w z 0 t).card := by
  refine card_le_card_of_injOn (Trim.add3 2) ?_ (fun p _ q _ h => add_right_cancel h)
  intro p hp
  rw [Finset.mem_coe,Clipped.rowC,mem_filter,Contact.entry] at hp ⊢
  rw [Trim.add3_degree,Trim.add3_order,Trim.slot3,row_bump]
  omega

private def cropEval (a w z q t : ℕ) : ℤ :=
  plainEval a w q t-plainEval (a-(z+1)) (w-3*(z+1)) (q+3*(z+1)) t

private theorem cropEval_eq (h : Clipped.Fits a w z) (q t : ℕ) :
    cropEval a w z q t=6*((Clipped.rowC a w z q t).card:ℤ) := by
  rw [cropEval,plainEval_eq h.tall,plainEval_eq h.small,row_size h]
  push_cast
  ring

private def cropSlice (w z q i j : ℕ) :=
  ordinarySlice w q i j && ordinarySlice (w-3*(z+1)) (q+3*(z+1)) i j

private theorem cropEval_series (h : Clipped.Fits a w z) {q i j : ℕ}
    (hs : cropSlice w z q i j=true) : Series (cropEval a w z q) 6 i j := by
  rw [cropSlice,Bool.and_eq_true] at hs
  exact (ordinary_eval_series h.tall hs.1).sub (ordinary_eval_series h.small hs.2)

def cropFastPlan (a w z b u : ℕ) : RowPlan where
  eval := fun t => cropEval a w z 0 t-cropEval (a-b) (w-u) (z-2) 6 t
  stride := 6
  valid := fun i j => cropSlice w z 0 i j && cropSlice (w-u) (z-2) 6 i j
  breaks := [6,3*(z+1),6+(w-u)+1,w+1]

theorem cropFastPlan_sound (hf : Clipped.Fits a w z) (hr : Clipped.Fits (a-b) (w-u) (z-2))
    (hb : 2≤b) (hba : b≤a) (hu : 6≤u) (huw : u≤w) (hz : 2≤z) :
    (cropFastPlan a w z b u).Sound (Clipped.incrementC a w z b u 6) := by
  refine ⟨by change 0<6; decide,?_,?_⟩
  · intro t
    simp only [cropFastPlan,Clipped.incrementC,cropEval_eq hf,cropEval_eq hr,
      Nat.cast_sub (cropOrder hb hba hu huw hz t),mul_sub]
  intro i j hh
  simp only [cropFastPlan,Bool.and_eq_true] at hh ⊢
  exact (cropEval_series hf hh.1).sub (cropEval_series hr hh.2)

namespace Affine
open Banner

theorem cardWidthFast (h : pageMix (lane χ) b u a w l e i x xs=true)
    (hb : 2≤b) (hba : b≤a) (hu : 6≤u) (huw : u≤w) (hz : 2≤z)
    (hf : fitsTest a w z=true) (hr : fitsTest (a-b) (w-u) (z-2)=true)
    (hs : withinCardCost c ((cropFastPlan a w z b u).scaled w u 6 0 i x xs)=true) :
    CardWidthC χ b u 6 a w z l e c := by
  obtain ⟨ha,hc⟩ := page_basic h
  obtain ⟨v,hv,hv'⟩ := withinCardCost_sound hs
  refine ⟨ha,bdr u 6 i x xs,?_,?_⟩
  · rw [range_eq_Ico]
    apply (RowPlan.scaled_sound (cropFastPlan_sound (fits_sound hf) (fits_sound hr)
      hb hba hu huw hz) (Nat.zero_le _) (by decide : 0<6) hv).trans hv'
  intro t hw
  simpa only [bdr,radius,if_neg (by omega : u≠5),laneStride] using bdr_mix ha.positive hu hw hc

end Affine
end Aster71.Swell
end

section
set_option maxHeartbeats 14000000
set_option maxRecDepth 38000
namespace Aster71.Bevel
open Swell
private def ns_narrow6_17 : List Node := [⟨1,3166321⟩,⟨241,3286658⟩,⟨483,3286658⟩,⟨725,3286658⟩,⟨967,3330028⟩,⟨1209,3404936⟩,⟨1451,3495527⟩,⟨1693,3600619⟩,⟨1934,3718465⟩,⟨2176,3848824⟩,⟨2418,3990047⟩,⟨2660,4141014⟩,⟨2902,4300689⟩,⟨3144,4468127⟩,⟨3386,4642475⟩,⟨3628,4822973⟩,⟨3869,5008165⟩,⟨4111,5198991⟩,⟨4353,5394167⟩,⟨4595,5593230⟩,⟨4837,5795770⟩,⟨5079,6001429⟩,⟨5321,6209891⟩,⟨5562,6420002⟩,⟨5804,6633261⟩,⟨6046,6848584⟩,⟨6288,7065779⟩,⟨6530,7284676⟩,⟨6772,7505123⟩,⟨7014,7726986⟩,⟨7256,7950145⟩,⟨7497,8173562⟩,⟨7739,8398996⟩,⟨7981,8625434⟩,⟨8223,8852799⟩,⟨8465,9081021⟩,⟨8707,9310034⟩,⟨8949,9539783⟩,⟨9190,9769261⟩,⟨9432,10000324⟩,⟨9674,10231979⟩,⟨9916,10464185⟩,⟨10158,10696907⟩,⟨10400,10930110⟩,⟨10642,11163766⟩,⟨10884,11397845⟩,⟨11125,11631352⟩,⟨11367,11866202⟩,⟨11609,12101403⟩,⟨11851,12336937⟩,⟨12093,12572783⟩,⟨12335,12808925⟩,⟨12577,13045347⟩,⟨12818,13281055⟩,⟨13060,13517990⟩,⟨13302,13755163⟩,⟨13544,13997464⟩,⟨13786,14241053⟩,⟨14028,14484645⟩,⟨14270,14728241⟩,⟨14512,14971841⟩,⟨21769,22277819⟩]
private theorem card_narrow6_17 : NarrowFour 17 6 47005 21769 229914 584 99689318600722534337 := by
  have hp : pageMix 17 6 47005 21769 229914 584 0 3165829 ns_narrow6_17=true := by decide +kernel
  refine narrowFourCard hp (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cov_narrow6_17_0_0_0 : Coverage 17 6 47005 21769 21769 21769 6 6 229914 584 99689318600722534337 2228207 2275050 0 0 :=
  agree (xs:=[⟨45237,821,2275049,158570290986174558,7474⟩]) (by decide +kernel)
private theorem cov_narrow6_17_0_1_0 : Coverage 17 6 47005 21769 21769 21769 6 6 229914 584 99689318600722534337 2228207 2275050 1 1 :=
  agree (xs:=[⟨45224,820,2275049,158606995758458448,7600⟩]) (by decide +kernel)
private theorem cov_narrow6_17_0_2_0 : Coverage 17 6 47005 21769 21769 21769 6 6 229914 584 99689318600722534337 2228207 2275050 2 2 :=
  agree (xs:=[⟨45224,820,2275049,158641611570522102,7796⟩]) (by decide +kernel)
private theorem cov_narrow6_17_0_3_0 : Coverage 17 6 47005 21769 21769 21769 6 6 229914 584 99689318600722534337 2228207 2275050 3 3 :=
  agree (xs:=[⟨45211,819,2275049,158670919178147054,8148⟩]) (by decide +kernel)
private theorem cov_narrow6_17_0_4_0 : Coverage 17 6 47005 21769 21769 21769 6 6 229914 584 99689318600722534337 2228207 2275050 4 4 :=
  agree (xs:=[⟨45185,817,2275049,158682264341845286,8956⟩]) (by decide +kernel)
private theorem cov_narrow6_17_0_5_0 : Coverage 17 6 47005 21769 21769 21769 6 6 229914 584 99689318600722534337 2228207 2275050 5 5 :=
  agree (xs:=[⟨45266,816,2275049,159542505394861841,9596⟩]) (by decide +kernel)
private theorem cov_narrow6_17_0_6_0 : Coverage 17 6 47005 21769 21769 21769 6 6 229914 584 99689318600722534337 2228207 2275050 6 6 :=
  agree (xs:=[⟨45108,802,2275049,159786626586758023,10881⟩]) (by decide +kernel)
private theorem cov_narrow6_17_1_0_0 : Coverage 17 6 47005 21769 21769 21769 6 6 229914 584 99689318600722534337 2275050 3546309 0 6 :=
  agree (xs:=[⟨45013,788,2321433,160688638751003160,0⟩,⟨45759,795,2467960,166484331164264875,0⟩,⟨46064,769,2623533,172571359257947650,0⟩,⟨46784,769,2790296,179294048403289330,0⟩,⟨47332,756,2968131,186351646603040209,0⟩,⟨47743,735,3153760,193650662183224512,0⟩,⟨47787,695,3349002,201129456268969779,0⟩,⟨48557,695,3546308,209106123250162830,0⟩]) (by decide +kernel)
private theorem cov_narrow6_17_1_0_8 : Coverage 17 6 47005 21769 21769 21769 6 6 229914 584 99689318600722534337 3546309 4101913 0 6 :=
  agree (xs:=[⟨48594,658,3758085,217203853882079028,0⟩,⟨48891,636,3972663,225637273049340837,0⟩,⟨49353,636,4101912,230835958475253941,0⟩]) (by decide +kernel)
theorem plan_narrowFour17 : FlexiblePlanNarrowFour 17 6 := FlexibleNarrowFourCoverage.complete (.of_card card_narrow6_17 (((((((cov_narrow6_17_0_0_0.stack cov_narrow6_17_0_1_0).stack cov_narrow6_17_0_2_0).stack cov_narrow6_17_0_3_0).stack cov_narrow6_17_0_4_0).stack cov_narrow6_17_0_5_0).stack cov_narrow6_17_0_6_0).join (cov_narrow6_17_1_0_0.join cov_narrow6_17_1_0_8)))
end Aster71.Bevel
end

section
set_option autoImplicit false
section
set_option maxHeartbeats 1800000
namespace Aster71.Tests
open Layers Raw Census

def seventhGraphCap (b : ℕ) : ℕ :=
  if b=11 then 159000000000000000 else if b=12 then 181000000000000000 else
    if b=13 then 202000000000000000 else if b=14 then 223000000000000000 else 244000000000000000

theorem seventhGraphCap_valid {b : ℕ} (h₁ : 11≤b) (h₂ : b≤15) :
    565000000000000*firstCost (↑(b-1:ℕ)) 5 + discard b 7 ≤ (seventhGraphCap b:ℚ) := by
  have h : 565000000000000*180*(6*(b-1)*5^2)+fee b 7 b 7 ≤
      720*seventhGraphCap b+565000000000000*180*(3*5^3) := by interval_cases b <;> decide +kernel
  have hc := graph_cleared h
  push_cast at hc
  unfold firstCost
  norm_num at hc ⊢
  exact hc

theorem seventhGraphIncome {b : ℕ} (h₁ : 11≤b) (h₂ : b≤15)
    (hn : seventhGraphCap b ≤ income b 7) :
    565000000000000*firstCost (↑(b-1:ℕ)) 5 + discard b 7 ≤ (income b 7:ℚ) :=
  (seventhGraphCap_valid h₁ h₂).trans (by exact_mod_cast hn)

end Aster71.Tests
end
end

section
set_option autoImplicit false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
noncomputable section

namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Tests Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [CharP E 2130706433] [Infinite E]
  {fam : Family} {y : K → Coord → E} {R H : Form k} {b n : ℕ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

theorem PrimeCase.close_seventh_graph_budget (hh : PrimeCase fam y R H)
    (table : Concrete k fam y) (seed : Seed fam y R)
    (hi : Raw.index H = 7) (hb : H.totalDegree = b) (hl : 6≤b) (hu : b≤18)
    (hprice : 565000000000000*firstCost (↑(b-1:ℕ)) 5 + discard b 7 ≤ (n:ℚ))
    (hLarge : n < (hits fam y H).card)
    (ht : Clipped.endWeight (toE H) ≤ 1)
    (hd : pderiv 2 (pderiv 3 (toE H)) = 0) : False := by
  have hf := hh.full.graph_countC_five table (hh.toAtom.short seed)
    (show Raw.index H=5+2 from hi) (show b-1≤17 by omega)
    (by decide) (by decide) ht hd (by omega) (by omega : 5≤b-1)
    (show firstCost (↑(b-1:ℕ)) 5 ≤ firstCost (↑(b-1:ℕ)) 5 from le_rfl)
  rw [hi,hb] at hf
  apply hLarge.not_ge
  exact_mod_cast hf.trans hprice

end Aster71.Contact
end
end

noncomputable section
namespace Aster71.Swell.Affine
open Finset Banner
open scoped Classical
variable {a b c d e i l q u w x χ : ℕ} {xs : List Node}

structure CardWidthFlat (χ b u a w l e c : ℕ) : Prop extends Basics (lane χ) b u a w l e where
  supply : ∀ q, 3≤q → q≤6 → ∃ r : ℕ → ℕ,
    (∑ t ∈ range (w+1),Banner.increment a w b u q t*r t)≤c ∧
      ∀ t≤w,Mixed (lane χ) b u a w l e q t (r t)

theorem cardWidthFlat (hp : pageMix (lane χ) b u a w l e i x xs=true)
    (hb : b≤a) (hu : u≤w) (hU : 6≤u) (hn : u≠5) (hb₀ : 2≤b)
    (hc : ∀ q, 3≤q → q≤6 → plainCheck a w b u q i x c xs=true) :
    CardWidthFlat χ b u a w l e c := by
  obtain ⟨ha,hc'⟩ := page_basic hp
  refine ⟨ha,fun q hq hk => ⟨bdr u q i x xs,?_,?_⟩⟩
  · have he : ∃ c d : ℕ, 2*c+3*d=q ∧ c+d ≤ b := by
      rcases (show q=3 ∨ q=4 ∨ q=5 ∨ q=6 by omega) with h|h|h|h
      · exact ⟨0,1,by omega⟩
      · exact ⟨2,0,by omega⟩
      · exact ⟨1,1,by omega⟩
      · exact ⟨0,2,by omega⟩
    have hh := plain_bound ha.large ha.residual hb hu (by omega) (by omega) he (hc q hq hk)
    rw [rowSeries_eq _ (by omega : 0<q) (Nat.zero_le _),←range_eq_Ico] at hh
    simpa only [count_eq ha.large ha.residual] using hh
  intro t ht
  simpa only [bdr,radius,if_neg hn,laneStride] using bdr_mix ha.positive (hk.trans hU) ht hc'

end Aster71.Swell.Affine
end

section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



variable {L₀ L₁ t₀ : ℕ}

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open Census Koala73.Geometry Koala73.Loom
variable {L : Type} [Field L] [Algebra E L] {φ : MvPolynomial Coord E →ₐ[E] L}

variable {bdr : ℕ → ℕ}


variable [Fintype ι] [CharP k 2130706433]
variable {χ ξ : ℕ}
theorem interpolateFlatTilt (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hZ : Clipped.endWeight H ≤ t₀) (hz₀ : w-Raw.index H≤z-t₀) (hQ : topPair H≤r₀) (hp₀ : w-Raw.index H≤q₀-r₀) (hS : topSlope H≤L₁)
    (hs : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
    (hp : ∀ P ∈ shelf k l a w z q₀ L₀,π P ∈ shelf k l a w z q₀ L₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (bal : Savings χ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree L₁ (L₀-L₁) (a-H.totalDegree+(w-Raw.index H)) μ)
    (hφ : principal φ (toE H))
    (hM : Flexible χ ξ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree l a w z q₀ L₀ t₀ r₀ L₁ m e δ c)
    (ht : ∑ t ∈ range (w+1),
      increment a w H.totalDegree (Raw.index H) (width (toE H)) t*bdr t ≤ c) :
    ∃ t≤w,∃ y ∈ towerSpace φ pin msg (fun i => payAt m e ξ (μ i)) H D π l a w
      (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
      (bdr t),y ∈ roof φ l a w (t+1) ∧ y≠0 := by
  have hh' := joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
    Raw.index H≤Raw.index H ∧ Clipped.endWeight H≤t₀ ∧ topPair H≤r₀ ∧ topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ,hQ,hS⟩)
  have h₁ := archive_sliding hh hD hM.labels hM.root hM.rest hh' hp hf hc hM.meter bal hM.whole hM.extra
  have hr (t : ℕ) := roof_increment hφ (base_ne hh.prime.ne_zero)
    ((base_degree _).le.trans hM.meter.size) ((base_index _).le.trans hM.meter.width) l t
  simp_rw [base_degree,base_index] at hr
  obtain ⟨t,hw,y,hy,hs,hn⟩ := sieveC (project_faithful hφ hh) (Or.inr hz₀) (Or.inr hp₀) hs store_le
    (roof_start φ l a w) (roof_mono φ l a w)
    (fun _ => roof_finite) (fun t _ => hr t)
    (fun P hP => project_cap φ (shelf_full (palette_mono le_rfl stock_le (store_le hP)))) ht h₁
  refine ⟨t,hw,y,?_,hs,hn⟩
  refine Submodule.span_mono (Set.image_mono ?_) hy
  intro P h
  exact ⟨store_sub h.1,h.2⟩



end Aster71.Bevel
end
end

namespace Aster71.Bevel
open Swell

def FlexibleFlatCoverage (b u χ i j g₀ g₁ : ℕ) :=
  ∀ h L g, h≤1007 → (131071+h)*b≤L → i≤L → L<j → g₀≤g → g≤g₁ →
    ∃ a w l d c, Affine.CardWidthFlat χ b u a w l d c ∧
      Tilt.FundsB b u a w w w u u l d c χ g L h

theorem FlexibleFlatCoverage.of_card {b u χ a w l d c i j g₀ g₁ : ℕ}
    (p : Affine.CardWidthFlat χ b u a w l d c)
    (h : Tilt.Coverage b u a w w w u u l d c χ i j g₀ g₁) :
    FlexibleFlatCoverage b u χ i j g₀ g₁ :=
  fun h₀ L g hh hd hi hj hg hk => ⟨a,w,l,d,c,p,h h₀ L g hh hd hi hj hg hk⟩

theorem FlexibleFlatCoverage.join {b u χ i j k g₀ g₁ : ℕ}
    (h₀ : FlexibleFlatCoverage b u χ i j g₀ g₁)
    (h₁ : FlexibleFlatCoverage b u χ j k g₀ g₁) : FlexibleFlatCoverage b u χ i k g₀ g₁ := by
  intro h L g hh hd hi hk hg ht
  by_cases hj : L<j
  · exact h₀ h L g hh hd hi hj hg ht
  exact h₁ h L g hh hd (by omega) hk hg ht

theorem FlexibleFlatCoverage.stack {b u χ i j g₀ g₁ g₂ : ℕ}
    (h₀ : FlexibleFlatCoverage b u χ i j g₀ g₁)
    (h₁ : FlexibleFlatCoverage b u χ i j (g₁+1) g₂) : FlexibleFlatCoverage b u χ i j g₀ g₂ := by
  intro h L g hh hd hi hj hg ht
  by_cases hk : g≤g₁
  · exact h₀ h L g hh hd hi hj hg hk
  exact h₁ h L g hh hd hi hj (by omega) ht

def FlexibleFlat (b u χ : ℕ) := FlexibleFlatCoverage b u χ (131071*b) ((b+u)*178344+1) 0 u

end Aster71.Bevel

noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel

open Aster71.Contact.Triple
theorem Trace.gapFlexibleFlat {χ : ℕ} (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (h1007 : D.natDegree ≤ 1007) (hq : Banner.width (toE H)≤6)
    (hi : Raw.index H=7) (hb : 8≤H.totalDegree)
    (hgate : floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H))
    (hm : χ=30+2*(Raw.index H-6) ∨ χ=31+2*(Raw.index H-6))
    (hinc : Affine.budget (Affine.lane χ) H.totalDegree (Raw.index H)<(hits fam jets H).card)
    (hg : χ%2=1 → ∃ z ∈ fam.labels, eval (jets z) (toE H) ≠ 0)
    (hp : Bevel.FlexibleFlat H.totalDegree (Raw.index H) χ) : False := by
  let d := 131071+D.natDegree
  have hd : d≤132078 := Nat.add_le_add_left h1007 131071
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178344 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le (by omega) τ.fits).le
  have ⟨hlo,hhi⟩ := slope_range H
  have hlow := altitude_degree d hh.prime.ne_zero
  obtain ⟨a,w,l,d₀,c,p,L₀,L₁,m,e,δ,ξ,hS,hS',he,hopt,hallow,hF⟩ :=
    hp D.natDegree (altitude d H) (topSlope H-H.totalDegree) h1007 hlow
      ((Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hlow)
      (Nat.lt_succ_of_le hL) (Nat.zero_le _) (by omega)
  rw [Nat.add_sub_of_le hlo] at hS hS'
  have hξ : ξ=0 := by omega
  subst ξ
  simp only [Nat.mul_zero,Nat.add_zero] at he
  obtain ⟨r,hr,hs⟩ := p.supply _ (Plane.partial_width hh.full.derivative) hq
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateFlatTilt hh.toAtom τ.positive (Bevel.index_caps H).1 le_rfl (Bevel.index_caps H).2 le_rfl hS hS'
    (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index
      (τ.spill_reserve (Or.inr hi) hb hm hg hμ hS' (by omega)) hφ hF hr
  have hoff : (fun i => payAt m e 0 (μ i)) = fun i => m-e*μ i := by
    funext i
    simp [payAt,Sprig.supplement]
  rw [hoff] at hy
  obtain ⟨table⟩ := g.table
  exact rejectBExtra (χ:=χ) hh.full table hh.large hgate hinc hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
    ρ h₀ hroof p.toBasics (hs n hn) (by omega) he
    (fun z hz i j h₁ h₂ => τ.further hh hu hμ hφ hallow hy hz h₁ h₂)


theorem Trace.seventh14Flat (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hi : Raw.index H=7) (hb : H.totalDegree=14)
    (h1007 : D.natDegree≤1007) (hGate : floorCash 7≤cash 14 7)
    (pLinear : FlexiblePlanNarrowFour 14 7)
    (pFlat : FlexibleFlat 14 7 33) (pQ6 : FlexibleCrop 14 7 6 32)
    (p7 : Banner.width (toE H)=7 → Clipped.endWeight H=2 → False) : False := by
  have hU : Banner.width (toE H)≤7 := (Banner.width_bound _).trans (hh.full.index.le.trans hi.le)
  have hEnd : Clipped.endWeight H≤2 := by
    refine Finset.sup_le fun x hx => ?_
    have hw : Contact.ord x ≤ Raw.index H := Finset.le_sup (f:=Finsupp.weight Fin.val) hx
    rw [hi,Contact.ord_eq] at hw
    rw [Clipped.tag_eq]
    omega
  by_cases hW : Banner.width (toE H)=7
  · by_cases hTop : Clipped.endWeight H=2
    · exact p7 hW hTop
    have hLin : Clipped.endWeight (toE H)≤1 := by rw [Clipped.base_top]; omega
    exact τ.haltFlexibleNarrowFour g hh (by omega) (Or.inr hi) hLin (Plane.full_seven hW hLin) h1007
      (by rw [hi,hb]; exact pLinear)
  have hq : Banner.width (toE H)≤6 := by omega
  obtain ⟨χ,hχ,hInc,hg⟩ := τ.split_labels g hh (Or.inr hi)
  have hLabel : χ=32 ∨ χ=33 := by omega
  rcases hLabel with rfl|rfl
  · by_cases hTop : Clipped.endWeight H=2
    · have hEndEq : Clipped.endWeight (toE H)=2 := (Clipped.base_top H).trans hTop
      have hN : toE H≠0 := by
        intro h
        rw [h] at hEndEq
        simp [Clipped.endWeight,weightedTotalDegree] at hEndEq
      obtain ⟨x,hx,hMax⟩ := (toE H).support.exists_mem_eq_sup (support_nonempty.mpr hN)
        (Finsupp.weight Clipped.tag)
      change Clipped.endWeight (toE H)=Finsupp.weight Clipped.tag x at hMax
      rw [hEndEq,Clipped.tag_eq] at hMax
      have hx' : Banner.tail x≤Banner.width (toE H) := Finset.le_sup (f:=Finsupp.weight Banner.scale) hx
      rw [Banner.tail_eq] at hx'
      refine τ.gapFlexibleWidthCrop g hh (by omega) h1007 (by omega : Banner.width (toE H)=6) hTop
        (Or.inr hi) (by omega) (by omega) (by simpa only [hi,hb] using hGate) hχ hInc hg ?_
      rw [hi,hb]; exact pQ6
    have hLin : Clipped.endWeight (toE H)≤1 := by rw [Clipped.base_top]; omega
    by_cases hMix : pderiv 2 (pderiv 3 (toE H))=0
    · obtain ⟨table⟩ := g.table
      have hn : 250219999999999999 < (hits fam jets H).card := by
        simpa [Affine.lane,Affine.budget] using hInc
      have hFee := seventhGraphCap_valid (b:=14) (by decide) (by decide)
      exact hh.close_seventh_graph_budget table g.seed hi hb (by decide) (by decide)
        (hFee.trans (by norm_num [seventhGraphCap])) hn hLin hMix
    exact τ.haltFlexibleNarrowFour g hh (by omega) (Or.inr hi) hLin hMix h1007
        (by rw [hi,hb]; exact pLinear)
  · refine τ.gapFlexibleFlat g hh (by omega) h1007 hq hi (by omega)
      (by simpa only [hi,hb] using hGate) hχ hInc hg ?_
    rw [hi,hb]; exact pFlat

theorem Trace.seventhSmallFlat (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hi : Raw.index H=7) (hb : H.totalDegree=b) (hbl : 14≤b) (hbu : b≤15)
    (h1007 : D.natDegree≤1007) (hGate : floorCash 7≤cash b 7)
    (pLinear : FlexiblePlanNarrowFour b 7)
    (pFlat : FlexibleFlat b 7 33) (pQ6 : FlexibleCrop b 7 6 32)
    (p7 : Banner.width (toE H)=7 → Clipped.endWeight H=2 → False) : False := by
  have hU : Banner.width (toE H)≤7 := (Banner.width_bound _).trans (hh.full.index.le.trans hi.le)
  have hEnd : Clipped.endWeight H≤2 := by
    refine Finset.sup_le fun x hx => ?_
    have hw : Contact.ord x ≤ Raw.index H := Finset.le_sup (f:=Finsupp.weight Fin.val) hx
    rw [hi,Contact.ord_eq] at hw
    rw [Clipped.tag_eq]
    omega
  by_cases hW : Banner.width (toE H)=7
  · by_cases hTop : Clipped.endWeight H=2
    · exact p7 hW hTop
    have hLin : Clipped.endWeight (toE H)≤1 := by rw [Clipped.base_top]; omega
    exact τ.haltFlexibleNarrowFour g hh (by omega) (Or.inr hi) hLin (Plane.full_seven hW hLin) h1007
      (by rw [hi,hb]; exact pLinear)
  have hq : Banner.width (toE H)≤6 := by omega
  obtain ⟨χ,hχ,hInc,hg⟩ := τ.split_labels g hh (Or.inr hi)
  have hLabel : χ=32 ∨ χ=33 := by omega
  rcases hLabel with rfl|rfl
  · by_cases hTop : Clipped.endWeight H=2
    · have hEndEq : Clipped.endWeight (toE H)=2 := (Clipped.base_top H).trans hTop
      have hN : toE H≠0 := by
        intro h
        rw [h] at hEndEq
        simp [Clipped.endWeight,weightedTotalDegree] at hEndEq
      obtain ⟨x,hx,hMax⟩ := (toE H).support.exists_mem_eq_sup (support_nonempty.mpr hN)
        (Finsupp.weight Clipped.tag)
      change Clipped.endWeight (toE H)=Finsupp.weight Clipped.tag x at hMax
      rw [hEndEq,Clipped.tag_eq] at hMax
      have hx' : Banner.tail x≤Banner.width (toE H) := Finset.le_sup (f:=Finsupp.weight Banner.scale) hx
      rw [Banner.tail_eq] at hx'
      refine τ.gapFlexibleWidthCrop g hh (by omega) h1007 (by omega : Banner.width (toE H)=6) hTop
        (Or.inr hi) (by omega) (by omega) (by simpa only [hi,hb] using hGate) hχ hInc hg ?_
      rw [hi,hb]; exact pQ6
    have hLin : Clipped.endWeight (toE H)≤1 := by rw [Clipped.base_top]; omega
    by_cases hMix : pderiv 2 (pderiv 3 (toE H))=0
    · obtain ⟨table⟩ := g.table
      have hn : 250219999999999999 < (hits fam jets H).card := by
        simpa [Affine.lane,Affine.budget] using hInc
      have hFee := seventhGraphCap_valid (b:=b) (by omega) hbu
      exact hh.close_seventh_graph_budget table g.seed hi hb (by omega) (by omega)
        (hFee.trans (by interval_cases b <;> norm_num [seventhGraphCap])) hn hLin hMix
    exact τ.haltFlexibleNarrowFour g hh (by omega) (Or.inr hi) hLin hMix h1007
        (by rw [hi,hb]; exact pLinear)
  · refine τ.gapFlexibleFlat g hh (by omega) h1007 hq hi (by omega)
      (by simpa only [hi,hb] using hGate) hχ hInc hg ?_
    rw [hi,hb]; exact pFlat

end Aster71.Swell
end
end

section
set_option autoImplicit false
namespace Aster71.Swell
open Bevel

def FlexiblePlanNarrow (b u : ℕ) := ∀ h L g,h≤1007 → (131071+h)*b≤L →
    L≤(b+u)*178344 → g≤u →
    ∃ a w l d c,Narrow b u a w l d c ∧
      FundsB b u a w w w u u l d c g L h

theorem flexible_of_planNarrow {b u : ℕ} (hp : PlanNarrow b u) : FlexiblePlanNarrow b u := by
  obtain ⟨a,w,l,d,c,p,hfund⟩ := hp
  intro h L g hh hd hL hg
  exact ⟨a,w,l,d,c,p,hfund h L g hh hd
    ((Nat.mul_le_mul_right b (Nat.le_add_right ..)).trans hd)
    (Nat.lt_succ_of_le hL) (Nat.zero_le g) hg⟩

def FlexibleNarrowCoverage (b u i j g₀ g₁ : ℕ) :=
    ∀ h L g,h≤1007 → (131071+h)*b≤L → i≤L → L<j → g₀≤g → g≤g₁ →
      ∃ a w l d c,Narrow b u a w l d c ∧ FundsB b u a w w w u u l d c g L h

theorem FlexibleNarrowCoverage.of_card {b u a w l d c i j g₀ g₁ : ℕ}
    (p : Narrow b u a w l d c) (h : Bevel.Coverage b u a w w w u u l d c i j g₀ g₁) :
    FlexibleNarrowCoverage b u i j g₀ g₁ :=
  fun h₀ L g hh hd hi hj hg hk => ⟨a,w,l,d,c,p,h h₀ L g hh hd hi hj hg hk⟩

theorem FlexibleNarrowCoverage.join {b u i j k g₀ g₁ : ℕ}
    (h₀ : FlexibleNarrowCoverage b u i j g₀ g₁) (h₁ : FlexibleNarrowCoverage b u j k g₀ g₁) :
    FlexibleNarrowCoverage b u i k g₀ g₁ := by
  intro h L g hh hd hi hk hg ht
  by_cases hj : L<j
  · exact h₀ h L g hh hd hi hj hg ht
  exact h₁ h L g hh hd (by omega) hk hg ht

theorem FlexibleNarrowCoverage.stack {b u i j g₀ g₁ g₂ : ℕ}
    (h₀ : FlexibleNarrowCoverage b u i j g₀ g₁) (h₁ : FlexibleNarrowCoverage b u i j (g₁+1) g₂) :
    FlexibleNarrowCoverage b u i j g₀ g₂ := by
  intro h L g hh hd hi hj hg ht
  by_cases hk : g≤g₁
  · exact h₀ h L g hh hd hi hj hg hk
  exact h₁ h L g hh hd hi hj (by omega) ht

theorem FlexibleNarrowCoverage.complete {b u : ℕ}
    (p : FlexibleNarrowCoverage b u (131071*b) ((b+u)*178344+1) 0 u) :
    FlexiblePlanNarrow b u := by
  intro h L g hh hd hL hg
  exact p h L g hh hd ((Nat.mul_le_mul_right b (Nat.le_add_right ..)).trans hd)
    (Nat.lt_succ_of_le hL) (Nat.zero_le g) hg

end Aster71.Swell
end

section
set_option autoImplicit false
namespace Aster71.Swell
open Bevel

def FlexiblePlanB (b u : ℕ) := ∀ h L g,h≤1007 → (131071+h)*b≤L →
    L≤(b+u)*178344 → g≤u →
    ∃ a w l d c,Card b u a w l d c ∧
      FundsB b u a w w w u u l d c g L h

theorem flexible_of_planB {b u : ℕ} (hp : PlanB b u) : FlexiblePlanB b u := by
  obtain ⟨a,w,l,d,c,p,hfund⟩ := hp
  intro h L g hh hd hL hg
  exact ⟨a,w,l,d,c,p,hfund h L g hh hd
    ((Nat.mul_le_mul_right b (Nat.le_add_right ..)).trans hd)
    (Nat.lt_succ_of_le hL) (Nat.zero_le g) hg⟩

def FlexibleCoverage (b u i j g₀ g₁ : ℕ) :=
    ∀ h L g,h≤1007 → (131071+h)*b≤L → i≤L → L<j → g₀≤g → g≤g₁ →
      ∃ a w l d c,Card b u a w l d c ∧ FundsB b u a w w w u u l d c g L h

theorem FlexibleCoverage.of_card {b u a w l d c i j g₀ g₁ : ℕ}
    (p : Card b u a w l d c) (h : Bevel.Coverage b u a w w w u u l d c i j g₀ g₁) :
    FlexibleCoverage b u i j g₀ g₁ :=
  fun h₀ L g hh hd hi hj hg hk => ⟨a,w,l,d,c,p,h h₀ L g hh hd hi hj hg hk⟩

theorem FlexibleCoverage.join {b u i j k g₀ g₁ : ℕ}
    (h₀ : FlexibleCoverage b u i j g₀ g₁) (h₁ : FlexibleCoverage b u j k g₀ g₁) :
    FlexibleCoverage b u i k g₀ g₁ := by
  intro h L g hh hd hi hk hg ht
  by_cases hj : L<j
  · exact h₀ h L g hh hd hi hj hg ht
  exact h₁ h L g hh hd (by omega) hk hg ht

theorem FlexibleCoverage.stack {b u i j g₀ g₁ g₂ : ℕ}
    (h₀ : FlexibleCoverage b u i j g₀ g₁) (h₁ : FlexibleCoverage b u i j (g₁+1) g₂) :
    FlexibleCoverage b u i j g₀ g₂ := by
  intro h L g hh hd hi hj hg ht
  by_cases hk : g≤g₁
  · exact h₀ h L g hh hd hi hj hg hk
  exact h₁ h L g hh hd hi hj (by omega) ht

theorem FlexibleCoverage.complete {b u : ℕ}
    (p : FlexibleCoverage b u (131071*b) ((b+u)*178344+1) 0 u) :
    FlexiblePlanB b u := by
  intro h L g hh hd hL hg
  exact p h L g hh hd ((Nat.mul_le_mul_right b (Nat.le_add_right ..)).trans hd)
    (Nat.lt_succ_of_le hL) (Nat.zero_le g) hg

end Aster71.Swell
end

section
section BevelHaltProof
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel

theorem Trace.haltFlexibleB (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (hp : FlexiblePlanB H.totalDegree (Raw.index H)) : False := by
  let d := 131071+D.natDegree
  have hd : d≤132078 := (Nat.add_le_add_left τ.short 131071).trans (by decide)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178344 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le (hd.trans (by decide)) τ.fits).le
  have ⟨hlo,hhi⟩ := slope_range H
  obtain ⟨a,w,l,d₀,c,p,L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ :=
    hp D.natDegree (altitude d H) (topSlope H-H.totalDegree) τ.short
      (altitude_degree d hh.prime.ne_zero) hL (by omega)
  rw [Nat.add_sub_of_le hlo] at hS hS'
  have hq := (Banner.width_bound (toE H)).trans hh.full.index.le
  obtain ⟨r,hr,hs⟩ := p.supply _ (full_width hh hu) hq
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateFull hh.toAtom τ.positive
    (Bevel.index_caps H).1 le_rfl (Bevel.index_caps H).2 le_rfl hS hS'
    (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr
  obtain ⟨table⟩ := g.table
  exact rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
    ρ h₀ hroof p.toBasics (hs n hn) τ.short he
    (fun z hz i j h₁ h₂ => τ.further hh hu hμ hφ hallow hy hz h₁ h₂)


end Aster71.Swell
end
end BevelHaltProof
end
end
end UnitFlexibleHalt

section UnitSevenPair
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace Aster71.Swell
open Finset DoubleCut
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z χ : ℕ}
  {cuts : List ℕ} {xs : List Node}

def pairPlan (b u q a w z p : ℕ) (cuts : List ℕ) : RowPlan where
  eval := fun t => clearRow a w z p 3 0 t-clearRow (a-b) (w-u) (z-2) (p-3) 3 q t
  stride := 6
  valid := fun i j => threeInterval w z p 0 i j && threeInterval (w-u) (z-2) (p-3) q i j
  breaks := cuts

def PairOrdered (b u q a w z p : ℕ) := ∀ t : ℕ,
  (rowC (a-b) (w-u) (z-2) (p-3) 3 q t).card ≤ (rowC a w z p 3 0 t).card

theorem pairPlan_sound (ha : WindowFit a w z p)
    (ht : WindowFit (a-b) (w-u) (z-2) (p-3))
    (ho : PairOrdered b u q a w z p) :
    (pairPlan b u q a w z p cuts).Sound (incrementC a w z p 3 b u q) := by
  constructor
  · exact Nat.zero_lt_succ _
  · intro t
    simp only [pairPlan,incrementC,Nat.cast_sub (ho t),mul_sub,clearRow]
    simp only [
      DoubleCut.volume_eq ha.cap.tall (Or.inr rfl : 3=2 ∨ 3=3),
      DoubleCut.volume_eq ht.cap.tall (Or.inr rfl : 3=2 ∨ 3=3)]
  · intro i j hh
    simp only [pairPlan,Bool.and_eq_true] at hh ⊢
    exact (three_series ha hh.1).sub (three_series ht hh.2)

namespace Affine
open Banner

structure CardPair (χ b u q a w z p l e c : ℕ) : Prop extends Basics (lane χ) b u a w l e where
  supply : PairOrdered b u q a w z p → ∃ r : ℕ → ℕ,
    (∑ t ∈ range (w+1),DoubleCut.incrementC a w z p 3 b u q t*r t) ≤ c ∧
      ∀ t≤w,Mixed (lane χ) b u a w l e q t (r t)

theorem cardPair (h : pageMix (lane χ) b u a w l e i x xs=true)
    (hq : 0<q) (hu : q≤u) (hn : u≠5)
    (ha : fitD a w z p=true) (ht : fitD (a-b) (w-u) (z-2) (p-3)=true)
    (hs : withinCardCost c ((pairPlan b u q a w z p cuts).scaled w u q 0 i x xs)=true) :
    CardPair χ b u q a w z p l e c := by
  obtain ⟨hb,hc⟩ := page_basic h
  refine ⟨hb,fun ho => ⟨bdr u q i x xs,?_,?_⟩⟩
  · obtain ⟨v,hv,he⟩ := withinCardCost_sound hs
    rw [range_eq_Ico]
    exact (RowPlan.scaled_sound (pairPlan_sound (fitD_sound ha) (fitD_sound ht) ho)
      (Nat.zero_le _) hq hv).trans he
  intro t hh
  simpa only [bdr,radius,if_neg hn,laneStride] using bdr_mix hb.positive hu hh hc

end Affine
end Aster71.Swell

namespace Aster71.Bevel
open Swell

def GapSevenSpan (b u q χ lo hi g : ℕ) :=
  ∀ h L,h≤1007 → (131071+h)*b≤L → lo≤L → L<hi →
    ∃ a w z p l d c, Affine.CardPair χ b u q a w z p l d c ∧
      Tilt.FundsB b u a w z p 2 3 l d c χ g L h

theorem GapSevenSpan.ofCoverage {χ i j g b u q a w z p l d c : ℕ}
    (card : Affine.CardPair χ b u q a w z p l d c)
    (cover : Tilt.Coverage b u a w z p 2 3 l d c χ i j g g) :
    GapSevenSpan b u q χ i j g := by
  intro h L hh hd hi hj
  exact ⟨a,w,z,p,l,d,c,card,cover h L g hh hd hi hj le_rfl le_rfl⟩

theorem GapSevenSpan.join {χ i j k g b u q : ℕ}
    (a : GapSevenSpan b u q χ i j g) (c : GapSevenSpan b u q χ j k g) :
    GapSevenSpan b u q χ i k g := by
  intro h L hh hd hi hk
  rcases lt_or_ge L j with hj | hj
  · exact a h L hh hd hi hj
  · exact c h L hh hd hj hk

def GapSeven (b u q χ : ℕ) :=
  ∀ g≤u, GapSevenSpan b u q χ (131071*b) ((b+u)*178344+1) g

end Aster71.Bevel

namespace Aster71.Bevel
variable {ξ χ : ℕ}
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



variable {L₀ L₁ t₀ : ℕ}

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open Census Koala73.Geometry Koala73.Loom
variable {L : Type} [Field L] [Algebra E L] {φ : MvPolynomial Coord E →ₐ[E] L}

variable {bdr : ℕ → ℕ}


variable [Fintype ι] [CharP k 2130706433]
theorem extraPair (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hZ : Clipped.endWeight H = 2) (hQ : topPair H=3) (hS : topSlope H≤L₁)
    (hs : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
    (hp : ∀ P ∈ shelf k l a w z q₀ L₀,π P ∈ shelf k l a w z q₀ L₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (bal : Savings χ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree L₁ (L₀-L₁) (a-H.totalDegree+(w-Raw.index H)) μ)
    (hφ : principal φ (toE H))
    (hM : Flexible χ ξ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree l a w z q₀ L₀ 2 3 L₁ m e δ c)
    (ht : ∑ t ∈ range (w+1),
      DoubleCut.incrementC a w z q₀ 3 H.totalDegree (Raw.index H) (width (toE H)) t*bdr t ≤ c) :
    ∃ t≤w,∃ y ∈ towerSpace φ pin msg (fun i => payAt m e ξ (μ i)) H D π l a w
      (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
      (bdr t),y ∈ roof φ l a w (t+1) ∧ y≠0 := by
  have hh' := joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
    Raw.index H≤Raw.index H ∧ Clipped.endWeight H≤2 ∧ topPair H≤3 ∧ topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ.le,hQ.le,hS⟩)
  have h₁ := archive_sliding hh hD hM.labels hM.root hM.rest hh' hp hf hc hM.meter bal hM.whole hM.extra
  have hr (t : ℕ) := DoubleCut.roof_incrementC hφ (base_ne hh.prime.ne_zero)
    ((base_degree _).le.trans hM.meter.size) ((base_index _).le.trans hM.meter.width)
    ((DoubleCut.base_top H).trans hZ) hM.meter.cap ((DoubleCut.base_pair H).trans hQ) hM.meter.joint l t
  simp_rw [base_degree,base_index] at hr
  obtain ⟨t,hw,y,hy,hs,hn⟩ := sieveC (project_faithful hφ hh) (Or.inl hZ) (Or.inl hQ) hs store_le
    (DoubleCut.roof_startC φ l a w z q₀ 3) (DoubleCut.roof_monoC φ l a w z q₀ 3)
    (fun _ => DoubleCut.roof_finiteC) (fun t _ => hr t)
    (fun P hP => DoubleCut.project_capC φ (palette_mono le_rfl (fun _ h => (caps.mp (stock_le h)).1) (store_le hP))) ht h₁
  refine ⟨t,hw,y,?_,?_,hn⟩
  · refine Submodule.span_mono (Set.image_mono ?_) hy
    intro P h
    exact ⟨store_sub h.1,h.2⟩
  refine (Banner.palette_mono le_rfl (Submodule.map_mono ?_)) hs
  intro F hF
  refine Banner.tail_mem.mpr fun x hx => ?_
  obtain ⟨h₁,h₂,_,_,h₃⟩ := DoubleCut.strip_memC.mp (DoubleCut.tail_memC.mp hF x hx)
  exact Banner.strip_mem.mpr ⟨h₁,h₂,h₃⟩

end Aster71.Bevel

namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel


theorem seven_pair (hu : Raw.index H=7) (hq : Banner.width (toE H)=7) :
    DoubleCut.topPair H=3 := by
  have hhi : DoubleCut.topPair H≤3 := by
    refine Finset.sup_le fun x hx => ?_
    have hh : Contact.ord x ≤ 7 := (show Contact.ord x ≤ Raw.index H from
      Finset.le_sup (f:=Finsupp.weight Fin.val) hx).trans hu.le
    rw [DoubleCut.tag_eq]
    rw [ord_eq] at hh
    omega
  by_contra he
  have hsmall : Banner.width (toE H)≤6 := by
    refine Finset.sup_le fun x hx => ?_
    have hv := (Koala73.Loom.highest DoubleCut.tag (toE H) x hx)
    change Finsupp.weight DoubleCut.tag x ≤ DoubleCut.topPair (toE H) at hv
    rw [DoubleCut.base_pair,DoubleCut.tag_eq] at hv
    change Banner.tail x ≤ 6
    rw [Banner.tail_eq]
    omega
  omega

theorem Trace.gapSeven {q χ : ℕ} (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (hq : Banner.width (toE H)=q) (hp₃ : DoubleCut.topPair H=3) (htop : Clipped.endWeight H = 2)
    (hi : Raw.index H=6 ∨ Raw.index H=7) (hb : 8≤H.totalDegree)
    (hgate : floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H))
    (hm : χ=30+2*(Raw.index H-6) ∨ χ=31+2*(Raw.index H-6))
    (hinc : Affine.budget (Affine.lane χ) H.totalDegree (Raw.index H)<(hits fam jets H).card)
    (hg : χ%2=1 → ∃ z ∈ fam.labels, eval (jets z) (toE H) ≠ 0)
    (hp : Bevel.GapSeven H.totalDegree (Raw.index H) q χ)
    (hbig : Raw.index H=6 → 12≤H.totalDegree := by omega) : False := by
  let d := 131071+D.natDegree
  have hd : d≤132078 := (Nat.add_le_add_left τ.tight 131071).trans (by decide)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178344 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le hd τ.fits).le
  have hG := slope_range H
  have hfloor := altitude_degree d hh.prime.ne_zero
  have hleft : 131071*H.totalDegree≤altitude d H :=
    (Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hfloor
  obtain ⟨a,w,z₀,p₀,l,d₀,c,p,hfund⟩ :=
    hp (topSlope H-H.totalDegree) (by omega)
      D.natDegree (altitude d H) τ.tight hfloor hleft (Nat.lt_succ_of_le hL)
  obtain ⟨L₀,L₁,m,e,δ,ξ,hS,hS',he,hopt,hallow,hF⟩ := hfund
  rw [Nat.add_sub_of_le hG.1] at hS hS'
  have hξ : ξ=0 := by omega
  subst ξ
  simp only [Nat.mul_zero,Nat.add_zero] at he
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  have ho : PairOrdered H.totalDegree (Raw.index H) q a w z₀ p₀ := by
    intro t
    have hv := (DoubleCut.view_incrementC hφ (base_ne hh.prime.ne_zero)
      ((base_degree _).le.trans hF.meter.size) ((base_index _).le.trans hF.meter.width)
      ((DoubleCut.base_top H).trans htop) hF.meter.cap ((DoubleCut.base_pair H).trans hp₃) hF.meter.joint t).2
    rw [base_degree,base_index] at hv
    rw [←hq]
    exact hv
  obtain ⟨r,hr,hs⟩ := p.supply ho
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.extraPair hh.toAtom τ.positive htop hp₃ hS hS'
    (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index
      (τ.spill_reserve hi hb hm hg hμ hS') hφ hF (by rw [hq];exact hr)
  have hoff : (fun i => payAt m e 0 (μ i)) = fun i => m-e*μ i := by
    funext i
    simp [payAt,Sprig.supplement]
  rw [hoff] at hy
  obtain ⟨table⟩ := g.table
  exact rejectBExtra (χ:=χ) hh.full table hh.large hgate hinc hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
    ρ h₀ hroof p.toBasics (by rw [hq]; exact hs n hn) τ.tight he
    (fun z hz i j h₁ h₂ => τ.further hh hu hμ hφ hallow hy hz h₁ h₂)


end Aster71.Swell
end
end UnitSevenPair

section UnitQuadraticJoint16
set_option maxHeartbeats 26000000
set_option maxRecDepth 38000
namespace Aster71.Bevel
private theorem part_30_0_0 : Tilt.Coverage 16 6 374639 156181 26440 64878 2 3 2848830 4046 328106334476484489260767 30 2097136 2911592 0 0 :=
  Tilt.agree (xs:=[⟨346460,5553,2237008,476468757388486029961,41274,0,0,0,0,0,0⟩,⟨350036,5551,2352701,488674200372318821633,40045,0,0,0,0,0,0⟩,⟨351205,5376,2469584,500740548443622386544,34356,0,0,0,0,0,0⟩,⟨352530,5246,2576978,511821638899576199855,32483,0,0,0,0,0,0⟩,⟨354806,5203,2676661,522472499338679396315,5202,0,0,0,0,0,0⟩,⟨356785,5113,2793614,534191930518261790612,39327,0,0,0,0,0,0⟩,⟨358343,5003,2911591,546555634931211691665,31739,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem part_30_0_7 : Tilt.Coverage 16 6 374639 156181 26440 64878 2 3 2848830 4046 328106334476484489260767 30 2911592 3791491 0 0 :=
  Tilt.agree (xs:=[⟨361240,4978,3030216,559029605001353428689,27968,0,0,0,0,0,0⟩,⟨363532,4918,3150854,571591386486125966540,26006,0,0,0,0,0,0⟩,⟨364433,4785,3273302,584315096945502684070,3096,0,0,0,0,0,0⟩,⟨367077,4745,3400644,597504121007256993155,25242,0,0,0,0,0,0⟩,⟨370153,4728,3529043,610849772244615939580,32227,0,0,0,0,0,0⟩,⟨372034,4654,3657961,624455836283654417788,13847,0,0,0,0,0,0⟩,⟨371774,4480,3791490,637965786154149303851,25162,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem part_30_0_14 : Tilt.Coverage 16 6 374639 156181 26440 64878 2 3 2848830 4046 328106334476484489260767 30 3791491 3923569 0 0 :=
  Tilt.agree (xs:=[⟨374030,4440,3916663,651129814683101321988,2397,0,0,0,0,0,0⟩,⟨366022,4046,3923568,653906963936904206970,16,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem part_30_1_0 : Tilt.Coverage 16 6 374639 156181 26440 64878 2 3 2848830 4046 328106334476484489260767 30 2097136 2921475 1 1 :=
  Tilt.agree (xs:=[⟨345816,5523,2228622,475529346057814505795,43605,0,0,0,0,0,0⟩,⟨349662,5538,2346291,488033877722465039653,39587,0,0,0,0,0,0⟩,⟨351198,5387,2464214,500235657563645346761,32835,0,0,0,0,0,0⟩,⟨352481,5248,2574313,511365326193375364229,43108,0,0,0,0,0,0⟩,⟨356290,5279,2687579,523646782388851640518,26144,0,0,0,0,0,0⟩,⟨357608,5142,2806134,535644999337318247861,36604,0,0,0,0,0,0⟩,⟨358587,5001,2921474,547716887207240229085,22704,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem part_30_1_7 : Tilt.Coverage 16 6 374639 156181 26440 64878 2 3 2848830 4046 328106334476484489260767 30 2921475 3800029 1 1 :=
  Tilt.agree (xs:=[⟨361572,4983,3039009,560103994365248580817,16,0,0,0,0,0,0⟩,⟨363721,4908,3164235,572811254390859726394,35799,0,0,0,0,0,0⟩,⟨364746,4793,3279405,584907871807077347591,21795,0,0,0,0,0,0⟩,⟨368474,4809,3406565,598361948593909095727,8088,0,0,0,0,0,0⟩,⟨369063,4664,3536437,611658695506188932638,10928,0,0,0,0,0,0⟩,⟨370912,4587,3668456,625257564279252237179,25287,0,0,0,0,0,0⟩,⟨373175,4535,3800028,639097932457525600404,16,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem part_30_1_14 : Tilt.Coverage 16 6 374639 156181 26440 64878 2 3 2848830 4046 328106334476484489260767 30 3800029 3923569 1 1 :=
  Tilt.agree (xs:=[⟨370655,4279,3923568,651699656182218101198,27556,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem part_30_2_0 : Tilt.Coverage 16 6 374639 156181 26440 64878 2 3 2848830 4046 328106334476484489260767 30 2097136 2851823 2 2 :=
  Tilt.agree (xs:=[⟨345890,5605,2197686,472475009984208818185,46981,0,0,0,0,0,0⟩,⟨348244,5534,2302332,483332756674815893974,44270,0,0,0,0,0,0⟩,⟨349542,5406,2400767,493469143973923638280,44691,0,0,0,0,0,0⟩,⟨352591,5392,2507951,504795780270980226012,39548,0,0,0,0,0,0⟩,⟨353835,5247,2620826,516445579512752040878,34948,0,0,0,0,0,0⟩,⟨355902,5170,2731845,528053040281940038999,32593,0,0,0,0,0,0⟩,⟨358893,5140,2851822,540530291552451083107,33703,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem part_30_2_7 : Tilt.Coverage 16 6 374639 156181 26440 64878 2 3 2848830 4046 328106334476484489260767 30 2851823 3731662 2 2 :=
  Tilt.agree (xs:=[⟨360360,5022,2972014,553071953671662020377,20909,0,0,0,0,0,0⟩,⟨363582,5014,3091411,565607705392075690374,27573,0,0,0,0,0,0⟩,⟨364963,4900,3214672,578360561305291237118,4919,0,0,0,0,0,0⟩,⟨366246,4785,3340861,591355592830961366167,5915,0,0,0,0,0,0⟩,⟨368391,4720,3468541,604573500956090534121,28542,0,0,0,0,0,0⟩,⟨369940,4628,3598096,618080619989774293785,16825,0,0,0,0,0,0⟩,⟨372538,4587,3731661,631970298303420781750,16,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem part_30_2_14 : Tilt.Coverage 16 6 374639 156181 26440 64878 2 3 2848830 4046 328106334476484489260767 30 3731662 3923569 2 2 :=
  Tilt.agree (xs:=[⟨367947,4268,3822245,641483421942012130917,10865,0,0,0,0,0,0⟩,⟨365442,4046,3923568,651453922567565826246,13430,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem part_30_3_0 : Tilt.Coverage 16 6 374639 156181 26440 64878 2 3 2848830 4046 328106334476484489260767 30 2097136 2856661 3 3 :=
  Tilt.agree (xs:=[⟨345076,5531,2201474,472793776531390860967,47489,0,0,0,0,0,0⟩,⟨348661,5536,2314914,484715574499243896002,45244,0,0,0,0,0,0⟩,⟨349771,5384,2418352,495406008800196622458,38878,0,0,0,0,0,0⟩,⟨353207,5401,2524031,506540133534555614015,41246,0,0,0,0,0,0⟩,⟨353996,5232,2633961,517855185215850161977,35429,0,0,0,0,0,0⟩,⟨355849,5143,2744595,529402108280957684283,27907,0,0,0,0,0,0⟩,⟨359293,5156,2856660,541231204503194278525,25013,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem part_30_3_7 : Tilt.Coverage 16 6 374639 156181 26440 64878 2 3 2848830 4046 328106334476484489260767 30 2856661 3727600 3 3 :=
  Tilt.agree (xs:=[⟨360575,5030,2974834,553351435813305148303,28476,0,0,0,0,0,0⟩,⟨361905,4918,3091865,565538827108747463691,2373,0,0,0,0,0,0⟩,⟨364739,4886,3215843,578417010934755925661,23751,0,0,0,0,0,0⟩,⟨366034,4774,3340748,591214930433995936679,31074,0,0,0,0,0,0⟩,⟨368026,4704,3466662,604451397461945712595,4756,0,0,0,0,0,0⟩,⟨370444,4657,3594697,617764061151809644349,20203,0,0,0,0,0,0⟩,⟨372116,4572,3727599,631527258063793029125,1426,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem part_30_3_14 : Tilt.Coverage 16 6 374639 156181 26440 64878 2 3 2848830 4046 328106334476484489260767 30 3727600 3923569 3 3 :=
  Tilt.agree (xs:=[⟨373577,4479,3864122,645623729497026893298,12135,0,0,0,0,0,0⟩,⟨365665,4046,3923568,652338700406757876585,24602,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem part_30_4_0 : Tilt.Coverage 16 6 374639 156181 26440 64878 2 3 2848830 4046 328106334476484489260767 30 2097136 2806621 4 4 :=
  Tilt.agree (xs:=[⟨344824,5511,2201480,472805791904920519458,49783,0,0,0,0,0,0⟩,⟨347508,5507,2290018,482274687603605839679,30308,0,0,0,0,0,0⟩,⟨349111,5419,2380713,491538426328946348175,45321,0,0,0,0,0,0⟩,⟨352110,5398,2489222,503013334439112013050,29196,0,0,0,0,0,0⟩,⟨353453,5280,2591253,513614599266776993294,16,0,0,0,0,0,0⟩,⟨354925,5178,2693908,524202515796038689942,26575,0,0,0,0,0,0⟩,⟨357510,5135,2806620,535854910826049626820,31466,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem part_30_4_7 : Tilt.Coverage 16 6 374639 156181 26440 64878 2 3 2848830 4046 328106334476484489260767 30 2806621 3668159 4 4 :=
  Tilt.agree (xs:=[⟨360247,5104,2919568,547804236512911596471,20891,0,0,0,0,0,0⟩,⟨362293,5021,3041261,560376349304883152778,15787,0,0,0,0,0,0⟩,⟨363586,4899,3165220,573091383407587504129,26881,0,0,0,0,0,0⟩,⟨364621,4772,3289371,585943347162382362844,14115,0,0,0,0,0,0⟩,⟨368108,4778,3415311,599195529942825120217,17425,0,0,0,0,0,0⟩,⟨368974,4659,3536876,611693523769740248962,18002,0,0,0,0,0,0⟩,⟨370696,4577,3668158,625236394101888730574,25968,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem part_30_4_14 : Tilt.Coverage 16 6 374639 156181 26440 64878 2 3 2848830 4046 328106334476484489260767 30 3668159 3923569 4 4 :=
  Tilt.agree (xs:=[⟨372015,4480,3801082,639048376180155969949,20748,0,0,0,0,0,0⟩,⟨370722,4280,3923568,652016611418502236920,11861,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem part_30_5_0 : Tilt.Coverage 16 6 374639 156181 26440 64878 2 3 2848830 4046 328106334476484489260767 30 2097136 2766341 5 5 :=
  Tilt.agree (xs:=[⟨344210,5523,2176771,470339681690588747732,51824,0,0,0,0,0,0⟩,⟨346913,5513,2268230,479871505625172076059,49306,0,0,0,0,0,0⟩,⟨348135,5417,2349483,488355475138149630569,44512,0,0,0,0,0,0⟩,⟨350849,5395,2448955,498747091388901721493,38317,0,0,0,0,0,0⟩,⟨352506,5308,2545525,508873018514297456244,20411,0,0,0,0,0,0⟩,⟨355135,5266,2655220,520263776693224358124,22536,0,0,0,0,0,0⟩,⟨356208,5126,2766340,531676828435585237132,25320,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem part_30_5_7 : Tilt.Coverage 16 6 374639 156181 26440 64878 2 3 2848830 4046 328106334476484489260767 30 2766341 3619018 5 5 :=
  Tilt.agree (xs:=[⟨359863,5150,2879778,543703019347977380190,10199,0,0,0,0,0,0⟩,⟨360710,5002,2996560,555641315281671677321,7718,0,0,0,0,0,0⟩,⟨362308,4905,3114833,567903987115187387507,4603,0,0,0,0,0,0⟩,⟨365217,4880,3237319,580732103075373979612,16,0,0,0,0,0,0⟩,⟨366657,4780,3359736,593252470634602291820,32966,0,0,0,0,0,0⟩,⟨367935,4670,3488765,606637754452024051473,20115,0,0,0,0,0,0⟩,⟨371552,4680,3619017,620417087107776715120,2840,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem part_30_5_14 : Tilt.Coverage 16 6 374639 156181 26440 64878 2 3 2848830 4046 328106334476484489260767 30 3619018 3923569 5 5 :=
  Tilt.agree (xs:=[⟨361706,4201,3619059,621668016692467179306,16,0,0,0,0,0,0⟩,⟨372876,4577,3753083,634193427238329695425,23684,0,0,0,0,0,0⟩,⟨374393,4493,3884320,647797591911592409524,16,0,0,0,0,0,0⟩,⟨365970,4046,3923568,653688013360804926205,16,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem part_30_6_0 : Tilt.Coverage 16 6 374639 156181 26440 64878 2 3 2848830 4046 328106334476484489260767 30 2097136 2657953 6 6 :=
  Tilt.agree (xs:=[⟨342783,5492,2142992,466926160982321123897,48998,0,0,0,0,0,0⟩,⟨344874,5553,2186080,471471939228460532899,48290,0,0,0,0,0,0⟩,⟨347097,5523,2269979,480220027884486000619,26635,0,0,0,0,0,0⟩,⟨348685,5462,2347695,488292205928988475931,46411,0,0,0,0,0,0⟩,⟨350831,5391,2450212,498949148031207910450,2065,0,0,0,0,0,0⟩,⟨351584,5240,2547791,508990696925412510003,12119,0,0,0,0,0,0⟩,⟨355064,5256,2657952,520544249207202925406,564,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem part_30_6_7 : Tilt.Coverage 16 6 374639 156181 26440 64878 2 3 2848830 4046 328106334476484489260767 30 2657953 3494546 6 6 :=
  Tilt.agree (xs:=[⟨356153,5119,2768271,531875600324529777497,24542,0,0,0,0,0,0⟩,⟨359562,5129,2881296,543817656306417631627,5828,0,0,0,0,0,0⟩,⟨361059,5017,2999865,556016770656679546405,16,0,0,0,0,0,0⟩,⟨362243,4892,3120865,568496078763572820407,16,0,0,0,0,0,0⟩,⟨364821,4851,3242395,581218349319879120863,11739,0,0,0,0,0,0⟩,⟨366482,4762,3366059,593995555454454572456,9043,0,0,0,0,0,0⟩,⟨368563,4694,3494545,607337150347500078033,984,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem part_30_6_14 : Tilt.Coverage 16 6 374639 156181 26440 64878 2 3 2848830 4046 328106334476484489260767 30 3494546 3923569 6 6 :=
  Tilt.agree (xs:=[⟨371244,4659,3623751,620870194348603558970,5851,0,0,0,0,0,0⟩,⟨374153,4643,3748114,633987873676077082904,16,0,0,0,0,0,0⟩,⟨373935,4480,3877498,646998578911022503735,27663,0,0,0,0,0,0⟩,⟨366088,4046,3923568,654168546437386082876,22615,0,0,0,0,0,0⟩]) (by decide +kernel)
theorem cover16_30 : Tilt.Coverage 16 6 374639 156181 26440 64878 2 3 2848830 4046 328106334476484489260767 30 (16*131071) (22*178344+1) 0 6 := (Tilt.Coverage.stack (Tilt.Coverage.stack (Tilt.Coverage.join part_30_0_0 (Tilt.Coverage.join part_30_0_7 part_30_0_14)) (Tilt.Coverage.stack (Tilt.Coverage.join part_30_1_0 (Tilt.Coverage.join part_30_1_7 part_30_1_14)) (Tilt.Coverage.join part_30_2_0 (Tilt.Coverage.join part_30_2_7 part_30_2_14)))) (Tilt.Coverage.stack (Tilt.Coverage.stack (Tilt.Coverage.join part_30_3_0 (Tilt.Coverage.join part_30_3_7 part_30_3_14)) (Tilt.Coverage.join part_30_4_0 (Tilt.Coverage.join part_30_4_7 part_30_4_14))) (Tilt.Coverage.stack (Tilt.Coverage.join part_30_5_0 (Tilt.Coverage.join part_30_5_7 part_30_5_14)) (Tilt.Coverage.join part_30_6_0 (Tilt.Coverage.join part_30_6_7 part_30_6_14)))))
private theorem part_31_0_0 : Tilt.Coverage 16 6 379535 158201 27172 65518 2 3 2472257 4098 354508771906364479788792 31 2097136 2813871 0 0 :=
  Tilt.agree (xs:=[⟨349375,5609,2192485,497994277210264479257,40240,13,9462989302119235,4547934086632141,0,0,0⟩,⟨353067,5635,2298982,509898924709854762581,37235,0,0,0,0,0,0⟩,⟨354233,5494,2397029,520620184502581585069,35649,0,0,0,0,0,0⟩,⟨357220,5490,2495825,531514505220919171969,38784,14,22138868931698853,83693005032781,0,0,0⟩,⟨357420,5294,2596405,542584869327413880614,30587,15,166116174631920421,49905698139712878,0,0,0⟩,⟨360912,5317,2702370,554121064809343412426,41935,0,0,0,0,0,0⟩,⟨362440,5205,2813870,566623469561402998137,21885,16,46847736624587008,7082989476695562,0,0,0⟩]) (by decide +kernel)
private theorem part_31_0_7 : Tilt.Coverage 16 6 379535 158201 27172 65518 2 3 2472257 4098 354508771906364479788792 31 2813871 3656239 0 0 :=
  Tilt.agree (xs:=[⟨363554,5075,2926286,578770461761364044613,31344,17,19240850608077467,7748041808661932,0,0,0⟩,⟨367622,5123,3040020,591670715456858414726,22510,0,0,0,0,0,0⟩,⟨368215,4966,3158897,604281692282758032759,35880,18,48063657537614303,9404851201598837,0,0,0⟩,⟨369171,4838,3278940,617576329972183870329,27025,19,39823133392890938,16649078854855633,0,0,0⟩,⟨373006,4863,3402458,631420420741861632354,20429,0,0,0,0,0,0⟩,⟨373956,4738,3529203,645193702506491238700,23302,20,87662374280199183,12599392989177950,0,0,0⟩,⟨375255,4638,3656238,659180725645758617636,3423,21,14138356605636883,4799330905567946,0,0,0⟩]) (by decide +kernel)
private theorem part_31_0_14 : Tilt.Coverage 16 6 379535 158201 27172 65518 2 3 2472257 4098 354508771906364479788792 31 3656239 3923569 0 0 :=
  Tilt.agree (xs:=[⟨378148,4617,3784805,673400676255181303837,21109,0,0,0,0,0,0⟩,⟨378426,4484,3909498,686984428278778373638,20910,22,347538657097487781,18653369542547809,0,0,0⟩,⟨370337,4098,3923568,688835262376213658344,16,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem part_31_1_0 : Tilt.Coverage 16 6 379535 158201 27172 65518 2 3 2472257 4098 354508771906364479788792 31 2097136 2786465 1 1 :=
  Tilt.agree (xs:=[⟨349349,5619,2187675,497356322884830500369,48195,0,0,0,0,0,0⟩,⟨352737,5647,2283576,508031134481385629161,47907,0,0,0,0,0,0⟩,⟨353529,5500,2371539,517652861505761892267,45372,0,0,0,0,0,0⟩,⟨356056,5466,2469018,528709348414845680133,28009,14,67807975022986655,7190422400241787,0,0,0⟩,⟨357167,5331,2569888,539701367317553012348,27403,0,0,0,0,0,0⟩,⟨360494,5339,2677081,551464416532349042896,38374,0,0,0,0,0,0⟩,⟨361783,5214,2786464,563496916064689836269,30627,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem part_31_1_7 : Tilt.Coverage 16 6 379535 158201 27172 65518 2 3 2472257 4098 354508771906364479788792 31 2786465 3610869 1 1 :=
  Tilt.agree (xs:=[⟨364550,5192,2893496,575537297762952981982,20639,0,0,0,0,0,0⟩,⟨365620,5066,3004285,587621565159580856541,16,17,117663720074003769,12371693101500571,0,0,0⟩,⟨367696,4997,3120491,600235074061528531109,31502,0,0,0,0,0,0⟩,⟨370455,4967,3238664,613500546033482455865,10346,0,0,0,0,0,0⟩,⟨371859,4862,3361103,626845927992536385394,3895,19,22279347497604455,2331502303702480,0,0,0⟩,⟨372710,4734,3485293,640256256550812623306,28924,20,57539138804663374,17907889242767603,0,0,0⟩,⟨376085,4736,3610868,654404646572306082997,5730,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem part_31_1_14 : Tilt.Coverage 16 6 379535 158201 27172 65518 2 3 2472257 4098 354508771906364479788792 31 3610869 3923569 1 1 :=
  Tilt.agree (xs:=[⟨377448,4638,3740547,668566770170607413080,1466,21,110868631426673049,1978044850092124,0,0,0⟩,⟨378349,4524,3871486,682852003399573377002,10459,22,126269235128471414,25086800781101410,0,0,0⟩,⟨370325,4098,3923568,688778683606001631251,8624,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem part_31_2_0 : Tilt.Coverage 16 6 379535 158201 27172 65518 2 3 2472257 4098 354508771906364479788792 31 2097136 2710359 2 2 :=
  Tilt.agree (xs:=[⟨348220,5598,2160096,494448135206470781988,45791,13,12779537250033805,7720840421719947,0,0,0⟩,⟨351143,5616,2245830,503876808392428490672,46497,13,16428853071493253,4552554110791827,0,0,0⟩,⟨352466,5540,2319864,512098950652038594473,44725,0,0,0,0,0,0⟩,⟨354328,5470,2410848,522302524237374914606,22516,0,0,0,0,0,0⟩,⟨357455,5487,2504852,532598682376637280411,40069,0,0,0,0,0,0⟩,⟨358516,5342,2609528,543838028352846274202,44806,15,5041901482309832,1262321770046077,0,0,0⟩,⟨360207,5256,2710358,555225940560223822034,29981,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem part_31_2_7 : Tilt.Coverage 16 6 379535 158201 27172 65518 2 3 2472257 4098 354508771906364479788792 31 2710359 3522098 2 2 :=
  Tilt.agree (xs:=[⟨362982,5223,2822515,567579847116031716701,28270,0,0,0,0,0,0⟩,⟨364644,5134,2929977,579498003589874886713,18079,0,0,0,0,0,0⟩,⟨367513,5116,3040444,591687904300660183721,24837,0,0,0,0,0,0⟩,⟨368304,4970,3159510,604506007087798056472,31272,18,20486792603156703,3960844508030654,0,0,0⟩,⟨369442,4854,3277933,617623289664609995169,16,0,0,0,0,0,0⟩,⟨372617,4847,3399533,631131254452091772516,2494,0,0,0,0,0,0⟩,⟨374928,4796,3522097,644424751819304328862,35886,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem part_31_2_14 : Tilt.Coverage 16 6 379535 158201 27172 65518 2 3 2472257 4098 354508771906364479788792 31 3522098 3923569 2 2 :=
  Tilt.agree (xs:=[⟨371724,4494,3634786,656602808366112803544,31767,21,605847556429963094,255236024616288239,0,0,0⟩,⟨378473,4660,3761888,670985121069734559576,4322,0,0,0,0,0,0⟩,⟨379478,4550,3893341,685294199876325160929,15796,22,40211552617398355,4636667636742019,0,0,0⟩,⟨370269,4098,3923568,688343352825740700876,32637,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem part_31_3_0 : Tilt.Coverage 16 6 379535 158201 27172 65518 2 3 2472257 4098 354508771906364479788792 31 2097136 2671515 3 3 :=
  Tilt.agree (xs:=[⟨347969,5598,2152101,493580333079676113929,49785,0,0,0,0,0,0⟩,⟨350744,5610,2231920,502728978699641051833,51220,13,17314908188757776,5716857656682445,0,0,0⟩,⟨353067,5619,2305661,510622569072566875237,46437,13,39385361012940335,1924766006228556,0,0,0⟩,⟨353296,5461,2381202,519071966185361855288,4420,14,3294474722307371,1452970125369432,0,0,0⟩,⟨356486,5487,2473363,529162931721250831535,37309,0,0,0,0,0,0⟩,⟨357083,5328,2568550,539634772028367262458,19613,15,2697411304436671,1096996380485509,0,0,0⟩,⟨360495,5350,2671514,551141562350410174526,790,15,11658703993286103,162153758085331,0,0,0⟩]) (by decide +kernel)
private theorem part_31_3_7 : Tilt.Coverage 16 6 379535 158201 27172 65518 2 3 2472257 4098 354508771906364479788792 31 2671515 3478440 3 3 :=
  Tilt.agree (xs:=[⟨361583,5217,2777999,562696256878736445744,21639,0,0,0,0,0,0⟩,⟨365082,5236,2886906,574791514403839913980,33182,0,0,0,0,0,0⟩,⟨366221,5107,3000775,587251707622649671145,23472,0,0,0,0,0,0⟩,⟨366889,4958,3116381,599860415834541253922,16,18,15379644838585926,5503768394289338,0,0,0⟩,⟨370378,4969,3234579,613052458243782943236,1014,0,0,0,0,0,0⟩,⟨371360,4846,3353993,626031851939350014156,12139,19,79875432149910038,10525272570626611,0,0,0⟩,⟨373042,4760,3478439,639691056810427677140,12031,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem part_31_3_14 : Tilt.Coverage 16 6 379535 158201 27172 65518 2 3 2472257 4098 354508771906364479788792 31 3478440 3923569 3 3 :=
  Tilt.agree (xs:=[⟨375471,4716,3603164,653504077687973396097,5543,0,0,0,0,0,0⟩,⟨375965,4598,3715983,665386497648633338806,43683,21,256986886607247617,28665746884470091,0,0,0⟩,⟨378483,4565,3841532,679587227571408568980,19265,0,0,0,0,0,0⟩,⟨370275,4098,3923568,688251278459613143602,39888,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem part_31_4_0 : Tilt.Coverage 16 6 379535 158201 27172 65518 2 3 2472257 4098 354508771906364479788792 31 2097136 2617023 4 4 :=
  Tilt.agree (xs:=[⟨347354,5597,2132901,491561491560181027181,49850,12,613659396673927620,16917863692331218,0,0,0⟩,⟨349217,5602,2190254,497875832097493870584,47144,0,0,0,0,0,0⟩,⟨352037,5620,2272563,506955900809919875488,49739,0,0,0,0,0,0⟩,⟨351975,5450,2342883,514619398501581360722,47522,14,8372422095373997,4916351510647603,0,0,0⟩,⟨355126,5483,2430973,524592260618185853273,21815,0,0,0,0,0,0⟩,⟨358008,5491,2520951,534616456471265549456,29619,0,0,0,0,0,0⟩,⟨358128,5301,2617022,544950289042290584410,29667,15,145938905178796203,32366165425433554,0,0,0⟩]) (by decide +kernel)
private theorem part_31_4_7 : Tilt.Coverage 16 6 379535 158201 27172 65518 2 3 2472257 4098 354508771906364479788792 31 2617023 3408170 4 4 :=
  Tilt.agree (xs:=[⟨361272,5313,2716521,556056394020081622307,31131,0,0,0,0,0,0⟩,⟨363054,5220,2826623,568130854414278994222,9050,0,0,0,0,0,0⟩,⟨363968,5080,2937891,580247634797571804598,12403,0,0,0,0,0,0⟩,⟨366546,5046,3049099,592600011541703879342,9473,0,0,0,0,0,0⟩,⟨368633,4976,3167433,605543973986318449214,16,0,0,0,0,0,0⟩,⟨369929,4868,3286210,618572227683894837092,16,0,0,0,0,0,0⟩,⟨373588,4885,3408169,632119422048741878987,25927,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem part_31_4_14 : Tilt.Coverage 16 6 379535 158201 27172 65518 2 3 2472257 4098 354508771906364479788792 31 3408170 3923569 4 4 :=
  Tilt.agree (xs:=[⟨373955,4735,3531431,645528851762996157836,16,20,96630410450875011,13067060165684006,0,0,0⟩,⟨375940,4668,3658607,659530575833599527776,3724,0,0,0,0,0,0⟩,⟨377525,4587,3785645,673499549757466240917,5931,0,0,0,0,0,0⟩,⟨377629,4447,3910456,687119063793318296525,16,22,504483612026754413,25233417972163405,0,0,0⟩,⟨370657,4098,3923568,690165301093641074836,27256,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem part_31_5_0 : Tilt.Coverage 16 6 379535 158201 27172 65518 2 3 2472257 4098 354508771906364479788792 31 2097136 2485499 5 5 :=
  Tilt.agree (xs:=[⟨348279,5596,2124685,494857234130750411258,52404,12,611945459369752091,36049933353603674,0,0,0⟩,⟨347353,5578,2140293,492434720770187919506,52484,13,22319336392230610,15170429378628760,0,0,0⟩,⟨349021,5590,2188805,497757421873002171135,50409,13,22266529581025478,11013923992854426,0,0,0⟩,⟨351256,5598,2256801,505289023757890353492,48237,13,50148434689003957,11797729933569194,0,0,0⟩,⟨351672,5494,2313910,511617574459807696207,42573,13,467603668415485001,8137542477842111,0,0,0⟩,⟨353687,5460,2394416,520475154496332641432,33324,14,15716006649834118,6139065097591452,0,0,0⟩,⟨356760,5480,2485498,530588076176053135205,38636,14,16523592104632265,713401853333389,0,0,0⟩]) (by decide +kernel)
private theorem part_31_5_7 : Tilt.Coverage 16 6 379535 158201 27172 65518 2 3 2472257 4098 354508771906364479788792 31 2485499 3231659 5 5 :=
  Tilt.agree (xs:=[⟨357494,5329,2581811,541127088774976723116,3108,15,9170082616798595,3265449684888961,0,0,0⟩,⟨360990,5361,2682401,552357534993751088605,28800,0,0,0,0,0,0⟩,⟨361811,5208,2790686,564091589404895872691,23174,16,7686416050537591,1841908582544976,0,0,0⟩,⟨364013,5156,2895454,575738671183504700785,16,0,0,0,0,0,0⟩,⟨366081,5089,3006648,587893883398538052668,18808,17,30875104594899229,2968035262266008,0,0,0⟩,⟨368316,5034,3119174,600376379381559277029,16519,0,0,0,0,0,0⟩,⟨368789,4887,3231658,612538761111843756217,30030,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem part_31_5_14 : Tilt.Coverage 16 6 379535 158201 27172 65518 2 3 2472257 4098 354508771906364479788792 31 3231659 3923569 5 5 :=
  Tilt.agree (xs:=[⟨372073,4886,3352174,625940311455840569312,8664,0,0,0,0,0,0⟩,⟨372638,4745,3474400,639206246429516575463,16,0,0,0,0,0,0⟩,⟨375079,4706,3596067,652696682044848786098,16,0,0,0,0,0,0⟩,⟨377427,4657,3724292,666745399207147449401,21369,21,11566639578127219,923587416264949,0,0,0⟩,⟨378686,4559,3854588,681035635072724204932,11705,0,0,0,0,0,0⟩,⟨370206,4098,3923568,688261219394769446691,498,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem part_31_6_0 : Tilt.Coverage 16 6 379535 158201 27172 65518 2 3 2472257 4098 354508771906364479788792 31 2097136 2209455 6 6 :=
  Tilt.agree (xs:=[⟨347132,5578,2123373,491717669106374774321,52738,12,636588982119248393,40687745648986842,0,0,0⟩,⟨347030,5578,2128971,491390852213493502231,50778,12,646925272727844521,27533513137148137,0,0,0⟩,⟨347012,5579,2129003,491274161834015809640,52704,12,630625181496662270,26762791229821654,0,0,0⟩,⟨347450,5586,2137500,492522675127317247091,52680,12,613858811499231151,6153949572067182,0,0,0⟩,⟨347134,5560,2140351,492538794053570237607,52366,13,68736272809526582,46704763981268632,0,0,0⟩,⟨347948,5577,2159709,494659911013173777492,50201,13,30834619447218535,18674456357188248,0,0,0⟩,⟨349352,5565,2209454,500100550282228019020,51640,13,106927483142375200,44468003682004774,0,0,0⟩]) (by decide +kernel)
private theorem part_31_6_7 : Tilt.Coverage 16 6 379535 158201 27172 65518 2 3 2472257 4098 354508771906364479788792 31 2209455 2807776 6 6 :=
  Tilt.agree (xs:=[⟨352158,5614,2278885,507832411885842626511,49769,0,0,0,0,0,0⟩,⟨351905,5453,2339279,514467706640960222248,16,0,0,0,0,0,0⟩,⟨354453,5452,2423051,523675629206449843281,32323,14,65009648577024862,18293139371048885,0,0,0⟩,⟨357718,5494,2510137,533475080928347088214,16,0,0,0,0,0,0⟩,⟨358057,5317,2606625,543854463200961644411,28877,15,72118059423127724,18854565439468607,0,0,0⟩,⟨359466,5225,2701429,554312072133312627757,16,0,0,0,0,0,0⟩,⟨362086,5194,2807775,566005563776428130294,16,16,77089323352376030,13447638197253431,0,0,0⟩]) (by decide +kernel)
private theorem part_31_6_14 : Tilt.Coverage 16 6 379535 158201 27172 65518 2 3 2472257 4098 354508771906364479788792 31 2807776 3621342 6 6 :=
  Tilt.agree (xs:=[⟨363465,5089,2914989,577751571351578744193,20176,0,0,0,0,0,0⟩,⟨366969,5110,3025086,589988688198587321325,32266,0,0,0,0,0,0⟩,⟨367417,4949,3141051,602599648918476003083,12469,18,76769481518495229,20248103033715357,0,0,0⟩,⟨370042,4917,3257095,615461006561465177744,21039,0,0,0,0,0,0⟩,⟨372437,4871,3375965,628476165778227722485,31387,0,0,0,0,0,0⟩,⟨373482,4753,3500136,642064758279999483874,16493,0,0,0,0,0,0⟩,⟨374265,4634,3621341,655332665723160317496,16,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem part_31_6_21 : Tilt.Coverage 16 6 379535 158201 27172 65518 2 3 2472257 4098 354508771906364479788792 31 3621342 3923569 6 6 :=
  Tilt.agree (xs:=[⟨375990,4575,3735872,667971412345094560916,17239,21,371797926557576078,13263909184137159,0,0,0⟩,⟨379223,4569,3867006,682450623251165103328,10708,0,0,0,0,0,0⟩,⟨370207,4098,3923568,688260654126437513210,16771,0,0,0,0,0,0⟩]) (by decide +kernel)
theorem cover16_31 : Tilt.Coverage 16 6 379535 158201 27172 65518 2 3 2472257 4098 354508771906364479788792 31 (16*131071) (22*178344+1) 0 6 := (Tilt.Coverage.stack (Tilt.Coverage.stack (Tilt.Coverage.join part_31_0_0 (Tilt.Coverage.join part_31_0_7 part_31_0_14)) (Tilt.Coverage.stack (Tilt.Coverage.join part_31_1_0 (Tilt.Coverage.join part_31_1_7 part_31_1_14)) (Tilt.Coverage.join part_31_2_0 (Tilt.Coverage.join part_31_2_7 part_31_2_14)))) (Tilt.Coverage.stack (Tilt.Coverage.stack (Tilt.Coverage.join part_31_3_0 (Tilt.Coverage.join part_31_3_7 part_31_3_14)) (Tilt.Coverage.join part_31_4_0 (Tilt.Coverage.join part_31_4_7 part_31_4_14))) (Tilt.Coverage.stack (Tilt.Coverage.join part_31_5_0 (Tilt.Coverage.join part_31_5_7 part_31_5_14)) (Tilt.Coverage.join (Tilt.Coverage.join part_31_6_0 part_31_6_7) (Tilt.Coverage.join part_31_6_14 part_31_6_21)))))
open Swell
private def nodes16_30 : List Node := [⟨1,28112010⟩,⟨1735,28977503⟩,⟨3470,28977503⟩,⟨5206,28977503⟩,⟨6941,29159694⟩,⟨8676,29593365⟩,⟨10412,30124183⟩,⟨12147,30746495⟩,⟨13882,31455134⟩,⟨15618,32244894⟩,⟨17353,33109101⟩,⟨19088,34042480⟩,⟨20824,35040076⟩,⟨22559,36095435⟩,⟨24294,37204108⟩,⟨26030,38362104⟩,⟨27765,39563762⟩,⟨29500,40805766⟩,⟨31236,42085232⟩,⟨32971,43397384⟩,⟨34706,44739956⟩,⟨36442,46111039⟩,⟨38177,47506609⟩,⟨39912,48925242⟩,⟨41648,50365789⟩,⟨43383,51824797⟩,⟨45118,53301477⟩,⟨46854,54795237⟩,⟨48589,56303042⟩,⟨50324,57824559⟩,⟨52060,59359603⟩,⟨53795,60905433⟩,⟨55531,62462949⟩,⟨57266,64029555⟩,⟨59001,65605418⟩,⟨60737,67190792⟩,⟨62472,68783247⟩,⟨64207,70383143⟩,⟨65943,71990904⟩,⟨67678,73604217⟩,⟨69413,75223583⟩,⟨71149,76849553⟩,⟨72884,78479896⟩,⟨74619,80115219⟩,⟨76355,81756167⟩,⟨78090,83400568⟩,⟨79825,85049109⟩,⟨81561,86702504⟩,⟨83296,88358627⟩,⟨85031,90018224⟩,⟨86767,91682064⟩,⟨88502,93348052⟩,⟨90237,95016981⟩,⟨91973,96735621⟩,⟨93708,98480662⟩,⟨95443,100225785⟩,⟨97179,101971989⟩,⟨98914,103717260⟩,⟨100649,105462599⟩,⟨102385,107209008⟩,⟨104120,108954473⟩,⟨105856,110701002⟩,⟨107591,112446580⟩,⟨109326,114192210⟩,⟨111062,115938896⟩,⟨112797,117684624⟩,⟨114532,119430396⟩,⟨116268,121177218⟩,⟨118003,122923074⟩,⟨119738,124668970⟩,⟨121474,126415909⟩,⟨123209,128161878⟩,⟨124944,129907881⟩,⟨126680,131654924⟩,⟨128415,133400991⟩,⟨130150,135147088⟩,⟨131886,136894221⟩,⟨133621,138640374⟩,⟨135356,140386554⟩,⟨137092,142133767⟩,⟨138827,143879997⟩,⟨140562,145626251⟩,⟨142298,147373534⟩,⟨144033,149119832⟩,⟨145768,150866151⟩,⟨147504,152613497⟩,⟨149239,154359856⟩,⟨150974,156106234⟩,⟨152710,157853636⟩,⟨154445,159600050⟩,⟨156181,161347486⟩]
private theorem jointPlan_30 : Joint16Plan 30 := by
  refine ⟨374639,156181,26440,64878,2848830,4046,328106334476484489260767,cover16_30,?_⟩
  have hp : Affine.pageMix (Affine.lane 30) 16 6 374639 156181 2848830 4046 0 28111519 nodes16_30=true := by decide +kernel
  exact Affine.cardD (cuts:=[6, 79320, 129756]) hp (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
private def nodes16_31 : List Node := [⟨1,31412405⟩,⟨1757,32287170⟩,⟨3515,32287170⟩,⟨5273,32287170⟩,⟨7031,32430364⟩,⟨8788,32826777⟩,⟨10546,33314319⟩,⟨12304,33888828⟩,⟨14062,34545960⟩,⟨15820,35281105⟩,⟨17577,36089029⟩,⟨19335,36965854⟩,⟨21093,37906390⟩,⟨22851,38906002⟩,⟨24609,39960237⟩,⟨26366,41064213⟩,⟨28124,42215196⟩,⟨29882,43408838⟩,⟨31640,44641671⟩,⟨33397,45909759⟩,⟨35155,47211599⟩,⟨36913,48543773⟩,⟨38671,49903810⟩,⟨40429,51289450⟩,⟨42186,52697829⟩,⟨43944,54128675⟩,⟨45702,55579487⟩,⟨47460,57048711⟩,⟨49218,58534934⟩,⟨50975,60036011⟩,⟨52733,61552477⟩,⟨54491,63082416⟩,⟨56249,64624851⟩,⟨58007,66178893⟩,⟨59764,67742836⟩,⟨61522,69317716⟩,⟨63280,70901965⟩,⟨65038,72494958⟩,⟨66795,74095208⟩,⟨68553,75704011⟩,⟨70311,77319973⟩,⟨72069,78942647⟩,⟨73827,80571623⟩,⟨75584,82205587⟩,⟨77342,83846050⟩,⟨79100,85491757⟩,⟨80858,87142408⟩,⟨82616,88797722⟩,⟨84373,90456495⟩,⟨86131,92120375⟩,⟨87889,93788194⟩,⟨89647,95459743⟩,⟨91405,97149524⟩,⟨93162,98915550⟩,⟨94920,100682710⟩,⟨96678,102449991⟩,⟨98436,104217385⟩,⟨100193,105983882⟩,⟨101951,107751487⟩,⟨103709,109519187⟩,⟨105467,111286979⟩,⟨107225,113054858⟩,⟨108982,114821814⟩,⟨110740,116589853⟩,⟨112498,118357967⟩,⟨114256,120126152⟩,⟨116014,121894404⟩,⟨117771,123661714⟩,⟨119529,125430092⟩,⟨121287,127198528⟩,⟨123045,128967020⟩,⟨124803,130735566⟩,⟨126560,132503157⟩,⟨128318,134271803⟩,⟨130076,136040495⟩,⟨131834,137809233⟩,⟨133591,139577007⟩,⟨135349,141345829⟩,⟨137107,143114691⟩,⟨138865,144883591⟩,⟨140623,146652527⟩,⟨142380,148420493⟩,⟨144138,150189498⟩,⟨145896,151958537⟩,⟨147654,153727606⟩,⟨149412,155496706⟩,⟨151169,157264829⟩,⟨152927,159033986⟩,⟨154685,160803170⟩,⟨156443,162572381⟩,⟨158201,164341617⟩]
private theorem jointPlan_31 : Joint16Plan 31 := by
  refine ⟨379535,158201,27172,65518,2472257,4098,354508771906364479788792,cover16_31,?_⟩
  have hp : Affine.pageMix (Affine.lane 31) 16 6 379535 158201 2472257 4098 0 31411914 nodes16_31=true := by decide +kernel
  exact Affine.cardD (cuts:=[6, 81516, 131036]) hp (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
theorem joint16 (χ : ℕ) (h : χ=30 ∨ χ=31) : Joint16Plan χ := by
  rcases h with rfl|rfl
  · exact jointPlan_30
  · exact jointPlan_31
end Aster71.Bevel
end UnitQuadraticJoint16

import ProximityPrize.SubmissionLower.PeakRemainder7114
import ProximityPrize.SubmissionLower.LinearGraph
set_option Elab.async false
set_option linter.all false
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option linter.all false
set_option autoImplicit false
namespace Aster71.Swell
open Finset
variable {a b c d e i l q u w x : ℕ} {xs : List Node}

/-- A nonzero mixed derivative assures multiplicity two for the linear case. -/
def NarrowOffer (b u a w l e q t r : ℕ) :=
  (∃ (k:ℕ) (y:ℚ), q*t<12*(k+1) ∧ y<r+1 ∧ Offer b u a w l e k y) ∨
  (∃ (k:ℕ) (y:ℚ), q*t<12*(k+1) ∧ y<r+1 ∧ OfferF b u a w l e k y)

theorem narrow_mix {t : ℕ} (he : 0<e) (hq : q≤u) (ht : t≤w)
    (h : chainMix b u a w l e i x xs=true) :
    NarrowOffer b u a w l e q t (bdr 5 q i x xs t) := by
  have hm : q*t/12 ≤ u*w/(6*radius u) := by
    have hmul := Nat.mul_le_mul hq ht
    unfold radius
    split <;> omega
  obtain ⟨s,z,hs,hz,hh⟩ := march_mix he hm h
  have hx : q*t < 12*(s+1) := by omega
  exact hh.imp (fun h => ⟨s,z,hx,hz,h⟩) (fun h => ⟨s,z,hx,hz,h⟩)

/-- Use the measured width and multiplicity two when bounding sample costs. -/
structure NarrowFour (b u a w l e c : ℕ) : Prop extends Basics b u a w l e where
  supply : ∀ q, 5≤q → q≤u → ∃ r : ℕ → ℕ,
    (∑ t ∈ range (w+1),Banner.increment a w b u q t*r t)≤c ∧
      ∀ t≤w, NarrowOffer b u a w l e q t (r t)

def narrowFourCheck (a w b u q i x c : ℕ) (xs : List Node) :=
  match (ordinaryPlan a w b u q).quickList (paidRows a w b u q) w 5 q 0 i x xs with
  | none => false
  | some v => decide (v ≤ c)

theorem narrowFourCard (hp : pageMix b u a w l e i x xs=true)
    (hb : b ≤ a) (hu : u ≤ w) (hd : u ≤ 3*b)
    (hc : ∀ q, 5 ≤ q → q ≤ u → narrowFourCheck a w b u q i x c xs=true) :
    NarrowFour b u a w l e c := by
  obtain ⟨ha,hc'⟩ := page_basic hp
  refine ⟨ha,fun q hq hk => ⟨bdr 5 q i x xs,?_,fun t ht =>
    narrow_mix ha.positive hk ht hc'⟩⟩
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
  exact (RowPlan.quickList_sound (ordinaryPlan_sound ha.large ha.residual hb hu hk he) (paidRows_clear ha.large ha.residual hb hu hk he)
    (Nat.zero_le _) (by omega : 0<q) hv).trans hh


def LinearBand (b u j : ℕ) :=
  ∃ a w l d c, NarrowFour b u a w l d c ∧
    Bevel.Coverage b u a w w w u u l d c (131071*b) j 0 u
end Aster71.Swell
set_option linter.all false
set_option Elab.async false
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
    (hu : Banner.width H*n<6*2*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((cash b u₁:ℚ)+18) < shared l k μ τ (price b u₁ a w)
      (price b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := regular hh g hn hx hp hr hφ hf
  have hv : Plane.Multiplicity φ δ 2 := Plane.linear_multiplicity hφ hf hsep hd htop hmix
  have hv' := hu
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
    (hu : Banner.width H*n<6*2*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((cash b u₁:ℚ)+18) < sharpened l k μ τ (price b u₁ a w)
      (price b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := regular hh g hn hx hp hr hφ hf
  have hv : Plane.Multiplicity φ δ 2 := Plane.linear_multiplicity hφ hf hsep hd htop hmix
  have hv' := hu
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
    (hs : NarrowOffer b u₁ a w l e (Banner.width H) n r)
    (hd : d≤1007) (he : e≤m)
    (ht : ∀z∈clearSet H J I₀,∀ i j : ℕ,47253*j+d*i≤r → hazard u₁*j≤m →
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
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47253:ℕ)≤κ)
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
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47253:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆


end Aster71.Swell
end
end
set_option linter.all false
set_option Elab.async false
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
    (hp : LinearBand H.totalDegree (Raw.index H) j)
    (hj : altitude (131071+D.natDegree) H < j) : False := by
  let d := 131071+D.natDegree
  have ⟨hlo,hhi⟩ := slope_range H
  have hm := altitude_degree d hh.prime.ne_zero
  obtain ⟨a,w,l,d₀,c,p,hfund⟩ := hp
  obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ :=
    hfund D.natDegree (altitude d H) (topSlope H-H.totalDegree) h1007 hm
      ((Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hm) hj (Nat.zero_le _) (by omega)
  rw [Nat.add_sub_of_le hlo] at hS hS'
  have hq := (Banner.width_bound (toE H)).trans hh.full.index.le
  obtain ⟨r,hr,hs⟩ := p.supply _ (Plane.mixed_width hmix) hq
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
end
section
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Aster71.Bevel
open Swell
private def ns_narrow6_17 : List Node := unpackNodes 1 0 10 20 64 1 9771687 0x2056aa4480e2b914ccb10e74cf83575fc7fe446520e740656b4747d8dc915f233245187c01c98b125d17a49f915221295b307e83a5ddaf24475eae91000ce8007479d915c9f46442d2e739d0e3255d6e97b9155ac21d0159071d1a60ea4466e519145099c734facb7458132e44381ac57092bcce858c4191550ee6442076b3a07eaece81eb8839c78090e81d2283a07074ce71b4ed3a069664e81941d39c616a4e8174fb3a058974e71525d3a050170e812cad39c46cb0e8107ef3a03cd34e70e0663a03303ce80b6a739c28a14e8065b73a000000e7000003a000000e80000039c00000e81c7cd3a06f8e0e6 (unpackNodes 115 107311 11 21 42 20941 23200666 0x9e9a2d029e7a65019e7a25019e79d5019e797d019e791d019e78c5019e785d019e975d029e776d019e76ed019e765d019e75c5019e751d019e746d019e739d019e923d029e71cd019e70cd019b0355019a04950199b58501995e150198fd2501989145019836fd0297917d0196f94501964d1d0195896d0194a9dd0193a91d0142f8a2483554d9d3000000002800496034dac9d31a3668e90d2ac876344fb9d333e629d2 ([]))
private theorem card_narrow6_17 : NarrowFour 17 6 153000 69806 681254 1879 7571342544575536482390 := by
  have hp : pageMix 17 6 153000 69806 681254 1879 0 9771195 ns_narrow6_17=true := by decide +kernel
  refine narrowFourCard hp (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 5≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvnarrow6_17_6_0 : Coverage 17 6 153000 69806 69806 69806 6 6 681254 1879 7571342544575536482390 2228207 2390000 0 6 :=
  agree (xs:=[⟨148733,2654,2389999,17796810940569750121,0⟩]) (by decide +kernel)
theorem linear_band_6_17 : LinearBand 17 6 2390000 :=
  ⟨_,_,_,_,_,card_narrow6_17,cvnarrow6_17_6_0⟩
private def ns_narrow7_9 : List Node := unpackNodes 1 0 10 19 64 1 11542612 0x743b789d70829b714e194be48af13da84a6e0b55c8ddc01de27dd9331395ebe1b6bc48b73b01e2278019ca52a72437346cec4f9b96226005ec00652df89f191244e9b9f4db740e2a5de90c89e4dd4b70492906eb28fb13d656789c85750d909fb9ba9f93f13adfb7524f16a1bb211d6278809f131a104370cab91b862664dc2faf26e16f6f36cb23a1b855e08dc294946e13b6736c978e9b848468dc223446d8013600081981b63d694dc1cd566e0d77637064059b82de7cdb1515a6e098af37044431b81ded0db0a3e46e0000037000001b800000db000006e00000370d72b1b86987cda (unpackNodes 110 98813 11 21 42 19870 23047119 0x96c474bf96c3ecbf96c364bf96a35cbe96c22cbf96c17cbf96c0ccbf96a094be96bf2cbf96be4cbf969ddcbe96bc44bf96bb24bf96b9e4bf969914be96b714bf91c3c4bf915024be9119b4bf90bcd4bf905704bf8fc8fcbe8f6bbcbf8ee344bf8e2e24be8da384bf8ce754bf8c146cbf8b09e4be8a1afcbf88ea8cbf878f84bf3d202a2830a601ba000000002447c14c300489ba17ccc0dd0bcf806f2f4e29ba2eea21ba ([]))
private theorem card_narrow7_9 : NarrowFour 9 7 153000 56774 951963 1979 4685944889804527410275 := by
  have hp : pageMix 9 7 153000 56774 951963 1979 0 11542121 ns_narrow7_9=true := by decide +kernel
  refine narrowFourCard hp (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 5≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvnarrow7_9_7_0 : Coverage 9 7 153000 56774 56774 56774 7 7 951963 1979 4685944889804527410275 1179639 1855750 0 7 :=
  agree (xs:=[⟨132237,2392,1427165,10065914522276077911,0⟩,⟨132840,2327,1514535,10277584356407473944,0⟩,⟨133722,2329,1580663,10442700520993475964,0⟩,⟨133793,2264,1632999,10568944761810703594,0⟩,⟨134313,2269,1670124,10660826936879994165,0⟩,⟨134785,2269,1707249,10752518510794958398,0⟩,⟨135288,2272,1744374,10845378880495852137,0⟩,⟨135074,2205,1781499,10934957397059040024,0⟩,⟨135586,2210,1818624,11026302389915939190,0⟩,⟨136046,2210,1855749,11117619091088304940,0⟩]) (by decide +kernel)
private theorem cvnarrow7_9_7_10 : Coverage 9 7 153000 56774 56774 56774 7 7 951963 1979 4685944889804527410275 1855750 1930000 0 7 :=
  agree (xs:=[⟨136528,2212,1892874,11209775215943362778,0⟩,⟨136791,2215,1911437,11256277801739120012,0⟩,⟨137022,2215,1929999,11302559243867380320,0⟩]) (by decide +kernel)
theorem linear_band_7_9 : LinearBand 9 7 1930000 :=
  ⟨_,_,_,_,_,card_narrow7_9,(cvnarrow7_9_7_0.join cvnarrow7_9_7_10)⟩
private def ns_narrow7_10 : List Node := unpackNodes 111 0 9 19 64 1 10234720 0xf30bbbaf2131bbf0901bb5f84e6e8f6cadeed347bbbbeb34b2f6b801e8e97bae72c9bb2e0b200b6cd14ce254fbb86592dd5944a6fdcae7bbd91d5bad6115bbd2563bb52cba6e7b7dedec9e45bb9e0694c2717c00bf979baba4ffbb249c4008f9674cad909bb649aadd41c4e6f9e973bb95eb7ba39aea6f382f66f366686e3510c6f333546e31c4e6f2fd6c6e2e4bc6f2c4b06e2aa586f289286e26d2c6f24aea6e22d526f20a0e6e1eaea6f1c8b86f1a4266e182d46f15d866e13ae86f115046e0a6d06f000006e000006f000006e000006f000006e362866f350e46d (unpackNodes 110 101135 11 21 40 21045 23489296 0x971ce4c496fd1cc396fcb4c396fc54c3971b5cc496fb6cc396faf4c396fa6cc397194cc496f93cc396f894c396f7d4c397168cc496f634c396f54cc396f44cc39712a4c4964c14c392805cc392362cc3920314c4918adcc39127bcc390b9f4c3903ff4c38fd5d4c48f1f4cc38e73fcc38db29cc38cf4a4c48bdd2cc38abee4c33ec91a2b31fb51bc000000002561794e317451bc188d58de0c445870 ([]))
private theorem card_narrow7_10 : NarrowFour 10 7 153000 56968 921777 1871 4578311547822463132559 := by
  have hp : pageMix 10 7 153000 56968 921777 1871 0 10234229 ns_narrow7_10=true := by decide +kernel
  refine narrowFourCard hp (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 5≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvnarrow7_10_7_0 : Coverage 10 7 153000 56968 56968 56968 7 7 921777 1871 4578311547822463132559 1310710 1950000 0 7 :=
  agree (xs:=[⟨133602,2368,1544898,10427360489873352829,0⟩,⟨133614,2268,1615996,10597050024098211102,0⟩,⟨134608,2272,1691075,10783780792153572654,0⟩,⟨135299,2275,1742901,10914175067232330529,0⟩,⟨134984,2209,1770999,10982540665602203559,0⟩,⟨135612,2216,1815749,11093559931909720600,0⟩,⟨136168,2216,1860499,11204726447741236189,0⟩,⟨136747,2218,1905249,11317040152407156029,0⟩,⟨137058,2221,1927624,11373702054593924384,0⟩,⟨137337,2221,1949999,11430130062762173595,0⟩]) (by decide +kernel)
theorem linear_band_7_10 : LinearBand 10 7 1950000 :=
  ⟨_,_,_,_,_,card_narrow7_10,cvnarrow7_10_7_0⟩
private def ns_narrow7_11 : List Node := unpackNodes 113 0 9 19 64 1 11492279 0xf3a9dc5f2059c5f0b15c65f6ba718ef92e3ec645c5bba8d542e96a00e85bdc6e57bbc52d81400b555754dfff9c5851a6e3583a672d9a6dc5d61d3c5d2abbc6ce305c5511c87178a62e3c4fcbc599f87542634601ba487c5b44e7c5233e0008aa1554a73dbc660762e23f0ba729789fc58f039c536d56723519e7133cd4723202071309ea722ec3c712d498722b5f87129ce87227d5e71262e6722427e71226a87220572711e84a721c65c711a7f4721856071165d072142b47112210720fe8c710a40a720000071000007200000710000072000007137422723633070 (unpackNodes 113 102127 11 21 40 21517 24473486 0x9aa694df9a866cde9a85b4de9a84f4de9a8424de9a8344de9a8254de9a8154de9a803cde9a7f0cde9a7dd4de9a7c74de9a7af4de9a795cde9a779cde9a75acde9a7394de9a714cde9a6ebcde9a6bf4de9a68d4de9a655cde96afbcde92e804de9254b4de91ce54df90f924de902b64de8f43b4de8e3d9cde8d13dcde8bc00cde3f0762363243e9c600000000256329543188f9c5189dc8e30c38a872 ([]))
private theorem card_narrow7_11 : NarrowFour 11 7 153000 58245 925562 1665 5214361142612992551860 := by
  have hp : pageMix 11 7 153000 58245 925562 1665 0 11491789 ns_narrow7_11=true := by decide +kernel
  refine narrowFourCard hp (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 5≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvnarrow7_11_7_0 : Coverage 11 7 153000 58245 58245 58245 7 7 925562 1665 5214361142612992551860 1441781 1990000 0 7 :=
  agree (xs:=[⟨134866,2368,1640083,11129522316455167925,0⟩,⟨135372,2313,1719232,11333763904354461297,0⟩,⟨135325,2246,1768162,11462397813175751577,0⟩,⟨136130,2250,1828726,11621336156709268399,0⟩,⟨136942,2254,1889608,11782846069076418815,0⟩,⟨137450,2256,1927999,11885657492731784230,0⟩,⟨137133,2193,1958999,11965496969540825877,0⟩,⟨137515,2193,1989999,12046875875646767198,0⟩]) (by decide +kernel)
theorem linear_band_7_11 : LinearBand 11 7 1990000 :=
  ⟨_,_,_,_,_,card_narrow7_11,cvnarrow7_11_7_0⟩
private def ns_narrow7_12 : List Node := unpackNodes 115 0 9 19 64 1 12038989 0xf52cbcbf3dc3ccf1953cb60410738f5a2e5ede81ccbc4af582ef0c00e9387cce639bcb2dcc400b60c359e078dcb8502ee55844873da39fccd628bcbd28f5cccdee3cb513f87378724e6c4695cb9943f5825d8800b9bb5ccb347fcb2324c0089dc959a5a6bcb5ff76e63e6887396075cb8d6d9cb362247334a10733316c7331836732fb24722e430732c944732adc87328ef6722754c73258307323a907321a20721fde6731dec8731bf347319f2e7317d267215e0c7313cd87311b4a730f868720aa9a730000073000007300000720000073000007337f0a7336e4a71 (unpackNodes 115 103259 11 21 40 21828 25004839 0x9cd84cf09cd794f09cb764ef9cd60cf09cd52cf09cb4d4ef9cd344f09cd234f09cb1a4ef9ccfd4f09cce84f09cada4ef9ccb7cf09caa64ef9cc7f4f09cc5f4f09ca44cef9cc14cf09cbea4f09c9c34ef9c33e4f095b0c4f09511ccef94a154f093e56cef935344f0928eacf09194fcef90ba7cf08fa23cf08e4794ef8cf9f4f03f896a3e329ba9cc000000002592f15831f2e1cc18a5a8e50c3a4873 ([]))
private theorem card_narrow7_12 : NarrowFour 12 7 153000 59085 925158 1781 5649398560880236049442 := by
  have hp : pageMix 12 7 153000 59085 925158 1781 0 12038499 ns_narrow7_12=true := by decide +kernel
  refine narrowFourCard hp (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 5≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvnarrow7_12_7_0 : Coverage 12 7 153000 59085 59085 59085 7 7 925158 1781 5649398560880236049442 1572852 2120000 0 7 :=
  agree (xs:=[⟨136407,2342,1776186,11813890420352202603,0⟩,⟨136697,2275,1852616,12019377736121731683,0⟩,⟨137554,2279,1916308,12195735532630733273,0⟩,⟨137409,2212,1964076,12324981254160470613,0⟩,⟨138111,2218,2014999,12464574452600449695,0⟩,⟨138546,2218,2049999,12560653339391696197,0⟩,⟨139042,2223,2084999,12658094819211523119,0⟩,⟨139478,2223,2119999,12755220160016457882,0⟩]) (by decide +kernel)
theorem linear_band_7_12 : LinearBand 12 7 2120000 :=
  ⟨_,_,_,_,_,card_narrow7_12,cvnarrow7_12_7_0⟩
private def ns_narrow7_13 : List Node := unpackNodes 1 0 10 19 64 1 12374795 0x7b35d91bd207c8cc24fce8914f8aef824b91af9963a25f1f074eb7752374664918b7f18e76fea1d2e2e17234321557165581d3b824646d7eb522802f000350e248d9fb4646516d273bcdda57b187448d34f3dd12637c3a5d6fd91ad282c8c464f8738ac62e95360d91980bf2b87dcbce996e552346f7e914d9fb1d2697cce8333187418cdc3a0bff29d05ca9ce82cd4274957453a0a49a1d04eb74e8258887411d693a087b81d23fb94e81dea0740df833a067be9d02fd10e815f207489e2d3a046b49d01f1f8e80ada874000003a000001d200000e80000074000003a0e2961d06fadce7 (unpackNodes 116 103878 11 21 41 21569 24938519 0x9f5705049f36bd039f35dd039f34ed039f33ed039f32dd039f31b5039f3075039f4e95049f2db5039f2c25039f2a75039f28a5039f26ad039f2485039f222d039f3f05049f1cbd039f199d039f1635039f1255039f0e1d039ae07d0396b0fd03960d050395742504948ab50393a65d0392a5950391837503903a6d038ec38503407b9a48333e71d300000000263bb95f329029d3191c28ea0c66787531cb79d3 ([]))
private theorem card_narrow7_13 : NarrowFour 13 7 153000 59963 922174 1721 6074652851374553299891 := by
  have hp : pageMix 13 7 153000 59963 922174 1721 0 12374305 ns_narrow7_13=true := by decide +kernel
  refine narrowFourCard hp (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 5≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvnarrow7_13_7_0 : Coverage 13 7 153000 59963 59963 59963 7 7 922174 1721 6074652851374553299891 1703923 2160000 0 7 :=
  agree (xs:=[⟨137497,2334,1865764,12417933740683201120,0⟩,⟨138449,2306,1962547,12692681596259282462,0⟩,⟨138717,2241,2042113,12915156568954842324,0⟩,⟨139543,2245,2103999,13093614446135631390,0⟩,⟨140249,2245,2159999,13256649458828425257,0⟩]) (by decide +kernel)
theorem linear_band_7_13 : LinearBand 13 7 2160000 :=
  ⟨_,_,_,_,_,card_narrow7_13,cvnarrow7_13_7_0⟩
private def ns_narrow7_14 : List Node := unpackNodes 1 0 10 19 64 1 13604233 0x7ba62953d4a3ca8c1678ec91c72b3783ba952f78c3b65f34077eb22f2a74199950b6200eb6e4e5dde1b912a42a4a59163701dfb3eba53d5e2f29802d8003477c4a999b7653506ee76bbe3759b0a30ca72f405dc258c63bdb8a7952c12c4a644c647687486eed1266951755eac879c00ee922df2a4495d94cd1bf9dc65d68ee312ae7697e603b8b8be9dc58b90ed2ae14771496c3b89d241da4b634ee23c2476910c83b881059dc3c870ed1c80a770d4ae3b862301da2d62cee14b6277095193b442ce9dc1d38ced0c1c077000003b800001da00000ee0000077000003b4e80c9dc71fb0ec (unpackNodes 118 103974 11 21 42 21479 25485395 0xa33f5522a33e5d22a33d4522a33c2d22a33afd22a339ad22a3384d22a336d522a3353522a3338522a331a522a32fa522a32d7522a32b1522a3288522a325ad22a3229522a31f2d22a31b7522a3174d229def95229a8ec52299f39d2299485522988a952297b7d52296cce52295c62522949f2d229352dd2291dae522902ff52241289a5733bdf1df0000000026ad096932dda1de192e08ef0cae487a321b79df316d19dd ([]))
private theorem card_narrow7_14 : NarrowFour 14 7 153000 61371 988884 1896 6898506078486776864265 := by
  have hp : pageMix 14 7 153000 61371 988884 1896 0 13603742 ns_narrow7_14=true := by decide +kernel
  refine narrowFourCard hp (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 5≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvnarrow7_14_7_0 : Coverage 14 7 153000 61371 61371 61371 7 7 988884 1896 6898506078486776864265 1834994 2280000 0 7 :=
  agree (xs:=[⟨139513,2333,2020601,13473030812370976688,0⟩,⟨140321,2283,2128986,13797529938890064250,0⟩,⟨140712,2225,2216999,14061510706330892297,0⟩,⟨141498,2225,2279999,14253895828237997540,0⟩]) (by decide +kernel)
theorem linear_band_7_14 : LinearBand 14 7 2280000 :=
  ⟨_,_,_,_,_,card_narrow7_14,cvnarrow7_14_7_0⟩
private def ns_narrow7_15 : List Node := unpackNodes 1 0 10 19 64 1 13400424 0x319c43c254acad7eb36e5bc2fe6f1983e11e3c314cb9dbc125c2ed243bddfb47939c624b7126916a5abc878f01359736eed4b600b8800d7be72e695eb96d4c3c9e2f61656ac8c1b2e4e1777889b658f379d065cb60f72d91d301e22ee2bc74fcf25c60b1cb49fa103ca5dfdcb91c9965b3663a789a6b23c4cd011e26343cf12ffac78970da3c000c000059270f12ad3478948583c49c489e04ac90f12384c7890cec3c47ebc9e23b73cf11bbdc788cdda3c45e6c1e0003000015a4e7889bef3c045ed1e21ebccf10be5478800003c400001e200000f10000078800003c4eb0f1e273710ef (unpackNodes 121 107335 11 21 43 21167 25111999 0xa54dc533a54cdd33a52c7d32a54ae533a52a5d32a5489d33a527f532a5460d33a5252532a5430533a521ed32a53f8533a51e1532a53b6533a5199532a5367d33a5143d32a5309533a50dbd32a5296d339f9335329cf2f5339c3f6d329bb7fd339ae315329a3515339951c533983655329735b53395d6b5329486753392cb2d324238e25d349fe9e4000000002728716b33dfd1e41994f8f10cc7b87a32ec81e3329159e4321379e4 ([]))
private theorem card_narrow7_15 : NarrowFour 15 7 153000 62208 947067 1921 7245404819279835835187 := by
  have hp : pageMix 15 7 153000 62208 947067 1921 0 13399934 ns_narrow7_15=true := by decide +kernel
  refine narrowFourCard hp (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 5≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvnarrow7_15_7_0 : Coverage 15 7 153000 62208 62208 62208 7 7 947067 1921 7245404819279835835187 1966065 2320000 0 7 :=
  agree (xs:=[⟨141102,2302,2171542,14317467104213858912,0⟩,⟨141115,2239,2234999,14510046523894504925,0⟩,⟨142183,2239,2319999,14781342558205639371,0⟩]) (by decide +kernel)
theorem linear_band_7_15 : LinearBand 15 7 2320000 :=
  ⟨_,_,_,_,_,card_narrow7_15,cvnarrow7_15_7_0⟩
private def ns_narrow7_16 : List Node := unpackNodes 1 0 10 19 64 1 13647534 0x32f663da66832ebf973a6bc855cf7991bc1f3df2c4d9e8e7a6b302103d60c887c7b7c34d71a1a9735da9c7c736c49b387e8cd400b9400de43b366c93f9ad55d49eefde5974ceef736506287b89ff08f9859d26cbbcb535925b91ee40d5be15a8566c63a50b9209803e271a84d925eaa6b384f67c1b3e63dcd3709ee66654f731b247c17c943d800c20005bfdcf72c3267b954413e0a1f79ee4d308f724aac7b916c13e082da1ee3d648f71ca747b8d4ad3dc61f61ee0030800165d67b8a1d03dc48451ee1fe68f80bf707b800003dc00001ee00000f8000007b800003dcf0e51ee76cd8f6 (unpackNodes 1 860 11 21 44 21720 25713501 0xb6f645d1b6d5cdd0b6f42dd1b6d395d0b6f1d5d1b6d10dd0b6ef15d1b6ce1dd0b6ebf5d1b6cabdd0b6e84dd1b6c6cdd0b6e3fdd1b6c22dd0b6def5d1b6bc9dd0b6d8edd1b6b605d0b6d1a5d1b6ae05d0b6c8bdd1b6a425d0b19bcdd1ad283dd0ac8c65d1aba085d0aad7d5d1a9b8d5d0a8b45dd1a750c5d0a5fb4dd1a439d5d051893ae94379226c0d3ca87a35c2e1f1429a726b279d91721a9308f941bf1a6b4147226b0000000040e1f26c ([]))
private theorem card_narrow7_16 : NarrowFour 16 7 153000 63836 836970 1841 7989896174975372301058 := by
  have hp : pageMix 16 7 153000 63836 836970 1841 0 13647044 ns_narrow7_16=true := by decide +kernel
  refine narrowFourCard hp (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 5≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvnarrow7_16_7_0 : Coverage 16 7 153000 63836 63836 63836 7 7 836970 1841 7989896174975372301058 2097136 2380000 0 7 :=
  agree (xs:=[⟨142702,2282,2315999,15570704771504004441,0⟩,⟨143521,2282,2379999,15791566011770884000,0⟩]) (by decide +kernel)
theorem linear_band_7_16 : LinearBand 16 7 2380000 :=
  ⟨_,_,_,_,_,card_narrow7_16,cvnarrow7_16_7_0⟩
private def ns_narrow7_17 : List Node := unpackNodes 1 0 10 19 64 1 14612374 0x333263ee66972f7fbafa78c8880fc191231fbe0764f1e9eca782ffb83e609e67ebb80ecf1196117a5d7e07ef2dd29df857a4ee00b4c00dd0cf3c6bdc79dd52369f6fc5e17cccb993bcfc827e49da90fd80ff678b94e73b920a81f638b0bf554e267861db8bca00593f665864f11fc2277371ac7e9aa513f0cea59f864010fc304fa7e173423ec00b900059ab4fc2b0ce7e149e33f09d919f84b0a0fc237b67d8011800086c39f83f794fc1dc1e7e0de083f066e81f82f5b0fc159be7e09c293f045a71f81e94cfc0d0c67e000003f000001f800000fc000007e000003f0f57c1f879214fb (unpackNodes 1 849 11 21 44 22141 26585051 0xba79c5eeba58c5edba7685eeba5545edba535dedba70bdeeba4f15edba4cbdedba699deeba476dedba447dedba60b5eeba3dc5edba3a05edba5555eeba316dedba2c7dedba4685eeba212dedba1aa5edba32bdeeba0b4dedba0245edba178deeb9ecd5edb9dff5edb206fdeeabc8b5edaa89a5eda93ebdeea78bc5eda5be8ded522cfaf744022a780d68207d361839fa43125a7727f7317a1aa808fd423eca7841874276000000004131ea78 ([]))
private theorem card_narrow7_17 : NarrowFour 17 7 153000 65072 831650 1645 8874067504683064361234 := by
  have hp : pageMix 17 7 153000 65072 831650 1645 0 14611885 ns_narrow7_17=true := by decide +kernel
  refine narrowFourCard hp (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 5≤q at hq
  interval_cases q <;> decide +kernel
private theorem cvnarrow7_17_7_0 : Coverage 17 7 153000 65072 65072 65072 7 7 831650 1645 8874067504683064361234 2228207 2480000 0 7 :=
  agree (xs:=[⟨145056,2300,2479999,16791241894693462674,0⟩]) (by decide +kernel)
theorem linear_band_7_17 : LinearBand 17 7 2480000 :=
  ⟨_,_,_,_,_,card_narrow7_17,cvnarrow7_17_7_0⟩
end Aster71.Bevel
end
end
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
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

theorem Trace.haltSlope {v : ℕ} (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (hp : FlexibleCoverage H.totalDegree (Raw.index H) (131071*H.totalDegree) j v v)
    (hv : topSlope H-H.totalDegree = v)
    (ht : altitude (131071+D.natDegree) H < j) : False := by
  let d := 131071+D.natDegree
  have ⟨hlo,hhi⟩ := slope_range H
  have hm := altitude_degree d hh.prime.ne_zero
  obtain ⟨a,w,l,d₀,c,p,L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ :=
    hp D.natDegree (altitude d H) (topSlope H-H.totalDegree) τ.short hm
      ((Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hm) ht hv.ge hv.le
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
noncomputable section
namespace Peak7114Low
open ProximityPrize.Benchmark Aster71 Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Aster71.Raw Aster71.Tests Aster71.Contact Aster71.Layers
open scoped Classical
local notation "baseK" => AlgebraicClosure K
local notation "extK" => FractionRing (Polynomial baseK)
local notation "embedK" => algebraMap K baseK
local notation "sitesK" => fieldJet extK embedK


open Aster71.Swell Aster71.Bevel

def excludedSlope (_b _u _g : ℕ) : Prop := False

theorem slope_bound {f : Family} {D : Polynomial baseK} {S : Banner.Axis baseK}
    {R H : Form baseK} (τ : Swell.Trace embedK f D S) (g : Inlet embedK f R extK)
    (hh : PrimeCase f (sitesK f) R H) (hi : Inside H D.natDegree) :
    ¬ excludedSlope H.totalDegree (Raw.index H) (topSlope H-H.totalDegree) := by
  exact fun he => he

def newFloor (b u : ℕ) : ℕ := widthFloor b u

theorem width_union {b u h : ℕ} (_hp : Pending b u h) :
    newFloor b u = widthFloor b u ∨ RegionPlan b u (newFloor b u) (131071*b) (altEnd b u) :=
  .inl rfl

def linearCase (b u : ℕ) : Prop :=
  (u = 6 ∧ b = 17) ∨ (u = 7 ∧ 9 ≤ b ∧ b ≤ 17)

theorem linear_plan {b u : ℕ} (h : linearCase b u) :
    LinearBand b u (altEnd b u) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,hl,hr⟩
  · exact linear_band_6_17
  interval_cases b
  · exact linear_band_7_9
  · exact linear_band_7_10
  · exact linear_band_7_11
  · exact linear_band_7_12
  · exact linear_band_7_13
  · exact linear_band_7_14
  · exact linear_band_7_15
  · exact linear_band_7_16
  · exact linear_band_7_17

open MvPolynomial in
def linearMixed (H : Form baseK) : Prop :=
  let P := MvPolynomial.map (algebraMap (Polynomial baseK) extK) H
  Clipped.endWeight P ≤ 1 ∧ pderiv 2 (pderiv 3 P) ≠ 0

/-- Restrict the unresolved case by the certified slopes and widths.
When the multiplicity estimate applies, rule out linear mixed forms too. -/
def Restricted (H : Form baseK) (h : ℕ) : Prop :=
  Inside H h ∧
  ¬ excludedSlope H.totalDegree (Raw.index H) (topSlope H-H.totalDegree) ∧
  newFloor H.totalDegree (Raw.index H) < measuredWidth H ∧
  (linearCase H.totalDegree (Raw.index H) → ¬ linearMixed H)

def Residual : Prop :=
  ∀ {f : Family} {D : Polynomial baseK} {S : Banner.Axis baseK} {R H : Form baseK},
    Swell.Trace embedK f D S → Inlet embedK f R extK → PrimeCase f (sitesK f) R H →
      Restricted H D.natDegree → False

theorem restricted_of_trace {f : Family} {D : Polynomial baseK} {S : Banner.Axis baseK}
    {R H : Form baseK} (τ : Swell.Trace embedK f D S) (g : Inlet embedK f R extK)
    (hh : PrimeCase f (sitesK f) R H) : Restricted H D.natDegree := by
  let _ : CharP baseK 2130706433 := charP_of_injective_ringHom (algebraMap K baseK).injective 2130706433
  let _ : CharP extK 2130706433 :=
    charP_of_injective_ringHom (lifted extK (F:=baseK)).injective 2130706433
  let _ : Infinite extK := Infinite.of_injective (algebraMap (Polynomial baseK) extK)
    (IsFractionRing.injective ..)
  have hu := (Swell.bounds hh.band).2.2.2.1
  have hi := inside_of_trace τ g hh
  refine ⟨hi,slope_bound τ g hh hi,?_,?_⟩
  · rcases width_union hi.1 with he | hp
    · rw [he]
      exact hi.2.2.2
    by_contra! hw
    have hm := altitude_degree (131071+D.natDegree) hh.prime.ne_zero
    exact τ.haltRegion g hh hu hp hw ((Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hm)
      hi.2.2.1
  · intro hc hm
    have h₇ : Raw.index H = 6 ∨ Raw.index H = 7 := hc.imp And.left And.left
    exact τ.haltFlexibleNarrowFour g hh hu h₇ hm.1 hm.2 τ.short (linear_plan hc) hi.2.2.1

theorem interior_of_residual (done : Residual) : Interior := by
  intro f D S R H τ g hh _
  exact done τ g hh (restricted_of_trace τ g hh)

end Peak7114Low
end


end

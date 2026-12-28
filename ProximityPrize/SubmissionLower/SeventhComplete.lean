import ProximityPrize.SubmissionLower.GapRoll
import ProximityPrize.SubmissionLower.OrdinaryGrid

import ProximityPrize.SubmissionLower.FlexibleHalt

import ProximityPrize.SubmissionLower.SevenPair
import ProximityPrize.SubmissionLower.NarrowFourPlans


import ProximityPrize.SubmissionLower.SeventhWidth6Plans





import ProximityPrize.SubmissionLower.SevenPairPlans



import ProximityPrize.SubmissionLower.RenewedOrdinary
import ProximityPrize.SubmissionLower.RenewedFlexible
set_option Elab.async false



set_option linter.all false
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 26000
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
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

theorem selectPairTwo {z₀ p₀ : ℕ} (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hgate : floorCash u₁≤cash b u₁)
    (hinc : Affine.budget (Affine.lane χ) b u₁<I₀.card) (hx : floorCash u₁≤Affine.fuel (Affine.lane χ) b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (hm : u₁=5→ pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈DoubleCut.roofC φ l a w z₀ p₀ 2 (n+1))
    (hW : DoubleCut.spanIndex 2 H=4)
    (hsmall : b*a<2130706433) (hl : l<18000000)
    (hμ : 0<μ) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : 6*n<6*Affine.stride (Affine.lane χ)*(k+1))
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
  have hguard := Plane.pair_guarded hφ hf hsep hd hb hsmall hv hu h₀ hroof (Or.inl rfl) hW
  have hFull : h∈Banner.roof φ l a w (w+1) := by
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
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hFull (hl.trans (by decide)) hμ hk hτ hguard
    hslant
  rw [hB.price_eq,hB.price_eq] at hsum
  exact lt_of_lt_of_le (Affine.clear_price hh g hinc hx).1 hsum

theorem selectPairTwoF {z₀ p₀ : ℕ} (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hgate : floorCash u₁≤cash b u₁)
    (hinc : Affine.budget (Affine.lane χ) b u₁<I₀.card) (hx : floorCash u₁≤Affine.fuel (Affine.lane χ) b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (hm : u₁=5→ pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈DoubleCut.roofC φ l a w z₀ p₀ 2 (n+1))
    (hW : DoubleCut.spanIndex 2 H=4)
    (hsmall : b*a<2130706433) (hl : l<18000000)
    (hμ : 0<μ) (hk₀ : 0<k) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : 6*n<6*Affine.stride (Affine.lane χ)*(k+1))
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
  have hguard := Plane.pair_guarded hφ hf hsep hd hb hsmall hv hu h₀ hroof (Or.inl rfl) hW
  have hFull : h∈Banner.roof φ l a w (w+1) := by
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
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hFull (hl.trans (by decide)) hμ hk₀ hk hτ hguard
    hslant
  rw [hB.price_eq,hB.price_eq] at hsum
  exact lt_of_lt_of_le (Affine.clear_price hh g hinc hx).1 hsum

theorem rejectPairTwo {z₀ p₀ : ℕ} (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hgate : floorCash u₁≤cash b u₁)
    (hinc : Affine.budget (Affine.lane χ) b u₁<I₀.card) (hp : core b u₁) (hr : ShortEq k₀ H)
    (hm : u₁=5→ pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈DoubleCut.roofC φ l a w z₀ p₀ 2 (n+1))
    (hW : DoubleCut.spanIndex 2 H=4)
    (page : Affine.Basics (Affine.lane χ) b u₁ a w l e)
    (hs : Affine.Mixed (Affine.lane χ) b u₁ a w l e 6 n r)
    (hd : d≤1007) (he : e≤m)
    (ht : ∀z∈clearSet H J I₀,∀ i j : ℕ,47273*j+d*i≤r → hazard u₁*j≤m →
      h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)) :
    False := by
  rcases hs with hs | hs
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    refine (hcost.toll hp page.bound hμ hk).not_gt
      (selectPairTwo hh g hn hgate hinc page.floor hp hr hm hφ hf ρ h₀ hroof hW page.small page.bound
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
      (selectPairTwoF hh g hn hgate hinc page.floor hp hr hm hφ hf ρ h₀ hroof hW page.small page.bound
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

section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace Aster71.Swell
open Finset DoubleCut
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z χ : ℕ}
  {cuts : List ℕ} {xs : List Node}

def pairPlanTwo (b u q a w z p : ℕ) (cuts : List ℕ) : RowPlan where
  eval := fun t => clearRow a w z p 2 0 t-clearRow (a-b) (w-u) (z-2) (p-2) 2 q t
  stride := 2
  valid := fun i j => twoInterval w z p 0 i j && twoInterval (w-u) (z-2) (p-2) q i j
  breaks := cuts

def PairOrderedTwo (b u q a w z p : ℕ) := ∀ t : ℕ,
  (rowC (a-b) (w-u) (z-2) (p-2) 2 q t).card ≤ (rowC a w z p 2 0 t).card

theorem pairPlanTwo_sound (ha : WindowFit a w z p)
    (ht : WindowFit (a-b) (w-u) (z-2) (p-2))
    (ho : PairOrderedTwo b u q a w z p) :
    (pairPlanTwo b u q a w z p cuts).Sound (incrementC a w z p 2 b u q) := by
  constructor
  · exact Nat.zero_lt_succ _
  · intro t
    simp only [pairPlanTwo,incrementC,Nat.cast_sub (ho t),mul_sub,clearRow]
    simp only [
      DoubleCut.volume_eq ha.cap.tall (Or.inl rfl : 2=2 ∨ 2=3),
      DoubleCut.volume_eq ht.cap.tall (Or.inl rfl : 2=2 ∨ 2=3)]
  · intro i j hh
    simp only [pairPlanTwo,Bool.and_eq_true] at hh ⊢
    exact (two_series ha hh.1).sub (two_series ht hh.2)

namespace Affine
open Banner

structure CardPairTwo (χ b u q a w z p l e c : ℕ) : Prop extends Basics (lane χ) b u a w l e where
  supply : PairOrderedTwo b u q a w z p → ∃ r : ℕ → ℕ,
    (∑ t ∈ range (w+1),DoubleCut.incrementC a w z p 2 b u q t*r t) ≤ c ∧
      ∀ t≤w,Mixed (lane χ) b u a w l e 6 t (r t)

theorem cardPairTwo (h : pageMix (lane χ) b u a w l e i x xs=true)
    (hq : 0<q) (hu : 6≤u) (hn : u≠5)
    (ha : fitD a w z p=true) (ht : fitD (a-b) (w-u) (z-2) (p-2)=true)
    (hs : withinCardCost c ((pairPlanTwo b u q a w z p cuts).scaled w u 6 0 i x xs)=true) :
    CardPairTwo χ b u q a w z p l e c := by
  obtain ⟨hb,hc⟩ := page_basic h
  refine ⟨hb,fun ho => ⟨bdr u 6 i x xs,?_,?_⟩⟩
  · obtain ⟨v,hv,he⟩ := withinCardCost_sound hs
    rw [range_eq_Ico]
    exact (RowPlan.scaled_sound (pairPlanTwo_sound (fitD_sound ha) (fitD_sound ht) ho)
      (Nat.zero_le _) (by decide : 0<6) hv).trans he
  intro t hh
  simpa only [bdr,radius,if_neg hn,laneStride] using bdr_mix hb.positive hu hh hc

end Affine
end Aster71.Swell

namespace Aster71.Bevel
open Swell

def GapTwoSpan (b u q χ lo hi g : ℕ) :=
  ∀ h L,h≤1007 → (131071+h)*b≤L → lo≤L → L<hi →
    ∃ a w z p l d c, Affine.CardPairTwo χ b u q a w z p l d c ∧
      Tilt.FundsB b u a w z p 2 2 l d c χ g L h

theorem GapTwoSpan.ofCoverage {χ i j g b u q a w z p l d c : ℕ}
    (card : Affine.CardPairTwo χ b u q a w z p l d c)
    (cover : Tilt.Coverage b u a w z p 2 2 l d c χ i j g g) :
    GapTwoSpan b u q χ i j g := by
  intro h L hh hd hi hj
  exact ⟨a,w,z,p,l,d,c,card,cover h L g hh hd hi hj le_rfl le_rfl⟩

theorem GapTwoSpan.join {χ i j k g b u q : ℕ}
    (a : GapTwoSpan b u q χ i j g) (c : GapTwoSpan b u q χ j k g) :
    GapTwoSpan b u q χ i k g := by
  intro h L hh hd hi hk
  rcases lt_or_ge L j with hj | hj
  · exact a h L hh hd hi hj
  · exact c h L hh hd hj hk

def GapTwo (b u q χ : ℕ) :=
  ∀ g≤u, GapTwoSpan b u q χ (131071*b) ((b+u)*178344+1) g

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
theorem extraPairTwo (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hZ : Clipped.endWeight H = 2) (hQ : topPair H=2) (hS : topSlope H≤L₁)
    (hs : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
    (hp : ∀ P ∈ shelf k l a w z q₀ L₀,π P ∈ shelf k l a w z q₀ L₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (bal : Savings χ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree L₁ (L₀-L₁) (a-H.totalDegree+(w-Raw.index H)) μ)
    (hφ : principal φ (toE H))
    (hM : Flexible χ ξ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree l a w z q₀ L₀ 2 2 L₁ m e δ c)
    (ht : ∑ t ∈ range (w+1),
      DoubleCut.incrementC a w z q₀ 2 H.totalDegree (Raw.index H) (DoubleCut.spanIndex 2 (toE H)) t*bdr t ≤ c) :
    ∃ t≤w,∃ y ∈ towerSpace φ pin msg (fun i => payAt m e ξ (μ i)) H D π l a w
      (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
      (bdr t),y ∈ DoubleCut.roofC φ l a w z q₀ 2 (t+1) ∧ y≠0 := by
  have hh' := joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
    Raw.index H≤Raw.index H ∧ Clipped.endWeight H≤2 ∧ topPair H≤2 ∧ topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ.le,hQ.le,hS⟩)
  have h₁ := archive_sliding hh hD hM.labels hM.root hM.rest hh' hp hf hc hM.meter bal hM.whole hM.extra
  have hr (t : ℕ) := DoubleCut.roof_incrementC hφ (base_ne hh.prime.ne_zero)
    ((base_degree _).le.trans hM.meter.size) ((base_index _).le.trans hM.meter.width)
    ((DoubleCut.base_top H).trans hZ) hM.meter.cap ((DoubleCut.base_pair H).trans hQ) hM.meter.joint l t
  simp_rw [base_degree,base_index] at hr
  obtain ⟨t,hw,y,hy,hs,hn⟩ := sieveC (project_faithful hφ hh) (Or.inl hZ) (Or.inl hQ) hs store_le
    (DoubleCut.roof_startC φ l a w z q₀ 2) (DoubleCut.roof_monoC φ l a w z q₀ 2)
    (fun _ => DoubleCut.roof_finiteC) (fun t _ => hr t)
    (fun P hP => DoubleCut.project_capC φ (palette_mono le_rfl (fun _ h => (caps.mp (stock_le h)).1) (store_le hP))) ht h₁
  refine ⟨t,hw,y,?_,hs,hn⟩
  refine Submodule.span_mono (Set.image_mono ?_) hy
  intro P h
  exact ⟨store_sub h.1,h.2⟩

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


theorem Trace.gapTwo {q χ : ℕ} (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (hq : DoubleCut.spanIndex 2 (toE H)=q) (hq₄ : q=4) (hp₂ : DoubleCut.topPair H=2) (htop : Clipped.endWeight H = 2)
    (hi : Raw.index H=6 ∨ Raw.index H=7) (hb : 8≤H.totalDegree)
    (hgate : floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H))
    (hm : χ=30+2*(Raw.index H-6) ∨ χ=31+2*(Raw.index H-6))
    (hinc : Affine.budget (Affine.lane χ) H.totalDegree (Raw.index H)<(hits fam jets H).card)
    (hg : χ%2=1 → ∃ z ∈ fam.labels, eval (jets z) (toE H) ≠ 0)
    (hp : Bevel.GapTwo H.totalDegree (Raw.index H) q χ)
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
  have ho : PairOrderedTwo H.totalDegree (Raw.index H) q a w z₀ p₀ := by
    intro t
    have hv := (DoubleCut.view_incrementC hφ (base_ne hh.prime.ne_zero)
      ((base_degree _).le.trans hF.meter.size) ((base_index _).le.trans hF.meter.width)
      ((DoubleCut.base_top H).trans htop) hF.meter.cap ((DoubleCut.base_pair H).trans hp₂) hF.meter.joint t).2
    rw [base_degree,base_index] at hv
    rw [←hq]
    exact hv
  obtain ⟨r,hr,hs⟩ := p.supply ho
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.extraPairTwo hh.toAtom τ.positive htop hp₂ hS hS'
    (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index
      (τ.spill_reserve hi hb hm hg hμ hS') hφ hF (by rw [hq];exact hr)
  have hoff : (fun i => payAt m e 0 (μ i)) = fun i => m-e*μ i := by
    funext i
    simp [payAt,Sprig.supplement]
  rw [hoff] at hy
  obtain ⟨table⟩ := g.table
  exact rejectPairTwo (χ:=χ) hh.full table hh.large hgate hinc hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
    ρ h₀ hroof (hq.trans hq₄) p.toBasics (hs n hn) τ.tight he
    (fun z hz i j h₁ h₂ => τ.further hh hu hμ hφ hallow hy hz h₁ h₂)


end Aster71.Swell
end
end

section
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 3000000
section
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

theorem spanTwo_of_pairTwo {F : MvPolynomial Coord E} (h : DoubleCut.topPair F=2) :
    DoubleCut.spanIndex 2 F=4 := by
  apply le_antisymm
  · refine Finset.sup_le fun x hx => ?_
    have hV : Finsupp.weight DoubleCut.tag x ≤ DoubleCut.topPair F := Finset.le_sup (f:=Finsupp.weight DoubleCut.tag) hx
    rw [h,DoubleCut.tag_eq] at hV
    change DoubleCut.mark 2 x≤4
    rw [DoubleCut.mark_eq]
    simp only [if_pos rfl, if_true]
    omega
  have hN : F≠0 := by
    intro h₀
    rw [h₀] at h
    simp [DoubleCut.topPair,weightedTotalDegree] at h
  obtain ⟨x,hx,hV⟩ := F.support.exists_mem_eq_sup (support_nonempty.mpr hN) (Finsupp.weight DoubleCut.tag)
  change DoubleCut.topPair F=Finsupp.weight DoubleCut.tag x at hV
  rw [h,DoubleCut.tag_eq] at hV
  have hh : DoubleCut.mark 2 x ≤ DoubleCut.spanIndex 2 F := Finset.le_sup (f:=Finsupp.weight (DoubleCut.rate 2)) hx
  rw [DoubleCut.mark_eq] at hh
  simp only [if_pos rfl, if_true] at hh
  omega

theorem Trace.seventh13Pair (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hi : Raw.index H=7) (hb : H.totalDegree=13)
    (hGate : floorCash 7≤cash 13 7) (hIncome : 202000000000000000 ≤ income 13 7)
    (pLinear : FlexiblePlanNarrowFour 13 7) (pCrop : FlexibleCrop 13 7 6 33)
    (pTwo : GapTwo 13 7 4 32) (pThree : GapSeven 13 7 6 32)
    (p7 : Banner.width (toE H)=7 → Clipped.endWeight H=2 → False) : False := by
  have hU : Banner.width (toE H)≤7 := (Banner.width_bound _).trans (hh.full.index.le.trans hi.le)
  have hEnd : Clipped.endWeight (toE H)≤2 := by
    rw [Clipped.base_top]
    refine Finset.sup_le fun x hx => ?_
    have hp : Contact.ord x≤7 := (show Contact.ord x≤Raw.index H from Finset.le_sup (f:=Finsupp.weight Fin.val) hx).trans hi.le
    rw [Contact.ord_eq] at hp
    rw [Clipped.tag_eq]
    omega
  by_cases hLin : Clipped.endWeight (toE H)≤1
  · by_cases hMix : pderiv 2 (pderiv 3 (toE H))=0
    · obtain ⟨table⟩ := g.table
      exact hh.close_seventh_graph table g.seed hi hb hIncome hLin hMix
    exact τ.haltFlexibleNarrowFour g hh (by omega) (Or.inr hi) hLin hMix τ.short
      (by rw [hi,hb];exact pLinear)
  have hEndE : Clipped.endWeight (toE H)=2 := by omega
  have hTop := (Clipped.base_top H).symm.trans hEndE
  by_cases hW : Banner.width (toE H)=7
  · exact p7 hW hTop
  have hN : toE H≠0 := by
    intro hn
    rw [hn] at hEndE
    simp [Clipped.endWeight,weightedTotalDegree] at hEndE
  obtain ⟨x,hx,hTop'⟩ := (toE H).support.exists_mem_eq_sup (support_nonempty.mpr hN) (Finsupp.weight Clipped.tag)
  change Clipped.endWeight (toE H)=Finsupp.weight Clipped.tag x at hTop'
  rw [hEndE,Clipped.tag_eq] at hTop'
  have hx' : Banner.tail x≤Banner.width (toE H) := Finset.le_sup (f:=Finsupp.weight Banner.scale) hx
  rw [Banner.tail_eq] at hx'
  have hq : Banner.width (toE H)=6 := by omega
  obtain ⟨χ,hχ,hInc,hg⟩ := τ.split_labels g hh (Or.inr hi)
  have hLabel : χ=32 ∨ χ=33 := by omega
  have hGate' : floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H) := by simpa only [hi,hb] using hGate
  rcases hLabel with rfl|rfl
  · have hHigh : DoubleCut.topPair H≤3 := by
      refine Finset.sup_le fun ν hν => ?_
      have ho : Contact.ord ν≤7 := (show Contact.ord ν≤Raw.index H from Finset.le_sup (f:=Finsupp.weight Fin.val) hν).trans hi.le
      rw [Contact.ord_eq] at ho
      rw [DoubleCut.tag_eq]
      omega
    have hLow : 2≤DoubleCut.topPair H := by
      have hp : Finsupp.weight DoubleCut.tag x≤DoubleCut.topPair (toE H) := Finset.le_sup (f:=Finsupp.weight DoubleCut.tag) hx
      rw [DoubleCut.base_pair,DoubleCut.tag_eq] at hp
      omega
    rcases (show DoubleCut.topPair H=2 ∨ DoubleCut.topPair H=3 by omega) with hTwo|hThree
    · have hSpan : DoubleCut.spanIndex 2 (toE H)=4 := spanTwo_of_pairTwo ((DoubleCut.base_pair H).trans hTwo)
      refine τ.gapTwo g hh (by omega) hSpan rfl hTwo hTop (Or.inr hi) (by omega) hGate' hχ hInc hg ?_
      rw [hi,hb]; exact pTwo
    · refine τ.gapSeven g hh (by omega) hq hThree hTop (Or.inr hi) (by omega) hGate' hχ hInc hg ?_
      rw [hi,hb]; exact pThree
  · refine τ.gapFlexibleWidthCrop g hh (by omega) τ.short hq hTop (Or.inr hi) (by omega) (by omega) hGate' hχ hInc hg ?_
    rw [hi,hb]; exact pCrop

end Aster71.Swell
end
end
end

section
set_option linter.all false
set_option maxHeartbeats 12000000
set_option maxRecDepth 40000
namespace Aster71.Bevel
open Swell
private def ns_pair2_0_0 : List Node := [⟨1,24844264⟩,⟨1231,25455595⟩,⟨2462,25455595⟩,⟨3693,25455595⟩,⟨4924,25529948⟩,⟨6155,25773809⟩,⟨7386,26075291⟩,⟨8617,26432392⟩,⟨9848,26842880⟩,⟨11079,27304348⟩,⟨12310,27814267⟩,⟨13541,28370035⟩,⟨14772,28969019⟩,⟨16003,29608601⟩,⟨17234,30286207⟩,⟨18465,30999335⟩,⟨19696,31745580⟩,⟨20928,32523287⟩,⟨22159,33329017⟩,⟨23390,34161339⟩,⟨24621,35018332⟩,⟨25852,35898203⟩,⟨27083,36799286⟩,⟨28314,37720034⟩,⟨29545,38659018⟩,⟨30776,39614918⟩,⟨32007,40586515⟩,⟨33238,41572687⟩,⟨34469,42572403⟩,⟨35700,43584712⟩,⟨36931,44608738⟩,⟨38162,45643679⟩,⟨39393,46688794⟩,⟨40625,47744261⟩,⟨41856,48807741⟩,⟨43087,49879507⟩,⟨44318,50959028⟩,⟨45549,52045810⟩,⟨46780,53139402⟩,⟨48011,54239382⟩,⟨49242,55345364⟩,⟨50473,56456989⟩,⟨51704,57573924⟩,⟨52935,58695860⟩,⟨54166,59822512⟩,⟨55397,60953614⟩,⟨56628,62088919⟩,⟨57859,63228197⟩,⟨59090,64371233⟩,⟨60321,65517829⟩,⟨61553,66668733⟩,⟨62784,67821902⟩,⟨64015,68978108⟩,⟨65246,70137197⟩,⟨66477,71299027⟩,⟨67708,72463465⟩,⟨68939,73630385⟩,⟨70170,74799670⟩,⟨71401,75971208⟩,⟨72632,77144897⟩,⟨73863,78320638⟩,⟨75094,79498339⟩,⟨76325,80677914⟩,⟨77556,81859280⟩,⟨78787,83042361⟩,⟨80018,84227082⟩,⟨81250,85414340⟩,⟨82481,86602142⟩,⟨83712,87791389⟩,⟨84943,88982022⟩,⟨86174,90173987⟩,⟨87405,91367230⟩,⟨88636,92561701⟩,⟨89867,93757354⟩,⟨91098,94954143⟩,⟨92329,96152026⟩,⟨93560,97350961⟩,⟨94791,98550910⟩,⟨96022,99751836⟩,⟨97253,100953704⟩,⟨98484,102156480⟩,⟨99715,103360133⟩,⟨100946,104564632⟩,⟨102178,105770926⟩,⟨103409,106977031⟩,⟨104640,108183899⟩,⟨105871,109391503⟩,⟨107102,110599820⟩,⟨108333,111834864⟩,⟨109564,113073962⟩,⟨110795,114313071⟩,⟨112026,115552193⟩,⟨113257,116791326⟩,⟨114488,118030470⟩,⟨115719,119269624⟩,⟨116950,120508789⟩,⟨118181,121747963⟩,⟨119412,122987148⟩,⟨120643,124226341⟩,⟨121875,125466551⟩,⟨123106,126705762⟩,⟨124337,127944982⟩,⟨125568,129184210⟩,⟨126799,130423446⟩,⟨128030,131662689⟩,⟨129261,132901941⟩,⟨130492,134141199⟩,⟨131723,135380464⟩,⟨132954,136619737⟩,⟨134185,137859016⟩,⟨135416,139098301⟩,⟨136647,140337593⟩,⟨137878,141576890⟩,⟨139109,142816194⟩,⟨140340,144055503⟩,⟨141572,145295825⟩]
private theorem card_pair2_0_0 : Affine.CardPairTwo 32 13 7 4 310000 121348 26270 60672 2240587 4686 140682280291320068775581 := by
  have hp : Affine.pageMix (Affine.lane 32) 13 7 310000 121348 2240587 4686 0 24843773 ns_pair2_0_0=true := by decide +kernel
  exact Affine.cardPairTwo (cuts:=[0,4,52540,95077,95078,121344,121345,121346,121349]) hp (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem cov_pair2_0_0_0 : Tilt.Coverage 13 7 310000 121348 26270 60672 2 2 2240587 4686 140682280291320068775581 32 1703923 1792014 0 0 := Tilt.agree (xs:=[⟨276161,4686,1792013,199240526682934579021,34066,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem proof_pair2_0_0 : GapTwoSpan 13 7 4 32 1703923 1792014 0 := GapTwoSpan.ofCoverage card_pair2_0_0 cov_pair2_0_0_0
private theorem cov_pair2_1_0_0 : Tilt.Coverage 13 7 310000 121348 26270 60672 2 2 2240587 4686 140682280291320068775581 32 1703923 1792014 1 1 := Tilt.agree (xs:=[⟨276161,4686,1792013,199217135061588366778,37661,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem proof_pair2_1_0 : GapTwoSpan 13 7 4 32 1703923 1792014 1 := GapTwoSpan.ofCoverage card_pair2_0_0 cov_pair2_1_0_0
private def ns_pair2_2_0 : List Node := [⟨1,6024866⟩,⟨352,6199870⟩,⟨705,6199870⟩,⟨1057,6199870⟩,⟨1410,6232288⟩,⟨1763,6315769⟩,⟨2115,6417867⟩,⟨2468,6538270⟩,⟨2821,6675736⟩,⟨3173,6828781⟩,⟨3526,6997224⟩,⟨3878,7179062⟩,⟨4231,7374297⟩,⟨4584,7581429⟩,⟨4936,7798873⟩,⟨5289,8026967⟩,⟨5642,8264265⟩,⟨5994,8509282⟩,⟨6347,8762692⟩,⟨6700,9023149⟩,⟨7052,9289288⟩,⟨7405,9562071⟩,⟨7757,9839456⟩,⟨8110,10122568⟩,⟨8463,10410214⟩,⟨8815,10701189⟩,⟨9168,10996810⟩,⟨9521,11295949⟩,⟨9873,11597469⟩,⟨10226,11902830⟩,⟨10579,12210954⟩,⟨10931,12520747⟩,⟨11284,12833783⟩,⟨11636,13148116⟩,⟨11989,13465376⟩,⟨12342,13784530⟩,⟨12694,14104536⟩,⟨13047,14427093⟩,⟨13400,14751185⟩,⟨13752,15075787⟩,⟨14105,15402650⟩,⟨14458,15730771⟩,⟨14810,16059136⟩,⟨15163,16389540⟩,⟨15515,16720044⟩,⟨15868,17052464⟩,⟨16221,17385807⟩,⟨16573,17719071⟩,⟨16926,18054102⟩,⟨17279,18389908⟩,⟨17631,18725494⟩,⟨17984,19062725⟩,⟨18337,19400614⟩,⟨18689,19738167⟩,⟨19042,20077269⟩,⟨19394,20415970⟩,⟨19747,20756166⟩,⟨20100,21096871⟩,⟨20452,21437091⟩,⟨20805,21778738⟩,⟨21158,22120824⟩,⟨21510,22462359⟩,⟨21863,22805262⟩,⟨22215,23147575⟩,⟨22568,23491224⟩,⟨22921,23835223⟩,⟨23273,24180008⟩,⟨23626,24535252⟩,⟨23979,24890503⟩,⟨24331,25244754⟩,⟨24684,25600018⟩,⟨25037,25955288⟩,⟨25389,26309557⟩,⟨25742,26664839⟩,⟨26094,27019119⟩,⟨26447,27374411⟩,⟨26800,27729709⟩,⟨27152,28084004⟩,⟨27505,28439310⟩,⟨27858,28794621⟩,⟨28210,29148930⟩,⟨28563,29504249⟩,⟨28916,29859572⟩,⟨29268,30213892⟩,⟨29621,30569222⟩,⟨29973,30923550⟩,⟨30326,31278887⟩,⟨30679,31634227⟩,⟨31031,31988564⟩,⟨31384,32343911⟩,⟨31737,32699260⟩,⟨32089,33053606⟩,⟨32442,33408961⟩,⟨32795,33764318⟩,⟨33147,34118671⟩,⟨33500,34474034⟩,⟨33852,34828392⟩,⟨34205,35183759⟩,⟨34558,35539129⟩,⟨34910,35893493⟩,⟨35263,36248867⟩,⟨35616,36604243⟩,⟨35968,36958613⟩,⟨36321,37313993⟩,⟨36674,37669374⟩,⟨37026,38023750⟩,⟨37379,38379135⟩,⟨37731,38733515⟩,⟨38084,39088903⟩,⟨38437,39444292⟩,⟨38789,39798677⟩,⟨39142,40154070⟩,⟨39495,40509464⟩,⟨39847,40863852⟩,⟨40200,41219249⟩,⟨40553,41574648⟩]
private theorem card_pair2_2_0 : Affine.CardPairTwo 32 13 7 4 88000 34760 7717 17378 462000 1021 907271115557043882151 := by
  have hp : Affine.pageMix (Affine.lane 32) 13 7 88000 34760 462000 1021 0 6024375 ns_pair2_2_0=true := by decide +kernel
  exact Affine.cardPairTwo (cuts:=[0,4,15434,27042,27043,34756,34757,34758,34761]) hp (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem cov_pair2_2_0_0 : Tilt.Coverage 13 7 88000 34760 7717 17378 2 2 462000 1021 907271115557043882151 32 1703923 1792014 2 2 := Tilt.agree (xs:=[⟨78270,1318,1792013,1321038314989528996,10042,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem proof_pair2_2_0 : GapTwoSpan 13 7 4 32 1703923 1792014 2 := GapTwoSpan.ofCoverage card_pair2_2_0 cov_pair2_2_0_0
private theorem cov_pair2_3_0_0 : Tilt.Coverage 13 7 88000 34760 7717 17378 2 2 462000 1021 907271115557043882151 32 1703923 1792014 3 3 := Tilt.agree (xs:=[⟨78388,1324,1792013,1323718423682246669,9398,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem proof_pair2_3_0 : GapTwoSpan 13 7 4 32 1703923 1792014 3 := GapTwoSpan.ofCoverage card_pair2_2_0 cov_pair2_3_0_0
private theorem cov_pair2_4_0_0 : Tilt.Coverage 13 7 88000 34760 7717 17378 2 2 462000 1021 907271115557043882151 32 1703923 1792014 4 4 := Tilt.agree (xs:=[⟨78286,1318,1792013,1321392191779690910,12684,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem proof_pair2_4_0 : GapTwoSpan 13 7 4 32 1703923 1792014 4 := GapTwoSpan.ofCoverage card_pair2_2_0 cov_pair2_4_0_0
private theorem cov_pair2_5_0_0 : Tilt.Coverage 13 7 88000 34760 7717 17378 2 2 462000 1021 907271115557043882151 32 1703923 1792014 5 5 := Tilt.agree (xs:=[⟨78379,1310,1792013,1328680874380020400,13202,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem proof_pair2_5_0 : GapTwoSpan 13 7 4 32 1703923 1792014 5 := GapTwoSpan.ofCoverage card_pair2_2_0 cov_pair2_5_0_0
private theorem cov_pair2_6_0_0 : Tilt.Coverage 13 7 88000 34760 7717 17378 2 2 462000 1021 907271115557043882151 32 1703923 1792014 6 6 := Tilt.agree (xs:=[⟨78370,1301,1792013,1331965823216628814,15020,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem proof_pair2_6_0 : GapTwoSpan 13 7 4 32 1703923 1792014 6 := GapTwoSpan.ofCoverage card_pair2_2_0 cov_pair2_6_0_0
private theorem cov_pair2_7_0_0 : Tilt.Coverage 13 7 310000 121348 26270 60672 2 2 2240587 4686 140682280291320068775581 32 1703923 1792014 7 7 := Tilt.agree (xs:=[⟨276192,4686,1792013,199349443393072944020,51958,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem proof_pair2_7_0 : GapTwoSpan 13 7 4 32 1703923 1792014 7 := GapTwoSpan.ofCoverage card_pair2_0_0 cov_pair2_7_0_0
private theorem cov_pair2_tail_0 : Tilt.Coverage 13 7 88000 34760 7717 17378 2 2 462000 1021 907271115557043882151 32 1792014 2155659 0 7 := Tilt.agree (xs:=[⟨78402,1305,1828706,1332870798543568472,0,0,0,0,0,0,0⟩,⟨78794,1307,1879286,1348424970852906103,0,0,0,0,0,0,0⟩,⟨79113,1308,1921277,1361423141524967684,0,0,0,0,0,0,0⟩,⟨78914,1269,1953783,1371185133045481812,0,0,0,0,0,0,0⟩,⟨79283,1271,2002373,1385979312324555095,0,0,0,0,0,0,0⟩,⟨79710,1274,2057278,1402869357319984890,0,0,0,0,0,0,0⟩,⟨80082,1275,2107623,1418463062038605253,0,0,0,0,0,0,0⟩,⟨79981,1239,2155658,1432895601795292454,0,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem cov_pair2_tail_8 : Tilt.Coverage 13 7 88000 34760 7717 17378 2 2 462000 1021 907271115557043882151 32 2155659 2605261 0 7 := Tilt.agree (xs:=[⟨80399,1241,2212133,1450166603793601685,0,0,0,0,0,0,0⟩,⟨80815,1243,2268139,1467472874348461659,0,0,0,0,0,0,0⟩,⟨81051,1235,2317179,1482642043125436034,0,0,0,0,0,0,0⟩,⟨81105,1210,2373943,1499643878379591499,0,0,0,0,0,0,0⟩,⟨81547,1213,2432892,1517810128565970899,0,0,0,0,0,0,0⟩,⟨81915,1213,2486954,1534612045683936459,0,0,0,0,0,0,0⟩,⟨81845,1181,2545001,1551966797744519350,0,0,0,0,0,0,0⟩,⟨82289,1184,2605260,1570515369533111335,0,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem cov_pair2_tail_16 : Tilt.Coverage 13 7 88000 34760 7717 17378 2 2 462000 1021 907271115557043882151 32 2605261 3088945 0 7 := Tilt.agree (xs:=[⟨82715,1187,2662514,1588319583847527985,0,0,0,0,0,0,0⟩,⟨82602,1154,2722488,1606260442963862130,0,0,0,0,0,0,0⟩,⟨83051,1157,2784463,1625335695460601343,0,0,0,0,0,0,0⟩,⟨82892,1125,2839755,1642215855911679294,0,0,0,0,0,0,0⟩,⟨83330,1128,2901273,1660953496983707078,0,0,0,0,0,0,0⟩,⟨83782,1131,2964670,1680469717619075984,0,0,0,0,0,0,0⟩,⟨84219,1134,3025375,1699356748766898054,0,0,0,0,0,0,0⟩,⟨84096,1104,3088944,1718382376964509377,0,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem cov_pair2_tail_24 : Tilt.Coverage 13 7 88000 34760 7717 17378 2 2 462000 1021 907271115557043882151 32 3088945 3566881 0 7 := Tilt.agree (xs:=[⟨84550,1107,3153528,1738289001316426551,0,0,0,0,0,0,0⟩,⟨84494,1083,3215181,1757106441545916949,0,0,0,0,0,0,0⟩,⟨84836,1080,3280659,1777035669991707674,0,0,0,0,0,0,0⟩,⟨85290,1083,3346143,1797272775272865670,0,0,0,0,0,0,0⟩,⟨85140,1055,3410786,1816832560059876671,0,0,0,0,0,0,0⟩,⟨85617,1059,3477992,1837456162236337879,0,0,0,0,0,0,0⟩,⟨86073,1062,3544548,1858078791817435838,0,0,0,0,0,0,0⟩,⟨85458,1021,3566880,1868802681751316184,0,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem proof_pair2_tail (g : ℕ) (hg : g≤7) : GapTwoSpan 13 7 4 32 1792014 3566881 g := by
  intro h L hh hd hi hj
  exact ⟨88000,34760,7717,17378,462000,1021,907271115557043882151,card_pair2_2_0, (((cov_pair2_tail_0.join cov_pair2_tail_8).join cov_pair2_tail_16).join cov_pair2_tail_24) h L g hh hd hi hj (Nat.zero_le _) hg⟩
theorem plan_pair2_13_32 : GapTwo 13 7 4 32 := by
  intro g hg
  interval_cases g
  · exact (proof_pair2_0_0.join (proof_pair2_tail 0 (by decide)))
  · exact (proof_pair2_1_0.join (proof_pair2_tail 1 (by decide)))
  · exact (proof_pair2_2_0.join (proof_pair2_tail 2 (by decide)))
  · exact (proof_pair2_3_0.join (proof_pair2_tail 3 (by decide)))
  · exact (proof_pair2_4_0.join (proof_pair2_tail 4 (by decide)))
  · exact (proof_pair2_5_0.join (proof_pair2_tail 5 (by decide)))
  · exact (proof_pair2_6_0.join (proof_pair2_tail 6 (by decide)))
  · exact (proof_pair2_7_0.join (proof_pair2_tail 7 (by decide)))
end Aster71.Bevel
end

section
set_option linter.all false
set_option maxHeartbeats 12000000
set_option maxRecDepth 40000
namespace Aster71.Bevel
open Swell
private def ns_pair3_0_0 : List Node := [⟨1,24844195⟩,⟨1231,25455526⟩,⟨2462,25455526⟩,⟨3693,25455526⟩,⟨4924,25529880⟩,⟨6155,25773741⟩,⟨7386,26075224⟩,⟨8617,26432326⟩,⟨9848,26842815⟩,⟨11079,27304284⟩,⟨12310,27814205⟩,⟨13541,28369974⟩,⟨14772,28968959⟩,⟨16003,29608543⟩,⟨17234,30286150⟩,⟨18465,30999280⟩,⟨19696,31745526⟩,⟨20927,32522591⟩,⟨22158,33328300⟩,⟨23389,34160602⟩,⟨24621,35018283⟩,⟨25852,35898155⟩,⟨27083,36799239⟩,⟨28314,37719989⟩,⟨29545,38658974⟩,⟨30776,39614874⟩,⟨32007,40586473⟩,⟨33238,41572646⟩,⟨34469,42572363⟩,⟨35700,43584672⟩,⟨36931,44608700⟩,⟨38162,45643642⟩,⟨39393,46688757⟩,⟨40624,47743366⟩,⟨41855,48806839⟩,⟨43086,49878599⟩,⟨44317,50958114⟩,⟨45548,52044892⟩,⟨46779,53138479⟩,⟨48011,54239351⟩,⟨49242,55345334⟩,⟨50473,56456959⟩,⟨51704,57573894⟩,⟨52935,58695831⟩,⟨54166,59822484⟩,⟨55397,60953586⟩,⟨56628,62088892⟩,⟨57859,63228170⟩,⟨59090,64371207⟩,⟨60321,65517803⟩,⟨61552,66667772⟩,⟨62783,67820939⟩,⟨64014,68977143⟩,⟨65245,70136230⟩,⟨66476,71298059⟩,⟨67707,72462495⟩,⟨68938,73629413⟩,⟨70169,74798696⟩,⟨71401,75971186⟩,⟨72632,77144875⟩,⟨73863,78320617⟩,⟨75094,79498318⟩,⟨76325,80677893⟩,⟨77556,81859260⟩,⟨78787,83042340⟩,⟨80018,84227062⟩,⟨81249,85413356⟩,⟨82480,86601157⟩,⟨83711,87790403⟩,⟨84942,88981036⟩,⟨86173,90172999⟩,⟨87404,91366242⟩,⟨88635,92560713⟩,⟨89866,93756365⟩,⟨91097,94953153⟩,⟨92328,96151035⟩,⟨93559,97349969⟩,⟨94791,98550893⟩,⟨96022,99751819⟩,⟨97253,100953687⟩,⟨98484,102156464⟩,⟨99715,103360117⟩,⟨100946,104564615⟩,⟨102177,105769931⟩,⟨103408,106976036⟩,⟨104639,108182903⟩,⟨105870,109390506⟩,⟨107101,110598823⟩,⟨108332,111833842⟩,⟨109563,113072940⟩,⟨110794,114312049⟩,⟨112025,115551171⟩,⟨113256,116790304⟩,⟨114487,118029447⟩,⟨115718,119268602⟩,⟨116949,120507767⟩,⟨118181,121747948⟩,⟨119412,122987132⟩,⟨120643,124226326⟩,⟨121874,125465529⟩,⟨123105,126704740⟩,⟨124336,127943960⟩,⟨125567,129183188⟩,⟨126798,130422424⟩,⟨128029,131661667⟩,⟨129260,132900918⟩,⟨130491,134140177⟩,⟨131722,135379442⟩,⟨132953,136618715⟩,⟨134184,137857993⟩,⟨135415,139097279⟩,⟨136646,140336570⟩,⟨137877,141575868⟩,⟨139108,142815172⟩,⟨140339,144054481⟩,⟨141571,145294803⟩]
private theorem card_pair3_0_0 : Affine.CardPair 32 13 7 6 310000 121347 26270 53392 2240587 4686 145824947039258834308869 := by
  have hp : Affine.pageMix (Affine.lane 32) 13 7 310000 121347 2240587 4686 0 24843704 ns_pair3_0_0=true := by decide +kernel
  exact Affine.cardPair (cuts:=[0,6,78810,106784,106785,121347,121348]) hp (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem cov_pair3_0_0_0 : Tilt.Coverage 13 7 310000 121347 26270 53392 2 3 2240587 4686 145824947039258834308869 32 1703923 1785953 0 0 := Tilt.agree (xs:=[⟨275998,4686,1785952,197764964460858978688,35109,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem proof_pair3_0_0 : GapSevenSpan 13 7 6 32 1703923 1785953 0 := GapSevenSpan.ofCoverage card_pair3_0_0 cov_pair3_0_0_0
private def ns_pair3_0_1 : List Node := [⟨1,6024807⟩,⟨352,6199811⟩,⟨705,6199811⟩,⟨1057,6199811⟩,⟨1410,6232231⟩,⟨1763,6315712⟩,⟨2115,6417812⟩,⟨2468,6538215⟩,⟨2821,6675683⟩,⟨3173,6828729⟩,⟨3526,6997173⟩,⟨3878,7179013⟩,⟨4231,7374248⟩,⟨4584,7581382⟩,⟨4936,7798828⟩,⟨5289,8026922⟩,⟨5642,8264223⟩,⟨5994,8509241⟩,⟨6347,8762651⟩,⟨6699,9022363⟩,⟨7052,9289250⟩,⟨7405,9562034⟩,⟨7757,9839420⟩,⟨8110,10122533⟩,⟨8463,10410180⟩,⟨8815,10701156⟩,⟨9168,10996778⟩,⟨9520,11295066⟩,⟨9873,11597439⟩,⟨10226,11902801⟩,⟨10578,12210048⟩,⟨10931,12520719⟩,⟨11284,12833755⟩,⟨11636,13148089⟩,⟨11989,13465350⟩,⟨12341,13783598⟩,⟨12694,14104512⟩,⟨13047,14427069⟩,⟨13399,14750241⟩,⟨13752,15075764⟩,⟨14105,15402628⟩,⟨14457,15729818⟩,⟨14810,16059115⟩,⟨15162,16388581⟩,⟨15515,16720023⟩,⟨15868,17052444⟩,⟨16220,17384841⟩,⟨16573,17719052⟩,⟨16926,18054083⟩,⟨17278,18388937⟩,⟨17631,18725475⟩,⟨17983,19061751⟩,⟨18336,19399638⟩,⟨18689,19738149⟩,⟨19041,20076290⟩,⟨19394,20415953⟩,⟨19747,20756150⟩,⟨20099,21095888⟩,⟨20452,21437075⟩,⟨20804,21777754⟩,⟨21157,22119839⟩,⟨21510,22462343⟩,⟨21862,22804275⟩,⟨22215,23147560⟩,⟨22568,23491209⟩,⟨22920,23834233⟩,⟨23273,24179993⟩,⟨23625,24534231⟩,⟨23978,24889481⟩,⟨24331,25244739⟩,⟨24683,25598996⟩,⟨25036,25954266⟩,⟨25389,26309542⟩,⟨25741,26663818⟩,⟨26094,27019105⟩,⟨26446,27373390⟩,⟨26799,27728687⟩,⟨27152,28083989⟩,⟨27504,28438289⟩,⟨27857,28793600⟩,⟨28210,29148915⟩,⟨28562,29503228⟩,⟨28915,29858551⟩,⟨29267,30212871⟩,⟨29620,30568201⟩,⟨29973,30923535⟩,⟨30325,31277866⟩,⟨30678,31633206⟩,⟨31031,31988550⟩,⟨31383,32342889⟩,⟨31736,32698239⟩,⟨32088,33052584⟩,⟨32441,33407939⟩,⟨32794,33763297⟩,⟨33146,34117650⟩,⟨33499,34473013⟩,⟨33852,34828377⟩,⟨34204,35182738⟩,⟨34557,35538107⟩,⟨34909,35892472⟩,⟨35262,36247846⟩,⟨35615,36603221⟩,⟨35967,36957592⟩,⟨36320,37312971⟩,⟨36673,37668353⟩,⟨37025,38022729⟩,⟨37378,38378114⟩,⟨37730,38732493⟩,⟨38083,39087881⟩,⟨38436,39443271⟩,⟨38788,39797656⟩,⟨39141,40153048⟩,⟨39494,40508442⟩,⟨39846,40862831⟩,⟨40199,41218228⟩,⟨40552,41573626⟩]
private theorem card_pair3_0_1 : Affine.CardPair 32 13 7 6 88000 34759 7717 15436 462000 1021 946082968562136083333 := by
  have hp : Affine.pageMix (Affine.lane 32) 13 7 88000 34759 462000 1021 0 6024316 ns_pair3_0_1=true := by decide +kernel
  exact Affine.cardPair (cuts:=[0,6,23151,30872,30873,34759,34760]) hp (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem cov_pair3_0_1_0 : Tilt.Coverage 13 7 88000 34759 7717 15436 2 3 462000 1021 946082968562136083333 32 1785953 1827014 0 0 := Tilt.agree (xs:=[⟨78470,1304,1827013,1328890970440605060,7794,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem proof_pair3_0_1 : GapSevenSpan 13 7 6 32 1785953 1827014 0 := GapSevenSpan.ofCoverage card_pair3_0_1 cov_pair3_0_1_0
private theorem cov_pair3_1_0_0 : Tilt.Coverage 13 7 310000 121347 26270 53392 2 3 2240587 4686 145824947039258834308869 32 1703923 1776124 1 1 := Tilt.agree (xs:=[⟨275750,4686,1776123,197342509988428640165,35662,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem proof_pair3_1_0 : GapSevenSpan 13 7 6 32 1703923 1776124 1 := GapSevenSpan.ofCoverage card_pair3_0_0 cov_pair3_1_0_0
private theorem cov_pair3_1_1_0 : Tilt.Coverage 13 7 88000 34759 7717 15436 2 3 462000 1021 946082968562136083333 32 1776124 1827014 1 1 := Tilt.agree (xs:=[⟨78481,1307,1827013,1327636664804754074,9691,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem proof_pair3_1_1 : GapSevenSpan 13 7 6 32 1776124 1827014 1 := GapSevenSpan.ofCoverage card_pair3_0_1 cov_pair3_1_1_0
private theorem cov_pair3_2_0_0 : Tilt.Coverage 13 7 310000 121347 26270 53392 2 3 2240587 4686 145824947039258834308869 32 1703923 1761321 2 2 := Tilt.agree (xs:=[⟨275750,4686,1761319,197356696579688593110,36329,0,0,0,0,0,0⟩,⟨275750,4686,1761320,197357183832656521679,36283,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem proof_pair3_2_0 : GapSevenSpan 13 7 6 32 1703923 1761321 2 := GapSevenSpan.ofCoverage card_pair3_0_0 cov_pair3_2_0_0
private theorem cov_pair3_2_1_0 : Tilt.Coverage 13 7 88000 34759 7717 15436 2 3 462000 1021 946082968562136083333 32 1761321 1827014 2 2 := Tilt.agree (xs:=[⟨78419,1307,1827013,1325135219939834491,9844,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem proof_pair3_2_1 : GapSevenSpan 13 7 6 32 1761321 1827014 2 := GapSevenSpan.ofCoverage card_pair3_0_1 cov_pair3_2_1_0
private theorem cov_pair3_3_0_0 : Tilt.Coverage 13 7 310000 121347 26270 53392 2 3 2240587 4686 145824947039258834308869 32 1703923 1752571 3 3 := Tilt.agree (xs:=[⟨275750,4686,1752570,197363694343609988114,37897,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem proof_pair3_3_0 : GapSevenSpan 13 7 6 32 1703923 1752571 3 := GapSevenSpan.ofCoverage card_pair3_0_0 cov_pair3_3_0_0
private theorem cov_pair3_3_1_0 : Tilt.Coverage 13 7 88000 34759 7717 15436 2 3 462000 1021 946082968562136083333 32 1752571 1827014 3 3 := Tilt.agree (xs:=[⟨78319,1307,1814521,1320974825205378926,10504,0,0,0,0,0,0⟩,⟨78336,1297,1827013,1326435659850735553,9542,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem proof_pair3_3_1 : GapSevenSpan 13 7 6 32 1752571 1827014 3 := GapSevenSpan.ofCoverage card_pair3_0_1 cov_pair3_3_1_0
private theorem cov_pair3_4_0_0 : Tilt.Coverage 13 7 310000 121347 26270 53392 2 3 2240587 4686 145824947039258834308869 32 1703923 1751440 4 4 := Tilt.agree (xs:=[⟨275751,4686,1751421,197357580991304117453,41358,0,0,0,0,0,0⟩,⟨275750,4686,1751439,197355532570527070279,41387,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem proof_pair3_4_0 : GapSevenSpan 13 7 6 32 1703923 1751440 4 := GapSevenSpan.ofCoverage card_pair3_0_0 cov_pair3_4_0_0
private theorem cov_pair3_4_1_0 : Tilt.Coverage 13 7 88000 34759 7717 15436 2 3 462000 1021 946082968562136083333 32 1751440 1827014 4 4 := Tilt.agree (xs:=[⟨78290,1306,1811988,1320102290384889622,11646,0,0,0,0,0,0⟩,⟨78370,1297,1827013,1327833773273489893,10258,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem proof_pair3_4_1 : GapSevenSpan 13 7 6 32 1751440 1827014 4 := GapSevenSpan.ofCoverage card_pair3_0_1 cov_pair3_4_1_0
private theorem cov_pair3_5_0_0 : Tilt.Coverage 13 7 310000 121347 26270 53392 2 3 2240587 4686 145824947039258834308869 32 1703923 1762721 5 5 := Tilt.agree (xs:=[⟨275752,4686,1762685,197337223156952221436,46795,0,0,0,0,0,0⟩,⟨275750,4686,1762710,197333722405781704652,46793,0,0,0,0,0,0⟩,⟨275750,4686,1762720,197333248208513670352,46839,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem proof_pair3_5_0 : GapSevenSpan 13 7 6 32 1703923 1762721 5 := GapSevenSpan.ofCoverage card_pair3_0_0 cov_pair3_5_0_0
private theorem cov_pair3_5_1_0 : Tilt.Coverage 13 7 88000 34759 7717 15436 2 3 462000 1021 946082968562136083333 32 1762721 1827014 5 5 := Tilt.agree (xs:=[⟨78390,1304,1827013,1325090722165704343,12715,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem proof_pair3_5_1 : GapSevenSpan 13 7 6 32 1762721 1827014 5 := GapSevenSpan.ofCoverage card_pair3_0_1 cov_pair3_5_1_0
private theorem cov_pair3_6_0_0 : Tilt.Coverage 13 7 88000 34759 7717 15436 2 3 462000 1021 946082968562136083333 32 1703923 1827014 6 6 := Tilt.agree (xs:=[⟨78549,1308,1827013,1329991565898557019,13738,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem proof_pair3_6_0 : GapSevenSpan 13 7 6 32 1703923 1827014 6 := GapSevenSpan.ofCoverage card_pair3_0_1 cov_pair3_6_0_0
private theorem cov_pair3_7_0_0 : Tilt.Coverage 13 7 88000 34759 7717 15436 2 3 462000 1021 946082968562136083333 32 1703923 1827014 7 7 := Tilt.agree (xs:=[⟨78611,1305,1827013,1334258528094144048,12893,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem proof_pair3_7_0 : GapSevenSpan 13 7 6 32 1703923 1827014 7 := GapSevenSpan.ofCoverage card_pair3_0_1 cov_pair3_7_0_0
private theorem cov_pair3_tail_0 : Tilt.Coverage 13 7 88000 34759 7717 15436 2 3 462000 1021 946082968562136083333 32 1827014 2044550 0 7 := Tilt.agree (xs:=[⟨78569,1306,1850059,1332686637587413330,0,0,0,0,0,0,0⟩,⟨78779,1307,1877241,1341019493047118160,0,0,0,0,0,0,0⟩,⟨78966,1308,1901249,1348410734064445030,0,0,0,0,0,0,0⟩,⟨79101,1309,1918140,1353630284184165285,0,0,0,0,0,0,0⟩,⟨78767,1269,1933140,1358100066067690808,0,0,0,0,0,0,0⟩,⟨78976,1271,1959329,1366003181678826979,0,0,0,0,0,0,0⟩,⟨79265,1272,1998241,1377793976388859198,0,0,0,0,0,0,0⟩,⟨79619,1274,2044549,1391940319876285702,0,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem cov_pair3_tail_8 : Tilt.Coverage 13 7 88000 34759 7717 15436 2 3 462000 1021 946082968562136083333 32 2044550 2423344 0 7 := Tilt.agree (xs:=[⟨79962,1276,2089176,1405685246860483950,0,0,0,0,0,0,0⟩,⟨80210,1275,2125513,1416932802497071818,0,0,0,0,0,0,0⟩,⟨80101,1240,2171128,1430447116621076154,0,0,0,0,0,0,0⟩,⟨80493,1243,2221976,1445990847419276234,0,0,0,0,0,0,0⟩,⟨80867,1245,2271866,1461351472860451628,0,0,0,0,0,0,0⟩,⟨80702,1209,2316545,1474791069904943517,0,0,0,0,0,0,0⟩,⟨81084,1211,2368855,1490667520230487504,0,0,0,0,0,0,0⟩,⟨81482,1213,2423343,1507367213077246493,0,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem cov_pair3_tail_16 : Tilt.Coverage 13 7 88000 34759 7717 15436 2 3 462000 1021 946082968562136083333 32 2423344 2867523 0 7 := Tilt.agree (xs:=[⟨81875,1216,2474845,1523294306934129762,0,0,0,0,0,0,0⟩,⟨81746,1182,2527884,1539115268897935916,0,0,0,0,0,0,0⟩,⟨82153,1184,2584792,1556486825794054197,0,0,0,0,0,0,0⟩,⟨82567,1187,2640296,1573610270206639125,0,0,0,0,0,0,0⟩,⟨82422,1154,2694694,1589927716253940516,0,0,0,0,0,0,0⟩,⟨82832,1156,2753153,1607745765489884414,0,0,0,0,0,0,0⟩,⟨83257,1159,2811252,1625637370396585984,0,0,0,0,0,0,0⟩,⟨83100,1127,2867522,1642563853009819876,0,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem cov_pair3_tail_24 : Tilt.Coverage 13 7 88000 34759 7717 15436 2 3 462000 1021 946082968562136083333 32 2867523 3357466 0 7 := Tilt.agree (xs:=[⟨83531,1130,2927754,1660914642193922889,0,0,0,0,0,0,0⟩,⟨83945,1132,2987669,1679358960281233049,0,0,0,0,0,0,0⟩,⟨83796,1102,3046124,1696961259706654608,0,0,0,0,0,0,0⟩,⟨84249,1106,3107927,1715819038528440837,0,0,0,0,0,0,0⟩,⟨84668,1108,3169618,1734794434790879963,0,0,0,0,0,0,0⟩,⟨84513,1079,3230402,1753093117887248831,0,0,0,0,0,0,0⟩,⟨84956,1082,3294274,1772574650022910073,0,0,0,0,0,0,0⟩,⟨85397,1085,3357465,1792059282418435917,0,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem cov_pair3_tail_32 : Tilt.Coverage 13 7 88000 34759 7717 15436 2 3 462000 1021 946082968562136083333 32 3357466 3566881 0 7 := Tilt.agree (xs:=[⟨85238,1057,3420769,1811074938236102994,0,0,0,0,0,0,0⟩,⟨85685,1060,3486100,1831042718416405047,0,0,0,0,0,0,0⟩,⟨86128,1063,3550391,1850906949893629326,0,0,0,0,0,0,0⟩,⟨85383,1021,3566880,1855850231212640432,0,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem proof_pair3_tail (g : ℕ) (hg : g≤7) : GapSevenSpan 13 7 6 32 1827014 3566881 g := by
  intro h L hh hd hi hj
  exact ⟨88000,34759,7717,15436,462000,1021,946082968562136083333,card_pair3_0_1, ((((cov_pair3_tail_0.join cov_pair3_tail_8).join cov_pair3_tail_16).join cov_pair3_tail_24).join cov_pair3_tail_32) h L g hh hd hi hj (Nat.zero_le _) hg⟩
theorem plan_pair3_13_32 : GapSeven 13 7 6 32 := by
  intro g hg
  interval_cases g
  · exact ((proof_pair3_0_0.join proof_pair3_0_1).join (proof_pair3_tail 0 (by decide)))
  · exact ((proof_pair3_1_0.join proof_pair3_1_1).join (proof_pair3_tail 1 (by decide)))
  · exact ((proof_pair3_2_0.join proof_pair3_2_1).join (proof_pair3_tail 2 (by decide)))
  · exact ((proof_pair3_3_0.join proof_pair3_3_1).join (proof_pair3_tail 3 (by decide)))
  · exact ((proof_pair3_4_0.join proof_pair3_4_1).join (proof_pair3_tail 4 (by decide)))
  · exact ((proof_pair3_5_0.join proof_pair3_5_1).join (proof_pair3_tail 5 (by decide)))
  · exact (proof_pair3_6_0.join (proof_pair3_tail 6 (by decide)))
  · exact (proof_pair3_7_0.join (proof_pair3_tail 7 (by decide)))
end Aster71.Bevel
end

section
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

theorem cap₇ (hu : Raw.index H = 7) : endWeight H ≤ 2 := by
  refine Finset.sup_le fun x hx => ?_
  have hh : Contact.ord x ≤ 7 := (show Contact.ord x ≤ Raw.index H from
    Finset.le_sup (f:=Finsupp.weight Fin.val) hx).trans hu.le
  rw [tag_eq]
  rw [ord_eq] at hh
  omega

theorem Trace.haltFlexibleNarrow (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (h₇ : Raw.index H=7)
    (hx : Banner.width (toE H)=7 → Clipped.endWeight (toE H) ≤ 1)
    (h1007 : D.natDegree ≤ 1007)
    (hp : FlexiblePlanNarrow H.totalDegree (Raw.index H)) : False := by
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
  exact rejectNarrow hh.full table hh.large hh.band (hh.toAtom.short g.seed) h₇ hx hφ hf
    ρ h₀ hroof p.toBasics (hs n hn) (h1007.trans (by decide)) he
    (fun z hz i j h₁ h₂ => τ.further hh hu hμ hφ hallow hy hz h₁ h₂)


theorem Trace.seventh (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H = 7) (hb : 11≤H.totalDegree ∧ H.totalDegree≤16) :
    False := by
  have hGate : floorCash (Raw.index H) ≤ cash H.totalDegree (Raw.index H) := by
    rw [hu]
    obtain ⟨hl,hr⟩ := hb
    interval_cases H.totalDegree <;> decide
  have pair : Banner.width (toE H)=7 → Clipped.endWeight H=2 → False :=
    fun hq htop => τ.seventhPair g hh hu hb hq htop hGate
  by_cases h14 : H.totalDegree=14
  · exact τ.seventh14Flat g hh hu h14 τ.short (by simpa only [h14,hu] using hGate)
      plan_narrowFour14 plan_flatWidth6_14_33 plan_cropWidth6_14_32 pair
  by_cases h13 : H.totalDegree=13
  · exact τ.seventh13Pair g hh hu h13 (by simpa only [h13,hu] using hGate) (by decide)
      plan_narrowFour13 plan_cropWidth6_13_33 plan_pair2_13_32 plan_pair3_13_32 pair
  by_cases hSmall : H.totalDegree≤12
  · refine τ.seventhIndexDispatch g hh hu rfl (by omega) (by omega) τ.short
      (by simpa only [hu] using hGate) ?_ ?_ ?_ pair
    · refine seventhGraphIncome hb.1 (by omega) ?_
      obtain ⟨hl,_⟩ := hb
      interval_cases H.totalDegree <;> decide
    · obtain ⟨hl,_⟩ := hb
      interval_cases H.totalDegree
      · exact plan_narrowFour11
      · exact plan_narrowFour12
    · intro χ hχ
      obtain ⟨hl,_⟩ := hb
      rcases hχ with rfl|rfl <;> interval_cases H.totalDegree
      · exact plan_cropWidth6_11_32
      · exact plan_cropWidth6_12_32
      · exact plan_cropWidth6_11_33
      · exact plan_cropWidth6_12_33
  by_cases hx : Banner.width (toE H)=7 ∧ Clipped.endWeight H=2
  · exact pair hx.1 hx.2
  refine τ.haltFlexibleNarrow g hh (by omega) hu (fun hq => ?_) τ.short ?_
  · rw [base_top]
    have hh' := cap₇ hu
    exact Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hh' (fun he => hx ⟨hq,he⟩))
  rw [hu]
  have hlo : 15≤H.totalDegree := by omega
  obtain ⟨_,hhi⟩ := hb
  interval_cases H.totalDegree
  · exact plan_narrowFlex_7_15
  · exact plan_narrowFlex_7_16

end Aster71.Swell
end
end SeventhHalt
end

section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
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


/-- The ordinary tables and the separate argument at degree thirteen
leave just the equations of index six and degree at most sixteen. -/
theorem ordinary_cases (hc : core b u) (hs : ¬(u=7 ∧ (11≤b ∧ b≤16))) :
    FlexiblePlanB b u ∨ (u=6 ∧ 2≤b ∧ b≤17) := by
  have hl := (bounds hc).2.2.1
  have hr := (bounds hc).2.2.2.1
  unfold core narrow at hc
  interval_cases u
  · have h₁ : 15≤b := by omega
    have h₂ : b≤20 := by omega
    interval_cases b
    · exact Or.inl (flexible_of_planB plan_ord5_15)
    · exact Or.inl (flexible_of_planB plan_ord5_16)
    · exact Or.inl (flexible_of_planB plan_ord5_17)
    · exact Or.inl (flexible_of_planB plan_ord5_18)
    · exact Or.inl (flexible_of_planB plan_ord5_19)
    · exact Or.inl (flexible_of_planB plan_ext_5_20)
  · have h₁ : 2≤b := by omega
    have h₂ : b≤22 := by omega
    interval_cases b
    · exact Or.inr ⟨rfl,by decide,by decide⟩
    · exact Or.inr ⟨rfl,by decide,by decide⟩
    · exact Or.inr ⟨rfl,by decide,by decide⟩
    · exact Or.inr ⟨rfl,by decide,by decide⟩
    · exact Or.inr ⟨rfl,by decide,by decide⟩
    · exact Or.inr ⟨rfl,by decide,by decide⟩
    · exact Or.inr ⟨rfl,by decide,by decide⟩
    · exact Or.inr ⟨rfl,by decide,by decide⟩
    · exact Or.inr ⟨rfl,by decide,by decide⟩
    · exact Or.inr ⟨rfl,by decide,by decide⟩
    · exact Or.inr ⟨rfl,by decide,by decide⟩
    · exact Or.inr ⟨rfl,by decide,by decide⟩
    · exact Or.inr ⟨rfl,by decide,by decide⟩
    · exact Or.inr ⟨rfl,by decide,by decide⟩
    · exact Or.inr ⟨rfl,by decide,by decide⟩
    · exact Or.inr ⟨rfl,by decide,by decide⟩
    · exact Or.inl (flexible_of_planB plan_ord6_18)
    · exact Or.inl (flexible_of_planB plan_ord6_19)
    · exact Or.inl (flexible_of_planB plan_ord6_20)
    · exact Or.inl (flexible_of_planB plan_ord6_21)
    · exact Or.inl (flexible_of_planB plan_ext_6_22)
  · have h₁ : 3≤b := by omega
    have h₂ : b≤24 := by omega
    interval_cases b
    · exact Or.inl (flexible_of_planB plan_ord7_3)
    · exact Or.inl (flexible_of_planB plan_ord7_4)
    · exact Or.inl (flexible_of_planB plan_ord7_5)
    · exact Or.inl (flexible_of_planB plan_ord7_6)
    · exact Or.inl (flexible_of_planB plan_ord7_7)
    · exact Or.inl (flexible_of_planB plan_ord7_8)
    · exact Or.inl plan_flex_7_9
    · exact Or.inl plan_flex_7_10
    · exact (hs ⟨rfl,by decide⟩).elim
    · exact (hs ⟨rfl,by decide⟩).elim
    · exact (hs ⟨rfl,by decide⟩).elim
    · exact (hs ⟨rfl,by decide⟩).elim
    · exact (hs ⟨rfl,by decide⟩).elim
    · exact (hs ⟨rfl,by decide⟩).elim
    · exact Or.inl plan_flex_7_17
    · exact Or.inl plan_flex_7_18
    · exact Or.inl (flexible_of_planB plan_ord7_19)
    · exact Or.inl (flexible_of_planB plan_ord7_20)
    · exact Or.inl (flexible_of_planB plan_ord7_21)
    · exact Or.inl (flexible_of_planB plan_ord7_22)
    · exact Or.inl (flexible_of_planB plan_ord7_23)
    · exact Or.inl (flexible_of_planB plan_ord7_24)
  · have h₁ : 3≤b := by omega
    have h₂ : b≤27 := by omega
    interval_cases b
    · exact Or.inl (flexible_of_planB plan_ord8_3)
    · exact Or.inl (flexible_of_planB plan_ord8_4)
    · exact Or.inl (flexible_of_planB plan_ord8_5)
    · exact Or.inl (flexible_of_planB plan_ord8_6)
    · exact Or.inl (flexible_of_planB plan_ord8_7)
    · exact Or.inl (flexible_of_planB plan_ord8_8)
    · exact Or.inl (flexible_of_planB plan_ord8_9)
    · exact Or.inl (flexible_of_planB plan_ord8_10)
    · exact Or.inl (flexible_of_planB plan_ord8_11)
    · exact Or.inl (flexible_of_planB plan_ord8_12)
    · exact Or.inl (flexible_of_planB plan_ord8_13)
    · exact Or.inl (flexible_of_planB plan_ord8_14)
    · exact Or.inl (flexible_of_planB plan_ord8_15)
    · exact Or.inl (flexible_of_planB plan_ord8_16)
    · exact Or.inl (flexible_of_planB plan_ord8_17)
    · exact Or.inl (flexible_of_planB plan_ord8_18)
    · exact Or.inl (flexible_of_planB plan_ord8_19)
    · exact Or.inl (flexible_of_planB plan_ord8_20)
    · exact Or.inl (flexible_of_planB plan_ord8_21)
    · exact Or.inl (flexible_of_planB plan_ord8_22)
    · exact Or.inl (flexible_of_planB plan_ord8_23)
    · exact Or.inl (flexible_of_planB plan_ord8_24)
    · exact Or.inl (flexible_of_planB plan_ord8_25)
    · exact Or.inl (flexible_of_planB plan_ord8_26)
    · exact Or.inl (flexible_of_planB plan_ext_8_27)
  · have h₁ : 3≤b := by omega
    have h₂ : b≤29 := by omega
    interval_cases b
    · exact Or.inl (flexible_of_planB plan_ord9_3)
    · exact Or.inl (flexible_of_planB plan_ord9_4)
    · exact Or.inl (flexible_of_planB plan_ord9_5)
    · exact Or.inl (flexible_of_planB plan_ord9_6)
    · exact Or.inl (flexible_of_planB plan_ord9_7)
    · exact Or.inl (flexible_of_planB plan_ord9_8)
    · exact Or.inl (flexible_of_planB plan_ord9_9)
    · exact Or.inl (flexible_of_planB plan_ord9_10)
    · exact Or.inl (flexible_of_planB plan_ord9_11)
    · exact Or.inl (flexible_of_planB plan_ord9_12)
    · exact Or.inl (flexible_of_planB plan_ord9_13)
    · exact Or.inl (flexible_of_planB plan_ord9_14)
    · exact Or.inl (flexible_of_planB plan_ord9_15)
    · exact Or.inl (flexible_of_planB plan_ord9_16)
    · exact Or.inl (flexible_of_planB plan_ord9_17)
    · exact Or.inl (flexible_of_planB plan_ord9_18)
    · exact Or.inl (flexible_of_planB plan_ord9_19)
    · exact Or.inl (flexible_of_planB plan_ord9_20)
    · exact Or.inl (flexible_of_planB plan_ord9_21)
    · exact Or.inl (flexible_of_planB plan_ord9_22)
    · exact Or.inl (flexible_of_planB plan_ord9_23)
    · exact Or.inl (flexible_of_planB plan_ord9_24)
    · exact Or.inl (flexible_of_planB plan_ord9_25)
    · exact Or.inl (flexible_of_planB plan_ord9_26)
    · exact Or.inl (flexible_of_planB plan_ord9_27)
    · exact Or.inl (flexible_of_planB plan_ord9_28)
    · exact Or.inl (flexible_of_planB plan_ext_9_29)
  · have h₁ : 4≤b := by omega
    have h₂ : b≤35 := by omega
    interval_cases b
    · exact Or.inl (flexible_of_planB plan_ord10_4)
    · exact Or.inl (flexible_of_planB plan_ord10_5)
    · exact Or.inl (flexible_of_planB plan_ord10_6)
    · exact Or.inl (flexible_of_planB plan_ord10_7)
    · exact Or.inl (flexible_of_planB plan_ord10_8)
    · exact Or.inl (flexible_of_planB plan_ord10_9)
    · exact Or.inl (flexible_of_planB plan_ord10_10)
    · exact Or.inl (flexible_of_planB plan_ord10_11)
    · exact Or.inl (flexible_of_planB plan_ord10_12)
    · exact Or.inl (flexible_of_planB plan_ord10_13)
    · exact Or.inl (flexible_of_planB plan_ord10_14)
    · exact Or.inl (flexible_of_planB plan_ord10_15)
    · exact Or.inl (flexible_of_planB plan_ord10_16)
    · exact Or.inl (flexible_of_planB plan_ord10_17)
    · exact Or.inl (flexible_of_planB plan_ord10_18)
    · exact Or.inl (flexible_of_planB plan_ord10_19)
    · exact Or.inl (flexible_of_planB plan_ord10_20)
    · exact Or.inl (flexible_of_planB plan_ord10_21)
    · exact Or.inl (flexible_of_planB plan_ord10_22)
    · exact Or.inl (flexible_of_planB plan_ord10_23)
    · exact Or.inl (flexible_of_planB plan_ord10_24)
    · exact Or.inl (flexible_of_planB plan_ord10_25)
    · exact Or.inl (flexible_of_planB plan_ord10_26)
    · exact Or.inl (flexible_of_planB plan_ext_10_27)
    · exact Or.inl (flexible_of_planB plan_ext_10_28)
    · exact Or.inl (flexible_of_planB plan_ext_10_29)
    · exact Or.inl (flexible_of_planB plan_ext_10_30)
    · exact Or.inl (flexible_of_planB plan_ext_10_31)
    · exact Or.inl (flexible_of_planB plan_ext_10_32)
    · exact Or.inl (flexible_of_planB plan_ext_10_33)
    · exact Or.inl (flexible_of_planB plan_ext_10_34)
    · exact Or.inl (flexible_of_planB plan_ext_10_35)
  · have h₁ : 4≤b := by omega
    have h₂ : b≤31 := by omega
    interval_cases b
    · exact Or.inl (flexible_of_planB plan_ext_11_4)
    · exact Or.inl (flexible_of_planB plan_ext_11_5)
    · exact Or.inl (flexible_of_planB plan_ext_11_6)
    · exact Or.inl (flexible_of_planB plan_ord11_7)
    · exact Or.inl (flexible_of_planB plan_ord11_8)
    · exact Or.inl (flexible_of_planB plan_ord11_9)
    · exact Or.inl (flexible_of_planB plan_ord11_10)
    · exact Or.inl (flexible_of_planB plan_ord11_11)
    · exact Or.inl (flexible_of_planB plan_ord11_12)
    · exact Or.inl (flexible_of_planB plan_ord11_13)
    · exact Or.inl (flexible_of_planB plan_ord11_14)
    · exact Or.inl (flexible_of_planB plan_ext_11_15)
    · exact Or.inl (flexible_of_planB plan_ext_11_16)
    · exact Or.inl (flexible_of_planB plan_ext_11_17)
    · exact Or.inl (flexible_of_planB plan_ord11_18)
    · exact Or.inl (flexible_of_planB plan_ord11_19)
    · exact Or.inl (flexible_of_planB plan_ord11_20)
    · exact Or.inl (flexible_of_planB plan_ord11_21)
    · exact Or.inl (flexible_of_planB plan_ext_11_22)
    · exact Or.inl (flexible_of_planB plan_ext_11_23)
    · exact Or.inl (flexible_of_planB plan_ext_11_24)
    · exact Or.inl (flexible_of_planB plan_ext_11_25)
    · exact Or.inl (flexible_of_planB plan_ext_11_26)
    · exact Or.inl (flexible_of_planB plan_ext_11_27)
    · exact Or.inl (flexible_of_planB plan_ext_11_28)
    · exact Or.inl (flexible_of_planB plan_ext_11_29)
    · exact Or.inl (flexible_of_planB plan_ext_11_30)
    · exact Or.inl (flexible_of_planB plan_ext_11_31)
  · have h₁ : 12≤b := by omega
    have h₂ : b≤26 := by omega
    interval_cases b
    · exact Or.inl (flexible_of_planB plan_ext_12_12)
    · exact Or.inl (flexible_of_planB plan_ext_12_13)
    · exact Or.inl (flexible_of_planB plan_ord12_14)
    · exact Or.inl (flexible_of_planB plan_ord12_15)
    · exact Or.inl (flexible_of_planB plan_ext_12_16)
    · exact Or.inl (flexible_of_planB plan_ext_12_17)
    · exact Or.inl (flexible_of_planB plan_ext_12_18)
    · exact Or.inl (flexible_of_planB plan_ext_12_19)
    · exact Or.inl (flexible_of_planB plan_ext_12_20)
    · exact Or.inl (flexible_of_planB plan_ext_12_21)
    · exact Or.inl (flexible_of_planB plan_ext_12_22)
    · exact Or.inl (flexible_of_planB plan_ext_12_23)
    · exact Or.inl (flexible_of_planB plan_ext_12_24)
    · exact Or.inl (flexible_of_planB plan_ext_12_25)
    · exact Or.inl (flexible_of_planB plan_ext_12_26)


theorem Trace.index_six (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) :
    Raw.index H = 6 ∧ 2≤H.totalDegree ∧ H.totalDegree≤16 := by
  by_cases hs : Raw.index H=7 ∧ (11≤H.totalDegree ∧ H.totalDegree≤16)
  · exact (τ.seventh g hh hs.1 hs.2).elim
  rcases ordinary_cases hh.band hs with hp|hp
  · exact (τ.haltFlexibleB g hh (bounds hh.band).2.2.2.1 hp).elim
  obtain ⟨h₆,hl,hr⟩ := hp
  by_cases h17 : H.totalDegree=17
  · refine (τ.indexSix17 g hh h₆ h17 (by decide) (by decide) plan_narrowFour17 ?_).elim
    intro χ hχ
    rcases hχ with rfl|rfl
    · exact plan_cropWidth6_17_30
    · exact plan_cropWidth6_17_31
  exact ⟨h₆,hl,by omega⟩

end Aster71.Swell
end
end
end

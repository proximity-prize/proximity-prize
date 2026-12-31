import ProximityPrize.SubmissionLower.BevelQuartic
import ProximityPrize.SubmissionLower.Slateord7_14
import ProximityPrize.SubmissionLower.LinearGraph
import ProximityPrize.SubmissionLower.AffineQuick

set_option linter.all false
set_option Elab.async false

section UnitDuoVoucher
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.Affine
open Finset FourthMotion
variable {σ : Scheme} {a b u w z p f l e c t q i j x v k : ℕ} {xs : List Node}

def scaleV (f : ℕ) := if f=2 then DoubleCut.rate 2 else Banner.scale
def shiftV (f q : ℕ) := if f=2 then 4 else q
def orderV (b u f q a w z p : ℕ) :=
  ∀ t, (FourthMotion.row ⟨a-b,w-u,z-2,p-f,2*z-4⟩ (scaleV f) (shiftV f q) t).card ≤
    (FourthMotion.row ⟨a,w,z,p,2*z⟩ (scaleV f) 0 t).card

def planV (b u f q a w z p : ℕ) :=
  if f=2 then Duo.plan a w z p (2*z) b u
  else FourthMotion.plan a w z p (2*z) b u f q

theorem planV_sound (ha : FourthMotion.zone a w z p (2*z)) (hb : FourthMotion.zone (a-b) (w-u) (z-2) (p-f) (2*z-4))
    (h : orderV b u f q a w z p) :
    (planV b u f q a w z p).Sound
      (FourthMotion.increment ⟨a,w,z,p,2*z⟩ ⟨a-b,w-u,z-2,p-f,2*z-4⟩ (scaleV f) (shiftV f q)) := by
  by_cases he : f=2
  · subst f
    exact Duo.sound ha hb h
  simp only [planV,scaleV,shiftV,if_neg he] at *
  apply FourthMotion.sound ha hb
  simpa only [orderV,scaleV,shiftV,if_neg he] using h

def checkV (b u f q a w z p v i x c : ℕ) (xs : List Node) :=
  match (planV b u f q a w z p).scaled w v q 0 i x xs with
  | none => false
  | some y => decide (y≤c)

structure Voucher (σ : Scheme) (b u f q a w z p l e c : ℕ) : Prop extends Basics σ b u a w l e where
  supply : orderV b u f q a w z p → ∃ r : ℕ → ℕ,
    (∑ t ∈ range (w+1),FourthMotion.increment ⟨a,w,z,p,2*z⟩ ⟨a-b,w-u,z-2,p-f,2*z-4⟩ (scaleV f) (shiftV f q) t*r t)≤c ∧
      ∀ t≤w,Mixed σ b u a w l e q t (r t)

theorem voucher (h : pageMix σ b u a w l e i x xs=true)
    (ok : FourthMotion.zone a w z p (2*z) ∧ FourthMotion.zone (a-b) (w-u) (z-2) (p-f) (2*z-4) ∧
      0<q ∧ q≤u ∧ stride σ=radius v)
    (hc : checkV b u f q a w z p v i x c xs=true) :
    Voucher σ b u f q a w z p l e c := by
  obtain ⟨ha,hb,hq,hu,hv⟩ := ok
  obtain ⟨hh,h'⟩ := page_basic h
  refine ⟨hh,fun hn => ⟨bdr v q i x xs,?_,?_⟩⟩
  · unfold checkV at hc
    split at hc
    · contradiction
    rename_i y hy
    rw [range_eq_Ico]
    exact (RowPlan.scaled_sound (planV_sound ha hb hn) (Nat.zero_le _) hq hy).trans (of_decide_eq_true hc)
  intro t ht
  have h₀ := bdr_mix hh.positive hu ht h'
  rw [hv] at h₀
  exact h₀
end Aster71.Swell.Affine
end
end UnitDuoVoucher

section UnitDuoSelect
set_option autoImplicit false
set_option linter.unusedSectionVars false

section
/-! Every interpolated polynomial must exhaust the regular sample budget. -/
set_option maxHeartbeats 3400000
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

theorem regularSimple (h : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget σ b u₁<I₀.card) (hx : floorCash u₁≤fuel σ b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (hσ : σ.2=false)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom) :
    ∃ (B₁ : Box Coord) (v₀ : K → Scale Φ),Tile B₁ (lengthX σ b u₁) (height σ u₁) ∧
      Setting B₁ H φ b u₁ 6 (clearSet H J I₀) J v₀ ((wage σ b u₁:ℚ)^2) (117790/6) := by
  have hs : clearSet H J I₀⊆I₀ := filter_subset _ _
  have ht := (clear_price h g hn hx).2
  have hh := h.restrict hs (card_pos.mp (by have := ht.1;omega))
  have he : ∀ z∈clearSet H J I₀,eval (J z) (pderiv 3 H)≠0 := fun z hz => (mem_filter.mp hz).2
  obtain ⟨_,_,_,_,hv,hs',_⟩ := bounds hp
  have had : 0<height σ u₁ ∧ height σ u₁<lengthX σ b u₁ := by
    simpa [height,lengthX,hσ] using And.intro hv hs'
  obtain ⟨B,hB⟩ := tile had.1 had.2
  have hT : B.Scene H (clearSet H J I₀) J (fun _ => 1)
      (((wage σ b u₁:ℚ)^2)/(6:ℚ)^2) (117790/(6:ℚ)) := by
    simp only [lengthX,height,hσ,Bool.false_eq_true,ite_false] at hB
    simpa only [wage,hσ,Bool.false_eq_true,ite_false] using tile_rates hh g hp hB ht hr he
  obtain ⟨v,hv⟩ := has_setting (A₀:=((wage σ b u₁:ℚ)^2)) (l₀:=6) hφ hf
    (h.model hB.toRoom) (by decide) (by simpa only [Nat.cast_ofNat] using hT) he
  exact ⟨B,v,hB,hv⟩




def Highway (σ : Scheme) (φ : MvPolynomial Coord E →ₐ[E] Φ) (δ : Derivation ℤ Φ Φ)
    (d₀ : Derivation ℤ E E) (H : MvPolynomial Coord E) (J : K → Coord → E) (I₀ : Finset K)
    (b u : ℕ) :=
  (σ.2=false ∧ stride σ=1 ∧ Follows φ H d₀ δ) ∨
    (Path σ φ δ d₀ H b ∧ (u=6 ∨ u=7) ∧ ∀ z∈I₀,eval (J z) (pderiv 3 (pderiv 3 H))≠0)

theorem alongside (h : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget σ b u₁<I₀.card) (hx : floorCash u₁≤fuel σ b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (hs : Highway σ φ δ g.d H J I₀ b u₁)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom) :
    Follows φ H g.d δ ∧ Plane.Multiplicity φ δ (stride σ) ∧
    ∃ (B₁ : Box Coord) (v₀ : K → Scale Φ),Tile B₁ (lengthX σ b u₁) (height σ u₁) ∧
      Setting B₁ H φ b u₁ 6 (clearSet H J I₀) J v₀ ((wage σ b u₁:ℚ)^2) (117790/6) := by
  rcases hs with ⟨hσ,hs,hh⟩|⟨path,hu,he⟩
  · exact ⟨hh,by rw [hs];exact Plane.single φ δ,regularSimple h g hn hx hp hr hσ hφ hf⟩
  refine ⟨path.follows,path.mult,?_⟩
  rcases hu with hu|hu
  · exact regular h g hn hx hp hr hu path he hφ hf
  exact regular7 h g hn hx hp hr hu path he hφ hf

theorem duoWiden {z₀ p₀ r₂ : ℕ} :
    FourthMotion.roof φ l ⟨a,w,z₀,p₀,2*z₀⟩ (scaleV r₂) t ≤ DoubleCut.roofC φ l a w z₀ p₀ r₂ t := by
  refine Banner.palette_mono le_rfl (Submodule.map_mono ?_)
  intro F hF
  refine DoubleCut.tail_memC.mpr fun x hx => ?_
  obtain ⟨ha,hw,hz,hp,_,ht⟩ := FourthMotion.mem_strip.mp (FourthMotion.mem_box.mp hF x hx)
  refine DoubleCut.strip_memC.mpr ⟨ha,hw,(Clipped.tag_eq x).symm.le.trans hz,
    (DoubleCut.tag_eq x).symm.le.trans hp,?_⟩
  have he : scaleV r₂=DoubleCut.rate r₂ := by
    funext j
    by_cases h : r₂=2 <;> simp [scaleV,DoubleCut.rate,h]
  rw [he] at ht
  exact ht

theorem duoGuard {z₀ p₀ r₂ : ℕ} [CharP Φ 2130706433]
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (hsep : φ (pderiv 3 H)≠0) (hd : Follows φ H d₀ δ)
    (hb : H.totalDegree<2130706433) (hsmall : H.totalDegree*a<2130706433)
    (hv : Plane.Multiplicity φ δ (stride σ)) (hu : Banner.width H*n<6*stride σ*(k+1))
    (h₀ : h≠0) (hroof : h∈FourthMotion.roof φ l ⟨a,w,z₀,p₀,2*z₀⟩ (scaleV r₂) (n+1))
    (hW : r₂=2 → DoubleCut.spanIndex 2 H=4 ∧ Banner.width H=6) :
    Guarded E δ h k := by
  by_cases he : r₂=2
  · subst r₂
    rw [(hW rfl).2] at hu
    exact Plane.pair_guarded hφ hf hsep hd hb hsmall hv hu h₀ (duoWiden hroof) (Or.inl rfl) (hW rfl).1
  rw [scaleV,if_neg he] at hroof
  exact Plane.guarded hφ hf hsep hd hb hsmall hv hu h₀ (FourthMotion.ordinary hroof)

theorem selectDuo {z₀ p₀ r₂ : ℕ} (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget σ b u₁<I₀.card) (hx : floorCash u₁≤fuel σ b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (hpath : Highway σ φ δ g.d H J I₀ b u₁)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈FourthMotion.roof φ l ⟨a,w,z₀,p₀,2*z₀⟩ (scaleV r₂) (n+1))
    (hW : r₂=2 → DoubleCut.spanIndex 2 H=4 ∧ Banner.width H=6)
    (hsmall : b*a<2130706433) (hl : l<18000000)
    (hμ : 0<μ) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : Banner.width H*n<6*stride σ*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((fuel σ b u₁:ℚ)+18) < shared l k μ τ (cost σ b u₁ a w)
      (cost σ b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨hd,hv,B,v,hB,hSet⟩ := alongside hh g hn hx hp hr hpath hφ hf
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hguard := duoGuard hφ hf hsep hd hb hsmall hv hu h₀ hroof hW
  have hfull : h∈Banner.roof φ l a w (w+1) := by
    refine (Banner.palette_mono le_rfl (Submodule.map_mono ?_)) (duoWiden hroof)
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

theorem selectDuoF {z₀ p₀ r₂ : ℕ} (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget σ b u₁<I₀.card) (hx : floorCash u₁≤fuel σ b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (hpath : Highway σ φ δ g.d H J I₀ b u₁)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈FourthMotion.roof φ l ⟨a,w,z₀,p₀,2*z₀⟩ (scaleV r₂) (n+1))
    (hW : r₂=2 → DoubleCut.spanIndex 2 H=4 ∧ Banner.width H=6)
    (hsmall : b*a<2130706433) (hl : l<18000000)
    (hμ : 0<μ) (hk₀ : 0<k) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : Banner.width H*n<6*stride σ*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((fuel σ b u₁:ℚ)+18) < sharpened l k μ τ (cost σ b u₁ a w)
      (cost σ b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨hd,hv,B,v,hB,hSet⟩ := alongside hh g hn hx hp hr hpath hφ hf
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hguard := duoGuard hφ hf hsep hd hb hsmall hv hu h₀ hroof hW
  have hfull : h∈Banner.roof φ l a w (w+1) := by
    refine (Banner.palette_mono le_rfl (Submodule.map_mono ?_)) (duoWiden hroof)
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

theorem rejectDuo {z₀ p₀ r₂ : ℕ} (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget σ b u₁<I₀.card) (hp : core b u₁) (hr : ShortEq k₀ H)
    (hpath : Highway σ φ δ g.d H J I₀ b u₁)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈FourthMotion.roof φ l ⟨a,w,z₀,p₀,2*z₀⟩ (scaleV r₂) (n+1))
    (hW : r₂=2 → DoubleCut.spanIndex 2 H=4 ∧ Banner.width H=6)
    (page : Basics σ b u₁ a w l e)
    (hs : Mixed σ b u₁ a w l e (Banner.width H) n r)
    (hd : d≤1032) (he : e≤m)
    (ht : ∀z∈clearSet H J I₀,∀ i j : ℕ,47244*j+d*i≤r → hazard u₁*j≤m →
      h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)) :
    False := by
  rcases hs with hs | hs
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    refine (hcost.toll hp page.bound hμ hk).not_gt
      (selectDuo hh g hn page.floor hp hr hpath hφ hf ρ h₀ hroof hW page.small page.bound
        hμ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47244:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    have hk₀ : 0<k := by exact_mod_cast ho.step
    refine (hcost.toll hp page.bound hμ hk₀ hk).not_gt
      (selectDuoF hh g hn page.floor hp hr hpath hφ hf ρ h₀ hroof hW page.small page.bound
        hμ hk₀ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47244:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆



end Aster71.Swell.Affine
end
end
end UnitDuoSelect

section UnitAspen6x2r2p2q6m0
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Aster71.Swell.Affine

theorem road6x2r2p2q6m0a0e0 : pageMix ((32,0,false),false) 2 6 345000 131183 1656804 3762 3431 27505867 [⟨4456,27645527⟩,⟨5824,28092405⟩,⟨7192,28689654⟩,⟨9016,29615923⟩,⟨12207,31448429⟩,⟨16463,34252188⟩,⟨17568,34284053⟩,⟨19043,34529034⟩,⟨20517,34959372⟩,⟨22483,35758749⟩,⟨23957,36492260⟩,⟨25923,37612032⟩,⟨27888,38861217⟩,⟨30510,40686601⟩,⟨33950,43290697⟩,⟨35915,44860700⟩,⟨38537,47029364⟩,⟨43124,50982381⟩,⟨45745,53312264⟩,⟨49240,56481871⟩,⟨52004,59030588⟩,⟨55690,62476858⟩,⟨59375,65966979⟩,⟨64290,70678310⟩,⟨70433,76638085⟩,⟨78624,84677664⟩,⟨81081,87105627⟩,⟨84358,90411014⟩,⟨104425,111093020⟩,⟨131183,138684644⟩]=true := by decide +kernel
theorem leaf6x2r2p2q6m0a0e0 : Voucher ((32,0,false),false) 2 6 2 6 345000 131183 32665 56278 1656804 3762 127005076138189680723635 := by
  apply voucher (v:=6) road6x2r2p2q6m0a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Aster71.Swell.Affine
end UnitAspen6x2r2p2q6m0

section UnitAspen6x3r2p2q6m0
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Aster71.Swell.Affine

theorem road6x3r2p2q6m0a0e0 : pageMix ((32,0,false),false) 3 6 345000 128830 2364698 5150 2808 22527645 [⟨3648,22641706⟩,⟨4768,23007363⟩,⟨7383,24255345⟩,⟨9997,25756516⟩,⟨13484,28053518⟩,⟨14595,28101496⟩,⟨16078,28404504⟩,⟨17560,28916835⟩,⟨19537,29843623⟩,⟨21019,30677664⟩,⟨22996,31931865⟩,⟨24972,33311642⟩,⟨27608,35301364⟩,⟨31066,38102133⟩,⟨35678,42072088⟩,⟨40290,46224829⟩,⟨42925,48656579⟩,⟨46440,51951730⟩,⟨52925,58147900⟩,⟨56630,61739282⟩,⟨61572,66573501⟩,⟨70219,75122443⟩,⟨75160,80046310⟩,⟨81750,86646563⟩,⟨86691,91615333⟩,⟨93279,98261911⟩,⟨99867,104928634⟩,⟨108652,113843597⟩,⟨114417,119706527⟩,⟨128830,134551602⟩]=true := by decide +kernel
theorem leaf6x3r2p2q6m0a0e0 : Voucher ((32,0,false),false) 3 6 2 6 345000 128830 32079 55928 2364698 5150 118768103563080962402748 := by
  apply voucher (v:=6) road6x3r2p2q6m0a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x3r2p2q6m0a1e0 : pageMix ((32,0,false),false) 3 6 345000 128830 2364698 4594 2808 22527645 [⟨3648,22641706⟩,⟨4768,23007363⟩,⟨7383,24255345⟩,⟨9997,25756516⟩,⟨13484,28053518⟩,⟨14595,28101496⟩,⟨16078,28404504⟩,⟨17560,28916835⟩,⟨19537,29843623⟩,⟨21019,30677664⟩,⟨22996,31931865⟩,⟨24972,33311642⟩,⟨27608,35301364⟩,⟨31066,38102133⟩,⟨33042,39775695⟩,⟨35678,42072088⟩,⟨40290,46224829⟩,⟨42925,48656579⟩,⟨46440,51951730⟩,⟨50145,55475864⟩,⟨55087,60239777⟩,⟨60028,65058441⟩,⟨66617,71549403⟩,⟨71558,76454398⟩,⟨78146,83032745⟩,⟨84734,89645509⟩,⟨93520,98505462⟩,⟨100725,105798162⟩,⟨103608,108725245⟩,⟨128830,134747741⟩]=true := by decide +kernel
theorem leaf6x3r2p2q6m0a1e0 : Voucher ((32,0,false),false) 3 6 2 6 345000 128830 32079 55928 2364698 4594 118768505538600357821010 := by
  apply voucher (v:=6) road6x3r2p2q6m0a1e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Aster71.Swell.Affine
end UnitAspen6x3r2p2q6m0

section UnitAspen6x3r2p3q6m0
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Aster71.Swell.Affine

theorem road6x3r2p3q6m0a0e0 : pageMix ((32,0,false),false) 3 6 345000 137159 2380247 4809 2885 22919828 [⟨3748,23044679⟩,⟨4898,23426333⟩,⟨7583,24715987⟩,⟨10267,26263034⟩,⟨13848,28552658⟩,⟨15035,28614914⟩,⟨16620,28975865⟩,⟨18206,29561854⟩,⟨20319,30600756⟩,⟨21903,31526089⟩,⟨24016,32908261⟩,⟨26129,34421477⟩,⟨28947,36593368⟩,⟨32644,39638083⟩,⟨34757,41452849⟩,⟨37575,43937916⟩,⟨42505,48421833⟩,⟨45323,51044441⟩,⟨49080,54592402⟩,⟨53041,58383935⟩,⟨58323,63502996⟩,⟨63606,68678522⟩,⟨70649,75642908⟩,⟨75931,80903133⟩,⟨82975,87956049⟩,⟨90018,95041962⟩,⟨99410,104531538⟩,⟨107113,112341207⟩,⟨110195,115500685⟩,⟨137159,143321449⟩]=true := by decide +kernel
theorem leaf6x3r2p3q6m0a0e0 : Voucher ((32,0,false),false) 3 6 3 6 345000 137159 33742 58437 2380247 4809 144170884899628671654247 := by
  apply voucher (v:=6) road6x3r2p3q6m0a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Aster71.Swell.Affine
end UnitAspen6x3r2p3q6m0

section UnitAspen6x4r2p2q6m0
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Aster71.Swell.Affine

theorem road6x4r2p2q6m0a0e0 : pageMix ((32,0,false),false) 4 6 345000 127084 2434320 4916 2841 22782051 [⟨3690,22897568⟩,⟨4823,23267540⟩,⟨7467,24529278⟩,⟨10110,26046907⟩,⟨13636,28369107⟩,⟨14729,28414087⟩,⟨16187,28704009⟩,⟨17645,29196981⟩,⟨19589,30091542⟩,⟨21047,30899116⟩,⟨22991,32115423⟩,⟨24935,33456721⟩,⟨27527,35393335⟩,⟨30929,38125535⟩,⟨35465,42003776⟩,⟨40001,46066188⟩,⟨42593,48447368⟩,⟨46049,51674220⟩,⟨52427,57747921⟩,⟨56072,61271344⟩,⟨60932,66013873⟩,⟨69437,74405771⟩,⟨74297,79240941⟩,⟨80778,85722743⟩,⟨85638,90603942⟩,⟨92118,97134332⟩,⟨98598,103685419⟩,⟨107238,112445892⟩,⟨110073,115325773⟩,⟨127084,132865111⟩]=true := by decide +kernel
theorem leaf6x4r2p2q6m0a0e0 : Voucher ((32,0,false),false) 4 6 2 6 345000 127084 31644 56085 2434320 4916 119004966690749038232658 := by
  apply voucher (v:=6) road6x4r2p2q6m0a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x4r2p2q6m0a1e0 : pageMix ((32,0,false),false) 4 6 345000 127084 2434320 4385 2841 22782051 [⟨3690,22897568⟩,⟨4823,23267540⟩,⟨5956,23762079⟩,⟨7467,24529278⟩,⟨10110,26046907⟩,⟨13636,28369107⟩,⟨14729,28414087⟩,⟨16187,28704009⟩,⟨17645,29196981⟩,⟨19589,30091542⟩,⟨21047,30899116⟩,⟨22991,32115423⟩,⟨24935,33456721⟩,⟨27527,35393335⟩,⟨30929,38125535⟩,⟨32873,39760131⟩,⟨35465,42003776⟩,⟨40001,46066188⟩,⟨42593,48447368⟩,⟨46049,51674220⟩,⟨49694,55129196⟩,⟨54554,59800078⟩,⟨59414,64527736⟩,⟨65894,70897732⟩,⟨70754,75713582⟩,⟨77234,82173989⟩,⟨83714,88669677⟩,⟨92354,97372584⟩,⟨97315,102386899⟩,⟨127084,133075763⟩]=true := by decide +kernel
theorem leaf6x4r2p2q6m0a1e0 : Voucher ((32,0,false),false) 4 6 2 6 345000 127084 31644 56085 2434320 4385 119010692544365125171291 := by
  apply voucher (v:=6) road6x4r2p2q6m0a1e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Aster71.Swell.Affine
end UnitAspen6x4r2p2q6m0

section UnitAspen6x4r2p3q6m0
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Aster71.Swell.Affine

theorem road6x4r2p3q6m0a0e0 : pageMix ((32,0,false),false) 4 6 345000 134674 2469131 5101 2900 23253448 [⟨3767,23371510⟩,⟨4923,23749062⟩,⟨7622,25037103⟩,⟨10320,26586368⟩,⟨13918,28956166⟩,⟨15081,29007655⟩,⟨16633,29329072⟩,⟨18184,29871130⟩,⟨20254,30850410⟩,⟨21805,31730146⟩,⟨23875,33052321⟩,⟨25944,34505588⟩,⟨28704,36599468⟩,⟨32325,39544596⟩,⟨34394,41303246⟩,⟨37153,43714464⟩,⟨41981,48073316⟩,⟨44740,50625279⟩,⟨48419,54081058⟩,⟨55208,60578393⟩,⟨59087,64343625⟩,⟨64261,69410864⟩,⟨73314,78370026⟩,⟨78487,83529317⟩,⟨85385,90442966⟩,⟨90557,95647272⟩,⟨97455,102610434⟩,⟨106652,111925708⟩,⟨113550,118931179⟩,⟨134674,140703646⟩]=true := by decide +kernel
theorem leaf6x4r2p3q6m0a0e0 : Voucher ((32,0,false),false) 4 6 3 6 345000 134674 33534 57775 2469131 5101 142904720965955917350018 := by
  apply voucher (v:=6) road6x4r2p3q6m0a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x4r2p3q6m0a1e0 : pageMix ((32,0,false),false) 4 6 345000 134674 2469131 4550 2900 23253448 [⟨3767,23371510⟩,⟨4923,23749062⟩,⟨7622,25037103⟩,⟨10320,26586368⟩,⟨13918,28956166⟩,⟨15081,29007655⟩,⟨16633,29329072⟩,⟨18184,29871130⟩,⟨20254,30850410⟩,⟨21805,31730146⟩,⟨23875,33052321⟩,⟨25944,34505588⟩,⟨28704,36599468⟩,⟨32325,39544596⟩,⟨34394,41303246⟩,⟨37153,43714464⟩,⟨41981,48073316⟩,⟨44740,50625279⟩,⟨48419,54081058⟩,⟨52298,57777097⟩,⟨57471,62771090⟩,⟨62644,67822366⟩,⟨69542,74624923⟩,⟨74714,79763854⟩,⟨81612,86657093⟩,⟨88509,93584611⟩,⟨97707,102865232⟩,⟨100724,105917780⟩,⟨102988,108224151⟩,⟨134674,140914837⟩]=true := by decide +kernel
theorem leaf6x4r2p3q6m0a1e0 : Voucher ((32,0,false),false) 4 6 3 6 345000 134674 33534 57775 2469131 4550 142921628481150313567923 := by
  apply voucher (v:=6) road6x4r2p3q6m0a1e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Aster71.Swell.Affine
end UnitAspen6x4r2p3q6m0

section UnitAspen6x5r2p2q6m0
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Aster71.Swell.Affine

theorem road6x5r2p2q6m0a0e0 : pageMix ((32,0,false),false) 5 6 345000 127995 2399509 4951 2977 23877375 [⟨3867,23998307⟩,⟨5054,24385721⟩,⟨7825,25707648⟩,⟨10595,27297845⟩,⟨14290,29731518⟩,⟨15385,29772851⟩,⟨16847,30050794⟩,⟨18308,30527134⟩,⟨20257,31397117⟩,⟨21718,32185468⟩,⟨23666,33376781⟩,⟨25614,34694517⟩,⟨28213,36603737⟩,⟨31622,39303307⟩,⟨36169,43147308⟩,⟨40715,47182157⟩,⟨43313,49550623⟩,⟨46777,52763159⟩,⟨53170,58817126⟩,⟨56823,62331759⟩,⟨61694,67065623⟩,⟨70218,75448049⟩,⟨75089,80280613⟩,⟨81584,86760630⟩,⟨86454,91641454⟩,⟨92949,98174628⟩,⟨99444,104730042⟩,⟨108104,113498235⟩,⟨110945,116380490⟩,⟨127995,133962097⟩]=true := by decide +kernel
theorem leaf6x5r2p2q6m0a0e0 : Voucher ((32,0,false),false) 5 6 2 6 345000 127995 31871 56901 2399509 4951 126226020610062358742296 := by
  apply voucher (v:=6) road6x5r2p2q6m0a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x5r2p2q6m0a1e0 : pageMix ((32,0,false),false) 5 6 345000 127995 2399509 4416 2977 23877375 [⟨3867,23998307⟩,⟨5054,24385721⟩,⟨6241,24903625⟩,⟨7825,25707648⟩,⟨10595,27297845⟩,⟨14290,29731518⟩,⟨15385,29772851⟩,⟨16847,30050794⟩,⟨18308,30527134⟩,⟨20257,31397117⟩,⟨21718,32185468⟩,⟨23666,33376781⟩,⟨25614,34694517⟩,⟨28213,36603737⟩,⟨31622,39303307⟩,⟨33570,40921589⟩,⟨36169,43147308⟩,⟨40715,47182157⟩,⟨43313,49550623⟩,⟨46777,52763159⟩,⟨50430,56205401⟩,⟨55301,60863277⟩,⟨60172,65581341⟩,⟨66667,71943071⟩,⟨71537,76754014⟩,⟨78032,83212206⟩,⟨84527,89708165⟩,⟨93187,98414478⟩,⟨98159,103431536⟩,⟨127995,134192402⟩]=true := by decide +kernel
theorem leaf6x5r2p2q6m0a1e0 : Voucher ((32,0,false),false) 5 6 2 6 345000 127995 31871 56901 2399509 4416 126233214170940193666459 := by
  apply voucher (v:=6) road6x5r2p2q6m0a1e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Aster71.Swell.Affine
end UnitAspen6x5r2p2q6m0

section UnitAspen6x5r2p3q6m0
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Aster71.Swell.Affine

theorem road6x5r2p3q6m0a0e0 : pageMix ((32,0,false),false) 5 6 345000 133232 2399509 5064 3007 24107327 [⟨3905,24229607⟩,⟨5104,24621097⟩,⟨7901,25955596⟩,⟨10698,27561368⟩,⟨14428,30017943⟩,⟨15572,30064012⟩,⟨17099,30364358⟩,⟨18626,30876210⟩,⟨20662,31806423⟩,⟨22188,32646478⟩,⟨24224,33913541⟩,⟨26260,35311858⟩,⟨28975,37332429⟩,⟨32537,40183858⟩,⟨34573,41891058⟩,⟨37288,44235406⟩,⟨42038,48480730⟩,⟨44752,50969633⟩,⟨48372,54344419⟩,⟨55051,60696684⟩,⟨58868,64382456⟩,⟨63958,69344842⟩,⟨72864,78125754⟩,⟨77953,83185564⟩,⟨84740,89969691⟩,⟨89829,95078442⟩,⟨96615,101914317⟩,⟨105663,111062348⟩,⟨112449,117943443⟩,⟨133232,139359169⟩]=true := by decide +kernel
theorem leaf6x5r2p3q6m0a0e0 : Voucher ((32,0,false),false) 5 6 3 6 345000 133232 33175 56549 2399509 5064 144118197809552175915642 := by
  apply voucher (v:=6) road6x5r2p3q6m0a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x5r2p3q6m0a1e0 : pageMix ((32,0,false),false) 5 6 345000 133232 2399509 4517 3007 24107327 [⟨3905,24229607⟩,⟨5104,24621097⟩,⟨7901,25955596⟩,⟨10698,27561368⟩,⟨14428,30017943⟩,⟨15572,30064012⟩,⟨17099,30364358⟩,⟨18626,30876210⟩,⟨20662,31806423⟩,⟨22188,32646478⟩,⟨24224,33913541⟩,⟨26260,35311858⟩,⟨28975,37332429⟩,⟨32537,40183858⟩,⟨34573,41891058⟩,⟨37288,44235406⟩,⟨42038,48480730⟩,⟨44752,50969633⟩,⟨48372,54344419⟩,⟨52188,57956650⟩,⟨57278,62842984⟩,⟨62367,67788601⟩,⟨69153,74453963⟩,⟨74242,79493237⟩,⟨81028,86254674⟩,⟨87814,93053630⟩,⟨96863,102164585⟩,⟨99831,105161924⟩,⟨102058,107427692⟩,⟨133232,139588296⟩]=true := by decide +kernel
theorem leaf6x5r2p3q6m0a1e0 : Voucher ((32,0,false),false) 5 6 3 6 345000 133232 33175 56549 2399509 4517 144135941248648694949963 := by
  apply voucher (v:=6) road6x5r2p3q6m0a1e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Aster71.Swell.Affine
end UnitAspen6x5r2p3q6m0

section UnitAspen6x6r2p2q6m0
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Aster71.Swell.Affine

theorem road6x6r2p2q6m0a0e0 : pageMix ((32,0,false),false) 6 6 345000 128830 2503942 4819 2988 23957439 [⟨3881,24079005⟩,⟨5072,24467822⟩,⟨7852,25793991⟩,⟨10631,27389210⟩,⟨14338,29830173⟩,⟨15441,29872200⟩,⟨16912,30152895⟩,⟨18383,30633827⟩,⟨20346,31512138⟩,⟨21817,32307526⟩,⟨23779,33509582⟩,⟨25741,34838913⟩,⟨28357,36763250⟩,⟨31790,39484907⟩,⟨33752,41116424⟩,⟨36368,43358659⟩,⟨40946,47424901⟩,⟨43562,49811282⟩,⟨47050,53047882⟩,⟨53487,59146349⟩,⟨57165,62686415⟩,⟨62070,67454949⟩,⟨70653,75897773⟩,⟨75558,80765217⟩,⟨82098,87291471⟩,⟨88637,93849773⟩,⟨97357,102635360⟩,⟨105532,110903989⟩,⟨108802,114225172⟩,⟨128830,134888175⟩]=true := by decide +kernel
theorem leaf6x6r2p2q6m0a0e0 : Voucher ((32,0,false),false) 6 6 2 6 345000 128830 32079 57644 2503942 4819 132091219733450125542965 := by
  apply voucher (v:=6) road6x6r2p2q6m0a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x6r2p2q6m0a1e0 : pageMix ((32,0,false),false) 6 6 345000 128830 2503942 4299 2988 23957439 [⟨3881,24079005⟩,⟨5072,24467822⟩,⟨6263,24987480⟩,⟨7852,25793991⟩,⟨10631,27389210⟩,⟨14338,29830173⟩,⟨15441,29872200⟩,⟨16912,30152895⟩,⟨18383,30633827⟩,⟨20346,31512138⟩,⟨21817,32307526⟩,⟨23779,33509582⟩,⟨25741,34838913⟩,⟨28357,36763250⟩,⟨31790,39484907⟩,⟨33752,41116424⟩,⟨36368,43358659⟩,⟨40946,47424901⟩,⟨43562,49811282⟩,⟨47050,53047882⟩,⟨50728,56515371⟩,⟨55633,61207728⟩,⟨60537,65959454⟩,⟨67077,72367193⟩,⟨71981,77212973⟩,⟨78521,83717364⟩,⟨85061,90259583⟩,⟨93781,99027644⟩,⟨98788,104134970⟩,⟨128830,135126126⟩]=true := by decide +kernel
theorem leaf6x6r2p2q6m0a1e0 : Voucher ((32,0,false),false) 6 6 2 6 345000 128830 32079 57644 2503942 4299 132107121902831994752956 := by
  apply voucher (v:=6) road6x6r2p2q6m0a1e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Aster71.Swell.Affine
end UnitAspen6x6r2p2q6m0

section UnitAspen6x6r2p3q6m0
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Aster71.Swell.Affine

theorem road6x6r2p3q6m0a0e0 : pageMix ((32,0,false),false) 6 6 345000 134257 2518045 4932 3027 24272194 [⟨3932,24395360⟩,⟨5139,24789429⟩,⟨7955,26132809⟩,⟨10771,27749288⟩,⟨14526,30222189⟩,⟨15679,30268678⟩,⟨17218,30571636⟩,⟨18756,31087482⟩,⟨20808,32025449⟩,⟨22346,32872487⟩,⟨24398,34150029⟩,⟨26450,35559854⟩,⟨29186,37596712⟩,⟨32776,40471348⟩,⟨34827,42191533⟩,⟨37563,44554506⟩,⟨42350,48833664⟩,⟨45086,51343138⟩,⟨48734,54744512⟩,⟨55466,61147962⟩,⟨59312,64862121⟩,⟨64442,69863955⟩,⟨68288,73642860⟩,⟨73418,78714555⟩,⟨78547,83814463⟩,⟨85386,90650950⟩,⟨94362,99672539⟩,⟨106330,111764999⟩,⟨110319,115807984⟩,⟨134257,140493403⟩]=true := by decide +kernel
theorem leaf6x6r2p3q6m0a0e0 : Voucher ((32,0,false),false) 6 6 3 6 345000 134257 33430 57419 2518045 4932 151834808110249576041720 := by
  apply voucher (v:=6) road6x6r2p3q6m0a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x6r2p3q6m0a1e0 : pageMix ((32,0,false),false) 6 6 345000 134257 2518045 4400 3027 24272194 [⟨3932,24395360⟩,⟨5139,24789429⟩,⟨6345,25315644⟩,⟨7955,26132809⟩,⟨10771,27749288⟩,⟨14526,30222189⟩,⟨15679,30268678⟩,⟨17218,30571636⟩,⟨18756,31087482⟩,⟨20808,32025449⟩,⟨22346,32872487⟩,⟨24398,34150029⟩,⟨26450,35559854⟩,⟨29186,37596712⟩,⟨32776,40471348⟩,⟨34827,42191533⟩,⟨37563,44554506⟩,⟨42350,48833664⟩,⟨45086,51343138⟩,⟨48734,54744512⟩,⟨52580,58385600⟩,⟨57710,63310876⟩,⟨62839,68295841⟩,⟨69678,75013807⟩,⟨74807,80093046⟩,⟨81646,86907708⟩,⟨90764,96050503⟩,⟨96626,101955155⟩,⟨97604,102941971⟩,⟨134257,140731672⟩]=true := by decide +kernel
theorem leaf6x6r2p3q6m0a1e0 : Voucher ((32,0,false),false) 6 6 3 6 345000 134257 33430 57419 2518045 4400 151864251814163415873757 := by
  apply voucher (v:=6) road6x6r2p3q6m0a1e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Aster71.Swell.Affine
end UnitAspen6x6r2p3q6m0

section UnitAspen6x7r2p2q6m0
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Aster71.Swell.Affine

theorem road6x7r2p2q6m0a0e0 : pageMix ((32,0,false),false) 7 6 345000 129437 2751331 4395 2705 21688459 [⟨3513,21798434⟩,⟨4592,22150705⟩,⟨7108,23351016⟩,⟨9624,24795313⟩,⟨12980,27005406⟩,⟨14102,27057972⟩,⟨15599,27378112⟩,⟨17095,27914770⟩,⟨19091,28879746⟩,⟨20587,29744143⟩,⟨22583,31039676⟩,⟨24578,32460442⟩,⟨27239,34503083⟩,⟨30731,37370969⟩,⟨32726,39080826⟩,⟨35387,41423499⟩,⟨40043,45652939⟩,⟨42704,48127090⟩,⟨46253,51476047⟩,⟨49994,55054793⟩,⟨54983,59887561⟩,⟨59972,64773231⟩,⟨66624,71349073⟩,⟨71612,76315371⟩,⟨78264,82974552⟩,⟨84916,89666083⟩,⟨93786,98627177⟩,⟨97423,102311706⟩,⟨98879,103788157⟩,⟨129437,135315583⟩]=true := by decide +kernel
theorem leaf6x7r2p2q6m0a0e0 : Voucher ((32,0,false),false) 7 6 2 6 345000 129437 28994 57985 2751331 4395 132106733545619837127109 := by
  apply voucher (v:=6) road6x7r2p2q6m0a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x7r2p2q6m0a1e0 : pageMix ((32,0,false),false) 7 6 345000 129437 2751331 3920 2705 21688459 [⟨3513,21798434⟩,⟨4592,22150705⟩,⟨7108,23351016⟩,⟨9624,24795313⟩,⟨12980,27005406⟩,⟨14102,27057972⟩,⟨15599,27378112⟩,⟨17095,27914770⟩,⟨19091,28879746⟩,⟨20587,29744143⟩,⟨22583,31039676⟩,⟨24578,32460442⟩,⟨27239,34503083⟩,⟨30731,37370969⟩,⟨32726,39080826⟩,⟨35387,41423499⟩,⟨40043,45652939⟩,⟨42704,48127090⟩,⟨46253,51476047⟩,⟨49058,54155321⟩,⟨52800,57765521⟩,⟨56541,61408275⟩,⟨61531,66308742⟩,⟨65272,70007755⟩,⟨70261,74967694⟩,⟨75250,79952773⟩,⟨81903,86631676⟩,⟨85783,90540223⟩,⟨88693,93496009⟩,⟨129437,135529081⟩]=true := by decide +kernel
theorem leaf6x7r2p2q6m0a1e0 : Voucher ((32,0,false),false) 7 6 2 6 345000 129437 28994 57985 2751331 3920 132142062249021835662768 := by
  apply voucher (v:=6) road6x7r2p2q6m0a1e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Aster71.Swell.Affine
end UnitAspen6x7r2p2q6m0

section UnitAspen6x7r2p3q6m0
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Aster71.Swell.Affine

theorem road6x7r2p3q6m0a0e0 : pageMix ((32,0,false),false) 7 6 345000 133650 2751331 4757 2726 21866970 [⟨3541,21977629⟩,⟨4628,22332319⟩,⟨7166,23542961⟩,⟨9703,24999305⟩,⟨13087,27227761⟩,⟨14248,27284588⟩,⟨15798,27624474⟩,⟨17347,28191617⟩,⟨19413,29207519⟩,⟨20962,30115556⟩,⟨23028,31473362⟩,⟨25094,32960544⟩,⟨27849,35094706⟩,⟨31464,38085942⟩,⟨33530,39867991⟩,⟨36285,42307124⟩,⟨41105,46706171⟩,⟨43859,49276974⟩,⟨47533,52755973⟩,⟨50437,55538332⟩,⟨54311,59286055⟩,⟨58184,63066352⟩,⟨63350,68150183⟩,⟨67223,71986668⟩,⟨72388,77129821⟩,⟨77553,82298012⟩,⟨84440,89220237⟩,⟨93478,98346002⟩,⟨105530,110568873⟩,⟨133650,139555841⟩]=true := by decide +kernel
theorem leaf6x7r2p3q6m0a0e0 : Voucher ((32,0,false),false) 7 6 3 6 345000 133650 33279 56341 2751331 4757 150486808980799149946029 := by
  apply voucher (v:=6) road6x7r2p3q6m0a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x7r2p3q6m0a1e0 : pageMix ((32,0,false),false) 7 6 345000 133650 2751331 4244 2726 21866970 [⟨3541,21977629⟩,⟨4628,22332319⟩,⟨7166,23542961⟩,⟨9703,24999305⟩,⟨13087,27227761⟩,⟨14248,27284588⟩,⟨15798,27624474⟩,⟨17347,28191617⟩,⟨19413,29207519⟩,⟨20962,30115556⟩,⟨23028,31473362⟩,⟨25094,32960544⟩,⟨27849,35094706⟩,⟨31464,38085942⟩,⟨33530,39867991⟩,⟨36285,42307124⟩,⟨41105,46706171⟩,⟨43859,49276974⟩,⟨47533,52755973⟩,⟨54311,59286055⟩,⟨58184,63066352⟩,⟨63350,68150183⟩,⟨67223,71986668⟩,⟨72388,77129821⟩,⟨77553,82298012⟩,⟨84440,89220237⟩,⟨92474,97330302⟩,⟨94195,99071625⟩,⟨98500,103490321⟩,⟨133650,139755362⟩]=true := by decide +kernel
theorem leaf6x7r2p3q6m0a1e0 : Voucher ((32,0,false),false) 7 6 3 6 345000 133650 33279 56341 2751331 4244 150517959785876480394034 := by
  apply voucher (v:=6) road6x7r2p3q6m0a1e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Aster71.Swell.Affine
end UnitAspen6x7r2p3q6m0

section UnitAspen6x8r2p2q6m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Aster71.Swell.Affine

theorem road6x8r2p2q6m4a0e0 : pageMix ((10,2,true),true) 8 6 345000 131962 4781700 4209 2066 16445697 [⟨3507,16806190⟩,⟨5430,17728358⟩,⟨7352,18835095⟩,⟨9916,20476355⟩,⟨10700,20519292⟩,⟨11746,20737419⟩,⟨12791,21097633⟩,⟨14186,21745523⟩,⟨15231,22327208⟩,⟨16625,23201798⟩,⟨18019,24164951⟩,⟨19878,25554659⟩,⟨21839,27119559⟩,⟨24452,29320637⟩,⟨27066,31619456⟩,⟨30553,34793399⟩,⟨33166,37230911⟩,⟨36652,40540814⟩,⟨40138,43901068⟩,⟨44787,48440234⟩,⟨48707,52306209⟩,⟨53936,57503955⟩,⟨59164,62735951⟩,⟨66135,69752592⟩,⟨71363,75037641⟩,⟨78334,82107666⟩,⟨85305,89198014⟩,⟨94601,98677000⟩,⟨99937,104175102⟩,⟨131962,137222034⟩]=true := by decide +kernel
theorem leaf6x8r2p2q6m4a0e0 : Voucher ((10,2,true),true) 8 6 2 6 345000 131962 28180 56357 4781700 4209 131154202703886944051548 := by
  apply voucher (v:=6) road6x8r2p2q6m4a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x8r2p2q6m4a0e1 : pageMix ((10,2,false),true) 8 6 345000 131962 4781700 4209 2066 16404219 [⟨3507,16767233⟩,⟨5430,17690884⟩,⟨7352,18798633⟩,⟨9916,20437893⟩,⟨10700,20470609⟩,⟨11746,20693150⟩,⟨12791,21057044⟩,⟨14186,21708989⟩,⟨15231,22293217⟩,⟨16625,23170694⟩,⟨18019,24136280⟩,⟨19878,25528695⟩,⟨21839,27095943⟩,⟨24452,29299558⟩,⟨27066,31600419⟩,⟨30553,34776539⟩,⟨33166,37215380⟩,⟨36652,40526759⟩,⟨40138,43888231⟩,⟨44787,48428727⟩,⟨48707,52295626⟩,⟨53936,57494395⟩,⟨59164,62727233⟩,⟨66135,69744790⟩,⟨71363,75030408⟩,⟨78334,82101075⟩,⟨85305,89191960⟩,⟨94601,98671539⟩,⟨99937,104169630⟩,⟨131962,137216584⟩]=true := by decide +kernel
theorem leaf6x8r2p2q6m4a0e1 : Voucher ((10,2,false),true) 8 6 2 6 345000 131962 28180 56357 4781700 4209 131154202703886944051548 := by
  apply voucher (v:=6) road6x8r2p2q6m4a0e1
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x8r2p2q6m4a0e2 : pageMix ((10,2,false),false) 8 6 345000 131962 4781700 4209 3888 30922392 [⟨5050,31088887⟩,⟨6600,31601368⟩,⟨8149,32281312⟩,⟨10216,33334230⟩,⟨11765,34195446⟩,⟨13832,35414890⟩,⟨15898,36698292⟩,⟨18655,38494284⟩,⟨20251,38588877⟩,⟨21162,38751191⟩,⟨22379,39067863⟩,⟨23290,39369890⟩,⟨24507,39848300⟩,⟨25724,40401243⟩,⟨27346,41236803⟩,⟨29475,42475563⟩,⟨30691,43243643⟩,⟨32314,44326763⟩,⟨33530,45176393⟩,⟨35152,46354019⟩,⟨36773,47575331⟩,⟨38937,49265238⟩,⟨41065,50983699⟩,⟨43904,53349443⟩,⟨46742,55783777⟩,⟨50527,59117968⟩,⟨53365,61671827⟩,⟨57150,65136491⟩,⟨60934,68655652⟩,⟨65981,73418989⟩]=true := by decide +kernel
theorem leaf6x8r2p2q6m4a0e2 : Voucher ((10,2,false),false) 8 6 2 6 345000 131962 28180 56357 4781700 4209 131154202703886944051548 := by
  apply voucher (v:=5) road6x8r2p2q6m4a0e2
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Aster71.Swell.Affine
end UnitAspen6x8r2p2q6m4

section UnitAspen6x8r2p3q6m3
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Aster71.Swell.Affine

theorem road6x8r2p3q6m3a0e0 : pageMix ((10,3,false),true) 8 6 345000 135509 3982473 4643 2369 18999381 [⟨3077,19095639⟩,⟨4022,19404091⟩,⟨6227,20455992⟩,⟨8431,21721193⟩,⟨11371,23657083⟩,⟨13231,23866974⟩,⟨14294,24188788⟩,⟨15713,24783854⟩,⟨18194,26154360⟩,⟨19612,27074802⟩,⟨21504,28416077⟩,⟨23498,29937751⟩,⟨26157,32095846⟩,⟨28815,34362632⟩,⟨32361,37509978⟩,⟨35019,39937915⟩,⟨38565,43245292⟩,⟨42111,46612494⟩,⟨46839,51171471⟩,⟨50827,55063556⟩,⟨56145,60303357⟩,⟨61462,65585369⟩,⟨68553,72679445⟩,⟨73870,78027055⟩,⟨80961,85187495⟩,⟨88052,92373375⟩,⟨97507,101984836⟩,⟨102935,107514814⟩,⟨107588,112290317⟩,⟨135509,141101443⟩]=true := by decide +kernel
theorem leaf6x8r2p3q6m3a0e0 : Voucher ((10,3,false),true) 8 6 3 6 345000 135509 33742 55889 3982473 4643 156124351282879701504686 := by
  apply voucher (v:=6) road6x8r2p3q6m3a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x8r2p3q6m3a0e1 : pageMix ((10,3,false),false) 8 6 345000 135509 3982473 4643 3545 28427542 [⟨4604,28571375⟩,⟨6018,29032539⟩,⟨7431,29648625⟩,⟨9316,30604761⟩,⟨10729,31387841⟩,⟨12613,32496269⟩,⟨14497,33663700⟩,⟨17011,35390719⟩,⟨17744,35394814⟩,⟨18722,35492811⟩,⟨19700,35682168⟩,⟨21005,36055037⟩,⟨21983,36411176⟩,⟨23287,36972465⟩,⟨24591,37618078⟩,⟨26331,38589083⟩,⟨28613,40016785⟩,⟨29917,40897092⟩,⟨31656,42131638⟩,⟨34699,44428987⟩,⟨36438,45806028⟩,⟨38758,47702328⟩,⟨41040,49623259⟩,⟨44083,52255633⟩,⟨47126,54954438⟩,⟨51184,58636083⟩,⟨54227,61447117⟩,⟨58285,65249831⟩,⟨62343,69103154⟩,⟨67754,74304105⟩]=true := by decide +kernel
theorem leaf6x8r2p3q6m3a0e1 : Voucher ((10,3,false),false) 8 6 3 6 345000 135509 33742 55889 3982473 4643 156124351282879701504686 := by
  apply voucher (v:=5) road6x8r2p3q6m3a0e1
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x8r2p3q6m3a1e0 : pageMix ((10,3,false),true) 8 6 345000 135509 3982473 4142 2369 18999381 [⟨3077,19095639⟩,⟨4022,19404091⟩,⟨6227,20455992⟩,⟨8431,21721193⟩,⟨11371,23657083⟩,⟨12168,23682359⟩,⟨13231,23866974⟩,⟨14294,24188788⟩,⟨15713,24783854⟩,⟨16776,25327291⟩,⟨18194,26154360⟩,⟨19612,27074802⟩,⟨21504,28416077⟩,⟨23498,29937751⟩,⟨26157,32095846⟩,⟨28815,34362632⟩,⟨32361,37509978⟩,⟨35019,39937915⟩,⟨38565,43245292⟩,⟨42111,46612494⟩,⟨46839,51171471⟩,⟨53818,58004498⟩,⟨57806,61949352⟩,⟨63125,67244555⟩,⟨67113,71234976⟩,⟨72431,76577741⟩,⟨77749,81940470⟩,⟨84840,89115655⟩,⟨92078,96462320⟩,⟨135509,141254912⟩]=true := by decide +kernel
theorem leaf6x8r2p3q6m3a1e0 : Voucher ((10,3,false),true) 8 6 3 6 345000 135509 33742 55889 3982473 4142 156156702833095541449830 := by
  apply voucher (v:=6) road6x8r2p3q6m3a1e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x8r2p3q6m3a1e1 : pageMix ((10,3,false),false) 8 6 345000 135509 3982473 4142 3545 28427542 [⟨4604,28571375⟩,⟨6018,29032539⟩,⟨7431,29648625⟩,⟨9316,30604761⟩,⟨10729,31387841⟩,⟨12613,32496269⟩,⟨14497,33663700⟩,⟨17011,35390719⟩,⟨17744,35394814⟩,⟨18722,35492811⟩,⟨19700,35682168⟩,⟨21005,36055037⟩,⟨21983,36411176⟩,⟨23287,36972465⟩,⟨24591,37618078⟩,⟨26331,38589083⟩,⟨28613,40016785⟩,⟨29917,40897092⟩,⟨31656,42131638⟩,⟨34699,44428987⟩,⟨36438,45806028⟩,⟨38758,47702328⟩,⟨41040,49623259⟩,⟨44083,52255633⟩,⟨47126,54954438⟩,⟨51184,58636083⟩,⟨54227,61447117⟩,⟨58285,65249831⟩,⟨62343,69103154⟩,⟨67754,74304105⟩]=true := by decide +kernel
theorem leaf6x8r2p3q6m3a1e1 : Voucher ((10,3,false),false) 8 6 3 6 345000 135509 33742 55889 3982473 4142 156156702833095541449830 := by
  apply voucher (v:=5) road6x8r2p3q6m3a1e1
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Aster71.Swell.Affine
end UnitAspen6x8r2p3q6m3

section UnitAspen6x9r2p2q6m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Aster71.Swell.Affine

theorem road6x9r2p2q6m4a0e0 : pageMix ((10,2,true),true) 9 6 345000 132207 4545484 4257 2143 17194495 [⟨2784,17281473⟩,⟨3639,17560479⟩,⟨5635,18512699⟩,⟨7630,19658031⟩,⟨10291,21410454⟩,⟨11074,21439675⟩,⟨12118,21636717⟩,⟨13162,21974991⟩,⟨14556,22594054⟩,⟨15600,23154935⟩,⟨16993,24003589⟩,⟨18385,24942102⟩,⟨20243,26303094⟩,⟨22201,27839571⟩,⟨24812,30008963⟩,⟨27423,32279611⟩,⟨30906,35421344⟩,⟨33517,37838859⟩,⟨36999,41124229⟩,⟨40481,44463027⟩,⟨45124,48976645⟩,⟨49040,52824694⟩,⟨54263,58000711⟩,⟨59486,63214504⟩,⟨66450,70209522⟩,⟨71672,75479324⟩,⟨78636,82531801⟩,⟨85599,89605182⟩,⟨94885,99064125⟩,⟨132207,137559114⟩]=true := by decide +kernel
theorem leaf6x9r2p2q6m4a0e0 : Voucher ((10,2,true),true) 9 6 2 6 345000 132207 28557 57111 4545484 4257 136691349770173186088572 := by
  apply voucher (v:=6) road6x9r2p2q6m4a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x9r2p2q6m4a0e1 : pageMix ((10,2,false),true) 9 6 345000 132207 4545484 4257 2143 17090725 [⟨2784,17181231⟩,⟨3639,17463106⟩,⟨5635,18419181⟩,⟨7630,19567175⟩,⟨10291,21278959⟩,⟨11074,21317659⟩,⟨12118,21525430⟩,⟨13162,21872723⟩,⟨14556,22501796⟩,⟨15600,23068990⟩,⟨16993,23924844⟩,⟨18385,24869446⟩,⟨20243,26237241⟩,⟨22201,27779635⟩,⟨24812,29955440⟩,⟨27423,32231260⟩,⟨30906,35378513⟩,⟨33517,37799402⟩,⟨36999,41088522⟩,⟨40481,44430417⟩,⟨45124,48947414⟩,⟨49040,52797811⟩,⟨54263,57976429⟩,⟨59486,63192363⟩,⟨66450,70189710⟩,⟨71672,75460959⟩,⟨78636,82515067⟩,⟨85599,89589812⟩,⟨94885,99050261⟩,⟨132207,137545397⟩]=true := by decide +kernel
theorem leaf6x9r2p2q6m4a0e1 : Voucher ((10,2,false),true) 9 6 2 6 345000 132207 28557 57111 4545484 4257 136691349770173186088572 := by
  apply voucher (v:=6) road6x9r2p2q6m4a0e1
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x9r2p2q6m4a0e2 : pageMix ((10,2,false),false) 9 6 345000 132207 4545484 4257 3963 31784096 [⟨5147,31944649⟩,⟨6727,32459508⟩,⟨8307,33147939⟩,⟨10414,34216078⟩,⟨11994,35091274⟩,⟨14101,36330364⟩,⟨16207,37634859⟩,⟨19017,39564792⟩,⟨20605,39634900⟩,⟨21512,39779759⟩,⟨22723,40072619⟩,⟨23630,40356908⟩,⟨24841,40811563⟩,⟨26051,41340613⟩,⟨27665,42145611⟩,⟨29782,43344882⟩,⟨30992,44091702⟩,⟨32606,45146737⟩,⟨33816,45976506⟩,⟨35430,47128554⟩,⟨37044,48326048⟩,⟨39196,49983593⟩,⟨41313,51672299⟩,⟨44137,54000117⟩,⟨46961,56399464⟩,⟨50727,59689564⟩,⟨53550,62211535⟩,⟨57316,65636685⟩,⟨61081,69118431⟩,⟨66103,73834931⟩]=true := by decide +kernel
theorem leaf6x9r2p2q6m4a0e2 : Voucher ((10,2,false),false) 9 6 2 6 345000 132207 28557 57111 4545484 4257 136691349770173186088572 := by
  apply voucher (v:=5) road6x9r2p2q6m4a0e2
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Aster71.Swell.Affine
end UnitAspen6x9r2p2q6m4

section UnitAspen6x9r2p3q6m3
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Aster71.Swell.Affine

theorem road6x9r2p3q6m3a0e0 : pageMix ((10,3,false),true) 9 6 345000 135509 3849268 4639 2484 19920852 [⟨3226,20021697⟩,⟨4217,20345088⟩,⟨6528,21447349⟩,⟨8839,22773768⟩,⟨11922,24803673⟩,⟨12715,24826120⟩,⟨13774,25000353⟩,⟨14833,25307180⟩,⟨16245,25877643⟩,⟨18715,27201468⟩,⟨20127,28095260⟩,⟨22010,29401335⟩,⟨23995,30888026⟩,⟨26642,33002624⟩,⟨29289,35230260⟩,⟨32819,38329081⟩,⟨35466,40724640⟩,⟨38996,43991068⟩,⟨42525,47319644⟩,⟨47232,51832800⟩,⟨51202,55688907⟩,⟨56496,60884053⟩,⟨61790,66125429⟩,⟨68850,73168637⟩,⟨74144,78480502⟩,⟨81204,85595186⟩,⟨88263,92736341⟩,⟨97676,102291305⟩,⟨103080,107789982⟩,⟨135509,141228387⟩]=true := by decide +kernel
theorem leaf6x9r2p3q6m3a0e0 : Voucher ((10,3,false),true) 9 6 3 6 345000 135509 33269 56068 3849268 4639 161012602463281982878250 := by
  apply voucher (v:=6) road6x9r2p3q6m3a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x9r2p3q6m3a0e1 : pageMix ((10,3,false),false) 9 6 345000 135509 3849268 4639 3675 29465045 [⟨4773,29614314⟩,⟨6237,30091698⟩,⟨7701,30729794⟩,⟨9655,31720636⟩,⟨11119,32531771⟩,⟨13072,33680528⟩,⟨15025,34890476⟩,⟨17630,36680310⟩,⟨19320,36773823⟩,⟨20286,36951912⟩,⟨21575,37304948⟩,⟨22541,37643634⟩,⟨23829,38179274⟩,⟨25117,38797386⟩,⟨26836,39730163⟩,⟨29090,41106058⟩,⟨30378,41956549⟩,⟨32096,43151698⟩,⟨33384,44087322⟩,⟨35102,45380953⟩,⟨36820,46719993⟩,⟨39111,48565829⟩,⟨41365,50438705⟩,⟨44371,53009064⟩,⟨47377,55647792⟩,⟨51386,59252378⟩,⟨54392,62007251⟩,⟨58400,65736629⟩,⟨62408,69518786⟩,⟨67754,74629344⟩]=true := by decide +kernel
theorem leaf6x9r2p3q6m3a0e1 : Voucher ((10,3,false),false) 9 6 3 6 345000 135509 33269 56068 3849268 4639 161012602463281982878250 := by
  apply voucher (v:=5) road6x9r2p3q6m3a0e1
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x9r2p3q6m3a1e0 : pageMix ((10,3,false),true) 9 6 345000 135509 3849268 4138 2484 19920852 [⟨3226,20021697⟩,⟨4217,20345088⟩,⟨6528,21447349⟩,⟨8839,22773768⟩,⟨11922,24803673⟩,⟨12715,24826120⟩,⟨13774,25000353⟩,⟨14833,25307180⟩,⟨16245,25877643⟩,⟨18715,27201468⟩,⟨20127,28095260⟩,⟨22010,29401335⟩,⟨23995,30888026⟩,⟨26642,33002624⟩,⟨29289,35230260⟩,⟨32819,38329081⟩,⟨35466,40724640⟩,⟨38996,43991068⟩,⟨42525,47319644⟩,⟨47232,51832800⟩,⟨50209,54720795⟩,⟨54180,58604806⟩,⟨58151,62518233⟩,⟨63446,67772616⟩,⟨67416,71733914⟩,⟨72711,77040479⟩,⟨78005,82367553⟩,⟨85065,89498156⟩,⟨92271,96800805⟩,⟨135509,141397700⟩]=true := by decide +kernel
theorem leaf6x9r2p3q6m3a1e0 : Voucher ((10,3,false),true) 9 6 3 6 345000 135509 33269 56068 3849268 4138 161048674403995420698219 := by
  apply voucher (v:=6) road6x9r2p3q6m3a1e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x9r2p3q6m3a1e1 : pageMix ((10,3,false),false) 9 6 345000 135509 3849268 4138 3675 29465045 [⟨4773,29614314⟩,⟨6237,30091698⟩,⟨7701,30729794⟩,⟨9655,31720636⟩,⟨11119,32531771⟩,⟨13072,33680528⟩,⟨15025,34890476⟩,⟨17630,36680310⟩,⟨19320,36773823⟩,⟨20286,36951912⟩,⟨21575,37304948⟩,⟨22541,37643634⟩,⟨23829,38179274⟩,⟨25117,38797386⟩,⟨26836,39730163⟩,⟨29090,41106058⟩,⟨30378,41956549⟩,⟨32096,43151698⟩,⟨33384,44087322⟩,⟨35102,45380953⟩,⟨36820,46719993⟩,⟨39111,48565829⟩,⟨41365,50438705⟩,⟨44371,53009064⟩,⟨47377,55647792⟩,⟨51386,59252378⟩,⟨54392,62007251⟩,⟨58400,65736629⟩,⟨62408,69518786⟩,⟨67754,74629344⟩]=true := by decide +kernel
theorem leaf6x9r2p3q6m3a1e1 : Voucher ((10,3,false),false) 9 6 3 6 345000 135509 33269 56068 3849268 4138 161048674403995420698219 := by
  apply voucher (v:=5) road6x9r2p3q6m3a1e1
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Aster71.Swell.Affine
end UnitAspen6x9r2p3q6m3

section UnitAspen6x10r2p2q6m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Aster71.Swell.Affine

theorem road6x10r2p2q6m4a0e0 : pageMix ((10,2,true),true) 10 6 345000 134205 4410997 4188 2261 18133853 [⟨2937,18225779⟩,⟨3839,18520235⟩,⟨5943,19523969⟩,⟨8047,20731770⟩,⟨10853,22579471⟩,⟨11645,22606734⟩,⟨12702,22798080⟩,⟨13758,23128790⟩,⟨15168,23737195⟩,⟨16224,24290558⟩,⟨17634,25131035⟩,⟨19043,26063183⟩,⟨20922,27417268⟩,⟨22903,28950312⟩,⟨25545,31119996⟩,⟨28187,33395410⟩,⟨31710,36547895⟩,⟨34352,38977771⟩,⟨37875,42282921⟩,⟨41398,45644820⟩,⟨46096,50193600⟩,⟨53031,57005929⟩,⟨56994,60936689⟩,⟨62279,66210342⟩,⟨71526,75501894⟩,⟨76810,80838619⟩,⟨83857,87978824⟩,⟨92077,96333198⟩,⟨98242,102659423⟩,⟨134205,139768404⟩]=true := by decide +kernel
theorem leaf6x10r2p2q6m4a0e0 : Voucher ((10,2,true),true) 10 6 2 6 345000 134205 28988 57974 4410997 4188 146785717947547872394226 := by
  apply voucher (v:=6) road6x10r2p2q6m4a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x10r2p2q6m4a0e1 : pageMix ((10,2,false),true) 10 6 345000 134205 4410997 4188 2261 17990381 [⟨2937,18087182⟩,⟨3839,18385615⟩,⟨5943,19394718⟩,⟨8047,20606248⟩,⟨10853,22398892⟩,⟨11645,22437896⟩,⟨12702,22643588⟩,⟨13758,22986424⟩,⟨15168,23608372⟩,⟨16224,24170323⟩,⟨17634,25020644⟩,⟨19043,25961155⟩,⟨20922,27324611⟩,⟨22903,28865844⟩,⟨25545,31044437⟩,⟨28187,33327062⟩,⟨31710,36487262⟩,⟨34352,38921869⟩,⟨37875,42232284⟩,⟨41398,45598541⟩,⟨46096,50152083⟩,⟨53031,56969885⟩,⟨56994,60903168⟩,⟨62279,66179683⟩,⟨71526,75475219⟩,⟨76810,80813786⟩,⟨83857,87956086⟩,⟨92077,96312496⟩,⟨98242,102639044⟩,⟨134205,139748174⟩]=true := by decide +kernel
theorem leaf6x10r2p2q6m4a0e1 : Voucher ((10,2,false),true) 10 6 2 6 345000 134205 28988 57974 4410997 4188 146785717947547872394226 := by
  apply voucher (v:=6) road6x10r2p2q6m4a0e1
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x10r2p2q6m4a0e2 : pageMix ((10,2,false),false) 10 6 345000 134205 4410997 4188 4121 33044174 [⟨5352,33211270⟩,⟨6995,33746690⟩,⟨8637,34462053⟩,⟨10827,35572063⟩,⟨12469,36481421⟩,⟨14659,37769069⟩,⟨16849,39125356⟩,⟨19770,41131140⟩,⟨21366,41197524⟩,⟨22278,41337999⟩,⟨23495,41623221⟩,⟨24407,41901101⟩,⟨25624,42346315⟩,⟨26840,42865512⟩,⟨28463,43657724⟩,⟨30592,44840898⟩,⟨31808,45578475⟩,⟨33431,46622444⟩,⟨36269,48585680⟩,⟨37891,49773677⟩,⟨40055,51420862⟩,⟨42183,53100169⟩,⟨45022,55417739⟩,⟨47860,57808127⟩,⟨51646,61090366⟩,⟨54484,63608438⟩,⟨58270,67030697⟩,⟨62055,70511880⟩,⟨64218,72524003⟩,⟨67102,75229142⟩]=true := by decide +kernel
theorem leaf6x10r2p2q6m4a0e2 : Voucher ((10,2,false),false) 10 6 2 6 345000 134205 28988 57974 4410997 4188 146785717947547872394226 := by
  apply voucher (v:=5) road6x10r2p2q6m4a0e2
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Aster71.Swell.Affine
end UnitAspen6x10r2p2q6m4

section UnitAspen6x10r2p3q6m3
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Aster71.Swell.Affine

theorem road6x10r2p3q6m3a0e0 : pageMix ((10,3,false),true) 10 6 345000 137393 3659115 4335 2584 20718467 [⟨3356,20823533⟩,⟨4386,21159696⟩,⟨6790,22306266⟩,⟨9193,23685416⟩,⟨12399,25796245⟩,⟨13603,25864313⟩,⟨15210,26247651⟩,⟨16816,26877017⟩,⟨18958,27991007⟩,⟨20564,28978206⟩,⟨22706,30444586⟩,⟨24848,32041141⟩,⟨27704,34319652⟩,⟨31451,37495645⟩,⟨33593,39381333⟩,⟨36449,41955672⟩,⟨41447,46585741⟩,⟨44303,49285473⟩,⟨48111,52931244⟩,⟨55138,59762633⟩,⟨59154,63711990⟩,⟨64509,69016142⟩,⟨68524,73015917⟩,⟨73879,78375031⟩,⟨79234,83756845⟩,⟨86374,90960579⟩,⟨94703,99395417⟩,⟨96487,101205705⟩,⟨100950,105790847⟩,⟨137393,143392572⟩]=true := by decide +kernel
theorem leaf6x10r2p3q6m3a0e0 : Voucher ((10,3,false),true) 10 6 3 6 345000 137393 30776 61549 3659115 4335 169007466152748621490703 := by
  apply voucher (v:=6) road6x10r2p3q6m3a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x10r2p3q6m3a0e1 : pageMix ((10,3,false),false) 10 6 345000 137393 3659115 4335 3782 30320128 [⟨4912,30473810⟩,⟨6419,30965226⟩,⟨7925,31621573⟩,⟨9935,32640657⟩,⟨11441,33474924⟩,⟨13451,34657027⟩,⟨15461,35902128⟩,⟨18141,37743209⟩,⟨19846,37834684⟩,⟨20820,38010639⟩,⟨22120,38360440⟩,⟨23094,38696528⟩,⟨24394,39229385⟩,⟨25693,39844654⟩,⟨27426,40773938⟩,⟨29700,42147595⟩,⟨30999,42997317⟩,⟨32732,44192521⟩,⟨34031,45128639⟩,⟨35764,46423965⟩,⟨37496,47764781⟩,⟨39807,49615249⟩,⟨42081,51494224⟩,⟨45113,54073900⟩,⟨48145,56723683⟩,⟨52188,60344725⟩,⟨55219,63112961⟩,⟨59262,66863373⟩,⟨63305,70668232⟩,⟨68696,75809615⟩]=true := by decide +kernel
theorem leaf6x10r2p3q6m3a0e1 : Voucher ((10,3,false),false) 10 6 3 6 345000 137393 30776 61549 3659115 4335 169007466152748621490703 := by
  apply voucher (v:=5) road6x10r2p3q6m3a0e1
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Aster71.Swell.Affine
end UnitAspen6x10r2p3q6m3

section UnitAspen6x11r2p2q6m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Aster71.Swell.Affine

theorem road6x11r2p2q6m4a0e0 : pageMix ((10,2,true),true) 11 6 345000 136482 4227027 4113 2360 18934337 [⟨3065,19029903⟩,⟨4007,19337144⟩,⟨6205,20385482⟩,⟨8402,21646555⟩,⟨11332,23575655⟩,⟨12136,23601822⟩,⟨13208,23790331⟩,⟨14280,24118151⟩,⟨15710,24722874⟩,⟨16782,25274879⟩,⟨18212,26114270⟩,⟨19641,27047009⟩,⟨21548,28405378⟩,⟨23558,29945510⟩,⟨26239,32128932⟩,⟨28919,34421054⟩,⟨32494,37601707⟩,⟨35174,40054650⟩,⟨38749,43394791⟩,⟨42323,46793499⟩,⟨47089,51394685⟩,⟨54125,58290182⟩,⟨58146,62270850⟩,⟨63508,67612532⟩,⟨72890,77027181⟩,⟨78251,82435749⟩,⟨85400,89672479⟩,⟨90612,94962505⟩,⟨92697,97081521⟩,⟨136482,142258937⟩]=true := by decide +kernel
theorem leaf6x11r2p2q6m4a0e0 : Voucher ((10,2,true),true) 11 6 2 6 345000 136482 29480 58957 4227027 4113 158247811201503246944677 := by
  apply voucher (v:=6) road6x11r2p2q6m4a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x11r2p2q6m4a0e1 : pageMix ((10,2,false),true) 11 6 345000 136482 4227027 4113 2360 18759346 [⟨3065,18860857⟩,⟨4007,19172961⟩,⟨6205,20227879⟩,⟨8402,21493532⟩,⟨11332,23366098⟩,⟨12136,23395784⟩,⟨13208,23601372⟩,⟨14280,23943702⟩,⟨15710,24564686⟩,⟨16782,25127049⟩,⟨18212,25978339⟩,⟨19641,26921215⟩,⟨21548,28290987⟩,⟨23558,29841106⟩,⟨26239,32035426⟩,⟨28919,34336386⟩,⟨32494,37526519⟩,⟨35174,39985284⟩,⟨38749,43331918⟩,⟨42323,46736004⟩,⟨47089,51343075⟩,⟨54125,58245343⟩,⟨58146,62229138⟩,⟨63508,67574367⟩,⟨72890,76993958⟩,⟨78251,82404814⟩,⟨85400,89644145⟩,⟨90612,94935808⟩,⟨92697,97055427⟩,⟨136482,142232764⟩]=true := by decide +kernel
theorem leaf6x11r2p2q6m4a0e1 : Voucher ((10,2,false),true) 11 6 2 6 345000 136482 29480 58957 4227027 4113 158247811201503246944677 := by
  apply voucher (v:=6) road6x11r2p2q6m4a0e1
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x11r2p2q6m4a0e2 : pageMix ((10,2,false),false) 11 6 345000 136482 4227027 4113 4254 34107663 [⟨5525,34280276⟩,⟨7220,34832587⟩,⟨8915,35570902⟩,⟨11175,36716188⟩,⟨12870,37654741⟩,⟨15130,38983342⟩,⟨17390,40382774⟩,⟨20405,42453119⟩,⟨22018,42517627⟩,⟨22940,42656406⟩,⟨24170,42939005⟩,⟨25091,43214623⟩,⟨26321,43657214⟩,⟨27551,44174535⟩,⟨29191,44964168⟩,⟨31342,46145029⟩,⟨32571,46882227⟩,⟨34211,47926289⟩,⟨37080,49892759⟩,⟨38719,51083311⟩,⟨40906,52735399⟩,⟨43057,54421143⟩,⟨45926,56748604⟩,⟨48795,59151615⟩,⟨52621,62452127⟩,⟨55489,64985586⟩,⟨59315,68430285⟩,⟨63140,71935831⟩,⟨65326,73962764⟩,⟨68241,76688729⟩]=true := by decide +kernel
theorem leaf6x11r2p2q6m4a0e2 : Voucher ((10,2,false),false) 11 6 2 6 345000 136482 29480 58957 4227027 4113 158247811201503246944677 := by
  apply voucher (v:=5) road6x11r2p2q6m4a0e2
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Aster71.Swell.Affine
end UnitAspen6x11r2p2q6m4

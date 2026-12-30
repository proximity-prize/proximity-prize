import ProximityPrize.SubmissionLower.P16BevelQuartic
import ProximityPrize.SubmissionLower.P16Slateord7_14
import ProximityPrize.SubmissionLower.P16LinearGraph
import ProximityPrize.SubmissionLower.P16AffineQuick

set_option linter.all false
set_option Elab.async false

section UnitDuoVoucher
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell.Affine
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
end Pine71.Swell.Affine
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
namespace Pine71.Swell.Affine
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
    (hd : d≤1030) (he : e≤m)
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



end Pine71.Swell.Affine
end
end
end UnitDuoSelect

section UnitAspen6x2r2p2q6m0
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Affine

theorem road6x2r2p2q6m0a0e0 : pageMix ((32,0,false),false) 2 6 345000 131183 1656804 3762 3431 27475734 [⟨4456,27615107⟩,⟨5824,28061061⟩,⟨7192,28657067⟩,⟨9016,29581394⟩,⟨12207,31410012⟩,⟨16463,34218851⟩,⟨17568,34248578⟩,⟨19043,34490684⟩,⟨20517,34918131⟩,⟨22483,35713631⟩,⟨23957,36444225⟩,⟨25923,37560095⟩,⟨27888,38805372⟩,⟨30510,40625532⟩,⟨33950,43222766⟩,⟨35915,44788845⟩,⟨38537,46952271⟩,⟨43124,50896121⟩,⟨45745,53220765⟩,⟨49240,56383385⟩,⟨52004,58926575⟩,⟨55690,62365474⟩,⟨59375,65848226⟩,⟨64290,70549728⟩,⟨70433,76497218⟩,⟨78624,84520416⟩,⟨81081,86943464⟩,⟨84358,90235799⟩,⟨104425,110877723⟩,⟨131183,138415875⟩]=true := by decide +kernel
theorem leaf6x2r2p2q6m0a0e0 : Voucher ((32,0,false),false) 2 6 2 6 345000 131183 32665 56278 1656804 3762 126794673472874571940411 := by
  apply voucher (v:=6) road6x2r2p2q6m0a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Pine71.Swell.Affine
end UnitAspen6x2r2p2q6m0

section UnitAspen6x3r2p2q6m0
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Affine

theorem road6x3r2p2q6m0a0e0 : pageMix ((32,0,false),false) 3 6 345000 128830 2364698 5150 2808 22502968 [⟨3648,22616794⟩,⟨4768,22981694⟩,⟨7383,24227068⟩,⟨9997,25725054⟩,⟨13484,28026215⟩,⟨14595,28072041⟩,⟨16078,28372153⟩,⟨17560,28881570⟩,⟨19537,29804449⟩,⟨21019,30635550⟩,⟨22996,31885818⟩,⟨24972,33261659⟩,⟨27608,35246122⟩,⟨31066,38039985⟩,⟨35678,42000723⟩,⟨40290,46144244⟩,⟨42925,48570725⟩,⟨46440,51858847⟩,⟨52925,58042048⟩,⟨56630,61626021⟩,⟨61572,66450356⟩,⟨70219,74982005⟩,⟨75160,79895989⟩,⟨81750,86483062⟩,⟨86691,91441951⟩,⟨93279,98075353⟩,⟨99867,104728900⟩,⟨108652,113626293⟩,⟨114417,119477692⟩,⟨128830,134290843⟩]=true := by decide +kernel
theorem leaf6x3r2p2q6m0a0e0 : Voucher ((32,0,false),false) 3 6 2 6 345000 128830 32079 55928 2364698 5150 118565368218476157265586 := by
  apply voucher (v:=6) road6x3r2p2q6m0a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x3r2p2q6m0a1e0 : pageMix ((32,0,false),false) 3 6 345000 128830 2364698 4594 2808 22502968 [⟨3648,22616794⟩,⟨4768,22981694⟩,⟨7383,24227068⟩,⟨9997,25725054⟩,⟨13484,28026215⟩,⟨14595,28072041⟩,⟨16078,28372153⟩,⟨17560,28881570⟩,⟨19537,29804449⟩,⟨21019,30635550⟩,⟨22996,31885818⟩,⟨24972,33261659⟩,⟨27608,35246122⟩,⟨31066,38039985⟩,⟨33042,39709599⟩,⟨35678,42000723⟩,⟨40290,46144244⟩,⟨42925,48570725⟩,⟨46440,51858847⟩,⟨50145,55375572⟩,⟨55087,60129602⟩,⟨60028,64938384⟩,⟨66617,71416169⟩,⟨71558,76311282⟩,⟨78146,82876453⟩,⟨84734,89476041⟩,⟨93520,98318421⟩,⟨100725,105596712⟩,⟨103608,108514619⟩,⟨128830,134486602⟩]=true := by decide +kernel
theorem leaf6x3r2p2q6m0a1e0 : Voucher ((32,0,false),false) 3 6 2 6 345000 128830 32079 55928 2364698 4594 118565564359474630205096 := by
  apply voucher (v:=6) road6x3r2p2q6m0a1e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Pine71.Swell.Affine
end UnitAspen6x3r2p2q6m0

section UnitAspen6x3r2p3q6m0
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Affine

theorem road6x3r2p3q6m0a0e0 : pageMix ((32,0,false),false) 3 6 345000 135909 2380247 4809 2850 22847195 [⟨3702,22962326⟩,⟨4839,23332486⟩,⟨7491,24595034⟩,⟨10143,26114412⟩,⟨13681,28455383⟩,⟨14854,28505789⟩,⟨16420,28833503⟩,⟨17986,29387640⟩,⟨20074,30386811⟩,⟨21639,31283470⟩,⟨23727,32628862⟩,⟨25814,34105704⟩,⟨28598,36230822⟩,⟨32251,39216319⟩,⟨34338,40997148⟩,⟨37122,43438066⟩,⟨41993,47846328⟩,⟨44777,50425941⟩,⟨48489,53917319⟩,⟨52402,57649092⟩,⟨57621,62689955⟩,⟨62840,67786768⟩,⟨69799,74648050⟩,⟨75017,79830263⟩,⟨81976,86779798⟩,⟨88935,93763612⟩,⟨98214,103116380⟩,⟨105824,110813734⟩,⟨108869,113903970⟩,⟨135509,141337066⟩,⟨135909,141748993⟩]=true := by decide +kernel
theorem leaf6x3r2p3q6m0a0e0 : Voucher ((32,0,false),false) 3 6 3 6 345000 135909 33742 58437 2380247 4809 140997584755016719168099 := by
  apply voucher (v:=6) road6x3r2p3q6m0a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Pine71.Swell.Affine
end UnitAspen6x3r2p3q6m0

section UnitAspen6x4r2p2q6m0
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Affine

theorem road6x4r2p2q6m0a0e0 : pageMix ((32,0,false),false) 4 6 345000 127084 2434320 4916 2841 22757090 [⟨3690,22872371⟩,⟨4823,23241578⟩,⟨7467,24500678⟩,⟨10110,26015087⟩,⟨13636,28341492⟩,⟨14729,28384356⟩,⟨16187,28671431⟩,⟨17645,29161538⟩,⟨19589,30052258⟩,⟨21047,30856940⟩,⟨22991,32069382⟩,⟨24935,33406808⟩,⟨27527,35338252⟩,⟨30929,38063659⟩,⟨35465,41932836⟩,⟨40001,45986180⟩,⟨42593,48362178⟩,⟨46049,51582119⟩,⟨52427,57643065⟩,⟨56072,61159199⟩,⟨60932,65892009⟩,⟨69437,74266896⟩,⟨74297,79092346⟩,⟨80778,85561187⟩,⟨85638,90432666⟩,⟨92118,96950095⟩,⟨98598,103488223⟩,⟨107238,112231416⟩,⟨110073,115105627⟩,⟨127084,132607621⟩]=true := by decide +kernel
theorem leaf6x4r2p2q6m0a0e0 : Voucher ((32,0,false),false) 4 6 2 6 345000 127084 31644 56085 2434320 4916 118802298022587654043388 := by
  apply voucher (v:=6) road6x4r2p2q6m0a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x4r2p2q6m0a1e0 : pageMix ((32,0,false),false) 4 6 345000 127084 2434320 4385 2841 22757090 [⟨3690,22872371⟩,⟨4823,23241578⟩,⟨5956,23735087⟩,⟨7467,24500678⟩,⟨10110,26015087⟩,⟨13636,28341492⟩,⟨14729,28384356⟩,⟨16187,28671431⟩,⟨17645,29161538⟩,⟨19589,30052258⟩,⟨21047,30856940⟩,⟨22991,32069382⟩,⟨24935,33406808⟩,⟨27527,35338252⟩,⟨30929,38063659⟩,⟨32873,39694371⟩,⟨35465,41932836⟩,⟨40001,45986180⟩,⟨42593,48362178⟩,⟨46049,51582119⟩,⟨49694,55029806⟩,⟨54554,59690969⟩,⟨59414,64408907⟩,⟨65894,70765943⟩,⟨70754,75572074⟩,⟨77234,82019521⟩,⟨83714,88502249⟩,⟨92354,97187876⟩,⟨97315,102192269⟩,⟨127084,132817864⟩]=true := by decide +kernel
theorem leaf6x4r2p2q6m0a1e0 : Voucher ((32,0,false),false) 4 6 2 6 345000 127084 31644 56085 2434320 4385 118807951168914536096788 := by
  apply voucher (v:=6) road6x4r2p2q6m0a1e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Pine71.Swell.Affine
end UnitAspen6x4r2p2q6m0

section UnitAspen6x4r2p3q6m0
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Affine

theorem road6x4r2p3q6m0a0e0 : pageMix ((32,0,false),false) 4 6 345000 134674 2469131 5101 2900 23227971 [⟨3767,23345791⟩,⟨4923,23722562⟩,⟨7622,25007910⟩,⟨10320,26553889⟩,⟨13918,28927980⟩,⟨15081,28977217⟩,⟨16633,29295603⟩,⟨18184,29834611⟩,⟨20254,30809799⟩,⟨21805,31686457⟩,⟨23875,33004515⟩,⟨25944,34453659⟩,⟨28704,36542033⟩,⟨32325,39479929⟩,⟨34394,41234445⟩,⟨37153,43640149⟩,⟨41981,47989349⟩,⟨44740,50535795⟩,⟨48419,53984217⟩,⟨55208,60467975⟩,⟨59087,64225450⟩,⟨64261,69282342⟩,⟨73314,78223397⟩,⟨78487,83372343⟩,⟨85385,90272196⟩,⟨90557,95466158⟩,⟨97455,102415524⟩,⟨106652,111712404⟩,⟨113550,118704079⟩,⟨134674,140430964⟩]=true := by decide +kernel
theorem leaf6x4r2p3q6m0a0e0 : Voucher ((32,0,false),false) 4 6 3 6 345000 134674 33534 57775 2469131 5101 142658680511048439656966 := by
  apply voucher (v:=6) road6x4r2p3q6m0a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x4r2p3q6m0a1e0 : pageMix ((32,0,false),false) 4 6 345000 134674 2469131 4550 2900 23227971 [⟨3767,23345791⟩,⟨4923,23722562⟩,⟨7622,25007910⟩,⟨10320,26553889⟩,⟨13918,28927980⟩,⟨15081,28977217⟩,⟨16633,29295603⟩,⟨18184,29834611⟩,⟨20254,30809799⟩,⟨21805,31686457⟩,⟨23875,33004515⟩,⟨25944,34453659⟩,⟨28704,36542033⟩,⟨32325,39479929⟩,⟨34394,41234445⟩,⟨37153,43640149⟩,⟨41981,47989349⟩,⟨44740,50535795⟩,⟨48419,53984217⟩,⟨52298,57672498⟩,⟨57471,62656147⟩,⟨62644,67697077⟩,⟨69542,74485838⟩,⟨74714,79614426⟩,⟨81612,86493869⟩,⟨88509,93407593⟩,⟨97707,102669818⟩,⟨100724,105716332⟩,⟨102988,108014414⟩,⟨134674,140641746⟩]=true := by decide +kernel
theorem leaf6x4r2p3q6m0a1e0 : Voucher ((32,0,false),false) 4 6 3 6 345000 134674 33534 57775 2469131 4550 142675074837671163352619 := by
  apply voucher (v:=6) road6x4r2p3q6m0a1e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Pine71.Swell.Affine
end UnitAspen6x4r2p3q6m0

section UnitAspen6x5r2p2q6m0
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Affine

theorem road6x5r2p2q6m0a0e0 : pageMix ((32,0,false),false) 5 6 345000 127995 2399509 4951 2977 23851209 [⟨3867,23971893⟩,⟨5054,24358507⟩,⟨7825,25677670⟩,⟨10595,27264494⟩,⟨14290,29702572⟩,⟨15385,29741786⟩,⟨16847,30016878⟩,⟨18308,30490349⟩,⟨20257,31356483⟩,⟨21718,32141939⟩,⟨23666,33329382⟩,⟨25614,34643239⟩,⟨28213,36547277⟩,⟨31622,39240041⟩,⟨36169,43074957⟩,⟨40715,47100720⟩,⟨43313,49463992⟩,⟨46777,52669601⟩,⟨53170,58710784⟩,⟨56823,62218112⟩,⟨61694,66942234⟩,⟨70218,75307612⟩,⟨75089,80130435⟩,⟨81584,86597462⟩,⟨86454,91468546⟩,⟨92949,97988730⟩,⟨99444,104531154⟩,⟨108104,113282027⟩,⟨110945,116158600⟩,⟨127995,133702480⟩]=true := by decide +kernel
theorem leaf6x5r2p2q6m0a0e0 : Voucher ((32,0,false),false) 5 6 2 6 345000 127995 31871 56901 2399509 4951 126012290595262267135854 := by
  apply voucher (v:=6) road6x5r2p2q6m0a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x5r2p2q6m0a1e0 : pageMix ((32,0,false),false) 5 6 345000 128995 2399509 4416 2977 23895250 [⟨3867,24014432⟩,⟨5054,24399823⟩,⟨6241,24915825⟩,⟨7825,25717339⟩,⟨10595,27303023⟩,⟨14290,29758564⟩,⟨15385,29793715⟩,⟨16847,30064205⟩,⟨18308,30533814⟩,⟨20257,31395670⟩,⟨21718,32178426⟩,⟨23666,33362794⟩,⟨25614,34674051⟩,⟨28213,36575187⟩,⟨31622,39264880⟩,⟨33570,40877800⟩,⟨36169,43096615⟩,⟨40715,47119920⟩,⟨43313,49482023⟩,⟨46777,52686279⟩,⟨50430,56119993⟩,⟨55301,60766752⟩,⟨60172,65473923⟩,⟨66667,71821394⟩,⟨71537,76621798⟩,⟨78032,83066090⟩,⟨84527,89548290⟩,⟨93187,98236427⟩,⟨98159,103243117⟩,⟨127995,133940235⟩,⟨128995,134969945⟩]=true := by decide +kernel
theorem leaf6x5r2p2q6m0a1e0 : Voucher ((32,0,false),false) 5 6 2 6 345000 128995 31871 56901 2399509 4416 128146117931181863518914 := by
  apply voucher (v:=6) road6x5r2p2q6m0a1e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Pine71.Swell.Affine
end UnitAspen6x5r2p2q6m0

section UnitAspen6x5r2p3q6m0
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Affine

theorem road6x5r2p3q6m0a0e0 : pageMix ((32,0,false),false) 5 6 345000 133232 2399509 5064 3007 24080909 [⟨3905,24202939⟩,⟨5104,24593619⟩,⟨7901,25925329⟩,⟨10698,27527695⟩,⟨14428,29988718⟩,⟨15572,30032573⟩,⟨17099,30329939⟩,⟨18626,30838792⟩,⟨20662,31764982⟩,⟨22188,32602012⟩,⟨24224,33865028⟩,⟨26260,35259290⟩,⟨28975,37274447⟩,⟨32537,40118764⟩,⟨34573,41821896⟩,⟨37288,44160819⟩,⟨42038,48396647⟩,⟨44752,50880124⟩,⟨48372,54247671⟩,⟨55051,60586580⟩,⟨58868,64264719⟩,⟨63958,69216925⟩,⟨72864,77980025⟩,⟨77953,83029658⟩,⟨84740,89800211⟩,⟨89829,94898783⟩,⟨96615,101721087⟩,⟨105663,110851022⟩,⟨112449,117718545⟩,⟨133232,139089093⟩]=true := by decide +kernel
theorem leaf6x5r2p3q6m0a0e0 : Voucher ((32,0,false),false) 5 6 3 6 345000 133232 33175 56549 2399509 5064 143871658021488041005680 := by
  apply voucher (v:=6) road6x5r2p3q6m0a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x5r2p3q6m0a1e0 : pageMix ((32,0,false),false) 5 6 345000 133232 2399509 4517 3007 24080909 [⟨3905,24202939⟩,⟨5104,24593619⟩,⟨7901,25925329⟩,⟨10698,27527695⟩,⟨14428,29988718⟩,⟨15572,30032573⟩,⟨17099,30329939⟩,⟨18626,30838792⟩,⟨20662,31764982⟩,⟨22188,32602012⟩,⟨24224,33865028⟩,⟨26260,35259290⟩,⟨28975,37274447⟩,⟨32537,40118764⟩,⟨34573,41821896⟩,⟨37288,44160819⟩,⟨42038,48396647⟩,⟨44752,50880124⟩,⟨48372,54247671⟩,⟨52188,57852272⟩,⟨57278,62728427⟩,⟨62367,67663866⟩,⟨69153,74315656⟩,⟨74242,79344752⟩,⟨81028,86092618⟩,⟨87814,92878002⟩,⟨96863,101970859⟩,⟨99831,104962262⟩,⟨102058,107219499⟩,⟨133232,139317776⟩]=true := by decide +kernel
theorem leaf6x5r2p3q6m0a1e0 : Voucher ((32,0,false),false) 5 6 3 6 345000 133232 33175 56549 2399509 4517 143888847291142557169990 := by
  apply voucher (v:=6) road6x5r2p3q6m0a1e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Pine71.Swell.Affine
end UnitAspen6x5r2p3q6m0

section UnitAspen6x6r2p2q6m0
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Affine

theorem road6x6r2p2q6m0a0e0 : pageMix ((32,0,false),false) 6 6 345000 128830 2503942 4819 2988 23931181 [⟨3881,24052499⟩,⟨5072,24440512⟩,⟨7852,25763910⟩,⟨10631,27355745⟩,⟨14338,29801125⟩,⟨15441,29841020⟩,⟨16912,30118846⟩,⟨18383,30596890⟩,⟨20346,31471325⟩,⟨21817,32263797⟩,⟨23779,33461956⟩,⟨25741,34787380⟩,⟨28357,36706501⟩,⟨31790,39421305⟩,⟨33752,41048903⟩,⟨36368,43285910⟩,⟨40946,47343001⟩,⟨43562,49724152⟩,⟨47050,52953777⟩,⟨53487,59039372⟩,⟨57165,62572084⟩,⟨62070,67330808⟩,⟨70653,75756466⟩,⟨75558,80614100⟩,⟨82098,87127275⟩,⟨88637,93672498⟩,⟨97357,102440646⟩,⟨105532,110692925⟩,⟨108802,114003805⟩,⟨128830,134626763⟩]=true := by decide +kernel
theorem leaf6x6r2p2q6m0a0e0 : Voucher ((32,0,false),false) 6 6 2 6 345000 128830 32079 57644 2503942 4819 131866955316991337813232 := by
  apply voucher (v:=6) road6x6r2p2q6m0a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x6r2p2q6m0a1e0 : pageMix ((32,0,false),false) 6 6 345000 129830 2503942 4299 2988 23976758 [⟨3881,24096523⟩,⟨5072,24483271⟩,⟨6263,25000995⟩,⟨7852,25804964⟩,⟨10631,27395621⟩,⟨14338,29859071⟩,⟨15441,29894746⟩,⟨16912,30167801⟩,⟨18383,30641840⟩,⟨20346,31511837⟩,⟨21817,32301513⟩,⟨23779,33496485⟩,⟨25741,34819216⟩,⟨28357,36735334⟩,⟨31790,39446960⟩,⟨33752,41073037⟩,⟨36368,43308276⟩,⟨40946,47362826⟩,⟨43562,49742768⟩,⟨47050,52970994⟩,⟨50728,56429865⟩,⟨55633,61110991⟩,⟨60537,65851722⟩,⟨67077,72245069⟩,⟨71981,77080216⟩,⟨78521,83570587⟩,⟨85061,90098933⟩,⟨93781,98848668⟩,⟨98788,103941679⟩,⟨128830,134872681⟩,⟨129830,135902375⟩]=true := by decide +kernel
theorem leaf6x6r2p2q6m0a1e0 : Voucher ((32,0,false),false) 6 6 2 6 345000 129830 32079 57644 2503942 4299 134131513519226822142872 := by
  apply voucher (v:=6) road6x6r2p2q6m0a1e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Pine71.Swell.Affine
end UnitAspen6x6r2p2q6m0

section UnitAspen6x6r2p3q6m0
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Affine

theorem road6x6r2p3q6m0a0e0 : pageMix ((32,0,false),false) 6 6 345000 134257 2518045 4932 3027 24245592 [⟨3932,24368505⟩,⟨5139,24761760⟩,⟨7955,26102332⟩,⟨10771,27715384⟩,⟨14526,30192761⟩,⟨15679,30237020⟩,⟨17218,30536976⟩,⟨18756,31049800⟩,⟨20808,31983714⟩,⟨22346,32827703⟩,⟨24398,34101166⟩,⟨26450,35506905⟩,⟨29186,37538307⟩,⟨32776,40405775⟩,⟨34827,42121863⟩,⟨37563,44479369⟩,⟨42350,48748957⟩,⟨45086,51252961⟩,⟨48734,54647041⟩,⟨55466,61037027⟩,⟨59312,64743495⟩,⟨64442,69735070⟩,⟨68288,73506283⟩,⟨73418,78567718⟩,⟨78547,83657369⟩,⟨85386,90480178⟩,⟨94362,99483815⟩,⟨106330,111552339⟩,⟨110319,115587346⟩,⟨134257,140221129⟩]=true := by decide +kernel
theorem leaf6x6r2p3q6m0a0e0 : Voucher ((32,0,false),false) 6 6 3 6 345000 134257 33430 57419 2518045 4932 151574495489556749321449 := by
  apply voucher (v:=6) road6x6r2p3q6m0a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x6r2p3q6m0a1e0 : pageMix ((32,0,false),false) 6 6 345000 134257 2518045 4400 3027 24245592 [⟨3932,24368505⟩,⟨5139,24761760⟩,⟨6345,25286880⟩,⟨7955,26102332⟩,⟨10771,27715384⟩,⟨14526,30192761⟩,⟨15679,30237020⟩,⟨17218,30536976⟩,⟨18756,31049800⟩,⟨20808,31983714⟩,⟨22346,32827703⟩,⟨24398,34101166⟩,⟨26450,35506905⟩,⟨29186,37538307⟩,⟨32776,40405775⟩,⟨34827,42121863⟩,⟨37563,44479369⟩,⟨42350,48748957⟩,⟨45086,51252961⟩,⟨48734,54647041⟩,⟨52580,58280437⟩,⟨57710,63195454⟩,⟨62839,68170161⟩,⟨69678,74874450⟩,⟨74807,79943432⟩,⟨81646,86744416⟩,⟨90764,95868974⟩,⟨96626,101761902⟩,⟨97604,102746763⟩,⟨134257,140458937⟩]=true := by decide +kernel
theorem leaf6x6r2p3q6m0a1e0 : Voucher ((32,0,false),false) 6 6 3 6 345000 134257 33430 57419 2518045 4400 151603767907682210282104 := by
  apply voucher (v:=6) road6x6r2p3q6m0a1e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Pine71.Swell.Affine
end UnitAspen6x6r2p3q6m0

section UnitAspen6x7r2p2q6m0
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Affine

theorem road6x7r2p2q6m0a0e0 : pageMix ((32,0,false),false) 7 6 345000 129437 2751331 4395 2705 21664690 [⟨3513,21774439⟩,⟨4592,22125982⟩,⟨7108,23323784⟩,⟨9624,24765019⟩,⟨12980,26979111⟩,⟨14102,27029506⟩,⟨15599,27346723⟩,⟨17095,27880438⟩,⟨19091,28841467⟩,⟨20587,29702896⟩,⟨22583,30994458⟩,⟨24578,32411249⟩,⟨27239,34448580⟩,⟨30731,37309492⟩,⟨32726,39015363⟩,⟨35387,41352717⟩,⟨40043,45572848⟩,⟨42704,48041678⟩,⟨46253,51383539⟩,⟨49994,54954803⟩,⟨54983,59777594⟩,⟨59972,64653287⟩,⟨66624,71215825⟩,⟨71612,76172147⟩,⟨78264,82818024⟩,⟨84916,89496251⟩,⟨93786,98439605⟩,⟨97423,102116860⟩,⟨98879,103590399⟩,⟨129437,135053343⟩]=true := by decide +kernel
theorem leaf6x7r2p2q6m0a0e0 : Voucher ((32,0,false),false) 7 6 2 6 345000 129437 28994 57985 2751331 4395 131878490881538542940122 := by
  apply voucher (v:=6) road6x7r2p2q6m0a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x7r2p2q6m0a1e0 : pageMix ((32,0,false),false) 7 6 345000 129437 2751331 3920 2705 21664690 [⟨3513,21774439⟩,⟨4592,22125982⟩,⟨7108,23323784⟩,⟨9624,24765019⟩,⟨12980,26979111⟩,⟨14102,27029506⟩,⟨15599,27346723⟩,⟨17095,27880438⟩,⟨19091,28841467⟩,⟨20587,29702896⟩,⟨22583,30994458⟩,⟨24578,32411249⟩,⟨27239,34448580⟩,⟨30731,37309492⟩,⟨32726,39015363⟩,⟨35387,41352717⟩,⟨40043,45572848⟩,⟨42704,48041678⟩,⟨46253,51383539⟩,⟨49058,54057203⟩,⟨52800,57659919⟩,⟨56541,61295192⟩,⟨61531,66185679⟩,⟨65272,69877211⟩,⟨70261,74827172⟩,⟨75250,79802272⟩,⟨81903,86467869⟩,⟨85783,90368657⟩,⟨88693,93314816⟩,⟨129437,135266427⟩]=true := by decide +kernel
theorem leaf6x7r2p2q6m0a1e0 : Voucher ((32,0,false),false) 7 6 2 6 345000 129437 28994 57985 2751331 3920 131913001047703207844356 := by
  apply voucher (v:=6) road6x7r2p2q6m0a1e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Pine71.Swell.Affine
end UnitAspen6x7r2p2q6m0

section UnitAspen6x7r2p3q6m0
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Affine

theorem road6x7r2p3q6m0a0e0 : pageMix ((32,0,false),false) 7 6 345000 133650 2751331 4757 2726 21843006 [⟨3541,21953437⟩,⟨4628,22307395⟩,⟨7166,23515506⟩,⟨9703,24968761⟩,⟨13087,27201249⟩,⟨14248,27255830⟩,⟨15798,27592689⟩,⟨17347,28156784⟩,⟨19413,29168599⟩,⟨20962,30073561⟩,⟨23028,31427256⟩,⟨25094,32910320⟩,⟨27849,35038984⟩,⟨31464,38023000⟩,⟨33530,39800920⟩,⟨36285,42234546⟩,⟨41105,46623956⟩,⟨43859,49189253⟩,⟨47533,52660905⟩,⟨50437,55437457⟩,⟨54311,59177432⟩,⟨58184,62949983⟩,⟨63350,68023482⟩,⟨67223,71852221⟩,⟨72388,76985045⟩,⟨77553,82142906⟩,⟨84440,89051357⟩,⟨93478,98159046⟩,⟨105530,110357813⟩,⟨133650,139285384⟩]=true := by decide +kernel
theorem leaf6x7r2p3q6m0a0e0 : Voucher ((32,0,false),false) 7 6 3 6 345000 133650 33279 56341 2751331 4757 150224226843256921687672 := by
  apply voucher (v:=6) road6x7r2p3q6m0a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x7r2p3q6m0a1e0 : pageMix ((32,0,false),false) 7 6 345000 133650 2751331 4244 2726 21843006 [⟨3541,21953437⟩,⟨4628,22307395⟩,⟨7166,23515506⟩,⟨9703,24968761⟩,⟨13087,27201249⟩,⟨14248,27255830⟩,⟨15798,27592689⟩,⟨17347,28156784⟩,⟨19413,29168599⟩,⟨20962,30073561⟩,⟨23028,31427256⟩,⟨25094,32910320⟩,⟨27849,35038984⟩,⟨31464,38023000⟩,⟨33530,39800920⟩,⟨36285,42234546⟩,⟨41105,46623956⟩,⟨43859,49189253⟩,⟨47533,52660905⟩,⟨54311,59177432⟩,⟨58184,62949983⟩,⟨63350,68023482⟩,⟨67223,71852221⟩,⟨72388,76985045⟩,⟨77553,82142906⟩,⟨84440,89051357⟩,⟨92474,97145353⟩,⟨94195,98883235⟩,⟨98500,103289759⟩,⟨133650,139484518⟩]=true := by decide +kernel
theorem leaf6x7r2p3q6m0a1e0 : Voucher ((32,0,false),false) 7 6 3 6 345000 133650 33279 56341 2751331 4244 150254693524077186506554 := by
  apply voucher (v:=6) road6x7r2p3q6m0a1e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Pine71.Swell.Affine
end UnitAspen6x7r2p3q6m0

section UnitAspen6x8r2p2q6m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Affine

theorem road6x8r2p2q6m4a0e0 : pageMix ((10,2,true),true) 8 6 345000 130862 4781700 4209 2042 16378109 [⟨3467,16725254⟩,⟨5368,17629795⟩,⟨7268,18717946⟩,⟨9803,20397454⟩,⟨10578,20425369⟩,⟨11612,20624290⟩,⟨12645,20966062⟩,⟨14024,21590235⟩,⟨15057,22154671⟩,⟨16436,23007453⟩,⟨17814,23948695⟩,⟨19652,25310017⟩,⟨21590,26844863⟩,⟨24174,29007896⟩,⟨26758,31268383⟩,⟨30205,34391805⟩,⟨32789,36792699⟩,⟨36235,40052860⟩,⟨39681,43363645⟩,⟨44277,47837494⟩,⟨48153,51649289⟩,⟨53322,56773703⟩,⟨58491,61933561⟩,⟨65383,68853911⟩,⟨70551,74066113⟩,⟨77443,81040143⟩,⟨84335,88034609⟩,⟨93525,97385204⟩,⟨98801,102796944⟩,⟨130462,135404910⟩,⟨130862,135816883⟩]=true := by decide +kernel
theorem leaf6x8r2p2q6m4a0e0 : Voucher ((10,2,true),true) 8 6 2 6 345000 130862 28180 56357 4781700 4209 128646395269326143598000 := by
  apply voucher (v:=6) road6x8r2p2q6m4a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x8r2p2q6m4a0e1 : pageMix ((10,2,false),true) 8 6 345000 130862 4781700 4209 2042 16326297 [⟨3467,16676615⟩,⟨5368,17583027⟩,⟨7268,18672452⟩,⟨9803,20331292⟩,⟨10578,20364148⟩,⟨11612,20568623⟩,⟨12645,20915027⟩,⟨14024,21544306⟩,⟨15057,22111945⟩,⟨16436,22968366⟩,⟨17814,23912673⟩,⟨19652,25277405⟩,⟨21590,26815208⟩,⟨24174,28981436⟩,⟨26758,31244495⟩,⟨30205,34370654⟩,⟨32789,36773220⟩,⟨36235,40035236⟩,⟨39681,43347554⟩,⟨44277,47823072⟩,⟨48153,51636028⟩,⟨53322,56761726⟩,⟨58491,61922641⟩,⟨65383,68844140⟩,⟨70551,74057056⟩,⟨77443,81031891⟩,⟨84335,88027030⟩,⟨93525,97378368⟩,⟨98801,102790185⟩,⟨130462,135398180⟩,⟨130862,135810153⟩]=true := by decide +kernel
theorem leaf6x8r2p2q6m4a0e1 : Voucher ((10,2,false),true) 8 6 2 6 345000 130862 28180 56357 4781700 4209 128646395269326143598000 := by
  apply voucher (v:=6) road6x8r2p2q6m4a0e1
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x8r2p2q6m4a0e2 : pageMix ((10,2,false),false) 8 6 345000 130862 4781700 4209 3843 30814792 [⟨4992,30969501⟩,⟨6524,31467187⟩,⟨8056,32133019⟩,⟨10099,33166292⟩,⟨11631,34012968⟩,⟨13674,35211706⟩,⟨15717,36474323⟩,⟨18442,38365690⟩,⟨20020,38432533⟩,⟨20921,38577070⟩,⟨22124,38870553⟩,⟨23025,39155804⟩,⟨24228,39612099⟩,⟨25431,40143408⟩,⟨27035,40951133⟩,⟨29139,42153569⟩,⟨30342,42902093⟩,⟨31946,43958471⟩,⟨33148,44788471⟩,⟨34752,45940705⟩,⟨36355,47136966⟩,⟨38494,48793112⟩,⟨40598,50479227⟩,⟨43404,52801516⟩,⟨46210,55193720⟩,⟨49952,58472073⟩,⟨52758,60984661⟩,⟨56500,64394412⟩,⟨60241,67859052⟩,⟨65231,72550492⟩,⟨65431,72739965⟩]=true := by decide +kernel
theorem leaf6x8r2p2q6m4a0e2 : Voucher ((10,2,false),false) 8 6 2 6 345000 130862 28180 56357 4781700 4209 128646395269326143598000 := by
  apply voucher (v:=5) road6x8r2p2q6m4a0e2
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Pine71.Swell.Affine
end UnitAspen6x8r2p2q6m4

section UnitAspen6x8r2p3q6m3
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Affine

theorem road6x8r2p3q6m3a0e0 : pageMix ((10,3,false),true) 8 6 345000 135509 3982473 4643 2369 18978559 [⟨3077,19074619⟩,⟨4022,19382434⟩,⟨6227,20432136⟩,⟨8431,21694654⟩,⟨11371,23634047⟩,⟨13231,23840326⟩,⟨14294,24160055⟩,⟨15713,24752323⟩,⟨18194,26117910⟩,⟨19612,27035531⟩,⟨21504,28373036⟩,⟨23498,29890732⟩,⟨26157,32043517⟩,⟨28815,34304992⟩,⟨32361,37445250⟩,⟨35019,39867873⟩,⟨38565,43168159⟩,⟨42111,46528270⟩,⟨46839,51077792⟩,⟨50827,54961901⟩,⟨56145,60191067⟩,⟨61462,65462444⟩,⟨68553,72542338⟩,⟨73870,77879314⟩,⟨80961,85025573⟩,⟨88052,92197271⟩,⟨97507,101789822⟩,⟨102935,107308944⟩,⟨107588,112072700⟩,⟨135509,140827990⟩]=true := by decide +kernel
theorem leaf6x8r2p3q6m3a0e0 : Voucher ((10,3,false),true) 8 6 3 6 345000 135509 33742 55889 3982473 4643 155845517857377277249659 := by
  apply voucher (v:=6) road6x8r2p3q6m3a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x8r2p3q6m3a0e1 : pageMix ((10,3,false),false) 8 6 345000 135509 3982473 4643 3545 28396368 [⟨4604,28539907⟩,⟨6018,29000118⟩,⟨7431,29614924⟩,⟨9316,30569055⟩,⟨10729,31350481⟩,⟨12613,32456552⟩,⟨14497,33621484⟩,⟨17011,35356235⟩,⟨17744,35358917⟩,⟨18722,35455018⟩,⟨19700,35642469⟩,⟨21005,36012783⟩,⟨21983,36367000⟩,⟨23287,36925718⟩,⟨24591,37568753⟩,⟨26331,38536309⟩,⟨28613,39959476⟩,⟨29917,40837188⟩,⟨31656,42068270⟩,⟨34699,44359550⟩,⟨36438,45733119⟩,⟨38758,47624787⟩,⟨41040,49541159⟩,⟨44083,52167452⟩,⟨47126,54860174⟩,⟨51184,58533707⟩,⟨54227,61338657⟩,⟨58285,65133256⟩,⟨62343,68978465⟩,⟨67754,74168594⟩]=true := by decide +kernel
theorem leaf6x8r2p3q6m3a0e1 : Voucher ((10,3,false),false) 8 6 3 6 345000 135509 33742 55889 3982473 4643 155845517857377277249659 := by
  apply voucher (v:=5) road6x8r2p3q6m3a0e1
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x8r2p3q6m3a1e0 : pageMix ((10,3,false),true) 8 6 345000 135509 3982473 4142 2369 18978559 [⟨3077,19074619⟩,⟨4022,19382434⟩,⟨6227,20432136⟩,⟨8431,21694654⟩,⟨11371,23634047⟩,⟨12168,23657783⟩,⟨13231,23840326⟩,⟨14294,24160055⟩,⟨15713,24752323⟩,⟨16776,25293656⟩,⟨18194,26117910⟩,⟨19612,27035531⟩,⟨21504,28373036⟩,⟨23498,29890732⟩,⟨26157,32043517⟩,⟨28815,34304992⟩,⟨32361,37445250⟩,⟨35019,39867873⟩,⟨38565,43168159⟩,⟨42111,46528270⟩,⟨46839,51077792⟩,⟨53818,57896861⟩,⟨57806,61833739⟩,⟨63125,67118304⟩,⟨67113,71100749⟩,⟨72431,76432878⟩,⟨77749,81784972⟩,⟨84840,88945975⟩,⟨92078,96278163⟩,⟨135509,140981162⟩]=true := by decide +kernel
theorem leaf6x8r2p3q6m3a1e0 : Voucher ((10,3,false),true) 8 6 3 6 345000 135509 33742 55889 3982473 4142 155877947272728457717334 := by
  apply voucher (v:=6) road6x8r2p3q6m3a1e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x8r2p3q6m3a1e1 : pageMix ((10,3,false),false) 8 6 345000 135509 3982473 4142 3545 28396368 [⟨4604,28539907⟩,⟨6018,29000118⟩,⟨7431,29614924⟩,⟨9316,30569055⟩,⟨10729,31350481⟩,⟨12613,32456552⟩,⟨14497,33621484⟩,⟨17011,35356235⟩,⟨17744,35358917⟩,⟨18722,35455018⟩,⟨19700,35642469⟩,⟨21005,36012783⟩,⟨21983,36367000⟩,⟨23287,36925718⟩,⟨24591,37568753⟩,⟨26331,38536309⟩,⟨28613,39959476⟩,⟨29917,40837188⟩,⟨31656,42068270⟩,⟨34699,44359550⟩,⟨36438,45733119⟩,⟨38758,47624787⟩,⟨41040,49541159⟩,⟨44083,52167452⟩,⟨47126,54860174⟩,⟨51184,58533707⟩,⟨54227,61338657⟩,⟨58285,65133256⟩,⟨62343,68978465⟩,⟨67754,74168594⟩]=true := by decide +kernel
theorem leaf6x8r2p3q6m3a1e1 : Voucher ((10,3,false),false) 8 6 3 6 345000 135509 33742 55889 3982473 4142 155877947272728457717334 := by
  apply voucher (v:=5) road6x8r2p3q6m3a1e1
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Pine71.Swell.Affine
end UnitAspen6x8r2p3q6m3

section UnitAspen6x9r2p2q6m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Affine

theorem road6x9r2p2q6m4a0e0 : pageMix ((10,2,true),true) 9 6 345000 132207 4545484 4257 2143 17175653 [⟨2784,17262453⟩,⟨3639,17540882⟩,⟨5635,18491112⟩,⟨7630,19634014⟩,⟨10291,21389609⟩,⟨11074,21417315⟩,⟨12118,21612321⟩,⟨13162,21948544⟩,⟨14556,22564856⟩,⟨15600,23123668⟩,⟨16993,23969554⟩,⟨18385,24905296⟩,⟨20243,26262583⟩,⟨22201,27795152⟩,⟨24812,29959328⟩,⟨27423,32224758⟩,⟨30906,35359528⟩,⟨33517,37771822⟩,⟨36999,41050229⟩,⟨40481,44382063⟩,⟨45124,48886396⟩,⟨49040,52726613⟩,⟨54263,57892184⟩,⟨59486,63095532⟩,⟨66450,70076622⟩,⟨71672,75335980⟩,⟨78636,82374529⟩,⟨85599,89433984⟩,⟨94885,98874355⟩,⟨132207,137292527⟩]=true := by decide +kernel
theorem leaf6x9r2p2q6m4a0e0 : Voucher ((10,2,true),true) 9 6 2 6 345000 132207 28557 57111 4545484 4257 136446691097298838712408 := by
  apply voucher (v:=6) road6x9r2p2q6m4a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x9r2p2q6m4a0e1 : pageMix ((10,2,false),true) 9 6 345000 132207 4545484 4257 2143 17071996 [⟨2784,17162317⟩,⟨3639,17443609⟩,⟨5635,18397684⟩,⟨7630,19543243⟩,⟨10291,21258119⟩,⟨11074,21295304⟩,⟨12118,21501038⟩,⟨13162,21846279⟩,⟨14556,22472599⟩,⟨15600,23037724⟩,⟨16993,23890810⟩,⟨18385,24832641⟩,⟨20243,26196730⟩,⟨22201,27735216⟩,⟨24812,29905805⟩,⟨27423,32176407⟩,⟨30906,35316697⟩,⟨33517,37732365⟩,⟨36999,41014522⟩,⟨40481,44349454⟩,⟨45124,48857165⟩,⟨49040,52699731⟩,⟨54263,57867902⟩,⟨59486,63073391⟩,⟨66450,70056809⟩,⟨71672,75317615⟩,⟨78636,82357795⟩,⟨85599,89418614⟩,⟨94885,98860491⟩,⟨132207,137278836⟩]=true := by decide +kernel
theorem leaf6x9r2p2q6m4a0e1 : Voucher ((10,2,false),true) 9 6 2 6 345000 132207 28557 57111 4545484 4257 136446691097298838712408 := by
  apply voucher (v:=6) road6x9r2p2q6m4a0e1
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x9r2p2q6m4a0e2 : pageMix ((10,2,false),false) 9 6 345000 132207 4545484 4257 3963 31749225 [⟨5147,31909450⟩,⟨6727,32423246⟩,⟨8307,33110247⟩,⟨10414,34176148⟩,⟨11994,35049495⟩,⟨14101,36285952⟩,⟨16207,37587654⟩,⟨19017,39526224⟩,⟨20605,39593266⟩,⟨21512,39736362⟩,⟨22723,40026857⟩,⟨23630,40309369⟩,⟨24841,40761645⟩,⟨26051,41288309⟩,⟨27665,42090116⟩,⟨29782,43285191⟩,⟨30992,44029608⟩,⟨32606,45081434⟩,⟨33816,45908794⟩,⟨35430,47057627⟩,⟨37044,48251904⟩,⟨39196,49905156⟩,⟨41313,51589636⟩,⟨44137,53911815⟩,⟨46961,56305520⟩,⟨50727,59588094⟩,⟨53550,62104422⟩,⟨57316,65522044⟩,⟨61081,68996262⟩,⟨66103,73702720⟩]=true := by decide +kernel
theorem leaf6x9r2p2q6m4a0e2 : Voucher ((10,2,false),false) 9 6 2 6 345000 132207 28557 57111 4545484 4257 136446691097298838712408 := by
  apply voucher (v:=5) road6x9r2p2q6m4a0e2
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Pine71.Swell.Affine
end UnitAspen6x9r2p2q6m4

section UnitAspen6x9r2p3q6m3
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Affine

theorem road6x9r2p3q6m3a0e0 : pageMix ((10,3,false),true) 9 6 345000 135509 3849268 4639 2484 19899017 [⟨3226,19999655⟩,⟨4217,20322379⟩,⟨6528,21422336⟩,⟨8839,22745941⟩,⟨11922,24779518⟩,⟨12715,24800433⟩,⟨13774,24972603⟩,⟨14833,25277355⟩,⟨16245,25845036⟩,⟨18715,27163967⟩,⟨20127,28054952⟩,⟨22010,29357277⟩,⟨23995,30840009⟩,⟨26642,32949322⟩,⟨29289,35171670⟩,⟨32819,38263436⟩,⟨35466,40653703⟩,⟨38996,43913072⟩,⟨42525,47234592⟩,⟨47232,51738334⟩,⟨51202,55586502⟩,⟨56496,60771061⟩,⟨61790,66001848⟩,⟨68850,73030937⟩,⟨74144,78332214⟩,⟨81204,85432778⟩,⟨88263,92559815⟩,⟨97676,102095953⟩,⟨103080,107583822⟩,⟨135509,140954689⟩]=true := by decide +kernel
theorem leaf6x9r2p3q6m3a0e0 : Voucher ((10,3,false),true) 9 6 3 6 345000 135509 33269 56068 3849268 4639 160726766386511566149307 := by
  apply voucher (v:=6) road6x9r2p3q6m3a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x9r2p3q6m3a0e1 : pageMix ((10,3,false),false) 9 6 345000 135509 3849268 4639 3675 29432726 [⟨4773,29581690⟩,⟨6237,30058088⟩,⟨7701,30694857⟩,⟨9655,31683623⟩,⟨11119,32493046⟩,⟨13072,33639360⟩,⟨15025,34846718⟩,⟨17630,36644564⟩,⟨19320,36734810⟩,⟨20286,36911018⟩,⟨21575,37261532⟩,⟨22541,37598321⟩,⟨23829,38131424⟩,⟨25117,38746992⟩,⟨26836,39676364⟩,⟨29090,41047783⟩,⟨30378,41895712⟩,⟨32096,43087441⟩,⟨33384,44020497⟩,⟨35102,45310702⟩,⟨36820,46646314⟩,⟨39111,48487576⟩,⟨41365,50355951⟩,⟨44371,52920304⟩,⟨47377,55553024⟩,⟨51386,59149596⟩,⟨54392,61898460⟩,⟨58400,65619823⟩,⟨62408,69393966⟩,⟨67754,74493833⟩]=true := by decide +kernel
theorem leaf6x9r2p3q6m3a0e1 : Voucher ((10,3,false),false) 9 6 3 6 345000 135509 33269 56068 3849268 4639 160726766386511566149307 := by
  apply voucher (v:=5) road6x9r2p3q6m3a0e1
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x9r2p3q6m3a1e0 : pageMix ((10,3,false),true) 9 6 345000 135509 3849268 4138 2484 19899017 [⟨3226,19999655⟩,⟨4217,20322379⟩,⟨6528,21422336⟩,⟨8839,22745941⟩,⟨11922,24779518⟩,⟨12715,24800433⟩,⟨13774,24972603⟩,⟨14833,25277355⟩,⟨16245,25845036⟩,⟨18715,27163967⟩,⟨20127,28054952⟩,⟨22010,29357277⟩,⟨23995,30840009⟩,⟨26642,32949322⟩,⟨29289,35171670⟩,⟨32819,38263436⟩,⟨35466,40653703⟩,⟨38996,43913072⟩,⟨42525,47234592⟩,⟨47232,51738334⟩,⟨50209,54620376⟩,⟨54180,58496445⟩,⟨58151,62401930⟩,⟨63446,67645724⟩,⟨67416,71599082⟩,⟨72711,76895056⟩,⟨78005,82211543⟩,⟨85065,89328026⟩,⟨92271,96616263⟩,⟨135509,141123674⟩]=true := by decide +kernel
theorem leaf6x9r2p3q6m3a1e0 : Voucher ((10,3,false),true) 9 6 3 6 345000 135509 33269 56068 3849268 4138 160762681668596619537073 := by
  apply voucher (v:=6) road6x9r2p3q6m3a1e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x9r2p3q6m3a1e1 : pageMix ((10,3,false),false) 9 6 345000 135509 3849268 4138 3675 29432726 [⟨4773,29581690⟩,⟨6237,30058088⟩,⟨7701,30694857⟩,⟨9655,31683623⟩,⟨11119,32493046⟩,⟨13072,33639360⟩,⟨15025,34846718⟩,⟨17630,36644564⟩,⟨19320,36734810⟩,⟨20286,36911018⟩,⟨21575,37261532⟩,⟨22541,37598321⟩,⟨23829,38131424⟩,⟨25117,38746992⟩,⟨26836,39676364⟩,⟨29090,41047783⟩,⟨30378,41895712⟩,⟨32096,43087441⟩,⟨33384,44020497⟩,⟨35102,45310702⟩,⟨36820,46646314⟩,⟨39111,48487576⟩,⟨41365,50355951⟩,⟨44371,52920304⟩,⟨47377,55553024⟩,⟨51386,59149596⟩,⟨54392,61898460⟩,⟨58400,65619823⟩,⟨62408,69393966⟩,⟨67754,74493833⟩]=true := by decide +kernel
theorem leaf6x9r2p3q6m3a1e1 : Voucher ((10,3,false),false) 9 6 3 6 345000 135509 33269 56068 3849268 4138 160762681668596619537073 := by
  apply voucher (v:=5) road6x9r2p3q6m3a1e1
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Pine71.Swell.Affine
end UnitAspen6x9r2p3q6m3

section UnitAspen6x10r2p2q6m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Affine

theorem road6x10r2p2q6m4a0e0 : pageMix ((10,2,true),true) 10 6 345000 134205 4410997 4188 2261 18113980 [⟨2937,18205717⟩,⟨3839,18499564⟩,⟨5943,19501200⟩,⟨8047,20706440⟩,⟨10853,22557485⟩,⟨11645,22583217⟩,⟨12702,22772502⟩,⟨13758,23101139⟩,⟨15168,23706762⟩,⟨16224,24258034⟩,⟨17634,25095711⟩,⟨19043,26025056⟩,⟨20922,27375395⟩,⟨22903,28904486⟩,⟨25545,31068893⟩,⟨28187,33339028⟩,⟨31710,36484470⟩,⟨34352,38909063⟩,⟨37875,42207168⟩,⟨41398,45562022⟩,⟨46096,50101407⟩,⟨53031,56899867⟩,⟨56994,60822701⟩,⟨62279,66085784⟩,⟨71526,75358842⟩,⟨76810,80684999⟩,⟨83857,87811110⟩,⟨92077,96149044⟩,⟨98242,102460471⟩,⟨134205,139497535⟩]=true := by decide +kernel
theorem leaf6x10r2p2q6m4a0e0 : Voucher ((10,2,true),true) 10 6 2 6 345000 134205 28988 57974 4410997 4188 146523745178037579983157 := by
  apply voucher (v:=6) road6x10r2p2q6m4a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x10r2p2q6m4a0e1 : pageMix ((10,2,false),true) 10 6 345000 134205 4410997 4188 2261 17970664 [⟨2937,18067267⟩,⟨3839,18365083⟩,⟨5943,19372076⟩,⟨8047,20581036⟩,⟨10853,22376074⟩,⟨11645,22414386⟩,⟨12702,22618015⟩,⟨13758,22958778⟩,⟨15168,23577943⟩,⟨16224,24137802⟩,⟨17634,24985322⟩,⟨19043,25923029⟩,⟨20922,27282739⟩,⟨22903,28820018⟩,⟨25545,30993335⟩,⟨28187,33270680⟩,⟨31710,36423837⟩,⟨34352,38853161⟩,⟨37875,42156532⟩,⟨41398,45515743⟩,⟨46096,50059890⟩,⟨53031,56863822⟩,⟨56994,60789180⟩,⟨62279,66055125⟩,⟨71526,75332166⟩,⟨76810,80660166⟩,⟨83857,87788372⟩,⟨92077,96128342⟩,⟨98242,102440131⟩,⟨134205,139477344⟩]=true := by decide +kernel
theorem leaf6x10r2p2q6m4a0e1 : Voucher ((10,2,false),true) 10 6 2 6 345000 134205 28988 57974 4410997 4188 146523745178037579983157 := by
  apply voucher (v:=6) road6x10r2p2q6m4a0e1
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x10r2p2q6m4a0e2 : pageMix ((10,2,false),false) 10 6 345000 134205 4410997 4188 4121 33007913 [⟨5352,33174668⟩,⟨6995,33708984⟩,⟨8637,34422860⟩,⟨10827,35530545⟩,⟨12469,36437983⟩,⟨14659,37722893⟩,⟨16849,39076277⟩,⟨19770,41091036⟩,⟨21366,41154340⟩,⟨22278,41293044⟩,⟨23495,41575892⟩,⟨24407,41851986⟩,⟨25624,42294810⟩,⟨26840,42811611⟩,⟨28463,43600617⟩,⟨30592,44779573⟩,⟨31808,45514736⟩,⟨33431,46555480⟩,⟨36269,48513067⟩,⟨37891,49697831⟩,⟨40055,51340700⟩,⟨42183,53015761⟩,⟨45022,55327663⟩,⟨47860,57712382⟩,⟨51646,60987056⟩,⟨54484,63499455⟩,⟨58270,66914145⟩,⟨62055,70387762⟩,⟨64218,72395560⟩,⟨67102,75094931⟩]=true := by decide +kernel
theorem leaf6x10r2p2q6m4a0e2 : Voucher ((10,2,false),false) 10 6 2 6 345000 134205 28988 57974 4410997 4188 146523745178037579983157 := by
  apply voucher (v:=5) road6x10r2p2q6m4a0e2
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Pine71.Swell.Affine
end UnitAspen6x10r2p2q6m4

section UnitAspen6x10r2p3q6m3
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Affine

theorem road6x10r2p3q6m3a0e0 : pageMix ((10,3,false),true) 10 6 345000 137393 3659115 4335 2584 20695757 [⟨3356,20800606⟩,⟨4386,21136075⟩,⟨6790,22280249⟩,⟨9193,23656474⟩,⟨12399,25771121⟩,⟨13603,25836859⟩,⟨15210,26217056⟩,⟨16816,26843260⟩,⟨18958,27953009⟩,⟨20564,28937017⟩,⟨22706,30399132⟩,⟨24848,31991416⟩,⟨27704,34264225⟩,⟨31451,37432732⟩,⟨33593,39314139⟩,⟨36449,41882768⟩,⟨41447,46502843⟩,⟨44303,49196865⟩,⟨48111,52835020⟩,⟨55138,59652356⟩,⟨59154,63593681⟩,⟨64509,68887123⟩,⟨68524,72878868⟩,⟨73879,78227273⟩,⟨79234,83598377⟩,⟨86374,90787831⟩,⟨94703,99206011⟩,⟨96487,101012731⟩,⟨100950,105585826⟩,⟨137393,143114680⟩]=true := by decide +kernel
theorem leaf6x10r2p3q6m3a0e0 : Voucher ((10,3,false),true) 10 6 3 6 345000 137393 30776 61549 3659115 4335 168708120220766410535071 := by
  apply voucher (v:=6) road6x10r2p3q6m3a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x10r2p3q6m3a0e1 : pageMix ((10,3,false),false) 10 6 345000 137393 3659115 4335 3782 30286866 [⟨4912,30440233⟩,⟨6419,30930636⟩,⟨7925,31585618⟩,⟨9935,32602567⟩,⟨11441,33435072⟩,⟨13451,34614662⟩,⟨15461,35857098⟩,⟨18141,37706420⟩,⟨19846,37794601⟩,⟨20820,37968661⟩,⟨22120,38315920⟩,⟨23094,38650096⟩,⟨24394,39180393⟩,⟨25693,39793097⟩,⟨27426,40718949⟩,⟨29700,42088093⟩,⟨30999,42935231⟩,⟨32732,44126985⟩,⟨34031,45060515⟩,⟨35764,46352386⟩,⟨37496,47689747⟩,⟨39807,49535602⟩,⟨42081,51410035⟩,⟨45113,53983653⟩,⟨48145,56627378⟩,⟨52188,60240338⟩,⟨55219,63002514⟩,⟨59262,66744843⟩,⟨63305,70541618⟩,⟨68696,75672220⟩]=true := by decide +kernel
theorem leaf6x10r2p3q6m3a0e1 : Voucher ((10,3,false),false) 10 6 3 6 345000 137393 30776 61549 3659115 4335 168708120220766410535071 := by
  apply voucher (v:=5) road6x10r2p3q6m3a0e1
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Pine71.Swell.Affine
end UnitAspen6x10r2p3q6m3

section UnitAspen6x11r2p2q6m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Affine

theorem road6x11r2p2q6m4a0e0 : pageMix ((10,2,true),true) 11 6 345000 136482 4227027 4113 2360 18913584 [⟨3065,19008954⟩,⟨4007,19315560⟩,⟨6205,20361707⟩,⟨8402,21620106⟩,⟨11332,23552697⟩,⟨12136,23577310⟩,⟨13208,23763730⟩,⟨14280,24089447⟩,⟨15710,24691350⟩,⟨16782,25241232⟩,⟨18212,26077785⟩,⟨19641,27007680⟩,⟨21548,28362250⟩,⟨23558,29898371⟩,⟨26239,32076439⟩,⟨28919,34363207⟩,⟨32494,37536713⟩,⟨35174,39984298⟩,⟨38749,43317290⟩,⟨42323,46708851⟩,⟨47089,51300506⟩,⟨54125,58181931⟩,⟨58146,62154558⟩,⟨63508,67485516⟩,⟨72890,76881401⟩,⟨78251,82279247⟩,⟨85400,89501678⟩,⟨90612,94781281⟩,⟨92697,96896127⟩,⟨136482,141983242⟩]=true := by decide +kernel
theorem leaf6x11r2p2q6m4a0e0 : Voucher ((10,2,true),true) 11 6 2 6 345000 136482 29480 58957 4227027 4113 157966514341331157642500 := by
  apply voucher (v:=6) road6x11r2p2q6m4a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x11r2p2q6m4a0e1 : pageMix ((10,2,false),true) 11 6 345000 136482 4227027 4113 2360 18738786 [⟨3065,18840089⟩,⟨4007,19151547⟩,⟨6205,20204260⟩,⟨8402,21467227⟩,⟨11332,23335766⟩,⟨12136,23371280⟩,⟨13208,23574777⟩,⟨14280,23915004⟩,⟨15710,24533166⟩,⟨16782,25093406⟩,⟨18212,25941856⟩,⟨19641,26881889⟩,⟨21548,28247860⟩,⟨23558,29793968⟩,⟨26239,31982934⟩,⟨28919,34278539⟩,⟨32494,37461526⟩,⟨35174,39914932⟩,⟨38749,43254417⟩,⟨42323,46651356⟩,⟨47089,51248896⟩,⟨54125,58137092⟩,⟨58146,62112845⟩,⟨63508,67447351⟩,⟨72890,76848178⟩,⟨78251,82248312⟩,⟨85400,89473345⟩,⟨90612,94754584⟩,⟨92697,96870033⟩,⟨136482,141957119⟩]=true := by decide +kernel
theorem leaf6x11r2p2q6m4a0e1 : Voucher ((10,2,false),true) 11 6 2 6 345000 136482 29480 58957 4227027 4113 157966514341331157642500 := by
  apply voucher (v:=6) road6x11r2p2q6m4a0e1
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x11r2p2q6m4a0e2 : pageMix ((10,2,false),false) 11 6 345000 136482 4227027 4113 4254 34070229 [⟨5525,34242490⟩,⟨7220,34793662⟩,⟨8915,35530442⟩,⟨11175,36673329⟩,⟨12870,37609901⟩,⟨15130,38935678⟩,⟨17390,40332115⟩,⟨20405,42411719⟩,⟨22018,42473117⟩,⟨22940,42610106⟩,⟨24170,42890306⟩,⟨25091,43164122⟩,⟨26321,43604298⟩,⟨27551,44119197⟩,⟨29191,44905592⟩,⟨31342,46082194⟩,⟨32571,46816953⟩,⟨34211,47857756⟩,⟨37080,49818517⟩,⟨38719,51005803⟩,⟨40906,52653530⟩,⟨43057,54334982⟩,⟨45926,56656716⟩,⟨48795,59053997⟩,⟨52621,62346865⟩,⟨55489,64874591⟩,⟨59315,68311642⟩,⟨63140,71809541⟩,⟨65326,73832104⟩,⟨68241,76552240⟩]=true := by decide +kernel
theorem leaf6x11r2p2q6m4a0e2 : Voucher ((10,2,false),false) 11 6 2 6 345000 136482 29480 58957 4227027 4113 157966514341331157642500 := by
  apply voucher (v:=5) road6x11r2p2q6m4a0e2
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Pine71.Swell.Affine
end UnitAspen6x11r2p2q6m4

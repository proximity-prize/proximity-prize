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
    (hd : d≤1049) (he : e≤m)
    (ht : ∀z∈clearSet H J I₀,∀ i j : ℕ,47253*j+d*i≤r → hazard u₁*j≤m →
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
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47253:ℕ)≤κ)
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
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47253:ℕ)≤κ)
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

theorem road6x2r2p2q6m0a0e0 : pageMix ((32,0,false),false) 2 6 345000 131183 1656804 3762 3431 27763396 [⟨4456,27905494⟩,⟨5824,28360227⟩,⟨7192,28968042⟩,⟨9016,29910825⟩,⟨12207,31776374⟩,⟨16463,34538970⟩,⟨17568,34588609⟩,⟨19043,34857796⟩,⟨20517,35312510⟩,⟨22483,36144612⟩,⟨23957,36902777⟩,⟨25923,38055545⟩,⟨27888,39337805⟩,⟨30510,41207426⟩,⟨33950,43869682⟩,⟨35915,45472949⟩,⟨38537,47686031⟩,⟨43124,51716820⟩,⟨45745,54091167⟩,⟨49240,57320085⟩,⟨52004,59915721⟩,⟨55690,63424573⟩,⟨59375,66977272⟩,⟨64290,71772082⟩,⟨70433,77836210⟩,⟨78624,86014953⟩,⟨81081,88484663⟩,⟨84358,91900343⟩,⟨104425,112923040⟩,⟨131183,140969178⟩]=true := by decide +kernel
theorem leaf6x2r2p2q6m0a0e0 : Voucher ((32,0,false),false) 2 6 2 6 345000 131183 32665 56278 1656804 3762 128796595126133262461319 := by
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

theorem road6x3r2p2q6m0a0e0 : pageMix ((32,0,false),false) 3 6 345000 128830 2364698 5150 2808 22738550 [⟨3648,22854603⟩,⟨4768,23226688⟩,⟨7383,24496853⟩,⟨9997,26025094⟩,⟨13484,28288626⟩,⟨14595,28354296⟩,⟨16078,28681701⟩,⟨17560,29218619⟩,⟨19537,30178427⟩,⟨21019,31037335⟩,⟨22996,32324811⟩,⟨24972,33737931⟩,⟨27608,35772216⟩,⟨31066,38631541⟩,⟨35678,42679689⟩,⟨40290,46910688⟩,⟨42925,49387168⟩,⟨46440,52742001⟩,⟨52925,59048310⟩,⟨56630,62702630⟩,⟨61572,67620809⟩,⟨70219,76316676⟩,⟨75160,81324505⟩,⟨81750,88036749⟩,⟨86691,93089491⟩,⟨93279,99848035⟩,⟨99867,106626729⟩,⟨108652,115691008⟩,⟨114417,121651926⟩,⟨128830,136768053⟩]=true := by decide +kernel
theorem leaf6x3r2p2q6m0a0e0 : Voucher ((32,0,false),false) 3 6 2 6 345000 128830 32079 55928 2364698 5150 120493790499397997373662 := by
  apply voucher (v:=6) road6x3r2p2q6m0a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x3r2p2q6m0a1e0 : pageMix ((32,0,false),false) 3 6 345000 128830 2364698 4594 2808 22738550 [⟨3648,22854603⟩,⟨4768,23226688⟩,⟨7383,24496853⟩,⟨9997,26025094⟩,⟨13484,28288626⟩,⟨14595,28354296⟩,⟨16078,28681701⟩,⟨17560,29218619⟩,⟨19537,30178427⟩,⟨21019,31037335⟩,⟨22996,32324811⟩,⟨24972,33737931⟩,⟨27608,35772216⟩,⟨31066,38631541⟩,⟨33042,40338594⟩,⟨35678,42679689⟩,⟨40290,46910688⟩,⟨42925,49387168⟩,⟨46440,52742001⟩,⟨50145,56329056⟩,⟨55087,61176913⟩,⟨60028,66079517⟩,⟨66617,72682430⟩,⟨71558,77671384⟩,⟨78146,84361684⟩,⟨84734,91086408⟩,⟨93520,100095682⟩,⟨100725,107510840⟩,⟨103608,110516262⟩,⟨128830,136967423⟩]=true := by decide +kernel
theorem leaf6x3r2p2q6m0a1e0 : Voucher ((32,0,false),false) 3 6 2 6 345000 128830 32079 55928 2364698 4594 120495960310463614334853 := by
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

theorem road6x3r2p3q6m0a0e0 : pageMix ((32,0,false),false) 3 6 345000 135509 2380247 4809 2850 23071034 [⟨3702,23188945⟩,⟨4839,23566823⟩,⟨7491,24855084⟩,⟨10143,26405550⟩,⟨13681,28702193⟩,⟨14854,28775260⟩,⟨16420,29133538⟩,⟨17986,29718180⟩,⟨20074,30757931⟩,⟨21639,31684936⟩,⟨23727,33070732⟩,⟨25814,34587871⟩,⟨28598,36766629⟩,⟨32251,39822343⟩,⟨34338,41643219⟩,⟨37122,44137495⟩,⟨41993,48638977⟩,⟨44777,51271808⟩,⟨48489,54834087⟩,⟨52402,58640542⟩,⟨57621,63780945⟩,⟨62840,68977236⟩,⟨69799,75971088⟩,⟨75017,81252662⟩,⟨81976,88334667⟩,⟨88935,95450911⟩,⟨98214,104980214⟩,⟨105824,112822319⟩,⟨108869,116002674⟩,⟨135509,143941834⟩]=true := by decide +kernel
theorem leaf6x3r2p3q6m0a0e0 : Voucher ((32,0,false),false) 3 6 3 6 345000 135509 33742 58437 2380247 4809 142362293100924303548649 := by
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

theorem road6x4r2p2q6m0a0e0 : pageMix ((32,0,false),false) 4 6 345000 127084 2434320 4916 2841 22995372 [⟨3690,23112906⟩,⟨4823,23489381⟩,⟨7467,24773543⟩,⟨10110,26318536⟩,⟨13636,28607106⟩,⟨14729,28669271⟩,⟨16187,28983164⟩,⟨17645,29500310⟩,⟨19589,30427320⟩,⟨21047,31259344⟩,⟨22991,32508357⟩,⟨24935,33882445⟩,⟨27527,35862866⟩,⟨30929,38652660⟩,⟨35465,42607795⟩,⟨40001,46747167⟩,⟨42593,49172343⟩,⟨46049,52457871⟩,⟨52427,58639889⟩,⟨56072,62225228⟩,⟨60932,67050322⟩,⟨69437,75586727⟩,⟨74297,80504482⟩,⟨80778,87096421⟩,⟨85638,92060213⟩,⟨92118,98700733⟩,⟨98598,105361954⟩,⟨107238,114269277⟩,⟨110073,117213219⟩,⟨127084,135053781⟩]=true := by decide +kernel
theorem leaf6x4r2p2q6m0a0e0 : Voucher ((32,0,false),false) 4 6 2 6 345000 127084 31644 56085 2434320 4916 120730410016705151708746 := by
  apply voucher (v:=6) road6x4r2p2q6m0a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x4r2p2q6m0a1e0 : pageMix ((32,0,false),false) 4 6 345000 127084 2434320 4385 2841 22995372 [⟨3690,23112906⟩,⟨4823,23489381⟩,⟨5956,23992667⟩,⟨7467,24773543⟩,⟨10110,26318536⟩,⟨13636,28607106⟩,⟨14729,28669271⟩,⟨16187,28983164⟩,⟨17645,29500310⟩,⟨19589,30427320⟩,⟨21047,31259344⟩,⟨22991,32508357⟩,⟨24935,33882445⟩,⟨27527,35862866⟩,⟨30929,38652660⟩,⟨32873,40320199⟩,⟨35465,42607795⟩,⟨40001,46747167⟩,⟨42593,49172343⟩,⟨46049,52457871⟩,⟨49694,55974746⟩,⟨54554,60728176⟩,⟨59414,65538395⟩,⟨65894,72018487⟩,⟨70754,76916918⟩,⟨77234,83487440⟩,⟨83714,90093251⟩,⟨92354,98942996⟩,⟨97315,104050093⟩,⟨127084,135267902⟩]=true := by decide +kernel
theorem leaf6x4r2p2q6m0a1e0 : Voucher ((32,0,false),false) 4 6 2 6 345000 127084 31644 56085 2434320 4385 120737316955877927679775 := by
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

theorem road6x4r2p3q6m0a0e0 : pageMix ((32,0,false),false) 4 6 345000 134674 2469131 5101 2900 23471182 [⟨3767,23591304⟩,⟨4923,23975493⟩,⟨7622,25286426⟩,⟨10320,26863626⟩,⟨13918,29198963⟩,⟨15081,29268891⟩,⟨16633,29615837⟩,⟨18184,30183628⟩,⟨20254,31197484⟩,⟨21805,32103246⟩,⟨23875,33460265⟩,⟨25944,34948446⟩,⟨28704,37088990⟩,⟨32325,40095437⟩,⟨34394,41889156⟩,⟨37153,44347165⟩,⟨41981,48787943⟩,⟨44740,51386742⟩,⟨48419,54904988⟩,⟨55208,61517629⟩,⟨59087,65348755⟩,⟨64261,70503898⟩,⟨73314,79616884⟩,⟨78487,84864081⟩,⟨85385,91894956⟩,⟨90557,97187160⟩,⟨97455,104267558⟩,⟨106652,113739147⟩,⟨113550,120866911⟩,⟨134674,143021438⟩]=true := by decide +kernel
theorem leaf6x4r2p3q6m0a0e0 : Voucher ((32,0,false),false) 4 6 3 6 345000 134674 33534 57775 2469131 5101 144999142616976808994199 := by
  apply voucher (v:=6) road6x4r2p3q6m0a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x4r2p3q6m0a1e0 : pageMix ((32,0,false),false) 4 6 345000 134674 2469131 4550 2900 23471182 [⟨3767,23591304⟩,⟨4923,23975493⟩,⟨7622,25286426⟩,⟨10320,26863626⟩,⟨13918,29198963⟩,⟨15081,29268891⟩,⟨16633,29615837⟩,⟨18184,30183628⟩,⟨20254,31197484⟩,⟨21805,32103246⟩,⟨23875,33460265⟩,⟨25944,34948446⟩,⟨28704,37088990⟩,⟨32325,40095437⟩,⟨34394,41889156⟩,⟨37153,44347165⟩,⟨41981,48787943⟩,⟨44740,51386742⟩,⟨48419,54904988⟩,⟨52298,58666905⟩,⟨57471,63748768⟩,⟨62644,68887926⟩,⟨69542,75807686⟩,⟨74714,81034502⟩,⟨81612,88044963⟩,⟨88509,95089693⟩,⟨97707,104526639⟩,⟨100724,107632890⟩,⟨102988,110006913⟩,⟨134674,143236108⟩]=true := by decide +kernel
theorem leaf6x4r2p3q6m0a1e0 : Voucher ((32,0,false),false) 4 6 3 6 345000 134674 33534 57775 2469131 4550 145020111466164423519583 := by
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

theorem road6x5r2p2q6m0a0e0 : pageMix ((32,0,false),false) 5 6 345000 127995 2399509 4951 2977 24100997 [⟨3867,24224038⟩,⟨5054,24618260⟩,⟨7825,25963677⟩,⟨10595,27582545⟩,⟨14290,29980374⟩,⟨15385,30039494⟩,⟨16847,30341453⟩,⟨18308,30841993⟩,⟨20257,31744478⟩,⟨21718,32557310⟩,⟨23666,33781372⟩,⟨25614,35131945⟩,⟨28213,37085069⟩,⟨31622,39842331⟩,⟨36169,43763392⟩,⟨40715,47875358⟩,⟨43313,50287916⟩,⟨46777,53559257⟩,⟨53170,59721787⟩,⟨56823,63298468⟩,⟨61694,68115079⟩,⟨70218,76642329⟩,⟨75089,81557662⟩,⟨81584,88148050⟩,⟨86454,93111635⟩,⟨92949,99755192⟩,⟨99444,106420992⟩,⟨108104,115336372⟩,⟨110945,118288084⟩,⟨127995,136168837⟩]=true := by decide +kernel
theorem leaf6x5r2p2q6m0a0e0 : Voucher ((32,0,false),false) 5 6 2 6 345000 127995 31871 56901 2399509 4951 128045847862238283246872 := by
  apply voucher (v:=6) road6x5r2p2q6m0a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x5r2p2q6m0a1e0 : pageMix ((32,0,false),false) 5 6 345000 127995 2399509 4416 2977 24100997 [⟨3867,24224038⟩,⟨5054,24618260⟩,⟨6241,25145324⟩,⟨7825,25963677⟩,⟨10595,27582545⟩,⟨14290,29980374⟩,⟨15385,30039494⟩,⟨16847,30341453⟩,⟨18308,30841993⟩,⟨20257,31744478⟩,⟨21718,32557310⟩,⟨23666,33781372⟩,⟨25614,35131945⟩,⟨28213,37085069⟩,⟨31622,39842331⟩,⟨33570,41493614⟩,⟨36169,43763392⟩,⟨40715,47875358⟩,⟨43313,50287916⟩,⟨46777,53559257⟩,⟨50430,57063528⟩,⟨55301,61804133⟩,⟨60172,66604939⟩,⟨66667,73077016⟩,⟨71537,77970706⟩,⟨78032,84539265⟩,⟨84527,91145598⟩,⟨93187,99999086⟩,⟨98159,105116624⟩,⟨127995,136402936⟩]=true := by decide +kernel
theorem leaf6x5r2p2q6m0a1e0 : Voucher ((32,0,false),false) 5 6 2 6 345000 127995 31871 56901 2399509 4416 128054971775162842099056 := by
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

theorem road6x5r2p3q6m0a0e0 : pageMix ((32,0,false),false) 5 6 345000 133232 2399509 5064 3007 24333099 [⟨3905,24457513⟩,⟨5104,24855881⟩,⟨7901,26214096⟩,⟨10698,27848820⟩,⟨14428,30269429⟩,⟨15572,30333855⟩,⟨17099,30659295⟩,⟨18626,31196455⟩,⟨20662,32160640⟩,⟨22188,33026278⟩,⟨24224,34327586⟩,⟨26260,35760237⟩,⟨28975,37826687⟩,⟨32537,40738412⟩,⟨34573,42480112⟩,⟨37288,44870493⟩,⟨42038,49196403⟩,⟨44752,51731372⟩,⟨48372,55167616⟩,⟨55051,61633308⟩,⟨58868,65383917⟩,⟨63958,70432773⟩,⟨72864,79365005⟩,⟨77953,84511291⟩,⟨84740,91410754⟩,⟨89829,96605989⟩,⟨96615,103557194⟩,⟨105663,112859005⟩,⟨112449,119858834⟩,⟨133232,141654814⟩]=true := by decide +kernel
theorem leaf6x5r2p3q6m0a0e0 : Voucher ((32,0,false),false) 5 6 3 6 345000 133232 33175 56549 2399509 5064 146216894074990360952737 := by
  apply voucher (v:=6) road6x5r2p3q6m0a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x5r2p3q6m0a1e0 : pageMix ((32,0,false),false) 5 6 345000 133232 2399509 4517 3007 24333099 [⟨3905,24457513⟩,⟨5104,24855881⟩,⟨7901,26214096⟩,⟨10698,27848820⟩,⟨14428,30269429⟩,⟨15572,30333855⟩,⟨17099,30659295⟩,⟨18626,31196455⟩,⟨20662,32160640⟩,⟨22188,33026278⟩,⟨24224,34327586⟩,⟨26260,35760237⟩,⟨28975,37826687⟩,⟨32537,40738412⟩,⟨34573,42480112⟩,⟨37288,44870493⟩,⟨42038,49196403⟩,⟨44752,51731372⟩,⟨48372,55167616⟩,⟨52188,58844649⟩,⟨57278,63817436⟩,⟨62367,68849503⟩,⟨69153,75630159⟩,⟨74242,80755903⟩,⟨81028,87632655⟩,⟨87814,94546933⟩,⟨96863,103811677⟩,⟨99831,106862290⟩,⟨102058,109197334⟩,⟨133232,141887716⟩]=true := by decide +kernel
theorem leaf6x5r2p3q6m0a1e0 : Voucher ((32,0,false),false) 5 6 3 6 345000 133232 33175 56549 2399509 4517 146239168042231974424653 := by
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

theorem road6x6r2p2q6m0a0e0 : pageMix ((32,0,false),false) 6 6 345000 128830 2503942 4819 2988 24181840 [⟨3881,24305526⟩,⟨5072,24701173⟩,⟨7852,26050907⟩,⟨10631,27674886⟩,⟨14338,30080288⟩,⟨15441,30139838⟩,⟨16912,30444693⟩,⟨18383,30949988⟩,⟨20346,31861031⟩,⟨21817,32681066⟩,⟨23779,33916105⟩,⟨25741,35278509⟩,⟨28357,37247036⟩,⟨31790,40026791⟩,⟨33752,41691547⟩,⟨36368,43978129⟩,⟨40946,48122030⟩,⟨43562,50552809⟩,⟨47050,53848622⟩,⟨53487,60056399⟩,⟨57165,63658939⟩,⟨62070,68510797⟩,⟨70653,77099448⟩,⟨75558,82050238⟩,⟨82098,88687629⟩,⟨88637,95357057⟩,⟨97357,104290842⟩,⟨105532,112698414⟩,⟨108802,116106788⟩,⟨128830,137110170⟩]=true := by decide +kernel
theorem leaf6x6r2p2q6m0a0e0 : Voucher ((32,0,false),false) 6 6 2 6 345000 128830 32079 57644 2503942 4819 134000283218542095429430 := by
  apply voucher (v:=6) road6x6r2p2q6m0a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x6r2p2q6m0a1e0 : pageMix ((32,0,false),false) 6 6 345000 128830 2503942 4299 2988 24181840 [⟨3881,24305526⟩,⟨5072,24701173⟩,⟨6263,25230021⟩,⟨7852,26050907⟩,⟨10631,27674886⟩,⟨14338,30080288⟩,⟨15441,30139838⟩,⟨16912,30444693⟩,⟨18383,30949988⟩,⟨20346,31861031⟩,⟨21817,32681066⟩,⟨23779,33916105⟩,⟨25741,35278509⟩,⟨28357,37247036⟩,⟨31790,40026791⟩,⟨33752,41691547⟩,⟨36368,43978129⟩,⟨40946,48122030⟩,⟨43562,50552809⟩,⟨47050,53848622⟩,⟨50728,57378565⟩,⟨55633,62154228⟩,⟨60537,66989259⟩,⟨67077,73508108⟩,⟨71981,78437213⟩,⟨78521,85052735⟩,⟨85061,91706094⟩,⟨93781,100622350⟩,⟨98788,105850372⟩,⟨128830,137352041⟩]=true := by decide +kernel
theorem leaf6x6r2p2q6m0a1e0 : Voucher ((32,0,false),false) 6 6 2 6 345000 128830 32079 57644 2503942 4299 134019473675240487548854 := by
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

theorem road6x6r2p3q6m0a0e0 : pageMix ((32,0,false),false) 6 6 345000 134257 2518045 4932 3027 24499541 [⟨3932,24624854⟩,⟨5139,25025846⟩,⟨7955,26393097⟩,⟨10771,28038720⟩,⟨14526,30475290⟩,⟨15679,30540404⟩,⟨17218,30868649⟩,⟨18756,31409979⟩,⟨20808,32382181⟩,⟨22346,33255001⟩,⟨24398,34567054⟩,⟨26450,36011482⟩,⟨29186,38094573⟩,⟨32776,41029977⟩,⟨34827,42784916⟩,⟨37563,45194277⟩,⟨42350,49554649⟩,⟨45086,52110562⟩,⟨48734,55573870⟩,⟨55466,62091646⟩,⟨59312,65871134⟩,⟨64442,70960119⟩,⟨68288,74804367⟩,⟨73418,79963228⟩,⟨78547,85150291⟩,⟨85386,92102997⟩,⟨94362,101277131⟩,⟨106330,113572998⟩,⟨110319,117703581⟩,⟨134257,142807733⟩]=true := by decide +kernel
theorem leaf6x6r2p3q6m0a0e0 : Voucher ((32,0,false),false) 6 6 3 6 345000 134257 33430 57419 2518045 4932 154051881100977939095180 := by
  apply voucher (v:=6) road6x6r2p3q6m0a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x6r2p3q6m0a1e0 : pageMix ((32,0,false),false) 6 6 345000 134257 2518045 4400 3027 24499541 [⟨3932,24624854⟩,⟨5139,25025846⟩,⟨6345,25561367⟩,⟨7955,26393097⟩,⟨10771,28038720⟩,⟨14526,30475290⟩,⟨15679,30540404⟩,⟨17218,30868649⟩,⟨18756,31409979⟩,⟨20808,32382181⟩,⟨22346,33255001⟩,⟨24398,34567054⟩,⟨26450,36011482⟩,⟨29186,38094573⟩,⟨32776,41029977⟩,⟨34827,42784916⟩,⟨37563,45194277⟩,⟨42350,49554649⟩,⟨45086,52110562⟩,⟨48734,55573870⟩,⟨52580,59280268⟩,⟨57710,64292676⟩,⟨62839,69364771⟩,⟨69678,76198931⟩,⟨74807,81365321⟩,⟨81646,88296198⟩,⟨90764,97593946⟩,⟨96626,103598224⟩,⟨97604,104615706⟩,⟨134257,143049927⟩]=true := by decide +kernel
theorem leaf6x6r2p3q6m0a1e0 : Voucher ((32,0,false),false) 6 6 3 6 345000 134257 33430 57419 2518045 4400 154083475950560680996621 := by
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

theorem road6x7r2p2q6m0a0e0 : pageMix ((32,0,false),false) 7 6 345000 129437 2751331 4395 2705 21891598 [⟨3513,22003490⟩,⟨4592,22361950⟩,⟨7108,23583590⟩,⟨9624,25053927⟩,⟨12980,27231643⟩,⟨14102,27302270⟩,⟨15599,27647035⟩,⟨17095,28208516⟩,⟨19091,29206840⟩,⟨20587,30096348⟩,⟨22583,31425488⟩,⟨24578,32879928⟩,⟨27239,34967568⟩,⟨30731,37894598⟩,⟨32726,39638275⟩,⟨35387,42026082⟩,⟨40043,46334535⟩,⟨42704,48853861⟩,⟨46253,52263083⟩,⟨49994,55905366⟩,⟨54983,60822881⟩,⟨59972,65793311⟩,⟨66624,72482179⟩,⟨71612,77533238⟩,⟨78264,84305462⟩,⟨84916,91110044⟩,⟨93786,100221891⟩,⟨97423,103970488⟩,⟨98879,105497315⟩,⟨129437,137544618⟩]=true := by decide +kernel
theorem leaf6x7r2p2q6m0a0e0 : Voucher ((32,0,false),false) 7 6 2 6 345000 129437 28994 57985 2751331 4395 134051830123476637049249 := by
  apply voucher (v:=6) road6x7r2p2q6m0a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x7r2p2q6m0a1e0 : pageMix ((32,0,false),false) 7 6 345000 129437 2751331 3920 2705 21891598 [⟨3513,22003490⟩,⟨4592,22361950⟩,⟨7108,23583590⟩,⟨9624,25053927⟩,⟨12980,27231643⟩,⟨14102,27302270⟩,⟨15599,27647035⟩,⟨17095,28208516⟩,⟨19091,29206840⟩,⟨20587,30096348⟩,⟨22583,31425488⟩,⟨24578,32879928⟩,⟨27239,34967568⟩,⟨30731,37894598⟩,⟨32726,39638275⟩,⟨35387,42026082⟩,⟨40043,46334535⟩,⟨42704,48853861⟩,⟨46253,52263083⟩,⟨49058,54989996⟩,⟨52800,58663757⟩,⟨56541,62370063⟩,⟨61531,67355310⟩,⟨65272,71117888⟩,⟨70261,76162603⟩,⟨75250,81232462⟩,⟨81903,88024430⟩,⟨85783,91998919⟩,⟨88693,95036157⟩,⟨129437,137761633⟩]=true := by decide +kernel
theorem leaf6x7r2p2q6m0a1e0 : Voucher ((32,0,false),false) 7 6 2 6 345000 129437 28994 57985 2751331 3920 134091477584085177388129 := by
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

theorem road6x7r2p3q6m0a0e0 : pageMix ((32,0,false),false) 7 6 345000 133650 2751331 4757 2726 22071778 [⟨3541,22184366⟩,⟨4628,22545288⟩,⟨7166,23777442⟩,⟨9703,25260043⟩,⟨13087,27455947⟩,⟨14248,27531384⟩,⟨15798,27896776⟩,⟨17347,28489633⟩,⟨19413,29540067⟩,⟨20962,30474115⟩,⟨23028,31866719⟩,⟨25094,33388783⟩,⟨27849,35569544⟩,⟨31464,38622017⟩,⟨33530,40439094⟩,⟨36285,42924959⟩,⟨41105,47405810⟩,⟨43859,50023370⟩,⟨47533,53564759⟩,⟨50437,56396441⟩,⟨54311,60209970⟩,⟨58184,64056064⟩,⟨63350,69227667⟩,⟨67223,73129961⟩,⟨72388,78360883⟩,⟨77553,83616847⟩,⟨84440,90656115⟩,⟨93478,99935486⟩,⟨105530,112363200⟩,⟨133650,141854726⟩]=true := by decide +kernel
theorem leaf6x7r2p3q6m0a0e0 : Voucher ((32,0,false),false) 7 6 3 6 345000 133650 33279 56341 2751331 4757 152721350410401060546018 := by
  apply voucher (v:=6) road6x7r2p3q6m0a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x7r2p3q6m0a1e0 : pageMix ((32,0,false),false) 7 6 345000 133650 2751331 4244 2726 22071778 [⟨3541,22184366⟩,⟨4628,22545288⟩,⟨7166,23777442⟩,⟨9703,25260043⟩,⟨13087,27455947⟩,⟨14248,27531384⟩,⟨15798,27896776⟩,⟨17347,28489633⟩,⟨19413,29540067⟩,⟨20962,30474115⟩,⟨23028,31866719⟩,⟨25094,33388783⟩,⟨27849,35569544⟩,⟨31464,38622017⟩,⟨33530,40439094⟩,⟨36285,42924959⟩,⟨41105,47405810⟩,⟨43859,50023370⟩,⟨47533,53564759⟩,⟨54311,60209970⟩,⟨58184,64056064⟩,⟨63350,69227667⟩,⟨67223,73129961⟩,⟨72388,78360883⟩,⟨77553,83616847⟩,⟨84440,90656115⟩,⟨92474,98902722⟩,⟨94195,100680913⟩,⟨98500,105195104⟩,⟨133650,142057533⟩]=true := by decide +kernel
theorem leaf6x7r2p3q6m0a1e0 : Voucher ((32,0,false),false) 7 6 3 6 345000 133650 33279 56341 2751331 4244 152758571227900818503422 := by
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

theorem road6x8r2p2q6m4a0e0 : pageMix ((10,2,true),true) 8 6 345000 130462 4781700 4209 2042 16532899 [⟨3467,16887878⟩,⟨5368,17810985⟩,⟨7268,18921478⟩,⟨9803,20566625⟩,⟨10578,20610213⟩,⟨11612,20829933⟩,⟨12645,21192342⟩,⟨14024,21843883⟩,⟨15057,22428708⟩,⟨16436,23308586⟩,⟨17814,24276787⟩,⟨19652,25673922⟩,⟨21590,27246382⟩,⟨24174,29459387⟩,⟨26758,31769689⟩,⟨30205,34959381⟩,⟨32789,37409851⟩,⟨36235,40736023⟩,⟨39681,44112730⟩,⟨44277,48674394⟩,⟨48153,52560176⟩,⟨53322,57783183⟩,⟨58491,63041567⟩,⟨65383,70093209⟩,⟨70551,75403818⟩,⟨77443,82509038⟩,⟨84335,89634655⟩,⟨93525,99160085⟩,⟨98801,104690887⟩,⟨130462,137900363⟩]=true := by decide +kernel
theorem leaf6x8r2p2q6m4a0e0 : Voucher ((10,2,true),true) 8 6 2 6 345000 130462 28180 56357 4781700 4209 130006740987342387508927 := by
  apply voucher (v:=6) road6x8r2p2q6m4a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x8r2p2q6m4a0e1 : pageMix ((10,2,false),true) 8 6 345000 130462 4781700 4209 2042 16532899 [⟨3467,16887878⟩,⟨5368,17810985⟩,⟨7268,18921478⟩,⟨9803,20566625⟩,⟨10578,20610213⟩,⟨11612,20829933⟩,⟨12645,21192342⟩,⟨14024,21843883⟩,⟨15057,22428708⟩,⟨16436,23308586⟩,⟨17814,24276787⟩,⟨19652,25673922⟩,⟨21590,27246382⟩,⟨24174,29459387⟩,⟨26758,31769689⟩,⟨30205,34959381⟩,⟨32789,37409851⟩,⟨36235,40736023⟩,⟨39681,44112730⟩,⟨44277,48674394⟩,⟨48153,52560176⟩,⟨53322,57783183⟩,⟨58491,63041567⟩,⟨65383,70093209⟩,⟨70551,75403818⟩,⟨77443,82509038⟩,⟨84335,89634655⟩,⟨93525,99160085⟩,⟨98801,104690887⟩,⟨130462,137900363⟩]=true := by decide +kernel
theorem leaf6x8r2p2q6m4a0e1 : Voucher ((10,2,false),true) 8 6 2 6 345000 130462 28180 56357 4781700 4209 130006740987342387508927 := by
  apply voucher (v:=6) road6x8r2p2q6m4a0e1
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x8r2p2q6m4a0e2 : pageMix ((10,2,false),false) 8 6 345000 130462 4781700 4209 3843 31110741 [⟨4992,31269390⟩,⟨6524,31777614⟩,⟨8056,32457135⟩,⟨10099,33511533⟩,⟨11631,34375551⟩,⟨13674,35598942⟩,⟨15717,36887664⟩,⟨18442,38690758⟩,⟨20020,38788738⟩,⟨20921,38951156⟩,⟨22124,39268455⟩,⟨23025,39571503⟩,⟨24228,40051512⟩,⟨25431,40606481⟩,⟨27035,41445677⟩,⟨29139,42689277⟩,⟨30342,43461282⟩,⟨31946,44548913⟩,⟨33148,45402293⟩,⟨34752,46585679⟩,⟨36355,47813024⟩,⟨38494,49510578⟩,⟨40598,51237354⟩,⟨43404,53613779⟩,⟨46210,56060028⟩,⟨49952,59410334⟩,⟨52758,61976803⟩,⟨56500,65458323⟩,⟨60241,68994633⟩,⟨65231,73781568⟩]=true := by decide +kernel
theorem leaf6x8r2p2q6m4a0e2 : Voucher ((10,2,false),false) 8 6 2 6 345000 130462 28180 56357 4781700 4209 130006740987342387508927 := by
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

theorem road6x8r2p3q6m3a0e0 : pageMix ((10,3,false),true) 8 6 345000 135509 3982473 4643 2369 19177335 [⟨3077,19275271⟩,⟨4022,19589142⟩,⟨6227,20659734⟩,⟨8431,21947746⟩,⟨11371,23855520⟩,⟨13231,24095393⟩,⟨14294,24434788⟩,⟨15713,25053481⟩,⟨18194,26465579⟩,⟨19612,27409896⟩,⟨21504,28783103⟩,⟨23498,30338492⟩,⟨26157,32541610⟩,⟨28815,34853450⟩,⟨32361,38060949⟩,⟨35019,40533998⟩,⟨38565,43901577⟩,⟨42111,47328998⟩,⟨46839,51968284⟩,⟨50827,55928119⟩,⟨56145,61258277⟩,⟨61462,66630637⟩,⟨68553,73845216⟩,⟨73870,79283188⟩,⟨80961,86564145⟩,⟨88052,93870546⟩,⟨97507,103642714⟩,⟨102935,109264954⟩,⟨107588,114140061⟩,⟨135509,143425788⟩]=true := by decide +kernel
theorem leaf6x8r2p3q6m3a0e0 : Voucher ((10,3,false),true) 8 6 3 6 345000 135509 33742 55889 3982473 4643 158496581618726522304931 := by
  apply voucher (v:=6) road6x8r2p3q6m3a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x8r2p3q6m3a0e1 : pageMix ((10,3,false),false) 8 6 345000 135509 3982473 4643 3545 28693965 [⟨4604,28840299⟩,⟨6018,29309559⟩,⟨7431,29936535⟩,⟨9316,30909707⟩,⟨10729,31706844⟩,⟨12613,32835308⟩,⟨14497,34023988⟩,⟨17011,35687784⟩,⟨17744,35703120⟩,⟨18722,35817068⟩,⟨19700,36022476⟩,⟨21005,36416888⟩,⟨21983,36789248⟩,⟨23287,37372249⟩,⟨24591,38039649⟩,⟨26331,39039820⟩,⟨28613,40505893⟩,⟨29917,41408173⟩,⟨31656,42672063⟩,⟨34699,45020841⟩,⟨36438,46427307⟩,⟨38758,48362893⟩,⟨41040,50322491⟩,⟨44083,53006456⟩,⟨47126,55756878⟩,⟨51184,59507385⟩,⟨54227,62370073⟩,⟨58285,66241686⟩,⟨62343,70163921⟩,⟨67754,75456777⟩]=true := by decide +kernel
theorem leaf6x8r2p3q6m3a0e1 : Voucher ((10,3,false),false) 8 6 3 6 345000 135509 33742 55889 3982473 4643 158496581618726522304931 := by
  apply voucher (v:=5) road6x8r2p3q6m3a0e1
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x8r2p3q6m3a1e0 : pageMix ((10,3,false),true) 8 6 345000 135509 3982473 4142 2369 19177335 [⟨3077,19275271⟩,⟨4022,19589142⟩,⟨6227,20659734⟩,⟨8431,21947746⟩,⟨11371,23855520⟩,⟨12168,23893338⟩,⟨13231,24095393⟩,⟨14294,24434788⟩,⟨15713,25053481⟩,⟨16776,25614703⟩,⟨18194,26465579⟩,⟨19612,27409896⟩,⟨21504,28783103⟩,⟨23498,30338492⟩,⟨26157,32541610⟩,⟨28815,34853450⟩,⟨32361,38060949⟩,⟨35019,40533998⟩,⟨38565,43901577⟩,⟨42111,47328998⟩,⟨46839,51968284⟩,⟨53818,58919879⟩,⟨57806,62932495⟩,⟨63125,68318082⟩,⟨67113,72376275⟩,⟨72431,77809417⟩,⟨77749,83262528⟩,⟨84840,90558233⟩,⟨92078,98030410⟩,⟨135509,143581786⟩]=true := by decide +kernel
theorem leaf6x8r2p3q6m3a1e0 : Voucher ((10,3,false),true) 8 6 3 6 345000 135509 33742 55889 3982473 4142 158528981718905310635991 := by
  apply voucher (v:=6) road6x8r2p3q6m3a1e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x8r2p3q6m3a1e1 : pageMix ((10,3,false),false) 8 6 345000 135509 3982473 4142 3545 28693965 [⟨4604,28840299⟩,⟨6018,29309559⟩,⟨7431,29936535⟩,⟨9316,30909707⟩,⟨10729,31706844⟩,⟨12613,32835308⟩,⟨14497,34023988⟩,⟨17011,35687784⟩,⟨17744,35703120⟩,⟨18722,35817068⟩,⟨19700,36022476⟩,⟨21005,36416888⟩,⟨21983,36789248⟩,⟨23287,37372249⟩,⟨24591,38039649⟩,⟨26331,39039820⟩,⟨28613,40505893⟩,⟨29917,41408173⟩,⟨31656,42672063⟩,⟨34699,45020841⟩,⟨36438,46427307⟩,⟨38758,48362893⟩,⟨41040,50322491⟩,⟨44083,53006456⟩,⟨47126,55756878⟩,⟨51184,59507385⟩,⟨54227,62370073⟩,⟨58285,66241686⟩,⟨62343,70163921⟩,⟨67754,75456777⟩]=true := by decide +kernel
theorem leaf6x8r2p3q6m3a1e1 : Voucher ((10,3,false),false) 8 6 3 6 345000 135509 33742 55889 3982473 4142 158528981718905310635991 := by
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

theorem road6x9r2p2q6m4a0e0 : pageMix ((10,2,true),true) 9 6 345000 132207 4545484 4257 2143 17356208 [⟨2784,17444676⟩,⟨3639,17728556⟩,⟨5635,18697641⟩,⟨7630,19863573⟩,⟨10291,21590398⟩,⟨11074,21632244⟩,⟨12118,21846373⟩,⟨13162,22201882⟩,⟨14556,22844126⟩,⟨15600,23422456⟩,⟨16993,24294478⟩,⟨18385,25256413⟩,⟨20243,26648743⟩,⟨22201,28218310⟩,⟨24812,30431894⟩,⟨27423,32746786⟩,⟨30906,35947588⟩,⟨33517,38409408⟩,⟨36999,41753885⟩,⟨40481,45151808⟩,⟨45124,49744285⟩,⟨49040,53658857⟩,⟨54263,58923612⟩,⟨59486,64226155⟩,⟨66450,71339516⟩,⟨71672,76698064⟩,⟨78636,83868899⟩,⟨85599,91060626⟩,⟨94885,100678546⟩,⟨132207,139825119⟩]=true := by decide +kernel
theorem leaf6x9r2p2q6m4a0e0 : Voucher ((10,2,true),true) 9 6 2 6 345000 132207 28557 57111 4545484 4257 138773516414869527528988 := by
  apply voucher (v:=6) road6x9r2p2q6m4a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x9r2p2q6m4a0e1 : pageMix ((10,2,false),true) 9 6 345000 132207 4545484 4257 2143 17356208 [⟨2784,17444676⟩,⟨3639,17728556⟩,⟨5635,18697641⟩,⟨7630,19863573⟩,⟨10291,21590398⟩,⟨11074,21632244⟩,⟨12118,21846373⟩,⟨13162,22201882⟩,⟨14556,22844126⟩,⟨15600,23422456⟩,⟨16993,24294478⟩,⟨18385,25256413⟩,⟨20243,26648743⟩,⟨22201,28218310⟩,⟨24812,30431894⟩,⟨27423,32746786⟩,⟨30906,35947588⟩,⟨33517,38409408⟩,⟨36999,41753885⟩,⟨40481,45151808⟩,⟨45124,49744285⟩,⟨49040,53658857⟩,⟨54263,58923612⟩,⟨59486,64226155⟩,⟨66450,71339516⟩,⟨71672,76698064⟩,⟨78636,83868899⟩,⟨85599,91060626⟩,⟨94885,100678546⟩,⟨132207,139825119⟩]=true := by decide +kernel
theorem leaf6x9r2p2q6m4a0e1 : Voucher ((10,2,false),true) 9 6 2 6 345000 132207 28557 57111 4545484 4257 138773516414869527528988 := by
  apply voucher (v:=6) road6x9r2p2q6m4a0e1
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x9r2p2q6m4a0e2 : pageMix ((10,2,false),false) 9 6 345000 132207 4545484 4257 3963 32082110 [⟨5147,32245450⟩,⟨6727,32769341⟩,⟨8307,33469937⟩,⟨10414,34557102⟩,⟨11994,35448006⟩,⟨14101,36709491⟩,⟨16207,38037727⟩,⟨19017,39896770⟩,⟨20605,39992216⟩,⟨21512,40151916⟩,⟨22723,40464697⟩,⟨23630,40763975⟩,⟨24841,41238719⟩,⟨26051,41787913⟩,⟨27665,42619872⟩,⟨29782,43854632⟩,⟨30992,44621784⟩,⟨32606,45703986⟩,⟨33816,46554148⟩,⟨35430,47733430⟩,⟨37044,48958186⟩,⟨39196,50652115⟩,⟨41313,52376645⟩,⟨44137,54752289⟩,⟨46961,57199494⟩,⟨50727,60553453⟩,⟨53550,63123314⟩,⟨57316,66612372⟩,⟨61081,70158028⟩,⟨66103,74959796⟩]=true := by decide +kernel
theorem leaf6x9r2p2q6m4a0e2 : Voucher ((10,2,false),false) 9 6 2 6 345000 132207 28557 57111 4545484 4257 138773516414869527528988 := by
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

theorem road6x9r2p3q6m3a0e0 : pageMix ((10,3,false),true) 9 6 345000 135509 3849268 4639 2484 20107459 [⟨3226,20210060⟩,⟨4217,20539133⟩,⟨6528,21660979⟩,⟨8839,23011310⟩,⟨11922,25011660⟩,⟨12715,25046649⟩,⟨13774,25238242⟩,⟨14833,25562568⟩,⟨16245,26156518⟩,⟨18715,27521714⟩,⟨20127,28439263⟩,⟨22010,29777098⟩,⟨23995,31297335⟩,⟨26642,33456736⟩,⟨29289,35729227⟩,⟨32819,38887916⟩,⟨35466,41328392⟩,⟨38996,44654744⟩,⟨42525,48043244⟩,⟨47232,52636345⟩,⟨51202,56559892⟩,⟨56496,61844983⟩,⟨61790,67176312⟩,⟨68850,74339493⟩,⟨74144,79741326⟩,⟨81204,86975997⟩,⟨88263,94237127⟩,⟨97676,103952081⟩,⟨103080,109542611⟩,⟨135509,143554824⟩]=true := by decide +kernel
theorem leaf6x9r2p3q6m3a0e0 : Voucher ((10,3,false),true) 9 6 3 6 345000 135509 33269 56068 3849268 4639 163444568673296876690685 := by
  apply voucher (v:=6) road6x9r2p3q6m3a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x9r2p3q6m3a0e1 : pageMix ((10,3,false),false) 9 6 345000 135509 3849268 4639 3675 29741251 [⟨4773,29893113⟩,⟨6237,30378875⟩,⟨7701,31028248⟩,⟨9655,32036742⟩,⟨11119,32862438⟩,⟨13072,34031958⟩,⟨15025,35263927⟩,⟨17630,36987641⟩,⟨19320,37108575⟩,⟨20286,37302502⟩,⟨21575,37676794⟩,⟨22541,38031485⟩,⟨23829,38588547⟩,⟨25117,39228158⟩,⟨26836,40189722⟩,⟨29090,41603487⟩,⟨30378,42475666⟩,⟨32096,43699785⟩,⟨33384,44657154⟩,⟨35102,45979816⟩,⟨36820,47347914⟩,⟨39111,49232529⟩,⟨41365,51143586⟩,⟨44371,53764897⟩,⟨47377,56454602⟩,⟨51386,60127207⟩,⟨54392,62933099⟩,⟨58400,66730518⟩,⟨62408,70580732⟩,⟨67754,75782084⟩]=true := by decide +kernel
theorem leaf6x9r2p3q6m3a0e1 : Voucher ((10,3,false),false) 9 6 3 6 345000 135509 33269 56068 3849268 4639 163444568673296876690685 := by
  apply voucher (v:=5) road6x9r2p3q6m3a0e1
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x9r2p3q6m3a1e0 : pageMix ((10,3,false),true) 9 6 345000 135509 3849268 4138 2484 20107459 [⟨3226,20210060⟩,⟨4217,20539133⟩,⟨6528,21660979⟩,⟨8839,23011310⟩,⟨11922,25011660⟩,⟨12715,25046649⟩,⟨13774,25238242⟩,⟨14833,25562568⟩,⟨16245,26156518⟩,⟨18715,27521714⟩,⟨20127,28439263⟩,⟨22010,29777098⟩,⟨23995,31297335⟩,⟨26642,33456736⟩,⟨29289,35729227⟩,⟨32819,38887916⟩,⟨35466,41328392⟩,⟨38996,44654744⟩,⟨42525,48043244⟩,⟨47232,52636345⟩,⟨50209,55574911⟩,⟨54180,59526386⟩,⟨58151,63507282⟩,⟨63446,68851639⟩,⟨67416,72880400⟩,⟨72711,78276949⟩,⟨78005,83693995⟩,⟨85065,90944588⟩,⟨92271,98379606⟩,⟨135509,143726926⟩]=true := by decide +kernel
theorem leaf6x9r2p3q6m3a1e0 : Voucher ((10,3,false),true) 9 6 3 6 345000 135509 33269 56068 3849268 4138 163484830331763614121139 := by
  apply voucher (v:=6) road6x9r2p3q6m3a1e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x9r2p3q6m3a1e1 : pageMix ((10,3,false),false) 9 6 345000 135509 3849268 4138 3675 29741251 [⟨4773,29893113⟩,⟨6237,30378875⟩,⟨7701,31028248⟩,⟨9655,32036742⟩,⟨11119,32862438⟩,⟨13072,34031958⟩,⟨15025,35263927⟩,⟨17630,36987641⟩,⟨19320,37108575⟩,⟨20286,37302502⟩,⟨21575,37676794⟩,⟨22541,38031485⟩,⟨23829,38588547⟩,⟨25117,39228158⟩,⟨26836,40189722⟩,⟨29090,41603487⟩,⟨30378,42475666⟩,⟨32096,43699785⟩,⟨33384,44657154⟩,⟨35102,45979816⟩,⟨36820,47347914⟩,⟨39111,49232529⟩,⟨41365,51143586⟩,⟨44371,53764897⟩,⟨47377,56454602⟩,⟨51386,60127207⟩,⟨54392,62933099⟩,⟨58400,66730518⟩,⟨62408,70580732⟩,⟨67754,75782084⟩]=true := by decide +kernel
theorem leaf6x9r2p3q6m3a1e1 : Voucher ((10,3,false),false) 9 6 3 6 345000 135509 33269 56068 3849268 4138 163484830331763614121139 := by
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

theorem road6x10r2p2q6m4a0e0 : pageMix ((10,2,true),true) 10 6 345000 134205 4410997 4188 2261 18303698 [⟨2937,18397226⟩,⟨3839,18696856⟩,⟨5943,19718426⟩,⟨8047,20948003⟩,⟨10853,22768842⟩,⟨11645,22808611⟩,⟨12702,23017307⟩,⟨13758,23365493⟩,⟨15168,23997391⟩,⟨16224,24568434⟩,⟨17634,25432597⟩,⟨19043,26388482⟩,⟨20922,27774292⟩,⟨22903,29340843⟩,⟨25545,31555274⟩,⟨28187,33875480⟩,⟨31710,37087737⟩,⟨34352,39562457⟩,⟨37875,42927424⟩,⟨41398,46349156⟩,⟨46096,50977740⟩,⟨53031,57907895⟩,⟨56994,61905994⟩,⟨62279,67269457⟩,⟨71526,76718159⟩,⟨76810,82144689⟩,⟨83857,89404668⟩,⟨92077,97898757⟩,⟨98242,104350519⟩,⟨134205,142070790⟩]=true := by decide +kernel
theorem leaf6x10r2p2q6m4a0e0 : Voucher ((10,2,true),true) 10 6 2 6 345000 134205 28988 57974 4410997 4188 149014521868407185409980 := by
  apply voucher (v:=6) road6x10r2p2q6m4a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x10r2p2q6m4a0e1 : pageMix ((10,2,false),true) 10 6 345000 134205 4410997 4188 2261 18303698 [⟨2937,18397226⟩,⟨3839,18696856⟩,⟨5943,19718426⟩,⟨8047,20948003⟩,⟨10853,22768842⟩,⟨11645,22808611⟩,⟨12702,23017307⟩,⟨13758,23365493⟩,⟨15168,23997391⟩,⟨16224,24568434⟩,⟨17634,25432597⟩,⟨19043,26388482⟩,⟨20922,27774292⟩,⟨22903,29340843⟩,⟨25545,31555274⟩,⟨28187,33875480⟩,⟨31710,37087737⟩,⟨34352,39562457⟩,⟨37875,42927424⟩,⟨41398,46349156⟩,⟨46096,50977740⟩,⟨53031,57907895⟩,⟨56994,61905994⟩,⟨62279,67269457⟩,⟨71526,76718159⟩,⟨76810,82144689⟩,⟨83857,89404668⟩,⟨92077,97898757⟩,⟨98242,104350519⟩,⟨134205,142070790⟩]=true := by decide +kernel
theorem leaf6x10r2p2q6m4a0e1 : Voucher ((10,2,false),true) 10 6 2 6 345000 134205 28988 57974 4410997 4188 149014521868407185409980 := by
  apply voucher (v:=6) road6x10r2p2q6m4a0e1
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x10r2p2q6m4a0e2 : pageMix ((10,2,false),false) 10 6 345000 134205 4410997 4188 4121 33354066 [⟨5352,33524060⟩,⟨6995,34068871⟩,⟨8637,34796872⟩,⟨10827,35926652⟩,⟨12469,36852330⟩,⟨14659,38163248⟩,⟨16849,39544217⟩,⟨19770,41476399⟩,⟨21366,41568154⟩,⟨22278,41723541⟩,⟨23495,42028768⟩,⟨24407,42321706⟩,⟨25624,42787092⟩,⟨26840,43326516⟩,⟨28463,44145819⟩,⟨30592,45364658⟩,⟨31808,46122656⟩,⟨33431,47193927⟩,⟨36269,49205003⟩,⟨37891,50420386⟩,⟨40055,52104145⟩,⟨42183,53819451⟩,⟨45022,56185088⟩,⟨47860,58623561⟩,⟨51646,61969987⟩,⟨54484,64536196⟩,⟨58270,68022694⟩,⟨62055,71568120⟩,⟨64218,73616963⟩,⟨67102,76371067⟩]=true := by decide +kernel
theorem leaf6x10r2p2q6m4a0e2 : Voucher ((10,2,false),false) 10 6 2 6 345000 134205 28988 57974 4410997 4188 149014521868407185409980 := by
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

theorem road6x10r2p3q6m3a0e0 : pageMix ((10,3,false),true) 10 6 345000 137393 3659115 4335 2584 20912561 [⟨3356,21019456⟩,⟨4386,21361524⟩,⟨6790,22528465⟩,⟨9193,23932478⟩,⟨12399,26012508⟩,⟨13603,26099879⟩,⟨15210,26509681⟩,⟨16816,27165740⟩,⟨18958,28315578⟩,⟨20564,29329775⟩,⟨22706,30832269⟩,⟨24848,32465018⟩,⟨27704,34791868⟩,⟨31451,38031364⟩,⟨33593,39953382⟩,⟨36449,42576182⟩,⟨41447,47291095⟩,⟨44303,50039325⟩,⟨48111,53749771⟩,⟨55138,60700532⟩,⟨59154,64718121⟩,⟨64509,70113264⟩,⟨68524,74181266⟩,⟨73879,79631382⟩,⟨79234,85104203⟩,⟨86374,92429285⟩,⟨94703,101005686⟩,⟨96487,102853181⟩,⟨100950,107533526⟩,⟨137393,145754659⟩]=true := by decide +kernel
theorem leaf6x10r2p3q6m3a0e0 : Voucher ((10,3,false),true) 10 6 3 6 345000 137393 30776 61549 3659115 4335 171554759683032289398003 := by
  apply voucher (v:=6) road6x10r2p3q6m3a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x10r2p3q6m3a0e1 : pageMix ((10,3,false),false) 10 6 345000 137393 3659115 4335 3782 30604395 [⟨4912,30760745⟩,⟨6419,31260784⟩,⟨7925,31928729⟩,⟨9935,32965967⟩,⟨11441,33815207⟩,⟨13451,35018675⟩,⟨15461,36286437⟩,⟨18141,38059572⟩,⟨19846,38178626⟩,⟨20820,38370543⟩,⟨22120,38741769⟩,⟨23094,39093986⟩,⟨24394,39648453⟩,⟨25693,40285393⟩,⟨27426,41243686⟩,⟨29700,42655534⟩,⟨30999,43527121⟩,⟨32732,44751539⟩,⟨34031,45709582⟩,⟨35764,47034186⟩,⟨37496,48404291⟩,⟨39807,50293870⟩,⟨42081,52211358⟩,⟨45113,54842419⟩,⟨48145,57543616⟩,⟨52188,61233248⟩,⟨55219,64052923⟩,⟨59262,67871967⟩,⟨63305,71745474⟩,⟨68696,76978412⟩]=true := by decide +kernel
theorem leaf6x10r2p3q6m3a0e1 : Voucher ((10,3,false),false) 10 6 3 6 345000 137393 30776 61549 3659115 4335 171554759683032289398003 := by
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

theorem road6x11r2p2q6m4a0e0 : pageMix ((10,2,true),true) 11 6 345000 136482 4227027 4113 2360 19111694 [⟨3065,19208925⟩,⟨4007,19521564⟩,⟨6205,20588529⟩,⟨8402,21872338⟩,⟨11332,23773516⟩,⟨12136,23812249⟩,⟨13208,24018346⟩,⟨14280,24363897⟩,⟨15710,24992433⟩,⟨16782,25562376⟩,⟨18212,26425779⟩,⟨19641,27382580⟩,⟨21548,28773137⟩,⟨23558,30347257⟩,⟨26239,32576078⟩,⟨28919,34913630⟩,⟨32494,38154929⟩,⟨35174,40653358⟩,⟨38749,44054195⟩,⟨42323,47513599⟩,⟨47089,52195741⟩,⟨54125,59210775⟩,⟨58146,63259768⟩,⟨63508,68692565⟩,⟨72890,78266657⟩,⟨78251,83766338⟩,⟨85400,91124573⟩,⟨90612,96503186⟩,⟨92697,98679591⟩,⟨136482,144602350⟩]=true := by decide +kernel
theorem leaf6x11r2p2q6m4a0e0 : Voucher ((10,2,true),true) 11 6 2 6 345000 136482 29480 58957 4227027 4113 160645464135600943880601 := by
  apply voucher (v:=6) road6x11r2p2q6m4a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x11r2p2q6m4a0e1 : pageMix ((10,2,false),true) 11 6 345000 136482 4227027 4113 2360 19111694 [⟨3065,19208925⟩,⟨4007,19521564⟩,⟨6205,20588529⟩,⟨8402,21872338⟩,⟨11332,23773516⟩,⟨12136,23812249⟩,⟨13208,24018346⟩,⟨14280,24363897⟩,⟨15710,24992433⟩,⟨16782,25562376⟩,⟨18212,26425779⟩,⟨19641,27382580⟩,⟨21548,28773137⟩,⟨23558,30347257⟩,⟨26239,32576078⟩,⟨28919,34913630⟩,⟨32494,38154929⟩,⟨35174,40653358⟩,⟨38749,44054195⟩,⟨42323,47513599⟩,⟨47089,52195741⟩,⟨54125,59210775⟩,⟨58146,63259768⟩,⟨63508,68692565⟩,⟨72890,78266657⟩,⟨78251,83766338⟩,⟨85400,91124573⟩,⟨90612,96503186⟩,⟨92697,98679591⟩,⟨136482,144602350⟩]=true := by decide +kernel
theorem leaf6x11r2p2q6m4a0e1 : Voucher ((10,2,false),true) 11 6 2 6 345000 136482 29480 58957 4227027 4113 160645464135600943880601 := by
  apply voucher (v:=6) road6x11r2p2q6m4a0e1
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x11r2p2q6m4a0e2 : pageMix ((10,2,false),false) 11 6 345000 136482 4227027 4113 4254 34427580 [⟨5525,34603185⟩,⟨7220,35165181⟩,⟨8915,35916537⟩,⟨11175,37082220⟩,⟨12870,38037616⟩,⟨15130,39390225⟩,⟨17390,40815124⟩,⟨20405,42809219⟩,⟨22018,42899654⟩,⟨22940,43053501⟩,⟨24170,43356306⟩,⟨25091,43647123⟩,⟨26321,44110089⟩,⟨27551,44647859⟩,⟨29191,45464853⟩,⟨31342,46681730⟩,⟨32571,47439559⟩,⟨34211,48511198⟩,⟨37080,50526015⟩,⟨38719,51744232⟩,⟨40906,53433273⟩,⟨43057,55155398⟩,⟨45926,57531425⟩,⟨48795,59983039⟩,⟨52621,63348408⟩,⟨55489,65930508⟩,⟨59315,69440120⟩,⟨63140,73010582⟩,⟨65326,75074623⟩,⟨68241,77850078⟩]=true := by decide +kernel
theorem leaf6x11r2p2q6m4a0e2 : Voucher ((10,2,false),false) 11 6 2 6 345000 136482 29480 58957 4227027 4113 160645464135600943880601 := by
  apply voucher (v:=5) road6x11r2p2q6m4a0e2
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Aster71.Swell.Affine
end UnitAspen6x11r2p2q6m4

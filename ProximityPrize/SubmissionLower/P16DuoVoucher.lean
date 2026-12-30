import ProximityPrize.SubmissionLower.P16Slateord7_14
import ProximityPrize.SubmissionLower.P16AffineQuick
set_option Elab.async false
set_option linter.all false

section
set_option autoImplicit false

section UnitDuoVoucher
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
end

section
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000

section UnitAspen6x11r2p3q6m3
namespace Pine71.Swell.Affine

theorem road6x11r2p3q6m3a0e0 : pageMix ((10,3,false),true) 11 6 345000 138000 3555939 4216 2695 21592648 [⟨3501,21701913⟩,⟨4576,22051951⟩,⟨7084,23245476⟩,⟨9592,24681720⟩,⟨12936,26887265⟩,⟨14141,26948761⟩,⟨15748,27314336⟩,⟨17355,27921433⟩,⟨19498,29003266⟩,⟨21105,29966574⟩,⟨23248,31402186⟩,⟨25391,32969966⟩,⟨28249,35213962⟩,⟨31999,38350444⟩,⟨34142,40215373⟩,⟨37000,42764981⟩,⟨42000,47355832⟩,⟨44857,50035556⟩,⟨48668,53658576⟩,⟨51681,56554776⟩,⟨55699,60452154⟩,⟨59717,64382204⟩,⟨65075,69663221⟩,⟨69093,73647814⟩,⟨74451,78987246⟩,⟨79809,84350860⟩,⟨86953,91532200⟩,⟨93203,97837195⟩,⟨94245,98890079⟩,⟨138000,143932740⟩]=true := by decide +kernel
theorem leaf6x11r2p3q6m3a0e0 : Voucher ((10,3,false),true) 11 6 3 6 345000 138000 30912 61821 3555939 4216 176394680098192849595530 := by
  apply voucher (v:=6) road6x11r2p3q6m3a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x11r2p3q6m3a0e1 : pageMix ((10,3,false),false) 11 6 345000 138000 3555939 4216 3915 31358325 [⟨5085,31516890⟩,⟨6645,32024292⟩,⟨8205,32702565⟩,⟨10286,33755218⟩,⟨11846,34617425⟩,⟨13927,35838503⟩,⟨16007,37124019⟩,⟨18782,39038556⟩,⟨20475,39120223⟩,⟨21443,39285865⟩,⟨22734,39618065⟩,⟨23702,39939232⟩,⟨24993,40450023⟩,⟨26283,41041812⟩,⟨28005,41939016⟩,⟨30264,43269386⟩,⟨31554,44094042⟩,⟨33276,45256692⟩,⟨34566,46168169⟩,⟨36288,47431825⟩,⟨38009,48741627⟩,⟨40304,50550704⟩,⟨42562,52389863⟩,⟨45574,54919277⟩,⟨48586,57520692⟩,⟨52602,61079623⟩,⟨55613,63803315⟩,⟨59629,67496144⟩,⟨63645,71245556⟩,⟨69000,76315862⟩]=true := by decide +kernel
theorem leaf6x11r2p3q6m3a0e1 : Voucher ((10,3,false),false) 11 6 3 6 345000 138000 30912 61821 3555939 4216 176394680098192849595530 := by
  apply voucher (v:=5) road6x11r2p3q6m3a0e1
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Pine71.Swell.Affine
end UnitAspen6x11r2p3q6m3

section UnitAspen6x12r2p2q6m4
namespace Pine71.Swell.Affine

theorem road6x12r2p2q6m4a0e0 : pageMix ((10,2,true),true) 12 6 345000 136975 4227027 4004 2396 19201547 [⟨3112,19298441⟩,⟨4068,19609612⟩,⟨6299,20671380⟩,⟨8529,21948579⟩,⟨11504,23910996⟩,⟨12310,23934941⟩,⟨13385,24119408⟩,⟨14459,24442218⟩,⟨15893,25040315⟩,⟨16967,25586879⟩,⟨18401,26419954⟩,⟨19834,27346834⟩,⟨21746,28697897⟩,⟨23761,30230999⟩,⟨26449,32406583⟩,⟨29136,34692159⟩,⟨32720,37865426⟩,⟨35407,40314071⟩,⟨38990,43648315⟩,⟨42573,47043063⟩,⟨47352,51641179⟩,⟨54406,58532967⟩,⟨58437,62512031⟩,⟨63813,67852925⟩,⟨73219,77267166⟩,⟨78594,82676425⟩,⟨85761,89913950⟩,⟨88896,93087146⟩,⟨93077,97367822⟩,⟨136975,142574338⟩]=true := by decide +kernel
theorem leaf6x12r2p2q6m4a0e0 : Voucher ((10,2,true),true) 12 6 2 6 345000 136975 29587 59170 4227027 4004 163317842153122720188282 := by
  apply voucher (v:=6) road6x12r2p2q6m4a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x12r2p2q6m4a0e1 : pageMix ((10,2,false),true) 12 6 345000 136975 4227027 4004 2396 18993117 [⟨3112,19097084⟩,⟨4068,19414041⟩,⟨6299,20483654⟩,⟨8529,21766321⟩,⟨11504,23664448⟩,⟨12310,23689326⟩,⟨13385,23893940⟩,⟨14459,24233885⟩,⟨15893,24851236⟩,⟨16967,25410075⟩,⟨18401,26257281⟩,⟨19834,27196216⟩,⟨21746,28560852⟩,⟨23761,30105856⟩,⟨26449,32294444⟩,⟨29136,34590577⟩,⟨32720,37775179⟩,⟨35407,40230790⟩,⟨38990,43572805⟩,⟨42573,46973995⟩,⟨47352,51579166⟩,⟨54406,58479075⟩,⟨58437,62461890⟩,⟨63813,67807042⟩,⟨73219,77227216⟩,⟨78594,82639223⟩,⟨85761,89879873⟩,⟨88896,93054276⟩,⟨93077,97335018⟩,⟨136975,142541900⟩]=true := by decide +kernel
theorem leaf6x12r2p2q6m4a0e1 : Voucher ((10,2,false),true) 12 6 2 6 345000 136975 29587 59170 4227027 4004 163317842153122720188282 := by
  apply voucher (v:=6) road6x12r2p2q6m4a0e1
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x12r2p2q6m4a0e2 : pageMix ((10,2,false),false) 12 6 345000 136975 4227027 4004 4280 34285158 [⟨5559,34458278⟩,⟨7265,35012854⟩,⟨8970,35753832⟩,⟨11245,36904132⟩,⟨12950,37846116⟩,⟨15225,39180551⟩,⟨17499,40585515⟩,⟨20533,42678206⟩,⟨22150,42739270⟩,⟨23074,42875947⟩,⟨24307,43155758⟩,⟨25231,43429546⟩,⟨26464,43869468⟩,⟨27696,44383751⟩,⟨29340,45170010⟩,⟨31497,46347188⟩,⟨32729,47082218⟩,⟨34373,48123562⟩,⟨37249,50085743⟩,⟨38892,51274097⟩,⟨41084,52923256⟩,⟨43241,54607231⟩,⟨46117,56931939⟩,⟨48993,59332581⟩,⟨52828,62630164⟩,⟨55704,65162871⟩,⟨59539,68605486⟩,⟨63373,72109327⟩,⟨65564,74135301⟩,⟨68487,76861383⟩]=true := by decide +kernel
theorem leaf6x12r2p2q6m4a0e2 : Voucher ((10,2,false),false) 12 6 2 6 345000 136975 29587 59170 4227027 4004 163317842153122720188282 := by
  apply voucher (v:=5) road6x12r2p2q6m4a0e2
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Pine71.Swell.Affine
end UnitAspen6x12r2p2q6m4

section UnitAspen6x12r2p3q6m7
namespace Pine71.Swell.Affine

theorem road6x12r2p3q6m7a0e0 : pageMix ((10,3,false),true) 12 6 345000 138000 3849268 4101 2624 21016775 [⟨3408,21123226⟩,⟨4454,21463869⟩,⟨6895,22625545⟩,⟨9336,24023448⟩,⟨12591,26170395⟩,⟨13799,26235066⟩,⟨15411,26612129⟩,⟨17022,27234547⟩,⟨19172,28340161⟩,⟨20783,29321078⟩,⟨22932,30780122⟩,⟨25081,32370337⟩,⟨27947,34642381⟩,⟨31707,37812009⟩,⟨33856,39694618⟩,⟨36722,42266319⟩,⟨41736,46892361⟩,⟨44601,49590547⟩,⟨48422,53236018⟩,⟨51443,56148994⟩,⟨55472,60067840⟩,⟨59501,64018177⟩,⟨64874,69325060⟩,⟨68903,73327862⟩,⟨74276,78690868⟩,⟨79648,84076063⟩,⟨86812,91286261⟩,⟨90990,95503510⟩,⟨94124,98704570⟩,⟨138000,143885485⟩]=true := by decide +kernel
theorem leaf6x12r2p3q6m7a0e0 : Voucher ((10,3,false),true) 12 6 3 6 345000 138000 30912 61821 3849268 4101 179762424076416595437953 := by
  apply voucher (v:=6) road6x12r2p3q6m7a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x12r2p3q6m7a0e1 : pageMix ((10,3,false),false) 12 6 345000 138000 3849268 4101 4095 32798716 [⟨5318,32964374⟩,⟨6950,33494994⟩,⟨8582,34204400⟩,⟨10758,35304862⟩,⟨12390,36206677⟩,⟨14566,37483253⟩,⟨16742,38827868⟩,⟨19644,40829488⟩,⟨21309,40901671⟩,⟨22260,41054088⟩,⟨23529,41362620⟩,⟨24480,41662431⟩,⟨25749,42141613⟩,⟨27017,42699072⟩,⟨28709,43547295⟩,⟨30929,44810720⟩,⟨32197,45596593⟩,⟨33889,46706794⟩,⟨35157,47579316⟩,⟨36849,48790782⟩,⟨38540,50048861⟩,⟨40796,51790669⟩,⟨43016,53565155⟩,⟨45976,56009182⟩,⟨48936,58527397⟩,⟨52883,61978933⟩,⟨55843,64625032⟩,⟨59790,68216239⟩,⟨63737,71866839⟩,⟨69000,76809209⟩]=true := by decide +kernel
theorem leaf6x12r2p3q6m7a0e1 : Voucher ((10,3,false),false) 12 6 3 6 345000 138000 30912 61821 3849268 4101 179762424076416595437953 := by
  apply voucher (v:=5) road6x12r2p3q6m7a0e1
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Pine71.Swell.Affine
end UnitAspen6x12r2p3q6m7

section UnitAspen6x13r2p2q6m4
namespace Pine71.Swell.Affine

theorem road6x13r2p2q6m4a0e0 : pageMix ((10,2,true),true) 13 6 345000 137583 4134799 4105 2495 19993681 [⟨3241,20094701⟩,⟨4236,20418592⟩,⟨6559,21524061⟩,⟨8881,22853854⟩,⟨11978,24896826⟩,⟨12785,24918706⟩,⟨13861,25095833⟩,⟨14937,25408553⟩,⟨16372,25990301⟩,⟨18883,27340235⟩,⟨20317,28250214⟩,⟨22231,29580452⟩,⟨24248,31093420⟩,⟨26939,33245442⟩,⟨29629,35510675⟩,⟨33217,38661095⟩,⟨35907,41095319⟩,⟨39494,44413303⟩,⟨43081,47794591⟩,⟨47865,52377916⟩,⟨54927,59254022⟩,⟨58962,63225844⟩,⟨64343,68558740⟩,⟨68378,72579411⟩,⟨73759,77964451⟩,⟨79140,83370978⟩,⟨86315,90606467⟩,⟨90500,94838116⟩,⟨93639,98033986⟩,⟨137583,143286935⟩]=true := by decide +kernel
theorem leaf6x13r2p2q6m4a0e0 : Voucher ((10,2,true),true) 13 6 2 6 345000 137583 30419 60836 4134799 4105 172966540654798237992385 := by
  apply voucher (v:=6) road6x13r2p2q6m4a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x13r2p2q6m4a0e1 : pageMix ((10,2,false),true) 13 6 345000 137583 4134799 4105 2495 19752232 [⟨3241,19861446⟩,⟨4236,20192038⟩,⟨6559,21306609⟩,⟨8881,22642755⟩,⟨11978,24619378⟩,⟨12785,24633680⟩,⟨13861,24833404⟩,⟨14937,25165467⟩,⟨16372,25769043⟩,⟨18883,27149134⟩,⟨20317,28072955⟩,⟨22231,29418846⟩,⟨24248,30945591⟩,⟨26939,33112726⟩,⟨29629,35390272⟩,⟨33217,38553955⟩,⟨35907,40996352⟩,⟨39494,44323472⟩,⟨43081,47712351⟩,⟨47865,52304003⟩,⟨54927,59189717⟩,⟨58962,63165983⟩,⟨64343,68503929⟩,⟨68378,72527861⟩,⟨73759,77916688⟩,⟨79140,83326484⟩,⟨86315,90565693⟩,⟨90500,94799238⟩,⟨93639,97995396⟩,⟨137583,143248801⟩]=true := by decide +kernel
theorem leaf6x13r2p2q6m4a0e1 : Voucher ((10,2,false),true) 13 6 2 6 345000 137583 30419 60836 4134799 4105 172966540654798237992385 := by
  apply voucher (v:=6) road6x13r2p2q6m4a0e1
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x13r2p2q6m4a0e2 : pageMix ((10,2,false),false) 13 6 345000 137583 4134799 4105 4425 35436776 [⟨5746,35615733⟩,⟨7509,36188740⟩,⟨9272,36954803⟩,⟨11623,38143357⟩,⟨13385,39116682⟩,⟨15736,40495487⟩,⟨18087,41947831⟩,⟨21222,44109784⟩,⟨22826,44165658⟩,⟨23743,44295263⟩,⟨24966,44562134⟩,⟨25882,44824096⟩,⟨27105,45246463⟩,⟨28327,45741560⟩,⟨29958,46500651⟩,⟨32097,47639918⟩,⟨33319,48352962⟩,⟨34950,49364988⟩,⟨37803,51275896⟩,⟨39433,52435421⟩,⟨41608,54046994⟩,⟨43747,55693796⟩,⟨46600,57970990⟩,⟨49453,60325617⟩,⟨53257,63563813⟩,⟨56110,66053787⟩,⟨59914,69441077⟩,⟨63718,72892531⟩,⟨65892,74889536⟩,⟨68791,77576608⟩]=true := by decide +kernel
theorem leaf6x13r2p2q6m4a0e2 : Voucher ((10,2,false),false) 13 6 2 6 345000 137583 30419 60836 4134799 4105 172966540654798237992385 := by
  apply voucher (v:=5) road6x13r2p2q6m4a0e2
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x13r2p2q6m4a1e0 : pageMix ((10,2,true),true) 13 6 356500 142569 4272626 4709 2580 20684813 [⟨3351,20788828⟩,⟨4379,21123059⟩,⟨6779,22264479⟩,⟨9178,23637811⟩,⟨12378,25758034⟩,⟨14323,25959358⟩,⟨15435,26280555⟩,⟨16918,26879541⟩,⟨19513,28271593⟩,⟨20995,29210649⟩,⟨22973,30583812⟩,⟨25058,32146437⟩,⟨27838,34368151⟩,⟨30618,36707950⟩,⟨34325,39961533⟩,⟨37104,42475463⟩,⟨40811,45903513⟩,⟨44518,49397149⟩,⟨49461,54131958⟩,⟨53631,58177803⟩,⟨59191,63627246⟩,⟨64751,69124590⟩,⟨72165,76510316⟩,⟨77724,82079625⟩,⟨85138,89539289⟩,⟨92551,97026353⟩,⟨102437,107044625⟩,⟨104869,109513924⟩,⟨108113,112831027⟩,⟨142169,147903385⟩,⟨142569,148315338⟩]=true := by decide +kernel
theorem leaf6x13r2p2q6m4a1e0 : Voucher ((10,2,true),true) 13 6 2 6 356500 142569 31846 63689 4272626 4709 200251709931438964501187 := by
  apply voucher (v:=6) road6x13r2p2q6m4a1e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x13r2p2q6m4a1e1 : pageMix ((10,2,false),true) 13 6 356500 142569 4272626 4709 2580 20437310 [⟨3351,20549725⟩,⟨4379,20890823⟩,⟨6779,22041572⟩,⟨9178,23421412⟩,⟨12378,25462988⟩,⟨14323,25690030⟩,⟨15435,26031080⟩,⟨16918,26652469⟩,⟨19513,28075474⟩,⟨20995,29028737⟩,⟨22973,30417965⟩,⟨25058,31994734⟩,⟨27838,34231953⟩,⟨30618,36584389⟩,⟨34325,39851581⟩,⟨37104,42373897⟩,⟨40811,45811325⟩,⟨44518,49312752⟩,⟨49461,54056107⟩,⟨53631,58107919⟩,⟨59191,63563994⟩,⟨64751,69066819⟩,⟨72165,76458527⟩,⟨77724,82031566⟩,⟨85138,89495441⟩,⟨92551,96986037⟩,⟨102437,107008218⟩,⟨104869,109478366⟩,⟨108113,112795593⟩,⟨142169,147868208⟩,⟨142569,148280163⟩]=true := by decide +kernel
theorem leaf6x13r2p2q6m4a1e1 : Voucher ((10,2,false),true) 13 6 2 6 356500 142569 31846 63689 4272626 4709 200251709931438964501187 := by
  apply voucher (v:=6) road6x13r2p2q6m4a1e1
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x13r2p2q6m4a1e2 : pageMix ((10,2,false),false) 13 6 356500 142569 4272626 4709 4572 36656025 [⟨5938,36839760⟩,⟨7760,37430973⟩,⟨9581,38221556⟩,⟨12011,39449355⟩,⟨13832,40454850⟩,⟨16262,41879489⟩,⟨18691,43379545⟩,⟨21930,45628385⟩,⟨23588,45682810⟩,⟨24535,45814951⟩,⟨25799,46088671⟩,⟨26746,46358075⟩,⟨28010,46792871⟩,⟨29273,47303009⟩,⟨30958,48085333⟩,⟨33169,49260751⟩,⟨34432,49996606⟩,⟨36117,51040771⟩,⟨39065,53013181⟩,⟨40749,54210035⟩,⟨42996,55873628⟩,⟨45206,57573904⟩,⟨48154,59925505⟩,⟨51102,62357280⟩,⟨55033,65702123⟩,⟨57981,68274044⟩,⟨61912,71773281⟩,⟨65842,75338050⟩,⟨68088,77400666⟩,⟨71084,80176995⟩,⟨71284,80363268⟩]=true := by decide +kernel
theorem leaf6x13r2p2q6m4a1e2 : Voucher ((10,2,false),false) 13 6 2 6 356500 142569 31846 63689 4272626 4709 200251709931438964501187 := by
  apply voucher (v:=5) road6x13r2p2q6m4a1e2
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Pine71.Swell.Affine
end UnitAspen6x13r2p2q6m4

section UnitAspen6x13r2p3q6m7
namespace Pine71.Swell.Affine

theorem road6x13r2p3q6m7a0e0 : pageMix ((10,3,false),true) 13 6 345000 137583 3740732 4104 2727 21852553 [⟨3542,21962846⟩,⟨4630,22316917⟩,⟨7169,23524994⟩,⟨9707,24978301⟩,⟨13092,27210365⟩,⟨14291,27269945⟩,⟨15891,27628308⟩,⟨17490,28224818⟩,⟨19624,29290976⟩,⟨21223,30241104⟩,⟨23357,31659928⟩,⟨25490,33210376⟩,⟨28335,35432035⟩,⟨32067,38539576⟩,⟨34200,40388790⟩,⟨37045,42918368⟩,⟨42022,47475483⟩,⟨44866,50136815⟩,⟨48660,53736341⟩,⟨51659,56613932⟩,⟨55659,60487721⟩,⟨59658,64393774⟩,⟨64992,69644832⟩,⟨68991,73606429⟩,⟨74325,78917031⟩,⟨79658,84251305⟩,⟨86769,91394478⟩,⟨90917,95574380⟩,⟨94028,98749417⟩,⟨137583,143597809⟩]=true := by decide +kernel
theorem leaf6x13r2p3q6m7a0e0 : Voucher ((10,3,false),true) 13 6 3 6 345000 137583 30819 61634 3740732 4104 183678848785923648698678 := by
  apply voucher (v:=6) road6x13r2p3q6m7a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x13r2p3q6m7a0e1 : pageMix ((10,3,false),false) 13 6 345000 137583 3740732 4104 4208 33698697 [⟨5465,33869120⟩,⟨7142,34414442⟩,⟨8818,35142918⟩,⟨11054,36273581⟩,⟨12730,37199584⟩,⟨14966,38511186⟩,⟨17201,39892086⟩,⟨20182,41948097⟩,⟨21821,42013763⟩,⟨22758,42157151⟩,⟨24008,42449244⟩,⟨24944,42733974⟩,⟨26194,43190806⟩,⟨27443,43723784⟩,⟨29110,44537185⟩,⟨31296,45751708⟩,⟨32545,46509091⟩,⟨34211,47580377⟩,⟨37126,49596071⟩,⟨38792,50815710⟩,⟨41014,52506098⟩,⟨43200,54230066⟩,⟨46115,56607922⟩,⟨49030,59061108⟩,⟨52918,62428607⟩,⟨55833,65012333⟩,⟨59720,68521980⟩,⟨63607,72092705⟩,⟨65828,74156199⟩,⟨68791,76931849⟩]=true := by decide +kernel
theorem leaf6x13r2p3q6m7a0e1 : Voucher ((10,3,false),false) 13 6 3 6 345000 137583 30819 61634 3740732 4104 183678848785923648698678 := by
  apply voucher (v:=5) road6x13r2p3q6m7a0e1
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Pine71.Swell.Affine
end UnitAspen6x13r2p3q6m7

section UnitAspen6x14r2p2q6m4
namespace Pine71.Swell.Affine

theorem road6x14r2p2q6m4a0e0 : pageMix ((10,2,true),true) 14 6 355562 140046 4109696 4579 2692 21421335 [⟨3496,21535209⟩,⟨4570,21888839⟩,⟨5643,22358535⟩,⟨7075,23086273⟩,⟨9580,24524514⟩,⟨12920,26670741⟩,⟨14163,26753993⟩,⟨15822,27160947⟩,⟨17480,27817360⟩,⟨19692,28972308⟩,⟨21350,29992784⟩,⟨23562,31507037⟩,⟨25773,33153591⟩,⟨28722,35503016⟩,⟨32592,38777572⟩,⟨34803,40720309⟩,⟨37752,43373217⟩,⟨39963,45399865⟩,⟨42912,48143595⟩,⟨45860,50924511⟩,⟨49792,54681152⟩,⟨53938,58688928⟩,⟨59466,64089976⟩,⟨64994,69541129⟩,⟨72366,76868638⟩,⟨79737,84244482⟩,⟨89566,94135536⟩,⟨98780,103449916⟩,⟨102466,107184965⟩,⟨141973,147854082⟩]=true := by decide +kernel
theorem leaf6x14r2p2q6m4a0e0 : Voucher ((10,2,true),true) 14 6 2 6 355562 140046 30239 60476 4109696 4579 189990820390833373805100 := by
  apply voucher (v:=6) road6x14r2p2q6m4a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x14r2p2q6m4a0e1 : pageMix ((10,2,false),true) 14 6 355562 140046 4109696 4579 2692 21129225 [⟨3496,21252944⟩,⟨4570,21614652⟩,⟨5643,22089832⟩,⟨7075,22823093⟩,⟨9580,24269064⟩,⟨12920,26406237⟩,⟨14163,26420689⟩,⟨15822,26863366⟩,⟨17480,27548693⟩,⟨19692,28734587⟩,⟨21350,29774012⟩,⟨23562,31309335⟩,⟨25773,32973279⟩,⟨28722,35341659⟩,⟨32592,38635792⟩,⟨34803,40587722⟩,⟨37752,43251185⟩,⟨39963,45284705⟩,⟨42912,48036481⟩,⟨45860,50824388⟩,⟨49792,54589046⟩,⟨53938,58603990⟩,⟨59466,64013022⟩,⟨64994,69470785⟩,⟨72366,76805521⟩,⟨79737,84187243⟩,⟨89566,94084618⟩,⟨98780,103403775⟩,⟨102466,107140492⟩,⟨141973,147809795⟩]=true := by decide +kernel
theorem leaf6x14r2p2q6m4a0e1 : Voucher ((10,2,false),true) 14 6 2 6 355562 140046 30239 60476 4109696 4579 189990820390833373805100 := by
  apply voucher (v:=6) road6x14r2p2q6m4a0e1
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x14r2p2q6m4a0e2 : pageMix ((10,2,false),false) 14 6 355562 140046 4109696 4579 4744 37761952 [⟨6161,37961704⟩,⟨8051,38582283⟩,⟨9941,39407677⟩,⟨12462,40686245⟩,⟨14352,41732820⟩,⟨16872,43213809⟩,⟨19392,44773443⟩,⟨22753,46996519⟩,⟨24379,47066933⟩,⟨25309,47200602⟩,⟨26549,47469466⟩,⟨27478,47731126⟩,⟨28718,48151232⟩,⟨29958,48643121⟩,⟨31612,49396331⟩,⟨33781,50526973⟩,⟨35020,51235035⟩,⟨36674,52240965⟩,⟨39566,54142053⟩,⟨41219,55297626⟩,⟨43424,56904920⟩,⟨45593,58549586⟩,⟨48486,60826553⟩,⟨51378,63183020⟩,⟨55236,66429510⟩,⟨58128,68927309⟩,⟨61986,72330241⟩,⟨65843,75800013⟩,⟨68047,77808658⟩,⟨70986,80512719⟩]=true := by decide +kernel
theorem leaf6x14r2p2q6m4a0e2 : Voucher ((10,2,false),false) 14 6 2 6 355562 140046 30239 60476 4109696 4579 189990820390833373805100 := by
  apply voucher (v:=5) road6x14r2p2q6m4a0e2
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x14r2p2q6m4a1e0 : pageMix ((10,2,true),true) 14 6 345000 137793 3982473 3991 2605 20896416 [⟨3384,21001170⟩,⟨4423,21338772⟩,⟨6847,22491333⟩,⟨9271,23878771⟩,⟨12503,26020890⟩,⟨13706,26082600⟩,⟨15311,26455731⟩,⟨16916,27074505⟩,⟨19056,28174047⟩,⟨20661,29150986⟩,⟨22801,30603817⟩,⟨24941,32187472⟩,⟨27795,34450300⟩,⟨31539,37606954⟩,⟨33679,39481992⟩,⟨36533,42043346⟩,⟨41526,46650717⟩,⟨44379,49337976⟩,⟨48185,52969608⟩,⟨51194,55871364⟩,⟨55207,59775083⟩,⟨59219,63709149⟩,⟨64570,68994777⟩,⟨68582,72981009⟩,⟨73933,78322440⟩,⟨79283,83685924⟩,⟨86417,90866332⟩,⟨88497,92964968⟩,⟨93699,98295112⟩,⟨137393,143288160⟩,⟨137793,143700089⟩]=true := by decide +kernel
theorem leaf6x14r2p2q6m4a1e0 : Voucher ((10,2,true),true) 14 6 2 6 345000 137793 30776 61549 3982473 3991 180000005467647143101381 := by
  apply voucher (v:=6) road6x14r2p2q6m4a1e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x14r2p2q6m4a1e1 : pageMix ((10,2,false),true) 14 6 345000 137793 3982473 3991 2605 20621779 [⟨3384,20735859⟩,⟨4423,21081090⟩,⟨6847,22244013⟩,⟨9271,23638689⟩,⟨12503,25701251⟩,⟨13706,25766980⟩,⟨15311,26173924⟩,⟨16916,26820086⟩,⟨19056,27948926⟩,⟨20661,28943815⟩,⟨22801,30416598⟩,⟨24941,32016726⟩,⟨27795,34297508⟩,⟨31539,37472699⟩,⟨33679,39356446⟩,⟨36533,41927797⟩,⟨41526,46549297⟩,⟨44379,49243177⟩,⟨48185,52882403⟩,⟨51194,55789352⟩,⟨55207,59699104⟩,⟨59219,63638373⟩,⟨64570,68929923⟩,⟨68582,72919982⟩,⟨73933,78265865⟩,⟨79283,83633195⟩,⟨86417,90817984⟩,⟨88497,92917764⟩,⟨93699,98247807⟩,⟨137393,143241480⟩,⟨137793,143653412⟩]=true := by decide +kernel
theorem leaf6x14r2p2q6m4a1e1 : Voucher ((10,2,false),true) 14 6 2 6 345000 137793 30776 61549 3982473 3991 180000005467647143101381 := by
  apply voucher (v:=6) road6x14r2p2q6m4a1e1
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x14r2p2q6m4a1e2 : pageMix ((10,2,false),false) 14 6 345000 137793 3982473 3991 4591 36809591 [⟨5962,36993840⟩,⟨7792,37587404⟩,⟨9621,38381262⟩,⟨12060,39613320⟩,⟨13889,40623011⟩,⟨16328,42052634⟩,⟨18767,43558574⟩,⟨22019,45817327⟩,⟨23593,45862647⟩,⟨24493,45980274⟩,⟨25693,46226100⟩,⟨26592,46469396⟩,⟨27792,46863716⟩,⟨28992,47328518⟩,⟨30592,48043532⟩,⟨32691,49121845⟩,⟨33891,49799469⟩,⟨35491,50762563⟩,⟨38290,52587052⟩,⟨39889,53697022⟩,⟨42023,55243017⟩,⟨44122,56826134⟩,⟨46922,59019807⟩,⟨49721,61291567⟩,⟨53454,64422439⟩,⟨56253,66833014⟩,⟨59986,70117505⟩,⟨63718,73467610⟩,⟨65851,75407795⟩,⟨68696,78020739⟩,⟨68896,78205424⟩]=true := by decide +kernel
theorem leaf6x14r2p2q6m4a1e2 : Voucher ((10,2,false),false) 14 6 2 6 345000 137793 30776 61549 3982473 3991 180000005467647143101381 := by
  apply voucher (v:=5) road6x14r2p2q6m4a1e2
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Pine71.Swell.Affine
end UnitAspen6x14r2p2q6m4

section UnitAspen6x14r2p3q6m7
namespace Pine71.Swell.Affine

theorem road6x14r2p3q6m7a0e0 : pageMix ((10,3,false),true) 14 6 345000 137583 3555939 3989 2842 22770289 [⟨3691,22885251⟩,⟨4825,23254301⟩,⟨7470,24512720⟩,⟨10114,26026565⟩,⟨13641,28352373⟩,⟨14835,28407218⟩,⟨16428,28748792⟩,⟨18021,29322592⟩,⟨20145,30353444⟩,⟨21737,31276384⟩,⟨23861,32658844⟩,⟨25985,34174884⟩,⟨28817,36352515⟩,⟨32533,39407805⟩,⟨34657,41229520⟩,⟨37489,43723798⟩,⟨42445,48226025⟩,⟨45277,50858559⟩,⟨49053,54420178⟩,⟨52039,57270615⟩,⟨56021,61109479⟩,⟨60003,64983452⟩,⟨65313,70192839⟩,⟨69294,74124691⟩,⟨74604,79397290⟩,⟨79914,84696156⟩,⟨86994,91793816⟩,⟨88026,92831017⟩,⟨94221,99175270⟩,⟨137583,143821690⟩]=true := by decide +kernel
theorem leaf6x14r2p3q6m7a0e0 : Voucher ((10,3,false),true) 14 6 3 6 345000 137583 30819 61634 3555939 3989 189373406913057902462080 := by
  apply voucher (v:=6) road6x14r2p3q6m7a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x14r2p3q6m7a0e1 : pageMix ((10,3,false),false) 14 6 345000 137583 3555939 3989 4339 34753715 [⟨5635,34929168⟩,⟨7364,35491089⟩,⟨9093,36242359⟩,⟨11399,37408156⟩,⟨13127,38362701⟩,⟨15433,39715122⟩,⟨17738,41139049⟩,⟨20813,43259566⟩,⟨22431,43319185⟩,⟨23355,43453906⟩,⟨24589,43730472⟩,⟨25513,44001193⟩,⟨26747,44436941⟩,⟨27980,44946809⟩,⟨29625,45726827⟩,⟨31782,46894977⟩,⟨33015,47625451⟩,⟨34660,48660669⟩,⟨37537,50612138⟩,⟨39181,51794998⟩,⟨41375,53437750⟩,⟨43532,55114359⟩,⟨46410,57431476⟩,⟨49287,59824434⟩,⟨53124,63113350⟩,⟨56001,65639815⟩,⟨59838,69075522⟩,⟨63675,72574220⟩,⟨65867,74596943⟩,⟨68791,77318717⟩]=true := by decide +kernel
theorem leaf6x14r2p3q6m7a0e1 : Voucher ((10,3,false),false) 14 6 3 6 345000 137583 30819 61634 3555939 3989 189373406913057902462080 := by
  apply voucher (v:=5) road6x14r2p3q6m7a0e1
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Pine71.Swell.Affine
end UnitAspen6x14r2p3q6m7

section UnitAspen6x15r2p2q6m4
namespace Pine71.Swell.Affine

theorem road6x15r2p2q6m4a0e0 : pageMix ((10,2,true),true) 15 6 356500 142600 3921500 4188 2795 22389566 [⟨3630,22502791⟩,⟨4745,22865795⟩,⟨7345,24102946⟩,⟨9945,25591689⟩,⟨13413,27878828⟩,⟨14658,27941975⟩,⟨16318,28318272⟩,⟨17978,28943584⟩,⟨20192,30058612⟩,⟨21851,31051072⟩,⟨24065,32531637⟩,⟨26279,34148954⟩,⟨29231,36463858⟩,⟨33104,39699896⟩,⟨35318,41624939⟩,⟨38270,44256402⟩,⟨43435,48995763⟩,⟨46387,51763136⟩,⟨50323,55503271⟩,⟨53435,58493422⟩,⟨57586,62518371⟩,⟨61736,66576265⟩,⟨67271,72030266⟩,⟨71421,76144793⟩,⟨76956,81659467⟩,⟨82490,87198262⟩,⟨89870,94615674⟩,⟨93098,97869242⟩,⟨97402,102278722⟩,⟨142600,148819113⟩]=true := by decide +kernel
theorem leaf6x15r2p2q6m4a0e0 : Voucher ((10,2,true),true) 15 6 2 6 356500 142600 31942 63882 3921500 4188 212120134331838508755038 := by
  apply voucher (v:=6) road6x15r2p2q6m4a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x15r2p2q6m4a0e1 : pageMix ((10,2,false),true) 15 6 356500 142600 3921500 4188 2795 22076580 [⟨3630,22200411⟩,⟨4745,22572107⟩,⟨7345,23821075⟩,⟨9945,25318088⟩,⟨13413,27532574⟩,⟨14658,27581738⟩,⟨16318,27995487⟩,⟨17978,28651329⟩,⟨20192,29799222⟩,⟨21851,30811903⟩,⟨24065,32315055⟩,⟨26279,33951094⟩,⟨29231,36286474⟩,⟨33104,39543737⟩,⟨35318,41478782⟩,⟨38270,44121747⟩,⟨43435,48877405⟩,⟨46387,51652434⟩,⟨50323,55401357⟩,⟨53435,58397527⟩,⟨57586,62429475⟩,⟨61736,66493414⟩,⟨67271,71954303⟩,⟨71421,76073286⟩,⟨76956,81593148⟩,⟨82490,87136427⟩,⟨89870,94558952⟩,⟨93098,97814500⟩,⟨97402,102223619⟩,⟨142600,148764777⟩]=true := by decide +kernel
theorem leaf6x15r2p2q6m4a0e1 : Voucher ((10,2,false),true) 15 6 2 6 356500 142600 31942 63882 3921500 4188 212120134331838508755038 := by
  apply voucher (v:=6) road6x15r2p2q6m4a0e1
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x15r2p2q6m4a0e2 : pageMix ((10,2,false),false) 15 6 356500 142600 3921500 4188 4928 39466699 [⟨6400,39666023⟩,⟨8363,40303786⟩,⟨10326,41156379⟩,⟨12944,42479364⟩,⟨14907,43563319⟩,⟨17525,45098201⟩,⟨20142,46714358⟩,⟨23633,49121177⟩,⟨25240,49165684⟩,⟨26158,49280588⟩,⟨27384,49521648⟩,⟨28302,49760660⟩,⟨29528,50149094⟩,⟨30753,50607626⟩,⟨32387,51314973⟩,⟨34531,52384957⟩,⟨35756,53058431⟩,⟨37390,54017631⟩,⟨40249,55839372⟩,⟨41882,56949751⟩,⟨44061,58498397⟩,⟨46204,60086452⟩,⟨49063,62290608⟩,⟨51922,64577559⟩,⟨55734,67733351⟩,⟨58593,70166942⟩,⟨62405,73485600⟩,⟨66217,76875157⟩,⟨68395,78839003⟩,⟨71300,81485276⟩]=true := by decide +kernel
theorem leaf6x15r2p2q6m4a0e2 : Voucher ((10,2,false),false) 15 6 2 6 356500 142600 31942 63882 3921500 4188 212120134331838508755038 := by
  apply voucher (v:=5) road6x15r2p2q6m4a0e2
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Pine71.Swell.Affine
end UnitAspen6x15r2p2q6m4

section UnitAspen6x15r2p3q6m7
namespace Pine71.Swell.Affine

theorem road6x15r2p3q6m7a0e0 : pageMix ((10,3,false),true) 15 6 345000 137165 3415206 3873 2964 23741256 [⟨3849,23861242⟩,⟨5031,24245926⟩,⟨6212,24759763⟩,⟨7788,25557466⟩,⟨10545,27135825⟩,⟨14222,29560519⟩,⟨15406,29610211⟩,⟨16986,29932857⟩,⟨18566,30479986⟩,⟨20673,31469707⟩,⟨22253,32360558⟩,⟨24360,33699357⟩,⟨26466,35171755⟩,⟨29276,37294737⟩,⟨32962,40281705⟩,⟨35068,42065755⟩,⟨37878,44513741⟩,⟨42793,48938097⟩,⟨45602,51529128⟩,⟨49348,55038526⟩,⟨52310,57849158⟩,⟨56260,61636993⟩,⟨60210,65461940⟩,⟨65477,70608227⟩,⟨70743,75795289⟩,⟨77766,82763218⟩,⟨84349,89334978⟩,⟨86983,91986338⟩,⟨108489,114123235⟩,⟨137165,143647725⟩]=true := by decide +kernel
theorem leaf6x15r2p3q6m7a0e0 : Voucher ((10,3,false),true) 15 6 3 6 345000 137165 30725 61447 3415206 3873 193525743633191300038724 := by
  apply voucher (v:=6) road6x15r2p3q6m7a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x15r2p3q6m7a0e1 : pageMix ((10,3,false),false) 15 6 345000 137165 3415206 3873 4512 36138271 [⟨5860,36320783⟩,⟨7658,36905073⟩,⟨9455,37685734⟩,⟨11853,38897785⟩,⟨13650,39890260⟩,⟨16047,41295798⟩,⟨18444,42776311⟩,⟨21641,44980690⟩,⟨23224,45032221⟩,⟨24128,45155305⟩,⟨25335,45410346⟩,⟨26239,45661499⟩,⟨27446,46067421⟩,⟨28652,46544285⟩,⟨30262,47277154⟩,⟨32373,48379385⟩,⟨33579,49070438⟩,⟨35188,50052103⟩,⟨38003,51909189⟩,⟨39612,53038218⟩,⟨41758,54608391⟩,⟨43869,56215008⟩,⟨46684,58438510⟩,⟨49499,60740035⟩,⟨53254,63909905⟩,⟨56069,66348403⟩,⟨59823,69668710⟩,⟨63576,73053443⟩,⟨65721,75012931⟩,⟨68582,77651111⟩]=true := by decide +kernel
theorem leaf6x15r2p3q6m7a0e1 : Voucher ((10,3,false),false) 15 6 3 6 345000 137165 30725 61447 3415206 3873 193525743633191300038724 := by
  apply voucher (v:=5) road6x15r2p3q6m7a0e1
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Pine71.Swell.Affine
end UnitAspen6x15r2p3q6m7

section UnitAspen6x16r2p2q6m4
namespace Pine71.Swell.Affine

theorem road6x16r2p2q6m4a0e0 : pageMix ((10,2,true),true) 16 6 356500 142200 3781085 4078 2899 23201403 [⟨3766,23319768⟩,⟨4922,23696771⟩,⟨6078,24200277⟩,⟨7620,24981357⟩,⟨10318,26526791⟩,⟨13916,28888301⟩,⟨15155,28949881⟩,⟨16809,29313730⟩,⟨18462,29919854⟩,⟨20668,31005401⟩,⟨22321,31974682⟩,⟨24526,33423750⟩,⟨26731,35010436⟩,⟨29672,37287344⟩,⟨33530,40477017⟩,⟨35735,42377078⟩,⟨38676,44978031⟩,⟨43821,49667927⟩,⟨46761,52408703⟩,⟨50682,56116382⟩,⟨53782,59082182⟩,⟨57917,63076333⟩,⟨62051,67105066⟩,⟨67564,72521623⟩,⟨71698,76609877⟩,⟨77211,82090307⟩,⟨84561,89437218⟩,⟨90075,94972957⟩,⟨112585,118115177⟩,⟨142600,149021232⟩]=true := by decide +kernel
theorem leaf6x16r2p2q6m4a0e0 : Voucher ((10,2,true),true) 16 6 2 6 356500 142200 31942 63882 3781085 4078 216519971209259069175837 := by
  apply voucher (v:=6) road6x16r2p2q6m4a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x16r2p2q6m4a0e1 : pageMix ((10,2,false),true) 16 6 356500 142200 3781085 4078 2899 22858782 [⟨3766,22988754⟩,⟨4922,23375262⟩,⟨6078,23885225⟩,⟨7620,24672797⟩,⟨10318,26227305⟩,⟨13916,28526116⟩,⟨15155,28554778⟩,⟨16809,28958359⟩,⟨18462,29597076⟩,⟨20668,30717960⟩,⟨22321,31709101⟩,⟨24526,33182687⟩,⟨26731,34789786⟩,⟨29672,37089118⟩,⟨33530,40302135⟩,⟨35735,42213231⟩,⟨38676,44826906⟩,⟨43821,49534877⟩,⟨46761,52284163⟩,⟨50682,56001630⟩,⟨53782,58974142⟩,⟨57917,62976111⟩,⟨62051,67011603⟩,⟨67564,72435871⟩,⟨71698,76529120⟩,⟨77211,82015370⟩,⟨84561,89368848⟩,⟨90075,94908804⟩,⟨112585,118051204⟩,⟨142600,148957821⟩]=true := by decide +kernel
theorem leaf6x16r2p2q6m4a0e1 : Voucher ((10,2,false),true) 16 6 2 6 356500 142200 31942 63882 3781085 4078 216519971209259069175837 := by
  apply voucher (v:=6) road6x16r2p2q6m4a0e1
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x16r2p2q6m4a0e2 : pageMix ((10,2,false),false) 16 6 356500 142200 3781085 4078 5088 40698586 [⟨6607,40905818⟩,⟨7475,41150980⟩,⟨8634,41565502⟩,⟨10660,42446140⟩,⟨13363,43812677⟩,⟨15389,44931761⟩,⟨18091,46516267⟩,⟨20793,48185272⟩,⟨24397,50650989⟩,⟨25978,50693580⟩,⟨26882,50802364⟩,⟨28088,51030596⟩,⟨30197,51626200⟩,⟨31403,52062977⟩,⟨33011,52737968⟩,⟨35120,53761186⟩,⟨36326,54407072⟩,⟨37934,55328071⟩,⟨40747,57080811⟩,⟨42354,58151377⟩,⟨44498,59646449⟩,⟨46607,61182130⟩,⟨49420,63316301⟩,⟨52233,65533934⟩,⟨55984,68598901⟩,⟨58797,70965261⟩,⟨62548,74196056⟩,⟨66298,77498537⟩,⟨68441,79413722⟩,⟨71300,81996486⟩]=true := by decide +kernel
theorem leaf6x16r2p2q6m4a0e2 : Voucher ((10,2,false),false) 16 6 2 6 356500 142200 31942 63882 3781085 4078 216519971209259069175837 := by
  apply voucher (v:=5) road6x16r2p2q6m4a0e2
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Pine71.Swell.Affine
end UnitAspen6x16r2p2q6m4

section UnitAspen6x16r2p3q6m7
namespace Pine71.Swell.Affine

theorem road6x16r2p3q6m7a0e0 : pageMix ((10,3,false),true) 16 6 345000 137165 3254436 3770 3066 24564425 [⟨3982,24688441⟩,⟨5205,25086355⟩,⟨6427,25617943⟩,⟨8058,26443394⟩,⟨10911,28076593⟩,⟨14715,30584723⟩,⟨15894,30630834⟩,⟨17468,30940408⟩,⟨19041,31468749⟩,⟨21140,32429925⟩,⟨22713,33297692⟩,⟨24812,34606357⟩,⟨26910,36049379⟩,⟨29708,38133965⟩,⟨33380,41075375⟩,⟨35478,42835160⟩,⟨38276,45251440⟩,⟨40374,47106098⟩,⟨43172,49626444⟩,⟨45969,52190379⟩,⟨49700,55666600⟩,⟨53634,59387741⟩,⟨58880,64419270⟩,⟨64125,69511127⟩,⟨71120,76373626⟩,⟨77677,82862738⟩,⟨82595,87757538⟩,⟨87185,92439995⟩,⟨108605,114485428⟩,⟨137165,143888031⟩]=true := by decide +kernel
theorem leaf6x16r2p3q6m7a0e0 : Voucher ((10,3,false),true) 16 6 3 6 345000 137165 30725 61447 3254436 3770 199177843587684374867256 := by
  apply voucher (v:=6) road6x16r2p3q6m7a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x16r2p3q6m7a0e1 : pageMix ((10,3,false),false) 16 6 345000 137165 3254436 3770 4630 37085760 [⟨6013,37272864⟩,⟨7858,37872217⟩,⟨9703,38673573⟩,⟨12163,39916760⟩,⟨14008,40935596⟩,⟨16468,42377904⟩,⟨18928,43897169⟩,⟨22208,46158281⟩,⟨23772,46205249⟩,⟨24666,46321851⟩,⟨25858,46564583⟩,⟨26751,46804503⟩,⟨27943,47193191⟩,⟨29135,47651322⟩,⟨30725,48356512⟩,⟨32810,49419986⟩,⟨34002,50088539⟩,⟨35592,51039471⟩,⟨38373,52841537⟩,⟨39962,53938583⟩,⟨42082,55466667⟩,⟨44167,57031852⟩,⟨46949,59202048⟩,⟨49730,61450379⟩,⟨53439,64550204⟩,⟨56220,66937691⟩,⟨59928,70190805⟩,⟨63636,73510754⟩,⟨65755,75433603⟩,⟨68582,78024210⟩]=true := by decide +kernel
theorem leaf6x16r2p3q6m7a0e1 : Voucher ((10,3,false),false) 16 6 3 6 345000 137165 30725 61447 3254436 3770 199177843587684374867256 := by
  apply voucher (v:=5) road6x16r2p3q6m7a0e1
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Pine71.Swell.Affine
end UnitAspen6x16r2p3q6m7

section UnitAspen6x17r2p2q6m4
namespace Pine71.Swell.Affine

theorem road6x17r2p2q6m4a0e0 : pageMix ((10,2,true),true) 17 6 356500 142169 3977577 4103 2874 23029499 [⟨3733,23145759⟩,⟨4879,23518639⟩,⟨6025,24017218⟩,⟨7554,24791157⟩,⟨10229,26322674⟩,⟨13796,28674944⟩,⟨15032,28734005⟩,⟨16682,29095810⟩,⟨18332,29701081⟩,⟨20532,30785122⟩,⟨22181,31753526⟩,⟨24381,33201515⟩,⟨26581,34786901⟩,⟨29515,37061387⟩,⟨33364,40247266⟩,⟨35563,42144060⟩,⟨38497,44741157⟩,⟨43630,49423713⟩,⟨46563,52159772⟩,⟨50474,55860159⟩,⟨53567,58820802⟩,⟨57691,62806174⟩,⟨61815,66826803⟩,⟨67315,72232518⟩,⟨71439,76312166⟩,⟨76939,81781201⟩,⟨82438,87275506⟩,⟨89771,94634723⟩,⟨97256,102287636⟩,⟨142169,148532240⟩]=true := by decide +kernel
theorem leaf6x17r2p2q6m4a0e0 : Voucher ((10,2,true),true) 17 6 2 6 356500 142169 31846 63689 3977577 4103 219769928918848628021399 := by
  apply voucher (v:=6) road6x17r2p2q6m4a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x17r2p2q6m4a0e1 : pageMix ((10,2,false),true) 17 6 356500 142169 3977577 4103 2874 22676921 [⟨3733,22805130⟩,⟨4879,23187801⟩,⟨6025,23693029⟩,⟨7554,24473655⟩,⟨10229,26014511⟩,⟨13796,28293048⟩,⟨15032,28327324⟩,⟨16682,28730240⟩,⟨18332,29369217⟩,⟨20532,30489734⟩,⟨22181,31480693⟩,⟨24381,32953964⟩,⟨26581,34560385⟩,⟨29515,36857962⟩,⟨33364,40067862⟩,⟨35563,41976001⟩,⟨38497,44586178⟩,⟨43630,49287308⟩,⟨46563,52032108⟩,⟨50474,55742546⟩,⟨53567,58710080⟩,⟨57691,62703475⟩,⟨61815,66731041⟩,⟨67315,72144667⟩,⟨71439,76229439⟩,⟨76939,81704443⟩,⟨82438,87203912⟩,⟨89771,94569022⟩,⟨97256,102222362⟩,⟨142169,148467947⟩]=true := by decide +kernel
theorem leaf6x17r2p2q6m4a0e1 : Voucher ((10,2,false),true) 17 6 2 6 356500 142169 31846 63689 3977577 4103 219769928918848628021399 := by
  apply voucher (v:=6) road6x17r2p2q6m4a0e1
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x17r2p2q6m4a0e2 : pageMix ((10,2,false),false) 17 6 356500 142169 3977577 4103 5021 40211450 [⟨6521,40414541⟩,⟨7378,40656033⟩,⟨8521,41064218⟩,⟨10521,41932720⟩,⟨13188,43280218⟩,⟨15188,44384409⟩,⟨17855,45947760⟩,⟨20522,47594554⟩,⟨24078,50045790⟩,⟨25663,50086443⟩,⟨26569,50195610⟩,⟨27777,50425487⟩,⟨29891,51026912⟩,⟨31099,51467810⟩,⟨32711,52149673⟩,⟨34825,53182903⟩,⟨36033,53834417⟩,⟨37644,54763321⟩,⟨40463,56530715⟩,⟨42074,57610139⟩,⟨44223,59116825⟩,⟨46337,60663928⟩,⟨49156,62812625⟩,⟨51975,65044455⟩,⟨55734,68127784⟩,⟨58553,70507473⟩,⟨62312,73755462⟩,⟨66071,77075394⟩,⟨68219,79000167⟩,⟨71084,81594835⟩]=true := by decide +kernel
theorem leaf6x17r2p2q6m4a0e2 : Voucher ((10,2,false),false) 17 6 2 6 356500 142169 31846 63689 3977577 4103 219769928918848628021399 := by
  apply voucher (v:=5) road6x17r2p2q6m4a0e2
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Pine71.Swell.Affine
end UnitAspen6x17r2p2q6m4

section UnitAspen6x17r2p3q6m7
namespace Pine71.Swell.Affine

theorem road6x17r2p3q6m7a0e0 : pageMix ((10,3,false),true) 17 6 345000 136975 3415206 3784 3047 24407138 [⟨3957,24530480⟩,⟨5172,24925857⟩,⟨6387,25454457⟩,⟨8007,26274399⟩,⟨10841,27896740⟩,⟨14621,30388888⟩,⟨15800,30435596⟩,⟨17372,30746635⟩,⟨18944,31277100⟩,⟨21041,32241059⟩,⟨22613,33111125⟩,⟨24710,34422272⟩,⟨26807,35868164⟩,⟨29603,37955678⟩,⟨33272,40899842⟩,⟨35368,42660584⟩,⟨38164,45078339⟩,⟨40260,46933419⟩,⟨43056,49454635⟩,⟨45851,52019158⟩,⟨49579,55495475⟩,⟨53509,59215517⟩,⟨58751,64246315⟩,⟨63992,69336958⟩,⟨70981,76196593⟩,⟨75895,81057245⟩,⟨82447,87575539⟩,⟨87034,92239967⟩,⟨108437,114268406⟩,⟨136975,143648779⟩]=true := by decide +kernel
theorem leaf6x17r2p3q6m7a0e0 : Voucher ((10,3,false),true) 17 6 3 6 345000 136975 30682 61362 3415206 3784 202272025096470682324680 := by
  apply voucher (v:=6) road6x17r2p3q6m7a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road6x17r2p3q6m7a0e1 : pageMix ((10,3,false),false) 17 6 345000 136975 3415206 3784 4568 36579153 [⟨5932,36763978⟩,⟨7751,37355006⟩,⟨9570,38145070⟩,⟨11997,39371570⟩,⟨13816,40376043⟩,⟨16242,41798389⟩,⟨18668,43296622⟩,⟨21904,45527788⟩,⟨23475,45576789⟩,⟨24372,45696176⟩,⟨25570,45944435⟩,⟨26467,46189309⟩,⟨27665,46585765⟩,⟨28862,47052126⟩,⟨30460,47769779⟩,⟨32555,48850487⟩,⟨33752,49528828⟩,⟨35349,50493184⟩,⟨38142,52318755⟩,⟨39738,53429294⟩,⟨41868,54975728⟩,⟨43963,56558898⟩,⟨46757,58751654⟩,⟨49550,61021997⟩,⟨53276,64151174⟩,⟨56069,66559426⟩,⟨59795,69841220⟩,⟨63520,73188176⟩,⟨65648,75125470⟩,⟨68487,77734974⟩]=true := by decide +kernel
theorem leaf6x17r2p3q6m7a0e1 : Voucher ((10,3,false),false) 17 6 3 6 345000 136975 30682 61362 3415206 3784 202272025096470682324680 := by
  apply voucher (v:=5) road6x17r2p3q6m7a0e1
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Pine71.Swell.Affine
end UnitAspen6x17r2p3q6m7

section UnitAspen7x10r2p2q6m0
namespace Pine71.Swell.Affine

theorem road7x10r2p2q6m0a0e0 : pageMix ((32,0,false),false) 10 7 345000 132763 2151941 4170 3592 28766987 [⟨4665,28912495⟩,⟨6096,29377915⟩,⟨7527,30000037⟩,⟨9436,30965585⟩,⟨12776,32876461⟩,⟨14684,34055573⟩,⟨17230,35811601⟩,⟨18556,35859573⟩,⟨20326,36193797⟩,⟨22095,36768596⟩,⟨24454,37819169⟩,⟨26223,38771948⟩,⟨28582,40212287⟩,⟨30940,41805004⟩,⟨34086,44112736⟩,⟨38214,47377077⟩,⟨40572,49333201⟩,⟨43718,52023504⟩,⟨46076,54089856⟩,⟨49222,56901490⟩,⟨52367,59764336⟩,⟨56561,63647940⟩,⟨61721,68508208⟩,⟨68601,75095883⟩,⟨75481,81775198⟩,⟨84655,90785249⟩,⟨90388,96461338⟩,⟨94688,100812127⟩,⟨120488,127359371⟩,⟨154890,162772221⟩]=true := by decide +kernel
theorem leaf7x10r2p2q6m0a0e0 : Voucher ((32,0,false),false) 10 7 2 6 345000 132763 33058 60407 2151941 4170 186711426797650960869122 := by
  apply voucher (v:=6) road7x10r2p2q6m0a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Pine71.Swell.Affine
end UnitAspen7x10r2p2q6m0

section UnitAspen7x10r2p3q6m0
namespace Pine71.Swell.Affine

theorem road7x10r2p3q6m0a0e0 : pageMix ((32,0,false),false) 10 7 345000 133787 2183160 4153 3617 29040256 [⟨4697,29184176⟩,⟨6139,29651134⟩,⟨7580,30276272⟩,⟨9503,31247578⟩,⟨12866,33169774⟩,⟨14788,34356579⟩,⟨17352,36153441⟩,⟨18676,36194159⟩,⟨20442,36517441⟩,⟨22208,37080999⟩,⟨24564,38117165⟩,⟨26330,39059165⟩,⟨28686,40486364⟩,⟨31041,42066796⟩,⟨34182,44358633⟩,⟨38303,47603554⟩,⟨40658,49550208⟩,⟨43799,52227849⟩,⟨46154,54285890⟩,⟨49295,57086179⟩,⟨52435,59938287⟩,⟨56623,63809000⟩,⟨61774,68652953⟩,⟨68644,75222222⟩,⟨75513,81883479⟩,⟨84673,90871641⟩,⟨90397,96534506⟩,⟨94691,100894277⟩,⟨120452,127400112⟩,⟨154801,162757382⟩,⟨156084,164078241⟩]=true := by decide +kernel
theorem leaf7x10r2p3q6m0a0e0 : Voucher ((32,0,false),false) 10 7 3 6 345000 133787 33039 58207 2183160 4153 198120244052573570621683 := by
  apply voucher (v:=6) road7x10r2p3q6m0a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road7x10r2p3q6m0a1e0 : pageMix ((32,0,false),false) 10 7 345000 132687 2183160 3705 3617 28970901 [⟨4697,29117178⟩,⟨6139,29586058⟩,⟨7580,30212491⟩,⟨9503,31185089⟩,⟨12866,33109074⟩,⟨14788,34296808⟩,⟨17352,36065248⟩,⟨18676,36112332⟩,⟨20442,36442823⟩,⟨22208,37012442⟩,⟨24564,38055331⟩,⟨26330,39001577⟩,⟨28686,40433616⟩,⟨31041,42018144⟩,⟨34182,44314553⟩,⟨38303,47564317⟩,⟨40658,49513290⟩,⟨43799,52193630⟩,⟨49295,57055840⟩,⟨52435,59909795⟩,⟨56623,63782645⟩,⟨63492,70261897⟩,⟨67417,74019203⟩,⟨72651,79077971⟩,⟨79520,85783864⟩,⟨84673,90998814⟩,⟨97553,104240792⟩,⟨114727,121906482⟩,⟨131901,139578616⟩,⟨154801,163148992⟩]=true := by decide +kernel
theorem leaf7x10r2p3q6m0a1e0 : Voucher ((32,0,false),false) 10 7 3 6 345000 132687 33039 58207 2183160 3705 195056159351533356639101 := by
  apply voucher (v:=6) road7x10r2p3q6m0a1e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Pine71.Swell.Affine
end UnitAspen7x10r2p3q6m0

section UnitAspen7x10r2p3q7m1
namespace Pine71.Swell.Affine

theorem road7x10r2p3q7m1a0e0 : pageMix ((10,7,true),true) 10 7 356500 136679 2755745 4373 2729 21858745 [⟨3544,21969266⟩,⟨4632,22323334⟩,⟨7171,23531066⟩,⟨9709,24983939⟩,⟨13094,27215891⟩,⟨14034,27245323⟩,⟨15288,27465909⟩,⟨16542,27850579⟩,⟨18214,28560053⟩,⟨19468,29207828⟩,⟨21140,30192031⟩,⟨22812,31285994⟩,⟨25042,32877523⟩,⟨27393,34681582⟩,⟨30528,37237278⟩,⟨33663,39920050⟩,⟨37843,43639573⟩,⟨40978,46508535⟩,⟨45158,50412380⟩,⟨49338,54384890⟩,⟨54912,59761687⟩,⟨58438,63199102⟩,⟨63141,67817957⟩,⟨67843,72467234⟩,⟨74114,78706384⟩,⟨80384,84979016⟩,⟨88744,93383457⟩,⟨96581,101294678⟩,⟨99717,104487726⟩,⟨159458,166007855⟩]=true := by decide +kernel
theorem leaf7x10r2p3q7m1a0e0 : Voucher ((10,7,true),true) 10 7 3 7 356500 136679 34033 59696 2755745 4373 212652287172630594230171 := by
  apply voucher (v:=6) road7x10r2p3q7m1a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road7x10r2p3q7m1a0e1 : pageMix ((10,7,true),false) 10 7 356500 136679 2755745 4373 4131 33084360 [⟨5365,33251575⟩,⟨7011,33786690⟩,⟨8657,34502028⟩,⟨10852,35611856⟩,⟨12497,36520648⟩,⟨14692,37808085⟩,⟨16887,39164174⟩,⟨19814,41182622⟩,⟨20680,41186293⟩,⟨21835,41301685⟩,⟨22990,41525966⟩,⟨24530,41967832⟩,⟨25684,42389895⟩,⟨27224,43055601⟩,⟨28764,43821161⟩,⟨30818,44971643⟩,⟨33512,46662507⟩,⟨35052,47705044⟩,⟨37106,49166854⟩,⟨40699,51885005⟩,⟨42752,53513387⟩,⟨45491,55755225⟩,⟨48185,58025400⟩,⟨51779,61136860⟩,⟨55372,64325058⟩,⟨60164,68673607⟩,⟨63757,71992681⟩,⟨68549,76482284⟩,⟨73340,81029814⟩,⟨79729,87167195⟩]=true := by decide +kernel
theorem leaf7x10r2p3q7m1a0e1 : Voucher ((10,7,true),false) 10 7 3 7 356500 136679 34033 59696 2755745 4373 212652287172630594230171 := by
  apply voucher (v:=5) road7x10r2p3q7m1a0e1
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Pine71.Swell.Affine
end UnitAspen7x10r2p3q7m1

section UnitAspen7x11r2p2q6m0
namespace Pine71.Swell.Affine

theorem road7x11r2p2q6m0a0e0 : pageMix ((32,0,false),false) 11 7 345000 133180 2104989 4066 3732 29891262 [⟨4847,30042326⟩,⟨6334,30525770⟩,⟨7821,31172043⟩,⟨9804,32174736⟩,⟨13274,34159480⟩,⟨15257,35384674⟩,⟨17902,37208819⟩,⟨19226,37252966⟩,⟨20993,37573300⟩,⟨22760,38128793⟩,⟨25116,39149401⟩,⟨26882,40078130⟩,⟨29238,41486916⟩,⟨31593,43049031⟩,⟨34735,45318191⟩,⟨38857,48535711⟩,⟨41212,50467616⟩,⟨44354,53127923⟩,⟨49850,57958166⟩,⟨52991,60797010⟩,⟨57180,64651589⟩,⟨62333,69478929⟩,⟨69204,76028004⟩,⟨76074,82672297⟩,⟨80000,86502875⟩,⟨85236,91642398⟩,⟨88098,94464490⟩,⟨95256,101760722⟩,⟨121021,128266126⟩,⟨155376,163625922⟩]=true := by decide +kernel
theorem leaf7x11r2p2q6m0a0e0 : Voucher ((32,0,false),false) 11 7 2 6 345000 133180 33162 61028 2104989 4066 194719586841457038562063 := by
  apply voucher (v:=6) road7x11r2p2q6m0a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Pine71.Swell.Affine
end UnitAspen7x11r2p2q6m0

section UnitAspen7x11r2p3q6m0
namespace Pine71.Swell.Affine

theorem road7x11r2p3q6m0a0e0 : pageMix ((32,0,false),false) 11 7 345000 133580 2120722 4054 3747 30030919 [⟨4866,30181809⟩,⟨6359,30666586⟩,⟨7851,31314588⟩,⟨9842,32320861⟩,⟨13325,34312392⟩,⟨15315,35541558⟩,⟨17969,37383272⟩,⟨19293,37424618⟩,⟨21059,37740676⟩,⟨22824,38291222⟩,⟨25179,39305676⟩,⟨26944,40229795⟩,⟨29299,41632871⟩,⟨31654,43190314⟩,⟨34794,45452419⟩,⟨38914,48661926⟩,⟨41268,50589744⟩,⟨44408,53244403⟩,⟨49902,58066922⟩,⟨53041,60901005⟩,⟨57228,64750223⟩,⟨62378,69570972⟩,⟨69246,76112913⟩,⟨76113,82750721⟩,⟨80037,86577549⟩,⟨85270,91711959⟩,⟨88131,94531980⟩,⟨95285,101837321⟩,⟨121038,128329578⟩,⟨155376,163671235⟩,⟨155843,164151969⟩]=true := by decide +kernel
theorem leaf7x11r2p3q6m0a0e0 : Voucher ((32,0,false),false) 11 7 3 6 345000 133580 33162 58423 2120722 4054 204362624409713757786017 := by
  apply voucher (v:=6) road7x11r2p3q6m0a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Pine71.Swell.Affine
end UnitAspen7x11r2p3q6m0

section UnitAspen7x11r2p3q7m1
namespace Pine71.Swell.Affine

theorem road7x11r2p3q7m1a0e0 : pageMix ((10,7,true),true) 11 7 356500 138247 2755745 4294 2911 23320621 [⟨3781,23438489⟩,⟨4942,23816239⟩,⟨7650,25104092⟩,⟨10358,26653997⟩,⟨13969,29034653⟩,⟨14915,29060632⟩,⟨16177,29269474⟩,⟨17439,29637835⟩,⟨19123,30323093⟩,⟨20385,30951748⟩,⟨22068,31911244⟩,⟨23751,32982024⟩,⟨25995,34545184⟩,⟨28361,36323436⟩,⟨31517,38851578⟩,⟨34672,41512182⟩,⟨38880,45211429⟩,⟨42035,48069361⟩,⟨46242,51964290⟩,⟨50449,55933029⟩,⟨56060,61312119⟩,⟨60792,65906413⟩,⟨67103,72095555⟩,⟨73414,78338522⟩,⟨81829,86724882⟩,⟨92873,97808926⟩,⟨95239,100192327⟩,⟨101157,106258740⟩,⟨126927,132792339⟩,⟨161288,168176391⟩]=true := by decide +kernel
theorem leaf7x11r2p3q7m1a0e0 : Voucher ((10,7,true),true) 11 7 3 7 356500 138247 34424 60381 2755745 4294 227715399389032654163926 := by
  apply voucher (v:=6) road7x11r2p3q7m1a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
theorem road7x11r2p3q7m1a0e1 : pageMix ((10,7,true),false) 11 7 356500 138247 2755745 4294 4352 34847868 [⟨5651,35023925⟩,⟨7385,35587459⟩,⟨9118,36340347⟩,⟨11430,37508938⟩,⟨13163,38466061⟩,⟨15474,39821158⟩,⟨17785,41248527⟩,⟨20868,43374379⟩,⟨22884,43483316⟩,⟨24036,43694934⟩,⟨25573,44115364⟩,⟨26725,44519109⟩,⟨28261,45157887⟩,⟨29797,45895154⟩,⟨31847,47007808⟩,⟨34535,48648950⟩,⟨36071,49663316⟩,⟨38120,51088776⟩,⟨39656,52204490⟩,⟨41705,53747142⟩,⟨43754,55343793⟩,⟨46486,57544180⟩,⟨49174,59776647⟩,⟨52759,62840325⟩,⟨56344,65985113⟩,⟨61125,70280292⟩,⟨64710,73562742⟩,⟨69490,78005910⟩,⟨74270,82511547⟩,⟨80644,88597486⟩]=true := by decide +kernel
theorem leaf7x11r2p3q7m1a0e1 : Voucher ((10,7,true),false) 11 7 3 7 356500 138247 34424 60381 2755745 4294 227715399389032654163926 := by
  apply voucher (v:=5) road7x11r2p3q7m1a0e1
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Pine71.Swell.Affine
end UnitAspen7x11r2p3q7m1

section UnitAspen7x12r2p2q6m0
namespace Pine71.Swell.Affine

theorem road7x12r2p2q6m0a0e0 : pageMix ((32,0,false),false) 12 7 345000 134812 2045635 3983 3824 30628638 [⟨4966,30783253⟩,⟨6490,31278559⟩,⟨8014,31940777⟩,⟨10046,32968074⟩,⟨13601,35001116⟩,⟨15633,36256405⟩,⟨18343,38125009⟩,⟨19681,38168373⟩,⟨21467,38487609⟩,⟨23252,39042293⟩,⟨25633,40063667⟩,⟨27418,40994481⟩,⟨29799,42407715⟩,⟨32180,43976961⟩,⟨35355,46257309⟩,⟨39521,49494170⟩,⟨41901,51438817⟩,⟨45076,54117538⟩,⟨50631,58985023⟩,⟨53805,61846364⟩,⟨58039,65733553⟩,⟨63246,70601965⟩,⟨70190,77209761⟩,⟨74157,81030876⟩,⟨79448,86168813⟩,⟨85400,91995153⟩,⟨86393,92971299⟩,⟨99413,106306603⟩,⟨116773,124162338⟩,⟨157280,165848556⟩]=true := by decide +kernel
theorem leaf7x12r2p2q6m0a0e0 : Voucher ((32,0,false),false) 12 7 2 6 345000 134812 33568 61954 2045635 3983 206920240344183592925547 := by
  apply voucher (v:=6) road7x12r2p2q6m0a0e0
  · unfold FourthMotion.zone; decide +kernel
  decide +kernel
end Pine71.Swell.Affine
end UnitAspen7x12r2p2q6m0
end

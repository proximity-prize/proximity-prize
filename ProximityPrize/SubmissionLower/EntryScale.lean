import ProximityPrize.SubmissionLower.EntryMotion
import ProximityPrize.SubmissionLower.SimpleGuard107
import ProximityPrize.SubmissionLower.AffineSelect
import ProximityPrize.SubmissionLower.JetFacet
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
set_option backward.isDefEq.respectTransparency false


namespace Aster71.Swell

def mid_cost(n:ℕ):=1003*n/1000

def mid_rate(b u:ℕ):=if u=5 then 117768 else mid_freshRate b (horizontal b u)

def mid_steadyRate(b u:ℕ):=if u=5 then 88750 else mid_rate b u

theorem mid_square{x y:ℕ}(h:10000*x≤10014*y):
  (x:ℚ)^2≤1003/1000*(y:ℚ)^2:=by
 have hx:(10000:ℚ)*x≤10014*y:=by exact_mod_cast h
 have h₂:=pow_le_pow_left₀ (show 0≤(10000:ℚ)*x by positivity) hx 2
 nlinarith only[h₂,sq_nonneg (y:ℚ)]

theorem mid_rate_sq(b u:ℕ):
  (mid_rate b u:ℚ)^2≤1003/1000*(rate b u:ℚ)^2:=by
 apply mid_square
 unfold mid_rate rate mid_freshRate
 have:=freshRate_floor b (horizontal b u)
 split<;>omega

theorem mid_steadyRate_sq(b u:ℕ):
  (mid_steadyRate b u:ℚ)^2≤1003/1000*(steadyRate b u:ℚ)^2:=by
 unfold mid_steadyRate steadyRate
 split
 · norm_num
 exact mid_rate_sq b u


theorem mid_discard_dom{b u:ℕ}(hl:3≤u)(hs:b≤251):
  Layers.mid_discard b u≤1003/1000*Layers.discard b u:=by
 have hv:=Layers.mid_slice_pos hl hs b u
 unfold Layers.mid_discard Layers.discard Layers.slice Layers.mid_slice at *
 linarith only[hv]

theorem mid_budget_lt{a I:ℕ}(hl:mid_cost a<I):
  1003/1000*(a:ℚ)<I:=by
 have hv:1003*a<1000*I:=by unfold mid_cost at hl;omega
 have hr:(1003:ℚ)*a<1000*I:=by exact_mod_cast hv
 linarith only[hr]

theorem mid_restore{x:ℚ}{c:ℕ}(h:x<1000/1003*(c:ℚ)):
  x<c:=by
 linarith only[h,Nat.cast_nonneg (α:=ℚ) c]

end Aster71.Swell

noncomputable section
namespace Aster71.Deck
open Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}

variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}

variable{J:Type}{I₀ I₁ I₂ I₃:Finset J}
 {j₀:J→ Coord→E}{v₀:J→ Scale Φ}{ζ:J→E}
 {A₀ C₀:ℚ}{b₀ u₀ l₀:ℕ}
open Layers

variable{d₀:Derivation ℤ E E}

theorem Setting.mid_raise{A':ℚ}
  (hb:Setting B₀ H φ b₀ u₀ l₀ I₀ j₀ v₀ A₀ C₀)
  (hc:A₀≤A'):
  Setting B₀ H φ b₀ u₀ l₀ I₀ j₀ v₀ A' C₀:=by
 have h:=hb.scene
 have he:=div_le_div_of_nonneg_right hc (show 0≤(l₀:ℚ)^2 by positivity)
 exact⟨hb.size,hb.model,⟨h.prime,h.standard,h.orders,h.weight,
  h.fixed.mono he,h.mobile,h.fixed_nonneg.trans he,h.mobile_nonneg⟩,hb.ker,hb.points⟩


theorem Setting.mid_combined[CharP Φ 2130706433]
  (hb:Setting B₀ H φ b₀ u₀ l₀ I₀ j₀ v₀ (1003/1000*A₀) C₀)
  (hf:Fractions φ.toRingHom)(hd:Follows φ H d₀ δ)
  (hi:Function.Injective ζ)(hz:∀z,d₀ (ζ z)=0)
  (ha:∀z∈I₀,Aligned d₀ (j₀ z) 3)(hs:b₀-1≤s)(ht:u₀-3+1≤t)
  (hh:h≠0)(hp:h∈Banner.roof φ l a b n)(hl:l<2130706433)
  (hμ:0<μ)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hguard:Guarded E δ h k)
  (hslant:∀z∈I₀,slanted φ (j₀ z) μ τ (algebraMap E Φ (ζ z)) h):
  1000/1003*(I₀.card:ℚ)≤ shared l k μ τ (ticket B₀ l₀ b₀ u₀ A₀ a b) (ticket B₀ l₀ b₀ u₀ A₀ s t):=by
 have hb':=hb.combined hf hd hi hz ha hs ht hh hp hl hμ hk hτ hguard hslant
 calc
  _≤_:=mul_le_mul_of_nonneg_left hb' (by norm_num:(0:ℚ)≤1000/1003)
  _=shared l k μ τ (ticket B₀ l₀ b₀ u₀ A₀ a b) (ticket B₀ l₀ b₀ u₀ A₀ s t)-3/1003*l:=by
   unfold shared ticket
   ring
  _≤_:=sub_le_self _ (by positivity)


theorem Setting.mid_auctionFacet[CharP Φ 2130706433]
  (hb:Setting B₀ H φ b₀ u₀ l₀ I₀ j₀ v₀ (1003/1000*A₀) C₀)
  (hf:Fractions φ.toRingHom)(hd:Follows φ H d₀ δ)
  (hi:Function.Injective ζ)(hz:∀z,d₀ (ζ z)=0)
  (ha:∀z∈I₀,Aligned d₀ (j₀ z) 3)(hs:b₀-1≤s)(ht:u₀-3+1≤t)
  (hh:h≠0)(hp:h∈Banner.roof φ l a b n)(hl:l<2130706433)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hguard:Guarded E δ h k)
  (hslant:∀z∈I₀,slanted φ (j₀ z) μ τ (algebraMap E Φ (ζ z)) h):
  1000/1003*(I₀.card:ℚ)≤auctionCost l k μ τ (ticket B₀ l₀ b₀ u₀ A₀ a b) (ticket B₀ l₀ b₀ u₀ A₀ s t):=by
 have hb':=hb.auctionFacet hf hd hi hz ha hs ht hh hp hl hμ hk₀ hk hτ hguard hslant
 calc
  _≤_:=mul_le_mul_of_nonneg_left hb' (by norm_num:(0:ℚ)≤1000/1003)
  _=auctionCost l k μ τ (ticket B₀ l₀ b₀ u₀ A₀ a b) (ticket B₀ l₀ b₀ u₀ A₀ s t)-3/1003*l:=by
   unfold auctionCost ticket
   ring
  _≤_:=sub_le_self _ (by positivity)

end Aster71.Deck
end

noncomputable section
section
namespace Aster71.Swell
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
open Koala73.Protocol
open Layers Census
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:MidRate}{basis:family.MidBasis}
open Tests
variable{k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)

theorem mid_clear_price(h:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (hn:mid_cost (income b u₁)<I₀.card)(hx:floorCash u₁≤cash b u₁):
  1000000*((cash b u₁:ℚ)+18)<1000/1003*((clearSet H J I₀).card:ℚ) ∧
  60000000000000000≤(clearSet H J I₀).card ∧
   (vertical u₁≤7∨90000000000000000≤(clearSet H J I₀).card):=by
 have hs:=h.mid_singular g.toMidSetup
 have hc:((I₀.filter (fun z=>eval (J z) (pderiv 3 H)=0)).card:ℚ) +
   (clearSet H J I₀).card=I₀.card:=by
  exact_mod_cast card_filter_add_card_filter_not (s:=I₀)
   (fun z=>eval (J z) (pderiv 3 H)=0)
 have ht:1000000*((cash b u₁:ℚ)+18)<1000/1003*((clearSet H J I₀).card:ℚ):=by
  have hm:=mid_discard_dom h.low h.small
  linarith only[hs,hc,hm,cash_le hx,mid_budget_lt hn]
 refine⟨ht,?_⟩
 have h₁:1000000*(cash b u₁+18)<(clearSet H J I₀).card:=by exact_mod_cast mid_restore ht
 unfold floorCash at hx
 split at hx
 next he=>exact⟨by omega,Or.inl (by rw[he];decide)⟩
 exact⟨by omega,Or.inr (by omega)⟩
end Aster71.Swell
end

section
namespace Aster71.Swell.Affine
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
open Koala73.Protocol
open Layers Census
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:MidRate}{basis:family.MidBasis}
open Tests
variable{k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)
variable{σ:Scheme}
open Plane

theorem mid_clear_price(h:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (hn:mid_cost (budget σ b u₁)<I₀.card)(hx:floorCash u₁≤fuel σ b u₁):
  1000000*((fuel σ b u₁:ℚ)+18)<1000/1003*((clearSet H J I₀).card:ℚ) ∧
  60000000000000000≤(clearSet H J I₀).card ∧
   (vertical u₁≤7∨90000000000000000≤(clearSet H J I₀).card):=by
 have hs:=h.mid_singular g.toMidSetup
 have hc:((I₀.filter (fun z=>eval (J z) (pderiv 3 H)=0)).card:ℚ) +
   (clearSet H J I₀).card=I₀.card:=by
  exact_mod_cast card_filter_add_card_filter_not (s:=I₀)
   (fun z=>eval (J z) (pderiv 3 H)=0)
 have ht:1000000*((fuel σ b u₁:ℚ)+18)<1000/1003*((clearSet H J I₀).card:ℚ):=by
  have hm:=mid_discard_dom h.low h.small
  linarith only[hs,hc,hm,fuel_le hx,mid_budget_lt hn]
 refine⟨ht,?_⟩
 have h₁:1000000*(fuel σ b u₁+18)<(clearSet H J I₀).card:=by exact_mod_cast mid_restore ht
 unfold floorCash at hx
 split at hx
 next he=>exact⟨by omega,Or.inl (by rw[he];decide)⟩
 exact⟨by omega,Or.inr (by omega)⟩
end Aster71.Swell.Affine
end
namespace Aster71.Swell
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
open Koala73.Protocol
open Layers Census
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:MidRate}{basis:family.MidBasis}
open Tests
variable{k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)

section

theorem mid_simple_surface(hm:Model B₁ H b 5)(g:MidConcrete k₀ family J)
  (hx:Tile B₁ s 3)(hb:b-1≤s)
  (ht:I₀⊆family.labels)(hh:∀z∈I₀,eval (J z) H=0)
  (he:∀z∈I₀,eval (J z) (pderiv 3 H)≠0):
  RateCap (B₁.chart E) (Ideal.span {H}) I₀ J (fun _=>1) 1 (117768/(6:ℚ)) ∧
  RateCap (B₁.chart E) (Ideal.span {H}) I₀ J (fun _=>1) 2 (117768^2/(6:ℚ)^2):=by
 have h₁:=g.rates.bounds.2.2.2.1
 have h₂:=g.rates.bounds.2.2.2.2.2.2.2.2.2.1
 have hc:=Coast.mid_simple_curve (g.jets.sub ht (le_refl 3)) hm.law hx.speed hb hh he g.rates
  (by omega) (by omega)
 have hy:(g.rate.c:ℚ)+1≤117768:=by exact_mod_cast g.rates.bounds.2.2.2.2.1
 have hy':(g.rate.c:ℚ)≤117768:=by linarith
 constructor
 · exact hc.mono (div_le_div_of_nonneg_right hy' (by positivity))
 refine(hc.surface (by omega) hx.speed.pos).mono ?_
 rw[div_mul_div_comm,Nat.cast_ofNat,←pow_two (6:ℚ)]
 apply div_le_div_of_nonneg_right _ (by positivity)
 rw[pow_two]
 exact mul_le_mul hy' hy (by positivity) (by positivity)

theorem mid_tile_rates(h:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (hp:core b u₁)(hx:Tile B₁ (horizontal b u₁) (vertical u₁))
  (ht₀:1<I₀.card)(ht:13700000000000*(vertical u₁)^2*b<I₀.card)(hr:ShortEq k₀ H)
  (he:∀z∈I₀,eval (J z) (pderiv 3 H)≠0):
  B₁.Scene H I₀ J (fun _=>1) (((mid_rate b u₁:ℚ)^2)/(6:ℚ)^2) (117768/(6:ℚ)):=by
 obtain⟨_,hb,_,_,_,hv,hs,_,hw,hg⟩:=bounds hp
 have hm:=h.model hx.toRoom
 have h₁:∀z∈I₀,H∈thick (J z) 1:=fun z hz=>by
  rw[thick_one,aeval_eq_eval];exact h.vanishes z hz
 have h₂:0<∑_z∈I₀,(1:ℕ):=by simpa using card_pos.mpr h.nonempty
 by_cases hu:u₁=5
 · subst u₁
   obtain⟨ha,hb⟩:=mid_simple_surface hm g hx hs h.inside h.vanishes he
   rw[mid_rate,ite_eq_left rfl,Nat.cast_ofNat]
   exact⟨h.prime,hx.toStandard,h₁,h₂,hb,ha,by positivity,by positivity⟩
 obtain⟨h₃,h₄,h₅⟩:=hg hu
 have hB:Band B₁ H b u₁ (horizontal b u₁) (vertical u₁) 6:=
  ⟨hm,h.active,h.small,hx.speed,by decide,by decide,h₃,h₄⟩
 have hj:=g.jets.sub h.inside (le_refl 3)
 rw[g.base_eq] at hj
 rw[mid_rate,ite_eq_right hu]
 exact hB.mid_scene g.rates (by decide) hj h₁ h₂ (by positivity)
  (hB.mid_poleFresh g.rates g.properties hj ht₀ ht hr h.vanishes he hb h₅ hv.le hw)
end
section

private theorem mid_wideCore_clear(hp:core b u₁):
  13700000000000*(vertical u₁)^2*b≤1000000*(cash b u₁+18):=by
 have hb₁:=(bounds hp).1
 have hb₂:=(bounds hp).2.1
 have hu₁:=(bounds hp).2.2.1
 have hu₂:=(bounds hp).2.2.2.1
 unfold core narrow at hp
 interval_cases u₁<;>interval_cases b<;>first | decide | omega

theorem mid_regular(h:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (hn:mid_cost (income b u₁)<I₀.card)(hx:floorCash u₁≤cash b u₁)
  (hp:core b u₁)(hr:ShortEq k₀ H)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom):
  ∃(B₁:Box Coord) (v₀:K→ Scale Φ),Tile B₁ (horizontal b u₁) (vertical u₁) ∧
   Setting B₁ H φ b u₁ 6 (clearSet H J I₀) J v₀ (1003/1000*(Aster71.Swell.rate b u₁:ℚ)^2) (117768/6):=by
 have hs:clearSet H J I₀⊆I₀:=filter_subset _ _
 have ht':1000000*(cash b u₁+18)<(clearSet H J I₀).card:=by
  exact_mod_cast mid_restore (mid_clear_price h g hn hx).1
 have ht:=(mid_wideCore_clear hp).trans_lt ht'
 have ht₀:1<(clearSet H J I₀).card:=by
  have h₀:=(mid_clear_price h g hn hx).2.1
  omega
 have hh:=h.restrict hs (card_pos.mp (Nat.zero_lt_of_lt ht))
 have he:∀z∈clearSet H J I₀,eval (J z) (pderiv 3 H)≠0:=fun z hz=>(mem_filter.mp hz).2
 obtain⟨_,_,_,_,hv,hs',_⟩:=bounds hp
 obtain⟨B,hB⟩:=tile hv hs'
 have hT:=mid_tile_rates hh g hp hB ht₀ ht hr he
 obtain⟨v,hv⟩:=has_setting (A₀:=((mid_rate b u₁:ℚ)^2)) (l₀:=6) hφ hf
  (h.model hB.toRoom) (by decide) (by simpa only[Nat.cast_ofNat] using hT) he
 exact⟨B,v,hB,hv.mid_raise (mid_rate_sq _ _)⟩
end

section
open Aster71.Step14

theorem mid_regularFive(h: Full family J H b u₁ I₀)(g: MidConcrete k₀ family J)
    (hn: mid_cost (income b u₁)<I₀.card)(hx: floorCash u₁≤cash b u₁)
    (hp: core b u₁)(hR: ShortEq k₀ H)
    (hu: u₁=5)(hb₀: b=15)(htop: Clipped.endWeight H≤ 1)
    (hφ: Banner.principal φ H)(hf: Fractions φ.toRingHom):
    ∃(B₁: Box Coord) (v₀: K→ Scale Φ),Tile B₁ ((b-1)) 3 ∧
      Setting B₁ H φ b u₁ 6 (clearSet H J I₀) J v₀ (1003/1000*(Aster71.Swell.steadyRate b u₁:ℚ)^2) (117768/6):= by
  subst u₁
  have hs: clearSet H J I₀⊆I₀:= filter_subset _ _
  have ht:= (mid_clear_price h g hn hx).2
  have hh:= h.restrict hs (card_pos.mp (by have:= ht.1;omega))
  have he:∀z∈clearSet H J I₀,eval (J z) (pderiv 3 H)≠0:= fun z hz=>(mem_filter.mp hz).2
  obtain⟨B,hB⟩:= tile (by decide: 0 < 3) (show 3 < (b-1) by omega)
  have hb: b≤ 28:= by unfold core narrow at hp;omega
  have hN: (b-1)≤ 54:= by omega
  have hv: 3≤ (b-1):= by omega
  have hj:= g.jets.sub hh.inside (le_refl 3)
  rw[g.base_eq] at hj
  have high: 90000000000000000≤ (clearSet H J I₀).card:= by
    have hc:= (mid_clear_price h g hn hx).1
    have hi: 1000000*(cash b 5+18) < (clearSet H J I₀).card:= by exact_mod_cast mid_restore hc
    change 90000000000≤ cash b 5 at hx
    omega
  have hz:= hj.mid_steadyFive g.properties g.rates high hh.prime hR hh.vanishes he
    hB.speed (hh.model hB.toRoom).law htop hb hb₀ (by omega) le_rfl hv hN
  have hrate: mid_freshRate 25 48≤ mid_steadyRate b 5:= by
    exact le_rfl
  have hcost: ((mid_freshRate 25 48:ℚ)^2/(6:ℚ)^2)≤ (mid_steadyRate b 5:ℚ)^2/(6:ℚ)^2:= by
    gcongr
  have hT: B.Scene H (clearSet H J I₀) J (fun _=>1) ((mid_steadyRate b 5:ℚ)^2/(6:ℚ)^2)
      (117768/(6:ℚ)):=
    ⟨hh.prime,hB.toStandard,(fun z hz=>by rw[thick_one,aeval_eq_eval];exact hh.vanishes z hz),
      by simpa using card_pos.mpr hh.nonempty,hz.mono hcost,
      (mid_linearFiveSurface (hh.model hB.toRoom) htop g hB le_rfl hh.inside hh.vanishes he).1,
      by have: 0<mid_steadyRate b 5:= by exact(by decide: 0 < 88750)
         positivity,by positivity⟩
  obtain⟨v,hv⟩:= has_setting (A₀:=((mid_steadyRate b 5:ℚ)^2)) (l₀:=6) hφ hf
    (h.model hB.toRoom) (by decide) (by simpa only[Nat.cast_ofNat] using hT) he
  exact⟨B,v,hB,hv.mid_raise (mid_steadyRate_sq _ _)⟩

theorem mid_regularSeven(h: Full family J H b u₁ I₀)(g: MidConcrete k₀ family J)
    (hn: mid_cost (income b u₁)<I₀.card)(hx: floorCash u₁≤cash b u₁)
    (hp: core b u₁)(hR: ShortEq k₀ H)
    (hu: u₁=7)(hb₀: 14≤b)(hb₁: b≤17)(htop: Clipped.endWeight H≤ 1)
    (hφ: Banner.principal φ H)(hf: Fractions φ.toRingHom):
    ∃(B₁: Box Coord) (v₀: K→ Scale Φ),Tile B₁ ((b-1)) 5 ∧
      Setting B₁ H φ b u₁ 6 (clearSet H J I₀) J v₀ (1003/1000*(Aster71.Swell.steadyRate b u₁:ℚ)^2) (117768/6):= by
  subst u₁
  have hs: clearSet H J I₀⊆I₀:= filter_subset _ _
  have ht:= (mid_clear_price h g hn hx).2
  have hh:= h.restrict hs (card_pos.mp (by have:= ht.1;omega))
  have he:∀z∈clearSet H J I₀,eval (J z) (pderiv 3 H)≠0:= fun z hz=>(mem_filter.mp hz).2
  obtain⟨B,hB⟩:= tile (by decide: 0 < 5) (show 5 < (b-1) by omega)
  have hb: b≤ 28:= by unfold core narrow at hp;omega
  have hN: (b-1)≤ 54:= by omega
  have hv: 5≤ (b-1):= by omega
  have hj:= g.jets.sub hh.inside (le_refl 3)
  rw[g.base_eq] at hj
  have high: 90000000000000000≤ (clearSet H J I₀).card:= by
    have hc:= (mid_clear_price h g hn hx).1
    have hi: 1000000*(cash b 7+18) < (clearSet H J I₀).card:= by exact_mod_cast mid_restore hc
    change 90000000000≤ cash b 7 at hx
    omega
  have hz:= hj.mid_steadySeven g.properties g.rates high hh.prime hR hh.vanishes he
    hB.speed (hh.model hB.toRoom).law htop hb le_rfl hv hN
  have hrate: mid_freshRate b ((b-1))≤ mid_steadyRate b 7:= by
    interval_cases b<;>decide
  have hcost: ((mid_freshRate b ((b-1)):ℚ)^2/(6:ℚ)^2)≤ (mid_steadyRate b 7:ℚ)^2/(6:ℚ)^2:= by
    gcongr
  have hT: B.Scene H (clearSet H J I₀) J (fun _=>1) ((mid_steadyRate b 7:ℚ)^2/(6:ℚ)^2)
      (117768/(6:ℚ)):=
    ⟨hh.prime,hB.toStandard,(fun z hz=>by rw[thick_one,aeval_eq_eval];exact hh.vanishes z hz),
      by simpa using card_pos.mpr hh.nonempty,hz.mono hcost,
      (mid_linearSevenSurface (hh.model hB.toRoom) htop g hB le_rfl hh.inside hh.vanishes he).1,
      by have: 0<mid_steadyRate b 7:= by interval_cases b<;>decide
         positivity,by positivity⟩
  obtain⟨v,hv⟩:= has_setting (A₀:=((mid_steadyRate b 7:ℚ)^2)) (l₀:=6) hφ hf
    (h.model hB.toRoom) (by decide) (by simpa only[Nat.cast_ofNat] using hT) he
  exact⟨B,v,hB,hv.mid_raise (mid_steadyRate_sq _ _)⟩

theorem mid_steadyRegular(h:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (hn:mid_cost (income b u₁)<I₀.card)(hx:floorCash u₁≤cash b u₁)
  (hp:core b u₁)(hR:ShortEq k₀ H)
  (hu:(u₁=5∧b=15)∨(u₁=7∧14≤b∧b≤17))(htop:Clipped.endWeight H≤1)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom):
  ∃(B₁:Box Coord) (v₀:K→ Scale Φ),Tile B₁ (b-1) (u₁-2) ∧
   Setting B₁ H φ b u₁ 6 (clearSet H J I₀) J v₀ (1003/1000*(Aster71.Swell.steadyRate b u₁:ℚ)^2) (117768/6):=by
 rcases hu with ⟨rfl,hb⟩|⟨rfl,hb,hb'⟩
 · exact mid_regularFive h g hn hx hp hR rfl hb htop hφ hf
 exact mid_regularSeven h g hn hx hp hR rfl hb hb' htop hφ hf
end

section

theorem mid_linearRegular(h: Full family J H b u₁ I₀)(g: MidConcrete k₀ family J)
    (hn: mid_cost (income b u₁)<I₀.card)(hx: floorCash u₁≤cash b u₁)
    (hp: core b u₁)(hR: ShortEq k₀ H)
    (hu: u₁=6)(htop: Clipped.endWeight H≤ 1)
    (hφ: Banner.principal φ H)(hf: Fractions φ.toRingHom):
    ∃(B₁: Box Coord) (v₀: K→ Scale Φ),Tile B₁ (linearSize b) 4 ∧
      Setting B₁ H φ b u₁ 6 (clearSet H J I₀) J v₀ (1003/1000*(Aster71.Swell.rate b u₁:ℚ)^2) (117768/6):= by
  subst u₁
  have hs: clearSet H J I₀⊆I₀:= filter_subset _ _
  have ht:= (mid_clear_price h g hn hx).2
  have hh:= h.restrict hs (card_pos.mp (by have:= ht.1;omega))
  have he:∀z∈clearSet H J I₀,eval (J z) (pderiv 3 H)≠0:= fun z hz=>(mem_filter.mp hz).2
  obtain⟨B,hB⟩:= tile (by decide: 0 < 4) (show 4 < linearSize b by unfold linearSize;omega)
  have hb: b≤ 28:= by unfold core narrow at hp;omega
  have hn: linearSize b≤ 54:= by unfold linearSize;omega
  have hv: 4≤ linearSize b:= by unfold linearSize;omega
  have hj:= g.jets.sub hh.inside (le_refl 3)
  rw[g.base_eq] at hj
  have hz:= hj.mid_simple_surface g.properties g.rates ht.1 hh.prime hR hh.vanishes he
    hB.speed (hh.model hB.toRoom).law htop hb (le_max_right ..) hv hn
  have hrate: mid_freshRate b (linearSize b)≤ mid_rate b 6:= by
    have hb₀:= (bounds hp).1
    interval_cases b<;>decide
  have hcost: ((mid_freshRate b (linearSize b):ℚ)^2/(6:ℚ)^2)≤ (mid_rate b 6:ℚ)^2/(6:ℚ)^2:= by
    gcongr
  have hT: B.Scene H (clearSet H J I₀) J (fun _=>1) ((mid_rate b 6:ℚ)^2/(6:ℚ)^2)
      (117768/(6:ℚ)):=
    ⟨hh.prime,hB.toStandard,(fun z hz=>by rw[thick_one,aeval_eq_eval];exact hh.vanishes z hz),
      by simpa using card_pos.mpr hh.nonempty,hz.mono hcost,
      (mid_linearSixSurface (hh.model hB.toRoom) htop g hB (le_max_right ..) hh.inside hh.vanishes he).1,
      by have: 0<mid_rate b 6:= by
           unfold mid_rate
           rw[if_neg (by decide: 6≠ 5)]
           exact(by decide: 0 < 87923).trans_le (mid_freshRate_floor _ _)
         positivity,by positivity⟩
  obtain⟨v,hv⟩:= has_setting (A₀:=((mid_rate b 6:ℚ)^2)) (l₀:=6) hφ hf
    (h.model hB.toRoom) (by decide) (by simpa only[Nat.cast_ofNat] using hT) he
  exact⟨B,v,hB,hv.mid_raise (mid_rate_sq _ _)⟩
end
end Aster71.Swell
end

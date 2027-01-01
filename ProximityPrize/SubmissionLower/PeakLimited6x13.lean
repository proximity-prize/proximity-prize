import ProximityPrize.SubmissionLower.EightLinearCheck
import ProximityPrize.SubmissionLower.YCost18
import ProximityPrize.SubmissionLower.FrontJetMid
import ProximityPrize.SubmissionLower.RowBounds
import ProximityPrize.SubmissionLower.Odd107
import ProximityPrize.SubmissionLower.WideRows
import ProximityPrize.SubmissionLower.HarvestFive18
import ProximityPrize.SubmissionLower.PackedStep14
import ProximityPrize.SubmissionLower.ShortCost18
import ProximityPrize.SubmissionLower.TicketRows
import ProximityPrize.SubmissionLower.QuickOrdinary
import ProximityPrize.SubmissionLower.RowNodes
import ProximityPrize.SubmissionLower.TicketRapid18
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
section
section
section
/-! Discard the singular contacts and choose a coordinate field and a tile at the regular samples. -/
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
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B:Submodule E Φ} {f g h:Polynomial Φ}
  {a b c d e i j k l m n p q r s t:ℕ}
  {x y z:Φ}
variable {v:Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀:ℚ} {δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ:MvPolynomial Coord E →ₐ[E] Φ} {u:Coord→E}
  {P Q H:MvPolynomial Coord E}
  {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable {w₁ w₂:Coord→ℕ} {w w':ℕ} {B₀:Box Coord}
open Koala73.Protocol
open Layers Census
variable {ι:Coord} {ν:Coord →₀ ℕ}
variable {d₀:Derivation ℤ E E} {D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable {family:Family} {J:K→ Coord→E} {I₀:Finset K} {ξ:K →+* E}
    {B₁:Box Coord} {u₀:E} {b₀ u₁:ℕ} {r₁:Rate} {basis:family.Basis}
open Tests
variable {k₀:Type} [Field k₀] [Algebra (Polynomial k₀) E]
  [IsFractionRing (Polynomial k₀) E] [Infinite E] [CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)
open Aster71.Step14
def steadyRate (b u:ℕ):=if u=5 then 88715 else rate b u
theorem steadyPrice {s t:ℕ} (hp:core b u₁) (hv:u₁-2≤b-1) (hx:Tile B₁ (b-1) (u₁-2))
    (hg:simpleGross b u₁ a w≤gross b u₁ s t) :
    ticket B₁ 6 b u₁ ((steadyRate b u₁:ℚ)^2) a w≤price b u₁ s t:=by
  have h:11*u₁*w*(u₁-2)≤(6*u₁*a+6*w*b)*(u₁-2)+12*u₁*w*(b-1):=by
    refine (Nat.mul_le_mul_left _ hv).trans (le_add_left ?_)
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
  have hx':(simpleGross b u₁ a w:ℚ)=36*ticket B₁ 6 b u₁ ((steadyRate b u₁:ℚ)^2) a w:=by
    unfold simpleGross steadyRate
    dsimp only
    rw [Nat.cast_mul,Nat.cast_sub h]
    unfold ticket Aster71.Layers.charge
    rw [hx.x,hx.y]
    unfold Census.mixed
    push_cast
    ring
  have hy:=gross_identity (bounds hp).2.2.2.2.2.1.le s t
  have hh:(simpleGross b u₁ a w:ℚ)≤gross b u₁ s t:=by exact_mod_cast hg
  linarith only [hx',hy,hh]
theorem regularFive (h:Full family J H b u₁ I₀) (g:Concrete k₀ family J)
    (hn:income b u₁<I₀.card) (hx:floorCash u₁≤cash b u₁)
    (hp:core b u₁) (hR:ShortEq k₀ H)
    (hu:u₁=5) (hb₀:b=15) (htop:Clipped.endWeight H≤1)
    (hφ:Banner.principal φ H) (hf:Fractions φ.toRingHom) :
    ∃ (B₁:Box Coord) (v₀:K→ Scale Φ),Tile B₁ ((b-1)) 3 ∧
      Setting B₁ H φ b u₁ 6 (clearSet H J I₀) J v₀ ((steadyRate b u₁:ℚ)^2) (117717/6):=by
  subst u₁
  have hs:clearSet H J I₀⊆I₀:=filter_subset _ _
  have ht:=(clear_price h g hn hx).2
  have hh:=h.restrict hs (card_pos.mp (by have:=ht.1;omega))
  have he : ∀ z∈clearSet H J I₀,eval (J z) (pderiv 3 H)≠0:=fun z hz => (mem_filter.mp hz).2
  obtain ⟨B,hB⟩:=tile (by decide:0<3) (show 3<(b-1) by omega)
  have hb:b≤28:=by unfold core narrow at hp; omega
  have hN:(b-1)≤54:=by omega
  have hv:3≤(b-1):=by omega
  have hj:=g.jets.sub hh.inside (le_refl 3)
  rw [g.base_eq] at hj
  have high:90000000000000000≤(clearSet H J I₀).card:=by
    have hc:=(clear_price h g hn hx).1
    have hi:1000000*(cash b 5+18)<(clearSet H J I₀).card:=by exact_mod_cast hc
    change 90000000000≤cash b 5 at hx
    omega
  have hz:=hj.steadyFive g.properties g.rates high hh.prime hR hh.vanishes he
    hB.speed (hh.model hB.toRoom).law htop hb hb₀ (by omega) le_rfl hv hN
  have hrate:freshRate 25 48≤ steadyRate b 5:=by
    exact le_rfl
  have hcost:((freshRate 25 48:ℚ)^2/(6:ℚ)^2)≤(steadyRate b 5:ℚ)^2/(6:ℚ)^2:=by
    gcongr
  have hT:B.Scene H (clearSet H J I₀) J (fun _ => 1) ((steadyRate b 5:ℚ)^2/(6:ℚ)^2)
      (117717/(6:ℚ)) :=
    ⟨hh.prime,hB.toStandard,(fun z hz => by rw [thick_one,aeval_eq_eval];exact hh.vanishes z hz),
      by simpa using card_pos.mpr hh.nonempty,hz.mono hcost,
      (linearFiveSurface (hh.model hB.toRoom) htop g hB le_rfl hh.inside hh.vanishes he).1,
      by have:0<steadyRate b 5:=by exact (by decide:0<88715)
         positivity,by positivity⟩
  obtain ⟨v,hv⟩:=has_setting (A₀:=((steadyRate b 5:ℚ)^2)) (l₀:=6) hφ hf
    (h.model hB.toRoom) (by decide) (by simpa only [Nat.cast_ofNat] using hT) he
  exact ⟨B,v,hB,hv⟩
theorem regularSeven (h:Full family J H b u₁ I₀) (g:Concrete k₀ family J)
    (hn:income b u₁<I₀.card) (hx:floorCash u₁≤cash b u₁)
    (hp:core b u₁) (hR:ShortEq k₀ H)
    (hu:u₁=7) (hb₀:14≤b) (hb₁:b≤17) (htop:Clipped.endWeight H≤1)
    (hφ:Banner.principal φ H) (hf:Fractions φ.toRingHom) :
    ∃ (B₁:Box Coord) (v₀:K→ Scale Φ),Tile B₁ ((b-1)) 5 ∧
      Setting B₁ H φ b u₁ 6 (clearSet H J I₀) J v₀ ((steadyRate b u₁:ℚ)^2) (117717/6):=by
  subst u₁
  have hs:clearSet H J I₀⊆I₀:=filter_subset _ _
  have ht:=(clear_price h g hn hx).2
  have hh:=h.restrict hs (card_pos.mp (by have:=ht.1;omega))
  have he : ∀ z∈clearSet H J I₀,eval (J z) (pderiv 3 H)≠0:=fun z hz => (mem_filter.mp hz).2
  obtain ⟨B,hB⟩:=tile (by decide:0<5) (show 5<(b-1) by omega)
  have hb:b≤28:=by unfold core narrow at hp; omega
  have hN:(b-1)≤54:=by omega
  have hv:5≤(b-1):=by omega
  have hj:=g.jets.sub hh.inside (le_refl 3)
  rw [g.base_eq] at hj
  have high:90000000000000000≤(clearSet H J I₀).card:=by
    have hc:=(clear_price h g hn hx).1
    have hi:1000000*(cash b 7+18)<(clearSet H J I₀).card:=by exact_mod_cast hc
    change 90000000000≤cash b 7 at hx
    omega
  have hz:=hj.steadySeven g.properties g.rates high hh.prime hR hh.vanishes he
    hB.speed (hh.model hB.toRoom).law htop hb le_rfl hv hN
  have hrate:freshRate b ((b-1))≤ steadyRate b 7:=by
    interval_cases b <;> decide
  have hcost:((freshRate b ((b-1)):ℚ)^2/(6:ℚ)^2)≤(steadyRate b 7:ℚ)^2/(6:ℚ)^2:=by
    gcongr
  have hT:B.Scene H (clearSet H J I₀) J (fun _ => 1) ((steadyRate b 7:ℚ)^2/(6:ℚ)^2)
      (117717/(6:ℚ)) :=
    ⟨hh.prime,hB.toStandard,(fun z hz => by rw [thick_one,aeval_eq_eval];exact hh.vanishes z hz),
      by simpa using card_pos.mpr hh.nonempty,hz.mono hcost,
      (linearSevenSurface (hh.model hB.toRoom) htop g hB le_rfl hh.inside hh.vanishes he).1,
      by have:0<steadyRate b 7:=by interval_cases b <;> decide
         positivity,by positivity⟩
  obtain ⟨v,hv⟩:=has_setting (A₀:=((steadyRate b 7:ℚ)^2)) (l₀:=6) hφ hf
    (h.model hB.toRoom) (by decide) (by simpa only [Nat.cast_ofNat] using hT) he
  exact ⟨B,v,hB,hv⟩
theorem steadyRegular (h:Full family J H b u₁ I₀) (g:Concrete k₀ family J)
    (hn:income b u₁<I₀.card) (hx:floorCash u₁≤cash b u₁)
    (hp:core b u₁) (hR:ShortEq k₀ H)
    (hu:(u₁=5∧b=15)∨(u₁=7∧14≤b∧b≤17)) (htop:Clipped.endWeight H≤1)
    (hφ:Banner.principal φ H) (hf:Fractions φ.toRingHom) :
    ∃ (B₁:Box Coord) (v₀:K→ Scale Φ),Tile B₁ (b-1) (u₁-2) ∧
      Setting B₁ H φ b u₁ 6 (clearSet H J I₀) J v₀ ((steadyRate b u₁:ℚ)^2) (117717/6):=by
  rcases hu with ⟨rfl,hb⟩|⟨rfl,hb,hb'⟩
  · exact regularFive h g hn hx hp hR rfl hb htop hφ hf
  exact regularSeven h g hn hx hp hR rfl hb hb' htop hφ hf
end Aster71.Swell
end
end
end
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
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
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:Rate}{basis:family.Basis}
open Tests
variable{k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)
variable{χ:ℕ}
open Aster71.Step14
def Affine.SimpleOffer(χ b u a l e q t r:ℕ):=
 ∃(k:ℕ) (y:ℚ),q*t<6*radius (simpleIndex χ b u)*(k+1)∧y<r+1 ∧
  (Affine.Offer (Affine.lane χ) b u a 0 l e k y∨Affine.OfferF (Affine.lane χ) b u a 0 l e k y)
theorem Affine.simpleOffer{u:ℕ}{xs:List Node}(he:0<e)(hq:q≤u)(ht:t≤w)
  (h:Affine.lineChain χ b u a w l e 0 i xs=true):
  Affine.SimpleOffer χ b u a l e q t (bdr (simpleIndex χ b u) q 0 i xs t):=by
 have hd:q*t/(6*radius (simpleIndex χ b u))≤u*w/(6*radius u):=by
  refine le_trans (Nat.div_le_div_right (Nat.mul_le_mul hq ht)) ?_
  unfold simpleIndex radius
  split_ifs<;>omega
 obtain⟨s,z,hs,hz,hh⟩:=Affine.line_march he hd h
 have hr:0<6*radius (simpleIndex χ b u):=by unfold radius;split_ifs<;>decide
 refine⟨s,z,?_,hz,hh⟩
 rw[Nat.mul_comm (6*radius (simpleIndex χ b u))]
 exact(Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_of_le hs)
theorem selectSExtra(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:income b u₁<I₀.card)(hgate:floorCash u₁≤cash b u₁)
  (hinc:Affine.budget (Affine.lane χ) b u₁<I₀.card)(hx:floorCash u₁≤Affine.fuel (Affine.lane χ) b u₁)
  (hp:core b u₁)(hr:ShortEq k₀ H)
  {z₀:ℕ}(permit:simplePermit b u₁ a w z₀)
  (htop:Clipped.endWeight H≤1)(hm:simpleIndex χ b u₁=5→pderiv 2 (pderiv 3 H)≠0)
  (hi:(u₁=5∧b=15)∨(u₁=7∧14≤b∧b≤17))
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roof φ l a w (n+1))
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:Banner.width H*n<6*radius (simpleIndex χ b u₁)*(k+1))
  (hslant:∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  1000000*((Affine.fuel (Affine.lane χ) b u₁:ℚ)+18)<shared l k μ τ (price b u₁ z₀ 0)
   (price b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=steadyRegular hh g hn hgate hp hr hi htop hφ hf
 have hv:Plane.Multiplicity φ δ (radius (simpleIndex χ b u₁)):=by
  unfold radius
  split
  · rename_i heq
    exact Plane.linear_multiplicity hφ hf hsep hd htop (hm heq)
  · exact Plane.single φ δ
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
 rw[←hh.degree] at hsmall
 have hguard:=Plane.guarded hφ hf hsep hd hb hsmall hv hu h₀ hroof
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=bounds hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.combined hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk hτ hguard
  hslant
 have hA:=steadyPrice hp (by omega) hB permit.1
 have hC:=steadyPrice hp (by omega) hB permit.2
 refine lt_of_lt_of_le (Affine.clear_price hh g hinc hx).1 (hsum.trans ?_)
 have hτ₀:=lt_of_le_of_lt (Nat.cast_nonneg k) hk
 have hτ₁:=sub_pos.mpr hk
 unfold shared
 gcongr
theorem selectSFExtra(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:income b u₁<I₀.card)(hgate:floorCash u₁≤cash b u₁)
  (hinc:Affine.budget (Affine.lane χ) b u₁<I₀.card)(hx:floorCash u₁≤Affine.fuel (Affine.lane χ) b u₁)
  (hp:core b u₁)(hr:ShortEq k₀ H)
  {z₀:ℕ}(permit:simplePermit b u₁ a w z₀)
  (htop:Clipped.endWeight H≤1)(hm:simpleIndex χ b u₁=5→pderiv 2 (pderiv 3 H)≠0)
  (hi:(u₁=5∧b=15)∨(u₁=7∧14≤b∧b≤17))
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roof φ l a w (n+1))
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:Banner.width H*n<6*radius (simpleIndex χ b u₁)*(k+1))
  (hslant:∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  1000000*((Affine.fuel (Affine.lane χ) b u₁:ℚ)+18)<sharpened l k μ τ (price b u₁ z₀ 0)
   (price b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=steadyRegular hh g hn hgate hp hr hi htop hφ hf
 have hv:Plane.Multiplicity φ δ (radius (simpleIndex χ b u₁)):=by
  unfold radius
  split
  · rename_i heq
    exact Plane.linear_multiplicity hφ hf hsep hd htop (hm heq)
  · exact Plane.single φ δ
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
 rw[←hh.degree] at hsmall
 have hguard:=Plane.guarded hφ hf hsep hd hb hsmall hv hu h₀ hroof
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=bounds hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.facet hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk₀ hk hτ hguard
  hslant
 have hA:=steadyPrice hp (by omega) hB permit.1
 have hC:=steadyPrice hp (by omega) hB permit.2
 refine lt_of_lt_of_le (Affine.clear_price hh g hinc hx).1 (hsum.trans ?_)
 have hτ₀:=lt_of_le_of_lt (Nat.cast_nonneg k) hk
 have hτ₁:=sub_pos.mpr hk
 have hW:=shiftWidth_pos μ hτ₀ (by exact_mod_cast hk₀:(0:ℚ)<k)
 unfold sharpened
 gcongr
theorem rejectSExtra(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:income b u₁<I₀.card)(hgate:floorCash u₁≤cash b u₁)
  (hinc:Affine.budget (Affine.lane χ) b u₁<I₀.card)(hp:core b u₁)(hr:ShortEq k₀ H)
  {z₀:ℕ}(permit:simplePermit b u₁ a w z₀)
  (htop:Clipped.endWeight H≤1)(hm:simpleIndex χ b u₁=5→pderiv 2 (pderiv 3 H)≠0)
  (hi:(u₁=5∧b=15)∨(u₁=7∧14≤b∧b≤17))
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roof φ l a w (n+1))
  (page:Affine.Basics (Affine.lane χ) b u₁ a w l e)
  (hs:Affine.SimpleOffer χ b u₁ z₀ l e (Banner.width H) n r)
  (hd:d≤923)(he:e≤m)
  (ht:∀z∈clearSet H J I₀,∀i j:ℕ,47215*j+d*i≤r→hazard u₁*j≤m →
   h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)):
  False:=by
 obtain⟨k,y,hu,hy,ho|ho⟩:=hs
 · obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope page.positive
   refine(hcost.toll hp page.bound hμ hk).not_gt
    (selectSExtra hh g hn hgate hinc page.floor hp hr permit htop hm hi hφ hf ρ h₀ hroof page.small page.bound
     hμ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47215:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
 · obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope page.positive
   have hk₀:0<k:=by exact_mod_cast ho.step
   refine(hcost.toll hp page.bound hμ hk₀ hk).not_gt
    (selectSFExtra hh g hn hgate hinc page.floor hp hr permit htop hm hi hφ hf ρ h₀ hroof page.small page.bound
     hμ hk₀ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47215:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
end Aster71.Swell
end
end
section

section SlopeRows
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv

variable [CharP k 2130706433]
open Aster71.Bevel
namespace QuadJ
variable (α β : k)
local notation "T" => tube α β
local notation "z" => lineX α
private theorem flip10 (F : Form k) : pd 1 (pd 0 F) = pd 0 (pd 1 F) := pderiv_comm _ _ _
private theorem flip20 (F : Form k) : pd 2 (pd 0 F) = pd 0 (pd 2 F) := pderiv_comm _ _ _
private theorem flip21 (F : Form k) : pd 2 (pd 1 F) = pd 1 (pd 2 F) := pderiv_comm _ _ _
private theorem flip30 (F : Form k) : pd 3 (pd 0 F) = pd 0 (pd 3 F) := pderiv_comm _ _ _
private theorem flip31 (F : Form k) : pd 3 (pd 1 F) = pd 1 (pd 3 F) := pderiv_comm _ _ _
private theorem flip32 (F : Form k) : pd 3 (pd 2 F) = pd 2 (pd 3 F) := pderiv_comm _ _ _
private theorem die1111111 (hi : Raw.index H≤6) : (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))=0 :=
  gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 hi)))))) (by decide))
private theorem die111112 (hi : Raw.index H≤6) : (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))=0 :=
  gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 2 hi))))) (by decide))
private theorem die11122 (hi : Raw.index H≤6) : (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0 :=
  gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 2 (index_lo 2 hi)))) (by decide))
private theorem die1222 (hi : Raw.index H≤6) : (pd 1 (pd 2 (pd 2 (pd 2 H))))=0 :=
  gone (lt_of_le_of_lt (index_lo 2 (index_lo 2 (index_lo 2 hi))) (by decide))
private theorem die133 (hi : Raw.index H≤6) : (pd 1 (pd 3 (pd 3 H)))=0 :=
  gone (lt_of_le_of_lt (index_lo 3 (index_lo 3 hi)) (by decide))
private theorem die2222 (hi : Raw.index H≤6) : (pd 2 (pd 2 (pd 2 (pd 2 H))))=0 :=
  gone (lt_of_le_of_lt (index_lo 2 (index_lo 2 (index_lo 2 hi))) (by decide))
private theorem die233 (hi : Raw.index H≤6) : (pd 2 (pd 3 (pd 3 H)))=0 :=
  gone (lt_of_le_of_lt (index_lo 3 (index_lo 3 hi)) (by decide))

theorem force8_222 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 8-3) ∣ T (pd 2 (pd 2 (pd 2 H))) :=
 LineEight.sixEarned α β hi h [] True.intro 8 3 8 ⟨0,0,3,0⟩
  [27272224,25240577,12650528,12656704,14813185,6488160] (by decide+kernel)

theorem force8_000222 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 8-5) ∣ T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))) :=
 LineEight.sixEarned α β hi h [] True.intro 8 5 80 ⟨3,0,3,0⟩
  [125837379,14680225,128000036,62980226,25305093,170000483,126025796,27525157] (by decide+kernel)

theorem force8_00000222 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) :=
 LineEight.sixEarned α β hi h [] True.intro 8 6 224 ⟨5,0,3,0⟩
  [117448742,148897924,69279751,469827685,589430854,268632103,35913736] (by decide+kernel)

end QuadJ
end Triple
end Aster71.Contact
end
end SlopeRows
end
section

section SlopeRows
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv

variable [CharP k 2130706433]
open Aster71.Bevel
namespace LineEight

variable {ι : Type} [Fintype ι] {pin msg : ι → k} {μ : ι → ℕ}
theorem budget7Odd (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hu : Raw.index H=6) (ht : Clipped.endWeight H≤1) (hb : H.totalDegree≤16)
    (hpv : summit H%2=1) (hd : 131071≤d)
    (drop : ∀ (x : Shape), ord x=6 → x 3 ≤ 1 → x.degree≤9 →
      ∀ i, lineX (pin i)^(min (μ i) 7-(7-(11-x.degree)/2)) ∣ tube (pin i) (msg i) (cut x H)) :
    1441781 ≤ (∑ i,(7-μ i)) + altitude d H := by
  have hn : H ≠ 0 := by intro hz;rw [hz] at hu; simp [Raw.index,weightedTotalDegree] at hu
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y => ord y)
  have hs : (H.support.filter fun x => ord x=6).Nonempty :=
    ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
  obtain ⟨v,hv,hmax⟩ := exists_max_image _ (fun x => x.degree) hs
  obtain ⟨hv,hq⟩ := mem_filter.mp hv
  have hs₁ : summit H=v.degree :=
    le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f:=fun x : Shape => x.degree) (mem_filter.mpr ⟨hv,hq⟩))
  rw [hs₁] at hpv
  have hn := cut_ne hv ((le_totalDegree hv).trans hb)
  have hcost := cut_cost hn d
  have hs := cut_flat hq (fun y hy hy' => hmax y (mem_filter.mpr ⟨hy,hy'⟩)) hu
  have hh := Nat.mul_le_mul_left v.degree hd
  by_cases hl : 10≤v.degree
  · omega
  have ht' : v 3≤1 := by
    rw [←Clipped.tag_eq]
    exact (Finset.le_sup (f:=Finsupp.weight Clipped.tag) hv).trans ht
  obtain ⟨y,hy⟩ := support_nonempty.mpr hn
  let R := (11-v.degree)/2
  let val := fun i => min (μ i) 7-(7-R)
  have hr := roots_bound (J:=univ) (μ:=val) hi (mem_support_iff.mp hy) (fun i _ =>
    line_coeff.mp (to_flat_dvd hs (drop v hq ht' (by omega) i)) y)
  have hv : R*262144 ≤ (∑ i,(7-μ i)) + ∑ i,val i := by
    have he : R*262144 = ∑ _i : ι,R := by simp [hc,Nat.mul_comm]
    rw [←sum_add_distrib,he]
    exact sum_le_sum (fun i _ => by unfold val R;omega)
  have he := Raw.ceiling d _ y hy
  unfold R at hv
  omega
theorem reserve7Odd (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hu : Raw.index H=6) (ht : Clipped.endWeight H≤1) (hb : H.totalDegree≤16)
    (hpv : summit H%2=1) (hd : 131071≤d) :
    1441781 ≤ (∑ i,(7-μ i)) + altitude d H := by
  apply budget7Odd hi hc hp hu ht hb hpv hd
  intro x hx h₃ hn i
  have hz := two_zero ht
  have hh := (hp i).divides
  rw [ord_eq] at hx
  rw [deg_eq] at hn ⊢
  unfold cut
  have cases := Aster71.CardCases19.pick6 (x 1) (x 2) (x 3) hx h₃
  rcases cases with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤6 := by omega
    interval_cases x 0
    · exact nc8b _ _ hu.le hz hh
    · exact nc75 _ _ hu.le hz hh
    · exact ncg3 _ _ hu.le hz hh
    · exact nc7X _ _ hu.le hz hh
    · exact ncf9 _ _ hu.le hz hh
    · exact nc7Q _ _ hu.le hz hh
    · exact ncf5 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤6 := by omega
    interval_cases x 0
    · exact nc8a _ _ hu.le hz hh
    · exact nc74 _ _ hu.le hz hh
    · exact ncg2 _ _ hu.le hz hh
    · exact nc7W _ _ hu.le hz hh
    · exact ncf8 _ _ hu.le hz hh
    · exact nc7P _ _ hu.le hz hh
    · exact ncf4 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤5 := by omega
    interval_cases x 0
    · exact nc79 _ _ hu.le hz hh
    · exact ncg5 _ _ hu.le hz hh
    · exact nc71 _ _ hu.le hz hh
    · exact ncg1 _ _ hu.le hz hh
    · exact nc7T _ _ hu.le hz hh
    · exact ncf7 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤5 := by omega
    interval_cases x 0
    · exact nc78 _ _ hu.le hz hh
    · exact ncg4 _ _ hu.le hz hh
    · exact nc70 _ _ hu.le hz hh
    · exact ncg0 _ _ hu.le hz hh
    · exact nc7S _ _ hu.le hz hh
    · exact ncf6 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤4 := by omega
    interval_cases x 0
    · exact nc77 _ _ hu.le hz hh
    · exact nc73 _ _ hu.le hz hh
    · exact nc7Z _ _ hu.le hz hh
    · exact nc7V _ _ hu.le hz hh
    · exact nc7R _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤3 := by omega
    interval_cases x 0
    · exact nc76 _ _ hu.le hz hh
    · exact nc72 _ _ hu.le hz hh
    · exact nc7Y _ _ hu.le hz hh
    · exact nc7U _ _ hu.le hz hh
end LineEight
end Triple
end Aster71.Contact
end
end SlopeRows
end
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Aster71.Contact.Triple
local notation "pd" => MvPolynomial.pderiv
open Bevel
variable{F G:Form k}
open Contact.Triple.LineEight
open Contact.Triple.SevenTen
private theorem nr74(q n:ℕ)(hq:590<q)(hl:3≤n)(hn:n≤12)
  (he:n%2=0∨n≤7):
  let κ:=10-max (10-n) ((15-n)/2)
  1754690≤(10-κ)*178286+(10-κ-1)*83858+n*(131071+q):=by
 intro κ
 unfold κ
 interval_cases n<;>omega
theorem Trace.nCH7(τ:Trace ρ fam D S)(g:Nonempty (Concrete k fam jets))
  (hh:PrimeCase fam jets R H)(hu:Raw.index H=7)
  (hb:H.totalDegree≤13)
  (hp:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (hD:590<D.natDegree):
  1754690≤(∑i,(10-μ i))+altitude (131071+D.natDegree) H:=by
 have pay (x:Shape) (hx:ord x=7) (hl:x.degree≤12) (ht:x.degree%2=0∨x 0=0)
   (hm:∀y∈H.support,ord y=7→y.degree≤x.degree+1)
   (hn:cut x H≠0)
   (h6:x.degree=7→ ∀(a b c d:ℕ),a+b+c+d=6→ b+2*c+3*d=7 →
    iter 0 a (iter 1 b (iter 2 c (iter 3 d H)))=0):
   1754690≤(∑i,(10-μ i))+altitude (131071+D.natDegree) H:=by
  have hs:=cut_affine7 hx hm hu
  have drop (i:I):=tenDrop _ _ hu.le hx hl ht h6 (hp i).divides
  have hr:=τ.collectWide7 g hh hu (affineCost7 hn hs) hn 10
   (10-max (10-x.degree) ((15-x.degree)/2)) 1
   (by omega) drop (fun i j _=>beyond7 hs (drop i) j)
  refine(nr74 _ _ hD ?_ hl ?_).trans hr
  · rw[deg_eq]
    rw[ord_eq] at hx
    omega
  · rw[deg_eq] at ht ⊢
    rw[ord_eq] at hx
    omega
 have hn:H≠0:=by intro hz;rw[hz] at hu;simp[Raw.index,weightedTotalDegree] at hu
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y=>ord y)
 have hs:(H.support.filter fun y=>ord y=7).Nonempty:=
  ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
 obtain⟨v,hv,hmax⟩:=exists_max_image _ (fun y=>y.degree) hs
 obtain⟨hv,hq⟩:=mem_filter.mp hv
 have hm (y:Shape) (hy:y∈H.support) (he:ord y=7):y.degree≤v.degree:=
  hmax y (mem_filter.mpr ⟨hy,he⟩)
 have hd:v.degree≤13:=(le_totalDegree hv).trans hb
 have hn':=cut_ne hv (by omega)
 by_cases hpar:v.degree%2=0
 · exact pay v hq (by omega) (Or.inl hpar)
    (fun y hy hz=>Nat.le_succ_of_le (hm y hy hz)) hn' (by intro;omega)
 by_cases h₀:0<v 0
 · let w:=v-Finsupp.single (0:Fin 4) 1
   have hw:w 0+1=v 0∧w 1=v 1∧w 2=v 2∧w 3=v 3:=by
    simp[w,Finsupp.single_apply];omega
   have hd':w.degree+1=v.degree:=by rw[deg_eq,deg_eq];omega
   have hi:ord w=7:=by rw[ord_eq] at hq ⊢;omega
   have hdiff:pd 0 (cut w H)=cut v H:=by
    unfold cut
    rw[←iter_more,hw.1,hw.2.1,hw.2.2.1,hw.2.2.2]
   have hn'':cut w H≠0:=fun hz=>hn' (by rw[←hdiff,hz,map_zero])
   exact pay w hi (by omega) (Or.inl (by omega))
    (fun y hy hz=>(hm y hy hz).trans hd'.ge) hn'' (by intro;omega)
 have hsmall:v.degree≤7:=by rw[ord_eq] at hq;rw[deg_eq];omega
 by_cases h6:∃y:Shape,ord y=7∧y.degree=6∧cut y H≠0
 · obtain⟨y,hy,hd,hn⟩:=h6
   exact pay y hy (by omega) (Or.inl (by omega))
    (fun z hz ho=>(hm z hz ho).trans (by omega)) hn (by intro;omega)
 refine pay v hq (by omega) (Or.inr (by omega))
  (fun y hy hz=>Nat.le_succ_of_le (hm y hy hz)) hn' ?_
 intro _ a b c d hdeg hord
 by_contra hne
 let y:Shape:=Finsupp.equivFunOnFinite.symm ![a,b,c,d]
 have hy:ord y=7:=by rw[ord_eq];exact hord
 have hdy:y.degree=6:=by rw[deg_eq];exact hdeg
 exact h6 ⟨y,hy,hdy,hne⟩
end Aster71.Swell
end
end
section
section FloorReserve590
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Aster71.Contact.Triple
local notation "pd" => MvPolynomial.pderiv
theorem Trace.nc6D(τ:Trace ρ fam D S)(g:Inlet ρ fam R E)
  (hh:PrimeCase fam jets R H)(hu:Raw.index H=6)
  (ht:Clipped.endWeight H=2)
  (hp:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (M:ℕ)(hm:7≤M)(hu':M≤8)(hb:H.totalDegree≤M+2)(hd₀:590<D.natDegree):
  (if M=7 then 1286416 else 1447102) ≤
   (∑i,(M-μ i))+altitude (131071+D.natDegree) H:=by
 have short:=τ.short
 by_cases hz:crest H=0
 case neg=>
  have:=τ.crest_reserve g hh hu hz hp M hu'
  split<;>omega
 let F:=pd 3 (pd 3 H)
 have hd:F.totalDegree≤M:=(degree_step 3 (degree_step 3 hb)).trans (by omega)
 by_cases hhigh:M-1≤F.totalDegree
 · have hh':=high_floor (grid_inj ρ) IRSProfile.card_index hp hu ht hz
    (show(pd 3 (pd 3 H)).totalDegree=F.totalDegree by rfl) (by omega) (by omega)
    (131071+D.natDegree)
   have ha:=sum_le_sum (s:=univ) (fun i _=>Nat.sub_le_sub_right hd (μ i))
   refine le_trans ?_ (hh'.trans (Nat.add_le_add_right ha _))
   have hv:=Nat.mul_le_mul (le_refl (131071+D.natDegree))
    (show M+1≤F.totalDegree+2 by omega)
   rw[Nat.mul_add,mul_comm _ M] at hv
   interval_cases M<;>split<;>omega
 have hl:F.totalDegree≤M-2:=by omega
 have hn:F≠0:=twice_ne ht
 have hw:Raw.index F≤0:=index_lo 3 (index_lo 3 hu.le)
 have hd:¬ H∣F:=by
  intro h
  have:=Raw.index_factor hn h
  omega
 obtain⟨table⟩:=g.table
 have hex:∃z∈fam.labels,eval (state ((fam.g z).map ρ)) F≠0:=by
  by_contra! he
  exact hh.high.not_ge (regular_section hh.toRich table.toSetup
   (full_box.mpr ⟨hl.trans (by omega:M-2≤251),hw.trans (by decide:0≤109)⟩)
   hd (fun z hz _ _=>he z hz)).le
 obtain⟨z,hz',hne⟩:=hex
 obtain⟨J,hc,hs⟩:=chosen ρ fam hz'
 have hdeg:=read_degree (P:=(fam.g z).map ρ) ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz')) F
 let v:=fun i=>if i∈J then μ i-2 else min (μ i-(M-2)) 2
 have hroot (i:I):localX (grid ρ i)^v i∣eval (state ((fam.g z).map ρ)) F:=by
  unfold v
  split
  next hi=>
   apply read_order (hs i hi)
   simpa only[Nat.sub_sub] using partial_drop (partial_drop (hp i).divides)
  have hdiv:lineX (grid ρ i)^min (μ i-(M-2)) 2∣F:=by
   by_cases h9:M≤μ i
   · rw[min_eq_right (by omega:2≤μ i-(M-2))]
     interval_cases M
     · exact crest_twice7 (hp i).divides h9 hu.le hz hl
     exact crest_twice8 (hp i).divides h9 hu.le hz hl
   by_cases h8:M-1≤μ i
   · rw[show min (μ i-(M-2)) 2=1 by omega,pow_one]
     exact crest_flat (hp i).divides (by omega:M-2≤μ i) (by omega) (by omega) hu.le hz hl
   rw[show min (μ i-(M-2)) 2=0 by omega,pow_zero]
   exact one_dvd _
  obtain⟨G,hG⟩:=hdiv
  rw[hG,map_mul,map_pow,lineX,eval_C]
  exact dvd_mul_right _ _
 have hr:=(roots_bound (J:=univ) (μ:=v) (grid_inj ρ) hne (fun i _=>hroot i)).trans hdeg
 have hsum:2*262144+(M-4)*178286≤(∑i,(M-μ i)) + ∑i,v i:=by
  have hu':(∑_:I,(2:ℕ))=2*262144:=by simp[IRSProfile.card_index]
  have hj:(∑i:I,if i∈J then M-4 else (0:ℕ))=(M-4)*178286:=by
   rw[←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,hc,smul_eq_mul,mul_comm]
  rw[←hu',←hj,←sum_add_distrib,←sum_add_distrib]
  exact sum_le_sum (fun i _=>by unfold v;split<;>omega)
 have he:altitude (131071+D.natDegree) F+2*(131071+D.natDegree) ≤
   altitude (131071+D.natDegree) H:=twice_height hn _
 split<;>omega
end Aster71.Swell
end
end FloorReserve590
section
section
end
section
section SpotBalance
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k][CharP k 2130706433]
 {b j m n:ℕ}{H:Form k}{x:Shape}{α β:k}
namespace Triple
open Aster71.Bevel
local notation "pd" => MvPolynomial.pderiv
private theorem triad_eliminate{T:Type} [CommRing T]{factor primary secondary witnessB witnessG:T}
  (hB:factor*primary+factor^2*(5*secondary)=factor^3*witnessB)(hG:factor^2*secondary=factor^3*witnessG):
  factor*primary=factor*(factor^2*(witnessB-5*witnessG)):=by
 linear_combination hB-5*hG
private theorem row_pair_eliminate{T:Type} [CommRing T]{factor primary secondary witnessG witnessU:T}
  (hG: -2*(primary+factor*(4*secondary))=factor^2*witnessG)(hU: -2*(factor*secondary)=factor^2*witnessU):
  2*primary=factor^2*(4*witnessU-witnessG):=by
 linear_combination 4*hU-hG
theorem small_extract(i:Coord)(hx:x i=n)(hn:n≤5)
  (hh:localX α^2∣(iter i n H).coeff (x-Finsupp.single i n)):
  localX α^2∣H.coeff x:=by
 have hy:(x-Finsupp.single i n)+Finsupp.single i n=x:=
  tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hx.ge)
 have hv:=congrArg (fun z:Shape=>z i) hy
 simp only[Finsupp.add_apply,Finsupp.single_eq_same] at hv
 have he:=iter_coeff_div i (y:=x-Finsupp.single i n) (n:=n) (by omega) hh
 rwa[hy] at he
private theorem front_A:
  1*triad α β H 5 6=lineX α*tube α β (iter 1 5 H) +
  lineX α^2*(5*tube α β (iter 0 1 (iter 1 4 H))):=by
 simp only[triad,term,Nat.reduceAdd,Nat.reduceSub,iter_zero,
  show Nat.choose 5 6=0 by decide,show Nat.choose 5 5=1 by decide,
  show Nat.choose 5 4=5 by decide,
  Nat.cast_zero,Nat.cast_ofNat,Nat.cast_one,zero_mul,one_mul,mul_zero,zero_add,add_zero]
private theorem front_B:
  1*triad α β H 4 6=lineX α^2*tube α β (iter 1 4 H):=by
 simp only[triad,term,Nat.reduceAdd,Nat.reduceSub,iter_zero,
  show Nat.choose 4 6=0 by decide,show Nat.choose 4 5=0 by decide,show Nat.choose 4 4=1 by decide,
  Nat.cast_zero,Nat.cast_ofNat,Nat.cast_one,zero_mul,one_mul,mul_zero,zero_add,add_zero]
private theorem back_A:
  pair α β H 4 4=tube α β (iter 1 4 H) +
  lineX α*(4*tube α β (iter 0 1 (iter 1 3 H))):=by
 simp only[pair,term,Nat.reduceAdd,Nat.reduceSub,iter_zero,
  show Nat.choose 4 4=1 by decide,show Nat.choose 4 3=4 by decide,
  Nat.cast_ofNat,Nat.cast_one,one_mul]
private theorem back_B:
  pair α β H 3 4=lineX α*tube α β (iter 1 3 H):=by
 simp only[pair,term,Nat.reduceAdd,Nat.reduceSub,iter_zero,
  show Nat.choose 3 4=0 by decide,show Nat.choose 3 3=1 by decide,
  Nat.cast_zero,Nat.cast_one,zero_mul,one_mul,zero_add]
private theorem back_zero(hn:n≤4):pair α β H n 6=0:=by
 simp only[pair,term,Nat.reduceAdd,Nat.choose_eq_zero_of_lt (by omega:n<6),
  Nat.choose_eq_zero_of_lt (by omega:n<5),Nat.cast_zero,zero_mul,mul_zero,add_zero]
private theorem front_cost(ho:Raw.index H≤6)
  (h:lineX α^m∣tube α β H)(hm:5≤m):lineX α^2∣tube α β (iter 1 5 H):=by
 obtain⟨B,hB⟩:=widebase (n:=5) ho h (by omega)
 obtain⟨G,hG⟩:=wide3 (n:=4) ho h (by omega)
 rw[front_A] at hB
 rw[front_B,iter_pd 1 0 4 H] at hG
 refine⟨B-5*G,?_⟩
 apply mul_left_cancel₀ (lineX_ne α)
 exact triad_eliminate hB hG
private theorem back_cost(ho:Raw.index H≤6)
  (h:lineX α^m∣tube α β H)(hm:5≤m):lineX α^2∣tube α β (iter 1 4 (pd 2 H)):=by
 obtain⟨G,hG⟩:=row1 (n:=4) ho h (by omega)
 obtain⟨U,hU⟩:=row13 (n:=3) ho h (by omega)
 rw[back_zero le_rfl,mul_zero,zero_add,back_A] at hG
 rw[back_zero (by decide:3≤4),mul_zero,zero_add,back_B,iter_pd 1 0 3 (pd 2 H)] at hU
 have hu:IsUnit (2:Form k):=by
  simpa only[Nat.cast_ofNat] using small_unit (k:=k) (n:=2) Dp Dp
 apply strip_unit hu
 exact⟨4*U-G,row_pair_eliminate hG hU⟩
theorem five_peak(ho:Raw.index H≤6)(hs:topSlope H≤10)
  (h:lineX α^m∣tube α β H)(hm:5≤m)
  (hx:x 1=5∨(x 1=4∧x 2=1)):
  localX α^2∣H.coeff x:=by
 have hk {F:Form k} {j:ℕ} (hf:topSlope F≤j) (n:ℕ):
   topSlope (iter 1 n F)≤j-2*n:=by
  induction n with
  | zero=>simpa only[iter_zero,mul_zero,Nat.sub_zero] using hf
  | succ n ih=>
   rw[iter_more]
   have he:=(weightedTotalDegree_pderiv_le_sub Aster71.Bevel.slope 1 (iter 1 n F)).trans
    (Nat.sub_le_sub_right ih _)
   rw[show Aster71.Bevel.slope 1=2 by decide] at he
   exact he.trans (by omega)
 rcases hx with hx | ⟨hx,hy⟩
 · apply small_extract 1 hx Dp
   apply line_coeff.mp
   apply LineEight.to_flat_dvd (β:=β) (hk hs 5)
   exact front_cost ho h hm
 · apply small_extract 2 hy Dp
   have he:(x-Finsupp.single (2:Coord) (1:ℕ):Shape) (1:Coord)=4:=by
    simp[Finsupp.tsub_apply,Finsupp.single_apply,hx]
   apply small_extract 1 he Dp
   have hl:topSlope (pd 2 H)≤8:=
    (weightedTotalDegree_pderiv_le_sub Aster71.Bevel.slope 2 H).trans
     ((Nat.sub_le_sub_right hs _).trans Dp)
   have ht:iter 2 1 H=pd 2 H:=rfl
   rw[ht]
   apply line_coeff.mp
   apply LineEight.to_flat_dvd (β:=β) (hk hl 4)
   exact back_cost ho h hm
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
theorem slope_five_peak(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hb:H.totalDegree=7)(hu:Raw.index H=6)(hs:topSlope H=10)
  (d:ℕ)(hd:131662≤d):
  1052116≤(∑i,(5-μ i))+altitude d H:=by
 have hn:H≠0:=by intro h;rw[h,totalDegree_zero] at hb;omega
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
  (fun y=>Finsupp.weight Aster71.Bevel.slope y)
 have ht:Finsupp.weight Aster71.Bevel.slope x=topSlope H:=he.symm
 have ha:x.degree≤7:=(le_totalDegree hx).trans hb.le
 have hw:ord x≤Raw.index H:=Finset.le_sup (f:=fun x:Shape=>ord x) hx
 have hz:=ht
 rw[slope_eq,deg_eq] at hz
 have he':=deg_eq x
 rw[ord_eq] at hw
 by_cases hdeg:6≤x.degree
 · refine le_trans (by decide:1052116≤262144+131662*6) ?_
   exact(Nat.add_le_add_left (Nat.mul_le_mul hd hdeg) 262144).trans
    (crest_bound hi hc hp hx ht (by omega:x 0<5) _)
 let v:=fun i=>if 5≤μ i then 2 else if 4≤μ i then 1 else (0:ℕ)
 have hv:2*262144≤(∑i,(5-μ i)) + ∑i,v i:=by
  have he:2*262144= ∑_i:ι,(2:ℕ):=by simp[hc]
  rw[←sum_add_distrib,he]
  exact sum_le_sum (fun i _=>by unfold v;split_ifs<;>omega)
 have hh:=roots_bound (J:=univ) (μ:=v) hi (mem_support_iff.mp hx) (fun i _=>by
  unfold v
  split
  · exact five_peak hu.le hs.le (hp i).divides (by omega) (by omega)
  split
  · rw[pow_one];exact peak_zero (hp i).divides hx ht (by omega)
  rw[pow_zero];exact one_dvd _)
 have hh':=Raw.ceiling d H x hx
 rw[show x.degree=5 by omega] at hh'
 omega
end Triple
end Aster71.Contact
end
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k][CharP k 2130706433]
 {b j m n:ℕ}{H:Form k}{x:Shape}{α β:k}
namespace Triple
open Aster71.Bevel
-- The sixth row for b=14 uses the minor from orders 12 and 11.
theorem two_rows_six(ho:Raw.index H≤6)(h:lineX α^m∣tube α β H)
  (hj:j≤6)(hm:j+5≤ m):
  lineX α^2∣tube α β (iter 0 j (iter 1 6 H)):=by
 by_cases h₅:j≤5
 · exact two_rows ho h h₅ hm
 have hj':j=6:=by omega
 subst j
 obtain⟨B,hB⟩:=rowbase (n:=12) ho h (by omega)
 obtain⟨G,hG⟩:=row3 (n:=11) ho h (by omega)
 simp only[pair,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,iter_zero,
  show Nat.choose 12 6=924 by decide,show Nat.choose 12 5=792 by decide,
  show Nat.choose 11 6=462 by decide,show Nat.choose 11 5=462 by decide,
  Nat.cast_zero,Nat.cast_ofNat,Nat.cast_one,zero_mul,one_mul] at hB hG
 apply strip_unit (small_unit (n:=924) Dp Dp)
 refine⟨7*B-12*G,?_⟩
 linear_combination 7*hB-12*hG
theorem six_coord_full(ho:Raw.index H≤6)(hs:topSlope H≤n+12)(hn:n≤6)
  (h:lineX α^m∣tube α β H)(hm:n+5≤m):lineX α^2∣iter 1 6 H:=by
 obtain⟨hi,hd⟩:=six_shape ho hs
 exact lift_dvd (β:=β) hi hd (by omega)
  (fun j hj=>two_rows_six ho h (by omega) (by omega))
theorem six_coeff_full(ho:Raw.index H≤6)(hs:topSlope H≤n+12)(hn:n≤6)
  (h:lineX α^m∣tube α β H)(hm:n+5≤m)(hx:x 1=6):
  localX α^2∣H.coeff x:=by
 have he:=six_coord_full ho hs hn h hm
 have hx':Finsupp.single (1:Coord) 6≤x:=Finsupp.single_le_iff.mpr hx.ge
 let y:=x-Finsupp.single 1 6
 have hy:y+Finsupp.single 1 6=x:=tsub_add_cancel_of_le hx'
 have h₆:y 1+6<2130706433:=by
  have hv:=congrArg (fun z:Shape=>z 1) hy
  simp only[Finsupp.add_apply,Finsupp.single_eq_same] at hv
  omega
 exact hy ▸ iter_coeff_div 1 h₆ (line_coeff.mp he y)
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
theorem slope_fourteen(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hb:H.totalDegree=b)(hu:Raw.index H=6)(hs:b+4≤topSlope H)
  (hl:7≤b)(hr:b≤14)(hm:b≤m+3)(d:ℕ)(hd:d≤262144):
  262144+d*(b-1)≤(∑i,(m-μ i))+altitude d H:=by
 by_cases hc13:b≤13
 · exact slope_seven hi hc hp hb hu hs hl hc13 hm d hd
 have hn:H≠0:=by intro h;rw[h,totalDegree_zero] at hb;omega
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
  (fun y=>Finsupp.weight Aster71.Bevel.slope y)
 have ht:Finsupp.weight Aster71.Bevel.slope x=topSlope H:=he.symm
 have ha:x.degree≤b:=(le_totalDegree hx).trans hb.le
 have hw:ord x≤Raw.index H:=Finset.le_sup (f:=fun x:Shape=>ord x) hx
 have hz:=ht
 rw[slope_eq,deg_eq] at hz
 have he':=deg_eq x
 rw[ord_eq] at hw
 by_cases hdeg:b-1≤x.degree
 · exact(Nat.add_le_add_left (Nat.mul_le_mul_left d hdeg) _).trans
    (crest_bound hi hc hp hx ht (by omega:x 0< m) _)
 have hx₁:x 1=6:=by omega
 have ht':topSlope H≤(b-8)+12:=by omega
 let v:=fun i=>if m≤μ i then 2 else if m-1≤μ i then 1 else (0:ℕ)
 have hv:2*262144≤(∑i,(m-μ i)) + ∑i,v i:=by
  have he:2*262144= ∑_i:ι,(2:ℕ):=by simp[hc]
  rw[←sum_add_distrib,he]
  exact sum_le_sum (fun i _=>by unfold v;split_ifs<;>omega)
 have hh:=roots_bound (J:=univ) (μ:=v) hi (mem_support_iff.mp hx) (fun i _=>by
  unfold v
  split
  · exact six_coeff_full hu.le ht' (by omega) (hp i).divides (by omega) hx₁
  split
  · rw[pow_one];exact peak_zero (hp i).divides hx ht (by omega)
  rw[pow_zero];exact one_dvd _)
 have hh':=Raw.ceiling d H x hx
 rw[show b-1=x.degree+1 by omega,mul_add,mul_one]
 omega
end Triple
end Aster71.Contact
end
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Aster71.Contact.Triple
local notation "pd" => MvPolynomial.pderiv
open Bevel
variable{F G:Form k}{α β:k}
open Contact.Triple.LineEight
private theorem quad_first(hu:Raw.index H≤6)(hp:lineX α^m∣tube α β H):
  lineX α^(min m 8-7) ∣
   tube α β (iter 0 7 (iter 2 3 H)):=by
 by_cases hm:8≤ m
 · rw[show min m 8-7=1 by omega,pow_one]
   have hr:Raw.index (iter 2 3 H)≤0:=index_lo 2 (index_lo 2 (index_lo 2 hu))
   have he:=(Aster71.Contact.Triple.edge hp (n:=7) hm Dp hu).1 7 le_rfl
   have hh:=(at_top hr (n:=7) Dp Dp).mp he
   simpa only[Nat.sub_zero,iter_zero] using hh
 rw[show min m 8-7=0 by omega,pow_zero]
 exact one_dvd _
private theorem quad_extra(hr:Raw.index F≤0)
  (hp:lineX α^m∣tube α β F)(hz:iter 0 (n+1) F=0)(j:ℕ):
  lineX α^(m-n)∣tube α β (iter 0 j F):=by
 by_cases hj:j≤n
 · exact(pow_dvd_pow _ (Nat.sub_le_sub_left hj m)).trans (flat_jet_iter hr hp j)
 obtain⟨l,hl⟩:=Nat.exists_eq_add_of_le (show n+1≤j by omega)
 have hzero:iter 0 j F=0:=by
  rw[hl,add_comm]
  unfold iter at hz ⊢
  rw[Function.iterate_add_apply,hz]
  exact iter_null l
 rw[hzero,map_zero]
 exact dvd_zero _
private theorem quad_nonzero(hu:Raw.index H=6)(hb:H.totalDegree≤11)
  (hq:Bevel.topPair H=3):iter 2 3 H≠0:=by
 have hn:H≠0:=by intro hz;rw[hz] at hu;simp[Raw.index,weightedTotalDegree] at hu
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
  (fun y=>Finsupp.weight DoubleCut.tag y)
 have ht:Finsupp.weight DoubleCut.tag x=3:=he.symm.trans hq
 have hw:ord x≤Raw.index H:=Finset.le_sup (f:=fun y:Shape=>ord y) hx
 rw[DoubleCut.tag_eq] at ht
 rw[ord_eq] at hw
 have hne:=cut_ne hx ((le_totalDegree hx).trans (hb.trans Dp))
 unfold cut at hne
 rw[show x 1=0 by omega,show x 2=3 by omega,show x 3=0 by omega,iter_zero,iter_zero] at hne
 exact iter_source 0 hne
private theorem quad_step(h:HugeStep H F b 0)(j:ℕ):
  HugeStep H (iter 0 j F) (b+j) 0:=by
 induction j with
 | zero=>exact h
 | succ j ih=>
  rw[iter_more]
  exact ih.step 0
private theorem quad_zero(p q:ℕ)(h:iter 0 (p+q) F=0):
  iter 0 p (iter 0 q F)=0:=by
 unfold iter at h ⊢
 rw[Function.iterate_add_apply] at h
 exact h
theorem Trace.quad_eight3(τ:Trace ρ fam D S)(g:Inlet ρ fam R E)
  (hh:PrimeCase fam jets R H)(hu:Raw.index H=6)
  (_ht:Clipped.endWeight H=2)
  (hp:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (hb:H.totalDegree≤11)(hq:Bevel.topPair H=3)(hd:590<D.natDegree):
  1492000≤(∑i,(8-μ i))+altitude (131071+D.natDegree) H:=by
 let F:=iter 2 3 H
 have h0:HugeStep H F 3 0:=by
  unfold F
  rw[iter_more 2 2,iter_more 2 1,iter_more 2 0,iter_zero]
  exact(((HugeStep.start hu (hb.trans Dp)).step 2).step 2).step 2
 have h3:=quad_step h0 3
 have h5:=quad_step h0 5
 have h7:=quad_step h0 7
 by_cases hn7:iter 0 7 F≠0
 · have hv:=τ.collectWide g hh hu (HugeStep.base (n:=8) h7) hn7 8 7 1
    Dp (fun i=>quad_first hu.le (hp i).divides) (by
     intro i j _
     rw[show min (μ i) 8-7-1=0 by omega,pow_zero]
     exact one_dvd _)
   apply le_trans _ hv
   clear * - hd
   omega
 replace hn7:=not_ne_iff.mp hn7
 by_cases hn5:iter 0 5 F≠0
 · have drop (i:I):lineX (grid ρ i)^(min (μ i) 8-6) ∣
     tube (grid ρ i) (word ρ fam i) (iter 0 5 F):=by
    unfold F
    rw[iter_more 0 4,iter_more 0 3,iter_more 0 2,iter_more 0 1,iter_more 0 0,iter_zero,iter_more 2 2,iter_more 2 1,iter_more 2 0,iter_zero]
    exact QuadJ.force8_00000222 _ _ hu.le (hp i).divides
   have hv:=τ.collectWide g hh hu (HugeStep.base (n:=6) h5) hn5 8 6 1
    Dp drop (fun i j _=>quad_extra (n:=1) h5.index (drop i) (quad_zero 2 5 hn7) j)
   apply le_trans _ hv
   clear * - hd
   omega
 replace hn5:=not_ne_iff.mp hn5
 by_cases hn3:iter 0 3 F≠0
 · have drop (i:I):lineX (grid ρ i)^(min (μ i) 8-5) ∣
     tube (grid ρ i) (word ρ fam i) (iter 0 3 F):=by
    unfold F
    rw[iter_more 0 2,iter_more 0 1,iter_more 0 0,iter_zero,iter_more 2 2,iter_more 2 1,iter_more 2 0,iter_zero]
    exact QuadJ.force8_000222 _ _ hu.le (hp i).divides
   have hv:=τ.collectWide g hh hu (HugeStep.base (n:=4) h3) hn3 8 5 1
    Dp drop (fun i j _=>quad_extra (n:=1) h3.index (drop i) (quad_zero 2 3 hn5) j)
   apply le_trans _ hv
   clear * - hd
   omega
 replace hn3:=not_ne_iff.mp hn3
 have hn0:F≠0:=quad_nonzero hu hb hq
 have drop (i:I):lineX (grid ρ i)^(min (μ i) 8-3) ∣
    tube (grid ρ i) (word ρ fam i) F:=by
  unfold F
  rw[iter_more 2 2,iter_more 2 1,iter_more 2 0,iter_zero]
  exact QuadJ.force8_222 _ _ hu.le (hp i).divides
 have hv:=τ.collectWide g hh hu (HugeStep.base (n:=1) h0) hn0 8 3 2
  Dp drop (fun i j _=>quad_extra (n:=2) h0.index (drop i) hn3 j)
 apply le_trans _ hv
 clear * - hd
 omega
end Aster71.Swell
end
end SpotBalance
end
end
set_option maxHeartbeats 3100000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Clipped Bevel
open Aster71.Contact.Triple
open Aster71.Step14
open Aster71.Contact.Triple.LineEight
variable{f:Info}{x:Bevel.Window}{sheet:Aster71.Step14.Sheet}
def na7V(ρ:K →+* k)(fam:Family)(E:Type)[Field E]
  [Algebra (Polynomial k) E](H:Form k):=
 1<(fam.labels.filter (fun z=>
  ¬ eval (fieldJet E ρ fam z) (MvPolynomial.map (algebraMap (Polynomial k) E) H)=0)).card
theorem Trace.nD0Z(τ:Trace ρ fam D S)(q:ℕ)
  (hs:na7V ρ fam E H)
  (hp:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i)):
  2*q*178286-131994≤(∑i,((q-μ i)+(q-1-μ i))) +
   (altitude (131071+D.natDegree) H+altitude (131071+D.natDegree) H):=by
 unfold na7V at hs
 obtain⟨z,hz,z',hz',hne⟩:=Finset.one_lt_card.mp hs
 obtain⟨hz,hn⟩:=mem_filter.mp hz
 obtain⟨hz',hn'⟩:=mem_filter.mp hz'
 obtain⟨J,hc,hJ⟩:=chosen ρ fam hz
 obtain⟨V,hc',hV⟩:=chosen ρ fam hz'
 have hf (z:K) (hz:z∈fam.labels):
   ((fam.g z).map ρ).natDegree≤131071+D.natDegree:=
  (Polynomial.natDegree_map_le ..).trans (τ.fits z hz)
 have hpair:(J ∩ V).card≤131994:=by
  have hne':(fam.g z).map ρ≠(fam.g z').map ρ:=
   fun he=>fam.distinct hz hz' hne ((Polynomial.map_injective _ ρ.injective) he)
  have hx:(J ∩ V).card≤((fam.g z).map ρ-(fam.g z').map ρ).natDegree:=by
   apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
    (sub_ne_zero.mpr hne') (grid_inj ρ).injOn
   intro i hi
   rw[Polynomial.eval_sub,hJ i (mem_inter.mp hi).1,hV i (mem_inter.mp hi).2,sub_self]
  have hd:=hx.trans ((Polynomial.natDegree_sub_le ..).trans (max_le (hf z hz) (hf z' hz')))
  have:=τ.tight
  omega
 have short (w:K) (hw:w∈fam.labels)
   (hnw:eval (jets w) (toE H)≠0)
   (A:Finset I)(ha:A.card=178286)
   (hsw:∀i∈A,((fam.g w).map ρ).eval (grid ρ i)=word ρ fam i):
   q*178286≤(∑i∈A,(q-μ i))+altitude (131071+D.natDegree) H:=by
  have hn:eval (state ((fam.g w).map ρ)) H≠0:=fun he=>hnw (read_zero.mpr he)
  have hr:=(roots_bound (J:=A) (μ:=μ) (grid_inj ρ) hn
   (fun i h=>read_order (hsw i h) (hp i).divides)).trans (read_degree (hf w hw) H)
  have h:=sum_shortfall A μ 1 q
  simp only[ha,one_mul] at h
  exact h.trans (Nat.add_le_add_left hr _)
 have h₁:=short z hz hn J hc hJ
 have h₂:=short z' hz' hn' V hc' hV
 have hU:(∑i∈J ∪ V,(q-μ i))≤ ∑i,(q-μ i):=
  sum_le_univ_sum_of_nonneg (fun i=>Nat.zero_le _)
 have hI:(∑i∈J ∩ V,(q-μ i))≤(∑i,(q-1-μ i))+131994:=by
  refine le_trans (show(∑i∈J ∩ V,(q-μ i)) ≤
   ∑i∈J ∩ V,((q-1-μ i)+1) from sum_le_sum fun _ _=>by omega) ?_
  rw[sum_add_distrib,sum_const,smul_eq_mul,mul_one]
  exact Nat.add_le_add (sum_le_univ_sum_of_nonneg (fun _=>Nat.zero_le _)) hpair
 have hu:=Finset.sum_union_inter (f:=fun i=>q-μ i) (s₁:=J) (s₂:=V)
 rw[sum_add_distrib]
 clear * - h₁ h₂ hU hI hu
 omega
structure Means(ρ:K →+* k) (fam:Family) (E:Type) [Field E]
  [Algebra (Polynomial k) E](H:Form k)(f:Info):Prop where
 money:Affine.budget (Affine.lane f.lane) H.totalDegree (Raw.index H)<(hits fam (fieldJet E ρ fam) H).card
 spare:f.gap=1→na7V ρ fam E H
theorem Trace.grant(τ:Trace ρ fam D S)(g:Inlet ρ fam R E)
  (hh:PrimeCase fam jets R H)(hf:Means ρ fam E H f)
  (hd:590<D.natDegree)(hb:f.b=H.totalDegree)(hu:f.u=Raw.index H)
  (hs:topSlope H=f.b+j)
  (hD:f.family=2→ Clipped.endWeight H=2)
  (hpair:f.family=2→Bevel.topPair H=f.r)
  (hpairL:f.family=1→Bevel.topPair H=f.r)
  (hL:f.family=1→Raw.index H=6∧Clipped.endWeight H≤1)
  (hcre:f.family=0→3≤f.parity →
   ∃y∈H.support,Finsupp.weight Aster71.Bevel.slope y=topSlope H∧y.degree=f.parity)
  (hE:f.parity=1→f.b≤13∧summit H%2=0)
  (hO:f.parity=2→f.b≤13∧summit H%2=1)
  (hp:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i)):
  (f.fund j).met (altitude (131071+D.natDegree) H) D.natDegree μ:=by
 intro M
 by_cases h23:23≤M
 · simp only[Info.fund,Info.common,Vault.work,Vault.level,if_pos h23]
   split
   next hc=>
    exact(τ.nD0Z (Vault.pairOrder M) (hf.spare hc) hp).trans (Nat.le_add_right ..)
   exact Nat.zero_le _
 by_cases h22:M=22
 · subst M
   simp only[Info.fund,Vault.work,Vault.level,if_neg h23,if_pos rfl,if_true]
   split
   next hc=>
    obtain⟨hi,ht⟩:=hL hc.1
    obtain⟨hl,hv⟩:=hO hc.2.1
    rw[show f.depth j 22=22 from by simp[Info.depth]]
    exact τ.oddTwentyTwo g hh hi ht (by omega) hp hv (by omega) τ.tight
   exact Nat.zero_le _
 by_cases h21:M=21
 · simp only[Info.fund,Vault.work,Vault.level,if_neg h23,if_neg h22,if_pos h21]
   subst M
   split
   next hc=>
    obtain⟨hi,ht⟩:=hL hc.1
    obtain⟨hl,hv⟩:=hE hc.2
    have h8:=plusReserve8' (grid_inj ρ) IRSProfile.card_index hp hi ht (by omega) hv τ.positive
    have h10:=τ.evenTen g hh hi ht (by omega) hp hv
    rw[show f.depth j 21=12 from by simp[Info.depth],Finset.sum_add_distrib]
    change 3418936≤((∑i,(8-μ i)) + ∑i,(10-μ i)) +
     (altitude (131071+D.natDegree) H+altitude (131071+D.natDegree) H)+12*(923-D.natDegree)
    change 1572860+4*D.natDegree≤(∑i,(8-μ i))+altitude (131071+D.natDegree) H at h8
    clear * - h8 h10
    omega
   exact Nat.zero_le _
 by_cases h20:M=20
 · simp only[Info.fund,Vault.work,Vault.level,if_neg h23,if_neg h22,if_neg h21,if_pos h20]
   subst M
   split
   next hc=>
    obtain⟨hi,ht⟩:=hL hc.1
    obtain⟨hl,hv⟩:=hO hc.2
    have h₀:131071≤131071+D.natDegree:=Nat.le_add_right ..
    have h7:=reserve7 (grid_inj ρ) IRSProfile.card_index hp hi ht (by omega) h₀
    have h9:=plusReserve9 (grid_inj ρ) IRSProfile.card_index hp hi ht (by omega) hv h₀
    apply le_trans _ (Nat.le_add_right ..)
    rw[Finset.sum_add_distrib]
    change 3014633≤((∑i,(7-μ i)) + ∑i,(9-μ i)) +
     (altitude (131071+D.natDegree) H+altitude (131071+D.natDegree) H)
    change 1310710≤(∑i,(7-μ i))+altitude (131071+D.natDegree) H at h7
    change 1703923≤(∑i,(9-μ i))+altitude (131071+D.natDegree) H at h9
    clear * - h7 h9
    omega
   exact Nat.zero_le _
 by_cases h19:M=19
 · simp only[Info.fund,Vault.work,Vault.level,if_neg h23,if_neg h22,if_neg h21,if_neg h20,if_pos h19]
   subst M
   split
   next hc=>
    have hq:Bevel.topPair H=3:=(hpair hc.1).trans hc.2.2.1
    rw[show f.depth j 19=22 from by simp[Info.depth]]
    exact τ.quadNineteen (by omega:Raw.index H=6) hq (by omega) hp τ.tight
   exact Nat.zero_le _
 by_cases h17:M=17
 · simp only[Info.fund,Vault.work,Vault.level,if_neg h23,if_neg h22,if_neg h21,if_neg h20,if_neg h19,if_pos h17]
   subst M
   split
   next hc=>
    obtain⟨hi,ht⟩:=hL hc.1
    obtain⟨hl,hv⟩:=hE hc.2.1
    rw[show f.depth j 17=22 from by simp[Info.depth]]
    exact τ.evenBoost g hh hi ht (by omega) hp hv τ.tight
   exact Nat.zero_le _
 by_cases h16:M=16
 · simp only[Info.fund,Vault.work,Vault.level,if_neg h23,if_neg h22,if_neg h21,if_neg h20,if_neg h19,if_neg h17,if_pos h16]
   subst M
   split
   next hc=>
    obtain⟨hi,ht⟩:=hL hc.1
    obtain⟨hl,hv⟩:=hO hc.2.1
    have hq:Bevel.topPair H=3:=(hpairL hc.1).trans hc.2.2.2
    rw[show f.depth j 16=22 from by simp[Info.depth]]
    exact τ.oddSixteen g hh hi ht hq (by omega) hp hv τ.tight
   exact Nat.zero_le _
 by_cases h15:M=15
 · simp only[Info.fund,Vault.work,Vault.level,if_neg h23,if_neg h22,if_neg h21,if_neg h20,if_neg h19,if_neg h17,if_neg h16,if_pos h15]
   subst M
   split
   next hc=>
    obtain⟨hi,ht⟩:=hL hc.1
    obtain⟨hl,hv⟩:=hO hc.2.1
    rw[show f.depth j 15=22 from by simp[Info.depth]]
    exact τ.oddFifteen g hh hi ht (by omega) hp hv (by omega) τ.tight
   exact Nat.zero_le _
 by_cases h18:M=18
 · simp only[Info.fund,Vault.work,Vault.level,if_neg h23,if_neg h22,if_neg h21,if_neg h20,if_neg h19,if_neg h17,if_neg h16,if_neg h15,if_pos h18]
   subst M
   split
   next hc=>
    have hq:Bevel.topPair H=2:=(hpair hc.1).trans hc.2.2.2.1
    rw[show f.depth j 18=22 from by simp[Info.depth]]
    exact τ.nineScalar g hh (by omega) (hD hc.1) hp (by omega) hq (by omega) hd τ.tight
   exact Nat.zero_le _
 simp only[Info.fund,max_le_iff,Vault.work,Vault.level,if_neg h23,if_neg h22,if_neg h21,if_neg h20,if_neg h19,if_neg h17,if_neg h16,if_neg h15,if_neg h18]
 have h₀:131071≤131071+D.natDegree:=Nat.le_add_right ..
 constructor
 · apply le_trans _ (Nat.le_add_right ..)
   unfold Info.common
   rw[if_neg h23]
   split
   next hv=>
    have ht:=hf.spare hv
    unfold na7V at ht
    obtain⟨z,hm,_,_,_⟩:=Finset.one_lt_card.mp ht
    obtain⟨hz,hz'⟩:=mem_filter.mp hm
    obtain⟨J,hc,hs'⟩:=chosen ρ fam hz
    exact Bevel.unmarked (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz))
     hs' hc hp (fun he=>hz' (read_zero.mpr he)) M
   exact Nat.zero_le _
 split
 next h₂=>
  rw[max_le_iff]
  constructor
  · unfold Info.double
    split
    next hc=>
     obtain⟨hu₆,hgap,hb',hr,hg,hm⟩:=hc
     subst M
     have hq:Bevel.topPair H=2:=(hpair h₂).trans hr
     rw[show f.depth j 9=12 from by simp[Info.depth,h₂,hu₆,hgap,hb',hr,hg]]
     exact τ.quadTwelve g hh (by omega) (by omega) hq.le (by omega) (hD h₂) hp τ.tight
    split
    next hc=>
     obtain⟨hu₆,hgap,hb',hr,hg,hm⟩:=hc
     subst M
     have hq:Bevel.topPair H=2:=(hpair h₂).trans hr
     rw[show f.depth j 10=13 from by simp[Info.depth,h₂,hu₆,hgap,hb',hr,hg]]
     exact τ.quadThirteen g hh (by omega) (by omega) hq.le (by omega) (hD h₂) hp τ.tight
    split
    next hc=>
     obtain⟨hu₆,hgap,hb',hr,hg,hm⟩:=hc
     subst M
     have hq:Bevel.topPair H=3:=(hpair h₂).trans hr
     rw[show f.depth j 12=15 from by simp[Info.depth,h₂,hu₆,hgap,hb',hr,hg]]
     exact τ.quadSixteen g hh (by omega) (by omega) (by omega) hp τ.tight
    apply le_trans _ (Nat.le_add_right ..)
    split
    next h=>
     have:M=7:=h.2.2
     subst M
     exact τ.quadSevenReserve g hh (by omega) (hD h₂) hp 7 Dp Dp (by omega) hd
    split
    next h=>
     have:M=8:=h.2.2
     subst M
     exact τ.quadSevenReserve g hh (by omega) (hD h₂) hp 8 Dp Dp (by omega) hd
    split
    next h=>
     have:M=10:=h.2.2
     subst M
     exact τ.nCH7 g.table hh (by omega) (by omega) hp hd
    split
    next h=>
     have:M=8:=h.2.2.2.2
     subst M
     have hq:Bevel.topPair H=2:=(hpair h₂).trans h.2.2.1
     exact τ.eightBasis g hh (by omega) (hD h₂) hp (by omega) hq (by omega) hd
    split
    next h=>
     have:M=7:=h.2.2
     subst M
     exact τ.nc6D g hh (by omega) (hD h₂) hp 7 Dp Dp (by omega) hd
    split
    next h=>
     have:M=8:=h.2.2.2
     subst M
     have hq:Bevel.topPair H=3:=(hpair h₂).trans h.2.2.1
     exact τ.quad_eight3 g hh (by omega) (hD h₂) hp (by omega) hq hd
    split
    next h=>
     have:M=8:=h.2.2
     subst M
     exact τ.nc6D g hh (by omega) (hD h₂) hp 8 Dp Dp (by omega) hd
    exact Nat.zero_le _
  apply le_trans _ (Nat.le_add_right ..)
  split
  next hu₆=>
   unfold Info.slope
   split
   next hv=>
    have hx:=slope_fourteen (m:=M) (grid_inj ρ) IRSProfile.card_index hp hb.symm
     (by omega) (by omega) hv.1 hv.2.1 (by omega) (131071+D.natDegree) (by have:=τ.tight;omega)
    rw[Nat.mul_comm (131071+D.natDegree)] at hx
    have hd':131662≤131071+D.natDegree:=by omega
    exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hd') _) hx
   exact Nat.zero_le _
  exact Nat.zero_le _
 split
 next h₁=>
  obtain⟨hi,ht⟩:=hL h₁
  rw[max_le_iff,max_le_iff]
  refine⟨?_,?_,?_⟩
  · apply le_trans _ (Nat.le_add_right ..)
    unfold Info.linear
    split_ifs with hl he he' he''
    · subst M
      exact reserve7 (grid_inj ρ) IRSProfile.card_index hp hi ht (by omega) h₀
    · subst M
      exact reserve8 (grid_inj ρ) IRSProfile.card_index hp hi ht (by omega) h₀
    · subst M
      exact reserve9 (grid_inj ρ) IRSProfile.card_index hp hi ht (by omega) h₀
    · exact Nat.zero_le _
    exact Nat.zero_le _
  · unfold Info.summit
    split
    next he=>
     obtain⟨hl,hv⟩:=hE he
     split
     next h5=>
      have:M=5:=h5.2.2
      subst M
      exact(slope_five_peak (grid_inj ρ) IRSProfile.card_index hp (by omega) hi
       (by omega) (131071+D.natDegree) (by omega)).trans (Nat.le_add_right ..)
     split_ifs with ha ha'
     · subst M
       have hv':=plusReserve8' (grid_inj ρ) IRSProfile.card_index hp hi ht (by omega) hv τ.positive
       rw[show f.depth j 8=4 from by simp[Info.depth,h₁,he]]
       apply le_trans _ (Nat.add_le_add_right hv' (4*(923-D.natDegree)))
       omega
     · subst M
       have hno:¬(f.family=1∧f.parity=2∧(10:ℕ)=10):=by omega
       rw[Info.depth,if_neg hno,if_pos ⟨h₁,he,rfl⟩]
       exact τ.evenTen g hh hi ht (by omega) hp hv
     exact Nat.zero_le _
    split
    next ho=>
     obtain⟨hl,hv⟩:=hO ho
     split
     next h=>
      subst M
      exact(reserve7Odd (grid_inj ρ) IRSProfile.card_index hp hi ht (by omega) hv h₀).trans
       (Nat.le_add_right ..)
     split_ifs with ha ha'
     · subst M
       exact(plusReserve9 (grid_inj ρ) IRSProfile.card_index hp hi ht (by omega) hv h₀).trans (Nat.le_add_right ..)
     · subst M
       rw[Info.depth,if_pos ⟨h₁,ho,rfl⟩]
       exact τ.oddTen g hh hi ht (by omega) hp hv
     exact Nat.zero_le _
    exact Nat.zero_le _
  · apply le_trans _ (Nat.le_add_right ..)
    unfold Info.slope
    split
    next hv=>
     have hx:=slope_fourteen (m:=M) (grid_inj ρ) IRSProfile.card_index hp hb.symm hi
      (by omega) hv.1 hv.2.1 (by omega) (131071+D.natDegree) (by have:=τ.tight;omega)
     rw[Nat.mul_comm (131071+D.natDegree)] at hx
     have hd':131662≤131071+D.natDegree:=by omega
     exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hd') _) hx
    exact Nat.zero_le _
 apply le_trans _ (Nat.le_add_right ..)
 unfold Info.crest
 split
 next hc=>
  obtain⟨y,hy,ht,hdeg⟩:=hcre hc.1 hc.2.1
  have hzero:y 0<M:=by
   have hv:=hc.2.2
   clear * - hv ht hs hdeg
   rw[slope_eq,deg_eq] at ht
   rw[deg_eq] at hdeg
   omega
  have hx:=crest_bound (grid_inj ρ) IRSProfile.card_index hp hy ht hzero (131071+D.natDegree)
  rw[hdeg,Nat.mul_comm (131071+D.natDegree)] at hx
  exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h₀) _) hx
 exact Nat.zero_le _
end Aster71.Swell
end
end
section
set_option maxHeartbeats 3100000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.SlopeTrim
open Contact Bevel Banner MvPolynomial Finset Module Swell
open Layers Raw Census Koala73.Geometry Koala73.Loom
open scoped Classical
variable{a b w y g t l:ℕ}
variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial (Fin 4) E →ₐ[E] L}{H:MvPolynomial (Fin 4) E}
theorem widen_plain{A:FrameBounds}:
  roof φ l A Banner.scale t≤Banner.roof φ l A.degree A.index t:=by
 refine palette_mono le_rfl (Submodule.map_mono ?_)
 intro F hF
 refine Banner.tail_mem.mpr fun x hx=> ?_
 obtain⟨ha,hw,_,_,_,ht⟩:=mem_strip.mp (mem_box.mp hF x hx)
 exact Banner.strip_mem.mpr ⟨ha,hw,ht⟩
theorem plain_ord(x:Shape):Finsupp.weight Banner.scale x≤Contact.ord x:=by
 change Banner.tail x≤Contact.ord x
 rw[Banner.tail_eq,Contact.ord_eq]
 omega
namespace FiveOrder
theorem direct(ha:w≤a)(hy:y≤a-w)(hY:2*y≤w)
  (ha':w-5≤a-b)(hy':y+g-5≤a-b-(w-5))(hY':2*(y+g-5)≤w-5)
  (hw:5≤w)(hd:b≤a)(hg:5≤y+g)(hp:principal φ H)(hh:H≠0)
  (hf:FrameBounds.allows ⟨a,w,w,w,a+w-y⟩ H)
  (hdg:H.totalDegree=b)(hind:idx H=5)(hZ:Clipped.endWeight H≤5)
  (hP:Bevel.topPair H≤5)(hS:Bevel.topSlope H=b+g)(hT:Banner.width H=5):
  (plan a w b y g).Sound (increment ⟨a,w,w,w,a+w-y⟩
   (FrameBounds.residual ⟨a,w,w,w,a+w-y⟩ H) Banner.scale 5):=by
 have hm:=row_order (ω:=Banner.scale) hp hh hf
 change ∀t,(row _ _ (Banner.width H) t).card≤_ at hm
 have hs:a+w-y-(b+g)=a-b+(w-5)-(y+g-5):=by omega
 simp only[FrameBounds.residual,hdg,hind,hS,hT,hs] at hm ⊢
 exact sound ha hy hY le_rfl le_rfl ha' hy' hY'
  (Nat.sub_le_sub_left hZ w) (Nat.sub_le_sub_left hP w) hm
end FiveOrder
end Aster71.SlopeTrim
end
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Clipped Bevel
open Aster71.Contact.Triple
open Aster71.Step14
open Aster71.Contact.Triple.LineEight
variable{f:Info}{x:Bevel.Window}{sheet:Aster71.Step14.Sheet}
abbrev data14(H:Form k) (r fam gap parity:ℕ):Info:=
 ⟨H.totalDegree,Raw.index H,r,fam,gap,parity⟩
theorem Means.standard(hh:PrimeCase fam jets R H)(he:f.gap=0):
  Means ρ fam E H f:=by
 refine⟨?_,by omega⟩
 simpa only[Info.lane,he,show(2:ℕ)≠0 by decide,Affine.lane,Affine.budget,
  if_neg (show(0:ℕ)≠2 by decide),show(31:ℕ)%2=1 by decide,if_true,
  show(30:ℕ)≤31 by decide] using hh.large
theorem nv4b(hb:14≤b)(ht:b≤15):
  569250000000000*firstCost (↑(b-1:ℕ)) 5+discard b 7≤((264939999999999998:ℕ):ℚ):=by
 have h:569250000000000*180*(6*(b-1)*5^2)+Tests.fee b 7 b 7 ≤
   720*264939999999999998+569250000000000*180*(3*5^3):=by
  interval_cases b<;>decide+kernel
 have hh:=graph_cleared h
 push_cast at hh
 unfold firstCost
 norm_num at hh ⊢
 exact hh
theorem nB35(g:Inlet ρ fam R E)(hh:PrimeCase fam jets R H)
  (hu:Raw.index H=7)(hb:14≤H.totalDegree)(ht:H.totalDegree≤15)
  (hsize:264939999999999998<(hits fam jets H).card)
  (he:Clipped.endWeight H≤1)(hd:pderiv 2 (pderiv 3 (toE H))=0):False:=by
 obtain⟨table⟩:=g.table
 have he':Clipped.endWeight (toE H)≤1:=(Clipped.base_top _).le.trans he
 have hf:=hh.full.graph_countC_five table (hh.toAtom.short g.seed)
  (show Raw.index H=5+2 from hu) (show H.totalDegree-1≤17 by omega)
  (by decide) (by decide) he' hd (by omega) (by omega)
  (show firstCost (↑(H.totalDegree-1:ℕ)) 5≤firstCost (↑(H.totalDegree-1:ℕ)) 5 from le_rfl)
 rw[hu] at hf
 apply hsize.not_ge
 exact(Nat.cast_le (α:=ℚ)).mp (hf.trans (by simpa only[Nat.cast_ofNat] using nv4b hb ht))
theorem Trace.nu4R{gap p:ℕ}(τ:Trace ρ fam D S)(g:Inlet ρ fam R E)
  (hh:PrimeCase fam jets R H)(hd:590<D.natDegree)
  (hgate:floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H))
  (hcase:(Raw.index H=5∧H.totalDegree=15)∨(Raw.index H=7∧14≤H.totalDegree∧H.totalDegree≤17))
  (ht:Clipped.endWeight H≤1)
  (hw:3≤Banner.width (toE H)∧Banner.width (toE H)≤6)
  (hs:topSlope H=H.totalDegree+j)
  (hm:Means ρ fam E H (data14 H r 0 gap p))
  (hp₀:p=0∨3≤p)
  (hcre:3≤p→ ∃y∈H.support,Finsupp.weight slope y=topSlope H∧y.degree=p)
  (hc:sheet.check (data14 H r 0 gap p) j x=true)
  (hl:x.lower≤altitude (131071+D.natDegree) H)
  (hr:altitude (131071+D.natDegree) H≤x.upper):False:=by
 obtain⟨htest,hcut,_,hwin⟩:=Aster71.Step14.Sheet.terms hc
 let f:=data14 H r 0 gap p
 change sheet.simple f j=true at htest
 rw[Aster71.Step14.Sheet.simple,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at htest
 obtain⟨⟨⟨hf,hb,ha,hlt,he,hw₁,hw₂,hb₁,hu,hz,hp,hpermit⟩,hchain⟩,hrest⟩:=htest
 have page:Affine.Basics (Affine.lane f.lane) H.totalDegree (Raw.index H) sheet.a sheet.w sheet.l sheet.d:=
  ⟨hf,hb,ha,hlt,he,hw₁,hw₂⟩
 have hq:Banner.width (toE H)≤Raw.index H:=(Banner.width_bound _).trans hh.full.index.le
 have hwin':x.basic (f.fund j) H.totalDegree (Raw.index H) j sheet.a sheet.w sheet.z sheet.p
   (sheet.tip f) (sheet.edge f) sheet.l sheet.d sheet.c=true:=hwin
 rw[Aster71.Step14.Sheet.tip,Aster71.Step14.Sheet.edge,if_pos hz,if_pos hz] at hwin'
 obtain⟨hguard,hstep,hallow,plan⟩:=Bevel.Window.basic_sound hwin' (by omega) τ.tight hl hr
  (altitude_degree _ hh.prime.ne_zero)
 obtain⟨L,hL',hAL,φ,hφ,hff⟩:=field hh.full.prime
 choose μ hμ using fun i=>precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
 have hdue:=τ.grant (f:=f) (j:=j) (μ:=μ) g hh hm hd rfl rfl hs (by intro h;cases h) (by intro h;cases h) (by intro h;cases h) (by intro h;cases h)
  (fun _=>hcre) (by intro h;change p=1 at h;clear * - hp₀ h;omega) (by intro h;change p=2 at h;clear * - hp₀ h;omega) hμ
 have hpay:=Bevel.Window.licensed hguard hr hdue
 obtain⟨table⟩:=g.table
 have ht':Clipped.endWeight (toE H)≤1:=by rw[Clipped.base_top];exact ht
 have hmix:simpleIndex f.lane H.totalDegree (Raw.index H)=5 →
   pderiv 2 (pderiv 3 (toE H))≠0:=by
  intro heq
  by_cases hi:Raw.index H=5
  · exact hh.mixed hi
  unfold simpleIndex at heq
  split at heq
  next hχ=>
   have hc:264939999999999998<(hits fam jets H).card:=by
    have h:Affine.budget (Affine.lane f.lane) H.totalDegree (Raw.index H)<(hits fam jets H).card:=hm.money
    rw[hχ.1] at h
    exact h
   intro hz
   have hr:=hcase.resolve_left (fun h=>hi h.1)
   exact nB35 g hh hr.1 hr.2.1 hχ.2 hc ht hz
  exact(hi heq).elim
 by_cases hcut5:f.u=5∧0<sheet.cut
 · rw[if_pos hcut5,Bool.and_eq_true,decide_eq_true_eq] at hrest
   obtain⟨⟨hy₂,hY₂,hy₃,hY₃,hg⟩,hnodes⟩:=hrest
   have hi:Raw.index H=5:=hcut5.1
   have hwidth:Banner.width (toE H)=5:=
    le_antisymm (hq.trans hi.le) (Plane.mixed_width (hh.mixed hi))
   have hZ:Clipped.endWeight (toE H)≤5:=
    (Clipped.base_top _).le.trans ((Bevel.index_caps H).1.trans hi.le)
   have hP:Bevel.topPair (toE H)≤5:=
    (SlopeTrim.base_pair _).le.trans ((Bevel.index_caps H).2.trans hi.le)
   have hS:Bevel.topSlope (toE H)=H.totalDegree+j:=(SlopeTrim.base_slope _).trans hs
   have hI:idx (toE H)=5:=(base_index _).trans hi
   let A:SlopeTrim.FrameBounds:=⟨sheet.a,sheet.w,sheet.z,sheet.p,sheet.a+sheet.w-sheet.cut⟩
   have hA:A.allows (toE H):=by
    unfold SlopeTrim.FrameBounds.allows A
    dsimp only
    rw[base_degree,base_index,Clipped.base_top,SlopeTrim.base_pair,SlopeTrim.base_slope,hs]
    exact⟨plan.meter.size,plan.meter.width,(Bevel.index_caps H).1.trans plan.meter.cap,
     (Bevel.index_caps H).2.trans plan.meter.joint,
     plan.meter.sloped.trans (Nat.sub_le_sub_left hcut _)⟩
   unfold A at hA
   rw[hz,hp] at hA
   have hw5:5≤ sheet.w:=hi.ge.trans hu
   have hw5':sheet.w-5≤ sheet.a-H.totalDegree:=by
    change sheet.w-Raw.index H≤ sheet.a-H.totalDegree at hw₂
    rwa[hi] at hw₂
   have hand:=SlopeTrim.FiveOrder.direct hw₁ hy₂ hY₂ hw5' hy₃ hY₃ hw5 hb₁ hg
    hφ (base_ne hh.prime.ne_zero) hA (base_degree _) hI hZ hP hS hwidth
   have charge:=Nodes.bound hand (by decide:0<5) hnodes
   have charge': ∑t∈range (sheet.w+1),SlopeTrim.increment A (A.residual (toE H))
     Banner.scale (Banner.width (toE H)) t*sheet.fast.cost (simpleIndex f.lane H.totalDegree
      (Raw.index H)) (Banner.width (toE H)) t≤ sheet.c:=by
    unfold A
    rw[hz,hp,hwidth]
    exact charge
   obtain⟨n,hn,y,hy,hroof,h₀⟩:=SlopeTrim.weighted_vault hh.toAtom τ.positive
    (Bevel.index_caps H).1 (Or.inr (by rw[hz])) (Bevel.index_caps H).2 (Or.inr (by rw[hp])) hs
    (Nat.sub_le_sub_left hcut _) SlopeTrim.plain_ord
    (bdr:=sheet.fast.cost (simpleIndex f.lane H.totalDegree (Raw.index H)) (Banner.width (toE H)))
    (π:=S.swap sheet.l) (fun P hv=>Bevel.stable_axis S P hv)
    hμ IRSProfile.card_index hpay hφ plan charge'
   simp only[payAt,Sprig.supplement,Nat.sub_zero,Nat.mul_zero,zero_mul,add_zero] at hy
   have hwide:y∈Banner.roof φ sheet.l sheet.a sheet.w (n+1):=
    SlopeTrim.widen_plain (φ:=φ) (l:=sheet.l) (A:=A) (t:=n+1) hroof
   exact rejectSExtra (χ:=f.lane) hh.full table hh.large hgate hm.money hh.band (hh.toAtom.short g.seed)
    hpermit ht' hmix hcase hφ hff ρ h₀ hwide page (Affine.simpleOffer he hq hn hchain)
    τ.tight hstep (fun z hz i j h₁ h₂=>τ.further hh (by clear * - hcase;omega) hμ hφ hallow hy hz h₁ h₂)
 rw[if_neg hcut5] at hrest
 simp only[Bool.and_eq_true] at hrest
 obtain⟨⟨⟨h3,h4⟩,h5⟩,h6⟩:=hrest
 have charge: ∑t∈range (sheet.w+1),Banner.increment sheet.a sheet.w H.totalDegree
   (Raw.index H) (Banner.width (toE H)) t*sheet.fast.cost (simpleIndex f.lane H.totalDegree (Raw.index H)) (Banner.width (toE H)) t≤ sheet.c:=by
  have hw':Banner.width (toE H)=3∨Banner.width (toE H)=4 ∨
    Banner.width (toE H)=5∨Banner.width (toE H)=6:=by
   clear * - hw
   omega
  have ha':∃c d:ℕ,2*c+3*d=Banner.width (toE H)∧c+d≤H.totalDegree:=by
   have hbmin:3≤H.totalDegree:=by
    clear * - hcase
    omega
   clear * - hw' hbmin
   rcases hw' with h|h|h|h
   · exact⟨0,1,by omega,by omega⟩
   · exact⟨2,0,by omega,by omega⟩
   · exact⟨1,1,by omega,by omega⟩
   exact⟨0,2,by omega,by omega⟩
  have hplan:=ordinaryPlan_sound hw₁ hw₂ hb₁ hu hq ha'
  have hpos:0<Banner.width (toE H):=by clear * - hw;omega
  refine Nodes.bound hplan hpos ?_
  rcases hw' with hw'|hw'|hw'|hw'
  · rw[hw']
    exact h3
  · rw[hw']
    exact h4
  · rw[hw']
    exact h5
  have hu7:f.u=7:=by
   change Raw.index H=7
   clear * - hcase hq hw'
   omega
  rw[hw']
  rw[if_pos hu7] at h6
  exact h6
 obtain⟨n,hn,y,hy,hroof,h₀⟩:=Bevel.full_vault hh.toAtom τ.positive
  (Bevel.index_caps H).1 (by rw[hz]) (Bevel.index_caps H).2 (by rw[hp]) hs.le (Or.inl hs)
  (bdr:=sheet.fast.cost (simpleIndex f.lane H.totalDegree (Raw.index H)) (Banner.width (toE H))) (π:=S.swap sheet.l)
  (fun P hv=>Bevel.stable_axis S P hv) hμ IRSProfile.card_index hpay hφ plan charge
 simp only[payAt,Sprig.supplement,Nat.sub_zero,Nat.mul_zero,zero_mul,add_zero] at hy
 exact rejectSExtra (χ:=f.lane) hh.full table hh.large hgate hm.money hh.band (hh.toAtom.short g.seed)
  hpermit ht' hmix hcase hφ hff ρ h₀ hroof page (Affine.simpleOffer he hq hn hchain)
  τ.tight hstep (fun z hz i j h₁ h₂=>τ.further hh (by clear * - hcase;omega) hμ hφ hallow hy hz h₁ h₂)
end Aster71.Swell
end
end
section
set_option maxHeartbeats 3100000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Clipped Bevel
open Aster71.Contact.Triple
open Aster71.Step14
open Aster71.Contact.Triple.LineEight
variable{f:Info}{x:Bevel.Window}{sheet:Aster71.Step14.Sheet}
open Bevel.Tilt Bevel.Tilt.Four
theorem nc8c(he:Clipped.endWeight H=2)(hi:Raw.index H≤7):topTag H=4:=by
 have hu:topTag H≤4:=by
  refine Finset.sup_le fun x hx=> ?_
  have ht:Contact.ord x≤Raw.index H:=le_sup (f:=Finsupp.weight Fin.val) hx
  rw[tag4_eq]
  rw[Contact.ord_eq] at ht
  omega
 have hl:Clipped.endWeight H≤topTag H/2:=by
  refine Finset.sup_le fun x hx=> ?_
  have ht:Finsupp.weight tag4 x≤topTag H:=le_sup (f:=Finsupp.weight tag4) hx
  rw[Clipped.tag_eq]
  rw[tag4_eq] at ht
  omega
 omega
theorem nd72(he:Clipped.endWeight H=2)(hi:Raw.index H≤7)
  (hp:Bevel.topPair H≤3):
  Banner.width (toE H)=6∨Banner.width (toE H)=7∧Raw.index H=7∧Bevel.topPair H=3:=by
 have hu:=(Banner.width_bound (toE H)).trans (base_index H).le
 have hl:Clipped.endWeight (toE H)≤Banner.width (toE H)/3:=by
  refine Finset.sup_le fun x hx=> ?_
  have ht:Banner.tail x≤Banner.width (toE H):=highest Banner.scale _ _ hx
  rw[Clipped.tag_eq]
  rw[Banner.tail_eq] at ht
  omega
 have hx:Banner.width (toE H)≤3*Bevel.topPair (toE H):=by
  refine Finset.sup_le fun x hx=> ?_
  have ht:Finsupp.weight DoubleCut.tag x≤Bevel.topPair (toE H):=highest DoubleCut.tag _ _ hx
  change Banner.tail x≤_
  rw[Banner.tail_eq]
  rw[DoubleCut.tag_eq] at ht
  omega
 rw[SlopeTrim.base_pair] at hx
 rw[Clipped.base_top] at hl
 omega
theorem nen0{σ:Affine.Scheme}(g:Inlet ρ fam R E)(hh:PrimeCase fam jets R H)
  (hu:Raw.index H=6)(htop:Clipped.endWeight H=2)
  (hl:8≤H.totalDegree)(hr:H.totalDegree≤17){gap offset:ℕ}
  (hσ:σ.1.1=(if gap=2 then (if offset=3 then 24 else 20) else 10))
  (hbudget:Affine.budget (Affine.lane (if gap=2 then 30 else 31))
   H.totalDegree (Raw.index H)<(hits fam jets H).card):
  ∃A:Finset K,A⊆hits fam jets H∧Affine.budget σ H.totalDegree (Raw.index H)<A.card ∧
   ∀z∈A,eval (jets z) (pderiv 3 (pderiv 3 (toE H)))≠0:=by
 let A:=hits fam jets H
 obtain⟨table⟩:=g.table
 let F:=pderiv 3 (pderiv 3 H)
 have hn:F≠0:=second_ne htop
 have hw:Raw.index F≤0:=index_lo 3 (index_lo 3 hu.le)
 let bad:=fun z:K=>eval (jets z) (toE F)=0
 let B:=A.filter bad
 have hbad:B.card≤170000000000000:=by
  by_cases hnB:B.Nonempty
  case neg=>
   rw[not_nonempty_iff_eq_empty.mp hnB,card_empty]
   exact Nat.zero_le _
  have hv:toE F∈flat.frame E 15 0:=by
   rw[flat_mem,base_degree,base_index]
   exact⟨(degree_step 3 (degree_step 3 hr)).trans (by decide),hw⟩
  have hd:¬toE H∣toE F:=by
   intro hd
   have h:=(local_dvd hh.prime hh.degree_pos).mp hd
   have hx:=Raw.index_factor hn h
   omega
  have hh':=hh.full.restrict (show B⊆A from filter_subset ..) hnB
  have hroot:=hh'.intersection table.toSetup hv hd (fun z hz=>(mem_filter.mp hz).2)
  rw[hu] at hroot
  have Hpay:Below H.totalDegree 6 15 0 170000000000000:=by
   generalize H.totalDegree=b at hl hr ⊢
   interval_cases b<;>decide
  exact Nat.cast_le.mp (hroot.trans (Below.sound Hpay).le)
 refine⟨A.filter (fun z=> ¬bad z),filter_subset ..,?_,fun z hz=> ?_⟩
 · have hsum:B.card+(A.filter (fun z=> ¬bad z)).card=A.card:=
    card_filter_add_card_filter_not bad
   have hn':170000000000000≤ income H.totalDegree (Raw.index H):=by
    rw[hu]
    generalize H.totalDegree=b at hl hr ⊢
    interval_cases b<;>decide
   change Affine.budget (Affine.lane (if gap=2 then 30 else 31))
    H.totalDegree (Raw.index H)<A.card at hbudget
   rw[Affine.budget,Affine.amount,hσ]
   clear * - hsum hn' hbudget hbad
   by_cases he:gap=2
   · by_cases hj:offset=3<;>simp[hj,he,Affine.lane,Affine.budget] at hbudget ⊢<;>omega
   simp[he,Affine.lane,Affine.budget] at hbudget ⊢
   omega
 rw[pderiv_map,pderiv_map]
 exact(mem_filter.mp hz).2
theorem sampleSeven{σ:Affine.Scheme}(g:Inlet ρ fam R E)(hh:PrimeCase fam jets R H)
  (hu:Raw.index H=7)(htop:Clipped.endWeight H=2)
  (hl:9≤H.totalDegree)(hr:H.totalDegree≤17){gap:ℕ}
  (hσ:σ.1.1=(if gap=2 then 20 else 10))
  (hbudget:Affine.budget (Affine.lane (if gap=2 then 30 else 31))
   H.totalDegree (Raw.index H)<(hits fam jets H).card):
  ∃A:Finset K,A⊆hits fam jets H∧Affine.budget σ H.totalDegree (Raw.index H)<A.card ∧
   ∀z∈A,eval (jets z) (pderiv 3 (pderiv 3 (toE H)))≠0:=by
 let A:=hits fam jets H
 obtain⟨table⟩:=g.table
 let F:=pderiv 3 (pderiv 3 H)
 have hn:F≠0:=second_ne htop
 have hw:Raw.index F≤1:=index_lo 3 (index_lo 3 hu.le)
 let bad:=fun z:K=>eval (jets z) (toE F)=0
 let B:=A.filter bad
 have hbad:B.card≤170000000000000:=by
  by_cases hnB:B.Nonempty
  case neg=>
   rw[not_nonempty_iff_eq_empty.mp hnB,card_empty]
   exact Nat.zero_le _
  have hv:toE F∈flat.frame E 15 1:=by
   rw[flat_mem,base_degree,base_index]
   exact⟨(degree_step 3 (degree_step 3 hr)).trans (by decide),hw⟩
  have hd:¬toE H∣toE F:=by
   intro hd
   have h:=(local_dvd hh.prime hh.degree_pos).mp hd
   have hx:=Raw.index_factor hn h
   omega
  have hh':=hh.full.restrict (show B⊆A from filter_subset ..) hnB
  have hroot:=hh'.intersection table.toSetup hv hd (fun z hz=>(mem_filter.mp hz).2)
  rw[hu] at hroot
  have Hpay:Below H.totalDegree 7 15 1 170000000000000:=by
   generalize H.totalDegree=b at hl hr ⊢
   interval_cases b<;>decide
  exact Nat.cast_le.mp (hroot.trans (Below.sound Hpay).le)
 refine⟨A.filter (fun z=> ¬bad z),filter_subset ..,?_,fun z hz=> ?_⟩
 · have hsum:B.card+(A.filter (fun z=> ¬bad z)).card=A.card:=
    card_filter_add_card_filter_not bad
   have hn':170000000000000≤ income H.totalDegree (Raw.index H):=by
    rw[hu]
    generalize H.totalDegree=b at hl hr ⊢
    interval_cases b<;>decide
   change Affine.budget (Affine.lane (if gap=2 then 30 else 31))
    H.totalDegree (Raw.index H)<A.card at hbudget
   rw[Affine.budget,Affine.amount,hσ]
   clear * - hsum hn' hbudget hbad
   by_cases he:gap=2
   · simp[he,Affine.lane,Affine.budget] at hbudget ⊢
     omega
   simp[he,Affine.lane,Affine.budget] at hbudget ⊢
   omega
 rw[pderiv_map,pderiv_map]
 exact(mem_filter.mp hz).2
theorem pick14{offset:ℕ}{s:Aster71.Step14.Sheet}(h:s.quadBase f offset=true)
  (hw:q=6∨q=7∧f.u=7∧f.r=3)
  (fast cut:Bool):
  ∃(N:Nodes) (v:ℕ),
   let σ:=if f.quick then f.prefix offset fast cut else Affine.lane f.lane
   Affine.stride σ=radius v∧s.quadVisit f offset N v q=true∧s.quadPage f σ N=true:=by
 simp only[Aster71.Step14.Sheet.quadBase,Bool.and_eq_true] at h
 obtain⟨⟨⟨_,h6⟩,h7⟩,hp⟩:=h
 have hh:s.quadVisit f offset s.fast 6 q=true:=by
  rcases hw with rfl|⟨rfl,hu,hr⟩
  · exact h6
  rw[if_pos ⟨hu,hr⟩] at h7
  exact h7
 by_cases hf:f.quick=true
 · rw[if_pos hf] at hp
   simp only[Bool.and_eq_true] at hp
   have hi:=hf
   rw[Info.quick,decide_eq_true_eq] at hi
   cases fast
   · have hq:q=6:=hw.resolve_right (by have:=hi.1;omega)
     subst q
     refine⟨s.slow,5,?_⟩
     rw[if_pos hf]
     have hstride:Affine.stride (f.prefix offset false cut)=radius 5:=by
      by_cases he:f.gap=2<;>by_cases hj:offset=3 <;>
       simp[Info.prefix,Affine.stride,he,hj,radius]
     exact⟨hstride,hp.2,by simpa[Info.prefix] using hp.1.2⟩
   refine⟨s.fast,6,?_⟩
   rw[if_pos hf]
   exact⟨rfl,hh,by cases cut;exact hp.1.1.1;exact hp.1.1.2⟩
 rw[if_neg hf] at hp
 refine⟨s.fast,6,?_⟩
 rw[if_neg hf]
 exact⟨Affine.laneStride _,hh,hp⟩
end Aster71.Swell
end
end
section
set_option maxHeartbeats 3100000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel.Tilt.Four
variable{χ:Vault}{ξ:ℕ}
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{J₀ J₁:ℕ}
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ J₀ L₀ t₀ r₀ J₁ L₁:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{L₀ L₁ t₀:ℕ}
open Banner
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open Census Koala73.Geometry Koala73.Loom
variable{L:Type} [Field L][Algebra E L]{φ:MvPolynomial Coord E →ₐ[E] L}
variable{bdr:ℕ→ℕ}
variable[Fintype ι][CharP k 2130706433]
variable{Lmax:ℕ}
local notation "AB" => FourthTrim.FrameBounds.mk a w z q₀ J₀ Lmax
theorem interpolateTrim(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hZ:Clipped.endWeight H=2)(hQ:topPair H=r₀)(hjt:topTag H=J₁)(hS:topSlope H≤L₁)
  (hs:topSlope H=L₁∨a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
  (hL:L₀≤Lmax)
  (hp:∀P∈shelf k l a w z q₀ J₀ L₀,π P∈shelf k l a w z q₀ J₀ L₀)
  (hf:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (bal:χ.paid μ)
  (hφ:principal φ (toE H))
  (hM:Flexible χ ξ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree l a w z q₀ J₀ L₀ 2 r₀ J₁ L₁ m e δ c)
  (ht: ∑t∈range (w+1),
   FourthTrim.increment AB (FourthTrim.FrameBounds.residual AB (toE H)) Banner.scale
    (weightedTotalDegree Banner.scale (toE H)) t*bdr t≤c):
  ∃t≤w,∃y∈towerSpace φ pin msg (fun i=>payAt m e ξ (μ i)) H D π l a w
   (131071+D.natDegree)
   (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
   (bdr t),y∈FourthMotion.roof φ l ⟨a,w,z,q₀,J₀⟩ Banner.scale (t+1)∧y≠0:=by
 have hh':=joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
  Raw.index H≤Raw.index H∧Clipped.endWeight H≤2∧topPair H≤r₀∧topTag H≤J₁∧topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ.le,hQ.le,hjt.le,hS⟩)
 have h₁:=archive_sliding hh hD hM.labels hM.root hM.rest hh' hp hf hc hM.meter bal hM.whole hM.extra
 have hf₀:FourthTrim.FrameBounds.allows AB (toE H):=by
  unfold FourthTrim.FrameBounds.allows
  dsimp only
  rw[base_degree,base_index,DoubleCut.base_top,SlopeTrim.base_pair,FourthMotion.base_tag,SlopeTrim.base_slope,hZ,hQ,hjt]
  exact⟨hM.meter.size,hM.meter.width,hM.meter.cap,hM.meter.joint,hM.meter.fourth,hS.trans (hM.meter.sloped.trans hL)⟩
 have hr (t:ℕ):=FourthTrim.roof_increment hφ (base_ne hh.prime.ne_zero) hf₀ l t (ω:=Banner.scale)
 obtain⟨t,hw,y,hy,hs,hn⟩:=sieveC (project_faithful hφ hh) (Or.inl hZ) (Or.inl hQ) hjt hs store_le
  (FourthTrim.roof_start φ l AB Banner.scale) (FourthTrim.roof_mono φ l AB Banner.scale)
  (fun _=>FourthTrim.roof_finite) (fun t _=>hr t)
  (fun P hP=>FourthTrim.into_roof φ (palette_mono le_rfl stock_le (store_le hP)) hL) ht h₁
 refine⟨t,hw,y,?_,FourthTrim.relax hs,hn⟩
 refine Submodule.span_mono (Set.image_mono ?_) hy
 intro P h
 exact⟨store_sub h.1,h.2⟩
end Aster71.Bevel.Tilt.Four
end
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Clipped Bevel
open Aster71.Contact.Triple
open Aster71.Step14
open Aster71.Contact.Triple.LineEight
variable{f:Info}{x:Bevel.Window}{sheet:Aster71.Step14.Sheet}
open Bevel.Tilt Bevel.Tilt.Four
theorem Trace.quadSeven{gap:ℕ}(τ:Trace ρ fam D S)(g:Inlet ρ fam R E)
  (hh:PrimeCase fam jets R H)(hd:590<D.natDegree)
  (hgate:floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H))
  (hu:Raw.index H≤7)(ht:Clipped.endWeight H=2)
  (hpair:Bevel.topPair H=r)(hr₃:r≤3)(hs:topSlope H=H.totalDegree+j)
  (hm:Means ρ fam E H (data14 H r 2 gap 0))
  (hc:sheet.check (data14 H r 2 gap 0) j x=true)
  (hnew:sheet.quadSeven (data14 H r 2 gap 0)=true)
  (hl:x.lower≤altitude (131071+D.natDegree) H)
  (hr:altitude (131071+D.natDegree) H≤x.upper):False:=by
 let f:=data14 H r 2 gap 0
 obtain⟨htest,_,_,hwin⟩:=Aster71.Step14.Sheet.terms hc
 have hwin':x.quad (f.fund j) H.totalDegree (Raw.index H) j sheet.a sheet.w sheet.z sheet.p sheet.R
   r sheet.l sheet.d sheet.c=true:=hwin
 obtain⟨hguard,hstep,hallow,plan⟩:=Bevel.Window.quad_sound hwin' (by omega) τ.tight hl hr
  (altitude_degree _ hh.prime.ne_zero)
 obtain⟨L,hL',hAL,φ,hφ,hff⟩:=field hh.full.prime
 choose μ hμ using fun i=>precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
 have hdue:=τ.grant g hh hm hd rfl rfl hs (fun _=>ht) (fun _=>hpair) (by intro h;cases h) (by intro h;cases h)
  (by intro h;cases h) (by intro h;cases h) (by intro h;cases h) hμ
 have hpay:=Bevel.Window.licensed hguard hr hdue
 obtain⟨table⟩:=g.table
 have hw:Banner.width (toE H)=6∨Banner.width (toE H)=7∧f.u=7∧f.r=3:=by
  have hw:=nd72 (E:=E) ht hu (hpair.le.trans hr₃)
  rw[hpair] at hw
  exact hw
 have ht₄:=nc8c ht hu
 change sheet.quadSeven f=true at hnew
 simp only[Aster71.Step14.Sheet.quadSeven,Bool.and_eq_true,decide_eq_true_eq] at hnew
 obtain⟨⟨⟨⟨⟨⟨⟨hinfo,hzones⟩,hlane⟩,hfast⟩,hslow⟩,h6⟩,h7s⟩,h7f⟩:=hnew
 obtain⟨hu₇,hr₃',hb₉,hb₁⟩:=hinfo
 change Raw.index H=7 at hu₇
 change 9≤H.totalDegree at hb₉
 change H.totalDegree≤17 at hb₁
 have pick:∃(fast:Bool) (δ':Derivation ℤ L L),
   Banner.width (toE H)=7→ Affine.Path (f.seven fast) φ δ' table.d (toE H) H.totalDegree:=by
  by_cases h7:Banner.width (toE H)=7
  case neg=>exact⟨false,0,fun h=>(h7 h).elim⟩
  have hfull:=hh.full
  rw[hu₇] at hfull
  have he:(toE H).degreeOf 3=2:=(Clipped.endWeight_eq _).symm.trans
   ((Clipped.base_top H).trans ht)
  have hn:pderiv 3 (pderiv 3 (toE H))≠0:=by
   rw[pderiv_map,pderiv_map]
   exact base_ne (second_ne ht)
  obtain⟨fast,δ',hpath⟩:=Affine.choice7 (if gap=2 then 20 else 10) (by split<;>decide)
   h7 hfull table hφ hff he hn (by omega) hb₁
  exact⟨fast,δ',fun _=>hpath⟩
 obtain⟨fast,δ',hpath⟩:=pick
 let σ:=if Banner.width (toE H)=7 then f.seven fast else Affine.lane f.lane
 have get:∃(N:Nodes) (v:ℕ),Affine.stride σ=radius v ∧
   sheet.quadPrice f N v (Banner.width (toE H))=true∧sheet.quadPage f σ N=true:=by
  by_cases h:Banner.width (toE H)=7
  · have hσ:σ=f.seven fast:=if_pos h
    rw[hσ,h]
    cases fast
    · refine⟨sheet.fast,5,?_,h7s,hslow⟩
      by_cases he:f.gap=2<;>simp[Info.seven,Affine.stride,he,radius]
    exact⟨sheet.slow,6,rfl,h7f,hfast⟩
  have hσ:σ=Affine.lane f.lane:=if_neg h
  have he:Banner.width (toE H)=6:=by clear * - hw h;omega
  rw[hσ,he]
  exact⟨sheet.fast,6,Affine.laneStride _,h6,hlane⟩
 obtain⟨N,v,hstride,hcost,hpage⟩:=get
 obtain⟨page,hchain⟩:=Affine.page_basic hpage
 have hq:Banner.width (toE H)≤Raw.index H:=(Banner.width_bound _).trans hh.full.index.le
 have hpos:0<Banner.width (toE H):=by clear * - hw;omega
 let A:FourthMotion.FrameBounds:=⟨sheet.a,sheet.w,sheet.z,sheet.p,sheet.R⟩
 have hA:A.allows (toE H):=by
  unfold FourthMotion.FrameBounds.allows
  dsimp only[A]
  rw[base_degree,base_index,Clipped.base_top,SlopeTrim.base_pair,FourthMotion.base_tag,ht,hpair,ht₄]
  exact⟨plan.meter.size,plan.meter.width,plan.meter.cap,plan.meter.joint,plan.meter.fourth⟩
 have charge: ∑t∈range (sheet.w+1),FourthMotion.increment A (A.residual (toE H)) Banner.scale
   (Banner.width (toE H)) t*N.cost v (Banner.width (toE H)) t≤ sheet.c:=by
  have ho:=FourthMotion.row_order (ω:=Banner.scale) hφ (base_ne hh.prime.ne_zero) hA
  change ∀t,(FourthMotion.row _ _ (Banner.width (toE H)) t).card≤_ at ho
  simp only[FourthMotion.FrameBounds.residual,A,base_degree,base_index,Clipped.base_top,
   SlopeTrim.base_pair,FourthMotion.base_tag,ht,hpair,ht₄] at ho ⊢
  exact Nodes.bound (FourthMotion.sound hzones.1 hzones.2 ho) hpos hcost
 obtain⟨n,hn,y,hy,hroof,h₀⟩:=Bevel.Tilt.Four.interpolateSliding hh.toAtom τ.positive ht hpair ht₄ hs.le (Or.inl hs)
  (bdr:=N.cost v (Banner.width (toE H))) (π:=S.swap sheet.l)
  (fun P hv=>Bevel.Tilt.Four.stable_axis S P hv) hμ IRSProfile.card_index hpay hφ plan charge
 have hoff:(fun i=>payAt x.level x.stride 0 (μ i))=fun i=>x.level-x.stride*μ i:=by
  funext i
  simp[payAt,Sprig.supplement]
 rw[hoff] at hy
 have ho:Affine.Mixed σ H.totalDegree (Raw.index H) sheet.a sheet.w sheet.l sheet.d
   (Banner.width (toE H)) n (N.cost v (Banner.width (toE H)) n):=by
  have he:=Affine.bdr_mix page.positive hq hn hchain
  rw[hstride] at he
  exact he
 have hp:Affine.Basics σ H.totalDegree (Raw.index H) sheet.a sheet.w sheet.l sheet.d:=page
 have hi:Raw.index H≤12:=hu.trans (by decide)
 by_cases hf:Banner.width (toE H)=7
 · specialize hpath hf
   have hσ:σ=f.seven fast:=if_pos hf
   rw[hσ] at ho hp
   have hw':Banner.width (toE H)=Raw.index H:=hf.trans hu₇.symm
   have ho':Affine.Mixed (f.seven fast) H.totalDegree (Raw.index H) sheet.a sheet.w
     sheet.l sheet.d (Raw.index H) n (N.cost v (Banner.width (toE H)) n):=by
    conv=>arg 8;rw[←hw']
    exact ho
   obtain⟨I₀,hI,hcard,hsecond⟩:=sampleSeven (σ:=f.seven fast) g hh hu₇ ht hb₉ hb₁ (gap:=gap) rfl hm.money
   have hh':=hh.full.restrict hI (card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hcard))
   apply Affine.rejectSeven hh' table hcard hh.band (hh.toAtom.short g.seed) hpath hsecond hφ hff
    ρ h₀ (FourthMotion.ordinary hroof) hw' hu₇ hp ho' τ.tight hstep
   intro z hz i j h₁ h₂
   obtain⟨hz',hr⟩:=mem_filter.mp hz
   exact τ.further hh hi hμ hφ hallow hy (mem_filter.mpr ⟨hI hz',hr⟩) h₁ h₂
 have hσ:σ=Affine.lane f.lane:=if_neg hf
 rw[hσ] at ho hp
 exact rejectBExtra (χ:=f.lane) hh.full table hh.large hgate hm.money hh.band (hh.toAtom.short g.seed)
  hh.mixed hφ hff ρ h₀ (FourthMotion.ordinary hroof) hp ho τ.tight hstep
  (fun z hz i j h₁ h₂=>τ.further hh hi hμ hφ hallow hy hz h₁ h₂)
theorem Trace.quad14{gap:ℕ}(τ:Trace ρ fam D S)(g:Inlet ρ fam R E)
  (hh:PrimeCase fam jets R H)(hd:590<D.natDegree)
  (hgate:floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H))
  (hu:Raw.index H≤7)(ht:Clipped.endWeight H=2)
  (hpair:Bevel.topPair H=r)(hr₃:r≤3)(hs:topSlope H=H.totalDegree+j)
  (hm:Means ρ fam E H (data14 H r 2 gap 0))
  (hc:sheet.check (data14 H r 2 gap 0) j x=true)
  (hl:x.lower≤altitude (131071+D.natDegree) H)
  (hr:altitude (131071+D.natDegree) H≤x.upper):False:=by
 let f:=data14 H r 2 gap 0
 obtain⟨htest,hcut,_,hwin⟩:=Aster71.Step14.Sheet.terms hc
 change sheet.quad f j=true at htest
 rw[Aster71.Step14.Sheet.quad] at htest
 split at htest
 · exact τ.quadSeven g hh hd hgate hu ht hpair hr₃ hs hm hc htest hl hr
 have hwin':x.quad (f.fund j) H.totalDegree (Raw.index H) j sheet.a sheet.w sheet.z sheet.p sheet.R
   r sheet.l sheet.d sheet.c=true:=hwin
 obtain⟨hguard,hstep,hallow,plan⟩:=Bevel.Window.quad_sound hwin' (by omega) τ.tight hl hr
  (altitude_degree _ hh.prime.ne_zero)
 obtain⟨L,hL',hAL,φ,hφ,hff⟩:=field hh.full.prime
 choose μ hμ using fun i=>precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
 have hdue:=τ.grant g hh hm hd rfl rfl hs (fun _=>ht) (fun _=>hpair) (by intro h;cases h) (by intro h;cases h)
  (by intro h;cases h) (by intro h;cases h) (by intro h;cases h) hμ
 have hpay:=Bevel.Window.licensed hguard hr hdue
 obtain⟨table⟩:=g.table
 have hw:Banner.width (toE H)=6∨Banner.width (toE H)=7∧f.u=7∧f.r=3:=by
  have hw:=nd72 (E:=E) ht hu (hpair.le.trans hr₃)
  rw[hpair] at hw
  exact hw
 have ht₄:=nc8c ht hu
 have pick:∃(fast cut:Bool) (δ':Derivation ℤ L L),
   f.quick=true→ Affine.Path (f.prefix j fast cut) φ δ' table.d (toE H) H.totalDegree:=by
  by_cases hf:f.quick=true
  case neg=>exact⟨false,false,0,fun h=>(hf h).elim⟩
  rw[Info.quick,decide_eq_true_eq] at hf
  obtain⟨hu₆,hb₈,hb₁⟩:=hf
  change Raw.index H=6 at hu₆
  have hfull:=hh.full
  rw[hu₆] at hfull
  have he:(toE H).degreeOf 3=2:=(Clipped.endWeight_eq _).symm.trans
   ((Clipped.base_top H).trans ht)
  have hn:pderiv 3 (pderiv 3 (toE H))≠0:=by
   rw[pderiv_map,pderiv_map]
   exact base_ne (second_ne ht)
  obtain⟨fast,cut,δ',hpath⟩:=Affine.choice (if gap=2 then (if j=3 then 24 else 20) else 10) (by split_ifs<;>decide) ((DoubleCut.base_pair H).trans hpair)
   hfull table hφ hff he hn hb₈ hb₁
   (by
    intro _ he hb
    apply Koala73.Loom.cap_equiv.mp
    change Bevel.topSlope (toE H)≤15
    rw[SlopeTrim.base_slope,hs]
    split_ifs at he<;>omega)
   (by
    intro _ he hb
    apply Koala73.Loom.cap_equiv.mp
    change Bevel.topSlope (toE H)≤16
    rw[SlopeTrim.base_slope,hs]
    split_ifs at he<;>omega)
  exact⟨fast,cut,δ',fun _=>hpath⟩
 obtain⟨fast,cut,δ',hpath⟩:=pick
 obtain⟨N,v,hstride,hcost,hpage⟩:=pick14 htest hw fast cut
 let σ:=if f.quick then f.prefix j fast cut else Affine.lane f.lane
 obtain⟨page,hchain⟩:=Affine.page_basic hpage
 have hq:Banner.width (toE H)≤Raw.index H:=(Banner.width_bound _).trans hh.full.index.le
 have hpos:0<Banner.width (toE H):=by clear * - hw;omega
 by_cases hzero:sheet.cut=0
 · rw[Aster71.Step14.Sheet.quadVisit,if_pos hzero] at hcost
   let A:FourthMotion.FrameBounds:=⟨sheet.a,sheet.w,sheet.z,sheet.p,sheet.R⟩
   have hA:A.allows (toE H):=by
    unfold FourthMotion.FrameBounds.allows
    dsimp only[A]
    rw[base_degree,base_index,Clipped.base_top,SlopeTrim.base_pair,FourthMotion.base_tag,ht,hpair,ht₄]
    exact⟨plan.meter.size,plan.meter.width,plan.meter.cap,plan.meter.joint,plan.meter.fourth⟩
   have charge: ∑t∈range (sheet.w+1),FourthMotion.increment A (A.residual (toE H)) Banner.scale
     (Banner.width (toE H)) t*N.cost v (Banner.width (toE H)) t≤ sheet.c:=by
    have ho:=FourthMotion.row_order (ω:=Banner.scale) hφ (base_ne hh.prime.ne_zero) hA
    change ∀t,(FourthMotion.row _ _ (Banner.width (toE H)) t).card≤_ at ho
    simp only[FourthMotion.FrameBounds.residual,A,base_degree,base_index,Clipped.base_top,
     SlopeTrim.base_pair,FourthMotion.base_tag,ht,hpair,ht₄] at ho ⊢
    simp only[Aster71.Step14.Sheet.quadBase,Bool.and_eq_true,decide_eq_true_eq] at htest
    exact Nodes.bound (FourthMotion.sound htest.1.1.1.1 htest.1.1.1.2 ho) hpos hcost
   obtain⟨n,hn,y,hy,hroof,h₀⟩:=Bevel.Tilt.Four.interpolateSliding hh.toAtom τ.positive ht hpair ht₄ hs.le (Or.inl hs)
    (bdr:=N.cost v (Banner.width (toE H))) (π:=S.swap sheet.l)
    (fun P hv=>Bevel.Tilt.Four.stable_axis S P hv) hμ IRSProfile.card_index hpay hφ plan charge
   have hoff:(fun i=>payAt x.level x.stride 0 (μ i))=fun i=>x.level-x.stride*μ i:=by
    funext i
    simp[payAt,Sprig.supplement]
   rw[hoff] at hy
   have ho:Affine.Mixed σ H.totalDegree (Raw.index H) sheet.a sheet.w sheet.l sheet.d
     (Banner.width (toE H)) n (N.cost v (Banner.width (toE H)) n):=by
    have he:=Affine.bdr_mix page.positive hq hn hchain
    rw[hstride] at he
    exact he
   have hp:Affine.Basics σ H.totalDegree (Raw.index H) sheet.a sheet.w sheet.l sheet.d:=page
   have hi:Raw.index H≤12:=hu.trans (by decide)
   by_cases hf:f.quick=true
   · specialize hpath hf
     have hσ:σ=f.prefix j fast cut:=if_pos hf
     rw[hσ] at ho hp
     rw[Info.quick,decide_eq_true_eq] at hf
     obtain⟨hu₆,hb₈,hb₁⟩:=hf
     change Raw.index H=6 at hu₆
     have hw':Banner.width (toE H)=Raw.index H:=by clear * - hu₆ hw hq;omega
     have hW:DoubleCut.spanIndex 3 (toE H)=2*3:=by
      change Banner.width (toE H)=6
      exact hw'.trans hu₆
     have ho':Affine.Mixed (f.prefix j fast cut) H.totalDegree (Raw.index H) sheet.a sheet.w
       sheet.l sheet.d (Raw.index H) n (N.cost v (Banner.width (toE H)) n):=by
      conv=>arg 8;rw[←hw']
      exact ho
     obtain⟨I₀,hI,hcard,hsecond⟩:=nen0 (σ:=f.prefix j fast cut) g hh hu₆ ht hb₈ hb₁ (gap:=gap) (offset:=j) rfl hm.money
     have hh':=hh.full.restrict hI (card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hcard))
     apply Affine.rejectWide hh' table hcard hh.band (hh.toAtom.short g.seed) hpath hsecond hφ hff
      ρ h₀ (FourthMotion.widen hroof) hW hu₆ hp (Or.inr rfl) ho' τ.tight hstep
     intro z hz i j h₁ h₂
     obtain⟨hz',hr⟩:=mem_filter.mp hz
     exact τ.further hh hi hμ hφ hallow hy (mem_filter.mpr ⟨hI hz',hr⟩) h₁ h₂
   have hσ:σ=Affine.lane f.lane:=if_neg hf
   rw[hσ] at ho hp
   exact rejectBExtra (χ:=f.lane) hh.full table hh.large hgate hm.money hh.band (hh.toAtom.short g.seed)
    hh.mixed hφ hff ρ h₀ (FourthMotion.ordinary hroof) hp ho τ.tight hstep
    (fun z hz i j h₁ h₂=>τ.further hh hi hμ hφ hallow hy hz h₁ h₂)
 rw[Aster71.Step14.Sheet.quadVisit,if_neg hzero,Bool.and_eq_true,decide_eq_true_eq] at hcost
 obtain⟨⟨hroom,hroom',hyg⟩,hcost⟩:=hcost
 have hL:sheet.a+sheet.w-x.trim≤ sheet.a+sheet.w-sheet.cut:=
  Nat.sub_le_sub_left hcut _
 let A:FourthTrim.FrameBounds:=
  ⟨sheet.a,sheet.w,sheet.z,sheet.p,sheet.R,sheet.a+sheet.w-sheet.cut⟩
 have hA:A.allows (toE H):=by
  unfold FourthTrim.FrameBounds.allows
  dsimp only[A]
  rw[base_degree,base_index,Clipped.base_top,SlopeTrim.base_pair,FourthMotion.base_tag,
   SlopeTrim.base_slope,ht,hpair,ht₄,hs]
  exact⟨plan.meter.size,plan.meter.width,plan.meter.cap,plan.meter.joint,
   plan.meter.fourth,plan.meter.sloped.trans hL⟩
 have charge: ∑t∈range (sheet.w+1),FourthTrim.increment A (A.residual (toE H)) Banner.scale
   (Banner.width (toE H)) t*N.cost v (Banner.width (toE H)) t≤ sheet.c:=by
  have ho:=FourthTrim.row_order (ω:=Banner.scale) hφ (base_ne hh.prime.ne_zero) hA
  change ∀t,(FourthTrim.row _ _ (Banner.width (toE H)) t).card≤_ at ho
  have hres:sheet.a+sheet.w-sheet.cut-(H.totalDegree+j) =
    sheet.a-H.totalDegree+(sheet.w-Raw.index H)-(sheet.cut+j-Raw.index H):=by
   change Raw.index H≤sheet.cut+j at hyg
   have hs₀:=plan.meter.size
   have hw₀:=plan.meter.width
   clear * - hyg hs₀ hw₀
   omega
  simp only[FourthTrim.FrameBounds.residual,A,base_degree,base_index,Clipped.base_top,
   SlopeTrim.base_pair,FourthMotion.base_tag,SlopeTrim.base_slope,ht,hpair,ht₄,hs,hres] at ho ⊢
  simp only[Aster71.Step14.Sheet.quadBase,Bool.and_eq_true,decide_eq_true_eq] at htest
  exact Nodes.bound (FourthTrim.sound htest.1.1.1.1 htest.1.1.1.2 hroom hroom' ho) hpos hcost
 obtain⟨n,hn,y,hy,hroof,h₀⟩:=Bevel.Tilt.Four.interpolateTrim hh.toAtom τ.positive ht hpair ht₄ hs.le
  (Or.inl hs) hL (bdr:=N.cost v (Banner.width (toE H))) (π:=S.swap sheet.l)
  (fun P hv=>Bevel.Tilt.Four.stable_axis S P hv) hμ IRSProfile.card_index hpay hφ plan charge
 have hoff:(fun i=>payAt x.level x.stride 0 (μ i))=fun i=>x.level-x.stride*μ i:=by
  funext i
  simp[payAt,Sprig.supplement]
 rw[hoff] at hy
 have ho:Affine.Mixed σ H.totalDegree (Raw.index H) sheet.a sheet.w sheet.l sheet.d
   (Banner.width (toE H)) n (N.cost v (Banner.width (toE H)) n):=by
  have he:=Affine.bdr_mix page.positive hq hn hchain
  rw[hstride] at he
  exact he
 have hp:Affine.Basics σ H.totalDegree (Raw.index H) sheet.a sheet.w sheet.l sheet.d:=page
 have hi:Raw.index H≤12:=hu.trans (by decide)
 by_cases hf:f.quick=true
 · specialize hpath hf
   have hσ:σ=f.prefix j fast cut:=if_pos hf
   rw[hσ] at ho hp
   rw[Info.quick,decide_eq_true_eq] at hf
   obtain⟨hu₆,hb₈,hb₁⟩:=hf
   change Raw.index H=6 at hu₆
   have hw':Banner.width (toE H)=Raw.index H:=by clear * - hu₆ hw hq;omega
   have hW:DoubleCut.spanIndex 3 (toE H)=2*3:=by
    change Banner.width (toE H)=6
    exact hw'.trans hu₆
   have ho':Affine.Mixed (f.prefix j fast cut) H.totalDegree (Raw.index H) sheet.a sheet.w
     sheet.l sheet.d (Raw.index H) n (N.cost v (Banner.width (toE H)) n):=by
    conv=>arg 8;rw[←hw']
    exact ho
   obtain⟨I₀,hI,hcard,hsecond⟩:=nen0 (σ:=f.prefix j fast cut) g hh hu₆ ht hb₈ hb₁ (gap:=gap) (offset:=j) rfl hm.money
   have hh':=hh.full.restrict hI (card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hcard))
   apply Affine.rejectWide hh' table hcard hh.band (hh.toAtom.short g.seed) hpath hsecond hφ hff
    ρ h₀ (FourthMotion.widen hroof) hW hu₆ hp (Or.inr rfl) ho' τ.tight hstep
   intro z hz i j h₁ h₂
   obtain⟨hz',hr⟩:=mem_filter.mp hz
   exact τ.further hh hi hμ hφ hallow hy (mem_filter.mpr ⟨hI hz',hr⟩) h₁ h₂
 have hσ:σ=Affine.lane f.lane:=if_neg hf
 rw[hσ] at ho hp
 exact rejectBExtra (χ:=f.lane) hh.full table hh.large hgate hm.money hh.band (hh.toAtom.short g.seed)
  hh.mixed hφ hff ρ h₀ (FourthMotion.ordinary hroof) hp ho τ.tight hstep
  (fun z hz i j h₁ h₂=>τ.further hh hi hμ hφ hallow hy hz h₁ h₂)
end Aster71.Swell
end
end
end
section
section
set_option maxHeartbeats 3100000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Clipped Bevel
open Aster71.Contact.Triple
open Aster71.Step14
open Aster71.Contact.Triple.LineEight
variable{f:Info}{x:Bevel.Window}{sheet:Aster71.Step14.Sheet}
theorem ndc1{F:MvPolynomial Coord E}(hm:pderiv 2 (pderiv 3 F)≠0):
  1≤Clipped.endWeight F∧2≤Bevel.topPair F:=by
 have hi:=mem_vars_iff_degreeOf_ne_zero.mpr (Plane.degree_if_partial hm)
 obtain⟨ν,hν,h⟩:=(mem_vars_iff_mem_support 2).mp hi
 have hh:ν+Finsupp.single 3 1∈F.support:=by
  rw[MvPolynomial.mem_support_iff] at hν ⊢
  rw[coeff_pderiv] at hν
  exact left_ne_zero_of_mul hν
 have ht:=Koala73.Loom.highest Clipped.tag F _ hh
 have ht':=Koala73.Loom.highest DoubleCut.tag F _ hh
 change _≤Clipped.endWeight F at ht
 change _≤Bevel.topPair F at ht'
 rw[Clipped.tag_eq] at ht
 rw[DoubleCut.tag_eq] at ht'
 simp[Finsupp.single_apply] at ht ht'
 have:=Finsupp.mem_support_iff.mp h
 omega
theorem Trace.lin14{gap parity:ℕ}(τ:Trace ρ fam D S)(g:Inlet ρ fam R E)
  (hh:PrimeCase fam jets R H)(hd:590<D.natDegree)
  (hgate:floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H))
  (hu:Raw.index H=6)(ht:Clipped.endWeight H≤1)
  (hmix:pderiv 2 (pderiv 3 (toE H))≠0)
  (hpair:Bevel.topPair H=r)(hs:topSlope H=H.totalDegree+j)
  (hm:Means ρ fam E H (data14 H r 1 gap parity))
  (hE:parity=1→H.totalDegree≤13∧summit H%2=0)
  (hO:parity=2→H.totalDegree≤13∧summit H%2=1)
  (hc:sheet.check (data14 H r 1 gap parity) j x=true)
  (hl:x.lower≤altitude (131071+D.natDegree) H)
  (hr:altitude (131071+D.natDegree) H≤x.upper):False:=by
 let f:=data14 H r 1 gap parity
 have htop:Clipped.endWeight (toE H)≤1:=(Clipped.base_top _).le.trans ht
 have hz:Clipped.endWeight (toE H)=1:=le_antisymm htop (ndc1 hmix).1
 have hz':Clipped.endWeight H=1:=(Clipped.base_top (E:=E) _).symm.trans hz
 obtain⟨htest,hcut,hpad,hwin⟩:=Aster71.Step14.Sheet.terms hc
 change sheet.line f j=true at htest
 rw[Aster71.Step14.Sheet.line,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at htest
 obtain⟨⟨⟨_,hb₁,hw₁,hj⟩,hpage⟩,hrest⟩:=htest
 obtain⟨page,permit,hchain⟩:=Affine.linearPage_basic hpage
 have hwin':x.basic (f.fund j) H.totalDegree (Raw.index H) j sheet.a sheet.w sheet.z sheet.p
   (sheet.tip f) (sheet.edge f) sheet.l sheet.d sheet.c=true:=hwin
 obtain⟨hguard,hstep,hallow,plan⟩:=Bevel.Window.basic_sound hwin' (by omega) τ.tight hl hr
  (altitude_degree _ hh.prime.ne_zero)
 have hq:Banner.widthLin (toE H)≤3:=by
  refine Koala73.Loom.cap_equiv.mpr fun x hx=> ?_
  have h₁:Contact.ord x≤6:=(Koala73.Loom.highest Fin.val (toE H) _ hx).trans
   (hh.full.index.le.trans hu.le)
  have h₂:Finsupp.weight Clipped.tag x≤1:=(Koala73.Loom.highest Clipped.tag (toE H) _ hx).trans htop
  rw[Clipped.tag_eq] at h₂
  rw[Contact.ord_eq] at h₁
  change Banner.tailLin x≤3
  rw[Banner.tail_eqLin]
  omega
 have hw:=le_antisymm hq (Plane.mixed_widthLin hmix)
 obtain⟨L,hL',hAL,φ,hφ,hff⟩:=field hh.full.prime
 choose μ hμ using fun i=>precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
 have hdue:=τ.grant g hh hm hd rfl rfl hs (by intro h;cases h) (by intro h;cases h) (fun _=>hpair) (fun _=>⟨hu,ht⟩) (by intro h;cases h) hE hO hμ
 have hpay:=Bevel.Window.licensed hguard hr hdue
 have ht₀:Clipped.endWeight H≤sheet.tip f ∧
   (Clipped.endWeight H=sheet.tip f∨sheet.w-Raw.index H≤sheet.z-sheet.tip f) ∧
   Bevel.topPair H≤sheet.edge f ∧
   (Bevel.topPair H=sheet.edge f∨sheet.w-Raw.index H≤sheet.p-sheet.edge f):=by
  unfold Aster71.Step14.Sheet.tip Aster71.Step14.Sheet.edge
  by_cases he:sheet.z=sheet.w
  · rw[if_pos he,if_pos he,he,hpad he]
    exact⟨(Bevel.index_caps H).1,Or.inr le_rfl,(Bevel.index_caps H).2,Or.inr le_rfl⟩
  rw[if_neg he,if_neg he]
  exact⟨ht,Or.inl hz',hpair.le,Or.inl hpair⟩
 obtain⟨ht₀,hz₀,hp₀,hp₁⟩:=ht₀
 have allowed (d:ℕ) (hd:d≤x.trim):
   SlopeTrim.FrameBounds.allows ⟨sheet.a,sheet.w,sheet.z,sheet.p,sheet.a+sheet.w-d⟩ (toE H):=by
  unfold SlopeTrim.FrameBounds.allows
  dsimp only
  rw[base_degree,base_index,Clipped.base_top,SlopeTrim.base_pair,SlopeTrim.base_slope,hs]
  exact⟨plan.meter.size,plan.meter.width,ht₀.trans plan.meter.cap,hp₀.trans plan.meter.joint,
   plan.meter.sloped.trans (Nat.sub_le_sub_left hd _)⟩
 have hp':Bevel.topPair (toE H)=r:=(SlopeTrim.base_pair _).trans hpair
 have hs':Bevel.topSlope (toE H)=H.totalDegree+j:=(SlopeTrim.base_slope _).trans hs
 have hi':idx (toE H)=6:=(base_index _).trans hu
 have hoff:(fun i=>payAt x.level x.stride 0 (μ i))=fun i=>x.level-x.stride*μ i:=by
  funext i
  simp[payAt,Sprig.supplement]
 obtain⟨table⟩:=g.table
 have hpage':Affine.Basics (Affine.lane f.lane) H.totalDegree (Raw.index H) sheet.a sheet.w sheet.l sheet.d:=
  hu.symm ▸ page
 have hpermit:LinearPermit H.totalDegree (Raw.index H) sheet.a sheet.w sheet.alt:=hu.symm ▸ permit
 by_cases hzero:sheet.cut=0
 · rw[if_pos hzero] at hrest
   rw[Aster71.Step14.Sheet.bare,Bool.and_eq_true,decide_eq_true_eq] at hrest
   have hA:SlopeTrim.FrameBounds.allows ⟨sheet.a,sheet.w,sheet.z,sheet.p,sheet.a+sheet.w⟩ (toE H):=
    allowed 0 (Nat.zero_le _)
   have hand:=SlopeTrim.Bare.direct hrest.1.1 hrest.1.2 hw₁ hb₁ hj hφ
    (base_ne hh.prime.ne_zero) hA (base_degree _) hi' hz hp' hs' hw
   have charge:=Nodes.double_bound hand (by decide:0<9) hrest.2
   obtain⟨n,hn,y,hy,hroof,h₀⟩:=SlopeTrim.weighted_vault hh.toAtom τ.positive ht₀ hz₀ hp₀ hp₁ hs
    (Nat.sub_le _ _) SlopeTrim.linear_ord (bdr:=sheet.fast.cost 5 9) (π:=S.swap sheet.l)
    (fun P hv=>Bevel.stable_axis S P hv) hμ IRSProfile.card_index hpay hφ plan charge
   rw[hoff] at hy
   have ho:Affine.MixedLin f.lane H.totalDegree (Raw.index H) sheet.alt 0 sheet.l sheet.d n
     (sheet.fast.cost 5 9 n):=by
    rw[hu]
    have hk:3*n/4≤6*sheet.w/(6*radius 6):=by rw[show 6*radius 6=6 by decide];omega
    obtain⟨s,y,hs,hy,hO⟩:=Affine.line_march page.positive hk hchain
    rw[Nodes.cost,bdr,show 6*radius 5=12 by decide,show 9*n/12=3*n/4 by omega]
    exact⟨s,y,by omega,hy,hO⟩
   exact rejectMExtra (χ:=f.lane) hh.full table hh.large hgate hm.money hh.band (hh.toAtom.short g.seed)
    hpermit htop hmix hw hφ hff ρ h₀ (SlopeTrim.widen_linear hroof) hpage' ho
    τ.tight hstep (fun z hz i j h₁ h₂=>τ.further hh (by omega) hμ hφ hallow hy hz h₁ h₂)
 rw[if_neg hzero] at hrest
 simp only[Aster71.Step14.Sheet.paired,Bool.and_eq_true,decide_eq_true_eq] at hrest
 obtain⟨⟨hr₂,hz₂,hp₂,hy₂,hY₂,hy₃,hY₃,hg⟩,hnodes⟩:=hrest
 have hA:=allowed sheet.cut hcut
 rw[hz₂,hp₂] at hA
 have hp₂':Bevel.topPair (toE H)=2:=hp'.trans hr₂
 have hand:=SlopeTrim.PairOrder.direct page.large hy₂ hY₂ page.residual hy₃ hY₃ hw₁ hb₁ hg
  hφ (base_ne hh.prime.ne_zero) hA (base_degree _) hi' hz hp₂' hs'
 have charge:=Nodes.bound hand (by decide:0<6) hnodes
 let A:SlopeTrim.FrameBounds:=⟨sheet.a,sheet.w,sheet.z,sheet.p,sheet.a+sheet.w-sheet.cut⟩
 have charge': ∑t∈range (sheet.w+1),SlopeTrim.increment A (A.residual (toE H)) DoubleCut.tag
   (Bevel.topPair (toE H)) t*sheet.fast.cost 6 6 t≤ sheet.c:=by
  unfold A
  rw[hz₂,hp₂]
  exact charge
 obtain⟨n,hn,y,hy,hroof,h₀⟩:=SlopeTrim.weighted_vault hh.toAtom τ.positive ht₀ hz₀ hp₀ hp₁ hs
  (Nat.sub_le_sub_left hcut _) SlopeTrim.tag_ord (bdr:=sheet.fast.cost 6 6) (π:=S.swap sheet.l)
  (fun P hv=>Bevel.stable_axis S P hv) hμ IRSProfile.card_index hpay hφ plan charge'
 rw[hoff] at hy
 rw[hz₂,hp₂] at hroof
 have ho:Affine.MixedPair f.lane H.totalDegree (Raw.index H) sheet.alt 0 sheet.l sheet.d n
   (sheet.fast.cost 6 6 n):=by
  rw[hu]
  have hk:6*n/(6*radius 6)≤6*sheet.w/(6*radius 6):=
   Nat.div_le_div_right (Nat.mul_le_mul_left 6 hn)
  obtain⟨s,y,hs,hy,hO⟩:=Affine.line_march page.positive hk hchain
  rw[show 6*radius 6=6 by decide] at hs
  exact⟨s,y,by omega,hy,hO⟩
 have hW:DoubleCut.spanIndex 2 (toE H)=4:=(SlopeTrim.span_two _).trans (by rw[hp₂'])
 exact rejectPairExtra (χ:=f.lane) hh.full table hh.large hgate hm.money hh.band (hh.toAtom.short g.seed)
  hpermit htop hmix hW hφ hff ρ h₀ (SlopeTrim.widen_tag hroof) hpage' ho
  τ.tight hstep (fun z hz i j h₁ h₂=>τ.further hh (by omega) hμ hφ hallow hy hz h₁ h₂)
end Aster71.Swell
end
end
section
set_option maxHeartbeats 3100000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Clipped Bevel
open Aster71.Contact.Triple
open Aster71.Step14
open Aster71.Contact.Triple.LineEight
variable{f:Info}{x:Bevel.Window}{sheet:Aster71.Step14.Sheet}
inductive Ready14(b u r t g i j:ℕ):Prop where
 | fixed (h:Aster71.Step14.Covered ⟨b,u,r,t,0,0⟩ g i j)
 | pair (h₁:Aster71.Step14.Covered ⟨b,u,r,t,1,0⟩ g i j) (h₂:Aster71.Step14.Covered ⟨b,u,r,t,2,0⟩ g i j)
 | both (ht:t=1) (hb:b≤13) (h₁:Aster71.Step14.Covered ⟨b,u,r,t,1,1⟩ g i j) (h₂:Aster71.Step14.Covered ⟨b,u,r,t,1,2⟩ g i j)
  (h₃:Aster71.Step14.Covered ⟨b,u,r,t,2,1⟩ g i j)(h₄:Aster71.Step14.Covered ⟨b,u,r,t,2,2⟩ g i j)
theorem Ready14.get(g:Inlet ρ fam R E)(hh:PrimeCase fam jets R H)
  (h:Ready14 H.totalDegree (Raw.index H) r t v i j):
  ∃gap parity:ℕ,Means ρ fam E H (data14 H r t gap parity) ∧
   (parity=1→H.totalDegree≤13∧summit H%2=0) ∧
   (parity=2→H.totalDegree≤13∧summit H%2=1) ∧
   (t=2→parity=0) ∧
   Aster71.Step14.Covered (data14 H r t gap parity) v i j:=by
 have hsplit:∃gap:ℕ,(gap=1∨gap=2)∧ ∀p,Means ρ fam E H (data14 H r t gap p):=by
  by_cases hg:na7V ρ fam E H
  · exact⟨1,Or.inl rfl,fun _=>⟨by simpa[data14,Info.lane,Affine.lane,Affine.budget] using hh.large,fun _=>hg⟩⟩
  have hv:264939999999999998<(hits fam jets H).card:=by
   have hs:=card_filter_add_card_filter_not (s:=fam.labels)
    (fun z=>eval (jets z) (toE H)=0)
   rw[←g.seed.count] at hs
   unfold na7V at hg
   unfold hits locus
   clear * - hg hs
   omega
  exact⟨2,Or.inr rfl,fun _=>⟨by simpa[data14,Info.lane,Affine.lane,Affine.budget] using hv,fun h=>by cases h⟩⟩
 obtain⟨gap,hg,hm⟩:=hsplit
 cases h with
 | fixed h=>exact⟨0,0,Means.standard hh rfl,by omega,by omega,by omega,h⟩
 | pair h₁ h₂=>
  refine⟨gap,0,hm 0,by omega,by omega,by omega,?_⟩
  rcases hg with rfl|rfl
  · exact h₁
  exact h₂
 | both ht hb h₁ h₂ h₃ h₄=>
  by_cases he:summit H%2=0
  · refine⟨gap,1,hm 1,fun _=>⟨hb,he⟩,by omega,by omega,?_⟩
    rcases hg with rfl|rfl
    · exact h₁
    exact h₃
  refine⟨gap,2,hm 2,by omega,fun _=>⟨hb,by omega⟩,by omega,?_⟩
  rcases hg with rfl|rfl
  · exact h₂
  exact h₄
theorem ns9T(H:Form k):Bevel.topPair H≤H.totalDegree:=by
 refine Finset.sup_le fun x hx=> ?_
 refine le_trans ?_ (show x.degree≤H.totalDegree from le_totalDegree hx)
 rw[DoubleCut.tag_eq,deg_eq]
 omega
theorem ncR6(hi:Raw.index H≤7):Bevel.topPair H≤3:=by
 refine Finset.sup_le fun x hx=> ?_
 have h:ord x≤Raw.index H:=Finset.le_sup (f:=Finsupp.weight Fin.val) hx
 rw[ord_eq] at h
 rw[DoubleCut.tag_eq]
 omega
theorem nr2W{F:MvPolynomial Coord E}(hu:idx F=7)(ht:Clipped.endWeight F≤1)
  (hm:pderiv 2 (pderiv 3 F)=0):Banner.width F≤6:=by
 refine Finset.sup_le fun x hx=> ?_
 have h:ord x≤7:=(Koala73.Loom.highest Fin.val F _ hx).trans hu.le
 have h':Finsupp.weight Clipped.tag x≤1:=(Koala73.Loom.highest Clipped.tag F _ hx).trans ht
 rw[Clipped.tag_eq] at h'
 rw[ord_eq] at h
 change Banner.tail x≤6
 rw[Banner.tail_eq]
 by_contra! hhigh
 have he:x 3=1∧x 2=2:=by omega
 obtain⟨y,rfl⟩:=lower_term (show 0<x 3 by omega)
 simp[Finsupp.single_apply] at he
 obtain⟨z,rfl⟩:=lower_term (show 0<y 2 by omega)
 have hz:z 3=0∧z 2=1:=by
  simp[Finsupp.single_apply] at he
  omega
 have hzero:=congrArg (fun f:MvPolynomial Coord E=>f.coeff z) hm
 have hunit:(1:E)+1≠0:=by
  rw[one_add_one_eq_two]
  exact_mod_cast (CharP.cast_eq_zero_iff E 2130706433 2).not.mpr (by decide)
 simp only[coeff_pderiv,Finsupp.add_apply,Finsupp.single_eq_of_ne (by decide:(3:Coord)≠2),
  hz.1,hz.2,add_zero,Nat.cast_zero,Nat.cast_one,zero_add,mul_one] at hzero
 exact mul_ne_zero (mem_support_iff.mp hx) hunit hzero
end Aster71.Swell
end
end
section
set_option maxHeartbeats 3100000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Clipped Bevel
open Aster71.Contact.Triple
open Aster71.Step14
open Aster71.Contact.Triple.LineEight
variable{f:Info}{x:Bevel.Window}{sheet:Aster71.Step14.Sheet}
theorem nv4a(hb:9≤b)(ht:b≤13):
  569250000000000*firstCost (↑(b-1:ℕ)) 5+discard b 7≤(income b 7:ℚ):=by
 have h:569250000000000*180*(6*(b-1)*5^2)+Tests.fee b 7 b 7 ≤
   720*income b 7+569250000000000*180*(3*5^3):=by
  interval_cases b<;>decide+kernel
 have hh:=graph_cleared h
 push_cast at hh
 unfold firstCost
 norm_num at hh ⊢
 exact hh
theorem nB34(g:Inlet ρ fam R E)(hh:PrimeCase fam jets R H)
  (hu:Raw.index H=7)(hb:9≤H.totalDegree)(ht:H.totalDegree≤13)
  (he:Clipped.endWeight H≤1)(hd:pderiv 2 (pderiv 3 (toE H))=0):False:=by
 obtain⟨table⟩:=g.table
 have he':Clipped.endWeight (toE H)≤1:=(Clipped.base_top _).le.trans he
 have hf:=hh.full.graph_countC_five table (hh.toAtom.short g.seed)
  (show Raw.index H=5+2 from hu) (show H.totalDegree-1≤17 by omega)
  (by decide) (by decide) he' hd (by omega) (by omega)
  (show firstCost (↑(H.totalDegree-1:ℕ)) 5≤firstCost (↑(H.totalDegree-1:ℕ)) 5 from le_rfl)
 rw[hu] at hf
 apply hh.large.not_ge
 rw[hu]
 exact(Nat.cast_le (α:=ℚ)).mp (hf.trans (by simpa only[Nat.cast_ofNat] using nv4a hb ht))
theorem nv39(h:(u=5∧b=15)∨(u=6∧2≤b∧b≤17)∨(u=7∧9≤b∧b≤17)):
  floorCash u≤cash b u:=by
 rcases h with ⟨rfl,rfl⟩|⟨rfl,hl,hr⟩|⟨rfl,hl,hr⟩
 · decide+kernel
 · interval_cases b<;>decide+kernel
 interval_cases b<;>decide+kernel
theorem Trace.nej8(τ:Trace ρ fam D S)(g:Inlet ρ fam R E)
  (hh:PrimeCase fam jets R H)(hd:590<D.natDegree)
  (hgate:floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H))
  (hu:Raw.index H≤7)(ht:Clipped.endWeight H=2)
  (hs:topSlope H=H.totalDegree+v)
  (hl:i≤ altitude (131071+D.natDegree) H)(hr:altitude (131071+D.natDegree) H<j)
  (hc:Ready14 H.totalDegree (Raw.index H) (Bevel.topPair H) 2 v i j):False:=by
 obtain⟨gap,p,hm,_,_,hp,hc⟩:=hc.get g hh
 obtain rfl:=hp rfl
 obtain⟨sheet,x,h₁,h₂,hc⟩:=hc _ hl hr
 exact τ.quad14 g hh hd hgate hu ht rfl (ncR6 hu) hs hm hc h₁ h₂
theorem Trace.nz4c(τ:Trace ρ fam D S)(g:Inlet ρ fam R E)
  (hh:PrimeCase fam jets R H)(hd:590<D.natDegree)
  (hgate:floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H))
  (hu:Raw.index H=6)(ht:Clipped.endWeight H≤1)
  (hmix:pderiv 2 (pderiv 3 (toE H))≠0)
  (hs:topSlope H=H.totalDegree+v)
  (hl:i≤ altitude (131071+D.natDegree) H)(hr:altitude (131071+D.natDegree) H<j)
  (hc:Ready14 H.totalDegree (Raw.index H) (Bevel.topPair H) 1 v i j):False:=by
 obtain⟨gap,p,hm,hE,hO,_,hc⟩:=hc.get g hh
 obtain⟨sheet,x,h₁,h₂,hc⟩:=hc _ hl hr
 exact τ.lin14 g hh hd hgate hu ht hmix rfl hs hm hE hO hc h₁ h₂
inductive PlainReady14(b u g i j:ℕ):Prop where
 | fixed (h:Aster71.Step14.Covered ⟨b,u,3,0,0,0⟩ g i j)
 | pair (h₁:Aster71.Step14.Covered ⟨b,u,3,0,1,0⟩ g i j)
   (h₂:Aster71.Step14.Covered ⟨b,u,3,0,2,0⟩ g i j)
 | crest (h:∀d,b+g≤d+u→d≤b→ Aster71.Step14.Covered ⟨b,u,3,0,0,d⟩ g i j)
theorem Trace.nej7(τ:Trace ρ fam D S)(g:Inlet ρ fam R E)
  (hh:PrimeCase fam jets R H)(hd:590<D.natDegree)
  (hgate:floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H))
  (hcase:(Raw.index H=5∧H.totalDegree=15)∨(Raw.index H=7∧14≤H.totalDegree∧H.totalDegree≤17))
  (ht:Clipped.endWeight H≤1)
  (hw:3≤Banner.width (toE H)∧Banner.width (toE H)≤6)
  (hs:topSlope H=H.totalDegree+v)
  (hl:i≤ altitude (131071+D.natDegree) H)(hr:altitude (131071+D.natDegree) H<j)
  (hc:PlainReady14 H.totalDegree (Raw.index H) v i j):False:=by
 have finish (gap p:ℕ) (hm:Means ρ fam E H (data14 H 3 0 gap p))
   (hp:p=0∨3≤p)
   (hcre:3≤p→ ∃y∈H.support,Finsupp.weight slope y=topSlope H∧y.degree=p)
   (cv:Aster71.Step14.Covered (data14 H 3 0 gap p) v i j):False:=by
  obtain⟨sheet,x,h₁,h₂,hc⟩:=cv _ hl hr
  exact τ.nu4R g hh hd hgate hcase ht hw hs hm hp hcre hc h₁ h₂
 cases hc with
 | fixed cv=>exact finish 0 0 (Means.standard hh rfl) (Or.inl rfl) (by omega) cv
 | pair h₁ h₂=>
  by_cases hg:na7V ρ fam E H
  · refine finish 1 0 ⟨?_,fun _=>hg⟩ (Or.inl rfl) (by omega) h₁
    simpa[data14,Info.lane,Affine.lane,Affine.budget] using hh.large
  have hv:264939999999999998<(hits fam jets H).card:=by
   have hs:=card_filter_add_card_filter_not (s:=fam.labels)
    (fun z=>eval (jets z) (toE H)=0)
   rw[←g.seed.count] at hs
   unfold na7V at hg
   unfold hits locus
   clear * - hg hs
   omega
  refine finish 2 0 ⟨?_,fun h=>by cases h⟩ (Or.inl rfl) (by omega) h₂
  simpa[data14,Info.lane,Affine.lane,Affine.budget] using hv
 | crest cv=>
  obtain⟨y,hy,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hh.prime.ne_zero)
   (fun z=>Finsupp.weight slope z)
  have ht':Finsupp.weight slope y=topSlope H:=he.symm
  have hd':y.degree≤H.totalDegree:=le_totalDegree hy
  have hw':Contact.ord y≤Raw.index H:=Finset.le_sup (f:=fun z:Shape=>Contact.ord z) hy
  have hmin:H.totalDegree+v≤y.degree+Raw.index H:=by
   clear * - ht' hw' hs
   rw[slope_eq] at ht'
   rw[Contact.ord_eq] at hw'
   omega
  have hn:3≤y.degree:=by clear * - hmin hcase;omega
  exact finish 0 y.degree (Means.standard hh rfl) (Or.inr hn) (fun _=>⟨y,hy,ht',rfl⟩)
   (cv y.degree hmin hd')
end Aster71.Swell
end
end
section
set_option maxHeartbeats 24000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false

namespace Aster71.Step14
open Bevel
private def sc0 : Sheet := ⟨910000,341209,80321,160386,160642,5838641,13707,7567935842220117206270216,0,0,⟨65061600,[⟨1732,65871614⟩,⟨8727,66190665⟩,⟨22937,68766987⟩,⟨42300,75932624⟩,⟨66013,88988307⟩,⟨93594,107902994⟩,⟨124710,131955713⟩,⟨159110,160369766⟩,⟨196595,192535975⟩,⟨237006,228018947⟩,⟨280207,266504468⟩,⟨326082,307761542⟩,⟨398077,373861197⟩]⟩,⟨0,[]⟩⟩
private def sc1 : Sheet := ⟨650000,256257,59227,118452,118454,4049500,6825,2225722973336915444513650,0,0,⟨46371473,[⟨1234,46948855⟩,⟨6397,47192774⟩,⟨16885,49158667⟩,⟨31176,54602136⟩,⟨48678,64453601⟩,⟨69036,78630762⟩,⟨92002,96565452⟩,⟨117391,117679035⟩,⟨145059,141530644⟩,⟨174885,168073895⟩,⟨206771,197479102⟩,⟨240630,228711527⟩,⟨298966,282532852⟩]⟩,⟨0,[]⟩⟩
private def sc2 : Sheet := ⟨910000,340197,80236,159367,160472,5853426,13682,7514680656406744843180952,0,0,⟨65096314,[⟨1733,65906754⟩,⟨8702,66223261⟩,⟨22859,68779561⟩,⟨42150,75893317⟩,⟨65775,88865061⟩,⟨93253,107673119⟩,⟨124253,131605547⟩,⟨158525,159889734⟩,⟨195871,191918066⟩,⟨236131,227254090⟩,⟨279171,265584962⟩,⟨324876,306680260⟩,⟨396896,372790086⟩]⟩,⟨0,[]⟩⟩
private def sc3 : Sheet := ⟨650000,255281,59001,118000,118002,4049500,6825,2202423317108981976535188,0,0,⟨46326556,[⟨1233,46903376⟩,⟨6376,47145656⟩,⟨16824,49098728⟩,⟨31060,54508499⟩,⟨48496,64305293⟩,⟨68775,78410033⟩,⟨91653,96261390⟩,⟨116945,117282915⟩,⟨144507,141034422⟩,⟨174219,167446601⟩,⟨205982,196738268⟩,⟨239712,227851618⟩,⟨297827,281468950⟩]⟩,⟨0,[]⟩⟩
private def sc4 : Sheet := ⟨910000,339875,79810,158764,159620,5708149,13640,7448739029820810593149157,0,0,⟨64265336,[⟨1711,65065467⟩,⟨8648,65383177⟩,⟨22742,67948475⟩,⟨41945,75079054⟩,⟨65464,88061762⟩,⟨92819,106855701⟩,⟨123679,130739527⟩,⟨157796,158942595⟩,⟨194973,190862014⟩,⟨235052,226066973⟩,⟨277898,264246774⟩,⟨323396,305173137⟩,⟨396520,372297764⟩]⟩,⟨0,[]⟩⟩
private def sc5 : Sheet := ⟨650000,253331,58551,117100,117102,4049500,6825,2156395469748634260463054,0,0,⟨46236682,[⟨1231,46812379⟩,⟨6335,47051488⟩,⟨16703,48979181⟩,⟨30830,54322398⟩,⟨48132,64009039⟩,⟨68256,77971223⟩,⟨90959,95656904⟩,⟨116058,116495276⟩,⟨143408,140046656⟩,⟨172893,166197579⟩,⟨204413,195264932⟩,⟨237885,226140131⟩,⟨295552,279343943⟩]⟩,⟨0,[]⟩⟩
private def sc6 : Sheet := ⟨910000,339371,80391,159053,160782,5669153,13672,7453658757570692793465085,0,0,⟨64021121,[⟨1704,64818221⟩,⟨8673,65140070⟩,⟨22831,67737583⟩,⟨42123,74951001⟩,⟨65750,88063125⟩,⟨93230,107013271⟩,⟨124232,131066509⟩,⟨158506,159446152⟩,⟨195854,191548397⟩,⟨236117,226942755⟩,⟨279160,265319778⟩,⟨324867,306451310⟩,⟨395932,371692146⟩]⟩,⟨0,[]⟩⟩
private def sc7 : Sheet := ⟨650000,243459,56269,112536,112538,4225000,6825,1943884357020602676608872,0,0,⟨46764165,[⟨1245,47346361⟩,⟨6149,47564489⟩,⟨16110,49327882⟩,⟨29684,54247618⟩,⟨46307,63253135⟩,⟨65643,76363948⟩,⟨87455,93096901⟩,⟨111570,112914577⟩,⟨137848,135385888⟩,⟨166177,160199867⟩,⟨196462,188085078⟩,⟨228622,217747478⟩,⟨284035,268868714⟩]⟩,⟨0,[]⟩⟩
private def sc8 : Sheet := ⟨910000,338943,80450,158079,160900,5702157,13667,7437732070866025279170129,0,0,⟨64187871,[⟨1708,64987038⟩,⟨8659,65306338⟩,⟨22778,67883619⟩,⟨42018,75045992⟩,⟨65581,88078470⟩,⟨92987,106933182⟩,⟨123906,130884521⟩,⟨158087,159157713⟩,⟨195335,191151362⟩,⟨235489,226432445⟩,⟨278415,264691527⟩,⟨324000,305702483⟩,⟨395433,371266753⟩]⟩,⟨0,[]⟩⟩
private def sc9 : Sheet := ⟨650000,252681,58400,116798,116800,4225000,6825,2152800247122951856208057,0,0,⟨47201046,[⟨1256,47788703⟩,⟨6346,48021520⟩,⟨16686,49901479⟩,⟨30776,55128666⟩,⟨48031,64646975⟩,⟨68101,78429171⟩,⟨90743,95947150⟩,⟨115775,116635680⟩,⟨143052,140051835⟩,⟨172458,166081240⟩,⟨203893,195067873⟩,⟨237276,225859202⟩,⟨294794,278923462⟩]⟩,⟨0,[]⟩⟩
private def sc10 : Sheet := ⟨910000,338699,79661,159201,159322,5770419,13590,7401245383513709131341813,0,0,⟨64560878,[⟨1718,65364671⟩,⟨8658,65681102⟩,⟨22757,68236869⟩,⟨41969,75345834⟩,⟨65497,88298661⟩,⟨92864,107065667⟩,⟨123737,130929788⟩,⟨157868,159121022⟩,⟨195061,191036168⟩,⟨235157,226242173⟩,⟨278021,264427180⟩,⟨323538,305362054⟩,⟨395148,371113791⟩]⟩,⟨0,[]⟩⟩
private def sc11 : Sheet := ⟨910000,340311,80335,154509,160670,6183620,13684,7546592728718367458137178,0,0,⟨66919735,[⟨1781,67752789⟩,⟨8647,68051449⟩,⟨22595,70469479⟩,⟨41601,77232829⟩,⟨64877,89663343⟩,⟨91950,107834959⟩,⟨122492,131105201⟩,⟨156257,158725974⟩,⟨193052,190092061⟩,⟨232717,224758970⟩,⟨275122,262409393⟩,⟨320151,302805697⟩,⟨397029,373281226⟩]⟩,⟨0,[]⟩⟩
private def sc12 : Sheet := ⟨650000,248187,57362,114722,114724,4225000,6825,2049220232693400856083912,0,0,⟨46988657,[⟨1251,47573659⟩,⟨6250,47799271⟩,⟨16406,49622272⟩,⟨30244,54698845⟩,⟨47192,63967277⟩,⟨66904,77421914⟩,⟨89142,94557763⟩,⟨113727,114821970⟩,⟨140518,137778586⟩,⟨169399,163197414⟩,⟨200274,191667101⟩,⟨233060,221907353⟩,⟨289551,274023642⟩]⟩,⟨0,[]⟩⟩
private def sc13 : Sheet := ⟨910000,340735,79755,158385,159510,5845004,13623,7504335109967140536756739,0,0,⟨65074751,[⟨1732,65884927⟩,⟨8658,66197591⟩,⟨22729,68724259⟩,⟨41902,75760450⟩,⟨65383,88605113⟩,⟨92694,107250090⟩,⟨123504,130994261⟩,⟨157567,159073114⟩,⟨194685,190880561⟩,⟨234699,225981079⟩,⟨277477,264063310⟩,⟨322902,304894712⟩,⟨397524,373393525⟩]⟩,⟨0,[]⟩⟩
private def sc14 : Sheet := ⟨650000,251707,58175,116348,116350,4225000,6825,2130065492087771881626333,0,0,⟨47155096,[⟨1255,47742178⟩,⟨6325,47973408⟩,⟨16625,49840902⟩,⟨30661,55035564⟩,⟨47849,64499378⟩,⟨67842,78210954⟩,⟨90396,95645788⟩,⟨115331,116242269⟩,⟨142503,139559137⟩,⟨171795,165456204⟩,⟨203109,194331140⟩,⟨236362,225002470⟩,⟨293658,277861813⟩]⟩,⟨0,[]⟩⟩
theorem njW2 : Covered ⟨8,7,3,2,0,0⟩ 0 1350000 1590001 :=
  PackedStep14.Scheck [(sc0,84553,[0xa14af63eaa1bd3f7450d62d561b2,0xa27f00c6ebbaca480c4d62d5d9a5,0xa3328a1a318b229dee8d62d61f5a]),(sc1,72392,[0x2eaaf974352558e51c099f16ac11,0x2f160962a2be8dd292899f573c57,0x2f50ac22d39bad4cfac95a978963,0x2f97a2e748461ce2c5895a97ea98,0xc002fd85d439489586f93895a9842f0])] (by decide +kernel)
theorem njW5 : Covered ⟨8,7,3,2,0,0⟩ 1 1350000 1590001 :=
  PackedStep14.Scheck [(sc2,85686,[0xa0721b098a50ad9be68d5c955bd8,0xa19b489926e9f0d1a90d5c95d059,0xa242d91ee27da61edccd5c9611db]),(sc3,72116,[0x2e4ad818ab5421fb788996169bec,0x2eb2d1a925228e38aa8996572989,0x2ee9f5345541cb6686095a977257,0x2f305496045b2bf1f0c95ad7d3fb,0x154002f82bfdb6835533b80c95ad842f0])] (by decide +kernel)
theorem njW8 : Covered ⟨8,7,3,2,0,0⟩ 2 1350000 1590001 :=
  PackedStep14.Scheck [(sc4,86964,[0x9fd252bad450089dc24d52155685,0xa0ee9dd0da612f1f830d5215c6b0,0xa18fa44dae8d25aa17cd5216060c]),(sc5,71566,[0x2d9b8054f3aaf243370985569284,0x2e01da137d8ef655cd89859720d2,0x2e4823bd3d94c181588963178133,0x2e8d8bf2ae21586c4b894897e2be,0xc002ed1b309d518d9e6e289489842f0])] (by decide +kernel)
theorem njX1 : Covered ⟨8,7,3,2,0,0⟩ 3 1350000 1590001 :=
  PackedStep14.Scheck [(sc6,89850,[0x9fe295e3848f0c9001cd5a155030,0xa0f5c74774f00c7cc30d5a15bc79,0xa18d5cc4e49395e9e58d5a15f7f7]),(sc7,68777,[0x2a497ff6496b1b5e620932968452,0x2a9f55d59e19fb0e260932970930,0x2ace0d0361e54dada8890bd74f54,0x2afc0c82756563330e8901d79726,0x2b319c11bd9e814a05c8fed7eb3b,0x84002b6a57ae4edd082c5a48fed842f0])] (by decide +kernel)
theorem njX5 : Covered ⟨8,7,3,2,0,0⟩ 4 1350000 1590001 :=
  PackedStep14.Scheck [(sc8,94172,[0x9f8d288c5be7b5b31e8d58d54b79,0xa0962586d3881ffc740d58d5b3fa,0xa1279aa16eec2ffd4b0d58d5ed33]),(sc9,71382,[0x2d489fd5c43559baab497c5669e0,0x2da5686a324d73ae7ac97c56ec00,0x2de048ab6af63f90ff095f573cab,0x2e1c141e723c93788709561790da,0x2e5b60c988c9e16d9cc93ed7eaa8,0x14002e997fb28b81b5a76f093ed842f0])] (by decide +kernel)
theorem njX9 : Covered ⟨8,7,3,2,0,0⟩ 5 1350000 1590001 :=
  PackedStep14.Scheck [(sc10,101212,[0x9ed485ffe450e6309fcd45954cbf,0x9fd1b077da10ccf350cd4595b18a,0xa0596bcf51759003538d4595e772]),(sc9,71382,[0x2d3edb595becaa8a22097a965a6a,0x2d95e898e6a18d41db497a96d499,0x2dca199e60f7c891fe495f971bbe,0x2e059c04d3c7e5605b495f976fc2,0x2e41c8968a72313b4b4950d7c47e,0x2e85a8f04ac2c8eb02493dd8252d,0x14002e9aabc1ec27a36a2b493dd842f0])] (by decide +kernel)
theorem njY3 : Covered ⟨8,7,3,2,0,0⟩ 6 1350000 1590001 :=
  PackedStep14.Scheck [(sc11,113379,[0xa04731a3a0d0bb0abe8d5d1555fb,0xa146a8613d9130af9ccd5d15ba2f,0xa1c8f9cb3f9617f5274d5d15ed2d]),(sc12,80040,[0x2bce88b1a5811c786b0955567498,0x2c272c55fb85474e41095556f717,0x2c5a8f85984910f6c909359740bd,0x2c8c9f7f43713b6281092c978acd,0x2cc0bef863223e61c8091997d86a,0x2cfec9d818faf127ed09199834ef,0x14002d084c7102519705d789199842f0])] (by decide +kernel)
theorem njY7 : Covered ⟨8,7,3,2,0,0⟩ 7 1350000 1590001 :=
  PackedStep14.Scheck [(sc13,135420,[0xa0b28ad24b4b9acc93cd4dd580bc,0xa1984f40b5a7bd022c8d4dd5db29]),(sc14,84951,[0x2ceb238f4aa340c5fe8970165c5e,0x2d475615017bbcd7e8897016df39,0x2d7b15846d8b83ff60895357268a,0x2db46b8ecec063b516095357786f,0x2deee015f46ac5c9de4949d7cbbc,0x2e2da4a65b0c99a6ec893398262e,0x14002e41bf27f6808868c809339842f0])] (by decide +kernel)
end Aster71.Step14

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
open Aster71.Step14
open Aster71.Contact.Triple.LineEight
variable {f : Info} {x : Bevel.Window} {sheet : Aster71.Step14.Sheet}

theorem Trace.routeEightSeven (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hd : 590<D.natDegree)
    (hb : H.totalDegree=8) (hu : Raw.index H=7) (ht : Clipped.endWeight H=2)
    (hp : Bevel.topPair H=3) (hs : topSlope H=H.totalDegree+v)
    (hv₁ : v≤7)
    (hl : 1350000 ≤ altitude (131071+D.natDegree) H)
    (hr : altitude (131071+D.natDegree) H < 1590001) : False := by
  have hc : Ready14 8 7 3 2 v 1350000 1590001 := by
    clear * - hv₁
    interval_cases v
    · exact .fixed njW2
    · exact .fixed njW5
    · exact .fixed njW8
    · exact .fixed njX1
    · exact .fixed njX5
    · exact .fixed njX9
    · exact .fixed njY3
    · exact .fixed njY7
  have hgate : floorCash (Raw.index H) ≤ cash H.totalDegree (Raw.index H) := by
    rw [hu,hb]
    decide +kernel
  refine τ.nej8 g hh hd hgate hu.le ht hs hl hr ?_
  rw [hb,hu,hp]
  exact hc

end Aster71.Swell
end
end
end
section
section
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Clipped Bevel
theorem Trace.haltAtHeight(τ:Trace ρ fam D S)(g:Inlet ρ fam R E)
  (hh:PrimeCase fam jets R H)(hu:Raw.index H≤12)
  (hp:AtHeight H.totalDegree (Raw.index H) D.natDegree):False:=by
 let d:=131071+D.natDegree
 have hd:d≤131994:=(Nat.add_le_add_left τ.short 131071).trans (by decide)
 have hL:altitude d H≤(H.totalDegree+Raw.index H)*178286:=by
  by_contra! he
  exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le hd τ.fits).le
 have⟨hlo,hhi⟩:=slope_range H
 obtain⟨a,w,l,d₀,c,p,L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩:=
  hp (altitude d H) (topSlope H-H.totalDegree)
   (altitude_degree d hh.prime.ne_zero) hL (by omega)
 rw[Nat.add_sub_of_le hlo] at hS hS'
 have hq:=(Banner.width_bound (toE H)).trans hh.full.index.le
 obtain⟨r,hr,hs⟩:=p.supply _ (full_width hh hu) hq
 obtain⟨L,hL',hAL,φ,hφ,hf⟩:=field hh.full.prime
 choose μ hμ using fun i=>precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
 obtain⟨n,hn,y,hy,hroof,h₀⟩:=Bevel.interpolateFull hh.toAtom τ.positive
  (Bevel.index_caps H).1 le_rfl (Bevel.index_caps H).2 le_rfl hS hS'
  (bdr:=r) (π:=S.swap l) (fun P hv=>Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr
 obtain⟨table⟩:=g.table
 exact rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
  ρ h₀ hroof p.toBasics (hs n hn) τ.short he
  (fun z hz i j h₁ h₂=>τ.further hh hu hμ hφ hallow hy hz h₁ h₂)
end Aster71.Swell
end
end
section
set_option maxHeartbeats 24000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Step14
open Bevel Swell
variable{a b w z p r u i j t l y g d c q v χ L h M:ℕ}
variable{k:Info}{s:Sheet}{x:Window}
private def nk7u:Sheet:=⟨650000,243123,243123,243123,0,11771420,10243,2097815769316260457199358,358912,0,⟨35309213,[⟨940,35745958⟩,⟨5484,35992766⟩,⟨14715,37965087⟩,⟨27294,43323429⟩,⟨42699,52752214⟩,⟨60617,65960232⟩,⟨80831,82344051⟩,⟨103178,101388946⟩,⟨127529,122731863⟩,⟨153782,146126451⟩,⟨181846,171394141⟩,⟨211648,198407233⟩,⟨243123,227066279⟩,⟨283643,264299454⟩]⟩,⟨0,[]⟩⟩
private theorem nk7w:nk7u.goodEight ⟨8,7,3,0,0,0⟩=true :=Kq
private theorem nk7v:CoveredEight ⟨8,7,3,0,0,0⟩ 3 1350000 1429212:=
 scannedEight (xs:=[⟨1350000,1387389,63471,560252,10243,3295220216918575501820,0,0,0,0⟩,
  ⟨1387390,1409579,63471,561527,10243,3313718858842779714278,0,0,0,0⟩,
  ⟨1409580,1422214,63471,562253,10243,3324275573799572282282,0,0,0,0⟩,
  ⟨1422215,1429211,63471,562655,10243,3330128311844177133199,0,0,0,0⟩]) nk7w Kq
private def nk7x:Sheet:=⟨1007500,382073,382073,382073,0,17999999,15592,12580424774364995095578799,559720,0,⟨54520245,[⟨1451,55194683⟩,⟨11012,55902082⟩,⟨30434,61407400⟩,⟨56899,75496751⟩,⟨89311,98529146⟩,⟨127009,128986373⟩,⟨169539,165443047⟩,⟨216556,206953469⟩,⟨267792,252916584⟩,⟨323026,302927255⟩,⟨382073,356695806⟩,⟨445751,415339469⟩]⟩,⟨0,[]⟩⟩
private theorem nc5S:nk7x.goodEight ⟨8,7,3,0,0,0⟩=true :=Kq
private theorem nk7y:CoveredEight ⟨8,7,3,0,0,0⟩ 3 1429212 1546298:=
 scannedEight (xs:=[⟨1429212,1461733,99886,872636,15596,19881659606693475340410,0,0,0,0⟩,
  ⟨1461734,1493064,99886,875377,15596,20035812716470747127105,0,0,0,0⟩,
  ⟨1493065,1521516,99886,877866,15596,20176308638764048924360,0,0,0,0⟩,
  ⟨1521517,1546297,99886,880034,15596,20299083391195052520912,0,0,0,0⟩]) nc5S Kq
private theorem nk7z:CoveredEight ⟨8,7,3,0,0,0⟩ 3 1546298 1590001:=
 scannedEight (xs:=[⟨1546298,1567103,99886,881836,15594,20402436155877490848332,0,0,0,0⟩,
  ⟨1567104,1583679,99886,883286,15594,20484963591057952856782,0,0,0,0⟩,
  ⟨1583680,1590000,99886,883840,15594,20516538219639406784928,0,0,0,0⟩]) nc5S Kq
theorem nj06:CoveredEight ⟨8,7,3,0,0,0⟩ 3 1350000 1590001:=(nk7v.join (nk7y.join nk7z))
end Aster71.Step14
end
section
set_option maxHeartbeats 24000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Step14
open Bevel Swell
variable{a b w z p r u i j t l y g d c q v χ L h M:ℕ}
variable{k:Info}{s:Sheet}{x:Window}
private def nk7A:Sheet:=⟨650000,243017,243017,243017,0,9579866,10236,2062551711357662260968320,358843,0,⟨31818334,[⟨847,32212297⟩,⟨5391,32486494⟩,⟨14622,34660779⟩,⟨27200,40462560⟩,⟨42604,50430660⟩,⟨60521,64113785⟩,⟨80733,80861287⟩,⟨103079,100175086⟩,⟨127430,121717673⟩,⟨153680,145259836⟩,⟨181744,170642908⟩,⟨211544,197744574⟩,⟨243017,226473915⟩,⟨283519,263718155⟩]⟩,⟨0,[]⟩⟩
private theorem nk7C:nk7A.goodEight ⟨8,7,3,0,0,0⟩=true :=Kq
private theorem nk7B:CoveredEight ⟨8,7,3,0,0,0⟩ 4 1350000 1428462:=
 scannedEight (xs:=[⟨1350000,1387481,67734,560201,10236,3292527276903908554281,0,0,0,0⟩,
  ⟨1387482,1409477,67734,561464,10236,3310839455842763160932,0,0,0,0⟩,
  ⟨1409478,1421773,67734,562170,10236,3321098067844500362544,0,0,0,0⟩,
  ⟨1421774,1428461,67734,562554,10236,3326684542038143506688,0,0,0,0⟩]) nk7C Kq
private def nk7D:Sheet:=⟨1007500,376241,376241,376241,0,14286227,15390,11837999821921068268520010,555923,0,⟨48354392,[⟨1287,48953204⟩,⟨10705,49727277⟩,⟨29838,55678426⟩,⟨55910,70520155⟩,⟨87838,94138340⟩,⟨124976,124831865⟩,⟨166872,161222196⟩,⟨213189,202447355⟩,⟨263662,247964433⟩,⟨318073,297405952⟩,⟨376241,350507648⟩,⟨438947,408267176⟩]⟩,⟨0,[]⟩⟩
private theorem nca4:nk7D.goodEight ⟨8,7,3,0,0,0⟩=true :=Kq
private theorem nk7E:CoveredEight ⟨8,7,3,0,0,0⟩ 4 1428462 1534793:=
 scannedEight (xs:=[⟨1428462,1458721,106589,870667,15394,19294502876508443343549,0,0,0,0⟩,
  ⟨1458722,1487326,106589,873137,15394,19429427154478191481245,0,0,0,0⟩,
  ⟨1487327,1512943,106589,875349,15394,19550666130810763747273,0,0,0,0⟩,
  ⟨1512944,1534792,106589,877218,15392,19654395717467595602224,0,0,0,0⟩]) nca4 Kq
private theorem nk7F:CoveredEight ⟨8,7,3,0,0,0⟩ 4 1534793 1586987:=
 scannedEight (xs:=[⟨1534793,1552629,106589,878758,15392,19739253999982664672924,0,0,0,0⟩,
  ⟨1552630,1567049,106589,880003,15392,19807989869837556984532,0,0,0,0⟩,
  ⟨1567050,1578321,106589,880958,15390,19861791261545441100254,0,0,0,0⟩,
  ⟨1578322,1586986,106589,881706,15390,19903200622841995779946,0,0,0,0⟩]) nca4 Kq
private theorem nk7G:CoveredEight ⟨8,7,3,0,0,0⟩ 4 1586987 1590001:=
 scannedEight (xs:=[⟨1586987,1590000,106589,881968,15390,19917715070322152796624,0,0,0,0⟩]) nca4 Kq
theorem nj07:CoveredEight ⟨8,7,3,0,0,0⟩ 4 1350000 1590001:=((nk7B.join nk7E).join (nk7F.join nk7G))
end Aster71.Step14
end
section
set_option maxHeartbeats 24000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Step14
open Bevel Swell
variable{a b w z p r u i j t l y g d c q v χ L h M:ℕ}
variable{k:Info}{s:Sheet}{x:Window}
private def nk7N:Sheet:=⟨650000,245541,245541,245541,0,11772784,10319,2157313429310431079898750,360486,0,⟨35387833,[⟨942,35825560⟩,⟨5531,36076722⟩,⟨14855,38083350⟩,⟨27559,43527530⟩,⟨43118,53091588⟩,⟨61214,66468056⟩,⟨81630,83044760⟩,⟨104199,102300637⟩,⟨128794,123873657⟩,⟨155308,147513109⟩,⟨183653,173043258⟩,⟨213752,200332982⟩,⟨245541,229283867⟩,⟨286464,266895774⟩]⟩,⟨0,[]⟩⟩
private theorem nk7P:nk7N.goodEight ⟨8,7,3,0,0,0⟩=true :=Kq
private theorem nk7O:CoveredEight ⟨8,7,3,0,0,0⟩ 6 1350000 1419431:=
 scannedEight (xs:=[⟨1350000,1388023,85687,560900,10319,3357014849785207400637,0,0,0,0⟩,
  ⟨1388024,1408719,85687,562098,10319,3374710561741983743714,0,0,0,0⟩,
  ⟨1408720,1419430,85687,562718,10319,3383887522122163637799,0,0,0,0⟩]) nk7P Kq
private def nk7Q:Sheet:=⟨650000,245541,245541,245541,0,11772784,10314,2156850961516313549001232,360486,0,⟨35387833,[⟨942,35825560⟩,⟨4528,35978679⟩,⟨11814,37219941⟩,⟨21741,40700839⟩,⟨33899,47124514⟩,⟨48040,56550638⟩,⟨63993,68654216⟩,⟨81630,83044760⟩,⟨100849,99401689⟩,⟨121567,117490022⟩,⟨143716,137141582⟩,⟨167237,158232111⟩,⟨192077,180665808⟩,⟨218192,204369853⟩,⟨245541,229283867⟩,⟨286464,266896986⟩]⟩,⟨0,[]⟩⟩
private theorem nk7S:nk7Q.goodEight ⟨8,7,3,0,0,0⟩=true :=Kq
private theorem nk7R:CoveredEight ⟨8,7,3,0,0,0⟩ 6 1419431 1425275:=
 scannedEight (xs:=[⟨1419431,1425274,85687,563015,10314,3388881053139049430734,0,0,0,0⟩]) nk7S Kq
private def nk7T:Sheet:=⟨1007500,379185,379185,379185,0,17999999,15476,12313473306376013287162863,557840,0,⟨54429534,[⟨1449,55102837⟩,⟨10937,55800712⟩,⟨30212,61235519⟩,⟨56477,75163712⟩,⟨88643,97965965⟩,⟨126055,128149837⟩,⟨168262,164299834⟩,⟨214923,205474978⟩,⟨265770,251074022⟩,⟨320585,300694130⟩,⟨379185,354047136⟩,⟨442382,412246279⟩]⟩,⟨0,[]⟩⟩
private theorem nca5:nk7T.goodEight ⟨8,7,3,0,0,0⟩=true :=Kq
private theorem nk7U:CoveredEight ⟨8,7,3,0,0,0⟩ 6 1425275 1530599:=
 scannedEight (xs:=[⟨1425275,1454616,119300,871003,15476,19562569177362119838315,0,0,0,0⟩,
  ⟨1454617,1482908,119300,873459,15476,19698644557287096365911,0,0,0,0⟩,
  ⟨1482909,1508573,119300,875687,15476,19822506588376282898327,0,0,0,0⟩,
  ⟨1508574,1530598,119300,877599,15476,19929118691930171885746,0,0,0,0⟩]) nca5 Kq
private theorem nk7V:CoveredEight ⟨8,7,3,0,0,0⟩ 6 1530599 1583974:=
 scannedEight (xs:=[⟨1530599,1548974,119300,879230,15480,20018279322823872088341,0,0,0,0⟩,
  ⟨1548975,1563635,119300,880503,15480,20089586340615176464647,0,0,0,0⟩,
  ⟨1563636,1575177,119300,881478,15477,20145804614339432767895,0,0,0,0⟩,
  ⟨1575178,1583973,119300,882269,15480,20188723649584191241212,0,0,0,0⟩]) nca5 Kq
private theorem nk7W:CoveredEight ⟨8,7,3,0,0,0⟩ 6 1583974 1590001:=
 scannedEight (xs:=[⟨1583974,1590000,119300,882794,15480,20218243553875606031190,0,0,0,0⟩]) nca5 Kq
theorem nj09:CoveredEight ⟨8,7,3,0,0,0⟩ 6 1350000 1590001:=((nk7O.join nk7R).join (nk7U.join (nk7V.join nk7W)))
end Aster71.Step14
end
section
set_option maxHeartbeats 24000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Step14
open Bevel Swell
variable{a b w z p r u i j t l y g d c q v χ L h M:ℕ}
variable{k:Info}{s:Sheet}{x:Window}
private def nk7X:Sheet:=⟨650000,243889,243889,243889,0,11621917,10254,2114341064686928755534632,359411,0,⟨35106121,[⟨935,35540385⟩,⟨5494,35790332⟩,⟨14754,37785741⟩,⟨27373,43198926⟩,⟨42827,52705177⟩,⟨60802,65998238⟩,⟨81080,82467566⟩,⟨103498,101598069⟩,⟨127927,123028048⟩,⟨154263,146510724⟩,⟨182417,171870318⟩,⟨212314,198978051⟩,⟨243889,227734965⟩,⟨284537,265093378⟩]⟩,⟨0,[]⟩⟩
private theorem nk7Z:nk7X.goodEight ⟨8,7,3,0,0,0⟩=true :=Kq
private theorem nk7Y:CoveredEight ⟨8,7,3,0,0,0⟩ 7 1350000 1424551:=
 scannedEight (xs:=[⟨1350000,1396890,97673,560887,10254,3321421983864068704600,0,0,0,0⟩,
  ⟨1396891,1416327,97673,562005,10254,3337739981897811233502,0,0,0,0⟩,
  ⟨1416328,1424550,97673,562478,10254,3344656188846288757529,0,0,0,0⟩]) nk7Z Kq
private def nk70:Sheet:=⟨1007500,381157,381157,381157,0,17999999,15538,12495346865834488927848587,559124,0,⟨54491505,[⟨1451,55165582⟩,⟨10989,55870071⟩,⟨30364,61353042⟩,⟨56766,75391607⟩,⟨89099,98350359⟩,⟨126707,128721476⟩,⟨169134,165080427⟩,⟨216038,206484439⟩,⟨267151,252332430⟩,⟨322252,302219137⟩,⟨381157,355855690⟩,⟨444683,414363239⟩]⟩,⟨0,[]⟩⟩
private theorem nca6:nk70.goodEight ⟨8,7,3,0,0,0⟩=true :=Kq
private theorem nk71:CoveredEight ⟨8,7,3,0,0,0⟩ 7 1424551 1535860:=
 scannedEight (xs:=[⟨1424551,1456761,136420,871712,15538,19763896700151561848723,0,0,0,0⟩,
  ⟨1456762,1487200,136420,874365,15538,19912304687604205558043,0,0,0,0⟩,
  ⟨1487201,1513704,136420,876675,15538,20041989739952987101503,0,0,0,0⟩,
  ⟨1513705,1535859,136420,878606,15538,20150728887451739591745,0,0,0,0⟩]) nca6 Kq
private theorem nk72:CoveredEight ⟨8,7,3,0,0,0⟩ 7 1535860 1584783:=
 scannedEight (xs:=[⟨1535860,1553241,136420,880121,15538,20236253225221015637214,0,0,0,0⟩,
  ⟨1553242,1566883,136420,881310,15538,20303504247492583315825,0,0,0,0⟩,
  ⟨1566884,1577106,136420,882201,15538,20353974961743202770654,0,0,0,0⟩,
  ⟨1577107,1584782,136420,882870,15538,20391912626828990721945,0,0,0,0⟩]) nca6 Kq
private theorem nk73:CoveredEight ⟨8,7,3,0,0,0⟩ 7 1584783 1590001:=
 scannedEight (xs:=[⟨1584783,1590000,136420,883326,15538,20417792194936575081745,0,0,0,0⟩]) nca6 Kq
theorem nj1a:CoveredEight ⟨8,7,3,0,0,0⟩ 7 1350000 1590001:=((nk7Y.join nk71).join (nk72.join nk73))
end Aster71.Step14
end
section
set_option maxHeartbeats 24000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Step14
open Bevel Swell
variable{a b w z p r u i j t l y g d c q v χ L h M:ℕ}
variable{k:Info}{s:Sheet}{x:Window}
private def nk7b:Sheet:=⟨650000,242703,242703,242703,0,11637361,10236,2085641663499162070306396,358639,0,⟨35092310,[⟨934,35526396⟩,⟨5470,35773848⟩,⟨14686,37751251⟩,⟨27243,43118942⟩,⟨42622,52555337⟩,⟨60509,65761843⟩,⟨80688,82133963⟩,⟨102997,101158913⟩,⟨127307,122475167⟩,⟨153514,145835766⟩,⟨181531,171066527⟩,⟨211282,198037621⟩,⟨242703,226650875⟩,⟨283153,263818368⟩]⟩,⟨0,[]⟩⟩
private theorem nk7d:nk7b.goodEight ⟨8,7,3,0,0,0⟩=true :=Kq
private theorem nk7c:CoveredEight ⟨8,7,3,0,0,0⟩ 0 1350000 1437396:=
 scannedEight (xs:=[⟨1350000,1390912,59805,560398,10236,3287101859667507286739,0,0,0,0⟩,
  ⟨1390913,1415469,59805,561808,10236,3307492470880916327724,0,0,0,0⟩,
  ⟨1415470,1429575,59805,562618,10236,3319235057082047510309,0,0,0,0⟩,
  ⟨1429576,1437395,59805,563067,10236,3325753266447689856330,0,0,0,0⟩]) nk7d Kq
private def nk7e:Sheet:=⟨650000,266501,266501,266501,0,6883500,6825,2645660782246706617771237,374133,0,⟨27496846,[⟨1,27846725⟩,⟨6533,28354500⟩,⟨34482,41944369⟩,⟨91245,88478529⟩,⟨181995,170270197⟩,⟨310917,289255604⟩]⟩,⟨0,[]⟩⟩
private theorem nca3:nk7e.goodEight ⟨8,7,3,0,0,0⟩=true :=Kq
private theorem nk7f:CoveredEight ⟨8,7,3,0,0,0⟩ 0 1437396 1490814:=
 scannedEight (xs:=[⟨1437396,1447803,82482,568082,10763,3976450562651902216082,0,0,0,0⟩,
  ⟨1447804,1460558,82482,568869,10765,3989729008841607397230,0,0,0,0⟩,
  ⟨1460559,1475097,82482,569747,10765,4004969240486844761700,0,0,0,0⟩,
  ⟨1475098,1490813,82482,570696,10765,4021474323795359019433,0,0,0,0⟩]) nca3 Kq
private theorem nk7g:CoveredEight ⟨8,7,3,0,0,0⟩ 0 1490814 1550276:=
 scannedEight (xs:=[⟨1490814,1507141,82482,571682,10765,4038658557097592632101,0,0,0,0⟩,
  ⟨1507142,1524180,82482,572799,10775,4056595875296768107310,0,0,0,0⟩,
  ⟨1524181,1540848,82482,573851,10780,4074221920577051382838,0,0,0,0⟩,
  ⟨1540849,1550275,82482,572137,10525,4084408593625499224867,0,0,0,0⟩]) nca3 Kq
private theorem nk7h:CoveredEight ⟨8,7,3,0,0,0⟩ 0 1550276 1590001:=
 scannedEight (xs:=[⟨1550276,1561662,82482,572259,10464,4096188760491663119277,0,0,0,0⟩,
  ⟨1561663,1576856,82482,572905,10437,4111821813965300978857,0,0,0,0⟩,
  ⟨1576857,1590000,82482,573676,10437,4125415276707632029680,0,0,0,0⟩]) nca3 Kq
theorem nj03:CoveredEight ⟨8,7,3,0,0,0⟩ 0 1350000 1590001:=((nk7c.join nk7f).join (nk7g.join nk7h))
end Aster71.Step14
end
section
set_option maxHeartbeats 24000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Step14
open Bevel Swell
variable{a b w z p r u i j t l y g d c q v χ L h M:ℕ}
variable{k:Info}{s:Sheet}{x:Window}
private def nk7i:Sheet:=⟨650000,241971,241971,241971,0,11569583,10203,2066934681819016509737282,358162,0,⟨34965892,[⟨931,35398424⟩,⟨5454,35645395⟩,⟨14641,37617792⟩,⟨27161,42972234⟩,⟨42493,52382996⟩,⟨60326,65552458⟩,⟨80445,81878110⟩,⟨102686,100846712⟩,⟨126923,122100168⟩,⟨153051,145391260⟩,⟨180983,170546173⟩,⟨210645,197437130⟩,⟨241971,225964311⟩,⟨282299,263020383⟩]⟩,⟨0,[]⟩⟩
private theorem nk7k:nk7i.goodEight ⟨8,7,3,0,0,0⟩=true :=Kq
private theorem nk7j:CoveredEight ⟨8,7,3,0,0,0⟩ 1 1350000 1433407:=
 scannedEight (xs:=[⟨1350000,1389184,54702,560033,10203,3267530922325313269220,0,0,0,0⟩,
  ⟨1389185,1412701,54702,561379,10203,3286896751886178922723,0,0,0,0⟩,
  ⟨1412702,1426068,54702,562144,10203,3297929107854971891593,0,0,0,0⟩,
  ⟨1426069,1433406,54702,562564,10203,3303994014688977726373,0,0,0,0⟩]) nk7k Kq
private def nk7l:Sheet:=⟨1007500,382257,382257,382257,0,12168571,15612,12258429197516520934585458,559840,0,⟨44751329,[⟨1191,45305928⟩,⟨10763,46169495⟩,⟨30208,52724867⟩,⟨56704,68665043⟩,⟨89153,93436171⟩,⟨126896,125171792⟩,⟨169475,162521804⟩,⟨216547,204671372⟩,⟨267843,251110312⟩,⟨323141,301489957⟩,⟨382257,355557126⟩,⟨445966,414261289⟩]⟩,⟨0,[]⟩⟩
private theorem nc5Q:nk7l.goodEight ⟨8,7,3,0,0,0⟩=true :=Kq
private theorem nk7m:CoveredEight ⟨8,7,3,0,0,0⟩ 1 1433407 1559613:=
 scannedEight (xs:=[⟨1433407,1469219,99417,873444,15614,19934104060375008130814,0,0,0,0⟩,
  ⟨1469220,1503061,99417,876408,15614,20101008564733063110616,0,0,0,0⟩,
  ⟨1503062,1533786,99417,879099,15614,20253142339308155139222,0,0,0,0⟩,
  ⟨1533787,1559612,99417,881361,15614,20381464501546954116643,0,0,0,0⟩]) nc5Q Kq
private theorem nk7n:CoveredEight ⟨8,7,3,0,0,0⟩ 1 1559613 1590001:=
 scannedEight (xs:=[⟨1559613,1580678,99417,883206,15614,20486428142380731428088,0,0,0,0⟩,
  ⟨1580679,1590000,99417,884024,15614,20533050238010021275064,0,0,0,0⟩]) nc5Q Kq
theorem nj04:CoveredEight ⟨8,7,3,0,0,0⟩ 1 1350000 1590001:=(nk7j.join (nk7m.join nk7n))
end Aster71.Step14
end
section
set_option maxHeartbeats 24000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Step14
open Bevel Swell
variable{a b w z p r u i j t l y g d c q v χ L h M:ℕ}
variable{k:Info}{s:Sheet}{x:Window}
private def nk7o:Sheet:=⟨650000,243251,243251,243251,0,11804797,10249,2101424268661958004592164,358995,0,⟨35363795,[⟨941,35801209⟩,⟨5488,36047908⟩,⟨14724,38019442⟩,⟨27309,43376054⟩,⟨42722,52804274⟩,⟨60649,66013959⟩,⟨80873,82401980⟩,⟨103232,101454189⟩,⟨127597,122807225⟩,⟨153863,146211779⟩,⟨181942,171491726⟩,⟨211760,198518344⟩,⟨243251,227191178⟩,⟨283792,264443215⟩]⟩,⟨0,[]⟩⟩
private theorem nk7q:nk7o.goodEight ⟨8,7,3,0,0,0⟩=true :=Kq
private theorem nk7p:CoveredEight ⟨8,7,3,0,0,0⟩ 2 1350000 1432383:=
 scannedEight (xs:=[⟨1350000,1388654,58557,560373,10249,3299674918906647166199,0,0,0,0⟩,
  ⟨1388655,1411840,58557,561706,10249,3319038700915646385935,0,0,0,0⟩,
  ⟨1411841,1425042,58557,562465,10249,3330089853771220925489,0,0,0,0⟩,
  ⟨1425043,1432382,58557,562887,10249,3336242246956959537054,0,0,0,0⟩]) nk7q Kq
private def nk7r:Sheet:=⟨1007500,377227,377227,377227,0,17999999,15435,12134629869679705211859333,556565,0,⟨54367927,[⟨1447,55040461⟩,⟨10886,55731884⟩,⟨30061,61118886⟩,⟨56190,74937656⟩,⟨88189,97583652⟩,⟨125408,127582844⟩,⟨167396,163524851⟩,⟨213816,204472952⟩,⟨264400,249825789⟩,⟨318931,299181145⟩,⟨377227,352251540⟩,⟨440098,410139751⟩]⟩,⟨0,[]⟩⟩
private theorem nc5R:nk7r.goodEight ⟨8,7,3,0,0,0⟩=true :=Kq
private theorem nk7s:CoveredEight ⟨8,7,3,0,0,0⟩ 2 1432383 1544077:=
 scannedEight (xs:=[⟨1432383,1464311,99702,871531,15439,19416357013977565087805,0,0,0,0⟩,
  ⟨1464312,1494495,99702,874145,15439,19559902444919483773723,0,0,0,0⟩,
  ⟨1494496,1521348,99702,876453,15437,19688077952447522847380,0,0,0,0⟩,
  ⟨1521349,1544076,99702,878421,15437,19796852162009516705008,0,0,0,0⟩]) nc5R Kq
private theorem nk7t:CoveredEight ⟨8,7,3,0,0,0⟩ 2 1544077 1590001:=
 scannedEight (xs:=[⟨1544077,1562588,99702,880024,15437,19885672823392117493143,0,0,0,0⟩,
  ⟨1562589,1577488,99702,881296,15435,19957293933920004775239,0,0,0,0⟩,
  ⟨1577489,1589096,99702,882301,15435,20013180290170674682651,0,0,0,0⟩,
  ⟨1589097,1590000,99702,882381,15435,20017632280141659445791,0,0,0,0⟩]) nc5R Kq
theorem nj05:CoveredEight ⟨8,7,3,0,0,0⟩ 2 1350000 1590001:=(nk7p.join (nk7s.join nk7t))
end Aster71.Step14
end
section
set_option maxHeartbeats 24000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Step14
open Bevel Swell
variable{a b w z p r u i j t l y g d c q v χ L h M:ℕ}
variable{k:Info}{s:Sheet}{x:Window}
private def nk7H:Sheet:=⟨650000,243111,243111,243111,0,10358542,10235,2076606780863237012223289,358904,0,⟨33101159,[⟨881,33510853⟩,⟨5426,33774419⟩,⟨14659,35870921⟩,⟨27240,41504888⟩,⟨42648,51274368⟩,⟨60569,64786670⟩,⟨80787,81407355⟩,⟨103138,100628898⟩,⟨127495,122105615⟩,⟨153752,145600637⟩,⟨181822,170948179⟩,⟨211630,198025067⟩,⟨243111,226736156⟩,⟨283629,263986429⟩]⟩,⟨0,[]⟩⟩
private theorem nk7J:nk7H.goodEight ⟨8,7,3,0,0,0⟩=true :=Kq
private theorem nk7I:CoveredEight ⟨8,7,3,0,0,0⟩ 5 1350000 1426063:=
 scannedEight (xs:=[⟨1350000,1386890,73764,560159,10235,3294276171903888209673,0,0,0,0⟩,
  ⟨1386891,1408157,73764,561380,10235,3311991385510883207218,0,0,0,0⟩,
  ⟨1408158,1419844,73764,562051,10235,3321747691277520424488,0,0,0,0⟩,
  ⟨1419845,1426062,73764,562408,10235,3326944513576046797041,0,0,0,0⟩]) nk7J Kq
private def nk7K:Sheet:=⟨1007500,380107,380107,380107,0,16398263,15513,12308659892844233755997608,558440,0,⟨51955077,[⟨1383,52598073⟩,⟨10896,53333103⟩,⟨30221,59025872⟩,⟨56555,73446060⟩,⟨88805,96759990⟩,⟨126315,127363635⟩,⟨168633,163846890⟩,⟨215415,205295701⟩,⟨266396,251134814⟩,⟨321354,300973015⟩,⟨380107,354532648⟩,⟨443458,412882643⟩]⟩,⟨0,[]⟩⟩
private theorem nc5T:nk7K.goodEight ⟨8,7,3,0,0,0⟩=true :=Kq
private theorem nk7L:CoveredEight ⟨8,7,3,0,0,0⟩ 5 1426063 1534920:=
 scannedEight (xs:=[⟨1426063,1456117,111703,871462,15515,19660456733102613934124,0,0,0,0⟩,
  ⟨1456118,1485061,111703,873981,15515,19800688273566756633474,0,0,0,0⟩,
  ⟨1485062,1511892,111703,876316,15515,19931133087820404475768,0,0,0,0⟩,
  ⟨1511893,1534919,111703,878320,15515,20043436435381875625314,0,0,0,0⟩]) nc5T Kq
private theorem nk7M:CoveredEight ⟨8,7,3,0,0,0⟩ 5 1534920 1590001:=
 scannedEight (xs:=[⟨1534920,1554257,111703,880021,15517,20137998608514133256736,0,0,0,0⟩,
  ⟨1554258,1569687,111703,881364,15517,20213615784457521230865,0,0,0,0⟩,
  ⟨1569688,1582010,111703,882400,15513,20274075045493520537449,0,0,0,0⟩,
  ⟨1582011,1590000,111703,883097,15513,20313432708319861465000,0,0,0,0⟩]) nc5T Kq
theorem nj08:CoveredEight ⟨8,7,3,0,0,0⟩ 5 1350000 1590001:=(nk7I.join (nk7L.join nk7M))
end Aster71.Step14
end
section
set_option maxHeartbeats 24000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
section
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
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:Rate}{basis:family.Basis}
open Tests
variable{k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)
section
open Aster71.Step14
theorem regularSevenEight (h : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hx : floorCash u₁≤cash b u₁)
    (hp : core b u₁) (hR : ShortEq k₀ H)
    (hu : u₁=7) (hb₀ : 8≤b) (hb₁ : b≤17) (htop : Clipped.endWeight H ≤ 1)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom) :
    ∃ (B₁ : Box Coord) (v₀ : K → Scale Φ),Tile B₁ ((b-1)) 5 ∧
      Setting B₁ H φ b u₁ 6 (clearSet H J I₀) J v₀ ((steadyRate b u₁:ℚ)^2) (117717/6) := by
  subst u₁
  have hs : clearSet H J I₀⊆I₀ := filter_subset _ _
  have ht := (clear_price h g hn hx).2
  have hh := h.restrict hs (card_pos.mp (by have := ht.1;omega))
  have he : ∀ z∈clearSet H J I₀,eval (J z) (pderiv 3 H)≠0 := fun z hz => (mem_filter.mp hz).2
  obtain ⟨B,hB⟩ := tile (by decide : 0 < 5) (show 5 < (b-1) by omega)
  have hb : b ≤ 28 := by unfold core narrow at hp; omega
  have hN : (b-1) ≤ 54 := by omega
  have hv : 5 ≤ (b-1) := by omega
  have hj := g.jets.sub hh.inside (le_refl 3)
  rw [g.base_eq] at hj
  have high : 90000000000000000 ≤ (clearSet H J I₀).card := by
    have hc := (clear_price h g hn hx).1
    have hi : 1000000*(cash b 7+18) < (clearSet H J I₀).card := by exact_mod_cast hc
    change 90000000000 ≤ cash b 7 at hx
    omega
  have hz := hj.steadySeven g.properties g.rates high hh.prime hR hh.vanishes he
    hB.speed (hh.model hB.toRoom).law htop hb le_rfl hv hN
  have hrate : freshRate b ((b-1)) ≤ steadyRate b 7 := by
    interval_cases b <;> decide
  have hcost : ((freshRate b ((b-1)):ℚ)^2/(6:ℚ)^2) ≤ (steadyRate b 7:ℚ)^2/(6:ℚ)^2 := by
    gcongr
  have hT : B.Scene H (clearSet H J I₀) J (fun _ => 1) ((steadyRate b 7:ℚ)^2/(6:ℚ)^2)
      (117717/(6:ℚ)) :=
    ⟨hh.prime,hB.toStandard,(fun z hz => by rw [thick_one,aeval_eq_eval];exact hh.vanishes z hz),
      by simpa using card_pos.mpr hh.nonempty,hz.mono hcost,
      (linearSevenSurface (hh.model hB.toRoom) htop g hB le_rfl hh.inside hh.vanishes he).1,
      by have : 0<steadyRate b 7 := by interval_cases b <;> decide
         positivity,by positivity⟩
  obtain ⟨v,hv⟩ := has_setting (A₀:=((steadyRate b 7:ℚ)^2)) (l₀:=6) hφ hf
    (h.model hB.toRoom) (by decide) (by simpa only [Nat.cast_ofNat] using hT) he
  exact ⟨B,v,hB,hv⟩
theorem steadyRegularEight(h:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:income b u₁<I₀.card)(hx:floorCash u₁≤cash b u₁)
  (hp:core b u₁)(hR:ShortEq k₀ H)
  (hu:(u₁=5∧b=15)∨(u₁=7∧8≤b∧b≤17))(htop:Clipped.endWeight H≤1)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom):
  ∃(B₁:Box Coord) (v₀:K→ Scale Φ),Tile B₁ (b-1) (u₁-2) ∧
   Setting B₁ H φ b u₁ 6 (clearSet H J I₀) J v₀ ((steadyRate b u₁:ℚ)^2) (117717/6):=by
 rcases hu with ⟨rfl,hb⟩|⟨rfl,hb,hb'⟩
 · exact regularFive h g hn hx hp hR rfl hb htop hφ hf
 exact regularSevenEight h g hn hx hp hR rfl hb hb' htop hφ hf
end
section
variable{χ:ℕ}
open Aster71.Step14
theorem selectSExtraEight(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:income b u₁<I₀.card)(hgate:floorCash u₁≤cash b u₁)
  (hinc:Affine.budget (Affine.lane χ) b u₁<I₀.card)(hx:floorCash u₁≤Affine.fuel (Affine.lane χ) b u₁)
  (hp:core b u₁)(hr:ShortEq k₀ H)
  {z₀:ℕ}(permit:simplePermit b u₁ a w z₀)
  (htop:Clipped.endWeight H≤1)(hm:simpleIndex χ b u₁=5→pderiv 2 (pderiv 3 H)≠0)
  (hi:(u₁=5∧b=15)∨(u₁=7∧8≤b∧b≤17))
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roof φ l a w (n+1))
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:Banner.width H*n<6*radius (simpleIndex χ b u₁)*(k+1))
  (hslant:∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  1000000*((Affine.fuel (Affine.lane χ) b u₁:ℚ)+18)<shared l k μ τ (price b u₁ z₀ 0)
   (price b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=steadyRegularEight hh g hn hgate hp hr hi htop hφ hf
 have hv:Plane.Multiplicity φ δ (radius (simpleIndex χ b u₁)):=by
  unfold radius
  split
  · rename_i heq
    exact Plane.linear_multiplicity hφ hf hsep hd htop (hm heq)
  · exact Plane.single φ δ
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
 rw[←hh.degree] at hsmall
 have hguard:=Plane.guarded hφ hf hsep hd hb hsmall hv hu h₀ hroof
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=bounds hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.combined hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk hτ hguard
  hslant
 have hA:=steadyPrice hp (by omega) hB permit.1
 have hC:=steadyPrice hp (by omega) hB permit.2
 refine lt_of_lt_of_le (Affine.clear_price hh g hinc hx).1 (hsum.trans ?_)
 have hτ₀:=lt_of_le_of_lt (Nat.cast_nonneg k) hk
 have hτ₁:=sub_pos.mpr hk
 unfold shared
 gcongr
theorem selectSFExtraEight(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:income b u₁<I₀.card)(hgate:floorCash u₁≤cash b u₁)
  (hinc:Affine.budget (Affine.lane χ) b u₁<I₀.card)(hx:floorCash u₁≤Affine.fuel (Affine.lane χ) b u₁)
  (hp:core b u₁)(hr:ShortEq k₀ H)
  {z₀:ℕ}(permit:simplePermit b u₁ a w z₀)
  (htop:Clipped.endWeight H≤1)(hm:simpleIndex χ b u₁=5→pderiv 2 (pderiv 3 H)≠0)
  (hi:(u₁=5∧b=15)∨(u₁=7∧8≤b∧b≤17))
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roof φ l a w (n+1))
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:Banner.width H*n<6*radius (simpleIndex χ b u₁)*(k+1))
  (hslant:∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  1000000*((Affine.fuel (Affine.lane χ) b u₁:ℚ)+18)<sharpened l k μ τ (price b u₁ z₀ 0)
   (price b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=steadyRegularEight hh g hn hgate hp hr hi htop hφ hf
 have hv:Plane.Multiplicity φ δ (radius (simpleIndex χ b u₁)):=by
  unfold radius
  split
  · rename_i heq
    exact Plane.linear_multiplicity hφ hf hsep hd htop (hm heq)
  · exact Plane.single φ δ
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
 rw[←hh.degree] at hsmall
 have hguard:=Plane.guarded hφ hf hsep hd hb hsmall hv hu h₀ hroof
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=bounds hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.facet hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk₀ hk hτ hguard
  hslant
 have hA:=steadyPrice hp (by omega) hB permit.1
 have hC:=steadyPrice hp (by omega) hB permit.2
 refine lt_of_lt_of_le (Affine.clear_price hh g hinc hx).1 (hsum.trans ?_)
 have hτ₀:=lt_of_le_of_lt (Nat.cast_nonneg k) hk
 have hτ₁:=sub_pos.mpr hk
 have hW:=shiftWidth_pos μ hτ₀ (by exact_mod_cast hk₀:(0:ℚ)<k)
 unfold sharpened
 gcongr
theorem rejectSExtraEight(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:income b u₁<I₀.card)(hgate:floorCash u₁≤cash b u₁)
  (hinc:Affine.budget (Affine.lane χ) b u₁<I₀.card)(hp:core b u₁)(hr:ShortEq k₀ H)
  {z₀:ℕ}(permit:simplePermit b u₁ a w z₀)
  (htop:Clipped.endWeight H≤1)(hm:simpleIndex χ b u₁=5→pderiv 2 (pderiv 3 H)≠0)
  (hi:(u₁=5∧b=15)∨(u₁=7∧8≤b∧b≤17))
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roof φ l a w (n+1))
  (page:Affine.Basics (Affine.lane χ) b u₁ a w l e)
  (hs:Affine.SimpleOffer χ b u₁ z₀ l e (Banner.width H) n r)
  (hd:d≤923)(he:e≤m)
  (ht:∀z∈clearSet H J I₀,∀i j:ℕ,47215*j+d*i≤r→hazard u₁*j≤m →
   h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)):
  False:=by
 obtain⟨k,y,hu,hy,ho|ho⟩:=hs
 · obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope page.positive
   refine(hcost.toll hp page.bound hμ hk).not_gt
    (selectSExtraEight hh g hn hgate hinc page.floor hp hr permit htop hm hi hφ hf ρ h₀ hroof page.small page.bound
     hμ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47215:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
 · obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope page.positive
   have hk₀:0<k:=by exact_mod_cast ho.step
   refine(hcost.toll hp page.bound hμ hk₀ hk).not_gt
    (selectSFExtraEight hh g hn hgate hinc page.floor hp hr permit htop hm hi hφ hf ρ h₀ hroof page.small page.bound
     hμ hk₀ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47215:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
end
end
section
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Clipped Bevel
open Aster71.Contact.Triple
open Aster71.Step14
open Aster71.Contact.Triple.LineEight
variable{f:Info}{x:Bevel.Window}{sheet:Aster71.Step14.Sheet}
theorem Trace.plainEight{gap p:ℕ}(τ:Trace ρ fam D S)(g:Inlet ρ fam R E)
  (hh:PrimeCase fam jets R H)(hd:590<D.natDegree)
  (hgate:floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H))
  (hcase:Raw.index H=7∧H.totalDegree=8)
  (ht:Clipped.endWeight H≤1)(hgap:gap=0)
  (hw:Banner.width (toE H)=7)
  (hs:topSlope H=H.totalDegree+j)
  (hm:Means ρ fam E H (data14 H r 0 gap p))
  (hp₀:p=0∨3≤p)
  (hcre:3≤p→ ∃y∈H.support,Finsupp.weight slope y=topSlope H∧y.degree=p)
  (hc:sheet.checkEight (data14 H r 0 gap p) j x=true)
  (hl:x.lower≤altitude (131071+D.natDegree) H)
  (hr:altitude (131071+D.natDegree) H≤x.upper):False:=by
 rw[Aster71.Step14.Sheet.checkEight,Bool.and_eq_true] at hc
 obtain⟨htest,hwin⟩:=hc
 let f:=data14 H r 0 gap p
 change sheet.goodEight f=true at htest
 rw[Aster71.Step14.Sheet.goodEight,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at htest
 obtain⟨⟨⟨hf,hb,ha,hlt,he,hw₁,hw₂,hb₁,hu,hz,hp,hpermit⟩,hchain⟩,h7⟩:=htest
 have page:Affine.Basics (Affine.lane f.lane) H.totalDegree (Raw.index H) sheet.a sheet.w sheet.l sheet.d:=
  ⟨hf,hb,ha,hlt,he,hw₁,hw₂⟩
 have hq:Banner.width (toE H)≤Raw.index H:=(Banner.width_bound _).trans hh.full.index.le
 have charge: ∑t∈range (sheet.w+1),Banner.increment sheet.a sheet.w H.totalDegree
   (Raw.index H) (Banner.width (toE H)) t*sheet.fast.cost (simpleIndex f.lane H.totalDegree (Raw.index H)) (Banner.width (toE H)) t≤ sheet.c:=by
  have ha':∃c d:ℕ,2*c+3*d=Banner.width (toE H)∧c+d≤H.totalDegree:=
   ⟨2,1,hw.symm,by rw[hcase.2];decide⟩
  have hplan:=ordinaryPlan_sound hw₁ hw₂ hb₁ hu hq ha'
  have hpos:0<Banner.width (toE H):=by rw[hw];decide
  refine Nodes.bound hplan hpos ?_
  rw[hw]
  exact h7
 have hwin':x.basic (f.fund j) H.totalDegree (Raw.index H) j sheet.a sheet.w sheet.z sheet.p
   (sheet.tip f) (sheet.edge f) sheet.l sheet.d sheet.c=true:=hwin
 rw[Aster71.Step14.Sheet.tip,Aster71.Step14.Sheet.edge,if_pos hz,if_pos hz] at hwin'
 obtain⟨hguard,hstep,hallow,plan⟩:=Bevel.Window.basic_sound hwin' (by omega) τ.tight hl hr
  (altitude_degree _ hh.prime.ne_zero)
 obtain⟨L,hL',hAL,φ,hφ,hff⟩:=field hh.full.prime
 choose μ hμ using fun i=>precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
 have hdue:=τ.grant (f:=f) (j:=j) (μ:=μ) g hh hm hd rfl rfl hs (by intro h;cases h) (by intro h;cases h) (by intro h;cases h) (by intro h;cases h)
  (fun _=>hcre) (by intro h;change p=1 at h;clear * - hp₀ h;omega) (by intro h;change p=2 at h;clear * - hp₀ h;omega) hμ
 have hpay:=Bevel.Window.licensed hguard hr hdue
 obtain⟨n,hn,y,hy,hroof,h₀⟩:=Bevel.full_vault hh.toAtom τ.positive
  (Bevel.index_caps H).1 (by rw[hz]) (Bevel.index_caps H).2 (by rw[hp]) hs.le (Or.inl hs)
  (bdr:=sheet.fast.cost (simpleIndex f.lane H.totalDegree (Raw.index H)) (Banner.width (toE H))) (π:=S.swap sheet.l)
  (fun P hv=>Bevel.stable_axis S P hv) hμ IRSProfile.card_index hpay hφ plan charge
 simp only[payAt,Sprig.supplement,Nat.sub_zero,Nat.mul_zero,zero_mul,add_zero] at hy
 obtain⟨table⟩:=g.table
 have ht':Clipped.endWeight (toE H)≤1:=by rw[Clipped.base_top];exact ht
 have hmix:simpleIndex f.lane H.totalDegree (Raw.index H)=5 →
   pderiv 2 (pderiv 3 (toE H))≠0:=by
  have hlane:f.lane=31:=by simp[f,data14,Info.lane,hgap]
  simp[hlane,simpleIndex,hcase.1]
 exact rejectSExtraEight (χ:=f.lane) hh.full table hh.large hgate hm.money hh.band (hh.toAtom.short g.seed)
  hpermit ht' hmix (Or.inr ⟨hcase.1,hcase.2.ge,by rw[hcase.2];decide⟩) hφ hff ρ h₀ hroof page (Affine.simpleOffer he hq hn hchain)
  τ.tight hstep (fun z hz i j h₁ h₂=>τ.further hh (by clear * - hcase;omega) hμ hφ hallow hy hz h₁ h₂)
theorem Trace.routeEightLinear(τ:Trace ρ fam D S)(g:Inlet ρ fam R E)
  (hh:PrimeCase fam jets R H)(hd:590<D.natDegree)
  (hb:H.totalDegree=8)(hu:Raw.index H=7)(ht:Clipped.endWeight H≤1)
  (hw:Banner.width (toE H)=7)(hs:topSlope H=H.totalDegree+v)
  (hv₁:v≤7)
  (hl:1350000≤altitude (131071+D.natDegree) H)
  (hr:altitude (131071+D.natDegree) H<1590001):False:=by
 have hc:CoveredEight ⟨8,7,3,0,0,0⟩ v 1350000 1590001:=by
  clear * - hv₁
  interval_cases v
  · exact nj03
  · exact nj04
  · exact nj05
  · exact nj06
  · exact nj07
  · exact nj08
  · exact nj09
  · exact nj1a
 have hc':CoveredEight (data14 H 3 0 0 0) v 1350000 1590001:=by
  unfold data14
  rw[hb,hu]
  exact hc
 have hgate:floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H):=by
  rw[hu,hb]
  decide+kernel
 obtain⟨s,x,h₁,h₂,hc⟩:=hc' _ hl hr
 exact τ.plainEight g hh hd hgate ⟨hu,hb⟩ ht rfl hw hs (Means.standard hh rfl)
  (Or.inl rfl) (by intro h;exact False.elim ((by decide:¬3≤(0:ℕ)) h)) hc h₁ h₂
end
end Aster71.Swell
end
end
section
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset Banner Bevel
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z Q : ℕ} {xs : List Node}

/-- The sample bound needs the actual width of the selected form only. -/
structure BandCard (b u Q a w l e c : ℕ) : Prop extends Basics b u a w l e where
  supply : ∀ q,start u≤q → q≤Q → ∃ r : ℕ → ℕ,
    (∑ t ∈ range (w+1),increment a w b u q t*r t)≤c ∧
      ∀ t≤w,Mixed b u a w l e q t (r t)

theorem bandCard (h : pageMix b u a w l e i x xs=true)
    (hQ : Q ≤ u) (hs : ∀ q,start u≤q → q≤Q → rowSeries (count a w b u q) w u q 0 i x xs ≤ c) :
    BandCard b u Q a w l e c := by
  obtain ⟨ha,hc⟩ := page_basic h
  refine ⟨ha,fun q hq hk => ⟨bdr u q i x xs,?_,fun t ht => bdr_mix ha.positive (hk.trans hQ) ht hc⟩⟩
  have hp : 0<q := by unfold start at hq;split at hq <;> omega
  have hv := hs q hq hk
  rw [rowSeries_eq _ hp (Nat.zero_le _),←range_eq_Ico] at hv
  rw [total_eq ha.large ha.residual,total,Contact.loop_eq]
  exact hv

theorem plainBand (hp : pageMix b u a w l e i x xs=true) (hb : b ≤ a) (hu : u ≤ w)
    (hs : 2 ≤ start u) (hd : u ≤ 3*b)
    (hQ : Q ≤ u) (hc : ∀ q, start u ≤ q → q ≤ Q → quickCheck a w b u q i x c xs=true) :
    BandCard b u Q a w l e c := by
  have hp' := hp
  simp only [pageMix,Bool.and_eq_true,decide_eq_true_eq] at hp'
  obtain ⟨⟨_,_,_,_,_,ha,ht⟩,_⟩ := hp'
  refine bandCard hp hQ ?_
  intro q hq hk
  refine quickBound ha ht hb hu (by omega) (hk.trans hQ) ?_ (hc q hq hk)
  rcases (show q%3=0 ∨ q%3=1 ∨ q%3=2 by omega) with h|h|h
  · exact ⟨0,q/3,by omega⟩
  · exact ⟨2,q/3-1,by omega⟩
  exact ⟨1,q/3,by omega⟩

theorem rapidBand19 (hp : pageMix b u a w l e 0 x xs=true) (hb : b ≤ a) (hu : u ≤ w)
    (hs : 2 ≤ start u) (hd : u ≤ 3*b)
    (hQ : Q ≤ u) (hc : ∀ q, start u ≤ q → q ≤ Q → Prefix71.rapid a w b u q 0 x c xs=true) :
    BandCard b u Q a w l e c := by
  have hp' := hp
  simp only [pageMix,Bool.and_eq_true,decide_eq_true_eq] at hp'
  obtain ⟨⟨_,_,_,_,_,ha,ht⟩,_⟩ := hp'
  refine bandCard hp hQ ?_
  intro q hq hk
  refine nv95 ha ht hb hu (by omega) (hk.trans hQ) ?_ (hc q hq hk)
  rcases (show q%3=0 ∨ q%3=1 ∨ q%3=2 by omega) with h|h|h
  · exact ⟨0,q/3,by omega⟩
  · exact ⟨2,q/3-1,by omega⟩
  exact ⟨1,q/3,by omega⟩

open Bevel

/-- Vary the interpolation card while retaining one height and one width cap. -/
def EightBand (M b u Q i j g₀ g₁ : ℕ) :=
    ∀ h L g, M≤923 → h≤M → (131071+h)*b≤L → i≤L → L<j → g₀≤g → g≤g₁ →
      ∃ a w l d c, BandCard b u Q a w l d c ∧ FundsB b u a w w w u u l d c g L h

theorem EightBand.of_card {M b u Q a w l d c i j g₀ g₁ : ℕ}
    (p : BandCard b u Q a w l d c)
    (h : ShortCoverage M b u a w w w u u l d c i j g₀ g₁) :
    EightBand M b u Q i j g₀ g₁ :=
  fun h₀ L g hM hh hd hi hj hg hk => ⟨a,w,l,d,c,p,h h₀ L g hM hh hd hi hj hg hk⟩

theorem EightBand.join {M b u Q i j k g₀ g₁ : ℕ}
    (h₀ : EightBand M b u Q i j g₀ g₁) (h₁ : EightBand M b u Q j k g₀ g₁) :
    EightBand M b u Q i k g₀ g₁ := by
  intro h L g hM hh hd hi hk hg ht
  by_cases hj : L<j
  · exact h₀ h L g hM hh hd hi hj hg ht
  exact h₁ h L g hM hh hd (by omega) hk hg ht

theorem EightBand.stack {M b u Q i j g₀ g₁ g₂ : ℕ}
    (h₀ : EightBand M b u Q i j g₀ g₁) (h₁ : EightBand M b u Q i j (g₁+1) g₂) :
    EightBand M b u Q i j g₀ g₂ := by
  intro h L g hM hh hd hi hj hg ht
  by_cases hk : g≤g₁
  · exact h₀ h L g hM hh hd hi hj hg hk
  exact h₁ h L g hM hh hd hi hj (by omega) ht

private def ns_eightLeft : List Node := unpackNodes 1 0 7 16 64 1 4171237 0x1928d918f3993146325f6162bc46c4077c02f59325b8b62b814c9639d8aca732562e62acfcc94d898a9ccb2508362a140c936418a6c9b24a886294e4c91db58a39eb24597648536c503f1880a4004090647b3ec4f47d91d1c31399d646d7cc4d82591999b13264645f2cc4bab9915f5b12ae6645060c49c499123331232e644262c87ccd90e51b11b3564316ac45cb590a5eb1131c641998c4000190000310000640000c400019000031000064b2e2c563b18ac33b1 (unpackNodes 1 738 7 17 64 3235 5127766 0x7514cb733a4a4db9324d95b2c12efdc047fd24e29824d9189a6465983ae497946496e8e425aa99241e987079cb6e944a4a80324a4f3248a2b14872b16ff7cc6e09cbb657fdb390fc000000b50c7eb2277d6a28cb6830ca4611b245cdb244253143e1b168cacc66c64b20b3181f441788d3e58641e48501e483b7e4209f191f3a98a3377e9fb47d3ddf313d81315ec1cc5c9d4b1d4c981d33187951e4779fe4944bfe9042fd55044b52cbca37363236b1b288087e83967d188b18186798 (unpackNodes 1 806 8 18 64 7861 8352617 0x2b395c955f819157a56456b5995572a64ac2ef26afb3c9ac82f2aad81c9552fd91547364550959153d564aa77326a888c9aaa172aa5b1c9542d59150526453fb1914f8464a91132a9f2bc97dc3e5df5fc9728b18c4a2a6313efc530f8554b13e0c604f7a18529599149ca6400098019eb27e66a09f4f2a44a3c93528a6d53328d9cc997a27d65a71f44e0818137f06144356450e019000150050b15913ecf63141c06450631965091f98fad7d27164c49c24313ba412cee124b62e95f58a347d00000013a46644d8a18c4e2619 (unpackNodes 101 89326 7 17 64 14560 14058064 0xbd9b65079180079200079180079180bf67e6bd99e5bd9965bd98e5095e01079080079000079080bd9765bd9765b97fe6b6136503c08003b78003ae8003a480b767e6b57ce5b55465b52b65034a00033f0004f681032900b4a765b47865b60a66b416e502bc8002b00002a300029500b37965b341e5b4c766b2cbe502138002038001f40001e380b3cc66b1c8e5b182e5b13a65030301013280011e80010b00b050e5affd65b16266af4ce5004800003080001880000000afe4e6adc2e5 (unpackNodes 101 93203 7 17 41 24268 22816797 0xb7de66b610e5000300000380000380000300b7dde6b60fe5b60fe5b60f6501d081000280000300000280b60ee5b60ee5b7dbe6b60e65000200000200000200000200b7dae6b60d65b60ce5b60ce500010000018001ce81000100b60be5b60be5b7d866b60ae5000080000080000000000080b609e5b60965 ([])))))
private theorem card_eightLeft : BandCard 8 7 7 69478 26002 451542 870 279116264081749079387 := by
  have hp : pageMix 8 7 69478 26002 451542 870 0 4170786 ns_eightLeft=true := by decide +kernel
  refine rapidBand19 hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem nk3C : ShortCoverage 923 8 7 69478 26002 26002 26002 7 7 451542 870 279116264081749079387 1048568 1333378 0 0 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xbc35e543493e5f66a51c2516206f0d77c25f3699ff68c7094196cb935d8f230c395d3621c04f695ae4d7477f3e9f2fd6ec7013923dcccdcaaf6e7ac2db941c04d289333370eebf7c9f36f287013020bd195bcad22ba06d4f71be4ae7cb0676db23d7a4d2ec9c809279dc) (by decide +kernel)
private theorem nk3D : ShortCoverage 923 8 7 69478 26002 26002 26002 7 7 451542 870 279116264081749079387 1333378 1350000 0 0 :=
  shortAgreeF (xs:=[⟨59670,1096,1349999,426569042598667717,6526⟩]) (by decide +kernel)
private theorem eightLeft_slope0 : EightBand 923 8 7 7 1048568 1350000 0 0 :=
  ((EightBand.of_card card_eightLeft nk3C).join (EightBand.of_card card_eightLeft nk3D))
private theorem nk3E : ShortCoverage 923 8 7 69478 26002 26002 26002 7 7 451542 870 279116264081749079387 1048568 1329277 1 1 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xca2de3a42a9e66d3611c25121f328b775b489de89670470940967c1fdd7515b4323e5c41c04f294707f7414c7204ef03e870138238bf6dc951ae9bec1b1e1be4ce87efdb70ca269655454946f92fa09d6d5bcb7c4539d3b0e1be4ae7cb4096dae53c8bc8439c809279dc) (by decide +kernel)
private theorem nk3F : ShortCoverage 923 8 7 69478 26002 26002 26002 7 7 451542 870 279116264081749079387 1329277 1350000 1 1 :=
  shortAgreeF (xs:=[⟨59662,1095,1349999,426615439285985469,6268⟩]) (by decide +kernel)
private theorem eightLeft_slope1 : EightBand 923 8 7 7 1048568 1350000 1 1 :=
  ((EightBand.of_card card_eightLeft nk3E).join (EightBand.of_card card_eightLeft nk3F))
private theorem nk3G : ShortCoverage 923 8 7 69478 26002 26002 26002 7 7 451542 870 279116264081749079387 1048568 1319435 2 2 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xc69ddff23dff8e64931c050882b1a77671cb81bd54ca07013e2f4d7f5d379a14ebbc56d1c04e8f7b5fd731fc90e290ccf470135bc5daadc571f3c530e1ff1be4c4eaf6ab6ff680ab995b0486f92d9fddf35ba4883ab045c0b1be4a813f4a56d397e5a933e0b4801266a2) (by decide +kernel)
private theorem nk3H : ShortCoverage 923 8 7 69478 26002 26002 26002 7 7 451542 870 279116264081749079387 1319435 1350000 2 2 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 2 0xce1deba0dd9de6abc21c25265bf1e17958919c0b3ad4c7094593d) (by decide +kernel)
private theorem eightLeft_slope2 : EightBand 923 8 7 7 1048568 1350000 2 2 :=
  ((EightBand.of_card card_eightLeft nk3G).join (EightBand.of_card card_eightLeft nk3H))
private theorem nk3I : ShortCoverage 923 8 7 69478 26002 26002 26002 7 7 451542 870 279116264081749079387 1048568 1316666 3 3 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xd175dedffd8ef436961c0505ce745d762296f40b1c5ec7013d656d3f5d238c122efb8fc1be4e55cb4fd72f9de2436d438c6f93548fe6c5c570008857746f1be4c4eaf9b16ff5f82fc41ccd46f92d9fdec85ba43173b4ae9901be4a813fc0d6d2d9e8c04d6904801266a2) (by decide +kernel)
private theorem nk3J : ShortCoverage 923 8 7 69478 26002 26002 26002 7 7 451542 870 279116264081749079387 1316666 1350000 3 3 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 3 0x35197aea4c23a8b3e8c7094996fdf6de84ec67cc6aebd1c251e23b7db78e4fd2dc90cd00709447e4) (by decide +kernel)
private theorem eightLeft_slope3 : EightBand 923 8 7 7 1048568 1350000 3 3 :=
  ((EightBand.of_card card_eightLeft nk3I).join (EightBand.of_card card_eightLeft nk3J))
private theorem nk3K : ShortCoverage 923 8 7 69478 26002 26002 26002 7 7 451542 870 279116264081749079387 1048568 1316666 4 4 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 14 0 8 0x7766ef5af2062cf9a20e0282e72eecdd8624fc3bcced31c04f5959d97ba431110a0ec4b437c9cab93b2f72f2b6b8e97d13c6f93548f7a96e2b607648a188e8df262756f52dbfd3aa8bd69b8e1be4b67f5ff2b74643748c57bfa37895027c0396d2afb6ec7a1a347f9266a2) (by decide +kernel)
private theorem nk3L : ShortCoverage 923 8 7 69478 26002 26002 26002 7 7 451542 870 279116264081749079387 1316666 1350000 4 4 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 3 0x38c77ae82035f9ae5987014996fe30de85f4934803ab81c051e23b8c378e7bb81c14d270701447e4) (by decide +kernel)
private theorem eightLeft_slope4 : EightBand 923 8 7 7 1048568 1350000 4 4 :=
  ((EightBand.of_card card_eightLeft nk3K).join (EightBand.of_card card_eightLeft nk3L))
private theorem nk3M : ShortCoverage 923 8 7 69478 26002 26002 26002 7 7 451542 870 279116264081749079387 1048568 1324663 5 5 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 14 0 8 0x84caf0d8a4471047b38e0286ced0995dc5a05d40d446f1c0500192045bae5516455aa26437c9e528c08b740af4106595ffc6f9382388a42e47839a64577338df26743f1485c2c90d34ee6ba51be4be826378b7901944b19be6a37895cf9467f6d9d573485227587e1279dc) (by decide +kernel)
private theorem nk3N : ShortCoverage 923 8 7 69478 26002 26002 26002 7 7 451542 870 279116264081749079387 1324663 1350000 5 5 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 2 0xf565eb92278624dcd21c05265bfdad799fd6a03e2471c701465c6) (by decide +kernel)
private theorem eightLeft_slope5 : EightBand 923 8 7 7 1048568 1350000 5 5 :=
  ((EightBand.of_card card_eightLeft nk3M).join (EightBand.of_card card_eightLeft nk3N))
private theorem nk3O : ShortCoverage 923 8 7 69478 26002 26002 26002 7 7 451542 870 279116264081749079387 1048568 1350000 6 6 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 14 0 7 0x10f85eb7514bd1ae5311be5265be2e3bcaa081feea996437ca2dd048a17818d61c5cd223c6f942a5b9142ecdd71569c50968df27cccd43a5d2b501633d52c71be4e89c2874b93e55d80eb529837c9a3ea5549704edc44f6fef1c7a92ed37) (by decide +kernel)
private theorem eightLeft_slope6 : EightBand 923 8 7 7 1048568 1350000 6 6 :=
  (EightBand.of_card card_eightLeft nk3O)
private theorem nk3P : ShortCoverage 923 8 7 69478 26002 26002 26002 7 7 451542 870 279116264081749079387 1048568 1350000 7 7 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 14 0 2 0x2bb4bd58595ae8b0a3437ca4cb7e4b7779bca3e4088dfc729420d5) (by decide +kernel)
private theorem eightLeft_slope7 : EightBand 923 8 7 7 1048568 1350000 7 7 :=
  (EightBand.of_card card_eightLeft nk3P)
private theorem eightLeft : EightBand 923 8 7 7 1048568 1350000 0 7 :=
  (((eightLeft_slope0.stack eightLeft_slope1).stack (eightLeft_slope2.stack eightLeft_slope3)).stack ((eightLeft_slope4.stack eightLeft_slope5).stack (eightLeft_slope6.stack eightLeft_slope7)))
private def ns_eightRight : List Node := unpackNodes 1 0 7 16 64 1 4171237 0x1928d918f3993146325f6162bc46c4077c02f59325b8b62b814c9639d8aca732562e62acfcc94d898a9ccb2508362a140c936418a6c9b24a886294e4c91db58a39eb24597648536c503f1880a4004090647b3ec4f47d91d1c31399d646d7cc4d82591999b13264645f2cc4bab9915f5b12ae6645060c49c499123331232e644262c87ccd90e51b11b3564316ac45cb590a5eb1131c641998c4000190000310000640000c400019000031000064b2e2c563b18ac33b1 (unpackNodes 1 738 7 17 64 3235 5127766 0x7514cb733a4a4db9324d95b2c12efdc047fd24e29824d9189a6465983ae497946496e8e425aa99241e987079cb6e944a4a80324a4f3248a2b14872b16ff7cc6e09cbb657fdb390fc000000b50c7eb2277d6a28cb6830ca4611b245cdb244253143e1b168cacc66c64b20b3181f441788d3e58641e48501e483b7e4209f191f3a98a3377e9fb47d3ddf313d81315ec1cc5c9d4b1d4c981d33187951e4779fe4944bfe9042fd55044b52cbca37363236b1b288087e83967d188b18186798 (unpackNodes 1 806 8 18 64 7861 8352617 0x2b395c955f819157a56456b5995572a64ac2ef26afb3c9ac82f2aad81c9552fd91547364550959153d564aa77326a888c9aaa172aa5b1c9542d59150526453fb1914f8464a91132a9f2bc97dc3e5df5fc9728b18c4a2a6313efc530f8554b13e0c604f7a18529599149ca6400098019eb27e66a09f4f2a44a3c93528a6d53328d9cc997a27d65a71f44e0818137f06144356450e019000150050b15913ecf63141c06450631965091f98fad7d27164c49c24313ba412cee124b62e95f58a347d00000013a46644d8a18c4e2619 (unpackNodes 101 89326 7 17 64 14560 14058064 0xbd9b65079180079200079180079180bf67e6bd99e5bd9965bd98e5095e01079080079000079080bd9765bd9765b97fe6b6136503c08003b78003ae8003a480b767e6b57ce5b55465b52b65034a00033f0004f681032900b4a765b47865b60a66b416e502bc8002b00002a300029500b37965b341e5b4c766b2cbe502138002038001f40001e380b3cc66b1c8e5b182e5b13a65030301013280011e80010b00b050e5affd65b16266af4ce5004800003080001880000000afe4e6adc2e5 (unpackNodes 101 93203 7 17 41 24268 22816797 0xb7de66b610e5000300000380000380000300b7dde6b60fe5b60fe5b60f6501d081000280000300000280b60ee5b60ee5b7dbe6b60e65000200000200000200000200b7dae6b60d65b60ce5b60ce500010000018001ce81000100b60be5b60be5b7d866b60ae5000080000080000000000080b609e5b60965 ([])))))
private theorem card_eightRight : BandCard 8 7 7 69478 26002 451542 870 279116264081749079387 := by
  have hp : pageMix 8 7 69478 26002 451542 870 0 4170786 ns_eightRight=true := by decide +kernel
  refine rapidBand19 hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private def ns_eightRight_part1 : List Node := unpackNodes 89 0 10 20 57 1 4418457 0xb406bb1acab16c0b1183ae6be106b2ae29aab2b106aa5a83f0a7a9a1e697a4cdaa428c43289a1185a067e3627b9d8e09ce6f0b26c99bae9925eb865c95d3e9564eeea4d919cb9163dd9a3d8d10a8d22b6462c88972892184be1b8382684a046660a7e34e801edd19f7789f97b9d5fd5e472468769bbc6dd06b7d47199ecf1bb63c496c17f6c5a65b62e6695aed18e520bd60d3338576475d95a506ef15c3bc8f538d65993f2f75c4c4a40512022cdd44072f28ff16e063b045a08d70c87930405cf4a900000234000006d119de1102769000 ([])
private theorem card_eightRight_part1 : BandCard 8 7 7 68039 26561 506798 1048 292683078265951483910 := by
  have hp : pageMix 8 7 68039 26561 506798 1048 0 4418005 ns_eightRight_part1=true := by decide +kernel
  refine rapidBand19 hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private def ns_eightRight_part2 : List Node := unpackNodes 220 0 11 21 57 1 10172785 0xdc22eec6da5526b6d8875ea6d6b98e96d4cede85d300fe75d1163e64cc51e653c9f11e42c7d9f631c5a3061fc368760dc129cdfbbee6ade9bc8265d6ba34e5c4b7c525b1b532d59db2d1058bb0133d76ad685562aab33d4ea7d70d39a4d2dd23a1f74d0f9eb9bcf89ba0bce398225ccb94c34cb591150c9d8d4a3485895ebc6d851b145380c84c3a7c154c1f7730240472128be96c7133cb66bd63af6080c39059eaa3705324db514bd1fb2e444fdb0b3c8c52e634b35ac02ccab297250cd26c1d94423d16ae1a0d1059b9d6024a419a00000157000001081583f8a30c2eb800 ([])
private theorem card_eightRight_part2 : BandCard 8 7 7 159605 64949 1122501 2471 9904204220568473549365 := by
  have hp : pageMix 8 7 159605 64949 1122501 2471 0 10172334 ns_eightRight_part2=true := by decide +kernel
  refine rapidBand19 hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private def ns_eightRight_part3 : List Node := unpackNodes 202 0 11 21 57 1 7955368 0xca3b4e39c88a7e2ac6d9ae1bc528d60cc394d5fec1c71deebff965debe4885cfbc9795c0b9fd05afb6688d9fb4781d8fb268657eb0720d6eae3f8d5cac42054caa079d3aa7c8bd28a5a0e517a33afd04a0eadcf29e777cdf9be054cb9977e4b996cd94a59417d4919139947c8e6824688b4f2c52883e8c3d84fcf4278187cc107df683f97a2aabe17653c3ca72056bb06da1539768ee1b7d63ceab615e85534658c5932952a5030b4c23e2ec4533e2cb3e078aaa367bfa862ed46a61271bb2391f94320f186969e211c839b0040869790000013b000000f213d928960b333800 ([])
private theorem card_eightRight_part3 : BandCard 8 7 7 134399 59651 780654 2091 6267426088790895029637 := by
  have hp : pageMix 8 7 134399 59651 780654 2091 0 7954917 ns_eightRight_part3=true := by decide +kernel
  refine rapidBand19 hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private abbrev pageRange14 := ShortCoverage 923 8 7 69478 26002 26002 26002 7 7 451542 870 279116264081749079387
private theorem nk4U : pageRange14 1590001 1647968 0 0 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xac8e5d1f38f9129a3614e64957eacf9671bd0657030c8531902eda896572daf4ea4525b14c639de6a25950edbbb904caf45318c947b9ce5122a6f66bd14314c62ac56e73938d3d70749148c53188d62b8664b5dab49bfb86a14c61bebae19924e6cf5a34f6b05318594f) (by decide +kernel)
private theorem nk4V : pageRange14 1647968 1704799 0 0 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xaf0672e086b7cabcb4150680d7ac019c5a8ee0451fa145419f4f0ad2e700e45388db6cd150679a0ab2b9b4e56ef1c30abc5419c9a6ae6e6a0c425aa7e8be15066a706c2399bcb228adf8990541989dbab8e63c0ce581a432f14e65a35aac798225c3d47631a8539947d1) (by decide +kernel)
private theorem nk46 : pageRange14 1704799 1726500 0 0 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 6 0x9d3e7b5d8e3a00dd3f15269608ebd99e89526b4dc2680549a4ce8af4e79058bb548a42e1526906b6bc59df98d287f1faa0549a3671aef676a4e0311836d915268a6b60799d1e0382cf475d8541a1023) (by decide +kernel)
private theorem nk5d : ShortCoverage 923 8 7 68039 26561 26561 26561 7 7 506798 1048 292683078265951483910 1726500 1729375 0 0 :=
  shortAgreeF (xs:=[⟨60468,1048,1729374,466836602948487084,0⟩]) (by decide +kernel)
private abbrev pageRange18 := ShortCoverage 923 8 7 69478 26002 26002 26002 7 7 451542 870 279116264081749079387
private theorem nk5e : pageRange18 1729375 1745038 0 0 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xb0768248febfb3cb391146a8236c19a05f58d8b1cc5ec451a98acb05680c2cd86b0fc271146a432ec1ba001f6f85fa7964451a88eab06e7f9111452676f11146a10e6c199fc697c7575d2f4549a7f87affe7e2de5947402d315269d892bf79f50315bc1a1fc8549a6cc1) (by decide +kernel)
private theorem nk5f : pageRange18 1745038 1772631 0 0 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0x9f668ccf40cd84f59e1166c315ac37a2a9958405bfcec459af78cb0868952d330c046e81166ba5e2801a1f00a9cd024558451ad809a49e86b66578a775171146b353e4cda17290c8a7b1224451ac294b05e8446dc244653fd1146ad606c23a0c0e540da56a0c451aa86e) (by decide +kernel)
private theorem nk5g : pageRange18 1772631 1777157 0 0 :=
  shortAgreeF (xs:=[⟨61408,1009,1777156,472419209435890278,5676⟩]) (by decide +kernel)
private theorem nk5h : ShortCoverage 923 8 7 68039 26561 26561 26561 7 7 506798 1048 292683078265951483910 1777157 1784172 0 0 :=
  shortAgreeF (xs:=[⟨60790,1048,1784171,472832242093148169,4885⟩]) (by decide +kernel)
private theorem nk5i : ShortCoverage 923 8 7 69478 26002 26002 26002 7 7 451542 870 279116264081749079387 1784172 1843320 0 0 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xa52ea79dd94c78e63a11a7081de95da92a8244eef940c469c027ea1b6a1c7a582a153fd1186f9212859a7bd0eb3f03bc4c461bc761a4ee9c1a30700e0b431186ea8f693ba64ea7e4b4e3a8c461b8d05a09e966be7c9a2181e1166dbf32811a4f398f97bd688c459b549c) (by decide +kernel)
private theorem nk5j : ShortCoverage 923 8 7 159605 64949 64949 64949 7 7 1122501 2471 9904204220568473549365 1843320 1907721 0 0 :=
  shortAgreeF (xs:=ticketRows 159597 2471 64 0 0 3 0x377ce84e85446a5bc001d1c08dcc65100bc35efa5000730f8f6ee22900c31004ec001c7512) (by decide +kernel)
private theorem nk4W : ShortCoverage 923 8 7 69478 26002 26002 26002 7 7 451542 870 279116264081749079387 1907721 1910054 0 0 :=
  shortAgreeF (xs:=[⟨62205,1013,1910053,486762113591914074,5126⟩]) (by decide +kernel)
private theorem nk4X : ShortCoverage 923 8 7 159605 64949 64949 64949 7 7 1122501 2471 9904204220568473549365 1910054 1942932 0 0 :=
  shortAgreeF (xs:=ticketRows 159597 2471 64 0 0 2 0xdfcd5e935761138600076964f7cdfeb54be84e048001d7a3e) (by decide +kernel)
private theorem nk4Y : ShortCoverage 923 8 7 69478 26002 26002 26002 7 7 451542 870 279116264081749079387 1942932 1969340 0 0 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 7 0x2999b5e907535698b64391e0cbba14ed78be164fb3e4d0e4782d6e9b3b57ab50e58de980391dfad9a7eed3b85136b399c90e47793627d7b47d2fc972869a0391dd196a75ed0b8ae02d758270e47714d69c5b3d2a33a3eb6258391db6c4) (by decide +kernel)
private theorem nk4Z : ShortCoverage 923 8 7 159605 64949 64949 64949 7 7 1122501 2471 9904204220568473549365 1969340 1990000 0 0 :=
  shortAgreeF (xs:=[⟨145578,2471,1989999,16305235094166059622,0⟩]) (by decide +kernel)
private theorem nk40 : ShortCoverage 923 8 7 69478 26002 26002 26002 7 7 451542 870 279116264081749079387 1990000 1996971 0 0 :=
  shortAgreeF (xs:=[⟨62378,985,1996970,496018792641031242,4959⟩]) (by decide +kernel)
private theorem nk41 : ShortCoverage 923 8 7 159605 64949 64949 64949 7 7 1122501 2471 9904204220568473549365 1996971 2074701 0 0 :=
  shortAgreeF (xs:=ticketRows 159597 2471 64 0 0 8 0xe6c73f2111c633950007ea13399e60bd233d46448001f9207e62bd28f8aaa78810007def0b9765116007c0fe38001f641de586c37a0efb2d910007d31e39354a9f5def62b28001f196ee41eea64e9c1d7760007b94978d88505355df1724001eaebe) (by decide +kernel)
private theorem nk42 : ShortCoverage 923 8 7 159605 64949 64949 64949 7 7 1122501 2471 9904204220568473549365 2074701 2079846 0 0 :=
  shortAgreeF (xs:=[⟨146824,2471,2079845,16649005326859552038,0⟩]) (by decide +kernel)
private theorem nk43 : ShortCoverage 923 8 7 69478 26002 26002 26002 7 7 451542 870 279116264081749079387 2079846 2082418 0 0 :=
  shortAgreeF (xs:=[⟨62886,988,2082417,505225098360572129,5034⟩]) (by decide +kernel)
private theorem nk44 : ShortCoverage 923 8 7 159605 64949 64949 64949 7 7 1122501 2471 9904204220568473549365 2082418 2110081 0 0 :=
  shortAgreeF (xs:=ticketRows 159597 2471 64 14 0 5 0xfa6ba1e495b62afd5994002032800003a031d5fe98e944a40020056000039fbf6403e9faa0f8001ffd4400039ecebdd6fe93b224001febfe00039dce6eaedf641b08001fd9a8) (by decide +kernel)
private theorem nk45 : ShortCoverage 923 8 7 134399 59651 59651 59651 7 7 780654 2091 6267426088790895029637 2110081 2141941 0 0 :=
  shortAgreeF (xs:=[⟨124488,2091,2141940,10100276108044158859,0⟩]) (by decide +kernel)
private theorem nk47 : ShortCoverage 923 8 7 69478 26002 26002 26002 7 7 451542 870 279116264081749079387 2141941 2146922 0 0 :=
  shortAgreeF (xs:=[⟨62900,960,2146921,512110814565283522,5026⟩]) (by decide +kernel)
private theorem nk48 : ShortCoverage 923 8 7 134399 59651 59651 59651 7 7 780654 2091 6267426088790895029637 2146922 2302653 0 0 :=
  shortAgreeF (xs:=ticketRows 134391 2091 64 0 0 5 0x245ca2dd2bca6ca9c002322bc9083e643bb0d2dcc0008ad1de41c1d817ef46924c0022ab9d8f28cfae0d99073b000884f8235f9a87e4e1707cc00214d4c) (by decide +kernel)
private theorem nk49 : ShortCoverage 923 8 7 69478 26002 26002 26002 7 7 451542 870 279116264081749079387 2302653 2306388 0 0 :=
  shortAgreeF (xs:=[⟨63455,937,2306387,529218625079930334,4828⟩]) (by decide +kernel)
private theorem nk5a : ShortCoverage 923 8 7 134399 59651 59651 59651 7 7 780654 2091 6267426088790895029637 2306388 2371175 0 0 :=
  shortAgreeF (xs:=ticketRows 134391 2091 64 0 0 2 0x93b8d803bc08a91300090b99a49c134efd81dbb2400239773) (by decide +kernel)
private theorem nk5b : ShortCoverage 923 8 7 69478 26002 26002 26002 7 7 451542 870 279116264081749079387 2371175 2376205 0 0 :=
  shortAgreeF (xs:=[⟨63850,939,2376204,536693995312677121,4797⟩]) (by decide +kernel)
private theorem nk5c : ShortCoverage 923 8 7 134399 59651 59651 59651 7 7 780654 2091 6267426088790895029637 2376205 2674291 0 0 :=
  shortAgreeF (xs:=ticketRows 134391 2091 64 0 3 8 0xd3bf10864bc61cb7a0014673909cc7244c0be7993c000a11fa84dbb02a189d0e14a8004f620426793efda6ee488540026fc7a1309093485e359652001320fc096d8854296fc9f63000966d8c4acf5a97d0833a988004a18e22503a76d34836864c002455b1) (by decide +kernel)
private theorem eightRight_slope0 : EightBand 923 8 7 7 1590001 2674291 0 0 :=
  (((((EightBand.of_card card_eightRight nk4U).join ((EightBand.of_card card_eightRight nk4V).join (EightBand.of_card card_eightRight nk46))).join ((EightBand.of_card card_eightRight_part1 nk5d).join ((EightBand.of_card card_eightRight nk5e).join (EightBand.of_card card_eightRight nk5f)))).join (((EightBand.of_card card_eightRight nk5g).join ((EightBand.of_card card_eightRight_part1 nk5h).join (EightBand.of_card card_eightRight nk5i))).join (((EightBand.of_card card_eightRight_part2 nk5j).join (EightBand.of_card card_eightRight nk4W)).join ((EightBand.of_card card_eightRight_part2 nk4X).join (EightBand.of_card card_eightRight nk4Y))))).join ((((EightBand.of_card card_eightRight_part2 nk4Z).join ((EightBand.of_card card_eightRight nk40).join (EightBand.of_card card_eightRight_part2 nk41))).join ((EightBand.of_card card_eightRight_part2 nk42).join ((EightBand.of_card card_eightRight nk43).join (EightBand.of_card card_eightRight_part2 nk44)))).join (((EightBand.of_card card_eightRight_part3 nk45).join ((EightBand.of_card card_eightRight nk47).join (EightBand.of_card card_eightRight_part3 nk48))).join (((EightBand.of_card card_eightRight nk49).join (EightBand.of_card card_eightRight_part3 nk5a)).join ((EightBand.of_card card_eightRight nk5b).join (EightBand.of_card card_eightRight_part3 nk5c))))))
private abbrev pageRange40 := ShortCoverage 923 8 7 69478 26002 26002 26002 7 7 451542 870 279116264081749079387
private theorem nk5k : pageRange40 1590001 1639150 1 1 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xab9e59d3921d263c3214c640bb6a5995dacbd30cf7d245318e9e5a96654be082dec723e14c63397ae7d947af6e0208be005318b2d6b9f64f62e0ca84af8614c62636aa4f934567bbbba44a052987edda93e4acca2e85da5bd14a619f12e79921ca22c96d8d38529850aa) (by decide +kernel)
private theorem nk5l : pageRange40 1639150 1701105 1 1 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xad8e717f2a7d68604315067d3c2b219c07a070ac7d5d85419e682ad6e6d46549a54c69c15067269ab579a88402a865d5585419a9c1aba66707cefafaced214e66276eb8b98f24db0acde75c539968d6ac3e60964a0712def714e651f46b37974be5807bedd185399255f) (by decide +kernel)
private theorem nk5t : pageRange40 1701105 1726500 1 1 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xae5e7b469617b589a115269608eb8f9e8debe3f87d21c549a4ce8ae367917b7c3b46a5c1526906b6c119dfd049c36fd278549a3671adf676b69fd8844b7b15068a6b6b779d5d4f95e382cd8541a1ce8adc67433fafe3ff49b15068408eb679cbcbe358d08f40541a035e) (by decide +kernel)
private theorem nk5u : pageRange40 1726500 1731778 1 1 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 2 0xae967d53be84cbc41015269b306b999f19af37eeac960549a635e) (by decide +kernel)
private theorem nk5v : ShortCoverage 923 8 7 68039 26561 26561 26561 7 7 506798 1048 292683078265951483910 1731778 1741004 1 1 :=
  shortAgreeF (xs:=[⟨60536,1048,1741003,468128116418209367,0⟩]) (by decide +kernel)
private theorem nk5w : ShortCoverage 923 8 7 69478 26002 26002 26002 7 7 451542 870 279116264081749079387 1741004 1747055 1 1 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 3 0x2ba7a0c624c21f9bfdc451aa86eaf06825cc4fec16a3d1146a8236bbda06446601bd8efc451a98ac) (by decide +kernel)
private theorem nk5x : ShortCoverage 923 8 7 68039 26561 26561 26561 7 7 506798 1048 292683078265951483910 1747055 1750402 1 1 :=
  shortAgreeF (xs:=[⟨60592,1048,1750401,469193001069140776,0⟩]) (by decide +kernel)
private theorem nk5y : ShortCoverage 923 8 7 69478 26002 26002 26002 7 7 451542 870 279116264081749079387 1750402 1777157 1 1 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 7 0x2943a3a3040f701f648459b1e04a3568cd47ad233d1501166c315a865a2b63d2c88a0e94459af78caed689679cfa3482191166ba5e2a85a1edfb95ab506a8451ad809af0e86ad822661c52d1146b353ebb7a16777130af9cf0451ac294) (by decide +kernel)
private theorem nk5z : ShortCoverage 923 8 7 68039 26561 26561 26561 7 7 506798 1048 292683078265951483910 1777157 1805574 1 1 :=
  shortAgreeF (xs:=ticketRows 68031 1048 59 13 0 4 0xc32697fe86440b78b10006e3416a09a5544443cfd5108001b6fccc34e92397c69ad5da10006d52730bda3dcd26597957c8001b396b) (by decide +kernel)
private theorem nk5A : ShortCoverage 923 8 7 69478 26002 26002 26002 7 7 451542 870 279116264081749079387 1805574 1835647 1 1 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 5 0x1a94e0944631d2ac461c027e0006a3be63b3f57c841186fce0680da87595e58b54484461be484a1769effcd0de8ae751186f1d868dfa70b134bd5fa564461baa3d) (by decide +kernel)
private theorem nk5m : ShortCoverage 923 8 7 159605 64949 64949 64949 7 7 1122501 2471 9904204220568473549365 1835647 1954199 1 1 :=
  shortAgreeF (xs:=ticketRows 159597 2471 64 0 0 8 0xe064e1c76232206e00077465b80225f0fb7744d04001db6c4df37fad52fa1381200075e8fb784e2bde2903a608001d2525dd156f92fdba198e000736bf373194402f0d7be94001cc3e3dbb88a4030c4013b00071d44b6a60a4de0b6027cc001c2077) (by decide +kernel)
private theorem nk5n : ShortCoverage 923 8 7 69478 26002 26002 26002 7 7 451542 870 279116264081749079387 1954199 1968988 1 1 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 4 0xa4f6d79085d6b580d90e4782d6e945b57f6b167a0bcec391dfad9a4ded47d3fcdedaaa90e477aee2927b4bf42f6fd14a34391ddbe7) (by decide +kernel)
private abbrev ncQ7 := ShortCoverage 923 8 7 159605 64949 64949 64949 7 7 1122501 2471 9904204220568473549365
private theorem nk5o : ncQ7 1968988 2063299 1 1 :=
  shortAgreeF (xs:=ticketRows 159597 2471 64 0 0 8 0xe62bd28f8aaa78810007def0b9765116007c0fe38001f641de586c37a0efb2d910007d31e39354a9f5def62b28001f196ee41eea64e9c1d7760007b94978d88505355df1724001eaebee2a67ed567a0226900079e2ab87a8da7f49a223d8001e4234) (by decide +kernel)
private theorem nk5p : ncQ7 2063299 2102680 1 1 :=
  shortAgreeF (xs:=ticketRows 159597 2471 64 0 0 8 0xe845b3385938cd5300080565fa031d5fe98e944a400200560e7efd900fa7ea83e0007ff5139ecebdd6fe93b224001febfee7739babb7d906c20007f66a39cc26d24e7a30f98001fc671e6c73f2111c633950007ea13399e60bd233d46448001f9207) (by decide +kernel)
private theorem nk5q : ncQ7 2102680 2110081 1 1 :=
  shortAgreeF (xs:=[⟨147243,2471,2110080,16753958324956871489,15571⟩]) (by decide +kernel)
private theorem nk5r : ShortCoverage 923 8 7 134399 59651 59651 59651 7 7 780654 2091 6267426088790895029637 2110081 2376205 1 1 :=
  shortAgreeF (xs:=ticketRows 134391 2091 64 0 0 8 0x93e3b855bb182e4900091083249c134efd81dbb2400239773919250d81a339c630008cc54e420f990eec34b7300022b47790707605fbd1a4930008aae763ca33eb836641cec002213e08d7e6a1f9385c1f3000853532315559795192c5980020c269) (by decide +kernel)
private theorem nk5s : ShortCoverage 923 8 7 134399 59651 59651 59651 7 7 780654 2091 6267426088790895029637 2376205 2674291 1 1 :=
  shortAgreeF (xs:=ticketRows 134391 2091 64 0 3 8 0xd3bf10864bc61cb7a0014673909cc7244c0be7993c000a11fa84dbb02a189d0e14a8004f620426793efda6ee488540026fc7a1309093485e359652001320fc096d8854296fc9f63000966d8c4acf5a97d0833a988004a18e22503a76d34836864c002455b1) (by decide +kernel)
private theorem eightRight_slope1 : EightBand 923 8 7 7 1590001 2674291 1 1 :=
  (((((EightBand.of_card card_eightRight nk5k).join (EightBand.of_card card_eightRight nk5l)).join ((EightBand.of_card card_eightRight nk5t).join (EightBand.of_card card_eightRight nk5u))).join (((EightBand.of_card card_eightRight_part1 nk5v).join (EightBand.of_card card_eightRight nk5w)).join ((EightBand.of_card card_eightRight_part1 nk5x).join (EightBand.of_card card_eightRight nk5y)))).join ((((EightBand.of_card card_eightRight_part1 nk5z).join (EightBand.of_card card_eightRight nk5A)).join ((EightBand.of_card card_eightRight_part2 nk5m).join (EightBand.of_card card_eightRight nk5n))).join (((EightBand.of_card card_eightRight_part2 nk5o).join (EightBand.of_card card_eightRight_part2 nk5p)).join ((EightBand.of_card card_eightRight_part2 nk5q).join ((EightBand.of_card card_eightRight_part3 nk5r).join (EightBand.of_card card_eightRight_part3 nk5s))))))
private theorem nk5B : ShortCoverage 923 8 7 69478 26002 26002 26002 7 7 451542 870 279116264081749079387 1590001 1639150 2 2 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xac3e59dfdf580dbb6b14c640bb6d4396026fc424756905318f02fb50e554bcaa042422c14c63504ae6194a17c09bcfa0845318b7f5b986501dfb2fb63e8c14c627cd6a9f9375f54c4341a0452988674aa7e4bb163ca9313a614a61c1d2e7d925b2abbab1fee052985a73) (by decide +kernel)
private theorem nk5C : ShortCoverage 923 8 7 69478 26002 26002 26002 7 7 451542 870 279116264081749079387 1639150 1673692 2 2 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 4 0xab266716d5a5b249d414e66276e8d598fb464d921a35c539968d6ac3e60a776ae1fde6c14e651f46b2997504cf44be76385399255f) (by decide +kernel)
private theorem nk5L : ShortCoverage 923 8 7 68039 26561 26561 26561 7 7 506798 1048 292683078265951483910 1673692 1697411 2 2 :=
  shortAgreeF (xs:=ticketRows 68031 1048 59 0 0 3 0x66de20c99962cb7000679a0b3576d03b66cac180033934d99ed4c050dbb6440019a9c1) (by decide +kernel)
private theorem nk5M : ShortCoverage 923 8 7 69478 26002 26002 26002 7 7 451542 870 279116264081749079387 1697411 1717874 2 2 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 6 0xac8e780a83ae76769b15068d9c6b259db22b484b8f5f0541a29adac867587245e8239931506873a2b219d1166a48aedcc8541a1023ac6e73045e35b5e013150680d7ab1b9c641636f91fa885419f4f0) (by decide +kernel)
private theorem nk5N : ShortCoverage 923 8 7 68039 26561 26561 26561 7 7 506798 1048 292683078265951483910 1717874 1753749 2 2 :=
  shortAgreeF (xs:=ticketRows 68031 1048 59 0 0 5 0x1a10c58e13cc2e74001ac294d031d10751432c2000d543767f200aa87ae6570006a432f3dbd8fe19df84200034d9839e5900479045324001a5823) (by decide +kernel)
private theorem nk5O : ShortCoverage 923 8 7 69478 26002 26002 26002 7 7 451542 870 279116264081749079387 1753749 1759242 2 2 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 2 0xacd687c1aafe4cf06f1146b6026aa3a1b1c3ec9d56524451acd4f) (by decide +kernel)
private theorem nk5P : ShortCoverage 923 8 7 68039 26561 26561 26561 7 7 506798 1048 292683078265951483910 1759242 1763705 2 2 :=
  shortAgreeF (xs:=[⟨60670,1048,1763704,470678164502188481,0⟩]) (by decide +kernel)
private theorem nk5Q : ShortCoverage 923 8 7 69478 26002 26002 26002 7 7 451542 870 279116264081749079387 1763705 1777157 2 2 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 4 0xacde8e8b0127674ace1166c78128eda338742f5144c54459b0c56a8268bedc76e1dca4e1146c0bcaa4da2b668f0511ac28451af78c) (by decide +kernel)
private theorem nk5R : ShortCoverage 923 8 7 68039 26561 26561 26561 7 7 506798 1048 292683078265951483910 1777157 1798093 2 2 :=
  shortAgreeF (xs:=ticketRows 68031 1048 59 13 0 3 0x2e21a54eb9542978778001b6fccbfe6925e0ea0e571770006d5272fffa3e58d7fe029878001b396b) (by decide +kernel)
private theorem nk5S : ShortCoverage 923 8 7 69478 26002 26002 26002 7 7 451542 870 279116264081749079387 1798093 1827973 2 2 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0x6a244ca921b75c41186f9210001a83720371646b6c461bd5f300069f745bd99aad3c1186f1d86b2da763f7768bdb94c461bb8cf00069c93a643ef7f061166ea8f4001a6caea42a669bd0459b9ba1000699c418c687957a1166e34167aba5fffd98198ed3c459b7e69) (by decide +kernel)
private theorem nk5D : ShortCoverage 923 8 7 69478 26002 26002 26002 7 7 451542 870 279116264081749079387 1827973 1835647 2 2 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 0 0 2 0x3529c1288c63a5588c3804fda8ef98ecfd5f210461bf381) (by decide +kernel)
private theorem nk5E : ShortCoverage 923 8 7 159605 64949 64949 64949 7 7 1122501 2471 9904204220568473549365 1835647 1947333 2 2 :=
  shortAgreeF (xs:=ticketRows 159597 2471 64 0 0 7 0x380225f0fb7744d04001db6c4df37fad52fa1381200075e8fb784e2bde2903a608001d2525dd156f92fdba198e000736bf373194402f0d7be94001cc3e3dbb88a4030c4013b00071d44b6a60a4de0b6027cc001c2077) (by decide +kernel)
private theorem nk5F : ShortCoverage 923 8 7 69478 26002 26002 26002 7 7 451542 870 279116264081749079387 1947333 1968988 2 2 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 6 0x9f06d7aaa4449fd0070e4782d6e6bbb587d8402583b64391dfad9885ed4bb39462f13290e477aee27a7b4c5b7e366b45b4391ddbe7a036d20d9da2d8bc780e477465a6ffb436ffa119aef94389dc535) (by decide +kernel)
private abbrev pageRange70 := ShortCoverage 923 8 7 159605 64949 64949 64949 7 7 1122501 2471 9904204220568473549365
private theorem nk5G : pageRange70 1968988 2063299 2 2 :=
  shortAgreeF (xs:=ticketRows 159597 2471 64 0 0 8 0xe62bd28f8aaa78810007def0b9765116007c0fe38001f641de586c37a0efb2d910007d31e39354a9f5def62b28001f196ee41eea64e9c1d7760007b94978d88505355df1724001eaebee2a67ed567a0226900079e2ab87a8da7f49a223d8001e4234) (by decide +kernel)
private theorem nk5H : pageRange70 2063299 2102680 2 2 :=
  shortAgreeF (xs:=ticketRows 159597 2471 64 0 0 8 0xe845b3385938cd5300080565fa031d5fe98e944a400200560e7efd900fa7ea83e0007ff5139ecebdd6fe93b224001febfee7739babb7d906c20007f66a39cc26d24e7a30f98001fc671e6c73f2111c633950007ea13399e60bd233d46448001f9207) (by decide +kernel)
private theorem nk5I : pageRange70 2102680 2110081 2 2 :=
  shortAgreeF (xs:=[⟨147243,2471,2110080,16758506196903644517,13715⟩]) (by decide +kernel)
private theorem nk5J : ShortCoverage 923 8 7 134399 59651 59651 59651 7 7 780654 2091 6267426088790895029637 2110081 2376205 2 2 :=
  shortAgreeF (xs:=ticketRows 134391 2091 64 0 0 8 0x93e3b855bb182e4900091083249c134efd81dbb2400239773919250d81a339c630008cc54e420f990eec34b7300022b47790707605fbd1a4930008aae763ca33eb836641cec002213e08d7e6a1f9385c1f3000853532315559795192c5980020c269) (by decide +kernel)
private theorem nk5K : ShortCoverage 923 8 7 134399 59651 59651 59651 7 7 780654 2091 6267426088790895029637 2376205 2674291 2 2 :=
  shortAgreeF (xs:=ticketRows 134391 2091 64 0 3 8 0xd3bf10864bc61cb7a0014673909cc7244c0be7993c000a11fa84dbb02a189d0e14a8004f620426793efda6ee488540026fc7a1309093485e359652001320fc096d8854296fc9f63000966d8c4acf5a97d0833a988004a18e22503a76d34836864c002455b1) (by decide +kernel)
private theorem eightRight_slope2 : EightBand 923 8 7 7 1590001 2674291 2 2 :=
  (((((EightBand.of_card card_eightRight nk5B).join (EightBand.of_card card_eightRight nk5C)).join ((EightBand.of_card card_eightRight_part1 nk5L).join (EightBand.of_card card_eightRight nk5M))).join (((EightBand.of_card card_eightRight_part1 nk5N).join (EightBand.of_card card_eightRight nk5O)).join ((EightBand.of_card card_eightRight_part1 nk5P).join ((EightBand.of_card card_eightRight nk5Q).join (EightBand.of_card card_eightRight_part1 nk5R))))).join ((((EightBand.of_card card_eightRight nk5S).join (EightBand.of_card card_eightRight nk5D)).join ((EightBand.of_card card_eightRight_part2 nk5E).join (EightBand.of_card card_eightRight nk5F))).join (((EightBand.of_card card_eightRight_part2 nk5G).join (EightBand.of_card card_eightRight_part2 nk5H)).join ((EightBand.of_card card_eightRight_part2 nk5I).join ((EightBand.of_card card_eightRight_part3 nk5J).join (EightBand.of_card card_eightRight_part3 nk5K))))))
private theorem nk5T : ShortCoverage 923 8 7 69478 26002 26002 26002 7 7 451542 870 279116264081749079387 1590001 1634404 3 3 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xb86e58145fd9f773d414c63c18ee11959067ecccea4cc5318ddd9b84653fa268fc4bd4214c63180eaed946f897600515445298ae2cabb64f742881ff33bb14a625ac2e5f9344c50b211f53052987f34b97e4b0fb85440cd1e14a61a952e8b9242d2ec4945a7852985574) (by decide +kernel)
private theorem nk5U : ShortCoverage 923 8 7 69478 26002 26002 26002 7 7 451542 870 279116264081749079387 1634404 1639150 3 3 :=
  shortAgreeF (xs:=[⟨60881,1036,1639149,457634026753059550,5901⟩]) (by decide +kernel)
private theorem nk52 : ShortCoverage 923 8 7 68039 26561 26561 26561 7 7 506798 1048 292683078265951483910 1639150 1697411 3 3 :=
  shortAgreeF (xs:=ticketRows 68031 1048 59 0 0 7 0x66de20c99962cb7000679a0b3576d03b66cac180033934d99ed4c050dbb6440019a9c1cc8fb100dc35e1e000cc4ede613586062d90c200065a35b2eee9b9038577f000328fa39698e3c3f0305c40019255f) (by decide +kernel)
private theorem nk53 : ShortCoverage 923 8 7 69478 26002 26002 26002 7 7 451542 870 279116264081749079387 1697411 1708068 3 3 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 3 0x2aad9d15e9271145414541a1023aaae7316359c860f63150680d7ab6d9c6762048ad02c85419f4f0) (by decide +kernel)
private theorem nk54 : ShortCoverage 923 8 7 68039 26561 26561 26561 7 7 506798 1048 292683078265951483910 1708068 1763705 3 3 :=
  shortAgreeF (xs:=ticketRows 68031 1048 59 0 0 8 0xd105e97fd5f2382000d74bc6866cd2088c15e60006b60274218b1c27985ce800358529a063a20ea286584001aa86ecfe401550f5ccae000d4865e7b7b1fc33bf08400069b3073cb2008f208a6480034b0479d7d168357e9c40001a3671) (by decide +kernel)
private theorem nk55 : ShortCoverage 923 8 7 68039 26561 26561 26561 7 7 506798 1048 292683078265951483910 1763705 1767309 3 3 :=
  shortAgreeF (xs:=[⟨60691,1048,1767308,471078399814021039,0⟩]) (by decide +kernel)
private theorem nk56 : ShortCoverage 923 8 7 69478 26002 26002 26002 7 7 451542 870 279116264081749079387 1767309 1777157 3 3 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 4 0x9cc68eb9269ba213351146c781298ba36a6fcb3f49c80451b13b6a4768cefc3ac8487391146c315a9eda2fea450f1b9e68451b02f2) (by decide +kernel)
private theorem nk57 : ShortCoverage 923 8 7 68039 26561 26561 26561 7 7 506798 1048 292683078265951483910 1777157 1791133 3 3 :=
  shortAgreeF (xs:=ticketRows 68031 1048 59 13 0 2 0xad5e92a29543797e8a0006d5272eeda3ee8c47b27e724001b396b) (by decide +kernel)
private theorem nk58 : ShortCoverage 923 8 7 69478 26002 26002 26002 7 7 451542 870 279116264081749079387 1791133 1820514 3 3 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0x69f745bd99aad3c1186f1d869fba76a65a32199240461bb8cf00069c93a643ef7f061166ea8f4001a6caea42a669bd0459b9ba1000699c418c687957a1166e341670fa6039c79e238fac459b7e69000696e44bd487a9ac1166dbf32a1fa54f45685525e08459b6234) (by decide +kernel)
private theorem nk59 : ShortCoverage 923 8 7 69478 26002 26002 26002 7 7 451542 870 279116264081749079387 1820514 1835647 3 3 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 0 0 4 0xd4a704a2318e956230e013f6a3be63b3f57c841186fce07512265490dbae208c37c909a83720371646b6c461bd5f3) (by decide +kernel)
private theorem nk5V : ShortCoverage 923 8 7 159605 64949 64949 64949 7 7 1122501 2471 9904204220568473549365 1835647 1951030 3 3 :=
  shortAgreeF (xs:=ticketRows 159597 2471 64 0 0 8 0xe03a21094b66142e0007714d780225f0fb7744d04001db6c4df37fad52fa1381200075e8fb784e2bde2903a608001d2525dd156f92fdba198e000736bf373194402f0d7be94001cc3e3dbb88a4030c4013b00071d44b6a60a4de0b6027cc001c2077) (by decide +kernel)
private theorem nk5W : ShortCoverage 923 8 7 69478 26002 26002 26002 7 7 451542 870 279116264081749079387 1951030 1968988 3 3 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 6 0x9a8ed7bf29b669babc0e4782d6e453b58e780729833c8391dfad9831ed4cd446b0d07160e277aee2695b4ff2ca90a265cc391de4d88ee6d33c9ceaa210520e2776f9e41bb48ca7706048600389dd196) (by decide +kernel)
private abbrev pageRange87 := ShortCoverage 923 8 7 159605 64949 64949 64949 7 7 1122501 2471 9904204220568473549365
private theorem nk5X : pageRange87 1968988 2063299 3 3 :=
  shortAgreeF (xs:=ticketRows 159597 2471 64 0 0 8 0xe62bd28f8aaa78810007def0b9765116007c0fe38001f641de586c37a0efb2d910007d31e39354a9f5def62b28001f196ee41eea64e9c1d7760007b94978d88505355df1724001eaebee2a67ed567a0226900079e2ab87a8da7f49a223d8001e4234) (by decide +kernel)
private theorem nk5Y : pageRange87 2063299 2102680 3 3 :=
  shortAgreeF (xs:=ticketRows 159597 2471 64 0 0 8 0xe845b3385938cd5300080565fa031d5fe98e944a400200560e7efd900fa7ea83e0007ff5139ecebdd6fe93b224001febfee7739babb7d906c20007f66a39cc26d24e7a30f98001fc671e6c73f2111c633950007ea13399e60bd233d46448001f9207) (by decide +kernel)
private theorem nk5Z : pageRange87 2102680 2110081 3 3 :=
  shortAgreeF (xs:=ticketRows 159597 2471 64 14 0 2 0xdd3fa24e5ae135957b6c00203280dd57a184eb70eea4cd7c0020240c) (by decide +kernel)
private theorem nk50 : ShortCoverage 923 8 7 134399 59651 59651 59651 7 7 780654 2091 6267426088790895029637 2110081 2376205 3 3 :=
  shortAgreeF (xs:=ticketRows 134391 2091 64 0 0 8 0x93e3b855bb182e4900091083249c134efd81dbb2400239773919250d81a339c630008cc54e420f990eec34b7300022b47790707605fbd1a4930008aae763ca33eb836641cec002213e08d7e6a1f9385c1f3000853532315559795192c5980020c269) (by decide +kernel)
private theorem nk51 : ShortCoverage 923 8 7 134399 59651 59651 59651 7 7 780654 2091 6267426088790895029637 2376205 2674291 3 3 :=
  shortAgreeF (xs:=ticketRows 134391 2091 64 0 3 8 0xd3bf10864bc61cb7a0014673909cc7244c0be7993c000a11fa84dbb02a189d0e14a8004f620426793efda6ee488540026fc7a1309093485e359652001320fc096d8854296fc9f63000966d8c4acf5a97d0833a988004a18e22503a76d34836864c002455b1) (by decide +kernel)
private theorem eightRight_slope3 : EightBand 923 8 7 7 1590001 2674291 3 3 :=
  (((((EightBand.of_card card_eightRight nk5T).join (EightBand.of_card card_eightRight nk5U)).join ((EightBand.of_card card_eightRight_part1 nk52).join (EightBand.of_card card_eightRight nk53))).join (((EightBand.of_card card_eightRight_part1 nk54).join (EightBand.of_card card_eightRight_part1 nk55)).join ((EightBand.of_card card_eightRight nk56).join (EightBand.of_card card_eightRight_part1 nk57)))).join ((((EightBand.of_card card_eightRight nk58).join (EightBand.of_card card_eightRight nk59)).join ((EightBand.of_card card_eightRight_part2 nk5V).join (EightBand.of_card card_eightRight nk5W))).join (((EightBand.of_card card_eightRight_part2 nk5X).join (EightBand.of_card card_eightRight_part2 nk5Y)).join ((EightBand.of_card card_eightRight_part2 nk5Z).join ((EightBand.of_card card_eightRight_part3 nk50).join (EightBand.of_card card_eightRight_part3 nk51))))))
private theorem nk6a : ShortCoverage 923 8 7 68039 26561 26561 26561 7 7 506798 1048 292683078265951483910 1590001 1632092 4 4 :=
  shortAgreeF (xs:=ticketRows 68031 1048 59 13 0 4 0xb9de53acff46b589e5000639d6ec6393c8fff7f527fe40018b968bc564abddbee5f530600062374f3a991aae370b5198c400186715) (by decide +kernel)
private theorem nk6b : ShortCoverage 923 8 7 69478 26002 26002 26002 7 7 451542 870 279116264081749079387 1632092 1639150 4 4 :=
  shortAgreeF (xs:=[⟨60881,1036,1639149,457659761842806477,5825⟩]) (by decide +kernel)
private theorem nk6i : ShortCoverage 923 8 7 68039 26561 26561 26561 7 7 506798 1048 292683078265951483910 1639150 1697411 4 4 :=
  shortAgreeF (xs:=ticketRows 68031 1048 59 0 0 7 0x66de20c99962cb7000679a0b3576d03b66cac180033934d99ed4c050dbb6440019a9c1cc8fb100dc35e1e000cc4ede613586062d90c200065a35b2eee9b9038577f000328fa39698e3c3f0305c40019255f) (by decide +kernel)
private theorem nk6j : ShortCoverage 923 8 7 69478 26002 26002 26002 7 7 451542 870 279116264081749079387 1697411 1708068 4 4 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 3 0x287d9d1ceba4590ecec541a1023a99e73288d156c3801150680d7ab379c6c5302de58e785419f4f0) (by decide +kernel)
private theorem nk6k : ShortCoverage 923 8 7 68039 26561 26561 26561 7 7 506798 1048 292683078265951483910 1708068 1763705 4 4 :=
  shortAgreeF (xs:=ticketRows 68031 1048 59 0 0 8 0xd105e97fd5f2382000d74bc6866cd2088c15e60006b60274218b1c27985ce800358529a063a20ea286584001aa86ecfe401550f5ccae000d4865e7b7b1fc33bf08400069b3073cb2008f208a6480034b0479d7d168357e9c40001a3671) (by decide +kernel)
private theorem nk6l : ShortCoverage 923 8 7 68039 26561 26561 26561 7 7 506798 1048 292683078265951483910 1763705 1767309 4 4 :=
  shortAgreeF (xs:=[⟨60691,1048,1767308,471078399814021039,0⟩]) (by decide +kernel)
private abbrev ncR5 := ShortCoverage 923 8 7 69478 26002 26002 26002 7 7 451542 870 279116264081749079387
private theorem nk6m : ncR5 1767309 1791133 4 4 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0x6dfe9433a871f3ff811166d5272897a4aa9737238d2e0459b4704996e91652956ab39cd1146ce5ae855a400f02dfe69094451b2bb899e68ec6f9862cb9fe1146c7811147a37fc797f2016b0451b13b6a36e8cfe7608399d201146c315a7fda3052832e3f6b08451b02f2) (by decide +kernel)
private theorem nk6n : ncR5 1791133 1820514 4 4 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0x69f745bd99aad3c1186f1d865e3a7715f0b1cbaa20459bb8cf00069c93a643ef7f061166ea8f4001a6caea42a669bd0459b9ba1000699c418c687957a1166e341685fa604fc9dd88b324459b7e69000696e44bd487a9ac1166dbf3287ba55595d5241f710459b6234) (by decide +kernel)
private theorem nk6o : ncR5 1820514 1835647 4 4 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 0 0 4 0xd4a704a2318e956230e013f6a3be63b3f57c841186fce07512265490dbae208c37c909a83720371646b6c461bd5f3) (by decide +kernel)
private theorem nk6p : ShortCoverage 923 8 7 159605 64949 64949 64949 7 7 1122501 2471 9904204220568473549365 1835647 1954199 4 4 :=
  shortAgreeF (xs:=ticketRows 159597 2471 64 0 0 8 0xe064e1c76232206e00077465b80225f0fb7744d04001db6c4df37fad52fa1381200075e8fb784e2bde2903a608001d2525dd156f92fdba198e000736bf373194402f0d7be94001cc3e3dbb88a4030c4013b00071d44b6a60a4de0b6027cc001c2077) (by decide +kernel)
private theorem nk6c : ShortCoverage 923 8 7 69478 26002 26002 26002 7 7 451542 870 279116264081749079387 1954199 1968988 4 4 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 6 0x8976d7dff723c9abc70e4782d6e2afb5a474a4bb2416c391dfe4a884ed6413c93e9d9670e277eb662a5b55adf6bd7bd668389df1e98aaed41ca05ceda3730e2779362447b4d0a1512708144389ddbe7) (by decide +kernel)
private abbrev ncP6 := ShortCoverage 923 8 7 159605 64949 64949 64949 7 7 1122501 2471 9904204220568473549365
private theorem nk6d : ncP6 1968988 2063299 4 4 :=
  shortAgreeF (xs:=ticketRows 159597 2471 64 0 0 8 0xe62bd28f8aaa78810007def0b9765116007c0fe38001f641de586c37a0efb2d910007d31e39354a9f5def62b28001f196ee41eea64e9c1d7760007b94978d88505355df1724001eaebee2a67ed567a0226900079e2ab87a8da7f49a223d8001e4234) (by decide +kernel)
private theorem nk6e : ncP6 2063299 2102680 4 4 :=
  shortAgreeF (xs:=ticketRows 159597 2471 64 0 0 8 0xe845b3385938cd5300080565fa031d5fe98e944a400200560e7efd900fa7ea83e0007ff5139ecebdd6fe93b224001febfee7739babb7d906c20007f66a39cc26d24e7a30f98001fc671e6c73f2111c633950007ea13399e60bd233d46448001f9207) (by decide +kernel)
private theorem nk6f : ncP6 2102680 2110081 4 4 :=
  shortAgreeF (xs:=ticketRows 159597 2471 64 14 0 2 0xcadba26feb21b1f93eac00203280cb1fa1a64a9806bc81800020240c) (by decide +kernel)
private theorem nk6g : ShortCoverage 923 8 7 134399 59651 59651 59651 7 7 780654 2091 6267426088790895029637 2110081 2376205 4 4 :=
  shortAgreeF (xs:=ticketRows 134391 2091 64 0 0 8 0x93e3b855bb182e4900091083249c134efd81dbb2400239773919250d81a339c630008cc54e420f990eec34b7300022b47790707605fbd1a4930008aae763ca33eb836641cec002213e08d7e6a1f9385c1f3000853532315559795192c5980020c269) (by decide +kernel)
private theorem nk6h : ShortCoverage 923 8 7 134399 59651 59651 59651 7 7 780654 2091 6267426088790895029637 2376205 2674291 4 4 :=
  shortAgreeF (xs:=ticketRows 134391 2091 64 0 3 8 0xd3bf10864bc61cb7a0014673909cc7244c0be7993c000a11fa84dbb02a189d0e14a8004f620426793efda6ee488540026fc7a1309093485e359652001320fc096d8854296fc9f63000966d8c4acf5a97d0833a988004a18e22503a76d34836864c002455b1) (by decide +kernel)
private theorem eightRight_slope4 : EightBand 923 8 7 7 1590001 2674291 4 4 :=
  (((((EightBand.of_card card_eightRight_part1 nk6a).join (EightBand.of_card card_eightRight nk6b)).join ((EightBand.of_card card_eightRight_part1 nk6i).join (EightBand.of_card card_eightRight nk6j))).join (((EightBand.of_card card_eightRight_part1 nk6k).join (EightBand.of_card card_eightRight_part1 nk6l)).join ((EightBand.of_card card_eightRight nk6m).join (EightBand.of_card card_eightRight nk6n)))).join ((((EightBand.of_card card_eightRight nk6o).join (EightBand.of_card card_eightRight_part2 nk6p)).join ((EightBand.of_card card_eightRight nk6c).join (EightBand.of_card card_eightRight_part2 nk6d))).join (((EightBand.of_card card_eightRight_part2 nk6e).join (EightBand.of_card card_eightRight_part2 nk6f)).join ((EightBand.of_card card_eightRight_part3 nk6g).join (EightBand.of_card card_eightRight_part3 nk6h)))))
private theorem nk6q : ShortCoverage 923 8 7 68039 26561 26561 26561 7 7 506798 1048 292683078265951483910 1590001 1635881 5 5 :=
  shortAgreeF (xs:=ticketRows 68031 1048 59 13 0 5 0x2d3995544db2b86b04c0018f628b4b651741e46cb0f8f000633f66e2f93601e8efdf202c0018a8d7bace49a373479b86b0000620756edb9188c2f12ad2adc00185f28) (by decide +kernel)
private theorem nk6r : ShortCoverage 923 8 7 69478 26002 26002 26002 7 7 451542 870 279116264081749079387 1635881 1639150 5 5 :=
  shortAgreeF (xs:=[⟨60881,1036,1639149,457689456201165381,5653⟩]) (by decide +kernel)
private abbrev ncP7 := ShortCoverage 923 8 7 68039 26561 26561 26561 7 7 506798 1048 292683078265951483910
private theorem nk6w : ncP7 1639150 1708068 5 5 :=
  shortAgreeF (xs:=ticketRows 68031 1048 59 0 0 8 0xce43c80484465aa000d0811e6f5c81a9172e7b00067d3c33576d03b66cac180033934d99ed4c050dbb6440019a9c1cc8fb100dc35e1e000cc4ede613586062d90c200065a35b2eee9b9038577f000328fa39698e3c3f0305c40019255f) (by decide +kernel)
private theorem nk6x : ncP7 1708068 1763705 5 5 :=
  shortAgreeF (xs:=ticketRows 68031 1048 59 0 0 8 0xd105e97fd5f2382000d74bc6866cd2088c15e60006b60274218b1c27985ce800358529a063a20ea286584001aa86ecfe401550f5ccae000d4865e7b7b1fc33bf08400069b3073cb2008f208a6480034b0479d7d168357e9c40001a3671) (by decide +kernel)
private theorem nk6y : ncP7 1763705 1770227 5 5 :=
  shortAgreeF (xs:=ticketRows 68031 1048 59 0 0 2 0x345610bf2d18d5f0003605e5a266d3c2918bebc001af78c) (by decide +kernel)
private theorem nk6z : ShortCoverage 923 8 7 69478 26002 26002 26002 7 7 451542 870 279116264081749079387 1770227 1777157 5 5 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 3 0x2619a3b516e38121970451b1e0498ce8dd40cd2d2678c1146c4eda639a34616539b7b7e8451b0c56) (by decide +kernel)
private theorem nk6A : ShortCoverage 923 8 7 159605 64949 64949 64949 7 7 1122501 2471 9904204220568473549365 1777157 1891069 5 5 :=
  shortAgreeF (xs:=ticketRows 159597 2471 64 14 0 8 0x37455be4bf6e86638001cdafc000373194402f0d7be94001cc3e300036ee22900c31004ec001c751200036a60a4de0b6027cc001c2077000368c5e49cfb450938001c027e0003641660d6930a011c001baa3d000360faeec112238ecc001b6fccdf035de3bf414e8ac030001b396b) (by decide +kernel)
private theorem nk6B : ShortCoverage 923 8 7 159605 64949 64949 64949 7 7 1122501 2471 9904204220568473549365 1891069 1954199 5 5 :=
  shortAgreeF (xs:=ticketRows 159597 2471 64 0 0 4 0xe064e1c76232206e00077465b80225f0fb7744d04001db6c4df37fad52fa1381200075e8fb784e2bde2903a608001d2525) (by decide +kernel)
private theorem nk6C : ShortCoverage 923 8 7 69478 26002 26002 26002 7 7 451542 870 279116264081749079387 1954199 1968988 5 5 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 7 0x1fafb5fc6823f4e3780391e0b5b7e76d6eecd483b53450e2780429fdfb593d9fd26e35f4389dfad95016d590fa946104f80e277c7a5f29b537ce36c3bc118389debb881c6d42c3cde6d14a10e2779362027b4d6c57bc48ae10389ddbe7) (by decide +kernel)
private abbrev ncP8 := ShortCoverage 923 8 7 159605 64949 64949 64949 7 7 1122501 2471 9904204220568473549365
private theorem nk6D : ncP8 1968988 2063299 5 5 :=
  shortAgreeF (xs:=ticketRows 159597 2471 64 0 0 8 0xe62bd28f8aaa78810007def0b9765116007c0fe38001f641de586c37a0efb2d910007d31e39354a9f5def62b28001f196ee41eea64e9c1d7760007b94978d88505355df1724001eaebee2a67ed567a0226900079e2ab87a8da7f49a223d8001e4234) (by decide +kernel)
private theorem nk6s : ncP8 2063299 2102680 5 5 :=
  shortAgreeF (xs:=ticketRows 159597 2471 64 0 0 8 0xe845b3385938cd5300080565fa031d5fe98e944a400200560e7efd900fa7ea83e0007ff5139ecebdd6fe93b224001febfee7739babb7d906c20007f66a39cc26d24e7a30f98001fc671e6c73f2111c633950007ea13399e60bd233d46448001f9207) (by decide +kernel)
private theorem nk6t : ncP8 2102680 2110081 5 5 :=
  shortAgreeF (xs:=ticketRows 159597 2471 64 14 0 2 0xadf3a28e1f57777c8344002032806f0fa1d9b00f462d5ab40020240c) (by decide +kernel)
private theorem nk6u : ShortCoverage 923 8 7 134399 59651 59651 59651 7 7 780654 2091 6267426088790895029637 2110081 2376205 5 5 :=
  shortAgreeF (xs:=ticketRows 134391 2091 64 0 0 8 0x93e3b855bb182e4900091083249c134efd81dbb2400239773919250d81a339c630008cc54e420f990eec34b7300022b47790707605fbd1a4930008aae763ca33eb836641cec002213e08d7e6a1f9385c1f3000853532315559795192c5980020c269) (by decide +kernel)
private theorem nk6v : ShortCoverage 923 8 7 134399 59651 59651 59651 7 7 780654 2091 6267426088790895029637 2376205 2674291 5 5 :=
  shortAgreeF (xs:=ticketRows 134391 2091 64 0 3 8 0xd3bf10864bc61cb7a0014673909cc7244c0be7993c000a11fa84dbb02a189d0e14a8004f620426793efda6ee488540026fc7a1309093485e359652001320fc096d8854296fc9f63000966d8c4acf5a97d0833a988004a18e22503a76d34836864c002455b1) (by decide +kernel)
private theorem eightRight_slope5 : EightBand 923 8 7 7 1590001 2674291 5 5 :=
  ((((EightBand.of_card card_eightRight_part1 nk6q).join ((EightBand.of_card card_eightRight nk6r).join (EightBand.of_card card_eightRight_part1 nk6w))).join (((EightBand.of_card card_eightRight_part1 nk6x).join (EightBand.of_card card_eightRight_part1 nk6y)).join ((EightBand.of_card card_eightRight nk6z).join (EightBand.of_card card_eightRight_part2 nk6A)))).join (((EightBand.of_card card_eightRight_part2 nk6B).join ((EightBand.of_card card_eightRight nk6C).join (EightBand.of_card card_eightRight_part2 nk6D))).join (((EightBand.of_card card_eightRight_part2 nk6s).join (EightBand.of_card card_eightRight_part2 nk6t)).join ((EightBand.of_card card_eightRight_part3 nk6u).join (EightBand.of_card card_eightRight_part3 nk6v)))))
private abbrev nbO0 := ShortCoverage 923 8 7 68039 26561 26561 26561 7 7 506798 1048 292683078265951483910
private theorem nk6E : nbO0 1590001 1656786 6 6 :=
  shortAgreeF (xs:=ticketRows 68031 1048 59 13 0 8 0x65ddd372070aefe000651f440019698e3c3f0305c40019255fb6fe56a574747f1c95000640bb6ded94e91354ec1d1440018e511ad864fd41519e4091d00062fabac69931ad09327aead800189c6ccee648d1187ce99c1500061e8aae6b917a2442e9ec5ec00185bb6) (by decide +kernel)
private theorem nk6F : nbO0 1656786 1726500 6 6 :=
  shortAgreeF (xs:=ticketRows 68031 1048 59 0 0 8 0xcf2c8023c822992000d2c11e75f45a0d5fa71000068d9c7390f201211196a8003420479bd7206a45cb9ec0019f4f0cd5db40ed9b2b06000ce4d3667b5301436ed9100066a707323ec40370d7878003313b7984d61818b64308001968d6) (by decide +kernel)
private theorem nk6I : nbO0 1726500 1772631 6 6 :=
  shortAgreeF (xs:=ticketRows 68031 1048 59 0 0 8 0xd1769dc1688255c000d862b6899b4f0a462faf0006bde334417a5ff57c8e080035d2f1a19b34822305798001ad809d0862c709e6173a000d614a6818e883a8a19610006aa1bb3f9005543d732b8003521979edec7f0cefc210001a6cc1) (by decide +kernel)
private theorem nk6J : nbO0 1772631 1777157 6 6 :=
  shortAgreeF (xs:=[⟨60749,1048,1777156,472184655925387766,0⟩]) (by decide +kernel)
private theorem nk6K : ShortCoverage 923 8 7 159605 64949 64949 64949 7 7 1122501 2471 9904204220568473549365 1777157 1891069 6 6 :=
  shortAgreeF (xs:=ticketRows 159597 2471 64 0 0 8 0xdd156f92fdba198e000736bf373194402f0d7be94001cc3e3dbb88a4030c4013b00071d44b6a60a4de0b6027cc001c2077da3179273ed1424e0007009fb641660d6930a011c001baa3dd83ebbb04488e3b30006dbf335e1b519633885250001b396b) (by decide +kernel)
private theorem nk6L : ShortCoverage 923 8 7 159605 64949 64949 64949 7 7 1122501 2471 9904204220568473549365 1891069 1956840 6 6 :=
  shortAgreeF (xs:=ticketRows 159597 2471 64 0 0 4 0xe088d834b6c4109e000776f9f80225f0fb7744d04001db6c4df37fad52fa1381200075e8fb784e2bde2903a608001d2525) (by decide +kernel)
private theorem nk6M : ShortCoverage 923 8 7 69478 26002 26002 26002 7 7 451542 870 279116264081749079387 1956840 1968988 6 6 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 12 0 6 0x30f76c04ba35be4c460713c16b7895b5c0329013b70a8389e010ac52dacc40c798ce44e1c4efd6ce2eed58e5fded6594a0e277c7a711f6a785fe220e5578713bd77189fb51066e7306eed4389de4d8) (by decide +kernel)
private theorem nk6N : ShortCoverage 923 8 7 159605 64949 64949 64949 7 7 1122501 2471 9904204220568473549365 1968988 2063299 6 6 :=
  shortAgreeF (xs:=ticketRows 159597 2471 64 0 0 8 0xe62bd28f8aaa78810007def0b9765116007c0fe38001f641de586c37a0efb2d910007d31e39354a9f5def62b28001f196ee41eea64e9c1d7760007b94978d88505355df1724001eaebee2a67ed567a0226900079e2ab87a8da7f49a223d8001e4234) (by decide +kernel)
private theorem nk6O : ShortCoverage 923 8 7 159605 64949 64949 64949 7 7 1122501 2471 9904204220568473549365 2063299 2096453 6 6 :=
  shortAgreeF (xs:=ticketRows 159597 2471 64 0 0 6 0xe7efd900fa7ea83e0007ff5139ecebdd6fe93b224001febfee7739babb7d906c20007f66a39cc26d24e7a30f98001fc671e6c73f2111c633950007ea13399e60bd233d46448001f9207) (by decide +kernel)
private abbrev ncP9 := ShortCoverage 923 8 7 134399 59651 59651 59651 7 7 780654 2091 6267426088790895029637
private theorem nk6P : ncP9 2096453 2332532 6 6 :=
  shortAgreeF (xs:=ticketRows 134391 2091 64 14 0 8 0x249c134efd81dbb240023977300024649436068ce718c002331530002420f990eec34b7300022b477000241c1d817ef46924c0022ab9d00023ca33eb836641cec002213e0000235f9a87e4e1707cc00214d4c0002315559795192c5980020c26981162c80d8859c396cd000203280) (by decide +kernel)
private theorem nk6G : ncP9 2332532 2639851 6 6 :=
  shortAgreeF (xs:=ticketRows 134391 2091 64 0 0 8 0x9cc7244c0be7993c000a11faa6dd8150c4e870a540027b10299e4fbf69bb922150009bf1ea61212690bc6b2ca4002641f896d8854296fc9f63000966d8e567ad4be8419d4c400250c71940e9db4d20da1930009156c64f8ee156ec60b9240024420c) (by decide +kernel)
private theorem nk6H : ncP9 2639851 2674291 6 6 :=
  shortAgreeF (xs:=[⟨130741,2091,2674290,11382993410042422717,0⟩]) (by decide +kernel)
private theorem eightRight_slope6 : EightBand 923 8 7 7 1590001 2674291 6 6 :=
  ((((EightBand.of_card card_eightRight_part1 nk6E).join ((EightBand.of_card card_eightRight_part1 nk6F).join (EightBand.of_card card_eightRight_part1 nk6I))).join ((EightBand.of_card card_eightRight_part1 nk6J).join ((EightBand.of_card card_eightRight_part2 nk6K).join (EightBand.of_card card_eightRight_part2 nk6L)))).join (((EightBand.of_card card_eightRight nk6M).join ((EightBand.of_card card_eightRight_part2 nk6N).join (EightBand.of_card card_eightRight_part2 nk6O))).join ((EightBand.of_card card_eightRight_part3 nk6P).join ((EightBand.of_card card_eightRight_part3 nk6G).join (EightBand.of_card card_eightRight_part3 nk6H)))))
private theorem nk6Q : ShortCoverage 923 8 7 68039 26561 26561 26561 7 7 506798 1048 292683078265951483910 1590001 1636030 7 7 :=
  shortAgreeF (xs:=ticketRows 68031 1048 59 13 0 6 0xab9655909e54bdd4d500063daf400194832f516ecbdcc0018d22edd064e33e65860c68500062bf430f992d367953a5aa2c00189143987e4868c8adea786700061cad8001917263b79963bc40018578e) (by decide +kernel)
private theorem nk6R : ShortCoverage 923 8 7 69478 26002 26002 26002 7 7 451542 870 279116264081749079387 1636030 1639150 7 7 :=
  shortAgreeF (xs:=[⟨60872,1035,1639149,457723697952306140,5870⟩]) (by decide +kernel)
private abbrev ncQ0 := ShortCoverage 923 8 7 68039 26561 26561 26561 7 7 506798 1048 292683078265951483910
private theorem nk6V : ncQ0 1639150 1708068 7 7 :=
  shortAgreeF (xs:=ticketRows 68031 1048 59 0 0 8 0xce43c80484465aa000d0811e6f5c81a9172e7b00067d3c33576d03b66cac180033934d99ed4c050dbb6440019a9c1cc8fb100dc35e1e000cc4ede613586062d90c200065a35b2eee9b9038577f000328fa39698e3c3f0305c40019255f) (by decide +kernel)
private theorem nk6W : ncQ0 1708068 1763705 7 7 :=
  shortAgreeF (xs:=ticketRows 68031 1048 59 0 0 8 0xd105e97fd5f2382000d74bc6866cd2088c15e60006b60274218b1c27985ce800358529a063a20ea286584001aa86ecfe401550f5ccae000d4865e7b7b1fc33bf08400069b3073cb2008f208a6480034b0479d7d168357e9c40001a3671) (by decide +kernel)
private theorem nk6X : ncQ0 1763705 1777157 7 7 :=
  shortAgreeF (xs:=ticketRows 68031 1048 59 0 0 3 0x68d89715cd2a1f60006c781345da7705a209570003618ada266d3c2918bebc001af78c) (by decide +kernel)
private theorem nk6Y : ShortCoverage 923 8 7 159605 64949 64949 64949 7 7 1122501 2471 9904204220568473549365 1777157 1891069 7 7 :=
  shortAgreeF (xs:=ticketRows 159597 2471 64 0 0 8 0xdd156f92fdba198e000736bf373194402f0d7be94001cc3e3dbb88a4030c4013b00071d44b6a60a4de0b6027cc001c2077da3179273ed1424e0007009fb641660d6930a011c001baa3dd83ebbb04488e3b30006dbf335e1b519633885250001b396b) (by decide +kernel)
private theorem nk6Z : ShortCoverage 923 8 7 159605 64949 64949 64949 7 7 1122501 2471 9904204220568473549365 1891069 1956840 7 7 :=
  shortAgreeF (xs:=ticketRows 159597 2471 64 0 0 4 0xe088d834b6c4109e000776f9f80225f0fb7744d04001db6c4df37fad52fa1381200075e8fb784e2bde2903a608001d2525) (by decide +kernel)
private theorem nk60 : ShortCoverage 923 8 7 69478 26002 26002 26002 7 7 451542 870 279116264081749079387 1956840 1968988 7 7 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 6 0 6 0x5db0233959d2e3421c4f05ad8bb5c243b027faf48389e010a036b352e2513dc858713bf5b2bed596ce483cabb90e277c7a65da9f22d0b54aee21c4ef5dc0bb51280e7508ab1c389de4d8) (by decide +kernel)
private theorem nk61 : ShortCoverage 923 8 7 159605 64949 64949 64949 7 7 1122501 2471 9904204220568473549365 1968988 2063299 7 7 :=
  shortAgreeF (xs:=ticketRows 159597 2471 64 0 0 8 0xe62bd28f8aaa78810007def0b9765116007c0fe38001f641de586c37a0efb2d910007d31e39354a9f5def62b28001f196ee41eea64e9c1d7760007b94978d88505355df1724001eaebee2a67ed567a0226900079e2ab87a8da7f49a223d8001e4234) (by decide +kernel)
private theorem nk62 : ShortCoverage 923 8 7 159605 64949 64949 64949 7 7 1122501 2471 9904204220568473549365 2063299 2096453 7 7 :=
  shortAgreeF (xs:=ticketRows 159597 2471 64 0 0 6 0xe7efd900fa7ea83e0007ff5139ecebdd6fe93b224001febfee7739babb7d906c20007f66a39cc26d24e7a30f98001fc671e6c73f2111c633950007ea13399e60bd233d46448001f9207) (by decide +kernel)
private abbrev ncQ1 := ShortCoverage 923 8 7 134399 59651 59651 59651 7 7 780654 2091 6267426088790895029637
private theorem nk6S : ncQ1 2096453 2332532 7 7 :=
  shortAgreeF (xs:=ticketRows 134391 2091 64 0 0 8 0x92704d3bf6076ec90008e5dce4649436068ce718c002331539083e643bb0d2dcc0008ad1de41c1d817ef46924c0022ab9d8f28cfae0d99073b000884f8235f9a87e4e1707cc00214d4c8c55565e5464b1660008309a62c8800f34bc8fe7c00203280) (by decide +kernel)
private theorem nk6T : ncQ1 2332532 2639851 7 7 :=
  shortAgreeF (xs:=ticketRows 134391 2091 64 0 0 8 0x9cc7244c0be7993c000a11faa6dd8150c4e870a540027b10299e4fbf69bb922150009bf1ea61212690bc6b2ca4002641f896d8854296fc9f63000966d8e567ad4be8419d4c400250c71940e9db4d20da1930009156c64f8ee156ec60b9240024420c) (by decide +kernel)
private theorem nk6U : ncQ1 2639851 2674291 7 7 :=
  shortAgreeF (xs:=[⟨130741,2091,2674290,11382993410042422717,0⟩]) (by decide +kernel)
private theorem eightRight_slope7 : EightBand 923 8 7 7 1590001 2674291 7 7 :=
  ((((EightBand.of_card card_eightRight_part1 nk6Q).join ((EightBand.of_card card_eightRight nk6R).join (EightBand.of_card card_eightRight_part1 nk6V))).join ((EightBand.of_card card_eightRight_part1 nk6W).join ((EightBand.of_card card_eightRight_part1 nk6X).join (EightBand.of_card card_eightRight_part2 nk6Y)))).join (((EightBand.of_card card_eightRight_part2 nk6Z).join ((EightBand.of_card card_eightRight nk60).join (EightBand.of_card card_eightRight_part2 nk61))).join (((EightBand.of_card card_eightRight_part2 nk62).join (EightBand.of_card card_eightRight_part3 nk6S)).join ((EightBand.of_card card_eightRight_part3 nk6T).join (EightBand.of_card card_eightRight_part3 nk6U)))))
private theorem eightRight : EightBand 923 8 7 7 1590001 2674291 0 7 :=
  (((eightRight_slope0.stack eightRight_slope1).stack (eightRight_slope2.stack eightRight_slope3)).stack ((eightRight_slope4.stack eightRight_slope5).stack (eightRight_slope6.stack eightRight_slope7)))
private def ns_eightShort : List Node := unpackNodes 1 0 7 16 64 1 4171237 0x1928d918f3993146325f6162bc46c4077c02f59325b8b62b814c9639d8aca732562e62acfcc94d898a9ccb2508362a140c936418a6c9b24a886294e4c91db58a39eb24597648536c503f1880a4004090647b3ec4f47d91d1c31399d646d7cc4d82591999b13264645f2cc4bab9915f5b12ae6645060c49c499123331232e644262c87ccd90e51b11b3564316ac45cb590a5eb1131c641998c4000190000310000640000c400019000031000064b2e2c563b18ac33b1 (unpackNodes 1 738 7 17 64 3235 5127766 0x7514cb733a4a4db9324d95b2c12efdc047fd24e29824d9189a6465983ae497946496e8e425aa99241e987079cb6e944a4a80324a4f3248a2b14872b16ff7cc6e09cbb657fdb390fc000000b50c7eb2277d6a28cb6830ca4611b245cdb244253143e1b168cacc66c64b20b3181f441788d3e58641e48501e483b7e4209f191f3a98a3377e9fb47d3ddf313d81315ec1cc5c9d4b1d4c981d33187951e4779fe4944bfe9042fd55044b52cbca37363236b1b288087e83967d188b18186798 (unpackNodes 1 806 8 18 64 7861 8352617 0x2b395c955f819157a56456b5995572a64ac2ef26afb3c9ac82f2aad81c9552fd91547364550959153d564aa77326a888c9aaa172aa5b1c9542d59150526453fb1914f8464a91132a9f2bc97dc3e5df5fc9728b18c4a2a6313efc530f8554b13e0c604f7a18529599149ca6400098019eb27e66a09f4f2a44a3c93528a6d53328d9cc997a27d65a71f44e0818137f06144356450e019000150050b15913ecf63141c06450631965091f98fad7d27164c49c24313ba412cee124b62e95f58a347d00000013a46644d8a18c4e2619 (unpackNodes 101 89326 7 17 64 14560 14058064 0xbd9b65079180079200079180079180bf67e6bd99e5bd9965bd98e5095e01079080079000079080bd9765bd9765b97fe6b6136503c08003b78003ae8003a480b767e6b57ce5b55465b52b65034a00033f0004f681032900b4a765b47865b60a66b416e502bc8002b00002a300029500b37965b341e5b4c766b2cbe502138002038001f40001e380b3cc66b1c8e5b182e5b13a65030301013280011e80010b00b050e5affd65b16266af4ce5004800003080001880000000afe4e6adc2e5 (unpackNodes 101 93203 7 17 41 24268 22816797 0xb7de66b610e5000300000380000380000300b7dde6b60fe5b60fe5b60f6501d081000280000300000280b60ee5b60ee5b7dbe6b60e65000200000200000200000200b7dae6b60d65b60ce5b60ce500010000018001ce81000100b60be5b60be5b7d866b60ae5000080000080000000000080b609e5b60965 ([])))))
private theorem card_eightShort : BandCard 8 7 7 69478 26002 451542 870 279116264081749079387 := by
  have hp : pageMix 8 7 69478 26002 451542 870 0 4170786 ns_eightShort=true := by decide +kernel
  refine rapidBand19 hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem nk63 : ShortCoverage 590 8 7 69478 26002 26002 26002 7 7 451542 870 279116264081749079387 1350000 1590001 0 0 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 7 5 0x10ae1992d76ad26fee1a8531842f00171ac6e5c491710e760314bcf6e00b7c6322a55de27b2281885daff805e5b076c1b1ef922e70c22c0806031837e9a67c5b8ebcb863953120) (by decide +kernel)
private theorem eightShort_slope0 : EightBand 590 8 7 7 1350000 1590001 0 0 :=
  (EightBand.of_card card_eightShort nk63)
private theorem nk64 : ShortCoverage 590 8 7 69478 26002 26002 26002 7 7 451542 870 279116264081749079387 1350000 1590001 1 1 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 5 6 0x2b73cc90e51164b6c69c294c217802e998c8d63f5fd9636862176bfe05bc7181eaee8018af80c42eb05c0c6960c9a71dfe62d0218457b258194fbf4e714b4334012304a9890031d17e76c13bd5e030c711529f8) (by decide +kernel)
private theorem eightShort_slope1 : EightBand 590 8 7 7 1350000 1590001 1 1 :=
  (EightBand.of_card card_eightShort nk64)
private theorem nk65 : ShortCoverage 590 8 7 69478 26002 26002 26002 7 7 451542 870 279116264081749079387 1350000 1590001 2 2 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 6 6 0x8ee7d925b2abbab1fee0529842f002f198c90ccd16c1b32862176bfe02e418b0f82dc3465ab461972e8302e4382a2df55b4f0b846095d527033277ea144e85582d4c60953120032d37de8e5707b41c44711512ff) (by decide +kernel)
private theorem eightShort_slope2 : EightBand 590 8 7 7 1350000 1590001 2 2 :=
  (EightBand.of_card card_eightShort nk65)
private theorem nk66 : ShortCoverage 590 8 7 69478 26002 26002 26002 7 7 451542 870 279116264081749079387 1350000 1590001 3 3 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 5 6 0x39745c921697624a2d3c294c2178032218c8f0910b23d3c462176bfe05e3b141e3974a652810c32e0b700ce7e08ba3f54c0fb23182570ee81a61bf51b4b9f03a1dc300a9890034837d61ff5b87657607094fd37) (by decide +kernel)
private theorem eightShort_slope3 : EightBand 590 8 7 7 1350000 1590001 3 3 :=
  (EightBand.of_card card_eightShort nk66)
private theorem nk67 : ShortCoverage 590 8 7 69478 26002 26002 26002 7 7 451542 870 279116264081749079387 1350000 1590001 4 4 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 2 7 0xec4991e484fb3283f84521842f02ed9912074d5c7382e05218260830498c97e6d53b0fac861976bfe30ef88f8fdad64c45f86116d91e35af8063c1d26a132e060157938376f7ea3c2b5688ccf46015312037c37d1084bead858547094f03d) (by decide +kernel)
private theorem eightShort_slope4 : EightBand 590 8 7 7 1350000 1590001 4 4 :=
  (EightBand.of_card card_eightShort nk67)
private theorem nk68 : ShortCoverage 590 8 7 69478 26002 26002 26002 7 7 451542 870 279116264081749079387 1350000 1590001 5 5 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 6 7 0xaaddf92889464564a508521842f002fa3900e530123e64205217f915031d58c9a35194ab2a1861976bfe034d588193a3bba92ad06116b5da03c577f50f4046ddc62460154df703c6f7e9f555e513f2346015312003cdb7d4817d0b2a00c87014fa44) (by decide +kernel)
private theorem eightShort_slope5 : EightBand 590 8 7 7 1350000 1590001 5 5 :=
  (EightBand.of_card card_eightShort nk68)
private theorem nk69 : ShortCoverage 590 8 7 69478 26002 26002 26002 7 7 451542 870 279116264081749079387 1350000 1590001 6 6 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 14 6 7 0x4ab5c649e07c08d787fd148610bc00646f1e4f562742f0280a32fa66c034158c9be3ef404817861976bfe01d70c40b798aa818f78304b5af20106b5fd833732a2f6e81805544ac083c6fd3575508b381e8c02a62400423f7e20fb5b674a13c70151ceb) (by decide +kernel)
private theorem eightShort_slope6 : EightBand 590 8 7 7 1350000 1590001 6 6 :=
  (EightBand.of_card card_eightShort nk69)
private theorem nk7a : ShortCoverage 590 8 7 69478 26002 26002 26002 7 7 451542 870 279116264081749079387 1350000 1590001 7 7 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 14 5 7 0xf8001926eafa0d4896c8521842f003cd78fe1609b3cb59085197f340039b18ec6251b1fd04e86197c42a03e258c8edcdb7ba749461176bfe040838987ab34c93c3886096f1a204a6780d8c68866f5fd06015907504b1b7e8de6b19525df45f953120) (by decide +kernel)
private theorem eightShort_slope7 : EightBand 590 8 7 7 1350000 1590001 7 7 :=
  (EightBand.of_card card_eightShort nk7a)
private theorem eightShort : EightBand 590 8 7 7 1350000 1590001 0 7 :=
  (((eightShort_slope0.stack eightShort_slope1).stack (eightShort_slope2.stack eightShort_slope3)).stack ((eightShort_slope4.stack eightShort_slope5).stack (eightShort_slope6.stack eightShort_slope7)))
private def ns_eightNarrow : List Node := unpackNodes 1 0 7 16 64 1 4171237 0x1928d918f3993146325f6162bc46c4077c02f59325b8b62b814c9639d8aca732562e62acfcc94d898a9ccb2508362a140c936418a6c9b24a886294e4c91db58a39eb24597648536c503f1880a4004090647b3ec4f47d91d1c31399d646d7cc4d82591999b13264645f2cc4bab9915f5b12ae6645060c49c499123331232e644262c87ccd90e51b11b3564316ac45cb590a5eb1131c641998c4000190000310000640000c400019000031000064b2e2c563b18ac33b1 (unpackNodes 1 738 7 17 64 3235 5127766 0x7514cb733a4a4db9324d95b2c12efdc047fd24e29824d9189a6465983ae497946496e8e425aa99241e987079cb6e944a4a80324a4f3248a2b14872b16ff7cc6e09cbb657fdb390fc000000b50c7eb2277d6a28cb6830ca4611b245cdb244253143e1b168cacc66c64b20b3181f441788d3e58641e48501e483b7e4209f191f3a98a3377e9fb47d3ddf313d81315ec1cc5c9d4b1d4c981d33187951e4779fe4944bfe9042fd55044b52cbca37363236b1b288087e83967d188b18186798 (unpackNodes 1 806 8 18 64 7861 8352617 0x2b395c955f819157a56456b5995572a64ac2ef26afb3c9ac82f2aad81c9552fd91547364550959153d564aa77326a888c9aaa172aa5b1c9542d59150526453fb1914f8464a91132a9f2bc97dc3e5df5fc9728b18c4a2a6313efc530f8554b13e0c604f7a18529599149ca6400098019eb27e66a09f4f2a44a3c93528a6d53328d9cc997a27d65a71f44e0818137f06144356450e019000150050b15913ecf63141c06450631965091f98fad7d27164c49c24313ba412cee124b62e95f58a347d00000013a46644d8a18c4e2619 (unpackNodes 101 89326 7 17 64 14560 14058064 0xbd9b65079180079200079180079180bf67e6bd99e5bd9965bd98e5095e01079080079000079080bd9765bd9765b97fe6b6136503c08003b78003ae8003a480b767e6b57ce5b55465b52b65034a00033f0004f681032900b4a765b47865b60a66b416e502bc8002b00002a300029500b37965b341e5b4c766b2cbe502138002038001f40001e380b3cc66b1c8e5b182e5b13a65030301013280011e80010b00b050e5affd65b16266af4ce5004800003080001880000000afe4e6adc2e5 (unpackNodes 101 93203 7 17 41 24268 22816797 0xb7de66b610e5000300000380000380000300b7dde6b60fe5b60fe5b60f6501d081000280000300000280b60ee5b60ee5b7dbe6b60e65000200000200000200000200b7dae6b60d65b60ce5b60ce500010000018001ce81000100b60be5b60be5b7d866b60ae5000080000080000000000080b609e5b60965 ([])))))
private theorem card_eightNarrow : BandCard 8 7 6 69478 26002 451542 870 270163828864870363356 := by
  have hp : pageMix 8 7 69478 26002 451542 870 0 4170786 ns_eightNarrow=true := by decide +kernel
  refine rapidBand19 hp (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private abbrev ncQ2 := ShortCoverage 923 8 7 69478 26002 26002 26002 7 7 451542 870 270163828864870363356
private theorem nk4l : ncQ2 1350000 1484348 0 0 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xb2de1ec360233764391865a98ef01385ae8a34330e4146196551fbcb60ed8363df245ce18458100f0dd81bb045669ad4486115b2e7c325fffd7f8dde53b818255ab3b1837e9a67c5b8ebcb863953120c265f72edacb730cf71c4543d1f0e17bf4fc5ebd163cc7114c4d1) (by decide +kernel)
private theorem nk4m : ncQ2 1484348 1566308 0 0 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xb9ce3e34ca01f03aeb18a5f998ee738f25d504bd8749c6297d5b3b9263aeb47c4fb36f418a5f140ae358dcb8922e21cec062979edcb7c6322a55de27b2281885daffad4b8b785218475b6c06217403fb52e2a4808dc9286741885c6f2f06989a3fff7fc1b2f86216f757) (by decide +kernel)
private theorem nk4n : ncQ2 1566308 1590001 0 0 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 3 0x2f0591c2fbd35543288531842f0b6ae43feca5b7c0a1214a608da2e799070b8d35db72a852980bf0) (by decide +kernel)
private theorem eightNarrow_slope0 : EightBand 923 8 7 6 1350000 1590001 0 0 :=
  ((EightBand.of_card card_eightNarrow nk4l).join ((EightBand.of_card card_eightNarrow nk4m).join (EightBand.of_card card_eightNarrow nk4n)))
private abbrev ncQ3 := ShortCoverage 923 8 7 69478 26002 26002 26002 7 7 451542 870 270163828864870363356
private theorem nk4o : ncQ3 1350000 1457587 1 1 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xb42614a6e4567488b218458f6cb1a583269c77f98b4086115ec96bc2e05b1d1076cf87e1825691f71e77fd9217292f43d060956466ca7dfa738a5a19a00918254c4831d17e76c13bd5e030c711529f8c54df4f8f9bd412f491c453df7f0b37b6e1238bae5db47094ae43) (by decide +kernel)
private theorem nk4p : ncQ3 1457587 1556338 1 1 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xb98e3a78528f38e46c18a5efdc6e638e226c79a6ab6446297abf9b8f6369ab47ec813b41885e6202e998c8d63f5fd9636862176bfeb78e303d5dd00315f01885d60bb1398a90cb0ae87496062171cbeb5e623791ed6e1e8521865b571b0af8718747afde393061968ece) (by decide +kernel)
private theorem nk4q : ncQ3 1556338 1590001 1 1 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 5 0x2e9791c4da1dbd64060529842f0ba4e43f78c9af80cf314a6089dee99901a09efe6881505297fd81ba663edadf58cf2fb814a5fb452e998f5371f958878f06297dca6) (by decide +kernel)
private theorem eightNarrow_slope1 : EightBand 923 8 7 6 1350000 1590001 1 1 :=
  ((EightBand.of_card card_eightNarrow nk4o).join ((EightBand.of_card card_eightNarrow nk4p).join (EightBand.of_card card_eightNarrow nk4q)))
private abbrev ncQ4 := ShortCoverage 923 8 7 69478 26002 26002 26002 7 7 451542 870 270163828864870363356
private theorem nk4r : ncQ4 1350000 1467160 2 2 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xb87e18510c67df0b6e184598c5f245844ecbae74e39c461161c1fb90e0a8b7d56d3c2e118257549f2a3810fc9f5cf39d7c60959611cb75fed033fefb20191825577f73277ea144e85582d4c60953120cb4df7a395c1ed07111c4544bff2597cac6ab1c14171c7094e0c8) (by decide +kernel)
private theorem nk4s : ncQ4 1467160 1554914 2 2 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xbabe39f344fd31076e1885ee786e818daa968f850c3dc62179880ba0634792b4de1a21d1885e08fef198c90ccd16c1b32862176bfeb9763183bd09f1f4571885d913ae418b0f82dc3465ab461972e83b8662635d181c2d75a1865bc41f1c787c6a67057607906196aa0f) (by decide +kernel)
private theorem nk4t : ncQ4 1554914 1590001 2 2 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 6 0xbafe47254739301a5a14a610bc2ea3914d238be1aece052982e72ab2641e777736a4875148602cfaac9901a32f3d9d4f285217fb99bb363ecb3e932b09f71485fafceecf8f199d09653caf86217d2ea) (by decide +kernel)
private theorem eightNarrow_slope2 : EightBand 923 8 7 6 1350000 1590001 2 2 :=
  ((EightBand.of_card card_eightNarrow nk4r).join ((EightBand.of_card card_eightNarrow nk4s).join (EightBand.of_card card_eightNarrow nk4t)))
private abbrev nbO1 := ShortCoverage 923 8 7 69478 26002 26002 26002 7 7 451542 870 270163828864870363356
private theorem nk4u : nbO1 1350000 1441744 3 3 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xbf860eb224882b188f18257ff3f39f822e8fd5303ec8c6095c3bad00e02e6999de83976182561e972097f97b456bc8fb1860155794d30dfa8da5cf81d0ee18054c4834a97e2edd680fdcb8870951da9d20df587fd6e1d95d81c253f4df4517c18f3248f3c0547094c94e) (by decide +kernel)
private theorem nk4v : nbO1 1441744 1544741 3 3 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xbc1636135ebd08f8711885e48932218c8f0910b23d3c462176bfec9263195dfab74730c1885d9666f158b541c6c634d4ac619738dbbc76283c72e94ca5021865c16e327988972f89c4a9b646196ca94bd661bdc1dbffd14781845a1bf73078546cb620f665a061164366) (by decide +kernel)
private theorem nk4w : nbO1 1544741 1576794 3 3 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xbb56424c9d13c9d06e148603d66ed59037b8ddbaf62c0521800afbbee3f714d7d91514b1485fc816efb8f91d25d2ef546c5217e64abc063d2dbce6da2f311485f6a3af0d8ed789e086006e46217c7c8bc363a23fbfe86e7981885eed12f118e3a73ce4ef1a846217aec0) (by decide +kernel)
private theorem nk4x : nbO1 1576794 1590001 3 3 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 5 3 0x1cba2e490b4bb125169e14a610bc01758c8af238e379acae294c182b82eb190f69cd7d38b4c852981fd8) (by decide +kernel)
private theorem eightNarrow_slope3 : EightBand 923 8 7 6 1350000 1590001 3 3 :=
  (((EightBand.of_card card_eightNarrow nk4u).join (EightBand.of_card card_eightNarrow nk4v)).join ((EightBand.of_card card_eightNarrow nk4w).join (EightBand.of_card card_eightNarrow nk4x)))
private abbrev nbO2 := ShortCoverage 923 8 7 69478 26002 26002 26002 7 7 451542 870 270163828864870363356
private theorem nk4y : nbO2 1350000 1420105 4 4 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xd76606693acf36037318256ad235af8063c1d26a132e060157938dba5fda9fa530bc67c1805544af76f7ea3c2b5688ccf460153120dd9df9bdd9a6ccafb418054a4137917dde2186c6085ec709510afdf0df44212fab616151c253c0f7a317bc9807f0afe3f07094bdc5) (by decide +kernel)
private theorem nk4z : nbO2 1420105 1533512 4 4 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xc00e31cd2af816d6e01865d991f03d8b7787a710015fc61973e46caee294ad9b994bf431865c423b0ef88f8fdad64c45f86116d91ec52e1e7f46aa12ba4e1845a86bb411860e2d10446880061166252c99612119498ee3360182588bdb54582f7c916bb446cc6095e39a) (by decide +kernel)
private theorem nk4A : nbO2 1533512 1562284 4 4 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xbd9e3cdaa9a3e6b80e1485f5aaef818f04d6a1891f42c6217ce10be063b3c4b53a1d5221885f15daf998e9926ab7daf3946217bcdbbebe386380488104c41885ea4c31fb8d6f4fdaa43555062178ef6c7ee3411fa966fb7b41885df5eb0498c97e6d53b0fac861976bfe) (by decide +kernel)
private theorem nk4B : nbO2 1562284 1590001 4 4 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 6 0xb2fe4759cf279e33ca14a610bc2ed9912074d5c7382e052182608bc3641e91339a4cf3e148602b46f0d902fb0f985b9f485217feb9bd063f931b4b2674471485fca82f678f6c75309d1dec45217df45) (by decide +kernel)
private theorem eightNarrow_slope4 : EightBand 923 8 7 6 1350000 1590001 4 4 :=
  (((EightBand.of_card card_eightNarrow nk4y).join (EightBand.of_card card_eightNarrow nk4z)).join ((EightBand.of_card card_eightNarrow nk4A).join (EightBand.of_card card_eightNarrow nk4B)))
private abbrev nbt2 := ShortCoverage 923 8 7 69478 26002 26002 26002 7 7 451542 870 270163828864870363356
private theorem nk4C : nbt2 1350000 1429955 5 5 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xe5fe0a10f65ef0252518257470baaf814a1633cebd82860159f12ef1600c15dd2f9c66b18055c80fc577f50f4046ddc62460154df7f1bdfa7d557944fc8d18054c483ca97df59ba0190e56c701515b2f36df5205f42ca80321c053e913d2b7c3a09d2ecb38147014cf9a) (by decide +kernel)
private theorem nk4D : nbt2 1429955 1533657 5 5 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xc7a631e44f1db232f51865d9b6328b8b9545d83007974619742d1cc7e2a46b70a5e86c81865c66934458956545e2b061cc6116e7bfd3562064e8eeea4ab41845ad76b5e986b43451c4cb18c61167cd4dcc615410ff3806f79182590f3b83d83e7ccc598ce93860960ac8) (by decide +kernel)
private theorem nk4E : nbt2 1533657 1558380 5 5 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xc11e3b7c6a09f958f51885f1daf0a58eb523a86c020546217c142c2963a0e1234f347f31885ee4330b78e4da87bc3436e06197b0d5c2de384f2fe6e40f5b1865e9dcb1058dd54ff4021a34861979e0fc56635426cac5c10971865e226b1d58c9a35194ab2a1861976bfe) (by decide +kernel)
private theorem nk4F : nbt2 1558380 1576083 5 5 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xbd66421bd0539298c414860324afa3900e530123e64205217f915be8e3f72792f251e131485fc1b2fe18fa665b90c7829c5217e7c2bf863de36ce72650aa1485f83530198f4f1c9e407a0f85217d9e6c0663ca776f8c042fe1485f4ef70478f0455e1fd8af486217cd94) (by decide +kernel)
private theorem nk4G : nbt2 1576083 1590001 5 5 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 4 0xb9de476160af621fa7148610bc2e9b91c7861bd7dd4c452184055bbfe4483b64f80840a1486093baeff90d22080003fdec521818c0) (by decide +kernel)
private theorem eightNarrow_slope5 : EightBand 923 8 7 6 1350000 1590001 5 5 :=
  (((EightBand.of_card card_eightNarrow nk4C).join (EightBand.of_card card_eightNarrow nk4D)).join ((EightBand.of_card card_eightNarrow nk4E).join ((EightBand.of_card card_eightNarrow nk4F).join (EightBand.of_card card_eightNarrow nk4G))))
private abbrev nba7 := ShortCoverage 923 8 7 69478 26002 26002 26002 7 7 451542 870 270163828864870363356
private theorem nk4H : nba7 1350000 1431798 6 6 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 14 0 8 0x7b87055f7af3b57ae80c02bb1eb038605bfcd36c06f3118056991a0a9c02bf4bbba3d786300abc9c41ad7f60cdcca8bdba06015512b83c6fd3575508b381e8c02a624108fdf883ed6d9d284f1c05473ae176bebd1eeeaa84bd0380a817844497c515405f0668ec7014d4bf) (by decide +kernel)
private theorem nk4I : nba7 1431798 1526512 6 6 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xe4762f000773c3078e1845d2bbfa078b52e3f33301d186117399ee91e298e6a501400461845c4db76c589576e350591f186116e7c7eb86205bcc5540c7bc1825ad793b4986dea6a088b979c60968401fda615c7a97ffd33fd182592bf7fef840af83216a7218609611f9) (by decide +kernel)
private theorem nk4J : nba7 1526512 1552243 6 6 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xceae3917e233313be81865ebdcb4638e1f8e3aa3cbefc6197a930d18e37a74da13947a91865e83635498db2894669ae88461979880d9de34e25c39642c471865e15b76778ce60830792de00619778b6d056326f8fbd01205e1865daffb91d8c2f4d7467845c461175c40) (by decide +kernel)
private theorem nk4K : nba7 1552243 1560513 6 6 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xc8de3c4be781b55a2a1465f3f0327f8efdd8ed2f221486197cc49c9fe3bb52ef483228a1865f24d72c58ed82daa707a5586197c621cb163afd6cc554d6a91865f0a733278eaa0fbb44025f46197bf17cc9e3a3471249a6d621865ee99b3ab8e6f5169cf029086197b5b4) (by decide +kernel)
private theorem nk4L : nba7 1560513 1571449 6 6 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xd30e404f031c9c0fb11465fe9e31058fec3b1f868b66c5197f2dcc4163f1b2dc653a8291465fb31b17d8fa0d49c112ba745197e6b0c5f63dfecf263bfa811465f851f1e58f5df86b701c8985197dbdec7963d14870c5228251465f5e2b2378f27ab13a1781405197d336) (by decide +kernel)
private theorem nk4M : nba7 1571449 1590001 6 6 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 7 0x2d9f91de301e3e11978521842f0b94646188cf063efe714860d272f25913a5dc7e02039c52182894bc9643dfee252d817b14860778afd990b4ae006c2cc7452181330bf6641fb1c1b633009148602a8b4c39045c1214137a2451980213) (by decide +kernel)
private theorem eightNarrow_slope6 : EightBand 923 8 7 6 1350000 1590001 6 6 :=
  (((EightBand.of_card card_eightNarrow nk4H).join ((EightBand.of_card card_eightNarrow nk4I).join (EightBand.of_card card_eightNarrow nk4J))).join ((EightBand.of_card card_eightNarrow nk4K).join ((EightBand.of_card card_eightNarrow nk4L).join (EightBand.of_card card_eightNarrow nk4M))))
private abbrev na8L := ShortCoverage 923 8 7 69478 26002 26002 26002 7 7 451542 870 270163828864870363356
private theorem nk4N : na8L 1350000 1460475 7 7 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 14 0 8 0x874b0ac73cab7b29cf0c02c91f5138e0f539aba1a9cc118058246e49bc11df3b6958bbac300ae49e4a6780d8c68866f5fd060159075907aff50537da33c248bf2abbfb2c6dfa379ac654977d17e54c482668bf3678d4daa7e4037ca95c54fe37d6a916192dcf746f950474) (by decide +kernel)
private theorem nk4O : na8L 1460475 1539858 7 7 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 14 0 8 0x5b031a42756ec65a710c32efe22f896323b736dee9d251845daff9f63c5ee11a25785de4308ba80239958b7ffe0274aee7c61173f3b7f9f15313a8d25ace70c12e38d7020e261eacd324f0e21825bc68a0b3c428e1f0e660cc4304b605e455f86ec649153e30c4609688d9) (by decide +kernel)
private theorem nk4P : na8L 1539858 1554043 7 7 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xe13639c784bea6d3011865ed9eb74b8e5ad80347ba3cc6197b2e2dd2e38f792b17772461865eb8635e78e23403d4c652246197a94ed79e37f828fe7732241865e8f574158ddfba3fd38efe861979e5bd05636c90e5a742d111865e5c3b3658d85c80e6b8e66461978fc1) (by decide +kernel)
private theorem nk4Q : na8L 1554043 1559032 7 7 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xf46e3b802899c4f22d1465f27dfd1b8ed7c3634a726146117c870f46e3b2d65a45978ca1845f19379b18ec6251b1fd04e86197c42ae6c63ad65e83f33fb21865f073f9178eaa560ea18afcc6197bf74e45e3a569808d315181865ef30f84d8e869046f3692286197ba11) (by decide +kernel)
private theorem nk4R : na8L 1559032 1564054 7 7 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xf3c63d7260e4bdc1821465f7657cfb8f43a9c97eb47245197da26f3ee3ccc68b2ec409e1465f5c67d018f1e59c5aa68e485197d40bf4063c47ba899b45241465f466bd078f0152b7f21d6a45197cf28f41e3bd3a035bce5961465f354fd198eec78ec240f3e85197cb7e) (by decide +kernel)
private theorem nk4S : na8L 1564054 1574117 7 7 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 8 0xf2ce4135d7b98a5286146601393cc39023dd37c40c2c85197fe1bf30e400ad27096002a1465fe2bbcd78fe1609b3cb59085197f340f35e3f117e2103863a1465fb9b7ce58fa31bbb098a4e85197e999f3963e29055b3962d11465f953fcf18f714ceb75433b45197e104) (by decide +kernel)
private theorem nk4T : na8L 1574117 1590001 7 7 :=
  shortAgreeF (xs:=ticketRows 69470 870 59 13 0 6 0x12e47b73f2c441f96148610bc38bb9180956194a0b34519835c2db164526e46e9cc6ea14660b06bc9d90d68593707109851981aeff2764292f665dc2df9146604d3bcb39076ecf4fffe33451980bac) (by decide +kernel)
private theorem eightNarrow_slope7 : EightBand 923 8 7 6 1350000 1590001 7 7 :=
  (((EightBand.of_card card_eightNarrow nk4N).join ((EightBand.of_card card_eightNarrow nk4O).join (EightBand.of_card card_eightNarrow nk4P))).join (((EightBand.of_card card_eightNarrow nk4Q).join (EightBand.of_card card_eightNarrow nk4R)).join ((EightBand.of_card card_eightNarrow nk4S).join (EightBand.of_card card_eightNarrow nk4T))))
private theorem eightNarrow : EightBand 923 8 7 6 1350000 1590001 0 7 :=
  (((eightNarrow_slope0.stack eightNarrow_slope1).stack (eightNarrow_slope2.stack eightNarrow_slope3)).stack ((eightNarrow_slope4.stack eightNarrow_slope5).stack (eightNarrow_slope6.stack eightNarrow_slope7)))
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

theorem Trace.haltEightBand {M Q : ℕ} (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (hM : M≤923) (hm : D.natDegree≤M)
    (hp : EightBand M H.totalDegree (Raw.index H) Q i j 0 (Raw.index H))
    (hw : Banner.width (toE H) ≤ Q)
    (hi : i ≤ altitude (131071+D.natDegree) H)
    (hj : altitude (131071+D.natDegree) H < j) : False := by
  let d := 131071+D.natDegree
  have ⟨hlo,hhi⟩ := slope_range H
  obtain ⟨a,w,l,d₀,c,p,L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ :=
    hp D.natDegree (altitude d H) (topSlope H-H.totalDegree) hM hm
      (altitude_degree d hh.prime.ne_zero) hi hj (Nat.zero_le _) (by omega)
  rw [Nat.add_sub_of_le hlo] at hS hS'
  obtain ⟨r,hr,hs⟩ := p.supply _ (full_width hh hu) hw
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateFull hh.toAtom τ.positive
    (Bevel.index_caps H).1 le_rfl (Bevel.index_caps H).2 le_rfl hS hS'
    (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr
  obtain ⟨table⟩ := g.table
  exact rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
    ρ h₀ hroof p.toBasics (hs n hn) τ.short he
    (fun z hz i j h₁ h₂ => τ.further hh hu hμ hφ hallow hy hz h₁ h₂)

/-- At full width, a surviving monomial has three factors in the last two coordinates. -/
private theorem pair_of_widthSeven (hu : Raw.index H=7) (hw : Banner.width (toE H)=7) :
    Bevel.topPair H=3 := by
  refine le_antisymm (ncR6 hu.le) ?_
  by_contra! hl
  have hp : Bevel.topPair (toE H) ≤ 2 := by rw [SlopeTrim.base_pair]; omega
  have ht : Banner.width (toE H) ≤ 6 := by
    refine Finset.sup_le fun x hx => ?_
    have hv : Finsupp.weight DoubleCut.tag x ≤ 2 :=
      (Koala73.Loom.highest DoubleCut.tag (toE H) _ hx).trans hp
    rw [DoubleCut.tag_eq] at hv
    change Banner.tail x ≤ 6
    rw [Banner.tail_eq]
    omega
  omega

theorem Trace.haltEight (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hb : H.totalDegree=8) (hu : Raw.index H=7) : False := by
  let d := 131071+D.natDegree
  have hd : d≤131994 := (Nat.add_le_add_left τ.short 131071).trans (by decide)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178286 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le hd τ.fits).le
  have hi : 1048568 ≤ altitude d H := by
    have hp := altitude_degree d hh.prime.ne_zero
    rw [hb] at hp
    exact (Nat.mul_le_mul_right 8 (Nat.le_add_right 131071 D.natDegree)).trans hp
  have hj : altitude d H < 2674291 := by rw [hb,hu] at hL; omega
  have hf : Raw.index H ≤ 12 := by omega
  have hq : Banner.width (toE H) ≤ 7 :=
    (Banner.width_bound (toE H)).trans (hh.full.index.le.trans hu.le)
  rcases lt_or_ge (altitude d H) 1350000 with he|hl
  · refine τ.haltEightBand g hh hf (M:=923) (by decide) τ.short ?_ hq hi he
    rw [hb,hu]
    exact eightLeft
  rcases lt_or_ge (altitude d H) 1590001 with hr|he
  · by_cases hm : D.natDegree≤590
    · refine τ.haltEightBand g hh hf (M:=590) (by decide) hm ?_ hq hl hr
      rw [hb,hu]
      exact eightShort
    by_cases hw : Banner.width (toE H) ≤ 6
    · refine τ.haltEightBand g hh hf (M:=923) (by decide) τ.short ?_ hw hl hr
      rw [hb,hu]
      exact eightNarrow
    have hwidth : Banner.width (toE H) = 7 := by omega
    let v := topSlope H-H.totalDegree
    have hs : topSlope H=H.totalDegree+v := (Nat.add_sub_of_le (slope_range H).1).symm
    have hv : v≤7 := by have := (slope_range H).2; omega
    have hhigh : 590<D.natDegree := by omega
    by_cases ht : Clipped.endWeight H≤1
    · exact τ.routeEightLinear g hh hhigh hb hu ht hwidth hs hv hl hr
    have he : Clipped.endWeight H≤2 := by
      refine Finset.sup_le fun x hx => ?_
      have hx' : Contact.ord x ≤ Raw.index H :=
        Finset.le_sup (f:=Finsupp.weight Fin.val) hx
      rw [Clipped.tag_eq]
      rw [ord_eq] at hx'
      omega
    exact τ.routeEightSeven g hh hhigh hb hu (by omega) (pair_of_widthSeven hu hwidth) hs hv hl hr
  refine τ.haltEightBand g hh hf (M:=923) (by decide) τ.short ?_ hq he hj
  rw [hb,hu]
  exact eightRight

end Aster71.Swell
end
end
end
section
section
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
/- Use the same upper height U in both the fee curve and the interpolation
trapezoid. This reduces the charge for a trace shorter than 923. -/
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}
variable {U : ℕ} [NeZero U]

variable {θ x y z x' y' z' R R' : ℚ}
def localCutTestSpec19 (U c m n t x y z r : ℕ) :=
  decide (U*(m+n*x)*(y*z)+t*(x*r)<c*(x*r)*(y*z))
section
local infixl:65 (priority:=high) "+" => Nat.add
local infixl:65 (priority:=high) "-" => Nat.sub
local infixl:70 (priority:=high) "*" => Nat.mul
def localCutTest (U c m n t x y z r : ℕ) :=
  Nat.blt (U*(m+n*x)*(y*z)+t*(x*r)) (c*(x*r)*(y*z))
end
private theorem localCutTest_eq19 : localCutTest = localCutTestSpec19 := by
 funext U c m n t x y z r
 apply Bool.eq_iff_iff.mpr
 simp only [localCutTest,localCutTestSpec19,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq,decide_eq_true_eq]
 rfl

theorem local_cut_sound (hi : 0 < i) (hj : 0<j) (hk : 0<k) (hr : 0<r)
    (h : localCutTest U c m n t i j k r=true) : Cut c m n t i j k ((r:ℚ)/U) := by
  have hU : 0 < U := Nat.pos_of_ne_zero (NeZero.ne U)
  have hUQ : 0 < (U:ℚ) := Nat.cast_pos.mpr hU
  simp only [localCutTest_eq19,localCutTestSpec19,decide_eq_true_eq] at h
  have he : U*((m:ℚ)+n*i)*(j*k)+(t:ℚ)*(i*r)<(c:ℚ)*(i*r)*(j*k) := by exact_mod_cast h
  have h₁ : (0:ℚ) < i := by exact_mod_cast hi
  have h₂ : (0:ℚ)<j := by exact_mod_cast hj
  have h₃ : (0:ℚ)<k := by exact_mod_cast hk
  have h₄ : (0:ℚ)<r := by exact_mod_cast hr
  unfold Cut
  field_simp
  linarith only [he]

structure LocalOffer (U b u a w l e : ℕ) (k y : ℚ) : Prop where
  step : 0≤k
  above : U*k<y
  cap : y≤U*l
  gain : Cut (cash b u) (U*(both b u a w l+drift b u l)) (drift b u l)
    (U*both b u a w l*47215) y (y-U*k) y (y/U)
  bend : Cut (cash b u) (U*(both b u a w l+drift b u l)) (drift b u l)
    (U*both b u a w l*hazard u) y (y-U*k) e (y/U)

theorem LocalOffer.interpolate (h : 0≤θ) (h' : θ≤1) (he : 0<e)
    (h₀ : LocalOffer U b u a w l e x y) (h₁ : LocalOffer U b u a w l e x' y') :
    LocalOffer U b u a w l e (blend θ x x') (blend θ y y') := by
  have hU : 0 < U := Nat.pos_of_ne_zero (NeZero.ne U)
  have hUQ : 0 < (U:ℚ) := Nat.cast_pos.mpr hU
  have hx := h₀.step
  have hx' := h₁.step
  have hy := h₀.above
  have hy' := h₁.above
  have hp : 0<y := lt_of_le_of_lt (by positivity) hy
  have hp' : 0<y' := by exact lt_of_le_of_lt (by positivity) hy'
  have ht : 0<x+1 := by linarith only [hx]
  have ht' : 0<x'+1 := by linarith only [hx']
  have hz : (0:ℚ)<e := by exact_mod_cast he
  have hY : blend θ (y/U) (y'/U)=blend θ y y'/U := by unfold blend;ring
  have hD : blend θ (y-U*x) (y'-U*x') = blend θ y y'-U*blend θ x x' := by unfold blend;ring
  constructor
  · exact (blend.self θ 0).symm.le.trans (blend.mono h h' hx hx')
  · have hd := blend.pos h h' (sub_pos.mpr hy) (sub_pos.mpr hy')
    rw [hD] at hd
    exact sub_pos.mp hd
  · exact (blend.mono h h' h₀.cap h₁.cap).trans_eq (blend.self ..)
  · have hr := Cut.interpolate h h' hp hp' (sub_pos.mpr hy) (sub_pos.mpr hy') hp hp' (by positivity) (by positivity) h₀.gain h₁.gain
    rwa [hY,hD] at hr
  · have hr := Cut.interpolate h h' hp hp' (sub_pos.mpr hy) (sub_pos.mpr hy') hz hz (by positivity) (by positivity) h₀.bend h₁.bend
    rwa [hY,hD,blend.self] at hr

def localNodeTestSpec19 (U b u a w l e k y : ℕ) :=
  let m := both b u a w l
  let n := drift b u l
  decide (U*k<y ∧ y≤U*l) &&
    localCutTest U (cash b u) (U*(m+n)) n (U*m*47215) y (y-U*k) y y &&
    localCutTest U (cash b u) (U*(m+n)) n (U*m*hazard u) y (y-U*k) e y
section
local infixl:65 (priority:=high) "+" => Nat.add
local infixl:65 (priority:=high) "-" => Nat.sub
local infixl:70 (priority:=high) "*" => Nat.mul
def localNodeTest (U b u a w l e k y : ℕ) :=
  let m := both b u a w l
  let n := drift b u l
  (Nat.blt (U*k) (y) && Nat.ble (y) (U*l)) &&
    localCutTest U (cash b u) (U*(m+n)) n (U*m*47215) y (y-U*k) y y &&
    localCutTest U (cash b u) (U*(m+n)) n (U*m*hazard u) y (y-U*k) e y
end
private theorem localNodeTest_eq19 : localNodeTest = localNodeTestSpec19 := by
 funext U b u a w l e k y
 apply Bool.eq_iff_iff.mpr
 simp only [localNodeTest,localNodeTestSpec19,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq,decide_eq_true_eq]
 rfl

theorem local_node_sound (he : 0<e) (h : localNodeTest U b u a w l e k j=true) :
    LocalOffer U b u a w l e k j := by
  simp only [localNodeTest_eq19,localNodeTestSpec19,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha,hb⟩,h₀⟩,h₁⟩ := h
  have hp := Nat.sub_pos_of_lt ha
  have hx := local_cut_sound ((Nat.zero_le _).trans_lt ha) hp ((Nat.zero_le _).trans_lt ha) ((Nat.zero_le _).trans_lt ha) h₀
  have hy := local_cut_sound ((Nat.zero_le _).trans_lt ha) hp he ((Nat.zero_le _).trans_lt ha) h₁
  rw [Nat.cast_sub ha.le,Nat.cast_mul] at hx hy
  exact ⟨Nat.cast_nonneg _,by exact_mod_cast ha,by exact_mod_cast hb,hx,hy⟩

theorem local_slash (hp : 0<y) (he : 0<e)
    (hc : Cut c (U*(m+n)) n (U*m*47215) y (y-U*k) y (y/U))
    (hd : Cut c (U*(m+n)) n (U*m*t) y (y-U*k) e (y/U)) :
    Slash c m n k ((U:ℚ)/max 47215 ((t:ℚ)*y/e)) (y/U) := by
  have hU : 0 < U := Nat.pos_of_ne_zero (NeZero.ne U)
  have hUQ : 0 < (U:ℚ) := Nat.cast_pos.mpr hU
  unfold Cut at hc hd
  have hpay : (((U*(m+n):ℕ):ℚ))/(y*(y/U))=((m:ℚ)+n)/((y/U)*(y/U)) := by
    push_cast
    field_simp <;> ring
  rw [hpay] at hc hd
  unfold Slash
  have he' : (0:ℚ)<e := by exact_mod_cast he
  have hR : y/U-k=(y-U*k)/U := by field_simp
  rw [hR,max_def]
  split
  · rename_i h
    have hq : 0<(t:ℚ)*y/e := lt_of_lt_of_le (by norm_num) h
    have hq' : (t:ℚ)≠0 := by
      intro h'
      rw [h',zero_mul,zero_div] at hq
      exact hq.false
    refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hd
    by_cases hz : y-U*k=0
    · simp [hz]
    · push_cast
      field_simp
  · refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hc
    by_cases hz : y-U*k=0
    · simp [hz]
    · push_cast
      field_simp

theorem LocalOffer.slope (he : 0<e) (h : LocalOffer U b u a w l e k y) :
    ∃ κ μ τ : ℚ,47215≤κ ∧ 0<μ ∧ k<τ ∧ τ≤l ∧ U=κ*μ ∧
      κ*(μ*τ)=y ∧ hazard u*(μ*τ)≤e ∧
      Slash (cash b u) (both b u a w l) (drift b u l) k μ τ := by
  have hU : 0 < U := Nat.pos_of_ne_zero (NeZero.ne U)
  have hUQ : 0 < (U:ℚ) := Nat.cast_pos.mpr hU
  have h₀ := h.above
  have h₁ := h.cap
  have hy : 0<y := lt_of_le_of_lt (by positivity) h₀
  let κ : ℚ := max 47215 ((hazard u:ℚ)*y/e)
  have hk : 47215≤κ := le_max_left ..
  have hk' : 0<κ := lt_of_lt_of_le (by norm_num) hk
  refine ⟨κ,U/κ,y/U,hk,by positivity,by rw [lt_div_iff₀ (by positivity)]; simpa only [mul_comm] using h₀,by rw [div_le_iff₀ (by positivity)]; simpa only [mul_comm] using h₁,
    ?_,?_,?_,local_slash hy he h.gain h.bend⟩
  · field_simp
  · field_simp
  · have he' : (0:ℚ)<e := by exact_mod_cast he
    have hz : (hazard u:ℚ)*y≤κ*e := (div_le_iff₀ he').mp (le_max_right ..)
    field_simp
    linarith only [hz]

def LocalSuitable (U b u a w l e q t r : ℕ) := ∃ (k:ℕ) (y:ℚ),
  q*t<6*radius u*(k+1) ∧ y<r+1 ∧ LocalOffer U b u a w l e k y

def LocalTurn (U c m n t : ℕ) (x y z r : ℚ) :=
  ((m:ℚ)+n)/(r*r)+n/r+(20*U*t/((38*y+78*U*x)*z)+(U/2:ℚ)*t/(y*z))<c

theorem LocalTurn.interpolate (h : 0≤θ) (h' : θ≤1)
    (hx : 0<x) (hx' : 0<x') (hy : 0<y) (hy' : 0<y') (hz : 0<z) (hz' : 0<z')
    (hR : 0<R) (hR' : 0<R')
    (h₀ : LocalTurn U c m n t x y z R) (h₁ : LocalTurn U c m n t x' y' z' R') :
    LocalTurn U c m n t (blend θ x x') (blend θ y y') (blend θ z z') (blend θ R R') := by
  have hT : blend θ (38*y+78*U*x) (38*y'+78*U*x') =
      38*blend θ y y'+78*U*blend θ x x' := by unfold blend;ring
  have hm := fraction h h' hR hR' hR hR' (show 0≤(m:ℚ)+n by positivity)
  have hn := fraction h h' hR hR' zero_lt_one zero_lt_one (Nat.cast_nonneg n)
  rw [blend.self,mul_one,mul_one,mul_one] at hn
  have ht := fraction h h' (show 0<38*y+78*U*x by positivity)
    (show 0<38*y'+78*U*x' by positivity) hz hz' (show (0:ℚ)≤20*U*t by positivity)
  have hu := fraction h h' hy hy' hz hz' (show (0:ℚ)≤(U/2:ℚ)*t by positivity)
  have hs := add_le_add (add_le_add hm hn) (add_le_add ht hu)
  rw [hT,blend.add,blend.add,blend.add] at hs
  exact hs.trans_lt (blend.lt h h' h₀ h₁)

theorem local_turn_sound (hi : 0 < i) (he : 0<e) (hj : U*i<j)
    (h : localCutTest U c (U*(m+n)) n (39*U*t*j) j (j-U*i) ((38*j+40*U*i)*e) j=true) :
    LocalTurn U c m n t i (j-U*i) e (j/U) := by
  have hU : 0 < U := Nat.pos_of_ne_zero (NeZero.ne U)
  have hUQ : 0 < (U:ℚ) := Nat.cast_pos.mpr hU
  have hs := local_cut_sound ((Nat.zero_le _).trans_lt hj) (Nat.sub_pos_of_lt hj)
    (show 0<(38*j+40*U*i)*e by positivity) ((Nat.zero_le _).trans_lt hj) h
  have ha : (0:ℚ) < i := by exact_mod_cast hi
  have hb : (0:ℚ)<e := by exact_mod_cast he
  have hc : (U:ℚ)*i<j := by exact_mod_cast hj
  have hd := sub_pos.mpr hc
  unfold Cut at hs
  rw [Nat.cast_sub hj.le] at hs
  push_cast at hs
  unfold LocalTurn
  have hsize : 0 < (38:ℚ)*j+40*U*i := by positivity
  rw [show ((U:ℚ)*(m+n))/(j*(j/U))=((m:ℚ)+n)/((j/U)*(j/U)) by field_simp <;> ring] at hs
  refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hs
  rw [show (38:ℚ)*(j-U*i)+78*U*i=38*j+40*U*i by ring]
  field_simp
  <;> ring

structure LocalOfferF (U b u a w l e : ℕ) (k y : ℚ) : Prop where
  step : 0<k
  above : U*k<y
  cap : y≤U*l
  gain : Cut (cash b u) (U*(both b u a w l+drift b u l)) (drift b u l)
    (39*U*both b u a w l*47215) y (y-U*k) (38*y+40*U*k) (y/U)
  bend : LocalTurn U (cash b u) (both b u a w l) (drift b u l)
    (both b u a w l*hazard u) k (y-U*k) e (y/U)

theorem LocalOfferF.interpolate (h : 0≤θ) (h' : θ≤1) (he : 0<e)
    (h₀ : LocalOfferF U b u a w l e x y) (h₁ : LocalOfferF U b u a w l e x' y') :
    LocalOfferF U b u a w l e (blend θ x x') (blend θ y y') := by
  have hU : 0 < U := Nat.pos_of_ne_zero (NeZero.ne U)
  have hUQ : 0 < (U:ℚ) := Nat.cast_pos.mpr hU
  have hx := h₀.step
  have hx' := h₁.step
  have hy := h₀.above
  have hy' := h₁.above
  have hp : 0<y := lt_of_le_of_lt (by positivity) hy
  have hp' : 0<y' := by exact lt_of_le_of_lt (by positivity) hy'
  have ht : 0<x+1 := by linarith only [hx]
  have ht' : 0<x'+1 := by linarith only [hx']
  have hz : (0:ℚ)<e := by exact_mod_cast he
  have hY : blend θ (y/U) (y'/U)=blend θ y y'/U := by unfold blend;ring
  have hD : blend θ (y-U*x) (y'-U*x') = blend θ y y'-U*blend θ x x' := by unfold blend;ring
  constructor
  · exact blend.pos h h' hx hx'
  · have hd := blend.pos h h' (sub_pos.mpr hy) (sub_pos.mpr hy')
    rw [hD] at hd
    exact sub_pos.mp hd
  · exact (blend.mono h h' h₀.cap h₁.cap).trans_eq (blend.self ..)
  · have hZ : blend θ (38*y+40*U*x) (38*y'+40*U*x')=
        38*blend θ y y'+40*U*blend θ x x' := by unfold blend;ring
    have hr := Cut.interpolate h h' hp hp' (sub_pos.mpr hy) (sub_pos.mpr hy')
      (show 0<38*y+40*U*x by positivity) (show 0<38*y'+40*U*x' by positivity) (by positivity) (by positivity) h₀.gain h₁.gain
    rwa [hZ,hY,hD] at hr
  · have hr := LocalTurn.interpolate h h' hx hx' (sub_pos.mpr hy) (sub_pos.mpr hy') hz hz (by positivity) (by positivity) h₀.bend h₁.bend
    rwa [hY,hD,blend.self] at hr

def localNodeTestFSpec19 (U b u a w l e k y : ℕ) :=
  let m := both b u a w l
  let n := drift b u l
  decide (0<k ∧ U*k<y ∧ y≤U*l) &&
    localCutTest U (cash b u) (U*(m+n)) n (39*U*m*47215) y (y-U*k) (38*y+40*U*k) y &&
    localCutTest U (cash b u) (U*(m+n)) n (39*U*(m*hazard u)*y) y (y-U*k) ((38*y+40*U*k)*e) y
section
local infixl:65 (priority:=high) "+" => Nat.add
local infixl:65 (priority:=high) "-" => Nat.sub
local infixl:70 (priority:=high) "*" => Nat.mul
def localNodeTestF (U b u a w l e k y : ℕ) :=
  let m := both b u a w l
  let n := drift b u l
  (Nat.blt (0) (k) && (Nat.blt (U*k) (y) && Nat.ble (y) (U*l))) &&
    localCutTest U (cash b u) (U*(m+n)) n (39*U*m*47215) y (y-U*k) (38*y+40*U*k) y &&
    localCutTest U (cash b u) (U*(m+n)) n (39*U*(m*hazard u)*y) y (y-U*k) ((38*y+40*U*k)*e) y
end
private theorem localNodeTestF_eq19 : localNodeTestF = localNodeTestFSpec19 := by
 funext U b u a w l e k y
 apply Bool.eq_iff_iff.mpr
 simp only [localNodeTestF,localNodeTestFSpec19,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq,decide_eq_true_eq]
 rfl

theorem local_node_soundF (he : 0<e) (h : localNodeTestF U b u a w l e k j=true) :
    LocalOfferF U b u a w l e k j := by
  have hU : 0 < U := Nat.pos_of_ne_zero (NeZero.ne U)
  have hUQ : 0 < (U:ℚ) := Nat.cast_pos.mpr hU
  simp only [localNodeTestF_eq19,localNodeTestFSpec19,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hk,ha,hb⟩,h₀⟩,h₁⟩ := h
  have hx := local_cut_sound ((Nat.zero_le _).trans_lt ha) (Nat.sub_pos_of_lt ha)
    (show 0<38*j+40*U*k by positivity) ((Nat.zero_le _).trans_lt ha) h₀
  rw [Nat.cast_sub ha.le] at hx
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at hx
  exact ⟨by exact_mod_cast hk,by exact_mod_cast ha,by exact_mod_cast hb,hx,local_turn_sound hk he ha h₁⟩

theorem local_slashF (hu : U≤923) (hk : (0:ℚ)<k) (hp : U*k<y) (he : 0<e)
    (hc : Cut c (U*(m+n)) n (39*U*m*47215) y (y-U*k) (38*y+40*U*k) (y/U))
    (hd : LocalTurn U c m n (m*t) (k:ℚ) (y-U*k) e (y/U)) :
    SlashF c m n k ((U:ℚ)/max 47215 ((t:ℚ)*y/e)) (y/U) := by
  have hU : 0 < U := Nat.pos_of_ne_zero (NeZero.ne U)
  have hUQ : 0 < (U:ℚ) := Nat.cast_pos.mpr hU
  unfold Cut at hc
  have hpay : (((U*(m+n):ℕ):ℚ))/(y*(y/U))=((m:ℚ)+n)/((y/U)*(y/U)) := by
    push_cast
    field_simp <;> ring
  rw [hpay] at hc
  unfold LocalTurn at hd
  unfold SlashF
  have hh : 0<y := lt_of_le_of_lt (by positivity) hp
  have hf := sub_pos.mpr hp
  have he' : (0:ℚ)<e := by exact_mod_cast he
  have hR : y/U-k=(y-U*k)/U := by field_simp
  have hsmall : (U:ℚ)/max 47215 ((t:ℚ)*y/e) ≤ 1/46 := by
    have hm : (47215:ℚ) ≤ max 47215 ((t:ℚ)*y/e) := le_max_left ..
    rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hm)]
    linarith only [hm,show (U:ℚ) ≤ 923 by exact_mod_cast hu]
  rw [show (38:ℚ)*(y-U*k)+78*U*k=38*y+40*U*k by ring] at hd
  rw [Gauge.shiftWidth,ite_eq_left hsmall,Gauge.discreteWidth,hR,max_def]
  split
  · rename_i h
    have hq : 0<(t:ℚ)*y/e := lt_of_lt_of_le (by norm_num) h
    have hq' : (t:ℚ)≠0 := by
      intro h'
      rw [h',zero_mul,zero_div] at hq
      exact hq.false
    refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hd
    push_cast
    field_simp
    <;> ring
  · refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hc
    push_cast
    field_simp
    <;> ring

theorem LocalOfferF.slope (hu : U≤923) (he : 0<e) (h : LocalOfferF U b u a w l e k y) :
    ∃ κ μ τ : ℚ,47215≤κ ∧ 0<μ ∧ k<τ ∧ τ≤l ∧ U=κ*μ ∧
      κ*(μ*τ)=y ∧ hazard u*(μ*τ)≤e ∧
      SlashF (cash b u) (both b u a w l) (drift b u l) k μ τ := by
  have hU : 0 < U := Nat.pos_of_ne_zero (NeZero.ne U)
  have hUQ : 0 < (U:ℚ) := Nat.cast_pos.mpr hU
  have h₀ := h.above
  have h₁ := h.cap
  have hy : 0<y := lt_of_le_of_lt (by positivity) h₀
  let κ : ℚ := max 47215 ((hazard u:ℚ)*y/e)
  have hk : 47215≤κ := le_max_left ..
  have hk' : 0<κ := lt_of_lt_of_le (by norm_num) hk
  refine ⟨κ,U/κ,y/U,hk,by positivity,by rw [lt_div_iff₀ (by positivity)]; simpa only [mul_comm] using h₀,by rw [div_le_iff₀ (by positivity)]; simpa only [mul_comm] using h₁,
    ?_,?_,?_,local_slashF hu h.step h.above he h.gain h.bend⟩
  · field_simp
  · field_simp
  · have he' : (0:ℚ)<e := by exact_mod_cast he
    have hz : (hazard u:ℚ)*y≤κ*e := (div_le_iff₀ he').mp (le_max_right ..)
    field_simp
    linarith only [hz]

def LocalSuitableF (U b u a w l e q t r : ℕ) := ∃ (k:ℕ) (y:ℚ),
  q*t<6*radius u*(k+1) ∧ y<r+1 ∧ LocalOfferF U b u a w l e k y

section
variable {x y : ℕ} {xs : List Node}
theorem LocalOffer.segment (he : 0<e) (hi : i<j) (hx : x≤y) (hk : k≤j)
    (h₀ : LocalOffer U b u a w l e i x) (h₁ : LocalOffer U b u a w l e j y) :
    ∃ (s:ℕ) (z:ℚ),k≤s ∧ z<((x+(k-i)*(y-x)/(j-i):ℕ):ℚ)+1 ∧
      LocalOffer U b u a w l e s z := by
  by_cases h : k≤ i
  · refine ⟨i,x,h,?_,h₀⟩
    rw [Nat.sub_eq_zero_of_le h,zero_mul,Nat.zero_div,Nat.add_zero]
    linarith
  have hp : 0<j-i := Nat.sub_pos_of_lt hi
  let θ : ℚ := (k-i:ℕ)/(j-i:ℕ)
  have hD : (0:ℚ)<(j-i:ℕ) := by exact_mod_cast hp
  have ht : 0≤θ := by unfold θ;positivity
  have ht' : θ≤1 := by
    rw [show θ=((k-i:ℕ):ℚ)/(j-i:ℕ) from rfl,div_le_iff₀ hD,one_mul]
    exact_mod_cast (Nat.sub_le_sub_right hk i)
  have hI : blend θ i j = k := by
    have hd : (0:ℚ)<(j:ℚ)-i := sub_pos.mpr (by exact_mod_cast hi)
    unfold blend θ
    rw [Nat.cast_sub (by omega : i≤k),Nat.cast_sub hi.le]
    field_simp
    ring
  have hY : blend θ x y = (x:ℚ)+((k-i)*(y-x):ℕ)/(j-i:ℕ) := by
    unfold blend θ
    rw [Nat.cast_mul,Nat.cast_sub hx]
    ring
  refine ⟨k,blend θ x y,le_rfl,?_,hI ▸ LocalOffer.interpolate ht ht' he h₀ h₁⟩
  rw [hY,Nat.cast_add,add_assoc]
  exact add_lt_add_right (rounded _ _ hp) _

theorem LocalOfferF.segment (he : 0<e) (hi : i<j) (hx : x≤y) (hk : k≤j)
    (h₀ : LocalOfferF U b u a w l e i x) (h₁ : LocalOfferF U b u a w l e j y) :
    ∃ (s:ℕ) (z:ℚ),k≤s ∧ z<((x+(k-i)*(y-x)/(j-i):ℕ):ℚ)+1 ∧
      LocalOfferF U b u a w l e s z := by
  by_cases h : k≤ i
  · refine ⟨i,x,h,?_,h₀⟩
    rw [Nat.sub_eq_zero_of_le h,zero_mul,Nat.zero_div,Nat.add_zero]
    linarith
  have hp : 0<j-i := Nat.sub_pos_of_lt hi
  let θ : ℚ := (k-i:ℕ)/(j-i:ℕ)
  have hD : (0:ℚ)<(j-i:ℕ) := by exact_mod_cast hp
  have ht : 0≤θ := by unfold θ;positivity
  have ht' : θ≤1 := by
    rw [show θ=((k-i:ℕ):ℚ)/(j-i:ℕ) from rfl,div_le_iff₀ hD,one_mul]
    exact_mod_cast (Nat.sub_le_sub_right hk i)
  have hI : blend θ i j = k := by
    have hd : (0:ℚ)<(j:ℚ)-i := sub_pos.mpr (by exact_mod_cast hi)
    unfold blend θ
    rw [Nat.cast_sub (by omega : i≤k),Nat.cast_sub hi.le]
    field_simp
    ring
  have hY : blend θ x y = (x:ℚ)+((k-i)*(y-x):ℕ)/(j-i:ℕ) := by
    unfold blend θ
    rw [Nat.cast_mul,Nat.cast_sub hx]
    ring
  refine ⟨k,blend θ x y,le_rfl,?_,hI ▸ LocalOfferF.interpolate ht ht' he h₀ h₁⟩
  rw [hY,Nat.cast_add,add_assoc]
  exact add_lt_add_right (rounded _ _ hp) _

def localPairTest (U b u a w l e i x j y : ℕ) :=
  (localNodeTest U b u a w l e i x && localNodeTest U b u a w l e j y) ||
  (localNodeTestF U b u a w l e i x && localNodeTestF U b u a w l e j y)

def localChainMix (U b u a w l e i x : ℕ) : List Node → Bool
  | [] => decide (u*w/(6*radius u)≤ i) &&
      (localNodeTest U b u a w l e i x || localNodeTestF U b u a w l e i x)
  | ⟨j,y⟩ :: xs => decide (i<j ∧ x≤y) && localPairTest U b u a w l e i x j y &&
      localChainMix U b u a w l e j y xs

theorem local_march_mix (he : 0<e) (hk : k≤u*w/(6*radius u))
    (h : localChainMix U b u a w l e i x xs=true) :
    ∃ (s:ℕ) (z:ℚ), k≤s ∧ z<(march k i x xs:ℚ)+1 ∧
      (LocalOffer U b u a w l e s z ∨ LocalOfferF U b u a w l e s z) := by
  induction xs generalizing i x with
  | nil =>
    rw [localChainMix,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
    refine ⟨i,x,hk.trans h.1,by rw [march];linarith,?_⟩
    exact h.2.imp (local_node_sound he) (local_node_soundF he)
  | cons p xs ih =>
    rcases p with ⟨j,y⟩
    rw [localChainMix,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨hi,hx⟩,hj⟩,hh⟩ := h
    rw [march]
    split
    next hkj =>
      rw [localPairTest,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true] at hj
      rcases hj with h₀|h₁
      · obtain ⟨s,z,hk,hz,ho⟩ := LocalOffer.segment he hi hx hkj (local_node_sound he h₀.1) (local_node_sound he h₀.2)
        exact ⟨s,z,hk,hz,Or.inl ho⟩
      obtain ⟨s,z,hk,hz,ho⟩ := LocalOfferF.segment he hi hx hkj (local_node_soundF he h₁.1) (local_node_soundF he h₁.2)
      exact ⟨s,z,hk,hz,Or.inr ho⟩
    exact ih hh

def LocalMixed (U b u a w l e q t r : ℕ) :=
  LocalSuitable U b u a w l e q t r ∨ LocalSuitableF U b u a w l e q t r

theorem local_bdr_mix (he : 0<e) (hq : q≤u) (ht : t≤w)
    (h : localChainMix U b u a w l e i x xs=true) :
    LocalMixed U b u a w l e q t (bdr u q i x xs t) := by
  obtain ⟨s,z,hs,hz,hh⟩ := local_march_mix he
    (Nat.div_le_div_right (Nat.mul_le_mul hq ht)) h
  have hr : 0<6*radius u := by unfold radius;split <;> decide
  have hx : q*t < 6*radius u*(s+1) := by
    rw [Nat.mul_comm (6*radius u)]
    exact (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_of_le hs)
  exact hh.imp (fun h => ⟨s,z,hx,hz,h⟩) (fun h => ⟨s,z,hx,hz,h⟩)

def localPageMix (U b u a w l e i x : ℕ) (xs : List Node) :=
  decide (floorCash u≤cash b u ∧ b*a<2130706433 ∧ a≤l ∧ l<18000000 ∧
    0<e ∧ w≤a ∧ w-u≤a-b) && localChainMix U b u a w l e i x xs

open Banner
theorem local_page_basic (h : localPageMix U b u a w l e i x xs=true) :
    Basics b u a w l e ∧ localChainMix U b u a w l e i x xs=true := by
  rw [localPageMix,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩ := h
  exact ⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩

structure LocalCard (U b u a w l e c : ℕ) : Prop extends Basics b u a w l e where
  supply : ∀ q,start u≤q → q≤u → ∃ r : ℕ → ℕ,
    (∑ t ∈ range (w+1),increment a w b u q t*r t)≤c ∧
      ∀ t≤w,LocalMixed U b u a w l e q t (r t)

theorem local_card (h : localPageMix U b u a w l e i x xs=true)
    (hs : ∀ q,start u≤q → q≤u → rowSeries (count a w b u q) w u q 0 i x xs ≤ c) :
    LocalCard U b u a w l e c := by
  obtain ⟨ha,hc⟩ := local_page_basic h
  refine ⟨ha,fun q hq hk => ⟨bdr u q i x xs,?_,fun t ht => local_bdr_mix ha.positive hk ht hc⟩⟩
  have hp : 0<q := by unfold start at hq;split at hq <;> omega
  have hv := hs q hq hk
  rw [rowSeries_eq _ hp (Nat.zero_le _),←range_eq_Ico] at hv
  rw [total_eq ha.large ha.residual,total,Contact.loop_eq]
  exact hv

theorem localPlainCard (hp : localPageMix U b u a w l e i x xs=true) (hb : b ≤ a) (hu : u ≤ w)
    (hs : 2 ≤ start u) (hd : u ≤ 3*b)
    (hc : ∀ q, start u ≤ q → q ≤ u → quickCheck a w b u q i x c xs=true) :
    LocalCard U b u a w l e c := by
  have hp' := hp
  simp only [localPageMix,Bool.and_eq_true,decide_eq_true_eq] at hp'
  obtain ⟨⟨_,_,_,_,_,ha,ht⟩,_⟩ := hp'
  refine local_card hp ?_
  intro q hq hk
  refine quickBound ha ht hb hu (by omega) hk ?_ (hc q hq hk)
  rcases (show q%3=0 ∨ q%3=1 ∨ q%3=2 by omega) with h|h|h
  · exact ⟨0,q/3,by omega⟩
  · exact ⟨2,q/3-1,by omega⟩
  exact ⟨1,q/3,by omega⟩

theorem localRapidCard19 (hp : localPageMix U b u a w l e 0 x xs=true) (hb : b ≤ a) (hu : u ≤ w)
    (hs : 2 ≤ start u) (hd : u ≤ 3*b)
    (hc : ∀ q, start u ≤ q → q ≤ u → Prefix71.rapid a w b u q 0 x c xs=true) :
    LocalCard U b u a w l e c := by
  have hp' := hp
  simp only [localPageMix,Bool.and_eq_true,decide_eq_true_eq] at hp'
  obtain ⟨⟨_,_,_,_,_,ha,ht⟩,_⟩ := hp'
  refine local_card hp ?_
  intro q hq hk
  refine nv95 ha ht hb hu (by omega) hk ?_ (hc q hq hk)
  rcases (show q%3=0 ∨ q%3=1 ∨ q%3=2 by omega) with h|h|h
  · exact ⟨0,q/3,by omega⟩
  · exact ⟨2,q/3-1,by omega⟩
  exact ⟨1,q/3,by omega⟩

end
end Aster71.Swell
end
noncomputable section
namespace Aster71.Swell
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T V W A B : Submodule E Φ} {f g h : Polynomial Φ}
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

variable {U : ℕ} [NeZero U]

theorem local_rejectB (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hp : core b u₁) (hr : ShortEq k₀ H)
    (hm : u₁=5→ pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (page : Basics b u₁ a w l e)
    (hs : LocalMixed U b u₁ a w l e (Banner.width H) n r)
    (hd : d≤U) (hlim : U≤923) (he : e≤m)
    (ht : ∀z∈clearSet H J I₀,∀ i j : ℕ,47215*j+d*i≤r → hazard u₁*j≤m →
      h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)) :
    False := by
  rcases hs with hs | hs
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    refine (hcost.toll hp page.bound hμ hk).not_gt
      (select hh g hn page.floor hp hr hm hφ hf ρ h₀ hroof page.small page.bound
        hμ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47215:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope hlim page.positive
    have hk₀ : 0<k := by exact_mod_cast ho.step
    refine (hcost.toll hp page.bound hμ hk₀ hk).not_gt
      (selectBF hh g hn page.floor hp hr hm hφ hf ρ h₀ hroof page.small page.bound
        hμ hk₀ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47215:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆

end Aster71.Swell
end
noncomputable section
namespace Aster71.Bevel
open Swell
variable {M b u h : ℕ}
def LocalPlan (M b u : ℕ) :=
  ∃ a w l d c, LocalCard M b u a w l d c ∧
    ShortCoverage M b u a w w w u u l d c (131071*b) ((b+u)*178286+1) 0 u

def LocalAt (M b u h : ℕ) := ∀ L g, (131071+h)*b≤L → L≤(b+u)*178286 → g≤u →
    ∃ a w l d c, LocalCard M b u a w l d c ∧ FundsB b u a w w w u u l d c g L h

theorem LocalPlan.apply (p : LocalPlan M b u) (hm : M≤923) (hh : h≤M) : LocalAt M b u h := by
  obtain ⟨a,w,l,d,c,hc,hp⟩ := p
  intro L g hd hl hg
  exact ⟨a,w,l,d,c,hc,hp h L g hm hh hd
    ((Nat.mul_le_mul_right b (Nat.le_add_right ..)).trans hd)
    (Nat.lt_succ_of_le hl) (Nat.zero_le g) hg⟩

end Aster71.Bevel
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

theorem Trace.haltLocal {U : ℕ} [NeZero U] (hlim : U ≤ 923) (ht : D.natDegree ≤ U) (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (hp : LocalAt U H.totalDegree (Raw.index H) D.natDegree) : False := by
  let d := 131071+D.natDegree
  have hd : d≤131994 := (Nat.add_le_add_left τ.short 131071).trans (by decide)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178286 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le hd τ.fits).le
  have ⟨hlo,hhi⟩ := slope_range H
  obtain ⟨a,w,l,d₀,c,p,L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ :=
    hp (altitude d H) (topSlope H-H.totalDegree)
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
  exact local_rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
    ρ h₀ hroof p.toBasics (hs n hn) ht hlim he
    (fun z hz i j h₁ h₂ => τ.further hh hu hμ hφ hallow hy hz h₁ h₂)

end Aster71.Swell
end
end
section
section
section
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Aster71.Bevel
open Swell
section
private def nr2Z : List Node := unpackNodes 1 0 7 16 64 1 3474740 0x1ea9f8fc5a31ae86a6904879d2338ed42e717d394e01dc7b6b58ca47c956a350d141c6f600ed4bb146327e3bea9c403ca02ea631da356344a34cd2c2f29da71bfb74e212529330d8e490718d79926fd2a106238d2689d18c328730bc6d5778ca14939379a725914e48569c8b11390ac271fec4e3cf69c742538dca271a1c4e31469c5ca138ad527142a4e25529c4495387d0a70e1a4e19249c0335380002700004e00009c0001380002700004e8f209d1ca93a280a6 (unpackNodes 18 12163 8 18 42 3602 4801398 0x30d66dfc219f7b06c2dec14137b032bdec126f7eff1edebf3977afa8adebe0177af555debd72f7eef60debb0537ae88cdeb92ff7ae3ebdfb70f37ad77cdeb49677accc9deb1b077ac354dfae4437ab14ddeaa3637a9f98dea61a37e8a58de9f8af7a70cdde988637915ff67373954c00000029e9100d3f5521a014a4391917334a548c71651 ([]))
private theorem ngv5 : Card 15 5 61000 28822 475452 956 146197436235486920226 := by
  have hp : pageMix 15 5 61000 28822 475452 956 0 3474288 nr2Z=true := by decide +kernel
  refine nac2 hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 5≤q at hq
  interval_cases q <;> decide +kernel
private abbrev pageRange0 := ShortCoverage 590 15 5 61000 28822 28822 28822 5 5 475452 956 146197436235486920226
private theorem nj1b : pageRange0 1966065 3565721 0 0 :=
  shortAgreeF (xs:=ticketRows 60985 956 60 14 0 10 0x4e1a0b0c76a1f07c72803b668985221f76182df83ac918113389735bcde3beebcd027e1741fb0ad0662a9d025f2bd25bc0e02f2dd09968e9be8cd2e06f6f3fc402b3d6a6be9acf7dc41f9b5b4c5228aa3b73059ba905d7bc93d4065a621597b398c583c1a3afc0207b23e09088557cfdc1315f1edf492219fc78f8d7029c70057b5b048e1fd259) (by decide +kernel)
private theorem nj1c : pageRange0 1966065 3502048 1 1 :=
  shortAgreeF (xs:=ticketRows 60985 956 60 14 0 9 0x4b9a04442669cc74ad400b56fdf5019f0a39ed7319808422327a7456c9dd08eb556b4b68831af9e075d59caf4815da0ae9b030ad0ad864a5b93929dfe7d44883daa77a9698da7e9a626ec93bcc4fa7eec777959884206113fe19064a5adfe7d218930d721d5b738c79a36d358aad7ba2400e30dfd8891216c82) (by decide +kernel)
private theorem nj1e : pageRange0 3502048 3565721 1 1 :=
  shortAgreeF (xs:=[⟨64228,956,3565720,588879717754822272,5034⟩]) (by decide +kernel)
private theorem nj1f : pageRange0 1966065 3452978 2 2 :=
  shortAgreeF (xs:=ticketRows 60985 956 59 14 0 9 0x22dfffaf3499472d43014b4b03147d3d82fecf7a4ccd584563a788a4a761e5f3a827e7280c8bbdd5d59ce3762b36a930d1e219632142f93b55f2b0015b9ce05529d0f968df4a62f92c7a925789f4f0e10e9865517c88143ad6518a94d0e5f8dc39ec20d5ae68e43c5191c0c6d179361828b509a548fa112c9) (by decide +kernel)
private theorem nj1g : pageRange0 3452978 3565721 2 2 :=
  shortAgreeF (xs:=[⟨64370,963,3565720,588991086598088454,4415⟩]) (by decide +kernel)
private theorem nj1h : pageRange0 1966065 3386529 3 3 :=
  shortAgreeF (xs:=ticketRows 60985 956 59 14 0 9 0x1c97f87e67f200ea35c11b3aca03d6fc9d57fee70857303f61a0668d37455a28bc055d690bcb7cf193aedfe190f85a2a7d22015b04baca7ae313f10e9cccac5228cd6864ab3d4d52157ba48a0cc4d06eee6e63b6d320fac36351ec90c2a619fc0cfd38fea9816a3ad12a68cc9174fd6e5eb8afa908d2078f9) (by decide +kernel)
private theorem nj1i : pageRange0 3386529 3565721 3 3 :=
  shortAgreeF (xs:=[⟨64370,963,3565720,589044458964805348,3379⟩]) (by decide +kernel)
private theorem nj1j : pageRange0 1966065 3262279 4 4 :=
  shortAgreeF (xs:=ticketRows 60985 956 59 14 0 9 0x137febce6fda339851422b1c7462d2bb076127883c6f10635dd5b268d71ab9e9010cb2d510ab15ea8f8fda937da2df0aa042a54e23da551a488fd26fa59f784da76a3b594f2ca62afa8b63d28c54aa5cae9562064c4460853ac1e08cee3e59ebd8831e2529a4c23910afda60f771bdfb51d5fce088a2005a0) (by decide +kernel)
private theorem nj1k : pageRange0 3262279 3565721 4 4 :=
  shortAgreeF (xs:=ticketRows 60985 956 60 12 0 2 0x85e82cc8f1b4f2cf1100ed9a26226dff6236e5f357e141434a3b3) (by decide +kernel)
private theorem nj1l : pageRange0 1966065 3426180 5 5 :=
  shortAgreeF (xs:=ticketRows 60985 956 59 14 0 9 0x1fccf3c4f229fb2c133447830003d280aa634c88c284362d62c000756a69cc4c8d25b0c2ba3aa4000e20f91fb5ee92c820d5fdbd0001b2a45667a85b25853a96a7d000346756d72e304e18cf4e44fe00064c65cb007f68db184936a042d0c2acec049ad6baa3b5169b3709178ca6ec9a6cbad488a105f8) (by decide +kernel)
private theorem nj1d : pageRange0 3426180 3565721 5 5 :=
  shortAgreeF (xs:=[⟨64370,963,3565720,589070212001343213,0⟩]) (by decide +kernel)
theorem nBx3 : ShortPlan 590 15 5 := ⟨61000,28822,475452,956,146197436235486920226,ngv5,((nj1b.stack ((nj1c.join nj1e).stack (nj1f.join nj1g))).stack ((nj1h.join nj1i).stack ((nj1j.join nj1k).stack (nj1l.join nj1d))))⟩
end
section
private def nr28 : List Node := unpackNodes 1 0 9 18 64 1 5344376 0x8b7f251a6d571568d1768897a54450492ea3e3bb5393777209dc93075c4b286f0bb2fa8edf3fb052d3835dda640ebb0033a0095b6aed246a5d8e4484a2ab3ee18ade2eed6d1ca86b6e25c0e37767d01aec302892580b896b948d7641c01be564b2599b9ebb304bd76250992c4769a548a694a90bd295205552a3deda5000d1000efde951cc792a371c254693f4a8c8689517c592a2cf325454a54a89ea495129ad2c223b2543e904a000ce000e5a92a19e82542e2a4a850f69508b012a02f025400004a8000095000012a0000254acb84a9543c94 (unpackNodes 1 489 10 19 44 13132 9401642 0x7f17ee13f7ea709faf3b83fd85dc27e7efe0ff407709f972784fc23bc1fe0c5e13ede0707f6c0f84fab2bc1fd45ee13e853f09f29b783f909dc27c165e0fdf3ff09ee3bb84f615bc1fac3ae13d164707e73d784f23fdc1f8a6ae13bfce709dc5ff83ecc77c275529e0fa337f09cc5bb83e3c11c238621709756aaee24394494a290962df105d8d9e59be49030965ac1ebbacc405d40000000b1f6976 ([]))
private theorem ngw4 : LocalCard 590 2 6 122000 45029 407796 1686 1102293817519005380724 := by
  have hp : localPageMix 590 2 6 122000 45029 407796 1686 0 5344085 nr28=true := by decide +kernel
  refine localRapidCard19 hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private abbrev pageRange11 := ShortCoverage 590 2 6 122000 45029 45029 45029 6 6 407796 1686 1102293817519005380724
private theorem nj35 : pageRange11 262142 699394 0 6 :=
  shortAgreeF (xs:=ticketRows 121998 1686 62 0 0 5 0xa37ed93d5a515fbd508aac01a2bf8a0aed50d1ed7c8a72efa050c1973cfd953d7c09c7b99d1b97cd4e2071617b08e372996b51c3d0efb771a807d5aa) (by decide +kernel)
private theorem nj36 : pageRange11 699394 845492 0 6 :=
  shortAgreeF (xs:=ticketRows 121998 1686 62 0 0 5 0xab7cb45a830a6041540ce6b3ab0b477c9ecd0a4d540cc792a922e5439c616d15530c40ada763c3cf35ae940d528bc429a55cfa23467da145518b32e5) (by decide +kernel)
private theorem nj38 : pageRange11 845492 951748 0 6 :=
  shortAgreeF (xs:=ticketRows 121998 1686 62 0 0 5 0xb13b3234ba6fcd412c0e85c3b093f43dfa6ad81d2b8e5711af227ffe7b700ad12a8def4dadd65f09f5051c992a0d91e9acc3e3f77c216955298d4416) (by decide +kernel)
private theorem nj39 : pageRange11 951748 1028785 0 6 :=
  shortAgreeF (xs:=ticketRows 121998 1686 62 0 0 4 0xb57856b3f7d492c1048fb2b0b4be8ce688e262d12e0f7ecdb3916d44faf081712d0f2bcab2790939dcfcfbb12c8eddf7) (by decide +kernel)
private theorem nj4a : pageRange11 1028785 1101029 0 6 :=
  shortAgreeF (xs:=ticketRows 121998 1686 62 0 0 5 0xb95e79a05f8f47ed0710cce4b8df5fb677c8c52d0690a921b7ef2e4f5e167591061065afb712cd8736af3be10590276db652a9c3f37b6745050ff0f3) (by decide +kernel)
private theorem nj4b : pageRange11 1101029 1179389 0 6 :=
  shortAgreeF (xs:=ticketRows 121998 1686 62 0 0 5 0xbdaa714d3db529e10991fefcbcf9132a2579c5210991ce08bc2846c194468fcd0891942abb4c9b19fc51d585081156ffba52f5b03301359907911182) (by decide +kernel)
private theorem nj4c : pageRange11 1179389 1217723 0 6 :=
  shortAgreeF (xs:=ticketRows 121998 1686 62 0 0 3 0xbfc1c60172b1596ce29294babf24f5ea0b54185ce292681fbe72ed248fe2f7c90a92367d) (by decide +kernel)
private theorem nj4d : pageRange11 1217723 1277052 0 6 :=
  shortAgreeF (xs:=ticketRows 121998 1686 62 0 0 5 0xc2f5b0393b526b90e5137c7bc28f909a31cde990e4935fbcc1d1834f00757ac0e4132a28c122d62f3da7c934e392f8adc087abc14020c880e392ccc9) (by decide +kernel)
private theorem nj4e : pageRange11 1277052 1342832 0 6 :=
  shortAgreeF (xs:=ticketRows 121998 1686 62 0 0 5 0xc6902361fc57e478e7947d6fc5ed749391ebcc00e714504ec534d6243fba9920e6941cf6c47edeb0cca8e700e613ea7bc3b570efd659442ce593b1fe) (by decide +kernel)
private theorem nj4f : pageRange11 1342832 1378311 0 6 :=
  shortAgreeF (xs:=ticketRows 121998 1686 62 0 0 4 0xc8869c591501dc64e9150806c8647db740aa3400e914febbc7c119aff3c3860ce894d1c9c71f20dd1ad6a620e814a519) (by decide +kernel)
private theorem nj37 : pageRange11 1378311 1426289 0 6 :=
  shortAgreeF (xs:=ticketRows 121998 1686 62 0 0 4 0xcaa082e0e2d65bdc0015c370c9bdb4fefd14499c0015747ec90ba954901775c0001535edc8c049119db835c000151b71) (by decide +kernel)
theorem nBy2 : LocalPlan 590 2 6 := ⟨122000,45029,407796,1686,1102293817519005380724,ngw4,(((nj35.join nj36).join (nj38.join (nj39.join nj4a))).join ((nj4b.join (nj4c.join nj4d)).join (nj4e.join (nj4f.join nj37))))⟩
end
section
private def nr29 : List Node := unpackNodes 1 0 9 18 64 1 4438952 0x177e5de1298c4ab8102e2b8fa2f125074b0934925dac9778b3afaf0470512a389996d7bdb7867a01c08b07a5eaa7abc53bb977007100149f75e28752bc1fba8955ef8dc535855e1e2f0960f08a4b9287af11bd8de06d2524b6d5b2e839b2f097a8b80c8164bbbd557870bf6ee56a4258a89c4b147a49627b9d2c4c6f25494be4b11eea96228392c41d5a547eec4b0f250961ca212a005f8006c944a8ce6e96184052c2d5825854454b09a869511cc92c2041a5839be4b0652c95083912c000025800004b0000095000012c0000258ae574b1548c94 (unpackNodes 1 516 10 20 43 13570 9144780 0x80740e220185f88804d9e22005138780223e2200297887ff0ee21fec5b877fb87e21fe64b887f779e21fcbdb877f2c8e21fc09f887ed4fe21f9ff7877e6e3e21f8cf7887df45e21f62cb877d628e21f43ab887cb23e21f0a33877bda8e21ed70f887aac6e1de8c4388797ece21e2d5b8877aeee1ddb2ff883af90710c347178099591289b83d2d305825e0733a0e11326b258bf3a1782f62c5dc0000000 ([]))
private theorem ngw5 : LocalCard 590 3 6 122000 45237 592948 1709 1098694400440699154183 := by
  have hp : localPageMix 590 3 6 122000 45237 592948 1709 0 4438661 nr29=true := by decide +kernel
  refine localRapidCard19 hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private abbrev pageRange22 := ShortCoverage 590 3 6 122000 45237 45237 45237 6 6 592948 1709 1098694400440699154183
private theorem nj4g : pageRange22 393213 728404 0 6 :=
  shortAgreeF (xs:=ticketRows 121997 1709 62 0 0 3 0xa669f717f3c0a3514a8b1d53a494bae815886451760a966f9e4f19466cfc9a297488e009) (by decide +kernel)
private theorem nj4h : pageRange22 728404 847608 0 6 :=
  shortAgreeF (xs:=ticketRows 121997 1709 62 0 0 3 0xad08ed6952f2b2fd4a0ceef7ac287c9cf0f33a5d4c8cb200a97dd0a7110226f54b8bf739) (by decide +kernel)
private theorem nj4p : pageRange22 847608 933942 0 6 :=
  shortAgreeF (xs:=ticketRows 121997 1709 62 0 0 3 0xb1c0a4c0f0f3be6d240e4035b06fb5510037969d238de2d1aeb064daebe0f511228d664c) (by decide +kernel)
private theorem nj4q : pageRange22 933942 1017620 0 6 :=
  shortAgreeF (xs:=ticketRows 121997 1709 62 0 0 3 0xb668976a9457ba19268f8713b5379a808ab4c261260f340fb3a982e3b89445c9250ec71b) (by decide +kernel)
private theorem nj4r : pageRange22 1017620 1058466 0 6 :=
  shortAgreeF (xs:=ticketRows 121997 1709 62 0 0 2 0xb8a407cea75f8bd4fe1026a1b7684b631f1c22c8fd0fce6d) (by decide +kernel)
private theorem nj4s : pageRange22 1058466 1142804 0 6 :=
  shortAgreeF (xs:=ticketRows 121997 1709 62 0 0 4 0xbd4856790b1a64c501117013bcd733fe8e4522d9009150f2bb5f7273ae3facb8ff90e92fb9e923ec774191d8fe90816c) (by decide +kernel)
private theorem nj4t : pageRange22 1142804 1196266 0 6 :=
  shortAgreeF (xs:=ticketRows 121997 1709 62 0 0 3 0xc044f4cb23c875e9029240e9bfb098b323455dc5029218b2be8082c23d2fed490191c5ae) (by decide +kernel)
private theorem nj4u : pageRange22 1196266 1223998 0 6 :=
  shortAgreeF (xs:=ticketRows 121997 1709 62 0 0 2 0xc1c874a87a6684a8db12ad3dc1067eafaf0b8298da9276c1) (by decide +kernel)
private theorem nj4v : pageRange22 1223998 1285980 0 6 :=
  shortAgreeF (xs:=ticketRows 121997 1709 62 0 0 4 0xc52d6dcd76926ba4dd939f5bc45bdc65f15c56acdd13656dc398b7a0700b29acdc932ef3c29430b27dc0c5d0db92e650) (by decide +kernel)
private theorem nj4w : pageRange22 1285980 1350306 0 6 :=
  shortAgreeF (xs:=ticketRows 121997 1709 62 0 0 4 0xc8bf8c2ddfae8460e0149aa1c7da47aa847e20f4df945be0c6c664d2e922fc38de941025c5fe69d150b62fa4de13d916) (by decide +kernel)
private theorem nj4i : pageRange22 1350306 1379979 0 6 :=
  shortAgreeF (xs:=ticketRows 121997 1709 62 0 0 2 0xca69196cbdbeeadce1150e8ac99e30e8856fb71ce094d760) (by decide +kernel)
private theorem nj4j : pageRange22 1379979 1404819 0 6 :=
  shortAgreeF (xs:=ticketRows 121997 1709 62 0 0 2 0xcbc2131cb3ed9e44bb156f92cb1312960e5c95a8ba953e5e) (by decide +kernel)
private theorem nj4k : pageRange22 1404819 1455741 0 6 :=
  shortAgreeF (xs:=ticketRows 121997 1709 62 0 0 4 0xce8bdb8fba9eb1b0bd16367ccde6788b7fedd76cbc9608accd488eaeca31d0b0bc15dcbbcc728c1a7938c400bb95a0e5) (by decide +kernel)
private theorem nj4l : pageRange22 1455741 1512282 0 6 :=
  shortAgreeF (xs:=ticketRows 121997 1709 62 0 0 5 0xd1ad412178aed8c4bf971359d160a104b12b21a0bf16fe65d0825760fe1f5c54be96c136cfdfd93dd3aa0c28be16946ecf351e9791052290bd966556) (by decide +kernel)
private theorem nj4m : pageRange22 1512282 1547402 0 6 :=
  shortAgreeF (xs:=ticketRows 121997 1709 62 0 0 3 0xd3a39eabc886fb30c1179c89d2fc5449abe07890c0976f1ed25f070db2d2a8dcc01743f0) (by decide +kernel)
private theorem nj4n : pageRange22 1547402 1582848 0 6 :=
  shortAgreeF (xs:=ticketRows 121997 1709 62 0 0 3 0xd55ecf9d20643b78001826ffd4c1e96a392b5ef80017f30fd4415c6cbaed9a90c197c74c) (by decide +kernel)
private theorem nj4o : pageRange22 1582848 1604575 0 6 :=
  shortAgreeF (xs:=[⟨105532,1709,1604574,3861711100101138514,0⟩]) (by decide +kernel)
theorem nBy3 : LocalPlan 590 3 6 := ⟨122000,45237,592948,1709,1098694400440699154183,ngw5,((((nj4g.join nj4h).join (nj4p.join nj4q)).join ((nj4r.join nj4s).join (nj4t.join nj4u))).join (((nj4v.join nj4w).join (nj4i.join nj4j)).join ((nj4k.join nj4l).join (nj4m.join (nj4n.join nj4o)))))⟩
end
section
private def nr3a : List Node := unpackNodes 1 0 9 18 64 1 3730432 0x10b8030f2dbbe15e3774cdc128e8743870185bbcc4752b26824977b4b5deee79bb12aa44a9522a5971595ddb65e702492296b49feef63ba5dabf65bbd691177444212acbd3b8699febb415752b20bac973f18dde6d46bb8f04a497842e5923475dd5224701bc8696860beeefe37dd8c4c84b17d72952e7512a5afaa58af824a9543e952968d2c4f65a5498e54a925a495235fd2c43102547f8c4a8f32a961c7652a356425464334b0b84a951528d2a267fa5445aa4b07a949509a7d2a000025800004a8000095000012c0000254adb14a954e894 (unpackNodes 75 40936 10 19 41 13903 9003129 0xed5499df69cecefb476677d9feb3becdf59df65e7cefb261677d8e273bebfe99d760d2cefafa7e77d76bb3beb7d99df5a07cefabfce77d56f73bea2219d750aecefa6e5677d2a833be8e4d9df4353cef9f8c677ce99f3be65ef9d72f5fcef946c677c85ff3be32659df0fc3cef8280677be2973b64e52bc2836b4b40000000782bce24fb2096939aa254506289a9d32d2c ([]))
private theorem ngw6 : LocalCard 590 4 6 122000 45094 419791 1350 1086909654709564683706 := by
  have hp : localPageMix 590 4 6 122000 45094 419791 1350 0 3730141 nr3a=true := by decide +kernel
  refine localRapidCard19 hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private abbrev pageRange39 := ShortCoverage 590 4 6 122000 45094 45094 45094 6 6 419791 1350 1086909654709564683706
private theorem nj4x : pageRange39 524284 892646 0 6 :=
  shortAgreeF (xs:=ticketRows 121996 1350 62 0 0 4 0xae7bfdcfb9ac4531d28d9ee5ac58c097e81f7a5dfc0d033fa9e9e1859ccf5c11fb0c5809a63c2c27a7e271ca1c0b4a41) (by decide +kernel)
private theorem nj4y : pageRange39 892646 1024135 0 6 :=
  shortAgreeF (xs:=ticketRows 121996 1350 62 0 0 5 0xb5b6a0dd38c90361d60fa086b56b287b4868cf61d60f8bc5b40468f07c4b1221d50f2931b266f14f50168bd1d48eb70db08206a7f88036d1d38e3029) (by decide +kernel)
private theorem nj4I : pageRange39 1024135 1111133 0 6 :=
  shortAgreeF (xs:=ticketRows 121996 1350 62 0 0 5 0xba6d9a50a98bfcc9af90f45cb9c66191e9e39675af10c5aab88c3ed0307bfae9ae906d76b77728c7777851f9ae101fa3b69a853b2692e6c9ad8fe161) (by decide +kernel)
private theorem nj4J : pageRange39 1111133 1194810 0 6 :=
  shortAgreeF (xs:=ticketRows 121996 1350 62 0 0 5 0xbf0bbf46fcb13b89b2123b39bed28811a492497db2122ba8bdca9f77abd2585db191e305bcd6c3e87f62e639b1119f93bbbd29dbd5d25f31b09151c0) (by decide +kernel)
private theorem nj4K : pageRange39 1194810 1236652 0 6 :=
  shortAgreeF (xs:=ticketRows 121996 1350 62 0 0 4 0xc14f76f926416d2d8c12deabc0fc9b9c307c93e98b92c752c0617810d4dd4ea98b129b38bfb7b2b28460e7d18a926b39) (by decide +kernel)
private theorem nj4L : pageRange39 1236652 1314350 0 6 :=
  shortAgreeF (xs:=ticketRows 121996 1350 62 0 0 5 0xc58d7fe8cd8655098e940e2dc4ace8aa8beac9898e13cfebc3ce19f197eae6018d9391a9c2eec3353e0d45b18d135367c2118be4302a7e318c131525) (by decide +kernel)
private theorem nj4M : pageRange39 1314350 1370468 0 6 :=
  shortAgreeF (xs:=ticketRows 121996 1350 62 0 0 5 0xc8a6eb6aa0aaf8719094e963c877bc706099ecd19094dc6ac7c956a74340e0059014ac6bc729555e7e4e01758f948051c66403bc99120f458f1449d7) (by decide +kernel)
private theorem nj4N : pageRange39 1370468 1393386 0 6 :=
  shortAgreeF (xs:=ticketRows 121996 1350 62 0 0 3 0xc9e722c2d39f8f196b1542e9c9bdb9d06bea73756b15373cc9465151135f2029911514da) (by decide +kernel)
private theorem nj4O : pageRange39 1393386 1440208 0 6 :=
  shortAgreeF (xs:=ticketRows 121996 1350 62 0 0 5 0xcc70e66021b304216c95f9cfcc1d128a257cbb756c95e276cb802adbc9c1f9f16c15b65ccaf6ac2f6c45d60d6b958f72ca7eb6868cd6bc196b956db8) (by decide +kernel)
private theorem nj4P : pageRange39 1440208 1504932 0 6 :=
  shortAgreeF (xs:=ticketRows 121996 1350 62 0 0 5 0xcffb9403def5f6996f96f6a3cf54e358624daa396f16c89ecea015c4ee90a9296e96964bcde335f8008910196e1661bdcd290a2f2c2eb9e96d962d6c) (by decide +kernel)
private theorem nj4z : pageRange39 1504932 1545040 0 6 :=
  shortAgreeF (xs:=ticketRows 121996 1350 62 0 0 5 0xd233da72cc8a965d7117934fd20bc47cca8cc56570978845d189e397f68893557097646ed117e9881fe2ff6970174523d093e40f9526eb996f9720b5) (by decide +kernel)
private theorem nj4A : pageRange39 1545040 1560735 0 6 :=
  shortAgreeF (xs:=ticketRows 121996 1350 62 0 0 3 0xd312abc6317983094c17d09ed3017f652da3d4154c17cbecd2a9c32fb29f557d7117b39d) (by decide +kernel)
private theorem nj4B : pageRange39 1560735 1580554 0 6 :=
  shortAgreeF (xs:=ticketRows 121996 1350 62 0 0 3 0xd4236551bae8d5f14d181e09d3da35970aa84f8d4d180988d37c5ab087e4f4254c97eec5) (by decide +kernel)
private theorem nj4C : pageRange39 1580554 1620486 0 6 :=
  shortAgreeF (xs:=ticketRows 121996 1350 62 0 0 5 0xd64e05fe6c45d0294e98ba05d5cb8ef4e87a41654e9895bfd552632cc8091f8d4e1873aad4de669d0ce8cc494d9852d3d47a0f26d54a3c9d4d98369a) (by decide +kernel)
private theorem nj4D : pageRange39 1620486 1672682 0 6 :=
  shortAgreeF (xs:=ticketRows 121996 1350 62 0 0 5 0xd92808b1c1cc5991511985e9d899262bd908ca6d50995e39d805796b8f8a03f1501934fcd76d0747ec6319114f990a69d6d9ba2687327ed14f18e12a) (by decide +kernel)
private theorem nj4E : pageRange39 1672682 1711431 0 6 :=
  shortAgreeF (xs:=ticketRows 121996 1350 62 0 0 5 0xdb4c4b7f7f08f231529a1d46daf766c6b5f1fe91529a05f9da925b0ab85295d95219ea0bda236d4c2aeb49215199cb8dd9abe764192f9ab15199aa42) (by decide +kernel)
private theorem nj4F : pageRange39 1711431 1730469 0 6 :=
  shortAgreeF (xs:=ticketRows 121996 1350 62 0 0 3 0xdc5a59181c0a22d1539a67a4dc07c4c95bb169f1531a50cedbb7bea94e4073f1531a3ae4) (by decide +kernel)
private theorem nj4G : pageRange39 1730469 1748715 0 6 :=
  shortAgreeF (xs:=ticketRows 121996 1350 62 0 0 3 0xdd20434db57c52f0001aaeeadccd8d1152596870001a8c70dcaa7a55b6572bd1539a7d9a) (by decide +kernel)
private theorem nj4H : pageRange39 1748715 1782861 0 6 :=
  shortAgreeF (xs:=[⟨103556,1350,1782860,4006330252233535192,0⟩]) (by decide +kernel)
theorem nBy4 : LocalPlan 590 4 6 := ⟨122000,45094,419791,1350,1086909654709564683706,ngw6,((((nj4x.join nj4y).join (nj4I.join nj4J)).join ((nj4K.join nj4L).join (nj4M.join (nj4N.join nj4O)))).join (((nj4P.join nj4z).join (nj4A.join (nj4B.join nj4C))).join ((nj4D.join nj4E).join (nj4F.join (nj4G.join nj4H)))))⟩
end
section
private def nr3b : List Node := unpackNodes 1 0 9 18 64 1 5649119 0x8c3ea5da44072569857c88ad65e44cb932a190bdd33a37c207949506e84c6834abdaf924e33f4153136bddf25f08bd80328009459ef7223c5f0e3544baa376e4892d6f8d4064b869f426402157c7b65ef82f639297a3e98b84457b40ce5c6549ca619455be2f4197b243513045c825c87304b90728981f8b12e3c6525800c8000e9ca971c3793035a5a5c66684b8c2e697171b52e004c000574f4b8a45297133d52e241326042584b879f6970dfa930190925c2c924b84e1297086ad300607a5c00004b80000970000130000025caed54b9588c96 (unpackNodes 1 483 10 20 44 13324 9668738 0x202dd791809a2e4601ecf91805a4e46004d79080120e45ffa93917fbfde45fdbaf907f61ee45fcb73917ef5de45fa587907e78de45f8caf917de70e45f5c73907d3bee45f36bf917c713e45ef6c3907b7f5e45ebd13917a5b4e45e64139078f76e45e09eb9177404e45d8f6b9174fb2e41cf57f917265ee44e22b5c82eca25f024ce44b252704c0b88b17c1b45e38849150982d6865f0b392d7b00000000b25dd7c ([]))
private theorem ngw7 : LocalCard 590 5 6 122000 45688 860658 1516 1279874881162075720543 := by
  have hp : localPageMix 590 5 6 122000 45688 860658 1516 0 5648828 nr3b=true := by decide +kernel
  refine localRapidCard19 hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private abbrev pageRange58 := ShortCoverage 590 5 6 122000 45688 45688 45688 6 6 860658 1516 1279874881162075720543
private theorem nj4Q : pageRange58 655355 863054 0 6 :=
  shortAgreeF (xs:=[⟨101916,2394,863053,3189573109598725599,0⟩]) (by decide +kernel)
private theorem nj4R : pageRange58 863054 1021771 0 6 :=
  shortAgreeF (xs:=ticketRows 121995 1516 62 0 0 5 0xba06f1fce67c23f5900f974ab9ae4d188b9cb5398f8f7ff1b79fb64820e7ca398f0ef3dcb559fa9b23d97e5d8e0e5837b2cd94dd9cec38cd8c8da7d1) (by decide +kernel)
private theorem nj4V : pageRange58 1021771 1125370 0 6 :=
  shortAgreeF (xs:=ticketRows 121995 1516 62 0 0 6 0xbfd9fdf088ce78a569112bf9bef3325fa55df5656890edb7be0bca8ad81b1a256810af75bd39b11ec3f51cc967907663bbced724b886f2cd671013cfbad7550fb40a21b5660fd05d) (by decide +kernel)
private theorem nj4W : pageRange58 1125370 1215688 0 6 :=
  shortAgreeF (xs:=ticketRows 121995 1516 62 0 0 5 0xc500ac92e56f3b6543128cc7c461bf7baad118256b9260adc3589d4740cac2096b121aa2c234224716f92f156a91cccfc0afdfdc66c835556991650b) (by decide +kernel)
private theorem nj4X : pageRange58 1215688 1325265 0 6 :=
  shortAgreeF (xs:=ticketRows 121995 1516 62 0 0 8 0xcb2ffba1a1fb2b85471438d0ca82084cfdf0cc3947140a1ec9d412b7915edb3d4693db6cc91361cb6d5960314613a78ac8530a8fd21f9e55459373a8c7a5ff7ca32254a9451344f6c6f93d99edab9ead44931644c5db854e57b5c9814412c871) (by decide +kernel)
private theorem nj4Y : pageRange58 1325265 1400973 0 6 :=
  shortAgreeF (xs:=ticketRows 121995 1516 62 0 0 6 0xcf7f588e935980b12295608ccec1e9a7799b3c3522152caace29403673c4742d49150328cd654b8949828fe94894cf46cc67cdadf971ab1548148bd4cbcc61c1fedc801d47946252) (by decide +kernel)
private theorem nj4Z : pageRange58 1400973 1503246 0 6 :=
  shortAgreeF (xs:=ticketRows 121995 1516 62 0 0 10 0xd54633bad8ea0a7d2696f00dd4ab77da1d9e7b2d2696c68bd410c257c7d3613126169d09d3629f2f5a76abad25966e57d2b5fd14b9ad690125163fa5d21c0414192c9ffd24961623d1824b731e4193f92415eca1d0ea033cc1f356192395c31fd063c09240e1756d23959ececff16a86caafa15123157fad) (by decide +kernel)
private theorem nj40 : pageRange58 1503246 1580281 0 6 :=
  shortAgreeF (xs:=ticketRows 121995 1516 62 0 0 10 0xd9a99a5112f4793104181cf8d9408773009529490398006fd8e18aebd93ec9310397e67ed88dde30b33aee692917cf25d8354334c35973b52917b7ccd7d3ff9541ffda1128979ddbd7679b4ec19604d928178152d6f29b5a924fe98128176231d669d76e6604736127973de0d5e27a8c16070d112717198f) (by decide +kernel)
private theorem nj41 : pageRange58 1580281 1678250 0 6 :=
  shortAgreeF (xs:=ticketRows 121995 1516 62 0 0 10 0xdf30f877a7b8ee3508199ba9de9a7782c1f8161507997352ddff0e421e3034bd07194982dd5d7c564d596d3106991e2ddcca1912d5612f090618f66adc32592b0b2493810618cd5edb98f195cdcbba010598a3dcdb128f7fec479d3105187f8bda8d94cf7c5c003504985b3ada1bd4c64053045504183c19) (by decide +kernel)
private theorem nj42 : pageRange58 1678250 1754112 0 6 :=
  shortAgreeF (xs:=ticketRows 121995 1516 62 0 0 10 0xe3848ef597952f24e69ac3ffe32406989282cd84e69aa9d7e2d06c6964b37024f81a9250e27ce05bcfa409990a9a7be5e21f1cccbfc2c0f50a1a6313e1beda3940d9d9550a1a498fe14cb83720e89245099a2b74e0d8212e294142ed099a0c60e04f2e0651fed8e50919e824dfc28c37280d2d610899c296) (by decide +kernel)
private theorem nj4S : pageRange58 1754112 1847383 0 6 :=
  shortAgreeF (xs:=ticketRows 121995 1516 62 0 0 10 0xe8c65db0c5aed2f8ea9c3056e838ea60b02832b0ea9c0a80e7a0f314a7d5a058ea1be175e70d0c77a81e8198e99bb9bae6811604d26e434ce91b940ee5ed84c2a8e19bece89b6bdfe564956cedbca534e81b46aee4de664a2ffaa1fce79b224ce45c424e1cd7e528e71aff0fe3ece561fa8152c0e71ae080) (by decide +kernel)
private theorem nj4T : pageRange58 1847383 1932246 0 6 :=
  shortAgreeF (xs:=ticketRows 121995 1516 62 0 0 10 0xed64a6f0bff38f70001d7bd5ece054a6ef8ce284ee1d4794ec851aa773f35dc8ed9d2fb0ec2c94a91814467ced9d1838ebc98e67fe7687f4ed1cfddeeb596ab162dedd5ced1ce047eadd83520541d150ec9cbf0eea66fd4cd55c0624ec1c9fa2e9e4bc50ecf66d94eb9c7cf6e955791518f48414eb1c56b4) (by decide +kernel)
private theorem nj4U : pageRange58 1932246 1961147 0 6 :=
  shortAgreeF (xs:=[⟨106776,1516,1961146,4299439516857484444,0⟩]) (by decide +kernel)
theorem nBy5 : LocalPlan 590 5 6 := ⟨122000,45688,860658,1516,1279874881162075720543,ngw7,(((nj4Q.join (nj4R.join nj4V)).join (nj4W.join (nj4X.join nj4Y))).join ((nj4Z.join (nj40.join nj41)).join ((nj42.join nj4S).join (nj4T.join nj4U))))⟩
end
section
private def nr3c : List Node := unpackNodes 1 0 8 17 64 1 2596765 0x230f925b1bee56172bc8adfca91f309ab2c77954f5bc211a12438265e966d78c1c36f420aa65007af270bd7601a50099bf5e4b21ef0e75892b16f728e96de371625470c44d0bb7bc810fde0c01c8d8fc730ed10bc438c37969d531aab978c772bb266d2592a712c8ec49446044b216225101a12801ae003df94a1e26a58e7012c6ce494348d4b189e250bcc92c57be9429b04b136e2588e3128417894006b000eed2506d492c30189415644b092fa5802ad2800009600004a0000258000128af0096547349 (unpackNodes 1 495 9 19 44 6613 4681032 0x8022fc58009dc57fa6fc47fd2fc57f6cbc47f94dc57f729c57f061c47f26fc57eb53c47ed03c57e583c47e6bdc57e33bc57db01c47db59c57d279c47d213c57ccd1c57c2adc47c0c9c57b587c47b24fc57a59fc47a0b3c57966dc5786bfc477e41c576bc3c475fe5c57499fc473931c53961ae32f3a4bc0904a2425ae6972ea38bc1b6386f12afe4c2dfa6bc2d604bb00000002d3c2bc ([]))
private theorem ngw8 : LocalCard 590 6 6 61000 22679 379596 697 79022820326484673129 := by
  have hp : localPageMix 590 6 6 61000 22679 379596 697 0 2596474 nr3c=true := by decide +kernel
  refine localRapidCard19 hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private abbrev pageRange71 := ShortCoverage 590 6 6 61000 22679 22679 22679 6 6 379596 697 79022820326484673129
private theorem nj43 : pageRange71 786426 1064496 0 6 :=
  shortAgreeF (xs:=ticketRows 60994 697 58 0 0 4 0xb9e9e89f5d18f54ce103e2fb88df765391678ce20fdb9bb6ad48f5cf7b7c8e20f59e6b2bdf2bf31af408ea0e41be) (by decide +kernel)
private theorem nj44 : pageRange71 1064496 1198641 0 6 :=
  shortAgreeF (xs:=ticketRows 60994 697 58 0 0 8 0xc1663d83bb5322cd0124a30c119c8426bd02e4d012356fc03273d9ee7d2f0cf91f72dbec85d06dd924dccf919499bde4bb453a95470cf115657bcdae5daed82d4ccf110db5bbd1652da7127d4ce90c513bac97b01327b2bcce907c71) (by decide +kernel)
private theorem nj5e : pageRange71 1198641 1267045 0 6 :=
  shortAgreeF (xs:=ticketRows 60994 697 58 0 0 6 0xc52a721c8a112bcbd935564c48078c31737b84bd1326b2c3ea596750a56f0bd12fd30c367cc41d13a384bd12d8dfc291c2a578e9594bc929d35c1fab0de79c9cccbc9273b3) (by decide +kernel)
private theorem nj5f : pageRange71 1267045 1367325 0 6 :=
  shortAgreeF (xs:=ticketRows 60994 697 58 0 0 9 0xcac42415835a9e4bf14dd1cca0ef8c7f3a76d0bf14abd2c99c8e46d7689fcbe948cb1c914f5bc159b3c4be946860c87d16cbe102738be943edec7e51a8a0c80dc4be14155cc73a930ee901124be13e6aac67e54f68dc5f7cbe13b2c8c5d37e351b48744bd938416) (by decide +kernel)
private theorem nj5g : pageRange71 1367325 1407507 0 6 :=
  shortAgreeF (xs:=ticketRows 60994 697 58 0 0 5 0xccfde7228b138f8ac957a12cca9d3248e7a5c4ac9562b9cc1c701998fe444ac953bcfcbba4bb27643544bb951f45cb40579372bcd1cbf14fed6) (by decide +kernel)
private theorem nj5h : pageRange71 1407507 1493173 0 6 :=
  shortAgreeF (xs:=ticketRows 60994 697 58 0 0 10 0xd1bcc84a7f6bf38ae16c8b4d1367c5bf7aaf80ae16a463d0b372db2d0b634ae168012d02f3fca34a5028ad965bc1cfa97c73e015518ad963770cf2728321e2a0dcad96131fcea325d24840874ad15eecece3166df2eb2730ad15cfadcdc2c0848162d64ad15b08ccd5c2d4a22490c0ac959403) (by decide +kernel)
private theorem nj5i : pageRange71 1493173 1553607 0 6 :=
  shortAgreeF (xs:=ticketRows 60994 697 58 0 0 9 0xd521091a215f4a8af17b4c6d4b736a8fcd38f8af17983cd474d13c1796860af178613d43275bbdc44454af1773ead3dc7faf101a22caf175c91d37cca56fa2a4b8ae9742a0d3135c1d2656a38ae972617d2a03c172ecb1a8ae9706f6d22db9e12e53c5cae96e7d5) (by decide +kernel)
private theorem nj5j : pageRange71 1553607 1589805 0 6 :=
  shortAgreeF (xs:=ticketRows 60994 697 58 0 0 8 0xd71fd41cadc7d6c9d98422cd6d5a90817b9f909d982d6bd692f30d97905e49d981b42d652bee83a8c4ac9d980919d61a0494e4c0a609d17f988d5e62cbb7dff3409d17eb43d5b752cf5091bf49d17de4ad572507a40efd18af97cad4) (by decide +kernel)
private theorem nj5k : pageRange71 1589805 1663519 0 6 :=
  shortAgreeF (xs:=ticketRows 60994 697 58 0 0 10 0xdb3324fd5b0cc149f19621edac1f4771c25ea89e9942fdda50fcdbfa8dee09e9923dcd9e04c7df13c5f09e9904bbd96de8568ad73b49e98e59ad8febc07123053c9e18c679d895dc95467d5dc9e18a9f0d82db4a4ebfd08c9e188d67d7d206a2683c1f89e187376d77417b084c7e109d985985) (by decide +kernel)
private theorem nj5l : pageRange71 1663519 1722625 0 6 :=
  shortAgreeF (xs:=ticketRows 60994 697 58 0 0 10 0xde853f2d9d4e580a01a4900de4b0790f5334f8a01a396fde135e9a47434bca01a29deddcf2b81f439888a01a17b5dd83472f8abafe89f9a02f4dd2d690c1242bf89f99eb9bdcd79a88f618d2c9f99d442dc77f0916675a089f99ba51dc0df25e15a96ac9f199dc8dba6baa05db96409f19813f) (by decide +kernel)
private theorem nj45 : pageRange71 1722625 1751519 0 6 :=
  shortAgreeF (xs:=ticketRows 60994 697 58 0 0 9 0xe02015bb63b2e688f1ab9dedfed4a2e973eb3c8f1aab99dfc266a7b9c2cac8e9a9fecdf9e99436b689d48e9a958bdf788a584873c208e9a8b2adf5790ec2bcf0bca09a8215df15a4e167ddfb8a01a6febdeea8f73db49fc8a01a643edeba6d0a3bc2ee0a01a5745) (by decide +kernel)
private theorem nj46 : pageRange71 1751519 1803985 0 6 :=
  shortAgreeF (xs:=ticketRows 60994 697 58 0 0 10 0xe302f48dd668718901b86d0e2a6ff018505ae0901b6cdfe250a9f57b41c388f9b5586e1fc0750d7632408f9b3e2de1a7e802148a4208f9b26d4e15e06ffc4785148f9b1213e1121446d23c10c8f1afd52e0d2084543cdc088f1aeb29e08fe85f3a2ed3c8f1ad900e057fbd134dabb88f1ac96f) (by decide +kernel)
private theorem nj47 : pageRange71 1803985 1870661 0 6 :=
  shortAgreeF (xs:=ticketRows 60994 697 58 0 0 10 0xe6bc80656b076f0911c8b44e666dfe84e3d8b4911c742be60eb66d9a1e4f0911c5c90e5af12246f36754911c4231e54c73b20a759ac909c2730e4e78d9e08565ac909c0b89e487f7055f80e40909bf1a1e429298468463d4909bd727e3c63cfd5d67c94901bbc19e361a66f76782e8901ba073) (by decide +kernel)
private theorem nj48 : pageRange71 1870661 1910834 0 6 :=
  shortAgreeF (xs:=ticketRows 60994 697 58 0 0 10 0xe8fe0382a631d54921d2831e8d6e970ddc783c921d1d93e8afd25c104a310921d12d5e880edcf1b20e3c921d0620e84f730362e6174921cf93ee8191ebd0284194921cea49e7e223c7bc057fc919cdb17e7a11e413df87dc919cc9b2e758552aafe4314919cb5fbe70cfda68546e14919ca1df) (by decide +kernel)
private theorem nj49 : pageRange71 1910834 1939526 0 6 :=
  shortAgreeF (xs:=ticketRows 60994 697 58 0 0 10 0xea92bf720f6c7b0819d9845ea5939e40196230819d88acea27918223890c8819d7a61e9f88a9946e2cc4819d6d79e9cf0d2ecd7f868811d6206e9a4faac4206df4811d566be9806ff7aaa5a68811d4c59e9611fb7085feb0811d4305e941d15ef755f8c921d3a75e92284efb2d6c6c921d31cf) (by decide +kernel)
private theorem nj5a : pageRange71 1939526 1992020 0 6 :=
  shortAgreeF (xs:=ticketRows 60994 697 58 0 0 10 0xed76c062a9ede1c829e6553ed222669406ff78829e4dd3ecc8d3cc275e34c829e355eec7859a8249b85c821e1e8fec2b98521777f60821e09a0ebdcab8995a2cf0821df404eb95e75eb1267a4821de094eb4f2cc7b115d94821dcc98eb10c722fbe55cc819dbb0eeacee92b97d6b28819da918) (by decide +kernel)
private theorem nj5b : pageRange71 1992020 2051047 0 6 :=
  shortAgreeF (xs:=ticketRows 60994 697 58 0 0 10 0xf0c25a041c5fe68841f4be6f07a2da6805fa70839f37ccf02a2c3f41bdf14839f2288efd78cac1137630839f0c09ef7fef9571d22c0839ef43def2d214c4d5baf0831edcf5eedaa8e34599e98831ec669ee82ec77534afb0831eaec1ee29348c0243400831e95efedd39f41c4ee640829e7e2a) (by decide +kernel)
private theorem nj5c : pageRange71 2051047 2088263 0 6 :=
  shortAgreeF (xs:=ticketRows 60994 697 58 0 0 10 0xf2dbbce52420f98849fdd46f2b63b52da8c68c849fd355f290bc5350f10a0849fc8e6f26337dc5a0eeac849fbcfff2330a191caf924849faf6ff1fd86eabe257f0841fa116f1c55c720fb0a68841f91e9f18a8b84dd0332c841f81dbf14a69101fa207c841f70dff107a297c5da294841f5ee8) (by decide +kernel)
private theorem nj5d : pageRange71 2088263 2139433 0 6 :=
  shortAgreeF (xs:=ticketRows 60994 697 58 0 0 6 0xf504c5a5e998db40020a528f3f55a8b8ff919c00204045f36473c8c91820c00200a40f3398c12458f9fc811ff6f3f31ebcf4291106c849fef07f2fe92f1568ee10849fe6c0) (by decide +kernel)
theorem nBy6 : LocalPlan 590 6 6 := ⟨61000,22679,379596,697,79022820326484673129,ngw8,((((nj43.join nj44).join (nj5e.join nj5f)).join ((nj5g.join nj5h).join (nj5i.join (nj5j.join nj5k)))).join (((nj5l.join nj45).join (nj46.join (nj47.join nj48))).join ((nj49.join nj5a).join (nj5b.join (nj5c.join nj5d)))))⟩
end
end Aster71.Bevel
end
end
section
section
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Aster71.Bevel
open Swell
section
private def nr3d : List Node := unpackNodes 1 0 9 18 64 1 4342786 0x181835f2fbcfbda5ffc9772109c979245f255469792d384cb8c5af76ed65f0916c25c88ab30b2d6ef6d47038d1b334c5745d7cab6daf600e5802a238bdd2f217c414212ec2893927b8cbe3dfc12f1e950972d69df2486abe0e47c4b7090e610ecdded3b5b7219902977bb6ef8e963decb3f24c15c12972a4c12e52a32609f114b933a697255a930477525c89484b9070a971f9c1303bc9a5c71704b8d7ba981930d2e2f22a5c583a4c0a1dc97128812e219e25c3ca04c06a4a97085552e000026000004b80000970000130000025caf824b9590896 (unpackNodes 76 40548 10 19 42 13707 9169363 0x1e046746efffda377ed1d1bbec968ddf0fb46ef11da2f794fd1bbbd968ddd7db46ee835a37721cd1bb6da68bdb69b46ed64ba376872d1bb2c1e8dd805b45ebdb9a375b13d1bab77e8dd499346e9ac9a3745abd17a0e468dcec0f46e66efa372b08d1b8fb368bc5ba746e15afa36fd1ed1b76b8e8cc83c57d4fb749880000000ede41ca9d98d3126b564b89c40135370aa6299df130 ([]))
private theorem ngw9 : LocalCard 590 7 6 122000 45691 742890 1480 1273859626165453530931 := by
  have hp : localPageMix 590 7 6 122000 45691 742890 1480 0 4342495 nr3d=true := by decide +kernel
  refine localRapidCard19 hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private abbrev pageRange90 := ShortCoverage 590 7 6 122000 45691 45691 45691 6 6 742890 1480 1273859626165453530931
private theorem nj5m : pageRange90 917497 1184586 0 6 :=
  shortAgreeF (xs:=ticketRows 121993 1480 62 0 0 6 0xc34729ea3819672d7b921349c2351c8304239f317b11caa7c0b06e284a2699197a1162e4bee0c1972883fff97910e660bd1403fdebb22a6d789069dcbba1f21947330f6996900219) (by decide +kernel)
private theorem nj5n : pageRange90 1184586 1313419 0 6 :=
  shortAgreeF (xs:=ticketRows 121993 1480 62 0 0 8 0xca8d494bdb138d4957940a8ac97e485ee1bed5395713c1e8c870caa86f60988556137946c764337d81738105559330a4c67e5f75f30e03315512f262c5c03c896e97b6015492be80c527ff5d804497a9549294fec46362ed296eebf97c125e84) (by decide +kernel)
private theorem nj5s : pageRange90 1313419 1417682 0 6 :=
  shortAgreeF (xs:=ticketRows 121993 1480 62 0 0 10 0xd078725bbd4dea593495a1d1cfe034cda564ada93415784fcf5ba079128f53e1339553fecee96c3ff12d3ae5339534ddce8d2d1b1bba111158151aecce34a53aa4842e3959950393cdbf1f2f6ce8ee515994e472cd2307212b8feee15914baf0cc5f53c88293d9955894870ecb75722b924b1339581448cc) (by decide +kernel)
private theorem nj5t : pageRange90 1417682 1546517 0 6 :=
  shortAgreeF (xs:=ticketRows 121993 1480 62 0 0 10 0xd7cbbe99e9fe6fd539179914d742922d02e7ba51389774c3d6a6e44f10798e6d38974b41d5f78a950b08603538171c8fd5349cc457341b413796e8add45f7eba1c6be7013716af9bd38aeed227c7d12936967689d2b80039ebe056a136163d77d1e43f49da953f7535960465d1246e05e8435a413515d083) (by decide +kernel)
private theorem nj5u : pageRange90 1546517 1640155 0 6 :=
  shortAgreeF (xs:=ticketRows 121993 1480 62 0 0 10 0xdd122e141757dbd5179906dadc5134fbfaa9ae211718d2f8dba4ae2f2efb6e511698a446daf867ed6368667516187594da60761466e4b81515984c12d9da42e99c0c5f0d151827c1d9688a303cbcbf59149808a0d9005c2d4d5500391497ec17d8a3d045a873ffdd3997d226d8411887eba98de13997b835) (by decide +kernel)
private theorem nj5v : pageRange90 1640155 1741098 0 6 :=
  shortAgreeF (xs:=ticketRows 121993 1480 62 0 0 10 0xe2d7b9321a808cf1189a9129e27eee437d3c05bd1b1a79d0e212ebe0102b3ac91b1a5d47e19e04a574e1ecfd1a9a3e26e114b3f00a3737fd1a1a19d5e08cd2aa86a762411999f584dff09ecdca295d011999cc02df4173c43a80e9b119199d50de93d0638e19c8ed18996e9eddd233a7971aaab518193abc) (by decide +kernel)
private theorem nj5w : pageRange90 1741098 1840714 0 6 :=
  shortAgreeF (xs:=ticketRows 121993 1480 62 0 0 10 0xe86fa168e9c689d4fb9c1649e7c295313cb25288fb1be797e71478360d16bf58fa9bb8e5e667e3dfaa27671cfa1b8a33e5cef871597467dcf99b60b1e534f11e9ab16304f91b372fe49c64b5c1c318e4f89b0dade4178022ab697bbcf81ae95ce3a5dd5cf12a9800f81aca3be33328078c0220d8f79aab1a) (by decide +kernel)
private theorem nj5x : pageRange90 1840714 1922398 0 6 :=
  shortAgreeF (xs:=ticketRows 121993 1480 62 0 0 10 0xed1a4002f90966f0dc1d555decbd8f0830b9e72cfe9d3b6cec874c56eed8994cfe9d2d28ec510f5915ad5b10fe1d1ee3ebdb66653132e840fe1cffc2eb65d85e160b9e84fd9ce0a1eaddee1d4c790340fd1cbc50ea54d6c3ff55bb10fc9c97ffe9b977ccbc9c96ecfc9c6e7de91e488172e031dcfc1c44fb) (by decide +kernel)
private theorem nj5y : pageRange90 1922398 1929703 0 6 :=
  shortAgreeF (xs:=[⟨110987,1920,1929702,4278643914896400436,0⟩]) (by decide +kernel)
private theorem nj5z : pageRange90 1929703 2018163 0 6 :=
  shortAgreeF (xs:=ticketRows 121993 1480 62 0 0 10 0xf27f7a081c9b6f30e01ecb72f1e04aa9b597fc30df9ea0b8f18e4870ab301954df9e8a94f13be7cc154c7f48df1e7470f0a52b1c8c717b60de9e4bcef00b6e1b8d61fcd0de9e224cef72d45904d053fcdd9df8caeeed55d3bb2125f0dd9dd479ee67258d282be9dcdd1db028edf4fe2fc67a69a4dc9d9107) (by decide +kernel)
private theorem nj5A : pageRange90 2018163 2028716 0 6 :=
  shortAgreeF (xs:=[⟨112159,1929,2028715,4379289111785834717,0⟩]) (by decide +kernel)
private theorem nj5B : pageRange90 2028716 2091992 0 6 :=
  shortAgreeF (xs:=ticketRows 121993 1480 62 0 0 10 0xf6ba31e34fe3ff94e39febd7f683cbcb4c69c57ce39fdd94f64d68b9c14c635ce31fcf51f5df5952ea9c10c4e29fb1dff59e2b30be7e5e8ce29fa0b5f55d04ce5b34f414e29f8f8bf4d81932516925fce21f6bf6f44de31c111a31e8e19f4715f3be66bf32b654f4e11f20dcf36c039121754704e11f0ac4) (by decide +kernel)
private theorem nj5C : pageRange90 2091992 2112561 0 6 :=
  shortAgreeF (xs:=ticketRows 121993 1480 62 0 0 5 0xf7e0559ac012cbc0c2a03c30f7a9d174109e0adcc2a02d8bf774d0947c949948c2201ee5f743a8111e5e3de8c2201175f6e717ea18494d90e39ff7ee) (by decide +kernel)
private theorem nj5o : pageRange90 2112561 2174340 0 6 :=
  shortAgreeF (xs:=ticketRows 121993 1480 62 0 0 10 0xfb5921c5026b9d9cc5a12d83fb0df4f5e9946d54c5211903fa7e27ede4cabe1cc4a0f224fa312bf009270b30c4a0dd69f9e4d58dddfef648c420c8aef99d6accb16e89e0c420b57ef956b57a7d9c771cc3a0a24ef8d7e19dc7147ad8c3207fcbf895c15167c9eae8c3206db1f852e2e27d71a9e4c3205b96) (by decide +kernel)
private theorem nj5p : pageRange90 2174340 2212382 0 6 :=
  shortAgreeF (xs:=ticketRows 121993 1480 62 0 0 7 0xfd835f8cd122aab8c721c21dfd3316aefdb7b728c721acb4fce24ba52c846b2cc6a1974bfc938f2de15e43f0c6a181d3fc42c7dadca3809cc6216c5bfbf433b7e82b2d34c621572ffba4d31f877e91f0c5a14202) (by decide +kernel)
private theorem nj5q : pageRange90 2212382 2261719 0 6 :=
  shortAgreeF (xs:=ticketRows 121993 1480 63 0 0 10 0x200ac6b0346b66661934505ad001fc52996c59b18c92274177fefcaf49396df9e6491319ebfe7db6bfc574f01322894989fec42c4970927a21914483a6ff23605d77a604b8c82231447f6edd5f68ee4b2e64110f56bfa6075d98b3376c320883059fc27e00c7c90bbc18f43d1d6fdcbe6ff190102a0c7a1d584) (by decide +kernel)
private theorem nj5r : pageRange90 2261719 2317719 0 6 :=
  shortAgreeF (xs:=ticketRows 121993 1480 63 0 0 7 0x40bf361617f2b1e30008d765a04d355977c191a1000465819016818d5151ba2780022d56c809761abfa2ca8a600116102c03f1c17c8e81a3a3228aba76018915f821bdfe2191454033008e106e3fe6ee20c9a29195) (by decide +kernel)
theorem nBy7 : LocalPlan 590 7 6 := ⟨122000,45691,742890,1480,1273859626165453530931,ngw9,(((nj5m.join (nj5n.join nj5s)).join (nj5t.join (nj5u.join nj5v))).join ((nj5w.join ((nj5x.join nj5y).join (nj5z.join nj5A))).join ((nj5B.join nj5C).join ((nj5o.join nj5p).join (nj5q.join nj5r)))))⟩
end
section
private def nr3e : List Node := unpackNodes 1 0 9 18 64 1 4824630 0x1784adfd282b4bb8428e7b8df6ff2411cc4942226da91f7fb3142fe465f12e36be99d740f7f67525ca894ea66a507bfd2f517e006e001466e5fe7f6dbf9f5a0985d8c1cd30c1dfddb62990eafc4c8fc1aff15ef5fc6ba125b576d338056afe9428b94c1854cba17b7f6d7fefe53e1a64a3154c93a8e98265ad3249bb2608f524c9142e9920fa5303fac26479054c0e85a991b6e530005900067e94c0c54e9917021302b42a64504d4c893149810ea9321e6ba6036be4c86054990880930000026400004c000009900001320000260b1814c95b0a97 (unpackNodes 1 507 10 20 43 13824 9464960 0x82a09e660a2cb9982745e6608dfb9882425e66089b79982097e66071839881c89e6606927998159fe620551f998127ae6603ddb99809f5e62022ab99804d3e65ff9b7987fc1ae65fdc83997f1ace65fa5ef987e517e65f7737997d38be61f32ff997c2bae65ede07997a8c6e61e72c39978c92e65de8ef993b472730c4ded80097561289cff534308ee5fc7315ce4135f9268bfd757f2f8245f80000000 ([]))
private theorem ngx0 : LocalCard 590 8 6 122000 46086 745420 1276 1374519003210666763248 := by
  have hp : localPageMix 590 8 6 122000 46086 745420 1276 0 4824340 nr3e=true := by decide +kernel
  refine localRapidCard19 hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private abbrev naR8 := ShortCoverage 590 8 6 122000 46086 46086 46086 6 6 745420 1276 1374519003210666763248
private theorem nj5D : naR8 1048568 1258165 0 6 :=
  shortAgreeF (xs:=ticketRows 121992 1276 62 0 0 9 0xcab8bf4b4c748931c29332b4c980b879d125fa31c212dfb1c896b60958141305c192a16fc80e362fb42eb619c1127d1ec7c060d3d623d1fdc112685dc79a1c1bdf50ce8dc1125dfcc7882d2eaf23dcd5e99258cbc74079aedd03432de912464ec64f8eb01d9265a5e912080c) (by decide +kernel)
private theorem nj5E : naR8 1258165 1385669 0 6 :=
  shortAgreeF (xs:=ticketRows 121992 1276 62 0 0 10 0xd226b3cce2f09769a01524c4d1edf2a263595c09c6951533d19dcd4a673470d1c6950072d14db72e55e44e49c694ebb1d0e079b751123029c694cf28d0717a59af2d7b41c614b29fcf59b667950d9309c59469fdcdf44029742317d9c4940c9acd1bf600f4c32ae5c493d389cc4234fcff7de071c3939a77) (by decide +kernel)
private theorem nj5F : naR8 1385669 1429499 0 6 :=
  shortAgreeF (xs:=ticketRows 121992 1276 62 0 0 7 0xd4aa57a86b16ec79a195cffad43478a51aaf6eb9a195b0d9d3bff71c639aa0d9a11591b8d35e257e5fee7659a11577c7d2fc6a4b1f148871a0955dd6d2afc6af2b5af385a0954915d261f4cb4f01be89a0153454) (by decide +kernel)
private theorem nj5G : naR8 1429499 1533095 0 6 :=
  shortAgreeF (xs:=ticketRows 121992 1276 62 0 0 10 0xdab0d982acdca119a59764a6da3833481d25290da5174585d9ade13426c05af9a5172134d9221e03a6265121a416fce3d896332ba4d02ff1a416d892d80b73f64df4feada396b441d76db7a9198662e9a3968ac0d6cfcb1128f68465a296613ed5bbd963429fb945a216189cd532fb868ad74909a215f44b) (by decide +kernel)
private theorem nj5H : naR8 1533095 1586224 0 6 :=
  shortAgreeF (xs:=ticketRows 121992 1276 62 0 0 9 0xddc4a1f28c7bb9dd8198342fdd6ca7ec6225a5e181981cd6dd1604d6e7f05ec58118057ddcc85adfc225c3358117f0bcdc7d495cb9d23e29a617dbfbdc2d2ea44581af3da617c73adbdd220dc0a04265a617b279db83389100555d81a6179b20db28e84b5cb4aa25a59783c7) (by decide +kernel)
private theorem nj5I : naR8 1586224 1669898 0 6 :=
  shortAgreeF (xs:=ticketRows 121992 1276 62 0 0 10 0xe29aa182e1e2488d84997b09e210180b21a05b85849956b8e185249c225d958d84193267e0fba2eff3c8204d84190e16e07185a0c6e5fdfd8318e9c5dffc518800ffec0d8318caa4df868b30c137da2d8298ab83df10bb1b7e81924182988c62de9b1cc12df088d982186d41de2fd2da2cffbff9821850b8) (by decide +kernel)
private theorem nj5J : naR8 1669898 1740292 0 6 :=
  shortAgreeF (xs:=ticketRows 121992 1276 62 0 0 10 0xe6bc1bb7627e500d879a8e03e66c40fdf64d56b5879a7942e61b248e901503ed871a6481e5b7c9d8aaaa5ae5871a4a90e553353c033eb22d869a309fe4e5ba19c5b6e765869a1416e4780b1aba368d2d8619f78de400ba0068a256b18619d86ce38893494d16da258599b94be311d5087f2f059185999a2a) (by decide +kernel)
private theorem nj5K : naR8 1740292 1809358 0 6 :=
  shortAgreeF (xs:=ticketRows 121992 1276 62 0 0 10 0xeab07c0bb952b63d661b9bcdea3b0e727310e345661b7cace9c612f7f4ead819651b5d8be95085fcce8e2afd651b3e6ae8da1a848008a6dd649b1f49e86f9ecb02ffac2d649b02c0e803e9e8a9f7867d641ae637e7abfa53c1cf8d7d641acedee7556a209bfb91cd639ab785e706c5c1a9cbd4e5639aa2c4) (by decide +kernel)
private theorem nj5L : naR8 1809358 1887720 0 6 :=
  shortAgreeF (xs:=ticketRows 121992 1276 62 0 0 10 0xef42f4b4bb22a825691ccde7eed4e78324b0f37d691cb15eee66f1d2e533d63d689c94d5edf02063e5a283bd689c75b4ed789d8f3432f52d681c5693ed0136a4fc97cc3d681c3772ec8aa041cbdf1851671c1851ec140f943f51d60d671bf930eb9d1e9569455da1669bda0feb275769146f712d669bbaee) (by decide +kernel)
private theorem nj5M : naR8 1887720 1948818 0 6 :=
  shortAgreeF (xs:=ticketRows 121992 1276 62 0 0 10 0xf2cc492809bb4c15489dbc91f26afe5af6e912a1489da2a0f209c57a28461ddd481d88aff1b20fc344dfb901481d7156f15fcd21c5dd35f96a9d59fdf10ef050d8db88496a9d453cf0be1fffcd2a2c4d6a1d307bf063f0d52b9b707d6a1d1922f009d148d597e0b1699d01c9efa659729135d495699ce7d8) (by decide +kernel)
private theorem nj5N : naR8 1948818 2027180 0 6 :=
  shortAgreeF (xs:=ticketRows 121992 1276 62 0 0 10 0xf753a36b5938f0c14c1eeeabf6de672ab39424954c1ecf8af66758adf3b93ea14b1eb069f5f03f34dd7362154b1e9148f57a164079ef35f54a9e7227f503db6aea0c3fbd4a9e5306f48e9a9cdb9d8211499e33e5f417df6e6884c6bd499e14c4f3a386aa5a9c2b05491df5a3f3371e0c3a3646d1491dd91a) (by decide +kernel)
private theorem nj5O : naR8 2027180 2098902 0 6 :=
  shortAgreeF (xs:=ticketRows 121992 1276 62 0 0 10 0xfb899a2f01832cc14f2006d5fb2f92e8db3c45114f1fef7cfad59a21d65949714e9fd823fa709fdafb6aaa414e9fbe32fa0d19a5be1330514e1fa441f99efdc7d31e0f794e1f87b8f931908e3be068d14d9f6b2ff8ba91f1fd5e5b814d9f4c0ef8431623a2ebe6314c9f2cedf7cb9a3349f57b8d4c9f0dcc) (by decide +kernel)
private theorem nj5P : naR8 2098902 2170624 0 6 :=
  shortAgreeF (xs:=ticketRows 121992 1276 62 0 0 10 0xffa57df8c7f0d40930211effff2fa8fecc5693613020ffdefeba932c75e4d5c92fa0e0bdfe4430dd38a84bc12fa0c19cfdcf4b320fd354212f20a27bfd643868858b19d12f2085f2fcf7e01e6686efad2e206969fc96a37648c7cf052e204f78fc35816f4c3ce0192da03587fbde245599e8c3712da01e2e) (by decide +kernel)
private theorem nj5Q : naR8 2170624 2247488 0 6 :=
  shortAgreeF (xs:=ticketRows 121992 1276 63 0 0 10 0x20842db98c32edb326744967f03b59cc470765cb933a22f1781a43a539533d86a99910977c0b5de84bb3a035c4cc87d49a04c8f30b3060224a6543aebb01ebebee1676f20132a1b7db80ba102099f955f298d0cc2cc03f7c09aa3c67144c685e61a0110f8f466eb3d026242b567001751267bfdc13131213cd9) (by decide +kernel)
private theorem nj5R : naR8 2247488 2313208 0 6 :=
  shortAgreeF (xs:=ticketRows 121992 1276 63 0 0 10 0x20fdb95d0e7577ae22c4697ef07886d06c23f4911162330de8390e78bf38efbf08a918ae241b08ab5b8677f764548bf04a0cc28a5a9dd3152a2945c4bf0608f9dbfde5121d14a2ca9682d913e60cd91ac69a915966c1540f3eb25563244d48a669209deb0630ce170aa694500f70488487da9c7489134a265dd) (by decide +kernel)
private theorem nj5S : naR8 2313208 2391194 0 6 :=
  shortAgreeF (xs:=ticketRows 121992 1276 63 0 0 10 0x218e54ff2fe2b9f0a3348f9330c02648d6e483ae119a45f2a85c8d7f1c5ab69e88c5220ddc2c8ed8f28e89a04462909346156ac3a1b293a2b230480fcd0a3b4e97adc316a51823e76f84dfad31943010088b91e37bc252a9ea45182a9845c8ea10a11ad83f64f844a622d47131b0862f24144e06d0116a36ac2) (by decide +kernel)
private theorem nj5T : naR8 2391194 2463918 0 6 :=
  shortAgreeF (xs:=ticketRows 121992 1276 63 0 0 10 0x220e5f3f866b31f98044b315b102586a6f982251402257b9887ec0e5a226befe08e12af4143dcd883d81113214709511ce1e1d6ebb6df84e12374a54c70ea49f6fc93c12351ba50ee5871dafd2c8cf902a8d5279b3c3715bbf07507d6b46a9353e61aa211931ff04d3a34496d170ce162422e1533211a249992) (by decide +kernel)
private theorem nj5U : naR8 2463918 2496005 0 6 :=
  shortAgreeF (xs:=[⟨107902,1276,2496004,4931688317953744516,0⟩]) (by decide +kernel)
theorem nBy8 : LocalPlan 590 8 6 := ⟨122000,46086,745420,1276,1374519003210666763248,ngx0,(((nj5D.join (nj5E.join nj5F)).join ((nj5G.join nj5H).join ((nj5I.join nj5J).join (nj5K.join nj5L)))).join (((nj5M.join nj5N).join (nj5O.join nj5P)).join ((nj5Q.join nj5R).join ((nj5S.join nj5T).join nj5U))))⟩
end
section
private def nr3f : List Node := unpackNodes 1 0 10 19 64 1 12801675 0x71dfaebb86ff75cb35457885f5d1aeeaecebabd195e2575e8bcd865dd76ad55eb8a90597750ffef2cfa61d73d6b68d145faaf391967aec5039d7607ceebaf2a775c944e5786de751ad9918eba2de3de244d38bca8489d75127deb87f1d978f857ef1952f5d72b0f48d4df84af10cc2fae7e51bd71822b5e4bb02af05aabd782be3abc153525e0a3a62f000368002760abc12e8e5e090efaf0453e5782111abc8fa865e07681af037d41781a2dabc0c3dd5e45a8c2f029ac9781304ebc089785e03d7a2f21aead780b93cbc000805e000002f0000017900000bc000005e0d8fb2f06b3d177 (unpackNodes 188 96648 12 21 42 33949 23741613 0x128a4a81c9421ac0dca009e06e4fc390392774481b93931c0dc9b4b606e4d3b9039261a881b92da440dc95ab207249a290372452881b91e4ec0dc8d672072452cb03721e8e81b90a7e40e4817c206e3efdb0371e89881b8ecf9c0e4714fe06e361a903719a3b81b8c1a640e4594e606e28c110371252a81c87ddac0dc33d1606e139c503677da93b02fa6717a0000000008dc0646e5dba52f3172980bc85c1442f8b83585e65b18e2f2 ([]))
private theorem ngx1 : LocalCard 590 9 6 298000 113164 1911096 4409 52106961497148929265716 := by
  have hp : localPageMix 590 9 6 298000 113164 1911096 4409 0 12801384 nr3f=true := by decide +kernel
  refine localRapidCard19 hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private abbrev nad9 := ShortCoverage 590 9 6 298000 113164 113164 113164 6 6 1911096 4409 52106961497148929265716
private theorem nj5V : nad9 1179639 1469794 0 0 :=
  shortAgreeF (xs:=ticketRows 297991 4409 67 15 0 10 0xd217e30a3f4047453ef2986166d61d7a5df1311f6b433d4d158395f719da81db9291061dbd51aa581958df5da81da2eb71a14f26595d819563e7d867d8dbc981333d78e2de01539d8d867d73a350f2aa4db76de01509c7ce77d59bd04d4bc23e891dd94d9b6ce77d25ca262bdff04479dd947995d115cf1a350aed026c021db141973dc03c69cc36045da3165a07131919) (by decide +kernel)
private theorem nj5W : nad9 1469794 1546440 0 0 :=
  shortAgreeF (xs:=ticketRows 297991 4409 67 15 0 5 0xc981ed2bda7a5e1a686b58c9798c7c64dea8ba1afcb4ca55298a974b28c64de8ccb6f96021240c98a971769c3b5e70df0b8b299c4d698816e3a9c3b5e51184edb348a36558816a885) (by decide +kernel)
private theorem nj6h : nad9 1546440 1643516 0 0 :=
  shortAgreeF (xs:=ticketRows 297991 4409 67 15 0 10 0xc65bf9cdbed80df5b85e5381913fbc65bf83af7401f7033c1d3818e4fac715f6a9359b92c770ec93618b5f8c715f54549f68fcc5d26536188c30caedf3def30837035d58134186267caedf2a3e48cae7f4ceb134183d43c915f16bc6c14dc799dd53218181fc915f070a5782b32eb8953217fa69cb17ef7be2af31d59aded8e17dcb2cb17ee537f41f48f581ad8e17babd) (by decide +kernel)
private theorem nj6i : nad9 1643516 1744952 0 0 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 15 0 10 0x2fb2c0e717d55572ac5c2a8135406f7d96064cb7033a65d0af9409a853abcc102b12520fbf734356a04d351e5e60810a4fa02276b86e7502691902f0bc05e18018d432e7aca7e344487785e018c1e34013742ffd3f19f922bfdb001204665788086ae9e8ce800dfed7fa3ecb06fd2fdc604f466840321e3f9e701a58b7a2ef3a7832e3fd90f1fb61143fc5bda00453c1942fd) (by decide +kernel)
private theorem nj6C : nad9 1744952 1839471 0 0 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 15 0 10 0x2dd3426f7bf9333667d731e33822dd6e9a12090b3766043d0d4f19be633b213084c4451c0c0aa6f077cddd7c590983d425862f41631b73be6e522efc8c1bfda1784bd177d59db36dc3b7e460cb8c53077b7d0338ed9b47b0bf1b05b86d5e2b378515675cd90a15f8d8293fd24b736fcb9a3ae6bfc6afc14125cc2740161f3e19d335b9e37e0a082d413d7ec2534a0e99abe94) (by decide +kernel)
private theorem nj6D : nad9 1839471 1926924 0 0 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 15 0 10 0x2cae43e248362afe0395a9f23ace1765721e154c808b32817f4f91d4a16b17b0e8cadc4f0ceb76927c8e969058bd86fe39efe9d97bb233e474301ec30c35b00c076f1b16d39ee39d5dd618619b903d5fa69126bcf71cc9d5b2130c4c81b1e3b3416fe7ace545e590985d4bb4757ca707b23d6720ba6b9bc2c19cb9dd40823ef1e638ba2b5cde14c6cf3e585113e50f31c3742) (by decide +kernel)
private theorem nj6X : nad9 1926924 2017071 0 0 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 15 0 10 0x2b24c557d01d941cc9d8315a3d8e5d5926295de04f83572c2ccad1e9df3a95713fe5ff78894484ca558f3a5c54ab89b118d23b83f16c82ac79404ace7c4b08d35e60ff83a59523c56d7673e244ca89f76f022d3ca91e06c5b383118a121baf62b895c538ef10f59c1887ffbcf0eab30b3329c77062acd8c41d8212298ce2a5914b3b41ed66c61ff766040c00760b4a59d8401) (by decide +kernel)
private theorem nj6Y : nad9 2017071 2102787 0 0 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 15 0 10 0x2a12c6c33281c6c4ad57b16d402c0550963529af4170ed57bd0b69ffa64a72d1a1ba15c4e18a67da5a4fef62d3968cc92fed28c12976d2d27efcd297846424be9c5126392d1663f3f474bc230da3789bd2f47ce0b31f7b90a6b717cfe51a7ae7cb51a588fabbe535b8b9a1b7ad0b573a6a2c47ccda696fc5a618265ea6ec44d15e3e1eab4b7e2bfa4b296d24fc454af1eeb42) (by decide +kernel)
private theorem nj7i : nad9 2102787 2194753 0 0 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 15 0 10 0x2a92c8403cd9a597342c10dc42fa81549640b0cbb06011763406e2155eea1111fb1eea89c77762ac34d0974dd0888f84b43db5afbc3171a6841d26a0ac797f452c45b438f68d341bfed50563b96536d1931a4dc069a0bd02a1571d37d93a05f1cab0832d04d0750ab8e51d5f22d3b1314819681dc6a8f6c703c65addcfcdfee8c740a84d47b637164f1aea96bbd4063a03514) (by decide +kernel)
private theorem nj7j : nad9 2194753 2280946 0 0 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 15 0 10 0x27a9c9addb2812918e1fc8ec459be33d4e4c685d3732517b8407622afd69e0325b10ebf243f738f83a1148ddcf019296e4ecbba5103591d089ce82736492aceded4e379aac8e544ab0b39b2482bade2f9cb3dccc72a2331d9c192380850147808b2e23851085ace0c91761220a4d75016a1c287b936789c8958fc29f2a9d7cc8dd4397cb3c4e435b0db035be1c1e06ea1a493) (by decide +kernel)
private theorem nj7E : nad9 2280946 2370054 0 0 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 15 0 10 0x281fcb1edf2f1d023041386048540b40fe57b20225165e6331c302403ec9dcd2b354df343830cb421651eee94ee695495402f660c75210b28edee680aca7bae074212e17f685547233f405652be48249e75a121c2aa36fc1973728d173f32fda228c41411a6f1cb9b9420e07501d959d530a08cb0167d049ebf0e4cfb44056f04d46144f3e824e610693cc5530cfc26a2ec0c) (by decide +kernel)
private theorem nj7F : nad9 2370054 2458138 0 0 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 15 0 10 0x2598cc94439884080f8ab0724b04332cc663a4d28cc7d36ca04392564ee954b31528f7241b283efa1b92a3e1caa59860f31484682df180dc9499b6527cc0c304a071a3714286a4a0a2f293e5f40d034c7a5cdc9c3524e3c1935b2f10395797c3d68c619926135c9ad9735d31d19079df110cc92714a8574b70d199989be23e386448ec7142ba5a3fa9c6028c3c9443224501f) (by decide +kernel)
private theorem nj7H : nad9 2458138 2540272 0 0 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 15 0 10 0x263dcdea12edccc17b2ea0004d85df31ee6e36c9207d8d36b280026a21f9863368ec2a02d878bafc001340a7cc319b015f366811f47430009981fe5f34d5d94862f2f50ee88004c7f5f2f9a69d3ad867d5da516c00261edf9733345da0d94a7232fb00012ff07cb9999e8ade477b3a10520009774fe5c0ccd17adc817bbca458004b78df2e066592b06e3c64280b000259f44) (by decide +kernel)
private theorem nj7I : nad9 2540272 2624272 0 0 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 15 0 10 0x26ed4f4b379733260862d00050161f376a793dda5a6d3904e800027ea3f9b2b3c1141ae75f93c9d80013e4b7cd959dc1c2aa6712f221a0009ea27e6a8cebdaee6e766770bd8004f0f9f354674d2685e60d857ed4002766ff9a1539dbf2542ea78f3300013a317cd0a9ca75014dc9b23d420009c957e6614e3064dce03d234bd8004e091f330a706a48b0a1fd9554c0026e3bf) (by decide +kernel)
private theorem nj7J : nad9 2624272 2674291 0 0 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 15 0 7 0x48e1a04227800feea1193000a339ca417500203aeeb999a0f480051640120ba7f2bcae66e427d634002897f48f933f24002aba5b44f9c00143ef3c7c99f531cf8ed440a43e000a184c67264f893f7b97023a49c0005088f739327b51bbfa569bca748002827c5) (by decide +kernel)
private theorem nj7K : nad9 1179639 1449476 1 1 :=
  shortAgreeF (xs:=ticketRows 297991 4409 67 15 0 10 0xd659e0682bc2d4ed13c7183961e03d659de9d5c71aa1c0c55d8395e83bde01dcce5a8f29e09f6118195b272dfebd9f3a116a515277457f955c64dfebd8eb15164efa165257f953d19dc53d7ec32de61cc9c88dde951dcedc53d6389abdc09b711d5de94ebbdd9c1d4857c2c8461f2339dc94b9abe57bcf121cbdf1fef4461d9941973e5e5c69d8f810f485fc8205931919) (by decide +kernel)
private theorem nj7L : nad9 1449476 1531278 1 1 :=
  shortAgreeF (xs:=ticketRows 297991 4409 67 15 0 5 0xc955eb30a40ff1fc1a9118a975d8dc955e99fdd3c4e0d061018a972f3bc92fe80d6ebe3ed3b3575889700e8d5c7e4749b0dfc53331a986169706d5c7e26db7278043aad6d86165a85) (by decide +kernel)
private theorem nj7M : nad9 1531278 1627186 1 1 :=
  shortAgreeF (xs:=ticketRows 297991 4409 67 15 0 10 0xc55df7b41c0702fe52f253918d431c535f64fd4f7896ebf3653518aaa2c535f4ee4dede48dc5c3d35188114cbabf38911ba02380c21d33185785cbabf26fec304d61b338533183646cd69f1549af950a194a8531981507cd69f074a14a080ce530d3197fa6ecc7def9cd138b205d73458d97dfd5cc7dee93e8c1d3182aa358d97c16fcb81ed8b15d3b70d6b4a98c17a309) (by decide +kernel)
private theorem nj7N : nad9 1627186 1721974 1 1 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 15 0 9 0x175fe0431af17327ac6ba53f1a4675baff017db025cc270d2b69f8d11555d7f8070fa75a3961a5214f667fb7eebfc00c3f586346d877627b33abef75bdfeff1dd09855dbae53b99ad0fbadefecfcc70c7cbb646c9dccc213e1ff7f0e4b10daf86669d4e4656cff0ffbf54ed25637e4ade62723258ff8ab9f9173086d9b8ba7a93918fdbf) (by decide +kernel)
private theorem nj5X : nad9 1721974 1801002 1 1 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 15 0 10 0x2ee5c1cecdccb9ba771139da36f653772e0d3a8b37604bd2004ed1b5601bcad05fe9c55ff6abe15c758d986cde5682b948d275fa01ed23ac6c3f4af3ac13993bf8f6bbe2359d335dd9579d608d3e7abadbbf3048e99ad16ebd8103ed86701f778c0be740d5a095ec081c558834b89e4b313a06a7256f0040ca65cdc38b37588a82350a31780205434c4873aa99f4d411a65c7) (by decide +kernel)
private theorem nj5Y : nad9 1801002 1897643 1 1 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 15 0 10 0x2b6743667be494fd726e39ee39e9555b3a1a1f19becfc0011e8f71cd4aaac8d0c843b00dc3f6a0427a8e5a54d64685f323f55d5c57b723d472405ab02c2d205f812228a1e61e638d70758161553d3d1ff1e48604f31c46f0acad0a0c585f884f35e86790e112ed65684ac9a4bd4e7b1c4e3c86fe242d2b4228ce503231da56d9de379d87695a0fe022e0773d1faacef1ba4f6) (by decide +kernel)
private theorem nj5Z : nad9 1897643 1972376 1 1 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 15 0 10 0x2b85c49daaaf0f00d124214f3c312f5c2e23c3989a40188d490a79df5b5af23114cb3f4afa4ec094530ee96957918864bb6efada80e7f29876cf42bd1c411a22ff2c38d73d9483b299b5e8e1fa32179b7a77fa24a41d793daf470f63be963ccaba2767cceaed657a3877c3ddbb3777205e3e67514b2ba043a360e9fba8865281f13a59575d021c28022e9ff86caa0f89d10ab) (by decide +kernel)
private theorem nj50 : nad9 1972376 2065585 1 1 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 15 0 10 0x29b6c62583395a0197ab19643f09614db630037a5c707cca154b21f625aa201176d9dd47f6d73134580fa001d1008b6cd88b4e977245a2c07c76b6bbf45909ca67abe1c02d15f3df6ad5dfa2b34c530de7705ddcaf9ed418a68714f27bcca5ccfaee655cf566cd3438a250c3f1c6e095242ae7a166ebc0c4e80a5fe035fdf3a9573cbcb95e0626171c8a4df6acc1cab9e3b7a) (by decide +kernel)
private theorem nj51 : nad9 2065585 2141987 1 1 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 15 0 10 0x28cd4764b6f6c7f21f6ba8cc415e45466a3a0b952f35fefd03466208ddda3471c78bcaa9601c425c3210364c51a38dfd9955e42b5416f190813c168d5c6df826877ab5723e8c54062e546ae361e0b5d9d9ccce6062a01728a8831aa144a000cff696a5acffe6f54418d0f5f691ef576be02d67f7b4e881c667256763150514b1673f818f440e32343e4bd2a6262b8b39fa2bc) (by decide +kernel)
private theorem nj52 : nad9 2141987 2237802 1 1 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 15 0 10 0x258848f7676fd5991909a8e1444ad32c424677c4b8908558b4470a1fffc95972299bc1eb34c35d9c3750ed474acb90fc514a916f97afe1ba86d4868fdc8551e5e4ab2ea1a58dc431f6747ee416855bc691ff57406e216a46a4392012a8b67e12d76c83610a26c521c8fb955151f13806251b0847dae7b1c7b4d9caa060b15348d041f3fb3d8e3c6691982ab5a76a86820d490) (by decide +kernel)
private theorem nj53 : nad9 2237802 2316919 1 1 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 15 0 10 0x2639ca41e69ba273b400f85146b4ed31ce50fdb01530e5a2e1428a33a3a8a2927f9e2522f88fecea13118cff451493b870c8e5a7097630988be70a61bc9bb52b50ef6021328ec45b30d30de4ce110d5942f574547622bcdf98e525f2f348a167964a43a51501bcc7292bb53b22adc39e3e1d28a0e425ca493e5ea2712c4b1418e544cdd12e5248d7221eb14772d0072a24629) (by decide +kernel)
private theorem nj54 : nad9 2316919 2409754 1 1 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 15 0 10 0x233ecbc79aab93312e956866498a3319f65d041f5e9a77a8a8c3324a0d699872de2894e99877864c18523e494cc396a2eb9bdebdf16710c291613e673cb2a9606224e51230860486817339e581e1c7457354852430240fc899e72b7338553badd396e1711f5c24cf3956c1a49917d933130b88f1d06639ca8f2308e1c1c1d0b8554745fb31ce534458dd2068bcb482aa37eba) (by decide +kernel)
private theorem nj55 : nad9 2409754 2488443 1 1 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 15 0 10 0x23efcd125ced6fbe07aae8004bf0f51f7e6787d60277ad6feec0025d93f8f59333e9122109721a8e0012dd01c7ac995cf31f0312d9bcb000966b223ce4c8e02e8e9e27ded78714af7191e72637d8b1774370df4438a55fc991573144e73cecfc9836c1b92a202c8ab985db473d3cb4bc140dc94912a3bd4c0c603be3565455986a4a091f1dea5f5064c60af764c343524e4d4) (by decide +kernel)
private theorem nj56 : nad9 2488443 2568398 1 1 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 15 0 10 0x24684e6111cfcd8fcc44e0004e619b234271fb93f3f31dec82400271192914338777b116c169b6620013792b48a19bf8973475254db4d0009b4c6e438cddaef71c49bdc1f28004d67bf21c66dcb43918ba973674002694a49085365fb3a64b0d3f79e00133ab448429aece44fd3dfed9f50009958b6408cd5503065f8b0bf240004c6de32046699dfe186714573e8002617b6) (by decide +kernel)
private theorem nj57 : nad9 2568398 2646354 1 1 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 15 0 10 0x21ddcfaa859d6ea52833a00050c2a30eee7c65a3444b00a5b58002845fd93053db9e193e749c85e000141554c9829e9951f36800fa541000a02dba4aacf2ae525dbe7bbdc88004fd8652556784a6ab53e58ce0cc0027ccf792553b9e54972269c0f600013d6ddc92a9d8bbb603117f3c670009e3a0247e4ea431d29a7c4b9d88004ede8923f274143368490ad474c00275009) (by decide +kernel)
private theorem nj58 : nad9 2646354 2674291 1 1 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 15 0 4 0x8a8540877ca3990a6371a001467394433a00391e36c618044a000a2c4261f6cfe64e61042c61b74800512ff30fb67e43297bccd01b8b400287ca5) (by decide +kernel)
private theorem nj59 : nad9 1179639 1485116 2 2 :=
  shortAgreeF (xs:=ticketRows 297991 4409 67 16 0 10 0x1b8e3ca2cc624ff05a5cab102d5276d8fbe19eae6f12b00b615839641b97129ef132823738ab9000c0caed1bb894f727bd69911bb67c060656b0d9ca9fb62cc9ee8f0dbd74aff2afc6ae7ebd8dfe02e5c9a18d7181953b4a7268ebb5485229eaad32aeeca8756b7af75198e5b2056b540176e52d5d1dedf9ca60baf42ee2764bb12806070637c5b3706ce9e80fa6a0592ff76) (by decide +kernel)
private theorem nj6a : nad9 1485116 1511614 2 2 :=
  shortAgreeF (xs:=ticketRows 297991 4409 67 15 0 2 0xcbe5e89b47640412d4239881710bdcbe5e6dd52512be96db398816dcfc) (by decide +kernel)
private theorem nj6b : nad9 1511614 1594574 2 2 :=
  shortAgreeF (xs:=ticketRows 297991 4409 67 15 0 10 0xccb9f378dc2dc65be8b05329854cdccb9f26ac97a580b12189329834f6ce4df15c32eedbe1f71bd3218151fce4df084b1081f233b8fd3217fba6ce49efb7e68f0a0d217818d17e22dce49eed90995fc885c7618d17c8b4ce3bedfa9d2a62d67a6218c17af3bce3becd4c1d5e23d3f9898c178d45cc41ebac59796a3547a358a176b4ecc41ea241c94ce308bdad8a173e06) (by decide +kernel)
private theorem nj6c : nad9 1594574 1697369 2 2 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 15 0 10 0x2e2d401ec9b0e6096368c27833ccb17169ff9e96f05988ce9313c19beaeb8eeff243501f8971b3789d0ccb825c777f3cb89b1490fc6194e865bd6b2163f728c4bf645f9154271328f6190b1fa0fdff632580daa138991a5cca88fc45035cdaca220609b4c7683e5447dccb755ac86b8ade4da6312f32eb3ebb2354d1ee6fed3a693138e19759f4a9a2065838dfced3498789f) (by decide +kernel)
private theorem nj6d : nad9 1697369 1770222 2 2 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 15 0 10 0x2e5b414fdd38bd19cbe841d33605db72da098ad0c5c3aad361ce99ae61bb645044c9e6ca06bc654473cd64a45b2281f0274e78b159d3339e6abea6e9c40ddbd781f7d70deea81352c1574e206272bf39402d1bb9409a7f44b99702b080c0862f1cb9e9fcd343edccb811604af0c999e2e54fe69287ee4b406a0944d47992b99a7c345783725a022324ed4d29124c53e1a090d) (by decide +kernel)
private theorem nj6e : nad9 1770222 1863568 2 2 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 15 0 10 0x2be542d6ab657bab9279e1e638df1f5f2a1580cb3838d29b5a0f31c4ba8ae8f0a25668274bdfd3b8788e13e0574784ba7411703fc39693c46ffadee00c230c7dec07a904419e237ab5d7006104ef46de06d1538cf11bb134b807078a663eb158d20bc768dc65d5c0383776f90821076cd03b46da102e2fc194cae187cc605461d636878d717e0b930c02f896da5a0eb1b235a) (by decide +kernel)
private theorem nj6f : nad9 1863568 1938277 2 2 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 15 0 10 0x2a57c4110b953984e36279473b26c952be1fa36cbf16212cd50a39d7856a9a90f65a9a74e78872207bceaea3d4d4877e1e73d211e38bb3de7514eaa5043a4e667c1c9afd8a1f03a5a5b52821c37c5c7d747aded4f81d11b0a8cb0da42756b7b61825e7b4e7b19d465868e0eee3f0df1f793da735b26b8c4324731bb7ba962d21ea396ebd5c6217ee780d469c2f7f8f51c9377) (by decide +kernel)
private theorem nj6g : nad9 1938277 2028371 2 2 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 15 0 10 0x2656c589ca285e59a78f29583de6a532b62b019ca060e7993b0ac1ecccd9f3114da25270c4390d12558f5323cf988a1a8644f705155ea2ac79ff0aa04c4e3a81016a9db8be1563cb279502625f900c147588bd68ab1e36fea7551269dc9225086b0ea538f0a6053aa88ec1c722fdad9a1929c77ca0aa3b4451896c2386ef7af14b3ba08951da218abf7a24e426904a59db1d4) (by decide +kernel)
private theorem nj6j : nad9 2028371 2106297 2 2 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 15 0 10 0x26ef46d1e95a312812cdc8c9404771377a35b51f7a61fec623464a009ea9b331a6e4c37c2fa6f41e5a4ff80e4d998cf71acfccc27319e2d27f4a7a71f465b3275efbc67ff71663f6a4138fa31db92ed61089aeb0b31f97a29a85186cfbad39b4f28da588fbd124d428bedcd4f4364a2c032c47d61c269745d2458652888d96215e3e6d7734ba2d6fd67dea1ec3db0af1f1507) (by decide +kernel)
private theorem nj6k : nad9 2106297 2192220 2 2 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 15 0 10 0x26da48379652d3f359d628da42e6b736d24082af29c81092b9c6d214e9e934f1fa3fad6640788f0e349094f0c9a78f836b80b414a92f11a48414926bd479a58ffe2ce926558d241c0cf35ea3bbc917d1280cba4c6920bfbf9b1f1d526178e1a86ee8e32904f8bcd8f8e63e096daf3ecd9019481f9be6dc470f3c2df7b9d67e18c740bb8f36e237848daf8401f292c63a040c0) (by decide +kernel)
private theorem nj6l : nad9 2192220 2277156 2 2 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 15 0 10 0x23e6499f55ff55bb292dc8ea457e471f324c06dd6c38a5123ec7522a303965925868d3d97135f6b239d14371cb2c927dbca75ea3186bb1ce899afa414491c22b9c165157540e3448d3320a247ca135d92d8b35d071a226748e2d2359945bf905c81d837d10327c716915dc263cb50413851be87864a6cf488678a836b145ba68da4379ab367a42f715818ceb6ad346d219818) (by decide +kernel)
private theorem nj6m : nad9 2277156 2362431 2 2 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 15 0 10 0x23f4cb00a561e194249e085a48187d1fa656d3e66c6207cc2042d23e8a68fd52ad236c219fd26f3a1651e286c7ea951d4e2552901606e0b28e85d63d84a688fb64fc94db1305246fbb91ec252152239c75c4b12029235a448f9d2873752c68ed8384613919b55c7ce93f6a80c45a04588809c8c5c1e3fe49d9e7850962bd41b84a45eec71ff24ddff457900976b042522db43) (by decide +kernel)
private theorem nj6n : nad9 2362431 2449000 2 2 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 15 0 10 0x21f5cc6ebff43dd5530ef86f4abccf0fae626817accd94d2e9837a53f4284e930ac0c5e867a396e61ad2900e427498129c6fb3878eeb50d69403de10ecbe77380088d3525386749c3a308765e07a817dfdbc859033a4be39862b2e696a68154f9048018d24d50431596e7f590b37d5b6380c691dc223a0cb4d49d234e6c414f85e48a6df1d06593817333ad76ba742f242fd7) (by decide +kernel)
private theorem nj6o : nad9 2449000 2525741 2 2 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 15 0 10 0x21894daf20e6144a599f80004d14590c4a6c7114d5f8af3044000266b8485fb35b55d372d921b91c0013266dc2fd9a992047eab996d6e00098b8ce173cd2bd0b77d72dec1b0004c1f150b9e6858ab22d89e2f5ec0025f0e285a333a98737cabe66f4e0012e91cc2d1999364b7a8967a33c00096ce46170cca90793ceb5ce0b80074b29d10b86645f61e554b636d4c03a579a8) (by decide +kernel)
private theorem nj6p : nad9 2525741 2604226 2 2 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 15 0 10 0x21bd4ef8c344ad291cf5c0004f79830dea76bdaf0c8d35257e400279e1986cd3adac04454abe087e0013bfb843669d2b0575e4fe478190009d83221aa4e74885bef74b3bec8004e843f0d52729c91c73df3adff000272377867d38ca8f55b8f05146800138267433e9c2372bd5dcf15ce30009b989a1944df0d6a6fa0c9632b8004d8efb0ca26e7fbf3a3eef632300026a8d5) (by decide +kernel)
private theorem nj6q : nad9 2604226 2673407 2 2 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 15 0 10 0x1f79501eee90db4d4162d8005195fcfbca8036f0e1794f2f36c0028b5127d773fbb53026a0327cf200144f933ebb9fa7028b51a63d7fe000a21861f47cfb808acae73c8e8200050da14fa3e7cd569a4e88b8a51c00285237873f3df4bc8a09f6f35fe00141bb1c39f9eb81566ae6177248000a062ee1c6cf3aeda78b393140a0004ff4250e3678cea5c6c975d1f340027db6a) (by decide +kernel)
private theorem nj6r : nad9 2673407 2674291 2 2 :=
  shortAgreeF (xs:=[⟨286393,4409,2674290,184779818718860193220,16318⟩]) (by decide +kernel)
private theorem nj6s : nad9 1179639 1423732 3 3 :=
  shortAgreeF (xs:=ticketRows 297991 4409 67 16 0 10 0x1bf07ba348bc8299673fdaff2b72e6ee61daa4a0876ea630a6d7e1570437730ecd6b7a862fbe4338bf0aa97ebcf9f62c9790198b48f915f454d6d9e7cfb01bb58475e9c3df2fa2a4464f2bbd76b556739d737495dc950ead795deaf401ab436fec872ee4a7108bcaf7518c33fcfa49f5fa76c52d5d207a79ca0e4016997ba773af2806071489c5b4405a677d6c7be0192ff76) (by decide +kernel)
private theorem nj6t : nad9 1423732 1499846 3 3 :=
  shortAgreeF (xs:=ticketRows 297991 4409 67 15 0 5 0xe0e9e709c0f961fb691958696e2c5e0e9e5500164f593ff8c58696af50dc53e397cb30c8dee044184167bdadc53e1df9f6c23d5584e184164865db29e026fb2e342442d7d819614ef) (by decide +kernel)
private theorem nj6u : nad9 1499846 1584730 3 3 :=
  shortAgreeF (xs:=ticketRows 297991 4409 67 15 0 10 0xcd3bf2398646bfcd72bb131982e59cf2ff147573d6b34b9f7d301811c8cf2ff085af8571bc8ba1d3017faeed0f1efce2627bc2517ed18c97e414d0f1ef1cf22442193cf998c97cfc4d081ee6ae1747fb339e198b97bb74d081ed6af71f017eaafd58b979de8d19bec677a51604abcd318a17805cd225ea1d413f80944b86588973cd2d225e898788c08f3fa51d88970fcc) (by decide +kernel)
private theorem nj6v : nad9 1584730 1672021 3 3 :=
  shortAgreeF (xs:=ticketRows 297991 4409 67 15 0 9 0xbe1bfda18f8d1797994d939998354be1bfc4890c0f72628cad39995b29bfdbfaecdab34a9706479379932febfdbf995f757f152986d537990ad3c899f838e3361275ba9053598e2a8c899f6e2eb2ba7b093de53598ba7dcad3f58b157a46ed806d533989252cad3f45b9fc4fb0a4453d33986e9ecd3bf32b883a507ad31e531984ae9) (by decide +kernel)
private theorem nj6w : nad9 1672021 1749945 3 3 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 15 0 10 0x2d56c0fd1585cd20eb0a51cd3567716ab60724d092ed84f3900e69a9ca8b6010333119524e1774da9fcd42cbdb008166f517b1db7902e4fe69ba1ed7b409a5cf956e9f37f927d34aeed6bda03c7b26263df19bdd3e9a38b6b66f015df5ed6c66d273e9e8d0cfadb378062d62d956d0b1774f467db42f47c00afad5f5598df1027733a7557a3dfefdc7a32d50f963d3b99ab7f) (by decide +kernel)
private theorem nj6x : nad9 1749945 1832816 3 3 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 15 0 10 0x2a8242563416e0a0640759df37eedf541211750e4d95ab68644ef9bd27eb075081a861bce2f2677a76cdd6c6d83a83be97219e24bc21e3b66e2272c7741b7c8a071bb0b6039d736c75763ba0ca775816d7d20014eb9b42d5b32705c73bf03d7040c4074cd90ff599382a5c9de7186ef1ec3a66c133ad154133e473d431fd6e29d035cf3b68aa08c43f7ae4f4b8380e81acdab) (by decide +kernel)
private theorem nj6y : nad9 1832816 1914343 3 3 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 15 0 10 0x2851c3af45177dfe4858e9ef3a6bcd428e1ca28d93d61221a3cf79d1d27a1630de58859b91b93aa07b4e823450b186b57c648180ff89c3da73a0828a6c33bcd6c32f8428ce1ea3997b1453618c78c04414d91444f51cab86a7570bd620419544ce8a679ce4599d3ab859b8b27e92a938ff3ce71990aa14c2a5b7e2ec08864241e33882a350a613f071e5399e0daacf19c1c60) (by decide +kernel)
private theorem nj6z : nad9 1914343 1991372 3 3 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 15 0 10 0x276e44ee9f80c0f7ccc8c1523cc5973b722648bc1232d9073cca91e3f909ec9128ded69a05657318538f0e2acf648904290baadee7db229c77f41278ac460e0f8dd966156994a3bbb673c5621fd0a7ecb051a398a51dbe62969d107aab41dda23c28e520ecf88cb4e88029c0fefc4488dc290760cee83843e38a77c24d243c99503acec941c21e4bdc35c2a0e58aca81d4ea5) (by decide +kernel)
private theorem nj6A : nad9 1991372 2079307 3 3 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 15 0 10 0x2422c661d821e27bcbe601653f7495211632035d570174fd5c4b29f9b77968f187a1d252d6ff4770588fbe51cb478bf1095b1027a92c12c47d65a2544c5d2427d616ec848395e3e6c5b2a262d63f9575383d0e20af1f12f295ad1618de5e069246c00568f77dbcad68ac113558e4425eb62b47b31f2592c53a7b182de50f2361563d52832c9628a711b50c465d060ab1e8606) (by decide +kernel)
private theorem nj6B : nad9 2079307 2153751 3 3 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 15 0 10 0x23b5c7978eee32dcb2c7c8cd41ba2d1dae3b99ee019d34116dc66a0baf38f851d3b2eb4dddbb43a632504c6847c28e5d6a63ea96d7dfd19281e9e2323470eabf1971b5cc838c540b841191a3790b233b9d57cd7862a0412790731b557c9dc6d403b823150131748398d71f47f86819cdfe18a802cd6427469c98f5c3d33bd181683fe079213a33f9aa838cebbf9e8b41fd543) (by decide +kernel)
private theorem nj6E : nad9 2153751 2241141 3 3 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 15 0 10 0x20bbc907120d410ce1f228e14464e905de4711e430f3e6306ec70a21051831922f4150983f60f19e3750f717418c913088321826d64701ba87302e1bd48734fe74998593a70d94353d10dea4275035c3193e07a06ca187c58ce120a6a222e4d07571c3550b2d14670900a1319099edc09a1aa850dfe3aec7e0a63df4519fc1e8d54242b91d763de19e47e5a9001946aa0ff39) (by decide +kernel)
private theorem nj6F : nad9 2241141 2317095 3 3 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 15 0 10 0x1e084a44b88d92cedd8f584f46b64cf042510ca6a0d0b5f423027a33a13788527fa2c9883f1a570612d18c803c4293becb3fd727523bb0968bee6a0d149c01626a0b70868d85245bc67068a4d231a11e4186d5082922c411830126242bb058e05ea583a1154f7418092d1370000b23afa31d08a30420c94947eb66e77a0cd948e444dc63064a493bbd79d19cdccec72225053) (by decide +kernel)
private theorem nj6G : nad9 2317095 2407847 3 3 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 15 0 10 0x1df54bc0e4d98c104dbad864497b4cefaa5ceed4c2484c2795432249d1880092de98d393a0a8b98a18123e45400496a482d6d1d31e3ce0c0915d56063cb2a29fc88102688c85c486441031e5812d9cb1e5bebab82e240ceb7b0d2b69ef0dcd184a45a1611f3db3d869565b1691e43a8c9c0b08f0a0609cca8ae24f1d85d175c053473a9904e6533d5a24a99d0155829a37c39) (by decide +kernel)
private theorem nj6H : nad9 2407847 2484935 3 3 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 14 0 10 0xefe66829f7651798273380025eac6efe667372dd4501750ef40025ce4af00a6643305e1d998e1840025b1cef00a6550b91199a5bb70800259552f0066463cd4f6dfd6d6e0382578d6f006636c2c5a4676b8d7438255c5aef76627249a93a0e592b436253fdeef766157c408ab174c78436251f50ef92603b9aa08e2cddda43424fec2ef925f21871fa965754803424de34) (by decide +kernel)
private theorem nj6I : nad9 2484935 2566970 3 3 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 14 0 10 0xeebe72e5d8a19146df47800272b39eebe71d2081726a00b66000270b2eeede70be6722ad44fd9700026eb22eede6fac5848d5741b81c0026cb17eefe6e991dcab52c2fec80026ab0beefe6d861a5f0b35d062400268b00ef226c734687f04c8572400266af4ef226b60aa5ea1962475000264ae9ef426a4e3e72d08b8987800262addef42693c09eb60574126400260ad2) (by decide +kernel)
private theorem nj6J : nad9 2566970 2644903 3 3 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 14 0 10 0xeeb27d2b9e7455475a00400285ba6eeb27c37ccce3ffdb41b400283f9ceece7b45cc63e833ea53000282392eece7a5297de29b0d45f000280788ee627960f423cb3a3cbf40027eb7eee62784bf275adc0b5ed00027cb73ee7e77372026f659a80d80027ab67ee7e762283c9f7c709c4400278b5cee9e750e1690675a049e400276b50ee9e73f9dfea82b9315d800274b45) (by decide +kernel)
private theorem nj6K : nad9 2644903 2674291 3 3 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 14 0 5 0xdfb2811b36ff2bd2e6ea40028ce72de7e8052791a103d99ea40028b78ede7e7f962c7b64f7f53940028a223de0a7edb6437c067a35d400288cb7de0a7e039d4613512b6100028742f) (by decide +kernel)
private theorem nj6L : nad9 1179639 1407150 4 4 :=
  shortAgreeF (xs:=ticketRows 297991 4409 67 16 0 10 0x20f57b5ce972fad7dddaf2fb2af15b07abd9ef416a27cc539fd7d955b6786f6ec7a43baea652e2c6be4a9f10437b7613fc510cf3df3e45f254aa721f87af5b3ef663a272b7bb72a2e2f0fc3d6801b6c300d50521db94f46589efeaa712589ea6c9454ed0a68d944f7f4a810268d742e9ff7685209925a1f9fbc60ea497f3babbaf28662b4761c82fd21fb7209d609fa934c5e) (by decide +kernel)
private theorem nj6M : nad9 1407150 1498706 4 4 :=
  shortAgreeF (xs:=ticketRows 297991 4409 67 16 0 6 0x1cb7fcdd464650472b5c1b0b2dbca2ee81e3deb3952a38cc98d839684447740f113671f1ac5b2002c1cb2867bde3f81a1fc398442be1e606587565ef1fbdc739a79da6054f3032bdf370017dd581c5b6743fd56d7f15c1dd) (by decide +kernel)
private theorem nj6N : nad9 1498706 1571466 4 4 :=
  shortAgreeF (xs:=ticketRows 297991 4409 67 15 0 10 0xcf8df089641589b4c7d6d3097fa89cf8defe8f647b1a2561c93097e78bd47def4c48ce566cceaad8b17d48cd47deea6362d6d3efb28d8b17c18ed841edfe80df119d3acd98a97ae8fd841ed22c2ce6585cb7198a97953cd9e9ec44764276a3d228d89177be8d9e9eb1f78776e8e4318189175a23de85e9f83ffdf390da8d98797385ede85e8732d3596469a63187970b58) (by decide +kernel)
private theorem nj6O : nad9 1571466 1654371 4 4 :=
  shortAgreeF (xs:=ticketRows 297991 4409 67 15 0 10 0xc055fb54dd1c25fbc59f537193e62c055fa13d8c74b08230e9371918d3c3edf8d060be1b6ad179d3518f344c3edf78ecf0cdaeb399053518cdb5c317f64f292027c440b953318a826c317f532bb903b625a8fd331886c3cbb5f413c39cf7ea135c932186560cbb5f31854cf4cdf5f2fd321847b3cf3ff21a8ca52f7173f1d30182a05cf3ff151e825f6764ec8d30181247) (by decide +kernel)
private theorem nj6P : nad9 1654371 1735420 4 4 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 15 0 10 0x2b8bc0c22a1a7421c1cbaa7e34f5f75c5e0554d83760408c5cd3f1a656bb0d1024bd9559ffeddd369f0d27ed586880e7b93ccb9a5f0b84f868cc66cbcc054617e4f192e0e6279342cb165e60186ef6376e214cad3c99f57bb9eb003372f77757b366e9d8cea4f5cf57fc8dafc51fb4b7264ec66bc3ef373fbba6c4e8f28c795a7233130179b9fc9a5ee3c02310a19391963f1) (by decide +kernel)
private theorem nj6Q : nad9 1735420 1803218 4 4 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 15 0 10 0x277241db78b5afdcc02f41d73707a33b920dbda0a03abe6d054eb9b623da2b7064f10a0daba608be754da054515b82e83e091a9416bcb3aa6c8b3e93e415445cfcc51aac4f9d23609eb49f209c14722ed47ac9ece91aea6daa6f046f7652314d7bf38744d67f255378205eeb8c4f9b69a03a26ae13ab3dc0eb57b381edbc8f628035417159ee06b73c38acd50b60d401a8dda) (by decide +kernel)
private theorem nj6R : nad9 1803218 1890525 4 4 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 15 0 10 0x2686c34acaaec8bc1649d9ea39b1b934361937f4aa518a549a4f51cb7ce9cf30c0baa3dea319e07079ce4b604e7985bedb74020c480753ce71d6ca64dc2bbadc40a3156aa69e338a949326e14c1c83009cacc34cf19c3396995309d1dfbf40bd6521877ce09444ca9849801db74ceed0053be6fb3068aa42232122aa1ef22dc1db378df545520ff96d1726c620120ed9ba566) (by decide +kernel)
private theorem nj6S : nad9 1890525 1959740 4 4 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 15 0 10 0x23b2c46bf49eea9f135c994a3bce771d962256f1733bd650ddca51dc818904910a7652561e4e16f851ced47ac8248818f2c64e050708228e76352240043ef49288d710bea21473ae33520021ebed0caf90dd20b0a39d5b7693e50f046162dd963a6567c0ea2a8c9f2874b487177a600e4a3e074b00e4d94389f45e318324cdd9ed3a256926ca1b542c068ed485554f69cf5c8) (by decide +kernel)
private theorem nj6T : nad9 1959740 2047418 4 4 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 15 0 10 0x204645db6c065bc70eafb15d3e7b7302322dad5faa29f0c3b68ae9f1ab28739163ecf5355a252ed2564f7bd5c39c8ad40e145055c2e3b2b27b5292268c5443729e137d0ac39563d633b134628f634770f71c82bcab1e8e9685a313e4c649925e52390548f35c7c2d189a7ac30c574000972a479222236244ae2d43603f6614b94e3c4b031b122468cb51230307894a71e065e) (by decide +kernel)
private theorem nj6U : nad9 2047418 2118059 4 4 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 15 0 10 0x1e2fc704540ae330add160c540a354f17e374301a20b33487e862a037457e9f1b31e8cd9945c011833500e703f4f8d6781a6734aa306d19a8015a9fbf469ae0791a111800e1673fdbe6fdfa33ee040e51faf5790b39fd322865719810995e60e77aa6594fdc28c32b8c7e7eaeef8d3782d2ca7e66ae019c61dc8ceb5654dcfb9613ef60b00ce2fe61ba9eb0798e6cb09f5c5f) (by decide +kernel)
private theorem nj6V : nad9 2118059 2201674 4 4 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 14 0 10 0xf08e43074684db54edc9c6c219849f08e41e8f2d82bf7a9a986c2176e2f43e40c88173b45f7bb586a21557af43e3fabecdcae10935c86a213413f5963e8c3946ffd667b88682112abf5963d70187d14184d7886820f144ed923c52a25683bc77ac066a0cfdced923b3752365fb6c9eac66a0ae75f5ee3a1a4a04824a8aad865a08d0df5ee391e2cf46ca07937865a06f5c) (by decide +kernel)
private theorem nj6W : nad9 2201674 2281042 4 4 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 14 0 10 0xdf564d8c690df0205b74874a2ce51df564cac4074e55e175c874a2b4bee2d24bcd4cde81e35b93873a29b2be2d24acf73fdc1d912db873a27df1e05649cf203f369f0866871a260b6e05648ae1529675a9231471a23f4fe196478af4cca175d299c6fa21de7e196466a693f3357aa2cc6fa1fc80e2de4549165ca534122146da1db18e2de442906ca858881ec46da1b9b1) (by decide +kernel)
private theorem nj6Z : nad9 2281042 2366198 4 4 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 14 0 10 0xd11e589070bfe349a54a42d241af5d11e57587b4dd7e9395d82d23f68cd9ea561fe5134af2974102b23d223d9ea54e906eca783d00842b23adbadb6253b2413981906ea5429238951db62529eb3422e722cd38292368f4dc96518ac5c7d3b37c6f427234896dc965078dc3b4ca7b3f3827232839de024f66ce7f28aee2674252307dbde024e720ef326b52c2e42522eb16) (by decide +kernel)
private theorem nj60 : nad9 2366198 2450376 4 4 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 14 0 10 0xc80263b0246f5d3dccd5c372563c7c80262bd6fcb91460e070372547e7c82661cadb3dd9269789435a52c07c82660b6779e97f8ad78035a50c2cc8e65fa06e61d77d8546833a4ec50c8e65e8dae8a737d1834033a4cc75c9065d783beedc7431a6031a4ac99c9065c3e03688aedaf3d431a48830d06e5b0440b60a61a45f02f2463c7d06e59c9d3a65080456d02f243f5e) (by decide +kernel)
private theorem nj61 : nad9 2450376 2527088 4 4 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 14 0 10 0xc48e6db10047a80ad31a400268f6fc48e6ca38cd2a5413b61000267013c5326b979befdf546963c002650b7c5326a8a8ba12ac24bcd80026315bc5d6697efd92f31128b78002611ffc5d6687250c4344ade80c0025f2a3c6e26765c6ab33c4af9500025d347c6e266787d65f2280eec80025b767c77e6589f9a048f81b3fc00259b87c77e649cff1fd38aa2c9400257fa7) (by decide +kernel)
private theorem nj62 : nad9 2527088 2607368 4 4 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 14 0 10 0xc19a783cd047f67570f100027c907c19a772d7240a5dce25700027a9abc226761e3cf097ef4154400278a4fc22675109cf710920b7f400276af3c2ba7401c8b93c35aad6c00274b97c2ba72f489f6c2236f5c400272c3bc35671e617294667a6ec400270cdfc35670d939fb7581e2db40026ed83c3e26fcb2a5af07105fc40026ce27c3e26ebd5419d1d7882d40026aecb) (by decide +kernel)
private theorem nj63 : nad9 2607368 2674291 4 4 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 14 0 10 0xb632811f63342911ae3c00028ce72b46a8041d3647ae2f1cf40028b53fb45e7f82c18de2a57166400289f76b45e7ea97d6482295b45800288690b46a7dcef56f269a30d7400286daab46a7cdf650dc6345fd880028523ac0fe7bf213b9af87cdd80002836c9c0fe7b04363d203dd66fc00281b59c17a7a16769e386e219180027ffe8c17a7928e3342280cf3380027e478) (by decide +kernel)
private theorem nj64 : nad9 1179639 1451035 5 5 :=
  shortAgreeF (xs:=ticketRows 297991 4409 67 16 0 10 0x24327c12836088c7741dfb002c483527f5dd9ca6c18d945578d7e95cb6493faee273ecf365a91790bf4ad1fbca06f6c0015ae17c0aadb5f255f2265037b3eaccc5f67a0b9caf92ab9fd31f1d8e4b3366967baf497f153d7398f8ec19d5d6016bd3b46bf8a94364f89f5df0a2e0a62a0189766544d92cb77a8309e6398cb56c33b0296685a975cb3f099cf35cee281db93b2e8) (by decide +kernel)
private theorem nj65 : nad9 1451035 1518496 5 5 :=
  shortAgreeF (xs:=ticketRows 297991 4409 67 16 0 4 0x82d5f4bf7fd3b939bf280c30b95cfc194f9bab23908915e8336105b7ce22383c7e8556e831845d8b042d0fcd11c1e249c3c625a6918dd82165600) (by decide +kernel)
private theorem nj66 : nad9 1518496 1574313 5 5 :=
  shortAgreeF (xs:=ticketRows 297991 4409 67 15 0 10 0xd68ff0ebfbfaed5d254452e9805a8d68ff0572b5bca309aced2e97f409dc2defc165e2dbb47a1fd3c17e269dc2def4a028be6bcc6f0d3c17d450e27feed13082b96e731cd8a17c636e27fee2cc4f50171396798a17b369ebdded84736e4b9a90eb98917a09cebddecaaee3ff4e47bb818917878bfa33ebc9b7cd1d9702b2987976e79fa33eaa7772973fd5f0d587974d0c) (by decide +kernel)
private theorem nj67 : nad9 1574313 1651229 5 5 :=
  shortAgreeF (xs:=ticketRows 297991 4409 67 15 0 10 0xb7bffaf45bf6ce98716953699321cb7bff9ca3d2ba85e369cd36990f44b7f3f89f37691d8223aa53498ec6bb7f3f775c3799e8b4fac53498c993c03bf6497d9e62850edb53298a6bac03bf542819c628e157ed329887c1c879f438667819bce581d311868c7c879f34e7d7bcda2704fd31184d3fd003f2636aac0855d01712f9831b6d003f1a8d4cf53af3aca52f981baf) (by decide +kernel)
private theorem nj68 : nad9 1651229 1728132 5 5 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 15 0 10 0x2706c0a4187b2b24c3b8327b34bd0738360455693d121ab1c553d9a472ca07901c4ac71c0410255a9e4d17ea503c80a87fed6ebc088864f268549e97b40373ad5b2577871e27633f4f34bda00b14faf35eb163913b19dbfca73effd477de2236af9c69d0cdebf539f7f9f5e034911f87554e8666a9abf33fa9a56bdd736b68027032ef9b5f99fc220682b64a3847d381954f5) (by decide +kernel)
private theorem nj69 : nad9 1728132 1788932 5 5 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 15 0 10 0x2325c1a0c4f530448b8739d5369807192e0c102139b7c127250ea9b2eef91ef058b87488019477c6748d88edc8f7828f0483c904fdc533a46be00a48b412c2a22f688126559ce35bc53245a089eb8b09c4c8b79ce71ac72f957b03ee3cac920d3552072cd581acabd81cbd2bab2ed2e07e3966a6f26624c0d0be8a0c3e8922fa7e350eb9312605d44586baaa1d6e93f1a72f0) (by decide +kernel)
private theorem nj7a : nad9 1788932 1874244 5 5 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 15 0 10 0x1e77c306cdf14ea79c18a1e6393286f3be17212575c770f572cf31c79107e5b0b04e4bda42bf6bfa788e2c6ebf2d853d1f3b9d0a81dfa3c470e2aa029427bce12471e084451df3830ef014a12a222dcb278319a8ef9bf3aa838908b2c4cf1614aae4276cde76ec1c484139f5b8219e515e3b66eb89e2ccc1e68a8e1bd50e4c19d7371ae116660e1d5e9cbbc704af4eb9b6cba) (by decide +kernel)
private theorem nj7b : nad9 1874244 1942626 5 5 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 14 0 10 0xdf22212ea209b9dccccc0a31da461df22204ab89aaf1fc8ecca31d896be3421f662cf0a3d77bf04a19d6e74e3421eb0a471031b11b90a19d58e2e6921dff09ff4f2bef788f79d4350e6921d27c77e58785c308f79d2aa9eaae1c50b20e352b0db58f61d1202eaae1b5ab8155993851ccf61cf5d6efca1a6650391d6accc74f49cd9a9efca194e9197acdf21698f49cb976) (by decide +kernel)
private theorem nj7c : nad9 1942626 2026099 5 5 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 14 0 10 0xc9662c11cef4fc52932bcac1eea72c9662aec25b0306f09ac8ac1ec853ce3e29c6cad3b186721c0aa9ea633ce3e28a2dc19d92f69624aa9e8414d252277ce9c836a73d578a89e61f4d252265ab4e3d6eb64f4ca89e3fd5d6922536a7eee88f0e968a69e1db5d692243413bbcfaa21e18a69dff60daba2331dd83379df9fbca51de10bdaba22300da5673d60080a51dc2b6) (by decide +kernel)
private theorem nj7d : nad9 2026099 2101408 5 5 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 14 0 10 0xb876360c005ef81e325c0b4a0109fb8763543fde1224a6b64cb49ff9c3ba76347cba639930c19d0b31fe2e7ba763398bf66f3f7b79f0b31fc8c7bce232b4a89cfd9fcca20b19faea7bce231b186956e8fdcdb4b19f90ccbfce30adaf3ea62f084c4b01f72f0bfce2f870cfffb601fa08b01f50d1c38a2e5f3b29834eadd24ae1f2eb1c38a2d39154069af2264cae1f0c92) (by decide +kernel)
private theorem nj7e : nad9 2101408 2179376 5 5 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 14 0 10 0xa6e64020ce1e29b0b17346921412fa6e63f0a135d27882f9b0692120a4ad9e3df2f6e0dae56433467210018ad9e3cddd2c36d42da1b86720df8db0c63bc7743d6f886b8f065a0bf01b0c63ab29adba5ca403b465a09e76b386399e3142747b6eda463a07deab38638a998183b725888863a060fcb62637b40fcd62c5cd15c6220440eb62636dae361c5547bed862202a57) (by decide +kernel)
private theorem nj7f : nad9 2179376 2264021 5 5 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 14 0 10 0x9bfe4b4a894c7ecc3345872a28bd49bfe4a5755099da2d18b072a26fcd9d8649628a444eaef8a34712253c59d86484d3437a79c5dec4712233bc9f7647375d6e46646b55c6f2213b39f76462244a11947d85606f21f3aaa36a450bc16914841c12c6da1d3a1a36a43d17ea33065917e06da1af05a3e64295b66737c1ab7206b218a68a3e6415b39075686f98386b2165cc) (by decide +kernel)
private theorem nj7g : nad9 2264021 2343173 5 5 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 14 0 10 0x93925590f73d8bf1131602aa3c104939254626958ed6c2b4202aa39d8b957653338f4f981107c5c28a37a12957652282252b9392c92428a35a8a971a511c395b875485de026a33b02971a500fa419a23d23c9c26a31b7a98f64f05b6a1b1887c1c424a2fbf298f64e1775f62c433eef424a2dfeb9a664d348bcad548e7fb874a2c3e39a664c408147d072eeb3874a2a7dc) (by decide +kernel)
private theorem nj7h : nad9 2343173 2431712 5 5 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 14 0 10 0x8c46613735df0206d450035251adf8c46602b2d81f8cd5d55c3524fbd6875a5f1d34285b488b1143324dccc875a5dead24b5b55fe7183324b95389fe5cb63b74bde0045bc312495da89fe5b862978b4cbec6b4312472618a325a5307fd01f3ffee82ea44ee88a32592297aedb381b64c2ea42b6f8c1657f0daf0fd810dd542ca407f68c1656c15e50fc6f2dab82ca3e47d) (by decide +kernel)
private theorem nj7k : nad9 2431712 2506695 5 5 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 14 0 10 0x815e6b08775ce236ce1a000263fc6815e6a039a2e579d1665c00262139826268fd8e665d9877168002602ac826267f90f58eaab1c69c0025e41f839666f4babb25fe69e200025c5928396660ce5733a02537dc0025aa6a848a652531f2bdf3a882402258f42848a643da7b6f433bd6d40225741a853e6354e807669bc70fc36a558f2853e624760de6912ce5a036a539e9) (by decide +kernel)
private theorem nj7l : nad9 2506695 2584905 5 5 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 14 0 10 0x7ce27549fc2e27478d4dc002771487ce274434d4162617b2f8002752bb7dba733b6d4f35f112cd00027342e7dba72351ade3b58a13cc002715a17e96712d97f79fbb6b0440026f7147e967027a2586c1216fdc0026d8877f7e6f207cb552fde55400026b9fa7f7e6e1ae43d1689bd39000269b6d806a6d141c4ed6fe6838000267ce0806a6c0ee151c5827a51800265e53) (by decide +kernel)
private theorem nj7m : nad9 2584905 2659203 5 5 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 13 0 10 0x39bb3f8e9a2289e838826001449c173767e3201bde06bf03f8002878c7f414fa90ab3ab841295d00050bc19e829f1845ec05faacd0c000a10d47d433dbcfd71f156690d00014144b7a867a70dad3e14a2f47c00280a09f694f2d287423b845e480004fd6f9ed29e181fdfbace1ae450009f33bfe093baca1ec81d27d3960013d7317c127650dbfdbf5907ad000278fd5) (by decide +kernel)
private theorem nj7n : nad9 2659203 2674291 5 5 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 13 0 3 0x1ceea0486fa68e77e8225000a339cb99540597423dfe06ab24001460e9732a7fe7501ff51defd580028aaaa) (by decide +kernel)
private theorem nj7o : nad9 1179639 1526521 6 6 :=
  shortAgreeF (xs:=ticketRows 297991 4409 67 16 0 10 0x2591fd507a760c578fafe3092e95f12c8fe93d6480fdd1916618497251e9e31f3f5520bf608faf4ac18b7fa24f18f98e2f073ad8e5d7c60c5b33329b8bc8f2af28ac84736cb022d34a94dc5e28c4976d037fc99d811660a6b031f04898910e9fe5d52bf8b137c5818f7a9af044916f6e075fc57b52af6cbb94c05d82bf02492af92b67399957d93a3c3f303ff65fdcf154d11) (by decide +kernel)
private theorem nj7p : nad9 1526521 1560133 6 6 :=
  shortAgreeF (xs:=ticketRows 297991 4409 67 16 0 6 0x22fdfde0cce6e76648f0fb0e2f9c8917efee7b3354a76ae34f18717be4c8de5f6f6da74e384a86b0c34bd72a46f2fb4d110cdbdc51e3c61a5e642a42c3d8f0129f9e43d17230b2f077f2161eb81866b3ee52e4718597675c) (by decide +kernel)
private theorem nj7q : nad9 1560133 1615697 6 6 :=
  shortAgreeF (xs:=ticketRows 297991 4409 67 16 0 10 0x1d187ec928a297f1c66f3a62314ea0e8c3f543229a5e45c78e53118889e0005fa2ab286a56ef5242988c34f58002fce132b21681857064c46145722437e5137674a91f7bb1a5c30719b121bf1d145f542537f89d2e1822f98610f88e50a55d6304c14974c069243087c2239b8dd53d38db4ba5feeb621fbdfe5dfab87c0065d2582fd46d10fdef7d4c2812ef261a12c17dc3d) (by decide +kernel)
private theorem nj7r : nad9 1615697 1701892 6 6 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 15 0 10 0x4035db3cec7e6927ba7633f006000200a8cac8021df8d893b19d9cc0000ffd17b24cd38ba87c9cccddca00007f9e7c128edce81034e66664300003fa9e576aae3a469727032ed060001fc264ed5de49b1d21381953fbec06fd720bcb09aeb704a9a4c98b976037e6f3781e61afd6c64d2643ba80003f15bcc6cb3fefaf6a6931d8c20001f7868aaa9528e8c9d3498c9d9) (by decide +kernel)
private theorem nj7s : nad9 1701892 1758041 6 6 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 0 0 10 0x8243413af8baa2dce39a6b4d6208513e5d92f29462ce69abd3581e58d69180f002103966a9c4607009722589a98ff4e59a955b819b607fca910811b4fa6a0e9605bd97e0f526faf6d3e9a6f678143258a5ab2ef3ad4f6696ca60443a278331c0261d3d9a440780de681f9a5037b9c4f268b3920294d18f0f3de608d3c9a1274) (by decide +kernel)
private theorem nj7t : nad9 1758041 1837581 6 6 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 0 0 10 0x84d9bea25676b301d3bc7028321236c99e0c36b3294ef1be69784417eb15c8f238753b46f0c8a0fd78accc4e2dd5e8ed1b9fad83a9df9df2605405b3ac6df0e20d9b8d862548f02f4eb1b5cb48323acb1db223ca1e3a66cf4be0ba0e430b2b0ab83ce99b212b82acaadf5b17479633a06c149e09dff5c3d8a098cb4e81aec40) (by decide +kernel)
private theorem nj7u : nad9 1837581 1913561 6 6 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 0 0 10 0x875ca1efbc3e2b9543dc74cb621ca3ef941c8d4144cf71d1b1886f52b54abfa276bf3d8740d621ae874666f0b7c540f61ce833867f0394123dd494c3d073343a18ef226d1cda42554f41cae0885f8632e70aa383d43ca723c0a16d5a7b1c75e42228f29c6ffc857250e37e8a1d7c53c47143da149889f0f99cb93ccf11c2d81) (by decide +kernel)
private theorem nj7v : nad9 1913561 1981828 6 6 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 0 0 10 0x89920358cafd0de2a29e78f60e252c8d7aaadca46eca79e1c3a8904180a3324ba54429677ebc62315948a3f618d2bca59ddd5b8886808d4de37b61229076ff12213b41a7acbe24850a41da57788172ad222c2667a728a762caa1f971711aedd67ebca29d73c987b7839139075e0a93e07571a21e279e045594446fcf81d47a0) (by decide +kernel)
private theorem nj7w : nad9 1981828 2064907 6 6 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 0 0 10 0x8c4c9e9f4599c83f62c27e082a3036c0cf1c85b2370b09f64eb8bce8be2b83ea93b42bc7d1f2e2e1adc840b72cced8af1f26828b3e9ec9933cd2f0a2b47c14e62bdcc1810f3a2d0ecad1ee3f08aaf469bbc49be2ef2ac7b0a9e299fb5b3d78cd7864ab1ea15e8a208317a7694c3552a47a00562764fa06ccc1b7b34a91e5ecc) (by decide +kernel)
private theorem nj7x : nad9 2064907 2135266 6 6 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 0 0 10 0x8e98b085860ce99d6190825386396ee081362ac837c642078378e1efe19eaceabd3018a816e32378a3bd3c6c6609ec62a03ee28da5e306ec66c48fe1908088de35c11d4ca425ec62c642008bc8d3a63380e908a3472ce7fbd02340c3939bd76754ecb39fd5c58ccb880bdb5376f2d2c87ef12632303f1c47c3d2a44b21f9f2a) (by decide +kernel)
private theorem nj7y : nad9 2135266 2221688 6 6 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 0 0 10 0x916bf38b02a179d521b88799de449e926fb31fe26206e21c6b990e32f4a7dc6f11e21b0869bee425503a96f860edb86c2182b4904727c7c562311aa1a88579b63fe5e64a60df6818c6a213a268fab6bb443af378f21a084577e3d9be8c2fe75d17f06820f5a08f21c702a49fbfafe1988355823b75927ee7f5bcae46620b521) (by decide +kernel)
private theorem nj7z : nad9 2221688 2294851 6 6 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 0 0 10 0x93d2e29fdcf4170960948c110a4e64808e1ade225902522e8ec9362af96ee3f1dac81ce8b36564cb65d9fcaf8620e873a2b54892f887ac8c4e5b3cd1cc8a73ee4af0179b7f434df4c73228135927f76d9d6d933dce1c68995be48e9a46a0f1305a1471a245b191f59851613c557791be8897ce46c3a87768708ce586fa20635) (by decide +kernel)
private theorem nj7A : nad9 2294851 2379485 6 6 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 0 0 10 0x9694ecf26708b4a1c0ba913b725929e7337555d41dc2ea42c4396000e72401697a010b29026aa56d889d1571e9f7b02ca3e711956c1ad3176a837840aa8f11e254882c216ae4c33f82aa3a1df94d86741c85f4b4540a28dfd1a525b0674e89496d9828a3608594558b8fed652576409a8d07125050ef7f8394b28b026a32303) (by decide +kernel)
private theorem nj7B : nad9 2379485 2459472 6 6 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 0 0 10 0x993aa38f982b098590e0961d3e640397dc30723815438256cd398c6ec67e97c63f1e0da95495a62156eb271a6139f436a5341198433db6b72b4bd350d294572e600561cb3769b255434a4f78697bfc018b2f5522100cc9365025dd4ec314807c62583324b6a7972a0ba2ea6eda11f0c292503a5b7d9680589f3693030a47175) (by decide +kernel)
private theorem nj7C : nad9 2459472 2535752 6 6 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 0 0 10 0x9bb59e2a534b130780009ac51e6dd6582b4d2cec4b00026937b9b35efbb80714040a00099d6be6bd7f7a4e07ef13a0002657e39ab6174c65cd01f4400098e85e69da498321570a35400261c4b9a36c22e187d898ee00097f9fe67dbf4fd0232d28e00025e0b399b799e2305fd8779000970b9e65dfade7c325f0b2c0025a51b) (by decide +kernel)
private theorem nj7D : nad9 2535752 2612032 6 6 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 0 0 10 0x9e374b7f66566bfdd0009f6cfe77db53a382f6e55fc0027bd739db6c08670d6a20b60009e7e9e75d97f65b77662f20002781db9d360a304637c43cb0009d903e73d85a77205bb9808002746439cb5d6fc93ac9ae520009ca1de71d689b97fa915aa000270aab9c35cfd8f19a7f4220009bb37e6fd6c5c2b30d319680026cf13) (by decide +kernel)
private theorem nj7G : nad9 2612032 2674291 6 6 :=
  shortAgreeF (xs:=ticketRows 297991 4409 68 0 0 10 0xa048899d05900c55d000a339ca8090ac62b9e08b7940028bde39fffd00190d426305000a2b5527f3521ae35b8f2b580028963b9f9ac779b1f256680000a1fc867d86f0024c7ab58a00028650f9f2927ef2f343db58000a12bf27bc1944138a05c648002830ea9eb8020efc5607aab000a05b5e79df34299d3ef23840027f90b) (by decide +kernel)
theorem nBy9 : LocalPlan 590 9 6 := ⟨298000,113164,1911096,4409,52106961497148929265716,ngx1,((((((nj5V.join nj5W).join (nj6h.join nj6i)).join ((nj6C.join nj6D).join (nj6X.join nj6Y))).join (((nj7i.join nj7j).join (nj7E.join nj7F)).join ((nj7H.join nj7I).join nj7J))).stack (((((nj7K.join nj7L).join (nj7M.join nj7N)).join ((nj5X.join nj5Y).join (nj5Z.join nj50))).join (((nj51.join nj52).join (nj53.join nj54)).join ((nj55.join nj56).join (nj57.join nj58)))).stack ((((nj59.join nj6a).join (nj6b.join nj6c)).join ((nj6d.join nj6e).join (nj6f.join nj6g))).join (((nj6j.join nj6k).join (nj6l.join nj6m)).join ((nj6n.join nj6o).join ((nj6p.join nj6q).join nj6r)))))).stack ((((((nj6s.join nj6t).join (nj6u.join nj6v)).join ((nj6w.join nj6x).join (nj6y.join nj6z))).join (((nj6A.join nj6B).join (nj6E.join nj6F)).join ((nj6G.join nj6H).join ((nj6I.join nj6J).join nj6K)))).stack ((((nj6L.join nj6M).join (nj6N.join nj6O)).join ((nj6P.join nj6Q).join (nj6R.join nj6S))).join (((nj6T.join nj6U).join (nj6V.join nj6W)).join ((nj6Z.join nj60).join ((nj61.join nj62).join nj63))))).stack (((((nj64.join nj65).join (nj66.join nj67)).join ((nj68.join nj69).join (nj7a.join nj7b))).join (((nj7c.join nj7d).join (nj7e.join nj7f)).join ((nj7g.join nj7h).join ((nj7k.join nj7l).join (nj7m.join nj7n))))).stack ((((nj7o.join nj7p).join (nj7q.join nj7r)).join ((nj7s.join nj7t).join (nj7u.join nj7v))).join (((nj7w.join nj7x).join (nj7y.join nj7z)).join ((nj7A.join nj7B).join ((nj7C.join nj7D).join nj7G)))))))⟩
end
section
private def nr20 : List Node := unpackNodes 1 0 11 20 64 1 15322328 0x119a1d230df6d0e829d8b2bb8a333918db0f0e8c6d66074c39d0c8c8597091834cbe39da5c5dd240fc948c4cec9572661a8749f75ba463db96c8b001ae000f236d231d9f4246174f89d145297576e15d52315f01dd10adc28e96a09c918ccbc92304fb4473a7430ba45e4539186ce30ae88d810e8aa8b248c5010e9183d3d474876bc4e88e65d9d11be383a235ed074467da8e800070000190e23a23025a7445c4b8e88b0739d1150583a227f067444b9a8e888e879d110b743a21f33a74439e28e886aa01d10c2c13a216024744274d8e8845171d106cf73a20000074400000e8800001d1000003a2000007448627ce8909459d0 (unpackNodes 1 501 12 21 43 41943 29069645 0x317e3d5d98b869aebc59da575e2c3d2bb3152b75d78a3aeaebc4fefd76625c8ebaf1206b5d7888c7aebc4186d7661e0f2baf0de035d786748aecc2d24575e13a8abaf0886b5d98343baebc12a0575e0538ebaf00a515d97ef48aebbecd0575df0f8ebb2f4e795d7789d5aebbb59b5765d11b6baee36a15d76ed01aebb5d5957659f486bad64d86aec93d2d48d0e8b90731d69b4e9523f7091856f892b91cfa30e92403952311dc2e91600000000 ([]))
private theorem ngv6 : LocalCard 590 10 6 361000 139815 2014380 4819 121530355400057657668769 := by
  have hp : localPageMix 590 10 6 361000 139815 2014380 4819 0 15322038 nr20=true := by decide +kernel
  refine localRapidCard19 hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private abbrev naf9 := ShortCoverage 590 10 6 361000 139815 139815 139815 6 6 2014380 4819 121530355400057657668769
private theorem nj1m : naf9 1310710 1599790 0 0 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 16 0 10 0x21c462fd094b27295bcaaf544c3496c28845b356a8d2a5e86deea4982e0885108af53cf2a8265eff4d492ffd710b6315096c686da2446edc5a5f3d9e16c627a4b6ed48acf12cd8b4bc828c14cc4a71c5669f4a112171297513b8d2887ad80f66d29991a361e2d520120510bb361279ca511277c2a57a2f240a21481461553ddffbe5854acdea4c0c4234a4ffd3ae89ca436c154eec) (by decide +kernel)
private theorem nj1n : naf9 1599790 1717128 0 0 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 16 0 6 0x1ee5a4158a6461148da2ab5a0d19c3bdcb47d96645062355a546b419f0fe82b08f0c5e13c6f087f81d63335ceb0a671b8c47cf89bd3690cab264a58e14ce34938220003683da5564c736d4388c641609cb0ef4e662aa898a451) (by decide +kernel)
private theorem nj1H : naf9 1717128 1861636 0 0 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 15 0 10 0xf91b2b5f361dd9d2498b195c71a00fe46ca8ad94d920e74f442571c28dcfcbb28f435ce8cf083aaa9486fa6d7f2ec9f09a5cfe1081e6ce521baa8efce5268f35bd45271fcbf9386dad9ff3949601c3d49cc56d5d64e1b3344fced2471b460c0354a0d09286bec87f3b48e09827a1c7c853c24a1ac93bfbad229878c3baf274577ade6a5d53eeb48689c210a851fc19ab79a656e) (by decide +kernel)
private theorem nj1I : naf9 1861636 2006196 0 0 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 15 0 10 0xec99361c5457cb03ecac77f07a72cfb264d3d01d7414119c021fc1e5f82ed0933ca355df2f56c1da7e0788947b424cb10b22cae9c3da29f81debedd6a531c543846e6bc149e7cc76d6235a94c3732b85eb0396949f31d852fea752ff46f8e91db738ca976755357a9d4bb8f20ec75d675b0a5d9d1d93eb0b2dd15a238afc96274968739947ac2cb26dc80826485de925a1ca72a) (by decide +kernel)
private theorem nj11 : naf9 2006196 2154521 0 0 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 15 0 10 0xd4494129a661848ef700869a8380635125001b6ba0ce734f881a6a0a3dddda53ee1aa5bd0908f93e68a819e877694f7821d6581264a64da2a03217dc573ce2caa18d3cb9ef08207ff233715cef6de39fcb933e2e6081fc702ece13acc00fbe170758c08167e45dfb384e683a95209438c5ae059f5446eaf13873070857158ad0a8047c5c57abc4dd23d94282784c232011ed9e4) (by decide +kernel)
private theorem nj12 : naf9 2154521 2301006 0 0 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 15 0 10 0xd13b4c103483464c7be4d5588c713744ed2c4c5cb70a73728115622e799cfdb4a19c15cd6a31625f6de8acb973f6d24571798408a26cadb7a27e31dfd7480b35dee93298bea6d28925f77f5d1b92ecffa7876724db4a20d42ddad45bbb5e79ad765ee16c087441b76b51258e892fd68f2b6db02194cbdeeb436ec449d55b34e826ae85623f7bad092b056374305afc1aba11c54) (by decide +kernel)
private theorem nj2l : naf9 2301006 2452791 0 0 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 15 0 10 0xcac55761b7aab1939affb5b095b4db2b1558f75b912f777f5956c2531eccceb551675ba4b68671e959e93da8733ad4fd2abff0a4511a3d67a4bb57ce7552cf9323e9735565758c92003339d546ba8512812cc8129632444c2d29b508b7b8ed4d61ed2357a9025df4a6d3dafa104a9d9825a95ea3ce2dcfa54e4d068481a78373e5688e4b8b3e9534bbf8e431cafebc15a235798) (by decide +kernel)
private theorem nj2m : naf9 2452791 2605884 0 0 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 15 0 10 0xbc5762bc3dc6b8a30f96d4809f0ceef15d868c0d66e79786fdd202789c8bc5f6086ee2f32d99e07a46c9d4152f17d7d1b43da75fd20fd91b270eacb56d5e06d0e2fb52eb04245a9b340ed5b573223fb42396b06e116a68b5bb6ef5b88da40026f20c9d4489926cadbbd69bdffda9a622be3512260f55bb2b5954d402bdbe123d743a9753e2ecad61701f46d208b289d0ea5a117) (by decide +kernel)
private theorem nj2n : naf9 2605884 2763987 0 0 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 15 0 10 0xafa96e787e63b66f18d04362a8b34abea5b4f646a4779bfe858d8a9ec31b2f36bff494c9ac5ea1eb34ca6ae3ecbcdab1279e210f8b72a0d3296aeeac09698b721e01daf767833aa4a932b025a14f21471c7a3bde4cea8e9abbb7367178fca95e7f943a326a2a426edcd980c370b31d114050c9a86f96bc8b64f4e3db6d692bcb2492a0d88af22d8f692aea7b6782b1d24a7fcaf) (by decide +kernel)
private theorem nj2o : naf9 2763987 2852577 0 0 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 15 0 5 0x2cd6dd36c06ec614386798002b86e0b1e7731579c4b1e79cdf9378ac6feec79dc8152d5bc5afb3c34de2ae508b08b70f5c20cd6d063c99376aab856c22dbee2120137d1be134ddaa6d74) (by decide +kernel)
private theorem nj2p : naf9 1310710 1569935 1 1 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 16 0 10 0x229f22b750bb617319c45151cbfa47440d4542a8a0492a4724231597cee8881a89f0a9bfc4c7491d162b2f25571d7d12b253bf261be8aadc4e5d59ba3afa220bb906d185317c189cb7f6848d8c3d53cccf3cccb38030e16a73192aa8600738afbb42faba6122befe927e1095ce492566c8c6aac1455af0e4fc21139a4886f468c755828aa1dace2441f63b93fec49289df68951ba7) (by decide +kernel)
private theorem nj2q : naf9 1569935 1677609 1 1 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 16 0 7 0x10a251db324f181e34a7a7abc6664a2144a38ad5fc9a5aaf3f23578ca8d7c3f5c6bdf25a1bc2757b96ab190a3687eb8ce202e90d535454255631955d114b188fea1c47e72e28ca9c622c9a22962f004c5b7a18a7247538c2956c53e459bc5c8df66e4003aa3981a34) (by decide +kernel)
private theorem nj2r : naf9 1677609 1814469 1 1 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 15 0 10 0xf90127e07a3d1f23f1b4693c6ebf13e4049b23411b78bf10d664f1b760ee65325b7bfe4009330d1792a6cf163994c9301180cce75654a64a9b090cfd7523c25d2f566d7167d9206b56fff5d48bf6ad937b708070e481aacb5fa79223be6763a800cc5ead86a0eafe9e484b9279b941a43456b61a4cf3f8ed201f21e3004a67d7aaca6858efe3b47bb2875bbe860f1dab299d7b2) (by decide +kernel)
private theorem nj2s : naf9 1814469 1956782 1 1 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 15 0 10 0xe91f327a888fc8da9b4117d4776eb7a47cc62d715c965491335f51da9f8e84f30a8d37defbe63c1b97875e10fa13cbecc6d6440c1253525e1d468ee6972ebc118f74877b94596a7453679a5cb6941bf3c2efe8ee25a9cdc0ae9e52c8adf45603ddb84695c728cefa794add48c8879cca7baa571c6a6cf9e32a58d6d442589975594e70c677e78ca472a37fe852ce046539bf0b1) (by decide +kernel)
private theorem nj2t : naf9 1956782 2102674 1 1 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 15 0 10 0xd7e53d639768c9cea9fd58208056475f94f1d7ed1065d679666081fe567da5b3b85c9bc235723a3e8147ed4f7696ce9de20c888e1e2b52051f7e32e46739643f58fd5af20fe8067d1c9b919ce0c5924ecc9f83d1a019f083ee3b136fcb330c2b1b217d7f27b25578ec4d72beda4f12bb0ca9fc9e8a6de8553496fae7f5f6fe7657e2792e13a154ce2357b9f9ea6e721f89e1399) (by decide +kernel)
private theorem nj2u : naf9 2102674 2251785 1 1 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 15 0 10 0xca5b48702ad5769ac68616d0897023296d1d13e477bf83417d5b4221f14ccf746178c699e4aebc4a6be87887f33dd13b7a9a13a269be89afa1a52bc69f43c4cfcc2a34142476ac85a0db1a7d0a73a341b3fdd30bdab212b42d7fb417007b67fb5a739169a83b9375fed01aa0f29f036ed621a6a0b81ed0c33f66bcbca577de15768a8207bf430cf9889f587cdde0be5a2a04bc0) (by decide +kernel)
private theorem nj2v : naf9 2251785 2398564 1 1 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 15 0 10 0xb9bb53536fba7d176980058c92658ee6ed48bb8a5980d5f0ad963245d63c9055105be65875f8ddc057a90858b24153f877700a927172415ea3e562b7d74ec2578a86e719d445688ea586df5d368157134b0ed795d5a236d61c9a74c7a33fcb36a7ec745588cc583269d2de8c2f112f7e47fd5622fc0acab94a7ffb819906d68086e08b1ad32ae525e495c0fc8055a49b822915e) (by decide +kernel)
private theorem nj2w : naf9 2398564 2543529 1 1 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 15 0 10 0xb63d5e15b36dea9c79ed94589b3ea2d8f573db9ac383d841b0916269498af095bd983a0db1adf88644699661ebc256af143467eee6d95d11a61e77bd3f599bdf034440590f1436978d9af4fd627ed3a8a9e1aadb10da5aee6bc6157a92d5c7691df2695ae95e996f1855a9a172b86607d9cd6ba545e5bbdb55a1651795731b5545a0944592ef6d51ef4e234ea45d1a16824d564) (by decide +kernel)
private theorem nj2x : naf9 2543529 2694734 1 1 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 15 0 10 0xb2596951e7bf7374645b6338a47936c965a0d2e60fb90fed07cce28e33db1896716eb57cab4c982f326a2a0b2c62597ece7af275039dd4c9a86d1cb08d64e537e5fb4329f8f48ea0c82ec2358f07910efd866847d23a7f6fbafa7629cb4ae3c89acb1c47c9eefaabe9d85ee5e6188f341f951f2780daaebf60584e8b7299df1d746a9d1726bafd7ce073f6f8c67b1391aa70ab9) (by decide +kernel)
private theorem nj2y : naf9 2694734 2852577 1 1 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 15 0 9 0x2a0ddd37d21bc79377fd60002b86e0a73372e1bb7db0f110d06384ac429e9ccdc70de16f9c91f0f98e12ad683aa8570a1037c50f7ff7ca372aa717eaa15be10c7a3a0c5e2fe4dcaa623ba7d36e64da7f568d60da4360a8a05e9f4db48383d14b0893448d829e5a5a3636bdaf28445ba0940434aa68cca8d8daa60f0a791457eb24d2a960c0) (by decide +kernel)
private theorem nj1o : naf9 1310710 1567048 2 2 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 16 0 10 0x2326e2b1f65c94ab71bd658acbf4a3c64dc52e5099f219946f2b1597bde88b9e89f13f9f15208042f6262f2511266312a6a3e1d40b90c24c445d4dca55ee1fa4fcd8ef781b35f870b601ecbe2c327db2fa3c7916b0b0b9618019be085831188d94e981246132b87c7405508e73c1dee5e7ff95c10554eee80aa10c25c9a0b7c9f1ab820a9bd8d1a8c1f6c05b23b440202f65151ba7) (by decide +kernel)
private theorem nj1p : naf9 1567048 1648240 2 2 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 16 0 6 0x21be2370dc801ad3504a87554c9337c37c4697be4f61425f9dd2aa98e97285408c9c28f8590499c6e54d3158e90a811832ae88eaae1fa9ba9a61d8f6307e2e51de10e32e67643520c2003460fc596455fef4bbdaec6a41814a7) (by decide +kernel)
private theorem nj1q : naf9 1648240 1794629 2 2 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 16 0 10 0x1cf7a4ce4ab2b93b586be526cdb1223a5449585598befbe5a3a24a1b29fc74a89238862c5f132549ac9435efeafc232388d3803541c2b07adc6b17b5f84645854637a31ff33675b8d4ef3befec87ed7b72ad998f056b49a75e17dfd908cd239d67e579b8d693490470e0b2031e67f64c84d911acc6869961c163e0ecae007f9051d3598ceeb443144776b195c84cf9ef32af19a06a) (by decide +kernel)
private theorem nj1r : naf9 1794629 1923004 2 2 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 15 0 8 0xe37f300bf53e06b4c6dbf970755eef8dfcbc71fba7d9c56e2c65c1d2742f2772e28191a183f0fd5f96873db23c9dcb462bef6f360623f65a1cbf62e36b2c0a044a2cf2a2602956721fefc5fca79f41875b4bc951e519c192ef17f28b3fc37abbb65db19466f67779ef49e091b3856de231fa4d9b9a8c) (by decide +kernel)
private theorem nj1s : naf9 1923004 2066050 2 2 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 15 0 10 0xcf613aa4d3b92acf5a30280a7e1a073d84e676b86d2f4ca625a029f50d3dffb38910c67b543a3bab7fe7c6c977fecdd98d4a35e787663dff9eddcccf9d363d3d80c7623f0357ea7a81cb3e74d44ed904dfaefc85dfa9e6319d32333e8df2144a9612a47d87896ff4c8ccb867849acc91c8e5f61def37e35131d7031e1007d12f87ca76e2bb8d44c3b838d58e7813899f29d8835) (by decide +kernel)
private theorem nj1t : naf9 2066050 2205506 2 2 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 15 0 10 0xcd7744f96ef61c26c052d6b4869d0735dd0f62a33c1e975a31dad216bd0bea742b92b15959ac8bde6a284c17afa9d0665a75b8d436df25a8a0f4edc70140775cdbcfb6a1e4569082e5ef1c04fde3601af7beec1bda42084a4c9613e7a122ecb3729eea688813f372584f661f2b663b406a8da22020d5d0453cb6e07091c84584a81a7fc7774114eebc4e6aac8070376069fbc2f) (by decide +kernel)
private theorem nj1u : naf9 2205506 2345789 2 2 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 15 0 10 0xb2194f6988b3d6b97ec9f56c8f2cf2c865393806991441f97415b2390b9bf514d307ba300af2369655c8d58dafd4530d979757c219c84957232233c3ef4b47f1a63e67b025e6e48bb8c30fbd291d93da89d0d64e9b922ba2dbef349451b895114872006d48a18aafbcd21172f3cebf95ef79b5225227cdd34740c60ef8f3ce9946c6887893374d1877e291e18dc0919b1a1e2b3) (by decide +kernel)
private theorem nj1v : naf9 2345789 2491365 2 2 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 15 0 10 0xb09d5a3d068d1df266f0d438980f92c275649f787521f2eae750e25ca4cb12b581ba6317ba47ab955b09642cec4ad5c7ead5e2c2e6d4ed6c255d81b9e5561ed5729cbd583bf5a294a93ae79554010299ae762cdb968a4efcbb91553de648d6404af66459092d522e4554b04f24ec2baa4e0964247ac5be7b51a048dc0285fbd4657e91010af9ed420f60ea621d02c015fa405bf) (by decide +kernel)
private theorem nj1w : naf9 2491365 2645260 2 2 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 15 0 10 0xa49b65bdfc2b333662f6e490a1742e926d929529bc82a970c6d24282459a435638c4edb2a33fd9a64829fae9e90d589d89e268488f66a120a7b2f5a3ad615d5f13cd98ea6854729de90e8eb58085d396ef6afa2051ca73978a3f55ee250ce31373f88d45e9be2b28fd576a00b80dd709ead517a6b7e1b1035c69ad33c8a8ac08244a99dc56c40d6d4ce6fadbd0d784d12a63d7d) (by decide +kernel)
private theorem nj1x : naf9 2645260 2800830 2 2 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 15 0 10 0x9dff7144626f0087de73c376aaf2f677fdc0cc1282a26f1f34cddaa84ee98a36f1edc1d6658834ba364a9347e628db79aa5d596d030f64d92a0d5798396cad055b8c66fccc8350a7363e60e5addbf32adaa0f94d0d4298dc7a05f6a3e3eddb8a1b1d2b342a537fe817da429690371d7c32d0d0a90e37a4f967d3c75ff15d27cbf32aa339be93e59b0c9f08683c0099ccaa895bd) (by decide +kernel)
private theorem nj1y : naf9 2800830 2852577 2 2 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 15 0 3 0x26f9dd38b70612b91bbb68002b86e09aa773596a2ca35cf85de012acc0866a9dc94bb29eaa4edb6c804aaf66f) (by decide +kernel)
private theorem nj1z : naf9 1310710 1534366 3 3 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 16 0 10 0x2501a26329f5652337d90f888bb4cecacbc426513832f5cb895f0d16e7829597877943c1aede48760e1a2d218b3a510d4730033ee57d2e8c2458e82274a217a4fe6b8b23f9daf848af67754d342955c691bac037ffb04959fd4acdc845679a431ab44ef36042a8f6d59b90842eaa10b5cd654dc0854c6bed8320fa5beee854f3965d810a8dd3d80b41ec711e57bce505db60151382) (by decide +kernel)
private theorem nj1A : naf9 1534366 1623256 3 3 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 16 0 8 0x87828cd92b7111902f616d4c3189af0f0518b4c642340e2d0c5a986241be3cce2f66dec62cc5453db51cc2e03c799c5ba9780eee90824d2a398321a90e58b102fc706242ee9dd4130105b21cb158e17ecbc1cc0296a825fa6be47ea29f978a204195a60d89cbe598c8fd45030e2b7da3d1d10b13979a67) (by decide +kernel)
private theorem nj1B : naf9 1623256 1756262 3 3 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 16 0 10 0x1f4ca47404116808fec439260d6632be9948b97e8848941753de4c1aa5b57dd991166c3a9f981a9c256834fe08fbb32152cde7b8eb32bf5ad0694b35fe6240ed92d756e73ee1758cd134abfcc47d569df9dbbd06162b199eba0878b8f1782096da1bd93ad5c3361570f171d0f1adbaaa839071ab865d6da23d637dbf615e7412bc8b550c9d60c47ac6b3dce6afc89a1086aa18ffcc) (by decide +kernel)
private theorem nj1C : naf9 1756262 1892447 3 3 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 15 0 10 0xdd4f2dc1e4e46167696d195e73817b753cb2dce93c3dee24d9e579ca9f6ed4d2ba79749c155aa2d395471ce3bb534aa7905cddf28646aa551c3d26f0a729924f0537e95b3de946701afbc29ca229affb476514576519bd056e7712782d186e383bcea39346e67bb9dc499ef272789b16f3864d1b6386ea4d25740488737641d859266cb47ba934922de5b0b84665736499afcc2) (by decide +kernel)
private theorem nj1D : naf9 1892447 2021454 3 3 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 15 0 10 0xcf313750e77e77ae25f2b7f47b61373cc4d8d1b96f5ffe5b1ddfd1e9dbad6b93514d799820e0c1fd7e0798c9f5ae4d06388b9168c1e6edf81e2f16d907331c719816a29f4177d677ec17641cc885abce0f84823f1f59dc6f4db9331268743e0251171d7c2764b8f6e4cc179df3ad7e5552ddf09d693cdc4d2f9910cf9c2fd6ded96a74fe537134bab9164c0c1d7dec25a9d0ff9) (by decide +kernel)
private theorem nj1E : naf9 2021454 2159688 3 3 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 15 0 10 0xb54341991e3e51b49266869883d11ed50d020b3f9160d983319a620ba9fc1933f6a6926816fa28fa6868203db064cf9cfa8d81c1055d9da1a04db6c3873d8595c87ff251f9181c8069d70e1cf2228554954273482071fe735c4b53b895fa01080ef67a80e7ecfd312d4ea37caf52f1b9d7ea039f80b4d2f9398e00e8be8c45f7c8047d35cf4be4e1c25f5eccada2a9e011f12e0) (by decide +kernel)
private theorem nj1F : naf9 2159688 2299913 3 3 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 15 0 10 0xb02d4c0998a303f061f155508c6022c0b52c5db5f6c3534f7155422e595b0bf4a285d78707d00b796d88acc86c2fd24be642eb50ab4769b62280aeb0b34834ef4d6d1a80dd56ca8938eac2cd1c69d447b6956cee5b2a21492be0545fb8330830110e3c6ba876ba6f815138affe3365042439aea1a141be6b43c82831e2cd286d96a8859e62f9ad0abffaefe6e095705aa212df0) (by decide +kernel)
private theorem nj1G : naf9 2299913 2445208 3 3 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 15 0 10 0xa40f56dcaf48d95885ee85a6953e5e903d57171a84cee69f97969a516d6ac4354ab2306ca6f4f2a1596937852b10d4e57fc09aa8289e5965a4a553ad6f527ded9ab71f92b4558491b246b5bd45a56c24b3080b0e5612433d0ad37505450c222fab28815728fec3ab4dd3d03a966c805733695ca3c24da6134e2e37a464085c4405648e262e984d347314e9544ef9799592350ca) (by decide +kernel)
private theorem nj1J : naf9 2445208 2592200 3 3 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 15 0 10 0x942761c0b2bcb00b518724749e371e509d8235b21f7ad808d3d1d274eee97075f57863be03637aa04629c40525c1d789b25cd11ce238cd18a6d13b9e575cf2a5774a30df71344c9a4986795d6f91de830eae012ad13265a839d235ad5ab33f40a6afaf442988a96748d6723cf04b32c75d3110a5eac7a0cb58c93f4fb184f00105a896cba6832d5f4c133258ebc52f56a258140) (by decide +kernel)
private theorem nj1K : naf9 2592200 2740018 3 3 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 15 0 10 0x87d56cb83afdc76170e5734ea73cc61f55ae2addb200a727858d3a991548b2b6a5bd5444aba5747633ea54dda2cada4c35c5917a315d98cfa91599935168047a49c6062e9e132aa35eee4d459bed4eaa658625f4ccaa8a0bd9d6565ffbf4434448cb57496a1a6fe759593c2e58a539ea6d6125a832c1937f63df7f3f02d8918044849fef0e4dfd8b46602c71934ff692127c4c5) (by decide +kernel)
private theorem nj1L : naf9 2740018 2852577 3 3 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 15 0 7 0x2271dd39897f1ae5d886e8002b86e0884373a77e01649fc9a3900aad02ae210dca4732b7f5df9508802ab03a987bd717934db8801431d4376ab1a9e1ef5c1271df18b3dcdad0ddaa88ca87c36f169b8ba25e053cb362a92bb21f0db7a1e8454e0cde544d8aa0d0f) (by decide +kernel)
private theorem nj1M : naf9 1310710 1545354 4 4 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 16 0 10 0x2894627d7175360e7edb77884bca44d128c4b11f3d40cec0386710975874a98f88cb82828498eb586e1a2e38bd531f1010019b0eaed5c36c345b310ad27e1d01957d404330129848b3e12de24c2dcda36b2ee65deaf0495dbecbc49851f6f1220593ac8a6092b37ab87f109051a84c8706190fc06556efb0fe210d859bc22cd60e9980ca9dd9e34941f4c13cf9464b418f57951ba7) (by decide +kernel)
private theorem nj1N : naf9 1545354 1622748 4 4 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 16 0 8 0x90fc8cd47844ccbaea1c854b3185b721f918b39f56e12d33c1ca96624022589e2f77599c1f39ab811510c2e9a4b13c5c28a4e4de0c7ec0ea218383d99a68b2b4e4276c44c34a54030268d334d15c8e6542abc9139ea805fd6d2766e2a79a8e568219007b894bec10cecdc5258c32b3a6cf063b1297b655) (by decide +kernel)
private theorem nj1O : naf9 1622748 1748937 4 4 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 16 0 10 0x1ef9e46487a0a697a2f2175a4d57e43df3c899b865315d9c925ab49a897b7f1390d36016ead6b4d0cd6534c65afe2720cfe2312f00cba1eaca68dd9e06463feb8d0a5bf86d14757cd05d040c8c7c020b07a36675ec2af99d999863b8f041f9205627a043559334f230c771cf0f2fa7765ca141ab265b9922c9637ae8cd2820d05a13548c9a9b4592c6b07064d4f1785d9ea918fc09) (by decide +kernel)
private theorem nj1P : naf9 1748937 1879581 4 4 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 15 0 10 0xd62b2cceceb3ab16a593e95072b87358acaf0a456915d00500a541c7794da9b2ab71df411d6d03eb94271042f6a6ca6b2532d46936f59e509c0a83e13528a16544244826e879386f4feb84d49e647e4490d314bde4e1b9d72eba5268efd77c204f1c749286d9ba7ae94969186eb0b46985c64a1b3670f24524b9845d67ec9cccc91c6c17dbc9148faafcadf42d5814a471adadf) (by decide +kernel)
private theorem nj1Q : naf9 1879581 2003548 4 4 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 15 0 10 0xc27736003441da10f43ec7e47a496f09dcd3fe7d1412bd0071df91e5d84bf7b33ff96d53cf1252837d678a2b2fdeccc02cf995a87e7da9f59df3d5c9ff320041ae744510b777ca76fbf727fcc47939e48748cc835f29d9005cddd3044278e77214ffa996c7584333774bdd80a93d1187b7265b1d374cd2bf2ea5b0014143f7e6096274362f4afcb6ee21c87663a73f2589cddd4) (by decide +kernel)
private theorem nj1R : naf9 2003548 2136762 4 4 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 15 0 10 0xa40b3febdfa8738b65c6f688826ae6902cfbd6d49c5f8fef73da2206786af013e0a889b714ab539081a80d14ebc04f4a413d5c1213b6d606a006d0b0e13c47004377d6ef6aa8127f6536c384ed1d1f37883b095b2049fa54ab5573a44dd3d69a8988e98047dc51ad55ce518aaa3a42d48db6011f3d43be3d38455a65caa1224f37f87c24fef8f4dc8f2457a8f51fa8dfe1ecdcd) (by decide +kernel)
private theorem nj1S : naf9 2136762 2280525 4 4 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 15 0 10 0x99254aa8c7625ba0e1d096d88b3132649526beaf79b898a3c2db62299e79a5748b60d53dfa8012c96cc899e06695d1e6cc2596d8dc0565b3222de8a483467d3d78ddb0909dd6bc87d13e920d1590ab5f1a8b98a15af21bab6a4934449753fe0dacf3c36aa860476924d0cc654afe5e5b8f4daaa14784a30342191572e337063b769c8437ae8c0d040a950530d7119bda720d452) (by decide +kernel)
private theorem nj1T : naf9 2280525 2422440 4 4 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 15 0 10 0x90c755285860332288b4f59893da9e431d504b431fd7137e8456624bdf58d8952fb1d594aa60f7e958692150e3625479d931cd20f7435961a44c91926f50d14fd5a131eac53574904f7e49bd3ef8845b2ab5160015d23db2d95814eaa058c6105ef4d05688e89ee56053663ef157546599615a2369c998174c86532fdb6e085a45548cc45e605d2e51940675359e0c95522feb2) (by decide +kernel)
private theorem nj1U : naf9 2422440 2569728 4 4 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 15 0 10 0x7b4d6014a2194455063624649cd7fded357b8ad17dad08c8c091926f7377f835daf5b058ff5407ae4549ae1bdfe0d71fcd09fd29545fe1152679a77dcf5b4e574e1c3635b1143e98eb7df73d6905c227b99620c6d0fa6031187095933fcb27d31564da42e972d0a1c256115b0b3214f72aa90ba599a787c15759dd9580feafda15a895a02e1f05590a22d4df2c978c16a252f59) (by decide +kernel)
private theorem nj1V : naf9 2569728 2721406 4 4 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 14 0 10 0x37f7b5ab7893e71ed56b41a3530cfbbfbda8ae7696925e41838d1a948b1efeed1fcda2f2cd4794e86654857277f767d47ac3bd1cb6015332a33463cbcb354fb09875e4e04c18f511e97e5e596874f33377ea02acc7a8585cfbf2c939489fadc3c60e0915410b6fdf9638ebe3283e6d499148a9fa9fbd2ab13eccbc6b8247e0e23c4f671fe955852936e0dbe68df6d1e2774c7) (by decide +kernel)
private theorem nj1W : naf9 2721406 2852577 4 4 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 14 0 8 0xdfb6e9d150fe84e5c3cb00015c3706e35732f19e606d0a1d47000ac976775eb914f3e14d4a7b5e91bb55d3abbaf5c47b6b6ac8db5daf4ddaab3c2dd8ae026b2d2febb146e26d553ed7eec56ee466c7d75db310236aa8ff8f7adb6d9cbfbe8a6bdd0c1ab54042dbd6db217aa7729f3009ccd5a9c44a) (by decide +kernel)
private theorem nj1X : naf9 1310710 1585937 5 5 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 16 0 10 0x2bc4e2dd44b376866e5047500c19885999c58d52ac018b6fe8faa0180de3b3338ada033d272147e10d402fe5b56d811533c3523cf96acc6c3e5f5f42db022904a642ca5ed9de387cbd9e25e9fc4f2b613f0f687dd9b0d978fb7bd3f895813ca64ccdb14b61b2eac1391cf118b1737a62f93114c2a5c716f7b0a1d163c2df1dae625b838b4145f111c2ae95ed76360038e74415b576) (by decide +kernel)
private theorem nj1Y : naf9 1585937 1672772 5 5 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 16 0 7 0x124731d65bbd89cb7fa3beaae66190e48e638cf3be26965a97d155cca8feca0bc6d9bac1ed81c438fea6991db794178d3494a868f924c26d4d31d2e34c11196253aac4e5b9802a8e62d4ae9822310485be116d6bf5951cc435a5789c5e735e8de433aca4aa018583c) (by decide +kernel)
private theorem nj1Z : naf9 1672772 1780033 5 5 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 16 0 10 0x1dece4acfe3a4159e48857240d94a03bd9c92665ef620a9ae926481afe60745891e65807bf0d6b45a48935a6fee8b12327e1d82ffb4ebd69126ac4c9e742450bb871ee4cec4a1598d47723ce8487717a2b9f99fd4b6b31a6c97817e9097bfca02d9b6923d6134949302fd204e8803895456bc2ac26872320eda3ed73f4cb9bd4d4e1570cf767c1db479aff304b7bdff62aae19ba89) (by decide +kernel)
private theorem nj10 : naf9 1780033 1912393 5 5 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 15 0 10 0xb03f2f4dc18c6d099fb4696474b922c0fcb990d4f60c15632de591cfecdb5c52d781c76be991a717958733d46d714b1b886b97e19a3ee2561c990dbe432b62039e0a4c79e6d944718b26f90ca9602e1b1b7cd0082511c2c85cf79294dd7d22b36de39a93a6fd9073de4a118b7e0349fe192e4e9bbffdd8c5273db4ce32c80288f9326e26e763149953c8528b0d2f4ee4c9b597d) (by decide +kernel)
private theorem nj13 : naf9 1912393 2036742 5 5 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 15 0 10 0x92ad387f4b2ceab8a72a77f47c50164ab4ddaf95dc59f64c389fd1edbb097cd36586b9dba96e3fbd7e67a8d6a5f34d51c7b73d310daf91f99e6b059f8534344b75f02c753ca7d678cabe7e14cd0c4122b307b6eedf59e009ca42f32503c438558ceae27c8773a2290bcc5eb270435ba4a9cdf21da205aa1530af901d9a299d8dd96875d606a854bffb22b367c51903e5a1d51e5) (by decide +kernel)
private theorem nj14 : naf9 2036742 2165693 5 5 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 15 0 10 0x7ba14211d0df2c0432079698842ef1ee850429145d7dd58b58da620d527808f400222a6711af629c688827a46023cfc619499f5f285f05a2206e0c846b3e3074bf438a049736b280f61e11acf5824c0b941a1e10daca0126687eb3c9033572f7872ba88127f9d161facee75e22223fea7ca6049fb5fb8ca73aa91ceeceb43f5128047e12c2329ce6531818e43a40d62011f4c5b) (by decide +kernel)
private theorem nj15 : naf9 2165693 2298440 5 5 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 14 0 10 0x35f4a5faa373ba9ec1aacaa746248fafa52c402205938b4990953a2e285dc6a945a26f3f5a8c890adad159616e3549420ee2dffc68af46d68a0c038c4a42a5289a040316e636444a67bc6251d231f7c02973efddb2221ca8e9168c774b5a482516d68d710f309748b45313b88cb96c45406b886bdf7ba6a212b231fc2d8507535442f1cfdd350c6f4980ca6c97e21aa214252) (by decide +kernel)
private theorem nj16 : naf9 2298440 2445868 5 5 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 14 0 10 0x2eb0ab7794ccfdd5f3be12d24aa457758557ae757292032b36569251d48bdf6a9c9fd441cdb86548b2927432defb53bd5827a17b3cda459492afd30a0a949dd57eefcd1d9dac148df05850545b467fe5ddf2ad1160a43311cd16a08ac6e8c27cbb22cae11fb4fe68b4f20621a1b6fdf59d5708ee8bb4a3a6fda9706664314bfaaf46fb79a51d33e0aa84c3448207557a34802) (by decide +kernel)
private theorem nj17 : naf9 2445868 2591410 5 5 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 14 0 10 0x29c5b0daee58de666b66e2394f15634e2d824dc03a72e1edcad1ca74f32a8f6bedd074c7532918a88c1389d9d47b5e4d096f3992debb04609b60d2b2bae9501e689d3cca10a274d396b595d702ae43934f307bb913a66136b476b5d3360211d82fb7a879312dbda3b59eb12812db34477243c97c352de8ac76c88348090ac93a264b77e36f455fbc9edd94ed61acd1325870e) (by decide +kernel)
private theorem nj18 : naf9 2591410 2738481 5 5 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 14 0 10 0x262db64ed66dc629aa7791a7539261316dae05f9e7bae9abb94d3a98ea09acad4c6c2cf164894e166794aa07cd6569475eb8e491b57c033ca465fe74ab415e9e71bb4bfa5499551bddd3a559c45064997617e910caa8a45e9f86cc0aea18fc59f4e3e921434e6cfc365037552eb68e5e60490a0d6fa84fb200b09fcc050de02a4250035f427d8b7564feac7298ba52127c630) (by decide +kernel)
private theorem nj19 : naf9 2738481 2852577 5 5 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 14 0 7 0x45e374ea0ec6dd849805c000ae1b8233ab99887a4d16cf04d41ba563d5319d5c89d25df79e76ebdcdd2ae90e8e26e23b9e8cd402bf1786e5559b947136ffe9df9525c41691372a9e38a3f6b76e07cb0958e66c91b0547ca31fb5b6f98e3a701945854d82a03c1) (by decide +kernel)
private theorem nj2a : naf9 1310710 1651162 6 6 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 17 0 10 0x5d9ac6eef00de3f6a029cea51931d961c6c6acd84d28380079f6a318fc9e61c6c66c8104e8e1f2410ea318c7646633462aa657e5503e1a16a0989229663345f1c3bd2c3d1da78aa09862d969eac5b7a825688ffc671e9f98338869eac58a53fe997bb0d4ce9f980dae715e455bdce748a8ad2feb0b97e7d4715e451d974fd9157e07130b97b55c888844d65ad7407368eb0b0f1782e4) (by decide +kernel)
private theorem nj2b : naf9 1651162 1733771 6 6 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 16 0 7 0x9220d9ae7b1d1bf757ac869d228001242c21dea354832d9f590d28ce574fc8262ba497a64a2cb6ac1a2eaeae9f8fda6274ecda4c82755834003768031ecb7a98b434552ddaa4674622d0063b9016ba05b91676b548cce275d9ac72fa6ac22c60426f2a5196713) (by decide +kernel)
private theorem nj2c : naf9 1733771 1841632 6 6 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 16 0 10 0x6540321da92842a243280e0cef8000ca3e75cc0dfa379ee6501be37b000193f815c25060a3bb0498375a2c000327062f7c1e3b604309306df2f420fe4c37a1c1f8e5b0481244da631841fc9532726391c236a3e489b216995e09236f720c3d9cdcd748735ecdd2bc123c8c5930345de46e90e6b50300012467a81738878471175a0d58d5000248a95beffaec77559eb41a931a) (by decide +kernel)
private theorem nj2d : naf9 1841632 1957147 6 6 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 1 0 10 0xcca6649f21ce2d51e9f29ddd1acc6fb5ee04ec12e141f29daf8ecc39041c56d291dd55ef1d8202cc0d517d41218eda1def1d5d92cbe1deac667fc26eb6599d3922cbae9987a1d3c673ca599d0f7dcb7aceeac3525c98ce569ce5d8cb4066d53c9639a2ba569cb640cb05bf056ff9f2d472539c86a8cac33fa87f4c0ebebe539c5044) (by decide +kernel)
private theorem nj2e : naf9 1957147 2094058 6 6 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 1 0 10 0xcf344072c7ab3fc9d2051ff3e9cef61b3c822ca6bc8e051fc179ceb78af108b02535f2019f8f09ce799cdaac5e64c6d6019f5c99ce3b7a887c9fda5dc1fe1f2a29cdf50de35f5d0ac7adfe1ef084cdae5f40ef3af993d1fa1eb6dfcd6882871d73925a95fa1e7d3acd224ec54899e71fd1f61e4395cce45b2e2c3a1854e5f61e1058) (by decide +kernel)
private theorem nj2f : naf9 2094058 2227865 6 6 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 1 0 10 0xd1ad3089e6d3389ea9af21fe98d1691514837904cf4daf21c6bed124661e4cfe1a72e1ab218ee3d0e08a36deefd40a55ab215709d09c4f68ffacb40885a7211f2ed058d89a0ed1940fd5a720e754d01513768391a8d171a320af79cfd965d12665bef9d5a3207dd3cf9dbea0ae1bc3ffe99f204c2dcf68c5be51dd1d9dc19f20200b) (by decide +kernel)
private theorem nj2g : naf9 2227865 2362804 6 6 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 1 0 10 0xd42d9c752ab906a4c15d240db3d3eaecb8eefc29a4295d23d6b9d3a81be507c4122fc959239fbed365cfb172c0fcec51592368c4d3236e61ae5ca7c20554a331c9d2e8a7a10a2ff559d954a300ead2afe2f4acfd6ea1bdb6a2d00bd2738fdba1c9bd9305b6a29f2cd236d593ed3b4d4ec5b3226e4dd1f2535cc910a85bc9b3223673) (by decide +kernel)
private theorem nj2h : naf9 2362804 2505303 6 6 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 1 0 10 0xd6d37b27e536283d850fa63a56d6922a7ee72acd89710fa60438d6510d0b993b088aa50d25ce1ad6102c820ea40c24a50d2597fcd5cf60f106035d8aa569a561ded58ce644996127bcc569a52bc0d549b011df191cd1fd65a4f5a2d5076e4b49cff5eb1965a4bf84d4c4a8d63e2f1e847d61a48966d47947c693e6bd343961a44b8d) (by decide +kernel)
private theorem nj2i : naf9 2505303 2653364 6 6 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 1 0 10 0x5994a89395b488f470c7a87cb35954cf15bba4cf8394c7a8476e5914b6d32e6eda00c121a8122958d3380cb5f939ffc521a7dce4d8913ea31775976a191da7a79fd846a97d84fc29b5e11da76abed7fba865534cfb843d19272ddcd7b1ac471cea814afd1926f0fbd7671f9e3c62d6abe11426b419d71d69ff2ce6d79c6914267738) (by decide +kernel)
private theorem nj2j : naf9 2653364 2806779 6 6 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 0 0 10 0x2e37e8301f001a07706ed569fd5c2617c739560d297cddaa980db7b7b07cc289b188e1b254b83f6e4a31d78bad5074d364a880cada45f3c92fa2171466a54f2225affb456a1fb01002cd4a9a857b56cb243e3acdaad01a052d8d369b7871cac2b147d0340a4c1f2d1292668b1a4aec3a65d47a4759dceb236050ef66b8cba8b8a1) (by decide +kernel)
private theorem nj2k : naf9 2806779 2852577 6 6 :=
  shortAgreeF (xs:=ticketRows 360990 4819 69 0 0 2 0x2e9d490a56a506b8360015c3705cb65478f24f72739c01ab1281) (by decide +kernel)
theorem nBx4 : LocalPlan 590 10 6 := ⟨361000,139815,2014380,4819,121530355400057657668769,ngv6,(((((nj1m.join nj1n).join (nj1H.join nj1I)).join ((nj11.join nj12).join ((nj2l.join nj2m).join (nj2n.join nj2o)))).stack ((((nj2p.join nj2q).join (nj2r.join nj2s)).join ((nj2t.join nj2u).join ((nj2v.join nj2w).join (nj2x.join nj2y)))).stack (((nj1o.join nj1p).join ((nj1q.join nj1r).join (nj1s.join nj1t))).join ((nj1u.join nj1v).join ((nj1w.join nj1x).join nj1y))))).stack (((((nj1z.join nj1A).join ((nj1B.join nj1C).join (nj1D.join nj1E))).join ((nj1F.join nj1G).join ((nj1J.join nj1K).join nj1L))).stack (((nj1M.join nj1N).join ((nj1O.join nj1P).join (nj1Q.join nj1R))).join ((nj1S.join nj1T).join ((nj1U.join nj1V).join nj1W)))).stack ((((nj1X.join nj1Y).join ((nj1Z.join nj10).join (nj13.join nj14))).join ((nj15.join nj16).join ((nj17.join nj18).join nj19))).stack (((nj2a.join nj2b).join ((nj2c.join nj2d).join (nj2e.join nj2f))).join ((nj2g.join nj2h).join ((nj2i.join nj2j).join nj2k))))))⟩
end
section
private def nr22 : List Node := unpackNodes 200 0 10 19 64 1 14587104 0x77919c8fb3e6647d55d3235cec264458cb64b96b4e476b60e5a2d40600f0048c8f72ec64457c8001adc852d6b17fc8dfa52b22a7cd0cace8a391e5130c8b1795647824fb234bd4e64b824a64ada56e451c2365a2304000d5869c8e929ee4640118007db132d4b5c7c8d5b6d3247099cc9872e791bf55ac88c17e1945da24c92d5b46495ef6324a96e99251a3cc92741a6492d59324903919244d68c920d6c650f894324757899237488c919e54648c10932459611922915cc912b94648871d3243c4e1941a594c90b4d0648171b324000019200000c9000006480000324e67c19271ff0c8 (unpackNodes 200 101002 12 21 40 38104 26763816 0x4eba4627e753e113f3a2c789e9cfe844fce691227e7243913d38e0e89f9c3a944fcdf78e27a6f0d713f3702689f9b285c4f4d76da27e6a6d313f3461389e99e21c4fccbce227e63db913d311a589f9806ac4fcbb11a27a5b49f13f2c42d89f954d2c4f4a437227e4e60b13f24fc089e9167444fc80e4627e3a64313d1a0f789f8b2f844f9f5098facc6f96646000000002501892d9873acc8c6094432217f270ca ([]))
private theorem ngv8 : LocalCard 590 12 6 298000 120333 2050953 3570 69487384022779387846972 := by
  have hp : localPageMix 590 12 6 298000 120333 2050953 3570 0 14586813 nr22=true := by decide +kernel
  refine localRapidCard19 hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private abbrev naB3 := ShortCoverage 590 12 6 298000 120333 120333 120333 6 6 2050953 3570 69487384022779387846972
private theorem nj3b : naB3 1572852 2237921 0 0 :=
  shortAgreeF (xs:=ticketRows 297988 3570 68 15 0 10 0x3631d2e09de5e5bd41b3ace2444bc1b0428dd2fd8861e63f96a6a213e0ad63f42749741c9094d41d5f502b1a738c9ee17bea8ecad7296ae07db97b9cd4e4a89faf23a61b2e5633d0d11cfbe6967e32d029d88ceb099d9eb2e1e5300f428533a189f63814e5b6e7baa9561c2e47a7faa379bf06eb79fc64498e874fc1ae28a2b6af3584c5df463fe6cda995cb9cafb4f19885b) (by decide +kernel)
private theorem nj3p : naB3 2237921 2779489 0 0 :=
  shortAgreeF (xs:=ticketRows 297988 3570 68 15 0 10 0x2bdedd544789556fa519d36954d2c15ef6e579902ea43709905b4a9e6f8b5777021ab0443aeecc66d5d4b24859edb5d56c118c68e48b67daa1f2eac94d9c0ecd32d3af326fbde4f29c97f82c4ca972cbc28e0b81e7a6ad0ec9215de8bc5dd7847865d1992e29c665caca00807e755738808bc93758b2c6d529eb675506f254d44e47eb19b06ea05459cbe6d39ee2a77a30db6) (by decide +kernel)
private theorem nj3q : naB3 2779489 2837911 0 0 :=
  shortAgreeF (xs:=[⟨291199,4456,2837910,217851231500669333840,21874⟩]) (by decide +kernel)
private theorem nj3r : naB3 2837911 3209149 0 0 :=
  shortAgreeF (xs:=ticketRows 297988 3570 68 15 0 9 0x13f7b2bf25d3ea438098c40030f7bc989b9368d564426328058a5182d91cc4dc8612c2d7527e6a37528bf57566166385662566276d7ba2835ea10d43cb124fcf442851165ad862e4fcaa1e586964d0decec37fc8c316e7b64fdec1fe060821aeba0995f4b53c3a8f95fb799a95223a0d382ea589ca547caf8b4a1523508cbbcd752bcdf4) (by decide +kernel)
private theorem nj3t : naB3 1572852 2179937 1 1 :=
  shortAgreeF (xs:=ticketRows 297988 3570 68 16 0 10 0x6432a38881a435988d19b9a4850d81ad1a8592e4346091baea6bea0659971bd9f65c0cfe8453d220ae27e81d9c4d674a46fcf8532624d2b41ebf2974b59afff50467f2642a8c22777771e20e64b35f7de1d31f8a7039d299e763696c896024f2d8b7acbfc70e52dfbc25199a196ea03b7ba2f89b48f8836792862a98bcdf3b7f8d566a22d618b23dcff3f52629a55474e995516) (by decide +kernel)
private theorem nj3u : naB3 2179937 2651651 1 1 :=
  shortAgreeF (xs:=ticketRows 297988 3570 68 15 0 10 0x2ae5dae37cc9ac5c61e61bec50ec05572ed2361ef6f6d206349f627fb36ad6366a0b7525685d6c72f713c0355cbab0df7689e99d05d067989a2b4ae2157628198a6db361054694b61077012b2511573df7f9382a2da4d634b80956b1729a955fb072d16d22cbae322aa189cb5ee3b719fa8968f72d741353f98b1a9349aed494e945fddda46696e646601219635026fa22127) (by decide +kernel)
private theorem nj3v : naB3 2651651 2777395 1 1 :=
  shortAgreeF (xs:=ticketRows 297988 3570 68 15 0 3 0x50ffba97833c3a38ea0246d0a984ca7f05c13ffca5853f9e2235652d7353f82dbcfa194ba3431cedab28f0ce) (by decide +kernel)
private theorem nj3w : naB3 2777395 3209149 1 1 :=
  shortAgreeF (xs:=ticketRows 297988 3570 68 15 0 8 0x944795ff489c1e935d28e00187bde4967c949f5ba448887130522c0c40a466e35981cd6454b2cb3a805e5a5537c7115d05200299f0591852e37929d7d83bb8eb2f80d7eb9abe56a0fd4b8bbf6d8d168ca666eeb5d0b1318a865de87cc882d8a444abb7756ad95432eef55681ffc8418515bbaadbfe) (by decide +kernel)
private theorem nj3x : naB3 1572852 2162770 2 2 :=
  shortAgreeF (xs:=ticketRows 297988 3570 68 16 0 10 0x68b4a2e00839b10fd724099a840145aace83b467ff6ff1473debca0363970da9ee3f71ede699ffaeae07db085ca4e72626e11455692532b01e852a75169aa11512c8b48a893c2276df71ddfe6326a67fefa5ce247039d015d7e1b965b81a72b803921ebfc703825e9e250f0d1a54a6d7c9aaf69b35be875692888cd7f5a6b386cd506a22d62f463dd9f617628074fd34f995516) (by decide +kernel)
private theorem nj3y : naB3 2162770 2680120 2 2 :=
  shortAgreeF (xs:=ticketRows 297988 3570 68 15 0 10 0x28cfdb6b646aa17f52a3c34f51ca6f5276d2bf7d4647d588a85f2a808eba93b66dfbe5e2a1726656f953c584d795b22c333f5e3a432307a89c349abfbd7fbf289050b6bd493c64c5ab5774eb71ce86f8f6f8c53e30a54d8eb70f5718d3d97cc33bb21155236e15fefa9569cfda43db6f718968e37db2f453b352998d6afbe8e4e9458e0f8e169485bb06d086d9eba6ea1e3ac) (by decide +kernel)
private theorem nj3z : naB3 2680120 2743565 2 2 :=
  shortAgreeF (xs:=[⟨288480,4433,2743564,213619039884128375991,20026⟩]) (by decide +kernel)
private theorem nj3A : naB3 2743565 3209149 2 2 :=
  shortAgreeF (xs:=ticketRows 297988 3570 68 15 0 9 0x115872c0726c000e65ac540030f7bc846994fb2fb3060418424a61853abc3abc7f7e3ba9aed7e5a1510beb02a32062c1ad270b43b3d092765d686b24630c6bd51e884f7c8d580adbc608f9b8140fc7db9cc7aa66bc566245cb82be2ce6b0dcdc673215beaf32da5c15e7b9daea6cbd0e612df56a1993b46ef082b1755e857d31b7aad4e1) (by decide +kernel)
private theorem nj3B : naB3 1572852 2156472 3 3 :=
  shortAgreeF (xs:=ticketRows 297988 3570 68 16 0 10 0x64f5a2a6283823a9d72b4994839edda31282b1e0d6d31cd91a2bb201bf56aa49ea1597954ac95461ad47d40cdc76e71426acbcd5e582b2ae1e675574f39a52a88ff796fa25fc1a766159f28260ee1cd7b6eefe77f009cc957827495e077d4526e17259be86f731620364f6f898067fbd02f3569b0a7c8e009227ba6045fe88a5ed4c6989065d723dd41030442d82b234b995516) (by decide +kernel)
private theorem nj3c : naB3 2156472 2671766 3 3 :=
  shortAgreeF (xs:=ticketRows 297988 3570 68 15 0 10 0x24fedb4c2e878c2846dbf3f051892b2afad1476453f63574f21f0a7e2f1a0496422cb312dce6ef08f49380a6d12bafe988195eee1f9638c0987ea6895d7633a08c718c486cc604b5daf598ab68c0f6a3e977378a2fa53e05aa0756c76e9d2d28a4f6f14922e30da83a9294ebe030a82d018868deaf6f11d39aba4de8e8566854e5456457844e93a9f29eabc5bec566da1ccf1) (by decide +kernel)
private theorem nj3d : naB3 2671766 2736750 3 3 :=
  shortAgreeF (xs:=ticketRows 297988 3570 68 15 0 2 0x243b5c83d5e3926d91bdbb5c5384db21dadf20e9af10b7b0491ae294381) (by decide +kernel)
private theorem nj3e : naB3 2736750 3209149 3 3 :=
  shortAgreeF (xs:=ticketRows 297988 3570 68 15 0 10 0x1dfce582103d50af3894380061ef78f81b27b7d9baf6deb9de54ab06f2678498f30837394bb726d6a157c2f13e7cc520206de74beb79d4e6ba3009f3e61f3cfc9c4591033f2735c1e24fa930ac3eb111ffc264bd7ead922285e380637824ee19788e2bb564c21440bbdbb98bb82ae6ef685c2ae798a358ddc7d7ceba787326eb6d55808b1ac6e935f4c2d77696be5b6aa4159) (by decide +kernel)
private theorem nj3f : naB3 1572852 2134754 4 4 :=
  shortAgreeF (xs:=ticketRows 297988 3570 68 16 0 10 0x6032a1d518c382c1cf999990824b858f2280867b1b5eb37d22ab89fe48d69609e2299062702b4442ac87c7545c3ce6f847f4bed826da6aab9e399e77289a1f9cb2fb9c1544bc14760dd5f8026124fb976416a3c27001ccd4c874c963450370b1d1f912be86ff476484e5094299043958dba6f39b2cee9e7692a924d4ab306c27bd466a561ac2ea3fc2b1d86657d195f4a99885b) (by decide +kernel)
private theorem nj3g : naB3 2134754 2642920 4 4 :=
  shortAgreeF (xs:=ticketRows 297988 3570 68 15 0 10 0x1fbcdabb76495aa8a36c93e850a7cf0ed6cd40f38fb760b6831eda77d66876b643505d32a396f81af6d38169c5d9b0e2a3501b95f1e1e7929a21023f7d76400b19134c9637c644b5caf2e52b26106a9f9f8cd14a2c24d46e9e6354dc64c60b861df3d1291fd42d1eda856a3054e01841749da8c8272b9553126bed6a51f4fe54df448d676a868fe76e8bf722cc8ca69a16cca) (by decide +kernel)
private theorem nj3h : naB3 2642920 2704697 4 4 :=
  shortAgreeF (xs:=ticketRows 297988 3570 68 14 0 2 0xf30edf36ef2d880d2f8d1a9294538f30eda7d57665fa54f34da928cc90) (by decide +kernel)
private theorem nj3i : naB3 2704697 3209149 4 4 :=
  shortAgreeF (xs:=ticketRows 297988 3570 68 14 0 9 0xb9e32d42434ef755d4f914e30f7bcbb532324b851af303e429462ffc99bb531dc44450684675c31462f74dcc4bf1859a139ed9dbbe6d3daeed1ecbf30f0cce0641dcf673d822dfbcdd7ab055b73194a8f2ed317aad0a7cde5afbc88916b9aef31e971ac192be1eef2751e515dca1aabdb9ab27daeb1ee8c6b0394113a43d5b22a3689) (by decide +kernel)
private theorem nj3j : naB3 1572852 2147679 5 5 :=
  shortAgreeF (xs:=ticketRows 297988 3570 68 16 0 10 0x4f70a25791000680290a898c8315795fde821dcbb5a5a67918ab7200a975c949e64892393a556d17ad27cd485d5c6710a879f0c0091b7aac1e5fab77889a71685ca77eddf83c147687b233f262e3a97d605cdc996ff9cf9429b2d96c80f3344539bdb9be470e1feb06e5256abc5977e28012f29b5c32c1179301988b6bfcfcc94d386aefeba6324168994a4fc8916c34699bba0) (by decide +kernel)
private theorem nj3k : naB3 2147679 2714574 5 5 :=
  shortAgreeF (xs:=ticketRows 297988 3570 68 15 0 10 0x14dadc1819b6ae5524aad35552d79aae1ed7c9b5123bb5f702df5a8831e5b9967389fdcfe884fdbaf6d3cd37b10fb14d4dd30ccc733567989ac701a085787c6aab2edbaee94684b9222dc3ab3ee0aedb6bee5d362d24fa3c760d554469ee5c2245f8512d206ed3e6aa8a0309fd62a50fef9de8ceeee22c534103799599d06a04e244d33921ca91a8bac61b6cf71ba6b21977d) (by decide +kernel)
private theorem nj3l : naB3 2714574 3209149 5 5 :=
  shortAgreeF (xs:=ticketRows 297988 3570 68 14 0 10 0x74432d437d4503274e4d94ab0f7bc7c5723906f231fdc50f1946b006b97f7719d64afb0be549f9d3e2f12557f7714c76e8cc48ace1293e2e917f838b0fe7e34c223698ae182ae10a98b5306b27f573e64a7ee97b2d2b9e8b530183b885855048c357b2ca8bc917efc4d13465034b711d722c25da9636f3558a053f9eeb751ba2b3d2b9b92e9fdfb15899041301b22a547c) (by decide +kernel)
private theorem nj3m : naB3 1572852 2194899 6 6 :=
  shortAgreeF (xs:=ticketRows 297988 3570 68 16 0 9 0xa90aa52e55b8b6a9fa69217dd20002a21b01b1e138ce6ff98a82b0f40012812d196d8ecf84a6ab89ff1f100049e2a5c42069419feeac87c741dd9f2702a11747d9c8a78aaa1e481da58e9a5c2202e372d9666c00767722cf526341ffaae4a20488afb1d0660cefa96c103e6db722ef54bd670f2036af65220e8a60e88e39db409b55c9) (by decide +kernel)
private theorem nj3n : naB3 2194899 2706691 6 6 :=
  shortAgreeF (xs:=ticketRows 297988 3570 68 2 0 10 0x2df8c3b49d6f067f79a9a94d022d693f57f6a1b57dc1f4a864eb2cd453f2437d906779eca77cd42c4130d8f3822fb8ede52694bd2bf876c5e78b09fbede52620b2abb1b041c45727f34a3325aca6ab2d2f0e627c1a072e2c24de58aa9794021d5b785b6a24a3f291aa17023a511a66a89e76a320fca9901fa43c78a092fa6fa24f67) (by decide +kernel)
private theorem nj3o : naB3 2706691 2766106 6 6 :=
  shortAgreeF (xs:=[⟨289088,4436,2766105,214657242649632584086,0⟩]) (by decide +kernel)
private theorem nj3s : naB3 2766106 3209149 6 6 :=
  shortAgreeF (xs:=ticketRows 297988 3570 68 0 0 10 0xcb06a3f3e4e70ad06000c3def32c105e452921de2c14d30d9d4c8abffae3970b4806516bfc37b1878afecc66d56b8d3d2eefdac4dc16f566158f8c64f4b9bd630e8b147269c194e3181adeed6c157eb0303ad2a37c5e6b42983003594c2c1d88788d79ac87d4bec1175cb8c82e4b55c4b0151ef20bb22a815743809b92b1d30) (by decide +kernel)
theorem nBx6 : LocalPlan 590 12 6 := ⟨298000,120333,2050953,3570,69487384022779387846972,ngv8,(((nj3b.join ((nj3p.join nj3q).join nj3r)).stack ((nj3t.join ((nj3u.join nj3v).join nj3w)).stack (nj3x.join ((nj3y.join nj3z).join nj3A)))).stack (((nj3B.join ((nj3c.join nj3d).join nj3e)).stack (nj3f.join ((nj3g.join nj3h).join nj3i))).stack ((nj3j.join (nj3k.join nj3l)).stack (nj3m.join ((nj3n.join nj3o).join nj3s)))))⟩
end
section
private def nr21 : List Node := unpackNodes 1 0 10 19 64 1 14904450 0x2da0a63222c54abc2a47e2b24298d963fe31f6e537c5b0e67e22aaea62d538ec7346667c4f7f4a5452156c764f07f8b15d9fc20064800c12e5f15e36df8927e7b1adb2ee55b208bf145189c6888b498f4cbc7e2a0057f10f9b0319e90463924763e2540b9299b5d563a0bbbfc4f5683e22ece4c716a44634af6b31a54ce18d28ed0c693aa063000638004bcdd8d245aec69164863484c6b1a3f2998d1df26c68e2576346a7a31a31da58d1745cc70abdf6344ec6318001840011fb4c6881ac63439b131a193fd8d0ad0ec682204634000031a000018d00000c680000634e4adb1a7120d8c (unpackNodes 1 481 12 21 44 34831 25352763 0x541ffe552a064d2a94fbc0953a7c44caa53c1ea54e9d90f2a94e3b0953a6f704aa53546e54e99e8b2a94c464953a5ea9caa52c46e54e9511b2a949ab8953a482d4aa52021e54e8e7e12a9461aa953a29274aa50f3e254e854492a9410f09539fcdacaa4f6e4254e77d5b2a939c3e9549b9e84a9cd2c465526320b2a72e51695495317ca9a4eb592a8f46227c6181930c53081b98e1e15f4f888f2fc4a62fb2718e3b35a1f11d57e8f8800000000744443e2 ([]))
private theorem ngv7 : LocalCard 590 11 6 298000 119426 2051339 4104 66573398077667611793208 := by
  have hp : localPageMix 590 11 6 298000 119426 2051339 4104 0 14904160 nr21=true := by decide +kernel
  refine localRapidCard19 hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private abbrev nao3 := ShortCoverage 590 11 6 298000 119426 119426 119426 6 6 2051339 4104 66573398077667611793208
private theorem nj2z : nao3 1441781 1945367 0 0 :=
  shortAgreeF (xs:=ticketRows 297989 4104 68 16 0 10 0x6eba9826dee2bcbfed1657cc76bc59b11e5ac77df08295b0bb1ef1d1ae36ced94c2b8dc26c9f3e347a6715525ca564b58e0b4650529971e41b8faf7640912eb5a767fa954a59066b8025ce523e993aae58df09f023d1a43e7755e8d9ce68c43aa158428de65ceea00362e5202e81d06680663318a38d80508a28d123ad3d8a576a52603099e3b223677a9e233fa297a91178591) (by decide +kernel)
private theorem nj2N : nao3 1945367 2393873 0 0 :=
  shortAgreeF (xs:=ticketRows 297989 4104 68 15 0 10 0x309dd48784064aae52c23a2e490e21690a9c75b433b5fb410ed1123bd22b4854c4bca199c6235d2c8891ac15e084a532dafb69ca3d90e58a8bccd32ebd1b61a427a62406d22ba447f6b856a85bab2fac382df20157217291cdf33ee4831f0fe216800a85052b6e61f9db5bb6a8722243a76987fbc533dfcdf5c38bb35e164333423e717797a2679bad801412a7d799a9e6855) (by decide +kernel)
private theorem nj2O : nao3 2393873 2445567 0 0 :=
  shortAgreeF (xs:=[⟨284397,4671,2445566,197193021523031258855,24500⟩]) (by decide +kernel)
private theorem nj20 : nao3 2445567 2841700 0 0 :=
  shortAgreeF (xs:=ticketRows 297989 4104 68 15 0 10 0x28d0dd00859fa9068db378c056b8c75566e3c32ae8d1eba1000a62aec94a6116dfc86024d5a9bfd84fd512e7d308b5e55c5cc206afd8027ea6d0eaaa35a64ce7f43d381d7212e5285496e6acb802f8f7a34ab400e2a878b6b7b761c63142f824fade66e53d7645a23aeec69b6e42d12d793569b936ad8fd67cbf7c688a616ae19f4c35d96c7eb00b6deda05702fa8cfa5b5f5) (by decide +kernel)
private theorem nj21 : nao3 2841700 2986130 0 0 :=
  shortAgreeF (xs:=ticketRows 297989 4104 68 15 0 4 0x9c5d7ef6a36267a1a3e543696c848ce2ebe5e37604e546ed561b4b478c2800de9eadc51f4486ca10ca59579d4686ec4d11225d5b534f4602bcc31) (by decide +kernel)
private theorem nj22 : nao3 2986130 3030863 0 0 :=
  shortAgreeF (xs:=[⟨289946,4104,3030862,222643737478855969735,20191⟩]) (by decide +kernel)
private theorem nj23 : nao3 1441781 1923081 1 1 :=
  shortAgreeF (xs:=ticketRows 297989 4104 68 16 0 10 0x6cc3974e4e52ae42ea3827c0756021af8e5639d44b852e8d101eb1ca5bf6d57939305c20ae6bceca7946f67f9c71a474da170c2d11142de19b24e076cc90718c5a3cebce9e38fa6a4fedda1e3b458e30e53fc90f23a19ee637f958cf5cac5948010fcb8d664c48e0e5a2c8642aa3d6075432311873e3847b89f1c964f7acb9b16a4c5fd6e1ecce23707a29223b6414290178591) (by decide +kernel)
private theorem nj24 : nao3 1923081 2374418 1 1 :=
  shortAgreeF (xs:=ticketRows 297989 4104 68 15 0 10 0x2c90d42c5c6c2d227098ca31487623703e9d2bf9aca079a2b2510a3cf18bac34af97e31872216a74b1918792610da3976070d8eff316256c893cc3232d0dba82de09f9d65f2b2431e7994f27f6f81bb90690e3295120cf48c9e13c7fa2b275194d554d390125469d19c9059058cb4ac5646827de8233804d55ed71bc7123b1733a3d6e1194ba632dc769da503f51d959df408) (by decide +kernel)
private theorem nj25 : nao3 2374418 2402059 1 1 :=
  shortAgreeF (xs:=[⟨283175,4665,2402058,195295051752416079938,22817⟩]) (by decide +kernel)
private theorem nj26 : nao3 2402059 2923080 1 1 :=
  shortAgreeF (xs:=ticketRows 297989 4104 68 15 0 10 0x268fde89dbbfcae503ea20c859348f369eec36f3501b8b55eb45d2bc909a46d721ede76655b1607853157be5d20eb7021eaf18e265ac227aa89a3691fda7cf66ee435d797813152aa9f494ecc0716a8e5f24dcf8e3288411aeb76255e990f6e361f606e93e50953b9af19729ba5c6c1d7335a9bd606be6d6859b349b3bf2eaf99e4c41e15d56acfb236e60fb587151e2563fd) (by decide +kernel)
private theorem nj27 : nao3 2923080 3030863 1 1 :=
  shortAgreeF (xs:=ticketRows 297989 4104 68 15 0 2 0x24a3e09042b2e056175b10075c7e9d22c6fc8287a45284ff91c6b2d6b85) (by decide +kernel)
private theorem nj28 : nao3 1441781 1880747 2 2 :=
  shortAgreeF (xs:=ticketRows 297989 4104 68 16 0 9 0x1b66256c3a1abd5033c8cdeb1cb2aa6f7c93c7a2487029e19987966fba35d5ba485ef751cfafe18bde01b403a788190c6ccd17579bed0e8fa6ad311e47a3cd54285afc694ab23a1a15617b508d6df9d2aa6e27f1b8d6657ce605022ea6804e7ffdf9e8a3218a9118a1e8a60c223ecb2ac6d98b660925a23fe26ace2eafb0945d029117d8e2) (by decide +kernel)
private theorem nj29 : nao3 1880747 2291184 2 2 :=
  shortAgreeF (xs:=ticketRows 297989 4104 68 15 0 10 0x2dcc529fbd15900d241a12c445ebdf70aa8db71e804bacd1c515a223d2fc229433e4cf6d9e2ef89cab10c237de869fd808acb35172087546832ebf0f4cf251f17441d23a3234d404eed87a6757cb28ae7c3a1335a69fc99fca0138e25bc336aedcf98d00fb5e3ea089a9b6de4f55221d4966e7ac0633534c66f6d7fc73b544132a3be8d3b0be5d845aeec6ab4e055ef9d5e43) (by decide +kernel)
private theorem nj3a : nao3 2291184 2338480 2 2 :=
  shortAgreeF (xs:=[⟨281256,4646,2338479,192528284415357393934,22555⟩]) (by decide +kernel)
private theorem nj2A : nao3 2338480 2805709 2 2 :=
  shortAgreeF (xs:=ticketRows 297989 4104 68 15 0 10 0x26205c56aa530c5563cdc148559f99310adab2227c6a1f728c89d2a033497d96962749b063edf98c4b149b4e5071b2c184b922c6f31eb384a1a812902585f02cb3050c5b2f1b64f3ad93e5abb0481c2561acf8b8d526d0d4a64759901edf0b71bad1e6713021e56e7ab09fee7ef29092b147095397eb73d502f9080ca680de7a3849cce756f2a4056aa29236dd00916a47e87) (by decide +kernel)
private theorem nj2B : nao3 2805709 2858085 2 2 :=
  shortAgreeF (xs:=[⟨288966,4288,2858084,215174517044615158185,18355⟩]) (by decide +kernel)
private theorem nj2C : nao3 2858085 3030863 2 2 :=
  shortAgreeF (xs:=ticketRows 297989 4104 68 15 0 5 0x10c6f048b69e955db4343403ae3f4e86378032c49ada3936ef601d6e875c2a5bf0c17b6b250565981aab58a1e30cde6db926cb3d317760c759051f1866eefeec4db9060485463ac0f7a) (by decide +kernel)
private theorem nj2D : nao3 1441781 1806007 3 3 :=
  shortAgreeF (xs:=ticketRows 297989 4104 68 16 0 8 0x75e792dbd7be29c9e6dff78c6e3ad9ecc2456a311558efcb39ddd1af2937c6f9045d4c257bc28b298f06a0415fcee3b22d972b7d370a723819e99d882f8d16219189b8cf2e68d064f24e38322da50059657b237fa2f988f89926b8a4cd4ce96b7108f08b06070b6552625e60abd144810c4a8f97c5a8) (by decide +kernel)
private theorem nj2E : nao3 1806007 2255891 3 3 :=
  shortAgreeF (xs:=ticketRows 297989 4104 68 15 0 10 0x2a4fd1f3898143a87aa652b544d825676e883361912207dbe9156a1aef5afd5407337fc69296f3dca81078ec5dfe9ea43c42f8a4bb7d969c8126faf92ce7deec040844c52f3413f434992866c698e05aeb557cf99c9ee186d1ed327c6ea2350c360dccb0f10b46aba97cce34db65bcdf7e7c0761edb625cb246278402429a8b3d739dc09c1e65241488687b9b61c1e71c3e5d) (by decide +kernel)
private theorem nj2F : nao3 2255891 2651665 3 3 :=
  shortAgreeF (xs:=ticketRows 297989 4104 68 15 0 10 0x236559719bf6cf87cda581c250ec211b2ac781c9945354a9430e1280efd92e161b66471c2524c0466d93d3f549d5aed98df66484793453549b67125fcd66e5926dc0f4cf1319c4c173d31deac73413e36032d8a11ca5545fa07f52a197d76915f52f28bd24e90503fa84d617530be257ad45e90d1aa701d3a496ee5f7835a55a1f479767511e9624004e49408d0956223118b) (by decide +kernel)
private theorem nj2G : nao3 2651665 2757213 3 3 :=
  shortAgreeF (xs:=ticketRows 297989 4104 68 15 0 2 0x223e5b6a67f9c7e5c5ff413b5424b913aad3532c40031fc821c96a94436) (by decide +kernel)
private theorem nj2H : nao3 2757213 3030863 3 3 :=
  shortAgreeF (xs:=ticketRows 297989 4104 68 15 0 6 0x1d8ee09265a56f31a119f0075c7e9cf0b6fc9baed90b2ec96f06b2d6c887c237a1e69cfd2211959c32164b493e11bbf0f26b1e26cfee9190b08a75fd75d68b3fd20016c0d70b7575d510b72e369e6125f95f5cb0a3aae082) (by decide +kernel)
private theorem nj2I : nao3 1441781 1822023 4 4 :=
  shortAgreeF (xs:=ticketRows 297989 4104 68 16 0 8 0x75ce93793339f3277fe9e78a6f3519f01247abba8b000b602e9dd9b2c47814990b3518d2463661ed8f06aadee20163db1f4c450668f236389a2aaf8f2a8dbcdaf859ab458a18d265fbd2643a303e5e1e5920269b62f18d339a18d8abaa5da39bcc7d258ae61275a9b6e27f808eb90d60c7b68d17fb54) (by decide +kernel)
private theorem nj2J : nao3 1822023 2258350 4 4 :=
  shortAgreeF (xs:=ticketRows 297989 4104 68 15 0 10 0x25d15200fdb272b7ec9482b944eb5b38b28885f824a9f368cc156a1b5bca7d3408a34e766872abdaa8507ae5d6979eab2845788465b0669a812cb6dc04e95da88ad5b26d093453f670974be6de6dff83b20a0b059d9f0630c489339586a7448403788cb8f2c6e667c982b343c53e32bbb07c076ae2350a4b6605e19e0ce11173d93a41bdbf5a54f41b77ab2edd859e81c8264) (by decide +kernel)
private theorem nj2K : nao3 2258350 2603651 4 4 :=
  shortAgreeF (xs:=ticketRows 297989 4104 68 15 0 10 0x1e67d8864df385cdb58af9b74f7504f33ec010e189162138638dba7503b7e535df3c9e3a43c347846a9372f9bf29adf4410dbbf92e85735499eeb2064d676ca95170013b0599e4c22c90326b01a69e5bacf9185ccf25b2ec83eb563e86351d2624ae48e12aa39c401a94577159590ea368458925e0a419d3b80ffea2b01dbc8a2247b52328fa96a9ca1b6329f19a962231da0) (by decide +kernel)
private theorem nj2L : nao3 2603651 2758392 4 4 :=
  shortAgreeF (xs:=ticketRows 297989 4104 68 14 0 4 0xe0d2db893b30347e6dfcc9daa16f7e47ed36c65b8af85f3c08972945bbe47ecf6909fc5019f0a989728dd1de906cb86925def0122ee8e1a8747f) (by decide +kernel)
private theorem nj2M : nao3 2758392 3030863 4 4 :=
  shortAgreeF (xs:=ticketRows 297989 4104 68 14 0 6 0xc56f049553539c6eea834002e3f4ebe9b03ef766bff6b711c46d2e25abc012fbfa8f9e73a48a8146a2d5be7cd56f3cc75caa86a688ec632c8aabd04aebb666f1d958ca8085c2bb96fd226e3c022c1d66d18ba0a4aae833) (by decide +kernel)
private theorem nj2P : nao3 1441781 1863483 5 5 :=
  shortAgreeF (xs:=ticketRows 297989 4104 68 16 0 9 0x1cbe2543d4e645fb68e4a5e69c6f3a85df93585fd4b3d5254437846f023a3846475fc425c8c4f7839db9b254a8f0690c905fb565c9e9828ea6ad17a7d223f15f7456181d844a369a4ffea73d8e72cb531f192cc118cc6728a6cb3e32c99dcde2136f3a22e9917b8bd1e8b2790c28130a53b68aa61e46b0bda284237c69a4439ab27e9805be) (by decide +kernel)
private theorem nj2Q : nao3 1863483 2288809 5 5 :=
  shortAgreeF (xs:=ticketRows 297989 4104 68 15 0 10 0x1bd752985154c854eb7e3ac145d950eb2e8e32cd7daf4685d8d5b22460d7c2343628d5196f3f659aaa90c3d2c2ec9fdaaaa0d2294810953a8324f63484f208fc16fcb895d334a403ffb326e725962e67ea4cd84d9f9f76bda6c935df2088aec18bfeccd4f66bed878994ce4d284ed92d2a65a7890f6eab4bf1d277f92c40ce83dd3b1b97999e5a4369f905d20f6e5eb1d0810) (by decide +kernel)
private theorem nj2R : nao3 2288809 2663667 5 5 :=
  shortAgreeF (xs:=ticketRows 297989 4104 68 14 0 10 0x985acd4500ce7ad835fe094a8a4f29d62c94b43eb27fa8d07cdfa83b849d62c52d0c6a3b190201cdfa7d217a42ec10430c279ab035bcd8a768a9a42ebceef434ea0084454d8a6ff3caf82b8d515ed8fde54e08d1a695ceb626b1d023ed9e0321cd920a5da60be1aaa6a9e23a1888e7051aa51ef2c8aea316b2f46f30fbf8d14a46384d3869bd696c7bd6513ea50ea3a816) (by decide +kernel)
private theorem nj2S : nao3 2663667 2798614 5 5 :=
  shortAgreeF (xs:=ticketRows 297989 4104 68 14 0 3 0x8c6ae1b6144a0e52878dca2aab41593cad975ce1dedc3ce3849ba9e13a985ad14d5e30e674c4b1c94a90e5f) (by decide +kernel)
private theorem nj2T : nao3 2798614 3030863 5 5 :=
  shortAgreeF (xs:=ticketRows 297989 4104 68 14 0 6 0x7abb0498d367741586298002e3f4e78a702598b25da344c2946fadfd087fbefa23af0a9bf73385c68ad2ca67feaf1eb6f106cf9f9c98612c59cb870ae9c9c788f469941845aab86f0870ae5c2d1cd57cb5af605aab1d83) (by decide +kernel)
private theorem nj2U : nao3 1441781 1947062 6 6 :=
  shortAgreeF (xs:=ticketRows 297989 4104 68 16 0 9 0x6610446e27b9980095921db5b500019705c4dd9268a9f9d7b274d15e64fe560a2aab77ccc317de49ca07d00079421ddc3e857b84e479070328e9e6a4a7f325a6baea9cc5db9b78c9adf5915aecf2826b4d2547606bd572ed6e415a1ee93352c47de341a8c38dd908ee3abfec845b19528bc680023a4ee32f822a88695325f251991fba) (by decide +kernel)
private theorem nj2V : nao3 1947062 2351560 6 6 :=
  shortAgreeF (xs:=ticketRows 297989 4104 68 1 0 10 0x34f09341b5ecdd6f408811f0e3e9763cc05d9eeca76162232eb5d27bca2bd9a611daf2c445aa59a4144c2de7f3d95b357289ee8f44a7f2a3c6a15da80ab90e448e825fda895e0d3997d5121157fcf75787865cf536c734d40c4db9d58b3cd7c04929d76887f0d033722679416192f67ace4f86aae6738c097d5ef36679969e576a) (by decide +kernel)
private theorem nj2W : nao3 2351560 2403132 6 6 :=
  shortAgreeF (xs:=[⟨283148,4661,2403131,195389871305576792285,1⟩]) (by decide +kernel)
private theorem nj2X : nao3 2403132 2809970 6 6 :=
  shortAgreeF (xs:=ticketRows 297989 4104 68 1 0 10 0x171bacdf3c7aec733252157038adbce14ed782b9786c9daa1d3e5aefa0bb78b94114793b535b67b4c9b8cb854ec2fe4258a4f8a365d78333e2e88940070d43bedec3dec708deb335960db27b18ed7847e61ecc3566e61a94dd683ad1f9dbbc6b05754c3369893d356e6223b8d932e6d88ed2ba57ea9dcf8e0b017b59811da50ff5) (by decide +kernel)
private theorem nj2Y : nao3 2809970 2916158 6 6 :=
  shortAgreeF (xs:=ticketRows 297989 4104 68 0 0 2 0xbcd7eb103004c2c0d18ab1fcf6eae4cce080f97aa9c5b2ba3a4) (by decide +kernel)
private theorem nj2Z : nao3 2916158 3030863 6 6 :=
  shortAgreeF (xs:=ticketRows 297989 4104 68 0 0 3 0x30499600706bc6c878002e3f4ec0fcc47e1bd36f1391bab89626fbf46e6a76a39b9286a2d5ad6) (by decide +kernel)
theorem nBx5 : LocalPlan 590 11 6 := ⟨298000,119426,2051339,4104,66573398077667611793208,ngv7,((((nj2z.join (nj2N.join nj2O)).join ((nj20.join nj21).join nj22)).stack (((nj23.join (nj24.join nj25)).join (nj26.join nj27)).stack ((nj28.join (nj29.join nj3a)).join ((nj2A.join nj2B).join nj2C)))).stack ((((nj2D.join nj2E).join ((nj2F.join nj2G).join nj2H)).stack ((nj2I.join nj2J).join ((nj2K.join nj2L).join nj2M))).stack (((nj2P.join nj2Q).join ((nj2R.join nj2S).join nj2T)).stack ((nj2U.join (nj2V.join nj2W)).join ((nj2X.join nj2Y).join nj2Z)))))⟩
end
end Aster71.Bevel
end
end
end
end
section
section
section
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Aster71.Bevel
open Swell
section
private def nr24 : List Node := unpackNodes 86 0 9 18 64 1 6364656 0x19932d672cbbad645b9594ffa4aeee292b71169accdbbd0326f48037ee4566f4cfad12aa20094962076ea1d69b17c56a3a7456b0ac2b55944d66a4afad5257b5940e54aebf9f2b66ee0acbcbdb041db04012341d6631d0ad0da32006b09a0700ecd6927af5697e1856731fab4d75ed64a4862b93f3057266c8ac4ac015c8f7d2b1161e57216c8ae3fc31587ac12b8e8f8561bdf8ae34dd95c63562b0bc0c5715e38ac290595c4bf22b88aca560fe6cae1c83158330f2b859665709868ac062a95c00002b000005700000ae0000158c6cc2b985c655 (unpackNodes 86 43266 10 20 40 16397 11564455 0x21e087b687616eda1c6afb58719deda1bcabb686a4fed61a71bb68648fed618e83b686038eda1695fb5858a6eda151bbb684daced612bebb684378ed60ffb3b6839adeda0c2c7b582b78eda08d7bb681854ed6042ffb6803dded5fe8a3b67ed06ed9f7157b57ce31ed9ee7d7b57a7aaed9e42f3b6774d9ed4d70a9b02ab5956800000001faa740ca7e4d5a14be92b42895c56 ([]))
private theorem ngw0 : LocalCard 590 14 6 122000 51781 686866 1524 2415029647392488475565 := by
  have hp : localPageMix 590 14 6 122000 51781 686866 1524 0 6364365 nr24=true := by decide +kernel
  refine localRapidCard19 hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem nj3X : ShortCoverage 590 14 6 122000 51781 51781 51781 6 6 686866 1524 2415029647392488475565 1834994 2737864 0 6 :=
  shortAgreeF (xs:=ticketRows 121986 1524 63 0 0 9 0x172394f9d20a138e8a8a9c6c7b5618ecd596394ec6394289ed8a11d1fc8f1247638e9ac8cab58e1856015bdeb9c24a7951536385dfdd4c750901a3c71ea6404a57bca6fb5c7ed13d8ad14720d4d97be8e047a84162e7e2d7a885a2eb422393fc60737b38eac94e1bf953e1e6d79) (by decide +kernel)
private theorem nj3Y : ShortCoverage 590 14 6 122000 51781 51781 51781 6 6 686866 1524 2415029647392488475565 2737864 3565721 0 6 :=
  shortAgreeF (xs:=ticketRows 121986 1524 63 0 0 8 0xd9e241fc956a27c429db344c6b8e2ba8aaf12f0b140d56faf4a48ebfed3a6c030d1672bc19c31d648928c730c6231e1fec9edf3eca0d7208a3e582179e2e7f224c0d15bc8260ba8fa30611f4225cb722b9245a09bb7abfbfe25ec78d98aeab65d2) (by decide +kernel)
theorem nBx8 : LocalPlan 590 14 6 := ⟨122000,51781,686866,1524,2415029647392488475565,ngw0,(nj3X.join nj3Y)⟩
end
section
private def nr23 : List Node := unpackNodes 1 0 11 19 64 1 15577101 0x3b2ccc025d8d26623150a68e75d100ada99b332d956337857fc02dde47004afb58ccaeb7ccd75b0dc017f16499d4ff519acef0f00b28a94000032000317a1c02c0ca50052e65199702749a2d8284018d77acd08b8d0cda9fd50068e69c021faf832df364b3595653009574026637c5866a16a4c027d163004be9c99a2e362668b28d1992b420668a693199283566689a9599a24f906648dd499a21bf466480b819a1e6fa664004a0001cbf46646c6e99a195146645e8819a15de06685028199124b266841c81990ea9c668335019a0af50664145899a00000664000019a0000066800001993b042668e909998 (unpackNodes 1 479 12 21 43 36954 26759639 0x2b5bd733f5a8ca99fad1ad4cfd66d5267ab2edd33f590e399fac4f4ccfd600e667aaf50133f571f999fab34dccf557c1667eaa8ed33f5491599fa9d4d4cf54be2667ea425133f50f5d99ea8049ccfd3b84a67e9b3b733f4c19099ea55b64cfd242b667e8e21533d4528499fa1722ccfd017ba67e7adab33d3a67499f9b6e14cfccb75267d2f6de99e7d8904020c5e906598f31ccd8f735c80249940266188668cd9e65d1004f0fee80200000000 ([]))
private theorem ngv9 : LocalCard 590 13 6 298000 123186 2090042 3422 77644911011291190970271 := by
  have hp : localPageMix 590 13 6 298000 123186 2090042 3422 0 15576811 nr23=true := by decide +kernel
  refine localRapidCard19 hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private abbrev pageRange2 := ShortCoverage 590 13 6 298000 123186 123186 123186 6 6 2090042 3422 77644911011291190970271
private theorem nj3C : pageRange2 1703923 2496663 0 0 :=
  shortAgreeF (xs:=ticketRows 297987 3422 68 16 0 10 0x683cb8b874db89906a309a8c986259aaf6d6162e50552009e0a9924ee826fb7b25eb17503bce3c04a3c8f11b9c1a2be80e5e22f830ad2ae2a2bb78742aac674720a6d2077ffb628632a1e046a51c93a09cbfdfb132e205dd874e6a60e3908b3519760ac927cbc21fbde8bbdd769545a0062b7d9e0038841aa0087ae7c367f5e62dda73cc363e7e713b2aca9483e03f3c09b8c29) (by decide +kernel)
private theorem nj3D : pageRange2 2496663 3316692 0 0 :=
  shortAgreeF (xs:=ticketRows 297987 3422 68 15 0 10 0x29f86d26b6ae8f4790c162e96537a74db75a6c4729b08e83ffdb4b133f3a5f7a621df4d1571cf914d457f4edd7f9cf9474ac44bb012b4684ba7f0ec0766116699855a913153c45aab5777872290a005952fe5a59d92c0b93bcb38b31dd15abfb4d2410f95731462a9c2082306710404c5584ea65b4b0ce5f7ac271b4c3299674bd50d97d8406ef26e0213e99e485e562742aa) (by decide +kernel)
private theorem nj3O : pageRange2 3316692 3387435 0 0 :=
  shortAgreeF (xs:=[⟨299753,4187,3387434,255103528620105912032,20658⟩]) (by decide +kernel)
private theorem nj3Q : pageRange2 1703923 2474512 1 1 :=
  shortAgreeF (xs:=ticketRows 297987 3422 68 16 0 10 0x64f7b7ce2533c3ea2a30da7c97083da392d2acd5876062bba3a96249ca56d71b1aa194ddc20a1502b9e8ddcedb926bb744327a50e0900edf22726b6e61abb5f4c9ac893e72cb56852161d522a3e24bb62d0bfc0632c203f637d8ba5ba3fa89ea53685ac8c7c4251fc568a7e6503435dd4bf77b9de1c580139f61b60b076543f1edcc72cbda508a6f10aeea0d587302bbd1b58e4) (by decide +kernel)
private theorem nj3R : pageRange2 2474512 3273445 1 1 :=
  shortAgreeF (xs:=ticketRows 297987 3422 68 15 0 10 0x25c86c44168922447f7912dc63e5c93aeb54e9324a44101e3a1afb0b30a9c7ba3a36577357d413dad257b998531bce86d1183c6d9df507a6b8cd5a954e58da3bc5088ecf623bc59e6f964431f4bb49ecd36c6d9a252bb3a2bc4b89872363deb89c14f0e154ba95eedc154792dc12426b18846a54992f295f2b72de5863bc1a04b85063217e66eb5ac9bd9f028d9f25326e779) (by decide +kernel)
private theorem nj3S : pageRange2 3273445 3387435 1 1 :=
  shortAgreeF (xs:=ticketRows 297987 3422 68 15 0 2 0x2790ee74f2d56004cd89780067605528bf707348ba107d0bd517a334384) (by decide +kernel)
private theorem nj3T : pageRange2 1703923 2459066 2 2 :=
  shortAgreeF (xs:=ticketRows 297987 3422 68 16 0 10 0x6176b72bf02a0476dbcfea729616e58f56d01ea1c45d867da7295a45e036da7b0f9a6ffa841638dfb948cd935ca6ab73caa87e25178272dd220e9775b4aab0e8e7054745296b46839b85d64ea0f9dc2d50a8e9cc3291ffa4f801fa4e1baf130d40dff3c887afb86064687fd50eabf660d7d3791da67f8c7a9e8ff3b0886839a16dca71983e60166ced0be551e7ac827b89b259f) (by decide +kernel)
private theorem nj3U : pageRange2 2459066 3265014 2 2 :=
  shortAgreeF (xs:=ticketRows 297987 3422 68 15 0 10 0x21da6c1943b699461164f2db63a3eb236b533872db2a814ed41aeb08a7d912ba2a4c7b4a37df86b8d1d7a182cd13cdf06c17a7153eacc79cb7ee36920e5389142a8ac7821a3b759682b5a9b1c45a24600f094fda232b6c9daad787e984ea12eebb53d0c5524c3d979c08ac998d1958c284988a3f36eefbdeae82c96bec26292cb34faa4b80e6e8efd070826db7c3a4e26ad6f) (by decide +kernel)
private theorem nj3V : pageRange2 3265014 3387435 2 2 :=
  shortAgreeF (xs:=ticketRows 297987 3422 68 15 0 2 0x23c76e76a810c817ec5c58006760550feb6ed959817df54465578b31d2c) (by decide +kernel)
private theorem nj3W : pageRange2 1703923 2438404 3 3 :=
  shortAgreeF (xs:=ticketRows 297987 3422 68 16 0 10 0x5ddeb6528d357cd2e95d3a6694d40d8196cce65655acfc48c0692a410426a93b0302bb839e813446b888bae05bafeb443781f0e128be06d921c6c0743daa0ff81f36c4602d0cb48287fdef7e9d0b21fb213b5eae3259f9dc583aea41b9f7258f1593c2c7279d17a1eba86a3f3c3304d4eafb771d867294369e4344e9e7739ff84dbe7124de88ce6bd7f77db3c9d11b3b39b0bfc) (by decide +kernel)
private theorem nj3E : pageRange2 2438404 3244062 3 3 :=
  shortAgreeF (xs:=ticketRows 297987 3422 68 15 0 10 0x1fd3ebabfc38efdc9baec2d363003b006b4facfb667f11c8ca9ab3036c4895fa0daf31cadb471f0ecfd776b5c53dcd02c51cdc96b62e878eb6904a527e4c1a72942b1285613b058b5732cdf186b40e68d65c1cd21f2b1160a2ef85329ae557a2b42590ad4e403d2c8bf97125e7265bccbb97ca28d1ac115e3aaa4cdc4e9fceacad4efd0b6acae5e409169d921127ea32659c4) (by decide +kernel)
private theorem nj3F : pageRange2 3244062 3387435 3 3 :=
  shortAgreeF (xs:=ticketRows 297987 3422 68 14 0 2 0xf6df73c044db7512e37440033b02af6f76c46638b102a0a6c97632e05f) (by decide +kernel)
private theorem nj3G : pageRange2 1703923 2405849 4 4 :=
  shortAgreeF (xs:=ticketRows 297987 3422 68 16 0 10 0x569ab4fc61f7ecc9df685a5292d761785ec7b2f65c8fac80c8ae6238a716522af0ea3499c19cf9b8b768a0139b372af5423bfc470f6012d3a150267506a90a5103c69e99c8aca6810725fada9894e70925d24c06f211f336c8a8ea349c07591694f100c6278943e5f968425010c50d772303739d4cc4a6e29df263392916c8630dac70b182f2126bb9e8787304002efa99b0bfc) (by decide +kernel)
private theorem nj3H : pageRange2 2405849 3197164 4 4 :=
  shortAgreeF (xs:=ticketRows 297987 3422 68 15 0 10 0x19f2eabf064ec2031674fb606191d6de7f47d16494f6d22d4dda4af7d5c72859d15d6e28d48fd36cf45718e6bc56cb636cfbc6b778dba778b42c55f88e3f7a26d7212d790bc4a577485098712deba95464b7620a1a2a8edb8c45831ae2340dbe4a4790814b1ba4aacbe72d2183d9c83cb096aa0e03674e5da2031d2eff31944ca24e194d48cae0be77ea5d1ef228a9f25e13f) (by decide +kernel)
private theorem nj3I : pageRange2 3197164 3387435 4 4 :=
  shortAgreeF (xs:=ticketRows 297987 3422 68 14 0 3 0xc6d773c7792e2afb25ce40033b02ac61f70e7edc428f2ca93d7a334beac40b63a5a3b59988e9c496fb2147a) (by decide +kernel)
private theorem nj3J : pageRange2 1703923 2438014 5 5 :=
  shortAgreeF (xs:=ticketRows 297987 3422 68 16 0 10 0x412bb6560312406888052a6294cdf5216acd51348d0d7991a969024179c4e9fb066d3051fc405598b868beeed65b6b57b3dd20f1dfde8ad821dfda676daa77c6e990c09e569cae830fe5ec96a00a04922503792d3259fe0de9137a53af95e12582a3a4c727b7546a7de8a2cd1457e8912893749dd9c4bed0a007e331a5f6257dcdb273cc37c25e72d53004031021153829bbf6e) (by decide +kernel)
private theorem nj3K : pageRange2 2438014 3228332 5 5 :=
  shortAgreeF (xs:=ticketRows 297987 3422 68 14 0 10 0x832f5b140c54bfd75c82194b142ab882f4d861e8e9bc9f99bda930034e92ef40076a8a14b2317c99eaec3f19b9f32c171a17bc106801e2ad8494a64b253726de4a06ac855d72c4537b01f17fe0fcce645b86ce1eab05dabf430a68a242759844d6a13a9c67dce02fd3c88333f4536f865da88720de8af11d0cb244f2cb98e54276b3ff112e58e586cb7d30e0b2a2264f5e) (by decide +kernel)
private theorem nj3L : pageRange2 3228332 3387435 5 5 :=
  shortAgreeF (xs:=ticketRows 297987 3422 68 13 0 2 0x3bb5ba9dbf8b85c295b20be99d815799369ac6b5d736d19aa573b2a243) (by decide +kernel)
private theorem nj3M : pageRange2 1703923 2497289 6 6 :=
  shortAgreeF (xs:=ticketRows 297987 3422 68 16 0 9 0x2e34e5986d8c2aa0a2a0a61b080000b5d2238a2bbcea5e9a5c940a9c0012cb70a0e21455836b28da3ea460004aff67bfbd9003c2bbb7e8b47940012b3ea853c4a66a737ad6a1b9840004aa1d72bce9de08685cb082848e98769e89a687cf87f44af201fc0d5c2a6a4de7b8e31487915bc5a7b01efc25a8891c320944a1af43691dc021) (by decide +kernel)
private theorem nj3N : pageRange2 2497289 3305900 6 6 :=
  shortAgreeF (xs:=ticketRows 297987 3422 68 0 0 10 0xd9e71c2eebcfcc7665c8c9c6af58ff81c1ff804d095b1b10ed1d2df6ee7a3aecf0e569ebf4d933e30bbfe75a63d2b19cae97f7cc4344f4ec804e0da784b5722b23b4762fc4e971669d62c211dc5a7da6f58e58b042876ab96c3093a55b5af6e4c52212a9aa43bf0cea6e1cf9ae341972a1bb5aeec33ce1b155e985252273369) (by decide +kernel)
private theorem nj3P : pageRange2 3305900 3387435 6 6 :=
  shortAgreeF (xs:=[⟨299695,4184,3387434,255151469906697670096,0⟩]) (by decide +kernel)
theorem nBx7 : LocalPlan 590 13 6 := ⟨298000,123186,2090042,3422,77644911011291190970271,ngv9,(((nj3C.join (nj3D.join nj3O)).stack ((nj3Q.join (nj3R.join nj3S)).stack (nj3T.join (nj3U.join nj3V)))).stack (((nj3W.join (nj3E.join nj3F)).stack (nj3G.join (nj3H.join nj3I))).stack ((nj3J.join (nj3K.join nj3L)).stack (nj3M.join (nj3N.join nj3P)))))⟩
end
section
private def nr25 : List Node := unpackNodes 1 0 9 18 64 1 6014735 0x1a6fa6db4671db29bd8af7c9aa0f9af8eda8ab5af1446657c8d276d8d6aedc9be22b4e4695fc09c36ce3d44192e5a57dd17fb6b6a5f6c00d3002cb72db576a3b644e5d5ecb4041a9935dbc09315e1fde4af3795eda58e7db0eb4c5773362bf13fc6d93df98319e88af7c3b36ce97eed8b2735795a88af29ff15e50d72b89d215792f0eaf244115c4607abc8628578fee6ae1e8655e39f42bc6da2578cd64ae183655e2d28abc53405709a20af119415e1f93ab838a85786374af0aafd5e00b92b800005780000af000015c00002bcca775798cccad (unpackNodes 87 44630 10 20 42 15813 11085680 0x22925fc88a086f1e27a6bc789c91f1e2699bc789a57f222567fc7892fdf1e240b3c788d28f1e2309fc88866ff1e20ac3c787ea5f1e1e923c7877c6f221c1b7c786adbf1e1932bc785e29f1e1646bc884ef4f1e118d3c783c8ef1e0c783c78282bf2206357c780a1af1dfe663c77e707f1df507bc87ba48f1cdf039b82c6825840000000210dc424ae66160159352c02b07c592af53584a93095f ([]))
private theorem ngw1 : LocalCard 590 15 6 122000 52710 479957 1678 2576012214301554975727 := by
  have hp : localPageMix 590 15 6 122000 52710 479957 1678 0 6014444 nr25=true := by decide +kernel
  refine localRapidCard19 hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem nj3Z : ShortCoverage 590 15 6 122000 52710 52710 52710 6 6 479957 1678 2576012214301554975727 1966065 3018875 0 6 :=
  shortAgreeF (xs:=ticketRows 121985 1678 63 0 0 9 0x197fff8caec4fe92c502e107ac73e816b11ef8982361623f761241a3a65b050fc198a9fd8af6001e1864de3f4907516dad712e971b465605707e26ee4ab439468dc70305184e92a79fd7f448684e3654772f88ec0d2ada5be88e13beec9714422534f0c35622c842940dc209b9f) (by decide +kernel)
private theorem nj30 : ShortCoverage 590 15 6 122000 52710 52710 52710 6 6 479957 1678 2576012214301554975727 3018875 3744007 0 6 :=
  shortAgreeF (xs:=ticketRows 121985 1678 63 0 0 6 0x3a85f10556bf1d6400072420dcd70d85902103d480037e85be112df452cad29d6059aec576dedacfbf9a268cc08ecf9a8759f063bf6c8139a03863e929a274783f0f5808c035b00287) (by decide +kernel)
theorem nBx9 : LocalPlan 590 15 6 := ⟨122000,52710,479957,1678,2576012214301554975727,ngw1,(nj3Z.join nj30)⟩
end
section
private def nr26 : List Node := unpackNodes 1 0 9 18 64 1 6428711 0x1b225f1b5c3ae32ab74b57f7ca21a54b71a9b24b594f365bcda8b8d95db7189f342cd01c36cc4ed78ce85343d35e05b5f0f9c6ba61b8d6ccbf1ac89de323016b567ff623519d71a0c0fb5105585b9e3bf8d30e2718770d2d3a4456b8bc778ca129440d1335abecbfc675e838c5a54ad8ae625a95202b528e196a4ef8ad497715a001a400249f16a464e2d486a45a90126b51e9b16a3a16ad46dd85a8cedeb5183c16a2d2fad453b95a89a06b5118ed6a1fb22d4387f5a8631ab50aa356a02e32d400005a80000b5000016a00002d4d1435a99ca8b4 (unpackNodes 90 45807 10 20 42 16384 11593355 0x23cc63eb8eed9faa3b2fbea8ecc2fae3a07fea8e596faa38b87ea8e23bfae37397ea8d995faa36113eb8d236faa3386bea8c9acfaa31c6feb8bfb5faa2e863ea8b633fae2b567ea8a61bfaa278b7ea897a9fae22fb3ea88164faa1d703ea86af7fae169e3ea84a72faa0ea5feb82458faa0367bea7f3e8fa8e5f19c92db0a5b800000002206544cb35256d161cc2d82c8a45d2c0215b4adc296c ([]))
private theorem ngw2 : LocalCard 590 16 6 122000 54614 523904 1504 2983837486792847127017 := by
  have hp : localPageMix 590 16 6 122000 54614 523904 1504 0 6428420 nr26=true := by decide +kernel
  refine localRapidCard19 hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem nj31 : ShortCoverage 590 16 6 122000 54614 54614 54614 6 6 523904 1504 2983837486792847127017 2097136 3597526 0 6 :=
  shortAgreeF (xs:=ticketRows 121984 1504 63 0 0 9 0x1ed42d3354c8383907336e4d5eeedffed9c99650444da2662739dc5fe3a3fa325284c6d2cf8225f0f41f5d7a39745edf49b32f88a79d3e76acb2ad2a95d2de3e64fae748be675572c366137a00f40850ad3aea281df15cb273c144b0b8a144cb6d17d800fa65a00ff1d2a241659) (by decide +kernel)
private theorem nj32 : ShortCoverage 590 16 6 122000 54614 54614 54614 6 6 523904 1504 2983837486792847127017 3597526 3922293 0 6 :=
  shortAgreeF (xs:=ticketRows 121984 1504 64 0 0 2 0x82a7e87a0e32d92911eef65d1fbfc596f88084a085cb96135) (by decide +kernel)
theorem nBy0 : LocalPlan 590 16 6 := ⟨122000,54614,523904,1504,2983837486792847127017,ngw2,(nj31.join nj32)⟩
end
section
private def nr27 : List Node := unpackNodes 1 0 9 18 64 1 6006983 0x1bd88f2d5e615ac259d14da2ef9559acdb8ac5f2deafe9cbd2f4794530196a9ad7b7e6a43ca7981224a22a2e31b29e56163dc9006bc017f8b72eecf2e524b82b66d64a27643a72a2b31b71151a5ca7a6b9543bff287d7e2d3e2a76f956ff96ac00448e05b5bc3505ca7eb4f9460ee2dcbc585b96d6eb72c00d6c558f2dca43d5b001c400278a56c4c682dc92785b91686b6215e16e3f652dc78005b8e106b61a8a16e3188adc5b695b0a954b7135456e22c4ad83e705b86dc0b70ab956e00002d800005b80000b7000016c00002dcd3cf5b99f26b5 (unpackNodes 1 502 11 20 43 16533 11440742 0x27063a274dec744d9bbb989b3780f13a6dec626cdabcc4d9b55d89d3612b1366b78a26cd57dc4d9aa1f89d34911136683ba26ccfa444e998d989b3289b1366465e274c50044d9842889b2fb891365e3e6274b78bc4d966a389b2bef513a54bda26ca3bd44d93cd389d258b91364713226c8519c4d8f7cc89d1bce713519a3d139d2881cb0b4600b25cef65c0e6134e5111e791216eab17071876728e0eb4e480000000 ([]))
private theorem ngw3 : LocalCard 590 17 6 122000 55115 559519 1573 3100544235201230409043 := by
  have hp : localPageMix 590 17 6 122000 55115 559519 1573 0 6006693 nr27=true := by decide +kernel
  refine localRapidCard19 hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem nj33 : ShortCoverage 590 17 6 122000 55115 55115 55115 6 6 559519 1573 3100544235201230409043 2228207 3630079 0 6 :=
  shortAgreeF (xs:=ticketRows 121983 1573 63 0 0 8 0xfd432c10bf45691e2a5bb1ff7ab0ec0c8d9b64ad1acd32fb7b5e24bd795fffb80fc6467b9ccc4c02a555385cc7a2feecddf7f554dc921e1604a56d4df6c50666f8b8282412c2ad92bf470bd2848bb648a99b523f4195cf30f522ead380ec26da91) (by decide +kernel)
private theorem nj34 : ShortCoverage 590 17 6 122000 55115 55115 55115 6 6 559519 1573 3100544235201230409043 3630079 4100579 0 6 :=
  shortAgreeF (xs:=ticketRows 121983 1573 64 0 0 3 0x22600c017db42f32013be91e286f4dbc88c7602ed0acf371960a45cee96da06fd43eb9fc0f) (by decide +kernel)
theorem nBy1 : LocalPlan 590 17 6 := ⟨122000,55115,559519,1573,3100544235201230409043,ngw3,(nj33.join nj34)⟩
end
section
private def nr3o : List Node := unpackNodes 44 0 8 17 64 1 3516748 0x6656ac72e0f65929db2500e16bb75167120565359e85271580df242c6f0eb6449e5009432c35af02c9ad48b28e332daec3d955112c69b496544feb23fe016af06566646364ecd9851d9300c6ff6c623f764361b0167fc42be63ac91e88b25d2b2d6f585933db2c49ebe5a4cee2d25389691c80b08ac65a42ca2d2014168f338b0759e5a38122d1aa5968c7c0b05f605a2cd12d14bc1609c20b4482a5a211d2d0ee51606c84b4302e5a15092d08e39603604b400005a00002d00001600000b4cc445a63142b (unpackNodes 44 21674 9 19 40 8429 6082183 0x8b3bbe98acd3e88aec3e98a793e88a92de98a1a1e889e5fe889f57e989729e88979fe988ee7e888ebfe988565e888015e887ec1e98742be8871d7e986633e885e4fe885a07e984c4fe884651e9836c3e882e9fe981cb5e880da1e880113e97ea51e87d9b1e97be71e87a877e978741e8362dede2b0ceb200000002010e862a3a2b214d7e590a5ae2d ([]))
private theorem ngy0 : LocalCard 590 9 7 61000 22818 379541 789 119883446210400747415 := by
  have hp : localPageMix 590 9 7 61000 22818 379541 789 0 3516458 nr3o=true := by decide +kernel
  refine localRapidCard19 hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private abbrev pageRange29 := ShortCoverage 590 9 7 61000 22818 22818 22818 7 7 379541 789 119883446210400747415
private theorem nj8A : pageRange29 1179639 1442003 0 7 :=
  shortAgreeF (xs:=[⟨52866,960,1442002,259329248082744161,0⟩]) (by decide +kernel)
private theorem nj8B : pageRange29 1442003 1574157 0 7 :=
  shortAgreeF (xs:=[⟨53342,934,1574156,267677289131804356,0⟩]) (by decide +kernel)
private theorem nj8J : pageRange29 1574157 1708304 0 7 :=
  shortAgreeF (xs:=ticketRows 60991 789 58 0 0 2 0xf549f0a77b24bdc3c9a110ff3dbdab2dcaa6dc3c19ae7b) (by decide +kernel)
private theorem nj8K : pageRange29 1708304 1793309 0 7 :=
  shortAgreeF (xs:=[⟨53986,885,1793308,281575122615000799,0⟩]) (by decide +kernel)
private theorem nj8L : pageRange29 1793309 1906206 0 7 :=
  shortAgreeF (xs:=ticketRows 60991 789 59 0 0 2 0x200fe2791a182ab8623a2c3afef809022a059f8311cae5a) (by decide +kernel)
private theorem nj8M : pageRange29 1906206 1991875 0 7 :=
  shortAgreeF (xs:=ticketRows 60991 789 59 0 0 2 0x20a9c15ca05b9d104a3cc985040705bc480a298251e0c8e) (by decide +kernel)
private theorem nj8N : pageRange29 1991875 2090162 0 7 :=
  shortAgreeF (xs:=ticketRows 60991 789 59 0 0 2 0x215c8ae970f09b804d3fc9630911058321d491c261f682d) (by decide +kernel)
private theorem nj8O : pageRange29 2090162 2175167 0 7 :=
  shortAgreeF (xs:=ticketRows 60991 789 59 0 0 2 0x21f54d20b0e768003642617d0ddf53c76c4a0281aa0b438) (by decide +kernel)
private theorem nj8P : pageRange29 2175167 2267477 0 7 :=
  shortAgreeF (xs:=ticketRows 60991 789 59 0 0 2 0x229d5ac95d2fff60384532a9129a145a6ca87d01ba1fb17) (by decide +kernel)
private theorem nj8Q : pageRange29 2267477 2347167 0 7 :=
  shortAgreeF (xs:=ticketRows 60991 789 59 0 0 2 0x232c5deb4e08a1002147a13d174b21704a8f78410233f5a) (by decide +kernel)
private theorem nj8C : pageRange29 2347167 2438147 0 7 :=
  shortAgreeF (xs:=ticketRows 60991 789 59 0 0 2 0x23d1d5c9a946b358244a68051c29e05488e4ad411a49095) (by decide +kernel)
private theorem nj8D : pageRange29 2438147 2513853 0 7 :=
  shortAgreeF (xs:=ticketRows 60991 789 59 0 0 2 0x245a0d0e1914b6980e4cb77920df967748f681806a5d4d8) (by decide +kernel)
private theorem nj8E : pageRange29 2513853 2606212 0 7 :=
  shortAgreeF (xs:=ticketRows 60991 789 59 0 0 3 0x4a0349eb6d190470229f120e4e3cfdd719a36b8114f0a71250658a35c7624407a6f531) (by decide +kernel)
private theorem nj8F : pageRange29 2606212 2674901 0 7 :=
  shortAgreeF (xs:=ticketRows 60991 789 59 0 0 2 0x257dc444775944300051a1a929f6719d89bb03400284836) (by decide +kernel)
private theorem nj8G : pageRange29 2674901 2754200 0 7 :=
  shortAgreeF (xs:=ticketRows 60991 789 59 0 0 3 0x4c1a0596ced7db3000a81a5e5ff811bc56996e80053d2992dc36032bbbb5b000294f59) (by decide +kernel)
private theorem nj8H : pageRange29 2754200 2823391 0 7 :=
  shortAgreeF (xs:=ticketRows 60991 789 59 0 0 2 0x268b59f43979ef58005629bd329907d2e6bbec8002a9d39) (by decide +kernel)
private theorem nj8I : pageRange29 2823391 2852577 0 7 :=
  shortAgreeF (xs:=[⟨57688,789,2852576,349062304563811647,0⟩]) (by decide +kernel)
theorem nBz8 : LocalPlan 590 9 7 := ⟨61000,22818,379541,789,119883446210400747415,ngy0,((((nj8A.join nj8B).join (nj8J.join nj8K)).join ((nj8L.join nj8M).join (nj8N.join nj8O))).join (((nj8P.join nj8Q).join (nj8C.join nj8D)).join ((nj8E.join nj8F).join (nj8G.join (nj8H.join nj8I)))))⟩
end
end Aster71.Bevel
end
end
section
section
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Aster71.Bevel
open Swell
section
private def nr3g : List Node := unpackNodes 1 0 9 18 64 1 6341796 0xf58035640dfe98d1be53f3d64fb054333ce0dfd1f0f6528f38b39498eff1e67df93a88589d6a2cd827eef9cafd8625d78b2baf777f6e8d6fecd61dfd7941bf44c1164cbe3c3297ccdfc051d641fe7cb337136fe5753df8e8725872b7ecd12b5efd3bc78599ceeb37b6277ee7236f8b14a5995638b229751645039ac89af95912acab223ee964455c2cc8412590fc3cb21e0556438faac86bbf590cae8b217c59642c8facc52175909704b211371641f13ac837645906128b20a7c1660310ac800005900000b2000016400002c8cdbd59195aeb1 (unpackNodes 90 45778 10 20 41 16570 11636852 0x8ca52f663216fd98c646f663103fd98c1b4f662fccbd98bc84f662e6a7d98b45df622cd53d98afd1f662b02fd98a7faf6628e67d989eddf66266ffd9891fcf62238afd98879af66201c3d987898f661c007d98668ef661708fd984e7cf6210f7fd9835acf660975bd98141bf66000c3d97e9baf65f4143d9383286fcb2a956600000000848b50c2bf07598566e0b20ac2d168ac81966 ([]))
private theorem ngx2 : LocalCard 590 10 7 122000 46067 757062 1567 1956391698835657089867 := by
  have hp : localPageMix 590 10 7 122000 46067 757062 1567 0 6341505 nr3g=true := by decide +kernel
  refine localRapidCard19 hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private abbrev pageRange46 := ShortCoverage 590 10 7 122000 46067 46067 46067 7 7 757062 1567 1956391698835657089867
private theorem nj7O : pageRange46 1310710 1684073 0 7 :=
  shortAgreeF (xs:=ticketRows 121990 1567 62 0 0 2 0xf868e818d7349a608499b268f521739e724b3d949e18ce22) (by decide +kernel)
private theorem nj7P : pageRange46 1684073 1891268 0 7 :=
  shortAgreeF (xs:=ticketRows 121990 1567 63 0 0 2 0x208dc9ebcc4d17920dc39b786fdf3661d113f5d206b1b27f4) (by decide +kernel)
private theorem nj7Q : pageRange46 1891268 2078539 0 7 :=
  shortAgreeF (xs:=ticketRows 121990 1567 63 0 0 3 0x43d249a3d87cdac31607edd2a1a38d996a3c7cb10ae3e4c0d085781de4372821c549de45b) (by decide +kernel)
private theorem nj7R : pageRange46 2078539 2252527 0 7 :=
  shortAgreeF (xs:=ticketRows 121990 1567 63 0 0 3 0x4657396a6204130a10c897bba2c853d22680e54d883431ed1130a1b09d0dc58803fa0b582) (by decide +kernel)
private theorem nj7S : pageRange46 2252527 2426515 0 7 :=
  shortAgreeF (xs:=ticketRows 121990 1567 63 0 0 4 0x91b8865c404d24f2179283494896b465eb026b900ba92f7c23e3a46f336cfaa605947c8151c0c9bf6e817cb682b231484) (by decide +kernel)
private theorem nj7T : pageRange46 2426515 2600503 0 7 :=
  shortAgreeF (xs:=ticketRows 121990 1567 63 0 0 4 0x96c2ea6d377f82480dd3d71b4b1bddaf5f53d36206c9d96525264a98ac8b15620324d175d2622715663dd97d817a5bc28) (by decide +kernel)
private theorem nj7U : pageRange46 2600503 2770225 0 7 :=
  shortAgreeF (xs:=ticketRows 121990 1567 63 0 0 5 0x13759bad89af7dbb4092a45309b2b319ab8bf0dc00455008ccd106d5a79185e4001ca5d4fe64427038daf08ec00c51cb0130560bfbde26cf7c1ca868fc) (by decide +kernel)
private theorem nj7V : pageRange46 2770225 2913893 0 7 :=
  shortAgreeF (xs:=ticketRows 121990 1567 63 0 0 4 0x9fdea13f67f730ea00163b324fc1bce8d21c216e000b11b2e793155f755502740005747f33a0df9e263ac66e00aaaf8f8) (by decide +kernel)
private theorem nj7W : pageRange46 2913893 3006970 0 7 :=
  shortAgreeF (xs:=ticketRows 121990 1567 63 0 0 3 0x514d97f67d53b1a8000b787e687cc4eb37762d398005b15c541afa6b23bb9a2ac002cf7c0) (by decide +kernel)
private theorem nj7X : pageRange46 3006970 3030863 0 7 :=
  shortAgreeF (xs:=[⟨116755,1567,3030862,5883899570308794040,0⟩]) (by decide +kernel)
theorem nBz0 : LocalPlan 590 10 7 := ⟨122000,46067,757062,1567,1956391698835657089867,ngx2,(((nj7O.join nj7P).join (nj7Q.join (nj7R.join nj7S))).join ((nj7T.join nj7U).join (nj7V.join (nj7W.join nj7X))))⟩
end
section
private def nr3i : List Node := unpackNodes 91 0 9 18 64 1 7332958 0x1aa555cb4bf0b96857372522c0b8f743aeb2ebbb950533152850c058c2f5cb0a88b89346201994c62d78e45c9bc745ca4de25eb50b6e561485c6b31ab9542397241da4bac3592ea78b0b8bd8af161e24c03274c5ca3719b90da20006c0b22d023d5c928455c981fc5e73312e4d70ddc4a4562f13cd25d26540ba4a761788ed92e9130a5d21340bc3f4d174790d2e8e6de5d1b94cbc33fb17462252e8b9805e15930ba28279744aa62f088445d0f7f8ba1be797431d52f056925d093f8ba0e3d17800002e800005d00000bc0000174d3092e9a0925c (unpackNodes 92 45263 10 20 40 17508 12648887 0x241703f69033dfda4024bf68fdbcfda3eaebf68f785fda3d06ff68ee3afd63b243f68e863fda38fb3f68df1efda367dbf68d467fda330dff58c7f0fda303bbf68b952fda2c43bf68a80dfda278e3f689155fd621ec3f687abafda1b1c7f685ca7fda12cabf6837bafda08023f5809e0fd9fbaeff67d034fd8e0c39cd2c91a5c400000002119b454aed79711583a2e02ab9c5d ([]))
private theorem ngx4 : LocalCard 590 12 7 122000 47394 737708 1420 2309779432683533314670 := by
  have hp : localPageMix 590 12 7 122000 47394 737708 1420 0 7332668 nr3i=true := by decide +kernel
  refine localRapidCard19 hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private abbrev pageRange56 := ShortCoverage 590 12 7 122000 47394 47394 47394 7 7 737708 1420 2309779432683533314670
private theorem nj73 : pageRange56 1572852 1990186 0 7 :=
  shortAgreeF (xs:=ticketRows 121988 1420 63 0 0 2 0x2334a7e4ae314df01613cbc5313cb7d7914aed1b0e31cde3e) (by decide +kernel)
private theorem nj74 : pageRange56 1990186 2346130 0 7 :=
  shortAgreeF (xs:=ticketRows 121988 1420 63 0 0 4 0x97f36e965bfb248442d1e648cae82f1a90ef0a542788afb264ddedc8de0e559f9374338832056b1722cf6f924b39ffd35) (by decide +kernel)
private theorem nj75 : pageRange56 2346130 2712698 0 7 :=
  shortAgreeF (xs:=ticketRows 121988 1420 63 0 0 5 0x146d17356d738b9c05ea96479a11c30b0f2340df83a9420f8cf614a37fa39b3fb1cc9c7da671c1f6acdfca4460e14bf9c334917c46216e33748824ef19) (by decide +kernel)
private theorem nj76 : pageRange56 2712698 3094659 0 7 :=
  shortAgreeF (xs:=ticketRows 121988 1420 63 0 0 9 0x15eb27dabdb92c2643c2f3882ae093c690a09de7c1d574a4f5673b6dd5ce3de5612eb80d6aaeea0a47b1d12c209f5ae42d551b794636f2a3984eace0d2a9387f5b53fcee1226561d66d407b337a2c8f3a112eaea6269bb4787e5cb30870c556308b4b7e530d5766794c612a8701) (by decide +kernel)
private theorem nj77 : pageRange56 3094659 3387435 0 7 :=
  shortAgreeF (xs:=ticketRows 121988 1420 63 0 0 7 0x5c3a46b974ae45a8000cec0aadbeaf3edf1e9af905b65df656b7e79afdf5024042c32573ab478769c35a32b3e1598dc6959901012fff04c200a4c43f6ac797df9169bae2a87e60e7c3614d32a0578233743dafd9d5) (by decide +kernel)
theorem nBz2 : LocalPlan 590 12 7 := ⟨122000,47394,737708,1420,2309779432683533314670,ngx4,((nj73.join nj74).join (nj75.join (nj76.join nj77)))⟩
end
section
private def nr3h : List Node := unpackNodes 91 0 9 18 64 1 7016987 0x1ac505bb5229b7e92a96f52f0cb6fa1cae73618b7d0f651228fb8058f65dbb14ceb793688009b456297d935bdc1ea5ba56785db7942df66845babdf3b7d58936f430f8b8c6aa2e285c4b7bea17131ef14032cafdba4352b78e06c006e9c62908565bd2f4e5b98c185d762aadedcd85b8a9152e9461a5c27774b84c4c170933d2e11b9a5c22124b841b11747cfb2e0ee765c1c598b835c097065882e0bf005c16598b829d61744cfb2e08d6a5c10180b81d0017033952e05a3c5c09b3cba0a0a17000002e000005c00000b80000170d20a2e19e7a5b (unpackNodes 91 45283 10 20 40 17397 12415345 0x24cc3bf093303fc24a623f08f2ddfc23c04bf08ed1afc23a7bff08e451fbe38bbff08df11fc236baff08d675fc2346aff08cc80fc2312ebef8c0e9fc22e98ff08b34dfc22ae6bf08a335fc226827f088dd8fbe213f7f0878ddfc21adf3f085cb0fc213117f083a01fc208e43ef80ecdfc1fd4a3f07d842fc0e22adcb2cd245bc0000000215e3450b00456f15ac92dc2b5405d ([]))
private theorem ngx3 : LocalCard 590 11 7 122000 47094 738030 1328 2188650244675789632164 := by
  have hp : localPageMix 590 11 7 122000 47094 738030 1328 0 7016697 nr3h=true := by decide +kernel
  refine localRapidCard19 hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private abbrev pageRange61 := ShortCoverage 590 11 7 122000 47094 47094 47094 7 7 738030 1328 2188650244675789632164
private theorem nj7Y : pageRange61 1441781 1900758 0 7 :=
  shortAgreeF (xs:=ticketRows 121989 1328 63 0 0 3 0x4428506a278d3cc93d27403561ca325a68f2d2ae9e738df23062fff9b1021afcd0d1a68c2) (by decide +kernel)
private theorem nj7Z : pageRange61 1900758 2235452 0 7 :=
  shortAgreeF (xs:=ticketRows 121989 1328 63 0 0 4 0x929814e11934551663910e1dc82691919b3e191731483e6ce39c83204087fd111bd401619164ff5704bda3428db1e6c00) (by decide +kernel)
private theorem nj70 : pageRange61 2235452 2562179 0 7 :=
  shortAgreeF (xs:=ticketRows 121989 1328 63 0 0 5 0x139420d68bd86eda09da718829a826d34c4eebd0e4dd3055d4c472fe5b2658a372cc9446ca59b0e568701a01e1624807d528fee8b6f0529824c9230ae2) (by decide +kernel)
private theorem nj71 : pageRange61 2562179 2896875 0 7 :=
  shortAgreeF (xs:=ticketRows 121989 1328 63 0 0 7 0x5375082a24b573981e0b0cfaa9716ddd520b5bd60ed57454d49a50da980631af88dab2622a2d69790c6c76b8445d5168d50d80ccd0c0d479d22aa66f5a822f738eb281b101125215253d37172a6ca55804a028118a) (by decide +kernel)
private theorem nj72 : pageRange61 2896875 3209149 0 7 :=
  shortAgreeF (xs:=ticketRows 121989 1328 63 0 0 9 0x160b47adba82391640030f7bcafbf870b41a07ac835584979d756ebb87fade4941a6c0341eb62d5ffbe38568e0d05efc5d58bd3821b485be6466aee91fab340b390fa8a44032d72a5cd50f519eaa7b37681eeb71fb6a432b8bc1d6b5018f55a83c34fefb3fde9acd73c792cb9b4) (by decide +kernel)
theorem nBz1 : LocalPlan 590 11 7 := ⟨122000,47094,738030,1328,2188650244675789632164,ngx3,((nj7Y.join nj7Z).join (nj70.join (nj71.join nj72)))⟩
end
section
private def nr3k : List Node := unpackNodes 1 0 9 18 64 1 8317707 0x1ada2f8f50eef1a9b90bf7da2a459d4df8e8a9cc0947d861c8743c789677889abb2fcd73783bdde3c6df09c8129be615aeabe3b0c57c200b9802b3c1f1d411be341a7980c2e048a75e3f13d183821e0d4c124d1f8e3136f18d8a05f6a90f04fe8378d23bc9097aecc1710e3c6d2a3788a0856093548c02593582482c3008bd06090b8cc02043d823d79b00760d608dfc2c01ab3d823249b005f56608b21ec014ea58226ac30047ca60882e6c00ef01821ab33002f91608526cc008d09820e7530013436080000c000001820000300de2f609b4acbf (unpackNodes 96 46048 11 20 42 17416 13199991 0x4bb0ac2a970cd8532db250a65a89214cb340c29962a08532bd010a65686614caab2c299505d85329a5d0aa514ce14c9f7f429938508532623f0a64a56e14c907ac29917db85321bf70a640cfa14c7cd542a8eabe8531b9810a63359e14c5e43c298a9ec85312abd0a61fa6214c32a7429849258530574b0aa019ea149cddd1e52db813080000000087ff892165ec18415ef71821612018cae2e4c1957b7183 ([]))
private theorem ngx6 : LocalCard 590 14 7 122000 49762 788522 1512 2876793440015425716428 := by
  have hp : localPageMix 590 14 7 122000 49762 788522 1512 0 8317417 nr3k=true := by decide +kernel
  refine localRapidCard19 hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private abbrev pageRange66 := ShortCoverage 590 14 7 122000 49762 49762 49762 7 7 788522 1512 2876793440015425716428
private theorem nj8c : pageRange66 1834994 2633714 0 7 :=
  shortAgreeF (xs:=ticketRows 121986 1512 63 0 0 6 0x2c89871b5e6c7eca0c2505fe35e2f9952a4ed11ec5e26e3e8ac7d9a7cfe6f0ab23b92e0b054e7678d4d3aaf2d1d2927b62921a8deaf67ff3e11844b3913e8086d39ccaaf00a4a014b8) (by decide +kernel)
private theorem nj8d : pageRange66 2633714 3462474 0 7 :=
  shortAgreeF (xs:=ticketRows 121986 1512 63 0 0 10 0x33e6ed3c8b814fb580369aa9399410ee0dff13d8416338940c98fb82c3fde76c409991e9be34b3886b713026f0a0c3c4bb0e0f24f4030181b04a5f4a4b811747e037fb04cc3b2e591cbd783e59ff0ac7a01c168689dd4075b137e765c7138af042adf38502080b1365098553d056987c697544f09e849295279) (by decide +kernel)
private theorem nj8e : pageRange66 3462474 3744007 0 7 :=
  shortAgreeF (xs:=ticketRows 121986 1512 63 0 0 4 0xd9ca5bafe3bdd77c001c90836c6a0577d4f5c182000e2e90b5769abbeeff097f0006ef44da5956bc9bccdd54405362e2f) (by decide +kernel)
theorem nBz4 : LocalPlan 590 14 7 := ⟨122000,49762,788522,1512,2876793440015425716428,ngx6,(nj8c.join (nj8d.join nj8e))⟩
end
section
private def nr3j : List Node := unpackNodes 1 0 9 18 64 1 7537705 0x1aa49f4f4951e929c42ba7cc0a319a6b74a8964ba944205dc7eafa788c6f489ae52e4d66176bda3fa4dfebc5d29a75ddb3e5d3b200fa55c1974ea46fe92130aba62426313f12f4ded40ba0f42a5d9480fa71c7df486f8e2eb63417581b97a694af45cc0f95d39d43d36bebfa452872ec9f175d133deba252d17447b32e8894b5c801720021241743f84ae879715d0e78cba1b82d7434202e862635d0b8f2ba159fd74283bae84a625d08882ba0f84d741bedae831995d0569aba093e5740f4eae800795d00000ba000017400002e8d6695d1a74cb9 (unpackNodes 93 45571 11 20 42 16834 12449715 0x4b483c06966ad80b27a1f016483720348dbf4059182a80b2293d01644c3a0348664c059087480b20c0f01a3fb5202c7cbd4058f3b780b1df6301a39b1e02c6fc14058d9cc80d19e19016316e602c5dc54058b28b80d1486101625b1a02c43ffc05879c080d0cb27016145fe02c1e934068221e80b00c3f015f9aaa029c79d9d52d1de2ee00000000863d48d160ea17615c4a17615b9017cac8a8bb154da176 ([]))
private theorem ngx5 : LocalCard 590 13 7 122000 48098 735328 1372 2482189399947542071629 := by
  have hp : localPageMix 590 13 7 122000 48098 735328 1372 0 7537414 nr3j=true := by decide +kernel
  refine localRapidCard19 hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private abbrev pageRange69 := ShortCoverage 590 13 7 122000 48098 48098 48098 7 7 735328 1372 2482189399947542071629
private theorem nj78 : pageRange69 1703923 2352936 0 7 :=
  shortAgreeF (xs:=ticketRows 121987 1372 63 0 0 4 0x9cd2d56b43b8a9a45311f393ccb0eb629d6cae222f689206e56754f4b61532e71ab40ff1f241716b2ce2a2f34ed9ecbc3) (by decide +kernel)
private theorem nj79 : pageRange69 2352936 2894820 0 7 :=
  shortAgreeF (xs:=ticketRows 121987 1372 63 0 0 9 0x15ce1fd715e290b186bac2be3acc22a247171c31c4155ae2ed57ff73f4c7de020202aa335ea50b9cdd8891afc0fe537aa34f1283f283eba1f07d28edcba5d45578534280944a540f22d20a7fe992733e3524c9d3afe88b78614c7f0e379224cd4f340f742c95ba7a3e8a9a59af3) (by decide +kernel)
private theorem nj8a : pageRange69 2894820 3455021 0 7 :=
  shortAgreeF (xs:=ticketRows 121987 1372 63 0 0 10 0x3029ef554f8545618736970597d83ae44a5848fc03833d3b4bcedac6bd80512ca26197b145d9af3420980ec33128c8a69ae54b72b32e07d9d090628e8f6f3f352f78ed56c85db077c1b5b34f3b33c394a42dd7c9bdd9e5c1a1855cff12166babcd6c867c84830f1b1d0df5bbf5f60b24b6af4ea9ed86dad1029) (by decide +kernel)
private theorem nj8b : pageRange69 3455021 3565721 0 7 :=
  shortAgreeF (xs:=ticketRows 121987 1372 63 0 0 2 0x310b1a2b55e53e310006cd13184f9df61a4fa95743bb59242) (by decide +kernel)
theorem nBz3 : LocalPlan 590 13 7 := ⟨122000,48098,735328,1372,2482189399947542071629,ngx5,((nj78.join nj79).join (nj8a.join nj8b))⟩
end
section
private def nr3l : List Node := unpackNodes 97 0 9 18 64 1 8186014 0x1bbb2e236db4c46c6fd88562dcc700013134d5fc4536bf2629820039a636232776c41404e019e5064d854b621cca362a5ca462ba9e3116c8b622c6c4c4566ed8843e04c6c7d1b1289c1c43f161271ea5c012dd4e2242e2c40e1dc016dffe4d06e16212e8462985b86274f1b10da7be20a63931942046326bb8c44b3018c903531116e6632177cc63fca9887a88318e858621bbbcc6348418c6294310ba266315a48c4287398c4aba3188856620f914c61bd918831a7318568c63092c4c40f3b98c0b7631000006300000c60000188e08a319b94461 (unpackNodes 98 47436 11 20 40 18582 13660875 0x131ec50d2631d21a4c38e4339860c869305150d25f25219cbd6a4349745e8672e41b0d25b4d61a4b2e6c33962708692b8e50d254f3e19ca7874349455f86727edf0d24da8e1a49576433922b086922eb30d24235219c7eb24348ec648671bc350d23300e1a45af9c338a1d286910e470ce1b69a1a4277043482a748667569c7a4b9ee8c380000000226ee24a5b0ae61c5a028620575a061 ([]))
private theorem ngx7 : LocalCard 590 15 7 122000 50298 755178 1532 3017485808797873233241 := by
  have hp : localPageMix 590 15 7 122000 50298 755178 1532 0 8185724 nr3l=true := by decide +kernel
  refine localRapidCard19 hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private abbrev ncR0 := ShortCoverage 590 15 7 122000 50298 50298 50298 7 7 755178 1532 3017485808797873233241
private theorem nj8f : ncR0 1966065 2755425 0 7 :=
  shortAgreeF (xs:=ticketRows 121985 1532 63 0 0 5 0x17534b04323b2913845aa0b60b78b166ffc00c2262ed45fabda4351e50c227f991cc9dcd3ab949434d24fc7a711449b6794b33d871fc12bba085214a23) (by decide +kernel)
private theorem nj8g : ncR0 2755425 3658560 0 7 :=
  shortAgreeF (xs:=ticketRows 121985 1532 63 0 0 10 0x36f313cc0c433f150006fa67fb136ef450131434c00368736d511d80378994cd0001a88d668cc2bf8feb75f55042ce708b382af15fe219435819644d31952c3c41d9b295202230b10ec70aa655be8daa600f179dc261fc6e161ff7d4790d2b7bdef0348abc9272e79d8635946e57b83f4335861b77448ab5769) (by decide +kernel)
private theorem nj8h : ncR0 3658560 3922293 0 7 :=
  shortAgreeF (xs:=ticketRows 121985 1532 63 0 0 4 0xe5ce1d6e360f2f8c001decba71f8b8798230ed96000ec6c8f86079d2bbc955f4800744249bdd657d4588b46fc0039167a) (by decide +kernel)
theorem nBz5 : LocalPlan 590 15 7 := ⟨122000,50298,755178,1532,3017485808797873233241,ngx7,(nj8f.join (nj8g.join nj8h))⟩
end
end Aster71.Bevel
end
end
section
section
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Aster71.Bevel
open Swell
section
private def nr3n : List Node := unpackNodes 1 0 8 18 64 1 5563037 0x12224626e0ea5ad275f98e4571893cc33b0443e6b78cf921ca4c22644c8a8a9fe58f5495429ed928aeaf99ed87e00286009c033e6614cf93bd818d648f9690347e5be80c61c234ca1c2af982087e465843163d4721dc4bf94429250b3de646adb3e59102f9268e19094246323e298c8ad863218498c7ff36200514007c48631dd118c722c631b4058c67c363189c98c5d0f6315e718c521763135019046d0631020188009f000ed818c3594630bef18c29da6308fb98c05c563000018c000063000018c0000632c8598caec662 (unpackNodes 2 1532 10 20 44 8756 9786100 0x21bce25786f2595e1adde5686efc95e1ad2e5686ecd95e1ac665686e9895e1ab825686e5995e1aa725686e1195e1b7a25786a2295a1b62e57869bd95a1b472578694495a1b25e57868b295a1afd257867fe95a1acb257856bc959f6fd6577d0b895df03aa567b64a95de8da2567952095ddf87e5676ae995ceaab52b308903e423c682e26b60320becccf81c1d424c4b750632efbf3e0b9a0cf700000000b8b70f8 ([]))
private theorem ngx9 : Card 17 7 61000 25738 331573 656 318622158660916596703 := by
  have hp : pageMix 17 7 61000 25738 331573 656 0 5562587 nr3n=true := by decide +kernel
  refine nac2 hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private abbrev naX4 := ShortCoverage 590 17 7 61000 25738 25738 25738 7 7 331573 656 318622158660916596703
private theorem nj8k : naX4 2228207 3320034 0 0 :=
  shortAgreeF (xs:=ticketRows 60983 656 59 13 0 9 0x2b2db38d69cab8fb9d842b2a8e1aba6aa6afd45946abf134c38aa6defa16961d10dc14e44baf1c71b6de65a1f347272ee4158b622c7031917c4ac9f180cf861abf4f1c06e2515dea5b721bc17ea984c72e7814e0963cab46186ba8cd71d895e45e45d77c3bc71a89ce6c77f9711b1a0c7af39c076a5a5f1) (by decide +kernel)
private theorem nj8l : naX4 3320034 4278865 0 0 :=
  shortAgreeF (xs:=ticketRows 60983 656 59 13 0 8 0x8b6ff95556fe3c34fe06d052942411f32013fe17b1eec23bf1469917fa79353561dd50f084f538c63efe0eba16b2748ad82a3b87f9968f5fda96cee810120cce70706673cebb6f06708d5dc3137fb89a5d716ebafea53b1400ecd8d546917bcd0dd968103f0044b46f19) (by decide +kernel)
private theorem nj8s : naX4 2228207 3320034 1 1 :=
  shortAgreeF (xs:=ticketRows 60983 656 59 13 0 9 0x29f5b3964eda9a74ec842b2a8e1b126aa710cf28f9e3f134c38aa6a6fa176e43651291504aaf1c71b2be65cb1a949d2577158b622c7241917ce510df0325861abf4f1ca762511e5717b799017ea984c72df8156b75def7e79c6ba8cd71d9c5e48418cee2a2ce1a89ce6c791371227d772fd27b876a5a5f1) (by decide +kernel)
private theorem nj8t : naX4 3320034 4278865 1 1 :=
  shortAgreeF (xs:=ticketRows 60983 656 59 13 0 9 0x2187fe0eed0d451012000414a508457ed45e828beb88106b02d562087f24529b3bd266a0233ee8ef8a3fa03e3dcb11a2ee082f3c7b624ddf367b293a20a0029bb32ce931f599472011d74d40cce5cebe4a9cd5510a843110a030b7b4909f6f11deda087e2be20ead7d5c682fbbaddc978900d4844b43652) (by decide +kernel)
private theorem nj8u : naX4 2228207 3246448 2 2 :=
  shortAgreeF (xs:=ticketRows 60983 656 59 13 0 9 0x2879ae10fe53e90f0a44db1896fac16946b64c7982e2112ebf4536cd59c697dd57ae86ec56ae192bbb0e51f6bac40fb702152b247c2f5f8cc4e5bacd145bc602b0ab5cc16136f9d4a0f5a5d17aa60deb35b7dfd661b0655ce06aa827b7dd9dd8b5229909dc971dc9a691b8336ef9b4684a2e89c75a538fe) (by decide +kernel)
private theorem nj8v : naX4 3246448 4278865 2 2 :=
  shortAgreeF (xs:=ticketRows 60983 656 59 13 0 9 0x1d3dfe6508cbfd07e4c1b414a507aefd585cee08896a2064fe3065e5bec728faa35458fc21bdc96187af8a90d484a900200aaef68ee199d9bc4e40742d0e8283a22198f4f4412af1b70b8140c6e1a7de3fdc85adb0ffe5afcc3b36b1d59816fdab4cce0a4f3b0e4d3e6ce629b6b8ffe2e39833843334191) (by decide +kernel)
private theorem nj8w : naX4 2228207 3222138 3 3 :=
  shortAgreeF (xs:=ticketRows 60983 656 59 13 0 8 0x9a86b09d38cdf39a90134c4a9e6947a381cf840b530084b2f80a6b0266c501582e37644158b75b4eda592bc693fa926274612c2d00bc462c04d9de86b91317eaac9f726d8393c2e1731874c6ba937fae305f0b8a9303d33431da9ef5dfaef6d91885868da7b47524f27f) (by decide +kernel)
private theorem nj8x : naX4 3222138 4278865 3 3 :=
  shortAgreeF (xs:=ticketRows 60983 656 59 13 0 9 0x1b73fe68fa9b85fa8441b414a506e7fcd2a989025cad408cfc62fdd3de98da538eb6ac7c213d39b27587805302659132920a6ed6a95f67d69fdd7febf4ea832b97b987f0737edbc8b3e969e0c2df471619dc5909b3af790ba83ab627f28ef6f3f1450c22beb00e2d1f87e5ebb48732b950c0d9842b2d44c) (by decide +kernel)
private theorem nj8y : naX4 2228207 3178323 4 4 :=
  shortAgreeF (xs:=ticketRows 60983 656 59 13 0 7 0x2463a8b40f27a91a6b84c307f529c4e833d2d9a8b71e2140bbcb229eb98d64f1d02fadac55ad663eb446443d0b8124345d184af66d2faf88fca535f8b2ed45f2a4d2acbc604b66a61f29b0d1aca30283b1d7310638304297407625ffaa) (by decide +kernel)
private theorem nj8z : naX4 3178323 4278865 4 4 :=
  shortAgreeF (xs:=ticketRows 60983 656 59 13 0 10 0x5e6ff88417d335c72300105294179ff9e520250b11a201a406b2b63e7bff30d6fbf5f3008af9d9719a3e61518a436c98982abc807e6cdf740f48d77f17200a4eb098dbc5d436f5d0fb35c7c3239044876872ccbb1342093830c0dd18b5e63c25bcd9fdec861039b58812820ee6366f6c7a4f4910ecf27de323b085cb52faf4b1841b20bdc) (by decide +kernel)
private theorem nj8m : naX4 2228207 3167044 5 5 :=
  shortAgreeF (xs:=ticketRows 60983 656 59 13 0 7 0x2083a7d33025ab1aa304c3053438b16804a0bdfce663315cbb1ae65c197fcab0cd0d78a4552d3a2fa57640cdd5799ffb7b182aeb696e1b8825302ba88e18c5eaa211bc57e04e39b5508796b1aca30283ca97319db928bd04687625ffaa) (by decide +kernel)
private theorem nj8n : naX4 3167044 4278865 5 5 :=
  shortAgreeF (xs:=ticketRows 60983 656 59 12 0 10 0x243ffcd6fed8cf20808358294a11ebf8a83fb6899be8019c02d1f983f78d6fe346f9758111f2526d1ef94c97744b7c2f60aaf151bea73b844cb2fe74ae7851752ca975fd35559fd3db4f9c3238d839c2ce549cb14de9de9a1ddb8d0f68ef05f384e4404ffe0e6d5700f887715c62ddcb3286087673bd1db1afadd3810dc96284131dfcd) (by decide +kernel)
private theorem nj8o : naX4 2228207 3178844 6 6 :=
  shortAgreeF (xs:=ticketRows 60983 656 59 14 0 7 0x5cd6a328eb5524b20b130c2056cce6d038d0885780e342b976bc41ddf98bbd69a2c5f840552d5d0542df229fb491bc4afe8c157c50496ee267e3ce54ab93517ca99ffd772c1167f3a3886cee359476be44e974a5476854142fc75a64c92) (by decide +kernel)
private theorem nj8p : naX4 3178844 4278865 6 6 :=
  shortAgreeF (xs:=ticketRows 60983 656 59 12 0 10 0x15f7fc4ae9be343cfd8008294a0b25f9df50b385a0ae41a4069115fff7ef87435ceed26115f37d0b26f99b819c68c1df00acf24251b57b96774ae97148785275630eedbd3368bfcfc127b83238d27a7f2e55254e6936c8d0181b9453c49f08d604551d6b180e6d5fb5258773a6d9ba5247a488767aa034a9b1350c868cc709841b22b2e) (by decide +kernel)
private theorem nj8q : naX4 2228207 3268709 7 7 :=
  shortAgreeF (xs:=ticketRows 60983 656 59 14 0 8 0x35f6e8a0ef2a01508363c0c800069dd68588e12bff130c0fd00000cfa29f28f86878c2b574f0e000197bef949fc733bc552d2b51000320f59cada206a38c157710c000623d8ca73541f1217ca916ec000c0d9003768e88ba3594697864837acf213bb973a4473a78958) (by decide +kernel)
private theorem nj8r : naX4 3268709 4278865 7 7 :=
  shortAgreeF (xs:=ticketRows 60983 656 59 0 0 9 0x1fe6cff69611a9841ac14a50fba19346b780d000cdff39f7b864f25d7ff8ff088f863c3c9b8e3c3f6d705056788751db5951bdd3e64ac28ba6e60e90752f28aa631218dc4c8c7233e34f4f06fd00ecdb0f4380b54a1461557f8726a4559b8210a9a277a92443338188) (by decide +kernel)
theorem nBz7 : ShortPlan 590 17 7 := ⟨61000,25738,331573,656,318622158660916596703,ngx9,((((nj8k.join nj8l).stack (nj8s.join nj8t)).stack ((nj8u.join nj8v).stack (nj8w.join nj8x))).stack (((nj8y.join nj8z).stack (nj8m.join nj8n)).stack ((nj8o.join nj8p).stack (nj8q.join nj8r))))⟩
end
section
private def nr3m : List Node := unpackNodes 1 0 9 18 64 1 8346815 0x1bfd9fd9611f63c272f2eda477ed5885644ad8c32e9febf6d095bec521798e8fc7c964995f676e3e5a9d6332703dbfb5e119f5005ec016f9e7dacb6dfb23036c867f365d50447da08ecc8900fa649c473ed2bcdfd8740e31b93d3938832fec9c0b4b0cb6d64bc9ebf67148bec565e324a6816414222c827139924af73209043641150ac82156d923f6632078d9640e5aac81b3059000430006694640c0c2c816879902a1ab244d6a6408dfec810365921d01320337964059cac8099d9920fcf32009676400000c800001920000320e646641c6e8c7 (unpackNodes 1 463 11 20 43 18114 13539423 0x2b73825bd6e684b7aca5896f511872daa1dca5bd41d64b7a7fa696f4f2432da9db125bd38ee4b7a6a6496d4cded2de983965bd2d2f4b7a512596d497792de90e0e5bd1c374b6a30ec96f44cc52de86b8e5bd06194b6a009296f3e2eb2de77aee5b4e73c4b79ba2796f3473b2de6221a5b4b74b4b794f4a96f2585f2dd21ab52d9df471f70b9f20c45f27e64ceb3e0fb1172b92c1745d192737347d8e48e4fb00000000 ([]))
private theorem ngx8 : LocalCard 590 16 7 122000 51760 667388 1468 3366344097643733111478 := by
  have hp : localPageMix 590 16 7 122000 51760 667388 1468 0 8346525 nr3m=true := by decide +kernel
  refine localRapidCard19 hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem nj8i : ShortCoverage 590 16 7 122000 51760 51760 51760 7 7 667388 1468 3366344097643733111478 2097136 3280376 0 7 :=
  shortAgreeF (xs:=ticketRows 121984 1468 63 0 0 8 0xdade0980a7d857841c1906fbeb245cf9395a8e8d136c115af452e205114437420c55ca6bd9939ca12e69910905eac8ad2c806edf67a5fa20e3a95612361bbf3772bcd41e2232a3e6eafb1c90ded0644e89104e625d75af96d8dc1a2e54bb259223) (by decide +kernel)
private theorem nj8j : ShortCoverage 590 16 7 122000 51760 51760 51760 7 7 667388 1468 3366344097643733111478 3280376 4100579 0 7 :=
  shortAgreeF (xs:=ticketRows 121984 1468 63 0 0 7 0x7daeb71a9906b0bf000fa478be6996c36ed86d418007bd663e8dd9e978f3782240a3bea2eef19ddd204bcadec0d9ceb15f4fbfe7754dae0b205adf907b93da72f7991ff4a8536be423bff811499e856d383db40004) (by decide +kernel)
theorem nBz6 : LocalPlan 590 16 7 := ⟨122000,51760,667388,1468,3366344097643733111478,ngx8,(nj8i.join nj8j)⟩
end
end Aster71.Bevel
section
end
end
end
end

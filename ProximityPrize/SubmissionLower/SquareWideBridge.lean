import ProximityPrize.SubmissionLower.SquareFew16
import ProximityPrize.SubmissionLower.SquarePairFew15G8
import ProximityPrize.SubmissionLower.MidLiftFour
import ProximityPrize.SubmissionLower.AtlasMinimum
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
noncomputable section
namespace Aster71.Swell
open Step14 Bevel Banner Tests
variable{b u i j k g t m L χ paid x₀ x₁ x₂ h v w y z:ℕ}
 {s:SquareCard}{x:Bevel.Window}{xs:List Bevel.Window}
set_option maxHeartbeats 2800000
set_option maxRecDepth 28000
def SquareWide(b u χ paid g t m i j:ℕ):=
 ∀G T M L:ℕ,G≤u→1≤T→3*T≤u→M≤1→(u=5→M=1) →
  (g=16∨G=g)→(t=0∨T=t)→(m=2∨M=m)→i≤L→ L<j →
  SquareOffer b u χ paid G T M L

theorem SquareCard.cover_wide(hp:s.good b u=true)
  (hk:s.accept u χ g t m=true)(hr:s.Runs b u paid i j)
  (hu:u≤15)(ht₀:0<s.t)(hg₀:s.g≤u):SquareWide b u χ paid g t m i j:=by
 intro G T M L hG hT hT' hM hM' hg ht hm hi hj
 obtain⟨x,hx,hl,hr⟩:=hr L hi hj
 rw[accept,decide_eq_true_eq] at hk
 refine⟨s,x,hp,hx,hl,hr,hk.1,?_,?_,?_⟩
 · have hh:=hk.2.1
   omega
 · have hh:=hk.2.2.1
   omega
 have hh:=hk.2.2.2
 omega

theorem SquareWide.join(hl:SquareWide b u χ paid g t m i j)
  (hr:SquareWide b u χ paid g t m j k):SquareWide b u χ paid g t m i k:=by
 intro G T M L hG hT hT' hM hM' hg ht hm hi hj
 rcases lt_or_ge L j with h|h
 · exact hl G T M L hG hT hT' hM hM' hg ht hm hi h
 exact hr G T M L hG hT hT' hM hM' hg ht hm h hj

theorem SquareWide.weaken(h:SquareWide b u χ paid g t m i j)
  (hχ:χ≤x₀)(hP:paid≤x₁)(hp:x₁≤1)
  (hg:g=16∨g=v)(ht:t=0∨t=w)(hm:m=2∨m=y):
  SquareWide b u x₀ x₁ v w y i j:=by
 intro G T M L hG hT hT' hM hM' hg' ht' hm' hi hj
 obtain⟨s,x,ha,hx,hl,hr,hc,hk⟩:=
  h G T M L hG hT hT' hM hM' (by omega) (by omega) (by omega) hi hj
 refine⟨s,x,ha,?_,hl,hr,hc.trans hχ,hk⟩
 rw[SquareCard.valid,Bool.and_eq_true,decide_eq_true_eq] at hx ⊢
 exact⟨⟨hx.1.1,by have hh:=hx.1.2;omega⟩,hx.2⟩

theorem SquareWide.gaps(h:∀G,G≤u→ SquareWide b u χ paid G t m i j):
  SquareWide b u χ paid 16 t m i j:=by
 intro G T M L hG hT hT' hM hM' hg ht hm hi hj
 exact h G hG G T M L hG hT hT' hM hM' (.inr rfl) ht hm hi hj

theorem SquareWide.weights(h:∀T,1≤T→3*T≤u→ SquareWide b u χ paid g T m i j):
  SquareWide b u χ paid g 0 m i j:=by
 intro G T M L hG hT hT' hM hM' hg ht hm hi hj
 exact h T hT hT' G T M L hG hT hT' hM hM' hg (.inr rfl) hm hi hj

theorem SquareWide.modes(h₀:SquareWide b u χ paid g t 0 i j)
  (h₁:SquareWide b u χ paid g t 1 i j):SquareWide b u χ paid g t 2 i j:=by
 intro G T M L hG hT hT' hM hM' hg ht hm hi hj
 by_cases hm₀:M=0
 · exact h₀ G T M L hG hT hT' hM hM' hg ht (.inr hm₀) hi hj
 exact h₁ G T M L hG hT hT' hM hM' hg ht (.inr (by omega)) hi hj
end Aster71.Swell
end
namespace Aster71.Swell
open Tests
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
def WideSpan(b u:ℕ):=2≤b∧b≤39∧6≤u∧u≤14

instance {b u:ℕ}:Decidable (WideSpan b u):=by unfold WideSpan;infer_instance

theorem wide_bounds{b u₁:ℕ}(h:WideSpan b u₁):
  2≤b∧b≤39∧5≤u₁∧u₁≤14 ∧
  0<vertical u₁∧vertical u₁<horizontal b u₁ ∧
  b-1≤horizontal b u₁∧u₁-3+1≤vertical u₁∧horizontal b u₁≤76 ∧
  (u₁≠5→2*(b-1)≤horizontal b u₁∧2*(u₁-3)+1≤vertical u₁ ∧
   7≤vertical u₁):=by
 unfold WideSpan at h
 unfold horizontal vertical
 split_ifs<;>omega

def WideEnough(b u χ:ℕ):=
 floorCash u≤Affine.squareFuel (Affine.squareLane χ) b u ∧
 13700000000000*(vertical u)^2*b≤1000000*(Affine.squareFuel (Affine.squareLane χ) b u+18)

instance {b u χ:ℕ}:Decidable (WideEnough b u χ):=by unfold WideEnough;infer_instance

end Aster71.Swell
noncomputable section
namespace Aster71.Swell.Affine
variable{σ:Scheme}
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}
open Deck Tests
variable{u₁:ℕ}
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
theorem wide_price_le(hp:WideSpan b u₁)(a w:ℕ):
  cost σ b u₁ a w≤1000000*(bill σ b u₁ a w:ℚ):=by
 have ht:height σ u₁≤lengthX σ b u₁:=by
  unfold height lengthX
  split
  · unfold verticalFast horizontalFast;split_ifs<;>omega
  exact(wide_bounds hp).2.2.2.2.2.1.le
 have he:=gross_identity ht a w
 have hh:(gross σ b u₁ a w:ℚ)≤36000000*(bill σ b u₁ a w:ℚ):=by
  exact_mod_cast (show gross σ b u₁ a w≤36000000*bill σ b u₁ a w by unfold bill;omega)
 linarith only[he,hh]
open Tests
variable{μ τ:ℚ}

theorem Slash.wideToll(hp:WideSpan b u)(hl:l<18000000)(hμ:0<μ)(hk:k<τ)
  (hh:Slash (squareFuel σ b u) (both σ b u a w l) (drift σ b u l) k μ τ):
  Deck.shared l k μ τ (cost σ b u a w) (cost σ b u (b-1) (u-2)) ≤
   1000000*((squareFuel σ b u:ℚ)+18):=by
 let x:ℚ:= ⌈τ⌉₊
 let D:=μ*τ*(τ-k)
 have hτ:=(Nat.cast_nonneg _).trans_lt hk
 have hx:0≤x:=by unfold x;positivity
 have hD:0<D:=mul_pos (mul_pos hμ ((Nat.cast_nonneg _).trans_lt hk)) (sub_pos.mpr hk)
 have h₀:2*(l:ℚ)*cost σ b u a w≤1000000*(both σ b u a w l:ℚ):=by
  unfold both
  push_cast
  linarith only[mul_le_mul_of_nonneg_left (wide_price_le (σ:=σ) hp a w)
   (show(0:ℚ)≤2*l by positivity)]
 have h₁:x*l*cost σ b u (b-1) (u-2)≤1000000*x*(drift σ b u l:ℚ):=by
  unfold drift billRate
  push_cast
  linarith only[mul_le_mul_of_nonneg_left (wide_price_le (σ:=σ) hp (b-1) (u-2))
   (show(0:ℚ)≤x*l by positivity)]
 have h₂:(l:ℚ)≤18000000:=by exact_mod_cast hl.le
 have hx':x≤τ+1:=(Nat.ceil_lt_add_one hτ.le).le
 have hm:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx'
  (by norm_num:(0:ℚ)≤1000000)) (Nat.cast_nonneg (drift σ b u l))
 have h₃:=add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
  (div_le_div_of_nonneg_right (add_le_add h₀ (h₁.trans hm)) (mul_nonneg hτ.le hτ.le))
 refine h₃.trans ?_
 have he:(1000000*(both σ b u a w l:ℚ)+1000000*(τ+1)*(drift σ b u l:ℚ))/(τ*τ) =
   1000000*(((both σ b u a w l:ℚ)+drift σ b u l)/(τ*τ)+(drift σ b u l:ℚ)/τ):=by
  field_simp
 <;>ring
 rw[he,mul_div_assoc]
 change ((both σ b u a w l:ℚ)+drift σ b u l)/(τ*τ)+(drift σ b u l:ℚ)/τ+(both σ b u a w l:ℚ)/D<_ at hh
 linarith only[hh]

theorem AuctionSlash.wideToll(hp:WideSpan b u)(hl:l<18000000)(hμ:0<μ)(hk₀:0<k)(hk:k<τ)
  (hh:AuctionSlash (squareFuel σ b u) (both σ b u a w l) (drift σ b u l) k μ τ):
  Deck.auctionCost l k μ τ (cost σ b u a w) (cost σ b u (b-1) (u-2)) ≤
   1000000*((squareFuel σ b u:ℚ)+18):=by
 let x:ℚ:= ⌈τ⌉₊
 let D:=μ*Gauge.auctionWidth μ τ k*(τ-k)
 have hτ:=(Nat.cast_nonneg _).trans_lt hk
 have hx:0≤x:=by unfold x;positivity
 have hD:0<D:=mul_pos (mul_pos hμ
  (Gauge.auctionWidth_pos μ hτ (by exact_mod_cast hk₀:(0:ℚ)<k))) (sub_pos.mpr hk)
 have h₀:2*(l:ℚ)*cost σ b u a w≤1000000*(both σ b u a w l:ℚ):=by
  unfold both
  push_cast
  linarith only[mul_le_mul_of_nonneg_left (wide_price_le (σ:=σ) hp a w)
   (show(0:ℚ)≤2*l by positivity)]
 have h₁:x*l*cost σ b u (b-1) (u-2)≤1000000*x*(drift σ b u l:ℚ):=by
  unfold drift billRate
  push_cast
  linarith only[mul_le_mul_of_nonneg_left (wide_price_le (σ:=σ) hp (b-1) (u-2))
   (show(0:ℚ)≤x*l by positivity)]
 have h₂:(l:ℚ)≤18000000:=by exact_mod_cast hl.le
 have hx':x≤τ+1:=(Nat.ceil_lt_add_one hτ.le).le
 have hm:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx'
  (by norm_num:(0:ℚ)≤1000000)) (Nat.cast_nonneg (drift σ b u l))
 have h₃:=add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
  (div_le_div_of_nonneg_right (add_le_add h₀ (h₁.trans hm)) (mul_nonneg hτ.le hτ.le))
 refine h₃.trans ?_
 have he:(1000000*(both σ b u a w l:ℚ)+1000000*(τ+1)*(drift σ b u l:ℚ))/(τ*τ) =
   1000000*(((both σ b u a w l:ℚ)+drift σ b u l)/(τ*τ)+(drift σ b u l:ℚ)/τ):=by
  field_simp
 <;>ring
 rw[he,mul_div_assoc]
 change ((both σ b u a w l:ℚ)+drift σ b u l)/(τ*τ)+(drift σ b u l:ℚ)/τ+(both σ b u a w l:ℚ)/D<_ at hh
 linarith only[hh]

end Aster71.Swell.Affine
end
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
section
variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:MidRate}{basis:family.MidBasis}
open Tests
variable{k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
section
theorem wide_tile_rates(h:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (hp:WideSpan b u₁)(hx:Tile B₁ (horizontal b u₁) (vertical u₁))
  (ht₀:1<I₀.card)(ht:13700000000000*(vertical u₁)^2*b<I₀.card)(hr:ShortEq k₀ H)
  (he:∀z∈I₀,eval (J z) (pderiv 3 H)≠0):
  B₁.Scene H I₀ J (fun _=>1) (((mid_rate b u₁:ℚ)^2)/(6:ℚ)^2) (117768/(6:ℚ)):=by
 obtain⟨_,hb,_,_,_,hv,hs,_,hw,hg⟩:=wide_bounds hp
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
theorem wide_regular(h:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (hn:13700000000000*(vertical u₁)^2*b<(clearSet H J I₀).card)(hx:1<(clearSet H J I₀).card)
  (hp:WideSpan b u₁)(hr:ShortEq k₀ H)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom):
  ∃(B₁:Box Coord) (v₀:K→ Scale Φ),Tile B₁ (horizontal b u₁) (vertical u₁) ∧
   Setting B₁ H φ b u₁ 6 (clearSet H J I₀) J v₀ (1003/1000*(Aster71.Swell.rate b u₁:ℚ)^2) (117768/6):=by
 have hs:clearSet H J I₀⊆I₀:=filter_subset _ _
 have ht:=hn
 have ht₀:=hx
 have hh:=h.restrict hs (card_pos.mp (Nat.zero_lt_of_lt ht))
 have he:∀z∈clearSet H J I₀,eval (J z) (pderiv 3 H)≠0:=fun z hz=>(mem_filter.mp hz).2
 obtain⟨_,_,_,_,hv,hs',_⟩:=wide_bounds hp
 obtain⟨B,hB⟩:=tile hv hs'
 have hT:=wide_tile_rates hh g hp hB ht₀ ht hr he
 obtain⟨v,hv⟩:=has_setting (A₀:=((mid_rate b u₁:ℚ)^2)) (l₀:=6) hφ hf
  (h.model hB.toRoom) (by decide) (by simpa only[Nat.cast_ofNat] using hT) he
 exact⟨B,v,hB,hv.mid_raise (mid_rate_sq _ _)⟩
end
end
section
variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:Rate}{basis:family.Basis}
open Tests
variable{k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)
variable{χ:ℕ}
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
theorem wide_select(hh:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (hn:13700000000000*(vertical u₁)^2*b<(clearSet H J I₀).card)(hgate:1<(clearSet H J I₀).card)
  (hinc:mid_cost (χ)<I₀.card)(hx:floorCash u₁≤Affine.squareFuel (Affine.squareLane χ) b u₁)
  (hp:WideSpan b u₁)(hr:ShortEq k₀ H)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:SquareReach φ H a w l n h)
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:n≤k)
  (hslant:∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  1000000*((Affine.squareFuel (Affine.squareLane χ) b u₁:ℚ)+18)<shared l k μ τ (price b u₁ a w)
   (price b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=wide_regular hh g hn hgate hp hr hφ hf
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
 rw[←hh.degree] at hsmall
 obtain⟨⟨s₀,hs₀⟩,hG⟩:=hroof
 have hguard:Guarded E δ h k:=fun f hf' he hgt=>
  hG g.d δ hφ hf hsep hd hb hsmall f hf' he (hu.trans_lt hgt)
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=wide_bounds hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.mid_combined hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hs₀ (hl.trans (by decide)) hμ hk hτ hguard
  hslant
 rw[hB.price_eq,hB.price_eq] at hsum
 exact lt_of_lt_of_le (Affine.square_clear_price (σ:=Affine.squareLane χ) hh g hinc hx).1 hsum

theorem wide_auction(hh:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (hn:13700000000000*(vertical u₁)^2*b<(clearSet H J I₀).card)(hgate:1<(clearSet H J I₀).card)
  (hinc:mid_cost (χ)<I₀.card)(hx:floorCash u₁≤Affine.squareFuel (Affine.squareLane χ) b u₁)
  (hp:WideSpan b u₁)(hr:ShortEq k₀ H)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:SquareReach φ H a w l n h)
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:n≤k)
  (hslant:∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  1000000*((Affine.squareFuel (Affine.squareLane χ) b u₁:ℚ)+18)<auctionCost l k μ τ (price b u₁ a w)
   (price b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=wide_regular hh g hn hgate hp hr hφ hf
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
 rw[←hh.degree] at hsmall
 obtain⟨⟨s₀,hs₀⟩,hG⟩:=hroof
 have hguard:Guarded E δ h k:=fun f hf' he hgt=>
  hG g.d δ hφ hf hsep hd hb hsmall f hf' he (hu.trans_lt hgt)
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=wide_bounds hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.mid_auctionFacet hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hs₀ (hl.trans (by decide)) hμ hk₀ hk hτ hguard
  hslant
 rw[hB.price_eq,hB.price_eq] at hsum
 exact lt_of_lt_of_le (Affine.square_clear_price (σ:=Affine.squareLane χ) hh g hinc hx).1 hsum

theorem wide_reject(hh:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (hn:13700000000000*(vertical u₁)^2*b<(clearSet H J I₀).card)(hgate:1<(clearSet H J I₀).card)
  (hinc:mid_cost χ<I₀.card)(hx:floorCash u₁≤Affine.squareFuel (Affine.squareLane χ) b u₁)
  (hp:WideSpan b u₁)(hr:ShortEq k₀ H)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)(ρ:K→+*k₀)
  (h₀:h≠0)(hroof:SquareReach φ H a w l k h)
  (hsmall:b*a<2130706433)(hl:l<18000000)(hpos:0<e)
  {xs:Step14.Nodes}(hk₀:k≤u₁*w/(6*radius u₁))
  (chain:SquareAffine.lineChain χ b u₁ a w l e 0 xs.origin xs.rest=true)
  (hd:d≤1042)(he:e≤m)
  (ht:∀z∈clearSet H J I₀,∀i j:ℕ,47234*j+d*i≤march k 0 xs.origin xs.rest→hazard u₁*j≤m →
   h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)):
  False:=by
 obtain⟨s,y,hu,hy,ho|ho⟩:=SquareAffine.line_march hpos hk₀ chain
 · obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope hpos
   refine(hcost.wideToll hp hl hμ hk).not_gt
    (wide_select hh g hn hgate hinc hx hp hr hφ hf ρ h₀ hroof hsmall hl hμ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<(march k 0 xs.origin xs.rest:ℚ)+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47234:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
 · obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope hpos
   have hs:0<s:=by exact_mod_cast ho.step
   refine(hcost.wideToll hp hl hμ hs hk).not_gt
    (wide_auction hh g hn hgate hinc hx hp hr hφ hf ρ h₀ hroof hsmall hl hμ hs hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<(march k 0 xs.origin xs.rest:ℚ)+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47234:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
end
end Aster71.Swell
end
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
variable{δ ε γ:ℕ}
variable{ι:Type}{pin msg:ι→k}
variable{J:Finset ι}{μ:ι→ℕ}{Z₀:Polynomial k}
open Banner
variable{v₀:Coord→Form k}{T:Labels k}{S:Axis k}{z:k}
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable{Φ:Type} [Field Φ][Algebra E Φ]{φ:MvPolynomial Coord E →ₐ[E] Φ}
 {U V:Polynomial Φ}{y₀:Coord→E}{ζ:Φ}
namespace Hit
variable[CharP k 2130706433](ctx:Hit pin msg J μ H P Z₀ d γ δ g)
include ctx

theorem here_four_more(hz:Z₀≠0)(hφ:φ (toE H)=0)
  (hh:Raw.index H≤14)
  (hd:D≠0)(hz':D∣Z₀)(hs:∀i∈J,IsCoprime D (localX (pin i)))
  (hc:IsCoprime D S.determinant)(hr:S.residue D z P)
  (hp:T∈layer (archive pin msg (fun i=>m-e*μ i) H D (S.swap l) l a w d b) H l a w d b r)
  (hb:b+e*(altitude d H+γ)=m*J.card+D.natDegree*a)
  (h₁:g*j+D.natDegree*i≤r)(h₂:2*j≤e):
  Near φ.toRingHom (point E P) (j+1) (toE (atLabel z i T)):=by
 obtain⟨A,Q,hl⟩:=ctx.lift_four_more hh j
 refine hl.local_order hz ctx.regular hφ (deep_iff.mpr fun x hx=> ?_)
 have hu:=Nat.le_of_lt_succ hx
 exact ctx.cancel hl hd hz' hs hc hr hp hb hu
  ((Nat.add_le_add_right (Nat.mul_le_mul_left g hu) _).trans h₁)
  ((Nat.mul_le_mul_left 2 hu).trans h₂)

theorem triangle_four_more(hz:Z₀≠0)(hφ:φ (toE H)=0)
  (hh:Raw.index H≤14)
  (hd:D≠0)(hz':D∣Z₀)(hs:∀i∈J,IsCoprime D (localX (pin i)))
  (hc:IsCoprime D S.determinant)(hr:S.residue D z P)
  (hb:b+e*(altitude d H+γ)=m*J.card+D.natDegree*a)
  (h₁:g*j+D.natDegree*i≤r)(h₂:2*j≤e):
  towerSpace φ pin msg (fun i=>m-e*μ i) H D (S.swap l) l a w d b r ≤
   touch φ (point E P) (algebraMap E Φ (ν (Polynomial.C z))) i (j+1):=by
 apply Submodule.span_le.mpr
 rintro _ ⟨T,hT,rfl⟩
 rw[SetLike.mem_coe,touch_iff,label_coeff,germ_iff]
 exact ctx.here_four_more hz hφ hh hd hz' hs hc hr hT hb h₁ h₂

end Hit
end Aster71.Sprig
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option linter.unusedSectionVars false
/- AsterCoastContact71 -/
section
/-! Read the rational-span interpolation output on the regular part of the common factor. -/
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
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

theorem JetTrace.wide_further(τ:JetTrace ρ fam D S)
  (hu:Raw.index H≤14)
  (hμ:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (hφ:principal φ (toE H))
  (ha:Biv.allowed (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e)
  (hy:y∈towerSpace φ (grid ρ) (word ρ fam) (fun i=>m-e*μ i) H D
   (S.swap l) l a w (131071+D.natDegree)
   (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a) r)
  (hz:z∈clearSet (toE H) jets (hits fam jets H))
  (h₁:47234*j+D.natDegree*i≤r)(h₂:hazard (Raw.index H)*j≤e):
  y∈Sprig.touch φ (jets z) (algebraMap E Φ (lifted E (ρ z))) i (j+1):=by
 obtain⟨hz',hr⟩:=mem_filter.mp hz
 obtain⟨hl,hv⟩:=mem_filter.mp hz'
 rw[pderiv_map] at hr
 obtain⟨J,δ,hc,ctx⟩:=τ.hit hl hμ (read_zero.mp hv) (mt read_zero.mpr hr)
 have hε:hazard (Raw.index H)=1∧Raw.index H≤5∨hazard (Raw.index H)=2:=by
  unfold hazard
  split<;>omega
 have hzero:φ (toE H)=0:=(hφ _).mpr dvd_rfl
 have hne:=mul_ne_zero (locator_ne (grid ρ) J) τ.nonzero
 by_cases hh8:Raw.index H≤8
 · exact ctx.triangle hne hzero hh8 hε τ.nonzero
    (dvd_mul_left ..) (fun i _=>τ.sites i) τ.clean (τ.residue z hl)
    (τ.cost_eq ha hc a) h₁ h₂ hy
 rw[hazard,if_neg (by omega:Raw.index H≠5)] at h₂
 exact ctx.triangle_four_more hne hzero hu τ.nonzero
  (dvd_mul_left ..) (fun i _=>τ.sites i) τ.clean (τ.residue z hl)
  (τ.cost_eq ha hc a) h₁ h₂ hy


open Step14
variable{N Hmax χ gap Z₀:ℕ}{x:Bevel.Window}{xs:Nodes}

structure WideSite(fam:Family) (Y₀:K→ Coord→E) (R H:Form k):Prop
  extends Atom R H where
 full:Full fam Y₀ (toE H) H.totalDegree (Raw.index H) (hits fam Y₀ H)
 short:ShortEq k (toE H)
 band:WideSpan H.totalDegree (Raw.index H)
 strong:13700000000000*(vertical (Raw.index H))^2*H.totalDegree <
  (clearSet (toE H) Y₀ (hits fam Y₀ H)).card
 plural:1<(clearSet (toE H) Y₀ (hits fam Y₀ H)).card

theorem JetTrace.wide_finish(τ:JetTrace ρ fam D S)(g:MidConcrete k fam jets)
  (hh:WideSite fam jets R H)
  (hn:N≤D.natDegree)(ht:D.natDegree≤Hmax)(hmax:Hmax≤1042)
  (hu:Raw.index H≤14)
  (hs:Bevel.topSlope H≤H.totalDegree+gap)
  (hsl:Bevel.topSlope H=H.totalDegree+gap∨a-H.totalDegree+(w-Raw.index H)≤a+w-x.trim-(H.totalDegree+gap))
  (hZ:Clipped.endWeight H≤t)
  (hz₀:Clipped.endWeight H=t∨w-Raw.index H≤Z₀-t)
  (hgate:floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H))
  (hinc:mid_cost χ<(hits fam jets H).card)
  (hx:floorCash (Raw.index H)≤Affine.squareFuel (Affine.squareLane χ) H.totalDegree (Raw.index H))
  (hsmall:H.totalDegree*a<2130706433)(hl:l<18000000)(hpos:0<e)
  (chain:SquareAffine.lineChain χ H.totalDegree (Raw.index H) a w l e 0 xs.origin xs.rest=true)
  (hwin:x.square N Hmax H.totalDegree (Raw.index H) gap a w Z₀ w t (Raw.index H) l e c=true)
  (hlo:x.lower≤altitude (131071+D.natDegree) H)
  (hhi:altitude (131071+D.natDegree) H≤x.upper)
  (hout:x.rebate=0∨SufficientOutside ρ fam E H)
  (hready:∀(L:Type)[Field L][Algebra E L](ψ:MvPolynomial Coord E →ₐ[E] L),
   Banner.principal ψ (toE H) →
   SlopeTrim.FrameBounds.allows ⟨a,w,Z₀,w,a+w-x.trim⟩ (toE H) →
   SquareReady ψ (toE H) ⟨a,w,Z₀,w,a+w-x.trim⟩ l c xs):
  False:=by
 obtain⟨hguard,hstep,hallow,plan⟩:=Bevel.Window.square_sound hwin (hmax.trans (by decide))
  hn ht hlo hhi (altitude_degree _ hh.prime.ne_zero)
 obtain⟨L,hL',hAL,ψ,hψ,hff⟩:=field hh.full.prime
 choose μ hμ using fun i=>precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
 have hpay:=Bevel.Window.squareLicensed (μ:=μ) hguard hhi
  (hout.imp_right fun he=>τ.square_floor x.order he hμ)
 have hA:SlopeTrim.FrameBounds.allows ⟨a,w,Z₀,w,a+w-x.trim⟩ (toE H):=by
  unfold SlopeTrim.FrameBounds.allows
  dsimp only
  rw[base_degree,base_index,Clipped.base_top,SlopeTrim.base_pair,SlopeTrim.base_slope]
  exact⟨plan.meter.size,plan.meter.width,hZ.trans plan.meter.cap,
   (Bevel.index_caps H).2.trans plan.meter.joint,hs.trans plan.meter.sloped⟩
 obtain⟨ω,M,K₀,hω,hK,charge,access⟩:=hready L ψ hψ hA
 obtain⟨n,hn',P,hP,hroof,h₀⟩:=SlopeTrim.weighted_square hh.toAtom τ.positive
  hZ hz₀ (Bevel.index_caps H).2 (Or.inr le_rfl) hs hsl le_rfl
  (ω:=ω) (spanMax:=M) (Lmax:=a+w-x.trim) hω
  (bdr:=fun i=>march (K₀ i) 0 xs.origin xs.rest)
  (π:=S.swap l) (fun P hv=>Bevel.stable_axis S P hv)
  hμ IRSProfile.card_index hpay hψ plan charge
 simp only[Bevel.payAt,Sprig.supplement,Nat.sub_zero,Nat.mul_zero,zero_mul,add_zero] at hP
 have hk:=hK n hn'
 rw[base_index] at hk
 exact wide_reject (a:=a) (w:=w) (l:=l) (xs:=xs) hh.full g hh.strong hh.plural hinc hx
  hh.band hh.short hψ hff ρ h₀ (access n hn' P h₀ hroof)
  hsmall hl hpos hk chain (ht.trans hmax) hstep
  (fun z hz i j h₁ h₂=>τ.wide_further hu hμ hψ hallow hP hz h₁ h₂)

end Aster71.Swell
end
end

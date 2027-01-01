import ProximityPrize.SubmissionLower.BevelRate
import ProximityPrize.SubmissionLower.Arc029
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section BevelGridTwo
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset DoubleCut
open scoped Classical
variable{a b c d e h i j k l m n p q r s t u v w x y z:ℕ}
def clearRow(a w z p v q t:ℕ):ℤ:=6*(DoubleCut.volume a w z p v q t:ℤ)
theorem two_formula(ha:w≤a)(hq:q≤t)(hw:t≤q+w)(hp:t≤q+2*p)
  (he:(t-q)%2=0):
  clearRow a w z p 2 q t=integrated (w-(t-q):ℕ) (a-(t-q)/2:ℕ) (choices w z (t-q)):=by
 have h:t-q≤w:=by omega
 rw[clearRow,DoubleCut.volume,ite_eq_left hq,ite_eq_left rfl,←two_closed ha,
  two_sum h he (by omega),families ha h he (by unfold choices;omega)]
end Aster71.Swell
end
end BevelGridTwo
section BevelGridThree
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset DoubleCut
open scoped Classical
variable{a b c d e h i j k l m n p q r s t u v w x y z:ℕ}
theorem triple_vol(ha:w≤a)(z p t:ℕ):
  2*vol3 a w z p t=(w+1-t)*DoubleCut.length z p t*(2*a+1+DoubleCut.start p t+DoubleCut.length z p t-w):=by
 rw[←three_closed ha,three_sum]
 have hs:∀i<length z p t,
   2*(∑j∈range (w+1-t),(a+1-(j+prev3 p t i+last3 p t i))) =
    (w+1-t)*(2*a+1+DoubleCut.start p t-w+1+2*i):=by
  intro i hi
  refine DoubleCut.descending fun j hj=> ?_
  have h:=three_data hi
  have he:last3 p t i=DoubleCut.start p t+2*i:=rfl
  omega
 have he:
   2*(∑i∈range (length z p t),∑j∈range (w+1-t),(a+1-(j+prev3 p t i+last3 p t i))) =
    (w+1-t)*length z p t*(2*a+1+DoubleCut.start p t+length z p t-w):=by
  rw[mul_sum,sum_congr rfl (fun i hi=>hs i (mem_range.mp hi)),←mul_sum,DoubleCut.ascending,
   mul_assoc,show 2*a+1+DoubleCut.start p t-w+length z p t=2*a+1+DoubleCut.start p t+length z p t-w by omega]
 exact he
end Aster71.Swell
end
end BevelGridThree
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section MixedTotal
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace Aster71.LinearRows
variable{a b u w t:ℕ}
/-- Evaluate the integral by two natural products and one final subtraction. -/
def plain(a w t:ℕ):=
 let z:=w+t/2-2*t
 let n:=min (t/2+1) (w+t/2+1-2*t)
 let h:=2*(a-(t-t/2))+2
 n*(6*(z+1)*(h-z)+(n-1)*(2*n-1)-3*(h+1)*(n-1))/12
theorem plain_eq(ha:w≤a)(t:ℕ):plain a w t=vol a w t:=by
 let z:=rem w t
 let n:=length w t
 let h:=2*(a-cut t)+2
 have hz:z≤h:=by unfold h z rem cut;omega
 let L:=6*(z+1)*(h-z)+(n-1)*(2*n-1)
 let R:=3*(h+1)*(n-1)
 have hh:(2:ℤ)*(a-cut t:ℕ)+2-(z:ℤ)= ↑(h-z):=by unfold h at *;omega
 have he:integrated z (↑(h-z:ℕ)) n=(↑(n*L):ℤ)-↑(n*R):=by
  unfold integrated L R
  by_cases hn:n=0
  · simp[hn]
  simp only[Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,
   Nat.cast_sub hz,Nat.cast_sub (show 1≤n by omega),
   Nat.cast_sub (show 1≤2*n by omega)]
  ring
 change n*(L-R)/12=(integrated z (2*(a-cut t:ℕ)+2-(z:ℤ)) n/12).toNat
 rw[hh,he,Nat.mul_sub]
 omega
def simple(a w b u q t:ℕ):=
 plain a w t-(if q≤t then plain (a-b) (w-u) (t-q) else 0)
theorem simple_eq (ha : w≤a) (ht : w-u ≤ a-b) (q : ℕ) :
    simple a w b u q = count a w b u q := by
  funext t
  simp only [simple,count,plain_eq ha,plain_eq ht]
end Aster71.LinearRows
namespace Aster71.Swell
variable{a b c d e i j l q r u w x z:ℕ}{xs:List Node}
open Finset
theorem cropRow(i x:ℕ)(xs:List Node)(a w b u:ℕ):
  rowSeries (LinearRows.simple a w b u 3) w 5 9 0 i x xs =
  rowSeries (LinearRows.simple a w b u 3) (2*w/3) 5 9 0 i x xs:=by
 rw[rowSeries_eq _ (by decide) (Nat.zero_le _),rowSeries_eq _ (by decide) (Nat.zero_le _)]
 symm
 refine sum_subset (fun t ht=> ?_) ?_
 · simp only[mem_Ico] at ht ⊢
   omega
 intro t ht hn
 simp only[mem_Ico] at ht hn
 have h₀:w+t/2+1-2*t=0:=by omega
 have hz:LinearRows.plain a w t=0:=by
  simp only[LinearRows.plain,h₀,Nat.min_zero,Nat.zero_mul,Nat.zero_div]
 rw[LinearRows.simple,hz,Nat.zero_sub,zero_mul]
end Aster71.Swell
end
end MixedTotal
section BevelBank
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset DoubleCut
open scoped Classical
variable{a b c d e h i j k l m n p q r s t u v w x y z:ℕ}{cuts:List ℕ}{xs:List Node}
def OrderedD(b a w z p r:ℕ):= ∀t:ℕ,
  (rowC (a-b) (w-6) (z-2) (p-r) r (2*r) t).card≤(rowC a w z p r 0 t).card
end Aster71.Swell
end
end BevelBank
section BevelCards
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset Banner
open scoped Classical
variable{a b c d e h i j k l m n p q r s t u v w x y z:ℕ}{cuts:List ℕ}{xs:List Node}
structure Basics(b u a w l e:ℕ):Prop where
 floor:floorCash u≤cash b u
 small:b*a<2130706433
 labels:a≤l
 bound:l<18000000
 positive:0<e
 large:w≤a
 residual:w-u≤a-b
theorem page_basic(h:pageMix b u a w l e i x xs=true):
  Basics b u a w l e∧chainMix b u a w l e i x xs=true:=by
 rw[pageMix,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩:=h
 exact⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩
structure Card(b u a w l e c:ℕ):Prop extends Basics b u a w l e where
 supply:∀q,start u≤q→ q≤u→ ∃r:ℕ→ℕ,
  (∑t∈range (w+1),increment a w b u q t*r t)≤c ∧
   ∀t≤w,Mixed b u a w l e q t (r t)
theorem card(h:pageMix b u a w l e i x xs=true)
  (hs:∀q,start u≤q→ q≤u→ rowSeries (count a w b u q) w u q 0 i x xs≤c):
  Card b u a w l e c:=by
 obtain⟨ha,hc⟩:=page_basic h
 refine⟨ha,fun q hq hk=>⟨bdr u q i x xs,?_,fun t ht=>bdr_mix ha.positive hk ht hc⟩⟩
 have hp:0<q:=by unfold start at hq;split at hq<;>omega
 have hv:=hs q hq hk
 rw[rowSeries_eq _ hp (Nat.zero_le _),←range_eq_Ico] at hv
 rw[total_eq ha.large ha.residual,total,Contact.loop_eq]
 exact hv
structure CardC(b u a w z l e c:ℕ):Prop extends Basics b u a w l e where
 supply:∃r:ℕ→ℕ,
  (∑t∈range (w+1),Clipped.incrementC a w z b u u t*r t)≤c ∧
   ∀t≤w,Mixed b u a w l e u t (r t)
structure CardD(b u a w z p r l e c:ℕ):Prop extends Basics b u a w l e where
 rule:r=2∨r=3
 supply:OrderedD b a w z p r→ ∃f:ℕ→ℕ,
  (∑t∈range (w+1),DoubleCut.incrementC a w z p r b u (2*r) t*f t)≤c ∧
   ∀t≤w,Mixed b u a w l e u t (f t)
def MixedLin(b u a w l e t r:ℕ):=
 ∃(k:ℕ) (y:ℚ),3*t<4*(k+1)∧y<r+1∧(Offer b u a w l e k y∨OfferF b u a w l e k y)
structure CardM(b u a w l e c:ℕ):Prop extends Basics b u a w l e where
 supply:∃r:ℕ→ℕ,
  (∑t∈range (w+1),incrementLin a w b u 3 t*r t)≤c ∧
   ∀t≤w,MixedLin b u a w l e t (r t)
end Aster71.Swell
end
end BevelCards
end
section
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
theorem selectD{z₀ p₀ r₂:ℕ}(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:income b u₁<I₀.card)(hx:floorCash u₁≤cash b u₁)
  (hp:core b u₁)(hr:ShortEq k₀ H)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈DoubleCut.roofC φ l a w z₀ p₀ r₂ (n+1))
  (hM:r₂=2∨r₂=3)(hW:DoubleCut.spanIndex r₂ H=2*r₂)(h₆:u₁=6)
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:u₁*n<6*radius u₁*(k+1))
  (hslant:∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  1000000*((cash b u₁:ℚ)+18)<shared l k μ τ (price b u₁ a w)
   (price b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=regular hh g hn hx hp hr hφ hf
 have hv:Plane.Multiplicity φ δ (radius u₁):=by
  rw[h₆]
  exact Plane.single φ δ
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
 rw[←hh.degree] at hsmall
 have hu':6*n<6*radius u₁*(k+1):=by simpa only[h₆] using hu
 have hguard:=Plane.pair_guarded hφ hf hsep hd hb hsmall hv hu' h₀ hroof hM hW
 have hfull:h∈Banner.roof φ l a w (w+1):=by
  refine(Banner.palette_mono le_rfl (Submodule.map_mono ?_)) hroof
  intro F hF
  refine Banner.tail_mem.mpr fun x hx=> ?_
  obtain⟨h1,h2,_,_,_⟩:=DoubleCut.strip_memC.mp (DoubleCut.tail_memC.mp hF x hx)
  refine Banner.strip_mem.mpr ⟨h1,h2,?_⟩
  rw[Banner.tail_eq]
  rw[Contact.ord_eq] at h2
  omega
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=bounds hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.combined hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hfull (hl.trans (by decide)) hμ hk hτ hguard
  hslant
 rw[hB.price_eq,hB.price_eq] at hsum
 exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum
theorem selectDF{z₀ p₀ r₂:ℕ}(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:income b u₁<I₀.card)(hx:floorCash u₁≤cash b u₁)
  (hp:core b u₁)(hr:ShortEq k₀ H)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈DoubleCut.roofC φ l a w z₀ p₀ r₂ (n+1))
  (hM:r₂=2∨r₂=3)(hW:DoubleCut.spanIndex r₂ H=2*r₂)(h₆:u₁=6)
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:u₁*n<6*radius u₁*(k+1))
  (hslant:∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  1000000*((cash b u₁:ℚ)+18)<sharpened l k μ τ (price b u₁ a w)
   (price b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=regular hh g hn hx hp hr hφ hf
 have hv:Plane.Multiplicity φ δ (radius u₁):=by
  rw[h₆]
  exact Plane.single φ δ
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
 rw[←hh.degree] at hsmall
 have hu':6*n<6*radius u₁*(k+1):=by simpa only[h₆] using hu
 have hguard:=Plane.pair_guarded hφ hf hsep hd hb hsmall hv hu' h₀ hroof hM hW
 have hfull:h∈Banner.roof φ l a w (w+1):=by
  refine(Banner.palette_mono le_rfl (Submodule.map_mono ?_)) hroof
  intro F hF
  refine Banner.tail_mem.mpr fun x hx=> ?_
  obtain⟨h1,h2,_,_,_⟩:=DoubleCut.strip_memC.mp (DoubleCut.tail_memC.mp hF x hx)
  refine Banner.strip_mem.mpr ⟨h1,h2,?_⟩
  rw[Banner.tail_eq]
  rw[Contact.ord_eq] at h2
  omega
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=bounds hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.facet hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hfull (hl.trans (by decide)) hμ hk₀ hk hτ hguard
  hslant
 rw[hB.price_eq,hB.price_eq] at hsum
 exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum
end Aster71.Swell
end
end
end

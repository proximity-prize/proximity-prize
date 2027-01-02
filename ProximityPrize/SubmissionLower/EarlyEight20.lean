import ProximityPrize.SubmissionLower.PeakRowGroup10
import ProximityPrize.SubmissionLower.Substitute19
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 36000000
set_option maxRecDepth 36000
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open aaf
open Gauge
open abm
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:abn Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial abk.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
open abk.Protocol
open aeP aae
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:aeQ}{basis:family.Basis}
open aaq
variable{k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)
variable{χ:ℕ}
def Affine.j4S(χ b u a w l e t r:ℕ):=
 ∃(k:ℕ) (y:ℚ),t<k+1∧y<r+1 ∧
  (Affine.aai (Affine.aQ9 χ) b u a w l e k y∨Affine.aaj (Affine.aQ9 χ) b u a w l e k y)
theorem j4W(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:aaP b u₁<I₀.card)(hgate:aaI u₁≤a4T b u₁)
  (hinc:Affine.budget (Affine.aQ9 χ) b u₁<I₀.card)(hx:aaI u₁≤Affine.fuel (Affine.aQ9 χ) b u₁)
  (hp:core b u₁)(hr:aeU k₀ H)
  {z₀:ℕ}(bmB:bmw b u₁ a w z₀)
  (htop:bgm.bgp H≤1)(hm:pderiv 2 (pderiv 3 H)≠0)
  (hφ:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈aag.afr φ l a w w w 2 (2*n+1))
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hW:aag.afz 2 H=4)(hu:n<k+1)
  (hslant:∀z∈aeZ H J I₀,afy φ (J z) μ τ (algebraMap E Φ (afd E (ρ z))) h):
  1000000*((Affine.fuel (Affine.aQ9 χ) b u₁:ℚ)+18)<shared l k μ τ (agx b u₁ z₀ 0)
   (agx b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  afh hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=afb hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=bmz hh g hn hgate hp hr bmB.1 htop hφ hf
 have hv:Plane.Multiplicity φ δ 2:=Plane.bmA hφ hf hsep hd htop hm
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
 rw[←hh.degree] at hsmall
 have hu':6*(2*n)<6*2*(k+1):=by omega
 have hguard:=Plane.aff hφ hf hsep hd hb hsmall hv hu' h₀ hroof (Or.inl rfl) hW
 have hfull:h∈aab.afq φ l a w (w+1):=by
  refine(aab.afg le_rfl (Submodule.map_mono ?_)) hroof
  intro F hF
  refine aab.afC.mpr fun x hx=> ?_
  obtain⟨h1,h2,_,_,_⟩:=aag.afB.mp (aag.afD.mp hF x hx)
  refine aab.afA.mpr ⟨h1,h2,?_⟩
  rw[aab.aen]
  rw[adI.ad8] at h2
  omega
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=aay hp
 let ζ:K →+* E:=(afd E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.ae1 hf hd ζ.injective hz
  (fun z he=>g.jets.aeW z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hfull (hl.trans (by decide)) hμ hk hτ hguard
  hslant
 have hA:=bmy hp hB bmB.2.1
 have hC:=bmy hp hB bmB.2.2
 refine lt_of_lt_of_le (Affine.ae0 hh g hinc hx).1 (hsum.trans ?_)
 have hτ₀:=lt_of_le_of_lt (Nat.cast_nonneg k) hk
 have hτ₁:=sub_pos.mpr hk
 unfold shared
 gcongr
theorem j4X(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:aaP b u₁<I₀.card)(hgate:aaI u₁≤a4T b u₁)
  (hinc:Affine.budget (Affine.aQ9 χ) b u₁<I₀.card)(hx:aaI u₁≤Affine.fuel (Affine.aQ9 χ) b u₁)
  (hp:core b u₁)(hr:aeU k₀ H)
  {z₀:ℕ}(bmB:bmw b u₁ a w z₀)
  (htop:bgm.bgp H≤1)(hm:pderiv 2 (pderiv 3 H)≠0)
  (hφ:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈aag.afr φ l a w w w 2 (2*n+1))
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hW:aag.afz 2 H=4)(hu:n<k+1)
  (hslant:∀z∈aeZ H J I₀,afy φ (J z) μ τ (algebraMap E Φ (afd E (ρ z))) h):
  1000000*((Affine.fuel (Affine.aQ9 χ) b u₁:ℚ)+18)<aa6 l k μ τ (agx b u₁ z₀ 0)
   (agx b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  afh hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=afb hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=bmz hh g hn hgate hp hr bmB.1 htop hφ hf
 have hv:Plane.Multiplicity φ δ 2:=Plane.bmA hφ hf hsep hd htop hm
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
 rw[←hh.degree] at hsmall
 have hu':6*(2*n)<6*2*(k+1):=by omega
 have hguard:=Plane.aff hφ hf hsep hd hb hsmall hv hu' h₀ hroof (Or.inl rfl) hW
 have hfull:h∈aab.afq φ l a w (w+1):=by
  refine(aab.afg le_rfl (Submodule.map_mono ?_)) hroof
  intro F hF
  refine aab.afC.mpr fun x hx=> ?_
  obtain⟨h1,h2,_,_,_⟩:=aag.afB.mp (aag.afD.mp hF x hx)
  refine aab.afA.mpr ⟨h1,h2,?_⟩
  rw[aab.aen]
  rw[adI.ad8] at h2
  omega
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=aay hp
 let ζ:K →+* E:=(afd E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.ae3 hf hd ζ.injective hz
  (fun z he=>g.jets.aeW z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hfull (hl.trans (by decide)) hμ hk₀ hk hτ hguard
  hslant
 have hA:=bmy hp hB bmB.2.1
 have hC:=bmy hp hB bmB.2.2
 refine lt_of_lt_of_le (Affine.ae0 hh g hinc hx).1 (hsum.trans ?_)
 have hτ₀:=lt_of_le_of_lt (Nat.cast_nonneg k) hk
 have hτ₁:=sub_pos.mpr hk
 have hW:=aa8 μ hτ₀ (by exact_mod_cast hk₀:(0:ℚ)<k)
 unfold aa6
 gcongr
theorem j4T(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:aaP b u₁<I₀.card)(hgate:aaI u₁≤a4T b u₁)
  (hinc:Affine.budget (Affine.aQ9 χ) b u₁<I₀.card)(hp:core b u₁)(hr:aeU k₀ H)
  {z₀:ℕ}(bmB:bmw b u₁ a w z₀)
  (htop:bgm.bgp H≤1)(hm:pderiv 2 (pderiv 3 H)≠0)(hW:aag.afz 2 H=4)
  (hφ:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈aag.afr φ l a w w w 2 (2*n+1))
  (page:Affine.Basics (Affine.aQ9 χ) b u₁ a w l e)
  (hs:Affine.j4S χ b u₁ z₀ 0 l e n r)
  (hd:d≤890)(he:e≤m)
  (ht:∀z∈aeZ H J I₀,∀i j:ℕ,47205*j+d*i≤r→aaN u₁*j≤m →
   h∈aeV.afM φ (J z) (algebraMap E Φ (afd E (ρ z))) i (j+1)):
  False:=by
 obtain⟨k,y,hu,hy,ho|ho⟩:=hs
 · obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,ad3⟩:=ho.slope page.positive
   refine(ad3.abe hp page.bound hμ hk).not_gt
    (j4W hh g hn hgate hinc page.floor hp hr bmB htop hm hφ hf ρ h₀ hroof page.small page.bound
     hμ hk hτ hW hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:aaN u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.afx h₁ (by exact_mod_cast hκ:(47205:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
 · obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,ad3⟩:=ho.slope page.positive
   have hk₀:0<k:=by exact_mod_cast ho.step
   refine(ad3.abe hp page.bound hμ hk₀ hk).not_gt
    (j4X hh g hn hgate hinc page.floor hp hr bmB htop hm hφ hf ρ h₀ hroof page.small page.bound
     hμ hk₀ hk hτ hW hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:aaN u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.afx h₁ (by exact_mod_cast hκ:(47205:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
end aaa.aap
end
noncomputable section
namespace aaa.aap.Affine
open aaf
open Gauge
open abm
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:abn Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial abk.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
open abk.Protocol
open aeP aae
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:aeQ}{basis:family.Basis}
open aaq
variable{k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)
variable{σ:Scheme}
open Plane
theorem j4V{z₀ p₀ r₂:ℕ}(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:budget σ b u₁<I₀.card)(hp:core b u₁)(hr:aeU k₀ H)
  (hpath:Path σ φ δ g.d H b)
  (he₂:∀z∈I₀,eval (J z) (pderiv 3 (pderiv 3 H))≠0)
  (hφ:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈aag.afr φ l a w z₀ p₀ r₂ (n+1))
  (hW:aag.afz r₂ H=2*r₂)(h₆:u₁=6)
  (page:Basics σ b u₁ a w l e)(hRule:r₂=2∨r₂=3)
  (hs:Mixed σ b u₁ a w l e u₁ n r)
  (hd:d≤890)(he:e≤m)
  (ht:∀z∈aeZ H J I₀,∀i j:ℕ,47205*j+d*i≤r→aaN u₁*j≤m →
   h∈aeV.afM φ (J z) (algebraMap E Φ (afd E (ρ z))) i (j+1)):
  False:=by
 rcases hs with hs | hs
 · obtain⟨k,y,hu,hy,ho⟩:=hs
   obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,ad3⟩:=ho.slope page.positive
   refine(ad3.abe hp page.bound hμ hk).not_gt
    (aft hh g hn page.floor hp hr hpath he₂ hφ hf ρ h₀ hroof hRule hW h₆ page.small page.bound
     hμ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:aaN u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.afx h₁ (by exact_mod_cast hκ:(47205:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
 · obtain⟨k,y,hu,hy,ho⟩:=hs
   obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,ad3⟩:=ho.slope page.positive
   have hk₀:0<k:=by exact_mod_cast ho.step
   refine(ad3.abe hp page.bound hμ hk₀ hk).not_gt
    (afu hh g hn page.floor hp hr hpath he₂ hφ hf ρ h₀ hroof hRule hW h₆ page.small page.bound
     hμ hk₀ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:aaN u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.afx h₁ (by exact_mod_cast hκ:(47205:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
theorem j4U(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:budget σ b u₁<I₀.card)(hp:core b u₁)(hr:aeU k₀ H)
  (hpath:Path σ φ δ g.d H b)
  (he₂:∀z∈I₀,eval (J z) (pderiv 3 (pderiv 3 H))≠0)
  (hφ:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈aab.afq φ l a w (n+1))
  (hW:aab.width H=u₁)(h₇:u₁=7)
  (page:Basics σ b u₁ a w l e)
  (hs:Mixed σ b u₁ a w l e u₁ n r)
  (hd:d≤890)(he:e≤m)
  (ht:∀z∈aeZ H J I₀,∀i j:ℕ,47205*j+d*i≤r→aaN u₁*j≤m →
   h∈aeV.afM φ (J z) (algebraMap E Φ (afd E (ρ z))) i (j+1)):
  False:=by
 rcases hs with hs | hs
 · obtain⟨k,y,hu,hy,ho⟩:=hs
   obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,ad3⟩:=ho.slope page.positive
   refine(ad3.abe hp page.bound hμ hk).not_gt
    (afv hh g hn page.floor hp hr hpath he₂ hφ hf ρ h₀ hroof hW h₇ page.small page.bound
     hμ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:aaN u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.afx h₁ (by exact_mod_cast hκ:(47205:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
 · obtain⟨k,y,hu,hy,ho⟩:=hs
   obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,ad3⟩:=ho.slope page.positive
   have hk₀:0<k:=by exact_mod_cast ho.step
   refine(ad3.abe hp page.bound hμ hk₀ hk).not_gt
    (afw hh g hn page.floor hp hr hpath he₂ hφ hf ρ h₀ hroof hW h₇ page.small page.bound
     hμ hk₀ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:aaN u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.afx h₁ (by exact_mod_cast hκ:(47205:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
end aaa.aap.Affine
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.hNr.pyT
open adI Biv Finset abk.Geometry.anM abk.Geometry MvPolynomial aap
open scoped Classical
variable{a b w z p q t y i j n g:ℕ}
def aqL(c d:ℕ):=2*c+3*d
theorem pO9(m v n:ℕ)(hv:v≤m+1):
  6*(↑(∑i∈range n,∑s∈range (m+1),(v-i-s)):ℤ) =
   mW9.nQS v-mW9.nQS (↑(v-n:ℕ):ℤ):=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[sum_range_succ,Nat.cast_add,mul_add,ih,mW9.nUc _ _ (by omega),Nat.sub_sub]
  ring
theorem adt(hz:w≤z)(hp:w≤p)(hy:2*y≤w)
  (hq:q≤t)(ht:t-q≤w):
  6*(↑(∑x∈nT3 w z p aqL q t,fuR y x):ℤ) =
   mW9.nQS (↑(y-(t-q+1)/2:ℕ):ℤ)-
   mW9.nQS (↑(y-1-2*(t-q)/3:ℕ):ℤ):=by
 let r:=t-q
 have hs:(∑x∈nT3 w z p aqL q t,fuR y x) =
   ∑i∈range (num r),∑s∈range (w-r+1),(y-(r+1)/2-i-s):=by
  symm
  rw[←sum_product']
  refine sum_bij' (fun x _=>(w-r-x.2,second r x.1,aap.arP r x.1,x.2))
   (fun x _=>(x.2.2.1/2,x.2.2.2)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i,s⟩ hx
    simp only[mem_product,mem_range] at hx
    have he:=parameters hx.1
    rw[nT4]
    simp only[aqL]
    unfold r at *
    omega
  · rintro ⟨j,c,d,s⟩ hx
    rw[nT4] at hx
    unfold aqL at hx
    simp only[mem_product,mem_range,num,r]
    refine⟨(Nat.le_div_iff_mul_le (by decide:0<6)).mpr ?_,by omega⟩
    have hd:(t-q)%2=d%2:=by omega
    omega
  · rintro ⟨i,s⟩ _
    simp only[aap.arP,Prod.mk.injEq,and_true]
    omega
  · rintro ⟨j,c,d,s⟩ hx
    rw[nT4] at hx
    unfold aqL at hx
    simp only[second,aap.arP,r,Prod.mk.injEq,true_and,and_true]
    omega
  · rintro ⟨i,s⟩ hx
    simp only[mem_product,mem_range] at hx
    have he:=parameters hx.1
    dsimp only[fuR]
    unfold aap.arP at he ⊢
    omega
 have hn:y-(r+1)/2-num r=y-1-2*r/3:=by
  have hr:r%2=0∨r%2=1:=by omega
  unfold num
  rcases hr with he|he<;>omega
 rw[hs,pO9 _ _ _ (by unfold r;omega),hn]
def aJx(w y q t:ℕ):ℤ:=
 if q≤t∧t-q≤w then
  mW9.nQS (↑(y-(t-q+1)/2:ℕ):ℤ)-mW9.nQS (↑(y-1-2*(t-q)/3:ℕ):ℤ)
 else 0
def value(a w y q t:ℕ):=nNu a w q t-aJx w y q t
theorem hGB(ha:w≤a)(hy:y≤a-w)(hY:2*y≤w)(hz:w≤z)(hp:w≤p)(q t:ℕ):
  value a w y q t=6*((row ⟨a,w,z,p,a+w-y⟩ aab.scale q t).card:ℤ):=by
 have hm (i j c d:ℕ):Finsupp.weight aab.scale (vec i j c d)=aqL c d:=by
  change aab.tail (vec i j c d)=_
  rw[aab.aen]
  rfl
 have hb:m5p a w z p aab.scale q t=aab.row a w q t:=by
  apply Finset.ext
  intro x
  rw[m5p,aab.row,mem_filter,mem_filter,bgQ.inside,entry,ad8,aab.tail]
  constructor<;>rintro ⟨h,k⟩<;>exact⟨by omega,k⟩
 have hl: ∑x∈nT3 w z p aqL q t,fuR y x ≤
   (m5p a w z p aab.scale q t).card:=by
  rw[←nUb ha hy hm]
  exact card_le_card (filter_subset ..)
 rw[value,nNv ha,←hb,nT2 ha hy hm,Nat.cast_sub hl,mul_sub]
 unfold aJx
 split
 next h=>rw[adt hz hp hY h.1 h.2]
 next h=>
  have he:nT3 w z p aqL q t=∅ := by
   apply eq_empty_of_forall_notMem
   rintro ⟨j,c,d,s⟩ hx
   rw[nT4] at hx
   unfold aqL at hx
   omega
  simp[he]
def valid(w y q i j:ℕ):=
 nNr w q i j && decide ((j≤q+2*y∨q+2*y≤ i) ∧
  (j≤q+(3*y-2)/2∨q+(3*y-2)/2≤ i))
theorem aAd(ha:w≤a)(hc:valid w y q i j=true):Series (value a w y q) 6 i j:=by
 simp only[valid,Bool.and_eq_true,decide_eq_true_eq] at hc
 refine(nNs ha hc.1).sub ?_
 intro r hr
 let n:=many (j-i) 6 r
 have aL8 (k:ℕ) (hk:k<n):i+r+6*k<j:=by
  have:=(adG (by decide:0<6) hr).mp hk
  omega
 obtain⟨hc,hx,hy⟩:=hc
 rw[nNr,decide_eq_true_eq] at hc
 rcases hc with h|h|⟨hi,hj⟩
 · refine Cubic.zero fun k hk=> ?_
   have:=aL8 k hk
   simp[aJx,show ¬q≤ i+r+6*k by omega]
 · refine Cubic.zero fun k hk=> ?_
   simp[aJx,show ¬i+r+6*k-q≤w by omega]
 let f:=fun k=>i+r+6*k-q
 have h₁:bhA n (fun k=>y-(f k+1)/2):=by
  rcases hx with hx|hx
  · refine⟨↑(y-(i+r-q+1)/2),-3,fun k hk=> ?_⟩
    have:=aL8 k hk
    dsimp only[f]
    omega
  exact⟨0,0,fun k _=>by dsimp only[f];omega⟩
 have h₂:bhA n (fun k=>y-1-2*f k/3):=by
  rcases hy with hy|hy
  · refine⟨↑(y-1-2*(i+r-q)/3),-4,fun k hk=> ?_⟩
    have:=aL8 k hk
    dsimp only[f]
    omega
  exact⟨0,0,fun k _=>by dsimp only[f];omega⟩
 refine((mW9.nUa h₁).sub (mW9.nUa h₂)).congr fun k hk=> ?_
 have:=aL8 k hk
 simp only[aJx,f,if_pos (by omega:q≤ i+r+6*k∧i+r+6*k-q≤w)]
def edges(w y q:ℕ):=[q,q+w+1,q+2*y,q+(3*y-2)/2]
def aXv(a w b y g:ℕ):bl7 where
 eval:=fun t=>value a w y 0 t-value (a-b) (w-5) (y+g-5) 5 t
 abb:=6
 valid:=fun i j=>valid w y 0 i j && valid (w-5) (y+g-5) 5 i j
 breaks:=mW9.sorted (edges w y 0 ++ edges (w-5) (y+g-5) 5)
theorem sound{z' p':ℕ}
  (ha:w≤a)(hy:y≤a-w)(hY:2*y≤w)(hz:w≤z)(hp:w≤p)
  (ha':w-5≤a-b)(hy':y+g-5≤a-b-(w-5))(hY':2*(y+g-5)≤w-5)
  (hz':w-5≤z')(hp':w-5≤p')
  (h:∀t,(row ⟨a-b,w-5,z',p',a-b+(w-5)-(y+g-5)⟩ aab.scale 5 t).card ≤
   (row ⟨a,w,z,p,a+w-y⟩ aab.scale 0 t).card):
  (aXv a w b y g).Sound
   (increment ⟨a,w,z,p,a+w-y⟩ ⟨a-b,w-5,z',p',a-b+(w-5)-(y+g-5)⟩ aab.scale 5):=by
 refine⟨Nat.succ_pos 5,?_,?_⟩
 · intro t
   simp only[aXv,increment,Nat.cast_sub (h t),hGB ha hy hY hz hp,
    hGB ha' hy' hY' hz' hp',mul_sub]
 intro i j hj
 change (_ && _)=true at hj
 rw[Bool.and_eq_true] at hj
 exact(aAd ha hj.1).sub (aAd ha' hj.2)
end aaa.hNr.pyT
end
noncomputable section
namespace aaa.nPm
section
open aaa.adH.Tilt aaa.adH.Tilt.Four
open aaa.adI aaa.adH aaa.aab MvPolynomial Finset Module
open abk.Geometry abk.agR
open aeP Raw aae
open scoped Classical
local notation "Coord" => Fin 4
structure hM8 where
 degree:ℕ
 index:ℕ
 arP:ℕ
 pair:ℕ
 aum:ℕ
 slope:ℕ
variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial Coord E →ₐ[E] L}{F H:MvPolynomial Coord E}
 {A:hM8}{ω:Coord→ℕ}{r t:ℕ}{x:Shape}
def hM8.hNa(A:hM8)(F:MvPolynomial Coord E):Prop:=
 F.totalDegree≤A.degree∧idx F≤A.index∧bgm.bgp F≤A.arP ∧
  aeA F≤A.pair∧hNp F≤A.aum∧aTw F≤A.slope
def hM8.residual(A:hM8)(H:MvPolynomial Coord E):hM8:=
 ⟨A.degree-H.totalDegree,A.index-idx H,A.arP-bgm.bgp H,
  A.pair-aeA H,A.aum-hNp H,A.slope-aTw H⟩
def hM8.cells(A:hM8):=
 adH.Tilt.tiles A.degree A.index A.arP A.pair A.aum A.slope
def aha(A:hM8)(ω:Coord→ℕ)(r:ℕ):=
 A.cells.filter (fun x=>Finsupp.weight ω x<r)
def box(E:Type)[Field E](A:hM8)(ω:Coord→ℕ)(r:ℕ):=
 restrictSupport E (↑(aha A ω r):Set Shape)
theorem a8c:x∈aha A ω r↔
  x.degree≤A.degree∧ord x≤A.index∧Finsupp.weight bgm.tag x≤A.arP ∧
  Finsupp.weight aag.tag x≤A.pair∧Finsupp.weight hNn x≤A.aum ∧
  Finsupp.weight adH.slope x≤A.slope ∧
  Finsupp.weight ω x<r:=by
 rw[aha,mem_filter,hM8.cells,adH.Tilt.tiles,mem_filter,bgQ.inside,bgm.aem,aag.aem,hNo,ad8]
 omega
theorem mem_box:F∈box E A ω r↔ ∀x∈F.support,x∈aha A ω r:=
 mem_restrictSupport_iff E
theorem bfC(hn:F≠0):
  F∈box E A ω r↔A.hNa F∧weightedTotalDegree ω F<r:=by
 rw[mem_box]
 constructor
 · intro h
   obtain⟨x,hx,hg⟩:=F.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (fun y=>Finsupp.weight ω y)
   refine⟨⟨Finset.sup_le fun x hx=>(a8c.mp (h x hx)).1,
    Finset.sup_le fun x hx=>(a8c.mp (h x hx)).2.1,
    Finset.sup_le fun x hx=>(a8c.mp (h x hx)).2.2.1,
    Finset.sup_le fun x hx=>(a8c.mp (h x hx)).2.2.2.1,
    Finset.sup_le fun x hx=>(a8c.mp (h x hx)).2.2.2.2.1,
    Finset.sup_le fun x hx=>(a8c.mp (h x hx)).2.2.2.2.2.1⟩,?_⟩
   rw[weightedTotalDegree,hg]
   exact(a8c.mp (h x hx)).2.2.2.2.2.2
 rintro ⟨⟨ha,hw,hz,hp,hs,hL⟩,ht⟩ x hx
 exact a8c.mpr ⟨(le_totalDegree hx).trans ha,(agZ Fin.val F _ hx).trans hw,
  (agZ bgm.tag F _ hx).trans hz,(agZ aag.tag F _ hx).trans hp,
  (agZ hNn F _ hx).trans hs,(agZ adH.slope F _ hx).trans hL,(agZ ω F _ hx).trans_lt ht⟩
theorem aFB(E:Type)[Field E](A:hM8)(ω:Coord→ℕ):
  Monotone (box E A ω):=by
 intro r s hrs F hF
 exact mem_box.mpr fun x hx=>by
  obtain⟨hm,hn⟩:=(Finset.mem_filter.mp (mem_box.mp hF x hx))
  exact Finset.mem_filter.mpr ⟨hm,hn.trans_le hrs⟩
instance ftn:Module.Finite E (box E A ω r):=
 Module.Finite.of_basis (basisRestrictSupport E _)
theorem hNf(E:Type)[Field E](A:hM8)(ω:Coord→ℕ)(r:ℕ):
  finrank E (box E A ω r)=(aha A ω r).card:=by
 rw[box,finrank_eq_card_basis (basisRestrictSupport E _)]
 exact Fintype.card_coe _
def view(φ:MvPolynomial Coord E →ₐ[E] L)(A:hM8)(ω:Coord→ℕ)(r:ℕ):=
 (box E A ω r).map φ.toLinearMap
instance ah6:Module.Finite E (view φ A ω r):=by
 unfold view
 infer_instance
theorem hNe(hh:H≠0)(ha:A.hNa H):
  H*F∈box E A ω r↔F∈box E (A.residual H) ω (r-weightedTotalDegree ω H):=by
 by_cases he:F=0
 · rw[he,mul_zero]
   exact iff_of_true (zero_mem _) (zero_mem _)
 rw[bfC (mul_ne_zero hh he),bfC he]
 unfold hM8.hNa hM8.residual at *
 simp only at *
 unfold idx bgm.bgp aeA hNp aTw at *
 rw[totalDegree_mul_of_isDomain hh he,aia _ hh he,aia _ hh he,
  aia _ hh he,aia _ hh he,aia _ hh he,aia _ hh he]
 omega
theorem hNc(hp:principal φ H)(hh:H≠0)(ha:A.hNa H):
  box E A ω r⊓LinearMap.ker φ.toLinearMap =
   (box E (A.residual H) ω (r-weightedTotalDegree ω H)).map (LinearMap.mulLeft E H):=by
 ext F
 rw[Submodule.mem_inf,LinearMap.mem_ker]
 change F∈box E A ω r∧φ F=0↔_
 rw[hp F]
 constructor
 · rintro ⟨hF,G,rfl⟩
   exact⟨G,(hNe hh ha).mp hF,rfl⟩
 rintro ⟨G,hG,rfl⟩
 exact⟨(hNe hh ha).mpr hG,dvd_mul_right _ G⟩
theorem hNj(hp:principal φ H)(hh:H≠0)(ha:A.hNa H)(r:ℕ):
  finrank E (view φ A ω r)+(aha (A.residual H) ω (r-weightedTotalDegree ω H)).card =
   (aha A ω r).card:=by
 have hx:Function.Injective (LinearMap.mulLeft E H):=fun _ _ he=>mul_left_cancel₀ hh he
 have hg:=(φ.toLinearMap.domRestrict (box E A ω r)).finrank_range_add_finrank_ker
 rw[LinearMap.range_domRestrict,LinearMap.ker_domRestrict,←Submodule.finrank_map_subtype_eq,
  Submodule.map_comap_eq,Submodule.range_subtype,hNc hp hh ha,ahM _ hx,
  hNf,hNf] at hg
 exact hg
def row(A:hM8)(ω:Coord→ℕ)(q t:ℕ):=
 A.cells.filter (fun x=>Finsupp.weight ω x+q=t)
theorem ahY(A:hM8)(ω:Coord→ℕ)(q t:ℕ):
  (aha A ω (t+1-q)).card=(aha A ω (t-q)).card+(row A ω q t).card:=by
 have he:aha A ω (t+1-q)=aha A ω (t-q) ∪ row A ω q t:=by
  ext x
  by_cases hx:x∈A.cells<;>simp[row,aha,hx]<;>omega
 rw[he,card_union_of_disjoint]
 rw[disjoint_left]
 intro x hx hx'
 have h₁:=(mem_filter.mp hx).2
 have h₂:=(mem_filter.mp hx').2
 omega
theorem ah8(φ:MvPolynomial Coord E →ₐ[E] L)(A:hM8)(ω:Coord→ℕ):
  Monotone (view φ A ω):=fun _ _ hrs=>Submodule.map_mono (aFB E A ω hrs)
theorem ah9(φ:MvPolynomial Coord E →ₐ[E] L)(A:hM8)(ω:Coord→ℕ):
  view φ A ω 0=⊥ := by
 apply eq_bot_iff.mpr
 rintro _ ⟨F,hF,rfl⟩
 have hz:F=0:=by
  by_contra he
  exact Nat.not_lt_zero _ ((bfC he).mp hF).2
 rw[hz,map_zero]
 exact zero_mem _
def increment(A B:hM8)(ω:Coord→ℕ)(q t:ℕ):=
 (row A ω 0 t).card-(row B ω q t).card
theorem ah7(hp:principal φ H)(hh:H≠0)(ha:A.hNa H)(t:ℕ):
  finrank E (view φ A ω (t+1))=finrank E (view φ A ω t)+
   increment A (A.residual H) ω (weightedTotalDegree ω H) t:=by
 have hm:=Submodule.finrank_mono (ah8 φ A ω (Nat.le_succ t))
 rw[Nat.succ_eq_add_one] at hm
 have h₁:=hNj (ω:=ω) hp hh ha t
 have h₂:=hNj (ω:=ω) hp hh ha (t+1)
 have he:=ahY A ω 0 t
 rw[Nat.sub_zero,Nat.sub_zero] at he
 rw[ahY,he] at h₂
 unfold increment
 omega
theorem hNl(hp:principal φ H)(hh:H≠0)(ha:A.hNa H)(t:ℕ):
  (row (A.residual H) ω (weightedTotalDegree ω H) t).card≤(row A ω 0 t).card:=by
 have hm:=Submodule.finrank_mono (ah8 φ A ω (Nat.le_succ t))
 rw[Nat.succ_eq_add_one] at hm
 have h₁:=hNj (ω:=ω) hp hh ha t
 have h₂:=hNj (ω:=ω) hp hh ha (t+1)
 have he:=ahY A ω 0 t
 rw[Nat.sub_zero,Nat.sub_zero] at he
 rw[ahY,he] at h₂
 omega
def afq(φ:MvPolynomial Coord E →ₐ[E] L)(l:ℕ)(A:hM8)(ω:Coord→ℕ)(t:ℕ):=
 aab.ahN l (view φ A ω t)
theorem ahW(φ:MvPolynomial Coord E →ₐ[E] L)(l:ℕ)(A:hM8)(ω:Coord→ℕ):
  Monotone (afq φ l A ω):=fun _ _ ht=>afg le_rfl (ah8 φ A ω ht)
theorem ahX(φ:MvPolynomial Coord E →ₐ[E] L)(l:ℕ)(A:hM8)(ω:Coord→ℕ):
  afq φ l A ω 0=⊥ := by
 apply eq_bot_iff.mpr
 intro P hP
 rw[Submodule.mem_bot]
 rw[afq,ah9] at hP
 apply AddMonoidAlgebra.ext
 apply Finsupp.ext
 intro i
 rw[Polynomial.coeff_zero]
 exact(ag5.mp hP).2 i
instance ahU {l:ℕ}:Module.Finite E (afq φ l A ω t):=ahP
theorem ahV(hp:principal φ H)(hh:H≠0)(ha:A.hNa H)(l t:ℕ):
  finrank E (afq φ l A ω (t+1))=finrank E (afq φ l A ω t)+
   (l+1)*increment A (A.residual H) ω (weightedTotalDegree ω H) t:=by
 rw[afq,afq,ahO,ahO,ah7 hp hh ha t,mul_add]
variable{a w z p R q b u l i j r₀ L₀ Lmax:ℕ}
theorem bld{t:ℕ}:
  afq φ l ⟨a,w,z,p,R,Lmax⟩ aab.scale t ≤
   hM7.afq φ l ⟨a,w,z,p,R⟩ aab.scale t:=by
 refine afg le_rfl (Submodule.map_mono ?_)
 intro F hF
 refine hM7.mem_box.mpr fun x hx=> ?_
 obtain⟨ha,hw,hz,hp,hR,_,ht⟩:=a8c.mp (mem_box.mp hF x hx)
 exact hM7.a8c.mpr ⟨ha,hw,hz,hp,hR,ht⟩
variable{k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
theorem hNh{P:ahJ k}(φ:MvPolynomial Coord E →ₐ[E] L)
  (hP:P∈Four.bgs k l a w z p R L₀)(hL:L₀≤Lmax):
  aab.project k φ P∈afq φ l ⟨a,w,z,p,R,Lmax⟩ aab.scale (w+1):=by
 obtain⟨hd,hf⟩:=Four.bk1.mp hP
 refine ag5.mpr ⟨(Polynomial.natDegree_map_le ..).trans hd,fun i=> ?_⟩
 rw[ahR]
 refine⟨toE (P.coeff i),?_,rfl⟩
 apply mem_box.mpr
 intro x hx
 rw[Raw.ahK] at hx
 obtain⟨hv,hR,hS⟩:=mem_filter.mp (Four.bk3.mp (hf i) _ hx)
 refine mem_filter.mpr ⟨mem_filter.mpr ⟨hv,hR,hS.trans hL⟩,?_⟩
 have hw:=(bgQ.inside.mp hv).2.1
 change aab.tail x<w+1
 rw[aab.aen]
 rw[ad8] at hw
 omega
end
section
open adI Finset MvPolynomial aap
open scoped Classical
variable{a b w z p R q t y g u r i j:ℕ}
def agE(a w z p R y:ℕ):=
 y≤a-w∧2*y≤w∧y≤2*z∧y≤p∧y≤R
instance:Decidable (agE a w z p R y):=by unfold agE;infer_instance
/-- A removed point satisfies x₂+2x₃ < y, so none of the three extra caps
can exclude it. The ordinary row and the fourth-order row lose the same points. -/
theorem pO8(hr:agE a w z p R y)(q t:ℕ):
  (row ⟨a,w,z,p,R,a+w-y⟩ aab.scale q t).card+(aab.row a w q t).card =
   (hM7.row ⟨a,w,z,p,R⟩ aab.scale q t).card +
   (hNr.row ⟨a,w,w,w,a+w-y⟩ aab.scale q t).card:=by
 let keep:=fun x:Shape=>Finsupp.weight adH.slope x≤a+w-y
 have h₁:(hM7.row ⟨a,w,z,p,R⟩ aab.scale q t).filter keep =
   row ⟨a,w,z,p,R,a+w-y⟩ aab.scale q t:=by
  apply Finset.ext
  intro x
  simp only[hM7.row,hM7.hM8.cells,adH.Tilt.awu,row,
   hM8.cells,adH.Tilt.tiles,mem_filter,keep]
  tauto
 have h₂:(aab.row a w q t).filter keep =
   hNr.row ⟨a,w,w,w,a+w-y⟩ aab.scale q t:=by
  apply Finset.ext
  intro x
  simp only[aab.row,hNr.row,hNr.hM8.cells,adH.tiles,
   mem_filter]
  constructor
  · rintro ⟨⟨hx,ht⟩,hk⟩
    obtain⟨ha,hw,hz⟩:=adI.entry.mp hx
    refine⟨⟨bgQ.inside.mpr ⟨ha,hw,hz,?_⟩,hk⟩,ht⟩
    rw[ad8] at hw
    omega
  · rintro ⟨⟨hx,hk⟩,ht⟩
    obtain⟨ha,hw,hz,_⟩:=bgQ.inside.mp hx
    exact⟨⟨adI.entry.mpr ⟨ha,hw,hz⟩,ht⟩,hk⟩
 have h₃:(hM7.row ⟨a,w,z,p,R⟩ aab.scale q t).filter (fun x=> ¬keep x) =
   (aab.row a w q t).filter (fun x=> ¬keep x):=by
  apply Finset.ext
  intro x
  simp only[hM7.row,hM7.hM8.cells,adH.Tilt.awu,
   aab.row,mem_filter]
  constructor
  · rintro ⟨⟨⟨hx,_⟩,ht⟩,hk⟩
    obtain⟨ha,hw,_,_⟩:=bgQ.inside.mp hx
    refine⟨⟨adI.entry.mpr ⟨ha,hw,?_⟩,ht⟩,hk⟩
    rw[ad8] at hw
    omega
  · rintro ⟨⟨hx,ht⟩,hk⟩
    obtain⟨ha,hw,_⟩:=adI.entry.mp hx
    have hk':¬Finsupp.weight adH.slope x≤a+w-y:=hk
    rw[adH.aei] at hk'
    have hw':=hw
    rw[ad8] at hw'
    have hbound:x 2+2*x 3<y:=by omega
    unfold agE at hr
    refine⟨⟨⟨bgQ.inside.mpr ⟨ha,hw,?_,?_⟩,?_⟩,ht⟩,hk⟩<;>omega
 have h₄:=Finset.card_filter_add_card_filter_not
  (s:=hM7.row ⟨a,w,z,p,R⟩ aab.scale q t) keep
 have h₅:=Finset.card_filter_add_card_filter_not (s:=aab.row a w q t) keep
 rw[h₁,h₃] at h₄
 rw[h₂] at h₅
 omega
def rate(a w z p R y q t:ℕ):ℤ:=
 hM7.hNk a w z p R q t-(nNu a w q t-hNr.pyT.value a w y q t)
theorem mSy(ha:w≤a)(hr:agE a w z p R y)(q t:ℕ):
  rate a w z p R y q t =
   6*((row ⟨a,w,z,p,R,a+w-y⟩ aab.scale q t).card:ℤ):=by
 have hh:=pO8 hr q t
 rw[rate,hM7.hNk,←hM7.aA1 ha,nNv ha,
  hNr.pyT.hGB ha hr.1 hr.2.1 le_rfl le_rfl]
 omega
def valid(w z p R y q i j:ℕ):=
 hM7.gate z p R q i j && hNr.pyT.valid w y q i j
theorem aAd(ha:hM7.hKM a w z p R)(hc:valid w z p R y q i j=true):
  Series (rate a w z p R y q) 6 i j:=by
 rw[valid,Bool.and_eq_true] at hc
 have h₀:=hc.2
 rw[hNr.pyT.valid,Bool.and_eq_true] at h₀
 exact(hM7.phase ha hc.1).sub ((nNs ha.1 h₀.1).sub
  (hNr.pyT.aAd ha.1 hc.2))
def edges(w z p R y q:ℕ):=
 hM7.edges z p R q ++ hNr.pyT.edges w y q
def aXv(a w z p R b u r q y g:ℕ):bl7 where
 eval:=fun t=>rate a w z p R y 0 t-rate (a-b) (w-u) (z-2) (p-r) (R-4) (y+g-u) q t
 abb:=6
 valid:=fun i j=>valid w z p R y 0 i j && valid (w-u) (z-2) (p-r) (R-4) (y+g-u) q i j
 breaks:=hNr.mW9.sorted (edges w z p R y 0 ++ edges (w-u) (z-2) (p-r) (R-4) (y+g-u) q)
theorem sound(ha:hM7.hKM a w z p R)
  (hb:hM7.hKM (a-b) (w-u) (z-2) (p-r) (R-4))
  (hr:agE a w z p R y)(hr':agE (a-b) (w-u) (z-2) (p-r) (R-4) (y+g-u))
  (h:∀t,(row ⟨a-b,w-u,z-2,p-r,R-4,a-b+(w-u)-(y+g-u)⟩ aab.scale q t).card ≤
   (row ⟨a,w,z,p,R,a+w-y⟩ aab.scale 0 t).card):
  (aXv a w z p R b u r q y g).Sound
   (increment ⟨a,w,z,p,R,a+w-y⟩ ⟨a-b,w-u,z-2,p-r,R-4,a-b+(w-u)-(y+g-u)⟩ aab.scale q):=by
 refine⟨Nat.succ_pos 5,?_,?_⟩
 · intro t
   simp only[aXv,increment,Nat.cast_sub (h t),mSy ha.1 hr,mSy hb.1 hr',mul_sub]
 intro i j hj
 change (_ && _)=true at hj
 rw[Bool.and_eq_true] at hj
 exact(aAd ha hj.1).sub (aAd hb hj.2)
end
end aaa.nPm
end
noncomputable section
namespace aaa.bdV
open aap Finset adH
open scoped Classical
variable{a b w z p r u i j t l y g d c q v χ:ℕ}
structure fZ4 where
 origin:ℕ
 adu:List Node
def fZ4.cost(n:fZ4)(v q t:ℕ):=bdr v q 0 n.origin n.adu t
def fZ4.test(n:fZ4)(P:bl7)(w v q c:ℕ):=
 match P.nSp (fun t=>(P.eval t).toNat) w v q 0 0 n.origin n.adu with
 | some x=>decide (x≤c)
 | none=>false
theorem fZ4.bound{n:fZ4}{P:bl7}{f:ℕ→ℕ}
  (h:P.Sound f)(hq:0<q)(hc:n.test P w v q c=true):
  ∑t∈range (w+1),f t*n.cost v q t≤c:=by
 unfold test at hc
 split at hc
 · rename_i x hx
   rw[decide_eq_true_eq] at hc
   rw[range_eq_Ico]
   have he (t:ℕ):P.eval t=((P.eval t).toNat:ℤ):=by
    exact(Int.toNat_of_nonneg (by rw[h.clear];positivity)).symm
   exact(bl7.otj h he (Nat.zero_le _) hq hx).trans hc
 contradiction
theorem fZ4.mXb{n:fZ4}{P:bl7}{f:ℕ→ℕ}
  (h:P.Sound (fun t=>2*f t))(hq:0<q)(hc:n.test P w v q (2*c)=true):
  ∑t∈range (w+1),f t*n.cost v q t≤c:=by
 have hh:=bound h hq hc
 simp_rw [mul_assoc,←mul_sum] at hh
 omega
structure Info where
 b:ℕ
 u:ℕ
 r:ℕ
 family:ℕ
 gap:ℕ
 bd1:ℕ
def Info.aQ9(k:Info):=if k.gap=2 then 30 else 31
def Info.quick(k:Info):=decide (k.u=6∧8≤k.b∧k.b≤17)
def Info.prefix(k:Info)(g:ℕ)(aeN m:Bool):Affine.Scheme:=
 ((if k.gap=2 then (if g=3 then 24 else 20) else 10,k.r,if aeN=true∧k.r=2 then m else false),aeN)
structure avX where
 a:ℕ
 w:ℕ
 z:ℕ
 p:ℕ
 R:ℕ
 l:ℕ
 d:ℕ
 c:ℕ
 alt:ℕ
 cut:ℕ
 c7a:fZ4
 hNF:fZ4
variable{k:Info}{s:avX}{n:fZ4}{σ:Affine.Scheme}
def avX.hNz(s:avX)(k:Info)(σ:Affine.Scheme)(n:fZ4):=
 Affine.aa1 σ k.b k.u s.a s.w s.l s.d 0 n.origin n.adu
def avX.nP2(s:avX)(k:Info)(n:fZ4)(v q:ℕ):=
 n.test (hM7.aXv s.a s.w s.z s.p s.R k.b k.u k.r q) s.w v q s.c
instance {a w z p R:ℕ}:Decidable (hM7.hKM a w z p R):=by unfold hM7.hKM;infer_instance
def avX.hNA(s:avX)(k:Info)(g:ℕ)(n:fZ4)(v q:ℕ):=
 if s.cut=0 then s.nP2 k n v q else
  decide (nPm.agE s.a s.w s.z s.p s.R s.cut ∧
   nPm.agE (s.a-k.b) (s.w-k.u) (s.z-2) (s.p-k.r) (s.R-4) (s.cut+g-k.u) ∧
   k.u≤ s.cut+g) &&
  n.test (nPm.aXv s.a s.w s.z s.p s.R k.b k.u k.r q s.cut g) s.w v q s.c
def avX.hNy(s:avX)(k:Info)(g:ℕ):=
 let a:=s.a
 let w:=s.w
 let z:=s.z
 let p:=s.p
 let R:=s.R
 decide (hM7.hKM a w z p R∧hM7.hKM (a-k.b) (w-k.u) (z-2) (p-k.r) (R-4)) &&
 s.hNA k g s.c7a 6 6 &&
 (if k.u=7∧k.r=3 then s.hNA k g s.c7a 6 7 else true) &&
 (if k.quick then
  s.hNz k (k.prefix g true false) s.c7a && s.hNz k (k.prefix g true true) s.c7a &&
  s.hNz k (k.prefix g false false) s.hNF && s.hNA k g s.hNF 5 6
  else s.hNz k (Affine.aQ9 k.aQ9) s.c7a)
def Info.hDX(k:Info)(aeN:Bool):Affine.Scheme:=
 ((if k.gap=2 then 20 else 10,4,true),aeN)
def avX.nP3(s:avX)(k:Info):=
 decide (k.u=7∧k.r=3∧9≤k.b∧k.b≤17) &&
 decide (hM7.hKM s.a s.w s.z s.p s.R ∧
  hM7.hKM (s.a-k.b) (s.w-k.u) (s.z-2) (s.p-k.r) (s.R-4)) &&
 s.hNz k (Affine.aQ9 k.aQ9) s.c7a &&
 s.hNz k (k.hDX true) s.hNF &&
 s.hNz k (k.hDX false) s.c7a &&
 s.nP2 k s.c7a 6 6 &&
 s.nP2 k s.c7a 5 7 &&
 s.nP2 k s.hNF 6 7
def avX.aL6(s:avX)(k:Info)(g:ℕ):=
 if k.u=7∧0<s.hNF.origin then s.nP3 k else s.hNy k g
def avX.jYp(s:avX)(k:Info):=
 Affine.jYp k.aQ9 k.b 6 s.a s.w s.l s.d s.alt 0 s.c7a.origin s.c7a.adu
def avX.aE3(s:avX)(k:Info)(g:ℕ):=
 let a:=s.a
 let w:=s.w
 let b:=k.b
 let y:=s.cut
 decide (k.r=2∧s.z=w∧s.p=w∧y≤a-w∧2*y≤w ∧
  y+g-6≤a-b-(w-6)∧2*(y+g-6)≤w-6∧6≤y+g) &&
 s.c7a.test (hNr.mW9.aXv a w b y g) w 6 6 s.c
def avX.ce3(s:avX)(k:Info):=
 decide (hNr.mW8.hKM s.a s.w s.z s.p ∧
  hNr.mW8.hKM (s.a-k.b) (s.w-6) (s.z-1) (s.p-k.r)) &&
 s.c7a.test (hNr.mW8.aXv s.a s.w s.z s.p k.b k.r) s.w 5 9 (2*s.c)
def avX.line(s:avX)(k:Info)(g:ℕ):=
 decide (k.u=6∧k.b≤s.a∧6≤s.w∧g≤6) && s.jYp k &&
  if s.cut=0 then s.ce3 k else s.aE3 k g
def pPa(b u a w:ℕ):=
 let v:=u-2
 let h:=if u=5 then 88758 else rate b u
 h^2*v*((6*u*a+6*w*b)*v+12*u*w*(b-1)-11*u*w*v)
def f0w(b u a w z:ℕ):=
 pPa b u a w≤aaL b u z 0∧pPa b u (b-1) (u-2)≤aaL b u (b-1) (u-2)
instance:Decidable (f0w b u a w z):=by unfold f0w;infer_instance
def f0u(χ b u:ℕ):=if χ=30∧b≤15 then 5 else u
def avX.simple(s:avX)(k:Info)(g:ℕ):=
 decide (aaI k.u≤Affine.fuel (Affine.aQ9 k.aQ9) k.b k.u ∧
  k.b*s.a<2130706433∧s.a≤s.l∧s.l<18000000∧0<s.d∧s.w≤s.a ∧
  s.w-k.u≤s.a-k.b∧k.b≤s.a∧k.u≤s.w∧s.z=s.w∧s.p=s.w ∧
  f0w k.b k.u s.a s.w s.alt) &&
 Affine.f1C k.aQ9 k.b k.u s.alt s.w s.l s.d 0 s.c7a.origin s.c7a.adu &&
 if k.u=5∧0<s.cut then
  decide (s.cut≤ s.a-s.w∧2*s.cut≤ s.w∧s.cut+g-5≤ s.a-k.b-(s.w-5) ∧
   2*(s.cut+g-5)≤ s.w-5∧5≤ s.cut+g) &&
  s.c7a.test (hNr.pyT.aXv s.a s.w k.b s.cut g) s.w
   (f0u k.aQ9 k.b k.u) 5 s.c
 else
  s.c7a.test (f1D s.a s.w k.b k.u 3) s.w (f0u k.aQ9 k.b k.u) 3 s.c &&
  s.c7a.test (f1D s.a s.w k.b k.u 4) s.w (f0u k.aQ9 k.b k.u) 4 s.c &&
  s.c7a.test (f1D s.a s.w k.b k.u 5) s.w (f0u k.aQ9 k.b k.u) 5 s.c &&
  (if k.u=7 then s.c7a.test (f1D s.a s.w k.b k.u 6) s.w (f0u k.aQ9 k.b k.u) 6 s.c else true)
def avX.test(s:avX)(k:Info)(g:ℕ):=
 if k.family=2 then s.aL6 k g else if k.family=1 then s.line k g else s.simple k g
end aaa.bdV
end
end
section
section
/-! Discard the singular contacts and choose a coordinate field and a tile at the regular samples. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open aaf
open Gauge
open abm
open Finset Module
open scoped Classical Pointwise
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B:Submodule E Φ} {f g h:Polynomial Φ}
  {a b c d e i j k l m n p q r s t:ℕ}
  {x y z:Φ}
variable {v:abn Φ} {q₀ q₁ μ η α β γ ω τ κ r₀:ℚ} {δ:Derivation ℤ Φ Φ}
open MvPolynomial abk.Geometry
local notation "Coord" => Fin 4
variable {φ:MvPolynomial Coord E →ₐ[E] Φ} {u:Coord→E}
  {P Q H:MvPolynomial Coord E}
  {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable {w₁ w₂:Coord→ℕ} {w w':ℕ} {B₀:Box Coord}
open abk.Protocol
open aeP aae
variable {ι:Coord} {ν:Coord →₀ ℕ}
variable {d₀:Derivation ℤ E E} {D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable {family:Family} {J:K→ Coord→E} {I₀:Finset K} {ξ:K →+* E}
    {B₁:Box Coord} {u₀:E} {b₀ u₁:ℕ} {r₁:aeQ} {basis:family.Basis}
open aaq
variable {k₀:Type} [Field k₀] [Algebra (Polynomial k₀) E]
  [IsFractionRing (Polynomial k₀) E] [Infinite E] [CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)
open aaa.bdV
def f0y (b u:ℕ):=if u=5 then 88758 else rate b u
theorem f0x {s t:ℕ} (hp:core b u₁) (hv:u₁-2≤b-1) (hx:Tile B₁ (b-1) (u₁-2))
    (hg:pPa b u₁ a w≤aaL b u₁ s t) :
    ticket B₁ 6 b u₁ ((f0y b u₁:ℚ)^2) a w≤agx b u₁ s t:=by
  have h:11*u₁*w*(u₁-2)≤(6*u₁*a+6*w*b)*(u₁-2)+12*u₁*w*(b-1):=by
    refine (Nat.mul_le_mul_left _ hv).trans (le_add_left ?_)
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
  have hx':(pPa b u₁ a w:ℚ)=36*ticket B₁ 6 b u₁ ((f0y b u₁:ℚ)^2) a w:=by
    unfold pPa f0y
    dsimp only
    rw [Nat.cast_mul,Nat.cast_sub h]
    unfold ticket aaa.aeP.charge
    rw [hx.x,hx.y]
    unfold aae.mixed
    push_cast
    ring
  have hy:=aaM (aay hp).2.2.2.2.2.1.le s t
  have hh:(pPa b u₁ a w:ℚ)≤aaL b u₁ s t:=by exact_mod_cast hg
  linarith only [hx',hy,hh]
theorem f0o (h:Full family J H b u₁ I₀) (g:Concrete k₀ family J)
    (hn:aaP b u₁<I₀.card) (hx:aaI u₁≤a4T b u₁)
    (hp:core b u₁) (hR:aeU k₀ H)
    (hu:u₁=5) (hb₀:b=15) (htop:bgm.bgp H≤1)
    (hφ:aab.principal φ H) (hf:Fractions φ.toRingHom) :
    ∃ (B₁:Box Coord) (v₀:K→abn Φ),Tile B₁ ((b-1)) 3 ∧
      aeT B₁ H φ b u₁ 6 (aeZ H J I₀) J v₀ ((f0y b u₁:ℚ)^2) (117765/6):=by
  subst u₁
  have hs:aeZ H J I₀⊆I₀:=filter_subset _ _
  have ht:=(ae0 h g hn hx).2
  have hh:=h.restrict hs (card_pos.mp (by have:=ht.1;omega))
  have he : ∀ z∈aeZ H J I₀,eval (J z) (pderiv 3 H)≠0:=fun z hz => (mem_filter.mp hz).2
  obtain ⟨B,hB⟩:=afH (by decide:0<3) (show 3<(b-1) by omega)
  have hb:b≤28:=by unfold core narrow at hp; omega
  have hN:(b-1)≤54:=by omega
  have hv:3≤(b-1):=by omega
  have hj:=g.jets.sub hh.inside (le_refl 3)
  rw [g.aj4] at hj
  have high:90000000000000000≤(aeZ H J I₀).card:=by
    have hc:=(ae0 h g hn hx).1
    have hi:1000000*(a4T b 5+18)<(aeZ H J I₀).card:=by exact_mod_cast hc
    change 90000000000≤a4T b 5 at hx
    omega
  have hz:=hj.uaE g.properties g.afn high hh.prime hR hh.afN he
    hB.speed (hh.model hB.toRoom).law htop hb hb₀ (by omega) le_rfl hv hN
  have hrate:a4K 25 48≤f0y b 5:=by
    exact le_rfl
  have ad3:((a4K 25 48:ℚ)^2/(6:ℚ)^2)≤(f0y b 5:ℚ)^2/(6:ℚ)^2:=by
    gcongr
  have hT:B.aeS H (aeZ H J I₀) J (fun _ => 1) ((f0y b 5:ℚ)^2/(6:ℚ)^2)
      (117765/(6:ℚ)) :=
    ⟨hh.prime,hB.toStandard,(fun z hz => by rw [afF,aeval_eq_eval];exact hh.afN z hz),
      by simpa using card_pos.mpr hh.nonempty,hz.mono ad3,
      (uaC (hh.model hB.toRoom) htop g hB le_rfl hh.inside hh.afN he).1,
      by have:0<f0y b 5:=by exact (by decide:0<88758)
         positivity,by positivity⟩
  obtain ⟨v,hv⟩:=afa (A₀:=((f0y b 5:ℚ)^2)) (l₀:=6) hφ hf
    (h.model hB.toRoom) (by decide) (by simpa only [Nat.cast_ofNat] using hT) he
  exact ⟨B,v,hB,hv⟩
theorem uaD (h:Full family J H b u₁ I₀) (g:Concrete k₀ family J)
    (hn:aaP b u₁<I₀.card) (hx:aaI u₁≤a4T b u₁)
    (hp:core b u₁) (hR:aeU k₀ H)
    (hu:u₁=7) (hb₀:14≤b) (hb₁:b≤17) (htop:bgm.bgp H≤1)
    (hφ:aab.principal φ H) (hf:Fractions φ.toRingHom) :
    ∃ (B₁:Box Coord) (v₀:K→abn Φ),Tile B₁ ((b-1)) 5 ∧
      aeT B₁ H φ b u₁ 6 (aeZ H J I₀) J v₀ ((f0y b u₁:ℚ)^2) (117765/6):=by
  subst u₁
  have hs:aeZ H J I₀⊆I₀:=filter_subset _ _
  have ht:=(ae0 h g hn hx).2
  have hh:=h.restrict hs (card_pos.mp (by have:=ht.1;omega))
  have he : ∀ z∈aeZ H J I₀,eval (J z) (pderiv 3 H)≠0:=fun z hz => (mem_filter.mp hz).2
  obtain ⟨B,hB⟩:=afH (by decide:0<5) (show 5<(b-1) by omega)
  have hb:b≤28:=by unfold core narrow at hp; omega
  have hN:(b-1)≤54:=by omega
  have hv:5≤(b-1):=by omega
  have hj:=g.jets.sub hh.inside (le_refl 3)
  rw [g.aj4] at hj
  have high:90000000000000000≤(aeZ H J I₀).card:=by
    have hc:=(ae0 h g hn hx).1
    have hi:1000000*(a4T b 7+18)<(aeZ H J I₀).card:=by exact_mod_cast hc
    change 90000000000≤a4T b 7 at hx
    omega
  have hz:=hj.f0A g.properties g.afn high hh.prime hR hh.afN he
    hB.speed (hh.model hB.toRoom).law htop hb le_rfl hv hN
  have hrate:a4K b ((b-1))≤f0y b 7:=by
    interval_cases b <;> decide
  have ad3:((a4K b ((b-1)):ℚ)^2/(6:ℚ)^2)≤(f0y b 7:ℚ)^2/(6:ℚ)^2:=by
    gcongr
  have hT:B.aeS H (aeZ H J I₀) J (fun _ => 1) ((f0y b 7:ℚ)^2/(6:ℚ)^2)
      (117765/(6:ℚ)) :=
    ⟨hh.prime,hB.toStandard,(fun z hz => by rw [afF,aeval_eq_eval];exact hh.afN z hz),
      by simpa using card_pos.mpr hh.nonempty,hz.mono ad3,
      (f0k (hh.model hB.toRoom) htop g hB le_rfl hh.inside hh.afN he).1,
      by have:0<f0y b 7:=by interval_cases b <;> decide
         positivity,by positivity⟩
  obtain ⟨v,hv⟩:=afa (A₀:=((f0y b 7:ℚ)^2)) (l₀:=6) hφ hf
    (h.model hB.toRoom) (by decide) (by simpa only [Nat.cast_ofNat] using hT) he
  exact ⟨B,v,hB,hv⟩
theorem uaF (h:Full family J H b u₁ I₀) (g:Concrete k₀ family J)
    (hn:aaP b u₁<I₀.card) (hx:aaI u₁≤a4T b u₁)
    (hp:core b u₁) (hR:aeU k₀ H)
    (hu:(u₁=5∧b=15)∨(u₁=7∧14≤b∧b≤17)) (htop:bgm.bgp H≤1)
    (hφ:aab.principal φ H) (hf:Fractions φ.toRingHom) :
    ∃ (B₁:Box Coord) (v₀:K→abn Φ),Tile B₁ (b-1) (u₁-2) ∧
      aeT B₁ H φ b u₁ 6 (aeZ H J I₀) J v₀ ((f0y b u₁:ℚ)^2) (117765/6):=by
  rcases hu with ⟨rfl,hb⟩|⟨rfl,hb,hb'⟩
  · exact f0o h g hn hx hp hR rfl hb htop hφ hf
  exact uaD h g hn hx hp hR rfl hb hb' htop hφ hf
end aaa.aap
end
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open aaf
open Gauge
open abm
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:abn Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial abk.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
open abk.Protocol
open aeP aae
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:aeQ}{basis:family.Basis}
open aaq
variable{k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)
variable{χ:ℕ}
open aaa.bdV
def Affine.fZ5(χ b u a l e q t r:ℕ):=
 ∃(k:ℕ) (y:ℚ),q*t<6*radius (f0u χ b u)*(k+1)∧y<r+1 ∧
  (Affine.aai (Affine.aQ9 χ) b u a 0 l e k y∨Affine.aaj (Affine.aQ9 χ) b u a 0 l e k y)
theorem Affine.f0v{u:ℕ}{xs:List Node}(he:0<e)(hq:q≤u)(ht:t≤w)
  (h:Affine.f1C χ b u a w l e 0 i xs=true):
  Affine.fZ5 χ b u a l e q t (bdr (f0u χ b u) q 0 i xs t):=by
 have hd:q*t/(6*radius (f0u χ b u))≤u*w/(6*radius u):=by
  refine le_trans (Nat.div_le_div_right (Nat.mul_le_mul hq ht)) ?_
  unfold f0u radius
  split_ifs<;>omega
 obtain⟨s,z,hs,hz,hh⟩:=Affine.jYo he hd h
 have hr:0<6*radius (f0u χ b u):=by unfold radius;split_ifs<;>decide
 refine⟨s,z,?_,hz,hh⟩
 rw[Nat.mul_comm (6*radius (f0u χ b u))]
 exact(Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_of_le hs)
theorem uaG(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:aaP b u₁<I₀.card)(hgate:aaI u₁≤a4T b u₁)
  (hinc:Affine.budget (Affine.aQ9 χ) b u₁<I₀.card)(hx:aaI u₁≤Affine.fuel (Affine.aQ9 χ) b u₁)
  (hp:core b u₁)(hr:aeU k₀ H)
  {z₀:ℕ}(bmB:f0w b u₁ a w z₀)
  (htop:bgm.bgp H≤1)(hm:f0u χ b u₁=5→pderiv 2 (pderiv 3 H)≠0)
  (hi:(u₁=5∧b=15)∨(u₁=7∧14≤b∧b≤17))
  (hφ:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈aab.afq φ l a w (n+1))
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:aab.width H*n<6*radius (f0u χ b u₁)*(k+1))
  (hslant:∀z∈aeZ H J I₀,afy φ (J z) μ τ (algebraMap E Φ (afd E (ρ z))) h):
  1000000*((Affine.fuel (Affine.aQ9 χ) b u₁:ℚ)+18)<shared l k μ τ (agx b u₁ z₀ 0)
   (agx b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  afh hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=afb hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=uaF hh g hn hgate hp hr hi htop hφ hf
 have hv:Plane.Multiplicity φ δ (radius (f0u χ b u₁)):=by
  unfold radius
  split
  · rename_i heq
    exact Plane.bmA hφ hf hsep hd htop (hm heq)
  · exact Plane.single φ δ
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
 rw[←hh.degree] at hsmall
 have hguard:=Plane.ae8 hφ hf hsep hd hb hsmall hv hu h₀ hroof
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=aay hp
 let ζ:K →+* E:=(afd E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.ae1 hf hd ζ.injective hz
  (fun z he=>g.jets.aeW z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk hτ hguard
  hslant
 have hA:=f0x hp (by omega) hB bmB.1
 have hC:=f0x hp (by omega) hB bmB.2
 refine lt_of_lt_of_le (Affine.ae0 hh g hinc hx).1 (hsum.trans ?_)
 have hτ₀:=lt_of_le_of_lt (Nat.cast_nonneg k) hk
 have hτ₁:=sub_pos.mpr hk
 unfold shared
 gcongr
theorem uaH(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:aaP b u₁<I₀.card)(hgate:aaI u₁≤a4T b u₁)
  (hinc:Affine.budget (Affine.aQ9 χ) b u₁<I₀.card)(hx:aaI u₁≤Affine.fuel (Affine.aQ9 χ) b u₁)
  (hp:core b u₁)(hr:aeU k₀ H)
  {z₀:ℕ}(bmB:f0w b u₁ a w z₀)
  (htop:bgm.bgp H≤1)(hm:f0u χ b u₁=5→pderiv 2 (pderiv 3 H)≠0)
  (hi:(u₁=5∧b=15)∨(u₁=7∧14≤b∧b≤17))
  (hφ:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈aab.afq φ l a w (n+1))
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:aab.width H*n<6*radius (f0u χ b u₁)*(k+1))
  (hslant:∀z∈aeZ H J I₀,afy φ (J z) μ τ (algebraMap E Φ (afd E (ρ z))) h):
  1000000*((Affine.fuel (Affine.aQ9 χ) b u₁:ℚ)+18)<aa6 l k μ τ (agx b u₁ z₀ 0)
   (agx b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  afh hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=afb hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=uaF hh g hn hgate hp hr hi htop hφ hf
 have hv:Plane.Multiplicity φ δ (radius (f0u χ b u₁)):=by
  unfold radius
  split
  · rename_i heq
    exact Plane.bmA hφ hf hsep hd htop (hm heq)
  · exact Plane.single φ δ
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
 rw[←hh.degree] at hsmall
 have hguard:=Plane.ae8 hφ hf hsep hd hb hsmall hv hu h₀ hroof
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=aay hp
 let ζ:K →+* E:=(afd E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.ae3 hf hd ζ.injective hz
  (fun z he=>g.jets.aeW z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk₀ hk hτ hguard
  hslant
 have hA:=f0x hp (by omega) hB bmB.1
 have hC:=f0x hp (by omega) hB bmB.2
 refine lt_of_lt_of_le (Affine.ae0 hh g hinc hx).1 (hsum.trans ?_)
 have hτ₀:=lt_of_le_of_lt (Nat.cast_nonneg k) hk
 have hτ₁:=sub_pos.mpr hk
 have hW:=aa8 μ hτ₀ (by exact_mod_cast hk₀:(0:ℚ)<k)
 unfold aa6
 gcongr
theorem pyX(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:aaP b u₁<I₀.card)(hgate:aaI u₁≤a4T b u₁)
  (hinc:Affine.budget (Affine.aQ9 χ) b u₁<I₀.card)(hp:core b u₁)(hr:aeU k₀ H)
  {z₀:ℕ}(bmB:f0w b u₁ a w z₀)
  (htop:bgm.bgp H≤1)(hm:f0u χ b u₁=5→pderiv 2 (pderiv 3 H)≠0)
  (hi:(u₁=5∧b=15)∨(u₁=7∧14≤b∧b≤17))
  (hφ:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈aab.afq φ l a w (n+1))
  (page:Affine.Basics (Affine.aQ9 χ) b u₁ a w l e)
  (hs:Affine.fZ5 χ b u₁ z₀ l e (aab.width H) n r)
  (hd:d≤890)(he:e≤m)
  (ht:∀z∈aeZ H J I₀,∀i j:ℕ,47205*j+d*i≤r→aaN u₁*j≤m →
   h∈aeV.afM φ (J z) (algebraMap E Φ (afd E (ρ z))) i (j+1)):
  False:=by
 obtain⟨k,y,hu,hy,ho|ho⟩:=hs
 · obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,ad3⟩:=ho.slope page.positive
   refine(ad3.abe hp page.bound hμ hk).not_gt
    (uaG hh g hn hgate hinc page.floor hp hr bmB htop hm hi hφ hf ρ h₀ hroof page.small page.bound
     hμ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:aaN u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.afx h₁ (by exact_mod_cast hκ:(47205:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
 · obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,ad3⟩:=ho.slope page.positive
   have hk₀:0<k:=by exact_mod_cast ho.step
   refine(ad3.abe hp page.bound hμ hk₀ hk).not_gt
    (uaH hh g hn hgate hinc page.floor hp hr bmB htop hm hi hφ hf ρ h₀ hroof page.small page.bound
     hμ hk₀ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:aaN u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.afx h₁ (by exact_mod_cast hκ:(47205:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
end aaa.aap
end
end
section
set_option backward.isDefEq.respectTransparency false
namespace aaa.bdV
open adH aap
variable{a b w z p r u i j t l y g d c q v χ L h M:ℕ}
variable{k:Info}{s:avX}{x:aj0}
def Info.common(k:Info)(M:ℕ):=
 if 23≤M then (if k.gap=1 then 2*bdX.bd0 M*178276-131961 else 0)
 else if k.gap=1 then M*178276 else 0
def Info.double(k:Info)(g M:ℕ):=
 if k.u=6∧k.gap=2∧k.b=12∧k.r=2∧g≤3∧M=9 then 1604804 else
 if k.u=6∧k.gap=2∧k.b=13∧k.r=2∧g≤3∧M=10 then 1757732 else
 if k.u=6∧k.gap=2∧k.b=16∧k.r=3∧g=4∧M=12 then 2155586 else
 if k.u=6∧k.b≤7∧M=7 then 1322380 else
 if k.u=6∧k.b≤7∧M=8 then 1500656 else
 if k.u=7∧k.b≤13∧M=10 then 1754500 else
 if k.u=6∧k.b=11∧k.r=2∧g≤3∧M=8 then 1493400 else
 if k.u=6∧k.b≤9∧M=7 then 1286276 else
 if k.u=6∧k.b≤11∧k.r=3∧M=8 then 1492000 else
 if k.u=6∧k.b≤10∧M=8 then 1446832 else 0
def Info.linear(k:Info)(M:ℕ):=
 if k.b≤16 then (if M=7 then 1310710 else if M=8 then 1441781 else if M=9 then 1572852 else 0) else 0
def Info.bd5(k:Info)(g M:ℕ):=
 if k.bd1=1 then (if k.b=7∧g=3∧M=5 then 1051936 else if M=8 then 1576420 else if M=10 then 1842120 else 0) else
 if k.bd1=2 then (if M=7 then 1441781 else if M=9 then 1703923 else if M=10 then 1756474 else 0) else 0
def Info.slope(k:Info)(g M:ℕ):=
 if 7≤k.b∧k.b≤14∧4≤g∧k.b-3=M then 262144+(k.b-1)*131632 else 0
def Info.depth(k:Info)(g M:ℕ):=
 if k.family=1∧k.bd1=2∧M=10 then 6 else if k.family=1∧k.bd1=1∧M=10 then 8 else if k.family=1∧k.bd1=1∧M=8 then 4 else if M=22 then 22 else if M=21 then 12 else if M=19 then 22 else if M=17 then 22 else if M=16 then 22 else if M=15 then 22 else if M=18 then 22 else
 if k.family=2∧k.u=6∧k.gap=2∧k.b=12∧k.r=2∧g≤3∧M=9 then 12 else
 if k.family=2∧k.u=6∧k.gap=2∧k.b=13∧k.r=2∧g≤3∧M=10 then 13 else
 if k.family=2∧k.u=6∧k.gap=2∧k.b=16∧k.r=3∧g=4∧M=12 then 15 else 0
def Info.crest(k:Info)(g M:ℕ):=
 if k.family=0∧3≤k.bd1∧2*k.bd1<k.b+g+M then 262144+k.bd1*131071 else 0
def Info.bdZ(k:Info)(g:ℕ):bdW:=
 ⟨fun M=>if 23≤M then k.common M else
   if M=22 then (if k.family=1∧k.bd1=2∧(k.b+g≤16∨k.b≤12) then 1830350 else 0) else
   if M=21 then (if k.family=1∧k.bd1=1 then 3418540 else 0) else
   if M=20 then (if k.family=1∧k.bd1=2 then 3014633 else 0) else
   if M=19 then (if k.family=2∧k.u=6∧k.r=3∧k.b≤13 then 2914542 else 0) else
   if M=17 then (if k.family=1∧k.bd1=1∧k.b≤13 then 1885534 else 0) else
   if M=16 then (if k.family=1∧k.bd1=2∧k.b≤13∧k.r=3 then 1804140 else 0) else
   if M=15 then (if k.family=1∧k.bd1=2∧k.b≤13∧(k.b+g≤16∨k.b≤12) then 1803311 else 0) else
   if M=18 then (if k.family=2∧k.u=6∧k.b=11∧k.r=2∧k.gap=2∧g≤3 then 1585300 else 0) else max (k.common M) (if k.family=2 then max (k.double g M) (if k.u=6 then k.slope g M else 0) else if k.family=1 then
   max (k.linear M) (max (k.bd5 g M) (k.slope g M)) else k.crest g M),k.depth g⟩
def avX.tip(s:avX)(k:Info):=if s.z=s.w then k.u else 1
def avX.edge(s:avX)(k:Info):=if s.z=s.w then k.u else k.r
def avX.check(s:avX)(k:Info)(g:ℕ)(x:aj0):=
 s.test k g && decide (s.cut≤x.trim∧(s.z=s.w→s.p=s.w)) &&
  (if k.family=2 then x.aL6 (k.bdZ g) k.b k.u g s.a s.w s.z s.p s.R k.r s.l s.d s.c
   else x.basic (k.bdZ g) k.b k.u g s.a s.w s.z s.p (s.tip k) (s.edge k) s.l s.d s.c)
def anK(k:Info)(g i j:ℕ):Prop:=
 ∀L,i≤L→ L<j→ ∃s:avX,∃x:aj0,x.lower≤L∧L≤x.upper∧s.check k g x=true
def scan(k:Info)(g i j:ℕ):List (avX×aj0)→Bool
 | []=>decide (j≤ i)
 | (s,x)::adu=>
  decide (x.lower≤ i) && s.check k g x && scan k g (x.upper+1) j adu
theorem bd4{xs:List (avX×aj0)}(hx:scan k g i j xs=true):
  anK k g i j:=by
 intro L hl hr
 induction xs generalizing i with
 | nil=>
  simp only[scan,decide_eq_true_eq] at hx
  omega
 | cons x xs ih=>
  obtain⟨s,x⟩:=x
  rw[scan,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hx
  by_cases hu:L≤x.upper
  · exact⟨s,x,hx.1.1.trans hl,hu,hx.1.2⟩
  exact ih hx.2 (by omega)
theorem anK.join(ha:anK k g i j)(hb:anK k g j l):anK k g i l:=by
 intro L hl hr
 by_cases hx:L<j
 · exact ha L hl hx
 exact hb L (by omega) hr
theorem avX.aFk(hc:s.check k g x=true):
  s.test k g=true∧s.cut≤x.trim∧(s.z=s.w→s.p=s.w) ∧
  (if k.family=2 then x.aL6 (k.bdZ g) k.b k.u g s.a s.w s.z s.p s.R k.r s.l s.d s.c
   else x.basic (k.bdZ g) k.b k.u g s.a s.w s.z s.p (s.tip k) (s.edge k) s.l s.d s.c)=true:=by
 rw[check,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hc
 exact⟨hc.1.1,hc.1.2.1,hc.1.2.2,hc.2⟩
end aaa.bdV
end
section
set_option backward.isDefEq.respectTransparency false
namespace aaa.bdV
open adH aap
variable{a b w z p r u i j t l y g d c q v χ L h M:ℕ}
variable{k:Info}{s:avX}{x:aj0}
def avX.f0i(s:avX)(k:Info):=
 decide (aaI k.u≤Affine.fuel (Affine.aQ9 k.aQ9) k.b k.u ∧
  k.b*s.a<2130706433∧s.a≤s.l∧s.l<18000000∧0<s.d∧s.w≤s.a ∧
  s.w-k.u≤s.a-k.b∧k.b≤s.a∧k.u≤s.w∧s.z=s.w∧s.p=s.w ∧
  f0w k.b k.u s.a s.w s.alt) &&
 Affine.f1C k.aQ9 k.b k.u s.alt s.w s.l s.d 0 s.c7a.origin s.c7a.adu &&
 s.c7a.test (f1D s.a s.w k.b k.u 7) s.w (f0u k.aQ9 k.b k.u) 7 s.c
def avX.f1F(s:avX)(k:Info)(g:ℕ)(x:aj0):=
 x.basic (k.bdZ g) k.b k.u g s.a s.w s.z s.p (s.tip k) (s.edge k) s.l s.d s.c
def avX.fZ7(s:avX)(k:Info)(g:ℕ)(x:aj0):=
 s.f0i k && s.f1F k g x
def fZ1(k:Info)(g i j:ℕ):Prop:=
 ∀L,i≤L→ L<j→ ∃s:avX,∃x:aj0,x.lower≤L∧L≤x.upper∧s.fZ7 k g x=true
def f1E(s:avX)(k:Info)(g i j:ℕ):List aj0→Bool
 | []=>decide (j≤ i)
 | x::adu=>
  decide (x.lower≤ i) && s.f1F k g x && f1E s k g (x.upper+1) j adu
theorem f0K{xs:List aj0}(hs:s.f0i k=true)(hx:f1E s k g i j xs=true):
  fZ1 k g i j:=by
 intro L hl hr
 induction xs generalizing i with
 | nil=>
  simp only[f1E,decide_eq_true_eq] at hx
  omega
 | cons x xs ih=>
  rw[f1E,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hx
  by_cases hu:L≤x.upper
  · exact⟨s,x,hx.1.1.trans hl,hu,by rw[avX.fZ7,Bool.and_eq_true];exact⟨hs,hx.1.2⟩⟩
  exact ih hx.2 (by omega)
theorem fZ1.join(ha:fZ1 k g i j)(hb:fZ1 k g j l):fZ1 k g i l:=by
 intro L hl hr
 by_cases hx:L<j
 · exact ha L hl hx
 exact hb L (by omega) hr
end aaa.bdV
end
end

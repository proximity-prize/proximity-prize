import ProximityPrize.SubmissionLower.LinearCrop
import ProximityPrize.SubmissionLower.MidRoles18
import ProximityPrize.SubmissionLower.JetFacet
import ProximityPrize.SubmissionLower.Grid01
import ProximityPrize.SubmissionLower.EntryPocket
import ProximityPrize.SubmissionLower.LegacyPart122
import ProximityPrize.SubmissionLower.SiftJet18
import ProximityPrize.SubmissionLower.WideRows
import ProximityPrize.SubmissionLower.LegacyPart146
import ProximityPrize.SubmissionLower.AffineLinear
import ProximityPrize.SubmissionLower.BrShift18
set_option autoImplicit false
section
set_option autoImplicit false
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.MidPlane18
open Deck Gauge Pool Finset Module
open scoped Classical Pointwise
open MvPolynomial Koala73.Geometry Koala73.Protocol Layers Census Plane
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ][CharP E 2130706433]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H:MvPolynomial Coord E}
 {b:ℕ}{d:Derivation ℤ E E}
theorem pair6(hc:H.degreeOf 3=2)(hw:WeightCap Fin.val 6 H):
  DoubleCut.topPair H=2∨DoubleCut.topPair H=3:=by
 have hl:H.degreeOf 3≤DoubleCut.topPair H:=by
  refine degreeOf_le_iff.mpr fun x hx=> ?_
  have ht:Finsupp.weight DoubleCut.tag x≤DoubleCut.topPair H:=
   Finset.le_sup (f:=Finsupp.weight DoubleCut.tag) hx
  rw[DoubleCut.tag_eq] at ht
  omega
 have hr:DoubleCut.topPair H≤3:=by
  refine Finset.sup_le fun x hx=> ?_
  have ht:Contact.ord x≤6:=hw x hx
  rw[Contact.ord_eq] at ht
  rw[DoubleCut.tag_eq]
  omega
 omega
theorem disc_degree(hh:DoubleCut.topPair H=2):
  (middle H^2-pderiv 3 (pderiv 3 H)*rootPart H).degreeOf 2≤2:=by
 have hw:WeightCap DoubleCut.tag 2 H:=Finset.sup_le_iff.mp hh.le
 obtain⟨ha,hb,hc⟩:=quad_ranges hw (by decide)
 have he:WeightCap DoubleCut.tag 2 (middle H^2-pderiv 3 (pderiv 3 H)*rootPart H):=by
  rw[sq]
  exact(hb.mul hb).sub (ha.mul hc)
 apply degreeOf_le_iff.mpr
 intro ν hν
 have hh:=he ν hν
 rw[DoubleCut.tag_eq] at hh
 omega
def Admissible6(b s t:ℕ):Prop:=
 (s=3*b-5∧t=2)∨(s=2*b-5∧t=3)∨(s=3*b-10∧t=3)
def Directed(φ:MvPolynomial Coord E →ₐ[E] Φ)(d:Derivation ℤ E E)
  (H:MvPolynomial Coord E)(ok:ℕ→ℕ→ Prop):Prop:=
 ∃δ:Derivation ℤ Φ Φ,Follows φ H d δ ∧
  (Plane.Multiplicity φ δ 2 ∨
   (Plane.Multiplicity φ δ 1∧ ∃R V s t,Quick d H R V s t∧ok s t))
theorem choice6(hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (hc:H.degreeOf 3=2)(hn:pderiv 3 (pderiv 3 H)≠0)
  (hl:12≤b)(hu:b≤39)(hb:H.totalDegree≤b)
  (hw:WeightCap Fin.val 6 H):
  Directed φ d H (Admissible6 b):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 obtain⟨δ,hd⟩:=has_shift hφ hf d
 by_cases hm:Plane.Multiplicity φ δ 2
 · exact⟨δ,hd,.inl hm⟩
 refine⟨δ,hd,.inr ⟨Plane.single φ δ,?_⟩⟩
 have h₁:pderiv 3 H≠0:=fun he=>hn (by rw[he,map_zero])
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out h₁ (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨z,hz,ht,hs⟩:∃z,δ z=0∧Transcendental (base φ 2) z ∧
   Plane.axis φ 2∈IntermediateField.adjoin (base φ 2) {z}:=by
  by_contra! h
  exact hm (Plane.double h)
 obtain⟨D₀,hflow,hhz⟩:=Plane.has_flow hd hsep
 rcases pair6 hc hw with hp|hp
 · obtain⟨R,V,s,t,hq,hst⟩:=hflow.quick hφ hf hsep hc hn
    (hhz _ hz) ht hs hw hb (by omega) hu (disc_degree hp)
   exact⟨R,V,s,t,hq,hst.imp_right Or.inl⟩
 obtain⟨R,V,hq⟩:=hflow.cubic hφ hf hsep hc hn
  (hhz _ hz) ht hs hw hb (by omega) hu hl hp
 exact⟨R,V,_,_,hq,.inr (.inr ⟨rfl,rfl⟩)⟩
theorem choice7(hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (hc:H.degreeOf 3=2)(hn:pderiv 3 (pderiv 3 H)≠0)
  (hl:8≤b)(hu:b≤39)(hb:H.totalDegree≤b)
  (hw:WeightCap Fin.val 7 H)(hW:Banner.width H=7):
  Directed φ d H (fun s t=>s=3*b-5∧t=4):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 obtain⟨δ,hd⟩:=has_shift hφ hf d
 by_cases hm:Plane.Multiplicity φ δ 2
 · exact⟨δ,hd,.inl hm⟩
 refine⟨δ,hd,.inr ⟨Plane.single φ δ,?_⟩⟩
 have h₁:pderiv 3 H≠0:=fun he=>hn (by rw[he,map_zero])
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out h₁ (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨z,hz,ht,hs⟩:∃z,δ z=0∧Transcendental (base φ 2) z ∧
   Plane.axis φ 2∈IntermediateField.adjoin (base φ 2) {z}:=by
  by_contra! h
  exact hm (Plane.double h)
 obtain⟨D₀,hflow,hhz⟩:=Plane.has_flow hd hsep
 obtain⟨R,V,hq⟩:=hflow.rapid7 hφ hf hsep hc hn
  (hhz _ hz) ht hs hw hb hW hl hu
 exact⟨R,V,_,_,hq,rfl,rfl⟩
end Aster71.Swell.MidPlane18
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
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
variable{p e₀ m₀ c₀:ℕ}
theorem nby8(h:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (hs:0<t)(hs':t<s)
  (he:∀z∈I₀,eval (J z) (pderiv 3 H)≠0)
  (ht₀:1<I₀.card)(ht:2379734000000*(2*(u₁-3)+1)^2*b<I₀.card)
  (hR:ShortEq k₀ H)(hmax:b≤42)(hw:2*(u₁-3)+1≤7*t)
  (run:Runs18 H g.d J I₀ s t)(ticket:Ticket18 b s t p e₀ m₀ c₀):
  ∃(B:Box Coord) (ξ:K→ Scale Φ),Tile B s t ∧
   Setting B H φ b u₁ 6 I₀ J ξ ((p:ℚ)^2) (118023/6):=by
 obtain⟨B,hB⟩:=tile hs hs'
 have hj:=g.jets_at h.inside
 have hm:=h.model hB.toRoom
 have hv:=run.rate hj g.properties g.rates ht₀ ht h.prime hR h.vanishes he
  hB.speed hs'.le hm.law hmax hw ticket
 have h₁:∀z∈I₀,H∈thick (J z) 1:=fun z hz=>by
  rw[thick_one,aeval_eq_eval];exact h.vanishes z hz
 have h₂:0<∑_z∈I₀,(1:ℕ):=by simpa using card_pos.mpr h.nonempty
 obtain⟨M,hq,hm',h1,h2,_⟩:=run
 have hc':=M.onCurve hq (by rw[hm'];exact hj.init) hj.constant hj.unit hj.char hj.fresh
  hj.inside hj.inj hB.speed.pos (by rw[hB.speed.first];exact h1)
   (by rw[hB.speed.second];exact h2) hB.speed.horizontal hB.speed.vertical
 have hb:=g.rates.bounds
 have hc:RateCap (B.chart E) (Ideal.span {H}) I₀ J (fun _=>1) 1 ((g.rate.c:ℚ)/6):=by
  refine hc'.mid_all g.rates (by omega) (by omega) ?_
  simpa only[Motion.flow,hm',eval_X] using hj.values
 have hn:g.rate.c≤118023:=by omega
 have hT:B.Scene H I₀ J (fun _=>1) ((p:ℚ)^2/(6:ℚ)^2) (118023/(6:ℚ)):=
  ⟨h.prime,hB.toStandard,h₁,h₂,hv,hc.mono (by gcongr;exact_mod_cast hn),by positivity,by positivity⟩
 obtain⟨v,hv⟩:=has_setting (A₀:=((p:ℚ)^2)) (l₀:=6) hφ hf hm
  (by decide) (by simpa only[Nat.cast_ofNat] using hT) he
 exact⟨B,v,hB,hv⟩
end Aster71.Swell
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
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
open Plane
structure Lane18 where
 q:ℕ
 s:ℕ
 t:ℕ
 mult:ℕ
 hazard:ℕ
 price:ℕ
deriving DecidableEq
namespace Lane18
structure Allowed(b u:ℕ) (row:Lane18):Prop where
 positive:0<row.t
 spacing:row.t<row.s
 maximum:b≤42
 speed:2*(u-3)+1≤7*row.t
 ticket:∃e m c,Ticket18 b row.s row.t row.price e m c
def Fitted(φ:MvPolynomial Coord E →ₐ[E] Φ)(H:MvPolynomial Coord E)
  (d:Derivation ℤ E E)(J:K→ Coord→E)(I₀:Finset K)(row:Lane18):Prop:=
 (∃δ:Derivation ℤ Φ Φ,Follows φ H d δ∧Plane.Multiplicity φ δ row.mult) ∧
 Banner.width H≤row.q ∧
 ((row.hazard=1∧pderiv 3 (pderiv 3 H)=0)∨row.hazard=2) ∧
 Runs18 H d J I₀ row.s row.t
theorem Fitted.setup{row:Lane18}
  (h:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (he:∀z∈I₀,eval (J z) (pderiv 3 H)≠0)
  (ht₀:1<I₀.card)(ht:2379734000000*(2*(u₁-3)+1)^2*b<I₀.card)
  (hR:ShortEq k₀ H)(fit:Fitted φ H g.d J I₀ row)(ok:Allowed b u₁ row):
  ∃(B:Box Coord) (ξ:K→ Scale Φ),Tile B row.s row.t ∧
   Setting B H φ b u₁ 6 I₀ J ξ ((row.price:ℚ)^2) (118023/6):=by
 obtain⟨e,m,c,hc⟩:=ok.ticket
 exact nby8 h g hφ hf ok.positive ok.spacing he ht₀ ht hR ok.maximum ok.speed fit.2.2.2 hc
theorem degree_two(hw:WeightCap Fin.val u₁ H)(hu:u₁≤7)
  (h₂:pderiv 3 (pderiv 3 H)≠0):H.degreeOf 3=2:=by
 have ha:=degreeOf_pderiv_le_sub_one 3 H
 have hb:=Plane.degree_if_partial h₂
 have hc:H.degreeOf 3≤2:=by
  refine degreeOf_le_iff.mpr fun x hx=> ?_
  have ho:Contact.ord x≤u₁:=hw x hx
  rw[Contact.ord_eq] at ho
  omega
 omega
end Lane18
end Aster71.Swell
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
noncomputable section
namespace Aster71.Swell.Lane18
set_option backward.isDefEq.respectTransparency false
open Deck Gauge Koala73.Geometry
variable{row:Lane18}{a b u w i j m n t l e p k y:ℕ}{μ τ:ℚ}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
def pairPrice(row:Lane18)(b u a w:ℕ):ℚ:=
 (row.price:ℚ)^2*Census.mixed row.s row.t b u a w
theorem ticket_pair(row:Lane18){B:Box (Fin 4)}
  (hB:Tile B row.s row.t)(b u a w:ℕ):
  ticket B 6 b u ((row.price:ℚ)^2) a w=pairPrice row b u a w:=by
 unfold ticket Aster71.Layers.charge pairPrice
 rw[hB.x,hB.y]
 unfold Census.mixed
 push_cast
 ring
def gross(row:Lane18)(b u a w:ℕ):ℕ:=
 row.price^2*row.t*((6*u*a+6*w*b)*row.t+12*u*w*row.s-11*u*w*row.t)
def bill(row:Lane18)(b u a w:ℕ):ℕ:=
 (gross row b u a w+35999999)/36000000
def both(row:Lane18)(b u a w l:ℕ):ℕ:=2*l*bill row b u a w
def drift(row:Lane18)(b u l:ℕ):ℕ:=l*bill row b u (b-1) (u-2)
private theorem gross_eq(ok:Allowed b u row)(a w:ℕ):
  (gross row b u a w:ℚ)=36*pairPrice row b u a w:=by
 have he:11*u*w*row.t≤(6*u*a+6*w*b)*row.t+12*u*w*row.s:=by
  refine(Nat.mul_le_mul_left _ ok.spacing.le).trans (le_add_left ?_)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
 unfold gross pairPrice
 rw[Nat.cast_mul,Nat.cast_sub he]
 unfold Census.mixed
 push_cast
 ring
private theorem pairPrice_le(ok:Allowed b u row)(a w:ℕ):
  pairPrice row b u a w≤1000000*(bill row b u a w:ℚ):=by
 have he:=gross_eq ok a w
 have hh:(gross row b u a w:ℚ)≤36000000*(bill row b u a w:ℚ):=by
  exact_mod_cast (show gross row b u a w≤36000000*bill row b u a w by unfold bill;omega)
 linarith only[he,hh]
def cutTest(p m n t x y z r:ℕ):Bool:=
 decide (1107*(m+n*x)*(y*z)+t*(x*r)<p*(x*r)*(y*z))
def nodeTest(row:Lane18)(b u a w l e p k y:ℕ):Bool:=
 let m:=both row b u a w l
 let n:=drift row b u l
 decide (0<k∧1107*k<y∧y≤1107*l) &&
  cutTest p (1107*(m+n)) n (39*1107*m*47215) y (y-1107*k) (38*y+40*1107*k) y &&
  cutTest p (1107*(m+n)) n (39*1107*(m*row.hazard)*y) y (y-1107*k) ((38*y+40*1107*k)*e) y
private theorem cut_sound{r:ℕ}(hi:0< i)(hj:0<j)(hk:0<k)(hr:0<r)
  (h:cutTest p m n t i j k r=true):Cut p m n t i j k ((r:ℚ)/1107):=by
 simp only[cutTest,decide_eq_true_eq] at h
 have he:1107*((m:ℚ)+n*i)*(j*k)+(t:ℚ)*(i*r)<(p:ℚ)*(i*r)*(j*k):=by exact_mod_cast h
 have h₁:(0:ℚ)< i:=by exact_mod_cast hi
 have h₂:(0:ℚ)<j:=by exact_mod_cast hj
 have h₃:(0:ℚ)<k:=by exact_mod_cast hk
 have h₄:(0:ℚ)<r:=by exact_mod_cast hr
 unfold Cut
 field_simp
 linarith only[he]
private def Slash(p m n k:ℕ)(μ τ:ℚ):Prop:=
 ((m:ℚ)+n)/(τ*τ)+n/τ+m/(μ*Gauge.auctionWidth μ τ k*(τ-k))<p
/-- The two integer cuts give the two branches of the maximum defining κ. -/
private theorem slash(hk:0<k)(ha:1107*k<y)(he:0<e)
  (hc:cutTest p (1107*(m+n)) n (39*1107*m*47215) y (y-1107*k) (38*y+40*1107*k) y=true)
  (hd:cutTest p (1107*(m+n)) n (39*1107*(m*t)*y) y (y-1107*k)
   ((38*y+40*1107*k)*e) y=true):
  Slash p m n k (1107/max 47215 ((t:ℚ)*y/e)) (y/1107):=by
 have hy:=(Nat.zero_le _).trans_lt ha
 have h₀:=cut_sound hy (Nat.sub_pos_of_lt ha)
  (show 0<38*y+40*1107*k by positivity) hy hc
 have h₁:=cut_sound hy (Nat.sub_pos_of_lt ha)
  (show 0<(38*y+40*1107*k)*e by positivity) hy hd
 unfold Cut at h₀ h₁
 rw[Nat.cast_sub ha.le] at h₀ h₁
 push_cast at h₀ h₁
 have hpay:(1107:ℚ)*(m+n)/(y*(y/1107))=((m:ℚ)+n)/((y/1107)*(y/1107)):=by ring
 rw[hpay] at h₀ h₁
 have hk':(0:ℚ)<k:=by exact_mod_cast hk
 have hp:(1107:ℚ)*k<y:=by exact_mod_cast ha
 have hf:=sub_pos.mpr hp
 have he':(0:ℚ)<e:=by exact_mod_cast he
 have hy':(0:ℚ)<y:=by exact_mod_cast hy
 have hsmall:(1107:ℚ)/max 47215 ((t:ℚ)*y/e)≤1/40:=by
  have hm:(47215:ℚ)≤ max 47215 ((t:ℚ)*y/e):=le_max_left ..
  rw[div_le_iff₀ (lt_of_lt_of_le (by norm_num) hm)]
  linarith only[hm]
 have hR:(y:ℚ)/1107-k=(y-1107*k)/1107:=by ring
 unfold Slash
 rw[Gauge.auctionWidth,ite_eq_left hsmall,Gauge.discreteWidth,hR,max_def]
 split
 · rename_i h
   have hq:0<(t:ℚ)*y/e:=lt_of_lt_of_le (by norm_num) h
   have hq':(t:ℚ)≠0:=by
    intro h'
    rw[h',zero_mul,zero_div] at hq
    exact hq.false
   refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) h₁
   field_simp
  <;>ring
 · refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) h₀
   field_simp
  <;>ring
private theorem toll(ok:Allowed b u row)(hl:l<4000000)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)
  (hh:Slash p (both row b u a w l) (drift row b u l) k μ τ):
  Deck.auctionCost l k μ τ (pairPrice row b u a w) (pairPrice row b u (b-1) (u-2)) ≤
   1000000*((p:ℚ)+4):=by
 let x:ℚ:= ⌈τ⌉₊
 let D:=μ*Gauge.auctionWidth μ τ k*(τ-k)
 have hτ:=(Nat.cast_nonneg _).trans_lt hk
 have hx:0≤x:=by unfold x;positivity
 have hD:0<D:=mul_pos (mul_pos hμ
  (Gauge.auctionWidth_pos μ hτ (by exact_mod_cast hk₀:(0:ℚ)<k))) (sub_pos.mpr hk)
 have h₀:2*(l:ℚ)*pairPrice row b u a w≤1000000*(both row b u a w l:ℚ):=by
  unfold both
  push_cast
  linarith only[mul_le_mul_of_nonneg_left (pairPrice_le ok a w)
   (show(0:ℚ)≤2*l by positivity)]
 have h₁:x*l*pairPrice row b u (b-1) (u-2)≤1000000*x*(drift row b u l:ℚ):=by
  unfold drift
  push_cast
  linarith only[mul_le_mul_of_nonneg_left (pairPrice_le ok (b-1) (u-2))
   (show(0:ℚ)≤x*l by positivity)]
 have h₂:(l:ℚ)≤4000000:=by exact_mod_cast hl.le
 have hx':x≤τ+1:=(Nat.ceil_lt_add_one hτ.le).le
 have hm:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx'
  (by norm_num:(0:ℚ)≤1000000)) (Nat.cast_nonneg (drift row b u l))
 have h₃:=add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
  (div_le_div_of_nonneg_right (add_le_add h₀ (h₁.trans hm)) (mul_nonneg hτ.le hτ.le))
 refine h₃.trans ?_
 have he:(1000000*(both row b u a w l:ℚ)+1000000*(τ+1)*(drift row b u l:ℚ))/(τ*τ) =
   1000000*(((both row b u a w l:ℚ)+drift row b u l)/(τ*τ)+(drift row b u l:ℚ)/τ):=by
  field_simp
 <;>ring
 rw[he,mul_div_assoc]
 change ((both row b u a w l:ℚ)+drift row b u l)/(τ*τ)+(drift row b u l:ℚ)/τ+
  (both row b u a w l:ℚ)/D<_ at hh
 linarith only[hh]
theorem node_sound(h:nodeTest row b u a w l e p k y=true)
  (he:0<e)(hl:l<4000000)(ok:Allowed b u row):
  ∃μ τ κ:ℚ,0<μ∧0<k∧(k:ℚ)<τ∧τ≤l∧47215≤κ∧κ*μ=1107 ∧
   κ*(μ*τ)≤y∧row.hazard*(μ*τ)≤e ∧
   Deck.auctionCost l k μ τ (pairPrice row b u a w) (pairPrice row b u (b-1) (u-2)) ≤
    1000000*((p:ℚ)+4):=by
 simp only[nodeTest,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨hk,ha,hb⟩,h₀⟩,h₁⟩:=h
 let κ:ℚ:=max 47215 ((row.hazard:ℚ)*y/e)
 have hκ:47215≤κ:=le_max_left ..
 have hκ':0<κ:=lt_of_lt_of_le (by norm_num) hκ
 have hμ:0<1107/κ:=by positivity
 have hτ:(k:ℚ)<y/1107:=by
  have ha':(1107:ℚ)*k<y:=by exact_mod_cast ha
  linarith only[ha']
 refine⟨1107/κ,y/1107,κ,hμ,hk,hτ,?_,hκ,?_,?_,?_,toll ok hl hμ hk hτ
  (slash hk ha he h₀ h₁)⟩
 · have hb':(y:ℚ)≤1107*l:=by exact_mod_cast hb
   linarith only[hb']
 · field_simp
 · exact le_of_eq (by field_simp)
 have he':(0:ℚ)<e:=by exact_mod_cast he
 have hz:(row.hazard:ℚ)*y≤κ*e:=(div_le_iff₀ he').mp (le_max_right ..)
 field_simp
 linarith only[hz]
end Aster71.Swell.Lane18
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace Aster71.Swell.Tiers
set_option backward.isDefEq.respectTransparency false
open Finset
variable{o:Tiers}{row:Lane18}{b u a w l e p loss q n:ℕ}
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
private def nb9D(row:Lane18)(b u a w l e p loss k y:ℕ):Bool:=
 decide (loss=0∨(100*b*a*a<2130706433*(k+1)*(k+1) ∧
  (2130706433+1)*l≤loss*(k+1))) &&
 Lane18.nodeTest row b u a w l e p k y
/-- A stored threshold K keeps the original stop rule. Its corresponding
multiplicity index is K / row.mult. Only attainable widths need a cap check. -/
def test18(o:Tiers)(row:Lane18)(b u a w l e p loss:ℕ):Bool:=
 decide (0<e∧0<a∧w≤a∧u≤w∧w-u≤a-b∧b*a<2130706433 ∧
  l<4000000∧0<row.mult) &&
 (valid o.z o.levels &&
  Tests.check (fun q=>decide ((Biv.massFast a w-Biv.massFast (a-b) (w-u))*o.z ≤
   o.cap+rebate a w b u o.z (q+3) o.levels)) (min u row.q-2)) &&
 nb9D row b u a w l e p loss (row.q*w/(6*row.mult)) o.z &&
 o.levels.all (fun t=>
  let k:=t.1/row.mult
  decide (t.1+1≤row.mult*(k+1)) && nb9D row b u a w l e p loss k t.2)
theorem base18(hp:o.test18 row b u a w l e p loss=true):
  0<e∧0<a∧w≤a∧u≤w∧w-u≤a-b∧b*a<2130706433 ∧
  l<4000000∧0<row.mult:=by
 simp only[test18,Bool.and_eq_true,decide_eq_true_eq] at hp
 exact hp.1.1.1
theorem node18(hp:o.test18 row b u a w l e p loss=true)
  (hqu:q≤u)(hqr:q≤row.q)(h3:3≤q)(hn:n≤w):
  ∃k:ℕ,q*n<6*row.mult*(k+1) ∧
   (loss=0∨(100*b*a*a<2130706433*(k+1)*(k+1) ∧
    (2130706433+1)*l≤loss*(k+1))) ∧
   Lane18.nodeTest row b u a w l e p k (o.rowFee w u q n)=true:=by
 simp only[test18,nb9D,Bool.and_eq_true,decide_eq_true_eq] at hp
 obtain⟨⟨⟨⟨_,_,_,_,_,_,_,hm⟩,_⟩,hz⟩,ht⟩:=hp
 unfold rowFee
 generalize o.levels=xs at ht ⊢
 induction xs with
 | nil=>
  refine⟨row.q*w/(6*row.mult),?_,hz⟩
  exact(Nat.mul_le_mul hqr hn).trans_lt (Nat.lt_mul_div_succ _ (Nat.mul_pos (by decide) hm))
 | cons t xs ih=>
  simp only[List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at ht
  rw[feeAt]
  split
  · rename_i h
    have hx:n≤(6*t.1+5)/q:=le_trans h (min_le_right ..)
    have hy:=(Nat.le_div_iff_mul_le (by omega:0<q)).mp hx
    rw[Nat.mul_comm n] at hy
    refine⟨t.1/row.mult,?_,ht.1.2⟩
    rw[Nat.mul_assoc]
    exact(show q*n<6*(t.1+1) by omega).trans_le (Nat.mul_le_mul_left 6 ht.1.1)
  exact ih ht.2
theorem nb83(hp:o.test18 row b u a w l e p loss=true)
  (hqu:q≤u)(hqr:q≤row.q)(h3:3≤q)
  (hf:∀t,(Banner.row (a-b) (w-u) q t).card≤(Banner.row a w 0 t).card):
  (∑t∈range (w+1),Banner.increment a w b u q t*o.rowFee w u q t)≤o.cap:=by
 simp only[test18,Bool.and_eq_true,decide_eq_true_eq] at hp
 obtain⟨⟨⟨⟨_,_,ha,hu,hr,_⟩,hv,hc⟩,_⟩,_⟩:=hp
 have hs:=savings hf ha hr h3 hqu hu hv
 have ht:=of_decide_eq_true (Tests.checked hc (show q-3< min u row.q-2 by omega))
 rw[Nat.sub_add_cancel h3] at ht
 exact Nat.le_of_add_le_add_right (hs.trans ht)
end Aster71.Swell.Tiers
end
end
section
/-! A full hypersurface is preserved by a coefficient automorphism fixing enough samples. -/
set_option linter.all false
set_option Elab.async false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {H:MvPolynomial (Fin 4) E}{b u:ℕ}
 {f:Family}{I:Finset K}{J:K→Fin 4→E}
theorem Full.nB6F(h:Full f J H b u I)(g:MidSetup f J)(σ:E ≃+* E)
  (hfix:∀z∈I, ∀i,σ (J z i)=J z i)
  (hn:mid_slice b u b u<(I.card:ℚ)):
  Associated (MvPolynomial.map σ.toRingHom H) H:=by
 have hd:=Factors.mapped_degree σ.toRingHom H
 have hframe:MvPolynomial.map σ.toRingHom H∈flat.frame E b u:=
  flat_mem.mpr ⟨(hd.trans h.degree).le,((Factors.mapped_index σ.toRingHom H).trans h.index).le⟩
 have hv (z:K) (hz:z∈I):eval (J z) (MvPolynomial.map σ.toRingHom H)=0:=by
  have he:=map_eval σ.toRingHom (J z) H
  rw[show σ.toRingHom ∘ J z=J z from funext (hfix z hz),h.vanishes z hz,map_zero] at he
  exact he.symm
 have hdvd:H∣MvPolynomial.map σ.toRingHom H:=by
  by_contra hh
  exact hn.not_ge (h.mid_intersection g hframe hh hv)
 have hne:MvPolynomial.map σ.toRingHom H≠0:=
  (map_ne_zero_iff _ (MvPolynomial.map_injective _ σ.toRingHom.injective)).mpr h.prime.ne_zero
 exact(Factors.equal_degree hdvd hne hd.le).symm
/-- The upper corner (42,19) realizes this bound. -/
theorem np6P(hb:b≤42)(hl:3≤u)(hu:u≤19):
  mid_slice b u b u≤27589921581390597/4:=by
 have hb':(b:ℚ)≤42:=by exact_mod_cast hb
 have hu':(u:ℚ)≤19:=by exact_mod_cast hu
 have hv:(vRate u:ℚ)≤33:=by
  exact_mod_cast (show vRate u≤33 by unfold vRate;omega)
 have hs:(originRate b u:ℚ)≤1640:=by
  exact_mod_cast (show originRate b u≤1640 by unfold originRate vRate;omega)
 have he:(vRate u:ℚ)=2*(u:ℚ)-5:=by
  rw[vRate,Nat.cast_sub (by omega:5≤2*u)]
  push_cast
  rfl
 have hm:(vRate u:ℚ)*(12*b-11*u)≤9735:=by
  calc
   _≤(vRate u:ℚ)*(12*42-11*u):=by gcongr
   _≤9735:=by
    rw[he]
    have hpos:0≤645-22*(u:ℚ):=by linarith only[hu']
    nlinarith only[mul_nonneg (sub_nonneg.mpr hu') hpos]
 calc
  _=(118023^2/720:ℚ)*vRate u*u*
    (20*((vRate u:ℚ)*(12*b-11*u))+12*u*originRate b u):=by
   unfold mid_slice costM
   ring
  _≤(118023^2/720:ℚ)*vRate u*u*(20*9735+12*u*originRate b u):=by gcongr
  _≤(118023^2/720:ℚ)*33*19*(20*9735+12*19*1640):=by gcongr
  _=_:=by norm_num
theorem np6O(hb:b≤42)(hl:3≤u)(hu:u≤19):
  mid_slice b u b u≤10000000000000000:=
 (np6P hb hl hu).trans (by norm_num)
end Aster71.Layers
end
end
section
/-! Extend coefficient Frobenius to the rational function field, fixing the variable. -/
set_option linter.all false
set_option Elab.async false
noncomputable section
namespace Aster71.Contact
open Polynomial Koala73.Protocol Koala73.Slices.Orbit
open ProximityPrize.Benchmark
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][CharP k 2130706433][IsAlgClosed k]
local notation "ν" => algebraMap (Polynomial k) E
private theorem nCx5(f:k →+* k)(P:Polynomial k)(i:Fin 4):
  (state P i).map f=state (P.map f) i:=by
 fin_cases i<;>simp[state,derivative_map]
theorem nf4f(ρ:K →+* k){fam:Family}{d:Derivation ℤ E E}
  (hd:NaturalDeriv k d)(hf:∀z∈fam.labels,turn (fam.g z)=fam.g z):
  ∃σ:E ≃+* E,(∀e,d (σ e)=σ (d e)) ∧
   (∀z∈fam.labels, ∀i,σ (fieldJet E ρ fam z i)=fieldJet E ρ fam z i) ∧
   (∀z:K,σ (lifted E (ρ z))=lifted E (ρ z)^2130706433):=by
 let τ:=Polynomial.mapEquiv (frobeniusEquiv k 2130706433)
 let σ:E ≃+* E:=IsFractionRing.ringEquivOfRingEquiv τ
 have hσ (P:Polynomial k):σ (ν P)=ν (P.map (frobenius k 2130706433)):=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap (K:=E) (L:=E) τ P
 refine⟨σ,?_,?_,?_⟩
 · intro e
   have hp (P:Polynomial k):d (σ (ν P))=σ (d (ν P)):=by
    rw[hd,hσ,hσ,hd,derivative_map]
   obtain⟨p,q,hq,he⟩:=fractions_field k E e
   apply mul_left_cancel₀ ((map_ne_zero_iff σ σ.injective).mpr hq)
   have hh:=hp p
   rw[he,map_mul,Derivation.leibniz,Derivation.leibniz,hp q,map_add,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,map_mul,map_mul] at hh
   exact add_left_cancel hh
 · intro z hz i
   have h:=congrArg (Polynomial.map ρ) (hf z hz)
   change ((fam.g z).map (frobenius K 2130706433)).map ρ=(fam.g z).map ρ at h
   rw[Polynomial.map_map,RingHom.frobenius_comm] at h
   rw[fieldJet,point,hσ,nCx5,Polynomial.map_map,h]
 intro z
 change σ (ν (C (ρ z)))=(ν (C (ρ z)))^2130706433
 rw[hσ,Polynomial.map_C,frobenius_def,map_pow,map_pow]
end Aster71.Contact
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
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

open Plane

open Plane.Gate18
namespace Lane18
variable {row : Lane18} {loss : ℕ} {ρ : K →+* k₀}

def Stable (d : Derivation ℤ E E) (J : K → Coord → E) (I₀ : Finset K)
    (ζ : K →+* E) : Prop :=
  ∃ σ : E ≃+* E, (∀ x, d (σ x)=σ (d x)) ∧ (∀ z∈I₀, ∀ i, σ (J z i)=J z i) ∧
    ∀ z, σ (ζ z)=ζ z^2130706433

def Covered (φ : MvPolynomial Coord E →ₐ[E] Φ) (H : MvPolynomial Coord E)
    (d : Derivation ℤ E E) (row : Lane18) (loss : ℕ) : Prop :=
  ∃ δ, Follows φ H d δ ∧ (Plane.Multiplicity φ δ row.mult ∨
    (0<loss ∧ row.mult=2 ∧ 3 ≤ H.degreeOf 3))

structure Guide (φ : MvPolynomial Coord E →ₐ[E] Φ) (H : MvPolynomial Coord E)
    (d : Derivation ℤ E E) (J : K → Coord → E) (I₀ : Finset K) (row : Lane18) (loss : ℕ) : Prop where
  covered : Covered φ H d row loss
  width : Banner.width H ≤ row.q
  degree : (row.hazard=1 ∧ H.degreeOf 3 ≤ 1) ∨ (row.hazard=2 ∧ H.degreeOf 3 ≤ 5)
  runs : Runs18 H d J I₀ row.s row.t

def Risk (b a l loss k : ℕ) : Prop :=
  loss=0 ∨ (100*b*a*a < 2130706433*(k+1)*(k+1) ∧ (2130706433+1)*l≤loss*(k+1))

theorem Covered.sieve [CharP Φ 2130706433]
    (hh : Full family J H b u₁ I₀) (g : MidConcrete k₀ family J)
    (hc : Covered φ H g.d row loss) (hst : Stable g.d J I₀ ξ)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (hn : mid_slice b u₁ b u₁ < (I₀.card:ℚ))
    (ht : h ≠ 0) (hr : h ∈ Banner.roof φ l a w (n+1)) (ha : 0<a)
    (hsmall : b*a < 2130706433) (hl : l < 4000000)
    (hw : Banner.width H*n<6*row.mult*(k+1)) (hk : Risk b a l loss k) :
    ∃ (δ : Derivation ℤ Φ Φ) (W : Polynomial E), Follows φ H g.d δ ∧ W≠0 ∧ W.natDegree≤loss ∧
      ∀ z∈I₀, W.eval (ξ z)≠0 → ∀ v : Scale Φ, Gauge.Local v φ.toRingHom (J z) →
      ∀ μ : ℚ, 0<μ → ∀ f∈parts h, coeffDer δ f=0 → k<copies h f →
        f.eval (algebraMap E Φ (ξ z))≠0 → lift v μ (algebraMap E Φ (ξ z)) f≤0 := by
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall hk
  obtain ⟨δ,hd,hm|⟨hpos,hrow,hdg⟩⟩ := hc
  · have hg := Plane.guarded hφ hf hsep hd hb hsmall hm hw ht hr
    refine ⟨δ,1,hd,one_ne_zero,by simp,?_⟩
    intro z _ _ v hv μ hμ f hfx he hcopies hne
    exact hv.no_gain (isAlgebraic_algebraMap _) hμ (good ht hfx).1.ne_zero hne (hg f hfx he hcopies)
  obtain ⟨σ,hs,hj,hz⟩ := hst
  have hm := hh.nB6F g.toMidSetup σ hj hn
  obtain ⟨θ,hθ⟩ := nh0k hφ hf σ hm
  have hT : Twist φ δ σ θ := ⟨hθ,nh0l hφ hf hm hθ hd hs⟩
  obtain ⟨hrisk,hpay⟩ := Or.resolve_left hk hpos.ne'
  rw [hrow] at hw
  obtain ⟨W,hW,hdeg,hg⟩ := hT.guard hφ hf hsep hd hdg hb hsmall ha hrisk hw ht hr
    (hl.trans (by decide))
  have hw' : W.natDegree≤loss :=
    Nat.le_of_mul_le_mul_right (hdeg.trans ((Nat.mul_le_mul_left _ (Banner.mem_palette.mp hr).1).trans hpay))
      (Nat.succ_pos k)
  refine ⟨δ,W,hd,hW,hw',?_⟩
  intro z hzi he v hv μ hμ f hfx hdf hcopy hne
  exact hg _ he f hfx hdf hcopy (hz z) v _ hv (hj z hzi) μ hμ hne

theorem Guide.select
    (hh : Full family J H b u₁ I₀) (g : MidConcrete k₀ family J)
    (fit : Guide φ H g.d J I₀ row loss) (ok : Allowed b u₁ row)
    (hst : Stable g.d J I₀ ((lifted E).comp ρ))
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (he : ∀ z∈I₀,eval (J z) (pderiv 3 H)≠0)
    (hn : mid_slice b u₁ b u₁ < (I₀.card:ℚ))
    (ht₀ : 1<I₀.card) (ht : 2379734000000*(2*(u₁-3)+1)^2*b<I₀.card)
    (hR : ShortEq k₀ H)
    (h₀ : h≠0) (hr : h∈Banner.roof φ l a w (n+1)) (ha : 0<a)
    (hsmall : b*a < 2130706433) (hl : l < 4000000)
    (hw : Banner.width H*n<6*row.mult*(k+1)) (hk : Risk b a l loss k)
    (hμ : 0<μ) (hk₀ : 0<k) (hk' : (k:ℚ)<τ) (hτ : τ≤l)
    (hslant : ∀ z∈I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    (I₀.card:ℚ) ≤ (loss:ℚ) + auctionCost l k μ τ (pairPrice row b u₁ a w)
      (pairPrice row b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  obtain ⟨e,m,c,hc⟩ := ok.ticket
  obtain ⟨B,v,hB,hSet⟩ := nby8 hh g hφ hf ok.positive ok.spacing he ht₀ ht hR
    ok.maximum ok.speed fit.runs hc
  obtain ⟨δ,Q,hd,hQ,hdeg,hguard⟩ := fit.covered.sieve hh g hst hφ hf hn h₀ hr ha hsmall hl hw hk
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.siftedJet hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside he))
    le_rfl (show u₁-3+1 ≤ u₁-2 by have := hh.low;omega) h₀ hr (hl.trans (by decide)) hμ hk₀ hk' hτ hQ
    (fun z hz he => hguard z hz he _ (hSet.points z hz) μ hμ) hslant
  rw [ticket_pair row hB,ticket_pair row hB] at hsum
  exact hsum.trans (add_le_add (Nat.cast_le.mpr hdeg) le_rfl)

theorem Guide.reject {o : Tiers}
    (hh : Full family J H b u₁ I₀) (g : MidConcrete k₀ family J)
    (fit : Guide φ H g.d J I₀ row loss) (ok : Allowed b u₁ row)
    (hst : Stable g.d J I₀ ((lifted E).comp ρ))
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (he : ∀ z∈I₀,eval (J z) (pderiv 3 H)≠0)
    (hn : mid_slice b u₁ b u₁ < (I₀.card:ℚ))
    (ht₀ : 1<I₀.card) (ht : 2379734000000*(2*(u₁-3)+1)^2*b<I₀.card)
    (hR : ShortEq k₀ H)

    (hp : o.test18 row b u₁ a w l e p loss=true)
    (hcost : (loss:ℚ) + 1000000*((p:ℚ)+4) < I₀.card)
    (hr : h∈Banner.roof φ l a w (n+1)) (hn' : n≤w)
    (hd : d≤1107)
    (hsl : ∀ z∈I₀,∀ i' j' : ℕ,47215*j'+d*i'≤o.rowFee w u₁ (Banner.width H) n →
      row.hazard*j'≤e → h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i' (j'+1)) :
    h=0 := by
  by_contra h₀
  obtain ⟨he',ha,_,_,_,hs,hl,_⟩ := Tiers.base18 hp
  obtain ⟨k,hw,hk,hnode⟩ := Tiers.node18 hp
    ((Banner.width_bound H).trans hh.index.le) fit.width (Plane.partial_width hh.derivative) hn'
  obtain ⟨μ,τ,κ,hμ,hk₀,hk',hτ,hκ,hx,hb,hc,htoll⟩ := node_sound hnode he' hl ok
  refine hcost.not_ge (le_trans
    (fit.select hh g ok hst hφ hf he hn ht₀ ht hR h₀ hr ha hs hl hw hk hμ hk₀ hk' hτ ?_)
    (add_le_add le_rfl htoll))
  intro z hz i' j' hij
  have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
  have h₂ : (d:ℚ)≤κ*μ := by rw [hx];exact_mod_cast hd
  have h₃ : κ*(μ*τ)<o.rowFee w u₁ (Banner.width H) n+1 := hb.trans_lt (by linarith)
  obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47215:ℕ)≤κ)
    h₂ hμ.le h₃ hc hij
  exact hsl z hz i' j' h₅ h₆

end Lane18
end Aster71.Swell
end
end
section
/-! Choose a divisor of exactly the degree gap and retain the residue equation. -/
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Contact Banner Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open ProximityPrize.Benchmark
open scoped Classical
variable{k:Type} [Field k]{fam:Family}{a:ℕ}{w:K}
 {B V:Polynomial K}{F:Decoders}
theorem noc0[IsAlgClosed k](ρ:K →+* k)
  (h:Chord fam.r fam.g fam.labels B V F a w)
  (lo:a+924≤B.natDegree)(hi:B.natDegree+a≤1107):
  ∃D:Polynomial k,D∣B.map ρ∧D.natDegree=B.natDegree-a ∧
   JetTrace18 ρ fam D (axis ρ F V w):=by
 obtain⟨D,hD,he⟩:=split_factor (P:=B.map ρ) (n:=B.natDegree-a)
  (by rw[Polynomial.natDegree_map_eq_of_injective ρ.injective];exact Nat.sub_le ..)
 refine⟨D,hD,he,by omega,by omega,by omega,?_,?_,?_,?_⟩
 · intro z hz
   exact(h.degree z hz).trans (by omega)
 · intro i
   apply IsCoprime.of_isCoprime_of_dvd_left _ hD
   apply IsCoprime.symm
   refine(Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr ?_
   intro hx
   have hv:(B.map ρ).eval (grid ρ i)=0:=Polynomial.dvd_iff_isRoot.mp hx
   rw[grid,Polynomial.eval_map_apply] at hv
   exact(h.sites i) (ρ.injective (hv.trans (map_zero ρ).symm))
 · have ha:=(Polynomial.isCoprime_map ρ).mpr (h.clean w h.anchor)
   rw[h.affine w,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C] at ha
   exact IsCoprime.of_isCoprime_of_dvd_left
    (((Polynomial.isCoprime_map ρ).mpr h.slope).mul_right ha) hD
 · intro z hz
   have ht:=(Polynomial.map_dvd_map' ρ).mpr (h.residue z hz)
   rw[h.affine z,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,map_sub ρ,
    Polynomial.map_mul,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C] at ht
   unfold Axis.residue Axis.factorAt axis
   dsimp only
   apply hD.trans
   convert dvd_neg.mpr ht using 1
   rw[map_sub]
   ring
theorem na2a[IsAlgClosed k](ρ:K →+* k)
  (h:Chord fam.r fam.g fam.labels B V F a w)
  (lo:a+924≤B.natDegree)(hi:B.natDegree+a≤1107):
  ∃D S,JetTrace18 ρ fam D S:=by
 obtain⟨D,_,_,hD⟩:=noc0 ρ h lo hi
 exact⟨D,_,hD⟩
end Aster71.Swell
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3000000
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
open Lane18
variable{I₀:Finset K}{row:Lane18}{loss:ℕ}{o:Tiers}
theorem nD6e(α β:k):Precision α β 1 0:=by
 constructor
 · rw[pow_zero];exact one_dvd _
 rw[map_one,pow_one,lineX,C_dvd_iff_dvd_coeff]
 intro h
 have hh:=h 0
 simp only[coeff_one,if_pos rfl] at hh
 have:=Polynomial.natDegree_le_of_dvd hh (by simp)
 simp[localX] at this
theorem JetTrace18.forbid
  (τ:JetTrace18 ρ fam D S)
  (hA:Atom R H)(h:Full fam jets (toE H) H.totalDegree (Raw.index H) I₀)
  (g:MidConcrete k fam jets)(hR:ShortEq k (toE H))
  (hφ:principal φ (toE H))(hf:Fractions φ.toRingHom)
  (hs:I₀⊆hits fam jets H)
  (he:∀z∈I₀,eval (jets z) (pderiv 3 (toE H))≠0)
  (hn:mid_slice H.totalDegree (Raw.index H) H.totalDegree (Raw.index H)<(I₀.card:ℚ))
  (ht₀:1<I₀.card)
  (ht:2379734000000*(2*(Raw.index H-3)+1)^2*H.totalDegree<I₀.card)
  (hfix:Lane18.Stable g.d jets I₀ ((lifted E).comp ρ))
  (fit:Guide φ (toE H) g.d jets I₀ row loss)(ok:Lane18.Allowed H.totalDegree (Raw.index H) row)
  (hcost:(loss:ℚ)+1000000*((p:ℚ)+4)<I₀.card)
  (hp:o.test18 row H.totalDegree (Raw.index H) a w l e p loss=true)
  (ha:Biv.allowed (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e)
  (hf₀:Funding H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree l a w m e δ o.cap):False:=by
 choose μ hμ using fun i=>precision_exists hA (grid ρ i) (word ρ fam i)
 have h₁:(toE H).totalDegree≤a:=(base_degree _).le.trans hf₀.meter.size
 have h₂:idx (toE H)≤w:=(base_index _).le.trans hf₀.meter.width
 have h₄ (t:ℕ):=(view_increment hφ h.prime.ne_zero h₁ h₂ t).2
 simp_rw [base_degree,base_index] at h₄
 have hsav:=Tiers.nb83 hp ((width_bound (toE H)).trans h.index.le) fit.width
  (Plane.partial_width h.derivative) h₄
 obtain⟨t,ht',y,hy,hy',hny⟩:=interpolate hA τ.positive (S.stable (l:=l))
  hμ IRSProfile.card_index hφ hf₀ (bdr:=o.rowFee w (Raw.index H) (width (toE H))) hsav
 refine hny (fit.reject h g ok hfix hφ hf he hn ht₀ ht hR hp hcost hy' ht' τ.tight ?_)
 intro z hz i' j' h1 h2
 have hg:z∈visible (toE H) (toE (1:Form k)) jets (hits fam jets H):=by
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hs hz,he z hz⟩,by simp⟩
 have hx:altitude (131071+D.natDegree) (1:Form k)=0:=by
  simp[Raw.altitude,weightedTotalDegree,support_one,Finsupp.weight_apply]
 have hdeg:=fit.degree
 have heq:(toE H).degreeOf 3=H.degreeOf 3:=by
  rw[degreeOf,degreeOf,degrees_map_of_injective _ (IsFractionRing.injective ..)]
 rw[heq] at hdeg
 exact τ.ndb8 hdeg hμ (fun i=>nD6e _ _) hφ
  (by rw[hx,add_zero];exact ha) (by rw[hx,add_zero])
  (by simp only[add_zero];exact le_rfl) hy hg h1 h2
def rate18(b u:ℕ):=118023^2*Tests.mv b u (originRate b u) b u
theorem ncU8(b u:ℕ):(rate18 b u:ℚ)=720*mid_slice b u b u:=by
 rw[rate18,Nat.cast_mul,Tests.mv_eq (show 33*vRate u≤originRate b u from le_max_left ..),Layers.mid_slice]
 push_cast
 ring
structure Grant18(b u n p loss:ℕ):Prop where
 fees:720*(loss+1000000*(p+4))+rate18 b u≤720*n
 large:10000000000000000≤loss+1000000*(p+4)
 smooth:2379734000000*(2*(u-3)+1)^2*b≤loss+1000000*(p+4)
 limit:u≤19
structure Window18 where
 a:ℕ
 w:ℕ
 l:ℕ
 block:Swell.Block
 tier:Swell.Tiers
structure Fund18(b u p loss i j:ℕ) (row:Lane18):Prop where
 get:∀L h,924≤h→h≤1107→i≤L→ L≤j→(131071+h)*b≤L →
  ∃(a w l m e δ:ℕ) (o:Tiers),o.test18 row b u a w l e p loss=true ∧
   Biv.allowed (131071+h) L m e∧Funding b u L h l a w m e δ o.cap
structure Supply18(b u n L:ℕ) (row:Lane18) (loss:ℕ):Prop where
 ok:Lane18.Allowed b u row
 proof:∃p,Grant18 b u n p loss∧Fund18 b u p loss (131995*b) L row
theorem Grant18.regular{J:K→ Coord→E}{P:MvPolynomial Coord E}
  (hc:Grant18 b u n p loss)(h:Full fam J P b u I₀)(g:MidSetup fam J)
  (hn:n<I₀.card):
  loss+1000000*(p+4)<(clearSet P J I₀).card:=by
 have hs:=h.mid_singular g
 have he:((I₀.filter (fun z=>eval (J z) (pderiv 3 P)=0)).card:ℚ) +
   (clearSet P J I₀).card=I₀.card:=by
  exact_mod_cast card_filter_add_card_filter_not (s:=I₀)
   (fun z=>eval (J z) (pderiv 3 P)=0)
 have hq:720*(↑(loss+1000000*(p+4):ℕ):ℚ)+(rate18 b u:ℚ)≤720*n:=by exact_mod_cast hc.fees
 rw[ncU8] at hq
 unfold Layers.mid_discard at hs
 apply(Nat.cast_lt (α:=ℚ)).mp
 linarith only[hs,he,hq,(Nat.cast_lt.mpr hn:(n:ℚ)<I₀.card)]
local notation "activeSites" => clearSet (toE H) jets (hits fam jets H)
theorem JetTrace18.solo[IsAlgClosed k]
  (τ:JetTrace18 ρ fam D S)
  (hh:Raw.Rich fam jets R H n)(g:MidConcrete k fam jets)
  (hfix:∀z∈fam.labels,Koala73.Slices.Orbit.turn (fam.g z)=fam.g z)
  (hφ:principal φ (toE H))(hf:Fractions φ.toRingHom)
  (fit:Guide φ (toE H) g.d jets activeSites row loss)
  (hp:Supply18 H.totalDegree (Raw.index H) n j row loss)
  (hj:j≤1100000000)
  (hh₁:altitude (131071+D.natDegree) H≤j):False:=by
 obtain⟨p,hc,hr⟩:=hp.proof
 have hv:=hc.regular hh.full g.toMidSetup hh.large
 have ht:=hc.large.trans_lt hv
 have hs:activeSites⊆hits fam jets H:=filter_subset ..
 have h':=hh.full.restrict hs (card_pos.mp (lt_trans (by decide) ht))
 have hR:ShortEq k (toE H):=
  (polyBox_map (E:=E) (altitude_iff.mp hh₁)).short hj ((base_degree H).le.trans hh.full.small)
 have he:∀z∈activeSites,eval (jets z) (pderiv 3 (toE H))≠0:=
  fun _ hz=>(mem_filter.mp hz).2
 have hn:mid_slice H.totalDegree (Raw.index H) H.totalDegree (Raw.index H) <
   ((activeSites).card:ℚ):=(np6O hp.ok.maximum hh.full.low hc.limit).trans_lt
    (by exact_mod_cast ht)
 have hd:=altitude_degree (131071+D.natDegree) hh.prime.ne_zero
 have hd₀:=Nat.mul_le_mul_right H.totalDegree (show 131995≤131071+D.natDegree by
  have:=τ.floor;omega)
 obtain⟨a,w,l,m,e,δ,o,htest,ha,hpay⟩:=hr.get _ _ τ.floor τ.tight (hd₀.trans hd) hh₁ hd
 obtain⟨σ,hσ,hj₀,hz⟩:=nf4f ρ g.properties.deriv hfix
 have hstable:Lane18.Stable g.d jets activeSites ((lifted E).comp ρ):=
  ⟨σ,hσ,fun z hz=>hj₀ z (h'.inside hz),hz⟩
 exact τ.forbid hh.toAtom h' g hR hφ hf hs he hn ((by decide:1<10000000000000000).trans ht)
  (hc.smooth.trans_lt hv) hstable fit hp.ok (by exact_mod_cast hv) htest ha hpay
end Aster71.Swell
end
end
end
section
set_option autoImplicit false
section
/-! A common part of the two logarithmic derivative numerators. -/
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck Gauge Pool MvPolynomial Koala73.Geometry Koala73.Loom
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H G A B C₀ Δ P Q U V W:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
 {a b c i j m n t u:ℕ}{x y z w:Φ}
local notation "pd" => MvPolynomial.pderiv
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
namespace Flux18
variable{F J K L M N:MvPolynomial Coord E}
local notation "Script" => MvPolynomial Coord E
local notation "Z" => base φ 2
/-- Remove the largest common factor of all three polynomials. -/
theorem peel_three(Δ U V:Script):
  ∃W R P Q:Script,Δ=W*R∧U=P*R∧V=Q*R ∧
   ∀F:Script,Prime F→F∣W→F∣P→F∣Q→False:=by
 obtain⟨J,W,P,hW,hP,hp⟩:=peel Δ U
 obtain⟨R,L,Q,hL,hQ,hq⟩:=peel J V
 refine⟨W*L,R,P*L,Q,by rw[hW,hL];ring,by rw[hP,hL];ring,by rw[hQ];ring,?_⟩
 intro F hF hW' hP' hQ'
 have hn:¬F∣L:=fun h=>hF.not_isUnit (hq h hQ')
 exact hF.not_isUnit (hp ((hF.dvd_or_dvd hW').resolve_right hn)
  ((hF.dvd_or_dvd hP').resolve_right hn))
theorem derivative_order(D:Derivation ℤ (Script) (Script))
  (hd:F^(n+2)∣Δ):F^(n+1)∣D Δ:=by
 obtain⟨P,rfl⟩:=hd
 rw[D.leibniz,D.leibniz_pow,smul_eq_mul,nsmul_eq_mul,smul_eq_mul,smul_eq_mul,
  show n+2-1=n+1 by omega]
 exact dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow F (by omega)) _)
  (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_right ..) _) _)
theorem peel_square(hΔ:Δ≠0)
  (h₁:∀F:Script,Prime F→Exact F 1 Δ→F∣U∧F∣V)
  (h₂:∀(F:Script)(n:ℕ),F^(n+2)∣Δ→F^(n+1)∣U∧F^(n+1)∣V):
  ∃W R P Q:Script,Δ=W*R∧U=P*R∧V=Q*R∧W∣R ∧
   ∀F:Script,Prime F→F∣W→F∣P→F∣Q→False:=by
 obtain⟨W,R,P,Q,hW,hP,hQ,hg⟩:=peel_three Δ U V
 refine⟨W,R,P,Q,hW,hP,hQ,?_,hg⟩
 have hn:W*R≠0:=hW ▸ hΔ
 apply(UniqueFactorizationMonoid.dvd_iff_multiplicity_le
  (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)).mpr
 intro F hF
 have hm:Exact F (multiplicity F W) W:=
  (FiniteMultiplicity.of_prime_left hF (left_ne_zero_of_mul hn)).exists_eq_pow_mul_and_not_dvd
 have hn':Exact F (multiplicity F R) R:=
  (FiniteMultiplicity.of_prime_left hF (right_ne_zero_of_mul hn)).exists_eq_pow_mul_and_not_dvd
 let i:=multiplicity F W
 let j:=multiplicity F R
 change Exact F i W at hm
 change Exact F j R at hn'
 change i≤j
 by_contra! he
 have hd:Exact F (i+j) Δ:=hW.symm ▸ hm.mul hn' hF
 have hv:F^(j+1)∣U∧F^(j+1)∣V:=by
  by_cases hi:2≤ i
  · exact h₂ F j ((pow_dvd_pow _ (show j+2≤ i+j by omega)).trans hd.lower)
  rw[show j+1=1 by omega,pow_one]
  exact h₁ F hF (by rwa[show i+j=1 by omega] at hd)
 have hm₀:F∣W:=by
  have:=(pow_dvd_pow F (show 1≤ i by omega)).trans hm.lower
  rwa[pow_one] at this
 obtain⟨R₀,hR,hr⟩:=hn'
 have car (S:Script) (hs:F^(j+1)∣S*R):F∣S:=by
  rw[pow_succ,hR,mul_left_comm S] at hs
  exact(hF.dvd_or_dvd ((mul_dvd_mul_iff_left (pow_ne_zero j hF.ne_zero)).mp hs)).resolve_right hr
 exact hg F hF hm₀ (car P (hP ▸ hv.1)) (car Q (hQ ▸ hv.2))
variable(h:Frame φ H G A B Δ)(s:Size A B Δ b)
include h s
theorem Frame.peel_acceleration[CharP E 2130706433][CharP Φ 2130706433]
  (hf:Flow φ d₀ δ)(hz:δ z=0)(ht:Transcendental Z z)
  (hs:axis φ 2∈IntermediateField.adjoin Z {z})
  (hr:Ribbon φ (fun _=>1) z m t)(hm:0<m)(hp:12*b*t<2130706433)
  (he:Δ=B^2-A*C₀):
  ∃W R P Q:Script,Δ=W*R ∧
   A*pathD d₀ Δ-B*pd 2 Δ=P*R∧pathD d₀ Δ*B-pd 2 Δ*C₀=Q*R∧W∣R ∧
   ∀F:Script,Prime F→F∣W→F∣P→F∣Q→False:=by
 have hn:Δ≠0:=fun he=>pow_ne_zero 2 h.nz (h.sq.trans (by rw[he,map_zero]))
 obtain⟨T,hT,htn,hd⟩:=hf.clear_transport7 h.ker h.frac h.sep hz ht hs
  h.coeff h.mid h.disc h.nz h.sq h.form
 apply peel_square hn
 · intro F hF hΔ
   have hi:=hΔ.lower
   rw[pow_one] at hi
   have hu:F∣A*pathD d₀ Δ-B*pd 2 Δ:=by
    rcases hF.dvd_or_dvd (hi.trans hd) with h|ht'
    · exact hF.dvd_of_dvd_pow h
    obtain⟨U,hU⟩:=ht'
    have hh:T=F*U:=hU
    have hx:active F 1:=by
     intro i hi'
     have hv:=mem_vars_iff_degreeOf_ne_zero.mp hi'
     apply hT
     rw[mem_vars_iff_degreeOf_ne_zero,hh,degreeOf_mul_eq hF.ne_zero
      (right_ne_zero_of_mul (show F*U≠0 by rwa[←hh]))]
     omega
    exact no_vertical h s hf hz ht hs hr hm hp hF (hx.silent (by decide)) hΔ
   refine⟨hu,?_⟩
   by_cases ha:F∣A
   · have hb:F∣B:=hF.dvd_of_dvd_pow (show F∣B^2 by
      rw[he] at hi
      exact(dvd_sub_left (dvd_mul_of_dvd_left ha C₀)).mp hi)
     have hc:F∣pd 2 Δ:=by
      rw[he,map_sub,pow_two,pderiv_mul,pderiv_mul,h.coeff.silent (by decide:(1:Coord)<2),
       zero_mul,zero_add]
      exact dvd_sub (dvd_add (dvd_mul_of_dvd_right hb _) (dvd_mul_of_dvd_left hb _))
       (dvd_mul_of_dvd_left ha _)
     exact dvd_sub (dvd_mul_of_dvd_right hb _) (dvd_mul_of_dvd_left hc _)
   have h₀:A*(pathD d₀ Δ*B-pd 2 Δ*C₀) =
     B*(A*pathD d₀ Δ-B*pd 2 Δ)+Δ*pd 2 Δ:=by linear_combination -pd 2 Δ*he
   exact(hF.dvd_or_dvd (show F∣A*(pathD d₀ Δ*B-pd 2 Δ*C₀) from
    h₀.symm ▸ dvd_add (dvd_mul_of_dvd_right hu _) (dvd_mul_of_dvd_left hi _))).resolve_left ha
 intro F n hF
 have h₀:=derivative_order (pathD d₀) hF
 have h₁:=derivative_order ((pd 2).restrictScalars ℤ) hF
 exact⟨dvd_sub (dvd_mul_of_dvd_right h₀ _) (dvd_mul_of_dvd_right h₁ _),
  dvd_sub (dvd_mul_of_dvd_left h₀ _) (dvd_mul_of_dvd_left h₁ _)⟩
end Flux18
end Aster71.Plane
end
end
section
/-! Residues along divisors through the lower coordinates. -/
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck Gauge Pool MvPolynomial Koala73.Geometry Koala73.Loom
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H G A B C₀ Δ P Q U V W:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
 {a b c i j m n t u:ℕ}{x y z w:Φ}
local notation "pd" => MvPolynomial.pderiv
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
namespace Flux18
variable{F J K L M N:MvPolynomial Coord E}
local notation "Script" => MvPolynomial Coord E
local notation "Z" => base φ 2
local notation "dx" => (MvPolynomial.pderiv (2:Coord))
local notation "XX" => (MvPolynomial.X 2 : Script)
theorem axis_le(hd:F∣A)(hn:A≠0)(i:Coord):F.degreeOf i≤A.degreeOf i:=by
 obtain⟨P,rfl⟩:=hd
 rw[degreeOf_mul_eq (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)]
 omega
theorem first_prime(hA:A.degreeOf 1≠0):∃F:Script,Prime F∧F∣A∧F.degreeOf 1≠0:=by
 induction A using UniqueFactorizationMonoid.induction_on_prime with
 | h₁=>exact(hA (degreeOf_zero _)).elim
 | h₂ A h=>
  have hn:A.degreeOf 1≤(1:Script).degreeOf 1:=axis_le h.dvd one_ne_zero 1
  exact(hA (by simpa using hn)).elim
 | h₃ A F ha hf ih=>
  by_cases hh:F.degreeOf 1=0
  · rw[degreeOf_mul_eq hf.ne_zero ha,hh,zero_add] at hA
    obtain⟨Q,hq,hd,ht⟩:=ih hA
    exact⟨Q,hq,dvd_mul_of_dvd_right hd _,ht⟩
  exact⟨F,hf,dvd_mul_right ..,hh⟩
section
variable{S:Type} [CommRing S]
def reduce(f:Script →+* S):Script →+* Polynomial S:=
 eval₂Hom ((Polynomial.C.comp f).comp MvPolynomial.C)
  (fun i:Coord=>if i=2 then Polynomial.X else Polynomial.C (f (MvPolynomial.X i)))
theorem reduce_X(f:Script →+* S)(i:Coord):
  reduce f (MvPolynomial.X i) =
   if i=2 then Polynomial.X else Polynomial.C (f (MvPolynomial.X i)):=by
 unfold reduce
 exact eval₂_X ..
theorem restore(f:Script →+* S):
  (Polynomial.evalRingHom (f XX)).comp (reduce f)=f:=by
 refine MvPolynomial.ringHom_ext (fun a=> ?_) (fun i=> ?_)
 · change Polynomial.eval (f XX) (reduce f (MvPolynomial.C a))=_
   rw[reduce,eval₂Hom_C,RingHom.comp_apply,RingHom.comp_apply,Polynomial.eval_C]
 change Polynomial.eval (f XX) (reduce f (MvPolynomial.X i))=_
 rw[reduce_X]
 split
 · subst i
   exact Polynomial.eval_X
 exact Polynomial.eval_C
theorem reduce_free(f:Script →+* S)(hp:P.degreeOf 2=0):
  reduce f P=Polynomial.C (f P):=by
 rw[P.as_sum,map_sum,map_sum,map_sum]
 refine Finset.sum_congr rfl fun ν hν=> ?_
 rw[monomial_eq,Finsupp.prod,map_mul,map_prod,map_mul,map_prod,map_mul,map_prod]
 congr 1
 · rw[reduce,eval₂Hom_C]
   rfl
 refine Finset.prod_congr rfl fun i hi=> ?_
 have hn:i≠2:=by
  intro h
  subst i
  exact mem_vars_iff_degreeOf_ne_zero.mp ((mem_vars_iff_mem_support _).mpr ⟨_,hν,hi⟩) hp
 rw[map_pow,map_pow,map_pow,reduce_X,if_neg hn]
theorem reduce_linear[CharP E 2130706433][IsDomain S](f:Script →+* S)
  (hp:P.degreeOf 2≤1)(hn:f (dx P)≠0):
  (reduce f P).natDegree=1:=by
 have hd:(dx P).degreeOf 2=0:=by
  have:=degreeOf_pderiv_le_sub_one 2 P
  omega
 have hs:(P-XX*dx P).degreeOf 2=0:=by
  have hl:(P-XX*dx P).degreeOf 2≤1:=by
   refine(degreeOf_sub_le ..).trans (max_le hp ((degreeOf_mul_le ..).trans ?_))
   rw[degreeOf_X_self,hd]
  by_contra h
  apply partial_drop (by omega:(P-XX*dx P).degreeOf 2<2130706433) h
  have hh:dx (dx P)=0:=
   pderiv_eq_zero_of_notMem_vars (fun he=>mem_vars_iff_degreeOf_ne_zero.mp he hd)
  rw[map_sub,pderiv_mul,pderiv_X_self,hh,mul_zero,one_mul,add_zero,sub_self]
 have he:reduce f P=Polynomial.C (f (P-XX*dx P))+Polynomial.X*Polynomial.C (f (dx P)):=by
  rw[←reduce_free f hs,←reduce_free f hd,map_sub,map_mul,reduce_X,if_pos rfl,sub_add_cancel]
 have hX:(Polynomial.X*Polynomial.C (f (dx P))).natDegree=1:=by
  rw[Polynomial.natDegree_X_mul (Polynomial.C_ne_zero.mpr hn),Polynomial.natDegree_C]
 rw[he,Polynomial.natDegree_add_eq_right_of_natDegree_lt (by rw[Polynomial.natDegree_C,hX];decide),hX]
end
theorem odd_residue[CharP E 2130706433](hF:Prime F)
  (hfx:F.degreeOf 2=0)(hf:F∣A)
  (ht:P.degreeOf 2≤1)(ht':¬F∣dx P)
  (he:W^2*P=B^2-A*C₀):F∣W:=by
 let I:Ideal (Script):=Ideal.span {F}
 letI:I.IsPrime:=(Ideal.span_singleton_prime hF.ne_zero).mpr hF
 let f:=Ideal.Quotient.mk I
 have hzero (U:Script):f U=0↔F∣U:=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
 have hφ:reduce f F=0:=by rw[reduce_free f hfx,(hzero F).mpr dvd_rfl,map_zero]
 have hA:reduce f A=0:=by
  obtain⟨Q,rfl⟩:=hf
  rw[map_mul,hφ,zero_mul]
 have hp:(reduce f P).natDegree=1:=reduce_linear f ht ((hzero _).not.mpr ht')
 have hv:=congrArg (reduce f) he
 rw[map_mul,map_pow,map_sub,map_pow,map_mul,hA,zero_mul,sub_zero] at hv
 by_contra hw
 have hw':reduce f W≠0:=by
  intro h
  have h₀:=DFunLike.congr_fun (restore f) W
  rw[RingHom.comp_apply,h,map_zero] at h₀
  exact hw ((hzero _).mp h₀.symm)
 have hn:reduce f P≠0:=by intro h;rw[h,Polynomial.natDegree_zero] at hp;omega
 have hy:=congrArg Polynomial.natDegree hv
 rw[Polynomial.natDegree_mul (pow_ne_zero _ hw') hn,Polynomial.natDegree_pow,
  Polynomial.natDegree_pow,hp] at hy
 omega
theorem incompatible(hF:Prime F)(hfx:F.degreeOf 2=0)(hf:F∣A)
  (hW:F∣W)(hd:Δ≠0)(hd':Δ=W*Q)(he:Δ=B^2-A*C₀)
  (hu:A*pathD d₀ Δ-B*dx Δ=U*Q)
  (hv:pathD d₀ Δ*B-dx Δ*C₀=V*Q):
  F∣U∧F∣V:=by
 have hΔ:F∣Δ:=by rw[hd'];exact dvd_mul_of_dvd_left hW _
 have hb:F∣B:=hF.dvd_of_dvd_pow (show F∣B^2 by
  rw[he] at hΔ
  exact(dvd_sub_left (dvd_mul_of_dvd_left hf C₀)).mp hΔ)
 have hq:=right_ne_zero_of_mul (show W*Q≠0 by rwa[←hd'])
 obtain⟨j,hj⟩:=Exact.get hF hq
 have ht:F^(j+1)∣Δ:=by
  rw[hd',pow_succ',mul_comm _ (F^j)]
  rw[mul_comm W]
  exact mul_dvd_mul hj.lower hW
 have hx:F^(j+1)∣dx Δ:=keeps
  (pderiv_eq_zero_of_notMem_vars (fun he=>mem_vars_iff_degreeOf_ne_zero.mp he hfx)) ht
 have hz:F^j∣pathD d₀ Δ:=by
  cases j with
  | zero=>rw[pow_zero];exact one_dvd _
  | succ j=>exact derivative_order _ ht
 have hu':F^(j+1)∣U*Q:=by
  rw[←hu]
  exact dvd_sub (by rw[pow_succ'];exact mul_dvd_mul hf hz)
   (dvd_mul_of_dvd_right hx _)
 have hv':F^(j+1)∣V*Q:=by
  rw[←hv]
  exact dvd_sub (by rw[pow_succ];exact mul_dvd_mul hz hb)
   (dvd_mul_of_dvd_left hx _)
 obtain⟨Q₀,hQ,hQ₀⟩:=hj
 have h₀ (S:Script) (hs:F^(j+1)∣S*Q):F∣S:=by
  rw[hQ,pow_succ,mul_left_comm S] at hs
  exact(hF.dvd_or_dvd ((mul_dvd_mul_iff_left (pow_ne_zero j hF.ne_zero)).mp hs)).resolve_right hQ₀
 exact⟨h₀ U hu',h₀ V hv'⟩
theorem residue_bound[CharP E 2130706433]
  (ha:active A 1)(han:A≠0)
  (hd:Δ≠0)(hd':Δ=W*Q)(he:Δ=B^2-A*C₀)
  (hu:A*pathD d₀ Δ-B*dx Δ=U*Q)
  (hv:pathD d₀ Δ*B-dx Δ*C₀=V*Q)
  (hmin:∀F:Script,Prime F→F∣W→F∣U→F∣V→False)
  (hq:W∣Q)(hdeg:W.degreeOf 2<Q.degreeOf 2)
  (hΔ:Δ.weightedTotalDegree Fin.val≤2*u-6)(h₀:7≤u):
  A.weightedTotalDegree Fin.val=0∨W.weightedTotalDegree Fin.val≤u-5:=by
 by_cases hA:A.degreeOf 1=0
 · left
   exact univariate_degree (by
    intro i hi
    have hi':=ha i hi
    by_contra hh
    have h₁:i=1:=by omega
    exact mem_vars_iff_degreeOf_ne_zero.mp hi (h₁.symm ▸ hA))
 right
 by_contra! hw
 obtain⟨F,hF,hf,hfn⟩:=first_prime hA
 have hfx:F.degreeOf 2=0:=by
  have hx:A.degreeOf 2=0:=by
   by_contra h
   have:=ha 2 (mem_vars_iff_degreeOf_ne_zero.mpr h)
   contradiction
  exact Nat.eq_zero_of_le_zero ((axis_le hf han 2).trans hx.le)
 obtain⟨T,hT⟩:=hq
 have hwq:W*Q≠0:=hd' ▸ hd
 have hW:=left_ne_zero_of_mul hwq
 have hQ:=right_ne_zero_of_mul hwq
 have ht:T≠0:=right_ne_zero_of_mul (show W*T≠0 by rwa[←hT])
 rw[hd',weightedTotalDegree_mul _ _ _ hW hQ,hT,weightedTotalDegree_mul _ _ _ hW ht] at hΔ
 rw[hT,degreeOf_mul_eq hW ht] at hdeg
 have hc:T.weightedTotalDegree Fin.val≤2:=by omega
 have hx:T.degreeOf 2=1:=by have:=val_bound T;omega
 have hdx:dx T≠0:=partial_drop (by omega) (by omega)
 have hs:¬F∣dx T:=by
  intro hf'
  have hh:(dx T).weightedTotalDegree Fin.val≤0:=
   Finset.sup_le_iff.mpr ((show WeightCap Fin.val 2 T from Finset.sup_le_iff.mp hc).pd 2)
  have h₁:=val_axis (dx T) 1
  change 1*_≤_ at h₁
  have:=axis_le hf' hdx 1
  omega
 have hy:W^2*T=B^2-A*C₀:=by rw[pow_two,mul_assoc,←hT,←hd',he]
 have hm:=odd_residue hF hfx hf hx.le hs hy
 obtain⟨h₁,h₂⟩:=incompatible hF hfx hf hm hd hd' he hu hv
 exact hmin F hF hm h₁ h₂
end Flux18
end Aster71.Plane
end
end
section
/-! Refining the weighted degree by the X₂-degree resolves ties in a square. -/
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck Gauge Pool MvPolynomial Koala73.Geometry Koala73.Loom
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H G A B C₀ Δ P Q U V W:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
 {a b c i j m n t u:ℕ}{x y z w:Φ}
local notation "pd" => MvPolynomial.pderiv
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
namespace Flux18
variable{F J K L M N:MvPolynomial Coord E}
local notation "Script" => MvPolynomial Coord E
local notation "Z" => base φ 2
def bias(i:Coord):ℕ:=16*i.val+if i=2 then 1 else 0
theorem bias_eq(ν:Coord →₀ ℕ):
  Finsupp.weight bias ν=16*Finsupp.weight Fin.val ν+ν 2:=by
 rw[Finsupp.weight_eq_sum,Finsupp.weight_eq_sum]
 simp[Fin.sum_univ_succ,bias,smul_eq_mul]
 omega
theorem bias_low(P:Script):
  16*P.weightedTotalDegree Fin.val≤P.weightedTotalDegree bias:=by
 by_cases h:P=0
 · simp[h,weightedTotalDegree]
 obtain⟨ν,hν,he⟩:=P.support.exists_mem_eq_sup (support_nonempty.mpr h)
  (Finsupp.weight Fin.val)
 rw[weightedTotalDegree,he]
 have:=highest bias P ν hν
 rw[bias_eq] at this
 omega
theorem bias_high(P:Script):
  P.weightedTotalDegree bias≤16*P.weightedTotalDegree Fin.val+P.degreeOf 2:=by
 refine cap_equiv.mpr fun ν hν=> ?_
 rw[bias_eq]
 exact Nat.add_le_add (Nat.mul_le_mul_left _ (highest Fin.val P ν hν))
  (le_degreeOf_of_mem_support _ hν)
theorem bias_linear(hx:P.degreeOf 2=1)(hp:P.weightedTotalDegree Fin.val≤2):
  P.weightedTotalDegree bias=33:=by
 have hu:=bias_high P
 have hn:P≠0:=fun h=>by rw[h,degreeOf_zero] at hx;omega
 obtain⟨ν,hν,he⟩:=P.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun μ=>μ 2)
 rw[degreeOf_eq_sup,he] at hx hu
 have hm:=highest bias P ν hν
 rw[bias_eq] at hm
 have hs:Finsupp.weight Fin.val ν=ν 1+2*ν 2+3*ν 3:=by
  rw[Finsupp.weight_eq_sum]
  simp[Fin.sum_univ_succ,smul_eq_mul]
  omega
 omega
theorem bias_strict(hn:Q.weightedTotalDegree bias<P.weightedTotalDegree bias):
  P.weightedTotalDegree bias=(P+Q).weightedTotalDegree bias:=by
 have hu:(P+Q-Q).weightedTotalDegree bias≤ max ((P+Q).weightedTotalDegree bias)
   (Q.weightedTotalDegree bias):=
  cap_equiv.mpr ((cap_equiv.mp (le_max_left _ _)).sub (cap_equiv.mp (le_max_right _ _)))
 rw[add_sub_cancel_right] at hu
 exact le_antisymm ((le_max_iff.mp hu).resolve_right hn.not_ge)
  (cap_equiv.mpr ((cap_equiv.mp le_rfl).add (cap_equiv.mp hn.le)))
theorem square_bias(hA:A.weightedTotalDegree Fin.val=0)(hc:WeightCap Fin.val u C₀)
  (hB:W^2*P=B^2-A*C₀)(hn:W≠0)(h₀:7≤u)(hx:P.degreeOf 2=1)
  (hP:P.weightedTotalDegree Fin.val≤2):
  W.weightedTotalDegree Fin.val≤u-5:=by
 by_contra! hw
 have hp:P≠0:=fun h=>by rw[h,degreeOf_zero] at hx;omega
 have hh:(W^2*P).weightedTotalDegree bias=2*W.weightedTotalDegree bias+33:=by
  rw[weightedTotalDegree_mul _ _ _ (pow_ne_zero 2 hn) hp,pow_two,
   weightedTotalDegree_mul _ _ _ hn hn,bias_linear hx hP,two_mul]
 have hz:(A*C₀).weightedTotalDegree bias<(W^2*P).weightedTotalDegree bias:=by
  have ha:A.weightedTotalDegree bias≤0:=by
   have:=bias_high A
   have:=val_bound A
   omega
  have hc':=bias_high C₀
  have h₁:=val_bound C₀
  have h₂:C₀.weightedTotalDegree Fin.val≤u:=cap_equiv.mpr hc
  have ht:=bias_low W
  apply lt_of_le_of_lt (show(A*C₀).weightedTotalDegree bias≤0+C₀.weightedTotalDegree bias from
   cap_equiv.mpr ((cap_equiv.mp ha).mul (cap_equiv.mp le_rfl)))
  omega
 have he:=bias_strict hz
 rw[show W^2*P+A*C₀=B^2 by rw[hB,sub_add_cancel],hh] at he
 by_cases hb:B=0
 · simp[hb,weightedTotalDegree] at he
 rw[pow_two B,weightedTotalDegree_mul bias B B hb hb] at he
 omega
theorem improved_cost[CharP E 2130706433]
  (ha:active A 1)(han:A≠0)(hc:WeightCap Fin.val u C₀)
  (hd:Δ≠0)(hd':Δ=W*Q)(he:Δ=B^2-A*C₀)
  (hu:A*pathD d₀ Δ-B*pd 2 Δ=U*Q)
  (hv:pathD d₀ Δ*B-pd 2 Δ*C₀=V*Q)
  (hmin:∀F:Script,Prime F→F∣W→F∣U→F∣V→False)
  (hq:W∣Q)(hdeg:W.degreeOf 2<Q.degreeOf 2)
  (hΔ:Δ.weightedTotalDegree Fin.val≤2*u-6)(h₀:7≤u):
  W.weightedTotalDegree Fin.val≤u-5:=by
 rcases residue_bound ha han hd hd' he hu hv hmin hq hdeg hΔ h₀ with hA|hA
 · by_contra! hw
   obtain⟨T,hT⟩:=hq
   have hwq:W*Q≠0:=hd' ▸ hd
   have hW:=left_ne_zero_of_mul hwq
   have hQ:=right_ne_zero_of_mul hwq
   have ht:T≠0:=right_ne_zero_of_mul (show W*T≠0 by rwa[←hT])
   rw[hd',weightedTotalDegree_mul _ _ _ hW hQ,hT,weightedTotalDegree_mul _ _ _ hW ht] at hΔ
   rw[hT,degreeOf_mul_eq hW ht] at hdeg
   have h₁:T.weightedTotalDegree Fin.val≤2:=by omega
   have hx:T.degreeOf 2=1:=by have:=val_bound T;omega
   have hy:W^2*T=B^2-A*C₀:=by rw[pow_two,mul_assoc,←hT,←hd',he]
   exact hw.not_ge (square_bias hA hc hy hW h₀ hx h₁)
 exact hA
end Flux18
end Aster71.Plane
end
end
section
/-! Improved speed of a quadratic chart with a small stationary generator. -/
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck Gauge Pool MvPolynomial Koala73.Geometry Koala73.Loom
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {φ : MvPolynomial Coord E →ₐ[E] Φ} {H G A B C₀ Δ P Q U V W : MvPolynomial Coord E}
  {d₀ : Derivation ℤ E E} {δ : Derivation ℤ Φ Φ}
  {a b c i j m n t u : ℕ} {x y z w : Φ}
local notation "pd" => MvPolynomial.pderiv
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
namespace Flux18
variable {F J K L M N : MvPolynomial Coord E}
local notation "Script" => MvPolynomial Coord E
local notation "Z" => base φ 2

variable {v : ℕ}
def discr (H : Script) := middle H ^ 2 - pd 3 (pd 3 H)*rootPart H

theorem how_active [CharP E 2130706433]
    (ha : active (pd 3 (pd 3 H)) 1) (hb : H.totalDegree ≤ 39) :
    active (middle H) 2 ∧ active (rootPart H) 2 := by
  obtain ⟨h₄,h₅,h₆⟩ := quad_ranges (WeightCap.of_total hb) (by decide)
  have hb' : active (middle H) 2 := by
    apply derivative_axis (lt_of_le_of_lt ((degreeOf_le_totalDegree _ _).trans (total_of_cap h₅)) (by decide))
    rw [middle,map_sub,pderiv_mul,ha.silent (show (1:Coord)<3 by decide)]
    simp
  refine ⟨hb',derivative_axis (lt_of_le_of_lt
    ((degreeOf_le_totalDegree _ _).trans (total_of_cap h₆)) (by decide)) ?_⟩
  simp only [rootPart,map_sub,map_add,pderiv_mul,hb'.silent (show (2:Coord)<3 by decide),
    ha.silent (show (1:Coord)<3 by decide),pderiv_X_self]
  unfold middle
  ring

theorem disc_bound {w : Coord → ℕ} (hw : WeightCap w b H) (hh : 2*w 3≤b) :
    WeightCap w (2*b-2*w 3) (discr H) := by
  obtain ⟨ha,hb,hc⟩ := quad_ranges hw hh
  exact ((hb.pow 2).mono (by omega)).sub ((ha.mul hc).mono (by omega))

theorem package [CharP E 2130706433] (hp : Banner.principal φ H) (hφ : Fractions φ.toRingHom)
    (hH : φ (pd 3 H) ≠ 0) (hd : H.degreeOf 3 = 2) (ha₀ : pd 3 (pd 3 H) ≠ 0)
    (ha : active (pd 3 (pd 3 H)) 1) (hb : H.totalDegree ≤ b) (hl : 2≤b) (hu : b≤39) :
    Frame φ H (pd 3 H) (pd 3 (pd 3 H)) (middle H) (discr H) ∧
    Size (pd 3 (pd 3 H)) (middle H) (discr H) b ∧
    discr H=(pd 3 H)^2-pd 3 (pd 3 H)*(H+H) := by
  have he : discr H=(pd 3 H)^2-pd 3 (pd 3 H)*(H+H) := by unfold discr rootPart middle;ring
  have hh : φ H=0 := (hp _).mpr dvd_rfl
  have he' : φ (pd 3 H)^2=φ (discr H) := by rw [he,map_sub,map_pow,map_mul,map_add,hh];ring
  have hg : (pd 3 H).degreeOf 3 = 1 := by
    have := degree_if_partial ha₀
    have := degreeOf_pderiv_le_sub_one 3 H
    omega
  obtain ⟨hB,hC⟩ := how_active ha (hb.trans hu)
  have hAn := low_ne hp hH (ha.weaken (by decide : (1:Coord)≤2)) ha₀
  have hΔ := low_sub (low_pow hB 2) (low_mul (ha.weaken (by decide)) hC)
  obtain ⟨ha₁,hb₁,hc₁⟩ := quad_ranges (WeightCap.of_total hb) (show 2*1≤b by omega)
  have hd₁ : (pd 3 (pd 3 H)).totalDegree≤b-2 := total_of_cap ha₁
  have hd₂ : (middle H).totalDegree≤b-1 := total_of_cap hb₁
  have hd₃ : (discr H).totalDegree≤2*b-2 := total_of_cap (disc_bound (WeightCap.of_total hb) hl)
  exact ⟨⟨hp,hφ,hH,hd,hg,hH,ha,hAn,hB,hΔ,he',by unfold middle;ring⟩,
    ⟨by omega,by omega,by omega⟩,he⟩

theorem cost_gap (hΔ : Δ=W*Q) (hn : Δ≠0) (hd : W∣Q)
    (hg : W.degreeOf 2 < Q.degreeOf 2)
    (h₀ : Δ.totalDegree ≤ 2*b-2)
    (h₁ : Δ.weightedTotalDegree Fin.val ≤ 2*u-6)
    (hs : 6 ≤ u) (he : v=1 ∨ v=2 ∧ Δ.degreeOf 2%2=0) :
    W.totalDegree≤b-2 ∧ W.weightedTotalDegree Fin.val≤u-3-v := by
  obtain ⟨P,hP⟩ := hd
  rw [hΔ] at hn h₀ h₁ he
  have hW := left_ne_zero_of_mul hn
  have hQ := right_ne_zero_of_mul hn
  rw [hP] at hQ
  have hR := right_ne_zero_of_mul hQ
  have hQ' := right_ne_zero_of_mul hn
  rw [degreeOf_mul_eq hW hQ',hP,degreeOf_mul_eq hW hR] at he
  rw [hP,degreeOf_mul_eq hW hR] at hg
  rw [totalDegree_mul_of_isDomain hW hQ',hP,totalDegree_mul_of_isDomain hW hR] at h₀
  rw [weightedTotalDegree_mul _ _ _ hW hQ',hP,weightedTotalDegree_mul _ _ _ hW hR] at h₁
  have := degreeOf_le_totalDegree P 2
  have := val_bound P
  omega

theorem quick [CharP E 2130706433] [CharP Φ 2130706433]
    (hp : Banner.principal φ H) (hφ : Fractions φ.toRingHom)
    (hH : φ (pd 3 H) ≠ 0) (hd : H.degreeOf 3 = 2) (ha₀ : pd 3 (pd 3 H) ≠ 0)
    (ha : active (pd 3 (pd 3 H)) 1) (hb : H.totalDegree ≤ b) (hl : 8≤b) (hh : b≤39)
    (hw : WeightCap Fin.val u H) (hs : 6≤u)
    (hf : Flow φ d₀ δ) (hz : δ z=0) (ht : Transcendental Z z)
    (hx : axis φ 2∈IntermediateField.adjoin Z {z})
    (hr : Ribbon φ (fun _=>1) z m t) (hm : 0<m) (ht₀ : 12*b*t<2130706433)
    (he : v=1 ∨ v=2 ∧ ((discr H).degreeOf 2%2=0 ∨ 7≤u)) :
    ∃ R V, Quick d₀ H R V (2*b-4) (2*u-8-v) := by
  obtain ⟨h,s,heq⟩ := package hp hφ hH hd ha₀ ha hb (by omega) hh
  obtain ⟨W,Q,U,V,hW,hu,hv,hwq,hsharp⟩ := h.peel_acceleration s hf hz ht hx hr hm ht₀ (C₀:=rootPart H) rfl
  let A₀ := pd 3 (pd 3 H)
  let B₀ := middle H
  let Δ₀ := discr H
  have hn : discr H≠0 := fun e => pow_ne_zero 2 hH (h.sq.trans (by rw [e,map_zero]))
  have hn' : W*Q≠0 := hW ▸ hn
  have hl' : active (W*Q) 2 := hW ▸ h.disc
  have hdeg := hf.half hp hφ hH hz ht hx hH hl' (W:=1)
    (kept_iff.mp WeightCap.one) one_ne_zero (h.sq.trans (congrArg φ hW))
    (quadratic_out hp hd h.linear) (by rwa [mul_one])
  have hdeg' : 1≤Δ₀.degreeOf 2 := by
    unfold Δ₀
    rw [hW,degreeOf_mul_eq (left_ne_zero_of_mul hn') (right_ne_zero_of_mul hn')]
    omega
  have h₀ : Δ₀.totalDegree≤2*b-2 :=
    total_of_cap (disc_bound (WeightCap.of_total hb) (by change 2*1≤b;omega))
  have h₁ : Δ₀.weightedTotalDegree Fin.val≤2*u-6 :=
    Finset.sup_le_iff.mpr (disc_bound hw hs)
  have hvv : v≤2 := by omega
  obtain ⟨hWb,hWu⟩ : W.totalDegree≤b-2 ∧ W.weightedTotalDegree Fin.val≤u-3-v := by
    rcases he with he|⟨he,he' | he'⟩
    · exact cost_gap hW hn hwq hdeg h₀ h₁ hs (Or.inl he)
    · exact cost_gap hW hn hwq hdeg h₀ h₁ hs (Or.inr ⟨he,he'⟩)
    have hwb := (cost_gap hW hn hwq hdeg h₀ h₁ hs (v:=1) (Or.inl rfl)).1
    have hwu := improved_cost h.coeff ha₀ (quad_ranges hw hs).2.2 hn hW rfl hu hv hsharp hwq hdeg h₁ he'
    exact ⟨hwb,by omega⟩
  let L := 2*A₀*(W*1)
  let N := numerator d₀ A₀ B₀ 1 W U V
  have hL : active L 2 := low_mul
    (low_mul low_two (h.coeff.weaken (by decide))) (by rw [mul_one]; exact (low_factor hl' hn').1)
  have he' : Δ₀=W*(1*Q) := by rw [one_mul];exact hW
  have hu' : U*(1*Q)=A₀*pathD d₀ Δ₀-B₀*pd 2 Δ₀ := by rw [one_mul];exact hu.symm
  have hv' : Q*V=pathD d₀ Δ₀*B₀-pd 2 Δ₀*rootPart H := by rw [mul_comm];exact hv.symm
  have hm' : φ N=φ L*δ (φ TT) :=
    hf.velocity7 h.coeff h.coeffnz h.mid h.disc h.sq h.form h.nz rfl he' hu' hv'
  refine ⟨L,N,hL,?_,?_,rapid_nonzero he' heq,rapid_contact hp hH hf hm'⟩
  · obtain ⟨ha₁,hb₁,hc₁⟩ := quad_ranges (WeightCap.of_total hb) (show 2*1≤b by omega)
    have ha' : WeightCap (fun _=>1) (b-2) (W*1) := by rw [mul_one];exact WeightCap.of_total hWb
    exact fast_size he' hn hu' hv' ha₁ hb₁ hc₁ ha'
      (by change 2*1≤b;omega) (by decide : 1+0=1)
      (by change b-2+(b-2*1)+0≤_;omega) (by change 1≤_;omega)
      (by rw [weighed_singleton]; exact hdeg'.trans (degreeOf_le_totalDegree Δ₀ 2)) (after_one 3)
  obtain ⟨ha₁,hb₁,hc₁⟩ := quad_ranges hw hs
  have ha' : WeightCap Fin.val (u-3-v) (W*1) := by rw [mul_one];exact Finset.sup_le_iff.mp hWu
  exact fast_size he' hn hu' hv' ha₁ hb₁ hc₁ ha' hs (by decide : (2:Coord).val+1=(3:Coord).val)
    (by change u-3-v+(u-6)+1≤_;omega) (Nat.zero_le _)
    (by have := val_bound Δ₀; change 2≤_;omega) (after_index 3)

end Flux18
end Aster71.Plane
end
end
section
/-! A bounded criterion for a fast quadratic motion or two independent vectors. -/
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck Gauge Pool MvPolynomial Koala73.Geometry Koala73.Loom
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H G A B C₀ Δ P Q U V W:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
 {a b c i j m n t u:ℕ}{x y z w:Φ}
local notation "pd" => MvPolynomial.pderiv
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
namespace Flux18
variable{F J K L M N:MvPolynomial Coord E}
local notation "Script" => MvPolynomial Coord E
local notation "Z" => base φ 2
theorem second_ne_zero[CharP E 2130706433](hd:H.degreeOf 3=2):pd 3 (pd 3 H)≠0:=by
 intro h
 have hb:H.degreeOf 3≤1:=by
  rw[degreeOf_le_iff]
  intro m hm
  by_contra! he
  have hu:=le_degreeOf_of_mem_support 3 hm
  have h₁:Finsupp.single 3 1≤ m:=
   Finsupp.single_le_iff.mpr (by omega)
  obtain⟨ν,rfl⟩:=exists_add_of_le h₁
  simp only[Finsupp.add_apply,Finsupp.single_eq_same] at hu he
  have h₂:Finsupp.single 3 1≤ν:=
   Finsupp.single_le_iff.mpr (by omega)
  obtain⟨ν,rfl⟩:=exists_add_of_le h₂
  simp only[Finsupp.add_apply,Finsupp.single_eq_same] at hu he
  have hz:ν 3=0:=by omega
  have hv:=congrArg (fun F:Script=>F.coeff ν) h
  change (pd 3 (pd 3 H)).coeff ν=_ at hv
  rw[coeff_pderiv,coeff_pderiv] at hv
  have hv':(2:E)≠0:=by
   rw[show(2:E)=(↑(2:ℕ)) by norm_num,Ne,CharP.cast_eq_zero_iff E 2130706433]
   decide
  have hv₀:H.coeff (ν+Finsupp.single 3 1+Finsupp.single 3 1)≠0:=
   mem_support_iff.mp (by simpa only[add_comm,add_left_comm,add_assoc] using hm)
  exact(mul_ne_zero hv₀ hv') (by simpa[hz,one_add_one_eq_two] using hv)
 omega
theorem speed[CharP E 2130706433][CharP Φ 2130706433]
  (hp:Banner.principal φ H)(hφ:Fractions φ.toRingHom)
  (hH:φ (pd 3 H)≠0)(hd:H.degreeOf 3=2)
  (hb:H.totalDegree≤b)(hl:8≤b)(hh:b≤39)
  (hw:WeightCap Fin.val u H)(hs:7≤u)
  (hf:Flow φ d₀ δ)(hz:δ z=0)(ht:Transcendental Z z)
  (hx:axis φ 2∈IntermediateField.adjoin Z {z})
  (hr:Ribbon φ (fun _=>1) z m t)(hm:0<m)(ht₀:12*b*t<2130706433):
  ∃R V,Quick d₀ H R V (2*b-4) (2*u-10):=by
 obtain⟨c,_,hc⟩:=Slope18.affine_cost hp (Slope18.affine_integral hf ht hz hx)
 rw[hd] at hc
 have ha:active (pd 3 (pd 3 H)) 1:=by
  have cap:WeightCap (Slope18.scale (c+3)) ((c+3)*2) H:=cap_equiv.mp hc
  have cap₀:WeightCap (Slope18.scale (c+3)) 0 (pd 3 (pd 3 H)):=
   ((cap.pd 3).pd 3).mono (by simp[Slope18.scale];omega)
  intro i hi
  obtain⟨ν,hν,hi⟩:=(mem_vars_iff_mem_support i).mp hi
  have hv:=cap₀ ν hν
  rw[Slope18.scale_eq] at hv
  have hi':=Finsupp.mem_support_iff.mp hi
  by_contra hg
  have:i=2∨i=3:=by omega
  rcases this with rfl|rfl
  · omega
  rw[add_mul] at hv
  omega
 have hv:=quick hp hφ hH hd (second_ne_zero hd) ha hb hl hh hw (by omega) hf hz ht hx hr hm ht₀
  (v:=2) (.inr ⟨rfl,.inr hs⟩)
 rwa[show 2*u-8-2=2*u-10 by omega] at hv
def BoundedDouble(φ:Script →ₐ[E] Φ)(δ:Derivation ℤ Φ Φ)(b:ℕ):=
 ∀{z:Φ} {m t:ℕ},δ z=0→Transcendental (base φ 2) z→Ribbon φ (fun _=>1) z m t →
  0<m→12*b*t<2130706433 →
  ∃v:Fin 2→Φ,LinearIndependent (IntermediateField.adjoin (base φ 2) {z}) v
theorem speed_or_double[CharP E 2130706433][CharP Φ 2130706433]
  (hp:Banner.principal φ H)(hφ:Fractions φ.toRingHom)
  (hn:φ (pd 3 H)≠0)(hd:Follows φ H d₀ δ)(hdeg:H.degreeOf 3=2)
  (hb:H.totalDegree≤b)(hl:8≤b)(hh:b≤39)
  (hw:WeightCap Fin.val u H)(hs:7≤u):
  (∃R V,Quick d₀ H R V (2*b-4) (2*u-10))∨BoundedDouble φ δ b:=by
 by_cases hq:∃R V,Quick d₀ H R V (2*b-4) (2*u-10)
 · exact .inl hq
 right
 intro z m t hz ht hr hm ht₀
 obtain⟨D,hD,hf⟩:=has_flow hd hn
 refine⟨fun i=>if i=0 then axis φ 2 else 1,linearIndependent_fin2.mpr ?_⟩
 simp only[one_ne_zero,↓reduceIte]
 refine⟨one_ne_zero,fun a ha=>hq (speed hp hφ hn hdeg hb hl hh hw hs hD (hf _ hz) ht ?_ hr hm ht₀)⟩
 rw[←ha,Algebra.smul_def,mul_one]
 exact a.property
end Flux18
end Aster71.Plane
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3000000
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
open Lane18
variable{I₀:Finset K}{row:Lane18}{loss:ℕ}{o:Tiers}
namespace Angular18
open Deck
variable{δ₀:Derivation ℤ Φ Φ}
def screenRate(b u:ℕ):=118023^2*Tests.mv b u (originRate b u) (b-2) (u-6)
theorem screen_rate(b u:ℕ):(screenRate b u:ℚ)=720*mid_slice b u (b-2) (u-6):=by
 rw[screenRate,Nat.cast_mul,Tests.mv_eq (show 33*vRate u≤originRate b u from le_max_left ..),Layers.mid_slice]
 push_cast
 ring
theorem regular{J:K→ Coord→E}{P G:MvPolynomial Coord E}
  (hc:Grant18 b u m p 0)(h:Full fam J P b u I₀)(g:MidSetup fam J)
  (hn:n<I₀.card)(hcost:720*m+screenRate b u≤720*n)
  (hf:G∈flat.frame E (b-2) (u-6))(hd:¬ P∣G):
  0+1000000*(p+4)<(visible P G J I₀).card:=by
 have hs:=h.mid_singular g
 let T:=(clearSet P J I₀).filter fun z=>eval (J z) G=0
 have ht:(T.card:ℚ)≤ mid_slice b u (b-2) (u-6):=by
  rcases T.eq_empty_or_nonempty with he|he
  · rw[he,card_empty,Nat.cast_zero]
    exact mid_slice_pos h.low h.small _ _
  have sub:T⊆I₀:=(filter_subset _ _).trans (filter_subset _ _)
  exact(h.restrict sub he).mid_intersection g hf hd (fun z hz=>(mem_filter.mp hz).2)
 have hv:(T.card:ℚ)+(visible P G J I₀).card=(clearSet P J I₀).card:=by
  exact_mod_cast card_filter_add_card_filter_not (s:=clearSet P J I₀)
   (fun z=>eval (J z) G=0)
 have he:((I₀.filter (fun z=>eval (J z) (pderiv 3 P)=0)).card:ℚ) +
   (clearSet P J I₀).card=I₀.card:=by
  exact_mod_cast card_filter_add_card_filter_not (s:=I₀)
   (fun z=>eval (J z) (pderiv 3 P)=0)
 have hq:720*(↑(0+1000000*(p+4):ℕ):ℚ)+(rate18 b u:ℚ)≤720*m:=by exact_mod_cast hc.fees
 have hw:720*(m:ℚ)+(screenRate b u:ℚ)≤720*n:=by exact_mod_cast hcost
 rw[ncU8] at hq
 rw[screen_rate] at hw
 unfold Layers.mid_discard at hs
 apply(Nat.cast_lt (α:=ℚ)).mp
 linarith only[hs,he,hq,ht,hv,hw,(Nat.cast_lt.mpr hn:(n:ℚ)<I₀.card)]
end Angular18
end Aster71.Swell
end
end
section
/-! A weighted guard obtained from the two independent vectors alternative. -/
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck Gauge Pool MvPolynomial Koala73.Geometry Koala73.Loom
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H G A B C₀ Δ P Q U V W:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
 {a b c i j m n t u:ℕ}{x y z w:Φ}
local notation "pd" => MvPolynomial.pderiv
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
namespace Flux18
variable{F J K L M N:MvPolynomial Coord E}
local notation "Script" => MvPolynomial Coord E
local notation "Z" => base φ 2
variable{r k l p:ℕ}{h:Polynomial Φ}
def Safe(φ:Script →ₐ[E] Φ)(δ:Derivation ℤ Φ Φ)(q:ℕ):=
 ∀{a w l n k:ℕ} {h:Polynomial Φ},a≤4000000→ q*n<6*2*(k+1) →
   h≠0→h∈Banner.roof φ l a w (n+1)→Guarded E δ h k
theorem BoundedDouble.guard[CharP Φ 2130706433](hp:Banner.principal φ H)
  (hφ:Fractions φ.toRingHom)(hn:φ (pd 3 H)≠0)
  (hd:Follows φ H d₀ δ)(hb:H.totalDegree≤b)(hh:b≤39)
  (hm:BoundedDouble φ δ b):Safe φ δ (Banner.width H):=by
 intro a w l n k h ha hu hne hr f hf he hk i
 have hv:H.totalDegree<2130706433:=by omega
 have ht:12*b*a<2130706433:=
  lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ hh) ha) (by decide)
 have ht₀:H.totalDegree*a<2130706433:=lt_of_le_of_lt (Nat.mul_le_mul_right a (by omega:H.totalDegree≤12*b)) ht
 have hz:δ (f.coeff i)=0:=by rw[←coeffDer_coeff,he,Polynomial.coeff_zero]
 refine constant_of_fixed hp hφ hn hd hv (ribbon_total hφ hne hf hr i) (copies_pos hf) ht₀ ?_ hz
 by_contra hx
 obtain⟨v,hi⟩:=hm hz hx (ribbon_total hφ hne hf hr i) (copies_pos hf) ht
 have hc:Cut φ 2 Banner.scale (Banner.width H):=
  make_cut (by decide) (by decide) (by decide) (Koala73.Loom.cap_equiv.mp le_rfl)
   ((hp H).mpr (dvd_refl _)) hn
 have hw:=hc.width_bound hφ (ribbon_factor hφ hne hf (last_cap hr) i) (trans_block hx hi)
 change 2*copies h f*(2*3)≤_ at hw
 rw[show 2*copies h f*(2*3)=6*2*copies h f by ring] at hw
 exact hu.not_ge ((Nat.mul_le_mul_left (6*2) hk).trans hw)
theorem speed_or_guard[CharP E 2130706433][CharP Φ 2130706433]
  (hp:Banner.principal φ H)(hφ:Fractions φ.toRingHom)
  (hn:φ (pd 3 H)≠0)(hd:Follows φ H d₀ δ)(hdeg:H.degreeOf 3=2)
  (hb:H.totalDegree≤b)(hl:8≤b)(hh:b≤39)
  (hw:WeightCap Fin.val u H)(hs:7≤u):
  (∃R V,Quick d₀ H R V (2*b-4) (2*u-10))∨Safe φ δ (Banner.width H):=
 (speed_or_double hp hφ hn hd hdeg hb hl hh hw hs).imp_right
  (BoundedDouble.guard hp hφ hn hd hb hh)
end Flux18
end Aster71.Plane
end
end
section
/-! A screened motion for quadratic interpolation. -/
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3000000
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
 {μ:I→ℕ}{J:Finset I}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Lane18
variable{I₀:Finset K}{row:Lane18}{loss:ℕ}{o:Tiers}
open Deck
namespace Flux18
variable{δ₀:Derivation ℤ Φ Φ}
 {P:MvPolynomial Coord E}{J₀:K→ Coord→E}
local notation "G₂" => pderiv 3 (pderiv 3 P)
local notation "screen" => visible P G₂ J₀ I₀
theorem screening(hp:Full fam J₀ P b u I₀)(hdg:P.degreeOf 3=2):
  G₂∈flat.frame E (b-2) (u-6)∧ ¬ P∣G₂:=by
 have hw:WeightCap Fin.val u P:=Finset.sup_le_iff.mp hp.index.le
 constructor
 · rw[flat.mem_frame,flat_standard.first,flat_standard.second]
   exact⟨(((WeightCap.of_total hp.degree.le).pd 3).pd 3).mono
    (by change b-1-1≤b-2;omega),((hw.pd 3).pd 3).mono (by change u-3-3≤u-6;omega)⟩
 have hn:=Plane.Flux18.second_ne_zero hdg
 rintro ⟨Q,hQ⟩
 have hv:P*Q≠0:=hQ ▸ hn
 have h₁:=degreeOf_pderiv_le_sub_one 3 (pderiv 3 P)
 have h₂:=degreeOf_pderiv_le_sub_one 3 P
 rw[hQ,degreeOf_mul_eq (left_ne_zero_of_mul hv) (right_ne_zero_of_mul hv)] at h₁
 omega
end Flux18
end Aster71.Swell
end
end
section
/-! Pad only the speed upper bounds. The screening budget and all
coefficient counts use the actual b and u. -/
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3000000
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
 {μ:I→ℕ}{J:Finset I}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Lane18
variable{I₀:Finset K}{row:Lane18}{loss:ℕ}{o:Tiers}
open Deck
namespace Padded18
variable{δ₀:Derivation ℤ Φ Φ}
 {P:MvPolynomial Coord E}{J₀:K→ Coord→E}
local notation "G₂" => pderiv 3 (pderiv 3 P)
local notation "screen" => visible P G₂ J₀ I₀
theorem run_or_guard
  (hp:Full fam J₀ P b u I₀)(g:MidConcrete k fam J₀)
  (hφ:principal φ P)(hf:Fractions φ.toRingHom)
  (hd:Follows φ P g.d δ₀)(hdg:P.degreeOf 3=2)
  (hh:b≤39):
  Runs18 P g.d J₀ screen (2*max b 8-4) (2*max u 7-10)∨Plane.Flux18.Safe φ δ₀ (width P):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hn:φ (pderiv 3 P)≠0:=fun h=>
  partial_out hp.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp h))
 have hw:WeightCap Fin.val u P:=Finset.sup_le_iff.mp hp.index.le
 rcases Plane.Flux18.speed_or_guard hφ hf hn hd hdg (b:=max b 8)
   (u:=max u 7) (hp.degree.le.trans (le_max_left ..)) (le_max_right ..) (by omega)
   (hw.mono (le_max_left ..)) (le_max_right ..) with ⟨R,V,hq⟩|h
 · have hs:screen⊆I₀:=(filter_subset _ _).trans (filter_subset _ _)
   exact .inl (Runs18.fast (g.jets_at (hs.trans hp.inside)) (fun z hz=>hp.vanishes z (hs hz))
    (fun _ hz=>(mem_filter.mp (mem_filter.mp hz).1).2) hq (fun _ hz=>(mem_filter.mp hz).2))
 exact .inr h
end Padded18
end Aster71.Swell
end
end
section
/-! The bounded multiplicity argument extends to 42 since
12 * 42 * 4000000 < 2130706433. Specializations of QuickBound18,
Flux18, FluxGuard18 and PaddedBridge18. -/
/-! Improved speed42 of a quadratic chart with a small stationary generator. -/
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck Gauge Pool MvPolynomial Koala73.Geometry Koala73.Loom
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {φ : MvPolynomial Coord E →ₐ[E] Φ} {H G A B C₀ Δ P Q U V W : MvPolynomial Coord E}
  {d₀ : Derivation ℤ E E} {δ : Derivation ℤ Φ Φ}
  {a b c i j m n t u : ℕ} {x y z w : Φ}
local notation "pd" => MvPolynomial.pderiv
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
namespace Flux18
variable {F J K L M N : MvPolynomial Coord E}
local notation "Script" => MvPolynomial Coord E
local notation "Z" => base φ 2

variable {v : ℕ}
theorem nob3 [CharP E 2130706433]
    (ha : active (pd 3 (pd 3 H)) 1) (hb : H.totalDegree ≤ 42) :
    active (middle H) 2 ∧ active (rootPart H) 2 := by
  obtain ⟨h₄,h₅,h₆⟩ := quad_ranges (WeightCap.of_total hb) (by decide)
  have hb' : active (middle H) 2 := by
    apply derivative_axis (lt_of_le_of_lt ((degreeOf_le_totalDegree _ _).trans (total_of_cap h₅)) (by decide))
    rw [middle,map_sub,pderiv_mul,ha.silent (show (1:Coord)<3 by decide)]
    simp
  refine ⟨hb',derivative_axis (lt_of_le_of_lt
    ((degreeOf_le_totalDegree _ _).trans (total_of_cap h₆)) (by decide)) ?_⟩
  simp only [rootPart,map_sub,map_add,pderiv_mul,hb'.silent (show (2:Coord)<3 by decide),
    ha.silent (show (1:Coord)<3 by decide),pderiv_X_self]
  unfold middle
  ring

theorem ns2i [CharP E 2130706433] (hp : Banner.principal φ H) (hφ : Fractions φ.toRingHom)
    (hH : φ (pd 3 H) ≠ 0) (hd : H.degreeOf 3 = 2) (ha₀ : pd 3 (pd 3 H) ≠ 0)
    (ha : active (pd 3 (pd 3 H)) 1) (hb : H.totalDegree ≤ b) (hl : 2≤b) (hu : b≤42) :
    Frame φ H (pd 3 H) (pd 3 (pd 3 H)) (middle H) (discr H) ∧
    Size (pd 3 (pd 3 H)) (middle H) (discr H) b ∧
    discr H=(pd 3 H)^2-pd 3 (pd 3 H)*(H+H) := by
  have he : discr H=(pd 3 H)^2-pd 3 (pd 3 H)*(H+H) := by unfold discr rootPart middle;ring
  have hh : φ H=0 := (hp _).mpr dvd_rfl
  have he' : φ (pd 3 H)^2=φ (discr H) := by rw [he,map_sub,map_pow,map_mul,map_add,hh];ring
  have hg : (pd 3 H).degreeOf 3 = 1 := by
    have := degree_if_partial ha₀
    have := degreeOf_pderiv_le_sub_one 3 H
    omega
  obtain ⟨hB,hC⟩ := nob3 ha (hb.trans hu)
  have hAn := low_ne hp hH (ha.weaken (by decide : (1:Coord)≤2)) ha₀
  have hΔ := low_sub (low_pow hB 2) (low_mul (ha.weaken (by decide)) hC)
  obtain ⟨ha₁,hb₁,hc₁⟩ := quad_ranges (WeightCap.of_total hb) (show 2*1≤b by omega)
  have hd₁ : (pd 3 (pd 3 H)).totalDegree≤b-2 := total_of_cap ha₁
  have hd₂ : (middle H).totalDegree≤b-1 := total_of_cap hb₁
  have hd₃ : (discr H).totalDegree≤2*b-2 := total_of_cap (disc_bound (WeightCap.of_total hb) hl)
  exact ⟨⟨hp,hφ,hH,hd,hg,hH,ha,hAn,hB,hΔ,he',by unfold middle;ring⟩,
    ⟨by omega,by omega,by omega⟩,he⟩

theorem nv91 [CharP E 2130706433] [CharP Φ 2130706433]
    (hp : Banner.principal φ H) (hφ : Fractions φ.toRingHom)
    (hH : φ (pd 3 H) ≠ 0) (hd : H.degreeOf 3 = 2) (ha₀ : pd 3 (pd 3 H) ≠ 0)
    (ha : active (pd 3 (pd 3 H)) 1) (hb : H.totalDegree ≤ b) (hl : 8≤b) (hh : b≤42)
    (hw : WeightCap Fin.val u H) (hs : 6≤u)
    (hf : Flow φ d₀ δ) (hz : δ z=0) (ht : Transcendental Z z)
    (hx : axis φ 2∈IntermediateField.adjoin Z {z})
    (hr : Ribbon φ (fun _=>1) z m t) (hm : 0<m) (ht₀ : 12*b*t<2130706433)
    (he : v=1 ∨ v=2 ∧ ((discr H).degreeOf 2%2=0 ∨ 7≤u)) :
    ∃ R V, Quick d₀ H R V (2*b-4) (2*u-8-v) := by
  obtain ⟨h,s,heq⟩ := ns2i hp hφ hH hd ha₀ ha hb (by omega) hh
  obtain ⟨W,Q,U,V,hW,hu,hv,hwq,hsharp⟩ := h.peel_acceleration s hf hz ht hx hr hm ht₀ (C₀:=rootPart H) rfl
  let A₀ := pd 3 (pd 3 H)
  let B₀ := middle H
  let Δ₀ := discr H
  have hn : discr H≠0 := fun e => pow_ne_zero 2 hH (h.sq.trans (by rw [e,map_zero]))
  have hn' : W*Q≠0 := hW ▸ hn
  have hl' : active (W*Q) 2 := hW ▸ h.disc
  have hdeg := hf.half hp hφ hH hz ht hx hH hl' (W:=1)
    (kept_iff.mp WeightCap.one) one_ne_zero (h.sq.trans (congrArg φ hW))
    (quadratic_out hp hd h.linear) (by rwa [mul_one])
  have hdeg' : 1≤Δ₀.degreeOf 2 := by
    unfold Δ₀
    rw [hW,degreeOf_mul_eq (left_ne_zero_of_mul hn') (right_ne_zero_of_mul hn')]
    omega
  have h₀ : Δ₀.totalDegree≤2*b-2 :=
    total_of_cap (disc_bound (WeightCap.of_total hb) (by change 2*1≤b;omega))
  have h₁ : Δ₀.weightedTotalDegree Fin.val≤2*u-6 :=
    Finset.sup_le_iff.mpr (disc_bound hw hs)
  have hvv : v≤2 := by omega
  obtain ⟨hWb,hWu⟩ : W.totalDegree≤b-2 ∧ W.weightedTotalDegree Fin.val≤u-3-v := by
    rcases he with he|⟨he,he' | he'⟩
    · exact cost_gap hW hn hwq hdeg h₀ h₁ hs (Or.inl he)
    · exact cost_gap hW hn hwq hdeg h₀ h₁ hs (Or.inr ⟨he,he'⟩)
    have hwb := (cost_gap hW hn hwq hdeg h₀ h₁ hs (v:=1) (Or.inl rfl)).1
    have hwu := improved_cost h.coeff ha₀ (quad_ranges hw hs).2.2 hn hW rfl hu hv hsharp hwq hdeg h₁ he'
    exact ⟨hwb,by omega⟩
  let L := 2*A₀*(W*1)
  let N := numerator d₀ A₀ B₀ 1 W U V
  have hL : active L 2 := low_mul
    (low_mul low_two (h.coeff.weaken (by decide))) (by rw [mul_one]; exact (low_factor hl' hn').1)
  have he' : Δ₀=W*(1*Q) := by rw [one_mul];exact hW
  have hu' : U*(1*Q)=A₀*pathD d₀ Δ₀-B₀*pd 2 Δ₀ := by rw [one_mul];exact hu.symm
  have hv' : Q*V=pathD d₀ Δ₀*B₀-pd 2 Δ₀*rootPart H := by rw [mul_comm];exact hv.symm
  have hm' : φ N=φ L*δ (φ TT) :=
    hf.velocity7 h.coeff h.coeffnz h.mid h.disc h.sq h.form h.nz rfl he' hu' hv'
  refine ⟨L,N,hL,?_,?_,rapid_nonzero he' heq,rapid_contact hp hH hf hm'⟩
  · obtain ⟨ha₁,hb₁,hc₁⟩ := quad_ranges (WeightCap.of_total hb) (show 2*1≤b by omega)
    have ha' : WeightCap (fun _=>1) (b-2) (W*1) := by rw [mul_one];exact WeightCap.of_total hWb
    exact fast_size he' hn hu' hv' ha₁ hb₁ hc₁ ha'
      (by change 2*1≤b;omega) (by decide : 1+0=1)
      (by change b-2+(b-2*1)+0≤_;omega) (by change 1≤_;omega)
      (by rw [weighed_singleton]; exact hdeg'.trans (degreeOf_le_totalDegree Δ₀ 2)) (after_one 3)
  obtain ⟨ha₁,hb₁,hc₁⟩ := quad_ranges hw hs
  have ha' : WeightCap Fin.val (u-3-v) (W*1) := by rw [mul_one];exact Finset.sup_le_iff.mp hWu
  exact fast_size he' hn hu' hv' ha₁ hb₁ hc₁ ha' hs (by decide : (2:Coord).val+1=(3:Coord).val)
    (by change u-3-v+(u-6)+1≤_;omega) (Nat.zero_le _)
    (by have := val_bound Δ₀; change 2≤_;omega) (after_index 3)

end Flux18
end Aster71.Plane
/-! A bounded criterion for a fast quadratic motion or two independent vectors. -/
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck Gauge Pool MvPolynomial Koala73.Geometry Koala73.Loom
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {φ : MvPolynomial Coord E →ₐ[E] Φ} {H G A B C₀ Δ P Q U V W : MvPolynomial Coord E}
  {d₀ : Derivation ℤ E E} {δ : Derivation ℤ Φ Φ}
  {a b c i j m n t u : ℕ} {x y z w : Φ}
local notation "pd" => MvPolynomial.pderiv
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
namespace Flux18
variable {F J K L M N : MvPolynomial Coord E}
local notation "Script" => MvPolynomial Coord E
local notation "Z" => base φ 2

theorem nB5u [CharP E 2130706433] [CharP Φ 2130706433]
    (hp : Banner.principal φ H) (hφ : Fractions φ.toRingHom)
    (hH : φ (pd 3 H) ≠ 0) (hd : H.degreeOf 3 = 2)
    (hb : H.totalDegree ≤ b) (hl : 8≤b) (hh : b≤42)
    (hw : WeightCap Fin.val u H) (hs : 7≤u)
    (hf : Flow φ d₀ δ) (hz : δ z=0) (ht : Transcendental Z z)
    (hx : axis φ 2∈IntermediateField.adjoin Z {z})
    (hr : Ribbon φ (fun _=>1) z m t) (hm : 0<m) (ht₀ : 12*b*t<2130706433) :
    ∃ R V, Quick d₀ H R V (2*b-4) (2*u-10) := by
  obtain ⟨c,_,hc⟩ := Slope18.affine_cost hp (Slope18.affine_integral hf ht hz hx)
  rw [hd] at hc
  have ha : active (pd 3 (pd 3 H)) 1 := by
    have cap : WeightCap (Slope18.scale (c+3)) ((c+3)*2) H := cap_equiv.mp hc
    have cap₀ : WeightCap (Slope18.scale (c+3)) 0 (pd 3 (pd 3 H)) :=
      ((cap.pd 3).pd 3).mono (by simp [Slope18.scale];omega)
    intro i hi
    obtain ⟨ν,hν,hi⟩ := (mem_vars_iff_mem_support i).mp hi
    have hv := cap₀ ν hν
    rw [Slope18.scale_eq] at hv
    have hi' := Finsupp.mem_support_iff.mp hi
    by_contra hg
    have : i=2 ∨ i=3 := by omega
    rcases this with rfl|rfl
    · omega
    rw [add_mul] at hv
    omega
  have hv := nv91 hp hφ hH hd (second_ne_zero hd) ha hb hl hh hw (by omega) hf hz ht hx hr hm ht₀
    (v:=2) (.inr ⟨rfl,.inr hs⟩)
  rwa [show 2*u-8-2=2*u-10 by omega] at hv

theorem nB5w [CharP E 2130706433] [CharP Φ 2130706433]
    (hp : Banner.principal φ H) (hφ : Fractions φ.toRingHom)
    (hn : φ (pd 3 H) ≠ 0) (hd : Follows φ H d₀ δ) (hdeg : H.degreeOf 3 = 2)
    (hb : H.totalDegree ≤ b) (hl : 8≤b) (hh : b≤42)
    (hw : WeightCap Fin.val u H) (hs : 7≤u) :
    (∃ R V, Quick d₀ H R V (2*b-4) (2*u-10)) ∨ BoundedDouble φ δ b := by
  by_cases hq : ∃ R V, Quick d₀ H R V (2*b-4) (2*u-10)
  · exact .inl hq
  right
  intro z m t hz ht hr hm ht₀
  obtain ⟨D,hD,hf⟩ := has_flow hd hn
  refine ⟨fun i => if i=0 then axis φ 2 else 1,linearIndependent_fin2.mpr ?_⟩
  simp only [one_ne_zero,↓reduceIte]
  refine ⟨one_ne_zero,fun a ha => hq (nB5u hp hφ hn hdeg hb hl hh hw hs hD (hf _ hz) ht ?_ hr hm ht₀)⟩
  rw [←ha,Algebra.smul_def,mul_one]
  exact a.property

end Flux18
end Aster71.Plane
/-! A weighted guard obtained from the two independent vectors alternative. -/
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck Gauge Pool MvPolynomial Koala73.Geometry Koala73.Loom
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {φ : MvPolynomial Coord E →ₐ[E] Φ} {H G A B C₀ Δ P Q U V W : MvPolynomial Coord E}
  {d₀ : Derivation ℤ E E} {δ : Derivation ℤ Φ Φ}
  {a b c i j m n t u : ℕ} {x y z w : Φ}
local notation "pd" => MvPolynomial.pderiv
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
namespace Flux18
variable {F J K L M N : MvPolynomial Coord E}
local notation "Script" => MvPolynomial Coord E
local notation "Z" => base φ 2

variable {r k l p : ℕ} {h : Polynomial Φ}

theorem BoundedDouble.nn07 [CharP Φ 2130706433] (hp : Banner.principal φ H)
    (hφ : Fractions φ.toRingHom) (hn : φ (pd 3 H)≠0)
    (hd : Follows φ H d₀ δ) (hb : H.totalDegree≤b) (hh : b≤42)
    (hm : BoundedDouble φ δ b) : Safe φ δ (Banner.width H) := by
  intro a w l n k h ha hu hne hr f hf he hk i
  have hv : H.totalDegree<2130706433 := by omega
  have ht : 12*b*a<2130706433 :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ hh) ha) (by decide)
  have ht₀ : H.totalDegree*a<2130706433 := lt_of_le_of_lt (Nat.mul_le_mul_right a (by omega : H.totalDegree≤12*b)) ht
  have hz : δ (f.coeff i)=0 := by rw [←coeffDer_coeff,he,Polynomial.coeff_zero]
  refine constant_of_fixed hp hφ hn hd hv (ribbon_total hφ hne hf hr i) (copies_pos hf) ht₀ ?_ hz
  by_contra hx
  obtain ⟨v,hi⟩ := hm hz hx (ribbon_total hφ hne hf hr i) (copies_pos hf) ht
  have hc : Cut φ 2 Banner.scale (Banner.width H) :=
    make_cut (by decide) (by decide) (by decide) (Koala73.Loom.cap_equiv.mp le_rfl)
      ((hp H).mpr (dvd_refl _)) hn
  have hw := hc.width_bound hφ (ribbon_factor hφ hne hf (last_cap hr) i) (trans_block hx hi)
  change 2*copies h f*(2*3)≤_ at hw
  rw [show 2*copies h f*(2*3)=6*2*copies h f by ring] at hw
  exact hu.not_ge ((Nat.mul_le_mul_left (6*2) hk).trans hw)

theorem nep5 [CharP E 2130706433] [CharP Φ 2130706433]
    (hp : Banner.principal φ H) (hφ : Fractions φ.toRingHom)
    (hn : φ (pd 3 H) ≠ 0) (hd : Follows φ H d₀ δ) (hdeg : H.degreeOf 3 = 2)
    (hb : H.totalDegree ≤ b) (hl : 8≤b) (hh : b≤42)
    (hw : WeightCap Fin.val u H) (hs : 7≤u) :
    (∃ R V, Quick d₀ H R V (2*b-4) (2*u-10)) ∨ Safe φ δ (Banner.width H) :=
  (nB5w hp hφ hn hd hdeg hb hl hh hw hs).imp_right
    (BoundedDouble.nn07 hp hφ hn hd hb hh)

end Flux18
end Aster71.Plane
/-! Pad only the speed42 upper bounds. The screening budget and all
coefficient counts use the actual b and u. -/
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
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
  {μ : I → ℕ} {J : Finset I}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

open Lane18
variable {I₀ : Finset K} {row : Lane18} {loss : ℕ} {o : Tiers}

open Deck
namespace Padded18
variable {δ₀ : Derivation ℤ Φ Φ}
  {P : MvPolynomial Coord E} {J₀ : K → Coord → E}

local notation "G₂" => pderiv 3 (pderiv 3 P)
local notation "screen" => visible P G₂ J₀ I₀

theorem nz8c
    (hp : Full fam J₀ P b u I₀) (g : MidConcrete k fam J₀)
    (hφ : principal φ P) (hf : Fractions φ.toRingHom)
    (hd : Follows φ P g.d δ₀) (hdg : P.degreeOf 3=2)
    (hh : b≤42) :
    Runs18 P g.d J₀ screen (2*max b 8-4) (2*max u 7-10) ∨ Plane.Flux18.Safe φ δ₀ (width P) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hn : φ (pderiv 3 P)≠0 := fun h =>
    partial_out hp.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp h))
  have hw : WeightCap Fin.val u P := Finset.sup_le_iff.mp hp.index.le
  rcases Plane.Flux18.nep5 hφ hf hn hd hdg (b:=max b 8)
      (u:=max u 7) (hp.degree.le.trans (le_max_left ..)) (le_max_right ..) (by omega)
      (hw.mono (le_max_left ..)) (le_max_right ..) with ⟨R,V,hq⟩|h
  · have hs : screen ⊆ I₀ := (filter_subset _ _).trans (filter_subset _ _)
    exact .inl (Runs18.fast (g.jets_at (hs.trans hp.inside)) (fun z hz => hp.vanishes z (hs hz))
      (fun _ hz => (mem_filter.mp (mem_filter.mp hz).1).2) hq (fun _ hz => (mem_filter.mp hz).2))
  exact .inr h

end Padded18
end Aster71.Swell
end
end
end
end
end
end
section
set_option autoImplicit false
section
/-! Leading coefficients at x=∞ of rational functions with a prescribed degree ceiling. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.Crest18
open Finset Polynomial
open scoped Classical
variable{K L:Type} [Field K][Field L][Algebra K L]
 {u v w a b c d:K}{x y z:L}{i j m n:ℕ}
/-- The coefficient at degree n, allowing an arbitrary rational denominator in x. -/
def Top(x:L)(n:ℕ)(z:L)(u:K):Prop:=
 ∃P Q:K[X],Q≠0∧aeval x P=z*aeval x Q ∧
  P.natDegree≤n+Q.natDegree∧P.coeff (n+Q.natDegree)=u*Q.leadingCoeff
theorem Top.poly{P:K[X]}(x:L)(hp:P.natDegree≤n):
  Top x n (aeval x P) (P.coeff n):=
 ⟨P,1,one_ne_zero,by simp,by simpa using hp,by simp⟩
theorem Top.const(x:L)(u:K):Top x 0 (algebraMap K L u) u:=
 ⟨C u,1,one_ne_zero,by simp,by simp,by simp⟩
theorem Top.zero(x:L)(n:ℕ):Top x n 0 (0:K):=
 ⟨0,1,one_ne_zero,by simp,by simp,by simp⟩
theorem Top.one(x:L):Top x 0 1 (1:K):=by
 simpa using (Top.const x (1:K))
theorem Top.unique(hx:Transcendental K x)(h:Top x n z u)(h':Top x n z v):u=v:=by
 obtain⟨P,Q,hq,he,hp,hc⟩:=h
 obtain⟨R,S,hs,hf,hr,hd⟩:=h'
 have hmul:P*S=R*Q:=by
  apply transcendental_iff_injective.mp hx
  rw[map_mul,map_mul,he,hf,mul_right_comm]
 have heq:=congrArg (fun A:K[X]=>A.coeff (n+Q.natDegree+S.natDegree)) hmul
 rw[coeff_mul_add_eq_of_natDegree_le hp le_rfl,add_right_comm n,
  coeff_mul_add_eq_of_natDegree_le hr le_rfl,hc,hd,coeff_natDegree,coeff_natDegree,
  mul_right_comm v] at heq
 exact mul_right_cancel₀ (leadingCoeff_ne_zero.mpr hq)
  (mul_right_cancel₀ (leadingCoeff_ne_zero.mpr hs) heq)
theorem Top.add(h:Top x n y u)(h':Top x n z v):Top x n (y+z) (u+v):=by
 obtain⟨P,Q,hq,he,hp,hc⟩:=h
 obtain⟨R,S,hs,hf,hr,hd⟩:=h'
 refine⟨P*S+R*Q,Q*S,mul_ne_zero hq hs,?_,?_,?_⟩
 · rw[map_add,map_mul,map_mul,map_mul,he,hf]
   ring
 · rw[natDegree_mul hq hs]
   exact(natDegree_add_le ..).trans (max_le
    (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega)))
 · rw[natDegree_mul hq hs,←add_assoc,coeff_add,coeff_mul_add_eq_of_natDegree_le hp le_rfl,
    add_right_comm n Q.natDegree S.natDegree,coeff_mul_add_eq_of_natDegree_le hr le_rfl,hc,hd,
    coeff_natDegree,coeff_natDegree,leadingCoeff_mul]
   ring
theorem Top.neg(h:Top x n z u):Top x n (-z) (-u):=by
 obtain⟨P,Q,hq,he,hp,hc⟩:=h
 exact⟨-P,Q,hq,by rw[map_neg,he,neg_mul],by rwa[natDegree_neg],
  by rw[coeff_neg,hc,neg_mul]⟩
theorem Top.sub(h:Top x n y u)(h':Top x n z v):Top x n (y-z) (u-v):=by
 rw[sub_eq_add_neg,sub_eq_add_neg]
 exact h.add h'.neg
theorem Top.mul(h:Top x n y u)(h':Top x m z v):Top x (n+m) (y*z) (u*v):=by
 obtain⟨P,Q,hq,he,hp,hc⟩:=h
 obtain⟨R,S,hs,hf,hr,hd⟩:=h'
 refine⟨P*R,Q*S,mul_ne_zero hq hs,?_,?_,?_⟩
 · rw[map_mul,map_mul,he,hf,mul_mul_mul_comm]
 · rw[natDegree_mul hq hs]
   exact natDegree_mul_le.trans (by omega)
 · rw[natDegree_mul hq hs,add_add_add_comm,coeff_mul_add_eq_of_natDegree_le hp hr,hc,hd,
    leadingCoeff_mul]
   ring
theorem Top.pow(h:Top x n z u)(i:ℕ):Top x (i*n) (z^i) (u^i):=by
 induction i with
 | zero=>rw[zero_mul,pow_zero,pow_zero];exact Top.one _
 | succ i ih=>rw[Nat.succ_mul,pow_succ,pow_succ];exact ih.mul h
theorem Top.raise(h:Top x n z u)(hn:n<m):Top x m z (0:K):=by
 obtain⟨P,Q,hq,he,hp,hc⟩:=h
 exact⟨P,Q,hq,he,by omega,by rw[zero_mul];exact coeff_eq_zero_of_natDegree_lt (by omega)⟩
theorem Top.mobius(ha:a≠0)(hc:c≠0)
  (he:z*(algebraMap K L c*x+algebraMap K L d) =
    algebraMap K L a*x+algebraMap K L b):
  Top x 0 z (a/c):=by
 have hq:C c*Polynomial.X+C d≠0:=fun h=>by
  have h':=natDegree_linear (b:=d) hc
  rw[h,natDegree_zero] at h'
  omega
 refine⟨C a*Polynomial.X+C b,C c*Polynomial.X+C d,hq,?_,?_,?_⟩
 · simp only[map_add,map_mul,aeval_C,aeval_X,he]
 · rw[natDegree_linear ha,natDegree_linear hc]
 · rw[natDegree_linear hc,zero_add,←(natDegree_linear (b:=b) ha),
    coeff_natDegree,leadingCoeff_linear ha,leadingCoeff_linear hc,div_mul_cancel₀ _ hc]
theorem Top.sum{ι:Type}{s:Finset ι}{f:ι→ L}{g:ι→K}
  (h:∀i∈s,Top x n (f i) (g i)):
  Top x n (∑i∈s,f i) (∑i∈s,g i):=by
 induction s using Finset.induction_on with
 | empty=>simp only[sum_empty];exact Top.zero ..
 | @insert a s ha ih=>
  rw[sum_insert ha,sum_insert ha]
  exact(h a (mem_insert_self ..)).add (ih (fun i hi=>h _ (mem_insert_of_mem hi)))
end Aster71.Plane.Crest18
end
end
section
/-! Monic division passes to the leading form at a rational pole. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.Crest18
open Finset Polynomial
open scoped Classical
variable{K L:Type} [Field K][Field L][Algebra K L]
 {x z:L}{u:K}{d n m:ℕ}{f g h:L[X]}{F G H:K[X]}
def Lift(x:L)(n:ℕ)(h:L[X])(H:K[X]):= ∀i,Top x n (h.coeff i) (H.coeff i)
theorem Lift.exists_of(hh:∀i, ∃u:K,Top x n (h.coeff i) u):
  ∃H:K[X],Lift x n h H:=by
 choose a ha using hh
 refine⟨∑i∈h.support,monomial i (a i),fun j=> ?_⟩
 rw[finsetSum_coeff]
 by_cases hj:j∈h.support
 · simpa only[coeff_monomial_apply,sum_ite_eq',if_pos hj] using ha j
 · rw[notMem_support_iff.mp hj]
   simpa only[coeff_monomial_apply,sum_ite_eq',if_neg hj] using (Top.zero (K:=K) x n)
theorem Lift.monomial(hu:Top x n z u)(i:ℕ):
  Lift x n (Polynomial.monomial i z) (Polynomial.monomial i u):=by
 intro j
 rw[coeff_monomial_apply,coeff_monomial_apply]
 split
 · exact hu
 exact Top.zero ..
theorem Lift.one(x:L):Lift x 0 1 (1:K[X]):=by
 simpa using Lift.monomial (Top.one (K:=K) x) 0
theorem Lift.sub(hf:Lift x n f F)(hg:Lift x n g G):Lift x n (f-g) (F-G):=by
 intro i
 rw[coeff_sub,coeff_sub]
 exact(hf i).sub (hg i)
theorem Lift.mul(hf:Lift x n f F)(hg:Lift x m g G):Lift x (n+m) (f*g) (F*G):=by
 intro i
 rw[coeff_mul,coeff_mul]
 exact Top.sum fun _ _=>(hf _).mul (hg _)
theorem Lift.pow(hf:Lift x 0 f F)(m:ℕ):Lift x 0 (f^m) (F^m):=by
 induction m with
 | zero=>rw[pow_zero,pow_zero];exact Lift.one _
 | succ m ih=>rw[pow_succ,pow_succ];exact ih.mul hf
theorem Lift.dvd_mul(hx:Transcendental K x)(hf:Lift x 0 f F)(hm:f.Monic)
  (h:Lift x n (f*g) H):F∣H:=by
 induction hdg:g.support.card using Nat.strong_induction_on generalizing g H with
 | ind d ih=>
  by_cases hg:g=0
  · have hz:H=0:=by
     ext j
     rw[coeff_zero]
     have ht:=h j
     rw[hg,mul_zero,coeff_zero] at ht
     exact ht.unique hx (Top.zero ..)
    rw[hz]
    exact dvd_zero _
  let a:=H.coeff (f*g).natDegree
  have htop:Top x n g.leadingCoeff a:=by
   have ht:=h (f*g).natDegree
   rw[coeff_natDegree,leadingCoeff_mul,hm.leadingCoeff,one_mul] at ht
   exact ht
  let B:=Polynomial.monomial g.natDegree a
  have hr:=hf.mul (Lift.monomial htop g.natDegree)
  rw[zero_add] at hr
  have hs:=h.sub hr
  rw[←mul_sub,show g-Polynomial.monomial g.natDegree g.leadingCoeff=g.eraseLead
    from sub_eq_iff_eq_add.mpr (eraseLead_add_monomial_natDegree_leadingCoeff g).symm] at hs
  have hd:g.eraseLead.support.card<d:=by
   have:=card_support_eraseLead_add_one hg
   omega
  have hsub:F∣H-F*B:=ih _ hd hs rfl
  exact(dvd_sub_left (dvd_mul_right F B)).mp hsub
theorem Lift.dvd(hx:Transcendental K x)(hf:Lift x 0 f F)(hm:f.Monic)
  (hh:Lift x n h H)(hd:f∣h):F∣H:=by
 obtain⟨g,rfl⟩:=hd
 exact hf.dvd_mul hx hm hh
end Aster71.Plane.Crest18
end
end
section
/-! A rational function in v cannot be a coefficient of a repeated monic
factor to multiplicity larger than the common v-degree ceiling. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.Crest18
open Finset Polynomial Cubic18
open scoped Classical Pointwise
variable{F K:Type} [Field F][Field K][Algebra F K]
 {x y z u v:K}{a b c d i j m n k:ℕ}{f g h:K[X]}{S T:Submodule F K}
def Covers(v:K)(k:ℕ)(u:K)(S:Submodule F K):=
 ∀z∈S,Cubic18.Small F v k (u*z)
theorem Covers.span{s:Set K}(hs:∀z∈s,Cubic18.Small F v k (u*z)):
  Covers v k u (Submodule.span F s):=by
 intro z hz
 induction hz using Submodule.span_induction with
 | mem z h=>exact hs z h
 | zero=>rw[mul_zero];exact Cubic18.Small.zero
 | add z t _ _ h g=>rw[mul_add];exact h.add g
 | smul a z _ h=>
  rw[Algebra.smul_def,mul_left_comm]
  simpa using (Cubic18.Small.const a).mul h
theorem Covers.cloud(hv:∀i,Cubic18.Small F v k (u*h.coeff i)):
  Covers v k u (Pool.cloud F h):=by
 apply Covers.span
 rintro _ ⟨i,rfl⟩
 exact hv i
theorem Covers.mul(hs:Covers v a x S)(ht:Covers v b y T):
  Covers v (a+b) (x*y) (S*T):=by
 intro z hz
 refine Submodule.mul_induction_on hz (fun p hp q hq=> ?_) (fun p q hp hq=> ?_)
 · rw[mul_mul_mul_comm]
   exact(hs _ hp).mul (ht _ hq)
 rw[mul_add]
 exact hp.add hq
theorem Covers.pow(hs:Covers v a x S)(n:ℕ):
  Covers v (n*a) (x^n) (S^n):=by
 induction n with
 | zero=>
  rw[zero_mul,pow_zero,pow_zero,Submodule.one_eq_span]
  apply Covers.span
  rintro _ rfl
  simpa using (Cubic18.Small.const (v:=v) (1:F))
 | succ n ih=>
  rw[Nat.succ_mul,pow_succ,pow_succ]
  exact ih.mul hs
theorem common(F:Type)[Field F][Algebra F K]
  (hv:∀r:K,r∈IntermediateField.adjoin F {v}){s:Set K}(hs:s.Finite):
  ∃u k,u≠0∧Cubic18.Small F v k u∧ ∀z∈s,Cubic18.Small F v k (u*z):=by
 induction s,hs using Set.Finite.induction_on with
 | empty=>exact⟨1,0,one_ne_zero,by simpa using (Cubic18.Small.const (v:=v) (1:F)),by simp⟩
 | @insert z s hz hs ih=>
  obtain⟨u,k,hu,hc,h⟩:=ih
  obtain⟨y,t,hy,hg,hw⟩:∃y t,y≠0∧Cubic18.Small F v t y∧Cubic18.Small F v t (y*z):=by
   obtain⟨P,Q,he⟩:=(IntermediateField.mem_adjoin_simple_iff F z).mp (hv z)
   by_cases hn:aeval v Q=0
   · have hz':z=0:=by simpa[hn] using he
     exact⟨1,0,one_ne_zero,by simpa using (Cubic18.Small.const (v:=v) (1:F)),
      by rw[hz',mul_zero];exact Cubic18.Small.zero⟩
   refine⟨aeval v Q,max P.natDegree Q.natDegree,hn,
    ⟨Q,le_max_right ..,rfl⟩,P,le_max_left ..,?_⟩
   rw[he,mul_div_cancel₀ _ hn]
  refine⟨u*y,k+t,mul_ne_zero hu hy,hc.mul hg,?_⟩
  intro r hr
  rcases Set.mem_insert_iff.mp hr with rfl|hr
  · rw[mul_assoc];exact hc.mul hw
  rw[mul_right_comm]
  exact(h _ hr).mul hg
theorem clear_cloud(F:Type)[Field F][Algebra F K]
  (hv:∀r:K,r∈IntermediateField.adjoin F {v})(f:K[X]):
  ∃u k,u≠0∧Covers v k u (Pool.cloud F f):=by
 obtain⟨u,k,hu,_,hs⟩:=common F hv f.finite_range_coeff
 exact⟨u,k,hu,Covers.span hs⟩
theorem factor_bound(hv:∀r:K,r∈IntermediateField.adjoin F {v})
  (hx:x≠0)(hh:h≠0)(hc:∀i,Cubic18.Small F v k (x*h.coeff i))
  (hf:(1:K)∈Pool.cloud F f)(ht:Transcendental F (f.coeff i))
  (hd:f^m∣h):m≤k:=by
 obtain⟨g,rfl⟩:=hd
 have hg:g.leadingCoeff≠0:=leadingCoeff_ne_zero.mpr
  (right_ne_zero_of_mul hh)
 let S:=(Pool.cloud F f)^m*Pool.cloud F g
 let T:=Pool.cloud F (f^m*g)
 have hr:Pool.Reduces S T:=
  ((Pool.cloud_pow F f m).mul (Pool.Reduces.refl (Pool.cloud F g))).trans (Pool.product F _ _)
 obtain⟨d,hc₀,hclear⟩:=hr.clear (Pool.cloud_coeff F _ (f^m*g).natDegree)
  (leadingCoeff_ne_zero.mpr hh)
 obtain⟨α,a,hα,hf'⟩:=clear_cloud F hv f
 obtain⟨β,b,hβ,hg'⟩:=clear_cloud F hv g
 have hcover:Covers v (d*(m*a+b)) ((α^m*β)^d) (S^d):=
  ((hf'.pow m).mul hg').pow d
 apply natural_coeff (c:=d*(m*a+b))
 intro n
 have hn:=((Covers.cloud hc).pow n).mul hcover
 let u:=x^n*(α^m*β)^d*((f^m*g).leadingCoeff^d*g.leadingCoeff^n)
 have hu:u≠0:=
  mul_ne_zero (mul_ne_zero (pow_ne_zero _ hx)
   (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ hα) hβ))) (mul_ne_zero hc₀ (pow_ne_zero n hg))
 refine Cubic18.Small.rays ht hu (v:=v) ?_
 intro j hj
 have hs:g.leadingCoeff^n*f.coeff i^j∈S^n:=by
  unfold S
  rw[mul_pow,←pow_mul,mul_comm m n,mul_comm]
  exact Submodule.mul_mem_mul
   (Submodule.pow_mem_pow _ (Pool.cloud_coeff F g g.natDegree) _)
   (Pool.one_up hf hj (Submodule.pow_mem_pow _ (Pool.cloud_coeff F f i) _))
 have hz:=hn _ (hclear n _ hs)
 simpa only[u,leadingCoeff,mul_assoc] using hz
end Aster71.Plane.Crest18
end
end
section
/-! Above the unmodified rows a single pair of last-axis exponents occurs. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Ridge18
open Finset Module Contact Biv Census Koala73.Geometry Koala73.Loom Plane Plane.Crest18 Plane.Cubic18
open scoped Classical
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H:MvPolynomial Coord E}
 {a w k n i j:ℕ}{z y:Φ}{h:Polynomial Φ}
local notation "K" => base φ 2
local notation "κ" => algebraMap (base φ 2) Φ
local notation "F" => ground φ
local notation "v" => uv φ 1
local notation "Y" => axis φ 2
local notation "Z" => axis φ 3
def factor(φ:MvPolynomial Coord E →ₐ[E] Φ)(n:ℕ):=
 axis φ 2^(n%3)*axis φ 3^(n/3)
theorem low_zero{L:K}(ht:Top Y 3 Z L)(hz:z∈view φ a w k n):
  Top Y (n+1) z (0:K):=by
 have hx:Top Y 1 Y (1:K):=by
  simpa using Top.poly Y (P:=(Polynomial.X:Polynomial K)) (n:=1) (by simp)
 obtain⟨P,hP,rfl⟩:=hz
 change Top Y (n+1) (φ P) (0:K)
 have hh (ν) (hν:ν∈P.support):
   Top Y (n+1) (φ (MvPolynomial.monomial ν (P.coeff ν))) (0:K):=by
  rw[entry_value]
  have hd:=(strip_mem.mp (box_mem.mp hP ν hν)).2.2.1
  rw[Tilt18.tail_eq] at hd
  exact(((Top.const Y _).mul (hx.pow _)).mul (ht.pow _)).raise (by omega)
 have h:=Top.sum (s:=P.support) (f:=fun ν=>φ (MvPolynomial.monomial ν (P.coeff ν)))
  (g:=fun _=>(0:K)) hh
 rw[←map_sum,←MvPolynomial.as_sum,sum_const_zero] at h
 exact h
theorem split(hk:k<n+1)(hz:z∈view φ a w k (n+1)):
  ∃y∈view φ a w k n, ∃u,Cubic18.Small F v k u∧z=y+κ u*factor φ (n+1):=by
 obtain⟨P,hP,rfl⟩:=hz
 have hs (s:Finset Shape) (hs:s⊆P.support):
   ∃y∈view φ a w k n, ∃u,Cubic18.Small F v k u ∧
    φ (∑ν∈s,MvPolynomial.monomial ν (P.coeff ν))=y+κ u*factor φ (n+1):=by
  induction s using Finset.induction_on with
  | empty=>exact⟨0,zero_mem _,0,Cubic18.Small.zero,by simp⟩
  | @insert ν s hn ih=>
   obtain⟨y,hy,u,hu,he⟩:=ih (fun _ h=>hs (mem_insert_of_mem h))
   have hν:=hs (mem_insert_self ν s)
   obtain⟨ha,hw,ht,hv⟩:=strip_mem.mp (box_mem.mp hP _ hν)
   rw[sum_insert hn,map_add,he]
   by_cases h0:Tilt18.tail ν≤n
   · have hmono:(MvPolynomial.monomial ν (P.coeff ν))∈box E a w k n:=by
      apply box_mem.mpr
      intro x hx
      have heq:=MvPolynomial.support_monomial_subset (a:=P.coeff ν) (s:=ν) hx
      rw[mem_singleton] at heq
      rw[heq]
      exact strip_mem.mpr ⟨ha,hw,h0,hv⟩
     exact⟨_,add_mem (show φ (MvPolynomial.monomial ν (P.coeff ν))∈view φ a w k n from
       ⟨_,hmono,rfl⟩) hy,u,hu,(add_assoc _ _ _).symm⟩
   have hi:ν 2<3∧ν 1≤k:=hv.resolve_left (by omega)
   rw[Tilt18.tail_eq] at h0 ht
   have h₂:ν 2=(n+1)%3:=by omega
   have h₃:ν 3=(n+1)/3:=by omega
   refine⟨y,hy,entry φ (P.coeff ν) ν+u,
    ((entry_small _ _).mono hi.2).add hu,?_⟩
   rw[entry_value,map_add,h₂,h₃,factor]
   ring
 simpa only[←MvPolynomial.as_sum,AlgHom.toLinearMap_apply] using hs P.support (fun _ h=>h)
theorem advance{L:K}(ht:Top Y 3 Z L)(hL:L≠0)(hk:k<n+1)
  (hz:z∈view φ a w k (n+1)):
  ∃u:K,Top Y (n+1) z u∧Cubic18.Small F v k ((L^((n+1)/3))⁻¹*u) ∧
   (u=0→z∈view φ a w k n):=by
 obtain⟨y,hy,u,hu,rfl⟩:=split hk hz
 have hx:Top Y 1 Y (1:K):=by
  simpa using Top.poly Y (P:=(Polynomial.X:Polynomial K)) (n:=1) (by simp)
 have he:=(Top.const Y u).mul ((hx.pow ((n+1)%3)).mul (ht.pow ((n+1)/3)))
 rw[show 0+((n+1)%3*1+(n+1)/3*3)=n+1 by omega,one_pow,one_mul] at he
 have he':=(low_zero ht hy).add he
 rw[zero_add] at he'
 refine⟨_,he',?_,?_⟩
 · rw[mul_left_comm,inv_mul_cancel₀ (pow_ne_zero _ hL),mul_one]
   exact hu
 · intro h
   have hu':=(mul_eq_zero.mp h).resolve_right (pow_ne_zero _ hL)
   rwa[hu',map_zero,zero_mul,add_zero]
end Aster71.Banner.Ridge18
end
end
section
/-! A factor with nonconstant symbol on the first rational axis. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.Crest18
open Finset Polynomial
open scoped Classical
variable{F K L:Type} [Field F][Field K][Field L][Algebra F K][Algebra K L]
 {x:L}{v u c:K}{i d m k:ℕ}{f h:L[X]}{H:K[X]}
theorem bound(hx:Transcendental K x)(hv:∀r:K,r∈IntermediateField.adjoin F {v})
  (hc:c≠0)(hH:H≠0)(hl:Lift x d h H)
  (hs:∀j,Cubic18.Small F v k (c*H.coeff j))
  (hf:f.Monic)(hr:∀j, ∃w:K,Top x 0 (f.coeff j) w)
  (hz:Top x 0 (f.coeff i) u)(ht:Transcendental F u)
  (hd:f^m∣h):m≤k:=by
 obtain⟨G,hG⟩:=Lift.exists_of hr
 have htop:G.coeff f.natDegree=1:=by
  have ha:=hG f.natDegree
  rw[coeff_natDegree,hf.leadingCoeff] at ha
  exact ha.unique hx (Top.one _)
 refine factor_bound hv hc hH hs (f:=G) (i:=i) ?_ ?_
  ((hG.pow m).dvd hx (hf.pow m) hl hd)
 · rw[←htop];exact Pool.cloud_coeff F G _
 · rwa[(hG i).unique hx hz]
end Aster71.Plane.Crest18
end
end
section
/-! Each label either belongs to the old layer or has a nonzero restricted leading form. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Ridge18
open Finset Module Contact Biv Census Koala73.Geometry Koala73.Loom Plane Plane.Crest18 Plane.Cubic18
open scoped Classical
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H:MvPolynomial Coord E}
 {a w k n i j:ℕ}{z y:Φ}{h:Polynomial Φ}
local notation "K" => base φ 2
local notation "κ" => algebraMap (base φ 2) Φ
local notation "F" => ground φ
local notation "v" => uv φ 1
local notation "Y" => axis φ 2
local notation "Z" => axis φ 3
theorem choice{L:K}(ht:Top Y 3 Z L)(hL:L≠0)(hx:Transcendental K Y)
  (hz:∀i,h.coeff i∈view φ a w k n):
  (∀i,h.coeff i∈Tilt18.tailView φ a w (k+1)) ∨
  ∃(d:ℕ) (c:K) (P:Polynomial K),c≠0∧P≠0∧Lift Y d h P ∧
    ∀i,Cubic18.Small F v k (c*P.coeff i):=by
 induction n with
 | zero=>
  left
  exact fun i=>Tilt18.view_mono φ a w (show 0+1≤k+1 by omega)
   (view_le_tilt _ _ _ _ _ (hz i))
 | succ n ih=>
  by_cases hk:k<n+1
  · have hf:=fun i=>advance ht hL hk (hz i)
    choose u hu hs hzero using hf
    obtain⟨P,hP⟩:=Lift.exists_of (fun i=>⟨u i,hu i⟩)
    have hcoeff (i:ℕ):P.coeff i=u i:=(hP i).unique hx (hu i)
    by_cases hp:P=0
    · exact ih (fun i=>hzero i (by rw[←hcoeff,hp,Polynomial.coeff_zero]))
    refine Or.inr ⟨n+1,_,P,inv_ne_zero (pow_ne_zero ((n+1)/3) hL),hp,hP,fun i=> ?_⟩
    rw[hcoeff];exact hs i
  left
  exact fun i=>Tilt18.view_mono φ a w (show n+1+1≤k+1 by omega)
   (view_le_tilt _ _ _ _ _ (hz i))
end Aster71.Banner.Ridge18
end
end
section
/-! Bijection for the additional rows of the (1,3) layer. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Banner.Ridge18
open Finset Contact
open scoped Classical
variable{a w k i j m:ℕ}
noncomputable def extraRows(a w k:ℕ):=
 (strip a w k (2*k)).filter (fun x=>k<Tilt18.tail x)
theorem split_rows(a w k:ℕ):
  (strip a w k (2*k)).card=(Tilt18.strip a w (k+1)).card+(extraRows a w k).card:=by
 have he:strip a w k (2*k)=Tilt18.strip a w (k+1) ∪ extraRows a w k:=by
  ext x
  rw[extraRows,mem_union,mem_filter,Tilt18.strip_mem,strip_mem]
  omega
 rw[he,card_union_of_disjoint]
 apply disjoint_left.mpr
 intro x hx hy
 exact(mem_filter.mp hy).2.not_ge (Nat.le_of_lt_succ (Tilt18.strip_mem.mp hx).2.2)
def lo(k i:ℕ):=(k+3-i)/3
def top(w k i:ℕ):=max (lo k i) (min ((2*k+3-i)/3) ((w+3-2*i)/3))
def mid(w k i:ℕ):=min (top w k i) (max (lo k i) ((w+3-2*i-k)/3))
def widthRow(w k i j:ℕ):=min (k+1) (w+1-2*i-3*j)
def lengthRow(a i j m:ℕ):=a+1-i-j-m
abbrev Slots:=(Σ _:ℕ,Σ _:ℕ,Σ _:ℕ,ℕ)
def slots(a w k:ℕ):Finset Slots:=
 (range 3).sigma fun i=>(Ico (lo k i) (top w k i)).sigma fun j=>
  (range (widthRow w k i j)).sigma fun m=>range (lengthRow a i j m)
theorem entries_rows(x:Shape):
  x∈extraRows a w k↔x 0+x 1+x 2+x 3≤a∧x 1+2*x 2+3*x 3≤w ∧
   k<x 2+3*x 3∧x 2+3*x 3≤2*k∧x 2<3∧x 1≤k:=by
 rw[extraRows,mem_filter,strip_mem,Tilt18.tail_eq,deg_eq,ord_eq]
 omega
theorem in_slots(q:Slots):
  q∈slots a w k↔q.1<3∧(lo k q.1≤q.2.1∧q.2.1<top w k q.1) ∧
   q.2.2.1<widthRow w k q.1 q.2.1∧q.2.2.2<lengthRow a q.1 q.2.1 q.2.2.1:=by
 rw[slots,mem_sigma,mem_range,mem_sigma,mem_Ico,mem_sigma,mem_range,mem_range]
private noncomputable def make(q:Slots):Shape:=
 Finsupp.equivFunOnFinite.symm ![q.2.2.2,q.2.2.1,q.1,q.2.1]
theorem row_count(a w k:ℕ):
  (extraRows a w k).card= ∑i∈range 3, ∑j∈Ico (lo k i) (top w k i),
   ∑m∈range (widthRow w k i j),lengthRow a i j m:=by
 have he:(extraRows a w k).card=(slots a w k).card:=by
  refine card_nbij' (fun x=>⟨x 2,x 3,x 1,x 0⟩) make ?_ ?_ ?_ ?_
  · intro x hx
    have hx':=(entries_rows x).mp hx
    apply(in_slots _).mpr
    dsimp only[lo,top,widthRow,lengthRow]
    omega
  · intro q hq
    have ht:=(in_slots _).mp hq
    unfold top lo widthRow lengthRow at ht
    apply(entries_rows _).mpr
    change q.2.2.2+q.2.2.1+q.1+q.2.1≤a∧q.2.2.1+2*q.1+3*q.2.1≤w ∧
     k<q.1+3*q.2.1∧q.1+3*q.2.1≤2*k∧q.1<3∧q.2.2.1≤k
    omega
  · intro x _
    ext i
    fin_cases i<;>rfl
  · intro q _
    rfl
 rw[he,slots,card_sigma]
 simp only[card_sigma,card_range]
theorem twice_row(ha:w≤a)(hj:j∈Ico (lo k i) (top w k i)):
  2*(∑m∈range (widthRow w k i j),(lengthRow a i j m:ℤ)) =
   widthRow w k i j*(2*(a:ℤ)+3-2*i-2*j-widthRow w k i j):=by
 have hu:widthRow w k i j≤a+1-i-j:=by
  rw[mem_Ico] at hj
  unfold top widthRow at *
  omega
 have hh (n:ℕ) (hn:n≤a+1-i-j) (hp:i+j≤a+1):
   2*(∑m∈range n,(lengthRow a i j m:ℤ)) =
    n*(2*(a:ℤ)+3-2*i-2*j-n):=by
  induction n with
  | zero=>simp
  | succ n ih=>
   have he:(lengthRow a i j n:ℤ)=a+1-(i:ℤ)-j-n:=by unfold lengthRow;omega
   rw[sum_range_succ,mul_add,ih (by omega),he]
   push_cast
   ring
 exact hh _ hu (by rw[mem_Ico] at hj;unfold top at hj;omega)
end Aster71.Banner.Ridge18
end
section
/-! Exact arithmetic for the added monomials. The count uses two quadratic
pieces in the third exponent and rational summation with denominator 24. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Banner.Ridge18
open Finset Contact
open scoped Classical
variable{a w k i j m n:ℕ}
def item(a i c d j:ℤ):=
 (c-d*j)*(2*a+3-2*i-2*j-(c-d*j))
def sequenceSum(a i c d n:ℤ):=
 let z:=2*a+3-2*i-c
 Slope18.polynomialSum (c*z) (c*(d-2)-d*z) (-(d*(d-2))) 0 n
def group(a w k i:ℕ):ℤ:=
 let s:=lo k i
 let t:=top w k i
 let r:=mid w k i
 let c:ℤ:=(w:ℤ)+1-2*i
 sequenceSum a i (k+1) 0 r-sequenceSum a i (k+1) 0 s +
  (sequenceSum a i c 3 t-sequenceSum a i c 3 r)
def extra(a w k:ℕ):=
 (group a w k 0+group a w k 1+group a w k 2).toNat/24
theorem partial_eq(a i c d:ℤ)(n:ℕ):
  sequenceSum a i c d n=12 * ∑j∈range n,item a i c d j:=by
 induction n with
 | zero=>simp[sequenceSum,Slope18.polynomialSum]
 | succ n ih=>
  rw[sum_range_succ,mul_add,←ih]
  unfold sequenceSum
  dsimp only
  rw[Nat.cast_succ,Slope18.polynomialSum_succ]
  unfold item
  ring
theorem partial_sub(a i c d:ℤ)(h:m≤n):
  sequenceSum a i c d n-sequenceSum a i c d m =
    12 * ∑j∈Ico m n,item a i c d j:=by
 rw[partial_eq,partial_eq,←mul_sub,←sum_Ico_eq_sub _ h]
theorem group_eq(ha:w≤a)(k i:ℕ):
  group a w k i=24 * ∑j∈Ico (lo k i) (top w k i),
   ∑m∈range (widthRow w k i j),(lengthRow a i j m:ℤ):=by
 have hmid:lo k i≤ mid w k i:=by unfold mid top;omega
 have htop:mid w k i≤top w k i:=min_le_left ..
 rw[←sum_Ico_consecutive _ hmid htop,mul_add]
 unfold group
 dsimp only
 rw[partial_sub _ _ _ _ hmid,partial_sub _ _ _ _ htop]
 congr 1
 · rw[mul_sum,mul_sum]
   apply sum_congr rfl
   intro j hj
   have hj':j∈Ico (lo k i) (top w k i):=
    mem_Ico.mpr ⟨(mem_Ico.mp hj).1,(mem_Ico.mp hj).2.trans_le htop⟩
   have he:widthRow w k i j=k+1:=by
    rw[mem_Ico] at hj
    unfold mid at hj
    unfold widthRow
    omega
   rw[show(24:ℤ)=12*2 by decide,mul_assoc,twice_row ha hj',he]
   unfold item
   push_cast
   ring
 · rw[mul_sum,mul_sum]
   apply sum_congr rfl
   intro j hj
   have hj':j∈Ico (lo k i) (top w k i):=
    mem_Ico.mpr ⟨hmid.trans (mem_Ico.mp hj).1,(mem_Ico.mp hj).2⟩
   have he:(widthRow w k i j:ℤ)=(w:ℤ)+1-2*i-3*j:=by
    rw[mem_Ico] at hj
    unfold mid top at hj
    unfold widthRow
    omega
   rw[show(24:ℤ)=12*2 by decide,mul_assoc,twice_row ha hj',he]
   rfl
theorem extra_eq(ha:w≤a)(k:ℕ):(extraRows a w k).card=extra a w k:=by
 have h:24*((extraRows a w k).card:ℤ) =
   group a w k 0+group a w k 1+group a w k 2:=by
  rw[row_count]
  push_cast
  rw[mul_sum]
  simp only[←group_eq ha,sum_range_succ,sum_range_zero,zero_add]
 unfold extra
 omega
def quota(a w b u k:ℕ):=
 Tilt18.prefix a w (k+1)+extra a w k-Tilt18.prefix (a-b) (w-u) (k+1-3)
def left(a w b u l k:ℕ):=
 (l-k)*(Biv.massFast a w-Biv.massFast (a-b) (w-u)-quota a w b u k)
open Module Census MvPolynomial in
theorem rank_eq{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
  {φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}
  (hp:Banner.principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)
  (hu:idx H≤w)(ht:Tilt18.width H=3)(hq:4<Banner.width H)
  (ha:w≤a)(hr:w-idx H≤a-H.totalDegree)(k:ℕ):
  finrank E (view φ a w k (2*k))=quota a w H.totalDegree (idx H) k:=by
 have hc:=rank_sum hp hh hb hu ht hq k
 rw[split_rows,Tilt18.prefix_eq ha,Tilt18.prefix_eq hr,extra_eq ha] at hc
 unfold quota
 omega
end Aster71.Banner.Ridge18
end
section
/-! Specialization at the new rows forces a multiplicity bound. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Ridge18
open Plane Plane.Cubic18 Plane.Crest18
open Finset Module Deck Gauge Pool Koala73.Geometry Koala73.Loom
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
 {i k W T M a w n m p:ℕ}{z u:Φ}{f h:Polynomial Φ}
local notation "K" => base φ 2
local notation "κ" => algebraMap (base φ 2) Φ
local notation "F" => ground φ
private theorem graph_mem(hφ:Fractions φ.toRingHom){Y₃:Polynomial K}
  (hy:Polynomial.aeval (axis φ 2) Y₃=axis φ 3)(z:Φ):z∈roofField φ:=by
 have hi (i:Coord):axis φ i∈roofField φ:=by
  by_cases h:i=3
  · rw[h,←hy]
    apply floor_le
    rw[floorRing,Algebra.adjoin_singleton_eq_range_aeval]
    exact⟨Y₃,rfl⟩
  exact floor_le (floor_axis φ (by omega))
 have hv (P:MvPolynomial Coord E):φ P∈roofField φ:=by
  induction P using MvPolynomial.induction_on with
  | C e=>exact floor_le (floor_active φ (kept_iff.mp (WeightCap.const _)))
  | add P Q hP hQ=>rw[map_add];exact add_mem hP hQ
  | mul_X P i hP=>rw[map_mul];exact mul_mem hP (hi i)
 obtain⟨P,Q,hq,he⟩:=hφ z
 exact((eq_div_iff hq).mpr he.symm).symm ▸ div_mem (hv P) (hv Q)
open Polynomial in
private theorem pure_simple{F₀ L:Type} [Field F₀][Field L][Algebra F₀ L]
  {v r:L}(hz:Transcendental F₀ v)
  (ha:r∈IntermediateField.adjoin F₀ {v})(hy:IsAlgebraic F₀ r):
  ∃c:F₀,r=algebraMap F₀ L c:=by
 obtain⟨R,hR⟩:=transfer_rat hz
 obtain⟨p,q,he⟩:=(IntermediateField.mem_adjoin_simple_iff F₀ r).mp ha
 let f:=aeval (RatFunc.X:RatFunc F₀) p/aeval (RatFunc.X:RatFunc F₀) q
 have hf:R f=r:=by
  rw[he,←hR,aeval_algHom_apply,aeval_algHom_apply,←map_div₀]
 have hg:IsAlgebraic F₀ f:=(isAlgebraic_algHom_iff R R.injective).mp (hf.symm ▸ hy)
 have hc:∃c,f=RatFunc.C c:=by
  by_contra h
  exact f.transcendental_of_ne_C h hg
 obtain⟨c,hc⟩:=hc
 refine⟨c,?_⟩
 rw[←hf,hc]
 exact R.commutes c
theorem independent_copy(hp:Banner.principal φ H)(hφ:Fractions φ.toRingHom)
  (hn:φ (MvPolynomial.pderiv 3 H)≠0)(ht:Tilt18.width H=3)
  (hh:h≠0)(hf:f∈parts h)
  (hr:∀j,h.coeff j∈Tilt18.tailView φ a w (n+1))
  (hx:Transcendental K (f.coeff i)){r:ℕ}{s:Fin r→Φ}
  (hi:LinearIndependent (IntermediateField.adjoin K {f.coeff i}) s):
  r*copies h f≤n:=by
 have hc:Cut φ 2 tilt 3:=make_cut (by decide) (by decide) (by decide)
  (cap_equiv.mp ht.le) ((hp H).mpr (dvd_refl _)) hn
 have hs:cloud E h≤sheet φ tilt tilt n n:=by
  refine cloud_le.mpr fun j=> ?_
  obtain⟨P,hP,he⟩:=hr j
  have hw:WeightCap tilt n P:=fun x hx=>
   Nat.le_of_lt_succ (Tilt18.strip_mem.mp (Tilt18.tail_mem.mp hP x hx)).2.2
  exact⟨P,hw,hw,he⟩
 have h:=hc.width_bound hφ (ribbon_factor hφ hh hf hs i) (trans_block hx hi)
 change r*copies _ _*(1*3)≤3*n at h
 omega
theorem symbol(hp:Banner.principal φ H)(hφ:Fractions φ.toRingHom)
  (hn:φ (MvPolynomial.pderiv 3 H)≠0)(hd:Follows φ H d₀ δ)
  (ht:Tilt18.width H=3){P:Polynomial K}(hP:P.natDegree=3)
  (he:Polynomial.aeval (axis φ 2) P=axis φ 3)
  (hh:h≠0)(hf:f∈parts h)(hz:δ (f.coeff i)=0)
  (hr:∀j,h.coeff j∈view φ a w k (2*k))(hm:k<copies h f)
  (hx:Transcendental K (f.coeff i)):
  ∃u:K,Top (axis φ 2) 0 (f.coeff i) u∧Transcendental F u:=by
 have hi:=independent hp hn
 have hy:Transcendental K (axis φ 2):=axis_trans hi 2
 have hg:axis φ 2∈IntermediateField.adjoin K {f.coeff i}:=by
  by_contra hbad
  have hi':LinearIndependent (IntermediateField.adjoin K {f.coeff i})
    (fun j:Fin 2=>if j=0 then axis φ 2 else 1):=by
   apply linearIndependent_fin2.mpr
   simp only[one_ne_zero,↓reduceIte]
   refine⟨one_ne_zero,fun b hb=>hbad ?_⟩
   rw[←hb,Algebra.smul_def,mul_one]
   exact b.property
  have:=independent_copy hp hφ hn ht hh hf (fun j=>view_le_tilt _ _ _ _ _ (hr j)) hx hi'
  omega
 obtain⟨D,hD,hDz⟩:=has_flow hd hn
 obtain⟨a,b,c,d,hm',hne⟩:=mobius hy (graph_mem hφ he _) hg
 have hxy:Polynomial.aeval (axis φ 2) P=D (axis φ 2):=by
  rw[hD.next 2 (by decide)]
  exact he
 obtain⟨ha,hc,_,htrans⟩:=generator_data hy hP hxy (base_motion hD)
  (ground_motion hi hD) hx (hDz _ hz) hm' hne
 exact⟨_,Top.mobius ha hc hm',htrans⟩
open Polynomial in
theorem cubic_graph(hp:Banner.principal φ H)(hn:φ (MvPolynomial.pderiv 3 H)≠0)
  (ht:WeightCap tilt 3 H)(h:4<Banner.width H):
  ∃Y₃:Polynomial K,Y₃.natDegree=3∧Polynomial.aeval (axis φ 2) Y₃=axis φ 3:=by
 let a:=part φ H 0 1
 let b:=part φ H 3 0
 let c:=part φ H 2 0
 let d:=part φ H 1 0
 let e:=part φ H 0 0
 let Q:Polynomial K:=C b*Polynomial.X^3+C c*Polynomial.X^2+C d*Polynomial.X+C e
 have hb:b≠0:=top_nonzero hp hn ht h
 have hQ:Q.natDegree=3:=natDegree_cubic hb
 have he:κ a*axis φ 3+aeval (axis φ 2) Q=0:=by
  unfold Q
  rw[map_add,map_add,map_add,map_mul,map_mul,map_mul,map_pow,map_pow,
   aeval_X,aeval_C,aeval_C,aeval_C,aeval_C]
  rw[←add_assoc,←add_assoc,←add_assoc]
  exact(part_total (φ:=φ) ht).symm.trans ((hp H).mpr (dvd_refl _))
 have ha:a≠0:=by
  intro ha
  rw[ha,map_zero,zero_mul,zero_add] at he
  have hz:Transcendental K (axis φ 2):=axis_trans (independent hp hn) 2
  have he':Q=0:=transcendental_iff_injective.mp hz (by rw[he,map_zero])
  rw[he',natDegree_zero] at hQ
  omega
 let Y₃:=C (-a⁻¹)*Q
 have hd:Y₃.natDegree=3:=by
  unfold Y₃
  rwa[natDegree_C_mul (neg_ne_zero.mpr (inv_ne_zero ha))]
 refine⟨Y₃,hd,?_⟩
 have hne:κ a≠0:=(map_ne_zero_iff _ (algebraMap (base φ 2) Φ).injective).mpr ha
 unfold Y₃
 rw[map_mul,aeval_C,map_neg,map_inv₀,eq_neg_of_add_eq_zero_right he]
 field_simp
theorem guarded[CharP Φ p](hp:Banner.principal φ H)(hφ:Fractions φ.toRingHom)
  (hn:φ (MvPolynomial.pderiv 3 H)≠0)(hd:Follows φ H d₀ δ)
  (hv:H.totalDegree<p)(ha:H.totalDegree*a<p)
  (ht:Tilt18.width H=3)(hq:4<Banner.width H)
  (hh:h≠0)(hr:∀j,h.coeff j∈view φ a w k (2*k)):Guarded E δ h k:=by
 intro f hf hfix hm i
 have hz (j):δ (f.coeff j)=0:=by rw[←coeffDer_coeff,hfix,Polynomial.coeff_zero]
 have hr₀:h∈Banner.roof φ h.natDegree a w (w+1):=
  mem_palette.mpr ⟨le_rfl,fun j=>view_le _ _ _ _ _ (hr j)⟩
 refine constant_of_fixed hp hφ hn hd hv (ribbon_total hφ hh hf hr₀ i)
  (copies_pos hf) ha ?_ (hz i)
 by_contra hx
 change Transcendental K (f.coeff i) at hx
 obtain⟨P,hP,he⟩:=cubic_graph hp hn (cap_equiv.mp ht.le) hq
 have hy:Transcendental K (axis φ 2):=axis_trans (independent hp hn) 2
 have hL:P.leadingCoeff≠0:=Polynomial.leadingCoeff_ne_zero.mpr
  (fun he=>by rw[he,Polynomial.natDegree_zero] at hP;omega)
 have hs:Top (axis φ 2) 3 (axis φ 3) P.leadingCoeff:=by
  have hg:=Top.poly (axis φ 2) (P:=P) le_rfl
  rwa[he,Polynomial.coeff_natDegree,hP] at hg
 rcases choice hs hL hy hr with low|⟨d,c,A,hc,hA,hl,hsmall⟩
 · obtain⟨s,hi⟩:=single φ δ _ (hz i) hx
   have:=independent_copy hp hφ hn ht hh hf low hx hi
   omega
 obtain⟨u,hu,htrans⟩:=symbol hp hφ hn hd ht hP he hh hf (hz i) hr hm hx
 have hregular (j):∃u:K,Top (axis φ 2) 0 (f.coeff j) u:=by
  by_cases h:IsAlgebraic K (f.coeff j)
  · obtain⟨u,hu⟩:=pure_simple hy (graph_mem hφ he _) h
    exact⟨u,by rw[hu];exact Top.const ..⟩
  obtain⟨u,hu,_⟩:=symbol hp hφ hn hd ht hP he hh hf (hz j) hr hm h
  exact⟨u,hu⟩
 exact hm.not_ge (Crest18.bound hy ground_all hc hA hl hsmall
  (good hh hf).2.1 hregular hu htrans ⟨rest h f,(Pool.join hf).symm⟩)
end Aster71.Banner.Ridge18
end
end
section
/-! Three rank bounds for the degree-one branch with full boxes. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Banner.Ridge18
open Finset Module Biv Contact Census Plane Pool Deck Gauge MvPolynomial Koala73.Geometry Koala73.Loom
open scoped Classical
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
 {a w n i p l k r:ℕ}{f h:Polynomial Φ}{V:Submodule E (Polynomial Φ)}
theorem flat_width(hn:pderiv 3 H≠0)(ht:Tilt18.width H=3)
  (hq:Banner.width H≤4):Angle18.width H=2:=by
 refine le_antisymm (Finset.sup_le fun ν hν=> ?_) (Angle18.width_lower hn)
 have h₁:Banner.tail ν≤4:=(highest Banner.scale H _ hν).trans hq
 have h₂:Tilt18.tail ν≤3:=(highest Tilt18.scale H _ hν).trans ht.le
 rw[Banner.tail_eq] at h₁
 rw[Tilt18.tail_eq] at h₂
 change Angle18.tail ν≤2
 rw[Angle18.tail_eq]
 omega
theorem tilt_le(φ:MvPolynomial Coord E →ₐ[E] Φ)(a w n:ℕ):
  Tilt18.tailView φ a w n≤Banner.tailView φ a w (w+1):=by
 apply Submodule.map_mono
 intro F hF
 refine Banner.tail_mem.mpr (fun x hx=> ?_)
 obtain⟨ha,hw,_⟩:=Tilt18.strip_mem.mp (Tilt18.tail_mem.mp hF x hx)
 exact Banner.strip_mem.mpr ⟨ha,hw,by rw[Banner.tail_eq];rw[ord_eq] at hw;omega⟩
theorem as_tilt(hr:h∈Banner.roof φ l a w (w+1)):
  ∀j,h.coeff j∈Tilt18.tailView φ a w (w+1):=by
 intro j
 obtain⟨P,hP,he⟩:=(mem_palette.mp hr).2 j
 refine⟨P,Tilt18.tail_mem.mpr (fun x hx=> ?_),he⟩
 obtain⟨ha,hw,_⟩:=Banner.strip_mem.mp (Banner.tail_mem.mp hP x hx)
 exact Tilt18.strip_mem.mpr ⟨ha,hw,by rw[Tilt18.tail_eq];rw[ord_eq] at hw;omega⟩
theorem as_angle(hr:h∈Banner.roof φ l a w (w+1)):
  h∈Angle18.roof φ l a w (2*w/3+1):=by
 refine mem_palette.mpr ⟨(mem_palette.mp hr).1,fun j=> ?_⟩
 obtain⟨P,hP,he⟩:=(mem_palette.mp hr).2 j
 refine⟨P,Angle18.tail_mem.mpr (fun x hx=> ?_),he⟩
 obtain⟨ha,hw,_⟩:=Banner.strip_mem.mp (Banner.tail_mem.mp hP x hx)
 exact Angle18.strip_mem.mpr ⟨ha,hw,by rw[Angle18.tail_eq];rw[ord_eq] at hw;omega⟩
theorem tilt_guard[CharP Φ p](hp:Banner.principal φ H)(hφ:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 H)≠0)(hd:Follows φ H d₀ δ)
  (hv:H.totalDegree<p)(ha:H.totalDegree*a<p)(ht:Tilt18.width H=3)
  (hh:h≠0)(hr:∀j,h.coeff j∈Tilt18.tailView φ a w (k+1)):
  Guarded E δ h k:=by
 intro f hf he hm i
 have hz:δ (f.coeff i)=0:=by rw[←coeffDer_coeff,he,Polynomial.coeff_zero]
 have h₀:h∈Banner.roof φ h.natDegree a w (w+1):=
  mem_palette.mpr ⟨le_rfl,fun j=>tilt_le _ _ _ _ (hr j)⟩
 refine constant_of_fixed hp hφ hn hd hv (ribbon_total hφ hh hf h₀ i)
  (copies_pos hf) ha ?_ hz
 by_contra htr
 obtain⟨x,hx⟩:=single φ δ _ hz htr
 have:=independent_copy hp hφ hn ht hh hf hr htr hx
 omega
variable[Infinite E][CharP Φ p]
theorem narrow_guard(hk:0<k)(hl:l<p)
  (hv:V≤Banner.roof φ l a w (w+1))(hbad:∀P∈V,P≠0→ ¬Guarded E δ P k)
  {U:Submodule E Φ}(hu:U≤Banner.tailView φ a w (w+1))
  (ht:∀P:Polynomial Φ,P≠0→(∀i,P.coeff i∈U)→Guarded E δ P k):
  finrank E V≤(l-k)*(finrank E (Banner.tailView φ a w (w+1))-finrank E U):=by
 letI:Module.Finite E V:=Submodule.finiteDimensional_of_le hv
 refine Divisor18.narrow hu hk hl (fun _ h=>(mem_palette.mp (hv h)).1)
  (fun _ h=>(mem_palette.mp (hv h)).2) ?_
 intro P hP hne
 have hb:=hbad P hP hne
 unfold Guarded at hb
 push Not at hb
 obtain⟨f,hf,he,hm,i,hi⟩:=hb
 refine⟨f,hf,hm,?_⟩
 intro R hR hmem hf'
 exact le_of_not_gt (fun hg=>hi (ht R hR hmem f hf' he hg i))
theorem ridge(hk:0<k)(hl:l<p)
  (hp:Banner.principal φ H)(hφ:Fractions φ.toRingHom)(hn:φ (pderiv 3 H)≠0)
  (hd:Follows φ H d₀ δ)(hv:H.totalDegree<p)(hc:H.totalDegree*a<p)
  (ht:Tilt18.width H=3)(hq:4<Banner.width H)
  (hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w)
  (ha:w≤a)(hr:w-idx H≤a-H.totalDegree)
  (hs:V≤Banner.roof φ l a w (w+1))(hbad:∀P∈V,P≠0→ ¬Guarded E δ P k):
  finrank E V≤left a w H.totalDegree (idx H) l k:=by
 unfold left
 rw[←Angle18.rank_main hp hh hb hu ha hr,←rank_eq hp hh hb hu ht hq ha hr]
 exact narrow_guard hk hl hs hbad (view_le ..)
  (fun _=>guarded hp hφ hn hd hv hc ht hq)
def tiltLeft(a w b u l k:ℕ):=
 (l-k)*(massFast a w-massFast (a-b) (w-u)-
  (Tilt18.prefix a w (k+1)-Tilt18.prefix (a-b) (w-u) (k+1-3)))
theorem tilt_pay(hk:0<k)(hl:l<p)
  (hp:Banner.principal φ H)(hφ:Fractions φ.toRingHom)(hn:φ (pderiv 3 H)≠0)
  (hd:Follows φ H d₀ δ)(hv:H.totalDegree<p)(hc:H.totalDegree*a<p)
  (ht:Tilt18.width H=3)(hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w)
  (ha:w≤a)(hr:w-idx H≤a-H.totalDegree)
  (hs:V≤Banner.roof φ l a w (w+1))(hbad:∀P∈V,P≠0→ ¬Guarded E δ P k):
  finrank E V≤tiltLeft a w H.totalDegree (idx H) l k:=by
 have hx:=Tilt18.tail_rank_sum hp hh hb hu (k+1)
 rw[ht,Tilt18.prefix_eq ha,Tilt18.prefix_eq hr] at hx
 unfold tiltLeft
 rw[←Angle18.rank_main hp hh hb hu ha hr,←hx,Nat.add_sub_cancel]
 exact narrow_guard hk hl hs hbad (tilt_le ..)
  (fun _=>tilt_guard hp hφ hn hd hv hc ht)
theorem flat_pay(hk:0<k)(hl:l<p)
  (hp:Banner.principal φ H)(hφ:Fractions φ.toRingHom)(hn:φ (pderiv 3 H)≠0)
  (hd:Follows φ H d₀ δ)(hv:H.totalDegree<p)(hc:H.totalDegree*a<p)
  (ht:Tilt18.width H=3)(hq:Banner.width H≤4)
  (hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w)
  (ha:w≤a)(hr:w-idx H≤a-H.totalDegree)
  (hs:V≤Banner.roof φ l a w (w+1))(hbad:∀P∈V,P≠0→ ¬Guarded E δ P k):
  finrank E V≤Angle18.left a w H.totalDegree (idx H) 2 1 l k:=by
 have hq':=flat_width (show pderiv 3 H≠0 from fun h=>hn (by rw[h,map_zero])) ht hq
 rw[←hq']
 exact Divisor18.angle hk hl (by decide) hp hφ hn hh hb hu ha hr hs
  (fun _ hP hne=>Divisor18.witness hp hφ hn hd hv hc (single φ δ) hne (hs hP) (hbad _ hP hne))
end Aster71.Banner.Ridge18
end
section
/-! The reciprocal chart bounds every exponent of a relation, without a
restriction on the degree of the last coordinate or the characteristic. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck Gauge Pool MvPolynomial Koala73.Geometry Koala73.Loom Finset
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H P Q:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ D:Derivation ℤ Φ Φ}
 {x y z:Φ}{c n m:ℕ}
namespace Slope18
def reciprocal(φ:MvPolynomial Coord E →ₐ[E] Φ):=
 Algebra.adjoin (base φ 2) ({(axis φ 2)⁻¹}:Set Φ)
theorem inv_axis(φ:MvPolynomial Coord E →ₐ[E] Φ):(axis φ 2)⁻¹∈reciprocal φ:=
 Algebra.subset_adjoin (Set.mem_singleton _)
theorem inv_base(hx:x∈base φ 2):x∈reciprocal φ:=
 (reciprocal φ).algebraMap_mem ⟨x,hx⟩
/-- With D' = X₂⁻¹D the base field moves polynomially in X₂⁻¹. -/
theorem inv_motion(hf:Flow φ d₀ D)(hx:axis φ 2≠0)(e:base φ 2):
  ((axis φ 2)⁻¹•D) (algebraMap (base φ 2) Φ e)∈reciprocal φ:=by
 let U:=(axis φ 2)⁻¹•D
 have hu (a:Φ):U a=(axis φ 2)⁻¹*D a:=rfl
 change U e.val∈reciprocal φ
 refine IntermediateField.adjoin_induction (F:=E) (motive:=fun x _=>U x∈reciprocal φ)
  ?_ ?_ ?_ ?_ ?_ e.property
 · rintro _ ⟨i,hi,rfl⟩
   obtain⟨hi,hj⟩:=hi
   rcases (show i=0∨i=1 by omega) with rfl|rfl
   · rw[hu,hf.next 0 (by decide)]
     exact mul_mem (inv_axis φ) (inv_base (base_axis φ (j:=1) ⟨by decide,by decide⟩))
   rw[hu,hf.next 1 (by decide)]
   change (axis φ 2)⁻¹*axis φ 2∈reciprocal φ
   rw[inv_mul_cancel₀ hx]
   exact one_mem _
 · intro a
   rw[hu,hf.start]
   exact mul_mem (inv_axis φ) (inv_base ((base φ 2).algebraMap_mem _))
 · intro x y _ _ ha hb
   rw[map_add]
   exact add_mem ha hb
 · intro x ha h
   rw[U.leibniz_inv,smul_eq_mul]
   exact mul_mem (neg_mem (pow_mem (inv_base (inv_mem ha)) _)) h
 intro x y ha hb h k
 rw[U.leibniz,smul_eq_mul,smul_eq_mul]
 exact add_mem (mul_mem (inv_base ha) k) (mul_mem (inv_base hb) h)
theorem inverse_integral(hf:Flow φ d₀ D)(hx:axis φ 2≠0)
  (ht:Transcendental (base φ 2) z)(hz:D z=0)
  (hs:axis φ 2∈IntermediateField.adjoin (base φ 2) {z}):
  IsIntegral (reciprocal φ) (axis φ 3/(axis φ 2)^3):=by
 let U:=(axis φ 2)⁻¹•D
 have hu:U z=0:=by change (axis φ 2)⁻¹*D z=0;rw[hz,mul_zero]
 have hh:=RegularMotion.derivative_integral ht hu
  (fun a=>integral_mem (reciprocal φ) ((reciprocal φ).algebraMap_mem a))
  (fun a=>integral_mem (reciprocal φ) (inv_motion hf hx a))
  (inv_mem hs) (integral_mem (reciprocal φ) (inv_axis φ))
 have he: -U (axis φ 2)⁻¹=axis φ 3/(axis φ 2)^3:=by
  change -((axis φ 2)⁻¹*D (axis φ 2)⁻¹)=_
  rw[D.leibniz_inv,smul_eq_mul,hf.next 2 (by decide),div_eq_mul_inv,←inv_pow]
  change -((axis φ 2)⁻¹*(-(axis φ 2)⁻¹^2*axis φ 3))=_
  ring
 rw[←he]
 exact hh.neg
theorem reciprocal_lift(hx:axis φ 2≠0)(ha:x∈reciprocal φ):
  Lifted φ true 0 x:=by
 refine Algebra.adjoin_induction (p:=fun x _=>Lifted φ true 0 x)
  ?_ (fun e=>Lifted.base e.property) (fun _ _ _ _=>Lifted.add)
  (fun _ _ _ _=>Lifted.mul) ha
 rintro _ rfl
 refine⟨1,MvPolynomial.X 2,kept_iff.mp (WeightCap.var 2),hx,?_,by simp,by simp,?_⟩
 · rw[map_one]
   exact(inv_mul_cancel₀ hx).symm
 intro _
 rw[cost_low _ (kept_iff.mp WeightCap.one),degreeOf_one]
 exact Nat.zero_le _
theorem inverse_tail(hx:axis φ 2≠0)
  (h:IsIntegral (reciprocal φ) (axis φ 3/(axis φ 2)^3)):
  ∃n:ℕ,0<n∧Lifted φ true (n-1) (-((axis φ 3/(axis φ 2)^3)^n)):=by
 apply Lifted.integral h
 · intro a
   exact reciprocal_lift hx a.property
 have h₂:active (MvPolynomial.X 2:MvPolynomial Coord E) 2:=kept_iff.mp (WeightCap.var 2)
 have h₂':active ((MvPolynomial.X 2:MvPolynomial Coord E)^3) 2:=
  kept_iff.mp ((kept_iff.mpr h₂).pow 3)
 refine⟨MvPolynomial.X 3,MvPolynomial.X 2^3,h₂',?_,?_,by rw[degreeOf_X_self],by simp,?_⟩
 · rw[map_pow]
   exact pow_ne_zero _ hx
 · rw[map_pow]
   exact(div_mul_cancel₀ _ (pow_ne_zero 3 hx)).symm
 intro _
 rw[degreeOf_X_self_pow]
 exact cap_equiv.mpr (WeightCap.var 3)
/-- Raising the last weight by c can add at most c times the last degree. -/
theorem shift_cost(P:MvPolynomial Coord E)(c:ℕ):
  cost (c+3) P≤cost 3 P+c*P.degreeOf 3:=by
 apply cost_upper
 intro ν hν
 rw[add_mul,add_comm (c*ν 3),←add_assoc]
 exact Nat.add_le_add (cost_lower 3 hν) (Nat.mul_le_mul_left _ (le_degreeOf_of_mem_support 3 hν))
theorem strict_cost(h:cost c Q<cost c P):cost c P≤cost c (P+Q):=by
 have hu:cost c (P+Q-Q)≤ max (cost c (P+Q)) (cost c Q):=
  cap_equiv.mpr ((cap_equiv.mp (le_max_left _ _)).sub (cap_equiv.mp (le_max_right _ _)))
 rw[add_sub_cancel_right] at hu
 exact(le_max_iff.mp hu).resolve_right h.not_ge
/-- Saturation of the shift bound passes to every nonzero factor. -/
theorem shift_factor(hn:P≠0)(hd:H∣P)
  (h:cost 3 P+c*P.degreeOf 3≤cost (c+3) P):
  cost 3 H+c*H.degreeOf 3≤cost (c+3) H:=by
 obtain⟨R,rfl⟩:=hd
 have ha:=left_ne_zero_of_mul hn
 have hb:=right_ne_zero_of_mul hn
 rw[cost_mul _ ha hb,degreeOf_mul_eq ha hb,mul_add,cost_mul _ ha hb] at h
 have:=shift_cost R c
 omega
theorem inverse_shift(hp:Banner.principal φ H)(hx:axis φ 2≠0)
  (hi:IsIntegral (reciprocal φ) (axis φ 3/(axis φ 2)^3))(hc:0<c):
  cost 3 H+c*H.degreeOf 3≤cost (c+3) H:=by
 obtain⟨n,hn,P,Q,hq,hQ,he,hp',_,hw⟩:=inverse_tail hx hi
 let T:=P*MvPolynomial.X 2^(3*n)
 let F:=Q*MvPolynomial.X 3^n+T
 have hQ':Q≠0:=fun e=>hQ (by rw[e,map_zero])
 have ht:T.degreeOf 3<n:=by
  refine(degreeOf_mul_le ..).trans_lt ?_
  rw[degreeOf_X_pow_of_ne _ (by decide)]
  omega
 have hd:F.degreeOf 3=n:=degree_relation hq hQ' ht
 have hF:F≠0:=by intro e;rw[e,degreeOf_zero] at hd;omega
 have hdiv:H∣F:=(hp F).mp (by
  unfold F T
  rw[map_add,map_mul,map_mul,map_pow,map_pow,he,div_pow,pow_mul]
  change φ Q*axis φ 3^n+(-(axis φ 3^n/((axis φ 2)^3)^n)*φ Q) *
   ((axis φ 2)^3)^n=0
  rw[neg_mul,neg_mul,mul_right_comm (_/_),div_mul_cancel₀ _ (pow_ne_zero _ (pow_ne_zero _ hx))]
  ring)
 have ht₃:cost 3 T≤Q.degreeOf 2+3*n:=by
  have h₂:WeightCap (scale 3) 1 (MvPolynomial.X 2:MvPolynomial Coord E):=WeightCap.var _
  apply mul_cost (hw rfl)
  exact cap_equiv.mpr ((h₂.pow _).mono (by rw[mul_one]))
 have hu:cost 3 F≤Q.degreeOf 2+3*n:=add_cost (cost_head hq hQ' 3 n).le ht₃
 have hl:Q.degreeOf 2+(c+3)*n≤cost (c+3) F:=by
  rw[←cost_head hq hQ' (c+3) n]
  apply strict_cost
  rw[cost_head hq hQ',add_mul]
  have hs:=shift_cost T c
  have hc':=Nat.mul_lt_mul_of_pos_left ht hc
  omega
 apply shift_factor hF hdiv
 rw[hd]
 rw[add_mul] at hl
 omega
end Slope18
open Slope18
/-- At every monomial the degree in X₂ is at most three times the
distance from the top degree in X₃. -/
theorem support_of_not_multiplicity(hp:Banner.principal φ H)
  (hn:φ (pderiv 3 H)≠0)(hd:Follows φ H d₀ δ)
  (hm:¬ Multiplicity φ δ 2):
  ∀ν∈H.support,ν 2+3*ν 3≤3*H.degreeOf 3:=by
 obtain⟨D,hD,hf⟩:=has_flow hd hn
 obtain⟨z,hz,ht,hs⟩:=fixed_generator hm
 have hx:Transcendental (base φ 2) (axis φ 2):=axis_trans (independent hp hn) 2
 have hi:=inverse_integral hD hx.ne_zero ht (hf _ hz) hs
 obtain⟨c,hc,ha⟩:=affine_cost hp (affine_integral hD ht (hf _ hz) hs)
 have hh:=(inverse_shift hp hx.ne_zero hi hc).trans ha
 rw[add_mul] at hh
 intro ν hν
 exact(cost_lower 3 hν).trans (by omega)
theorem width_of_not_multiplicity(hp:Banner.principal φ H)
  (hn:φ (pderiv 3 H)≠0)(hd:Follows φ H d₀ δ)
  (hm:¬ Multiplicity φ δ 2):Banner.width H≤6*H.degreeOf 3:=by
 apply cap_equiv.mpr
 intro ν hν
 change Banner.tail ν≤_
 rw[Banner.tail_eq]
 have:=support_of_not_multiplicity hp hn hd hm ν hν
 omega
theorem degree_multiplicity(hp:Banner.principal φ H)
  (hn:φ (pderiv 3 H)≠0)(hd:Follows φ H d₀ δ):
  Multiplicity φ δ 2∨Banner.width H≤6*H.degreeOf 3:=
 or_iff_not_imp_left.mpr (width_of_not_multiplicity hp hn hd)
end Aster71.Plane
end
end
section
/-! Direct integration of any proven rank ceilings at a list of tariff nodes. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Banner.Ledger18
open Finset Module Contact Biv
open scoped Classical
variable{a b c d e l m n r t u w i j:ℕ}
variable{E M:Type} [Field E][AddCommGroup M][Module E M]
 {Q:Submodule E M}{W:ℕ→ Submodule E M}
 {N:ℕ→ℕ→Bool}{L:ℕ→ℕ}{P:ℕ→M→ Prop}
 {xs:List (ℕ×ℕ)}{o:Swell.Tiers}
/-- The terminal price is z, the current price y, and x is the current rank ceiling. -/
def fee(L:ℕ→ℕ)(z:ℕ):ℕ→ℕ→ List (ℕ×ℕ)→ℕ
 | x,y,[]=>(z-y)*x
 | x,y,p::ps=>(p.2-y)*x+fee L z (L p.1) p.2 ps
def path(N:ℕ→ℕ→Bool)(z:ℕ):ℕ→ List (ℕ×ℕ)→Bool
 | y,[]=>decide (y≤z)
 | y,p::ps=>decide (y≤p.2) && N p.1 p.2 && path N z p.2 ps
def test(o:Swell.Tiers)(N:ℕ→ℕ→Bool)(L:ℕ→ℕ)(x l t:ℕ):Bool:=
 N t o.z && path N o.z 0 o.levels &&
  decide (fee L o.z x 0 o.levels≤(l+1)*o.cap)
theorem region(hf:∀i,Module.Finite E (W i))(hw:Antitone W)
  (h:finrank E (W i)≤a)(j:ℕ):
  ∑r∈Ico i j,finrank E (W r)≤(j-i)*a:=by
 have hi:=hf i
 refine le_trans (sum_le_sum (fun r hr=>
  (Submodule.finrank_mono (hw (mem_Ico.mp hr).1)).trans h)) ?_
 rw[sum_const,Nat.card_Ico,smul_eq_mul]
theorem integrate(hf:∀i,Module.Finite E (W i))(hw:Antitone W)
  (h:finrank E (W i)≤a)(hpath:path N j i xs=true)
  (hbound:∀k y,N k y=true→finrank E (W y)≤L k):
  i≤j∧ ∑r∈Ico i j,finrank E (W r)≤fee L j a i xs:=by
 induction xs generalizing i a with
 | nil=>
  rw[path,decide_eq_true_eq] at hpath
  exact⟨hpath,region hf hw h j⟩
 | cons p ps ih=>
  simp only[path,Bool.and_eq_true,decide_eq_true_eq] at hpath
  obtain⟨⟨hle,hp⟩,hs⟩:=hpath
  obtain⟨hj,hh⟩:=ih (hbound _ _ hp) hs
  refine⟨hle.trans hj,?_⟩
  rw[←sum_Ico_consecutive _ hle hj,fee]
  exact Nat.add_le_add (region hf hw h p.2) hh
variable{k:Type} [Field k]{H:Form k}{V:Submodule k (Labels k)}
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {z:Labels k→M}
theorem sieve[Module.Finite k V][Module.Finite E Q]
  (hz:faithful H E z)(hv:V≤physically k l a w d n)
  (hQ:∀h∈V,z h∈Q)(hr:finrank E Q≤b)
  (htest:test o N L b l t=true)
  (hbound:∀i y,N i y=true→ ∀S:Submodule E M,S≤Q →
    (∀h∈S,h≠0→ ¬P i h)→finrank E S≤L i)
  (hend:∀h∈Q,h≠0→ P t h)
  (hp:(l+1)*o.cap+(l+1)*columns (a-H.totalDegree) (w-Raw.index H)
   (w-Raw.index H) d (n-Raw.altitude d H)<finrank k V):
  ∃i y,N i y=true∧ ∃h∈fleet E z (layer V H l a w d n y),h∈Q∧h≠0∧P i h:=by
 let W:=fun r=>fleet E z (layer V H l a w d n r)
 have hw:Antitone W:=fun _ _ h=>slower h
 have hle (r:ℕ):W r≤Q:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨h,hh,rfl⟩
  exact hQ h hh.1
 have hfin (r:ℕ):Module.Finite E (W r):=Submodule.finiteDimensional_of_le (hle r)
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at htest
 obtain⟨⟨ht,hpath⟩,hcost⟩:=htest
 by_contra! hbad
 have hc:∀i y,N i y=true→finrank E (W y)≤L i:=
  fun i y h=>hbound i y h _ (hle y) (fun v hv he=>hbad i y h v hv (hle _ hv) he)
 have hi:=(Submodule.finrank_mono (hle 0)).trans hr
 have hsum:=(integrate hfin hw hi hpath hc).2.trans hcost
 rw[Nat.Ico_zero_eq_range] at hsum
 have h₀:∀h∈layer V H l a w d n o.z,Polynomial.C H∣h:=by
  intro h hh
  apply zero_factor hz
  by_contra he
  exact hbad t _ ht _ (enters hh) (hQ _ hh.1) he (hend _ (hQ _ hh.1) he)
 refine hp.not_ge (layer_due hz hv (bill:=fun r=>finrank E (W r)) ?_ h₀ hsum)
 intro r _ m f hf hi
 have hf₀:=hfin r
 have hs:Submodule.span E (Set.range fun j=>z (f j))≤W r:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact enters (hf i)
 have hr:=Submodule.finrank_mono hs
 rwa[finrank_span_eq_card hi,Fintype.card_fin] at hr
end Aster71.Banner.Ledger18
end
section
/-! Rank arithmetic and archive interpolation for the three linear paths. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Swell.Direct18
open Finset Module Biv Contact Census Plane Pool Deck Gauge MvPolynomial Koala73.Geometry Koala73.Loom
open Banner Raw
open scoped Classical
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{P₀:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ₀:Derivation ℤ Φ Φ}
 {a b u w n i p l j m e c d:ℕ}{f h:Polynomial Φ}{V:Submodule E (Polynomial Φ)}
 {o:Tiers}{row:Lane18}
def initial(a w b u l:ℕ):=(l+1)*(massFast a w-massFast (a-b) (w-u))
def last(d w:ℕ):=if d=4 then 2*w/3 else w
def limit(d a w b u l k:ℕ):=
 if d=4 then Angle18.left a w b u 2 1 l k
 else if d=6 then Ridge18.left a w b u l k
 else Ridge18.tiltLeft a w b u l k
def test(o:Tiers)(row:Lane18)(d b u a w l e p:ℕ):Bool:=
 decide (0<e∧b*a<2130706433∧l<4000000) &&
 Ledger18.test o (Lane18.nodeTest row b u a w l e p)
  (limit d a w b u l) (initial a w b u l) l (last d w)
def Fits(d:ℕ)(H:MvPolynomial Coord E):Prop:=
 d=3∨(d=4∧width H≤4)∨(d=6∧4<width H)
theorem endpoint[CharP Φ 2130706433]
  (hp:principal φ P₀)(hφ:Fractions φ.toRingHom)(hn:φ (pderiv 3 P₀)≠0)
  (hd:Follows φ P₀ d₀ δ₀)(hv:P₀.totalDegree<2130706433)
  (hc:P₀.totalDegree*a<2130706433)(ht:Tilt18.width P₀=3)(hf:Fits d P₀)
  (hr:h∈roof φ l a w (w+1))(hh:h≠0):Guarded E δ₀ h (last d w):=by
 unfold last
 split
 · rename_i he
   have hq:width P₀≤4:=by unfold Fits at hf;omega
   have hi:=Ridge18.flat_width
    (show pderiv 3 P₀≠0 from fun h=>hn (by rw[h,map_zero])) ht hq
   exact Angle18.guarded hp hφ hn hd hv hc (single φ δ₀) (by rw[hi];omega) hh
    (Ridge18.as_angle hr)
 exact Ridge18.tilt_guard hp hφ hn hd hv hc ht hh (Ridge18.as_tilt hr)
theorem rank[Infinite E][CharP Φ 2130706433]
  (hp:principal φ P₀)(hφ:Fractions φ.toRingHom)(hn:φ (pderiv 3 P₀)≠0)
  (hd:Follows φ P₀ d₀ δ₀)(hv:P₀.totalDegree<2130706433)
  (hc:P₀.totalDegree*a<2130706433)(ht:Tilt18.width P₀=3)(hf:Fits d P₀)
  (hh:P₀≠0)(hb:P₀.totalDegree≤a)(hu:idx P₀≤w)
  (ha:w≤a)(hr:w-idx P₀≤a-P₀.totalDegree)
  (hl:l<2130706433)(hi:0< i)
  (hs:V≤roof φ l a w (w+1))(hbad:∀P∈V,P≠0→ ¬Guarded E δ₀ P i):
  finrank E V≤limit d a w P₀.totalDegree (idx P₀) l i:=by
 rcases hf with rfl|⟨rfl,hq⟩|⟨rfl,hq⟩
 · exact Ridge18.tilt_pay hi hl hp hφ hn hd hv hc ht hh hb hu ha hr hs hbad
 · exact Ridge18.flat_pay hi hl hp hφ hn hd hv hc ht hq hh hb hu ha hr hs hbad
 exact Ridge18.ridge hi hl hp hφ hn hd hv hc ht hq hh hb hu ha hr hs hbad
variable{k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][Infinite E][CharP Φ 2130706433]
 {R H:Form k}{D:Polynomial k}{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
 {π:Labels k →ₗ[k] Labels k}{δ:ℕ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
theorem interpolate(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hp:∀P∈rack k l a w,π P∈rack k l a w)
  (hf:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hφ:principal φ (toE H))(hr:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 (toE H))≠0)(hd:Follows φ (toE H) d₀ δ₀)
  (hv:(toE H).totalDegree<2130706433)(ht:Tilt18.width (toE H)=3)
  (hfit:Fits d (toE H))(hcheck:test o row d H.totalDegree (Raw.index H) a w l e p=true)
  (hM:Funding H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree l a w m e δ o.cap):
  ∃i y,Lane18.nodeTest row H.totalDegree (Raw.index H) a w l e p i y=true ∧
   ∃h∈towerSpace φ pin msg (fun i=>m-e*μ i) H D π l a w (131071+D.natDegree)
   (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a) y,
   h∈roof φ l a w (w+1)∧h≠0∧Guarded E δ₀ h i:=by
 have h₁:=archive_surplus hh hD hM.large hM.small hM.labels hp hf hc hM.meter hM.whole hM.extra
 have hne:(toE H)≠0:=base_ne hh.prime.ne_zero
 have h₂:(toE H).totalDegree≤a:=(base_degree _).le.trans hM.meter.size
 have h₃:idx (toE H)≤w:=(base_index _).le.trans hM.meter.width
 have h₄:w-idx (toE H)≤a-(toE H).totalDegree:=by rw[base_degree,base_index];exact hM.small
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at hcheck
 obtain⟨⟨he,hc',hl⟩,hcheck⟩:=hcheck
 have hsm:(toE H).totalDegree*a<2130706433:=by rwa[base_degree]
 refine Ledger18.sieve (Q:=roof φ l a w (w+1)) (P:=fun i h=>Guarded E δ₀ h i)
  (project_faithful hφ hh) archive_le (fun P hP=>project_cap φ (physically_le (archive_le hP)))
  ?_ hcheck ?_ (fun _=>endpoint hφ hr hn hd hv hsm ht hfit) h₁
 · rw[roof,palette_dim,Angle18.rank_main hφ hne h₂ h₃ hM.large h₄,base_degree,base_index]
   exact le_rfl
 intro i y hnode S hs hbad
 have hi:0< i:=by
  simp only[Lane18.nodeTest,Bool.and_eq_true,decide_eq_true_eq] at hnode
  exact hnode.1.1.1
 have hx:=rank hφ hr hn hd hv hsm ht hfit hne h₂ h₃ hM.large h₄ (hl.trans (by decide)) hi hs hbad
 rwa[base_degree,base_index] at hx
end Aster71.Swell.Direct18
end
section
/-! Rank limits for the standard and (1,2) cuts. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2100000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Swell.Angular18
open Finset Module Biv Contact Census Plane Pool Deck Gauge MvPolynomial Koala73.Geometry Koala73.Loom
open Banner Raw Divisor18
open scoped Classical
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ₀:Derivation ℤ Φ Φ}
 {a b u w n i p l j m e c d q r k:ℕ}{f h:Polynomial Φ}{V:Submodule E (Polynomial Φ)}
 {o:Tiers}{row:Lane18}
def worst(lo:ℕ)(f:ℕ→ℕ):ℕ→ℕ
 | 0=>f lo
 | n+1=>max (worst lo f n) (f (lo+n+1))
theorem worst_le{f:ℕ→ℕ}(hn:i≤j)(hh:j≤q):f j≤worst i f (q-i):=by
 have h (n:ℕ) (hij:j≤ i+n):f j≤worst i f n:=by
  induction n with
  | zero=>rw[show j=i by omega,worst]
  | succ n ih=>
   rw[worst]
   rcases le_or_gt j (i+n) with h'|h'
   · exact le_max_of_le_left (ih h')
   exact le_max_of_le_right (le_of_eq (congrArg f (by omega)))
 exact h _ (by omega)
def stop(w u q r k:ℕ):=min (w-u) ((6*r*(k+1)-1)/q)
def cut(a w b u q r k:ℕ):=
 let n:=stop w u q r k
 if q<n then prefixMass a w n-prefixMass (a-b) (w-u) (n-q) else 0
def due(a w b u q r l k:ℕ):=
 (l-k)*(massFast a w-massFast (a-b) (w-u)-cut a w b u q r k)
def many(d u w k:ℕ):=if 6<d∧u*w<d*(k+1) then 2 else 1
def limit(d q c a w b u l k:ℕ):=
 let x:=many d u w k
 min (worst 6 (fun j=>due a w b u j x l k) (q-6))
   (worst 4 (fun j=>Angle18.left a w b u j x l k) (c-4))
def last(d q u w:ℕ):=
 if 6<d then max (q*w/12) (min (q*w/6) (u*w/d)) else q*w/6
def test(o:Tiers)(row:Lane18)(d c b u a w l e p:ℕ):Bool:=
 decide (0<e∧12*b*a<2130706433∧l<4000000) &&
 Ledger18.test o (Lane18.nodeTest row b u a w l e p)
  (limit d row.q c a w b u l) (Direct18.initial a w b u l) l (last d row.q u w)
theorem last_lt(d q u w:ℕ):
  q*w<6*many d u w (last d q u w)*(last d q u w+1):=by
 by_cases hd:6<d
 · rw[last,if_pos hd,many]
   split
   · omega
   · rename_i h
     have hi:max (q*w/12) (min (q*w/6) (u*w/d))+1≤u*w/d:=
      (Nat.le_div_iff_mul_le (by omega:0<d)).mpr (by rw[mul_comm];omega)
     omega
 rw[last,if_neg hd,many,if_neg (fun h=>hd h.1)]
 omega
theorem positive(d u w k:ℕ):0<many d u w k:=by unfold many;split<;>decide
theorem cut_le(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)
  (hu:idx H≤w)(ha:w≤a)(hw:w-idx H≤a-H.totalDegree):
  cut a w H.totalDegree (idx H) (width H) r k ≤
   finrank E (tailView φ a w (stop w (idx H) (width H) r k+1)):=by
 unfold cut
 dsimp only
 split
 · rename_i hq
   have hle:stop w (idx H) (width H) r k≤w-idx H:=min_le_left ..
   have h:=tail_rank_sum hp hh hb hu (stop w (idx H) (width H) r k+1)
   rw[show stop w (idx H) (width H) r k+1-width H =
      stop w (idx H) (width H) r k-width H+1 by omega,
     prefix_eq ha (by omega) (by omega),prefix_eq hw (by omega) (by omega)] at h
   omega
 exact Nat.zero_le _
theorem ordinary_due[Infinite E][CharP Φ p](hk:0<k)(hl:l<p)(hr:0<r)
  (hp:principal φ H)(hφ:Fractions φ.toRingHom)(hn:φ (pderiv 3 H)≠0)
  (hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w)(ha:w≤a)
  (hw:w-idx H≤a-H.totalDegree)(hv:V≤roof φ l a w (w+1))
  (hwit:∀P∈V,P≠0→ Witness φ r k P):
  finrank E V≤due a w H.totalDegree (idx H) (width H) r l k:=by
 have hle:stop w (idx H) (width H) r k≤w:=(min_le_left ..).trans (Nat.sub_le ..)
 have hs:width H*stop w (idx H) (width H) r k<6*r*(k+1):=by
  have h:=Nat.mul_le_mul_left (width H)
   (show stop w (idx H) (width H) r k≤(6*r*(k+1)-1)/width H from min_le_right ..)
  have h':=h.trans (Nat.mul_div_le _ _)
  have:0<6*r*(k+1):=by positivity
  omega
 refine(Divisor18.ordinary hk hl hp hφ hn hle hs hv hwit).trans ?_
 rw[due,Angle18.rank_main hp hh hb hu ha hw]
 exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (cut_le hp hh hb hu ha hw) _)
theorem dual[Infinite E][CharP Φ p](hk:0<k)(hl:l<p)
  (hp:principal φ H)(hφ:Fractions φ.toRingHom)(hn:φ (pderiv 3 H)≠0)
  (hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w)(ha:w≤a)
  (hw:w-idx H≤a-H.totalDegree)(hv:V≤roof φ l a w (w+1))
  (hwit:∀P∈V,P≠0→ Witness φ (many d (idx H) w k) k P)
  (hq:6≤width H)(hQ:width H≤q)(hc:4≤Angle18.width H)(hC:Angle18.width H≤c):
  finrank E V≤limit d q c a w H.totalDegree (idx H) l k:=by
 unfold limit
 have hr:=positive d (idx H) w k
 refine le_min ?_ ?_
 · exact(ordinary_due hk hl hr hp hφ hn hh hb hu ha hw hv hwit).trans (worst_le (f:=fun j=>due a w H.totalDegree (idx H) j (many d (idx H) w k) l k) hq hQ)
 exact(Divisor18.angle hk hl hr hp hφ hn hh hb hu ha hw hv hwit).trans (worst_le (f:=fun j=>Angle18.left a w H.totalDegree (idx H) j (many d (idx H) w k) l k) hc hC)
theorem endpoint(hp:principal φ H)(hφ:Fractions φ.toRingHom)(hn:φ (pderiv 3 H)≠0)
  (hQ:width H≤q)(hr:h∈roof φ l a w (w+1))(hh:h≠0):
  ¬Witness φ (many d u w (last d q u w)) (last d q u w) h:=by
 rintro ⟨f,hf,hd,i,hx,v,hi⟩
 have hc:Plane.Cut φ 2 Banner.scale (Banner.width H):=
  make_cut (by decide) (by decide) (by decide) (cap_equiv.mp le_rfl)
   ((hp H).mpr (dvd_refl _)) hn
 have hw:=hc.width_bound hφ (ribbon_factor hφ hh hf (last_cap hr) i) (trans_block hx hi)
 change many _ _ _ _*copies h f*(2*3)≤_ at hw
 apply(last_lt d q u w).not_ge
 exact(Nat.mul_le_mul_left _ hd).trans
  ((le_of_eq (by ring)).trans (hw.trans (Nat.mul_le_mul_right w hQ)))
end Aster71.Swell.Angular18
end
section
/-! Connecting the ordinary and angle rank limits to archive interpolation. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Swell.Angular18
open Finset Module Biv Contact Census Plane Pool Deck Gauge MvPolynomial Koala73.Geometry Koala73.Loom
open Banner Raw Divisor18
open scoped Classical
local notation "Coord" => Fin 4
variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {φ : MvPolynomial Coord E →ₐ[E] Φ} {P₀ : MvPolynomial Coord E}
  {d₀ : Derivation ℤ E E} {δ₀ : Derivation ℤ Φ Φ}
  {a b u w n i p l j m e c d : ℕ} {f h : Polynomial Φ} {V : Submodule E (Polynomial Φ)}
  {o : Tiers} {row : Lane18}


/-- Only large k in a plan with d>6 need any additional witness. -/
def Stronger (φ : MvPolynomial Coord E →ₐ[E] Φ) (δ₀ : Derivation ℤ Φ Φ) (b u d : ℕ) :=
  ∀ {a w l i : ℕ} {h : Polynomial Φ}, 0 < i → 12*b*a<2130706433 → l<4000000 →
    u*w < d*(i+1) → h∈roof φ l a w (w+1) → h≠0 → ¬Guarded E δ₀ h i →
    Witness φ 2 i h

structure Fits (φ : MvPolynomial Coord E →ₐ[E] Φ) (P₀ : MvPolynomial Coord E)
    (δ₀ : Derivation ℤ Φ Φ) (q c d : ℕ) : Prop where
  low : 6≤width P₀
  high : width P₀≤q
  lower : 4≤Angle18.width P₀
  upper : Angle18.width P₀≤c
  extra : 6<d → Stronger φ δ₀ P₀.totalDegree (idx P₀) d

variable {q : ℕ}

theorem Fits.of_degree (hd : P₀.degreeOf 3=2) (hq : width P₀≤q)
    (hc : Angle18.width P₀≤c)
    (he : 6<d → Stronger φ δ₀ P₀.totalDegree (idx P₀) d) :
    Fits φ P₀ δ₀ q c d := by
  obtain ⟨hw,hb⟩ := Angle18.width_band hd
  exact ⟨by omega,hq,hw,hc,he⟩

theorem Fits.short (hd : P₀.degreeOf 3=2) (hq : width P₀≤q) (hc : Angle18.width P₀≤c) :
    Fits φ P₀ δ₀ q c 6 := Fits.of_degree hd hq hc (fun h => by omega)

theorem Fits.regular (hd : P₀.degreeOf 3=2) (hq : width P₀≤q)
    (hn : ∀ ν∈P₀.support, ν 3=2 → ν 2=0)
    (he : 6<d → Stronger φ δ₀ P₀.totalDegree (idx P₀) d) :
    Fits φ P₀ δ₀ q (max 4 ((q+1)/2)) d :=
  Fits.of_degree hd hq ((Angle18.width_range hd hn).2.trans (by omega)) he

theorem detect [Infinite E] [CharP Φ 2130706433]
    (hφ : principal φ P₀) (hr : Fractions φ.toRingHom)
    (hn : φ (pderiv 3 P₀) ≠ 0) (hd : Follows φ P₀ d₀ δ₀)
    (hv : P₀.totalDegree<2130706433) (hfit : Fits φ P₀ δ₀ q c d)
    (hi : 0 < i) (hc : 12*P₀.totalDegree*a<2130706433) (hl : l<4000000)
    (h₀ : h∈roof φ l a w (w+1)) (hne : h≠0) (hbad : ¬Guarded E δ₀ h i) :
    Witness φ (many d (idx P₀) w i) i h := by
  unfold many
  split
  · rename_i he
    exact hfit.extra he.1 hi hc hl he.2 h₀ hne hbad
  rw [mul_assoc] at hc
  exact Divisor18.witness hφ hr hn hd hv (by omega) (single φ δ₀) hne h₀ hbad

theorem stronger_of_multiple [Infinite E] [CharP Φ 2130706433]
    (hφ : principal φ P₀) (hr : Fractions φ.toRingHom)
    (hn : φ (pderiv 3 P₀) ≠ 0) (hd : Follows φ P₀ d₀ δ₀)
    (hv : P₀.totalDegree<2130706433) (hm : Plane.Multiplicity φ δ₀ 2) :
    Stronger φ δ₀ P₀.totalDegree (idx P₀) d := by
  intro a w l i h _ hc _ _ h₀ hne hbad
  rw [mul_assoc] at hc
  exact Divisor18.witness hφ hr hn hd hv (by omega) hm hne h₀ hbad

variable {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [Infinite E] [CharP Φ 2130706433]
  {R H : Form k} {D : Polynomial k} {ι : Type} [Fintype ι] {pin msg : ι → k} {μ : ι → ℕ}
  {π : Labels k →ₗ[k] Labels k} {δ : ℕ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

theorem interpolate (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hp : ∀ P ∈ rack k l a w,π P ∈ rack k l a w)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (hφ : principal φ (toE H)) (hr : Fractions φ.toRingHom)
    (hn : φ (pderiv 3 (toE H)) ≠ 0) (hd : Follows φ (toE H) d₀ δ₀)
    (hv : (toE H).totalDegree<2130706433)
    (hfit : Fits φ (toE H) δ₀ row.q c d) (hcheck : test o row d c H.totalDegree (Raw.index H) a w l e p=true)
    (hM : Funding H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree l a w m e δ o.cap) :
    ∃ i y, Lane18.nodeTest row H.totalDegree (Raw.index H) a w l e p i y=true ∧
      ∃ h∈towerSpace φ pin msg (fun i => m-e*μ i) H D π l a w (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a) y,
      h∈roof φ l a w (w+1) ∧ h≠0 ∧ Guarded E δ₀ h i := by
  have h₁ := archive_surplus hh hD hM.large hM.small hM.labels hp hf hc hM.meter hM.whole hM.extra
  have hne : (toE H)≠0 := base_ne hh.prime.ne_zero
  have h₂ : (toE H).totalDegree≤a := (base_degree _).le.trans hM.meter.size
  have h₃ : idx (toE H)≤w := (base_index _).le.trans hM.meter.width
  have h₄ : w-idx (toE H)≤a-(toE H).totalDegree := by rw [base_degree,base_index]; exact hM.small
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at hcheck
  obtain ⟨⟨he,hc',hl⟩,hcheck⟩ := hcheck
  have hsm : 12*(toE H).totalDegree*a<2130706433 := by rwa [base_degree]
  have htest : Lane18.nodeTest row H.totalDegree (Raw.index H) a w l e p
      (last d row.q (Raw.index H) w) o.z=true := by
    have htest := hcheck
    simp only [Ledger18.test,Bool.and_eq_true] at htest
    exact htest.1.1
  have hpos : 0<last d row.q (Raw.index H) w := by
    simp only [Lane18.nodeTest,Bool.and_eq_true,decide_eq_true_eq] at htest
    exact htest.1.1.1
  refine Ledger18.sieve (Q:=roof φ l a w (w+1)) (P:=fun i h => Guarded E δ₀ h i)
    (project_faithful hφ hh) archive_le (fun P hP => project_cap φ (physically_le (archive_le hP)))
    ?_ hcheck ?_ ?_ h₁
  · rw [roof,palette_dim,Angle18.rank_main hφ hne h₂ h₃ hM.large h₄,base_degree,base_index]
    exact le_rfl
  · intro i y hnode S hs hbad
    have hi : 0 < i := by
      simp only [Lane18.nodeTest,Bool.and_eq_true,decide_eq_true_eq] at hnode
      exact hnode.1.1.1
    have hx := dual hi (hl.trans (by decide : 4000000<2130706433)) hφ hr hn hne h₂ h₃
      hM.large h₄ hs (fun v hv' hz => detect hφ hr hn hd hv hfit hi hsm hl (hs hv') hz (hbad v hv' hz))
      hfit.low hfit.high hfit.lower hfit.upper
    rwa [base_degree,base_index] at hx
  intro h h₀ hz
  by_contra hbad
  have hh := detect hφ hr hn hd hv hfit hpos hsm hl h₀ hz hbad
  rw [base_index] at hh
  exact endpoint hφ hr hn hfit.high h₀ hz hh

end Aster71.Swell.Angular18
end
end

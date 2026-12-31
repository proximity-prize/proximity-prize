import ProximityPrize.SubmissionLower.MidLiftFour
import ProximityPrize.SubmissionLower.HingeEdges
import ProximityPrize.SubmissionLower.SquareAffine
import ProximityPrize.SubmissionLower.EntryScale
import ProximityPrize.SubmissionLower.JetVanish
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
section
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option linter.unusedSectionVars false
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

variable{η:ι→ℕ}{t:ℕ}
namespace Hit
variable[CharP k 2130706433](ctx:Hit pin msg J μ H P Z₀ d γ δ g)
include ctx

theorem mid_triangle(hz:Z₀≠0)(hφ:φ (toE H)=0)
  (hh:Raw.index H≤14)(he:ε=1∧Raw.index H≤5∨ε=2)
  (hd:D≠0)(hz':D∣Z₀)(hs:∀i∈J,IsCoprime D (localX (pin i)))
  (hc:IsCoprime D S.determinant)(hr:S.residue D z P)
  (hp:T∈archive pin msg (fun i=>m-e*(μ i+η i)) H D (S.swap l) l a w d b)(hhp:T∈retain H l a w d b r)
  (hm:(∑i∈J,η i)≤t)
  (hb:b+e*(altitude d H+t+γ)=m*J.card+D.natDegree*a)
  (h₁:g*j+D.natDegree*i≤r)(h₂:ε*j≤e):
  project k φ T∈touch φ (point E P) (algebraMap E Φ (ν (Polynomial.C z))) i (j+1):=by
 rw[touch_iff,label_coeff,germ_iff]
 by_cases hh₈:Raw.index H≤8
 · exact ctx.stair_here hz hφ hh₈ he hd hz' hs hc hr hp hhp hm hb h₁ h₂
 have he':ε=2:=he.resolve_left (fun h=>hh₈ (h.2.trans (by decide)))
 rw[he'] at h₂
 obtain⟨A,Q,hl⟩:=ctx.lift_four_more hh j
 refine hl.local_order hz ctx.regular (φ:=φ.toRingHom) hφ (deep_iff.mpr fun x hx=> ?_)
 have hu:=Nat.le_of_lt_succ hx
 exact ctx.stair_cancel hl hd hz' hs hc hr hp hhp hm hb hu
  ((Nat.add_le_add_right (Nat.mul_le_mul_left g hu) _).trans h₁)
  ((Nat.mul_le_mul_left 2 hu).trans h₂)
end Hit
end Aster71.Sprig
end

section PairTrace
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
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

variable{G:Form k}{η:I→ℕ}{V:Submodule k (Labels k)}

theorem JetTrace.mid_stair(τ:JetTrace ρ fam D S)(hu:Raw.index H≤14)
  (hμ:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (hη:∀i,Precision (grid ρ i) (word ρ fam i) G (η i))
  (hφ:principal φ (toE H))
  (ha:Biv.allowed (131071+D.natDegree)
   (altitude (131071+D.natDegree) H+altitude (131071+D.natDegree) G) m e)
  (hb:b=limitAt (131071+D.natDegree)
   (altitude (131071+D.natDegree) H+altitude (131071+D.natDegree) G) m e+D.natDegree*a)
  (hV:V≤archive (grid ρ) (word ρ fam) (fun i=>m-e*(μ i+η i)) H D
   (S.swap l) l a w (131071+D.natDegree) b)
  (hy:y∈fleet E (project k φ) (layer V H l a w (131071+D.natDegree) b r))
  (hz:z∈visible (toE H) (toE G) jets (hits fam jets H))
  (h₁:47234*j+D.natDegree*i≤r)(h₂:hazard (Raw.index H)*j≤e):
  y∈Sprig.touch φ (jets z) (algebraMap E Φ (lifted E (ρ z))) i (j+1):=by
 obtain⟨hz₀,hg⟩:=mem_filter.mp hz
 obtain⟨hz',hr⟩:=mem_filter.mp hz₀
 obtain⟨hl,hv⟩:=mem_filter.mp hz'
 rw[pderiv_map] at hr
 obtain⟨J,δ,hc,ctx⟩:=τ.hit hl hμ (read_zero.mp hv) (mt read_zero.mpr hr)
 have hε:hazard (Raw.index H)=1∧Raw.index H≤5∨hazard (Raw.index H)=2:=by
  unfold hazard
  split<;>omega
 have hzero:φ (toE H)=0:=(hφ _).mpr dvd_rfl
 have hne:=mul_ne_zero (locator_ne (grid ρ) J) τ.nonzero
 have hm:(∑i∈J,η i)≤altitude (131071+D.natDegree) G:=by
  refine(roots_bound (grid_inj ρ) (mt read_zero.mpr hg)
   (μ:=η) (J:=J) ?_).trans (read_degree ctx.degree G)
  exact fun i hi=>read_order (ctx.hits i hi) (hη i).divides
 have he:b+e*(altitude (131071+D.natDegree) H+altitude (131071+D.natDegree) G+
   (178305-(131071+D.natDegree)))=m*J.card+D.natDegree*a:=by
  rw[hb,hc,←Nat.add_sub_assoc ha.1]
  unfold limitAt
  have:=ha.fee
  omega
 apply(show fleet E (project k φ) (layer V H l a w (131071+D.natDegree) b r) ≤
  Sprig.touch φ (jets z) (algebraMap E Φ (lifted E (ρ z))) i (j+1) from ?_) hy
 apply Submodule.span_le.mpr
 rintro _ ⟨T,hT,rfl⟩
 exact ctx.mid_triangle hne hzero hu hε τ.nonzero (dvd_mul_left ..)
  (fun i _=>τ.sites i) τ.clean (τ.residue z hl) (hV hT.1) hT.2 hm he h₁ h₂

end Aster71.Swell
end
end PairTrace

section PairSample
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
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


variable{G:MvPolynomial Coord E}

def midFee(b u a w:ℕ):=117768^2*Tests.mv b u (originRate b u) a w

theorem midFee_eq(b u a w:ℕ):(midFee b u a w:ℚ)=720*mid_slice b u a w:=by
 rw[midFee,Nat.cast_mul,Tests.mv_eq (show 33*vRate u≤originRate b u from le_max_left ..),Layers.mid_slice]
 push_cast
 ring

def MidAllows(b u c v n p:ℕ):=
 720*(1000000*(p+4))+midFee b u b u+midFee b u c v≤720*n

instance:Decidable (MidAllows b u₁ c a n p):=by unfold MidAllows;infer_instance

theorem mid_visible_price(hh:Full family J H b u₁ I₀)(g:MidSetup family J)
  (hf:G∈flat.frame E c a)(hn:¬ H∣G)
  (ha:MidAllows b u₁ c a n p)(hi:n<I₀.card):
  1000000*((p:ℚ)+4)<(visible H G J I₀).card:=by
 have hs:=hh.mid_singular g
 let T:=(clearSet H J I₀).filter fun z=>eval (J z) G=0
 have ht:(T.card:ℚ)≤ mid_slice b u₁ c a:=by
  rcases T.eq_empty_or_nonempty with h|h
  · rw[h,card_empty,Nat.cast_zero]
    exact mid_slice_pos hh.low hh.small c a
  have sub:T⊆I₀:=(filter_subset _ _).trans (filter_subset _ _)
  exact(hh.restrict sub h).mid_intersection g hf hn (fun z hz=>(mem_filter.mp hz).2)
 have hc:((I₀.filter (fun z=>eval (J z) (pderiv 3 H)=0)).card:ℚ) +
   (clearSet H J I₀).card=I₀.card:=by
  exact_mod_cast card_filter_add_card_filter_not (s:=I₀)
   (fun z=>eval (J z) (pderiv 3 H)=0)
 have hd:(T.card:ℚ)+(visible H G J I₀).card=(clearSet H J I₀).card:=by
  exact_mod_cast card_filter_add_card_filter_not (s:=clearSet H J I₀)
   (fun z=>eval (J z) G=0)
 have hq:720*(1000000*((p:ℚ)+4))+(midFee b u₁ b u₁:ℚ)+
   midFee b u₁ c a≤720*(n:ℚ):=by unfold MidAllows at ha;exact_mod_cast ha
 rw[midFee_eq,midFee_eq] at hq
 unfold Layers.mid_discard at hs
 linarith only[hs,ht,hc,hd,hq,(Nat.cast_lt.mpr hi:(n:ℚ)<I₀.card)]

def MidAdmitted(_b u:ℕ):=3≤u∧u≤14

instance:Decidable (MidAdmitted b u₁):=by unfold MidAdmitted;infer_instance

theorem MidAdmitted.bounds(hp:MidAdmitted b u₁):
  3≤u₁∧0<vertical u₁∧vertical u₁<plainHorizontal b u₁ ∧
  b-1≤plainHorizontal b u₁∧u₁-3+1≤vertical u₁ ∧
   (u₁≠5→2*(b-1)≤plainHorizontal b u₁∧2*(u₁-3)+1≤vertical u₁):=by
 unfold MidAdmitted at hp
 unfold plainHorizontal vertical
 split<;>omega

def midPairPrice(b u a w:ℕ):ℚ:=
 117768^2*Census.mixed (plainHorizontal b u) (vertical u) b u a w

theorem Tile.midPair_eq(hx:Tile B₁ (plainHorizontal b u₁) (vertical u₁))(a w:ℕ):
  ticket B₁ 6 b u₁ (117768^2) a w=midPairPrice b u₁ a w:=by
 unfold ticket Aster71.Layers.charge midPairPrice
 rw[hx.x,hx.y]
 unfold Census.mixed
 push_cast
 ring

theorem mid_ordinary_rates(h:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (hp:MidAdmitted b u₁)(hx:Tile B₁ (plainHorizontal b u₁) (vertical u₁))
  (he:∀z∈I₀,eval (J z) (pderiv 3 H)≠0):
  B₁.Scene H I₀ J (fun _=>1) ((117768:ℚ)^2/6^2) (117768/6):=by
 obtain⟨_,_,_,hs,_,hg⟩:=hp.bounds
 have hm:=h.model hx.toRoom
 by_cases hu:u₁=5
 · subst u₁
   obtain⟨ha,hb⟩:=mid_simple_surface hm g hx hs h.inside h.vanishes he
   refine⟨h.prime,hx.toStandard,?_,?_,hb,ha,by positivity,by positivity⟩
   · intro z hz
     rw[thick_one,aeval_eq_eval];exact h.vanishes z hz
   · simpa using card_pos.mpr h.nonempty
 obtain⟨h₃,h₄⟩:=hg hu
 have hB:Band B₁ H b u₁ (plainHorizontal b u₁) (vertical u₁) 6:=
  ⟨hm,h.active,h.small,hx.speed,by decide,by decide,h₃,h₄⟩
 have hj:=g.jets.sub h.inside (le_refl 3)
 rw[g.base_eq] at hj
 exact hB.mid_unit g.rates (by decide) hj h.vanishes h.nonempty

theorem midPair_select(hh:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (hn:1000000*((p:ℚ)+4)<I₀.card)(hp:MidAdmitted b u₁)
  (he:∀z∈I₀,eval (J z) (pderiv 3 H)≠0)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roof φ l a w (n+1))
  (hsmall:b*a<2130706433)(hl:l<4000000)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:Banner.width H*n<6*1*(k+1))
  (hslant:∀z∈I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  1000000*((p:ℚ)+4)<auctionCost l k μ τ (midPairPrice b u₁ a w)
   (midPairPrice b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 obtain⟨hu₀,hv₀,hs,_,_,_⟩:=hp.bounds
 obtain⟨B,hB⟩:=tile hv₀ hs
 have hT:=mid_ordinary_rates hh g hp hB he
 obtain⟨v,hSet⟩:=has_setting (A₀:=((117768:ℚ)^2)) (l₀:=6) hφ hf
  (hh.model hB.toRoom) (by decide) (by simpa only[Nat.cast_ofNat] using hT) he
 have hv:=Plane.single φ δ
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
 rw[←hh.degree] at hsmall
 have hguard:=Plane.guarded hφ hf hsep hd hb hsmall hv hu h₀ hroof
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.auctionFacet hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside he))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk₀ hk hτ hguard
  hslant
 rw[hB.midPair_eq,hB.midPair_eq] at hsum
 exact lt_of_lt_of_le hn hsum

end Aster71.Swell
end
end PairSample

section PairBill
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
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

def midGross(b u a w:ℕ):ℕ:=
 let s:=plainHorizontal b u
 let t:=vertical u
 117768^2*t*((6*u*a+6*w*b)*t+12*u*w*s-11*u*w*t)

def midBill(b u a w:ℕ):ℕ:=(midGross b u a w+35999999)/36000000

def midBillRate(b u:ℕ):=midBill b u (b-1) (u-2)

theorem midGross_identity(ht:vertical u₁≤plainHorizontal b u₁)(a w:ℕ):
  (midGross b u₁ a w:ℚ)=36*midPairPrice b u₁ a w:=by
 have he:11*u₁*w*vertical u₁ ≤
   (6*u₁*a+6*w*b)*vertical u₁+12*u₁*w*plainHorizontal b u₁:=by
  refine(Nat.mul_le_mul_left _ ht).trans (le_add_left ?_)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
 unfold midGross midPairPrice
 rw[Nat.cast_mul,Nat.cast_sub he]
 unfold Census.mixed
 push_cast
 ring

theorem midPairPrice_le(hp:MidAdmitted b u₁)(a w:ℕ):
  midPairPrice b u₁ a w≤1000000*(midBill b u₁ a w:ℚ):=by
 have he:=midGross_identity hp.bounds.2.2.1.le a w
 have hh:(midGross b u₁ a w:ℚ)≤36000000*(midBill b u₁ a w:ℚ):=by
  exact_mod_cast (show midGross b u₁ a w≤36000000*midBill b u₁ a w by unfold midBill;omega)
 linarith only[he,hh]


variable{u:ℕ}
def midBoth(b u a w l:ℕ):=2*l*midBill b u a w
def midDrift(b u l:ℕ):=l*midBillRate b u

structure midOffer(b u a w l e p:ℕ) (k y:ℚ):Prop where
 step:0<k
 above:1042*k<y
 cap:y≤1042*l
 gain:Cut p (1042*(midBoth b u a w l+midDrift b u l)) (midDrift b u l)
  (39*1042*midBoth b u a w l*47234) y (y-1042*k) (38*y+40*1042*k) (y/1042)
 bend:SquareAffine.Turn p (midBoth b u a w l) (midDrift b u l)
  (midBoth b u a w l*hazard u) k (y-1042*k) e (y/1042)

def midNodeTest(b u a w l e p k y:ℕ):=
 let m:=midBoth b u a w l
 let n:=midDrift b u l
 decide (0<k∧1042*k<y∧y≤1042*l) &&
  SquareAffine.cutTest p (1042*(m+n)) n (39*1042*m*47234) y (y-1042*k) (38*y+40*1042*k) y &&
  SquareAffine.cutTest p (1042*(m+n)) n (39*1042*(m*hazard u)*y) y (y-1042*k) ((38*y+40*1042*k)*e) y

theorem midNode_sound(he:0<e)(h:midNodeTest b u a w l e p k j=true):
  midOffer b u a w l e p k j:=by
 simp only[midNodeTest,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨hk,ha,hb⟩,h₀⟩,h₁⟩:=h
 have hx:=SquareAffine.cut_sound ((Nat.zero_le _).trans_lt ha) (Nat.sub_pos_of_lt ha)
  (show 0<38*j+40*1042*k by positivity) ((Nat.zero_le _).trans_lt ha) h₀
 rw[Nat.cast_sub ha.le] at hx
 simp only[Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at hx
 exact⟨by exact_mod_cast hk,by exact_mod_cast ha,by exact_mod_cast hb,hx,SquareAffine.turn_sound hk he ha h₁⟩

theorem midOffer.slope{y:ℚ}(he:0<e)(h:midOffer b u a w l e p k y):
  ∃κ μ τ:ℚ,47234≤κ∧0<μ∧k<τ∧τ≤l∧1042=κ*μ ∧
   κ*(μ*τ)=y∧hazard u*(μ*τ)≤e ∧
   Affine.AuctionSlash p (midBoth b u a w l) (midDrift b u l) k μ τ:=by
 have h₀:=h.above
 have h₁:=h.cap
 have hy:0<y:=lt_of_le_of_lt (by positivity) h₀
 let κ:ℚ:=max 47234 ((hazard u:ℚ)*y/e)
 have hk:47234≤κ:=le_max_left ..
 have hk':0<κ:=lt_of_lt_of_le (by norm_num) hk
 refine⟨κ,1042/κ,y/1042,hk,by positivity,by linarith only[h₀],by linarith only[h₁],
  ?_,?_,?_,SquareAffine.slashF h.step h.above he h.gain h.bend⟩
 · field_simp
 · field_simp
 · have he':(0:ℚ)<e:=by exact_mod_cast he
   have hz:(hazard u:ℚ)*y≤κ*e:=(div_le_iff₀ he').mp (le_max_right ..)
   field_simp
   linarith only[hz]

theorem Affine.AuctionSlash.midPairToll(hp:MidAdmitted b u)(hl:l<4000000)(hμ:0<μ)(hk₀:0<k)(hk:k<τ)
  (hh:Affine.AuctionSlash p (midBoth b u a w l) (midDrift b u l) k μ τ):
  Deck.auctionCost l k μ τ (midPairPrice b u a w) (midPairPrice b u (b-1) (u-2)) ≤
   1000000*((p:ℚ)+4):=by
 let x:ℚ:= ⌈τ⌉₊
 let D:=μ*Gauge.auctionWidth μ τ k*(τ-k)
 have hτ:=(Nat.cast_nonneg _).trans_lt hk
 have hx:0≤x:=by unfold x;positivity
 have hD:0<D:=mul_pos (mul_pos hμ
  (Gauge.auctionWidth_pos μ hτ (by exact_mod_cast hk₀:(0:ℚ)<k))) (sub_pos.mpr hk)
 have h₀:2*(l:ℚ)*midPairPrice b u a w≤1000000*(midBoth b u a w l:ℚ):=by
  unfold midBoth
  push_cast
  linarith only[mul_le_mul_of_nonneg_left (midPairPrice_le hp a w)
   (show(0:ℚ)≤2*l by positivity)]
 have h₁:x*l*midPairPrice b u (b-1) (u-2)≤1000000*x*(midDrift b u l:ℚ):=by
  unfold midDrift midBillRate
  push_cast
  linarith only[mul_le_mul_of_nonneg_left (midPairPrice_le hp (b-1) (u-2))
   (show(0:ℚ)≤x*l by positivity)]
 have h₂:(l:ℚ)≤4000000:=by exact_mod_cast hl.le
 have hx':x≤τ+1:=(Nat.ceil_lt_add_one hτ.le).le
 have hm:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx'
  (by norm_num:(0:ℚ)≤1000000)) (Nat.cast_nonneg (midDrift b u l))
 have h₃:=add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
  (div_le_div_of_nonneg_right (add_le_add h₀ (h₁.trans hm)) (mul_nonneg hτ.le hτ.le))
 refine h₃.trans ?_
 have he:(1000000*(midBoth b u a w l:ℚ)+1000000*(τ+1)*(midDrift b u l:ℚ))/(τ*τ) =
   1000000*(((midBoth b u a w l:ℚ)+midDrift b u l)/(τ*τ)+(midDrift b u l:ℚ)/τ):=by
  field_simp
 <;>ring
 rw[he,mul_div_assoc]
 change ((midBoth b u a w l:ℚ)+midDrift b u l)/(τ*τ)+(midDrift b u l:ℚ)/τ+(midBoth b u a w l:ℚ)/D<_ at hh
 linarith only[hh]

end Aster71.Swell
end
end PairBill

section PairReject
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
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

variable{u:ℕ}

def Tiers.mid_test(h:Tiers)(b u a w l e p i j:ℕ):=
 decide (MidAdmitted b u∧0<e∧4≤ i∧i≤ j∧j+u≤w∧w≤a∧w-u≤a-b ∧
  b*a<2130706433∧l<4000000∧Tiers.valid h.z h.levels=true ∧
  Tests.check (fun q=>decide ((Biv.massFast a w-Biv.massFast (a-b) (w-u))*h.z ≤
   h.cap+Tiers.rebate a w b u h.z (q+3) h.levels)) (u-2)=true) &&
 midNodeTest b u a w l e p (u*w/6) h.z &&
 h.levels.all (fun t=>midNodeTest b u a w l e p t.1 t.2)

theorem Tiers.mid_node{o:Tiers}(hp:o.mid_test b u a w l e p i j=true)
  (hq:q≤u)(hq':3≤q)(hn:n≤w):
  ∃k:ℕ,q*n<6*1*(k+1)∧midOffer b u a w l e p k (o.rowFee w u q n):=by
 simp only[mid_test,Bool.and_eq_true,decide_eq_true_eq] at hp
 obtain⟨⟨⟨_,he,_⟩,hz⟩,ht⟩:=hp
 unfold rowFee
 generalize o.levels=xs at ht ⊢
 induction xs with
 | nil=>
  exact⟨_,by have:=Nat.mul_le_mul hq hn;omega,midNode_sound he hz⟩
 | cons t xs ih=>
  simp only[List.all_cons,Bool.and_eq_true] at ht
  rw[feeAt]
  split
  · rename_i h
    have hx:n≤(6*t.1+5)/q:=le_trans h (min_le_right ..)
    have hy:=(Nat.le_div_iff_mul_le (by omega:0<q)).mp hx
    rw[Nat.mul_comm n] at hy
    exact⟨t.1,by omega,midNode_sound he ht.1⟩
  exact ih ht.2

theorem Tiers.mid_reject{o:Tiers}(hh:Full family J H b u I₀)(g:MidConcrete k₀ family J)
  (hp:o.mid_test b u a w l e p i j=true)
  (hn:1000000*((p:ℚ)+4)<I₀.card)
  (he:∀z∈I₀,eval (J z) (pderiv 3 H)≠0)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(hroof:h∈Banner.roof φ l a w (n+1))(hn':n≤w)
  (hd:d≤1042)(hm:e≤m)
  (ht:∀z∈I₀,∀i' j':ℕ,47234*j'+d*i'≤o.rowFee w u (Banner.width H) n→hazard u*j'≤m →
   h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i' (j'+1)):
  h=0:=by
 by_contra h₀
 obtain⟨k,hu,ho⟩:=mid_node hp ((Banner.width_bound H).trans hh.index.le) (Plane.partial_width hh.derivative) hn'
 simp only[mid_test,Bool.and_eq_true,decide_eq_true_eq] at hp
 obtain⟨⟨⟨had,hpos,_,_,_,_,_,hsmall,hbound,_,_⟩,_⟩,_⟩:=hp
 obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope hpos
 have hk₀:0<k:=by exact_mod_cast ho.step
 refine(hcost.midPairToll had hbound hμ hk₀ hk).not_gt
  (midPair_select hh g hn had he hφ hf ρ h₀ hroof hsmall hbound hμ hk₀ hk hτ hu ?_)
 intro z hz i' j' hij
 have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
 have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
 have h₃:κ*(μ*τ)<o.rowFee w u (Banner.width H) n+1:=hb.trans_lt (by linarith)
 have h₄:hazard u*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr hm)
 obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47234:ℕ)≤κ)
  h₂ hμ.le h₃ h₄ hij
 exact ht z hz i' j' h₅ h₆

end Aster71.Swell
end
end PairReject

section PairBound
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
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

variable{G:Form k}{η:I→ℕ}{V:Submodule k (Labels k)}

variable{o:Tiers}

theorem JetTrace.mid_step[Module.Finite k V](τ:JetTrace ρ fam D S)
  (h:Rich fam jets R H n)(g:MidConcrete k fam jets)(hd:D.natDegree≤1042)
  (hn:¬ toE H∣toE G)
  (hm:H.totalDegree≤a)(hw:Raw.index H≤w)
  (hc:MidAllows H.totalDegree (Raw.index H) G.totalDegree (Raw.index G) n p)
  (ht:o.mid_test H.totalDegree (Raw.index H) a w l e p i j=true)
  (hμ:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (hη:∀i,Precision (grid ρ i) (word ρ fam i) G (η i))
  (ha:Biv.allowed (131071+D.natDegree)
   (altitude (131071+D.natDegree) H+altitude (131071+D.natDegree) G) m e)
  (hb:b=limitAt (131071+D.natDegree)
   (altitude (131071+D.natDegree) H+altitude (131071+D.natDegree) G) m e+D.natDegree*a)
  (hV:V≤archive (grid ρ) (word ρ fam) (fun i=>m-e*(μ i+η i)) H D
   (S.swap l) l a w (131071+D.natDegree) b):
  ∃U:Submodule k (Labels k),U≤V∧(finrank k V ≤
   (l+1)*o.cost a w H.totalDegree (Raw.index H) i j+finrank k U ∧
   ∀P∈U,Polynomial.C H∣P):=by
 have ht':=ht
 simp only[Tiers.mid_test,Bool.and_eq_true,decide_eq_true_eq] at ht'
 obtain⟨⟨⟨had,he,hi,hj,hu,hA,hR,_,_,hx,hy⟩,_⟩,_⟩:=ht'
 have h12:Raw.index H≤14:=by unfold MidAdmitted at had;omega
 have hf:toE G∈flat.frame E G.totalDegree (Raw.index G):=by
  rw[flat_mem,base_degree,base_index]
  exact⟨le_rfl,le_rfl⟩
 have hv:=mid_visible_price h.full g.toMidSetup hf hn hc h.large
 let I₀:=visible (toE H) (toE G) jets (hits fam jets H)
 have hh:I₀.Nonempty:=by
  apply card_pos.mp
  exact_mod_cast (show(0:ℚ)<I₀.card from lt_trans (by positivity) hv)
 have hs:I₀⊆hits fam jets H:=(filter_subset _ _).trans (filter_subset _ _)
 have hh':=h.full.restrict hs hh
 have hr:∀z∈I₀,eval (jets z) (pderiv 3 (toE H)) ≠0:=
  fun z hz=>(mem_filter.mp (mem_filter.mp hz).1).2
 obtain⟨L,hL,hEL,ψ,hψ,hf⟩:=field h.full.prime
 have h₁:(toE H).totalDegree≤a:=(base_degree _).le.trans hm
 have h₂:idx (toE H)≤w:=(base_index _).le.trans hw
 have h₃ (t:ℕ):=roof_increment hψ h.full.prime.ne_zero h₁ h₂ l t
 have h₄ (t:ℕ):=(view_increment hψ h.full.prime.ne_zero h₁ h₂ t).2
 simp_rw [base_degree,base_index] at h₃ h₄
 have hq:=Plane.partial_width h.full.derivative
 have hQ:=(width_bound (toE H)).trans h.full.index.le
 have h₅:(∑t∈range (w+1),increment a w H.totalDegree (Raw.index H) (width (toE H)) t *
   o.rowFee w (Raw.index H) (width (toE H)) t)≤o.cost a w H.totalDegree (Raw.index H) i j:=by
  have hr:=Tiers.savings h₄ hA hR hq hQ hw hx
  have hy':=of_decide_eq_true (Tests.checked hy
   (show width (toE H)-3<Raw.index H-2 by omega))
  rw[Nat.sub_add_cancel hq] at hy'
  exact Nat.le_of_add_le_add_right (hr.trans hy')
 have h₆:=hV.trans archive_le
 refine⟨_,inf_le_left,Banner.stair (project_faithful hψ h.toAtom) h₆
  (roof_start ψ l a w) (roof_mono ψ l a w) (fun _=>roof_finite) (fun t _=>h₃ t)
  (fun P hP=>project_cap ψ (physically_le (h₆ hP))) h₅ ?_⟩
 intro t ht' y hy hy'
 refine Tiers.mid_reject hh' g ht hv hr hψ hf ρ hy' ht' hd le_rfl ?_
 exact fun z hz i' j' h1 h2=>τ.mid_stair h12 hμ hη hψ ha hb hV hy hz h1 h2
end Aster71.Swell
end
end PairBound

section PairJoint
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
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

variable{G:Form k}{η:I→ℕ}{V:Submodule k (Labels k)}

variable{o o':Tiers}

structure MidTwins(b u n c v p L h:ℕ):Prop where
 exists_data:∃(a w l m e δ i j x y:ℕ) (o o':Tiers),
  MidAllows b u c v n x∧MidAllows c v b u p y ∧
  o.mid_test b u a w l e x i j=true∧o'.mid_test c v a w l e y i j=true ∧
  Biv.allowed (131071+h) L m e∧Funding (b+c) (u+v) L h l a w m e δ
   (o.cost a w b u i j+o'.cost a w c v i j)

theorem JetTrace.mid_joint (τ:JetTrace ρ fam D S)
  (h:Rich fam jets R H n) (g:Rich fam jets R G p) (hc:IsRelPrime (toE H) (toE G))
  (q:MidConcrete k fam jets) (hd:D.natDegree≤1042)
  (hs:MidTwins H.totalDegree (Raw.index H) n G.totalDegree (Raw.index G) p
   (altitude (131071+D.natDegree) H+altitude (131071+D.natDegree) G) D.natDegree) :
  False:=by
 obtain ⟨a,w,l,m,e,δ,i,j,x,y,o,o',hx,hy,ht,hu,ha,hM⟩:=hs.exists_data
 have h0:=h.prime.ne_zero
 have g0:=g.prime.ne_zero
 have hdg:=totalDegree_mul_of_isDomain h0 g0
 have hix:=index_mul h0 g0
 let d:=131071+D.natDegree
 have he:=altitude_mul h0 g0 d
 let L:=altitude d H+altitude d G
 let b:=limitAt d L m e+D.natDegree*a
 have hb:=hM.meter.size
 have hw:=hM.meter.width
 have hc':IsRelPrime H G :=
  h.prime.irreducible.isRelPrime_iff_not_dvd.mpr (fun h' =>
   (h.full.prime.irreducible.isRelPrime_iff_not_dvd.mp hc) (map_dvd _ h'))
 choose μ hμ using fun i => precision_exists h.toAtom (grid ρ i) (word ρ fam i)
 choose η hη using fun i => precision_exists g.toAtom (grid ρ i) (word ρ fam i)
 let V:=archive (grid ρ) (word ρ fam) (fun i => m-e*(μ i+η i)) (H*G) D (S.swap l) l a w d b
 have hV:V≤physically k l a w d b:=archive_le
 have hH:V≤archive (grid ρ) (word ρ fam) (fun i=>m-e*(μ i+η i)) H D
   (S.swap l) l a w d b:=fun _ hP => archive_factor h0 g0 hb hw hP
 have hG:V≤archive (grid ρ) (word ρ fam) (fun i=>m-e*(η i+μ i)) G D
   (S.swap l) l a w d b:=by
  simp_rw [add_comm (η _) (μ _)]
  exact fun _ hP => archive_factor g0 h0 (by omega) (by omega) (by rw [mul_comm G];exact hP)
 obtain ⟨U,hU,hx'⟩:=τ.mid_step h q hd (h.full.prime.irreducible.isRelPrime_iff_not_dvd.mp hc)
  (by omega:H.totalDegree≤a) (by omega:Raw.index H≤w) hx ht hμ hη ha rfl hH
 let _:Module.Finite k U:=Submodule.finiteDimensional_of_le (K:=k) (V:=Labels k) hU
 obtain ⟨W,hW,hy'⟩:=τ.mid_step g q hd (g.full.prime.irreducible.isRelPrime_iff_not_dvd.mp hc.symm)
  (by omega:G.totalDegree≤a) (by omega:Raw.index G≤w) hy hu hη hμ
  (by rw [add_comm (altitude _ G)];exact ha)
  (by rw [add_comm (altitude _ G)]) (hU.trans hG)
 have hz:=product_stop hV hU hW hc' hx' hy'
 have hh (i:I):μ i+η i≤(H*G).totalDegree+Raw.index (H*G):=by
  have:=contact_bound h.toAtom (hμ i).divides
  have:=contact_bound g.toAtom (hη i).divides
  omega
 change Funding _ _ L _ _ _ _ _ _ _ _ at hM
 unfold L at hM
 rw [←hdg,←hix,←he] at hM
 unfold V b L at hz
 rw [←he] at hz
 exact hz.not_gt (pair_surplus hh (cancel_pair_pole h.toAtom g.toAtom τ.nonzero)
  τ.positive hM.large hM.small hM.labels S.stable (fun i => (hμ i).times (hη i))
  IRSProfile.card_index hM.meter hM.whole hM.extra)

end Aster71.Swell
end
end PairJoint
end
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Swell
open Finset Banner Biv Contact Census Koala73.Geometry Koala73.Loom Tests
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w x y L δ:ℕ}
theorem mid_allowed_down(ha:allowed 131071 j m e)(hl:L≤j)(hh:h≤1042):
  allowed (131071+h) L m e:=by
 have hx:=Nat.mul_le_mul_left e (show L+178305-(131071+h)≤j+178305-131071 by omega)
 exact⟨by omega,(Nat.add_le_add hx hl).trans ha.2⟩

theorem mid_lower_line(hh:h≤1042)(hline:OnLine p q 0 h 1042)(hi:i=131071*b∨132113*b≤ i):
  OnLine p q i (max i ((131071+h)*b)) (max i (132113*b)):=by
 rcases hi with hi|hi
 · rw[hi,max_eq_right (Nat.mul_le_mul_right b (Nat.le_add_right ..)),
    max_eq_right (Nat.mul_le_mul_right b (by decide:131071≤132113))]
   exact((OnLine.fixed p q 131071).add hline).right b
 · have hx:=(Nat.mul_le_mul_right b (show 131071+h≤132113 by omega)).trans hi
   rw[max_eq_left hx,max_eq_left hi]
   exact OnLine.fixed ..

theorem Good.mid_trapezoid(hs:allowed 131071 j m e)
  (hi:i=131071*b∨132113*b≤ i)(hj:max i (132113*b)≤j)
  (h₀:Good b u a w l m e δ c i 0)(h₁:Good b u a w l m e δ c (max i (132113*b)) 1042)
  (h₂:Good b u a w l m e δ c j 0)(h₃:Good b u a w l m e δ c j 1042)
  (hh:h≤1042)(hl:i≤L)(hr:L≤j)(hd:(131071+h)*b≤L):
  Good b u a w l m e δ c L h:=by
 obtain⟨p,q,hp,hq⟩:=weights (Nat.zero_le _) hh
 have hh₀:=(max_le hl hd)
 have hx:=mid_allowed_down hs (hh₀.trans hr) hh
 have hy:=mid_allowed_down hs le_rfl hh
 have hA:=Good.linear hp (mid_lower_line hh hq hi) hq
  (mid_allowed_down hs (hl.trans hr) (by decide)) hx
  (mid_allowed_down hs hj le_rfl) h₀ h₁
 have hB:=Good.linear hp (OnLine.fixed p q j) hq
  (mid_allowed_down hs le_rfl (by decide)) hy
  (mid_allowed_down hs le_rfl le_rfl) h₂ h₃
 obtain⟨r,s,hp,hr'⟩:=weights hh₀ hr
 exact Good.linear hp hr' (OnLine.fixed r s h) hx (mid_allowed_down hs hr hh) hy hA hB

def Block.mid_passes(b u a w l d c i:ℕ)(x:Block):=
 let m:=x.depth
 let e:=x.scale
 let j:=x.top
 let δ:=x.charge
 decide (d≤e∧(i=131071*b∨132113*b≤ i)∧max i (132113*b)≤j ∧
  e*(j+178305-131071)+j+131071*(a-b)≤m*178305) &&
  corner b u a w l m e δ c i 0 && corner b u a w l m e δ c (max i (132113*b)) 1042 &&
  corner b u a w l m e δ c j 0 && corner b u a w l m e δ c j 1042 &&
  meterTest b u a w m e δ

theorem mid_coupon{z:Block}(ht:a≤l)(hx:z.mid_passes b u a w l 0 c i=true)
  (hh:h≤1042)(hl:i≤L)(hr:L≤z.top)
  (hd:(131071+h)*b≤L):
  allowed (131071+h) L z.depth z.scale ∧
  Funding b u L h l a w z.depth z.scale z.charge c:=by
 rcases z with ⟨m,e,j,δ⟩
 simp only[Block.mid_passes,Bool.and_eq_true,decide_eq_true_eq] at hx
 obtain⟨⟨⟨⟨⟨⟨_,hi,hj,hk⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩:=hx
 change L≤j at hr
 have ha:allowed 131071 j m e:=⟨by decide,(Nat.le_add_right ..).trans hk⟩
 have hw:L+131071*(a-b)≤limitAt (131071+h) L m e:=by
  have hv:=Nat.mul_le_mul_left e (show L+178305-(131071+h)≤j+178305-131071 by omega)
  unfold limitAt
  omega
 have hV:=hm
 simp only[meterTest,Bool.and_eq_true,decide_eq_true_eq] at hV
 obtain⟨⟨⟨_,_,hA,hR⟩,_⟩,_⟩:=hV
 exact⟨mid_allowed_down ha hr hh,meter_sound hm,hA,hR,ht,hw,
  Good.mid_trapezoid ha hi hj (corner_sound hA hR h₀) (corner_sound hA hR h₁)
   (corner_sound hA hR h₂) (corner_sound hA hR h₃) hh hl hr hd⟩

def mid_ready(b u:ℕ):ℕ→ List Coupon→Bool
 | i,[]=>decide ((b+u)*178305≤ i)
 | i,z::zs=>decide (z.a≤z.l) && z.block.mid_passes b u z.a z.w z.l 0 z.c i &&
   mid_ready b u z.block.top zs

def mid_fitsOne(b u c v x y:ℕ)(z:Coupon):=
 let i:=z.w/3
 let j:=2*z.w/3
 z.fst.mid_test b u z.a z.w z.l z.block.scale x i j &&
  z.snd.mid_test c v z.a z.w z.l z.block.scale y i j &&
  decide (z.fst.cost z.a z.w b u i j+z.snd.cost z.a z.w c v i j≤z.c)



end Aster71.Swell
end

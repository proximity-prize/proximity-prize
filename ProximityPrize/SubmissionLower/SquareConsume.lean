import ProximityPrize.SubmissionLower.SquareBridge
import ProximityPrize.SubmissionLower.SquareMode
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
section
set_option maxHeartbeats 2800000
set_option maxRecDepth 28000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Step14 Bevel Banner Tests

structure SquareCard where
 a:ℕ
 w:ℕ
 z:ℕ
 l:ℕ
 e:ℕ
 c:ℕ
 t:ℕ
 g:ℕ
 y:ℕ
 mode:ℕ
 money:ℕ
 xs:Nodes

variable{b u i j k g t m L χ paid x₀ x₁ x₂ h v w y z:ℕ}
 {s:SquareCard}{x:Bevel.Window}{xs:List Bevel.Window}

def SquareCard.good(s:SquareCard)(b u:ℕ):=
 decide (floorCash u≤cash b u∧floorCash u≤Affine.squareFuel (Affine.squareLane s.money) b u ∧
  b*s.a<2130706433∧s.l<18000000∧0<s.e∧b≤s.a∧u≤s.w) &&
 SquareAffine.lineChain s.money b u s.a s.w s.l s.e 0 s.xs.origin s.xs.rest &&
 modeCheck s.mode s.a s.w s.z b u s.t s.y s.g s.c s.xs

def SquareCard.valid(s:SquareCard)(b u paid:ℕ)(x:Bevel.Window):=
 decide (s.y=x.trim∧(x.rebate=0∨paid=1)) &&
 x.square 981 1042 b u s.g s.a s.w s.z s.w s.t u s.l s.e s.c

def SquareCard.lines(s:SquareCard)(b u paid j:ℕ):ℕ→ List Bevel.Window→Bool
 | i,[]=>decide (j≤ i)
 | i,x::xs=>decide (x.lower≤ i) && s.valid b u paid x &&
   s.lines b u paid j (x.upper+1) xs

def SquareCard.Runs(s:SquareCard)(b u paid i j:ℕ):Prop:=
 ∀L,i≤L→ L<j→ ∃x:Bevel.Window,s.valid b u paid x=true∧x.lower≤L∧L≤x.upper

theorem SquareCard.runs(hx:s.lines b u paid j i xs=true):s.Runs b u paid i j:=by
 induction xs generalizing i with
 | nil=>
  rw[lines,decide_eq_true_eq] at hx
  intro L hl hr
  omega
 | cons x xs ih=>
  rw[lines,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hx
  intro L hl hr
  by_cases hc:L≤x.upper
  · exact⟨x,hx.1.2,hx.1.1.trans hl,hc⟩
  exact ih hx.2 L (by omega) hr

theorem SquareCard.Runs.join(hl:s.Runs b u paid i j)(hr:s.Runs b u paid j k):
  s.Runs b u paid i k:=by
 intro L h₀ h₁
 rcases lt_or_ge L j with h|h
 · exact hl L h₀ h
 exact hr L h h₁

/-- Index 13 denotes every slope gap, weight zero every possible last weight,
and derivative flag two both values of the mixed derivative flag. -/
def SquareCard.accept(s:SquareCard)(u χ g t m:ℕ):=
 decide (s.money≤χ∧(s.g=g∨s.mode=0∧s.g=u∧s.y=0) ∧
  (s.t=t∨s.t=u∧s.z=s.w) ∧
  (s.mode=0∨t=1∧((s.mode=1∧m=0)∨(s.mode=2∧m=1))))

def SquareOffer(b u χ paid g t m L:ℕ):=
 ∃(s:SquareCard) (x:Bevel.Window),s.good b u=true∧s.valid b u paid x=true ∧
  x.lower≤L∧L≤x.upper∧s.money≤χ ∧
  (s.g=g∨s.mode=0∧s.g=u∧s.y=0) ∧
  (s.t=t∨s.t=u∧s.z=s.w) ∧
  (s.mode=0∨t=1∧((s.mode=1∧m=0)∨(s.mode=2∧m=1)))

def SquareCover(b u χ paid g t m i j:ℕ):=
 ∀G T M L:ℕ,G≤u→1≤T→3*T≤u→M≤1→(u=5→M=1) →
  (g=13∨G=g)→(t=0∨T=t)→(m=2∨M=m)→i≤L→ L<j →
  SquareOffer b u χ paid G T M L

theorem SquareCard.cover(hp:s.good b u=true)
  (hk:s.accept u χ g t m=true)(hr:s.Runs b u paid i j)
  (hu:u≤12)(ht₀:0<s.t)(hg₀:s.g≤u):SquareCover b u χ paid g t m i j:=by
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

theorem SquareCover.join(hl:SquareCover b u χ paid g t m i j)
  (hr:SquareCover b u χ paid g t m j k):SquareCover b u χ paid g t m i k:=by
 intro G T M L hG hT hT' hM hM' hg ht hm hi hj
 rcases lt_or_ge L j with h|h
 · exact hl G T M L hG hT hT' hM hM' hg ht hm hi h
 exact hr G T M L hG hT hT' hM hM' hg ht hm h hj

theorem SquareCover.weaken(h:SquareCover b u χ paid g t m i j)
  (hχ:χ≤x₀)(hP:paid≤x₁)(hp:x₁≤1)
  (hg:g=13∨g=v)(ht:t=0∨t=w)(hm:m=2∨m=y):
  SquareCover b u x₀ x₁ v w y i j:=by
 intro G T M L hG hT hT' hM hM' hg' ht' hm' hi hj
 obtain⟨s,x,ha,hx,hl,hr,hc,hk⟩:=
  h G T M L hG hT hT' hM hM' (by omega) (by omega) (by omega) hi hj
 refine⟨s,x,ha,?_,hl,hr,hc.trans hχ,hk⟩
 rw[SquareCard.valid,Bool.and_eq_true,decide_eq_true_eq] at hx ⊢
 exact⟨⟨hx.1.1,by have hh:=hx.1.2;omega⟩,hx.2⟩

theorem SquareCover.gaps(h:∀G,G≤u→ SquareCover b u χ paid G t m i j):
  SquareCover b u χ paid 13 t m i j:=by
 intro G T M L hG hT hT' hM hM' hg ht hm hi hj
 exact h G hG G T M L hG hT hT' hM hM' (.inr rfl) ht hm hi hj

theorem SquareCover.weights(h:∀T,1≤T→3*T≤u→ SquareCover b u χ paid g T m i j):
  SquareCover b u χ paid g 0 m i j:=by
 intro G T M L hG hT hT' hM hM' hg ht hm hi hj
 exact h T hT hT' G T M L hG hT hT' hM hM' hg (.inr rfl) hm hi hj

theorem SquareCover.modes(h₀:SquareCover b u χ paid g t 0 i j)
  (h₁:SquareCover b u χ paid g t 1 i j):SquareCover b u χ paid g t 2 i j:=by
 intro G T M L hG hT hT' hM hM' hg ht hm hi hj
 by_cases hm₀:M=0
 · exact h₀ G T M L hG hT hT' hM hM' hg ht (.inr hm₀) hi hj
 exact h₁ G T M L hG hT hT' hM hM' hg ht (.inr (by omega)) hi hj
end Aster71.Swell
end

namespace Aster71.Swell

-- Basic rows have zero trim, order, wage, rebate and decay. Each record
-- stores upper, level, stride and charge in 23, 16, 10 and 59 bits.
def bareSequence:ℕ→ℕ→ℕ→ List Bevel.Window
 | 0,_,_=>[]
 | n+1,i,v=>
  let j:=v%8388608
  ⟨i,j,0,v/8388608%65536,v/549755813888%1024,
   v/562949953421312%576460752303423488,0,0,0,0⟩ ::
   bareSequence n (j+1) (v/324518553658426726783156020576256)

theorem bareRuns{s:SquareCard}{b u paid i j:ℕ}(n v:ℕ)
  (hx:s.lines b u paid j i (bareSequence n i v)=true):s.Runs b u paid i j:=
 SquareCard.runs (xs:=bareSequence n i v) hx
end Aster71.Swell
end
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
open Bevel Step14
variable{χ paid G T M L₀:ℕ}

theorem JetTrace.square_consume(τ:JetTrace ρ fam D S)(g:JetInlet ρ fam R E)
  (hh:MidPrimeCase fam jets R H)(hn:981≤D.natDegree)(ht:D.natDegree≤1042)
  (hu:Raw.index H≤12)
  (hg:Bevel.topSlope H=H.totalDegree+G)(hG:G≤Raw.index H)
  (hT:Clipped.endWeight H=T)(hT':3*T≤Raw.index H)
  (hm:pderiv 2 (pderiv 3 (toE H))≠0↔M=1)
  (hfee:mid_cost χ<(hits fam jets H).card)
  (hout:paid=1→ SufficientOutside ρ fam E H)
  (hq:SquareOffer H.totalDegree (Raw.index H) χ paid G T M (altitude (131071+D.natDegree) H)):
  False:=by
 obtain⟨s,x,hp,hs,hi,hj,hcash,hslope,hend,hmode⟩:=hq
 rw[SquareCard.good,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hp
 rw[SquareCard.valid,Bool.and_eq_true,decide_eq_true_eq] at hs
 obtain⟨⟨⟨hgate,hfuel,hsmall,hl,he,hb,hw⟩,hchain⟩,hcheck⟩:=hp
 obtain⟨⟨hy,hpaid⟩,hwin⟩:=hs
 have hbudget:mid_cost s.money<(hits fam jets H).card:=
  lt_of_le_of_lt (Nat.div_le_div_right (Nat.mul_le_mul_left _ hcash)) hfee
 have hsl:topSlope H=H.totalDegree+s.g ∨
   s.a-H.totalDegree+(s.w-Raw.index H)≤s.a+s.w-x.trim-(H.totalDegree+s.g):=by
  omega
 refine τ.square_finish (x:=x) (xs:=s.xs) g hh hn ht (by decide) hu (by omega) hsl
  (by omega) (by omega) hgate hbudget hfuel hsmall hl he hchain hwin hi hj
  (hpaid.imp_right hout) ?_
 intro F _ _ ψ hψ hA
 have hc:modeCheck s.mode s.a s.w s.z H.totalDegree (Raw.index H) s.t s.y G s.c s.xs=true:=by
  rcases hslope with hslope | ⟨h₀,h₁,h₂⟩
  · rwa[hslope] at hcheck
  rw[h₀,h₁,h₂] at hcheck
  rw[h₀,h₂]
  exact modeCheck_zero hG hcheck
 rw[←hy] at hA ⊢
 refine modeReady hc hψ (base_ne hh.prime.ne_zero) hA (base_degree H) (base_index H)
  ((SlopeTrim.base_pair H).le.trans (Bevel.index_caps H).2)
  ((SlopeTrim.base_slope H).trans hg) hh.full.derivative
  (Plane.partial_width hh.full.derivative) ((Banner.width_bound _).trans hh.full.index.le) ?_
 unfold modeHyp
 rw[Clipped.base_top]
 by_cases hm₀:s.mode=0
 · rw[if_pos hm₀]
   exact⟨by omega,fun h=>⟨by omega,hh.mixed h⟩⟩
 rw[if_neg hm₀]
 refine⟨by omega,?_⟩
 split
 next hc₁=>exact not_ne_iff.mp (mt hm.mp (by omega))
 next hc₁=>exact hm.mpr (by omega)

theorem JetTrace.square_apply(τ:JetTrace ρ fam D S)(g:JetInlet ρ fam R E)
  (hh:MidPrimeCase fam jets R H)(hn:981≤D.natDegree)(ht:D.natDegree≤1042)
  (hu:Raw.index H≤12)(hfee:mid_cost χ<(hits fam jets H).card)
  (hout:paid=1→ SufficientOutside ρ fam E H)
  (hs:SquareCover H.totalDegree (Raw.index H) χ paid 13 0 2
   (132052*H.totalDegree) ((H.totalDegree+Raw.index H)*178305+1))
  (hj:altitude (131071+D.natDegree) H<(H.totalDegree+Raw.index H)*178305+1):
  False:=by
 have hi:132052*H.totalDegree≤altitude (131071+D.natDegree) H:=
  (Nat.mul_le_mul_right _ (show 132052≤131071+D.natDegree by omega)).trans
   (altitude_degree _ hh.prime.ne_zero)
 have he:Clipped.endWeight H≤Raw.index H/3:=by
  refine Finset.sup_le fun x hx=> ?_
  have hx':Contact.ord x≤Raw.index H:=Finset.le_sup (f:=Finsupp.weight Fin.val) hx
  rw[Clipped.tag_eq]
  rw[Contact.ord_eq] at hx'
  omega
 have hpos:Clipped.endWeight H≠0:=by
  rw[←Clipped.base_top (E:=E),Clipped.endWeight_eq]
  exact fun h=>hh.full.derivative (pderiv_eq_zero_of_degreeOf_eq_zero h)
 have hmx:∃m:ℕ,m≤1∧(pderiv 2 (pderiv 3 (toE H))≠0↔m=1):=by
  by_cases hv:pderiv 2 (pderiv 3 (toE H))≠0
  · exact⟨1,le_rfl,iff_of_true hv rfl⟩
  exact⟨0,by decide,iff_of_false hv (by decide)⟩
 obtain⟨m,hm₁,hm⟩:=hmx
 obtain⟨hl,hr⟩:=Bevel.slope_range H
 have hG:Bevel.topSlope H-H.totalDegree≤Raw.index H:=by omega
 have hT:3*Clipped.endWeight H≤Raw.index H:=by omega
 exact τ.square_consume g hh hn ht hu (Nat.add_sub_of_le hl).symm hG rfl hT hm hfee hout
  (hs _ _ _ _ hG (by omega) hT hm₁ (fun h=>hm.mp (hh.mixed h))
   (.inl rfl) (.inl rfl) (.inl rfl) hi hj)
end Aster71.Swell
end
end
